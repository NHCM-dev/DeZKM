package dev.nhcm;

import dev.nhcm.analysis.DeobfuscationAudit;
import dev.nhcm.core.DeZKMLog;
import dev.nhcm.core.JarIO;
import dev.nhcm.core.Options;
import dev.nhcm.core.Pipeline;
import dev.nhcm.core.TransformContext;
import dev.nhcm.transforms.DeadZkmArtifactTransformer;
import dev.nhcm.transforms.FinalValidationTransformer;
import dev.nhcm.transforms.InvokeDynamicReferenceTransformer;
import dev.nhcm.transforms.PeepholeCleanupTransformer;
import dev.nhcm.transforms.StaticConstantPromoteTransformer;
import dev.nhcm.transforms.StaticFieldInlinerTransformer;
import dev.nhcm.transforms.StaticInitializerRebuildTransformer;
import dev.nhcm.transforms.ZkmAccessorCleanupTransformer;
import dev.nhcm.transforms.ZkmControlFieldTransformer;
import dev.nhcm.transforms.ZkmDeepFixpointTransformer;
import dev.nhcm.transforms.ZkmDesInitializerPruneTransformer;
import dev.nhcm.transforms.ZkmEnhancedIndyTransformer;
import dev.nhcm.transforms.ZkmExceptionTrapCleanupTransformer;
import dev.nhcm.transforms.ZkmFlowTransformer;
import dev.nhcm.transforms.ZkmKnownArrayInlineTransformer;
import dev.nhcm.transforms.ZkmInlineFixpointTransformer;
import dev.nhcm.transforms.ZkmLongMpcTransformer;
import dev.nhcm.transforms.ZkmMpcHelperPruneTransformer;
import dev.nhcm.transforms.ZkmGuardSplitTransformer;
import dev.nhcm.transforms.ZkmSentinelCleanupTransformer;
import dev.nhcm.transforms.ZkmMetadataRepairTransformer;
import dev.nhcm.transforms.ZkmNumberTransformer;
import dev.nhcm.transforms.ZkmStaticTailPruneTransformer;
import dev.nhcm.transforms.ZkmStaticScalarTailTransformer;
import dev.nhcm.transforms.ZkmStaticPrimitiveArrayTransformer;
import dev.nhcm.transforms.ZkmStringTransformer;
import dev.nhcm.transforms.ZkmXorKeyPropagationTransformer;
import dev.nhcm.util.ConsoleStyle;

import java.io.IOException;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.List;

public class DeZKM
{
    public static final String VERSION = "0.8.0";

    public static void main(String[] args)
    {
        int exitCode = run(args);
        if (exitCode != 0)
        {
            System.exit(exitCode);
        }
    }

    private static int run(String[] args)
    {
        if (has(args, "--version") || has(args, "-v"))
        {
            System.out.println("DeZKM " + VERSION);
            return 0;
        }

        boolean quiet = has(args, "--quiet");
        if (!quiet) {
            System.out.println(ConsoleStyle.banner(VERSION));
        }

        if (args.length == 0 || has(args, "--help") || has(args, "-h"))
        {
            usage();
            return 0;
        }

        Options options;
        try {
            options = parseOptions(args);
        } catch (IllegalArgumentException exception) {
            System.err.println(ConsoleStyle.error("Argument error: ") + exception.getMessage());
            usage();
            return 2;
        }

        try (DeZKMLog log = DeZKMLog.open(options)) {
            Path input = Path.of(args[0]);
            Path output = args.length > 1 && !args[1].startsWith("--")
                    ? Path.of(args[1])
                    : defaultOutput(input);

            validatePaths(input, output);
            log.info(ConsoleStyle.lifecycle("DeZKM started"));
            log.info("Input : " + ConsoleStyle.path(input.toAbsolutePath()));
            log.info("Output: " + ConsoleStyle.path(output.toAbsolutePath()));
            if (options.logFile != null) {
                log.info("Log file: " + ConsoleStyle.path(options.logFile.toAbsolutePath()));
            }
            if (!options.excludes.isEmpty()) {
                log.info("Exclude rules: " + ConsoleStyle.strong(options.excludes.size()));
            }
            log.debug("Options: " + describeOptions(options));

            long started = System.nanoTime();
            TransformContext context = JarIO.read(input, output, options, log);
            log.info("Loaded classes: " + context.classes().size() + ", resources: " + context.resources().size());
            DeobfuscationAudit.Snapshot beforeAudit = DeobfuscationAudit.capture(context);
            log.info("Audit before: " + beforeAudit.summary());

            Pipeline pipeline = createPipeline(options);
            List<Pipeline.Result> results = pipeline.run(context);
            printResults(results, log);

            DeobfuscationAudit.Snapshot afterAudit = DeobfuscationAudit.capture(context);
            log.info("Audit after : " + afterAudit.summary());
            if (options.verbose) {
                List<String> residuals = DeobfuscationAudit.topResidualClasses(context, 20);
                if (!residuals.isEmpty()) {
                    log.info("Top residual classes:");
                    for (String residual : residuals) {
                        log.info("  - " + residual);
                    }
                }
            }

            JarIO.write(context);
            printNotes(context, log);

            long elapsedMs = (System.nanoTime() - started) / 1_000_000L;
            log.info(ConsoleStyle.success("Done in " + elapsedMs + " ms"));
            return hasFailedResult(results) ? 3 : 0;
        } catch (Pipeline.PipelineException exception) {
            Throwable cause = exception.getCause() == null ? exception : exception.getCause();
            System.err.println(ConsoleStyle.error("DeZKM failed during transform: ")
                    + cause.getClass().getSimpleName() + ": " + safeMessage(cause));
            return 3;
        } catch (IOException exception) {
            System.err.println(ConsoleStyle.error("DeZKM I/O error: ") + safeMessage(exception));
            return 4;
        } catch (IllegalArgumentException exception) {
            System.err.println(ConsoleStyle.error("DeZKM argument error: ") + safeMessage(exception));
            return 2;
        } catch (Throwable throwable) {
            System.err.println(ConsoleStyle.error("DeZKM unexpected error: ")
                    + throwable.getClass().getSimpleName() + ": " + safeMessage(throwable));
            return 1;
        }
    }

    private static Pipeline createPipeline(Options options) {
        return new Pipeline()
                .add(new ZkmLongMpcTransformer())
                .add(new StaticFieldInlinerTransformer())
                .add(new ZkmKnownArrayInlineTransformer())
                .add(new ZkmAccessorCleanupTransformer())
                .add(new ZkmInlineFixpointTransformer())
                .add(new ZkmXorKeyPropagationTransformer())
                .add(options.decryptStrings ? new ZkmStringTransformer() : null)
                .add(options.decryptStrings || options.decryptNumbers ? new ZkmEnhancedIndyTransformer() : null)
                .add(new PeepholeCleanupTransformer())
                .add(options.analyzeInvokeDynamic ? new InvokeDynamicReferenceTransformer() : null)
                .add(options.cleanFlow ? new ZkmControlFieldTransformer() : null)
                .add(options.decryptStrings ? new ZkmStaticTailPruneTransformer() : null)
                .add(new ZkmKnownArrayInlineTransformer())
                .add(new ZkmAccessorCleanupTransformer())
                .add(new StaticFieldInlinerTransformer())
                .add(new ZkmInlineFixpointTransformer(5))
                .add(new StaticInitializerRebuildTransformer())
                .add(new ZkmStaticTailPruneTransformer())
                .add(new StaticConstantPromoteTransformer())
                .add(new PeepholeCleanupTransformer())
                .add(options.decryptNumbers ? new ZkmNumberTransformer() : null)
                .add(options.decryptNumbers ? new ZkmStaticScalarTailTransformer() : null)
                .add(options.decryptNumbers ? new ZkmStaticPrimitiveArrayTransformer() : null)
                .add(options.decryptStrings || options.decryptNumbers ? new ZkmEnhancedIndyTransformer() : null)
                .add(new ZkmKnownArrayInlineTransformer())
                .add(options.decryptNumbers ? new ZkmInlineFixpointTransformer(4) : null)
                .add(new StaticFieldInlinerTransformer())
                .add(options.cleanFlow ? new ZkmFlowTransformer() : null)
                .add(options.cleanFlow ? new ZkmExceptionTrapCleanupTransformer() : null)
                .add(new PeepholeCleanupTransformer())
                .add(options.analyzeInvokeDynamic ? new InvokeDynamicReferenceTransformer() : null)
                .add(new ZkmInlineFixpointTransformer(3))
                .add(new StaticInitializerRebuildTransformer())
                .add(new StaticConstantPromoteTransformer())
                .add(new DeadZkmArtifactTransformer())
                .add(new PeepholeCleanupTransformer())
                .add(new ZkmInlineFixpointTransformer(4))
                .add(options.decryptStrings ? new ZkmStringTransformer() : null)
                .add(options.decryptStrings ? new ZkmStaticTailPruneTransformer() : null)
                .add(new ZkmKnownArrayInlineTransformer())
                .add(new ZkmAccessorCleanupTransformer())
                .add(new StaticFieldInlinerTransformer())
                .add(new ZkmInlineFixpointTransformer(2))
                .add(new StaticInitializerRebuildTransformer())
                .add(new ZkmStaticTailPruneTransformer())
                .add(new StaticConstantPromoteTransformer())
                .add(options.cleanFlow ? new ZkmExceptionTrapCleanupTransformer() : null)
                .add(new DeadZkmArtifactTransformer())
                .add(new PeepholeCleanupTransformer())
                .add(new ZkmDeepFixpointTransformer(12,
                        options.decryptStrings,
                        options.decryptNumbers,
                        options.cleanFlow,
                        options.analyzeInvokeDynamic))
                .add(options.closedWorld ? new StaticFieldInlinerTransformer(true) : null)
                .add(options.closedWorld ? new ZkmDesInitializerPruneTransformer() : null)
                .add(options.closedWorld ? new DeadZkmArtifactTransformer() : null)
                .add(options.closedWorld ? new PeepholeCleanupTransformer() : null)
                .add(options.cleanFlow ? new ZkmGuardSplitTransformer() : null)
                .add(options.closedWorld ? new ZkmSentinelCleanupTransformer() : null)
                .add(options.cleanFlow ? new ZkmExceptionTrapCleanupTransformer() : null)
                .add(options.cleanFlow ? new PeepholeCleanupTransformer() : null)
                .add(new ZkmMetadataRepairTransformer())
                .add(new FinalValidationTransformer())
                .add(options.closedWorld ? new ZkmMpcHelperPruneTransformer() : null);
    }

    private static void validatePaths(Path input, Path output) throws IOException {
        if (!Files.exists(input)) {
            throw new IllegalArgumentException("Input jar does not exist: " + input.toAbsolutePath());
        }
        if (!Files.isRegularFile(input)) {
            throw new IllegalArgumentException("Input path is not a file: " + input.toAbsolutePath());
        }
        if (!input.getFileName().toString().toLowerCase().endsWith(".jar")) {
            throw new IllegalArgumentException("Input file must be a .jar: " + input.toAbsolutePath());
        }
        if (Files.exists(output) && Files.isDirectory(output)) {
            throw new IllegalArgumentException("Output path is a directory: " + output.toAbsolutePath());
        }
        if (pathsReferToSameFile(input, output)) {
            throw new IllegalArgumentException("Output jar must not overwrite the input jar: " + output.toAbsolutePath());
        }
    }

    private static boolean pathsReferToSameFile(Path input, Path output) throws IOException {
        if (Files.exists(output) && Files.isSameFile(input, output)) {
            return true;
        }
        return input.toAbsolutePath().normalize().equals(output.toAbsolutePath().normalize());
    }

    private static void printResults(List<Pipeline.Result> results, DeZKMLog log) {
        log.info(ConsoleStyle.lifecycle("Transformer summary:"));
        for (Pipeline.Result result : results) {
            String status = result.success ? ConsoleStyle.success("OK") : ConsoleStyle.error("FAILED");
            log.info(String.format("  %-30s %8s %10s changes %8s ms",
                    result.name,
                    status,
                    String.format("%,d", result.changes),
                    String.format("%,d", result.elapsedMs)));
        }
    }

    private static void printNotes(TransformContext context, DeZKMLog log) {
        if (context.notes().isEmpty()) {
            return;
        }
        log.info(ConsoleStyle.warn("Notes:"));
        for (String note : context.notes()) {
            log.info("  - " + note);
        }
    }

    private static boolean hasFailedResult(List<Pipeline.Result> results) {
        for (Pipeline.Result result : results) {
            if (!result.success) {
                return true;
            }
        }
        return false;
    }

    private static String describeOptions(Options options) {
        return "executeIsolatedCode=" + options.executeIsolatedCode
                + ", cleanFlow=" + options.cleanFlow
                + ", decryptStrings=" + options.decryptStrings
                + ", decryptNumbers=" + options.decryptNumbers
                + ", analyzeInvokeDynamic=" + options.analyzeInvokeDynamic
                + ", closedWorld=" + options.closedWorld
                + ", verbose=" + options.verbose
                + ", debug=" + options.debug
                + ", quiet=" + options.quiet
                + ", continueOnError=" + options.continueOnError
                + ", excludes=" + options.excludes.size();
    }

    private static String safeMessage(Throwable throwable) {
        return throwable.getMessage() == null ? "no message" : throwable.getMessage();
    }

    private static Options parseOptions(String[] args)
    {
        Options options = Options.defaults();
        for (int i = 0; i < args.length; i++)
        {
            String arg = args[i];
            switch (arg)
            {
                case "--no-execute" -> options.executeIsolatedCode = false;
                case "--no-flow" -> options.cleanFlow = false;
                case "--no-strings" -> options.decryptStrings = false;
                case "--no-numbers" -> options.decryptNumbers = false;
                case "--no-indy" -> options.analyzeInvokeDynamic = false;
                case "--closed-world" -> options.closedWorld = true;
                case "--verbose" -> options.verbose = true;
                case "--debug" -> {
                    options.debug = true;
                    options.verbose = true;
                }
                case "--quiet" -> options.quiet = true;
                case "--continue-on-error" -> options.continueOnError = true;
                case "--exclude" -> {
                    if (i + 1 >= args.length) {
                        throw new IllegalArgumentException("--exclude requires a rule");
                    }
                    options.addExclude(args[++i]);
                }
                case "--exclude-file" -> {
                    if (i + 1 >= args.length) {
                        throw new IllegalArgumentException("--exclude-file requires a path");
                    }
                    Path excludeFile = Path.of(args[++i]);
                    if (!Files.exists(excludeFile)) {
                        throw new IllegalArgumentException("Exclude file does not exist: " + excludeFile.toAbsolutePath());
                    }
                    try {
                        for (String line : Files.readAllLines(excludeFile, StandardCharsets.UTF_8)) {
                            options.addExclude(line);
                        }
                    } catch (IOException exception) {
                        throw new IllegalArgumentException("Could not read exclude file: " + excludeFile.toAbsolutePath());
                    }
                }
                case "--log-file" -> {
                    if (i + 1 >= args.length) {
                        throw new IllegalArgumentException("--log-file requires a path");
                    }
                    options.logFile = Path.of(args[++i]);
                }
                case "--help", "-h" -> {
                }
                case "--version", "-v" -> {
                }
                default -> {
                    if (arg.startsWith("--")) {
                        throw new IllegalArgumentException("Unknown option: " + arg);
                    }
                }
            }
        }
        return options;
    }

    private static boolean has(String[] args, String flag)
    {
        for (String arg : args)
        {
            if (arg.equals(flag))
            {
                return true;
            }
        }
        return false;
    }

    private static Path defaultOutput(Path input) throws IOException
    {
        Path fileName = input.getFileName();
        String name = fileName == null ? "output.jar" : fileName.toString();
        int dot = name.toLowerCase().endsWith(".jar") ? name.length() - 4 : name.length();
        String outputName = name.substring(0, dot) + "-dezkm.jar";
        Path parent = input.getParent();
        return parent == null ? Path.of(outputName) : parent.resolve(outputName);
    }

    private static void usage()
    {
        System.out.println(ConsoleStyle.strong("Usage:"));
        System.out.println("  java -jar DeZKM-" + VERSION + ".jar <input.jar> [output.jar] [options]");
        System.out.println();
        System.out.println(ConsoleStyle.strong("Core options:"));
        System.out.println("  --no-execute          Keep static passes enabled and disable JVM evaluation");
        System.out.println("  --no-flow             Skip ZKM flow cleanup");
        System.out.println("  --no-strings          Skip string decryption");
        System.out.println("  --no-numbers          Skip primitive/number decryption");
        System.out.println("  --no-indy             Skip ZKM invokedynamic reference decryption");
        System.out.println("  --closed-world       Prune generated helpers and analyze public ZKM sentinels within the input archive");
        System.out.println();
        System.out.println(ConsoleStyle.strong("Safety and diagnostics:"));
        System.out.println("  --exclude <rule>      Skip matching classes/methods/fields; repeatable");
        System.out.println("  --exclude-file <path> Read UTF-8 exclude rules, one per line (# comments allowed)");
        System.out.println("  --continue-on-error   Keep running later transformers after a transformer failure");
        System.out.println("  --log-file <path>     Write full logs to a UTF-8 text file");
        System.out.println("  --verbose             Print extra diagnostics where available");
        System.out.println("  --debug               Print debug logs and stack traces");
        System.out.println("  --quiet               Print only warnings and errors to console");
        System.out.println("  --version, -v         Print version and exit");
        System.out.println();
        System.out.println(ConsoleStyle.strong("Exclude examples:"));
        System.out.println("  --exclude org/spongepowered/asm/lib/*");
        System.out.println("  --exclude \"com/example/Foo a(IJ)I\"");
    }
}

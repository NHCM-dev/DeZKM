package dev.nhcm.core;

import dev.nhcm.util.ConsoleStyle;

import java.io.Closeable;
import java.io.IOException;
import java.io.PrintWriter;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.time.LocalDateTime;
import java.time.format.DateTimeFormatter;

public final class DeZKMLog implements Closeable {
    public enum Level {
        DEBUG,
        INFO,
        WARN,
        ERROR
    }

    public static final DeZKMLog NOOP = new DeZKMLog(true, false, true, null);

    private static final DateTimeFormatter TIME = DateTimeFormatter.ofPattern("HH:mm:ss");
    private final boolean quiet;
    private final boolean debug;
    private final boolean noop;
    private final PrintWriter file;

    private DeZKMLog(boolean quiet, boolean debug, boolean noop, PrintWriter file) {
        this.quiet = quiet;
        this.debug = debug;
        this.noop = noop;
        this.file = file;
    }

    public static DeZKMLog open(Options options) throws IOException {
        PrintWriter file = null;
        if (options.logFile != null) {
            Path parent = options.logFile.getParent();
            if (parent != null) {
                Files.createDirectories(parent);
            }
            file = new PrintWriter(Files.newBufferedWriter(options.logFile, StandardCharsets.UTF_8));
        }
        return new DeZKMLog(options.quiet, options.debug, false, file);
    }

    public void debug(String message) {
        log(Level.DEBUG, message, null);
    }

    public void info(String message) {
        log(Level.INFO, message, null);
    }

    public void warn(String message) {
        log(Level.WARN, message, null);
    }

    public void error(String message) {
        log(Level.ERROR, message, null);
    }

    public void error(String message, Throwable throwable) {
        log(Level.ERROR, message, throwable);
    }

    public void log(Level level, String message, Throwable throwable) {
        if (noop) {
            return;
        }
        if (level == Level.DEBUG && !debug) {
            return;
        }

        String prefix = "[" + TIME.format(LocalDateTime.now()) + "] [" + level + "] ";
        String line = prefix + message;
        if (!quiet || level == Level.WARN || level == Level.ERROR) {
            PrintWriter target = level == Level.ERROR ? new PrintWriter(System.err, true) : new PrintWriter(System.out, true);
            target.println("[" + TIME.format(LocalDateTime.now()) + "] " + coloredLevel(level) + " " + message);
            if (throwable != null && debug) {
                throwable.printStackTrace(target);
            }
        }
        if (file != null) {
            file.println(stripAnsi(line));
            if (throwable != null) {
                throwable.printStackTrace(file);
            }
            file.flush();
        }
    }

    @Override
    public void close() {
        if (file != null) {
            file.close();
        }
    }

    private static String coloredLevel(Level level) {
        return switch (level) {
            case DEBUG -> ConsoleStyle.dim("[DEBUG]");
            case INFO -> ConsoleStyle.lifecycle("[INFO]");
            case WARN -> ConsoleStyle.warn("[WARN]");
            case ERROR -> ConsoleStyle.error("[ERROR]");
        };
    }

    private static String stripAnsi(String text) {
        return text.replaceAll("\u001B\\[[;\\d]*m", "");
    }
}

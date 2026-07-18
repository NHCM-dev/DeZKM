package dev.nhcm.util;

public final class ConsoleStyle {
    private static final boolean ENABLED = System.console() != null
            && System.getenv("NO_COLOR") == null;

    private static final String RESET = "\u001B[0m";
    private static final String DIM = "\u001B[2m";
    private static final String BOLD = "\u001B[1m";
    private static final String CYAN = "\u001B[36m";
    private static final String GREEN = "\u001B[32m";
    private static final String YELLOW = "\u001B[33m";
    private static final String MAGENTA = "\u001B[35m";
    private static final String RED = "\u001B[31m";

    private ConsoleStyle() {
    }

    public static String banner(String version) {
        return cyan("""
                ____       _____ _  ____  __
               |  _ \\  ___|__  /| |/ /  \\/  |
               | | | |/ _ \\ / / | ' /| |\\/| |
               | |_| |  __// /_ | . \\| |  | |
               |____/ \\___/____||_|\\_\\_|  |_|
                """)
                + "\n" + bold("DeZKM ") + dim("version ") + green(version)
                + dim("  |  Zelix KlassMaster deobfuscation toolkit") + "\n";
    }

    public static String lifecycle(String message) {
        return cyan(message);
    }

    public static String scan(String message) {
        return yellow(message);
    }

    public static String success(String message) {
        return green(message);
    }

    public static String warn(String message) {
        return yellow(message);
    }

    public static String error(String message) {
        return red(message);
    }

    public static String path(Object path) {
        return magenta(String.valueOf(path));
    }

    public static String strong(Object value) {
        return bold(String.valueOf(value));
    }

    public static String dim(Object value) {
        return color(DIM, String.valueOf(value));
    }

    public static String cyan(String message) {
        return color(CYAN, message);
    }

    public static String green(String message) {
        return color(GREEN, message);
    }

    public static String yellow(String message) {
        return color(YELLOW, message);
    }

    public static String magenta(String message) {
        return color(MAGENTA, message);
    }

    public static String red(String message) {
        return color(RED, message);
    }

    public static String bold(Object value) {
        return color(BOLD, String.valueOf(value));
    }

    private static String color(String color, String message) {
        if (!ENABLED) {
            return message;
        }
        return color + message + RESET;
    }
}

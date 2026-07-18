package dev.nhcm.core;

public interface Transformer {
    String name();

    int transform(TransformContext context) throws Exception;
}

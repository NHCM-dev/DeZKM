public class ExampleClass
{
    public static final String targetString = "Hello World!";
    public static final int targetInteger = 123456;
    public static final long targetLong = 789L;
    public static final boolean targetBoolean = false;

    public static String putFieldString = "LLL";
    public static float targetFloat = 1.2345f;

    public String instanceString = "WTF";
    public int instanceInteger = 2255;

    public void publicVirtualMethod()
    {
        System.out.println(targetString);
        publicStaticMethod();
    }

    public static void publicStaticMethod()
    {
        System.out.println(targetInteger);
    }

    public static void fieldTest()
    {
        putFieldString = "UUU";
        targetFloat = 1.0f;
        ExampleClass exampleClass = new ExampleClass();
        exampleClass.instanceString = "AAA";
        exampleClass.instanceInteger = 666888;
        if(exampleClass.instanceInteger > 1)
        {
            System.out.println(exampleClass.instanceString);
        }
    }

    public static void flowTestMethod()
    {
        int a = 114514;
        int b = 2233;
        float c = 999.9f;
        String d = "str";
        boolean e = targetBoolean;
        if(a > b || d.length() > c || b <= c || (d.startsWith(String.valueOf(targetLong)) && e))
        {
            String result1 = "1";
        } else if(a < b)
        {
            String result2 = "2";
        }
        while (true)
        {
            for(int i = 0; i < 10; i++)
            {
                String forStr = "for" + i;
            }
            break;
        }
        try
        {
            String tryStr = "try";
        } catch (Exception ex)
        {
            throw new RuntimeException(ex);
        }
        System.out.println(666);
    }
}

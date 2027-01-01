// Regenerate bytecode fixtures with:
//   javac --release 8 -g JbmcReflect.java
public class JbmcReflect {
    public static int add(int a, int b) {
        return a + b;
    }

    public static int countUp(int n) {
        if (n < 0) return 0;
        int i = 0;
        while (i < n) {
            i = i + 1;
        }
        assert i == n;
        return i;
    }

    public static int div(int a, int b) {
        return a / b;
    }

    public static int callHelper(int x) {
        return add(x, 1);
    }

    public static int makeAndSum(int x) {
        int[] a = new int[3];
        a[0] = x;
        a[1] = x + 1;
        a[2] = x + 2;
        assert a.length == 3;
        return a[0] + a[1] + a[2];
    }

    public static class Box {
        public int value;

        public Box(int value) {
            this.value = value;
        }

        public int eval() {
            return this.value;
        }
    }

    public static class DoubleBox extends Box {
        public DoubleBox(int value) {
            super(value);
        }

        @Override
        public int eval() {
            return this.value * 2;
        }
    }

    public static int useBox(int v, boolean dbl) {
        Box b = dbl ? new DoubleBox(v) : new Box(v);
        if (b instanceof DoubleBox) {
            return b.eval() + 1;
        }
        return b.eval();
    }

    public static int catchDiv(int a, int b) {
        try {
            if (b == 0) throw new ArithmeticException();
            return a / b;
        } catch (ArithmeticException e) {
            return -1;
        }
    }
}

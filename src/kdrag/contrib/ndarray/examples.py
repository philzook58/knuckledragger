"""Programs from the NumPy quickstart and broadcasting guide, in integer form.

Each takes the ``numpy`` namespace (NumPy itself or ``frontend.NumPy()``) and
an integer dtype, and returns one array or a tuple of them. Floating point
examples are changed to integers (e.g. ``100 * sin`` tables written out).
"""


def quickstart_arange(np, dt):
    a = np.arange(15, dtype=dt).reshape(3, 5)
    return a, a.T


def basic_operations(np, dt):
    a = np.array([20, 30, 40, 50], dt)
    b = np.arange(4, dtype=dt)
    return a - b, b**2, a < 35, 10 * a


def matrix_products(np, dt):
    A = np.array([[1, 1], [0, 1]], dt)
    B = np.array([[2, 0], [3, 4]], dt)
    return A * B, A @ B, A.dot(B)


def axis_reductions(np, dt):
    b = np.arange(12, dtype=dt).reshape(3, 4)
    return b.sum(axis=0), b.min(axis=1), b.cumsum(axis=1), b.sum(), b.max()


def slicing_1d(np, dt):
    a = np.arange(10, dtype=dt) ** 3
    b = np.arange(10, dtype=dt) ** 3
    b[:6:2] = 1000  # not a: a[2:5] is a view of it in NumPy
    return a[2], a[2:5], b, b[::-1], b[-3:], b[7:1:-2]


def slicing_2d(np, dt):
    # np.fromfunction(lambda x, y: 10 * x + y, (5, 4))
    b = 10 * np.arange(5, dtype=dt).reshape(5, 1) + np.arange(4, dtype=dt)
    return b, b[2, 3], b[0:5, 1], b[:, 1], b[1:3, :], b[-1]


def ellipsis(np, dt):
    c = np.array([[[0, 1, 2], [10, 12, 13]], [[100, 101, 102], [110, 112, 113]]], dt)
    return c[1, ...], c[..., 2], c[:, None, 1], c[1, :, ::-1]


def shape_manipulation(np, dt):
    a = np.array([[3, 7, 3, 4], [1, 4, 2, 2], [7, 2, 4, 9]], dt)
    return a.ravel(), a.reshape(6, 2), a.T, a.reshape(3, -1), a.T.reshape(2, 6)


def stacking(np, dt):
    a = np.array([[9, 7], [5, 2]], dt)
    b = np.array([[1, 9], [5, 1]], dt)
    return np.vstack((a, b)), np.hstack((a, b)), np.column_stack((a, b))


def stacking_1d(np, dt):
    a = np.array([4, 2], dt)
    b = np.array([3, 8], dt)
    return (
        np.column_stack((a, b)),
        np.hstack((a, b)),
        a[:, np.newaxis],
        np.vstack((a, b)),
        np.stack((a, b), axis=1),
    )


def index_arrays(np, dt):
    a = np.arange(12, dtype=dt) ** 2
    i = np.array([1, 1, 3, 8, 5], dt)
    j = np.array([[3, 4], [9, 7]], dt)
    return a[i], a[j], a[[-1, 0]]


def palette(np, dt):
    palette = np.array(
        [[0, 0, 0], [255, 0, 0], [0, 255, 0], [0, 0, 255], [255, 255, 255]], dt
    )
    image = np.array([[0, 1, 2, 0], [0, 3, 4, 0]], dt)
    return palette[image]


def boolean_indexing(np, dt):
    a = np.arange(12, dtype=dt).reshape(3, 4)
    b = a > 4
    selected = a[b]
    a[b] = 0
    return b, selected, a, (a == 0).sum()


def argmax(np, dt):
    # round(100 * sin(arange(20).reshape(5, 4)))
    data = np.array(
        [
            [0, 84, 91, 14],
            [-76, -96, -28, 66],
            [99, 41, -54, -100],
            [-54, 42, 99, 65],
            [-29, -96, -75, 15],
        ],
        dt,
    )
    return data.argmax(axis=0), data.argmax(), data.argmin(axis=1), data.max(axis=0)


def broadcast_rows(np, dt):
    a = np.array([[0, 0, 0], [10, 10, 10], [20, 20, 20], [30, 30, 30]], dt)
    b = np.array([1, 2, 3], dt)
    return a + b


def broadcast_outer(np, dt):
    a = np.array([0, 10, 20, 30], dt)
    b = np.array([1, 2, 3], dt)
    return a[:, np.newaxis] + b


def broadcast_shapes(np, dt):
    x = np.arange(4, dtype=dt)
    xx = x.reshape(4, 1)
    y = np.ones(5, dt)
    z = np.ones((3, 4), dt)
    return xx + y, x + z, (xx + y).sum(axis=0)


def vector_quantization(np, dt):
    observation = np.array([111, 188], dt)
    codes = np.array([[102, 203], [132, 193], [45, 155], [57, 173]], dt)
    diff = codes - observation
    dist = (diff**2).sum(axis=-1)
    return dist, dist.argmin()


def linear_algebra(np, dt):
    a = np.array([[1, 2], [3, 4]], dt)
    s = a @ a.T
    return np.eye(2, dtype=dt) @ a, np.trace(a), s, (s == s.T).all()


def matrix_vector(np, dt):
    A = np.arange(6, dtype=dt).reshape(2, 3)
    x = np.array([1, -1, 2], dt)
    return A @ x, x @ A.T, x @ x, np.outer(x, x)


def batched_matmul(np, dt):
    a = np.arange(24, dtype=dt).reshape(2, 3, 4)
    b = np.arange(8, dtype=dt).reshape(4, 2)
    return a @ b, np.matmul(b.T, a[0].T)


def where_clip(np, dt):
    a = np.arange(10, dtype=dt)
    return np.where(a < 5, a, 10 * a), np.clip(a, 1, 8), np.maximum(a, 7 - a)


def tile_flip_diag(np, dt):
    a = np.array([[1, 2], [3, 4]], dt)
    m = np.arange(9, dtype=dt).reshape(3, 3)
    return np.tile(a, (2, 3)), np.flip(a, 0), np.flip(a, 1), np.diag(m)


def transpose_axes(np, dt):
    a = np.arange(24, dtype=dt).reshape(2, 3, 4)
    return a.transpose(1, 0, 2), a.transpose(2, 0, 1).sum(axis=1), a.T[1]


def floor_division(np, dt):
    a = np.array([7, -7, 7, -7, 0, 5], dt)
    b = np.array([2, 2, -2, -2, 3, 5], dt)
    return a // b, a % b, -a, abs(a)


def overflow(np, dt):
    # Wraps in int32; fits in int64.
    a = np.array([2**31 - 1, -(2**31), 65536, 3], dt)
    return a + 1, a * 65536, -a, abs(a)


def sum_dtype(np, dt):
    # NumPy sums int32 in int64 (the platform integer).
    a = np.array([2**31 - 1, 1, 2**31 - 1], dt)
    return a.sum(), a.cumsum()


EXAMPLES = [
    quickstart_arange,
    basic_operations,
    matrix_products,
    axis_reductions,
    slicing_1d,
    slicing_2d,
    ellipsis,
    shape_manipulation,
    stacking,
    stacking_1d,
    index_arrays,
    palette,
    boolean_indexing,
    argmax,
    broadcast_rows,
    broadcast_outer,
    broadcast_shapes,
    vector_quantization,
    linear_algebra,
    matrix_vector,
    batched_matmul,
    where_clip,
    tile_flip_diag,
    transpose_axes,
    floor_division,
    overflow,
    sum_dtype,
]

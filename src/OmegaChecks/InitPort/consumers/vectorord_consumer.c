#include <lean/lean.h>

extern void lean_initialize_runtime_module(void);
extern lean_obj_res initialize_VectorOrdConsumer(uint8_t);
extern lean_obj_res omega_test_vector_ord(lean_obj_arg, lean_obj_arg);
extern lean_obj_res omega_test_vector_reverse_ord(lean_obj_arg, lean_obj_arg);
extern lean_obj_res omega_test_vector_counted_ord(lean_obj_arg, lean_obj_arg);
extern lean_obj_res omega_test_array_ord(lean_obj_arg, lean_obj_arg);

static size_t calls;

uint8_t omega_test_counted_cmp(lean_obj_arg x, lean_obj_arg y) {
    ++calls;
    uint8_t result = lean_nat_dec_lt(x, y) ? 0 : (lean_nat_dec_eq(x, y) ? 1 : 2);
    lean_dec(x);
    lean_dec(y);
    return result;
}

static lean_obj_res long_list(size_t length, size_t last) {
    lean_object *xs = lean_box(0);
    for (size_t i = length; i > 0; --i) {
        lean_object *node = lean_alloc_ctor(1, 2, 0);
        lean_ctor_set(node, 0, lean_box(i == length ? last : 0));
        lean_ctor_set(node, 1, xs);
        xs = node;
    }
    return xs;
}

static lean_obj_res bits(size_t digits, size_t length) {
    lean_object *xs = lean_box(0);
    for (size_t i = length; i > 0; --i) {
        lean_object *node = lean_alloc_ctor(1, 2, 0);
        lean_ctor_set(node, 0, lean_box((digits >> (i - 1)) & 1));
        lean_ctor_set(node, 1, xs);
        xs = node;
    }
    return xs;
}

static size_t compare(size_t a, size_t b, size_t len_a, size_t len_b) {
    for (size_t i = 0; i < len_a && i < len_b; ++i) {
        size_t x = (a >> i) & 1, y = (b >> i) & 1;
        if (x != y) return x < y ? 0 : 2;
    }
    return len_a == len_b ? 1 : (len_a < len_b ? 0 : 2);
}

int main(void) {
    lean_initialize_runtime_module();
    lean_object *init = initialize_VectorOrdConsumer(1);
    if (!lean_io_result_is_ok(init)) return 1;
    lean_dec(init);
    lean_io_mark_end_initialization();
    for (size_t m = 0; m <= 5; ++m) {
        for (size_t n = 0; n <= 5; ++n) {
            for (size_t a = 0; a < ((size_t)1 << m); ++a) {
                for (size_t b = 0; b < ((size_t)1 << n); ++b) {
                    size_t expect = compare(a, b, m, n);
                    if (lean_unbox(omega_test_array_ord(bits(a,m), bits(b,n))) != expect) return 2;
                    if (lean_unbox(omega_test_vector_ord(bits(a,m), bits(b,n))) != (m == n ? expect : 3)) return 3;
                    if (lean_unbox(omega_test_vector_reverse_ord(bits(a,m), bits(b,n))) != (m == n ? 2-expect : 3)) return 4;
                }
            }
        }
    }
    calls = 0;
    if (lean_unbox(omega_test_vector_counted_ord(bits(1,5), bits(0,5))) != 2 || calls != 1) return 5;
    calls = 0;
    if (lean_unbox(omega_test_vector_counted_ord(long_list(100000,0), long_list(100000,1))) != 0 ||
        calls != 100000) return 6;
    return 0;
}

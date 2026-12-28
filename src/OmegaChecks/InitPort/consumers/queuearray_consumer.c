#include <lean/lean.h>

extern void lean_initialize_runtime_module(void);
extern lean_obj_res initialize_QueueArrayConsumer(uint8_t);
extern lean_obj_res omega_test_queue_array_swap(lean_obj_arg, lean_obj_arg, lean_obj_arg, lean_obj_arg, lean_obj_arg);
extern lean_obj_res omega_test_queue_array(lean_obj_arg, lean_obj_arg);

static lean_obj_res cons(lean_obj_arg head, lean_obj_arg tail) {
    lean_object *cell = lean_alloc_ctor(1, 2, 0);
    lean_ctor_set(cell, 0, head);
    lean_ctor_set(cell, 1, tail);
    return cell;
}

static lean_obj_res range(unsigned first, unsigned end) {
    lean_object *xs = lean_box(0);
    while (first < end) xs = cons(cons(lean_box(--end), lean_box(0)), xs);
    return xs;
}

static bool contents(b_lean_obj_arg xs, unsigned count, const unsigned *expected) {
    for (unsigned k = 0; k < count; ++k) {
        if (lean_is_scalar(xs)) return false;
        lean_object *payload = lean_ctor_get(xs, 0);
        if (lean_is_scalar(payload) || lean_unbox(lean_ctor_get(payload, 0)) != expected[k]) return false;
        xs = lean_ctor_get(xs, 1);
    }
    return lean_is_scalar(xs);
}

int main(void) {
    lean_initialize_runtime_module();
    lean_object *ok = initialize_QueueArrayConsumer(1);
    if (lean_io_result_is_error(ok)) return 1;
    lean_dec(ok);
    lean_io_mark_end_initialization();
    for (unsigned i = 0; i < 3; ++i) {
        for (unsigned j = 0; j < 3; ++j) {
            for (unsigned shared = 0; shared < 2; ++shared) {
                lean_object *xs = range(0, 3);
                if (shared) lean_inc(xs);
                lean_object *out = omega_test_queue_array_swap(xs, lean_box(i), lean_box(j), lean_box(0), lean_box(0));
                if ((out == xs) == shared) return 2;
                unsigned expected[] = {0, 1, 2};
                if (shared) {
                    if (!contents(xs, 3, expected)) return 3;
                    lean_dec(xs);
                }
                expected[i] = j;
                expected[j] = i;
                if (!contents(out, 3, expected)) return 4;
                lean_dec(out);
            }
        }
    }
    for (unsigned ready = 0; ready < 5; ++ready) {
        for (unsigned pending = 0; pending < 5; ++pending) {
            unsigned expected[8];
            for (unsigned i = 0; i < ready; ++i) expected[i] = i;
            for (unsigned j = 0; j < pending; ++j) expected[ready + j] = 8 + pending - 1 - j;
            lean_object *out = omega_test_queue_array(range(0, ready), range(8, 8 + pending));
            if (!contents(out, ready + pending, expected)) return 5;
            lean_dec(out);
        }
    }
    return 0;
}

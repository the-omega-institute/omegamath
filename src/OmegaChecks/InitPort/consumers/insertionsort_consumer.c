#include <lean/lean.h>
#include <stdbool.h>

extern void lean_initialize_runtime_module(void);
extern lean_object *initialize_InsertionSortConsumer(uint8_t);
extern lean_object *omega_test_insertion_sort_default(lean_obj_arg);
extern lean_object *omega_test_insertion_sort_descending(lean_obj_arg);

static lean_object *input(const unsigned *values, unsigned size) {
    lean_object *xs = lean_box(0);
    while (size) {
        lean_object *cell = lean_alloc_ctor(1, 2, 0);
        lean_ctor_set(cell, 0, lean_box(values[--size]));
        lean_ctor_set(cell, 1, xs);
        xs = cell;
    }
    return xs;
}

static bool matches(b_lean_obj_arg xs, const unsigned *sorted, unsigned size, bool descending) {
    for (unsigned i = 0; i < size; ++i) {
        if (lean_is_scalar(xs)) return false;
        if (lean_unbox(lean_ctor_get(xs, 0)) != sorted[descending ? size - i - 1 : i]) return false;
        xs = lean_ctor_get(xs, 1);
    }
    return lean_is_scalar(xs);
}

int main(void) {
    lean_initialize_runtime_module();
    lean_object *ok = initialize_InsertionSortConsumer(1);
    if (lean_io_result_is_error(ok)) return 1;
    lean_dec(ok);
    lean_io_mark_end_initialization();
    unsigned cases = 1;
    for (unsigned size = 0; size <= 6; ++size, cases *= 3) {
        for (unsigned seed = 0; seed < cases; ++seed) {
            unsigned values[6], counts[3] = {0}, digits = seed;
            for (unsigned i = 0; i < size; ++i, digits /= 3) {
                values[i] = digits % 3;
                ++counts[values[i]];
            }
            lean_object *xs = input(values, size);
            lean_inc(xs);
            lean_object *up = omega_test_insertion_sort_default(xs);
            lean_object *down = omega_test_insertion_sort_descending(xs);
            unsigned next = 0;
            for (unsigned value = 0; value < 3; ++value)
                for (unsigned i = 0; i < counts[value]; ++i) values[next++] = value;
            bool valid = matches(up, values, size, false) && matches(down, values, size, true);
            lean_dec(up);
            lean_dec(down);
            if (!valid) return 2;
        }
    }
    return 0;
}

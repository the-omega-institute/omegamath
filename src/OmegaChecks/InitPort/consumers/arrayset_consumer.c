#include <lean/lean.h>

extern void lean_initialize_runtime_module(void);
extern lean_obj_res initialize_ArraySetConsumer(uint8_t);
extern lean_obj_res omega_test_array_set(lean_obj_arg, lean_obj_arg, lean_obj_arg, lean_obj_arg);
extern lean_obj_res omega_test_array_set_guarded(lean_obj_arg, lean_obj_arg, lean_obj_arg);
extern lean_obj_res omega_test_array_set_bang(lean_obj_arg, lean_obj_arg, lean_obj_arg);

static lean_obj_res cons(size_t value, lean_obj_arg tail) {
    lean_object *cell = lean_alloc_ctor(1, 2, 0);
    lean_ctor_set(cell, 0, lean_box(value));
    lean_ctor_set(cell, 1, tail);
    return cell;
}

static size_t at(b_lean_obj_arg xs, size_t i) {
    for (size_t j = 0; j < i; ++j) xs = lean_ctor_get(xs, 1);
    return lean_unbox(lean_ctor_get(xs, 0));
}

int main(void) {
    lean_initialize_runtime_module();
    lean_object *init = initialize_ArraySetConsumer(1);
    if (lean_io_result_is_error(init)) return 4;
    lean_dec(init);
    lean_io_mark_end_initialization();
    lean_set_panic_messages(false);
    lean_set_exit_on_panic(false);
    for (unsigned op = 0; op < 3; ++op) {
        for (size_t i = 0; i < (op == 0 ? 3 : 4); ++i) {
            for (unsigned shared = 0; shared < 2; ++shared) {
                lean_object *xs = cons(0, cons(1, cons(2, lean_box(0))));
                if (shared) lean_inc(xs);
                lean_object *out;
                if (op == 0) out = omega_test_array_set(xs, lean_box(i), lean_box(9), lean_box(0));
                else if (op == 1) out = omega_test_array_set_guarded(xs, lean_box(i), lean_box(9));
                else out = omega_test_array_set_bang(xs, lean_box(i), lean_box(9));
                if ((!shared || i == 3) && out != xs) return 1;
                for (size_t j = 0; j < 3; ++j) {
                    if (at(out, j) != (i == j ? 9 : j)) return 2;
                    if (shared && at(xs, j) != j) return 3;
                }
                if (shared) lean_dec(xs);
                lean_dec(out);
            }
        }
    }
    return 0;
}

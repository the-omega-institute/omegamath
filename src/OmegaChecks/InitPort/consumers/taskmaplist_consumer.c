#include <lean/lean.h>

extern void lean_initialize_runtime_module(void);
extern lean_obj_res initialize_TaskMapListConsumer(uint8_t);
extern lean_obj_res omega_test_task_list_default(lean_obj_arg);
extern lean_obj_res omega_test_task_list_sync(lean_obj_arg);
extern lean_obj_res omega_test_task_list_priority(lean_obj_arg);
extern lean_obj_res omega_test_task_list_chain(lean_obj_arg);
extern lean_obj_res lean_io_promise_new(void);
extern lean_obj_res lean_io_promise_result_opt(b_lean_obj_arg);
extern lean_obj_res lean_io_promise_resolve(lean_obj_arg, b_lean_obj_arg);

static bool run_ordered(unsigned count, lean_obj_res (*run)(lean_obj_arg)) {
    lean_object *gates[12];
    lean_object *inputs = lean_box(0);
    for (unsigned i = count; i > 0; --i) {
        gates[i - 1] = lean_io_promise_new();
        lean_object *cell = lean_alloc_ctor(1, 2, 0);
        lean_ctor_set(cell, 0, lean_io_promise_result_opt(gates[i - 1]));
        lean_ctor_set(cell, 1, inputs);
        inputs = cell;
    }
    lean_object *task = run(inputs);
    /* Resolve from last to first. The result must retain the input order. */
    for (unsigned i = count; i > 0; --i) {
        lean_dec(lean_io_promise_resolve(lean_box(i), gates[i - 1]));
        lean_dec(gates[i - 1]);
    }
    lean_object *result = lean_task_get_own(task);
    lean_object *xs = result;
    bool valid = true;
    for (unsigned i = 1; i <= count; ++i) {
        if (lean_is_scalar(xs)) { valid = false; break; }
        lean_object *value = lean_ctor_get(xs, 0);
        if (lean_is_scalar(value) || lean_unbox(lean_ctor_get(value, 0)) != i) { valid = false; break; }
        xs = lean_ctor_get(xs, 1);
    }
    valid = valid && lean_is_scalar(xs);
    lean_dec(result);
    return valid;
}

int main(void) {
    lean_initialize_runtime_module();
    lean_object *ok = initialize_TaskMapListConsumer(1);
    if (lean_io_result_is_error(ok)) return 1;
    lean_dec(ok);
    lean_io_mark_end_initialization();
    lean_init_task_manager();
    for (unsigned n = 0; n <= 12; ++n) {
        if (!run_ordered(n, omega_test_task_list_default)) return 2;
        if (!run_ordered(n, omega_test_task_list_sync)) return 3;
        if (!run_ordered(n, omega_test_task_list_priority)) return 4;
        if (lean_unbox(omega_test_task_list_chain(lean_box(n))) != n + 1) return 5;
    }
    lean_finalize_task_manager();
    return 0;
}

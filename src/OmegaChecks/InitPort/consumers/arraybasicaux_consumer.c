#include <lean/lean.h>
extern void lean_initialize_runtime_module(void);
extern lean_object *initialize_ArrayBasicAuxConsumer(uint8_t);
extern lean_obj_res omega_test_sized_map(lean_obj_arg, lean_obj_arg, lean_obj_arg, lean_obj_arg, lean_obj_arg);
extern lean_obj_res omega_test_mono_map_m(lean_obj_arg, lean_obj_arg, lean_obj_arg, lean_obj_arg, lean_obj_arg);
extern lean_obj_res omega_test_mono_map(lean_obj_arg, lean_obj_arg, lean_obj_arg);

static size_t visits, stop, binds, pures;
static bool mutate, branch, bad;
static lean_object *first;

enum traversal { sized_map, monadic_map, pure_map };
static lean_obj_res pure(lean_obj_arg type, lean_obj_arg x) {
    (void)type;
    ++pures;
    return x;
}

static lean_obj_res bind(lean_obj_arg a, lean_obj_arg b, lean_obj_arg x, lean_obj_arg next) {
    (void)a;
    (void)b;
    ++binds;
    if (visits == stop) {
        lean_dec(x);
        lean_dec(next);
        return lean_box(0);
    }
    if (branch && visits == 2) {
        lean_inc(next);
        lean_object *different = lean_alloc_ctor(0, 1, 0);
        lean_ctor_set(different, 0, lean_box(77));
        first = lean_apply_1(next, different);
    }
    return lean_apply_1(next, x);
}

static lean_obj_res callback(lean_obj_arg x) {
    size_t value = lean_unbox(lean_ctor_get(x, 0));
    if (value != visits++) bad = true;
    if (mutate && (value % 2) == 1) {
        lean_dec(x);
        x = lean_alloc_ctor(0, 1, 0);
        lean_ctor_set(x, 0, lean_box(value + 10));
    }
    return x;
}

static lean_obj_res dictionary(void) {
    lean_object *app = lean_alloc_ctor(0, 5, 0);
    for (unsigned i = 2; i < 5; ++i) lean_ctor_set(app, i, lean_box(0));
    lean_ctor_set(app, 0, lean_box(0));
    lean_ctor_set(app, 1, lean_alloc_closure((void*)pure, 2, 0));
    lean_object *inst = lean_alloc_ctor(0, 2, 0);
    lean_ctor_set(inst, 0, app);
    lean_ctor_set(inst, 1, lean_alloc_closure((void*)bind, 4, 0));
    return inst;
}

static lean_obj_res input(bool strict, size_t n) {
    lean_object *xs = strict ? lean_box(0) : lean_alloc_array(n, n);
    for (size_t k = n; k > 0; k--) {
        lean_object *x = lean_alloc_ctor(0, 1, 0);
        lean_ctor_set(x, 0, lean_box(k - 1));
        if (strict) {
            lean_object *tail = xs;
            xs = lean_alloc_ctor(1, 2, 0);
            lean_ctor_set(xs, 0, x);
            lean_ctor_set(xs, 1, tail);
        } else lean_array_set_core(xs, k - 1, x);
    }
    return xs;
}

static size_t value_at(bool list, lean_object *xs, size_t index) {
    if (list) {
        while (index--) xs = lean_ctor_get(xs, 1);
        xs = lean_ctor_get(xs, 0);
    } else {
        xs = lean_array_get_core(xs, index);
    }
    return lean_unbox(lean_ctor_get(xs, 0));
}

static int check(bool list, enum traversal mode, size_t size, bool shared, size_t limit) {
    lean_object *xs = input(list, size);
    if (shared) lean_inc(xs);
    lean_object *f = lean_alloc_closure((void *)callback, 1, 0);
    lean_object *erased = lean_box(0);
    visits = binds = pures = 0;
    stop = limit;
    bad = false;
    first = NULL;
    lean_object *result;
    switch (mode) {
    case sized_map:   result = omega_test_sized_map(erased, erased, dictionary(), xs, f); break;
    case monadic_map: result = omega_test_mono_map_m(erased, erased, dictionary(), xs, f); break;
    case pure_map:    result = omega_test_mono_map(erased, xs, f); break;
    default:          return 8;
    }
    bool stopped = limit <= size;
    size_t expected_pures = stopped ? 0 : (branch ? 2 : 1);
    if (bad || visits != (stopped ? limit : size)) return 1;
    if (mode != pure_map && (binds != visits || pures != expected_pures)) return 2;
    if (stopped) {
        if (!lean_is_scalar(result)) return 7;
    } else {
        bool same_array = !size || !mutate || !shared;
        if (mode != sized_map && !branch && ((result == xs) != same_array)) return 3;
        for (size_t i = 0; i < size; ++i) {
            if (value_at(list, result, i) != i + (mutate && i % 2 ? 10 : 0)) return 4;
            if (shared && value_at(list, xs, i) != i) return 5;
        }
        if (branch && (!first || first == result || value_at(list, first, 1) != 77)) return 6;
    }
    if (first) lean_dec(first);
    if (shared) lean_dec(xs);
    lean_dec(result);
    return 0;
}

int main(void) {
    lean_initialize_runtime_module();
    lean_object *init = initialize_ArrayBasicAuxConsumer(1);
    if (lean_io_result_is_error(init)) return 15;
    lean_dec(init);
    lean_io_mark_end_initialization();
#ifdef OMEGA_OFFICIAL
    const bool list = false;
#else
    const bool list = true;
#endif
    for (enum traversal mode = sized_map; mode <= pure_map; ++mode) {
        for (int shared = 0; shared < 2; ++shared) {
            for (int change = 0; change < 2; ++change) {
                mutate = change;
                branch = false;
                int error = check(list, mode, 0, shared, 9);
                if (!error) error = check(list, mode, 4, shared, 9);
                if (mode != pure_map && !error) {
                    error = check(list, mode, 4, shared, 2);
                    branch = true;
                    if (!error) error = check(list, mode, 2, shared, 9);
                }
                if (error) return error;
            }
        }
    }
    return 0;
}

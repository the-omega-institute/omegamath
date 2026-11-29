#pragma once
#include "sep_array.h"

/* The result of the native loop is converted before it reaches the original pure. */
static lean_obj_res omega_array_map_pure(lean_obj_arg pure, lean_obj_arg slots,
        lean_obj_arg original, lean_obj_arg type, lean_obj_arg values) {
    size_t size = lean_array_size(values);
    bool reuse = (uintptr_t)values == lean_unbox_usize(original) && lean_is_exclusive(slots);
    lean_dec(original);
    lean_object *tail = lean_box(0);
    for (size_t i = size; i > 0; --i) {
        lean_object *value = lean_array_get_core(values, i - 1);
        lean_inc(value);
        lean_object *cell = reuse ? lean_array_get_core(slots, i - 1) : lean_box(0);
        if (lean_is_scalar(cell)) cell = lean_alloc_ctor(1, 2, 0);
        else lean_array_set_core(slots, i - 1, lean_box(0));
        lean_ctor_set(cell, 0, value);
        lean_ctor_set(cell, 1, tail);
        tail = cell;
    }
    lean_dec(slots);
    lean_dec(values);
    return lean_apply_2(pure, type, tail);
}

/* Transfer input elements to the pinned array loop. Empty unique cells can be
   reused upon return whenever the pinned loop retains its input array. */
static lean_obj_res omega_array_map_prepare(lean_obj_arg monad, lean_obj_arg input,
        lean_object **converted) {
    size_t size = 0;
    for (lean_object *xs = input; !lean_is_scalar(xs); xs = lean_ctor_get(xs, 1)) ++size;
    lean_object *values = lean_alloc_array(size, size);
    lean_object *slots = lean_alloc_array(size, size);
    for (size_t i = 0; i < size; ++i) {
        lean_object *value = lean_ctor_get(input, 0);
        lean_object *tail = lean_ctor_get(input, 1);
        if (lean_is_exclusive(input)) {
            lean_ctor_set(input, 0, lean_box(0));
            lean_ctor_set(input, 1, lean_box(0));
            lean_array_set_core(slots, i, input);
        } else {
            lean_inc(value);
            lean_inc(tail);
            lean_dec(input);
            lean_array_set_core(slots, i, lean_box(0));
        }
        lean_array_set_core(values, i, value);
        input = tail;
    }
    lean_object *pure = lean_alloc_closure((void *)omega_array_map_pure, 5, 3);
    lean_object *original_pure = lean_ctor_get(lean_ctor_get(monad, 0), 1);
    lean_inc(original_pure);
    lean_closure_set(pure, 0, original_pure);
    lean_closure_set(pure, 1, slots);
    lean_closure_set(pure, 2, lean_box_usize((uintptr_t)values));
    lean_object *out = omega_array_with_pure(monad, pure);
    lean_dec(monad);
    *converted = values;
    return out;
}

/* Preserve the original strict array when the pinned map returns its elements
   pointer-for-pointer, including when a different owner still holds it. */
static lean_obj_res omega_array_mono_pure(lean_obj_arg pure, lean_obj_arg original,
        lean_obj_arg type, lean_obj_arg values) {
    size_t size = lean_array_size(values);
    size_t prefix = 0;
    lean_object *tail = original;
    for (size_t i = 0; i < size; ++i) {
        if (lean_ctor_get(tail, 0) != lean_array_get_core(values, i)) prefix = i + 1;
        tail = lean_ctor_get(tail, 1);
    }
    lean_object *result = original, *previous = NULL;
    tail = original;
    for (size_t i = 0; i < prefix; ++i) {
        lean_object *cell = tail;
        lean_object *next = lean_ctor_get(tail, 1);
        lean_object *value = lean_array_get_core(values, i);
        lean_inc(value);
        if (lean_is_exclusive(tail)) {
            lean_dec(lean_ctor_get(tail, 0));
        } else {
            lean_inc(next);
            lean_dec_ref(tail);
            cell = lean_alloc_ctor(1, 2, 0);
        }
        lean_ctor_set(cell, 0, value);
        lean_ctor_set(cell, 1, next);
        if (previous) lean_ctor_set(previous, 1, cell);
        else result = cell;
        previous = cell;
        tail = next;
    }
    lean_dec(values);
    return lean_apply_2(pure, type, result);
}

extern lean_obj_res l___private_Init_Data_Array_BasicAux_0__mapMonoMImp(
    lean_obj_arg, lean_obj_arg, lean_obj_arg, lean_obj_arg, lean_obj_arg);

static lean_obj_res omega_array_map_mono_m(lean_obj_arg monad, lean_obj_arg xs, lean_obj_arg f) {
    lean_object *pure = lean_ctor_get(lean_ctor_get(monad, 0), 1);
    lean_inc(pure);
    lean_inc(xs);
    lean_object *values = lean_array_mk(xs);
    lean_object *finish = lean_alloc_closure((void *)omega_array_mono_pure, 4, 2);
    lean_closure_set(finish, 0, pure);
    lean_closure_set(finish, 1, xs);
    lean_object *adapted = omega_array_with_pure(monad, finish);
    lean_dec(monad);
    return l___private_Init_Data_Array_BasicAux_0__mapMonoMImp(
        lean_box(0), lean_box(0), adapted, values, f);
}

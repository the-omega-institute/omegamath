#ifndef OMEGA_STRICT_STATE_H
#define OMEGA_STRICT_STATE_H
#include <lean/lean.h>

/* The strict ST.Out retains its payload and its world token. */
static inline lean_obj_res state_result(lean_obj_arg value, lean_obj_arg world) {
    lean_object *out = lean_alloc_ctor(0, 2, 0);
    lean_ctor_set(out, 0, value);
    lean_ctor_set(out, 1, world);
    return out;
}

#endif

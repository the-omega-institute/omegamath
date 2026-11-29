#include "literal_runtime.c"
#include "string_bootstrap_runtime.c"
#include "strict_array_set.h"
#include "array_map_runtime.h"
#include "task_runtime.c"
#include "promise_runtime.c"
#include "task_io_runtime.c"
#include "reference_runtime.c"
#include "syntax_position.h"
#include "strict_name.h"

extern lean_obj_res lean_system_platform_nbits(lean_obj_arg unit);

LEAN_EXPORT lean_obj_res omega_word_System_Platform_getNumBits(lean_obj_arg unit) {
    return lean_system_platform_nbits(unit);
}

LEAN_EXPORT lean_obj_res omega_word_mixHash(lean_obj_arg left, lean_obj_arg right) {
    uint64_t value = lean_uint64_mix_hash(lean_uint64_of_nat(left), lean_uint64_of_nat(right));
    lean_dec(left);
    lean_dec(right);
    return lean_uint64_to_nat(value);
}

extern lean_obj_res lean_string_pushn(lean_obj_arg, uint32_t, lean_obj_arg);
extern lean_obj_res lean_string_posof(lean_obj_arg, uint32_t);
extern lean_obj_res lean_string_offsetofpos(lean_obj_arg, lean_obj_arg);

LEAN_EXPORT lean_obj_res omega_word_String_Internal_pushn(lean_obj_arg text, lean_obj_arg c, lean_obj_arg n) {
    lean_object *alias;
    lean_object *s = omega_string_take_native(text, &alias);
    uint32_t cp = lean_uint32_of_nat(c);
    lean_dec(c);
    lean_object *result = lean_string_pushn(s, cp, n);
    if (alias) lean_dec_ref(alias);
    return omega_take_string(result);
}

LEAN_EXPORT lean_obj_res omega_word_String_Internal_posOf(lean_obj_arg text, lean_obj_arg c) {
    lean_object *s = omega_string_to_lean(text);
    uint32_t cp = lean_uint32_of_nat(c);
    lean_dec(text);
    lean_dec(c);
    return lean_string_posof(s, cp);
}

LEAN_EXPORT lean_obj_res omega_word_String_Internal_offsetOfPos(lean_obj_arg text, lean_obj_arg pos) {
    lean_object *s = omega_string_to_lean(text);
    lean_dec(text);
    return lean_string_offsetofpos(s, pos);
}

LEAN_EXPORT lean_obj_res omega_word_String_Internal_next(b_lean_obj_arg text, b_lean_obj_arg pos) {
    lean_object *s = omega_string_to_lean(text);
    lean_object *result = lean_string_utf8_next(s, pos);
    lean_dec(s);
    return result;
}

LEAN_EXPORT lean_obj_res omega_word_Nat_powMod(b_lean_obj_arg base, b_lean_obj_arg exponent, b_lean_obj_arg modulus) {
    return lean_nat_powmod(base, exponent, modulus);
}

LEAN_EXPORT lean_obj_res omega_word_Array_mapMono(lean_obj_arg xs, lean_obj_arg f) {
    return omega_array_list_map_mono(xs, f);
}

LEAN_EXPORT lean_obj_res omega_word_Array_mapMonoM(lean_obj_arg monad, lean_obj_arg xs, lean_obj_arg f) {
    return omega_array_map_mono_m(monad, xs, f);
}

LEAN_EXPORT lean_obj_res omega_word_Array_set(lean_obj_arg xs, b_lean_obj_arg i, lean_obj_arg value) {
    return omega_array_list_set_at(xs, lean_unbox(i), value);
}

LEAN_EXPORT lean_obj_res omega_word_Array_set_x21(lean_obj_arg xs, b_lean_obj_arg i, lean_obj_arg value) {
    return omega_array_list_set_bang(xs, i, value);
}

LEAN_EXPORT lean_obj_res omega_word_Array_swap(lean_obj_arg xs, b_lean_obj_arg i, b_lean_obj_arg j) {
    return omega_array_list_swap(xs, i, j);
}

extern uint8_t lean_system_platform_windows(lean_obj_arg);
extern uint8_t lean_system_platform_osx(lean_obj_arg);
extern uint8_t lean_system_platform_linux(lean_obj_arg);
extern uint8_t lean_system_platform_emscripten(lean_obj_arg);
extern uint32_t lean_internal_get_hardware_concurrency(lean_obj_arg);

LEAN_EXPORT uint8_t omega_word_System_Platform_getIsWindows(lean_obj_arg unit) {
    return lean_system_platform_windows(unit);
}

LEAN_EXPORT uint8_t omega_word_System_Platform_getIsOSX(lean_obj_arg unit) {
    return lean_system_platform_osx(unit);
}

LEAN_EXPORT uint8_t omega_word_System_Platform_getIsLinux(lean_obj_arg unit) {
    return lean_system_platform_linux(unit);
}

LEAN_EXPORT uint8_t omega_word_System_Platform_getIsEmscripten(lean_obj_arg unit) {
    return lean_system_platform_emscripten(unit);
}

LEAN_EXPORT lean_obj_res omega_word_System_Platform_getTarget(lean_obj_arg unit) {
    lean_object *native = lean_system_platform_target(unit);
    lean_object *target = omega_string_from_lean(native);
    lean_dec(native);
    return target;
}

LEAN_EXPORT lean_obj_res omega_word_System_Platform_Internal_getHardwareConcurrency(lean_obj_arg unit) {
    return lean_uint32_to_nat(lean_internal_get_hardware_concurrency(unit));
}

extern lean_obj_res l_Lean_Syntax_getHeadInfo_x3f(b_lean_obj_arg);
extern lean_obj_res l_Lean_Syntax_getTailPos_x3f(b_lean_obj_arg, uint8_t);

LEAN_EXPORT lean_obj_res omega_word_Lean_Syntax_getHeadInfo_x3f(lean_obj_arg syntax) {
    lean_object *result = omega_syntax_position(syntax, false, 0, l_Lean_Syntax_getHeadInfo_x3f, NULL);
    lean_dec(syntax);
    return result;
}

LEAN_EXPORT lean_obj_res omega_word_Lean_Syntax_getTailPos_x3f(lean_obj_arg syntax, uint8_t canonical) {
    lean_object *result = omega_syntax_position(syntax, true, canonical, NULL, l_Lean_Syntax_getTailPos_x3f);
    lean_dec(syntax);
    return result;
}

extern lean_obj_res l___private_Init_Dynamic_0__Dynamic_mkImpl(lean_obj_arg, lean_obj_arg, lean_obj_arg);
extern lean_obj_res l___private_Init_Dynamic_0__Dynamic_get_x3fImpl(lean_obj_arg, b_lean_obj_arg, b_lean_obj_arg);
extern lean_obj_res l___private_Init_Dynamic_0__Dynamic_typeNameImpl(b_lean_obj_arg);

LEAN_EXPORT lean_obj_res omega_word___private_OmegaInit_Dynamic_0__Omega_Dynamic_mkImpl(lean_obj_arg tag, lean_obj_arg value) {
    lean_object *name = omega_name_to_lean(tag);
    lean_dec(tag);
    return l___private_Init_Dynamic_0__Dynamic_mkImpl(lean_box(0), name, value);
}

LEAN_EXPORT lean_obj_res omega_word___private_OmegaInit_Dynamic_0__Omega_Dynamic_get_x3fImpl(lean_obj_arg value, lean_obj_arg tag) {
    lean_object *name = omega_name_to_lean(tag);
    lean_object *result = l___private_Init_Dynamic_0__Dynamic_get_x3fImpl(lean_box(0), value, name);
    lean_dec(name);
    lean_dec(value);
    lean_dec(tag);
    return result;
}

LEAN_EXPORT lean_obj_res omega_word___private_OmegaInit_Dynamic_0__Omega_Dynamic_typeNameImpl(lean_obj_arg value) {
    lean_object *name = l___private_Init_Dynamic_0__Dynamic_typeNameImpl(value);
    lean_object *result = omega_name_from_lean(name);
    lean_dec(name);
    lean_dec(value);
    return result;
}

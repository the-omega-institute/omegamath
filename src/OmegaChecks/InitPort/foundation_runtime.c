#include "literal_runtime.c"
#include "string_bootstrap_runtime.c"
#include "string_defs_runtime.c"
#include "strict_array_set.h"
#include "strict_float_array.h"
#include "float_bits.h"
#include "array_map_runtime.h"
#include "task_runtime.c"
#include "promise_runtime.c"
#include "task_io_runtime.c"
#include "base_io_runtime.c"
#define OMEGA_PATH_IO_FS
#include "path_io_runtime.c"
#include "path_io_errors.h"
#include "reference_runtime.c"
#include "random_runtime.h"
#include "share_common_runtime.c"
#include "syntax_position.h"
#include "strict_name.h"

/* Both strict syntax wrappers erase to their single field. These entry points own both arguments. */
#define OMEGA_SYNTAX_ARRAY_CAST(name) \
    LEAN_EXPORT lean_obj_res name(lean_obj_arg kinds, lean_obj_arg elements) { \
        lean_dec(kinds); \
        return elements; \
    }

OMEGA_SYNTAX_ARRAY_CAST(omega_word_Lean_TSyntaxArray_raw)
OMEGA_SYNTAX_ARRAY_CAST(omega_word_Lean_TSyntaxArray_rawImpl)
OMEGA_SYNTAX_ARRAY_CAST(omega_word_Lean_TSyntaxArray_mk)
OMEGA_SYNTAX_ARRAY_CAST(omega_word_Lean_TSyntaxArray_mkImpl)
#undef OMEGA_SYNTAX_ARRAY_CAST

LEAN_EXPORT lean_obj_res omega_word_ptrAddrUnsafe(b_lean_obj_arg value) {
    return lean_usize_to_nat(lean_ptr_addr(value));
}

extern lean_obj_res lean_sharecommon_quick(b_lean_obj_arg);

LEAN_EXPORT lean_obj_res omega_word_ShareCommon_shareCommon_x27(b_lean_obj_arg value) {
    return lean_sharecommon_quick(value);
}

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

LEAN_EXPORT lean_obj_res omega_word_Nat_powMod(b_lean_obj_arg base, b_lean_obj_arg exponent, b_lean_obj_arg modulus) {
    return lean_nat_powmod(base, exponent, modulus);
}

LEAN_EXPORT lean_obj_res omega_word_ByteArray_hash(b_lean_obj_arg bytes) {
    lean_object *native = omega_bytes_to_lean(bytes);
    uint64_t value = lean_byte_array_hash(native);
    lean_dec_ref(native);
    return lean_uint64_to_nat(value);
}

extern lean_obj_res lean_byte_array_copy_slice(b_lean_obj_arg, lean_obj_arg, lean_obj_arg,
                                                lean_obj_arg, lean_obj_arg, uint8_t);

LEAN_EXPORT lean_obj_res omega_word_ByteArray_copySlice(b_lean_obj_arg src, lean_obj_arg src_off,
        lean_obj_arg dest, lean_obj_arg dest_off, lean_obj_arg len, uint8_t exact) {
    lean_object *source = omega_bytes_to_lean(src);
    lean_object *alias;
    lean_object *target = omega_bytes_native_owner(dest, &alias);
    uintptr_t original = (uintptr_t)target;
    lean_object *copied = lean_byte_array_copy_slice(source, src_off, target, dest_off, len, exact);
    lean_dec_ref(source);
    if (alias) lean_dec_ref(alias);
    lean_object *result = omega_bytes_finish_update(dest, original, copied);
    lean_dec_ref(copied);
    return result;
}

LEAN_EXPORT lean_obj_res omega_word_ByteArray_markLinear(lean_obj_arg bytes) {
    return omega_bytes_mark(bytes);
}

LEAN_EXPORT lean_obj_res omega_word_ByteArray_propagateMark(b_lean_obj_arg source, lean_obj_arg bytes) {
    return lean_ctor_get_uint8(source, 3 * sizeof(void *)) ? omega_bytes_mark(bytes) : bytes;
}

LEAN_EXPORT lean_obj_res omega_word_ByteArray_set_x21(lean_obj_arg bytes, b_lean_obj_arg index, lean_obj_arg value) {
    lean_object *alias;
    lean_object *target = omega_bytes_native_owner(bytes, &alias);
    uintptr_t original = (uintptr_t)target;
    lean_object *updated = lean_byte_array_set(target, index, lean_uint8_of_nat(value));
    lean_dec(value);
    lean_obj_res result = omega_bytes_finish_update(bytes, original, updated);
    if (alias) lean_dec_ref(alias);
    lean_dec_ref(updated);
    return result;
}

LEAN_EXPORT lean_obj_res omega_word_ByteArray_get_x21(b_lean_obj_arg bytes, b_lean_obj_arg index) {
    if (!lean_is_scalar(index) || lean_unbox(index) >= omega_bytes_size(bytes)) return lean_box(0);
    lean_object *xs = lean_ctor_get(bytes, 0);
    for (size_t i = lean_unbox(index); i > 0; --i) xs = lean_ctor_get(xs, 1);
    lean_object *byte = lean_ctor_get(xs, 0);
    lean_inc(byte);
    return byte;
}

LEAN_EXPORT lean_obj_res omega_word_Float_toString(lean_obj_arg value) {
    lean_object *native = lean_float_to_string(omega_float_from_nat_bits(value));
    lean_dec(value);
    lean_object *result = omega_string_from_lean(native);
    lean_dec(native);
    return result;
}

LEAN_EXPORT lean_obj_res omega_word_FloatArray_mk(lean_obj_arg data) {
    return omega_float_array_wrap_list(data);
}

LEAN_EXPORT lean_obj_res omega_word_FloatArray_emptyWithCapacity(b_lean_obj_arg capacity) {
    return omega_float_array_empty(capacity);
}

LEAN_EXPORT lean_obj_res omega_word_FloatArray_get_x21(b_lean_obj_arg xs, b_lean_obj_arg index) {
    return omega_float_list_get(lean_ctor_get(xs, 0), index);
}

LEAN_EXPORT lean_obj_res omega_word_FloatArray_set_x21(lean_obj_arg xs, b_lean_obj_arg index, lean_obj_arg value) {
    return omega_float_array_set(xs, index, value);
}

LEAN_EXPORT lean_obj_res omega_word_FloatArray_set(lean_obj_arg xs, b_lean_obj_arg index, lean_obj_arg value) {
    return omega_float_array_set(xs, index, value);
}

LEAN_EXPORT lean_obj_res omega_word_FloatArray_uset(lean_obj_arg xs, lean_obj_arg index, lean_obj_arg value) {
    return omega_float_array_uset(xs, index, value);
}

LEAN_EXPORT lean_obj_res omega_word_FloatArray_push(lean_obj_arg xs, lean_obj_arg value) {
    return omega_float_array_push(xs, value);
}

LEAN_EXPORT lean_obj_res omega_word_FloatArray_markLinear(lean_obj_arg xs) {
    return omega_float_array_mark(xs);
}

LEAN_EXPORT lean_obj_res omega_word_FloatArray_propagateMark(b_lean_obj_arg src, lean_obj_arg dst) {
    return omega_float_array_propagate(src, dst);
}

LEAN_EXPORT lean_obj_res omega_word_Array_mapMono(lean_obj_arg xs, lean_obj_arg f) {
    return omega_array_list_map_mono(xs, f);
}

LEAN_EXPORT lean_obj_res omega_word_Array_mapMonoM(lean_obj_arg monad, lean_obj_arg xs, lean_obj_arg f) {
    return omega_array_map_mono_m(monad, xs, f);
}

LEAN_EXPORT b_lean_obj_res omega_word_Array_ugetBorrowed(b_lean_obj_arg xs, lean_obj_arg index) {
    b_lean_obj_arg cell = omega_array_list_at(xs, index);
    lean_dec(index);
    return lean_ctor_get(cell, 0);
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

LEAN_EXPORT lean_obj_res omega_word___private_OmegaInit_Meta_Defs_0__Omega_Lean_version_getMajor(lean_obj_arg unit) {
    return lean_version_get_major(unit);
}

LEAN_EXPORT lean_obj_res omega_word___private_OmegaInit_Meta_Defs_0__Omega_Lean_version_getMinor(lean_obj_arg unit) {
    return lean_version_get_minor(unit);
}

LEAN_EXPORT lean_obj_res omega_word___private_OmegaInit_Meta_Defs_0__Omega_Lean_version_getPatch(lean_obj_arg unit) {
    return lean_version_get_patch(unit);
}

extern lean_obj_res l_Lean_getGithash___boxed(lean_obj_arg);

LEAN_EXPORT lean_obj_res omega_word_Lean_getGithash(lean_obj_arg unit) {
    lean_object *native_string = l_Lean_getGithash___boxed(unit);
    lean_obj_res result = omega_string_from_lean(native_string);
    lean_dec(native_string);
    return result;
}

LEAN_EXPORT uint8_t omega_word_Lean_version_getIsRelease(lean_obj_arg unit) {
    return lean_version_get_is_release(unit);
}

LEAN_EXPORT lean_obj_res omega_word_Lean_version_getSpecialDesc(lean_obj_arg unit) {
    lean_object *native_string = lean_version_get_special_desc(unit);
    lean_obj_res result = omega_string_from_lean(native_string);
    lean_dec(native_string);
    return result;
}

LEAN_EXPORT uint8_t omega_word_Lean_Internal_isStage0(lean_obj_arg unit) {
    return lean_internal_is_stage0(unit);
}

extern uint8_t lean_internal_has_llvm_backend(lean_obj_arg);

LEAN_EXPORT uint8_t omega_word_Lean_Internal_hasLLVMBackend(lean_obj_arg unit) {
    return lean_internal_has_llvm_backend(unit);
}

extern lean_obj_res l_Lean_Macro_mkMethodsImp(b_lean_obj_arg);
extern lean_obj_res l_Lean_Macro_getMethodsImp(b_lean_obj_arg, lean_obj_arg);

LEAN_EXPORT lean_obj_res omega_word_Lean_Macro_mkMethods(lean_obj_arg methods) {
    lean_obj_res result = l_Lean_Macro_mkMethodsImp(methods);
    lean_dec(methods);
    return result;
}

LEAN_EXPORT lean_obj_res omega_word_Lean_Macro_getMethods(lean_obj_arg context, lean_obj_arg state) {
    lean_obj_res result = l_Lean_Macro_getMethodsImp(context, state);
    lean_dec(context);
    return result;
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

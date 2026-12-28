#include <lean/lean.h>
#ifndef OMEGA_OFFICIAL
#include "../strict_string.h"
#endif

extern void lean_initialize_runtime_module(void);
extern lean_obj_res initialize_PlatformConsumer(uint8_t);
extern uint8_t lean_system_platform_windows(lean_obj_arg);
extern uint8_t lean_system_platform_osx(lean_obj_arg);
extern uint8_t lean_system_platform_linux(lean_obj_arg);
extern uint8_t lean_system_platform_emscripten(lean_obj_arg);
extern uint32_t lean_internal_get_hardware_concurrency(lean_obj_arg);
extern lean_obj_res lean_system_platform_nbits(lean_obj_arg);

extern lean_obj_res omega_checked_platform_flags(lean_obj_arg);
extern lean_obj_res omega_checked_platform_cached_flags(lean_obj_arg);
extern lean_obj_res omega_checked_platform_target(lean_obj_arg);
extern lean_obj_res omega_checked_platform_cached_target(lean_obj_arg);
extern lean_obj_res omega_checked_platform_threads(lean_obj_arg);
extern lean_obj_res omega_checked_platform_bits(lean_obj_arg);

static uint8_t target_matches(lean_obj_arg value, b_lean_obj_arg expected) {
#ifndef OMEGA_OFFICIAL
    lean_object *native = omega_string_to_lean(value);
    lean_dec(value);
    value = native;
#endif
    uint8_t equal = lean_string_dec_eq(value, expected);
    lean_dec(value);
    return equal;
}

int main(void) {
    lean_initialize_runtime_module();
    lean_object *init = initialize_PlatformConsumer(1);
    if (!lean_io_result_is_ok(init)) return 1;
    lean_dec(init);
    lean_io_mark_end_initialization();
    lean_object *u = lean_box(0);
    size_t flags = lean_system_platform_windows(u) + 2 * lean_system_platform_osx(u) +
        4 * lean_system_platform_linux(u) + 8 * lean_system_platform_emscripten(u);
    if (lean_unbox(omega_checked_platform_flags(u)) != flags ||
        lean_unbox(omega_checked_platform_cached_flags(u)) != flags) return 2;
    lean_object *expected = lean_system_platform_target(u);
    if (!target_matches(omega_checked_platform_target(u), expected) ||
        !target_matches(omega_checked_platform_cached_target(u), expected)) return 3;
    lean_dec(expected);
    lean_object *actual_threads = omega_checked_platform_threads(u);
    lean_object *native_threads = lean_uint32_to_nat(lean_internal_get_hardware_concurrency(u));
    uint8_t same_threads = lean_nat_dec_eq(actual_threads, native_threads);
    lean_dec(actual_threads);
    lean_dec(native_threads);
    if (!same_threads) return 4;
    size_t bits = lean_unbox(omega_checked_platform_bits(u));
    return bits == lean_unbox(lean_system_platform_nbits(u)) && (bits == 32 || bits == 64) ? 0 : 5;
}

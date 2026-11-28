#include "literal_runtime.c"
#include "string_bootstrap_runtime.c"

extern lean_obj_res lean_system_platform_nbits(lean_obj_arg unit);

LEAN_EXPORT lean_obj_res omega_word_System_Platform_getNumBits(lean_obj_arg unit) {
    return lean_system_platform_nbits(unit);
}

LEAN_EXPORT lean_obj_res omega_word_Nat_powMod(b_lean_obj_arg base, b_lean_obj_arg exponent, b_lean_obj_arg modulus) {
    return lean_nat_powmod(base, exponent, modulus);
}

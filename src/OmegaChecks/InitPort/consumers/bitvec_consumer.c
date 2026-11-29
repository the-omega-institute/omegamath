#include "../strict_string.h"

extern void lean_initialize_runtime_module(void);
extern lean_obj_res initialize_BitVecConsumer(uint8_t);
extern lean_obj_res omega_test_bitvec_hash(lean_obj_arg, lean_obj_arg);
extern lean_obj_res omega_test_bitvec_string(lean_obj_arg, lean_obj_arg);

int main(void) {
    lean_initialize_runtime_module();
    lean_object *initialized = initialize_BitVecConsumer(1);
    if (lean_io_result_is_error(initialized)) return 1;
    lean_dec(initialized);
    lean_io_mark_end_initialization();

    /* 2^64 + 7 uses both words at width 65. */
    lean_object *hash = omega_test_bitvec_hash(lean_box(65), lean_cstr_to_nat("18446744073709551623"));
    bool same_hash = lean_uint64_of_nat(hash) == lean_uint64_mix_hash(7, 1);
    lean_dec(hash);
    if (!same_hash) return 2;

    lean_object *raw = omega_test_bitvec_string(lean_box(9), lean_box(11));
    lean_object *text = omega_string_to_lean(raw);
    lean_object *expected = lean_mk_string("0x00b#9");
    bool same_text = lean_string_eq(text, expected);
    lean_dec(expected);
    lean_dec(text);
    lean_dec(raw);
    return same_text ? 0 : 3;
}

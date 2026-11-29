#include <lean/lean.h>
#include <stdbool.h>

extern void lean_initialize_runtime_module(void);
extern lean_object *initialize_UIntBasicConsumer(uint8_t);
extern lean_object *omega_test_unsigned_conversions(lean_obj_arg);
extern lean_object *omega_test_unsigned_arithmetic(lean_obj_arg, lean_obj_arg);

static bool matches(lean_obj_arg xs, const uint64_t *values, size_t count) {
    b_lean_obj_arg cursor = xs;
    bool equal = true;
    for (size_t i = 0; i < count && equal; ++i) {
        if (lean_is_scalar(cursor)) {
            equal = false;
            break;
        }
        lean_object *expected = lean_uint64_to_nat(values[i]);
        equal = lean_nat_dec_eq(lean_ctor_get(cursor, 0), expected);
        lean_dec(expected);
        cursor = lean_ctor_get(cursor, 1);
    }
    equal = equal && lean_is_scalar(cursor);
    lean_dec(xs);
    return equal;
}

static uint64_t clamp(uint64_t low, bool overflow, uint64_t limit) {
    return overflow || low > limit ? limit : low;
}

static bool conversions(lean_obj_arg n, uint64_t low, bool overflow) {
    uint64_t expected[] = {
        (uint8_t)low, (uint16_t)low, (uint32_t)low, low, (size_t)low,
        clamp(low, overflow, UINT8_MAX), clamp(low, overflow, UINT16_MAX),
        clamp(low, overflow, UINT32_MAX), clamp(low, overflow, UINT64_MAX),
        clamp(low, overflow, SIZE_MAX),
        (uint8_t)low, (uint16_t)low, (uint32_t)low, (uint32_t)low, (uint16_t)low, (uint8_t)low
    };
    return matches(omega_test_unsigned_conversions(n), expected, sizeof expected / sizeof *expected);
}

int main(void) {
    lean_initialize_runtime_module();
    lean_object *ok = initialize_UIntBasicConsumer(1);
    if (lean_io_result_is_error(ok)) return 1;
    lean_dec(ok);
    lean_io_mark_end_initialization();
    const uint64_t values[] = {0, 1, 254, 255, 256, 65535, 65536,
                               UINT32_MAX, UINT64_C(1) << 32, UINT64_MAX - 1, UINT64_MAX};
    const size_t count = sizeof values / sizeof *values;
    for (size_t i = 0; i < count; ++i) {
        uint64_t a = values[i];
        if (!conversions(lean_uint64_to_nat(a), a, false)) return 2;
        for (size_t j = 0; j < count; ++j) {
            uint64_t b = values[j];
            size_t u = (size_t)a, v = (size_t)b;
            uint64_t expected[] = {(uint32_t)(a+b), (uint32_t)(a-b), u+v, u-v, u<v, u<=v};
            lean_object *actual = omega_test_unsigned_arithmetic(lean_uint64_to_nat(a), lean_uint64_to_nat(b));
            if (!matches(actual, expected, sizeof expected / sizeof *expected)) return 3;
        }
    }
    if (!conversions(lean_cstr_to_nat("18446744073709551616"), 0, true)) return 4;
    if (!conversions(lean_cstr_to_nat("1208925819614629174706213"), 37, true)) return 5;
    return 0;
}

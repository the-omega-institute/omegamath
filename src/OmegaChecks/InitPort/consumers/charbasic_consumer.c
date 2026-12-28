#include <lean/lean.h>
#include <stdbool.h>

extern void lean_initialize_runtime_module(void);
extern lean_object *initialize_CharBasicConsumer(uint8_t);
extern lean_object *omega_test_char_codes(lean_obj_arg);
extern lean_object *omega_test_char_classes(lean_obj_arg);

static bool matches(lean_obj_arg values, const unsigned *expected, unsigned count) {
    b_lean_obj_arg cursor = values;
    bool equal = true;
    for (unsigned i = 0; i < count && equal; ++i) {
        equal = !lean_is_scalar(cursor) && lean_unbox(lean_ctor_get(cursor, 0)) == expected[i];
        if (equal) cursor = lean_ctor_get(cursor, 1);
    }
    equal = equal && lean_is_scalar(cursor);
    lean_dec(values);
    return equal;
}

static bool check(unsigned input) {
    unsigned c = (input < 0xd800 || (input > 0xdfff && input < 0x110000)) ? input : 0;
    bool upper = 'A' <= c && c <= 'Z';
    bool lower = 'a' <= c && c <= 'z';
    bool digit = '0' <= c && c <= '9';
    unsigned codes[] = {c, upper ? c + 32 : c, lower ? c - 32 : c, c & 255, input & 255};
    unsigned classes[] = {c == ' ' || c == '\t' || c == '\n' || c == '\r', upper, lower, upper || lower,
                          digit, digit || ('A' <= c && c <= 'F') || ('a' <= c && c <= 'f'),
                          upper || lower || digit};
    return matches(omega_test_char_codes(lean_unsigned_to_nat(input)), codes, 5)
        && matches(omega_test_char_classes(lean_unsigned_to_nat(input)), classes, 7);
}

int main(void) {
    lean_initialize_runtime_module();
    lean_object *ok = initialize_CharBasicConsumer(1);
    if (lean_io_result_is_error(ok)) return 1;
    lean_dec(ok);
    lean_io_mark_end_initialization();
    for (unsigned c = 0; c <= 256; ++c)
        if (!check(c)) return 2;
    const unsigned boundaries[] = {0x7ff, 0x800, 0xd7ff, 0xd800, 0xdfff, 0xe000, 0xffff, 0x10000,
                                   0x1f642, 0x10ffff, 0x110000, UINT32_MAX};
    for (unsigned i = 0; i < sizeof boundaries / sizeof *boundaries; ++i)
        if (!check(boundaries[i])) return 3;
    return 0;
}

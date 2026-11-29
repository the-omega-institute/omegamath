#include <lean/lean.h>

extern void lean_initialize_runtime_module(void);
extern lean_object *initialize_PosRawConsumer(uint8_t);
extern lean_object *omega_test_raw_offset(lean_obj_arg, lean_obj_arg);
extern lean_object *omega_test_raw_distance(lean_obj_arg, lean_obj_arg);
extern lean_object *omega_test_raw_byte(lean_obj_arg, lean_obj_arg);

int main(void) {
    lean_initialize_runtime_module();
    lean_object *init = initialize_PosRawConsumer(1);
    if (lean_io_result_is_error(init)) return 1;
    lean_dec(init);
    lean_io_mark_end_initialization();

    for (unsigned i = 0; i < 32; ++i) {
        for (unsigned j = 0; j < 32; ++j) {
            if (lean_unbox(omega_test_raw_offset(lean_box(i), lean_box(j))) != j) return 2;
            unsigned distance = j >= i ? j - i : 0;
            if (lean_unbox(omega_test_raw_distance(lean_box(i), lean_box(j))) != distance) return 3;
        }
    }

    const struct { unsigned code, length, bytes[4]; } cases[] = {
        {0, 1, {0}}, {0x7f, 1, {0x7f}}, {0x80, 2, {0xc2, 0x80}},
        {0x7ff, 2, {0xdf, 0xbf}}, {0x800, 3, {0xe0, 0xa0, 0x80}},
        {0xd7ff, 3, {0xed, 0x9f, 0xbf}}, {0xd800, 1, {0}},
        {0xe000, 3, {0xee, 0x80, 0x80}}, {0xffff, 3, {0xef, 0xbf, 0xbf}},
        {0x10000, 4, {0xf0, 0x90, 0x80, 0x80}},
        {0x10ffff, 4, {0xf4, 0x8f, 0xbf, 0xbf}}, {0x110000, 1, {0}}
    };
    for (unsigned c = 0; c < sizeof cases / sizeof *cases; ++c) {
        for (unsigned i = 0; i <= 5; ++i) {
            unsigned expected = i < cases[c].length ? cases[c].bytes[i] : 256;
            if (lean_unbox(omega_test_raw_byte(lean_box(cases[c].code), lean_box(i))) != expected) return 4;
        }
    }
    return 0;
}

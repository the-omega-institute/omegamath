#include <lean/lean.h>

extern void lean_initialize_runtime_module(void);
extern lean_obj_res initialize_SplitOnConsumer(uint8_t);
extern lean_obj_res omega_test_split_predicate(lean_obj_arg);
extern lean_obj_res omega_test_split_element(lean_obj_arg);

static lean_obj_res cons(lean_obj_arg head, lean_obj_arg tail) {
    lean_object *cell = lean_alloc_ctor(1, 2, 0);
    lean_ctor_set(cell, 0, head);
    lean_ctor_set(cell, 1, tail);
    return cell;
}

/* A set bit marks a separator. Repeat the mask for the long-list cases. */
static unsigned value(unsigned i, unsigned mask) {
    return (mask & (1u << (i % 8))) ? 0 : i + 1;
}

static bool check(unsigned length, unsigned mask, lean_obj_res (*split)(lean_obj_arg)) {
    lean_object *input = lean_box(0);
    for (unsigned i = length; i > 0; --i)
        input = cons(lean_box(value(i - 1, mask)), input);
    lean_object *result = split(input);
    lean_object *parts = result;
    unsigned i = 0;
    bool valid = true;
    for (;;) {
        if (lean_is_scalar(parts)) { valid = false; break; }
        lean_object *part = lean_ctor_get(parts, 0);
        parts = lean_ctor_get(parts, 1);
        while (i < length && value(i, mask) != 0) {
            if (lean_is_scalar(part) || lean_unbox(lean_ctor_get(part, 0)) != value(i, mask)) {
                valid = false;
                break;
            }
            part = lean_ctor_get(part, 1);
            ++i;
        }
        if (!valid || !lean_is_scalar(part)) { valid = false; break; }
        if (i == length) break;
        ++i;
    }
    valid = valid && lean_is_scalar(parts);
    lean_dec(result);
    return valid;
}

int main(void) {
    lean_initialize_runtime_module();
    lean_object *ok = initialize_SplitOnConsumer(1);
    if (lean_io_result_is_error(ok)) return 1;
    lean_dec(ok);
    lean_io_mark_end_initialization();
    for (unsigned length = 0; length <= 8; ++length) {
        for (unsigned mask = 0; mask < (1u << length); ++mask) {
            if (!check(length, mask, omega_test_split_predicate)) return 2;
            if (!check(length, mask, omega_test_split_element)) return 3;
        }
    }
    const unsigned masks[] = {0, 255, 51};
    for (unsigned i = 0; i < 3; ++i) {
        if (!check(250000, masks[i], omega_test_split_predicate)) return 4;
        if (!check(250000, masks[i], omega_test_split_element)) return 5;
    }
    return 0;
}

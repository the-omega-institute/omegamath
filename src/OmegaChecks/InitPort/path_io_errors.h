
static lean_obj_res strict_io_error(b_lean_obj_arg error) {
    unsigned tag = lean_obj_tag(error);
    switch (tag) {
    case 0:
    case 12:
    case 13:
    case 14:
    case 15:
    case 16:
    {
        lean_object *out = lean_alloc_ctor(tag, 3, 0);
        lean_ctor_set(out, 0, strict_option_string(lean_ctor_get(error, 0)));
        lean_ctor_set(out, 1, omega_nat_from_uint64(lean_ctor_get_uint32(error, 2 * sizeof(void*) + 0)));
        lean_ctor_set(out, 2, omega_string_from_lean(lean_ctor_get(error, 1)));
        return out;
    }
    case 1:
    case 2:
    case 3:
    case 4:
    case 5:
    case 6:
    case 7:
    case 8:
    case 9:
    {
        lean_object *out = lean_alloc_ctor(tag, 2, 0);
        lean_ctor_set(out, 0, omega_nat_from_uint64(lean_ctor_get_uint32(error, 1 * sizeof(void*) + 0)));
        lean_ctor_set(out, 1, omega_string_from_lean(lean_ctor_get(error, 0)));
        return out;
    }
    case 10:
    case 11:
    {
        lean_object *out = lean_alloc_ctor(tag, 3, 0);
        lean_ctor_set(out, 0, omega_string_from_lean(lean_ctor_get(error, 0)));
        lean_ctor_set(out, 1, omega_nat_from_uint64(lean_ctor_get_uint32(error, 2 * sizeof(void*) + 0)));
        lean_ctor_set(out, 2, omega_string_from_lean(lean_ctor_get(error, 1)));
        return out;
    }
    case 17:
    {
        return lean_box(tag);
    }
    case 18:
    {
        lean_object *out = lean_alloc_ctor(tag, 1, 0);
        lean_ctor_set(out, 0, omega_string_from_lean(lean_ctor_get(error, 0)));
        return out;
    }
    default: lean_internal_panic_unreachable();
    }
}

static lean_obj_res native_io_error(b_lean_obj_arg error) {
    unsigned tag = lean_obj_tag(error);
    switch (tag) {
    case 0:
    case 12:
    case 13:
    case 14:
    case 15:
    case 16:
    {
        lean_object *out = lean_alloc_ctor(tag, 2, 4);
        lean_ctor_set(out, 0, native_option_string(lean_ctor_get(error, 0)));
        lean_ctor_set_uint32(out, 2 * sizeof(void*) + 0, lean_uint32_of_nat(lean_ctor_get(error, 1)));
        lean_ctor_set(out, 1, omega_string_to_lean(lean_ctor_get(error, 2)));
        return out;
    }
    case 1:
    case 2:
    case 3:
    case 4:
    case 5:
    case 6:
    case 7:
    case 8:
    case 9:
    {
        lean_object *out = lean_alloc_ctor(tag, 1, 4);
        lean_ctor_set_uint32(out, 1 * sizeof(void*) + 0, lean_uint32_of_nat(lean_ctor_get(error, 0)));
        lean_ctor_set(out, 0, omega_string_to_lean(lean_ctor_get(error, 1)));
        return out;
    }
    case 10:
    case 11:
    {
        lean_object *out = lean_alloc_ctor(tag, 2, 4);
        lean_ctor_set(out, 0, omega_string_to_lean(lean_ctor_get(error, 0)));
        lean_ctor_set_uint32(out, 2 * sizeof(void*) + 0, lean_uint32_of_nat(lean_ctor_get(error, 1)));
        lean_ctor_set(out, 1, omega_string_to_lean(lean_ctor_get(error, 2)));
        return out;
    }
    case 17:
    {
        return lean_box(tag);
    }
    case 18:
    {
        lean_object *out = lean_alloc_ctor(tag, 1, 0);
        lean_ctor_set(out, 0, omega_string_to_lean(lean_ctor_get(error, 0)));
        return out;
    }
    default: lean_internal_panic_unreachable();
    }
}

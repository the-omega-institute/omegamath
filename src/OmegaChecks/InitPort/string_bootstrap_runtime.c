#include "strict_string.h"

static lean_obj_res omega_take_string(lean_obj_arg native) {
    lean_object *result = omega_string_from_lean(native);
    lean_dec(native);
    return result;
}

LEAN_EXPORT lean_obj_res omega_string_push(lean_obj_arg bytes, lean_obj_arg scalar) {
    lean_object *alias;
    lean_object *s = omega_string_take_native(bytes, &alias);
    uint32_t c = lean_uint32_of_nat(scalar);
    lean_dec(scalar);
    s = lean_string_push(s, c);
    if (alias) lean_dec_ref(alias);
    return omega_take_string(s);
}

LEAN_EXPORT lean_obj_res omega_string_length(b_lean_obj_arg bytes) {
    lean_object *s = omega_string_to_lean(bytes);
    lean_object *length = lean_string_length(s);
    lean_dec(s);
    return length;
}

LEAN_EXPORT lean_obj_res omega_string_append(lean_obj_arg left, b_lean_obj_arg right) {
    lean_object *alias;
    lean_object *a = omega_string_take_native(left, &alias);
    lean_object *b = omega_string_to_lean(right);
    lean_object *joined = lean_string_append(a, b);
    if (alias) lean_dec_ref(alias);
    lean_dec(b);
    return omega_take_string(joined);
}

LEAN_EXPORT lean_obj_res omega_string_extract(b_lean_obj_arg bytes, b_lean_obj_arg start, b_lean_obj_arg stop) {
    lean_object *s = omega_string_to_lean(bytes);
    lean_object *slice = lean_string_utf8_extract(s, start, stop);
    lean_dec(s);
    return omega_take_string(slice);
}

extern uint8_t lean_string_isempty(lean_obj_arg);
extern lean_obj_res lean_string_foldl(lean_obj_arg, lean_obj_arg, lean_obj_arg);

LEAN_EXPORT uint8_t omega_string_is_empty(lean_obj_arg bytes) {
    lean_object *text = omega_string_to_lean(bytes);
    lean_dec(bytes);
    return lean_string_isempty(text);
}

LEAN_EXPORT lean_obj_res omega_string_foldl(lean_obj_arg f, lean_obj_arg init, lean_obj_arg bytes) {
    lean_object *step = lean_alloc_closure((void *)omega_string_fold_step, 3, 1);
    lean_closure_set(step, 0, f);
    lean_object *text = omega_string_to_lean(bytes);
    lean_object *acc = omega_string_to_lean(init);
    lean_dec(bytes);
    lean_dec(init);
    return omega_take_string(lean_string_foldl(step, acc, text));
}

extern uint8_t lean_string_contains(lean_obj_arg, uint32_t);

LEAN_EXPORT uint8_t omega_string_contains(lean_obj_arg text, lean_obj_arg c) {
    lean_object *alias;
    lean_object *s = omega_string_take_native(text, &alias);
    uint32_t scalar = lean_uint32_of_nat(c);
    lean_dec(c);
    uint8_t result = lean_string_contains(s, scalar);
    if (alias) lean_dec_ref(alias);
    return result;
}

extern lean_obj_res lean_string_pushn(lean_obj_arg, uint32_t, lean_obj_arg);
extern lean_obj_res lean_string_posof(lean_obj_arg, uint32_t);
extern lean_obj_res lean_string_offsetofpos(lean_obj_arg, lean_obj_arg);

LEAN_EXPORT lean_obj_res omega_string_pushn(lean_obj_arg text, lean_obj_arg c, lean_obj_arg n) {
    lean_object *alias;
    lean_object *s = omega_string_take_native(text, &alias);
    uint32_t cp = lean_uint32_of_nat(c);
    lean_dec(c);
    lean_object *result = lean_string_pushn(s, cp, n);
    if (alias) lean_dec_ref(alias);
    return omega_take_string(result);
}

LEAN_EXPORT lean_obj_res omega_string_pos_of(lean_obj_arg text, lean_obj_arg c) {
    lean_object *s = omega_string_to_lean(text);
    uint32_t cp = lean_uint32_of_nat(c);
    lean_dec(text);
    lean_dec(c);
    return lean_string_posof(s, cp);
}

LEAN_EXPORT lean_obj_res omega_string_offset_of_pos(lean_obj_arg text, lean_obj_arg pos) {
    lean_object *s = omega_string_to_lean(text);
    lean_dec(text);
    return lean_string_offsetofpos(s, pos);
}

LEAN_EXPORT uint8_t omega_string_at_end(b_lean_obj_arg bytes, b_lean_obj_arg pos) {
    lean_object *s = omega_string_to_lean(bytes);
    uint8_t result = lean_string_utf8_at_end(s, pos);
    lean_dec(s);
    return result;
}

LEAN_EXPORT lean_obj_res omega_string_internal_next(b_lean_obj_arg text, b_lean_obj_arg pos) {
    lean_object *s = omega_string_to_lean(text);
    lean_object *result = lean_string_utf8_next(s, pos);
    lean_dec(s);
    return result;
}

#ifndef OMEGA_GENERATED_STRING_BOOTSTRAP
extern uint8_t lean_string_any(lean_object *, lean_object *);

LEAN_EXPORT uint8_t omega_word_String_Internal_any(lean_obj_arg a0, lean_obj_arg a1) {
  lean_object *alias0;
  lean_object *string0 = omega_string_take_native(a0, &alias0);
  lean_object *cb1 = lean_alloc_closure((void *)omega_string_predicate, 2, 1);
  lean_closure_set(cb1, 0, a1);
  uint8_t r = lean_string_any(string0, cb1);
  if (alias0) lean_dec_ref(alias0);
  return r;
}

LEAN_EXPORT lean_obj_res omega_word_String_Internal_getUTF8Byte(b_lean_obj_arg a0, lean_obj_arg a1) {
  lean_object *string0 = omega_string_to_lean(a0);
  lean_obj_res r = lean_uint8_to_nat(lean_string_get_byte_fast(string0, a1));
  lean_dec(string0);
  lean_dec(a1);
  return r;
}

LEAN_EXPORT lean_obj_res omega_word_String_Internal_ugetUTF8Byte(b_lean_obj_arg text, lean_obj_arg index) {
  lean_object *string = omega_string_to_lean(text);
  size_t offset = lean_usize_of_nat_mk(index);
  uint8_t byte = lean_string_uget_byte_fast(string, offset);
  lean_dec(string);
  return lean_uint8_to_nat(byte);
}

LEAN_EXPORT lean_obj_res omega_word_String_Internal_get(b_lean_obj_arg a0, b_lean_obj_arg a1) {
  lean_object *string0 = omega_string_to_lean(a0);
  lean_obj_res r = lean_uint32_to_nat(lean_string_utf8_get(string0, a1));
  lean_dec(string0);
  return r;
}

extern uint8_t lean_string_isprefixof(lean_object *, lean_object *);

LEAN_EXPORT uint8_t omega_word_String_Internal_isPrefixOf(lean_obj_arg a0, lean_obj_arg a1) {
  lean_object *alias0;
  lean_object *string0 = omega_string_take_native(a0, &alias0);
  lean_object *alias1;
  lean_object *string1 = omega_string_take_native(a1, &alias1);
  uint8_t r = lean_string_isprefixof(string0, string1);
  if (alias0) lean_dec_ref(alias0);
  if (alias1) lean_dec_ref(alias1);
  return r;
}

extern uint8_t lean_substring_all(lean_object *, lean_object *);

LEAN_EXPORT uint8_t omega_word_Substring_Raw_Internal_all(lean_obj_arg a0, lean_obj_arg a1) {
  lean_object *slice0 = omega_convert_substring(a0, omega_string_to_lean);
  lean_object *cb1 = lean_alloc_closure((void *)omega_string_predicate, 2, 1);
  lean_closure_set(cb1, 0, a1);
  uint8_t r = lean_substring_all(slice0, cb1);
  lean_dec(a0);
  return r;
}

extern lean_object * lean_substring_drop(lean_object *, lean_object *);

LEAN_EXPORT lean_obj_res omega_word_Substring_Raw_Internal_drop(lean_obj_arg a0, lean_obj_arg a1) {
  lean_object *slice0 = omega_convert_substring(a0, omega_string_to_lean);
  lean_object *native_slice = lean_substring_drop(slice0, a1);
  lean_obj_res r = omega_convert_substring(native_slice, omega_string_from_lean);
  lean_dec(a0);
  lean_dec(native_slice);
  return r;
}

extern lean_obj_res lean_string_intercalate(lean_obj_arg, lean_obj_arg);

LEAN_EXPORT lean_obj_res omega_word_String_Internal_intercalate(lean_obj_arg separator, lean_obj_arg strings) {
    lean_object *native_separator = omega_string_to_lean(separator);
    lean_object *native_strings = omega_string_list_to_lean(strings);
    lean_dec(separator);
    lean_dec(strings);
    return omega_take_string(lean_string_intercalate(native_separator, native_strings));
}

extern lean_object * lean_string_capitalize(lean_object *);

LEAN_EXPORT lean_obj_res omega_word_String_Internal_capitalize(lean_obj_arg a0) {
  lean_object *alias0;
  lean_object *string0 = omega_string_take_native(a0, &alias0);
  lean_object *native_string = lean_string_capitalize(string0);
  lean_obj_res r = omega_string_from_lean(native_string);
  if (alias0) lean_dec_ref(alias0);
  lean_dec(native_string);
  return r;
}


extern lean_object * lean_string_drop(lean_object *, lean_object *);

LEAN_EXPORT lean_obj_res omega_word_String_Internal_drop(lean_obj_arg a0, lean_obj_arg a1) {
  lean_object *alias0;
  lean_object *string0 = omega_string_take_native(a0, &alias0);
  lean_object *native_string = lean_string_drop(string0, a1);
  lean_obj_res r = omega_string_from_lean(native_string);
  if (alias0) lean_dec_ref(alias0);
  lean_dec(native_string);
  return r;
}


extern lean_object * lean_string_dropright(lean_object *, lean_object *);

LEAN_EXPORT lean_obj_res omega_word_String_Internal_dropRight(lean_obj_arg a0, lean_obj_arg a1) {
  lean_object *alias0;
  lean_object *string0 = omega_string_take_native(a0, &alias0);
  lean_object *native_string = lean_string_dropright(string0, a1);
  lean_obj_res r = omega_string_from_lean(native_string);
  if (alias0) lean_dec_ref(alias0);
  lean_dec(native_string);
  return r;
}


extern uint32_t lean_string_front(lean_object *);

LEAN_EXPORT lean_obj_res omega_word_String_Internal_front(lean_obj_arg a0) {
  lean_object *alias0;
  lean_object *string0 = omega_string_take_native(a0, &alias0);
  lean_obj_res r = lean_uint32_to_nat(lean_string_front(string0));
  if (alias0) lean_dec_ref(alias0);
  return r;
}


extern lean_object * lean_string_nextwhile(lean_object *, lean_object *, lean_object *);

LEAN_EXPORT lean_obj_res omega_word_String_Internal_nextWhile(lean_obj_arg a0, lean_obj_arg a1, lean_obj_arg a2) {
  lean_object *alias0;
  lean_object *string0 = omega_string_take_native(a0, &alias0);
  lean_object *cb1 = lean_alloc_closure((void *)omega_string_predicate, 2, 1);
  lean_closure_set(cb1, 0, a1);
  lean_obj_res r = lean_string_nextwhile(string0, cb1, a2);
  if (alias0) lean_dec_ref(alias0);
  return r;
}


extern lean_object * lean_string_trim(lean_object *);

LEAN_EXPORT lean_obj_res omega_word_String_Internal_trim(lean_obj_arg a0) {
  lean_object *alias0;
  lean_object *string0 = omega_string_take_native(a0, &alias0);
  lean_object *native_string = lean_string_trim(string0);
  lean_obj_res r = omega_string_from_lean(native_string);
  if (alias0) lean_dec_ref(alias0);
  lean_dec(native_string);
  return r;
}

extern lean_object * lean_string_pos_min(lean_object *, lean_object *);

LEAN_EXPORT lean_obj_res omega_word_String_Pos_Raw_Internal_min(lean_obj_arg a0, lean_obj_arg a1) {
  lean_obj_res r = lean_string_pos_min(a0, a1);
  return r;
}

extern lean_object * lean_string_pos_sub(lean_object *, lean_object *);

LEAN_EXPORT lean_obj_res omega_word_String_Pos_Raw_Internal_sub(lean_obj_arg a0, lean_obj_arg a1) {
  lean_obj_res r = lean_string_pos_sub(a0, a1);
  return r;
}


extern uint8_t lean_substring_beq(lean_object *, lean_object *);

LEAN_EXPORT uint8_t omega_word_Substring_Raw_Internal_beq(lean_obj_arg a0, lean_obj_arg a1) {
  lean_object *slice0 = omega_convert_substring(a0, omega_string_to_lean);
  lean_object *slice1 = omega_convert_substring(a1, omega_string_to_lean);
  uint8_t r = lean_substring_beq(slice0, slice1);
  lean_dec(a0);
  lean_dec(a1);
  return r;
}


extern lean_object * lean_substring_extract(lean_object *, lean_object *, lean_object *);

LEAN_EXPORT lean_obj_res omega_word_Substring_Raw_Internal_extract(lean_obj_arg a0, lean_obj_arg a1, lean_obj_arg a2) {
  lean_object *slice0 = omega_convert_substring(a0, omega_string_to_lean);
  lean_object *native_slice = lean_substring_extract(slice0, a1, a2);
  lean_obj_res r = omega_convert_substring(native_slice, omega_string_from_lean);
  lean_dec(a0);
  lean_dec(native_slice);
  return r;
}


extern uint32_t lean_substring_front(lean_object *);

LEAN_EXPORT lean_obj_res omega_word_Substring_Raw_Internal_front(lean_obj_arg a0) {
  lean_object *slice0 = omega_convert_substring(a0, omega_string_to_lean);
  lean_obj_res r = lean_uint32_to_nat(lean_substring_front(slice0));
  lean_dec(a0);
  return r;
}


extern uint32_t lean_substring_get(lean_object *, lean_object *);

LEAN_EXPORT lean_obj_res omega_word_Substring_Raw_Internal_get(lean_obj_arg a0, lean_obj_arg a1) {
  lean_object *slice0 = omega_convert_substring(a0, omega_string_to_lean);
  lean_obj_res r = lean_uint32_to_nat(lean_substring_get(slice0, a1));
  lean_dec(a0);
  return r;
}


extern uint8_t lean_substring_isempty(lean_object *);

LEAN_EXPORT uint8_t omega_word_Substring_Raw_Internal_isEmpty(lean_obj_arg a0) {
  lean_object *slice0 = omega_convert_substring(a0, omega_string_to_lean);
  uint8_t r = lean_substring_isempty(slice0);
  lean_dec(a0);
  return r;
}


extern lean_object * lean_substring_prev(lean_object *, lean_object *);

LEAN_EXPORT lean_obj_res omega_word_Substring_Raw_Internal_prev(lean_obj_arg a0, lean_obj_arg a1) {
  lean_object *slice0 = omega_convert_substring(a0, omega_string_to_lean);
  lean_obj_res r = lean_substring_prev(slice0, a1);
  lean_dec(a0);
  return r;
}


extern lean_object * lean_substring_takewhile(lean_object *, lean_object *);

LEAN_EXPORT lean_obj_res omega_word_Substring_Raw_Internal_takeWhile(lean_obj_arg a0, lean_obj_arg a1) {
  lean_object *slice0 = omega_convert_substring(a0, omega_string_to_lean);
  lean_object *cb1 = lean_alloc_closure((void *)omega_string_predicate, 2, 1);
  lean_closure_set(cb1, 0, a1);
  lean_object *native_slice = lean_substring_takewhile(slice0, cb1);
  lean_obj_res r = omega_convert_substring(native_slice, omega_string_from_lean);
  lean_dec(a0);
  lean_dec(native_slice);
  return r;
}


extern lean_object * lean_substring_tostring(lean_object *);

LEAN_EXPORT lean_obj_res omega_word_Substring_Raw_Internal_toString(lean_obj_arg a0) {
  lean_object *slice0 = omega_convert_substring(a0, omega_string_to_lean);
  lean_object *native_string = lean_substring_tostring(slice0);
  lean_obj_res r = omega_string_from_lean(native_string);
  lean_dec(a0);
  lean_dec(native_string);
  return r;
}
#endif

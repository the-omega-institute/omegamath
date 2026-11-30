#include "strict_state.h"
#include "strict_string.h"
#include "profile_io.h"

extern uint8_t lean_io_initializing(void);
extern lean_obj_res lean_io_get_num_heartbeats(void);
extern lean_obj_res lean_io_set_heartbeats(lean_obj_arg);
extern lean_obj_res lean_io_mono_ms_now(void);
extern lean_obj_res lean_io_mono_nanos_now(void);
extern uint32_t lean_io_process_get_pid(void);
extern uint64_t lean_io_get_tid(void);
extern lean_obj_res l_IO_sleep(uint32_t);
extern lean_obj_res lean_io_timeit(b_lean_obj_arg, lean_obj_arg);
extern lean_obj_res lean_io_allocprof(b_lean_obj_arg, lean_obj_arg);

LEAN_EXPORT lean_obj_res omega_word_dbgSleep(lean_obj_arg duration, lean_obj_arg action) {
    uint32_t ms = lean_uint32_of_nat(duration);
    lean_dec(duration);
    return lean_dbg_sleep(ms, action);
}

LEAN_EXPORT lean_obj_res omega_word_IO_initializing(lean_obj_arg world) {
    return state_result(lean_box(lean_io_initializing()), world);
}

LEAN_EXPORT lean_obj_res omega_word_IO_getNumHeartbeats(lean_obj_arg world) {
    return state_result(lean_io_get_num_heartbeats(), world);
}

LEAN_EXPORT lean_obj_res omega_word_IO_setNumHeartbeats(lean_obj_arg count, lean_obj_arg world) {
    return state_result(lean_io_set_heartbeats(count), world);
}

LEAN_EXPORT lean_obj_res omega_word_IO_monoMsNow(lean_obj_arg world) {
    return state_result(lean_io_mono_ms_now(), world);
}

LEAN_EXPORT lean_obj_res omega_word_IO_monoNanosNow(lean_obj_arg world) {
    return state_result(lean_io_mono_nanos_now(), world);
}

LEAN_EXPORT lean_obj_res omega_word_IO_Process_getPID(lean_obj_arg world) {
    return state_result(lean_uint32_to_nat(lean_io_process_get_pid()), world);
}

LEAN_EXPORT lean_obj_res omega_word_IO_getTID(lean_obj_arg world) {
    return state_result(lean_uint64_to_nat(lean_io_get_tid()), world);
}

LEAN_EXPORT lean_obj_res omega_word_IO_sleep(lean_obj_arg duration, lean_obj_arg world) {
    uint32_t ms = lean_uint32_of_nat(duration);
    lean_dec(duration);
    return state_result(l_IO_sleep(ms), world);
}

static lean_obj_res profile_io(lean_obj_res (*measure)(b_lean_obj_arg, lean_obj_arg),
                               b_lean_obj_arg message, lean_obj_arg action, lean_obj_arg world) {
    lean_object *label = omega_string_to_lean(message);
    lean_object *thunk = lean_alloc_closure((void *)omega_profile_action, 3, 2);
    lean_closure_set(thunk, 0, action);
    lean_closure_set(thunk, 1, world);
    lean_object *result = measure(label, thunk);
    lean_dec(label);
    return omega_profile_result(result);
}

LEAN_EXPORT lean_obj_res omega_word_timeit(b_lean_obj_arg message, lean_obj_arg action, lean_obj_arg world) {
    return profile_io(lean_io_timeit, message, action, world);
}

LEAN_EXPORT lean_obj_res omega_word_allocprof(b_lean_obj_arg message, lean_obj_arg action, lean_obj_arg world) {
    return profile_io(lean_io_allocprof, message, action, world);
}

#include "strict_state.h"

extern lean_obj_res lean_io_promise_new(void);
extern lean_obj_res lean_io_promise_resolve(lean_obj_arg value, b_lean_obj_arg promise);

extern uint8_t l_IO_Promise_isResolved___redArg(b_lean_obj_arg promise);


LEAN_EXPORT lean_obj_res omega_io_promise_new(lean_obj_arg state) {
    return state_result(lean_io_promise_new(), state);
}

LEAN_EXPORT lean_obj_res omega_io_promise_resolve(
    lean_obj_arg value, b_lean_obj_arg promise, lean_obj_arg state) {
    return state_result(lean_io_promise_resolve(value, promise), state);
}

LEAN_EXPORT lean_obj_res omega_io_promise_is_resolved(lean_obj_arg promise, lean_obj_arg state) {
    uint8_t finished = l_IO_Promise_isResolved___redArg(promise);
    lean_dec(promise);
    return state_result(lean_box(finished), state);
}

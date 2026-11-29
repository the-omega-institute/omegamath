module
prelude
public import OmegaInit.Task

namespace Omega

@[export omega_test_task_list_default]
public def listDefault (tasks : List (Task (Option Nat))) : Task (List (Option Nat)) :=
  Task.mapList (fun xs => xs) tasks

@[export omega_test_task_list_sync]
public def listSync (tasks : List (Task (Option Nat))) : Task (List (Option Nat)) :=
  Task.mapList (fun xs => xs) tasks (sync := Bool.true)

@[export omega_test_task_list_priority]
public def listPriority (tasks : List (Task (Option Nat))) : Task (List (Option Nat)) :=
  Task.mapList (fun xs => xs) tasks Task.Priority.dedicated

@[export omega_test_task_list_chain]
public def defaultChain (a : Nat) : Nat :=
  (Task.bind (Task.spawn (fun _ => a)) (fun n => Task.map Nat.succ (Task.pure n))).get

end Omega

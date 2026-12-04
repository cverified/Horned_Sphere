(* ========================================================================= *)
(* Trace the whole development and its audit with HOLTrace (holtrace-save    *)
(* mode).  Run in the repository root, in a HOL Light session started from   *)
(* a HOLTrace-patched HOL Light with HOLTRACE_SAVE set to the output file;   *)
(* see holtrace/README.md or holtrace/run_holtrace.sh.                       *)
(* ========================================================================= *)

needs "Multivariate/moretop.ml";;
Printf.printf "LIBRARY_DONE cpu=%.0f\n%!" (Sys.time());;
loadt "make.ml";;
Printf.printf "DEVELOPMENT_DONE cpu=%.0f\n%!" (Sys.time());;
loadt "audit/make.ml";;
Printf.printf "AUDIT_DONE cpu=%.0f\n%!" (Sys.time());;

(* Name every theorem bound in the session, then the main theorems.        *)

needs "update_database.ml";;
update_database();;
Printf.printf "THEOREMS_LISTED %d\n" (List.length !theorems);;
let horned_name_fail = ref 0;;
List.iter
  (fun p -> try holtrace_nameonethm p with Failure _ -> incr horned_name_fail)
  (List.rev !theorems);;
Printf.printf "NAMES_FAILED %d\n" !horned_name_fail;;
List.iter holtrace_nameonethm
 ["THEOREM_2_6", THEOREM_2_6; "THEOREM_3_10", THEOREM_3_10;
  "THEOREM_3_11", THEOREM_3_11; "THEOREM_3_12", THEOREM_3_12;
  "THEOREM_4_3", THEOREM_4_3; "THEOREM_5_11", THEOREM_5_11;
  "THEOREM_5_12", THEOREM_5_12; "WILD_SPHERE_EXISTS", WILD_SPHERE_EXISTS;
  "WILD_EMBEDDING_EXISTS", WILD_EMBEDDING_EXISTS];;
holtrace_stop();;
Printf.printf "AXIOMS_COUNT %d\n" (List.length (axioms()));;
Printf.printf "TRACE_DONE cpu=%.0f\n%!" (Sys.time());;

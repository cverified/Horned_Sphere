(* ========================================================================= *)
(* Replay a trace of the development through HOL Light's kernel, and check   *)
(* the main theorems against their statements, written out here.  Run in the *)
(* repository root in a session of the HOLTrace-installed HOL Light, WITHOUT *)
(* HOLTRACE_SAVE; the trace file is $HORNED_TRACE.                           *)
(*                                                                           *)
(* The library is loaded normally first.  The replay then MATCHES every      *)
(* constant of the trace that already exists in the session: the kernel      *)
(* checks that the definition in the trace is alpha-equivalent to the        *)
(* session's.  So the restored WILD_SPHERE_EXISTS, whose statement has only  *)
(* constants of the library, is about exactly the library's notions.  The    *)
(* constants of the development are created from the trace.                  *)
(* ========================================================================= *)

needs "Multivariate/moretop.ml";;
Printf.printf "PRE_RESTORE cpu=%.0f axioms=%d\n%!"
  (Sys.time()) (List.length (axioms()));;

(* previousthms = []: HOL Light binds a few names twice (for instance dist *)
(* and the DIST_ lemmas in realax.ml and Multivariate/vectors.ml), so the  *)
(* names are compared separately below.                                    *)

let horned_trace_file =
  try Sys.getenv "HORNED_TRACE" with Not_found -> "horned_sphere.50";;
holtrace_restore_allownew [] horned_trace_file;;
Printf.printf "RESTORED cpu=%.0f axioms=%d\n%!"
  (Sys.time()) (List.length (axioms()));;

(* As in src/s1-standard.ml, arithmetic is real unless the types say       *)
(* otherwise.                                                              *)

prioritize_real();;

let horned_restored_check (name,stmt) =
  let th = holtrace_restore_name2thm name in
  Printf.printf "RESTORED_CHECK %s hyps=%d concl_as_stated=%b\n%!"
    name (List.length (hyp th)) (aconv (concl th) stmt);;

List.iter horned_restored_check
 ["WILD_SPHERE_EXISTS",
  `?S:real^3->bool.
        S homeomorphic sphere(vec 0:real^3,&1) /\
        ~simply_connected(outside S) /\
        ~(?h h'. homeomorphism ((:real^3),(:real^3)) (h,h') /\
                 IMAGE h S = sphere(vec 0,&1))`;
  "WILD_EMBEDDING_EXISTS",
  `?f:real^3->real^3.
        f continuous_on sphere(vec 0,&1) /\
        (!x y. x IN sphere(vec 0,&1) /\ y IN sphere(vec 0,&1) /\ f x = f y
               ==> x = y) /\
        ~simply_connected(outside(IMAGE f (sphere(vec 0,&1)))) /\
        ~(?h h'. homeomorphism ((:real^3),(:real^3)) (h,h') /\
                 !x. x IN sphere(vec 0,&1) ==> h(f x) = x)`;
  "THEOREM_5_12",
  `horned = sysphere exA (genP exs exP) /\
   horned homeomorphic sphere(vec 0:real^3,&1) /\
   ~simply_connected(outside horned) /\
   ~(?h h'. homeomorphism ((:real^3),(:real^3)) (h,h') /\
            IMAGE h horned = sphere(vec 0,&1))`;
  "THEOREM_2_6",
  `!A P C G gA g.
        system A P C G /\ coherent A P C gA g
        ==> (?Finv. homeomorphism (stdM,sysphere A P) (paramF G gA g,Finv)) /\
            sysphere A P homeomorphic sphere(vec 0:real^3,&1) /\
            sysphere A P = sysS A P UNION IMAGE (paramF G gA g) stdK /\
            IMAGE (paramF G gA g) stdK INTER sysS A P = {}`;
  "THEOREM_3_10",
  `!A P C G L D a theta theta0 gamma.
        hooked A P C G L D a theta theta0 gamma
        ==> ~nullhomotopic_in ((:real^3) DIFF sysphere A P) gamma`;
  "THEOREM_3_11",
  `!A P C G L D a theta theta0 gamma.
        hooked A P C G L D a theta theta0 gamma /\
        ~(IMAGE gamma circle INTER outside(A UNION G []) = {})
        ==> ~simply_connected(outside(sysphere A P))`;
  "THEOREM_3_12",
  `!A P C G L D a theta theta0 gamma.
        hooked A P C G L D a theta theta0 gamma
        ==> ~(?h h'. homeomorphism ((:real^3),(:real^3)) (h,h') /\
                     IMAGE h (sysphere A P) = sphere(vec 0,&1))`;
  "THEOREM_4_3",
  `!G L D C P A s s' a theta theta0 gamma.
        template G L D C P A s s' a theta theta0 gamma
        ==> hooked A (genP s P) (genC s C) (genG s G) (genL s L) (genD s D)
                   (gena s' a) (gentheta s' theta) theta0 gamma`;
  "THEOREM_5_11",
  `template exG exL exD exC exP exA exs exsinv exa extheta extheta0 exgamma`];;

let horned_same = ref 0 and horned_diff = ref [] and horned_absent = ref 0;;
List.iter (fun (n,th) ->
    match (try Some (holtrace_restore_name2thm n) with _ -> None) with
    | None -> incr horned_absent
    | Some th' -> if equals_thm th th' then incr horned_same
                  else horned_diff := n :: !horned_diff) !theorems;;
Printf.printf "NAME_COMPARE same=%d different=%d absent=%d\n%!"
  !horned_same (List.length !horned_diff) !horned_absent;;
List.iter (fun n -> Printf.printf "NAME_DIFFERENT %s\n" n) !horned_diff;;
List.iter
  (fun th -> print_string ("AXIOM " ^ string_of_term (concl th) ^ "\n"))
  (axioms());;
print_string "REPLAY_DONE\n";;

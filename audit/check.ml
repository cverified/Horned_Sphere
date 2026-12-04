(* ========================================================================= *)
(* Load the development and the audit, and print the audit results: each     *)
(* theorem below has no hypotheses and concludes exactly the statement       *)
(* written out here; the definitions of the development on which the final   *)
(* theorem depends use no choice operator; and the only axioms are HOL       *)
(* Light's three standard ones (ETA_AX, SELECT_AX, INFINITY_AX).             *)
(* ========================================================================= *)

loadt "audit/make.ml";;

WILD_SPHERE_EXISTS;;
WILD_EMBEDDING_EXISTS;;
ROUND_SPHERE_TAME;;
HORNED_OUTSIDE_PATH_CONNECTED;;
HORNED_OUTSIDE_LOOP;;

let horned_audit_check (name,th,stmt) =
  Printf.printf "%-29s hypotheses %d  conclusion as stated: %b\n"
    name (List.length (hyp th)) (aconv (concl th) stmt);;

List.iter horned_audit_check
 ["WILD_SPHERE_EXISTS", WILD_SPHERE_EXISTS,
  `?S:real^3->bool.
        S homeomorphic sphere(vec 0:real^3,&1) /\
        ~simply_connected(outside S) /\
        ~(?h h'. homeomorphism ((:real^3),(:real^3)) (h,h') /\
                 IMAGE h S = sphere(vec 0,&1))`;
  "WILD_EMBEDDING_EXISTS", WILD_EMBEDDING_EXISTS,
  `?f:real^3->real^3.
        f continuous_on sphere(vec 0,&1) /\
        (!x y. x IN sphere(vec 0,&1) /\ y IN sphere(vec 0,&1) /\ f x = f y
               ==> x = y) /\
        ~simply_connected(outside(IMAGE f (sphere(vec 0,&1)))) /\
        ~(?h h'. homeomorphism ((:real^3),(:real^3)) (h,h') /\
                 !x. x IN sphere(vec 0,&1) ==> h(f x) = x)`;
  "ROUND_SPHERE_TAME", ROUND_SPHERE_TAME,
  `simply_connected(outside(sphere(vec 0:real^3,&1))) /\
   ?h h'. homeomorphism ((:real^3),(:real^3)) (h,h') /\
          IMAGE h (sphere(vec 0:real^3,&1)) = sphere(vec 0,&1)`;
  "HORNED_OUTSIDE_PATH_CONNECTED", HORNED_OUTSIDE_PATH_CONNECTED,
  `~(outside horned = {}) /\ path_connected(outside horned)`;
  "HORNED_OUTSIDE_LOOP", HORNED_OUTSIDE_LOOP,
  `?p. path p /\ path_image p SUBSET outside horned /\
       pathfinish p = pathstart p /\
       ~homotopic_paths (outside horned) p
                        (linepath(pathstart p,pathstart p))`];;

let horned_explicit_check (name,th) =
  let ds = horned_dependencies (concl th) in
  Printf.printf "%-12s depends on %d definitions of the development, %s: %b\n"
    name (length ds) "none with the choice operator"
    (not (exists horned_uses_choice ds));;

List.iter horned_explicit_check
 ["THEOREM_5_11", THEOREM_5_11; "THEOREM_5_12", THEOREM_5_12];;

(* All definitions of Sections 4 and 5: those from tlo, the first one in    *)
(* src/s4-templates.ml, on.                                                 *)

let ds =
  let rec newer ths =
    match ths with
      [] -> failwith "Sections 4 and 5"
    | th::oths -> if fst(dest_const(lhs(concl th))) = "tlo" then [th]
                  else th::newer oths in
  newer (definitions()) in
let deps = horned_dependencies (list_mk_conj (map concl ds)) in
Printf.printf "%s %d definitions; with those they depend on, %d, %s: %b\n"
  "Sections 4 and 5 make" (length ds) (length deps)
  "none with the choice operator" (not (exists horned_uses_choice deps));;

let horned_names ths =
  itlist (fun th s -> " " ^ fst(dest_const(lhs(concl th))) ^ s) ths "";;

let ds = horned_dependencies `horned` in
Printf.printf "horned depends on %d definitions of the development:%s\n"
  (length ds) (horned_names ds);;

let ds = horned_development_definitions() in
Printf.printf "DEFINITIONS %d, with the choice operator:%s\n"
  (length ds) (horned_names (filter horned_uses_choice ds));;

Printf.printf "AXIOMS_COUNT %d\n" (List.length (axioms()));;
List.iter
  (fun th -> print_string ("AXIOM " ^ string_of_term (concl th) ^ "\n"))
  (axioms());;
print_string "HORNED_SPHERE_AUDIT_CHECK_DONE\n";;

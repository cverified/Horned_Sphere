(* ========================================================================= *)
(* Alexander's horned sphere: an audit of the final theorem THEOREM_5_12.    *)
(* See audit/README.md.                                                      *)
(* ========================================================================= *)

needs "src/s5-example.ml";;

(* ------------------------------------------------------------------------- *)
(* The theorem in the notions of the HOL Light library alone: there is a     *)
(* wild sphere in R^3.  No constant of the development occurs in it.         *)
(* ------------------------------------------------------------------------- *)

let WILD_SPHERE_EXISTS = prove
 (`?S:real^3->bool.
        S homeomorphic sphere(vec 0:real^3,&1) /\
        ~simply_connected(outside S) /\
        ~(?h h'. homeomorphism ((:real^3),(:real^3)) (h,h') /\
                 IMAGE h S = sphere(vec 0,&1))`,
  EXISTS_TAC `horned` THEN REWRITE_TAC[THEOREM_5_12]);;

(* ------------------------------------------------------------------------- *)
(* The same for embeddings, as in the textbooks: an embedding f of the       *)
(* 2-sphere in R^3 is tame if a homeomorphism h of R^3 onto itself has       *)
(* h(f(x)) = x on the sphere, and wild otherwise.                            *)
(* ------------------------------------------------------------------------- *)

let WILD_EMBEDDING_EXISTS = prove
 (`?f:real^3->real^3.
        f continuous_on sphere(vec 0,&1) /\
        (!x y. x IN sphere(vec 0,&1) /\ y IN sphere(vec 0,&1) /\ f x = f y
               ==> x = y) /\
        ~simply_connected(outside(IMAGE f (sphere(vec 0,&1)))) /\
        ~(?h h'. homeomorphism ((:real^3),(:real^3)) (h,h') /\
                 !x. x IN sphere(vec 0,&1) ==> h(f x) = x)`,
  MP_TAC THEOREM_5_12 THEN REWRITE_TAC[homeomorphic; homeomorphism] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `g:real^3->real^3` (X_CHOOSE_THEN `f:real^3->real^3`
     STRIP_ASSUME_TAC)) MP_TAC) THEN
  STRIP_TAC THEN EXISTS_TAC `f:real^3->real^3` THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[NOT_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`h:real^3->real^3`; `h':real^3->real^3`] THEN
  STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPECL
   [`h:real^3->real^3`; `h':real^3->real^3`] o
   REWRITE_RULE[NOT_EXISTS_THM]) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(fun th ->
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM th]) THEN
  REWRITE_TAC[GSYM IMAGE_o] THEN MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC `IMAGE (\x:real^3. x) (sphere(vec 0,&1))` THEN
  CONJ_TAC THENL [MATCH_MP_TAC IMAGE_EQ THEN ASM_REWRITE_TAC[o_THM];
                  REWRITE_TAC[IMAGE_ID]]);;

(* ------------------------------------------------------------------------- *)
(* The two negative properties are not vacuous: the round sphere has         *)
(* neither of them.  Its outside is simply connected, and the identity of    *)
(* R^3 takes it onto itself.                                                 *)
(* ------------------------------------------------------------------------- *)

let ROUND_SPHERE_TAME = prove
 (`simply_connected(outside(sphere(vec 0:real^3,&1))) /\
   ?h h'. homeomorphism ((:real^3),(:real^3)) (h,h') /\
          IMAGE h (sphere(vec 0:real^3,&1)) = sphere(vec 0,&1)`,
  CONJ_TAC THENL
   [SUBGOAL_THEN `outside(sphere(vec 0:real^3,&1)) = {x | &1 < norm x}`
     (fun th -> REWRITE_TAC[th; OUTER_SIMPLY_CONNECTED]) THEN
    REWRITE_TAC[OUTSIDE_SPHERE; EXTENSION; IN_DIFF; IN_UNIV; IN_CBALL_0;
                IN_ELIM_THM; REAL_NOT_LE];
    MAP_EVERY EXISTS_TAC [`\x:real^3. x`; `\x:real^3. x`] THEN
    REWRITE_TAC[HOMEOMORPHISM_ID; IMAGE_ID]]);;

(* ------------------------------------------------------------------------- *)
(* The outside of the horned sphere is not simply connected because of a     *)
(* loop: it is nonempty and path connected, and it has a loop that is not    *)
(* null-homotopic with its base point fixed.  So its fundamental group is    *)
(* not trivial.                                                              *)
(* ------------------------------------------------------------------------- *)

let HORNED_OUTSIDE_PATH_CONNECTED = prove
 (`~(outside horned = {}) /\ path_connected(outside horned)`,
  SUBGOAL_THEN `compact(horned:real^3->bool)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`horned:real^3->bool`; `sphere(vec 0:real^3,&1)`]
      HOMEOMORPHIC_COMPACTNESS) THEN
    REWRITE_TAC[THEOREM_5_12; COMPACT_SPHERE];
    ALL_TAC] THEN
  ASM_SIMP_TAC[OUTSIDE_BOUNDED_NONEMPTY; COMPACT_IMP_BOUNDED] THEN
  MATCH_MP_TAC CONNECTED_OPEN_PATH_CONNECTED THEN
  ASM_SIMP_TAC[OPEN_OUTSIDE; COMPACT_IMP_CLOSED; CONNECTED_OUTSIDE;
               COMPACT_IMP_BOUNDED; DIMINDEX_3; ARITH]);;

let HORNED_OUTSIDE_LOOP = prove
 (`?p. path p /\ path_image p SUBSET outside horned /\
       pathfinish p = pathstart p /\
       ~homotopic_paths (outside horned) p
                        (linepath(pathstart p,pathstart p))`,
  MP_TAC THEOREM_5_12 THEN
  REWRITE_TAC[SIMPLY_CONNECTED_EQ_CONTRACTIBLE_PATH;
              HORNED_OUTSIDE_PATH_CONNECTED] THEN
  MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The example is explicit (Section 6.2 of the blueprint): every definition  *)
(* of the development on which THEOREM_5_12 depends is an explicit term,     *)
(* without the choice operator.  A constant defined by a specification, as   *)
(* recursive definitions are, would also be caught, since                    *)
(* new_specification defines it with the choice operator.  definitions()     *)
(* lists the definitions with the most recent first, and those of the        *)
(* development start with supnorm, the first one in src/s1-standard.ml.      *)
(* ------------------------------------------------------------------------- *)

let horned_development_definitions () =
  let rec newer ths =
    match ths with
      [] -> failwith "horned_development_definitions"
    | th::oths -> if fst(dest_const(lhs(concl th))) = "supnorm" then [th]
                  else th::newer oths in
  newer (definitions());;

let horned_constants tm =
  setify (map (fst o dest_const) (find_terms is_const tm));;

let horned_dependencies tm =
  let devdefs = horned_development_definitions() in
  let defs = map (fun th -> fst(dest_const(lhs(concl th))),th) devdefs in
  let rec close seen cs =
    match cs with
      [] -> seen
    | c::ocs ->
        if mem c seen then close seen ocs else
        try let th = assoc c defs in
            close (c::seen) (horned_constants(rhs(concl th)) @ ocs)
        with Failure _ -> close seen ocs in
  let deps = close [] (horned_constants tm) in
  filter (fun th -> mem (fst(dest_const(lhs(concl th)))) deps) devdefs;;

let horned_uses_choice th = mem "@" (horned_constants(rhs(concl th)));;

(* ========================================================================= *)
(* Load the development and print its main results.  Each theorem below      *)
(* must have no hypotheses and conclude exactly (up to the names of bound    *)
(* variables) the statement written out here, and the only axioms must be    *)
(* HOL Light's three standard ones (ETA_AX, SELECT_AX, INFINITY_AX).         *)
(* ========================================================================= *)

loadt "make.ml";;

THEOREM_5_12;;
THEOREM_2_6;;
THEOREM_3_10;;
THEOREM_3_11;;
THEOREM_3_12;;
THEOREM_4_3;;
THEOREM_5_11;;

let horned_check (name,th,stmt) =
  Printf.printf "%-12s hypotheses %d  conclusion as stated in check.ml: %b\n"
    name (List.length (hyp th)) (aconv (concl th) stmt);;

List.iter horned_check
 ["THEOREM_5_12", THEOREM_5_12,
  `horned = sysphere exA (genP exs exP) /\
   horned homeomorphic sphere(vec 0:real^3,&1) /\
   ~simply_connected(outside horned) /\
   ~(?h h'. homeomorphism ((:real^3),(:real^3)) (h,h') /\
            IMAGE h horned = sphere(vec 0,&1))`;
  "THEOREM_2_6", THEOREM_2_6,
  `!A P C G gA g.
        system A P C G /\ coherent A P C gA g
        ==> (?Finv. homeomorphism (stdM,sysphere A P) (paramF G gA g,Finv)) /\
            sysphere A P homeomorphic sphere(vec 0:real^3,&1) /\
            sysphere A P = sysS A P UNION IMAGE (paramF G gA g) stdK /\
            IMAGE (paramF G gA g) stdK INTER sysS A P = {}`;
  "THEOREM_3_10", THEOREM_3_10,
  `!A P C G L D a theta theta0 gamma.
        hooked A P C G L D a theta theta0 gamma
        ==> ~nullhomotopic_in ((:real^3) DIFF sysphere A P) gamma`;
  "THEOREM_3_11", THEOREM_3_11,
  `!A P C G L D a theta theta0 gamma.
        hooked A P C G L D a theta theta0 gamma /\
        ~(IMAGE gamma circle INTER outside(A UNION G []) = {})
        ==> ~simply_connected(outside(sysphere A P))`;
  "THEOREM_3_12", THEOREM_3_12,
  `!A P C G L D a theta theta0 gamma.
        hooked A P C G L D a theta theta0 gamma
        ==> ~(?h h'. homeomorphism ((:real^3),(:real^3)) (h,h') /\
                     IMAGE h (sysphere A P) = sphere(vec 0,&1))`;
  "THEOREM_4_3", THEOREM_4_3,
  `!G L D C P A s s' a theta theta0 gamma.
        template G L D C P A s s' a theta theta0 gamma
        ==> hooked A (genP s P) (genC s C) (genG s G) (genL s L) (genD s D)
                   (gena s' a) (gentheta s' theta) theta0 gamma`;
  "THEOREM_5_11", THEOREM_5_11,
  `template exG exL exD exC exP exA exs exsinv exa extheta extheta0 exgamma`];;

Printf.printf "AXIOMS_COUNT %d\n" (List.length (axioms()));;
List.iter
  (fun th -> print_string ("AXIOM " ^ string_of_term (concl th) ^ "\n"))
  (axioms());;
print_string "HORNED_SPHERE_CHECK_DONE\n";;

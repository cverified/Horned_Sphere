(* ========================================================================= *)
(* Alexander's horned sphere.                                                *)
(* Section 4 of the blueprint: templates.                                    *)
(* ========================================================================= *)

needs "src/s3-hooked.ml";;

(* ------------------------------------------------------------------------- *)
(* Definition 4.1: template.  The families D_i, C_i, P_i, s_i and theta^i    *)
(* are indexed by a letter.  Each s i comes with its inverse s' i, as        *)
(* HOL Light's homeomorphism does, so that s_w^-1 is an explicit term.       *)
(* tlo, tdo and tnb are the sets L^o, D^o_i and N of the template.           *)
(* ------------------------------------------------------------------------- *)

let tlo = new_definition
  `tlo (L:real^3->bool) C = L DIFF (C F UNION C T)`;;

let tdo = new_definition
  `tdo (D:bool->real^3->bool) C i = D i DIFF C i`;;

let tnb = new_definition
  `tnb (G:real^3->bool) P (s:bool->real^3->real^3) =
   G DIFF (P F UNION P T UNION
           interior(IMAGE (s F) G) UNION interior(IMAGE (s T) G))`;;

let template = new_definition
  `template (G:real^3->bool) L D C P A (s:bool->real^3->real^3) s'
            (a:real^3->complex) theta theta0 (gamma:complex->real^3) <=>
   IMAGE a (tlo L C) SUBSET circle /\
   IMAGE theta0 ((:real^3) DIFF (A UNION interior G)) SUBSET circle /\
   (!i. homeomorphism ((:real^3),(:real^3)) (s i,s' i) /\
        ?lam. &0 < lam /\ lam < &1 /\
                 !x y. dist(s i x,s i y) = lam * dist(x,y)) /\
   compact G /\ frontier G = L UNION D F UNION D T /\
   (!i. L INTER D i = C i) /\ D F INTER D T = {} /\
   IMAGE (s F) G UNION IMAGE (s T) G SUBSET interior G /\
   IMAGE (s F) G INTER IMAGE (s T) G = {} /\
   (!i. ?g g'. homeomorphism (pants,P i) (g,g') /\
               IMAGE g sqj = C i /\
               IMAGE g (cuff F) = IMAGE (s i) (C F) /\
               IMAGE g (cuff T) = IMAGE (s i) (C T)) /\
   (!i. P i SUBSET G /\ P i INTER frontier G SUBSET D i /\
        P i INTER IMAGE (s i) G = IMAGE (s i) (C F) UNION IMAGE (s i) (C T) /\
        P i INTER IMAGE (s (~i)) G = {}) /\
   P F INTER P T = {} /\
   (!i. theta i continuous_on tnb G P s) /\
   (!p. p IN tnb G P s ==> (theta F p,theta T p) IN wedge) /\
   (!i p. p IN tlo L C ==> theta i p = commloop i (a p)) /\
   (!i j p. p IN D i DIFF P i ==> theta j p = Cx(&1)) /\
   (!i p. p IN IMAGE (s i) (tlo L C)
          ==> theta i p = a(s' i p) /\ theta (~i) p = Cx(&1)) /\
   (!i j k p. p IN IMAGE (s i) (tdo D C j) ==> theta k p = Cx(&1)) /\
   (?g g'. homeomorphism (stdA,A) (g,g') /\
           IMAGE g (gamv [F]) = C F /\ IMAGE g (gamv [T]) = C T) /\
   A INTER G = C F UNION C T /\
   theta0 continuous_on ((:real^3) DIFF (A UNION interior G)) /\
   (!p. p IN tlo L C ==> theta0 p = a p) /\
   (!p. p IN tdo D C F UNION tdo D C T ==> theta0 p = Cx(&1)) /\
   loop_in ((:real^3) DIFF (A UNION G)) gamma /\
   ~nullhomotopic_in circle (theta0 o gamma)`;;

(* ------------------------------------------------------------------------- *)
(* Definition 4.2: the system of a template.  sw s w is s_w and swinv s' w   *)
(* is its inverse; a family on nonempty words v = wi uses BUTLAST and LAST.  *)
(* ------------------------------------------------------------------------- *)

let sw = new_definition
  `sw (s:bool->real^3->real^3) w = ITLIST (\i f. s i o f) w I`;;

let swinv = new_definition
  `swinv (s':bool->real^3->real^3) w = ITLIST (\i f. f o s' i) w I`;;

let genG = new_definition
  `genG s (G:real^3->bool) w = IMAGE (sw s w) G`;;

let genL = new_definition
  `genL s (L:real^3->bool) w = IMAGE (sw s w) L`;;

let genD = new_definition
  `genD s (D:bool->real^3->bool) v = IMAGE (sw s (BUTLAST v)) (D (LAST v))`;;

let genC = new_definition
  `genC s (C:bool->real^3->bool) v = IMAGE (sw s (BUTLAST v)) (C (LAST v))`;;

let genP = new_definition
  `genP s (P:bool->real^3->bool) v = IMAGE (sw s (BUTLAST v)) (P (LAST v))`;;

let gena = new_definition
  `gena s' (a:real^3->complex) w = a o swinv s' w`;;

let gentheta = new_definition
  `gentheta s' (theta:bool->real^3->complex) w i = theta i o swinv s' w`;;

(* s_eps is the identity and s_wi = s_w o s_i; the same for the inverses. *)

let SW_CLAUSES = prove
 (`(!s:bool->real^3->real^3. sw s [] = I) /\
   (!s i w. sw s (CONS i w) = s i o sw s w) /\
   (!s w i. sw s (APPEND w [i]) = sw s w o s i) /\
   (!s':bool->real^3->real^3. swinv s' [] = I) /\
   (!s' i w. swinv s' (CONS i w) = swinv s' w o s' i) /\
   (!s' w i. swinv s' (APPEND w [i]) = s' i o swinv s' w)`,
  REWRITE_TAC[sw; swinv; ITLIST; ITLIST_APPEND] THEN
  REWRITE_TAC[I_O_ID] THEN CONJ_TAC THEN GEN_TAC THENL
   [SUBGOAL_THEN
     `!w h:A->real^3. ITLIST (\i f. (s:bool->real^3->real^3) i o f) w h =
            ITLIST (\i f. s i o f) w I o h`
     (fun th -> ONCE_REWRITE_TAC[th] THEN REWRITE_TAC[I_O_ID]) THEN
    LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[ITLIST; I_O_ID] THEN
    ASM_REWRITE_TAC[o_ASSOC];
    SUBGOAL_THEN
     `!w h:real^3->A. ITLIST (\i f. f o (s':bool->real^3->real^3) i) w h =
            h o ITLIST (\i f. f o s' i) w I`
     (fun th -> ONCE_REWRITE_TAC[th] THEN REWRITE_TAC[I_O_ID]) THEN
    LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[ITLIST; I_O_ID] THEN
    REWRITE_TAC[o_ASSOC]]);;

let SW_HOMEOMORPHISM = prove
 (`!s s'. (!i. homeomorphism ((:real^3),(:real^3)) (s i,s' i))
          ==> !w. homeomorphism ((:real^3),(:real^3)) (sw s w,swinv s' w)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[SW_CLAUSES; HOMEOMORPHISM_I] THEN
  MATCH_MP_TAC HOMEOMORPHISM_COMPOSE THEN EXISTS_TAC `(:real^3)` THEN
  ASM_REWRITE_TAC[]);;

let HOMEOMORPHISM_UNIV_IMAGE = prove
 (`!f:real^N->real^N g.
        homeomorphism ((:real^N),(:real^N)) (f,g)
        ==> (!x y. f x = f y <=> x = y) /\
            (!x. g(f x) = x) /\ (!y. f(g y) = y) /\
            (!u. IMAGE f (interior u) = interior(IMAGE f u)) /\
            (!u. IMAGE f (frontier u) = frontier(IMAGE f u)) /\
            (!u. compact u ==> compact(IMAGE f u)) /\
            f continuous_on (:real^N) /\ g continuous_on (:real^N)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[homeomorphism; IN_UNIV]) THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[];
    GEN_TAC THEN
    MP_TAC(ISPECL [`f:real^N->real^N`; `g:real^N->real^N`; `(:real^N)`;
                   `(:real^N)`; `u:real^N->bool`]
    HOMEOMORPHISM_INTERIOR_OF) THEN
    ASM_REWRITE_TAC[SUBSET_UNIV; SUBTOPOLOGY_UNIV; EUCLIDEAN_INTERIOR_OF];
    GEN_TAC THEN
    MP_TAC(ISPECL [`f:real^N->real^N`; `g:real^N->real^N`; `(:real^N)`;
                   `(:real^N)`; `u:real^N->bool`]
    HOMEOMORPHISM_FRONTIER_OF) THEN
    ASM_REWRITE_TAC[SUBSET_UNIV; SUBTOPOLOGY_UNIV; EUCLIDEAN_FRONTIER_OF];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC COMPACT_CONTINUOUS_IMAGE THEN
    ASM_MESON_TAC[CONTINUOUS_ON_SUBSET; SUBSET_UNIV]]);;

let SW_SCALE = prove
 (`!s:bool->real^3->real^3 lam.
        (!i x y. dist(s i x,s i y) <= lam * dist(x,y)) /\ &0 <= lam
        ==> !w x y. dist(sw s w x,sw s w y) <= lam pow (LENGTH w) * dist(x,y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[SW_CLAUSES; I_THM; LENGTH; real_pow; REAL_MUL_LID;
              REAL_LE_REFL; o_THM] THEN
  REPEAT GEN_TAC THEN
  TRANS_TAC REAL_LE_TRANS `lam * dist(sw s t x:real^3,sw s t y)` THEN
  ASM_REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[]);;

(* The equations of Definition 4.2. *)

let DEFINITION_4_2 = prove
 (`!s s' G L D C P a theta w i.
        genG s G w = IMAGE (sw s w) G /\
        genL s L w = IMAGE (sw s w) L /\
        genD s D (APPEND w [i]) = IMAGE (sw s w) (D i) /\
        genC s C (APPEND w [i]) = IMAGE (sw s w) (C i) /\
        genP s P (APPEND w [i]) = IMAGE (sw s w) (P i) /\
        gena s' a w = a o swinv s' w /\
        gentheta s' theta w i = theta i o swinv s' w`,
  REWRITE_TAC[genG; genL; genD; genC; genP; gena; gentheta;
              BUTLAST_APPEND1]);;

(* s_w^-1 is the inverse of s_w. *)

(* The names of the conditions of a template, for USE_THEN. *)

let TEMPLATE_NAMES =
  ["Ta";"Tt0";"T1";"T2c";"T2f";"T2ld";"T2dd";"T3s";"T3d";"T4";"T5";"T5pp";
   "T6c";"T6w";"T6l";"T6d";"T6sl";"T6sd";"T7";"T7g";"T8c";"T8l";"T8d";
   "T9l";"T9n"];;

let DEFINITION_4_2_INVERSE = prove
 (`!G L D C P A s s' a theta theta0 gamma w.
        template G L D C P A s s' a theta theta0 gamma
        ==> homeomorphism ((:real^3),(:real^3)) (sw s w,swinv s' w)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[template] THEN
  DISCH_THEN(LABEL_CONJUNCTS TEMPLATE_NAMES) THEN
  SPEC_TAC(`w:bool list`,`w:bool list`) THEN
  MATCH_MP_TAC SW_HOMEOMORPHISM THEN
  USE_THEN "T1" (fun th -> REWRITE_TAC[th]));;

(* ------------------------------------------------------------------------- *)
(* Theorem 4.3: a template gives a hooked system.                            *)
(* ------------------------------------------------------------------------- *)

let IMAGE_INJ_OPS = prove
 (`!f:A->B. (!x y. f x = f y <=> x = y)
            ==> (!s t. IMAGE f (s INTER t) = IMAGE f s INTER IMAGE f t) /\
                (!s t. IMAGE f (s DIFF t) = IMAGE f s DIFF IMAGE f t) /\
                (!s t. IMAGE f s SUBSET IMAGE f t <=> s SUBSET t) /\
                (!s t. IMAGE f s = IMAGE f t <=> s = t) /\
                (!x s. f x IN IMAGE f s <=> x IN s)`,
  GEN_TAC THEN DISCH_TAC THEN REPEAT CONJ_TAC THEN ASM SET_TAC[]);;

let TEMPLATE_DIAMETER = prove
 (`!G:real^3->bool s.
        compact G /\
        (!i. ?lam. &0 < lam /\ lam < &1 /\
                   !x y. dist(s i x,s i y) = lam * dist(x,y))
        ==> !d. &0 < d
                ==> ?n. !w. n <= LENGTH w
                            ==> diameter(IMAGE (sw s w) G) < d`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[SKOLEM_THM]) THEN
  DISCH_THEN(X_CHOOSE_TAC `l:bool->real`) THEN
  ABBREV_TAC `lam = max ((l:bool->real) F) (l T)` THEN
  SUBGOAL_THEN `&0 <= lam /\ lam < &1 /\
                !i x y. dist((s:bool->real^3->real^3) i x,s i y) <=
                        lam * dist(x,y)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "lam" THEN REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[REAL_LE_MAX; REAL_LT_IMP_LE];
      ASM_MESON_TAC[REAL_MAX_LT];
      REPEAT GEN_TAC THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[DIST_POS_LE] THEN
      EXPAND_TAC "lam" THEN BOOL_CASES_TAC `i:bool` THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`s:bool->real^3->real^3`; `lam:real`] SW_SCALE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `bounded(G:real^3->bool)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[COMPACT_IMP_BOUNDED]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. diameter(IMAGE (sw s w) (G:real^3->bool)) <=
        lam pow (LENGTH w) * diameter G`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC DIAMETER_LE THEN CONJ_TAC THENL
     [DISJ2_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN
      ASM_SIMP_TAC[REAL_POW_LE; DIAMETER_POS_LE];
      REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
      X_GEN_TAC `x:real^3` THEN DISCH_TAC THEN
      X_GEN_TAC `y:real^3` THEN DISCH_TAC THEN
      REWRITE_TAC[GSYM dist] THEN
      TRANS_TAC REAL_LE_TRANS `lam pow LENGTH(w:bool list) *
                               dist(x:real^3,y)` THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
      ASM_SIMP_TAC[REAL_POW_LE; dist; DIAMETER_BOUNDED_BOUND]];
    ALL_TAC] THEN
  X_GEN_TAC `d:real` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`lam:real`; `d / (diameter(G:real^3->bool) + &1)`]
    REAL_ARCH_POW_INV) THEN
  SUBGOAL_THEN `&0 <= diameter(G:real^3->bool)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[DIAMETER_POS_LE]; ALL_TAC] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_DIV; REAL_ARITH `&0 <= x ==> &0 < x + &1`];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  X_GEN_TAC `w:bool list` THEN DISCH_TAC THEN
  TRANS_TAC REAL_LET_TRANS
    `lam pow LENGTH(w:bool list) * diameter(G:real^3->bool)` THEN
  ASM_REWRITE_TAC[] THEN
  TRANS_TAC REAL_LET_TRANS
    `lam pow n * (diameter(G:real^3->bool) + &1)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL2 THEN
    ASM_SIMP_TAC[REAL_POW_LE; REAL_POW_MONO_INV; REAL_LT_IMP_LE] THEN
    REAL_ARITH_TAC;
    ASM_SIMP_TAC[GSYM REAL_LT_RDIV_EQ;
                 REAL_ARITH `&0 <= x ==> &0 < x + &1`]]);;

let TEMPLATE_SW = prove
 (`!G L D C P A s s' a theta theta0 gamma.
        template G L D C P A s s' a theta theta0 gamma
        ==> !w. (!x y. sw s w x = sw s w y <=> x = y) /\
                (!x. swinv s' w (sw s w x) = x) /\
                (!y. sw s w (swinv s' w y) = y) /\
                (!u. IMAGE (sw s w) (interior u) =
                     interior(IMAGE (sw s w) u)) /\
                (!u. IMAGE (sw s w) (frontier u) =
                     frontier(IMAGE (sw s w) u)) /\
                (!u. compact u ==> compact(IMAGE (sw s w) u)) /\
                sw s w continuous_on (:real^3) /\
                swinv s' w continuous_on (:real^3)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN GEN_TAC THEN
  MATCH_MP_TAC HOMEOMORPHISM_UNIV_IMAGE THEN
  MATCH_MP_TAC DEFINITION_4_2_INVERSE THEN ASM_MESON_TAC[]);;

let THEOREM_4_3_SYSTEM = prove
 (`!G L D C P A s s' a theta theta0 gamma.
        template G L D C P A s s' a theta theta0 gamma
        ==> system A (genP s P) (genC s C) (genG s G)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(LABEL_TAC "SW" o MATCH_MP TEMPLATE_SW) THEN
  FIRST_ASSUM(LABEL_TAC "HW" o GEN `w:bool list` o
    MATCH_MP DEFINITION_4_2_INVERSE) THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[template] o check (has_head "template"))
  THEN
  DISCH_THEN(LABEL_CONJUNCTS TEMPLATE_NAMES) THEN
  SUBGOAL_THEN
   `!w. (!X Y. IMAGE (sw s w) (X INTER Y) =
               IMAGE (sw s w) X INTER IMAGE (sw s w) Y) /\
        (!X Y. IMAGE (sw s w) (X DIFF Y) =
               IMAGE (sw s w) X DIFF IMAGE (sw s w) Y) /\
        (!X Y. IMAGE (sw s w) X SUBSET IMAGE (sw s w) Y <=> X SUBSET Y) /\
        (!X Y. IMAGE (sw s w) X = IMAGE (sw s w) Y <=> X = Y) /\
        (!x X. sw s w x IN IMAGE (sw s w) X <=> x IN X)`
  (LABEL_TAC "OPS") THENL
   [GEN_TAC THEN MATCH_MP_TAC IMAGE_INJ_OPS THEN
    USE_THEN "SW" (fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  REWRITE_TAC[system] THEN REPEAT CONJ_TAC THENL
   [USE_THEN "T7" MP_TAC THEN
    REWRITE_TAC[genC; BUTLAST_CLAUSES; LAST; SW_CLAUSES; IMAGE_I];
    X_GEN_TAC `v:bool list` THEN DISCH_TAC THEN
    FIRST_ASSUM(SUBST1_TAC o SYM o MATCH_MP APPEND_BUTLAST_LAST) THEN
    SPEC_TAC(`LAST(v:bool list)`,`i:bool`) THEN
    SPEC_TAC(`BUTLAST(v:bool list)`,`w:bool list`) THEN
    REPEAT GEN_TAC THEN
    REWRITE_TAC[DEFINITION_4_2; SW_CLAUSES; IMAGE_o] THEN
    USE_THEN "T4" (X_CHOOSE_THEN `g0:real^2->real^3` (X_CHOOSE_THEN
      `g0':real^3->real^2` STRIP_ASSUME_TAC) o SPEC `i:bool`) THEN
    MAP_EVERY EXISTS_TAC [`sw s w o (g0:real^2->real^3)`;
                          `(g0':real^3->real^2) o swinv s' w`] THEN
    ASM_REWRITE_TAC[IMAGE_o] THEN
    MATCH_MP_TAC HOMEOMORPHISM_COMPOSE THEN
    EXISTS_TAC `(P:bool->real^3->bool) i` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HOMEOMORPHISM_OF_SUBSETS THEN
    MAP_EVERY EXISTS_TAC [`(:real^3)`; `(:real^3)`] THEN
    USE_THEN "HW" (fun th -> REWRITE_TAC[th; SUBSET_UNIV]);
    X_GEN_TAC `w:bool list` THEN
    REWRITE_TAC[DEFINITION_4_2; SW_CLAUSES; IMAGE_o] THEN
    USE_THEN "OPS" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "SW" (fun th -> ASM_SIMP_TAC[th]) THEN
    USE_THEN "T5" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "T3s" MP_TAC THEN
    MP_TAC(ISPEC `G:real^3->bool` INTERIOR_SUBSET) THEN SET_TAC[];
    REWRITE_TAC[DEFINITION_4_2; genG; genC; SW_CLAUSES; IMAGE_I;
                     BUTLAST_CLAUSES; LAST] THEN
    USE_THEN "T7g" ACCEPT_TAC;
    X_GEN_TAC `v:bool list` THEN DISCH_TAC THEN
    FIRST_ASSUM(SUBST1_TAC o SYM o MATCH_MP APPEND_BUTLAST_LAST) THEN
    SPEC_TAC(`LAST(v:bool list)`,`i:bool`) THEN
    SPEC_TAC(`BUTLAST(v:bool list)`,`w:bool list`) THEN
    REPEAT GEN_TAC THEN
    REWRITE_TAC[DEFINITION_4_2; SW_CLAUSES; IMAGE_o] THEN
    USE_THEN "OPS" (fun th -> let c = CONJUNCTS(SPEC `w:bool list` th) in
      REWRITE_TAC[GSYM(el 0 c); GSYM IMAGE_UNION] THEN
      REWRITE_TAC[el 3 c]) THEN
    USE_THEN "T5" (fun th -> REWRITE_TAC[th]) THEN REWRITE_TAC[IMAGE_UNION];
    X_GEN_TAC `w:bool list` THEN
    REWRITE_TAC[DEFINITION_4_2; SW_CLAUSES; IMAGE_o] THEN
    USE_THEN "OPS" (fun th -> let c = CONJUNCTS(SPEC `w:bool list` th) in
      REWRITE_TAC[GSYM(el 0 c)]) THEN
    REWRITE_TAC[IMAGE_EQ_EMPTY] THEN
    USE_THEN "T5pp" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "T3d" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "T5" (fun th ->
      MP_TAC(CONJUNCT2(CONJUNCT2(CONJUNCT2(SPEC `F` th))))
      THEN MP_TAC(CONJUNCT2(CONJUNCT2(CONJUNCT2(SPEC `T` th))))) THEN
    REWRITE_TAC[] THEN SET_TAC[];
    REWRITE_TAC[genG] THEN MATCH_MP_TAC TEMPLATE_DIAMETER THEN
    USE_THEN "T2c" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "T1" (fun th -> REWRITE_TAC[th])]);;

let TEMPLATE_SETS = prove
 (`!G L D C P A s s' a theta theta0 gamma.
        template G L D C P A s s' a theta theta0 gamma
        ==> !w i. lo (genC s C) (genL s L) w = IMAGE (sw s w) (tlo L C) /\
                  dlo (genC s C) (genD s D) (APPEND w [i]) =
                  IMAGE (sw s w) (tdo D C i) /\
                  nb (genP s P) (genG s G) w = IMAGE (sw s w) (tnb G P s)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o SPEC `w:bool list` o
    MATCH_MP TEMPLATE_SW) THEN
  REWRITE_TAC[lo; dlo; nb; tlo; tdo; tnb; DEFINITION_4_2; SW_CLAUSES;
              IMAGE_o] THEN
  ASM_REWRITE_TAC[GSYM IMAGE_o] THEN
  REWRITE_TAC[IMAGE_o] THEN
  REWRITE_TAC[GSYM IMAGE_UNION] THEN
  ASM SET_TAC[]);;

let THEOREM_4_3 = prove
 (`!G L D C P A s s' a theta theta0 gamma.
        template G L D C P A s s' a theta theta0 gamma
        ==> hooked A (genP s P) (genC s C) (genG s G) (genL s L) (genD s D)
                   (gena s' a) (gentheta s' theta) theta0 gamma`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP THEOREM_4_3_SYSTEM) THEN
  FIRST_ASSUM(LABEL_TAC "SW" o MATCH_MP TEMPLATE_SW) THEN
  FIRST_ASSUM(LABEL_TAC "SETS" o MATCH_MP TEMPLATE_SETS) THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[template] o check (has_head "template"))
  THEN DISCH_THEN(LABEL_CONJUNCTS TEMPLATE_NAMES) THEN
  SUBGOAL_THEN
   `!w p X. p IN IMAGE (sw s w) X ==> swinv s' w p IN X`
  (LABEL_TAC "INV") THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
    USE_THEN "SW" (fun th -> MESON_TAC[th]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `genG s G [] = G /\ genL s L [] = L /\
    (!i. genC s C [i] = C i) /\ (!i. genD s D [i] = D i) /\
    gena s' a [] = a`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[genG; genL; genC; genD; gena; BUTLAST_CLAUSES; LAST;
                SW_CLAUSES; IMAGE_I; I_O_ID];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[hooked] THEN REPEAT CONJ_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; gena; o_THM] THEN
    USE_THEN "SW" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "Ta" (MP_TAC o REWRITE_RULE[SUBSET; FORALL_IN_IMAGE]) THEN
    SIMP_TAC[];
    REPEAT GEN_TAC THEN REWRITE_TAC[DEFINITION_4_2] THEN
    USE_THEN "SW" (STRIP_ASSUME_TAC o SPEC `w:bool list`) THEN
    FIRST_X_ASSUM((fun th -> REWRITE_TAC[GSYM th]) o check (fun th ->
      has_const "frontier" th)) THEN
    USE_THEN "T2f" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "T2ld" (MP_TAC o SPEC `i:bool`) THEN
    USE_THEN "T2dd" MP_TAC THEN
    REWRITE_TAC[IMAGE_UNION] THEN ASM SET_TAC[];
    REPEAT GEN_TAC THEN REWRITE_TAC[DEFINITION_4_2; SW_CLAUSES; IMAGE_o] THEN
    USE_THEN "SW" (STRIP_ASSUME_TAC o SPEC `w:bool list`) THEN
    FIRST_X_ASSUM((fun th -> REWRITE_TAC[GSYM th]) o check (fun th ->
      has_const "frontier" th)) THEN
    FIRST_X_ASSUM((fun th -> REWRITE_TAC[GSYM th]) o check (fun th ->
      has_const "interior" th)) THEN
    USE_THEN "T3s" MP_TAC THEN
    USE_THEN "T5" (MP_TAC o CONJUNCT1 o CONJUNCT2 o SPEC `i:bool`) THEN
    ASM SET_TAC[];
    REPEAT GEN_TAC THEN REWRITE_TAC[gentheta] THEN
    MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `(:real^3)` THEN
      USE_THEN "SW" (fun th -> REWRITE_TAC[th; SUBSET_UNIV]);
      MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `tnb G P s` THEN
      USE_THEN "T6c" (fun th -> REWRITE_TAC[th]) THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
      USE_THEN "SW" (fun th -> REWRITE_TAC[th])];
    REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[gentheta; o_THM] THEN
    USE_THEN "T6w" MATCH_MP_TAC THEN USE_THEN "INV" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[gentheta; gena; o_THM] THEN
    USE_THEN "T6l" MATCH_MP_TAC THEN USE_THEN "INV" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    REPEAT GEN_TAC THEN REWRITE_TAC[DEFINITION_4_2] THEN
    USE_THEN "SW" (STRIP_ASSUME_TAC o SPEC `w:bool list`) THEN
    SUBGOAL_THEN `IMAGE (sw s w) (D (i:bool)) DIFF IMAGE (sw s w) (P i) =
                  IMAGE (sw s w) ((D:bool->real^3->bool) i DIFF P i)`
    SUBST1_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
    USE_THEN "T6d" MATCH_MP_TAC THEN EXISTS_TAC `i:bool` THEN
    USE_THEN "INV" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    REPEAT GEN_TAC THEN REWRITE_TAC[SW_CLAUSES; IMAGE_o] THEN DISCH_TAC THEN
    REWRITE_TAC[gentheta; gena; o_THM; SW_CLAUSES] THEN
    USE_THEN "T6sl" MATCH_MP_TAC THEN USE_THEN "INV" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    REPEAT GEN_TAC THEN REWRITE_TAC[SW_CLAUSES; IMAGE_o] THEN DISCH_TAC THEN
    REWRITE_TAC[gentheta; o_THM] THEN
    USE_THEN "T6sd" MATCH_MP_TAC THEN
    MAP_EVERY EXISTS_TAC [`i:bool`; `j:bool`] THEN
    USE_THEN "INV" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[SW_CLAUSES; IMAGE_I] THEN USE_THEN "T8l" ACCEPT_TAC;
    USE_THEN "SETS" (MP_TAC o SPEC `[]:bool list`) THEN
    REWRITE_TAC[APPEND; SW_CLAUSES; IMAGE_I] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "T8d" ACCEPT_TAC]);;

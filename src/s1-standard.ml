(* ========================================================================= *)
(* Alexander's horned sphere.                                                *)
(* Section 1 of the blueprint: conventions and the standard pieces.          *)
(* ========================================================================= *)

needs "Multivariate/moretop.ml";;

(* After the complex theories some arithmetic defaults to complex numbers;  *)
(* here it is real unless the types say otherwise.                           *)

prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* Definition 1.1: spaces and maps.                                          *)
(*                                                                           *)
(* (a) R^n is real^N, C is complex; int, cl, fr and diam are interior,       *)
(* closure, frontier and diameter of the library.  (b) Homeomorphisms are    *)
(* homeomorphism and homeomorphic of the library.                            *)
(* ------------------------------------------------------------------------- *)

let supnorm = new_definition
  `supnorm (z:real^2) = max (abs(z$1)) (abs(z$2))`;;

(* (c) *)

let ee = new_definition
  `ee t = cexp(Cx(&2 * pi * t) * ii)`;;

let circle = new_definition
  `circle = sphere(Cx(&0),&1)`;;

let disk = new_definition
  `disk = cball(Cx(&0),&1)`;;

let DEFINITION_1_1_C = prove
 (`circle = {z | norm z = &1} /\ disk = {z | norm z <= &1}`,
  REWRITE_TAC[circle; disk; GSYM COMPLEX_VEC_0; EXTENSION; IN_SPHERE_0;
              IN_CBALL_0; IN_ELIM_THM]);;

(* (d) *)

let loop_in = new_definition
  `loop_in X (u:complex->real^N) <=>
   u continuous_on circle /\ IMAGE u circle SUBSET X`;;

let nullhomotopic_in = new_definition
  `nullhomotopic_in X (u:complex->real^N) <=>
   ?U. U continuous_on disk /\ IMAGE U disk SUBSET X /\
       !z. z IN circle ==> U z = u z`;;

let homotopic_in = new_definition
  `homotopic_in X (u:complex->real^N) u' <=>
   ?h. h continuous_on (interval[vec 0:real^1,vec 1] PCROSS circle) /\
       IMAGE h (interval[vec 0:real^1,vec 1] PCROSS circle) SUBSET X /\
       (!z. z IN circle ==> h(pastecart (vec 0) z) = u z) /\
       (!z. z IN circle ==> h(pastecart (vec 1) z) = u' z)`;;

(* For a nonempty set, simply_connected of the library is the notion of    *)
(* (d): path connected, and every loop null-homotopic.                       *)

let DEFINITION_1_1_D = prove
 (`!X:real^N->bool.
        ~(X = {})
        ==> (simply_connected X <=>
             path_connected X /\
             !u. loop_in X u ==> nullhomotopic_in X u)`,
  GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[SIMPLY_CONNECTED_EQ_CONTRACTIBLE_CIRCLEMAP; loop_in;
              nullhomotopic_in; circle; disk; GSYM COMPLEX_VEC_0] THEN
  REWRITE_TAC[NULLHOMOTOPIC_FROM_SPHERE_EXTENSION]);;

(* (e) For compact K, R^3 \ K has exactly one unbounded component; it is    *)
(* outside K.                                                                *)

let DEFINITION_1_1_E = prove
 (`!K:real^3->bool.
        compact K
        ==> outside K IN components((:real^3) DIFF K) /\
            ~bounded(outside K) /\
            !c. c IN components((:real^3) DIFF K) /\ ~bounded c
                ==> c = outside K`,
  GEN_TAC THEN DISCH_THEN(ASSUME_TAC o MATCH_MP COMPACT_IMP_BOUNDED) THEN
  SUBGOAL_THEN `~bounded(outside K:real^3->bool)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[UNBOUNDED_OUTSIDE]; ALL_TAC] THEN
  SUBGOAL_THEN `outside K IN components((:real^3) DIFF K)` ASSUME_TAC THENL
   [REWRITE_TAC[OUTSIDE_IN_COMPONENTS] THEN
    ASM_SIMP_TAC[CONNECTED_OUTSIDE; DIMINDEX_3; ARITH] THEN
    DISCH_TAC THEN UNDISCH_TAC `~bounded(outside K:real^3->bool)` THEN
    ASM_REWRITE_TAC[BOUNDED_EMPTY];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `c:real^3->bool` THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [IN_COMPONENTS]) THEN
  DISCH_THEN(X_CHOOSE_THEN `x:real^3` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(x:real^3) IN outside K` ASSUME_TAC THENL
   [REWRITE_TAC[outside; IN_ELIM_THM] THEN CONJ_TAC THENL
     [ASM SET_TAC[];
      UNDISCH_TAC `~bounded(c:real^3->bool)` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`(:real^3) DIFF K`; `c:real^3->bool`;
                 `outside K:real^3->bool`] COMPONENTS_EQ) THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_INTER] THEN EXISTS_TAC `x:real^3` THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[IN] THEN
  MATCH_MP_TAC CONNECTED_COMPONENT_REFL THEN ASM_REWRITE_TAC[]);;

(* (f) Words are bool lists, with F for the letter 0 and T for 1; wi is     *)
(* APPEND w [i].  A branch is a function b:num->bool, with beta_k = b(k-1),  *)
(* so that beta|n is list_of_seq b n.                                        *)

let extends = new_definition
  `extends (v:bool list) w <=> ?x. v = APPEND w x`;;

let incomparable = new_definition
  `incomparable (u:bool list) v <=> ~extends u v /\ ~extends v u`;;

let EXTENDS_NIL = prove
 (`(!v. extends v []) /\ (!w. extends [] w <=> w = [])`,
  REWRITE_TAC[extends; APPEND] THEN
  MESON_TAC[APPEND_EQ_NIL; APPEND]);;

let EXTENDS_CONS = prove
 (`!a b v w. extends (CONS a v) (CONS b w) <=> a = b /\ extends v w`,
  REWRITE_TAC[extends; APPEND; CONS_11] THEN MESON_TAC[]);;

let UNIQUE_CONS = prove
 (`!Q. (?!w. Q w) ==> !h:A. ?!w. ?w'. w = CONS h w' /\ Q w'`,
  REWRITE_TAC[EXISTS_UNIQUE_THM] THEN MESON_TAC[CONS_11]);;

let DEFINITION_1_1_F = prove
 (`!u v. incomparable u v
         ==> ?!w. extends u (APPEND w [F]) /\ extends v (APPEND w [T]) \/
                  extends u (APPEND w [T]) /\ extends v (APPEND w [F])`,
  SUBGOAL_THEN
   `!h t h' t' w.
      (extends (CONS h t) (APPEND w [F]) /\
       extends (CONS h' t') (APPEND w [T]) \/
       extends (CONS h t) (APPEND w [T]) /\
       extends (CONS h' t') (APPEND w [F])) <=>
      (w = [] /\ ~(h = h')) \/
      (?w'. w = CONS h w' /\ h = h' /\
            (extends t (APPEND w' [F]) /\ extends t' (APPEND w' [T]) \/
             extends t (APPEND w' [T]) /\ extends t' (APPEND w' [F])))`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `w:bool list` list_CASES) THEN
    REWRITE_TAC[APPEND; EXTENDS_CONS; EXTENDS_NIL; NOT_CONS_NIL; CONS_11] THEN
    TRY(CONV_TAC TAUT) THEN MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[incomparable] THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[EXTENDS_NIL] THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[EXTENDS_NIL] THEN ASM_REWRITE_TAC[EXTENDS_CONS] THEN
  ASM_CASES_TAC `h:bool = h'` THEN ASM_REWRITE_TAC[] THENL
   [STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `t':bool list`) THEN
    ASM_REWRITE_TAC[NOT_CONS_NIL] THEN
    DISCH_THEN(ACCEPT_TAC o BETA_RULE o ISPEC `h':bool` o
               MATCH_MP UNIQUE_CONS);
    REWRITE_TAC[EXISTS_UNIQUE_REFL]]);;

(* (g) *)

let sq = new_definition
  `sq = interval[--vec 1:real^2,vec 1]`;;

let sqo = new_definition
  `sqo = interior sq`;;

let sqj = new_definition
  `sqj = frontier sq`;;

let DEFINITION_1_1_G_Q = prove
 (`sq = {z | supnorm z <= &1}`,
  REWRITE_TAC[sq; supnorm; EXTENSION; IN_INTERVAL; IN_ELIM_THM;
              DIMINDEX_2; FORALL_2; VEC_COMPONENT; VECTOR_NEG_COMPONENT] THEN
  REAL_ARITH_TAC);;

(* Q^o, used below. *)

let SQO = prove
 (`sqo = {z | supnorm z < &1}`,
  REWRITE_TAC[sqo; sq; INTERIOR_CLOSED_INTERVAL; supnorm; EXTENSION;
              IN_INTERVAL; IN_ELIM_THM; DIMINDEX_2; FORALL_2; VEC_COMPONENT;
              VECTOR_NEG_COMPONENT] THEN
  REAL_ARITH_TAC);;

let DEFINITION_1_1_G_J = prove
 (`sqj = {z | supnorm z = &1}`,
  REWRITE_TAC[sqj; frontier] THEN
  SIMP_TAC[sq; CLOSURE_CLOSED; CLOSED_INTERVAL] THEN
  REWRITE_TAC[GSYM sq] THEN REWRITE_TAC[GSYM sqo] THEN
  REWRITE_TAC[SQO; DEFINITION_1_1_G_Q] THEN
  REWRITE_TAC[EXTENSION; IN_DIFF; IN_ELIM_THM] THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Lemma 1.2: from the library.                                              *)
(* ------------------------------------------------------------------------- *)

let LEMMA_1_2_A = prove
 (`!f:real^M->real^N s.
        compact s /\ f continuous_on s /\
        (!x y. x IN s /\ y IN s /\ f x = f y ==> x = y)
        ==> ?g. homeomorphism (s,IMAGE f s) (f,g)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC HOMEOMORPHISM_COMPACT THEN
  ASM_REWRITE_TAC[]);;

let LEMMA_1_2_B = prove
 (`!f:real^M->real^N X t.
        FINITE t /\ UNIONS t = X /\
        (!s. s IN t ==> closed_in (subtopology euclidean X) s /\
                        f continuous_on s)
        ==> f continuous_on X`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN POP_ASSUM MP_TAC THEN
  SPEC_TAC(`t:(real^M->bool)->bool`,`t:(real^M->bool)->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  REWRITE_TAC[UNIONS_0; UNIONS_INSERT; CONTINUOUS_ON_EMPTY;
              FORALL_IN_INSERT] THEN
  MAP_EVERY X_GEN_TAC [`s:real^M->bool`; `t:(real^M->bool)->bool`] THEN
  STRIP_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC CONTINUOUS_ON_UNION_LOCAL THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!u. u IN t
        ==> closed_in (subtopology euclidean (s UNION UNIONS t))
                      (u:real^M->bool)`
  ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CLOSED_IN_UNIONS THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN X_GEN_TAC `u:real^M->bool` THEN
    DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC CLOSED_IN_SUBSET_TRANS THEN
    EXISTS_TAC `s UNION UNIONS t:real^M->bool` THEN
    ASM_SIMP_TAC[] THEN ASM SET_TAC[]]);;

let LEMMA_1_2_C = prove
 (`!H. H continuous_on disk /\ IMAGE H disk SUBSET circle
       ==> ?psi. (lift o psi) continuous_on disk /\
                 !x. x IN disk ==> H x = ee(psi x)`,
  REWRITE_TAC[disk; circle; SUBSET; FORALL_IN_IMAGE] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`H:complex->complex`; `Cx(&0)`; `&1`]
    CONTINUOUS_LOGARITHM_ON_CBALL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:complex` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:complex`) THEN
    ASM_REWRITE_TAC[GSYM COMPLEX_VEC_0; IN_SPHERE_0] THEN
    DISCH_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
    POP_ASSUM MP_TAC THEN REWRITE_TAC[COMPLEX_NORM_0; NORM_0] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:complex->complex` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `\x. Im((g:complex->complex) x) / (&2 * pi)` THEN CONJ_TAC THENL
   [SUBGOAL_THEN `lift o (\x. Im(g x) / (&2 * pi)) =
                  (\x. inv(&2 * pi) % lift((g:complex->complex) x$2))`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM; IM_DEF; GSYM LIFT_CMUL] THEN
      REWRITE_TAC[real_div; REAL_MUL_SYM];
      MATCH_MP_TAC CONTINUOUS_ON_CMUL THEN
      MATCH_MP_TAC CONTINUOUS_ON_LIFT_COMPONENT_COMPOSE THEN
      ASM_REWRITE_TAC[]];
    X_GEN_TAC `x:complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN `norm((H:complex->complex) x) = &1` MP_TAC THENL
     [REWRITE_TAC[GSYM IN_SPHERE_0; COMPLEX_VEC_0] THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[NORM_CEXP; REAL_EXP_EQ_1] THEN DISCH_TAC THEN
    REWRITE_TAC[ee] THEN AP_TERM_TAC THEN
    SIMP_TAC[PI_POS; REAL_FIELD `&0 < p ==> &2 * p * x / (&2 * p) = x`] THEN
    GEN_REWRITE_TAC LAND_CONV [COMPLEX_EXPAND] THEN
    ASM_REWRITE_TAC[COMPLEX_ADD_LID; COMPLEX_MUL_SYM]]);;

let LEMMA_1_2_C_INTERVAL = prove
 (`!H:real^1->complex X.
        is_interval X /\ H continuous_on X /\ IMAGE H X SUBSET circle
        ==> ?psi. (lift o psi) continuous_on X /\
                  !x. x IN X ==> H x = ee(psi x)`,
  REWRITE_TAC[circle; SUBSET; FORALL_IN_IMAGE] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`H:real^1->complex`; `X:real^1->bool`]
    CONTINUOUS_LOGARITHM_ON_CONTRACTIBLE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[CONVEX_IMP_CONTRACTIBLE; IS_INTERVAL_CONVEX] THEN
    X_GEN_TAC `x:real^1` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:real^1`) THEN
    ASM_REWRITE_TAC[GSYM COMPLEX_VEC_0; IN_SPHERE_0] THEN
    DISCH_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
    POP_ASSUM MP_TAC THEN REWRITE_TAC[COMPLEX_NORM_0; NORM_0] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:real^1->complex` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `\x. Im((g:real^1->complex) x) / (&2 * pi)` THEN CONJ_TAC THENL
   [SUBGOAL_THEN `lift o (\x. Im(g x) / (&2 * pi)) =
                  (\x. inv(&2 * pi) % lift((g:real^1->complex) x$2))`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM; IM_DEF; GSYM LIFT_CMUL] THEN
      REWRITE_TAC[real_div; REAL_MUL_SYM];
      MATCH_MP_TAC CONTINUOUS_ON_CMUL THEN
      MATCH_MP_TAC CONTINUOUS_ON_LIFT_COMPONENT_COMPOSE THEN
      ASM_REWRITE_TAC[]];
    X_GEN_TAC `x:real^1` THEN DISCH_TAC THEN
    SUBGOAL_THEN `norm((H:real^1->complex) x) = &1` MP_TAC THENL
     [REWRITE_TAC[GSYM IN_SPHERE_0; COMPLEX_VEC_0] THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[NORM_CEXP; REAL_EXP_EQ_1] THEN DISCH_TAC THEN
    REWRITE_TAC[ee] THEN AP_TERM_TAC THEN
    SIMP_TAC[PI_POS; REAL_FIELD `&0 < p ==> &2 * p * x / (&2 * p) = x`] THEN
    GEN_REWRITE_TAC LAND_CONV [COMPLEX_EXPAND] THEN
    ASM_REWRITE_TAC[COMPLEX_ADD_LID; COMPLEX_MUL_SYM]]);;

let LEMMA_1_2_D = prove
 (`!f Z:real^N->bool.
        (!n. 1 <= n ==> compact(f n)) /\
        (!n. 1 <= n ==> f(SUC n) SUBSET f n) /\
        compact Z /\ Z INTER INTERS {f n | 1 <= n} = {}
        ==> ?n. 1 <= n /\ Z INTER f n = {}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!m n. 1 <= m /\ m <= n ==> (f:num->real^N->bool) n SUBSET f m`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `!m d. 1 <= m ==> (f:num->real^N->bool)(m + d) SUBSET f m`
     (fun th -> MESON_TAC[th; LE_EXISTS]) THEN
    GEN_TAC THEN INDUCT_TAC THEN REWRITE_TAC[ADD_CLAUSES; SUBSET_REFL] THEN
    DISCH_TAC THEN TRANS_TAC SUBSET_TRANS `(f:num->real^N->bool)(m + d)` THEN
    CONJ_TAC THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o check (is_forall o concl)) THEN
      ASM_ARITH_TAC;
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
  DISCH_THEN(ASSUME_TAC o
    REWRITE_RULE[NOT_EXISTS_THM; TAUT `~(a /\ b) <=> a ==> ~b`]) THEN
  UNDISCH_TAC `Z INTER INTERS {f n | 1 <= n} = {}:real^N->bool` THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC COMPACT_IMP_FIP THEN
  ASM_SIMP_TAC[FORALL_IN_GSPEC; COMPACT_IMP_CLOSED] THEN
  X_GEN_TAC `g:(real^N->bool)->bool` THEN STRIP_TAC THEN
  SUBGOAL_THEN `?k. FINITE k /\ k SUBSET {n:num | 1 <= n} /\
                    g = IMAGE (f:num->real^N->bool) k`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM FINITE_SUBSET_IMAGE] THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `g SUBSET {f n | 1 <= n}:(real^N->bool)->bool` THEN
    SET_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `N:num` o GEN_REWRITE_RULE I [num_FINITE]) THEN
  SUBGOAL_THEN `~(Z INTER (f:num->real^N->bool)(N + 1) = {})` MP_TAC THENL
   [ASM_SIMP_TAC[ARITH_RULE `1 <= N + 1`]; ALL_TAC] THEN
  MATCH_MP_TAC(SET_RULE
   `(s:A->bool) SUBSET t ==> ~(Z INTER s = {}) ==> ~(Z INTER t = {})`) THEN
  ASM_REWRITE_TAC[SUBSET_INTERS; FORALL_IN_IMAGE] THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  CONJ_TAC THENL
   [ASM SET_TAC[]; ASM_MESON_TAC[ARITH_RULE `n <= N ==> n <= N + 1`]]);;

let LEMMA_1_2_D_NEST = prove
 (`!f:num->real^N->bool.
        (!n. 1 <= n ==> compact(f n) /\ ~(f n = {})) /\
        (!n. 1 <= n ==> f(SUC n) SUBSET f n)
        ==> ~(INTERS {f n | 1 <= n} = {})`,
  GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!m d. 1 <= m ==> (f:num->real^N->bool)(m + d) SUBSET f m`
  ASSUME_TAC THENL
   [GEN_TAC THEN INDUCT_TAC THEN REWRITE_TAC[ADD_CLAUSES; SUBSET_REFL] THEN
    DISCH_TAC THEN TRANS_TAC SUBSET_TRANS `(f:num->real^N->bool)(m + d)` THEN
    CONJ_TAC THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o check (is_forall o concl)) THEN
      ASM_ARITH_TAC;
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `INTERS {f n | 1 <= n} =
    INTERS {(\n. (f:num->real^N->bool)(n + 1)) n | n IN (:num)}`
  SUBST1_TAC THENL
   [AP_TERM_TAC THEN REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_UNIV] THEN
    MESON_TAC[ARITH_RULE `1 <= n ==> n = (n - 1) + 1`;
              ARITH_RULE `1 <= m + 1`];
    ALL_TAC] THEN
  MATCH_MP_TAC COMPACT_NEST THEN REWRITE_TAC[] THEN
  ASM_SIMP_TAC[ARITH_RULE `1 <= n + 1`] THEN
  MAP_EVERY X_GEN_TAC [`m:num`; `n:num`] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`m + 1`; `n - m:num`]) THEN
  ASM_SIMP_TAC[ARITH_RULE `1 <= m + 1`;
               ARITH_RULE `m <= n ==> (m + 1) + (n - m) = n + 1`]);;

let LEMMA_1_2_E = prove
 (`!X u u':complex->real^N.
        homotopic_in X u u' /\ nullhomotopic_in X u
        ==> nullhomotopic_in X u'`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[nullhomotopic_in; circle; disk; GSYM COMPLEX_VEC_0;
              GSYM NULLHOMOTOPIC_FROM_SPHERE_EXTENSION] THEN
  REWRITE_TAC[homotopic_in; circle; GSYM COMPLEX_VEC_0] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `h:real^(1,2)finite_sum->real^N` STRIP_ASSUME_TAC)
   (X_CHOOSE_TAC `c:real^N`)) THEN
  EXISTS_TAC `c:real^N` THEN MATCH_MP_TAC HOMOTOPIC_WITH_TRANS THEN
  EXISTS_TAC `u:complex->real^N` THEN ASM_REWRITE_TAC[] THEN
  ONCE_REWRITE_TAC[HOMOTOPIC_WITH_SYM] THEN
  REWRITE_TAC[HOMOTOPIC_WITH_EUCLIDEAN] THEN
  EXISTS_TAC `\x. if fstcart x = vec 0 then u(sndcart x)
                  else if fstcart x = vec 1 then u'(sndcart x)
                  else (h:real^(1,2)finite_sum->real^N) x` THEN
  REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART; VEC_EQ; ARITH_EQ] THEN
  SUBGOAL_THEN
   `!x. x IN interval[vec 0,vec 1] PCROSS sphere(vec 0,&1)
        ==> (if fstcart x = vec 0 then u(sndcart x)
             else if fstcart x = vec 1 then u'(sndcart x)
             else (h:real^(1,2)finite_sum->real^N) x) = h x`
  ASSUME_TAC THENL
   [REWRITE_TAC[FORALL_IN_PCROSS; FSTCART_PASTECART; SNDCART_PASTECART] THEN
    MAP_EVERY X_GEN_TAC [`t:real^1`; `z:complex`] THEN STRIP_TAC THEN
    REPEAT COND_CASES_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_ON_EQ THEN
    EXISTS_TAC `h:real^(1,2)finite_sum->real^N` THEN ASM_SIMP_TAC[];
    UNDISCH_TAC
     `IMAGE (h:real^(1,2)finite_sum->real^N)
            (interval[vec 0,vec 1] PCROSS sphere(vec 0,&1)) SUBSET X` THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[]]);;

let LEMMA_1_2_F = prove
 (`!K:real^3->bool.
        compact K /\ convex K /\ ~(interior K = {})
        ==> frontier K homeomorphic sphere(vec 0:real^3,&1)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `sphere(vec 0:real^3,&1) = frontier(cball(vec 0,&1))`
  SUBST1_TAC THENL [SIMP_TAC[FRONTIER_CBALL; REAL_LT_01]; ALL_TAC] THEN
  MATCH_MP_TAC HOMEOMORPHIC_FRONTIERS THEN
  ASM_SIMP_TAC[COMPACT_IMP_CLOSED; CLOSED_CBALL; INTERIOR_CBALL;
               BALL_EQ_EMPTY; REAL_ARITH `~(&1 <= &0)`] THEN
  MATCH_MP_TAC HOMEOMORPHIC_CONVEX_COMPACT THEN
  ASM_REWRITE_TAC[CONVEX_CBALL; COMPACT_CBALL; INTERIOR_CBALL;
                  BALL_EQ_EMPTY] THEN
  REAL_ARITH_TAC);;

let LEMMA_1_2_G = prove
 (`!s:real^N->bool. convex s ==> simply_connected s`,
  REWRITE_TAC[CONVEX_IMP_SIMPLY_CONNECTED]);;

let LEMMA_1_2_G_PUNCTURED = prove
 (`simply_connected((:real^3) DIFF {vec 0})`,
  REWRITE_TAC[SET_RULE `(s:A->bool) DIFF {a} = s DELETE a`] THEN
  SIMP_TAC[SIMPLY_CONNECTED_PUNCTURED_UNIVERSE; DIMINDEX_3; LE_REFL]);;

let LEMMA_1_2_G_HOMEOMORPHIC = prove
 (`!s:real^M->bool t:real^N->bool.
        s homeomorphic t /\ simply_connected t ==> simply_connected s`,
  MESON_TAC[HOMEOMORPHIC_SIMPLY_CONNECTED_EQ]);;

let LEMMA_1_2_H = prove
 (`!f s. is_realinterval s /\ f real_continuous_on s /\
         (!x y. x IN s /\ y IN s /\ f x = f y ==> x = y)
         ==> (!x y. x IN s /\ y IN s /\ x < y ==> f x < f y) \/
             (!x y. x IN s /\ y IN s /\ x < y ==> f y < f x)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[REAL_CONTINUOUS_ON; IS_REALINTERVAL_IS_INTERVAL] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`lift o f o drop`; `IMAGE lift s`]
    CONTINUOUS_INJECTIVE_IFF_MONOTONIC) THEN
  ASM_REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE;
                  o_THM; LIFT_DROP; LIFT_EQ] THEN
  ASM_MESON_TAC[]);;

let LEMMA_1_2_I = prove
 (`!p:real^M->real^N g:real^N->real^P X.
        compact X /\ p continuous_on X /\ (g o p) continuous_on X
        ==> g continuous_on (IMAGE p X)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTINUOUS_ON_COMPOSE_QUOTIENT THEN
  MAP_EVERY EXISTS_TAC [`p:real^M->real^N`; `X:real^M->bool`;
                        `(:real^P)`] THEN
  ASM_REWRITE_TAC[SUBSET_REFL; SUBSET_UNIV] THEN
  MATCH_MP_TAC CLOSED_MAP_IMP_QUOTIENT_MAP THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC CONTINUOUS_IMP_CLOSED_MAP_EXPLICIT THEN ASM_REWRITE_TAC[]);;

let LEMMA_1_2_J = prove
 (`!f s a b y.
        is_realinterval s /\ f real_continuous_on s /\ a IN s /\ b IN s /\
        f a <= y /\ y <= f b
        ==> ?x. x IN s /\ f x = y`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!u v. u IN s /\ v IN s ==> real_interval[u,v] SUBSET s`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; IN_REAL_INTERVAL] THEN
    ASM_MESON_TAC[is_realinterval];
    ALL_TAC] THEN
  DISJ_CASES_TAC(REAL_ARITH `a <= b \/ b <= a`) THENL
   [MP_TAC(ISPECL [`f:real->real`; `a:real`; `b:real`; `y:real`]
      REAL_IVT_INCREASING);
    MP_TAC(ISPECL [`f:real->real`; `b:real`; `a:real`; `y:real`]
      REAL_IVT_DECREASING)] THEN
  ASM_MESON_TAC[REAL_CONTINUOUS_ON_SUBSET; SUBSET]);;

let LEMMA_1_2_K = prove
 (`!f:real^M->real s.
        connected s /\ (lift o f) continuous_on s /\
        (!x. x IN s ==> integer(f x))
        ==> ?a. !x. x IN s ==> f x = a`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`lift o (f:real^M->real)`; `s:real^M->bool`]
    CONTINUOUS_DISCRETE_RANGE_CONSTANT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:real^M` THEN DISCH_TAC THEN
    EXISTS_TAC `&1` THEN
    REWRITE_TAC[REAL_LT_01; o_THM; GSYM LIFT_SUB; NORM_LIFT; LIFT_EQ] THEN
    X_GEN_TAC `y:real^M` THEN STRIP_TAC THEN
    MATCH_MP_TAC REAL_ABS_INTEGER_LEMMA THEN
    ASM_SIMP_TAC[INTEGER_CLOSED; REAL_SUB_0];
    DISCH_THEN(X_CHOOSE_TAC `a:real^1`) THEN EXISTS_TAC `drop a` THEN
    ASM_MESON_TAC[o_THM; LIFT_DROP]]);;

let LEMMA_1_2_K_PAIR = prove
 (`!f:real^M->real^2 s.
        connected s /\ f continuous_on s /\
        (!x. x IN s ==> integer(f x$1) /\ integer(f x$2))
        ==> ?a. !x. x IN s ==> f x = a`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTINUOUS_DISCRETE_RANGE_CONSTANT THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:real^M` THEN DISCH_TAC THEN
  EXISTS_TAC `&1` THEN REWRITE_TAC[REAL_LT_01] THEN
  X_GEN_TAC `y:real^M` THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; DE_MORGAN_THM] THEN
  STRIP_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `abs(((f:real^M->real^2) y - f x)$1)`;
    TRANS_TAC REAL_LE_TRANS `abs(((f:real^M->real^2) y - f x)$2)`] THEN
  SIMP_TAC[COMPONENT_LE_NORM; DIMINDEX_2; ARITH] THEN
  REWRITE_TAC[VECTOR_SUB_COMPONENT] THEN
  MATCH_MP_TAC REAL_ABS_INTEGER_LEMMA THEN
  ASM_SIMP_TAC[INTEGER_CLOSED; REAL_SUB_0]);;

let LEMMA_1_2_K_REAL = prove
 (`!f s. is_realinterval s /\ f real_continuous_on s /\
         (!x. x IN s ==> integer(f x))
         ==> ?a. !x. x IN s ==> f x = a`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`(f:real->real) o drop`; `IMAGE lift s`] LEMMA_1_2_K) THEN
  ASM_REWRITE_TAC[GSYM IS_INTERVAL_CONNECTED_1;
                  GSYM IS_REALINTERVAL_IS_INTERVAL; FORALL_IN_IMAGE;
                  o_THM; LIFT_DROP; GSYM REAL_CONTINUOUS_ON] THEN
  ASM_MESON_TAC[REAL_CONTINUOUS_ON]);;

let LEMMA_1_2_K_CONNECTED = prove
 (`(!s:real^1->bool. is_interval s ==> connected s) /\ connected circle`,
  REWRITE_TAC[IS_INTERVAL_CONNECTED_1; circle] THEN
  SIMP_TAC[CONNECTED_SPHERE; DIMINDEX_2; LE_REFL]);;

(* ------------------------------------------------------------------------- *)
(* Definition 1.3: the class R.  rlift rt r says that rt is an r~ for r.     *)
(* ------------------------------------------------------------------------- *)

let rlift = new_definition
  `rlift rt r <=>
   rt real_continuous_on real_interval[&0,&1] /\
   (!t. t IN real_interval[&0,&1] ==> rt t IN real_interval[&0,&1]) /\
   rt(&0) = &0 /\ rt(&1) = &1 /\
   !t. t IN real_interval[&0,&1] ==> r(ee t) = ee(rt t)`;;

let classR = new_definition
  `classR = {r | ?rt. rlift rt r}`;;

let EE_0 = prove
 (`ee(&0) = Cx(&1)`,
  REWRITE_TAC[ee; REAL_MUL_RZERO; COMPLEX_MUL_LZERO; CEXP_0]);;

let EE_EQ = prove
 (`!s t. ee s = ee t <=> integer(s - t)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ee; CEXP_EQ] THEN
  REWRITE_TAC[GSYM COMPLEX_ADD_RDISTRIB; GSYM CX_ADD;
              COMPLEX_EQ_MUL_RCANCEL; II_NZ; CX_INJ] THEN
  SUBGOAL_THEN `!n. &2 * pi * s = &2 * pi * t + &2 * n * pi <=> s - t = n`
   (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN
    REWRITE_TAC[REAL_ARITH `&2 * pi * s = &2 * pi * t + &2 * n * pi <=>
                            (&2 * pi) * s = (&2 * pi) * (t + n)`] THEN
    REWRITE_TAC[REAL_EQ_MUL_LCANCEL] THEN MP_TAC PI_POS THEN REAL_ARITH_TAC;
    MESON_TAC[]]);;

let EE_INTEGER = prove
 (`!n. integer n ==> ee n = Cx(&1)`,
  REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[GSYM EE_0] THEN
  ASM_REWRITE_TAC[EE_EQ; REAL_SUB_RZERO]);;

let EE_ADD = prove
 (`!s t. ee(s + t) = ee s * ee t`,
  REWRITE_TAC[ee; GSYM CEXP_ADD] THEN REPEAT GEN_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[CX_ADD; CX_MUL] THEN CONV_TAC COMPLEX_RING);;

let EE_IN_CIRCLE = prove
 (`!t. norm(ee t) = &1 /\ ee t IN circle`,
  GEN_TAC THEN REWRITE_TAC[DEFINITION_1_1_C; IN_ELIM_THM] THEN
  REWRITE_TAC[ee] THEN ONCE_REWRITE_TAC[COMPLEX_MUL_SYM] THEN
  REWRITE_TAC[NORM_CEXP_II]);;

let ARG_EE = prove
 (`!t. &0 <= t /\ t < &1 ==> Arg(ee t) / (&2 * pi) = t`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ee] THEN
  MP_TAC(ISPEC `Cx(&2 * pi * t) * ii` ARG_CEXP) THEN
  REWRITE_TAC[IM_MUL_II; RE_CX] THEN ANTS_TAC THENL
   [MP_TAC PI_POS THEN DISCH_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
       [REAL_ARITH_TAC; MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC];
      REWRITE_TAC[REAL_ARITH `&2 * p * t < &2 * p <=> &0 < p * (&1 - t)`] THEN
      MATCH_MP_TAC REAL_LT_MUL THEN ASM_REAL_ARITH_TAC];
    DISCH_THEN SUBST1_TAC THEN MP_TAC PI_POS THEN CONV_TAC REAL_FIELD]);;

let EE_ARG = prove
 (`!z. z IN circle
       ==> ee(Arg z / (&2 * pi)) = z /\
           &0 <= Arg z / (&2 * pi) /\ Arg z / (&2 * pi) < &1`,
  REWRITE_TAC[DEFINITION_1_1_C; IN_ELIM_THM] THEN REPEAT STRIP_TAC THENL
   [MP_TAC(SPEC `z:complex` ARG) THEN ASM_REWRITE_TAC[COMPLEX_MUL_LID] THEN
    DISCH_THEN(fun th -> GEN_REWRITE_TAC RAND_CONV [last(CONJUNCTS th)]) THEN
    REWRITE_TAC[ee] THEN AP_TERM_TAC THEN
    SIMP_TAC[PI_POS; REAL_FIELD `&0 < p ==> &2 * p * x / (&2 * p) = x`] THEN
    REWRITE_TAC[COMPLEX_MUL_SYM];
    SIMP_TAC[REAL_LE_DIV; ARG; REAL_LE_MUL; REAL_POS; PI_POS; REAL_LT_IMP_LE];
    SIMP_TAC[REAL_LT_LDIV_EQ; REAL_LT_MUL; REAL_OF_NUM_LT; ARITH; PI_POS;
             REAL_MUL_LID; ARG]]);;

let CONTINUOUS_ON_EE = prove
 (`!s. (ee o drop) continuous_on s`,
  GEN_TAC THEN
  SUBGOAL_THEN `ee o drop = cexp o (\x. Cx(&2 * pi * drop x) * ii)`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM; ee]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN REWRITE_TAC[CONTINUOUS_ON_CEXP] THEN
  MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_RMUL THEN
  REWRITE_TAC[CONTINUOUS_ON_CX_LIFT; REAL_MUL_ASSOC; LIFT_CMUL; LIFT_DROP] THEN
  REPEAT(MATCH_MP_TAC CONTINUOUS_ON_CMUL) THEN REWRITE_TAC[CONTINUOUS_ON_ID]);;

let CIRCLE_QUOTIENT = prove
 (`!f:complex->real^N.
        (f o ee o drop) continuous_on interval[vec 0,vec 1]
        ==> f continuous_on circle`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `circle = IMAGE (ee o drop) (interval[vec 0,vec 1])`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; o_THM] THEN X_GEN_TAC `z:complex` THEN
    EQ_TAC THENL
     [DISCH_THEN(MP_TAC o MATCH_MP EE_ARG) THEN STRIP_TAC THEN
      EXISTS_TAC `lift(Arg z / (&2 * pi))` THEN
      ASM_REWRITE_TAC[LIFT_DROP; IN_INTERVAL_1; DROP_VEC] THEN
      ASM_REAL_ARITH_TAC;
      STRIP_TAC THEN ASM_REWRITE_TAC[EE_IN_CIRCLE]];
    MATCH_MP_TAC LEMMA_1_2_I THEN
    ASM_REWRITE_TAC[COMPACT_INTERVAL; CONTINUOUS_ON_EE]]);;

let DEFINITION_1_3 = prove
 (`!r rt rt'. rlift rt r /\ rlift rt' r
              ==> !t. t IN real_interval[&0,&1] ==> rt t = rt' t`,
  REWRITE_TAC[rlift] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\t. (rt:real->real) t - rt' t`; `real_interval[&0,&1]`]
    LEMMA_1_2_K_REAL) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[IS_REALINTERVAL_INTERVAL] THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_CONTINUOUS_ON_SUB THEN ASM_REWRITE_TAC[ETA_AX];
      REWRITE_TAC[GSYM EE_EQ] THEN ASM_MESON_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `a:real`) THEN
  SUBGOAL_THEN `a = &0` SUBST_ALL_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `&0`) THEN
    ASM_REWRITE_TAC[IN_REAL_INTERVAL] THEN REAL_ARITH_TAC;
    ASM_MESON_TAC[REAL_SUB_0]]);;

(* ------------------------------------------------------------------------- *)
(* Lemma 1.4.                                                                *)
(* ------------------------------------------------------------------------- *)

let LEMMA_1_4_A = prove
 (`(\z. z) IN classR /\ rlift (\t. t) (\z. z)`,
  MATCH_MP_TAC(TAUT `b /\ (b ==> a) ==> a /\ b`) THEN CONJ_TAC THENL
   [REWRITE_TAC[rlift; REAL_CONTINUOUS_ON_ID];
    REWRITE_TAC[classR; IN_ELIM_THM] THEN MESON_TAC[]]);;

let LEMMA_1_4_B = prove
 (`!r s rt st. rlift rt r /\ rlift st s
               ==> (r o s) IN classR /\ rlift (rt o st) (r o s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `b /\ (b ==> a) ==> a /\ b`) THEN CONJ_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[rlift]) THEN REWRITE_TAC[rlift; o_THM] THEN
    ASM_SIMP_TAC[] THEN MATCH_MP_TAC REAL_CONTINUOUS_ON_COMPOSE THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_CONTINUOUS_ON_SUBSET THEN
    EXISTS_TAC `real_interval[&0,&1]` THEN ASM_REWRITE_TAC[] THEN
    ASM SET_TAC[];
    REWRITE_TAC[classR; IN_ELIM_THM] THEN MESON_TAC[]]);;

let PCROSS_CIRCLE_QUOTIENT = prove
 (`!f:real^(1,2)finite_sum->real^N.
        (\x. f(pastecart (fstcart x) (ee(drop(sndcart x))))) continuous_on
        (interval[vec 0:real^1,vec 1] PCROSS interval[vec 0:real^1,vec 1])
        ==> f continuous_on (interval[vec 0,vec 1] PCROSS circle)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `interval[vec 0,vec 1] PCROSS circle =
    IMAGE (\x. pastecart (fstcart x) (ee(drop(sndcart x))))
          (interval[vec 0:real^1,vec 1] PCROSS interval[vec 0:real^1,vec 1])`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; FORALL_PASTECART; EXISTS_PASTECART;
                PASTECART_IN_PCROSS; FSTCART_PASTECART; SNDCART_PASTECART;
                PASTECART_INJ] THEN
    MAP_EVERY X_GEN_TAC [`s:real^1`; `z:complex`] THEN EQ_TAC THENL
     [STRIP_TAC THEN MP_TAC(SPEC `z:complex` EE_ARG) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      MAP_EVERY EXISTS_TAC [`s:real^1`; `lift(Arg z / (&2 * pi))`] THEN
      ASM_REWRITE_TAC[LIFT_DROP; IN_INTERVAL_1; DROP_VEC] THEN
      ASM_REAL_ARITH_TAC;
      STRIP_TAC THEN ASM_REWRITE_TAC[EE_IN_CIRCLE]];
    MATCH_MP_TAC LEMMA_1_2_I THEN ASM_REWRITE_TAC[o_DEF] THEN
    SIMP_TAC[COMPACT_PCROSS; COMPACT_INTERVAL] THEN
    MATCH_MP_TAC CONTINUOUS_ON_PASTECART THEN
    SIMP_TAC[LINEAR_CONTINUOUS_ON; LINEAR_FSTCART] THEN
    SUBGOAL_THEN
     `(\x. ee(drop(sndcart x))) =
      (ee o drop) o (sndcart:real^(1,1)finite_sum->real^1)`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM];
      MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN
      SIMP_TAC[LINEAR_CONTINUOUS_ON; LINEAR_SNDCART; CONTINUOUS_ON_EE]]]);;

let LEMMA_1_4_C = prove
 (`!r. r IN classR
       ==> r continuous_on circle /\ r(Cx(&1)) = Cx(&1) /\
           homotopic_in circle r (\z. z)`,
  REWRITE_TAC[classR; IN_ELIM_THM; rlift] THEN GEN_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `rt:real->real` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(lift o rt o drop) continuous_on interval[vec 0:real^1,vec 1]`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM LIFT_NUM; GSYM IMAGE_LIFT_REAL_INTERVAL;
                    GSYM REAL_CONTINUOUS_ON];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC CIRCLE_QUOTIENT THEN MATCH_MP_TAC CONTINUOUS_ON_EQ THEN
    EXISTS_TAC `(ee o drop) o (lift o rt o drop)` THEN CONJ_TAC THENL
     [REWRITE_TAC[IN_INTERVAL_1; DROP_VEC; o_THM; LIFT_DROP] THEN
      REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[IN_REAL_INTERVAL];
      MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN
      ASM_REWRITE_TAC[CONTINUOUS_ON_EE]];
    ONCE_REWRITE_TAC[GSYM EE_0] THEN
    ASM_SIMP_TAC[IN_REAL_INTERVAL; REAL_ARITH `&0 <= &0 /\ &0 <= &1`];
    ALL_TAC] THEN
  REWRITE_TAC[homotopic_in] THEN
  EXISTS_TAC `\x. ee((&1 - drop(fstcart x)) * rt(Arg(sndcart x) / (&2 * pi)) +
                     drop(fstcart x) * (Arg(sndcart x) / (&2 * pi)))` THEN
  REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART; DROP_VEC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC PCROSS_CIRCLE_QUOTIENT THEN
    REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART] THEN
    MATCH_MP_TAC CONTINUOUS_ON_EQ THEN
    EXISTS_TAC `(ee o drop) o
                (\x:real^(1,1)finite_sum.
                    (&1 - drop(fstcart x)) % (lift o rt o drop) (sndcart x) +
                    drop(fstcart x) % sndcart x)` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[FORALL_IN_PCROSS; FSTCART_PASTECART; SNDCART_PASTECART;
                  IN_INTERVAL_1; DROP_VEC; o_THM; DROP_ADD; DROP_CMUL;
                  LIFT_DROP] THEN
      MAP_EVERY X_GEN_TAC [`s:real^1`; `t:real^1`] THEN STRIP_TAC THEN
      ASM_CASES_TAC `drop t = &1` THENL
       [ASM_REWRITE_TAC[] THEN
        SIMP_TAC[EE_INTEGER; INTEGER_CLOSED; ARG_NUM; real_div;
                 REAL_MUL_LZERO] THEN
        ASM_REWRITE_TAC[REAL_MUL_RZERO; REAL_ADD_RID; REAL_MUL_RID;
                        REAL_ARITH `(&1 - s) + s = &1`] THEN
        SIMP_TAC[EE_INTEGER; INTEGER_CLOSED; EE_0];
        ASM_SIMP_TAC[ARG_EE; REAL_LT_LE]];
       MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN
       REWRITE_TAC[CONTINUOUS_ON_EE] THEN
      MATCH_MP_TAC CONTINUOUS_ON_ADD THEN CONJ_TAC THEN
      MATCH_MP_TAC CONTINUOUS_ON_MUL THEN
      SIMP_TAC[o_DEF; LIFT_SUB; LIFT_DROP; LIFT_NUM; CONTINUOUS_ON_SUB;
               CONTINUOUS_ON_CONST; LINEAR_CONTINUOUS_ON; LINEAR_FSTCART;
               LINEAR_SNDCART; ETA_AX] THEN
      SUBGOAL_THEN `(\x. lift(rt(drop(sndcart x)))) =
                    (lift o rt o drop) o
                    (sndcart:real^(1,1)finite_sum->real^1)`
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN
      SIMP_TAC[LINEAR_CONTINUOUS_ON; LINEAR_SNDCART] THEN
      MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
      EXISTS_TAC `interval[vec 0:real^1,vec 1]` THEN
      ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; FORALL_IN_PCROSS;
                      SNDCART_PASTECART] THEN
      SIMP_TAC[]];
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; EE_IN_CIRCLE];
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP EE_ARG) THEN
    REWRITE_TAC[REAL_SUB_RZERO; REAL_MUL_LID; REAL_MUL_LZERO;
                REAL_ADD_RID] THEN
    SUBGOAL_THEN `(r:complex->complex) z = r(ee(Arg z / (&2 * pi)))`
    SUBST1_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[IN_REAL_INTERVAL] THEN ASM_REAL_ARITH_TAC;
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP EE_ARG) THEN
    ASM_REWRITE_TAC[REAL_SUB_REFL; REAL_MUL_LZERO; REAL_MUL_LID;
                    REAL_ADD_LID]]);;

(* ------------------------------------------------------------------------- *)
(* Lemma 1.5: loops of the circle that do not contract.                      *)
(* ------------------------------------------------------------------------- *)

let LEMMA_1_5 = prove
 (`!u f. f real_continuous_on real_interval[&0,&1] /\
         (!t. t IN real_interval[&0,&1] ==> u(ee t) = ee(f t)) /\
         ~(f(&1) = f(&0))
         ==> ~nullhomotopic_in circle u`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[nullhomotopic_in] THEN
  DISCH_THEN(X_CHOOSE_THEN `U:complex->complex` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC `U:complex->complex` LEMMA_1_2_C) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `psi:complex->real` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `!t. ee t IN disk` ASSUME_TAC THENL
   [REWRITE_TAC[DEFINITION_1_1_C; IN_ELIM_THM; EE_IN_CIRCLE; REAL_LE_REFL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\t. (psi:complex->real)(ee t) - f t`;
                 `real_interval[&0,&1]`] LEMMA_1_2_K_REAL) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[IS_REALINTERVAL_INTERVAL] THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_CONTINUOUS_ON_SUB THEN ASM_REWRITE_TAC[ETA_AX] THEN
      REWRITE_TAC[REAL_CONTINUOUS_ON; IMAGE_LIFT_REAL_INTERVAL; LIFT_NUM] THEN
      SUBGOAL_THEN `lift o (\t. (psi:complex->real)(ee t)) o drop =
                    (lift o psi) o (ee o drop)` SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN
      REWRITE_TAC[CONTINUOUS_ON_EE] THEN
      MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `disk` THEN
      ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; o_THM];
      X_GEN_TAC `t:real` THEN DISCH_TAC THEN REWRITE_TAC[GSYM EE_EQ] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `ee t`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[EE_IN_CIRCLE]];
    DISCH_THEN(X_CHOOSE_TAC `a:real`) THEN
    FIRST_ASSUM(MP_TAC o SPEC `&0`) THEN FIRST_X_ASSUM(MP_TAC o SPEC `&1`) THEN
    REWRITE_TAC[IN_REAL_INTERVAL; REAL_POS; REAL_LE_REFL] THEN
    SUBGOAL_THEN `ee(&1) = ee(&0)` SUBST1_TAC THENL
     [REWRITE_TAC[EE_EQ; REAL_SUB_RZERO; INTEGER_CLOSED]; ALL_TAC] THEN
    UNDISCH_TAC `~((f:real->real)(&1) = f(&0))` THEN REAL_ARITH_TAC]);;

let LEMMA_1_5_ID = prove
 (`~nullhomotopic_in circle (\z. z)`,
  MATCH_MP_TAC LEMMA_1_5 THEN EXISTS_TAC `\t:real. t` THEN
  REWRITE_TAC[REAL_CONTINUOUS_ON_ID] THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Definition 1.6: the commutator loop, the grid and the collapse.  A map    *)
(* to T x T is a pair of maps to T: commloop i is c_i.                       *)
(* ------------------------------------------------------------------------- *)

let wedge = new_definition
  `wedge = {(a,b) | a IN circle /\ b IN circle /\
                    (a = Cx(&1) \/ b = Cx(&1))}`;;

let commloop = new_definition
  `commloop i z =
   let t = Arg z / (&2 * pi) in
   if t <= &1 / &4 then (if i then Cx(&1) else ee(&4 * t))
   else if t <= &1 / &2 then (if i then ee(&4 * t) else Cx(&1))
   else if t <= &3 / &4 then (if i then Cx(&1) else ee(-- &4 * t))
   else (if i then ee(-- &4 * t) else Cx(&1))`;;

let chat = new_definition
  `chat t =
   if t <= &1 / &4 then vector[&4 * t; &0]
   else if t <= &1 / &2 then vector[&1; &4 * t - &1]
   else if t <= &3 / &4 then vector[&3 - &4 * t; &1]
   else vector[&0; &4 - &4 * t]:real^2`;;

let commr = new_definition
  `commr (r:complex->complex) i z = r(commloop i z)`;;

let chatr = new_definition
  `chatr rt t = vector[rt(chat t$1); rt(chat t$2)]:real^2`;;

let grid = new_definition
  `grid = {x:real^2 | integer(x$1) \/ integer(x$2)}`;;

let collapse = new_definition
  `collapse (x:real^2) =
   if x$2 = &0 /\ &0 <= x$1 /\ x$1 <= &1 then ee(x$1) else Cx(&1)`;;

(* The table of c^ in Definition 1.6, on the closed quarters.               *)

let DEFINITION_1_6_CHAT = prove
 (`(!t. &0 <= t /\ t <= &1 / &4 ==> chat t = vector[&4 * t; &0]) /\
   (!t. &1 / &4 <= t /\ t <= &1 / &2 ==> chat t = vector[&1; &4 * t - &1]) /\
   (!t. &1 / &2 <= t /\ t <= &3 / &4 ==> chat t = vector[&3 - &4 * t; &1]) /\
   (!t. &3 / &4 <= t /\ t <= &1 ==> chat t = vector[&0; &4 - &4 * t])`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[chat] THEN
  REPEAT COND_CASES_TAC THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2] THEN
  ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Lemma 1.7.                                                                *)
(* ------------------------------------------------------------------------- *)

(* (a), c is well defined: the table of Definition 1.6 holds on the four    *)
(* quarters, closed at both ends.                                            *)

(* A goal ee x = Cx(&1), or Cx(&1) = ee x, where x is an integer between   *)
(* -4 and 4 by the assumptions.                                              *)

let EE_ONE_TAC : tactic =
  let tac n (asl,w as g) =
    let x = rand(if rand w = `Cx(&1)` then lhand w else rand w) in
    let ntm = parse_term(if n < 0 then "-- &" ^ string_of_int(-n)
                         else "&" ^ string_of_int n) in
    (SUBGOAL_THEN (mk_eq(x,ntm)) SUBST1_TAC THENL
      [ASM_REAL_ARITH_TAC;
       MATCH_MP_TAC EE_INTEGER THEN SIMP_TAC[INTEGER_CLOSED]]) g in
  (CONV_TAC SYM_CONV THEN MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `Cx(&1)` THEN
   REWRITE_TAC[] THEN NO_TAC) ORELSE
  (fun (asl,w as g) ->
     (if rand w = `Cx(&1)` then ALL_TAC else CONV_TAC SYM_CONV) g) THEN
  FIRST (map tac (-4 -- 4));;

let COMMLOOP_EE_LT1 = prove
 (`!i t. &0 <= t /\ t < &1
         ==> commloop i (ee t) =
             if t <= &1 / &4 then (if i then Cx(&1) else ee(&4 * t))
             else if t <= &1 / &2 then (if i then ee(&4 * t) else Cx(&1))
             else if t <= &3 / &4 then (if i then Cx(&1) else ee(-- &4 * t))
             else (if i then ee(-- &4 * t) else Cx(&1))`,
  SIMP_TAC[commloop; LET_DEF; LET_END_DEF; ARG_EE]);;

let COMMLOOP_ONE = prove
 (`!i. commloop i (Cx(&1)) = Cx(&1)`,
  GEN_TAC THEN ONCE_REWRITE_TAC[GSYM EE_0] THEN
  SIMP_TAC[COMMLOOP_EE_LT1; REAL_POS; REAL_LT_01; REAL_MUL_RZERO] THEN
  REWRITE_TAC[REAL_ARITH `&0 <= &1 / &4`; EE_0; COND_ID]);;

let LEMMA_1_7_A_TABLE = prove
 (`(!t. &0 <= t /\ t <= &1 / &4
       ==> commloop F (ee t) = ee(&4 * t) /\ commloop T (ee t) = Cx(&1)) /\
   (!t. &1 / &4 <= t /\ t <= &1 / &2
       ==> commloop F (ee t) = Cx(&1) /\ commloop T (ee t) = ee(&4 * t)) /\
   (!t. &1 / &2 <= t /\ t <= &3 / &4
       ==> commloop F (ee t) = ee(-- &4 * t) /\
           commloop T (ee t) = Cx(&1)) /\
   (!t. &3 / &4 <= t /\ t <= &1
       ==> commloop F (ee t) = Cx(&1) /\ commloop T (ee t) = ee(-- &4 * t))`,
  REPEAT STRIP_TAC THEN
  (ASM_CASES_TAC `t = &1` THENL
    [FIRST_X_ASSUM SUBST_ALL_TAC THEN
     SIMP_TAC[EE_INTEGER; INTEGER_CLOSED; COMMLOOP_ONE] THEN
     TRY ASM_REAL_ARITH_TAC;
     ASM_SIMP_TAC[COMMLOOP_EE_LT1; REAL_LT_LE;
                  REAL_ARITH `&1 / &4 <= t ==> &0 <= t`;
                  REAL_ARITH `&1 / &2 <= t ==> &0 <= t`;
                  REAL_ARITH `&3 / &4 <= t ==> &0 <= t`;
                  REAL_ARITH `t <= &1 / &4 ==> t <= &1`;
                  REAL_ARITH `t <= &1 / &2 ==> t <= &1`;
                  REAL_ARITH `t <= &3 / &4 ==> t <= &1`] THEN
     REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
     TRY ASM_REAL_ARITH_TAC THEN EE_ONE_TAC]));;

let ONE_IN_CIRCLE = prove
 (`Cx(&1) IN circle`,
  REWRITE_TAC[DEFINITION_1_1_C; IN_ELIM_THM; COMPLEX_NORM_CX; REAL_ABS_NUM]);;

let CONTINUOUS_ON_EE_CMUL = prove
 (`!c s. (\x. ee(c * drop x)) continuous_on s`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `(\x. ee(c * drop x)) = (ee o drop) o (\x:real^1. c % x)`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM; DROP_CMUL]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN
  SIMP_TAC[CONTINUOUS_ON_EE; CONTINUOUS_ON_CMUL; CONTINUOUS_ON_ID]);;

let QUARTERS_PASTE = prove
 (`!f:real^1->real^N.
        f continuous_on interval[lift(&0),lift(&1 / &4)] /\
        f continuous_on interval[lift(&1 / &4),lift(&1 / &2)] /\
        f continuous_on interval[lift(&1 / &2),lift(&3 / &4)] /\
        f continuous_on interval[lift(&3 / &4),lift(&1)]
        ==> f continuous_on interval[vec 0,vec 1]`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC LEMMA_1_2_B THEN
  EXISTS_TAC `{interval[lift(&0),lift(&1 / &4)],
               interval[lift(&1 / &4),lift(&1 / &2)],
               interval[lift(&1 / &2),lift(&3 / &4)],
               interval[lift(&3 / &4),lift(&1)]}` THEN
  REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY; FORALL_IN_INSERT; NOT_IN_EMPTY] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[UNIONS_INSERT; UNIONS_0; UNION_EMPTY; EXTENSION; IN_UNION;
                IN_INTERVAL_1; LIFT_DROP; DROP_VEC] THEN
    REAL_ARITH_TAC;
    REPEAT CONJ_TAC THEN MATCH_MP_TAC CLOSED_SUBSET THEN
    REWRITE_TAC[CLOSED_INTERVAL; SUBSET_INTERVAL_1; LIFT_DROP; DROP_VEC] THEN
    REAL_ARITH_TAC]);;

let QUARTER_CASES = REAL_ARITH
 `!t. &0 <= t /\ t <= &1
      ==> (&0 <= t /\ t <= &1 / &4) \/ (&1 / &4 <= t /\ t <= &1 / &2) \/
          (&1 / &2 <= t /\ t <= &3 / &4) \/ (&3 / &4 <= t /\ t <= &1)`;;

let LEMMA_1_7_A = prove
 (`(!i. commloop i continuous_on circle) /\
   (!z. z IN circle ==> (commloop F z,commloop T z) IN wedge) /\
   (!i. commloop i (Cx(&1)) = Cx(&1))`,
  REWRITE_TAC[COMMLOOP_ONE] THEN CONJ_TAC THENL
   [REWRITE_TAC[FORALL_BOOL_THM] THEN CONJ_TAC THEN
    MATCH_MP_TAC CIRCLE_QUOTIENT THEN MATCH_MP_TAC QUARTERS_PASTE THEN
    REPEAT CONJ_TAC THEN MATCH_MP_TAC CONTINUOUS_ON_EQ THENL
     [EXISTS_TAC `\x:real^1. Cx(&1)`;
      EXISTS_TAC `\x. ee(&4 * drop x)`;
      EXISTS_TAC `\x:real^1. Cx(&1)`;
      EXISTS_TAC `\x. ee(-- &4 * drop x)`;
      EXISTS_TAC `\x. ee(&4 * drop x)`;
      EXISTS_TAC `\x:real^1. Cx(&1)`;
      EXISTS_TAC `\x. ee(-- &4 * drop x)`;
      EXISTS_TAC `\x:real^1. Cx(&1)`] THEN
    REWRITE_TAC[CONTINUOUS_ON_EE_CMUL; CONTINUOUS_ON_CONST] THEN
    REWRITE_TAC[IN_INTERVAL_1; LIFT_DROP; o_THM] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[LEMMA_1_7_A_TABLE];
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN `?t. &0 <= t /\ t < &1 /\ z = ee t` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[EE_ARG]; ALL_TAC] THEN
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    REWRITE_TAC[wedge; IN_ELIM_PAIR_THM] THEN
    MP_TAC(SPEC `t:real` QUARTER_CASES) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
     STRIP_TAC THEN
     ASM_SIMP_TAC[LEMMA_1_7_A_TABLE; EE_IN_CIRCLE; ONE_IN_CIRCLE]]);;

let CLASSR_CIRCLE = prove
 (`!r. r IN classR ==> !z. z IN circle ==> r z IN circle`,
  REWRITE_TAC[classR; IN_ELIM_THM; rlift] THEN REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP EE_ARG) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `Arg z / (&2 * pi)`) THEN
  ASM_SIMP_TAC[IN_REAL_INTERVAL; REAL_LT_IMP_LE] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[EE_IN_CIRCLE]);;

let LEMMA_1_7_A_R = prove
 (`!r. r IN classR
       ==> (!i. commr r i continuous_on circle) /\
           (!z. z IN circle ==> (commr r F z,commr r T z) IN wedge) /\
           (!i. commr r i (Cx(&1)) = Cx(&1))`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LEMMA_1_4_C) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CLASSR_CIRCLE) THEN
  STRIP_ASSUME_TAC LEMMA_1_7_A THEN
  SUBGOAL_THEN `!i z. z IN circle ==> commloop i z IN circle` ASSUME_TAC THENL
   [REWRITE_TAC[FORALL_BOOL_THM] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[wedge; IN_ELIM_PAIR_THM]) THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [GEN_TAC THEN
    SUBGOAL_THEN `commr r i = r o commloop i` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; commr; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `circle` THEN
    ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE];
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `z:complex` o
      check (fun th -> can (find_term ((=) `wedge`)) (concl th))) THEN
    ASM_REWRITE_TAC[commr; wedge; IN_ELIM_PAIR_THM] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[];
    ASM_REWRITE_TAC[commr]]);;

let LEMMA_1_7_A_ID = prove
 (`commr (\z. z) = commloop`,
  REWRITE_TAC[FUN_EQ_THM; commr]);;

let CHAT_PROPS = prove
 (`(!k. 1 <= k /\ k <= 2
        ==> (\x. lift(chat(drop x)$k)) continuous_on interval[vec 0,vec 1]) /\
   (!t. t IN real_interval[&0,&1]
        ==> chat t$1 IN real_interval[&0,&1] /\
            chat t$2 IN real_interval[&0,&1] /\
            (chat t$1 = &0 \/ chat t$1 = &1 \/
             chat t$2 = &0 \/ chat t$2 = &1)) /\
   chat(&0) = vec 0 /\ chat(&1) = vec 0`,
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[ARITH_RULE `1 <= k /\ k <= 2 <=> k = 1 \/ k = 2`] THEN
    GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM SUBST1_TAC THEN
    MATCH_MP_TAC QUARTERS_PASTE THEN REPEAT CONJ_TAC THEN
    MATCH_MP_TAC CONTINUOUS_ON_EQ THENL
     [EXISTS_TAC `\x:real^1. &4 % x`;
      EXISTS_TAC `\x:real^1. vec 1:real^1`;
      EXISTS_TAC `\x:real^1. vec 3 - &4 % x`;
      EXISTS_TAC `\x:real^1. vec 0:real^1`;
      EXISTS_TAC `\x:real^1. vec 0:real^1`;
      EXISTS_TAC `\x:real^1. &4 % x - vec 1`;
      EXISTS_TAC `\x:real^1. vec 1:real^1`;
      EXISTS_TAC `\x:real^1. vec 4 - &4 % x`] THEN
    SIMP_TAC[CONTINUOUS_ON_CONST; CONTINUOUS_ON_CMUL; CONTINUOUS_ON_ID;
             CONTINUOUS_ON_SUB] THEN
    REWRITE_TAC[IN_INTERVAL_1; LIFT_DROP] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[DEFINITION_1_6_CHAT; VECTOR_2] THEN
    REWRITE_TAC[GSYM DROP_EQ; DROP_SUB; DROP_CMUL; DROP_VEC; LIFT_DROP];
    REWRITE_TAC[IN_REAL_INTERVAL] THEN GEN_TAC THEN
    DISCH_THEN(MP_TAC o MATCH_MP QUARTER_CASES) THEN STRIP_TAC THEN
    ASM_SIMP_TAC[DEFINITION_1_6_CHAT; VECTOR_2] THEN ASM_REAL_ARITH_TAC;
    SIMP_TAC[DEFINITION_1_6_CHAT; REAL_POS; REAL_ARITH `&0 <= &1 / &4`] THEN
    REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2; VEC_COMPONENT] THEN
    REAL_ARITH_TAC;
    SIMP_TAC[DEFINITION_1_6_CHAT; REAL_LE_REFL;
             REAL_ARITH `&3 / &4 <= &1`] THEN
    REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2; VEC_COMPONENT] THEN
    REAL_ARITH_TAC]);;

let COMMLOOP_EE_CHAT = prove
 (`!t. t IN real_interval[&0,&1]
       ==> commloop F (ee t) = ee(chat t$1) /\
           commloop T (ee t) = ee(chat t$2)`,
  REWRITE_TAC[IN_REAL_INTERVAL] THEN GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP QUARTER_CASES) THEN STRIP_TAC THEN
  ASM_SIMP_TAC[LEMMA_1_7_A_TABLE; DEFINITION_1_6_CHAT; VECTOR_2] THEN
  REWRITE_TAC[GSYM EE_0; EE_EQ] THEN
  CONV_TAC(ONCE_DEPTH_CONV(fun t ->
    if is_comb t && rator t = `integer` then RAND_CONV REAL_POLY_CONV t
    else failwith "")) THEN
  SIMP_TAC[INTEGER_CLOSED]);;

let LEMMA_1_7_B = prove
 (`!r rt. rlift rt r
          ==> (chatr rt o drop) continuous_on interval[vec 0,vec 1] /\
              (!t. t IN real_interval[&0,&1]
                   ==> chatr rt t IN grid INTER interval[vec 0,vec 1]) /\
              chatr rt (&0) = vec 0 /\ chatr rt (&1) = vec 0 /\
              (!t. t IN real_interval[&0,&1]
                   ==> commr r F (ee t) = ee(chatr rt t$1) /\
                       commr r T (ee t) = ee(chatr rt t$2))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[rlift]) THEN
  STRIP_ASSUME_TAC CHAT_PROPS THEN
  SUBGOAL_THEN `(lift o rt o drop) continuous_on interval[vec 0:real^1,vec 1]`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM LIFT_NUM; GSYM IMAGE_LIFT_REAL_INTERVAL;
                    GSYM REAL_CONTINUOUS_ON];
    ALL_TAC] THEN
  SUBGOAL_THEN `!t. t IN real_interval[&0,&1]
                    ==> chat t$1 IN real_interval[&0,&1] /\
                        chat t$2 IN real_interval[&0,&1]`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ONCE_REWRITE_TAC[CONTINUOUS_ON_COMPONENTWISE_LIFT] THEN
    REWRITE_TAC[DIMINDEX_2;
                ARITH_RULE `1 <= i /\ i <= 2 <=> i = 1 \/ i = 2`] THEN
    X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(\x. lift((chatr rt o drop) x$k)) =
                  (lift o rt o drop) o (\x:real^1. lift(chat(drop x)$k))`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM; LIFT_DROP; chatr] THEN
      FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC) THEN REWRITE_TAC[VECTOR_2];
      ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
    EXISTS_TAC `interval[vec 0:real^1,vec 1]` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_INTERVAL_1; LIFT_DROP;
                DROP_VEC; GSYM IN_REAL_INTERVAL] THEN
    FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC) THEN ASM_SIMP_TAC[];
    X_GEN_TAC `t:real` THEN DISCH_TAC THEN
    SUBGOAL_THEN `chat t$1 IN real_interval[&0,&1] /\
                  chat t$2 IN real_interval[&0,&1] /\
                  (chat t$1 = &0 \/ chat t$1 = &1 \/
                   chat t$2 = &0 \/ chat t$2 = &1)`
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))
    THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `rt(chat t$1) IN real_interval[&0,&1] /\
                  rt(chat t$2) IN real_interval[&0,&1]`
    MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[IN_INTER; grid; IN_ELIM_THM; IN_INTERVAL; DIMINDEX_2;
                FORALL_2; chatr; VECTOR_2; VEC_COMPONENT;
                IN_REAL_INTERVAL] THEN
    STRIP_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[INTEGER_CLOSED];
    ASM_REWRITE_TAC[chatr; CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2;
                    VEC_COMPONENT];
    ASM_REWRITE_TAC[chatr; CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2;
                    VEC_COMPONENT];
    X_GEN_TAC `t:real` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[commr; COMMLOOP_EE_CHAT; chatr; VECTOR_2]]);;

let INTEGER_01 = prove
 (`!y. integer y ==> ~(&0 < y /\ y < &1) /\ (abs y < &1 ==> y = &0)`,
  GEN_TAC THEN DISCH_TAC THEN MP_TAC(SPEC `y:real` REAL_ABS_INTEGER_LEMMA) THEN
  ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC);;

let LEMMA_1_7_C = prove
 (`collapse continuous_on grid /\
   !x. integer(x$1) /\ integer(x$2) ==> collapse x = Cx(&1)`,
  CONJ_TAC THENL
   [ALL_TAC;
    GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[collapse] THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN MATCH_MP_TAC EE_INTEGER THEN
    ASM_REWRITE_TAC[]] THEN
  MATCH_MP_TAC LEMMA_1_2_B THEN
  EXISTS_TAC `{interval[vector[&0;&0]:real^2,vector[&1;&0]],
               grid DIFF (grid INTER
                 interval(vector[&0;-- &1]:real^2,vector[&1;&1]))}` THEN
  REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY; FORALL_IN_INSERT; NOT_IN_EMPTY;
              UNIONS_2] THEN
  SUBGOAL_THEN `interval[vector[&0;&0]:real^2,vector[&1;&0]] SUBSET grid`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; grid; IN_ELIM_THM; IN_INTERVAL; DIMINDEX_2; FORALL_2;
                VECTOR_2] THEN
    GEN_TAC THEN STRIP_TAC THEN DISJ2_TAC THEN
    SUBGOAL_THEN `(x:real^2)$2 = &0` SUBST1_TAC THENL
     [ASM_REAL_ARITH_TAC; REWRITE_TAC[INTEGER_CLOSED]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:real^2. x IN grid INTER interval(vector[&0;-- &1],vector[&1;&1]) <=>
               &0 < x$1 /\ x$1 < &1 /\ x$2 = &0`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    REWRITE_TAC[IN_INTER; grid; IN_ELIM_THM; IN_INTERVAL; DIMINDEX_2;
                FORALL_2; VECTOR_2] THEN
    ASM_CASES_TAC `integer((x:real^2)$1)` THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP INTEGER_01) THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN ASM_CASES_TAC `integer((x:real^2)$2)` THEN
    ASM_REWRITE_TAC[] THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP INTEGER_01) THEN REAL_ARITH_TAC;
      ASM_MESON_TAC[INTEGER_CLOSED]];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC(SET_RULE
     `(e:A->bool) SUBSET g /\ (!x. x IN g INTER u ==> x IN e)
      ==> e UNION (g DIFF g INTER u) = g`) THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[IN_INTERVAL; DIMINDEX_2; FORALL_2; VECTOR_2] THEN
    REAL_ARITH_TAC;
    MATCH_MP_TAC CLOSED_SUBSET THEN ASM_REWRITE_TAC[CLOSED_INTERVAL];
    MATCH_MP_TAC CONTINUOUS_ON_EQ THEN
    EXISTS_TAC `(ee o drop) o (\x:real^2. lift(x$1))` THEN CONJ_TAC THENL
     [REWRITE_TAC[IN_INTERVAL; DIMINDEX_2; FORALL_2; VECTOR_2; o_THM;
                  LIFT_DROP; collapse] THEN
      GEN_TAC THEN STRIP_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
      ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN
      SIMP_TAC[CONTINUOUS_ON_EE; CONTINUOUS_ON_LIFT_COMPONENT; DIMINDEX_2;
               ARITH]];
    MATCH_MP_TAC CLOSED_IN_DIFF THEN
    SIMP_TAC[CLOSED_IN_REFL; OPEN_IN_OPEN_INTER; OPEN_INTERVAL];
    MATCH_MP_TAC CONTINUOUS_ON_EQ THEN EXISTS_TAC `\x:real^2. Cx(&1)` THEN
    REWRITE_TAC[CONTINUOUS_ON_CONST; IN_DIFF] THEN ASM_REWRITE_TAC[] THEN
    GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[collapse] THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC EE_INTEGER THEN
    SUBGOAL_THEN `(x:real^2)$1 = &0 \/ x$1 = &1` STRIP_ASSUME_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[INTEGER_CLOSED]]);;

let COLLAPSE_CHATR = prove
 (`!r rt t. rlift rt r /\ t IN real_interval[&0,&1]
            ==> collapse(chatr rt t) = ee(rt(min (&4 * t) (&1)))`,
  REWRITE_TAC[rlift; IN_REAL_INTERVAL] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ee(&1) = Cx(&1)` ASSUME_TAC THENL
   [SIMP_TAC[EE_INTEGER; INTEGER_CLOSED]; ALL_TAC] THEN
  MP_TAC(SPEC `t:real` QUARTER_CASES) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  ASM_SIMP_TAC[chatr; DEFINITION_1_6_CHAT; VECTOR_2; collapse] THENL
   [SUBGOAL_THEN `min (&4 * t) (&1) = &4 * t` SUBST1_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `&4 * t` o check (is_forall o concl)) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `&4 * t` o check (is_forall o concl)) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[]];
    SUBGOAL_THEN `min (&4 * t) (&1) = &1` SUBST1_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[];
    SUBGOAL_THEN `min (&4 * t) (&1) = &1` SUBST1_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
    ASM_REWRITE_TAC[];
    SUBGOAL_THEN `min (&4 * t) (&1) = &1` SUBST1_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[EE_0]]);;

let LEMMA_1_7_D = prove
 (`!r rt. rlift rt r
          ==> (!t. t IN real_interval[&0,&1]
                   ==> collapse(chatr rt t) = ee(rt(min (&4 * t) (&1)))) /\
              ?r'. rlift (\t. rt(min (&4 * t) (&1))) r' /\
                   !t. t IN real_interval[&0,&1]
                       ==> collapse(chatr rt t) = r'(ee t)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!t. t IN real_interval[&0,&1]
        ==> collapse(chatr rt t) = ee(rt(min (&4 * t) (&1)))`
  ASSUME_TAC THENL [ASM_MESON_TAC[COLLAPSE_CHATR]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  EXISTS_TAC `\z. collapse(chatr rt (Arg z / (&2 * pi)))` THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [rlift]) THEN
  SUBGOAL_THEN
   `!t. t IN real_interval[&0,&1]
        ==> collapse(chatr rt (Arg(ee t) / (&2 * pi))) =
            ee(rt(min (&4 * t) (&1)))`
  ASSUME_TAC THENL
   [X_GEN_TAC `t:real` THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN STRIP_TAC THEN
    ASM_CASES_TAC `t = &1` THENL
     [ASM_REWRITE_TAC[] THEN
      SIMP_TAC[EE_INTEGER; INTEGER_CLOSED; ARG_NUM; real_div;
               REAL_MUL_LZERO] THEN
      ASM_SIMP_TAC[IN_REAL_INTERVAL; REAL_POS; REAL_LE_REFL] THEN
      CONV_TAC REAL_RAT_REDUCE_CONV THEN ASM_REWRITE_TAC[] THEN
      SIMP_TAC[EE_INTEGER; INTEGER_CLOSED];
      ASM_SIMP_TAC[ARG_EE; REAL_LT_LE] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[IN_REAL_INTERVAL]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN REWRITE_TAC[rlift] THEN ASM_SIMP_TAC[] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `!t. t IN real_interval[&0,&1]
                    ==> min (&4 * t) (&1) IN real_interval[&0,&1]`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_REAL_INTERVAL] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN `(\t. (rt:real->real)(min (&4 * t) (&1))) =
                rt o (\t. min (&4 * t) (&1))`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC REAL_CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_CONTINUOUS_ON_MIN THEN
    SIMP_TAC[REAL_CONTINUOUS_ON_LMUL; REAL_CONTINUOUS_ON_ID;
             REAL_CONTINUOUS_ON_CONST];
    MATCH_MP_TAC REAL_CONTINUOUS_ON_SUBSET THEN
    EXISTS_TAC `real_interval[&0,&1]` THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE]]);;

(* ------------------------------------------------------------------------- *)
(* Lemma 1.8: peeling.  The map r' depends only on r.                        *)
(* ------------------------------------------------------------------------- *)

let COLLAPSE_IN_CIRCLE = prove
 (`!x. collapse x IN circle`,
  GEN_TAC THEN REWRITE_TAC[collapse] THEN COND_CASES_TAC THEN
  REWRITE_TAC[EE_IN_CIRCLE; ONE_IN_CIRCLE]);;

let EE_EQ_1 = prove
 (`!s. ee s = Cx(&1) <=> integer s`,
  GEN_TAC THEN REWRITE_TAC[GSYM EE_0; EE_EQ; REAL_SUB_RZERO]);;

let LEMMA_1_8 = prove
 (`!r. r IN classR
       ==> ?r'. r' IN classR /\
                !H g. (!i. H i continuous_on disk) /\
                      (!i. IMAGE (H i) disk SUBSET circle) /\
                      (!x. x IN disk ==> H F x = Cx(&1) \/ H T x = Cx(&1)) /\
                      g continuous_on circle /\
                      IMAGE g circle SUBSET circle /\
                      (!i z. z IN circle ==> H i z = commr r i (g z))
                      ==> ?H'. H' continuous_on disk /\
                               IMAGE H' disk SUBSET circle /\
                               (!z. z IN circle ==> H' z = r'(g z)) /\
                               (!x. x IN disk /\
                                    H F x = Cx(&1) /\ H T x = Cx(&1)
                                    ==> H' x = Cx(&1))`,
  GEN_TAC THEN GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [classR] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_TAC `rt:real->real`) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LEMMA_1_7_B) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LEMMA_1_7_D) THEN
  EXISTS_TAC `r':complex->complex` THEN CONJ_TAC THENL
   [REWRITE_TAC[classR; IN_ELIM_THM] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `(H:bool->complex->complex) F` LEMMA_1_2_C) THEN
  MP_TAC(SPEC `(H:bool->complex->complex) T` LEMMA_1_2_C) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `psi1:complex->real` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `psi0:complex->real` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(\z. chatr rt (Arg z / (&2 * pi))) continuous_on circle`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CIRCLE_QUOTIENT THEN MATCH_MP_TAC CONTINUOUS_ON_EQ THEN
    EXISTS_TAC `chatr rt o drop` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[IN_INTERVAL_1; DROP_VEC; o_THM] THEN
    X_GEN_TAC `x:real^1` THEN STRIP_TAC THEN
    ASM_CASES_TAC `drop x = &1` THENL
     [ASM_REWRITE_TAC[] THEN
      SIMP_TAC[EE_INTEGER; INTEGER_CLOSED; ARG_NUM; real_div;
               REAL_MUL_LZERO] THEN
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[ARG_EE; REAL_LT_LE]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!z. z IN circle ==> z IN disk` ASSUME_TAC THENL
   [REWRITE_TAC[DEFINITION_1_1_C; IN_ELIM_THM] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!z. z IN circle ==> (g:complex->complex) z IN circle`
  ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN circle
        ==> integer(psi0 z - chatr rt (Arg(g z) / (&2 * pi))$1) /\
            integer(psi1 z - chatr rt (Arg((g:complex->complex) z) /
                                       (&2 * pi))$2)`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN REWRITE_TAC[GSYM EE_EQ] THEN
    SUBGOAL_THEN `(g:complex->complex) z IN circle` MP_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP EE_ARG) THEN
    ABBREV_TAC `t = Arg((g:complex->complex) z) / (&2 * pi)` THEN
    SUBGOAL_THEN `t IN real_interval[&0,&1]` ASSUME_TAC THENL
     [ASM_SIMP_TAC[IN_REAL_INTERVAL; REAL_LT_IMP_LE]; ALL_TAC] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\z. (vector[psi0 z; psi1 z]:real^2) -
         chatr rt (Arg((g:complex->complex) z) / (&2 * pi))`; `circle`]
   LEMMA_1_2_K_PAIR) THEN
  REWRITE_TAC[LEMMA_1_2_K_CONNECTED; VECTOR_SUB_COMPONENT; VECTOR_2] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[] THEN MATCH_MP_TAC CONTINUOUS_ON_SUB THEN CONJ_TAC THENL
     [ONCE_REWRITE_TAC[CONTINUOUS_ON_COMPONENTWISE_LIFT] THEN
      REWRITE_TAC[DIMINDEX_2; FORALL_2; VECTOR_2] THEN
      CONJ_TAC THEN MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
      EXISTS_TAC `disk` THEN ASM_REWRITE_TAC[SUBSET] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[o_DEF]) THEN ASM_REWRITE_TAC[];
      SUBGOAL_THEN
       `(\z. chatr rt (Arg((g:complex->complex) z) / (&2 * pi))) =
        (\z. chatr rt (Arg z / (&2 * pi))) o g`
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `circle` THEN
      ASM_REWRITE_TAC[]];
    DISCH_THEN(X_CHOOSE_TAC `k:real^2`)] THEN
  SUBGOAL_THEN `integer((k:real^2)$1) /\ integer(k$2)` STRIP_ASSUME_TAC
  THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `Cx(&1)`) THEN
    REWRITE_TAC[ONE_IN_CIRCLE] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[VECTOR_SUB_COMPONENT; VECTOR_2] THEN
    ASM_SIMP_TAC[ONE_IN_CIRCLE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN circle
        ==> (vector[psi0 z - (k:real^2)$1; psi1 z - k$2]:real^2) =
            chatr rt (Arg((g:complex->complex) z) / (&2 * pi))`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `z:complex` o check (fun th ->
      can (find_term ((=) `k:real^2`)) (concl th) && is_forall(concl th))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2;
                VECTOR_SUB_COMPONENT] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN disk
        ==> ((H:bool->complex->complex) F x = Cx(&1) <=> integer(psi0 x)) /\
            (H T x = Cx(&1) <=> integer(psi1 x))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[EE_EQ_1]; ALL_TAC] THEN
  EXISTS_TAC
   `\x:complex. collapse(vector[psi0 x - (k:real^2)$1; psi1 x - k$2]:real^2)`
  THEN REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; COLLAPSE_IN_CIRCLE] THEN
  REPEAT CONJ_TAC THENL
   [SUBGOAL_THEN
     `(\x:complex. collapse(vector[psi0 x - (k:real^2)$1;
                                   psi1 x - k$2]:real^2)) =
      collapse o (\x. vector[psi0 x - k$1; psi1 x - k$2])`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
     [ONCE_REWRITE_TAC[CONTINUOUS_ON_COMPONENTWISE_LIFT] THEN
      REWRITE_TAC[DIMINDEX_2; FORALL_2; VECTOR_2; LIFT_SUB] THEN
      CONJ_TAC THEN MATCH_MP_TAC CONTINUOUS_ON_SUB THEN
      REWRITE_TAC[CONTINUOUS_ON_CONST] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[o_DEF]) THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `grid` THEN
      REWRITE_TAC[LEMMA_1_7_C; SUBSET; FORALL_IN_IMAGE; grid; IN_ELIM_THM;
                  VECTOR_2] THEN
      X_GEN_TAC `x:complex` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `x:complex` o check (fun th ->
        can (find_term ((=) `(\/)`)) (concl th))) THEN
      ASM_SIMP_TAC[] THEN ASM_MESON_TAC[INTEGER_CLOSED]];
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN `(g:complex->complex) z IN circle` MP_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP EE_ARG) THEN
    ABBREV_TAC `t = Arg((g:complex->complex) z) / (&2 * pi)` THEN
    SUBGOAL_THEN `t IN real_interval[&0,&1]` ASSUME_TAC THENL
     [ASM_SIMP_TAC[IN_REAL_INTERVAL; REAL_LT_IMP_LE]; ALL_TAC] THEN
    ASM_MESON_TAC[];
    X_GEN_TAC `x:complex` THEN STRIP_TAC THEN
    MATCH_MP_TAC(CONJUNCT2 LEMMA_1_7_C) THEN REWRITE_TAC[VECTOR_2] THEN
    SUBGOAL_THEN `integer((psi0:complex->real) x) /\ integer(psi1 x)`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[INTEGER_CLOSED]]);;

(* ------------------------------------------------------------------------- *)
(* Definition 1.9: the standard pants.                                       *)
(* ------------------------------------------------------------------------- *)

let phi = new_definition
  `phi i (z:real^2) =
   if i then &1 / &10 % z + vector[&4 / &5; &0]
   else &1 / &10 % z - vector[&4 / &5; &0]`;;

let pants = new_definition
  `pants = sq DIFF (IMAGE (phi F) sqo UNION IMAGE (phi T) sqo)`;;

let cuff = new_definition
  `cuff i = IMAGE (phi i) sqj`;;

(* ------------------------------------------------------------------------- *)
(* Lemma 1.10.                                                               *)
(* ------------------------------------------------------------------------- *)

let PHI_IMAGE = prove
 (`!i S w. w IN IMAGE (phi i) S <=>
           (if i then &10 % (w - vector[&4 / &5; &0])
            else &10 % (w + vector[&4 / &5; &0])) IN S`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_IMAGE; phi] THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN EQ_TAC THENL
    [DISCH_THEN(X_CHOOSE_THEN `z:real^2`
       (CONJUNCTS_THEN2 SUBST1_TAC MP_TAC)) THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    CONV_TAC VECTOR_ARITH;
    DISCH_TAC THEN EXISTS_TAC `&10 % (w - vector[&4 / &5; &0]):real^2` THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC VECTOR_ARITH;
     DISCH_THEN(X_CHOOSE_THEN `z:real^2`
       (CONJUNCTS_THEN2 SUBST1_TAC MP_TAC)) THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    CONV_TAC VECTOR_ARITH;
    DISCH_TAC THEN EXISTS_TAC `&10 % (w + vector[&4 / &5; &0]):real^2` THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC VECTOR_ARITH]);;

let IN_SQ = prove
 (`(!z. z IN sq <=> abs(z$1) <= &1 /\ abs(z$2) <= &1) /\
   (!z. z IN sqo <=> abs(z$1) < &1 /\ abs(z$2) < &1) /\
   (!z. z IN sqj <=> max (abs(z$1)) (abs(z$2)) = &1)`,
  REWRITE_TAC[DEFINITION_1_1_G_Q; SQO; DEFINITION_1_1_G_J; IN_ELIM_THM;
              supnorm] THEN
  REAL_ARITH_TAC);;

let IN_PHI = prove
 (`(!w. w IN IMAGE (phi F) sq <=>
        abs(w$1 + &4 / &5) <= &1 / &10 /\ abs(w$2) <= &1 / &10) /\
   (!w. w IN IMAGE (phi T) sq <=>
        abs(w$1 - &4 / &5) <= &1 / &10 /\ abs(w$2) <= &1 / &10) /\
   (!w. w IN IMAGE (phi F) sqo <=>
        abs(w$1 + &4 / &5) < &1 / &10 /\ abs(w$2) < &1 / &10) /\
   (!w. w IN IMAGE (phi T) sqo <=>
        abs(w$1 - &4 / &5) < &1 / &10 /\ abs(w$2) < &1 / &10) /\
   (!w. w IN cuff F <=>
        max (abs(w$1 + &4 / &5)) (abs(w$2)) = &1 / &10) /\
   (!w. w IN cuff T <=>
        max (abs(w$1 - &4 / &5)) (abs(w$2)) = &1 / &10)`,
  REWRITE_TAC[cuff; PHI_IMAGE; IN_SQ; VECTOR_MUL_COMPONENT;
              VECTOR_ADD_COMPONENT; VECTOR_SUB_COMPONENT; VECTOR_2] THEN
  REAL_ARITH_TAC);;

let IN_PANTS = prove
 (`!z. z IN pants <=>
       abs(z$1) <= &1 /\ abs(z$2) <= &1 /\
       ~(abs(z$1 + &4 / &5) < &1 / &10 /\ abs(z$2) < &1 / &10) /\
       ~(abs(z$1 - &4 / &5) < &1 / &10 /\ abs(z$2) < &1 / &10)`,
  REWRITE_TAC[pants; IN_DIFF; IN_UNION; IN_PHI; IN_SQ] THEN
  REAL_ARITH_TAC);;

let LEMMA_1_10_A = prove
 (`(!i. IMAGE (phi i) sq SUBSET {z | supnorm z <= &9 / &10} /\
        {z | supnorm z <= &9 / &10} SUBSET sqo) /\
   IMAGE (phi F) sq INTER IMAGE (phi T) sq = {}`,
  REWRITE_TAC[FORALL_BOOL_THM; SUBSET; EXTENSION; IN_INTER; NOT_IN_EMPTY;
              IN_PHI; IN_SQ; IN_ELIM_THM; supnorm] THEN
  REAL_ARITH_TAC);;

let LEMMA_1_10_B = prove
 (`sq = pants UNION IMAGE (phi F) sq UNION IMAGE (phi T) sq /\
   !i. pants INTER IMAGE (phi i) sq = cuff i`,
  REWRITE_TAC[FORALL_BOOL_THM; EXTENSION; IN_INTER; IN_UNION; IN_PANTS;
              IN_PHI; IN_SQ] THEN
  REAL_ARITH_TAC);;

let LEMMA_1_10_C = prove
 (`compact pants /\
   sqj SUBSET pants /\ cuff F SUBSET pants /\ cuff T SUBSET pants /\
   sqj INTER cuff F = {} /\ sqj INTER cuff T = {} /\ cuff F INTER cuff T = {}`,
  CONJ_TAC THENL
   [REWRITE_TAC[pants] THEN MATCH_MP_TAC COMPACT_DIFF THEN
    REWRITE_TAC[sq; COMPACT_INTERVAL] THEN MATCH_MP_TAC OPEN_UNION THEN
    CONJ_TAC THEN
    MATCH_MP_TAC(MESON[OPEN_INTERVAL]
     `(?a b:real^2. s = interval(a,b)) ==> open s`) THENL
     [MAP_EVERY EXISTS_TAC
       [`vector[-- &9 / &10; -- &1 / &10]:real^2`;
        `vector[-- &7 / &10; &1 / &10]:real^2`];
      MAP_EVERY EXISTS_TAC
       [`vector[&7 / &10; -- &1 / &10]:real^2`;
        `vector[&9 / &10; &1 / &10]:real^2`]] THEN
    REWRITE_TAC[EXTENSION; IN_PHI; IN_INTERVAL; DIMINDEX_2; FORALL_2;
                VECTOR_2] THEN
    REAL_ARITH_TAC;
    REWRITE_TAC[SUBSET; EXTENSION; IN_INTER; NOT_IN_EMPTY; IN_PANTS;
                IN_PHI; IN_SQ] THEN
    REAL_ARITH_TAC]);;

let LEMMA_1_10_D = prove
 (`!X. X IN {pants,sqj,cuff F,cuff T}
       ==> IMAGE (\z:real^2. vector[z$1; --(z$2)]) X = X`,
  REWRITE_TAC[FORALL_IN_INSERT; NOT_IN_EMPTY] THEN
  REPEAT CONJ_TAC THEN MATCH_MP_TAC(SET_RULE
   `(!x:A. f(f x) = x) /\ (!x. x IN s ==> f x IN s) ==> IMAGE f s = s`) THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2; IN_PANTS; IN_PHI;
              IN_SQ] THEN
  REAL_ARITH_TAC);;

let LEMMA_1_10_E = prove
 (`{z | &19 / &20 <= supnorm z /\ supnorm z <= &1} SUBSET pants`,
  REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_PANTS; supnorm] THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Definition 1.11.                                                          *)
(* ------------------------------------------------------------------------- *)

let nu = new_definition
  `nu (q:real^2) = inv(norm q) % q`;;

let esq = new_definition
  `esq t = inv(supnorm(ee t)) % ee t`;;

let SUPNORM_CMUL = prove
 (`!c z. supnorm(c % z) = abs c * supnorm z`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[supnorm; VECTOR_MUL_COMPONENT; REAL_ABS_MUL] THEN
  ASM_CASES_TAC `c = &0` THENL
   [ASM_REWRITE_TAC[REAL_ABS_NUM; REAL_MUL_LZERO] THEN REAL_ARITH_TAC;
    ASM_SIMP_TAC[real_max; REAL_LE_LMUL_EQ; GSYM REAL_ABS_NZ] THEN
    COND_CASES_TAC THEN REWRITE_TAC[]]);;

let SUPNORM_POS_LT = prove
 (`!z. &0 < supnorm z <=> ~(z = vec 0)`,
  REWRITE_TAC[supnorm; CART_EQ; DIMINDEX_2; FORALL_2; VEC_COMPONENT] THEN
  REAL_ARITH_TAC);;

let CONTINUOUS_ON_SUPNORM = prove
 (`!s. (\z. lift(supnorm z)) continuous_on s`,
  GEN_TAC THEN REWRITE_TAC[supnorm] THEN
  MATCH_MP_TAC CONTINUOUS_ON_MAX_1 THEN CONJ_TAC THEN
  MATCH_MP_TAC CONTINUOUS_ON_LIFT_ABS THEN
  SIMP_TAC[CONTINUOUS_ON_LIFT_COMPONENT; DIMINDEX_2; ARITH]);;

let SQJ_NONZERO = prove
 (`!q. q IN sqj ==> supnorm q = &1 /\ &0 < norm q`,
  REWRITE_TAC[DEFINITION_1_1_G_J; IN_ELIM_THM; NORM_POS_LT] THEN
  GEN_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC[GSYM SUPNORM_POS_LT] THEN
  REAL_ARITH_TAC);;

let CIRCLE_NONZERO = prove
 (`!w. w IN circle ==> norm w = &1 /\ &0 < supnorm w`,
  REWRITE_TAC[DEFINITION_1_1_C; IN_ELIM_THM; SUPNORM_POS_LT] THEN
  GEN_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC[GSYM NORM_POS_LT] THEN
  REAL_ARITH_TAC);;

let CONTINUOUS_ON_INV_SCALE = prove
 (`!c:real^N->real s.
        (\x. lift(c x)) continuous_on s /\ (!x. x IN s ==> ~(c x = &0))
        ==> (\x. inv(c x) % x) continuous_on s`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^N->bool`; `\x:real^N. inv(c x)`; `\x:real^N. x`]
    CONTINUOUS_ON_MUL) THEN
  REWRITE_TAC[CONTINUOUS_ON_ID] THEN DISCH_THEN MATCH_MP_TAC THEN
  MP_TAC(ISPECL [`c:real^N->real`; `s:real^N->bool`] CONTINUOUS_ON_INV) THEN
  ASM_REWRITE_TAC[o_DEF]);;

let DEFINITION_1_11 = prove
 (`homeomorphism (sqj,circle) (nu,\w. inv(supnorm w) % w)`,
  REWRITE_TAC[HOMEOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
  REPEAT CONJ_TAC THENL
   [SUBGOAL_THEN `nu = \q:real^2. inv(norm q) % q` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; nu]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_ON_INV_SCALE THEN
    REWRITE_TAC[REWRITE_RULE[o_DEF] CONTINUOUS_ON_LIFT_NORM] THEN
    MESON_TAC[SQJ_NONZERO; REAL_LT_REFL];
    X_GEN_TAC `q:real^2` THEN
    DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP SQJ_NONZERO) THEN
    REWRITE_TAC[DEFINITION_1_1_C; IN_ELIM_THM; nu; NORM_MUL; REAL_ABS_INV;
                REAL_ABS_NORM] THEN
    ASM_SIMP_TAC[REAL_MUL_LINV; REAL_LT_IMP_NZ];
    MATCH_MP_TAC CONTINUOUS_ON_INV_SCALE THEN
    REWRITE_TAC[CONTINUOUS_ON_SUPNORM] THEN
    MESON_TAC[CIRCLE_NONZERO; REAL_LT_REFL];
    X_GEN_TAC `w:real^2` THEN
    DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP CIRCLE_NONZERO) THEN
    REWRITE_TAC[DEFINITION_1_1_G_J; IN_ELIM_THM; SUPNORM_CMUL;
                REAL_ABS_INV] THEN
    ASM_SIMP_TAC[REAL_MUL_LINV; REAL_LT_IMP_NZ;
                 REAL_ARITH `&0 < x ==> abs x = x`];
    X_GEN_TAC `q:real^2` THEN
    DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP SQJ_NONZERO) THEN
    ASM_REWRITE_TAC[nu; SUPNORM_CMUL; REAL_ABS_INV; REAL_ABS_NORM;
                    REAL_MUL_RID; REAL_INV_INV; VECTOR_MUL_ASSOC] THEN
    ASM_SIMP_TAC[REAL_MUL_RINV; REAL_LT_IMP_NZ; VECTOR_MUL_LID];
    X_GEN_TAC `w:real^2` THEN
    DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP CIRCLE_NONZERO) THEN
    ASM_REWRITE_TAC[nu; NORM_MUL; REAL_ABS_INV; REAL_MUL_RID;
                    REAL_INV_INV; VECTOR_MUL_ASSOC] THEN
    ASM_SIMP_TAC[REAL_ARITH `&0 < x ==> abs x = x`; REAL_MUL_RINV;
                 REAL_LT_IMP_NZ; VECTOR_MUL_LID]]);;

(* ------------------------------------------------------------------------- *)
(* Lemma 1.12: homeomorphisms of J.                                          *)
(* ------------------------------------------------------------------------- *)

let NU_HOMEO = prove
 (`(!q. q IN sqj ==> inv(supnorm(nu q)) % nu q = q) /\
   (!q. q IN sqj ==> nu q IN circle) /\
   nu continuous_on sqj /\
   (!w. w IN circle ==> nu(inv(supnorm w) % w) = w) /\
   (!w. w IN circle ==> inv(supnorm w) % w IN sqj) /\
   (\w. inv(supnorm w) % w) continuous_on circle`,
  MP_TAC DEFINITION_1_11 THEN REWRITE_TAC[homeomorphism] THEN SET_TAC[]);;

let ESQ_IN_SQJ = prove
 (`!t. esq t IN sqj`,
  SIMP_TAC[esq; NU_HOMEO; EE_IN_CIRCLE]);;

let NU_ESQ = prove
 (`!t. nu(esq t) = ee t`,
  SIMP_TAC[esq; NU_HOMEO; EE_IN_CIRCLE]);;

let ESQ_NU = prove
 (`!q t. q IN sqj /\ nu q = ee t ==> q = esq t`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[esq] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[NU_HOMEO]);;

let ESQ_EQ = prove
 (`!s t. esq s = esq t <=> integer(s - t)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM EE_EQ] THEN EQ_TAC THENL
   [DISCH_THEN(MP_TAC o AP_TERM `nu`) THEN REWRITE_TAC[NU_ESQ];
    SIMP_TAC[esq]]);;

let CONTINUOUS_ON_ESQ = prove
 (`!s. (esq o drop) continuous_on s`,
  GEN_TAC THEN
  SUBGOAL_THEN `esq o drop = (\w. inv(supnorm w) % w) o (ee o drop)`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM; esq]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN REWRITE_TAC[CONTINUOUS_ON_EE] THEN
  MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `circle` THEN
  REWRITE_TAC[NU_HOMEO; SUBSET; FORALL_IN_IMAGE; o_THM; EE_IN_CIRCLE]);;

let INTEGER_SMALL = prove
 (`!k. integer k /\ abs k < &1 ==> k = &0`,
  GEN_TAC THEN STRIP_TAC THEN MP_TAC(SPEC `k:real` REAL_ABS_INTEGER_LEMMA) THEN
  ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC);;

let LEMMA_1_12 = prove
 (`!u u'. homeomorphism (sqj,sqj) (u,u')
          ==> ?sigma ut.
                (sigma = &1 \/ sigma = -- &1) /\
                ut real_continuous_on (:real) /\
                ((!s t. s < t ==> ut s < ut t) \/
                 (!s t. s < t ==> ut t < ut s)) /\
                (!t. ut(t + &1) = ut t + sigma) /\
                (!t. u(esq t) = esq(ut t)) /\
                (sigma = &1 ==> !s t. s < t ==> ut s < ut t) /\
                (sigma = -- &1 ==> !s t. s < t ==> ut t < ut s)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[HOMEOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
  STRIP_TAC THEN
  (* the logarithm of nu o u o E on the line *)
  MP_TAC(ISPECL [`\x:real^1. nu((u:real^2->real^2)(esq(drop x)))`;
                 `(:real^1)`] LEMMA_1_2_C_INTERVAL) THEN
  REWRITE_TAC[IS_INTERVAL_UNIV; SUBSET; FORALL_IN_IMAGE; IN_UNIV] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[NU_HOMEO; ESQ_IN_SQJ] THEN
    SUBGOAL_THEN `(\x:real^1. nu((u:real^2->real^2)(esq(drop x)))) =
                  nu o u o (esq o drop)` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    REPEAT(MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN CONJ_TAC) THEN
    REWRITE_TAC[CONTINUOUS_ON_ESQ] THEN
    MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `sqj` THEN
    ASM_REWRITE_TAC[NU_HOMEO; SUBSET; FORALL_IN_IMAGE; o_THM] THEN
    ASM_SIMP_TAC[ESQ_IN_SQJ];
    DISCH_THEN(X_CHOOSE_THEN `psi:real^1->real` STRIP_ASSUME_TAC)] THEN
  ABBREV_TAC `ut = \t. (psi:real^1->real)(lift t)` THEN
  SUBGOAL_THEN `ut real_continuous_on (:real)` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_CONTINUOUS_ON; IMAGE_LIFT_UNIV] THEN EXPAND_TAC "ut" THEN
    UNDISCH_TAC `(lift o (psi:real^1->real)) continuous_on (:real^1)` THEN
    REWRITE_TAC[o_DEF; LIFT_DROP];
    ALL_TAC] THEN
  SUBGOAL_THEN `!t. nu((u:real^2->real^2)(esq t)) = ee(ut t)` ASSUME_TAC THENL
   [GEN_TAC THEN EXPAND_TAC "ut" THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `lift t`) THEN REWRITE_TAC[LIFT_DROP];
    ALL_TAC] THEN
  SUBGOAL_THEN `!t. (u:real^2->real^2)(esq t) = esq(ut t)` ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC ESQ_NU THEN ASM_SIMP_TAC[ESQ_IN_SQJ];
    ALL_TAC] THEN
  SUBGOAL_THEN `!s t. (ut:real->real) s = ut t ==> integer(s - t)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM ESQ_EQ] THEN
    SUBGOAL_THEN `(u:real^2->real^2)(esq s) = u(esq t)` MP_TAC THENL
     [ASM_REWRITE_TAC[]; ASM_MESON_TAC[ESQ_IN_SQJ]];
    ALL_TAC] THEN
  (* ut(t + 1) - ut(t) is a constant sigma *)
  MP_TAC(ISPECL [`\t. (ut:real->real)(t + &1) - ut t`; `(:real)`]
    LEMMA_1_2_K_REAL) THEN
  REWRITE_TAC[IS_REALINTERVAL_UNIV; IN_UNIV] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC REAL_CONTINUOUS_ON_SUB THEN ASM_REWRITE_TAC[ETA_AX] THEN
      SUBGOAL_THEN `(\t. (ut:real->real)(t + &1)) = ut o (\t. t + &1)`
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC REAL_CONTINUOUS_ON_COMPOSE THEN
      SIMP_TAC[REAL_CONTINUOUS_ON_ADD; REAL_CONTINUOUS_ON_ID;
               REAL_CONTINUOUS_ON_CONST] THEN
      MATCH_MP_TAC REAL_CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `(:real)` THEN
      ASM_REWRITE_TAC[SUBSET_UNIV];
      GEN_TAC THEN REWRITE_TAC[GSYM EE_EQ] THEN
      SUBGOAL_THEN `!t. ee(ut t) = nu((u:real^2->real^2)(esq t))`
       (fun th -> REWRITE_TAC[th]) THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      AP_TERM_TAC THEN AP_TERM_TAC THEN
      REWRITE_TAC[ESQ_EQ; REAL_ARITH `(t + &1) - t = &1`; INTEGER_CLOSED]];
    DISCH_THEN(X_CHOOSE_THEN `sigma:real` (ASSUME_TAC o REWRITE_RULE
      [REAL_ARITH `a - b:real = c <=> a = b + c`]))] THEN
  SUBGOAL_THEN `!n t. (ut:real->real)(t + &n) = ut t + &n * sigma`
  ASSUME_TAC THENL
   [INDUCT_TAC THEN
    ASM_REWRITE_TAC[REAL_ADD_RID; REAL_MUL_LZERO; GSYM REAL_OF_NUM_SUC;
                    REAL_ADD_ASSOC] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!k t. integer k ==> (ut:real->real)(t + k) = ut t + k * sigma`
  ASSUME_TAC THENL
   [REWRITE_TAC[is_int] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`n:num`; `t + -- &n`]) THEN
    REWRITE_TAC[REAL_ARITH `(t + -- n) + n = t`] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!s t. (ut:real->real) s = ut t ==> (s - t) * sigma = &0`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`s - t:real`; `t:real`]) THEN
    ASM_SIMP_TAC[REAL_ARITH `t + (s - t) = s`] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~((ut:real->real)(&1 / &2) = ut(&0))` ASSUME_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `!s t. (ut:real->real) s = ut t ==> integer(s - t)` THEN
    DISCH_THEN(MP_TAC o SPECL [`&1 / &2`; `&0`]) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP(REWRITE_RULE[IMP_CONJ] INTEGER_SMALL)) THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  (* intermediate values of ut on an interval [a,b] *)
  SUBGOAL_THEN
   `!a b y. a <= b /\ ((ut:real->real) a <= y /\ y <= ut b \/
                       ut b <= y /\ y <= ut a)
            ==> ?x. a <= x /\ x <= b /\ ut x = y`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    STRIP_TAC THENL
     [MP_TAC(ISPECL [`ut:real->real`; `real_interval[a,b]`; `a:real`;
                     `b:real`; `y:real`] LEMMA_1_2_J);
      MP_TAC(ISPECL [`ut:real->real`; `real_interval[a,b]`; `b:real`;
                     `a:real`; `y:real`] LEMMA_1_2_J)] THEN
    ASM_REWRITE_TAC[IS_REALINTERVAL_INTERVAL; IN_REAL_INTERVAL;
                    REAL_LE_REFL] THEN
    (ANTS_TAC THENL
      [MATCH_MP_TAC REAL_CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `(:real)` THEN
       ASM_REWRITE_TAC[SUBSET_UNIV];
       MESON_TAC[]]);
    ALL_TAC] THEN
  (* sigma is not 0 *)
  SUBGOAL_THEN `~(sigma = &0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    SUBGOAL_THEN `(ut:real->real)(&1) = ut(&0)` ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `&0` o check (fun th ->
        can (find_term ((=) `&1`)) (concl th) && is_forall(concl th) &&
        not(can (find_term ((=) `integer`)) (concl th)))) THEN
      REWRITE_TAC[REAL_ADD_LID] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    FIRST_ASSUM(fun th ->
      MP_TAC(SPECL [`&0`; `&1 / &2`;
                    `((ut:real->real)(&0) + ut(&1 / &2)) / &2`] th) THEN
      MP_TAC(SPECL [`&1 / &2`; `&1`;
                    `((ut:real->real)(&0) + ut(&1 / &2)) / &2`] th)) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `t2:real` STRIP_ASSUME_TAC) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `t1:real` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `integer(t1 - t2)` ASSUME_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_CASES_TAC `abs(t1 - t2) < &1` THENL
     [MP_TAC(SPEC `t1 - t2:real` INTEGER_SMALL) THEN ASM_REWRITE_TAC[] THEN
      DISCH_TAC THEN
      SUBGOAL_THEN `t1 = &1 / &2` SUBST_ALL_TAC THENL
       [ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC];
      SUBGOAL_THEN `t1 = &0` SUBST_ALL_TAC THENL
       [ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC]];
    ALL_TAC] THEN
  (* so ut is injective, and strictly monotone *)
  SUBGOAL_THEN `(!s t. s < t ==> (ut:real->real) s < ut t) \/
                (!s t. s < t ==> (ut:real->real) t < ut s)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ut:real->real`; `(:real)`] LEMMA_1_2_H) THEN
    ASM_REWRITE_TAC[IS_REALINTERVAL_UNIV; IN_UNIV] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    MAP_EVERY X_GEN_TAC [`a:real`; `b:real`] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`a:real`; `b:real`] o check (fun th ->
      can (find_term ((=) `sigma:real`)) (concl th) &&
      can (find_term ((=) `(-):real->real->real`)) (concl th))) THEN
    ASM_REWRITE_TAC[REAL_ENTIRE] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!s t. integer((ut:real->real) s - ut t) ==> integer(s - t)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[GSYM ESQ_EQ] THEN
    SUBGOAL_THEN `!t. esq(ut t) = (u:real^2->real^2)(esq t)`
     (fun th -> REWRITE_TAC[th]) THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_MESON_TAC[ESQ_IN_SQJ];
    ALL_TAC] THEN
  SUBGOAL_THEN `integer sigma` ASSUME_TAC THENL
   [SUBGOAL_THEN `sigma = (ut:real->real)(&0 + &1) - ut(&0)` SUBST1_TAC THENL
     [ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[GSYM ESQ_EQ] THEN
    SUBGOAL_THEN `!t. esq(ut t) = (u:real^2->real^2)(esq t)`
     (fun th -> REWRITE_TAC[th]) THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    AP_TERM_TAC THEN
    REWRITE_TAC[ESQ_EQ; REAL_ARITH `(&0 + &1) - &0 = &1`; INTEGER_CLOSED];
    ALL_TAC] THEN
  SUBGOAL_THEN `(ut:real->real)(&1) = ut(&0) + sigma` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `&0` o check (fun th ->
      is_forall(concl th) &&
      (let v,b = dest_forall(concl th) in is_eq b &&
       can (find_term ((=) `sigma:real`)) b && type_of v = `:real`))) THEN
    REWRITE_TAC[REAL_ADD_LID];
    ALL_TAC] THEN
  (* a value ut(0) + e between ut(0) and ut(1), with e = 1 or -1, is taken  *)
  (* at 1 only: so sigma = e                                                 *)
  SUBGOAL_THEN
   `!e. (e = &1 \/ e = -- &1) /\
        ((ut:real->real)(&0) <= ut(&0) + e /\ ut(&0) + e <= ut(&1) \/
         ut(&1) <= ut(&0) + e /\ ut(&0) + e <= ut(&0))
        ==> sigma = e`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN
    SUBGOAL_THEN `?t. &0 <= t /\ t <= &1 /\ (ut:real->real) t = ut(&0) + e`
    STRIP_ASSUME_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[REAL_POS];
      ALL_TAC] THEN
    SUBGOAL_THEN `integer(t - &0)` MP_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[REAL_ARITH `(a + e) - a:real = e`] THEN
      FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC o check (fun th ->
        is_disj(concl th) && is_eq(lhand(concl th)))) THEN
      SIMP_TAC[INTEGER_CLOSED];
      ALL_TAC] THEN
    REWRITE_TAC[REAL_SUB_RZERO] THEN DISCH_TAC THEN
    ASM_CASES_TAC `abs t < &1` THENL
     [MP_TAC(SPEC `t:real` INTEGER_SMALL) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN SUBST_ALL_TAC THEN ASM_REAL_ARITH_TAC;
      SUBGOAL_THEN `t = &1` SUBST_ALL_TAC THENL
       [ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC]];
    ALL_TAC] THEN
  SUBGOAL_THEN `sigma = &1 \/ sigma = -- &1` ASSUME_TAC THENL
   [MP_TAC(SPEC `sigma:real` REAL_ABS_INTEGER_LEMMA) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    ASM_CASES_TAC `&0 < sigma` THENL [DISJ1_TAC; DISJ2_TAC] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`sigma:real`; `ut:real->real`] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(DISJ_CASES_TAC o check (fun th ->
    is_disj(concl th) && is_forall(lhand(concl th)))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST_ALL_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`&0`; `&1`] o check (fun th ->
    is_forall(concl th) &&
    can (find_term ((=) `(<):real->real->bool`)) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Lemma 1.13: extension over the pants.                                     *)
(* ------------------------------------------------------------------------- *)

(* For the proof of Lemma 1.13: jmap f is the map E(t) |-> E(f t) of J,     *)
(* and jfam sigma ut l is the function (1-l) sigma t + l ut(t), so that     *)
(* jmap (jfam sigma ut l) is the map m_l of the blueprint.                   *)

let jmap = new_definition
  `jmap (f:real->real) (q:real^2) = esq(f(Arg(nu q) / (&2 * pi)))`;;

let ESQ_ARG = prove
 (`!q. q IN sqj ==> esq(Arg(nu q) / (&2 * pi)) = q`,
  REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC ESQ_NU THEN
  ASM_SIMP_TAC[EE_ARG; NU_HOMEO]);;

let SHIFT_INTEGER = prove
 (`!f sigma. (!t. f(t + &1) = f t + sigma)
             ==> !k t. integer k ==> f(t + k) = f t + k * sigma`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `!n t. (f:real->real)(t + &n) = f t + &n * sigma`
  ASSUME_TAC THENL
   [INDUCT_TAC THEN
    ASM_REWRITE_TAC[REAL_ADD_RID; REAL_MUL_LZERO; GSYM REAL_OF_NUM_SUC;
                    REAL_ADD_ASSOC] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[is_int] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`n:num`; `t + -- &n`]) THEN
  REWRITE_TAC[REAL_ARITH `(t + -- n) + n = t`] THEN REAL_ARITH_TAC);;

let JMAP_ESQ = prove
 (`!f sigma. integer sigma /\ (!t. f(t + &1) = f t + sigma)
             ==> !t. jmap f (esq t) = esq(f t)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[jmap; NU_ESQ; ESQ_EQ] THEN
  MP_TAC(SPEC `ee t` EE_ARG) THEN REWRITE_TAC[EE_IN_CIRCLE; EE_EQ] THEN
  ABBREV_TAC `t0 = Arg(ee t) / (&2 * pi)` THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPECL [`t0 - t:real`; `t:real`] o
              MATCH_MP SHIFT_INTEGER) THEN
  ASM_REWRITE_TAC[REAL_ARITH `t + (t0 - t) = t0`] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[REAL_ARITH `(a + b) - a:real = b`] THEN
  ASM_SIMP_TAC[INTEGER_CLOSED]);;

let JMAP_INJ = prove
 (`!f sigma. (sigma = &1 \/ sigma = -- &1) /\
             (!t. f(t + &1) = f t + sigma) /\
             (!s t. f s = f t ==> s = t)
             ==> !q1 q2. q1 IN sqj /\ q2 IN sqj /\ jmap f q1 = jmap f q2
                         ==> q1 = q2`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[jmap; ESQ_EQ] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (ASSUME_TAC o MATCH_MP ESQ_ARG)
   (CONJUNCTS_THEN2 (ASSUME_TAC o MATCH_MP ESQ_ARG) MP_TAC)) THEN
  ABBREV_TAC `t1 = Arg(nu(q1:real^2)) / (&2 * pi)` THEN
  ABBREV_TAC `t2 = Arg(nu(q2:real^2)) / (&2 * pi)` THEN
  ABBREV_TAC `k = (f:real->real) t1 - f t2` THEN DISCH_TAC THEN
  SUBGOAL_THEN `integer sigma` ASSUME_TAC THENL
   [ASM_MESON_TAC[INTEGER_CLOSED]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPECL [`k * sigma:real`; `t2:real`] o
              MATCH_MP SHIFT_INTEGER) THEN
  ASM_SIMP_TAC[INTEGER_CLOSED] THEN
  SUBGOAL_THEN `(k * sigma) * sigma = k` SUBST1_TAC THENL
   [FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC o check (is_disj o concl)) THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `t1 = t2 + k * sigma` ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "k" THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MAP_EVERY EXPAND_TAC ["q1"; "q2"] THEN
  ASM_REWRITE_TAC[ESQ_EQ; REAL_ARITH `(a + b) - a:real = b`] THEN
  ASM_SIMP_TAC[INTEGER_CLOSED]);;

let SHIFT_SURJ = prove
 (`!f sigma. (sigma = &1 \/ sigma = -- &1) /\
             f real_continuous_on (:real) /\
             (!t. f(t + &1) = f t + sigma)
             ==> !y. ?t. f t = y`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) THEN GEN_TAC THEN
  X_CHOOSE_TAC `n:num` (SPEC `abs(y - (f:real->real)(&0))`
    REAL_ARCH_SIMPLE) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP SHIFT_INTEGER) THEN
  DISCH_THEN(fun th ->
    MP_TAC(SPECL [`&n`; `&0`] th) THEN MP_TAC(SPECL [`-- &n`; `&0`] th)) THEN
  SIMP_TAC[INTEGER_CLOSED; REAL_ADD_LID] THEN REPEAT DISCH_TAC THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN SUBST_ALL_TAC o check (is_disj o concl)) THENL
   [MP_TAC(ISPECL [`f:real->real`; `(:real)`; `-- &n`; `&n`; `y:real`]
      LEMMA_1_2_J);
    MP_TAC(ISPECL [`f:real->real`; `(:real)`; `&n`; `-- &n`; `y:real`]
      LEMMA_1_2_J)] THEN
  ASM_REWRITE_TAC[IS_REALINTERVAL_UNIV; IN_UNIV] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC);;

let JMAP_SURJ = prove
 (`!f sigma. (sigma = &1 \/ sigma = -- &1) /\
             f real_continuous_on (:real) /\
             (!t. f(t + &1) = f t + sigma)
             ==> !q'. q' IN sqj ==> ?q. q IN sqj /\ jmap f q = q'`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN X_GEN_TAC `q':real^2` THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP ESQ_ARG) THEN
  FIRST_ASSUM(MP_TAC o SPEC `Arg(nu(q':real^2)) / (&2 * pi)` o
              MATCH_MP SHIFT_SURJ) THEN
  DISCH_THEN(X_CHOOSE_TAC `t:real`) THEN EXISTS_TAC `esq t` THEN
  REWRITE_TAC[ESQ_IN_SQJ] THEN
  MP_TAC(ISPECL [`f:real->real`; `sigma:real`] JMAP_ESQ) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[INTEGER_CLOSED]; ALL_TAC] THEN
  DISCH_THEN(fun th -> ASM_REWRITE_TAC[th]));;

let EE_NEG = prove
 (`!t. ee(--t) = cnj(ee t)`,
  GEN_TAC THEN REWRITE_TAC[ee; CNJ_CEXP; CNJ_MUL; CNJ_CX; CNJ_II] THEN
  AP_TERM_TAC THEN REWRITE_TAC[REAL_MUL_RNEG; CX_NEG] THEN
  CONV_TAC COMPLEX_RING);;

let ESQ_NEG = prove
 (`!t. esq(--t) = vector[esq t$1; --(esq t$2)]`,
  GEN_TAC THEN REWRITE_TAC[esq; EE_NEG] THEN
  SUBGOAL_THEN `supnorm(cnj(ee t)) = supnorm(ee t)` SUBST1_TAC THENL
   [REWRITE_TAC[supnorm; GSYM RE_DEF; GSYM IM_DEF; RE_CNJ; IM_CNJ] THEN
    REAL_ARITH_TAC;
    REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2;
                VECTOR_MUL_COMPONENT; GSYM RE_DEF; GSYM IM_DEF; RE_CNJ;
                IM_CNJ] THEN
    REAL_ARITH_TAC]);;

let PCROSS_SQJ_QUOTIENT = prove
 (`!f:real^(1,2)finite_sum->real^N.
        (\x. f(pastecart (fstcart x) (esq(drop(sndcart x))))) continuous_on
        (interval[vec 0:real^1,vec 1] PCROSS interval[vec 0:real^1,vec 1])
        ==> f continuous_on (interval[vec 0,vec 1] PCROSS sqj)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `interval[vec 0,vec 1] PCROSS sqj =
    IMAGE (\x. pastecart (fstcart x) (esq(drop(sndcart x))))
          (interval[vec 0:real^1,vec 1] PCROSS interval[vec 0:real^1,vec 1])`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; FORALL_PASTECART; EXISTS_PASTECART;
                PASTECART_IN_PCROSS; FSTCART_PASTECART; SNDCART_PASTECART;
                PASTECART_INJ] THEN
    MAP_EVERY X_GEN_TAC [`s:real^1`; `z:real^2`] THEN EQ_TAC THENL
     [STRIP_TAC THEN
      MP_TAC(SPEC `nu(z:real^2)` EE_ARG) THEN ASM_SIMP_TAC[NU_HOMEO] THEN
      STRIP_TAC THEN
       MAP_EVERY EXISTS_TAC
        [`s:real^1`; `lift(Arg(nu(z:real^2)) / (&2 * pi))`] THEN
      ASM_SIMP_TAC[LIFT_DROP; IN_INTERVAL_1; DROP_VEC; ESQ_ARG] THEN
      ASM_REAL_ARITH_TAC;
      STRIP_TAC THEN ASM_REWRITE_TAC[ESQ_IN_SQJ]];
    MATCH_MP_TAC LEMMA_1_2_I THEN ASM_REWRITE_TAC[o_DEF] THEN
    SIMP_TAC[COMPACT_PCROSS; COMPACT_INTERVAL] THEN
    MATCH_MP_TAC CONTINUOUS_ON_PASTECART THEN
    SIMP_TAC[LINEAR_CONTINUOUS_ON; LINEAR_FSTCART] THEN
    SUBGOAL_THEN
     `(\x. esq(drop(sndcart x))) =
      (esq o drop) o (sndcart:real^(1,1)finite_sum->real^1)`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM];
      MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN
      SIMP_TAC[LINEAR_CONTINUOUS_ON; LINEAR_SNDCART; CONTINUOUS_ON_ESQ]]]);;

let CONVEX_POS = prove
 (`!l a d. &0 <= l /\ l <= &1 /\ &0 < a /\ &0 < d
           ==> &0 < (&1 - l) * a + l * d`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `l = &1` THENL
   [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LTE_ADD THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_MUL; MATCH_MP_TAC REAL_LE_MUL] THEN
    ASM_REAL_ARITH_TAC]);;

let jfam = new_definition
  `jfam sigma (ut:real->real) l = \t. (&1 - l) * sigma * t + l * ut t`;;

let JFAM = prove
 (`!sigma ut l.
        (sigma = &1 \/ sigma = -- &1) /\
        ut real_continuous_on (:real) /\
        (!t. ut(t + &1) = ut t + sigma) /\
        (sigma = &1 ==> !s t. s < t ==> ut s < ut t) /\
        (sigma = -- &1 ==> !s t. s < t ==> ut t < ut s) /\
        &0 <= l /\ l <= &1
        ==> jfam sigma ut l real_continuous_on (:real) /\
            (!t. jfam sigma ut l (t + &1) = jfam sigma ut l t + sigma) /\
            (!s t. jfam sigma ut l s = jfam sigma ut l t ==> s = t)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[jfam] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC REAL_CONTINUOUS_ON_ADD THEN CONJ_TAC THEN
    MATCH_MP_TAC REAL_CONTINUOUS_ON_LMUL THEN
    ASM_SIMP_TAC[REAL_CONTINUOUS_ON_LMUL; REAL_CONTINUOUS_ON_ID; ETA_AX];
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    SUBGOAL_THEN
     `!s t. s < t
            ==> ~((&1 - l) * sigma * s + l * ut s =
                  (&1 - l) * sigma * t + l * (ut:real->real) t)`
     (fun th -> MESON_TAC[th; REAL_LT_TOTAL]) THEN
    REPEAT STRIP_TAC THEN
     FIRST_X_ASSUM(DISJ_CASES_THEN SUBST_ALL_TAC o
                   check (is_disj o concl)) THENL
     [MP_TAC(SPECL [`l:real`; `t - s:real`;
                    `(ut:real->real) t - ut s`] CONVEX_POS);
      MP_TAC(SPECL [`l:real`; `t - s:real`;
                    `(ut:real->real) s - ut t`] CONVEX_POS)] THEN
    ASM_SIMP_TAC[REAL_SUB_LT] THEN
     RULE_ASSUM_TAC(REWRITE_RULE
      [REAL_ARITH `~(&1 = -- &1) /\ ~(-- &1 = &1)`]) THEN
    ASM_SIMP_TAC[REAL_SUB_LT] THEN ASM_REAL_ARITH_TAC]);;

let SIGMA_REFLECTION = prove
 (`!sigma. sigma = &1 \/ sigma = -- &1
           ==> (!z:real^2. vector[(vector[z$1; sigma * z$2]:real^2)$1;
                                  sigma *
                                  (vector[z$1; sigma * z$2]:real^2)$2] =
                           z) /\
               (!z:real^2. supnorm(vector[z$1; sigma * z$2]) = supnorm z) /\
               (!z:real^2. z IN pants ==> vector[z$1; sigma * z$2] IN pants) /\
               (!i z:real^2. z IN cuff i
                             ==> vector[z$1; sigma * z$2] IN cuff i)`,
  GEN_TAC THEN DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC) THEN
  REWRITE_TAC[FORALL_BOOL_THM; CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2;
              IN_PANTS; IN_PHI; supnorm] THEN
  REAL_ARITH_TAC);;

let SQJ_SCALE = prove
 (`!z. &0 < supnorm z ==> inv(supnorm z) % z IN sqj`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[DEFINITION_1_1_G_J; IN_ELIM_THM; SUPNORM_CMUL; REAL_ABS_INV] THEN
  ASM_SIMP_TAC[REAL_ARITH `&0 < x ==> abs x = x`; REAL_MUL_LINV;
               REAL_LT_IMP_NZ]);;

let JMAP_SUPNORM = prove
 (`!f q. jmap f q IN sqj /\ supnorm(jmap f q) = &1`,
  REPEAT GEN_TAC THEN
  MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN
  CONJ_TAC THENL [REWRITE_TAC[jmap; ESQ_IN_SQJ]; ALL_TAC] THEN
  SIMP_TAC[DEFINITION_1_1_G_J; IN_ELIM_THM]);;

let CLOSED_SUPNORM = prove
 (`!a b. closed {z | a <= supnorm z /\ supnorm z <= b}`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`\z:real^2. lift(supnorm z)`; `(:real^2)`;
                 `interval[lift a,lift b]`] CONTINUOUS_CLOSED_PREIMAGE) THEN
  REWRITE_TAC[CONTINUOUS_ON_SUPNORM; CLOSED_UNIV; CLOSED_INTERVAL; IN_UNIV;
              IN_INTERVAL_1; LIFT_DROP]);;

let CONTINUOUS_ON_REFLECT = prove
 (`!sigma s. (\z:real^2. vector[z$1; sigma * z$2]:real^2) continuous_on s`,
  REPEAT GEN_TAC THEN ONCE_REWRITE_TAC[CONTINUOUS_ON_COMPONENTWISE_LIFT] THEN
  REWRITE_TAC[DIMINDEX_2; FORALL_2; VECTOR_2; LIFT_CMUL] THEN
  SIMP_TAC[CONTINUOUS_ON_CMUL; CONTINUOUS_ON_LIFT_COMPONENT; DIMINDEX_2;
           ARITH]);;

let LEMMA_1_13 = prove
 (`!u u'. homeomorphism (sqj,sqj) (u,u')
          ==> ?U U'. homeomorphism (pants,pants) (U,U') /\
                     (!z. z IN sqj ==> U z = u z) /\
                     IMAGE U (cuff F) = cuff F /\
                     IMAGE U (cuff T) = cuff T`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP LEMMA_1_12) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`sigma:real`; `ut:real->real`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (K ALL_TAC) STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `integer sigma` ASSUME_TAC THENL
   [ASM_MESON_TAC[INTEGER_CLOSED]; ALL_TAC] THEN
  (* the bijections m_lambda of J, lambda in [0,1] *)
  SUBGOAL_THEN
   `!l. &0 <= l /\ l <= &1
        ==> jfam sigma ut l real_continuous_on (:real) /\
            (!t. jfam sigma ut l (t + &1) = jfam sigma ut l t + sigma) /\
            (!s t. jfam sigma ut l s = jfam sigma ut l t ==> s = t)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC JFAM THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!l t. &0 <= l /\ l <= &1
           ==> jmap (jfam sigma ut l) (esq t) = esq(jfam sigma ut l t)) /\
    (!l q1 q2. &0 <= l /\ l <= &1 /\ q1 IN sqj /\ q2 IN sqj /\
               jmap (jfam sigma ut l) q1 = jmap (jfam sigma ut l) q2
               ==> q1 = q2) /\
    (!l q'. &0 <= l /\ l <= &1 /\ q' IN sqj
            ==> ?q. q IN sqj /\ jmap (jfam sigma ut l) q = q')`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN X_GEN_TAC `l:real` THEN REPEAT GEN_TAC THEN
    STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `l:real` o check (fun th ->
      can (find_term ((=) `jfam`)) (concl th) && is_forall(concl th))) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
     [MP_TAC(ISPECL [`jfam sigma ut l`; `sigma:real`] JMAP_ESQ) THEN
      ASM_SIMP_TAC[];
      MP_TAC(ISPECL [`jfam sigma ut l`; `sigma:real`] JMAP_INJ) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`jfam sigma ut l`; `sigma:real`] JMAP_SURJ) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  (* m_0 is the reflection (x,y) |-> (x,sigma y), and m_1 is u *)
  SUBGOAL_THEN
   `(!q. q IN sqj
         ==> jmap (jfam sigma ut (&0)) q = vector[q$1; sigma * q$2]) /\
    (!q. q IN sqj ==> jmap (jfam sigma ut (&1)) q = (u:real^2->real^2) q)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN X_GEN_TAC `q:real^2` THEN
    DISCH_THEN(ASSUME_TAC o MATCH_MP ESQ_ARG) THEN
    REWRITE_TAC[jmap; jfam; REAL_SUB_RZERO; REAL_SUB_REFL; REAL_MUL_LZERO;
                REAL_MUL_LID; REAL_ADD_LID; REAL_ADD_RID] THEN
    ABBREV_TAC `t = Arg(nu(q:real^2)) / (&2 * pi)` THENL
     [FIRST_X_ASSUM(DISJ_CASES_THEN SUBST_ALL_TAC o check (is_disj o concl))
      THEN ASM_REWRITE_TAC[REAL_MUL_LID; ESQ_NEG;
                           REAL_ARITH `-- &1 * x = --x`] THEN
      REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2];
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        is_eq(concl th) && rand(concl th) = `q:real^2`)) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  (* the map (lambda,q) |-> m_lambda(q) is continuous *)
  SUBGOAL_THEN
   `(\x. jmap (jfam sigma ut (drop(fstcart x))) (sndcart x)) continuous_on
    (interval[vec 0:real^1,vec 1] PCROSS sqj)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC PCROSS_SQJ_QUOTIENT THEN
    REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART] THEN
    MATCH_MP_TAC CONTINUOUS_ON_EQ THEN
    EXISTS_TAC
     `(esq o drop) o
      (\x:real^(1,1)finite_sum.
          (&1 - drop(fstcart x)) % (sigma % sndcart x) +
          drop(fstcart x) % (lift o ut o drop) (sndcart x))` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[FORALL_IN_PCROSS; FSTCART_PASTECART; SNDCART_PASTECART;
                  IN_INTERVAL_1; DROP_VEC; o_THM; DROP_ADD; DROP_CMUL;
                  LIFT_DROP] THEN
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN REWRITE_TAC[jfam];
      MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN
      REWRITE_TAC[CONTINUOUS_ON_ESQ] THEN
      MATCH_MP_TAC CONTINUOUS_ON_ADD THEN CONJ_TAC THEN
      MATCH_MP_TAC CONTINUOUS_ON_MUL THEN
      SIMP_TAC[o_DEF; LIFT_SUB; LIFT_DROP; LIFT_NUM; CONTINUOUS_ON_SUB;
               CONTINUOUS_ON_CONST; LINEAR_CONTINUOUS_ON; LINEAR_FSTCART;
               LINEAR_SNDCART; ETA_AX; CONTINUOUS_ON_CMUL] THEN
      SUBGOAL_THEN `(\x. lift(ut(drop(sndcart x)))) =
                    (lift o ut o drop) o
                    (sndcart:real^(1,1)finite_sum->real^1)`
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN
      SIMP_TAC[LINEAR_CONTINUOUS_ON; LINEAR_SNDCART] THEN
      MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `(:real^1)` THEN
      REWRITE_TAC[SUBSET_UNIV] THEN
      UNDISCH_TAC `ut real_continuous_on (:real)` THEN
      REWRITE_TAC[REAL_CONTINUOUS_ON; IMAGE_LIFT_UNIV]];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SIGMA_REFLECTION o
    check (is_disj o concl)) THEN
  (* the map U *)
  ABBREV_TAC
   `U = \z:real^2.
          if &19 / &20 <= supnorm z
          then supnorm z %
               jmap (jfam sigma ut (&20 * supnorm z - &19))
                    (inv(supnorm z) % z)
          else vector[z$1; sigma * z$2]:real^2` THEN
  SUBGOAL_THEN
   `!z:real^2. supnorm z <= &19 / &20
               ==> (U:real^2->real^2) z = vector[z$1; sigma * z$2]`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN EXPAND_TAC "U" THEN REWRITE_TAC[] THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `supnorm(z:real^2) = &19 / &20` ASSUME_TAC THENL
     [UNDISCH_TAC `&19 / &20 <= supnorm(z:real^2)` THEN
      UNDISCH_TAC `supnorm(z:real^2) <= &19 / &20` THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(SPEC `z:real^2` SQJ_SCALE) THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN DISCH_TAC THEN
    FIRST_X_ASSUM(SUBST1_TAC o MATCH_MP (ASSUME
     `!q. q IN sqj
          ==> jmap (jfam sigma ut (&0)) q = vector[q$1; sigma * q$2]`)) THEN
    REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2;
                VECTOR_MUL_COMPONENT] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z:real^2. &19 / &20 <= supnorm z
               ==> (U:real^2->real^2) z =
                   supnorm z %
                   jmap (jfam sigma ut (&20 * supnorm z - &19))
                        (inv(supnorm z) % z)`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN EXPAND_TAC "U" THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z:real^2. z IN pants
               ==> supnorm((U:real^2->real^2) z) = supnorm z /\ U z IN pants`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:real^2` THEN DISCH_TAC THEN
    ASM_CASES_TAC `supnorm(z:real^2) <= &19 / &20` THENL
     [ASM_SIMP_TAC[];
      SUBGOAL_THEN `&19 / &20 <= supnorm(z:real^2) /\ supnorm z <= &1`
      STRIP_ASSUME_TAC THENL
       [CONJ_TAC THENL
         [UNDISCH_TAC `~(supnorm(z:real^2) <= &19 / &20)` THEN
          REAL_ARITH_TAC;
          UNDISCH_TAC `(z:real^2) IN pants` THEN
          REWRITE_TAC[IN_PANTS; supnorm] THEN REAL_ARITH_TAC];
        ALL_TAC] THEN
      MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[SUPNORM_CMUL; JMAP_SUPNORM; REAL_MUL_RID] THEN
        UNDISCH_TAC `&19 / &20 <= supnorm(z:real^2)` THEN REAL_ARITH_TAC;
        DISCH_TAC THEN
        MATCH_MP_TAC(REWRITE_RULE[SUBSET] LEMMA_1_10_E) THEN
        ASM_REWRITE_TAC[IN_ELIM_THM]]];
    ALL_TAC] THEN
  (* U is continuous: pasting the ring and the inner part *)
  SUBGOAL_THEN `(U:real^2->real^2) continuous_on pants` ASSUME_TAC THENL
   [MATCH_MP_TAC LEMMA_1_2_B THEN
    EXISTS_TAC `{{z:real^2 | &19 / &20 <= supnorm z /\ supnorm z <= &1},
                 {z:real^2 | z IN pants /\ supnorm z <= &19 / &20}}` THEN
    REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY; FORALL_IN_INSERT; NOT_IN_EMPTY;
                UNIONS_2] THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_UNION; IN_ELIM_THM] THEN
      X_GEN_TAC `z:real^2` THEN
      MP_TAC(SPEC `z:real^2`
        (REWRITE_RULE[SUBSET; IN_ELIM_THM] LEMMA_1_10_E)) THEN
      REWRITE_TAC[IN_PANTS; supnorm] THEN REAL_ARITH_TAC;
      MATCH_MP_TAC CLOSED_SUBSET THEN
      REWRITE_TAC[CLOSED_SUPNORM; LEMMA_1_10_E];
      MATCH_MP_TAC CONTINUOUS_ON_EQ THEN
      EXISTS_TAC
       `\z:real^2.
           supnorm z %
           ((\x:real^(1,2)finite_sum.
                jmap (jfam sigma ut (drop(fstcart x))) (sndcart x)) o
            (\z:real^2. pastecart (lift(&20 * supnorm z - &19))
                                  (inv(supnorm z) % z))) z` THEN
      CONJ_TAC THENL
       [REWRITE_TAC[IN_ELIM_THM; o_THM; FSTCART_PASTECART;
                    SNDCART_PASTECART; LIFT_DROP] THEN
        ASM_SIMP_TAC[];
        ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_ON_MUL THEN CONJ_TAC THENL
       [REWRITE_TAC[o_DEF; CONTINUOUS_ON_SUPNORM]; ALL_TAC] THEN
      REWRITE_TAC[ETA_AX] THEN
      MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
       [MATCH_MP_TAC CONTINUOUS_ON_PASTECART THEN CONJ_TAC THENL
         [REWRITE_TAC[LIFT_SUB; LIFT_CMUL] THEN
          SIMP_TAC[CONTINUOUS_ON_SUB; CONTINUOUS_ON_CMUL; CONTINUOUS_ON_CONST;
                   CONTINUOUS_ON_SUPNORM];
          MATCH_MP_TAC CONTINUOUS_ON_INV_SCALE THEN
          REWRITE_TAC[CONTINUOUS_ON_SUPNORM; IN_ELIM_THM] THEN
          REAL_ARITH_TAC];
        MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
        EXISTS_TAC `interval[vec 0:real^1,vec 1] PCROSS sqj` THEN
        ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM;
                        PASTECART_IN_PCROSS; IN_INTERVAL_1; LIFT_DROP;
                        DROP_VEC] THEN
        GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
         [POP_ASSUM MP_TAC THEN REAL_ARITH_TAC;
          MATCH_MP_TAC SQJ_SCALE THEN POP_ASSUM MP_TAC THEN
          REAL_ARITH_TAC]];
      SUBGOAL_THEN
       `{z:real^2 | z IN pants /\ supnorm z <= &19 / &20} =
        pants INTER {z | -- &1 <= supnorm z /\ supnorm z <= &19 / &20}`
      SUBST1_TAC THENL
       [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM; supnorm] THEN
        GEN_TAC THEN
        MATCH_MP_TAC(TAUT `(b <=> c) ==> (a /\ b <=> a /\ c)`) THEN
        REAL_ARITH_TAC;
        ALL_TAC] THEN
      MATCH_MP_TAC CLOSED_SUBSET THEN REWRITE_TAC[INTER_SUBSET] THEN
      MATCH_MP_TAC CLOSED_INTER THEN
      SIMP_TAC[CLOSED_SUPNORM; COMPACT_IMP_CLOSED; LEMMA_1_10_C];
      MATCH_MP_TAC CONTINUOUS_ON_EQ THEN
      EXISTS_TAC `\z:real^2. vector[z$1; sigma * z$2]:real^2` THEN
      REWRITE_TAC[CONTINUOUS_ON_REFLECT; IN_ELIM_THM] THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!z:real^2. z IN pants ==> supnorm z <= &1` ASSUME_TAC THENL
   [REWRITE_TAC[IN_PANTS; supnorm] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  (* U is injective *)
  SUBGOAL_THEN
   `!z1 z2:real^2. z1 IN pants /\ z2 IN pants /\
                   (U:real^2->real^2) z1 = U z2 ==> z1 = z2`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `supnorm(z2:real^2) = supnorm(z1:real^2)` ASSUME_TAC THENL
     [FIRST_X_ASSUM(fun th ->
        MP_TAC(SPEC `z1:real^2` th) THEN MP_TAC(SPEC `z2:real^2` th) THEN
        ASM_REWRITE_TAC[] THEN NO_TAC ORELSE ALL_TAC) THEN
      FIRST_X_ASSUM(fun th ->
        MP_TAC(SPEC `z1:real^2` th) THEN MP_TAC(SPEC `z2:real^2` th) THEN
        ASM_REWRITE_TAC[] THEN
        CONV_TAC(LAND_CONV(LAND_CONV SYM_CONV)) THEN SIMP_TAC[]);
      ALL_TAC] THEN
    ASM_CASES_TAC `supnorm(z1:real^2) <= &19 / &20` THENL
     [UNDISCH_TAC `(U:real^2->real^2) z1 = U z2` THEN ASM_SIMP_TAC[] THEN
      REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2] THEN
      FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC o check (is_disj o concl)) THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `&19 / &20 <= supnorm(z1:real^2) /\ supnorm z1 <= &1`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [UNDISCH_TAC `~(supnorm(z1:real^2) <= &19 / &20)` THEN REAL_ARITH_TAC;
        ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 < supnorm(z1:real^2)` ASSUME_TAC THENL
     [UNDISCH_TAC `&19 / &20 <= supnorm(z1:real^2)` THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `inv(supnorm(z1:real^2)) % z1 IN sqj /\
                  inv(supnorm z1) % (z2:real^2) IN sqj`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [ASM_SIMP_TAC[SQJ_SCALE];
        MP_TAC(SPEC `z2:real^2` SQJ_SCALE) THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `&19 / &20 <= supnorm(z2:real^2)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    UNDISCH_TAC `(U:real^2->real^2) z1 = U z2` THEN
    MP_TAC(ASSUME `!z:real^2. &19 / &20 <= supnorm z
                 ==> (U:real^2->real^2) z =
                     supnorm z %
                     jmap (jfam sigma ut (&20 * supnorm z - &19))
                          (inv(supnorm z) % z)`) THEN
    DISCH_THEN(fun th ->
      SUBST1_TAC(MATCH_MP th (ASSUME `&19 / &20 <= supnorm(z1:real^2)`)) THEN
      SUBST1_TAC(MATCH_MP th (ASSUME `&19 / &20 <= supnorm(z2:real^2)`))) THEN
    REWRITE_TAC[ASSUME `supnorm(z2:real^2) = supnorm(z1:real^2)`;
                VECTOR_MUL_LCANCEL] THEN
    ASM_CASES_TAC `supnorm(z1:real^2) = &0` THENL
     [UNDISCH_TAC `&0 < supnorm(z1:real^2)` THEN
      ASM_REWRITE_TAC[REAL_LT_REFL];
      ASM_REWRITE_TAC[]] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN
     `inv(supnorm(z1:real^2)) % z1 = inv(supnorm z1) % (z2:real^2)`
    MP_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN
      EXISTS_TAC `&20 * supnorm(z1:real^2) - &19` THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `&19 / &20 <= supnorm(z1:real^2)` THEN
      UNDISCH_TAC `supnorm(z1:real^2) <= &1` THEN REAL_ARITH_TAC;
      ASM_REWRITE_TAC[VECTOR_MUL_LCANCEL; REAL_INV_EQ_0]];
    ALL_TAC] THEN
  (* U maps the pants onto itself *)
  SUBGOAL_THEN `IMAGE (U:real^2->real^2) pants = pants` ASSUME_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE] THEN X_GEN_TAC `z:real^2` THEN
    EQ_TAC THENL [ASM_MESON_TAC[]; DISCH_TAC] THEN
    ASM_CASES_TAC `supnorm(z:real^2) <= &19 / &20` THENL
     [EXISTS_TAC `vector[(z:real^2)$1; sigma * z$2]:real^2` THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `&19 / &20 <= supnorm(z:real^2) /\ supnorm z <= &1`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [UNDISCH_TAC `~(supnorm(z:real^2) <= &19 / &20)` THEN REAL_ARITH_TAC;
        ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 < supnorm(z:real^2)` ASSUME_TAC THENL
     [UNDISCH_TAC `&19 / &20 <= supnorm(z:real^2)` THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(SPECL [`&20 * supnorm(z:real^2) - &19`;
                  `inv(supnorm(z:real^2)) % z`]
      (ASSUME `!l q'. &0 <= l /\ l <= &1 /\ q' IN sqj
                      ==> ?q. q IN sqj /\ jmap (jfam sigma ut l) q = q'`)) THEN
    SUBGOAL_THEN `&0 <= &20 * supnorm(z:real^2) - &19 /\
                  &20 * supnorm(z:real^2) - &19 <= &1` STRIP_ASSUME_TAC
    THENL
     [UNDISCH_TAC `&19 / &20 <= supnorm(z:real^2)` THEN
      UNDISCH_TAC `supnorm(z:real^2) <= &1` THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[SQJ_SCALE]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `q:real^2` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `supnorm(z:real^2) % (q:real^2)` THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP SQJ_NONZERO) THEN STRIP_TAC THEN
    SUBGOAL_THEN `supnorm(supnorm(z:real^2) % (q:real^2)) = supnorm z`
    ASSUME_TAC THENL
     [ASM_REWRITE_TAC[SUPNORM_CMUL; REAL_MUL_RID] THEN
      UNDISCH_TAC `&0 < supnorm(z:real^2)` THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MP_TAC(SPEC `supnorm(z:real^2) % (q:real^2)` (ASSUME
       `!z:real^2. &19 / &20 <= supnorm z
                   ==> (U:real^2->real^2) z =
                       supnorm z %
                       jmap (jfam sigma ut (&20 * supnorm z - &19))
                            (inv(supnorm z) % z)`)) THEN
      REWRITE_TAC[ASSUME
                   `supnorm(supnorm(z:real^2) % (q:real^2)) = supnorm z`;
                  ASSUME `&19 / &20 <= supnorm(z:real^2)`;
                  VECTOR_MUL_ASSOC] THEN
      REWRITE_TAC[MATCH_MP REAL_MUL_LINV (MATCH_MP REAL_LT_IMP_NZ
                   (ASSUME `&0 < supnorm(z:real^2)`)); VECTOR_MUL_LID] THEN
      DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[ASSUME `jmap (jfam sigma ut (&20 * supnorm z - &19)) q =
                          inv(supnorm(z:real^2)) % z`] THEN
      REWRITE_TAC[VECTOR_MUL_ASSOC; MATCH_MP REAL_MUL_RINV (MATCH_MP
       REAL_LT_IMP_NZ (ASSUME `&0 < supnorm(z:real^2)`)); VECTOR_MUL_LID];
      MATCH_MP_TAC(REWRITE_RULE[SUBSET] LEMMA_1_10_E) THEN
      ASM_REWRITE_TAC[IN_ELIM_THM]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`U:real^2->real^2`; `pants`] LEMMA_1_2_A) THEN
  ASM_REWRITE_TAC[LEMMA_1_10_C] THEN
  DISCH_THEN(X_CHOOSE_TAC `U':real^2->real^2`) THEN
  MAP_EVERY EXISTS_TAC [`U:real^2->real^2`; `U':real^2->real^2`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `z:real^2` THEN DISCH_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SQJ_NONZERO) THEN
    MP_TAC(SPEC `z:real^2` (ASSUME
     `!z:real^2. &19 / &20 <= supnorm z
                 ==> (U:real^2->real^2) z =
                     supnorm z %
                     jmap (jfam sigma ut (&20 * supnorm z - &19))
                          (inv(supnorm z) % z)`)) THEN
    REWRITE_TAC[ASSUME `supnorm(z:real^2) = &1`] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN
    REWRITE_TAC[VECTOR_MUL_LID; REAL_INV_1] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC(ASSUME
     `!q. q IN sqj ==> jmap (jfam sigma ut (&1)) q = (u:real^2->real^2) q`)
    THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* on the cuffs U is the reflection, which maps each cuff onto itself *)
  SUBGOAL_THEN `!i z:real^2. z IN cuff i ==> supnorm z <= &19 / &20`
  ASSUME_TAC THENL
   [REWRITE_TAC[FORALL_BOOL_THM; IN_PHI; supnorm] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i w:real^2. w IN cuff i ==> (U:real^2->real^2) w IN cuff i`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `supnorm(w:real^2) <= &19 / &20` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i z:real^2. z IN cuff i
                 ==> z = (U:real^2->real^2)(vector[z$1; sigma * z$2])`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `supnorm(vector[(z:real^2)$1; sigma * z$2]:real^2) <=
                  &19 / &20` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  CONJ_TAC THEN REWRITE_TAC[EXTENSION; IN_IMAGE] THEN
  X_GEN_TAC `z:real^2` THEN EQ_TAC THENL
   [ASM_MESON_TAC[];
    DISCH_TAC THEN EXISTS_TAC `vector[(z:real^2)$1; sigma * z$2]:real^2` THEN
    ASM_MESON_TAC[];
    ASM_MESON_TAC[];
    DISCH_TAC THEN EXISTS_TAC `vector[(z:real^2)$1; sigma * z$2]:real^2` THEN
    ASM_MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Definition 1.14: the standard sphere.  X x Y for X in R^2 and Y in R is   *)
(* cross3 X Y, with emb z t the point (z,t) of R^3.                          *)
(* ------------------------------------------------------------------------- *)

let emb = new_definition
  `emb (z:real^2) t = vector[z$1; z$2; t]:real^3`;;

let cross3 = new_definition
  `cross3 X Y = {emb z t | z IN X /\ t IN Y}`;;

let stdM = new_definition
  `stdM = frontier(cross3 sq (real_interval[-- &1,&1]))`;;

let stdA = new_definition
  `stdA = cross3 sqj (real_interval[-- &1,&1])`;;

let iota = new_definition
  `iota i z = emb z (if i then &1 else -- &1)`;;

let phiw = new_definition
  `phiw w = ITLIST (\i f. phi i o f) w I`;;

let pmap = new_definition
  `pmap v = iota (HD v) o phiw (TL v)`;;

let qv = new_definition
  `qv v = IMAGE (pmap v) sq`;;

let piv = new_definition
  `piv v = IMAGE (pmap v) pants`;;

let gamv = new_definition
  `gamv v = IMAGE (pmap v) sqj`;;

let stdMn = new_definition
  `stdMn n = stdA UNION UNIONS {piv v | 1 <= LENGTH v /\ LENGTH v < n}`;;

let stdK = new_definition
  `stdK = INTERS {UNIONS {qv v | LENGTH v = n} | 1 <= n}`;;

(* ------------------------------------------------------------------------- *)
(* Lemma 1.15: the pieces of the standard sphere.                            *)
(* ------------------------------------------------------------------------- *)

let IN_CROSS3 = prove
 (`!X Y x. x IN cross3 X Y <=> vector[x$1; x$2] IN X /\ x$3 IN Y`,
  REPEAT GEN_TAC THEN REWRITE_TAC[cross3; IN_ELIM_THM; emb] THEN EQ_TAC THENL
   [STRIP_TAC THEN ASM_REWRITE_TAC[VECTOR_3] THEN
    SUBGOAL_THEN `vector[(z:real^2)$1; z$2]:real^2 = z`
     (fun th -> ASM_REWRITE_TAC[th]) THEN
    REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2];
    STRIP_TAC THEN
     MAP_EVERY EXISTS_TAC
      [`vector[(x:real^3)$1; x$2]:real^2`; `(x:real^3)$3`] THEN
    ASM_REWRITE_TAC[CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3; VECTOR_2]]);;

let EMB_COMPONENTS = prove
 (`!z t. (emb z t)$1 = z$1 /\ (emb z t)$2 = z$2 /\ (emb z t)$3 = t`,
  REWRITE_TAC[emb; VECTOR_3]);;

let EMB_INJ = prove
 (`!z t z' t'. emb z t = emb z' t' <=> z = z' /\ t = t'`,
  REWRITE_TAC[emb; CART_EQ; DIMINDEX_3; DIMINDEX_2; FORALL_3; FORALL_2;
              VECTOR_3] THEN
  MESON_TAC[]);;

let IN_STDM = prove
 (`!x. x IN stdM <=>
       abs(x$1) <= &1 /\ abs(x$2) <= &1 /\ abs(x$3) <= &1 /\
       (abs(x$1) = &1 \/ abs(x$2) = &1 \/ abs(x$3) = &1)`,
  SUBGOAL_THEN `cross3 sq (real_interval[-- &1,&1]) =
                interval[--vec 1:real^3,vec 1]`
  (fun th -> REWRITE_TAC[stdM; th]) THENL
   [REWRITE_TAC[EXTENSION; IN_CROSS3; IN_SQ; IN_INTERVAL; IN_REAL_INTERVAL;
                DIMINDEX_3; FORALL_3; DIMINDEX_2; VECTOR_2; VEC_COMPONENT;
                VECTOR_NEG_COMPONENT] THEN
    REAL_ARITH_TAC;
    REWRITE_TAC[FRONTIER_CLOSED_INTERVAL; IN_DIFF; IN_INTERVAL; DIMINDEX_3;
                FORALL_3; VEC_COMPONENT; VECTOR_NEG_COMPONENT] THEN
    REAL_ARITH_TAC]);;

let PHIW_AFFINE = prove
 (`!w z. phiw w z = inv(&10 pow LENGTH w) % z + phiw w (vec 0)`,
  LIST_INDUCT_TAC THEN
  REWRITE_TAC[phiw; ITLIST; I_THM; LENGTH; real_pow; REAL_INV_1;
              VECTOR_MUL_LID; VECTOR_ADD_RID] THEN
  GEN_TAC THEN REWRITE_TAC[GSYM phiw; o_THM] THEN
  FIRST_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THEN
  REWRITE_TAC[phi; REAL_INV_MUL] THEN COND_CASES_TAC THEN
  CONV_TAC VECTOR_ARITH);;

let PHIW_APPEND = prove
 (`!v j. phiw (APPEND v [j]) = phiw v o phi j`,
  REWRITE_TAC[phiw; ITLIST_APPEND; ITLIST] THEN
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[ITLIST; APPEND; I_O_ID] THEN
  REWRITE_TAC[o_ASSOC]);;

let PHI_SQ = prove
 (`!i. IMAGE (phi i) sq SUBSET sqo`,
  MESON_TAC[LEMMA_1_10_A; SUBSET_TRANS]);;

let PHIW_SQ = prove
 (`!w. IMAGE (phiw w) sq SUBSET sq /\ IMAGE (phiw w) sqo SUBSET sqo`,
  SUBGOAL_THEN `sqo SUBSET sq` ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; IN_SQ] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  LIST_INDUCT_TAC THEN REWRITE_TAC[phiw; ITLIST; I_THM; IMAGE_I;
                                   SUBSET_REFL] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[phiw]) THEN REWRITE_TAC[IMAGE_o] THEN
  MP_TAC(SPEC `h:bool` PHI_SQ) THEN ASM SET_TAC[]);;

let IMAGE_IOTA = prove
 (`!i S. IMAGE (iota i) S = cross3 S {if i then &1 else -- &1}`,
  REWRITE_TAC[cross3; iota; EXTENSION; IN_IMAGE; IN_ELIM_THM; IN_SING] THEN
  MESON_TAC[]);;

let IN_IMAGE_IOTA = prove
 (`!i S x. x IN IMAGE (iota i) S <=>
           vector[x$1; x$2] IN S /\ x$3 = (if i then &1 else -- &1)`,
  REWRITE_TAC[IMAGE_IOTA; IN_CROSS3; IN_SING]);;

let PMAP_CONS = prove
 (`!i w. pmap (CONS i w) = iota i o phiw w`,
  REWRITE_TAC[pmap; HD; TL]);;

let PMAP_APPEND = prove
 (`!v j. ~(v = []) ==> pmap (APPEND v [j]) = pmap v o phi j`,
  LIST_INDUCT_TAC THEN
  REWRITE_TAC[NOT_CONS_NIL; APPEND; PMAP_CONS; PHIW_APPEND; o_ASSOC]);;

let IMAGE_PMAP = prove
 (`!i w S. IMAGE (pmap (CONS i w)) S = IMAGE (iota i) (IMAGE (phiw w) S)`,
  REWRITE_TAC[PMAP_CONS; IMAGE_o]);;

let PHIW_INJ = prove
 (`!w z z'. phiw w z = phiw w z' <=> z = z'`,
  REPEAT GEN_TAC THEN ONCE_REWRITE_TAC[PHIW_AFFINE] THEN
  REWRITE_TAC[VECTOR_ARITH
               `a % x + c:real^N = a % y + c <=> a % (x - y) = vec 0`;
              VECTOR_MUL_EQ_0; REAL_INV_EQ_0; VECTOR_SUB_EQ] THEN
  SIMP_TAC[REAL_POW_EQ_0; REAL_OF_NUM_EQ; ARITH_EQ]);;

let PMAP_INJ = prove
 (`!v z z'. ~(v = []) /\ pmap v z = pmap v z' ==> z = z'`,
  LIST_INDUCT_TAC THEN
  REWRITE_TAC[NOT_CONS_NIL; PMAP_CONS; o_THM; iota; EMB_INJ; PHIW_INJ]);;

let CONTINUOUS_ON_PHIW = prove
 (`!w s. phiw w continuous_on s`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `phiw w = \z. inv(&10 pow LENGTH w) % z + phiw w (vec 0)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN
    GEN_REWRITE_TAC LAND_CONV [PHIW_AFFINE] THEN REFL_TAC;
    SIMP_TAC[CONTINUOUS_ON_ADD; CONTINUOUS_ON_CMUL; CONTINUOUS_ON_ID;
             CONTINUOUS_ON_CONST]]);;

let CONTINUOUS_ON_PMAP = prove
 (`!v s. pmap v continuous_on s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[pmap] THEN
  ONCE_REWRITE_TAC[CONTINUOUS_ON_COMPONENTWISE_LIFT] THEN
  REWRITE_TAC[DIMINDEX_3; FORALL_3; o_THM; iota; EMB_COMPONENTS;
              CONTINUOUS_ON_CONST] THEN
  CONJ_TAC THEN MATCH_MP_TAC CONTINUOUS_ON_LIFT_COMPONENT_COMPOSE THEN
  REWRITE_TAC[ETA_AX; CONTINUOUS_ON_PHIW]);;

let PHIW_APPEND_GEN = prove
 (`!v x. phiw (APPEND v x) = phiw v o phiw x`,
  REWRITE_TAC[phiw; ITLIST_APPEND] THEN
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[ITLIST; APPEND; I_O_ID; o_ASSOC]);;

let PMAP_APPEND_GEN = prove
 (`!v x. ~(v = []) ==> pmap (APPEND v x) = pmap v o phiw x`,
  LIST_INDUCT_TAC THEN
  REWRITE_TAC[NOT_CONS_NIL; APPEND; PMAP_CONS; PHIW_APPEND_GEN; o_ASSOC]);;

let QV_APPEND = prove
 (`!v j. ~(v = [])
         ==> qv (APPEND v [j]) = IMAGE (pmap v) (IMAGE (phi j) sq) /\
             piv (APPEND v [j]) = IMAGE (pmap v) (IMAGE (phi j) pants) /\
             gamv (APPEND v [j]) = IMAGE (pmap v) (cuff j)`,
  SIMP_TAC[qv; piv; gamv; cuff; PMAP_APPEND; IMAGE_o]);;

let LEMMA_1_15_A = prove
 (`stdM = stdA UNION qv [F] UNION qv [T] /\
   (!i. stdA INTER qv [i] = gamv [i]) /\
   qv [F] INTER qv [T] = {}`,
  REWRITE_TAC[qv; gamv; stdA; IMAGE_PMAP; phiw; ITLIST; IMAGE_I; EXTENSION;
              IN_UNION; IN_INTER; IN_STDM; IN_CROSS3; IN_IMAGE_IOTA; IN_SQ;
              IN_REAL_INTERVAL; NOT_IN_EMPTY; VECTOR_2; FORALL_BOOL_THM] THEN
  REAL_ARITH_TAC);;

let PMAP_IMAGE_EQS = prove
 (`!v s t. ~(v = [])
           ==> (IMAGE (pmap v) s INTER IMAGE (pmap v) t = {} <=>
                s INTER t = {}) /\
               (IMAGE (pmap v) s SUBSET IMAGE (pmap v) t <=> s SUBSET t) /\
               (IMAGE (pmap v) s = IMAGE (pmap v) t <=> s = t) /\
               IMAGE (pmap v) s INTER IMAGE (pmap v) t =
               IMAGE (pmap v) (s INTER t) /\
               IMAGE (pmap v) s UNION IMAGE (pmap v) t =
               IMAGE (pmap v) (s UNION t)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `!x y. pmap v x = pmap v y ==> x = y` MP_TAC THENL
   [ASM_MESON_TAC[PMAP_INJ]; SET_TAC[]]);;

let LEMMA_1_15_B = prove
 (`!v j. ~(v = [])
         ==> (?p'. homeomorphism (sq,qv v) (pmap v,p')) /\
             pmap (APPEND v [j]) = pmap v o phi j /\
             gamv v SUBSET piv v /\
             gamv (APPEND v [F]) SUBSET piv v /\
             gamv (APPEND v [T]) SUBSET piv v /\
             gamv v INTER gamv (APPEND v [F]) = {} /\
             gamv v INTER gamv (APPEND v [T]) = {} /\
             gamv (APPEND v [F]) INTER gamv (APPEND v [T]) = {}`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[QV_APPEND; PMAP_APPEND] THEN
  REWRITE_TAC[gamv; piv; qv] THEN
  ASM_SIMP_TAC[PMAP_IMAGE_EQS; LEMMA_1_10_C] THEN
  MATCH_MP_TAC LEMMA_1_2_A THEN
  REWRITE_TAC[sq; COMPACT_INTERVAL; CONTINUOUS_ON_PMAP] THEN
  ASM_MESON_TAC[PMAP_INJ]);;

let LEMMA_1_15_C = prove
 (`!v. ~(v = [])
       ==> qv v = piv v UNION qv (APPEND v [F]) UNION qv (APPEND v [T]) /\
           (!j. piv v INTER qv (APPEND v [j]) = gamv (APPEND v [j])) /\
           qv (APPEND v [F]) INTER qv (APPEND v [T]) = {}`,
  GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[QV_APPEND] THEN REWRITE_TAC[qv; piv] THEN
  ASM_SIMP_TAC[PMAP_IMAGE_EQS; LEMMA_1_10_A; LEMMA_1_10_B] THEN
  ACCEPT_TAC(CONJUNCT1 LEMMA_1_10_B));;

let OPEN_PHIW_SQO = prove
 (`!w. open(IMAGE (phiw w) sqo)`,
  GEN_TAC THEN
  SUBGOAL_THEN `phiw w = \z. inv(&10 pow LENGTH w) % z + phiw w (vec 0)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN
    GEN_REWRITE_TAC LAND_CONV [PHIW_AFFINE] THEN REFL_TAC;
    MATCH_MP_TAC OPEN_AFFINITY THEN
    SIMP_TAC[sqo; OPEN_INTERIOR; REAL_INV_EQ_0; REAL_POW_EQ_0;
             REAL_OF_NUM_EQ; ARITH_EQ]]);;

let LEMMA_1_15_D = prove
 (`!v j. ~(v = [])
         ==> qv (APPEND v [j]) SUBSET IMAGE (pmap v) sqo /\
             open_in (subtopology euclidean stdM) (IMAGE (pmap v) sqo) /\
             IMAGE (pmap v) sqo INTER gamv v = {}`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[NOT_CONS_NIL] THEN X_GEN_TAC `j:bool` THEN
  SIMP_TAC[QV_APPEND; NOT_CONS_NIL; gamv; PMAP_IMAGE_EQS; PHI_SQ] THEN
  CONJ_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[IMAGE_EQ_EMPTY; EXTENSION; IN_INTER; NOT_IN_EMPTY; IN_SQ] THEN
    REAL_ARITH_TAC] THEN
  REWRITE_TAC[OPEN_IN_OPEN] THEN
  EXISTS_TAC
   `{x:real^3 | vector[x$1; x$2]:real^2 IN IMAGE (phiw t) sqo} INTER
    {x | x$3 < (if h then &1 else -- &1) + &1} INTER
    {x | x$3 > (if h then &1 else -- &1) - &1}` THEN
  CONJ_TAC THENL
   [REPEAT(MATCH_MP_TAC OPEN_INTER THEN CONJ_TAC) THEN
    REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_LT; OPEN_HALFSPACE_COMPONENT_GT] THEN
    MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE_UNIV THEN
    REWRITE_TAC[OPEN_PHIW_SQO] THEN
    MP_TAC(ISPECL [`\x:real^3. vector[x$1; x$2]:real^2`; `(:real^3)`]
      CONTINUOUS_ON_EQ_CONTINUOUS_AT) THEN
    REWRITE_TAC[OPEN_UNIV; IN_UNIV] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ONCE_REWRITE_TAC[CONTINUOUS_ON_COMPONENTWISE_LIFT] THEN
    REWRITE_TAC[DIMINDEX_2; FORALL_2; VECTOR_2] THEN
    SIMP_TAC[CONTINUOUS_ON_LIFT_COMPONENT; DIMINDEX_3; ARITH];
    ALL_TAC] THEN
  REWRITE_TAC[IMAGE_PMAP; EXTENSION; IN_INTER; IN_ELIM_THM;
              IN_IMAGE_IOTA; IN_STDM] THEN
  X_GEN_TAC `x:real^3` THEN
  SUBGOAL_THEN
   `!z:real^2. z IN IMAGE (phiw t) sqo ==> abs(z$1) < &1 /\ abs(z$2) < &1`
  ASSUME_TAC THENL
   [MP_TAC(SPEC `t:bool list` PHIW_SQ) THEN REWRITE_TAC[SUBSET; IN_SQ] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  EQ_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `vector[(x:real^3)$1; x$2]:real^2`) THEN
  ASM_REWRITE_TAC[VECTOR_2] THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC);;

let NORM_SQ_LE_3 = prove
 (`!z z':real^2. z IN sq /\ z' IN sq ==> norm(z - z') <= &3`,
  REWRITE_TAC[IN_SQ] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[NORM_LE_SQUARE; DOT_2; VECTOR_SUB_COMPONENT] THEN
  CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `a <= &4 /\ b <= &4 ==> a + b <= &3 pow 2`) THEN
  CONJ_TAC THEN
  REWRITE_TAC[GSYM REAL_POW_2; REAL_ARITH `&4 = &2 pow 2`] THEN
  REWRITE_TAC[GSYM REAL_LE_SQUARE_ABS] THEN ASM_REAL_ARITH_TAC);;

let LEMMA_1_15_E = prove
 (`!v. ~(v = []) ==> diameter(qv v) <= &3 / &10 pow (LENGTH v - 1)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[NOT_CONS_NIL; LENGTH; SUC_SUB1] THEN
  MATCH_MP_TAC DIAMETER_LE THEN CONJ_TAC THENL
   [DISJ2_TAC THEN SIMP_TAC[REAL_LE_DIV; REAL_POW_LE; REAL_POS]; ALL_TAC] THEN
  REWRITE_TAC[qv; PMAP_CONS; IMAGE_o; FORALL_IN_IMAGE; IMP_CONJ;
              RIGHT_FORALL_IMP_THM] THEN
  X_GEN_TAC `z:real^2` THEN DISCH_TAC THEN X_GEN_TAC `z':real^2` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `norm(iota h (phiw t z) - iota h (phiw t z')) = norm(phiw t z - phiw t z')`
  SUBST1_TAC THENL
   [REWRITE_TAC[NORM_EQ; DOT_3; DOT_2; iota; emb; VECTOR_3;
                VECTOR_SUB_COMPONENT] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  ONCE_REWRITE_TAC[PHIW_AFFINE] THEN
  REWRITE_TAC[VECTOR_ARITH `(a % x + c) - (a % y + c):real^N = a % (x - y)`;
              NORM_MUL; REAL_ABS_INV; REAL_ABS_POW; REAL_ABS_NUM] THEN
  REWRITE_TAC[real_div; REAL_MUL_SYM] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN
  ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_POW_LE; REAL_POS; NORM_SQ_LE_3]);;

let LEMMA_1_15_F = prove
 (`(!u v. ~(v = []) /\ extends u v ==> qv u SUBSET qv v) /\
   (!u u'. ~(u = []) /\ ~(u' = []) /\ incomparable u u'
           ==> qv u INTER qv u' = {})`,
  MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
   [REWRITE_TAC[extends] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[qv; PMAP_APPEND_GEN; IMAGE_o] THEN
    MATCH_MP_TAC IMAGE_SUBSET THEN REWRITE_TAC[PHIW_SQ];
    DISCH_TAC] THEN
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP DEFINITION_1_1_F) THEN
  REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:bool list` STRIP_ASSUME_TAC o CONJUNCT1) THEN
  (SUBGOAL_THEN `qv (APPEND w [F]) INTER qv (APPEND w [T]) = {}` ASSUME_TAC
   THENL
    [ASM_CASES_TAC `w:bool list = []` THENL
      [ASM_REWRITE_TAC[APPEND; LEMMA_1_15_A];
       ASM_SIMP_TAC[LEMMA_1_15_C]];
     ALL_TAC]) THEN
  MATCH_MP_TAC(SET_RULE
   `(?a b. ((s:A->bool) SUBSET a /\ t SUBSET b \/ s SUBSET b /\ t SUBSET a) /\
           a INTER b = {})
    ==> s INTER t = {}`) THEN
  MAP_EVERY EXISTS_TAC [`qv(APPEND w [F])`; `qv(APPEND w [T])`] THEN
  ASM_MESON_TAC[APPEND_EQ_NIL; NOT_CONS_NIL]);;

let LENGTH_SUC_APPEND = prove
 (`!u:bool list n.
     LENGTH u = n + 1 ==> ?v j. LENGTH v = n /\ u = APPEND v [j]`,
  REPEAT STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`BUTLAST(u:bool list)`; `LAST(u:bool list)`] THEN
  SUBGOAL_THEN `~(u:bool list = [])` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN POP_ASSUM MP_TAC THEN
    REWRITE_TAC[LENGTH] THEN ARITH_TAC;
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP APPEND_BUTLAST_LAST) THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `LENGTH(u:bool list) = n + 1` THEN
    FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV)
      [SYM th]) THEN
    REWRITE_TAC[LENGTH_APPEND; LENGTH] THEN ARITH_TAC]);;

let UNIONS_SUC = prove
 (`!f:bool list->A->bool n.
        UNIONS {f u | LENGTH u = n + 1} =
        UNIONS {f(APPEND v [F]) UNION f(APPEND v [T]) | LENGTH v = n}`,
  REPEAT GEN_TAC THEN REWRITE_TAC[EXTENSION; IN_UNIONS; IN_ELIM_THM] THEN
  X_GEN_TAC `x:A` THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `s:A->bool` (CONJUNCTS_THEN2
      (X_CHOOSE_THEN `u:bool list` STRIP_ASSUME_TAC) ASSUME_TAC)) THEN
    FIRST_X_ASSUM(MP_TAC o MATCH_MP LENGTH_SUC_APPEND) THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`v:bool list`; `j:bool`] THEN STRIP_TAC THEN
     EXISTS_TAC
      `(f:bool list->A->bool)(APPEND v [F]) UNION f(APPEND v [T])` THEN
    CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[IN_UNION] THEN ASM_MESON_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `s:A->bool` (CONJUNCTS_THEN2
      (X_CHOOSE_THEN `v:bool list` STRIP_ASSUME_TAC) MP_TAC)) THEN
    ASM_REWRITE_TAC[IN_UNION] THEN STRIP_TAC THENL
     [EXISTS_TAC `(f:bool list->A->bool)(APPEND v [F])` THEN
      ASM_REWRITE_TAC[] THEN EXISTS_TAC `APPEND (v:bool list) [F]`;
      EXISTS_TAC `(f:bool list->A->bool)(APPEND v [T])` THEN
      ASM_REWRITE_TAC[] THEN EXISTS_TAC `APPEND (v:bool list) [T]`] THEN
    ASM_REWRITE_TAC[LENGTH_APPEND; LENGTH] THEN ARITH_TAC]);;

let LEMMA_1_15_G = prove
 (`!n. 1 <= n ==> stdM = stdMn n UNION UNIONS {qv u | LENGTH u = n}`,
  MATCH_MP_TAC num_INDUCTION THEN REWRITE_TAC[ARITH] THEN
  X_GEN_TAC `n:num` THEN ASM_CASES_TAC `n = 0` THENL
   [ASM_REWRITE_TAC[ARITH; ARITH_RULE `SUC 0 = 1`] THEN
    REWRITE_TAC[stdMn; ARITH_RULE `~(1 <= k /\ k < 1)`] THEN
    SUBGOAL_THEN `{piv v | F} = {}` SUBST1_TAC THENL [SET_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[UNIONS_0; UNION_EMPTY] THEN
    SUBGOAL_THEN `{qv u | LENGTH u = 1} = {qv [F], qv [T]}` SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INSERT; NOT_IN_EMPTY] THEN
      REWRITE_TAC[ARITH_RULE `1 = SUC 0`; LENGTH_EQ_CONS; LENGTH_EQ_NIL] THEN
      GEN_TAC THEN EQ_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
       [BOOL_CASES_TAC `h:bool` THEN REWRITE_TAC[];
        EXISTS_TAC `[F]`; EXISTS_TAC `[T]`] THEN
      ASM_REWRITE_TAC[CONS_11] THEN MESON_TAC[];
      REWRITE_TAC[UNIONS_2; LEMMA_1_15_A; UNION_ASSOC]];
    ASM_SIMP_TAC[ARITH_RULE `~(n = 0) ==> 1 <= n`] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[ADD1; UNIONS_SUC] THEN
    REWRITE_TAC[stdMn; ARITH_RULE `k < n + 1 <=> k < n \/ k = n`] THEN
    DISCH_THEN(K ALL_TAC) THEN
    REWRITE_TAC[EXTENSION; IN_UNION; UNIONS_GSPEC; IN_ELIM_THM] THEN
    X_GEN_TAC `x:real^3` THEN
    SUBGOAL_THEN `!v. LENGTH v = n
                      ==> (x IN qv v <=>
                           x IN piv v \/ x IN qv (APPEND v [F]) \/
                           x IN qv (APPEND v [T]))`
    ASSUME_TAC THENL
     [GEN_TAC THEN DISCH_TAC THEN
      SUBGOAL_THEN `~(v:bool list = [])` ASSUME_TAC THENL
       [UNDISCH_TAC `LENGTH(v:bool list) = n` THEN
        ASM_MESON_TAC[LENGTH_EQ_NIL];
        ASM_SIMP_TAC[LEMMA_1_15_C; IN_UNION]];
      ALL_TAC] THEN
    SUBGOAL_THEN `!v:bool list. LENGTH v = n ==> 1 <= LENGTH v` ASSUME_TAC
    THENL [UNDISCH_TAC `~(n = 0)` THEN ARITH_TAC; ALL_TAC] THEN
    ASM_MESON_TAC[]]);;

let PIV_SUBSET_QV = prove
 (`!v. piv v SUBSET qv v /\ gamv v SUBSET qv v`,
  REWRITE_TAC[piv; qv; gamv] THEN GEN_TAC THEN CONJ_TAC THEN
  MATCH_MP_TAC IMAGE_SUBSET THENL
   [REWRITE_TAC[pants] THEN SET_TAC[];
    REWRITE_TAC[SUBSET; IN_SQ] THEN REAL_ARITH_TAC]);;

let EXTENDS_TWO = prove
 (`!u v. extends u v /\ ~(u = v) /\ ~(?j. u = APPEND v [j])
         ==> ?j k. extends u (APPEND (APPEND v [j]) [k])`,
  REWRITE_TAC[extends] THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[IMP_CONJ; LEFT_IMP_EXISTS_THM] THEN X_GEN_TAC `x:bool list` THEN
  DISCH_THEN SUBST1_TAC THEN
  STRUCT_CASES_TAC(ISPEC `x:bool list` list_CASES) THEN
  REWRITE_TAC[APPEND_NIL] THEN
  STRUCT_CASES_TAC(ISPEC `t:bool list` list_CASES) THEN
  REWRITE_TAC[] THENL [MESON_TAC[]; ALL_TAC] THEN
  REPEAT DISCH_TAC THEN
  MAP_EVERY EXISTS_TAC [`h:bool`; `h':bool`; `t':bool list`] THEN
  REWRITE_TAC[GSYM APPEND_ASSOC; APPEND]);;

let LEMMA_1_15_H = prove
 (`(!i. stdA INTER piv [i] = gamv [i]) /\
   (!v j. ~(v = [])
          ==> piv v INTER piv (APPEND v [j]) = gamv (APPEND v [j])) /\
   (!u. ~(u = []) /\ ~(u = [F]) /\ ~(u = [T]) ==> stdA INTER piv u = {}) /\
   (!u u'. ~(u = []) /\ ~(u' = []) /\ ~(u = u') /\
           ~(?j. u' = APPEND u [j]) /\ ~(?j. u = APPEND u' [j])
           ==> piv u INTER piv u' = {})`,
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[piv; gamv; stdA; IMAGE_PMAP; phiw; ITLIST; IMAGE_I;
                EXTENSION; IN_INTER; IN_CROSS3; IN_IMAGE_IOTA; IN_PANTS;
                IN_SQ; IN_REAL_INTERVAL; VECTOR_2; FORALL_BOOL_THM] THEN
    REAL_ARITH_TAC;
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `piv v INTER qv (APPEND v [j]) = gamv (APPEND v [j]) /\
                  piv (APPEND v [j]) SUBSET qv (APPEND v [j]) /\
                  gamv (APPEND v [j]) SUBSET piv (APPEND v [j]) /\
                  gamv (APPEND v [j:bool]) SUBSET piv v`
    MP_TAC THENL
     [ASM_SIMP_TAC[LEMMA_1_15_C; PIV_SUBSET_QV] THEN
      MP_TAC(SPECL [`APPEND v [j:bool]`; `j:bool`] LEMMA_1_15_B) THEN
      MP_TAC(SPECL [`v:bool list`; `j:bool`] LEMMA_1_15_B) THEN
      ASM_REWRITE_TAC[APPEND_EQ_NIL; NOT_CONS_NIL] THEN
      BOOL_CASES_TAC `j:bool` THEN SIMP_TAC[];
      SET_TAC[]];
    X_GEN_TAC `u:bool list` THEN
    STRUCT_CASES_TAC(ISPEC `u:bool list` list_CASES) THEN
    REWRITE_TAC[NOT_CONS_NIL; CONS_11] THEN
    STRUCT_CASES_TAC(ISPEC `t:bool list` list_CASES) THEN
    REWRITE_TAC[] THENL [BOOL_CASES_TAC `h:bool` THEN REWRITE_TAC[];
                         DISCH_THEN(K ALL_TAC)] THEN
    MP_TAC(SPECL [`[h:bool]`; `h':bool`] LEMMA_1_15_D) THEN
    REWRITE_TAC[NOT_CONS_NIL] THEN STRIP_TAC THEN
    MATCH_MP_TAC(SET_RULE
     `!q r o'. (p:A->bool) SUBSET q /\ q SUBSET r /\ r SUBSET o' /\
               a INTER o' = {}
      ==> a INTER p = {}`) THEN
    EXISTS_TAC `qv(CONS h (CONS h' t'))` THEN
    EXISTS_TAC `qv(APPEND [h:bool] [h'])` THEN
    EXISTS_TAC `IMAGE (pmap [h:bool]) sqo` THEN
    ASM_REWRITE_TAC[PIV_SUBSET_QV] THEN CONJ_TAC THENL
     [MATCH_MP_TAC(CONJUNCT1 LEMMA_1_15_F) THEN
      REWRITE_TAC[APPEND; NOT_CONS_NIL; extends] THEN
      EXISTS_TAC `t':bool list` THEN REWRITE_TAC[APPEND];
      REWRITE_TAC[stdA; IMAGE_PMAP; phiw; ITLIST; IMAGE_I; EXTENSION;
                  IN_INTER; IN_CROSS3; IN_IMAGE_IOTA; IN_SQ; NOT_IN_EMPTY;
                  VECTOR_2] THEN
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u u'. ~(u = []) /\ extends u' u /\ ~(u' = u) /\ ~(?j. u' = APPEND u [j])
           ==> piv u INTER piv u' = {}`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`u':bool list`; `u:bool list`] EXTENDS_TWO) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `j:bool` (X_CHOOSE_TAC `k:bool`)) THEN
    SUBGOAL_THEN `qv u' SUBSET IMAGE (pmap (APPEND u [j])) sqo /\
                  IMAGE (pmap (APPEND u [j])) sqo INTER
                  gamv (APPEND u [j]) = {} /\
                  piv u INTER qv (APPEND u [j]) = gamv (APPEND u [j]) /\
                  piv u' SUBSET qv u' /\
                  IMAGE (pmap (APPEND u [j])) sqo SUBSET qv (APPEND u [j])`
    MP_TAC THENL [ALL_TAC; SET_TAC[]] THEN
    MP_TAC(SPECL [`APPEND u [j:bool]`; `k:bool`] LEMMA_1_15_D) THEN
    MP_TAC(SPECL [`u':bool list`; `APPEND (APPEND u [j:bool]) [k:bool]`]
      (CONJUNCT1 LEMMA_1_15_F)) THEN
    ASM_REWRITE_TAC[APPEND_EQ_NIL; NOT_CONS_NIL] THEN
    DISCH_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[PIV_SUBSET_QV] THEN
    REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[SUBSET_TRANS];
      ASM_SIMP_TAC[LEMMA_1_15_C];
      REWRITE_TAC[qv] THEN MATCH_MP_TAC IMAGE_SUBSET THEN
      REWRITE_TAC[SUBSET; IN_SQ] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `extends u' (u:bool list)` THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_CASES_TAC `extends u (u':bool list)` THENL
   [ONCE_REWRITE_TAC[INTER_COMM] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`u:bool list`; `u':bool list`] (CONJUNCT2 LEMMA_1_15_F)) THEN
  ASM_REWRITE_TAC[incomparable] THEN
  MP_TAC(SPEC `u:bool list` PIV_SUBSET_QV) THEN
  MP_TAC(SPEC `u':bool list` PIV_SUBSET_QV) THEN SET_TAC[]);;

let LEMMA_1_15_I = prove
 (`stdM homeomorphic sphere(vec 0:real^3,&1)`,
  SUBGOAL_THEN `stdM = frontier(interval[--vec 1:real^3,vec 1])`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_STDM; FRONTIER_CLOSED_INTERVAL; IN_DIFF;
                IN_INTERVAL; DIMINDEX_3; FORALL_3; VEC_COMPONENT;
                VECTOR_NEG_COMPONENT] THEN
    REAL_ARITH_TAC;
    MATCH_MP_TAC LEMMA_1_2_F THEN
    REWRITE_TAC[COMPACT_INTERVAL; CONVEX_INTERVAL; INTERIOR_CLOSED_INTERVAL;
                INTERVAL_NE_EMPTY; DIMINDEX_3; FORALL_3; VEC_COMPONENT;
                VECTOR_NEG_COMPONENT] THEN
    REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Lemma 1.16: the standard Cantor set.                                      *)
(* ------------------------------------------------------------------------- *)

let branch = new_definition
  `branch x = @b. !n. 1 <= n ==> x IN qv(list_of_seq b n)`;;

let FINITE_WORDS = prove
 (`!n. FINITE {u:bool list | LENGTH u = n}`,
  INDUCT_TAC THENL
   [REWRITE_TAC[LENGTH_EQ_NIL; SING_GSPEC; FINITE_SING]; ALL_TAC] THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `IMAGE (CONS F) {u:bool list | LENGTH u = n} UNION
              IMAGE (CONS T) {u:bool list | LENGTH u = n}` THEN
  ASM_SIMP_TAC[FINITE_UNION; FINITE_IMAGE] THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_UNION; IN_IMAGE; LENGTH_EQ_CONS] THEN
  GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[CONS_11] THEN
  BOOL_CASES_TAC `h:bool` THEN ASM_MESON_TAC[]);;

let QV_COMPACT = prove
 (`!v. compact(qv v) /\ compact(piv v)`,
  GEN_TAC THEN REWRITE_TAC[qv; piv] THEN CONJ_TAC THEN
  MATCH_MP_TAC COMPACT_CONTINUOUS_IMAGE THEN
  REWRITE_TAC[CONTINUOUS_ON_PMAP; LEMMA_1_10_C; sq; COMPACT_INTERVAL]);;

let CLOSED_LEVEL = prove
 (`!n. closed(UNIONS {qv u | LENGTH u = n})`,
  GEN_TAC THEN MATCH_MP_TAC CLOSED_UNIONS THEN
  ONCE_REWRITE_TAC[SIMPLE_IMAGE_GEN] THEN
  SIMP_TAC[FINITE_IMAGE; FINITE_WORDS; FORALL_IN_IMAGE; QV_COMPACT;
           COMPACT_IMP_CLOSED]);;

let IN_STDK = prove
 (`!x. x IN stdK <=> !n. 1 <= n ==> ?u. LENGTH u = n /\ x IN qv u`,
  REWRITE_TAC[stdK; IN_INTERS; FORALL_IN_GSPEC; UNIONS_GSPEC; IN_ELIM_THM] THEN
  MESON_TAC[]);;

let EQ_LENGTH_INCOMPARABLE = prove
 (`!u v:bool list. LENGTH u = LENGTH v /\ ~(u = v) ==> incomparable u v`,
  REWRITE_TAC[incomparable; extends] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[LENGTH_APPEND;
    ARITH_RULE `a + b = a <=> b = 0`; ARITH_RULE `a = a + b <=> b = 0`;
    LENGTH_EQ_NIL]) THEN
  ASM_MESON_TAC[APPEND_NIL]);;

let QV_UNIQUE = prove
 (`!u v x. LENGTH u = LENGTH v /\ ~(u = []) /\ x IN qv u /\ x IN qv v
           ==> u = v`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
  DISCH_TAC THEN
  MP_TAC(SPECL [`u:bool list`; `v:bool list`] (CONJUNCT2 LEMMA_1_15_F)) THEN
  SUBGOAL_THEN `~(v:bool list = [])` ASSUME_TAC THENL
   [ASM_MESON_TAC[LENGTH_EQ_NIL]; ALL_TAC] THEN
  ASM_SIMP_TAC[EQ_LENGTH_INCOMPARABLE] THEN ASM SET_TAC[]);;

let QV_APPEND_SUBSET = prove
 (`!v j. ~(v = []) ==> qv (APPEND v [j]) SUBSET qv v`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC(CONJUNCT1 LEMMA_1_15_F) THEN
  ASM_REWRITE_TAC[extends] THEN MESON_TAC[]);;

let LIST_OF_SEQ_SUC = prove
 (`!b:num->A n. list_of_seq b (n + 1) = APPEND (list_of_seq b n) [b n]`,
  REWRITE_TAC[GSYM ADD1; list_of_seq]);;

let LEMMA_1_16_A = prove
 (`(!x. x IN stdK ==> ?!b. !n. 1 <= n ==> x IN qv(list_of_seq b n)) /\
   (!x y b. x IN stdK /\ y IN stdK /\
            (!n. 1 <= n ==> x IN qv(list_of_seq b n)) /\
            (!n. 1 <= n ==> y IN qv(list_of_seq b n))
            ==> x = y)`,
  CONJ_TAC THENL
   [X_GEN_TAC `x:real^3` THEN REWRITE_TAC[IN_STDK] THEN
    GEN_REWRITE_TAC (LAND_CONV o BINDER_CONV) [RIGHT_IMP_EXISTS_THM] THEN
    REWRITE_TAC[SKOLEM_THM; LEFT_IMP_EXISTS_THM] THEN
    X_GEN_TAC `w:num->bool list` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `!n. 1 <= n
          ==> (w:num->bool list)(n + 1) = APPEND (w n) [LAST(w(n + 1))]`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      FIRST_ASSUM(MP_TAC o SPEC `n + 1`) THEN
      REWRITE_TAC[ARITH_RULE `1 <= n + 1`] THEN STRIP_TAC THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP LENGTH_SUC_APPEND) THEN
      REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
      MAP_EVERY X_GEN_TAC [`v:bool list`; `j:bool`] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[LAST_APPEND; LAST; NOT_CONS_NIL] THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC QV_UNIQUE THEN
      EXISTS_TAC `x:real^3` THEN
      SUBGOAL_THEN `~(v:bool list = [])` ASSUME_TAC THENL
       [ASM_MESON_TAC[LENGTH_EQ_NIL; ARITH_RULE `1 <= n ==> ~(n = 0)`];
        ALL_TAC] THEN
      ASM_SIMP_TAC[] THEN
      MP_TAC(SPECL [`v:bool list`; `j:bool`] QV_APPEND_SUBSET) THEN
      ASM_REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!n. 1 <= n
          ==> list_of_seq (\k. LAST((w:num->bool list)(k + 1))) n = w n`
    ASSUME_TAC THENL
     [MATCH_MP_TAC num_INDUCTION THEN REWRITE_TAC[ARITH] THEN
      X_GEN_TAC `n:num` THEN ASM_CASES_TAC `n = 0` THENL
       [ASM_REWRITE_TAC[ARITH; ARITH_RULE `SUC 0 = 0 + 1`; LIST_OF_SEQ_SUC;
                        list_of_seq; APPEND] THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `1` o check (fun th ->
          can (find_term ((=) `LENGTH:bool list->num`)) (concl th))) THEN
        REWRITE_TAC[LE_REFL] THEN
        DISCH_THEN(MP_TAC o CONJUNCT1) THEN
        GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [ONE] THEN
        REWRITE_TAC[LENGTH_EQ_CONS; LENGTH_EQ_NIL] THEN
        STRIP_TAC THEN ASM_REWRITE_TAC[LAST];
        ASM_SIMP_TAC[ARITH_RULE `~(n = 0) ==> 1 <= n`; ADD1;
                     LIST_OF_SEQ_SUC] THEN
        REPEAT DISCH_TAC THEN CONV_TAC SYM_CONV THEN
        UNDISCH_TAC `!n. 1 <= n ==> (w:num->bool list)(n + 1) =
                                    APPEND (w n) [LAST(w(n + 1))]` THEN
        DISCH_THEN MATCH_MP_TAC THEN ASM_ARITH_TAC];
      ALL_TAC] THEN
    REWRITE_TAC[EXISTS_UNIQUE_THM] THEN CONJ_TAC THENL
     [EXISTS_TAC `\k. LAST((w:num->bool list)(k + 1))` THEN ASM_SIMP_TAC[];
      MAP_EVERY X_GEN_TAC [`b:num->bool`; `b':num->bool`] THEN STRIP_TAC THEN
      REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `k:num` THEN
      SUBGOAL_THEN `list_of_seq (b:num->bool) (k + 1) = list_of_seq b' (k + 1)`
      MP_TAC THENL
       [MATCH_MP_TAC QV_UNIQUE THEN EXISTS_TAC `x:real^3` THEN
        ASM_SIMP_TAC[LENGTH_LIST_OF_SEQ; LIST_OF_SEQ_EQ_NIL;
                     ARITH_RULE `1 <= k + 1 /\ ~(k + 1 = 0)`];
        REWRITE_TAC[LIST_OF_SEQ_SUC] THEN
        DISCH_THEN(MP_TAC o AP_TERM `LAST:bool list->bool`) THEN
        REWRITE_TAC[LAST_APPEND; NOT_CONS_NIL; LAST]]];
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `!n. 1 <= n ==> norm(x - y:real^3) <= &3 / &10 pow (n - 1)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      TRANS_TAC REAL_LE_TRANS `diameter(qv(list_of_seq b n))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC DIAMETER_BOUNDED_BOUND THEN
        ASM_SIMP_TAC[QV_COMPACT; COMPACT_IMP_BOUNDED];
        MP_TAC(SPEC `list_of_seq (b:num->bool) n` LEMMA_1_15_E) THEN
        ASM_SIMP_TAC[LIST_OF_SEQ_EQ_NIL; LENGTH_LIST_OF_SEQ;
                     ARITH_RULE `1 <= n ==> ~(n = 0)`]];
      ALL_TAC] THEN
    REWRITE_TAC[GSYM VECTOR_SUB_EQ; GSYM NORM_EQ_0] THEN
    MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    MP_TAC(SPECL [`&1 / &10`; `norm(x - y:real^3) / &3`]
      REAL_ARCH_POW_INV) THEN
    ANTS_TAC THENL
     [MP_TAC(ISPEC `x - y:real^3` NORM_POS_LE) THEN
      UNDISCH_TAC `~(norm(x - y:real^3) = &0)` THEN REAL_ARITH_TAC;
      DISCH_THEN(X_CHOOSE_TAC `k:num`)] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `k + 1` o check (is_forall o concl)) THEN
    REWRITE_TAC[ARITH_RULE `1 <= k + 1 /\ (k + 1) - 1 = k`] THEN
    UNDISCH_TAC `(&1 / &10) pow k < norm(x - y:real^3) / &3` THEN
    REWRITE_TAC[REAL_POW_DIV; REAL_POW_ONE; real_div; REAL_MUL_LID] THEN
    REAL_ARITH_TAC]);;

let LEMMA_1_16_A_BRANCH = prove
 (`!x. x IN stdK ==> !n. 1 <= n ==> x IN qv(list_of_seq (branch x) n)`,
  GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[branch] THEN
  CONV_TAC SELECT_CONV THEN
  ASM_MESON_TAC[CONJUNCT1 LEMMA_1_16_A; EXISTS_UNIQUE_THM]);;

let LEMMA_1_16_C = prove
 (`!x. x IN stdM DIFF stdK
       ==> ?n U. 1 <= n /\ open_in (subtopology euclidean stdM) U /\
                 x IN U /\ U SUBSET stdMn n`,
  GEN_TAC THEN REWRITE_TAC[IN_DIFF; stdK; IN_INTERS; FORALL_IN_GSPEC] THEN
  REWRITE_TAC[NOT_FORALL_THM; NOT_IMP] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `n:num`)) THEN
  MAP_EVERY EXISTS_TAC
   [`n:num`; `stdM DIFF UNIONS {qv u | LENGTH u = n}`] THEN
  ASM_SIMP_TAC[OPEN_IN_DIFF_CLOSED; CLOSED_LEVEL; IN_DIFF] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP LEMMA_1_15_G o CONJUNCT1) THEN SET_TAC[]);;

let EXTENDS_LENGTH = prove
 (`!u v. extends u v ==> LENGTH v <= LENGTH u`,
  REWRITE_TAC[extends] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[LENGTH_APPEND] THEN ARITH_TAC);;

let EXTENDS_TWO_EQ = prove
 (`!u v. extends u v /\ LENGTH u = LENGTH v + 2
         ==> ?j k. u = APPEND (APPEND v [j]) [k]`,
  REWRITE_TAC[extends; IMP_CONJ; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`u:bool list`; `v:bool list`; `x:bool list`] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[LENGTH_APPEND; EQ_ADD_LCANCEL] THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [ARITH_RULE `2 = SUC(SUC 0)`] THEN
  REWRITE_TAC[LENGTH_EQ_CONS; LENGTH_EQ_NIL] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[GSYM APPEND_ASSOC; APPEND] THEN MESON_TAC[]);;

let QV_SUBSET_STDM = prove
 (`!v. ~(v = []) ==> qv v SUBSET stdM`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[NOT_CONS_NIL] THEN
  TRANS_TAC SUBSET_TRANS `qv [h:bool]` THEN CONJ_TAC THENL
   [MATCH_MP_TAC(CONJUNCT1 LEMMA_1_15_F) THEN
    REWRITE_TAC[NOT_CONS_NIL; extends; APPEND] THEN MESON_TAC[];
    MP_TAC LEMMA_1_15_A THEN BOOL_CASES_TAC `h:bool` THEN SET_TAC[]]);;

let LEMMA_1_16_B = prove
 (`stdM DIFF stdK = stdA UNION UNIONS {piv v | ~(v = [])}`,
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET] THEN X_GEN_TAC `x:real^3` THEN
    DISCH_THEN(MP_TAC o MATCH_MP LEMMA_1_16_C) THEN
    REWRITE_TAC[stdMn; LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`n:num`; `U:real^3->bool`] THEN
    REWRITE_TAC[SUBSET; IN_UNION; UNIONS_GSPEC; IN_ELIM_THM] THEN
    STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `x:real^3`) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    DISJ2_TAC THEN EXISTS_TAC `v:bool list` THEN
    ASM_REWRITE_TAC[GSYM LENGTH_EQ_NIL] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[UNION_SUBSET; UNIONS_GSPEC; SET_RULE
   `(s:A->bool) SUBSET t DIFF u <=> s SUBSET t /\ s INTER u = {}`] THEN
  REWRITE_TAC[SET_RULE `{x:A | ?v:B. P v /\ x IN f v} SUBSET s <=>
                        !v. P v ==> f v SUBSET s`;
              SET_RULE `{x:A | ?v:B. P v /\ x IN f v} INTER s = {} <=>
                        !v. P v ==> f v INTER s = {}`] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC LEMMA_1_15_A THEN SET_TAC[];
    REWRITE_TAC[SET_RULE
     `(s:A->bool) INTER t = {} <=> !x. x IN t ==> ~(x IN s)`] THEN
    X_GEN_TAC `x:real^3` THEN REWRITE_TAC[IN_STDK] THEN
    DISCH_THEN(MP_TAC o SPEC `2`) THEN REWRITE_TAC[ARITH] THEN
    DISCH_THEN(X_CHOOSE_THEN `u:bool list` MP_TAC) THEN
    MP_TAC(SPECL [`u:bool list`; `[]:bool list`] EXTENDS_TWO_EQ) THEN
    REWRITE_TAC[EXTENDS_NIL; LENGTH; ARITH; APPEND] THEN
    DISCH_THEN(fun th -> STRIP_TAC THEN MP_TAC(MATCH_MP th
      (ASSUME `LENGTH(u:bool list) = 2`))) THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`i:bool`; `j:bool`] THEN DISCH_THEN SUBST_ALL_TAC THEN
    MP_TAC(SPECL [`[i:bool]`; `j:bool`] LEMMA_1_15_D) THEN
    MP_TAC(SPECL [`[i:bool]`; `j:bool`] QV_APPEND_SUBSET) THEN
    MP_TAC LEMMA_1_15_A THEN REWRITE_TAC[NOT_CONS_NIL; APPEND] THEN
    DISCH_THEN(MP_TAC o SPEC `i:bool` o CONJUNCT1 o CONJUNCT2) THEN
    UNDISCH_TAC `x IN qv [i:bool; j]` THEN SET_TAC[];
    X_GEN_TAC `v:bool list` THEN DISCH_TAC THEN
    MP_TAC(SPEC `v:bool list` QV_SUBSET_STDM) THEN
    MP_TAC(SPEC `v:bool list` PIV_SUBSET_QV) THEN ASM SET_TAC[];
    X_GEN_TAC `v:bool list` THEN DISCH_TAC THEN
    REWRITE_TAC[SET_RULE
     `(s:A->bool) INTER t = {} <=> !x. x IN t ==> ~(x IN s)`] THEN
    X_GEN_TAC `x:real^3` THEN REWRITE_TAC[IN_STDK] THEN
    DISCH_THEN(MP_TAC o SPEC `LENGTH(v:bool list) + 2`) THEN
    REWRITE_TAC[ARITH_RULE `1 <= n + 2`] THEN
    DISCH_THEN(X_CHOOSE_THEN `u:bool list` STRIP_ASSUME_TAC) THEN
    ASM_CASES_TAC `extends u (v:bool list)` THENL
     [MP_TAC(SPECL [`u:bool list`; `v:bool list`] EXTENDS_TWO_EQ) THEN
      ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
      MAP_EVERY X_GEN_TAC [`j:bool`; `k:bool`] THEN
      DISCH_THEN SUBST_ALL_TAC THEN
      SUBGOAL_THEN `~(APPEND v [j:bool] = [])` ASSUME_TAC THENL
       [REWRITE_TAC[APPEND_EQ_NIL; NOT_CONS_NIL]; ALL_TAC] THEN
      MP_TAC(SPECL [`APPEND v [j:bool]`; `k:bool`] LEMMA_1_15_D) THEN
      MP_TAC(SPECL [`APPEND v [j:bool]`; `k:bool`] QV_APPEND_SUBSET) THEN
      MP_TAC(SPEC `v:bool list` LEMMA_1_15_C) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPEC `j:bool` o CONJUNCT1 o CONJUNCT2) THEN
      UNDISCH_TAC `x IN qv (APPEND (APPEND v [j:bool]) [k])` THEN
      SET_TAC[];
       MP_TAC(SPECL [`u:bool list`; `v:bool list`]
         (CONJUNCT2 LEMMA_1_15_F)) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[incomparable] THEN CONJ_TAC THENL
         [ASM_MESON_TAC[LENGTH_EQ_NIL; ARITH_RULE `~(n + 2 = 0)`];
          DISCH_THEN(MP_TAC o MATCH_MP EXTENDS_LENGTH) THEN ASM_ARITH_TAC];
        MP_TAC(SPEC `v:bool list` PIV_SUBSET_QV) THEN ASM SET_TAC[]]]]);;

let LEMMA_1_16_D = prove
 (`!x n. x IN stdK /\ 1 <= n
         ==> ?U. open_in (subtopology euclidean stdM) U /\
                 x IN U /\ U SUBSET qv(list_of_seq (branch x) n)`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC `IMAGE (pmap (list_of_seq (branch x) n)) sqo` THEN
  MP_TAC(SPECL [`list_of_seq (branch x) n`; `branch x n`] LEMMA_1_15_D) THEN
  ASM_SIMP_TAC[LIST_OF_SEQ_EQ_NIL; ARITH_RULE `1 <= n ==> ~(n = 0)`] THEN
  REPEAT STRIP_TAC THENL
   [MP_TAC(SPEC `x:real^3` LEMMA_1_16_A_BRANCH) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `n + 1`) THEN
    REWRITE_TAC[LIST_OF_SEQ_SUC; ARITH_RULE `1 <= n + 1`] THEN
    ASM SET_TAC[];
    REWRITE_TAC[qv] THEN MATCH_MP_TAC IMAGE_SUBSET THEN
    REWRITE_TAC[SUBSET; IN_SQ] THEN REAL_ARITH_TAC]);;

let LEVEL_MONO = prove
 (`!m n. 1 <= n /\ n <= m
         ==> UNIONS {qv u | LENGTH u = m} SUBSET UNIONS {qv u | LENGTH u = n}`,
  INDUCT_TAC THEN GEN_TAC THENL
   [ARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `n = SUC m` THEN ASM_REWRITE_TAC[SUBSET_REFL] THEN
  STRIP_TAC THEN TRANS_TAC SUBSET_TRANS `UNIONS {qv u | LENGTH u = m}` THEN
  CONJ_TAC THENL [ALL_TAC; FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC] THEN
  REWRITE_TAC[UNIONS_SUBSET; FORALL_IN_GSPEC] THEN
  X_GEN_TAC `u:bool list` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`u:bool list`; `m:num`] LENGTH_SUC_APPEND) THEN
  ASM_REWRITE_TAC[GSYM ADD1; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`v:bool list`; `j:bool`] THEN STRIP_TAC THEN
  MATCH_MP_TAC SUBSET_TRANS THEN EXISTS_TAC `qv v` THEN CONJ_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC QV_APPEND_SUBSET THEN
    REWRITE_TAC[GSYM LENGTH_EQ_NIL] THEN ASM_ARITH_TAC;
    REWRITE_TAC[SUBSET; UNIONS_GSPEC; IN_ELIM_THM] THEN
    GEN_TAC THEN DISCH_TAC THEN EXISTS_TAC `v:bool list` THEN
    ASM_REWRITE_TAC[]]);;

let EXTENDS_APPEND1 = prove
 (`!u v j. extends u v ==> extends (APPEND u [j]) v`,
  REWRITE_TAC[extends] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[GSYM APPEND_ASSOC] THEN MESON_TAC[]);;

let LEMMA_1_16_E = prove
 (`!v x. ~(v = []) /\ x IN qv v DIFF stdK ==> ?u. extends u v /\ x IN piv u`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!m. qv v SUBSET
        UNIONS {piv u | extends u v /\ LENGTH u < LENGTH v + m} UNION
        UNIONS {qv u | extends u v /\ LENGTH u = LENGTH v + m}`
  ASSUME_TAC THENL
   [INDUCT_TAC THENL
     [REWRITE_TAC[SUBSET; IN_UNION; UNIONS_GSPEC; IN_ELIM_THM;
                  ADD_CLAUSES] THEN
      MESON_TAC[extends; APPEND_NIL];
      ALL_TAC] THEN
    FIRST_X_ASSUM(fun th -> MATCH_MP_TAC(MATCH_MP (SET_RULE
     `(a:A->bool) SUBSET b UNION c ==> b SUBSET b' /\ c SUBSET b' UNION c'
      ==> a SUBSET b' UNION c'`) th)) THEN
    CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; UNIONS_GSPEC; IN_ELIM_THM] THEN
      MESON_TAC[ARITH_RULE `a < b + m ==> a < b + SUC m`];
      ALL_TAC] THEN
    REWRITE_TAC[UNIONS_SUBSET; FORALL_IN_GSPEC] THEN
    X_GEN_TAC `u:bool list` THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(u:bool list = [])` ASSUME_TAC THENL
     [UNDISCH_TAC `extends u (v:bool list)` THEN
      ASM_CASES_TAC `u:bool list = []` THEN ASM_REWRITE_TAC[EXTENDS_NIL];
      ALL_TAC] THEN
    MP_TAC(SPEC `u:bool list` LEMMA_1_15_C) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
    REWRITE_TAC[SUBSET; IN_UNION; UNIONS_GSPEC; IN_ELIM_THM] THEN
    X_GEN_TAC `y:real^3` THEN STRIP_TAC THENL
     [DISJ1_TAC THEN EXISTS_TAC `u:bool list` THEN ASM_REWRITE_TAC[] THEN
      ARITH_TAC;
      DISJ2_TAC THEN EXISTS_TAC `APPEND u [F]`;
      DISJ2_TAC THEN EXISTS_TAC `APPEND u [T]`] THEN
    ASM_SIMP_TAC[EXTENDS_APPEND1; LENGTH_APPEND; LENGTH] THEN ARITH_TAC;
    ALL_TAC] THEN
  UNDISCH_TAC `x IN qv v DIFF stdK` THEN
  REWRITE_TAC[IN_DIFF; stdK; IN_INTERS; FORALL_IN_GSPEC] THEN
  REWRITE_TAC[NOT_FORALL_THM; NOT_IMP] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `n:num`)) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN
  MP_TAC(SPECL [`LENGTH(v:bool list) + n`; `n:num`] LEVEL_MONO) THEN
  ASM_REWRITE_TAC[LE_ADDR] THEN
  REWRITE_TAC[SUBSET; IN_UNION; UNIONS_GSPEC; IN_ELIM_THM] THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REWRITE_TAC[UNIONS_GSPEC; IN_ELIM_THM] THEN
  DISCH_TAC THEN DISCH_THEN(ASSUME_TAC o SPEC `x:real^3`) THEN
  DISCH_THEN(MP_TAC o SPEC `x:real^3`) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THENL
   [EXISTS_TAC `u:bool list` THEN ASM_REWRITE_TAC[];
    ASM_MESON_TAC[]]);;

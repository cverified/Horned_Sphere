(* ========================================================================= *)
(* Alexander's horned sphere.                                                *)
(* Section 3 of the blueprint: hooked systems.                               *)
(* ========================================================================= *)

needs "src/s2-systems.ml";;

(* ------------------------------------------------------------------------- *)
(* Definition 3.1: filled stages.                                            *)
(* ------------------------------------------------------------------------- *)

let stageS = new_definition
  `stageS (A:real^3->bool) (P:bool list->real^3->bool) n =
   A UNION UNIONS {P v | 1 <= LENGTH v /\ LENGTH v < n}`;;

let stageSigma = new_definition
  `stageSigma (A:real^3->bool) (P:bool list->real^3->bool)
              (G:bool list->real^3->bool) n =
   stageS A P n UNION UNIONS {G u | LENGTH u = n - 1}`;;

let stageR = new_definition
  `stageR (P:bool list->real^3->bool) G w =
   P (APPEND w [F]) UNION P (APPEND w [T]) UNION
   G (APPEND w [F]) UNION G (APPEND w [T])`;;

(* ------------------------------------------------------------------------- *)
(* Lemma 3.2: filled stages.                                                 *)
(* ------------------------------------------------------------------------- *)

let SYSTEM_P_NONEMPTY = prove
 (`!A P C G v. system A P C G /\ ~(v = []) ==> ?s. s IN P v`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `v:bool list` o el 1 o CONJUNCTS o
    REWRITE_RULE[system]) THEN
  ASM_REWRITE_TAC[homeomorphism] THEN STRIP_TAC THEN
  EXISTS_TAC `(g:real^2->real^3)(esq(&0))` THEN
  FIRST_X_ASSUM((fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) o
    check (fun th -> can (find_term ((=) `pants`)) (lhs(concl th)))) THEN
  MATCH_MP_TAC FUN_IN_IMAGE THEN
  MP_TAC(SPEC `&0` ESQ_IN_SQJ) THEN MP_TAC LEMMA_1_10_C THEN SET_TAC[]);;

let SYSTEM_COMPACT = prove
 (`!A P C G. system A P C G
             ==> compact A /\ (!v. ~(v = []) ==> compact(P v)) /\
                 (!w. compact(G w))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[system]) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o SYM o el 1 o CONJUNCTS o
      REWRITE_RULE[homeomorphism] o check (fun th ->
        can (find_term ((=) `stdA`)) (concl th) &&
        (try fst(dest_const(fst(strip_comb(concl th)))) = "homeomorphism"
         with Failure _ -> false))) THEN
    MATCH_MP_TAC COMPACT_CONTINUOUS_IMAGE THEN REWRITE_TAC[COMPACT_STDA] THEN
    ASM_MESON_TAC[homeomorphism];
    X_GEN_TAC `v:bool list` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `v:bool list` o check (fun th ->
      can (find_term ((=) `pants`)) (concl th))) THEN
    ASM_REWRITE_TAC[homeomorphism] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      can (find_term ((=) `pants`)) (lhs(concl th)))) THEN
    MATCH_MP_TAC COMPACT_CONTINUOUS_IMAGE THEN
    ASM_REWRITE_TAC[LEMMA_1_10_C]]);;

let PREFIX_EXISTS = prove
 (`!v:bool list m. m <= LENGTH v ==> ?u x. v = APPEND u x /\ LENGTH u = m`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[LENGTH; LE] THEN REPEAT STRIP_TAC THEN
    MAP_EVERY EXISTS_TAC [`[]:bool list`; `[]:bool list`] THEN
    ASM_REWRITE_TAC[APPEND; LENGTH];
    GEN_TAC THEN STRUCT_CASES_TAC(SPEC `m:num` num_CASES) THENL
     [DISCH_TAC THEN
      MAP_EVERY EXISTS_TAC [`[]:bool list`; `CONS (h:bool) t`] THEN
      REWRITE_TAC[APPEND; LENGTH];
      REWRITE_TAC[LENGTH; LE_SUC] THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `u:bool list` (X_CHOOSE_THEN `x:bool list`
        STRIP_ASSUME_TAC)) THEN
      MAP_EVERY EXISTS_TAC [`CONS (h:bool) u`; `x:bool list`] THEN
      ASM_REWRITE_TAC[APPEND; LENGTH]]]);;

let LEMMA_3_2_A = prove
 (`!A P C G n u u'.
        system A P C G /\ 1 <= n /\
        LENGTH u = n - 1 /\ LENGTH u' = n - 1 /\ ~(u = u')
        ==> G u INTER G u' = {}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(u:bool list = []) /\ ~(u':bool list = [])`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[LENGTH_EQ_NIL]; ALL_TAC] THEN
  MP_TAC(SPECL [`A:real^3->bool`; `P:bool list->real^3->bool`;
                `C:bool list->real^3->bool`; `G:bool list->real^3->bool`]
    LEMMA_2_2_C) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`u:bool list`; `u':bool list`] o last o
    CONJUNCTS) THEN
  ASM_SIMP_TAC[EQ_LENGTH_INCOMPARABLE] THEN SET_TAC[]);;

let COMPACT_UNIONS_GSPEC = prove
 (`!f:A->real^N->bool Q.
        FINITE {v | Q v} /\ (!v. Q v ==> compact(f v))
        ==> compact(UNIONS {f v | Q v})`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC COMPACT_UNIONS THEN
  ONCE_REWRITE_TAC[SIMPLE_IMAGE_GEN] THEN
  ASM_SIMP_TAC[FINITE_IMAGE; FORALL_IN_IMAGE; IN_ELIM_THM]);;

let LEMMA_3_2_B = prove
 (`!A P C G n.
        system A P C G /\ 1 <= n
        ==> compact(stageSigma A P G n) /\
            stageSigma A P G (n + 1) SUBSET stageSigma A P G n /\
            stageSigma A P G (n + 1) UNION UNIONS {G u | LENGTH u = n - 1} =
            stageSigma A P G n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SYSTEM_COMPACT) THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o MATCH_MP LEMMA_2_2_C) THEN
  REWRITE_TAC[UNION_SUBSET] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!u. LENGTH u = n
        ==> ?u'. LENGTH u' = n - 1 /\
                 (P:bool list->real^3->bool) u SUBSET G u' /\ G u SUBSET G u'`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`u:bool list`; `n - 1`] LENGTH_SUC_APPEND) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `u':bool list` (X_CHOOSE_THEN `i:bool`
      STRIP_ASSUME_TAC)) THEN
    EXISTS_TAC `u':bool list` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `stageSigma A P G (n + 1) SUBSET stageSigma A P G n`
  ASSUME_TAC THENL
   [REWRITE_TAC[stageSigma; stageS; SUBSET; IN_UNION; UNIONS_GSPEC;
                IN_ELIM_THM; ARITH_RULE `(n + 1) - 1 = n`] THEN
    X_GEN_TAC `x:real^3` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
     [ASM_CASES_TAC `LENGTH(v:bool list) < n` THENL
       [DISJ1_TAC THEN DISJ2_TAC THEN EXISTS_TAC `v:bool list` THEN
        ASM_REWRITE_TAC[];
        FIRST_X_ASSUM(MP_TAC o SPEC `v:bool list`) THEN
        ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
        DISCH_THEN(X_CHOOSE_THEN `u':bool list` STRIP_ASSUME_TAC) THEN
        DISJ2_TAC THEN EXISTS_TAC `u':bool list` THEN ASM SET_TAC[]];
      FIRST_X_ASSUM(MP_TAC o SPEC `u:bool list`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `u':bool list` STRIP_ASSUME_TAC) THEN
      DISJ2_TAC THEN EXISTS_TAC `u':bool list` THEN ASM SET_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[stageSigma; stageS] THEN
    REPEAT(MATCH_MP_TAC COMPACT_UNION THEN CONJ_TAC) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC COMPACT_UNIONS_GSPEC THEN
    ASM_REWRITE_TAC[FINITE_WORDS] THEN CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `{v:bool list | LENGTH v < n}` THEN
      REWRITE_TAC[FINITE_SHORT_WORDS] THEN SET_TAC[];
      REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      REWRITE_TAC[GSYM LENGTH_EQ_NIL] THEN ASM_ARITH_TAC];
    MATCH_MP_TAC SUBSET_ANTISYM THEN ASM_REWRITE_TAC[UNION_SUBSET] THEN
    CONJ_TAC THENL [REWRITE_TAC[stageSigma] THEN SET_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[stageSigma; stageS; SUBSET; IN_UNION; UNIONS_GSPEC;
                IN_ELIM_THM] THEN
    MESON_TAC[ARITH_RULE `l < n ==> l < n + 1`]]);;

let IN_STAGER = prove
 (`!P G w x:real^3. x IN stageR P G w <=>
                    ?i. x IN P (APPEND w [i]) \/ x IN G (APPEND w [i])`,
  REWRITE_TAC[stageR; IN_UNION; EXISTS_BOOL_THM] THEN CONV_TAC TAUT);;

let EXTENDS_ONE = prove
 (`!v w:bool list. extends v w /\ LENGTH v = LENGTH w + 1
                   ==> ?i. v = APPEND w [i]`,
  REWRITE_TAC[extends; IMP_CONJ; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`v:bool list`; `w:bool list`; `x:bool list`] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[LENGTH_APPEND; EQ_ADD_LCANCEL] THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [ARITH_RULE `1 = SUC 0`] THEN
  REWRITE_TAC[LENGTH_EQ_CONS; LENGTH_EQ_NIL] THEN MESON_TAC[]);;

let EXTENDS_EQ_LENGTH = prove
 (`!v w:bool list. extends v w /\ LENGTH v = LENGTH w ==> v = w`,
  REWRITE_TAC[extends; IMP_CONJ; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`v:bool list`; `w:bool list`; `x:bool list`] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[LENGTH_APPEND; ARITH_RULE `a + b = a <=> b = 0`;
              LENGTH_EQ_NIL] THEN
  SIMP_TAC[APPEND_NIL]);;

let LEMMA_3_2_C = prove
 (`!A P C G n w.
        system A P C G /\ 1 <= n /\ LENGTH w = n - 1
        ==> stageSigma A P G (n + 1) INTER G w = stageR P G w`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP LEMMA_2_2_A) THEN
  DISCH_THEN(LABEL_CONJUNCTS ["a1";"a2";"a3"]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LEMMA_2_2_B) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP LEMMA_2_2_C) THEN
  DISCH_THEN(LABEL_CONJUNCTS ["c1";"c2";"c3"]) THEN
  FIRST_ASSUM(LABEL_TAC "s3" o el 4 o CONJUNCTS o REWRITE_RULE[system]) THEN
  FIRST_ASSUM(LABEL_TAC "s3e" o el 3 o CONJUNCTS o REWRITE_RULE[system]) THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[SUBSET_INTER; stageR; UNION_SUBSET] THEN
    USE_THEN "c1" (fun th -> REWRITE_TAC[REWRITE_RULE[UNION_SUBSET] th]) THEN
    REWRITE_TAC[stageSigma; stageS; SUBSET; IN_UNION; UNIONS_GSPEC;
                IN_ELIM_THM; ARITH_RULE `(n + 1) - 1 = n`] THEN
    REPEAT CONJ_TAC THEN X_GEN_TAC `x:real^3` THEN DISCH_TAC THENL
     [DISJ1_TAC THEN DISJ2_TAC THEN EXISTS_TAC `APPEND w [F]`;
      DISJ1_TAC THEN DISJ2_TAC THEN EXISTS_TAC `APPEND w [T]`;
      DISJ2_TAC THEN EXISTS_TAC `APPEND w [F]`;
      DISJ2_TAC THEN EXISTS_TAC `APPEND w [T]`] THEN
    ASM_REWRITE_TAC[LENGTH_APPEND; LENGTH] THEN ASM_ARITH_TAC] THEN
  REWRITE_TAC[SUBSET; IN_INTER; stageSigma; stageS; IN_UNION; UNIONS_GSPEC;
              IN_ELIM_THM; ARITH_RULE `(n + 1) - 1 = n`] THEN
  X_GEN_TAC `x:real^3` THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
  REWRITE_TAC[GSYM DISJ_ASSOC] THEN STRIP_TAC THENL
   [ASM_CASES_TAC `w:bool list = []` THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN
      UNDISCH_TAC `(x:real^3) IN G([]:bool list)` THEN
      UNDISCH_TAC `(x:real^3) IN A` THEN
      USE_THEN "s3e" MP_TAC THEN
      USE_THEN "a1" (fun th ->
        MP_TAC(SPEC `F` th) THEN MP_TAC(SPEC `T` th)) THEN
      REWRITE_TAC[stageR; APPEND] THEN SET_TAC[];
      MP_TAC(SPECL [`A:real^3->bool`; `P:bool list->real^3->bool`;
                    `C:bool list->real^3->bool`; `G:bool list->real^3->bool`;
                    `w:bool list`] LEMMA_2_2_E) THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `(x:real^3) IN A` THEN
      UNDISCH_TAC `(x:real^3) IN G(w:bool list)` THEN SET_TAC[]];
    SUBGOAL_THEN `~(v:bool list = [])` ASSUME_TAC THENL
     [REWRITE_TAC[GSYM LENGTH_EQ_NIL] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_CASES_TAC `?i. v = APPEND w [i:bool]` THENL
     [FIRST_X_ASSUM(X_CHOOSE_THEN `i:bool` SUBST_ALL_TAC) THEN
      REWRITE_TAC[IN_STAGER] THEN EXISTS_TAC `i:bool` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_CASES_TAC `v:bool list = w` THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN
      USE_THEN "s3" (MP_TAC o SPEC `w:bool list`) THEN
      USE_THEN "a3" (fun th ->
        MP_TAC(CONJUNCT1(REWRITE_RULE[APPEND_EQ_NIL; NOT_CONS_NIL]
          (SPEC `APPEND w [F]` th))) THEN
        MP_TAC(CONJUNCT1(REWRITE_RULE[APPEND_EQ_NIL; NOT_CONS_NIL]
          (SPEC `APPEND w [T]` th)))) THEN
      REWRITE_TAC[stageR; ASSUME `~(w:bool list = [])`] THEN
      UNDISCH_TAC `(x:real^3) IN P(w:bool list)` THEN
      UNDISCH_TAC `(x:real^3) IN G(w:bool list)` THEN SET_TAC[];
      ALL_TAC] THEN
    ASM_CASES_TAC `extends w (v:bool list)` THENL
     [MP_TAC(SPECL [`A:real^3->bool`; `P:bool list->real^3->bool`;
                    `C:bool list->real^3->bool`; `G:bool list->real^3->bool`;
                    `w:bool list`; `v:bool list`] LEMMA_2_2_D) THEN
      ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
      UNDISCH_TAC `(x:real^3) IN P(v:bool list)` THEN
      UNDISCH_TAC `(x:real^3) IN G(w:bool list)` THEN SET_TAC[];
      ALL_TAC] THEN
    ASM_CASES_TAC `extends v (w:bool list)` THENL
     [MP_TAC(SPECL [`v:bool list`; `w:bool list`] EXTENDS_ONE) THEN
      ANTS_TAC THENL [ALL_TAC; ASM_MESON_TAC[]] THEN
      ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP EXTENDS_LENGTH) THEN
      MP_TAC(SPECL [`v:bool list`; `w:bool list`] EXTENDS_EQ_LENGTH) THEN
      ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `~(w:bool list = [])` ASSUME_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `~extends v ([]:bool list)` THEN REWRITE_TAC[EXTENDS_NIL];
      ALL_TAC] THEN
    USE_THEN "c3" (MP_TAC o SPECL [`v:bool list`; `w:bool list`]) THEN
    REWRITE_TAC[incomparable; ASSUME `~(v:bool list = [])`;
                ASSUME `~(w:bool list = [])`;
                ASSUME `~extends v (w:bool list)`;
                ASSUME `~extends w (v:bool list)`] THEN
    UNDISCH_TAC `(x:real^3) IN P(v:bool list)` THEN
    UNDISCH_TAC `(x:real^3) IN G(w:bool list)` THEN SET_TAC[];
    ASM_CASES_TAC `?i. u = APPEND w [i:bool]` THENL
     [FIRST_X_ASSUM(X_CHOOSE_THEN `i:bool` SUBST_ALL_TAC) THEN
      REWRITE_TAC[IN_STAGER] THEN EXISTS_TAC `i:bool` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(SPECL [`u:bool list`; `n - 1`] LENGTH_SUC_APPEND) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `u':bool list` (X_CHOOSE_THEN `i:bool`
      STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN `~(u':bool list = w)` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    MP_TAC(SPECL [`A:real^3->bool`; `P:bool list->real^3->bool`;
                  `C:bool list->real^3->bool`; `G:bool list->real^3->bool`;
                  `n:num`; `u':bool list`; `w:bool list`] LEMMA_3_2_A) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    USE_THEN "c1" (MP_TAC o SPECL [`u':bool list`; `i:bool`]) THEN
    UNDISCH_TAC `(x:real^3) IN G(u:bool list)` THEN
    UNDISCH_TAC `(x:real^3) IN G(w:bool list)` THEN
    UNDISCH_TAC `(G:bool list->real^3->bool) u' INTER G w = {}` THEN
    SUBST1_TAC(ASSUME `u = APPEND u' [i:bool]`) THEN SET_TAC[]]);;

let LEMMA_3_2_D = prove
 (`!A P C G.
        system A P C G
        ==> (!n. 1 <= n ==> sysphere A P SUBSET stageSigma A P G n) /\
            INTERS {stageSigma A P G m | 1 <= m} = sysphere A P`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LEMMA_2_2_B) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SYSTEM_COMPACT) THEN
  SUBGOAL_THEN `!n. 1 <= n ==> sysS A P SUBSET stageSigma A P G n`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    REWRITE_TAC[sysS; stageSigma; stageS; SUBSET; IN_UNION; UNIONS_GSPEC;
                IN_ELIM_THM] THEN
    X_GEN_TAC `x:real^3` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `LENGTH(v:bool list) < n` THENL
     [DISJ1_TAC THEN DISJ2_TAC THEN EXISTS_TAC `v:bool list` THEN
      ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[ARITH_RULE `1 <= n <=> ~(n = 0)`; LENGTH_EQ_NIL] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(SPECL [`v:bool list`; `n - 1`] PREFIX_EXISTS) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `u:bool list` (X_CHOOSE_THEN `y:bool list`
      STRIP_ASSUME_TAC)) THEN
    DISJ2_TAC THEN EXISTS_TAC `u:bool list` THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(x:real^3) IN P(v:bool list)` THEN
    MATCH_MP_TAC(SET_RULE `(s:A->bool) SUBSET t ==> x IN s ==> x IN t`) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[extends] THEN MESON_TAC[];
      DISCH_THEN SUBST_ALL_TAC THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `!n. 1 <= n ==> sysphere A P SUBSET stageSigma A P G n`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[sysphere] THEN
    MATCH_MP_TAC CLOSURE_MINIMAL THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC COMPACT_IMP_CLOSED THEN
    MP_TAC(SPECL [`A:real^3->bool`; `P:bool list->real^3->bool`;
                  `C:bool list->real^3->bool`; `G:bool list->real^3->bool`;
                  `n:num`] LEMMA_3_2_B) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[SUBSET_INTERS; FORALL_IN_GSPEC] THEN ASM_SIMP_TAC[]] THEN
  REWRITE_TAC[SUBSET; INTERS_GSPEC; IN_ELIM_THM; sysphere] THEN
  X_GEN_TAC `x:real^3` THEN DISCH_TAC THEN
  REWRITE_TAC[CLOSURE_APPROACHABLE] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `e:real` o last o CONJUNCTS o
    REWRITE_RULE[system] o check (fun th ->
      try fst(dest_const(fst(strip_comb(concl th)))) = "system"
      with Failure _ -> false)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `N + 1`) THEN
  REWRITE_TAC[ARITH_RULE `1 <= N + 1 /\ (N + 1) - 1 = N`] THEN
  REWRITE_TAC[stageSigma; IN_UNION; UNIONS_GSPEC; IN_ELIM_THM] THEN
  STRIP_TAC THENL
   [EXISTS_TAC `x:real^3` THEN ASM_REWRITE_TAC[DIST_REFL] THEN
    UNDISCH_TAC `(x:real^3) IN stageS A P (N + 1)` THEN
    REWRITE_TAC[stageS; sysS; IN_UNION; UNIONS_GSPEC; IN_ELIM_THM] THEN
    MESON_TAC[LENGTH_EQ_NIL; ARITH_RULE `1 <= n ==> ~(n = 0)`];
    ALL_TAC] THEN
  MP_TAC(SPECL [`A:real^3->bool`; `P:bool list->real^3->bool`;
                `C:bool list->real^3->bool`; `G:bool list->real^3->bool`;
                `APPEND u [F]`] SYSTEM_P_NONEMPTY) THEN
  ASM_REWRITE_TAC[APPEND_EQ_NIL; NOT_CONS_NIL] THEN
  DISCH_THEN(X_CHOOSE_TAC `s:real^3`) THEN EXISTS_TAC `s:real^3` THEN
  SUBGOAL_THEN `(s:real^3) IN G(u:bool list)` ASSUME_TAC THENL
   [UNDISCH_TAC `(s:real^3) IN P(APPEND u [F])` THEN
    MATCH_MP_TAC(SET_RULE `(s:A->bool) SUBSET t ==> x IN s ==> x IN t`) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC EXTENDS_APPEND1 THEN REWRITE_TAC[EXTENDS_REFL];
      DISCH_THEN(MP_TAC o AP_TERM `LENGTH:bool list->num`) THEN
      REWRITE_TAC[LENGTH_APPEND; LENGTH] THEN ARITH_TAC];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[sysS; IN_UNION; UNIONS_GSPEC; IN_ELIM_THM] THEN
    DISJ2_TAC THEN EXISTS_TAC `APPEND u [F]` THEN
    ASM_REWRITE_TAC[APPEND_EQ_NIL; NOT_CONS_NIL];
    MATCH_MP_TAC(REAL_ARITH `!y. x <= y /\ y < e ==> x < e`) THEN
    EXISTS_TAC `diameter((G:bool list->real^3->bool) u)` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[dist] THEN MATCH_MP_TAC DIAMETER_BOUNDED_BOUND THEN
      ASM_SIMP_TAC[COMPACT_IMP_BOUNDED];
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN ARITH_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* Definition 3.3: hooked system.  lo, dlo and nb are the sets L^o_w,        *)
(* D^o_v and N_w; a map to T x T is a pair of maps theta w i to T.           *)
(* ------------------------------------------------------------------------- *)

let lo = new_definition
  `lo (C:bool list->real^3->bool) L w =
   L w DIFF (C (APPEND w [F]) UNION C (APPEND w [T]))`;;

let dlo = new_definition
  `dlo (C:bool list->real^3->bool) D v = D v DIFF C v`;;

let nb = new_definition
  `nb (P:bool list->real^3->bool) G w =
   G w DIFF (P (APPEND w [F]) UNION P (APPEND w [T]) UNION
             interior(G (APPEND w [F])) UNION interior(G (APPEND w [T])))`;;

let hooked = new_definition
  `hooked A P C G (L:bool list->real^3->bool) D
          (a:bool list->real^3->complex) theta theta0 gamma <=>
   system A P C G /\
   (!w. IMAGE (a w) (lo C L w) SUBSET circle) /\
   IMAGE theta0 ((:real^3) DIFF (A UNION interior(G []))) SUBSET circle /\
   (!w i. frontier(G w) = L w UNION D (APPEND w [F]) UNION D (APPEND w [T]) /\
          L w INTER D (APPEND w [i]) = C (APPEND w [i]) /\
          D (APPEND w [F]) INTER D (APPEND w [T]) = {}) /\
   (!w i. G (APPEND w [F]) UNION G (APPEND w [T]) SUBSET interior(G w) /\
          P (APPEND w [i]) INTER frontier(G w) SUBSET D (APPEND w [i])) /\
   (!w i. theta w i continuous_on nb P G w) /\
   (!w p. p IN nb P G w ==> (theta w F p,theta w T p) IN wedge) /\
   (!w i p. p IN lo C L w ==> theta w i p = commloop i (a w p)) /\
   (!w i j p. p IN D (APPEND w [i]) DIFF P (APPEND w [i])
              ==> theta w j p = Cx(&1)) /\
   (!w i p. p IN lo C L (APPEND w [i])
            ==> theta w i p = a (APPEND w [i]) p /\
                theta w (~i) p = Cx(&1)) /\
   (!w i j k p. p IN dlo C D (APPEND (APPEND w [i]) [j])
                ==> theta w k p = Cx(&1)) /\
   theta0 continuous_on ((:real^3) DIFF (A UNION interior(G []))) /\
   (!p. p IN lo C L [] ==> theta0 p = a [] p) /\
   (!p. p IN dlo C D [F] UNION dlo C D [T] ==> theta0 p = Cx(&1)) /\
   loop_in ((:real^3) DIFF (A UNION G [])) gamma /\
   ~nullhomotopic_in circle (theta0 o gamma)`;;

(* ------------------------------------------------------------------------- *)
(* Definition 3.4.                                                           *)
(* ------------------------------------------------------------------------- *)

let stageY = new_definition
  `stageY (A:real^3->bool) (P:bool list->real^3->bool)
          (G:bool list->real^3->bool) n =
   (:real^3) DIFF stageSigma A P G n`;;

let stageYbar = new_definition
  `stageYbar (A:real^3->bool) (P:bool list->real^3->bool)
             (C:bool list->real^3->bool) (G:bool list->real^3->bool) n =
   stageY A P G n UNION
   UNIONS {frontier(G u) DIFF (C (APPEND u [F]) UNION C (APPEND u [T])) |
           LENGTH u = n - 1}`;;

(* ------------------------------------------------------------------------- *)
(* Lemma 3.5: the domains.                                                   *)
(* ------------------------------------------------------------------------- *)

(* Small tools for the proofs: the names of the conditions of a hooked     *)
(* system, and tests on the form of an assumption.                          *)

let HOOKED_NAMES =
  ["sys";"aT";"t0T";"h1";"h2";"h3c";"h3w";"h4l";"h4d";"h5l";"h5d";
   "h6c";"h6l";"h6d";"h7l";"h7n"];;

let has_head name th =
  try fst(dest_const(fst(strip_comb(concl th)))) = name
  with Failure _ -> false;;

let has_const name th =
  can (find_term (fun t -> is_const t && fst(dest_const t) = name))
      (concl th);;

let GAP_TOPOLOGY = prove
 (`!A P C G.
        system A P C G
        ==> !w. frontier(G w) SUBSET G w /\ interior(G w) SUBSET G w /\
                interior(G w) INTER frontier(G w) = {} /\
                G w = interior(G w) UNION frontier(G w)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN GEN_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `w:bool list` o el 2 o CONJUNCTS o
    MATCH_MP SYSTEM_COMPACT) THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP COMPACT_IMP_CLOSED) THEN
  REWRITE_TAC[frontier] THEN ASM_SIMP_TAC[CLOSURE_CLOSED] THEN
  MP_TAC(ISPEC `(G:bool list->real^3->bool) w` INTERIOR_SUBSET) THEN
  SET_TAC[]);;

let LEMMA_3_5_A = prove
 (`!A P C G L D a theta theta0 gamma.
        hooked A P C G L D a theta theta0 gamma
        ==> stageYbar A P C G 1 = (:real^3) DIFF (A UNION interior(G []))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[hooked] THEN
  DISCH_THEN(LABEL_CONJUNCTS HOOKED_NAMES) THEN
  USE_THEN "sys" (MP_TAC o SPEC `[]:bool list` o MATCH_MP GAP_TOPOLOGY) THEN
  USE_THEN "sys" (MP_TAC o el 3 o CONJUNCTS o REWRITE_RULE[system]) THEN
  USE_THEN "sys" (fun th -> MP_TAC(SPEC `F` (CONJUNCT1(MATCH_MP
    LEMMA_2_2_A th))) THEN MP_TAC(SPEC `T` (CONJUNCT1(MATCH_MP
    LEMMA_2_2_A th)))) THEN
  REWRITE_TAC[stageYbar; stageY; stageSigma; stageS;
              ARITH_RULE `1 - 1 = 0`; LENGTH_EQ_NIL; SING_GSPEC;
              UNIONS_1; APPEND;
              ARITH_RULE `~(1 <= n /\ n < 1)`; EMPTY_GSPEC; UNIONS_0] THEN
  REWRITE_TAC[SET_RULE `{(f:A->B) x | x = a} = {f a}`;
              SET_RULE `{(f:A->B) x | x | F} = {}`; UNIONS_0; UNIONS_1;
              APPEND] THEN
  SET_TAC[]);;

let LEMMA_3_5_B = prove
 (`!A P C G L D a theta theta0 gamma w i.
        hooked A P C G L D a theta theta0 gamma
        ==> frontier(G (APPEND w [i])) DIFF
            (C (APPEND (APPEND w [i]) [F]) UNION
             C (APPEND (APPEND w [i]) [T])) =
            lo C L (APPEND w [i]) UNION
            dlo C D (APPEND (APPEND w [i]) [F]) UNION
            dlo C D (APPEND (APPEND w [i]) [T]) /\
            lo C L (APPEND w [i]) UNION
            dlo C D (APPEND (APPEND w [i]) [F]) UNION
            dlo C D (APPEND (APPEND w [i]) [T]) SUBSET nb P G w`,
  REPEAT GEN_TAC THEN REWRITE_TAC[hooked] THEN
  DISCH_THEN(LABEL_CONJUNCTS HOOKED_NAMES) THEN
  USE_THEN "h1" (fun th ->
    MP_TAC(SPECL [`APPEND w [i:bool]`; `F`] th) THEN
    MP_TAC(SPECL [`APPEND w [i:bool]`; `T`] th)) THEN
  USE_THEN "sys" (fun th ->
    let gt = MATCH_MP GAP_TOPOLOGY th in
    MP_TAC(SPEC `APPEND w [F]` gt) THEN MP_TAC(SPEC `APPEND w [T]` gt)) THEN
  USE_THEN "sys" (fun th ->
    let c = CONJUNCTS(REWRITE_RULE[system] th) in
    MP_TAC(SPEC `w:bool list` (el 2 c)) THEN
    MP_TAC(SPEC `w:bool list` (el 5 c)) THEN
    MP_TAC(SPEC `APPEND w [i:bool]` (el 4 c))) THEN
  REWRITE_TAC[APPEND_EQ_NIL; NOT_CONS_NIL] THEN
  REWRITE_TAC[lo; dlo; nb] THEN
  BOOL_CASES_TAC `i:bool` THEN REWRITE_TAC[] THEN SET_TAC[]);;

let LEMMA_3_5_C = prove
 (`!A P C G L D a theta theta0 gamma n w.
        hooked A P C G L D a theta theta0 gamma /\
        1 <= n /\ LENGTH w = n - 1
        ==> stageYbar A P C G (n + 1) INTER G w = nb P G w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th -> MP_TAC(SPECL [`w:bool list`; `F`] (MATCH_MP
    LEMMA_3_5_B th)) THEN MP_TAC(SPECL [`w:bool list`; `T`] (MATCH_MP
    LEMMA_3_5_B th))) THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[hooked] o check (has_head "hooked")) THEN
  DISCH_THEN(LABEL_CONJUNCTS HOOKED_NAMES) THEN
  REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `stageYbar A P C G (n + 1) INTER G w =
    (G w DIFF stageR P G w) UNION
    (frontier(G (APPEND w [F])) DIFF
     (C (APPEND (APPEND w [F]) [F]) UNION C (APPEND (APPEND w [F]) [T]))) UNION
    (frontier(G (APPEND w [T])) DIFF
     (C (APPEND (APPEND w [T]) [F]) UNION C (APPEND (APPEND w [T]) [T])))`
  SUBST1_TAC THENL
   [MP_TAC(SPECL [`A:real^3->bool`; `P:bool list->real^3->bool`;
                  `C:bool list->real^3->bool`; `G:bool list->real^3->bool`;
                  `n:num`; `w:bool list`] LEMMA_3_2_C) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    SUBGOAL_THEN
     `!u. LENGTH u = n
          ==> (?i. u = APPEND w [i]) \/
              (G:bool list->real^3->bool) u INTER G w = {}`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(SPECL [`u:bool list`; `n - 1`] LENGTH_SUC_APPEND) THEN
      ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `u':bool list` (X_CHOOSE_THEN `i:bool`
        STRIP_ASSUME_TAC)) THEN
      ASM_CASES_TAC `u':bool list = w` THENL
       [DISJ1_TAC THEN EXISTS_TAC `i:bool` THEN ASM_REWRITE_TAC[];
        DISJ2_TAC] THEN
      MP_TAC(SPECL [`A:real^3->bool`; `P:bool list->real^3->bool`;
                    `C:bool list->real^3->bool`; `G:bool list->real^3->bool`;
                    `n:num`; `u':bool list`; `w:bool list`] LEMMA_3_2_A) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      USE_THEN "sys" (MP_TAC o CONJUNCT1 o MATCH_MP LEMMA_2_2_C) THEN
      DISCH_THEN(MP_TAC o SPECL [`u':bool list`; `i:bool`]) THEN
      ASM_REWRITE_TAC[] THEN SET_TAC[];
      ALL_TAC] THEN
    USE_THEN "sys" (fun th ->
      let gt = MATCH_MP GAP_TOPOLOGY th in
      MP_TAC(SPEC `APPEND w [F]` gt) THEN MP_TAC(SPEC `APPEND w [T]` gt)) THEN
    USE_THEN "sys" (MP_TAC o CONJUNCT1 o MATCH_MP LEMMA_2_2_C) THEN
    DISCH_THEN(fun th -> MP_TAC(SPECL [`w:bool list`; `F`] th) THEN
                         MP_TAC(SPECL [`w:bool list`; `T`] th)) THEN
    REWRITE_TAC[stageYbar; stageY; ARITH_RULE `(n + 1) - 1 = n`] THEN
    REPEAT DISCH_TAC THEN
    REWRITE_TAC[EXTENSION; IN_INTER; IN_UNION; IN_DIFF; IN_UNIV;
                UNIONS_GSPEC; IN_ELIM_THM] THEN
    X_GEN_TAC `x:real^3` THEN EQ_TAC THENL
     [STRIP_TAC THENL
       [DISJ1_TAC THEN ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC `~((x:real^3) IN stageSigma A P G (n + 1))` THEN
        UNDISCH_TAC `(x:real^3) IN G(w:bool list)` THEN
        UNDISCH_TAC `stageSigma A P G (n + 1) INTER G w = stageR P G w` THEN
        SET_TAC[];
        FIRST_ASSUM(MP_TAC o SPEC `u:bool list` o check (fun th ->
          can (find_term ((=) `(?i:bool. (u:bool list) = APPEND w [i])`))
            (concl th))) THEN
        REWRITE_TAC[ASSUME `LENGTH(u:bool list) = n`] THEN STRIP_TAC THENL
         [FIRST_X_ASSUM SUBST_ALL_TAC THEN
          DISJ_CASES_THEN SUBST_ALL_TAC (SPEC `i:bool` BOOL_CASES_AX) THEN
          ASM_REWRITE_TAC[];
          USE_THEN "sys" (MP_TAC o SPEC `u:bool list` o
            MATCH_MP GAP_TOPOLOGY) THEN
          UNDISCH_TAC `(x:real^3) IN frontier(G(u:bool list))` THEN
          UNDISCH_TAC `(x:real^3) IN G(w:bool list)` THEN
          UNDISCH_TAC `(G:bool list->real^3->bool) u INTER G w = {}` THEN
          SET_TAC[]]];
      STRIP_TAC THENL
       [ASM_REWRITE_TAC[] THEN DISJ1_TAC THEN
        UNDISCH_TAC `~((x:real^3) IN stageR P G w)` THEN
        UNDISCH_TAC `(x:real^3) IN G(w:bool list)` THEN
        UNDISCH_TAC `stageSigma A P G (n + 1) INTER G w = stageR P G w` THEN
        SET_TAC[];
        CONJ_TAC THENL
         [DISJ2_TAC THEN EXISTS_TAC `APPEND w [F]` THEN
          ASM_REWRITE_TAC[LENGTH_APPEND; LENGTH] THEN ASM_ARITH_TAC;
          USE_THEN "sys" (MP_TAC o SPEC `APPEND w [F]` o
            MATCH_MP GAP_TOPOLOGY) THEN
          UNDISCH_TAC `(x:real^3) IN frontier((G:bool list->real^3->bool)
                                                (APPEND w [F]))` THEN
          UNDISCH_TAC `(P:bool list->real^3->bool)(APPEND w [F]) UNION
                       G(APPEND w [F]) SUBSET G w` THEN
          SET_TAC[]];
        CONJ_TAC THENL
         [DISJ2_TAC THEN EXISTS_TAC `APPEND w [T]` THEN
          ASM_REWRITE_TAC[LENGTH_APPEND; LENGTH] THEN ASM_ARITH_TAC;
          USE_THEN "sys" (MP_TAC o SPEC `APPEND w [T]` o
            MATCH_MP GAP_TOPOLOGY) THEN
          UNDISCH_TAC `(x:real^3) IN frontier((G:bool list->real^3->bool)
                                                (APPEND w [T]))` THEN
          UNDISCH_TAC `(P:bool list->real^3->bool)(APPEND w [T]) UNION
                       G(APPEND w [T]) SUBSET G w` THEN
          SET_TAC[]]]];
    ALL_TAC] THEN
  USE_THEN "sys" (fun th ->
    let gt = MATCH_MP GAP_TOPOLOGY th in
    MP_TAC(SPEC `APPEND w [F]` gt) THEN MP_TAC(SPEC `APPEND w [T]` gt)) THEN
  USE_THEN "sys" (fun th ->
    let a3 = last(CONJUNCTS(MATCH_MP LEMMA_2_2_A th)) in
    MP_TAC(SPEC `APPEND w [F]` a3) THEN MP_TAC(SPEC `APPEND w [T]` a3)) THEN
  REWRITE_TAC[APPEND_EQ_NIL; NOT_CONS_NIL] THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
    not(is_forall(concl th)) &&
    can (find_term (fun t -> is_const t && fst(dest_const t) = "lo"))
        (concl th)))) THEN
  REWRITE_TAC[nb; stageR] THEN SET_TAC[]);;

let LEMMA_3_5_D = prove
 (`!A P C G L D a theta theta0 gamma n w.
        hooked A P C G L D a theta theta0 gamma /\
        1 <= n /\ LENGTH w = n - 1
        ==> let Z = stageYbar A P C G (n + 1) DIFF
                    UNIONS {interior(G u) | LENGTH u = n - 1} in
            Z SUBSET stageYbar A P C G n /\
            Z DIFF UNIONS {G u | LENGTH u = n - 1} = stageY A P G n /\
            Z INTER G w =
            frontier(G w) DIFF (P (APPEND w [F]) UNION P (APPEND w [T])) /\
            frontier(G w) DIFF (P (APPEND w [F]) UNION P (APPEND w [T]))
            SUBSET lo C L w UNION
                   (D (APPEND w [F]) DIFF P (APPEND w [F])) UNION
                   (D (APPEND w [T]) DIFF P (APPEND w [T]))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[hooked] o check (has_head "hooked")) THEN
  DISCH_THEN(LABEL_CONJUNCTS HOOKED_NAMES) THEN
  ABBREV_TAC `Z = stageYbar A P C G (n + 1) DIFF
                  UNIONS {interior(G u) | LENGTH u = n - 1}` THEN
  USE_THEN "sys" (LABEL_TAC "gt" o MATCH_MP GAP_TOPOLOGY) THEN
  USE_THEN "sys" (LABEL_TAC "c1" o CONJUNCT1 o MATCH_MP LEMMA_2_2_C) THEN
  USE_THEN "sys"
    (LABEL_TAC "a3" o last o CONJUNCTS o MATCH_MP LEMMA_2_2_A) THEN
  MP_TAC(SPECL [`A:real^3->bool`; `P:bool list->real^3->bool`;
                `C:bool list->real^3->bool`; `G:bool list->real^3->bool`;
                `n:num`] LEMMA_3_2_B) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "K2" o last o CONJUNCTS) THEN
  SUBGOAL_THEN
   `!x. x IN Z <=>
        ~(x IN stageSigma A P G (n + 1)) /\
        !u. LENGTH u = n - 1 ==> ~(x IN interior(G u))`
  (LABEL_TAC "Z") THENL
   [X_GEN_TAC `x:real^3` THEN EXPAND_TAC "Z" THEN
    REWRITE_TAC[stageYbar; stageY; IN_DIFF; IN_UNION; IN_UNIV; UNIONS_GSPEC;
                IN_ELIM_THM; ARITH_RULE `(n + 1) - 1 = n`] THEN
    EQ_TAC THENL
     [REWRITE_TAC[NOT_EXISTS_THM; TAUT `~(p /\ q) <=> p ==> ~q`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
      STRIP_TAC THEN (CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC]) THENL
       [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      MP_TAC(SPECL [`u:bool list`; `n - 1`] LENGTH_SUC_APPEND) THEN
      ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `u':bool list` (X_CHOOSE_THEN `i:bool`
        STRIP_ASSUME_TAC)) THEN
      MATCH_MP_TAC(TAUT `F ==> p`) THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `u':bool list` o check (fun th ->
        has_const "interior" th && is_forall(concl th) &&
        not(has_const "frontier" th))) THEN
      REWRITE_TAC[ASSUME `LENGTH(u':bool list) = n - 1`] THEN
      USE_THEN "h2" (MP_TAC o SPECL [`u':bool list`; `i:bool`]) THEN
      USE_THEN "gt" (MP_TAC o SPEC `u:bool list`) THEN
      UNDISCH_TAC `(x:real^3) IN frontier((G:bool list->real^3->bool) u)` THEN
      SUBST1_TAC(ASSUME `u = APPEND u' [i:bool]`) THEN
      BOOL_CASES_TAC `i:bool` THEN REWRITE_TAC[] THEN SET_TAC[];
      REWRITE_TAC[NOT_EXISTS_THM] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `u:bool list` THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `u:bool list` o check (fun th ->
        has_const "interior" th && is_forall(concl th) &&
        not(has_const "frontier" th))) THEN
      CONV_TAC TAUT];
    ALL_TAC] THEN
SUBGOAL_THEN
   `!w' x. LENGTH w' = n - 1
           ==> (x IN Z /\ x IN G w' <=>
                x IN frontier(G w') /\ ~(x IN P(APPEND w' [F])) /\
                ~(x IN (P:bool list->real^3->bool)(APPEND w' [T])))`
  (LABEL_TAC "Zw") THENL
   [REPEAT STRIP_TAC THEN USE_THEN "Z" (fun th -> REWRITE_TAC[th]) THEN
    MP_TAC(SPECL [`A:real^3->bool`; `P:bool list->real^3->bool`;
                  `C:bool list->real^3->bool`; `G:bool list->real^3->bool`;
                  `n:num`; `w':bool list`] LEMMA_3_2_C) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    USE_THEN "h2" (fun th -> MP_TAC(SPECL [`w':bool list`; `F`] th)) THEN
    USE_THEN "gt" (MP_TAC o SPEC `w':bool list`) THEN
    SUBGOAL_THEN
     `!u. LENGTH u = n - 1 /\ ~(u = w')
          ==> ~((x:real^3) IN interior((G:bool list->real^3->bool) u)) \/
              ~(x IN G w')`
    MP_TAC THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(SPECL [`A:real^3->bool`; `P:bool list->real^3->bool`;
                    `C:bool list->real^3->bool`; `G:bool list->real^3->bool`;
                    `n:num`; `u:bool list`; `w':bool list`] LEMMA_3_2_A) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      USE_THEN "gt" (MP_TAC o SPEC `u:bool list`) THEN SET_TAC[];
      ALL_TAC] THEN
    UNDISCH_TAC `stageSigma A P G (n + 1) INTER G w' = stageR P G w'` THEN
    REWRITE_TAC[stageR] THEN
    REPEAT DISCH_TAC THEN EQ_TAC THENL
     [STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `w':bool list` o check (fun th ->
      is_forall(concl th) && has_const "interior" th &&
      not(has_const "\\/" th) && not(has_const "frontier" th))) THEN
    REWRITE_TAC[ASSUME `LENGTH(w':bool list) = n - 1`] THEN DISCH_TAC THEN
    USE_THEN "gt" (MP_TAC o SPEC `w':bool list`) THEN
    UNDISCH_TAC `stageSigma A P G (n + 1) INTER G w' =
                 P (APPEND w' [F]) UNION P (APPEND w' [T]) UNION
                 G (APPEND w' [F]) UNION G (APPEND w' [T])` THEN
    UNDISCH_TAC `~((x:real^3) IN stageSigma A P G (n + 1))` THEN
    UNDISCH_TAC
     `~((x:real^3) IN interior((G:bool list->real^3->bool) w'))` THEN
    UNDISCH_TAC `(x:real^3) IN (G:bool list->real^3->bool) w'` THEN
    SET_TAC[];
      STRIP_TAC THEN
    USE_THEN "h2" (fun th -> MP_TAC(SPECL [`w':bool list`; `T`] th)) THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `(x:real^3) IN (G:bool list->real^3->bool) w'`
    ASSUME_TAC THENL
     [USE_THEN "gt" (MP_TAC o SPEC `w':bool list`) THEN
      UNDISCH_TAC `(x:real^3) IN frontier((G:bool list->real^3->bool) w')` THEN
      SET_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [USE_THEN "gt" (MP_TAC o SPEC `w':bool list`) THEN
      UNDISCH_TAC `stageSigma A P G (n + 1) INTER G w' =
                   P (APPEND w' [F]) UNION P (APPEND w' [T]) UNION
                   G (APPEND w' [F]) UNION G (APPEND w' [T])` THEN
      UNDISCH_TAC `(G:bool list->real^3->bool) (APPEND w' [F]) UNION
                   G (APPEND w' [T]) SUBSET interior (G w') /\
                   (P:bool list->real^3->bool) (APPEND w' [T]) INTER
                   frontier (G w') SUBSET D (APPEND w' [T])` THEN
      UNDISCH_TAC `(G:bool list->real^3->bool) (APPEND w' [F]) UNION
                   G (APPEND w' [T]) SUBSET interior (G w') /\
                   (P:bool list->real^3->bool) (APPEND w' [F]) INTER
                   frontier (G w') SUBSET D (APPEND w' [F])` THEN
      UNDISCH_TAC `(x:real^3) IN frontier((G:bool list->real^3->bool) w')` THEN
      UNDISCH_TAC
       `~((x:real^3) IN (P:bool list->real^3->bool) (APPEND w' [F]))`
      THEN
      UNDISCH_TAC
       `~((x:real^3) IN (P:bool list->real^3->bool) (APPEND w' [T]))`
      THEN
      UNDISCH_TAC `(x:real^3) IN (G:bool list->real^3->bool) w'` THEN
      SET_TAC[];
      X_GEN_TAC `u:bool list` THEN DISCH_TAC THEN
      ASM_CASES_TAC `u:bool list = w'` THENL
       [FIRST_X_ASSUM SUBST1_TAC THEN
        USE_THEN "gt" (MP_TAC o SPEC `w':bool list`) THEN
        UNDISCH_TAC
         `(x:real^3) IN frontier((G:bool list->real^3->bool) w')` THEN
        SET_TAC[];
        FIRST_X_ASSUM(MP_TAC o SPEC `u:bool list` o check (fun th ->
          is_forall(concl th) && has_const "\\/" th &&
          has_const "interior" th)) THEN
        ASM_REWRITE_TAC[]]]];
    ALL_TAC] THEN
  USE_THEN "sys" (fun th ->
    let a3 = last(CONJUNCTS(MATCH_MP LEMMA_2_2_A th)) in
    LABEL_TAC "cp" (GEN `v:bool list` (DISCH `~(v:bool list = [])`
      (CONJUNCT1(UNDISCH(SPEC `v:bool list` a3)))))) THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[SUBSET] THEN X_GEN_TAC `x:real^3` THEN DISCH_TAC THEN
    ASM_CASES_TAC `?w'. LENGTH w' = n - 1 /\
                        (x:real^3) IN (G:bool list->real^3->bool) w'` THENL
     [FIRST_X_ASSUM(X_CHOOSE_THEN `w':bool list` STRIP_ASSUME_TAC) THEN
      USE_THEN "Zw" (MP_TAC o SPECL [`w':bool list`; `x:real^3`]) THEN
      REWRITE_TAC[ASSUME `LENGTH(w':bool list) = n - 1`;
                  ASSUME `(x:real^3) IN Z`;
                  ASSUME `(x:real^3) IN (G:bool list->real^3->bool) w'`] THEN
      STRIP_TAC THEN
      REWRITE_TAC[stageYbar; IN_UNION; UNIONS_GSPEC; IN_ELIM_THM] THEN
      DISJ2_TAC THEN EXISTS_TAC `w':bool list` THEN
      ASM_REWRITE_TAC[IN_DIFF; IN_UNION; DE_MORGAN_THM] THEN
      CONJ_TAC THEN
      USE_THEN "cp" (fun th ->
        MP_TAC(SPEC `APPEND w' [F]` th) THEN
        MP_TAC(SPEC `APPEND w' [T]` th)) THEN
      REWRITE_TAC[APPEND_EQ_NIL; NOT_CONS_NIL] THEN ASM SET_TAC[];
      REWRITE_TAC[stageYbar; IN_UNION] THEN DISJ1_TAC THEN
      REWRITE_TAC[stageY; IN_DIFF; IN_UNIV] THEN
      USE_THEN "K2" (SUBST1_TAC o SYM) THEN
      REWRITE_TAC[IN_UNION; UNIONS_GSPEC; IN_ELIM_THM] THEN
      USE_THEN "Z" (MP_TAC o SPEC `x:real^3`) THEN ASM_REWRITE_TAC[] THEN
      ASM_MESON_TAC[]];
    REWRITE_TAC[EXTENSION; IN_DIFF; stageY; IN_UNIV; UNIONS_GSPEC;
                IN_ELIM_THM] THEN
    X_GEN_TAC `x:real^3` THEN
    USE_THEN "K2" (SUBST1_TAC o SYM) THEN
    REWRITE_TAC[IN_UNION; UNIONS_GSPEC; IN_ELIM_THM] THEN
    USE_THEN "Z" (fun th -> REWRITE_TAC[th]) THEN
    MP_TAC(ISPEC `G:bool list->real^3->bool` (GEN `G:bool list->real^3->bool`
      (SPEC_ALL INTERIOR_SUBSET))) THEN
    REWRITE_TAC[SUBSET] THEN MESON_TAC[INTERIOR_SUBSET; SUBSET];
    REWRITE_TAC[EXTENSION; IN_INTER; IN_DIFF; IN_UNION; DE_MORGAN_THM] THEN
    X_GEN_TAC `x:real^3` THEN
    USE_THEN "Zw" (MP_TAC o SPECL [`w:bool list`; `x:real^3`]) THEN
    REWRITE_TAC[ASSUME `LENGTH(w:bool list) = n - 1`] THEN
    DISCH_THEN ACCEPT_TAC;
    USE_THEN "h1" (fun th ->
      MP_TAC(SPECL [`w:bool list`; `F`] th) THEN
      MP_TAC(SPECL [`w:bool list`; `T`] th)) THEN
    USE_THEN "cp" (fun th ->
      MP_TAC(SPEC `APPEND w [F]` th) THEN MP_TAC(SPEC `APPEND w [T]` th)) THEN
    REWRITE_TAC[APPEND_EQ_NIL; NOT_CONS_NIL; lo] THEN SET_TAC[]]);;

let LEMMA_3_5_E = prove
 (`!A P C G L D a theta theta0 gamma n.
        hooked A P C G L D a theta theta0 gamma /\ 1 <= n
        ==> stageY A P G 1 SUBSET stageY A P G n /\
            !u. stageY A P G 1 INTER G u = {}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o REWRITE_RULE[hooked] o
    check (has_head "hooked")) THEN
  DISCH_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[stageY] THEN
    MATCH_MP_TAC(SET_RULE
     `(s:A->bool) SUBSET t ==> UNIV DIFF t SUBSET UNIV DIFF s`) THEN
    UNDISCH_TAC `1 <= n` THEN SPEC_TAC(`n:num`,`n:num`) THEN
    MATCH_MP_TAC num_INDUCTION THEN REWRITE_TAC[ARITH] THEN
    X_GEN_TAC `n:num` THEN ASM_CASES_TAC `n = 0` THEN
    ASM_REWRITE_TAC[ARITH; SUBSET_REFL] THEN
    DISCH_THEN(MP_TAC o check (is_imp o concl)) THEN
    ASM_SIMP_TAC[ARITH_RULE `~(n = 0) ==> 1 <= n`] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`A:real^3->bool`; `P:bool list->real^3->bool`;
                  `C:bool list->real^3->bool`; `G:bool list->real^3->bool`;
                  `n:num`] LEMMA_3_2_B) THEN
    ASM_SIMP_TAC[ARITH_RULE `~(n = 0) ==> 1 <= n`; ADD1] THEN
    ASM SET_TAC[];
    X_GEN_TAC `u:bool list` THEN
    FIRST_ASSUM(MP_TAC o SPECL [`u:bool list`; `[]:bool list`] o
      CONJUNCT1 o MATCH_MP LEMMA_2_2_B) THEN
    REWRITE_TAC[EXTENDS_NIL] THEN
    REWRITE_TAC[stageY; stageSigma; ARITH_RULE `1 - 1 = 0`; LENGTH_EQ_NIL;
                SET_RULE `{(f:A->B) x | x = a} = {f a}`; UNIONS_1] THEN
    SET_TAC[]]);;

let LEMMA_3_5_F = prove
 (`!A P C G L D a theta theta0 gamma w.
        hooked A P C G L D a theta theta0 gamma
        ==> lo C L w UNION
            (D (APPEND w [F]) DIFF P (APPEND w [F])) UNION
            (D (APPEND w [T]) DIFF P (APPEND w [T])) SUBSET nb P G w`,
  REPEAT GEN_TAC THEN REWRITE_TAC[hooked] THEN
  DISCH_THEN(LABEL_CONJUNCTS HOOKED_NAMES) THEN
  USE_THEN "h1" (fun th ->
    MP_TAC(SPECL [`w:bool list`; `F`] th) THEN
    MP_TAC(SPECL [`w:bool list`; `T`] th)) THEN
  USE_THEN "h2" (fun th ->
    MP_TAC(SPECL [`w:bool list`; `F`] th) THEN
    MP_TAC(SPECL [`w:bool list`; `T`] th)) THEN
  USE_THEN "sys" (fun th ->
    let gt = MATCH_MP GAP_TOPOLOGY th in
    MP_TAC(SPEC `w:bool list` gt) THEN MP_TAC(SPEC `APPEND w [F]` gt) THEN
    MP_TAC(SPEC `APPEND w [T]` gt)) THEN
  REWRITE_TAC[lo; nb] THEN SET_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Definition 3.6: the walls of a stage; wall ... n v is h^n_v.              *)
(* ------------------------------------------------------------------------- *)

let wall = define
  `(wall (G:bool list->real^3->bool) theta theta0 0 v (p:real^3) = Cx(&1)) /\
   (wall G theta theta0 (SUC n) v p =
    if n = 0 then theta0 p
    else if p IN G (BUTLAST v) then theta (BUTLAST v) (LAST v) p
    else if ?u. ~(u = BUTLAST v) /\ LENGTH u = n - 1 /\ p IN G u
    then Cx(&1)
    else commloop (LAST v) (wall G theta theta0 n (BUTLAST v) p))`;;

(* The recursion of Definition 3.6. *)

let BUTLAST_APPEND1 = prove
 (`!w (i:A). BUTLAST(APPEND w [i]) = w /\ LAST(APPEND w [i]) = i`,
  REWRITE_TAC[BUTLAST_APPEND; NOT_CONS_NIL; BUTLAST_CLAUSES; APPEND_NIL;
              LAST_APPEND; LAST]);;

let DEFINITION_3_6 = prove
 (`(!G theta theta0 p.
        wall G theta theta0 1 [] p = theta0 p) /\
   (!G theta theta0 n w i p.
        1 <= n /\ LENGTH w = n - 1
        ==> wall G theta theta0 (n + 1) (APPEND w [i]) p =
            if p IN G w then theta w i p
            else if ?u. ~(u = w) /\ LENGTH u = n - 1 /\ p IN G u then Cx(&1)
            else commloop i (wall G theta theta0 n w p))`,
  CONJ_TAC THENL
   [REWRITE_TAC[ONE; wall];
    REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM ADD1; wall] THEN
    ASM_SIMP_TAC[ARITH_RULE `1 <= n ==> ~(n = 0)`; BUTLAST_APPEND1]]);;

(* The maps are into T, and the remark after Definition 3.6: the first     *)
(* case has p in N_w, the third has p in Y_n.                                *)

let DEFINITION_3_6_SENSE = prove
 (`!A P C G L D a theta theta0 gamma n w p.
        hooked A P C G L D a theta theta0 gamma /\
        1 <= n /\ LENGTH w = n - 1 /\ p IN stageYbar A P C G (n + 1)
        ==> (p IN G w ==> p IN nb P G w) /\
            (~(?u. LENGTH u = n - 1 /\ p IN G u) ==> p IN stageY A P G n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(SPECL [`A:real^3->bool`; `P:bool list->real^3->bool`;
                  `C:bool list->real^3->bool`; `G:bool list->real^3->bool`;
                  `L:bool list->real^3->bool`; `D:bool list->real^3->bool`;
                  `a:bool list->real^3->complex`;
                  `theta:bool list->bool->real^3->complex`;
                  `theta0:real^3->complex`; `gamma:complex->real^3`;
                  `n:num`; `w:bool list`] LEMMA_3_5_C) THEN
    ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
    DISCH_TAC THEN
    MP_TAC(SPECL [`A:real^3->bool`; `P:bool list->real^3->bool`;
                  `C:bool list->real^3->bool`; `G:bool list->real^3->bool`;
                  `L:bool list->real^3->bool`; `D:bool list->real^3->bool`;
                  `a:bool list->real^3->complex`;
                  `theta:bool list->bool->real^3->complex`;
                  `theta0:real^3->complex`; `gamma:complex->real^3`;
                  `n:num`; `w:bool list`] LEMMA_3_5_D) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
    REWRITE_TAC[EXTENSION; IN_DIFF; UNIONS_GSPEC; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `p:real^3`) THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `~(?u. LENGTH u = n - 1 /\
                       (p:real^3) IN (G:bool list->real^3->bool) u)` THEN
    MESON_TAC[INTERIOR_SUBSET; SUBSET]]);;

let COMMLOOP_CIRCLE = prove
 (`!i z. z IN circle ==> commloop i z IN circle`,
  REPEAT STRIP_TAC THEN
  MP_TAC(CONJUNCT1(CONJUNCT2 LEMMA_1_7_A)) THEN
  DISCH_THEN(MP_TAC o SPEC `z:complex`) THEN
  ASM_REWRITE_TAC[wedge; IN_ELIM_PAIR_THM] THEN
  BOOL_CASES_TAC `i:bool` THEN SIMP_TAC[]);;

let DEFINITION_3_6_CIRCLE = prove
 (`!A P C G L D a theta theta0 gamma n v p.
        hooked A P C G L D a theta theta0 gamma /\
        1 <= n /\ LENGTH v = n - 1 /\ p IN stageYbar A P C G n
        ==> wall G theta theta0 n v p IN circle`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[TAUT `a /\ b /\ c /\ d ==> e <=> a ==> b ==> c /\ d ==> e`] THEN
  DISCH_TAC THEN MAP_EVERY (fun t -> SPEC_TAC(t,t))
   [`p:real^3`; `v:bool list`; `n:num`] THEN
  MATCH_MP_TAC num_INDUCTION THEN REWRITE_TAC[ARITH] THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN ASM_CASES_TAC `n = 0` THENL
   [ASM_REWRITE_TAC[ARITH; ARITH_RULE `SUC 0 - 1 = 0`; LENGTH_EQ_NIL] THEN
    REPEAT STRIP_TAC THEN
    ASM_REWRITE_TAC[CONJUNCT1 DEFINITION_3_6] THEN
    FIRST_ASSUM(MP_TAC o el 2 o CONJUNCTS o REWRITE_RULE[hooked] o
      check (has_head "hooked")) THEN
    MP_TAC(SPECL [`A:real^3->bool`; `P:bool list->real^3->bool`;
                  `C:bool list->real^3->bool`; `G:bool list->real^3->bool`;
                  `L:bool list->real^3->bool`; `D:bool list->real^3->bool`;
                  `a:bool list->real^3->complex`;
                  `theta:bool list->bool->real^3->complex`;
                  `theta0:real^3->complex`; `gamma:complex->real^3`]
      LEMMA_3_5_A) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
    UNDISCH_TAC `(p:real^3) IN stageYbar A P C G 1` THEN SET_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `v:bool list` THEN X_GEN_TAC `p:real^3` THEN
  REWRITE_TAC[ARITH_RULE `SUC n - 1 = n`] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_forall o concl)) THEN
  ASM_SIMP_TAC[ARITH_RULE `~(n = 0) ==> 1 <= n`] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`v:bool list`; `n - 1`] LENGTH_SUC_APPEND) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:bool list` (X_CHOOSE_THEN `i:bool`
    STRIP_ASSUME_TAC)) THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ADD1]) THEN REWRITE_TAC[ADD1] THEN
  ASM_SIMP_TAC[CONJUNCT2 DEFINITION_3_6;
               ARITH_RULE `~(n = 0) ==> 1 <= n`] THEN
  MP_TAC(SPECL [`A:real^3->bool`; `P:bool list->real^3->bool`;
                `C:bool list->real^3->bool`; `G:bool list->real^3->bool`;
                `L:bool list->real^3->bool`; `D:bool list->real^3->bool`;
                `a:bool list->real^3->complex`;
                `theta:bool list->bool->real^3->complex`;
                `theta0:real^3->complex`; `gamma:complex->real^3`;
                `n:num`; `w:bool list`; `p:real^3`] DEFINITION_3_6_SENSE) THEN
  ASM_SIMP_TAC[ARITH_RULE `~(n = 0) ==> 1 <= n`] THEN STRIP_TAC THEN
  COND_CASES_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPECL [`w:bool list`; `p:real^3`] o el 6 o
      CONJUNCTS o REWRITE_RULE[hooked] o check (has_head "hooked")) THEN
    ASM_SIMP_TAC[wedge; IN_ELIM_PAIR_THM] THEN
    BOOL_CASES_TAC `i:bool` THEN SIMP_TAC[];
    ALL_TAC] THEN
  COND_CASES_TAC THEN REWRITE_TAC[ONE_IN_CIRCLE] THEN
  MATCH_MP_TAC COMMLOOP_CIRCLE THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(p:real^3) IN stageY A P G n` MP_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[];
    REWRITE_TAC[stageYbar] THEN SET_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Lemma 3.7: the walls of a stage.                                          *)
(* ------------------------------------------------------------------------- *)

(* Part (c) is proved first: it needs no induction, and the induction for  *)
(* (a) and (b) uses it.  WALL_ON_Z is the claim in the proof that on Z the  *)
(* map h^(n+1)_wi is c_i o h^n_w; WALL_IN_GAP is the definition on a gap.   *)

let LEMMA_3_7_C = prove
 (`!A P C G L D a theta theta0 gamma n w.
        hooked A P C G L D a theta theta0 gamma /\
        1 <= n /\ LENGTH w = n - 1
        ==> (!p. p IN lo C L w
                 ==> wall G theta theta0 n w p = a w p /\
                     !v. LENGTH v = n - 1 /\ ~(v = w)
                         ==> wall G theta theta0 n v p = Cx(&1)) /\
            (!p v. p IN dlo C D (APPEND w [F]) UNION dlo C D (APPEND w [T]) /\
                   LENGTH v = n - 1
                   ==> wall G theta theta0 n v p = Cx(&1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th -> LABEL_TAC "B" (GEN_ALL(MATCH_MP LEMMA_3_5_B th))) THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[hooked] o check (has_head "hooked")) THEN
  DISCH_THEN(LABEL_CONJUNCTS HOOKED_NAMES) THEN
  ASM_CASES_TAC `n = 1` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ARITH; LENGTH_EQ_NIL]) THEN
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    REWRITE_TAC[ARITH; LENGTH_EQ_NIL; APPEND] THEN
    SIMP_TAC[CONJUNCT1 DEFINITION_3_6] THEN
    ASM_SIMP_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`w:bool list`; `n - 2`] LENGTH_SUC_APPEND) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:bool list` (X_CHOOSE_THEN `i:bool`
    STRIP_ASSUME_TAC)) THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  SUBGOAL_THEN
   `!v:bool list. LENGTH v = n - 1
                  ==> ?u' j. LENGTH u' = (n - 1) - 1 /\ v = APPEND u' [j]`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC LENGTH_SUC_APPEND THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `n = (n - 1) + 1 /\ 1 <= n - 1` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!u' j p. LENGTH u' = (n - 1) - 1
             ==> wall G theta theta0 n (APPEND u' [j]) p =
                 if p IN G u' then theta u' j p
                 else if ?u''. ~(u'' = u') /\ LENGTH u'' = (n - 1) - 1 /\
                               p IN G u''
                 then Cx(&1)
                 else commloop j (wall G theta theta0 (n - 1) u' p)`
  (LABEL_TAC "W") THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `wall G theta theta0 n = wall G theta theta0 ((n - 1) + 1)`
    SUBST1_TAC THENL [AP_TERM_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC(CONJUNCT2 DEFINITION_3_6) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(u:bool list) = (n - 1) - 1` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. p IN lo C L (APPEND u [i]) UNION
             dlo C D (APPEND (APPEND u [i]) [F]) UNION
             dlo C D (APPEND (APPEND u [i]) [T])
        ==> p IN G u /\
            !u'. LENGTH u' = (n - 1) - 1 /\ ~(u' = u) ==> ~(p IN G u')`
  ASSUME_TAC THENL
   [X_GEN_TAC `p:real^3` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(p:real^3) IN G(u:bool list)` ASSUME_TAC THENL
     [USE_THEN "B" (MP_TAC o SPECL [`u:bool list`; `i:bool`]) THEN
      REWRITE_TAC[nb] THEN ASM SET_TAC[];
      ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
      MP_TAC(SPECL [`A:real^3->bool`; `P:bool list->real^3->bool`;
                    `C:bool list->real^3->bool`; `G:bool list->real^3->bool`;
                    `n - 1`; `u':bool list`; `u:bool list`] LEMMA_3_2_A) THEN
      ASM_REWRITE_TAC[] THEN ASM SET_TAC[]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `p:real^3` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `p:real^3` o check (fun th ->
      is_forall(concl th) && has_const "dlo" th && has_const "lo" th &&
      not(has_const "theta" th) && not(has_const "frontier" th))) THEN
    ASM_REWRITE_TAC[IN_UNION] THEN STRIP_TAC THEN
    USE_THEN "W" (fun th -> REWRITE_TAC[MATCH_MP th
      (ASSUME `LENGTH(u:bool list) = (n - 1) - 1`)]) THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [USE_THEN "h5l"
       (MP_TAC o SPECL [`u:bool list`; `i:bool`; `p:real^3`]) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `v:bool list` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `v:bool list` o check (fun th ->
      is_forall(concl th) && has_const "APPEND" th &&
      not(has_const "wall" th) && not(has_const "IN" th))) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `u':bool list` (X_CHOOSE_THEN `j:bool`
      STRIP_ASSUME_TAC)) THEN
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    USE_THEN "W" (fun th -> REWRITE_TAC[MATCH_MP th
      (ASSUME `LENGTH(u':bool list) = (n - 1) - 1`)]) THEN
    ASM_CASES_TAC `u':bool list = u` THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `j = ~i` SUBST1_TAC THENL
       [UNDISCH_TAC `~(APPEND u [j:bool] = APPEND u [i])` THEN
        BOOL_CASES_TAC `i:bool` THEN BOOL_CASES_TAC `j:bool` THEN
        REWRITE_TAC[];
        USE_THEN "h5l" (MP_TAC o SPECL [`u:bool list`; `i:bool`;
                                       `p:real^3`]) THEN
        ASM_SIMP_TAC[]];
      SUBGOAL_THEN `~((p:real^3) IN G(u':bool list))`
        (fun th -> REWRITE_TAC[th]) THENL
       [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
          is_forall(concl th) && has_const "IN" th &&
          has_const "LENGTH" th && not(has_const "wall" th) &&
          not(has_const "dlo" th))) THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `?u''. ~(u'' = u') /\ LENGTH u'' = (n - 1) - 1 /\
                          (p:real^3) IN G(u'':bool list)`
        (fun th -> REWRITE_TAC[th]) THEN
      EXISTS_TAC `u:bool list` THEN ASM_REWRITE_TAC[] THEN ARITH_TAC];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `p:real^3` o check (fun th ->
      is_forall(concl th) && has_const "dlo" th && has_const "lo" th &&
      not(has_const "theta" th) && not(has_const "frontier" th))) THEN
    ASM_REWRITE_TAC[IN_UNION] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `v:bool list` o check (fun th ->
      is_forall(concl th) && has_const "APPEND" th &&
      not(has_const "wall" th) && not(has_const "IN" th))) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `u':bool list` (X_CHOOSE_THEN `j:bool`
      STRIP_ASSUME_TAC)) THEN
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    USE_THEN "W" (fun th -> REWRITE_TAC[MATCH_MP th
      (ASSUME `LENGTH(u':bool list) = (n - 1) - 1`)]) THEN
    ASM_CASES_TAC `u':bool list = u` THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `(p:real^3) IN dlo C D (APPEND (APPEND u [i]) [F]) UNION
                   dlo C D (APPEND (APPEND u [i:bool]) [T])` THEN
      REWRITE_TAC[IN_UNION] THEN STRIP_TAC THEN
      USE_THEN "h5d" MATCH_MP_TAC THEN
      MAP_EVERY EXISTS_TAC [`i:bool`] THEN ASM_MESON_TAC[];
      SUBGOAL_THEN `~((p:real^3) IN G(u':bool list))`
        (fun th -> REWRITE_TAC[th]) THENL
       [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
          is_forall(concl th) && has_const "IN" th &&
          has_const "LENGTH" th && not(has_const "wall" th) &&
          not(has_const "dlo" th))) THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `?u''. ~(u'' = u') /\ LENGTH u'' = (n - 1) - 1 /\
                          (p:real^3) IN G(u'':bool list)`
        (fun th -> REWRITE_TAC[th]) THEN
      EXISTS_TAC `u:bool list` THEN ASM_REWRITE_TAC[] THEN ARITH_TAC]]);;

let LEMMA_3_7_D = prove
 (`!A P C G L D a theta theta0 gamma n w i p.
        hooked A P C G L D a theta theta0 gamma /\
        1 <= n /\ LENGTH w = n - 1 /\ p IN stageY A P G 1
        ==> wall G theta theta0 (n + 1) (APPEND w [i]) p =
            commloop i (wall G theta theta0 n w p)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[CONJUNCT2 DEFINITION_3_6] THEN
  MP_TAC(SPECL [`A:real^3->bool`; `P:bool list->real^3->bool`;
                `C:bool list->real^3->bool`; `G:bool list->real^3->bool`;
                `L:bool list->real^3->bool`; `D:bool list->real^3->bool`;
                `a:bool list->real^3->complex`;
                `theta:bool list->bool->real^3->complex`;
                `theta0:real^3->complex`; `gamma:complex->real^3`;
                `n:num`] LEMMA_3_5_E) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> ASSUME_TAC(REWRITE_RULE[EXTENSION; IN_INTER;
    NOT_IN_EMPTY] (CONJUNCT2 th))) THEN
  ASM_MESON_TAC[]);;

let WALL_ON_Z = prove
 (`!A P C G L D a theta theta0 gamma n w i p.
        hooked A P C G L D a theta theta0 gamma /\
        1 <= n /\ LENGTH w = n - 1 /\
        p IN stageYbar A P C G (n + 1) /\
        (!u. LENGTH u = n - 1 ==> ~(p IN interior(G u)))
        ==> wall G theta theta0 (n + 1) (APPEND w [i]) p =
            commloop i (wall G theta theta0 n w p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[CONJUNCT2 DEFINITION_3_6] THEN
  ASM_CASES_TAC `?u. LENGTH u = n - 1 /\
                     (p:real^3) IN (G:bool list->real^3->bool) u` THENL
   [ALL_TAC;
    SUBGOAL_THEN `~((p:real^3) IN G(w:bool list))` (fun th ->
      REWRITE_TAC[th]) THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN ASM_MESON_TAC[]] THEN
FIRST_X_ASSUM(X_CHOOSE_THEN `u:bool list` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(MP_TAC o REWRITE_RULE[hooked] o check (has_head "hooked")) THEN
  DISCH_THEN(LABEL_CONJUNCTS HOOKED_NAMES) THEN
  MP_TAC(SPECL [`A:real^3->bool`; `P:bool list->real^3->bool`;
                `C:bool list->real^3->bool`; `G:bool list->real^3->bool`;
                `L:bool list->real^3->bool`; `D:bool list->real^3->bool`;
                `a:bool list->real^3->complex`;
                `theta:bool list->bool->real^3->complex`;
                `theta0:real^3->complex`; `gamma:complex->real^3`;
                `n:num`; `u:bool list`] LEMMA_3_5_D) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
  REWRITE_TAC[EXTENSION; IN_INTER; IN_DIFF; UNIONS_GSPEC; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o SPEC `p:real^3`) MP_TAC) THEN
  REWRITE_TAC[ASSUME `(p:real^3) IN stageYbar A P C G (n + 1)`;
              ASSUME `(p:real^3) IN (G:bool list->real^3->bool) u`] THEN
  DISCH_TAC THEN DISCH_THEN(MP_TAC o fst o EQ_IMP_RULE) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[NOT_EXISTS_THM] THEN ASM_MESON_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN
   `(p:real^3) IN lo C L u \/
    p IN D (APPEND u [F]) DIFF P (APPEND u [F]) \/
    p IN D (APPEND u [T]) DIFF P (APPEND u [T])`
  MP_TAC THENL
   [REWRITE_TAC[GSYM IN_UNION] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o check (fun th ->
      has_const "SUBSET" th && has_const "lo" th)) THEN
    ASM_REWRITE_TAC[IN_DIFF];
    ALL_TAC] THEN
  DISCH_TAC THEN MP_TAC(SPECL [`A:real^3->bool`; `P:bool list->real^3->bool`;
                `C:bool list->real^3->bool`; `G:bool list->real^3->bool`;
                `L:bool list->real^3->bool`; `D:bool list->real^3->bool`;
                `a:bool list->real^3->complex`;
                `theta:bool list->bool->real^3->complex`;
                `theta0:real^3->complex`; `gamma:complex->real^3`;
                `n:num`; `u:bool list`] LEMMA_3_7_C) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cl") (LABEL_TAC "cd")) THEN
  USE_THEN "sys" (fun th ->
    let a3 = last(CONJUNCTS(MATCH_MP LEMMA_2_2_A th)) in
    LABEL_TAC "cp" (GEN `v:bool list` (DISCH `~(v:bool list = [])`
      (CONJUNCT1(UNDISCH(SPEC `v:bool list` a3)))))) THEN
  SUBGOAL_THEN
   `(p:real^3) IN lo C L u \/
    p IN dlo C D (APPEND u [F]) UNION dlo C D (APPEND u [T])`
  ASSUME_TAC THENL
   [USE_THEN "cp" (fun th ->
      MP_TAC(SPEC `APPEND u [F]` th) THEN MP_TAC(SPEC `APPEND u [T]` th)) THEN
    REWRITE_TAC[APPEND_EQ_NIL; NOT_CONS_NIL; dlo] THEN
    UNDISCH_TAC `(p:real^3) IN lo C L u \/
                 p IN D (APPEND u [F]) DIFF P (APPEND u [F]) \/
                 p IN D (APPEND u [T]) DIFF P (APPEND u [T])` THEN
    SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(CONJUNCT2(CONJUNCT2 LEMMA_1_7_A)) THEN DISCH_TAC THEN
  ASM_CASES_TAC `u:bool list = w` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(DISJ_CASES_TAC o check (fun th ->
      is_disj(concl th) && has_const "dlo" th)) THENL
     [USE_THEN "cl" (MP_TAC o SPEC `p:real^3`) THEN
        USE_THEN "h4l"
          (MP_TAC o SPECL [`w:bool list`; `i:bool`; `p:real^3`]) THEN
        REWRITE_TAC[ASSUME `(p:real^3) IN lo C L w`] THEN
        DISCH_THEN SUBST1_TAC THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
        REFL_TAC;
      USE_THEN "cd" (MP_TAC o SPECL [`p:real^3`; `w:bool list`]) THEN
        REWRITE_TAC[ASSUME `(p:real^3) IN dlo C D (APPEND w [F]) UNION
                                          dlo C D (APPEND w [T])`;
                    ASSUME `LENGTH(w:bool list) = n - 1`] THEN
        DISCH_THEN SUBST1_TAC THEN
        REWRITE_TAC[ASSUME `!i. commloop i (Cx(&1)) = Cx(&1)`] THEN
        UNDISCH_TAC `(p:real^3) IN dlo C D (APPEND w [F]) UNION
                     dlo C D (APPEND w [T])` THEN
        REWRITE_TAC[IN_UNION; dlo; IN_DIFF] THEN STRIP_TAC THEN
        USE_THEN "h4d" MATCH_MP_TAC THENL
         [EXISTS_TAC `F`; EXISTS_TAC `T`] THEN
        ASM_REWRITE_TAC[IN_DIFF] THEN
        USE_THEN "cp" (fun th ->
          MP_TAC(SPEC `APPEND w [F]` th) THEN
          MP_TAC(SPEC `APPEND w [T]` th)) THEN
        REWRITE_TAC[APPEND_EQ_NIL; NOT_CONS_NIL] THEN ASM SET_TAC[]];
    SUBGOAL_THEN `~((p:real^3) IN G(w:bool list))` (fun th -> REWRITE_TAC[th])
    THENL
     [MP_TAC(SPECL [`A:real^3->bool`; `P:bool list->real^3->bool`;
                    `C:bool list->real^3->bool`; `G:bool list->real^3->bool`;
                    `n:num`; `u:bool list`; `w:bool list`] LEMMA_3_2_A) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      UNDISCH_TAC `(p:real^3) IN (G:bool list->real^3->bool) u` THEN SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `?u'. ~(u' = w) /\ LENGTH u' = n - 1 /\
                       (p:real^3) IN G(u':bool list)`
      (fun th -> REWRITE_TAC[th]) THENL
     [EXISTS_TAC `u:bool list` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `wall G theta theta0 n w p = Cx(&1)` SUBST1_TAC THENL
     [FIRST_X_ASSUM(DISJ_CASES_TAC o check (fun th ->
        is_disj(concl th) && has_const "dlo" th)) THENL
       [USE_THEN "cl" (MP_TAC o SPEC `p:real^3`) THEN
        REWRITE_TAC[ASSUME `(p:real^3) IN lo C L u`] THEN
        DISCH_THEN(MP_TAC o SPEC `w:bool list` o CONJUNCT2) THEN
        ASM_MESON_TAC[];
        USE_THEN "cd" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      ASM_REWRITE_TAC[]]]);;

let WALL_IN_GAP = prove
 (`!A P C G L D a theta theta0 gamma n u x j p.
        hooked A P C G L D a theta theta0 gamma /\
        1 <= n /\ LENGTH u = n - 1 /\ LENGTH x = n - 1 /\ p IN G u
        ==> wall G theta theta0 (n + 1) (APPEND x [j]) p =
            if x = u then theta u j p else Cx(&1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[CONJUNCT2 DEFINITION_3_6] THEN
  ASM_CASES_TAC `x:bool list = u` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `~((p:real^3) IN G(x:bool list))` (fun th -> REWRITE_TAC[th])
  THENL
   [MP_TAC(SPECL [`A:real^3->bool`; `P:bool list->real^3->bool`;
                  `C:bool list->real^3->bool`; `G:bool list->real^3->bool`;
                  `n:num`; `x:bool list`; `u:bool list`] LEMMA_3_2_A) THEN
    FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[hooked] o
      check (has_head "hooked")) THEN
    ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `?u'. ~(u' = x) /\ LENGTH u' = n - 1 /\
                     (p:real^3) IN G(u':bool list)`
    (fun th -> REWRITE_TAC[th]) THEN
  EXISTS_TAC `u:bool list` THEN ASM_MESON_TAC[]);;

let LEMMA_3_7_A = prove
 (`!A P C G L D a theta theta0 gamma n v.
        hooked A P C G L D a theta theta0 gamma /\
        1 <= n /\ LENGTH v = n - 1
        ==> wall G theta theta0 n v continuous_on stageYbar A P C G n`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[TAUT `a /\ b /\ c ==> d <=> a ==> b ==> c ==> d`] THEN
  DISCH_TAC THEN MAP_EVERY (fun t -> SPEC_TAC(t,t))
   [`v:bool list`; `n:num`] THEN
  MATCH_MP_TAC num_INDUCTION THEN REWRITE_TAC[ARITH] THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN ASM_CASES_TAC `n = 0` THENL
   [ASM_REWRITE_TAC[ARITH; LENGTH_EQ_NIL] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[GSYM ONE] THEN
    FIRST_ASSUM(MP_TAC o el 11 o CONJUNCTS o REWRITE_RULE[hooked] o
      check (has_head "hooked")) THEN
    MP_TAC(SPECL [`A:real^3->bool`; `P:bool list->real^3->bool`;
                  `C:bool list->real^3->bool`; `G:bool list->real^3->bool`;
                  `L:bool list->real^3->bool`; `D:bool list->real^3->bool`;
                  `a:bool list->real^3->complex`;
                  `theta:bool list->bool->real^3->complex`;
                  `theta0:real^3->complex`; `gamma:complex->real^3`]
      LEMMA_3_5_A) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] CONTINUOUS_ON_EQ) THEN
    SIMP_TAC[CONJUNCT1 DEFINITION_3_6];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_forall o concl)) THEN
  ASM_SIMP_TAC[ARITH_RULE `~(n = 0) ==> 1 <= n`] THEN DISCH_TAC THEN
  REWRITE_TAC[ARITH_RULE `SUC n - 1 = n`; ADD1] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `1 <= n` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`v:bool list`; `n - 1`] LENGTH_SUC_APPEND) THEN
  ASM_SIMP_TAC[ARITH_RULE `1 <= n ==> n - 1 + 1 = n`] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:bool list` (X_CHOOSE_THEN `i:bool`
    STRIP_ASSUME_TAC)) THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  FIRST_ASSUM(MP_TAC o REWRITE_RULE[hooked] o check (has_head "hooked")) THEN
  DISCH_THEN(LABEL_CONJUNCTS HOOKED_NAMES) THEN
  ABBREV_TAC `Z = stageYbar A P C G (n + 1) DIFF
                  UNIONS {interior(G u) | LENGTH u = n - 1}` THEN
SUBGOAL_THEN `!u. LENGTH u = n - 1
                       ==> nb P G u = stageYbar A P C G (n + 1) INTER G u`
  (LABEL_TAC "nbX") THENL
   [REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC LEMMA_3_5_C THEN
    MAP_EVERY EXISTS_TAC [`L:bool list->real^3->bool`;
      `D:bool list->real^3->bool`; `a:bool list->real^3->complex`;
      `theta:bool list->bool->real^3->complex`; `theta0:real^3->complex`;
      `gamma:complex->real^3`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC LEMMA_1_2_B THEN
  EXISTS_TAC `Z INSERT {nb P G u | LENGTH u = n - 1}` THEN
  REWRITE_TAC[FINITE_INSERT; UNIONS_INSERT; FORALL_IN_INSERT] THEN
  REPEAT CONJ_TAC THENL
   [ONCE_REWRITE_TAC[SIMPLE_IMAGE_GEN] THEN
    SIMP_TAC[FINITE_IMAGE; FINITE_WORDS];
    EXPAND_TAC "Z" THEN
      MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
       [REWRITE_TAC[UNION_SUBSET; SUBSET_DIFF; UNIONS_SUBSET;
                    FORALL_IN_GSPEC] THEN
        USE_THEN "nbX" (fun th -> SIMP_TAC[th; INTER_SUBSET]);
        REWRITE_TAC[SUBSET; IN_UNION; IN_DIFF; UNIONS_GSPEC; IN_ELIM_THM] THEN
        X_GEN_TAC `p:real^3` THEN DISCH_TAC THEN
        ASM_CASES_TAC `?u. LENGTH u = n - 1 /\
                 (p:real^3) IN interior((G:bool list->real^3->bool) u)`
        THENL
         [DISJ2_TAC THEN FIRST_X_ASSUM(X_CHOOSE_THEN `u:bool list`
            STRIP_ASSUME_TAC) THEN
          EXISTS_TAC `u:bool list` THEN ASM_REWRITE_TAC[] THEN
          USE_THEN "nbX" (fun th -> SIMP_TAC[th; ASSUME
            `LENGTH(u:bool list) = n - 1`]) THEN
          ASM_REWRITE_TAC[IN_INTER] THEN
          MP_TAC(ISPEC `(G:bool list->real^3->bool) u` INTERIOR_SUBSET) THEN
          ASM SET_TAC[];
          DISJ1_TAC THEN ASM_REWRITE_TAC[]]];
    EXPAND_TAC "Z" THEN MATCH_MP_TAC CLOSED_IN_DIFF_OPEN THEN
    MATCH_MP_TAC OPEN_UNIONS THEN REWRITE_TAC[FORALL_IN_GSPEC; OPEN_INTERIOR];
    MATCH_MP_TAC CONTINUOUS_ON_EQ THEN
    EXISTS_TAC `commloop i o wall G theta theta0 n w` THEN CONJ_TAC THENL
     [X_GEN_TAC `p:real^3` THEN EXPAND_TAC "Z" THEN
      REWRITE_TAC[IN_DIFF; UNIONS_GSPEC; IN_ELIM_THM; o_THM] THEN
      STRIP_TAC THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC WALL_ON_Z THEN
      MAP_EVERY EXISTS_TAC [`A:real^3->bool`; `P:bool list->real^3->bool`;
        `C:bool list->real^3->bool`; `L:bool list->real^3->bool`;
        `D:bool list->real^3->bool`; `a:bool list->real^3->complex`;
        `gamma:complex->real^3`] THEN
      ASM_MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `Z SUBSET stageYbar A P C G n` ASSUME_TAC THENL
     [MP_TAC(SPECL [`A:real^3->bool`; `P:bool list->real^3->bool`;
                    `C:bool list->real^3->bool`; `G:bool list->real^3->bool`;
                    `L:bool list->real^3->bool`; `D:bool list->real^3->bool`;
                    `a:bool list->real^3->complex`;
                    `theta:bool list->bool->real^3->complex`;
                    `theta0:real^3->complex`; `gamma:complex->real^3`;
                    `n:num`; `w:bool list`] LEMMA_3_5_D) THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
      EXISTS_TAC `stageYbar A P C G n` THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `circle` THEN
      REWRITE_TAC[CONJUNCT1 LEMMA_1_7_A; SUBSET; FORALL_IN_IMAGE] THEN
      REPEAT STRIP_TAC THEN MATCH_MP_TAC DEFINITION_3_6_CIRCLE THEN
      MAP_EVERY EXISTS_TAC [`A:real^3->bool`; `P:bool list->real^3->bool`;
        `C:bool list->real^3->bool`; `L:bool list->real^3->bool`;
        `D:bool list->real^3->bool`; `a:bool list->real^3->complex`;
        `gamma:complex->real^3`] THEN
      ASM SET_TAC[]];
    REWRITE_TAC[FORALL_IN_GSPEC] THEN X_GEN_TAC `u:bool list` THEN
    DISCH_TAC THEN
    USE_THEN "nbX" (fun th -> REWRITE_TAC[MATCH_MP th
      (ASSUME `LENGTH(u:bool list) = n - 1`)]) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC CLOSED_IN_CLOSED_INTER THEN
      MATCH_MP_TAC COMPACT_IMP_CLOSED THEN
      USE_THEN "sys" (fun th -> REWRITE_TAC[el 2 (CONJUNCTS(MATCH_MP
        SYSTEM_COMPACT th))]);
      ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_ON_EQ THEN
    EXISTS_TAC `\p:real^3. if w = u then
      (theta:bool list->bool->real^3->complex) u i p else Cx(&1)` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[IN_INTER] THEN REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
      REWRITE_TAC[] THEN MATCH_MP_TAC WALL_IN_GAP THEN
      MAP_EVERY EXISTS_TAC [`A:real^3->bool`; `P:bool list->real^3->bool`;
        `C:bool list->real^3->bool`; `L:bool list->real^3->bool`;
        `D:bool list->real^3->bool`; `a:bool list->real^3->complex`;
        `gamma:complex->real^3`] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_CASES_TAC `w:bool list = u` THEN
    ASM_REWRITE_TAC[CONTINUOUS_ON_CONST; ETA_AX] THEN
    MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `nb P G u` THEN
    USE_THEN "h3c" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "nbX" (fun th -> REWRITE_TAC[MATCH_MP th
      (ASSUME `LENGTH(u:bool list) = n - 1`)]) THEN
    REWRITE_TAC[SUBSET_REFL]]);;

let LEMMA_3_7_B = prove
 (`!A P C G L D a theta theta0 gamma n p v v'.
        hooked A P C G L D a theta theta0 gamma /\
        1 <= n /\ p IN stageYbar A P C G n /\
        LENGTH v = n - 1 /\ LENGTH v' = n - 1 /\ ~(v = v')
        ==> wall G theta theta0 n v p = Cx(&1) \/
            wall G theta theta0 n v' p = Cx(&1)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[TAUT `a /\ b /\ c ==> d <=> a ==> b ==> c ==> d`] THEN
  DISCH_TAC THEN MAP_EVERY (fun t -> SPEC_TAC(t,t))
   [`v':bool list`; `v:bool list`; `p:real^3`; `n:num`] THEN
  MATCH_MP_TAC num_INDUCTION THEN REWRITE_TAC[ARITH] THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN ASM_CASES_TAC `n = 0` THENL
   [ASM_REWRITE_TAC[ARITH; LENGTH_EQ_NIL] THEN MESON_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_forall o concl)) THEN
  ASM_SIMP_TAC[ARITH_RULE `~(n = 0) ==> 1 <= n`] THEN DISCH_TAC THEN
  REWRITE_TAC[ARITH_RULE `SUC n - 1 = n`; ADD1] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `1 <= n` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`v:bool list`; `n - 1`] LENGTH_SUC_APPEND) THEN
  MP_TAC(SPECL [`v':bool list`; `n - 1`] LENGTH_SUC_APPEND) THEN
  ASM_SIMP_TAC[ARITH_RULE `1 <= n ==> n - 1 + 1 = n`] THEN
  DISCH_THEN(X_CHOOSE_THEN `w':bool list` (X_CHOOSE_THEN `i':bool`
    STRIP_ASSUME_TAC)) THEN
  DISCH_THEN(X_CHOOSE_THEN `w:bool list` (X_CHOOSE_THEN `i:bool`
    STRIP_ASSUME_TAC)) THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && is_var(lhs(concl th)) &&
    (fst(dest_var(lhs(concl th))) = "v" ||
     fst(dest_var(lhs(concl th))) = "v'"))))  THEN
  FIRST_ASSUM(MP_TAC o REWRITE_RULE[hooked] o check (has_head "hooked")) THEN
  DISCH_THEN(LABEL_CONJUNCTS HOOKED_NAMES) THEN
  ASM_CASES_TAC `?u. LENGTH u = n - 1 /\
                     (p:real^3) IN interior((G:bool list->real^3->bool) u)`
  THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `u:bool list` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `(p:real^3) IN G(u:bool list)` ASSUME_TAC THENL
     [MP_TAC(ISPEC `(G:bool list->real^3->bool) u` INTERIOR_SUBSET) THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(SPECL [`A:real^3->bool`; `P:bool list->real^3->bool`;
                  `C:bool list->real^3->bool`; `G:bool list->real^3->bool`;
                  `L:bool list->real^3->bool`; `D:bool list->real^3->bool`;
                  `a:bool list->real^3->complex`;
                  `theta:bool list->bool->real^3->complex`;
                  `theta0:real^3->complex`; `gamma:complex->real^3`;
                  `n:num`; `u:bool list`] LEMMA_3_5_C) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `(p:real^3) IN nb P G u` ASSUME_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[IN_INTER];
      ALL_TAC] THEN
    MP_TAC(SPECL [`A:real^3->bool`; `P:bool list->real^3->bool`;
                  `C:bool list->real^3->bool`; `G:bool list->real^3->bool`;
                  `L:bool list->real^3->bool`; `D:bool list->real^3->bool`;
                  `a:bool list->real^3->complex`;
                  `theta:bool list->bool->real^3->complex`;
                  `theta0:real^3->complex`; `gamma:complex->real^3`;
                  `n:num`; `u:bool list`] WALL_IN_GAP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[] THEN
    ASM_CASES_TAC `w:bool list = u` THEN ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `w':bool list = u` THEN ASM_REWRITE_TAC[] THEN
SUBGOAL_THEN `i' = ~i` SUBST1_TAC THENL
       [UNDISCH_TAC `~(APPEND w [i:bool] = APPEND w' [i'])` THEN
        ASM_REWRITE_TAC[] THEN
        BOOL_CASES_TAC `i:bool` THEN BOOL_CASES_TAC `i':bool` THEN
        REWRITE_TAC[];
        ALL_TAC] THEN
    USE_THEN "h3w" (MP_TAC o SPECL [`u:bool list`; `p:real^3`]) THEN
    REWRITE_TAC[ASSUME `(p:real^3) IN nb P G u`; wedge; IN_ELIM_PAIR_THM] THEN
    BOOL_CASES_TAC `i:bool` THEN REWRITE_TAC[] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(ASSUME_TAC o REWRITE_RULE[NOT_EXISTS_THM;
    TAUT `~(a /\ b) <=> a ==> ~b`]) THEN
  MP_TAC(SPECL [`A:real^3->bool`; `P:bool list->real^3->bool`;
                `C:bool list->real^3->bool`; `G:bool list->real^3->bool`;
                `L:bool list->real^3->bool`; `D:bool list->real^3->bool`;
                `a:bool list->real^3->complex`;
                `theta:bool list->bool->real^3->complex`;
                `theta0:real^3->complex`; `gamma:complex->real^3`]
    WALL_ON_Z) THEN
  DISCH_THEN(fun th ->
    MP_TAC(SPECL [`n:num`; `w:bool list`; `i:bool`; `p:real^3`] th) THEN
    MP_TAC(SPECL [`n:num`; `w':bool list`; `i':bool`; `p:real^3`] th)) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
  SUBGOAL_THEN `(p:real^3) IN stageYbar A P C G n` ASSUME_TAC THENL
   [MP_TAC(SPECL [`A:real^3->bool`; `P:bool list->real^3->bool`;
                  `C:bool list->real^3->bool`; `G:bool list->real^3->bool`;
                  `L:bool list->real^3->bool`; `D:bool list->real^3->bool`;
                  `a:bool list->real^3->complex`;
                  `theta:bool list->bool->real^3->complex`;
                  `theta0:real^3->complex`; `gamma:complex->real^3`;
                  `n:num`; `w:bool list`] LEMMA_3_5_D) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    REWRITE_TAC[SUBSET; IN_DIFF; UNIONS_GSPEC; IN_ELIM_THM] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(CONJUNCT2(CONJUNCT2 LEMMA_1_7_A)) THEN DISCH_TAC THEN
  ASM_CASES_TAC `w':bool list = w` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    SUBGOAL_THEN `i' = ~i` SUBST1_TAC THENL
     [UNDISCH_TAC `~(APPEND w [i:bool] = APPEND w [i'])` THEN
      BOOL_CASES_TAC `i:bool` THEN BOOL_CASES_TAC `i':bool` THEN
      REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(SPECL [`A:real^3->bool`; `P:bool list->real^3->bool`;
                  `C:bool list->real^3->bool`; `G:bool list->real^3->bool`;
                  `L:bool list->real^3->bool`; `D:bool list->real^3->bool`;
                  `a:bool list->real^3->complex`;
                  `theta:bool list->bool->real^3->complex`;
                  `theta0:real^3->complex`; `gamma:complex->real^3`;
                  `n:num`; `w:bool list`; `p:real^3`]
      DEFINITION_3_6_CIRCLE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    MP_TAC(SPEC `wall G theta theta0 n w p` (CONJUNCT1(CONJUNCT2
      LEMMA_1_7_A))) THEN
    ASM_REWRITE_TAC[wedge; IN_ELIM_PAIR_THM] THEN
    BOOL_CASES_TAC `i:bool` THEN REWRITE_TAC[] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM(MP_TAC o SPECL [`p:real^3`; `w:bool list`; `w':bool list`]
      o check (fun th -> is_forall(concl th) && has_const "wall" th &&
                         not(has_const "commloop" th) &&
                         not(has_const "theta" th))) THEN
    REWRITE_TAC[ASSUME `(p:real^3) IN stageYbar A P C G n`;
                ASSUME `LENGTH(w:bool list) = n - 1`;
                ASSUME `LENGTH(w':bool list) = n - 1`] THEN
    ANTS_TAC THENL [ASM_MESON_TAC[]; STRIP_TAC THEN ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* Definition 3.8: kap u n v is kappa^n_v.                                   *)
(* ------------------------------------------------------------------------- *)

let kap = define
  `(kap (u:complex->complex) 0 v = u) /\
   (kap u (SUC n) v =
    if n = 0 then u else commloop (LAST v) o kap u n (BUTLAST v))`;;

let LENGTH_BUTLAST1 = prove
 (`!v:A list. ~(v = []) ==> LENGTH(BUTLAST v) = LENGTH v - 1`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(fun th -> GEN_REWRITE_TAC (RAND_CONV o LAND_CONV o RAND_CONV)
    [GSYM(MATCH_MP APPEND_BUTLAST_LAST th)]) THEN
  REWRITE_TAC[LENGTH_APPEND; LENGTH] THEN ARITH_TAC);;

let DEFINITION_3_8 = prove
 (`(!u. kap u 1 [] = u) /\
   (!u n w i. 1 <= n /\ LENGTH w = n - 1
              ==> kap u (n + 1) (APPEND w [i]) = commloop i o kap u n w) /\
   (!u n v. u continuous_on circle /\ IMAGE u circle SUBSET circle /\
            1 <= n /\ LENGTH v = n - 1
            ==> kap u n v continuous_on circle /\
                IMAGE (kap u n v) circle SUBSET circle)`,
  SUBGOAL_THEN
   `!u n w i. 1 <= n ==> kap u (n + 1) (APPEND w [i]) = commloop i o kap u n w`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM ADD1; kap] THEN
    ASM_SIMP_TAC[ARITH_RULE `1 <= n ==> ~(n = 0)`; BUTLAST_APPEND1];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[ONE; kap];
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[TAUT `a /\ b /\ c /\ d ==> e <=> a /\ b ==> c ==> d ==> e`] THEN
  STRIP_TAC THEN SPEC_TAC(`v:bool list`,`v:bool list`) THEN
  SPEC_TAC(`n:num`,`n:num`) THEN
  MATCH_MP_TAC num_INDUCTION THEN REWRITE_TAC[ARITH] THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN X_GEN_TAC `v:bool list` THEN
  ASM_CASES_TAC `n = 0` THENL
   [ASM_REWRITE_TAC[kap; ARITH]; ALL_TAC] THEN
  ASM_REWRITE_TAC[kap] THEN
  REWRITE_TAC[ARITH_RULE `SUC n - 1 = n`] THEN REPEAT DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `BUTLAST v:bool list`) THEN
  ASM_SIMP_TAC[ARITH_RULE `~(n = 0) ==> 1 <= n`] THEN
  ANTS_TAC THENL
   [MP_TAC(ISPEC `v:bool list` LENGTH_BUTLAST1) THEN
    ASM_SIMP_TAC[GSYM LENGTH_EQ_NIL];
    ALL_TAC] THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `circle` THEN
    ASM_REWRITE_TAC[CONJUNCT1 LEMMA_1_7_A];
    REWRITE_TAC[IMAGE_o] THEN
    MATCH_MP_TAC SUBSET_TRANS THEN
    EXISTS_TAC `IMAGE (commloop (LAST v)) circle` THEN
    ASM_SIMP_TAC[IMAGE_SUBSET] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    REWRITE_TAC[COMMLOOP_CIRCLE]]);;

(* ------------------------------------------------------------------------- *)
(* Lemma 3.9: peeling all levels.                                            *)
(* ------------------------------------------------------------------------- *)

let HOMOTOPIC_IN_COMPOSE = prove
 (`!X f g (u:complex->complex).
        homotopic_in X (f:complex->real^N) g /\
        u continuous_on circle /\ IMAGE u circle SUBSET circle
        ==> homotopic_in X (f o u) (g o u)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[homotopic_in] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `h:real^(1,2)finite_sum->real^N`
    STRIP_ASSUME_TAC) STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `(h:real^(1,2)finite_sum->real^N) o
              (\x. pastecart (fstcart x)
                         ((u:complex->complex)(sndcart x)))` THEN
  SUBGOAL_THEN
   `IMAGE (\x. pastecart (fstcart x) ((u:complex->complex)(sndcart x)))
          (interval[vec 0:real^1,vec 1] PCROSS circle) SUBSET
    interval[vec 0:real^1,vec 1] PCROSS circle`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; FORALL_IN_PCROSS;
                FSTCART_PASTECART; SNDCART_PASTECART;
                PASTECART_IN_PCROSS] THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_ON_PASTECART THEN
      SIMP_TAC[LINEAR_CONTINUOUS_ON; LINEAR_FSTCART] THEN
      GEN_REWRITE_TAC LAND_CONV [GSYM o_DEF] THEN
      MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN
      SIMP_TAC[LINEAR_CONTINUOUS_ON; LINEAR_SNDCART] THEN
      MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `circle` THEN
      ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; FORALL_IN_PCROSS;
                      SNDCART_PASTECART] THEN
      SIMP_TAC[];
      MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
      EXISTS_TAC `interval[vec 0:real^1,vec 1] PCROSS circle` THEN
      ASM_REWRITE_TAC[]];
    REWRITE_TAC[IMAGE_o] THEN ASM SET_TAC[];
    ASM_SIMP_TAC[o_THM; FSTCART_PASTECART; SNDCART_PASTECART; IN_IMAGE] THEN
    ASM SET_TAC[];
    ASM_SIMP_TAC[o_THM; FSTCART_PASTECART; SNDCART_PASTECART] THEN
    ASM SET_TAC[]]);;

let APPEND1_INJ = prove
 (`!w w' (i:A) j. APPEND w [i] = APPEND w' [j] <=> w = w' /\ i = j`,
  REPEAT GEN_TAC THEN EQ_TAC THEN SIMP_TAC[] THEN
  DISCH_THEN(fun th -> MP_TAC(AP_TERM `BUTLAST:A list->A list` th) THEN
                       MP_TAC(AP_TERM `LAST:A list->A` th)) THEN
  REWRITE_TAC[BUTLAST_APPEND1] THEN SIMP_TAC[]);;

let LEMMA_3_9_IND = prove
 (`!u. u continuous_on circle /\ IMAGE u circle SUBSET circle
       ==> !n. 1 <= n
               ==> !r H.
                     r IN classR /\
                     (!v. LENGTH v = n - 1
                          ==> H v continuous_on disk /\
                              IMAGE (H v) disk SUBSET circle) /\
                     (!x v v'. x IN disk /\ LENGTH v = n - 1 /\
                               LENGTH v' = n - 1 /\ ~(v = v')
                               ==> H v x = Cx(&1) \/ H v' x = Cx(&1)) /\
                     (!v z. LENGTH v = n - 1 /\ z IN circle
                            ==> H v z = r(kap u n v z))
                     ==> nullhomotopic_in circle u`,
  GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC num_INDUCTION THEN REWRITE_TAC[ARITH] THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN ASM_CASES_TAC `n = 0` THENL
   [ASM_REWRITE_TAC[ARITH; LENGTH_EQ_NIL] THEN
    REPEAT GEN_TAC THEN
    REWRITE_TAC[FORALL_UNWIND_THM2; CONJUNCT1 DEFINITION_3_8] THEN
    STRIP_TAC THEN
    MATCH_MP_TAC LEMMA_1_2_E THEN
    EXISTS_TAC `(r:complex->complex) o (u:complex->complex)` THEN
    CONJ_TAC THENL
     [SUBGOAL_THEN `u = (\z:complex. z) o (u:complex->complex)`
      (fun th -> GEN_REWRITE_TAC (RAND_CONV) [th]) THENL
       [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC HOMOTOPIC_IN_COMPOSE THEN ASM_SIMP_TAC[LEMMA_1_4_C];
      REWRITE_TAC[nullhomotopic_in] THEN
      EXISTS_TAC `(H:bool list->complex->complex) []` THEN
      ASM_SIMP_TAC[o_THM; CONJUNCT1 DEFINITION_3_8]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_SIMP_TAC[ARITH_RULE `~(n = 0) ==> 1 <= n`] THEN DISCH_TAC THEN
  REWRITE_TAC[ARITH_RULE `SUC n - 1 = n`; ADD1] THEN
  DISCH_THEN(K ALL_TAC) THEN
  MAP_EVERY X_GEN_TAC [`r:complex->complex`; `H:bool list->complex->complex`]
  THEN STRIP_TAC THEN
  SUBGOAL_THEN `1 <= n` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP LEMMA_1_8) THEN
  DISCH_THEN(X_CHOOSE_THEN `r':complex->complex` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
   `!w. ?H'. LENGTH w = n - 1
             ==> H' continuous_on disk /\
                 IMAGE H' disk SUBSET circle /\
                 (!z. z IN circle ==> H' z = r'(kap u n w z)) /\
                 (!x. x IN disk /\
                      (H:bool list->complex->complex) (APPEND w [F]) x =
                      Cx(&1) /\
                      H (APPEND w [T]) x = Cx(&1)
                      ==> H' x = Cx(&1))`
  MP_TAC THENL
   [X_GEN_TAC `w:bool list` THEN REWRITE_TAC[RIGHT_EXISTS_IMP_THM] THEN
      DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL
       [`\i. (H:bool list->complex->complex) (APPEND w [i])`;
        `kap u n w`] o check (fun th -> is_forall(concl th) &&
          has_const "commr" th)) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      MP_TAC(SPECL [`u:complex->complex`; `n:num`; `w:bool list`]
        (CONJUNCT2(CONJUNCT2 DEFINITION_3_8))) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `!i. LENGTH(APPEND w [i:bool]) = n` ASSUME_TAC THENL
       [REWRITE_TAC[LENGTH_APPEND; LENGTH] THEN ASM_ARITH_TAC; ALL_TAC] THEN
      REPEAT CONJ_TAC THENL
       [ASM_MESON_TAC[];
        ASM_MESON_TAC[];
        REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[APPEND1_INJ];
        REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
        ASM_SIMP_TAC[CONJUNCT1(CONJUNCT2 DEFINITION_3_8); o_THM; commr]];
    ALL_TAC] THEN
  REWRITE_TAC[SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_TAC `H':bool list->complex->complex`) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`r':complex->complex`;
    `H':bool list->complex->complex`] o check (fun th ->
      is_forall(concl th) && has_const "nullhomotopic_in" th)) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`x:complex`; `w:bool list`; `w':bool list`] THEN
  STRIP_TAC THEN
  ASM_CASES_TAC `(H':bool list->complex->complex) w x = Cx(&1)` THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(fun th ->
    if is_forall(concl th) &&
       can (find_term ((=) `H':bool list->complex->complex`)) (concl th)
    then MP_TAC(SPEC `w:bool list` th) THEN MP_TAC(SPEC `w':bool list` th)
    else failwith "no") THEN
  REWRITE_TAC[ASSUME `LENGTH(w:bool list) = n - 1`;
              ASSUME `LENGTH(w':bool list) = n - 1`] THEN
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
    is_forall(concl th) &&
    can (find_term ((=) `(H':bool list->complex->complex) w'`)) (concl th) &&
    has_const "disk" th)) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!v:bool list. LENGTH v = n - 1 ==> !k. LENGTH(APPEND v [k]) = n`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[LENGTH_APPEND; LENGTH] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:complex` o check (fun th ->
    is_forall(concl th) &&
    can (find_term ((=) `(H':bool list->complex->complex) w`)) (concl th) &&
    has_const "disk" th)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  CONJ_TAC THEN
  FIRST_X_ASSUM(fun th ->
    if is_forall(concl th) && has_const "\\/" th && has_const "disk" th
    then MP_TAC(SPECL [`x:complex`; `APPEND w' [F]`; `APPEND w [F]`] th) THEN
         MP_TAC(SPECL [`x:complex`; `APPEND w' [F]`; `APPEND w [T]`] th) THEN
         MP_TAC(SPECL [`x:complex`; `APPEND w' [T]`; `APPEND w [F]`] th) THEN
         MP_TAC(SPECL [`x:complex`; `APPEND w' [T]`; `APPEND w [T]`] th)
    else failwith "no") THEN
  ASM_SIMP_TAC[APPEND1_INJ] THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_neg o concl))) THEN
  CONV_TAC TAUT);;

let LEMMA_3_9 = prove
 (`!u n r H.
        u continuous_on circle /\ IMAGE u circle SUBSET circle /\
        1 <= n /\ r IN classR /\
        (!v. LENGTH v = n - 1
             ==> H v continuous_on disk /\ IMAGE (H v) disk SUBSET circle) /\
        (!x v v'. x IN disk /\ LENGTH v = n - 1 /\ LENGTH v' = n - 1 /\
                  ~(v = v')
                  ==> H v x = Cx(&1) \/ H v' x = Cx(&1)) /\
        (!v z. LENGTH v = n - 1 /\ z IN circle ==> H v z = r(kap u n v z))
        ==> nullhomotopic_in circle u`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `u:complex->complex` LEMMA_3_9_IND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `n:num`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  EXISTS_TAC `r:complex->complex` THEN
  EXISTS_TAC `H:bool list->complex->complex` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Theorem 3.10: the loop.                                                   *)
(* ------------------------------------------------------------------------- *)

let STAGE_ONE = prove
 (`!A P G. stageSigma A P G 1 = A UNION G [] /\
           stageY A P G 1 = (:real^3) DIFF (A UNION G [])`,
  REWRITE_TAC[stageY; stageSigma; stageS; ARITH_RULE `1 - 1 = 0`;
              LENGTH_EQ_NIL; ARITH_RULE `~(1 <= n /\ n < 1)`;
              SET_RULE `{(f:A->B) x | x = a} = {f a}`;
              SET_RULE `{(f:A->B) x | x | F} = {}`; UNIONS_0; UNIONS_1;
              UNION_EMPTY]);;

let WALL_ON_GAMMA = prove
 (`!A P C G L D a theta theta0 gamma m v z.
        hooked A P C G L D a theta theta0 gamma /\
        1 <= m /\ LENGTH v = m - 1 /\ z IN circle
        ==> wall G theta theta0 m v (gamma z) =
            kap (theta0 o gamma) m v z`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[TAUT `a /\ b /\ c /\ d ==> e <=> a /\ d ==> b ==> c ==> e`] THEN
  STRIP_TAC THEN SPEC_TAC(`v:bool list`,`v:bool list`) THEN
  SPEC_TAC(`m:num`,`m:num`) THEN
  MATCH_MP_TAC num_INDUCTION THEN REWRITE_TAC[ARITH] THEN
  X_GEN_TAC `m:num` THEN DISCH_TAC THEN X_GEN_TAC `v:bool list` THEN
  ASM_CASES_TAC `m = 0` THENL
   [ASM_REWRITE_TAC[ARITH; LENGTH_EQ_NIL] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[CONJUNCT1 DEFINITION_3_6; CONJUNCT1 DEFINITION_3_8; o_THM];
    ALL_TAC] THEN
  REWRITE_TAC[ARITH_RULE `SUC m - 1 = m`] THEN DISCH_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`v:bool list`; `m - 1`] LENGTH_SUC_APPEND) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:bool list` (X_CHOOSE_THEN `i:bool`
    STRIP_ASSUME_TAC)) THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  SUBGOAL_THEN `1 <= m` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[ADD1] THEN
  SUBGOAL_THEN `(gamma:complex->real^3) z IN stageY A P G 1` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o el 14 o CONJUNCTS o REWRITE_RULE[hooked] o
      check (has_head "hooked")) THEN
    REWRITE_TAC[loop_in; STAGE_ONE] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`A:real^3->bool`; `P:bool list->real^3->bool`;
                `C:bool list->real^3->bool`; `G:bool list->real^3->bool`;
                `L:bool list->real^3->bool`; `D:bool list->real^3->bool`;
                `a:bool list->real^3->complex`;
                `theta:bool list->bool->real^3->complex`;
                `theta0:real^3->complex`; `gamma:complex->real^3`;
                `m:num`; `w:bool list`; `i:bool`;
                `(gamma:complex->real^3) z`] LEMMA_3_7_D) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[CONJUNCT1(CONJUNCT2 DEFINITION_3_8); o_THM] THEN
  AP_TERM_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `w:bool list` o
    check (is_forall o concl)) THEN
  ASM_SIMP_TAC[ARITH_RULE `~(m = 0) ==> 1 <= m`]);;

let THEOREM_3_10 = prove
 (`!A P C G L D a theta theta0 gamma.
        hooked A P C G L D a theta theta0 gamma
        ==> ~nullhomotopic_in ((:real^3) DIFF sysphere A P) gamma`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o REWRITE_RULE[hooked] o check (has_head "hooked")) THEN
  DISCH_THEN(LABEL_CONJUNCTS HOOKED_NAMES) THEN
  REWRITE_TAC[nullhomotopic_in; NOT_EXISTS_THM] THEN
  X_GEN_TAC `Gam:complex->real^3` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`stageSigma A P G`; `IMAGE (Gam:complex->real^3) disk`]
    LEMMA_1_2_D) THEN
  ANTS_TAC THENL
   [MP_TAC(SPECL [`A:real^3->bool`; `P:bool list->real^3->bool`;
                  `C:bool list->real^3->bool`; `G:bool list->real^3->bool`]
      LEMMA_3_2_B) THEN
    USE_THEN "sys" (fun th -> REWRITE_TAC[th]) THEN
    SIMP_TAC[GSYM ADD1] THEN DISCH_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC COMPACT_CONTINUOUS_IMAGE THEN
      ASM_REWRITE_TAC[disk; COMPACT_CBALL];
      USE_THEN "sys" (fun th ->
        REWRITE_TAC[CONJUNCT2(MATCH_MP LEMMA_3_2_D th)]) THEN
      UNDISCH_TAC `IMAGE (Gam:complex->real^3) disk SUBSET
                   (:real^3) DIFF sysphere A P` THEN
      SET_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `!x. x IN disk ==> (Gam:complex->real^3) x IN
                                  stageYbar A P C G n`
  ASSUME_TAC THENL
   [REWRITE_TAC[stageYbar; stageY] THEN
    UNDISCH_TAC `IMAGE (Gam:complex->real^3) disk INTER
                 stageSigma A P G n = {}` THEN SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`(theta0:real^3->complex) o (gamma:complex->real^3)`;
                `n:num`; `\z:complex. z`;
                `\v x. wall G theta theta0 n v ((Gam:complex->real^3) x)`]
    LEMMA_3_9) THEN
  REWRITE_TAC[LEMMA_1_4_A] THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `!z. z IN circle ==> (gamma:complex->real^3) z IN
                     (:real^3) DIFF ((A:real^3->bool) UNION
                                     interior((G:bool list->real^3->bool) []))`
  ASSUME_TAC THENL
   [USE_THEN "h7l" MP_TAC THEN REWRITE_TAC[loop_in] THEN
    MP_TAC(ISPEC `(G:bool list->real^3->bool) []` INTERIOR_SUBSET) THEN
    SET_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
       [USE_THEN "h7l" (fun th -> REWRITE_TAC[REWRITE_RULE[loop_in] th]);
        MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
        EXISTS_TAC `(:real^3) DIFF
                    ((A:real^3->bool) UNION
                     interior((G:bool list->real^3->bool) []))` THEN
        USE_THEN "h6c" (fun th -> REWRITE_TAC[th]) THEN
        REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[]];
    REWRITE_TAC[IMAGE_o] THEN USE_THEN "t0T" MP_TAC THEN
    MATCH_MP_TAC(SET_RULE
     `(s:A->bool) SUBSET t
      ==> IMAGE (f:A->B) t SUBSET u ==> IMAGE f s SUBSET u`) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
    X_GEN_TAC `v:bool list` THEN DISCH_TAC THEN CONJ_TAC THENL
       [GEN_REWRITE_TAC LAND_CONV [GSYM o_DEF] THEN
        MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
        EXISTS_TAC `stageYbar A P C G n` THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC LEMMA_3_7_A THEN
          MAP_EVERY EXISTS_TAC [`L:bool list->real^3->bool`;
            `D:bool list->real^3->bool`; `a:bool list->real^3->complex`;
            `gamma:complex->real^3`] THEN ASM_REWRITE_TAC[];
          REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[]];
        REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN REPEAT STRIP_TAC THEN
        MATCH_MP_TAC DEFINITION_3_6_CIRCLE THEN
        MAP_EVERY EXISTS_TAC [`A:real^3->bool`; `P:bool list->real^3->bool`;
          `C:bool list->real^3->bool`; `L:bool list->real^3->bool`;
          `D:bool list->real^3->bool`; `a:bool list->real^3->complex`;
          `gamma:complex->real^3`] THEN ASM_SIMP_TAC[]];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC LEMMA_3_7_B THEN
      MAP_EVERY EXISTS_TAC [`A:real^3->bool`; `P:bool list->real^3->bool`;
        `C:bool list->real^3->bool`; `L:bool list->real^3->bool`;
        `D:bool list->real^3->bool`; `a:bool list->real^3->complex`;
        `gamma:complex->real^3`] THEN ASM_SIMP_TAC[];
    REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `(Gam:complex->real^3) z = gamma z` SUBST1_TAC THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC WALL_ON_GAMMA THEN
      MAP_EVERY EXISTS_TAC [`A:real^3->bool`; `P:bool list->real^3->bool`;
        `C:bool list->real^3->bool`; `L:bool list->real^3->bool`;
        `D:bool list->real^3->bool`; `a:bool list->real^3->complex`] THEN
      ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Theorem 3.11 (B).                                                         *)
(* ------------------------------------------------------------------------- *)

let THEOREM_3_11 = prove
 (`!A P C G L D a theta theta0 gamma.
        hooked A P C G L D a theta theta0 gamma /\
        ~(IMAGE gamma circle INTER outside(A UNION G []) = {})
        ==> ~simply_connected(outside(sysphere A P))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP THEOREM_3_10) THEN
  FIRST_ASSUM(MP_TAC o REWRITE_RULE[hooked] o check (has_head "hooked")) THEN
  DISCH_THEN(LABEL_CONJUNCTS HOOKED_NAMES) THEN
  REWRITE_TAC[CONTRAPOS_THM] THEN DISCH_TAC THEN
  SUBGOAL_THEN `connected(IMAGE (gamma:complex->real^3) circle)` ASSUME_TAC
  THENL
   [MATCH_MP_TAC CONNECTED_CONTINUOUS_IMAGE THEN
    USE_THEN "h7l" (fun th -> REWRITE_TAC[REWRITE_RULE[loop_in] th]) THEN
    REWRITE_TAC[circle] THEN MATCH_MP_TAC CONNECTED_SPHERE THEN
    REWRITE_TAC[DIMINDEX_2; LE_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (gamma:complex->real^3) circle SUBSET
                outside((A:real^3->bool) UNION (G:bool list->real^3->bool) [])`
  ASSUME_TAC THENL
   [UNDISCH_TAC `~(IMAGE (gamma:complex->real^3) circle INTER
                   outside((A:real^3->bool) UNION
                           (G:bool list->real^3->bool) []) = {})` THEN
    REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_INTER] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:real^3` STRIP_ASSUME_TAC) THEN
    REWRITE_TAC[SUBSET] THEN X_GEN_TAC `y:real^3` THEN DISCH_TAC THEN
    USE_THEN "h7l" (MP_TAC o CONJUNCT2 o REWRITE_RULE[loop_in]) THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`(:real^3) DIFF ((A:real^3->bool) UNION
                                    (G:bool list->real^3->bool) [])`;
                   `IMAGE (gamma:complex->real^3) circle`; `x:real^3`]
      CONNECTED_COMPONENT_MAXIMAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`(:real^3) DIFF ((A:real^3->bool) UNION
                                    (G:bool list->real^3->bool) [])`;
                   `x:real^3`; `y:real^3`]
      CONNECTED_COMPONENT_EQ) THEN
    ANTS_TAC THENL [ASM SET_TAC[]; DISCH_TAC] THEN
    UNDISCH_TAC `(x:real^3) IN outside((A:real^3->bool) UNION
                                       (G:bool list->real^3->bool) [])` THEN
    REWRITE_TAC[outside; IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `outside((A:real^3->bool) UNION (G:bool list->real^3->bool) [])
                SUBSET outside(sysphere A P)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC OUTSIDE_MONO THEN
    USE_THEN "sys" (MP_TAC o SPEC `1` o CONJUNCT1 o MATCH_MP LEMMA_3_2_D) THEN
    REWRITE_TAC[STAGE_ONE; LE_REFL];
    ALL_TAC] THEN
  MP_TAC(ISPEC `outside(sysphere A P)` DEFINITION_1_1_D) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
    EXISTS_TAC `(gamma:complex->real^3) (Cx(&1))` THEN
    MP_TAC ONE_IN_CIRCLE THEN ASM SET_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `gamma:complex->real^3` o CONJUNCT2) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[loop_in] THEN
    USE_THEN "h7l" (fun th -> REWRITE_TAC[REWRITE_RULE[loop_in] th]) THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[nullhomotopic_in] THEN MATCH_MP_TAC MONO_EXISTS THEN
  GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPEC `sysphere A P` OUTSIDE_NO_OVERLAP) THEN ASM SET_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Theorem 3.12 (C).                                                         *)
(* ------------------------------------------------------------------------- *)

let CONT_INV_NORM = prove
 (`!s. (!x:real^3. x IN s ==> ~(x = vec 0))
       ==> (\x. lift(inv(norm x))) continuous_on s`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`norm:real^3->real`; `s:real^3->bool`] CONTINUOUS_ON_INV) THEN
  ASM_SIMP_TAC[CONTINUOUS_ON_LIFT_NORM; NORM_EQ_0; o_DEF]);;

let OUTER_SIMPLY_CONNECTED = prove
 (`simply_connected {x:real^3 | &1 < norm x}`,
  MATCH_MP_TAC(ISPECL [`{x:real^3 | &1 < norm x}`; `(:real^3) DIFF {vec 0}`]
    LEMMA_1_2_G_HOMEOMORPHIC) THEN
  REWRITE_TAC[LEMMA_1_2_G_PUNCTURED; homeomorphic] THEN
  MAP_EVERY EXISTS_TAC
   [`\x:real^3. x - inv(norm x) % x`; `\y:real^3. y + inv(norm y) % y`] THEN
  SUBGOAL_THEN
   `(!x:real^3. x - inv(norm x) % x = (&1 - inv(norm x)) % x) /\
    (!y:real^3. y + inv(norm y) % y = (&1 + inv(norm y)) % y)`
  (fun th -> REWRITE_TAC[th]) THENL
   [CONJ_TAC THEN GEN_TAC THEN VECTOR_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x:real^3. &1 < norm x
                ==> norm((&1 - inv(norm x)) % x) = norm x - &1) /\
    (!y:real^3. ~(y = vec 0)
                ==> norm((&1 + inv(norm y)) % y) = norm y + &1)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[NORM_MUL] THEN CONJ_TAC THEN GEN_TAC THENL
     [DISCH_TAC THEN
      SUBGOAL_THEN `&0 < inv(norm(x:real^3)) /\ inv(norm x) < &1`
      STRIP_ASSUME_TAC THENL
       [CONJ_TAC THENL
         [MATCH_MP_TAC REAL_LT_INV THEN ASM_REAL_ARITH_TAC;
          MATCH_MP_TAC REAL_INV_LT_1 THEN ASM_REWRITE_TAC[]];
        ALL_TAC] THEN
      ASM_SIMP_TAC[REAL_ARITH `i < &1 ==> abs(&1 - i) = &1 - i`] THEN
      UNDISCH_TAC `&1 < norm(x:real^3)` THEN CONV_TAC REAL_FIELD;
      REWRITE_TAC[GSYM NORM_POS_LT] THEN DISCH_TAC THEN
      SUBGOAL_THEN `&0 < inv(norm(y:real^3))` ASSUME_TAC THENL
       [MATCH_MP_TAC REAL_LT_INV THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[REAL_ARITH `&0 < i ==> abs(&1 + i) = &1 + i`] THEN
      UNDISCH_TAC `&0 < norm(y:real^3)` THEN CONV_TAC REAL_FIELD];
    ALL_TAC] THEN
  REWRITE_TAC[HOMEOMORPHISM; SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; IN_DIFF;
              IN_UNIV; IN_SING] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_ON_MUL THEN REWRITE_TAC[CONTINUOUS_ON_ID] THEN
    REWRITE_TAC[o_DEF; LIFT_SUB] THEN MATCH_MP_TAC CONTINUOUS_ON_SUB THEN
    REWRITE_TAC[CONTINUOUS_ON_CONST] THEN MATCH_MP_TAC CONT_INV_NORM THEN
    REWRITE_TAC[IN_ELIM_THM] THEN GEN_TAC THEN
    MATCH_MP_TAC(MESON[NORM_0; REAL_LT_IMP_NZ; REAL_ARITH `~(&1 < &0)`]
      `(x = vec 0 ==> ~(&1 < norm x)) ==> &1 < norm x ==> ~(x:real^3 = vec 0)`)
    THEN SIMP_TAC[NORM_0] THEN REAL_ARITH_TAC;
    X_GEN_TAC `x:real^3` THEN DISCH_TAC THEN
    REWRITE_TAC[GSYM NORM_EQ_0] THEN ASM_SIMP_TAC[] THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC CONTINUOUS_ON_MUL THEN REWRITE_TAC[CONTINUOUS_ON_ID] THEN
    REWRITE_TAC[o_DEF; LIFT_ADD] THEN MATCH_MP_TAC CONTINUOUS_ON_ADD THEN
    REWRITE_TAC[CONTINUOUS_ON_CONST] THEN MATCH_MP_TAC CONT_INV_NORM THEN
    SIMP_TAC[IN_DIFF; IN_SING];
    X_GEN_TAC `y:real^3` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    MP_TAC(ISPEC `y:real^3` NORM_POS_LT) THEN ASM_REWRITE_TAC[] THEN
    REAL_ARITH_TAC;
    X_GEN_TAC `x:real^3` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[VECTOR_MUL_ASSOC] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM VECTOR_MUL_LID] THEN AP_THM_TAC THEN
    AP_TERM_TAC THEN UNDISCH_TAC `&1 < norm(x:real^3)` THEN
    CONV_TAC REAL_FIELD;
    X_GEN_TAC `y:real^3` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[VECTOR_MUL_ASSOC] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM VECTOR_MUL_LID] THEN AP_THM_TAC THEN
    AP_TERM_TAC THEN
    SUBGOAL_THEN `&0 < norm(y:real^3)` MP_TAC THENL
     [ASM_REWRITE_TAC[NORM_POS_LT]; CONV_TAC REAL_FIELD]]);;

let THEOREM_3_12 = prove
 (`!A P C G L D a theta theta0 gamma.
        hooked A P C G L D a theta theta0 gamma
        ==> ~(?h h'. homeomorphism ((:real^3),(:real^3)) (h,h') /\
                     IMAGE h (sysphere A P) = sphere(vec 0,&1))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP THEOREM_3_10) THEN
  FIRST_ASSUM(MP_TAC o REWRITE_RULE[hooked] o check (has_head "hooked")) THEN
  DISCH_THEN(LABEL_CONJUNCTS HOOKED_NAMES) THEN
  REWRITE_TAC[CONTRAPOS_THM; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`h:real^3->real^3`; `h':real^3->real^3`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (fun th -> ASSUME_TAC th THEN
    STRIP_ASSUME_TAC(REWRITE_RULE[homeomorphism; IN_UNIV] th))
    ASSUME_TAC) THEN
  USE_THEN "h7l" (STRIP_ASSUME_TAC o REWRITE_RULE[loop_in]) THEN
  SUBGOAL_THEN `!z. z IN circle ==> ~((gamma:complex->real^3) z IN
                                       sysphere A P)`
  ASSUME_TAC THENL
   [USE_THEN "sys" (MP_TAC o SPEC `1` o CONJUNCT1 o MATCH_MP LEMMA_3_2_D) THEN
    REWRITE_TAC[STAGE_ONE; LE_REFL] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!z. z IN circle
                    ==> ~(norm((h:real^3->real^3)(gamma z)) = &1)`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN `~((h:real^3->real^3)((gamma:complex->real^3) z) IN
                    sphere(vec 0,&1))` MP_TAC
    THENL
     [FIRST_ASSUM((fun th -> REWRITE_TAC[SYM th]) o check (fun th ->
        has_const "sphere" th && has_const "IMAGE" th)) THEN
      REWRITE_TAC[IN_IMAGE; NOT_EXISTS_THM] THEN X_GEN_TAC `y:real^3` THEN
      DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o AP_TERM `h':real^3->real^3`)
        ASSUME_TAC) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
      UNDISCH_TAC `(gamma:complex->real^3) z IN sysphere A P` THEN
      ASM_SIMP_TAC[];
      REWRITE_TAC[IN_SPHERE_0]];
    ALL_TAC] THEN
  SUBGOAL_THEN `connected(IMAGE ((h:real^3->real^3) o gamma) circle)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CONNECTED_CONTINUOUS_IMAGE THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `(:real^3)` THEN
      ASM_REWRITE_TAC[SUBSET_UNIV];
      REWRITE_TAC[circle] THEN MATCH_MP_TAC CONNECTED_SPHERE THEN
      REWRITE_TAC[DIMINDEX_2; LE_REFL]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?X. (X = ball(vec 0:real^3,&1) \/ X = {x | &1 < norm x}) /\
        IMAGE ((h:real^3->real^3) o gamma) circle SUBSET X`
  (X_CHOOSE_THEN `X:real^3->bool` (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))
  THENL
   [UNDISCH_TAC `connected(IMAGE ((h:real^3->real^3) o gamma) circle)` THEN
    REWRITE_TAC[connected; NOT_EXISTS_THM] THEN
    DISCH_THEN(MP_TAC o SPECL [`ball(vec 0:real^3,&1)`;
                               `{x:real^3 | &1 < norm x}`]) THEN
    SUBGOAL_THEN `open {x:real^3 | &1 < norm x}` (fun th -> REWRITE_TAC[th])
    THENL
     [SUBGOAL_THEN `{x:real^3 | &1 < norm x} = (:real^3) DIFF cball(vec 0,&1)`
      SUBST1_TAC THENL
       [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_DIFF; IN_UNIV; IN_CBALL_0] THEN
        REAL_ARITH_TAC;
        REWRITE_TAC[GSYM closed; CLOSED_CBALL]];
      ALL_TAC] THEN
    REWRITE_TAC[OPEN_BALL] THEN
    SUBGOAL_THEN
     `IMAGE ((h:real^3->real^3) o gamma) circle SUBSET
      ball(vec 0,&1) UNION {x | &1 < norm x}`
    ASSUME_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_UNION; IN_BALL_0; IN_ELIM_THM;
                  o_THM] THEN
      X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `z:complex` o check (fun th ->
        is_forall(concl th) && has_const "vector_norm" th)) THEN
      ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `ball(vec 0:real^3,&1) INTER {x | &1 < norm x} = {}`
    ASSUME_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_INTER; IN_BALL_0; IN_ELIM_THM;
                  NOT_IN_EMPTY] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    ASM_CASES_TAC `ball(vec 0:real^3,&1) INTER
                   IMAGE ((h:real^3->real^3) o gamma) circle = {}` THENL
     [DISCH_THEN(K ALL_TAC) THEN EXISTS_TAC `{x:real^3 | &1 < norm x}` THEN
      ASM SET_TAC[];
      ALL_TAC] THEN
    ASM_CASES_TAC `{x:real^3 | &1 < norm x} INTER
                   IMAGE ((h:real^3->real^3) o gamma) circle = {}` THENL
     [DISCH_THEN(K ALL_TAC) THEN EXISTS_TAC `ball(vec 0:real^3,&1)` THEN
      ASM SET_TAC[];
      ASM SET_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `simply_connected(X:real^3->bool)` MP_TAC THENL
   [FIRST_X_ASSUM(DISJ_CASES_TAC o check (is_disj o concl)) THEN
    ASM_REWRITE_TAC[OUTER_SIMPLY_CONNECTED]
    THEN MATCH_MP_TAC LEMMA_1_2_G THEN REWRITE_TAC[CONVEX_BALL];
    ALL_TAC] THEN
  MP_TAC(ISPEC `X:real^3->bool` DEFINITION_1_1_D) THEN ANTS_TAC THENL
   [REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
    EXISTS_TAC `((h:real^3->real^3) o gamma) (Cx(&1))` THEN
    MP_TAC ONE_IN_CIRCLE THEN ASM SET_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `(h:real^3->real^3) o (gamma:complex->real^3)` o
    CONJUNCT2) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[loop_in] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `(:real^3)` THEN
    ASM_REWRITE_TAC[SUBSET_UNIV];
    ALL_TAC] THEN
  REWRITE_TAC[nullhomotopic_in] THEN
  DISCH_THEN(X_CHOOSE_THEN `U:complex->real^3` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `(h':real^3->real^3) o (U:complex->real^3)` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `(:real^3)` THEN
    ASM_REWRITE_TAC[SUBSET_UNIV];
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; o_THM; IN_DIFF; IN_UNIV] THEN
    X_GEN_TAC `x:complex` THEN DISCH_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `(U:complex->real^3) x IN sphere(vec 0,&1)` MP_TAC THENL
     [FIRST_ASSUM((fun th -> REWRITE_TAC[SYM th]) o check (fun th ->
        has_const "sphere" th && has_const "IMAGE" th)) THEN
      REWRITE_TAC[IN_IMAGE] THEN
      EXISTS_TAC `(h':real^3->real^3)((U:complex->real^3) x)` THEN
      ASM_REWRITE_TAC[];
      SUBGOAL_THEN `(U:complex->real^3) x IN X` MP_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC o check (is_disj o concl)) THEN
      REWRITE_TAC[IN_SPHERE_0; IN_BALL_0; IN_ELIM_THM] THEN REAL_ARITH_TAC];
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN ASM_SIMP_TAC[o_THM]]);;

(* ========================================================================= *)
(* Alexander's horned sphere.                                                *)
(* Section 2 of the blueprint: systems and the sphere.                       *)
(* ========================================================================= *)

needs "src/s1-standard.ml";;

(* ------------------------------------------------------------------------- *)
(* Definition 2.1: system.  P and C are only used on nonempty words.         *)
(* ------------------------------------------------------------------------- *)

let system = new_definition
  `system (A:real^3->bool) (P:bool list->real^3->bool)
          (C:bool list->real^3->bool) (G:bool list->real^3->bool) <=>
   (?g g'. homeomorphism (stdA,A) (g,g') /\
           IMAGE g (gamv [F]) = C [F] /\ IMAGE g (gamv [T]) = C [T]) /\
   (!v. ~(v = [])
        ==> ?g g'. homeomorphism (pants,P v) (g,g') /\
                   IMAGE g sqj = C v /\
                   IMAGE g (cuff F) = C (APPEND v [F]) /\
                   IMAGE g (cuff T) = C (APPEND v [T])) /\
   (!w. compact(G w) /\
        P (APPEND w [F]) SUBSET G w /\ P (APPEND w [T]) SUBSET G w /\
        G (APPEND w [F]) SUBSET G w /\ G (APPEND w [T]) SUBSET G w) /\
   A INTER G [] = C [F] UNION C [T] /\
   (!v. ~(v = [])
        ==> P v INTER G v = C (APPEND v [F]) UNION C (APPEND v [T])) /\
   (!w. P (APPEND w [F]) INTER P (APPEND w [T]) = {} /\
        P (APPEND w [F]) INTER G (APPEND w [T]) = {} /\
        G (APPEND w [F]) INTER P (APPEND w [T]) = {} /\
        G (APPEND w [F]) INTER G (APPEND w [T]) = {}) /\
   (!d. &0 < d ==> ?n. !w. n <= LENGTH w ==> diameter(G w) < d)`;;

let sysS = new_definition
  `sysS (A:real^3->bool) (P:bool list->real^3->bool) =
   A UNION UNIONS {P v | ~(v = [])}`;;

let sysphere = new_definition
  `sysphere (A:real^3->bool) (P:bool list->real^3->bool) =
   closure(sysS A P)`;;

(* ------------------------------------------------------------------------- *)
(* Lemma 2.2: first consequences.                                            *)
(* ------------------------------------------------------------------------- *)

let EXTENDS_TRANS = prove
 (`!u v w. extends u v /\ extends v w ==> extends u w`,
  REWRITE_TAC[extends] THEN MESON_TAC[APPEND_ASSOC]);;

let EXTENDS_REFL = prove
 (`!u. extends u u`,
  REWRITE_TAC[extends] THEN MESON_TAC[APPEND_NIL]);;

let EXTENDS_PROPER_CHILD = prove
 (`!u v. extends u v /\ ~(u = v) ==> ?i. extends u (APPEND v [i])`,
  REWRITE_TAC[extends; IMP_CONJ; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`u:bool list`; `v:bool list`; `x:bool list`] THEN
  DISCH_THEN SUBST1_TAC THEN
  STRUCT_CASES_TAC(ISPEC `x:bool list` list_CASES) THEN
  REWRITE_TAC[APPEND_NIL] THEN DISCH_TAC THEN
  MAP_EVERY EXISTS_TAC [`h:bool`; `t:bool list`] THEN
  REWRITE_TAC[GSYM APPEND_ASSOC; APPEND]);;

let EXTENDS_PROPER_LAST = prove
 (`!u w. extends u w /\ ~(u = w)
         ==> ?u' k. u = APPEND u' [k] /\ extends u' w`,
  REWRITE_TAC[extends; IMP_CONJ; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`u:bool list`; `w:bool list`; `x:bool list`] THEN
  DISCH_THEN SUBST1_TAC THEN ASM_CASES_TAC `x:bool list = []` THEN
  ASM_REWRITE_TAC[APPEND_NIL] THEN DISCH_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`APPEND w (BUTLAST x:bool list)`; `LAST(x:bool list)`] THEN
  REWRITE_TAC[GSYM APPEND_ASSOC] THEN
  ASM_SIMP_TAC[APPEND_BUTLAST_LAST] THEN MESON_TAC[]);;

let HOMEOMORPHISM_IMAGE_FACTS = prove
 (`!s:real^M->bool t g:real^M->real^N g'. homeomorphism (s,t) (g,g')
              ==> (!X. X SUBSET s ==> IMAGE g X SUBSET t) /\
                  (!X Y. X SUBSET s /\ Y SUBSET s /\ X INTER Y = {}
                         ==> IMAGE g X INTER IMAGE g Y = {})`,
  REWRITE_TAC[homeomorphism] THEN SET_TAC[]);;

let GAMV_IN_STDA = prove
 (`(!i. gamv [i] SUBSET stdA) /\ gamv [F] INTER gamv [T] = {}`,
  MP_TAC LEMMA_1_15_A THEN
  MP_TAC(SPEC `[F]` PIV_SUBSET_QV) THEN MP_TAC(SPEC `[T]` PIV_SUBSET_QV) THEN
  REWRITE_TAC[FORALL_BOOL_THM] THEN SET_TAC[]);;

let LEMMA_2_2_A = prove
 (`!A P C G.
        system A P C G
        ==> (!i. C [i] SUBSET A INTER P [i]) /\ C [F] INTER C [T] = {} /\
            (!v. ~(v = [])
                 ==> C v SUBSET P v /\
                     C (APPEND v [F]) SUBSET P v /\
                     C (APPEND v [T]) SUBSET P v /\
                     C v INTER C (APPEND v [F]) = {} /\
                     C v INTER C (APPEND v [T]) = {} /\
                     C (APPEND v [F]) INTER C (APPEND v [T]) = {})`,
  REPEAT GEN_TAC THEN REWRITE_TAC[system] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!v. ~(v = [])
        ==> (C:bool list->real^3->bool) v SUBSET P v /\
            C (APPEND v [F]) SUBSET P v /\
            C (APPEND v [T]) SUBSET P v /\
            C v INTER C (APPEND v [F]) = {} /\
            C v INTER C (APPEND v [T]) = {} /\
            C (APPEND v [F]) INTER C (APPEND v [T]) = {}`
  ASSUME_TAC THENL
   [X_GEN_TAC `v:bool list` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `v:bool list` o check (fun th ->
      can (find_term ((=) `pants`)) (concl th))) THEN
    ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`g:real^2->real^3`; `g':real^3->real^2`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
      (MP_TAC o MATCH_MP HOMEOMORPHISM_IMAGE_FACTS) STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    STRIP_TAC THEN
    MP_TAC LEMMA_1_10_C THEN STRIP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP HOMEOMORPHISM_IMAGE_FACTS) THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [X_GEN_TAC `i:bool` THEN REWRITE_TAC[SUBSET_INTER] THEN CONJ_TAC THENL
     [BOOL_CASES_TAC `i:bool` THEN ASM_MESON_TAC[GAMV_IN_STDA];
      FIRST_X_ASSUM(MP_TAC o SPEC `[i:bool]` o check (fun th ->
        can (find_term ((=) `pants`)) (concl th))) THEN
      REWRITE_TAC[NOT_CONS_NIL; LEFT_IMP_EXISTS_THM] THEN
      REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2
        (MP_TAC o MATCH_MP HOMEOMORPHISM_IMAGE_FACTS) STRIP_ASSUME_TAC) THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        can (find_term ((=) `sqj`)) (concl th))) THEN
      MESON_TAC[LEMMA_1_10_C]];
    ASM_MESON_TAC[GAMV_IN_STDA]]);;

let LEMMA_2_2_B = prove
 (`!A P C G.
        system A P C G
        ==> (!u w. extends u w ==> G u SUBSET G w) /\
            (!u w. extends u w /\ ~(u = w) ==> P u SUBSET G w) /\
            (!w. ~(G w = {}))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[system]) THEN
  SUBGOAL_THEN `!x w. (G:bool list->real^3->bool)(APPEND w x) SUBSET G w`
  ASSUME_TAC THENL
   [LIST_INDUCT_TAC THEN REWRITE_TAC[APPEND_NIL; SUBSET_REFL] THEN
    X_GEN_TAC `w:bool list` THEN
    SUBGOAL_THEN `APPEND w (CONS h t) = APPEND (APPEND w [h:bool]) t`
    SUBST1_TAC THENL [REWRITE_TAC[GSYM APPEND_ASSOC; APPEND]; ALL_TAC] THEN
    TRANS_TAC SUBSET_TRANS `(G:bool list->real^3->bool)(APPEND w [h])` THEN
    ASM_REWRITE_TAC[] THEN BOOL_CASES_TAC `h:bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!u w. extends u w ==> (G:bool list->real^3->bool) u SUBSET G w`
  ASSUME_TAC THENL
   [REWRITE_TAC[extends] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `!w i. (P:bool list->real^3->bool)(APPEND w [i]) SUBSET G w`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN BOOL_CASES_TAC `i:bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`u:bool list`; `w:bool list`] EXTENDS_PROPER_LAST) THEN
    ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`u':bool list`; `k:bool`] THEN STRIP_TAC THEN
    TRANS_TAC SUBSET_TRANS `(G:bool list->real^3->bool) u'` THEN
    ASM_SIMP_TAC[];
    X_GEN_TAC `w:bool list` THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`w:bool list`; `F`]) THEN
    MATCH_MP_TAC(SET_RULE
     `~((s:A->bool) = {}) ==> s SUBSET t ==> ~(t = {})`) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `APPEND w [F]` o check (fun th ->
      can (find_term ((=) `pants`)) (concl th))) THEN
    REWRITE_TAC[APPEND_EQ_NIL; NOT_CONS_NIL; homeomorphism] THEN
    MP_TAC(SPEC `&0` ESQ_IN_SQJ) THEN MP_TAC LEMMA_1_10_C THEN SET_TAC[]]);;

let LEMMA_2_2_C = prove
 (`!A P C G.
        system A P C G
        ==> (!w i. P (APPEND w [i]) UNION G (APPEND w [i]) SUBSET G w) /\
            (!w. (P (APPEND w [F]) UNION G (APPEND w [F])) INTER
                 (P (APPEND w [T]) UNION G (APPEND w [T])) = {}) /\
            (!u u'. ~(u = []) /\ ~(u' = []) /\ incomparable u u'
                    ==> (P u UNION G u) INTER (P u' UNION G u') = {})`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[system]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LEMMA_2_2_B) THEN
  SUBGOAL_THEN
   `!w i. (P:bool list->real^3->bool) (APPEND w [i]) UNION G (APPEND w [i])
          SUBSET G w`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN BOOL_CASES_TAC `i:bool` THEN
    ASM_REWRITE_TAC[UNION_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. ((P:bool list->real^3->bool) (APPEND w [F]) UNION
         G (APPEND w [F])) INTER
        (P (APPEND w [T]) UNION G (APPEND w [T])) = {}`
  ASSUME_TAC THENL
   [GEN_TAC THEN FIRST_ASSUM(MP_TAC o SPEC `w:bool list` o check (fun th ->
      can (find_term ((=) `(G:bool list->real^3->bool) (APPEND w [F]) INTER
                           G (APPEND w [T])`)) (concl th))) THEN
    SET_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!u v. extends u v
          ==> (P:bool list->real^3->bool) u UNION G u SUBSET P v UNION G v`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_CASES_TAC `u:bool list = v` THEN
    ASM_REWRITE_TAC[SUBSET_REFL] THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC(SET_RULE `(p:A->bool) SUBSET g /\ g' SUBSET g
                           ==> p UNION g' SUBSET p' UNION g`) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP DEFINITION_1_1_F) THEN
  REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:bool list` MP_TAC o CONJUNCT1) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `w:bool list` o check (fun th ->
    can (find_term ((=) `(G:bool list->real^3->bool) (APPEND w [F])`))
      (concl th))) THEN
  STRIP_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o MATCH_MP (ASSUME
   `!u v. extends u v
          ==> (P:bool list->real^3->bool) u UNION G u SUBSET P v UNION G v`) o
   check (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) = "extends"
                    with Failure _ -> false))) THEN
  UNDISCH_TAC `((P:bool list->real^3->bool) (APPEND w [F]) UNION
                G (APPEND w [F])) INTER
               (P (APPEND w [T]) UNION G (APPEND w [T])) = {}` THEN
  SET_TAC[]);;

let LEMMA_2_2_D = prove
 (`!A P C G u v.
        system A P C G /\ ~(v = []) /\ extends u v /\ ~(u = v)
        ==> P v INTER G u = {}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`u:bool list`; `v:bool list`] EXTENDS_PROPER_CHILD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `i:bool`) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP LEMMA_2_2_A) THEN
  DISCH_THEN(fun th -> let c = last(CONJUNCTS th) in
    MP_TAC(SPEC `APPEND v [i:bool]` c) THEN
    MP_TAC(SPEC `APPEND v [~i]` c)) THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o MATCH_MP LEMMA_2_2_B) THEN
  DISCH_THEN(fun th ->
    MP_TAC(SPECL [`u:bool list`; `APPEND v [i:bool]`] th) THEN
    MP_TAC(SPECL [`APPEND v [i:bool]`; `v:bool list`] th)) THEN
  FIRST_ASSUM(fun th -> let c = CONJUNCTS(REWRITE_RULE[system] th) in
    MP_TAC(SPEC `v:bool list` (el 4 c)) THEN
    MP_TAC(SPEC `APPEND v [i:bool]` (el 4 c)) THEN
    MP_TAC(SPEC `v:bool list` (el 5 c))) THEN
  ASM_SIMP_TAC[APPEND_EQ_NIL; NOT_CONS_NIL; EXTENDS_APPEND1; EXTENDS_REFL] THEN
  BOOL_CASES_TAC `i:bool` THEN REWRITE_TAC[] THEN SET_TAC[]);;

let LEMMA_2_2_E = prove
 (`!A P C G w. system A P C G /\ ~(w = []) ==> A INTER G w = {}`,
  REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `w:bool list` list_CASES) THEN
  REWRITE_TAC[NOT_CONS_NIL] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP LEMMA_2_2_A) THEN
  DISCH_THEN(fun th -> let c = CONJUNCTS th in
    MP_TAC(SPEC `h:bool` (el 0 c)) THEN MP_TAC(SPEC `~h` (el 0 c)) THEN
    MP_TAC(SPEC `[h:bool]` (el 2 c))) THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o MATCH_MP LEMMA_2_2_B) THEN
  DISCH_THEN(fun th ->
    MP_TAC(SPECL [`CONS (h:bool) t`; `[h:bool]`] th) THEN
    MP_TAC(SPECL [`[h:bool]`; `[]:bool list`] th)) THEN
  FIRST_ASSUM(fun th -> let c = CONJUNCTS(REWRITE_RULE[system] th) in
    MP_TAC(el 3 c) THEN
    MP_TAC(SPEC `[h:bool]` (el 4 c)) THEN
    MP_TAC(SPEC `[]:bool list` (el 5 c))) THEN
  REWRITE_TAC[NOT_CONS_NIL; EXTENDS_NIL; APPEND] THEN
  SUBGOAL_THEN `extends (CONS h t) [h:bool]` (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[extends; APPEND] THEN MESON_TAC[]; ALL_TAC] THEN
  BOOL_CASES_TAC `h:bool` THEN REWRITE_TAC[] THEN SET_TAC[]);;

let LEMMA_2_2_F = prove
 (`!A P C G.
        system A P C G
        ==> (!i. A INTER P [i] = C [i]) /\
            (!v j. ~(v = [])
                   ==> P v INTER P (APPEND v [j]) = C (APPEND v [j])) /\
            (!u. ~(u = []) /\ ~(u = [F]) /\ ~(u = [T])
                 ==> A INTER P u = {}) /\
            (!u u'. ~(u = []) /\ ~(u' = []) /\ ~(u = u') /\
                    ~(?j. u' = APPEND u [j]) /\ ~(?j. u = APPEND u' [j])
                    ==> P u INTER P u' = {})`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `i:bool` THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP LEMMA_2_2_A) THEN
    DISCH_THEN(fun th -> let c = CONJUNCTS th in
      MP_TAC(SPEC `i:bool` (el 0 c)) THEN MP_TAC(SPEC `~i` (el 0 c))) THEN
    FIRST_ASSUM(fun th -> let c = CONJUNCTS(REWRITE_RULE[system] th) in
      MP_TAC(SPEC `[]:bool list` (el 2 c)) THEN MP_TAC(el 3 c) THEN
      MP_TAC(SPEC `[]:bool list` (el 5 c))) THEN
    REWRITE_TAC[APPEND] THEN
    BOOL_CASES_TAC `i:bool` THEN REWRITE_TAC[] THEN SET_TAC[];
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP LEMMA_2_2_A) THEN
    DISCH_THEN(fun th -> let c = last(CONJUNCTS th) in
      MP_TAC(SPEC `v:bool list` c) THEN
      MP_TAC(SPEC `APPEND v [j:bool]` c) THEN
      MP_TAC(SPEC `APPEND v [~j]` c)) THEN
    FIRST_ASSUM(fun th -> let c = CONJUNCTS(REWRITE_RULE[system] th) in
      MP_TAC(SPEC `v:bool list` (el 2 c)) THEN
      MP_TAC(SPEC `v:bool list` (el 4 c)) THEN
      MP_TAC(SPEC `v:bool list` (el 5 c))) THEN
    ASM_REWRITE_TAC[APPEND_EQ_NIL; NOT_CONS_NIL] THEN
    BOOL_CASES_TAC `j:bool` THEN REWRITE_TAC[] THEN SET_TAC[];
    X_GEN_TAC `u:bool list` THEN
    STRUCT_CASES_TAC(ISPEC `u:bool list` list_CASES) THEN
    REWRITE_TAC[NOT_CONS_NIL; CONS_11] THEN
    STRUCT_CASES_TAC(ISPEC `t:bool list` list_CASES) THEN
    REWRITE_TAC[] THENL [BOOL_CASES_TAC `h:bool` THEN REWRITE_TAC[];
                         DISCH_THEN(K ALL_TAC)] THEN
    MP_TAC(SPECL [`A:real^3->bool`; `P:bool list->real^3->bool`;
                  `C:bool list->real^3->bool`; `G:bool list->real^3->bool`;
                  `[h:bool]`] LEMMA_2_2_E) THEN
    FIRST_ASSUM(MP_TAC o SPECL [`CONS (h:bool) (CONS h' t')`; `[h:bool]`] o
      CONJUNCT1 o CONJUNCT2 o MATCH_MP LEMMA_2_2_B) THEN
    ASM_REWRITE_TAC[NOT_CONS_NIL; CONS_11] THEN
    SUBGOAL_THEN `extends (CONS h (CONS h' t')) [h:bool]`
      (fun th -> REWRITE_TAC[th]) THENL
     [REWRITE_TAC[extends; APPEND] THEN MESON_TAC[]; ALL_TAC] THEN
    SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u u'. ~(u = []) /\ extends u' u /\ ~(u' = u) /\
           ~(?j. u' = APPEND u [j])
           ==> (P:bool list->real^3->bool) u INTER P u' = {}`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`u':bool list`; `u:bool list`] EXTENDS_TWO) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `j:bool` (X_CHOOSE_TAC `k:bool`)) THEN
    SUBGOAL_THEN `extends u' (APPEND u [j:bool]) /\ ~(u' = APPEND u [j])`
    STRIP_ASSUME_TAC THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP EXTENDS_LENGTH) THEN
      REWRITE_TAC[LENGTH_APPEND; LENGTH] THEN DISCH_TAC THEN CONJ_TAC THENL
       [MATCH_MP_TAC EXTENDS_TRANS THEN
        EXISTS_TAC `APPEND (APPEND u [j:bool]) [k]` THEN
        ASM_SIMP_TAC[EXTENDS_APPEND1; EXTENDS_REFL];
        DISCH_THEN SUBST_ALL_TAC THEN
        RULE_ASSUM_TAC(REWRITE_RULE[LENGTH_APPEND; LENGTH]) THEN
        ASM_ARITH_TAC];
      ALL_TAC] THEN
    MP_TAC(SPECL [`A:real^3->bool`; `P:bool list->real^3->bool`;
                  `C:bool list->real^3->bool`; `G:bool list->real^3->bool`;
                  `APPEND u [j:bool]`; `u:bool list`] LEMMA_2_2_D) THEN
    FIRST_ASSUM(MP_TAC o SPECL [`u':bool list`; `APPEND u [j:bool]`] o
      CONJUNCT1 o CONJUNCT2 o MATCH_MP LEMMA_2_2_B) THEN
    SUBGOAL_THEN `~(APPEND u [j:bool] = u)` ASSUME_TAC THENL
     [DISCH_THEN(MP_TAC o AP_TERM `LENGTH:bool list->num`) THEN
      REWRITE_TAC[LENGTH_APPEND; LENGTH] THEN ARITH_TAC;
      ALL_TAC] THEN
    ASM_SIMP_TAC[EXTENDS_APPEND1; EXTENDS_REFL] THEN SET_TAC[];
    ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `extends u' (u:bool list)` THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_CASES_TAC `extends u (u':bool list)` THENL
   [ONCE_REWRITE_TAC[INTER_COMM] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPECL [`u:bool list`; `u':bool list`] o
    last o CONJUNCTS o MATCH_MP LEMMA_2_2_C) THEN
  ASM_REWRITE_TAC[incomparable] THEN SET_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Lemma 2.3: coherent pieces.  coherent A P C gA g says that gA and the g v *)
(* are homeomorphisms as in the lemma.                                       *)
(* ------------------------------------------------------------------------- *)

let coherent = new_definition
  `coherent (A:real^3->bool) P C gA (g:bool list->real^2->real^3) <=>
   (?g'. homeomorphism (stdA,A) (gA,g')) /\
   (!v. ~(v = [])
        ==> (?g'. homeomorphism (pants,P v) (g v,g')) /\
            IMAGE (g v) sqj = C v /\
            IMAGE (g v) (cuff F) = C (APPEND v [F]) /\
            IMAGE (g v) (cuff T) = C (APPEND v [T])) /\
   (!i z. z IN sqj ==> g [i] z = gA(iota i z)) /\
   (!v j z. ~(v = []) /\ z IN sqj ==> g (APPEND v [j]) z = g v (phi j z))`;;

let PHI_PHIW = prove
 (`!j. phi j = phiw [j]`,
  REWRITE_TAC[phiw; ITLIST; I_O_ID]);;

let IOTA_PMAP = prove
 (`!i. iota i = pmap [i]`,
  REWRITE_TAC[pmap; HD; TL; phiw; ITLIST; I_O_ID]);;

let COMPACT_SQJ = prove
 (`compact sqj`,
  REWRITE_TAC[sqj; sq] THEN MATCH_MP_TAC COMPACT_FRONTIER_BOUNDED THEN
  REWRITE_TAC[BOUNDED_INTERVAL]);;

let COHERENT_STEP = prove
 (`!A P C G v (b:real^2->real^3).
        system A P C G /\ ~(v = []) /\
        b continuous_on sqj /\
        (!x y. x IN sqj /\ y IN sqj /\ b x = b y ==> x = y) /\
        IMAGE b sqj = C v
        ==> ?gv. (?g'. homeomorphism (pants,P v) (gv,g')) /\
                 (!z. z IN sqj ==> gv z = b z) /\
                 IMAGE gv sqj = C v /\
                 IMAGE gv (cuff F) = C (APPEND v [F]) /\
                 IMAGE gv (cuff T) = C (APPEND v [T])`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `v:bool list` o el 1 o CONJUNCTS o
    REWRITE_RULE[system]) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`g:real^2->real^3`; `g':real^3->real^2`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (fun th -> ASSUME_TAC th THEN
    STRIP_ASSUME_TAC(REWRITE_RULE[homeomorphism] th)) STRIP_ASSUME_TAC) THEN
  MP_TAC LEMMA_1_10_C THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!z. z IN sqj ==> ?w. w IN sqj /\ (b:real^2->real^3) z = g w`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:real^2` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(b:real^2->real^3) z IN IMAGE g sqj` MP_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `IMAGE (b:real^2->real^3) sqj = C(v:bool list)` THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[FUN_IN_IMAGE];
      REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. w IN sqj ==> ?z. z IN sqj /\ (g:real^2->real^3) w = b z`
  ASSUME_TAC THENL
   [X_GEN_TAC `w:real^2` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(g:real^2->real^3) w IN IMAGE b sqj` MP_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `IMAGE (g:real^2->real^3) sqj = C(v:bool list)` THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[FUN_IN_IMAGE];
      REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN sqj ==> (b:real^2->real^3) z IN P(v:bool list) /\
                     (g':real^3->real^2)(b z) IN sqj /\
                     (g:real^2->real^3)(g'(b z)) = b z`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:real^2` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `z:real^2` o check (fun th ->
      can (find_term ((=) `b:real^2->real^3`)) (concl th) &&
      is_forall(concl th) && is_imp(snd(dest_forall(concl th))) &&
      is_exists(rand(snd(dest_forall(concl th)))) &&
      fst(dest_var(fst(dest_exists(rand(snd(dest_forall(concl th)))))))
        = "w")) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `w:real^2` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `(w:real^2) IN pants` ASSUME_TAC THENL
     [UNDISCH_TAC `sqj SUBSET pants` THEN REWRITE_TAC[SUBSET] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    UNDISCH_TAC `IMAGE (g:real^2->real^3) pants = P(v:bool list)` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[FUN_IN_IMAGE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`sqj`; `(g':real^3->real^2) o (b:real^2->real^3)`; `sqj`]
    HOMEOMORPHISM_COMPACT) THEN
  REWRITE_TAC[COMPACT_SQJ; o_THM] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
      EXISTS_TAC `P(v:bool list):real^3->bool` THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[GSYM(ASSUME `IMAGE (b:real^2->real^3) sqj = C(v:bool list)`);
                  SUBSET; FORALL_IN_IMAGE] THEN
      ASM_SIMP_TAC[];
      REWRITE_TAC[IMAGE_o] THEN MATCH_MP_TAC SUBSET_ANTISYM THEN
      CONJ_TAC THENL
       [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
        ALL_TAC] THEN
      REWRITE_TAC[SUBSET; IN_IMAGE] THEN X_GEN_TAC `w:real^2` THEN
      DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `w:real^2` o check (fun th ->
        is_forall(concl th) && is_imp(snd(dest_forall(concl th))) &&
        is_exists(rand(snd(dest_forall(concl th)))) &&
        fst(dest_var(fst(dest_exists(rand(snd(dest_forall(concl th)))))))
          = "z")) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `z:real^2` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `(b:real^2->real^3) z` THEN CONJ_TAC THENL
       [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN CONV_TAC SYM_CONV THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN
        UNDISCH_TAC `sqj SUBSET pants` THEN REWRITE_TAC[SUBSET] THEN
        DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        EXISTS_TAC `z:real^2` THEN ASM_REWRITE_TAC[]];
      MAP_EVERY X_GEN_TAC [`x:real^2`; `y:real^2`] THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        can (find_term ((=) `(b:real^2->real^3) x = b y`)) (concl th))) THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `(g:real^2->real^3)(g'((b:real^2->real^3) x)) = b x /\
                    g(g'(b y)) = b y`
      (CONJUNCTS_THEN (SUBST1_TAC o SYM)) THENL
       [ASM_SIMP_TAC[]; AP_TERM_TAC THEN ASM_REWRITE_TAC[]]];
    DISCH_THEN(X_CHOOSE_TAC `u':real^2->real^2`)] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP LEMMA_1_13) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`U:real^2->real^2`; `U':real^2->real^2`] THEN
  STRIP_TAC THEN
  EXISTS_TAC `(g:real^2->real^3) o (U:real^2->real^2)` THEN
  SUBGOAL_THEN `!z. z IN sqj ==> ((g:real^2->real^3) o U) z = b z`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[o_THM]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [EXISTS_TAC `(U':real^2->real^2) o (g':real^3->real^2)` THEN
    MATCH_MP_TAC HOMEOMORPHISM_COMPOSE THEN
    EXISTS_TAC `pants` THEN ASM_REWRITE_TAC[];
    TRANS_TAC EQ_TRANS `IMAGE (b:real^2->real^3) sqj` THEN
    CONJ_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
    MATCH_MP_TAC(SET_RULE
     `(!x. x IN s ==> (f:A->B) x = g x) ==> IMAGE f s = IMAGE g s`) THEN
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[IMAGE_o];
    ASM_REWRITE_TAC[IMAGE_o]]);;

let LEMMA_2_3 = prove
 (`!A P C G. system A P C G ==> ?gA g. coherent A P C gA g`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o el 0 o CONJUNCTS o REWRITE_RULE[system]) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`gA:real^3->real^3`; `gA':real^3->real^3`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (fun th -> ASSUME_TAC th THEN
    STRIP_ASSUME_TAC(REWRITE_RULE[homeomorphism] th)) STRIP_ASSUME_TAC) THEN
  ABBREV_TAC
   `stepf = \(b:real^2->real^3) v.
      @gv. ((?g'. homeomorphism (pants,(P:bool list->real^3->bool) v)
                                (gv,g')) /\
            IMAGE gv sqj = (C:bool list->real^3->bool) v /\
            IMAGE gv (cuff F) = C (APPEND v [F]) /\
            IMAGE gv (cuff T) = C (APPEND v [T])) /\
           (!z. z IN sqj ==> gv z = b z)` THEN
  SUBGOAL_THEN
   `!v (b:real^2->real^3).
        ~(v = []) /\ b continuous_on sqj /\
        (!x y. x IN sqj /\ y IN sqj /\ b x = b y ==> x = y) /\
        IMAGE b sqj = C v
        ==> ((?g'. homeomorphism (pants,P v) (stepf b v,g')) /\
             IMAGE (stepf b v) sqj = C v /\
             IMAGE (stepf b v) (cuff F) = C (APPEND v [F]) /\
             IMAGE (stepf b v) (cuff T) = C (APPEND v [T])) /\
            (!z. z IN sqj ==> stepf b v z = b z)`
  (LABEL_TAC "step") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN EXPAND_TAC "stepf" THEN
    CONV_TAC(DEPTH_CONV BETA_CONV) THEN CONV_TAC SELECT_CONV THEN
    MP_TAC(SPECL [`A:real^3->bool`; `P:bool list->real^3->bool`;
                  `C:bool list->real^3->bool`; `G:bool list->real^3->bool`;
                  `v:bool list`; `b:real^2->real^3`] COHERENT_STEP) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`(\z. vec 0):real^2->real^3`;
    `\(j:bool) (r:bool list) (gr:real^2->real^3).
       if r = []
       then (stepf:(real^2->real^3)->bool list->real^2->real^3)
              ((gA:real^3->real^3) o iota j) [j]
       else stepf (gr o phi j) (REVERSE (CONS j r))`] list_RECURSION) THEN
  REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `fn:bool list->real^2->real^3`
    STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!r. ~(r = [])
        ==> ((?g'. homeomorphism (pants,(P:bool list->real^3->bool)
                                           (REVERSE r))
                                 ((fn:bool list->real^2->real^3) r,g')) /\
             IMAGE (fn r) sqj = (C:bool list->real^3->bool)(REVERSE r) /\
             IMAGE (fn r) (cuff F) = C (APPEND (REVERSE r) [F]) /\
             IMAGE (fn r) (cuff T) = C (APPEND (REVERSE r) [T])) /\
            (!z. z IN sqj
                 ==> fn r z = if TL r = []
                              then (gA:real^3->real^3)(iota (HD r) z)
                              else fn (TL r) (phi (HD r) z))`
  ASSUME_TAC THENL
   [LIST_INDUCT_TAC THEN REWRITE_TAC[NOT_CONS_NIL; HD; TL] THEN
    ASM_CASES_TAC `t:bool list = []` THEN ASM_REWRITE_TAC[] THENL
     [REWRITE_TAC[REVERSE; APPEND] THEN
      USE_THEN "step" (MP_TAC o SPECL
        [`[h:bool]`; `(gA:real^3->real^3) o iota h`]) THEN
      REWRITE_TAC[o_THM; NOT_CONS_NIL] THEN
      ANTS_TAC THENL [ALL_TAC; DISCH_THEN(fun th -> SIMP_TAC[th; APPEND])] THEN
      SUBGOAL_THEN `!z. z IN sqj ==> iota h z IN stdA` ASSUME_TAC THENL
       [MP_TAC GAMV_IN_STDA THEN
        REWRITE_TAC[gamv; IOTA_PMAP; SUBSET; FORALL_IN_IMAGE] THEN
        MESON_TAC[];
        ALL_TAC] THEN
      REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN
        REWRITE_TAC[IOTA_PMAP; CONTINUOUS_ON_PMAP] THEN
        MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `stdA` THEN
        ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
        ASM_REWRITE_TAC[GSYM IOTA_PMAP];
        REPEAT STRIP_TAC THEN
        MATCH_MP_TAC PMAP_INJ THEN EXISTS_TAC `[h:bool]` THEN
        REWRITE_TAC[NOT_CONS_NIL; GSYM IOTA_PMAP] THEN
        SUBGOAL_THEN
         `(gA':real^3->real^3)(gA(iota h (x:real^2))) = iota h x /\
          gA'(gA(iota h (y:real^2))) = iota h y`
        (CONJUNCTS_THEN (SUBST1_TAC o SYM)) THENL
         [ASM_SIMP_TAC[]; ASM_REWRITE_TAC[]];
        REWRITE_TAC[IMAGE_o; IOTA_PMAP; GSYM gamv] THEN
        BOOL_CASES_TAC `h:bool` THEN ASM_REWRITE_TAC[]];
      FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT1) THEN
      REWRITE_TAC[REVERSE] THEN
      USE_THEN "step" (MP_TAC o SPECL
        [`APPEND (REVERSE t) [h:bool]`;
         `(fn:bool list->real^2->real^3) t o phi h`]) THEN
      REWRITE_TAC[o_THM; APPEND_EQ_NIL; NOT_CONS_NIL] THEN
      ANTS_TAC THENL [ALL_TAC; DISCH_THEN(fun th -> SIMP_TAC[th; APPEND])] THEN
      SUBGOAL_THEN `!z. z IN sqj ==> phi h z IN pants` ASSUME_TAC THENL
       [MP_TAC LEMMA_1_10_C THEN REWRITE_TAC[cuff] THEN
        BOOL_CASES_TAC `h:bool` THEN
        REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN MESON_TAC[];
        ALL_TAC] THEN
      UNDISCH_TAC `homeomorphism (pants,P(REVERSE t))
                     ((fn:bool list->real^2->real^3) t,g')` THEN
      REWRITE_TAC[homeomorphism] THEN STRIP_TAC THEN
      REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN
        REWRITE_TAC[PHI_PHIW; CONTINUOUS_ON_PHIW] THEN
        MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `pants` THEN
        ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; GSYM PHI_PHIW];
        REWRITE_TAC[o_THM] THEN REPEAT STRIP_TAC THEN
        ONCE_REWRITE_TAC[GSYM(SPEC `[h:bool]` PHIW_INJ)] THEN
        REWRITE_TAC[GSYM PHI_PHIW] THEN
        SUBGOAL_THEN
         `(g':real^3->real^2)((fn:bool list->real^2->real^3) t
            (phi h (x:real^2))) = phi h x /\
          g'(fn t (phi h (y:real^2))) = phi h y`
        (CONJUNCTS_THEN (SUBST1_TAC o SYM)) THENL
         [ASM_SIMP_TAC[]; ASM_REWRITE_TAC[]];
        REWRITE_TAC[IMAGE_o; GSYM cuff] THEN
        BOOL_CASES_TAC `h:bool` THEN ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`gA:real^3->real^3`; `\v. (fn:bool list->real^2->real^3)(REVERSE v)`] THEN
  REWRITE_TAC[coherent] THEN REPEAT CONJ_TAC THENL
   [EXISTS_TAC `gA':real^3->real^3` THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `v:bool list` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `REVERSE v:bool list`) THEN
    ASM_REWRITE_TAC[REVERSE_EQ_EMPTY; REVERSE_REVERSE] THEN SIMP_TAC[];
    REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `[i:bool]`) THEN
    ASM_REWRITE_TAC[REVERSE; APPEND; NOT_CONS_NIL; HD; TL] THEN
    ASM_SIMP_TAC[];
    REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `CONS (j:bool) (REVERSE v)`) THEN
    ASM_REWRITE_TAC[REVERSE_APPEND; REVERSE; APPEND; NOT_CONS_NIL; HD; TL;
                    REVERSE_EQ_EMPTY] THEN
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Definition 2.4: the parametrization.                                      *)
(* ------------------------------------------------------------------------- *)

let paramF = new_definition
  `paramF (G:bool list->real^3->bool) gA (g:bool list->real^2->real^3) x =
   if x IN stdA then gA x
   else if ?v z. ~(v = []) /\ z IN pants /\ x = pmap v z
   then @y. ?v z. ~(v = []) /\ z IN pants /\ x = pmap v z /\ y = g v z
   else @y. y IN INTERS {G(list_of_seq (branch x) n) | 1 <= n}`;;

(* ------------------------------------------------------------------------- *)
(* Lemma 2.5: F is well defined.                                             *)
(* ------------------------------------------------------------------------- *)

let COHERENT_CHILD = prove
 (`!A P C gA (g:bool list->real^2->real^3) v j z z'.
        coherent A P C gA g /\ ~(v = []) /\ z IN pants /\ z' IN pants /\
        pmap v z = pmap (APPEND v [j]) z'
        ==> g v z = g (APPEND v [j]) z'`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(APPEND v [j:bool] = [])` ASSUME_TAC THENL
   [REWRITE_TAC[APPEND_EQ_NIL; NOT_CONS_NIL]; ALL_TAC] THEN
  SUBGOAL_THEN `pmap v (z:real^2) IN piv v INTER piv (APPEND v [j:bool])`
  MP_TAC THENL
   [REWRITE_TAC[IN_INTER; piv] THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[FUN_IN_IMAGE];
      ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[FUN_IN_IMAGE]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[LEMMA_1_15_H] THEN REWRITE_TAC[gamv; IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:real^2` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `z':real^2 = w` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC PMAP_INJ THEN EXISTS_TAC `APPEND v [j:bool]` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `z:real^2 = phi j w` SUBST1_TAC THENL
   [MATCH_MP_TAC PMAP_INJ THEN EXISTS_TAC `v:bool list` THEN
    ASM_REWRITE_TAC[] THEN
    TRANS_TAC EQ_TRANS `pmap (APPEND v [j:bool]) w` THEN
    ASM_SIMP_TAC[PMAP_APPEND; o_THM];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o last o CONJUNCTS o REWRITE_RULE[coherent] o
    check (fun th ->
      try fst(dest_const(fst(strip_comb(concl th)))) = "coherent"
      with Failure _ -> false)) THEN
  DISCH_THEN(MP_TAC o SPECL [`v:bool list`; `j:bool`; `w:real^2`]) THEN
  ASM_SIMP_TAC[]);;

let LEMMA_2_5_A = prove
 (`!A P C G gA g.
        system A P C G /\ coherent A P C gA g
        ==> (!x v z. x IN stdA /\ ~(v = []) /\ z IN pants /\ x = pmap v z
                     ==> gA x = g v z) /\
            (!v z v' z'. ~(v = []) /\ ~(v' = []) /\ z IN pants /\
                         z' IN pants /\ pmap v z = pmap v' z'
                         ==> g v z = g v' z')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(x:real^3) IN stdA INTER piv v` MP_TAC THENL
     [ASM_REWRITE_TAC[IN_INTER; piv] THEN ASM_SIMP_TAC[FUN_IN_IMAGE];
      ALL_TAC] THEN
    ASM_CASES_TAC `?i. v = [i:bool]` THENL
     [FIRST_X_ASSUM(X_CHOOSE_THEN `i:bool` SUBST_ALL_TAC) THEN
      REWRITE_TAC[LEMMA_1_15_H; gamv; IN_IMAGE] THEN
      DISCH_THEN(X_CHOOSE_THEN `w:real^2` STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN `z:real^2 = w` SUBST_ALL_TAC THENL
       [MATCH_MP_TAC PMAP_INJ THEN EXISTS_TAC `[i:bool]` THEN
        ASM_MESON_TAC[NOT_CONS_NIL];
        ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o el 2 o CONJUNCTS o REWRITE_RULE[coherent] o
        check (fun th ->
      try fst(dest_const(fst(strip_comb(concl th)))) = "coherent"
      with Failure _ -> false)) THEN
      DISCH_THEN(MP_TAC o SPECL [`i:bool`; `w:real^2`]) THEN
      ASM_REWRITE_TAC[IOTA_PMAP] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[];
      MP_TAC(SPEC `v:bool list` (el 2 (CONJUNCTS LEMMA_1_15_H))) THEN
      ANTS_TAC THENL [ASM_MESON_TAC[]; SIMP_TAC[NOT_IN_EMPTY]]];
    ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `v':bool list = v` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC PMAP_INJ THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `?j. v' = APPEND v [j:bool]` THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `j:bool` SUBST_ALL_TAC) THEN
    MATCH_MP_TAC COHERENT_CHILD THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `?j. v = APPEND v' [j:bool]` THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `j:bool` SUBST_ALL_TAC) THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC COHERENT_CHILD THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`v:bool list`; `v':bool list`]
    (el 3 (CONJUNCTS LEMMA_1_15_H))) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[EXTENSION; IN_INTER; NOT_IN_EMPTY; piv; IN_IMAGE] THEN
  DISCH_THEN(MP_TAC o SPEC `pmap v (z:real^2):real^3`) THEN
  ASM_MESON_TAC[]);;

let LIST_OF_SEQ_EXTENDS = prove
 (`!b m n. m <= n ==> extends (list_of_seq b n) (list_of_seq b m)`,
  GEN_TAC THEN GEN_TAC THEN MATCH_MP_TAC num_INDUCTION THEN CONJ_TAC THENL
   [REWRITE_TAC[LE] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[EXTENDS_REFL];
    X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    REWRITE_TAC[LE] THEN STRIP_TAC THENL
     [ASM_REWRITE_TAC[EXTENDS_REFL];
      REWRITE_TAC[ADD1; LIST_OF_SEQ_SUC] THEN
      MATCH_MP_TAC EXTENDS_APPEND1 THEN ASM_SIMP_TAC[]]]);;

let LEMMA_2_5_B = prove
 (`!A P C G b.
        system A P C G ==> ?y. INTERS {G(list_of_seq b n) | 1 <= n} = {y}`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LEMMA_2_2_B) THEN
  SUBGOAL_THEN
   `INTERS {(G:bool list->real^3->bool)(list_of_seq b n) | 1 <= n} =
    INTERS {G(list_of_seq b n) | n IN (:num)}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; INTERS_GSPEC; IN_ELIM_THM; IN_UNIV] THEN
    X_GEN_TAC `x:real^3` THEN EQ_TAC THEN SIMP_TAC[] THEN
    DISCH_TAC THEN X_GEN_TAC `n:num` THEN
    ASM_CASES_TAC `n = 0` THEN ASM_SIMP_TAC[LE_1] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `1`) THEN REWRITE_TAC[LE_REFL] THEN
    MATCH_MP_TAC(SET_RULE `(s:A->bool) SUBSET t ==> x IN s ==> x IN t`) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    MATCH_MP_TAC LIST_OF_SEQ_EXTENDS THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPEC `\n. (G:bool list->real^3->bool)(list_of_seq b n)`
    COMPACT_NEST) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[LIST_OF_SEQ_EXTENDS] THEN
    FIRST_ASSUM(fun th ->
      REWRITE_TAC[el 2 (CONJUNCTS(REWRITE_RULE[system] th))]);
    ALL_TAC] THEN
  REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
  DISCH_THEN(X_CHOOSE_TAC `y:real^3`) THEN EXISTS_TAC `y:real^3` THEN
  MATCH_MP_TAC(SET_RULE
   `(y:A) IN s /\ (!x. x IN s ==> x = y) ==> s = {y}`) THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:real^3` THEN DISCH_TAC THEN
  REWRITE_TAC[GSYM VECTOR_SUB_EQ; GSYM NORM_EQ_0] THEN
  MATCH_MP_TAC(MESON[REAL_LT_REFL; REAL_LE_LT]
   `&0 <= x /\ (!d. &0 < d ==> x < d) ==> x = &0`) THEN
  REWRITE_TAC[NORM_POS_LE] THEN X_GEN_TAC `d:real` THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `d:real` o last o CONJUNCTS o
    REWRITE_RULE[system] o check (fun th ->
      try fst(dest_const(fst(strip_comb(concl th)))) = "system"
      with Failure _ -> false)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `list_of_seq (b:num->bool) N`) THEN
  REWRITE_TAC[LENGTH_LIST_OF_SEQ; LE_REFL] THEN
  MATCH_MP_TAC(REAL_ARITH `x <= y ==> y < d ==> x < d`) THEN
  MATCH_MP_TAC DIAMETER_BOUNDED_BOUND THEN
  RULE_ASSUM_TAC(REWRITE_RULE[INTERS_GSPEC; IN_ELIM_THM; IN_UNIV]) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC COMPACT_IMP_BOUNDED THEN
  FIRST_ASSUM(fun th ->
      REWRITE_TAC[el 2 (CONJUNCTS(REWRITE_RULE[system] th))]));;

(* The three clauses of Definition 2.4 hold. *)

let STDA_PIV_NOT_STDK = prove
 (`(!x. x IN stdA ==> ~(x IN stdK)) /\
   (!v z. ~(v = []) /\ z IN pants ==> ~(pmap v z IN stdK))`,
  MP_TAC LEMMA_1_16_B THEN
  REWRITE_TAC[EXTENSION; IN_DIFF; IN_UNION; UNIONS_GSPEC; IN_ELIM_THM] THEN
  DISCH_TAC THEN CONJ_TAC THENL
   [ASM_MESON_TAC[];
    REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `pmap v (z:real^2):real^3`) THEN
    ASM_REWRITE_TAC[] THEN DISJ2_TAC THEN EXISTS_TAC `v:bool list` THEN
    ASM_SIMP_TAC[piv; FUN_IN_IMAGE]]);;

let DEFINITION_2_4 = prove
 (`!A P C G gA g.
        system A P C G /\ coherent A P C gA g
        ==> (!x. x IN stdA ==> paramF G gA g x = gA x) /\
            (!v z. ~(v = []) /\ z IN pants
                   ==> paramF G gA g (pmap v z) = g v z) /\
            (!x. x IN stdK
                 ==> INTERS {G(list_of_seq (branch x) n) | 1 <= n} =
                     {paramF G gA g x})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP LEMMA_2_5_A o CONJ
    (ASSUME `system (A:real^3->bool) P C G`)) THEN
  STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [SIMP_TAC[paramF];
    REPEAT STRIP_TAC THEN REWRITE_TAC[paramF] THEN
    COND_CASES_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    COND_CASES_TAC THENL [ALL_TAC; ASM_MESON_TAC[]] THEN
    MATCH_MP_TAC SELECT_UNIQUE THEN X_GEN_TAC `y:real^3` THEN
    EQ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_MESON_TAC[];
    REPEAT STRIP_TAC THEN REWRITE_TAC[paramF] THEN
    MP_TAC STDA_PIV_NOT_STDK THEN STRIP_TAC THEN
    COND_CASES_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    COND_CASES_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    MP_TAC(SPECL [`A:real^3->bool`; `P:bool list->real^3->bool`;
                  `C:bool list->real^3->bool`; `G:bool list->real^3->bool`;
                  `branch x`] LEMMA_2_5_B) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `y:real^3` SUBST1_TAC) THEN
    REWRITE_TAC[IN_SING; SELECT_REFL]]);;

let LEMMA_2_5_C = prove
 (`!A P C G gA g.
        system A P C G /\ coherent A P C gA g
        ==> IMAGE (paramF G gA g) stdA = A /\
            !v. ~(v = [])
                ==> IMAGE (paramF G gA g) (piv v) = P v /\
                    IMAGE (paramF G gA g) (gamv v) = C v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP DEFINITION_2_4 o CONJ
    (ASSUME `system (A:real^3->bool) P C G`)) THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[coherent] o check (fun th ->
      try fst(dest_const(fst(strip_comb(concl th)))) = "coherent"
      with Failure _ -> false)) THEN
  CONJ_TAC THENL
   [TRANS_TAC EQ_TRANS `IMAGE (gA:real^3->real^3) stdA` THEN CONJ_TAC THENL
     [MATCH_MP_TAC(SET_RULE
       `(!x. x IN s ==> (f:A->B) x = g x) ==> IMAGE f s = IMAGE g s`) THEN
      ASM_REWRITE_TAC[];
      ASM_MESON_TAC[homeomorphism]];
    X_GEN_TAC `v:bool list` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `v:bool list` o check (fun th ->
      can (find_term ((=) `cuff F`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!s. s SUBSET pants
          ==> IMAGE (paramF G gA g) (IMAGE (pmap v) s) =
              IMAGE ((g:bool list->real^2->real^3) v) s`
    ASSUME_TAC THENL
     [REWRITE_TAC[GSYM IMAGE_o] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC(SET_RULE
       `(!x. x IN s ==> (f:A->B) x = g x) ==> IMAGE f s = IMAGE g s`) THEN
      REWRITE_TAC[o_THM] THEN ASM SET_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[piv; gamv] THEN
    ASM_SIMP_TAC[SUBSET_REFL; LEMMA_1_10_C] THEN
    ASM_MESON_TAC[homeomorphism]]);;

let LEMMA_2_5_D = prove
 (`!A P C G gA g.
        system A P C G /\ coherent A P C gA g
        ==> !w i. IMAGE (paramF G gA g) (qv (APPEND w [i])) SUBSET G w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP DEFINITION_2_4 o CONJ
    (ASSUME `system (A:real^3->bool) P C G`)) THEN
  STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP LEMMA_2_5_C o CONJ
    (ASSUME `system (A:real^3->bool) P C G`)) THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LEMMA_2_2_B o check (fun th ->
      try fst(dest_const(fst(strip_comb(concl th)))) = "system"
      with Failure _ -> false)) THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
  X_GEN_TAC `x:real^3` THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(APPEND w [i:bool] = [])` ASSUME_TAC THENL
   [REWRITE_TAC[APPEND_EQ_NIL; NOT_CONS_NIL]; ALL_TAC] THEN
  ASM_CASES_TAC `(x:real^3) IN stdK` THENL
   [SUBGOAL_THEN
     `list_of_seq (branch x) (LENGTH(w:bool list) + 1) = APPEND w [i]`
    ASSUME_TAC THENL
     [MATCH_MP_TAC QV_UNIQUE THEN EXISTS_TAC `x:real^3` THEN
      ASM_SIMP_TAC[LENGTH_LIST_OF_SEQ; LENGTH_APPEND; LENGTH; ADD_CLAUSES;
                   LEMMA_1_16_A_BRANCH; ARITH_RULE `1 <= n + 1`;
                   LIST_OF_SEQ_EQ_NIL; ADD1] THEN
      ARITH_TAC;
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:real^3` o check (fun th ->
      can (find_term ((=) `branch`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[EXTENSION; INTERS_GSPEC; IN_ELIM_THM; IN_SING] THEN
    DISCH_THEN(MP_TAC o SPEC `paramF G gA g (x:real^3)`) THEN
    REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `LENGTH(w:bool list) + 1`) THEN
    ASM_REWRITE_TAC[ARITH_RULE `1 <= n + 1`] THEN
    MATCH_MP_TAC(SET_RULE `(s:A->bool) SUBSET t ==> x IN s ==> x IN t`) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN MATCH_MP_TAC EXTENDS_APPEND1 THEN
    REWRITE_TAC[EXTENDS_REFL];
    ALL_TAC] THEN
  MP_TAC(SPECL [`APPEND w [i:bool]`; `x:real^3`] LEMMA_1_16_E) THEN
  ASM_REWRITE_TAC[IN_DIFF] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:bool list` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `~(u:bool list = [])` ASSUME_TAC THENL
   [UNDISCH_TAC `extends u (APPEND w [i:bool])` THEN
    ASM_CASES_TAC `u:bool list = []` THEN ASM_REWRITE_TAC[EXTENDS_NIL];
    ALL_TAC] THEN
  MATCH_MP_TAC(SET_RULE `!s. (y:A) IN s /\ s SUBSET t ==> y IN t`) THEN
  EXISTS_TAC `(P:bool list->real^3->bool) u` THEN CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `u:bool list` o check (fun th ->
      can (find_term ((=) `piv`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1) THEN
    ASM_SIMP_TAC[FUN_IN_IMAGE];
    FIRST_X_ASSUM MATCH_MP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC EXTENDS_TRANS THEN EXISTS_TAC `APPEND w [i:bool]` THEN
      ASM_SIMP_TAC[EXTENDS_APPEND1; EXTENDS_REFL];
      DISCH_THEN SUBST_ALL_TAC THEN
      FIRST_X_ASSUM(MP_TAC o MATCH_MP EXTENDS_LENGTH) THEN
      REWRITE_TAC[LENGTH_APPEND; LENGTH] THEN ARITH_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* Theorem 2.6 (A).                                                          *)
(* ------------------------------------------------------------------------- *)

let COMPACT_STDM = prove
 (`compact stdM`,
  SUBGOAL_THEN `stdM = frontier(interval[--vec 1:real^3,vec 1])`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_STDM; FRONTIER_CLOSED_INTERVAL; IN_DIFF;
                IN_INTERVAL; DIMINDEX_3; FORALL_3; VEC_COMPONENT;
                VECTOR_NEG_COMPONENT] THEN
    REAL_ARITH_TAC;
    MATCH_MP_TAC COMPACT_FRONTIER_BOUNDED THEN
    REWRITE_TAC[BOUNDED_INTERVAL]]);;

let COMPACT_STDA = prove
 (`compact stdA`,
  SUBGOAL_THEN
   `stdA = stdM INTER
           (({x:real^3 | x$1 = &1} UNION {x | x$1 = -- &1}) UNION
            ({x | x$2 = &1} UNION {x | x$2 = -- &1}))`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; stdA; IN_CROSS3; IN_STDM; IN_INTER; IN_UNION;
                IN_ELIM_THM; IN_SQ; IN_REAL_INTERVAL; VECTOR_2] THEN
    REAL_ARITH_TAC;
    MATCH_MP_TAC COMPACT_INTER_CLOSED THEN
    REWRITE_TAC[COMPACT_STDM] THEN
    REPEAT(MATCH_MP_TAC CLOSED_UNION THEN CONJ_TAC) THEN
    REWRITE_TAC[CLOSED_STANDARD_HYPERPLANE]]);;

let STDK_SUBSET_STDM = prove
 (`stdK SUBSET stdM`,
  REWRITE_TAC[SUBSET; IN_STDK] THEN X_GEN_TAC `x:real^3` THEN
  DISCH_THEN(MP_TAC o SPEC `1`) THEN REWRITE_TAC[LE_REFL] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:bool list` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC `u:bool list` QV_SUBSET_STDM) THEN
  ASM_REWRITE_TAC[GSYM LENGTH_EQ_NIL; ARITH_EQ; SUBSET] THEN
  ASM_MESON_TAC[]);;

let FINITE_SHORT_WORDS = prove
 (`!n. FINITE {v:bool list | LENGTH v < n}`,
  INDUCT_TAC THEN REWRITE_TAC[LT; EMPTY_GSPEC; FINITE_EMPTY] THEN
  REWRITE_TAC[SET_RULE `{x:A | P x \/ Q x} = {x | P x} UNION {x | Q x}`] THEN
  ASM_REWRITE_TAC[FINITE_UNION; FINITE_WORDS]);;

let PARAMF_CONTINUOUS_PIECES = prove
 (`!A P C G gA g.
        system A P C G /\ coherent A P C gA g
        ==> paramF G gA g continuous_on stdA /\
            !v. ~(v = []) ==> paramF G gA g continuous_on piv v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP DEFINITION_2_4 o CONJ
    (ASSUME `system (A:real^3->bool) P C G`)) THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[coherent] o check (fun th ->
      try fst(dest_const(fst(strip_comb(concl th)))) = "coherent"
      with Failure _ -> false)) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_ON_EQ THEN EXISTS_TAC `gA:real^3->real^3` THEN
    ASM_SIMP_TAC[] THEN ASM_MESON_TAC[homeomorphism];
    X_GEN_TAC `v:bool list` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`v:bool list`; `F`] LEMMA_1_15_B) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_TAC `p':real^3->real^2` o CONJUNCT1) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `v:bool list` o check (fun th ->
      can (find_term ((=) `cuff F`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_TAC `gv':real^3->real^2` o CONJUNCT1) THEN
    MATCH_MP_TAC CONTINUOUS_ON_EQ THEN
    EXISTS_TAC `(g:bool list->real^2->real^3) v o (p':real^3->real^2)` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[piv; FORALL_IN_IMAGE; o_THM] THEN
      X_GEN_TAC `z:real^2` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[] THEN AP_TERM_TAC THEN
      UNDISCH_TAC `homeomorphism (sq,qv v) (pmap v,(p':real^3->real^2))` THEN
      REWRITE_TAC[homeomorphism] THEN STRIP_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      MP_TAC LEMMA_1_10_B THEN
      UNDISCH_TAC `(z:real^2) IN pants` THEN SET_TAC[];
      MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
       [MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `qv v` THEN
        CONJ_TAC THENL [ASM_MESON_TAC[homeomorphism]; ALL_TAC] THEN
        REWRITE_TAC[PIV_SUBSET_QV];
        MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `pants` THEN
        CONJ_TAC THENL [ASM_MESON_TAC[homeomorphism]; ALL_TAC] THEN
        REWRITE_TAC[piv; GSYM IMAGE_o] THEN
        REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; o_THM] THEN
        UNDISCH_TAC `homeomorphism (sq,qv v) (pmap v,(p':real^3->real^2))` THEN
        REWRITE_TAC[homeomorphism] THEN STRIP_TAC THEN
        X_GEN_TAC `z:real^2` THEN DISCH_TAC THEN
        SUBGOAL_THEN `(z:real^2) IN sq` (fun th -> ASM_SIMP_TAC[th]) THEN
        MP_TAC LEMMA_1_10_B THEN
        UNDISCH_TAC `(z:real^2) IN pants` THEN SET_TAC[]]]]);;

let PARAMF_CONTINUOUS_STDMN = prove
 (`!A P C G gA g n.
        system A P C G /\ coherent A P C gA g
        ==> paramF G gA g continuous_on stdMn n`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP PARAMF_CONTINUOUS_PIECES) THEN
  MATCH_MP_TAC LEMMA_1_2_B THEN
  EXISTS_TAC `stdA INSERT {piv v | 1 <= LENGTH v /\ LENGTH v < n}` THEN
  REWRITE_TAC[UNIONS_INSERT; stdMn; FINITE_INSERT; FORALL_IN_INSERT] THEN
  REPEAT CONJ_TAC THENL
   [ONCE_REWRITE_TAC[SIMPLE_IMAGE_GEN] THEN MATCH_MP_TAC FINITE_IMAGE THEN
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{v:bool list | LENGTH v < n}` THEN
    REWRITE_TAC[FINITE_SHORT_WORDS] THEN SET_TAC[];
    MATCH_MP_TAC CLOSED_SUBSET THEN
    SIMP_TAC[COMPACT_STDA; COMPACT_IMP_CLOSED] THEN SET_TAC[];
    ASM_REWRITE_TAC[];
    REWRITE_TAC[FORALL_IN_GSPEC] THEN X_GEN_TAC `v:bool list` THEN
    STRIP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC CLOSED_SUBSET THEN
      SIMP_TAC[QV_COMPACT; COMPACT_IMP_CLOSED] THEN
      REWRITE_TAC[SUBSET; IN_UNION; UNIONS_GSPEC; IN_ELIM_THM] THEN
      ASM_MESON_TAC[];
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      REWRITE_TAC[GSYM LENGTH_EQ_NIL] THEN ASM_ARITH_TAC]]);;

let THEOREM_2_6_CONTINUOUS = prove
 (`!A P C G gA g.
        system A P C G /\ coherent A P C gA g
        ==> paramF G gA g continuous_on stdM`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[CONTINUOUS_ON_EQ_CONTINUOUS_WITHIN] THEN
  X_GEN_TAC `x:real^3` THEN DISCH_TAC THEN
  ASM_CASES_TAC `(x:real^3) IN stdK` THENL
   [ALL_TAC;
    MP_TAC(SPEC `x:real^3` LEMMA_1_16_C) THEN ASM_REWRITE_TAC[IN_DIFF] THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`n:num`; `U:real^3->bool`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`paramF G gA g`; `x:real^3`; `stdM`; `U:real^3->bool`]
      CONTINUOUS_WITHIN_OPEN_IN) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(SPECL [`A:real^3->bool`; `P:bool list->real^3->bool`;
                  `C:bool list->real^3->bool`; `G:bool list->real^3->bool`;
                  `gA:real^3->real^3`; `g:bool list->real^2->real^3`;
                  `n:num`] PARAMF_CONTINUOUS_STDMN) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `U:real^3->bool` o MATCH_MP
      (REWRITE_RULE[IMP_CONJ] CONTINUOUS_ON_SUBSET)) THEN
    ASM_REWRITE_TAC[CONTINUOUS_ON_EQ_CONTINUOUS_WITHIN] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP DEFINITION_2_4) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP LEMMA_2_5_D) THEN DISCH_TAC THEN
  REWRITE_TAC[continuous_within] THEN X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `e:real` o last o CONJUNCTS o
    REWRITE_RULE[system] o CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN
  MP_TAC(SPECL [`x:real^3`; `N + 1`] LEMMA_1_16_D) THEN
  ASM_REWRITE_TAC[ARITH_RULE `1 <= N + 1`] THEN
  DISCH_THEN(X_CHOOSE_THEN `U:real^3->bool` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(MP_TAC o SPEC `x:real^3` o CONJUNCT2 o
    GEN_REWRITE_RULE I [OPEN_IN_CONTAINS_BALL]) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `d:real` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `y:real^3` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!z. z IN qv(list_of_seq (branch x) (N + 1))
        ==> paramF G gA g z IN G(list_of_seq (branch x) N)`
  ASSUME_TAC THENL
   [REWRITE_TAC[LIST_OF_SEQ_SUC] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`list_of_seq (branch x) N`;
      `branch x N`] o check (fun th ->
        can (find_term ((=) `paramF`)) (concl th) &&
        can (find_term ((=) `qv`)) (concl th))) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `!y. x <= y /\ y < e ==> x < e`) THEN
  EXISTS_TAC `diameter((G:bool list->real^3->bool)
                         (list_of_seq (branch x) N))` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[dist] THEN MATCH_MP_TAC DIAMETER_BOUNDED_BOUND THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC COMPACT_IMP_BOUNDED THEN
      FIRST_ASSUM(fun th ->
        REWRITE_TAC[el 2 (CONJUNCTS(REWRITE_RULE[system] th))]);
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      UNDISCH_TAC `U SUBSET qv(list_of_seq (branch x) (N + 1))` THEN
      UNDISCH_TAC `ball(x:real^3,d) INTER stdM SUBSET U` THEN
      REWRITE_TAC[SUBSET; IN_INTER; IN_BALL] THEN
      ONCE_REWRITE_TAC[DIST_SYM] THEN ASM_MESON_TAC[];
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM SET_TAC[]];
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[LENGTH_LIST_OF_SEQ; LE_REFL]]);;

let PARAMF_FACTS = prove
 (`!A P C G gA g.
        system A P C G /\ coherent A P C gA g
        ==> (!x. x IN stdA ==> paramF G gA g x = gA x) /\
            (!v z. ~(v = []) /\ z IN pants
                   ==> paramF G gA g (pmap v z) = g v z) /\
            (!x y. x IN stdA /\ y IN stdA /\ gA x = gA y ==> x = y) /\
            (!v z z'. ~(v = []) /\ z IN pants /\ z' IN pants /\
                      g v z = g v z' ==> z = z') /\
            IMAGE gA stdA = A /\
            (!v. ~(v = [])
                 ==> IMAGE (g v) pants = P v /\ IMAGE (g v) sqj = C v) /\
            (!v j z. ~(v = []) /\ z IN sqj
                     ==> g (APPEND v [j]) z = g v (phi j z))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP DEFINITION_2_4 o CONJ
    (ASSUME `system (A:real^3->bool) P C G`)) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `coherent A P C gA (g:bool list->real^2->real^3)` THEN
  REWRITE_TAC[coherent] THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [UNDISCH_TAC `homeomorphism (stdA,A) (gA:real^3->real^3,g')` THEN
    REWRITE_TAC[homeomorphism] THEN MESON_TAC[];
    REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `v:bool list` o check (fun th ->
      can (find_term ((=) `cuff F`)) (concl th))) THEN
    ASM_REWRITE_TAC[homeomorphism] THEN ASM_MESON_TAC[];
    ASM_MESON_TAC[homeomorphism];
    REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `v:bool list` o check (fun th ->
      can (find_term ((=) `cuff F`)) (concl th))) THEN
    ASM_REWRITE_TAC[homeomorphism] THEN MESON_TAC[]]);;

let OUT_FORM = prove
 (`!x. x IN stdM DIFF stdK <=>
       x IN stdA \/ ?v z. ~(v = []) /\ z IN pants /\ x = pmap v z`,
  REWRITE_TAC[LEMMA_1_16_B; IN_UNION; UNIONS_GSPEC; IN_ELIM_THM; piv;
              IN_IMAGE] THEN
  MESON_TAC[]);;

(* Label the conjuncts of a theorem, for USE_THEN. *)

let LABEL_CONJUNCTS names th = EVERY (map2 LABEL_TAC names (CONJUNCTS th));;

let COHERENT_C_SQJ = prove
 (`!A P C G gA g v z.
        system A P C G /\ coherent A P C gA g /\
        ~(v = []) /\ z IN pants /\ g v z IN C v
        ==> z IN sqj`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`A:real^3->bool`; `P:bool list->real^3->bool`;
                `C:bool list->real^3->bool`; `G:bool list->real^3->bool`;
                `gA:real^3->real^3`; `g:bool list->real^2->real^3`]
    PARAMF_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_CONJUNCTS ["FA";"FP";"injA";"injP";"imA";"imP";"coh"]) THEN
  USE_THEN "imP" (MP_TAC o SPEC `v:bool list`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  DISCH_THEN(fun th -> UNDISCH_TAC
    `(g:bool list->real^2->real^3) v z IN C v` THEN
    REWRITE_TAC[GSYM th; IN_IMAGE]) THEN
  DISCH_THEN(X_CHOOSE_THEN `w:real^2` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `z:real^2 = w` (fun th -> ASM_REWRITE_TAC[th]) THEN
  USE_THEN "injP" MATCH_MP_TAC THEN EXISTS_TAC `v:bool list` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC LEMMA_1_10_C THEN ASM SET_TAC[]);;

let THEOREM_2_6_INJ_AP = prove
 (`!A P C G gA g x v z.
        system A P C G /\ coherent A P C gA g /\
        x IN stdA /\ ~(v = []) /\ z IN pants /\
        paramF G gA g x = paramF G gA g (pmap v z)
        ==> x = pmap v z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`A:real^3->bool`; `P:bool list->real^3->bool`;
                `C:bool list->real^3->bool`; `G:bool list->real^3->bool`;
                `gA:real^3->real^3`; `g:bool list->real^2->real^3`]
    PARAMF_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_CONJUNCTS ["FA";"FP";"injA";"injP";"imA";"imP";"coh"]) THEN
  MP_TAC(SPECL [`A:real^3->bool`; `P:bool list->real^3->bool`;
                `C:bool list->real^3->bool`; `G:bool list->real^3->bool`]
    LEMMA_2_2_F) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_CONJUNCTS ["f1";"f2";"f3";"f4"]) THEN
  SUBGOAL_THEN `(gA:real^3->real^3) x = g (v:bool list) (z:real^2)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `paramF G gA g (x:real^3) = paramF G gA g (pmap v (z:real^2))` THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(g:bool list->real^2->real^3) v z IN A INTER P v`
  MP_TAC THENL
   [REWRITE_TAC[IN_INTER] THEN CONJ_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
      USE_THEN "imA" (SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[FUN_IN_IMAGE];
      USE_THEN "imP" (MP_TAC o SPEC `v:bool list`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1) THEN
      ASM_SIMP_TAC[FUN_IN_IMAGE]];
    ALL_TAC] THEN
  ASM_CASES_TAC `?i. v = [i:bool]` THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `i:bool` SUBST_ALL_TAC) THEN
    USE_THEN "f1" (fun th -> REWRITE_TAC[th]) THEN DISCH_TAC THEN
    SUBGOAL_THEN `(z:real^2) IN sqj` ASSUME_TAC THENL
     [MATCH_MP_TAC COHERENT_C_SQJ THEN
      MAP_EVERY EXISTS_TAC
       [`A:real^3->bool`; `P:bool list->real^3->bool`;
        `C:bool list->real^3->bool`; `G:bool list->real^3->bool`;
        `gA:real^3->real^3`; `g:bool list->real^2->real^3`; `[i:bool]`] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `pmap [i] (z:real^2) IN stdA` ASSUME_TAC THENL
     [MP_TAC GAMV_IN_STDA THEN REWRITE_TAC[gamv; SUBSET] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN
      EXISTS_TAC `i:bool` THEN ASM_SIMP_TAC[FUN_IN_IMAGE];
      ALL_TAC] THEN
    USE_THEN "injA" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    TRANS_TAC EQ_TRANS `paramF G gA g (pmap [i] (z:real^2))` THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN USE_THEN "FP" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[NOT_CONS_NIL];
      USE_THEN "FA" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    USE_THEN "f3" (MP_TAC o SPEC `v:bool list`) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[]; SIMP_TAC[NOT_IN_EMPTY]]]);;

let THEOREM_2_6_INJ_CHILD = prove
 (`!A P C G gA g v j z z'.
        system A P C G /\ coherent A P C gA g /\
        ~(v = []) /\ z IN pants /\ z' IN pants /\
        g v z = g (APPEND v [j]) z'
        ==> pmap v z = pmap (APPEND v [j]) z'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`A:real^3->bool`; `P:bool list->real^3->bool`;
                `C:bool list->real^3->bool`; `G:bool list->real^3->bool`;
                `gA:real^3->real^3`; `g:bool list->real^2->real^3`]
    PARAMF_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_CONJUNCTS ["FA";"FP";"injA";"injP";"imA";"imP";"coh"]) THEN
  MP_TAC(SPECL [`A:real^3->bool`; `P:bool list->real^3->bool`;
                `C:bool list->real^3->bool`; `G:bool list->real^3->bool`]
    LEMMA_2_2_F) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_CONJUNCTS ["f1";"f2";"f3";"f4"]) THEN
  SUBGOAL_THEN `~(APPEND v [j:bool] = [])` ASSUME_TAC THENL
   [REWRITE_TAC[APPEND_EQ_NIL; NOT_CONS_NIL]; ALL_TAC] THEN
  SUBGOAL_THEN `(z':real^2) IN sqj` ASSUME_TAC THENL
   [MATCH_MP_TAC COHERENT_C_SQJ THEN
    MAP_EVERY EXISTS_TAC
     [`A:real^3->bool`; `P:bool list->real^3->bool`;
      `C:bool list->real^3->bool`; `G:bool list->real^3->bool`;
      `gA:real^3->real^3`; `g:bool list->real^2->real^3`;
      `APPEND v [j:bool]`] THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "f2" (MP_TAC o SPECL [`v:bool list`; `j:bool`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    REWRITE_TAC[IN_INTER] THEN CONJ_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        try lhs(concl th) = `(g:bool list->real^2->real^3) v z`
        with Failure _ -> false)) THEN
      USE_THEN "imP" (MP_TAC o SPEC `v:bool list`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1) THEN
      ASM_SIMP_TAC[FUN_IN_IMAGE];
      USE_THEN "imP" (MP_TAC o SPEC `APPEND v [j:bool]`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1) THEN
      ASM_SIMP_TAC[FUN_IN_IMAGE]];
    ALL_TAC] THEN
  SUBGOAL_THEN `phi j (z':real^2) IN pants` ASSUME_TAC THENL
   [MP_TAC LEMMA_1_10_C THEN REWRITE_TAC[cuff] THEN
    BOOL_CASES_TAC `j:bool` THEN REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SIMP_TAC[PMAP_APPEND; ASSUME `~(v:bool list = [])`; o_THM] THEN
  AP_TERM_TAC THEN
  USE_THEN "injP" MATCH_MP_TAC THEN EXISTS_TAC `v:bool list` THEN
  ASM_REWRITE_TAC[] THEN
  USE_THEN "coh" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let THEOREM_2_6_INJ_PP = prove
 (`!A P C G gA g v z v' z'.
        system A P C G /\ coherent A P C gA g /\
        ~(v = []) /\ z IN pants /\ ~(v' = []) /\ z' IN pants /\
        paramF G gA g (pmap v z) = paramF G gA g (pmap v' z')
        ==> pmap v z = pmap v' z'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`A:real^3->bool`; `P:bool list->real^3->bool`;
                `C:bool list->real^3->bool`; `G:bool list->real^3->bool`;
                `gA:real^3->real^3`; `g:bool list->real^2->real^3`]
    PARAMF_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_CONJUNCTS ["FA";"FP";"injA";"injP";"imA";"imP";"coh"]) THEN
  SUBGOAL_THEN `(g:bool list->real^2->real^3) v z = g v' z'` ASSUME_TAC THENL
   [UNDISCH_TAC `paramF G gA g (pmap v (z:real^2)) =
                 paramF G gA g (pmap v' (z':real^2))` THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `v':bool list = v` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN AP_TERM_TAC THEN
    USE_THEN "injP" MATCH_MP_TAC THEN EXISTS_TAC `v:bool list` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `?j. v' = APPEND v [j:bool]` THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `j:bool` SUBST_ALL_TAC) THEN
    MATCH_MP_TAC THEOREM_2_6_INJ_CHILD THEN
    MAP_EVERY EXISTS_TAC
     [`A:real^3->bool`; `P:bool list->real^3->bool`;
      `C:bool list->real^3->bool`; `G:bool list->real^3->bool`;
      `gA:real^3->real^3`; `g:bool list->real^2->real^3`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `?j. v = APPEND v' [j:bool]` THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `j:bool` SUBST_ALL_TAC) THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC THEOREM_2_6_INJ_CHILD THEN
    MAP_EVERY EXISTS_TAC
     [`A:real^3->bool`; `P:bool list->real^3->bool`;
      `C:bool list->real^3->bool`; `G:bool list->real^3->bool`;
      `gA:real^3->real^3`; `g:bool list->real^2->real^3`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`A:real^3->bool`; `P:bool list->real^3->bool`;
                `C:bool list->real^3->bool`; `G:bool list->real^3->bool`]
    LEMMA_2_2_F) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`v:bool list`; `v':bool list`] o last o
    CONJUNCTS) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[EXTENSION; IN_INTER; NOT_IN_EMPTY] THEN
  DISCH_THEN(MP_TAC o SPEC `(g:bool list->real^2->real^3) v z`) THEN
  USE_THEN "imP" (fun th ->
    MP_TAC(SPEC `v:bool list` th) THEN MP_TAC(SPEC `v':bool list` th)) THEN
  REWRITE_TAC[ASSUME `~(v:bool list = [])`;
              ASSUME `~(v':bool list = [])`] THEN
  DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1) THEN
  DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1) THEN
  MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN CONJ_TAC THENL
   [SIMP_TAC[FUN_IN_IMAGE; ASSUME `(z:real^2) IN pants`];
    REWRITE_TAC[ASSUME `(g:bool list->real^2->real^3) v z = g v' z'`] THEN
    SIMP_TAC[FUN_IN_IMAGE; ASSUME `(z':real^2) IN pants`]]);;

let PARAMF_IN_GAPS = prove
 (`!A P C G gA g x n.
        system A P C G /\ coherent A P C gA g /\ x IN stdK /\ 1 <= n
        ==> paramF G gA g x IN G(list_of_seq (branch x) n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP DEFINITION_2_4 o CONJ
    (ASSUME `system (A:real^3->bool) P C G`)) THEN
  DISCH_THEN(MP_TAC o SPEC `x:real^3` o last o CONJUNCTS) THEN
  ASM_REWRITE_TAC[EXTENSION; INTERS_GSPEC; IN_ELIM_THM; IN_SING] THEN
  DISCH_THEN(MP_TAC o SPEC `paramF G gA g (x:real^3)`) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let THEOREM_2_6_INJ_K_OUT = prove
 (`!A P C G gA g x y.
        system A P C G /\ coherent A P C gA g /\
        x IN stdK /\ y IN stdM DIFF stdK
        ==> ~(paramF G gA g x = paramF G gA g y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`A:real^3->bool`; `P:bool list->real^3->bool`;
                `C:bool list->real^3->bool`; `G:bool list->real^3->bool`;
                `gA:real^3->real^3`; `g:bool list->real^2->real^3`]
    PARAMF_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_CONJUNCTS ["FA";"FP";"injA";"injP";"imA";"imP";"coh"]) THEN
  MP_TAC(SPECL [`A:real^3->bool`; `P:bool list->real^3->bool`;
                `C:bool list->real^3->bool`; `G:bool list->real^3->bool`;
                `gA:real^3->real^3`; `g:bool list->real^2->real^3`;
                `x:real^3`] PARAMF_IN_GAPS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "gaps") THEN DISCH_TAC THEN
  UNDISCH_TAC `(y:real^3) IN stdM DIFF stdK` THEN
  REWRITE_TAC[OUT_FORM] THEN STRIP_TAC THENL
   [MP_TAC(SPECL [`A:real^3->bool`; `P:bool list->real^3->bool`;
                  `C:bool list->real^3->bool`; `G:bool list->real^3->bool`;
                  `list_of_seq (branch x) 1`] LEMMA_2_2_E) THEN
    ASM_REWRITE_TAC[LIST_OF_SEQ_EQ_NIL; ARITH_EQ] THEN
    REWRITE_TAC[EXTENSION; IN_INTER; NOT_IN_EMPTY] THEN
    DISCH_THEN(MP_TAC o SPEC `paramF G gA g (x:real^3)`) THEN
    REWRITE_TAC[DE_MORGAN_THM] THEN STRIP_TAC THEN POP_ASSUM MP_TAC THENL
     [REWRITE_TAC[ASSUME `paramF G gA g (x:real^3) = paramF G gA g y`] THEN
      USE_THEN "FA" (fun th -> REWRITE_TAC[MATCH_MP th
        (ASSUME `(y:real^3) IN stdA`)]) THEN
      USE_THEN "imA" (SUBST1_TAC o SYM) THEN ASM_SIMP_TAC[FUN_IN_IMAGE];
      USE_THEN "gaps" (fun th -> REWRITE_TAC[MATCH_MP th
        (ARITH_RULE `1 <= 1`)])];
    ALL_TAC] THEN
  ABBREV_TAC `u = list_of_seq (branch x) (LENGTH(v:bool list) + 1)` THEN
  SUBGOAL_THEN `~(u:bool list = []) /\ LENGTH u = LENGTH(v:bool list) + 1`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "u" THEN
    REWRITE_TAC[LIST_OF_SEQ_EQ_NIL; LENGTH_LIST_OF_SEQ] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(P:bool list->real^3->bool) v INTER G (u:bool list) = {}`
  MP_TAC THENL
   [ASM_CASES_TAC `extends u (v:bool list)` THENL
     [MATCH_MP_TAC LEMMA_2_2_D THEN
      MAP_EVERY EXISTS_TAC [`A:real^3->bool`; `C:bool list->real^3->bool`] THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `LENGTH(v:bool list) = LENGTH v + 1` THEN ARITH_TAC;
      MP_TAC(SPECL [`A:real^3->bool`; `P:bool list->real^3->bool`;
                    `C:bool list->real^3->bool`; `G:bool list->real^3->bool`]
        LEMMA_2_2_C) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPECL [`u:bool list`; `v:bool list`] o last o
        CONJUNCTS) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[incomparable] THEN
        DISCH_THEN(MP_TAC o MATCH_MP EXTENDS_LENGTH) THEN ASM_ARITH_TAC;
        SET_TAC[]]];
    ALL_TAC] THEN
  REWRITE_TAC[EXTENSION; IN_INTER; NOT_IN_EMPTY] THEN
  DISCH_THEN(MP_TAC o SPEC `paramF G gA g (x:real^3)`) THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[ASSUME `paramF G gA g (x:real^3) = paramF G gA g y`] THEN
    SUBST1_TAC(ASSUME `(y:real^3) = pmap v (z:real^2)`) THEN
    USE_THEN "FP" (fun th -> REWRITE_TAC[MATCH_MP th (CONJ
      (ASSUME `~(v:bool list = [])`) (ASSUME `(z:real^2) IN pants`))]) THEN
    USE_THEN "imP" (MP_TAC o SPEC `v:bool list`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1) THEN
    SIMP_TAC[FUN_IN_IMAGE; ASSUME `(z:real^2) IN pants`];
    EXPAND_TAC "u" THEN USE_THEN "gaps" MATCH_MP_TAC THEN ARITH_TAC]);;

let LIST_OF_SEQ_AGREE = prove
 (`!b:num->A b' k. (!i. i < k ==> b i = b' i)
                    ==> list_of_seq b k = list_of_seq b' k`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN REWRITE_TAC[list_of_seq] THEN
  DISCH_TAC THEN BINOP_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    AP_THM_TAC THEN AP_TERM_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ARITH_TAC]);;

let THEOREM_2_6_INJ_K_K = prove
 (`!A P C G gA g x y.
        system A P C G /\ coherent A P C gA g /\
        x IN stdK /\ y IN stdK /\ paramF G gA g x = paramF G gA g y
        ==> x = y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `branch x = branch y` THENL
   [MATCH_MP_TAC(CONJUNCT2 LEMMA_1_16_A) THEN
    EXISTS_TAC `branch x` THEN ASM_SIMP_TAC[LEMMA_1_16_A_BRANCH] THEN
    ONCE_REWRITE_TAC[ASSUME `branch x = branch y`] THEN
    ASM_SIMP_TAC[LEMMA_1_16_A_BRANCH];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE RAND_CONV [FUN_EQ_THM]) THEN
  REWRITE_TAC[NOT_FORALL_THM] THEN
  GEN_REWRITE_TAC LAND_CONV [num_WOP] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `list_of_seq (branch x) k = list_of_seq (branch y) k`
  ASSUME_TAC THENL
   [MATCH_MP_TAC LIST_OF_SEQ_AGREE THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`A:real^3->bool`; `P:bool list->real^3->bool`;
                `C:bool list->real^3->bool`; `G:bool list->real^3->bool`;
                `gA:real^3->real^3`; `g:bool list->real^2->real^3`]
    PARAMF_IN_GAPS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    MP_TAC(SPECL [`x:real^3`; `k + 1`] th) THEN
    MP_TAC(SPECL [`y:real^3`; `k + 1`] th)) THEN
  ASM_REWRITE_TAC[ARITH_RULE `1 <= k + 1`; LIST_OF_SEQ_SUC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `list_of_seq (branch y) k` o el 5 o
    CONJUNCTS o REWRITE_RULE[system] o check (fun th ->
      try fst(dest_const(fst(strip_comb(concl th)))) = "system"
      with Failure _ -> false)) THEN
  UNDISCH_TAC `~(branch x k = branch y k)` THEN
  BOOL_CASES_TAC `branch x k` THEN BOOL_CASES_TAC `branch y k` THEN
  REWRITE_TAC[] THEN SET_TAC[]);;

let THEOREM_2_6_INJECTIVE = prove
 (`!A P C G gA g x y.
        system A P C G /\ coherent A P C gA g /\
        x IN stdM /\ y IN stdM /\ paramF G gA g x = paramF G gA g y
        ==> x = y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `(x:real^3) IN stdK` THEN
  ASM_CASES_TAC `(y:real^3) IN stdK` THENL
   [MATCH_MP_TAC THEOREM_2_6_INJ_K_K THEN ASM_MESON_TAC[];
    MP_TAC(SPECL [`A:real^3->bool`; `P:bool list->real^3->bool`;
                  `C:bool list->real^3->bool`; `G:bool list->real^3->bool`;
                  `gA:real^3->real^3`; `g:bool list->real^2->real^3`;
                  `x:real^3`; `y:real^3`] THEOREM_2_6_INJ_K_OUT) THEN
    ASM_REWRITE_TAC[IN_DIFF];
    MP_TAC(SPECL [`A:real^3->bool`; `P:bool list->real^3->bool`;
                  `C:bool list->real^3->bool`; `G:bool list->real^3->bool`;
                  `gA:real^3->real^3`; `g:bool list->real^2->real^3`;
                  `y:real^3`; `x:real^3`] THEOREM_2_6_INJ_K_OUT) THEN
    ASM_REWRITE_TAC[IN_DIFF];
    ALL_TAC] THEN
  MP_TAC(SPECL [`A:real^3->bool`; `P:bool list->real^3->bool`;
                `C:bool list->real^3->bool`; `G:bool list->real^3->bool`;
                `gA:real^3->real^3`; `g:bool list->real^2->real^3`]
    PARAMF_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_CONJUNCTS ["FA";"FP";"injA";"injP";"imA";"imP";"coh"]) THEN
  SUBGOAL_THEN `(x:real^3) IN stdM DIFF stdK /\ (y:real^3) IN stdM DIFF stdK`
  MP_TAC THENL [ASM_REWRITE_TAC[IN_DIFF]; ALL_TAC] THEN
  REWRITE_TAC[OUT_FORM] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (DISJ_CASES_THEN STRIP_ASSUME_TAC) (DISJ_CASES_THEN STRIP_ASSUME_TAC))
  THENL
   [USE_THEN "injA" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `paramF G gA g (x:real^3) = paramF G gA g y` THEN
    USE_THEN "FA" (fun th -> SIMP_TAC[th; ASSUME `(x:real^3) IN stdA`;
                                      ASSUME `(y:real^3) IN stdA`]);
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    MATCH_MP_TAC THEOREM_2_6_INJ_AP THEN
    MAP_EVERY EXISTS_TAC
     [`A:real^3->bool`; `P:bool list->real^3->bool`;
      `C:bool list->real^3->bool`; `G:bool list->real^3->bool`;
      `gA:real^3->real^3`; `g:bool list->real^2->real^3`] THEN
    ASM_REWRITE_TAC[];
    FIRST_X_ASSUM SUBST_ALL_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC THEOREM_2_6_INJ_AP THEN
    MAP_EVERY EXISTS_TAC
     [`A:real^3->bool`; `P:bool list->real^3->bool`;
      `C:bool list->real^3->bool`; `G:bool list->real^3->bool`;
      `gA:real^3->real^3`; `g:bool list->real^2->real^3`] THEN
    ASM_REWRITE_TAC[];
    SUBST_ALL_TAC(ASSUME `(x:real^3) = pmap v (z:real^2)`) THEN
    SUBST_ALL_TAC(ASSUME `(y:real^3) = pmap v' (z':real^2)`) THEN
    MATCH_MP_TAC THEOREM_2_6_INJ_PP THEN
    MAP_EVERY EXISTS_TAC
     [`A:real^3->bool`; `P:bool list->real^3->bool`;
      `C:bool list->real^3->bool`; `G:bool list->real^3->bool`;
      `gA:real^3->real^3`; `g:bool list->real^2->real^3`] THEN
    ASM_REWRITE_TAC[]]);;

let THEOREM_2_6_IMAGE_OUT = prove
 (`!A P C G gA g.
        system A P C G /\ coherent A P C gA g
        ==> IMAGE (paramF G gA g) (stdM DIFF stdK) = sysS A P`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LEMMA_2_5_C) THEN
  REWRITE_TAC[LEMMA_1_16_B; sysS; IMAGE_UNION] THEN ASM_REWRITE_TAC[] THEN
  AP_TERM_TAC THEN
  REWRITE_TAC[EXTENSION; IN_IMAGE; UNIONS_GSPEC; IN_ELIM_THM] THEN
  X_GEN_TAC `y:real^3` THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `x:real^3` (CONJUNCTS_THEN2 SUBST1_TAC
      (X_CHOOSE_THEN `v:bool list` STRIP_ASSUME_TAC))) THEN
    EXISTS_TAC `v:bool list` THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `v:bool list`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1) THEN
    ASM_SIMP_TAC[FUN_IN_IMAGE];
    DISCH_THEN(X_CHOOSE_THEN `v:bool list` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `v:bool list`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    REWRITE_TAC[EXTENSION; IN_IMAGE] THEN
    DISCH_THEN(MP_TAC o SPEC `y:real^3`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:real^3` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `x:real^3` THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `v:bool list` THEN ASM_REWRITE_TAC[]]);;

let THEOREM_2_6 = prove
 (`!A P C G gA g.
        system A P C G /\ coherent A P C gA g
        ==> (?Finv. homeomorphism (stdM,sysphere A P) (paramF G gA g,Finv)) /\
            sysphere A P homeomorphic sphere(vec 0:real^3,&1) /\
            sysphere A P = sysS A P UNION IMAGE (paramF G gA g) stdK /\
            IMAGE (paramF G gA g) stdK INTER sysS A P = {}`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP THEOREM_2_6_CONTINUOUS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP THEOREM_2_6_IMAGE_OUT) THEN
  SUBGOAL_THEN
   `IMAGE (paramF G gA g) stdM =
    sysS A P UNION IMAGE (paramF G gA g) stdK`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN REWRITE_TAC[GSYM IMAGE_UNION] THEN
    AP_TERM_TAC THEN MP_TAC STDK_SUBSET_STDM THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (paramF G gA g) stdK INTER sysS A P = {}`
  ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      if can (find_term ((=) `stdM DIFF stdK`)) (concl th)
      then REWRITE_TAC[SYM th] else failwith "no") THEN
    REWRITE_TAC[EXTENSION; IN_INTER; NOT_IN_EMPTY; IN_IMAGE] THEN
    X_GEN_TAC `y:real^3` THEN
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `x:real^3` STRIP_ASSUME_TAC)
      (X_CHOOSE_THEN `x':real^3` STRIP_ASSUME_TAC)) THEN
    MP_TAC(SPECL [`A:real^3->bool`; `P:bool list->real^3->bool`;
                  `C:bool list->real^3->bool`; `G:bool list->real^3->bool`;
                  `gA:real^3->real^3`; `g:bool list->real^2->real^3`;
                  `x:real^3`; `x':real^3`] THEOREM_2_6_INJ_K_OUT) THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `sysphere A P = IMAGE (paramF G gA g) stdM` ASSUME_TAC THENL
   [REWRITE_TAC[sysphere] THEN MATCH_MP_TAC SUBSET_ANTISYM THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC CLOSURE_MINIMAL THEN CONJ_TAC THENL
       [ASM SET_TAC[];
        MATCH_MP_TAC COMPACT_IMP_CLOSED THEN
        MATCH_MP_TAC COMPACT_CONTINUOUS_IMAGE THEN
        ASM_REWRITE_TAC[COMPACT_STDM]];
      ASM_REWRITE_TAC[UNION_SUBSET; CLOSURE_SUBSET] THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `x:real^3` THEN
      DISCH_TAC THEN REWRITE_TAC[CLOSURE_APPROACHABLE] THEN
      X_GEN_TAC `e:real` THEN DISCH_TAC THEN
      FIRST_ASSUM(MP_TAC o SPEC `e:real` o last o CONJUNCTS o
        REWRITE_RULE[system] o CONJUNCT1) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN
      ABBREV_TAC `w = list_of_seq (branch x) (N + 1)` THEN
      SUBGOAL_THEN `?s. s IN (P:bool list->real^3->bool) (APPEND w [F])`
      STRIP_ASSUME_TAC THENL
       [MP_TAC(SPECL [`A:real^3->bool`; `P:bool list->real^3->bool`;
                      `C:bool list->real^3->bool`; `G:bool list->real^3->bool`;
                      `gA:real^3->real^3`; `g:bool list->real^2->real^3`]
          LEMMA_2_5_C) THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_THEN(MP_TAC o SPEC `APPEND w [F]` o CONJUNCT2) THEN
        REWRITE_TAC[APPEND_EQ_NIL; NOT_CONS_NIL] THEN
        DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1) THEN
        REWRITE_TAC[piv; IN_IMAGE] THEN
        MP_TAC(SPEC `&0` ESQ_IN_SQJ) THEN MP_TAC LEMMA_1_10_C THEN
        SET_TAC[];
        ALL_TAC] THEN
      EXISTS_TAC `s:real^3` THEN CONJ_TAC THENL
       [REWRITE_TAC[sysS; IN_UNION; UNIONS_GSPEC; IN_ELIM_THM] THEN
        DISJ2_TAC THEN EXISTS_TAC `APPEND w [F]` THEN
        ASM_REWRITE_TAC[APPEND_EQ_NIL; NOT_CONS_NIL];
        ALL_TAC] THEN
      MATCH_MP_TAC(REAL_ARITH `!y. x <= y /\ y < e ==> x < e`) THEN
      EXISTS_TAC `diameter((G:bool list->real^3->bool) w)` THEN
      CONJ_TAC THENL
       [REWRITE_TAC[dist] THEN MATCH_MP_TAC DIAMETER_BOUNDED_BOUND THEN
        REPEAT CONJ_TAC THENL
         [MATCH_MP_TAC COMPACT_IMP_BOUNDED THEN
          FIRST_ASSUM(fun th ->
            REWRITE_TAC[el 2 (CONJUNCTS(REWRITE_RULE[system] th))]);
          FIRST_ASSUM(MP_TAC o SPEC `w:bool list` o el 2 o CONJUNCTS o
            REWRITE_RULE[system] o CONJUNCT1) THEN
          ASM SET_TAC[];
          EXPAND_TAC "w" THEN MATCH_MP_TAC PARAMF_IN_GAPS THEN
          MAP_EVERY EXISTS_TAC
           [`A:real^3->bool`; `P:bool list->real^3->bool`;
            `C:bool list->real^3->bool`] THEN
          ASM_REWRITE_TAC[] THEN ARITH_TAC];
        FIRST_X_ASSUM MATCH_MP_TAC THEN EXPAND_TAC "w" THEN
        REWRITE_TAC[LENGTH_LIST_OF_SEQ] THEN ARITH_TAC]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`paramF G gA g`; `stdM`] LEMMA_1_2_A) THEN
  REWRITE_TAC[COMPACT_STDM; ASSUME `paramF G gA g continuous_on stdM`] THEN
  ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC THEOREM_2_6_INJECTIVE THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM(ASSUME `sysphere A P = IMAGE (paramF G gA g) stdM`)] THEN
  DISCH_THEN(X_CHOOSE_TAC `Finv:real^3->real^3`) THEN
  REPEAT CONJ_TAC THENL
   [EXISTS_TAC `Finv:real^3->real^3` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC(ISPECL [`sysphere A P`; `stdM`; `sphere(vec 0:real^3,&1)`]
      HOMEOMORPHIC_TRANS) THEN
    REWRITE_TAC[LEMMA_1_15_I] THEN ONCE_REWRITE_TAC[HOMEOMORPHIC_SYM] THEN
    REWRITE_TAC[homeomorphic] THEN
    MAP_EVERY EXISTS_TAC [`paramF G gA g`; `Finv:real^3->real^3`] THEN
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[]]);;

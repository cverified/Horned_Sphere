(* ========================================================================= *)
(* Alexander's horned sphere.                                                *)
(* Section 5 of the blueprint: a template.                                   *)
(*                                                                           *)
(* The only section with coordinates.  A point (x,y,z) of R^3 is p, with     *)
(* x = p$1, y = p$2 and z = p$3.  Every definition is an explicit term.      *)
(* ========================================================================= *)

needs "src/s4-templates.ml";;

(* kX = {kz | z IN X} for X in R^2, and clamp(v,l,h) = max(l,min(h,v)). *)

let scaled = new_definition
  `scaled k (X:real^2->bool) = {k % z | z IN X}`;;

let clamp = new_definition
  `clamp v l h = max l (min h v)`;;

(* ------------------------------------------------------------------------- *)
(* Definition 5.1: the gap.  exsinv i is the inverse of exs i.               *)
(* ------------------------------------------------------------------------- *)

let exG = new_definition
  `exG = cross3 (scaled (&20) sq) (real_interval[-- &10,&10])`;;

let exL = new_definition
  `exL = cross3 (scaled (&20) sqj) (real_interval[-- &10,&10])`;;

let exD = new_definition
  `exD i = cross3 (scaled (&20) sq) {if i then &10 else -- &10}`;;

let exC = new_definition
  `exC i = cross3 (scaled (&20) sqj) {if i then &10 else -- &10}`;;

let exs = new_definition
  `exs i (p:real^3) =
   if i then vector[--(p$2) / &10; p$3 / &10; p$1 / &10 - &5]
   else vector[p$3 / &10; p$2 / &10; &5 - p$1 / &10]:real^3`;;

let exsinv = new_definition
  `exsinv i (p:real^3) =
   if i then vector[&10 * p$3 + &50; -- &10 * p$1; &10 * p$2]
   else vector[&50 - &10 * p$3; &10 * p$2; &10 * p$1]:real^3`;;

(* ------------------------------------------------------------------------- *)
(* Lemma 5.2.                                                                *)
(* ------------------------------------------------------------------------- *)

let IN_SCALED = prove
 (`!k X z. ~(k = &0) ==> (z IN scaled k X <=> inv k % z IN X)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[scaled; IN_ELIM_THM] THEN EQ_TAC THENL
   [STRIP_TAC THEN ASM_SIMP_TAC[VECTOR_MUL_ASSOC; REAL_MUL_LINV;
                               VECTOR_MUL_LID];
    DISCH_TAC THEN EXISTS_TAC `inv k % z:real^2` THEN
    ASM_SIMP_TAC[VECTOR_MUL_ASSOC; REAL_MUL_RINV; VECTOR_MUL_LID]]);;

let IN_SCALED_20 = prove
 (`(!z. z IN scaled (&20) sq <=> abs(z$1) <= &20 /\ abs(z$2) <= &20) /\
   (!z. z IN scaled (&20) sqj <=> max (abs(z$1)) (abs(z$2)) = &20)`,
  SIMP_TAC[IN_SCALED; REAL_OF_NUM_EQ; ARITH_EQ; IN_SQ;
           VECTOR_MUL_COMPONENT] THEN
  REAL_ARITH_TAC);;

let IN_EXG = prove
 (`(!p. p IN exG <=> abs(p$1) <= &20 /\ abs(p$2) <= &20 /\ abs(p$3) <= &10) /\
   (!p. p IN exL <=> max (abs(p$1)) (abs(p$2)) = &20 /\ abs(p$3) <= &10) /\
   (!i p. p IN exD i <=> abs(p$1) <= &20 /\ abs(p$2) <= &20 /\
                         p$3 = (if i then &10 else -- &10)) /\
   (!i p. p IN exC i <=> max (abs(p$1)) (abs(p$2)) = &20 /\
                         p$3 = (if i then &10 else -- &10))`,
  REWRITE_TAC[exG; exL; exD; exC; IN_CROSS3; IN_SCALED_20; VECTOR_2;
              IN_REAL_INTERVAL; IN_SING] THEN
  REAL_ARITH_TAC);;

let EXS_INV = prove
 (`!i p. exsinv i (exs i p) = p /\ exs i (exsinv i p) = p`,
  REPEAT GEN_TAC THEN BOOL_CASES_TAC `i:bool` THEN
  REWRITE_TAC[exs; exsinv; CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3] THEN
  REAL_ARITH_TAC);;

let IN_IMAGE_EXS = prove
 (`!i X y. y IN IMAGE (exs i) X <=> exsinv i y IN X`,
  REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[EXS_INV]);;

let EXS_COMPONENTS = prove
 (`(!p. (exs F p)$1 = p$3 / &10 /\ (exs F p)$2 = p$2 / &10 /\
        (exs F p)$3 = &5 - p$1 / &10) /\
   (!p. (exs T p)$1 = --(p$2) / &10 /\ (exs T p)$2 = p$3 / &10 /\
        (exs T p)$3 = p$1 / &10 - &5) /\
   (!p. (exsinv F p)$1 = &50 - &10 * p$3 /\ (exsinv F p)$2 = &10 * p$2 /\
        (exsinv F p)$3 = &10 * p$1) /\
   (!p. (exsinv T p)$1 = &10 * p$3 + &50 /\ (exsinv T p)$2 = -- &10 * p$1 /\
        (exsinv T p)$3 = &10 * p$2)`,
  REWRITE_TAC[exs; exsinv; VECTOR_3]);;

let EXS_DIST = prove
 (`!i x y. dist(exs i x,exs i y) = &1 / &10 * dist(x,y)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[dist] THEN
  SUBGOAL_THEN `&1 / &10 * norm(x - y:real^3) = norm(&1 / &10 % (x - y))`
  SUBST1_TAC THENL
   [REWRITE_TAC[NORM_MUL] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[NORM_EQ; DOT_3; VECTOR_SUB_COMPONENT; VECTOR_MUL_COMPONENT] THEN
  BOOL_CASES_TAC `i:bool` THEN REWRITE_TAC[EXS_COMPONENTS] THEN
  REAL_ARITH_TAC);;

let EXG_INTERVAL = prove
 (`exG = interval[vector[-- &20; -- &20; -- &10],vector[&20; &20; &10]]`,
  REWRITE_TAC[EXTENSION; IN_EXG; IN_INTERVAL; DIMINDEX_3; FORALL_3;
              VECTOR_3] THEN
  REAL_ARITH_TAC);;

let EXSINV_DIST = prove
 (`!i x y. dist(exsinv i x,exsinv i y) = &10 * dist(x,y)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[dist] THEN
  SUBGOAL_THEN `&10 * norm(x - y:real^3) = norm(&10 % (x - y))`
  SUBST1_TAC THENL
   [REWRITE_TAC[NORM_MUL] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[NORM_EQ; DOT_3; VECTOR_SUB_COMPONENT; VECTOR_MUL_COMPONENT] THEN
  BOOL_CASES_TAC `i:bool` THEN REWRITE_TAC[EXS_COMPONENTS] THEN
  REAL_ARITH_TAC);;

let LEMMA_5_2_B = prove
 (`IMAGE (exs F) exG =
   interval[vector[-- &1; -- &2; &3],vector[&1; &2; &7]] /\
   IMAGE (exs T) exG =
   interval[vector[-- &2; -- &1; -- &7],vector[&2; &1; -- &3]]`,
  REWRITE_TAC[EXTENSION; IN_IMAGE_EXS; IN_EXG; EXS_COMPONENTS; IN_INTERVAL;
              DIMINDEX_3; FORALL_3; VECTOR_3] THEN
  REAL_ARITH_TAC);;

let LEMMA_5_2_A = prove
 (`(!i. homeomorphism ((:real^3),(:real^3)) (exs i,exsinv i) /\
        !x y. dist(exs i x,exs i y) = &1 / &10 * dist(x,y)) /\
   compact exG /\ frontier exG = exL UNION exD F UNION exD T /\
   (!i. exL INTER exD i = exC i) /\ exD F INTER exD T = {} /\
   IMAGE (exs F) exG UNION IMAGE (exs T) exG SUBSET interior exG /\
   IMAGE (exs F) exG INTER IMAGE (exs T) exG = {}`,
  REWRITE_TAC[EXS_DIST] THEN REPEAT CONJ_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[HOMEOMORPHISM; SUBSET_UNIV; EXS_INV] THEN
    CONJ_TAC THEN MATCH_MP_TAC LIPSCHITZ_IMP_CONTINUOUS_ON THEN
    REWRITE_TAC[GSYM dist; EXS_DIST; EXSINV_DIST] THEN
    MESON_TAC[REAL_LE_REFL];
    REWRITE_TAC[EXG_INTERVAL; COMPACT_INTERVAL];
    REWRITE_TAC[EXG_INTERVAL; FRONTIER_CLOSED_INTERVAL] THEN
    REWRITE_TAC[GSYM EXG_INTERVAL] THEN
    REWRITE_TAC[EXTENSION; IN_DIFF; IN_UNION; IN_EXG; IN_INTERVAL;
                DIMINDEX_3; FORALL_3; VECTOR_3] THEN
    REAL_ARITH_TAC;
    REWRITE_TAC[EXTENSION; IN_INTER; IN_EXG] THEN
    GEN_TAC THEN GEN_TAC THEN BOOL_CASES_TAC `i:bool` THEN REAL_ARITH_TAC;
    REWRITE_TAC[EXTENSION; IN_INTER; IN_EXG; NOT_IN_EMPTY] THEN
    REAL_ARITH_TAC;
    REWRITE_TAC[LEMMA_5_2_B; EXG_INTERVAL; INTERIOR_CLOSED_INTERVAL] THEN
    REWRITE_TAC[SUBSET; IN_UNION; IN_INTERVAL; DIMINDEX_3; FORALL_3;
                VECTOR_3] THEN
    REAL_ARITH_TAC;
    REWRITE_TAC[LEMMA_5_2_B; EXTENSION; IN_INTER; NOT_IN_EMPTY; IN_INTERVAL;
                DIMINDEX_3; FORALL_3; VECTOR_3] THEN
    REAL_ARITH_TAC]);;

let LEMMA_5_2_C = prove
 (`IMAGE (exs F) (exD F) = {p | p IN IMAGE (exs F) exG /\ p$1 = -- &1} /\
   IMAGE (exs F) (exD T) = {p | p IN IMAGE (exs F) exG /\ p$1 = &1} /\
   IMAGE (exs T) (exD F) = {p | p IN IMAGE (exs T) exG /\ p$2 = -- &1} /\
   IMAGE (exs T) (exD T) = {p | p IN IMAGE (exs T) exG /\ p$2 = &1}`,
  REWRITE_TAC[EXTENSION; IN_IMAGE_EXS; IN_EXG; EXS_COMPONENTS; IN_ELIM_THM]
  THEN REAL_ARITH_TAC);;

let LEMMA_5_2_D = prove
 (`IMAGE (exs F) {p | p IN exG /\ p$1 = -- &20} =
   {p | p IN IMAGE (exs F) exG /\ p$3 = &7} /\
   IMAGE (exs F) {p | p IN exG /\ p$1 = &20} =
   {p | p IN IMAGE (exs F) exG /\ p$3 = &3} /\
   IMAGE (exs T) {p | p IN exG /\ p$1 = -- &20} =
   {p | p IN IMAGE (exs T) exG /\ p$3 = -- &7} /\
   IMAGE (exs T) {p | p IN exG /\ p$1 = &20} =
   {p | p IN IMAGE (exs T) exG /\ p$3 = -- &3} /\
   IMAGE (exs F) {p | p IN exG /\ p$2 = -- &20} SUBSET {p | p$2 = -- &2} /\
   IMAGE (exs F) {p | p IN exG /\ p$2 = &20} SUBSET {p | p$2 = &2} /\
   IMAGE (exs T) {p | p IN exG /\ p$2 = -- &20} SUBSET {p | p$1 = &2} /\
   IMAGE (exs T) {p | p IN exG /\ p$2 = &20} SUBSET {p | p$1 = -- &2}`,
  REWRITE_TAC[EXTENSION; SUBSET; IN_IMAGE_EXS; IN_EXG; EXS_COMPONENTS;
              IN_ELIM_THM] THEN
  REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Definition 5.3: the pieces.                                               *)
(* ------------------------------------------------------------------------- *)

let explate = new_definition
  `explate = cross3 (scaled (&20) pants) {-- &10}`;;

let exprongm = new_definition
  `exprongm =
   {vector[q$1 + tau; q$2; -- &10 + tau]:real^3 |
    q IN scaled (&20) (cuff F) /\ &0 <= tau /\ tau <= -- &1 - q$1}`;;

let exprongp = new_definition
  `exprongp =
   {vector[q$1 - tau; q$2; -- &10 + tau]:real^3 |
    q IN scaled (&20) (cuff T) /\ &0 <= tau /\ tau <= q$1 - &1}`;;

let exrho = new_definition
  `exrho (p:real^3) = vector[p$2; p$1; --(p$3)]:real^3`;;

let exP = new_definition
  `exP i = if i then IMAGE exrho (explate UNION exprongm UNION exprongp)
           else explate UNION exprongm UNION exprongp`;;

let excc = new_definition
  `excc j = if j then vector[&4 / &5; &0] else vector[-- &4 / &5; &0]:real^2`;;

let exsigma = new_definition
  `exsigma j = if j then -- &1 else &1`;;

let exg0 = new_definition
  `exg0 (z:real^2) =
   if &3 / &20 <= supnorm(z - excc F) /\ &3 / &20 <= supnorm(z - excc T)
   then emb (&20 % z) (-- &10)
   else let j = supnorm(z - excc T) < &3 / &20 in
        let r = supnorm(z - excc j) in
        if &1 / &8 <= r
        then emb (&20 % (excc j + ((&2 * r - &3 / &20) / r) % (z - excc j)))
                 (-- &10)
        else let q = &20 % (excc j + inv(&10 * r) % (z - excc j)) in
             let tau = (&5 - &40 * r) * (-- &1 - exsigma j * q$1) in
             vector[q$1 + exsigma j * tau; q$2; -- &10 + tau]`;;

(* ------------------------------------------------------------------------- *)
(* Lemma 5.4: the pieces.                                                    *)
(* ------------------------------------------------------------------------- *)

let IN_SCALED_PIECES = prove
 (`(!q. q IN scaled (&20) pants <=>
        abs(q$1) <= &20 /\ abs(q$2) <= &20 /\
        ~(abs(q$1 + &16) < &2 /\ abs(q$2) < &2) /\
        ~(abs(q$1 - &16) < &2 /\ abs(q$2) < &2)) /\
   (!q. q IN scaled (&20) (cuff F) <=>
        max (abs(q$1 + &16)) (abs(q$2)) = &2) /\
   (!q. q IN scaled (&20) (cuff T) <=>
        max (abs(q$1 - &16)) (abs(q$2)) = &2)`,
  SIMP_TAC[IN_SCALED; REAL_OF_NUM_EQ; ARITH_EQ; IN_PANTS; cuff; PHI_IMAGE;
           IN_SQ; VECTOR_MUL_COMPONENT; VECTOR_ADD_COMPONENT;
           VECTOR_SUB_COMPONENT; VECTOR_2] THEN
  REAL_ARITH_TAC);;

let IN_EXPIECES = prove
 (`(!p. p IN explate <=>
        vector[p$1; p$2] IN scaled (&20) pants /\ p$3 = -- &10) /\
   (!p. p IN exprongm <=>
        max (abs(p$1 - p$3 + &6)) (abs(p$2)) = &2 /\
        -- &10 <= p$3 /\ p$1 <= -- &1) /\
   (!p. p IN exprongp <=>
        max (abs(p$1 + p$3 - &6)) (abs(p$2)) = &2 /\
        -- &10 <= p$3 /\ &1 <= p$1)`,
  REWRITE_TAC[explate; IN_CROSS3; IN_SING] THEN CONJ_TAC THEN
  X_GEN_TAC `p:real^3` THEN
  REWRITE_TAC[exprongm; exprongp; IN_ELIM_THM; IN_SCALED_PIECES] THEN
  EQ_TAC THENL
   [STRIP_TAC THEN ASM_REWRITE_TAC[VECTOR_3] THEN ASM_REAL_ARITH_TAC;
    STRIP_TAC THEN
    MAP_EVERY EXISTS_TAC [`vector[(p:real^3)$1 - p$3 - &10; p$2]:real^2`;
                          `(p:real^3)$3 + &10`] THEN
    REWRITE_TAC[CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3; VECTOR_2] THEN
    ASM_REAL_ARITH_TAC;
    STRIP_TAC THEN ASM_REWRITE_TAC[VECTOR_3] THEN ASM_REAL_ARITH_TAC;
    STRIP_TAC THEN
    MAP_EVERY EXISTS_TAC [`vector[(p:real^3)$1 + p$3 + &10; p$2]:real^2`;
                          `(p:real^3)$3 + &10`] THEN
    REWRITE_TAC[CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3; VECTOR_2] THEN
    ASM_REAL_ARITH_TAC]);;

let PRONG_SETS = prove
 (`(!P. {vector[q$1 + tau; q$2; -- &10 + tau]:real^3 | P (q:real^2) tau} =
        {p | P (vector[p$1 - (p$3 + &10); p$2]) (p$3 + &10)}) /\
   (!P. {vector[q$1 - tau; q$2; -- &10 + tau]:real^3 | P (q:real^2) tau} =
        {p | P (vector[p$1 + (p$3 + &10); p$2]) (p$3 + &10)})`,
  CONJ_TAC THEN GEN_TAC THEN REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
  X_GEN_TAC `p:real^3` THEN EQ_TAC THEN STRIP_TAC THENL
   [ASM_REWRITE_TAC[VECTOR_3] THEN
    SUBGOAL_THEN `vector[((q:real^2)$1 + tau) - ((-- &10 + tau) + &10); q$2]
                  :real^2 = q /\ (-- &10 + tau) + &10 = tau`
    (fun th -> ASM_REWRITE_TAC[th]) THEN
    REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2] THEN REAL_ARITH_TAC;
    MAP_EVERY EXISTS_TAC [`vector[(p:real^3)$1 - (p$3 + &10); p$2]:real^2`;
                          `(p:real^3)$3 + &10`] THEN
    ASM_REWRITE_TAC[CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3; VECTOR_2] THEN
    REAL_ARITH_TAC;
    ASM_REWRITE_TAC[VECTOR_3] THEN
    SUBGOAL_THEN `vector[((q:real^2)$1 - tau) + ((-- &10 + tau) + &10); q$2]
                  :real^2 = q /\ (-- &10 + tau) + &10 = tau`
    (fun th -> ASM_REWRITE_TAC[th]) THEN
    REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2] THEN REAL_ARITH_TAC;
    MAP_EVERY EXISTS_TAC [`vector[(p:real^3)$1 + (p$3 + &10); p$2]:real^2`;
                          `(p:real^3)$3 + &10`] THEN
    ASM_REWRITE_TAC[CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3; VECTOR_2] THEN
    REAL_ARITH_TAC]);;

let LEMMA_5_4_A = prove
 (`(!p. p IN exprongm UNION exprongp
        ==> &1 <= abs(p$1) /\ abs(p$1) <= &18 /\ abs(p$2) <= &2 /\
            &4 - abs(p$1) <= p$3 /\ p$3 <= &8 - abs(p$1)) /\
   {p | p IN exprongm /\ p$1 = -- &1} =
   {vector[q$1 + tau; q$2; -- &10 + tau] |
    q IN scaled (&20) (cuff F) /\ tau = -- &1 - q$1} /\
   {p | p IN exprongm /\ p$1 = -- &1} = IMAGE (exs F) (exC F) /\
   {p | p IN exprongp /\ p$1 = &1} =
   {vector[q$1 - tau; q$2; -- &10 + tau] |
    q IN scaled (&20) (cuff T) /\ tau = q$1 - &1} /\
   {p | p IN exprongp /\ p$1 = &1} = IMAGE (exs F) (exC T) /\
   exprongm INTER explate = cross3 (scaled (&20) (cuff F)) {-- &10} /\
   cross3 (scaled (&20) (cuff F)) {-- &10} =
   {vector[q$1 + tau; q$2; -- &10 + tau] |
    q IN scaled (&20) (cuff F) /\ tau = &0} /\
   exprongp INTER explate = cross3 (scaled (&20) (cuff T)) {-- &10} /\
   cross3 (scaled (&20) (cuff T)) {-- &10} =
   {vector[q$1 - tau; q$2; -- &10 + tau] |
    q IN scaled (&20) (cuff T) /\ tau = &0}`,
  REWRITE_TAC[PRONG_SETS] THEN
  REWRITE_TAC[EXTENSION; IN_UNION; IN_INTER; IN_ELIM_THM; IN_EXPIECES;
              IN_SCALED_PIECES; IN_IMAGE_EXS; IN_EXG; EXS_COMPONENTS;
              IN_CROSS3; IN_SING; VECTOR_2] THEN
  REPEAT CONJ_TAC THEN GEN_TAC THEN REAL_ARITH_TAC);;

let EXRHO_INV = prove
 (`!p. exrho(exrho p) = p`,
  REWRITE_TAC[exrho; CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3] THEN
  REAL_ARITH_TAC);;

let IN_EXP = prove
 (`(!p. p IN exP F <=> p IN explate \/ p IN exprongm \/ p IN exprongp) /\
   (!p. p IN exP T <=> exrho p IN explate \/ exrho p IN exprongm \/
                       exrho p IN exprongp)`,
  REWRITE_TAC[exP; IN_UNION; IN_IMAGE] THEN MESON_TAC[EXRHO_INV]);;

let EXCC_SEP = prove
 (`!z. supnorm(z - excc F) + supnorm(z - excc T) >= &8 / &5 /\
       (supnorm(z - excc T) < &3 / &20 ==> &3 / &20 < supnorm(z - excc F)) /\
       (supnorm(z - excc F) < &3 / &20 ==> &3 / &20 < supnorm(z - excc T)) /\
       (supnorm(z - excc F) <= &3 / &20
        ==> ~(supnorm(z - excc T) < &3 / &20))`,
  GEN_TAC THEN
  REWRITE_TAC[supnorm; excc; VECTOR_SUB_COMPONENT; VECTOR_2] THEN
  REAL_ARITH_TAC);;

let EXG0_PIECES = prove
 (`!z. (&3 / &20 <= supnorm(z - excc F) /\ &3 / &20 <= supnorm(z - excc T)
        ==> exg0 z = emb (&20 % z) (-- &10)) /\
       (!j. &1 / &8 <= supnorm(z - excc j) /\ supnorm(z - excc j) <= &3 / &20
            ==> exg0 z =
                emb (&20 % (excc j +
                            ((&2 * supnorm(z - excc j) - &3 / &20) /
                             supnorm(z - excc j)) % (z - excc j)))
                    (-- &10)) /\
       (!j. &1 / &10 <= supnorm(z - excc j) /\ supnorm(z - excc j) <= &1 / &8
            ==> exg0 z =
                let q = &20 % (excc j + inv(&10 * supnorm(z - excc j)) %
                                        (z - excc j)) in
                let tau = (&5 - &40 * supnorm(z - excc j)) *
                          (-- &1 - exsigma j * q$1) in
                vector[q$1 + exsigma j * tau; q$2; -- &10 + tau])`,
  GEN_TAC THEN MP_TAC(SPEC `z:real^2` EXCC_SEP) THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [SIMP_TAC[exg0];
    GEN_TAC THEN STRIP_TAC THEN
    ASM_CASES_TAC `supnorm(z - excc j) = &3 / &20` THENL
     [SUBGOAL_THEN `exg0 z = emb (&20 % z) (-- &10)` SUBST1_TAC THENL
       [REWRITE_TAC[exg0] THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
        MATCH_MP_TAC(TAUT `F ==> p`) THEN REPEAT(POP_ASSUM MP_TAC) THEN
        BOOL_CASES_TAC `j:bool` THEN REAL_ARITH_TAC;
        ASM_REWRITE_TAC[] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
        AP_TERM_TAC THEN
        CONV_TAC REAL_RAT_REDUCE_CONV THEN
        REWRITE_TAC[VECTOR_MUL_LID] THEN VECTOR_ARITH_TAC];
      ALL_TAC] THEN
    REWRITE_TAC[exg0] THEN COND_CASES_TAC THENL
     [MATCH_MP_TAC(TAUT `F ==> p`) THEN REPEAT(POP_ASSUM MP_TAC) THEN
        BOOL_CASES_TAC `j:bool` THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
    SUBGOAL_THEN `(supnorm(z - excc T) < &3 / &20) = j` SUBST1_TAC THENL
     [REPEAT(POP_ASSUM MP_TAC) THEN BOOL_CASES_TAC `j:bool` THEN
      REWRITE_TAC[] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[];
    GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[exg0] THEN COND_CASES_TAC THENL
     [MATCH_MP_TAC(TAUT `F ==> p`) THEN REPEAT(POP_ASSUM MP_TAC) THEN
        BOOL_CASES_TAC `j:bool` THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
    SUBGOAL_THEN `(supnorm(z - excc T) < &3 / &20) = j` SUBST1_TAC THENL
     [REPEAT(POP_ASSUM MP_TAC) THEN BOOL_CASES_TAC `j:bool` THEN
      REWRITE_TAC[] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `supnorm(z - excc j) = &1 / &8` SUBST_ALL_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[emb; CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3;
                VECTOR_MUL_COMPONENT; VECTOR_ADD_COMPONENT] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN REAL_ARITH_TAC]);;

let SUPNORM_ADD_LE = prove
 (`!x y. supnorm(x + y) <= supnorm x + supnorm y`,
  REWRITE_TAC[supnorm; VECTOR_ADD_COMPONENT] THEN REAL_ARITH_TAC);;

let EXG0_POLAR = prove
 (`!j r u.
        supnorm u = &1 /\ &0 < r
        ==> supnorm((excc j + r % u) - excc j) = r /\
            (&1 / &8 <= r /\ r <= &3 / &20
             ==> exg0 (excc j + r % u) =
                 emb (&20 % (excc j + (&2 * r - &3 / &20) % u)) (-- &10)) /\
            (&1 / &10 <= r /\ r <= &1 / &8
             ==> exg0 (excc j + r % u) =
                 let q = &20 % excc j + &2 % u in
                 let tau = (&5 - &40 * r) * (-- &1 - exsigma j * q$1) in
                 vector[q$1 + exsigma j * tau; q$2; -- &10 + tau])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `supnorm((excc j + r % u) - excc j) = r` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VECTOR_ARITH `(c + x) - c:real^N = x`; SUPNORM_CMUL] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THEN STRIP_TAC THENL
   [MP_TAC(CONJUNCT1(CONJUNCT2(SPEC `excc j + r % u` EXG0_PIECES))) THEN
    DISCH_THEN(MP_TAC o SPEC `j:bool`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[VECTOR_ARITH `(c + x) - c:real^N = x`; VECTOR_MUL_ASSOC] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    UNDISCH_TAC `&0 < r` THEN CONV_TAC REAL_FIELD;
    MP_TAC(CONJUNCT2(CONJUNCT2(SPEC `excc j + r % u` EXG0_PIECES))) THEN
    DISCH_THEN(MP_TAC o SPEC `j:bool`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[VECTOR_ARITH `(c + x) - c:real^N = x`; VECTOR_MUL_ASSOC] THEN
    SUBGOAL_THEN `&20 % (excc j + (inv(&10 * r) * r) % u) =
                  &20 % excc j + &2 % u`
    (fun th -> REWRITE_TAC[th]) THEN
    SUBGOAL_THEN `inv(&10 * r) * r = &1 / &10` SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < r` THEN CONV_TAC REAL_FIELD; VECTOR_ARITH_TAC]]);;

(* For the proof of (b): exg0inv recovers z from exg0 z.  It is a tool of *)
(* the proof only, not part of the example.                                *)

let exg0inv = new_definition
  `exg0inv (p:real^3) =
   if p$3 = -- &10 then
     let Q = inv(&20) % vector[p$1; p$2]:real^2 in
     if &3 / &20 <= supnorm(Q - excc F) /\ &3 / &20 <= supnorm(Q - excc T)
     then Q
     else let j = supnorm(Q - excc T) < &3 / &20 in
          let rho = supnorm(Q - excc j) in
          excc j + (((rho + &3 / &20) / &2) / rho) % (Q - excc j)
   else let j = &0 < p$1 in
        let tau = p$3 + &10 in
        let q = vector[p$1 - exsigma j * tau; p$2]:real^2 in
        let r = (&5 - tau / (-- &1 - exsigma j * q$1)) / &40 in
        excc j + r % (inv(&2) % q - &10 % excc j)`;;

let EMB_20 = prove
 (`!Q. inv(&20) % vector[(emb (&20 % Q) t)$1; (emb (&20 % Q) t)$2] = Q`,
  REWRITE_TAC[EMB_COMPONENTS; CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2;
              VECTOR_MUL_COMPONENT] THEN
  REAL_ARITH_TAC);;

let EXG0INV_S = prove
 (`!Q. &3 / &20 <= supnorm(Q - excc F) /\ &3 / &20 <= supnorm(Q - excc T)
       ==> exg0inv (emb (&20 % Q) (-- &10)) = Q`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[exg0inv] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  ASM_REWRITE_TAC[EMB_COMPONENTS; EMB_20]);;

let EXG0INV_A = prove
 (`!j rho u. supnorm u = &1 /\ &1 / &10 <= rho /\ rho < &3 / &20
             ==> exg0inv (emb (&20 % (excc j + rho % u)) (-- &10)) =
                 excc j + ((rho + &3 / &20) / &2) % u`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[exg0inv] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[EMB_COMPONENTS; EMB_20] THEN
  SUBGOAL_THEN `supnorm((excc j + rho % u) - excc j) = rho` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VECTOR_ARITH `(c + x) - c:real^N = x`; SUPNORM_CMUL] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPEC `excc j + rho % u` EXCC_SEP) THEN STRIP_TAC THEN
  COND_CASES_TAC THENL
   [MATCH_MP_TAC(TAUT `F ==> p`) THEN REPEAT(POP_ASSUM MP_TAC) THEN
    BOOL_CASES_TAC `j:bool` THEN REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(supnorm((excc j + rho % u) - excc T) < &3 / &20) = j`
  SUBST1_TAC THENL
   [REPEAT(POP_ASSUM MP_TAC) THEN BOOL_CASES_TAC `j:bool` THEN
    REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[VECTOR_ARITH `(c + x) - c:real^N = x`; VECTOR_MUL_ASSOC] THEN
  AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  UNDISCH_TAC `&1 / &10 <= rho` THEN CONV_TAC REAL_FIELD);;

let EXG0INV_B = prove
 (`!j r u. supnorm u = &1 /\ &1 / &10 <= r /\ r < &1 / &8
           ==> exg0inv (let q = &20 % excc j + &2 % u in
                        let tau = (&5 - &40 * r) * (-- &1 - exsigma j * q$1) in
                        vector[q$1 + exsigma j * tau; q$2; -- &10 + tau]) =
               excc j + r % u`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `abs((u:real^2)$1) <= &1 /\ abs(u$2) <= &1` STRIP_ASSUME_TAC
  THENL [UNDISCH_TAC `supnorm u = &1` THEN REWRITE_TAC[supnorm] THEN
         REAL_ARITH_TAC; ALL_TAC] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[exg0inv] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[VECTOR_3; VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT] THEN
  SUBGOAL_THEN `&0 < &5 - &40 * r /\ &5 - &40 * r <= &1` STRIP_ASSUME_TAC
  THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `a = &5 - &40 * r` THEN
  SUBGOAL_THEN `r = (&5 - a) / &40` SUBST1_TAC THENL
   [EXPAND_TAC "a" THEN REAL_ARITH_TAC; ALL_TAC] THEN
  BOOL_CASES_TAC `j:bool` THEN
  REWRITE_TAC[excc; exsigma; VECTOR_2] THEN CONV_TAC REAL_RAT_REDUCE_CONV THENL
   [REWRITE_TAC[REAL_ARITH `-- &1 - -- &1 * (&16 + &2 * x) = &15 + &2 * x`];
    REWRITE_TAC[REAL_ARITH `-- &1 - &1 * (-- &16 + &2 * x) = &15 - &2 * x`]]
  THENL
   [ABBREV_TAC `K = &15 + &2 * (u:real^2)$1`;
    ABBREV_TAC `K = &15 - &2 * (u:real^2)$1`] THEN
  (SUBGOAL_THEN `&0 < K /\ &0 < a * K /\ a * K <= K` STRIP_ASSUME_TAC THENL
    [SUBGOAL_THEN `&0 < K` ASSUME_TAC THENL
      [EXPAND_TAC "K" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
     ASM_SIMP_TAC[REAL_LT_MUL] THEN
     MATCH_MP_TAC(REAL_ARITH `&0 <= (&1 - a) * K ==> a * K <= K`) THEN
     MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
     ALL_TAC]) THENL
   [SUBGOAL_THEN `~(-- &10 + a * K = -- &10) /\
                  &0 < (&16 + &2 * (u:real^2)$1) + -- &1 * a * K`
    (fun th -> REWRITE_TAC[th]) THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_ADD_COMPONENT;
                VECTOR_MUL_COMPONENT; VECTOR_SUB_COMPONENT; VECTOR_2] THEN
    UNDISCH_TAC `&0 < K` THEN UNDISCH_TAC `&15 + &2 * (u:real^2)$1 = K` THEN
    CONV_TAC REAL_FIELD;
    SUBGOAL_THEN `~(-- &10 + a * K = -- &10) /\
                  ~(&0 < (-- &16 + &2 * (u:real^2)$1) + &1 * a * K)`
    (fun th -> REWRITE_TAC[th]) THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_ADD_COMPONENT;
                VECTOR_MUL_COMPONENT; VECTOR_SUB_COMPONENT; VECTOR_2] THEN
    UNDISCH_TAC `&0 < K` THEN UNDISCH_TAC `&15 - &2 * (u:real^2)$1 = K` THEN
    CONV_TAC REAL_FIELD]);;

let PANTS_SUPNORM = prove
 (`!z. z IN pants <=> supnorm z <= &1 /\ &1 / &10 <= supnorm(z - excc F) /\
                      &1 / &10 <= supnorm(z - excc T)`,
  REWRITE_TAC[IN_PANTS; supnorm; excc; VECTOR_SUB_COMPONENT; VECTOR_2] THEN
  REAL_ARITH_TAC);;

let SUPNORM_EXCC = prove
 (`!j. supnorm(excc j) = &4 / &5`,
  GEN_TAC THEN BOOL_CASES_TAC `j:bool` THEN
  REWRITE_TAC[supnorm; excc; VECTOR_2] THEN REAL_ARITH_TAC);;

let POLAR_IN_PANTS = prove
 (`!j r u. supnorm u = &1 /\ &1 / &10 <= r /\ r <= &3 / &20
           ==> excc j + r % u IN pants`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[PANTS_SUPNORM] THEN
  MP_TAC(SPEC `excc j + r % u` EXCC_SEP) THEN
  SUBGOAL_THEN `supnorm((excc j + r % u) - excc j) = r` MP_TAC THENL
   [ASM_REWRITE_TAC[VECTOR_ARITH `(c + x) - c:real^N = x`; SUPNORM_CMUL] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`excc j`; `r % u:real^2`] SUPNORM_ADD_LE) THEN
  ASM_REWRITE_TAC[SUPNORM_CMUL; SUPNORM_EXCC] THEN
  BOOL_CASES_TAC `j:bool` THEN ASM_REAL_ARITH_TAC);;

(* About 50 s, in the arithmetic of the last step. *)

let EXG0_POLAR_IN = prove
 (`!j r u. supnorm u = &1 /\ &1 / &10 <= r /\ r < &3 / &20
           ==> exg0 (excc j + r % u) IN exP F /\
               exg0inv (exg0 (excc j + r % u)) = excc j + r % u`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`j:bool`; `r:real`; `u:real^2`] EXG0_POLAR) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) THEN
  ASM_CASES_TAC `&1 / &8 <= r` THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th -> has_const "emb" th)) THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN DISCH_THEN SUBST1_TAC THEN
    CONJ_TAC THENL
     [REWRITE_TAC[IN_EXP; IN_EXPIECES; EMB_COMPONENTS] THEN DISJ1_TAC THEN
      SIMP_TAC[IN_SCALED; REAL_OF_NUM_EQ; ARITH_EQ] THEN
      REWRITE_TAC[GSYM EMB_COMPONENTS; EMB_20] THEN
      MATCH_MP_TAC POLAR_IN_PANTS THEN ASM_REAL_ARITH_TAC;
      MP_TAC(SPECL [`j:bool`; `&2 * r - &3 / &20`; `u:real^2`]
        EXG0INV_A) THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
      AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> has_const "exsigma" th)) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC EXG0INV_B THEN ASM_REAL_ARITH_TAC] THEN
  SUBGOAL_THEN `abs((u:real^2)$1) <= &1 /\ abs(u$2) <= &1 /\
                max (abs(u$1)) (abs(u$2)) = &1` STRIP_ASSUME_TAC
  THENL [UNDISCH_TAC `supnorm u = &1` THEN REWRITE_TAC[supnorm] THEN
         REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &5 - &40 * r /\ &5 - &40 * r <= &1` STRIP_ASSUME_TAC
  THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `a = &5 - &40 * r` THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[IN_EXP; IN_EXPIECES; VECTOR_3; VECTOR_ADD_COMPONENT;
              VECTOR_MUL_COMPONENT] THEN
  BOOL_CASES_TAC `j:bool` THEN
  REWRITE_TAC[excc; exsigma; VECTOR_2] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
  REWRITE_TAC[REAL_ARITH `-- &1 - -- &1 * (&16 + &2 * x) = &15 + &2 * x`;
              REAL_ARITH `-- &1 - &1 * (-- &16 + &2 * x) = &15 - &2 * x`]
  THENL
   [ABBREV_TAC `K = &15 + &2 * (u:real^2)$1`;
    ABBREV_TAC `K = &15 - &2 * (u:real^2)$1`] THEN
  (SUBGOAL_THEN `&0 < K /\ &0 <= a * K /\ a * K <= K` STRIP_ASSUME_TAC THENL
    [SUBGOAL_THEN `&0 < K` ASSUME_TAC THENL
      [EXPAND_TAC "K" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
     ASM_SIMP_TAC[REAL_LE_MUL; REAL_LT_IMP_LE] THEN
     MATCH_MP_TAC(REAL_ARITH `&0 <= (&1 - a) * K ==> a * K <= K`) THEN
     MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
     ALL_TAC]) THEN
  ASM_REAL_ARITH_TAC);;

let POLAR_DECOMP = prove
 (`!z c:real^2. ~(z = c)
                ==> supnorm(inv(supnorm(z - c)) % (z - c)) = &1 /\
                    z = c + supnorm(z - c) % inv(supnorm(z - c)) % (z - c)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < supnorm(z - c:real^2)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SUPNORM_POS_LT; VECTOR_SUB_EQ]; ALL_TAC] THEN
  REWRITE_TAC[SUPNORM_CMUL; VECTOR_MUL_ASSOC; REAL_ABS_INV] THEN
  ASM_SIMP_TAC[REAL_ARITH `&0 < x ==> abs x = x`; REAL_MUL_LINV;
               REAL_MUL_RINV; REAL_LT_IMP_NZ] THEN
  VECTOR_ARITH_TAC);;

let EXG0_INTO = prove
 (`!z. z IN pants ==> exg0 z IN exP F /\ exg0inv (exg0 z) = z`,
  GEN_TAC THEN DISCH_TAC THEN
  ASM_CASES_TAC `&3 / &20 <= supnorm(z - excc F) /\
                 &3 / &20 <= supnorm(z - excc T)` THENL
   [FIRST_ASSUM(SUBST1_TAC o MATCH_MP (CONJUNCT1(SPEC `z:real^2`
      EXG0_PIECES))) THEN
    ASM_SIMP_TAC[EXG0INV_S] THEN
    REWRITE_TAC[IN_EXP; IN_EXPIECES; EMB_COMPONENTS] THEN DISJ1_TAC THEN
    SIMP_TAC[IN_SCALED; REAL_OF_NUM_EQ; ARITH_EQ] THEN
    ASM_REWRITE_TAC[GSYM EMB_COMPONENTS; EMB_20];
    ALL_TAC] THEN
  SUBGOAL_THEN `?j. supnorm(z - excc j) < &3 / &20` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[REAL_NOT_LE]; ALL_TAC] THEN
  SUBGOAL_THEN `&1 / &10 <= supnorm(z - excc j)` ASSUME_TAC THENL
   [UNDISCH_TAC `(z:real^2) IN pants` THEN REWRITE_TAC[PANTS_SUPNORM] THEN
    BOOL_CASES_TAC `j:bool` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`z:real^2`; `excc j`] POLAR_DECOMP) THEN ANTS_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `&1 / &10 <= supnorm(excc j - excc j)` THEN
    REWRITE_TAC[VECTOR_SUB_REFL; supnorm; VEC_COMPONENT] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (fun th ->
    ONCE_REWRITE_TAC[th])) THEN
  MATCH_MP_TAC EXG0_POLAR_IN THEN ASM_REWRITE_TAC[]);;

let EXG0_ONTO_PRONG = prove
 (`!p. p IN exprongm UNION exprongp ==> ?z. z IN pants /\ exg0 z = p`,
  GEN_TAC THEN REWRITE_TAC[IN_UNION; IN_EXPIECES] THEN STRIP_TAC THENL
   [ABBREV_TAC `K = &9 - (p:real^3)$1 + p$3`;
    ABBREV_TAC `K = &9 + (p:real^3)$1 + p$3`] THEN
  (SUBGOAL_THEN `&0 < K /\ &0 <= (p:real^3)$3 + &10 /\ p$3 + &10 <= K`
   STRIP_ASSUME_TAC THENL [EXPAND_TAC "K" THEN ASM_REAL_ARITH_TAC; ALL_TAC])
  THENL
   [MAP_EVERY EXISTS_TAC
     [`excc F + ((&5 - (p$3 + &10) / K) / &40) %
               vector[((p:real^3)$1 - (p$3 + &10)) / &2 + &8; p$2 / &2]`];
    MAP_EVERY EXISTS_TAC
     [`excc T + ((&5 - (p$3 + &10) / K) / &40) %
               vector[((p:real^3)$1 + (p$3 + &10)) / &2 - &8; p$2 / &2]`]] THEN
  (SUBGOAL_THEN `&0 <= ((p:real^3)$3 + &10) / K /\ (p$3 + &10) / K <= &1`
   STRIP_ASSUME_TAC THENL
    [ASM_SIMP_TAC[REAL_LE_DIV; REAL_LT_IMP_LE; REAL_LE_LDIV_EQ] THEN
     ASM_REAL_ARITH_TAC;
     ALL_TAC]) THEN
  W(fun (_,w) -> let u = rand(rand(lhand(lhand w))) in
    SUBGOAL_THEN (mk_eq(mk_comb(`supnorm`,u),`&1`)) ASSUME_TAC THENL
     [REWRITE_TAC[supnorm; VECTOR_2] THEN ASM_REAL_ARITH_TAC; ALL_TAC]) THEN
  (CONJ_TAC THENL
    [MATCH_MP_TAC POLAR_IN_PANTS THEN ASM_REWRITE_TAC[] THEN
     ASM_REAL_ARITH_TAC;
     ALL_TAC]) THEN
  W(fun (_,w) -> let t = rand(lhand w) in
    let j = rand(lhand t) and r = lhand(rand t) and u = rand(rand t) in
    MP_TAC(SPECL [j; r; u] EXG0_POLAR)) THEN
  ASM_REWRITE_TAC[] THEN
  (ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC]) THEN
  DISCH_THEN(MP_TAC o last o CONJUNCTS) THEN
  (ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN SUBST1_TAC]) THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3; VECTOR_ADD_COMPONENT;
              VECTOR_MUL_COMPONENT; excc; exsigma; VECTOR_2] THEN
  UNDISCH_TAC `&0 < K` THEN EXPAND_TAC "K" THEN CONV_TAC REAL_FIELD);;

let EXG0_ONTO = prove
 (`!p. p IN exP F ==> ?z. z IN pants /\ exg0 z = p`,
  GEN_TAC THEN REWRITE_TAC[IN_EXP] THEN STRIP_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC EXG0_ONTO_PRONG THEN ASM_REWRITE_TAC[IN_UNION];
    MATCH_MP_TAC EXG0_ONTO_PRONG THEN ASM_REWRITE_TAC[IN_UNION]] THEN
  UNDISCH_TAC `(p:real^3) IN explate` THEN REWRITE_TAC[IN_EXPIECES] THEN
  SIMP_TAC[IN_SCALED; REAL_OF_NUM_EQ; ARITH_EQ] THEN STRIP_TAC THEN
  ABBREV_TAC `Q = inv(&20) % vector[(p:real^3)$1; p$2]:real^2` THEN
  SUBGOAL_THEN `p = emb (&20 % Q) (-- &10)` SUBST1_TAC THENL
   [EXPAND_TAC "Q" THEN
    REWRITE_TAC[emb; CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3;
                VECTOR_MUL_COMPONENT; VECTOR_2] THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `&3 / &20 <= supnorm(Q - excc F) /\
                 &3 / &20 <= supnorm(Q - excc T)` THENL
   [EXISTS_TAC `Q:real^2` THEN ASM_SIMP_TAC[EXG0_PIECES]; ALL_TAC] THEN
  SUBGOAL_THEN `?j. supnorm(Q - excc j) < &3 / &20` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[REAL_NOT_LE]; ALL_TAC] THEN
  SUBGOAL_THEN `&1 / &10 <= supnorm(Q - excc j)` ASSUME_TAC THENL
   [UNDISCH_TAC `(Q:real^2) IN pants` THEN REWRITE_TAC[PANTS_SUPNORM] THEN
    BOOL_CASES_TAC `j:bool` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`Q:real^2`; `excc j`] POLAR_DECOMP) THEN ANTS_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `&1 / &10 <= supnorm(excc j - excc j)` THEN
    REWRITE_TAC[VECTOR_SUB_REFL; supnorm; VEC_COMPONENT] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `rho = supnorm(Q - excc j)` THEN
  ABBREV_TAC `u = inv rho % (Q - excc j)` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
  EXISTS_TAC `excc j + ((rho + &3 / &20) / &2) % u` THEN CONJ_TAC THENL
   [MATCH_MP_TAC POLAR_IN_PANTS THEN ASM_REWRITE_TAC[] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`j:bool`; `(rho + &3 / &20) / &2`; `u:real^2`]
    EXG0_POLAR) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN REAL_ARITH_TAC);;

(* A toolkit for the continuity of maps given by their coordinates. *)

let LC_CONST = prove
 (`!s c. (\x:real^N. lift c) continuous_on s`,
  REWRITE_TAC[CONTINUOUS_ON_CONST]);;

let LC_ADD = prove
 (`!f g s. (\x:real^N. lift(f x)) continuous_on s /\
           (\x. lift(g x)) continuous_on s
           ==> (\x. lift(f x + g x)) continuous_on s`,
  REWRITE_TAC[LIFT_ADD] THEN SIMP_TAC[CONTINUOUS_ON_ADD]);;

let LC_SUB = prove
 (`!f g s. (\x:real^N. lift(f x)) continuous_on s /\
           (\x. lift(g x)) continuous_on s
           ==> (\x. lift(f x - g x)) continuous_on s`,
  REWRITE_TAC[LIFT_SUB] THEN SIMP_TAC[CONTINUOUS_ON_SUB]);;

let LC_NEG = prove
 (`!f s. (\x:real^N. lift(f x)) continuous_on s
         ==> (\x. lift(--(f x))) continuous_on s`,
  REWRITE_TAC[LIFT_NEG] THEN SIMP_TAC[CONTINUOUS_ON_NEG]);;

let LC_MUL = prove
 (`!f g s. (\x:real^N. lift(f x)) continuous_on s /\
           (\x. lift(g x)) continuous_on s
           ==> (\x. lift(f x * g x)) continuous_on s`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[LIFT_CMUL] THEN
  MATCH_MP_TAC CONTINUOUS_ON_MUL THEN ASM_REWRITE_TAC[o_DEF]);;

let LC_INV = prove
 (`!f s. (\x:real^N. lift(f x)) continuous_on s /\
         (!x. x IN s ==> ~(f x = &0))
         ==> (\x. lift(inv(f x))) continuous_on s`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:real^N->real`; `s:real^N->bool`] CONTINUOUS_ON_INV) THEN
  ASM_REWRITE_TAC[o_DEF]);;

let LC_DIV = prove
 (`!f g s. (\x:real^N. lift(f x)) continuous_on s /\
           (\x. lift(g x)) continuous_on s /\
           (!x. x IN s ==> ~(g x = &0))
           ==> (\x. lift(f x / g x)) continuous_on s`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[real_div] THEN
  MATCH_MP_TAC LC_MUL THEN ASM_SIMP_TAC[LC_INV]);;

let LC_COMPONENT = prove
 (`(!s. (\x:real^2. lift(x$1)) continuous_on s) /\
   (!s. (\x:real^2. lift(x$2)) continuous_on s)`,
  CONJ_TAC THEN GEN_TAC THEN MATCH_MP_TAC CONTINUOUS_ON_LIFT_COMPONENT THEN
  REWRITE_TAC[DIMINDEX_2] THEN ARITH_TAC);;

let LC_SUPNORM = prove
 (`!s c. (\x:real^2. lift(supnorm(x - c))) continuous_on s`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `(\x:real^2. lift(supnorm(x - c))) =
                (\z. lift(supnorm z)) o (\x. x - c)` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN
  REWRITE_TAC[CONTINUOUS_ON_SUPNORM] THEN
  SIMP_TAC[CONTINUOUS_ON_SUB; CONTINUOUS_ON_ID; CONTINUOUS_ON_CONST]);;

let VEC3_CONTINUOUS = prove
 (`!f g h s. (\x:real^N. lift(f x)) continuous_on s /\
             (\x. lift(g x)) continuous_on s /\
             (\x. lift(h x)) continuous_on s
             ==> (\x. vector[f x; g x; h x]:real^3) continuous_on s`,
  REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[CONTINUOUS_ON_COMPONENTWISE_LIFT] THEN
  REWRITE_TAC[DIMINDEX_3; FORALL_3; VECTOR_3] THEN ASM_REWRITE_TAC[]);;

let LC_TAC =
  REPEAT(FIRST
   [MATCH_ACCEPT_TAC LC_CONST;
    MATCH_ACCEPT_TAC(CONJUNCT1 LC_COMPONENT);
    MATCH_ACCEPT_TAC(CONJUNCT2 LC_COMPONENT);
    MATCH_ACCEPT_TAC LC_SUPNORM;
    MATCH_MP_TAC LC_ADD THEN CONJ_TAC;
    MATCH_MP_TAC LC_SUB THEN CONJ_TAC;
    MATCH_MP_TAC LC_MUL THEN CONJ_TAC;
    MATCH_MP_TAC LC_NEG;
    MATCH_MP_TAC LC_DIV THEN REPEAT CONJ_TAC;
    MATCH_MP_TAC LC_INV THEN CONJ_TAC]);;

let EXG0_PIECE_CONTINUOUS = prove
 (`!j. (\z. emb (&20 % z) (-- &10)) continuous_on (:real^2) /\
       (\z. emb (&20 % (excc j +
                        ((&2 * supnorm(z - excc j) - &3 / &20) /
                         supnorm(z - excc j)) % (z - excc j)))
                (-- &10))
       continuous_on {z | &1 / &10 <= supnorm(z - excc j)} /\
       (\z. let q = &20 % (excc j + inv(&10 * supnorm(z - excc j)) %
                                    (z - excc j)) in
            let tau = (&5 - &40 * supnorm(z - excc j)) *
                      (-- &1 - exsigma j * q$1) in
            vector[q$1 + exsigma j * tau; q$2; -- &10 + tau]:real^3)
       continuous_on {z | &1 / &10 <= supnorm(z - excc j)}`,
  GEN_TAC THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[emb] THEN REPEAT CONJ_TAC THEN
  MATCH_MP_TAC VEC3_CONTINUOUS THEN
  REWRITE_TAC[VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT;
              VECTOR_SUB_COMPONENT] THEN
  REPEAT CONJ_TAC THEN LC_TAC THEN
  REWRITE_TAC[IN_ELIM_THM] THEN REAL_ARITH_TAC);;

let CLOSED_SUPNORM_SUB = prove
 (`!a b c. closed {z:real^2 | a <= supnorm(z - c) /\ supnorm(z - c) <= b}`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `{z:real^2 | a <= supnorm(z - c) /\ supnorm(z - c) <= b} =
                IMAGE (\x. c + x) {z | a <= supnorm z /\ supnorm z <= b}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN GEN_TAC THEN
    EQ_TAC THENL
     [DISCH_TAC THEN EXISTS_TAC `x - c:real^2` THEN
      ASM_REWRITE_TAC[] THEN VECTOR_ARITH_TAC;
      STRIP_TAC THEN ASM_REWRITE_TAC[VECTOR_ARITH `(c + y) - c:real^N = y`]];
    MATCH_MP_TAC CLOSED_TRANSLATION THEN REWRITE_TAC[CLOSED_SUPNORM]]);;

let EXG0_CONTINUOUS = prove
 (`exg0 continuous_on pants`,
  MATCH_MP_TAC LEMMA_1_2_B THEN
  EXISTS_TAC
   `{pants INTER {z | &3 / &20 <= supnorm(z - excc F) /\
                      supnorm(z - excc F) <= &2} INTER
                 {z | &3 / &20 <= supnorm(z - excc T) /\
                      supnorm(z - excc T) <= &2},
     pants INTER {z | &1 / &8 <= supnorm(z - excc F) /\
                      supnorm(z - excc F) <= &3 / &20},
     pants INTER {z | &1 / &8 <= supnorm(z - excc T) /\
                      supnorm(z - excc T) <= &3 / &20},
     pants INTER {z | &1 / &10 <= supnorm(z - excc F) /\
                      supnorm(z - excc F) <= &1 / &8},
     pants INTER {z | &1 / &10 <= supnorm(z - excc T) /\
                      supnorm(z - excc T) <= &1 / &8}}` THEN
  REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY; FORALL_IN_INSERT; NOT_IN_EMPTY;
              UNIONS_INSERT; UNIONS_0; UNION_EMPTY] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL [SET_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[SUBSET; IN_UNION; IN_INTER; IN_ELIM_THM] THEN
    X_GEN_TAC `z:real^2` THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(z:real^2) IN pants` THEN REWRITE_TAC[PANTS_SUPNORM] THEN
    MP_TAC(ISPECL [`z:real^2`; `--(excc F):real^2`] SUPNORM_ADD_LE) THEN
    MP_TAC(ISPECL [`z:real^2`; `--(excc T):real^2`] SUPNORM_ADD_LE) THEN
    REWRITE_TAC[GSYM VECTOR_SUB; VECTOR_NEG_MINUS1; SUPNORM_CMUL;
                SUPNORM_EXCC] THEN
    REAL_ARITH_TAC;
    ALL_TAC; ALL_TAC; ALL_TAC; ALL_TAC; ALL_TAC; ALL_TAC; ALL_TAC; ALL_TAC;
    ALL_TAC; ALL_TAC] THEN
  TRY(MATCH_MP_TAC CLOSED_IN_CLOSED_INTER THEN
      TRY(MATCH_MP_TAC CLOSED_INTER) THEN
      REWRITE_TAC[CLOSED_SUPNORM_SUB] THEN NO_TAC) THEN
  MATCH_MP_TAC CONTINUOUS_ON_EQ THENL
   [EXISTS_TAC `\z. emb (&20 % z) (-- &10)`;
    EXISTS_TAC `\z. emb (&20 % (excc F +
                        ((&2 * supnorm(z - excc F) - &3 / &20) /
                         supnorm(z - excc F)) % (z - excc F))) (-- &10)`;
    EXISTS_TAC `\z. emb (&20 % (excc T +
                        ((&2 * supnorm(z - excc T) - &3 / &20) /
                         supnorm(z - excc T)) % (z - excc T))) (-- &10)`;
    EXISTS_TAC
     `\z. let q = &20 % (excc F + inv(&10 * supnorm(z - excc F)) %
                                  (z - excc F)) in
          let tau = (&5 - &40 * supnorm(z - excc F)) *
                    (-- &1 - exsigma F * q$1) in
          vector[q$1 + exsigma F * tau; q$2; -- &10 + tau]:real^3`;
    EXISTS_TAC
     `\z. let q = &20 % (excc T + inv(&10 * supnorm(z - excc T)) %
                                  (z - excc T)) in
          let tau = (&5 - &40 * supnorm(z - excc T)) *
                    (-- &1 - exsigma T * q$1) in
          vector[q$1 + exsigma T * tau; q$2; -- &10 + tau]:real^3`] THEN
  REWRITE_TAC[IN_INTER; IN_ELIM_THM] THEN
  (CONJ_TAC THENL
   [X_GEN_TAC `x:real^2` THEN STRIP_TAC THEN CONV_TAC SYM_CONV THEN
    MP_TAC(SPEC `x:real^2` EXG0_PIECES) THEN
    DISCH_THEN(fun th -> let c = CONJUNCTS th in
      let c0 = el 0 c and c1 = el 1 c and c2 = el 2 c in
      FIRST(map (fun t -> MP_TAC t THEN ASM_REWRITE_TAC[] THEN NO_TAC)
                [c0; SPEC `F` c1; SPEC `T` c1; SPEC `F` c2; SPEC `T` c2]));
    ALL_TAC]) THEN
  MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
  FIRST [EXISTS_TAC `(:real^2)` THEN
         REWRITE_TAC[EXG0_PIECE_CONTINUOUS; SUBSET_UNIV] THEN NO_TAC;
         EXISTS_TAC `{z | &1 / &10 <= supnorm(z - excc F)}` THEN
         REWRITE_TAC[EXG0_PIECE_CONTINUOUS] THEN
         REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM] THEN REAL_ARITH_TAC;
         EXISTS_TAC `{z | &1 / &10 <= supnorm(z - excc T)}` THEN
         REWRITE_TAC[EXG0_PIECE_CONTINUOUS] THEN
         REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM] THEN REAL_ARITH_TAC]);;

let PHI_POLAR = prove
 (`!j w. phi j w = excc j + (&1 / &10) % w`,
  REPEAT GEN_TAC THEN BOOL_CASES_TAC `j:bool` THEN
  REWRITE_TAC[phi; excc; CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2;
              VECTOR_ADD_COMPONENT; VECTOR_SUB_COMPONENT;
              VECTOR_MUL_COMPONENT] THEN
  REAL_ARITH_TAC);;

let EXG0_IMAGES = prove
 (`IMAGE exg0 sqj = exC F /\
   IMAGE exg0 (cuff F) = IMAGE (exs F) (exC F) /\
   IMAGE exg0 (cuff T) = IMAGE (exs F) (exC T)`,
  REPEAT CONJ_TAC THENL
   [SUBGOAL_THEN `!z. z IN sqj ==> exg0 z = emb (&20 % z) (-- &10)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC(CONJUNCT1(SPEC_ALL EXG0_PIECES)) THEN
      UNDISCH_TAC `(z:real^2) IN sqj` THEN
      REWRITE_TAC[IN_SQ; supnorm; excc; VECTOR_SUB_COMPONENT; VECTOR_2] THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[EXTENSION; IN_IMAGE] THEN X_GEN_TAC `p:real^3` THEN
    EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `z:real^2` STRIP_ASSUME_TAC) THEN
      ASM_SIMP_TAC[] THEN UNDISCH_TAC `(z:real^2) IN sqj` THEN
      REWRITE_TAC[IN_SQ; IN_EXG; EMB_COMPONENTS; VECTOR_MUL_COMPONENT] THEN
      REAL_ARITH_TAC;
      REWRITE_TAC[IN_EXG] THEN STRIP_TAC THEN
      EXISTS_TAC `inv(&20) % vector[(p:real^3)$1; p$2]:real^2` THEN
      MATCH_MP_TAC(TAUT `b /\ (b ==> a) ==> a /\ b`) THEN CONJ_TAC THENL
       [REWRITE_TAC[IN_SQ; VECTOR_MUL_COMPONENT; VECTOR_2] THEN
        ASM_REAL_ARITH_TAC;
        DISCH_TAC THEN ASM_SIMP_TAC[] THEN
        REWRITE_TAC[emb; CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3;
                    VECTOR_MUL_COMPONENT; VECTOR_2] THEN
        ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC]];
    ALL_TAC; ALL_TAC] THEN
  REWRITE_TAC[EXTENSION; cuff; IN_IMAGE_EXS; IN_EXG; EXS_COMPONENTS] THEN
  REWRITE_TAC[IN_IMAGE; GSYM IMAGE_o; o_THM; PHI_POLAR] THEN
  X_GEN_TAC `p:real^3` THEN
  (SUBGOAL_THEN
   `!j w. w IN sqj
          ==> exg0 (excc j + (&1 / &10) % w) =
              let q = &20 % excc j + &2 % w in
              let tau = (&5 - &40 * &1 / &10) * (-- &1 - exsigma j * q$1) in
              vector[q$1 + exsigma j * tau; q$2; -- &10 + tau]`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`j:bool`; `&1 / &10`; `w:real^2`] EXG0_POLAR) THEN
    ANTS_TAC THENL
     [UNDISCH_TAC `(w:real^2) IN sqj` THEN
      REWRITE_TAC[IN_SQ; supnorm] THEN REAL_ARITH_TAC;
      DISCH_THEN(MP_TAC o last o CONJUNCTS) THEN
      CONV_TAC REAL_RAT_REDUCE_CONV THEN SIMP_TAC[]];
    ALL_TAC]) THEN
  EQ_TAC THENL
   [STRIP_TAC THEN REPEAT(FIRST_X_ASSUM SUBST_ALL_TAC) THEN
    ASM_SIMP_TAC[] THEN UNDISCH_TAC `(x':real^2) IN sqj` THEN
    CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
    REWRITE_TAC[IN_SQ; excc; exsigma; VECTOR_3; VECTOR_2;
                VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT] THEN
    REAL_ARITH_TAC;
    STRIP_TAC;
    STRIP_TAC THEN REPEAT(FIRST_X_ASSUM SUBST_ALL_TAC) THEN
    ASM_SIMP_TAC[] THEN UNDISCH_TAC `(x':real^2) IN sqj` THEN
    CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
    REWRITE_TAC[IN_SQ; excc; exsigma; VECTOR_3; VECTOR_2;
                VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT] THEN
    REAL_ARITH_TAC;
    STRIP_TAC] THEN
  W(fun (_,w) ->
    let c = if can (find_term ((=) `excc T`)) w then `excc T` else `excc F` in
    let w0 = if c = `excc T`
             then `vector[((p:real^3)$3 - &5) / &2; p$2 / &2]:real^2`
             else `vector[(&5 - (p:real^3)$3) / &2; p$2 / &2]:real^2` in
    EXISTS_TAC (subst [c,`cc:real^2`; w0,`ww:real^2`]
                      `cc + &1 / &10 % ww:real^2`) THEN
    SUBGOAL_THEN (subst [w0,`ww:real^2`] `(ww:real^2) IN sqj`)
    ASSUME_TAC THENL
     [REWRITE_TAC[IN_SQ; VECTOR_2] THEN ASM_REAL_ARITH_TAC;
      CONJ_TAC THENL [ALL_TAC; EXISTS_TAC w0 THEN ASM_REWRITE_TAC[]]]) THEN
  ASM_SIMP_TAC[] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[excc; exsigma; VECTOR_3; VECTOR_2; VECTOR_ADD_COMPONENT;
              VECTOR_MUL_COMPONENT; CART_EQ; DIMINDEX_3; FORALL_3] THEN
  ASM_REAL_ARITH_TAC);;

let LEMMA_5_4_B = prove
 (`(?g'. homeomorphism (pants,exP F) (exg0,g')) /\
   IMAGE exg0 sqj = exC F /\
   IMAGE exg0 (cuff F) = IMAGE (exs F) (exC F) /\
   IMAGE exg0 (cuff T) = IMAGE (exs F) (exC T)`,
  REWRITE_TAC[EXG0_IMAGES] THEN
  SUBGOAL_THEN `IMAGE exg0 pants = exP F` (SUBST1_TAC o SYM) THENL
   [MATCH_MP_TAC SUBSET_ANTISYM THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_IMAGE] THEN
    MESON_TAC[EXG0_INTO; EXG0_ONTO];
    MATCH_MP_TAC LEMMA_1_2_A THEN
    REWRITE_TAC[LEMMA_1_10_C; EXG0_CONTINUOUS] THEN
    MESON_TAC[EXG0_INTO]]);;

let EXRHO_COMPONENTS = prove
 (`!p. (exrho p)$1 = p$2 /\ (exrho p)$2 = p$1 /\ (exrho p)$3 = --(p$3)`,
  REWRITE_TAC[exrho; VECTOR_3]);;

let IN_IMAGE_EXRHO = prove
 (`!X p. p IN IMAGE exrho X <=> exrho p IN X`,
  REWRITE_TAC[IN_IMAGE] THEN MESON_TAC[EXRHO_INV]);;

let EXRHO_HOMEOMORPHISM = prove
 (`homeomorphism ((:real^3),(:real^3)) (exrho,exrho)`,
  REWRITE_TAC[HOMEOMORPHISM; SUBSET_UNIV; EXRHO_INV] THEN
  MATCH_MP_TAC LIPSCHITZ_IMP_CONTINUOUS_ON THEN EXISTS_TAC `&1` THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_EQ_IMP_LE THEN
  REWRITE_TAC[REAL_MUL_LID; NORM_EQ; DOT_3; VECTOR_SUB_COMPONENT;
              EXRHO_COMPONENTS] THEN
  REAL_ARITH_TAC);;

let LEMMA_5_4_C = prove
 (`((?g'. homeomorphism (pants,exP T) (exrho o exg0,g')) /\
    IMAGE (exrho o exg0) sqj = exC T /\
    IMAGE (exrho o exg0) (cuff F) = IMAGE (exs T) (exC F) /\
    IMAGE (exrho o exg0) (cuff T) = IMAGE (exs T) (exC T)) /\
   (!i. ?g g'. homeomorphism (pants,exP i) (g,g') /\
               IMAGE g sqj = exC i /\
               IMAGE g (cuff F) = IMAGE (exs i) (exC F) /\
               IMAGE g (cuff T) = IMAGE (exs i) (exC T))`,
  MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
   [MP_TAC LEMMA_5_4_B THEN
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `g':real^3->real^2`)
      STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `exP T = IMAGE exrho (exP F)` SUBST1_TAC THENL
     [REWRITE_TAC[exP]; ALL_TAC] THEN
    REWRITE_TAC[IMAGE_o] THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [EXISTS_TAC `(g':real^3->real^2) o exrho` THEN
      MATCH_MP_TAC HOMEOMORPHISM_COMPOSE THEN EXISTS_TAC `exP F` THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HOMEOMORPHISM_OF_SUBSETS THEN
      MAP_EVERY EXISTS_TAC [`(:real^3)`; `(:real^3)`] THEN
      REWRITE_TAC[EXRHO_HOMEOMORPHISM; SUBSET_UNIV];
      ALL_TAC; ALL_TAC; ALL_TAC] THEN
    REWRITE_TAC[EXTENSION; IN_IMAGE_EXRHO; IN_IMAGE_EXS; IN_EXG;
                EXS_COMPONENTS; EXRHO_COMPONENTS] THEN
    REAL_ARITH_TAC;
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `h':real^3->real^2`)
      STRIP_ASSUME_TAC) THEN
    REWRITE_TAC[FORALL_BOOL_THM] THEN CONJ_TAC THENL
     [MAP_EVERY EXISTS_TAC [`exrho o exg0`; `h':real^3->real^2`] THEN
      ASM_REWRITE_TAC[];
      MP_TAC LEMMA_5_4_B THEN
      DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `g':real^3->real^2`)
        STRIP_ASSUME_TAC) THEN
      MAP_EVERY EXISTS_TAC [`exg0`; `g':real^3->real^2`] THEN
      ASM_REWRITE_TAC[]]]);;

(* About 80 s, in the arithmetic on the coordinates. *)

let LEMMA_5_4_D = prove
 (`(!i. exP i SUBSET exG /\ exP i INTER frontier exG SUBSET exD i /\
        exP i INTER IMAGE (exs i) exG =
        IMAGE (exs i) (exC F) UNION IMAGE (exs i) (exC T) /\
        exP i INTER IMAGE (exs (~i)) exG = {}) /\
   exP F INTER exP T = {}`,
  REWRITE_TAC[FORALL_BOOL_THM; LEMMA_5_2_A] THEN
  REWRITE_TAC[SUBSET; EXTENSION; IN_INTER; IN_UNION; NOT_IN_EMPTY;
              IN_EXP; IN_EXPIECES; IN_SCALED_PIECES; IN_IMAGE_EXS; IN_EXG;
              EXS_COMPONENTS; EXRHO_COMPONENTS; VECTOR_2] THEN
  REPEAT CONJ_TAC THEN GEN_TAC THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Definition 5.5: the walls.  extN and extG are t^N and t^G, exomega lam    *)
(* is omega_lambda.                                                          *)
(* ------------------------------------------------------------------------- *)

let exu = new_definition
  `exu x = clamp (&8 - abs x) (-- &10) (&7)`;;

let exa = new_definition
  `exa (p:real^3) =
   if p$1 = -- &20 then ee((&20 - p$2) / &40) else Cx(&1)`;;

let extN = new_definition
  `extN (q:real^2) =
   if q$1 = -- &20 then clamp ((&40 - &19 * q$2) / &320) (&0) (&1 / &4)
   else if q$2 = -- &20
   then &1 / &4 + clamp ((&40 + &19 * q$1) / &320) (&0) (&1 / &4)
   else if q$1 = &20
   then &1 / &2 + clamp ((&40 + &19 * q$2) / &320) (&0) (&1 / &4)
   else &3 / &4 + clamp ((&40 - &19 * q$1) / &320) (&0) (&1 / &4)`;;

let extG = new_definition
  `extG (q:real^2) = if q$1 = -- &20 then (&20 - q$2) / &40 else &1`;;

let exomega = new_definition
  `exomega lam q = ee((&1 - lam) * extN q + lam * extG q)`;;

let extheta = new_definition
  `extheta i (p:real^3) =
   let r = supnorm(vector[p$1; p$2]) in
   if r <= &19
   then if i then (if abs(p$1) <= &2 /\ --(p$3) >= exu(p$2)
                   then ee((p$1 + &2) / &4) else Cx(&1))
        else (if abs(p$2) <= &2 /\ p$3 >= exu(p$1)
              then ee((&2 - p$2) / &4) else Cx(&1))
   else commloop i (exomega (r - &19) ((&20 / r) % vector[p$1; p$2]))`;;

(* ------------------------------------------------------------------------- *)
(* Lemma 5.6: the walls are well defined.                                    *)
(* ------------------------------------------------------------------------- *)

(* More of the continuity toolkit, for [0,1] x 20J. *)

let LC_MAX = CONTINUOUS_ON_MAX_1;;
let LC_MIN = CONTINUOUS_ON_MIN_1;;

let LC_PCROSS = prove
 (`(!s. (\x:real^(1,2)finite_sum. lift(drop(fstcart x))) continuous_on s) /\
   (!s. (\x:real^(1,2)finite_sum. lift(sndcart x$1)) continuous_on s) /\
   (!s. (\x:real^(1,2)finite_sum. lift(sndcart x$2)) continuous_on s)`,
  REWRITE_TAC[LIFT_DROP] THEN REPEAT CONJ_TAC THEN GEN_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_ON_FSTCART THEN REWRITE_TAC[CONTINUOUS_ON_ID];
    ALL_TAC; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_ON_LIFT_COMPONENT_COMPOSE THEN
  REWRITE_TAC[ETA_AX] THEN MATCH_MP_TAC LINEAR_CONTINUOUS_ON THEN
  REWRITE_TAC[LINEAR_SNDCART]);;

let LC_EE = prove
 (`!f s. (\x:real^N. lift(f x)) continuous_on s
         ==> (\x. ee(f x)) continuous_on s`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\x:real^N. ee(f x)) = (ee o drop) o (\x. lift(f x))`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM; LIFT_DROP]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN
  ASM_REWRITE_TAC[CONTINUOUS_ON_EE]);;

let LC_TAC =
  REPEAT(FIRST
   [MATCH_ACCEPT_TAC LC_CONST;
    MATCH_ACCEPT_TAC(CONJUNCT1 LC_COMPONENT);
    MATCH_ACCEPT_TAC(CONJUNCT2 LC_COMPONENT);
    MATCH_ACCEPT_TAC(CONJUNCT1 LC_PCROSS);
    MATCH_ACCEPT_TAC(CONJUNCT1(CONJUNCT2 LC_PCROSS));
    MATCH_ACCEPT_TAC(CONJUNCT2(CONJUNCT2 LC_PCROSS));
    MATCH_ACCEPT_TAC LC_SUPNORM;
    MATCH_MP_TAC LC_ADD THEN CONJ_TAC;
    MATCH_MP_TAC LC_SUB THEN CONJ_TAC;
    MATCH_MP_TAC LC_MUL THEN CONJ_TAC;
    MATCH_MP_TAC LC_MAX THEN CONJ_TAC;
    MATCH_MP_TAC LC_MIN THEN CONJ_TAC;
    MATCH_MP_TAC LC_NEG;
    MATCH_MP_TAC LC_DIV THEN REPEAT CONJ_TAC;
    MATCH_MP_TAC LC_INV THEN CONJ_TAC]);;

let INTEGER_UNIT = prove
 (`!x. x = &0 \/ x = &1 \/ x = -- &1 ==> integer x`,
  MESON_TAC[INTEGER_CLOSED]);;

let CLAMP_NUM_CONV =
  let conv = REWR_CONV clamp THENC REAL_RAT_REDUCE_CONV in
  fun t -> let th = conv t in
           if is_ratconst(rand(concl th)) then th else failwith "CLAMP";;

let EXOMEGA_EDGES = prove
 (`(!lam q. q IN scaled (&20) sqj /\ q$1 = -- &20
               ==> exomega lam q =
                   ee((&1 - lam) *
                      clamp ((&40 - &19 * q$2) / &320) (&0) (&1 / &4) +
                      lam * (&20 - q$2) / &40)) /\
   (!lam q. q IN scaled (&20) sqj /\ q$2 = -- &20
               ==> exomega lam q =
                   ee((&1 - lam) *
                      (&1 / &4 +
                       clamp ((&40 + &19 * q$1) / &320) (&0) (&1 / &4)) +
                      lam * &1)) /\
   (!lam q. q IN scaled (&20) sqj /\ q$1 = &20
               ==> exomega lam q =
                   ee((&1 - lam) *
                      (&1 / &2 +
                       clamp ((&40 + &19 * q$2) / &320) (&0) (&1 / &4)) +
                      lam * &1)) /\
   (!lam q. q IN scaled (&20) sqj /\ q$2 = &20
               ==> exomega lam q =
                   ee((&1 - lam) *
                      (&3 / &4 +
                       clamp ((&40 - &19 * q$1) / &320) (&0) (&1 / &4)) +
                      lam * &1))`,
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[IN_SCALED_20] THEN
  STRIP_TAC THEN REWRITE_TAC[exomega; extN; extG] THEN
  ASM_CASES_TAC `(q:real^2)$1 = -- &20` THEN
  ASM_CASES_TAC `(q:real^2)$2 = -- &20` THEN
  ASM_CASES_TAC `(q:real^2)$1 = &20` THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
  TRY(FIRST_ASSUM(CONTR_TAC o CONV_RULE REAL_RAT_REDUCE_CONV)) THEN
  TRY(ASM_REAL_ARITH_TAC THEN NO_TAC) THEN
  REWRITE_TAC[EE_EQ] THEN MATCH_MP_TAC INTEGER_UNIT THEN
  CONV_TAC(ONCE_DEPTH_CONV CLAMP_NUM_CONV) THEN REAL_ARITH_TAC);;

(* (a): at the corners (-20,-20), (20,-20), (20,20) the two formulas for    *)
(* t^N agree, and those for t^G; at (-20,20) they give 0 and 1; so           *)
(* omega_lambda is given by the formula of each closed edge, and it is       *)
(* continuous.                                                               *)

let LEMMA_5_6_A = prove
 (`clamp ((&40 - &19 * -- &20) / &320) (&0) (&1 / &4) =
   &1 / &4 + clamp ((&40 + &19 * -- &20) / &320) (&0) (&1 / &4) /\
   (&20 - -- &20) / &40 = &1 /\
   &1 / &4 + clamp ((&40 + &19 * &20) / &320) (&0) (&1 / &4) =
   &1 / &2 + clamp ((&40 + &19 * -- &20) / &320) (&0) (&1 / &4) /\
   &1 / &2 + clamp ((&40 + &19 * &20) / &320) (&0) (&1 / &4) =
   &3 / &4 + clamp ((&40 - &19 * &20) / &320) (&0) (&1 / &4) /\
   clamp ((&40 - &19 * &20) / &320) (&0) (&1 / &4) = &0 /\
   &3 / &4 + clamp ((&40 - &19 * -- &20) / &320) (&0) (&1 / &4) = &1 /\
   (&20 - &20) / &40 = &0 /\
   (!lam q. q IN scaled (&20) sqj /\ q$1 = -- &20
               ==> exomega lam q =
                   ee((&1 - lam) *
                      clamp ((&40 - &19 * q$2) / &320) (&0) (&1 / &4) +
                      lam * (&20 - q$2) / &40)) /\
   (!lam q. q IN scaled (&20) sqj /\ q$2 = -- &20
               ==> exomega lam q =
                   ee((&1 - lam) *
                      (&1 / &4 +
                       clamp ((&40 + &19 * q$1) / &320) (&0) (&1 / &4)) +
                      lam * &1)) /\
   (!lam q. q IN scaled (&20) sqj /\ q$1 = &20
               ==> exomega lam q =
                   ee((&1 - lam) *
                      (&1 / &2 +
                       clamp ((&40 + &19 * q$2) / &320) (&0) (&1 / &4)) +
                      lam * &1)) /\
   (!lam q. q IN scaled (&20) sqj /\ q$2 = &20
               ==> exomega lam q =
                   ee((&1 - lam) *
                      (&3 / &4 +
                       clamp ((&40 - &19 * q$1) / &320) (&0) (&1 / &4)) +
                      lam * &1)) /\
   (\x. exomega (drop(fstcart x)) (sndcart x)) continuous_on
   (interval[vec 0,vec 1] PCROSS scaled (&20) sqj)`,
  REWRITE_TAC[EXOMEGA_EDGES] THEN REPEAT CONJ_TAC THEN
  TRY(REWRITE_TAC[clamp] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN NO_TAC) THEN
  MATCH_MP_TAC LEMMA_1_2_B THEN
  EXISTS_TAC
   `{interval[vec 0:real^1,vec 1] PCROSS
     interval[vector[-- &20; -- &20],vector[-- &20; &20]]:real^2->bool,
     interval[vec 0:real^1,vec 1] PCROSS
     interval[vector[-- &20; -- &20],vector[&20; -- &20]]:real^2->bool,
     interval[vec 0:real^1,vec 1] PCROSS
     interval[vector[&20; -- &20],vector[&20; &20]]:real^2->bool,
     interval[vec 0:real^1,vec 1] PCROSS
     interval[vector[-- &20; &20],vector[&20; &20]]:real^2->bool}` THEN
  REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY; FORALL_IN_INSERT; NOT_IN_EMPTY;
              UNIONS_INSERT; UNIONS_0; UNION_EMPTY; GSYM PCROSS_UNION] THEN
  SUBGOAL_THEN
   `!a b:real^2. interval[a,b] SUBSET scaled (&20) sqj
                 ==> closed_in (subtopology euclidean
                                 (interval[vec 0:real^1,vec 1] PCROSS
                                  scaled (&20) sqj))
                               (interval[vec 0:real^1,vec 1] PCROSS
                                interval[a,b])`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC CLOSED_SUBSET THEN
    SIMP_TAC[CLOSED_PCROSS; CLOSED_INTERVAL] THEN
    MATCH_MP_TAC PCROSS_MONO THEN ASM_REWRITE_TAC[SUBSET_REFL];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [AP_TERM_TAC THEN
    REWRITE_TAC[EXTENSION; IN_UNION; IN_SCALED_20; IN_INTERVAL; DIMINDEX_2;
                FORALL_2; VECTOR_2] THEN
    REAL_ARITH_TAC;
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[SUBSET; IN_SCALED_20; IN_INTERVAL; DIMINDEX_2;
                FORALL_2; VECTOR_2] THEN
    REAL_ARITH_TAC;
    ALL_TAC;
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[SUBSET; IN_SCALED_20; IN_INTERVAL; DIMINDEX_2;
                FORALL_2; VECTOR_2] THEN
    REAL_ARITH_TAC;
    ALL_TAC;
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[SUBSET; IN_SCALED_20; IN_INTERVAL; DIMINDEX_2;
                FORALL_2; VECTOR_2] THEN
    REAL_ARITH_TAC;
    ALL_TAC;
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[SUBSET; IN_SCALED_20; IN_INTERVAL; DIMINDEX_2;
                FORALL_2; VECTOR_2] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_ON_EQ THEN
  W(fun (_,w) ->
    let iv = rand(rand(rand(snd(dest_exists w)))) in
    let a,b = dest_pair(hd(dest_list(rand iv))) in
    let a1 = el 0 (dest_list(rand a)) and a2 = el 1 (dest_list(rand a))
    and b1 = el 0 (dest_list(rand b)) in
    let lam = `drop(fstcart(x:real^(1,2)finite_sum))`
    and q1 = `sndcart(x:real^(1,2)finite_sum)$1`
    and q2 = `sndcart(x:real^(1,2)finite_sum)$2` in
    let body =
      if a1 = b1 then
        if a1 = `-- &20` then
          subst [lam,`lam:real`; q2,`q2:real`]
           `(&1 - lam) * clamp ((&40 - &19 * q2) / &320) (&0) (&1 / &4) +
            lam * (&20 - q2) / &40`
        else
          subst [lam,`lam:real`; q2,`q2:real`]
           `(&1 - lam) * (&1 / &2 +
                          clamp ((&40 + &19 * q2) / &320) (&0) (&1 / &4)) +
            lam * &1`
      else if a2 = `-- &20` then
          subst [lam,`lam:real`; q1,`q1:real`]
           `(&1 - lam) * (&1 / &4 +
                          clamp ((&40 + &19 * q1) / &320) (&0) (&1 / &4)) +
            lam * &1`
      else
          subst [lam,`lam:real`; q1,`q1:real`]
           `(&1 - lam) * (&3 / &4 +
                          clamp ((&40 - &19 * q1) / &320) (&0) (&1 / &4)) +
            lam * &1` in
    EXISTS_TAC (mk_abs(`x:real^(1,2)finite_sum`,mk_comb(`ee`,body)))) THEN
  (CONJ_TAC THENL
   [REWRITE_TAC[FORALL_IN_PCROSS; FSTCART_PASTECART; SNDCART_PASTECART] THEN
    REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
    FIRST(map MATCH_MP_TAC (CONJUNCTS EXOMEGA_EDGES)) THEN
    POP_ASSUM MP_TAC THEN
    REWRITE_TAC[IN_SCALED_20; IN_INTERVAL; DIMINDEX_2; FORALL_2; VECTOR_2] THEN
    REAL_ARITH_TAC;
    MATCH_MP_TAC LC_EE THEN REWRITE_TAC[clamp] THEN LC_TAC THEN
    CONV_TAC REAL_RAT_REDUCE_CONV]));;

let LEMMA_5_6_B = prove
 (`!q. q IN scaled (&20) sqj
       ==> exomega (&1) q =
           if q$1 = -- &20 then ee((&20 - q$2) / &40) else Cx(&1)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[exomega; extG] THEN
  REWRITE_TAC[REAL_SUB_REFL; REAL_MUL_LZERO; REAL_ADD_LID; REAL_MUL_LID] THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC EE_INTEGER THEN REWRITE_TAC[INTEGER_CLOSED]);;

let COMMLOOP_TABLE_TAC =
  W(fun (_,w) ->
    let t = rand(rand(find_term (fun t -> is_comb t &&
              is_comb(rator t) && rator(rator t) = `commloop` &&
              is_comb(rand t) && rator(rand t) = `ee`) w)) in
    FIRST (map (fun row ->
      MP_TAC(SPEC t row) THEN ANTS_TAC THENL
       [ASM_REAL_ARITH_TAC;
        DISCH_THEN(fun th -> REWRITE_TAC[th])])
      (CONJUNCTS LEMMA_1_7_A_TABLE)));;

let EE_INTEGER_TAC =
  REWRITE_TAC[GSYM EE_0; EE_EQ] THEN
  CONV_TAC(ONCE_DEPTH_CONV(fun t ->
    if is_comb t && rator t = `integer` then RAND_CONV REAL_POLY_CONV t
    else fail())) THEN
  REWRITE_TAC[INTEGER_NEG; INTEGER_CLOSED];;

let LEMMA_5_6_C = prove
 (`!i p. p IN tnb exG exP exs /\ supnorm(vector[p$1; p$2]) = &19
         ==> extheta i p =
             commloop i (exomega (&0) ((&20 / &19) % vector[p$1; p$2]))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tnb; IN_DIFF; IN_EXG] THEN STRIP_TAC THEN
  REWRITE_TAC[extheta] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  ASM_REWRITE_TAC[REAL_LE_REFL] THEN
  ABBREV_TAC `q = (&20 / &19) % vector[(p:real^3)$1; p$2]:real^2` THEN
  SUBGOAL_THEN `q IN scaled (&20) sqj /\ q$1 = &20 / &19 * (p:real^3)$1 /\
                q$2 = &20 / &19 * p$2`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "q" THEN
    REWRITE_TAC[IN_SCALED_20; VECTOR_MUL_COMPONENT; VECTOR_2] THEN
    UNDISCH_TAC `supnorm(vector[(p:real^3)$1; p$2]) = &19` THEN
    REWRITE_TAC[supnorm; VECTOR_2] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(p:real^3)$1 = -- &19 \/ p$2 = -- &19 \/ p$1 = &19 \/
                p$2 = &19`
  MP_TAC THENL
   [UNDISCH_TAC `supnorm(vector[(p:real^3)$1; p$2]) = &19` THEN
    REWRITE_TAC[supnorm; VECTOR_2] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  STRIP_TAC THEN FIRST_ASSUM(fun th ->
    RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN REWRITE_TAC[th]) THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN
  RULE_ASSUM_TAC(CONV_RULE REAL_RAT_REDUCE_CONV) THEN
  FIRST(map (fun th ->
    MP_TAC(SPECL [`&0`; `q:real^2`] th) THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN NO_TAC;
      DISCH_THEN SUBST1_TAC])
    (map (fun n -> el n (CONJUNCTS LEMMA_5_6_A)) [7;8;9;10])) THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `(p:real^3)$1 < -- &2` THEN
  ASM_CASES_TAC `&2 < (p:real^3)$1` THEN
  ASM_CASES_TAC `(p:real^3)$2 < -- &2` THEN
  ASM_CASES_TAC `&2 < (p:real^3)$2` THEN
  TRY(ASM_REAL_ARITH_TAC THEN NO_TAC) THEN
  W(fun (_,w) ->
    let c = find_term (fun t -> is_comb t && is_comb(rator t) &&
              is_comb(rator(rator t)) && rator(rator(rator t)) = `clamp`) w in
    let h = rand c and l = rand(rator c) and v = rand(rator(rator c)) in
    FIRST (map (fun r -> SUBGOAL_THEN (mk_eq(c,r)) SUBST1_TAC THENL
                 [REWRITE_TAC[clamp] THEN ASM_REAL_ARITH_TAC; ALL_TAC])
               [l; h; v])) THEN
  BOOL_CASES_TAC `i:bool` THEN REWRITE_TAC[] THEN
  COMMLOOP_TABLE_TAC THEN
  REWRITE_TAC[exu; clamp] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
  REPEAT COND_CASES_TAC THEN
  FIRST [EE_INTEGER_TAC THEN NO_TAC; ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Lemma 5.7: where the walls could jump.                                    *)
(* ------------------------------------------------------------------------- *)

let IN_TNB = prove
 (`!p. p IN tnb exG exP exs <=>
       (abs(p$1) <= &20 /\ abs(p$2) <= &20 /\ abs(p$3) <= &10) /\
       ~(p IN exP F) /\ ~(p IN exP T) /\
       ~(-- &1 < p$1 /\ p$1 < &1 /\ -- &2 < p$2 /\ p$2 < &2 /\
         &3 < p$3 /\ p$3 < &7) /\
       ~(-- &2 < p$1 /\ p$1 < &2 /\ -- &1 < p$2 /\ p$2 < &1 /\
         -- &7 < p$3 /\ p$3 < -- &3)`,
  REWRITE_TAC[tnb; IN_DIFF; IN_UNION; IN_EXG; LEMMA_5_2_B;
              INTERIOR_CLOSED_INTERVAL; IN_INTERVAL; DIMINDEX_3; FORALL_3;
              VECTOR_3] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN CONV_TAC TAUT);;

let EXRHO_TNB = prove
 (`!p. exrho p IN tnb exG exP exs <=> p IN tnb exG exP exs`,
  GEN_TAC THEN REWRITE_TAC[IN_TNB; IN_EXP; EXRHO_INV; EXRHO_COMPONENTS] THEN
  REWRITE_TAC[REAL_ABS_NEG; REAL_ARITH
   `(&3 < --x <=> x < -- &3) /\ (--x < &7 <=> -- &7 < x) /\
    (-- &7 < --x <=> x < &7) /\ (--x < -- &3 <=> &3 < x)`] THEN
  CONV_TAC TAUT);;

let LEMMA_5_7_A = prove
 (`!p. p IN tnb exG exP exs /\ abs(p$2) < &2 /\ p$3 = exu(p$1)
       ==> abs(p$1) < &1 /\ p$3 = &7 /\
           ?e. &0 < e /\
               !p'. p' IN tnb exG exP exs /\ dist(p',p) < e ==> p'$3 >= &7`,
  GEN_TAC THEN REWRITE_TAC[exu; clamp] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [IN_TNB]) THEN
  REWRITE_TAC[IN_EXP; TAUT `~(a \/ b) <=> ~a /\ ~b`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC (CONJUNCTS_THEN2
    STRIP_ASSUME_TAC (K ALL_TAC))) THEN
  SUBGOAL_THEN `abs((p:real^3)$1) < &1` ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    ASM_CASES_TAC `&18 <= abs((p:real^3)$1)` THENL
     [UNDISCH_TAC `~((p:real^3) IN explate)` THEN
      REWRITE_TAC[IN_EXPIECES; IN_SCALED_PIECES; VECTOR_2] THEN
      SUBGOAL_THEN `(p:real^3)$3 = -- &10` (fun th -> REWRITE_TAC[th]) THENL
       [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      UNDISCH_TAC `&18 <= abs((p:real^3)$1)` THEN
      UNDISCH_TAC `abs((p:real^3)$1) <= &20` THEN
      UNDISCH_TAC `abs((p:real^3)$2) <= &20` THEN
      UNDISCH_TAC `abs((p:real^3)$2) < &2` THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `(p:real^3)$3 = &8 - abs(p$1)` ASSUME_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_CASES_TAC `abs((p:real^3)$1) = &1` THENL
     [MP_TAC(CONJUNCT1(CONJUNCT2(CONJUNCT2(SPEC `F`
        (CONJUNCT1 LEMMA_5_4_D))))) THEN
      DISCH_THEN(MP_TAC o SPEC `p:real^3` o
        REWRITE_RULE[EXTENSION; IN_INTER; IN_UNION]) THEN
      REWRITE_TAC[IN_IMAGE_EXS; EXS_COMPONENTS; IN_EXG; IN_EXP] THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `abs((p:real^3)$1) = &1` THEN
      UNDISCH_TAC `abs((p:real^3)$2) < &2` THEN
      UNDISCH_TAC `(p:real^3)$3 = &8 - abs(p$1)` THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    UNDISCH_TAC `~((p:real^3) IN exprongm)` THEN
    UNDISCH_TAC `~((p:real^3) IN exprongp)` THEN
    REWRITE_TAC[IN_EXPIECES] THEN
    UNDISCH_TAC `~(&18 <= abs((p:real^3)$1))` THEN
    UNDISCH_TAC `~(abs((p:real^3)$1) < &1)` THEN
    UNDISCH_TAC `abs((p:real^3)$2) < &2` THEN
    UNDISCH_TAC `(p:real^3)$3 = &8 - abs(p$1)` THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(p:real^3)$3 = &7` ASSUME_TAC THENL
   [UNDISCH_TAC `abs((p:real^3)$1) < &1` THEN
    UNDISCH_TAC `(p:real^3)$3 = max (-- &10) (min (&7) (&8 - abs(p$1)))` THEN
    REAL_ARITH_TAC;
    REWRITE_TAC[ASSUME `abs((p:real^3)$1) < &1`;
                ASSUME `(p:real^3)$3 = &7`]] THEN
  EXISTS_TAC `min (&1 - abs((p:real^3)$1)) (&2 - abs(p$2))` THEN
  CONJ_TAC THENL
   [UNDISCH_TAC `abs((p:real^3)$1) < &1` THEN
    UNDISCH_TAC `abs((p:real^3)$2) < &2` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `p':real^3` THEN REWRITE_TAC[IN_TNB] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o el 5 o CONJUNCTS) MP_TAC) THEN
  MP_TAC(ISPECL [`p' - p:real^3`; `1`] COMPONENT_LE_NORM) THEN
  MP_TAC(ISPECL [`p' - p:real^3`; `2`] COMPONENT_LE_NORM) THEN
  MP_TAC(ISPECL [`p' - p:real^3`; `3`] COMPONENT_LE_NORM) THEN
  UNDISCH_TAC `abs((p:real^3)$1) < &1` THEN
  UNDISCH_TAC `abs((p:real^3)$2) < &2` THEN
  UNDISCH_TAC `(p:real^3)$3 = &7` THEN
  REWRITE_TAC[dist; DIMINDEX_3; ARITH; VECTOR_SUB_COMPONENT] THEN
  REAL_ARITH_TAC);;

let LEMMA_5_7_B = prove
 (`!p. p IN tnb exG exP exs /\ abs(p$1) < &2 /\ --(p$3) = exu(p$2)
       ==> abs(p$2) < &1 /\ p$3 = -- &7 /\
           ?e. &0 < e /\
               !p'. p' IN tnb exG exP exs /\ dist(p',p) < e ==> p'$3 <= -- &7`,
  GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `exrho p` LEMMA_5_7_A) THEN
  ASM_REWRITE_TAC[EXRHO_TNB; EXRHO_COMPONENTS] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC))) THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  EXISTS_TAC `e:real` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `p':real^3` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `exrho p'`) THEN
  ASM_REWRITE_TAC[EXRHO_TNB; EXRHO_COMPONENTS] THEN
  ANTS_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
  UNDISCH_TAC `dist(p':real^3,p) < e` THEN
  MATCH_MP_TAC(REAL_ARITH `x = y ==> y < e ==> x < e`) THEN
  REWRITE_TAC[dist; NORM_EQ; DOT_3; VECTOR_SUB_COMPONENT;
              EXRHO_COMPONENTS] THEN
  REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Lemma 5.8: the walls, (T6).                                               *)
(* ------------------------------------------------------------------------- *)

let EXTHETA_CORE = prove
 (`!i p. supnorm(vector[p$1; p$2]) <= &19
         ==> extheta i p =
             if i then (if abs(p$1) <= &2 /\ --(p$3) >= exu(p$2)
                        then ee((p$1 + &2) / &4) else Cx(&1))
             else (if abs(p$2) <= &2 /\ p$3 >= exu(p$1)
                   then ee((&2 - p$2) / &4) else Cx(&1))`,
  SIMP_TAC[extheta; LET_DEF; LET_END_DEF]);;

let EXTHETA_SHELL = prove
 (`!i p. &19 < supnorm(vector[p$1; p$2])
         ==> extheta i p =
             commloop i (exomega (supnorm(vector[p$1; p$2]) - &19)
                                 ((&20 / supnorm(vector[p$1; p$2])) %
                                  vector[p$1; p$2]))`,
  SIMP_TAC[extheta; LET_DEF; LET_END_DEF; GSYM REAL_NOT_LT]);;

let EXOMEGA_CIRCLE = prove
 (`!lam q. exomega lam q IN circle`,
  REWRITE_TAC[exomega; EE_IN_CIRCLE]);;

let EXU_BOUNDS = prove
 (`!x. exu x <= &7 /\ (abs x <= &2 ==> &6 <= exu x) /\
       (abs x <= &1 ==> exu x = &7)`,
  REWRITE_TAC[exu; clamp] THEN REAL_ARITH_TAC);;

let LEMMA_5_8_WEDGE = prove
 (`!p. p IN tnb exG exP exs ==> (extheta F p,extheta T p) IN wedge`,
  GEN_TAC THEN DISCH_TAC THEN
  ASM_CASES_TAC `supnorm(vector[(p:real^3)$1; p$2]) <= &19` THENL
   [ASM_SIMP_TAC[EXTHETA_CORE] THEN
    REWRITE_TAC[wedge; IN_ELIM_THM; PAIR_EQ] THEN
    MAP_EVERY EXISTS_TAC
     [`if abs((p:real^3)$2) <= &2 /\ p$3 >= exu(p$1)
       then ee((&2 - p$2) / &4) else Cx(&1)`;
      `if abs((p:real^3)$1) <= &2 /\ --(p$3) >= exu(p$2)
       then ee((p$1 + &2) / &4) else Cx(&1)`] THEN
    REWRITE_TAC[] THEN
    REPEAT(COND_CASES_TAC THEN REWRITE_TAC[EE_IN_CIRCLE; ONE_IN_CIRCLE]) THEN
    MP_TAC(SPEC `(p:real^3)$1` EXU_BOUNDS) THEN
    MP_TAC(SPEC `(p:real^3)$2` EXU_BOUNDS) THEN
    ASM_REAL_ARITH_TAC;
    RULE_ASSUM_TAC(REWRITE_RULE[REAL_NOT_LE]) THEN
    ASM_SIMP_TAC[EXTHETA_SHELL] THEN
    MATCH_MP_TAC(CONJUNCT1(CONJUNCT2 LEMMA_1_7_A)) THEN
    REWRITE_TAC[EXOMEGA_CIRCLE]]);;

let LEMMA_5_8_LO = prove
 (`!i p. p IN tlo exL exC ==> extheta i p = commloop i (exa p)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tlo; IN_DIFF; IN_EXG] THEN STRIP_TAC THEN
  SUBGOAL_THEN `supnorm(vector[(p:real^3)$1; p$2]) = &20` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[supnorm; VECTOR_2]; ALL_TAC] THEN
  ASM_SIMP_TAC[EXTHETA_SHELL; REAL_ARITH `&19 < &20`] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN REWRITE_TAC[VECTOR_MUL_LID] THEN
  AP_TERM_TAC THEN
  W(fun (_,w) -> MP_TAC(SPEC (rand(lhs w)) LEMMA_5_6_B)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[IN_SCALED_20; VECTOR_2]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[exa; VECTOR_2]);;

let LEMMA_5_8_D = prove
 (`!i j p. p IN exD i DIFF exP i ==> extheta j p = Cx(&1)`,
  REPEAT GEN_TAC THEN BOOL_CASES_TAC `i:bool` THEN
  REWRITE_TAC[IN_DIFF; IN_EXG; IN_EXP; IN_EXPIECES;
              IN_SCALED_PIECES; EXRHO_COMPONENTS; VECTOR_2] THEN
  REWRITE_TAC[DE_MORGAN_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC (CONJUNCTS_THEN2
    MP_TAC (K ALL_TAC))) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
  DISCH_TAC THENL
   [SUBGOAL_THEN `&14 < abs((p:real^3)$2) /\ abs(p$2) < &18 /\
                  abs(p$1) < &2` STRIP_ASSUME_TAC;
    SUBGOAL_THEN `&14 < abs((p:real^3)$1) /\ abs(p$1) < &18 /\
                  abs(p$2) < &2` STRIP_ASSUME_TAC] THEN
  TRY(UNDISCH_TAC `abs((p:real^3)$1) <= &20` THEN
      UNDISCH_TAC `abs((p:real^3)$2) <= &20` THEN
      POP_ASSUM MP_TAC THEN REAL_ARITH_TAC THEN NO_TAC) THEN
  (SUBGOAL_THEN `supnorm(vector[(p:real^3)$1; p$2]) <= &19` ASSUME_TAC THENL
    [REWRITE_TAC[supnorm; VECTOR_2] THEN ASM_REAL_ARITH_TAC; ALL_TAC]) THEN
  ASM_SIMP_TAC[EXTHETA_CORE] THEN
  REPEAT COND_CASES_TAC THEN REWRITE_TAC[] THEN
  POP_ASSUM MP_TAC THEN ASM_REWRITE_TAC[exu; clamp] THEN ASM_REAL_ARITH_TAC);;

let FACTS_TAC tm =
  DISCH_THEN(fun th -> SUBGOAL_THEN tm STRIP_ASSUME_TAC THENL
   [MP_TAC th THEN REPEAT COND_CASES_TAC THEN REAL_ARITH_TAC; ALL_TAC]);;

let LEMMA_5_8_SLO = prove
 (`!i p. p IN IMAGE (exs i) (tlo exL exC)
         ==> extheta i p = exa(exsinv i p) /\ extheta (~i) p = Cx(&1)`,
  REPEAT GEN_TAC THEN BOOL_CASES_TAC `i:bool` THEN
  REWRITE_TAC[IN_IMAGE_EXS; tlo; IN_DIFF; IN_UNION; IN_EXG; EXS_COMPONENTS;
              exa] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THENL
   [FACTS_TAC `abs((p:real^3)$2) < &1 /\ abs(p$1) <= &2 /\
               -- &7 <= p$3 /\ p$3 <= -- &3`;
    FACTS_TAC `abs((p:real^3)$1) < &1 /\ abs(p$2) <= &2 /\
               &3 <= p$3 /\ p$3 <= &7`] THEN
  (SUBGOAL_THEN `supnorm(vector[(p:real^3)$1; p$2]) <= &19` ASSUME_TAC THENL
    [REWRITE_TAC[supnorm; VECTOR_2] THEN ASM_REAL_ARITH_TAC; ALL_TAC]) THEN
  ASM_SIMP_TAC[EXTHETA_CORE] THEN
  MP_TAC(SPEC `(p:real^3)$1` EXU_BOUNDS) THEN
  MP_TAC(SPEC `(p:real^3)$2` EXU_BOUNDS) THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT COND_CASES_TAC THEN
  FIRST [EE_INTEGER_TAC THEN NO_TAC; ASM_REAL_ARITH_TAC]);;

let LEMMA_5_8_SD = prove
 (`!i j k p. p IN IMAGE (exs i) (tdo exD exC j) ==> extheta k p = Cx(&1)`,
  REPEAT GEN_TAC THEN BOOL_CASES_TAC `i:bool` THEN
  REWRITE_TAC[IN_IMAGE_EXS; tdo; IN_DIFF; IN_EXG; EXS_COMPONENTS] THEN
  FIRST
   [FACTS_TAC `abs((p:real^3)$2) = &1 /\ abs(p$1) < &2 /\
               -- &7 < p$3 /\ p$3 < -- &3`;
    FACTS_TAC `abs((p:real^3)$1) = &1 /\ abs(p$2) < &2 /\
               &3 < p$3 /\ p$3 < &7`] THEN
  (SUBGOAL_THEN `supnorm(vector[(p:real^3)$1; p$2]) <= &19` ASSUME_TAC THENL
    [REWRITE_TAC[supnorm; VECTOR_2] THEN ASM_REAL_ARITH_TAC; ALL_TAC]) THEN
  ASM_SIMP_TAC[EXTHETA_CORE] THEN
  MP_TAC(SPEC `(p:real^3)$1` EXU_BOUNDS) THEN
  MP_TAC(SPEC `(p:real^3)$2` EXU_BOUNDS) THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_LE_REFL] THEN REPEAT STRIP_TAC THEN
  REPEAT COND_CASES_TAC THEN REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC);;

(* For the continuity of the walls. *)

let LC_COMPONENT3 = prove
 (`(!s. (\x:real^3. lift(x$1)) continuous_on s) /\
   (!s. (\x:real^3. lift(x$2)) continuous_on s) /\
   (!s. (\x:real^3. lift(x$3)) continuous_on s)`,
  REPEAT CONJ_TAC THEN GEN_TAC THEN
  MATCH_MP_TAC CONTINUOUS_ON_LIFT_COMPONENT THEN
  REWRITE_TAC[DIMINDEX_3] THEN ARITH_TAC);;

let LC_TAC =
  REPEAT(FIRST
   [MATCH_ACCEPT_TAC LC_CONST;
    MATCH_ACCEPT_TAC(CONJUNCT1 LC_COMPONENT);
    MATCH_ACCEPT_TAC(CONJUNCT2 LC_COMPONENT);
    MATCH_ACCEPT_TAC(CONJUNCT1 LC_COMPONENT3);
    MATCH_ACCEPT_TAC(CONJUNCT1(CONJUNCT2 LC_COMPONENT3));
    MATCH_ACCEPT_TAC(CONJUNCT2(CONJUNCT2 LC_COMPONENT3));
    MATCH_ACCEPT_TAC(CONJUNCT1 LC_PCROSS);
    MATCH_ACCEPT_TAC(CONJUNCT1(CONJUNCT2 LC_PCROSS));
    MATCH_ACCEPT_TAC(CONJUNCT2(CONJUNCT2 LC_PCROSS));
    MATCH_ACCEPT_TAC LC_SUPNORM;
    MATCH_MP_TAC LC_ADD THEN CONJ_TAC;
    MATCH_MP_TAC LC_SUB THEN CONJ_TAC;
    MATCH_MP_TAC LC_MUL THEN CONJ_TAC;
    MATCH_MP_TAC LC_MAX THEN CONJ_TAC;
    MATCH_MP_TAC LC_MIN THEN CONJ_TAC;
    MATCH_MP_TAC CONTINUOUS_ON_LIFT_ABS;
    MATCH_MP_TAC LC_NEG;
    MATCH_MP_TAC LC_DIV THEN REPEAT CONJ_TAC;
    MATCH_MP_TAC LC_INV THEN CONJ_TAC]);;

let CLOSED_LE = prove
 (`!f g. (\x:real^N. lift(f x)) continuous_on (:real^N) /\
         (\x. lift(g x)) continuous_on (:real^N)
         ==> closed {x | f x <= g x}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `{x:real^N | f x <= g x} =
                {x | (\x. lift(f x - g x)) x IN {y:real^1 | y$1 <= &0}}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; GSYM drop; LIFT_DROP] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_CLOSED_PREIMAGE_UNIV THEN
  REWRITE_TAC[CLOSED_HALFSPACE_COMPONENT_LE] THEN
  MP_TAC(ISPECL [`\x:real^N. lift(f x - g x)`; `(:real^N)`]
    CONTINUOUS_ON_EQ_CONTINUOUS_AT) THEN
  REWRITE_TAC[OPEN_UNIV; IN_UNIV] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC LC_SUB THEN ASM_REWRITE_TAC[]);;

let EXU_LIPSCHITZ = prove
 (`!a b. abs(exu a - exu b) <= abs(a - b)`,
  REWRITE_TAC[exu; clamp] THEN REAL_ARITH_TAC);;

let MAX_LMUL_POS = prove
 (`!c a b. &0 <= c ==> max (c * a) (c * b) = c * max a b`,
  REPEAT STRIP_TAC THEN DISJ_CASES_TAC(REAL_ARITH `a <= b \/ b <= a`) THEN
  FIRST_ASSUM(fun th -> ASSUME_TAC(MATCH_MP REAL_LE_LMUL
    (CONJ (ASSUME `&0 <= c`) th))) THEN
  ASM_SIMP_TAC[REAL_ARITH `x <= y ==> max x y = y`;
               REAL_ARITH `y <= x ==> max x y = x`]);;

let EXTHETA_SHELL_CONTINUOUS = prove
 (`!i. (\p. commloop i (exomega (supnorm(vector[p$1; p$2]) - &19)
                                ((&20 / supnorm(vector[p$1; p$2])) %
                                 vector[p$1; p$2])))
       continuous_on (tnb exG exP exs INTER
                      {p | &19 <= supnorm(vector[p$1; p$2])})`,
  GEN_TAC THEN
  ABBREV_TAC `S = tnb exG exP exs INTER
                  {p:real^3 | &19 <= supnorm(vector[p$1; p$2])}` THEN
  SUBGOAL_THEN
   `!p:real^3. p IN S
               ==> &19 <= supnorm(vector[p$1; p$2]) /\
                   supnorm(vector[p$1; p$2]) <= &20`
  ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN REWRITE_TAC[IN_INTER; IN_ELIM_THM; IN_TNB] THEN
    REWRITE_TAC[supnorm; VECTOR_2] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC
   `h = \p:real^3. pastecart (lift(supnorm(vector[p$1; p$2]) - &19))
                             ((&20 / supnorm(vector[p$1; p$2])) %
                              vector[p$1; p$2]:real^2)` THEN
  SUBGOAL_THEN
   `(\p. commloop i (exomega (supnorm(vector[p$1; p$2]) - &19)
                             ((&20 / supnorm(vector[p$1; p$2])) %
                              vector[p$1; p$2]))) =
    commloop i o (\x. exomega (drop(fstcart x)) (sndcart x)) o
    (h:real^3->real^(1,2)finite_sum)`
  SUBST1_TAC THENL
   [EXPAND_TAC "h" THEN
    REWRITE_TAC[FUN_EQ_THM; o_THM; FSTCART_PASTECART; SNDCART_PASTECART;
                LIFT_DROP];
    ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
     [EXPAND_TAC "h" THEN MATCH_MP_TAC CONTINUOUS_ON_PASTECART THEN
      CONJ_TAC THENL
       [REWRITE_TAC[supnorm; VECTOR_2] THEN LC_TAC;
        ONCE_REWRITE_TAC[CONTINUOUS_ON_COMPONENTWISE_LIFT] THEN
        REWRITE_TAC[DIMINDEX_2; FORALL_2; VECTOR_MUL_COMPONENT; VECTOR_2] THEN
        REWRITE_TAC[supnorm; VECTOR_2] THEN CONJ_TAC THEN LC_TAC THEN
        X_GEN_TAC `p:real^3` THEN DISCH_TAC THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `p:real^3`) THEN
        ASM_REWRITE_TAC[supnorm; VECTOR_2] THEN REAL_ARITH_TAC];
      MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
      EXISTS_TAC `interval[vec 0:real^1,vec 1] PCROSS scaled (&20) sqj` THEN
      REWRITE_TAC[funpow 11 CONJUNCT2 LEMMA_5_6_A] THEN
      EXPAND_TAC "h" THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; PASTECART_IN_PCROSS] THEN
      X_GEN_TAC `p:real^3` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `p:real^3`) THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[IN_INTERVAL_1; DROP_VEC; LIFT_DROP; IN_SCALED_20;
                  VECTOR_MUL_COMPONENT; VECTOR_2; supnorm] THEN
      STRIP_TAC THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      ABBREV_TAC `r = max (abs((p:real^3)$1)) (abs(p$2))` THEN
      SUBGOAL_THEN `&0 < &20 / r` ASSUME_TAC THENL
       [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      ASM_SIMP_TAC[REAL_ABS_MUL; REAL_ARITH `&0 < c ==> abs c = c`;
                   MAX_LMUL_POS; REAL_LT_IMP_LE] THEN
      EXPAND_TAC "r" THEN
      REWRITE_TAC[] THEN UNDISCH_TAC `&19 <= r` THEN EXPAND_TAC "r" THEN
      CONV_TAC REAL_FIELD];
    MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `circle` THEN
    REWRITE_TAC[CONJUNCT1 LEMMA_1_7_A] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; o_THM; EXOMEGA_CIRCLE]]);;

let COMPONENT_DIST = prove
 (`!x y:real^3. abs(x$1 - y$1) <= dist(x,y) /\ abs(x$2 - y$2) <= dist(x,y) /\
                abs(x$3 - y$3) <= dist(x,y)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[dist] THEN
  REPEAT CONJ_TAC THEN
  W(fun (_,w) -> let k = rand(lhand(rand(lhand w))) in
    MP_TAC(ISPECL [`x - y:real^3`; k] COMPONENT_LE_NORM)) THEN
  REWRITE_TAC[DIMINDEX_3; ARITH; VECTOR_SUB_COMPONENT]);;

let EXTHETA_CORE_CONTINUOUS_F = prove
 (`(\p. if abs(p$2) <= &2 /\ p$3 >= exu(p$1)
        then ee((&2 - p$2) / &4) else Cx(&1))
   continuous_on (tnb exG exP exs INTER
                  {p | supnorm(vector[p$1; p$2]) <= &19})`,
  ABBREV_TAC `S = tnb exG exP exs INTER
                  {p:real^3 | supnorm(vector[p$1; p$2]) <= &19}` THEN
  ABBREV_TAC `V = S INTER ({p:real^3 | abs(p$2) <= &2} INTER
                           {p | exu(p$1) <= p$3})` THEN
  ABBREV_TAC `W = S INTER {p:real^3 | abs(p$2) < &2 /\ exu(p$1) <= p$3}` THEN
  REWRITE_TAC[real_ge] THEN
  MATCH_MP_TAC LEMMA_1_2_B THEN EXISTS_TAC `{V:real^3->bool, S DIFF W}` THEN
  REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY; FORALL_IN_INSERT; NOT_IN_EMPTY;
              UNIONS_INSERT; UNIONS_0; UNION_EMPTY] THEN
  REPEAT CONJ_TAC THENL
   [MAP_EVERY EXPAND_TAC ["V"; "W"] THEN
    REWRITE_TAC[EXTENSION; IN_UNION; IN_INTER; IN_DIFF; IN_ELIM_THM] THEN
    X_GEN_TAC `x:real^3` THEN ASM_CASES_TAC `(x:real^3) IN S` THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    EXPAND_TAC "V" THEN MATCH_MP_TAC CLOSED_IN_CLOSED_INTER THEN
    MATCH_MP_TAC CLOSED_INTER THEN CONJ_TAC THEN MATCH_MP_TAC CLOSED_LE THEN
    REWRITE_TAC[exu; clamp] THEN CONJ_TAC THEN LC_TAC;
    MATCH_MP_TAC CONTINUOUS_ON_EQ THEN
    EXISTS_TAC `\p:real^3. ee((&2 - p$2) / &4)` THEN CONJ_TAC THENL
     [EXPAND_TAC "V" THEN SIMP_TAC[IN_INTER; IN_ELIM_THM];
      MATCH_MP_TAC LC_EE THEN LC_TAC THEN CONV_TAC REAL_RAT_REDUCE_CONV];
    MATCH_MP_TAC CLOSED_IN_DIFF THEN REWRITE_TAC[CLOSED_IN_REFL] THEN
    REWRITE_TAC[OPEN_IN_CONTAINS_BALL] THEN CONJ_TAC THENL
     [EXPAND_TAC "W" THEN SET_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `x:real^3` THEN EXPAND_TAC "W" THEN EXPAND_TAC "S" THEN
    REPEAT(POP_ASSUM(K ALL_TAC)) THEN
    REWRITE_TAC[IN_INTER; IN_ELIM_THM] THEN STRIP_TAC THEN
    ASM_CASES_TAC `(x:real^3)$3 = exu(x$1)` THENL
     [MP_TAC(SPEC `x:real^3` LEMMA_5_7_A) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC o
                 CONJUNCT2 o CONJUNCT2) THEN
      EXISTS_TAC `min e (&2 - abs((x:real^3)$2))` THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[SUBSET; IN_INTER; IN_BALL; IN_ELIM_THM] THEN
      X_GEN_TAC `y:real^3` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `y:real^3`) THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[ISPECL [`y:real^3`; `x:real^3`] DIST_SYM] THEN
      MP_TAC(SPEC `(y:real^3)$1` EXU_BOUNDS) THEN
      MP_TAC(ISPECL [`x:real^3`; `y:real^3`] COMPONENT_DIST) THEN
      ASM_REAL_ARITH_TAC;
      EXISTS_TAC `min (&2 - abs((x:real^3)$2)) ((x$3 - exu(x$1)) / &2)` THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[SUBSET; IN_INTER; IN_BALL; IN_ELIM_THM] THEN
      X_GEN_TAC `y:real^3` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(SPECL [`(y:real^3)$1`; `(x:real^3)$1`] EXU_LIPSCHITZ) THEN
      MP_TAC(ISPECL [`x:real^3`; `y:real^3`] COMPONENT_DIST) THEN
      ASM_REAL_ARITH_TAC];
    MATCH_MP_TAC CONTINUOUS_ON_EQ THEN EXISTS_TAC `\p:real^3. Cx(&1)` THEN
    REWRITE_TAC[CONTINUOUS_ON_CONST] THEN
    EXPAND_TAC "W" THEN REWRITE_TAC[IN_DIFF; IN_INTER; IN_ELIM_THM] THEN
    X_GEN_TAC `x:real^3` THEN STRIP_TAC THEN COND_CASES_TAC THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN `(x:real^3)$2 = &2 \/ x$2 = -- &2` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[REAL_ARITH `abs x <= &2 /\ ~(abs x < &2)
                               ==> x = &2 \/ x = -- &2`];
      ALL_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN EE_INTEGER_TAC]);;

let EXTHETA_CORE_CONTINUOUS_T = prove
 (`(\p. if abs(p$1) <= &2 /\ --(p$3) >= exu(p$2)
        then ee((p$1 + &2) / &4) else Cx(&1))
   continuous_on (tnb exG exP exs INTER
                  {p | supnorm(vector[p$1; p$2]) <= &19})`,
  ABBREV_TAC `S = tnb exG exP exs INTER
                  {p:real^3 | supnorm(vector[p$1; p$2]) <= &19}` THEN
  ABBREV_TAC `V = S INTER ({p:real^3 | abs(p$1) <= &2} INTER
                           {p | exu(p$2) <= --(p$3)})` THEN
  ABBREV_TAC `W = S INTER {p:real^3 | abs(p$1) < &2 /\ exu(p$2) <= --(p$3)}`
  THEN
  REWRITE_TAC[real_ge] THEN
  MATCH_MP_TAC LEMMA_1_2_B THEN EXISTS_TAC `{V:real^3->bool, S DIFF W}` THEN
  REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY; FORALL_IN_INSERT; NOT_IN_EMPTY;
              UNIONS_INSERT; UNIONS_0; UNION_EMPTY] THEN
  REPEAT CONJ_TAC THENL
   [MAP_EVERY EXPAND_TAC ["V"; "W"] THEN
    REWRITE_TAC[EXTENSION; IN_UNION; IN_INTER; IN_DIFF; IN_ELIM_THM] THEN
    X_GEN_TAC `x:real^3` THEN ASM_CASES_TAC `(x:real^3) IN S` THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    EXPAND_TAC "V" THEN MATCH_MP_TAC CLOSED_IN_CLOSED_INTER THEN
    MATCH_MP_TAC CLOSED_INTER THEN CONJ_TAC THEN MATCH_MP_TAC CLOSED_LE THEN
    REWRITE_TAC[exu; clamp] THEN CONJ_TAC THEN LC_TAC;
    MATCH_MP_TAC CONTINUOUS_ON_EQ THEN
    EXISTS_TAC `\p:real^3. ee((p$1 + &2) / &4)` THEN CONJ_TAC THENL
     [EXPAND_TAC "V" THEN SIMP_TAC[IN_INTER; IN_ELIM_THM];
      MATCH_MP_TAC LC_EE THEN LC_TAC THEN CONV_TAC REAL_RAT_REDUCE_CONV];
    MATCH_MP_TAC CLOSED_IN_DIFF THEN REWRITE_TAC[CLOSED_IN_REFL] THEN
    REWRITE_TAC[OPEN_IN_CONTAINS_BALL] THEN CONJ_TAC THENL
     [EXPAND_TAC "W" THEN SET_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `x:real^3` THEN EXPAND_TAC "W" THEN EXPAND_TAC "S" THEN
    REPEAT(POP_ASSUM(K ALL_TAC)) THEN
    REWRITE_TAC[IN_INTER; IN_ELIM_THM] THEN STRIP_TAC THEN
    ASM_CASES_TAC `--((x:real^3)$3) = exu(x$2)` THENL
     [MP_TAC(SPEC `x:real^3` LEMMA_5_7_B) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC o
                 CONJUNCT2 o CONJUNCT2) THEN
      EXISTS_TAC `min e (&2 - abs((x:real^3)$1))` THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[SUBSET; IN_INTER; IN_BALL; IN_ELIM_THM] THEN
      X_GEN_TAC `y:real^3` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `y:real^3`) THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[ISPECL [`y:real^3`; `x:real^3`] DIST_SYM] THEN
      MP_TAC(SPEC `(y:real^3)$2` EXU_BOUNDS) THEN
      MP_TAC(ISPECL [`x:real^3`; `y:real^3`] COMPONENT_DIST) THEN
      ASM_REAL_ARITH_TAC;
      EXISTS_TAC `min (&2 - abs((x:real^3)$1)) ((--(x$3) - exu(x$2)) / &2)`
      THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[SUBSET; IN_INTER; IN_BALL; IN_ELIM_THM] THEN
      X_GEN_TAC `y:real^3` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(SPECL [`(y:real^3)$2`; `(x:real^3)$2`] EXU_LIPSCHITZ) THEN
      MP_TAC(ISPECL [`x:real^3`; `y:real^3`] COMPONENT_DIST) THEN
      ASM_REAL_ARITH_TAC];
    MATCH_MP_TAC CONTINUOUS_ON_EQ THEN EXISTS_TAC `\p:real^3. Cx(&1)` THEN
    REWRITE_TAC[CONTINUOUS_ON_CONST] THEN
    EXPAND_TAC "W" THEN REWRITE_TAC[IN_DIFF; IN_INTER; IN_ELIM_THM] THEN
    X_GEN_TAC `x:real^3` THEN STRIP_TAC THEN COND_CASES_TAC THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN `(x:real^3)$1 = &2 \/ x$1 = -- &2` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[REAL_ARITH `abs x <= &2 /\ ~(abs x < &2)
                               ==> x = &2 \/ x = -- &2`];
      ALL_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN EE_INTEGER_TAC]);;

let LEMMA_5_8_CONTINUOUS = prove
 (`!i. extheta i continuous_on tnb exG exP exs`,
  GEN_TAC THEN MATCH_MP_TAC LEMMA_1_2_B THEN
  EXISTS_TAC
   `{tnb exG exP exs INTER {p:real^3 | supnorm(vector[p$1; p$2]) <= &19},
     tnb exG exP exs INTER {p:real^3 | &19 <= supnorm(vector[p$1; p$2])}}` THEN
  REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY; FORALL_IN_INSERT; NOT_IN_EMPTY;
              UNIONS_INSERT; UNIONS_0; UNION_EMPTY] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_UNION; IN_INTER; IN_ELIM_THM] THEN
    MESON_TAC[REAL_LE_TOTAL];
    MATCH_MP_TAC CLOSED_IN_CLOSED_INTER THEN MATCH_MP_TAC CLOSED_LE THEN
    REWRITE_TAC[supnorm; VECTOR_2] THEN CONJ_TAC THEN LC_TAC;
    MATCH_MP_TAC CONTINUOUS_ON_EQ THEN BOOL_CASES_TAC `i:bool` THENL
     [EXISTS_TAC `\p:real^3. if abs(p$1) <= &2 /\ --(p$3) >= exu(p$2)
                             then ee((p$1 + &2) / &4) else Cx(&1)` THEN
      REWRITE_TAC[EXTHETA_CORE_CONTINUOUS_T];
      EXISTS_TAC `\p:real^3. if abs(p$2) <= &2 /\ p$3 >= exu(p$1)
                             then ee((&2 - p$2) / &4) else Cx(&1)` THEN
      REWRITE_TAC[EXTHETA_CORE_CONTINUOUS_F]] THEN
    SIMP_TAC[IN_INTER; IN_ELIM_THM; EXTHETA_CORE];
    MATCH_MP_TAC CLOSED_IN_CLOSED_INTER THEN MATCH_MP_TAC CLOSED_LE THEN
    REWRITE_TAC[supnorm; VECTOR_2] THEN CONJ_TAC THEN LC_TAC;
    MATCH_MP_TAC CONTINUOUS_ON_EQ THEN
    EXISTS_TAC
     `\p. commloop i (exomega (supnorm(vector[p$1; p$2]) - &19)
                              ((&20 / supnorm(vector[p$1; p$2])) %
                               vector[(p:real^3)$1; p$2]))` THEN
    REWRITE_TAC[EXTHETA_SHELL_CONTINUOUS] THEN
    REWRITE_TAC[IN_INTER; IN_ELIM_THM] THEN X_GEN_TAC `p:real^3` THEN
    STRIP_TAC THEN CONV_TAC SYM_CONV THEN
    ASM_CASES_TAC `supnorm(vector[(p:real^3)$1; p$2]) = &19` THENL
     [ASM_SIMP_TAC[LEMMA_5_6_C] THEN REWRITE_TAC[REAL_SUB_REFL];
      MATCH_MP_TAC EXTHETA_SHELL THEN ASM_REAL_ARITH_TAC]]);;

let LEMMA_5_8 = prove
 (`(!i. extheta i continuous_on tnb exG exP exs) /\
   (!p. p IN tnb exG exP exs ==> (extheta F p,extheta T p) IN wedge) /\
   (!i p. p IN tlo exL exC ==> extheta i p = commloop i (exa p)) /\
   (!i j p. p IN exD i DIFF exP i ==> extheta j p = Cx(&1)) /\
   (!i p. p IN IMAGE (exs i) (tlo exL exC)
          ==> extheta i p = exa(exsinv i p) /\ extheta (~i) p = Cx(&1)) /\
   (!i j k p. p IN IMAGE (exs i) (tdo exD exC j) ==> extheta k p = Cx(&1))`,
  REWRITE_TAC[LEMMA_5_8_CONTINUOUS; LEMMA_5_8_WEDGE; LEMMA_5_8_LO;
              LEMMA_5_8_D; LEMMA_5_8_SLO; LEMMA_5_8_SD]);;

(* ------------------------------------------------------------------------- *)
(* Definition 5.9: the first piece.  exAm m is A_m, exPhi is Phi.            *)
(* ------------------------------------------------------------------------- *)

let exk = new_definition
  `exk (q:real^2) v =
   if v <= &1 then let tau = v * (&30 - q$1) in
                   vector[q$1 + tau; q$2; -- &10 - tau]
   else if v <= &2 then let tau = (v - &1) * (&40 - q$1) in
                        vector[&30 + tau; q$2; q$1 - &40 + tau]
   else if v <= &3 then let tau = (v - &2) * (&40 - q$1) in
                        vector[&70 - q$1 - tau; q$2; tau]
   else let tau = (v - &3) * (&30 - q$1) in
        vector[&30 - tau; q$2; &40 - q$1 - tau]:real^3`;;

let exgA = new_definition
  `exgA (x:real^3) = exk (&20 % vector[x$1; x$2]) (&2 * x$3 + &2)`;;

let exA = new_definition
  `exA = IMAGE exgA stdA`;;

let exAm = new_definition
  `exAm m = {exk q v | q IN scaled (&20) sqj /\ &m - &1 <= v /\ v <= &m}`;;

let exPhi = new_definition
  `exPhi = {xz:real^2 | xz$1 > -- &20 /\ xz$1 + xz$2 > -- &30 /\
                        xz$1 - xz$2 < &90 /\ xz$1 + xz$2 < &90 /\
                        xz$1 - xz$2 > -- &30}`;;

let extheta0 = new_definition
  `extheta0 (p:real^3) =
   if abs(p$2) <= &20 /\ ~(vector[p$1; p$3] IN exPhi)
   then ee((&20 - p$2) / &40) else Cx(&1)`;;

let exgamma = new_definition
  `exgamma (w:complex) = (&35 / supnorm w) % vector[w$1; w$2; &0]:real^3`;;

(* ------------------------------------------------------------------------- *)
(* Lemma 5.10: the first piece.                                              *)
(* ------------------------------------------------------------------------- *)

let EXK_CASES = prove
 (`!q:real^2 v.
        abs(q$1) <= &20 /\ &0 <= v /\ v <= &4
        ==> (v <= &1 /\
             ?tau. v * (&30 - q$1) = tau /\ &0 <= tau /\ tau <= &30 - q$1 /\
                   (&0 < v ==> &0 < tau) /\ (v = &0 ==> tau = &0) /\
                   (v = &1 ==> tau = &30 - q$1) /\
                   tau / (&30 - q$1) = v /\
                   exk q v = vector[q$1 + tau; q$2; -- &10 - tau]) \/
            (&1 < v /\ v <= &2 /\
             ?tau. (v - &1) * (&40 - q$1) = tau /\ &0 < tau /\
                   tau <= &40 - q$1 /\ (v = &2 ==> tau = &40 - q$1) /\
                   &1 + tau / (&40 - q$1) = v /\
                   exk q v = vector[&30 + tau; q$2; q$1 - &40 + tau]) \/
            (&2 < v /\ v <= &3 /\
             ?tau. (v - &2) * (&40 - q$1) = tau /\ &0 < tau /\
                   tau <= &40 - q$1 /\ (v = &3 ==> tau = &40 - q$1) /\
                   &2 + tau / (&40 - q$1) = v /\
                   exk q v = vector[&70 - q$1 - tau; q$2; tau]) \/
            (&3 < v /\
             ?tau. (v - &3) * (&30 - q$1) = tau /\ &0 < tau /\
                   tau <= &30 - q$1 /\ (v = &4 ==> tau = &30 - q$1) /\
                   &3 + tau / (&30 - q$1) = v /\
                   exk q v = vector[&30 - tau; q$2; &40 - q$1 - tau])`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[exk] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  ASM_CASES_TAC `v <= &1` THENL
   [DISJ1_TAC THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `v * (&30 - (q:real^2)$1)`;
    ASM_CASES_TAC `v <= &2` THENL
     [DISJ2_TAC THEN DISJ1_TAC THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      EXISTS_TAC `(v - &1) * (&40 - (q:real^2)$1)`;
      ASM_CASES_TAC `v <= &3` THENL
       [DISJ2_TAC THEN DISJ2_TAC THEN DISJ1_TAC THEN ASM_REWRITE_TAC[] THEN
        CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
        EXISTS_TAC `(v - &2) * (&40 - (q:real^2)$1)`;
        DISJ2_TAC THEN DISJ2_TAC THEN DISJ2_TAC THEN ASM_REWRITE_TAC[] THEN
        CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
        EXISTS_TAC `(v - &3) * (&30 - (q:real^2)$1)`]]] THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN TRY DISCH_TAC THEN
  TRY(FIRST_X_ASSUM SUBST1_TAC THEN REAL_ARITH_TAC THEN NO_TAC) THEN
  TRY(MATCH_MP_TAC(REAL_FIELD `~(c = &0) ==> k + ((v - k) * c) / c = v`) THEN
      ASM_REAL_ARITH_TAC THEN NO_TAC) THEN
  TRY(MATCH_MP_TAC(REAL_FIELD `~(c = &0) ==> (v * c) / c = v`) THEN
      ASM_REAL_ARITH_TAC THEN NO_TAC) THEN
  TRY(MATCH_MP_TAC REAL_LT_MUL THEN ASM_REAL_ARITH_TAC THEN NO_TAC) THEN
  TRY(MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC THEN NO_TAC) THEN
  MATCH_MP_TAC(REAL_ARITH `&0 <= (&1 - a) * b ==> a * b <= b`) THEN
  MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC);;

let LEMMA_5_10_A = prove
 (`exAm 1 SUBSET {p | p$1 <= &30 /\ p$3 <= -- &10} /\
   exAm 2 SUBSET {p | p$1 >= &30 /\ p$3 <= &0} /\
   exAm 3 SUBSET {p | p$1 >= &30 /\ p$3 >= &0} /\
   exAm 4 SUBSET {p | p$1 <= &30 /\ p$3 >= &10} /\
   (!p. p IN exA ==> p$1 >= -- &20 /\ abs(p$2) <= &20)`,
  REWRITE_TAC[SUBSET; exAm; exA; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN REPEAT CONJ_TAC THEN
  REPEAT GEN_TAC THENL
   [ALL_TAC; ALL_TAC; ALL_TAC; ALL_TAC;
    REWRITE_TAC[stdA; IN_CROSS3; IN_REAL_INTERVAL; IN_SQ; VECTOR_2] THEN
    STRIP_TAC THEN REWRITE_TAC[exgA] THEN
    MP_TAC(ISPECL [`&20 % vector[(x:real^3)$1; x$2]:real^2`;
                   `&2 * (x:real^3)$3 + &2`] EXK_CASES) THEN
    REWRITE_TAC[VECTOR_MUL_COMPONENT; VECTOR_2] THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[VECTOR_3; VECTOR_MUL_COMPONENT;
                                   VECTOR_2] THEN
    ASM_REAL_ARITH_TAC] THEN
  REWRITE_TAC[IN_SCALED_20] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl)) THEN
  MP_TAC(ISPECL [`q:real^2`; `v:real`] EXK_CASES) THEN
  ANTS_TAC THEN TRY ASM_REAL_ARITH_TAC THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[VECTOR_3] THEN ASM_REAL_ARITH_TAC);;

let EXK_INJ = prove
 (`!q v q' v'. q IN scaled (&20) sqj /\ &0 <= v /\ v <= &4 /\
               q' IN scaled (&20) sqj /\ &0 <= v' /\ v' <= &4 /\
               exk q v = exk q' v'
               ==> q = q' /\ v = v'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_SCALED_20] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`q:real^2`; `v:real`] EXK_CASES) THEN
  MP_TAC(ISPECL [`q':real^2`; `v':real`] EXK_CASES) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th -> ANTS_TAC THENL [ASM_REAL_ARITH_TAC; MP_TAC th]) THEN
  SUBGOAL_THEN `-- &20 <= (q:real^2)$1 /\ q$1 <= &20 /\
                -- &20 <= (q':real^2)$1 /\ q'$1 <= &20`
  STRIP_ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    can (find_term ((=) `max`)) (concl th) ||
    can (find_term ((=) `real_le (&0)`)) (concl th) ||
    can (find_term (fun t -> t = `&4`)) (concl th)))) THEN
  REPEAT STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_imp o concl))) THEN
  UNDISCH_TAC `exk q v = exk q' v'` THEN
  ASM_REWRITE_TAC[CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3] THEN
  REWRITE_TAC[DIMINDEX_2; FORALL_2] THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    can (find_term ((=) `exk`)) (concl th)))) THEN
  (ASM_CASES_TAC `(q:real^2)$1 = (q':real^2)$1` THENL
    [ALL_TAC; ASM_REAL_ARITH_TAC]) THEN
  (ASM_CASES_TAC `tau:real = tau'` THENL
    [ALL_TAC; ASM_REAL_ARITH_TAC]) THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  FIRST_X_ASSUM(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[GSYM th]) THEN
                          REWRITE_TAC[GSYM th]) THEN
  ASM_REAL_ARITH_TAC);;

let EXK_PIECES = prove
 (`!q:real^2 v.
     (&0 <= v /\ v <= &1
      ==> exk q v = vector[q$1 + v * (&30 - q$1); q$2;
                           -- &10 - v * (&30 - q$1)]) /\
     (&1 <= v /\ v <= &2
      ==> exk q v = vector[&30 + (v - &1) * (&40 - q$1); q$2;
                           q$1 - &40 + (v - &1) * (&40 - q$1)]) /\
     (&2 <= v /\ v <= &3
      ==> exk q v = vector[&70 - q$1 - (v - &2) * (&40 - q$1); q$2;
                           (v - &2) * (&40 - q$1)]) /\
     (&3 <= v /\ v <= &4
      ==> exk q v = vector[&30 - (v - &3) * (&30 - q$1); q$2;
                           &40 - q$1 - (v - &3) * (&30 - q$1)])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[exk] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REPEAT CONJ_TAC THEN STRIP_TAC THEN
  REPEAT COND_CASES_TAC THEN REWRITE_TAC[] THEN
  TRY(ASM_REAL_ARITH_TAC THEN NO_TAC) THEN
  FIRST(map (fun k -> SUBGOAL_THEN (mk_eq(`v:real`,k)) SUBST1_TAC THENL
                       [ASM_REAL_ARITH_TAC; ALL_TAC])
            [`&1`; `&2`; `&3`]) THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3] THEN REAL_ARITH_TAC);;

let EXGA_CONTINUOUS = prove
 (`exgA continuous_on stdA`,
  MATCH_MP_TAC LEMMA_1_2_B THEN
  EXISTS_TAC
   `{stdA INTER {x:real^3 | x$3 <= -- &1 / &2},
     stdA INTER ({x:real^3 | -- &1 / &2 <= x$3} INTER {x | x$3 <= &0}),
     stdA INTER ({x:real^3 | &0 <= x$3} INTER {x | x$3 <= &1 / &2}),
     stdA INTER {x:real^3 | &1 / &2 <= x$3}}` THEN
  REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY; FORALL_IN_INSERT; NOT_IN_EMPTY;
              UNIONS_INSERT; UNIONS_0; UNION_EMPTY] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_UNION; IN_INTER; IN_ELIM_THM] THEN
    MESON_TAC[REAL_LE_TOTAL];
    ALL_TAC; ALL_TAC; ALL_TAC; ALL_TAC; ALL_TAC; ALL_TAC; ALL_TAC;
    ALL_TAC] THEN
  TRY(MATCH_MP_TAC CLOSED_IN_CLOSED_INTER THEN
      REPEAT(MATCH_MP_TAC CLOSED_INTER THEN CONJ_TAC) THEN
      REWRITE_TAC[CLOSED_HALFSPACE_COMPONENT_LE;
                  CLOSED_HALFSPACE_COMPONENT_GE; GSYM real_ge] THEN
      NO_TAC) THEN
  MATCH_MP_TAC CONTINUOUS_ON_EQ THEN
  W(fun (_,w) ->
    let s = rand(rand(snd(dest_exists w))) in
    let k = if can (find_term ((=) `-- &1 / &2`)) s then
              if can (find_term ((=) `&0`)) s then 1 else 0
            else if can (find_term ((=) `&0`)) s then 2 else 3 in
    let pc = el k (CONJUNCTS(SPECL [`&20 % vector[(x:real^3)$1; x$2]:real^2`;
                                    `&2 * (x:real^3)$3 + &2`] EXK_PIECES)) in
    EXISTS_TAC (mk_abs(`x:real^3`,rand(rand(concl pc))))) THEN
  (CONJ_TAC THENL
   [REWRITE_TAC[IN_INTER; IN_ELIM_THM; stdA; IN_CROSS3; IN_REAL_INTERVAL] THEN
    X_GEN_TAC `x:real^3` THEN STRIP_TAC THEN REWRITE_TAC[exgA] THEN
    CONV_TAC SYM_CONV THEN
    FIRST(map MATCH_MP_TAC (CONJUNCTS(SPECL
      [`&20 % vector[(x:real^3)$1; x$2]:real^2`; `&2 * (x:real^3)$3 + &2`]
      EXK_PIECES))) THEN
    ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC VEC3_CONTINUOUS THEN
    REWRITE_TAC[VECTOR_MUL_COMPONENT; VECTOR_2] THEN
    REPEAT CONJ_TAC THEN LC_TAC]));;

let IN_GAMV1 = prove
 (`!i x. x IN gamv [i] <=>
         vector[x$1; x$2] IN sqj /\ x$3 = (if i then &1 else -- &1)`,
  REWRITE_TAC[gamv; IMAGE_PMAP; phiw; ITLIST; IMAGE_I; IN_IMAGE_IOTA]);;

let IN_EXA = prove
 (`!p. p IN exA <=>
       ?q v. q IN scaled (&20) sqj /\ &0 <= v /\ v <= &4 /\ p = exk q v`,
  GEN_TAC THEN
  REWRITE_TAC[exA; IN_IMAGE; stdA; IN_CROSS3; IN_REAL_INTERVAL; exgA] THEN
  EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `x:real^3` STRIP_ASSUME_TAC) THEN
    MAP_EVERY EXISTS_TAC [`&20 % vector[(x:real^3)$1; x$2]:real^2`;
                          `&2 * (x:real^3)$3 + &2`] THEN
    ASM_SIMP_TAC[IN_SCALED; REAL_OF_NUM_EQ; ARITH_EQ; VECTOR_MUL_ASSOC] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN ASM_REWRITE_TAC[VECTOR_MUL_LID] THEN
    ASM_REAL_ARITH_TAC;
    REWRITE_TAC[IN_SCALED_20] THEN STRIP_TAC THEN
    EXISTS_TAC
     `vector[(q:real^2)$1 / &20; q$2 / &20; (v - &2) / &2]:real^3` THEN
    ASM_REWRITE_TAC[VECTOR_3; IN_SQ; VECTOR_2] THEN
    REPEAT CONJ_TAC THEN
    TRY(BINOP_TAC THEN
        REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_MUL_COMPONENT;
                    VECTOR_2]) THEN
    ASM_REAL_ARITH_TAC]);;

let LEMMA_5_10_B = prove
 (`(?g'. homeomorphism (stdA,exA) (exgA,g')) /\
   IMAGE exgA (gamv [F]) = exC F /\ IMAGE exgA (gamv [T]) = exC T /\
   exA INTER exG = exC F UNION exC T`,
  SUBGOAL_THEN `!i. IMAGE exgA (gamv [i]) = exC i` ASSUME_TAC THENL
   [GEN_TAC THEN
    REWRITE_TAC[EXTENSION; IN_IMAGE; IN_GAMV1; IN_EXG; IN_SQ; VECTOR_2] THEN
    X_GEN_TAC `p:real^3` THEN BOOL_CASES_TAC `i:bool` THEN REWRITE_TAC[] THEN
    EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `x:real^3` STRIP_ASSUME_TAC) THEN
      ASM_REWRITE_TAC[exgA] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
      SIMP_TAC[EXK_PIECES; REAL_LE_REFL; REAL_POS;
               REAL_ARITH `&3 <= &4`] THEN
      REWRITE_TAC[VECTOR_3; VECTOR_MUL_COMPONENT; VECTOR_2] THEN
      ASM_REAL_ARITH_TAC;
      STRIP_TAC THEN
      EXISTS_TAC `vector[(p:real^3)$1 / &20; p$2 / &20; &1]:real^3` THEN
      REWRITE_TAC[VECTOR_3; exgA] THEN
      CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
      CONV_TAC REAL_RAT_REDUCE_CONV THEN
      SIMP_TAC[EXK_PIECES; REAL_LE_REFL; REAL_POS;
               REAL_ARITH `&3 <= &4`] THEN
      REWRITE_TAC[CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3;
                  VECTOR_MUL_COMPONENT; VECTOR_2] THEN
      ASM_REAL_ARITH_TAC;
      DISCH_THEN(X_CHOOSE_THEN `x:real^3` STRIP_ASSUME_TAC) THEN
      ASM_REWRITE_TAC[exgA] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
      SIMP_TAC[EXK_PIECES; REAL_LE_REFL; REAL_POS;
               REAL_ARITH `&3 <= &4`] THEN
      REWRITE_TAC[VECTOR_3; VECTOR_MUL_COMPONENT; VECTOR_2] THEN
      ASM_REAL_ARITH_TAC;
      STRIP_TAC THEN
      EXISTS_TAC `vector[(p:real^3)$1 / &20; p$2 / &20; -- &1]:real^3` THEN
      REWRITE_TAC[VECTOR_3; exgA] THEN
      CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
      CONV_TAC REAL_RAT_REDUCE_CONV THEN
      SIMP_TAC[EXK_PIECES; REAL_LE_REFL; REAL_POS;
               REAL_ARITH `&3 <= &4`] THEN
      REWRITE_TAC[CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3;
                  VECTOR_MUL_COMPONENT; VECTOR_2] THEN
      ASM_REAL_ARITH_TAC];
    ASM_REWRITE_TAC[]] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[exA] THEN MATCH_MP_TAC LEMMA_1_2_A THEN
    REWRITE_TAC[COMPACT_STDA; EXGA_CONTINUOUS] THEN
    REWRITE_TAC[stdA; IN_CROSS3; IN_REAL_INTERVAL; exgA] THEN
    MAP_EVERY X_GEN_TAC [`x:real^3`; `y:real^3`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`&20 % vector[(x:real^3)$1; x$2]:real^2`;
                   `&2 * (x:real^3)$3 + &2`;
                   `&20 % vector[(y:real^3)$1; y$2]:real^2`;
                   `&2 * (y:real^3)$3 + &2`] EXK_INJ) THEN
    ASM_SIMP_TAC[IN_SCALED; REAL_OF_NUM_EQ; ARITH_EQ; VECTOR_MUL_ASSOC] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN ASM_REWRITE_TAC[VECTOR_MUL_LID] THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[CART_EQ; DIMINDEX_2; DIMINDEX_3; FORALL_2; FORALL_3;
                VECTOR_MUL_COMPONENT; VECTOR_2] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; IN_INTER; IN_EXA; IN_UNION] THEN
    X_GEN_TAC `p:real^3` THEN
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `q:real^2` (X_CHOOSE_THEN
      `v:real` STRIP_ASSUME_TAC)) MP_TAC) THEN
    ASM_REWRITE_TAC[IN_EXG] THEN
    UNDISCH_TAC `(q:real^2) IN scaled (&20) sqj` THEN
    REWRITE_TAC[IN_SCALED_20] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`q:real^2`; `v:real`] EXK_CASES) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[VECTOR_3] THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_imp o concl))) THEN
    ASM_REAL_ARITH_TAC;
    REWRITE_TAC[UNION_SUBSET; SUBSET_INTER] THEN REPEAT CONJ_TAC THEN
    TRY(REWRITE_TAC[SUBSET; IN_EXG] THEN REAL_ARITH_TAC THEN NO_TAC) THEN
    REWRITE_TAC[exA] THEN
    FIRST_ASSUM(fun th -> ONCE_REWRITE_TAC[GSYM th]) THEN
    MATCH_MP_TAC IMAGE_SUBSET THEN REWRITE_TAC[GAMV_IN_STDA]]);;

let OPEN_LT = prove
 (`!f g. (\x:real^N. lift(f x)) continuous_on (:real^N) /\
         (\x. lift(g x)) continuous_on (:real^N)
         ==> open {x | f x < g x}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `{x:real^N | f x < g x} =
                {x | (\x. lift(f x - g x)) x IN {y:real^1 | y$1 < &0}}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; GSYM drop; LIFT_DROP] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE_UNIV THEN
  REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_LT] THEN
  MP_TAC(ISPECL [`\x:real^N. lift(f x - g x)`; `(:real^N)`]
    CONTINUOUS_ON_EQ_CONTINUOUS_AT) THEN
  REWRITE_TAC[OPEN_UNIV; IN_UNIV] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC LC_SUB THEN ASM_REWRITE_TAC[]);;

let EXPHI_OPEN = prove
 (`open exPhi`,
  SUBGOAL_THEN
   `exPhi = {xz:real^2 | -- &20 < xz$1} INTER {xz | -- &30 < xz$1 + xz$2}
            INTER {xz | xz$1 - xz$2 < &90} INTER {xz | xz$1 + xz$2 < &90}
            INTER {xz | -- &30 < xz$1 - xz$2}`
  SUBST1_TAC THENL
   [REWRITE_TAC[exPhi; EXTENSION; IN_INTER; IN_ELIM_THM; real_gt];
    REPEAT(MATCH_MP_TAC OPEN_INTER THEN CONJ_TAC) THEN
    MATCH_MP_TAC OPEN_LT THEN CONJ_TAC THEN LC_TAC]);;

let FRONTIER_EXPHI = prove
 (`!xz. xz IN frontier exPhi
        ==> ~(xz IN exPhi) /\
            -- &20 <= xz$1 /\ -- &30 <= xz$1 + xz$2 /\ xz$1 - xz$2 <= &90 /\
            xz$1 + xz$2 <= &90 /\ -- &30 <= xz$1 - xz$2`,
  GEN_TAC THEN REWRITE_TAC[frontier; IN_DIFF] THEN
  SIMP_TAC[INTERIOR_OPEN; EXPHI_OPEN] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `closure exPhi SUBSET
    {xz:real^2 | -- &20 <= xz$1} INTER {xz | -- &30 <= xz$1 + xz$2}
    INTER {xz | xz$1 - xz$2 <= &90} INTER {xz | xz$1 + xz$2 <= &90}
    INTER {xz | -- &30 <= xz$1 - xz$2}`
  MP_TAC THENL
   [MATCH_MP_TAC CLOSURE_MINIMAL THEN CONJ_TAC THENL
     [REWRITE_TAC[exPhi; SUBSET; IN_INTER; IN_ELIM_THM] THEN REAL_ARITH_TAC;
      REPEAT(MATCH_MP_TAC CLOSED_INTER THEN CONJ_TAC) THEN
      MATCH_MP_TAC CLOSED_LE THEN CONJ_TAC THEN LC_TAC];
    REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM] THEN ASM_MESON_TAC[]]);;

let LEMMA_5_10_C = prove
 (`!x y z. abs y < &20 /\ vector[x; z] IN frontier exPhi
           ==> vector[x; y; z] IN exA \/
               x = -- &20 /\ vector[x; y; z] IN exL`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (MP_TAC o MATCH_MP FRONTIER_EXPHI)) THEN
  REWRITE_TAC[exPhi; IN_ELIM_THM; VECTOR_2; real_gt] THEN STRIP_TAC THEN
  REWRITE_TAC[IN_EXA; IN_EXG; VECTOR_3] THEN
  ASM_CASES_TAC `x = -- &20` THENL
   [DISJ2_TAC THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; DISJ1_TAC] THEN
  EXISTS_TAC `vector[-- &20; y]:real^2` THEN
  REWRITE_TAC[IN_SCALED_20; VECTOR_2] THEN
  SUBGOAL_THEN `max (abs (-- &20)) (abs y) = &20` (fun th -> REWRITE_TAC[th])
  THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `x + z = -- &30 \/ x - z = &90 \/ x + z = &90 \/ x - z = -- &30`
  STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC;
    EXISTS_TAC `(x + &20) / &50`;
    EXISTS_TAC `&1 + (x - &30) / &60`;
    EXISTS_TAC `&2 + z / &60`;
    EXISTS_TAC `&3 + (&30 - x) / &50`] THEN
  (CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC]) THEN
  (CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC]) THEN
  W(fun (_,w) -> let v = rand(rhs w) in
    FIRST(map (fun n ->
      MP_TAC(el n (CONJUNCTS(SPECL [`vector[-- &20; y]:real^2`; v]
                                     EXK_PIECES))) THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN SUBST1_TAC])
      [0; 1; 2; 3])) THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3; VECTOR_2] THEN
  ASM_REAL_ARITH_TAC);;

let DIST_PROJ13 = prove
 (`!x y:real^3. dist(vector[x$1; x$3]:real^2,vector[y$1; y$3]) <= dist(x,y)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[dist; NORM_LE; DOT_2; DOT_3; VECTOR_SUB_COMPONENT; VECTOR_2] THEN
  MP_TAC(SPEC `(x:real^3)$2 - (y:real^3)$2` REAL_LE_SQUARE) THEN
  REAL_ARITH_TAC);;

let CLOSED_PROJ13_NOTIN = prove
 (`!s:real^2->bool. open s ==> closed {p:real^3 | ~(vector[p$1; p$3] IN s)}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `{p:real^3 | ~(vector[p$1; p$3] IN s)} =
                {p | (\p. vector[p$1; p$3]:real^2) p IN (:real^2) DIFF s}`
  SUBST1_TAC THENL [REWRITE_TAC[IN_DIFF; IN_UNIV]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_CLOSED_PREIMAGE_UNIV THEN
  ASM_REWRITE_TAC[GSYM OPEN_CLOSED] THEN
  MP_TAC(ISPECL [`\p:real^3. vector[p$1; p$3]:real^2`; `(:real^3)`]
    CONTINUOUS_ON_EQ_CONTINUOUS_AT) THEN
  REWRITE_TAC[OPEN_UNIV; IN_UNIV] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ONCE_REWRITE_TAC[CONTINUOUS_ON_COMPONENTWISE_LIFT] THEN
  REWRITE_TAC[DIMINDEX_2; FORALL_2; VECTOR_2] THEN CONJ_TAC THEN LC_TAC);;

let INTERIOR_EXG = prove
 (`!p. p IN interior exG <=> abs(p$1) < &20 /\ abs(p$2) < &20 /\
                             abs(p$3) < &10`,
  REWRITE_TAC[EXG_INTERVAL; INTERIOR_CLOSED_INTERVAL; IN_INTERVAL;
              DIMINDEX_3; FORALL_3; VECTOR_3] THEN
  REAL_ARITH_TAC);;

let EXTHETA0_ONE = prove
 (`!p:real^3. abs(p$2) <= &20 /\ ~(abs(p$2) < &20)
       ==> ee((&20 - p$2) / &40) = Cx(&1)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(p:real^3)$2 = &20 \/ p$2 = -- &20` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN EE_INTEGER_TAC);;

let EXTHETA0_W_OPEN = prove
 (`open_in (subtopology euclidean ((:real^3) DIFF (exA UNION interior exG)))
           (((:real^3) DIFF (exA UNION interior exG)) INTER
            {p | abs(p$2) < &20 /\ ~(vector[p$1; p$3] IN exPhi)})`,
    REWRITE_TAC[OPEN_IN_CONTAINS_BALL] THEN CONJ_TAC THENL
     [SET_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `x:real^3` THEN
    REWRITE_TAC[IN_INTER; IN_DIFF; IN_UNION; IN_UNIV; IN_ELIM_THM;
                DE_MORGAN_THM] THEN
    STRIP_TAC THEN
    ASM_CASES_TAC `vector[(x:real^3)$1; x$3]:real^2 IN frontier exPhi` THENL
     [MP_TAC(SPECL [`(x:real^3)$1`; `(x:real^3)$2`; `(x:real^3)$3`]
        LEMMA_5_10_C) THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `vector[(x:real^3)$1; x$2; x$3] = x` SUBST1_TAC THENL
       [REWRITE_TAC[CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3]; ALL_TAC] THEN
      ASM_REWRITE_TAC[IN_EXG] THEN STRIP_TAC THEN
      SUBGOAL_THEN `abs((x:real^3)$3) < &10` ASSUME_TAC THENL
       [MATCH_MP_TAC(REAL_ARITH `abs z <= &10 /\ ~(z = &10) /\ ~(z = -- &10)
                                 ==> abs z < &10`) THEN
        ASM_REWRITE_TAC[] THEN
        MP_TAC(CONJUNCT2(CONJUNCT2(CONJUNCT2 LEMMA_5_10_B))) THEN
        REWRITE_TAC[EXTENSION; IN_INTER; IN_UNION] THEN
        DISCH_THEN(MP_TAC o SPEC `x:real^3`) THEN
        ASM_REWRITE_TAC[IN_EXG] THEN ASM_REAL_ARITH_TAC;
        ALL_TAC] THEN
      EXISTS_TAC `min (&1) (min (&20 - abs((x:real^3)$2)) (&10 - abs(x$3)))`
      THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[SUBSET; IN_INTER; IN_BALL; IN_DIFF; IN_UNION; IN_UNIV;
                  IN_ELIM_THM; INTERIOR_EXG; DE_MORGAN_THM] THEN
      X_GEN_TAC `y:real^3` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`x:real^3`; `y:real^3`] COMPONENT_DIST) THEN
      DISCH_TAC THEN
      REWRITE_TAC[exPhi; IN_ELIM_THM; VECTOR_2; real_gt] THEN
      REPEAT CONJ_TAC THEN
      ASM_REAL_ARITH_TAC;
      SUBGOAL_THEN `open((:real^2) DIFF closure exPhi)` MP_TAC THENL
       [REWRITE_TAC[GSYM closed; CLOSED_CLOSURE]; ALL_TAC] THEN
      REWRITE_TAC[OPEN_CONTAINS_BALL] THEN
      DISCH_THEN(MP_TAC o SPEC `vector[(x:real^3)$1; x$3]:real^2`) THEN
      ASM_REWRITE_TAC[IN_DIFF; IN_UNIV; CLOSURE_UNION_FRONTIER; IN_UNION] THEN
      DISCH_THEN(X_CHOOSE_THEN `e:real` (CONJUNCTS_THEN2 ASSUME_TAC
        (ASSUME_TAC o REWRITE_RULE[SUBSET]))) THEN
      EXISTS_TAC `min e (&20 - abs((x:real^3)$2))` THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[SUBSET; IN_INTER; IN_BALL; IN_DIFF; IN_UNION; IN_UNIV;
                  IN_ELIM_THM; DE_MORGAN_THM] THEN
      X_GEN_TAC `y:real^3` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`x:real^3`; `y:real^3`] COMPONENT_DIST) THEN
      DISCH_TAC THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `vector[(y:real^3)$1; y$3]:real^2`) THEN
      REWRITE_TAC[IN_BALL; IN_DIFF; IN_UNIV; CLOSURE_UNION_FRONTIER;
                  IN_UNION] THEN
      ANTS_TAC THENL [ALL_TAC; MESON_TAC[]] THEN
      MP_TAC(ISPECL [`x:real^3`; `y:real^3`] DIST_PROJ13) THEN
      ASM_REAL_ARITH_TAC]);;

let LEMMA_5_10_D = prove
 (`extheta0 continuous_on ((:real^3) DIFF (exA UNION interior exG)) /\
   (!p. p IN tlo exL exC ==> extheta0 p = exa p) /\
   (!p. p IN tdo exD exC F UNION tdo exD exC T ==> extheta0 p = Cx(&1))`,
  REPEAT CONJ_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[tlo; IN_DIFF; IN_UNION; IN_EXG; extheta0; exa; exPhi;
                IN_ELIM_THM; VECTOR_2; real_gt] THEN
    GEN_TAC THEN STRIP_TAC THEN
    ASM_CASES_TAC `(p:real^3)$1 = -- &20` THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THENL
     [COND_CASES_TAC THEN REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
      COND_CASES_TAC THEN REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC];
    REWRITE_TAC[tdo; IN_DIFF; IN_UNION; IN_EXG; extheta0; exPhi;
                IN_ELIM_THM; VECTOR_2; real_gt] THEN
    GEN_TAC THEN STRIP_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
    ASM_REAL_ARITH_TAC] THEN
  ABBREV_TAC `X = (:real^3) DIFF (exA UNION interior exG)` THEN
  ABBREV_TAC `V = X INTER ({p:real^3 | abs(p$2) <= &20} INTER
                           {p | ~(vector[p$1; p$3] IN exPhi)})` THEN
  ABBREV_TAC `W = X INTER {p:real^3 | abs(p$2) < &20 /\
                                      ~(vector[p$1; p$3] IN exPhi)}` THEN
  MATCH_MP_TAC LEMMA_1_2_B THEN EXISTS_TAC `{V:real^3->bool, X DIFF W}` THEN
  REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY; FORALL_IN_INSERT; NOT_IN_EMPTY;
              UNIONS_INSERT; UNIONS_0; UNION_EMPTY] THEN
  REPEAT CONJ_TAC THENL
   [MAP_EVERY EXPAND_TAC ["V"; "W"] THEN
    REWRITE_TAC[EXTENSION; IN_UNION; IN_INTER; IN_DIFF; IN_ELIM_THM] THEN
    X_GEN_TAC `x:real^3` THEN ASM_CASES_TAC `(x:real^3) IN X` THEN
    ASM_CASES_TAC `vector[(x:real^3)$1; x$3]:real^2 IN exPhi` THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    EXPAND_TAC "V" THEN MATCH_MP_TAC CLOSED_IN_CLOSED_INTER THEN
    MATCH_MP_TAC CLOSED_INTER THEN
    SIMP_TAC[CLOSED_PROJ13_NOTIN; EXPHI_OPEN] THEN
    MATCH_MP_TAC CLOSED_LE THEN CONJ_TAC THEN LC_TAC;
    MATCH_MP_TAC CONTINUOUS_ON_EQ THEN
    EXISTS_TAC `\p:real^3. ee((&20 - p$2) / &40)` THEN CONJ_TAC THENL
     [EXPAND_TAC "V" THEN SIMP_TAC[IN_INTER; IN_ELIM_THM; extheta0];
      MATCH_MP_TAC LC_EE THEN LC_TAC THEN CONV_TAC REAL_RAT_REDUCE_CONV];
    MATCH_MP_TAC CLOSED_IN_DIFF THEN REWRITE_TAC[CLOSED_IN_REFL] THEN
    MAP_EVERY EXPAND_TAC ["W"; "X"] THEN REWRITE_TAC[EXTHETA0_W_OPEN];
    MATCH_MP_TAC CONTINUOUS_ON_EQ THEN EXISTS_TAC `\p:real^3. Cx(&1)` THEN
    REWRITE_TAC[CONTINUOUS_ON_CONST] THEN
    EXPAND_TAC "W" THEN REWRITE_TAC[IN_DIFF; IN_INTER; IN_ELIM_THM] THEN
    X_GEN_TAC `x:real^3` THEN STRIP_TAC THEN REWRITE_TAC[extheta0] THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC EXTHETA0_ONE THEN ASM_MESON_TAC[]]);;

let EE_COMPONENTS = prove
 (`!t. (ee t)$1 = cos(&2 * pi * t) /\ (ee t)$2 = sin(&2 * pi * t)`,
  REWRITE_TAC[GSYM RE_DEF; GSYM IM_DEF; ee; RE_CEXP; IM_CEXP; RE_MUL_II;
              IM_MUL_II; RE_CX; IM_CX; REAL_NEG_0; REAL_EXP_0; REAL_MUL_LID]);;

let GAMMA_TRIG = prove
 (`!t. &0 <= t /\ t <= &1
       ==> (&3 / &8 <= t /\ t <= &5 / &8
            ==> cos(&2 * pi * t) + abs(sin(&2 * pi * t)) <= &0) /\
           (~(&3 / &8 <= t /\ t <= &5 / &8)
            ==> &0 < cos(&2 * pi * t) + abs(sin(&2 * pi * t)))`,
  GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `k = sin(pi / &4)` THEN
  SUBGOAL_THEN `&0 < k /\ cos(pi / &4) = k` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "k" THEN CONJ_TAC THENL
     [MATCH_MP_TAC SIN_POS_PI THEN MP_TAC PI_POS THEN REAL_ARITH_TAC;
      REWRITE_TAC[SIN_COS] THEN AP_TERM_TAC THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  ABBREV_TAC `th = &2 * pi * t` THEN
  SUBGOAL_THEN `sin(th + pi / &4) = k * (sin th + cos th) /\
                cos(th + pi / &4) = k * (cos th - sin th)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SIN_ADD; COS_ADD] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `!x. (&0 < k * x <=> &0 < x) /\ (k * x <= &0 <=> x <= &0)`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(SPECL [`&0`; `x:real`; `k:real`] REAL_LT_LMUL_EQ) THEN
    MP_TAC(SPECL [`x:real`; `&0`; `k:real`] REAL_LE_LMUL_EQ) THEN
    ASM_REWRITE_TAC[REAL_MUL_RZERO] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC PI_POS THEN DISCH_TAC THEN CONJ_TAC THEN STRIP_TAC THENL
   [SUBGOAL_THEN `sin(th + pi / &4) <= &0 /\ cos(th + pi / &4) <= &0`
    MP_TAC THENL
     [MP_TAC(SPEC `(th + pi / &4) - pi` SIN_PERIODIC_PI) THEN
      MP_TAC(SPEC `(th + pi / &4) - pi` COS_PERIODIC_PI) THEN
      REWRITE_TAC[REAL_SUB_ADD] THEN
      REPEAT(DISCH_THEN SUBST1_TAC) THEN
      REWRITE_TAC[REAL_ARITH `--x <= &0 <=> &0 <= x`] THEN CONJ_TAC THENL
       [MATCH_MP_TAC SIN_POS_PI_LE; MATCH_MP_TAC COS_POS_PI_LE] THEN
      EXPAND_TAC "th" THEN
      FIRST_X_ASSUM(K ALL_TAC o
        check (fun x -> rand(concl x) = `th:real`)) THEN
      MP_TAC(SPECL [`&3 / &8`; `t:real`; `pi`] REAL_LE_RMUL) THEN
      MP_TAC(SPECL [`t:real`; `&5 / &8`; `pi`] REAL_LE_RMUL) THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN REAL_ARITH_TAC;
      ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC];
    ASM_CASES_TAC `t < &3 / &8` THENL
     [SUBGOAL_THEN `&0 < sin(th + pi / &4)` MP_TAC THENL
       [MATCH_MP_TAC SIN_POS_PI THEN EXPAND_TAC "th" THEN
      FIRST_X_ASSUM(K ALL_TAC o
        check (fun x -> rand(concl x) = `th:real`)) THEN
        MP_TAC(SPECL [`&0`; `t:real`; `pi`] REAL_LE_RMUL) THEN
        MP_TAC(SPECL [`t:real`; `&3 / &8`; `pi`] REAL_LT_RMUL) THEN
        ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN REAL_ARITH_TAC;
        ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC];
      SUBGOAL_THEN `&0 < cos(th + pi / &4)` MP_TAC THENL
       [MP_TAC(SPEC `(th + pi / &4) - &2 * pi` COS_PERIODIC) THEN
        REWRITE_TAC[REAL_SUB_ADD] THEN
        DISCH_THEN SUBST1_TAC THEN
        MATCH_MP_TAC COS_POS_PI THEN EXPAND_TAC "th" THEN
      FIRST_X_ASSUM(K ALL_TAC o
        check (fun x -> rand(concl x) = `th:real`)) THEN
        MP_TAC(SPECL [`&5 / &8`; `t:real`; `pi`] REAL_LT_RMUL) THEN
        MP_TAC(SPECL [`t:real`; `&1`; `pi`] REAL_LE_RMUL) THEN
        ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN ASM_REAL_ARITH_TAC;
        ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC]]]);;

let TAN_38_58 = prove
 (`tan(&2 * pi * &3 / &8) = -- &1 /\ tan(&2 * pi * &5 / &8) = &1`,
  REWRITE_TAC[REAL_ARITH `&2 * pi * &3 / &8 = --(pi / &4) + pi /\
                          &2 * pi * &5 / &8 = pi / &4 + pi`] THEN
  REWRITE_TAC[TAN_PERIODIC_PI; TAN_NEG; TAN_PI4]);;

let COS_GAMMA_NZ = prove
 (`!s. &3 / &8 <= s /\ s <= &5 / &8 ==> ~(cos(&2 * pi * s) = &0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `s:real` GAMMA_TRIG) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC `&2 * pi * s` SIN_CIRCLE) THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN
  REWRITE_TAC[REAL_ADD_RID; REAL_ADD_LID;
              REAL_ARITH `abs x <= &0 <=> x = &0`] THEN
  DISCH_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN POP_ASSUM MP_TAC THEN
  CONV_TAC REAL_RAT_REDUCE_CONV);;

let RC_TAC =
  REPEAT(FIRST
   [MATCH_ACCEPT_TAC REAL_CONTINUOUS_ON_CONST;
    MATCH_ACCEPT_TAC REAL_CONTINUOUS_ON_ID;
    MATCH_MP_TAC REAL_CONTINUOUS_ON_MAX THEN CONJ_TAC;
    MATCH_MP_TAC REAL_CONTINUOUS_ON_MIN THEN CONJ_TAC;
    MATCH_MP_TAC REAL_CONTINUOUS_ON_ADD THEN CONJ_TAC;
    MATCH_MP_TAC REAL_CONTINUOUS_ON_LMUL]);;

(* The map f of the proof of (e) is continuous. *)

let EXF_CONTINUOUS = prove
 (`(\t. if t <= &3 / &8 then &0 else if t >= &5 / &8 then &1
        else clamp ((&20 + &35 * tan(&2 * pi * t)) / &40) (&0) (&1))
   real_continuous_on real_interval[&0,&1]`,
  MATCH_MP_TAC REAL_CONTINUOUS_ON_EQ THEN
  EXISTS_TAC `(\y. max (&0) (min (&1) (inv(&40) * (&20 + &35 * y)))) o
              tan o (\s. (&2 * pi) * s) o
              (\t. max (&3 / &8) (min (&5 / &8) t))` THEN
  CONJ_TAC THENL
   [X_GEN_TAC `t:real` THEN REWRITE_TAC[IN_REAL_INTERVAL; o_THM] THEN
    STRIP_TAC THEN REWRITE_TAC[GSYM REAL_MUL_ASSOC; clamp] THEN
    ASM_CASES_TAC `t <= &3 / &8` THENL
     [ASM_SIMP_TAC[REAL_ARITH `t <= &3 / &8 ==> max (&3 / &8) (min (&5 / &8) t)
                                                = &3 / &8`] THEN
      REWRITE_TAC[TAN_38_58] THEN CONV_TAC REAL_RAT_REDUCE_CONV;
      ALL_TAC] THEN
    ASM_CASES_TAC `t >= &5 / &8` THENL
     [ASM_SIMP_TAC[REAL_ARITH `t >= &5 / &8 ==> max (&3 / &8) (min (&5 / &8) t)
                                                = &5 / &8`] THEN
      REWRITE_TAC[TAN_38_58] THEN CONV_TAC REAL_RAT_REDUCE_CONV;
      ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_ARITH `~(t <= &3 / &8) /\ ~(t >= &5 / &8)
                             ==> max (&3 / &8) (min (&5 / &8) t) = t`] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
   [ALL_TAC; RC_TAC] THEN
  MATCH_MP_TAC REAL_CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THEN RC_TAC;
    MATCH_MP_TAC REAL_CONTINUOUS_ON_TAN THEN
    REWRITE_TAC[FORALL_IN_IMAGE; IN_REAL_INTERVAL; o_THM] THEN
    X_GEN_TAC `x:real` THEN STRIP_TAC THEN
    REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN
    MATCH_MP_TAC COS_GAMMA_NZ THEN ASM_REAL_ARITH_TAC]);;

let EXA_Z0 = prove
 (`!p. p IN exA /\ p$3 = &0 ==> &50 <= p$1`,
  GEN_TAC THEN REWRITE_TAC[IN_EXA; IN_SCALED_20] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `q:real^2` (X_CHOOSE_THEN
    `v:real` STRIP_ASSUME_TAC)) MP_TAC) THEN
  MP_TAC(ISPECL [`q:real^2`; `v:real`] EXK_CASES) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[VECTOR_3] THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_imp o concl))) THEN
  ASM_REAL_ARITH_TAC);;

let EXGAMMA_FACTS = prove
 (`!w. w IN circle
       ==> &0 < supnorm w /\
           exgamma w = vector[(&35 / supnorm w) * w$1;
                              (&35 / supnorm w) * w$2; &0] /\
           max (abs((&35 / supnorm w) * w$1))
               (abs((&35 / supnorm w) * w$2)) = &35`,
  GEN_TAC THEN REWRITE_TAC[DEFINITION_1_1_C; IN_ELIM_THM] THEN DISCH_TAC THEN
  MATCH_MP_TAC(TAUT `a /\ (a ==> b /\ c) ==> a /\ b /\ c`) THEN CONJ_TAC THENL
   [MP_TAC(SPEC `w:complex` COMPLEX_NORM_LE_RE_IM) THEN
    ASM_REWRITE_TAC[supnorm; RE_DEF; IM_DEF] THEN REAL_ARITH_TAC;
    DISCH_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[exgamma; CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3;
                VECTOR_MUL_COMPONENT] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &35 / supnorm w` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_ABS_MUL; REAL_ARITH `&0 < c ==> abs c = c`;
               MAX_LMUL_POS; REAL_LT_IMP_LE] THEN
  REWRITE_TAC[GSYM supnorm] THEN
  UNDISCH_TAC `&0 < supnorm w` THEN CONV_TAC REAL_FIELD);;

let EE_1 = prove
 (`ee(&1) = Cx(&1)`,
  MATCH_MP_TAC EE_INTEGER THEN REWRITE_TAC[INTEGER_CLOSED]);;

(* About 20 s. *)

let EXGAMMA_EE = prove
 (`!t. &0 <= t /\ t <= &1
       ==> extheta0(exgamma(ee t)) =
           ee(if t <= &3 / &8 then &0 else if t >= &5 / &8 then &1
              else clamp ((&20 + &35 * tan(&2 * pi * t)) / &40) (&0) (&1))`,
  GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `ee t` EXGAMMA_FACTS) THEN REWRITE_TAC[EE_IN_CIRCLE] THEN
  REWRITE_TAC[supnorm; EE_COMPONENTS] THEN
  ABBREV_TAC `c = cos(&2 * pi * t)` THEN
  ABBREV_TAC `s = sin(&2 * pi * t)` THEN
  ABBREV_TAC `m = max (abs c) (abs s)` THEN
  ABBREV_TAC `X = &35 / m * c` THEN ABBREV_TAC `Y = &35 / m * s` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
  REWRITE_TAC[extheta0; VECTOR_3; exPhi; IN_ELIM_THM; VECTOR_2; real_gt] THEN
  MP_TAC(SPEC `t:real` GAMMA_TRIG) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  ASM_CASES_TAC `&3 / &8 <= t /\ t <= &5 / &8` THENL
   [UNDISCH_TAC `&3 / &8 <= t /\ t <= &5 / &8 ==> c + abs s <= &0` THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `~(c = &0)` ASSUME_TAC THENL
     [DISCH_TAC THEN MP_TAC(SPEC `&2 * pi * t` SIN_CIRCLE) THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `s = &0` SUBST1_TAC THENL
       [ASM_REAL_ARITH_TAC; CONV_TAC REAL_RAT_REDUCE_CONV];
      ALL_TAC] THEN
    SUBGOAL_THEN `m = --c` ASSUME_TAC THENL
     [EXPAND_TAC "m" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `X = -- &35 /\ tan(&2 * pi * t) = --Y / &35`
    STRIP_ASSUME_TAC THENL
     [MAP_EVERY EXPAND_TAC ["X"; "Y"] THEN
      REWRITE_TAC[tan; ASSUME `cos(&2 * pi * t) = c`;
                  ASSUME `sin(&2 * pi * t) = s`; ASSUME `m = --c`] THEN
      UNDISCH_TAC `~(c = &0)` THEN CONV_TAC REAL_FIELD;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `t <= &3 / &8 ==> Y = &35` ASSUME_TAC THENL
     [DISCH_TAC THEN SUBGOAL_THEN `t = &3 / &8` SUBST_ALL_TAC THENL
       [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      UNDISCH_TAC `tan(&2 * pi * &3 / &8) = --Y / &35` THEN
      REWRITE_TAC[TAN_38_58] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `t >= &5 / &8 ==> Y = -- &35` ASSUME_TAC THENL
     [DISCH_TAC THEN SUBGOAL_THEN `t = &5 / &8` SUBST_ALL_TAC THENL
       [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      UNDISCH_TAC `tan(&2 * pi * &5 / &8) = --Y / &35` THEN
      REWRITE_TAC[TAN_38_58] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      can (find_term ((=) `real_max`)) (concl th) ||
      can (find_term ((=) `c + abs s`)) (concl th)))) THEN
    REWRITE_TAC[clamp] THEN
    REPEAT COND_CASES_TAC THEN REWRITE_TAC[EE_0; EE_1] THEN
    TRY(ASM_REAL_ARITH_TAC THEN NO_TAC) THEN
    TRY(MATCH_MP_TAC EE_INTEGER THEN REWRITE_TAC[INTEGER_CLOSED] THEN NO_TAC)
    THEN ASM_CASES_TAC `Y <= -- &20` THEN ASM_CASES_TAC `&20 <= Y` THEN
    TRY(ASM_REAL_ARITH_TAC THEN NO_TAC) THEN
    W(fun (_,w) ->
      let c = find_term (fun t -> is_comb t && is_comb(rator t) &&
                rator(rator t) = `real_max`) w in
      FIRST (map (fun r -> SUBGOAL_THEN (mk_eq(c,r)) SUBST1_TAC THENL
                   [ASM_REAL_ARITH_TAC; ALL_TAC])
                 [`(&20 + &35 * --Y / &35) / &40`; `&0`; `&1`])) THEN
    EE_INTEGER_TAC;
    SUBGOAL_THEN `-- &35 < X` ASSUME_TAC THENL
     [EXPAND_TAC "X" THEN
      SUBGOAL_THEN `&35 / m * --m = -- &35` (SUBST1_TAC o SYM) THENL
       [UNDISCH_TAC `&0 < m` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LT_LMUL THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC;
        UNDISCH_TAC `~(&3 / &8 <= t /\ t <= &5 / &8) ==> &0 < c + abs s` THEN
        ASM_REWRITE_TAC[] THEN EXPAND_TAC "m" THEN REAL_ARITH_TAC];
      ALL_TAC] THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      can (find_term ((=) `c + abs s`)) (concl th) ||
      can (find_term ((=) `m:real`)) (concl th)))) THEN
    COND_CASES_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REPEAT COND_CASES_TAC THEN REWRITE_TAC[EE_0; EE_1] THEN
    TRY(MATCH_MP_TAC EE_INTEGER THEN REWRITE_TAC[INTEGER_CLOSED] THEN NO_TAC)
    THEN ASM_REAL_ARITH_TAC]);;

let LEMMA_5_10_E = prove
 (`loop_in ((:real^3) DIFF (exA UNION exG)) exgamma /\
   ~nullhomotopic_in circle (extheta0 o exgamma) /\
   ~(IMAGE exgamma circle INTER outside(exA UNION exG) = {})`,
  SUBGOAL_THEN `!p:real^3. p$1 < -- &20 ==> ~(p IN exA UNION exG)`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[IN_UNION; IN_EXG] THEN
    STRIP_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o MATCH_MP
        (funpow 4 CONJUNCT2 LEMMA_5_10_A)) THEN ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[loop_in] THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_ON_EQ THEN
      EXISTS_TAC `\w:complex. vector[(&35 / supnorm w) * w$1;
                                     (&35 / supnorm w) * w$2; &0]:real^3` THEN
      SIMP_TAC[EXGAMMA_FACTS] THEN MATCH_MP_TAC VEC3_CONTINUOUS THEN
      REWRITE_TAC[supnorm] THEN REPEAT CONJ_TAC THEN LC_TAC THEN
      X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
      MP_TAC(SPEC `w:complex` EXGAMMA_FACTS) THEN
      ASM_REWRITE_TAC[supnorm] THEN REAL_ARITH_TAC;
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_DIFF; IN_UNIV] THEN
      X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
      MP_TAC(SPEC `w:complex` EXGAMMA_FACTS) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
      REWRITE_TAC[IN_UNION; IN_EXG; VECTOR_3; DE_MORGAN_THM] THEN
      CONJ_TAC THENL
       [DISCH_TAC THEN
        MP_TAC(SPEC `vector[&35 / supnorm w * (w:complex)$1;
                            &35 / supnorm w * w$2; &0]:real^3` EXA_Z0) THEN
        ASM_REWRITE_TAC[VECTOR_3] THEN ASM_REAL_ARITH_TAC;
        ASM_REAL_ARITH_TAC]];
    MATCH_MP_TAC LEMMA_1_5 THEN
    EXISTS_TAC `\t. if t <= &3 / &8 then &0 else if t >= &5 / &8 then &1
                    else clamp ((&20 + &35 * tan(&2 * pi * t)) / &40)
                               (&0) (&1)` THEN
    REWRITE_TAC[EXF_CONTINUOUS; o_THM; IN_REAL_INTERVAL] THEN
    SIMP_TAC[EXGAMMA_EE] THEN CONV_TAC REAL_RAT_REDUCE_CONV;
    REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_INTER; IN_IMAGE] THEN
    EXISTS_TAC `exgamma(--Cx(&1))` THEN
    SUBGOAL_THEN `--Cx(&1) IN circle` ASSUME_TAC THENL
     [REWRITE_TAC[DEFINITION_1_1_C; IN_ELIM_THM; NORM_NEG; COMPLEX_NORM_CX;
                  REAL_ABS_NUM];
      ALL_TAC] THEN
    CONJ_TAC THENL [EXISTS_TAC `--Cx(&1)` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(SPEC `--Cx(&1)` EXGAMMA_FACTS) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT1 o CONJUNCT2) THEN
    REWRITE_TAC[supnorm; GSYM RE_DEF; GSYM IM_DEF; RE_NEG; IM_NEG; RE_CX;
                IM_CX] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN
    ABBREV_TAC `R = {p:real^3 | p$1 <= -- &35} INTER
                    ({p | p$2 <= &0} INTER {p | p$2 >= &0}) INTER
                    ({p | p$3 <= &0} INTER {p | p$3 >= &0})` THEN
    SUBGOAL_THEN `!p:real^3. p IN R <=> p$1 <= -- &35 /\ p$2 = &0 /\ p$3 = &0`
    ASSUME_TAC THENL
     [EXPAND_TAC "R" THEN REWRITE_TAC[IN_INTER; IN_ELIM_THM] THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[outside; IN_ELIM_THM] THEN CONJ_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[VECTOR_3] THEN
      CONV_TAC REAL_RAT_REDUCE_CONV;
      ALL_TAC] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `bounded(R:real^3->bool)` MP_TAC THENL
     [MATCH_MP_TAC BOUNDED_SUBSET THEN
      EXISTS_TAC `connected_component ((:real^3) DIFF (exA UNION exG))
                    (vector[-- &35; &0; &0])` THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CONNECTED_COMPONENT_MAXIMAL THEN
      ASM_REWRITE_TAC[VECTOR_3] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC CONVEX_CONNECTED THEN EXPAND_TAC "R" THEN
        REPEAT(MATCH_MP_TAC CONVEX_INTER THEN CONJ_TAC) THEN
        REWRITE_TAC[CONVEX_HALFSPACE_COMPONENT_LE;
                    CONVEX_HALFSPACE_COMPONENT_GE];
        ASM_REWRITE_TAC[SUBSET; IN_DIFF; IN_UNIV] THEN
        GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
        ASM_REAL_ARITH_TAC];
      ASM_REWRITE_TAC[bounded; NOT_EXISTS_THM] THEN X_GEN_TAC `a:real` THEN
      DISCH_THEN(MP_TAC o SPEC `vector[-- &36 - abs a; &0; &0]:real^3`) THEN
      REWRITE_TAC[VECTOR_3] THEN
      MP_TAC(ISPECL [`vector[-- &36 - abs a; &0; &0]:real^3`; `1`]
        COMPONENT_LE_NORM) THEN
      REWRITE_TAC[DIMINDEX_3; ARITH; VECTOR_3] THEN REAL_ARITH_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* Theorem 5.11: the template.                                               *)
(* ------------------------------------------------------------------------- *)

let THEOREM_5_11 = prove
 (`template exG exL exD exC exP exA exs exsinv exa extheta extheta0 exgamma`,
  REWRITE_TAC[template] THEN
  MP_TAC LEMMA_5_2_A THEN STRIP_TAC THEN
  MP_TAC LEMMA_5_4_D THEN STRIP_TAC THEN
  MP_TAC LEMMA_5_8 THEN STRIP_TAC THEN
  MP_TAC LEMMA_5_10_B THEN STRIP_TAC THEN
  MP_TAC LEMMA_5_10_D THEN STRIP_TAC THEN
  MP_TAC LEMMA_5_10_E THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[CONJUNCT2 LEMMA_5_4_C] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; exa] THEN GEN_TAC THEN
    COND_CASES_TAC THEN REWRITE_TAC[EE_IN_CIRCLE; ONE_IN_CIRCLE];
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; extheta0] THEN GEN_TAC THEN
    COND_CASES_TAC THEN REWRITE_TAC[EE_IN_CIRCLE; ONE_IN_CIRCLE];
    TRY GEN_TAC THEN EXISTS_TAC `&1 / &10` THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV;
    ASM_MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Theorem 5.12: Alexander's horned sphere.                                  *)
(* ------------------------------------------------------------------------- *)

let horned = new_definition
  `horned =
   closure(exA UNION
           UNIONS {IMAGE (sw exs w) (exP F) UNION IMAGE (sw exs w) (exP T) |
                   w IN (:bool list)})`;;

let THEOREM_5_12 = prove
 (`horned = sysphere exA (genP exs exP) /\
   horned homeomorphic sphere(vec 0:real^3,&1) /\
   ~simply_connected(outside horned) /\
   ~(?h h'. homeomorphism ((:real^3),(:real^3)) (h,h') /\
            IMAGE h horned = sphere(vec 0,&1))`,
  MP_TAC(MATCH_MP THEOREM_4_3 THEOREM_5_11) THEN DISCH_TAC THEN
  SUBGOAL_THEN `horned = sysphere exA (genP exs exP)` ASSUME_TAC THENL
   [REWRITE_TAC[horned; sysphere; sysS] THEN AP_TERM_TAC THEN
    AP_TERM_TAC THEN GEN_REWRITE_TAC I [EXTENSION] THEN
    REWRITE_TAC[IN_UNIONS; IN_ELIM_THM] THEN
    X_GEN_TAC `x:real^3` THEN REWRITE_TAC[IN_UNIV] THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `X:real^3->bool` (CONJUNCTS_THEN2
       (X_CHOOSE_TAC `w:bool list`) MP_TAC)) THEN
      ASM_REWRITE_TAC[IN_UNION] THEN STRIP_TAC THENL
       [EXISTS_TAC `genP exs exP (APPEND w [F])`;
        EXISTS_TAC `genP exs exP (APPEND w [T])`] THEN
      (CONJ_TAC THENL
        [W(fun (_,w) -> EXISTS_TAC (rand(lhs(rand(snd(dest_exists w)))))) THEN
         REWRITE_TAC[APPEND_EQ_NIL; NOT_CONS_NIL];
         ASM_REWRITE_TAC[genP; BUTLAST_APPEND1]]);
      DISCH_THEN(X_CHOOSE_THEN `X:real^3->bool` (CONJUNCTS_THEN2
       (X_CHOOSE_THEN `v:bool list` STRIP_ASSUME_TAC) MP_TAC)) THEN
      ASM_REWRITE_TAC[genP] THEN DISCH_TAC THEN
      EXISTS_TAC `IMAGE (sw exs (BUTLAST v)) (exP F) UNION
                  IMAGE (sw exs (BUTLAST v)) (exP T)` THEN
      CONJ_TAC THENL [MESON_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[IN_UNION] THEN
      UNDISCH_TAC `x IN IMAGE (sw exs (BUTLAST v)) (exP (LAST v))` THEN
      BOOL_CASES_TAC `LAST(v:bool list)` THEN SIMP_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o REWRITE_RULE[hooked]) THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM(X_CHOOSE_THEN `gA:real^3->real^3` (X_CHOOSE_TAC
     `g:bool list->real^2->real^3`) o MATCH_MP LEMMA_2_3) THEN
    MP_TAC(ISPECL [`exA`; `genP exs exP`; `genC exs exC`; `genG exs exG`;
                   `gA:real^3->real^3`; `g:bool list->real^2->real^3`]
      THEOREM_2_6) THEN
    ASM_SIMP_TAC[];
    MP_TAC(ISPECL [`exA`; `genP exs exP`; `genC exs exC`; `genG exs exG`;
                   `genL exs exL`; `genD exs exD`; `gena exsinv exa`;
                   `gentheta exsinv extheta`; `extheta0`; `exgamma`]
      THEOREM_3_11) THEN
    ASM_REWRITE_TAC[genG; SW_CLAUSES; IMAGE_I; LEMMA_5_10_E];
    FIRST_ASSUM(MATCH_ACCEPT_TAC o MATCH_MP THEOREM_3_12)]);;

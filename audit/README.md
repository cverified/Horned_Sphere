# Audit of the final theorem

A formal proof is only as good as its statement. The files here test whether `THEOREM_5_12` says what it should.
They build on the development; load them with `loadt "audit/make.ml";;`, or with `loadt "audit/check.ml";;` to
also print the results. Both are run from the repository root.

`audit/horned_audit.ml` proves the five theorems below, all without hypotheses, and defines the functions of the
check that the example is explicit. `audit/check.ml` compares each theorem with its statement, written out in
that file.

## The theorem in the notions of the library

    WILD_SPHERE_EXISTS
    |- ?S:real^3->bool.
           S homeomorphic sphere(vec 0,&1) /\
           ~simply_connected(outside S) /\
           ~(?h h'. homeomorphism ((:real^3),(:real^3)) (h,h') /\
                    IMAGE h S = sphere(vec 0,&1))

No constant of the development occurs in it: `homeomorphic`, `sphere`, `simply_connected`, `outside` and
`homeomorphism` are those of HOL Light's Multivariate library. So the existence of a wild sphere in R^3 can be
read off without reading any definition of the development. It is `THEOREM_5_12` with `horned` for `S`.

`WILD_EMBEDDING_EXISTS` is the same in the form of the textbooks, for an embedding instead of a set. An
embedding `f` of the 2-sphere in R^3 is tame if some homeomorphism `h` of R^3 onto itself has `h(f(x)) = x` on the
sphere, and wild otherwise; the theorem gives a continuous injective `f` on the unit sphere that is wild, and
for which the unbounded component of the complement of its image is not simply connected.

## Sanity theorems

- `ROUND_SPHERE_TAME`: the round sphere has neither of the two negative properties. The outside of
  `sphere(vec 0,&1)` is simply connected, and a homeomorphism of R^3 onto itself, the identity, takes the sphere
  onto the sphere. So neither property holds for every sphere in R^3, as it would if, for instance, `outside` or
  `simply_connected` did not mean what they should.
- `HORNED_OUTSIDE_PATH_CONNECTED`: the outside of `horned` is nonempty and path connected. The library's
  `simply_connected` asks that any two loops be homotopic as loops, so it fails for a set that is not path
  connected, and it holds for the empty set. This theorem shows that neither is the reason that the outside of
  `horned` is not simply connected.
- `HORNED_OUTSIDE_LOOP`: the outside of `horned` has a loop that is not null-homotopic with its base point fixed:
  its fundamental group is not trivial.

## The example is explicit

The blueprint asks (in its introduction and Section 6.2) that every definition of Sections 4 and 5 be an
explicit term over the notions of the library: no choice operator, and nothing specified from an existence
theorem. `audit/check.ml` checks
this with HOL Light's own list of definitions. It follows the definitions of the development from the statement
of a theorem down to the constants of the library, and checks that none of them contains the choice operator
`@`. A constant defined by a specification, as a recursive definition is, would be caught too, because
`new_specification` defines it with `@`.

- `THEOREM_5_11` (the explicit template) depends on 50 definitions of the development, and `THEOREM_5_12` on
  24; none of them uses the choice operator.
- Sections 4 and 5 make 44 definitions (from `tlo`, the first one in `src/s4-templates.ml`, on). With the
  definitions of Sections 1 to 3 that they use, these are 65 definitions, and none of them uses the choice
  operator.
- `horned` itself depends on 21: `horned exA exgA exk exP exrho exprongp exprongm explate exs scaled sw stdA cross3
  emb cuff pants phi sqj sqo sq`. These are the definitions to read to see which set the theorem is about.
- Of the 101 definitions of the development, 4 use the choice operator: `branch` (the branch of a point of the
  Cantor set, Lemma 1.16(a)) and `paramF` (the parametrization F, Definition 2.4) are made with `@`, and `wall`
  (the maps h^n_v, Definition 3.6) and `kap` (the maps kappa^n_v, Definition 3.8) are recursive definitions. All
  four belong to the theory of arbitrary systems in Sections 1 to 3, where the blueprint allows choice.

## Output

`loadt "audit/check.ml";;` ends with

    WILD_SPHERE_EXISTS            hypotheses 0  conclusion as stated: true
    WILD_EMBEDDING_EXISTS         hypotheses 0  conclusion as stated: true
    ROUND_SPHERE_TAME             hypotheses 0  conclusion as stated: true
    HORNED_OUTSIDE_PATH_CONNECTED hypotheses 0  conclusion as stated: true
    HORNED_OUTSIDE_LOOP           hypotheses 0  conclusion as stated: true
    THEOREM_5_11 depends on 50 definitions of the development, none with the choice operator: true
    THEOREM_5_12 depends on 24 definitions of the development, none with the choice operator: true
    Sections 4 and 5 make 44 definitions; with those they depend on, 65, none with the choice operator: true
    horned depends on 21 definitions of the development: horned exA exgA exk exP exrho exprongp exprongm explate exs scaled sw stdA cross3 emb cuff pants phi sqj sqo sq
    DEFINITIONS 101, with the choice operator: kap wall paramF branch
    AXIOMS_COUNT 3
    AXIOM exists f. ONE_ONE f /\ ~ONTO f
    AXIOM forall P x. P x ==> P ((@) P)
    AXIOM forall t. (\x. t x) = t
    HORNED_SPHERE_AUDIT_CHECK_DONE

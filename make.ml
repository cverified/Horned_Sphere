(* ========================================================================= *)
(* Horned_Sphere: Alexander's horned sphere in HOL Light.                    *)
(*                                                                           *)
(* Start HOL Light in the root directory of this repository, then            *)
(*   loadt "make.ml";;      (loads the development)                          *)
(*   loadt "check.ml";;     (loads it and prints the main results)           *)
(* See README.md.                                                            *)
(* ========================================================================= *)

(* Prerequisite from the HOL Light library: Multivariate up to moretop.ml.  *)

needs "Multivariate/moretop.ml";;

(* The development: one file for each section of the blueprint               *)
(* doc/blueprint.pdf, in dependency order.  Each file also loads the one     *)
(* before it with needs, so this list only makes the order explicit.         *)

needs "src/s1-standard.ml";;
needs "src/s2-systems.ml";;
needs "src/s3-hooked.ml";;
needs "src/s4-templates.ml";;
needs "src/s5-example.ml";;

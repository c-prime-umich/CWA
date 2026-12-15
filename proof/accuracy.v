Require Import VST.floyd.functional_base.
From vcfloat Require Import FPStdCompCert FPStdLib.
From VSTlib Require spec_math.
From mathcomp Require Import boot algebra all_classical all_analysis order reals.  
Import numFieldNormedType.Exports.
From mathcomp.algebra Require Import arithmetic_tactic ring_tactic field_tactic.
From mathcomp.zify Require Import ssrZ zify.
Import measurable_realfun MeasurableRopen.
Import Order.TTheory GRing.Theory Num.Theory GRing.
From mathcomp Require Import Rstruct.
Require LAProof.accuracy_proofs.export.
Module F := LAProof.accuracy_proofs.mv_mathcomp.F.

Require Import CWA.float_lemmas CWA.model.

(** Now we undo all the settings that mathcomp has modified *)
Unset Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Set Bullet Behavior "Strict Subproofs".

Module Interpolate.

Import Rmodel.
Open Scope R_scope.
Open Scope order_scope.
Open Scope ring_scope.


Definition lipschitz (f: R -> R) (lo hi: R) (K: R) := 
  forall x y : R, (lo <= x <= hi) -> (lo <= y <= hi)%R ->  (`|f x - f y| <= K * `|x - y|).

Definition array_diffbound [n: nat] (y: 'rV[R]_n.+1) (b: R) := 
  forall i: 'I_n, `| y ord0 (inord i) - y ord0 (inord (i+1)) |  <= b.



Definition Rminmax (lo hi x: R) := if (x < lo) then lo else if (x>hi) then hi else x.

Lemma Rminmax_lem lo hi x : lo <= hi -> lo <= Rminmax lo hi x <= hi.
Proof.
intros.
rewrite /Rminmax.
destruct (x<lo) eqn:?H; try lra.
destruct (hi<x) eqn:?H; try lra.
Qed.

Definition extend_interpolate_array [n: nat]  (y: 'rV[R]_n.+1) (x: R) : R :=
  let a := Rminmax 0 n%:R x in
  Rmodel.interpolate_array y a (Rminmax_lem 0 n%:R x (@ler0n _ _)).

Lemma interpolate_array1: 
 forall n (y: 'rV[R]_n.+1) (a: R)
    (H:  0 <= a <= n%:R)
    (H1: leq (S (Z.to_nat (Z.add (Raux.Zfloor a) 1))) (S n) = true),
  Rmodel.interpolate_array y a H = 
    (((Rfloor a + 1) - a) * y ord0 (Ordinal (interpolate_array_aux n (Raux.Zfloor a))) +
     (a - Rfloor a) * y ord0 (Ordinal H1))%R.
Admitted.

Lemma interpolate_array2: 
 forall n (y: 'rV[R]_n.+1) (a: R)
    (H: 0 <= a <= n%:R)
    (H1: leq (S (Z.to_nat (Z.add (Raux.Zfloor a) 1))) (S n) = false),
  Rmodel.interpolate_array y a H = 
     y ord0 (Ordinal (interpolate_array_aux n (Raux.Zfloor a))).
Admitted.

Lemma interpolate_array_lipschitz: forall [n: nat]
  (v: 'rV[R]_n.+1)
  (b: R)   (Hbound: array_diffbound v (b * n%:R)),
   lipschitz (extend_interpolate_array v) 0 n%:R b.
Proof.
(** TODO:  Need to do induction on the nat difference between Zfloor x and Zfloor y *)
intros.
intros x y Hx Hy.
red in Hbound.
unfold extend_interpolate_array.
set Ux := Rminmax_lem _ _ x _. clearbody Ux.
set Uy := Rminmax_lem _ _ y _. clearbody Uy.
set u := Rminmax _ _ _.
assert (u = x) by (rewrite /u /Rminmax; destruct (x<_) eqn:?H; try lra; destruct (_ < x) eqn:?H; try lra).
set u' := Rminmax _ _ _.
assert (u' = y) by (rewrite /u' /Rminmax; destruct (y<_) eqn:?H; try lra; destruct (_ < y) eqn:?H; try lra).
change (Rminmax _ _ _) with u in Ux.
change (Rminmax _ _ _) with u' in Uy.
revert Ux Uy.
clearbody u.
clearbody u'.
subst u u'.
intros.
clear Hx Hy.
destruct (leq (S (Z.to_nat (Z.add (Raux.Zfloor x) 1))) (S n)) eqn:H1;
destruct (leq (S (Z.to_nat (Z.add (Raux.Zfloor y) 1))) (S n)) eqn:H2.
-
rewrite ?interpolate_array1; auto.

admit.
-
rewrite interpolate_array1; auto.
rewrite interpolate_array2; auto.
admit.
-
rewrite interpolate_array2; auto.
rewrite interpolate_array1; auto.
admit.
-
rewrite ?interpolate_array2; auto.
Abort.

End Interpolate.

Section S.

Import Reals.

Definition BOUNDfr : R := 1e5.
Definition BOUNDn: R := 1e4.
Definition BOUNDx: R := 1e6.
Variable n Nfr : nat.
Variable Hfr: 1 < Z.of_nat Nfr.+1 <= Int.max_signed.
Variable Hn: Z.of_nat n.+1 <= Int.max_signed.
Variable Bn: (INR n <= BOUNDn)%R.
Variable Bfr: (INR Nfr <= BOUNDfr)%R.
Variable f: 'rV[ftype Tdouble]_n.+1.
Variable k: 'I_Nfr.+1.
Variable Bf: forall i, (Rabs (FT2R (f i ord0)) <= BOUNDx)%R.
Let δ := @common.default_rel Tdouble.
Let η := @common.default_abs Tdouble.
Let bound := δ. (* FIXME *)


Definition a_hat :=  BMULT (BDIV (Zconst _ (Z.of_nat k)) (Zconst _ (Z.of_nat Nfr))) (Zconst Tdouble (Z.of_nat n)).
Definition a :=  ((INR k / INR Nfr)*(INR n))%R.
(*
Definition a_err :=  (δ+η). (* FIXME *)

Lemma a_accuracy: (Rabs (FT2R a_hat - a) <= a_err)%R.
Admitted.


Lemma interpolate_accuracy: 
 (Rabs (FT2R (Fmodel.interpolate Hfr Hn f k) - Rmodel.interpolate f k) <= bound)%R.
*)

End S.

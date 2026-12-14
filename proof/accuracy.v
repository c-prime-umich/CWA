Require Import VST.floyd.functional_base.
From vcfloat Require Import FPStdCompCert FPStdLib.
From VSTlib Require spec_math.
From mathcomp Require Import ssreflect ssrbool ssrfun eqtype ssrnat seq choice.
From mathcomp Require Import fintype finfun bigop finset fingroup perm order.
From mathcomp Require Import div ssralg countalg finalg zmodp matrix.
From mathcomp.zify Require Import ssrZ zify.
From mathcomp Require Import Rstruct.

Require LAProof.accuracy_proofs.export.
Module F := LAProof.accuracy_proofs.mv_mathcomp.F.

Require Import CWA.float_lemmas CWA.model.

(** Now we undo all the settings that mathcomp has modified *)
Unset Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Set Bullet Behavior "Strict Subproofs".

Locate interpolate.

About Rmodel.interpolate.

(*
Fmodel.interpolate :
forall [n Nfr : nat],
1 < Z.of_nat Nfr.+1 <= Int.max_signed ->
Z.of_nat n.+1 <= Int.max_signed -> 'rV_n.+1 -> 'I_Nfr.+1 -> ftype Tdouble

Rmodel.interpolate :
forall [n Nfr : nat], 'rV_n.+1 -> 'I_Nfr.+1 -> Rdefinitions.RbaseSymbolsImpl.R
*)


Module Interpolate.
Section INTERPOLATE.
Import Reals.

Definition lipschitz (f: R -> R) (lo hi: R) (K: R) := 
  forall x y : R, (lo <= x <= hi)%R -> (lo <= y <= hi)%R ->  (Rabs (f x - f y) <= K * Rabs (x - y))%R.

Definition array_diffbound [n: nat] (y: 'rV[R]_n.+1) (b: R) := 
  forall i: 'I_n, (Rabs (y ord0 (inord i) - y ord0 (inord (i+1))) <= b)%R.

Lemma Rminmax: forall (lo hi x: R), (lo <= hi)%R -> (lo <= Rmin (Rmax x lo) hi <= hi)%R.
Proof.
intros.
split.
apply Rmin_glb; auto.
apply Rmax_r.
apply Rmin_r.
Qed.

Lemma Rle_0_IZR_nat: forall n, (0 <= IZR (Z.of_nat n))%R.
Proof.
intros.
apply IZR_le. lia.
Qed.

Definition extend_interpolate_array [n: nat]  (y: 'rV[R]_n.+1) (x: R) : R :=
  let a := Rmin (Rmax x 0) (IZR (Z.of_nat n)) in
  Rmodel.interpolate_array y a (Rminmax 0 (IZR (Z.of_nat n)) x (Rle_0_IZR_nat _)).


Lemma interpolate_array1: 
 forall n (y: 'rV[R]_n.+1) (a: R)
    (H:( 0 <= a <= IZR (Z.of_nat n))%R)
    (H1: leq (S (Z.to_nat (Z.add (Raux.Zfloor a) 1))) (S n) = true),
  Rmodel.interpolate_array y a H = 
    ((IZR (Raux.Zfloor a + 1) - a) * y ord0 (Ordinal (interpolate_array_aux n (Raux.Zfloor a))) +
     (a - IZR (Raux.Zfloor a)) * y ord0 (Ordinal H1))%R.
Admitted.

Lemma interpolate_array2: 
 forall n (y: 'rV[R]_n.+1) (a: R)
    (H:( 0 <= a <= IZR (Z.of_nat n))%R)
    (H1: leq (S (Z.to_nat (Z.add (Raux.Zfloor a) 1))) (S n) = false),
  Rmodel.interpolate_array y a H = 
     y ord0 (Ordinal (interpolate_array_aux n (Raux.Zfloor a))).
Admitted.

Lemma interpolate_array_lipschitz: forall [n: nat]
  (v: 'rV[R]_n.+1)
  (b: R)   (Hbound: array_diffbound v (b * IZR (Z.of_nat n))),
   lipschitz (extend_interpolate_array v) 0 (IZR (Z.of_nat n)) b.
Proof.
(** TODO:  Need to do induction on the nat difference between Zfloor x and Zfloor y *)
intros.
intros x y Hx Hy.
red in Hbound.
unfold extend_interpolate_array.
set Ux := Rminmax _ _ x _. clearbody Ux.
set Uy := Rminmax _ _ y _. clearbody Uy.
set u := Rmin _ _.
assert (u = x) by (clear - Hx; subst u; destruct Hx; rewrite ?Rmax_left ?Rmin_left; auto).
set u' := Rmin _ _.
assert (u' = y) by (clear - Hy; subst u'; destruct Hy; rewrite ?Rmax_left ?Rmin_left; auto).
fold u in Ux.
fold u' in Uy.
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


End INTERPOLATE.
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

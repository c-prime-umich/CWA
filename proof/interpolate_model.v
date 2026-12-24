Require Import VST.floyd.functional_base.
From mathcomp Require Import boot algebra all_classical all_analysis order reals.  
Import numFieldNormedType.Exports.
From mathcomp.algebra Require Import arithmetic_tactic ring_tactic field_tactic.
From mathcomp.zify Require Import ssrZ zify.
Import measurable_realfun MeasurableRopen.
Import Order.TTheory GRing.Theory Num.Theory GRing.
From mathcomp Require Import Rstruct.
Require LAProof.accuracy_proofs.export.

From VSTlib Require spec_math.
From vcfloat Require Import FPStdCompCert FPStdLib.


Module F := LAProof.accuracy_proofs.mv_mathcomp.F.

Require Import CWA.float_lemmas.

(** Now we undo all the settings that mathcomp has modified *)
Unset Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Set Bullet Behavior "Strict Subproofs".

Lemma interpolate_array_aux (n: nat) (j: Z): 
   is_true (leq (S (minn (Z.to_nat j) n)) (n.+1)).
Proof. lia. Qed.

Module Fmodel.

Import Reals.

Definition interpolate_array [n: nat] (Hn: Z.of_nat (n.+1) < Int.max_signed)  (f: 'I_n.+1 -> ftype Tdouble) 
      (a: ftype Tdouble) (FINa: Binary.is_finite a)
: ftype Tdouble :=
  let j := Binary.Btrunc _ _ (BFLOOR a) in
  let j' := @Ordinal n.+1 (minn (Z.to_nat j) n) (interpolate_array_aux n j) in
  (if  (Z.to_nat (j + 1) < n.+1)%nat as b return (leq (S (Z.to_nat (j + 1))) n.+1 = b -> ftype Tdouble)
   then fun H0 :  (Z.to_nat (j + 1) < n.+1)%nat = true => 
     let j1' := @Ordinal n.+1 (Z.to_nat (j+1)) H0 in
        ((Zconst _ (j+1) - a) * f j' + (a-Zconst _ j) * f j1')%F64
   else fun=> f j') erefl.

Lemma interpolate_aux : forall [n Nfr : nat]
  (Hfr : 1 < Z.of_nat Nfr.+1 <= Int.max_signed)
  (Hn : Z.of_nat n.+1 < Int.max_signed)
  (k : 'I_Nfr.+1),
 let a :=  (Zconst Tdouble (Z.of_nat k) / Zconst Tdouble (Z.of_nat Nfr) *  Zconst Tdouble (Z.of_nat n))%F64 in
    Binary.is_finite a.
Proof.
intros.
destruct (interpolate_range Hfr (Z.lt_le_incl _ _ Hn) k) as [? [? ?]]; auto.
Qed.

Definition interpolate [n Nfr: nat] (Hfr: 1 < Z.of_nat (Nfr.+1)<=Int.max_signed) (Hn: Z.of_nat (n.+1) < Int.max_signed) 
    (f: 'I_n.+1 -> ftype Tdouble) (k: 'I_Nfr.+1) : ftype Tdouble :=
  let a := BMULT (BDIV (Zconst _ (Z.of_nat k)) (Zconst _ (Z.of_nat Nfr))) (Zconst Tdouble (Z.of_nat n)) in
   interpolate_array Hn f a (interpolate_aux Hfr Hn k).

End Fmodel.

Module Rmodel.
Open Scope R_scope.
Open Scope order_scope.
Open Scope ring_scope.

Definition  R : numDomainType := RbaseSymbolsImpl_R__canonical__reals_Real.


Notation "x <= y <= z :> T" := ((x : T) <= (y : T) <= (z : T)) (only parsing) : ring_scope.

Definition interpolate_array[n: nat]  (f: 'I_n.+1->R) (a: R)  :=
  let j := Zfloor a in
  let j' := @Ordinal n.+1 (minn (Z.to_nat j) n) (interpolate_array_aux n j) in
  let j1' := @Ordinal n.+1 (minn (Z.to_nat (j+1)) n) (interpolate_array_aux n (j+1)) in
        ((Z.to_nat(j+1))%:R - a) * f j' + (a-(Z.to_nat j)%:R) * f j1'.

Definition int2nat (i: int) : nat :=
 match i with
 | Posz n => n
 | Negz _ => O
 end.

Lemma interpolate_array_aux_alt :
  forall (n : nat) (j : nat), is_true (minn j n < n.+1)%N.
Proof. lia. Qed.

Definition interpolate_array_alt[n: nat]  (f: 'I_n.+1->R) (a: R)  :=
  let j := Num.floor a in
  let j' := @Ordinal n.+1 (minn (int2nat j) n) (interpolate_array_aux_alt _ _) in
  let j1' := @Ordinal n.+1 (minn (int2nat (j+1)) n) (interpolate_array_aux_alt _ _) in
        ((int2nat(j+1))%:R - a) * f j' + (a-(int2nat j)%:R) * f j1'.

Lemma IZR_intmul: forall n, Rdefinitions.IZR (Z_of_int n) = n%:~R.
Proof.
intros.
rewrite /intmul; destruct n; simpl.
- rewrite -RIneq.INR_IZR_INZ INRE //.
- rewrite RIneq.opp_IZR RealsE.
  f_equal. rewrite -RIneq.INR_IZR_INZ INRE. lra.
Qed.

Lemma Zfloor_eq: forall x, Zfloor x = Z_of_int (Num.floor x).
Proof.
intros.
apply Zfloor_imp.
split.
-
pose proof (floor_le x).
apply /RleP.
rewrite -RealsE in H.
set n := Num.floor x in H|-*. clearbody n.
rewrite IZR_intmul. rewrite RealsE in H. auto.
-
pose proof (floorD1_gt x).
apply /RltP.
set n := Num.floor x in H|-*. clearbody n.
rewrite RIneq.plus_IZR.
rewrite IZR_intmul. rewrite ?RealsE.
lra.
Qed.

Lemma Zfloor_Numfloor: forall (a:R),
  (Z.to_nat (Zfloor a)) = int2nat (Num.floor a).
Proof.
move => a.
rewrite Zfloor_eq.
set u := Num.floor a. clearbody u.
unfold Z_of_int.
destruct u; simpl.
apply Nat2Z.id.
rewrite addn1 //.
Qed.

Lemma interpolate_array_eq: interpolate_array = interpolate_array_alt.
Proof.
extensionality n y a.
rewrite /interpolate_array /interpolate_array_alt.
f_equal; f_equal; f_equal; try apply ord_inj; simpl; rewrite ?Zfloor_Numfloor ?Zfloor_eq //.
-
f_equal.
set u := Num.floor a. clearbody u. destruct u; simpl; try lia.
destruct n0; auto.
set u := add _ _. hnf  in u. subst u; cbv match.
set u := Z.to_nat _. assert (u = 0) by lia. clearbody u. subst u. reflexivity.
-
f_equal.
set u := Num.floor a. clearbody u. destruct u; simpl; try lia.
destruct n0; auto.
set u := add _ _. hnf  in u. subst u; cbv match.
set u := Z.to_nat _. assert (u = 0) by lia. clearbody u. subst u. reflexivity.
Qed.

Definition interpolate [n Nfr: nat] (Hfr: (0 < Nfr)%nat)
         (f: 'I_n.+1->R) (k: 'I_Nfr.+1) : R :=
    interpolate_array f ((k%:R / Nfr%:R)*n%:R).

End Rmodel.

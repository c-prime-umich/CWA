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

Section REALS.
Import Reals.

Lemma interpolate_range: forall [Nfr Nbg: nat]
    (H0: 1 < Z.of_nat (S Nfr) <= Int.max_signed)
    (H1: Z.of_nat (S Nbg) <= Int.max_signed)
   (k: 'I_Nfr.+1),
  let j := BMULT (BDIV (Zconst Tdouble (Z.of_nat k)) (Zconst Tdouble (Z.of_nat Nfr))) (Zconst Tdouble (Z.of_nat Nbg)) in
  Binary.is_finite j = true /\   (0 <= j <= Zconst Tdouble (Z.of_nat Nbg))%F64.
Proof.
intros * [H2 ?] ? ?.
unfold Zconst.
rewrite (proof_irr (Pos2Z.is_pos (fprecp Tdouble)) (fprec_lt_femax Tdouble)).
unfold BMULT, BDIV, BINOP.
set (nan := FPCore.div_nan _ _ _); clearbody nan.
set (nan' := FPCore.mult_nan _ _ _); clearbody nan'.
set (k' := BofZ _ _ _ _ (Z.of_nat k)).
set (Nfr' := BofZ _ _ _ _ (Z.of_nat Nfr)).
set (Nbg' := BofZ _ _ _ _ _).
set (prec := fprec Tdouble) in *.
set (emax := femax Tdouble) in *.
set (F1 := fprec_gt_0 Tdouble) in *.
set (F2 := fprec_lt_femax Tdouble) in *.
destruct (BofZ_exact prec emax F1 F2 (Z.of_nat Nfr)) as [EQfr [FINfr SIGNfr]];
  [ simpl; unfold Z.pow_pos; simpl; rep_lia | ].
destruct (BofZ_exact prec emax F1 F2 (Z.of_nat k)) as [EQk [FINk SIGNk]];
  [pose proof ltn_ord k; simpl; unfold Z.pow_pos; simpl; rep_lia | ].
destruct (BofZ_exact prec emax F1 F2 (Z.of_nat Nbg)) as [EQbg [FINbg SIGNbg]];
  [simpl; unfold Z.pow_pos; simpl; rep_lia | ].
change (BofZ _ _ _ _ (Z.of_nat k)) with k' in EQk, FINk, SIGNk.
change (BofZ _ _ _ _ (Z.of_nat Nfr)) with Nfr' in EQfr, FINfr, SIGNfr.
change (BofZ _ _ _ _ (Z.of_nat Nbg)) with Nbg' in EQbg, FINbg, SIGNbg.
set (y := Binary.Bmult _ _ _ _ _ _ _ _).
assert (Binary.is_finite y = true /\ (0 <= Binary.B2R _ _ y <=Binary.B2R _ _ Nbg')%R).
2: destruct H0 as [? [? ?]]; split3; auto; rewrite BCMP_Rle_bool; auto; apply Rle_bool_true; auto.
rewrite EQbg.
pose proof Binary.Bdiv_correct prec emax F1 F2 nan BinarySingleNaN.mode_NE k' Nfr'.
spec H0; [ clear H0 y; rewrite EQfr; intro Hx; apply RIneq.eq_IZR in Hx; lia | ].
rewrite EQk EQfr in H0.
set (d := Rdiv _ _) in H0.
assert (Hd: (0 <= d <= 1)%R). {
 clear - H2. subst d. pose proof ltn_ord k.
 split.
 apply Stdlib.Rdiv_pos_compat.
 apply RIneq.IZR_le. lia.
 apply RIneq.IZR_lt. lia.
 apply Generic_proof.Rdiv_ge_mult_pos. apply RIneq.IZR_lt; lia.
 rewrite RIneq.Rmult_1_r.
 apply RIneq.IZR_le. lia.
}
rewrite Rlt_bool_true in H0.
eapply Rle_lt_trans.
apply (Rabs_round_range _ (- 2 ^ fprec Tdouble) (2 ^ fprec Tdouble) d);
  [reflexivity | apply Rabs_le; simpl; Lra.lra].
simpl; Lra.lra.
assert (H3: (0 <= Generic_fmt.round Zaux.radix2 (SpecFloat.fexp prec emax) (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) d <= 1)%R). {
 clearbody d; clear - Hd.
 change 1%R with (IZR (Z.of_nat 1)).
 apply round_between_ints; auto; simpl; rep_lia. 
}
destruct H0 as [EQd [FINd SIGNd]].
pose proof Binary.Bmult_correct prec emax F1 F2 nan' BinarySingleNaN.mode_NE 
    (Binary.Bdiv prec emax F1 F2 nan BinarySingleNaN.mode_NE k' Nfr') Nbg'.
rewrite EQd in H0.
set (d' := Generic_fmt.round _ _ _ d) in H0,H3|-*.
assert (Hd'': (0 <= d' * IZR (Z.of_nat Nbg) <= IZR (Z.of_nat Nbg))%R). {
  clear - H3. split.  
  apply RIneq.Rmult_le_pos; try Lra.lra. 
 apply RIneq.IZR_le. lia.
 rewrite -{2}(Raxioms.Rmult_1_l (IZR _)).
 apply RIneq.Rmult_le_compat_r; try Lra.lra.
 apply RIneq.IZR_le. lia.
}
rewrite EQbg in H0.
set (d'' := (d' * _)%R) in Hd'', H0|-*.
rewrite Rlt_bool_true in H0.
   { clearbody d''; clear - Hd'' H1 .
     eapply Rle_lt_trans.
     apply (Rabs_round_range _ (- 2 ^ fprec Tdouble) (2 ^ fprec Tdouble)  d'').
     reflexivity.
     rewrite -IZR_Zpower. intro Hx; inv Hx. unfold Zaux.radix_val, Zaux.radix2.
     apply Rabs_le. simpl. assert (IZR (Z.of_nat Nbg) <= IZR (Z.pow_pos 2 53))%R.
     apply IZR_le. rep_lia.  Lra.lra.
     apply bpow_lt. reflexivity. }
destruct H0 as [EQy [FINy SIGNy]].
change (Binary.Bmult _ _ _ _ _ _ _ _) with y in EQy, FINy, SIGNy.
rewrite FINd FINk FINbg /= in FINy.
split; auto.
rewrite {}EQy.
clearbody d'. clear EQd Hd d.
clearbody d''.
clear - Hd'' H1.
apply round_between_ints; try rep_lia; auto.
reflexivity.
simpl. rep_lia.
Qed.

End REALS.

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
  if  (Z.to_nat (j + 1) < n.+1)%nat
   then let j1' := @Ordinal n.+1 (minn (Z.to_nat (j+1)) n) (interpolate_array_aux n (j+1)) in
             ((Zconst _ (j+1) - a) * f j' + (a-Zconst _ j) * f j1')%F64
   else f j'.

Definition interpolate_array_alt [n: nat] (Hn: Z.of_nat (n.+1) < Int.max_signed)  (f: 'I_n.+1 -> ftype Tdouble) 
      (a: ftype Tdouble)
: ftype Tdouble :=
  let j := Binary.Btrunc _ _ (BFLOOR a) in
  let j' := @Ordinal n.+1 (minn (Z.to_nat j) n) (interpolate_array_aux n j) in
  let j1' := @Ordinal n.+1 (minn (Z.to_nat (j+1)) n) (interpolate_array_aux n (j+1)) in
        ((Zconst _ (j+1) - a) * f j' + (a-Zconst _ j) * f j1')%F64.

Lemma interpolate_array_eq_aux: forall y: ftype Tdouble,
  is_true (Binary.is_finite y) ->
  is_true (Binary.is_finite (Zconst Tdouble 1 * y)%F64).
Proof.
intros.
unfold BMULT, BINOP.
set nan := (FPCore.mult_nan _ _ _).
pose proof (Binary.Bmult_correct (fprec Tdouble) (femax Tdouble) (fprec_gt_0 Tdouble) (fprec_lt_femax Tdouble) nan
   BinarySingleNaN.mode_NE (Zconst Tdouble 1) y).
rewrite Rlt_bool_true in H0.
change (Binary.B2R _ _) with (@FT2R Tdouble).
rewrite FT2R_Zconst. simpl. lia.
rewrite Rmult_1_l.
rewrite round_in_format; auto.
apply FT2R_bounded.
destruct H0 as [_ [? _]].
rewrite H0 H. reflexivity.
Qed.

Lemma interpolate_array_eq: forall [n: nat] (Hn: Z.of_nat (n.+1) < Int.max_signed)  (Hn0: (0 < n)%nat)
  (f: 'I_n.+1 -> ftype Tdouble)  (a: ftype Tdouble)
  (FINf: forall i, Binary.is_finite (f i))
  (LIMf: forall i, (Rabs (FT2R (f i)) <= bpow Zaux.radix2 (fprec Tdouble))%R)
  (FINa: Binary.is_finite a)
  (Ha: (0 <= a <= Zconst Tdouble (Z.of_nat n))%F64),
  FT2R (interpolate_array Hn f a FINa) = FT2R (interpolate_array_alt Hn f a).
Proof.
rewrite /interpolate_array /interpolate_array_alt.
move => n Hn Hn0 f a FINf LIMf FINa Ha.
assert (Hn': 0 <= Z.of_nat n <= Int.max_signed) by lia.
set b := Binary.Btrunc (fprec Tdouble) (femax Tdouble) (BFLOOR a) in Ha|-*.
destruct (leq _ n.+1) eqn:?H.
auto.
assert (Zconst _ (Z.of_nat n) <= a)%F64. {
  apply Btrunc_le_inv; [ | auto | simpl; rep_lia | ].
  destruct Ha as [Ha _]. rewrite BCMP_Rle in Ha; auto.
  transitivity b. lia. rewrite /b.
  apply Btrunc_le; auto. apply BFLOOR_finite; auto. apply BFLOOR_le. auto.
}
assert (FT2R a = FT2R (Zconst Tdouble (Z.of_nat n))). {
  destruct Ha as [_ Ha].
 rewrite BCMP_Rle in Ha; auto.
 apply is_finite_Zconst. simpl. rep_lia.
 fold (@FT2R  Tdouble) in Ha.
 rewrite BCMP_Rle in H0; auto.
 apply is_finite_Zconst. simpl. rep_lia.
 fold (@FT2R  Tdouble) in H0.
 apply Rle_antisym; auto.
}
apply Binary.B2R_inj in H1.
2:{ clear - Hn Hn0 H1 FINa.
    rewrite FT2R_Zconst in H1. simpl. rep_lia.
  destruct a; try destruct s; try discriminate; simpl in H1|-*; auto; apply eq_IZR in H1; lia.
}   
2:{ clear - Hn0 Hn.
     assert (Binary.is_finite (Zconst Tdouble (Z.of_nat n))). apply is_finite_Zconst. simpl; rep_lia.
     destruct (Zconst _ _) eqn:?H; simpl in *; auto.
     assert (FT2R (Zconst Tdouble (Z.of_nat n)) = FT2R (Zconst Tdouble 0)).
     rewrite H0; auto.
     rewrite ?FT2R_Zconst in H1. simpl; rep_lia. simpl; rep_lia.
     apply eq_IZR in H1. lia.
}
subst a.
assert (b = Z.of_nat n). {
 subst b. rewrite BFLOOR_Zconst; auto. simpl; rep_lia. rewrite Btrunc_Zconst; auto. simpl; rep_lia.
}
clearbody b. subst b.
rewrite BMINUS_diag; auto.
assert (Zconst Tdouble (Z.of_nat n + 1) - Zconst Tdouble (Z.of_nat n) = Zconst Tdouble 1)%F64. {
 pose proof BMINUS_Zconst_pos Tdouble (Z.of_nat n + 1) (Z.of_nat n)
      ltac:(simpl; rep_lia) ltac:(simpl; rep_lia).
 replace (IZR (Z.of_nat n + 1 - Z.of_nat n)) with (FT2R (Zconst Tdouble 1)) in H1.
   2:{ rewrite FT2R_Zconst. simpl; lia. f_equal. lia. }  
 apply Binary.B2R_inj; auto.
 clear - H1.
  destruct (BMINUS _ _); auto; rewrite FT2R_Zconst in H1; simpl; try lia;
 change (0%R = 1%R) in H1; Lra.lra.
}
rewrite {}H1.
set y := f _.
rewrite BPLUS_BMULT0l. apply interpolate_array_eq_aux; apply FINf. apply FINf.
rewrite Bmult_1R'; auto.
reflexivity.
apply LIMf.
apply interpolate_array_eq_aux; apply FINf.
rewrite FT2R_Zconst; auto.
simpl; lia.
Qed.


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

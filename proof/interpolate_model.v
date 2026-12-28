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

Definition interpolate_array_old [n: nat] (Hn: Z.of_nat (n.+1) < Int.max_signed)  (f: 'I_n.+1 -> ftype Tdouble) 
      (a: ftype Tdouble) (FINa: Binary.is_finite a)
: ftype Tdouble :=
  let j := Binary.Btrunc _ _ (BFLOOR a) in
  let j' := @Ordinal n.+1 (minn (Z.to_nat j) n) (interpolate_array_aux n j) in
  (if  (Z.to_nat (j + 1) < n.+1)%nat as b return (leq (S (Z.to_nat (j + 1))) n.+1 = b -> ftype Tdouble)
   then fun H0 :  (Z.to_nat (j + 1) < n.+1)%nat = true => 
     let j1' := @Ordinal n.+1 (Z.to_nat (j+1)) H0 in
        ((Zconst _ (j+1) - a) * f j' + (a-Zconst _ j) * f j1')%F64
   else fun=> f j') erefl.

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

Lemma Btrunc_Zconst: 
 forall a, 0 <= a <= Int.max_signed ->
  Binary.Btrunc _ _ (Zconst Tdouble a) = a.
Proof.
intros.
apply eq_IZR.
Search Binary.Btrunc.
rewrite (Binary.Btrunc_correct _ _ (fprec_lt_femax Tdouble)).
unfold Zconst.
destruct (BofZ_exact _ _ (fprec_gt_0 Tdouble) (fprec_lt_femax Tdouble) a) as [? _].
simpl; rep_lia.
replace  (Pos2Z.is_pos (fprecp Tdouble)) with (fprec_gt_0 Tdouble); [ | apply proof_irr].
rewrite H0.
apply Generic_fmt.round_generic.
apply Generic_fmt.valid_rnd_ZR.
destruct a; try rep_lia.
apply Generic_fmt.generic_format_0.
unfold IZR.
hnf; simpl.
unfold Defs.F2R; simpl.
rewrite Rmult_1_r.
unfold Generic_fmt.scaled_mantissa.
unfold Generic_fmt.cexp; simpl.
rewrite Rmult_1_r.
rewrite (Ztrunc_IZR (Zpos p)). reflexivity.
Qed.


Lemma BFLOOR_mono:
 forall x y, Binary.is_finite x -> Binary.is_finite y ->
      (x <= y)%F64 -> (BFLOOR x <= BFLOOR y)%F64.
Proof.
intros.
Search BCMP Rle.
rewrite (BCMP_Rle _ _ H H0) in H1.
unfold BFLOOR, BCMP, extend_comp in *.
rewrite H H0.
pose proof (BinarySingleNaN.Bnearbyint_correct _ _ (fprec_lt_femax Tdouble) BinarySingleNaN.mode_DN).
destruct (H2 (Binary.B2BSN (fprec Tdouble) (femax Tdouble) x)) as [? [? _]].
destruct (H2 (Binary.B2BSN (fprec Tdouble) (femax Tdouble) y)) as [? [? _]].
clear H2.
rewrite ?Binary.is_finite_B2BSN ?H ?H0 in H4,H6.
set x' := Binary.BSN2B _ _ _ _.
set y' := Binary.BSN2B _ _ _ _.
change (x' <= y')%F64.
rewrite BCMP_Rle; try (rewrite Binary.is_finite_BSN2B; auto).
subst x' y'; rewrite ?Binary.B2R_BSN2B.
rewrite -?Binary.B2R_B2BSN in H1.
rewrite -?Binary.is_finite_B2BSN in H,H0.
set x' := Binary.B2BSN _ _ x in H,H0,H3,H5,H4,H6,H1|-*.
set y' := Binary.B2BSN _ _ y in H,H0,H3,H5,H4,H6,H1|-*.
clearbody x'. clearbody y'. clear x y.
rewrite {}H3 {}H5.
clear H4 H6 H H0.
pose proof BinarySingleNaN.generic_format_B2R _ _ x'.
pose proof BinarySingleNaN.generic_format_B2R _ _ y'.
set x := BinarySingleNaN.B2R x' in H1,H|-*.
set y := BinarySingleNaN.B2R y' in H1,H0|-*.
clearbody x y. clear x' y'.
unfold BinarySingleNaN.round_mode.
destruct (Generic_fmt.round_DN_pt Zaux.radix2 (FIX.FIX_exp 0) x) as [_ [? _]].
destruct (Generic_fmt.round_DN_pt Zaux.radix2 (FIX.FIX_exp 0) y) as [_ [? ?]].
apply (H4 (Generic_fmt.round Zaux.radix2 (FIX.FIX_exp 0) Raux.Zfloor x)).
2: Lra.lra.
apply Generic_fmt.generic_format_round.
apply FIX.FIX_exp_valid.
apply Generic_fmt.valid_rnd_DN.
Qed.

Lemma BFLOOR_Zconst: 
 forall a, 0 <= a <= Int.max_signed ->
  BFLOOR (Zconst Tdouble a) = Zconst Tdouble a.
Proof.
intros.
destruct (zeq a 0); [ destruct a; try lia; reflexivity | ].
assert (Binary.is_finite (Zconst Tdouble a)).
apply is_finite_Zconst. simpl; rep_lia.
assert (is_true (Zconst Tdouble a <= Zconst Tdouble a)%F64).
apply BCMP_Rle; auto. apply Rle_refl.
pose proof (BFLOOR_le (Zconst Tdouble a) H0).
pose proof (BFLOOR_le' a (Zconst Tdouble a) H0 ltac:(simpl; rep_lia) H1).
set f := BFLOOR _ in H2,H3|-*.
clearbody f.
clear H1.
destruct (Zconst Tdouble a) eqn:?H; try discriminate.
-
destruct a; simpl in *; try lia.
assert (FT2R (Zconst Tdouble (Zpos p)) = FT2R (Zconst Tdouble 0)).
rewrite H1 //.
rewrite ?FT2R_Zconst in H4; auto; simpl; try rep_lia.
unfold IZR in H4.
pose proof (IPR_gt_0 p); Lra.lra.
-
assert (s=false). {
clear - H H1 n.
unfold Zconst in H1.
destruct a; try lia.
unfold BofZ in H1.
simpl in H1.
pose proof (Binary.binary_normalize_correct _ _ (Pos2Z.is_pos 53) 
  (fprec_lt_femax Tdouble) BinarySingleNaN.mode_NE (Z.pos p) 0 false).
destruct (Rlt_bool _ _) in H0.
destruct H0 as [_ [_ ?]].
rewrite H1 in H0. simpl in H0.
unfold Defs.F2R in H0. simpl in H0.
rewrite Rcompare_Gt in H0.
rewrite Rmult_1_r. unfold IZR. apply IPR_gt_0. auto.
rewrite H1 in H0.
inv H0.
}
subst s.
clear H1 n H.
destruct f; try destruct s; try discriminate; auto.
simpl in *.
unfold BCMP in *.
rewrite Binary.Bcompare_swap in H3.
set u := Binary.Bcompare _ _ _  in H2, H3.
destruct u eqn:?H; try discriminate.
subst u.
simpl in *.
destruct c; try discriminate.
clear H2 H3.
unfold Binary.Bcompare, BinarySingleNaN.Bcompare in H.
simpl in H.
destruct (e1 ?= e) eqn:?H; try discriminate.
apply Z.compare_eq in H1. subst e1.
inv H.
apply Pcompare_Eq_eq in H2.
subst m0.
f_equal.
apply proof_irr.
Qed.

Lemma BMINUS_diag: forall t (x: ftype t),
  Binary.is_finite x = true -> BMINUS x x = Zconst t 0.
Proof.
intros.
unfold BMINUS, BINOP, Binary.Bminus, BinarySingleNaN.Bminus.
destruct x; simpl in *; try discriminate.
destruct s; simpl; auto.
rewrite Z.min_id.
unfold BinarySingleNaN.Fplus_naive; simpl.
unfold SpecFloat.cond_Zopp.
destruct s; simpl; rewrite Z.pos_sub_diag; reflexivity.
Qed.

Lemma BPLUS_BMULT0l: forall t (a x: ftype t),
  Binary.is_finite a = true -> 
  Binary.is_finite x = true -> 
   FT2R (BPLUS a (BMULT (Zconst t 0) x)) = FT2R a.
Proof.
intros.
unfold BMULT, BINOP, Zconst, Binary.Bmult; simpl.
unfold BPLUS, BINOP, Binary.Bplus, BinarySingleNaN.Bplus;
destruct x; try discriminate; destruct s; simpl;
destruct a; try destruct s; try discriminate; simpl; auto.
Qed.

Lemma BMULT0l: forall t (x: ftype t),
  Binary.is_finite x = true -> FT2R (BMULT (Zconst t 0) x) = R0.
Proof.
intros.
destruct x; try discriminate; destruct s; reflexivity.
Qed.

Lemma Btrunc_le: forall t (x y: ftype t),
 Binary.is_finite x -> Binary.is_finite y ->
 (BCMP Gt false x y = true)  ->
  (Binary.Btrunc _ _ x <= Binary.Btrunc _ _ y)%Z.
Proof.
intros.
pose proof (Binary.Btrunc_correct _ _ (fprec_lt_femax t) x).
pose proof (Binary.Btrunc_correct _ _ (fprec_lt_femax t) y).
apply le_IZR.
rewrite H2 H3. clear H2 H3.
apply Generic_fmt.round_le.
apply FIX.FIX_exp_valid.
apply Generic_fmt.valid_rnd_ZR.
rewrite -BCMP_Rle; auto.
Qed.

Lemma Btrunc_le_inv: forall t (x: ftype t) n,
  (0 <= FT2R x)%R -> 
  Binary.is_finite x -> - 2 ^ fprec t <= n <= 2 ^ fprec t ->
  n <= Binary.Btrunc _ _ x ->
  is_true (BCMP Gt false (Zconst t n) x).
Proof.
intros.
pose proof (Binary.Btrunc_correct _ _ (fprec_lt_femax t) x).
rewrite BCMP_Rle; auto.
unfold Zconst.
apply BofZ_finite; auto. {
clear - H1.
rewrite -Z.abs_le in H1.
eapply Z.le_trans. apply H1. clear.
pose proof (fprec_lt_femax t).
pose proof (fprec_gt_0 t).
set a := femax t - fprec t - 1.
replace (femax t) with (1 + a + fprec t) by lia.
assert (0 <= a) by lia.
red in H0.
set b := fprec t in H0|-*.
clearbody a. clearbody b. clear H t.
replace (1 + a + b - b) with (1 + a) by lia.
rewrite Z.pow_add_r; try lia.
rewrite Z.pow_add_r; try lia.
change (2^1) with 2.
assert (1 <= 2^a). nia.
set a' := 2^a in H|-*. clearbody a'. clear a H1.
pose b' := b-1.
assert (0 <= b') by lia.
replace b with (1 + b') by lia. clearbody b'. clear b H0.
rewrite Z.pow_add_r; try lia.
change (2^1) with 2.
assert (1 <= 2^b'). nia.
set b := 2^b' in H0|-*. clearbody b; clear H1 b'.
nia.
}
change (Binary.B2R _ _ (Zconst t n)) with (FT2R (Zconst t n)).
rewrite (FT2R_Zconst t n); auto.
transitivity (IZR (Binary.Btrunc (fprec t) (femax t) x)); auto.
apply IZR_le; auto.
rewrite {}H3.
rewrite Generic_fmt.round_ZR_DN; auto.
set r := Binary.B2R _ _ x.
destruct (Generic_fmt.round_DN_pt Zaux.radix2 (FIX.FIX_exp 0) r) as [? [? ?]].
apply H4.
Qed.


Lemma Bmult_0R':
  forall {t : type} (a f : ftype t),
  is_true (Binary.is_finite (BMULT a f)) ->
  FT2R a = 0%R -> FT2R (BMULT a f) = 0%R.
Proof.
intros.
pose proof float_acc_lems.Bmult_0R a f H H0.
destruct H1; rewrite H1; reflexivity.
Qed.



Lemma round_between_nats: forall (t: type) x
   (H': 3 - fprec t < femax t),
  (Rabs x <= IZR (2 ^ fprec t ))%R ->
  (-  IZR (2 ^ fprec t ) <= Generic_fmt.round Zaux.radix2 (SpecFloat.fexp (fprec t) (femax t)) (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) x <= IZR (2 ^ fprec t ))%R.
Proof.
intros.
apply Stdlib.Rabs_def2_le in H.
assert (H8:= fprec_gt_0 t). red in H8.
assert (H9:= fprec_lt_femax t).
pose proof Generic_fmt.round_le Zaux.radix2 (SpecFloat.fexp (fprec t) (femax t)) 
  (Generic_fmt.Zrnd_opp (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE))
  (-x)%R (IZR (2 ^ fprec t))%R ltac:(Lra.lra).
pose proof Generic_fmt.round_le Zaux.radix2 (SpecFloat.fexp (fprec t) (femax t)) 
  (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE)
    x (IZR (2 ^ fprec t )) ltac:(Lra.lra).
rewrite Generic_fmt.round_opp in H0.
replace (Generic_fmt.Zrnd_opp (Generic_fmt.Zrnd_opp (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE)))
  with  (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) in H0.
2:{ unfold Generic_fmt.Zrnd_opp. extensionality z. simpl. rewrite Z.opp_involutive Ropp_involutive //. }
pose proof Generic_fmt.round_le Zaux.radix2 (SpecFloat.fexp (fprec t) (femax t)) (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) .
split.
-
clear H1. rename H0 into H1.
pose proof  (BofZ_correct (fprec t) (femax t) (fprec_gt_0 t) (fprec_lt_femax t) (2 ^ fprec t)).
rewrite Rlt_bool_true in H0.
+
clear H H1 x.
rewrite Generic_fmt.round_generic.
*
apply (Lang_expr.generic_format_fexp_IZR (2^ fprec t) (fprec t) (femax t)); try apply erefl; auto.
rep_lia.
*
rewrite Rbasic_fun.Rabs_pos_eq.
apply RIneq.IZR_le; clear; lia.
rewrite -IZR_Zpower. lia.
apply RIneq.IZR_lt. unfold Zaux.radix_val. unfold Zaux.radix2.
assert (2 ^ fprec t < 2 ^ femax t); try lia.
apply Z.pow_lt_mono_r; try lia.
+
set u := Generic_fmt.round _ _ _ _ in H1|-*.
rewrite Generic_fmt.round_generic in H1.
apply (Lang_expr.generic_format_fexp_IZR (2^ fprec t) (fprec t) (femax t)); try apply erefl; auto.
rep_lia.
Lra.lra.
-
clear H0.
pose proof  (BofZ_correct (fprec t) (femax t) (fprec_gt_0 t) (fprec_lt_femax t) (2 ^ fprec t)).
rewrite Rlt_bool_true in H0.
+
clear H H1 x.
rewrite Generic_fmt.round_generic.
*
apply (Lang_expr.generic_format_fexp_IZR (2^ fprec t) (fprec t) (femax t)); try apply erefl; auto.
rep_lia.
*
rewrite Rbasic_fun.Rabs_pos_eq.
apply RIneq.IZR_le; clear; lia.
rewrite -IZR_Zpower. lia.
apply RIneq.IZR_lt. unfold Zaux.radix_val. unfold Zaux.radix2.
assert (2 ^ fprec t < 2 ^ femax t); try lia.
apply Z.pow_lt_mono_r; try lia.
+
destruct H0 as [? _].
rewrite <- H0 in H1.
destruct (BofZ_exact (fprec t) (femax t) (fprec_gt_0 t) (fprec_lt_femax t) (2 ^ fprec t) ltac:(lia)) as [? _].
Lra.lra.
Qed.



Lemma round_between_nats_nonneg: forall (t: type) x
   (H': 3 - fprec t < femax t),
  (0 <= x <= IZR (2 ^ fprec t ))%R ->
  (0 <= Generic_fmt.round Zaux.radix2 (SpecFloat.fexp (fprec t) (femax t)) (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) x <= IZR (2 ^ fprec t ))%R.
Proof.
intros.
assert (H8:= fprec_gt_0 t). red in H8.
assert (H9:= fprec_lt_femax t).
pose proof Generic_fmt.round_le Zaux.radix2 (SpecFloat.fexp (fprec t) (femax t)) (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) .
pose proof (H0 x (IZR (2 ^ fprec t )) ltac:(Lra.lra)).
specialize (H0 0%R x ltac:(Lra.lra)).
rewrite Generic_fmt.round_0 in H0.
split; auto.
clear H0.
pose proof  (BofZ_correct (fprec t) (femax t) (fprec_gt_0 t) (fprec_lt_femax t) (2 ^ fprec t)).
rewrite Rlt_bool_true in H0.
-
clear H H1 x.
rewrite Generic_fmt.round_generic.
+
apply (Lang_expr.generic_format_fexp_IZR (2^ fprec t) (fprec t) (femax t)); try apply erefl; auto.
rep_lia.
+
rewrite Rbasic_fun.Rabs_pos_eq.
apply RIneq.IZR_le; clear; lia.
rewrite -IZR_Zpower. lia.
apply RIneq.IZR_lt. unfold Zaux.radix_val. unfold Zaux.radix2.
assert (2 ^ fprec t < 2 ^ femax t); try lia.
apply Z.pow_lt_mono_r; try lia.
-
destruct H0 as [? _].
rewrite <- H0 in H1.
destruct (BofZ_exact (fprec t) (femax t) (fprec_gt_0 t) (fprec_lt_femax t) (2 ^ fprec t) ltac:(lia)) as [? _].
Lra.lra.
Qed.

Lemma Rabs_round_range_nonneg: forall t x
   (H': 3 - fprec t < femax t),
  (0 <= x <= IZR (2^fprec t))%R ->
  (Rbasic_fun.Rabs (Generic_fmt.round Zaux.radix2 (SpecFloat.fexp (fprec t) (femax t)) (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) x) <=
  bpow Zaux.radix2 (fprec t))%R.
Proof.
intros.
pose proof (round_between_nats_nonneg t x H' H).
set (x' := Generic_fmt.round _ _ _ x) in H0|-*. clearbody x'.
clear x H.
simpl bpow.
destruct H0.
rewrite Rbasic_fun.Rabs_pos_eq; auto.
Qed.


Lemma Rabs_round_range: forall t x
   (H': 3 - fprec t < femax t),
  (Rabs x <= bpow Zaux.radix2 (fprec t))%R ->
  (Rbasic_fun.Rabs (Generic_fmt.round Zaux.radix2 (SpecFloat.fexp (fprec t) (femax t)) (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) x) <=
  bpow Zaux.radix2 (fprec t))%R.
Proof.
intros.
pose proof (round_between_nats t x H' H).
set (x' := Generic_fmt.round _ _ _ x) in H0|-*. clearbody x'.
clear x H.
simpl bpow.
change (Z.pow_pos 2 (fprecp t)) with (2 ^ (fprec t)).
apply Rabs_le; auto.
Qed.

Lemma Bmult_1R':
  forall {t : type} (a f : ftype t) 
   (H': 3 - fprec t < femax t)
  (H7: (Rabs (FT2R f) <= bpow Zaux.radix2 (fprec t))%R),
  is_true (Binary.is_finite (BMULT a f)) ->
  FT2R a = 1%R -> FT2R (BMULT a f) = FT2R f.
Proof.
intros.
unfold BMULT, BINOP.
assert (- 2 ^ fprec t <= 1 <= 2 ^ fprec t). {
  assert (1 < 2^fprec t); [ | lia].
  pose proof (fprec_gt_0 t). red in H1.
  replace (fprec t) with (1 + (fprec t -1)) by lia.
  rewrite Z.pow_add_r; try lia.
}
assert (Binary.is_finite_strict _ _ a).
   destruct a; try discriminate; auto; simpl in H0; Lra.lra.
assert (Binary.is_finite_strict _ _ (Zconst t 1)). {
   generalize H0; rewrite -(FT2R_Zconst t 1 H1) => H3.
   destruct (Zconst t 1); auto; try discriminate;    simpl in H3;  try Lra.lra.
}
assert (a = Zconst t 1). {
  apply Binary.B2R_inj; auto.
  change (@Binary.B2R _ _) with (@FT2R t).
  rewrite H0 FT2R_Zconst; auto.
}
subst a. clear H3.
rename H0 into H0'.
unfold FT2R, Zconst in H0', H7.
rewrite (proof_irr (Pos2Z.is_pos (fprecp t)) (fprec_gt_0 t)) in H0', H7.
unfold Binary.Bmult, FT2R.
apply float_acc_lems.BMULT_finite_e in H. destruct H as [_ H].
destruct (BofZ_representable _ _ (fprec_gt_0 t) (fprec_lt_femax t) 1) as [_ [? ?]].
apply integer_representable_n; auto. apply fprec_gt_0. apply fprec_lt_femax.
change (1 <? 0) with false in H3.
destruct f; try discriminate.
- (* zero case *)
 simpl. unfold Binary.B2BSN.
  unfold Zconst.
 rewrite (proof_irr (Pos2Z.is_pos (fprecp t)) (fprec_gt_0 t)).
  destruct (BofZ _ _ _ _ _); try discriminate;
  compute in H3; subst s0; simpl; auto.
- (* finite case *)
 clear H.
 simpl.
 unfold Zconst in *.
 rewrite (proof_irr (Pos2Z.is_pos (fprecp t)) (fprec_gt_0 t)) in H2|-*.
  pose proof BinarySingleNaN.Bmult_correct
  _ _ (fprec_gt_0 t) (fprec_lt_femax t) BinarySingleNaN.mode_NE
  (Binary.B2BSN (fprec t) (femax t) (BofZ (fprec t) (femax t) (fprec_gt_0 t) (fprec_lt_femax t) 1))
  (BinarySingleNaN.B754_finite s m e e0).
rewrite Rlt_bool_true in H. {
 rewrite Binary.B2R_B2BSN H0' Rmult_1_l.
 eapply Rle_lt_trans.
 eapply Rabs_round_range; auto.
 apply bpow_lt. apply fprec_lt_femax.
}
destruct H as [? [? _]].
rewrite Binary.B2R_BSN2B.
rewrite {}H.
rewrite Binary.B2R_B2BSN.
rewrite H0' Rmult_1_l.
apply Generic_fmt.round_generic.
apply Generic_fmt.valid_rnd_N.
apply (Binary.generic_format_B2R _ _ (Binary.B754_finite (fprec t) (femax t) s m e e0)).
Qed.


Lemma BMINUS_Zconst_pos: forall (t: type) (i j: Z), 
  0 <= i <= 2 ^ fprec t ->
  0 <= j <= 2 ^ fprec t ->
  FT2R (BMINUS (Zconst t i) (Zconst t j)) = IZR (i-j).
Proof.
intros.
rewrite -(FT2R_Zconst t (i-j)); try lia.
f_equal.
pose proof (fprec_lt_femax t).
pose proof (fprec_gt_0 t).
unfold BMINUS, BINOP, Zconst.
rewrite (proof_irr  (Pos2Z.is_pos (fprecp t)) (fprec_gt_0 t)).
apply BofZ_minus; auto.
apply integer_representable_n; auto; lia.
apply integer_representable_n; auto; lia.
Qed.

Lemma round_in_format: 
 forall t (x: ftype t),
  Binary.is_finite x ->
  Generic_fmt.round Zaux.radix2 (SpecFloat.fexp (fprec t) (femax t)) (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE)
               (FT2R x) = FT2R x.
Proof.
intros.
destruct x; try discriminate.
apply Generic_fmt.round_0.
apply BinarySingleNaN.valid_rnd_round_mode.
unfold FT2R.
set fexp := SpecFloat.fexp _ _.
set mode := BinarySingleNaN.round_mode _.
set x := Binary.B2R _ _ _.
rewrite (Round.round_sign_NE_correct Zaux.radix2 fexp x (Z.pos m) e SpecFloat.loc_Exact).
constructor.
subst x.
simpl.
rewrite -Float_prop.F2R_Zabs.
f_equal. f_equal. destruct s; reflexivity.
right.
split; auto.
apply Binary.generic_format_B2R.
simpl.
subst x.
simpl.
f_equal.
f_equal.
f_equal.
clear.
unfold Defs.F2R, SpecFloat.cond_Zopp; simpl.
pose proof (bpow_gt_0 Zaux.radix2 e).
destruct s; unfold Defs.F2R; simpl; [ apply Rlt_bool_true | apply Rlt_bool_false].
apply Rmult_neg_pos; auto.
unfold IZR.
apply Ropp_pos.
apply IPR_gt_0.
apply Rmult_le_pos; try Lra.lra.
unfold IZR.
pose proof (IPR_gt_0 m).
Lra.lra.
Qed.

Lemma FT2R_bounded:
  forall t (x: ftype t), (Rabs (FT2R x) < bpow Zaux.radix2 (femax t))%R.
Proof.
intros.
apply Binary.abs_B2R_lt_emax.
Qed.

Lemma interpolate_array_eq_aux: forall y: ftype Tdouble,
  is_true (Binary.is_finite y) ->
  is_true (Binary.is_finite (Zconst Tdouble 1 * y)%F64).
Proof.
intros.
(*destruct y; simpl; auto.*)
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
  (FINa: Binary.is_finite a)
  (Ha: (0 <= a <= Zconst Tdouble (Z.of_nat n))%F64),
  FT2R (interpolate_array Hn f a FINa) = FT2R (interpolate_array_alt Hn f a).
Proof.
rewrite /interpolate_array /interpolate_array_alt.
move => n Hn Hn0 f a FINf FINa Ha.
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
 subst b. rewrite BFLOOR_Zconst; auto. rewrite Btrunc_Zconst; auto.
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

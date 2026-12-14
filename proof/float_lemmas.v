Require Import VST.floyd.functional_base.
From vcfloat Require Import FPStdCompCert FPStdLib.
From VSTlib Require spec_math.
From mathcomp Require Import ssreflect ssrbool ssrfun eqtype ssrnat seq choice.
From mathcomp Require Import fintype finfun bigop finset fingroup perm order.
From mathcomp Require Import div ssralg countalg finalg zmodp matrix.
From mathcomp.zify Require Import ssrZ zify.

Require LAProof.accuracy_proofs.export.
Module F := LAProof.accuracy_proofs.mv_mathcomp.F.

(** Now we undo all the settings that mathcomp has modified *)
Unset Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Set Bullet Behavior "Strict Subproofs".


Definition never_nan:   sig (fun x : float => eq (Binary.is_nan (fprec Tdouble) (femax Tdouble) x) true)
 := FPCore.any_nan (fprec Tdouble) (femax Tdouble) (fprec_lt_femax Tdouble).

Definition BFLOOR (x : Binary.binary_float (fprec Tdouble) (femax Tdouble)) : Binary.binary_float (fprec Tdouble) (femax Tdouble)
 (* remark: if x is finite, then Bnearbyint is never a nan, so never_nan will never be used *)
  := if Binary.is_finite x 
   then Binary.BSN2B _ _ never_nan
  (@BinarySingleNaN.Bnearbyint (fprec Tdouble) (femax Tdouble) (fprec_lt_femax Tdouble)  BinarySingleNaN.mode_DN 
   (Binary.B2BSN _ _ x))
  else x.

Lemma BCMP_eq: forall op b [t: type] (x y: ftype t),
    Binary.is_finite x = true ->
    Binary.is_finite y = true ->
   BCMP op b x y =
    match op, b with
     | Gt, false => Rle_bool (Binary.B2R _ _ x) (Binary.B2R _ _ y)
     | Gt, true => Rlt_bool (Binary.B2R _ _ y) (Binary.B2R _ _ x)
     | Lt, false => Rle_bool (Binary.B2R _ _ y) (Binary.B2R _ _ x)
     | Lt, true => Rlt_bool (Binary.B2R _ _ x) (Binary.B2R _ _ y)
     | Eq, true => Req_bool (Binary.B2R _ _ x) (Binary.B2R _ _ y)
     | Eq, false => negb (Req_bool (Binary.B2R _ _ x) (Binary.B2R _ _ y))
    end.
Proof.
intros.
unfold BCMP, extend_comp.
rewrite Binary.Bcompare_correct; auto.
forget (Binary.B2R _ _ x) as x'. forget (Binary.B2R _ _ y) as y'.
clear.
destruct op, b; auto; destruct (Rcompare x' y') eqn:?H.
- rewrite (Rcompare_Eq_inv _ _ H) Req_bool_true //.
- apply Rcompare_Lt_inv in H; rewrite Req_bool_false; auto; Lra.lra.
- apply Rcompare_Gt_inv in H; rewrite Req_bool_false; auto; Lra.lra.
- rewrite (Rcompare_Eq_inv _ _ H) Rle_bool_true //. Lra.lra.
- apply Rcompare_Lt_inv in H; rewrite Rle_bool_false; auto; Lra.lra.
- apply Rcompare_Gt_inv in H; rewrite Rle_bool_true; auto; Lra.lra.
- rewrite (Rcompare_Eq_inv _ _ H) Rlt_bool_false //. Lra.lra.
- apply Rcompare_Lt_inv in H; rewrite Rlt_bool_false; auto; Lra.lra.
- apply Rcompare_Gt_inv in H; rewrite Rlt_bool_true; auto; Lra.lra.
Qed.

Lemma BCMP_Rle_bool:
 forall [t: type] (x y: ftype t),
    Binary.is_finite x = true ->
    Binary.is_finite y = true ->
    BCMP Gt false x y = Rle_bool (Binary.B2R (fprec t) (femax t) x) (Binary.B2R (fprec t) (femax t) y).
Proof.
intros.
rewrite BCMP_eq; auto.
Qed.

Lemma BCMP_Rle: 
 forall [t: type] (x y: ftype t),
    Binary.is_finite x = true ->
    Binary.is_finite y = true ->
    is_true (BCMP Gt false x y) <-> Rdefinitions.Rle (Binary.B2R (fprec t) (femax t) x) (Binary.B2R (fprec t) (femax t) y).
Proof.
intros.
rewrite BCMP_eq; auto.
match goal with |- is_true (Rle_bool ?A ?B) <-> _ => destruct (Rle_bool_spec A B) end.
split; auto.
split; intro. discriminate.
apply RIneq.Rlt_not_le in H1. contradiction.
Qed.


Lemma BCMP_Rlt_bool:
 forall [t: type] (x y: ftype t),
    Binary.is_finite x = true ->
    Binary.is_finite y = true ->
    BCMP Gt true x y = Rlt_bool (Binary.B2R (fprec t) (femax t) y) (Binary.B2R (fprec t) (femax t) x).
Proof.
intros.
rewrite BCMP_eq; auto.
Qed.

Lemma BCMP_Rlt: 
 forall [t: type] (x y: ftype t),
    Binary.is_finite x = true ->
    Binary.is_finite y = true ->
    is_true (BCMP Gt true x y) <-> Rdefinitions.Rlt (Binary.B2R (fprec t) (femax t) y) (Binary.B2R (fprec t) (femax t) x).
Proof.
intros.
rewrite BCMP_eq; auto.
match goal with |- is_true (Rlt_bool ?A ?B) <-> _ => destruct (Rlt_bool_spec A B) end.
split; auto.
split; intro. discriminate.
apply RIneq.Rlt_not_le in H2. contradiction.
Qed.

Lemma Btrunc_range_pos: forall (hi: Z) (x: ftype Tdouble),
  (0 <= hi < Int.max_signed)%Z ->
  (Zconst Tdouble 0 <= x <= Zconst Tdouble hi)%F64 ->
  Binary.is_finite x = true ->
  (0 <= Binary.Btrunc _ _ x <= hi)%Z.
Proof.
intros.
assert (Rdefinitions.Rle (Rdefinitions.IZR 0) (Rdefinitions.IZR (Binary.Btrunc (fprec Tdouble) (femax Tdouble) x))
            /\  Rdefinitions.Rle (Rdefinitions.IZR (Binary.Btrunc (fprec Tdouble) (femax Tdouble) x)) (Rdefinitions.IZR hi)).
2: destruct H2; split; apply RIneq.le_IZR; auto.
destruct H0.
erewrite Binary.Btrunc_correct by reflexivity.
rewrite FIX.round_FIX_IZR.
unfold Zconst in *.
rewrite (proof_irr (Pos2Z.is_pos (fprecp Tdouble)) (fprec_lt_femax Tdouble)) in H0,H2.
decompose [and] (BofZ_exact _ _ (fprec_gt_0 Tdouble) (fprec_lt_femax Tdouble) 0 ltac:(simpl; unfold Z.pow_pos; simpl; clear - H H0; rep_lia)) .
decompose [and] (BofZ_exact _ _ (fprec_gt_0 Tdouble) (fprec_lt_femax Tdouble) hi ltac:(simpl; unfold Z.pow_pos; simpl; clear - H H0; rep_lia)).
rewrite BCMP_Rle_bool in H0; auto.
rewrite BCMP_Rle_bool in H2; auto.
rewrite H4 in H2.
rewrite H3 in H0.
destruct (Rle_bool_spec (Binary.B2R (fprec Tdouble) (femax Tdouble) x) (Rdefinitions.IZR hi)); try discriminate.
destruct (Rle_bool_spec (Rdefinitions.IZR 0) (Binary.B2R (fprec Tdouble) (femax Tdouble) x)); try discriminate.
forget (Binary.B2R _ _ x) as y.
apply Ztrunc_le in H10.
rewrite Ztrunc_IZR in H10.
apply RIneq.IZR_le in H10.
apply Ztrunc_le in H7.
rewrite Ztrunc_IZR in H7.
apply RIneq.IZR_le in H7.
auto.
Qed.

Lemma Btrunc_range_pos': forall (hi: Z) (x: ftype Tdouble),
  (0 <= hi < Int.max_signed)%Z ->
  (Zconst Tdouble 0 <= x < Zconst Tdouble hi)%F64 ->
  Binary.is_finite x = true ->
  (0 <= Binary.Btrunc _ _ x < hi)%Z.
Proof.
intros.
assert (Rdefinitions.Rle (Rdefinitions.IZR 0) (Rdefinitions.IZR (Binary.Btrunc (fprec Tdouble) (femax Tdouble) x))
            /\  Rdefinitions.Rlt (Rdefinitions.IZR (Binary.Btrunc (fprec Tdouble) (femax Tdouble) x)) (Rdefinitions.IZR hi)).
2: { destruct H2; split. apply RIneq.le_IZR; auto. apply RIneq.lt_IZR; auto. }
destruct H0.
erewrite Binary.Btrunc_correct by reflexivity.
rewrite FIX.round_FIX_IZR.
unfold Zconst in *.
rewrite (proof_irr (Pos2Z.is_pos (fprecp Tdouble)) (fprec_lt_femax Tdouble)) in H0,H2.
decompose [and] (BofZ_exact _ _ (fprec_gt_0 Tdouble) (fprec_lt_femax Tdouble) 0 ltac:(simpl; unfold Z.pow_pos; simpl; clear - H H0; rep_lia)) .
decompose [and] (BofZ_exact _ _ (fprec_gt_0 Tdouble) (fprec_lt_femax Tdouble) hi ltac:(simpl; unfold Z.pow_pos; simpl; clear - H H0; rep_lia)).
rewrite BCMP_Rle_bool in H0; auto.
rewrite BCMP_Rlt_bool in H2; auto.
rewrite H4 in H2.
rewrite H3 in H0.
destruct (Rlt_bool_spec (Binary.B2R (fprec Tdouble) (femax Tdouble) x) (Rdefinitions.IZR hi)); try discriminate.
destruct (Rle_bool_spec (Rdefinitions.IZR 0) (Binary.B2R (fprec Tdouble) (femax Tdouble) x)); try discriminate.
split.
(*forget (Binary.B2R _ _ x) as y.*)
apply Ztrunc_le in H10.
rewrite Ztrunc_IZR in H10.
apply RIneq.IZR_le in H10; auto.
Import Reals.
eapply Rle_lt_trans; [ | apply H7].
destruct x; try discriminate.
-
clear.
unfold Ztrunc.
rewrite Rlt_bool_false.
reflexivity.
apply Zfloor_lb.
-
rewrite Ztrunc_floor; auto.
apply Zfloor_lb.
Qed.

Lemma is_finite_Zconst: 
   forall t n,
  - 2 ^ (fprec t) <= n <= 2 ^ (fprec t) ->
    Binary.is_finite (Zconst t n) = true.
Proof.
 intros.
 apply BofZ_representable; auto.
 apply integer_representable_n; auto. reflexivity.
  apply fprec_lt_femax.
Qed.

Lemma FT2R_Zconst: 
   forall t n,
  - 2 ^ (fprec t) <= n <= 2 ^ (fprec t) ->
   FT2R (Zconst t n) = Rdefinitions.IZR n.
Proof.
 intros.
 apply BofZ_representable; auto.
 apply integer_representable_n; auto. reflexivity.
  apply fprec_lt_femax.
Qed.

Section RDEF.
Import Rdefinitions.

Lemma round_between_nats: forall x n,
   Z.of_nat n <= Int.max_signed ->
  (0 <= x <= IZR (Z.of_nat n))%R ->
  (0 <= Generic_fmt.round Zaux.radix2 (SpecFloat.fexp (fprec Tdouble) (femax Tdouble)) (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) x <= IZR (Z.of_nat n))%R.
Proof.
intros.
pose proof Generic_fmt.round_le Zaux.radix2 (SpecFloat.fexp (fprec Tdouble) (femax Tdouble)) (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) .
pose proof (H1 x (IZR (Z.of_nat n)) ltac:(Lra.lra)).
specialize (H1 0%R x ltac:(Lra.lra)).
rewrite Generic_fmt.round_0 in H1.
split; auto.
clear H1.
pose proof  (BofZ_correct (fprec Tdouble) (femax Tdouble) (fprec_gt_0 Tdouble) (fprec_lt_femax Tdouble) (Z.of_nat n)).
rewrite Rlt_bool_true in H1.

-
clear H0 H2 x.
rewrite Generic_fmt.round_generic.
+
apply (Lang_expr.generic_format_fexp_IZR (Z.of_nat n) (fprec Tdouble) (femax Tdouble)); try apply erefl.
simpl; rep_lia.
+
rewrite Rbasic_fun.Rabs_pos_eq.
apply RIneq.IZR_le; clear; lia.
apply RIneq.IZR_lt. simpl; rep_lia.
-
destruct H1 as [? _].
rewrite <- H1 in H2.
destruct (BofZ_exact (fprec Tdouble) (femax Tdouble) (fprec_gt_0 Tdouble) (fprec_lt_femax Tdouble) (Z.of_nat n)
  ltac:(simpl; unfold Z.pow_pos; simpl; rep_lia)) as [? _].
Lra.lra.
Qed.

Lemma Rabs_round_range: forall x n,
   Z.of_nat n <= Int.max_signed ->
  (0 <= x <= IZR (Z.of_nat n))%R ->
  (Rbasic_fun.Rabs (Generic_fmt.round Zaux.radix2 (SpecFloat.fexp (fprec Tdouble) (femax Tdouble)) (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) x) <
  bpow Zaux.radix2 (femax Tdouble))%R.
Proof.
intros.
pose proof (round_between_nats x n H H0).
set (x' := Generic_fmt.round _ _ _ x) in H1|-*. clearbody x'.
clear x H0.
simpl bpow.
destruct H1.
rewrite Rbasic_fun.Rabs_pos_eq; auto.
eapply RIneq.Rle_lt_trans. apply H1.
apply RIneq.IZR_lt.
rep_lia.
Qed.

End RDEF.

Lemma Fle_Zconst: forall [t] (i j: Z), 
   (   - 2 ^ (fprec t)  <= i <= j)%Z -> 
    (j <= 2 ^ (fprec t)) -> 
 is_true (BCMP Gt false (Zconst t i) (Zconst t j)).
Proof.
intros.
destruct (BofZ_exact  (fprec t) (femax t) (fprec_gt_0 t) (fprec_lt_femax t) i ltac:(lia)) as [? [? _]].
destruct (BofZ_exact  (fprec t) (femax t) (fprec_gt_0 t) (fprec_lt_femax t) j ltac:(lia)) as [? [? _]].
unfold Zconst; rewrite (proof_irr (Pos2Z.is_pos (fprecp t)) (fprec_gt_0 t)).
rewrite BCMP_eq; auto.
rewrite H1 H3.
apply Rle_bool_true.
apply RIneq.IZR_le.
destruct H; auto.
Qed.

Lemma BFLOOR_le: forall (x: ftype Tdouble), 
       is_true (Binary.is_finite x) -> is_true (BCMP Gt false (BFLOOR x) x).
Proof.
intros.
unfold BFLOOR.
rewrite H.
pose proof BinarySingleNaN.Bnearbyint_correct _ _ (fprec_lt_femax Tdouble) BinarySingleNaN.mode_DN
   (Binary.B2BSN (fprec Tdouble) (femax Tdouble) x).
destruct H0 as [? [? _]].
assert (BinarySingleNaN.is_finite (Binary.B2BSN (fprec Tdouble) (femax Tdouble) x) = true).
destruct x; try discriminate; auto.
rewrite H2 in H1.
set u := BinarySingleNaN.Bnearbyint _ _ in H0,H1|-*. clearbody u.
rewrite FIX.round_FIX_IZR in H0.
unfold BCMP.
unfold extend_comp.
unfold Binary.Bcompare.
rewrite Binary.B2BSN_BSN2B.
rewrite BinarySingleNaN.Bcompare_correct; auto.
rewrite Binary.B2R_B2BSN.
rewrite H0.
rewrite Binary.B2R_B2BSN.
unfold BinarySingleNaN.round_mode.
destruct (Rcompare _ _) eqn:?H; auto.
pose proof Zfloor_lb (Binary.B2R _ _ x).
apply Rcompare_not_Gt in H4.
congruence.
Qed.

Lemma BFLOOR_le': forall (i: Z) (x: ftype Tdouble), 
    is_true (Binary.is_finite x) ->
    - 2 ^ fprec Tdouble <= i <= 2 ^ fprec Tdouble ->
    is_true (Zconst Tdouble i <= x)%F64 ->
   is_true (Zconst Tdouble i <= BFLOOR x)%F64.
Proof.
intros * H REPi Hi.
assert (FINi: is_true (Binary.is_finite (Zconst Tdouble i))) by (apply BofZ_exact; auto).
unfold BFLOOR.
rewrite H.
unfold BCMP.
unfold extend_comp.
unfold Binary.Bcompare.
pose proof BinarySingleNaN.Bnearbyint_correct _ _ (fprec_lt_femax Tdouble) BinarySingleNaN.mode_DN
   (Binary.B2BSN (fprec Tdouble) (femax Tdouble) x).
destruct H0 as [? [? ?]].
assert (BinarySingleNaN.is_finite (Binary.B2BSN (fprec Tdouble) (femax Tdouble) x) = true).
destruct x; try discriminate; auto.
rewrite H3 in H1.
spec H2.
destruct (BinarySingleNaN.Bnearbyint BinarySingleNaN.mode_DN _); auto.
rewrite Binary.B2BSN_BSN2B.
rewrite BinarySingleNaN.Bcompare_correct; auto.
destruct (Zconst Tdouble i); try discriminate; simpl; auto.
rewrite Binary.B2R_B2BSN.
rewrite H0.
rewrite FIX.round_FIX_IZR.
rewrite Binary.B2R_B2BSN.
unfold BinarySingleNaN.round_mode.
assert (Rdefinitions.Rle (Binary.B2R (fprec Tdouble) (femax Tdouble) (Zconst Tdouble i))
      (Rdefinitions.IZR (Zfloor (Binary.B2R (fprec Tdouble) (femax Tdouble) x)))).
2: apply Rcompare_not_Gt in H4; destruct (Rcompare _ _); try congruence.
assert (Rdefinitions.Rle (Binary.B2R (fprec Tdouble) (femax Tdouble) (Zconst Tdouble i))
        (Binary.B2R (fprec Tdouble) (femax Tdouble) x)). {
  unfold BCMP in Hi.
  unfold extend_comp in Hi.
  rewrite Binary.Bcompare_correct in Hi; auto.
  apply Rcompare_not_Gt_inv.
  destruct (Rcompare _ _); auto; try discriminate.
}
clear Hi.
unfold Zconst in *.
destruct (BofZ_exact _ _ (fprec_gt_0 Tdouble) (fprec_lt_femax Tdouble) i REPi) as [? _].
rewrite (proof_irr (Pos2Z.is_pos (fprecp Tdouble) )(fprec_gt_0 Tdouble)) in H4|-*.
rewrite H5 in H4|-*.
pose proof Zfloor_lub _ _ H4.
apply RIneq.IZR_le; auto.
Qed.

Lemma BFLOOR_finite: forall x, is_true (Binary.is_finite x) -> is_true (Binary.is_finite (BFLOOR x)).
Proof.
intros.
unfold BFLOOR.
rewrite H.
rewrite Binary.is_finite_BSN2B.
decompose [and] ( BinarySingleNaN.Bnearbyint_correct _ _ (fprec_lt_femax Tdouble)
     BinarySingleNaN.mode_DN
        (Binary.B2BSN (fprec Tdouble) (femax Tdouble) x)).
rewrite H2.
rewrite Binary.is_finite_B2BSN.
auto.
Qed.

Definition Bexp : ftype Tdouble -> ftype Tdouble := FPCore.ff_func VSTlib.spec_math.MF.exp.

Lemma forallb_rev: forall {A} (f: A -> bool) (al: list A), forallb f (rev al) = forallb f al.
induction al.
reflexivity.
change (cons a al) with ([::a]++al).
rewrite rev_cat.
simpl.
rewrite forallb_app IHal.
simpl.
destruct (forallb f al), (f a); tauto.
Qed.

Lemma Fle_trans: forall [t] (x y z: ftype t),
     is_true (BCMP Gt false x y) -> 
     is_true (BCMP Gt false y z) -> 
     is_true (BCMP Gt false x z).
Proof.
intros.
unfold BCMP in *.
destruct x; try destruct s; try discriminate;
destruct y; try destruct s; try discriminate;
destruct z; try destruct s; try discriminate; auto;
unfold extend_comp in *;
unfold Binary.Bcompare,BinarySingleNaN.Bcompare, BinarySingleNaN.B2SF, Binary.B2BSN, SpecFloat.SFcompare in *;
unfold CompOpp in *;
destruct (e ?= e3) eqn:?H; auto;
try apply Z.compare_eq in H1; subst.
-
destruct (e3?= e1) eqn:H2; auto;
try apply Z.compare_eq in H2; subst.
+
rewrite Z.compare_refl in H0.
destruct (PosDef.Pos.compare_cont Eq m m1) eqn:H1; auto.
apply nat_of_P_lt_Lt_compare_morphism in H1.
destruct (PosDef.Pos.compare_cont Eq m m0) eqn:H2.
*
apply Pcompare_Eq_eq in H2; subst.
rewrite nat_of_P_lt_Lt_compare_complement_morphism in H0; auto.
*
apply nat_of_P_lt_Lt_compare_morphism in H2; auto.
*
apply nat_of_P_gt_Gt_compare_morphism in H2.
destruct (PosDef.Pos.compare_cont Eq m0 m1) eqn:H3; try discriminate.
apply Pcompare_Eq_eq in H3; subst; lia.
apply nat_of_P_gt_Gt_compare_morphism in H3.
lia.
+
destruct (PosDef.Pos.compare_cont Eq m m1) eqn:H3; try discriminate; auto.
apply nat_of_P_lt_Lt_compare_morphism in H3.
destruct (IntDef.Z.compare e1 e3) eqn:?H; try discriminate.
try apply Z.compare_eq in H1; subst.
rewrite Z.compare_refl in H2; discriminate.
rewrite Z.compare_gt_iff in H2.
rewrite Z.compare_gt_iff in H1. lia.
-
destruct (IntDef.Z.compare e1 e3) eqn:?H; try discriminate.
apply Z.compare_eq in H2; subst.
destruct (IntDef.Z.compare e e3) eqn:?H; try discriminate.
destruct (IntDef.Z.compare e e1) eqn:?H; try discriminate.
apply Z.compare_eq in H3; subst.
congruence.
pose proof Zcompare_Gt_trans _ _ _ H3 H2.
congruence.
-
destruct (IntDef.Z.compare e1 e3) eqn:?H; try discriminate.
apply Z.compare_eq in H1; subst.
rewrite Z.compare_refl in H.
destruct (PosDef.Pos.compare_cont Eq m m1) eqn:H3; try discriminate; auto.
destruct (PosDef.Pos.compare_cont Eq m m0) eqn:H4; try discriminate; auto.
apply Pcompare_Eq_eq in H4; subst.
rewrite H3 in H0. discriminate.
destruct (PosDef.Pos.compare_cont Eq m0 m1) eqn:H5; try discriminate; auto.
apply Pcompare_Eq_eq in H5; subst.
congruence.
apply nat_of_P_lt_Lt_compare_morphism in H5,H4.
apply nat_of_P_gt_Gt_compare_morphism in H3.
lia.
destruct (IntDef.Z.compare e3 e1) eqn:?H; try discriminate.
apply Z.compare_eq in H2; subst.
rewrite Z.compare_refl in H1; discriminate.
pose proof Zcompare_Lt_trans _ _ _ H1 H2.
rewrite Z.compare_refl in H3. inv H3.
-
destruct (IntDef.Z.compare e1 e3) eqn:?H; try discriminate.
apply Z.compare_eq in H2; subst.
rewrite H1 in H.
destruct (PosDef.Pos.compare_cont Eq m0 m1) eqn:H5; try discriminate; auto.
destruct (IntDef.Z.compare e e1) eqn:?H; try discriminate.
apply Z.compare_eq in H3; subst.
congruence.
pose proof Zcompare_Lt_trans _ _ _ H3 H2.
congruence.
Qed.


Lemma Fle_lt_trans: forall [t] (x y z: ftype t),
     is_true (BCMP Gt false x y) -> 
     is_true (BCMP Lt true y z) -> 
     is_true (BCMP Lt true x z).
Proof.
intros.
unfold BCMP in *.
destruct x; try destruct s; try discriminate;
destruct y; try destruct s; try discriminate;
destruct z; try destruct s; try discriminate; auto;
unfold extend_comp in *;
unfold Binary.Bcompare,BinarySingleNaN.Bcompare, BinarySingleNaN.B2SF, Binary.B2BSN, SpecFloat.SFcompare in *;
unfold CompOpp in *;
destruct (e ?= e3) eqn:?H; auto;
try apply Z.compare_eq in H1; subst.
-
destruct (e3?= e1) eqn:H2; auto;
try apply Z.compare_eq in H2; subst.
+
rewrite Z.compare_refl in H0.
destruct (PosDef.Pos.compare_cont Eq m m1) eqn:H1; auto.
*
apply Pcompare_Eq_eq in H1; subst.
destruct (PosDef.Pos.compare_cont Eq m0 m1) eqn:H3; auto.
--
destruct (PosDef.Pos.compare_cont Eq m1 m0) eqn:H4; auto.
apply Pcompare_Eq_eq in H4; subst.
rewrite Pos.compare_cont_refl in H3. discriminate.
apply nat_of_P_gt_Gt_compare_morphism in H4, H3.
lia.
*
destruct (PosDef.Pos.compare_cont Eq m m0) eqn:H4; auto.
apply Pcompare_Eq_eq in H4; subst.
destruct (PosDef.Pos.compare_cont Eq m0 m1) eqn:H3; auto; try discriminate.
destruct (PosDef.Pos.compare_cont Eq m0 m1) eqn:H3; auto; try discriminate.
apply nat_of_P_gt_Gt_compare_morphism in H4, H3.
apply nat_of_P_lt_Lt_compare_morphism in H1.
lia.
+
destruct (PosDef.Pos.compare_cont Eq m m1) eqn:H3; try discriminate; auto.
apply Pcompare_Eq_eq in H3; subst.
apply Zcompare_Gt_Lt_antisym in H2. rewrite H2 in H0; auto.
apply Zcompare_Gt_Lt_antisym in H2. rewrite H2 in H0; auto.
-
destruct (IntDef.Z.compare e1 e3) eqn:?H; try discriminate.
apply Z.compare_eq in H2; subst.
rewrite H1 in H; auto.
apply Zcompare_Gt_Lt_antisym in H2.
rewrite (Zcompare_Lt_trans _ _ _ H1 H2) in H; auto.
-
destruct (IntDef.Z.compare e1 e3) eqn:?H; try discriminate.
+
apply Z.compare_eq in H1; subst.
rewrite Z.compare_refl in H.
destruct (PosDef.Pos.compare_cont Eq m0 m1) eqn:H5; try discriminate; auto.
destruct (PosDef.Pos.compare_cont Eq m m0) eqn:H4; try discriminate; auto.
apply Pcompare_Eq_eq in H4; subst.
rewrite H5; auto.
apply nat_of_P_lt_Lt_compare_morphism in H5,H4.
destruct (PosDef.Pos.compare_cont Eq m m1) eqn:H2; auto.
apply Pcompare_Eq_eq in H2; subst.
lia.
apply nat_of_P_gt_Gt_compare_morphism in H2.
lia.
+
apply Zcompare_Gt_Lt_antisym in H1.
rewrite H1 in H.
auto.
-
destruct (e ?= e1) eqn:H2; auto.
apply Z.compare_eq in H2. subst e1.
rewrite H1 in H0; auto.
destruct (e1 ?= e3) eqn:H3; auto.
apply Z.compare_eq in H3. subst e1.
congruence.
rewrite Z.compare_lt_iff in H2.
rewrite Z.compare_lt_iff in H3.
rewrite Z.compare_gt_iff in H1.
lia.
Qed.

Lemma BCMP_swap_Gt_Lt: forall {t} (x y: ftype t), BCMP Gt true x y = BCMP Lt true y x.
Proof.
intros.
unfold BCMP, extend_comp.
rewrite Binary.Bcompare_swap.
destruct (Binary.Bcompare _ _ y x); auto.
destruct c; auto.
Qed.

Section RDEF.
Import Rdefinitions.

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
apply (Rabs_round_range d 1). clear; rep_lia. apply Hd.
assert (H3: (0 <= Generic_fmt.round Zaux.radix2 (SpecFloat.fexp prec emax) (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) d <= 1)%R). {
 clearbody d; clear - Hd.
 change 1%R with (IZR (Z.of_nat 1)).
 apply round_between_nats; auto. clear; rep_lia. 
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
   { clearbody d''; clear - Hd'' H1 .  apply (Rabs_round_range d'' Nbg). rep_lia.  auto. }
destruct H0 as [EQy [FINy SIGNy]].
change (Binary.Bmult _ _ _ _ _ _ _ _) with y in EQy, FINy, SIGNy.
rewrite FINd FINk FINbg /= in FINy.
split; auto.
rewrite {}EQy.
clearbody d'. clear EQd Hd d.
clearbody d''.
clear - Hd'' H1.
apply round_between_nats; try rep_lia; auto.
Qed.

End RDEF.

Ltac is_float_const A := 
   lazymatch A with
   | Zconst _ _ => idtac 
   | Float.of_bits _  => idtac
   | b64_B754_finite _ _ _ _ => idtac 
   end.

Ltac equal_float_constants :=
lazymatch goal with |- @eq ?t ?A ?B =>
  let t' := eval hnf in t in 
  lazymatch t' with Binary.binary_float _ _ => idtac 
  | _ => fail "Ltac equal_float_constants works only on equalities of type binary_float, instead got" t
  end;
  is_float_const A;
  is_float_const B;
  with_strategy transparent [Float.of_bits]
      (let a := eval hnf in A in let b := eval hnf in B in change (a=b));
   try solve [f_equal; apply proof_irr];
   fail "Ltac equal_float_constants found seemingly unequal values" A "and" B
 | |- _ => fail "Ltac equal_float_constants works only on equalities of type binary_float"
end.

Lemma Float_to_int_e: forall x i, Float.to_int x = Some i -> SeparationLogic.Zoffloat x = Some (Int.signed i).
Proof.
intros.
with_strategy transparent [Float.to_int] unfold Float.to_int in H.
unfold SeparationLogic.Zoffloat.
destruct x; try discriminate.
inv H. reflexivity.
unfold lib.IEEE754_extra.ZofB_range, lib.IEEE754_extra.ZofB in H.
destruct e;  destruct (_ && _)%bool  eqn:H0; try destruct s; inv H;
 try (rewrite andb_true_iff in H0; destruct H0); simpl in *;
rewrite Int.signed_repr; auto; try rep_lia.
Qed.

Lemma Float_of_int_e: forall k,
  Int.min_signed <= k <= Int.max_signed ->
  Float.of_int (Int.repr k) = Zconst Tdouble k.
Proof. 
 intros.
  with_strategy transparent [Float.of_int] unfold Float.of_int;
 rewrite Int.signed_repr; try rep_lia;
  unfold Zconst;  unfold lib.IEEE754_extra.BofZ, BofZ; f_equal; auto.
Qed.

Ltac prove_float_exprs_equal :=   
repeat first [ simple apply eq_refl
                   | simple apply f_equal2
                   | simple apply f_equal
                   | apply (f_equal2 (@BPLUS nans Tdouble))
                   | apply (f_equal2 (@BMINUS nans Tdouble))
                   | apply (f_equal2 (@BMULT nans Tdouble))
                   | apply (f_equal2 (@BDIV nans Tdouble))
                   | apply (f_equal (@BOPP nans Tdouble))
                   | simple apply Float_of_int_e; rep_lia
                   | equal_float_constants
                   | reflexivity
                   ].


Lemma Float_to_int_i_aux: 
 forall (x : ftype Tdouble),
  Binary.is_finite x = true ->
  Rle (IZR (- (2147483648))) (FT2R x) /\
  Rle (FT2R x) (IZR (2147483648 - 1)) ->
  lib.IEEE754_extra.ZofB_range 53 1024 x (- (2147483648)) (2147483648 - 1) =
  Some (Binary.Btrunc (fprec Tdouble) (femax Tdouble) x).
Proof.
intros.
unfold lib.IEEE754_extra.ZofB_range.
change lib.IEEE754_extra.ZofB with ZofB.
destruct x; try discriminate H; try reflexivity.
clear H.
rewrite ZofB_correct.
simpl Binary.is_finite. cbv match.
unfold FT2R in H0.
set (x := Binary.B2R _ _ _) in *.
match goal with |- context [andb ?A ?B] => assert (andb A B = true) end.
-
destruct H0.
rewrite andb_true_iff; split.
+ clear H0. apply Zaux.Zle_bool_true.
apply Zfloor_lub in H.
unfold Ztrunc.
destruct (Rlt_bool x 0) eqn:?H; auto.
transitivity (Zfloor x); auto.
destruct (RIneq.Req_dec_T  (IZR (Zfloor x)) x ).
*
apply RIneq.le_IZR.
rewrite e1.
apply Zceil_ub.
*
change Zfloor with Raux.Zfloor in n|-*.
rewrite Zceil_floor_neq. assumption. lia.
+
clear H.  apply Zaux.Zle_bool_true.
unfold  Ztrunc.
destruct (Rlt_bool x 0) eqn:?H; auto.
apply Zceil_glb. auto.
apply RIneq.le_IZR.
eapply RIneq.Rle_trans.
apply Zfloor_lb.
auto.
-
rewrite H.
f_equal.
apply RIneq.eq_IZR.
etransitivity.
2: symmetry; apply Binary.Btrunc_correct.
2: apply fprec_lt_femax.
symmetry; apply FIX.round_FIX_IZR.
Qed.

Lemma Float_to_int_i: forall x: ftype Tdouble,
  Binary.is_finite x = true ->
  Rle (IZR Int.min_signed) (FT2R x) /\
              Rle (FT2R x) (IZR Int.max_signed) ->
 Float.to_int x = Some (Int.repr (Binary.Btrunc (fprec Tdouble) (femax Tdouble) x)).
Proof.
intros.
with_strategy transparent [Float.to_int] unfold Float.to_int.
unfold Int.min_signed , Int.max_signed in *.
let z := constr:(Int.half_modulus) in let z' := eval compute in z in change z with z' in *.
rewrite (Float_to_int_i_aux x H H0).
auto.
Qed.

Lemma Binary_Btrunc_Zoffloat: forall x i, SeparationLogic.Zoffloat x = Some i -> Binary.Btrunc _ _ x = i.
Proof.
intros.
unfold SeparationLogic.Zoffloat in H.
destruct x; try discriminate.
inv H; reflexivity.
apply RIneq.eq_IZR.
etransitivity.
apply Binary.Btrunc_correct. apply (fprec_lt_femax Tdouble).
rewrite FIX.round_FIX_IZR.
f_equal.
simpl.
unfold Defs.F2R; simpl.
destruct e; inv H; simpl.
-
simpl.
rewrite RIneq.Rmult_1_r.
unfold SpecFloat.cond_Zopp.
unfold Ztrunc.
destruct s; simpl.
rewrite Rlt_bool_true.
2: apply Zceil_IZR.
unfold IZR.
pose proof (RIneq.IPR_gt_0 m); Lra.lra.
rewrite Rlt_bool_false.
2: apply Zfloor_IZR.
unfold IZR.
pose proof (RIneq.IPR_gt_0 m); Lra.lra.
-
rewrite <- RIneq.mult_IZR.
rewrite Ztrunc_IZR.
reflexivity.
-
pose proof Zpow_facts.Zpower_pos_pos 2 p ltac:(lia).
destruct (Z.pow_pos 2 p); try lia. clear H.
pose proof BinInt.Z.pos_div_eucl_bound m (Z.pos p0) ltac:(lia).
pose proof Z.pos_div_eucl_eq m (Z.pos p0) ltac:(lia).
destruct (Z.pos_div_eucl m (Z.pos p0)).
simpl in H.
assert (0 <= z) by nia.
rewrite H0; clear H0 m e0.
simpl in H.
destruct s; simpl.
+ rewrite RIneq.opp_IZR. rewrite <- RIneq.Ropp_mult_distr_l. 
rewrite Ztrunc_opp.
f_equal.
etransitivity.
apply Ztrunc_div.
lia.
rewrite Z.quot_add_l; try lia.
rewrite Z.quot_small; try lia.
+
etransitivity.
apply Ztrunc_div.
lia.
rewrite Z.quot_add_l; try lia.
rewrite Z.quot_small; try lia.
Qed.

Lemma Btrunc_BFLOOR_range:
  forall a N,
  Z.of_nat (S N) < Int.max_signed ->
  Binary.is_finite a = true ->
  Datatypes.is_true (0 <= a)%F64 /\ Datatypes.is_true (a <= Zconst Tdouble (Z.of_nat N))%F64 ->
 (0 <= Binary.Btrunc (fprec Tdouble) (femax Tdouble) (BFLOOR a) < Z.of_nat (S N)).
Proof.
intros.
assert (H2 := BFLOOR_finite _ H0).
assert (H3 := BFLOOR_le _ H0).
assert (H4 :=  BFLOOR_le' 0 _ H0 ltac:(clear; simpl; lia) (proj1 H1)).
apply Btrunc_range_pos'; auto; try lia.
split; auto.
destruct H1 as [_ H1].
rewrite BCMP_Rle in H1,H3,H4; try (auto; apply is_finite_Zconst; clear - H; simpl; rep_lia).
rewrite BCMP_Rlt; try (auto; apply is_finite_Zconst; clear - H; simpl; rep_lia).
 change (@Binary.B2R _ _) with (@FT2R Tdouble) in H1,H3,H4|-*.
rewrite FT2R_Zconst in H1|-*; auto; [ clear - H; simpl; rep_lia | ] .
apply RIneq.Rle_lt_trans with (FT2R a); try assumption.
2: eapply RIneq.Rle_lt_trans ; try eassumption.
2: rewrite FT2R_Zconst; try (auto; clear - H; simpl; rep_lia).
2: apply RIneq.IZR_lt; lia.
apply BCMP_Rle; auto.
Qed.

Lemma Float_to_int_BFLOOR: 
 forall (N: nat) (a: ftype Tdouble)
  (Ht : Z.of_nat (S N) < Int.max_signed)
  (H : Binary.is_finite a = true)
  (H0 : Datatypes.is_true (0 <= a)%F64)
  (H1 : Datatypes.is_true (a <= Zconst Tdouble (Z.of_nat N))%F64),
 Float.to_int (BFLOOR a) = Some (Int.repr (Binary.Btrunc _ _ (BFLOOR a))).
Proof.
intros.
  assert (H2 := BFLOOR_finite _ H).
  assert (H3 := BFLOOR_le _ H).
  assert (H4 :=  BFLOOR_le' 0 _ H ltac:(clear; simpl; lia) H0).
  rewrite BCMP_Rle in H0,H1,H3,H4; try (auto; apply is_finite_Zconst; clear - Ht; simpl; rep_lia).
  change (@Binary.B2R _ _) with (@FT2R Tdouble) in *.  
  apply Float_to_int_i; auto.
  split.
  - apply RIneq.Rle_trans with (FT2R (Zconst Tdouble 0)).
    apply RIneq.IZR_le; clear; rep_lia.
    apply BCMP_Rle; auto.
  - apply RIneq.Rle_trans with (FT2R a); try assumption.
    apply BCMP_Rle; auto.
    apply RIneq.Rle_trans with (FT2R (Zconst Tdouble (Z.of_nat N))).
    apply BCMP_Rle; auto.
    apply is_finite_Zconst. simpl; clear - Ht; rep_lia.
    rewrite FT2R_Zconst; try (clear - Ht; simpl; rep_lia).
    apply RIneq.IZR_le.
    clear - Ht; rep_lia.    
Qed.


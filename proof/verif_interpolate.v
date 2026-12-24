Require Import VST.floyd.proofauto.
From vcfloat Require Import FPStdCompCert FPStdLib.
From VSTlib Require Import spec_math spec_malloc.
From LAProof Require Import spec_densemat densemat_lemmas.
From CWA Require Import checker interpolate_model model spec_checker.

From mathcomp Require (*Import*) ssreflect ssrbool ssrfun eqtype ssrnat seq choice.
From mathcomp Require (*Import*) fintype finfun bigop finset fingroup perm order.
From mathcomp Require (*Import*) div ssralg countalg finalg zmodp matrix.
From mathcomp.zify Require Import ssrZ zify.
Import fintype matrix.

Require LAProof.accuracy_proofs.export.
Module F := LAProof.accuracy_proofs.mv_mathcomp.F.
Require Import CWA.float_lemmas.
Import Pmodel.

(** Now we undo all the settings that mathcomp has modified *)
Unset Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Set Bullet Behavior "Strict Subproofs".

Open Scope logic.

Lemma body_range2pi: semax_body Vprog Gprog f_range2pi range2pi_spec.
Proof.
start_function.
forward_call.
forward.
entailer!!.
f_equal.
unfold range2pi, L, M_PI.
prove_float_exprs_equal.
Qed.

Lemma body_wrap: semax_body Vprog Gprog f_wrap wrap_spec.
Proof.
start_function.
forward_call.
forward.
entailer!!.
f_equal.
unfold wrap, M_PI.
with_strategy opaque [range2pi] prove_float_exprs_equal.
Qed.

Lemma body_interpolate: semax_body Vprog Gprog f_interpolate interpolate_spec.
Proof.
start_function.
assert (Hk := ltn_ord k).
repeat change (Z.pos (_ ?i)) with (Z.of_nat (S i)).
forward.
rewrite ?sub_repr.
change Float.div with (@BDIV _ Tdouble).
change Float.mul with (@BMULT _ Tdouble).
rewrite ?Float_of_int_e by rep_lia.
rewrite ?inj_S.
unfold Z.succ at 1 2.
rewrite ?Z.add_simpl_r.
destruct (@interpolate_range Nfr Nt Hfr ltac:(lia) k) as [H [H0 H1]].
set (a := BMULT  _ _) in H,H0,H1|-*.
assert (Hj0 := Btrunc_BFLOOR_range _ _ Ht H (conj H0 H1)).
forward_call.
forward. { entailer!!.
      erewrite Float_to_int_e; [  | apply  (Float_to_int_BFLOOR Nt)];
     try eassumption;  apply andp_right; apply prop_right;  clear;  rep_lia.
}
unfold sem_cast; simpl. rewrite (Float_to_int_BFLOOR Nt) by auto; simpl force_val.
set (j := Binary.Btrunc _ _ _) in Hj0|-*.
assert (Hj: Datatypes.is_true (ssrnat.leq (S (Z.to_nat j)) (S Nt))) by lia.
forward_densematn_get (map_mx Some y) (@ord0 0) (Ordinal Hj) yp sh (y ord0 (Ordinal Hj)).
  entailer!!. simpl. rewrite Z2Nat.id; auto; lia. apply mxE.
forward_if.
-
assert (Hj1: Datatypes.is_true (ssrnat.leq (S (Z.to_nat  (j+1))) (S Nt))) by lia.
forward_densematn_get (map_mx Some y) (@ord0 0) (Ordinal Hj1)  yp sh (y ord0 (Ordinal Hj1)).
  entailer!!. simpl. rewrite Z2Nat.id; auto; lia. apply mxE.
forward.
clear H6 H5 H4 H3 PNyp.
apply prop_right.
simpl. f_equal.
unfold Fmodel.interpolate.
fold a.
unfold Fmodel.interpolate_array.
set (F := fun _: _ = false => _). clearbody F. simpl in F.
rewrite ?Float_of_int_e by rep_lia.
change (Binary.Btrunc _ _ _) with j. 
change Float.sub with (@BMINUS _ Tdouble).
change Float.mul with (@BMULT _ Tdouble).
change Float.add with (@BPLUS _ Tdouble).
replace (Ordinal (interpolate_array_aux Nt j)) with (Ordinal Hj) by (apply ord_inj; simpl; lia).
set (u := (_ * _)%F64). clearbody u.
set (v := (a - _ )%F64). clearbody v.
clear - H2.
set (b := ssrnat.leq _ _).
assert (b = true) by lia.
clearbody a.
clear - H.
set (w := fun_of_matrix y ord0). clearbody w.
clear - H.
simpl in w.
subst b.
set (G := fun _ => _).
transitivity (G H).
subst G. simpl. 
f_equal. f_equal. f_equal. f_equal. proof_irr. auto.
clearbody G.
clear - H.
destruct (ssrnat.leq _ _); f_equal.
apply proof_irr.
discriminate.
-
assert (j= Z.of_nat Nt) by lia.
clear H2 Hj0.
forward.
apply prop_right.
simpl. f_equal.
unfold Fmodel.interpolate.
fold a.
set (Haux := Fmodel.interpolate_aux _ _ _). 
replace Haux with H by apply proof_irr.
clear Haux. clear H6 H5 H4 H2 PNyp.
unfold Fmodel.interpolate_array.
set (j := Binary.Btrunc _ _ _) in *.
set (Haux := interpolate_array_aux _ _).  clearbody Haux. simpl in Haux. 
assert (Ordinal Haux = Ordinal Hj)
  by (apply ord_inj; simpl;  lia).
set (u := Ordinal Haux) in H2|-*.
clearbody u. subst u.
set (u := fun_of_matrix y ord0 _).  clearbody u. simpl in u.
set (b := ssrnat.leq _ _).
assert (b = false) by lia.
set (F := fun _ => _). clearbody F.
clearbody a.
clear - H2.
destruct b; auto; discriminate.
Qed.


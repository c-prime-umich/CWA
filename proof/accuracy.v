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
  forall x y : R, lo <= x <= hi -> lo <= y <= hi ->  (`|f x - f y| <= K * `|x - y|).

Lemma lipschitz_i f lo hi K:
  (forall x y,  lo <= x <= y -> y <= hi ->  (`|f x - f y| <= K * (y - x))) ->
  lipschitz f lo hi K.
Proof.
intros H x y H0 H1.
destruct (x <= y) eqn:?H.
- rewrite (@ler0_norm _ (x-y)); try lra. rewrite opprB. apply H; lra.
- rewrite (@ger0_norm _ (x-y)); try lra. rewrite distrC. apply H; try lra.
Qed.

Definition array_diffbound [n: nat] (y: 'rV[R]_n.+1) (b: R) := 
  forall i: 'I_n, `| y ord0 (inord i) - y ord0 (inord (i+1)) |  <= b.


Lemma int2nat_add: forall i j : int , 0 <= i -> 0 <= j -> int2nat (i+j) = int2nat i + int2nat j.
Proof.
intros.
destruct i,j; try discriminate.
reflexivity.
Qed.

Lemma interpolate_array_lipschitz_aux1: 
 forall [n: nat] (v0 : 'rV_n.+1) (b : R) (Hbound : array_diffbound v0 b)
   (x: R) (Hx: 0 <= x <= n%:R),
 `|interpolate_array_alt v0 x - v0 ord0 (inord (int2nat (Num.ceil x)))| <= b * ((Num.ceil x)%:~R - x).
Proof.
intros.
rewrite /interpolate_array_alt.
assert (H: 0 <= Num.ceil x) by (rewrite ceil_ge0; lra).
assert (H0: Num.ceil x <= n%:R) by (rewrite ceil_le_int; lra).
assert (Hc: (int2nat (Num.ceil x) < n.+1)%N) by (unfold int2nat; destruct (Num.ceil x); lia).
replace (inord (int2nat (Num.ceil x))) with (Ordinal Hc);
  [ |  apply ord_inj; simpl; rewrite inordK; auto].
assert (Hi: (minn (int2nat (Num.floor x)) n < n.+1)%N) by lia.
replace (Ordinal (interpolate_array_aux_alt n (int2nat (Num.floor x)))) with (Ordinal Hi)
 by (apply ord_inj; auto).
set i := int2nat (Num.floor x) in H|-*.
assert (Hi1:  (minn (i.+1) n < n.+1)%N) by lia.
replace (Ordinal  (interpolate_array_aux_alt n (int2nat (Num.floor x+1)))) with (Ordinal Hi1).
2:{ apply ord_inj; simpl. f_equal.
 rewrite int2nat_add; try lia. rewrite floor_ge0. lra.
 fold i. simpl. lia.
}
destruct (i<n)%N eqn:?Hin.
-
specialize (Hbound (Ordinal Hin)).
simpl in Hbound.
replace (Ordinal Hi) with (@inord n i)
  by (apply ord_inj; rewrite inordK; simpl; lia).
replace (Ordinal Hi1) with (@inord n (i+1))
  by (apply ord_inj; rewrite inordK; simpl; lia).
set e := fun_of_matrix v0 ord0 (inord i) in Hbound|-*.
set f := fun_of_matrix v0 ord0 (inord _) in Hbound|-*.
destruct (x==n%:R) eqn:?Hxn; [ | destruct (Num.floor x == Num.ceil x) eqn:?H].
+
move :Hxn => /eqP Hxn; subst x.
assert (@Num.ceil R n%:R == Posz n) by (rewrite ceil_eq; lra).
set u := @Num.ceil R n%:R in Hc H0 H H1|-*.
clearbody u. move :H1 => /eqP H1; subst u.
fold i in Hi.
simpl in Hc.
replace (Ordinal _) with (@inord n  i)
  by (apply ord_inj; rewrite inordK; simpl; lia).
replace (Ordinal _) with (@inord n  n)
  by (apply ord_inj; rewrite inordK; simpl; lia).
fold e. unfold intmul.
assert (i== n)%N. {
 rewrite /i. clear - n.
 assert (@Num.floor R n%:R = n). {
   apply /eqP. rewrite floor_eq intrD1. 
   unfold intmul. lra.
 } rewrite H. simpl.
 apply eq_refl.
 }
 move :H1 => /eqP H1; subst i.
 replace (@inord n n) with (@inord n (int2nat (@Num.floor R n%:R))).
  2: apply ord_inj; rewrite ?inordK; lia.
 change (fun_of_matrix _ _ _) with e.
rewrite int2nat_add; lia.
+
  assert (Hxx: (Num.floor x)%:~R = x) by admit.
   revert H0 Hc.
     move :H1 => /eqP H1; rewrite -H1 => H0 Hc.
    replace (Ordinal Hc) with (@inord n i).
    2: apply ord_inj; simpl; rewrite inordK; lia.
    set k := Ordinal Hi. replace k with (@inord n i); subst k.
    2: apply ord_inj; simpl; rewrite inordK; lia.
  fold e.
  set u := (_ - x). replace u with (1:R) by admit. clear u.
   rewrite Hxx. 
 replace (_ + _ - _) with ((x-i%:R)*f); [ | lra].
 rewrite /i.
  destruct (Num.floor x) as [k | k]; simpl. rewrite -Hxx.
  rewrite /intmul. replace (_ * f) with( 0:R) by lra.
  rewrite normr0. lra.
  rewrite -Hxx. rewrite /intmul. 
  clear - Hxx Hx. clearbody f. clear i.
   assert (k=0) by admit.
   subst k. assert ((1 *- 0.+1 - 0)*f = 0) by lra. rewrite H.
  rewrite normr0. lra.
+ 
 replace (Ordinal Hc) with (@inord n (i+1)) by admit.
 set k := Ordinal Hi.
replace k with (@inord n i)
  by (apply ord_inj; rewrite inordK; simpl; lia). clear k.
 fold f. rewrite int2nat_add; try lia. rewrite floor_ge0; lra.
  fold i.
  assert (Num.ceil x = Num.floor x + 1) by admit.
  rewrite H2.
 rewrite intrD1.
 replace ((Num.floor x)%:~R) with ((i%:R):R) by admit.
 change (Z.to_nat 1) with (S O).
 rewrite natrD.
set u := ((i%:R + 1 - x) * e + (x - i%:R) * f - f).
replace u with ((i%:R+1-x)* (e - f)) by (subst u; lra).
clear u.
set u := (i%:R+1-x).
rewrite mulrC.
assert (0 <= u) by admit.
clearbody u. clearbody e. clearbody f.
clear - H3 Hbound. simpl in *.
rewrite normrM.
rewrite (ger0_norm H3).
apply ler_pM; auto.
Admitted.


Lemma interpolate_array_lipschitz: forall [n: nat]
  (v: 'rV[R]_n.+1)
  (b: R)   (Hbound: array_diffbound v b),
   lipschitz (interpolate_array v) 0 n%:R b.
Proof.
intros.
rewrite interpolate_array_eq.
apply lipschitz_i.
intros x y Hx Hy.
destruct (x <= (Num.floor y)%:~R) eqn:?H.
-
assert (H': Num.ceil x <= Num.floor y) by (rewrite ceil_le_int //).
pose k := absz (Num.floor y - Num.ceil x).
pose e := (Num.ceil x)%:~R - x.
pose f := y - (Num.floor y)%:~R.
assert (y - x = e + k%:R + f). {
  clear - Hx H H'. simpl in *.
  subst k e f.
  rewrite natr_absz.
  have: (`|Num.floor y - Num.ceil x| == Num.floor y - Num.ceil x).
  rewrite -ger0_def subr_ge0 //.
  move => /eqP H1.
  rewrite {}H1.
  lra.
}
rewrite H0.
rewrite mulrDr.
rewrite (mulrDr _ e).
apply /RleP; eapply RIneq.Rle_trans; apply /RleP.
apply (@ler_distD R R (v0 ord0 (inord (int2nat (Num.floor y))))).
apply lerD.
apply /RleP; eapply RIneq.Rle_trans; apply /RleP.
apply (@ler_distD R R (v0 ord0 (inord (int2nat (Num.ceil x))))).
apply lerD.
+
subst e.
assert (0 <= x <= n%:R) by lra.
clear dependent y. simpl in x.
apply interpolate_array_lipschitz_aux1; auto.
+
admit.
+
admit.
-
assert ((Num.floor x == Num.floor y) && (Num.ceil x == Num.ceil y)). {
 red  in Hx; rewrite andb_true_iff in Hx; destruct Hx as [_ Hxy]. clear - H Hxy.
 simpl in *.
 move :(real_floor_itv (num_real x)); rewrite intrD => RANGEx.
 move :(real_floor_itv (num_real y)); rewrite intrD => RANGEy.
 destruct ((Num.floor y)%:~R < x) eqn:?H.
 + 
 destruct (Num.floor y < Num.floor x) eqn:?H.
  rewrite floor_lt_int in H1. lra.
 destruct (Num.floor x < Num.floor y) eqn:?H.
  rewrite floor_lt_int in H2. lra.
  assert (Num.floor x == Num.floor y). lia.
  rewrite H3; simpl.
  clear H1 H2 H.
  move :H3 => /eqP H3.
  rewrite -H3 in H0 RANGEy.
  rewrite ?ceil_floor.
 set u := (_ \is a _); destruct u eqn:?H; subst u.
 rewrite intrEfloor in H. lra.
 simpl.
 rewrite H3.
 set u := (_ \is a _); destruct u eqn:?H; subst u;
 simpl; rewrite ?addr0; auto.
 exfalso.
 assert ((Num.floor x)%:~R == (Num.floor y)%:~R :>R) by (rewrite H3 //).
 move :H1;  rewrite intrEfloor => /eqP H1.
 rewrite H1 in H2. lra.
Admitted.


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

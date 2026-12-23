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

Lemma natmul_int2nat: forall x: int, 0 <= x -> 
  @natmul R 1 (int2nat x)  = (x%:~R).
Proof.
intros.
destruct x; try discriminate; auto.
Qed.

Lemma floor_natmul: forall n, @Num.floor R n%:R = int2nat n.
Proof.
intros.
apply /eqP.
rewrite real_floor_eq.
apply realn.
simpl.
lra.
Qed.

Lemma array_diffbound_iterated: 
forall [n : nat] (v0 : 'rV_n.+1)
 (b : Num.NumDomain.sort R)
 (Hbound : array_diffbound v0 b)
  (i  j : 'I_n.+1)
  (H0 : (i <= j)%N),
 is_true
  (`|fun_of_matrix v0 ord0 j - fun_of_matrix v0 ord0 i| <=  b * (j - i)%:R).
Proof.
intros.
destruct i as [i Hi].
destruct j as [j Hj].
simpl in H0.
set c := (j-i)%N.
assert (Hci: ((c+i)< n.+1)%N) by lia.
replace (Ordinal Hj) with (@inord n (c+i))
  by (apply ord_inj; rewrite inordK; simpl; lia).
replace (Ordinal Hi) with (@inord n i)
  by (apply ord_inj; rewrite inordK; simpl; lia).
clearbody c. clear j Hj H0 Hi.
induction c; intros.
-
rewrite /addn /=.
set u := fun_of_matrix _ _ _ - _.
replace u with (0:R) by (subst u; lra).
rewrite normr0.
lra.
-
red in Hbound.
assert (Hjc: (i+c < n)%N) by lia.
specialize (Hbound (Ordinal Hjc)).
specialize (IHc ltac:(lia)).
replace (b * c.+1%:R) with (b*c%:R + b) by lra.
apply /RleP; eapply RIneq.Rle_trans; apply /RleP.
apply (ler_distD (fun_of_matrix v0 ord0 (inord (i+c)))).
rewrite addrC.
apply lerD.
rewrite (addnC i). auto.
simpl in Hbound.
replace (c.+1+i)%N with (i+c+1) by lia.
rewrite distrC; auto.
Qed.


Lemma array_diffbound_iterated': 
forall (n : nat)
 (v0 : 'rV_n.+1)
 (b : Num.NumDomain.sort R)
 (Hbound : array_diffbound v0 b)
  (i  j : nat)
  (H0 : is_true (i <= j <= n)%N),
 is_true
  (`|fun_of_matrix v0 ord0 (inord j) - fun_of_matrix v0 ord0 (inord i)| <=  b * (j - i)%:R).
Proof.
intros.
pose proof (array_diffbound_iterated v0 _ Hbound) (@inord n i) (@inord n j).
rewrite ?inordK in H; lia.
Qed.

Lemma sub_diag: forall x: R, x-x=0.
Proof. intros; lra. Qed.

Lemma interpolate_array_exact: forall [n: nat]  (v: 'rV[R]_n.+1) (i: int),
 0 <= i <= n ->
 interpolate_array_alt v (i%:~R) = v ord0 (inord (int2nat i)).
Proof.
intros.
rewrite /interpolate_array_alt.
rewrite -natmul_int2nat; [lia | ].
rewrite floor_natmul.
simpl.
rewrite natrD.
replace (Ordinal (interpolate_array_aux_alt n (int2nat i))) with (@inord n (int2nat i)).
2:{ assert (int2nat i <= n)%N. destruct i; simpl in *; lia.
    apply ord_inj; simpl; rewrite inordK ?minnE; try lia.
}
lra.
Qed.

Lemma interpolate_array_aux: 
 forall [n: nat] (v: 'rV[R]_n.+1) (b: R) (Hbound: array_diffbound v b)
  (i: int) (Hi: (0 <= i < Posz n))
  (x y: R), i%:~R <= x <= y -> y <= (i+1)%:~R ->
  `|interpolate_array_alt v x - interpolate_array_alt v y| <= b * (y-x).
Proof.
intros.
destruct n. lia.
specialize (Hbound (inord (int2nat i))).
rewrite ?inordK in Hbound; try lia.
destruct i; simpl; lia.
assert (Ordinal (interpolate_array_aux_alt n.+1 (int2nat i)) = (inord (int2nat i)))
  by (apply ord_inj; simpl; rewrite inordK; try (destruct i; simpl; lia)).
assert (Ordinal (interpolate_array_aux_alt n.+1 (int2nat (i+1))) = (inord (int2nat i+1)))
  by (apply ord_inj; simpl; rewrite inordK; try (destruct i; simpl; lia)).
destruct (x<y) eqn:?H.
2:{ assert (x=y) by lra. subst y. rewrite ?sub_diag normr0. lra. }
assert (Num.floor x = i).
apply floor_def. lra.
destruct (y < (i+1)%:~R) eqn:Hy.
- (* y < i+1 *)
assert (Num.floor y = i).
apply floor_def; lra.
unfold interpolate_array_alt.
rewrite H4 H5 H1 H2.
assert (x <= (i+1)%:~R) by (pose proof (floor_itv x); lra).
assert (y <= (i+1)%:~R) by (pose proof (floor_itv y); lra).
rewrite int2nat_add; try lia.
set p := fun_of_matrix _ _ _ in Hbound|-*.
set q := fun_of_matrix _ _ _ in Hbound|-*.
clearbody p. clearbody q.
simpl in p,q. clear H1 H2 H4 H5.
set u := (_ + int2nat _)%:R. pose u' := ((i+1)%:~R):R.
replace u with u'; subst u u'.
  2: destruct i; simpl; auto; lia.
set u := (int2nat i)%:R. 
replace u with ((i%:~R):R). 2: destruct i; simpl; auto; lia. clear u.
set u := _ - _.
replace u with ((y-x)*(p-q)); subst u.
 2: lra.
rewrite normrM.
rewrite mulrC.
apply ler_pM; try lra; try apply normr_ge0.
rewrite ger0_norm; try lra.
- (* y = i+1 *)
assert (y = (i+1)%:~R) by lra.
subst y; clear Hy.
rewrite interpolate_array_exact. lia.
unfold interpolate_array_alt.
rewrite H4 H1 H2.
assert (x <= (i+1)%:~R) by (pose proof (floor_itv x); lra).
rewrite int2nat_add; try lia.
set p := fun_of_matrix _ _ _ in Hbound|-*.
set q := fun_of_matrix _ _ _ in Hbound|-*.
clearbody p. clearbody q.
simpl in p,q. clear H1 H2 H4.
set u := (_ + int2nat _)%:R. set u' := (i+1)%:~R.
replace u with u'; subst u u'.
  2: destruct i; simpl; auto; lia.
set u := (int2nat i)%:R. 
replace u with ((i%:~R):R). 2: destruct i; simpl; auto; lia. clear u.
set u := _ + _ - q.
replace u with (((i+1)%:~R - x)*(p-q)); subst u.
 2: lra.
rewrite normrM.
rewrite mulrC.
apply ler_pM; try lra; try apply normr_ge0.
rewrite ger0_norm; try lra.
Qed.

Lemma int2nat_sub: forall i j: int, 0 <= i <= j -> (int2nat j - int2nat i)%N = int2nat (j-i).
Proof.
intros.
assert (0 <= j-i) by lia.
destruct (j-i) eqn:?H; try lia.
destruct j eqn:?H; try lia.
destruct i eqn:?H ; try lia.
simpl.
lia.
Qed.


Lemma interpolate_array_lipschitz: forall [n: nat]
  (v: 'rV[R]_n.+1)
  (b: R)   (Hbound: array_diffbound v b),
   lipschitz (interpolate_array v) 0 n%:R b.
Proof.
intros.
rewrite interpolate_array_eq.
apply lipschitz_i.
intros x y Hx Hy. simpl in x,y.
assert (Hfloorx: 0 <= Num.floor x <= Posz n). {
 assert (0 <= Num.floor x) by (rewrite floor_ge0; lra).
 assert ((Num.floor x)%:~R <= (Posz n)%:~R) by (pose proof (floor_le x); lra).
 rewrite ler_int in H0. lra.
}
assert (Hfloory: 0 <= Num.floor y <= Posz n). {
 assert (0 <= Num.floor y) by (rewrite floor_ge0; lra).
 assert ((Num.floor y)%:~R <= (Posz n)%:~R) by (pose proof (floor_le y); lra).
 rewrite ler_int in H0. lra.
}
destruct (x < n%:R) eqn:Hxn. 2: {
 assert (x=n%:R) by lra. subst x. assert (y =n%:R) by lra. subst.
 rewrite ?sub_diag normr0 mulr0. clear; lra.
}
destruct (x <= (Num.floor y)%:~R) eqn:?H.
- (* x <= floor y *)
assert (H': Num.ceil x <= Num.floor y) by (rewrite ceil_le_int //).
pose k := int2nat (Num.floor y - Num.ceil x).
pose e := (Num.ceil x)%:~R - x.
pose f := y - (Num.floor y)%:~R.
assert (y - x = e + k%:R + f). {
  clear - Hx H H'. simpl in *.
  subst k e f.
  rewrite natmul_int2nat; try lia.
  lra.
}
rewrite H0.
rewrite mulrDr.
rewrite (mulrDr _ e).
apply /RleP; eapply RIneq.Rle_trans; apply /RleP.
apply (@ler_distD R R (interpolate_array_alt v0 (Num.floor y)%:~R)).
apply lerD.
apply /RleP; eapply RIneq.Rle_trans; apply /RleP.
apply (@ler_distD R R (interpolate_array_alt v0 (Num.ceil x)%:~R)).
apply lerD.
+
apply (interpolate_array_aux v0 _ Hbound (Num.floor x)).
* clear - Hfloorx Hxn. change (n%:R) with (((Posz n)%:~R):R) in Hxn. rewrite -floor_lt_int in Hxn. lra.
* rewrite (floor_le x) (ceil_ge x) //.
* rewrite ceil_floor. destruct (negb _); simpl; lra.
+
assert (Hceilx: 0 <= Num.ceil x). rewrite ceil_ge0; lra.
assert (Hceilx': (int2nat (Num.ceil x) <= n)%N). {
  clear - H' Hfloory Hceilx.
  rewrite -(@ler_int R) in H'.
  rewrite -(@ler_nat R).
  rewrite natmul_int2nat; auto.
  rewrite -(natmul_int2nat (Num.floor y)) in H'; auto. lra.
  destruct (Num.floor y); simpl in *; try lra. assert (n0 <= n)%N by lia. 
  rewrite -(@ler_nat R) in H. lra.
}

rewrite distrC.
pose proof array_diffbound_iterated v0 _ Hbound
   (inord (int2nat (Num.ceil x))) (inord (int2nat (Num.floor y))).
set k' := (nat_of_ord _ - _)%N in H1.
replace k with k'.
2:{
subst k k'.
rewrite ?inordK; rewrite -?(@ltr_nat R).
rewrite ltr_nat. clear - Hfloory. destruct (Num.floor y); simpl in *; lia.
rewrite ltr_nat; try lia.
rewrite int2nat_sub; try lia.
}
rewrite ?interpolate_array_exact; auto.
destruct (Num.ceil); simpl in Hceilx'; lia.
apply H1.
rewrite ?inordK; try lia.
clear - Hfloory; destruct (Num.floor y); simpl in *; lia.
clear - H' Hceilx. destruct (Num.ceil x), (Num.floor y); simpl in *; lia.
+
clear e H0 k. subst f. simpl in *.
destruct (Num.floor y < Posz n) eqn:?Hfloory''.
*
apply (interpolate_array_aux v0 _ Hbound (Num.floor y)).
destruct (Num.floor y); simpl in *; lia.
pose proof (@floor_le R y). lra.
pose proof (floor_itv y). lra.
*
assert (Num.floor y = Posz n) by (destruct (Num.floor y); simpl in *; lia).
assert (y = n%:R). {
 pose proof (@floor_le R y). rewrite H0 in H1. lra.
}
clear Hy Hfloory H0. subst y.
rewrite floor_natmul /= /intmul.
set u := _ - _; replace u with (0:R) by (subst u; lra); subst u.
set u := _ - _; replace u with (0:R) by (subst u; lra); subst u.
rewrite normr0. lra.
- (* x > floor y *)
apply interpolate_array_aux with (i:= Num.floor x); auto.
+ 
 rewrite floor_lt_int. change ((Posz n)%:~R) with ((n%:R):R). simpl. rewrite Hxn.
 red in Hfloorx; rewrite andb_true_iff in Hfloorx; destruct Hfloorx as [Hfloorx ]; rewrite Hfloorx //.
+ rewrite floor_le /=. lra.
+ clear - H. 
   assert ((Num.floor y)%:~R <= (Num.floor x)%:~R :>R).
   rewrite ler_int floor_ge_int; lra.
   move:(floor_itv y); lra.
Qed. 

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

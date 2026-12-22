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


(*
Lemma intmul_floor: forall (x: R), (Num.floor x)%:~R = x.
Proof.
intros.
apply /eqP.
Search Num.floor intmul.
*)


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
Lemma ceil_natmul: forall n, @Num.ceil R n%:R = int2nat n.
Proof.
intros.
apply /eqP.
rewrite real_ceil_eq.
apply realn.
simpl.
lra.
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
 destruct (x \is a Num.int_num) eqn:Hint.
 2: exfalso; move :(ceil_floor x); rewrite Hint /=; clear - H1; move :H1 => /eqP H1; 
            rewrite {}H1; set u := Num.ceil _; clearbody u; lia.
  assert (Hxx: (Num.floor x)%:~R = x) by (apply /eqP; rewrite -intrEfloor //).
   revert H0 Hc.
     move :H1 => /eqP H1; rewrite -H1 => H0 Hc.
    replace (Ordinal Hc) with (@inord n i).
    2: apply ord_inj; simpl; rewrite inordK; lia.
    set k := Ordinal Hi. replace k with (@inord n i); subst k.
    2: apply ord_inj; simpl; rewrite inordK; lia.
  fold e.
  set u := (_ - x).
  replace u with (1:R). 2: {
    clear - Hx Hxx. subst u. rewrite int2nat_add ?floor_ge0; try lra.
    rewrite natrD natmul_int2nat ?floor_ge0. lra.
     rewrite Hxx. rewrite natmul_int2nat; try lra.
  }
 clear u.
 rewrite Hxx. 
 replace (_ + _ - _) with ((x-i%:R)*f); [ | lra].
 rewrite /i.
  destruct (Num.floor x) as [k | k]; simpl. rewrite -Hxx.
  rewrite /intmul. replace (_ * f) with( 0:R) by lra.
  rewrite normr0. lra.
  rewrite -Hxx. rewrite /intmul. 
  clear - Hxx Hx. clearbody f. clear i.
   assert (k=0). {
    subst x.
    unfold intmul in Hx. rewrite oppr_ge0 in Hx.
    rewrite lern0 in Hx. lia.
  }
   subst k. assert ((1 *- 0.+1 - 0)*f = 0) by lra. rewrite H.
  rewrite normr0. lra.
+ 
 replace (Ordinal Hc) with (@inord n (i+1)). 2:{
     apply ord_inj. rewrite inordK. lia. simpl.
    pose proof (ceil_floor x). rewrite H2.
    destruct (x \is a Num.int_num) eqn:?H.
    rewrite H3 in H2. simpl in H2. rewrite addr0 in H2. exfalso. clear - H1 H2.  rewrite H2 in H1. move :H1 => /eqP H1. apply H1. auto.
    rewrite H3. simpl. rewrite int2nat_add. rewrite floor_ge0. clear - Hx; lra. clear; lra.
    reflexivity.
  }
 set k := Ordinal Hi.
replace k with (@inord n i)
  by (apply ord_inj; rewrite inordK; simpl; lia). clear k.
 fold f. rewrite int2nat_add; try lia. rewrite floor_ge0; lra.
  fold i.
  assert (Num.ceil x = Num.floor x + 1). {
    rewrite ceil_floor in H1|-*. clear - H1.
    destruct (x \is a Num.int_num) eqn:?Hint; rewrite Hint in H1|-*; simpl in *; auto.
    rewrite addr0 in H1. move :H1 => /eqP H1. contradiction H1; auto.
  }
  rewrite H2.
 rewrite intrD1.
 replace ((Num.floor x)%:~R) with ((i%:R):R). 2:{
    rewrite /i. apply natmul_int2nat. rewrite floor_ge0; lra.
  } 
 change (Z.to_nat 1) with (S O).
 rewrite natrD.
set u := ((i%:R + 1 - x) * e + (x - i%:R) * f - f).
replace u with ((i%:R+1-x)* (e - f)) by (subst u; lra).
clear u.
set u := (i%:R+1-x).
rewrite mulrC.
assert (0 <= u). {
   subst u. rewrite /i. 
  rewrite natmul_int2nat. rewrite floor_ge0; lra.
  pose proof ceil_ge x. rewrite H2 intrD in H3.
  lra.
 }
clearbody u. clearbody e. clearbody f.
clear - H3 Hbound. simpl in *.
rewrite normrM.
rewrite (ger0_norm H3).
apply ler_pM; auto.
-
 assert (Hin': i = n). {
  assert (i <= n)%N; [ | lia].
  subst i.
  pose proof (floor_le x). rewrite -(ler_nat R).
  rewrite natmul_int2nat.
  rewrite floor_ge0; lra. lra.
  }
clear Hin.
assert (x = n%:R). {
  subst i. clear - Hx Hin'.
  pose proof (floor_le x).
  subst n.
  assert (0 <= Num.floor x) by (rewrite floor_ge0; lra).
 rewrite natmul_int2nat in Hx|-*; auto. lra.
}
subst x.
rewrite (floor_natmul n). simpl.
rewrite natrD.
set u := _ + 1 - _.
replace u with (1:R) by (subst u; clear; lra).
rewrite mul1r.
clear u.
set u := _%:R - _.
assert (u=0). { 
  subst u. clear - Hin'. clearbody i. subst i. lra.
}
clearbody u.
subst u.
rewrite mul0r addr0.
replace (Ordinal Hc) with (Ordinal Hi).
2: apply ord_inj; simpl; rewrite floor_natmul ceil_natmul  /= ?minnE; lia.
set u := _ - _. replace u with (0:R); subst u; try lra.
rewrite normr0.
rewrite ceil_natmul /=.
unfold intmul.
set u := _ - _. replace u with (0:R); subst u; try lra.
Qed.

Lemma interpolate_array_lipschitz_aux2: forall [n : nat] (v0 : 'rV_n.+1)
  (b : R) (Hbound : array_diffbound v0 b)
  (y : R)
  (H0 : is_true (0 <= y <= n%:R)),
 is_true
  (`|fun_of_matrix v0 ord0 (inord (int2nat (Num.floor y))) -
     interpolate_array_alt v0 y| <=
   b * (y - (Num.floor y)%:~R)).
Proof.
intros.
pose proof (floorD1_gt y).
red in Hbound.
destruct ((Num.floor y)%:~R < y) eqn:?H.
- 
assert (Hi: (int2nat (Num.floor y) < n)%N). {
rewrite -(@ltr_nat R).
assert (0 <= Num.floor y). rewrite floor_ge0. lra.
assert ((int2nat (Num.floor y))%:R == (Num.floor y)%:~R :>R); [ | lra].
destruct (Num.floor y); simpl; auto.
}
assert (Hy: is_true (0 <= Num.floor y)). rewrite floor_ge0; lra.
set i := Ordinal Hi.
specialize (Hbound i).
simpl in Hbound.
unfold interpolate_array_alt.
replace  (Ordinal (interpolate_array_aux_alt n (int2nat (Num.floor y)))) 
 with (@inord n (int2nat (Num.floor y))).
2: apply ord_inj; simpl; rewrite inordK; lia.
set a := v0 _ _ in Hbound|-*. clearbody a. simpl in a.
set u := Ordinal _.
replace u with (@inord n (int2nat (Num.floor y + 1))).
2:{
subst u. apply ord_inj; simpl.
assert (is_true (int2nat (Num.floor y + 1) < n.+1)%N).
rewrite -(@ltr_nat R).
rewrite int2nat_add; try lia.
simpl.
rewrite natrD.
rewrite natmul_int2nat; auto.
lra.
rewrite inordK; auto.
symmetry.
apply /minn_idPl.
lia.
}
clear u.
set c := v0 _ _ in Hbound|-*. 
set u := fun_of_matrix _ _ _.
replace u with c.
2:{ subst u c. rewrite int2nat_add; try lia. reflexivity. }
clear u.
rewrite int2nat_add; try lia.
rewrite natrD.
simpl.
set u := a - _.
replace u with ((y - (int2nat (Num.floor y))%:R)*(a-c)) by (subst u; nra).
clear u.
rewrite natmul_int2nat; auto.
rewrite normrM.
rewrite mulrC.
apply ler_pM; auto.
rewrite ger0_norm; try lra.
-
assert ((Num.floor y)%:~R = y) by (pose proof (floor_le y); lra).
clear H1 H.
unfold interpolate_array_alt.
assert (0 <= Num.floor y). rewrite floor_ge0. lra.
rewrite ?natmul_int2nat; auto. lra.
rewrite intrD1 H2.
set u := y-y. replace u with (0:R) by (subst u; lra).
rewrite mul0r addr0 mulr0.
clear u.
set u := y+1-y. replace u with (1:R) by (subst u; lra).
rewrite mul1r. clear u.
set u := Ordinal _. replace u with (@inord n (int2nat (Num.floor y))).
2:{ subst u. apply ord_inj; simpl.
rewrite -natmul_int2nat in H2; auto.
assert (int2nat (Num.floor y) <= n)%N.
rewrite -(@ler_nat R); lra.
rewrite inordK; try lia.
} clear u.
set x := v0 _ _.
clearbody x.
set u := x-x.
replace  u with (0:R). rewrite normr0. lra.
subst u; lra.
Qed.

Lemma array_diffbound_iterated: 
forall (n : nat)
 (v0 : 'rV_n.+1)
 (b : Num.NumDomain.sort R)
 (Hbound : array_diffbound v0 b)
  (i  j : nat)
  (H0 : is_true (j <= i <= n)%N),
 is_true
  (`|fun_of_matrix v0 ord0 (inord j) - fun_of_matrix v0 ord0 (inord i)| <=  b * (i - j)%:R).
Proof.
intros.
set c := (i-j)%N.
replace  i with (c+j)%N by lia.
assert (j+c<=n)%N by lia.
clearbody c. clear i H0.
induction c.
-
rewrite /addn /=.
set u := fun_of_matrix _ _ _ - _.
replace u with (0:R) by (subst u; lra).
rewrite normr0.
lra.
-
red in Hbound.
assert (Hjc: (j+c < n)%N) by lia.
specialize (Hbound (Ordinal Hjc)).
specialize (IHc ltac:(lia)).
replace (b * c.+1%:R) with (b*c%:R + b) by lra.
apply /RleP; eapply RIneq.Rle_trans; apply /RleP.
apply (ler_distD (fun_of_matrix v0 ord0 (inord (j+c)))).
apply lerD.
rewrite (addnC j). auto.
simpl in Hbound.
replace (c.+1+j)%N with (j+c+1) by lia.
auto.
Qed.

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
simpl in e, f, x, y.
assert (0 <= Num.ceil x).
rewrite ceil_ge0. lra.
clear - Hbound Hy Hx H' H1.
assert (int2nat (Num.floor y) <= n)%N.
pose proof (floor_le y).
assert ((Num.floor y)%:~R <= n%:R) by lra.
rewrite -(@ler_nat R).
rewrite natmul_int2nat.
rewrite floor_ge0; lra.
auto.
subst k.
clear Hx Hy.
set i := Num.floor y in H',H|-*.
set j := Num.ceil x in H1,H'|-*.
clearbody i. clearbody j.
destruct j as [j|j]; [| lia].
destruct i as [i|i]; [ | lia].
simpl in H.
assert (j <= i <= n)%N by lia.
simpl int2nat.
clear - Hbound H0.
set u := absz _.
replace u  with (i-j)%N; subst u.
2: rewrite distnEl; lia.
apply array_diffbound_iterated; auto.
+
simpl in e, f, x, y.
clear k H0 e.
assert (0 <= y <= n%:R) by lra.
clear dependent x. clear Hy.
subst f.
apply interpolate_array_lipschitz_aux2; auto.
-
simpl in x, y.
admit.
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

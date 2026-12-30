Require Import VST.floyd.functional_base.
From vcfloat Require Import FPStdCompCert FPStdLib.
From vcfloat Require VCFloat.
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

Require Import CWA.float_lemmas CWA.interpolate_model.

(** Now we undo all the settings that mathcomp has modified *)
Unset Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Set Bullet Behavior "Strict Subproofs".

Import interpolate_model.Rmodel.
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

Definition array_diffbound [n: nat] (f: 'I_n.+1 -> R) (b: R) := forall i: 'I_n, `| f (inord i) - f (inord (i+1)) |  <= b.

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
forall  [n: nat] (f: 'I_n.+1 -> R) b (Hbound : array_diffbound f b)
  (i  j : 'I_n.+1)
  (H0 : (i <= j)%N),
  `|f j - f i| <=  b * (j - i)%:R.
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
set u := f _ - _.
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
apply (ler_distD (f (inord (i+c)))).
rewrite addrC.
apply lerD.
rewrite (addnC i). auto.
simpl in Hbound.
replace (c.+1+i)%N with (i+c+1) by lia.
rewrite distrC; auto.
Qed.


Lemma array_diffbound_iterated': 
forall  [n: nat] (f: 'I_n.+1 -> R) b (Hbound : array_diffbound f b) (i  j : nat),
  (i <= j <= n)%N ->
  `|f (inord j) - f (inord i)| <=  b * (j - i)%:R.
Proof.
intros.
pose proof (array_diffbound_iterated _ _ Hbound) (@inord n i) (@inord n j).
rewrite ?inordK in H0; lia.
Qed.

Lemma sub_diag: forall x: R, x-x=0.
Proof. intros; lra. Qed.

Lemma interpolate_array_exact: forall  [n: nat] (f: 'I_n.+1 -> R) (i: int),
 0 <= i <= n ->
 interpolate_array_alt f (i%:~R) = f (inord (int2nat i)).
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
 forall  [n: nat] (f: 'I_n.+1 -> R) (b: R) (Hbound: array_diffbound f b)
  (i: int) (Hi: (0 <= i < Posz n))
  (x y: R), i%:~R <= x <= y -> y <= (i+1)%:~R ->
  `|interpolate_array_alt f x - interpolate_array_alt f y| <= b * (y-x).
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
set p := f _ in Hbound|-*.
set q := f _ in Hbound|-*.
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
set p := f _ in Hbound|-*.
set q := f _ in Hbound|-*.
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


Lemma interpolate_array_lipschitz: forall [n: nat] (f: 'I_n.+1->R) (b: R)   (Hbound: array_diffbound f b),
   lipschitz (interpolate_array f) 0 n%:R b.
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
pose g := y - (Num.floor y)%:~R.
assert (y - x = e + k%:R + g). {
  clear - Hx H H'. simpl in *.
  subst k e g.
  rewrite natmul_int2nat; try lia.
  lra.
}
rewrite H0.
rewrite mulrDr.
rewrite (mulrDr _ e).
apply /RleP; eapply RIneq.Rle_trans; apply /RleP.
apply (@ler_distD R R (interpolate_array_alt f (Num.floor y)%:~R)).
apply lerD.
apply /RleP; eapply RIneq.Rle_trans; apply /RleP.
apply (@ler_distD R R (interpolate_array_alt f (Num.ceil x)%:~R)).
apply lerD.
+
apply (interpolate_array_aux f _ Hbound (Num.floor x)).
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
pose proof array_diffbound_iterated f _ Hbound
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
clear e H0 k. subst g. simpl in *.
destruct (Num.floor y < Posz n) eqn:?Hfloory''.
*
apply (interpolate_array_aux f _ Hbound (Num.floor y)).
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

Definition max_Nfr : Z := 100000.
Definition max_f : Z := 65536.

Section S.
Import Reals.
Variable n : nat.
Variable Hn0: leq 1 n.
Variable Hn: (Z.of_nat n.+1 <= max_Nfr)%Z.
Variable Nfr: nat.
Variable Hfr: (1 < Z.of_nat Nfr.+1 <= max_Nfr)%Z.
Variable f: 'I_n.+1 -> ftype Tdouble.
Variable FINf: forall i, Binary.is_finite (f i).
Variable MAXf: forall i, Rabs (FT2R (f i)) < IZR max_f.
Variable b: R.
Variable Hbound: array_diffbound (FT2R \o f) b.
Variable k: 'I_Nfr.+1.

Definition ibound : R := @FT2R Tdouble (1e-5)%F64.

Lemma Hfr': is_true (leq 1 Nfr).
Proof. lia. Qed.

Definition a_hat :=  BMULT (BDIV (Zconst _ (Z.of_nat k)) (Zconst _ (Z.of_nat Nfr))) (Zconst Tdouble (Z.of_nat n)).
Definition a : R := (nat_of_ord k)%:R / Nfr%:R * n%:R.
(**)

Definition a_err :R := @FT2R Tdouble (2.5e-6)%F64.


Lemma Hfr'': (1 < Z.of_nat Nfr.+1 <= Int.max_signed)%Z.
Proof. unfold max_Nfr in *. rep_lia. Qed.

Lemma Hn'': (Z.of_nat n.+1 < Int.max_signed)%Z.
Proof. unfold max_Nfr in *. rep_lia. Qed.


Lemma a_hat_finite: Binary.is_finite a_hat.
Proof.
destruct (@interpolate_range Nfr n Hfr'' ltac:(pose proof Hn''; lia) k).
apply H.
Qed.

Section VCFLOAT.
Import AST Automate Reify Interval.Tactic FPCore.

Definition _lo : ident := 1%positive.  (* Variable name for position *)
Definition _hi : ident := 2%positive.
Definition _x: ident := 3%positive.
Definition _u: ident := 4%positive.
Definition _v: ident := 5%positive.

Import ListNotations.
Definition formula1_bmap : boundsmap :=
 ltac:(let z := compute_PTree (boundsmap_of_list [ 
               Build_varinfo Tdouble _lo 0 (IZR max_Nfr); 
               Build_varinfo Tdouble _hi 0 (IZR (max_Nfr+1));
               Build_varinfo Tdouble _x 0 (IZR max_Nfr);
               Build_varinfo Tdouble _u (-IZR max_f) (IZR max_f);
               Build_varinfo Tdouble _v (-IZR max_f) (IZR max_f)
        ]) in exact z).

Definition formula1 lo hi x u v : ftype Tdouble := ((hi-x)*u + (x-lo)*v)%F64.

Definition formula1_reified := ltac:(let e' :=
  HO_reify_float_expr constr:([_lo;_hi;_x;_u;_v]) formula1 in exact e').


Derive ibound' 
 in  (forall vmap,  prove_roundoff_bound formula1_bmap vmap formula1_reified ibound')
 as formula1_accuracy.
Proof.
intros.
prove_roundoff_bound.
-
 prove_rndval;  interval. 
-
prove_roundoff_bound2.
match goal with |- (Rabs ?a <= _)%R => field_simplify a end.
match goal with |- (Rabs ?a <= _)%R => interval_intro (Rabs a) end.
unfold ibound'; apply H.
Qed.

Definition formula1_vmap (lo hi x u v : ftype Tdouble) : valmap :=
 ltac:(make_valmap_of_list 
   [(_lo, existT ftype _ lo); (_hi, existT ftype _ hi); (_x, existT ftype _ x); (_u, existT ftype _ u); (_v, existT ftype _ v)]).


Definition _k : ident := 1%positive.  (* Variable name for position *)
Definition _Nfr : ident := 2%positive.
Definition _n: ident := 3%positive.

Definition formula2_bmap : boundsmap :=
 ltac:(let z := compute_PTree (boundsmap_of_list [ 
               Build_varinfo Tdouble _k 0 (IZR max_Nfr); 
               Build_varinfo Tdouble _Nfr 1 (IZR (max_Nfr));
               Build_varinfo Tdouble _n 1 (IZR max_Nfr)
        ]) in exact z).

Definition formula2 k Nfr n : ftype Tdouble := ((k/Nfr)*n)%F64.

Definition formula2_reified := ltac:(let e' :=
  HO_reify_float_expr constr:([_k; _Nfr; _n]) formula2 in exact e').

Derive a_err' 
 in  (forall vmap,  prove_roundoff_bound formula2_bmap vmap formula2_reified a_err')
 as formula2_accuracy.
Proof.
intros.
prove_roundoff_bound.
-
 prove_rndval; interval. 
-
prove_roundoff_bound2.
match goal with |- (Rabs ?a <= _)%R => field_simplify a end; [ | Lra.lra].
match goal with |- (Rabs ?a <= _)%R => interval_intro (Rabs a) end.
unfold a_err'; apply H.
Qed.

Definition formula2_vmap (k' Nfr' n' : ftype Tdouble) : valmap :=
 ltac:(make_valmap_of_list 
   [(_k, existT ftype _ k'); (_Nfr, existT ftype _ Nfr'); (_n, existT ftype _ n')]).

Open Scope R.

Lemma ibound_nonneg: 0 <= ibound.
Proof.
compute; Lra.lra.
Qed. 

End VCFLOAT.

Lemma roundoff_error1: 
 forall (lo hi x u v: ftype Tdouble),
  Binary.is_finite lo /\ 0 <= FT2R lo <= IZR max_Nfr ->
  Binary.is_finite hi /\ 0 <= FT2R hi <= IZR (max_Nfr+1) ->
  Binary.is_finite x /\  0 <= FT2R x <= IZR max_Nfr ->
  Binary.is_finite u /\ Rabs (FT2R u) <= IZR max_f ->
  Binary.is_finite v /\ Rabs (FT2R v) <= IZR max_f ->
(Rabs
   (FT2R ((hi - x) * u + (x - lo) * v)%F64 -
    ((FT2R hi - FT2R x) * FT2R u + (FT2R x - FT2R lo) * FT2R v)%R) <=
 ibound)%R.
Proof.
intros * [? ?] [? ?] [? ?] [? ?] [? ?].
set vm := formula1_vmap lo hi x u v.
red in H0; rewrite andb_true_iff in H0; destruct H0.
red in H2; rewrite andb_true_iff in H2; destruct H2.
red in H4; rewrite andb_true_iff in H4; destruct H4.
assert (  Automate.boundsmap_denote formula1_bmap vm ). {
  apply Automate.boundsmap_denote_i; simpl; auto; repeat split;  unfold Maps.PTree.get, Maps.PTree.get'; simpl;
   (eexists; split; [ | split3]; try reflexivity; auto;
     try (apply Rabs_le_inv; apply /RleP; assumption);
    split; apply /RleP; auto).
}
destruct (formula1_accuracy vm H12).
apply Rle_trans with ibound'; [assumption |].
compute; Lra.lra.
Qed.

Lemma a_accuracy: (Rabs (FT2R a_hat - a) <= a_err)%R.
Proof.
set vm := formula2_vmap (Zconst Tdouble (Z.of_nat k)) (Zconst Tdouble (Z.of_nat Nfr)) (Zconst Tdouble (Z.of_nat n)).
pose proof ltn_ord k.
assert (  Automate.boundsmap_denote formula2_bmap vm ). {
  unfold max_Nfr in *.
  apply Automate.boundsmap_denote_i; simpl; auto; repeat split;  unfold Maps.PTree.get, Maps.PTree.get'; simpl;
   (eexists; split; [ | split3]; try reflexivity; auto); clear vm; repeat  change (FPCore.FT2R ?A) with (FT2R A).
- apply (is_finite_Zconst Tdouble); simpl; rep_lia.
- unfold max_Nfr. rewrite FT2R_Zconst;[simpl; rep_lia | split; apply IZR_le; lia]. 
- apply (is_finite_Zconst Tdouble); simpl; rep_lia.
- unfold max_Nfr. rewrite FT2R_Zconst;[simpl; rep_lia | split; apply IZR_le; lia]. 
- apply (is_finite_Zconst Tdouble); simpl; rep_lia.
- unfold max_Nfr. rewrite FT2R_Zconst;[simpl; rep_lia | split; apply IZR_le; lia]. 
}
destruct (formula2_accuracy vm H0); clear H0.
unfold a_hat.
Print a.
replace a with 
  (FT2R (Zconst Tdouble (Z.of_nat k)) / FT2R (Zconst Tdouble (Z.of_nat Nfr)) * FT2R (Zconst Tdouble (Z.of_nat n))).
2:{ rewrite /a. change (?A * ?B) with (Rmult A B). change (?A / ?B) with (Rdiv A  B).
   repeat  f_equal;
    rewrite -INRE INR_IZR_INZ -(FT2R_Zconst Tdouble) //; simpl; unfold max_Nfr in *; rep_lia.
  }
apply Rle_trans with a_err'; [assumption |].
compute; Lra.lra.
Qed.

Lemma a_rangeF: is_true (0 <= FT2R a_hat <= n%:R).
Proof.
destruct (@interpolate_range Nfr n Hfr'' ltac:(pose proof Hn''; lia) k).
fold a_hat in H0.
destruct H0.
red; rewrite andb_true_iff; split; apply /RleP.
change 0 with (FT2R (Zconst Tdouble 0)); unfold FT2R; rewrite -BCMP_Rle; auto.
rewrite -INRE INR_IZR_INZ.
rewrite -(FT2R_Zconst Tdouble).
simpl. unfold max_Nfr in Hn; lia.
unfold FT2R; rewrite -BCMP_Rle; auto.
apply is_finite_Zconst.
simpl. unfold max_Nfr in Hn; rep_lia.
Qed.

Lemma a_rangeR: is_true (0 <= a <= n%:R).
Proof.
unfold a.
pose proof (ltn_ord k).
change (Rdiv ?A ?B) with (A / B).
change (Rmult ?A ?B) with (A*B).
set d := (_ / _).
assert (d <= 1). {
subst d.
replace (Nfr%:R) with ((k%:R + (Nfr%:R-k%:R)):R) by Lra.lra.
apply divDl_le1.
apply ler0n.
change (@Rminus ?A ?B) with (A - B). 
rewrite -natrB. lia.
apply ler0n.
}
assert (0 <= d).  apply divr_ge0; apply ler0n.
red. rewrite andb_true_iff; split.
apply mulr_ge0. apply H1. apply ler0n.
apply ler_piMl; auto.
Qed.

Lemma b_ge0: (0 <= b).
Proof.
 move :(Hbound (Ordinal Hn0)). set u := _ - _. clearbody u. move :(normr_ge0 u). lra.
Qed.

Lemma interpolate_accuracy: 
 (Rabs (FT2R (Fmodel.interpolate Hfr'' Hn'' f k) - Rmodel.interpolate Hfr' (FT2R \o f) k)
     <= ibound + b * a_err)%R.
Proof.
unfold Fmodel.interpolate, interpolate.
fold a_hat.
change (_ * _) with a.
apply RAux.Rabs_triang2 with (interpolate_array (FT2R \o f) (FT2R a_hat)).
-
unfold Fmodel.interpolate_array.
unfold interpolate_array.
rewrite (_: Raux.Zfloor = Zfloor) // Zfloor_BFLOOR.
apply a_hat_finite.
set a' := Binary.Btrunc _ _ _.
unfold ssrfun.comp.
set i := Ordinal (interpolate_model.interpolate_array_aux _ a').
set i1 := Ordinal (interpolate_model.interpolate_array_aux _ (a' + 1)).
rewrite -?INRE.
rewrite ?INR_IZR_INZ.
assert (0 <= a')%Z. {
  subst a'.
  pose proof a_rangeF.
 pose proof a_hat_finite.
 rewrite -Zfloor_BFLOOR; auto.
 apply Raux.Zfloor_lub.
 apply /RleP.
  red in H. rewrite andb_true_iff in H. destruct H; auto.
}
rewrite ?Z2Nat.id; try lia.
case Ha: (leq (S (Z.to_nat (Z.add a' 1))) (S n)).
+
rewrite -(FT2R_Zconst Tdouble (a'+1)). pose proof Hn''; simpl; rep_lia.
rewrite -(FT2R_Zconst Tdouble a'). pose proof Hn''; simpl; rep_lia.
set lo := Zconst Tdouble a'.
set hi := Zconst Tdouble (a'+1).
set x := a_hat.
set u := f i.
set v := f i1.
assert (0 <= FT2R hi <= IZR (max_Nfr + 1)). {
  unfold hi. clearbody a'. clear - H Ha Hn. unfold max_Nfr in *.
 rewrite FT2R_Zconst. simpl; lia. 
 red. rewrite andb_true_iff. split; apply /RleP; apply IZR_le; lia.
}

assert (0 <= FT2R lo <= IZR (max_Nfr)). {
  unfold hi. clearbody a'. clear - H Ha Hn. unfold max_Nfr in *.
 rewrite FT2R_Zconst. simpl; lia. 
 red. rewrite andb_true_iff. split; apply /RleP; apply IZR_le; lia.
}
assert (Binary.is_finite lo). apply is_finite_Zconst. unfold max_Nfr in *; simpl; lia.
assert (Binary.is_finite hi). apply is_finite_Zconst. unfold max_Nfr in *; simpl; lia.
assert (Rabs (FT2R u) < IZR max_f). apply MAXf.
assert (Rabs (FT2R v) < IZR max_f). apply MAXf.
assert (0 <= FT2R x <= IZR (max_Nfr)). {
  subst x. pose proof a_rangeF. clear - H6 Hn.
 rewrite -INRE INR_IZR_INZ in H6.
 red in H6|-*. rewrite andb_true_iff in H6|-*. destruct H6. rewrite H /=.
 apply /RleP. move :H0 => /RleP H0.
 eapply Rle_trans; try apply H0.
 apply IZR_le. lia.
}
 assert (Binary.is_finite u) by apply FINf.
 assert (Binary.is_finite v) by apply FINf.
 assert (Binary.is_finite x) by apply a_hat_finite.
 apply roundoff_error1; auto.
+
 pose proof a_rangeF.
 pose proof a_hat_finite.
   assert (Ha': a' = Raux.Zfloor (FT2R a_hat)).
   symmetry; apply Zfloor_BFLOOR; auto. 
 assert ((0 <= a_hat)%F64 /\ (a_hat <= Zconst Tdouble (Z.of_nat (Z.to_nat max_Nfr)))%F64). {
   rewrite Z2Nat.id. intro Hx; inv Hx.
   red in H0; rewrite andb_true_iff in H0; destruct H0.
   change (is_true (FT2R (Zconst Tdouble 0) <= FT2R a_hat)) in H0.
   rewrite /FT2R  in H0. move :H0 => /RleP H0. rewrite -BCMP_Rle in H0; auto.
  split. auto. rewrite -INRE in H2. rewrite INR_IZR_INZ in H2. rewrite -(FT2R_Zconst Tdouble) in H2.
   simpl; unfold max_Nfr in Hn; rep_lia. change (?A = true) with (is_true A) in H2.
  rewrite /FT2R in H2. move :H2 => /RleP H2.
  rewrite BCMP_Rle; auto.
   eapply Rle_trans; try apply H2.
  fold (@FT2R Tdouble).
  rewrite ?FT2R_Zconst; simpl; auto; unfold max_Nfr in Hn|-*; try rep_lia.
  apply IZR_le. lia.
 }
 assert (leq (Z.to_nat a') n). {
   rewrite Ha'. 
    clear - H0. rewrite -INRE INR_IZR_INZ in H0.
    assert (IZR (Raux.Zfloor (FT2R a_hat)) <= IZR (Z.of_nat n)).
     apply /RleP. transitivity (FT2R a_hat). apply Zfloor_lb. 
     apply /RleP. red in H0; rewrite andb_true_iff in H0; destruct H0; auto.
     move :H => /RleP H. apply le_IZR in H. lia.
}
 assert (a' = Z.of_nat n). lia.
 assert (FT2R a_hat = IZR a'). {
    assert (H5: FT2R a_hat <= IZR a' /\ IZR a' <= FT2R a_hat); 
       [ | clear - H5; destruct H5; move :H => /RleP H; move :H0 => /RleP H0; Lra.lra].
 split. rewrite H4. clear - H0. rewrite -INRE INR_IZR_INZ in H0.
  red in H0; rewrite andb_true_iff in H0. apply H0.
  rewrite Ha'. apply /RleP. apply Zfloor_lb.
  }
 rewrite H5.
 rewrite sub_diag mul0r addr0. rewrite plus_IZR. change (Rplus ?A ?B) with (A+B).
  rewrite addrC addrA (addrC (- _)) sub_diag add0r mul1r.
  change (Rminus ?A ?B) with (A - B). rewrite sub_diag Rabs_R0.
 apply ibound_nonneg.
-
eapply Rle_trans.
rewrite RabsE.
apply /RleP.
apply interpolate_array_lipschitz; try eassumption.
apply a_rangeF.
apply a_rangeR.
change mul with Rmult.
apply Rmult_le_compat_l. apply /RleP. apply b_ge0.
rewrite -RabsE. apply a_accuracy.
Qed.

End S.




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

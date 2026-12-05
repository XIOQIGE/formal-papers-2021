module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaojiao Wang, Dabin Zheng, Shenghua Li,
   "Rack-Aware MSR Codes with Multiple Erasure Tolerance", arXiv:2109.08302,
   https://arxiv.org/abs/2109.08302. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jiaojiao Wang, Dabin Zheng, Shenghua Li,
"Rack-Aware MSR Codes with Multiple Erasure Tolerance", arXiv:2109.08302 (v1),
https://arxiv.org/abs/2109.08302.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_08302.ArrayCodeDefs
public import Mathlib.Algebra.Field.ZMod

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 2 Rack-Aware MSR Array Codes: Auxiliary Codes and UER Repair Schemes

Formalizes Section 2 repair schemes of `arXiv:2109.08302v1` (Wang, Zheng, Li): punctured
subpackets, principal submatrices `B_i`, auxiliary MDS array codes `C_m`, coordinate-level
low-access UER optimal repair (Theorem 2.3, ``, lines 220–360; Remark 2.4,
lines 364–366) with its finite-field primitive-element corollary, two-stage coordinate-level
low-access UER repair for `u - v < h ≤ u` (Theorem 2.5, ``, lines 380–397),
and concrete non-degenerate `ZMod 19` witnesses. Source discrepancies: None.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2109_08302

/-! ### 1. Punctured subpackets, principal submatrix `B_i`, and auxiliary MDS codes `C_m` -/

section Punctured
variable {F : Type*} {n_bar s_bar : ℕ}

/-- Number of surviving racks `{i : Fin n_bar // i ≠ i_star}` is `n_bar - 1`. -/
theorem card_survivingRacks (i_star : Fin n_bar) :
    Fintype.card {i : Fin n_bar // i ≠ i_star} = n_bar - 1 := by
  have h1 : Fintype.card {x : Fin n_bar // x = i_star} = 1 := Fintype.card_unique
  rw [Fintype.card_subtype_compl, Fintype.card_fin, h1]
/-- Punctured subpacket coordinate space `{i : Fin n_bar // i ≠ i_star} → Fin s_bar`. -/
abbrev PuncturedSubpacket (n_bar : ℕ) (i_star : Fin n_bar) (s_bar : ℕ) : Type :=
  {i : Fin n_bar // i ≠ i_star} → Fin s_bar
/-- The cardinality of `PuncturedSubpacket n_bar i_star s_bar` is `s_bar ^ (n_bar - 1)`. -/
theorem card_puncturedSubpacket (i_star : Fin n_bar) (s_bar : ℕ) :
    Fintype.card (PuncturedSubpacket n_bar i_star s_bar) = s_bar ^ (n_bar - 1) := by
  simp [PuncturedSubpacket]
/-- Zero-insertion embedding setting the `i_star`-th digit to `0`. -/
def insertZeroDigit [NeZero s_bar]
    (i_star : Fin n_bar) (j' : PuncturedSubpacket n_bar i_star s_bar) : Subpacket n_bar s_bar :=
  fun i ↦ if hi : i = i_star then ⟨0, NeZero.pos s_bar⟩ else j' ⟨i, hi⟩
/-- Defining equation for `insertZeroDigit`. -/
theorem insertZeroDigit_def [NeZero s_bar]
    (i_star : Fin n_bar) (j' : PuncturedSubpacket n_bar i_star s_bar) :
    insertZeroDigit i_star j' =
      fun i ↦ if hi : i = i_star then ⟨0, NeZero.pos s_bar⟩ else j' ⟨i, hi⟩ := by rfl
/-- Evaluating `insertZeroDigit i_star j'` at `i_star` yields `0`. -/
@[simp, grind =] theorem insertZeroDigit_same [NeZero s_bar]
    (i_star : Fin n_bar) (j' : PuncturedSubpacket n_bar i_star s_bar) :
    insertZeroDigit i_star j' i_star = ⟨0, NeZero.pos s_bar⟩ := by simp [insertZeroDigit_def]
/-- Evaluating `insertZeroDigit i_star j'` at `i ≠ i_star` yields `j' ⟨i, hi⟩`. -/
@[simp, grind =] theorem insertZeroDigit_of_ne [NeZero s_bar]
    (i_star : Fin n_bar) (j' : PuncturedSubpacket n_bar i_star s_bar) {i : Fin n_bar}
    (hi : i ≠ i_star) : insertZeroDigit i_star j' i = j' ⟨i, hi⟩ := by
  simp [insertZeroDigit_def, hi]
/-- Evaluating `insertZeroDigit i_star j'` at `i.1` yields `j' i`. -/
@[simp, grind =] theorem insertZeroDigit_coe [NeZero s_bar]
    (i_star : Fin n_bar) (j' : PuncturedSubpacket n_bar i_star s_bar)
    (i : {i : Fin n_bar // i ≠ i_star}) : insertZeroDigit i_star j' i.1 = j' i := by simp [i.2]
/-- Updating `insertZeroDigit i_star j'` at `i.1 ≠ i_star` commutes with `insertZeroDigit`. -/
@[simp, grind =] theorem subpacketUpdate_insertZeroDigit [NeZero s_bar]
    (i_star : Fin n_bar) (j' : PuncturedSubpacket n_bar i_star s_bar)
    (i : {i : Fin n_bar // i ≠ i_star}) (b : Fin s_bar) :
    subpacketUpdate (insertZeroDigit i_star j') i.1 b =
      insertZeroDigit i_star (Function.update j' i b) := by
  funext k; by_cases hk : k = i_star
  · subst hk; simp [i.2.symm]
  · by_cases hki : k = i.1
    · subst hki; rw [subpacketUpdate_same, insertZeroDigit_coe, Function.update_self]
    · have hsub : (⟨k, hk⟩ : {x : Fin n_bar // x ≠ i_star}) ≠ i :=
        fun h ↦ hki (congrArg Subtype.val h)
      rw [subpacketUpdate_of_ne _ _ hki, insertZeroDigit_of_ne _ _ hk,
        insertZeroDigit_of_ne _ _ hk, Function.update_of_ne hsub]
/-- Puncturing projection dropping the `i_star`-th digit. -/
def punctureSubpacket (i_star : Fin n_bar) (j : Subpacket n_bar s_bar) :
    PuncturedSubpacket n_bar i_star s_bar := fun i ↦ j i.1
/-- Defining equation for `punctureSubpacket`. -/
theorem punctureSubpacket_def (i_star : Fin n_bar) (j : Subpacket n_bar s_bar) :
    punctureSubpacket i_star j = fun i ↦ j i.1 := by rfl
/-- Evaluating `punctureSubpacket i_star j` at `i`. -/
@[simp, grind =] theorem punctureSubpacket_apply (i_star : Fin n_bar) (j : Subpacket n_bar s_bar)
    (i : {i : Fin n_bar // i ≠ i_star}) : punctureSubpacket i_star j i = j i.1 := by rfl
/-- Re-inserting `j i_star` into `insertZeroDigit i_star (punctureSubpacket i_star j)` gives `j`. -/
@[simp, grind =] theorem subpacketUpdate_insertZeroDigit_punctureSubpacket [NeZero s_bar]
    (i_star : Fin n_bar) (j : Subpacket n_bar s_bar) :
    subpacketUpdate (insertZeroDigit i_star (punctureSubpacket i_star j)) i_star (j i_star) = j :=
  by ext i; by_cases hi : i = i_star <;> simp [hi]
/-- Leading principal submatrix `B_i` of order `ℓ' = s_bar ^ (n_bar - 1)`. -/
def msrrSubmatrixB [Semiring F] [NeZero s_bar]
    (ξ : F) (i_star : Fin n_bar) (i : {i : Fin n_bar // i ≠ i_star}) :
    Matrix (PuncturedSubpacket n_bar i_star s_bar) (PuncturedSubpacket n_bar i_star s_bar) F :=
  Matrix.of fun j' k' ↦
    if k' = Function.update j' i (addModS (j' i) 1) then msrrLambda ξ i.1 (j' i) else 0
/-- Defining equation for `msrrSubmatrixB`. -/
theorem msrrSubmatrixB_def [Semiring F] [NeZero s_bar]
    (ξ : F) (i_star : Fin n_bar) (i : {i : Fin n_bar // i ≠ i_star}) :
    msrrSubmatrixB (s_bar := s_bar) ξ i_star i = Matrix.of fun j' k' ↦
      if k' = Function.update j' i (addModS (j' i) 1) then msrrLambda ξ i.1 (j' i) else 0 := by rfl
/-- Entrywise evaluation of `msrrSubmatrixB`. -/
@[simp, grind =] theorem msrrSubmatrixB_apply [Semiring F] [NeZero s_bar]
    (ξ : F) (i_star : Fin n_bar) (i : {i : Fin n_bar // i ≠ i_star})
    (j' k' : PuncturedSubpacket n_bar i_star s_bar) : msrrSubmatrixB ξ i_star i j' k' =
      if k' = Function.update j' i (addModS (j' i) 1) then msrrLambda ξ i.1 (j' i) else 0 := by rfl
/-- Action of `msrrSubmatrixB ξ i_star i` on a punctured subpacket vector `v'`. -/
@[simp, grind =] theorem msrrSubmatrixB_mulVec_apply [Semiring F] [NeZero s_bar]
    (ξ : F) (i_star : Fin n_bar) (i : {i : Fin n_bar // i ≠ i_star})
    (v' : PuncturedSubpacket n_bar i_star s_bar → F) (j' : PuncturedSubpacket n_bar i_star s_bar) :
    (msrrSubmatrixB ξ i_star i *ᵥ v') j' =
      msrrLambda ξ i.1 (j' i) * v' (Function.update j' i (addModS (j' i) 1)) := by
  simp [Matrix.mulVec, dotProduct, msrrSubmatrixB_apply]
/-- Action of `msrrSubmatrixB ξ i_star i ^ t` on a punctured subpacket vector `v'`. -/
@[simp, grind =] theorem msrrSubmatrixB_pow_mulVec_apply [CommSemiring F] [NeZero s_bar]
    (ξ : F) (i_star : Fin n_bar) (i : {i : Fin n_bar // i ≠ i_star}) (t : ℕ)
    (v' : PuncturedSubpacket n_bar i_star s_bar → F) (j' : PuncturedSubpacket n_bar i_star s_bar) :
    ((msrrSubmatrixB ξ i_star i ^ t) *ᵥ v') j' =
      msrrCapLambda ξ i.1 (j' i) t * v' (Function.update j' i (addModS (j' i) t)) := by
  induction t generalizing j' with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, msrrSubmatrixB_mulVec_apply, ih, Function.update_self,
      Function.update_idem, addModS_add, add_comm 1 t, ← mul_assoc, ← msrrCapLambda_succ_left]
/-- Intertwining identity between `msrrMatrixA ξ i.1 ^ t` and `msrrSubmatrixB ξ i_star i ^ t`. -/
theorem msrrMatrixA_pow_mulVec_comp_insertZeroDigit [CommSemiring F] [NeZero s_bar]
    (ξ : F) (i_star : Fin n_bar) (i : {i : Fin n_bar // i ≠ i_star}) (t : ℕ)
    (v : Subpacket n_bar s_bar → F) :
    ((msrrMatrixA ξ i.1 ^ t) *ᵥ v) ∘ insertZeroDigit i_star =
      (msrrSubmatrixB ξ i_star i ^ t) *ᵥ (v ∘ insertZeroDigit i_star) := by ext j'; simp
private lemma msrrSubmatrixB_pow_mul_s_bar [CommSemiring F] [NeZero s_bar]
    (ξ : F) (i_star : Fin n_bar) (i : {i : Fin n_bar // i ≠ i_star}) (u : ℕ) :
    msrrSubmatrixB (s_bar := s_bar) ξ i_star i ^ (u * s_bar) =
      (ξ ^ ((i.1 : ℕ) * u)) • (1 : Matrix (PuncturedSubpacket n_bar i_star s_bar)
        (PuncturedSubpacket n_bar i_star s_bar) F) := by
  refine Matrix.ext_of_mulVec_single fun k' ↦ ?_; ext j'
  rw [Matrix.smul_mulVec, Matrix.one_mulVec]; simp
private lemma msrrSubmatrixB_comm [CommSemiring F] [NeZero s_bar]
    (ξ : F) (i_star : Fin n_bar) (i₁ i₂ : {i : Fin n_bar // i ≠ i_star}) :
    msrrSubmatrixB (s_bar := s_bar) ξ i_star i₁ * msrrSubmatrixB ξ i_star i₂ =
      msrrSubmatrixB ξ i_star i₂ * msrrSubmatrixB ξ i_star i₁ := by
  by_cases h : i₁ = i₂
  · subst h; rfl
  · refine Matrix.ext_of_mulVec_single fun k' ↦ ?_; ext j'
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    simp only [msrrSubmatrixB_mulVec_apply, Function.update_of_ne h,
      Function.update_of_ne (Ne.symm h), Function.update_comm h]; ring
private lemma isUnit_msrrSubmatrixB [Field F] [NeZero s_bar] {ξ : F}
    (hξ : ξ ≠ 0) (i_star : Fin n_bar) (i : {i : Fin n_bar // i ≠ i_star}) :
    IsUnit (msrrSubmatrixB (s_bar := s_bar) ξ i_star i) :=
  isUnit_of_pow_eq_smul_one (NeZero.ne s_bar) (pow_ne_zero (i.1 : ℕ) hξ)
    (by simpa using msrrSubmatrixB_pow_mul_s_bar ξ i_star i 1)
private lemma isUnit_msrrSubmatrixB_pow_sub [Field F] {u : ℕ} [NeZero s_bar] {ξ : F}
    (hξ_inj : Function.Injective (fun i : Fin n_bar ↦ ξ ^ ((i : ℕ) * u)))
    (i_star : Fin n_bar) {i₁ i₂ : {i : Fin n_bar // i ≠ i_star}} (hne : i₁ ≠ i₂) :
    IsUnit (msrrSubmatrixB (s_bar := s_bar) ξ i_star i₁ ^ u -
      msrrSubmatrixB (s_bar := s_bar) ξ i_star i₂ ^ u) :=
  isUnit_sub_of_commute_of_pow_eq_smul_one
    (((show Commute _ _ from msrrSubmatrixB_comm ξ i_star i₁ i₂).pow_left u).pow_right u)
    (NeZero.pos s_bar) (fun h ↦ hne (Subtype.ext (hξ_inj h)))
    (by rw [← pow_mul, msrrSubmatrixB_pow_mul_s_bar])
    (by rw [← pow_mul, msrrSubmatrixB_pow_mul_s_bar])
private lemma msrrArrayCode_mode_sum_eq_zero [Field F] {u r : ℕ} [NeZero s_bar] {ξ γ : F}
    (hγ : γ ^ u = 1) {c : Fin n_bar × Fin u → Subpacket n_bar s_bar → F}
    (hc : c ∈ msrrArrayCode ξ γ n_bar u s_bar r) {η m : ℕ} (ht : u * η + m < r) :
    ∑ i : Fin n_bar, (msrrMatrixA ξ i ^ (u * η + m)) *ᵥ
      (∑ g : Fin u, (γ ^ ((g : ℕ) * m)) • c (i, g)) = 0 := by
  rw [← mem_msrrArrayCode_iff.mp hc (u * η + m) ht]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mulVec_sum]; refine Finset.sum_congr rfl fun g _ ↦ ?_
  have hpow : γ ^ ((g : ℕ) * (u * η + m)) = γ ^ ((g : ℕ) * m) := by
    rw [show (g : ℕ) * (u * η + m) = u * ((g : ℕ) * η) + (g : ℕ) * m by ring,
      pow_add, pow_mul, hγ, one_pow, one_mul]
  rw [msrrMatrixAig_pow, Matrix.smul_mulVec, Matrix.mulVec_smul, hpow]
private lemma msrrArrayCode_submatrixB_mode_sum_eq_zero [Field F] {u r : ℕ} [NeZero s_bar] {ξ γ : F}
    (hγ : γ ^ u = 1) {c : Fin n_bar × Fin u → Subpacket n_bar s_bar → F}
    (hc : c ∈ msrrArrayCode ξ γ n_bar u s_bar r) (i_star : Fin n_bar) {η m : ℕ}
    (ht : u * (η + s_bar) + m < r) :
    ∑ i : {i : Fin n_bar // i ≠ i_star}, ((ξ ^ ((i_star : ℕ) * u) - ξ ^ ((i.1 : ℕ) * u)) •
        (msrrSubmatrixB ξ i_star i ^ (u * η + m))) *ᵥ
        (∑ g : Fin u, (γ ^ ((g : ℕ) * m)) • (c (i.1, g) ∘ insertZeroDigit i_star)) = 0 := by
  have ht1 : u * η + m < r := by
    have := Nat.mul_le_mul_left u (Nat.le_add_right η s_bar); omega
  let w : Fin n_bar → Subpacket n_bar s_bar → F :=
    fun i ↦ ∑ g : Fin u, (γ ^ ((g : ℕ) * m)) • c (i, g)
  have h2 : ∑ i : Fin n_bar, ((ξ ^ ((i : ℕ) * u)) • (msrrMatrixA ξ i ^ (u * η + m))) *ᵥ (w i) =
      0 := by
    rw [← msrrArrayCode_mode_sum_eq_zero hγ hc ht]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1; rw [show u * (η + s_bar) + m = u * s_bar + (u * η + m) by ring,
      pow_add (msrrMatrixA ξ i) (u * s_bar), msrrMatrixA_pow_mul_s_bar, smul_mul_assoc, one_mul]
  let term : Fin n_bar → Subpacket n_bar s_bar → F := fun i ↦
    ((ξ ^ ((i_star : ℕ) * u) - ξ ^ ((i : ℕ) * u)) • (msrrMatrixA ξ i ^ (u * η + m))) *ᵥ (w i)
  have hdiff : ∑ i : Fin n_bar, term i = 0 := by
    have h0 : (ξ ^ ((i_star : ℕ) * u)) • (∑ i : Fin n_bar, (msrrMatrixA ξ i ^ (u * η + m)) *ᵥ
        (w i)) - (∑ i : Fin n_bar, ((ξ ^ ((i : ℕ) * u)) • (msrrMatrixA ξ i ^ (u * η + m))) *ᵥ
        (w i)) = 0 := by rw [msrrArrayCode_mode_sum_eq_zero hγ hc ht1, h2, smul_zero, sub_self]
    rw [Finset.smul_sum, ← Finset.sum_sub_distrib] at h0; rw [← h0]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simp only [term, sub_smul, Matrix.sub_mulVec, Matrix.smul_mulVec]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i_star),
    show term i_star = 0 by simp [term, sub_self], zero_add] at hdiff
  have helim : ∑ i : {i : Fin n_bar // i ≠ i_star}, term i.1 = 0 := by
    rw [← hdiff]
    exact Finset.sum_bij (fun i _ ↦ i.1) (fun i _ ↦ Finset.mem_erase.mpr ⟨i.2, Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun i hi ↦ ⟨⟨i, (Finset.mem_erase.mp hi).1⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
  ext j'; have hj := congrFun helim (insertZeroDigit i_star j')
  simp only [term, Finset.sum_apply, Pi.zero_apply, Matrix.smul_mulVec, Pi.smul_apply] at hj ⊢
  rw [← hj]; refine Finset.sum_congr rfl fun i _ ↦ ?_; congr 1
  have hcomp : w i.1 ∘ insertZeroDigit i_star =
      ∑ g : Fin u, (γ ^ ((g : ℕ) * m)) • (c (i.1, g) ∘ insertZeroDigit i_star) := by
    ext k'; simp [w, Finset.sum_apply]
  rw [← hcomp]
  exact (congrFun (msrrMatrixA_pow_mulVec_comp_insertZeroDigit ξ i_star i (u * η + m) (w i.1))
    j').symm
private def msrrAuxParityMatrix [Ring F]
    (ξ : F) (i_star : Fin n_bar) (u s_bar num_checks m : ℕ) [NeZero s_bar] :
    Matrix (Fin num_checks × PuncturedSubpacket n_bar i_star s_bar)
      ({i : Fin n_bar // i ≠ i_star} × PuncturedSubpacket n_bar i_star s_bar) F :=
  Matrix.of fun p q ↦ (((ξ ^ ((i_star : ℕ) * u) - ξ ^ ((q.1.1 : ℕ) * u)) •
    (msrrSubmatrixB ξ i_star q.1 ^ (u * (p.1 : ℕ) + m))) p.2 q.2)
/-- Auxiliary linear array code `C_m` on surviving racks `{i : Fin n_bar // i ≠ i_star}`. -/
def msrrAuxCode [Field F] (ξ : F) (i_star : Fin n_bar) (u s_bar num_checks m : ℕ) [NeZero s_bar] :
    TauCeti.LinearArrayCode F {i : Fin n_bar // i ≠ i_star}
      (PuncturedSubpacket n_bar i_star s_bar) :=
  TauCeti.arrayCheckedBy (msrrAuxParityMatrix ξ i_star u s_bar num_checks m)
/-- Membership characterization for `msrrAuxCode`. -/
@[simp, grind =] theorem mem_msrrAuxCode_iff [Field F]
    {ξ : F} {i_star : Fin n_bar} {u num_checks m : ℕ} [NeZero s_bar]
    {y : {i : Fin n_bar // i ≠ i_star} → PuncturedSubpacket n_bar i_star s_bar → F} :
    y ∈ msrrAuxCode ξ i_star u s_bar num_checks m ↔
      ∀ η < num_checks, ∑ i : {i : Fin n_bar // i ≠ i_star},
        ((ξ ^ ((i_star : ℕ) * u) - ξ ^ ((i.1 : ℕ) * u)) •
          (msrrSubmatrixB ξ i_star i ^ (u * η + m))) *ᵥ (y i) = 0 := by
  change y ∈ TauCeti.arrayCheckedBy (msrrAuxParityMatrix ξ i_star u s_bar num_checks m) ↔ _
  rw [TauCeti.mem_arrayCheckedBy_iff]; constructor
  · intro h η hη; ext j'; have h0 := congrFun h (⟨η, hη⟩, j')
    simp only [Matrix.mulVec, dotProduct, msrrAuxParityMatrix, Matrix.of_apply,
      TauCeti.arrayFlattenLinearEquiv_apply, Pi.zero_apply] at h0
    rw [Fintype.sum_prod_type] at h0; simpa [Finset.sum_apply, Matrix.mulVec, dotProduct] using h0
  · intro h; ext ⟨η, j'⟩; have h0 := congrFun (h η.1 η.2) j'
    simp only [Matrix.mulVec, dotProduct, msrrAuxParityMatrix, Matrix.of_apply,
      TauCeti.arrayFlattenLinearEquiv_apply, Pi.zero_apply]
    rw [Fintype.sum_prod_type]; simpa [Finset.sum_apply, Matrix.mulVec, dotProduct] using h0
/-- The `m`-th mode auxiliary word associated to an array codeword `c`. -/
def msrrAuxWord [Semiring F] {u : ℕ} [NeZero s_bar]
    (γ : F) (i_star : Fin n_bar) (m : ℕ) (c : Fin n_bar × Fin u → Subpacket n_bar s_bar → F) :
    {i : Fin n_bar // i ≠ i_star} → PuncturedSubpacket n_bar i_star s_bar → F :=
  fun i ↦ ∑ g : Fin u, (γ ^ ((g : ℕ) * m)) • (c (i.1, g) ∘ insertZeroDigit i_star)
/-- Defining equation for `msrrAuxWord`. -/
theorem msrrAuxWord_def [Semiring F] {u : ℕ} [NeZero s_bar]
    (γ : F) (i_star : Fin n_bar) (m : ℕ) (c : Fin n_bar × Fin u → Subpacket n_bar s_bar → F) :
    msrrAuxWord γ i_star m c =
      fun i ↦ ∑ g : Fin u, (γ ^ ((g : ℕ) * m)) • (c (i.1, g) ∘ insertZeroDigit i_star) := by rfl
/-- Pointwise evaluation of `msrrAuxWord`. -/
@[simp, grind =] theorem msrrAuxWord_apply [Semiring F] {u : ℕ} [NeZero s_bar]
    (γ : F) (i_star : Fin n_bar) (m : ℕ) (c : Fin n_bar × Fin u → Subpacket n_bar s_bar → F)
    (i : {i : Fin n_bar // i ≠ i_star}) (j' : PuncturedSubpacket n_bar i_star s_bar) :
    msrrAuxWord γ i_star m c i j' =
      ∑ g : Fin u, (γ ^ ((g : ℕ) * m)) * c (i.1, g) (insertZeroDigit i_star j') := by
  simp [msrrAuxWord_def, Finset.sum_apply]
/-- `msrrAuxWord γ i_star m c` lies in `msrrAuxCode` when `u * (η + s_bar) + m < r`. -/
theorem msrrAuxWord_mem_msrrAuxCode [Field F] {u r num_checks m : ℕ} [NeZero s_bar] {ξ γ : F}
    (hγ : γ ^ u = 1) (i_star : Fin n_bar) {c : Fin n_bar × Fin u → Subpacket n_bar s_bar → F}
    (hc : c ∈ msrrArrayCode ξ γ n_bar u s_bar r) (hr : ∀ η < num_checks, u * (η + s_bar) + m < r) :
    msrrAuxWord γ i_star m c ∈ msrrAuxCode ξ i_star u s_bar num_checks m :=
  mem_msrrAuxCode_iff.mpr fun η hη ↦
    msrrArrayCode_submatrixB_mode_sum_eq_zero hγ hc i_star (hr η hη)
/-- **MDS Property of the Auxiliary Array Code `C_m`**: `msrrAuxCode` is an
`(n_bar - 1, (n_bar - 1) - num_checks)` MDS array code. -/
theorem isMDSArrayCode_msrrAuxCode [Field F] {u num_checks m : ℕ} [NeZero s_bar] {ξ : F}
    (hξ : ξ ≠ 0) (hξ_inj : Function.Injective (fun i : Fin n_bar ↦ ξ ^ ((i : ℕ) * u)))
    (i_star : Fin n_bar) (hchecks : num_checks ≤ n_bar - 1) :
    TauCeti.IsMDSArrayCode
      (msrrAuxCode ξ i_star u s_bar num_checks m) ((n_bar - 1) - num_checks) := by
  classical
  have hcard : Fintype.card {i : Fin n_bar // i ≠ i_star} = n_bar - 1 := card_survivingRacks i_star
  have hsub : (n_bar - 1) - ((n_bar - 1) - num_checks) = num_checks := by omega
  change TauCeti.IsMDSArrayCode
    (TauCeti.arrayCheckedBy (msrrAuxParityMatrix ξ i_star u s_bar num_checks m)) _
  refine (TauCeti.isMDSArrayCode_iff_arrayCheckedBy_submatrix_injective
    (msrrAuxParityMatrix ξ i_star u s_bar num_checks m) ((n_bar - 1) - num_checks)
    (by rw [hcard]; omega) (by simp [hcard, hsub])).mpr ?_
  intro Fset hF; rw [injective_iff_map_eq_zero]; intro x hx
  have hF_num : Fset.card = num_checks := by rw [hF, hcard, hsub]
  let M : {i : Fin n_bar // i ≠ i_star} → Matrix (PuncturedSubpacket n_bar i_star s_bar)
        (PuncturedSubpacket n_bar i_star s_bar) F := fun i ↦ msrrSubmatrixB ξ i_star i ^ u
  let S : {i : Fin n_bar // i ≠ i_star} → Matrix (PuncturedSubpacket n_bar i_star s_bar)
        (PuncturedSubpacket n_bar i_star s_bar) F := fun i ↦
    (ξ ^ ((i_star : ℕ) * u) - ξ ^ ((i.1 : ℕ) * u)) • (msrrSubmatrixB ξ i_star i ^ m)
  let v : {i : Fin n_bar // i ≠ i_star} → (PuncturedSubpacket n_bar i_star s_bar → F) :=
    fun i ↦ if hi : i ∈ Fset then S i *ᵥ (fun j' ↦ x (⟨i, hi⟩, j')) else 0
  have hsum : ∀ η < Fset.card, ∑ i ∈ Fset, (M i ^ η) *ᵥ (v i) = 0 := by
    intro η hη; ext j'; have h0 := congrFun hx (⟨η, hF_num ▸ hη⟩, j')
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq,
      msrrAuxParityMatrix, Matrix.of_apply, Pi.zero_apply] at h0; rw [Fintype.sum_prod_type] at h0
    have hterm : ∀ i : Fset, ((M i.1 ^ η) *ᵥ (v i.1)) j' =
        ∑ k' : PuncturedSubpacket n_bar i_star s_bar,
          (((ξ ^ ((i_star : ℕ) * u) - ξ ^ ((i.1.1 : ℕ) * u)) •
            (msrrSubmatrixB ξ i_star i.1 ^ (u * η + m))) j' k') * x (i, k') := fun i ↦ by
      have hM : M i.1 ^ η * S i.1 = (ξ ^ ((i_star : ℕ) * u) - ξ ^ ((i.1.1 : ℕ) * u)) •
          (msrrSubmatrixB ξ i_star i.1 ^ (u * η + m)) := by
        dsimp [M, S]; rw [mul_smul_comm, ← pow_mul, ← pow_add]
      rw [show v i.1 = S i.1 *ᵥ (fun k' ↦ x (i, k')) by simp [v, i.2], Matrix.mulVec_mulVec, hM]
      rfl
    rw [Finset.sum_apply, Pi.zero_apply, ← Finset.sum_coe_sort Fset]; simpa only [hterm] using h0
  have hv0 := eq_zero_of_commute_of_isUnit_sub_of_sum_pow_mulVec_eq_zero Fset M v
    (fun i₁ _ i₂ _ ↦ ((show Commute _ _ from msrrSubmatrixB_comm ξ i_star i₁ i₂).pow_left u
      ).pow_right u)
    (fun i₁ _ i₂ _ hne ↦ isUnit_msrrSubmatrixB_pow_sub hξ_inj i_star hne) hsum
  ext ⟨⟨i, hi⟩, j'⟩; have hvi := hv0 i hi; simp only [v, hi, ↓reduceDIte] at hvi
  have hne : ξ ^ ((i_star : ℕ) * u) - ξ ^ ((i.1 : ℕ) * u) ≠ 0 :=
    sub_ne_zero.mpr fun h ↦ i.2 (hξ_inj h).symm
  obtain ⟨uB, huB⟩ := (isUnit_msrrSubmatrixB (s_bar := s_bar) hξ i_star i).pow m
  let invM : Matrix _ _ F := (ξ ^ ((i_star : ℕ) * u) - ξ ^ ((i.1 : ℕ) * u))⁻¹ • (uB⁻¹).val
  have hinv : invM * S i = 1 := by
    simp only [invM, S, smul_mul_smul_comm, ← huB, Units.inv_mul, inv_mul_cancel₀ hne, one_smul]
  exact congrFun (show (fun k' ↦ x (⟨i, hi⟩, k')) = 0 by
    rw [← Matrix.one_mulVec (fun k' ↦ x (⟨i, hi⟩, k')), ← hinv, ← Matrix.mulVec_mulVec,
      hvi, Matrix.mulVec_zero]) j'
/-- The `m`-th power-weighted mode `∑ g : Fin u, (γ ^ (g * m)) • c (i_star, g)` of host rack
`i_star`. -/
def msrrHostMode [Semiring F] {u : ℕ} (γ : F) (i_star : Fin n_bar) (m : ℕ)
    (c : Fin n_bar × Fin u → Subpacket n_bar s_bar → F) : Subpacket n_bar s_bar → F :=
  ∑ g : Fin u, (γ ^ ((g : ℕ) * m)) • c (i_star, g)
/-- Defining equation for `msrrHostMode`. -/
theorem msrrHostMode_def [Semiring F] {u : ℕ} (γ : F) (i_star : Fin n_bar) (m : ℕ)
    (c : Fin n_bar × Fin u → Subpacket n_bar s_bar → F) :
    msrrHostMode γ i_star m c = ∑ g : Fin u, (γ ^ ((g : ℕ) * m)) • c (i_star, g) := by rfl
/-- Pointwise evaluation of `msrrHostMode`. -/
@[simp, grind =] theorem msrrHostMode_apply [Semiring F] {u : ℕ} (γ : F) (i_star : Fin n_bar)
    (m : ℕ) (c : Fin n_bar × Fin u → Subpacket n_bar s_bar → F) (j : Subpacket n_bar s_bar) :
    msrrHostMode γ i_star m c j = ∑ g : Fin u, (γ ^ ((g : ℕ) * m)) * c (i_star, g) j := by
  simp [msrrHostMode_def, Finset.sum_apply]
private noncomputable def modeDigitEquiv {u : ℕ} [NeZero s_bar]
    (hu : Nat.Coprime u s_bar) (m : ℕ) : Fin s_bar ≃ Fin s_bar :=
  Equiv.ofBijective (fun w : Fin s_bar ↦ addModS ⟨0, NeZero.pos s_bar⟩ (w.1 * u + m))
    (bijective_addModS_mul_add_of_coprime hu ⟨0, NeZero.pos s_bar⟩ m)
/-- Reconstruction map recovering `msrrHostMode γ i_star m c` from `msrrAuxWord γ i_star m c`. -/
noncomputable def recoverHostModeFromAux [Field F] [NeZero s_bar]
    (ξ : F) (i_star : Fin n_bar) (u : ℕ) (hu : Nat.Coprime u s_bar) (m : ℕ)
    (y : {i : Fin n_bar // i ≠ i_star} → PuncturedSubpacket n_bar i_star s_bar → F) :
    Subpacket n_bar s_bar → F := fun j ↦
  let w : Fin s_bar := (modeDigitEquiv hu m).symm (j i_star); let t : ℕ := w.1 * u + m
  (-(msrrCapLambda ξ i_star ⟨0, NeZero.pos s_bar⟩ t)⁻¹) * ∑ i : {i : Fin n_bar // i ≠ i_star},
      ((msrrSubmatrixB ξ i_star i ^ t) *ᵥ (y i)) (punctureSubpacket i_star j)
/-- Applying `recoverHostModeFromAux` to `msrrAuxWord γ i_star m c` recovers
`msrrHostMode γ i_star m c` whenever `w.1 * u + m < r` for all `w : Fin s_bar`. -/
theorem recoverHostModeFromAux_msrrAuxWord [Field F] {u r : ℕ} [NeZero s_bar] {ξ γ : F}
    (hξ : ξ ≠ 0) (hγ : γ ^ u = 1) (hu : Nat.Coprime u s_bar)
    (i_star : Fin n_bar) {m : ℕ} (hm : ∀ w : Fin s_bar, w.1 * u + m < r)
    {c : Fin n_bar × Fin u → Subpacket n_bar s_bar → F}
    (hc : c ∈ msrrArrayCode ξ γ n_bar u s_bar r) :
    recoverHostModeFromAux ξ i_star u hu m (msrrAuxWord γ i_star m c) =
      msrrHostMode γ i_star m c := by
  ext j; rw [msrrHostMode_apply]
  let w : Fin s_bar := (modeDigitEquiv hu m).symm (j i_star); let t : ℕ := w.1 * u + m
  let j' := punctureSubpacket i_star j; let j₀ := insertZeroDigit i_star j'
  have hj_upd : subpacketUpdate j₀ i_star (addModS ⟨0, NeZero.pos s_bar⟩ t) = j := by
    rw [show addModS ⟨0, NeZero.pos s_bar⟩ t = j i_star from
      (modeDigitEquiv hu m).apply_symm_apply (j i_star)]
    exact subpacketUpdate_insertZeroDigit_punctureSubpacket i_star j
  have hmode := msrrArrayCode_host_rack_mode_eq hγ hc i_star (hm w) j₀
  rw [show j₀ i_star = ⟨0, NeZero.pos s_bar⟩ from insertZeroDigit_same i_star j', hj_upd] at hmode
  have hrhs : (∑ i : {i : Fin n_bar // i ≠ i_star}, msrrCapLambda ξ i.1 (j₀ i.1) t *
      (∑ g : Fin u, (γ ^ ((g : ℕ) * m)) *
        c (i.1, g) (subpacketUpdate j₀ i.1 (addModS (j₀ i.1) t)))) =
      ∑ i : {i : Fin n_bar // i ≠ i_star},
        ((msrrSubmatrixB ξ i_star i ^ t) *ᵥ (msrrAuxWord γ i_star m c i)) j' :=
    Finset.sum_congr rfl fun i _ ↦ by
      simp [j₀, msrrSubmatrixB_pow_mulVec_apply, msrrAuxWord_apply, Finset.mul_sum, mul_left_comm]
  rw [hrhs] at hmode
  change (-(msrrCapLambda ξ i_star ⟨0, NeZero.pos s_bar⟩ t)⁻¹) * _ = _
  rw [neg_mul, ← mul_neg, ← hmode,
    inv_mul_cancel_left₀ (msrrCapLambda_ne_zero hξ i_star ⟨0, NeZero.pos s_bar⟩ t)]
end Punctured
/-! ### 2. Theorem 2.3 & Remark 2.4: Coordinate-level low-access UER optimal repair -/
section UERRepair
variable {F : Type*} {n_bar u k k_bar v r d_bar e_bar s_bar h : ℕ}

private def survivingHelperEquiv {i_star : Fin n_bar} {D : Set (Fin n_bar)} (hi_star : i_star ∉ D) :
    {i : {i : Fin n_bar // i ≠ i_star} | i.1 ∈ D} ≃ D :=
  ⟨fun x ↦ ⟨x.1.1, x.2⟩, fun y ↦ ⟨⟨y.1, fun h ↦ hi_star (h ▸ y.2)⟩, y.2⟩,
    fun _ ↦ rfl, fun _ ↦ rfl⟩
private lemma ncard_survivingHelperSet {i_star : Fin n_bar} {D : Set (Fin n_bar)}
    (hi_star : i_star ∉ D) : {i : {i : Fin n_bar // i ≠ i_star} | i.1 ∈ D}.ncard = D.ncard := by
  have himg : Subtype.val '' {i : {i : Fin n_bar // i ≠ i_star} | i.1 ∈ D} = D := by
    ext x; exact ⟨fun ⟨i, hi, h⟩ ↦ h ▸ hi, fun hx ↦ ⟨⟨x, fun h ↦ hi_star (h ▸ hx)⟩, hx, rfl⟩⟩
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective, himg]
private def mkRackCombine [CommSemiring F] {ℓ' b : ℕ} {P : Type*} (γ : F) (ePunc : Fin ℓ' ≃ P)
    (idxOf : Fin b → Fin h × P) : (Fin u → Fin ℓ' → F) →ₗ[F] (Fin b → F) where
  toFun acc idx :=
    ∑ g : Fin u, (γ ^ ((g : ℕ) * ((idxOf idx).1 : ℕ))) * acc g (ePunc.symm (idxOf idx).2)
  map_add' _ _ := by ext; simp [mul_add, Finset.sum_add_distrib]
  map_smul' _ _ := by
    ext; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma mkRackCombine_apply [CommSemiring F] {ℓ' b : ℕ} {P : Type*} (γ : F)
    (ePunc : Fin ℓ' ≃ P) (idxOf : Fin b → Fin h × P) (acc : Fin u → Fin ℓ' → F) (idx : Fin b) :
    mkRackCombine γ ePunc idxOf acc idx =
      ∑ g : Fin u, (γ ^ ((g : ℕ) * ((idxOf idx).1 : ℕ))) * acc g (ePunc.symm (idxOf idx).2) := by
  rfl
private lemma ncard_support_pullback_le {ι₁ ι₂ P : Type*} [Finite ι₂] {β : ι₂ → Type*}
    {err : ∀ i : ι₂, β i → F} [Zero F] {emb : ι₁ → ι₂} (hemb : Function.Injective emb)
    (pull : ∀ i : ι₁, P → β (emb i)) (herr : {i : ι₂ | err i ≠ 0}.ncard ≤ e_bar) :
    (Function.support (fun i : ι₁ ↦ fun j' : P ↦ err (emb i) (pull i j'))).ncard ≤ e_bar := by
  have hsub : emb '' Function.support (fun i : ι₁ ↦ fun j' : P ↦ err (emb i) (pull i j')) ⊆
      {i : ι₂ | err i ≠ 0} := by
    rintro _ ⟨i, hi, rfl⟩ h0; exact hi (funext fun j' ↦ congrFun h0 (pull i j'))
  rw [← Set.ncard_image_of_injective _ hemb]; exact (Set.ncard_le_ncard hsub).trans herr
private lemma mode_index_lt_of_lt_sub {η m : ℕ}
    (hk : k = k_bar * u + v) (hv : v < u) (hr : r = n_bar * u - k)
    (hη : η + s_bar < n_bar - k_bar) (hm : m < u - v) : u * (η + s_bar) + m < r := by
  have h1 : (η + s_bar + 1 + k_bar) * u ≤ n_bar * u := Nat.mul_le_mul_right u (by omega)
  have hmv : m + v < u := by omega
  have h2 : u * (η + s_bar) + m + k < (η + s_bar + 1 + k_bar) * u := by rw [hk]; nlinarith
  omega
private lemma mode_digit_lt_of_le_sub {m : ℕ}
    (hk : k = k_bar * u + v) (hv : v < u) (hr : r = n_bar * u - k)
    (hs : s_bar ≤ n_bar - k_bar) (hm : m < u - v) (w : Fin s_bar) : w.1 * u + m < r := by
  simpa [mul_comm] using
    mode_index_lt_of_lt_sub (η := w.1) (s_bar := 0) hk hv hr (by have := w.2; omega) hm
/-- Coordinate-level low-access UER repair for `h ≤ u - v` and `Nat.Coprime u s_bar`: every `h`
failed nodes in `i_star` are repaired from any `d_bar` helper racks tolerating `e_bar` errors. -/
theorem hasLowAccessRackAwareUERRepair_msrrArrayCode [Field F] [NeZero s_bar] {ξ γ : F}
    (hk : k = k_bar * u + v) (hv : v < u) (hr : r = n_bar * u - k)
    (hke : k_bar + 2 * e_bar ≤ d_bar) (hdn : d_bar + 1 ≤ n_bar)
    (hs : s_bar = d_bar - 2 * e_bar - k_bar + 1) (hu_cop : Nat.Coprime u s_bar)
    (hh_le : h ≤ u - v) (hξ : ξ ≠ 0) (hγ_pow : γ ^ u = 1)
    (hγ_inj : Function.Injective (fun g : Fin u ↦ γ ^ (g : ℕ)))
    (hξ_inj : Function.Injective (fun i : Fin n_bar ↦ ξ ^ ((i : ℕ) * u)))
    (i_star : Fin n_bar) {F_fail : Set (Fin u)} (hF_card : F_fail.ncard = h) :
    HasLowAccessRackAwareUERRepair (msrrArrayCode ξ γ n_bar u s_bar r) i_star F_fail
      d_bar e_bar (h * s_bar ^ (n_bar - 1)) (s_bar ^ (n_bar - 1)) := by
  classical
  rw [hasLowAccessRackAwareUERRepair_def]
  let ℓ' : ℕ := s_bar ^ (n_bar - 1)
  let ePunc : Fin ℓ' ≃ PuncturedSubpacket n_bar i_star s_bar :=
    (Fintype.equivFinOfCardEq (card_puncturedSubpacket i_star s_bar)).symm
  let eProd : Fin (h * ℓ') ≃ Fin h × PuncturedSubpacket n_bar i_star s_bar :=
    finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl (Fin h)) ePunc)
  let coords : Fin n_bar → Fin u → Fin ℓ' → Subpacket n_bar s_bar :=
    fun _ _ idx ↦ insertZeroDigit i_star (ePunc idx)
  let combine : Fin n_bar → (Fin u → Fin ℓ' → F) →ₗ[F] (Fin (h * ℓ') → F) :=
    fun _ ↦ mkRackCombine γ ePunc eProd
  refine ⟨coords, combine, fun D hi_star hD ↦ ?_⟩
  let D' : Set {i : Fin n_bar // i ≠ i_star} := {i | i.1 ∈ D}
  let eD : D' ≃ D := survivingHelperEquiv hi_star; let num_checks : ℕ := (n_bar - k_bar) - s_bar
  choose dec_m hdec_m using fun m : Fin h ↦ IsMDSArrayCode.exists_uer_decoder (e_bar := e_bar)
    (isMDSArrayCode_msrrAuxCode (u := u) (s_bar := s_bar) (num_checks := num_checks)
      (m := (m : ℕ)) hξ hξ_inj i_star (by omega))
    ((ncard_survivingHelperSet hi_star).trans hD) (by omega)
  let recMode (dl : ∀ _ : D, Fin (h * ℓ') → F) (m : Fin h) : Subpacket n_bar s_bar → F :=
    recoverHostModeFromAux ξ i_star u hu_cop (m : ℕ)
      (dec_m m (fun i j' ↦ dl (eD i) (eProd.symm (m, j'))))
  refine ⟨fun surv dl ↦ intraRackLinearRecover γ F_fail hF_card (recMode dl, surv),
    fun c hc err herr ↦ ?_⟩
  have hmodes_eq :
      recMode (fun i : D ↦ combine i.1 (fun g t ↦ c (i.1, g) (coords i.1 g t)) + err i) =
        fun m : Fin h ↦ ∑ g : Fin u, (γ ^ ((g : ℕ) * (m : ℕ))) • c (i_star, g) := by
    ext m j; have hm_lt : (m : ℕ) < u - v := lt_of_lt_of_le m.2 hh_le
    have hy_mem := msrrAuxWord_mem_msrrAuxCode (num_checks := num_checks) hγ_pow i_star hc
      fun η hη ↦ mode_index_lt_of_lt_sub hk hv hr (by omega) hm_lt
    have hdl_eq : (fun i : D' ↦ fun j' ↦
          combine (eD i).1 (fun g t ↦ c ((eD i).1, g) (coords (eD i).1 g t)) (eProd.symm (m, j')) +
            err (eD i) (eProd.symm (m, j'))) =
        fun i : D' ↦ msrrAuxWord γ i_star (m : ℕ) c i.1 +
          (fun i' j' ↦ err (eD i') (eProd.symm (m, j'))) i := by
      ext i j'; simp [combine, mkRackCombine_apply, coords, eD, survivingHelperEquiv]
    dsimp [recMode]
    rw [hdl_eq, hdec_m m _ hy_mem _
        (ncard_support_pullback_le eD.injective (fun _ j' ↦ eProd.symm (m, j')) herr),
      recoverHostModeFromAux_msrrAuxWord hξ hγ_pow hu_cop i_star
        (fun w ↦ mode_digit_lt_of_le_sub hk hv hr (by omega) hm_lt w) hc]; rfl
  dsimp only; rw [hmodes_eq]
  exact intraRackLinearRecover_spec hγ_inj F_fail hF_card (fun g ↦ c (i_star, g))
/-- UER `(h, d_bar)`-optimal repair of `msrrArrayCode` for `0 < h ≤ u - v`. -/
theorem hasUEROptimalRepair_msrrArrayCode [Field F] [NeZero s_bar] {ξ γ : F}
    (hk_bar : 1 ≤ k_bar) (hk : k = k_bar * u + v) (hv : v < u) (hr : r = n_bar * u - k)
    (hke : k_bar + 2 * e_bar ≤ d_bar) (hdn : d_bar + 1 ≤ n_bar)
    (hs : s_bar = d_bar - 2 * e_bar - k_bar + 1) (hu_cop : Nat.Coprime u s_bar)
    (hh_pos : 0 < h) (hh_le : h ≤ u - v) (hξ : ξ ≠ 0) (hγ_pow : γ ^ u = 1)
    (hγ_inj : Function.Injective (fun g : Fin u ↦ γ ^ (g : ℕ)))
    (hξ_inj : Function.Injective (fun i : Fin n_bar ↦ ξ ^ ((i : ℕ) * u))) :
    HasUEROptimalRepair (msrrArrayCode ξ γ n_bar u s_bar r) k k_bar h d_bar e_bar := by
  classical
  rw [hasUEROptimalRepair_def]
  have hk_le : k ≤ n_bar * u := by
    have : (k_bar + 1) * u ≤ n_bar * u := Nat.mul_le_mul_right u (by omega); nlinarith
  have hmds := isMDSArrayCode_msrrArrayCode (s_bar := s_bar) hk_le hr hξ hγ_pow hγ_inj hξ_inj
  have hcard_α : Fintype.card (Subpacket n_bar s_bar) = s_bar * s_bar ^ (n_bar - 1) := by
    rw [card_subpacket, ← pow_succ', Nat.sub_add_cancel (by omega)]
  have hdvd : (d_bar - 2 * e_bar - k_bar + 1) ∣ d_bar * h * Fintype.card (Subpacket n_bar s_bar) :=
    by rw [← hs, hcard_α]; exact ⟨d_bar * h * s_bar ^ (n_bar - 1), by ring⟩
  refine ⟨hmds, hk_bar, by omega, by nlinarith, hh_pos, by omega, hke, hdn, hdvd, ?_⟩
  intro i_star F_fail D hF_card hi_star hD
  have hlow := hasLowAccessRackAwareUERRepair_msrrArrayCode
    hk hv hr hke hdn hs hu_cop hh_le hξ hγ_pow hγ_inj hξ_inj i_star hF_card
  refine ⟨fun _ ↦ h * s_bar ^ (n_bar - 1), hlow.hasRackAwareUERLinearRepair hi_star hD, ?_⟩
  let _ : Fintype D := Fintype.ofFinite D
  rw [finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ,
    show Fintype.card D = d_bar by rwa [Set.fintypeCard_eq_ncard], smul_eq_mul, ← hs, hcard_α]
  ring
/-- Finite-field primitive-element corollary for UER `(h, d_bar)`-optimal repair when
`n_bar * u < Fintype.card F`, `ξ` is primitive, and `orderOf γ = u`. -/
theorem hasUEROptimalRepair_msrrArrayCode_of_isPrimitiveRoot [Field F] [Fintype F] [NeZero s_bar]
    {ξ γ : F} (hk_bar : 1 ≤ k_bar) (hk : k = k_bar * u + v) (hv : v < u) (hr : r = n_bar * u - k)
    (hke : k_bar + 2 * e_bar ≤ d_bar) (hdn : d_bar + 1 ≤ n_bar)
    (hs : s_bar = d_bar - 2 * e_bar - k_bar + 1) (hu_cop : Nat.Coprime u s_bar)
    (hh_pos : 0 < h) (hh_le : h ≤ u - v) (hn : n_bar * u < Fintype.card F)
    (hξ : IsPrimitiveRoot ξ (Fintype.card F - 1)) (hγ_ord : orderOf γ = u) :
    HasUEROptimalRepair (msrrArrayCode ξ γ n_bar u s_bar r) k k_bar h d_bar e_bar := by
  have hcard : 1 < Fintype.card F := Fintype.one_lt_card
  have hξ_ord : orderOf ξ = Fintype.card F - 1 := IsPrimitiveRoot.iff_orderOf.mp hξ
  exact hasUEROptimalRepair_msrrArrayCode hk_bar hk hv hr hke hdn hs hu_cop hh_pos hh_le
    (hξ.isUnit (by omega)).ne_zero (hγ_ord ▸ pow_orderOf_eq_one γ)
    (injective_pow_fin_of_orderOf_eq hγ_ord)
    (injective_pow_mul_fin_of_le_orderOf (by omega) (by omega))

/-! ### 3. Theorem 2.5: Two-stage coordinate-level low-access UER repair for `u - v < h ≤ u` -/

/-- Total download bandwidth `d_bar * (u - v) * ℓ' + (d_bar + 1) * (h - (u - v)) * ℓ'` of the
two-stage UER repair scheme for `u - v < h ≤ u`. -/
def msrrLargeFailureBandwidth (d_bar u v h ℓ' : ℕ) : ℕ :=
  d_bar * (u - v) * ℓ' + (d_bar + 1) * (h - (u - v)) * ℓ'
/-- Defining equation for `msrrLargeFailureBandwidth`. -/
theorem msrrLargeFailureBandwidth_def (d_bar u v h ℓ' : ℕ) :
    msrrLargeFailureBandwidth d_bar u v h ℓ' =
      d_bar * (u - v) * ℓ' + (d_bar + 1) * (h - (u - v)) * ℓ' := by rfl
/-- Algebraic identity `msrrLargeFailureBandwidth d_bar u v h ℓ' = d_bar * h * ℓ' +
(h - (u - v)) * ℓ'` when `u - v ≤ h`. -/
theorem msrrLargeFailureBandwidth_eq {ℓ' : ℕ} (huv : u - v ≤ h) :
    msrrLargeFailureBandwidth d_bar u v h ℓ' = d_bar * h * ℓ' + (h - (u - v)) * ℓ' := by
  rw [msrrLargeFailureBandwidth_def,
    show d_bar * (u - v) * ℓ' + (d_bar + 1) * (h - (u - v)) * ℓ' =
      d_bar * ((u - v) + (h - (u - v))) * ℓ' + (h - (u - v)) * ℓ' by ring, Nat.add_sub_of_le huv]
/-- Strict upper bound `msrrLargeFailureBandwidth d_bar u v h ℓ' < (d_bar + 1) * h * ℓ'`. -/
theorem msrrLargeFailureBandwidth_lt {ℓ' : ℕ} (hv : v < u) (huv : u - v ≤ h) (hℓ' : 0 < ℓ') :
    msrrLargeFailureBandwidth d_bar u v h ℓ' < (d_bar + 1) * h * ℓ' := by
  rw [msrrLargeFailureBandwidth_eq huv]
  have : (h - (u - v)) * ℓ' < h * ℓ' := Nat.mul_lt_mul_of_pos_right (by omega) hℓ'; linarith
/-- Ratio of `msrrLargeFailureBandwidth d_bar u v h ℓ'` to `d_bar * h * ℓ'` is `< 1 + 1 / d_bar`. -/
theorem msrrLargeFailureBandwidth_div_lt_one_add_inv_d_bar {ℓ' : ℕ}
    (hd : 0 < d_bar) (hv : v < u) (huv : u - v ≤ h) (hℓ' : 0 < ℓ') :
    (msrrLargeFailureBandwidth d_bar u v h ℓ' : ℚ) /
        ((d_bar : ℚ) * (h : ℚ) * (ℓ' : ℚ)) < 1 + 1 / (d_bar : ℚ) := by
  have : 0 < h := Nat.lt_of_lt_of_le (Nat.sub_pos_of_lt hv) huv
  have : (0 : ℚ) < (d_bar : ℚ) := Nat.cast_pos.mpr hd
  rw [div_lt_iff₀ (by positivity)]
  have hlt : (msrrLargeFailureBandwidth d_bar u v h ℓ' : ℚ) < ((d_bar : ℚ) + 1) * (h : ℚ) * ℓ' :=
    by exact_mod_cast msrrLargeFailureBandwidth_lt hv huv hℓ'
  rwa [show ((d_bar : ℚ) + 1) * (h : ℚ) * ℓ' =
    (1 + 1 / (d_bar : ℚ)) * ((d_bar : ℚ) * (h : ℚ) * ℓ') by field_simp] at hlt
/-- Ratio of `msrrLargeFailureBandwidth d_bar u v h ℓ'` to the `(h, d_bar + 1)` UER cut-set
bound `((d_bar + 1) * h * (s_bar * ℓ')) / (s_bar + 1)` is strictly less than `1 + 1 / s_bar`. -/
theorem msrrLargeFailureBandwidth_ratio_lt_one_add_inv_s_bar {ℓ' : ℕ}
    (hs : 0 < s_bar) (hv : v < u) (huv : u - v ≤ h) (hℓ' : 0 < ℓ') :
    (msrrLargeFailureBandwidth d_bar u v h ℓ' : ℚ) /
        (((d_bar + 1 : ℚ) * (h : ℚ) * ((s_bar * ℓ' : ℕ) : ℚ)) / ((s_bar + 1 : ℕ) : ℚ)) <
      1 + 1 / (s_bar : ℚ) := by
  have : 0 < h := Nat.lt_of_lt_of_le (Nat.sub_pos_of_lt hv) huv
  have : (0 : ℚ) < (s_bar : ℚ) := Nat.cast_pos.mpr hs
  have hnum_pos : (0 : ℚ) < (d_bar + 1 : ℚ) * (h : ℚ) * ((s_bar * ℓ' : ℕ) : ℚ) := by
    rw [Nat.cast_mul]; positivity
  rw [div_lt_iff₀ (div_pos hnum_pos (by positivity))]
  have hlt : (msrrLargeFailureBandwidth d_bar u v h ℓ' : ℚ) < ((d_bar : ℚ) + 1) * (h : ℚ) * ℓ' :=
    by exact_mod_cast msrrLargeFailureBandwidth_lt hv huv hℓ'
  rwa [show ((d_bar : ℚ) + 1) * (h : ℚ) * ℓ' = (1 + 1 / (s_bar : ℚ)) *
    (((d_bar + 1 : ℚ) * (h : ℚ) * ((s_bar * ℓ' : ℕ) : ℚ)) / ((s_bar + 1 : ℕ) : ℚ)) by
      push_cast; field_simp] at hlt
private lemma high_mode_index_lt_of_lt_u {η m : ℕ}
    (hk : k = k_bar * u + v) (hv : v < u) (hr : r = n_bar * u - k)
    (hη : η + s_bar + 1 < n_bar - k_bar) (hm : m < u) : u * (η + s_bar) + m < r := by
  have : (η + s_bar + 2 + k_bar) * u ≤ n_bar * u := Nat.mul_le_mul_right u (by omega)
  have hmv : m + v < 2 * u := by omega
  have : u * (η + s_bar) + m + k < (η + s_bar + 2 + k_bar) * u := by rw [hk]; nlinarith
  omega
private lemma high_mode_digit_lt_of_lt_sub {m : ℕ}
    (hk : k = k_bar * u + v) (hv : v < u) (hr : r = n_bar * u - k)
    (hs : s_bar + 1 ≤ n_bar - k_bar) (hm : m < u) (w : Fin s_bar) : w.1 * u + m < r := by
  simpa [mul_comm] using
    high_mode_index_lt_of_lt_u (η := w.1) (s_bar := 0) hk hv hr (by have := w.2; omega) hm
/-- Two-stage coordinate-level low-access UER repair for `u - v < h ≤ u`: any `h` failed nodes in
host rack `i_star` admit a profile repair scheme from `d_bar + 1` helper racks tolerating `e_bar`
erroneous racks, accessing `s_bar ^ (n_bar - 1)` coordinates per node. -/
theorem hasLowAccessRackAwareUERProfileRepair_msrrArrayCode_large_failure [Field F] [NeZero s_bar]
    {ξ γ : F} (hk : k = k_bar * u + v) (hv : v < u) (hr : r = n_bar * u - k)
    (hke : k_bar + 2 * e_bar ≤ d_bar) (hdn : d_bar + 2 ≤ n_bar)
    (hs : s_bar = d_bar - 2 * e_bar - k_bar + 1) (hu_cop : Nat.Coprime u s_bar)
    (hh_gt : u - v < h) (hh_le : h ≤ u) (hξ : ξ ≠ 0) (hγ_pow : γ ^ u = 1)
    (hγ_inj : Function.Injective (fun g : Fin u ↦ γ ^ (g : ℕ)))
    (hξ_inj : Function.Injective (fun i : Fin n_bar ↦ ξ ^ ((i : ℕ) * u)))
    (i_star : Fin n_bar) {F_fail : Set (Fin u)} (hF_card : F_fail.ncard = h)
    {D : Set (Fin n_bar)} (hi_star : i_star ∉ D) (hD : D.ncard = d_bar + 1) :
    ∃ β : D → ℕ,
      HasLowAccessRackAwareUERProfileRepair (msrrArrayCode ξ γ n_bar u s_bar r) i_star F_fail D
        e_bar (s_bar ^ (n_bar - 1)) β ∧
      (∑ᶠ i : D, β i) = msrrLargeFailureBandwidth d_bar u v h (s_bar ^ (n_bar - 1)) ∧
      (∑ᶠ i : D, β i) < (d_bar + 1) * h * s_bar ^ (n_bar - 1) := by
  classical
  let ℓ' : ℕ := s_bar ^ (n_bar - 1)
  obtain ⟨D₀, hD₀_sub, hD₀_card⟩ := Set.exists_subset_card_eq (by omega : d_bar ≤ D.ncard)
  have hi_star_D₀ : i_star ∉ D₀ := fun h ↦ hi_star (hD₀_sub h)
  let β : D → ℕ := fun i ↦ if i.1 ∈ D₀ then h * ℓ' else (h - (u - v)) * ℓ'
  have hβ_sum : (∑ᶠ i : D, β i) = msrrLargeFailureBandwidth d_bar u v h ℓ' := by
    let _ : Fintype D := Fintype.ofFinite D; rw [finsum_eq_sum_of_fintype]
    let fD := D.toFinset; let fD₀ := D₀.toFinset
    have hfsub : fD₀ ⊆ fD := Set.toFinset_subset_toFinset.mpr hD₀_sub
    have hbij : (∑ i : D, β i) = ∑ x ∈ fD, (if x ∈ fD₀ then h * ℓ' else (h - (u - v)) * ℓ') :=
      Finset.sum_bij (fun i _ ↦ i.1) (fun i _ ↦ Set.mem_toFinset.mpr i.2)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun x hx ↦ ⟨⟨x, Set.mem_toFinset.mp hx⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ by simp [β, fD₀])
    rw [hbij, Finset.sum_ite, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hfsub,
      ← Finset.sdiff_eq_filter, Finset.sum_const, Finset.sum_const,
      Finset.card_sdiff_of_subset hfsub,
      show fD.card = d_bar + 1 by rwa [Set.ncard_eq_toFinset_card'] at hD,
      show fD₀.card = d_bar by rwa [Set.ncard_eq_toFinset_card'] at hD₀_card,
      Nat.add_sub_cancel_left, smul_eq_mul, smul_eq_mul,
      msrrLargeFailureBandwidth_eq (le_of_lt hh_gt)]; ring
  let ePunc : Fin ℓ' ≃ PuncturedSubpacket n_bar i_star s_bar :=
    (Fintype.equivFinOfCardEq (card_puncturedSubpacket i_star s_bar)).symm
  let eFull : Fin (h * ℓ') ≃ Fin h × PuncturedSubpacket n_bar i_star s_bar :=
    finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl (Fin h)) ePunc)
  let eHigh : Fin ((h - (u - v)) * ℓ') ≃
      Fin (h - (u - v)) × PuncturedSubpacket n_bar i_star s_bar :=
    finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl (Fin (h - (u - v)))) ePunc)
  let coords : Fin n_bar → Fin u → Fin ℓ' → Subpacket n_bar s_bar :=
    fun _ _ idx ↦ insertZeroDigit i_star (ePunc idx)
  let idxOf (i : D) (idx : Fin (β i)) : Fin h × PuncturedSubpacket n_bar i_star s_bar :=
    if hi₀ : i.1 ∈ D₀ then eFull (Fin.cast (by simp [β, hi₀]) idx)
    else let p := eHigh (Fin.cast (by simp [β, hi₀]) idx); (⟨(u - v) + p.1.1, by omega⟩, p.2)
  let combine : ∀ i : D, (Fin u → Fin ℓ' → F) →ₗ[F] (Fin (β i) → F) :=
    fun i ↦ mkRackCombine γ ePunc (idxOf i)
  let D₀' : Set {i : Fin n_bar // i ≠ i_star} := {i | i.1 ∈ D₀}
  let D' : Set {i : Fin n_bar // i ≠ i_star} := {i | i.1 ∈ D}
  let eD : D' ≃ D := survivingHelperEquiv hi_star
  let emb₀ : D₀' → D := fun i ↦ ⟨i.1.1, hD₀_sub i.2⟩
  let checks₁ : ℕ := (n_bar - k_bar) - s_bar; let checks₂ : ℕ := (n_bar - k_bar) - s_bar - 1
  choose dec₁ hdec₁ using fun m : ℕ ↦ IsMDSArrayCode.exists_uer_decoder (e_bar := e_bar)
    (isMDSArrayCode_msrrAuxCode (u := u) (s_bar := s_bar) (num_checks := checks₁) (m := m)
      hξ hξ_inj i_star (by omega)) ((ncard_survivingHelperSet hi_star_D₀).trans hD₀_card) (by omega)
  choose dec₂ hdec₂ using fun m : ℕ ↦ IsMDSArrayCode.exists_uer_decoder (e_bar := e_bar)
    (isMDSArrayCode_msrrAuxCode (u := u) (s_bar := s_bar) (num_checks := checks₂) (m := m)
      hξ hξ_inj i_star (by omega)) ((ncard_survivingHelperSet hi_star).trans hD) (by omega)
  let pullLow (m : Fin h) (i : D₀') (j' : PuncturedSubpacket n_bar i_star s_bar) :
      Fin (β (emb₀ i)) :=
    have hi₀ : i.1.1 ∈ D₀ := i.2; Fin.cast (by simp [β, emb₀, hi₀]) (eFull.symm (m, j'))
  let pullHigh (m' : Fin (h - (u - v))) (i : D') (j' : PuncturedSubpacket n_bar i_star s_bar) :
      Fin (β (eD i)) :=
    if hi₀ : i.1.1 ∈ D₀ then Fin.cast (by simp [β, eD, survivingHelperEquiv, hi₀])
      (eFull.symm (⟨(u - v) + m'.1, by omega⟩, j'))
    else Fin.cast (by simp [β, eD, survivingHelperEquiv, hi₀]) (eHigh.symm (m', j'))
  let recMode (dl : ∀ i : D, Fin (β i) → F) (m : Fin h) : Subpacket n_bar s_bar → F :=
    if hm : (m : ℕ) < u - v then recoverHostModeFromAux ξ i_star u hu_cop (m : ℕ)
      (dec₁ (m : ℕ) (fun i j' ↦ dl (emb₀ i) (pullLow m i j')))
    else recoverHostModeFromAux ξ i_star u hu_cop (m : ℕ)
      (dec₂ (m : ℕ) (fun i j' ↦ dl (eD i) (pullHigh ⟨(m : ℕ) - (u - v), by omega⟩ i j')))
  refine ⟨β, ?_, hβ_sum,
    hβ_sum ▸ msrrLargeFailureBandwidth_lt hv (le_of_lt hh_gt) (Nat.pow_pos (NeZero.pos s_bar))⟩
  rw [hasLowAccessRackAwareUERProfileRepair_def]
  refine ⟨hi_star, coords, combine,
    fun surv dl ↦ intraRackLinearRecover γ F_fail hF_card (recMode dl, surv),
    fun c hc err herr ↦ ?_⟩
  have hmodes_eq :
      recMode (fun i : D ↦ combine i (fun g t ↦ c (i.1, g) (coords i.1 g t)) + err i) =
        fun m : Fin h ↦ ∑ g : Fin u, (γ ^ ((g : ℕ) * (m : ℕ))) • c (i_star, g) := by
    ext m j; dsimp [recMode]; by_cases hm : (m : ℕ) < u - v
    · simp only [hm, ↓reduceDIte]
      have hy_mem := msrrAuxWord_mem_msrrAuxCode (num_checks := checks₁) hγ_pow i_star hc
        fun η hη ↦ mode_index_lt_of_lt_sub hk hv hr (by omega) hm
      have hdl_eq : (fun i : D₀' ↦ fun j' ↦
            combine (emb₀ i) (fun g t ↦ c ((emb₀ i).1, g) (coords (emb₀ i).1 g t))
              (pullLow m i j') + err (emb₀ i) (pullLow m i j')) =
          fun i : D₀' ↦ msrrAuxWord γ i_star (m : ℕ) c i.1 +
            (fun i' j' ↦ err (emb₀ i') (pullLow m i' j')) i := by
        ext i j'; have hi₀ : i.1.1 ∈ D₀ := i.2
        simp [pullLow, combine, mkRackCombine_apply, coords, idxOf, emb₀, hi₀]
      rw [hdl_eq, hdec₁ (m : ℕ) _ hy_mem _ (ncard_support_pullback_le (emb := emb₀)
            (fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (fun x : D ↦ x.1) h)))
            (pullLow m) herr),
        recoverHostModeFromAux_msrrAuxWord hξ hγ_pow hu_cop i_star
          (fun w ↦ mode_digit_lt_of_le_sub hk hv hr (by omega) hm w) hc]; rfl
    · simp only [hm, ↓reduceDIte]
      let m' : Fin (h - (u - v)) := ⟨(m : ℕ) - (u - v), by omega⟩
      have hm_lt_u : (m : ℕ) < u := lt_of_lt_of_le m.2 hh_le
      have hm'_add : (u - v) + (m' : ℕ) = (m : ℕ) := by dsimp [m']; omega
      have hy_mem := msrrAuxWord_mem_msrrAuxCode (num_checks := checks₂) hγ_pow i_star hc
        fun η hη ↦ high_mode_index_lt_of_lt_u hk hv hr (by omega) hm_lt_u
      have hdl_eq : (fun i : D' ↦ fun j' ↦
            combine (eD i) (fun g t ↦ c ((eD i).1, g) (coords (eD i).1 g t)) (pullHigh m' i j') +
              err (eD i) (pullHigh m' i j')) =
          fun i : D' ↦ msrrAuxWord γ i_star (m : ℕ) c i.1 +
            (fun i' j' ↦ err (eD i') (pullHigh m' i' j')) i := by
        ext i j'; dsimp [pullHigh, combine]; rw [mkRackCombine_apply]
        by_cases hi₀ : i.1.1 ∈ D₀ <;>
          simp [coords, idxOf, hi₀, hm'_add, show (eD i).1 = i.1.1 from rfl]
      rw [hdl_eq, hdec₂ (m : ℕ) _ hy_mem _ (ncard_support_pullback_le eD.injective
            (pullHigh m') herr),
        recoverHostModeFromAux_msrrAuxWord hξ hγ_pow hu_cop i_star
          (fun w ↦ high_mode_digit_lt_of_lt_sub hk hv hr (by omega) hm_lt_u w) hc]; rfl
  dsimp only; rw [hmodes_eq]
  exact intraRackLinearRecover_spec hγ_inj F_fail hF_card (fun g ↦ c (i_star, g))
/-- Linear-helper UER repair corollary for `u - v < h ≤ u`. -/
theorem hasRackAwareUERLinearRepair_msrrArrayCode_large_failure [Field F] [NeZero s_bar] {ξ γ : F}
    (hk : k = k_bar * u + v) (hv : v < u) (hr : r = n_bar * u - k)
    (hke : k_bar + 2 * e_bar ≤ d_bar) (hdn : d_bar + 2 ≤ n_bar)
    (hs : s_bar = d_bar - 2 * e_bar - k_bar + 1) (hu_cop : Nat.Coprime u s_bar)
    (hh_gt : u - v < h) (hh_le : h ≤ u) (hξ : ξ ≠ 0) (hγ_pow : γ ^ u = 1)
    (hγ_inj : Function.Injective (fun g : Fin u ↦ γ ^ (g : ℕ)))
    (hξ_inj : Function.Injective (fun i : Fin n_bar ↦ ξ ^ ((i : ℕ) * u)))
    (i_star : Fin n_bar) {F_fail : Set (Fin u)} (hF_card : F_fail.ncard = h)
    {D : Set (Fin n_bar)} (hi_star : i_star ∉ D) (hD : D.ncard = d_bar + 1) :
    ∃ β : D → ℕ,
      HasRackAwareUERLinearRepair (msrrArrayCode ξ γ n_bar u s_bar r) i_star F_fail D e_bar β ∧
      (∑ᶠ i : D, β i) = msrrLargeFailureBandwidth d_bar u v h (s_bar ^ (n_bar - 1)) ∧
      (∑ᶠ i : D, β i) < (d_bar + 1) * h * s_bar ^ (n_bar - 1) :=
  let ⟨β, hprof, hsum, hlt⟩ := hasLowAccessRackAwareUERProfileRepair_msrrArrayCode_large_failure
    hk hv hr hke hdn hs hu_cop hh_gt hh_le hξ hγ_pow hγ_inj hξ_inj i_star hF_card hi_star hD
  ⟨β, hprof.hasRackAwareUERLinearRepair, hsum, hlt⟩
end UERRepair
/-! ### 4. Concrete non-degenerate intended-domain witnesses over `ZMod 19` -/
local instance instFactPrimeNineteen : Fact (Nat.Prime 19) := ⟨by decide⟩
private lemma witness_gamma_pow : (7 : ZMod 19) ^ 3 = 1 := by decide
private lemma witness_gamma_inj :
    Function.Injective (fun g : Fin 3 ↦ (7 : ZMod 19) ^ (g : ℕ)) := by decide
private lemma witness_xi_ne_zero : (2 : ZMod 19) ≠ 0 := by decide
private lemma witness_xi_inj5 :
    Function.Injective (fun i : Fin 5 ↦ (2 : ZMod 19) ^ ((i : ℕ) * 3)) := by decide
private lemma witness_xi_inj6 :
    Function.Injective (fun i : Fin 6 ↦ (2 : ZMod 19) ^ ((i : ℕ) * 3)) := by decide
/-- Non-degenerate `ZMod 19` MSRR code (`n_bar=5, u=3, k=4, d_bar=4, e_bar=1, h=2`). -/
def msrrWitnessCode : TauCeti.LinearArrayCode (ZMod 19) (Fin 5 × Fin 3) (Subpacket 5 2) :=
  msrrArrayCode (2 : ZMod 19) (7 : ZMod 19) 5 3 2 11
/-- Defining equation for `msrrWitnessCode`. -/
theorem msrrWitnessCode_def :
    msrrWitnessCode = msrrArrayCode (2 : ZMod 19) (7 : ZMod 19) 5 3 2 11 := by rfl
/-- `msrrWitnessCode` over `ZMod 19` is unconditionally a `(15, 4)` MDS array code. -/
theorem isMDSArrayCode_msrrWitnessCode : TauCeti.IsMDSArrayCode msrrWitnessCode 4 :=
  msrrWitnessCode_def ▸ isMDSArrayCode_msrrArrayCode (by decide) (by decide)
    witness_xi_ne_zero witness_gamma_pow witness_gamma_inj witness_xi_inj5
/-- `msrrWitnessCode` satisfies UER `(h = 2, d_bar = 4)`-optimal repair with `e_bar = 1`. -/
theorem hasUEROptimalRepair_msrrWitnessCode : HasUEROptimalRepair msrrWitnessCode 4 1 2 4 1 :=
  msrrWitnessCode_def ▸ hasUEROptimalRepair_msrrArrayCode (v := 1) (s_bar := 2) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) witness_xi_ne_zero witness_gamma_pow witness_gamma_inj witness_xi_inj5
/-- `msrrWitnessCode` satisfies coordinate-level low-access UER repair (`b = 32, a = 16`). -/
theorem hasLowAccessRackAwareUERRepair_msrrWitnessCode
    (i_star : Fin 5) {F_fail : Set (Fin 3)} (hF_card : F_fail.ncard = 2) :
    HasLowAccessRackAwareUERRepair msrrWitnessCode i_star F_fail 4 1 32 16 :=
  msrrWitnessCode_def ▸ hasLowAccessRackAwareUERRepair_msrrArrayCode
    (k := 4) (k_bar := 1) (v := 1) (r := 11) (d_bar := 4) (e_bar := 1) (s_bar := 2) (h := 2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    witness_xi_ne_zero witness_gamma_pow witness_gamma_inj witness_xi_inj5 i_star hF_card
/-- Non-degenerate `ZMod 19` MSRR code for `u - v < h ≤ u` (`n_bar=6, u=3, k=5, v=2, h=2`). -/
def msrrLargeFailureWitnessCode :
    TauCeti.LinearArrayCode (ZMod 19) (Fin 6 × Fin 3) (Subpacket 6 2) :=
  msrrArrayCode (2 : ZMod 19) (7 : ZMod 19) 6 3 2 13
/-- Defining equation for `msrrLargeFailureWitnessCode`. -/
theorem msrrLargeFailureWitnessCode_def :
    msrrLargeFailureWitnessCode = msrrArrayCode (2 : ZMod 19) (7 : ZMod 19) 6 3 2 13 := by rfl
/-- `msrrLargeFailureWitnessCode` over `ZMod 19` is unconditionally an `(18, 5)` MDS array code. -/
theorem isMDSArrayCode_msrrLargeFailureWitnessCode :
    TauCeti.IsMDSArrayCode msrrLargeFailureWitnessCode 5 :=
  msrrLargeFailureWitnessCode_def ▸ isMDSArrayCode_msrrArrayCode (by decide) (by decide)
    witness_xi_ne_zero witness_gamma_pow witness_gamma_inj witness_xi_inj6
/-- `msrrLargeFailureWitnessCode` achieves low-access UER profile repair (`a=32, 288 < 320`). -/
theorem hasLowAccessRackAwareUERProfileRepair_msrrLargeFailureWitnessCode
    (i_star : Fin 6) {F_fail : Set (Fin 3)} (hF_card : F_fail.ncard = 2)
    {D : Set (Fin 6)} (hi_star : i_star ∉ D) (hD : D.ncard = 5) :
    ∃ β : D → ℕ,
      HasLowAccessRackAwareUERProfileRepair msrrLargeFailureWitnessCode i_star F_fail D 1 32 β ∧
      (∑ᶠ i : D, β i) = 288 ∧ (∑ᶠ i : D, β i) < 320 := by
  rw [msrrLargeFailureWitnessCode_def]
  simpa [msrrLargeFailureBandwidth_def] using
    hasLowAccessRackAwareUERProfileRepair_msrrArrayCode_large_failure
      (k := 5) (k_bar := 1) (v := 2) (r := 13) (d_bar := 4) (e_bar := 1) (s_bar := 2) (h := 2)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) witness_xi_ne_zero witness_gamma_pow witness_gamma_inj
      witness_xi_inj6 i_star hF_card hi_star hD

end Papers.arxiv_2109_08302

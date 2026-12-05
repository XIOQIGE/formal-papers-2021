module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghurumuruhan Ganesan,
   "Law of Large Numbers for Permanents of Random Constrained Matrices",
   arXiv:2112.05627 (2021-12-10), https://arxiv.org/abs/2112.05627. Original paper
   copyright (c) 2021 Ghurumuruhan Ganesan, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md. -/

public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2112_05627.RowCombinatorics

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Distributions.Uniform.Finite
import TauCeti.Probability.HasLaw

/-!
# Random Constrained Matrix Ensembles and Row Marginals

This module formalizes the rowwise independence, single- and pair-entry marginals `(\ref{p_dist})`
and `(\ref{p_dist2})`, and the constrained random matrix ensemble $Y = X \odot Z$ of
`arXiv:2112.05627` (Sections 1 and 2).

## Main declarations

* `Papers.arxiv_2112_05627.iIndepFun_rows_constrainedBinaryMatrices`,
  `Papers.arxiv_2112_05627.prob_entry_eq_one_constrainedBinaryMatrices`,
  `Papers.arxiv_2112_05627.prob_entry_pair_eq_one_constrainedBinaryMatrices`: mutual row
  independence and exact single- and two-entry marginal probabilities.
* `Papers.arxiv_2112_05627.IsConstrainedRandomMatrix`: predicate capturing the joint setup of
  $X \sim \mathrm{Unif}(\mathcal{M})$ independent of an i.i.d. a.s. positive $L^2$ random matrix
  $Z$.

## Source correspondence

* `perm_bd_fin.tex`:
  - Section 1 (`Constrained Random Matrices`, lines 374--383): `IsConstrainedRandomMatrix`.
  - Section 2 (lines 444--453, equations `\label{p_dist}` and `\label{p_dist2}`):
    `iIndepFun_rows_constrainedBinaryMatrices`,
    `prob_entry_eq_one_constrainedBinaryMatrices`,
    `prob_entry_pair_eq_one_constrainedBinaryMatrices`.

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2112_05627

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

section UniformRowMarginals

/-- If `X` is uniformly distributed on `constrainedBinaryMatrices n r`, then each row `X · i` is
uniformly distributed on `rowBinaryVectors n (r i)`. -/
theorem row_uniformOn_constrainedBinaryMatrices {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} {r : Fin n → ℕ} (hr : ∀ i : Fin n, r i ≤ n)
    {X : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hX : HasLaw X (uniformOn (constrainedBinaryMatrices n r)) P) (i : Fin n) :
    HasLaw (fun ω j ↦ X ω i j) (uniformOn (rowBinaryVectors n (r i))) P := by
  have hrow_law : HasLaw (fun M : Matrix (Fin n) (Fin n) ℝ ↦ fun j ↦ M i j)
      (uniformOn (rowBinaryVectors n (r i))) (uniformOn (constrainedBinaryMatrices n r)) := by
    have hmeas : Measurable (fun M : Matrix (Fin n) (Fin n) ℝ ↦ fun j ↦ M i j) :=
      Measurable.of_eval fun j ↦ Matrix.measurable_apply
    refine ⟨hmeas.aemeasurable, ?_⟩
    rw [uniformOn_constrainedBinaryMatrices_eq_map_pi,
      Measure.map_map hmeas (Matrix.measurable_of (Fin n) (Fin n) ℝ)]
    have hcomp : ((fun M : Matrix (Fin n) (Fin n) ℝ ↦ fun j ↦ M i j) ∘
        (Matrix.of : (Fin n → Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)) = Function.eval i := rfl
    rw [hcomp]
    have hprob : ∀ k : Fin n, IsProbabilityMeasure (uniformOn (rowBinaryVectors n (r k))) := fun k ↦
      isProbabilityMeasure_uniformOn (finite_rowBinaryVectors n (r k))
        (nonempty_rowBinaryVectors_iff.mpr (hr k))
    exact (measurePreserving_eval (fun k : Fin n ↦ uniformOn (rowBinaryVectors n (r k))) i).map_eq
  exact hrow_law.fun_comp hX

/-- The rows of a uniformly chosen matrix in `constrainedBinaryMatrices n r` are mutually
independent. -/
theorem iIndepFun_rows_constrainedBinaryMatrices {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} {r : Fin n → ℕ} (hr : ∀ i : Fin n, r i ≤ n)
    {X : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hX : HasLaw X (uniformOn (constrainedBinaryMatrices n r)) P) :
    iIndepFun (fun i : Fin n ↦ fun ω j ↦ X ω i j) P := by
  have hprobP : IsProbabilityMeasure P := by
    have hU := isProbabilityMeasure_uniformOn_constrainedBinaryMatrices hr
    refine ⟨?_⟩
    have h1 : P Set.univ = (P.map X) Set.univ :=
      (Measure.map_apply_of_aemeasurable hX.aemeasurable MeasurableSet.univ).symm
    rw [h1, hX.map_eq, measure_univ]
  have hmeas_rows : ∀ i : Fin n, AEMeasurable (fun ω j ↦ X ω i j) P := fun i ↦
    (row_uniformOn_constrainedBinaryMatrices hr hX i).aemeasurable
  rw [iIndepFun_iff_map_fun_eq_pi_map hmeas_rows]
  have hpi : (fun ω (i j : Fin n) ↦ X ω i j) =
      (Matrix.ofMeasurableEquiv (Fin n) (Fin n) ℝ).symm ∘ X := rfl
  rw [hpi, ← AEMeasurable.map_map_of_aemeasurable
    (Matrix.ofMeasurableEquiv (Fin n) (Fin n) ℝ).symm.measurable.aemeasurable hX.aemeasurable,
    hX.map_eq, uniformOn_constrainedBinaryMatrices_eq_map_pi]
  have hid : ((Matrix.ofMeasurableEquiv (Fin n) (Fin n) ℝ).symm ∘
      (Matrix.of : (Fin n → Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)) = id := rfl
  rw [Measure.map_map (Matrix.ofMeasurableEquiv (Fin n) (Fin n) ℝ).symm.measurable
    (Matrix.measurable_of (Fin n) (Fin n) ℝ), hid, Measure.map_id]
  congr 1
  funext i
  exact (row_uniformOn_constrainedBinaryMatrices hr hX i).map_eq.symm

/-- Almost every realization of `X` lies in `constrainedBinaryMatrices n r`. -/
theorem ae_mem_constrainedBinaryMatrices {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} {r : Fin n → ℕ} (_hr : ∀ i : Fin n, r i ≤ n)
    {X : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hX : HasLaw X (uniformOn (constrainedBinaryMatrices n r)) P) :
    ∀ᵐ ω ∂P, X ω ∈ constrainedBinaryMatrices n r := by
  rw [ae_iff]
  have hpre : P {a : Ω | X a ∉ constrainedBinaryMatrices n r} =
      P (X ⁻¹' (constrainedBinaryMatrices n r)ᶜ) := rfl
  rw [hpre, ← Measure.map_apply_of_aemeasurable hX.aemeasurable
    (finite_constrainedBinaryMatrices n r).measurableSet.compl, hX.map_eq]
  exact uniformOn_eq_zero_iff (finite_constrainedBinaryMatrices n r) |>.mpr
    (Set.inter_compl_self _)

/-- Almost every entry `X ω i j` takes value `0` or `1`. -/
theorem ae_entry_zero_or_one_constrainedBinaryMatrices {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} {r : Fin n → ℕ} (hr : ∀ i : Fin n, r i ≤ n)
    {X : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hX : HasLaw X (uniformOn (constrainedBinaryMatrices n r)) P) :
    ∀ᵐ ω ∂P, ∀ i j : Fin n, X ω i j = 0 ∨ X ω i j = 1 := by
  filter_upwards [ae_mem_constrainedBinaryMatrices hr hX] with ω hω i j
  exact (hω i).1 j

private lemma uniformOn_rowBinaryVectors_real_apply_eq_one {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n)
    (j : Fin n) :
    (uniformOn (rowBinaryVectors n k)).real {v : Fin n → ℝ | v j = 1} = (k : ℝ) / (n : ℝ) := by
  classical
  let s := (finite_rowBinaryVectors n k).toFinset
  let t := s.filter fun v ↦ v j = 1
  have hs_coe : (s : Set (Fin n → ℝ)) = rowBinaryVectors n k := Set.Finite.coe_toFinset _
  rw [measureReal_def, ← uniformOn_inter_self (finite_rowBinaryVectors n k), ← hs_coe]
  have hset : (s : Set (Fin n → ℝ)) ∩ {v : Fin n → ℝ | v j = 1} = (t : Set (Fin n → ℝ)) := by
    ext v; simp [t]
  rw [hset, uniformOn_apply_finset]
  have hsub : t ⊆ s := Finset.filter_subset _ _
  rw [Finset.inter_eq_right.mpr hsub, ENNReal.toReal_div]
  simp only [ENNReal.toReal_natCast]
  have hs_card : s.card = n.choose k := card_toFinset_rowBinaryVectors n k
  have ht_card : t.card = if 1 ≤ k then (n - 1).choose (k - 1) else 0 :=
    card_filter_rowBinaryVectors_eq_one n k j
  have hchoose_pos : 0 < n.choose k := Nat.choose_pos hk
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [hs_card, ht_card, div_eq_div_iff (Nat.cast_ne_zero.mpr hchoose_pos.ne') hn_pos.ne']
  by_cases hk1 : 1 ≤ k
  · simp only [hk1, ↓reduceIte]
    have hid : (n - 1).choose (k - 1) * n = k * n.choose k := by
      have hsucc := Nat.add_one_mul_choose_eq (n - 1) (k - 1)
      rw [Nat.sub_add_cancel hn, Nat.sub_add_cancel hk1] at hsucc
      linarith
    exact_mod_cast hid
  · have hk0 : k = 0 := by omega
    subst hk0
    simp

private lemma uniformOn_rowBinaryVectors_real_apply_pair_eq_one {n k : ℕ} (hn : 2 ≤ n) (hk : k ≤ n)
    {j₁ j₂ : Fin n} (hjne : j₁ ≠ j₂) :
    (uniformOn (rowBinaryVectors n k)).real {v : Fin n → ℝ | v j₁ = 1 ∧ v j₂ = 1} =
      (k : ℝ) * ((k : ℝ) - 1) / ((n : ℝ) * ((n : ℝ) - 1)) := by
  classical
  let s := (finite_rowBinaryVectors n k).toFinset
  let t := s.filter fun v ↦ v j₁ = 1 ∧ v j₂ = 1
  have hs_coe : (s : Set (Fin n → ℝ)) = rowBinaryVectors n k := Set.Finite.coe_toFinset _
  rw [measureReal_def, ← uniformOn_inter_self (finite_rowBinaryVectors n k), ← hs_coe]
  have hset : (s : Set (Fin n → ℝ)) ∩ {v : Fin n → ℝ | v j₁ = 1 ∧ v j₂ = 1} =
      (t : Set (Fin n → ℝ)) := by
    ext v; simp [t]
  rw [hset, uniformOn_apply_finset, Finset.inter_eq_right.mpr (Finset.filter_subset _ _),
    ENNReal.toReal_div]
  simp only [ENNReal.toReal_natCast]
  have hs_card : s.card = n.choose k := card_toFinset_rowBinaryVectors n k
  have ht_card : t.card = if 2 ≤ k then (n - 2).choose (k - 2) else 0 :=
    card_filter_rowBinaryVectors_pair_eq_one k hjne
  have hchoose_pos : 0 < n.choose k := Nat.choose_pos hk
  have hden_pos : (0 : ℝ) < (n : ℝ) * ((n : ℝ) - 1) := by
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  rw [hs_card, ht_card, div_eq_div_iff (Nat.cast_ne_zero.mpr hchoose_pos.ne') hden_pos.ne']
  by_cases hk2 : 2 ≤ k
  · simp only [hk2, ↓reduceIte]
    have hid1 := Nat.add_one_mul_choose_eq (n - 1) (k - 1)
    have hid2 := Nat.add_one_mul_choose_eq (n - 2) (k - 2)
    have hn1 : n - 1 + 1 = n := by omega
    have hk1 : k - 1 + 1 = k := by omega
    have hn2 : n - 2 + 1 = n - 1 := by omega
    have hk2' : k - 2 + 1 = k - 1 := by omega
    rw [hn1, hk1] at hid1
    rw [hn2, hk2'] at hid2
    have hnat : (n - 2).choose (k - 2) * (n * (n - 1)) = k * (k - 1) * n.choose k := by
      calc (n - 2).choose (k - 2) * (n * (n - 1))
          = n * ((n - 1) * (n - 2).choose (k - 2)) := by ring
        _ = n * ((n - 1).choose (k - 1) * (k - 1)) := by rw [hid2]
        _ = (k - 1) * (n * (n - 1).choose (k - 1)) := by ring
        _ = (k - 1) * (n.choose k * k) := by rw [hid1]
        _ = k * (k - 1) * n.choose k := by ring
    have hcast : ((n - 2).choose (k - 2) : ℝ) * ((n : ℝ) * ((n : ℝ) - 1)) =
        (k : ℝ) * ((k : ℝ) - 1) * (n.choose k : ℝ) := by
      have hsub_n : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
      have hsub_k : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
      rw [← hsub_n, ← hsub_k]
      exact_mod_cast hnat
    exact hcast
  · simp only [hk2, ↓reduceIte]
    have hk01 : k = 0 ∨ k = 1 := by omega
    rcases hk01 with rfl | rfl <;> simp

/-- **Single-entry marginal probability**:
$\mathbb{P}(X_{i,j} = 1) = \frac{r_i}{n}$. -/
theorem prob_entry_eq_one_constrainedBinaryMatrices {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} (hn : 1 ≤ n) {r : Fin n → ℕ} (hr : ∀ i : Fin n, r i ≤ n)
    {X : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hX : HasLaw X (uniformOn (constrainedBinaryMatrices n r)) P) (i j : Fin n) :
    P.real {ω : Ω | X ω i j = 1} = (r i : ℝ) / (n : ℝ) := by
  have hrow := row_uniformOn_constrainedBinaryMatrices hr hX i
  have hmeas_set : MeasurableSet {v : Fin n → ℝ | v j = 1} :=
    (measurableSet_singleton (1 : ℝ)).preimage (measurable_pi_apply j)
  have hpre : {ω : Ω | X ω i j = 1} = (fun ω k ↦ X ω i k) ⁻¹' {v : Fin n → ℝ | v j = 1} := rfl
  rw [hpre, measureReal_def, ← Measure.map_apply_of_aemeasurable hrow.aemeasurable hmeas_set,
    hrow.map_eq, ← measureReal_def]
  exact uniformOn_rowBinaryVectors_real_apply_eq_one hn (hr i) j

/-- Binomial formula form of `\label{p_dist}` when `1 ≤ r i`:
$\mathbb{P}(X_{i,j} = 1) = \frac{\binom{n-1}{r_i-1}}{\binom{n}{r_i}} = \frac{r_i}{n}$. -/
theorem prob_entry_eq_one_choose_constrainedBinaryMatrices {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} (hn : 1 ≤ n) {r : Fin n → ℕ} (hr : ∀ i : Fin n, r i ≤ n)
    {X : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hX : HasLaw X (uniformOn (constrainedBinaryMatrices n r)) P) {i : Fin n} (hri : 1 ≤ r i)
    (j : Fin n) :
    P.real {ω : Ω | X ω i j = 1} =
      ((n - 1).choose (r i - 1) : ℝ) / (n.choose (r i) : ℝ) := by
  rw [prob_entry_eq_one_constrainedBinaryMatrices hn hr hX i j]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hchoose_pos : (0 : ℝ) < (n.choose (r i) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (hr i))
  rw [div_eq_div_iff hn_pos.ne' hchoose_pos.ne']
  have hsucc := Nat.add_one_mul_choose_eq (n - 1) (r i - 1)
  rw [Nat.sub_add_cancel hn, Nat.sub_add_cancel hri] at hsucc
  have hcast : ((r i : ℝ) * (n.choose (r i) : ℝ)) = (((n - 1).choose (r i - 1) : ℝ) * (n : ℝ)) := by
    exact_mod_cast (by linarith : r i * n.choose (r i) = (n - 1).choose (r i - 1) * n)
  exact hcast

/-- **Pair-entry marginal probability**:
for $j_1 \ne j_2$, $\mathbb{P}(X_{i,j_1} = 1, X_{i,j_2} = 1) = \frac{r_i(r_i - 1)}{n(n - 1)}$. -/
theorem prob_entry_pair_eq_one_constrainedBinaryMatrices {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} (hn : 2 ≤ n) {r : Fin n → ℕ} (hr : ∀ i : Fin n, r i ≤ n)
    {X : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hX : HasLaw X (uniformOn (constrainedBinaryMatrices n r)) P)
    (i : Fin n) {j₁ j₂ : Fin n} (hjne : j₁ ≠ j₂) :
    P.real {ω : Ω | X ω i j₁ = 1 ∧ X ω i j₂ = 1} =
      (r i : ℝ) * ((r i : ℝ) - 1) / ((n : ℝ) * ((n : ℝ) - 1)) := by
  have hrow := row_uniformOn_constrainedBinaryMatrices hr hX i
  have hmeas_set : MeasurableSet {v : Fin n → ℝ | v j₁ = 1 ∧ v j₂ = 1} :=
    ((measurableSet_singleton (1 : ℝ)).preimage (measurable_pi_apply j₁)).inter
      ((measurableSet_singleton (1 : ℝ)).preimage (measurable_pi_apply j₂))
  have hpre : {ω : Ω | X ω i j₁ = 1 ∧ X ω i j₂ = 1} =
      (fun ω k ↦ X ω i k) ⁻¹' {v : Fin n → ℝ | v j₁ = 1 ∧ v j₂ = 1} := rfl
  rw [hpre, measureReal_def, ← Measure.map_apply_of_aemeasurable hrow.aemeasurable hmeas_set,
    hrow.map_eq, ← measureReal_def]
  exact uniformOn_rowBinaryVectors_real_apply_pair_eq_one hn (hr i) hjne

/-- Expectation of a single entry $X_{i,j}$ equals $r_i / n$. -/
theorem integral_entry_constrainedBinaryMatrices {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} (hn : 1 ≤ n) {r : Fin n → ℕ} (hr : ∀ i : Fin n, r i ≤ n)
    {X : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hX : HasLaw X (uniformOn (constrainedBinaryMatrices n r)) P) (i j : Fin n) :
    ∫ ω, X ω i j ∂P = (r i : ℝ) / (n : ℝ) := by
  classical
  have hrow := row_uniformOn_constrainedBinaryMatrices hr hX i
  have hev : Measurable (fun v : Fin n → ℝ ↦ v j) := measurable_pi_apply j
  have hint_eq := hrow.integral_comp hev.aestronglyMeasurable
  change ∫ ω, X ω i j ∂P = ∫ v : Fin n → ℝ, v j ∂uniformOn (rowBinaryVectors n (r i)) at hint_eq
  rw [hint_eq]
  let s := (finite_rowBinaryVectors n (r i)).toFinset
  have hs_coe : (s : Set (Fin n → ℝ)) = rowBinaryVectors n (r i) := Set.Finite.coe_toFinset _
  rw [← hs_coe, Finset.integral_uniformOn_finset, smul_eq_mul]
  have hsum : ∑ v ∈ s, v j = ((s.filter fun v ↦ v j = 1).card : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    have hv_mem : v ∈ rowBinaryVectors n (r i) :=
      (finite_rowBinaryVectors n (r i)).mem_toFinset.mp hv
    rcases (mem_rowBinaryVectors_iff.mp hv_mem).1 j with h0 | h1
    · simp [h0]
    · simp [h1]
  rw [hsum, inv_mul_eq_div]
  have hprob := uniformOn_rowBinaryVectors_real_apply_eq_one hn (hr i) j
  rw [measureReal_def, ← uniformOn_inter_self (finite_rowBinaryVectors n (r i)), ← hs_coe] at hprob
  have hinter : (s : Set (Fin n → ℝ)) ∩ {v : Fin n → ℝ | v j = 1} =
      ((s.filter fun v ↦ v j = 1 : Finset (Fin n → ℝ)) : Set (Fin n → ℝ)) := by
    ext v; simp
  rw [hinter, uniformOn_apply_finset,
    Finset.inter_eq_right.mpr (Finset.filter_subset _ _), ENNReal.toReal_div] at hprob
  simpa using hprob

/-- Second moment of a single entry $X_{i,j}$ equals $r_i / n$. -/
theorem integral_entry_sq_constrainedBinaryMatrices {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} (hn : 1 ≤ n) {r : Fin n → ℕ} (hr : ∀ i : Fin n, r i ≤ n)
    {X : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hX : HasLaw X (uniformOn (constrainedBinaryMatrices n r)) P) (i j : Fin n) :
    ∫ ω, (X ω i j) ^ 2 ∂P = (r i : ℝ) / (n : ℝ) := by
  have heq : (fun ω ↦ (X ω i j) ^ 2) =ᵐ[P] (fun ω ↦ X ω i j) := by
    filter_upwards [ae_entry_zero_or_one_constrainedBinaryMatrices hr hX] with ω hω
    rcases hω i j with h | h <;> simp [h]
  rw [integral_congr_ae heq]
  exact integral_entry_constrainedBinaryMatrices hn hr hX i j

/-- Cross-expectation $\mathbb{E}[X_{i,j_1} X_{i,j_2}] = \frac{r_i(r_i - 1)}{n(n - 1)}$ for
distinct columns $j_1 \ne j_2$. -/
theorem integral_entry_mul_entry_constrainedBinaryMatrices {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} (hn : 2 ≤ n) {r : Fin n → ℕ} (hr : ∀ i : Fin n, r i ≤ n)
    {X : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hX : HasLaw X (uniformOn (constrainedBinaryMatrices n r)) P)
    (i : Fin n) {j₁ j₂ : Fin n} (hjne : j₁ ≠ j₂) :
    ∫ ω, X ω i j₁ * X ω i j₂ ∂P =
      (r i : ℝ) * ((r i : ℝ) - 1) / ((n : ℝ) * ((n : ℝ) - 1)) := by
  classical
  have hrow := row_uniformOn_constrainedBinaryMatrices hr hX i
  have hev : Measurable (fun v : Fin n → ℝ ↦ v j₁ * v j₂) :=
    (measurable_pi_apply j₁).mul (measurable_pi_apply j₂)
  have hint_eq := hrow.integral_comp hev.aestronglyMeasurable
  change ∫ ω, X ω i j₁ * X ω i j₂ ∂P =
      ∫ v : Fin n → ℝ, v j₁ * v j₂ ∂uniformOn (rowBinaryVectors n (r i)) at hint_eq
  rw [hint_eq]
  let s := (finite_rowBinaryVectors n (r i)).toFinset
  have hs_coe : (s : Set (Fin n → ℝ)) = rowBinaryVectors n (r i) := Set.Finite.coe_toFinset _
  rw [← hs_coe, Finset.integral_uniformOn_finset, smul_eq_mul]
  have hsum : ∑ v ∈ s, v j₁ * v j₂ =
      ((s.filter fun v ↦ v j₁ = 1 ∧ v j₂ = 1).card : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    have hv_mem : v ∈ rowBinaryVectors n (r i) :=
      (finite_rowBinaryVectors n (r i)).mem_toFinset.mp hv
    rcases (mem_rowBinaryVectors_iff.mp hv_mem).1 j₁ with h₁ | h₁ <;>
      rcases (mem_rowBinaryVectors_iff.mp hv_mem).1 j₂ with h₂ | h₂ <;> simp [h₁, h₂]
  rw [hsum, inv_mul_eq_div]
  have hprob := uniformOn_rowBinaryVectors_real_apply_pair_eq_one hn (hr i) hjne
  rw [measureReal_def, ← uniformOn_inter_self (finite_rowBinaryVectors n (r i)), ← hs_coe] at hprob
  have hinter : (s : Set (Fin n → ℝ)) ∩ {v : Fin n → ℝ | v j₁ = 1 ∧ v j₂ = 1} =
      ((s.filter fun v ↦ v j₁ = 1 ∧ v j₂ = 1 : Finset (Fin n → ℝ)) : Set (Fin n → ℝ)) := by
    ext v; simp
  rw [hinter, uniformOn_apply_finset,
    Finset.inter_eq_right.mpr (Finset.filter_subset _ _), ENNReal.toReal_div] at hprob
  simpa using hprob

end UniformRowMarginals

section Ensemble

/-- **Random constrained matrix ensemble** (`arXiv:2112.05627`, Section 1):
on a probability space `(Ω, P)` with `1 ≤ n` and deterministic row counts `1 ≤ r i ≤ n`,
`X` is uniformly distributed on `constrainedBinaryMatrices n r`, independent of `Z`,
and the entries of `Z` are mutually independent, identically distributed, almost surely
positive, and square-integrable (`L²`). -/
def IsConstrainedRandomMatrix {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {n : ℕ} (hn : 1 ≤ n) (r : Fin n → ℕ) (X Z : Ω → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsProbabilityMeasure P ∧
    (∀ i : Fin n, 1 ≤ r i ∧ r i ≤ n) ∧
    HasLaw X (uniformOn (constrainedBinaryMatrices n r)) P ∧
    IndepFun X Z P ∧
    iIndepFun (fun p : Fin n × Fin n ↦ fun ω ↦ Z ω p.1 p.2) P ∧
    (∀ i j : Fin n, Measurable (fun ω ↦ Z ω i j)) ∧
    (∀ i j : Fin n, IdentDistrib (fun ω ↦ Z ω i j) (fun ω ↦ Z ω ⟨0, hn⟩ ⟨0, hn⟩) P P) ∧
    (∀ i j : Fin n, ∀ᵐ ω ∂P, 0 < Z ω i j) ∧
    MemLp (fun ω ↦ Z ω ⟨0, hn⟩ ⟨0, hn⟩) 2 P

/-- Definitional unfolding of `IsConstrainedRandomMatrix`. -/
theorem isConstrainedRandomMatrix_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {n : ℕ} (hn : 1 ≤ n) (r : Fin n → ℕ) (X Z : Ω → Matrix (Fin n) (Fin n) ℝ) :
    IsConstrainedRandomMatrix P hn r X Z =
      (IsProbabilityMeasure P ∧
        (∀ i : Fin n, 1 ≤ r i ∧ r i ≤ n) ∧
        HasLaw X (uniformOn (constrainedBinaryMatrices n r)) P ∧
        IndepFun X Z P ∧
        iIndepFun (fun p : Fin n × Fin n ↦ fun ω ↦ Z ω p.1 p.2) P ∧
        (∀ i j : Fin n, Measurable (fun ω ↦ Z ω i j)) ∧
        (∀ i j : Fin n, IdentDistrib (fun ω ↦ Z ω i j) (fun ω ↦ Z ω ⟨0, hn⟩ ⟨0, hn⟩) P P) ∧
        (∀ i j : Fin n, ∀ᵐ ω ∂P, 0 < Z ω i j) ∧
        MemLp (fun ω ↦ Z ω ⟨0, hn⟩ ⟨0, hn⟩) 2 P) :=
  rfl

/-- Logical equivalence characterizing `IsConstrainedRandomMatrix`. -/
@[simp, grind =]
theorem isConstrainedRandomMatrix_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {hn : 1 ≤ n} {r : Fin n → ℕ} {X Z : Ω → Matrix (Fin n) (Fin n) ℝ} :
    IsConstrainedRandomMatrix P hn r X Z ↔
      (IsProbabilityMeasure P ∧
        (∀ i : Fin n, 1 ≤ r i ∧ r i ≤ n) ∧
        HasLaw X (uniformOn (constrainedBinaryMatrices n r)) P ∧
        IndepFun X Z P ∧
        iIndepFun (fun p : Fin n × Fin n ↦ fun ω ↦ Z ω p.1 p.2) P ∧
        (∀ i j : Fin n, Measurable (fun ω ↦ Z ω i j)) ∧
        (∀ i j : Fin n, IdentDistrib (fun ω ↦ Z ω i j) (fun ω ↦ Z ω ⟨0, hn⟩ ⟨0, hn⟩) P P) ∧
        (∀ i j : Fin n, ∀ᵐ ω ∂P, 0 < Z ω i j) ∧
        MemLp (fun ω ↦ Z ω ⟨0, hn⟩ ⟨0, hn⟩) 2 P) :=
  Iff.rfl

namespace IsConstrainedRandomMatrix

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ} {hn : 1 ≤ n}
  {r : Fin n → ℕ} {X Z : Ω → Matrix (Fin n) (Fin n) ℝ}

/-- Every entry `Z ω i j` belongs to `L²(P)`. -/
theorem memLp_Z_entry (h : IsConstrainedRandomMatrix P hn r X Z) (i j : Fin n) :
    MemLp (fun ω ↦ Z ω i j) 2 P :=
  (h.2.2.2.2.2.2.1 i j).symm.memLp_snd h.2.2.2.2.2.2.2.2

/-- Every entry `Z ω i j` is integrable under `P`. -/
theorem integrable_Z_entry (h : IsConstrainedRandomMatrix P hn r X Z) (i j : Fin n) :
    Integrable (fun ω ↦ Z ω i j) P := by
  have : IsProbabilityMeasure P := h.1
  exact (h.memLp_Z_entry i j).integrable one_le_two

/-- Every squared entry `(Z ω i j) ^ 2` is integrable under `P`. -/
theorem integrable_Z_entry_sq (h : IsConstrainedRandomMatrix P hn r X Z) (i j : Fin n) :
    Integrable (fun ω ↦ (Z ω i j) ^ 2) P :=
  (h.memLp_Z_entry i j).integrable_sq

/-- All entries `Z ω i j` have the same expectation $\nu = \mathbb{E}[Z_{1,1}]$. -/
theorem integral_Z_entry_eq (h : IsConstrainedRandomMatrix P hn r X Z) (i j : Fin n) :
    ∫ ω, Z ω i j ∂P = ∫ ω, Z ω ⟨0, hn⟩ ⟨0, hn⟩ ∂P :=
  (h.2.2.2.2.2.2.1 i j).integral_eq

/-- All entries `Z ω i j` have the same second moment $\delta = \mathbb{E}[Z_{1,1}^2]$. -/
theorem integral_Z_entry_sq_eq (h : IsConstrainedRandomMatrix P hn r X Z) (i j : Fin n) :
    ∫ ω, (Z ω i j) ^ 2 ∂P = ∫ ω, (Z ω ⟨0, hn⟩ ⟨0, hn⟩) ^ 2 ∂P :=
  ((h.2.2.2.2.2.2.1 i j).comp (measurable_id.pow_const 2)).integral_eq

/-- The common entry expectation $\nu = \mathbb{E}[Z_{1,1}]$ is strictly positive. -/
theorem integral_Z_pos (h : IsConstrainedRandomMatrix P hn r X Z) :
    0 < ∫ ω, Z ω ⟨0, hn⟩ ⟨0, hn⟩ ∂P := by
  have : IsProbabilityMeasure P := h.1
  have hint := h.integrable_Z_entry ⟨0, hn⟩ ⟨0, hn⟩
  have hae_nn : (0 : Ω → ℝ) ≤ᵐ[P] fun ω ↦ Z ω ⟨0, hn⟩ ⟨0, hn⟩ :=
    (h.2.2.2.2.2.2.2.1 ⟨0, hn⟩ ⟨0, hn⟩).mono fun _ hpos ↦ hpos.le
  have hnonneg : 0 ≤ ∫ ω, Z ω ⟨0, hn⟩ ⟨0, hn⟩ ∂P := integral_nonneg_of_ae hae_nn
  refine lt_of_le_of_ne hnonneg fun h0 ↦ ?_
  have hae0 : (fun ω ↦ Z ω ⟨0, hn⟩ ⟨0, hn⟩) =ᵐ[P] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hae_nn hint).mp h0.symm
  have hbad : ∀ᵐ ω ∂P, False :=
    (h.2.2.2.2.2.2.2.1 ⟨0, hn⟩ ⟨0, hn⟩).mp (hae0.mono fun ω h1 h2 ↦ by
      change Z ω ⟨0, hn⟩ ⟨0, hn⟩ = 0 at h1
      linarith)
  have hne : (ae P).NeBot := ae_neBot.mpr (IsProbabilityMeasure.ne_zero P)
  obtain ⟨_, hfalse⟩ := hbad.exists
  exact hfalse

/-- Jensen / Cauchy--Schwarz second-moment inequality: $\nu^2 \le \delta$. -/
theorem sq_integral_Z_le_integral_Z_sq (h : IsConstrainedRandomMatrix P hn r X Z) :
    (∫ ω, Z ω ⟨0, hn⟩ ⟨0, hn⟩ ∂P) ^ 2 ≤ ∫ ω, (Z ω ⟨0, hn⟩ ⟨0, hn⟩) ^ 2 ∂P := by
  have : IsProbabilityMeasure P := h.1
  have hv := variance_nonneg (fun ω ↦ Z ω ⟨0, hn⟩ ⟨0, hn⟩) P
  rw [variance_eq_sub h.2.2.2.2.2.2.2.2] at hv
  simpa only [Pi.pow_apply, sub_nonneg] using hv

/-- The common second moment $\delta = \mathbb{E}[Z_{1,1}^2]$ is strictly positive. -/
theorem integral_Z_sq_pos (h : IsConstrainedRandomMatrix P hn r X Z) :
    0 < ∫ ω, (Z ω ⟨0, hn⟩ ⟨0, hn⟩) ^ 2 ∂P :=
  lt_of_lt_of_le (sq_pos_of_pos h.integral_Z_pos) h.sq_integral_Z_le_integral_Z_sq

/-- Every entry `X ω i j` of `X` is a.e. in `{0, 1}`. -/
theorem ae_entry_X_zero_or_one (h : IsConstrainedRandomMatrix P hn r X Z) :
    ∀ᵐ ω ∂P, ∀ i j : Fin n, X ω i j = 0 ∨ X ω i j = 1 :=
  ae_entry_zero_or_one_constrainedBinaryMatrices (fun i ↦ (h.2.1 i).2) h.2.2.1

/-- Every entry `X ω i j` belongs to `L²(P)` (in fact `L^∞(P)`). -/
theorem memLp_X_entry (h : IsConstrainedRandomMatrix P hn r X Z) (i j : Fin n) :
    MemLp (fun ω ↦ X ω i j) 2 P := by
  have : IsProbabilityMeasure P := h.1
  have hmeas : AEStronglyMeasurable (fun ω ↦ X ω i j) P :=
    ((Matrix.measurable_apply (i := i) (j := j)).aemeasurable.comp_aemeasurable
      h.2.2.1.aemeasurable).aestronglyMeasurable
  exact MemLp.of_bound hmeas 1 ((h.ae_entry_X_zero_or_one).mono fun ω hω ↦ by
    rcases hω i j with hval | hval <;> simp [hval])

end IsConstrainedRandomMatrix

end Ensemble

end Papers.arxiv_2112_05627

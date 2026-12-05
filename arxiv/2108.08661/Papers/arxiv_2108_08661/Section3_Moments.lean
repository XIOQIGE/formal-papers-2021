module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Etienne Bellin, "Asymptotic behaviour of
   the first positions of uniform parking functions", arXiv:2108.08661,
   https://arxiv.org/abs/2108.08661, DOI: https://doi.org/10.1017/jpr.2022.131. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_08661.Section3_TotalVariation

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Probability.Moments.Basic

/-!
# Moment Bounds and Positivity Conditioning for Conditioned Random Walk Excursions

This module formalizes Section 3.3 (``) and the unified `0 ≤ k ≤ n`
moment bound in Section 3.4 of Etienne Bellin, *Asymptotic behaviour of the first positions of
uniform parking functions* (`arXiv:2108.08661v1`, `main.tex`):

* `Papers.arxiv_2108_08661.integral_indicator_isStrictPosPrefix_real_le`: Lemma 11
  (``, Eq. `\ref{presque lemme cyclique}`), bounding
  `E[F(ξ_1, …, ξ_n) 1_{S_1, …, S_n > 0}]` by `(1 / n) E[F(ξ_1, …, ξ_n) min(S_n, n) 1_{S_n > 0}]`
  for measurable cyclically shift-invariant nonnegative `F : (Fin n → ℝ) → ℝ`.
* `Papers.arxiv_2108_08661.exists_const_cond_excursion_centeredPoissonWalk_moments_bounds`:
  Proposition 10 (`` (i)–(iii)), establishing a single shared constant
  `C > 0` simultaneously bounding all three excursion moment regimes for `2 ≤ n`, `1 ≤ k ≤ n - 1`,
  and `1 ≤ d`, together with its individual regime projections
  `exists_const_cond_excursion_centeredPoissonWalk_pow_le_i`,
  `exists_const_cond_excursion_centeredPoissonWalk_pow_le_ii`, and
  `exists_const_cond_excursion_centeredPoissonWalk_pow_le_iii`.
* `Papers.arxiv_2108_08661.exists_const_cond_excursion_centeredPoissonWalk_pow_le`: unified
  moment bound `E_n[S_k^d] ≤ (C d √k)^d` across all `0 ≤ k ≤ n` and `1 ≤ d` (`main.tex:710–713`).

## Main declarations

* `Papers.arxiv_2108_08661.integral_indicator_isStrictPosPrefix_real_le`
* `Papers.arxiv_2108_08661.exists_const_cond_excursion_centeredPoissonWalk_pow_le_ii`
* `Papers.arxiv_2108_08661.exists_const_cond_excursion_centeredPoissonWalk_pow_le_iii`
* `Papers.arxiv_2108_08661.exists_const_cond_excursion_centeredPoissonWalk_pow_le_i`
* `Papers.arxiv_2108_08661.exists_const_cond_excursion_centeredPoissonWalk_moments_bounds`
* `Papers.arxiv_2108_08661.exists_const_cond_excursion_centeredPoissonWalk_pow_le`

## Source correspondence

* `main.tex` (`arXiv:2108.08661v1`):
  * Section 3.3 (``): Proposition `` (i)–(iii),
    Lemma `` (``).
  * Section 3.4: unified `0 ≤ k ≤ n` moment inequality (`main.tex:710–713`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2108_08661

open Combinatorics Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Nat

/-! ### 1. Positivity Conditioning Inequality on `ℝ^n` -/

section PositivityConditioning

/-- **Positivity conditioning inequality for real-argument cyclic functionals**: for `1 ≤ n`,
cyclically shift-invariant `AEMeasurable` integer-step increments `ξ : Fin n → Ω → ℤ`, and any
measurable cyclically shift-invariant nonnegative function `F : (Fin n → ℝ) → ℝ` with
`Integrable (fun ω ↦ F (fun i ↦ (ξ i ω : ℝ))) P`,
`∫ ω in {ω | IsStrictPosPrefix (fun i ↦ ξ i ω)}, F (fun i ↦ (ξ i ω : ℝ)) ∂P ≤
  (n : ℝ)⁻¹ * ∫ ω in {ω | 0 < ∑ i, ξ i ω},
    F (fun i ↦ (ξ i ω : ℝ)) * (min (∑ i, ξ i ω) (n : ℤ) : ℝ) ∂P`. -/
theorem integral_indicator_isStrictPosPrefix_real_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} (hn : 1 ≤ n) {ξ : Fin n → Ω → ℤ}
    (h_meas : AEMeasurable (fun ω i ↦ ξ i ω) P)
    (h_cyc : ∀ r : Fin n, P.map (fun ω ↦ cyclicShiftFin (fun i ↦ ξ i ω) r) =
      P.map (fun ω i ↦ ξ i ω))
    {F : (Fin n → ℝ) → ℝ} (hF_meas : Measurable F) (hF_nonneg : ∀ x, 0 ≤ F x)
    (hF_cyc : ∀ (x : Fin n → ℝ) (r : Fin n), F (cyclicShiftFin x r) = F x)
    (hF_int : Integrable (fun ω ↦ F (fun i ↦ (ξ i ω : ℝ))) P) :
    ∫ ω in {ω | IsStrictPosPrefix (fun i ↦ ξ i ω)}, F (fun i ↦ (ξ i ω : ℝ)) ∂P ≤
      (n : ℝ)⁻¹ * ∫ ω in {ω | 0 < ∑ i : Fin n, ξ i ω},
        F (fun i ↦ (ξ i ω : ℝ)) * ((min (∑ i : Fin n, ξ i ω) (n : ℤ) : ℤ) : ℝ) ∂P := by
  let castVec : (Fin n → ℤ) → (Fin n → ℝ) := fun z i ↦ (z i : ℝ)
  have hcast_meas : Measurable castVec :=
    Measurable.of_eval fun i ↦ Measurable.of_discrete.comp (measurable_pi_apply i)
  have hcast_cyc : ∀ (z : Fin n → ℤ) (r : Fin n),
      cyclicShiftFin (castVec z) r = castVec (cyclicShiftFin z r) := fun _ _ ↦ rfl
  exact ProbabilityTheory.integral_indicator_isStrictPosPrefix_le hn h_meas h_cyc
    (F := F ∘ castVec) (hF_meas.comp hcast_meas) (fun z ↦ hF_nonneg (castVec z))
    (fun z r ↦ by dsimp [Function.comp]; rw [← hcast_cyc, hF_cyc]) hF_int

end PositivityConditioning

/-! ### 2. Conditioned Poisson Excursion Moment Bounds -/

section MomentBounds

private lemma nat_pow_le_mul_sum_Icc {z d : ℕ} (hd1 : 1 ≤ d) :
    (z : ℝ) ^ d ≤ (d : ℝ) * ∑ x ∈ Finset.Icc 1 z, (x : ℝ) ^ (d - 1) := by
  induction z with
  | zero => simp [Nat.pos_iff_ne_zero.mp hd1]
  | succ z ih =>
    have hIcc : Finset.Icc 1 (z + 1) = insert (z + 1) (Finset.Icc 1 z) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hdiff : ((z + 1 : ℕ) : ℝ) ^ d - (z : ℝ) ^ d ≤ (d : ℝ) * ((z + 1 : ℕ) : ℝ) ^ (d - 1) := by
      have hgeom := geom_sum₂_mul ((z + 1 : ℕ) : ℝ) (z : ℝ) d
      have hsub : ((z + 1 : ℕ) : ℝ) - (z : ℝ) = 1 := by push_cast; ring
      rw [hsub, mul_one] at hgeom
      rw [← hgeom]
      calc ∑ j ∈ Finset.range d, ((z + 1 : ℕ) : ℝ) ^ j * (z : ℝ) ^ (d - 1 - j)
          ≤ ∑ _j ∈ Finset.range d, ((z + 1 : ℕ) : ℝ) ^ (d - 1) := by
              refine Finset.sum_le_sum fun j hj ↦ ?_
              have hjd : j ≤ d - 1 := Nat.le_pred_of_lt (Finset.mem_range.mp hj)
              calc ((z + 1 : ℕ) : ℝ) ^ j * (z : ℝ) ^ (d - 1 - j)
                  ≤ ((z + 1 : ℕ) : ℝ) ^ j * ((z + 1 : ℕ) : ℝ) ^ (d - 1 - j) :=
                      mul_le_mul_of_nonneg_left
                        (pow_le_pow_left₀ (Nat.cast_nonneg z) (by push_cast; linarith) _)
                        (by positivity)
                _ = ((z + 1 : ℕ) : ℝ) ^ (d - 1) := by
                      rw [← pow_add]; congr 1; omega
        _ = (d : ℝ) * ((z + 1 : ℕ) : ℝ) ^ (d - 1) := by simp
    rw [hIcc, Finset.sum_insert (by simp), mul_add]; linarith

private lemma integral_cond_excursion_centeredPoissonWalk_pow_eq_sum {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n m d : ℕ} (hm : m ≤ n) (hd1 : 1 ≤ d) {X : Fin (n + 1) → Ω → ℕ}
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) (poissonMeasure 1) P) :
    ∫ ω, (centeredPoissonWalk X m ω : ℝ) ^ d ∂(P[| Combinatorics.excursionEvent X]) =
      ∑ z ∈ Finset.Icc 1 n, (z : ℝ) ^ d *
        (P[| Combinatorics.excursionEvent X]).real
          {ω | centeredPoissonWalk X m ω = (z : ℤ)} := by
  let _ := hindep.isProbabilityMeasure
  let canonX : Fin (n + 1) → (Fin (n + 1) → ℕ) → ℕ := fun i c ↦ c i
  have hXae : AEMeasurable (fun ω i ↦ X i ω) P :=
    aemeasurable_pi_iff.mpr fun i ↦ (hlaw i).aemeasurable
  have hmap_cond : (P[| Combinatorics.excursionEvent X]).map (fun ω i ↦ X i ω) =
      (poissonPiMeasure (n + 1))[| Combinatorics.excursionEvent canonX] := by
    refine Measure.ext_of_measureReal_singleton fun c ↦ ?_
    rw [measureReal_def,
      Measure.map_apply_of_aemeasurable (hXae.mono_ac cond_absolutelyContinuous)
        (measurableSet_singleton c),
      ← measureReal_def, cond_excursion_real_preimage hindep hlaw {c}]
  have h_push_int :
      ∫ ω, (centeredPoissonWalk X m ω : ℝ) ^ d ∂(P[| Combinatorics.excursionEvent X]) =
      ∫ c, (centeredPoissonWalk canonX m c : ℝ) ^ d
        ∂((poissonPiMeasure (n + 1))[| Combinatorics.excursionEvent canonX]) := by
    have hcomp : (fun ω ↦ (centeredPoissonWalk X m ω : ℝ) ^ d) =
        fun ω ↦ (centeredPoissonWalk canonX m (fun i ↦ X i ω) : ℝ) ^ d := by
      ext ω; simp [centeredPoissonWalk_def, canonX]
    rw [← hmap_cond,
      integral_map (hXae.mono_ac cond_absolutelyContinuous)
        Measurable.of_discrete.aestronglyMeasurable,
      hcomp]
  have h_push_prob : ∀ z : ℕ,
      (P[| Combinatorics.excursionEvent X]).real {ω | centeredPoissonWalk X m ω = (z : ℤ)} =
      ((poissonPiMeasure (n + 1))[| Combinatorics.excursionEvent canonX]).real
        {c | centeredPoissonWalk canonX m c = (z : ℤ)} := fun z ↦ by
    have hpre : {ω | centeredPoissonWalk X m ω = (z : ℤ)} =
        (fun ω i ↦ X i ω) ⁻¹' {c | centeredPoissonWalk canonX m c = (z : ℤ)} := by
      ext ω; simp [centeredPoissonWalk_def, canonX]
    rw [hpre]; exact cond_excursion_real_preimage hindep hlaw _
  rw [h_push_int]; simp_rw [h_push_prob]
  let μ := (poissonPiMeasure (n + 1))[| Combinatorics.excursionEvent canonX]
  have hsupp : μ (Combinatorics.excursionEvent canonX)ᶜ = 0 := by
    simp [μ, ProbabilityTheory.cond, Measure.restrict_apply MeasurableSet.of_discrete]
  have hae : ∀ᵐ c ∂μ, (centeredPoissonWalk canonX m c : ℝ) ^ d =
      ∑ z ∈ Finset.Icc 1 n,
        ({c' | centeredPoissonWalk canonX m c' = (z : ℤ)}.indicator (fun _ ↦ (z : ℝ) ^ d)) c := by
    filter_upwards [compl_mem_ae_iff.mpr hsupp] with c hc
    have hexc : c ∈ Combinatorics.excursionEvent canonX := not_not.mp hc
    have hnn := centeredPoissonWalk_nonneg_of_mem_excursionEvent hexc hm
    have hle := centeredPoissonWalk_add_le_of_mem_excursionEvent hexc hm
    let z₀ := (centeredPoissonWalk canonX m c).toNat
    have hz₀Z : (z₀ : ℤ) = centeredPoissonWalk canonX m c := Int.toNat_of_nonneg hnn
    by_cases hz0 : z₀ = 0
    · have hS0 : centeredPoissonWalk canonX m c = 0 := by omega
      rw [hS0, Int.cast_zero, zero_pow (Nat.pos_iff_ne_zero.mp hd1)]; symm
      refine Finset.sum_eq_zero fun z hz ↦ ?_
      have hz1 := (Finset.mem_Icc.mp hz).1
      have hne : centeredPoissonWalk canonX m c ≠ (z : ℤ) := by omega
      simp [hne]
    · rw [Finset.sum_eq_single z₀]
      · simp [hz₀Z.symm]
      · intro z _ hne
        have hneZ : centeredPoissonWalk canonX m c ≠ (z : ℤ) := by omega
        simp [hneZ]
      · intro hnot; exact absurd (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hnot
  have hprob_μ : IsProbabilityMeasure μ :=
    isProbabilityMeasure_cond_excursionEvent
      (iIndepFun_pi_poissonMeasure n) (hasLaw_pi_poissonMeasure n)
  rw [integral_congr_ae hae, integral_finsetSum (Finset.Icc 1 n)
    fun z _ ↦ (integrable_const ((z : ℝ) ^ d)).indicator MeasurableSet.of_discrete]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [integral_indicator_const ((z : ℝ) ^ d) MeasurableSet.of_discrete, smul_eq_mul, mul_comm]

private lemma pow_mul_exp_neg_le {u α : ℝ} (r : ℕ) (hu : 0 ≤ u) (hα : 0 < α) :
    u ^ r * Real.exp (-α * u) ≤ ((r : ℝ) / α) ^ r := by
  rcases Nat.eq_zero_or_pos r with rfl | hr1
  · have hnonpos : -α * u ≤ 0 := by nlinarith [mul_nonneg hα.le hu]
    simp only [pow_zero, one_mul, Nat.cast_zero, zero_div]
    exact Real.exp_le_one_iff.mpr hnonpos
  · have hpos : 0 < (r : ℝ) := Nat.cast_pos.mpr hr1
    have h1 : α * u / (r : ℝ) ≤ Real.exp (α * u / (r : ℝ) - 1) := by
      linarith [Real.add_one_le_exp (α * u / (r : ℝ) - 1)]
    have hpow : (α * u / (r : ℝ)) ^ r ≤ Real.exp (α * u - (r : ℝ)) := by
      calc (α * u / (r : ℝ)) ^ r
          ≤ (Real.exp (α * u / (r : ℝ) - 1)) ^ r := pow_le_pow_left₀ (by positivity) h1 r
        _ = Real.exp ((r : ℝ) * (α * u / (r : ℝ) - 1)) := (Real.exp_nat_mul _ r).symm
        _ = Real.exp (α * u - (r : ℝ)) := by congr 1; field_simp [hpos.ne']
    have hexp_split : Real.exp (α * u - (r : ℝ)) * Real.exp (-α * u) = Real.exp (-(r : ℝ)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hexp_le1 : Real.exp (-(r : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hmul : (α * u / (r : ℝ)) ^ r * Real.exp (-α * u) ≤ 1 := by
      calc (α * u / (r : ℝ)) ^ r * Real.exp (-α * u)
          ≤ Real.exp (α * u - (r : ℝ)) * Real.exp (-α * u) :=
              mul_le_mul_of_nonneg_right hpow (Real.exp_nonneg _)
        _ = Real.exp (-(r : ℝ)) := hexp_split
        _ ≤ 1 := hexp_le1
    have hrew : u ^ r * Real.exp (-α * u) =
        ((r : ℝ) / α) ^ r * ((α * u / (r : ℝ)) ^ r * Real.exp (-α * u)) := by
      rw [← mul_assoc, ← mul_pow]; congr 2; field_simp [hpos.ne', hα.ne']
    rw [hrew]; nlinarith [pow_nonneg (div_nonneg hpos.le hα.le) r]

private lemma prob_cond_excursion_centeredPoissonWalk_ge_eq_sum {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n k : ℕ} (hkn : k ≤ n) {x : ℕ} (_hx1 : 1 ≤ x)
    {X : Fin (n + 1) → Ω → ℕ} (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (poissonMeasure 1) P) :
    (P[| Combinatorics.excursionEvent X]).real
        {ω | (x : ℤ) ≤ centeredPoissonWalk X k ω} =
      ∑ d ∈ Finset.Icc x n,
        (P[| Combinatorics.excursionEvent X]).real
          {ω | centeredPoissonWalk X k ω = (d : ℤ)} := by
  let canonX : Fin (n + 1) → (Fin (n + 1) → ℕ) → ℕ := fun i c ↦ c i
  have hpush : ∀ S : Set (Fin (n + 1) → ℕ),
      (P[| Combinatorics.excursionEvent X]).real ((fun ω i ↦ X i ω) ⁻¹' S) =
      ((poissonPiMeasure (n + 1))[| Combinatorics.excursionEvent canonX]).real S :=
    cond_excursion_real_preimage hindep hlaw
  have hpre_ge : {ω | (x : ℤ) ≤ centeredPoissonWalk X k ω} =
      (fun ω i ↦ X i ω) ⁻¹' {c | (x : ℤ) ≤ centeredPoissonWalk canonX k c} := by
    ext ω; simp [centeredPoissonWalk_def, canonX]
  have hpre_eq : ∀ d : ℕ, {ω | centeredPoissonWalk X k ω = (d : ℤ)} =
      (fun ω i ↦ X i ω) ⁻¹' {c | centeredPoissonWalk canonX k c = (d : ℤ)} := fun d ↦ by
    ext ω; simp [centeredPoissonWalk_def, canonX]
  rw [hpre_ge, hpush]; simp_rw [hpre_eq, hpush]
  let μ := (poissonPiMeasure (n + 1))[| Combinatorics.excursionEvent canonX]
  have hrestrict : ∀ S : Set (Fin (n + 1) → ℕ),
      μ.real S = μ.real (Combinatorics.excursionEvent canonX ∩ S) := fun S ↦ by
    simp only [μ, measureReal_def, ProbabilityTheory.cond, smul_apply, smul_eq_mul,
      Measure.restrict_apply MeasurableSet.of_discrete, Set.inter_comm, Set.inter_left_comm,
      Set.inter_self]
  rw [hrestrict]
  conv_rhs => enter [2, d]; rw [hrestrict]
  have hunion : (Combinatorics.excursionEvent canonX ∩
        {c | (x : ℤ) ≤ centeredPoissonWalk canonX k c}) =
      ⋃ d ∈ Finset.Icc x n,
        (Combinatorics.excursionEvent canonX ∩
          {c | centeredPoissonWalk canonX k c = (d : ℤ)}) := by
    ext c; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_Icc]
    refine ⟨fun ⟨hexc, hge⟩ ↦ ?_, fun ⟨d, ⟨hxd, _⟩, hexc, heq⟩ ↦ ⟨hexc, by omega⟩⟩
    have hle := centeredPoissonWalk_add_le_of_mem_excursionEvent hexc hkn
    have hnn := centeredPoissonWalk_nonneg_of_mem_excursionEvent hexc hkn
    let d := (centeredPoissonWalk canonX k c).toNat
    have hdZ : (d : ℤ) = centeredPoissonWalk canonX k c := Int.toNat_of_nonneg hnn
    rw [← hdZ] at hge hle
    refine ⟨d, ⟨?_, ?_⟩, hexc, hdZ.symm⟩ <;> omega
  rw [hunion]
  exact measureReal_biUnion_finset
    (fun d₁ _ d₂ _ hne ↦ Set.disjoint_left.mpr fun c hc₁ hc₂ ↦ hne (by
      have h1 : centeredPoissonWalk canonX k c = (d₁ : ℤ) := hc₁.2
      have h2 : centeredPoissonWalk canonX k c = (d₂ : ℤ) := hc₂.2
      omega))
    (fun _ _ ↦ MeasurableSet.of_discrete)

private lemma sum_Icc_pow_sub_one_mul_exp_neg_div_le {n d : ℕ} {B : ℝ}
    (hd1 : 1 ≤ d) (hB : 1 ≤ B) :
    ∑ x ∈ Finset.Icc 1 n, (x : ℝ) ^ (d - 1) * Real.exp (-(x : ℝ) / B) ≤
      4 * (8 * (d : ℝ) * B) ^ d := by
  have hB_pos : (0 : ℝ) < B := by linarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
  have h_inv_le : 1 / (4 * B) ≤ 1 - Real.exp (-1 / (2 * B)) := by
    let t := 1 / (2 * B)
    have ht0 : 0 ≤ t := by positivity
    have ht_half : t ≤ 1 / 2 :=
      div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
    have hexp_pos : 1 + t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
    have hneg_eq : -1 / (2 * B) = -t := by dsimp [t]; ring
    have hexp_inv : Real.exp (-t) ≤ (1 + t)⁻¹ := by
      rw [Real.exp_neg]
      exact inv_anti₀ (by linarith) hexp_pos
    have hfrac : 1 / (4 * B) ≤ 1 - (1 + t)⁻¹ := by
      have h1t_pos : 0 < 1 + t := by linarith
      rw [le_sub_iff_add_le, ← one_div, div_add_div _ _ (by positivity) h1t_pos.ne',
        div_le_one (mul_pos (by positivity) h1t_pos)]
      dsimp [t]; field_simp [hB_pos.ne']; linarith
    linarith [show Real.exp (-1 / (2 * B)) = Real.exp (-t) by rw [hneg_eq]]
  have hpt : ∀ x ∈ Finset.Icc 1 n,
      (x : ℝ) ^ (d - 1) * Real.exp (-(x : ℝ) / B) ≤
        (2 * (d : ℝ) * B) ^ (d - 1) * Real.exp (-(x : ℝ) / (2 * B)) := by
    intro x _
    have hsplit : Real.exp (-(x : ℝ) / B) =
        Real.exp (-(1 / (2 * B)) * (x : ℝ)) * Real.exp (-(x : ℝ) / (2 * B)) := by
      rw [← Real.exp_add]; congr 1; field_simp [hB_pos.ne']; ring
    rw [hsplit, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
    calc (x : ℝ) ^ (d - 1) * Real.exp (-(1 / (2 * B)) * (x : ℝ))
        ≤ (((d - 1 : ℕ) : ℝ) / (1 / (2 * B))) ^ (d - 1) :=
            pow_mul_exp_neg_le (d - 1) (Nat.cast_nonneg x) (by positivity)
      _ ≤ ((d : ℝ) / (1 / (2 * B))) ^ (d - 1) := by
            refine pow_le_pow_left₀ (by positivity) ?_ (d - 1)
            exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.sub_le d 1) (by positivity)
      _ = (2 * (d : ℝ) * B) ^ (d - 1) := by congr 1; field_simp [hB_pos.ne']
  have hgeom : ∑ x ∈ Finset.Icc 1 n, Real.exp (-(x : ℝ) / (2 * B)) ≤ 4 * B := by
    let r := Real.exp (-1 / (2 * B))
    have hr_nonneg : 0 ≤ r := Real.exp_nonneg _
    have hr_lt_one : r < 1 :=
      Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) (by positivity))
    have hterm : ∀ x ∈ Finset.Icc 1 n, Real.exp (-(x : ℝ) / (2 * B)) = r ^ x := fun x _ ↦ by
      dsimp only [r]; rw [← Real.exp_nat_mul]; congr 1; ring
    rw [Finset.sum_congr rfl hterm]
    have hsub : ∑ x ∈ Finset.Icc 1 n, r ^ x ≤ ∑ x ∈ Finset.range (n + 1), r ^ x :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun x hx ↦ Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hx).2; omega))
        fun _ _ _ ↦ pow_nonneg hr_nonneg _
    have h1r_pos : 0 < 1 - r := by linarith
    have hgeom_eq : (r ^ (n + 1) - 1) / (r - 1) = (1 - r ^ (n + 1)) / (1 - r) := by
      rw [← neg_div_neg_eq]; congr 1 <;> ring
    have hgeom_sum : ∑ x ∈ Finset.range (n + 1), r ^ x ≤ (1 - r)⁻¹ := by
      rw [geom_sum_eq hr_lt_one.ne, hgeom_eq, div_le_iff₀ h1r_pos, inv_mul_cancel₀ h1r_pos.ne']
      linarith [pow_nonneg hr_nonneg (n + 1)]
    have hinv_le : (1 - r)⁻¹ ≤ 4 * B := by
      rw [inv_le_comm₀ h1r_pos (by positivity), ← one_div]
      exact h_inv_le
    linarith
  calc ∑ x ∈ Finset.Icc 1 n, (x : ℝ) ^ (d - 1) * Real.exp (-(x : ℝ) / B)
      ≤ ∑ x ∈ Finset.Icc 1 n, (2 * (d : ℝ) * B) ^ (d - 1) * Real.exp (-(x : ℝ) / (2 * B)) :=
          Finset.sum_le_sum hpt
    _ = (2 * (d : ℝ) * B) ^ (d - 1) * ∑ x ∈ Finset.Icc 1 n, Real.exp (-(x : ℝ) / (2 * B)) :=
          (Finset.mul_sum _ _ _).symm
    _ ≤ (2 * (d : ℝ) * B) ^ (d - 1) * (4 * B) :=
          mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ ≤ 4 * (8 * (d : ℝ) * B) ^ d := by
          obtain ⟨d', rfl⟩ := Nat.exists_eq_add_of_le hd1
          rw [Nat.add_sub_cancel_left, add_comm 1 d', pow_succ]
          have hd'1 : (1 : ℝ) ≤ ((d' + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_pos d')
          have hpow_le : (2 * ((d' + 1 : ℕ) : ℝ) * B) ^ d' ≤
              (8 * ((d' + 1 : ℕ) : ℝ) * B) ^ d' :=
            pow_le_pow_left₀ (by positivity) (by nlinarith) d'
          calc (2 * ((d' + 1 : ℕ) : ℝ) * B) ^ d' * (4 * B)
              ≤ (8 * ((d' + 1 : ℕ) : ℝ) * B) ^ d' * (4 * (8 * ((d' + 1 : ℕ) : ℝ) * B)) :=
                  mul_le_mul hpow_le (by nlinarith) (by positivity) (by positivity)
            _ = 4 * ((8 * ((d' + 1 : ℕ) : ℝ) * B) ^ d' * (8 * ((d' + 1 : ℕ) : ℝ) * B)) := by ring

private lemma sum_Icc_sum_Icc_mul_eq {n : ℕ} (p : ℕ → ℝ) (d : ℕ) :
    ∑ x ∈ Finset.Icc 1 n, (x : ℝ) ^ (d - 1) * ∑ z ∈ Finset.Icc x n, p z =
      ∑ z ∈ Finset.Icc 1 n, (∑ x ∈ Finset.Icc 1 z, (x : ℝ) ^ (d - 1)) * p z := by
  have h1 : ∑ x ∈ Finset.Icc 1 n, (x : ℝ) ^ (d - 1) * ∑ z ∈ Finset.Icc x n, p z =
      ∑ x ∈ Finset.Icc 1 n, ∑ z ∈ Finset.Icc 1 n,
        if x ≤ z then (x : ℝ) ^ (d - 1) * p z else 0 := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hx1 := (Finset.mem_Icc.mp hx).1
    rw [Finset.mul_sum, ← Finset.sum_filter]
    refine Finset.sum_congr (by ext z; simp only [Finset.mem_Icc, Finset.mem_filter]; omega)
      fun _ _ ↦ rfl
  have h2 : ∑ z ∈ Finset.Icc 1 n, (∑ x ∈ Finset.Icc 1 z, (x : ℝ) ^ (d - 1)) * p z =
      ∑ z ∈ Finset.Icc 1 n, ∑ x ∈ Finset.Icc 1 n,
        if x ≤ z then (x : ℝ) ^ (d - 1) * p z else 0 := by
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    have hzn := (Finset.mem_Icc.mp hz).2
    rw [Finset.sum_mul, ← Finset.sum_filter]
    refine Finset.sum_congr (by ext x; simp only [Finset.mem_Icc, Finset.mem_filter]; omega)
      fun _ _ ↦ rfl
  rw [h1, Finset.sum_comm, ← h2]

private lemma sum_Icc_exp_neg_sq_div_le_sqrt' {n : ℕ} {A : ℝ} (hA : 1 ≤ A) :
    ∑ x ∈ Finset.Icc 1 n, Real.exp (-(x : ℝ) ^ 2 / (2 * A)) ≤ 6 * Real.sqrt A := by
  have hA_pos : (0 : ℝ) < A := by linarith
  have hsqA_ge1 : (1 : ℝ) ≤ Real.sqrt A := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hA
  have hsqA_pos : 0 < Real.sqrt A := by linarith
  let M : ℕ := 2 * Nat.floor (Real.sqrt A)
  have hfl_ge1 : 1 ≤ Nat.floor (Real.sqrt A) := Nat.le_floor (by exact_mod_cast hsqA_ge1)
  have hM1 : 2 ≤ M := by omega
  have hM_le : (M : ℝ) ≤ 2 * Real.sqrt A := by
    dsimp [M]; push_cast; linarith [Nat.floor_le hsqA_pos.le]
  have hsqA_lt_M : Real.sqrt A < (M : ℝ) := by
    have hfl : (1 : ℝ) ≤ (Nat.floor (Real.sqrt A) : ℝ) := by exact_mod_cast hfl_ge1
    dsimp [M]; push_cast; linarith [Nat.lt_floor_add_one (Real.sqrt A)]
  let r := Real.exp (-(1 / 2 : ℝ))
  have hr_nonneg : 0 ≤ r := Real.exp_nonneg _
  have hr_lt_one : r < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hpt : ∀ x ∈ Finset.Icc 1 n, Real.exp (-(x : ℝ) ^ 2 / (2 * A)) ≤ r ^ (x / M) := by
    intro x _
    have hdiv_le : ((x / M : ℕ) : ℝ) * (M : ℝ) ≤ (x : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self x M
    have hq_sqA : ((x / M : ℕ) : ℝ) * Real.sqrt A ≤ (x : ℝ) := by
      calc ((x / M : ℕ) : ℝ) * Real.sqrt A ≤ ((x / M : ℕ) : ℝ) * (M : ℝ) :=
            mul_le_mul_of_nonneg_left hsqA_lt_M.le (Nat.cast_nonneg _)
        _ ≤ (x : ℝ) := hdiv_le
    have hq_le_sq : ((x / M : ℕ) : ℝ) ≤ ((x / M : ℕ) : ℝ) ^ 2 := by
      rcases Nat.eq_zero_or_pos (x / M) with h0 | h1
      · simp [h0]
      · have : (1 : ℝ) ≤ ((x / M : ℕ) : ℝ) := by exact_mod_cast h1
        nlinarith
    have hexp_le : -(x : ℝ) ^ 2 / (2 * A) ≤ ((x / M : ℕ) : ℝ) * (-(1 / 2 : ℝ)) := by
      rw [neg_div, mul_neg, neg_le_neg_iff, le_div_iff₀ (show (0 : ℝ) < 2 * A by positivity)]
      calc ((x / M : ℕ) : ℝ) * (1 / 2 : ℝ) * (2 * A)
          = ((x / M : ℕ) : ℝ) * (Real.sqrt A ^ 2) := by rw [Real.sq_sqrt hA_pos.le]; ring
        _ ≤ ((x / M : ℕ) : ℝ) ^ 2 * Real.sqrt A ^ 2 :=
            mul_le_mul_of_nonneg_right hq_le_sq (sq_nonneg _)
        _ = (((x / M : ℕ) : ℝ) * Real.sqrt A) ^ 2 := by ring
        _ ≤ (x : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hq_sqA 2
    calc Real.exp (-(x : ℝ) ^ 2 / (2 * A))
        ≤ Real.exp (((x / M : ℕ) : ℝ) * (-(1 / 2 : ℝ))) := Real.exp_le_exp.mpr hexp_le
      _ = r ^ (x / M) := by dsimp [r]; rw [← Real.exp_nat_mul]
  have hfiber : ∀ q : ℕ,
      ((Finset.Icc 1 n).filter fun x ↦ x / M = q).card ≤ M := by
    intro q
    have hsub : (Finset.Icc 1 n).filter (fun x ↦ x / M = q) ⊆
        Finset.Ico (q * M) ((q + 1) * M) := by
      intro x hx
      have hdiv : x / M = q := (Finset.mem_filter.mp hx).2
      have hM_pos : 0 < M := by omega
      simp only [Finset.mem_Ico]
      refine ⟨?_, ?_⟩
      · rw [← hdiv, mul_comm]; exact Nat.mul_div_le x M
      · have hlt := Nat.lt_mul_div_succ x hM_pos
        rw [hdiv, mul_add, mul_one] at hlt
        linarith
    calc ((Finset.Icc 1 n).filter fun x ↦ x / M = q).card
        ≤ (Finset.Ico (q * M) ((q + 1) * M)).card := Finset.card_le_card hsub
      _ = (q + 1) * M - q * M := Nat.card_Ico _ _
      _ = M := by ring_nf; omega
  have hgroup :
      ∑ x ∈ Finset.Icc 1 n, r ^ (x / M) ≤ (M : ℝ) * ∑ q ∈ Finset.range (n + 1), r ^ q := by
    have hpart : ∑ x ∈ Finset.Icc 1 n, r ^ (x / M) =
        ∑ q ∈ Finset.range (n + 1),
          ∑ _x ∈ (Finset.Icc 1 n).filter (fun x ↦ x / M = q), r ^ q := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun x ↦ x / M) (t := Finset.range (n + 1))]
      · refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun x hx ↦ ?_
        rw [(Finset.mem_filter.mp hx).2]
      · intro x hx
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le ((Nat.div_le_self x M).trans
          (Finset.mem_Icc.mp hx).2))
    rw [hpart, Finset.mul_sum]
    refine Finset.sum_le_sum fun q _ ↦ ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hfiber q) (pow_nonneg hr_nonneg q)
  have hgeom_sum : ∑ q ∈ Finset.range (n + 1), r ^ q ≤ 3 := by
    have h1r_pos : 0 < 1 - r := by linarith
    have hgeom_eq : (r ^ (n + 1) - 1) / (r - 1) = (1 - r ^ (n + 1)) / (1 - r) := by
      rw [← neg_div_neg_eq]; congr 1 <;> ring
    rw [geom_sum_eq hr_lt_one.ne, hgeom_eq, div_le_iff₀ h1r_pos]
    have h1 : 1 - r ^ (n + 1) ≤ 1 := by linarith [pow_nonneg hr_nonneg (n + 1)]
    have h2 : (1 / 3 : ℝ) ≤ 1 - r := by
      have hexp := Real.add_one_le_exp (1 / 2 : ℝ)
      have hinv : r ≤ (3 / 2 : ℝ)⁻¹ := by
        dsimp [r]; rw [Real.exp_neg]
        exact inv_anti₀ (by norm_num) (by linarith)
      linarith [show ((3 / 2 : ℝ)⁻¹) = 2 / 3 by norm_num]
    linarith
  calc ∑ x ∈ Finset.Icc 1 n, Real.exp (-(x : ℝ) ^ 2 / (2 * A))
      ≤ ∑ x ∈ Finset.Icc 1 n, r ^ (x / M) := Finset.sum_le_sum hpt
    _ ≤ (M : ℝ) * ∑ q ∈ Finset.range (n + 1), r ^ q := hgroup
    _ ≤ (2 * Real.sqrt A) * 3 :=
          mul_le_mul hM_le hgeom_sum (Finset.sum_nonneg fun _ _ ↦ pow_nonneg hr_nonneg _)
            (by positivity)
    _ = 6 * Real.sqrt A := by ring

private lemma sum_Icc_pow_sub_one_mul_exp_neg_sq_div_le' {n d : ℕ} {A : ℝ}
    (hd1 : 1 ≤ d) (hA : 1 ≤ A) :
    (d : ℝ) * ∑ x ∈ Finset.Icc 1 n, (x : ℝ) ^ (d - 1) * Real.exp (-(x : ℝ) ^ 2 / A) ≤
      6 * (4 * (d : ℝ) * A) ^ ((d : ℝ) / 2) := by
  have hA_pos : (0 : ℝ) < A := by linarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
  have hpt : ∀ x ∈ Finset.Icc 1 n,
      (x : ℝ) ^ (d - 1) * Real.exp (-(x : ℝ) ^ 2 / A) ≤
        ((d : ℝ) * A) ^ (((d : ℝ) - 1) / 2) * Real.exp (-(x : ℝ) ^ 2 / (2 * A)) := by
    intro x _
    have hsplit : Real.exp (-(x : ℝ) ^ 2 / A) =
        Real.exp (-(1 / (2 * A)) * ((x : ℝ) ^ 2)) * Real.exp (-(x : ℝ) ^ 2 / (2 * A)) := by
      rw [← Real.exp_add]; congr 1; field_simp [hA_pos.ne']; ring
    have hsq_peak : ((x : ℝ) ^ (d - 1) * Real.exp (-(1 / (2 * A)) * ((x : ℝ) ^ 2))) ^ 2 ≤
        ((d : ℝ) * A) ^ (d - 1) := by
      calc ((x : ℝ) ^ (d - 1) * Real.exp (-(1 / (2 * A)) * ((x : ℝ) ^ 2))) ^ 2
          = ((x : ℝ) ^ 2) ^ (d - 1) * Real.exp (-(1 / A) * ((x : ℝ) ^ 2)) := by
              rw [mul_pow, ← pow_mul, mul_comm (d - 1) 2, pow_mul, ← Real.exp_nat_mul]
              congr 2; field_simp [hA_pos.ne']; ring
        _ ≤ (((d - 1 : ℕ) : ℝ) / (1 / A)) ^ (d - 1) :=
              pow_mul_exp_neg_le (d - 1) (sq_nonneg _) (by positivity)
        _ ≤ ((d : ℝ) / (1 / A)) ^ (d - 1) := by
              refine pow_le_pow_left₀ (by positivity) ?_ (d - 1)
              exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.sub_le d 1) (by positivity)
        _ = ((d : ℝ) * A) ^ (d - 1) := by congr 1; field_simp [hA_pos.ne']
    have hpeak : (x : ℝ) ^ (d - 1) * Real.exp (-(1 / (2 * A)) * ((x : ℝ) ^ 2)) ≤
        ((d : ℝ) * A) ^ (((d : ℝ) - 1) / 2) := by
      calc (x : ℝ) ^ (d - 1) * Real.exp (-(1 / (2 * A)) * ((x : ℝ) ^ 2))
          ≤ Real.sqrt (((d : ℝ) * A) ^ (d - 1)) := by
              rw [← Real.sqrt_sq (by positivity :
                0 ≤ (x : ℝ) ^ (d - 1) * Real.exp (-(1 / (2 * A)) * (x : ℝ) ^ 2))]
              exact Real.sqrt_le_sqrt hsq_peak
        _ = (((d : ℝ) * A) ^ (d - 1)) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
        _ = ((d : ℝ) * A) ^ (((d : ℝ) - 1) / 2) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Nat.cast_sub hd1,
                Nat.cast_one]; congr 1; ring
    rw [hsplit, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hpeak (Real.exp_nonneg _)
  have hd_le_4pow : (d : ℝ) ≤ (4 : ℝ) ^ ((d : ℝ) / 2) := by
    have hd_nat : d ≤ 2 ^ d := (Nat.lt_two_pow_self (n := d)).le
    have h2 : (2 : ℝ) ^ (d : ℝ) = (4 : ℝ) ^ ((d : ℝ) / 2) := by
      calc (2 : ℝ) ^ (d : ℝ) = (2 : ℝ) ^ (2 * ((d : ℝ) / 2)) := by congr 1; ring
        _ = ((2 : ℝ) ^ (2 : ℝ)) ^ ((d : ℝ) / 2) := Real.rpow_mul (by norm_num) _ _
        _ = (4 : ℝ) ^ ((d : ℝ) / 2) := by norm_num
    calc (d : ℝ) ≤ (2 : ℝ) ^ d := by exact_mod_cast hd_nat
      _ = (2 : ℝ) ^ (d : ℝ) := (Real.rpow_natCast _ _).symm
      _ = (4 : ℝ) ^ ((d : ℝ) / 2) := h2
  have hsqrtA_le : Real.sqrt A ≤ ((d : ℝ) * A) ^ (1 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow hA_pos.le
      (by nlinarith [show (1 : ℝ) ≤ (d : ℝ) by exact_mod_cast hd1]) (by positivity)
  calc (d : ℝ) * ∑ x ∈ Finset.Icc 1 n, (x : ℝ) ^ (d - 1) * Real.exp (-(x : ℝ) ^ 2 / A)
      ≤ (d : ℝ) * ∑ x ∈ Finset.Icc 1 n,
          ((d : ℝ) * A) ^ (((d : ℝ) - 1) / 2) * Real.exp (-(x : ℝ) ^ 2 / (2 * A)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt) hd_pos.le
    _ = (d : ℝ) * (((d : ℝ) * A) ^ (((d : ℝ) - 1) / 2) *
          ∑ x ∈ Finset.Icc 1 n, Real.exp (-(x : ℝ) ^ 2 / (2 * A))) := by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    _ ≤ (d : ℝ) * (((d : ℝ) * A) ^ (((d : ℝ) - 1) / 2) * (6 * Real.sqrt A)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (sum_Icc_exp_neg_sq_div_le_sqrt' hA) (by positivity))
            hd_pos.le
    _ ≤ 6 * (4 : ℝ) ^ ((d : ℝ) / 2) *
          (((d : ℝ) * A) ^ (((d : ℝ) - 1) / 2) * ((d : ℝ) * A) ^ (1 / 2 : ℝ)) := by
          calc (d : ℝ) * (((d : ℝ) * A) ^ (((d : ℝ) - 1) / 2) * (6 * Real.sqrt A))
              = 6 * (d : ℝ) * (((d : ℝ) * A) ^ (((d : ℝ) - 1) / 2) * Real.sqrt A) := by ring
            _ ≤ 6 * (4 : ℝ) ^ ((d : ℝ) / 2) *
                  (((d : ℝ) * A) ^ (((d : ℝ) - 1) / 2) * ((d : ℝ) * A) ^ (1 / 2 : ℝ)) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hd_le_4pow (by norm_num))
                    (mul_le_mul_of_nonneg_left hsqrtA_le (by positivity))
                    (by positivity) (by positivity)
    _ = 6 * ((4 : ℝ) ^ ((d : ℝ) / 2) * ((d : ℝ) * A) ^ ((d : ℝ) / 2)) := by
          rw [← Real.rpow_add (by positivity),
            show (((d : ℝ) - 1) / 2 + 1 / 2 : ℝ) = (d : ℝ) / 2 by ring]
          ring
    _ = 6 * (4 * (d : ℝ) * A) ^ ((d : ℝ) / 2) := by
          rw [← Real.mul_rpow (by norm_num) (by positivity)]; congr 2; ring

/-- **Suffix-distance excursion moment bound**: there exists `C > 0` such that for all `2 ≤ n`,
`1 ≤ k ≤ n - 1`, and `1 ≤ d`, `E_n[S_{n - k}^d] ≤ (n / (n - k))^(3/2) * (C * d * k)^(d/2)`. -/
theorem exists_const_cond_excursion_centeredPoissonWalk_pow_le_ii :
    ∃ C > 0, ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      {n k d : ℕ}, 2 ≤ n → 1 ≤ k → k ≤ n - 1 → 1 ≤ d →
      ∀ {X : Fin (n + 1) → Ω → ℕ},
      iIndepFun X P → (∀ i, HasLaw (X i) (poissonMeasure 1) P) →
      ∫ ω, (centeredPoissonWalk X (n - k) ω : ℝ) ^ d ∂(P[| Combinatorics.excursionEvent X]) ≤
        ((n : ℝ) / ((n - k : ℕ) : ℝ)) ^ (3 / 2 : ℝ) * (C * (d : ℝ) * (k : ℝ)) ^ ((d : ℝ) / 2) := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := exists_const_prob_cond_excursion_centeredPoissonWalk_eq_le
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := exists_const_nonnegPoissonBridgeProb_le
  let K₀ : ℝ := 6 * C₁ * C₂ * (128 : ℝ) ^ (3 / 2 : ℝ)
  let M : ℝ := max 1 (K₀ ^ 2)
  refine ⟨1024 * M, by positivity, ?_⟩
  intro Ω _ P n k d hn2 hk1 hkn hd1 X hindep hlaw
  have hm1 : 1 ≤ n - k := by omega
  have hmn : n - k ≤ n := Nat.sub_le n k
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hnk_pos : (0 : ℝ) < ((n - k : ℕ) : ℝ) := Nat.cast_pos.mpr hm1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
  have hsub_eq : n - (n - k) = k := by omega
  rw [integral_cond_excursion_centeredPoissonWalk_pow_eq_sum hmn hd1 hindep hlaw]
  let p : ℕ → ℝ := fun z ↦
    (P[| Combinatorics.excursionEvent X]).real {ω | centeredPoissonWalk X (n - k) ω = (z : ℤ)}
  have hterm : ∀ z ∈ Finset.Icc 1 n, (z : ℝ) ^ d * p z ≤
      C₁ * C₂ * ((n : ℝ) / ((n - k : ℕ) : ℝ)) ^ (3 / 2 : ℝ) * (k : ℝ) ^ (-(3 / 2 : ℝ)) *
        ((z : ℝ) ^ ((d + 3) - 1) * Real.exp (-(z : ℝ) ^ 2 / (8 * (k : ℝ)))) := by
    intro z hz
    have hz1 := (Finset.mem_Icc.mp hz).1
    have hpz := hC₁ hm1 (by omega : n - k ≤ n - 1) hz1 hindep hlaw
    have hbr := hC₂ hm1 hz1
    rw [hsub_eq] at hpz
    have hrpow_swap : ((n : ℝ) / (k : ℝ)) ^ (3 / 2 : ℝ) *
        ((n - k : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) =
        ((n : ℝ) / ((n - k : ℕ) : ℝ)) ^ (3 / 2 : ℝ) * (k : ℝ) ^ (-(3 / 2 : ℝ)) := by
      rw [Real.div_rpow hn_pos.le hk_pos.le, Real.div_rpow hn_pos.le hnk_pos.le,
        Real.rpow_neg hk_pos.le, Real.rpow_neg hnk_pos.le, div_eq_mul_inv, div_eq_mul_inv]
      ring
    have hz_pow : (z : ℝ) ^ d * (z : ℝ) * (z : ℝ) = (z : ℝ) ^ ((d + 3) - 1) := by
      have hsub_d : (d + 3) - 1 = d + 2 := by omega
      rw [hsub_d, pow_add, pow_two]; ring
    calc (z : ℝ) ^ d * p z
        ≤ (z : ℝ) ^ d * (C₁ * ((n : ℝ) / (k : ℝ)) ^ (3 / 2 : ℝ) * (z : ℝ) *
            Real.exp (-(z : ℝ) ^ 2 / (8 * (k : ℝ))) *
            (C₂ * (z : ℝ) * ((n - k : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact hpz.trans (mul_le_mul_of_nonneg_left hbr (by positivity))
      _ = C₁ * C₂ * (((n : ℝ) / (k : ℝ)) ^ (3 / 2 : ℝ) *
            ((n - k : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) *
            (((z : ℝ) ^ d * (z : ℝ) * (z : ℝ)) *
              Real.exp (-(z : ℝ) ^ 2 / (8 * (k : ℝ)))) := by ring
      _ = C₁ * C₂ * ((n : ℝ) / ((n - k : ℕ) : ℝ)) ^ (3 / 2 : ℝ) * (k : ℝ) ^ (-(3 / 2 : ℝ)) *
            ((z : ℝ) ^ ((d + 3) - 1) * Real.exp (-(z : ℝ) ^ 2 / (8 * (k : ℝ)))) := by
          rw [hrpow_swap, hz_pow]; ring
  have hgauss := sum_Icc_pow_sub_one_mul_exp_neg_sq_div_le' (n := n) (d := d + 3)
    (A := 8 * (k : ℝ)) (by omega) (by linarith [show (1 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk1])
  have hsum_le : ∑ z ∈ Finset.Icc 1 n,
      (z : ℝ) ^ ((d + 3) - 1) * Real.exp (-(z : ℝ) ^ 2 / (8 * (k : ℝ))) ≤
      6 * (128 * (d : ℝ)) ^ (3 / 2 : ℝ) * (k : ℝ) ^ (3 / 2 : ℝ) *
        (128 * (d : ℝ) * (k : ℝ)) ^ ((d : ℝ) / 2) := by
    have h1 : ∑ z ∈ Finset.Icc (1 : ℕ) n,
        (z : ℝ) ^ ((d + 3) - 1) * Real.exp (-(z : ℝ) ^ 2 / (8 * (k : ℝ))) ≤
        ((d + 3 : ℕ) : ℝ) * ∑ z ∈ Finset.Icc (1 : ℕ) n,
          (z : ℝ) ^ ((d + 3) - 1) * Real.exp (-(z : ℝ) ^ 2 / (8 * (k : ℝ))) := by
      have hd3_ge : (1 : ℝ) ≤ ((d + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ d + 3)
      exact le_mul_of_one_le_left (Finset.sum_nonneg fun _ _ ↦ by positivity) hd3_ge
    have hd3_le4 : ((d + 3 : ℕ) : ℝ) ≤ 4 * (d : ℝ) := by exact_mod_cast (by omega : d + 3 ≤ 4 * d)
    have hbase_le : 4 * ((d + 3 : ℕ) : ℝ) * (8 * (k : ℝ)) ≤ 128 * (d : ℝ) * (k : ℝ) := by
      nlinarith
    have hexp_split : ((d + 3 : ℕ) : ℝ) / 2 = (3 / 2 : ℝ) + (d : ℝ) / 2 := by
      push_cast; ring
    calc ∑ z ∈ Finset.Icc 1 n,
          (z : ℝ) ^ ((d + 3) - 1) * Real.exp (-(z : ℝ) ^ 2 / (8 * (k : ℝ)))
        ≤ ((d + 3 : ℕ) : ℝ) * ∑ z ∈ Finset.Icc 1 n,
            (z : ℝ) ^ ((d + 3) - 1) * Real.exp (-(z : ℝ) ^ 2 / (8 * (k : ℝ))) := h1
      _ ≤ 6 * (4 * ((d + 3 : ℕ) : ℝ) * (8 * (k : ℝ))) ^ (((d + 3 : ℕ) : ℝ) / 2) := hgauss
      _ ≤ 6 * (128 * (d : ℝ) * (k : ℝ)) ^ (((d + 3 : ℕ) : ℝ) / 2) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (by positivity) hbase_le (by positivity)) (by norm_num)
      _ = 6 * (128 * (d : ℝ) * (k : ℝ)) ^ ((3 / 2 : ℝ) + (d : ℝ) / 2) := by rw [hexp_split]
      _ = 6 * ((128 * (d : ℝ) * (k : ℝ)) ^ (3 / 2 : ℝ) *
            (128 * (d : ℝ) * (k : ℝ)) ^ ((d : ℝ) / 2)) := by
            rw [Real.rpow_add (by positivity)]
      _ = 6 * (128 * (d : ℝ)) ^ (3 / 2 : ℝ) * (k : ℝ) ^ (3 / 2 : ℝ) *
            (128 * (d : ℝ) * (k : ℝ)) ^ ((d : ℝ) / 2) := by
            rw [Real.mul_rpow (by positivity) hk_pos.le]; ring
  have hd_le_4pow : (d : ℝ) ≤ (4 : ℝ) ^ ((d : ℝ) / 2) := by
    have hd_nat : d ≤ 2 ^ d := (Nat.lt_two_pow_self (n := d)).le
    have h2 : (2 : ℝ) ^ (d : ℝ) = (4 : ℝ) ^ ((d : ℝ) / 2) := by
      calc (2 : ℝ) ^ (d : ℝ) = (2 : ℝ) ^ (2 * ((d : ℝ) / 2)) := by congr 1; ring
        _ = ((2 : ℝ) ^ (2 : ℝ)) ^ ((d : ℝ) / 2) := Real.rpow_mul (by norm_num) _ _
        _ = (4 : ℝ) ^ ((d : ℝ) / 2) := by norm_num
    calc (d : ℝ) ≤ (2 : ℝ) ^ d := by exact_mod_cast hd_nat
      _ = (2 : ℝ) ^ (d : ℝ) := (Real.rpow_natCast _ _).symm
      _ = (4 : ℝ) ^ ((d : ℝ) / 2) := h2
  have hd32_le : (128 * (d : ℝ)) ^ (3 / 2 : ℝ) ≤
      (128 : ℝ) ^ (3 / 2 : ℝ) * (8 : ℝ) ^ ((d : ℝ) / 2) := by
    calc (128 * (d : ℝ)) ^ (3 / 2 : ℝ)
        ≤ (128 * (4 : ℝ) ^ ((d : ℝ) / 2)) ^ (3 / 2 : ℝ) :=
          Real.rpow_le_rpow (by positivity)
            (mul_le_mul_of_nonneg_left hd_le_4pow (by norm_num)) (by positivity)
      _ = (128 : ℝ) ^ (3 / 2 : ℝ) * ((4 : ℝ) ^ ((d : ℝ) / 2)) ^ (3 / 2 : ℝ) :=
          Real.mul_rpow (by norm_num) (by positivity)
      _ = (128 : ℝ) ^ (3 / 2 : ℝ) * (8 : ℝ) ^ ((d : ℝ) / 2) := by
          congr 1
          rw [← Real.rpow_mul (by norm_num), mul_comm ((d : ℝ) / 2),
            Real.rpow_mul (by norm_num),
            show (4 : ℝ) ^ (3 / 2 : ℝ) = (8 : ℝ) by
              rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
              norm_num]
  have hK₀_le : K₀ ≤ M ^ ((d : ℝ) / 2) := by
    have hM1 : 1 ≤ M := le_max_left _ _
    have hK₀_sqrt : K₀ ≤ M ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      calc K₀ = Real.sqrt (K₀ ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt M := Real.sqrt_le_sqrt (le_max_right _ _)
    exact hK₀_sqrt.trans (Real.rpow_le_rpow_of_exponent_le hM1
      (by linarith [show (1 : ℝ) ≤ (d : ℝ) by exact_mod_cast hd1]))
  have hk_cancel : (k : ℝ) ^ (-(3 / 2 : ℝ)) * (k : ℝ) ^ (3 / 2 : ℝ) = 1 := by
    rw [← Real.rpow_add hk_pos, neg_add_cancel, Real.rpow_zero]
  calc ∑ z ∈ Finset.Icc 1 n, (z : ℝ) ^ d * p z
      ≤ ∑ z ∈ Finset.Icc 1 n,
          C₁ * C₂ * ((n : ℝ) / ((n - k : ℕ) : ℝ)) ^ (3 / 2 : ℝ) * (k : ℝ) ^ (-(3 / 2 : ℝ)) *
            ((z : ℝ) ^ ((d + 3) - 1) * Real.exp (-(z : ℝ) ^ 2 / (8 * (k : ℝ)))) :=
          Finset.sum_le_sum hterm
    _ = C₁ * C₂ * ((n : ℝ) / ((n - k : ℕ) : ℝ)) ^ (3 / 2 : ℝ) * (k : ℝ) ^ (-(3 / 2 : ℝ)) *
          ∑ z ∈ Finset.Icc 1 n,
            (z : ℝ) ^ ((d + 3) - 1) * Real.exp (-(z : ℝ) ^ 2 / (8 * (k : ℝ))) := by
          rw [← Finset.mul_sum]
    _ ≤ C₁ * C₂ * ((n : ℝ) / ((n - k : ℕ) : ℝ)) ^ (3 / 2 : ℝ) * (k : ℝ) ^ (-(3 / 2 : ℝ)) *
          (6 * (128 * (d : ℝ)) ^ (3 / 2 : ℝ) * (k : ℝ) ^ (3 / 2 : ℝ) *
            (128 * (d : ℝ) * (k : ℝ)) ^ ((d : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = ((n : ℝ) / ((n - k : ℕ) : ℝ)) ^ (3 / 2 : ℝ) *
          ((k : ℝ) ^ (-(3 / 2 : ℝ)) * (k : ℝ) ^ (3 / 2 : ℝ)) *
          (6 * C₁ * C₂ * (128 * (d : ℝ)) ^ (3 / 2 : ℝ)) *
          (128 * (d : ℝ) * (k : ℝ)) ^ ((d : ℝ) / 2) := by ring
    _ ≤ ((n : ℝ) / ((n - k : ℕ) : ℝ)) ^ (3 / 2 : ℝ) * 1 *
          (K₀ * (8 : ℝ) ^ ((d : ℝ) / 2)) *
          (128 * (d : ℝ) * (k : ℝ)) ^ ((d : ℝ) / 2) := by
          rw [hk_cancel]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          calc 6 * C₁ * C₂ * (128 * (d : ℝ)) ^ (3 / 2 : ℝ)
              ≤ 6 * C₁ * C₂ * ((128 : ℝ) ^ (3 / 2 : ℝ) * (8 : ℝ) ^ ((d : ℝ) / 2)) :=
                mul_le_mul_of_nonneg_left hd32_le (by positivity)
            _ = K₀ * (8 : ℝ) ^ ((d : ℝ) / 2) := by dsimp [K₀]; ring
    _ ≤ ((n : ℝ) / ((n - k : ℕ) : ℝ)) ^ (3 / 2 : ℝ) *
          (M ^ ((d : ℝ) / 2) * (8 : ℝ) ^ ((d : ℝ) / 2) *
            (128 * (d : ℝ) * (k : ℝ)) ^ ((d : ℝ) / 2)) := by
          rw [mul_one, mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hK₀_le (by positivity)) (by positivity))
            (by positivity)
    _ = ((n : ℝ) / ((n - k : ℕ) : ℝ)) ^ (3 / 2 : ℝ) *
          (1024 * M * (d : ℝ) * (k : ℝ)) ^ ((d : ℝ) / 2) := by
          rw [← Real.mul_rpow (by positivity) (by positivity),
            ← Real.mul_rpow (by positivity) (by positivity)]
          congr 2; ring

/-- **Prefix-length sub-exponential excursion moment bound**: there exists `C > 0` such that for
all `2 ≤ n`, `1 ≤ k ≤ n - 1`, and `1 ≤ d`,
`E_n[S_k^d] ≤ (n / (n - k))^(3/2) * (C * d * √k)^d`. -/
theorem exists_const_cond_excursion_centeredPoissonWalk_pow_le_iii :
    ∃ C > 0, ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      {n k d : ℕ}, 2 ≤ n → 1 ≤ k → k ≤ n - 1 → 1 ≤ d →
      ∀ {X : Fin (n + 1) → Ω → ℕ},
      iIndepFun X P → (∀ i, HasLaw (X i) (poissonMeasure 1) P) →
      ∫ ω, (centeredPoissonWalk X k ω : ℝ) ^ d ∂(P[| Combinatorics.excursionEvent X]) ≤
        ((n : ℝ) / ((n - k : ℕ) : ℝ)) ^ (3 / 2 : ℝ) *
          (C * (d : ℝ) * Real.sqrt (k : ℝ)) ^ d := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := exists_const_prob_cond_excursion_centeredPoissonWalk_ge_le
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := exists_const_sum_mul_nonnegPoissonBridgeProb_le
  let M := max 1 (4 * C₁ * C₂)
  refine ⟨128 * M, by positivity, ?_⟩
  intro Ω _ P n k d hn2 hk1 hkn hd1 X hindep hlaw
  have hkn' : k ≤ n := hkn.trans (Nat.sub_le n 1)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
  rw [integral_cond_excursion_centeredPoissonWalk_pow_eq_sum hkn' hd1 hindep hlaw]
  let p : ℕ → ℝ := fun z ↦
    (P[| Combinatorics.excursionEvent X]).real {ω | centeredPoissonWalk X k ω = (z : ℤ)}
  have hM_pow : 4 * C₁ * C₂ ≤ M ^ d :=
    (le_max_right (1 : ℝ) (4 * C₁ * C₂)).trans
      (le_self_pow₀ (le_max_left _ _) (Nat.pos_iff_ne_zero.mp hd1))
  have hexp := sum_Icc_pow_sub_one_mul_exp_neg_div_le (n := n) (B := 8 * Real.sqrt (k : ℝ)) hd1
    (by
      have h1 : (1 : ℝ) ≤ Real.sqrt (k : ℝ) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hk1)
      linarith)
  have hd_le_two_pow : (d : ℝ) ≤ (2 : ℝ) ^ d := by
    exact_mod_cast (Nat.lt_two_pow_self (n := d)).le
  calc ∑ z ∈ Finset.Icc 1 n, (z : ℝ) ^ d * p z
      ≤ (d : ℝ) * ∑ x ∈ Finset.Icc 1 n, (x : ℝ) ^ (d - 1) * ∑ z ∈ Finset.Icc x n, p z := by
          rw [sum_Icc_sum_Icc_mul_eq, Finset.mul_sum]
          refine Finset.sum_le_sum fun z _ ↦ ?_
          calc (z : ℝ) ^ d * p z
              ≤ ((d : ℝ) * ∑ x ∈ Finset.Icc 1 z, (x : ℝ) ^ (d - 1)) * p z :=
                  mul_le_mul_of_nonneg_right (nat_pow_le_mul_sum_Icc hd1) measureReal_nonneg
            _ = (d : ℝ) * ((∑ x ∈ Finset.Icc 1 z, (x : ℝ) ^ (d - 1)) * p z) := by ring
    _ ≤ ((n : ℝ) / ((n - k : ℕ) : ℝ)) ^ (3 / 2 : ℝ) * (C₁ * C₂) *
          ((d : ℝ) * ∑ x ∈ Finset.Icc 1 n,
            (x : ℝ) ^ (d - 1) * Real.exp (-(x : ℝ) / (8 * Real.sqrt (k : ℝ)))) := by
          have hs : ∑ x ∈ Finset.Icc 1 n, (x : ℝ) ^ (d - 1) * ∑ z ∈ Finset.Icc x n, p z ≤
              ∑ x ∈ Finset.Icc 1 n,
                (x : ℝ) ^ (d - 1) * (C₁ * C₂ * ((n : ℝ) / ((n - k : ℕ) : ℝ)) ^ (3 / 2 : ℝ) *
                  Real.exp (-(x : ℝ) / (8 * Real.sqrt (k : ℝ)))) := by
            refine Finset.sum_le_sum fun x hx ↦ mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hx1 := (Finset.mem_Icc.mp hx).1
            rw [← prob_cond_excursion_centeredPoissonWalk_ge_eq_sum hkn' hx1 hindep hlaw]
            calc (P[| Combinatorics.excursionEvent X]).real
                    {ω | (x : ℤ) ≤ centeredPoissonWalk X k ω}
                ≤ C₁ * ((n : ℝ) / ((n - k : ℕ) : ℝ)) ^ (3 / 2 : ℝ) *
                    ∑ s ∈ Finset.Icc x n, (s : ℝ) * nonnegPoissonBridgeProb k s :=
                    hC₁ hk1 hkn hx1 hindep hlaw
              _ ≤ C₁ * ((n : ℝ) / ((n - k : ℕ) : ℝ)) ^ (3 / 2 : ℝ) *
                    (C₂ * Real.exp (-(x : ℝ) / (8 * Real.sqrt (k : ℝ)))) :=
                    mul_le_mul_of_nonneg_left (hC₂ hk1 hx1) (by positivity)
              _ = _ := by ring
          calc _ ≤ (d : ℝ) * _ := mul_le_mul_of_nonneg_left hs (by positivity)
            _ = (d : ℝ) * ∑ x ∈ Finset.Icc 1 n,
                  (C₁ * C₂ * ((n : ℝ) / ((n - k : ℕ) : ℝ)) ^ (3 / 2 : ℝ)) *
                    ((x : ℝ) ^ (d - 1) * Real.exp (-(x : ℝ) / (8 * Real.sqrt (k : ℝ)))) := by
                congr 1; refine Finset.sum_congr rfl fun x _ ↦ by ring
            _ = _ := by rw [← Finset.mul_sum]; ring
    _ ≤ ((n : ℝ) / ((n - k : ℕ) : ℝ)) ^ (3 / 2 : ℝ) * (C₁ * C₂) *
          ((d : ℝ) * (4 * (8 * (d : ℝ) * (8 * Real.sqrt (k : ℝ))) ^ d)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp hd_pos.le) (by positivity)
    _ ≤ ((n : ℝ) / ((n - k : ℕ) : ℝ)) ^ (3 / 2 : ℝ) * M ^ d *
          (128 * (d : ℝ) * Real.sqrt (k : ℝ)) ^ d := by
          have hd_absorb : (d : ℝ) * (8 * (d : ℝ) * (8 * Real.sqrt (k : ℝ))) ^ d ≤
              (128 * (d : ℝ) * Real.sqrt (k : ℝ)) ^ d := by
            calc (d : ℝ) * (8 * (d : ℝ) * (8 * Real.sqrt (k : ℝ))) ^ d
                ≤ (2 : ℝ) ^ d * (64 * (d : ℝ) * Real.sqrt (k : ℝ)) ^ d := by
                    rw [show 8 * (d : ℝ) * (8 * Real.sqrt (k : ℝ)) =
                      64 * (d : ℝ) * Real.sqrt (k : ℝ) by ring]
                    exact mul_le_mul_of_nonneg_right hd_le_two_pow (by positivity)
              _ = (128 * (d : ℝ) * Real.sqrt (k : ℝ)) ^ d := by
                    rw [← mul_pow]; congr 1; ring
          have heq : ((n : ℝ) / ((n - k : ℕ) : ℝ)) ^ (3 / 2 : ℝ) * (C₁ * C₂) *
              ((d : ℝ) * (4 * (8 * (d : ℝ) * (8 * Real.sqrt (k : ℝ))) ^ d)) =
              ((n : ℝ) / ((n - k : ℕ) : ℝ)) ^ (3 / 2 : ℝ) * (4 * C₁ * C₂) *
                ((d : ℝ) * (8 * (d : ℝ) * (8 * Real.sqrt (k : ℝ))) ^ d) := by ring
          rw [heq]
          exact mul_le_mul (mul_le_mul_of_nonneg_left hM_pow (by positivity))
            hd_absorb (by positivity) (by positivity)
    _ = ((n : ℝ) / ((n - k : ℕ) : ℝ)) ^ (3 / 2 : ℝ) *
          (128 * M * (d : ℝ) * Real.sqrt (k : ℝ)) ^ d := by
          rw [mul_assoc, ← mul_pow]; congr 2; ring

/-- **Global sub-Gaussian excursion moment bound**: there exists `C > 0` such that for all `2 ≤ n`,
`1 ≤ k ≤ n - 1`, and `1 ≤ d`, `E_n[S_k^d] ≤ (C * d * n)^(d/2)`. -/
theorem exists_const_cond_excursion_centeredPoissonWalk_pow_le_i :
    ∃ C > 0, ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      {n k d : ℕ}, 2 ≤ n → 1 ≤ k → k ≤ n - 1 → 1 ≤ d →
      ∀ {X : Fin (n + 1) → Ω → ℕ},
      iIndepFun X P → (∀ i, HasLaw (X i) (poissonMeasure 1) P) →
      ∫ ω, (centeredPoissonWalk X k ω : ℝ) ^ d ∂(P[| Combinatorics.excursionEvent X]) ≤
        (C * (d : ℝ) * (n : ℝ)) ^ ((d : ℝ) / 2) := by
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := exists_const_cond_excursion_centeredPoissonWalk_pow_le_ii
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := exists_const_prob_cond_excursion_centeredPoissonWalk_ge_le
  obtain ⟨C₃, hC₃_pos, hC₃⟩ := exists_const_sum_mul_nonnegPoissonBridgeProb_le_sq
  let M := max 1 (6 * C₁ * C₃)
  refine ⟨max (8 * C₂) (256 * M ^ 2), by positivity, ?_⟩
  intro Ω _ P n k d hn2 hk1 hkn hd1 X hindep hlaw
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
  have hrpow_two : (2 : ℝ) ^ (3 / 2 : ℝ) ≤ (8 : ℝ) ^ ((d : ℝ) / 2) := by
    have hd1R : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
    calc (2 : ℝ) ^ (3 / 2 : ℝ) ≤ (2 : ℝ) ^ (3 * ((d : ℝ) / 2)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = ((2 : ℝ) ^ (3 : ℝ)) ^ ((d : ℝ) / 2) := Real.rpow_mul (by norm_num) _ _
      _ = (8 : ℝ) ^ ((d : ℝ) / 2) := by norm_num
  rcases le_or_gt (2 * k) n with h2k | h2k
  · have hkn' : k ≤ n := hkn.trans (Nat.sub_le n 1)
    have hratio : ((n : ℝ) / ((n - k : ℕ) : ℝ)) ^ (3 / 2 : ℝ) ≤ (8 : ℝ) ^ ((d : ℝ) / 2) := by
      have hle2 : (n : ℝ) / ((n - k : ℕ) : ℝ) ≤ 2 := by
        rw [div_le_iff₀ (Nat.cast_pos.mpr (by omega : 1 ≤ n - k))]
        exact_mod_cast (by omega : n ≤ 2 * (n - k))
      exact (Real.rpow_le_rpow (by positivity) hle2 (by positivity)).trans hrpow_two
    rw [integral_cond_excursion_centeredPoissonWalk_pow_eq_sum hkn' hd1 hindep hlaw]
    let p : ℕ → ℝ := fun z ↦
      (P[| Combinatorics.excursionEvent X]).real {ω | centeredPoissonWalk X k ω = (z : ℤ)}
    have hM_pow : 6 * C₁ * C₃ ≤ (M ^ 2) ^ ((d : ℝ) / 2) := by
      have hMd : M ≤ M ^ d := le_self_pow₀ (le_max_left _ _) (Nat.pos_iff_ne_zero.mp hd1)
      have hsq : (M ^ 2) ^ ((d : ℝ) / 2) = M ^ d := by
        rw [← Real.rpow_natCast M 2, ← Real.rpow_mul (by positivity), Nat.cast_ofNat,
          mul_div_cancel₀ (d : ℝ) (by norm_num : (2 : ℝ) ≠ 0), Real.rpow_natCast]
      linarith [le_max_right (1 : ℝ) (6 * C₁ * C₃)]
    have hgauss := sum_Icc_pow_sub_one_mul_exp_neg_sq_div_le' (n := n) (A := 8 * (n : ℝ)) hd1
      (by linarith [show (2 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn2])
    calc ∑ z ∈ Finset.Icc 1 n, (z : ℝ) ^ d * p z
        ≤ (d : ℝ) * ∑ x ∈ Finset.Icc 1 n, (x : ℝ) ^ (d - 1) * ∑ z ∈ Finset.Icc x n, p z := by
            rw [sum_Icc_sum_Icc_mul_eq, Finset.mul_sum]
            refine Finset.sum_le_sum fun z _ ↦ ?_
            calc (z : ℝ) ^ d * p z
                ≤ ((d : ℝ) * ∑ x ∈ Finset.Icc 1 z, (x : ℝ) ^ (d - 1)) * p z :=
                    mul_le_mul_of_nonneg_right (nat_pow_le_mul_sum_Icc hd1) measureReal_nonneg
              _ = (d : ℝ) * ((∑ x ∈ Finset.Icc 1 z, (x : ℝ) ^ (d - 1)) * p z) := by ring
      _ ≤ ((n : ℝ) / ((n - k : ℕ) : ℝ)) ^ (3 / 2 : ℝ) * (C₁ * C₃) *
            ((d : ℝ) * ∑ x ∈ Finset.Icc 1 n,
              (x : ℝ) ^ (d - 1) * Real.exp (-(x : ℝ) ^ 2 / (8 * (n : ℝ)))) := by
            have hs : ∑ x ∈ Finset.Icc 1 n, (x : ℝ) ^ (d - 1) * ∑ z ∈ Finset.Icc x n, p z ≤
                ∑ x ∈ Finset.Icc 1 n,
                  (x : ℝ) ^ (d - 1) * (C₁ * C₃ * ((n : ℝ) / ((n - k : ℕ) : ℝ)) ^ (3 / 2 : ℝ) *
                    Real.exp (-(x : ℝ) ^ 2 / (8 * (n : ℝ)))) := by
              refine Finset.sum_le_sum fun x hx ↦ mul_le_mul_of_nonneg_left ?_ (by positivity)
              have hx1 := (Finset.mem_Icc.mp hx).1; have hxn := (Finset.mem_Icc.mp hx).2
              rw [← prob_cond_excursion_centeredPoissonWalk_ge_eq_sum hkn' hx1 hindep hlaw]
              calc (P[| Combinatorics.excursionEvent X]).real
                      {ω | (x : ℤ) ≤ centeredPoissonWalk X k ω}
                  ≤ C₁ * ((n : ℝ) / ((n - k : ℕ) : ℝ)) ^ (3 / 2 : ℝ) *
                      (C₃ * Real.exp (-(x : ℝ) ^ 2 / (8 * (n : ℝ)))) :=
                      (hC₁ hk1 hkn hx1 hindep hlaw).trans
                        (mul_le_mul_of_nonneg_left (hC₃ hk1 hkn' hx1 hxn) (by positivity))
                _ = _ := by ring
            calc _ ≤ (d : ℝ) * _ := mul_le_mul_of_nonneg_left hs (by positivity)
              _ = (d : ℝ) * ∑ x ∈ Finset.Icc 1 n,
                    (C₁ * C₃ * ((n : ℝ) / ((n - k : ℕ) : ℝ)) ^ (3 / 2 : ℝ)) *
                      ((x : ℝ) ^ (d - 1) * Real.exp (-(x : ℝ) ^ 2 / (8 * (n : ℝ)))) := by
                  congr 1; refine Finset.sum_congr rfl fun x _ ↦ by ring
              _ = _ := by rw [← Finset.mul_sum]; ring
      _ ≤ (8 : ℝ) ^ ((d : ℝ) / 2) * (C₁ * C₃) *
            (6 * (4 * (d : ℝ) * (8 * (n : ℝ))) ^ ((d : ℝ) / 2)) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hratio (by positivity)) hgauss
              (by positivity) (by positivity)
      _ ≤ (M ^ 2) ^ ((d : ℝ) / 2) * (8 : ℝ) ^ ((d : ℝ) / 2) *
            (32 * (d : ℝ) * (n : ℝ)) ^ ((d : ℝ) / 2) := by
            have heq : (8 : ℝ) ^ ((d : ℝ) / 2) * (C₁ * C₃) *
                (6 * (4 * (d : ℝ) * (8 * (n : ℝ))) ^ ((d : ℝ) / 2)) =
                (6 * C₁ * C₃) * (8 : ℝ) ^ ((d : ℝ) / 2) *
                  (32 * (d : ℝ) * (n : ℝ)) ^ ((d : ℝ) / 2) := by
              rw [show 4 * (d : ℝ) * (8 * (n : ℝ)) = 32 * (d : ℝ) * (n : ℝ) by ring]
              ring
            rw [heq]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hM_pow (by positivity)) (by positivity)
      _ ≤ (max (8 * C₂) (256 * M ^ 2) * (d : ℝ) * (n : ℝ)) ^ ((d : ℝ) / 2) := by
            rw [← Real.mul_rpow (by positivity) (by positivity),
              ← Real.mul_rpow (by positivity) (by positivity)]
            refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
            have hmax : 256 * M ^ 2 ≤ max (8 * C₂) (256 * M ^ 2) := le_max_right _ _
            have hdn : 0 ≤ (d : ℝ) * (n : ℝ) := mul_nonneg hd_pos.le hn_pos.le
            have hprod_le : 256 * M ^ 2 * ((d : ℝ) * (n : ℝ)) ≤
                max (8 * C₂) (256 * M ^ 2) * ((d : ℝ) * (n : ℝ)) :=
              mul_le_mul_of_nonneg_right hmax hdn
            linarith [show M ^ 2 * 8 * (32 * (d : ℝ) * (n : ℝ)) =
              256 * M ^ 2 * ((d : ℝ) * (n : ℝ)) by ring,
              show max (8 * C₂) (256 * M ^ 2) * (d : ℝ) * (n : ℝ) =
              max (8 * C₂) (256 * M ^ 2) * ((d : ℝ) * (n : ℝ)) by ring]
  · let m := n - k
    have hkm : n - m = k := by omega
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
    have hratio : ((n : ℝ) / ((n - m : ℕ) : ℝ)) ^ (3 / 2 : ℝ) ≤ (8 : ℝ) ^ ((d : ℝ) / 2) := by
      have hle2 : (n : ℝ) / ((n - m : ℕ) : ℝ) ≤ 2 := by
        rw [hkm, div_le_iff₀ hk_pos]; exact_mod_cast (by omega : n ≤ 2 * k)
      exact (Real.rpow_le_rpow (by positivity) hle2 (by positivity)).trans hrpow_two
    have hbase : 8 * C₂ * (d : ℝ) * (m : ℝ) ≤
        max (8 * C₂) (256 * M ^ 2) * (d : ℝ) * (n : ℝ) := by
      have hm_le_n : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : m ≤ n)
      have hmax : 8 * C₂ ≤ max (8 * C₂) (256 * M ^ 2) := le_max_left _ _
      calc 8 * C₂ * (d : ℝ) * (m : ℝ)
          ≤ max (8 * C₂) (256 * M ^ 2) * (d : ℝ) * (m : ℝ) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hmax hd_pos.le) (Nat.cast_nonneg m)
        _ ≤ max (8 * C₂) (256 * M ^ 2) * (d : ℝ) * (n : ℝ) :=
              mul_le_mul_of_nonneg_left hm_le_n (by positivity)
    calc ∫ ω, (centeredPoissonWalk X k ω : ℝ) ^ d ∂(P[| Combinatorics.excursionEvent X])
        = ∫ ω, (centeredPoissonWalk X (n - m) ω : ℝ) ^ d
            ∂(P[| Combinatorics.excursionEvent X]) := by rw [hkm]
      _ ≤ (((n : ℝ) / ((n - m : ℕ) : ℝ)) ^ (3 / 2 : ℝ)) *
            (C₂ * (d : ℝ) * (m : ℝ)) ^ ((d : ℝ) / 2) :=
            hC₂ hn2 (by omega) (by omega) hd1 hindep hlaw
      _ ≤ (8 : ℝ) ^ ((d : ℝ) / 2) * (C₂ * (d : ℝ) * (m : ℝ)) ^ ((d : ℝ) / 2) :=
            mul_le_mul_of_nonneg_right hratio (by positivity)
      _ = (8 * C₂ * (d : ℝ) * (m : ℝ)) ^ ((d : ℝ) / 2) := by
            rw [← Real.mul_rpow (by positivity) (by positivity)]; congr 1; ring
      _ ≤ (max (8 * C₂) (256 * M ^ 2) * (d : ℝ) * (n : ℝ)) ^ ((d : ℝ) / 2) :=
            Real.rpow_le_rpow (by positivity) hbase (by positivity)

/-- **Combined three-regime excursion moment bounds**: there exists a single constant `C > 0`
such that for all `2 ≤ n`, `1 ≤ k ≤ n - 1`, and `1 ≤ d`, the conditioned `Poisson(1)` excursion
walk simultaneously satisfies `E_n[S_k^d] ≤ (C * d * n)^(d/2)`,
`E_n[S_{n - k}^d] ≤ (n / (n - k))^(3/2) * (C * d * k)^(d/2)`, and
`E_n[S_k^d] ≤ (n / (n - k))^(3/2) * (C * d * √k)^d`. -/
theorem exists_const_cond_excursion_centeredPoissonWalk_moments_bounds :
    ∃ C > 0, ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      {n k d : ℕ}, 2 ≤ n → 1 ≤ k → k ≤ n - 1 → 1 ≤ d →
      ∀ {X : Fin (n + 1) → Ω → ℕ},
      iIndepFun X P → (∀ i, HasLaw (X i) (poissonMeasure 1) P) →
      (∫ ω, (centeredPoissonWalk X k ω : ℝ) ^ d ∂(P[| Combinatorics.excursionEvent X]) ≤
        (C * (d : ℝ) * (n : ℝ)) ^ ((d : ℝ) / 2)) ∧
      (∫ ω, (centeredPoissonWalk X (n - k) ω : ℝ) ^ d ∂(P[| Combinatorics.excursionEvent X]) ≤
        ((n : ℝ) / ((n - k : ℕ) : ℝ)) ^ (3 / 2 : ℝ) *
          (C * (d : ℝ) * (k : ℝ)) ^ ((d : ℝ) / 2)) ∧
      (∫ ω, (centeredPoissonWalk X k ω : ℝ) ^ d ∂(P[| Combinatorics.excursionEvent X]) ≤
        ((n : ℝ) / ((n - k : ℕ) : ℝ)) ^ (3 / 2 : ℝ) *
          (C * (d : ℝ) * Real.sqrt (k : ℝ)) ^ d) := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := exists_const_cond_excursion_centeredPoissonWalk_pow_le_i
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := exists_const_cond_excursion_centeredPoissonWalk_pow_le_ii
  obtain ⟨C₃, hC₃_pos, hC₃⟩ := exists_const_cond_excursion_centeredPoissonWalk_pow_le_iii
  let C := max C₁ (max C₂ C₃)
  have hC_pos : 0 < C := lt_max_of_lt_left hC₁_pos
  have hC₁_le : C₁ ≤ C := le_max_left _ _
  have hC₂_le : C₂ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hC₃_le : C₃ ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C, hC_pos, fun {Ω} _ {P n k d} hn2 hk1 hkn hd1 {X} hindep hlaw ↦ ⟨?_, ?_, ?_⟩⟩
  · refine (hC₁ hn2 hk1 hkn hd1 hindep hlaw).trans
      (Real.rpow_le_rpow (by positivity) ?_ (by positivity))
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC₁_le (Nat.cast_nonneg d)) (Nat.cast_nonneg n)
  · refine (hC₂ hn2 hk1 hkn hd1 hindep hlaw).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) ?_ (by positivity))
        (by positivity))
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC₂_le (Nat.cast_nonneg d)) (Nat.cast_nonneg k)
  · refine (hC₃ hn2 hk1 hkn hd1 hindep hlaw).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ d) (by positivity))
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC₃_le (Nat.cast_nonneg d)) (Real.sqrt_nonneg _)

/-- **Unified excursion moment bound across `0 ≤ k ≤ n`**: there exists `C > 0` such that for all
`k ≤ n` and `1 ≤ d`, `E_n[S_k^d] ≤ (C * d * √k)^d`. -/
theorem exists_const_cond_excursion_centeredPoissonWalk_pow_le :
    ∃ C > 0, ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      {n k d : ℕ}, k ≤ n → 1 ≤ d →
      ∀ {X : Fin (n + 1) → Ω → ℕ},
      iIndepFun X P → (∀ i, HasLaw (X i) (poissonMeasure 1) P) →
      ∫ ω, (centeredPoissonWalk X k ω : ℝ) ^ d ∂(P[| Combinatorics.excursionEvent X]) ≤
        (C * (d : ℝ) * Real.sqrt (k : ℝ)) ^ d := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_const_cond_excursion_centeredPoissonWalk_moments_bounds
  refine ⟨max (4 * C₀) (Real.sqrt (2 * C₀)), by positivity, ?_⟩
  intro Ω _ P n k d hkn hd1 X hindep hlaw
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · simp [Nat.pos_iff_ne_zero.mp hd1]
  rcases eq_or_lt_of_le hkn with rfl | hkn_lt
  · rw [integral_cond_excursion_centeredPoissonWalk_pow_eq_sum hkn hd1 hindep hlaw]
    have hzero_sum : ∑ z ∈ Finset.Icc 1 k, (z : ℝ) ^ d *
        (P[| Combinatorics.excursionEvent X]).real
          {ω | centeredPoissonWalk X k ω = (z : ℤ)} = 0 := by
      refine Finset.sum_eq_zero fun z hz ↦ ?_
      have hz1 := (Finset.mem_Icc.mp hz).1
      let canonX : Fin (k + 1) → (Fin (k + 1) → ℕ) → ℕ := fun i c ↦ c i
      have hpre : {ω | centeredPoissonWalk X k ω = (z : ℤ)} =
          (fun ω i ↦ X i ω) ⁻¹' {c | centeredPoissonWalk canonX k c = (z : ℤ)} := by
        ext ω; simp [centeredPoissonWalk_def, canonX]
      rw [hpre, cond_excursion_real_preimage hindep hlaw]
      have hemp : Combinatorics.excursionEvent canonX ∩
          {c | centeredPoissonWalk canonX k c = (z : ℤ)} = ∅ := by
        ext c; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨hexc, heq⟩
        have h0 := centeredPoissonWalk_n_eq_zero_of_mem_excursionEvent hexc
        omega
      rw [measureReal_def, ProbabilityTheory.cond, smul_apply, smul_eq_mul,
        Measure.restrict_apply MeasurableSet.of_discrete, Set.inter_comm, hemp,
        measure_empty, mul_zero, ENNReal.toReal_zero, mul_zero]
    rw [hzero_sum]; positivity
  have hn2 : 2 ≤ n := by omega
  have hkn1 : k ≤ n - 1 := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hsqrt_k : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
  obtain ⟨h_i, _, h_iii⟩ := hC₀ hn2 hk1 hkn1 hd1 hindep hlaw
  rcases le_or_gt (2 * k) n with h2k | h2k
  · have hratio : ((n : ℝ) / ((n - k : ℕ) : ℝ)) ^ (3 / 2 : ℝ) ≤ (4 : ℝ) ^ d := by
      have hle2 : (n : ℝ) / ((n - k : ℕ) : ℝ) ≤ 2 := by
        rw [div_le_iff₀ (Nat.cast_pos.mpr (by omega : 1 ≤ n - k))]
        exact_mod_cast (by omega : n ≤ 2 * (n - k))
      have hd1R : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
      calc ((n : ℝ) / ((n - k : ℕ) : ℝ)) ^ (3 / 2 : ℝ)
          ≤ (2 : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) hle2 (by positivity)
        _ ≤ (2 : ℝ) ^ (2 * (d : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = ((2 : ℝ) ^ (2 : ℝ)) ^ (d : ℝ) := Real.rpow_mul (by norm_num) _ _
        _ = (4 : ℝ) ^ d := by norm_num [Real.rpow_natCast]
    calc ∫ ω, (centeredPoissonWalk X k ω : ℝ) ^ d ∂(P[| Combinatorics.excursionEvent X])
        ≤ (((n : ℝ) / ((n - k : ℕ) : ℝ)) ^ (3 / 2 : ℝ)) *
            (C₀ * (d : ℝ) * Real.sqrt (k : ℝ)) ^ d := h_iii
      _ ≤ (4 : ℝ) ^ d * (C₀ * (d : ℝ) * Real.sqrt (k : ℝ)) ^ d :=
            mul_le_mul_of_nonneg_right hratio (by positivity)
      _ = (4 * C₀ * (d : ℝ) * Real.sqrt (k : ℝ)) ^ d := by rw [← mul_pow]; congr 1; ring
      _ ≤ (max (4 * C₀) (Real.sqrt (2 * C₀)) * (d : ℝ) * Real.sqrt (k : ℝ)) ^ d := by
            refine pow_le_pow_left₀ (by positivity) ?_ d
            have hmax : 4 * C₀ ≤ max (4 * C₀) (Real.sqrt (2 * C₀)) := le_max_left _ _
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmax hd_pos.le)
              hsqrt_k.le
  · have hbase : C₀ * (d : ℝ) * (n : ℝ) ≤
        (max (4 * C₀) (Real.sqrt (2 * C₀)) * (d : ℝ) * Real.sqrt (k : ℝ)) ^ 2 := by
      have hn_le_2k : (n : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast (by omega : n ≤ 2 * k)
      have hd1R : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
      have hd_le_d2 : (d : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
      have hmax : Real.sqrt (2 * C₀) ≤ max (4 * C₀) (Real.sqrt (2 * C₀)) := le_max_right _ _
      have hmax_sq : 2 * C₀ ≤ max (4 * C₀) (Real.sqrt (2 * C₀)) ^ 2 := by
        calc 2 * C₀ = Real.sqrt (2 * C₀) ^ 2 := (Real.sq_sqrt (by positivity)).symm
          _ ≤ max (4 * C₀) (Real.sqrt (2 * C₀)) ^ 2 :=
                pow_le_pow_left₀ (Real.sqrt_nonneg _) hmax 2
      calc C₀ * (d : ℝ) * (n : ℝ)
          ≤ C₀ * (d : ℝ) * (2 * (k : ℝ)) :=
              mul_le_mul_of_nonneg_left hn_le_2k (by positivity)
        _ = (2 * C₀) * (d : ℝ) * (k : ℝ) := by ring
        _ ≤ (2 * C₀) * (d : ℝ) ^ 2 * (k : ℝ) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hd_le_d2 (by positivity)) hk_pos.le
        _ ≤ max (4 * C₀) (Real.sqrt (2 * C₀)) ^ 2 * (d : ℝ) ^ 2 * (k : ℝ) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hmax_sq (sq_nonneg _)) hk_pos.le
        _ = max (4 * C₀) (Real.sqrt (2 * C₀)) ^ 2 * (d : ℝ) ^ 2 * Real.sqrt (k : ℝ) ^ 2 := by
              rw [Real.sq_sqrt hk_pos.le]
        _ = (max (4 * C₀) (Real.sqrt (2 * C₀)) * (d : ℝ) * Real.sqrt (k : ℝ)) ^ 2 := by ring
    calc ∫ ω, (centeredPoissonWalk X k ω : ℝ) ^ d ∂(P[| Combinatorics.excursionEvent X])
        ≤ (C₀ * (d : ℝ) * (n : ℝ)) ^ ((d : ℝ) / 2) := h_i
      _ ≤ ((max (4 * C₀) (Real.sqrt (2 * C₀)) * (d : ℝ) * Real.sqrt (k : ℝ)) ^ 2) ^
            ((d : ℝ) / 2) := Real.rpow_le_rpow (by positivity) hbase (by positivity)
      _ = (max (4 * C₀) (Real.sqrt (2 * C₀)) * (d : ℝ) * Real.sqrt (k : ℝ)) ^ d := by
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity), Nat.cast_ofNat,
              mul_div_cancel₀ (d : ℝ) (by norm_num : (2 : ℝ) ≠ 0), Real.rpow_natCast]

end MomentBounds

end Papers.arxiv_2108_08661

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Braverman, Shaofeng H. -C. Jiang,
   Robert Krauthgamer, Xuan Wu, "Coresets for Clustering with Missing Values", arXiv:2106.16112,
   https://arxiv.org/abs/2106.16112. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.KCenter.Gonzalez
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2106_16112.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Distributions.Gaussian.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Approximate Gonzalez and Gaussian Random Projection (`arXiv:2106.16112`, Section 3.3)

This module formalizes:
- **Lemma 3.9**: Approximate Gonzalez greedy traversal in any
  pseudo-metric space produces a `(1 + 2c)`-coreset for `k`-Center, together with a bridge to
  exact Gonzalez (`Cslib.Algorithms.Lean.KCenter.gonzalez`, giving a `3`-coreset).
- **Fact 3.10 (`main.tex:899-902`)**: For any nonzero `u ∈ ℝ^d` and `v ~ N(0, I_d)`,
  `⟪u, v / ‖u‖⟫ ~ N(0, 1)`.
- **Fact 3.11 (`\label{Gaussian_full}`, `main.tex:903-905`)**: Anti-concentration and subgaussian
  tail bounds for `Z ~ N(0, 1)`, together with a Case-1 disproof showing that no single universal
  constant `c > 0` simultaneously satisfies both inequalities as literally stated, and the sharp
  two-constant repair (`c₁ = 1`, `c₂ = 1 / 20`, plus sharp Chernoff tail `2 exp (-t² / 2)`).
- **Lemma 3.12**: `t = O(k log n + log(1 / δ))` i.i.d. standard
  Gaussian vectors in `ℝ^d` simultaneously preserve furthest-point distances up to `Ω(1 / k)` and
  bound all pairwise distortions by `O(√(log n))` with probability at least `1 - δ`.

## Main results

- `approx_gonzalez_coreset`: Lemma 3.9 for any `c`-approximate farthest-first traversal.
- `stdGaussian_inner_unit_law`: Fact 3.10.
- `not_exists_single_const_gaussian_bounds`: Case-1 formalization note disproof for Fact 3.11.
- `gaussian_anticoncentration_le`, `gaussian_tail_le_two_exp`, `gaussian_tail_le_exp`,
  `gaussian_anticoncentration_and_tail`: sharp repaired Fact 3.11.
- `random_projection_guarantee`: Lemma 3.12.
-/

public section

open scoped BigOperators NNReal ENNReal RealInnerProductSpace
open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2106_16112

/-! ### Lemma 3.9: Approximate Gonzalez yields a `(1 + 2c)`-coreset for `k`-Center -/

/-- The prefix set `{b 0, ..., b m}` of a traversal `b : Fin (k + 1) → M`. -/
noncomputable def gonzalezPrefix {M : Type*} {k : ℕ} (b : Fin (k + 1) → M) (m : Fin k) :
    Finset M := by
  classical
  exact (Finset.univ.filter fun r : Fin (k + 1) ↦ r.1 ≤ m.1).image b

/-- The full range set `{b 0, ..., b k}` of a traversal `b : Fin (k + 1) → M`. -/
noncomputable def gonzalezRange {M : Type*} {k : ℕ} (b : Fin (k + 1) → M) : Finset M := by
  classical
  exact Finset.univ.image b

theorem mem_gonzalezRange {M : Type*} {k : ℕ} {b : Fin (k + 1) → M} {x : M} :
    x ∈ gonzalezRange b ↔ ∃ i : Fin (k + 1), b i = x := by
  classical
  simp [gonzalezRange]

theorem mem_gonzalezPrefix_iff {M : Type*} {k : ℕ} {b : Fin (k + 1) → M} {m : Fin k} {x : M} :
    x ∈ gonzalezPrefix b m ↔ ∃ r : Fin (k + 1), r.1 ≤ m.1 ∧ b r = x := by
  classical
  simp [gonzalezPrefix]

theorem mem_gonzalezPrefix {M : Type*} {k : ℕ} {b : Fin (k + 1) → M} {m : Fin k}
    {r : Fin (k + 1)} (hr : r.1 ≤ m.1) : b r ∈ gonzalezPrefix b m :=
  mem_gonzalezPrefix_iff.2 ⟨r, hr, rfl⟩

theorem gonzalezPrefix_nonempty {M : Type*} {k : ℕ} (b : Fin (k + 1) → M) (m : Fin k) :
    (gonzalezPrefix b m).Nonempty :=
  ⟨b 0, mem_gonzalezPrefix (Nat.zero_le m.1)⟩

theorem gonzalezPrefix_subset_range {M : Type*} {k : ℕ} (b : Fin (k + 1) → M) (m : Fin k) :
    gonzalezPrefix b m ⊆ gonzalezRange b := by
  classical
  intro x hx
  obtain ⟨r, _, rfl⟩ := Finset.mem_image.1 hx
  exact mem_gonzalezRange.2 ⟨r, rfl⟩

/-- Predicate stating that `b : Fin (k + 1) → M` is a `c`-approximate Gonzalez greedy traversal of
`A ⊆ M`: every `b i ∈ A`, and at each step `m : Fin k`, `b m.succ` is a `c`-approximate furthest
point from `{b 0, ..., b m}`. -/
def IsApproxGonzalezSeq {M : Type*} [PseudoMetricSpace M] (c : ℝ) {k : ℕ}
    (A : Finset M) (b : Fin (k + 1) → M) : Prop :=
  (∀ i : Fin (k + 1), b i ∈ A) ∧
    ∀ m : Fin k, ∀ a ∈ A,
      metricDistToSet a (gonzalezPrefix b m) ≤
        c * metricDistToSet (b m.succ) (gonzalezPrefix b m)

theorem isApproxGonzalezSeq_iff {M : Type*} [PseudoMetricSpace M] {c : ℝ} {k : ℕ}
    {A : Finset M} {b : Fin (k + 1) → M} :
    IsApproxGonzalezSeq c A b ↔
      (∀ i : Fin (k + 1), b i ∈ A) ∧
        ∀ m : Fin k, ∀ a ∈ A,
          metricDistToSet a (gonzalezPrefix b m) ≤
            c * metricDistToSet (b m.succ) (gonzalezPrefix b m) := by
  exact Iff.rfl

/-- **Lemma 3.9**:
In any pseudo-metric space `(M, dist)`, the image `B = {b 0, ..., b k}` of a `c`-approximate
Gonzalez greedy traversal of a finite set `A ⊆ M` is a `(1 + 2c)`-coreset for `k`-Center on `A`
(and has size `|B| ≤ k + 1`). -/
theorem approx_gonzalez_coreset {M : Type*} [PseudoMetricSpace M] {k : ℕ} (hk : 1 ≤ k)
    {c : ℝ} (hc : 0 ≤ c) {A : Finset M} {b : Fin (k + 1) → M}
    (hb : IsApproxGonzalezSeq c A b) :
    IsMetricKCenterCoreset k (1 + 2 * c) A (gonzalezRange b) ∧
      (gonzalezRange b).card ≤ k + 1 := by
  classical
  obtain ⟨hb_mem, hb_step⟩ := isApproxGonzalezSeq_iff.1 hb
  set B : Finset M := gonzalezRange b
  have hB_card : B.card ≤ k + 1 := by
    change (Finset.univ.image b).card ≤ k + 1
    exact (Finset.card_image_le).trans_eq (by rw [Finset.card_univ, Fintype.card_fin])
  refine ⟨(isMetricKCenterCoreset_iff).2 ⟨?_, fun C hC ↦ ?_⟩, hB_card⟩
  · intro x hx
    obtain ⟨i, rfl⟩ := mem_gonzalezRange.1 hx
    exact hb_mem i
  · have hCne : C.Nonempty := Finset.card_pos.1 (by omega)
    have hAne : A.Nonempty := ⟨b 0, hb_mem 0⟩
    have hBne : B.Nonempty := ⟨b 0, mem_gonzalezRange.2 ⟨0, rfl⟩⟩
    set r := metricMaxDistToSet B C
    have hr_nonneg : 0 ≤ r := metricMaxDistToSet_nonneg B C
    -- Assign each `b i` to a nearest center `φ i ∈ C` at distance `≤ r`.
    have hnear : ∀ i : Fin (k + 1), ∃ ctr : C, dist (b i) ctr.1 ≤ r := by
      intro i
      obtain ⟨ctr, hctr, hdist⟩ := exists_dist_eq_metricDistToSet (b i) hCne
      refine ⟨⟨ctr, hctr⟩, ?_⟩
      rw [hdist]
      exact metricDistToSet_le_metricMaxDistToSet (mem_gonzalezRange.2 ⟨i, rfl⟩)
    choose φ hφ using hnear
    -- Pigeonhole principle: `k + 1 > k = |C|` yields `i₁ ≠ i₂` with `φ i₁ = φ i₂`.
    have hcard_lt : Fintype.card C < Fintype.card (Fin (k + 1)) := by
      rw [Fintype.card_coe, Fintype.card_fin, hC]
      omega
    obtain ⟨i₁, i₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt φ hcard_lt
    -- Order the pair as `i < j`.
    have hex_lt : ∃ i j : Fin (k + 1), i.1 < j.1 ∧ φ i = φ j := by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · exact ⟨i₁, i₂, hlt, heq⟩
      · exact ⟨i₂, i₁, hgt, heq.symm⟩
    obtain ⟨i, j, hij, hφij⟩ := hex_lt
    let m : Fin k := ⟨j.1 - 1, by omega⟩
    have hm_succ : m.succ = j := by
      ext
      simp only [Fin.val_succ, m]
      omega
    have him : i.1 ≤ m.1 := by
      simp only [m]
      omega
    -- Every `a ∈ A` is within distance `2cr` of `B`, hence within `(1 + 2c)r` of `C`.
    rw [metricMaxDistToSet_le_iff hAne]
    intro a ha
    have haB : metricDistToSet a B ≤ 2 * c * r := by
      calc metricDistToSet a B
          ≤ metricDistToSet a (gonzalezPrefix b m) :=
            metricDistToSet_anti a (gonzalezPrefix_nonempty b m) (gonzalezPrefix_subset_range b m)
        _ ≤ c * metricDistToSet (b m.succ) (gonzalezPrefix b m) := hb_step m a ha
        _ = c * metricDistToSet (b j) (gonzalezPrefix b m) := by rw [hm_succ]
        _ ≤ c * dist (b j) (b i) :=
            mul_le_mul_of_nonneg_left (metricDistToSet_le_dist (mem_gonzalezPrefix him)) hc
        _ ≤ c * (dist (b j) (φ j).1 + dist (φ j).1 (b i)) :=
            mul_le_mul_of_nonneg_left (dist_triangle (b j) (φ j).1 (b i)) hc
        _ = c * (dist (b j) (φ j).1 + dist (b i) (φ i).1) := by
            rw [← hφij, dist_comm (φ i).1 (b i)]
        _ ≤ c * (r + r) := mul_le_mul_of_nonneg_left (add_le_add (hφ j) (hφ i)) hc
        _ = 2 * c * r := by ring
    obtain ⟨bstar, hbstar, hdb⟩ := exists_dist_eq_metricDistToSet a hBne
    obtain ⟨cstar, hcstar, hdc⟩ := exists_dist_eq_metricDistToSet bstar hCne
    have hbc_le : dist bstar cstar ≤ r := by
      rw [hdc]
      exact metricDistToSet_le_metricMaxDistToSet hbstar
    calc metricDistToSet a C
        ≤ dist a cstar := metricDistToSet_le_dist hcstar
      _ ≤ dist a bstar + dist bstar cstar := dist_triangle a bstar cstar
      _ = metricDistToSet a B + dist bstar cstar := by rw [hdb]
      _ ≤ 2 * c * r + r := add_le_add haB hbc_le
      _ = (1 + 2 * c) * r := by ring

/-- Bridge to `Cslib.Algorithms.Lean.KCenter.gonzalez`: exact Gonzalez on a nonempty list `P`
for `k + 1` steps yields a `3`-coreset for `k`-Center on `P.toFinset`. -/
theorem exact_gonzalez_is_three_coreset {M : Type*} [PseudoMetricSpace M] [DecidableEq M]
    {k : ℕ} (hk : 1 ≤ k) {P : List M} (hP : P ≠ []) :
    IsMetricKCenterCoreset k 3 P.toFinset
      (Cslib.Algorithms.Lean.KCenter.gonzalez (fun x y : M ↦ dist x y) P (k + 1)).toFinset := by
  let g := fun n ↦ Cslib.Algorithms.Lean.KCenter.gonzalez (fun x y : M ↦ dist x y) P n
  have hlen : ∀ n, (g n).length = n := fun n ↦
    Cslib.Algorithms.Lean.KCenter.length_gonzalez hP n
  have hpref : ∀ n m, n ≤ m → (g n).IsPrefix (g m) := by
    intro n m hnm
    induction m with
    | zero =>
      have hn : n = 0 := by omega
      subst hn
      exact List.prefix_refl _
    | succ m ih =>
      rcases eq_or_lt_of_le hnm with rfl | hlt
      · exact List.prefix_refl _
      · refine (ih (by omega)).trans ?_
        change (g m) <+: Cslib.Algorithms.Lean.KCenter.gonzalez _ P (m + 1)
        rw [Cslib.Algorithms.Lean.KCenter.gonzalez_succ]
        unfold Cslib.Algorithms.Lean.KCenter.farthestStep
        cases P.argmax (Cslib.Algorithms.Lean.KCenter.centerDist
            (fun a b : M ↦ dist a b) (g m).toFinset) with
        | none => exact List.prefix_refl _
        | some x => exact List.prefix_append _ _
  let b : Fin (k + 1) → M := fun i ↦ (g (k + 1))[i.1]'(by rw [hlen]; exact i.2)
  have hget_prefix : ∀ n (hn : n ≤ k + 1) (idx : ℕ) (hidx : idx < n),
      (g n)[idx]'(by rw [hlen]; exact hidx) = b ⟨idx, by omega⟩ := by
    intro n hn idx hidx
    exact List.IsPrefix.getElem (hpref n (k + 1) hn) (by rw [hlen]; exact hidx)
  have hB_eq : gonzalezRange b = (g (k + 1)).toFinset := by
    ext x
    rw [mem_gonzalezRange, List.mem_toFinset, List.mem_iff_getElem]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i.1, by rw [hlen]; exact i.2, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, by rw [hlen] at hi; exact hi⟩, rfl⟩
  have hcenterDist_eq : ∀ (S : Finset M) (hS : S.Nonempty) (y : M),
      Cslib.Algorithms.Lean.KCenter.centerDist (fun a b : M ↦ dist a b) S y =
        ((metricDistToSet y S : ℝ) : WithTop ℝ) := by
    intro S hS y
    apply le_antisymm
    · obtain ⟨s, hs, hmin⟩ := exists_dist_eq_metricDistToSet y hS
      rw [← hmin]
      exact Cslib.Algorithms.Lean.KCenter.centerDist_le_of_mem hs
    · by_contra hlt
      rw [not_le] at hlt
      obtain ⟨c, hc, hcy⟩ := Cslib.Algorithms.Lean.KCenter.centerDist_lt_coe_iff.1 hlt
      have := metricDistToSet_le_dist (x := y) hc
      linarith
  have hseq : IsApproxGonzalezSeq 1 P.toFinset b := by
    rw [isApproxGonzalezSeq_iff]
    refine ⟨fun i ↦ List.mem_toFinset.2
      (Cslib.Algorithms.Lean.KCenter.mem_of_mem_gonzalez (List.getElem_mem _)), fun m a ha ↦ ?_⟩
    rw [one_mul]
    have hgm_toFinset : (g (m.1 + 1)).toFinset = gonzalezPrefix b m := by
      ext x
      rw [List.mem_toFinset, List.mem_iff_getElem]
      constructor
      · rintro ⟨idx, hidx, rfl⟩
        have hlt : idx < m.1 + 1 := by rw [hlen] at hidx; exact hidx
        rw [hget_prefix (m.1 + 1) (by omega) idx hlt]
        exact mem_gonzalezPrefix (r := ⟨idx, by omega⟩) (Nat.le_of_lt_succ hlt)
      · intro hx
        obtain ⟨r, hrle, rfl⟩ := mem_gonzalezPrefix_iff.1 hx
        refine ⟨r.1, by rw [hlen]; omega, ?_⟩
        exact hget_prefix (m.1 + 1) (by omega) r.1 (by omega)
    have hgm_ne : (g (m.1 + 1)).toFinset.Nonempty := hgm_toFinset ▸ gonzalezPrefix_nonempty b m
    have hsucc_eq : g (m.1 + 2) =
        Cslib.Algorithms.Lean.KCenter.farthestStep (fun x y : M ↦ dist x y) P (g (m.1 + 1)) :=
      Cslib.Algorithms.Lean.KCenter.gonzalez_succ _ P (m.1 + 1)
    unfold Cslib.Algorithms.Lean.KCenter.farthestStep at hsucc_eq
    match harg : P.argmax (Cslib.Algorithms.Lean.KCenter.centerDist (fun a b : M ↦ dist a b)
        (g (m.1 + 1)).toFinset) with
    | none => exact absurd (List.argmax_eq_none.1 harg) hP
    | some x =>
      rw [harg] at hsucc_eq
      have hbx : b m.succ = x := by
        have h1 := (hget_prefix (m.1 + 2) (by omega) (m.1 + 1) (by omega)).symm
        have h2 : (g (m.1 + 2))[m.1 + 1]'(by rw [hlen]; omega) = x := by
          simp only [hsucc_eq]
          rw [List.getElem_append_right (by rw [hlen])]
          simp [hlen]
        have hfin : (⟨m.1 + 1, by omega⟩ : Fin (k + 1)) = m.succ := rfl
        rw [← hfin, h1, h2]
      have hmax := List.le_of_mem_argmax (List.mem_toFinset.1 ha) harg
      rw [hcenterDist_eq (g (m.1 + 1)).toFinset hgm_ne a,
        hcenterDist_eq (g (m.1 + 1)).toFinset hgm_ne x,
        hgm_toFinset, WithTop.coe_le_coe] at hmax
      rwa [hbx]
  have hcore := (approx_gonzalez_coreset hk zero_le_one hseq).1
  rw [hB_eq] at hcore
  simpa only [show (1 : ℝ) + 2 * 1 = 3 by norm_num] using hcore

/-! ### Fact 3.10: 1D projection of standard multivariate Gaussian is `N(0, 1)` -/

/-- **Fact 3.10 (`main.tex:899-902`)**: If `u ∈ ℝ^d` is nonzero and `v ~ N(0, I_d)`
(`stdGaussian (EuclideanSpace ℝ (Fin d))`), then `⟪u, v / ‖u‖⟫ ~ N(0, 1)`. -/
theorem stdGaussian_inner_unit_law {d : ℕ} {u : EuclideanSpace ℝ (Fin d)} (hu : u ≠ 0) :
    (stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun v ↦ ⟪u, ‖u‖⁻¹ • v⟫) =
      gaussianReal 0 1 := by
  let w : EuclideanSpace ℝ (Fin d) := ‖u‖⁻¹ • u
  have hw_norm : ‖w‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hu)]
  let L : StrongDual ℝ (EuclideanSpace ℝ (Fin d)) := innerSL ℝ w
  have hL_eq : (L : EuclideanSpace ℝ (Fin d) → ℝ) = fun v ↦ ⟪u, ‖u‖⁻¹ • v⟫ := by
    ext v
    simp only [L, innerSL_apply_apply, w, inner_smul_left, inner_smul_right, conj_trivial]
  have hL_norm : ‖L‖ = 1 := by
    rw [show ‖L‖ = ‖w‖ from innerSL_apply_norm ℝ w, hw_norm]
  rw [← hL_eq]
  have hmap := IsGaussian.map_eq_gaussianReal (μ := stdGaussian (EuclideanSpace ℝ (Fin d))) L
  rw [integral_strongDual_stdGaussian L, variance_dual_stdGaussian L, hL_norm, one_pow,
    Real.toNNReal_one] at hmap
  exact hmap

/-! ### Fact 3.11: Gaussian anti-concentration, tail bounds, and Case-1 single-constant note -/

/-- Anti-concentration of `N(0, 1)` (`main.tex:904`):
`P[|Z| ≤ ε] ≤ √(2 / π) · ε ≤ ε` for every `ε ≥ 0`. -/
theorem gaussian_anticoncentration_le {ε : ℝ} (hε : 0 ≤ ε) :
    ((gaussianReal 0 1) {x : ℝ | |x| ≤ ε}).toReal ≤ Real.sqrt (2 / Real.pi) * ε := by
  have hset : {x : ℝ | |x| ≤ ε} = Set.Icc (-ε) ε := by
    ext x
    simp [abs_le]
  rw [hset, gaussianReal_of_var_ne_zero 0 one_ne_zero,
    withDensity_apply _ measurableSet_Icc]
  have hpdf_le : ∀ x : ℝ, gaussianPDF 0 1 x ≤ ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹) := by
    intro x
    rw [gaussianPDF, gaussianPDFReal]
    apply ENNReal.ofReal_le_ofReal
    have hexp : Real.exp (-(x - 0) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ))) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      apply div_nonpos_of_nonpos_of_nonneg
      · exact neg_nonpos.2 (sq_nonneg _)
      · positivity
    calc (Real.sqrt (2 * Real.pi * ((1 : ℝ≥0) : ℝ)))⁻¹ *
            Real.exp (-(x - 0) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ)))
        ≤ (Real.sqrt (2 * Real.pi * ((1 : ℝ≥0) : ℝ)))⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = (Real.sqrt (2 * Real.pi))⁻¹ := by simp
  have hle_enn : ∫⁻ x in Set.Icc (-ε) ε, gaussianPDF 0 1 x ∂volume ≤
      ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹) * volume (Set.Icc (-ε) ε) :=
    (setLIntegral_mono' measurableSet_Icc fun x _ ↦ hpdf_le x).trans_eq (by
      rw [setLIntegral_const])
  rw [Real.volume_Icc, sub_neg_eq_add, ← two_mul, ← ENNReal.ofReal_mul (by positivity)] at hle_enn
  have hreal_eq : (Real.sqrt (2 * Real.pi))⁻¹ * (2 * ε) = Real.sqrt (2 / Real.pi) * ε := by
    have hpi : 0 < Real.pi := Real.pi_pos
    rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity)]
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by positivity)
    have hne2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
    have hnepi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.2 hpi).ne'
    field_simp
    nlinarith [h2]
  rw [hreal_eq] at hle_enn
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

/-- Simplified anti-concentration bound: `P[|Z| ≤ ε] ≤ ε` for every `ε ≥ 0`. -/
theorem gaussian_anticoncentration_le_self {ε : ℝ} (hε : 0 ≤ ε) :
    ((gaussianReal 0 1) {x : ℝ | |x| ≤ ε}).toReal ≤ ε := by
  have hsqrt : Real.sqrt (2 / Real.pi) ≤ 1 := by
    rw [Real.sqrt_le_one, div_le_one Real.pi_pos]
    linarith [Real.pi_gt_three]
  exact (gaussian_anticoncentration_le hε).trans
    (mul_le_of_le_one_left hε hsqrt)

/-- One-sided Chernoff upper tail bound for `N(0, 1)`: `P[Z ≥ t] ≤ exp (-t² / 2)` for `t ≥ 0`. -/
theorem gaussian_upper_tail_le {t : ℝ} (ht : 0 ≤ t) :
    ((gaussianReal 0 1) {x : ℝ | t ≤ x}).toReal ≤ Real.exp (-(t ^ 2 / 2)) := by
  have hmeas : MeasurableSet {x : ℝ | t ≤ x} := measurableSet_Ici
  have hint : Integrable (fun x : ℝ ↦ Real.exp (t * x)) (gaussianReal 0 1) :=
    integrable_exp_mul_gaussianReal t
  have hsub : {x : ℝ | t ≤ x} ⊆ {x : ℝ | Real.exp (t ^ 2) ≤ Real.exp (t * x)} := by
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx ⊢
    exact Real.exp_le_exp.2 (by nlinarith)
  have hmarkov :
      Real.exp (t ^ 2) * ((gaussianReal 0 1) {x : ℝ | t ≤ x}).toReal ≤
        ∫ x, Real.exp (t * x) ∂gaussianReal 0 1 := by
    have h1 := mul_meas_ge_le_integral_of_nonneg (μ := gaussianReal 0 1)
      (f := fun x : ℝ ↦ Real.exp (t * x))
      (ae_of_all _ fun x ↦ (Real.exp_pos _).le) hint (Real.exp (t ^ 2))
    have hmono : ((gaussianReal 0 1) {x : ℝ | t ≤ x}).toReal ≤
        ((gaussianReal 0 1) {x : ℝ | Real.exp (t ^ 2) ≤ Real.exp (t * x)}).toReal :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
    calc Real.exp (t ^ 2) * ((gaussianReal 0 1) {x : ℝ | t ≤ x}).toReal
        ≤ Real.exp (t ^ 2) *
            ((gaussianReal 0 1) {x : ℝ | Real.exp (t ^ 2) ≤ Real.exp (t * x)}).toReal :=
          mul_le_mul_of_nonneg_left hmono (Real.exp_pos _).le
      _ ≤ ∫ x, Real.exp (t * x) ∂gaussianReal 0 1 := by
          simpa only [Measure.real] using h1
  have hmgf : ∫ x, Real.exp (t * x) ∂gaussianReal 0 1 = Real.exp (t ^ 2 / 2) := by
    have h := mgf_id_gaussianReal (μ := 0) (v := 1)
    have ht_eq := congr_fun h t
    simpa [mgf] using ht_eq
  rw [hmgf] at hmarkov
  have hpos : 0 < Real.exp (t ^ 2) := Real.exp_pos _
  rw [show Real.exp (-(t ^ 2 / 2)) = Real.exp (t ^ 2 / 2) / Real.exp (t ^ 2) by
    rw [← Real.exp_sub]; congr 1; ring]
  exact (le_div_iff₀' hpos).2 hmarkov

/-- Two-sided Chernoff tail bound for `N(0, 1)`: `P[|Z| ≥ t] ≤ 2 exp (-t² / 2)` for `t ≥ 0`. -/
theorem gaussian_tail_le_two_exp {t : ℝ} (ht : 0 ≤ t) :
    ((gaussianReal 0 1) {x : ℝ | t ≤ |x|}).toReal ≤ 2 * Real.exp (-(t ^ 2 / 2)) := by
  have hsub : {x : ℝ | t ≤ |x|} ⊆ {x : ℝ | t ≤ x} ∪ {x : ℝ | t ≤ -x} := by
    intro x hx
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hx ⊢
    rcases le_or_gt 0 x with h | h
    · left; rwa [abs_of_nonneg h] at hx
    · right; rwa [abs_of_neg h] at hx
  have hneg_eq : (gaussianReal 0 1) {x : ℝ | t ≤ -x} = (gaussianReal 0 1) {x : ℝ | t ≤ x} := by
    have hmap : (gaussianReal 0 1).map Neg.neg = gaussianReal 0 1 := by
      simpa using gaussianReal_map_neg (μ := 0) (v := 1)
    calc (gaussianReal 0 1) {x : ℝ | t ≤ -x}
        = ((gaussianReal 0 1).map Neg.neg) (Set.Ici t) := by
          rw [Measure.map_apply measurable_neg measurableSet_Ici]
          rfl
      _ = (gaussianReal 0 1) {x : ℝ | t ≤ x} := by
          rw [hmap]; rfl
  have hunion :
      (gaussianReal 0 1) {x : ℝ | t ≤ |x|} ≤
        (gaussianReal 0 1) {x : ℝ | t ≤ x} + (gaussianReal 0 1) {x : ℝ | t ≤ -x} :=
    (measure_mono hsub).trans (measure_union_le _ _)
  have hreal :
      ((gaussianReal 0 1) {x : ℝ | t ≤ |x|}).toReal ≤
        ((gaussianReal 0 1) {x : ℝ | t ≤ x}).toReal +
          ((gaussianReal 0 1) {x : ℝ | t ≤ -x}).toReal := by
    calc ((gaussianReal 0 1) {x : ℝ | t ≤ |x|}).toReal
        ≤ ((gaussianReal 0 1) {x : ℝ | t ≤ x} + (gaussianReal 0 1) {x : ℝ | t ≤ -x}).toReal :=
          ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, measure_ne_top _ _⟩) hunion
      _ = _ := ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)
  rw [hneg_eq] at hreal
  linarith [gaussian_upper_tail_le ht]

/-- Lower bound on the Gaussian probability of an interval `[a, b]` using the minimum of the density
at `max |a| |b|`. -/
private lemma gaussian_Icc_ge {a b : ℝ} (hab : a ≤ b) :
    (b - a) * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((max |a| |b|) ^ 2 / 2)) ≤
      ((gaussianReal 0 1) (Set.Icc a b)).toReal := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, withDensity_apply _ measurableSet_Icc]
  set M := max |a| |b|
  have hpdf_ge : ∀ x ∈ Set.Icc a b,
      ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(M ^ 2 / 2))) ≤
        gaussianPDF 0 1 x := by
    intro x hx
    rw [gaussianPDF, gaussianPDFReal]
    apply ENNReal.ofReal_le_ofReal
    have hx_le : |x| ≤ M := by
      rw [abs_le]
      constructor
      · have : -M ≤ -|a| := neg_le_neg (le_max_left _ _)
        linarith [neg_abs_le a, hx.1]
      · have : |b| ≤ M := le_max_right _ _
        linarith [le_abs_self b, hx.2]
    have hx_sq : x ^ 2 ≤ M ^ 2 := by
      rw [← sq_abs x]
      exact pow_le_pow_left₀ (abs_nonneg x) hx_le 2
    have hexp : Real.exp (-(M ^ 2 / 2)) ≤ Real.exp (-(x - 0) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ))) := by
      apply Real.exp_le_exp.2
      simp only [sub_zero, NNReal.coe_one, mul_one]
      linarith
    calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(M ^ 2 / 2))
        = (Real.sqrt (2 * Real.pi * ((1 : ℝ≥0) : ℝ)))⁻¹ * Real.exp (-(M ^ 2 / 2)) := by simp
      _ ≤ (Real.sqrt (2 * Real.pi * ((1 : ℝ≥0) : ℝ)))⁻¹ *
            Real.exp (-(x - 0) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ))) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
  have hge_enn :
      ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(M ^ 2 / 2))) *
          volume (Set.Icc a b) ≤
        ∫⁻ x in Set.Icc a b, gaussianPDF 0 1 x ∂volume := by
    rw [← setLIntegral_const]
    exact setLIntegral_mono' measurableSet_Icc hpdf_ge
  rw [Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity)] at hge_enn
  have hne_top : ∫⁻ x in Set.Icc a b, gaussianPDF 0 1 x ∂volume ≠ ⊤ := by
    rw [← withDensity_apply _ measurableSet_Icc, ← gaussianReal_of_var_ne_zero 0 one_ne_zero]
    exact measure_ne_top _ _
  have hreal := ENNReal.toReal_mono hne_top hge_enn
  rw [ENNReal.toReal_ofReal (by positivity)] at hreal
  linarith

/-- Exponential tail bound for ALL `t > 0` with explicit universal constant `c₂ = 1 / 20`
(Fact 3.11): `P[|Z| ≥ t] ≤ exp (-t² / 20)`. -/
theorem gaussian_tail_le_exp {t : ℝ} (ht : 0 < t) :
    ((gaussianReal 0 1) {x : ℝ | t ≤ |x|}).toReal ≤ Real.exp (-(t ^ 2 / 20)) := by
  by_cases ht2 : 2 ≤ t
  · have htwo := gaussian_tail_le_two_exp ht.le
    have hlog2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    have hexp : 2 * Real.exp (-(t ^ 2 / 2)) ≤ Real.exp (-(t ^ 2 / 20)) := by
      calc 2 * Real.exp (-(t ^ 2 / 2))
          = Real.exp (Real.log 2 - t ^ 2 / 2) := by
            rw [Real.exp_sub, Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.exp_neg,
              ← div_eq_mul_inv]
        _ ≤ Real.exp (-(t ^ 2 / 20)) := by
            apply Real.exp_le_exp.2
            nlinarith
    exact htwo.trans hexp
  · push Not at ht2
    have hmeas_lt : MeasurableSet {x : ℝ | |x| < t} :=
      measurableSet_lt (measurable_norm) measurable_const
    have hcompl : {x : ℝ | t ≤ |x|} = {x : ℝ | |x| < t}ᶜ := by
      ext x; simp [not_lt]
    rw [hcompl, prob_compl_eq_one_sub hmeas_lt,
      ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
    have hsub_Icc : Set.Icc (-(t / 2)) (t / 2) ⊆ {x : ℝ | |x| < t} := by
      intro x hx
      simp only [Set.mem_ofPred_eq]
      rw [abs_lt]
      constructor <;> linarith [hx.1, hx.2]
    have hlow := gaussian_Icc_ge (a := -(t / 2)) (b := t / 2) (by linarith)
    have hM : max |-(t / 2)| |t / 2| = t / 2 := by
      rw [abs_neg, max_self, abs_of_pos (by linarith)]
    rw [hM] at hlow
    have hsqrt_le : Real.sqrt (2 * Real.pi) ≤ 3 := by
      rw [Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 3)]
      linarith [Real.pi_lt_d2]
    have hinv_ge : (1 : ℝ) / 3 ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by
      rw [one_div]
      exact inv_anti₀ (Real.sqrt_pos.2 (by positivity)) hsqrt_le
    have hexp_ge : (1 : ℝ) / 2 ≤ Real.exp (-((t / 2) ^ 2 / 2)) := by
      have hsq : (t / 2) ^ 2 / 2 ≤ 1 / 2 := by nlinarith
      linarith [Real.add_one_le_exp (-((t / 2) ^ 2 / 2))]
    have hinner : t ^ 2 / 20 ≤ ((gaussianReal 0 1) {x : ℝ | |x| < t}).toReal := by
      have hmono : ((gaussianReal 0 1) (Set.Icc (-(t / 2)) (t / 2))).toReal ≤
          ((gaussianReal 0 1) {x : ℝ | |x| < t}).toReal :=
        ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub_Icc)
      have hprod : t * (1 / 3) * (1 / 2) ≤
          (t / 2 - -(t / 2)) * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((t / 2) ^ 2 / 2)) := by
        have hdiff : t / 2 - -(t / 2) = t := by ring
        rw [hdiff]
        have h1 : t * (1 / 3) ≤ t * (Real.sqrt (2 * Real.pi))⁻¹ :=
          mul_le_mul_of_nonneg_left hinv_ge ht.le
        exact mul_le_mul h1 hexp_ge (by positivity) (by positivity)
      have ht_bound : t ^ 2 / 20 ≤ t * (1 / 3) * (1 / 2) := by nlinarith
      linarith
    linarith [Real.add_one_le_exp (-(t ^ 2 / 20))]

/-- **Repaired Fact 3.11**:
There exist universal constants `c₁ > 0` and `c₂ > 0` such that for `Z ~ N(0, 1)`,
`P[|Z| ≤ 1 / k] ≤ c₁ / k` for all `k ≥ 1` and `P[|Z| ≥ t] ≤ exp (-c₂ t²)` for all `t > 0`. -/
theorem gaussian_anticoncentration_and_tail :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      (∀ k : ℕ, 1 ≤ k → ((gaussianReal 0 1) {x : ℝ | |x| ≤ 1 / (k : ℝ)}).toReal ≤ c₁ / k) ∧
      (∀ t : ℝ, 0 < t → ((gaussianReal 0 1) {x : ℝ | t ≤ |x|}).toReal ≤
        Real.exp (-(c₂ * t ^ 2))) := by
  refine ⟨1, 1 / 20, by norm_num, by norm_num, fun k hk ↦ ?_, fun t ht ↦ ?_⟩
  · exact gaussian_anticoncentration_le_self (by positivity)
  · simpa only [one_div_mul_eq_div] using gaussian_tail_le_exp ht

/-- **Case-1 Formalization Note (counterexample to single-constant Fact 3.11)**:
No single constant `c > 0` can satisfy both `P[|Z| ≤ 1 / k] ≤ c / k` (even at `k = 2`) and
`P[|Z| ≥ t] ≤ exp (-c t²)` (for all `t > 0`): anti-concentration at `k = 2` forces `c > 3/5`,
whereas the Gaussian tail decays like `exp (-t² / 2)`, violating `exp (-c t²)` at `t = 20`. -/
theorem not_exists_single_const_gaussian_bounds :
    ¬ ∃ c : ℝ, 0 < c ∧
      (∀ k : ℕ, 1 ≤ k → ((gaussianReal 0 1) {x : ℝ | |x| ≤ 1 / (k : ℝ)}).toReal ≤ c / k) ∧
      (∀ t : ℝ, 0 < t → ((gaussianReal 0 1) {x : ℝ | t ≤ |x|}).toReal ≤
        Real.exp (-(c * t ^ 2))) := by
  rintro ⟨c, _, hanti, htail⟩
  -- Step 1: Anti-concentration at `k = 2` forces `c ≥ 3 / 5`.
  have hk2 := hanti 2 (by omega)
  have hlow2 := gaussian_Icc_ge (a := -(1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) (by norm_num)
  have hset2 : {x : ℝ | |x| ≤ 1 / (2 : ℝ)} = Set.Icc (-(1 / 2 : ℝ)) (1 / 2 : ℝ) := by
    ext x; simp [abs_le]
  rw [show ((2 : ℕ) : ℝ) = 2 by norm_num, hset2] at hk2
  have hM2 : max |-(1 / 2 : ℝ)| |(1 / 2 : ℝ)| = 1 / 2 := by norm_num
  rw [hM2] at hlow2
  have hsqrt_lt : Real.sqrt (2 * Real.pi) ≤ 2.52 := by
    rw [Real.sqrt_le_left (by norm_num)]
    linarith [Real.pi_lt_d2]
  have hinv_ge : (1 : ℝ) / 2.52 ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by
    rw [one_div]
    exact inv_anti₀ (Real.sqrt_pos.2 (by positivity)) hsqrt_lt
  have hexp2 : (7 : ℝ) / 8 ≤ Real.exp (-((1 / 2 : ℝ) ^ 2 / 2)) := by
    linarith [Real.add_one_le_exp (-((1 / 2 : ℝ) ^ 2 / 2))]
  have hc_ge : (3 : ℝ) / 5 ≤ c := by
    have hdiff : (1 / 2 : ℝ) - -(1 / 2) = 1 := by norm_num
    rw [hdiff, one_mul] at hlow2
    have hmul : (1 / 2.52 : ℝ) * (7 / 8) ≤
        (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((1 / 2 : ℝ) ^ 2 / 2)) :=
      mul_le_mul hinv_ge hexp2 (by positivity) (by positivity)
    linarith
  -- Step 2: Lower bound `P[|Z| ≥ 20]` via `[20, 21]`, contradicting `exp (-c * 400)`.
  have ht20 := htail 20 (by norm_num)
  have hsub20 : Set.Icc (20 : ℝ) 21 ⊆ {x : ℝ | (20 : ℝ) ≤ |x|} := by
    intro x hx
    simp only [Set.mem_ofPred_eq]
    rw [abs_of_nonneg (by linarith [hx.1])]
    exact hx.1
  have hmono20 : ((gaussianReal 0 1) (Set.Icc (20 : ℝ) 21)).toReal ≤
      ((gaussianReal 0 1) {x : ℝ | (20 : ℝ) ≤ |x|}).toReal :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub20)
  have hlow20 := gaussian_Icc_ge (a := (20 : ℝ)) (b := 21) (by norm_num)
  have hM20 : max |(20 : ℝ)| |21| = 21 := by norm_num
  rw [hM20] at hlow20
  have h1 : (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(21 ^ 2 / 2 : ℝ)) ≤
      Real.exp (-(c * 20 ^ 2)) := by
    have hdiff20 : (21 : ℝ) - 20 = 1 := by norm_num
    rw [hdiff20, one_mul] at hlow20
    exact hlow20.trans (hmono20.trans ht20)
  have h2 : Real.exp (-(c * 20 ^ 2)) ≤ Real.exp (-240) :=
    Real.exp_le_exp.2 (by nlinarith)
  have h3 : Real.exp (240 - 21 ^ 2 / 2 : ℝ) ≤ Real.sqrt (2 * Real.pi) := by
    have hcomb : (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(21 ^ 2 / 2 : ℝ)) ≤ Real.exp (-240) :=
      h1.trans h2
    have hpos_e : 0 < Real.exp (-240 : ℝ) := Real.exp_pos _
    have hpos_s : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
    rw [Real.exp_sub, div_le_iff₀ (Real.exp_pos _)]
    have hmul_s := mul_le_mul_of_nonneg_left hcomb hpos_s.le
    rw [← mul_assoc, mul_inv_cancel₀ hpos_s.ne', one_mul] at hmul_s
    have hmul_e := mul_le_mul_of_nonneg_left hmul_s (Real.exp_pos (240 : ℝ)).le
    have hcancel : Real.exp (240 : ℝ) * Real.exp (-240 : ℝ) = 1 := by
      rw [← Real.exp_add]; simp
    have hrearr : Real.exp (240 : ℝ) * (Real.sqrt (2 * Real.pi) * Real.exp (-240 : ℝ)) =
        Real.sqrt (2 * Real.pi) := by
      calc Real.exp (240 : ℝ) * (Real.sqrt (2 * Real.pi) * Real.exp (-240 : ℝ))
          = Real.sqrt (2 * Real.pi) * (Real.exp (240 : ℝ) * Real.exp (-240 : ℝ)) := by ring
        _ = Real.sqrt (2 * Real.pi) := by rw [hcancel, mul_one]
    rw [hrearr] at hmul_e
    have hmul_e2 := mul_le_mul_of_nonneg_right hmul_e (Real.exp_pos (21 ^ 2 / 2 : ℝ)).le
    have hcancel2 : Real.exp (-(21 ^ 2 / 2 : ℝ)) * Real.exp (21 ^ 2 / 2 : ℝ) = 1 := by
      rw [← Real.exp_add]; simp
    calc Real.exp (240 : ℝ)
        = Real.exp (240 : ℝ) * (Real.exp (-(21 ^ 2 / 2 : ℝ)) * Real.exp (21 ^ 2 / 2 : ℝ)) := by
          rw [hcancel2, mul_one]
      _ = Real.exp (240 : ℝ) * Real.exp (-(21 ^ 2 / 2 : ℝ)) * Real.exp (21 ^ 2 / 2 : ℝ) := by
          ring
      _ ≤ Real.sqrt (2 * Real.pi) * Real.exp (21 ^ 2 / 2 : ℝ) := hmul_e2
  have h4 : (20 : ℝ) ≤ Real.exp (240 - 21 ^ 2 / 2 : ℝ) := by
    linarith [Real.add_one_le_exp (240 - 21 ^ 2 / 2 : ℝ)]
  linarith

/-! ### Lemma 3.12: Random projection lemma -/

/-- The projection guarantee event `\mathcal{E}` of Lemma 3.12 for a collection `V` of `t` vectors
in `ℝ^d` on a finite point set `X ⊂ ℝ^d` with distortion parameter `L` (taken to be
`2 √(2 log |X|)`). -/
def GoodProjectionCollection {d t : ℕ} (X : Finset (EuclideanSpace ℝ (Fin d))) (k : ℕ) (L : ℝ)
    (V : Fin t → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ C : Finset (EuclideanSpace ℝ (Fin d)), C ⊆ X → C.card ≤ k → ∀ x ∈ X,
    ∃ r : Fin t,
      (∀ c ∈ C, (1 / (4 * (k : ℝ))) * ‖c - x‖ ≤ |⟪x, V r⟫ - ⟪c, V r⟫|) ∧
      (∀ a ∈ X, ∀ b ∈ X, |⟪a, V r⟫ - ⟪b, V r⟫| ≤ L * ‖a - b‖)

theorem goodProjectionCollection_iff {d t : ℕ} {X : Finset (EuclideanSpace ℝ (Fin d))} {k : ℕ}
    {L : ℝ} {V : Fin t → EuclideanSpace ℝ (Fin d)} :
    GoodProjectionCollection X k L V ↔
      ∀ C : Finset (EuclideanSpace ℝ (Fin d)), C ⊆ X → C.card ≤ k → ∀ x ∈ X,
        ∃ r : Fin t,
          (∀ c ∈ C, (1 / (4 * (k : ℝ))) * ‖c - x‖ ≤ |⟪x, V r⟫ - ⟪c, V r⟫|) ∧
          (∀ a ∈ X, ∀ b ∈ X, |⟪a, V r⟫ - ⟪b, V r⟫| ≤ L * ‖a - b‖) := by
  exact Iff.rfl

/-- Number of subsets of a finset `X` of size at most `k` is bounded by `(|X| + 1)^k`. -/
private lemma card_subsets_of_finset_le {α : Type*} (X : Finset α) (k : ℕ) :
    (X.powerset.filter fun C ↦ C.card ≤ k).card ≤ (X.card + 1) ^ k := by
  classical
  induction k with
  | zero =>
    have hsub : (X.powerset.filter fun C ↦ C.card ≤ 0) ⊆ {∅} := by
      intro C hC
      simp only [Finset.mem_filter, Finset.mem_powerset, Nat.le_zero, Finset.card_eq_zero] at hC
      simp [hC.2]
    exact (Finset.card_le_card hsub).trans (by simp)
  | succ k ih =>
    let A := X.powerset.filter fun C ↦ C.card ≤ k
    let B := X.powerset.filter fun C ↦ C.card = k + 1
    have hsplit : (X.powerset.filter fun C ↦ C.card ≤ k + 1) = A ∪ B := by
      ext C
      simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_powerset]
      constructor
      · intro ⟨hsub, hle⟩
        rcases eq_or_lt_of_le hle with heq | hlt
        · exact Or.inr ⟨hsub, heq⟩
        · exact Or.inl ⟨hsub, by omega⟩
      · rintro (⟨hsub, hle⟩ | ⟨hsub, heq⟩) <;> exact ⟨hsub, by omega⟩
    rw [hsplit]
    have hB_le : B.card ≤ X.card * A.card := by
      let f : α × Finset α → Finset α := fun p ↦ insert p.1 p.2
      have hsub : B ⊆ (X ×ˢ A).image f := by
        intro C hC
        simp only [B, Finset.mem_filter, Finset.mem_powerset] at hC
        have hCne : C.Nonempty := Finset.card_pos.1 (by omega)
        obtain ⟨x, hx⟩ := hCne
        refine Finset.mem_image.2 ⟨(x, C.erase x), Finset.mem_product.2 ⟨hC.1 hx, ?_⟩, ?_⟩
        · simp only [A, Finset.mem_filter, Finset.mem_powerset, Finset.card_erase_of_mem hx]
          exact ⟨(Finset.erase_subset x C).trans hC.1, by omega⟩
        · exact Finset.insert_erase hx
      calc B.card ≤ ((X ×ˢ A).image f).card := Finset.card_le_card hsub
        _ ≤ (X ×ˢ A).card := Finset.card_image_le
        _ = X.card * A.card := Finset.card_product X A
    calc (A ∪ B).card ≤ A.card + B.card := Finset.card_union_le A B
      _ ≤ A.card + X.card * A.card := Nat.add_le_add_left hB_le _
      _ = (X.card + 1) * A.card := by ring
      _ ≤ (X.card + 1) * (X.card + 1) ^ k := Nat.mul_le_mul_left _ ih
      _ = (X.card + 1) ^ (k + 1) := by rw [pow_succ']

/-- Single-vector failure probability for fixed `(C, x)` in Lemma 3.12 is at most `1 / 2`. -/
private lemma single_vector_bad_prob_le_half {d k : ℕ} (hk : 1 ≤ k)
    (X : Finset (EuclideanSpace ℝ (Fin d))) {C : Finset (EuclideanSpace ℝ (Fin d))}
    (hCk : C.card ≤ k) (x : EuclideanSpace ℝ (Fin d)) :
    (stdGaussian (EuclideanSpace ℝ (Fin d)))
      {v | ¬ ((∀ c ∈ C, (1 / (4 * (k : ℝ))) * ‖c - x‖ ≤ |⟪x, v⟫ - ⟪c, v⟫|) ∧
        (∀ a ∈ X, ∀ b ∈ X,
          |⟪a, v⟫ - ⟪b, v⟫| ≤ (2 * Real.sqrt (2 * Real.log X.card)) * ‖a - b‖))} ≤
      ENNReal.ofReal (1 / 2) := by
  classical
  set γ := stdGaussian (EuclideanSpace ℝ (Fin d))
  set L : ℝ := 2 * Real.sqrt (2 * Real.log X.card)
  let bad1 : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d)) :=
    fun c ↦ {v | |⟪x, v⟫ - ⟪c, v⟫| < (1 / (4 * (k : ℝ))) * ‖c - x‖}
  let bad2 : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
      Set (EuclideanSpace ℝ (Fin d)) :=
    fun p ↦ {v | L * ‖p.1 - p.2‖ < |⟪p.1, v⟫ - ⟪p.2, v⟫|}
  have hsub :
      {v | ¬ ((∀ c ∈ C, (1 / (4 * (k : ℝ))) * ‖c - x‖ ≤ |⟪x, v⟫ - ⟪c, v⟫|) ∧
        (∀ a ∈ X, ∀ b ∈ X, |⟪a, v⟫ - ⟪b, v⟫| ≤ L * ‖a - b‖))} ⊆
        (⋃ c ∈ C, bad1 c) ∪ (⋃ p ∈ X.offDiag, bad2 p) := by
    intro v hv
    simp only [Set.mem_ofPred_eq, not_and_or] at hv
    rcases hv with h1 | h2
    · push Not at h1
      obtain ⟨c, hc, hlt⟩ := h1
      exact Set.mem_union_left _ (Set.mem_biUnion hc hlt)
    · push Not at h2
      obtain ⟨a, ha, b, hb, hlt⟩ := h2
      have hne : a ≠ b := by
        intro heq
        subst heq
        simp only [sub_self, norm_zero, mul_zero, abs_zero, lt_self_iff_false] at hlt
      exact Set.mem_union_right _
        (Set.mem_biUnion (x := (a, b)) (Finset.mem_offDiag.2 ⟨ha, hb, hne⟩)
          (by simpa [bad2] using hlt))
  -- Bound each `bad1 c` by `1 / (4k)`.
  have hbad1 : ∀ c ∈ C, γ (bad1 c) ≤ ENNReal.ofReal (1 / (4 * (k : ℝ))) := by
    intro c _
    by_cases hcx : c - x = 0
    · have heq : c = x := sub_eq_zero.1 hcx
      have hempty : bad1 c = ∅ := by
        ext v
        simp [bad1, heq]
      rw [hempty, measure_empty]
      exact zero_le
    · have hnorm_pos : 0 < ‖c - x‖ := norm_pos_iff.2 hcx
      have hset_sub : bad1 c ⊆
          (fun v ↦ ⟪c - x, ‖c - x‖⁻¹ • v⟫) ⁻¹' {z : ℝ | |z| ≤ 1 / (4 * (k : ℝ))} := by
        intro v hv
        simp only [bad1, Set.mem_ofPred_eq, Set.mem_preimage] at hv ⊢
        rw [inner_smul_right, inner_sub_left, abs_mul, abs_inv, abs_norm, abs_sub_comm ⟪c, v⟫]
        rw [inv_mul_le_iff₀ hnorm_pos, mul_comm ‖c - x‖]
        exact hv.le
      have hfn_eq : (fun v : EuclideanSpace ℝ (Fin d) ↦ ⟪c - x, ‖c - x‖⁻¹ • v⟫) =
          innerSL ℝ (‖c - x‖⁻¹ • (c - x)) := by
        ext v
        rw [innerSL_apply_apply, real_inner_smul_left, real_inner_smul_right]
      have hmeas_fn : Measurable (fun v : EuclideanSpace ℝ (Fin d) ↦ ⟪c - x, ‖c - x‖⁻¹ • v⟫) := by
        rw [hfn_eq]
        exact (innerSL ℝ (‖c - x‖⁻¹ • (c - x))).continuous.measurable
      have hmeas_set : MeasurableSet {z : ℝ | |z| ≤ 1 / (4 * (k : ℝ))} :=
        measurableSet_le measurable_norm measurable_const
      calc γ (bad1 c)
          ≤ γ ((fun v ↦ ⟪c - x, ‖c - x‖⁻¹ • v⟫) ⁻¹' {z : ℝ | |z| ≤ 1 / (4 * (k : ℝ))}) :=
            measure_mono hset_sub
        _ = (γ.map (fun v ↦ ⟪c - x, ‖c - x‖⁻¹ • v⟫)) {z : ℝ | |z| ≤ 1 / (4 * (k : ℝ))} :=
            (Measure.map_apply hmeas_fn hmeas_set).symm
        _ = (gaussianReal 0 1) {z : ℝ | |z| ≤ 1 / (4 * (k : ℝ))} := by
            rw [stdGaussian_inner_unit_law hcx]
        _ ≤ ENNReal.ofReal (1 / (4 * (k : ℝ))) := by
            rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
            exact ENNReal.ofReal_le_ofReal (gaussian_anticoncentration_le_self (by positivity))
  -- Bound `∑ p ∈ X.offDiag, γ (bad2 p) ≤ 1 / 4` uniformly for all `X`.
  have hbad2_sum : (∑ p ∈ X.offDiag, γ (bad2 p)) ≤ ENNReal.ofReal (1 / 4) := by
    by_cases hn2 : 2 ≤ X.card
    · have hpair : ∀ p ∈ X.offDiag, γ (bad2 p) ≤ ENNReal.ofReal (2 / (X.card : ℝ) ^ 4) := by
        intro p hp
        have hab : p.1 - p.2 ≠ 0 := sub_ne_zero.2 (Finset.mem_offDiag.1 hp).2.2
        have hnorm_pos : 0 < ‖p.1 - p.2‖ := norm_pos_iff.2 hab
        have hset_sub : bad2 p ⊆
            (fun v ↦ ⟪p.1 - p.2, ‖p.1 - p.2‖⁻¹ • v⟫) ⁻¹' {z : ℝ | L ≤ |z|} := by
          intro v hv
          simp only [bad2, Set.mem_ofPred_eq, Set.mem_preimage] at hv ⊢
          rw [inner_smul_right, inner_sub_left, abs_mul, abs_inv, abs_norm,
            le_inv_mul_iff₀ hnorm_pos, mul_comm ‖p.1 - p.2‖]
          exact hv.le
        have hfn_eq : (fun v : EuclideanSpace ℝ (Fin d) ↦ ⟪p.1 - p.2, ‖p.1 - p.2‖⁻¹ • v⟫) =
            innerSL ℝ (‖p.1 - p.2‖⁻¹ • (p.1 - p.2)) := by
          ext v
          rw [innerSL_apply_apply, real_inner_smul_left, real_inner_smul_right]
        have hmeas_fn :
            Measurable (fun v : EuclideanSpace ℝ (Fin d) ↦ ⟪p.1 - p.2, ‖p.1 - p.2‖⁻¹ • v⟫) := by
          rw [hfn_eq]
          exact (innerSL ℝ (‖p.1 - p.2‖⁻¹ • (p.1 - p.2))).continuous.measurable
        have hmeas_set : MeasurableSet {z : ℝ | L ≤ |z|} :=
          measurableSet_le measurable_const measurable_norm
        have hL_nonneg : 0 ≤ L := by positivity
        have htail_eq : 2 * Real.exp (-(L ^ 2 / 2)) = 2 / (X.card : ℝ) ^ 4 := by
          have hlog_nonneg : 0 ≤ Real.log X.card :=
            Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X.card))
          have hLsq : L ^ 2 / 2 = 4 * Real.log X.card := by
            dsimp only [L]
            rw [mul_pow, Real.sq_sqrt (by positivity)]
            ring
          rw [hLsq]
          have hnx : (0 : ℝ) < X.card := Nat.cast_pos.2 (by omega)
          rw [Real.exp_neg, show (4 : ℝ) * Real.log X.card = ((4 : ℕ) : ℝ) * Real.log X.card
            by norm_num, Real.exp_nat_mul, Real.exp_log hnx, div_eq_mul_inv]
        calc γ (bad2 p)
            ≤ γ ((fun v ↦ ⟪p.1 - p.2, ‖p.1 - p.2‖⁻¹ • v⟫) ⁻¹' {z : ℝ | L ≤ |z|}) :=
              measure_mono hset_sub
          _ = (γ.map (fun v ↦ ⟪p.1 - p.2, ‖p.1 - p.2‖⁻¹ • v⟫)) {z : ℝ | L ≤ |z|} :=
              (Measure.map_apply hmeas_fn hmeas_set).symm
          _ = (gaussianReal 0 1) {z : ℝ | L ≤ |z|} := by
              rw [stdGaussian_inner_unit_law hab]
          _ ≤ ENNReal.ofReal (2 * Real.exp (-(L ^ 2 / 2))) := by
              rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
              exact ENNReal.ofReal_le_ofReal (gaussian_tail_le_two_exp hL_nonneg)
          _ = ENNReal.ofReal (2 / (X.card : ℝ) ^ 4) := by rw [htail_eq]
      calc ∑ p ∈ X.offDiag, γ (bad2 p)
          ≤ ∑ _p ∈ X.offDiag, ENNReal.ofReal (2 / (X.card : ℝ) ^ 4) := Finset.sum_le_sum hpair
        _ = (X.offDiag.card : ℝ≥0∞) * ENNReal.ofReal (2 / (X.card : ℝ) ^ 4) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = ENNReal.ofReal ((X.offDiag.card : ℝ) * (2 / (X.card : ℝ) ^ 4)) := by
            rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        _ ≤ ENNReal.ofReal (1 / 4) := by
            apply ENNReal.ofReal_le_ofReal
            have hoff : (X.offDiag.card : ℝ) = (X.card : ℝ) * ((X.card : ℝ) - 1) := by
              rw [Finset.offDiag_card]
              have h1 : X.card ≤ X.card * X.card := Nat.le_mul_self X.card
              rw [Nat.cast_sub h1, Nat.cast_mul]
              ring
            rw [hoff]
            have hnx : (2 : ℝ) ≤ X.card := by exact_mod_cast hn2
            rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
            nlinarith [sq_nonneg ((X.card : ℝ) - 2)]
    · -- `X.card ≤ 1`: `X.offDiag = ∅`.
      have hempty : X.offDiag = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro p hp
        obtain ⟨ha, hb, hne⟩ := Finset.mem_offDiag.1 hp
        have hX1 : X.card ≤ 1 := by omega
        exact hne (Finset.card_le_one.1 hX1 p.1 ha p.2 hb)
      rw [hempty, Finset.sum_empty]
      exact zero_le
  have hbad1_sum : (∑ c ∈ C, γ (bad1 c)) ≤ ENNReal.ofReal (1 / 4) := by
    calc ∑ c ∈ C, γ (bad1 c)
        ≤ ∑ _c ∈ C, ENNReal.ofReal (1 / (4 * (k : ℝ))) := Finset.sum_le_sum hbad1
      _ = (C.card : ℝ≥0∞) * ENNReal.ofReal (1 / (4 * (k : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = ENNReal.ofReal ((C.card : ℝ) * (1 / (4 * (k : ℝ)))) := by
          rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      _ ≤ ENNReal.ofReal (1 / 4) := by
          apply ENNReal.ofReal_le_ofReal
          have hck : (C.card : ℝ) ≤ k := by exact_mod_cast hCk
          have hkpos : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
          rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith
  calc γ {v | ¬ ((∀ c ∈ C, (1 / (4 * (k : ℝ))) * ‖c - x‖ ≤ |⟪x, v⟫ - ⟪c, v⟫|) ∧
          (∀ a ∈ X, ∀ b ∈ X, |⟪a, v⟫ - ⟪b, v⟫| ≤ L * ‖a - b‖))}
      ≤ γ ((⋃ c ∈ C, bad1 c) ∪ (⋃ p ∈ X.offDiag, bad2 p)) := measure_mono hsub
    _ ≤ γ (⋃ c ∈ C, bad1 c) + γ (⋃ p ∈ X.offDiag, bad2 p) := measure_union_le _ _
    _ ≤ (∑ c ∈ C, γ (bad1 c)) + (∑ p ∈ X.offDiag, γ (bad2 p)) :=
        add_le_add (measure_biUnion_finset_le _ _) (measure_biUnion_finset_le _ _)
    _ ≤ ENNReal.ofReal (1 / 4) + ENNReal.ofReal (1 / 4) := add_le_add hbad1_sum hbad2_sum
    _ = ENNReal.ofReal (1 / 2) := by
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        norm_num

/-- Explicit number of random Gaussian projection vectors sufficient for Lemma 3.12:
`t = ⌈(k + 1) * log₂(n + 1) + log₂(1 / δ)⌉₊ = O(k log n + log(1 / δ))`. -/
noncomputable def projectionVectorCount (n k : ℕ) (δ : ℝ) : ℕ :=
  ⌈((k + 1 : ℕ) : ℝ) * Real.logb 2 (n + 1 : ℝ) + Real.logb 2 (1 / δ)⌉₊

theorem projectionVectorCount_mono_n {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) (k : ℕ) (δ : ℝ) :
    projectionVectorCount n₁ k δ ≤ projectionVectorCount n₂ k δ := by
  unfold projectionVectorCount
  apply Nat.ceil_mono
  have hle : (n₁ : ℝ) + 1 ≤ (n₂ : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hn 1
  have hlog : Real.logb 2 ((n₁ : ℝ) + 1) ≤ Real.logb 2 ((n₂ : ℝ) + 1) :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) hle
  gcongr

/-- **Lemma 3.12**:
For any finite `X ⊂ ℝ^d` (`n = |X|`), `k ≥ 1`, `δ > 0`, and `t ≥ projectionVectorCount n k δ`
i.i.d. standard Gaussian vectors `V : Fin t → ℝ^d`, the bad event `¬ GoodProjectionCollection`
has measure at most `δ` (so `GoodProjectionCollection` holds with probability at least `1 - δ`). -/
theorem random_projection_guarantee {d k t : ℕ} (hk : 1 ≤ k)
    (X : Finset (EuclideanSpace ℝ (Fin d))) {δ : ℝ} (hδ : 0 < δ)
    (ht : projectionVectorCount X.card k δ ≤ t) :
    Measure.pi (fun _ : Fin t ↦ stdGaussian (EuclideanSpace ℝ (Fin d)))
      {V | ¬ GoodProjectionCollection X k (2 * Real.sqrt (2 * Real.log X.card)) V} ≤
      ENNReal.ofReal δ := by
  classical
  set γ := stdGaussian (EuclideanSpace ℝ (Fin d))
  set μ := Measure.pi (fun _ : Fin t ↦ γ)
  set L : ℝ := 2 * Real.sqrt (2 * Real.log X.card)
  let pairs := (X.powerset.filter fun C ↦ C.card ≤ k) ×ˢ X
  let singleBad : Finset (EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) →
      Set (EuclideanSpace ℝ (Fin d)) :=
    fun p ↦ {v | ¬ ((∀ c ∈ p.1, (1 / (4 * (k : ℝ))) * ‖c - p.2‖ ≤ |⟪p.2, v⟫ - ⟪c, v⟫|) ∧
      (∀ a ∈ X, ∀ b ∈ X, |⟪a, v⟫ - ⟪b, v⟫| ≤ L * ‖a - b‖))}
  have hsub :
      {V : Fin t → EuclideanSpace ℝ (Fin d) | ¬ GoodProjectionCollection X k L V} ⊆
        ⋃ p ∈ pairs, Set.univ.pi (fun _ : Fin t ↦ singleBad p) := by
    intro V hV
    simp only [Set.mem_ofPred_eq, goodProjectionCollection_iff] at hV
    push Not at hV
    obtain ⟨C, hCX, hCk, x, hx, hfail⟩ := hV
    refine Set.mem_biUnion (x := (C, x)) (Finset.mem_product.2
      ⟨Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hCX, hCk⟩, hx⟩) ?_
    intro r _ ⟨h1, h2⟩
    obtain ⟨a, ha, b, hb, hlt⟩ := hfail r h1
    exact not_le_of_gt hlt (h2 a ha b hb)
  have hterm : ∀ p ∈ pairs,
      μ (Set.univ.pi fun _ : Fin t ↦ singleBad p) ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ t) := by
    intro p hp
    have hCk : p.1.card ≤ k := (Finset.mem_filter.1 (Finset.mem_product.1 hp).1).2
    rw [Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    calc (γ (singleBad p)) ^ t
        ≤ (ENNReal.ofReal (1 / 2)) ^ t :=
          pow_le_pow_left' (single_vector_bad_prob_le_half hk X hCk p.2) t
      _ = ENNReal.ofReal ((1 / 2 : ℝ) ^ t) := (ENNReal.ofReal_pow (by norm_num) t).symm
  have hpairs_card : pairs.card ≤ (X.card + 1) ^ (k + 1) := by
    calc pairs.card
        = (X.powerset.filter fun C ↦ C.card ≤ k).card * X.card := Finset.card_product _ _
      _ ≤ (X.card + 1) ^ k * (X.card + 1) :=
          Nat.mul_le_mul (card_subsets_of_finset_le X k) (Nat.le_succ _)
      _ = (X.card + 1) ^ (k + 1) := by rw [pow_succ]
  have hreal_bound : ((X.card + 1 : ℕ) : ℝ) ^ (k + 1) * (1 / 2 : ℝ) ^ t ≤ δ := by
    have ht_real :
        ((k + 1 : ℕ) : ℝ) * Real.logb 2 (X.card + 1 : ℝ) + Real.logb 2 (1 / δ) ≤ (t : ℝ) := by
      unfold projectionVectorCount at ht
      exact (Nat.le_ceil _).trans (Nat.cast_le.2 ht)
    have hpos_n1 : (0 : ℝ) < (X.card : ℝ) + 1 := by positivity
    have h2pos : (0 : ℝ) < 2 := by norm_num
    have hpow_ge : ((X.card : ℝ) + 1) ^ (k + 1) * (1 / δ) ≤ (2 : ℝ) ^ t := by
      have hlog_eq :
          Real.logb 2 (((X.card : ℝ) + 1) ^ (k + 1) * (1 / δ)) =
            ((k + 1 : ℕ) : ℝ) * Real.logb 2 ((X.card : ℝ) + 1) + Real.logb 2 (1 / δ) := by
        rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow]
      rw [← hlog_eq] at ht_real
      have hrpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) ht_real
      rw [Real.rpow_logb h2pos (by norm_num) (by positivity), Real.rpow_natCast] at hrpow
      exact hrpow
    have h2t_pos : (0 : ℝ) < (2 : ℝ) ^ t := by positivity
    rw [one_div_pow, mul_one_div, div_le_iff₀ h2t_pos]
    have h1 := mul_le_mul_of_nonneg_right hpow_ge hδ.le
    have hcancel : ((X.card : ℝ) + 1) ^ (k + 1) * (1 / δ) * δ = ((X.card : ℝ) + 1) ^ (k + 1) := by
      field_simp
    rw [hcancel] at h1
    push_cast
    linarith
  calc μ {V | ¬ GoodProjectionCollection X k L V}
      ≤ μ (⋃ p ∈ pairs, Set.univ.pi fun _ : Fin t ↦ singleBad p) := measure_mono hsub
    _ ≤ ∑ p ∈ pairs, μ (Set.univ.pi fun _ : Fin t ↦ singleBad p) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _p ∈ pairs, ENNReal.ofReal ((1 / 2 : ℝ) ^ t) := Finset.sum_le_sum hterm
    _ = (pairs.card : ℝ≥0∞) * ENNReal.ofReal ((1 / 2 : ℝ) ^ t) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = ENNReal.ofReal ((pairs.card : ℝ) * (1 / 2 : ℝ) ^ t) := by
        rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    _ ≤ ENNReal.ofReal (((X.card + 1 : ℕ) : ℝ) ^ (k + 1) * (1 / 2 : ℝ) ^ t) := by
        apply ENNReal.ofReal_le_ofReal
        gcongr
        exact_mod_cast hpairs_card
    _ ≤ ENNReal.ofReal δ := ENNReal.ofReal_le_ofReal hreal_bound

end Papers.arxiv_2106_16112

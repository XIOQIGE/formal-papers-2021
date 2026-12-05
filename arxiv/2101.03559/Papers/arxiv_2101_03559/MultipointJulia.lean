/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Abate, "Multipoint Julia theorems",
   arXiv:2101.03559, https://arxiv.org/abs/2101.03559, DOI: https://doi.org/10.4171/rlm/950.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_03559.IteratedQuotientJet
public import Papers.arxiv_2101_03559.TwoPointJulia

import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Multipoint Julia Lemma and Boundary Dilation Lower Bounds

Formalizes the multipoint Julia lemma, recursive boundary limit and dilation identities for
iterated hyperbolic difference quotients, multipoint and origin-centered boundary dilation lower
bounds (finite and infinite series), Mercer's 2018 specialization, and explicit small-degree
higher-derivative lower bounds from Marco Abate, *Multipoint Julia theorems* (`arXiv:2101.03559`),
proved under standard Lean axioms.

## Main declarations

* **Recursive boundary limits and dilations**:
  `boundaryDilation_iterHypDiffQuot_lt_top`, `boundaryDilation_iterHypDiffQuotTuple_lt_top`,
  `hasNontangentialLimit_iterHypDiffQuot`, `hasNontangentialLimit_iterHypDiffQuotTuple`,
  `boundaryDilationVal_iterHypDiffQuot_cons`,
  `boundaryDilationVal_iterHypDiffQuotTuple_succ_castSucc`,
  `nontangentialVal_iterHypDiffQuot_cons`,
  `nontangentialVal_iterHypDiffQuotTuple_succ_castSucc`.
* **Multipoint Julia lemma**:
  `multipoint_julia`, `multipoint_julia_eq_exists_iff`, `multipoint_julia_eq_forall_iff`,
  `multipoint_julia_eq_exists_iff_forall`.
* **Multipoint boundary dilation lower bounds**:
  `multipoint_dilation_lower_bound`, `multipoint_dilation_lower_bound_eq_exists_iff`,
  `multipoint_dilation_lower_bound_eq_forall_iff`,
  `multipoint_dilation_lower_bound_eq_exists_iff_forall`,
  `multipoint_dilation_lower_bound_strictMono`.
* **Norm-only lower bounds and Mercer's 2018 bound**:
  `multipoint_dilation_lower_bound_norm`, `multipoint_dilation_lower_bound_norm_eq_iff`,
  `mercer_2018_bound`.
* **Origin-centered lower bounds**:
  `multipoint_dilation_origin_left_le`, `multipoint_dilation_origin_right_le`,
  `multipoint_dilation_origin_le`, `multipoint_dilation_origin_left_eq_iff`,
  `multipoint_dilation_origin_right_eq_iff`, `multipoint_dilation_origin_eq_iff`.
* **Infinite-series bounds for non-finite Blaschke products**:
  `summable_multipoint_dilation_sharp_series`, `summable_multipoint_dilation_norm_series`,
  `multipoint_dilation_tsum_le`, `summable_multipoint_dilation_origin_sharp_series`,
  `summable_multipoint_dilation_origin_norm_series`, `multipoint_dilation_origin_tsum_le`.
* **Small-degree examples and higher-derivative bounds**:
  `hypDiffQuotBoundary_zero_eq`, `nontangentialVal_iterHypDiffQuot_two_zero`,
  `dilation_lower_bound_deg_one`, `dilation_lower_bound_deg_one_origin`,
  `dilation_lower_bound_deg_two_origin`, `dilation_lower_bound_deg_two_origin_norm`,
  `dilation_lower_bound_deg_two_map_zero`, `dilation_lower_bound_deg_two_deriv_zero`,
  `dilation_lower_bound_deg_three_origin_norm`.

## Source correspondence

Corresponds to Section 1 (`\label{th:0.mpJulia}`, `\label{th:0.bassogen}`, `\label{th:0.bassot}`)
and Section 4 (`\label{sec:3}`, lines 955–1291) of `arXiv:2101.03559`:
* Lines 972–983: recursive boundary finiteness, dilation, and nontangential limit formulas.
* `\label{th:1.mpJulia}`, `\label{eq:1.mpJulia}`, `\label{th:0.mpJulia}`: `multipoint_julia` and
  its equality characterizations.
* `\label{th:2.bassogen}`, `\label{eq:2.bassogen}`, `\label{th:0.bassogen}`:
  `multipoint_dilation_lower_bound` and its equality characterizations.
* `\label{rem:2.bassogen}`: `multipoint_dilation_lower_bound_strictMono`.
* `\label{th:2.bassogenuno}`, `\label{eq:2.bassogenuno}`, `\label{rem:2.Mercer2}`:
  `multipoint_dilation_lower_bound_norm`, `multipoint_dilation_lower_bound_norm_eq_iff`,
  `mercer_2018_bound`.
* `\label{th:2.bassot}`, `\label{eq:2.bassot}`, `\label{th:0.bassot}`, `\label{rem:2.bassot}`:
  `multipoint_dilation_origin_*`.
* `\label{th:2.bassoinf}`, `\label{eq:2.bassoinf}`: `summable_multipoint_dilation_*`,
  `multipoint_dilation_tsum_le`, `multipoint_dilation_origin_tsum_le`.
* Lines 1206–1291 (`\label{eq:2.Ds0}`, `\label{eq:2.basso2}`, and explicit `k = 1, 2, 3` bounds):
  `hypDiffQuotBoundary_zero_eq` through `dilation_lower_bound_deg_three_origin_norm`.

## Formalization notes

* Line 975 of `arXiv:2101.03559` reverses the subscript order on the left-hand side
  (`\beta_{\Delta_{w_1,\ldots,w_k} f}(\sigma)` instead of
  `\beta_{\Delta_{w_k,\ldots,w_1} f}(\sigma)`); the consistent order matching lines 972, 976, 980,
  and 982 is proved in `boundaryDilationVal_iterHypDiffQuot_cons` and
  `boundaryDilationVal_iterHypDiffQuotTuple_succ_castSucc`.
* The missing factor of `2` in the printed formula for `(\Delta_0 f)''(0)` on line 1290 is
  repaired and witnessed in `IteratedQuotientJet.lean`.
-/

public section

namespace Papers.arxiv_2101_03559

open Complex Filter Metric Set Topology
open scoped ComplexConjugate

/-! ### Private Algebraic and Indexing Helpers -/

section Helpers

private lemma mem_map_reverse_finRange {m : ℕ} {w : Fin m → ℂ} (hw : ∀ i, w i ∈ ball (0 : ℂ) 1) :
    ∀ u ∈ (List.finRange m).reverse.map w, u ∈ ball (0 : ℂ) 1 := fun _ hu ↦ by
  rw [List.mem_map] at hu; obtain ⟨i, _, rfl⟩ := hu; exact hw i

private lemma sphere_mul_conj_self {u : ℂ} (hu : u ∈ sphere (0 : ℂ) 1) :
    u * starRingEnd ℂ u = 1 := by
  rw [mul_comm, Complex.conj_mul', mem_sphere_zero_iff_norm.mp hu]; norm_num

private lemma sphere_ne_zero {u : ℂ} (hu : u ∈ sphere (0 : ℂ) 1) : u ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp hu]; norm_num)

private lemma sub_ne_zero_of_sphere_of_ball {σ z : ℂ} (hσ : σ ∈ sphere (0 : ℂ) 1)
    (hz : z ∈ ball (0 : ℂ) 1) : σ - z ≠ 0 := fun h ↦ by
  have h1 := mem_ball_zero_iff.mp hz; have h2 := mem_sphere_zero_iff_norm.mp hσ
  rw [sub_eq_zero.mp h] at h2; linarith

private lemma horocycleRatio_pos {σ z : ℂ} (hσ : σ ∈ sphere (0 : ℂ) 1)
    (hz : z ∈ ball (0 : ℂ) 1) : 0 < ‖σ - z‖ ^ 2 / (1 - ‖z‖ ^ 2) :=
  div_pos (pow_pos (norm_pos_iff.mpr (sub_ne_zero_of_sphere_of_ball hσ hz)) 2)
    (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.mp hz))

private lemma inv_horocycleRatio_pos {σ z : ℂ} (hσ : σ ∈ sphere (0 : ℂ) 1)
    (hz : z ∈ ball (0 : ℂ) 1) : 0 < (1 - ‖z‖ ^ 2) / ‖σ - z‖ ^ 2 :=
  div_pos (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.mp hz))
    (pow_pos (norm_pos_iff.mpr (sub_ne_zero_of_sphere_of_ball hσ hz)) 2)

private lemma Iic_zero_fin (n : ℕ) : Finset.Iic (0 : Fin (n + 1)) = {0} := by
  ext x; simp

private lemma prod_Iic_succ_fin {n : ℕ} (j : Fin n) (F : Fin (n + 1) → ℝ) :
    ∏ h ∈ Finset.Iic j.succ, F h = F 0 * ∏ h ∈ Finset.Iic j, F h.succ := by
  have hset : Finset.Iic j.succ =
      insert 0 ((Finset.Iic j).map ⟨Fin.succ, Fin.succ_injective _⟩) := by
    ext x; cases x using Fin.cases with
    | zero => simp
    | succ y => simp [Fin.succ_le_succ_iff]
  rw [hset, Finset.prod_insert (by simp), Finset.prod_map]; rfl

private lemma prod_Iic_one_fin2 (F : Fin 2 → ℝ) :
    ∏ h ∈ Finset.Iic (1 : Fin 2), F h = F 0 * F 1 := by
  rw [show (1 : Fin 2) = Fin.succ 0 from rfl, prod_Iic_succ_fin, Iic_zero_fin,
    Finset.prod_singleton]

private lemma prod_Iic_castSucc_fin {n : ℕ} (j : Fin n) (F : Fin (n + 1) → ℝ) :
    ∏ h ∈ Finset.Iic j.castSucc, F h = ∏ h ∈ Finset.Iic j, F h.castSucc := by
  have hset : Finset.Iic j.castSucc =
      (Finset.Iic j).map ⟨Fin.castSucc, Fin.castSucc_injective _⟩ := by
    ext x; simp only [Finset.mem_Iic, Finset.mem_map, Function.Embedding.coeFn_mk]
    exact ⟨fun hx ↦ ⟨⟨x.1, lt_of_le_of_lt (show x.1 ≤ j.1 from hx) j.2⟩, hx, by ext; rfl⟩,
      fun ⟨_, hy, h⟩ ↦ h ▸ hy⟩
  rw [hset, Finset.prod_map]; rfl

private lemma prod_Iic_fin_eq_prod_range {k : ℕ} (j : Fin (k + 1)) (F : ℕ → ℝ) :
    ∏ h ∈ Finset.Iic j, F h.1 = ∏ h ∈ Finset.range (j.1 + 1), F h := by
  refine Finset.prod_bij (fun h _ ↦ h.1) ?_ ?_ ?_ fun _ _ ↦ rfl
  · intro h hh
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Fin.le_iff_val_le_val.mp (Finset.mem_Iic.mp hh)))
  · intro _ _ _ _ hEq; exact Fin.ext hEq
  · intro m hm
    have hm_le : m ≤ j.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    exact ⟨⟨m, lt_of_le_of_lt hm_le j.2⟩, Finset.mem_Iic.mpr hm_le, rfl⟩

private noncomputable abbrev sharpSum {k : ℕ} (f : ℂ → ℂ) (σ : ℂ) (w : Fin (k + 1) → ℂ) : ℝ :=
  ∑ j : Fin (k + 1), ((1 - ‖w j‖ ^ 2) / ‖σ - w j‖ ^ 2) *
    ∏ h ∈ Finset.Iic j,
      ‖nontangentialVal (iterHypDiffQuotTuple f (fun i : Fin h.1 ↦ w ⟨i.1, i.2.trans h.2⟩)) σ -
          iterHypDiffQuotTuple f (fun i : Fin h.1 ↦ w ⟨i.1, i.2.trans h.2⟩) (w h)‖ ^ 2 /
        (1 - ‖iterHypDiffQuotTuple f (fun i : Fin h.1 ↦ w ⟨i.1, i.2.trans h.2⟩) (w h)‖ ^ 2)

private noncomputable abbrev normSum {k : ℕ} (f : ℂ → ℂ) (σ : ℂ) (w : Fin (k + 1) → ℂ) : ℝ :=
  ∑ j : Fin (k + 1), ((1 - ‖w j‖ ^ 2) / ‖σ - w j‖ ^ 2) *
    ∏ h ∈ Finset.Iic j,
      (1 - ‖iterHypDiffQuotTuple f (fun i : Fin h.1 ↦ w ⟨i.1, i.2.trans h.2⟩) (w h)‖) /
        (1 + ‖iterHypDiffQuotTuple f (fun i : Fin h.1 ↦ w ⟨i.1, i.2.trans h.2⟩) (w h)‖)

private noncomputable abbrev sharpSeq (f : ℂ → ℂ) (σ : ℂ) (w : ℕ → ℂ) (j : ℕ) : ℝ :=
  ((1 - ‖w j‖ ^ 2) / ‖σ - w j‖ ^ 2) *
    ∏ h ∈ Finset.range (j + 1),
      ‖nontangentialVal (iterHypDiffQuotTuple f (fun i : Fin h ↦ w i)) σ -
          iterHypDiffQuotTuple f (fun i : Fin h ↦ w i) (w h)‖ ^ 2 /
        (1 - ‖iterHypDiffQuotTuple f (fun i : Fin h ↦ w i) (w h)‖ ^ 2)

private noncomputable abbrev normSeq (f : ℂ → ℂ) (σ : ℂ) (w : ℕ → ℂ) (j : ℕ) : ℝ :=
  ((1 - ‖w j‖ ^ 2) / ‖σ - w j‖ ^ 2) *
    ∏ h ∈ Finset.range (j + 1),
      (1 - ‖iterHypDiffQuotTuple f (fun i : Fin h ↦ w i) (w h)‖) /
        (1 + ‖iterHypDiffQuotTuple f (fun i : Fin h ↦ w i) (w h)‖)

end Helpers

/-! ### Section 1: Recursive Boundary Limits and Dilations of Iterated Quotients -/

section Shared
variable {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
  (hmaps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
include hf hmaps

/-- Finiteness of the boundary dilation coefficient is preserved under iterated hyperbolic
difference quotients `iterHypDiffQuot f ws` when `f` has no Blaschke degree `≤ k` and
`ws.length ≤ k`. -/
theorem boundaryDilation_iterHypDiffQuot_lt_top {k : ℕ}
    (hnotB : ∀ d ≤ k, ¬ IsBlaschkeOfDegree f d) {σ : ℂ} (hσ : σ ∈ sphere (0 : ℂ) 1)
    (hβ : boundaryDilation f σ < ⊤) {ws : List ℂ} (hws : ∀ w ∈ ws, w ∈ ball (0 : ℂ) 1)
    (hlen : ws.length ≤ k) : boundaryDilation (iterHypDiffQuot f ws) σ < ⊤ := by
  induction ws with
  | nil => simpa using hβ
  | cons w ws ih =>
    have hw : w ∈ ball (0 : ℂ) 1 := hws w (by simp)
    have hws' : ∀ u ∈ ws, u ∈ ball (0 : ℂ) 1 := fun u hu ↦ hws u (by simp [hu])
    have hlt : ws.length < k := by simp only [List.length_cons] at hlen; omega
    rw [iterHypDiffQuot_cons]
    exact (forall_boundaryDilation_hypDiffQuot_lt_top_iff
      (differentiableOn_iterHypDiffQuot hf hmaps hnotB hws' hlt.le)
      (mapsTo_iterHypDiffQuot_ball hf hmaps hnotB hws' hlt.le)
      (not_isDiscAut_iterHypDiffQuot hf hmaps hnotB hws' hlt) hσ).mpr (ih hws' hlt.le) w hw

/-- Tuple-indexed finiteness of the boundary dilation coefficient for
`iterHypDiffQuotTuple f w`. -/
theorem boundaryDilation_iterHypDiffQuotTuple_lt_top {k m : ℕ}
    (hnotB : ∀ d ≤ k, ¬ IsBlaschkeOfDegree f d) {σ : ℂ} (hσ : σ ∈ sphere (0 : ℂ) 1)
    (hβ : boundaryDilation f σ < ⊤) {w : Fin m → ℂ} (hw : ∀ i, w i ∈ ball (0 : ℂ) 1)
    (hm : m ≤ k) : boundaryDilation (iterHypDiffQuotTuple f w) σ < ⊤ := by
  rw [iterHypDiffQuotTuple_def]
  exact boundaryDilation_iterHypDiffQuot_lt_top hf hmaps hnotB hσ hβ
    (mem_map_reverse_finRange hw) (by simpa using hm)

/-- Every iterated hyperbolic difference quotient `iterHypDiffQuot f ws` (`ws.length ≤ k`) admits
a unimodular nontangential limit `nontangentialVal (iterHypDiffQuot f ws) σ` at `σ`. -/
theorem hasNontangentialLimit_iterHypDiffQuot {k : ℕ}
    (hnotB : ∀ d ≤ k, ¬ IsBlaschkeOfDegree f d) {σ : ℂ} (hσ : σ ∈ sphere (0 : ℂ) 1)
    (hβ : boundaryDilation f σ < ⊤) {ws : List ℂ} (hws : ∀ w ∈ ws, w ∈ ball (0 : ℂ) 1)
    (hlen : ws.length ≤ k) :
    nontangentialVal (iterHypDiffQuot f ws) σ ∈ sphere (0 : ℂ) 1 ∧
      Complex.HasNontangentialLimit (iterHypDiffQuot f ws) σ
        (nontangentialVal (iterHypDiffQuot f ws) σ) := by
  have h := hasNontangentialLimit_nontangentialVal
    (differentiableOn_iterHypDiffQuot hf hmaps hnotB hws hlen)
    (mapsTo_iterHypDiffQuot_ball hf hmaps hnotB hws hlen) hσ
    (boundaryDilation_iterHypDiffQuot_lt_top hf hmaps hnotB hσ hβ hws hlen)
  exact ⟨h.1, h.2.1⟩

/-- Tuple-indexed unimodular nontangential limit of `iterHypDiffQuotTuple f w` at `σ`. -/
theorem hasNontangentialLimit_iterHypDiffQuotTuple {k m : ℕ}
    (hnotB : ∀ d ≤ k, ¬ IsBlaschkeOfDegree f d) {σ : ℂ} (hσ : σ ∈ sphere (0 : ℂ) 1)
    (hβ : boundaryDilation f σ < ⊤) {w : Fin m → ℂ} (hw : ∀ i, w i ∈ ball (0 : ℂ) 1)
    (hm : m ≤ k) :
    nontangentialVal (iterHypDiffQuotTuple f w) σ ∈ sphere (0 : ℂ) 1 ∧
      Complex.HasNontangentialLimit (iterHypDiffQuotTuple f w) σ
        (nontangentialVal (iterHypDiffQuotTuple f w) σ) := by
  rw [iterHypDiffQuotTuple_def]
  exact hasNontangentialLimit_iterHypDiffQuot hf hmaps hnotB hσ hβ
    (mem_map_reverse_finRange hw) (by simpa using hm)

/-- Recursive boundary dilation formula for `iterHypDiffQuot f (w :: ws)`. -/
theorem boundaryDilationVal_iterHypDiffQuot_cons {k : ℕ}
    (hnotB : ∀ d ≤ k, ¬ IsBlaschkeOfDegree f d) {σ : ℂ} (hσ : σ ∈ sphere (0 : ℂ) 1)
    (hβ : boundaryDilation f σ < ⊤) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) {ws : List ℂ}
    (hws : ∀ u ∈ ws, u ∈ ball (0 : ℂ) 1) (hlen : ws.length < k) :
    boundaryDilationVal (iterHypDiffQuot f (w :: ws)) σ =
      boundaryDilationVal (iterHypDiffQuot f ws) σ *
          ((1 - ‖iterHypDiffQuot f ws w‖ ^ 2) /
            ‖nontangentialVal (iterHypDiffQuot f ws) σ - iterHypDiffQuot f ws w‖ ^ 2) -
        (1 - ‖w‖ ^ 2) / ‖σ - w‖ ^ 2 := by
  rw [iterHypDiffQuot_cons,
    boundaryDilationVal_hypDiffQuot_eq
      (differentiableOn_iterHypDiffQuot hf hmaps hnotB hws hlen.le)
      (mapsTo_iterHypDiffQuot_ball hf hmaps hnotB hws hlen.le)
      (not_isDiscAut_iterHypDiffQuot hf hmaps hnotB hws hlen) hσ
      (boundaryDilation_iterHypDiffQuot_lt_top hf hmaps hnotB hσ hβ hws hlen.le) hw,
    hypBoundaryDilationVal_def]

/-- Tuple-indexed recursive boundary dilation formula peeling the last basepoint `w (Fin.last m)`.
-/
theorem boundaryDilationVal_iterHypDiffQuotTuple_succ_castSucc {k m : ℕ}
    (hnotB : ∀ d ≤ k, ¬ IsBlaschkeOfDegree f d) {σ : ℂ} (hσ : σ ∈ sphere (0 : ℂ) 1)
    (hβ : boundaryDilation f σ < ⊤) {w : Fin (m + 1) → ℂ} (hw : ∀ i, w i ∈ ball (0 : ℂ) 1)
    (hm : m + 1 ≤ k) :
    boundaryDilationVal (iterHypDiffQuotTuple f w) σ =
      boundaryDilationVal (iterHypDiffQuotTuple f (w ∘ Fin.castSucc)) σ *
          ((1 - ‖iterHypDiffQuotTuple f (w ∘ Fin.castSucc) (w (Fin.last m))‖ ^ 2) /
            ‖nontangentialVal (iterHypDiffQuotTuple f (w ∘ Fin.castSucc)) σ -
              iterHypDiffQuotTuple f (w ∘ Fin.castSucc) (w (Fin.last m))‖ ^ 2) -
        (1 - ‖w (Fin.last m)‖ ^ 2) / ‖σ - w (Fin.last m)‖ ^ 2 := by
  have heq : iterHypDiffQuotTuple f w =
      fun z ↦ hypDiffQuot (iterHypDiffQuotTuple f (w ∘ Fin.castSucc)) z (w (Fin.last m)) :=
    funext (iterHypDiffQuotTuple_succ_castSucc f w)
  have hm_lt : m < k := by omega
  have hw_cast : ∀ i : Fin m, (w ∘ Fin.castSucc) i ∈ ball (0 : ℂ) 1 := fun i ↦ hw i.castSucc
  rw [heq,
    boundaryDilationVal_hypDiffQuot_eq
      (differentiableOn_iterHypDiffQuotTuple hf hmaps hnotB hw_cast hm_lt.le)
      (mapsTo_iterHypDiffQuotTuple_ball hf hmaps hnotB hw_cast hm_lt.le)
      (not_isDiscAut_iterHypDiffQuotTuple hf hmaps hnotB hw_cast hm_lt) hσ
      (boundaryDilation_iterHypDiffQuotTuple_lt_top hf hmaps hnotB hσ hβ hw_cast hm_lt.le)
      (hw (Fin.last m)),
    hypBoundaryDilationVal_def]

/-- Recursive nontangential boundary value formula for `iterHypDiffQuot f (w :: ws)`. -/
theorem nontangentialVal_iterHypDiffQuot_cons {k : ℕ}
    (hnotB : ∀ d ≤ k, ¬ IsBlaschkeOfDegree f d) {σ : ℂ} (hσ : σ ∈ sphere (0 : ℂ) 1)
    (hβ : boundaryDilation f σ < ⊤) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) {ws : List ℂ}
    (hws : ∀ u ∈ ws, u ∈ ball (0 : ℂ) 1) (hlen : ws.length ≤ k) :
    nontangentialVal (iterHypDiffQuot f (w :: ws)) σ =
      starRingEnd ℂ (nontangentialVal (iterHypDiffQuot f ws) σ) * σ *
          ((nontangentialVal (iterHypDiffQuot f ws) σ - iterHypDiffQuot f ws w) /
            (starRingEnd ℂ (nontangentialVal (iterHypDiffQuot f ws) σ) -
              starRingEnd ℂ (iterHypDiffQuot f ws w))) *
        ((starRingEnd ℂ σ - starRingEnd ℂ w) / (σ - w)) := by
  obtain ⟨hτ, hlim⟩ := hasNontangentialLimit_iterHypDiffQuot hf hmaps hnotB hσ hβ hws hlen
  have hgw := mapsTo_iterHypDiffQuot_ball hf hmaps hnotB hws hlen hw
  rw [iterHypDiffQuot_cons, ← hypDiffQuotBoundary_def,
    hypDiffQuotBoundary_eq_conj hσ hw hgw hτ hlim]

/-- Tuple-indexed recursive nontangential boundary value formula peeling the last basepoint
`w (Fin.last m)`. -/
theorem nontangentialVal_iterHypDiffQuotTuple_succ_castSucc {k m : ℕ}
    (hnotB : ∀ d ≤ k, ¬ IsBlaschkeOfDegree f d) {σ : ℂ} (hσ : σ ∈ sphere (0 : ℂ) 1)
    (hβ : boundaryDilation f σ < ⊤) {w : Fin (m + 1) → ℂ} (hw : ∀ i, w i ∈ ball (0 : ℂ) 1)
    (hm : m ≤ k) :
    nontangentialVal (iterHypDiffQuotTuple f w) σ =
      starRingEnd ℂ (nontangentialVal (iterHypDiffQuotTuple f (w ∘ Fin.castSucc)) σ) * σ *
          ((nontangentialVal (iterHypDiffQuotTuple f (w ∘ Fin.castSucc)) σ -
              iterHypDiffQuotTuple f (w ∘ Fin.castSucc) (w (Fin.last m))) /
            (starRingEnd ℂ (nontangentialVal (iterHypDiffQuotTuple f (w ∘ Fin.castSucc)) σ) -
              starRingEnd ℂ (iterHypDiffQuotTuple f (w ∘ Fin.castSucc) (w (Fin.last m))))) *
        ((starRingEnd ℂ σ - starRingEnd ℂ (w (Fin.last m))) / (σ - w (Fin.last m))) := by
  have heq : iterHypDiffQuotTuple f w =
      fun z ↦ hypDiffQuot (iterHypDiffQuotTuple f (w ∘ Fin.castSucc)) z (w (Fin.last m)) :=
    funext (iterHypDiffQuotTuple_succ_castSucc f w)
  have hw_cast : ∀ i : Fin m, (w ∘ Fin.castSucc) i ∈ ball (0 : ℂ) 1 := fun i ↦ hw i.castSucc
  obtain ⟨hτ, hlim⟩ := hasNontangentialLimit_iterHypDiffQuotTuple hf hmaps hnotB hσ hβ hw_cast hm
  have hgw := mapsTo_iterHypDiffQuotTuple_ball hf hmaps hnotB hw_cast hm (hw (Fin.last m))
  rw [heq, ← hypDiffQuotBoundary_def,
    hypDiffQuotBoundary_eq_conj hσ (hw (Fin.last m)) hgw hτ hlim]

/-! ### Section 2: Multipoint Julia Lemma -/

private lemma multipoint_julia_eq_of_isBlaschkeOfDegree {k : ℕ}
    (hnotB : ∀ d ≤ k, ¬ IsBlaschkeOfDegree f d) (hfB : IsBlaschkeOfDegree f (k + 1))
    {σ : ℂ} (hσ : σ ∈ sphere (0 : ℂ) 1) {w : Fin k → ℂ} (hw : ∀ i, w i ∈ ball (0 : ℂ) 1)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖nontangentialVal (iterHypDiffQuotTuple f w) σ - iterHypDiffQuotTuple f w z‖ ^ 2 /
        (1 - ‖iterHypDiffQuotTuple f w z‖ ^ 2) =
      boundaryDilationVal (iterHypDiffQuotTuple f w) σ * (‖σ - z‖ ^ 2 / (1 - ‖z‖ ^ 2)) := by
  have hB1 : IsBlaschkeOfDegree (iterHypDiffQuotTuple f w) 1 := by
    rw [isBlaschkeOfDegree_iterHypDiffQuotTuple_iff hf hmaps hnotB hw le_rfl 1]
    simpa [add_comm] using hfB
  rw [isBlaschkeOfDegree_one_iff_isDiscAut] at hB1
  exact julia_eq_forall_of_bijOn hB1.differentiableOn (isDiscAut_iff.mp hB1).2 hσ z hz

/-- **Multipoint Julia lemma** (Abate, Theorem 4.2 / Theorem 1.5): given `1 ≤ k`, a holomorphic
self-map `f` of `Metric.ball (0 : ℂ) 1` not of Blaschke degree `≤ k`, and `σ ∈ sphere 0 1` with
`boundaryDilation f σ < ⊤`, the `k`-th iterated hyperbolic difference quotient satisfies Julia's
horocyclic inequality for all `z` and `w : Fin k → ℂ` in `Metric.ball (0 : ℂ) 1`. -/
theorem multipoint_julia {k : ℕ} (hk : 1 ≤ k) (hnotB : ∀ d ≤ k, ¬ IsBlaschkeOfDegree f d)
    {σ : ℂ} (hσ : σ ∈ sphere (0 : ℂ) 1) (hβ : boundaryDilation f σ < ⊤)
    {w : Fin k → ℂ} (hw : ∀ i, w i ∈ ball (0 : ℂ) 1) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖nontangentialVal (iterHypDiffQuotTuple f w) σ - iterHypDiffQuotTuple f w z‖ ^ 2 /
        (1 - ‖iterHypDiffQuotTuple f w z‖ ^ 2) ≤
      boundaryDilationVal (iterHypDiffQuotTuple f w) σ * (‖σ - z‖ ^ 2 / (1 - ‖z‖ ^ 2)) := by
  cases k with
  | zero => exact absurd hk (by norm_num)
  | succ _ =>
    exact julia_ineq_nontangentialVal
      (differentiableOn_iterHypDiffQuotTuple hf hmaps hnotB hw le_rfl)
      (mapsTo_iterHypDiffQuotTuple_ball hf hmaps hnotB hw le_rfl) hσ
      (boundaryDilation_iterHypDiffQuotTuple_lt_top hf hmaps hnotB hσ hβ hw le_rfl) z hz

/-- **Multipoint Julia rigidity (existential form)**: equality holds in the multipoint Julia lemma
at some `z₀` and `w : Fin k → ℂ` in `Metric.ball (0 : ℂ) 1` iff `IsBlaschkeOfDegree f (k + 1)`. -/
theorem multipoint_julia_eq_exists_iff {k : ℕ} (hk : 1 ≤ k)
    (hnotB : ∀ d ≤ k, ¬ IsBlaschkeOfDegree f d) {σ : ℂ} (hσ : σ ∈ sphere (0 : ℂ) 1)
    (hβ : boundaryDilation f σ < ⊤) :
    (∃ z₀ ∈ ball (0 : ℂ) 1, ∃ w : Fin k → ℂ, (∀ i, w i ∈ ball (0 : ℂ) 1) ∧
        ‖nontangentialVal (iterHypDiffQuotTuple f w) σ - iterHypDiffQuotTuple f w z₀‖ ^ 2 /
            (1 - ‖iterHypDiffQuotTuple f w z₀‖ ^ 2) =
          boundaryDilationVal (iterHypDiffQuotTuple f w) σ *
            (‖σ - z₀‖ ^ 2 / (1 - ‖z₀‖ ^ 2))) ↔
      IsBlaschkeOfDegree f (k + 1) := by
  cases k with
  | zero => exact absurd hk (by norm_num)
  | succ _ =>
    refine ⟨?_, fun hfB ↦ ⟨0, mem_ball_self one_pos, fun _ ↦ 0, fun _ ↦ mem_ball_self one_pos,
      multipoint_julia_eq_of_isBlaschkeOfDegree hf hmaps hnotB hfB hσ
        (fun _ ↦ mem_ball_self one_pos) (mem_ball_self one_pos)⟩⟩
    rintro ⟨z₀, hz₀, w, hw, heq⟩
    have hg_diff := differentiableOn_iterHypDiffQuotTuple hf hmaps hnotB hw le_rfl
    have hg_maps := mapsTo_iterHypDiffQuotTuple_ball hf hmaps hnotB hw le_rfl
    have hg_fin := boundaryDilation_iterHypDiffQuotTuple_lt_top hf hmaps hnotB hσ hβ hw le_rfl
    have hbij := (julia_eq_iff_bijOn hg_diff hg_maps hσ hg_fin).mp
      ((julia_eq_at_one_iff_forall hg_diff hg_maps hσ hg_fin).mp ⟨z₀, hz₀, heq⟩)
    have hB1 : IsBlaschkeOfDegree (iterHypDiffQuotTuple f w) 1 :=
      isBlaschkeOfDegree_one_iff_isDiscAut.mpr (isDiscAut_iff.mpr ⟨hg_diff, hbij⟩)
    rw [isBlaschkeOfDegree_iterHypDiffQuotTuple_iff hf hmaps hnotB hw le_rfl 1] at hB1
    simpa [add_comm] using hB1

/-- **Multipoint Julia rigidity (universal form)**: equality holds in the multipoint Julia lemma
for all `z` and `w : Fin k → ℂ` in `Metric.ball (0 : ℂ) 1` iff `IsBlaschkeOfDegree f (k + 1)`. -/
theorem multipoint_julia_eq_forall_iff {k : ℕ} (hk : 1 ≤ k)
    (hnotB : ∀ d ≤ k, ¬ IsBlaschkeOfDegree f d) {σ : ℂ} (hσ : σ ∈ sphere (0 : ℂ) 1)
    (hβ : boundaryDilation f σ < ⊤) :
    (∀ z ∈ ball (0 : ℂ) 1, ∀ w : Fin k → ℂ, (∀ i, w i ∈ ball (0 : ℂ) 1) →
        ‖nontangentialVal (iterHypDiffQuotTuple f w) σ - iterHypDiffQuotTuple f w z‖ ^ 2 /
            (1 - ‖iterHypDiffQuotTuple f w z‖ ^ 2) =
          boundaryDilationVal (iterHypDiffQuotTuple f w) σ *
            (‖σ - z‖ ^ 2 / (1 - ‖z‖ ^ 2))) ↔
      IsBlaschkeOfDegree f (k + 1) := by
  cases k with
  | zero => exact absurd hk (by norm_num)
  | succ m =>
    exact ⟨fun hall ↦ (multipoint_julia_eq_exists_iff hf hmaps (Nat.succ_pos m) hnotB hσ hβ).mp
        ⟨0, mem_ball_self one_pos, fun _ ↦ 0, fun _ ↦ mem_ball_self one_pos,
          hall 0 (mem_ball_self one_pos) (fun _ ↦ 0) (fun _ ↦ mem_ball_self one_pos)⟩,
      fun hfB _ hz _ hw ↦ multipoint_julia_eq_of_isBlaschkeOfDegree hf hmaps hnotB hfB hσ hw hz⟩

/-- Pointwise equality in the multipoint Julia lemma is equivalent to universal equality. -/
theorem multipoint_julia_eq_exists_iff_forall {k : ℕ} (hk : 1 ≤ k)
    (hnotB : ∀ d ≤ k, ¬ IsBlaschkeOfDegree f d) {σ : ℂ} (hσ : σ ∈ sphere (0 : ℂ) 1)
    (hβ : boundaryDilation f σ < ⊤) :
    (∃ z₀ ∈ ball (0 : ℂ) 1, ∃ w : Fin k → ℂ, (∀ i, w i ∈ ball (0 : ℂ) 1) ∧
        ‖nontangentialVal (iterHypDiffQuotTuple f w) σ - iterHypDiffQuotTuple f w z₀‖ ^ 2 /
            (1 - ‖iterHypDiffQuotTuple f w z₀‖ ^ 2) =
          boundaryDilationVal (iterHypDiffQuotTuple f w) σ *
            (‖σ - z₀‖ ^ 2 / (1 - ‖z₀‖ ^ 2))) ↔
      (∀ z ∈ ball (0 : ℂ) 1, ∀ w : Fin k → ℂ, (∀ i, w i ∈ ball (0 : ℂ) 1) →
        ‖nontangentialVal (iterHypDiffQuotTuple f w) σ - iterHypDiffQuotTuple f w z‖ ^ 2 /
            (1 - ‖iterHypDiffQuotTuple f w z‖ ^ 2) =
          boundaryDilationVal (iterHypDiffQuotTuple f w) σ *
            (‖σ - z‖ ^ 2 / (1 - ‖z‖ ^ 2))) :=
  (multipoint_julia_eq_exists_iff hf hmaps hk hnotB hσ hβ).trans
    (multipoint_julia_eq_forall_iff hf hmaps hk hnotB hσ hβ).symm

end Shared

/-! ### Section 3: Multipoint Lower Bounds on Boundary Dilation -/

section MultipointDilationBound

private lemma multipoint_dilation_lower_bound_and_eq_iff :
    ∀ (k : ℕ) {f : ℂ → ℂ}, DifferentiableOn ℂ f (ball (0 : ℂ) 1) →
      MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) → (∀ d ≤ k, ¬ IsBlaschkeOfDegree f d) →
      ∀ {σ : ℂ}, σ ∈ sphere (0 : ℂ) 1 → boundaryDilation f σ < ⊤ →
      ∀ {w : Fin (k + 1) → ℂ}, (∀ i, w i ∈ ball (0 : ℂ) 1) →
        sharpSum f σ w ≤ boundaryDilationVal f σ ∧
          (sharpSum f σ w = boundaryDilationVal f σ ↔ IsBlaschkeOfDegree f (k + 1))
  | 0, f, hf, hmaps, _, σ, hσ, hβ, w, hw => by
    have h0 := hw 0
    have hsum_eq : sharpSum f σ w = ((1 - ‖w 0‖ ^ 2) / ‖σ - w 0‖ ^ 2) *
        (‖nontangentialVal f σ - f (w 0)‖ ^ 2 / (1 - ‖f (w 0)‖ ^ 2)) := by
      simp [sharpSum]
    have h1 := (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.mp h0)).ne'
    have h2 := norm_ne_zero_iff.mpr (sub_ne_zero_of_sphere_of_ball hσ h0)
    have hcancel : ∀ x : ℝ,
        ((1 - ‖w 0‖ ^ 2) / ‖σ - w 0‖ ^ 2) * (x * (‖σ - w 0‖ ^ 2 / (1 - ‖w 0‖ ^ 2))) = x :=
      fun _ ↦ by field_simp [h1, h2]
    rw [hsum_eq]
    refine ⟨?_, ?_⟩
    · have hmul := mul_le_mul_of_nonneg_left
        (julia_ineq_nontangentialVal hf hmaps hσ hβ (w 0) h0) (inv_horocycleRatio_pos hσ h0).le
      rwa [hcancel] at hmul
    · have heq_iff : ((1 - ‖w 0‖ ^ 2) / ‖σ - w 0‖ ^ 2) *
          (‖nontangentialVal f σ - f (w 0)‖ ^ 2 / (1 - ‖f (w 0)‖ ^ 2)) = boundaryDilationVal f σ ↔
          ‖nontangentialVal f σ - f (w 0)‖ ^ 2 / (1 - ‖f (w 0)‖ ^ 2) =
            boundaryDilationVal f σ * (‖σ - w 0‖ ^ 2 / (1 - ‖w 0‖ ^ 2)) :=
        ⟨fun heq ↦ by rw [← heq]; field_simp [h1, h2], fun heq ↦ by rw [heq, hcancel]⟩
      rw [heq_iff, isBlaschkeOfDegree_one_iff_isDiscAut, isDiscAut_iff]
      exact ⟨fun heq ↦ ⟨hf, (julia_eq_iff_bijOn hf hmaps hσ hβ).mp
          ((julia_eq_at_one_iff_forall hf hmaps hσ hβ).mp ⟨w 0, h0, heq⟩)⟩,
        fun ⟨_, hbij⟩ ↦ julia_eq_forall_of_bijOn hf hbij hσ (w 0) h0⟩
  | k + 1, f, hf, hmaps, hnotB, σ, hσ, hβ, w, hw => by
    have hnotAut : ¬ IsDiscAut f := by
      rw [← isBlaschkeOfDegree_one_iff_isDiscAut]; exact hnotB 1 (by omega)
    let g : ℂ → ℂ := fun z ↦ hypDiffQuot f z (w 0)
    have hg_diff := differentiableOn_hypDiffQuot hf hmaps (hw 0)
    have hg_maps := mapsTo_hypDiffQuot_ball hf hmaps hnotAut (hw 0)
    have hg_notB : ∀ d ≤ k, ¬ IsBlaschkeOfDegree g d := by
      have hmem : ∀ u ∈ ([w 0] : List ℂ), u ∈ ball (0 : ℂ) 1 := fun u hu ↦ by
        simp only [List.mem_singleton] at hu; exact hu ▸ hw 0
      simpa [g, iterHypDiffQuot_singleton] using
        not_isBlaschkeOfDegree_iterHypDiffQuot hf hmaps hnotB hmem (by simp)
    have hg_fin : boundaryDilation g σ < ⊤ :=
      (forall_boundaryDilation_hypDiffQuot_lt_top_iff hf hmaps hnotAut hσ).mpr hβ (w 0) (hw 0)
    obtain ⟨ih_le, ih_eq⟩ := multipoint_dilation_lower_bound_and_eq_iff k hg_diff hg_maps hg_notB
      hσ hg_fin (w := Fin.tail w) (fun i ↦ hw i.succ)
    obtain ⟨hτ, _, _⟩ := hasNontangentialLimit_nontangentialVal hf hmaps hσ hβ
    set C : ℝ := ‖nontangentialVal f σ - f (w 0)‖ ^ 2 / (1 - ‖f (w 0)‖ ^ 2)
    have hC_pos : 0 < C := horocycleRatio_pos hτ (hmaps (hw 0))
    have hβ_eq : boundaryDilationVal f σ =
        C * ((1 - ‖w 0‖ ^ 2) / ‖σ - w 0‖ ^ 2 + boundaryDilationVal g σ) := by
      have hg_val := boundaryDilationVal_hypDiffQuot_eq hf hmaps hnotAut hσ hβ (hw 0)
      rw [hypBoundaryDilationVal_def] at hg_val
      have h1fw := (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one
        (mem_ball_zero_iff.mp (hmaps (hw 0)))).ne'
      have hτfw := norm_ne_zero_iff.mpr (sub_ne_zero_of_sphere_of_ball hτ (hmaps (hw 0)))
      change boundaryDilationVal g σ = _ at hg_val
      rw [hg_val]; dsimp only [C]; field_simp [h1fw, hτfw]; ring
    have hstep : ∀ h : Fin (k + 1),
        iterHypDiffQuotTuple f (fun i : Fin h.succ.1 ↦ w ⟨i.1, i.2.trans h.succ.2⟩) =
          iterHypDiffQuotTuple g (fun i : Fin h.1 ↦ Fin.tail w ⟨i.1, i.2.trans h.2⟩) := fun h ↦ by
      rw [iterHypDiffQuotTuple_succ_tail]; rfl
    have hsum_split : sharpSum f σ w =
        C * ((1 - ‖w 0‖ ^ 2) / ‖σ - w 0‖ ^ 2 + sharpSum g σ (Fin.tail w)) := by
      rw [sharpSum, Fin.sum_univ_succ]
      have h0_term : ((1 - ‖w 0‖ ^ 2) / ‖σ - w 0‖ ^ 2) *
          ∏ h ∈ Finset.Iic (0 : Fin (k + 2)),
            ‖nontangentialVal
                (iterHypDiffQuotTuple f (fun i : Fin h.1 ↦ w ⟨i.1, i.2.trans h.2⟩)) σ -
              iterHypDiffQuotTuple f (fun i : Fin h.1 ↦ w ⟨i.1, i.2.trans h.2⟩) (w h)‖ ^ 2 /
            (1 - ‖iterHypDiffQuotTuple f
              (fun i : Fin h.1 ↦ w ⟨i.1, i.2.trans h.2⟩) (w h)‖ ^ 2) =
          C * ((1 - ‖w 0‖ ^ 2) / ‖σ - w 0‖ ^ 2) := by
        simp [C, mul_comm]
      have htail_sum :
          ∑ j : Fin (k + 1), ((1 - ‖w j.succ‖ ^ 2) / ‖σ - w j.succ‖ ^ 2) *
            ∏ h ∈ Finset.Iic j.succ,
              ‖nontangentialVal
                  (iterHypDiffQuotTuple f (fun i : Fin h.1 ↦ w ⟨i.1, i.2.trans h.2⟩)) σ -
                iterHypDiffQuotTuple f (fun i : Fin h.1 ↦ w ⟨i.1, i.2.trans h.2⟩) (w h)‖ ^ 2 /
              (1 - ‖iterHypDiffQuotTuple f
                (fun i : Fin h.1 ↦ w ⟨i.1, i.2.trans h.2⟩) (w h)‖ ^ 2) =
          C * sharpSum g σ (Fin.tail w) := by
        rw [sharpSum, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [prod_Iic_succ_fin]
        have hF0 :
            ‖nontangentialVal (iterHypDiffQuotTuple f (fun i : Fin (0 : Fin (k + 2)).1 ↦
                w ⟨i.1, i.2.trans (0 : Fin (k + 2)).2⟩)) σ -
              iterHypDiffQuotTuple f (fun i : Fin (0 : Fin (k + 2)).1 ↦
                w ⟨i.1, i.2.trans (0 : Fin (k + 2)).2⟩) (w 0)‖ ^ 2 /
            (1 - ‖iterHypDiffQuotTuple f (fun i : Fin (0 : Fin (k + 2)).1 ↦
              w ⟨i.1, i.2.trans (0 : Fin (k + 2)).2⟩) (w 0)‖ ^ 2) = C := by simp [C]
        rw [hF0]
        have hprod_eq :
            ∏ h ∈ Finset.Iic j,
              ‖nontangentialVal (iterHypDiffQuotTuple f (fun i : Fin h.succ.1 ↦
                  w ⟨i.1, i.2.trans h.succ.2⟩)) σ -
                iterHypDiffQuotTuple f (fun i : Fin h.succ.1 ↦
                  w ⟨i.1, i.2.trans h.succ.2⟩) (w h.succ)‖ ^ 2 /
              (1 - ‖iterHypDiffQuotTuple f (fun i : Fin h.succ.1 ↦
                w ⟨i.1, i.2.trans h.succ.2⟩) (w h.succ)‖ ^ 2) =
            ∏ h ∈ Finset.Iic j,
              ‖nontangentialVal (iterHypDiffQuotTuple g (fun i : Fin h.1 ↦
                  Fin.tail w ⟨i.1, i.2.trans h.2⟩)) σ -
                iterHypDiffQuotTuple g (fun i : Fin h.1 ↦
                  Fin.tail w ⟨i.1, i.2.trans h.2⟩) (Fin.tail w h)‖ ^ 2 /
              (1 - ‖iterHypDiffQuotTuple g (fun i : Fin h.1 ↦
                Fin.tail w ⟨i.1, i.2.trans h.2⟩) (Fin.tail w h)‖ ^ 2) :=
          Finset.prod_congr rfl fun h _ ↦ by rw [hstep h]; rfl
        rw [hprod_eq]; change ((1 - ‖Fin.tail w j‖ ^ 2) / ‖σ - Fin.tail w j‖ ^ 2) * (C * _) = _
        ring
      rw [h0_term, htail_sum]; ring
    rw [hsum_split, hβ_eq]
    refine ⟨mul_le_mul_of_nonneg_left (add_le_add le_rfl ih_le) hC_pos.le, ?_⟩
    rw [mul_right_inj' hC_pos.ne', add_right_inj, ih_eq]
    exact ⟨fun hgB ↦ (isBlaschkeOfDegree_iff_exists_hypDiffQuot hf hmaps (by omega : 1 ≤ k + 2)).mpr
        ⟨w 0, hw 0, by simpa [g] using hgB⟩,
      fun hfB ↦ (isBlaschkeOfDegree_iff_forall_hypDiffQuot hf hmaps (by omega : 1 ≤ k + 2)).mp
        hfB (w 0) (hw 0)⟩

section SharedDilation
variable {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
  (hmaps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
include hf hmaps

/-- **Multipoint boundary dilation lower bound** (Abate, Theorem 4.3 / Theorem 1.6): for `k ≥ 0`,
a holomorphic self-map `f` of `Metric.ball (0 : ℂ) 1` not of Blaschke degree `≤ k`, and
`w : Fin (k + 1) → ℂ` in `Metric.ball (0 : ℂ) 1`, the multipoint horocyclic sum bounds
`boundaryDilationVal f σ` from below. -/
theorem multipoint_dilation_lower_bound {k : ℕ} (hnotB : ∀ d ≤ k, ¬ IsBlaschkeOfDegree f d)
    {σ : ℂ} (hσ : σ ∈ sphere (0 : ℂ) 1) (hβ : boundaryDilation f σ < ⊤)
    {w : Fin (k + 1) → ℂ} (hw : ∀ i, w i ∈ ball (0 : ℂ) 1) :
    ∑ j : Fin (k + 1), ((1 - ‖w j‖ ^ 2) / ‖σ - w j‖ ^ 2) *
        ∏ h ∈ Finset.Iic j,
          ‖nontangentialVal
              (iterHypDiffQuotTuple f (fun i : Fin h.1 ↦ w ⟨i.1, i.2.trans h.2⟩)) σ -
            iterHypDiffQuotTuple f (fun i : Fin h.1 ↦ w ⟨i.1, i.2.trans h.2⟩) (w h)‖ ^ 2 /
          (1 - ‖iterHypDiffQuotTuple f
            (fun i : Fin h.1 ↦ w ⟨i.1, i.2.trans h.2⟩) (w h)‖ ^ 2) ≤
      boundaryDilationVal f σ :=
  (multipoint_dilation_lower_bound_and_eq_iff k hf hmaps hnotB hσ hβ hw).1

/-- Existential equality characterization in `multipoint_dilation_lower_bound`: equality holds
for some `w : Fin (k + 1) → ℂ` in `Metric.ball (0 : ℂ) 1` iff `IsBlaschkeOfDegree f (k + 1)`. -/
theorem multipoint_dilation_lower_bound_eq_exists_iff {k : ℕ}
    (hnotB : ∀ d ≤ k, ¬ IsBlaschkeOfDegree f d) {σ : ℂ} (hσ : σ ∈ sphere (0 : ℂ) 1)
    (hβ : boundaryDilation f σ < ⊤) :
    (∃ w : Fin (k + 1) → ℂ, (∀ i, w i ∈ ball (0 : ℂ) 1) ∧
        ∑ j : Fin (k + 1), ((1 - ‖w j‖ ^ 2) / ‖σ - w j‖ ^ 2) *
            ∏ h ∈ Finset.Iic j,
              ‖nontangentialVal
                  (iterHypDiffQuotTuple f (fun i : Fin h.1 ↦ w ⟨i.1, i.2.trans h.2⟩)) σ -
                iterHypDiffQuotTuple f (fun i : Fin h.1 ↦ w ⟨i.1, i.2.trans h.2⟩) (w h)‖ ^ 2 /
              (1 - ‖iterHypDiffQuotTuple f
                (fun i : Fin h.1 ↦ w ⟨i.1, i.2.trans h.2⟩) (w h)‖ ^ 2) =
          boundaryDilationVal f σ) ↔
      IsBlaschkeOfDegree f (k + 1) :=
  ⟨fun ⟨_, hw, heq⟩ ↦ (multipoint_dilation_lower_bound_and_eq_iff k hf hmaps hnotB hσ hβ hw).2.mp
      heq,
    fun hfB ↦ ⟨fun _ ↦ 0, fun _ ↦ mem_ball_self one_pos,
      (multipoint_dilation_lower_bound_and_eq_iff k hf hmaps hnotB hσ hβ
        (fun _ ↦ mem_ball_self one_pos)).2.mpr hfB⟩⟩

/-- Universal equality characterization in `multipoint_dilation_lower_bound`: equality holds
for all `w : Fin (k + 1) → ℂ` in `Metric.ball (0 : ℂ) 1` iff `IsBlaschkeOfDegree f (k + 1)`. -/
theorem multipoint_dilation_lower_bound_eq_forall_iff {k : ℕ}
    (hnotB : ∀ d ≤ k, ¬ IsBlaschkeOfDegree f d) {σ : ℂ} (hσ : σ ∈ sphere (0 : ℂ) 1)
    (hβ : boundaryDilation f σ < ⊤) :
    (∀ w : Fin (k + 1) → ℂ, (∀ i, w i ∈ ball (0 : ℂ) 1) →
        ∑ j : Fin (k + 1), ((1 - ‖w j‖ ^ 2) / ‖σ - w j‖ ^ 2) *
            ∏ h ∈ Finset.Iic j,
              ‖nontangentialVal
                  (iterHypDiffQuotTuple f (fun i : Fin h.1 ↦ w ⟨i.1, i.2.trans h.2⟩)) σ -
                iterHypDiffQuotTuple f (fun i : Fin h.1 ↦ w ⟨i.1, i.2.trans h.2⟩) (w h)‖ ^ 2 /
              (1 - ‖iterHypDiffQuotTuple f
                (fun i : Fin h.1 ↦ w ⟨i.1, i.2.trans h.2⟩) (w h)‖ ^ 2) =
          boundaryDilationVal f σ) ↔
      IsBlaschkeOfDegree f (k + 1) :=
  ⟨fun hall ↦ (multipoint_dilation_lower_bound_and_eq_iff k hf hmaps hnotB hσ hβ
      (fun _ ↦ mem_ball_self one_pos)).2.mp (hall (fun _ ↦ 0) (fun _ ↦ mem_ball_self one_pos)),
    fun hfB _ hw ↦ (multipoint_dilation_lower_bound_and_eq_iff k hf hmaps hnotB hσ hβ hw).2.mpr hfB⟩

/-- Pointwise equality in `multipoint_dilation_lower_bound` is equivalent to universal equality. -/
theorem multipoint_dilation_lower_bound_eq_exists_iff_forall {k : ℕ}
    (hnotB : ∀ d ≤ k, ¬ IsBlaschkeOfDegree f d) {σ : ℂ} (hσ : σ ∈ sphere (0 : ℂ) 1)
    (hβ : boundaryDilation f σ < ⊤) :
    (∃ w : Fin (k + 1) → ℂ, (∀ i, w i ∈ ball (0 : ℂ) 1) ∧
        ∑ j : Fin (k + 1), ((1 - ‖w j‖ ^ 2) / ‖σ - w j‖ ^ 2) *
            ∏ h ∈ Finset.Iic j,
              ‖nontangentialVal
                  (iterHypDiffQuotTuple f (fun i : Fin h.1 ↦ w ⟨i.1, i.2.trans h.2⟩)) σ -
                iterHypDiffQuotTuple f (fun i : Fin h.1 ↦ w ⟨i.1, i.2.trans h.2⟩) (w h)‖ ^ 2 /
              (1 - ‖iterHypDiffQuotTuple f
                (fun i : Fin h.1 ↦ w ⟨i.1, i.2.trans h.2⟩) (w h)‖ ^ 2) =
          boundaryDilationVal f σ) ↔
      (∀ w : Fin (k + 1) → ℂ, (∀ i, w i ∈ ball (0 : ℂ) 1) →
        ∑ j : Fin (k + 1), ((1 - ‖w j‖ ^ 2) / ‖σ - w j‖ ^ 2) *
            ∏ h ∈ Finset.Iic j,
              ‖nontangentialVal
                  (iterHypDiffQuotTuple f (fun i : Fin h.1 ↦ w ⟨i.1, i.2.trans h.2⟩)) σ -
                iterHypDiffQuotTuple f (fun i : Fin h.1 ↦ w ⟨i.1, i.2.trans h.2⟩) (w h)‖ ^ 2 /
              (1 - ‖iterHypDiffQuotTuple f
                (fun i : Fin h.1 ↦ w ⟨i.1, i.2.trans h.2⟩) (w h)‖ ^ 2) =
          boundaryDilationVal f σ) :=
  (multipoint_dilation_lower_bound_eq_exists_iff hf hmaps hnotB hσ hβ).trans
    (multipoint_dilation_lower_bound_eq_forall_iff hf hmaps hnotB hσ hβ).symm

/-- **Strict monotonicity in `k`** (Abate, Remark 4.4): when `f` has no Blaschke degree
`≤ k + 1`, appending an additional basepoint strictly increases the multipoint lower bound. -/
theorem multipoint_dilation_lower_bound_strictMono {k : ℕ}
    (hnotB : ∀ d ≤ k + 1, ¬ IsBlaschkeOfDegree f d) {σ : ℂ} (hσ : σ ∈ sphere (0 : ℂ) 1)
    (hβ : boundaryDilation f σ < ⊤) {w : Fin (k + 2) → ℂ} (hw : ∀ i, w i ∈ ball (0 : ℂ) 1) :
    ∑ j : Fin (k + 1), ((1 - ‖(w ∘ Fin.castSucc) j‖ ^ 2) / ‖σ - (w ∘ Fin.castSucc) j‖ ^ 2) *
        ∏ h ∈ Finset.Iic j,
          ‖nontangentialVal
              (iterHypDiffQuotTuple f
                (fun i : Fin h.1 ↦ (w ∘ Fin.castSucc) ⟨i.1, i.2.trans h.2⟩)) σ -
            iterHypDiffQuotTuple f
              (fun i : Fin h.1 ↦ (w ∘ Fin.castSucc) ⟨i.1, i.2.trans h.2⟩)
              ((w ∘ Fin.castSucc) h)‖ ^ 2 /
          (1 - ‖iterHypDiffQuotTuple f
            (fun i : Fin h.1 ↦ (w ∘ Fin.castSucc) ⟨i.1, i.2.trans h.2⟩)
            ((w ∘ Fin.castSucc) h)‖ ^ 2) <
      ∑ j : Fin (k + 2), ((1 - ‖w j‖ ^ 2) / ‖σ - w j‖ ^ 2) *
        ∏ h ∈ Finset.Iic j,
          ‖nontangentialVal
              (iterHypDiffQuotTuple f (fun i : Fin h.1 ↦ w ⟨i.1, i.2.trans h.2⟩)) σ -
            iterHypDiffQuotTuple f (fun i : Fin h.1 ↦ w ⟨i.1, i.2.trans h.2⟩) (w h)‖ ^ 2 /
          (1 - ‖iterHypDiffQuotTuple f
            (fun i : Fin h.1 ↦ w ⟨i.1, i.2.trans h.2⟩) (w h)‖ ^ 2) := by
  change sharpSum f σ (w ∘ Fin.castSucc) < sharpSum f σ w
  conv_rhs => rw [sharpSum, Fin.sum_univ_castSucc]
  have hcast :
      ∑ j : Fin (k + 1), ((1 - ‖w j.castSucc‖ ^ 2) / ‖σ - w j.castSucc‖ ^ 2) *
        ∏ h ∈ Finset.Iic j.castSucc,
          ‖nontangentialVal (iterHypDiffQuotTuple f (fun i : Fin h.1 ↦ w ⟨i.1, i.2.trans h.2⟩)) σ -
              iterHypDiffQuotTuple f (fun i : Fin h.1 ↦ w ⟨i.1, i.2.trans h.2⟩) (w h)‖ ^ 2 /
            (1 - ‖iterHypDiffQuotTuple f (fun i : Fin h.1 ↦ w ⟨i.1, i.2.trans h.2⟩) (w h)‖ ^ 2) =
        sharpSum f σ (w ∘ Fin.castSucc) :=
    Finset.sum_congr rfl fun j _ ↦ by rw [prod_Iic_castSucc_fin]; rfl
  rw [hcast, lt_add_iff_pos_right]
  refine mul_pos (inv_horocycleRatio_pos hσ (hw (Fin.last (k + 1)))) (Finset.prod_pos fun h _ ↦ ?_)
  have hh_le : h.1 ≤ k + 1 := Nat.lt_succ_iff.mp h.2
  have hpref : ∀ i : Fin h.1, w ⟨i.1, i.2.trans h.2⟩ ∈ ball (0 : ℂ) 1 := fun i ↦ hw _
  obtain ⟨hτh, _⟩ := hasNontangentialLimit_iterHypDiffQuotTuple hf hmaps hnotB hσ hβ hpref hh_le
  exact horocycleRatio_pos hτh (mapsTo_iterHypDiffQuotTuple_ball hf hmaps hnotB hpref hh_le (hw h))

end SharedDilation
end MultipointDilationBound

/-! ### Section 4: Norm-Only Lower Bounds and Mercer's 2018 Bound -/

section NormBoundAndMercer

private lemma norm_sub_ge_and_eq_iff {τ z : ℂ} (hτ : τ ∈ sphere (0 : ℂ) 1)
    (hz : z ∈ ball (0 : ℂ) 1) :
    1 - ‖z‖ ≤ ‖τ - z‖ ∧ (‖τ - z‖ = 1 - ‖z‖ ↔ z = (‖z‖ : ℂ) * τ) := by
  have hτ_norm : ‖τ‖ = 1 := mem_sphere_zero_iff_norm.mp hτ
  refine ⟨by simpa [hτ_norm] using norm_sub_norm_le τ z, ?_, fun hz_eq ↦ ?_⟩
  · intro heq
    have hsq : ‖τ - z‖ ^ 2 = (1 - ‖z‖) ^ 2 := by rw [heq]
    have hnormsq : ‖τ - z‖ ^ 2 = 1 + ‖z‖ ^ 2 - 2 * (z * starRingEnd ℂ τ).re := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_eq_norm_sq,
        Complex.normSq_eq_norm_sq, hτ_norm, one_pow]
      have hre : (τ * starRingEnd ℂ z).re = (z * starRingEnd ℂ τ).re := by
        have h := (Complex.conj_re (τ * starRingEnd ℂ z)).symm
        simp only [map_mul, starRingEnd_self_apply] at h; rw [h, mul_comm]
      rw [hre]
    have hre_eq : (z * starRingEnd ℂ τ).re = ‖z‖ := by linarith
    set u : ℂ := z * starRingEnd ℂ τ
    have hu_norm : ‖u‖ = ‖z‖ := by
      dsimp only [u]; rw [norm_mul, Complex.norm_conj, hτ_norm, mul_one]
    have hu_sq : u.re ^ 2 + u.im ^ 2 = ‖z‖ ^ 2 := by
      rw [← hu_norm, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have hu_im : u.im = 0 := by nlinarith [sq_nonneg u.im]
    have hu_eq : u = (‖z‖ : ℂ) := Complex.ext (by simp [hre_eq]) (by simp [hu_im])
    calc z = z * (starRingEnd ℂ τ * τ) := by
          rw [mul_comm (starRingEnd ℂ τ), sphere_mul_conj_self hτ, mul_one]
      _ = u * τ := by dsimp only [u]; ring
      _ = (‖z‖ : ℂ) * τ := by rw [hu_eq]
  · have h1z : 0 ≤ 1 - ‖z‖ := (sub_pos.mpr (mem_ball_zero_iff.mp hz)).le
    have hsub : τ - z = ((1 - ‖z‖ : ℝ) : ℂ) * τ := by
      conv_lhs => rw [hz_eq]
      push_cast; ring
    rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg h1z, hτ_norm, mul_one]

private lemma one_sub_div_one_add_le_horocycle {τ z : ℂ} (hτ : τ ∈ sphere (0 : ℂ) 1)
    (hz : z ∈ ball (0 : ℂ) 1) :
    0 < (1 - ‖z‖) / (1 + ‖z‖) ∧
      (1 - ‖z‖) / (1 + ‖z‖) ≤ ‖τ - z‖ ^ 2 / (1 - ‖z‖ ^ 2) ∧
      ((1 - ‖z‖) / (1 + ‖z‖) = ‖τ - z‖ ^ 2 / (1 - ‖z‖ ^ 2) ↔ z = (‖z‖ : ℂ) * τ) := by
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1z : 0 < 1 - ‖z‖ := sub_pos.mpr hz_lt
  have h1pz : 0 < 1 + ‖z‖ := by positivity
  have h1z2 : 0 < 1 - ‖z‖ ^ 2 := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hz_lt
  have hfrac : (1 - ‖z‖) / (1 + ‖z‖) = (1 - ‖z‖) ^ 2 / (1 - ‖z‖ ^ 2) := by
    rw [show 1 - ‖z‖ ^ 2 = (1 - ‖z‖) * (1 + ‖z‖) by ring]; field_simp [h1z.ne', h1pz.ne']
  obtain ⟨hle, heq⟩ := norm_sub_ge_and_eq_iff hτ hz
  refine ⟨div_pos h1z h1pz, ?_, ?_⟩
  · rw [hfrac]; exact div_le_div_of_nonneg_right (pow_le_pow_left₀ h1z.le hle 2) h1z2.le
  · rw [hfrac, div_left_inj₀ h1z2.ne', sq_eq_sq₀ h1z.le (norm_nonneg _), eq_comm]; exact heq

private lemma prod_le_prod_and_eq_iff {ι : Type*} (s : Finset ι) {a b : ι → ℝ}
    (hab : ∀ i ∈ s, 0 < a i ∧ a i ≤ b i) :
    (∏ i ∈ s, a i ≤ ∏ i ∈ s, b i) ∧ (∏ i ∈ s, a i = ∏ i ∈ s, b i ↔ ∀ i ∈ s, a i = b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hxs ih =>
    have hab_s : ∀ i ∈ s, 0 < a i ∧ a i ≤ b i := fun i hi ↦ hab i (Finset.mem_insert_of_mem hi)
    obtain ⟨hax_pos, hax_le⟩ := hab x (Finset.mem_insert_self x s)
    obtain ⟨hprod_le, hprod_eq⟩ := ih hab_s
    have hpa_pos : 0 < ∏ i ∈ s, a i := Finset.prod_pos fun i hi ↦ (hab_s i hi).1
    have hbx_pos : 0 < b x := hax_pos.trans_le hax_le
    rw [Finset.prod_insert hxs, Finset.prod_insert hxs]
    refine ⟨mul_le_mul hax_le hprod_le hpa_pos.le hbx_pos.le, ?_, fun hall ↦ by
      rw [hall x (Finset.mem_insert_self x s),
        hprod_eq.mpr fun i hi ↦ hall i (Finset.mem_insert_of_mem hi)]⟩
    intro hmul
    have h1 : a x = b x := le_antisymm hax_le (by by_contra hlt; push Not at hlt; nlinarith)
    have h2 : ∏ i ∈ s, a i = ∏ i ∈ s, b i := mul_left_cancel₀ hbx_pos.ne' (h1 ▸ hmul)
    intro i hi; rcases Finset.mem_insert.mp hi with rfl | his
    · exact h1
    · exact hprod_eq.mp h2 i his

section SharedNorm
variable {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
  (hmaps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
include hf hmaps

private lemma multipoint_dilation_norm_le_sharp_and_eq_iff {k : ℕ}
    (hnotB : ∀ d ≤ k, ¬ IsBlaschkeOfDegree f d) {σ : ℂ} (hσ : σ ∈ sphere (0 : ℂ) 1)
    (hβ : boundaryDilation f σ < ⊤) {w : Fin (k + 1) → ℂ} (hw : ∀ i, w i ∈ ball (0 : ℂ) 1) :
    normSum f σ w ≤ sharpSum f σ w ∧
      (normSum f σ w = sharpSum f σ w ↔
        ∀ h : Fin (k + 1),
          iterHypDiffQuotTuple f (fun i : Fin h.1 ↦ w ⟨i.1, i.2.trans h.2⟩) (w h) =
            (‖iterHypDiffQuotTuple f (fun i : Fin h.1 ↦ w ⟨i.1, i.2.trans h.2⟩) (w h)‖ : ℂ) *
              nontangentialVal
                (iterHypDiffQuotTuple f (fun i : Fin h.1 ↦ w ⟨i.1, i.2.trans h.2⟩)) σ) := by
  have hfac := fun h : Fin (k + 1) ↦ by
    have hh_le : h.1 ≤ k := Nat.lt_succ_iff.mp h.2
    have hpref : ∀ i : Fin h.1, w ⟨i.1, i.2.trans h.2⟩ ∈ ball (0 : ℂ) 1 := fun i ↦ hw _
    obtain ⟨hτh, _⟩ := hasNontangentialLimit_iterHypDiffQuotTuple hf hmaps hnotB hσ hβ hpref hh_le
    exact one_sub_div_one_add_le_horocycle hτh
      (mapsTo_iterHypDiffQuotTuple_ball hf hmaps hnotB hpref hh_le (hw h))
  have hterm_le : ∀ j : Fin (k + 1),
      ((1 - ‖w j‖ ^ 2) / ‖σ - w j‖ ^ 2) *
        ∏ h ∈ Finset.Iic j,
          (1 - ‖iterHypDiffQuotTuple f (fun i : Fin h.1 ↦ w ⟨i.1, i.2.trans h.2⟩) (w h)‖) /
          (1 + ‖iterHypDiffQuotTuple f (fun i : Fin h.1 ↦ w ⟨i.1, i.2.trans h.2⟩) (w h)‖) ≤
      ((1 - ‖w j‖ ^ 2) / ‖σ - w j‖ ^ 2) *
        ∏ h ∈ Finset.Iic j,
          ‖nontangentialVal
              (iterHypDiffQuotTuple f (fun i : Fin h.1 ↦ w ⟨i.1, i.2.trans h.2⟩)) σ -
            iterHypDiffQuotTuple f (fun i : Fin h.1 ↦ w ⟨i.1, i.2.trans h.2⟩) (w h)‖ ^ 2 /
          (1 - ‖iterHypDiffQuotTuple f
            (fun i : Fin h.1 ↦ w ⟨i.1, i.2.trans h.2⟩) (w h)‖ ^ 2) := fun j ↦
    mul_le_mul_of_nonneg_left
      (prod_le_prod_and_eq_iff (Finset.Iic j) fun h _ ↦ ⟨(hfac h).1, (hfac h).2.1⟩).1
      (inv_horocycleRatio_pos hσ (hw j)).le
  refine ⟨Finset.sum_le_sum fun j _ ↦ hterm_le j, ?_⟩
  rw [normSum, sharpSum, Finset.sum_eq_sum_iff_of_le fun j _ ↦ hterm_le j]
  exact ⟨fun hall h ↦ (hfac h).2.2.mp
      ((prod_le_prod_and_eq_iff (Finset.Iic h) fun u _ ↦ ⟨(hfac u).1, (hfac u).2.1⟩).2.mp
        (mul_left_cancel₀ (inv_horocycleRatio_pos hσ (hw h)).ne' (hall h (Finset.mem_univ h)))
        h (Finset.mem_Iic.mpr le_rfl)),
    fun halign j _ ↦ congrArg _ ((prod_le_prod_and_eq_iff (Finset.Iic j)
      fun u _ ↦ ⟨(hfac u).1, (hfac u).2.1⟩).2.mpr fun u _ ↦ (hfac u).2.2.mpr (halign u))⟩

/-- **Norm-only multipoint boundary dilation lower bound** (Abate, Corollary 4.5). -/
theorem multipoint_dilation_lower_bound_norm {k : ℕ}
    (hnotB : ∀ d ≤ k, ¬ IsBlaschkeOfDegree f d) {σ : ℂ} (hσ : σ ∈ sphere (0 : ℂ) 1)
    (hβ : boundaryDilation f σ < ⊤) {w : Fin (k + 1) → ℂ} (hw : ∀ i, w i ∈ ball (0 : ℂ) 1) :
    ∑ j : Fin (k + 1), ((1 - ‖w j‖ ^ 2) / ‖σ - w j‖ ^ 2) *
        ∏ h ∈ Finset.Iic j,
          (1 - ‖iterHypDiffQuotTuple f (fun i : Fin h.1 ↦ w ⟨i.1, i.2.trans h.2⟩) (w h)‖) /
          (1 + ‖iterHypDiffQuotTuple f (fun i : Fin h.1 ↦ w ⟨i.1, i.2.trans h.2⟩) (w h)‖) ≤
      boundaryDilationVal f σ :=
  (multipoint_dilation_norm_le_sharp_and_eq_iff hf hmaps hnotB hσ hβ hw).1.trans
    (multipoint_dilation_lower_bound hf hmaps hnotB hσ hβ hw)

/-- **Equality characterization in `multipoint_dilation_lower_bound_norm`** (Abate, Corollary 4.5):
for fixed `w : Fin (k + 1) → ℂ` in `Metric.ball (0 : ℂ) 1`, equality holds iff `f` is a Blaschke
product of degree `k + 1` and each iterated difference quotient aligns radially with its
nontangential boundary value at `σ`. -/
theorem multipoint_dilation_lower_bound_norm_eq_iff {k : ℕ}
    (hnotB : ∀ d ≤ k, ¬ IsBlaschkeOfDegree f d) {σ : ℂ} (hσ : σ ∈ sphere (0 : ℂ) 1)
    (hβ : boundaryDilation f σ < ⊤) {w : Fin (k + 1) → ℂ} (hw : ∀ i, w i ∈ ball (0 : ℂ) 1) :
    (∑ j : Fin (k + 1), ((1 - ‖w j‖ ^ 2) / ‖σ - w j‖ ^ 2) *
        ∏ h ∈ Finset.Iic j,
          (1 - ‖iterHypDiffQuotTuple f (fun i : Fin h.1 ↦ w ⟨i.1, i.2.trans h.2⟩) (w h)‖) /
          (1 + ‖iterHypDiffQuotTuple f (fun i : Fin h.1 ↦ w ⟨i.1, i.2.trans h.2⟩) (w h)‖) =
      boundaryDilationVal f σ) ↔
      IsBlaschkeOfDegree f (k + 1) ∧
        ∀ h : Fin (k + 1),
          iterHypDiffQuotTuple f (fun i : Fin h.1 ↦ w ⟨i.1, i.2.trans h.2⟩) (w h) =
            (‖iterHypDiffQuotTuple f (fun i : Fin h.1 ↦ w ⟨i.1, i.2.trans h.2⟩) (w h)‖ : ℂ) *
              nontangentialVal
                (iterHypDiffQuotTuple f (fun i : Fin h.1 ↦ w ⟨i.1, i.2.trans h.2⟩)) σ := by
  obtain ⟨h1_le, h1_eq⟩ := multipoint_dilation_norm_le_sharp_and_eq_iff hf hmaps hnotB hσ hβ hw
  obtain ⟨h2_le, h2_eq⟩ := multipoint_dilation_lower_bound_and_eq_iff k hf hmaps hnotB hσ hβ hw
  refine ⟨fun heq ↦ ?_, fun ⟨hfB, halign⟩ ↦ (h1_eq.mpr halign).trans (h2_eq.mpr hfB)⟩
  have hsharp : sharpSum f σ w = boundaryDilationVal f σ := le_antisymm h2_le (heq ▸ h1_le)
  exact ⟨h2_eq.mp hsharp, h1_eq.mp (heq.trans hsharp.symm)⟩

/-- **Mercer's 2018 boundary Schwarz bound** (Abate, Remark 4.6): specializing Corollary 4.5 to
`k = 1`, `w₁ = w₂ = z`, `σ = 1`, and `nontangentialVal f 1 = 1` gives both the angular derivative
identification `f'(1) = boundaryDilationVal f 1` and Mercer's sharpened lower bound. -/
theorem mercer_2018_bound (hβ : boundaryDilation f 1 < ⊤) (hfix : nontangentialVal f 1 = 1)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    Complex.HasNontangentialLimit (deriv f) 1 (boundaryDilationVal f 1 : ℂ) ∧
      ((1 - ‖z‖ ^ 2) / ‖1 - z‖ ^ 2) * ((1 - ‖f z‖) / (1 + ‖f z‖)) *
          (2 / (1 + ‖hypDeriv f z‖)) ≤
        boundaryDilationVal f 1 := by
  have h1 : (1 : ℂ) ∈ sphere (0 : ℂ) 1 := by simp
  obtain ⟨hτ, _, hpair_eq⟩ := hasNontangentialLimit_nontangentialVal hf hmaps h1 hβ
  have hjwc := julia_wolff_caratheodory_of_lt_top hf hmaps h1 hτ (hpair_eq ▸ hβ)
  refine ⟨by simpa [hfix] using hjwc.2.2.2.2, ?_⟩
  by_cases hAut : IsDiscAut f
  · have hhd : ‖hypDeriv f z‖ = 1 := by
      rw [← hypDiffQuot_self]
      exact (forall_norm_hypDiffQuot_eq_one_iff_isDiscAut hf hmaps).mpr hAut z hz z hz
    have hnotB0 : ∀ d ≤ 0, ¬ IsBlaschkeOfDegree f d := fun d hd ↦ by
      have : d = 0 := by omega
      subst this; exact not_isBlaschkeOfDegree_zero_of_mapsTo_ball hmaps
    have hbd := multipoint_dilation_lower_bound_norm hf hmaps hnotB0 h1 hβ
      (w := fun _ : Fin 1 ↦ z) (fun _ ↦ hz)
    rw [Fin.sum_univ_one, Iic_zero_fin, Finset.prod_singleton] at hbd
    simp only [Fin.val_zero, iterHypDiffQuotTuple_zero] at hbd
    rw [hhd, show (2 : ℝ) / (1 + 1) = 1 by norm_num, mul_one]; exact hbd
  · have hnotB1 : ∀ d ≤ 1, ¬ IsBlaschkeOfDegree f d := fun d hd ↦ by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hd with rfl | rfl
      · exact not_isBlaschkeOfDegree_zero_of_mapsTo_ball hmaps
      · rwa [isBlaschkeOfDegree_one_iff_isDiscAut]
    have hbd := multipoint_dilation_lower_bound_norm hf hmaps hnotB1 h1 hβ
      (w := fun _ : Fin 2 ↦ z) (fun _ ↦ hz)
    have hsum_simp : normSum f 1 (fun _ : Fin 2 ↦ z) =
        ((1 - ‖z‖ ^ 2) / ‖(1 : ℂ) - z‖ ^ 2) * ((1 - ‖f z‖) / (1 + ‖f z‖)) *
          (2 / (1 + ‖hypDeriv f z‖)) := by
      rw [normSum, Fin.sum_univ_two, Iic_zero_fin, Finset.prod_singleton, prod_Iic_one_fin2]
      have h1_eq : iterHypDiffQuotTuple f (fun _ : Fin (1 : Fin 2).1 ↦ z) z = hypDeriv f z := by
        rw [iterHypDiffQuotTuple_const, Fin.val_one, List.replicate_one, iterHypDiffQuot_singleton]
        exact hypDiffQuot_self f z
      have hden : 1 + ‖hypDeriv f z‖ ≠ 0 := by positivity
      simp only [Fin.val_zero, iterHypDiffQuotTuple_zero]
      rw [h1_eq]; field_simp [hden]; ring
    exact hsum_simp ▸ hbd

end SharedNorm
end NormBoundAndMercer

/-! ### Section 5: Origin-Centered Lower Bounds -/

section OriginLowerBound

private lemma origin_sharp_sum_eq_tuple {k : ℕ} (f : ℂ → ℂ) {σ : ℂ} (hσ : σ ∈ sphere (0 : ℂ) 1) :
    ∑ j ∈ Finset.range (k + 1), ∏ h ∈ Finset.range (j + 1),
        ‖nontangentialVal (iterHypDiffQuot f (List.replicate h 0)) σ -
            iterHypDiffQuot f (List.replicate h 0) 0‖ ^ 2 /
          (1 - ‖iterHypDiffQuot f (List.replicate h 0) 0‖ ^ 2) =
      sharpSum f σ (fun _ : Fin (k + 1) ↦ 0) := by
  rw [sharpSum, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
    mem_sphere_zero_iff_norm.mp hσ, one_pow, div_one, one_mul]
  rw [← prod_Iic_fin_eq_prod_range j]
  exact Finset.prod_congr rfl fun h _ ↦ by rw [iterHypDiffQuotTuple_const]

private lemma origin_norm_sum_eq_tuple {k : ℕ} (f : ℂ → ℂ) {σ : ℂ} (hσ : σ ∈ sphere (0 : ℂ) 1) :
    ∑ j ∈ Finset.range (k + 1), ∏ h ∈ Finset.range (j + 1),
        (1 - ‖iterHypDiffQuot f (List.replicate h 0) 0‖) /
          (1 + ‖iterHypDiffQuot f (List.replicate h 0) 0‖) =
      normSum f σ (fun _ : Fin (k + 1) ↦ 0) := by
  rw [normSum, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
    mem_sphere_zero_iff_norm.mp hσ, one_pow, div_one, one_mul]
  rw [← prod_Iic_fin_eq_prod_range j]
  exact Finset.prod_congr rfl fun h _ ↦ by rw [iterHypDiffQuotTuple_const]

private lemma origin_align_iff_fin {k : ℕ} (f : ℂ → ℂ) (σ : ℂ) :
    (∀ h : Fin (k + 1),
        iterHypDiffQuotTuple f (fun _ : Fin h.1 ↦ 0) 0 =
          (‖iterHypDiffQuotTuple f (fun _ : Fin h.1 ↦ 0) 0‖ : ℂ) *
            nontangentialVal (iterHypDiffQuotTuple f (fun _ : Fin h.1 ↦ 0)) σ) ↔
      ∀ h ≤ k,
        iterHypDiffQuot f (List.replicate h 0) 0 =
          (‖iterHypDiffQuot f (List.replicate h 0) 0‖ : ℂ) *
            nontangentialVal (iterHypDiffQuot f (List.replicate h 0)) σ :=
  ⟨fun hall h hh ↦ by simpa [iterHypDiffQuotTuple_const] using hall ⟨h, Nat.lt_succ_of_le hh⟩,
    fun hall h ↦ by simpa [iterHypDiffQuotTuple_const] using hall h.1 (Nat.lt_succ_iff.mp h.2)⟩

section SharedOrigin
variable {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
  (hmaps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
include hf hmaps

/-- Left inequality of the origin-centered multipoint lower bound (Abate, Corollary 4.7). -/
theorem multipoint_dilation_origin_left_le {k : ℕ} (hnotB : ∀ d ≤ k, ¬ IsBlaschkeOfDegree f d)
    {σ : ℂ} (hσ : σ ∈ sphere (0 : ℂ) 1) (hβ : boundaryDilation f σ < ⊤) :
    ∑ j ∈ Finset.range (k + 1), ∏ h ∈ Finset.range (j + 1),
        ‖nontangentialVal (iterHypDiffQuot f (List.replicate h 0)) σ -
            iterHypDiffQuot f (List.replicate h 0) 0‖ ^ 2 /
          (1 - ‖iterHypDiffQuot f (List.replicate h 0) 0‖ ^ 2) ≤
      boundaryDilationVal f σ := by
  rw [origin_sharp_sum_eq_tuple f hσ]
  exact multipoint_dilation_lower_bound hf hmaps hnotB hσ hβ
    (w := fun _ : Fin (k + 1) ↦ 0) (fun _ ↦ mem_ball_self one_pos)

/-- Right inequality of the origin-centered multipoint lower bound (Abate, Corollary 4.7). -/
theorem multipoint_dilation_origin_right_le {k : ℕ} (hnotB : ∀ d ≤ k, ¬ IsBlaschkeOfDegree f d)
    {σ : ℂ} (hσ : σ ∈ sphere (0 : ℂ) 1) (hβ : boundaryDilation f σ < ⊤) :
    ∑ j ∈ Finset.range (k + 1), ∏ h ∈ Finset.range (j + 1),
        (1 - ‖iterHypDiffQuot f (List.replicate h 0) 0‖) /
          (1 + ‖iterHypDiffQuot f (List.replicate h 0) 0‖) ≤
      ∑ j ∈ Finset.range (k + 1), ∏ h ∈ Finset.range (j + 1),
        ‖nontangentialVal (iterHypDiffQuot f (List.replicate h 0)) σ -
            iterHypDiffQuot f (List.replicate h 0) 0‖ ^ 2 /
          (1 - ‖iterHypDiffQuot f (List.replicate h 0) 0‖ ^ 2) := by
  rw [origin_norm_sum_eq_tuple f hσ, origin_sharp_sum_eq_tuple f hσ]
  exact (multipoint_dilation_norm_le_sharp_and_eq_iff hf hmaps hnotB hσ hβ
    (w := fun _ : Fin (k + 1) ↦ 0) (fun _ ↦ mem_ball_self one_pos)).1

/-- Combined norm-only origin-centered multipoint lower bound (Abate, Corollary 1.7 /
Corollary 4.7). -/
theorem multipoint_dilation_origin_le {k : ℕ} (hnotB : ∀ d ≤ k, ¬ IsBlaschkeOfDegree f d)
    {σ : ℂ} (hσ : σ ∈ sphere (0 : ℂ) 1) (hβ : boundaryDilation f σ < ⊤) :
    ∑ j ∈ Finset.range (k + 1), ∏ h ∈ Finset.range (j + 1),
        (1 - ‖iterHypDiffQuot f (List.replicate h 0) 0‖) /
          (1 + ‖iterHypDiffQuot f (List.replicate h 0) 0‖) ≤
      boundaryDilationVal f σ :=
  (multipoint_dilation_origin_right_le hf hmaps hnotB hσ hβ).trans
    (multipoint_dilation_origin_left_le hf hmaps hnotB hσ hβ)

/-- Equality characterization on the left of Corollary 4.7: equality holds iff
`IsBlaschkeOfDegree f (k + 1)`. -/
theorem multipoint_dilation_origin_left_eq_iff {k : ℕ}
    (hnotB : ∀ d ≤ k, ¬ IsBlaschkeOfDegree f d) {σ : ℂ} (hσ : σ ∈ sphere (0 : ℂ) 1)
    (hβ : boundaryDilation f σ < ⊤) :
    (∑ j ∈ Finset.range (k + 1), ∏ h ∈ Finset.range (j + 1),
        ‖nontangentialVal (iterHypDiffQuot f (List.replicate h 0)) σ -
            iterHypDiffQuot f (List.replicate h 0) 0‖ ^ 2 /
          (1 - ‖iterHypDiffQuot f (List.replicate h 0) 0‖ ^ 2) =
      boundaryDilationVal f σ) ↔ IsBlaschkeOfDegree f (k + 1) := by
  rw [origin_sharp_sum_eq_tuple f hσ]
  exact (multipoint_dilation_lower_bound_and_eq_iff k hf hmaps hnotB hσ hβ
    (w := fun _ : Fin (k + 1) ↦ 0) (fun _ ↦ mem_ball_self one_pos)).2

/-- Equality characterization on the right of Corollary 4.7: equality holds iff every origin
iterated difference quotient aligns radially with its boundary value at `σ`. -/
theorem multipoint_dilation_origin_right_eq_iff {k : ℕ}
    (hnotB : ∀ d ≤ k, ¬ IsBlaschkeOfDegree f d) {σ : ℂ} (hσ : σ ∈ sphere (0 : ℂ) 1)
    (hβ : boundaryDilation f σ < ⊤) :
    (∑ j ∈ Finset.range (k + 1), ∏ h ∈ Finset.range (j + 1),
        (1 - ‖iterHypDiffQuot f (List.replicate h 0) 0‖) /
          (1 + ‖iterHypDiffQuot f (List.replicate h 0) 0‖) =
      ∑ j ∈ Finset.range (k + 1), ∏ h ∈ Finset.range (j + 1),
        ‖nontangentialVal (iterHypDiffQuot f (List.replicate h 0)) σ -
            iterHypDiffQuot f (List.replicate h 0) 0‖ ^ 2 /
          (1 - ‖iterHypDiffQuot f (List.replicate h 0) 0‖ ^ 2)) ↔
      ∀ h ≤ k, iterHypDiffQuot f (List.replicate h 0) 0 =
        (‖iterHypDiffQuot f (List.replicate h 0) 0‖ : ℂ) *
          nontangentialVal (iterHypDiffQuot f (List.replicate h 0)) σ := by
  rw [origin_norm_sum_eq_tuple f hσ, origin_sharp_sum_eq_tuple f hσ]
  exact (multipoint_dilation_norm_le_sharp_and_eq_iff hf hmaps hnotB hσ hβ
    (w := fun _ : Fin (k + 1) ↦ 0) (fun _ ↦ mem_ball_self one_pos)).2.trans
    (origin_align_iff_fin f σ)

/-- Full equality characterization in `multipoint_dilation_origin_le` (Abate, Corollary 1.7 /
Corollary 4.7). -/
theorem multipoint_dilation_origin_eq_iff {k : ℕ} (hnotB : ∀ d ≤ k, ¬ IsBlaschkeOfDegree f d)
    {σ : ℂ} (hσ : σ ∈ sphere (0 : ℂ) 1) (hβ : boundaryDilation f σ < ⊤) :
    (∑ j ∈ Finset.range (k + 1), ∏ h ∈ Finset.range (j + 1),
        (1 - ‖iterHypDiffQuot f (List.replicate h 0) 0‖) /
          (1 + ‖iterHypDiffQuot f (List.replicate h 0) 0‖) =
      boundaryDilationVal f σ) ↔
      IsBlaschkeOfDegree f (k + 1) ∧
        ∀ h ≤ k, iterHypDiffQuot f (List.replicate h 0) 0 =
          (‖iterHypDiffQuot f (List.replicate h 0) 0‖ : ℂ) *
            nontangentialVal (iterHypDiffQuot f (List.replicate h 0)) σ := by
  rw [origin_norm_sum_eq_tuple f hσ, ← origin_align_iff_fin f σ]
  exact multipoint_dilation_lower_bound_norm_eq_iff hf hmaps hnotB hσ hβ
    (w := fun _ : Fin (k + 1) ↦ 0) (fun _ ↦ mem_ball_self one_pos)

end SharedOrigin
end OriginLowerBound

/-! ### Section 6: Infinite-Series Bounds for Non-Finite Blaschke Products -/

section InfiniteSeriesBounds

private lemma not_isBlaschkeOfDegree_le_of_not_isFiniteBlaschke {f : ℂ → ℂ}
    (hnotFB : ¬ IsFiniteBlaschke f) (k : ℕ) : ∀ d ≤ k, ¬ IsBlaschkeOfDegree f d := fun d _ hBd ↦
  hnotFB (isFiniteBlaschke_iff.mpr ⟨d, hBd⟩)

private lemma origin_sharp_series_eq_const (f : ℂ → ℂ) {σ : ℂ} (hσ : σ ∈ sphere (0 : ℂ) 1) :
    (fun j : ℕ ↦ ∏ h ∈ Finset.range (j + 1),
        ‖nontangentialVal (iterHypDiffQuot f (List.replicate h 0)) σ -
            iterHypDiffQuot f (List.replicate h 0) 0‖ ^ 2 /
          (1 - ‖iterHypDiffQuot f (List.replicate h 0) 0‖ ^ 2)) =
      sharpSeq f σ (fun _ ↦ 0) := by
  funext j
  simp only [sharpSeq, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    sub_zero, mem_sphere_zero_iff_norm.mp hσ, one_pow, div_one, one_mul]
  exact Finset.prod_congr rfl fun h _ ↦ by rw [iterHypDiffQuotTuple_const]

private lemma origin_norm_series_eq_const (f : ℂ → ℂ) {σ : ℂ} (hσ : σ ∈ sphere (0 : ℂ) 1) :
    (fun j : ℕ ↦ ∏ h ∈ Finset.range (j + 1),
        (1 - ‖iterHypDiffQuot f (List.replicate h 0) 0‖) /
          (1 + ‖iterHypDiffQuot f (List.replicate h 0) 0‖)) =
      normSeq f σ (fun _ ↦ 0) := by
  funext j
  simp only [normSeq, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    sub_zero, mem_sphere_zero_iff_norm.mp hσ, one_pow, div_one, one_mul]
  exact Finset.prod_congr rfl fun h _ ↦ by rw [iterHypDiffQuotTuple_const]

section SharedSeries
variable {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
  (hmaps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
include hf hmaps

private lemma multipoint_series_terms_bounds (hnotFB : ¬ IsFiniteBlaschke f) {σ : ℂ}
    (hσ : σ ∈ sphere (0 : ℂ) 1) (hβ : boundaryDilation f σ < ⊤) {w : ℕ → ℂ}
    (hw : ∀ i, w i ∈ ball (0 : ℂ) 1) :
    (∀ j, 0 ≤ normSeq f σ w j) ∧ (∀ j, normSeq f σ w j ≤ sharpSeq f σ w j) ∧
      (∀ n, ∑ j ∈ Finset.range n, sharpSeq f σ w j ≤ boundaryDilationVal f σ) := by
  have hfac := fun h : ℕ ↦ by
    have hnotB := not_isBlaschkeOfDegree_le_of_not_isFiniteBlaschke hnotFB h
    obtain ⟨hτh, _⟩ := hasNontangentialLimit_iterHypDiffQuotTuple hf hmaps hnotB hσ hβ
      (fun i : Fin h ↦ hw i.1) le_rfl
    have h := one_sub_div_one_add_le_horocycle hτh
      (mapsTo_iterHypDiffQuotTuple_ball hf hmaps hnotB (fun i : Fin h ↦ hw i.1) le_rfl (hw h))
    exact And.intro h.1 h.2.1
  refine ⟨fun j ↦ mul_nonneg (inv_horocycleRatio_pos hσ (hw j)).le
      (Finset.prod_nonneg fun h _ ↦ (hfac h).1.le),
    fun j ↦ mul_le_mul_of_nonneg_left
      (prod_le_prod_and_eq_iff (Finset.range (j + 1)) fun h _ ↦ hfac h).1
      (inv_horocycleRatio_pos hσ (hw j)).le, fun n ↦ ?_⟩
  cases n with
  | zero => simpa using boundaryDilationVal_nonneg hmaps σ
  | succ k =>
    have hsum_eq : ∑ j ∈ Finset.range (k + 1), sharpSeq f σ w j =
        sharpSum f σ (fun i : Fin (k + 1) ↦ w i) := by
      rw [sharpSum, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [sharpSeq]
      rw [← prod_Iic_fin_eq_prod_range j]
    rw [hsum_eq]
    exact multipoint_dilation_lower_bound hf hmaps
      (not_isBlaschkeOfDegree_le_of_not_isFiniteBlaschke hnotFB k) hσ hβ
      (w := fun i : Fin (k + 1) ↦ w i) (fun i ↦ hw i)

/-- Summability of the sharp multipoint dilation series for a non-finite Blaschke map
(Abate, Corollary 4.9). -/
theorem summable_multipoint_dilation_sharp_series (hnotFB : ¬ IsFiniteBlaschke f) {σ : ℂ}
    (hσ : σ ∈ sphere (0 : ℂ) 1) (hβ : boundaryDilation f σ < ⊤) {w : ℕ → ℂ}
    (hw : ∀ i, w i ∈ ball (0 : ℂ) 1) :
    Summable fun j : ℕ ↦ ((1 - ‖w j‖ ^ 2) / ‖σ - w j‖ ^ 2) *
      ∏ h ∈ Finset.range (j + 1),
        ‖nontangentialVal (iterHypDiffQuotTuple f (fun i : Fin h ↦ w i)) σ -
            iterHypDiffQuotTuple f (fun i : Fin h ↦ w i) (w h)‖ ^ 2 /
          (1 - ‖iterHypDiffQuotTuple f (fun i : Fin h ↦ w i) (w h)‖ ^ 2) := by
  obtain ⟨hnn, hle, hsum⟩ := multipoint_series_terms_bounds hf hmaps hnotFB hσ hβ hw
  exact summable_of_sum_range_le (fun j ↦ (hnn j).trans (hle j)) hsum

/-- Summability of the norm-only multipoint dilation series for a non-finite Blaschke map
(Abate, Corollary 4.9). -/
theorem summable_multipoint_dilation_norm_series (hnotFB : ¬ IsFiniteBlaschke f) {σ : ℂ}
    (hσ : σ ∈ sphere (0 : ℂ) 1) (hβ : boundaryDilation f σ < ⊤) {w : ℕ → ℂ}
    (hw : ∀ i, w i ∈ ball (0 : ℂ) 1) :
    Summable fun j : ℕ ↦ ((1 - ‖w j‖ ^ 2) / ‖σ - w j‖ ^ 2) *
      ∏ h ∈ Finset.range (j + 1),
        (1 - ‖iterHypDiffQuotTuple f (fun i : Fin h ↦ w i) (w h)‖) /
        (1 + ‖iterHypDiffQuotTuple f (fun i : Fin h ↦ w i) (w h)‖) := by
  obtain ⟨hnn, hle, _⟩ := multipoint_series_terms_bounds hf hmaps hnotFB hσ hβ hw
  exact (summable_multipoint_dilation_sharp_series hf hmaps hnotFB hσ hβ hw).of_nonneg_of_le
    hnn hle

/-- **Infinite-series multipoint boundary dilation lower bounds** (Abate, Corollary 4.9): for a
non-finite Blaschke holomorphic self-map `f` and any sequence `w : ℕ → ℂ` in
`Metric.ball (0 : ℂ) 1`, both series converge and satisfy
`∑' j, norm_term j ≤ ∑' j, sharp_term j ≤ boundaryDilationVal f σ`. -/
theorem multipoint_dilation_tsum_le (hnotFB : ¬ IsFiniteBlaschke f) {σ : ℂ}
    (hσ : σ ∈ sphere (0 : ℂ) 1) (hβ : boundaryDilation f σ < ⊤) {w : ℕ → ℂ}
    (hw : ∀ i, w i ∈ ball (0 : ℂ) 1) :
    (∑' j : ℕ, ((1 - ‖w j‖ ^ 2) / ‖σ - w j‖ ^ 2) *
          ∏ h ∈ Finset.range (j + 1),
            (1 - ‖iterHypDiffQuotTuple f (fun i : Fin h ↦ w i) (w h)‖) /
            (1 + ‖iterHypDiffQuotTuple f (fun i : Fin h ↦ w i) (w h)‖) ≤
        ∑' j : ℕ, ((1 - ‖w j‖ ^ 2) / ‖σ - w j‖ ^ 2) *
          ∏ h ∈ Finset.range (j + 1),
            ‖nontangentialVal (iterHypDiffQuotTuple f (fun i : Fin h ↦ w i)) σ -
                iterHypDiffQuotTuple f (fun i : Fin h ↦ w i) (w h)‖ ^ 2 /
              (1 - ‖iterHypDiffQuotTuple f (fun i : Fin h ↦ w i) (w h)‖ ^ 2)) ∧
      (∑' j : ℕ, ((1 - ‖w j‖ ^ 2) / ‖σ - w j‖ ^ 2) *
          ∏ h ∈ Finset.range (j + 1),
            ‖nontangentialVal (iterHypDiffQuotTuple f (fun i : Fin h ↦ w i)) σ -
                iterHypDiffQuotTuple f (fun i : Fin h ↦ w i) (w h)‖ ^ 2 /
              (1 - ‖iterHypDiffQuotTuple f (fun i : Fin h ↦ w i) (w h)‖ ^ 2) ≤
        boundaryDilationVal f σ) := by
  obtain ⟨_, hle, hsum⟩ := multipoint_series_terms_bounds hf hmaps hnotFB hσ hβ hw
  have hS_sharp := summable_multipoint_dilation_sharp_series hf hmaps hnotFB hσ hβ hw
  have hS_norm := summable_multipoint_dilation_norm_series hf hmaps hnotFB hσ hβ hw
  exact ⟨hS_norm.tsum_le_tsum hle hS_sharp, hS_sharp.tsum_le_of_sum_range_le hsum⟩

/-- Summability of the origin-centered sharp infinite series (Abate, Corollary 4.9). -/
theorem summable_multipoint_dilation_origin_sharp_series (hnotFB : ¬ IsFiniteBlaschke f)
    {σ : ℂ} (hσ : σ ∈ sphere (0 : ℂ) 1) (hβ : boundaryDilation f σ < ⊤) :
    Summable fun j : ℕ ↦ ∏ h ∈ Finset.range (j + 1),
      ‖nontangentialVal (iterHypDiffQuot f (List.replicate h 0)) σ -
          iterHypDiffQuot f (List.replicate h 0) 0‖ ^ 2 /
        (1 - ‖iterHypDiffQuot f (List.replicate h 0) 0‖ ^ 2) := by
  rw [origin_sharp_series_eq_const f hσ]
  exact summable_multipoint_dilation_sharp_series hf hmaps hnotFB hσ hβ
    (w := fun _ ↦ 0) (fun _ ↦ mem_ball_self one_pos)

/-- Summability of the origin-centered norm-only infinite series (Abate, Corollary 4.9). -/
theorem summable_multipoint_dilation_origin_norm_series (hnotFB : ¬ IsFiniteBlaschke f)
    {σ : ℂ} (hσ : σ ∈ sphere (0 : ℂ) 1) (hβ : boundaryDilation f σ < ⊤) :
    Summable fun j : ℕ ↦ ∏ h ∈ Finset.range (j + 1),
      (1 - ‖iterHypDiffQuot f (List.replicate h 0) 0‖) /
        (1 + ‖iterHypDiffQuot f (List.replicate h 0) 0‖) := by
  rw [origin_norm_series_eq_const f hσ]
  exact summable_multipoint_dilation_norm_series hf hmaps hnotFB hσ hβ
    (w := fun _ ↦ 0) (fun _ ↦ mem_ball_self one_pos)

/-- Origin-centered infinite-series boundary dilation lower bounds (Abate, Corollary 4.9). -/
theorem multipoint_dilation_origin_tsum_le (hnotFB : ¬ IsFiniteBlaschke f) {σ : ℂ}
    (hσ : σ ∈ sphere (0 : ℂ) 1) (hβ : boundaryDilation f σ < ⊤) :
    (∑' j : ℕ, ∏ h ∈ Finset.range (j + 1),
          (1 - ‖iterHypDiffQuot f (List.replicate h 0) 0‖) /
            (1 + ‖iterHypDiffQuot f (List.replicate h 0) 0‖) ≤
        ∑' j : ℕ, ∏ h ∈ Finset.range (j + 1),
          ‖nontangentialVal (iterHypDiffQuot f (List.replicate h 0)) σ -
              iterHypDiffQuot f (List.replicate h 0) 0‖ ^ 2 /
            (1 - ‖iterHypDiffQuot f (List.replicate h 0) 0‖ ^ 2)) ∧
      (∑' j : ℕ, ∏ h ∈ Finset.range (j + 1),
          ‖nontangentialVal (iterHypDiffQuot f (List.replicate h 0)) σ -
              iterHypDiffQuot f (List.replicate h 0) 0‖ ^ 2 /
            (1 - ‖iterHypDiffQuot f (List.replicate h 0) 0‖ ^ 2) ≤
        boundaryDilationVal f σ) := by
  rw [origin_norm_series_eq_const f hσ, origin_sharp_series_eq_const f hσ]
  exact multipoint_dilation_tsum_le hf hmaps hnotFB hσ hβ
    (w := fun _ ↦ 0) (fun _ ↦ mem_ball_self one_pos)

end SharedSeries
end InfiniteSeriesBounds

/-! ### Section 7: Small-Degree Examples and Explicit Higher-Derivative Bounds -/

section SmallDegreeExamples
variable {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
  (hmaps : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
include hf hmaps

/-- Explicit boundary value `Δ_0 f(σ)` at the origin basepoint (Abate, `\label{eq:2.Ds0}`). -/
theorem hypDiffQuotBoundary_zero_eq {σ : ℂ} (hσ : σ ∈ sphere (0 : ℂ) 1)
    (hβ : boundaryDilation f σ < ⊤) :
    hypDiffQuotBoundary f σ 0 =
      starRingEnd ℂ (nontangentialVal f σ) * starRingEnd ℂ σ *
        ((nontangentialVal f σ - f 0) /
          (starRingEnd ℂ (nontangentialVal f σ) - starRingEnd ℂ (f 0))) := by
  obtain ⟨hτ, hlim, _⟩ := hasNontangentialLimit_nontangentialVal hf hmaps hσ hβ
  rw [hypDiffQuotBoundary_eq_conj hσ (mem_ball_self one_pos)
    (hmaps (mem_ball_self one_pos)) hτ hlim]
  simp only [map_zero, sub_zero]; field_simp [sphere_ne_zero hσ]

/-- Explicit boundary value `Δ_{0,0} f(σ)` for a non-automorphism holomorphic self-map of
`Metric.ball (0 : ℂ) 1`. -/
theorem nontangentialVal_iterHypDiffQuot_two_zero (hnotAut : ¬ IsDiscAut f) {σ : ℂ}
    (hσ : σ ∈ sphere (0 : ℂ) 1) (hβ : boundaryDilation f σ < ⊤) :
    nontangentialVal (iterHypDiffQuot f [0, 0]) σ =
      nontangentialVal f σ *
          ((starRingEnd ℂ (nontangentialVal f σ) - starRingEnd ℂ (f 0)) /
            (nontangentialVal f σ - f 0)) *
        ((hypDiffQuotBoundary f σ 0 - hypDeriv f 0) /
          (starRingEnd ℂ (hypDiffQuotBoundary f σ 0) - starRingEnd ℂ (hypDeriv f 0))) := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hstep := hypDiffQuotBoundary_zero_eq (differentiableOn_hypDiffQuot hf hmaps h0)
    (mapsTo_hypDiffQuot_ball hf hmaps hnotAut h0) hσ
    ((forall_boundaryDilation_hypDiffQuot_lt_top_iff hf hmaps hnotAut hσ).mpr hβ 0 h0)
  rw [iterHypDiffQuot_cons, iterHypDiffQuot_singleton, ← hypDiffQuotBoundary_def, hstep,
    ← hypDiffQuotBoundary_def, hypDiffQuot_self]
  have hconj : starRingEnd ℂ (hypDiffQuotBoundary f σ 0) * starRingEnd ℂ σ =
      nontangentialVal f σ * ((starRingEnd ℂ (nontangentialVal f σ) - starRingEnd ℂ (f 0)) /
        (nontangentialVal f σ - f 0)) := by
    rw [hypDiffQuotBoundary_zero_eq hf hmaps hσ hβ]
    simp only [map_mul, map_div₀, map_sub, starRingEnd_self_apply]
    calc nontangentialVal f σ * σ *
            ((starRingEnd ℂ (nontangentialVal f σ) - starRingEnd ℂ (f 0)) /
              (nontangentialVal f σ - f 0)) * starRingEnd ℂ σ
        = nontangentialVal f σ * (σ * starRingEnd ℂ σ) *
            ((starRingEnd ℂ (nontangentialVal f σ) - starRingEnd ℂ (f 0)) /
              (nontangentialVal f σ - f 0)) := by ring
      _ = _ := by rw [sphere_mul_conj_self hσ, mul_one]
  rw [hconj]

/-- Degree-`1` specialization of `multipoint_dilation_lower_bound` at two basepoints `w₁, w₂`
in `Metric.ball (0 : ℂ) 1`. -/
theorem dilation_lower_bound_deg_one (hnotAut : ¬ IsDiscAut f) {σ : ℂ}
    (hσ : σ ∈ sphere (0 : ℂ) 1) (hβ : boundaryDilation f σ < ⊤)
    {w₁ w₂ : ℂ} (hw₁ : w₁ ∈ ball (0 : ℂ) 1) (hw₂ : w₂ ∈ ball (0 : ℂ) 1) :
    (‖nontangentialVal f σ - f w₁‖ ^ 2 / (1 - ‖f w₁‖ ^ 2)) *
        ((1 - ‖w₁‖ ^ 2) / ‖σ - w₁‖ ^ 2 +
          ((1 - ‖w₂‖ ^ 2) / ‖σ - w₂‖ ^ 2) *
            (‖hypDiffQuotBoundary f σ w₁ - hypDiffQuot f w₂ w₁‖ ^ 2 /
              (1 - ‖hypDiffQuot f w₂ w₁‖ ^ 2))) ≤
      boundaryDilationVal f σ := by
  have hnotB1 : ∀ d ≤ 1, ¬ IsBlaschkeOfDegree f d := fun d hd ↦ by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hd with rfl | rfl
    · exact not_isBlaschkeOfDegree_zero_of_mapsTo_ball hmaps
    · rwa [isBlaschkeOfDegree_one_iff_isDiscAut]
  let w : Fin 2 → ℂ := ![w₁, w₂]
  have hw : ∀ i : Fin 2, w i ∈ ball (0 : ℂ) 1 := fun i ↦ by fin_cases i <;> assumption
  have hbd := multipoint_dilation_lower_bound hf hmaps hnotB1 hσ hβ hw
  rw [Fin.sum_univ_two, Iic_zero_fin, Finset.prod_singleton, prod_Iic_one_fin2] at hbd
  have h1 : iterHypDiffQuotTuple f (fun i : Fin (1 : Fin 2).1 ↦ w ⟨i.1, i.2.trans (1 : Fin 2).2⟩) =
      fun z ↦ hypDiffQuot f z w₁ := by rw [iterHypDiffQuotTuple_def]; simp [w]
  simp only [Fin.val_zero, iterHypDiffQuotTuple_zero] at hbd
  rw [h1, ← hypDiffQuotBoundary_def] at hbd
  change ((1 - ‖w₁‖ ^ 2) / ‖σ - w₁‖ ^ 2) * (‖nontangentialVal f σ - f w₁‖ ^ 2 / (1 - ‖f w₁‖ ^ 2)) +
      ((1 - ‖w₂‖ ^ 2) / ‖σ - w₂‖ ^ 2) * ((‖nontangentialVal f σ - f w₁‖ ^ 2 / (1 - ‖f w₁‖ ^ 2)) *
        (‖hypDiffQuotBoundary f σ w₁ - hypDiffQuot f w₂ w₁‖ ^ 2 /
          (1 - ‖hypDiffQuot f w₂ w₁‖ ^ 2))) ≤ _ at hbd
  linarith

/-- Sharp degree-`1` origin lower bound on `boundaryDilationVal f σ` refining Osserman's estimate.
-/
theorem dilation_lower_bound_deg_one_origin (hnotAut : ¬ IsDiscAut f) {σ : ℂ}
    (hσ : σ ∈ sphere (0 : ℂ) 1) (hβ : boundaryDilation f σ < ⊤) :
    (‖nontangentialVal f σ - f 0‖ ^ 2 / (1 - ‖f 0‖ ^ 2)) *
        (1 + ‖starRingEnd ℂ (nontangentialVal f σ) * starRingEnd ℂ σ *
              ((nontangentialVal f σ - f 0) /
                (starRingEnd ℂ (nontangentialVal f σ) - starRingEnd ℂ (f 0))) -
            hypDeriv f 0‖ ^ 2 / (1 - ‖hypDeriv f 0‖ ^ 2)) ≤
      boundaryDilationVal f σ := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hbd := dilation_lower_bound_deg_one hf hmaps hnotAut hσ hβ h0 h0
  rw [hypDiffQuot_self, hypDiffQuotBoundary_zero_eq hf hmaps hσ hβ] at hbd
  simpa [mem_sphere_zero_iff_norm.mp hσ] using hbd

/-- Sharp degree-`2` origin lower bound on `boundaryDilationVal f σ` (Abate, `\label{eq:2.basso2}`).
-/
theorem dilation_lower_bound_deg_two_origin (hnotB : ∀ d ≤ 2, ¬ IsBlaschkeOfDegree f d)
    {σ : ℂ} (hσ : σ ∈ sphere (0 : ℂ) 1) (hβ : boundaryDilation f σ < ⊤) :
    (‖nontangentialVal f σ - f 0‖ ^ 2 / (1 - ‖f 0‖ ^ 2)) *
        (1 + (‖starRingEnd ℂ (nontangentialVal f σ) * starRingEnd ℂ σ *
                ((nontangentialVal f σ - f 0) /
                  (starRingEnd ℂ (nontangentialVal f σ) - starRingEnd ℂ (f 0))) -
              hypDeriv f 0‖ ^ 2 / (1 - ‖hypDeriv f 0‖ ^ 2)) *
            (1 + ‖nontangentialVal (iterHypDiffQuot f [0, 0]) σ -
                  hypDeriv (fun z ↦ hypDiffQuot f z 0) 0‖ ^ 2 /
                (1 - ‖hypDeriv (fun z ↦ hypDiffQuot f z 0) 0‖ ^ 2))) ≤
      boundaryDilationVal f σ := by
  have hbd := multipoint_dilation_origin_left_le (k := 2) hf hmaps hnotB hσ hβ
  have h1 : nontangentialVal (iterHypDiffQuot f [0]) σ = hypDiffQuotBoundary f σ 0 := by
    rw [iterHypDiffQuot_singleton, hypDiffQuotBoundary_def]
  have h10 : iterHypDiffQuot f [0] 0 = hypDeriv f 0 := by
    rw [iterHypDiffQuot_singleton]; exact hypDiffQuot_self f 0
  have h20 : iterHypDiffQuot f [0, 0] 0 = hypDeriv (fun z ↦ hypDiffQuot f z 0) 0 := by
    rw [iterHypDiffQuot_cons, iterHypDiffQuot_singleton]; exact hypDiffQuot_self _ 0
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Finset.prod_range_succ,
    Finset.prod_range_zero, one_mul, List.replicate_zero, iterHypDiffQuot_nil,
    show List.replicate 1 (0 : ℂ) = [0] from rfl,
    show List.replicate 2 (0 : ℂ) = [0, 0] from rfl, h1, h10, h20] at hbd
  rw [hypDiffQuotBoundary_zero_eq hf hmaps hσ hβ] at hbd
  linarith

/-- Norm-only degree-`2` origin lower bound on `boundaryDilationVal f σ`. -/
theorem dilation_lower_bound_deg_two_origin_norm (hnotAut : ¬ IsDiscAut f)
    {σ : ℂ} (hσ : σ ∈ sphere (0 : ℂ) 1) (hβ : boundaryDilation f σ < ⊤) :
    ((1 - ‖f 0‖) / (1 + ‖f 0‖)) *
        (1 + ((1 - ‖hypDeriv f 0‖) / (1 + ‖hypDeriv f 0‖)) *
          (2 / (1 + ‖hypDeriv (fun z ↦ hypDiffQuot f z 0) 0‖))) ≤
      boundaryDilationVal f σ := by
  by_cases hf2 : IsBlaschkeOfDegree f 2
  · have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
    have hgAut : IsDiscAut (fun z ↦ hypDiffQuot f z 0) :=
      isBlaschkeOfDegree_one_iff_isDiscAut.mp
        ((isBlaschkeOfDegree_iff_forall_hypDiffQuot hf hmaps (by decide : 1 ≤ 2)).mp hf2 0 h0)
    have hnorm1 : ‖hypDeriv (fun z ↦ hypDiffQuot f z 0) 0‖ = 1 := by
      rw [← hypDiffQuot_self]
      exact (forall_norm_hypDiffQuot_eq_one_iff_isDiscAut hgAut.differentiableOn hgAut.mapsTo).mpr
        hgAut 0 h0 0 h0
    have hoss := (osserman_boundaryDilationVal_ge hf hmaps hσ hβ).1.trans
      (osserman_boundaryDilationVal_ge hf hmaps hσ hβ).2
    have hden : 1 + ‖hypDeriv f 0‖ ≠ 0 := by positivity
    rw [hnorm1, show ((1 - ‖f 0‖) / (1 + ‖f 0‖)) *
        (1 + ((1 - ‖hypDeriv f 0‖) / (1 + ‖hypDeriv f 0‖)) * (2 / (1 + 1))) =
        (2 / (1 + ‖hypDeriv f 0‖)) * ((1 - ‖f 0‖) / (1 + ‖f 0‖)) by field_simp [hden]; ring]
    exact hoss
  · have hnotB2 : ∀ d ≤ 2, ¬ IsBlaschkeOfDegree f d := fun d hd ↦ by
      have : d = 0 ∨ d = 1 ∨ d = 2 := by omega
      rcases this with rfl | rfl | rfl
      · exact not_isBlaschkeOfDegree_zero_of_mapsTo_ball hmaps
      · rwa [isBlaschkeOfDegree_one_iff_isDiscAut]
      · exact hf2
    have hbd := multipoint_dilation_origin_le (k := 2) hf hmaps hnotB2 hσ hβ
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Finset.prod_range_succ,
      Finset.prod_range_zero, one_mul, List.replicate_zero, iterHypDiffQuot_nil,
      List.replicate_succ, iterHypDiffQuot_cons, hypDiffQuot_self] at hbd
    have hden : 1 + ‖hypDeriv (fun z ↦ hypDiffQuot f z 0) 0‖ ≠ 0 := by positivity
    have hsimp : 1 + (1 - ‖hypDeriv (fun z ↦ hypDiffQuot f z 0) 0‖) /
        (1 + ‖hypDeriv (fun z ↦ hypDiffQuot f z 0) 0‖) =
        2 / (1 + ‖hypDeriv (fun z ↦ hypDiffQuot f z 0) 0‖) := by field_simp [hden]; ring
    have heq : ((1 - ‖f 0‖) / (1 + ‖f 0‖)) *
        (1 + ((1 - ‖hypDeriv f 0‖) / (1 + ‖hypDeriv f 0‖)) *
          (2 / (1 + ‖hypDeriv (fun z ↦ hypDiffQuot f z 0) 0‖))) =
        (1 - ‖f 0‖) / (1 + ‖f 0‖) +
          (1 - ‖f 0‖) / (1 + ‖f 0‖) * ((1 - ‖hypDeriv f 0‖) / (1 + ‖hypDeriv f 0‖)) +
          (1 - ‖f 0‖) / (1 + ‖f 0‖) * ((1 - ‖hypDeriv f 0‖) / (1 + ‖hypDeriv f 0‖)) *
            ((1 - ‖hypDeriv (fun z ↦ hypDiffQuot f z 0) 0‖) /
              (1 + ‖hypDeriv (fun z ↦ hypDiffQuot f z 0) 0‖)) := by rw [← hsimp]; ring
    linarith

/-- Degree-`2` origin-fixing lower bound on `boundaryDilationVal f σ` in terms of `f'(0)` and
`f''(0)`. -/
theorem dilation_lower_bound_deg_two_map_zero (hnotAut : ¬ IsDiscAut f)
    {σ : ℂ} (hσ : σ ∈ sphere (0 : ℂ) 1) (hβ : boundaryDilation f σ < ⊤) (hf0 : f 0 = 0) :
    1 + 2 * (1 - ‖deriv f 0‖) /
        (1 + ‖deriv f 0‖ + ‖iteratedDeriv 2 f 0‖ / (2 * (1 - ‖deriv f 0‖))) ≤
      boundaryDilationVal f σ := by
  have hbd := dilation_lower_bound_deg_two_origin_norm hf hmaps hnotAut hσ hβ
  have hhd0 : hypDeriv f 0 = deriv f 0 := by
    rw [← hypDiffQuot_self, hypDiffQuot_zero_zero_of_map_zero hf0]
  have hd_lt : ‖deriv f 0‖ < 1 := by
    rw [← hhd0, ← hypDiffQuot_self]
    exact norm_hypDiffQuot_lt_one_of_not_isDiscAut hf hmaps hnotAut
      (mem_ball_self one_pos) (mem_ball_self one_pos)
  have h1d : 0 < 1 - ‖deriv f 0‖ := sub_pos.mpr hd_lt
  have h1pd : 0 < 1 + ‖deriv f 0‖ := by positivity
  have h1d2 : 0 < 1 - ‖deriv f 0‖ ^ 2 := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hd_lt
  have hhd2 : ‖hypDeriv (fun z ↦ hypDiffQuot f z 0) 0‖ =
      ‖iteratedDeriv 2 f 0‖ / (2 * (1 - ‖deriv f 0‖ ^ 2)) := by
    rw [hypDeriv_hypDiffQuot_zero_zero hf hmaps, hf0, hhd0]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
      Complex.ofReal_one, mul_one, map_zero, zero_mul, add_zero, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr h1d2.le), norm_div, Complex.norm_ofNat]
    field_simp [h1d2.ne']
  rw [hf0, hhd0, hhd2] at hbd
  simp only [norm_zero, sub_zero, add_zero, div_one, one_mul] at hbd
  have hden1 : 1 + ‖iteratedDeriv 2 f 0‖ / (2 * (1 - ‖deriv f 0‖ ^ 2)) ≠ 0 := by positivity
  have hden2 : 1 + ‖deriv f 0‖ + ‖iteratedDeriv 2 f 0‖ / (2 * (1 - ‖deriv f 0‖)) ≠ 0 := by
    positivity
  have hrew : ((1 - ‖deriv f 0‖) / (1 + ‖deriv f 0‖)) *
      (2 / (1 + ‖iteratedDeriv 2 f 0‖ / (2 * (1 - ‖deriv f 0‖ ^ 2)))) =
      2 * (1 - ‖deriv f 0‖) /
        (1 + ‖deriv f 0‖ + ‖iteratedDeriv 2 f 0‖ / (2 * (1 - ‖deriv f 0‖))) := by
    have hfac : 1 - ‖deriv f 0‖ ^ 2 = (1 - ‖deriv f 0‖) * (1 + ‖deriv f 0‖) := by ring
    rw [hfac] at hden1 ⊢; field_simp [h1d.ne', h1pd.ne', hden1, hden2]
  rwa [hrew] at hbd

/-- Degree-`2` lower bound when `f 0 = 0` and `deriv f 0 = 0`, including the universal lower
bound `2 ≤ 1 + 2 / (1 + (1 / 2) * ‖f''(0)‖) ≤ boundaryDilationVal f σ`. -/
theorem dilation_lower_bound_deg_two_deriv_zero {σ : ℂ} (hσ : σ ∈ sphere (0 : ℂ) 1)
    (hβ : boundaryDilation f σ < ⊤) (hf0 : f 0 = 0) (hdf0 : deriv f 0 = 0) :
    2 ≤ 1 + 2 / (1 + (1 / 2) * ‖iteratedDeriv 2 f 0‖) ∧
      1 + 2 / (1 + (1 / 2) * ‖iteratedDeriv 2 f 0‖) ≤ boundaryDilationVal f σ := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hnotAut : ¬ IsDiscAut f := fun hAut ↦ by
    have h1 := (forall_norm_hypDiffQuot_eq_one_iff_isDiscAut hf hmaps).mpr hAut 0 h0 0 h0
    rw [hypDiffQuot_zero_zero_of_map_zero hf0, hdf0, norm_zero] at h1; norm_num at h1
  have hle1 : (1 / 2) * ‖iteratedDeriv 2 f 0‖ ≤ 1 := by
    have hnorm_le := norm_hypDiffQuot_le_one (differentiableOn_hypDiffQuot hf hmaps h0)
      (mapsTo_hypDiffQuot_ball hf hmaps hnotAut h0) h0 h0
    have hval := iterHypDiffQuot_two_zero_zero_of_map_zero hf hf0
    rw [iterHypDiffQuot_cons, iterHypDiffQuot_singleton] at hval; dsimp only at hval
    rw [hval, hdf0] at hnorm_le
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
      Complex.ofReal_one, mul_one, norm_div, Complex.norm_ofNat] at hnorm_le
    linarith
  have hden_pos : 0 < 1 + (1 / 2) * ‖iteratedDeriv 2 f 0‖ := by positivity
  have hge2 : (2 : ℝ) ≤ 1 + 2 / (1 + (1 / 2) * ‖iteratedDeriv 2 f 0‖) := by
    linarith [(le_div_iff₀ hden_pos).mpr (by linarith : (1 : ℝ) * _ ≤ 2)]
  have hbd := dilation_lower_bound_deg_two_map_zero hf hmaps hnotAut hσ hβ hf0
  rw [hdf0, norm_zero] at hbd
  exact ⟨hge2, (show 1 + 2 * (1 - 0) / (1 + 0 + ‖iteratedDeriv 2 f 0‖ / (2 * (1 - 0))) =
    1 + 2 / (1 + (1 / 2) * ‖iteratedDeriv 2 f 0‖) by ring) ▸ hbd⟩

/-- Norm-only degree-`3` origin lower bound on `boundaryDilationVal f σ`. -/
theorem dilation_lower_bound_deg_three_origin_norm (hnotB : ∀ d ≤ 2, ¬ IsBlaschkeOfDegree f d)
    {σ : ℂ} (hσ : σ ∈ sphere (0 : ℂ) 1) (hβ : boundaryDilation f σ < ⊤) :
    ((1 - ‖f 0‖) / (1 + ‖f 0‖)) *
        (((1 - ‖hypDeriv f 0‖) / (1 + ‖hypDeriv f 0‖)) *
            (((1 - ‖hypDeriv (fun z ↦ hypDiffQuot f z 0) 0‖) /
                (1 + ‖hypDeriv (fun z ↦ hypDiffQuot f z 0) 0‖)) *
              (2 / (1 + ‖hypDeriv (iterHypDiffQuot f [0, 0]) 0‖)) + 1) + 1) ≤
      boundaryDilationVal f σ := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hnotAut : ¬ IsDiscAut f := by
    rw [← isBlaschkeOfDegree_one_iff_isDiscAut]; exact hnotB 1 (by decide)
  by_cases hf3 : IsBlaschkeOfDegree f 3
  · have hB1 : IsBlaschkeOfDegree (iterHypDiffQuot f [0, 0]) 1 := by
      rw [isBlaschkeOfDegree_iterHypDiffQuot_iff hf hmaps hnotB
        (by simp : ∀ u ∈ ([0, 0] : List ℂ), u ∈ ball (0 : ℂ) 1) (by simp) 1]
      simpa using hf3
    have hgAut : IsDiscAut (iterHypDiffQuot f [0, 0]) := isBlaschkeOfDegree_one_iff_isDiscAut.mp hB1
    have hnorm1 : ‖hypDeriv (iterHypDiffQuot f [0, 0]) 0‖ = 1 := by
      rw [← hypDiffQuot_self]
      exact (forall_norm_hypDiffQuot_eq_one_iff_isDiscAut hgAut.differentiableOn hgAut.mapsTo).mpr
        hgAut 0 h0 0 h0
    have hden : 1 + ‖hypDeriv (fun z ↦ hypDiffQuot f z 0) 0‖ ≠ 0 := by positivity
    rw [hnorm1, show ((1 - ‖f 0‖) / (1 + ‖f 0‖)) *
        (((1 - ‖hypDeriv f 0‖) / (1 + ‖hypDeriv f 0‖)) *
            (((1 - ‖hypDeriv (fun z ↦ hypDiffQuot f z 0) 0‖) /
                (1 + ‖hypDeriv (fun z ↦ hypDiffQuot f z 0) 0‖)) * (2 / (1 + 1)) + 1) + 1) =
        ((1 - ‖f 0‖) / (1 + ‖f 0‖)) *
          (1 + ((1 - ‖hypDeriv f 0‖) / (1 + ‖hypDeriv f 0‖)) *
            (2 / (1 + ‖hypDeriv (fun z ↦ hypDiffQuot f z 0) 0‖))) by field_simp [hden]; ring]
    exact dilation_lower_bound_deg_two_origin_norm hf hmaps hnotAut hσ hβ
  · have hnotB3 : ∀ d ≤ 3, ¬ IsBlaschkeOfDegree f d := fun d hd ↦
      (Nat.lt_or_eq_of_le hd).elim (fun hlt ↦ hnotB d (Nat.lt_succ_iff.mp hlt)) (· ▸ hf3)
    have hbd := multipoint_dilation_origin_le (k := 3) hf hmaps hnotB3 hσ hβ
    have h2 : (fun z ↦ hypDiffQuot (fun w ↦ hypDiffQuot f w 0) z 0) = iterHypDiffQuot f [0, 0] := by
      rw [iterHypDiffQuot_cons, iterHypDiffQuot_singleton]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Finset.prod_range_succ,
      Finset.prod_range_zero, one_mul, List.replicate_zero, iterHypDiffQuot_nil,
      List.replicate_succ, iterHypDiffQuot_cons, hypDiffQuot_self] at hbd
    rw [h2] at hbd
    have hden : 1 + ‖hypDeriv (iterHypDiffQuot f [0, 0]) 0‖ ≠ 0 := by positivity
    have hsimp : 1 + (1 - ‖hypDeriv (iterHypDiffQuot f [0, 0]) 0‖) /
        (1 + ‖hypDeriv (iterHypDiffQuot f [0, 0]) 0‖) =
        2 / (1 + ‖hypDeriv (iterHypDiffQuot f [0, 0]) 0‖) := by field_simp [hden]; ring
    have heq : ((1 - ‖f 0‖) / (1 + ‖f 0‖)) *
        (((1 - ‖hypDeriv f 0‖) / (1 + ‖hypDeriv f 0‖)) *
            (((1 - ‖hypDeriv (fun z ↦ hypDiffQuot f z 0) 0‖) /
                (1 + ‖hypDeriv (fun z ↦ hypDiffQuot f z 0) 0‖)) *
              (2 / (1 + ‖hypDeriv (iterHypDiffQuot f [0, 0]) 0‖)) + 1) + 1) =
        (1 - ‖f 0‖) / (1 + ‖f 0‖) +
          (1 - ‖f 0‖) / (1 + ‖f 0‖) * ((1 - ‖hypDeriv f 0‖) / (1 + ‖hypDeriv f 0‖)) +
          (1 - ‖f 0‖) / (1 + ‖f 0‖) * ((1 - ‖hypDeriv f 0‖) / (1 + ‖hypDeriv f 0‖)) *
            ((1 - ‖hypDeriv (fun z ↦ hypDiffQuot f z 0) 0‖) /
              (1 + ‖hypDeriv (fun z ↦ hypDiffQuot f z 0) 0‖)) +
          (1 - ‖f 0‖) / (1 + ‖f 0‖) * ((1 - ‖hypDeriv f 0‖) / (1 + ‖hypDeriv f 0‖)) *
            ((1 - ‖hypDeriv (fun z ↦ hypDiffQuot f z 0) 0‖) /
              (1 + ‖hypDeriv (fun z ↦ hypDiffQuot f z 0) 0‖)) *
            ((1 - ‖hypDeriv (iterHypDiffQuot f [0, 0]) 0‖) /
              (1 + ‖hypDeriv (iterHypDiffQuot f [0, 0]) 0‖)) := by rw [← hsimp]; ring
    linarith

end SmallDegreeExamples

end Papers.arxiv_2101_03559

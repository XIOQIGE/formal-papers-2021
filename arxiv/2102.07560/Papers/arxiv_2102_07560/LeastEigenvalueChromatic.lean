module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Rajesh Kannan, Navish Kumar,
   Shivaramakrishna Pragada, "Bounds for the extremal eigenvalues of gain Laplacian matrices",
   arXiv:2102.07560, https://arxiv.org/abs/2102.07560, DOI:
   https://doi.org/10.1016/j.laa.2021.05.009. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_07560.PrelimGraph
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Chromatic-Number Gain Bounds for the Least Eigenvalue

Formalizes Section 4 (`\label{sec:least-eig-bounds}`, `lines 226–408`) of M. Rajesh Kannan,
Navish Kumar, and Shivaramakrishna Pragada, *Bounds for the extremal eigenvalues of gain Laplacian
matrices* (`Extremal-eig-lap-03-05.tex`, `arXiv:2102.07560`).

## Main declarations

All declarations live in `namespace Papers.«arxiv-2102.07560»`.

- **Definition 4.1 (`\label{def:a-theta-phi}`)**: `aTheta`, `aTheta_def`, `aGain`, `aGain_def`,
  `bGain`, `bGain_def`, `aTheta_sub_one`, `aTheta_nonneg`, `aTheta_le_two`, `aGain_nonneg`,
  `aGain_le_two`, `bGain_nonneg`, `bGain_le_two`, `aGain_eq_symm`, `bGain_eq_one_of_im_eq_zero`.
- **Switching non-invariance witness on $K_3$ (`lines 230–257`)**:
  `completeGraph_fin_three_switching_aGain`.
- **Chromatic test-vector identity and Lemma 4.1 (`\label{chromres-5}`)**: `colorClassTestVec`,
  `colorClassTestVec_def`, `sum_norm_sq_colorClassTestVec`,
  `re_dotProduct_star_lapMatrix_mulVec_colorClassTestVec`,
  `minLapEigenvalue_le_chromatic_cos`, `minLapEigenvalue_le_chromatic_aTheta_of_im_eq_zero`.
- **Corollary 4.2 (`\label{chromres-1}`)**: `cor42Bound`, `cor42Bound_def`,
  `minLapEigenvalue_le_chromatic_real`.
- **Theorem 4.3 (`\label{chromres-2}`) and Corollary 4.4 (`lines 346–349`, signless)**:
  `chromaticOptBound`, `chromaticOptBound_def`, `chromatic_opt_le_cor42Bound`,
  `minLapEigenvalue_le_chromatic_opt`, `minLapEigenvalue_negOne_le_chromatic`.
- **Theorem 4.5 (`\label{chro-ima}`) and Remark 4.1 (`lines 403–408`)**:
  `chromaticReImBound`, `chromaticReImBound_def`,
  `chromaticReImBound_eq_chromaticOptBound_of_bGain_eq_one`,
  `minLapEigenvalue_le_chromatic_re_im_of_bGain_eq_one`,
  `minLapEigenvalue_le_chromatic_re_im_of_im_eq_zero`, `cor42Bound_zero`,
  `chromatic_opt_le_cor42Bound_zero`.

## Source correspondence

Corresponds to `Extremal-eig-lap-03-05.tex`, Section 4
(`lines 226–408`): Definition 4.1 (`\label{def:a-theta-phi}`, `lines 226–228`), $K_3$ switching
witness (`lines 230–257`), Lemma 4.1 (`\label{chromres-5}`, `lines 261–308`), Corollary 4.2
(`\label{chromres-1}`, `lines 312–318`), Theorem 4.3 (`\label{chromres-2}`, `lines 321–329`),
Corollary 4.4 (`lines 346–349`), Theorem 4.5 (`\label{chro-ima}`, `lines 357–363`), and
Remark 4.1 (`lines 403–408`).

## Formalization notes

- In Lemma 4.1 (`\label{chromres-5}`, `lines 261–308`), summing the single-class inequality over
  all color classes cancels the imaginary parts of `φ(u, v)` and `φ(v, u) = φ(u, v)⁻¹`, producing
  `(a(Φ) - 1) cos θ` rather than `a_θ(Φ) - 1`. The verbatim `a_θ(Φ)` bound fails on complex gain
  graphs with nonzero imaginary part (e.g., on `(K_3, (-1).switch ![1, i, -1])` at `γ = 1`,
  `θ = π/2`, where `λ_1 = 1 > 8/9`); `minLapEigenvalue_le_chromatic_cos` gives the repaired
  general bound and `minLapEigenvalue_le_chromatic_aTheta_of_im_eq_zero` recovers the verbatim
  statement when all gains are real.
- Consequently, Theorem 4.5 (`\label{chro-ima}`, `lines 357–363`) also fails for general complex
  unit gains when `b(Φ) ≠ 1` (e.g., on `(K_3, (-1).switch ![1, i, -1])`, where
  `λ_1 = 1 > (11 - √41)/6`); `minLapEigenvalue_le_chromatic_re_im_of_bGain_eq_one` and
  `minLapEigenvalue_le_chromatic_re_im_of_im_eq_zero` formalize the repaired statements under
  `b(Φ) = 1` and real gains, where `chromaticReImBound` equals `chromaticOptBound`.
-/

public section

namespace Papers.arxiv_2102_07560

open scoped Matrix
open SimpleGraph SimpleGraph.UnitGain

/-! ### 1. Gain Averages `aTheta`, `aGain`, and `bGain` -/

section GainHelpers

variable {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]

private lemma adjMatrix_conjTranspose_apply (φ : G.UnitGain) (u v : V) :
    φ.adjMatrix v u = star (φ.adjMatrix u v) := by
  have h := congr_arg (fun M : Matrix V V ℂ ↦ M v u) φ.isHermitian_adjMatrix.eq
  simpa [Matrix.conjTranspose_apply] using h.symm

private lemma adjMatrix_conj_re (φ : G.UnitGain) {u v : V} :
    (φ.adjMatrix v u).re = (φ.adjMatrix u v).re := by
  rw [adjMatrix_conjTranspose_apply, Complex.star_def, Complex.conj_re]

private lemma adjMatrix_conj_im (φ : G.UnitGain) {u v : V} :
    (φ.adjMatrix v u).im = -(φ.adjMatrix u v).im := by
  rw [adjMatrix_conjTranspose_apply, Complex.star_def, Complex.conj_im]

private lemma re_adjMatrix_mul_exp (φ : G.UnitGain) (i j : V) (θ : ℝ) :
    (φ.adjMatrix i j * Complex.exp (θ * Complex.I)).re =
      (φ.adjMatrix i j).re * Real.cos θ - (φ.adjMatrix i j).im * Real.sin θ := by
  rw [Complex.exp_ofReal_mul_I, Complex.mul_re]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im, Complex.mul_im]
  ring

private lemma exp_zero_mul_I : Complex.exp (((0 : ℝ) : ℂ) * Complex.I) = 1 := by
  rw [Complex.ofReal_zero, zero_mul, Complex.exp_zero]

private lemma norm_adjMatrix_mul_exp_of_adj (φ : G.UnitGain) {i j : V} (hij : G.Adj i j)
    (θ : ℝ) : ‖φ.adjMatrix i j * Complex.exp (θ * Complex.I)‖ = 1 := by
  rw [φ.adjMatrix_apply_of_adj hij, norm_mul, Circle.norm_coe, Complex.norm_exp_ofReal_mul_I,
    mul_one]

private lemma sum_neighborFinset_eq_ite [Fintype V] (g : V → V → ℝ) :
    (∑ u : V, ∑ v ∈ G.neighborFinset u, g u v) =
      ∑ u : V, ∑ v : V, if G.Adj u v then g u v else 0 :=
  Finset.sum_congr rfl fun u _ ↦ by
    rw [← Finset.sum_filter]; congr 1; ext v; simp [SimpleGraph.mem_neighborFinset]

end GainHelpers

section GainAverages

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The phase-rotated average gain deviation `a_θ(Φ)` over ordered adjacent pairs `i < j`
(evaluating to `0` by totalized real division when `G.edgeFinset` is empty). -/
noncomputable def aTheta (φ : G.UnitGain) (θ : ℝ) : ℝ :=
  (∑ i : V, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j ∧ G.Adj i j),
    (1 - (φ.adjMatrix i j * Complex.exp (θ * Complex.I)).re)) / (G.edgeFinset.card : ℝ)

/-- Definitional expansion of `aTheta`. -/
theorem aTheta_def (φ : G.UnitGain) (θ : ℝ) :
    aTheta φ θ =
      (∑ i : V, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j ∧ G.Adj i j),
        (1 - (φ.adjMatrix i j * Complex.exp (θ * Complex.I)).re)) /
          (G.edgeFinset.card : ℝ) := by rfl

/-- The real-part gain average `a(Φ) = a_0(Φ)`. -/
noncomputable def aGain (φ : G.UnitGain) : ℝ := aTheta φ 0

/-- Definitional expansion of `aGain`. -/
theorem aGain_def (φ : G.UnitGain) : aGain φ = aTheta φ 0 := by rfl

/-- The imaginary-part gain average `b(Φ) = a_{-π/2}(Φ)`. -/
noncomputable def bGain (φ : G.UnitGain) : ℝ := aTheta φ (-Real.pi / 2)

/-- Definitional expansion of `bGain`. -/
theorem bGain_def (φ : G.UnitGain) : bGain φ = aTheta φ (-Real.pi / 2) := by rfl

private lemma sum_adj_eq_two_mul_sum_lt (f : V → V → ℝ)
    (hf : ∀ {u v : V}, G.Adj u v → f u v = f v u) :
    (∑ i : V, ∑ j : V, if G.Adj i j then f i j else 0) =
      2 * ∑ i : V, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j ∧ G.Adj i j), f i j := by
  have hsum : (∑ i : V, ∑ j : V, if G.Adj i j then f i j else 0) =
      (∑ i : V, ∑ j : V, if i < j ∧ G.Adj i j then f i j else 0) +
      (∑ i : V, ∑ j : V, if j < i ∧ G.Adj j i then f j i else 0) := by
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases h : G.Adj i j
    · rcases lt_trichotomy i j with hij | rfl | hji
      · simp [h, hij, lt_asymm hij]
      · exact absurd rfl h.ne
      · simp [h, h.symm, hji, lt_asymm hji, hf h]
    · simp [h, show ¬ G.Adj j i from fun h' ↦ h h'.symm]
  rw [hsum, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun i j ↦ if j < i ∧ G.Adj j i then f j i else 0), ← two_mul]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_filter _ _).symm

private lemma sum_lt_one_eq_card :
    (∑ i : V, ∑ _j ∈ Finset.univ.filter (fun j ↦ i < j ∧ G.Adj i j), (1 : ℝ)) =
      (G.edgeFinset.card : ℝ) := by
  have h2 := sum_adj_eq_two_mul_sum_lt (G := G) (fun _ _ ↦ (1 : ℝ)) (fun _ ↦ rfl)
  have hdeg : (∑ i : V, ∑ _j : V, if G.Adj i _j then (1 : ℝ) else 0) =
      2 * (G.edgeFinset.card : ℝ) := by
    rw [← sum_neighborFinset_eq_ite (G := G)]
    simp only [Finset.sum_const, G.card_neighborFinset_eq_degree, nsmul_eq_mul, mul_one]
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  linarith

private lemma sum_lt_one_sub_re_eq (φ : G.UnitGain) :
    (∑ i : V, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j ∧ G.Adj i j),
        (1 - (φ.adjMatrix i j).re)) = (G.edgeFinset.card : ℝ) * aGain φ := by
  by_cases he : G.edgeFinset.Nonempty
  · rw [aGain_def, aTheta_def, mul_div_cancel₀ _ (Nat.cast_pos.mpr (Finset.card_pos.mpr he)).ne']
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
      rw [exp_zero_mul_I, mul_one]
  · rw [Finset.not_nonempty_iff_eq_empty] at he
    rw [aGain_def, aTheta_def, he, Finset.card_empty, Nat.cast_zero, div_zero, zero_mul]
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j hj ↦ ?_
    have hmem : s(i, j) ∈ G.edgeFinset := (G.mem_edgeFinset).mpr (Finset.mem_filter.mp hj).2.2
    rw [he] at hmem; simp at hmem

private lemma sum_adj_one_sub_re_eq (φ : G.UnitGain) :
    (∑ u : V, ∑ v : V, if G.Adj u v then (1 - (φ.adjMatrix u v).re) else 0) =
      2 * (G.edgeFinset.card : ℝ) * aGain φ := by
  rw [sum_adj_eq_two_mul_sum_lt (G := G) (fun u v ↦ 1 - (φ.adjMatrix u v).re)
    (fun {u v} _ ↦ by rw [adjMatrix_conj_re]), sum_lt_one_sub_re_eq, mul_assoc]

/-- Rotation identity expressing `a_θ(Φ) - 1` as a linear combination of `a(Φ) - 1` and
`b(Φ) - 1` when `G` has at least one edge. -/
theorem aTheta_sub_one (φ : G.UnitGain) (he : G.edgeFinset.Nonempty) (θ : ℝ) :
    aTheta φ θ - 1 = Real.cos θ * (aGain φ - 1) - Real.sin θ * (bGain φ - 1) := by
  have hm_ne : (G.edgeFinset.card : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (Finset.card_pos.mpr he)).ne'
  have hb : (G.edgeFinset.card : ℝ) * bGain φ =
      ∑ i : V, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j ∧ G.Adj i j),
        (1 - (φ.adjMatrix i j).im) := by
    rw [bGain_def, aTheta_def, mul_div_cancel₀ _ hm_ne]
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [re_adjMatrix_mul_exp, neg_div, Real.cos_neg, Real.cos_pi_div_two, Real.sin_neg,
      Real.sin_pi_div_two]
    ring
  have hθ : (G.edgeFinset.card : ℝ) * aTheta φ θ =
      ∑ i : V, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j ∧ G.Adj i j),
        (1 - (φ.adjMatrix i j).re * Real.cos θ + (φ.adjMatrix i j).im * Real.sin θ) := by
    rw [aTheta_def, mul_div_cancel₀ _ hm_ne]
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [re_adjMatrix_mul_exp]; ring
  have hone := sum_lt_one_eq_card (G := G)
  have hsum : (G.edgeFinset.card : ℝ) * aTheta φ θ - (G.edgeFinset.card : ℝ) =
      Real.cos θ * ((G.edgeFinset.card : ℝ) * aGain φ - (G.edgeFinset.card : ℝ)) -
        Real.sin θ * ((G.edgeFinset.card : ℝ) * bGain φ - (G.edgeFinset.card : ℝ)) := by
    rw [hθ, ← sum_lt_one_sub_re_eq φ, hb, ← hone]
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  exact mul_left_cancel₀ hm_ne (by linear_combination hsum)

/-- Nonnegativity of `aTheta`. -/
theorem aTheta_nonneg (φ : G.UnitGain) (θ : ℝ) : 0 ≤ aTheta φ θ := by
  rw [aTheta_def]
  refine div_nonneg (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j hj ↦ ?_)
    (Nat.cast_nonneg _)
  have hre := (Complex.re_le_norm _).trans_eq
    (norm_adjMatrix_mul_exp_of_adj φ (Finset.mem_filter.mp hj).2.2 θ)
  linarith

/-- Upper bound `a_θ(Φ) ≤ 2`. -/
theorem aTheta_le_two (φ : G.UnitGain) (θ : ℝ) : aTheta φ θ ≤ 2 := by
  rw [aTheta_def]
  by_cases he : G.edgeFinset.Nonempty
  · have hm_pos : (0 : ℝ) < (G.edgeFinset.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr he)
    rw [div_le_iff₀ hm_pos, ← sum_lt_one_eq_card (G := G), Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have h := Complex.abs_re_le_norm (φ.adjMatrix i j * Complex.exp (θ * Complex.I))
    rw [norm_adjMatrix_mul_exp_of_adj φ (Finset.mem_filter.mp hj).2.2 θ] at h
    linarith [(abs_le.mp h).1]
  · rw [Finset.not_nonempty_iff_eq_empty] at he; simp [he]

/-- Nonnegativity of `aGain`. -/
theorem aGain_nonneg (φ : G.UnitGain) : 0 ≤ aGain φ := aTheta_nonneg φ 0

/-- Upper bound `a(Φ) ≤ 2`. -/
theorem aGain_le_two (φ : G.UnitGain) : aGain φ ≤ 2 := aTheta_le_two φ 0

/-- Nonnegativity of `bGain`. -/
theorem bGain_nonneg (φ : G.UnitGain) : 0 ≤ bGain φ := aTheta_nonneg φ (-Real.pi / 2)

/-- Upper bound `b(Φ) ≤ 2`. -/
theorem bGain_le_two (φ : G.UnitGain) : bGain φ ≤ 2 := aTheta_le_two φ (-Real.pi / 2)

/-- Ordering-independent symmetric dart formula for `aGain`:
`a(Φ) = (∑ d : G.Dart, (1 - Re(φ d))) / (2 m)`. -/
theorem aGain_eq_symm (φ : G.UnitGain) :
    aGain φ = (∑ d : G.Dart, (1 - (φ.ofAdj d.adj : ℂ).re)) / (2 * (G.edgeFinset.card : ℝ)) := by
  have hdart : (∑ u : V, ∑ v : V, if G.Adj u v then (1 - (φ.adjMatrix u v).re) else 0) =
      ∑ d : G.Dart, (1 - (φ.ofAdj d.adj : ℂ).re) := by
    rw [← Fintype.sum_prod_type', ← Finset.sum_filter]
    refine Finset.sum_bij' (fun p hp ↦ ⟨p, (Finset.mem_filter.mp hp).2⟩)
      (fun d _ ↦ (d.fst, d.snd)) (fun _ _ ↦ Finset.mem_univ _)
      (fun d _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, d.adj⟩) (fun _ _ ↦ rfl)
      (fun d _ ↦ by cases d; rfl) fun p hp ↦ by
        rw [φ.adjMatrix_apply_of_adj (Finset.mem_filter.mp hp).2]
  have h2 := (sum_adj_one_sub_re_eq φ).symm.trans hdart
  by_cases hm : (G.edgeFinset.card : ℝ) = 0
  · rw [aGain_def, aTheta_def, hm, div_zero, mul_zero, div_zero]
  · rw [← h2]; field_simp [hm]

/-- When all edge gains are real (`Im(φ(u, v)) = 0`), `b(Φ) = 1`. -/
theorem bGain_eq_one_of_im_eq_zero (φ : G.UnitGain) (he : G.edgeFinset.Nonempty)
    (him : ∀ {u v : V} (h : G.Adj u v), (φ.ofAdj h : ℂ).im = 0) : bGain φ = 1 := by
  have hm_pos : (0 : ℝ) < (G.edgeFinset.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr he)
  rw [bGain_def, aTheta_def, div_eq_one_iff_eq hm_pos.ne', ← sum_lt_one_eq_card (G := G)]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
  have hij : G.Adj i j := (Finset.mem_filter.mp hj).2.2
  rw [re_adjMatrix_mul_exp, φ.adjMatrix_apply_of_adj hij, him hij, neg_div, Real.cos_neg,
    Real.cos_pi_div_two]
  ring

end GainAverages

/-! ### 2. `K₃` Switching Non-Invariance Example -/

section SwitchingExample

/-- Switching `(K₃, 1)` by `![1, 1, -1]` produces a switching-equivalent gain graph whose
real-part gain average jumps from `a(Φ₁) = 0` to `a(Φ₂) = 4 / 3`. -/
theorem completeGraph_fin_three_switching_aGain :
    (1 : (⊤ : SimpleGraph (Fin 3)).UnitGain).IsSwitchingEquiv
        ((1 : (⊤ : SimpleGraph (Fin 3)).UnitGain).switch (![1, 1, -1] : Fin 3 → Circle)) ∧
      aGain (1 : (⊤ : SimpleGraph (Fin 3)).UnitGain) = 0 ∧
      aGain ((1 : (⊤ : SimpleGraph (Fin 3)).UnitGain).switch
        (![1, 1, -1] : Fin 3 → Circle)) = 4 / 3 := by
  let φ₁ : (⊤ : SimpleGraph (Fin 3)).UnitGain := 1
  let ζ : Fin 3 → Circle := ![1, 1, -1]
  let φ₂ : (⊤ : SimpleGraph (Fin 3)).UnitGain := φ₁.switch ζ
  have hcard : (⊤ : SimpleGraph (Fin 3)).edgeFinset.card = 3 := by
    rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]; decide
  have h1 : aGain φ₁ = 0 := by
    rw [aGain_def, aTheta_def, hcard]
    have hz : (∑ i : Fin 3, ∑ j ∈ Finset.univ.filter
        (fun j ↦ i < j ∧ (⊤ : SimpleGraph (Fin 3)).Adj i j),
        (1 - (φ₁.adjMatrix i j * Complex.exp ((0 : ℝ) * Complex.I)).re)) = 0 :=
      Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ hj ↦ by
        rw [exp_zero_mul_I, mul_one, φ₁.adjMatrix_apply_of_adj (Finset.mem_filter.mp hj).2.2]
        simp [φ₁]
    rw [hz, zero_div]
  have h2 : aGain φ₂ = 4 / 3 := by
    rw [aGain_def, aTheta_def, hcard]
    have h01 : (⊤ : SimpleGraph (Fin 3)).Adj 0 1 := by decide
    have h02 : (⊤ : SimpleGraph (Fin 3)).Adj 0 2 := by decide
    have h12 : (⊤ : SimpleGraph (Fin 3)).Adj 1 2 := by decide
    have hfilt : ∀ i : Fin 3,
        (∑ j ∈ Finset.univ.filter (fun j ↦ i < j ∧ (⊤ : SimpleGraph (Fin 3)).Adj i j),
          (1 - (φ₂.adjMatrix i j * Complex.exp ((0 : ℝ) * Complex.I)).re)) =
        ∑ j : Fin 3, if i < j then (1 - (φ₂.adjMatrix i j).re) else 0 := fun i ↦ by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [exp_zero_mul_I, mul_one]
      by_cases hij : i < j <;> simp [hij, SimpleGraph.top_adj, ne_of_lt]
    simp_rw [hfilt, Fin.sum_univ_three]
    simp only [Fin.isValue, show ¬ ((0 : Fin 3) < 0) by decide, show (0 : Fin 3) < 1 by decide,
      show (0 : Fin 3) < 2 by decide, show ¬ ((1 : Fin 3) < 0) by decide,
      show ¬ ((1 : Fin 3) < 1) by decide, show (1 : Fin 3) < 2 by decide,
      show ¬ ((2 : Fin 3) < 0) by decide, show ¬ ((2 : Fin 3) < 1) by decide,
      show ¬ ((2 : Fin 3) < 2) by decide, ↓reduceIte, zero_add, add_zero,
      φ₂.adjMatrix_apply_of_adj h01, φ₂.adjMatrix_apply_of_adj h02,
      φ₂.adjMatrix_apply_of_adj h12]
    have hre : ∀ {a b : Fin 3} (h : (⊤ : SimpleGraph (Fin 3)).Adj a b) (c : Circle),
        φ₂.ofAdj h = c → ((φ₂.ofAdj h : Circle) : ℂ).re = (c : ℂ).re :=
      fun _ _ heq ↦ congrArg (fun z : Circle ↦ (z : ℂ).re) heq
    rw [hre h01 1 (by dsimp [φ₂, φ₁]; change (1 : Circle)⁻¹ * 1 * 1 = 1; simp),
      hre h02 (-1) (by dsimp [φ₂, φ₁]; change (1 : Circle)⁻¹ * 1 * (-1) = -1; simp),
      hre h12 (-1) (by dsimp [φ₂, φ₁]; change (1 : Circle)⁻¹ * 1 * (-1) = -1; simp),
      Circle.coe_one, Circle.coe_neg, Circle.coe_one]
    norm_num
  exact ⟨⟨ζ, rfl⟩, h1, h2⟩

end SwitchingExample

/-! ### 3. Color-Class Test Vector Identity and Repaired Chromatic Lemma -/

section ChromaticLemma

variable {V : Type*} {G : SimpleGraph V}

/-- Color-class test vector assigning `γ` on color class `k` (`c v = k`) and `e^{iθ}` outside
color class `k`. -/
noncomputable def colorClassTestVec {ι : Type*} [DecidableEq ι] (c : G.Coloring ι) (k : ι)
    (γ θ : ℝ) (v : V) : ℂ :=
  if c v = k then (γ : ℂ) else Complex.exp (θ * Complex.I)

/-- Definitional expansion of `colorClassTestVec`. -/
theorem colorClassTestVec_def {ι : Type*} [DecidableEq ι] (c : G.Coloring ι) (k : ι)
    (γ θ : ℝ) (v : V) :
    colorClassTestVec c k γ θ v = if c v = k then (γ : ℂ) else Complex.exp (θ * Complex.I) := by
  rfl

/-- Squared Euclidean norm of `colorClassTestVec c k γ θ` summed over all vertices. -/
theorem sum_norm_sq_colorClassTestVec {ι : Type*} [Fintype V] [DecidableEq ι]
    (c : G.Coloring ι) (k : ι) (γ θ : ℝ) :
    ∑ v : V, ‖colorClassTestVec c k γ θ v‖ ^ 2 =
      (γ ^ 2 - 1) * ((Finset.univ.filter fun v : V ↦ c v = k).card : ℝ) +
        (Fintype.card V : ℝ) := by
  have hterm : ∀ v : V,
      ‖colorClassTestVec c k γ θ v‖ ^ 2 = (if c v = k then γ ^ 2 - 1 else 0) + 1 := fun v ↦ by
    rw [colorClassTestVec_def]
    split_ifs
    · rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]; ring
    · rw [Complex.norm_exp_ofReal_mul_I]; ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]

private lemma norm_sub_sq_of_unit (γ : ℝ) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖(γ : ℂ) - z‖ ^ 2 = (γ - 1) ^ 2 + 2 * γ * (1 - z.re) := by
  have hnsq : z.re ^ 2 + z.im ^ 2 = 1 := by
    have h := congrArg (· ^ 2) hz
    rw [one_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h; linarith
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, zero_sub,
    mul_neg, neg_mul]
  linear_combination hnsq

private lemma norm_exp_sub_mul_exp_sq (θ : ℝ) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖Complex.exp (θ * Complex.I) - z * Complex.exp (θ * Complex.I)‖ ^ 2 = 2 * (1 - z.re) := by
  have hid : Complex.exp (θ * Complex.I) - z * Complex.exp (θ * Complex.I) =
      Complex.exp (θ * Complex.I) * ((1 : ℂ) - z) := by ring
  rw [hid, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
    ← Complex.ofReal_one, norm_sub_sq_of_unit 1 hz]; ring

private lemma sum_colorClass_adj {ι : Type*} [Fintype V] [DecidableEq ι] (G : SimpleGraph V)
    [DecidableRel G.Adj] (c : G.Coloring ι) (k : ι) (g : V → V → ℝ) :
    (∑ u : V, ∑ v : V, if c u = k then (if G.Adj u v then g u v else 0) else 0) =
      ∑ u ∈ Finset.univ.filter fun u : V ↦ c u = k, ∑ v ∈ G.neighborFinset u, g u v := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  by_cases hu : c u = k
  · simp only [hu, ↓reduceIte, ← Finset.sum_filter]
    congr 1; ext v; simp [SimpleGraph.mem_neighborFinset]
  · simp [hu]

/-- Exact single-color-class gain Laplacian quadratic-form identity for `colorClassTestVec`. -/
theorem re_dotProduct_star_lapMatrix_mulVec_colorClassTestVec {ι : Type*} [Fintype V]
    [DecidableEq V] [LinearOrder V] [DecidableEq ι] [DecidableRel G.Adj] (φ : G.UnitGain)
    (c : G.Coloring ι) (k : ι) (γ θ : ℝ) :
    (star (colorClassTestVec c k γ θ) ⬝ᵥ
        (φ.lapMatrix *ᵥ colorClassTestVec c k γ θ)).re =
      (γ - 1) ^ 2 *
          (∑ u ∈ Finset.univ.filter fun u : V ↦ c u = k, (G.degree u : ℝ)) +
        2 * γ *
          ∑ u ∈ Finset.univ.filter fun u : V ↦ c u = k,
            ∑ v ∈ G.neighborFinset u,
              (1 - (φ.adjMatrix u v * Complex.exp (θ * Complex.I)).re) -
        2 *
          ∑ u ∈ Finset.univ.filter fun u : V ↦ c u = k,
            ∑ v ∈ G.neighborFinset u, (1 - (φ.adjMatrix u v).re) +
        2 * (G.edgeFinset.card : ℝ) * aGain φ := by
  let x := colorClassTestVec c k γ θ
  let f₁ : V → V → ℝ := fun u v ↦ if G.Adj u v then
    (γ - 1) ^ 2 + 2 * γ * (1 - (φ.adjMatrix u v * Complex.exp (θ * Complex.I)).re) else 0
  let f₂ : V → V → ℝ := fun u v ↦ if G.Adj u v then 2 * (1 - (φ.adjMatrix u v).re) else 0
  have hpt : ∀ u v : V,
      (if h : G.Adj u v then ‖x u - (φ.ofAdj h : ℂ) * x v‖ ^ 2 else 0) =
        (if c u = k then f₁ u v - f₂ u v else 0) +
          (if c v = k then f₁ v u - f₂ v u else 0) + f₂ u v := fun u v ↦ by
    by_cases h : G.Adj u v
    · by_cases hu : c u = k
      · have hv : c v ≠ k := fun hvk ↦ c.valid h (hu.trans hvk.symm)
        simp only [h, hu, hv, ↓reduceDIte, ↓reduceIte, add_zero, sub_add_cancel]
        have hx : x u = (γ : ℂ) ∧ x v = Complex.exp (θ * Complex.I) := by
          simp [x, colorClassTestVec_def, hu, hv]
        rw [hx.1, hx.2, ← φ.adjMatrix_apply_of_adj h,
          norm_sub_sq_of_unit γ (norm_adjMatrix_mul_exp_of_adj φ h θ)]
        simp only [f₁, h, ↓reduceIte]
      · by_cases hv : c v = k
        · simp only [h, hu, hv, ↓reduceDIte, ↓reduceIte, zero_add]
          have hsym : f₂ v u = f₂ u v := by
            simp only [f₂, h, h.symm, ↓reduceIte, adjMatrix_conj_re]
          rw [← hsym, sub_add_cancel, ← edgeDiffNormSq_mk_of_adj φ x h, Sym2.eq_swap,
            edgeDiffNormSq_mk_of_adj φ x h.symm]
          have hx : x v = (γ : ℂ) ∧ x u = Complex.exp (θ * Complex.I) := by
            simp [x, colorClassTestVec_def, hu, hv]
          rw [hx.1, hx.2, ← φ.adjMatrix_apply_of_adj h.symm,
            norm_sub_sq_of_unit γ (norm_adjMatrix_mul_exp_of_adj φ h.symm θ)]
          simp only [f₁, h.symm, ↓reduceIte]
        · simp only [h, hu, hv, ↓reduceDIte, ↓reduceIte, zero_add, add_zero]
          have hx : x u = Complex.exp (θ * Complex.I) ∧ x v = Complex.exp (θ * Complex.I) := by
            simp [x, colorClassTestVec_def, hu, hv]
          rw [hx.1, hx.2, norm_exp_sub_mul_exp_sq θ (Circle.norm_coe (φ.ofAdj h))]
          simp only [f₂, h, φ.adjMatrix_apply_of_adj h, ↓reduceIte]
    · simp [f₁, f₂, h, show ¬ G.Adj v u from fun hadj ↦ h hadj.symm]
  have hsum :
      (∑ u : V, ∑ v : V, if h : G.Adj u v then ‖x u - (φ.ofAdj h : ℂ) * x v‖ ^ 2 else 0) =
        2 * (∑ u : V, ∑ v : V, if c u = k then f₁ u v else 0) -
          2 * (∑ u : V, ∑ v : V, if c u = k then f₂ u v else 0) + ∑ u : V, ∑ v : V, f₂ u v := by
    have h1 := Finset.sum_congr rfl fun u (_ : u ∈ Finset.univ) ↦
      Finset.sum_congr rfl fun v (_ : v ∈ Finset.univ) ↦ hpt u v
    simp_rw [Finset.sum_add_distrib] at h1
    rw [h1, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun u v ↦ if c v = k then f₁ v u - f₂ v u else 0), ← two_mul]
    have hsub : (∑ u : V, ∑ v : V, if c u = k then f₁ u v - f₂ u v else 0) =
        (∑ u : V, ∑ v : V, if c u = k then f₁ u v else 0) -
          ∑ u : V, ∑ v : V, if c u = k then f₂ u v else 0 := by
      simp_rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
    rw [hsub]; ring
  have hf1_eq : (∑ u : V, ∑ v : V, if c u = k then f₁ u v else 0) =
      (γ - 1) ^ 2 * (∑ u ∈ Finset.univ.filter fun u : V ↦ c u = k, (G.degree u : ℝ)) +
        2 * γ * ∑ u ∈ Finset.univ.filter fun u : V ↦ c u = k, ∑ v ∈ G.neighborFinset u,
          (1 - (φ.adjMatrix u v * Complex.exp (θ * Complex.I)).re) := by
    dsimp only [f₁]; rw [sum_colorClass_adj]
    simp_rw [Finset.sum_add_distrib, Finset.sum_const, G.card_neighborFinset_eq_degree,
      nsmul_eq_mul, mul_comm _ ((γ - 1) ^ 2), ← Finset.mul_sum]
  have hf2_eq : (∑ u : V, ∑ v : V, if c u = k then f₂ u v else 0) =
      2 * ∑ u ∈ Finset.univ.filter fun u : V ↦ c u = k,
        ∑ v ∈ G.neighborFinset u, (1 - (φ.adjMatrix u v).re) := by
    dsimp only [f₂]; rw [sum_colorClass_adj]; simp_rw [← Finset.mul_sum]
  have hf2_tot : (∑ u : V, ∑ v : V, f₂ u v) = 4 * (G.edgeFinset.card : ℝ) * aGain φ := by
    rw [show (∑ u : V, ∑ v : V, f₂ u v) =
        2 * ∑ u : V, ∑ v : V, if G.Adj u v then (1 - (φ.adjMatrix u v).re) else 0 by
      simp_rw [f₂, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring,
      sum_adj_one_sub_re_eq φ]; ring
  change (star x ⬝ᵥ (φ.lapMatrix *ᵥ x)).re = _
  rw [φ.re_dotProduct_star_lapMatrix_mulVec x, hsum, hf1_eq, hf2_eq, hf2_tot]; ring

private lemma sum_adj_one_sub_re_mul_exp [Fintype V] [LinearOrder V] [DecidableRel G.Adj]
    (φ : G.UnitGain) (θ : ℝ) :
    (∑ u : V, ∑ v ∈ G.neighborFinset u,
        (1 - (φ.adjMatrix u v * Complex.exp (θ * Complex.I)).re)) =
      2 * (G.edgeFinset.card : ℝ) * (1 - (1 - aGain φ) * Real.cos θ) := by
  rw [sum_neighborFinset_eq_ite (G := G)]
  let S : ℝ := ∑ u : V, ∑ v : V,
    if G.Adj u v then (1 - (φ.adjMatrix u v * Complex.exp (θ * Complex.I)).re) else 0
  have h2S : 2 * S =
      2 * ((1 - Real.cos θ) * (∑ u : V, ∑ v : V, if G.Adj u v then (1 : ℝ) else 0) +
        Real.cos θ *
          (∑ u : V, ∑ v : V, if G.Adj u v then (1 - (φ.adjMatrix u v).re) else 0)) := by
    calc 2 * S = S + (∑ u : V, ∑ v : V,
            if G.Adj u v then (1 - (φ.adjMatrix v u * Complex.exp (θ * Complex.I)).re)
            else 0) := by
          rw [two_mul]; congr 1; dsimp only [S]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦
            if_congr (G.adj_comm v u) rfl rfl
      _ = _ := by
          dsimp only [S]; rw [mul_add]; simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
          split_ifs
          · rw [re_adjMatrix_mul_exp, re_adjMatrix_mul_exp, adjMatrix_conj_re, adjMatrix_conj_im]
            ring
          · ring
  have hm1 : (∑ u : V, ∑ v : V, if G.Adj u v then (1 : ℝ) else 0) =
      2 * (G.edgeFinset.card : ℝ) := by
    rw [sum_adj_eq_two_mul_sum_lt (G := G) (fun _ _ ↦ (1 : ℝ)) (fun _ ↦ rfl),
      sum_lt_one_eq_card (G := G)]
  rw [hm1, sum_adj_one_sub_re_eq φ] at h2S; change S = _; linarith

private lemma two_le_chromaticNumber_toNat [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (he : G.edgeFinset.Nonempty) : 2 ≤ G.chromaticNumber.toNat := by
  obtain ⟨⟨u, v⟩, he_mem⟩ := he
  have h2 : (2 : ℕ∞) ≤ G.chromaticNumber :=
    G.two_le_chromaticNumber_of_adj ((G.mem_edgeFinset).mp he_mem)
  have hfin : G.chromaticNumber ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top (Fintype.card V)) G.chromaticNumber_le_card
  rw [← ENat.natCast_toNat hfin] at h2; exact_mod_cast h2

private lemma two_le_card_of_edgeFinset [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (he : G.edgeFinset.Nonempty) : 2 ≤ Fintype.card V := by
  obtain ⟨⟨u, v⟩, he_mem⟩ := he
  exact Fintype.one_lt_card_iff.mpr ⟨u, v, ((G.mem_edgeFinset).mp he_mem).ne⟩

/-- Unconditional repaired chromatic cosine bound on the least gain Laplacian eigenvalue:
`λ₁(Φ) ≤ (2m/n) (a(Φ) - ((a(Φ) - 1)(γ² + 1) - 2 γ (a(Φ) - 1) cos θ) / (χ + γ² - 1))`. -/
theorem minLapEigenvalue_le_chromatic_cos [Fintype V] [DecidableEq V] [LinearOrder V]
    [DecidableRel G.Adj] (φ : G.UnitGain) (he : G.edgeFinset.Nonempty) (γ θ : ℝ) :
    φ.minLapEigenvalue ≤
      (2 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ)) *
        (aGain φ -
          ((aGain φ - 1) * (γ ^ 2 + 1) - 2 * γ * ((aGain φ - 1) * Real.cos θ)) /
            ((G.chromaticNumber.toNat : ℝ) + γ ^ 2 - 1)) := by
  let χ : ℕ := G.chromaticNumber.toNat
  have hχ2 : (2 : ℝ) ≤ χ := by exact_mod_cast two_le_chromaticNumber_toNat G he
  have hn2 : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast two_le_card_of_edgeFinset G he
  obtain ⟨c⟩ := G.colorable_chromaticNumber_of_fintype
  have hsum_le := Finset.sum_le_sum fun k (_ : k ∈ (Finset.univ : Finset (Fin χ))) ↦ by
    have hray := φ.minLapEigenvalue_mul_le_rayleigh (colorClassTestVec c k γ θ)
    rwa [← φ.re_dotProduct_star_lapMatrix_mulVec, sum_norm_sq_colorClassTestVec c k γ θ,
      re_dotProduct_star_lapMatrix_mulVec_colorClassTestVec φ c k γ θ] at hray
  have hsum_card : (∑ k : Fin χ, ((Finset.univ.filter fun v : V ↦ c v = k).card : ℝ)) =
      (Fintype.card V : ℝ) := by
    exact_mod_cast (by simp_rw [Finset.card_filter]; rw [Finset.sum_comm]; simp :
      ∑ k : Fin χ, (Finset.univ.filter fun v : V ↦ c v = k).card = Fintype.card V)
  have hsum_part : ∀ g : V → ℝ,
      (∑ k : Fin χ, ∑ u ∈ Finset.univ.filter fun u : V ↦ c u = k, g u) = ∑ u : V, g u :=
    fun g ↦ by
      simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp
  have hdeg_tot : (∑ u : V, (G.degree u : ℝ)) = 2 * (G.edgeFinset.card : ℝ) := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  have hre_tot : (∑ u : V, ∑ v ∈ G.neighborFinset u, (1 - (φ.adjMatrix u v).re)) =
      2 * (G.edgeFinset.card : ℝ) * aGain φ := by
    rw [sum_neighborFinset_eq_ite (G := G)]; exact sum_adj_one_sub_re_eq φ
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_card,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum] at hsum_le
  simp_rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hsum_le
  rw [hsum_part, hsum_part, hsum_part, hdeg_tot, sum_adj_one_sub_re_mul_exp, hre_tot] at hsum_le
  have hle : φ.minLapEigenvalue * ((Fintype.card V : ℝ) * ((χ : ℝ) + γ ^ 2 - 1)) ≤
      (γ - 1) ^ 2 * (2 * (G.edgeFinset.card : ℝ)) +
        2 * γ * (2 * (G.edgeFinset.card : ℝ) * (1 - (1 - aGain φ) * Real.cos θ)) -
        2 * (2 * (G.edgeFinset.card : ℝ) * aGain φ) +
        (χ : ℝ) * (2 * (G.edgeFinset.card : ℝ) * aGain φ) := by linarith
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by linarith
  have hden_pos : (0 : ℝ) < (χ : ℝ) + γ ^ 2 - 1 := by nlinarith [sq_nonneg γ]
  refine ((le_div_iff₀ (mul_pos hn_pos hden_pos)).mpr hle).trans_eq ?_
  change _ = (2 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ)) *
    (aGain φ - ((aGain φ - 1) * (γ ^ 2 + 1) - 2 * γ * ((aGain φ - 1) * Real.cos θ)) /
      ((χ : ℝ) + γ ^ 2 - 1))
  field_simp [hn_pos.ne', hden_pos.ne']; ring

/-- When every edge gain is real (`Im(φ(u, v)) = 0`), `a_θ(Φ) - 1 = (a(Φ) - 1) cos θ`, so the
verbatim `a_θ(Φ)` chromatic bound holds for all `γ, θ : ℝ`. -/
theorem minLapEigenvalue_le_chromatic_aTheta_of_im_eq_zero [Fintype V] [DecidableEq V]
    [LinearOrder V] [DecidableRel G.Adj] (φ : G.UnitGain) (he : G.edgeFinset.Nonempty)
    (him : ∀ {u v : V} (h : G.Adj u v), (φ.ofAdj h : ℂ).im = 0) (γ θ : ℝ) :
    φ.minLapEigenvalue ≤
      (2 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ)) *
        (aGain φ - ((aGain φ - 1) * (γ ^ 2 + 1) - 2 * γ * (aTheta φ θ - 1)) /
          ((G.chromaticNumber.toNat : ℝ) + γ ^ 2 - 1)) := by
  have hθ := aTheta_sub_one φ he θ
  rw [bGain_eq_one_of_im_eq_zero φ he him, sub_self, mul_zero, sub_zero, mul_comm (Real.cos θ)]
    at hθ
  rw [hθ]; exact minLapEigenvalue_le_chromatic_cos φ he γ θ

end ChromaticLemma

/-! ### 4. Real-Parameter Bound, Optimal Piecewise Bound, and Signless Corollary -/

section ChromaticOptimalBounds

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

section OrderedOpt

variable [LinearOrder V]

/-- Parametric upper bound `(2m/n) * (a(Φ) - (γ - 1)² (a(Φ) - 1) / (χ + γ² - 1))` on `λ₁(Φ)`. -/
noncomputable def cor42Bound (φ : G.UnitGain) (γ : ℝ) : ℝ :=
  (2 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ)) *
    (aGain φ - (γ - 1) ^ 2 * (aGain φ - 1) / ((G.chromaticNumber.toNat : ℝ) + γ ^ 2 - 1))

/-- Definitional expansion of `cor42Bound`. -/
theorem cor42Bound_def (φ : G.UnitGain) (γ : ℝ) :
    cor42Bound φ γ =
      (2 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ)) *
        (aGain φ - (γ - 1) ^ 2 * (aGain φ - 1) /
          ((G.chromaticNumber.toNat : ℝ) + γ ^ 2 - 1)) := by rfl

/-- Real-parameter upper bound on the least gain Laplacian eigenvalue (specialization at `θ = 0`).
-/
theorem minLapEigenvalue_le_chromatic_real [DecidableEq V] (φ : G.UnitGain)
    (he : G.edgeFinset.Nonempty) (γ : ℝ) : φ.minLapEigenvalue ≤ cor42Bound φ γ := by
  have h0 := minLapEigenvalue_le_chromatic_cos φ he γ 0
  rw [Real.cos_zero, mul_one] at h0
  refine h0.trans_eq ?_; rw [cor42Bound_def]; congr 2; ring

/-- Piecewise optimal chromatic upper bound on `λ₁(Φ)`:
`(2m/n) a(Φ)` if `a(Φ) ≤ 1`, and `(2m/n) (1 - (a(Φ) - 1)/(χ - 1))` otherwise. -/
noncomputable def chromaticOptBound (φ : G.UnitGain) : ℝ :=
  if aGain φ ≤ 1 then (2 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ)) * aGain φ
  else (2 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ)) *
    (1 - (aGain φ - 1) / ((G.chromaticNumber.toNat : ℝ) - 1))

/-- Definitional expansion of `chromaticOptBound`. -/
theorem chromaticOptBound_def (φ : G.UnitGain) :
    chromaticOptBound φ =
      if aGain φ ≤ 1 then (2 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ)) * aGain φ
      else (2 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ)) *
        (1 - (aGain φ - 1) / ((G.chromaticNumber.toNat : ℝ) - 1)) := by rfl

/-- Exact optimality of `chromaticOptBound` over all `γ : ℝ` in `cor42Bound`. -/
theorem chromatic_opt_le_cor42Bound (φ : G.UnitGain) (he : G.edgeFinset.Nonempty) (γ : ℝ) :
    chromaticOptBound φ ≤ cor42Bound φ γ := by
  have hχ2 : (2 : ℝ) ≤ G.chromaticNumber.toNat := by
    exact_mod_cast two_le_chromaticNumber_toNat G he
  have hχ1_pos : (0 : ℝ) < (G.chromaticNumber.toNat : ℝ) - 1 := by linarith
  have hden_pos : (0 : ℝ) < (G.chromaticNumber.toNat : ℝ) + γ ^ 2 - 1 := by
    nlinarith [sq_nonneg γ]
  rw [chromaticOptBound_def, cor42Bound_def]
  split_ifs with ha
  · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← sub_nonneg]
    have hid :
        (aGain φ - (γ - 1) ^ 2 * (aGain φ - 1) / ((G.chromaticNumber.toNat : ℝ) + γ ^ 2 - 1)) -
          aGain φ =
          (γ - 1) ^ 2 * (1 - aGain φ) / ((G.chromaticNumber.toNat : ℝ) + γ ^ 2 - 1) := by
      field_simp [hden_pos.ne']; ring
    have h1 : 0 ≤ 1 - aGain φ := by linarith
    rw [hid]; positivity
  · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have ha1 : 0 < aGain φ - 1 := by linarith
    rw [← sub_nonneg]
    have hid :
        (aGain φ - (γ - 1) ^ 2 * (aGain φ - 1) / ((G.chromaticNumber.toNat : ℝ) + γ ^ 2 - 1)) -
          (1 - (aGain φ - 1) / ((G.chromaticNumber.toNat : ℝ) - 1)) =
          (aGain φ - 1) * (γ + (G.chromaticNumber.toNat : ℝ) - 1) ^ 2 /
            (((G.chromaticNumber.toNat : ℝ) - 1) *
              ((G.chromaticNumber.toNat : ℝ) + γ ^ 2 - 1)) := by
      field_simp [hχ1_pos.ne', hden_pos.ne']; ring
    rw [hid]; positivity

/-- Optimal chromatic upper bound on the least gain Laplacian eigenvalue `λ₁(Φ)`. -/
theorem minLapEigenvalue_le_chromatic_opt [DecidableEq V] (φ : G.UnitGain)
    (he : G.edgeFinset.Nonempty) : φ.minLapEigenvalue ≤ chromaticOptBound φ := by
  have hχ2 : (2 : ℝ) ≤ G.chromaticNumber.toNat := by
    exact_mod_cast two_le_chromaticNumber_toNat G he
  have hχ1_pos : (0 : ℝ) < (G.chromaticNumber.toNat : ℝ) - 1 := by linarith
  rw [chromaticOptBound_def]
  split_ifs with ha
  · have h1 := minLapEigenvalue_le_chromatic_real φ he 1
    rw [cor42Bound_def] at h1; simpa using h1
  · let t : ℝ := (G.chromaticNumber.toNat : ℝ) - 1
    have hγ := minLapEigenvalue_le_chromatic_real φ he (-t)
    rw [cor42Bound_def] at hγ; refine hγ.trans_eq ?_; congr 1
    change aGain φ - (-t - 1) ^ 2 * (aGain φ - 1) /
        ((G.chromaticNumber.toNat : ℝ) + (-t) ^ 2 - 1) = 1 - (aGain φ - 1) / t
    rw [show (G.chromaticNumber.toNat : ℝ) + (-t) ^ 2 - 1 = t * (t + 1) by dsimp [t]; ring]
    have ht0 : t ≠ 0 := hχ1_pos.ne'
    field_simp [ht0, (by linarith : t + 1 ≠ 0)]; ring

end OrderedOpt

/-- Signless Laplacian chromatic upper bound:
`λ₁(-) ≤ (2m/n) (1 - 1 / (χ - 1))`. -/
theorem minLapEigenvalue_negOne_le_chromatic [DecidableEq V] (he : G.edgeFinset.Nonempty) :
    (-1 : G.UnitGain).minLapEigenvalue ≤
      (2 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ)) *
        (1 - 1 / ((G.chromaticNumber.toNat : ℝ) - 1)) := by
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let _ : LinearOrder V := LinearOrder.lift' e e.injective
  have ha : aGain (-1 : G.UnitGain) = 2 := by
    rw [aGain_def, aTheta_def, div_eq_iff (Nat.cast_pos.mpr (Finset.card_pos.mpr he)).ne',
      ← sum_lt_one_eq_card (G := G), Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ hj ↦ ?_
    rw [exp_zero_mul_I, mul_one,
      (-1 : G.UnitGain).adjMatrix_apply_of_adj (Finset.mem_filter.mp hj).2.2]
    simp only [UnitGain.neg_apply, UnitGain.one_apply, Circle.coe_neg, Circle.coe_one,
      Complex.neg_re, Complex.one_re]
    norm_num
  have hopt := minLapEigenvalue_le_chromatic_opt (-1 : G.UnitGain) he
  rw [chromaticOptBound_def, ha, ite_eq_right_iff.mpr (by norm_num),
    show (2 : ℝ) - 1 = 1 by norm_num] at hopt; exact hopt

end ChromaticOptimalBounds

/-! ### 5. Repaired Real-and-Imaginary Chromatic Bound and `γ = 0` Remark -/

section ChromaticReImBound

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The square-root real-and-imaginary chromatic bound expression
`(m/n) (a + 1 - (a - 1)/(χ - 1) - √(χ² (a - 1)² + 4(χ - 1)(b - 1)²) / (χ - 1))`. -/
noncomputable def chromaticReImBound (φ : G.UnitGain) : ℝ :=
  ((G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ)) *
    (aGain φ + 1 - (aGain φ - 1) / ((G.chromaticNumber.toNat : ℝ) - 1) -
      Real.sqrt ((G.chromaticNumber.toNat : ℝ) ^ 2 * (aGain φ - 1) ^ 2 +
        4 * ((G.chromaticNumber.toNat : ℝ) - 1) * (bGain φ - 1) ^ 2) /
        ((G.chromaticNumber.toNat : ℝ) - 1))

/-- Definitional expansion of `chromaticReImBound`. -/
theorem chromaticReImBound_def (φ : G.UnitGain) :
    chromaticReImBound φ =
      ((G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ)) *
        (aGain φ + 1 - (aGain φ - 1) / ((G.chromaticNumber.toNat : ℝ) - 1) -
          Real.sqrt ((G.chromaticNumber.toNat : ℝ) ^ 2 * (aGain φ - 1) ^ 2 +
            4 * ((G.chromaticNumber.toNat : ℝ) - 1) * (bGain φ - 1) ^ 2) /
            ((G.chromaticNumber.toNat : ℝ) - 1)) := by rfl

/-- When `b(Φ) = 1` and `G` has at least one edge, `chromaticReImBound φ` simplifies identically
to `chromaticOptBound φ`. -/
theorem chromaticReImBound_eq_chromaticOptBound_of_bGain_eq_one (φ : G.UnitGain)
    (he : G.edgeFinset.Nonempty) (hb : bGain φ = 1) :
    chromaticReImBound φ = chromaticOptBound φ := by
  have hχ2 : (2 : ℝ) ≤ G.chromaticNumber.toNat := by
    exact_mod_cast two_le_chromaticNumber_toNat G he
  have hχ_pos : (0 : ℝ) < (G.chromaticNumber.toNat : ℝ) := by linarith
  have hχ1_pos : (0 : ℝ) < (G.chromaticNumber.toNat : ℝ) - 1 := by linarith
  rw [chromaticReImBound_def, chromaticOptBound_def, hb, sub_self,
    zero_pow (by norm_num : 2 ≠ 0), mul_zero, add_zero, ← mul_pow, Real.sqrt_sq_eq_abs,
    abs_mul, abs_of_pos hχ_pos]
  split_ifs with ha
  · rw [abs_of_nonpos (by linarith : aGain φ - 1 ≤ 0)]; field_simp [hχ1_pos.ne']; ring
  · rw [abs_of_pos (by linarith : 0 < aGain φ - 1)]; field_simp [hχ1_pos.ne']; ring

/-- Repaired real-and-imaginary chromatic bound under the exact condition `b(Φ) = 1` where
the imaginary contributions cancel cleanly. -/
theorem minLapEigenvalue_le_chromatic_re_im_of_bGain_eq_one [DecidableEq V] (φ : G.UnitGain)
    (he : G.edgeFinset.Nonempty) (hb : bGain φ = 1) :
    φ.minLapEigenvalue ≤ chromaticReImBound φ := by
  rw [chromaticReImBound_eq_chromaticOptBound_of_bGain_eq_one φ he hb]
  exact minLapEigenvalue_le_chromatic_opt φ he

/-- Repaired real-and-imaginary chromatic bound when every edge gain is real (`Im(φ(u, v)) = 0`).
-/
theorem minLapEigenvalue_le_chromatic_re_im_of_im_eq_zero [DecidableEq V] (φ : G.UnitGain)
    (he : G.edgeFinset.Nonempty) (him : ∀ {u v : V} (h : G.Adj u v), (φ.ofAdj h : ℂ).im = 0) :
    φ.minLapEigenvalue ≤ chromaticReImBound φ :=
  minLapEigenvalue_le_chromatic_re_im_of_bGain_eq_one φ he (bGain_eq_one_of_im_eq_zero φ he him)

/-- Closed-form evaluation of `cor42Bound` at `γ = 0`. -/
theorem cor42Bound_zero (φ : G.UnitGain) :
    cor42Bound φ 0 =
      (2 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ)) *
        (aGain φ - (aGain φ - 1) / ((G.chromaticNumber.toNat : ℝ) - 1)) := by
  rw [cor42Bound_def]; congr 1; simp

/-- At `γ = 0`, the bound `(2m/n)(a(Φ) - (a(Φ) - 1)/(χ - 1))` never beats `chromaticOptBound φ`.
-/
theorem chromatic_opt_le_cor42Bound_zero (φ : G.UnitGain) (he : G.edgeFinset.Nonempty) :
    chromaticOptBound φ ≤ cor42Bound φ 0 :=
  chromatic_opt_le_cor42Bound φ he 0

end ChromaticReImBound

end Papers.arxiv_2102_07560

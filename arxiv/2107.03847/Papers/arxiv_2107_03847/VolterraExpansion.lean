module
/-
Source paper attribution (adapted work):
Bo Yu, Ning Dong, and Qiong Tang, "Existence of The Solution to The Quadratic Bilinear Equation
Arising from A Class of Quadratic Dynamical Systems", arXiv:2107.03847 (v1, 2021),
https://arxiv.org/abs/2107.03847.
Copyright (c) 2021 Bo Yu, Ning Dong, and Qiong Tang. Licensed under Creative Commons Attribution
4.0 International (CC BY 4.0): https://creativecommons.org/licenses/by/4.0/ (legal code:
https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5,
Disclaimer of Warranties and Limitation of Liability).
Modifications: This file is an AI-generated Lean 4 formalization adapted from the source preprint.
No endorsement by the original authors is implied.
-/

public import Papers.arxiv_2107_03847.Preliminaries

import PaperLib.Optimization.Control.Controllability.ContinuousGramian
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Section 2: Volterra Series Expansion for QBSH Trajectories

This module formalizes Proposition 2.1 (``) of Bo Yu, Ning Dong, and Qiong Tang,
*"Existence of The Solution to The Quadratic Bilinear Equation Arising from A Class of Quadratic
Dynamical Systems"* (`arXiv:2107.03847v1`), deriving the third-order Volterra kernel expansion of
the state trajectory $x(t)$ of a single-input quadratic bilinear system with Hadamard product
(QBSH) from zero initial state:

1. **Variation-of-constants integral equation (`qbsh_integralEq`)**: Expressing a continuous
   trajectory $x$ on $[0, T]$ satisfying $\dot{x} = A x + (G x) \odot (F x) + u M x + u b$ with
   $x(0) = 0$ as the sum of the first-order linear convolution `volterraTerm1` and the first
   Picard remainder `volterraPicardRem1`.
2. **Second-order Volterra kernels (`qbsh_volterra_second_order`)**: Substituting the variation-of-
   constants representation once into `volterraPicardRem1` to isolate the bilinear second-order
   kernel `volterraTerm2Bilin`, the quadratic second-order kernel `volterraTerm2Quad` (via the
   entrywise product of two vector-valued interval integrals), and the explicit remainder
   `volterraPicardRem2`.
3. **Third-order bilinear Volterra kernel (`qbsh_volterra_third_order`)**: Substituting a second
   time into the bilinear remainder to isolate the third-order bilinear kernel `volterraTerm3Bilin`
   and the explicit remainder `volterraPicardRem3`.

## Main declarations

- `Papers.arxiv_2107_03847.volterraTerm1`,
  `Papers.arxiv_2107_03847.volterraPicardRem1`,
  `Papers.arxiv_2107_03847.qbsh_integralEq`.
- `Papers.arxiv_2107_03847.volterraTerm2Bilin`,
  `Papers.arxiv_2107_03847.volterraTerm2Quad`,
  `Papers.arxiv_2107_03847.volterraPicardRem2`,
  `Papers.arxiv_2107_03847.qbsh_volterra_second_order`.
- `Papers.arxiv_2107_03847.volterraTerm3Bilin`,
  `Papers.arxiv_2107_03847.volterraPicardRem3`,
  `Papers.arxiv_2107_03847.qbsh_volterra_third_order`.

## Source correspondence

- Section 2, `\eqref{xt0}` (lines 223–226): `volterraTerm1`, `volterraPicardRem1`,
  `qbsh_integralEq`.
- Section 2, `\eqref{xt1}`–`\eqref{xtt}` (lines 227–238): `volterraTerm2Bilin`,
  `volterraTerm2Quad`, `volterraPicardRem2`, `qbsh_volterra_second_order`.
- Section 2, Proposition 2.1 (``, `\eqref{xt}`, `\eqref{xt1t2}`, lines 212–221 &
  239–244): `volterraTerm3Bilin`, `volterraPicardRem3`, `qbsh_volterra_third_order`.

## Formalization notes

- In `\eqref{xtt}` (line 236 of `main.tex`), the quadratic integrand
  is printed with $e^{A t_1} B$ in both Hadamard factors instead of $e^{A t_2} B$ and
  $e^{A t_3} B$; Proposition 2.1 (`\eqref{xt}`, line 216) gives the intended formula with
  $e^{A t_2} B$ and $e^{A t_3} B$, which is formalized in `volterraTerm2Quad`.
-/

public section

namespace Papers.arxiv_2107_03847

open Filter Matrix MeasureTheory Topology
open scoped Interval Matrix.Norms.L2Operator

section VolterraHelpers

private lemma continuous_exp_smul {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) :
    Continuous fun t : ℝ ↦ NormedSpace.exp (t • A) := by
  let : NormedAlgebra ℚ (Matrix n n ℝ) := .restrictScalars ℚ ℝ _
  exact NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)

private noncomputable def mulVecCLM {n : Type*} [Fintype n] (M : Matrix n n ℝ) :
    (n → ℝ) →L[ℝ] (n → ℝ) :=
  M.mulVecLin.toContinuousLinearMap

private lemma continuousOn_exp_smul_mulVec {n : Type*} [Fintype n] [DecidableEq n]
    {α : Type*} [TopologicalSpace α] {s : Set α} (A : Matrix n n ℝ)
    {τ : α → ℝ} (hτ : ContinuousOn τ s) {v : α → n → ℝ} (hv : ContinuousOn v s) :
    ContinuousOn (fun a ↦ NormedSpace.exp (τ a • A) *ᵥ v a) s := by
  have h1 : ContinuousOn (fun a ↦ NormedSpace.exp (τ a • A)) s :=
    (continuous_exp_smul A).comp_continuousOn hτ
  exact (continuous_fst.matrix_mulVec continuous_snd).comp_continuousOn (h1.prodMk hv)

private lemma continuousOn_intervalIntegral_fixed
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c d a b : ℝ} (hab : a ≤ b) {g : ℝ → ℝ → E}
    (hg : ContinuousOn (fun p : ℝ × ℝ ↦ g p.1 p.2) (Set.Icc c d ×ˢ Set.Icc a b)) :
    ContinuousOn (fun x ↦ ∫ t in a..b, g x t) (Set.Icc c d) := by
  rw [Metric.continuousOn_iff]
  intro x hx ε hε
  have hcomp : IsCompact (Set.Icc c d ×ˢ Set.Icc a b) := isCompact_Icc.prod isCompact_Icc
  have hunif := hcomp.uniformContinuousOn_of_continuous hg
  rw [Metric.uniformContinuousOn_iff] at hunif
  have hden : 0 < b - a + 1 := by linarith
  obtain ⟨δ, hδ_pos, hδ⟩ := hunif (ε / (b - a + 1)) (div_pos hε hden)
  refine ⟨δ, hδ_pos, fun x' hx' hdist ↦ ?_⟩
  have h_int_x : IntervalIntegrable (g x) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hab]
    exact hg.comp (continuousOn_const.prodMk continuousOn_id) fun t ht ↦ ⟨hx, ht⟩
  have h_int_x' : IntervalIntegrable (g x') volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hab]
    exact hg.comp (continuousOn_const.prodMk continuousOn_id) fun t ht ↦ ⟨hx', ht⟩
  rw [dist_eq_norm, ← intervalIntegral.integral_sub h_int_x' h_int_x]
  have hbound : ∀ t ∈ Set.uIoc a b, ‖g x' t - g x t‖ ≤ ε / (b - a + 1) := by
    intro t ht
    rw [Set.uIoc_of_le hab] at ht
    have ht' : t ∈ Set.Icc a b := Set.Ioc_subset_Icc_self ht
    rw [← dist_eq_norm]
    refine (hδ (x', t) ⟨hx', ht'⟩ (x, t) ⟨hx, ht'⟩ ?_).le
    rw [Prod.dist_eq]
    simpa [dist_self, max_eq_left hδ_pos.le] using hdist
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  rw [abs_of_nonneg (sub_nonneg.mpr hab)] at hle
  have hlt : ε / (b - a + 1) * (b - a) < ε := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hden]
    nlinarith
  exact hle.trans_lt hlt

private lemma continuousOn_intervalIntegral_param
    {X E : Type*} [PseudoMetricSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set X} (hs : IsCompact s) {T : ℝ} (hT : 0 ≤ T)
    {b : X → ℝ} (hb_cont : ContinuousOn b s) (hb_mem : ∀ x ∈ s, b x ∈ Set.Icc 0 T)
    {g : X → ℝ → E} (hg : ContinuousOn (fun p : X × ℝ ↦ g p.1 p.2) (s ×ˢ Set.Icc 0 T)) :
    ContinuousOn (fun x ↦ ∫ τ in (0 : ℝ)..(b x), g x τ) s := by
  have hcomp : IsCompact (s ×ˢ Set.Icc 0 T) := hs.prod isCompact_Icc
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hg
  set M' : ℝ := max M 1
  have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  have hunif := hcomp.uniformContinuousOn_of_continuous hg
  rw [Metric.uniformContinuousOn_iff] at hunif
  rw [Metric.continuousOn_iff]
  intro x₀ hx₀ ε hε
  have hden : 0 < T + 1 := by linarith
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hunif (ε / (2 * (T + 1))) (div_pos hε (by positivity))
  have hb_at := Metric.continuousOn_iff.mp hb_cont x₀ hx₀ (ε / (2 * M'))
    (div_pos hε (by positivity))
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := hb_at
  refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun x hx hdist ↦ ?_⟩
  have hdist₁ : dist x x₀ < δ₁ := lt_of_lt_of_le hdist (min_le_left _ _)
  have hdist₂ : dist (b x) (b x₀) < ε / (2 * M') :=
    hδ₂ x hx (lt_of_lt_of_le hdist (min_le_right _ _))
  have hb₀ := hb_mem x₀ hx₀
  have hbx := hb_mem x hx
  have h_int1 : IntervalIntegrable (g x₀) volume 0 (b x₀) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hb₀.1]
    exact hg.comp (continuousOn_const.prodMk continuousOn_id)
      fun τ hτ ↦ ⟨hx₀, ⟨hτ.1, hτ.2.trans hb₀.2⟩⟩
  have h_int2 : IntervalIntegrable (g x) volume 0 (b x₀) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hb₀.1]
    exact hg.comp (continuousOn_const.prodMk continuousOn_id)
      fun τ hτ ↦ ⟨hx, ⟨hτ.1, hτ.2.trans hb₀.2⟩⟩
  have h_int3 : IntervalIntegrable (g x) volume (b x₀) (b x) := by
    refine ContinuousOn.intervalIntegrable ?_
    refine hg.comp (continuousOn_const.prodMk continuousOn_id) fun τ hτ ↦ ⟨hx, ?_⟩
    exact ⟨(le_min hb₀.1 hbx.1).trans hτ.1, hτ.2.trans (max_le hb₀.2 hbx.2)⟩
  have hsplit :
      (∫ τ in (0 : ℝ)..(b x), g x τ) - (∫ τ in (0 : ℝ)..(b x₀), g x τ) =
        ∫ τ in (b x₀)..(b x), g x τ := by
    rw [← intervalIntegral.integral_add_adjacent_intervals h_int2 h_int3, add_sub_cancel_left]
  have hdecomp :
      (∫ τ in (0 : ℝ)..(b x), g x τ) - (∫ τ in (0 : ℝ)..(b x₀), g x₀ τ) =
        (∫ τ in (0 : ℝ)..(b x₀), (g x τ - g x₀ τ)) + ∫ τ in (b x₀)..(b x), g x τ := by
    rw [intervalIntegral.integral_sub h_int2 h_int1, ← hsplit]
    abel
  rw [dist_eq_norm, hdecomp]
  have hb1 : ∀ τ ∈ Set.uIoc 0 (b x₀), ‖g x τ - g x₀ τ‖ ≤ ε / (2 * (T + 1)) := by
    intro τ hτ
    rw [Set.uIoc_of_le hb₀.1] at hτ
    have hτ' : τ ∈ Set.Icc 0 T := ⟨hτ.1.le, hτ.2.trans hb₀.2⟩
    rw [← dist_eq_norm]
    refine (hδ₁ (x, τ) ⟨hx, hτ'⟩ (x₀, τ) ⟨hx₀, hτ'⟩ ?_).le
    rw [Prod.dist_eq]
    simpa [dist_self, max_eq_left hδ₁_pos.le] using hdist₁
  have hnorm1 :
      ‖∫ τ in (0 : ℝ)..(b x₀), (g x τ - g x₀ τ)‖ ≤ ε / (2 * (T + 1)) * b x₀ := by
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const hb1
    simpa only [sub_zero, abs_of_nonneg hb₀.1] using hle
  have hnorm1_lt : ε / (2 * (T + 1)) * b x₀ < ε / 2 := by
    have hsub : b x₀ < T + 1 := by linarith [hb₀.2]
    calc
      ε / (2 * (T + 1)) * b x₀
        < ε / (2 * (T + 1)) * (T + 1) :=
          mul_lt_mul_of_pos_left hsub (div_pos hε (by positivity))
      _ = ε / 2 := by field_simp
  have hb2 : ∀ τ ∈ Set.uIoc (b x₀) (b x), ‖g x τ‖ ≤ M' := by
    intro τ hτ
    have hτ' : τ ∈ Set.uIcc (b x₀) (b x) := Set.uIoc_subset_uIcc hτ
    exact (hM (x, τ) ⟨hx, (le_min hb₀.1 hbx.1).trans hτ'.1,
      hτ'.2.trans (max_le hb₀.2 hbx.2)⟩).trans (le_max_left M 1)
  have hnorm2 :
      ‖∫ τ in (b x₀)..(b x), g x τ‖ ≤ M' * ‖b x - b x₀‖ :=
    intervalIntegral.norm_integral_le_of_norm_le_const hb2
  have hnorm2_lt : M' * ‖b x - b x₀‖ < ε / 2 := by
    rw [← dist_eq_norm]
    calc
      M' * dist (b x) (b x₀) < M' * (ε / (2 * M')) := mul_lt_mul_of_pos_left hdist₂ hM'_pos
      _ = ε / 2 := by field_simp
  calc
    ‖(∫ τ in (0 : ℝ)..(b x₀), (g x τ - g x₀ τ)) + ∫ τ in (b x₀)..(b x), g x τ‖
      ≤ ‖∫ τ in (0 : ℝ)..(b x₀), (g x τ - g x₀ τ)‖ +
          ‖∫ τ in (b x₀)..(b x), g x τ‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 :=
      add_lt_add (hnorm1.trans_lt hnorm1_lt) (hnorm2.trans_lt hnorm2_lt)
    _ = ε := add_halves ε

private lemma intervalIntegral_mul_intervalIntegral {n : Type*} [Fintype n]
    {a b : ℝ} (hab : a ≤ b) {f g : ℝ → n → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (hg : ContinuousOn g (Set.Icc a b)) :
    (∫ t₂ in a..b, f t₂) * (∫ t₃ in a..b, g t₃) =
      ∫ t₂ in a..b, ∫ t₃ in a..b, f t₂ * g t₃ := by
  have hfi : IntervalIntegrable f volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rwa [Set.uIcc_of_le hab]
  have hgi : IntervalIntegrable g volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rwa [Set.uIcc_of_le hab]
  have hjoint : ContinuousOn (fun p : ℝ × ℝ ↦ f p.1 * g p.2) (Set.Icc a b ×ˢ Set.Icc a b) :=
    (hf.comp continuous_fst.continuousOn fun (p : ℝ × ℝ) (hp : p ∈ Set.Icc a b ×ˢ Set.Icc a b) ↦
      hp.1).mul
      (hg.comp continuous_snd.continuousOn fun (p : ℝ × ℝ) (hp : p ∈ Set.Icc a b ×ˢ Set.Icc a b) ↦
        hp.2)
  have hinner_cont : ContinuousOn (fun t₂ ↦ ∫ t₃ in a..b, f t₂ * g t₃) (Set.Icc a b) :=
    continuousOn_intervalIntegral_fixed hab hjoint
  have houter_int : IntervalIntegrable (fun t₂ ↦ ∫ t₃ in a..b, f t₂ * g t₃) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rwa [Set.uIcc_of_le hab]
  ext i
  rw [Pi.mul_apply]
  have h1 : (∫ t₂ in a..b, f t₂) i = ∫ t₂ in a..b, f t₂ i :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℝ) i).intervalIntegral_comp_comm
      hfi).symm
  have h2 : (∫ t₃ in a..b, g t₃) i = ∫ t₃ in a..b, g t₃ i :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℝ) i).intervalIntegral_comp_comm
      hgi).symm
  have h3 : (∫ t₂ in a..b, ∫ t₃ in a..b, f t₂ * g t₃) i =
      ∫ t₂ in a..b, (∫ t₃ in a..b, f t₂ * g t₃) i :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℝ) i).intervalIntegral_comp_comm
      houter_int).symm
  rw [h1, h2, h3, ← intervalIntegral.integral_mul_const]
  refine intervalIntegral.integral_congr fun t₂ _ ↦ ?_
  have hinner_i : IntervalIntegrable (fun t₃ ↦ f t₂ * g t₃) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hab]
    exact continuousOn_const.mul hg
  have h4 : (∫ t₃ in a..b, f t₂ * g t₃) i = ∫ t₃ in a..b, f t₂ i * g t₃ i :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℝ) i).intervalIntegral_comp_comm
      hinner_i).symm
  rw [h4, intervalIntegral.integral_const_mul]

end VolterraHelpers

/-! ### 1. Variation-of-Constants Integral Equation -/

section FirstOrderVolterra

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- First-order linear Volterra convolution term
$\int_0^t e^{A t_1} b\, u(t - t_1)\,dt_1$ of a single-input QBSH. -/
@[expose] noncomputable def volterraTerm1 (A : Matrix n n ℝ) (b : n → ℝ) (u : ℝ → ℝ)
    (t : ℝ) : n → ℝ :=
  ∫ t₁ in (0 : ℝ)..t, NormedSpace.exp (t₁ • A) *ᵥ (u (t - t₁) • b)

/-- Defining integral formula for `volterraTerm1`. -/
theorem volterraTerm1_def (A : Matrix n n ℝ) (b : n → ℝ) (u : ℝ → ℝ) (t : ℝ) :
    volterraTerm1 A b u t =
      ∫ t₁ in (0 : ℝ)..t, NormedSpace.exp (t₁ • A) *ᵥ (u (t - t₁) • b) := rfl

/-- Coordinate evaluation of `volterraTerm1`. -/
theorem volterraTerm1_apply (A : Matrix n n ℝ) (b : n → ℝ) (u : ℝ → ℝ) (t : ℝ) (i : n) :
    volterraTerm1 A b u t i =
      (∫ t₁ in (0 : ℝ)..t, NormedSpace.exp (t₁ • A) *ᵥ (u (t - t₁) • b)) i := rfl

/-- At `t = 0`, `volterraTerm1` vanishes. -/
@[simp]
theorem volterraTerm1_zero (A : Matrix n n ℝ) (b : n → ℝ) (u : ℝ → ℝ) :
    volterraTerm1 A b u 0 = 0 := by
  simp [volterraTerm1_def]

/-- First Picard remainder
$\int_0^t e^{A t_1}\bigl(u(t - t_1) M x(t - t_1) + (G x(t - t_1)) \odot (F x(t - t_1))\bigr)\,dt_1$
in the variation-of-constants representation of a QBSH trajectory. -/
@[expose] noncomputable def volterraPicardRem1 (A G F M : Matrix n n ℝ) (u : ℝ → ℝ)
    (x : ℝ → n → ℝ) (t : ℝ) : n → ℝ :=
  ∫ t₁ in (0 : ℝ)..t,
    NormedSpace.exp (t₁ • A) *ᵥ
      (u (t - t₁) • (M *ᵥ x (t - t₁)) + (G *ᵥ x (t - t₁)) * (F *ᵥ x (t - t₁)))

/-- Defining integral formula for `volterraPicardRem1`. -/
theorem volterraPicardRem1_def (A G F M : Matrix n n ℝ) (u : ℝ → ℝ) (x : ℝ → n → ℝ) (t : ℝ) :
    volterraPicardRem1 A G F M u x t =
      ∫ t₁ in (0 : ℝ)..t,
        NormedSpace.exp (t₁ • A) *ᵥ
          (u (t - t₁) • (M *ᵥ x (t - t₁)) + (G *ᵥ x (t - t₁)) * (F *ᵥ x (t - t₁))) := rfl

/-- Coordinate evaluation of `volterraPicardRem1`. -/
theorem volterraPicardRem1_apply (A G F M : Matrix n n ℝ) (u : ℝ → ℝ) (x : ℝ → n → ℝ)
    (t : ℝ) (i : n) :
    volterraPicardRem1 A G F M u x t i =
      (∫ t₁ in (0 : ℝ)..t,
        NormedSpace.exp (t₁ • A) *ᵥ
          (u (t - t₁) • (M *ᵥ x (t - t₁)) + (G *ᵥ x (t - t₁)) * (F *ᵥ x (t - t₁)))) i := rfl

/-- At `t = 0`, `volterraPicardRem1` vanishes. -/
@[simp]
theorem volterraPicardRem1_zero (A G F M : Matrix n n ℝ) (u : ℝ → ℝ) (x : ℝ → n → ℝ) :
    volterraPicardRem1 A G F M u x 0 = 0 := by
  simp [volterraPicardRem1_def]

/-- **Variation-of-constants integral equation (`\eqref{xt0}`)**: any continuous QBSH trajectory
$x$ on $[0, T]$ with $x(0) = 0$ satisfies
$x(t) = \mathrm{volterraTerm1}(t) + \mathrm{volterraPicardRem1}(t)$ for all $t \in [0, T]$. -/
theorem qbsh_integralEq {A G F M : Matrix n n ℝ} {b : n → ℝ} {u : ℝ → ℝ}
    {x : ℝ → n → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hu_cont : ContinuousOn u (Set.Icc 0 T))
    (hx : IsQBSHTrajectoryOn A G F M b u x (Set.Icc 0 T))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    x t = volterraTerm1 A b u t + volterraPicardRem1 A G F M u x t := by
  have hx_cont : ContinuousOn x (Set.Icc 0 T) := fun s hs ↦ (hx.2 s hs).continuousWithinAt
  let f : ℝ → n → ℝ :=
    fun s ↦ u s • b + (u s • (M *ᵥ x s) + (G *ᵥ x s) * (F *ᵥ x s))
  have hf_cont : ContinuousOn f (Set.Icc 0 T) := by
    have hGx : ContinuousOn (fun s ↦ G *ᵥ x s) (Set.Icc 0 T) :=
      (mulVecCLM G).continuous.comp_continuousOn hx_cont
    have hFx : ContinuousOn (fun s ↦ F *ᵥ x s) (Set.Icc 0 T) :=
      (mulVecCLM F).continuous.comp_continuousOn hx_cont
    have hMx : ContinuousOn (fun s ↦ M *ᵥ x s) (Set.Icc 0 T) :=
      (mulVecCLM M).continuous.comp_continuousOn hx_cont
    exact (hu_cont.smul continuousOn_const).add
      ((hu_cont.smul hMx).add (hGx.mul hFx))
  have hf_int : IntervalIntegrable f volume 0 T := by
    refine ContinuousOn.intervalIntegrable ?_
    rwa [Set.uIcc_of_le hT]
  have hderiv : ∀ s ∈ Set.Ioo 0 T, HasDerivAt x (A *ᵥ x s + f s) s := by
    intro s hs
    have hd := (hx.2 s (Set.Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
    have hdrift : qbshDrift A G F M b (x s) (u s) = A *ᵥ x s + f s := by
      rw [qbshDrift_def]
      dsimp [f]
      abel
    rwa [hdrift] at hd
  have hvoc := Matrix.eq_linearVariationOfConstants_of_hasDerivAt hT hx_cont hf_int hderiv t ht
  rw [Matrix.linearVariationOfConstants_def, hx.1, Matrix.mulVec_zero, zero_add] at hvoc
  have hsub_eq :
      (∫ s in (0 : ℝ)..t, NormedSpace.exp ((t - s) • A) *ᵥ f s) =
        ∫ t₁ in (0 : ℝ)..t, NormedSpace.exp (t₁ • A) *ᵥ f (t - t₁) := by
    have h := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := t)
      (fun s ↦ NormedSpace.exp ((t - s) • A) *ᵥ f s) t
    simpa only [sub_self, sub_zero, sub_sub_cancel] using h.symm
  have hsub_map : ∀ t₁ ∈ Set.Icc 0 t, t - t₁ ∈ Set.Icc 0 T :=
    fun t₁ ht₁ ↦ ⟨sub_nonneg.mpr ht₁.2, (sub_le_self t ht₁.1).trans ht.2⟩
  have hcont_sub : ContinuousOn (fun t₁ : ℝ ↦ t - t₁) (Set.Icc 0 t) :=
    continuousOn_const.sub continuousOn_id
  have hg1_cont :
      ContinuousOn (fun t₁ ↦ NormedSpace.exp (t₁ • A) *ᵥ (u (t - t₁) • b)) (Set.Icc 0 t) :=
    continuousOn_exp_smul_mulVec A continuousOn_id
      ((hu_cont.comp hcont_sub hsub_map).smul continuousOn_const)
  have hg2_cont :
      ContinuousOn (fun t₁ ↦ NormedSpace.exp (t₁ • A) *ᵥ
        (u (t - t₁) • (M *ᵥ x (t - t₁)) + (G *ᵥ x (t - t₁)) * (F *ᵥ x (t - t₁))))
        (Set.Icc 0 t) := by
    have hx_sub := hx_cont.comp hcont_sub hsub_map
    have hu_sub := hu_cont.comp hcont_sub hsub_map
    have hMx := (mulVecCLM M).continuous.comp_continuousOn hx_sub
    have hGx := (mulVecCLM G).continuous.comp_continuousOn hx_sub
    have hFx := (mulVecCLM F).continuous.comp_continuousOn hx_sub
    exact continuousOn_exp_smul_mulVec A continuousOn_id
      ((hu_sub.smul hMx).add (hGx.mul hFx))
  have hg1_int :
      IntervalIntegrable (fun t₁ ↦ NormedSpace.exp (t₁ • A) *ᵥ (u (t - t₁) • b)) volume 0 t := by
    refine ContinuousOn.intervalIntegrable ?_
    rwa [Set.uIcc_of_le ht.1]
  have hg2_int :
      IntervalIntegrable (fun t₁ ↦ NormedSpace.exp (t₁ • A) *ᵥ
        (u (t - t₁) • (M *ᵥ x (t - t₁)) + (G *ᵥ x (t - t₁)) * (F *ᵥ x (t - t₁))))
        volume 0 t := by
    refine ContinuousOn.intervalIntegrable ?_
    rwa [Set.uIcc_of_le ht.1]
  rw [hvoc, hsub_eq, volterraTerm1_def, volterraPicardRem1_def,
    ← intervalIntegral.integral_add hg1_int hg2_int]
  refine intervalIntegral.integral_congr fun t₁ _ ↦ ?_
  dsimp [f]
  rw [Matrix.mulVec_add]

end FirstOrderVolterra

/-! ### 2. Second-Order Volterra Kernels and First Picard Substitution -/

section SecondOrderVolterra

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Second-order bilinear Volterra convolution term
$\int_0^t \int_0^{t - t_1} e^{A t_1} M e^{A t_2} b\, u(t - t_1 - t_2) u(t - t_1)\,dt_2\,dt_1$. -/
@[expose] noncomputable def volterraTerm2Bilin (A M : Matrix n n ℝ) (b : n → ℝ) (u : ℝ → ℝ)
    (t : ℝ) : n → ℝ :=
  ∫ t₁ in (0 : ℝ)..t, ∫ t₂ in (0 : ℝ)..(t - t₁),
    NormedSpace.exp (t₁ • A) *ᵥ
      (M *ᵥ (NormedSpace.exp (t₂ • A) *ᵥ ((u (t - t₁ - t₂) * u (t - t₁)) • b)))

/-- Defining integral formula for `volterraTerm2Bilin`. -/
theorem volterraTerm2Bilin_def (A M : Matrix n n ℝ) (b : n → ℝ) (u : ℝ → ℝ) (t : ℝ) :
    volterraTerm2Bilin A M b u t =
      ∫ t₁ in (0 : ℝ)..t, ∫ t₂ in (0 : ℝ)..(t - t₁),
        NormedSpace.exp (t₁ • A) *ᵥ
          (M *ᵥ (NormedSpace.exp (t₂ • A) *ᵥ ((u (t - t₁ - t₂) * u (t - t₁)) • b))) := rfl

/-- Coordinate evaluation of `volterraTerm2Bilin`. -/
theorem volterraTerm2Bilin_apply (A M : Matrix n n ℝ) (b : n → ℝ) (u : ℝ → ℝ)
    (t : ℝ) (i : n) :
    volterraTerm2Bilin A M b u t i =
      (∫ t₁ in (0 : ℝ)..t, ∫ t₂ in (0 : ℝ)..(t - t₁),
        NormedSpace.exp (t₁ • A) *ᵥ
          (M *ᵥ (NormedSpace.exp (t₂ • A) *ᵥ ((u (t - t₁ - t₂) * u (t - t₁)) • b)))) i := rfl

/-- At `t = 0`, `volterraTerm2Bilin` vanishes. -/
@[simp]
theorem volterraTerm2Bilin_zero (A M : Matrix n n ℝ) (b : n → ℝ) (u : ℝ → ℝ) :
    volterraTerm2Bilin A M b u 0 = 0 := by
  simp [volterraTerm2Bilin_def]

/-- Second-order quadratic Volterra convolution term
$\int_0^t \int_0^{t - t_1} \int_0^{t - t_1}
e^{A t_1}\bigl((G e^{A t_2} b) \odot (F e^{A t_3} b)\bigr)
u(t - t_1 - t_2) u(t - t_1 - t_3)\,dt_3\,dt_2\,dt_1$. -/
@[expose] noncomputable def volterraTerm2Quad (A G F : Matrix n n ℝ) (b : n → ℝ) (u : ℝ → ℝ)
    (t : ℝ) : n → ℝ :=
  ∫ t₁ in (0 : ℝ)..t, ∫ t₂ in (0 : ℝ)..(t - t₁), ∫ t₃ in (0 : ℝ)..(t - t₁),
    NormedSpace.exp (t₁ • A) *ᵥ
      ((u (t - t₁ - t₂) * u (t - t₁ - t₃)) •
        ((G *ᵥ (NormedSpace.exp (t₂ • A) *ᵥ b)) *
          (F *ᵥ (NormedSpace.exp (t₃ • A) *ᵥ b))))

/-- Defining integral formula for `volterraTerm2Quad`. -/
theorem volterraTerm2Quad_def (A G F : Matrix n n ℝ) (b : n → ℝ) (u : ℝ → ℝ) (t : ℝ) :
    volterraTerm2Quad A G F b u t =
      ∫ t₁ in (0 : ℝ)..t, ∫ t₂ in (0 : ℝ)..(t - t₁), ∫ t₃ in (0 : ℝ)..(t - t₁),
        NormedSpace.exp (t₁ • A) *ᵥ
          ((u (t - t₁ - t₂) * u (t - t₁ - t₃)) •
            ((G *ᵥ (NormedSpace.exp (t₂ • A) *ᵥ b)) *
              (F *ᵥ (NormedSpace.exp (t₃ • A) *ᵥ b)))) := rfl

/-- Coordinate evaluation of `volterraTerm2Quad`. -/
theorem volterraTerm2Quad_apply (A G F : Matrix n n ℝ) (b : n → ℝ) (u : ℝ → ℝ)
    (t : ℝ) (i : n) :
    volterraTerm2Quad A G F b u t i =
      (∫ t₁ in (0 : ℝ)..t, ∫ t₂ in (0 : ℝ)..(t - t₁), ∫ t₃ in (0 : ℝ)..(t - t₁),
        NormedSpace.exp (t₁ • A) *ᵥ
          ((u (t - t₁ - t₂) * u (t - t₁ - t₃)) •
            ((G *ᵥ (NormedSpace.exp (t₂ • A) *ᵥ b)) *
              (F *ᵥ (NormedSpace.exp (t₃ • A) *ᵥ b))))) i := rfl

/-- At `t = 0`, `volterraTerm2Quad` vanishes. -/
@[simp]
theorem volterraTerm2Quad_zero (A G F : Matrix n n ℝ) (b : n → ℝ) (u : ℝ → ℝ) :
    volterraTerm2Quad A G F b u 0 = 0 := by
  simp [volterraTerm2Quad_def]

/-- Explicit remainder after the first Picard substitution, collecting the higher-order bilinear
and quadratic cross/remainder terms in `volterraTerm1` and `volterraPicardRem1`. -/
@[expose] noncomputable def volterraPicardRem2 (A G F M : Matrix n n ℝ) (b : n → ℝ) (u : ℝ → ℝ)
    (x : ℝ → n → ℝ) (t : ℝ) : n → ℝ :=
  ∫ t₁ in (0 : ℝ)..t,
    let x₁ := volterraTerm1 A b u (t - t₁)
    let r₁ := volterraPicardRem1 A G F M u x (t - t₁)
    NormedSpace.exp (t₁ • A) *ᵥ
      (u (t - t₁) • (M *ᵥ r₁) +
        ((G *ᵥ x₁) * (F *ᵥ r₁) + (G *ᵥ r₁) * (F *ᵥ x₁) + (G *ᵥ r₁) * (F *ᵥ r₁)))

/-- Defining integral formula for `volterraPicardRem2`. -/
theorem volterraPicardRem2_def (A G F M : Matrix n n ℝ) (b : n → ℝ) (u : ℝ → ℝ)
    (x : ℝ → n → ℝ) (t : ℝ) :
    volterraPicardRem2 A G F M b u x t =
      ∫ t₁ in (0 : ℝ)..t,
        let x₁ := volterraTerm1 A b u (t - t₁)
        let r₁ := volterraPicardRem1 A G F M u x (t - t₁)
        NormedSpace.exp (t₁ • A) *ᵥ
          (u (t - t₁) • (M *ᵥ r₁) +
            ((G *ᵥ x₁) * (F *ᵥ r₁) + (G *ᵥ r₁) * (F *ᵥ x₁) + (G *ᵥ r₁) * (F *ᵥ r₁))) := rfl

/-- Coordinate evaluation of `volterraPicardRem2`. -/
theorem volterraPicardRem2_apply (A G F M : Matrix n n ℝ) (b : n → ℝ) (u : ℝ → ℝ)
    (x : ℝ → n → ℝ) (t : ℝ) (i : n) :
    volterraPicardRem2 A G F M b u x t i =
      (∫ t₁ in (0 : ℝ)..t,
        let x₁ := volterraTerm1 A b u (t - t₁)
        let r₁ := volterraPicardRem1 A G F M u x (t - t₁)
        NormedSpace.exp (t₁ • A) *ᵥ
          (u (t - t₁) • (M *ᵥ r₁) +
            ((G *ᵥ x₁) * (F *ᵥ r₁) + (G *ᵥ r₁) * (F *ᵥ x₁) + (G *ᵥ r₁) * (F *ᵥ r₁)))) i := rfl

/-- At `t = 0`, `volterraPicardRem2` vanishes. -/
@[simp]
theorem volterraPicardRem2_zero (A G F M : Matrix n n ℝ) (b : n → ℝ) (u : ℝ → ℝ)
    (x : ℝ → n → ℝ) :
    volterraPicardRem2 A G F M b u x 0 = 0 := by
  simp [volterraPicardRem2_def]

private lemma continuousOn_volterraTerm1 (A : Matrix n n ℝ) (b : n → ℝ) {u : ℝ → ℝ}
    {T : ℝ} (hT : 0 ≤ T) (hu_cont : ContinuousOn u (Set.Icc 0 T)) :
    ContinuousOn (volterraTerm1 A b u) (Set.Icc 0 T) := by
  have heq :
      volterraTerm1 A b u =
        fun s ↦ ∫ τ in (0 : ℝ)..s, NormedSpace.exp ((s - τ) • A) *ᵥ (u τ • b) := by
    refine funext fun s ↦ ?_
    rw [volterraTerm1_def]
    have h := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := s)
      (fun τ ↦ NormedSpace.exp (τ • A) *ᵥ (u (s - τ) • b)) s
    simpa only [sub_self, sub_zero, sub_sub_cancel] using h.symm
  rw [heq]
  exact continuousOn_intervalIntegral_param isCompact_Icc hT continuousOn_id (fun _ hs ↦ hs)
    (continuousOn_exp_smul_mulVec A (continuousOn_fst.sub continuousOn_snd)
      ((hu_cont.comp continuous_snd.continuousOn
        fun (p : ℝ × ℝ) (hp : p ∈ Set.Icc 0 T ×ˢ Set.Icc 0 T) ↦ hp.2).smul
        continuousOn_const))

private lemma continuousOn_volterraPicardRem1 (A G F M : Matrix n n ℝ) {u : ℝ → ℝ}
    {x : ℝ → n → ℝ} {T : ℝ} (hT : 0 ≤ T) (hx_cont : ContinuousOn x (Set.Icc 0 T))
    (hu_cont : ContinuousOn u (Set.Icc 0 T)) :
    ContinuousOn (volterraPicardRem1 A G F M u x) (Set.Icc 0 T) := by
  let ψ : ℝ → n → ℝ := fun τ ↦ u τ • (M *ᵥ x τ) + (G *ᵥ x τ) * (F *ᵥ x τ)
  have hψ : ContinuousOn ψ (Set.Icc 0 T) :=
    (hu_cont.smul ((mulVecCLM M).continuous.comp_continuousOn hx_cont)).add
      (((mulVecCLM G).continuous.comp_continuousOn hx_cont).mul
        ((mulVecCLM F).continuous.comp_continuousOn hx_cont))
  have heq :
      volterraPicardRem1 A G F M u x =
        fun s ↦ ∫ τ in (0 : ℝ)..s, NormedSpace.exp ((s - τ) • A) *ᵥ ψ τ := by
    refine funext fun s ↦ ?_
    rw [volterraPicardRem1_def]
    have h := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := s)
      (fun τ ↦ NormedSpace.exp (τ • A) *ᵥ ψ (s - τ)) s
    simpa only [sub_self, sub_zero, sub_sub_cancel] using h.symm
  rw [heq]
  exact continuousOn_intervalIntegral_param isCompact_Icc hT continuousOn_id (fun _ hs ↦ hs)
    (continuousOn_exp_smul_mulVec A (continuousOn_fst.sub continuousOn_snd)
      (hψ.comp continuous_snd.continuousOn
        fun (p : ℝ × ℝ) (hp : p ∈ Set.Icc 0 T ×ˢ Set.Icc 0 T) ↦ hp.2))

private lemma volterraPicardRem1_eq (A G F M : Matrix n n ℝ) (b : n → ℝ) {u : ℝ → ℝ}
    {x : ℝ → n → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hu_cont : ContinuousOn u (Set.Icc 0 T))
    (hx : IsQBSHTrajectoryOn A G F M b u x (Set.Icc 0 T))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    volterraPicardRem1 A G F M u x t =
      volterraTerm2Bilin A M b u t + volterraTerm2Quad A G F b u t +
        volterraPicardRem2 A G F M b u x t := by
  have hx_cont : ContinuousOn x (Set.Icc 0 T) := fun s hs ↦ (hx.2 s hs).continuousWithinAt
  let x₁ : ℝ → n → ℝ := volterraTerm1 A b u
  let r₁ : ℝ → n → ℝ := volterraPicardRem1 A G F M u x
  have hx₁_cont : ContinuousOn x₁ (Set.Icc 0 T) := continuousOn_volterraTerm1 A b hT hu_cont
  have hr₁_cont : ContinuousOn r₁ (Set.Icc 0 T) :=
    continuousOn_volterraPicardRem1 A G F M hT hx_cont hu_cont
  have hsub_map : ∀ t₁ ∈ Set.Icc 0 t, t - t₁ ∈ Set.Icc 0 T :=
    fun t₁ ht₁ ↦ ⟨sub_nonneg.mpr ht₁.2, (sub_le_self t ht₁.1).trans ht.2⟩
  have hcont_sub : ContinuousOn (fun t₁ : ℝ ↦ t - t₁) (Set.Icc 0 t) :=
    continuousOn_const.sub continuousOn_id
  -- Pointwise identity for the bilinear inner integral at each `t₁ ∈ [0, t]`
  have hbilin_pt : ∀ t₁ ∈ Set.Icc 0 t,
      NormedSpace.exp (t₁ • A) *ᵥ (u (t - t₁) • (M *ᵥ x₁ (t - t₁))) =
        ∫ t₂ in (0 : ℝ)..(t - t₁),
          NormedSpace.exp (t₁ • A) *ᵥ
            (M *ᵥ (NormedSpace.exp (t₂ • A) *ᵥ ((u (t - t₁ - t₂) * u (t - t₁)) • b))) := by
    intro t₁ ht₁
    have hs : 0 ≤ t - t₁ := sub_nonneg.mpr ht₁.2
    have h_int : IntervalIntegrable
        (fun t₂ ↦ NormedSpace.exp (t₂ • A) *ᵥ (u ((t - t₁) - t₂) • b)) volume 0 (t - t₁) := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hs]
      refine continuousOn_exp_smul_mulVec A continuousOn_id ?_
      refine (hu_cont.comp (continuousOn_const.sub continuousOn_id) ?_).smul continuousOn_const
      intro t₂ ht₂
      dsimp only [Pi.sub_apply, id_eq]
      exact ⟨sub_nonneg.mpr ht₂.2, by linarith [ht₁.1, ht₂.1, ht.2]⟩
    let L : (n → ℝ) →L[ℝ] (n → ℝ) :=
      (mulVecCLM (NormedSpace.exp (t₁ • A))).comp
        ((u (t - t₁) • ContinuousLinearMap.id ℝ (n → ℝ)).comp (mulVecCLM M))
    have hcomm := L.intervalIntegral_comp_comm h_int
    change ∫ t₂ in (0 : ℝ)..(t - t₁),
        NormedSpace.exp (t₁ • A) *ᵥ
          (u (t - t₁) • (M *ᵥ (NormedSpace.exp (t₂ • A) *ᵥ (u ((t - t₁) - t₂) • b)))) =
      NormedSpace.exp (t₁ • A) *ᵥ (u (t - t₁) • (M *ᵥ x₁ (t - t₁))) at hcomm
    rw [← hcomm]
    refine intervalIntegral.integral_congr fun t₂ _ ↦ ?_
    congr 1
    simp only [Matrix.mulVec_smul, smul_smul, sub_sub]
    congr 1
    ring
  -- Pointwise identity for the quadratic inner double integral at each `t₁ ∈ [0, t]`
  have hquad_pt : ∀ t₁ ∈ Set.Icc 0 t,
      NormedSpace.exp (t₁ • A) *ᵥ ((G *ᵥ x₁ (t - t₁)) * (F *ᵥ x₁ (t - t₁))) =
        ∫ t₂ in (0 : ℝ)..(t - t₁), ∫ t₃ in (0 : ℝ)..(t - t₁),
          NormedSpace.exp (t₁ • A) *ᵥ
            ((u (t - t₁ - t₂) * u (t - t₁ - t₃)) •
              ((G *ᵥ (NormedSpace.exp (t₂ • A) *ᵥ b)) *
                (F *ᵥ (NormedSpace.exp (t₃ • A) *ᵥ b)))) := by
    intro t₁ ht₁
    have hs : 0 ≤ t - t₁ := sub_nonneg.mpr ht₁.2
    have h_int : IntervalIntegrable
        (fun t₂ ↦ NormedSpace.exp (t₂ • A) *ᵥ (u ((t - t₁) - t₂) • b)) volume 0 (t - t₁) := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hs]
      refine continuousOn_exp_smul_mulVec A continuousOn_id ?_
      refine (hu_cont.comp (continuousOn_const.sub continuousOn_id) ?_).smul continuousOn_const
      intro t₂ ht₂
      dsimp only [Pi.sub_apply, id_eq]
      exact ⟨sub_nonneg.mpr ht₂.2, by linarith [ht₁.1, ht₂.1, ht.2]⟩
    have hGx₁ :
        G *ᵥ x₁ (t - t₁) =
          ∫ t₂ in (0 : ℝ)..(t - t₁),
            u (t - t₁ - t₂) • (G *ᵥ (NormedSpace.exp (t₂ • A) *ᵥ b)) := by
      have hc := (mulVecCLM G).intervalIntegral_comp_comm h_int
      change ∫ t₂ in (0 : ℝ)..(t - t₁),
          G *ᵥ (NormedSpace.exp (t₂ • A) *ᵥ (u ((t - t₁) - t₂) • b)) =
        G *ᵥ x₁ (t - t₁) at hc
      rw [← hc]
      refine intervalIntegral.integral_congr fun t₂ _ ↦ ?_
      rw [Matrix.mulVec_smul, Matrix.mulVec_smul, sub_sub]
    have hFx₁ :
        F *ᵥ x₁ (t - t₁) =
          ∫ t₃ in (0 : ℝ)..(t - t₁),
            u (t - t₁ - t₃) • (F *ᵥ (NormedSpace.exp (t₃ • A) *ᵥ b)) := by
      have hc := (mulVecCLM F).intervalIntegral_comp_comm h_int
      change ∫ t₃ in (0 : ℝ)..(t - t₁),
          F *ᵥ (NormedSpace.exp (t₃ • A) *ᵥ (u ((t - t₁) - t₃) • b)) =
        F *ᵥ x₁ (t - t₁) at hc
      rw [← hc]
      refine intervalIntegral.integral_congr fun t₃ _ ↦ ?_
      rw [Matrix.mulVec_smul, Matrix.mulVec_smul, sub_sub]
    have hG_cont : ContinuousOn
        (fun t₂ ↦ u (t - t₁ - t₂) • (G *ᵥ (NormedSpace.exp (t₂ • A) *ᵥ b)))
        (Set.Icc 0 (t - t₁)) := by
      refine (hu_cont.comp (continuousOn_const.sub continuousOn_id) ?_).smul
        ((mulVecCLM G).continuous.comp_continuousOn
          (continuousOn_exp_smul_mulVec A continuousOn_id continuousOn_const))
      intro t₂ ht₂
      dsimp only [Pi.sub_apply, id_eq]
      exact ⟨sub_nonneg.mpr ht₂.2, by linarith [ht₁.1, ht₂.1, ht.2]⟩
    have hF_cont : ContinuousOn
        (fun t₃ ↦ u (t - t₁ - t₃) • (F *ᵥ (NormedSpace.exp (t₃ • A) *ᵥ b)))
        (Set.Icc 0 (t - t₁)) := by
      refine (hu_cont.comp (continuousOn_const.sub continuousOn_id) ?_).smul
        ((mulVecCLM F).continuous.comp_continuousOn
          (continuousOn_exp_smul_mulVec A continuousOn_id continuousOn_const))
      intro t₃ ht₃
      dsimp only [Pi.sub_apply, id_eq]
      exact ⟨sub_nonneg.mpr ht₃.2, by linarith [ht₁.1, ht₃.1, ht.2]⟩
    rw [hGx₁, hFx₁, intervalIntegral_mul_intervalIntegral hs hG_cont hF_cont]
    have hjoint_GF : ContinuousOn
        (fun p : ℝ × ℝ ↦
          (u (t - t₁ - p.1) • (G *ᵥ (NormedSpace.exp (p.1 • A) *ᵥ b))) *
            (u (t - t₁ - p.2) • (F *ᵥ (NormedSpace.exp (p.2 • A) *ᵥ b))))
        (Set.Icc 0 (t - t₁) ×ˢ Set.Icc 0 (t - t₁)) :=
      (hG_cont.comp continuous_fst.continuousOn
        fun (p : ℝ × ℝ) (hp : p ∈ Set.Icc 0 (t - t₁) ×ˢ Set.Icc 0 (t - t₁)) ↦ hp.1).mul
        (hF_cont.comp continuous_snd.continuousOn
          fun (p : ℝ × ℝ) (hp : p ∈ Set.Icc 0 (t - t₁) ×ˢ Set.Icc 0 (t - t₁)) ↦ hp.2)
    have hinner_GF_cont : ContinuousOn
        (fun t₂ ↦ ∫ t₃ in (0 : ℝ)..(t - t₁),
          (u (t - t₁ - t₂) • (G *ᵥ (NormedSpace.exp (t₂ • A) *ᵥ b))) *
            (u (t - t₁ - t₃) • (F *ᵥ (NormedSpace.exp (t₃ • A) *ᵥ b))))
        (Set.Icc 0 (t - t₁)) :=
      continuousOn_intervalIntegral_fixed hs hjoint_GF
    have houter_GF_int : IntervalIntegrable
        (fun t₂ ↦ ∫ t₃ in (0 : ℝ)..(t - t₁),
          (u (t - t₁ - t₂) • (G *ᵥ (NormedSpace.exp (t₂ • A) *ᵥ b))) *
            (u (t - t₁ - t₃) • (F *ᵥ (NormedSpace.exp (t₃ • A) *ᵥ b))))
        volume 0 (t - t₁) := by
      refine ContinuousOn.intervalIntegrable ?_
      rwa [Set.uIcc_of_le hs]
    let E₁ := mulVecCLM (NormedSpace.exp (t₁ • A))
    have hc_outer := E₁.intervalIntegral_comp_comm houter_GF_int
    change ∫ t₂ in (0 : ℝ)..(t - t₁),
        NormedSpace.exp (t₁ • A) *ᵥ
          (∫ t₃ in (0 : ℝ)..(t - t₁),
            (u (t - t₁ - t₂) • (G *ᵥ (NormedSpace.exp (t₂ • A) *ᵥ b))) *
              (u (t - t₁ - t₃) • (F *ᵥ (NormedSpace.exp (t₃ • A) *ᵥ b)))) =
      NormedSpace.exp (t₁ • A) *ᵥ
        (∫ t₂ in (0 : ℝ)..(t - t₁), ∫ t₃ in (0 : ℝ)..(t - t₁),
          (u (t - t₁ - t₂) • (G *ᵥ (NormedSpace.exp (t₂ • A) *ᵥ b))) *
            (u (t - t₁ - t₃) • (F *ᵥ (NormedSpace.exp (t₃ • A) *ᵥ b)))) at hc_outer
    rw [← hc_outer]
    refine intervalIntegral.integral_congr fun t₂ ht₂ ↦ ?_
    rw [Set.uIcc_of_le hs] at ht₂
    have hinner_t₂_int : IntervalIntegrable
        (fun t₃ ↦
          (u (t - t₁ - t₂) • (G *ᵥ (NormedSpace.exp (t₂ • A) *ᵥ b))) *
            (u (t - t₁ - t₃) • (F *ᵥ (NormedSpace.exp (t₃ • A) *ᵥ b))))
        volume 0 (t - t₁) := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hs]
      exact continuousOn_const.mul hF_cont
    have hc_inner := E₁.intervalIntegral_comp_comm hinner_t₂_int
    change ∫ t₃ in (0 : ℝ)..(t - t₁),
        NormedSpace.exp (t₁ • A) *ᵥ
          ((u (t - t₁ - t₂) • (G *ᵥ (NormedSpace.exp (t₂ • A) *ᵥ b))) *
            (u (t - t₁ - t₃) • (F *ᵥ (NormedSpace.exp (t₃ • A) *ᵥ b)))) =
      NormedSpace.exp (t₁ • A) *ᵥ
        (∫ t₃ in (0 : ℝ)..(t - t₁),
          (u (t - t₁ - t₂) • (G *ᵥ (NormedSpace.exp (t₂ • A) *ᵥ b))) *
            (u (t - t₁ - t₃) • (F *ᵥ (NormedSpace.exp (t₃ • A) *ᵥ b)))) at hc_inner
    rw [← hc_inner]
    refine intervalIntegral.integral_congr fun t₃ _ ↦ ?_
    congr 1
    ext i
    simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
    ring
  -- Continuity of the three outer integrands on `[0, t]`
  have h1_cont : ContinuousOn
      (fun t₁ ↦ NormedSpace.exp (t₁ • A) *ᵥ (u (t - t₁) • (M *ᵥ x₁ (t - t₁))))
      (Set.Icc 0 t) :=
    continuousOn_exp_smul_mulVec A continuousOn_id
      ((hu_cont.comp hcont_sub hsub_map).smul
        ((mulVecCLM M).continuous.comp_continuousOn (hx₁_cont.comp hcont_sub hsub_map)))
  have h2_cont : ContinuousOn
      (fun t₁ ↦ NormedSpace.exp (t₁ • A) *ᵥ ((G *ᵥ x₁ (t - t₁)) * (F *ᵥ x₁ (t - t₁))))
      (Set.Icc 0 t) := by
    have hx₁_sub := hx₁_cont.comp hcont_sub hsub_map
    exact continuousOn_exp_smul_mulVec A continuousOn_id
      (((mulVecCLM G).continuous.comp_continuousOn hx₁_sub).mul
        ((mulVecCLM F).continuous.comp_continuousOn hx₁_sub))
  have h3_cont : ContinuousOn
      (fun t₁ ↦
        let s := t - t₁
        NormedSpace.exp (t₁ • A) *ᵥ
          (u s • (M *ᵥ r₁ s) +
            ((G *ᵥ x₁ s) * (F *ᵥ r₁ s) + (G *ᵥ r₁ s) * (F *ᵥ x₁ s) + (G *ᵥ r₁ s) * (F *ᵥ r₁ s))))
      (Set.Icc 0 t) := by
    have hu_sub := hu_cont.comp hcont_sub hsub_map
    have hx₁_sub := hx₁_cont.comp hcont_sub hsub_map
    have hr₁_sub := hr₁_cont.comp hcont_sub hsub_map
    have hGx₁ := (mulVecCLM G).continuous.comp_continuousOn hx₁_sub
    have hFx₁ := (mulVecCLM F).continuous.comp_continuousOn hx₁_sub
    have hGr₁ := (mulVecCLM G).continuous.comp_continuousOn hr₁_sub
    have hFr₁ := (mulVecCLM F).continuous.comp_continuousOn hr₁_sub
    have hMr₁ := (mulVecCLM M).continuous.comp_continuousOn hr₁_sub
    exact continuousOn_exp_smul_mulVec A continuousOn_id
      ((hu_sub.smul hMr₁).add (((hGx₁.mul hFr₁).add (hGr₁.mul hFx₁)).add (hGr₁.mul hFr₁)))
  have h1_int : IntervalIntegrable
      (fun t₁ ↦ NormedSpace.exp (t₁ • A) *ᵥ (u (t - t₁) • (M *ᵥ x₁ (t - t₁)))) volume 0 t := by
    refine ContinuousOn.intervalIntegrable ?_
    rwa [Set.uIcc_of_le ht.1]
  have h2_int : IntervalIntegrable
      (fun t₁ ↦ NormedSpace.exp (t₁ • A) *ᵥ ((G *ᵥ x₁ (t - t₁)) * (F *ᵥ x₁ (t - t₁))))
      volume 0 t := by
    refine ContinuousOn.intervalIntegrable ?_
    rwa [Set.uIcc_of_le ht.1]
  have h3_int : IntervalIntegrable
      (fun t₁ ↦
        let s := t - t₁
        NormedSpace.exp (t₁ • A) *ᵥ
          (u s • (M *ᵥ r₁ s) +
            ((G *ᵥ x₁ s) * (F *ᵥ r₁ s) + (G *ᵥ r₁ s) * (F *ᵥ x₁ s) + (G *ᵥ r₁ s) * (F *ᵥ r₁ s))))
      volume 0 t := by
    refine ContinuousOn.intervalIntegrable ?_
    rwa [Set.uIcc_of_le ht.1]
  have h2B_eq :
      (∫ t₁ in (0 : ℝ)..t, NormedSpace.exp (t₁ • A) *ᵥ (u (t - t₁) • (M *ᵥ x₁ (t - t₁)))) =
        volterraTerm2Bilin A M b u t := by
    rw [volterraTerm2Bilin_def]
    refine intervalIntegral.integral_congr fun t₁ ht₁ ↦ ?_
    rw [Set.uIcc_of_le ht.1] at ht₁
    exact hbilin_pt t₁ ht₁
  have h2Q_eq :
      (∫ t₁ in (0 : ℝ)..t, NormedSpace.exp (t₁ • A) *ᵥ ((G *ᵥ x₁ (t - t₁)) * (F *ᵥ x₁ (t - t₁)))) =
        volterraTerm2Quad A G F b u t := by
    rw [volterraTerm2Quad_def]
    refine intervalIntegral.integral_congr fun t₁ ht₁ ↦ ?_
    rw [Set.uIcc_of_le ht.1] at ht₁
    exact hquad_pt t₁ ht₁
  rw [← h2B_eq, ← h2Q_eq, volterraPicardRem2_def,
    ← intervalIntegral.integral_add h1_int h2_int,
    ← intervalIntegral.integral_add (h1_int.add h2_int) h3_int,
    volterraPicardRem1_def]
  refine intervalIntegral.integral_congr fun t₁ ht₁ ↦ ?_
  rw [Set.uIcc_of_le ht.1] at ht₁
  have hxs : x (t - t₁) = x₁ (t - t₁) + r₁ (t - t₁) :=
    qbsh_integralEq hT hu_cont hx (hsub_map t₁ ht₁)
  dsimp only [x₁, r₁] at hxs ⊢
  rw [hxs, ← Matrix.mulVec_add, ← Matrix.mulVec_add]
  congr 1
  simp only [Matrix.mulVec_add, smul_add]
  ext i
  simp only [Pi.add_apply, Pi.mul_apply]
  ring

/-- **Second-order Volterra expansion (`\eqref{xtt}`)**: substituting the variation-of-constants
integral equation once into `volterraPicardRem1` expands any continuous QBSH trajectory $x$ on
$[0, T]$ as
$x(t) = \mathrm{volterraTerm1}(t) + \mathrm{volterraTerm2Bilin}(t) +
\mathrm{volterraTerm2Quad}(t) + \mathrm{volterraPicardRem2}(t)$ for all $t \in [0, T]$. -/
theorem qbsh_volterra_second_order {A G F M : Matrix n n ℝ} {b : n → ℝ} {u : ℝ → ℝ}
    {x : ℝ → n → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hu_cont : ContinuousOn u (Set.Icc 0 T))
    (hx : IsQBSHTrajectoryOn A G F M b u x (Set.Icc 0 T))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    x t = volterraTerm1 A b u t + volterraTerm2Bilin A M b u t +
      volterraTerm2Quad A G F b u t + volterraPicardRem2 A G F M b u x t := by
  rw [qbsh_integralEq hT hu_cont hx ht,
    volterraPicardRem1_eq A G F M b hT hu_cont hx ht]
  abel

end SecondOrderVolterra

/-! ### 3. Third-Order Bilinear Volterra Kernel and Proposition 2.1 -/

section ThirdOrderVolterra

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Third-order bilinear Volterra convolution term
$\int_0^t \int_0^{t - t_1} \int_0^{t - t_1 - t_2}
e^{A t_1} M e^{A t_2} M e^{A t_3} b\,
u(t - t_1 - t_2 - t_3) u(t - t_1 - t_2) u(t - t_1)\,dt_3\,dt_2\,dt_1$. -/
@[expose] noncomputable def volterraTerm3Bilin (A M : Matrix n n ℝ) (b : n → ℝ) (u : ℝ → ℝ)
    (t : ℝ) : n → ℝ :=
  ∫ t₁ in (0 : ℝ)..t, ∫ t₂ in (0 : ℝ)..(t - t₁), ∫ t₃ in (0 : ℝ)..(t - t₁ - t₂),
    NormedSpace.exp (t₁ • A) *ᵥ
      (M *ᵥ (NormedSpace.exp (t₂ • A) *ᵥ
        (M *ᵥ (NormedSpace.exp (t₃ • A) *ᵥ
          ((u (t - t₁ - t₂ - t₃) * u (t - t₁ - t₂) * u (t - t₁)) • b)))))

/-- Defining integral formula for `volterraTerm3Bilin`. -/
theorem volterraTerm3Bilin_def (A M : Matrix n n ℝ) (b : n → ℝ) (u : ℝ → ℝ) (t : ℝ) :
    volterraTerm3Bilin A M b u t =
      ∫ t₁ in (0 : ℝ)..t, ∫ t₂ in (0 : ℝ)..(t - t₁), ∫ t₃ in (0 : ℝ)..(t - t₁ - t₂),
        NormedSpace.exp (t₁ • A) *ᵥ
          (M *ᵥ (NormedSpace.exp (t₂ • A) *ᵥ
            (M *ᵥ (NormedSpace.exp (t₃ • A) *ᵥ
              ((u (t - t₁ - t₂ - t₃) * u (t - t₁ - t₂) * u (t - t₁)) • b))))) := rfl

/-- Coordinate evaluation of `volterraTerm3Bilin`. -/
theorem volterraTerm3Bilin_apply (A M : Matrix n n ℝ) (b : n → ℝ) (u : ℝ → ℝ)
    (t : ℝ) (i : n) :
    volterraTerm3Bilin A M b u t i =
      (∫ t₁ in (0 : ℝ)..t, ∫ t₂ in (0 : ℝ)..(t - t₁), ∫ t₃ in (0 : ℝ)..(t - t₁ - t₂),
        NormedSpace.exp (t₁ • A) *ᵥ
          (M *ᵥ (NormedSpace.exp (t₂ • A) *ᵥ
            (M *ᵥ (NormedSpace.exp (t₃ • A) *ᵥ
              ((u (t - t₁ - t₂ - t₃) * u (t - t₁ - t₂) * u (t - t₁)) • b)))))) i := rfl

/-- At `t = 0`, `volterraTerm3Bilin` vanishes. -/
@[simp]
theorem volterraTerm3Bilin_zero (A M : Matrix n n ℝ) (b : n → ℝ) (u : ℝ → ℝ) :
    volterraTerm3Bilin A M b u 0 = 0 := by
  simp [volterraTerm3Bilin_def]

/-- Explicit remainder after the second Picard substitution, collecting the higher-order
bilinear and quadratic terms beyond `volterraTerm3Bilin`. -/
@[expose] noncomputable def volterraPicardRem3 (A G F M : Matrix n n ℝ) (b : n → ℝ) (u : ℝ → ℝ)
    (x : ℝ → n → ℝ) (t : ℝ) : n → ℝ :=
  (∫ t₁ in (0 : ℝ)..t, ∫ t₂ in (0 : ℝ)..(t - t₁),
    NormedSpace.exp (t₁ • A) *ᵥ
      (u (t - t₁) • (M *ᵥ (NormedSpace.exp (t₂ • A) *ᵥ
        (u (t - t₁ - t₂) • (M *ᵥ volterraPicardRem1 A G F M u x (t - t₁ - t₂)) +
          (G *ᵥ x (t - t₁ - t₂)) * (F *ᵥ x (t - t₁ - t₂))))))) +
  ∫ t₁ in (0 : ℝ)..t,
    let x₁ := volterraTerm1 A b u (t - t₁)
    let r₁ := volterraPicardRem1 A G F M u x (t - t₁)
    NormedSpace.exp (t₁ • A) *ᵥ
      ((G *ᵥ x₁) * (F *ᵥ r₁) + (G *ᵥ r₁) * (F *ᵥ x₁) + (G *ᵥ r₁) * (F *ᵥ r₁))

/-- Defining integral formula for `volterraPicardRem3`. -/
theorem volterraPicardRem3_def (A G F M : Matrix n n ℝ) (b : n → ℝ) (u : ℝ → ℝ)
    (x : ℝ → n → ℝ) (t : ℝ) :
    volterraPicardRem3 A G F M b u x t =
      (∫ t₁ in (0 : ℝ)..t, ∫ t₂ in (0 : ℝ)..(t - t₁),
        NormedSpace.exp (t₁ • A) *ᵥ
          (u (t - t₁) • (M *ᵥ (NormedSpace.exp (t₂ • A) *ᵥ
            (u (t - t₁ - t₂) • (M *ᵥ volterraPicardRem1 A G F M u x (t - t₁ - t₂)) +
              (G *ᵥ x (t - t₁ - t₂)) * (F *ᵥ x (t - t₁ - t₂))))))) +
      ∫ t₁ in (0 : ℝ)..t,
        let x₁ := volterraTerm1 A b u (t - t₁)
        let r₁ := volterraPicardRem1 A G F M u x (t - t₁)
        NormedSpace.exp (t₁ • A) *ᵥ
          ((G *ᵥ x₁) * (F *ᵥ r₁) + (G *ᵥ r₁) * (F *ᵥ x₁) + (G *ᵥ r₁) * (F *ᵥ r₁)) := rfl

/-- Coordinate evaluation of `volterraPicardRem3`. -/
theorem volterraPicardRem3_apply (A G F M : Matrix n n ℝ) (b : n → ℝ) (u : ℝ → ℝ)
    (x : ℝ → n → ℝ) (t : ℝ) (i : n) :
    volterraPicardRem3 A G F M b u x t i =
      ((∫ t₁ in (0 : ℝ)..t, ∫ t₂ in (0 : ℝ)..(t - t₁),
        NormedSpace.exp (t₁ • A) *ᵥ
          (u (t - t₁) • (M *ᵥ (NormedSpace.exp (t₂ • A) *ᵥ
            (u (t - t₁ - t₂) • (M *ᵥ volterraPicardRem1 A G F M u x (t - t₁ - t₂)) +
              (G *ᵥ x (t - t₁ - t₂)) * (F *ᵥ x (t - t₁ - t₂))))))) +
      ∫ t₁ in (0 : ℝ)..t,
        let x₁ := volterraTerm1 A b u (t - t₁)
        let r₁ := volterraPicardRem1 A G F M u x (t - t₁)
        NormedSpace.exp (t₁ • A) *ᵥ
          ((G *ᵥ x₁) * (F *ᵥ r₁) + (G *ᵥ r₁) * (F *ᵥ x₁) + (G *ᵥ r₁) * (F *ᵥ r₁))) i := rfl

/-- At `t = 0`, `volterraPicardRem3` vanishes. -/
@[simp]
theorem volterraPicardRem3_zero (A G F M : Matrix n n ℝ) (b : n → ℝ) (u : ℝ → ℝ)
    (x : ℝ → n → ℝ) :
    volterraPicardRem3 A G F M b u x 0 = 0 := by
  simp [volterraPicardRem3_def]

private lemma volterraPicardRem2_eq (A G F M : Matrix n n ℝ) (b : n → ℝ) {u : ℝ → ℝ}
    {x : ℝ → n → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hu_cont : ContinuousOn u (Set.Icc 0 T))
    (hx : IsQBSHTrajectoryOn A G F M b u x (Set.Icc 0 T))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    volterraPicardRem2 A G F M b u x t =
      volterraTerm3Bilin A M b u t + volterraPicardRem3 A G F M b u x t := by
  have hx_cont : ContinuousOn x (Set.Icc 0 T) := fun s hs ↦ (hx.2 s hs).continuousWithinAt
  let x₁ : ℝ → n → ℝ := volterraTerm1 A b u
  let r₁ : ℝ → n → ℝ := volterraPicardRem1 A G F M u x
  have hx₁_cont : ContinuousOn x₁ (Set.Icc 0 T) := continuousOn_volterraTerm1 A b hT hu_cont
  have hr₁_cont : ContinuousOn r₁ (Set.Icc 0 T) :=
    continuousOn_volterraPicardRem1 A G F M hT hx_cont hu_cont
  have hsub_map : ∀ t₁ ∈ Set.Icc 0 t, t - t₁ ∈ Set.Icc 0 T :=
    fun t₁ ht₁ ↦ ⟨sub_nonneg.mpr ht₁.2, (sub_le_self t ht₁.1).trans ht.2⟩
  have hcont_sub : ContinuousOn (fun t₁ : ℝ ↦ t - t₁) (Set.Icc 0 t) :=
    continuousOn_const.sub continuousOn_id
  -- Continuity of the bilinear and quadratic remainder parts of `volterraPicardRem2`
  have hbilin_outer_cont : ContinuousOn
      (fun t₁ ↦ NormedSpace.exp (t₁ • A) *ᵥ (u (t - t₁) • (M *ᵥ r₁ (t - t₁))))
      (Set.Icc 0 t) :=
    continuousOn_exp_smul_mulVec A continuousOn_id
      ((hu_cont.comp hcont_sub hsub_map).smul
        ((mulVecCLM M).continuous.comp_continuousOn (hr₁_cont.comp hcont_sub hsub_map)))
  have hquad_outer_cont : ContinuousOn
      (fun t₁ ↦
        let s := t - t₁
        NormedSpace.exp (t₁ • A) *ᵥ
          ((G *ᵥ x₁ s) * (F *ᵥ r₁ s) + (G *ᵥ r₁ s) * (F *ᵥ x₁ s) + (G *ᵥ r₁ s) * (F *ᵥ r₁ s)))
      (Set.Icc 0 t) := by
    have hx₁_sub := hx₁_cont.comp hcont_sub hsub_map
    have hr₁_sub := hr₁_cont.comp hcont_sub hsub_map
    have hGx₁ := (mulVecCLM G).continuous.comp_continuousOn hx₁_sub
    have hFx₁ := (mulVecCLM F).continuous.comp_continuousOn hx₁_sub
    have hGr₁ := (mulVecCLM G).continuous.comp_continuousOn hr₁_sub
    have hFr₁ := (mulVecCLM F).continuous.comp_continuousOn hr₁_sub
    exact continuousOn_exp_smul_mulVec A continuousOn_id
      (((hGx₁.mul hFr₁).add (hGr₁.mul hFx₁)).add (hGr₁.mul hFr₁))
  have hbilin_outer_int : IntervalIntegrable
      (fun t₁ ↦ NormedSpace.exp (t₁ • A) *ᵥ (u (t - t₁) • (M *ᵥ r₁ (t - t₁)))) volume 0 t := by
    refine ContinuousOn.intervalIntegrable ?_
    rwa [Set.uIcc_of_le ht.1]
  have hquad_outer_int : IntervalIntegrable
      (fun t₁ ↦
        let s := t - t₁
        NormedSpace.exp (t₁ • A) *ᵥ
          ((G *ᵥ x₁ s) * (F *ᵥ r₁ s) + (G *ᵥ r₁ s) * (F *ᵥ x₁ s) + (G *ᵥ r₁ s) * (F *ᵥ r₁ s)))
      volume 0 t := by
    refine ContinuousOn.intervalIntegrable ?_
    rwa [Set.uIcc_of_le ht.1]
  have hrem2_split :
      volterraPicardRem2 A G F M b u x t =
        (∫ t₁ in (0 : ℝ)..t, NormedSpace.exp (t₁ • A) *ᵥ (u (t - t₁) • (M *ᵥ r₁ (t - t₁)))) +
          ∫ t₁ in (0 : ℝ)..t,
            let s := t - t₁
            NormedSpace.exp (t₁ • A) *ᵥ
              ((G *ᵥ x₁ s) * (F *ᵥ r₁ s) + (G *ᵥ r₁ s) * (F *ᵥ x₁ s) +
                (G *ᵥ r₁ s) * (F *ᵥ r₁ s)) := by
    rw [volterraPicardRem2_def, ← intervalIntegral.integral_add hbilin_outer_int hquad_outer_int]
    refine intervalIntegral.integral_congr fun t₁ _ ↦ ?_
    dsimp only [x₁, r₁]
    rw [Matrix.mulVec_add]
  -- Define the two inner `t₂`-integrands after substituting `x = x₁ + r₁` in `r₁ (t - t₁)`
  let g3B : ℝ → ℝ → n → ℝ := fun t₁ t₂ ↦
    ∫ t₃ in (0 : ℝ)..(t - t₁ - t₂),
      NormedSpace.exp (t₁ • A) *ᵥ
        (M *ᵥ (NormedSpace.exp (t₂ • A) *ᵥ
          (M *ᵥ (NormedSpace.exp (t₃ • A) *ᵥ
            ((u (t - t₁ - t₂ - t₃) * u (t - t₁ - t₂) * u (t - t₁)) • b)))))
  let g3R : ℝ → ℝ → n → ℝ := fun t₁ t₂ ↦
    NormedSpace.exp (t₁ • A) *ᵥ
      (u (t - t₁) • (M *ᵥ (NormedSpace.exp (t₂ • A) *ᵥ
        (u (t - t₁ - t₂) • (M *ᵥ r₁ (t - t₁ - t₂)) +
          (G *ᵥ x (t - t₁ - t₂)) * (F *ᵥ x (t - t₁ - t₂))))))
  -- At each `t₁ ∈ [0, t]`, `NormedSpace.exp (t₁ • A) *ᵥ (u (t - t₁) • (M *ᵥ r₁ (t - t₁)))`
  -- splits into `(∫ t₂ in 0..(t - t₁), g3B t₁ t₂) + ∫ t₂ in 0..(t - t₁), g3R t₁ t₂`
  have hinner_split : ∀ t₁ ∈ Set.Icc 0 t,
      NormedSpace.exp (t₁ • A) *ᵥ (u (t - t₁) • (M *ᵥ r₁ (t - t₁))) =
        (∫ t₂ in (0 : ℝ)..(t - t₁), g3B t₁ t₂) + ∫ t₂ in (0 : ℝ)..(t - t₁), g3R t₁ t₂ := by
    intro t₁ ht₁
    have hs : 0 ≤ t - t₁ := sub_nonneg.mpr ht₁.2
    have hsub2_map : ∀ t₂ ∈ Set.Icc 0 (t - t₁), t - t₁ - t₂ ∈ Set.Icc 0 T :=
      fun t₂ ht₂ ↦ ⟨sub_nonneg.mpr ht₂.2, by linarith [ht₁.1, ht₂.1, ht.2]⟩
    have hcont_sub2 : ContinuousOn (fun t₂ : ℝ ↦ t - t₁ - t₂) (Set.Icc 0 (t - t₁)) :=
      continuousOn_const.sub continuousOn_id
    have hr₁_integrand_int : IntervalIntegrable
        (fun t₂ ↦ NormedSpace.exp (t₂ • A) *ᵥ
          (u ((t - t₁) - t₂) • (M *ᵥ x ((t - t₁) - t₂)) +
            (G *ᵥ x ((t - t₁) - t₂)) * (F *ᵥ x ((t - t₁) - t₂))))
        volume 0 (t - t₁) := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hs]
      have hx_sub := hx_cont.comp hcont_sub2
        (fun t₂ ht₂ ↦ by simpa only [sub_sub] using hsub2_map t₂ ht₂)
      have hu_sub := hu_cont.comp hcont_sub2
        (fun t₂ ht₂ ↦ by simpa only [sub_sub] using hsub2_map t₂ ht₂)
      exact continuousOn_exp_smul_mulVec A continuousOn_id
        ((hu_sub.smul ((mulVecCLM M).continuous.comp_continuousOn hx_sub)).add
          (((mulVecCLM G).continuous.comp_continuousOn hx_sub).mul
            ((mulVecCLM F).continuous.comp_continuousOn hx_sub)))
    let L₁ : (n → ℝ) →L[ℝ] (n → ℝ) :=
      (mulVecCLM (NormedSpace.exp (t₁ • A))).comp
        ((u (t - t₁) • ContinuousLinearMap.id ℝ (n → ℝ)).comp (mulVecCLM M))
    have hcomm1 := L₁.intervalIntegral_comp_comm hr₁_integrand_int
    change ∫ t₂ in (0 : ℝ)..(t - t₁),
        NormedSpace.exp (t₁ • A) *ᵥ
          (u (t - t₁) • (M *ᵥ (NormedSpace.exp (t₂ • A) *ᵥ
            (u ((t - t₁) - t₂) • (M *ᵥ x ((t - t₁) - t₂)) +
              (G *ᵥ x ((t - t₁) - t₂)) * (F *ᵥ x ((t - t₁) - t₂)))))) =
      NormedSpace.exp (t₁ • A) *ᵥ (u (t - t₁) • (M *ᵥ r₁ (t - t₁))) at hcomm1
    have hg3B_cont : ContinuousOn (g3B t₁) (Set.Icc 0 (t - t₁)) := by
      have heq :
          g3B t₁ = fun t₂ ↦ ∫ τ in (0 : ℝ)..(t - t₁ - t₂),
            NormedSpace.exp (t₁ • A) *ᵥ
              (M *ᵥ (NormedSpace.exp (t₂ • A) *ᵥ
                (M *ᵥ (NormedSpace.exp (((t - t₁ - t₂) - τ) • A) *ᵥ
                  ((u τ * u (t - t₁ - t₂) * u (t - t₁)) • b))))) := by
        refine funext fun t₂ ↦ ?_
        dsimp only [g3B]
        have h := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := t - t₁ - t₂)
          (fun τ ↦ NormedSpace.exp (t₁ • A) *ᵥ
            (M *ᵥ (NormedSpace.exp (t₂ • A) *ᵥ
              (M *ᵥ (NormedSpace.exp (((t - t₁ - t₂) - τ) • A) *ᵥ
                ((u τ * u (t - t₁ - t₂) * u (t - t₁)) • b))))))
          (t - t₁ - t₂)
        simpa only [sub_self, sub_zero, sub_sub_cancel] using h
      rw [heq]
      refine continuousOn_intervalIntegral_param isCompact_Icc hs
        (continuousOn_const.sub continuousOn_id)
        (fun t₂ ht₂ ↦ ⟨sub_nonneg.mpr ht₂.2, sub_le_self (t - t₁) ht₂.1⟩) ?_
      have hu_tau : ContinuousOn (fun p : ℝ × ℝ ↦ u p.2)
          (Set.Icc 0 (t - t₁) ×ˢ Set.Icc 0 (t - t₁)) :=
        hu_cont.comp continuousOn_snd fun p hp ↦ ⟨hp.2.1, by linarith [ht₁.1, hp.2.2, ht.2]⟩
      have hu_t12 : ContinuousOn (fun p : ℝ × ℝ ↦ u (t - t₁ - p.1))
          (Set.Icc 0 (t - t₁) ×ˢ Set.Icc 0 (t - t₁)) :=
        hu_cont.comp (continuousOn_const.sub continuousOn_fst)
          fun p hp ↦ hsub2_map p.1 hp.1
      have hscal : ContinuousOn
          (fun p : ℝ × ℝ ↦ (u p.2 * u (t - t₁ - p.1) * u (t - t₁)) • b)
          (Set.Icc 0 (t - t₁) ×ˢ Set.Icc 0 (t - t₁)) :=
        ((hu_tau.mul hu_t12).mul continuousOn_const).smul continuousOn_const
      have harg_cont : ContinuousOn
          (fun p : ℝ × ℝ ↦ ((t - t₁ - p.1) - p.2))
          (Set.Icc 0 (t - t₁) ×ˢ Set.Icc 0 (t - t₁)) :=
        (continuousOn_const.sub continuousOn_fst).sub continuousOn_snd
      have hstep3 := continuousOn_exp_smul_mulVec A harg_cont hscal
      have hstep2 := continuousOn_exp_smul_mulVec A continuousOn_fst
        ((mulVecCLM M).continuous.comp_continuousOn hstep3)
      exact continuousOn_exp_smul_mulVec A continuousOn_const
        ((mulVecCLM M).continuous.comp_continuousOn hstep2)
    have hg3R_cont : ContinuousOn (g3R t₁) (Set.Icc 0 (t - t₁)) := by
      have hx_sub := hx_cont.comp hcont_sub2 (fun t₂ ht₂ ↦ hsub2_map t₂ ht₂)
      have hr₁_sub := hr₁_cont.comp hcont_sub2 (fun t₂ ht₂ ↦ hsub2_map t₂ ht₂)
      have hu_sub := hu_cont.comp hcont_sub2 (fun t₂ ht₂ ↦ hsub2_map t₂ ht₂)
      have hinner := (hu_sub.smul ((mulVecCLM M).continuous.comp_continuousOn hr₁_sub)).add
        (((mulVecCLM G).continuous.comp_continuousOn hx_sub).mul
          ((mulVecCLM F).continuous.comp_continuousOn hx_sub))
      have hmid := continuousOn_exp_smul_mulVec A continuousOn_id hinner
      exact continuousOn_exp_smul_mulVec A continuousOn_const
        ((continuousOn_const (c := u (t - t₁))).smul
          ((mulVecCLM M).continuous.comp_continuousOn hmid))
    have hg3B_int : IntervalIntegrable (g3B t₁) volume 0 (t - t₁) := by
      refine ContinuousOn.intervalIntegrable ?_
      rwa [Set.uIcc_of_le hs]
    have hg3R_int : IntervalIntegrable (g3R t₁) volume 0 (t - t₁) := by
      refine ContinuousOn.intervalIntegrable ?_
      rwa [Set.uIcc_of_le hs]
    rw [← hcomm1, ← intervalIntegral.integral_add hg3B_int hg3R_int]
    refine intervalIntegral.integral_congr fun t₂ ht₂ ↦ ?_
    rw [Set.uIcc_of_le hs] at ht₂
    have hxs2 : x (t - t₁ - t₂) = x₁ (t - t₁ - t₂) + r₁ (t - t₁ - t₂) :=
      qbsh_integralEq hT hu_cont hx (hsub2_map t₂ ht₂)
    have hxs2' : x ((t - t₁) - t₂) = x₁ (t - t₁ - t₂) + r₁ (t - t₁ - t₂) := by
      simpa only [sub_sub] using hxs2
    have hg3B_pt :
        g3B t₁ t₂ =
          NormedSpace.exp (t₁ • A) *ᵥ
            (u (t - t₁) • (M *ᵥ (NormedSpace.exp (t₂ • A) *ᵥ
              (u (t - t₁ - t₂) • (M *ᵥ x₁ (t - t₁ - t₂)))))) := by
      have hs2 : 0 ≤ t - t₁ - t₂ := sub_nonneg.mpr ht₂.2
      have h_int3 : IntervalIntegrable
          (fun t₃ ↦ NormedSpace.exp (t₃ • A) *ᵥ (u ((t - t₁ - t₂) - t₃) • b))
          volume 0 (t - t₁ - t₂) := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le hs2]
        refine continuousOn_exp_smul_mulVec A continuousOn_id ?_
        refine (hu_cont.comp (continuousOn_const.sub continuousOn_id) ?_).smul continuousOn_const
        intro t₃ ht₃
        dsimp only [Pi.sub_apply, id_eq]
        exact ⟨sub_nonneg.mpr ht₃.2, by linarith [ht₁.1, ht₂.1, ht₃.1, ht.2]⟩
      let L₂ : (n → ℝ) →L[ℝ] (n → ℝ) :=
        L₁.comp ((mulVecCLM (NormedSpace.exp (t₂ • A))).comp
          ((u (t - t₁ - t₂) • ContinuousLinearMap.id ℝ (n → ℝ)).comp (mulVecCLM M)))
      have hcomm2 := L₂.intervalIntegral_comp_comm h_int3
      change ∫ t₃ in (0 : ℝ)..(t - t₁ - t₂),
          NormedSpace.exp (t₁ • A) *ᵥ
            (u (t - t₁) • (M *ᵥ (NormedSpace.exp (t₂ • A) *ᵥ
              (u (t - t₁ - t₂) • (M *ᵥ (NormedSpace.exp (t₃ • A) *ᵥ
                (u ((t - t₁ - t₂) - t₃) • b))))))) =
        NormedSpace.exp (t₁ • A) *ᵥ
          (u (t - t₁) • (M *ᵥ (NormedSpace.exp (t₂ • A) *ᵥ
            (u (t - t₁ - t₂) • (M *ᵥ x₁ (t - t₁ - t₂)))))) at hcomm2
      rw [← hcomm2]
      dsimp only [g3B]
      refine intervalIntegral.integral_congr fun t₃ _ ↦ ?_
      congr 1
      simp only [Matrix.mulVec_smul, smul_smul, sub_sub]
      congr 1
      ring
    rw [hg3B_pt]
    dsimp only [g3R]
    rw [hxs2', sub_sub]
    simp only [Matrix.mulVec_add, smul_add, add_assoc]
  -- Continuity of `t₁ ↦ ∫ t₂ in 0..(t - t₁), g3B t₁ t₂` and `t₁ ↦ ∫ t₂ in 0..(t - t₁), g3R t₁ t₂`
  have hG3B_cont : ContinuousOn (fun t₁ ↦ ∫ t₂ in (0 : ℝ)..(t - t₁), g3B t₁ t₂) (Set.Icc 0 t) := by
    have heq :
        (fun t₁ ↦ ∫ t₂ in (0 : ℝ)..(t - t₁), g3B t₁ t₂) =
          fun t₁ ↦ ∫ τ₂ in (0 : ℝ)..(t - t₁), ∫ τ₃ in (0 : ℝ)..τ₂,
            NormedSpace.exp (t₁ • A) *ᵥ
              (M *ᵥ (NormedSpace.exp (((t - t₁) - τ₂) • A) *ᵥ
                (M *ᵥ (NormedSpace.exp ((τ₂ - τ₃) • A) *ᵥ
                  ((u τ₃ * u τ₂ * u (t - t₁)) • b))))) := by
      refine funext fun t₁ ↦ ?_
      have h := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := t - t₁)
        (fun τ₂ ↦ g3B t₁ ((t - t₁) - τ₂)) (t - t₁)
      have h2 : (∫ t₂ in (0 : ℝ)..(t - t₁), g3B t₁ t₂) =
          ∫ τ₂ in (0 : ℝ)..(t - t₁), g3B t₁ ((t - t₁) - τ₂) := by
        simpa only [sub_self, sub_zero, sub_sub_cancel] using h
      rw [h2]
      refine intervalIntegral.integral_congr fun τ₂ _ ↦ ?_
      dsimp only [g3B]
      have hsub12 : t - t₁ - (t - t₁ - τ₂) = τ₂ := by ring
      rw [hsub12]
      have h3 := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := τ₂)
        (fun τ₃ ↦ NormedSpace.exp (t₁ • A) *ᵥ
          (M *ᵥ (NormedSpace.exp (((t - t₁) - τ₂) • A) *ᵥ
            (M *ᵥ (NormedSpace.exp ((τ₂ - τ₃) • A) *ᵥ
              ((u τ₃ * u τ₂ * u (t - t₁)) • b)))))) τ₂
      simpa only [sub_self, sub_zero, sub_sub_cancel] using h3
    rw [heq]
    have hbox : IsCompact (Set.Icc 0 t ×ˢ Set.Icc 0 t) := isCompact_Icc.prod isCompact_Icc
    have hinner_box : ContinuousOn
        (fun q : ℝ × ℝ ↦ ∫ τ₃ in (0 : ℝ)..q.2,
          NormedSpace.exp (q.1 • A) *ᵥ
            (M *ᵥ (NormedSpace.exp (((t - q.1) - q.2) • A) *ᵥ
              (M *ᵥ (NormedSpace.exp ((q.2 - τ₃) • A) *ᵥ
                ((u τ₃ * u q.2 * u (t - q.1)) • b))))))
        (Set.Icc 0 t ×ˢ Set.Icc 0 t) := by
      refine continuousOn_intervalIntegral_param hbox ht.1 continuousOn_snd
        (fun _ hq ↦ hq.2) ?_
      have hsub_t : ∀ p ∈ (Set.Icc 0 t ×ˢ Set.Icc 0 t) ×ˢ Set.Icc 0 t, p.2 ∈ Set.Icc 0 T :=
        fun p hp ↦ ⟨hp.2.1, hp.2.2.trans ht.2⟩
      have hsub_q2 : ∀ p ∈ (Set.Icc 0 t ×ˢ Set.Icc 0 t) ×ˢ Set.Icc 0 t,
          p.1.2 ∈ Set.Icc 0 T :=
        fun p hp ↦ ⟨hp.1.2.1, hp.1.2.2.trans ht.2⟩
      have hsub_tq1 : ∀ p ∈ (Set.Icc 0 t ×ˢ Set.Icc 0 t) ×ˢ Set.Icc 0 t,
          t - p.1.1 ∈ Set.Icc 0 T :=
        fun p hp ↦ hsub_map p.1.1 hp.1.1
      have hq1_cont : ContinuousOn (fun p : (ℝ × ℝ) × ℝ ↦ p.1.1)
          ((Set.Icc 0 t ×ˢ Set.Icc 0 t) ×ˢ Set.Icc 0 t) :=
        (continuous_fst.comp continuous_fst).continuousOn
      have hq2_cont : ContinuousOn (fun p : (ℝ × ℝ) × ℝ ↦ p.1.2)
          ((Set.Icc 0 t ×ˢ Set.Icc 0 t) ×ˢ Set.Icc 0 t) :=
        (continuous_snd.comp continuous_fst).continuousOn
      have hscal : ContinuousOn
          (fun p : (ℝ × ℝ) × ℝ ↦ (u p.2 * u p.1.2 * u (t - p.1.1)) • b)
          ((Set.Icc 0 t ×ˢ Set.Icc 0 t) ×ˢ Set.Icc 0 t) :=
        (((hu_cont.comp continuous_snd.continuousOn hsub_t).mul
          (hu_cont.comp hq2_cont hsub_q2)).mul
          (hu_cont.comp ((continuousOn_const (c := t)).sub hq1_cont) hsub_tq1)).smul
            continuousOn_const
      have hstep3 := continuousOn_exp_smul_mulVec A (hq2_cont.sub continuous_snd.continuousOn) hscal
      have hstep2 := continuousOn_exp_smul_mulVec A
        (((continuousOn_const (c := t)).sub hq1_cont).sub hq2_cont)
        ((mulVecCLM M).continuous.comp_continuousOn hstep3)
      exact continuousOn_exp_smul_mulVec A hq1_cont
        ((mulVecCLM M).continuous.comp_continuousOn hstep2)
    exact continuousOn_intervalIntegral_param isCompact_Icc ht.1 hcont_sub
      (fun t₁ ht₁ ↦ ⟨sub_nonneg.mpr ht₁.2, sub_le_self t ht₁.1⟩) hinner_box
  have hG3R_cont : ContinuousOn (fun t₁ ↦ ∫ t₂ in (0 : ℝ)..(t - t₁), g3R t₁ t₂) (Set.Icc 0 t) := by
    have heq :
        (fun t₁ ↦ ∫ t₂ in (0 : ℝ)..(t - t₁), g3R t₁ t₂) =
          fun t₁ ↦ ∫ τ₂ in (0 : ℝ)..(t - t₁),
            NormedSpace.exp (t₁ • A) *ᵥ
              (u (t - t₁) • (M *ᵥ (NormedSpace.exp (((t - t₁) - τ₂) • A) *ᵥ
                (u τ₂ • (M *ᵥ r₁ τ₂) + (G *ᵥ x τ₂) * (F *ᵥ x τ₂))))) := by
      refine funext fun t₁ ↦ ?_
      have h := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := t - t₁)
        (fun τ₂ ↦ g3R t₁ ((t - t₁) - τ₂)) (t - t₁)
      have h2 : (∫ t₂ in (0 : ℝ)..(t - t₁), g3R t₁ t₂) =
          ∫ τ₂ in (0 : ℝ)..(t - t₁), g3R t₁ ((t - t₁) - τ₂) := by
        simpa only [sub_self, sub_zero, sub_sub_cancel] using h
      rw [h2]
      refine intervalIntegral.integral_congr fun τ₂ _ ↦ ?_
      dsimp only [g3R]
      have hsub12 : t - t₁ - (t - t₁ - τ₂) = τ₂ := by ring
      rw [hsub12]
    rw [heq]
    refine continuousOn_intervalIntegral_param isCompact_Icc ht.1 hcont_sub
      (fun t₁ ht₁ ↦ ⟨sub_nonneg.mpr ht₁.2, sub_le_self t ht₁.1⟩) ?_
    have hp2_mem : ∀ p ∈ Set.Icc 0 t ×ˢ Set.Icc 0 t, p.2 ∈ Set.Icc 0 T :=
      fun p hp ↦ ⟨hp.2.1, hp.2.2.trans ht.2⟩
    have hx_p2 := hx_cont.comp continuous_snd.continuousOn hp2_mem
    have hr₁_p2 := hr₁_cont.comp continuous_snd.continuousOn hp2_mem
    have hu_p2 := hu_cont.comp continuous_snd.continuousOn hp2_mem
    have hu_tq1 := hu_cont.comp ((continuousOn_const (c := t)).sub continuous_fst.continuousOn)
      (fun (p : ℝ × ℝ) (hp : p ∈ Set.Icc 0 t ×ˢ Set.Icc 0 t) ↦ hsub_map p.1 hp.1)
    have hinner := (hu_p2.smul ((mulVecCLM M).continuous.comp_continuousOn hr₁_p2)).add
      (((mulVecCLM G).continuous.comp_continuousOn hx_p2).mul
        ((mulVecCLM F).continuous.comp_continuousOn hx_p2))
    have hmid := continuousOn_exp_smul_mulVec A
      (((continuousOn_const (c := t)).sub continuous_fst.continuousOn).sub
        continuous_snd.continuousOn) hinner
    exact continuousOn_exp_smul_mulVec A continuous_fst.continuousOn
      (hu_tq1.smul ((mulVecCLM M).continuous.comp_continuousOn hmid))
  have hG3B_int :
      IntervalIntegrable (fun t₁ ↦ ∫ t₂ in (0 : ℝ)..(t - t₁), g3B t₁ t₂) volume 0 t := by
    refine ContinuousOn.intervalIntegrable ?_
    rwa [Set.uIcc_of_le ht.1]
  have hG3R_int :
      IntervalIntegrable (fun t₁ ↦ ∫ t₂ in (0 : ℝ)..(t - t₁), g3R t₁ t₂) volume 0 t := by
    refine ContinuousOn.intervalIntegrable ?_
    rwa [Set.uIcc_of_le ht.1]
  rw [hrem2_split, volterraTerm3Bilin_def, volterraPicardRem3_def]
  have hbilin_total :
      (∫ t₁ in (0 : ℝ)..t, NormedSpace.exp (t₁ • A) *ᵥ (u (t - t₁) • (M *ᵥ r₁ (t - t₁)))) =
        (∫ t₁ in (0 : ℝ)..t, ∫ t₂ in (0 : ℝ)..(t - t₁), g3B t₁ t₂) +
          ∫ t₁ in (0 : ℝ)..t, ∫ t₂ in (0 : ℝ)..(t - t₁), g3R t₁ t₂ := by
    rw [← intervalIntegral.integral_add hG3B_int hG3R_int]
    refine intervalIntegral.integral_congr fun t₁ ht₁ ↦ ?_
    rw [Set.uIcc_of_le ht.1] at ht₁
    exact hinner_split t₁ ht₁
  rw [hbilin_total]
  dsimp only [g3B, g3R, x₁, r₁]
  abel

/-- **Proposition 2.1 (``, `\eqref{xt}`)**: substituting the variation-of-constants
integral equation twice into a continuous QBSH trajectory $x$ on $[0, T]$ with $x(0) = 0$ yields
the third-order Volterra series representation
$x(t) = \mathrm{volterraTerm1}(t) + \mathrm{volterraTerm2Bilin}(t) +
\mathrm{volterraTerm2Quad}(t) + \mathrm{volterraTerm3Bilin}(t) +
\mathrm{volterraPicardRem3}(t)$ for all $t \in [0, T]$. -/
theorem qbsh_volterra_third_order {A G F M : Matrix n n ℝ} {b : n → ℝ} {u : ℝ → ℝ}
    {x : ℝ → n → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hu_cont : ContinuousOn u (Set.Icc 0 T))
    (hx : IsQBSHTrajectoryOn A G F M b u x (Set.Icc 0 T))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    x t = volterraTerm1 A b u t + volterraTerm2Bilin A M b u t +
      volterraTerm2Quad A G F b u t + volterraTerm3Bilin A M b u t +
      volterraPicardRem3 A G F M b u x t := by
  rw [qbsh_volterra_second_order hT hu_cont hx ht,
    volterraPicardRem2_eq A G F M b hT hu_cont hx ht]
  abel

end ThirdOrderVolterra

end Papers.arxiv_2107_03847

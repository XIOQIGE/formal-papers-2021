module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evan North, Semyon Tsynkov, Eli Turkel,
   "Non-iterative domain decomposition for the Helmholtz equation using the method of difference
   potentials", arXiv:2103.12172 (v1), https://arxiv.org/abs/2103.12172. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_12172.CompactScheme
public import Papers.arxiv_2103_12172.TransmissionFoundations

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Normal Taylor Polynomials and Cauchy--Kovalevskaya Boundary Jets

This module formalizes the normal Taylor remainder calculus and equation-based Cauchy--Kovalevskaya
normal derivative jets for the two-dimensional Helmholtz equation $(\Delta + k^2) u = f$ under
standard Lean axioms:

1. **Five-term normal Taylor polynomial and sharp integral remainder**:
   `normalTaylorPoly4` and the sharp fifth-derivative remainder estimate
   `‖normalTaylorPoly4 ... ρ - φ ρ‖ ≤ (M₅ / 120) * |ρ| ^ 5` proved via the integral Taylor
   remainder formula.
2. **Cartesian right-edge and invariant orthonormal-frame Cauchy--Kovalevskaya normal jets**:
   the orthonormal-frame Laplacian identity `laplacian_eq_orthonormal_ray_sum`, the Cartesian
   right-edge normal derivative formulas `cartRightDeriv0`--`cartRightDeriv4` and
   `cartRightTaylorExt`, the general straight-edge normal derivative jets `edgeNormalJet0`--
   `edgeNormalJet4` and `edgeTaylorExt`, normal-reversal `(-1) ^ r` sign-flip symmetries, and
   exact Cauchy--Kovalevskaya jet agreement for every `C⁴` solution of the Helmholtz PDE.

## Main declarations

* `Papers.arxiv_2103_12172.normalTaylorPoly4`,
  `Papers.arxiv_2103_12172.norm_normalTaylorPoly4_sub_le`:
  fourth-degree five-term normal Taylor polynomial and sharp `1 / 120` fifth-derivative bound.
* `Papers.arxiv_2103_12172.laplacian_eq_orthonormal_ray_sum`,
  `Papers.arxiv_2103_12172.cartRightDeriv0`, `Papers.arxiv_2103_12172.cartRightDeriv1`,
  `Papers.arxiv_2103_12172.cartRightDeriv2`, `Papers.arxiv_2103_12172.cartRightDeriv3`,
  `Papers.arxiv_2103_12172.cartRightDeriv4`, `Papers.arxiv_2103_12172.cartRightTaylorExt`,
  `Papers.arxiv_2103_12172.cartRightDerivs_eq_iteratedDeriv`:
  orthonormal-frame Laplacian decomposition, Cartesian right-edge equation-based normal jets, and
  exact Cauchy--Kovalevskaya normal-derivative identities.
* `Papers.arxiv_2103_12172.edgeNormalJet0`, `Papers.arxiv_2103_12172.edgeNormalJet1`,
  `Papers.arxiv_2103_12172.edgeNormalJet2`, `Papers.arxiv_2103_12172.edgeNormalJet3`,
  `Papers.arxiv_2103_12172.edgeNormalJet4`, `Papers.arxiv_2103_12172.edgeTaylorExt`,
  `Papers.arxiv_2103_12172.edgeNormalJets_eq_iteratedDeriv`:
  invariant straight-edge equation-based normal jets, continuous Taylor extension, specialization
  to `x = X`, and odd-order sign reversal under `n ↦ -n`.

## Source correspondence

* `EvanNorth-elsevier.tex` (`arXiv:2103.12172v1`):
  * `` (lines 582--612):
    * `` (line 591): five-term normal Taylor expansion formula.
    * ``, ``,
      ``--`` (lines 595--611): equation-based normal
      derivatives up to fourth order on `x = X` and sign adjustments on all four square sides.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set intervalIntegral
open scoped ContDiff InnerProductSpace Interval Laplacian Topology

namespace Papers.arxiv_2103_12172

/-! ### 1. Five-Term Normal Taylor Polynomial and Sharp Integral Remainder -/

/-- Fourth-degree five-term normal Taylor polynomial
`d₀ + ρ d₁ + (ρ² / 2) d₂ + (ρ³ / 6) d₃ + (ρ⁴ / 24) d₄` in signed normal distance `ρ : ℝ`. -/
noncomputable def normalTaylorPoly4 (d₀ d₁ d₂ d₃ d₄ : ℂ) (ρ : ℝ) : ℂ :=
  d₀ + (ρ : ℂ) * d₁ + ((ρ : ℂ) ^ 2 / 2) * d₂ + ((ρ : ℂ) ^ 3 / 6) * d₃ + ((ρ : ℂ) ^ 4 / 24) * d₄

/-- Definitional unfolding of `normalTaylorPoly4`. -/
theorem normalTaylorPoly4_def (d₀ d₁ d₂ d₃ d₄ : ℂ) (ρ : ℝ) :
    normalTaylorPoly4 d₀ d₁ d₂ d₃ d₄ ρ =
      d₀ + (ρ : ℂ) * d₁ + ((ρ : ℂ) ^ 2 / 2) * d₂ + ((ρ : ℂ) ^ 3 / 6) * d₃ +
        ((ρ : ℂ) ^ 4 / 24) * d₄ :=
  by rfl

/-- At zero normal distance `ρ = 0`, `normalTaylorPoly4` evaluates to the boundary trace `d₀`. -/
@[simp, grind =]
theorem normalTaylorPoly4_zero (d₀ d₁ d₂ d₃ d₄ : ℂ) :
    normalTaylorPoly4 d₀ d₁ d₂ d₃ d₄ 0 = d₀ := by
  simp [normalTaylorPoly4_def]

/-- When all five normal jets vanish, `normalTaylorPoly4` vanishes identically. -/
@[simp, grind =]
theorem normalTaylorPoly4_zero_jets (ρ : ℝ) :
    normalTaylorPoly4 0 0 0 0 0 ρ = 0 := by
  simp [normalTaylorPoly4_def]

/-- Componentwise additivity of `normalTaylorPoly4` in the five normal derivative jets. -/
theorem normalTaylorPoly4_add (a₀ a₁ a₂ a₃ a₄ b₀ b₁ b₂ b₃ b₄ : ℂ) (ρ : ℝ) :
    normalTaylorPoly4 (a₀ + b₀) (a₁ + b₁) (a₂ + b₂) (a₃ + b₃) (a₄ + b₄) ρ =
      normalTaylorPoly4 a₀ a₁ a₂ a₃ a₄ ρ + normalTaylorPoly4 b₀ b₁ b₂ b₃ b₄ ρ := by
  simp only [normalTaylorPoly4_def]
  ring

/-- Componentwise subtraction of `normalTaylorPoly4` in the five normal derivative jets. -/
theorem normalTaylorPoly4_sub (a₀ a₁ a₂ a₃ a₄ b₀ b₁ b₂ b₃ b₄ : ℂ) (ρ : ℝ) :
    normalTaylorPoly4 (a₀ - b₀) (a₁ - b₁) (a₂ - b₂) (a₃ - b₃) (a₄ - b₄) ρ =
      normalTaylorPoly4 a₀ a₁ a₂ a₃ a₄ ρ - normalTaylorPoly4 b₀ b₁ b₂ b₃ b₄ ρ := by
  simp only [normalTaylorPoly4_def]
  ring

/-- Complex scalar homogeneity of `normalTaylorPoly4` in the five normal derivative jets. -/
theorem normalTaylorPoly4_smul (c d₀ d₁ d₂ d₃ d₄ : ℂ) (ρ : ℝ) :
    normalTaylorPoly4 (c * d₀) (c * d₁) (c * d₂) (c * d₃) (c * d₄) ρ =
      c * normalTaylorPoly4 d₀ d₁ d₂ d₃ d₄ ρ := by
  simp only [normalTaylorPoly4_def]
  ring

/-- Reversing the normal sign (`ρ ↦ -ρ`) while flipping odd-order jets (`d₁ ↦ -d₁`, `d₃ ↦ -d₃`)
leaves `normalTaylorPoly4` invariant. -/
@[simp, grind =]
theorem normalTaylorPoly4_neg_dist (d₀ d₁ d₂ d₃ d₄ : ℂ) (ρ : ℝ) :
    normalTaylorPoly4 d₀ (-d₁) d₂ (-d₃) d₄ (-ρ) = normalTaylorPoly4 d₀ d₁ d₂ d₃ d₄ ρ := by
  simp only [normalTaylorPoly4_def, Complex.ofReal_neg]
  ring

/-- Identification of `normalTaylorPoly4` with the five-term factorial Taylor sum over
`Finset.range 5`. -/
theorem normalTaylorPoly4_eq_sum_range (d : ℕ → ℂ) (ρ : ℝ) :
    normalTaylorPoly4 (d 0) (d 1) (d 2) (d 3) (d 4) ρ =
      ∑ r ∈ Finset.range 5, (((r.factorial : ℝ)⁻¹ * ρ ^ r) : ℝ) • d r := by
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, Nat.factorial,
    Complex.real_smul, normalTaylorPoly4_def]
  push_cast
  ring

private lemma norm_normalTaylorPoly4_sub_le_of_pos {φ : ℝ → ℂ} {ρ M₅ : ℝ} (hρ : 0 < ρ)
    (hφ : ContDiff ℝ 5 φ) (hM₅ : ∀ t ∈ Icc 0 ρ, ‖iteratedDeriv 5 φ t‖ ≤ M₅) :
    ‖normalTaylorPoly4 (φ 0) (iteratedDeriv 1 φ 0) (iteratedDeriv 2 φ 0)
        (iteratedDeriv 3 φ 0) (iteratedDeriv 4 φ 0) ρ - φ ρ‖ ≤ (M₅ / 120) * ρ ^ 5 := by
  have huniq : UniqueDiffOn ℝ (Icc 0 ρ) := uniqueDiffOn_Icc hρ
  have hcd_on : ContDiffOn ℝ ((4 + 1 : ℕ)) φ (uIcc 0 ρ) := by
    rw [uIcc_of_le hρ.le]
    exact hφ.contDiffOn
  have hrem := taylor_integral_remainder (x₀ := 0) (x := ρ) (n := 4) hcd_on
  rw [uIcc_of_le hρ.le] at hrem
  have heval : taylorWithinEval φ 4 (Icc 0 ρ) 0 ρ =
      normalTaylorPoly4 (φ 0) (iteratedDeriv 1 φ 0) (iteratedDeriv 2 φ 0)
        (iteratedDeriv 3 φ 0) (iteratedDeriv 4 φ 0) ρ := by
    rw [taylor_within_apply]
    have hsum :
        (∑ k ∈ Finset.range (4 + 1),
          ((↑k.factorial)⁻¹ * (ρ - 0) ^ k) • iteratedDerivWithin k φ (Icc 0 ρ) 0) =
        ∑ r ∈ Finset.range 5, (((r.factorial : ℝ)⁻¹ * ρ ^ r) : ℝ) • iteratedDeriv r φ 0 := by
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hr_le : r ≤ 5 := le_trans (Nat.le_of_lt_succ (Finset.mem_range.mp hr)) (by norm_num)
      rw [sub_zero, iteratedDerivWithin_eq_iteratedDeriv huniq
        ((hφ.of_le (by exact_mod_cast hr_le)).contDiffAt) (left_mem_Icc.mpr hρ.le)]
    rw [hsum, ← normalTaylorPoly4_eq_sum_range (fun r ↦ iteratedDeriv r φ 0) ρ]
    simp only [iteratedDeriv_zero]
  rw [heval] at hrem
  rw [norm_sub_rev, hrem]
  let g : ℝ → ℂ := fun t ↦
    (((ρ - t) ^ 4 / ((4 : ℕ).factorial : ℝ)) : ℝ) • iteratedDerivWithin 5 φ (Icc 0 ρ) t
  have hg_cont : ContinuousOn g (Icc 0 ρ) := by
    change ContinuousOn
      ((fun t : ℝ ↦ ((ρ - t) ^ 4 / ((4 : ℕ).factorial : ℝ))) • iteratedDerivWithin 5 φ (Icc 0 ρ))
      (Icc 0 ρ)
    refine ContinuousOn.smul ?_ ?_
    · fun_prop
    · exact hφ.contDiffOn.continuousOn_iteratedDerivWithin le_rfl huniq
  have hmaj_cont : ContinuousOn (fun t : ℝ ↦ ((ρ - t) ^ 4 / 24) * M₅) (Icc 0 ρ) := by fun_prop
  have hg_norm_le : ∀ t ∈ Icc 0 ρ, ‖g t‖ ≤ ((ρ - t) ^ 4 / 24) * M₅ := fun t ht ↦ by
    dsimp only [g]
    rw [iteratedDerivWithin_eq_iteratedDeriv huniq hφ.contDiffAt ht, norm_smul, Real.norm_eq_abs]
    have hfac : ((4 : ℕ).factorial : ℝ) = 24 := by norm_num [Nat.factorial]
    rw [hfac, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (hM₅ t ht) (by positivity)
  have hint_norm : ‖∫ t in (0 : ℝ)..ρ, g t‖ ≤ ∫ t in (0 : ℝ)..ρ, ((ρ - t) ^ 4 / 24) * M₅ := by
    refine (intervalIntegral.norm_integral_le_integral_norm hρ.le).trans ?_
    exact intervalIntegral.integral_mono_on hρ.le
      (hg_cont.norm.intervalIntegrable_of_Icc hρ.le)
      (hmaj_cont.intervalIntegrable_of_Icc hρ.le) hg_norm_le
  have hprim : ∫ t in (0 : ℝ)..ρ, ((ρ - t) ^ 4 / 24) * M₅ = (M₅ / 120) * ρ ^ 5 := by
    let F : ℝ → ℝ := fun t ↦ -(M₅ / 120) * (ρ - t) ^ 5
    have hF : ∀ t ∈ uIcc (0 : ℝ) ρ, HasDerivAt F (((ρ - t) ^ 4 / 24) * M₅) t := fun t _ ↦ by
      have hd := (((hasDerivAt_id t).const_sub ρ).pow 5).const_mul (-(M₅ / 120))
      refine hd.congr_deriv ?_
      simp only [id]
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      (by rw [← uIcc_of_le hρ.le] at hmaj_cont; exact hmaj_cont.intervalIntegrable)]
    dsimp only [F]
    ring
  exact hint_norm.trans_eq hprim

/-- **Sharp Fifth-Derivative Taylor Remainder Bound**: for any `C⁵` function `φ : ℝ → ℂ` and signed
normal displacement `ρ : ℝ`, if `‖φ⁽⁵⁾(t)‖ ≤ M₅` along the unordered interval `uIcc 0 ρ`, then the
truncation error of `normalTaylorPoly4` is bounded by `(M₅ / 120) * |ρ| ^ 5`. -/
theorem norm_normalTaylorPoly4_sub_le {φ : ℝ → ℂ} {ρ M₅ : ℝ} (hφ : ContDiff ℝ 5 φ)
    (hM₅ : ∀ t ∈ uIcc 0 ρ, ‖iteratedDeriv 5 φ t‖ ≤ M₅) :
    ‖normalTaylorPoly4 (φ 0) (iteratedDeriv 1 φ 0) (iteratedDeriv 2 φ 0)
        (iteratedDeriv 3 φ 0) (iteratedDeriv 4 φ 0) ρ - φ ρ‖ ≤ (M₅ / 120) * |ρ| ^ 5 := by
  rcases lt_trichotomy ρ 0 with hneg | rfl | hpos
  · let ψ : ℝ → ℂ := fun t ↦ φ (-t)
    have hψ : ContDiff ℝ 5 ψ := hφ.comp contDiff_neg
    have hpos' : 0 < -ρ := neg_pos.mpr hneg
    have hM₅' : ∀ t ∈ Icc 0 (-ρ), ‖iteratedDeriv 5 ψ t‖ ≤ M₅ := fun t ht ↦ by
      have hmem : -t ∈ uIcc 0 ρ := by
        rw [uIcc_of_ge hneg.le]
        exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
      rw [show iteratedDeriv 5 ψ t = (-1 : ℝ) ^ 5 • iteratedDeriv 5 φ (-t) from
        iteratedDeriv_comp_neg 5 φ t, norm_smul, Real.norm_eq_abs]
      simpa using hM₅ (-t) hmem
    have hb := norm_normalTaylorPoly4_sub_le_of_pos hpos' hψ hM₅'
    have hd1 : iteratedDeriv 1 ψ 0 = -iteratedDeriv 1 φ 0 := by
      simpa [ψ] using iteratedDeriv_comp_neg 1 φ 0
    have hd2 : iteratedDeriv 2 ψ 0 = iteratedDeriv 2 φ 0 := by
      have h := iteratedDeriv_comp_neg 2 φ 0
      simpa [ψ] using h
    have hd3 : iteratedDeriv 3 ψ 0 = -iteratedDeriv 3 φ 0 := by
      have h := iteratedDeriv_comp_neg 3 φ 0
      dsimp only [ψ]; rw [h]; norm_num
    have hd4 : iteratedDeriv 4 ψ 0 = iteratedDeriv 4 φ 0 := by
      have h := iteratedDeriv_comp_neg 4 φ 0
      dsimp only [ψ]; rw [h]; norm_num
    have hψ0 : ψ 0 = φ 0 := by simp [ψ]
    have hψρ : ψ (-ρ) = φ ρ := by simp [ψ]
    rw [hψ0, hd1, hd2, hd3, hd4, normalTaylorPoly4_neg_dist, hψρ] at hb
    rwa [abs_of_neg hneg]
  · simp
  · rw [abs_of_pos hpos]
    exact norm_normalTaylorPoly4_sub_le_of_pos hpos hφ fun t ht ↦ by
      rw [uIcc_of_le hpos.le] at hM₅
      exact hM₅ t ht

/-! ### 2. Orthonormal Frames, Invariant Jets, and Exact Cauchy--Kovalevskaya Relations -/

private lemma orthonormal_pair_of_unit_orth {n τ : EuclideanSpace ℝ (Fin 2)}
    (hn : ‖n‖ = 1) (hτ : ‖τ‖ = 1) (horth : ⟪n, τ⟫_ℝ = 0) :
    Orthonormal ℝ ![n, τ] := by
  rw [show (![n, τ] : Fin 2 → EuclideanSpace ℝ (Fin 2)) = Matrix.vecCons n ![τ] from rfl,
    orthonormal_vecCons_iff]
  refine ⟨hn, Fin.forall_fin_one.mpr horth, ?_⟩
  rw [orthonormal_subsingleton_iff]
  exact Fin.forall_fin_one.mpr hτ

private noncomputable def orthonormalBasisOfPair {n τ : EuclideanSpace ℝ (Fin 2)}
    (hn : ‖n‖ = 1) (hτ : ‖τ‖ = 1) (horth : ⟪n, τ⟫_ℝ = 0) :
    OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
  let hon := orthonormal_pair_of_unit_orth hn hτ horth
  (basisOfLinearIndependentOfCardEqFinrank hon.linearIndependent (by simp)).toOrthonormalBasis
    (by simpa using hon)

private lemma coe_orthonormalBasisOfPair {n τ : EuclideanSpace ℝ (Fin 2)}
    (hn : ‖n‖ = 1) (hτ : ‖τ‖ = 1) (horth : ⟪n, τ⟫_ℝ = 0) :
    (orthonormalBasisOfPair hn hτ horth : Fin 2 → EuclideanSpace ℝ (Fin 2)) = ![n, τ] := by
  simp [orthonormalBasisOfPair]

/-- Orthogonal coordinate decomposition of any planar point `p` relative to an origin `p₀` and an
orthonormal frame `(n, τ)`. -/
theorem orthonormal_frame_decomp {n τ : EuclideanSpace ℝ (Fin 2)}
    (hn : ‖n‖ = 1) (hτ : ‖τ‖ = 1) (horth : ⟪n, τ⟫_ℝ = 0)
    (p₀ p : EuclideanSpace ℝ (Fin 2)) :
    p₀ + ⟪p - p₀, τ⟫_ℝ • τ + ⟪p - p₀, n⟫_ℝ • n = p := by
  let b := orthonormalBasisOfPair hn hτ horth
  have hrepr := b.sum_repr' (p - p₀)
  rw [Fin.sum_univ_two, show b 0 = n by rw [coe_orthonormalBasisOfPair]; rfl,
    show b 1 = τ by rw [coe_orthonormalBasisOfPair]; rfl,
    real_inner_comm (p - p₀) n, real_inner_comm (p - p₀) τ] at hrepr
  calc
    p₀ + ⟪p - p₀, τ⟫_ℝ • τ + ⟪p - p₀, n⟫_ℝ • n
      = p₀ + (⟪p - p₀, n⟫_ℝ • n + ⟪p - p₀, τ⟫_ℝ • τ) := by abel
    _ = p₀ + (p - p₀) := by rw [hrepr]
    _ = p := add_sub_cancel p₀ p

private lemma laplacian_eq_along_orthonormal {v : EuclideanSpace ℝ (Fin 2) → ℂ}
    {n τ : EuclideanSpace ℝ (Fin 2)} (hn : ‖n‖ = 1) (hτ : ‖τ‖ = 1) (horth : ⟪n, τ⟫_ℝ = 0)
    (hv : ContDiff ℝ 2 v) (q : EuclideanSpace ℝ (Fin 2)) :
    Δ v q =
      TauCeti.iteratedFDerivAlong ℝ [n, n] v q + TauCeti.iteratedFDerivAlong ℝ [τ, τ] v q := by
  let b := orthonormalBasisOfPair hn hτ horth
  rw [congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis v b) q,
    Fin.sum_univ_two]
  have hb0 : b 0 = n := by rw [coe_orthonormalBasisOfPair]; rfl
  have hb1 : b 1 = τ := by rw [coe_orthonormalBasisOfPair]; rfl
  rw [hb0, hb1]
  have h0 : (![n, n] : Fin 2 → EuclideanSpace ℝ (Fin 2)) = fun _ ↦ n := by
    ext i; fin_cases i <;> rfl
  have h1 : (![τ, τ] : Fin 2 → EuclideanSpace ℝ (Fin 2)) = fun _ ↦ τ := by
    ext i; fin_cases i <;> rfl
  rw [h0, h1, ← TauCeti.iteratedFDerivAlong_ofFn_eq_iteratedFDeriv hv,
    ← TauCeti.iteratedFDerivAlong_ofFn_eq_iteratedFDeriv hv]
  rfl

/-- **Orthonormal Frame Laplacian Identity**: for any orthonormal pair `(n, τ)` in
`EuclideanSpace ℝ (Fin 2)` and any `C²` complex field `v`, the planar Laplacian `Δ v q` equals the
sum of the second one-dimensional ray derivatives along `n` and `τ`. -/
theorem laplacian_eq_orthonormal_ray_sum {v : EuclideanSpace ℝ (Fin 2) → ℂ}
    {n τ : EuclideanSpace ℝ (Fin 2)} (hn : ‖n‖ = 1) (hτ : ‖τ‖ = 1) (horth : ⟪n, τ⟫_ℝ = 0)
    (hv : ContDiff ℝ 2 v) (q : EuclideanSpace ℝ (Fin 2)) :
    Δ v q =
      iteratedDeriv 2 (fun s : ℝ ↦ v (q + s • n)) 0 +
        iteratedDeriv 2 (fun s : ℝ ↦ v (q + s • τ)) 0 := by
  rw [laplacian_eq_along_orthonormal hn hτ horth hv q,
    iteratedDeriv_ray_eq_along hv le_rfl q n 0,
    iteratedDeriv_ray_eq_along hv le_rfl q τ 0]
  simp only [zero_smul, add_zero]
  rfl

/-- Zeroth Cartesian right-edge (`x = X`) equation-based normal derivative `ξ₀(y)`. -/
def cartRightDeriv0 (ξ₀ : ℝ → ℂ) (y : ℝ) : ℂ :=
  ξ₀ y

/-- Definitional unfolding of `cartRightDeriv0`. -/
theorem cartRightDeriv0_def (ξ₀ : ℝ → ℂ) (y : ℝ) :
    cartRightDeriv0 ξ₀ y = ξ₀ y :=
  by rfl

/-- First Cartesian right-edge (`x = X`) equation-based normal derivative `ξ₁(y)`. -/
def cartRightDeriv1 (ξ₁ : ℝ → ℂ) (y : ℝ) : ℂ :=
  ξ₁ y

/-- Definitional unfolding of `cartRightDeriv1`. -/
theorem cartRightDeriv1_def (ξ₁ : ℝ → ℂ) (y : ℝ) :
    cartRightDeriv1 ξ₁ y = ξ₁ y :=
  by rfl

/-- Second Cartesian right-edge (`x = X`) equation-based normal derivative
`f(X, y) - ξ₀''(y) - k² ξ₀(y)`. -/
noncomputable def cartRightDeriv2 (k : ℂ) (f : EuclideanSpace ℝ (Fin 2) → ℂ) (X : ℝ)
    (ξ₀ : ℝ → ℂ) (y : ℝ) : ℂ :=
  f (point2D X y) - iteratedDeriv 2 ξ₀ y - k ^ 2 * ξ₀ y

/-- Definitional unfolding of `cartRightDeriv2`. -/
theorem cartRightDeriv2_def (k : ℂ) (f : EuclideanSpace ℝ (Fin 2) → ℂ) (X : ℝ)
    (ξ₀ : ℝ → ℂ) (y : ℝ) :
    cartRightDeriv2 k f X ξ₀ y = f (point2D X y) - iteratedDeriv 2 ξ₀ y - k ^ 2 * ξ₀ y :=
  by rfl

/-- Third Cartesian right-edge (`x = X`) equation-based normal derivative
`(∂_x f)(X, y) - ξ₁''(y) - k² ξ₁(y)`. -/
noncomputable def cartRightDeriv3 (k : ℂ) (f : EuclideanSpace ℝ (Fin 2) → ℂ) (X : ℝ)
    (ξ₁ : ℝ → ℂ) (y : ℝ) : ℂ :=
  deriv (fun x : ℝ ↦ f (point2D x y)) X - iteratedDeriv 2 ξ₁ y - k ^ 2 * ξ₁ y

/-- Definitional unfolding of `cartRightDeriv3`. -/
theorem cartRightDeriv3_def (k : ℂ) (f : EuclideanSpace ℝ (Fin 2) → ℂ) (X : ℝ)
    (ξ₁ : ℝ → ℂ) (y : ℝ) :
    cartRightDeriv3 k f X ξ₁ y =
      deriv (fun x : ℝ ↦ f (point2D x y)) X - iteratedDeriv 2 ξ₁ y - k ^ 2 * ξ₁ y :=
  by rfl

/-- Fourth Cartesian right-edge (`x = X`) equation-based normal derivative
`(∂_x² f)(X, y) - (∂_y² f)(X, y) - k² f(X, y) + ξ₀⁽⁴⁾(y) + 2 k² ξ₀''(y) + k⁴ ξ₀(y)`. -/
noncomputable def cartRightDeriv4 (k : ℂ) (f : EuclideanSpace ℝ (Fin 2) → ℂ) (X : ℝ)
    (ξ₀ : ℝ → ℂ) (y : ℝ) : ℂ :=
  iteratedDeriv 2 (fun x : ℝ ↦ f (point2D x y)) X -
    iteratedDeriv 2 (fun t : ℝ ↦ f (point2D X t)) y -
    k ^ 2 * f (point2D X y) +
    iteratedDeriv 4 ξ₀ y + 2 * k ^ 2 * iteratedDeriv 2 ξ₀ y + k ^ 4 * ξ₀ y

/-- Definitional unfolding of `cartRightDeriv4`. -/
theorem cartRightDeriv4_def (k : ℂ) (f : EuclideanSpace ℝ (Fin 2) → ℂ) (X : ℝ)
    (ξ₀ : ℝ → ℂ) (y : ℝ) :
    cartRightDeriv4 k f X ξ₀ y =
      iteratedDeriv 2 (fun x : ℝ ↦ f (point2D x y)) X -
        iteratedDeriv 2 (fun t : ℝ ↦ f (point2D X t)) y -
        k ^ 2 * f (point2D X y) +
        iteratedDeriv 4 ξ₀ y + 2 * k ^ 2 * iteratedDeriv 2 ξ₀ y + k ^ 4 * ξ₀ y :=
  by rfl

/-- Continuous fourth-degree equation-based Taylor extension near the vertical line `x = X` with
outward unit normal `e₁ = (1, 0)`. -/
noncomputable def cartRightTaylorExt (k : ℂ) (f : EuclideanSpace ℝ (Fin 2) → ℂ) (X : ℝ)
    (ξ₀ ξ₁ : ℝ → ℂ) (p : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  normalTaylorPoly4
    (cartRightDeriv0 ξ₀ (p 1))
    (cartRightDeriv1 ξ₁ (p 1))
    (cartRightDeriv2 k f X ξ₀ (p 1))
    (cartRightDeriv3 k f X ξ₁ (p 1))
    (cartRightDeriv4 k f X ξ₀ (p 1))
    (p 0 - X)

/-- Definitional unfolding of `cartRightTaylorExt`. -/
theorem cartRightTaylorExt_def (k : ℂ) (f : EuclideanSpace ℝ (Fin 2) → ℂ) (X : ℝ)
    (ξ₀ ξ₁ : ℝ → ℂ) (p : EuclideanSpace ℝ (Fin 2)) :
    cartRightTaylorExt k f X ξ₀ ξ₁ p =
      normalTaylorPoly4
        (cartRightDeriv0 ξ₀ (p 1))
        (cartRightDeriv1 ξ₁ (p 1))
        (cartRightDeriv2 k f X ξ₀ (p 1))
        (cartRightDeriv3 k f X ξ₁ (p 1))
        (cartRightDeriv4 k f X ξ₀ (p 1))
        (p 0 - X) :=
  by rfl

/-- Along the boundary line `x = X`, `cartRightTaylorExt` reproduces the Dirichlet datum `ξ₀`. -/
@[simp, grind =]
theorem cartRightTaylorExt_on_edge (k : ℂ) (f : EuclideanSpace ℝ (Fin 2) → ℂ) (X y : ℝ)
    (ξ₀ ξ₁ : ℝ → ℂ) :
    cartRightTaylorExt k f X ξ₀ ξ₁ (point2D X y) = ξ₀ y := by
  simp [cartRightTaylorExt_def, cartRightDeriv0_def]

/-- Zeroth invariant equation-based normal derivative jet along an oriented straight boundary
line `t ↦ p₀ + t • τ`. -/
def edgeNormalJet0 (ξ₀ : ℝ → ℂ) (t : ℝ) : ℂ :=
  ξ₀ t

/-- Definitional unfolding of `edgeNormalJet0`. -/
theorem edgeNormalJet0_def (ξ₀ : ℝ → ℂ) (t : ℝ) :
    edgeNormalJet0 ξ₀ t = ξ₀ t :=
  by rfl

/-- First invariant equation-based normal derivative jet along an oriented straight boundary
line `t ↦ p₀ + t • τ`. -/
def edgeNormalJet1 (ξ₁ : ℝ → ℂ) (t : ℝ) : ℂ :=
  ξ₁ t

/-- Definitional unfolding of `edgeNormalJet1`. -/
theorem edgeNormalJet1_def (ξ₁ : ℝ → ℂ) (t : ℝ) :
    edgeNormalJet1 ξ₁ t = ξ₁ t :=
  by rfl

/-- Second invariant equation-based normal derivative jet `f(p₀ + t τ) - ξ₀''(t) - k² ξ₀(t)` along
an oriented straight boundary line `t ↦ p₀ + t • τ`. -/
noncomputable def edgeNormalJet2 (k : ℂ) (f : EuclideanSpace ℝ (Fin 2) → ℂ)
    (p₀ τ : EuclideanSpace ℝ (Fin 2)) (ξ₀ : ℝ → ℂ) (t : ℝ) : ℂ :=
  f (p₀ + t • τ) - iteratedDeriv 2 ξ₀ t - k ^ 2 * ξ₀ t

/-- Definitional unfolding of `edgeNormalJet2`. -/
theorem edgeNormalJet2_def (k : ℂ) (f : EuclideanSpace ℝ (Fin 2) → ℂ)
    (p₀ τ : EuclideanSpace ℝ (Fin 2)) (ξ₀ : ℝ → ℂ) (t : ℝ) :
    edgeNormalJet2 k f p₀ τ ξ₀ t = f (p₀ + t • τ) - iteratedDeriv 2 ξ₀ t - k ^ 2 * ξ₀ t :=
  by rfl

/-- Third invariant equation-based normal derivative jet `(∂_n f)(p₀ + t τ) - ξ₁''(t) - k² ξ₁(t)`
along an oriented straight boundary line `t ↦ p₀ + t • τ` with unit normal `n`. -/
noncomputable def edgeNormalJet3 (k : ℂ) (f : EuclideanSpace ℝ (Fin 2) → ℂ)
    (p₀ n τ : EuclideanSpace ℝ (Fin 2)) (ξ₁ : ℝ → ℂ) (t : ℝ) : ℂ :=
  deriv (fun s : ℝ ↦ f (p₀ + t • τ + s • n)) 0 - iteratedDeriv 2 ξ₁ t - k ^ 2 * ξ₁ t

/-- Definitional unfolding of `edgeNormalJet3`. -/
theorem edgeNormalJet3_def (k : ℂ) (f : EuclideanSpace ℝ (Fin 2) → ℂ)
    (p₀ n τ : EuclideanSpace ℝ (Fin 2)) (ξ₁ : ℝ → ℂ) (t : ℝ) :
    edgeNormalJet3 k f p₀ n τ ξ₁ t =
      deriv (fun s : ℝ ↦ f (p₀ + t • τ + s • n)) 0 - iteratedDeriv 2 ξ₁ t - k ^ 2 * ξ₁ t :=
  by rfl

/-- Fourth invariant equation-based normal derivative jet
`(∂_n² f - ∂_τ² f - k² f)(p₀ + t τ) + ξ₀⁽⁴⁾(t) + 2 k² ξ₀''(t) + k⁴ ξ₀(t)` along an oriented
straight boundary line `t ↦ p₀ + t • τ` with unit normal `n`. -/
noncomputable def edgeNormalJet4 (k : ℂ) (f : EuclideanSpace ℝ (Fin 2) → ℂ)
    (p₀ n τ : EuclideanSpace ℝ (Fin 2)) (ξ₀ : ℝ → ℂ) (t : ℝ) : ℂ :=
  iteratedDeriv 2 (fun s : ℝ ↦ f (p₀ + t • τ + s • n)) 0 -
    iteratedDeriv 2 (fun s : ℝ ↦ f (p₀ + s • τ)) t -
    k ^ 2 * f (p₀ + t • τ) +
    iteratedDeriv 4 ξ₀ t + 2 * k ^ 2 * iteratedDeriv 2 ξ₀ t + k ^ 4 * ξ₀ t

/-- Definitional unfolding of `edgeNormalJet4`. -/
theorem edgeNormalJet4_def (k : ℂ) (f : EuclideanSpace ℝ (Fin 2) → ℂ)
    (p₀ n τ : EuclideanSpace ℝ (Fin 2)) (ξ₀ : ℝ → ℂ) (t : ℝ) :
    edgeNormalJet4 k f p₀ n τ ξ₀ t =
      iteratedDeriv 2 (fun s : ℝ ↦ f (p₀ + t • τ + s • n)) 0 -
        iteratedDeriv 2 (fun s : ℝ ↦ f (p₀ + s • τ)) t -
        k ^ 2 * f (p₀ + t • τ) +
        iteratedDeriv 4 ξ₀ t + 2 * k ^ 2 * iteratedDeriv 2 ξ₀ t + k ^ 4 * ξ₀ t :=
  by rfl

/-- Continuous fourth-degree equation-based Taylor extension from an oriented straight boundary
line `t ↦ p₀ + t • τ` with unit normal `n` and unit tangent `τ`. -/
noncomputable def edgeTaylorExt (k : ℂ) (f : EuclideanSpace ℝ (Fin 2) → ℂ)
    (p₀ n τ : EuclideanSpace ℝ (Fin 2)) (ξ₀ ξ₁ : ℝ → ℂ)
    (p : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  let t : ℝ := ⟪p - p₀, τ⟫_ℝ
  let ρ : ℝ := ⟪p - p₀, n⟫_ℝ
  normalTaylorPoly4
    (edgeNormalJet0 ξ₀ t)
    (edgeNormalJet1 ξ₁ t)
    (edgeNormalJet2 k f p₀ τ ξ₀ t)
    (edgeNormalJet3 k f p₀ n τ ξ₁ t)
    (edgeNormalJet4 k f p₀ n τ ξ₀ t)
    ρ

/-- Definitional unfolding of `edgeTaylorExt`. -/
theorem edgeTaylorExt_def (k : ℂ) (f : EuclideanSpace ℝ (Fin 2) → ℂ)
    (p₀ n τ : EuclideanSpace ℝ (Fin 2)) (ξ₀ ξ₁ : ℝ → ℂ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    edgeTaylorExt k f p₀ n τ ξ₀ ξ₁ p =
      normalTaylorPoly4
        (edgeNormalJet0 ξ₀ ⟪p - p₀, τ⟫_ℝ)
        (edgeNormalJet1 ξ₁ ⟪p - p₀, τ⟫_ℝ)
        (edgeNormalJet2 k f p₀ τ ξ₀ ⟪p - p₀, τ⟫_ℝ)
        (edgeNormalJet3 k f p₀ n τ ξ₁ ⟪p - p₀, τ⟫_ℝ)
        (edgeNormalJet4 k f p₀ n τ ξ₀ ⟪p - p₀, τ⟫_ℝ)
        ⟪p - p₀, n⟫_ℝ :=
  by rfl

/-- Evaluating `edgeTaylorExt` on the boundary line `p₀ + t • τ` for an orthonormal pair `(n, τ)`
recovers `ξ₀ t`. -/
theorem edgeTaylorExt_on_line {n τ : EuclideanSpace ℝ (Fin 2)}
    (hτ : ‖τ‖ = 1) (horth : ⟪n, τ⟫_ℝ = 0)
    (k : ℂ) (f : EuclideanSpace ℝ (Fin 2) → ℂ) (p₀ : EuclideanSpace ℝ (Fin 2))
    (ξ₀ ξ₁ : ℝ → ℂ) (t : ℝ) :
    edgeTaylorExt k f p₀ n τ ξ₀ ξ₁ (p₀ + t • τ) = ξ₀ t := by
  have hsub : p₀ + t • τ - p₀ = t • τ := add_sub_cancel_left p₀ (t • τ)
  have hn0 : ⟪p₀ + t • τ - p₀, n⟫_ℝ = 0 := by
    rw [hsub, real_inner_smul_left, real_inner_comm n τ, horth, mul_zero]
  have hτt : ⟪p₀ + t • τ - p₀, τ⟫_ℝ = t := by
    rw [hsub, real_inner_smul_left, real_inner_self_eq_norm_sq, hτ, one_pow, mul_one]
  rw [edgeTaylorExt_def, hn0, hτt, normalTaylorPoly4_zero, edgeNormalJet0_def]

private lemma point2D_right_shift (X y s : ℝ) :
    point2D X 0 + y • e₂ + s • e₁ = point2D (X + s) y := by
  rw [point2D_eq_smul_add X 0, point2D_eq_smul_add (X + s) y, zero_smul, add_zero, add_smul]
  abel

private lemma point2D_right_line (X y : ℝ) :
    point2D X 0 + y • e₂ = point2D X y := by
  simpa using point2D_right_shift X y 0

/-- Specialization of `edgeNormalJet0` on `x = X` to `cartRightDeriv0`. -/
theorem edgeNormalJet0_right_eq_cartRightDeriv0 (ξ₀ : ℝ → ℂ) (y : ℝ) :
    edgeNormalJet0 ξ₀ y = cartRightDeriv0 ξ₀ y :=
  by rfl

/-- Specialization of `edgeNormalJet1` on `x = X` to `cartRightDeriv1`. -/
theorem edgeNormalJet1_right_eq_cartRightDeriv1 (ξ₁ : ℝ → ℂ) (y : ℝ) :
    edgeNormalJet1 ξ₁ y = cartRightDeriv1 ξ₁ y :=
  by rfl

/-- Specialization of `edgeNormalJet2` on `x = X` (`p₀ = point2D X 0`, `τ = e₂`) to
`cartRightDeriv2`. -/
@[simp]
theorem edgeNormalJet2_right_eq_cartRightDeriv2 (k : ℂ) (f : EuclideanSpace ℝ (Fin 2) → ℂ)
    (X : ℝ) (ξ₀ : ℝ → ℂ) (y : ℝ) :
    edgeNormalJet2 k f (point2D X 0) e₂ ξ₀ y = cartRightDeriv2 k f X ξ₀ y := by
  rw [edgeNormalJet2_def, cartRightDeriv2_def, point2D_right_line]

/-- Specialization of `edgeNormalJet3` on `x = X` (`p₀ = point2D X 0`, `n = e₁`, `τ = e₂`) to
`cartRightDeriv3`. -/
@[simp]
theorem edgeNormalJet3_right_eq_cartRightDeriv3 (k : ℂ) (f : EuclideanSpace ℝ (Fin 2) → ℂ)
    (X : ℝ) (ξ₁ : ℝ → ℂ) (y : ℝ) :
    edgeNormalJet3 k f (point2D X 0) e₁ e₂ ξ₁ y = cartRightDeriv3 k f X ξ₁ y := by
  rw [edgeNormalJet3_def, cartRightDeriv3_def]
  simp_rw [point2D_right_shift X y]
  rw [deriv_comp_const_add (fun x ↦ f (point2D x y)) X 0, add_zero]

/-- Specialization of `edgeNormalJet4` on `x = X` (`p₀ = point2D X 0`, `n = e₁`, `τ = e₂`) to
`cartRightDeriv4`. -/
@[simp]
theorem edgeNormalJet4_right_eq_cartRightDeriv4 (k : ℂ) (f : EuclideanSpace ℝ (Fin 2) → ℂ)
    (X : ℝ) (ξ₀ : ℝ → ℂ) (y : ℝ) :
    edgeNormalJet4 k f (point2D X 0) e₁ e₂ ξ₀ y = cartRightDeriv4 k f X ξ₀ y := by
  rw [edgeNormalJet4_def, cartRightDeriv4_def]
  simp_rw [point2D_right_shift X y, point2D_right_line X]
  have hshift := congrFun (iteratedDeriv_comp_const_add 2 (fun x ↦ f (point2D x y)) X) 0
  rw [hshift, add_zero]

/-- Specialization of the invariant extension `edgeTaylorExt` on the right boundary line `x = X`
(`p₀ = point2D X 0`, `n = e₁`, `τ = e₂`) to `cartRightTaylorExt`. -/
theorem edgeTaylorExt_right_eq_cartRightTaylorExt (k : ℂ) (f : EuclideanSpace ℝ (Fin 2) → ℂ)
    (X : ℝ) (ξ₀ ξ₁ : ℝ → ℂ) (p : EuclideanSpace ℝ (Fin 2)) :
    edgeTaylorExt k f (point2D X 0) e₁ e₂ ξ₀ ξ₁ p = cartRightTaylorExt k f X ξ₀ ξ₁ p := by
  have ht : ⟪p - point2D X 0, e₂⟫_ℝ = p 1 := by
    rw [e₂_def, EuclideanSpace.inner_single_right]
    simp
  have hρ : ⟪p - point2D X 0, e₁⟫_ℝ = p 0 - X := by
    rw [e₁_def, EuclideanSpace.inner_single_right]
    simp
  rw [edgeTaylorExt_def, cartRightTaylorExt_def, ht, hρ,
    edgeNormalJet0_right_eq_cartRightDeriv0, edgeNormalJet1_right_eq_cartRightDeriv1,
    edgeNormalJet2_right_eq_cartRightDeriv2, edgeNormalJet3_right_eq_cartRightDeriv3,
    edgeNormalJet4_right_eq_cartRightDeriv4]

/-- Odd-order sign flip `(-1) ^ 1 = -1` of `edgeNormalJet1` when negating Neumann data. -/
@[simp, grind =]
theorem edgeNormalJet1_neg (ξ₁ : ℝ → ℂ) (t : ℝ) :
    edgeNormalJet1 (-ξ₁) t = -edgeNormalJet1 ξ₁ t :=
  by rfl

/-- Odd-order sign flip `(-1) ^ 3 = -1` of `edgeNormalJet3` under `n ↦ -n` and `ξ₁ ↦ -ξ₁`. -/
@[simp, grind =]
theorem edgeNormalJet3_neg_normal (k : ℂ) (f : EuclideanSpace ℝ (Fin 2) → ℂ)
    (p₀ n τ : EuclideanSpace ℝ (Fin 2)) (ξ₁ : ℝ → ℂ) (t : ℝ) :
    edgeNormalJet3 k f p₀ (-n) τ (-ξ₁) t = -edgeNormalJet3 k f p₀ n τ ξ₁ t := by
  rw [edgeNormalJet3_def, edgeNormalJet3_def]
  have hd : deriv (fun s : ℝ ↦ f (p₀ + t • τ + s • (-n))) 0 =
      -deriv (fun s : ℝ ↦ f (p₀ + t • τ + s • n)) 0 := by
    have hfun : (fun s : ℝ ↦ f (p₀ + t • τ + s • (-n))) =
        fun s : ℝ ↦ (fun r : ℝ ↦ f (p₀ + t • τ + r • n)) (-s) := by
      funext s; simp only [smul_neg, neg_smul]
    rw [hfun, ← iteratedDeriv_one, ← iteratedDeriv_one]
    have h := iteratedDeriv_comp_neg 1 (fun r : ℝ ↦ f (p₀ + t • τ + r • n)) 0
    simpa using h
  rw [hd, iteratedDeriv_neg, Pi.neg_apply]
  ring

/-- Even-order sign invariance `(-1) ^ 4 = +1` of `edgeNormalJet4` under `n ↦ -n`. -/
@[simp, grind =]
theorem edgeNormalJet4_neg_normal (k : ℂ) (f : EuclideanSpace ℝ (Fin 2) → ℂ)
    (p₀ n τ : EuclideanSpace ℝ (Fin 2)) (ξ₀ : ℝ → ℂ) (t : ℝ) :
    edgeNormalJet4 k f p₀ (-n) τ ξ₀ t = edgeNormalJet4 k f p₀ n τ ξ₀ t := by
  rw [edgeNormalJet4_def, edgeNormalJet4_def]
  have hd2 : iteratedDeriv 2 (fun s : ℝ ↦ f (p₀ + t • τ + s • (-n))) 0 =
      iteratedDeriv 2 (fun s : ℝ ↦ f (p₀ + t • τ + s • n)) 0 := by
    have hfun : (fun s : ℝ ↦ f (p₀ + t • τ + s • (-n))) =
        fun s : ℝ ↦ (fun r : ℝ ↦ f (p₀ + t • τ + r • n)) (-s) := by
      funext s; simp only [smul_neg, neg_smul]
    rw [hfun]
    have h := iteratedDeriv_comp_neg 2 (fun r : ℝ ↦ f (p₀ + t • τ + r • n)) 0
    simpa using h
  rw [hd2]

/-- Normal-orientation invariance of `edgeTaylorExt`: reversing `n ↦ -n` together with `ξ₁ ↦ -ξ₁`
flips odd jets and negates `ρ`, leaving `edgeTaylorExt` unchanged everywhere. -/
@[simp, grind =]
theorem edgeTaylorExt_neg_normal (k : ℂ) (f : EuclideanSpace ℝ (Fin 2) → ℂ)
    (p₀ n τ : EuclideanSpace ℝ (Fin 2)) (ξ₀ ξ₁ : ℝ → ℂ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    edgeTaylorExt k f p₀ (-n) τ ξ₀ (-ξ₁) p = edgeTaylorExt k f p₀ n τ ξ₀ ξ₁ p := by
  rw [edgeTaylorExt_def, edgeTaylorExt_def, inner_neg_right, edgeNormalJet1_neg,
    edgeNormalJet3_neg_normal, edgeNormalJet4_neg_normal]
  exact normalTaylorPoly4_neg_dist _ _ _ _ _ _

private lemma helmholtzPdeOp_eq_along_orthonormal {v : EuclideanSpace ℝ (Fin 2) → ℂ}
    {n τ : EuclideanSpace ℝ (Fin 2)} (hn : ‖n‖ = 1) (hτ : ‖τ‖ = 1) (horth : ⟪n, τ⟫_ℝ = 0)
    (k : ℂ) (hv : ContDiff ℝ 2 v) :
    helmholtzPdeOp k v =
      fun p ↦ TauCeti.iteratedFDerivAlong ℝ [n, n] v p +
        TauCeti.iteratedFDerivAlong ℝ [τ, τ] v p + k ^ 2 * v p := by
  funext p
  rw [helmholtzPdeOp_def, laplacian_eq_along_orthonormal hn hτ horth hv p]

private lemma contDiff_helmholtzPdeOp {v : EuclideanSpace ℝ (Fin 2) → ℂ} {m : ℕ}
    (k : ℂ) (hv : ContDiff ℝ ((m + 2 : ℕ)) v) :
    ContDiff ℝ m (helmholtzPdeOp k v) := by
  have hlap : ContDiff ℝ m (Δ v) := hv.laplacian (by exact_mod_cast le_rfl)
  have hmul : ContDiff ℝ m (fun p ↦ k ^ 2 * v p) :=
    contDiff_const.mul (hv.of_le (by exact_mod_cast Nat.le_add_right m 2))
  have heq : helmholtzPdeOp k v = fun p ↦ Δ v p + k ^ 2 * v p := funext (helmholtzPdeOp_def k v)
  rw [heq]
  exact hlap.add hmul

private lemma eventuallyEq_ray_of_nhds {g f : EuclideanSpace ℝ (Fin 2) → ℂ}
    {q w : EuclideanSpace ℝ (Fin 2)} (h : g =ᶠ[𝓝 q] f) :
    (fun s : ℝ ↦ g (q + s • w)) =ᶠ[𝓝 0] (fun s : ℝ ↦ f (q + s • w)) := by
  have hcont : ContinuousAt (fun s : ℝ ↦ q + s • w) 0 := by fun_prop
  rw [show q = q + (0 : ℝ) • w by simp] at h
  exact hcont.eventually h

/-- **Invariant Cauchy--Kovalevskaya Theorem (`r = 0..4`)**: for any `C⁴` function
`v : EuclideanSpace ℝ (Fin 2) → ℂ`, wavenumber `k : ℂ`, orthonormal boundary frame `(n, τ)`, and
source `f` agreeing with `helmholtzPdeOp k v` in a neighborhood of `q = p₀ + t • τ`, the five
invariant normal derivative jets `edgeNormalJet0`--`edgeNormalJet4` constructed from the exact
Cauchy traces `ξ₀(s) = v(p₀ + s τ)` and `ξ₁(s) = (∂_n v)(p₀ + s τ)` equal the exact normal ray
derivatives `iteratedDeriv r (fun ρ ↦ v (q + ρ • n)) 0` for `r = 0, 1, 2, 3, 4`. -/
theorem edgeNormalJets_eq_iteratedDeriv {v f : EuclideanSpace ℝ (Fin 2) → ℂ}
    {p₀ n τ : EuclideanSpace ℝ (Fin 2)} (hn : ‖n‖ = 1) (hτ : ‖τ‖ = 1) (horth : ⟪n, τ⟫_ℝ = 0)
    (k : ℂ) (t : ℝ) (hv : ContDiff ℝ 4 v)
    (hpde : helmholtzPdeOp k v =ᶠ[𝓝 (p₀ + t • τ)] f) :
    let q := p₀ + t • τ
    let ξ₀ : ℝ → ℂ := fun s ↦ v (p₀ + s • τ)
    let ξ₁ : ℝ → ℂ := fun s ↦ normalDeriv v n (p₀ + s • τ)
    iteratedDeriv 0 (fun ρ : ℝ ↦ v (q + ρ • n)) 0 = edgeNormalJet0 ξ₀ t ∧
      iteratedDeriv 1 (fun ρ : ℝ ↦ v (q + ρ • n)) 0 = edgeNormalJet1 ξ₁ t ∧
      iteratedDeriv 2 (fun ρ : ℝ ↦ v (q + ρ • n)) 0 = edgeNormalJet2 k f p₀ τ ξ₀ t ∧
      iteratedDeriv 3 (fun ρ : ℝ ↦ v (q + ρ • n)) 0 = edgeNormalJet3 k f p₀ n τ ξ₁ t ∧
      iteratedDeriv 4 (fun ρ : ℝ ↦ v (q + ρ • n)) 0 = edgeNormalJet4 k f p₀ n τ ξ₀ t := by
  intro q ξ₀ ξ₁
  let g := helmholtzPdeOp k v
  have hg_cd : ContDiff ℝ 2 g := contDiff_helmholtzPdeOp k (m := 2) hv
  have hv2 : ContDiff ℝ 2 v := hv.of_le (by norm_num)
  have hg_along : g = TauCeti.iteratedFDerivAlong ℝ [n, n] v +
      TauCeti.iteratedFDerivAlong ℝ [τ, τ] v + (k ^ 2) • v := by
    funext p
    simpa [g, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
      congrFun (helmholtzPdeOp_eq_along_orthonormal hn hτ horth k hv2) p
  have hvn_cd : ContDiff ℝ 2 (TauCeti.iteratedFDerivAlong ℝ [n, n] v) :=
    hv.iteratedFDerivAlong [n, n] (by norm_num)
  have hvτ_cd : ContDiff ℝ 2 (TauCeti.iteratedFDerivAlong ℝ [τ, τ] v) :=
    hv.iteratedFDerivAlong [τ, τ] (by norm_num)
  have hv1_cd : ContDiff ℝ 3 (TauCeti.iteratedFDerivAlong ℝ [n] v) :=
    hv.iteratedFDerivAlong [n] (by norm_num)
  have hξ₀_shift : ∀ r ≤ 4, iteratedDeriv r ξ₀ t =
      TauCeti.iteratedFDerivAlong ℝ (List.replicate r τ) v q := fun r hr ↦ by
    have hsh := congrFun (iteratedDeriv_comp_const_add r ξ₀ t) 0
    have hsh' : iteratedDeriv r (fun z : ℝ ↦ ξ₀ (t + z)) 0 = iteratedDeriv r ξ₀ t := by
      simpa [add_zero] using hsh
    have hfun : (fun z : ℝ ↦ ξ₀ (t + z)) = fun z : ℝ ↦ v (q + z • τ) := by
      funext z; dsimp [ξ₀, q]; rw [add_smul, add_assoc]
    rw [← hsh', hfun, iteratedDeriv_ray_eq_along hv hr q τ 0, zero_smul, add_zero]
  have hξ₁_eq : ξ₁ = fun s ↦ TauCeti.iteratedFDerivAlong ℝ [n] v (p₀ + s • τ) := by
    funext s
    change normalDeriv v n (p₀ + s • τ) = TauCeti.iteratedFDerivAlong ℝ [n] v (p₀ + s • τ)
    rw [normalDeriv_def, TauCeti.iteratedFDerivAlong_cons_apply,
      TauCeti.iteratedFDerivAlong_nil]
  have hξ₁_2 : iteratedDeriv 2 ξ₁ t = TauCeti.iteratedFDerivAlong ℝ [τ, τ, n] v q := by
    have hsh := congrFun (iteratedDeriv_comp_const_add 2 ξ₁ t) 0
    have hsh' : iteratedDeriv 2 (fun z : ℝ ↦ ξ₁ (t + z)) 0 = iteratedDeriv 2 ξ₁ t := by
      simpa [add_zero] using hsh
    rw [← hsh']
    simp_rw [hξ₁_eq]
    have hfun : (fun z : ℝ ↦ TauCeti.iteratedFDerivAlong ℝ [n] v (p₀ + (t + z) • τ)) =
        fun z : ℝ ↦ TauCeti.iteratedFDerivAlong ℝ [n] v (q + z • τ) := by
      funext z; dsimp [q]; rw [add_smul, add_assoc]
    rw [hfun, iteratedDeriv_ray_eq_along hv1_cd (by norm_num) q τ 0, zero_smul, add_zero]
    rw [show List.replicate 2 τ = [τ, τ] from rfl, ← TauCeti.iteratedFDerivAlong_append]
    rfl
  have hray_v : ∀ r ≤ 4, iteratedDeriv r (fun ρ : ℝ ↦ v (q + ρ • n)) 0 =
      TauCeti.iteratedFDerivAlong ℝ (List.replicate r n) v q := fun r hr ↦ by
    rw [iteratedDeriv_ray_eq_along hv hr q n 0, zero_smul, add_zero]
  have hfg0 : g q = f q := hpde.eq_of_nhds
  have hf_n1 : deriv (fun s : ℝ ↦ f (q + s • n)) 0 = TauCeti.iteratedFDerivAlong ℝ [n] g q := by
    rw [← iteratedDeriv_one,
      ((eventuallyEq_ray_of_nhds hpde (w := n)).symm).iteratedDeriv_eq 1,
      iteratedDeriv_ray_eq_along hg_cd (by norm_num) q n 0, zero_smul, add_zero]
    rfl
  have hf_n2 : iteratedDeriv 2 (fun s : ℝ ↦ f (q + s • n)) 0 =
      TauCeti.iteratedFDerivAlong ℝ [n, n] g q := by
    rw [((eventuallyEq_ray_of_nhds hpde (w := n)).symm).iteratedDeriv_eq 2,
      iteratedDeriv_ray_eq_along hg_cd le_rfl q n 0, zero_smul, add_zero]
    rfl
  have hf_τ2 : iteratedDeriv 2 (fun s : ℝ ↦ f (p₀ + s • τ)) t =
      TauCeti.iteratedFDerivAlong ℝ [τ, τ] g q := by
    have hsh := congrFun (iteratedDeriv_comp_const_add 2 (fun s : ℝ ↦ f (p₀ + s • τ)) t) 0
    have hsh' : iteratedDeriv 2 (fun z : ℝ ↦ f (p₀ + (t + z) • τ)) 0 =
        iteratedDeriv 2 (fun s : ℝ ↦ f (p₀ + s • τ)) t := by
      simpa [add_zero] using hsh
    have hfun : (fun z : ℝ ↦ f (p₀ + (t + z) • τ)) = fun z : ℝ ↦ f (q + z • τ) := by
      funext z; dsimp [q]; rw [add_smul, add_assoc]
    rw [← hsh', hfun, ((eventuallyEq_ray_of_nhds hpde (w := τ)).symm).iteratedDeriv_eq 2,
      iteratedDeriv_ray_eq_along hg_cd le_rfl q τ 0, zero_smul, add_zero]
    rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [ξ₀, q]
    rfl
  · rw [hray_v 1 (by norm_num), edgeNormalJet1_def, hξ₁_eq]
    exact rfl
  · rw [hray_v 2 (by norm_num), edgeNormalJet2_def, ← hfg0, hξ₀_shift 2 (by norm_num)]
    have hgq := congrFun hg_along q
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hgq
    change TauCeti.iteratedFDerivAlong ℝ [n, n] v q =
      g q - TauCeti.iteratedFDerivAlong ℝ [τ, τ] v q - k ^ 2 * v q
    rw [hgq]
    ring
  · rw [hray_v 3 (by norm_num), edgeNormalJet3_def, show p₀ + t • τ = q from rfl, hf_n1, hξ₁_2]
    have hkv_cd : ContDiff ℝ 2 ((k ^ 2) • v) := hv2.const_smul (k ^ 2)
    have hgn : TauCeti.iteratedFDerivAlong ℝ [n] g q =
        TauCeti.iteratedFDerivAlong ℝ [n, n, n] v q +
          TauCeti.iteratedFDerivAlong ℝ [n, τ, τ] v q +
          k ^ 2 * TauCeti.iteratedFDerivAlong ℝ [n] v q := by
      have ha1 := congrFun
        (TauCeti.iteratedFDerivAlong_add (hvn_cd.add hvτ_cd) hkv_cd [n] (by norm_num)) q
      have ha2 := congrFun (TauCeti.iteratedFDerivAlong_add hvn_cd hvτ_cd [n] (by norm_num)) q
      have ha3 := congrFun (TauCeti.iteratedFDerivAlong_const_smul hv2 (k ^ 2) [n] (by norm_num)) q
      rw [hg_along]
      change TauCeti.iteratedFDerivAlong ℝ [n]
          ((fun x ↦ TauCeti.iteratedFDerivAlong ℝ [n, n] v x +
              TauCeti.iteratedFDerivAlong ℝ [τ, τ] v x) + k ^ 2 • v) q = _
      rw [ha1, Pi.add_apply]
      change TauCeti.iteratedFDerivAlong ℝ [n]
          (TauCeti.iteratedFDerivAlong ℝ [n, n] v + TauCeti.iteratedFDerivAlong ℝ [τ, τ] v) q +
          TauCeti.iteratedFDerivAlong ℝ [n] (k ^ 2 • v) q = _
      rw [ha2, ha3]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← TauCeti.iteratedFDerivAlong_append]
      rfl
    have hperm : TauCeti.iteratedFDerivAlong ℝ [n, τ, τ] v q =
        TauCeti.iteratedFDerivAlong ℝ [τ, τ, n] v q := by
      have hp : ([n] ++ [τ, τ]).Perm ([τ, τ] ++ [n]) := List.perm_append_comm
      exact congrFun (hp.iteratedFDerivAlong_eq hv (by norm_num)) q
    rw [hgn, hperm, hξ₁_eq]
    change TauCeti.iteratedFDerivAlong ℝ [n, n, n] v q =
      TauCeti.iteratedFDerivAlong ℝ [n, n, n] v q +
        TauCeti.iteratedFDerivAlong ℝ [τ, τ, n] v q +
        k ^ 2 * TauCeti.iteratedFDerivAlong ℝ [n] v q -
        TauCeti.iteratedFDerivAlong ℝ [τ, τ, n] v q -
        k ^ 2 * TauCeti.iteratedFDerivAlong ℝ [n] v q
    ring
  · rw [hray_v 4 le_rfl, edgeNormalJet4_def, show p₀ + t • τ = q from rfl, hf_n2, hf_τ2, ← hfg0,
      hξ₀_shift 4 le_rfl, hξ₀_shift 2 (by norm_num)]
    have hkv_cd : ContDiff ℝ 2 ((k ^ 2) • v) := hv2.const_smul (k ^ 2)
    have hgn2 : TauCeti.iteratedFDerivAlong ℝ [n, n] g q =
        TauCeti.iteratedFDerivAlong ℝ [n, n, n, n] v q +
          TauCeti.iteratedFDerivAlong ℝ [n, n, τ, τ] v q +
          k ^ 2 * TauCeti.iteratedFDerivAlong ℝ [n, n] v q := by
      have ha1 := congrFun
        (TauCeti.iteratedFDerivAlong_add (hvn_cd.add hvτ_cd) hkv_cd [n, n] le_rfl) q
      have ha2 := congrFun (TauCeti.iteratedFDerivAlong_add hvn_cd hvτ_cd [n, n] le_rfl) q
      have ha3 := congrFun (TauCeti.iteratedFDerivAlong_const_smul hv2 (k ^ 2) [n, n] le_rfl) q
      rw [hg_along]
      change TauCeti.iteratedFDerivAlong ℝ [n, n]
          ((fun x ↦ TauCeti.iteratedFDerivAlong ℝ [n, n] v x +
              TauCeti.iteratedFDerivAlong ℝ [τ, τ] v x) + k ^ 2 • v) q = _
      rw [ha1, Pi.add_apply]
      change TauCeti.iteratedFDerivAlong ℝ [n, n]
          (TauCeti.iteratedFDerivAlong ℝ [n, n] v + TauCeti.iteratedFDerivAlong ℝ [τ, τ] v) q +
          TauCeti.iteratedFDerivAlong ℝ [n, n] (k ^ 2 • v) q = _
      rw [ha2, ha3]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← TauCeti.iteratedFDerivAlong_append]
      rfl
    have hgτ2 : TauCeti.iteratedFDerivAlong ℝ [τ, τ] g q =
        TauCeti.iteratedFDerivAlong ℝ [τ, τ, n, n] v q +
          TauCeti.iteratedFDerivAlong ℝ [τ, τ, τ, τ] v q +
          k ^ 2 * TauCeti.iteratedFDerivAlong ℝ [τ, τ] v q := by
      have ha1 := congrFun
        (TauCeti.iteratedFDerivAlong_add (hvn_cd.add hvτ_cd) hkv_cd [τ, τ] le_rfl) q
      have ha2 := congrFun (TauCeti.iteratedFDerivAlong_add hvn_cd hvτ_cd [τ, τ] le_rfl) q
      have ha3 := congrFun (TauCeti.iteratedFDerivAlong_const_smul hv2 (k ^ 2) [τ, τ] le_rfl) q
      rw [hg_along]
      change TauCeti.iteratedFDerivAlong ℝ [τ, τ]
          ((fun x ↦ TauCeti.iteratedFDerivAlong ℝ [n, n] v x +
              TauCeti.iteratedFDerivAlong ℝ [τ, τ] v x) + k ^ 2 • v) q = _
      rw [ha1, Pi.add_apply]
      change TauCeti.iteratedFDerivAlong ℝ [τ, τ]
          (TauCeti.iteratedFDerivAlong ℝ [n, n] v + TauCeti.iteratedFDerivAlong ℝ [τ, τ] v) q +
          TauCeti.iteratedFDerivAlong ℝ [τ, τ] (k ^ 2 • v) q = _
      rw [ha2, ha3]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← TauCeti.iteratedFDerivAlong_append]
      rfl
    have hperm : TauCeti.iteratedFDerivAlong ℝ [n, n, τ, τ] v q =
        TauCeti.iteratedFDerivAlong ℝ [τ, τ, n, n] v q := by
      have hp : ([n, n] ++ [τ, τ]).Perm ([τ, τ] ++ [n, n]) := List.perm_append_comm
      exact congrFun (hp.iteratedFDerivAlong_eq hv le_rfl) q
    have hgq := congrFun hg_along q
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hgq
    rw [hgn2, hgτ2, hperm, hgq]
    dsimp only [ξ₀]
    rw [show p₀ + t • τ = q from rfl]
    change TauCeti.iteratedFDerivAlong ℝ [n, n, n, n] v q =
      (TauCeti.iteratedFDerivAlong ℝ [n, n, n, n] v q +
          TauCeti.iteratedFDerivAlong ℝ [τ, τ, n, n] v q +
          k ^ 2 * TauCeti.iteratedFDerivAlong ℝ [n, n] v q) -
        (TauCeti.iteratedFDerivAlong ℝ [τ, τ, n, n] v q +
          TauCeti.iteratedFDerivAlong ℝ [τ, τ, τ, τ] v q +
          k ^ 2 * TauCeti.iteratedFDerivAlong ℝ [τ, τ] v q) -
        k ^ 2 * (TauCeti.iteratedFDerivAlong ℝ [n, n] v q +
          TauCeti.iteratedFDerivAlong ℝ [τ, τ] v q + k ^ 2 * v q) +
        TauCeti.iteratedFDerivAlong ℝ [τ, τ, τ, τ] v q +
        2 * k ^ 2 * TauCeti.iteratedFDerivAlong ℝ [τ, τ] v q + k ^ 4 * v q
    ring

private lemma inner_e₁_e₂ : ⟪e₁, e₂⟫_ℝ = 0 := by
  rw [e₁_def, EuclideanSpace.inner_single_left]
  simp

/-- **Exact Cauchy--Kovalevskaya Right-Edge Theorem (`r = 0..4`)**: for any `C⁴` function
`v : EuclideanSpace ℝ (Fin 2) → ℂ` solving `helmholtzPdeOp k v = f` in a neighborhood of
`point2D X y`, with right-edge Cauchy data `ξ₀(t) = v(X, t)` and `ξ₁(t) = (∂_x v)(X, t)`, the
exact normal derivatives `iteratedDeriv r (fun ρ ↦ v (point2D (X + ρ) y)) 0` for `r = 0, 1, 2, 3, 4`
equal `cartRightDeriv0`--`cartRightDeriv4`. -/
theorem cartRightDerivs_eq_iteratedDeriv {v f : EuclideanSpace ℝ (Fin 2) → ℂ}
    (k : ℂ) (X y : ℝ) (hv : ContDiff ℝ 4 v)
    (hpde : helmholtzPdeOp k v =ᶠ[𝓝 (point2D X y)] f) :
    let ξ₀ : ℝ → ℂ := fun t ↦ v (point2D X t)
    let ξ₁ : ℝ → ℂ := fun t ↦ normalDeriv v e₁ (point2D X t)
    iteratedDeriv 0 (fun ρ : ℝ ↦ v (point2D (X + ρ) y)) 0 = cartRightDeriv0 ξ₀ y ∧
      iteratedDeriv 1 (fun ρ : ℝ ↦ v (point2D (X + ρ) y)) 0 = cartRightDeriv1 ξ₁ y ∧
      iteratedDeriv 2 (fun ρ : ℝ ↦ v (point2D (X + ρ) y)) 0 = cartRightDeriv2 k f X ξ₀ y ∧
      iteratedDeriv 3 (fun ρ : ℝ ↦ v (point2D (X + ρ) y)) 0 = cartRightDeriv3 k f X ξ₁ y ∧
      iteratedDeriv 4 (fun ρ : ℝ ↦ v (point2D (X + ρ) y)) 0 = cartRightDeriv4 k f X ξ₀ y := by
  have hpde' : helmholtzPdeOp k v =ᶠ[𝓝 (point2D X 0 + y • e₂)] f := by
    rwa [point2D_right_line]
  have hinv := edgeNormalJets_eq_iteratedDeriv (p₀ := point2D X 0) (n := e₁) (τ := e₂)
    norm_e₁ norm_e₂ inner_e₁_e₂ k y hv hpde'
  dsimp only at hinv
  have heq_ray : (fun ρ : ℝ ↦ v (point2D X 0 + y • e₂ + ρ • e₁)) =
      fun ρ : ℝ ↦ v (point2D (X + ρ) y) := funext fun ρ ↦ by rw [point2D_right_shift X y ρ]
  have heq_line : (fun s : ℝ ↦ v (point2D X 0 + s • e₂)) =
      fun s : ℝ ↦ v (point2D X s) := funext fun s ↦ by rw [point2D_right_line X s]
  have heq_norm : (fun s : ℝ ↦ normalDeriv v e₁ (point2D X 0 + s • e₂)) =
      fun s : ℝ ↦ normalDeriv v e₁ (point2D X s) := funext fun s ↦ by rw [point2D_right_line X s]
  rw [heq_ray, heq_line, heq_norm,
    edgeNormalJet0_right_eq_cartRightDeriv0, edgeNormalJet1_right_eq_cartRightDeriv1,
    edgeNormalJet2_right_eq_cartRightDeriv2, edgeNormalJet3_right_eq_cartRightDeriv3,
    edgeNormalJet4_right_eq_cartRightDeriv4] at hinv
  exact hinv


end Papers.arxiv_2103_12172

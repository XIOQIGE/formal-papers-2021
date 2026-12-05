module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Adel Khalfallah, Fathi Haggui, Miodrag Mateljević, "Khavinson conjecture for hyperbolic harmonic
functions on the unit ball", arXiv:2103.00638 (v1), https://arxiv.org/abs/2103.00638. Original
paper copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.Analysis.HyperbolicHarmonic.PoissonIntegral
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Papers.arxiv_2103_00638.ExplicitKernelValues

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Khavinson Optimal Gradient Constants, Theorem 1, and Explicit $\mathcal{C}_p(x)$ Evaluations

This module formalizes Section 2 (optimal gradient constants $\mathcal{C}_p(x; \ell)$ and
$\mathcal{C}_p(x)$, Conjecture 1, Lemmas 1–2, and Theorem 1) together with the $\mathcal{C}_p(x)$
evaluations, the Möbius origin-bound derivation, and the $p = \infty$ Gamma-constant erratum
counterexample of Section 3 from Adel Khalfallah, Fathi Haggui, and Miodrag Mateljević,
*Khavinson conjecture for hyperbolic harmonic functions on the unit ball*, `arXiv:2103.00638v1`.

## Main declarations

- Optimal gradient constants (`main.tex` lines 325–331):
  `khavinsonDirectionalConst`, `khavinsonDirectionalConst_def`, `khavinsonDirectionalConst_nonneg`,
  `khavinsonConst`, `khavinsonConst_def`, `khavinsonConst_nonneg`.
- Integral representation and optimality (Lemma 1, equations `(2.1)` & `(2.3)`):
  `khavinsonDirectionalConst_eq_khavinsonIntegral`, `khavinsonDirectionalConst_eq_integral`,
  `abs_inner_gradient_hyperbolicPoissonIntegral_le`, `isLeast_khavinsonDirectionalConst`,
  `khavinsonConst_eq_sSup_directional`, `norm_gradient_hyperbolicPoissonIntegral_le`,
  `isLeast_khavinsonConst`.
- Orthogonal invariance (Lemma 2):
  `khavinsonDirectionalConst_linearIsometryEquiv`, `khavinsonConst_linearIsometryEquiv`.
- Main Theorem 1, Conjecture 1, and `[0, π / 2]` maxima (`main.tex` lines 333–342, 385–401,
  480–487, 532–539):
  `isGreatest_periodicKernelIntegral_Icc_of_lt_one`,
  `isGreatest_periodicKernelIntegral_Icc_of_one_lt`,
  `isGreatest_khavinsonIntegral_axis_Icc_of_lt`, `isGreatest_khavinsonIntegral_axis_Icc_of_gt`,
  `khavinson_theorem_max_of_lt`, `khavinson_theorem_min_of_lt`, `khavinsonConst_eq_radial_of_lt`,
  `khavinson_theorem_max_of_gt`, `khavinson_theorem_min_of_gt`,
  `khavinsonConst_eq_tangential_of_gt`, `khavinson_theorem_const_of_eq_or_top`,
  `khavinsonConst_eq_of_eq_or_top`, `khavinson_theorem`, `khavinson_conjecture`.
- Section 3 explicit $\mathcal{C}_p(x)$ formulas, Burgeth origin bound, erratum #1 counterexample,
  and intended-domain witness:
  `khavinsonDirectionalConst_top_eq_vol`, `khavinsonDirectionalConst_top_eq_gamma`,
  `khavinsonConst_top_eq_gamma`, `norm_gradient_hyperbolicPoissonIntegral_le_top`,
  `erratum_case_top_gamma_counterexample`,
  `norm_gradient_hyperbolicPoissonIntegral_zero_le_burgeth`,
  `norm_gradient_eq_div_norm_gradient_comp_unitBallMobius_zero`,
  `norm_gradient_hyperbolicPoissonIntegral_le_burgeth`, `khavinsonConst_eq_dim`,
  `khavinsonConst_of_lt_dim`, `khavinsonConst_of_gt_dim`, `khavinson_intended_domain_witness`.

## Source correspondence

- Section 2 definitions and `C_p(x) = sup_ℓ C_p(x; ℓ)` (`main.tex`,
  lines 325–331): `khavinsonDirectionalConst`, `khavinsonConst`,
  `khavinsonConst_eq_sSup_directional`.
- Lemma 1 & equation `(2.3)` (`main.tex`, lines 354–360, 378–381):
  `khavinsonDirectionalConst_eq_integral`, `khavinsonDirectionalConst_eq_khavinsonIntegral`.
- Lemma 2 (`main.tex`, lines 364–370):
  `khavinsonDirectionalConst_linearIsometryEquiv`, `khavinsonConst_linearIsometryEquiv`.
- Lemma 4 & Corollary 2.2 `[0, π / 2]` maxima, Conjecture 1 & Theorem 1 (`main.tex`, lines
  333–342, 385–401, 480–487, 532–539):
  `isGreatest_periodicKernelIntegral_Icc_of_lt_one`,
  `isGreatest_periodicKernelIntegral_Icc_of_one_lt`,
  `isGreatest_khavinsonIntegral_axis_Icc_of_lt`, `isGreatest_khavinsonIntegral_axis_Icc_of_gt`,
  `khavinson_theorem`, `khavinson_conjecture`.
- Subsection 3.1 (`main.tex`, lines 560–579):
  `khavinsonDirectionalConst_top_eq_vol`, `khavinsonDirectionalConst_top_eq_gamma`,
  `khavinsonConst_top_eq_gamma`, `norm_gradient_hyperbolicPoissonIntegral_le_top`,
  `erratum_case_top_gamma_counterexample`,
  `norm_gradient_hyperbolicPoissonIntegral_zero_le_burgeth`,
  `norm_gradient_eq_div_norm_gradient_comp_unitBallMobius_zero`,
  `norm_gradient_hyperbolicPoissonIntegral_le_burgeth`.
- Subsections 3.2–3.4 optimal constants (`main.tex`, lines 580–770):
  `khavinsonConst_eq_dim`, `khavinsonConst_of_lt_dim`, `khavinsonConst_of_gt_dim`.

## Formalization Notes

See `README.md#formalization-notes` for the denominator typo $\Gamma(n / 2 + 1)$ vs.
$\Gamma((n + 1) / 2)$ in Subsection 3.1 (lines 564, 570 of `arXiv:2103.00638v1`), witnessed here by
`erratum_case_top_gamma_counterexample`, and for the Subsection 3.4 factor-of-$2$ discrepancy
propagated into `khavinsonConst_of_gt_dim`.
-/

public section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal Gradient RealInnerProductSpace Topology

namespace Papers.arxiv_2103_00638

private abbrev Rn (n : ℕ) := EuclideanSpace ℝ (Fin n)
private noncomputable abbrev Sn (n : ℕ) := Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1
private noncomputable abbrev sphereMeas (n : ℕ) :=
  TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))

/-! ### Part 1: Optimal gradient constants `C_p(x; ℓ)` and `C_p(x)` -/

/-- The optimal directional gradient constant $\mathcal{C}_p(x; \ell)$ (`main.tex` line 329):
the infimum of all $C \ge 0$ such that
$|\langle \nabla \mathcal{P}_h[\phi](x), \ell \rangle| \le C \|\phi\|_{L^p(\sigma)}$ for every
$\phi \in L^p(\mathbb{S}^{n-1}, \sigma)$. -/
noncomputable def khavinsonDirectionalConst (n : ℕ) (p : ℝ≥0∞)
    (x l : EuclideanSpace ℝ (Fin n)) : ℝ :=
  sInf { C : ℝ | 0 ≤ C ∧
    ∀ φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ,
      MeasureTheory.MemLp φ p
        (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) →
        |inner ℝ (gradient (Real.hyperbolicPoissonIntegral φ) x) l| ≤
          C * (MeasureTheory.eLpNorm φ p
            (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)))).toReal }

/-- The optimal gradient norm constant $\mathcal{C}_p(x)$ (`main.tex` line 327):
the infimum of all $C \ge 0$ such that
$\|\nabla \mathcal{P}_h[\phi](x)\| \le C \|\phi\|_{L^p(\sigma)}$ for every
$\phi \in L^p(\mathbb{S}^{n-1}, \sigma)$. -/
noncomputable def khavinsonConst (n : ℕ) (p : ℝ≥0∞) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  sInf { C : ℝ | 0 ≤ C ∧
    ∀ φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ,
      MeasureTheory.MemLp φ p
        (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) →
        ‖gradient (Real.hyperbolicPoissonIntegral φ) x‖ ≤
          C * (MeasureTheory.eLpNorm φ p
            (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)))).toReal }

/-- Definitional unfolding of `khavinsonDirectionalConst`. -/
theorem khavinsonDirectionalConst_def (n : ℕ) (p : ℝ≥0∞) (x l : EuclideanSpace ℝ (Fin n)) :
    khavinsonDirectionalConst n p x l =
      sInf { C : ℝ | 0 ≤ C ∧
        ∀ φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ,
          MeasureTheory.MemLp φ p
            (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) →
            |inner ℝ (gradient (Real.hyperbolicPoissonIntegral φ) x) l| ≤
              C * (MeasureTheory.eLpNorm φ p
                (TauCeti.Probability.uniformSphereMeasure
                  (EuclideanSpace ℝ (Fin n)))).toReal } := by
  rfl

/-- Definitional unfolding of `khavinsonConst`. -/
theorem khavinsonConst_def (n : ℕ) (p : ℝ≥0∞) (x : EuclideanSpace ℝ (Fin n)) :
    khavinsonConst n p x =
      sInf { C : ℝ | 0 ≤ C ∧
        ∀ φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ,
          MeasureTheory.MemLp φ p
            (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) →
            ‖gradient (Real.hyperbolicPoissonIntegral φ) x‖ ≤
              C * (MeasureTheory.eLpNorm φ p
                (TauCeti.Probability.uniformSphereMeasure
                  (EuclideanSpace ℝ (Fin n)))).toReal } := by
  rfl

/-- `khavinsonDirectionalConst` is always nonnegative. -/
theorem khavinsonDirectionalConst_nonneg (n : ℕ) (p : ℝ≥0∞) (x l : EuclideanSpace ℝ (Fin n)) :
    0 ≤ khavinsonDirectionalConst n p x l :=
  Real.sInf_nonneg fun _ hC ↦ hC.1

/-- `khavinsonConst` is always nonnegative. -/
theorem khavinsonConst_nonneg (n : ℕ) (p : ℝ≥0∞) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ khavinsonConst n p x :=
  Real.sInf_nonneg fun _ hC ↦ hC.1

/-! ### Part 2: Lemma 1 (`lem-2.1`, eqs. `eq-1.1` & `CK`) and Optimality -/

private noncomputable def khavinsonPrefactor (n : ℕ) (p : ℝ≥0∞)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  2 * ((n : ℝ) - 1) /
    (1 - ‖x‖ ^ 2) ^ (((n : ℝ) * (conjugateExpReal p - 1) + 1) / conjugateExpReal p)

private lemma nontrivial_Rn_of_one_le {n : ℕ} (hn : 1 ≤ n) : Nontrivial (Rn n) :=
  Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)

private lemma compactSpace_Sn (n : ℕ) : CompactSpace (Sn n) :=
  isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)

private lemma khavinsonPrefactor_pos {n : ℕ} (hn : 2 ≤ n) {x : Rn n}
    (hx : x ∈ Metric.ball 0 1) (p : ℝ≥0∞) :
    0 < khavinsonPrefactor n p x := by
  have hn' : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hx1 : 0 < 1 - ‖x‖ ^ 2 := by rw [mem_ball_zero_iff] at hx; nlinarith [norm_nonneg x]
  rw [khavinsonPrefactor]
  exact div_pos (by linarith) (Real.rpow_pos_of_pos hx1 _)

private lemma norm_eq_sSup_abs_inner_sphere {n : ℕ} (hn : 1 ≤ n) (v : Rn n) :
    ‖v‖ = sSup ((fun l : Sn n ↦ |inner ℝ v (l : Rn n)|) '' univ) := by
  have : NeZero n := ⟨by omega⟩
  let S : Set ℝ := (fun l : Sn n ↦ |inner ℝ v (l : Rn n)|) '' univ
  have hbdd : BddAbove S := ⟨‖v‖, by
    rintro _ ⟨l, -, rfl⟩
    exact (abs_real_inner_le_norm v (l : Rn n)).trans_eq
      (by rw [norm_eq_of_mem_sphere l, mul_one])⟩
  change ‖v‖ = sSup S
  by_cases hv : v = 0
  · subst hv
    let e₀ : Sn n := ⟨EuclideanSpace.single 0 1, by
      rw [mem_sphere_zero_iff_norm]
      exact (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin n)).1 0⟩
    have hS : S = {0} := by
      ext r; simp only [S, mem_image, mem_univ, true_and, inner_zero_left, abs_zero,
        mem_singleton_iff]
      exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨e₀, h.symm⟩⟩
    rw [norm_zero, hS, csSup_singleton]
  · let u : Sn n := ⟨radialUnitVec v, radialUnitVec_mem_sphere hv⟩
    have hu_mem : ‖v‖ ∈ S := ⟨u, mem_univ u, by
      dsimp [u]; rw [inner_self_radialUnitVec hv, abs_of_nonneg (norm_nonneg v)]⟩
    exact le_antisymm (le_csSup hbdd hu_mem) (csSup_le ⟨‖v‖, hu_mem⟩ fun _ hr ↦ by
      rcases hr with ⟨l, -, rfl⟩
      exact (abs_real_inner_le_norm v (l : Rn n)).trans_eq
        (by rw [norm_eq_of_mem_sphere l, mul_one]))

private lemma memLp_of_continuous_Sn {n : ℕ} {g : Sn n → ℝ} (hg : Continuous g) (r : ℝ≥0∞) :
    MemLp g r (sphereMeas n) := by
  have : CompactSpace (Sn n) := compactSpace_Sn n
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  exact (memLp_top_of_bound hg.aestronglyMeasurable C
    (ae_of_all _ fun η ↦ hC η (mem_univ η))).mono_exponent le_top

private lemma integral_rpow_neg_div_poissonKernel_mul_abs_inner {n : ℕ} (hn : 1 ≤ n)
    {p : ℝ≥0∞} (hp1 : 1 < p) (hp_top : p ≠ ⊤) {x : Rn n} (hx : x ∈ Metric.ball 0 1) (l : Rn n) :
    let q : ℝ := conjugateExpReal p
    (∫ η : Sn n,
        (|inner ℝ (η : Rn n) l| *
          (Real.hyperbolicPoissonKernel x (η : Rn n)) ^ (-(1 / p.toReal))) ^ q
        ∂sphereMeas n) =
      (1 - ‖x‖ ^ 2) ^ (-((n : ℝ) - 1) * (q - 1)) * khavinsonIntegral n p x l := by
  intro q
  have hpq : p.toReal.HolderConjugate q := real_holderConjugate_conjugateExpReal hp1 hp_top
  have hdiv : q / p.toReal = q - 1 := by
    have h := hpq.symm.inv_add_inv_eq_one
    have hp_ne : p.toReal ≠ 0 := hpq.ne_zero
    have hq_ne : q ≠ 0 := hpq.symm.ne_zero
    field_simp [hp_ne, hq_ne] at h ⊢
    linarith
  have hx1 : 0 < 1 - ‖x‖ ^ 2 := by rw [mem_ball_zero_iff] at hx; nlinarith [norm_nonneg x]
  rw [khavinsonIntegral_def, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun η ↦ ?_)
  have hsub_pos : 0 < ‖(η : Rn n) - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ by
    have h1 := mem_ball_zero_iff.mp hx
    have h2 := norm_eq_of_mem_sphere η
    linarith [h ▸ h2])
  have hP_pos : 0 < Real.hyperbolicPoissonKernel x (η : Rn n) :=
    Real.hyperbolicPoissonKernel_pos hx η.2
  have hP_eq : (Real.hyperbolicPoissonKernel x (η : Rn n)) ^ (-(q - 1)) =
      (1 - ‖x‖ ^ 2) ^ (-((n : ℝ) - 1) * (q - 1)) *
        ‖(η : Rn n) - x‖ ^ (2 * ((n : ℝ) - 1) * (q - 1)) := by
    rw [Real.hyperbolicPoissonKernel_def, ← Real.rpow_natCast _ (n - 1),
      Nat.cast_sub hn, Nat.cast_one, ← Real.rpow_mul (div_nonneg hx1.le (sq_nonneg _)),
      norm_sub_rev x (η : Rn n), div_eq_mul_inv,
      Real.mul_rpow hx1.le (inv_nonneg.mpr (sq_nonneg _)),
      Real.inv_rpow (sq_nonneg _), ← Real.rpow_natCast ‖(η : Rn n) - x‖ 2,
      ← Real.rpow_mul hsub_pos.le, ← Real.rpow_neg hsub_pos.le]
    congr 2 <;> [ring; (push_cast; ring)]
  dsimp only
  rw [Real.mul_rpow (abs_nonneg _) (Real.rpow_nonneg hP_pos.le _),
    ← Real.rpow_mul hP_pos.le,
    show -(1 / p.toReal) * q = -(q / p.toReal) by ring, hdiv, hP_eq]
  ring

private lemma prefactor_mul_rpow_eq_directional_scale {n : ℕ} (hn : 2 ≤ n)
    {p : ℝ≥0∞} (hp1 : 1 < p) {x : Rn n} (hx : x ∈ Metric.ball 0 1) :
    let q : ℝ := conjugateExpReal p
    (2 * ((n - 1 : ℕ) : ℝ) / (1 - ‖x‖ ^ 2)) *
        ((1 - ‖x‖ ^ 2) ^ (-((n : ℝ) - 1) * (q - 1))) ^ (1 / q) =
      khavinsonPrefactor n p x := by
  intro q
  have hq_ne : conjugateExpReal p ≠ 0 := (conjugateExpReal_pos hp1).ne'
  have hx1 : 0 < 1 - ‖x‖ ^ 2 := by rw [mem_ball_zero_iff] at hx; nlinarith [norm_nonneg x]
  rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, ← Real.rpow_mul hx1.le, khavinsonPrefactor]
  dsimp only [q]
  rw [div_mul_eq_mul_div, div_eq_div_iff hx1.ne' (Real.rpow_pos_of_pos hx1 _).ne',
    mul_assoc, ← Real.rpow_add hx1,
    show -((n : ℝ) - 1) * (conjugateExpReal p - 1) * (1 / conjugateExpReal p) +
        ((n : ℝ) * (conjugateExpReal p - 1) + 1) / conjugateExpReal p = 1 by
      field_simp [hq_ne]; ring,
    Real.rpow_one]

private lemma abs_inner_gradient_le_formula {n : ℕ} (hn : 2 ≤ n) {p : ℝ≥0∞} (hp1 : 1 < p)
    {x l : Rn n} (hx : x ∈ Metric.ball 0 1)
    {φ : Sn n → ℝ} (hφ : MemLp φ p (sphereMeas n)) :
    |inner ℝ (gradient (Real.hyperbolicPoissonIntegral φ) x) l| ≤
      khavinsonPrefactor n p x * (khavinsonIntegral n p x l) ^ (1 / conjugateExpReal p) *
        (eLpNorm φ p (sphereMeas n)).toReal := by
  have : NeZero n := ⟨by omega⟩
  have := nontrivial_Rn_of_one_le (by omega : 1 ≤ n)
  let σ := sphereMeas n
  let q : ℝ := conjugateExpReal p
  have hφ_int : Integrable φ σ := hφ.integrable hp1.le
  have hx1 : 0 < 1 - ‖x‖ ^ 2 := by rw [mem_ball_zero_iff] at hx; nlinarith [norm_nonneg x]
  have hinner := Real.inner_gradient_hyperbolicPoissonIntegral_eq_mobius hφ_int hx l
  have habs_int : |inner ℝ (gradient (Real.hyperbolicPoissonIntegral φ) x) l| ≤
      (2 * ((n - 1 : ℕ) : ℝ) / (1 - ‖x‖ ^ 2)) *
        ∫ η : Sn n, |inner ℝ (η : Rn n) l| * |φ (Real.unitBallMobiusSphere hx η)| ∂σ := by
    rw [hinner, abs_mul, abs_neg,
      abs_of_nonneg (div_nonneg (by positivity) hx1.le)]
    refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (by positivity) hx1.le)
    have hint_prod : Integrable (fun η : Sn n ↦
        inner ℝ (η : Rn n) l * φ (Real.unitBallMobiusSphere hx η)) σ := by
      have hcomp := Real.integrable_comp_unitBallMobiusSphere hx hφ_int
      refine (hcomp.norm.const_mul ‖l‖).mono'
        (((continuous_subtype_val.inner continuous_const).aestronglyMeasurable).mul
          hcomp.aestronglyMeasurable) (ae_of_all _ fun η ↦ ?_)
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right
        ((abs_real_inner_le_norm (η : Rn n) l).trans_eq
          (by rw [norm_eq_of_mem_sphere η, one_mul])) (abs_nonneg _)
    refine (Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans_eq ?_
    refine integral_congr_ae (ae_of_all _ fun η ↦ ?_)
    dsimp only
    rw [Real.norm_eq_abs, abs_mul]
  by_cases htop : p = ⊤
  · subst htop
    have hbound_φ : ∀ᵐ ζ ∂σ, |φ ζ| ≤ (eLpNorm φ ⊤ σ).toReal := by
      simpa [Real.norm_eq_abs, toReal_eLpNorm] using ae_le_lpNorm_exponent_top hφ
    have hbound_comp : ∀ᵐ η ∂σ, |φ (Real.unitBallMobiusSphere hx η)| ≤ (eLpNorm φ ⊤ σ).toReal :=
      (Real.quasiMeasurePreserving_unitBallMobiusSphere hx).ae hbound_φ
    have hK_cont : Continuous (fun η : Sn n ↦ |inner ℝ (η : Rn n) l|) :=
      (continuous_subtype_val.inner continuous_const).abs
    have : CompactSpace (Sn n) := compactSpace_Sn n
    have hK_int : Integrable (fun η : Sn n ↦ |inner ℝ (η : Rn n) l|) σ :=
      hK_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hcomp_int : Integrable (fun η : Sn n ↦
        |inner ℝ (η : Rn n) l| * |φ (Real.unitBallMobiusSphere hx η)|) σ := by
      have hc := Real.integrable_comp_unitBallMobiusSphere hx hφ_int
      refine (hc.norm.const_mul ‖l‖).mono'
        (hK_cont.aestronglyMeasurable.mul hc.norm.aestronglyMeasurable) (ae_of_all _ fun η ↦ ?_)
      rw [norm_mul, Real.norm_of_nonneg (abs_nonneg _), Real.norm_of_nonneg (abs_nonneg _),
        Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right
        ((abs_real_inner_le_norm (η : Rn n) l).trans_eq
          (by rw [norm_eq_of_mem_sphere η, one_mul])) (abs_nonneg _)
    have hint_le : (∫ η : Sn n, |inner ℝ (η : Rn n) l| * |φ (Real.unitBallMobiusSphere hx η)| ∂σ) ≤
        khavinsonIntegral n ⊤ x l * (eLpNorm φ ⊤ σ).toReal := by
      rw [khavinsonIntegral_top, ← integral_mul_const]
      refine integral_mono_ae hcomp_int (hK_int.mul_const _) ?_
      filter_upwards [hbound_comp] with η hη
      exact mul_le_mul_of_nonneg_left hη (abs_nonneg _)
    refine habs_int.trans ((mul_le_mul_of_nonneg_left hint_le
      (div_nonneg (by positivity) hx1.le)).trans_eq ?_)
    rw [conjugateExpReal_top, div_one, Real.rpow_one, khavinsonPrefactor, conjugateExpReal_top,
      Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    norm_num; dsimp [σ]; ring
  · have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
    have hpq : p.toReal.HolderConjugate q := real_holderConjugate_conjugateExpReal hp1 htop
    let g : Sn n → ℝ := fun η ↦
      |inner ℝ (η : Rn n) l| * (Real.hyperbolicPoissonKernel x (η : Rn n)) ^ (-(1 / p.toReal))
    let ψ : Sn n → ℝ := fun η ↦
      |φ (Real.unitBallMobiusSphere hx η)| *
        (Real.hyperbolicPoissonKernel x (η : Rn n)) ^ (1 / p.toReal)
    have hg_cont : Continuous g :=
      (continuous_subtype_val.inner continuous_const).abs.mul
        ((Real.continuous_hyperbolicPoissonKernel_sphere hx).rpow_const fun η ↦
          Or.inl (Real.hyperbolicPoissonKernel_pos hx η.2).ne')
    have hg_mem : MemLp g (ENNReal.ofReal q) σ := memLp_of_continuous_Sn hg_cont _
    have hφ_p : Integrable (fun ζ : Sn n ↦ |φ ζ| ^ p.toReal) σ := by
      simpa [Real.norm_eq_abs] using hφ.integrable_norm_rpow hp0 htop
    have hψ_eq_pow : ∀ η : Sn n, ψ η ^ p.toReal =
        |φ (Real.unitBallMobiusSphere hx η)| ^ p.toReal *
          Real.hyperbolicPoissonKernel x (η : Rn n) := fun η ↦ by
      have hP_pos := Real.hyperbolicPoissonKernel_pos hx η.2
      dsimp [ψ]
      rw [Real.mul_rpow (abs_nonneg _) (Real.rpow_nonneg hP_pos.le _),
        ← Real.rpow_mul hP_pos.le, one_div_mul_cancel hpq.ne_zero, Real.rpow_one]
    have hψ_p_int : Integrable (fun η : Sn n ↦ ψ η ^ p.toReal) σ := by
      rw [show (fun η : Sn n ↦ ψ η ^ p.toReal) = _ from funext hψ_eq_pow]
      exact (Real.integrable_comp_unitBallMobiusSphere_mul_hyperbolicPoissonKernel_iff hx).mpr hφ_p
    have hψ_meas : AEStronglyMeasurable ψ σ :=
      (hφ.aestronglyMeasurable.norm.comp_quasiMeasurePreserving
        (Real.quasiMeasurePreserving_unitBallMobiusSphere hx)).mul
        ((Real.continuous_hyperbolicPoissonKernel_sphere hx).rpow_const fun η ↦
          Or.inl (Real.hyperbolicPoissonKernel_pos hx η.2).ne').aestronglyMeasurable
    have hψ_mem : MemLp ψ (ENNReal.ofReal p.toReal) σ := by
      rw [ENNReal.ofReal_toReal htop, memLp_iff,
        eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hp0 htop hψ_meas]
      have hlin : (∫⁻ η : Sn n, ‖ψ η‖ₑ ^ p.toReal ∂σ) =
          ∫⁻ η : Sn n, ‖ψ η ^ p.toReal‖ₑ ∂σ := by
        refine lintegral_congr fun η ↦ ?_
        have hψ_nn : 0 ≤ ψ η := mul_nonneg (abs_nonneg _)
          (Real.rpow_nonneg (Real.hyperbolicPoissonKernel_pos hx η.2).le _)
        rw [← ofReal_norm, ← ofReal_norm, Real.norm_of_nonneg hψ_nn,
          Real.norm_of_nonneg (Real.rpow_nonneg hψ_nn _),
          ENNReal.ofReal_rpow_of_nonneg hψ_nn hpq.nonneg]
      rw [hlin]
      exact hψ_p_int.2
    have hprod_eq : ∀ η : Sn n,
        |inner ℝ (η : Rn n) l| * |φ (Real.unitBallMobiusSphere hx η)| = g η * ψ η := fun η ↦ by
      have hP_pos := Real.hyperbolicPoissonKernel_pos hx η.2
      dsimp [g, ψ]
      calc
        |inner ℝ (η : Rn n) l| * |φ (Real.unitBallMobiusSphere hx η)|
            = |inner ℝ (η : Rn n) l| * |φ (Real.unitBallMobiusSphere hx η)| *
                ((Real.hyperbolicPoissonKernel x (η : Rn n)) ^ (-(1 / p.toReal)) *
                  (Real.hyperbolicPoissonKernel x (η : Rn n)) ^ (1 / p.toReal)) := by
              rw [← Real.rpow_add hP_pos, neg_add_cancel, Real.rpow_zero, mul_one]
        _ = _ := by ring
    have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg hpq.symm
      (ae_of_all _ fun η ↦ mul_nonneg (abs_nonneg _)
        (Real.rpow_nonneg (Real.hyperbolicPoissonKernel_pos hx η.2).le _))
      (ae_of_all _ fun η ↦ mul_nonneg (abs_nonneg _)
        (Real.rpow_nonneg (Real.hyperbolicPoissonKernel_pos hx η.2).le _))
      hg_mem hψ_mem
    have hψ_norm : (∫ η : Sn n, ψ η ^ p.toReal ∂σ) ^ (1 / p.toReal) =
        (eLpNorm φ p σ).toReal := by
      rw [show (fun η : Sn n ↦ ψ η ^ p.toReal) = _ from funext hψ_eq_pow,
        ← Real.integral_comp_unitBallMobiusSphere_mul_hyperbolicPoissonKernel hx
          (fun ζ : Sn n ↦ |φ ζ| ^ p.toReal),
        toReal_eLpNorm, lpNorm_eq_integral_norm_rpow_toReal hp0 htop hφ.aestronglyMeasurable,
        one_div]
      simp_rw [Real.norm_eq_abs]
    have hg_norm := integral_rpow_neg_div_poissonKernel_mul_abs_inner (by omega) hp1 htop hx l
    simp_rw [hprod_eq] at habs_int
    refine habs_int.trans ((mul_le_mul_of_nonneg_left hholder
      (div_nonneg (by positivity) hx1.le)).trans_eq ?_)
    rw [hg_norm, hψ_norm,
      Real.mul_rpow (Real.rpow_nonneg hx1.le _) (khavinsonIntegral_nonneg n p x l),
      ← mul_assoc, ← mul_assoc, prefactor_mul_rpow_eq_directional_scale hn hp1 hx]

/-- **Lemma 1 (`CK` form, `main.tex` line 380)**: for $n \ge 2$, $p \in (1, \infty]$,
$x \in \mathbb{B}^n$, and $\ell \in \mathbb{S}^{n-1}$, with $q = \mathrm{conjugateExpReal}\, p$,
$$\mathcal{C}_p(x; \ell) =
  \frac{2(n - 1)}{(1 - \|x\|^2)^{(n(q - 1) + 1) / q}}
    \bigl(\mathcal{K}_p(x; \ell)\bigr)^{1 / q}.$$ -/
theorem khavinsonDirectionalConst_eq_khavinsonIntegral {n : ℕ} (hn : 2 ≤ n)
    {p : ℝ≥0∞} (hp : 1 < p) {x l : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Metric.ball 0 1) (hl : l ∈ Metric.sphere 0 1) :
    khavinsonDirectionalConst n p x l =
      (2 * ((n : ℝ) - 1) /
        (1 - ‖x‖ ^ 2) ^ (((n : ℝ) * (conjugateExpReal p - 1) + 1) / conjugateExpReal p)) *
      (khavinsonIntegral n p x l) ^ (1 / conjugateExpReal p) := by
  have : NeZero n := ⟨by omega⟩
  have := nontrivial_Rn_of_one_le (by omega : 1 ≤ n)
  let σ := sphereMeas n
  let q : ℝ := conjugateExpReal p
  let Kstar : ℝ := khavinsonPrefactor n p x * (khavinsonIntegral n p x l) ^ (1 / q)
  have hKstar_nn : 0 ≤ Kstar := mul_nonneg (khavinsonPrefactor_pos hn hx p).le
    (Real.rpow_nonneg (khavinsonIntegral_nonneg n p x l) _)
  let S : Set ℝ := { C : ℝ | 0 ≤ C ∧
    ∀ φ : Sn n → ℝ, MemLp φ p σ →
      |inner ℝ (gradient (Real.hyperbolicPoissonIntegral φ) x) l| ≤ C * (eLpNorm φ p σ).toReal }
  have hKstar_mem : Kstar ∈ S :=
    ⟨hKstar_nn, fun φ hφ ↦ abs_inner_gradient_le_formula hn hp hx hφ⟩
  change sInf S = Kstar
  refine le_antisymm (csInf_le ⟨0, fun _ hC ↦ hC.1⟩ hKstar_mem)
    (le_csInf ⟨Kstar, hKstar_mem⟩ fun C ⟨hC0, hC⟩ ↦ ?_)
  have hx1 : 0 < 1 - ‖x‖ ^ 2 := by rw [mem_ball_zero_iff] at hx; nlinarith [norm_nonneg x]
  by_cases htop : p = ⊤
  · subst htop
    let sgn : ℝ → ℝ := fun t ↦ if 0 ≤ t then -1 else 1
    have hsgn_meas : Measurable sgn :=
      Measurable.ite measurableSet_Ici measurable_const measurable_const
    let φ_ext : Sn n → ℝ := fun ζ ↦ sgn (inner ℝ (Real.unitBallMobiusSphere hx ζ : Rn n) l)
    have hφ_meas : Measurable φ_ext :=
      hsgn_meas.comp ((continuous_subtype_val.comp
        (Real.continuous_unitBallMobiusSphere hx)).inner continuous_const).measurable
    have hφ_abs : ∀ ζ : Sn n, ‖φ_ext ζ‖ = 1 := fun ζ ↦ by
      dsimp [φ_ext, sgn]
      split_ifs <;> simp
    have hφ_mem : MemLp φ_ext ⊤ σ :=
      memLp_top_of_bound hφ_meas.aestronglyMeasurable 1 (ae_of_all _ fun ζ ↦ (hφ_abs ζ).le)
    have hnorm_le : (eLpNorm φ_ext ⊤ σ).toReal ≤ 1 := by
      have h1 : eLpNorm φ_ext ⊤ σ ≤ 1 := by
        rw [eLpNorm_exponent_top hφ_meas.aestronglyMeasurable]
        simpa using eLpNormEssSup_le_of_ae_bound (μ := σ) (C := 1)
          (ae_of_all _ fun ζ ↦ (hφ_abs ζ).le)
      exact (ENNReal.toReal_mono ENNReal.one_ne_top h1).trans_eq ENNReal.toReal_one
    have hφ_int : Integrable φ_ext σ := hφ_mem.integrable le_top
    have hval : inner ℝ (gradient (Real.hyperbolicPoissonIntegral φ_ext) x) l = Kstar := by
      rw [Real.inner_gradient_hyperbolicPoissonIntegral_eq_mobius hφ_int hx l]
      have hpt : ∀ η : Sn n,
          inner ℝ (η : Rn n) l * φ_ext (Real.unitBallMobiusSphere hx η) =
            -|inner ℝ (η : Rn n) l| := fun η ↦ by
        dsimp [φ_ext, sgn]
        rw [Real.unitBallMobiusSphere_unitBallMobiusSphere]
        split_ifs with h0
        · rw [abs_of_nonneg h0]; ring
        · rw [abs_of_neg (lt_of_not_ge h0)]; ring
      simp_rw [hpt, integral_neg]
      dsimp only [Kstar, q]
      rw [conjugateExpReal_top, div_one, Real.rpow_one, khavinsonIntegral_top,
        khavinsonPrefactor, conjugateExpReal_top, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      norm_num
    have hle := hC φ_ext hφ_mem
    rw [hval, abs_of_nonneg hKstar_nn] at hle
    exact hle.trans (by nlinarith)
  · have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
    have hpq : p.toReal.HolderConjugate q := real_holderConjugate_conjugateExpReal hp htop
    have hdiv_pq : (q - 1) * p.toReal = q := by
      have h := hpq.symm.inv_add_inv_eq_one
      field_simp [hpq.ne_zero, hpq.symm.ne_zero] at h ⊢
      linarith
    let g : Sn n → ℝ := fun η ↦
      |inner ℝ (η : Rn n) l| * (Real.hyperbolicPoissonKernel x (η : Rn n)) ^ (-(1 / p.toReal))
    let sgn : ℝ → ℝ := fun t ↦ if 0 ≤ t then -1 else 1
    have hsgn_meas : Measurable sgn :=
      Measurable.ite measurableSet_Ici measurable_const measurable_const
    let ψ_ext : Sn n → ℝ := fun η ↦
      sgn (inner ℝ (η : Rn n) l) * g η ^ (q - 1) *
        (Real.hyperbolicPoissonKernel x (η : Rn n)) ^ (-(1 / p.toReal))
    let φ_ext : Sn n → ℝ := fun ζ ↦ ψ_ext (Real.unitBallMobiusSphere hx ζ)
    have hg_cont : Continuous g :=
      (continuous_subtype_val.inner continuous_const).abs.mul
        ((Real.continuous_hyperbolicPoissonKernel_sphere hx).rpow_const fun η ↦
          Or.inl (Real.hyperbolicPoissonKernel_pos hx η.2).ne')
    have hq1_pos : 0 < q - 1 := sub_pos.mpr (one_lt_conjugateExpReal hp htop)
    have hψ_meas : Measurable ψ_ext :=
      ((hsgn_meas.comp (continuous_subtype_val.inner continuous_const).measurable).mul
        (hg_cont.rpow_const fun _ ↦ Or.inr hq1_pos.le).measurable).mul
        ((Real.continuous_hyperbolicPoissonKernel_sphere hx).rpow_const fun η ↦
          Or.inl (Real.hyperbolicPoissonKernel_pos hx η.2).ne').measurable
    have hφ_meas : Measurable φ_ext := hψ_meas.comp (Real.measurable_unitBallMobiusSphere hx)
    have hφ_bdd : ∃ B : ℝ, ∀ ζ : Sn n, ‖φ_ext ζ‖ ≤ B := by
      let maj : Sn n → ℝ := fun η ↦
        g η ^ (q - 1) * (Real.hyperbolicPoissonKernel x (η : Rn n)) ^ (-(1 / p.toReal))
      have hmaj_cont : Continuous maj :=
        (hg_cont.rpow_const fun _ ↦ Or.inr hq1_pos.le).mul
          ((Real.continuous_hyperbolicPoissonKernel_sphere hx).rpow_const fun η ↦
            Or.inl (Real.hyperbolicPoissonKernel_pos hx η.2).ne')
      have : CompactSpace (Sn n) := compactSpace_Sn n
      obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hmaj_cont.continuousOn
      refine ⟨B, fun ζ ↦ ?_⟩
      let η := Real.unitBallMobiusSphere hx ζ
      have hsgn1 : |sgn (inner ℝ (η : Rn n) l)| = 1 := by dsimp [sgn]; split_ifs <;> simp
      have hnorm_eq : ‖φ_ext ζ‖ = ‖maj η‖ := by
        change |sgn (inner ℝ (η : Rn n) l) * g η ^ (q - 1) *
            (Real.hyperbolicPoissonKernel x (η : Rn n)) ^ (-(1 / p.toReal))| =
          |g η ^ (q - 1) * (Real.hyperbolicPoissonKernel x (η : Rn n)) ^ (-(1 / p.toReal))|
        rw [mul_assoc, abs_mul, hsgn1, one_mul]
      rw [hnorm_eq]
      exact hB η (mem_univ η)
    obtain ⟨B, hB⟩ := hφ_bdd
    have hφ_mem : MemLp φ_ext p σ :=
      (memLp_top_of_bound hφ_meas.aestronglyMeasurable B
        (ae_of_all _ hB)).mono_exponent le_top
    have hφ_int : Integrable φ_ext σ := hφ_mem.integrable hp.le
    let I : ℝ := ∫ η : Sn n, g η ^ q ∂σ
    have hI_eq : I = (1 - ‖x‖ ^ 2) ^ (-((n : ℝ) - 1) * (q - 1)) * khavinsonIntegral n p x l :=
      integral_rpow_neg_div_poissonKernel_mul_abs_inner (by omega) hp htop hx l
    have hI_pos : 0 < I := by
      rw [hI_eq]
      exact mul_pos (Real.rpow_pos_of_pos hx1 _) (khavinsonIntegral_pos (by omega) hp hx hl)
    have hnorm_φ : (eLpNorm φ_ext p σ).toReal = I ^ (1 / p.toReal) := by
      rw [toReal_eLpNorm, lpNorm_eq_integral_norm_rpow_toReal hp0 htop hφ_meas.aestronglyMeasurable,
        Real.integral_comp_unitBallMobiusSphere_mul_hyperbolicPoissonKernel hx
          (fun ζ : Sn n ↦ ‖φ_ext ζ‖ ^ p.toReal), ← one_div]
      congr 1
      refine integral_congr_ae (ae_of_all _ fun η ↦ ?_)
      have hP_pos := Real.hyperbolicPoissonKernel_pos hx η.2
      have hg_nn : 0 ≤ g η := mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hP_pos.le _)
      have hsgn1 : |sgn (inner ℝ (η : Rn n) l)| = 1 := by dsimp [sgn]; split_ifs <;> simp
      dsimp only [φ_ext, ψ_ext]
      rw [Real.unitBallMobiusSphere_unitBallMobiusSphere, Real.norm_eq_abs, abs_mul, abs_mul,
        hsgn1, one_mul, abs_of_nonneg (Real.rpow_nonneg hg_nn _),
        abs_of_nonneg (Real.rpow_nonneg hP_pos.le _),
        Real.mul_rpow (Real.rpow_nonneg hg_nn _) (Real.rpow_nonneg hP_pos.le _),
        ← Real.rpow_mul hg_nn, hdiv_pq, ← Real.rpow_mul hP_pos.le,
        neg_mul, one_div_mul_cancel hpq.ne_zero, mul_assoc,
        Real.rpow_neg_one, inv_mul_cancel₀ hP_pos.ne', mul_one]
    have hval : inner ℝ (gradient (Real.hyperbolicPoissonIntegral φ_ext) x) l =
        (2 * ((n - 1 : ℕ) : ℝ) / (1 - ‖x‖ ^ 2)) * I := by
      rw [Real.inner_gradient_hyperbolicPoissonIntegral_eq_mobius hφ_int hx l]
      have hpt : ∀ η : Sn n,
          inner ℝ (η : Rn n) l * φ_ext (Real.unitBallMobiusSphere hx η) = -(g η ^ q) := fun η ↦ by
        have hP_pos := Real.hyperbolicPoissonKernel_pos hx η.2
        have hg_nn : 0 ≤ g η := mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hP_pos.le _)
        have hsgn_mul : inner ℝ (η : Rn n) l * sgn (inner ℝ (η : Rn n) l) =
            -|inner ℝ (η : Rn n) l| := by
          dsimp [sgn]
          split_ifs with h0
          · rw [abs_of_nonneg h0]; ring
          · rw [abs_of_neg (lt_of_not_ge h0)]; ring
        dsimp [φ_ext, ψ_ext]
        rw [Real.unitBallMobiusSphere_unitBallMobiusSphere, ← mul_assoc, ← mul_assoc, hsgn_mul]
        have hg1 : |inner ℝ (η : Rn n) l| *
            (Real.hyperbolicPoissonKernel x (η : Rn n)) ^ (-(1 / p.toReal)) = g η := rfl
        calc
          -|inner ℝ (η : Rn n) l| * g η ^ (q - 1) *
              (Real.hyperbolicPoissonKernel x (η : Rn n)) ^ (-(1 / p.toReal))
              = -(g η * g η ^ (q - 1)) := by rw [← hg1]; ring
          _ = -(g η ^ q) := by
              congr 1
              rcases hg_nn.eq_or_lt with hg0 | hg_pos
              · rw [← hg0, zero_mul, Real.zero_rpow hpq.symm.ne_zero]
              · rw [show g η * g η ^ (q - 1) = g η ^ (1 : ℝ) * g η ^ (q - 1) by rw [Real.rpow_one],
                  ← Real.rpow_add hg_pos, add_sub_cancel]
      simp_rw [hpt, integral_neg]
      dsimp [I]; ring
    have hK_I : (2 * ((n - 1 : ℕ) : ℝ) / (1 - ‖x‖ ^ 2)) * I =
        Kstar * I ^ (1 / p.toReal) := by
      have hexp : I ^ (1 / q) * I ^ (1 / p.toReal) = I := by
        rw [← Real.rpow_add hI_pos, one_div, one_div, hpq.symm.inv_add_inv_eq_one, Real.rpow_one]
      have hK_eq : Kstar = (2 * ((n - 1 : ℕ) : ℝ) / (1 - ‖x‖ ^ 2)) * I ^ (1 / q) := by
        rw [hI_eq, Real.mul_rpow (Real.rpow_nonneg hx1.le _) (khavinsonIntegral_nonneg n p x l),
          ← mul_assoc, prefactor_mul_rpow_eq_directional_scale hn hp hx]
      rw [hK_eq, mul_assoc, hexp]
    have hle := hC φ_ext hφ_mem
    rw [hval, hK_I, hnorm_φ,
      abs_of_nonneg (mul_nonneg hKstar_nn (Real.rpow_nonneg hI_pos.le _))] at hle
    exact le_of_mul_le_mul_right hle (Real.rpow_pos_of_pos hI_pos _)

/-- **Lemma 1 (`eq-1.1`, `main.tex` line 358)**: explicit integral representation of the optimal
directional constant $\mathcal{C}_p(x; \ell)$ for $n \ge 2$, $p \in (1, \infty]$,
$x \in \mathbb{B}^n$, and $\ell \in \mathbb{S}^{n-1}$. -/
theorem khavinsonDirectionalConst_eq_integral {n : ℕ} (hn : 2 ≤ n)
    {p : ℝ≥0∞} (hp : 1 < p) {x l : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Metric.ball 0 1) (hl : l ∈ Metric.sphere 0 1) :
    khavinsonDirectionalConst n p x l =
      (2 * ((n : ℝ) - 1) /
        (1 - ‖x‖ ^ 2) ^ (((n : ℝ) * (conjugateExpReal p - 1) + 1) / conjugateExpReal p)) *
      (∫ η : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        ‖(η : EuclideanSpace ℝ (Fin n)) - x‖ ^ (2 * ((n : ℝ) - 1) * (conjugateExpReal p - 1)) *
          |inner ℝ (η : EuclideanSpace ℝ (Fin n)) l| ^ (conjugateExpReal p)
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) ^
        (1 / conjugateExpReal p) := by
  rw [khavinsonDirectionalConst_eq_khavinsonIntegral hn hp hx hl, khavinsonIntegral_def]

/-- Sharp directional gradient inequality for $\mathcal{P}_h[\phi]$ with optimal constant
`khavinsonDirectionalConst n p x l`. -/
theorem abs_inner_gradient_hyperbolicPoissonIntegral_le {n : ℕ} (hn : 2 ≤ n)
    {p : ℝ≥0∞} (hp : 1 < p) {x l : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Metric.ball 0 1) (hl : l ∈ Metric.sphere 0 1)
    {φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hφ : MeasureTheory.MemLp φ p
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)))) :
    |inner ℝ (gradient (Real.hyperbolicPoissonIntegral φ) x) l| ≤
      khavinsonDirectionalConst n p x l *
        (MeasureTheory.eLpNorm φ p
          (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)))).toReal := by
  rw [khavinsonDirectionalConst_eq_khavinsonIntegral hn hp hx hl]
  exact abs_inner_gradient_le_formula hn hp hx hφ

/-- `khavinsonDirectionalConst n p x l` is the least admissible directional bound constant. -/
theorem isLeast_khavinsonDirectionalConst {n : ℕ} (hn : 2 ≤ n)
    {p : ℝ≥0∞} (hp : 1 < p) {x l : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Metric.ball 0 1) (hl : l ∈ Metric.sphere 0 1) :
    IsLeast { C : ℝ | 0 ≤ C ∧
      ∀ φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ,
        MeasureTheory.MemLp φ p
          (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) →
          |inner ℝ (gradient (Real.hyperbolicPoissonIntegral φ) x) l| ≤
            C * (MeasureTheory.eLpNorm φ p
              (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)))).toReal }
      (khavinsonDirectionalConst n p x l) :=
  ⟨⟨khavinsonDirectionalConst_nonneg n p x l,
      fun _ hφ ↦ abs_inner_gradient_hyperbolicPoissonIntegral_le hn hp hx hl hφ⟩,
    fun _ hC ↦ csInf_le ⟨0, fun _ h ↦ h.1⟩ hC⟩

private lemma bddAbove_directional_set {n : ℕ} (hn : 2 ≤ n) {p : ℝ≥0∞} (hp : 1 < p)
    {x : Rn n} (hx : x ∈ Metric.ball 0 1) :
    BddAbove ((fun l : Sn n ↦ khavinsonDirectionalConst n p x (l : Rn n)) '' univ) := by
  let a : ℝ := 2 * ((n : ℝ) - 1) * (conjugateExpReal p - 1)
  let q : ℝ := conjugateExpReal p
  have hq1 : 1 ≤ q := one_le_conjugateExpReal hp
  have ha0 : 0 ≤ a := mul_nonneg (mul_nonneg zero_le_two (by
    have hn' : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn; linarith)) (by linarith)
  refine ⟨khavinsonPrefactor n p x * ((2 : ℝ) ^ a) ^ (1 / q), ?_⟩
  rintro _ ⟨l, -, rfl⟩
  dsimp only
  rw [khavinsonDirectionalConst_eq_khavinsonIntegral hn hp hx l.2]
  refine mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (khavinsonIntegral_nonneg n p x (l : Rn n)) ?_ (by positivity))
    (khavinsonPrefactor_pos hn hx p).le
  have := nontrivial_Rn_of_one_le (by omega : 1 ≤ n)
  let f : Sn n → ℝ := fun η ↦ ‖(η : Rn n) - x‖ ^ a * |inner ℝ (η : Rn n) (l : Rn n)| ^ q
  have hf_cont : Continuous f :=
    (((continuous_subtype_val.sub continuous_const).norm).rpow_const fun _ ↦ Or.inr ha0).mul
      (((continuous_subtype_val.inner continuous_const).abs).rpow_const
        fun _ ↦ Or.inr (by linarith))
  have : CompactSpace (Sn n) := compactSpace_Sn n
  have hf_int : Integrable f (sphereMeas n) :=
    hf_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  rw [khavinsonIntegral_def]
  refine (integral_mono_ae hf_int (integrable_const ((2 : ℝ) ^ a))
    (ae_of_all _ fun η ↦ ?_)).trans_eq (by simp [measureReal_def])
  have hsub : ‖(η : Rn n) - x‖ ≤ 2 := by
    have htri := norm_sub_le (η : Rn n) x
    rw [norm_eq_of_mem_sphere η] at htri
    linarith [mem_ball_zero_iff.mp hx]
  have hin : |inner ℝ (η : Rn n) (l : Rn n)| ≤ 1 :=
    (abs_real_inner_le_norm (η : Rn n) (l : Rn n)).trans_eq
      (by rw [norm_eq_of_mem_sphere η, norm_eq_of_mem_sphere l, mul_one])
  have hin_q : |inner ℝ (η : Rn n) (l : Rn n)| ^ q ≤ 1 :=
    (Real.rpow_le_rpow (abs_nonneg _) hin (by linarith)).trans_eq (Real.one_rpow q)
  exact (mul_le_mul (Real.rpow_le_rpow (norm_nonneg _) hsub ha0) hin_q
    (Real.rpow_nonneg (abs_nonneg _) _) (by positivity)).trans_eq (mul_one _)

private lemma norm_gradient_le_sSup_directional {n : ℕ} (hn : 2 ≤ n) {p : ℝ≥0∞} (hp : 1 < p)
    {x : Rn n} (hx : x ∈ Metric.ball 0 1) {φ : Sn n → ℝ} (hφ : MemLp φ p (sphereMeas n)) :
    ‖gradient (Real.hyperbolicPoissonIntegral φ) x‖ ≤
      sSup ((fun l : Sn n ↦ khavinsonDirectionalConst n p x (l : Rn n)) '' univ) *
        (eLpNorm φ p (sphereMeas n)).toReal := by
  have : NeZero n := ⟨by omega⟩
  let e₀ : Sn n := ⟨EuclideanSpace.single 0 1, by
    rw [mem_sphere_zero_iff_norm]
    exact (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin n)).1 0⟩
  have hbdd := bddAbove_directional_set hn hp hx
  rw [norm_eq_sSup_abs_inner_sphere (by omega) (gradient (Real.hyperbolicPoissonIntegral φ) x)]
  refine csSup_le ⟨|inner ℝ (gradient (Real.hyperbolicPoissonIntegral φ) x) (e₀ : Rn n)|,
    ⟨e₀, mem_univ e₀, rfl⟩⟩ ?_
  rintro _ ⟨l, -, rfl⟩
  refine (abs_inner_gradient_hyperbolicPoissonIntegral_le hn hp hx l.2 hφ).trans ?_
  exact mul_le_mul_of_nonneg_right (le_csSup hbdd ⟨l, mem_univ l, rfl⟩) ENNReal.toReal_nonneg

/-- Section 2 (`main.tex` line 331): $\mathcal{C}_p(x) = \sup_{\ell \in \mathbb{S}^{n-1}}
\mathcal{C}_p(x; \ell)$ for $n \ge 2$, $p \in (1, \infty]$, and $x \in \mathbb{B}^n$. -/
theorem khavinsonConst_eq_sSup_directional {n : ℕ} (hn : 2 ≤ n)
    {p : ℝ≥0∞} (hp : 1 < p) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.ball 0 1) :
    khavinsonConst n p x =
      sSup ((fun l : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        khavinsonDirectionalConst n p x l) '' Set.univ) := by
  have : NeZero n := ⟨by omega⟩
  let e₀ : Sn n := ⟨EuclideanSpace.single 0 1, by
    rw [mem_sphere_zero_iff_norm]
    exact (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin n)).1 0⟩
  let Sdir := (fun l : Sn n ↦ khavinsonDirectionalConst n p x (l : Rn n)) '' univ
  let Csup : ℝ := sSup Sdir
  have hbdd : BddAbove Sdir := bddAbove_directional_set hn hp hx
  have hCsup_nn : 0 ≤ Csup :=
    (khavinsonDirectionalConst_nonneg n p x (e₀ : Rn n)).trans
      (le_csSup hbdd ⟨e₀, mem_univ e₀, rfl⟩)
  let Sadm : Set ℝ := { C : ℝ | 0 ≤ C ∧
    ∀ φ : Sn n → ℝ, MemLp φ p (sphereMeas n) →
      ‖gradient (Real.hyperbolicPoissonIntegral φ) x‖ ≤ C * (eLpNorm φ p (sphereMeas n)).toReal }
  have hCsup_mem : Csup ∈ Sadm :=
    ⟨hCsup_nn, fun _ hφ ↦ norm_gradient_le_sSup_directional hn hp hx hφ⟩
  change sInf Sadm = Csup
  refine le_antisymm (csInf_le ⟨0, fun _ hC ↦ hC.1⟩ hCsup_mem)
    (le_csInf ⟨Csup, hCsup_mem⟩ fun C ⟨hC0, hC⟩ ↦ ?_)
  refine csSup_le ⟨khavinsonDirectionalConst n p x (e₀ : Rn n), ⟨e₀, mem_univ e₀, rfl⟩⟩ ?_
  rintro _ ⟨l, -, rfl⟩
  refine csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨hC0, fun φ hφ ↦ ?_⟩
  exact ((abs_real_inner_le_norm _ (l : Rn n)).trans_eq
    (by rw [norm_eq_of_mem_sphere l, mul_one])).trans (hC φ hφ)

/-- Sharp gradient norm inequality for $\mathcal{P}_h[\phi]$ with optimal constant
`khavinsonConst n p x`. -/
theorem norm_gradient_hyperbolicPoissonIntegral_le {n : ℕ} (hn : 2 ≤ n)
    {p : ℝ≥0∞} (hp : 1 < p) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.ball 0 1)
    {φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hφ : MeasureTheory.MemLp φ p
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)))) :
    ‖gradient (Real.hyperbolicPoissonIntegral φ) x‖ ≤
      khavinsonConst n p x *
        (MeasureTheory.eLpNorm φ p
          (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)))).toReal := by
  rw [khavinsonConst_eq_sSup_directional hn hp hx]
  exact norm_gradient_le_sSup_directional hn hp hx hφ

/-- `khavinsonConst n p x` is the least admissible gradient norm bound constant. -/
theorem isLeast_khavinsonConst {n : ℕ} (hn : 2 ≤ n)
    {p : ℝ≥0∞} (hp : 1 < p) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.ball 0 1) :
    IsLeast { C : ℝ | 0 ≤ C ∧
      ∀ φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ,
        MeasureTheory.MemLp φ p
          (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) →
          ‖gradient (Real.hyperbolicPoissonIntegral φ) x‖ ≤
            C * (MeasureTheory.eLpNorm φ p
              (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)))).toReal }
      (khavinsonConst n p x) :=
  ⟨⟨khavinsonConst_nonneg n p x,
      fun _ hφ ↦ norm_gradient_hyperbolicPoissonIntegral_le hn hp hx hφ⟩,
    fun _ hC ↦ csInf_le ⟨0, fun _ h ↦ h.1⟩ hC⟩

/-! ### Part 3: Lemma 2 (`lem-2.2`, `main.tex` lines 364–370) — Orthogonal Invariance -/

/-- **Lemma 2 (`lem-2.2`, `main.tex` line 368)**: orthogonal invariance of the directional
Khavinson constant $\mathcal{C}_p(A x; A \ell) = \mathcal{C}_p(x; \ell)$. -/
theorem khavinsonDirectionalConst_linearIsometryEquiv {n : ℕ} (hn : 2 ≤ n)
    {p : ℝ≥0∞} (hp : 1 < p) {x l : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Metric.ball 0 1) (hl : l ∈ Metric.sphere 0 1)
    (A : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    khavinsonDirectionalConst n p (A x) (A l) = khavinsonDirectionalConst n p x l := by
  have hAx : A x ∈ Metric.ball 0 1 := by
    rw [mem_ball_zero_iff, A.norm_map]; exact mem_ball_zero_iff.mp hx
  have hAl : A l ∈ Metric.sphere 0 1 := by
    rw [mem_sphere_zero_iff_norm, A.norm_map]; exact mem_sphere_zero_iff_norm.mp hl
  rw [khavinsonDirectionalConst_eq_khavinsonIntegral hn hp hAx hAl,
    khavinsonDirectionalConst_eq_khavinsonIntegral hn hp hx hl,
    A.norm_map, khavinsonIntegral_linearIsometryEquiv p A x l]

/-- Orthogonal invariance of the full Khavinson constant
$\mathcal{C}_p(A x) = \mathcal{C}_p(x)$. -/
theorem khavinsonConst_linearIsometryEquiv {n : ℕ} (hn : 2 ≤ n)
    {p : ℝ≥0∞} (hp : 1 < p) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.ball 0 1)
    (A : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    khavinsonConst n p (A x) = khavinsonConst n p x := by
  have hAx : A x ∈ Metric.ball 0 1 := by
    rw [mem_ball_zero_iff, A.norm_map]; exact mem_ball_zero_iff.mp hx
  rw [khavinsonConst_eq_sSup_directional hn hp hAx, khavinsonConst_eq_sSup_directional hn hp hx]
  congr 1
  ext r
  simp only [mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨l, rfl⟩
    let l' : Sn n := ⟨A.symm l, by simp [A.symm.norm_map]⟩
    refine ⟨l', ?_⟩
    rw [← khavinsonDirectionalConst_linearIsometryEquiv hn hp hx l'.2 A]
    simp [l']
  · rintro ⟨l, rfl⟩
    let l' : Sn n := ⟨A l, by simp [A.norm_map]⟩
    refine ⟨l', ?_⟩
    exact khavinsonDirectionalConst_linearIsometryEquiv hn hp hx l.2 A

/-! ### Part 4: Theorem 1 & Conjecture 1 (`main.tex` lines 333–342, 385–401) -/

private lemma directional_le_iff_integral_le {n : ℕ} (hn : 2 ≤ n) {p : ℝ≥0∞} (hp : 1 < p)
    {x l₁ l₂ : Rn n} (hx : x ∈ Metric.ball 0 1)
    (hl₁ : l₁ ∈ Metric.sphere 0 1) (hl₂ : l₂ ∈ Metric.sphere 0 1) :
    khavinsonDirectionalConst n p x l₁ ≤ khavinsonDirectionalConst n p x l₂ ↔
      khavinsonIntegral n p x l₁ ≤ khavinsonIntegral n p x l₂ := by
  have hpre : 0 < khavinsonPrefactor n p x := khavinsonPrefactor_pos hn hx p
  have hq : 0 < 1 / conjugateExpReal p := one_div_pos.mpr (conjugateExpReal_pos hp)
  rw [khavinsonDirectionalConst_eq_khavinsonIntegral hn hp hx hl₁,
    khavinsonDirectionalConst_eq_khavinsonIntegral hn hp hx hl₂]
  change khavinsonPrefactor n p x * (khavinsonIntegral n p x l₁) ^ (1 / conjugateExpReal p) ≤
      khavinsonPrefactor n p x * (khavinsonIntegral n p x l₂) ^ (1 / conjugateExpReal p) ↔ _
  rw [mul_le_mul_iff_right₀ hpre,
    Real.rpow_le_rpow_iff (khavinsonIntegral_nonneg n p x l₁)
      (khavinsonIntegral_nonneg n p x l₂) hq]

private lemma directional_lt_iff_integral_lt {n : ℕ} (hn : 2 ≤ n) {p : ℝ≥0∞} (hp : 1 < p)
    {x l₁ l₂ : Rn n} (hx : x ∈ Metric.ball 0 1)
    (hl₁ : l₁ ∈ Metric.sphere 0 1) (hl₂ : l₂ ∈ Metric.sphere 0 1) :
    khavinsonDirectionalConst n p x l₁ < khavinsonDirectionalConst n p x l₂ ↔
      khavinsonIntegral n p x l₁ < khavinsonIntegral n p x l₂ := by
  have hpre : 0 < khavinsonPrefactor n p x := khavinsonPrefactor_pos hn hx p
  have hq : 0 < 1 / conjugateExpReal p := one_div_pos.mpr (conjugateExpReal_pos hp)
  rw [khavinsonDirectionalConst_eq_khavinsonIntegral hn hp hx hl₁,
    khavinsonDirectionalConst_eq_khavinsonIntegral hn hp hx hl₂]
  change khavinsonPrefactor n p x * (khavinsonIntegral n p x l₁) ^ (1 / conjugateExpReal p) <
      khavinsonPrefactor n p x * (khavinsonIntegral n p x l₂) ^ (1 / conjugateExpReal p) ↔ _
  rw [mul_lt_mul_iff_right₀ hpre,
    Real.rpow_lt_rpow_iff (khavinsonIntegral_nonneg n p x l₁)
      (khavinsonIntegral_nonneg n p x l₂) hq]

/-- **Lemma 4(2) maximum (`main.tex` line 484)**: for $0 < B < A$, $a \in (0, 1)$, and $b > 0$,
$\gamma \mapsto \mathcal{I}_{a,b}(\gamma)$ attains its maximum on $[0, \pi / 2]$ at
$\gamma = \pi / 2$. -/
theorem isGreatest_periodicKernelIntegral_Icc_of_lt_one {A B a b : ℝ}
    (hB : 0 < B) (hBA : B < A) (ha0 : 0 < a) (ha1 : a < 1) (hb : 0 < b) :
    IsGreatest (periodicKernelIntegral A B a b '' Icc 0 (Real.pi / 2))
      (periodicKernelIntegral A B a b (Real.pi / 2)) := by
  refine ⟨⟨Real.pi / 2, ⟨by positivity, le_rfl⟩, rfl⟩, ?_⟩
  rintro _ ⟨γ, -, rfl⟩
  exact periodicKernelIntegral_le_pi_div_two hB.le hBA ha0.le ha1.le hb γ

/-- **Lemma 4(3) maximum (`main.tex` line 485)**: for $0 < B < A$, $a > 1$, and $b > 0$,
$\gamma \mapsto \mathcal{I}_{a,b}(\gamma)$ attains its maximum on $[0, \pi / 2]$ at $\gamma = 0$. -/
theorem isGreatest_periodicKernelIntegral_Icc_of_one_lt {A B a b : ℝ}
    (hB : 0 < B) (hBA : B < A) (ha1 : 1 < a) (hb : 0 < b) :
    IsGreatest (periodicKernelIntegral A B a b '' Icc 0 (Real.pi / 2))
      (periodicKernelIntegral A B a b 0) := by
  refine ⟨⟨0, ⟨le_rfl, by positivity⟩, rfl⟩, ?_⟩
  rintro _ ⟨γ, -, rfl⟩
  exact periodicKernelIntegral_le_zero hB.le hBA ha1.le hb γ

/-- **Corollary 2.2(2) on $[0, \pi / 2]$ (`main.tex` line 536)**: for $n \ge 3$, $1 < p < n$, and
$x \in \mathbb{B}^n \setminus \{0\}$, $\gamma \mapsto \mathcal{K}_p(\|x\| e_0; \ell_\gamma)$
attains its maximum on $[0, \pi / 2]$ at $\gamma = 0$, equal to $\mathcal{K}_p(x; n_x)$. -/
theorem isGreatest_khavinsonIntegral_axis_Icc_of_lt {n : ℕ} (hn : 3 ≤ n) {p : ℝ≥0∞}
    (hp1 : 1 < p) (hpn : p < (n : ℝ≥0∞)) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Metric.ball 0 1) (hx0 : x ≠ 0) :
    IsGreatest
      ((fun γ ↦ khavinsonIntegral n p (‖x‖ • EuclideanSpace.single ⟨0, by omega⟩ 1)
        (planarAngleDir (by omega) γ)) '' Icc 0 (Real.pi / 2))
      (khavinsonIntegral n p x (radialUnitVec x)) := by
  rw [khavinsonIntegral_radial_eq_axis_zero (by omega) p hx0]
  refine ⟨⟨0, ⟨le_rfl, by positivity⟩, rfl⟩, ?_⟩
  rintro _ ⟨γ, hγ, rfl⟩
  exact (strictAntiOn_khavinsonIntegral_axis hn hp1 hpn hx hx0).antitoneOn
    ⟨le_rfl, by positivity⟩ hγ hγ.1

/-- **Corollary 2.2(3) on $[0, \pi / 2]$ (`main.tex` line 537)**: for $n \ge 3$, $n < p < \infty$,
$x \in \mathbb{B}^n \setminus \{0\}$, and tangential $t \perp x$,
$\gamma \mapsto \mathcal{K}_p(\|x\| e_0; \ell_\gamma)$ attains its maximum on $[0, \pi / 2]$ at
$\gamma = \pi / 2$, equal to $\mathcal{K}_p(x; t)$. -/
theorem isGreatest_khavinsonIntegral_axis_Icc_of_gt {n : ℕ} (hn : 3 ≤ n) {p : ℝ≥0∞}
    (hnp : (n : ℝ≥0∞) < p) (hp_top : p < ⊤) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Metric.ball 0 1) (hx0 : x ≠ 0)
    {t : EuclideanSpace ℝ (Fin n)} (ht : t ∈ Metric.sphere 0 1) (horth : inner ℝ t x = 0) :
    IsGreatest
      ((fun γ ↦ khavinsonIntegral n p (‖x‖ • EuclideanSpace.single ⟨0, by omega⟩ 1)
        (planarAngleDir (by omega) γ)) '' Icc 0 (Real.pi / 2))
      (khavinsonIntegral n p x t) := by
  rw [khavinsonIntegral_tangential_eq_axis_pi_div_two (by omega) p x ht horth]
  refine ⟨⟨Real.pi / 2, ⟨by positivity, le_rfl⟩, rfl⟩, ?_⟩
  rintro _ ⟨γ, hγ, rfl⟩
  exact (strictMonoOn_khavinsonIntegral_axis hn hnp hp_top hx hx0).monotoneOn
    hγ ⟨by positivity, le_rfl⟩ hγ.2

/-- **Theorem 1 (maximum for $1 < p < n$, `main.tex` line 389)**: $\mathcal{C}_p(x; \cdot)$
attains its maximum on $\mathbb{S}^{n-1}$ at the radial unit vector $n_x = x / \|x\|$. -/
theorem khavinson_theorem_max_of_lt {n : ℕ} (hn : 3 ≤ n) {p : ℝ≥0∞}
    (hp1 : 1 < p) (hpn : p < (n : ℝ≥0∞)) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Metric.ball 0 1) (hx0 : x ≠ 0) :
    IsGreatest
      ((fun l : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        khavinsonDirectionalConst n p x l) '' Set.univ)
      (khavinsonDirectionalConst n p x (radialUnitVec x)) := by
  refine ⟨⟨⟨radialUnitVec x, radialUnitVec_mem_sphere hx0⟩, mem_univ _, rfl⟩, ?_⟩
  rintro _ ⟨l, -, rfl⟩
  rw [directional_le_iff_integral_le (by omega) hp1 hx l.2 (radialUnitVec_mem_sphere hx0)]
  exact khavinsonIntegral_le_radial_of_lt hn hp1 hpn hx hx0 l.2

/-- **Theorem 1 (minimum for $1 < p < n$, `main.tex` line 396)**: $\mathcal{C}_p(x; \cdot)$
attains its minimum on $\mathbb{S}^{n-1}$ at any tangential unit vector $t \perp x$. -/
theorem khavinson_theorem_min_of_lt {n : ℕ} (hn : 3 ≤ n) {p : ℝ≥0∞}
    (hp1 : 1 < p) (hpn : p < (n : ℝ≥0∞)) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Metric.ball 0 1) {t : EuclideanSpace ℝ (Fin n)}
    (ht : t ∈ Metric.sphere 0 1) (horth : inner ℝ t x = 0) :
    IsLeast
      ((fun l : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        khavinsonDirectionalConst n p x l) '' Set.univ)
      (khavinsonDirectionalConst n p x t) := by
  refine ⟨⟨⟨t, ht⟩, mem_univ _, rfl⟩, ?_⟩
  rintro _ ⟨l, -, rfl⟩
  rw [directional_le_iff_integral_le (by omega) hp1 hx ht l.2]
  exact khavinsonIntegral_tangential_le_of_lt hn hp1 hpn hx ht horth l.2

/-- **Conjecture 1 ($1 < p < n$, `main.tex` line 336)**: $\mathcal{C}_p(x) =
\mathcal{C}_p(x; n_x)$ for $n \ge 3$, $1 < p < n$, and $x \in \mathbb{B}^n \setminus \{0\}$. -/
theorem khavinsonConst_eq_radial_of_lt {n : ℕ} (hn : 3 ≤ n) {p : ℝ≥0∞}
    (hp1 : 1 < p) (hpn : p < (n : ℝ≥0∞)) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Metric.ball 0 1) (hx0 : x ≠ 0) :
    khavinsonConst n p x = khavinsonDirectionalConst n p x (radialUnitVec x) := by
  rw [khavinsonConst_eq_sSup_directional (by omega) hp1 hx]
  exact (khavinson_theorem_max_of_lt hn hp1 hpn hx hx0).csSup_eq

/-- **Theorem 1 (maximum for $p > n$, `main.tex` line 390)**: for $n \ge 3$ and $n < p \le \infty$,
$\mathcal{C}_p(x; \cdot)$ attains its maximum on $\mathbb{S}^{n-1}$ at any tangential unit vector
$t \perp x$. -/
theorem khavinson_theorem_max_of_gt {n : ℕ} (hn : 3 ≤ n) {p : ℝ≥0∞}
    (hnp : (n : ℝ≥0∞) < p) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.ball 0 1)
    {t : EuclideanSpace ℝ (Fin n)} (ht : t ∈ Metric.sphere 0 1) (horth : inner ℝ t x = 0) :
    IsGreatest
      ((fun l : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        khavinsonDirectionalConst n p x l) '' Set.univ)
      (khavinsonDirectionalConst n p x t) := by
  have hp1 : 1 < p := lt_trans (by exact_mod_cast (by omega : 1 < n)) hnp
  refine ⟨⟨⟨t, ht⟩, mem_univ _, rfl⟩, ?_⟩
  rintro _ ⟨l, -, rfl⟩
  rw [directional_le_iff_integral_le (by omega) hp1 hx l.2 ht]
  exact khavinsonIntegral_le_tangential_of_gt hn hnp hx ht horth l.2

/-- **Theorem 1 (minimum for $p > n$, `main.tex` line 397)**: for $n \ge 3$ and $n < p \le \infty$,
$\mathcal{C}_p(x; \cdot)$ attains its minimum on $\mathbb{S}^{n-1}$ at the radial unit vector
$n_x = x / \|x\|$. -/
theorem khavinson_theorem_min_of_gt {n : ℕ} (hn : 3 ≤ n) {p : ℝ≥0∞}
    (hnp : (n : ℝ≥0∞) < p) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.ball 0 1)
    (hx0 : x ≠ 0) :
    IsLeast
      ((fun l : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        khavinsonDirectionalConst n p x l) '' Set.univ)
      (khavinsonDirectionalConst n p x (radialUnitVec x)) := by
  have hp1 : 1 < p := lt_trans (by exact_mod_cast (by omega : 1 < n)) hnp
  refine ⟨⟨⟨radialUnitVec x, radialUnitVec_mem_sphere hx0⟩, mem_univ _, rfl⟩, ?_⟩
  rintro _ ⟨l, -, rfl⟩
  rw [directional_le_iff_integral_le (by omega) hp1 hx (radialUnitVec_mem_sphere hx0) l.2]
  exact khavinsonIntegral_radial_le_of_gt hn hnp hx hx0 l.2

/-- **Conjecture 1 ($p > n$, `main.tex` line 337)**: $\mathcal{C}_p(x) = \mathcal{C}_p(x; t)$ for
$n \ge 3$, $n < p \le \infty$, $x \in \mathbb{B}^n$, and any tangential unit vector $t \perp x$. -/
theorem khavinsonConst_eq_tangential_of_gt {n : ℕ} (hn : 3 ≤ n) {p : ℝ≥0∞}
    (hnp : (n : ℝ≥0∞) < p) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.ball 0 1)
    {t : EuclideanSpace ℝ (Fin n)} (ht : t ∈ Metric.sphere 0 1) (horth : inner ℝ t x = 0) :
    khavinsonConst n p x = khavinsonDirectionalConst n p x t := by
  have hp1 : 1 < p := lt_trans (by exact_mod_cast (by omega : 1 < n)) hnp
  rw [khavinsonConst_eq_sSup_directional (by omega) hp1 hx]
  exact (khavinson_theorem_max_of_gt hn hnp hx ht horth).csSup_eq

/-- **Theorem 1 (constancy for $p \in \{n, \infty\}$, `main.tex` line 400)**: for $n \ge 3$,
$x \in \mathbb{B}^n$, and $p = n$ or $p = \infty$, $\ell \mapsto \mathcal{C}_p(x; \ell)$ is
constant on $\mathbb{S}^{n-1}$. -/
theorem khavinson_theorem_const_of_eq_or_top {n : ℕ} (hn : 3 ≤ n) {p : ℝ≥0∞}
    (hp : p = (n : ℝ≥0∞) ∨ p = ⊤) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.ball 0 1)
    {l₁ l₂ : EuclideanSpace ℝ (Fin n)} (hl₁ : l₁ ∈ Metric.sphere 0 1)
    (hl₂ : l₂ ∈ Metric.sphere 0 1) :
    khavinsonDirectionalConst n p x l₁ = khavinsonDirectionalConst n p x l₂ := by
  have hp1 : 1 < p := by
    rcases hp with rfl | rfl
    · exact_mod_cast (by omega : 1 < n)
    · exact ENNReal.one_lt_top
  rw [khavinsonDirectionalConst_eq_khavinsonIntegral (by omega) hp1 hx hl₁,
    khavinsonDirectionalConst_eq_khavinsonIntegral (by omega) hp1 hx hl₂,
    khavinsonIntegral_const_of_eq_or_top hn hp x hl₁ hl₂]

/-- For $n \ge 3$, $x \in \mathbb{B}^n$, $p \in \{n, \infty\}$, and any $\ell \in \mathbb{S}^{n-1}$,
$\mathcal{C}_p(x) = \mathcal{C}_p(x; \ell)$. -/
theorem khavinsonConst_eq_of_eq_or_top {n : ℕ} (hn : 3 ≤ n) {p : ℝ≥0∞}
    (hp : p = (n : ℝ≥0∞) ∨ p = ⊤) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.ball 0 1)
    {l : EuclideanSpace ℝ (Fin n)} (hl : l ∈ Metric.sphere 0 1) :
    khavinsonConst n p x = khavinsonDirectionalConst n p x l := by
  have hp1 : 1 < p := by
    rcases hp with rfl | rfl
    · exact_mod_cast (by omega : 1 < n)
    · exact ENNReal.one_lt_top
  rw [khavinsonConst_eq_sSup_directional (by omega) hp1 hx]
  have hS : (fun l' : Sn n ↦ khavinsonDirectionalConst n p x (l' : Rn n)) '' univ =
      {khavinsonDirectionalConst n p x l} := by
    ext r; simp only [mem_image, mem_univ, true_and, mem_singleton_iff]
    exact ⟨fun ⟨l', hl'⟩ ↦ hl'.symm.trans (khavinson_theorem_const_of_eq_or_top hn hp hx l'.2 hl),
      fun hr ↦ ⟨⟨l, hl⟩, hr.symm⟩⟩
  rw [hS, csSup_singleton]

/-- **Main Theorem 1 (`main.tex` lines 385–401)**: complete characterization of the directional
extrema and constancy of $\ell \mapsto \mathcal{C}_p(x; \ell)$ on $\mathbb{S}^{n-1}$ for
$n \ge 3$, $p \in (1, \infty]$, $x \in \mathbb{B}^n \setminus \{0\}$, and tangential $t \perp x$. -/
theorem khavinson_theorem {n : ℕ} (hn : 3 ≤ n) {p : ℝ≥0∞} (hp : 1 < p)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.ball 0 1) (hx0 : x ≠ 0)
    {t : EuclideanSpace ℝ (Fin n)} (ht : t ∈ Metric.sphere 0 1) (horth : inner ℝ t x = 0) :
    (p < (n : ℝ≥0∞) →
      IsGreatest
        ((fun l : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
          khavinsonDirectionalConst n p x l) '' Set.univ)
        (khavinsonDirectionalConst n p x (radialUnitVec x)) ∧
      IsLeast
        ((fun l : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
          khavinsonDirectionalConst n p x l) '' Set.univ)
        (khavinsonDirectionalConst n p x t)) ∧
    ((n : ℝ≥0∞) < p →
      IsGreatest
        ((fun l : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
          khavinsonDirectionalConst n p x l) '' Set.univ)
        (khavinsonDirectionalConst n p x t) ∧
      IsLeast
        ((fun l : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
          khavinsonDirectionalConst n p x l) '' Set.univ)
        (khavinsonDirectionalConst n p x (radialUnitVec x))) ∧
    ((p = (n : ℝ≥0∞) ∨ p = ⊤) →
      ∀ l₁ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        ∀ l₂ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          khavinsonDirectionalConst n p x l₁ = khavinsonDirectionalConst n p x l₂) :=
  ⟨fun hpn ↦ ⟨khavinson_theorem_max_of_lt hn hp hpn hx hx0,
      khavinson_theorem_min_of_lt hn hp hpn hx ht horth⟩,
    fun hnp ↦ ⟨khavinson_theorem_max_of_gt hn hnp hx ht horth,
      khavinson_theorem_min_of_gt hn hnp hx hx0⟩,
    fun heq _ hl₁ _ hl₂ ↦ khavinson_theorem_const_of_eq_or_top hn heq hx hl₁ hl₂⟩

/-- **Resolution of Conjecture 1 (`main.tex` lines 333–342)**: for $n \ge 3$, $p \in (1, \infty]$,
$x \in \mathbb{B}^n \setminus \{0\}$, and tangential $t \perp x$, $\mathcal{C}_p(x)$ equals
$\mathcal{C}_p(x; n_x)$ when $1 < p < n$, equals $\mathcal{C}_p(x; t)$ when $p > n$, and
$\mathcal{C}_p(x; \ell)$ is independent of $\ell \in \mathbb{S}^{n-1}$ when $p \in \{n, \infty\}$.
-/
theorem khavinson_conjecture {n : ℕ} (hn : 3 ≤ n) {p : ℝ≥0∞} (hp : 1 < p)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.ball 0 1) (hx0 : x ≠ 0)
    {t : EuclideanSpace ℝ (Fin n)} (ht : t ∈ Metric.sphere 0 1) (horth : inner ℝ t x = 0) :
    (p < (n : ℝ≥0∞) → khavinsonConst n p x = khavinsonDirectionalConst n p x (radialUnitVec x)) ∧
    ((n : ℝ≥0∞) < p → khavinsonConst n p x = khavinsonDirectionalConst n p x t) ∧
    ((p = (n : ℝ≥0∞) ∨ p = ⊤) →
      ∀ l₁ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        ∀ l₂ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          khavinsonDirectionalConst n p x l₁ = khavinsonDirectionalConst n p x l₂) :=
  ⟨fun hpn ↦ khavinsonConst_eq_radial_of_lt hn hp hpn hx hx0,
    fun hnp ↦ khavinsonConst_eq_tangential_of_gt hn hnp hx ht horth,
    fun heq _ hl₁ _ hl₂ ↦ khavinson_theorem_const_of_eq_or_top hn heq hx hl₁ hl₂⟩

/-! ### Part 5: Section 3 Explicit $\mathcal{C}_p(x)$ Formulas, Erratum #1 & Non-Vacuity Witness -/

/-- Subsection 3.1 (equation line 563): ball-volume formula for $\mathcal{C}_\infty(x; \ell)$. -/
theorem khavinsonDirectionalConst_top_eq_vol {n : ℕ} (hn : 2 ≤ n)
    {x l : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.ball 0 1) (hl : l ∈ Metric.sphere 0 1) :
    khavinsonDirectionalConst n ⊤ x l =
      (4 * ((n : ℝ) - 1) / (n : ℝ)) *
        (MeasureTheory.volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) 1) /
          MeasureTheory.volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)) *
        (1 / (1 - ‖x‖ ^ 2)) := by
  rw [khavinsonDirectionalConst_eq_khavinsonIntegral hn ENNReal.one_lt_top hx hl,
    conjugateExpReal_top, khavinsonIntegral_top_eq_vol hn x hl]
  norm_num only [sub_self, mul_zero, zero_add, div_one, Real.rpow_one]
  ring

/-- Subsection 3.1 repaired (equation line 564): Gamma-function formula for
$\mathcal{C}_\infty(x; \ell)$ with $\Gamma((n + 1) / 2)$ in the denominator. -/
theorem khavinsonDirectionalConst_top_eq_gamma {n : ℕ} (hn : 2 ≤ n)
    {x l : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.ball 0 1) (hl : l ∈ Metric.sphere 0 1) :
    khavinsonDirectionalConst n ⊤ x l =
      (2 * ((n : ℝ) - 1) * Real.Gamma ((n : ℝ) / 2) /
        (Real.sqrt Real.pi * Real.Gamma (((n : ℝ) + 1) / 2))) *
      (1 / (1 - ‖x‖ ^ 2)) := by
  rw [khavinsonDirectionalConst_eq_khavinsonIntegral hn ENNReal.one_lt_top hx hl,
    conjugateExpReal_top, khavinsonIntegral_top_eq_gamma hn x hl]
  norm_num only [sub_self, mul_zero, zero_add, div_one, Real.rpow_one]
  ring

/-- Subsection 3.1 repaired: explicit Gamma-function formula for the optimal $L^\infty$ gradient
constant $\mathcal{C}_\infty(x)$ for $n \ge 2$ and $x \in \mathbb{B}^n$. -/
theorem khavinsonConst_top_eq_gamma {n : ℕ} (hn : 2 ≤ n)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.ball 0 1) :
    khavinsonConst n ⊤ x =
      (2 * ((n : ℝ) - 1) * Real.Gamma ((n : ℝ) / 2) /
        (Real.sqrt Real.pi * Real.Gamma (((n : ℝ) + 1) / 2))) *
      (1 / (1 - ‖x‖ ^ 2)) := by
  have : NeZero n := ⟨by omega⟩
  let e₀ : Sn n := ⟨EuclideanSpace.single 0 1, by
    rw [mem_sphere_zero_iff_norm]
    exact (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin n)).1 0⟩
  rw [khavinsonConst_eq_sSup_directional hn ENNReal.one_lt_top hx]
  have hS : (fun l : Sn n ↦ khavinsonDirectionalConst n ⊤ x (l : Rn n)) '' univ =
      {(2 * ((n : ℝ) - 1) * Real.Gamma ((n : ℝ) / 2) /
        (Real.sqrt Real.pi * Real.Gamma (((n : ℝ) + 1) / 2))) *
        (1 / (1 - ‖x‖ ^ 2))} := by
    ext r; simp only [mem_image, mem_univ, true_and, mem_singleton_iff]
    exact ⟨fun ⟨l, hl⟩ ↦ hl.symm.trans (khavinsonDirectionalConst_top_eq_gamma hn hx l.2),
      fun hr ↦ ⟨e₀, (khavinsonDirectionalConst_top_eq_gamma hn hx e₀.2).trans hr.symm⟩⟩
  rw [hS, csSup_singleton]

/-- Subsection 3.1 repaired (equation `(3.4.)`, line 570): sharp pointwise gradient bound for
$\mathcal{P}_h[\phi]$ with $\phi \in L^\infty(\mathbb{S}^{n-1}, \sigma)$. -/
theorem norm_gradient_hyperbolicPoissonIntegral_le_top {n : ℕ} (hn : 2 ≤ n)
    {φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hφ : MeasureTheory.MemLp φ ⊤
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.ball 0 1) :
    ‖gradient (Real.hyperbolicPoissonIntegral φ) x‖ ≤
      (2 * ((n : ℝ) - 1) * Real.Gamma ((n : ℝ) / 2) /
        (Real.sqrt Real.pi * Real.Gamma (((n : ℝ) + 1) / 2))) *
      (1 / (1 - ‖x‖ ^ 2)) *
      (MeasureTheory.eLpNorm φ ⊤
        (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)))).toReal := by
  rw [← khavinsonConst_top_eq_gamma hn hx]
  exact norm_gradient_hyperbolicPoissonIntegral_le hn ENNReal.one_lt_top hx hφ

/-- Subsection 3.1 (equation `(3.5.)`, line 575, Burgeth–Khalfallah origin bound): if
$\phi \in L^1(\mathbb{S}^{n-1}, \sigma)$ satisfies $|\phi(\zeta)| \le 1$ $\sigma$-a.e., then
$$\|\nabla \mathcal{P}_h[\phi](0)\| \le
  \frac{4(n - 1)}{n} \frac{V(\mathbb{B}^{n-1})}{V(\mathbb{B}^n)}.$$ -/
theorem norm_gradient_hyperbolicPoissonIntegral_zero_le_burgeth {n : ℕ} (hn : 2 ≤ n)
    {φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hφ_int : Integrable φ
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))))
    (hφ_le : ∀ᵐ ζ ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)),
      |φ ζ| ≤ 1) :
    ‖gradient (Real.hyperbolicPoissonIntegral φ) 0‖ ≤
      (4 * ((n : ℝ) - 1) / (n : ℝ)) *
        (MeasureTheory.volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) 1) /
          MeasureTheory.volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)) := by
  let σ := sphereMeas n
  have hmem : MemLp φ ⊤ σ :=
    memLp_top_of_bound hφ_int.aestronglyMeasurable 1
      (hφ_le.mono fun _ hζ ↦ by rwa [Real.norm_eq_abs])
  have heLp : (eLpNorm φ ⊤ σ).toReal ≤ 1 := by
    have h1 : eLpNorm φ ⊤ σ ≤ 1 := by
      rw [eLpNorm_exponent_top hφ_int.aestronglyMeasurable]
      simpa [Real.norm_eq_abs] using eLpNormEssSup_le_of_ae_bound (μ := σ) (C := 1)
        (hφ_le.mono fun _ hζ ↦ by rwa [Real.norm_eq_abs])
    exact (ENNReal.toReal_mono ENNReal.one_ne_top h1).trans_eq ENNReal.toReal_one
  have : NeZero n := ⟨by omega⟩
  let e₀ : Rn n := EuclideanSpace.single 0 1
  have he₀ : e₀ ∈ Metric.sphere (0 : Rn n) 1 := by
    rw [mem_sphere_zero_iff_norm]
    exact (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin n)).1 0
  have hle := norm_gradient_hyperbolicPoissonIntegral_le hn ENNReal.one_lt_top
    (mem_ball_self zero_lt_one) hmem
  have hconst : khavinsonConst n ⊤ (0 : Rn n) =
      (4 * ((n : ℝ) - 1) / (n : ℝ)) *
        (volume.real (Metric.ball (0 : Rn (n - 1)) 1) /
          volume.real (Metric.ball (0 : Rn n) 1)) := by
    rw [khavinsonConst_eq_sSup_directional hn ENNReal.one_lt_top (mem_ball_self zero_lt_one)]
    have hS : (fun l : Sn n ↦ khavinsonDirectionalConst n ⊤ 0 (l : Rn n)) '' univ =
        {(4 * ((n : ℝ) - 1) / (n : ℝ)) *
          (volume.real (Metric.ball (0 : Rn (n - 1)) 1) /
            volume.real (Metric.ball (0 : Rn n) 1))} := by
      ext r; simp only [mem_image, mem_univ, true_and, mem_singleton_iff]
      have h0 : ∀ l : Sn n, khavinsonDirectionalConst n ⊤ 0 (l : Rn n) =
          (4 * ((n : ℝ) - 1) / (n : ℝ)) *
            (volume.real (Metric.ball (0 : Rn (n - 1)) 1) /
              volume.real (Metric.ball (0 : Rn n) 1)) := fun l ↦ by
        simpa using khavinsonDirectionalConst_top_eq_vol hn (mem_ball_self zero_lt_one) l.2
      exact ⟨fun ⟨l, hl⟩ ↦ hl.symm.trans (h0 l), fun hr ↦ ⟨⟨e₀, he₀⟩, (h0 ⟨e₀, he₀⟩).trans hr.symm⟩⟩
    rw [hS, csSup_singleton]
  have hnn : 0 ≤ khavinsonConst n ⊤ (0 : Rn n) := khavinsonConst_nonneg n ⊤ 0
  refine hle.trans ((mul_le_mul_of_nonneg_left heLp hnn).trans_eq ?_)
  rw [mul_one, hconst]

/-- Subsection 3.1 (`main.tex` line 578): exact norm identity
$\|\nabla u(x)\| = \|\nabla(u \circ \varphi_x)(0)\| / (1 - \|x\|^2)$ deduced from
$\nabla(u \circ \varphi_x)(0) = -(1 - \|x\|^2)\nabla u(x)$ for $x \in \mathbb{B}^n$. -/
theorem norm_gradient_eq_div_norm_gradient_comp_unitBallMobius_zero {n : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Metric.ball 0 1) (hu : DifferentiableAt ℝ u x) :
    ‖gradient u x‖ = ‖gradient (u ∘ Real.unitBallMobius x) 0‖ / (1 - ‖x‖ ^ 2) := by
  have hx1 : 0 < 1 - ‖x‖ ^ 2 := by rw [mem_ball_zero_iff] at hx; nlinarith [norm_nonneg x]
  rw [Real.gradient_comp_unitBallMobius_zero hu, norm_smul, Real.norm_eq_abs, abs_neg,
    abs_of_pos hx1, mul_div_cancel_left₀ _ hx1.ne']

/-- Subsection 3.1 (`main.tex` lines 573–578): Möbius pullback derivation of the interior gradient
bound from the origin bound `(3.5.)` by applying
`norm_gradient_hyperbolicPoissonIntegral_zero_le_burgeth` to the Möbius-transformed Poisson
integral $\mathcal{P}_h[\phi] \circ \varphi_x$. -/
theorem norm_gradient_hyperbolicPoissonIntegral_le_burgeth {n : ℕ} (hn : 2 ≤ n)
    {φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hφ_int : Integrable φ
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))))
    (hφ_le : ∀ᵐ ζ ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)),
      |φ ζ| ≤ 1)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.ball 0 1) :
    Real.IsHyperbolicHarmonic (Real.hyperbolicPoissonIntegral φ ∘ Real.unitBallMobius x) ∧
      ‖gradient (Real.hyperbolicPoissonIntegral φ) x‖ ≤
        ((4 * ((n : ℝ) - 1) / (n : ℝ)) *
          (MeasureTheory.volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1))) 1) /
            MeasureTheory.volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1))) /
        (1 - ‖x‖ ^ 2) := by
  have : NeZero n := ⟨by omega⟩
  have hx1 : 0 < 1 - ‖x‖ ^ 2 := by rw [mem_ball_zero_iff] at hx; nlinarith [norm_nonneg x]
  have hh_comp : Real.IsHyperbolicHarmonic
      (Real.hyperbolicPoissonIntegral φ ∘ Real.unitBallMobius x) :=
    (Real.isHyperbolicHarmonic_hyperbolicPoissonIntegral hφ_int).comp_unitBallMobius hx
  have hev : (Real.hyperbolicPoissonIntegral φ) ∘ Real.unitBallMobius x =ᶠ[𝓝 (0 : Rn n)]
      Real.hyperbolicPoissonIntegral (φ ∘ Real.unitBallMobiusSphere hx) := by
    filter_upwards [ball_mem_nhds (0 : Rn n) zero_lt_one] with w hw
    exact Real.hyperbolicPoissonIntegral_comp_unitBallMobius hx hw φ
  have h0 := norm_gradient_hyperbolicPoissonIntegral_zero_le_burgeth hn
    (Real.integrable_comp_unitBallMobiusSphere hx hφ_int)
    ((Real.quasiMeasurePreserving_unitBallMobiusSphere hx).ae hφ_le)
  rw [← hev.gradient_eq] at h0
  refine ⟨hh_comp, ?_⟩
  rw [norm_gradient_eq_div_norm_gradient_comp_unitBallMobius_zero hx
    (Real.hasGradientAt_hyperbolicPoissonIntegral hφ_int hx).differentiableAt]
  exact div_le_div_of_nonneg_right h0 hx1.le

/-- Counterexample for Subsection 3.1 (`arXiv:2103.00638v1`, lines 564 & 570): in dimension
$n = 3$ at the nonzero interior point $x = \frac{1}{2} e_0 \in \mathbb{B}^3 \setminus \{0\}$, the
Möbius-pulled-back hemisphere sign function $\psi = \phi \circ \varphi_x|_{\mathbb{S}^2}$ satisfies
$\|\psi\|_{L^\infty(\sigma)} = 1$, $\mathcal{P}_h[\psi]$ is hyperbolic harmonic on $\mathbb{B}^3$,
and $\|\nabla \mathcal{P}_h[\psi](x)\| = 8 / 3$, strictly exceeding the printed bound
$\frac{2(3 - 1)\Gamma(3 / 2)}{\sqrt{\pi}\,\Gamma(3 / 2 + 1)} \frac{1}{1 - \|x\|^2}
  = \frac{32}{9\sqrt{\pi}} < \frac{8}{3}$. -/
theorem erratum_case_top_gamma_counterexample :
    let σ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))
    let x : EuclideanSpace ℝ (Fin 3) := (1 / 2 : ℝ) • EuclideanSpace.single 0 1
    let hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
      rw [mem_ball_zero_iff, norm_smul,
        (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 3)).1 0, mul_one,
        Real.norm_eq_abs]
      norm_num
    let φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ :=
      fun ζ ↦ if 0 ≤ (ζ : EuclideanSpace ℝ (Fin 3)) 0 then (1 : ℝ) else -1
    let ψ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ :=
      φ ∘ Real.unitBallMobiusSphere hx
    x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1 ∧
      x ≠ 0 ∧
      MeasureTheory.MemLp ψ ⊤ σ ∧
      (MeasureTheory.eLpNorm ψ ⊤ σ).toReal = 1 ∧
      Real.IsHyperbolicHarmonic (Real.hyperbolicPoissonIntegral ψ) ∧
      ‖gradient (Real.hyperbolicPoissonIntegral ψ) x‖ = 8 / 3 ∧
      (2 * ((3 : ℝ) - 1) * Real.Gamma ((3 : ℝ) / 2) /
          (Real.sqrt Real.pi * Real.Gamma ((3 : ℝ) / 2 + 1))) *
        (1 / (1 - ‖x‖ ^ 2)) *
        (MeasureTheory.eLpNorm ψ ⊤ σ).toReal <
        ‖gradient (Real.hyperbolicPoissonIntegral ψ) x‖ := by
  intro σ x hx φ ψ
  have := nontrivial_Rn_of_one_le (n := 3) (by omega)
  let e₀ : Rn 3 := EuclideanSpace.single 0 1
  have he₀_norm : ‖e₀‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 3)).1 0
  have he₀_sp : e₀ ∈ Metric.sphere (0 : Rn 3) 1 := by rw [mem_sphere_zero_iff_norm, he₀_norm]
  have hx_norm : ‖x‖ = 1 / 2 := by
    dsimp [x]; rw [norm_smul, he₀_norm, mul_one, Real.norm_eq_abs]; norm_num
  have hx0 : x ≠ 0 := by
    intro h; rw [h, norm_zero] at hx_norm; norm_num at hx_norm
  let sgn : ℝ → ℝ := fun t ↦ if 0 ≤ t then 1 else -1
  have hsgn_meas : Measurable sgn :=
    Measurable.ite measurableSet_Ici measurable_const measurable_const
  have hφ_meas : Measurable φ :=
    hsgn_meas.comp ((EuclideanSpace.proj (0 : Fin 3)).continuous.comp
      continuous_subtype_val).measurable
  have hψ_meas : Measurable ψ := hφ_meas.comp (Real.measurable_unitBallMobiusSphere hx)
  have hψ_norm : ∀ ζ : Sn 3, ‖ψ ζ‖ = 1 := fun ζ ↦ by
    dsimp [ψ, φ]; split_ifs <;> simp
  have hψ_mem : MemLp ψ ⊤ σ :=
    memLp_top_of_bound hψ_meas.aestronglyMeasurable 1 (ae_of_all _ fun ζ ↦ (hψ_norm ζ).le)
  have hψ_int : Integrable ψ σ := hψ_mem.integrable le_top
  have heLp_eq : (eLpNorm ψ ⊤ σ).toReal = 1 := by
    have hnorm_fn : (fun ζ : Sn 3 ↦ ‖ψ ζ‖) = fun _ ↦ (1 : ℝ) := funext hψ_norm
    rw [← eLpNorm_norm ψ hψ_meas.aestronglyMeasurable, hnorm_fn,
      eLpNorm_const (1 : ℝ) ENNReal.top_ne_zero (MeasureTheory.IsProbabilityMeasure.ne_zero σ)]
    simp
  have hcomp_eq :
      Real.hyperbolicPoissonIntegral ψ ∘ Real.unitBallMobius x =ᶠ[𝓝 (0 : Rn 3)]
        Real.hyperbolicPoissonIntegral φ := by
    filter_upwards [ball_mem_nhds (0 : Rn 3) zero_lt_one] with w hw
    rw [Function.comp_apply, Real.hyperbolicPoissonIntegral_comp_unitBallMobius hx hw ψ]
    congr 1; ext ζ
    change φ (Real.unitBallMobiusSphere hx (Real.unitBallMobiusSphere hx ζ)) = φ ζ
    rw [Real.unitBallMobiusSphere_unitBallMobiusSphere]
  have hdir0 : inner ℝ (gradient (Real.hyperbolicPoissonIntegral φ) 0) e₀ = 2 := by
    have hφ_norm : ∀ ζ : Sn 3, ‖φ ζ‖ = 1 := fun ζ ↦ by dsimp [φ]; split_ifs <;> simp
    have hφ_int : Integrable φ σ :=
      (memLp_top_of_bound hφ_meas.aestronglyMeasurable 1
        (ae_of_all _ fun ζ ↦ (hφ_norm ζ).le)).integrable le_top
    rw [Real.inner_gradient_hyperbolicPoissonIntegral_zero hφ_int e₀]
    have hpt : ∀ ζ : Sn 3, inner ℝ (ζ : Rn 3) e₀ * φ ζ = |inner ℝ (ζ : Rn 3) e₀| := fun ζ ↦ by
      have hin : inner ℝ (ζ : Rn 3) e₀ = (ζ : Rn 3) 0 := by
        simp [e₀, EuclideanSpace.inner_single_right]
      dsimp [φ]
      rw [hin]
      split_ifs with h0
      · rw [abs_of_nonneg h0, mul_one]
      · rw [abs_of_neg (lt_of_not_ge h0)]; ring
    simp_rw [hpt, ← khavinsonIntegral_top 3 0 e₀, khavinsonIntegral_top_dim_three 0 he₀_sp]
    norm_num
  have hgrad0_ge : 2 ≤ ‖gradient (Real.hyperbolicPoissonIntegral φ) 0‖ := by
    have hcs := abs_real_inner_le_norm (gradient (Real.hyperbolicPoissonIntegral φ) 0) e₀
    rw [hdir0, he₀_norm, mul_one] at hcs
    norm_num at hcs
    exact hcs
  have hgrad_pull :
      ‖gradient (Real.hyperbolicPoissonIntegral ψ) x‖ =
        ‖gradient (Real.hyperbolicPoissonIntegral φ) 0‖ / (1 - ‖x‖ ^ 2) := by
    rw [norm_gradient_eq_div_norm_gradient_comp_unitBallMobius_zero hx
      (Real.hasGradientAt_hyperbolicPoissonIntegral hψ_int hx).differentiableAt,
      hcomp_eq.gradient_eq]
  have hgrad_ge : 8 / 3 ≤ ‖gradient (Real.hyperbolicPoissonIntegral ψ) x‖ := by
    rw [hgrad_pull, hx_norm]
    have hdiv := div_le_div_of_nonneg_right hgrad0_ge (by norm_num : (0 : ℝ) ≤ 1 - (1 / 2 : ℝ) ^ 2)
    have hnum : (2 : ℝ) / (1 - (1 / 2 : ℝ) ^ 2) = 8 / 3 := by norm_num
    linarith
  have hgrad_le : ‖gradient (Real.hyperbolicPoissonIntegral ψ) x‖ ≤ 8 / 3 := by
    have h := norm_gradient_hyperbolicPoissonIntegral_le (n := 3) (by omega)
      ENNReal.one_lt_top hx hψ_mem
    rw [khavinsonConst_eq_of_eq_or_top (by omega) (Or.inr rfl) hx he₀_sp,
      khavinsonDirectionalConst_eq_khavinsonIntegral (by omega) ENNReal.one_lt_top hx he₀_sp,
      khavinsonIntegral_top_dim_three x he₀_sp, conjugateExpReal_top, heLp_eq, hx_norm] at h
    norm_num at h
    exact h
  have hgrad_eq : ‖gradient (Real.hyperbolicPoissonIntegral ψ) x‖ = 8 / 3 :=
    le_antisymm hgrad_le hgrad_ge
  refine ⟨hx, hx0, hψ_mem, heLp_eq, Real.isHyperbolicHarmonic_hyperbolicPoissonIntegral hψ_int,
    hgrad_eq, ?_⟩
  rw [heLp_eq, hgrad_eq, hx_norm, mul_one, Real.Gamma_add_one (by norm_num)]
  have hG : Real.Gamma ((3 : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hpi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hsqrt_gt : (4 / 3 : ℝ) < Real.sqrt Real.pi := by
    rw [Real.lt_sqrt (by positivity)]
    linarith [Real.two_le_pi]
  have hsimp :
      (2 * ((3 : ℝ) - 1) * Real.Gamma ((3 : ℝ) / 2) /
          (Real.sqrt Real.pi * ((3 : ℝ) / 2 * Real.Gamma ((3 : ℝ) / 2)))) *
        (1 / (1 - (1 / 2 : ℝ) ^ 2)) =
        32 / (9 * Real.sqrt Real.pi) := by
    field_simp [hG, hpi_pos.ne']
    ring
  rw [hsimp, div_lt_iff₀ (by positivity)]
  linarith

/-- Subsection 3.2: explicit Gamma-function formula for the optimal constant $\mathcal{C}_n(x)$ at
the critical exponent $p = n$ ($n \ge 3$, $x \in \mathbb{B}^n$). -/
theorem khavinsonConst_eq_dim {n : ℕ} (hn : 3 ≤ n)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.ball 0 1) :
    let q := conjugateExpReal (n : ℝ≥0∞)
    khavinsonConst n (n : ℝ≥0∞) x =
      (2 * ((n : ℝ) - 1) / (1 - ‖x‖ ^ 2) ^ (((n : ℝ) * (q - 1) + 1) / q)) *
        ((((n : ℝ) - 2) / (2 * Real.sqrt Real.pi)) *
          (Real.Gamma ((n : ℝ) / 2 - 1) * Real.Gamma ((q + 1) / 2) /
            Real.Gamma (((n : ℝ) + q) / 2)) *
          (1 + ‖x‖ ^ 2)) ^ (1 / q) := by
  intro q
  have : NeZero n := ⟨by omega⟩
  have hp1 : (1 : ℝ≥0∞) < (n : ℝ≥0∞) := by exact_mod_cast (by omega : 1 < n)
  let e₀ : Rn n := EuclideanSpace.single 0 1
  have he₀ : e₀ ∈ Metric.sphere (0 : Rn n) 1 := by
    rw [mem_sphere_zero_iff_norm]
    exact (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin n)).1 0
  rw [khavinsonConst_eq_of_eq_or_top hn (Or.inl rfl) hx he₀,
    khavinsonDirectionalConst_eq_khavinsonIntegral (by omega) hp1 hx he₀,
    khavinsonIntegral_eq_dim_gamma hn x he₀]

/-- Subsection 3.3: explicit ${}_3F_2$ formula for the optimal constant $\mathcal{C}_p(x)$ when
$n \ge 3$, $1 < p < n$, and $x \in \mathbb{B}^n \setminus \{0\}$. -/
theorem khavinsonConst_of_lt_dim {n : ℕ} (hn : 3 ≤ n) {p : ℝ≥0∞}
    (hp1 : 1 < p) (hpn : p < (n : ℝ≥0∞))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.ball 0 1) (hx0 : x ≠ 0) :
    let q := conjugateExpReal p
    khavinsonConst n p x =
      (2 * ((n : ℝ) - 1) / (1 - ‖x‖ ^ 2) ^ (((n : ℝ) * (q - 1) + 1) / q)) *
        ((1 + ‖x‖ ^ 2) ^ (((n : ℝ) - 1) * (q - 1)) *
          (Real.Gamma ((q + 1) / 2) * Real.Gamma ((n : ℝ) / 2) /
            (Real.Gamma ((q + (n : ℝ)) / 2) * Real.sqrt Real.pi)) *
          Hypergeometric.generalized
            ![((n : ℝ) - 1) * (1 - q) / 2, (((n : ℝ) - 1) * (1 - q) + 1) / 2, (q + 1) / 2]
            ![1 / 2, (q + (n : ℝ)) / 2]
            (4 * ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) ^ 2)) ^ (1 / q) := by
  intro q
  rw [khavinsonConst_eq_radial_of_lt hn hp1 hpn hx hx0,
    khavinsonDirectionalConst_eq_khavinsonIntegral (by omega) hp1 hx (radialUnitVec_mem_sphere hx0),
    khavinsonIntegral_radial_eq_hypergeometric_3F2 (by omega) hp1 hx hx0]

/-- Subsection 3.4 repaired: explicit Kummer-transformed ${}_2F_1$ formula for the optimal
constant $\mathcal{C}_p(x)$ when $n \ge 3$, $n < p \le \infty$, and $x \in \mathbb{B}^n$. -/
theorem khavinsonConst_of_gt_dim {n : ℕ} (hn : 3 ≤ n) {p : ℝ≥0∞}
    (hnp : (n : ℝ≥0∞) < p) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.ball 0 1) :
    let q := conjugateExpReal p
    khavinsonConst n p x =
      (2 * ((n : ℝ) - 1) / (1 - ‖x‖ ^ 2) ^ (((n : ℝ) * (q - 1) + 1) / q)) *
        ((((n : ℝ) - 2) / (2 * Real.sqrt Real.pi)) *
          (Real.Gamma (((n : ℝ) - 2) / 2) * Real.Gamma ((q + 1) / 2) /
            Real.Gamma ((q + (n : ℝ)) / 2)) *
          ordinaryHypergeometric
            (((n : ℝ) - 1) * (1 - q))
            ((n : ℝ) / 2 + q * (1 / 2 - (n : ℝ)))
            ((q + (n : ℝ)) / 2)
            (‖x‖ ^ 2)) ^ (1 / q) := by
  intro q
  have hp1 : 1 < p := lt_trans (by exact_mod_cast (by omega : 1 < n)) hnp
  obtain ⟨t, ht, horth⟩ := exists_tangential_unitVec (n := n) (by omega) x
  rw [khavinsonConst_eq_tangential_of_gt hn hnp hx ht horth,
    khavinsonDirectionalConst_eq_khavinsonIntegral (by omega) hp1 hx ht,
    khavinsonIntegral_tangential_eq_hypergeometric_2F1 hn hp1 hx ht horth]

/-- Joint intended-domain non-vacuity witness on $\mathbb{R}^3$ at the interior point
$x = \frac{1}{2} e_0 \in \mathbb{B}^3 \setminus \{0\}$ and tangential direction
$t = e_1 \in \mathbb{S}^2$, instantiating all four regimes $p = 2 < 3$ (strict radial dominance),
$p = 3$ (directional constancy), $p = 4 > 3$ (strict tangential dominance), and $p = \infty$
($\mathcal{C}_\infty(x) = 8 / 3$). -/
theorem khavinson_intended_domain_witness :
    let x : EuclideanSpace ℝ (Fin 3) := (1 / 2 : ℝ) • EuclideanSpace.single 0 1
    let t : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
    x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1 ∧
      x ≠ 0 ∧
      t ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ∧
      inner ℝ t x = 0 ∧
      khavinsonConst 3 2 x = khavinsonDirectionalConst 3 2 x (radialUnitVec x) ∧
      khavinsonDirectionalConst 3 2 x t < khavinsonDirectionalConst 3 2 x (radialUnitVec x) ∧
      khavinsonDirectionalConst 3 3 x (radialUnitVec x) = khavinsonDirectionalConst 3 3 x t ∧
      khavinsonConst 3 4 x = khavinsonDirectionalConst 3 4 x t ∧
      khavinsonDirectionalConst 3 4 x (radialUnitVec x) < khavinsonDirectionalConst 3 4 x t ∧
      khavinsonConst 3 ⊤ x = 8 / 3 := by
  intro x t
  have he0_norm : ‖(EuclideanSpace.single 0 1 : Rn 3)‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 3)).1 0
  have ht_norm : ‖t‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 3)).1 1
  have hx_norm : ‖x‖ = 1 / 2 := by
    dsimp [x]; rw [norm_smul, he0_norm, mul_one, Real.norm_eq_abs]; norm_num
  have hx : x ∈ Metric.ball (0 : Rn 3) 1 := by rw [mem_ball_zero_iff, hx_norm]; norm_num
  have hx0 : x ≠ 0 := by
    intro h; rw [h, norm_zero] at hx_norm; norm_num at hx_norm
  have ht : t ∈ Metric.sphere (0 : Rn 3) 1 := by rw [mem_sphere_zero_iff_norm, ht_norm]
  have horth : inner ℝ t x = 0 := by
    dsimp [t, x]
    rw [inner_smul_right,
      (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 3)).2 (by decide), mul_zero]
  have hlt2 : khavinsonDirectionalConst 3 2 x t <
      khavinsonDirectionalConst 3 2 x (radialUnitVec x) := by
    rw [directional_lt_iff_integral_lt (by omega) (by norm_num) hx ht
        (radialUnitVec_mem_sphere hx0),
      khavinsonIntegral_tangential_eq_axis_pi_div_two (by omega) 2 x ht horth,
      khavinsonIntegral_radial_eq_axis_zero (by omega) 2 hx0]
    exact strictAntiOn_khavinsonIntegral_axis (by omega) (by norm_num) (by norm_num) hx hx0
      ⟨le_rfl, by positivity⟩ ⟨by positivity, le_rfl⟩ (by positivity)
  have hlt4 : khavinsonDirectionalConst 3 4 x (radialUnitVec x) <
      khavinsonDirectionalConst 3 4 x t := by
    rw [directional_lt_iff_integral_lt (by omega) (by norm_num) hx
        (radialUnitVec_mem_sphere hx0) ht,
      khavinsonIntegral_radial_eq_axis_zero (by omega) 4 hx0,
      khavinsonIntegral_tangential_eq_axis_pi_div_two (by omega) 4 x ht horth]
    exact strictMonoOn_khavinsonIntegral_axis (by omega) (by norm_num) (by norm_num) hx hx0
      ⟨le_rfl, by positivity⟩ ⟨by positivity, le_rfl⟩ (by positivity)
  have htop : khavinsonConst 3 ⊤ x = 8 / 3 := by
    rw [khavinsonConst_eq_of_eq_or_top (by omega) (Or.inr rfl) hx ht,
      khavinsonDirectionalConst_eq_khavinsonIntegral (by omega) ENNReal.one_lt_top hx ht,
      khavinsonIntegral_top_dim_three x ht, conjugateExpReal_top, hx_norm]
    norm_num
  exact ⟨hx, hx0, ht, horth,
    khavinsonConst_eq_radial_of_lt (by omega) (by norm_num) (by norm_num) hx hx0,
    hlt2,
    khavinson_theorem_const_of_eq_or_top (by omega) (Or.inl rfl) hx
      (radialUnitVec_mem_sphere hx0) ht,
    khavinsonConst_eq_tangential_of_gt (by omega) (by norm_num) hx ht horth,
    hlt4,
    htop⟩

end Papers.arxiv_2103_00638


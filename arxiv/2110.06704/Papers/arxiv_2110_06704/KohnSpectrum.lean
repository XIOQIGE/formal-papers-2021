module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gian Maria Dall'Ara, Duong Ngoc Son, "An
   upper bound for the first positive eigenvalue of the Kohn Laplacian on Reinhardt real
   hypersurfaces", arXiv:2110.06704, https://arxiv.org/abs/2110.06704, DOI:
   https://doi.org/10.1090/proc/16077. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_06704.KohnOperator
public import Papers.arxiv_2110_06704.ModeSpectralGap
public import PaperLib.Analysis.UnboundedOperator.EssentialSpectrum

import Mathlib.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Resolvent
import TauCeti.Analysis.InnerProductSpace.LinearPMap.SelfAdjoint
import TauCeti.Analysis.InnerProductSpace.Parseval
import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Basic

/-!
# Spectrum and First Positive Eigenvalue of the Kohn Laplacian

Formalizes the complete spectral characterization of the Kohn Laplacian `□_b = kohnLaplacianOp γ`
on a compact strictly pseudoconvex Reinhardt real hypersurface `M ⊂ ℂ²` with closed generating
curve `γ` (Sections 1 and 2 of Dall'Ara and Son, `arXiv:2110.06704v1`), proved under standard
Lean axioms.

## Main declarations

* `kohnLaplacian_covariantDeriv`: explicit covariant derivative identity `(2.10)`
  `u_{\bar 1, 1} = Z_1(Z_{\bar 1} u) - ω_{\bar 1}{}^{\bar 1}(Z_1) Z_{\bar 1} u = -□_b u`.
* `mem_pointSpectrum_kohnLaplacianOp_iff`, `mem_spectrum_kohnLaplacianOp_iff`,
  `spectrum_kohnLaplacianOp_eq_pointSpectrum`: `spectrum ℂ (kohnLaplacianOp γ)` equals its point
  spectrum `{0} ∪ {(modeSchrodingerEigval γ m l n : ℂ) | m, l ∈ ℤ, 1 ≤ n}`.
* `finiteDimensional_ker_smulSub_kohnLaplacianOp`, `pos_mem_discreteSpectrum_kohnLaplacianOp`,
  `zero_isolated_in_spectrum_kohnLaplacianOp`: every positive eigenvalue lies in the discrete
  spectrum with finite multiplicity, and `0` is an isolated eigenvalue reflecting CR embeddability
  into `ℂ²`.
* `firstPosEigenvalue`, `isLeast_firstPosEigenvalue`, `firstPosEigenvalue_pos`,
  `exists_mode_eq_firstPosEigenvalue`: well-defined first positive eigenvalue `λ₁(□_b) > 0`,
  attained as `modeSchrodingerEigval γ m₀ l₀ 1` for some `(m₀, l₀) ∈ ℤ²`.
* `firstPosEigenvalue_le_mode`, `firstPosEigenvalue_le_iff_exists_mode_le`,
  `le_firstPosEigenvalue_iff_forall_mode_le`, `modeSchrodingerEigval_one_ge_firstPosEigenvalue`:
  Observations 1--2 (`main.tex:310–314`) and `(2.11)` (`main.tex:315–318`).

## Source correspondence & errata

`main.tex`, Sections 1--2 (`main.tex:120, 143, 271–274, 306–318`).
Source discrepancies: None.
-/

public section
noncomputable section

open Complex Filter Function MeasureTheory Set Topology TauCeti
open scoped BigOperators ComplexConjugate ContDiff ENNReal InnerProductSpace LinearPMap

namespace Papers.arxiv_2110_06704

/-! ### Part 1: Covariant derivative formula `(2.10)` and spectral characterization of `□_b` -/

/-- Covariant derivative `(2.10)`:
`u_{\bar 1, 1} = Z_1(Z_{\bar 1} u) - ω_{\bar 1}{}^{\bar 1}(Z_1) Z_{\bar 1} u = -□_b u`. -/
theorem kohnLaplacian_covariantDeriv (γ : GeneratingCurve) (u : ℝ → ℝ → ℝ → ℂ) (s x y : ℝ) :
    Z1Op γ (Z1BarOp γ u) s x y - omegaBar11Z1 γ s * Z1BarOp γ u s x y =
      -kohnLaplacian γ u s x y :=
  (neg_neg (Z1Op γ (Z1BarOp γ u) s x y - omegaBar11Z1 γ s * Z1BarOp γ u s x y)).symm

private lemma kohnHilbertBasis_repr_apply_domain (γ : GeneratingCurve) {f : L2M γ}
    (hf : f ∈ (kohnLaplacianOp γ).domain) (m l : ℤ) (n : ℕ) :
    (kohnHilbertBasis γ).repr (kohnLaplacianOp γ ⟨f, hf⟩) (m, l, n) =
      (modeSchrodingerEigval γ m l n : ℂ) * (kohnHilbertBasis γ).repr f (m, l, n) := by
  have hsa := (isSelfAdjoint_kohnLaplacianOp γ).isFormalAdjoint
  have hsym := hsa ⟨kohnHilbertBasis γ (m, l, n), kohnHilbertBasis_mem_domain γ m l n⟩ ⟨f, hf⟩
  rw [kohnLaplacianOp_hilbertBasis, inner_smul_left, Complex.conj_ofReal] at hsym
  rw [(kohnHilbertBasis γ).repr_apply_apply, ← hsym, (kohnHilbertBasis γ).repr_apply_apply]

private lemma eq_zero_of_forall_kohnHilbertBasis_repr_eq_zero {γ : GeneratingCurve} {f : L2M γ}
    (hf : ∀ p : ℤ × ℤ × ℕ, (kohnHilbertBasis γ).repr f p = 0) : f = 0 := by
  have hsum := (kohnHilbertBasis γ).hasSum_repr f
  have hzero : (fun p : ℤ × ℤ × ℕ ↦ (kohnHilbertBasis γ).repr f p • kohnHilbertBasis γ p) =
      fun _ ↦ 0 := funext fun p ↦ by rw [hf p, zero_smul]
  rw [hzero] at hsum
  exact (hasSum_zero.unique hsum).symm

/-- Spectral characterization of `kohnLaplacianOp γ` (`pointSpectrum`): a complex number `z` is
an eigenvalue of `□_b` iff `z = 0` or `z = modeSchrodingerEigval γ m l n` for some `m, l ∈ ℤ`
and `1 ≤ n`. -/
theorem mem_pointSpectrum_kohnLaplacianOp_iff (γ : GeneratingCurve) (z : ℂ) :
    z ∈ (kohnLaplacianOp γ).pointSpectrum ↔
      z = 0 ∨ ∃ (m l : ℤ) (n : ℕ), 1 ≤ n ∧ z = (modeSchrodingerEigval γ m l n : ℂ) := by
  constructor
  · rintro ⟨⟨f, hf⟩, hf_ne, heig⟩
    have hf_repr : ∃ p : ℤ × ℤ × ℕ, (kohnHilbertBasis γ).repr f p ≠ 0 := by
      by_contra hall; push Not at hall
      exact hf_ne (eq_zero_of_forall_kohnHilbertBasis_repr_eq_zero hall)
    obtain ⟨⟨m, l, n⟩, hp⟩ := hf_repr
    have hcoeff : (kohnHilbertBasis γ).repr (kohnLaplacianOp γ ⟨f, hf⟩) (m, l, n) =
        z * (kohnHilbertBasis γ).repr f (m, l, n) := by
      rw [heig, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    rw [kohnHilbertBasis_repr_apply_domain] at hcoeff
    have hz : z = (modeSchrodingerEigval γ m l n : ℂ) := mul_right_cancel₀ hp hcoeff.symm
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · left; rw [hz, modeSchrodingerEigval_zero, Complex.ofReal_zero]
    · right; exact ⟨m, l, n, hn, hz⟩
  · rintro (rfl | ⟨m, l, n, _, rfl⟩)
    · refine ⟨⟨kohnHilbertBasis γ (0, 0, 0), kohnHilbertBasis_mem_domain γ 0 0 0⟩, ?_, ?_⟩
      · intro h0
        have hnorm := (kohnHilbertBasis γ).orthonormal.1 (0, 0, 0)
        change ‖kohnHilbertBasis γ (0, 0, 0)‖ = 1 at hnorm
        have h0' : kohnHilbertBasis γ (0, 0, 0) = 0 := h0
        rw [h0', norm_zero] at hnorm; exact zero_ne_one hnorm
      · rw [kohnLaplacianOp_hilbertBasis, modeSchrodingerEigval_zero, Complex.ofReal_zero]
    · refine ⟨⟨kohnHilbertBasis γ (m, l, n), kohnHilbertBasis_mem_domain γ m l n⟩, ?_, ?_⟩
      · intro h0
        have hnorm := (kohnHilbertBasis γ).orthonormal.1 (m, l, n)
        change ‖kohnHilbertBasis γ (m, l, n)‖ = 1 at hnorm
        have h0' : kohnHilbertBasis γ (m, l, n) = 0 := h0
        rw [h0', norm_zero] at hnorm; exact zero_ne_one hnorm
      · exact kohnLaplacianOp_hilbertBasis γ m l n

private lemma inf_dist_eigenvals_pos (γ : GeneratingCurve) {z : ℂ}
    (hz0 : z ≠ 0) (hz_pos : ∀ (m l : ℤ) (n : ℕ), 1 ≤ n →
      z ≠ (modeSchrodingerEigval γ m l n : ℂ)) :
    ∃ c : ℝ, 0 < c ∧ ∀ p : ℤ × ℤ × ℕ,
      c ≤ ‖z - (modeSchrodingerEigval γ p.1 p.2.1 p.2.2 : ℂ)‖ := by
  let A : ℝ := ‖z‖ + 1
  let F : Set (ℤ × ℤ × ℕ) :=
    {p : ℤ × ℤ × ℕ | 1 ≤ p.2.2 ∧ modeSchrodingerEigval γ p.1 p.2.1 p.2.2 ≤ A}
  have hF_fin : F.Finite := finite_modeSchrodingerEigval_le γ A
  have hdist_min : ∃ d : ℝ, 0 < d ∧
      ∀ p ∈ F, d ≤ ‖z - (modeSchrodingerEigval γ p.1 p.2.1 p.2.2 : ℂ)‖ := by
    by_cases hne : F.Nonempty
    · let S : Finset ℝ := hF_fin.toFinset.image
        (fun p ↦ ‖z - (modeSchrodingerEigval γ p.1 p.2.1 p.2.2 : ℂ)‖)
      have hS_ne : S.Nonempty := by
        obtain ⟨p, hp⟩ := hne
        exact ⟨_, Finset.mem_image_of_mem _ (hF_fin.mem_toFinset.mpr hp)⟩
      refine ⟨S.min' hS_ne, ?_, fun p hp ↦
        Finset.min'_le S _ (Finset.mem_image_of_mem _ (hF_fin.mem_toFinset.mpr hp))⟩
      rw [Finset.lt_min'_iff]; rintro y hy
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
      rw [hF_fin.mem_toFinset] at hp
      exact norm_pos_iff.mpr (sub_ne_zero.mpr (hz_pos p.1 p.2.1 p.2.2 hp.1))
    · refine ⟨1, zero_lt_one, fun p hp ↦ (hne ⟨p, hp⟩).elim⟩
  obtain ⟨d, hd_pos, hd⟩ := hdist_min
  refine ⟨min (min ‖z‖ 1) d, lt_min (lt_min (norm_pos_iff.mpr hz0) zero_lt_one) hd_pos, ?_⟩
  rintro ⟨m, l, n⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [modeSchrodingerEigval_zero, Complex.ofReal_zero, sub_zero]
    exact (min_le_left _ _).trans (min_le_left _ _)
  · by_cases hp : (m, l, n) ∈ F
    · exact (min_le_right _ _).trans (hd (m, l, n) hp)
    · have hgt : A < modeSchrodingerEigval γ m l n := by
        by_contra hle; exact hp ⟨hn, not_lt.mp hle⟩
      have htri : (modeSchrodingerEigval γ m l n : ℝ) - ‖z‖ ≤
          ‖z - (modeSchrodingerEigval γ m l n : ℂ)‖ := by
        have h1 := norm_sub_norm_le (modeSchrodingerEigval γ m l n : ℂ) z
        rw [Complex.norm_real, Real.norm_of_nonneg (modeSchrodingerEigval_nonneg γ m l n),
          norm_sub_rev] at h1
        exact h1
      have hge : 1 ≤ ‖z - (modeSchrodingerEigval γ m l n : ℂ)‖ := by
        dsimp only [A] at hgt; linarith
      exact ((min_le_left _ _).trans (min_le_right _ _)).trans hge

private lemma hasSum_norm_sq_kohnHilbertBasis (γ : GeneratingCurve) (w : L2M γ) :
    HasSum (fun p : ℤ × ℤ × ℕ ↦ ‖(kohnHilbertBasis γ).repr w p‖ ^ 2) (‖w‖ ^ 2) := by
  refine ((kohnHilbertBasis γ).hasSum_norm_sq_inner w).congr_fun fun p ↦ ?_
  rw [(kohnHilbertBasis γ).repr_apply_apply]

private lemma mem_kohnLaplacianOp_resolventSet_of_forall_ne (γ : GeneratingCurve) {z : ℂ}
    (hz0 : z ≠ 0) (hz_pos : ∀ (m l : ℤ) (n : ℕ), 1 ≤ n →
      z ≠ (modeSchrodingerEigval γ m l n : ℂ)) :
    z ∈ (kohnLaplacianOp γ).resolventSet := by
  obtain ⟨c, hc_pos, hc⟩ := inf_dist_eigenvals_pos γ hz0 hz_pos
  have hlower : ∀ x : (kohnLaplacianOp γ).domain,
      c * ‖(x : L2M γ)‖ ≤ ‖z • (x : L2M γ) - kohnLaplacianOp γ x‖ := by
    intro ⟨x, hx⟩
    let b := kohnHilbertBasis γ
    have hcoeff (p : ℤ × ℤ × ℕ) :
        b.repr (z • x - kohnLaplacianOp γ ⟨x, hx⟩) p =
          (z - (modeSchrodingerEigval γ p.1 p.2.1 p.2.2 : ℂ)) * b.repr x p := by
      rw [map_sub, map_smul, lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul, kohnHilbertBasis_repr_apply_domain γ hx, sub_mul]
    have hparse1 := hasSum_norm_sq_kohnHilbertBasis γ x
    have hparse2 := hasSum_norm_sq_kohnHilbertBasis γ (z • x - kohnLaplacianOp γ ⟨x, hx⟩)
    have hsq_le : (c * ‖x‖) ^ 2 ≤ ‖z • x - kohnLaplacianOp γ ⟨x, hx⟩‖ ^ 2 := by
      rw [mul_pow]
      refine hasSum_le (fun p ↦ ?_) (hparse1.mul_left (c ^ 2)) hparse2
      rw [hcoeff p, norm_mul, mul_pow]
      exact mul_le_mul_of_nonneg_right
        (sq_le_sq.mpr (by rw [abs_of_pos hc_pos, abs_of_nonneg (norm_nonneg _)]; exact hc p))
        (sq_nonneg _)
    exact (abs_of_nonneg (mul_nonneg hc_pos.le (norm_nonneg x))).symm ▸
      (abs_of_nonneg (norm_nonneg (z • x - kohnLaplacianOp γ ⟨x, hx⟩))).symm ▸
      sq_le_sq.mp hsq_le
  exact (isSelfAdjoint_kohnLaplacianOp γ).mem_resolventSet_of_norm_le hc_pos hlower

/-- Full spectral characterization of `□_b`:
`spectrum ℂ (kohnLaplacianOp γ) = pointSpectrum (kohnLaplacianOp γ)` and consists of `0` together
with `{modeSchrodingerEigval γ m l n | m, l ∈ ℤ, 1 ≤ n}`. -/
theorem mem_spectrum_kohnLaplacianOp_iff (γ : GeneratingCurve) (z : ℂ) :
    z ∈ (kohnLaplacianOp γ).spectrum ↔
      z = 0 ∨ ∃ (m l : ℤ) (n : ℕ), 1 ≤ n ∧ z = (modeSchrodingerEigval γ m l n : ℂ) := by
  constructor
  · intro hz
    by_contra hnot
    push Not at hnot
    exact (LinearPMap.mem_spectrum_iff _ z).mp hz
      (mem_kohnLaplacianOp_resolventSet_of_forall_ne γ hnot.1 fun m l n hn heq ↦
        hnot.2 m l n hn heq)
  · intro hz
    exact (kohnLaplacianOp γ).pointSpectrum_subset_spectrum
      ((mem_pointSpectrum_kohnLaplacianOp_iff γ z).mpr hz)

theorem spectrum_kohnLaplacianOp_eq_pointSpectrum (γ : GeneratingCurve) :
    (kohnLaplacianOp γ).spectrum = (kohnLaplacianOp γ).pointSpectrum :=
  Set.ext fun z ↦
    (mem_spectrum_kohnLaplacianOp_iff γ z).trans (mem_pointSpectrum_kohnLaplacianOp_iff γ z).symm

/-- Every nonzero eigenvalue `μ > 0` of `kohnLaplacianOp γ` has finite-dimensional eigenspace
(finite multiplicity). -/
theorem finiteDimensional_ker_smulSub_kohnLaplacianOp (γ : GeneratingCurve)
    {μ : ℝ} (hμ : 0 < μ) :
    FiniteDimensional ℂ (LinearMap.ker ((kohnLaplacianOp γ).smulSub (μ : ℂ))) := by
  let b := kohnHilbertBasis γ
  let S : Set (ℤ × ℤ × ℕ) :=
    {p : ℤ × ℤ × ℕ | 1 ≤ p.2.2 ∧ modeSchrodingerEigval γ p.1 p.2.1 p.2.2 = μ}
  have hS_fin : S.Finite := (finite_modeSchrodingerEigval_le γ μ).subset fun p hp ↦ ⟨hp.1, hp.2.le⟩
  let V : Submodule ℂ (L2M γ) := Submodule.span ℂ ((fun p : ℤ × ℤ × ℕ ↦ b p) '' S)
  have hV_fin : FiniteDimensional ℂ V := FiniteDimensional.span_of_finite ℂ (hS_fin.image b)
  have hle : (LinearMap.ker ((kohnLaplacianOp γ).smulSub (μ : ℂ))).map
      (kohnLaplacianOp γ).domain.subtype ≤ V := by
    rintro _ ⟨⟨x, hx⟩, hker, rfl⟩
    have heig : kohnLaplacianOp γ ⟨x, hx⟩ = (μ : ℂ) • x := by
      rw [SetLike.mem_coe, LinearMap.mem_ker, LinearPMap.smulSub_apply] at hker
      exact (sub_eq_zero.mp hker).symm
    have hcoeff0 : ∀ p : ℤ × ℤ × ℕ, p ∉ S → b.repr x p = 0 := fun p hpS ↦ by
      have hc : (kohnHilbertBasis γ).repr (kohnLaplacianOp γ ⟨x, hx⟩) p =
          (μ : ℂ) * (kohnHilbertBasis γ).repr x p := by
        rw [heig, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
      rw [kohnHilbertBasis_repr_apply_domain γ hx] at hc
      have hne : (modeSchrodingerEigval γ p.1 p.2.1 p.2.2 : ℂ) - (μ : ℂ) ≠ 0 := by
        rw [← Complex.ofReal_sub, Complex.ofReal_ne_zero, sub_ne_zero]
        intro heq
        rcases Nat.eq_zero_or_pos p.2.2 with hp0 | hp1
        · rw [hp0, modeSchrodingerEigval_zero] at heq; linarith
        · exact hpS ⟨hp1, heq⟩
      exact mul_left_cancel₀ hne (by linear_combination hc)
    let x' : L2M γ := ∑ p ∈ hS_fin.toFinset, b.repr x p • b p
    have hrepr_single (q p : ℤ × ℤ × ℕ) : b.repr (b q) p = if q = p then 1 else 0 := by
      rw [b.repr_self, lp.single_apply, Pi.single_apply]
      split_ifs with h1 h2 h2
      · rfl
      · exact (h2 h1.symm).elim
      · exact (h1 h2.symm).elim
      · rfl
    have hx'_eq : x = x' := by
      refine sub_eq_zero.mp (eq_zero_of_forall_kohnHilbertBasis_repr_eq_zero fun p ↦ ?_)
      rw [map_sub, lp.coeFn_sub, Pi.sub_apply, sub_eq_zero]
      dsimp only [x']
      rw [map_sum, lp.coeFn_sum, Finset.sum_apply]
      by_cases hp : p ∈ hS_fin.toFinset
      · rw [Finset.sum_eq_single p (fun q _ hqp ↦ by
            rw [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, hrepr_single]
            split_ifs with h
            · exact (hqp h).elim
            · exact mul_zero _)
          (fun hp_n ↦ absurd hp hp_n), map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
          hrepr_single]
        simp only [↓reduceIte, mul_one]; rfl
      · rw [hS_fin.mem_toFinset] at hp
        rw [hcoeff0 p hp, Finset.sum_eq_zero fun q hq ↦ by
          have hne : q ≠ p := fun hqp ↦ hp (hqp ▸ hS_fin.mem_toFinset.mp hq)
          rw [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, hrepr_single]
          split_ifs with h
          · exact (hne h).elim
          · exact mul_zero _]
    change x ∈ V
    rw [hx'_eq]
    exact Submodule.sum_mem V fun p hp ↦
      Submodule.smul_mem V _ (Submodule.subset_span ⟨p, hS_fin.mem_toFinset.mp hp, rfl⟩)
  let K : Submodule ℂ (kohnLaplacianOp γ).domain :=
    LinearMap.ker ((kohnLaplacianOp γ).smulSub (μ : ℂ))
  let f : K →ₗ[ℂ] V :=
    { toFun := fun v ↦ ⟨(kohnLaplacianOp γ).domain.subtype v.1, hle ⟨v.1, v.2, rfl⟩⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hf_inj : Function.Injective f := fun ⟨a, ha⟩ ⟨b', hb'⟩ h ↦
    Subtype.ext (Subtype.ext (congrArg (Subtype.val : V → L2M γ) h))
  exact FiniteDimensional.of_injective f hf_inj

/-- Every nonzero point `(μ : ℂ)` (`μ > 0`) in `(kohnLaplacianOp γ).spectrum` is an isolated
eigenvalue of finite multiplicity (belongs to `(kohnLaplacianOp γ).discreteSpectrum`). -/
theorem pos_mem_discreteSpectrum_kohnLaplacianOp (γ : GeneratingCurve) {μ : ℝ} (hμ : 0 < μ)
    (hspec : (μ : ℂ) ∈ (kohnLaplacianOp γ).spectrum) :
    (μ : ℂ) ∈ (kohnLaplacianOp γ).discreteSpectrum := by
  have hpt : (μ : ℂ) ∈ (kohnLaplacianOp γ).pointSpectrum := by
    rwa [← spectrum_kohnLaplacianOp_eq_pointSpectrum]
  let S : Set ℝ :=
    {t : ℝ | t = 0 ∨ ∃ (m l : ℤ) (n : ℕ), 1 ≤ n ∧ t = modeSchrodingerEigval γ m l n} \ {μ}
  let F : Set (ℤ × ℤ × ℕ) :=
    {p : ℤ × ℤ × ℕ | 1 ≤ p.2.2 ∧ modeSchrodingerEigval γ p.1 p.2.1 p.2.2 ≤ μ + 1}
  have hF_fin : F.Finite := finite_modeSchrodingerEigval_le γ (μ + 1)
  have hgap : ∃ r : ℝ, 0 < r ∧ ∀ t ∈ S, r ≤ |t - μ| := by
    let F' : Set (ℤ × ℤ × ℕ) := {p ∈ F | modeSchrodingerEigval γ p.1 p.2.1 p.2.2 ≠ μ}
    have hF'_fin : F'.Finite := hF_fin.subset fun _ hp ↦ hp.1
    by_cases hne : F'.Nonempty
    · let D : Finset ℝ := hF'_fin.toFinset.image
        (fun p ↦ |modeSchrodingerEigval γ p.1 p.2.1 p.2.2 - μ|)
      have hD_ne : D.Nonempty := by
        obtain ⟨p, hp⟩ := hne; exact ⟨_, Finset.mem_image_of_mem _ (hF'_fin.mem_toFinset.mpr hp)⟩
      let d := D.min' hD_ne
      have hd_pos : 0 < d := by
        rw [Finset.lt_min'_iff]; rintro y hy
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
        rw [hF'_fin.mem_toFinset] at hp
        exact abs_pos.mpr (sub_ne_zero.mpr hp.2)
      refine ⟨min (min μ 1) d, lt_min (lt_min hμ zero_lt_one) hd_pos, fun t ht ↦ ?_⟩
      rcases ht with ⟨rfl | ⟨m, l, n, hn, rfl⟩, ht_ne⟩
      · rw [zero_sub, abs_neg, abs_of_pos hμ]
        exact (min_le_left _ _).trans (min_le_left _ _)
      · by_cases hmem : (m, l, n) ∈ F
        · have hmem' : (m, l, n) ∈ F' := ⟨hmem, fun heq ↦ ht_ne (Set.mem_singleton_iff.mpr heq)⟩
          exact (min_le_right _ _).trans (Finset.min'_le D _ (Finset.mem_image_of_mem _
            (hF'_fin.mem_toFinset.mpr hmem')))
        · have hgt : μ + 1 < modeSchrodingerEigval γ m l n := by
            by_contra hle; exact hmem ⟨hn, not_lt.mp hle⟩
          rw [abs_of_pos (by linarith)]
          exact ((min_le_left _ _).trans (min_le_right _ _)).trans (by linarith)
    · refine ⟨min μ 1, lt_min hμ zero_lt_one, fun t ht ↦ ?_⟩
      rcases ht with ⟨rfl | ⟨m, l, n, hn, rfl⟩, ht_ne⟩
      · rw [zero_sub, abs_neg, abs_of_pos hμ]; exact min_le_left _ _
      · have hnot : (m, l, n) ∉ F := fun hm ↦
          hne ⟨(m, l, n), hm, fun heq ↦ ht_ne (Set.mem_singleton_iff.mpr heq)⟩
        have hgt : μ + 1 < modeSchrodingerEigval γ m l n := by
          by_contra hle; exact hnot ⟨hn, not_lt.mp hle⟩
        rw [abs_of_pos (by linarith)]
        exact (min_le_right _ _).trans (by linarith)
  obtain ⟨r, hr_pos, hr⟩ := hgap
  refine ⟨hspec, ⟨r, hr_pos, ?_⟩, hpt, finiteDimensional_ker_smulSub_kohnLaplacianOp γ hμ⟩
  ext z
  simp only [Set.mem_inter_iff, Metric.mem_ball, Set.mem_singleton_iff]
  refine ⟨fun ⟨hz_ball, hz_spec⟩ ↦ ?_, fun hz ↦ ?_⟩
  · by_contra hne
    rcases (mem_spectrum_kohnLaplacianOp_iff γ z).mp hz_spec with rfl | ⟨m, l, n, hn, rfl⟩
    · have h0 := hr 0 ⟨Or.inl rfl, by simp [hμ.ne]⟩
      have hd : dist (0 : ℂ) (μ : ℂ) < r := hz_ball
      rw [dist_zero_left, Complex.norm_real, Real.norm_eq_abs] at hd
      rw [zero_sub, abs_neg] at h0; linarith
    · have hneR : modeSchrodingerEigval γ m l n ≠ μ := fun heq ↦
        hne (by simp [heq])
      have h0 := hr _ ⟨Or.inr ⟨m, l, n, hn, rfl⟩, by simpa using hneR⟩
      have hd : dist (modeSchrodingerEigval γ m l n : ℂ) (μ : ℂ) < r := hz_ball
      rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hd
      linarith
  · subst hz; exact ⟨by simp [hr_pos], hspec⟩

/-- Zero is an isolated eigenvalue in `spectrum ℂ (kohnLaplacianOp γ)` (reflecting CR
embeddability `M ⊂ ℂ²`). -/
theorem zero_isolated_in_spectrum_kohnLaplacianOp (γ : GeneratingCurve) :
    (0 : ℂ) ∈ (kohnLaplacianOp γ).pointSpectrum ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ z ∈ (kohnLaplacianOp γ).spectrum, z ≠ 0 → ε ≤ z.re := by
  refine ⟨(mem_pointSpectrum_kohnLaplacianOp_iff γ 0).mpr (Or.inl rfl), ?_⟩
  obtain ⟨c₀, hc₀_pos, hc₀⟩ := exists_pos_lower_bound_modeSchrodingerEigval_one γ
  refine ⟨c₀, hc₀_pos, fun z hz_spec hz0 ↦ ?_⟩
  rcases (mem_spectrum_kohnLaplacianOp_iff γ z).mp hz_spec with rfl | ⟨m, l, n, hn, rfl⟩
  · exact (hz0 rfl).elim
  · rw [Complex.ofReal_re]
    exact (hc₀ m l).trans (modeSchrodingerEigval_monotone γ m l hn)

/-! ### Part 2: First positive eigenvalue `λ₁(□_b)`, attainment, and Observations 1--2 -/

/-- The positive eigenvalues of `kohnLaplacianOp γ` inside `ℝ`. -/
def kohnPosEigenvalues (γ : GeneratingCurve) : Set ℝ :=
  {lam : ℝ | 0 < lam ∧ (lam : ℂ) ∈ (kohnLaplacianOp γ).spectrum}

theorem mem_kohnPosEigenvalues_iff {γ : GeneratingCurve} {lam : ℝ} :
    lam ∈ kohnPosEigenvalues γ ↔ 0 < lam ∧ (lam : ℂ) ∈ (kohnLaplacianOp γ).spectrum := Iff.rfl

theorem mem_kohnPosEigenvalues_iff_mode {γ : GeneratingCurve} {lam : ℝ} :
    lam ∈ kohnPosEigenvalues γ ↔
      ∃ (m l : ℤ) (n : ℕ), 1 ≤ n ∧ lam = modeSchrodingerEigval γ m l n := by
  rw [mem_kohnPosEigenvalues_iff, mem_spectrum_kohnLaplacianOp_iff]
  constructor
  · rintro ⟨hpos, h0 | ⟨m, l, n, hn, hC⟩⟩
    · have : lam = 0 := Complex.ofReal_inj.mp h0; linarith
    · exact ⟨m, l, n, hn, Complex.ofReal_inj.mp hC⟩
  · rintro ⟨m, l, n, hn, rfl⟩
    rcases Nat.exists_eq_add_of_le' hn with ⟨k, rfl⟩
    exact ⟨modeSchrodingerEigval_pos γ m l k, Or.inr ⟨m, l, k + 1, hn, rfl⟩⟩

/-- First positive eigenvalue `λ₁(□_b)` of the Kohn Laplacian `kohnLaplacianOp γ`. -/
def firstPosEigenvalue (γ : GeneratingCurve) : ℝ :=
  sInf (kohnPosEigenvalues γ)

theorem firstPosEigenvalue_def (γ : GeneratingCurve) :
    firstPosEigenvalue γ = sInf (kohnPosEigenvalues γ) := by rfl

theorem kohnPosEigenvalues_nonempty (γ : GeneratingCurve) :
    (kohnPosEigenvalues γ).Nonempty :=
  ⟨modeSchrodingerEigval γ 0 0 1,
    mem_kohnPosEigenvalues_iff_mode.mpr ⟨0, 0, 1, le_rfl, rfl⟩⟩

theorem bddBelow_kohnPosEigenvalues (γ : GeneratingCurve) :
    BddBelow (kohnPosEigenvalues γ) := by
  obtain ⟨c₀, _, hc₀⟩ := exists_pos_lower_bound_modeSchrodingerEigval_one γ
  refine ⟨c₀, fun lam hlam ↦ ?_⟩
  obtain ⟨m, l, n, hn, rfl⟩ := mem_kohnPosEigenvalues_iff_mode.mp hlam
  exact (hc₀ m l).trans (modeSchrodingerEigval_monotone γ m l hn)

/-- `firstPosEigenvalue γ` is the least element of `kohnPosEigenvalues γ`. -/
theorem isLeast_firstPosEigenvalue (γ : GeneratingCurve) :
    IsLeast (kohnPosEigenvalues γ) (firstPosEigenvalue γ) := by
  have hne := kohnPosEigenvalues_nonempty γ
  have hbdd := bddBelow_kohnPosEigenvalues γ
  refine ⟨?_, fun lam hlam ↦ csInf_le hbdd hlam⟩
  let A : ℝ := modeSchrodingerEigval γ 0 0 1
  let F : Set (ℤ × ℤ × ℕ) :=
    {p : ℤ × ℤ × ℕ | 1 ≤ p.2.2 ∧ modeSchrodingerEigval γ p.1 p.2.1 p.2.2 ≤ A}
  have hF_fin : F.Finite := finite_modeSchrodingerEigval_le γ A
  have h001 : (0, 0, 1) ∈ F := ⟨le_rfl, le_rfl⟩
  let S : Finset ℝ := hF_fin.toFinset.image (fun p ↦ modeSchrodingerEigval γ p.1 p.2.1 p.2.2)
  have hS_ne : S.Nonempty := ⟨A, Finset.mem_image_of_mem _ (hF_fin.mem_toFinset.mpr h001)⟩
  let m := S.min' hS_ne
  have hm_mem_S : m ∈ S := Finset.min'_mem S hS_ne
  obtain ⟨p₀, hp₀, hp₀_eq⟩ := Finset.mem_image.mp hm_mem_S
  rw [hF_fin.mem_toFinset] at hp₀
  have hm_mem : m ∈ kohnPosEigenvalues γ :=
    mem_kohnPosEigenvalues_iff_mode.mpr ⟨p₀.1, p₀.2.1, p₀.2.2, hp₀.1, hp₀_eq.symm⟩
  have hm_le : ∀ lam ∈ kohnPosEigenvalues γ, m ≤ lam := by
    intro lam hlam
    obtain ⟨m', l', n', hn', rfl⟩ := mem_kohnPosEigenvalues_iff_mode.mp hlam
    by_cases hp : (m', l', n') ∈ F
    · exact Finset.min'_le S _ (Finset.mem_image_of_mem _ (hF_fin.mem_toFinset.mpr hp))
    · have hgt : A < modeSchrodingerEigval γ m' l' n' := by
        by_contra hle; exact hp ⟨hn', not_lt.mp hle⟩
      have hm_le_A : m ≤ A := Finset.min'_le S A (Finset.mem_image_of_mem _
        (hF_fin.mem_toFinset.mpr h001))
      exact hm_le_A.trans hgt.le
  have hinf_eq : firstPosEigenvalue γ = m := le_antisymm (csInf_le hbdd hm_mem) (le_csInf hne hm_le)
  rw [hinf_eq]; exact hm_mem

/-- Strict positivity `0 < λ₁(□_b)` of the first positive eigenvalue. -/
theorem firstPosEigenvalue_pos (γ : GeneratingCurve) : 0 < firstPosEigenvalue γ :=
  (isLeast_firstPosEigenvalue γ).1.1

/-- `firstPosEigenvalue γ` equals `λ₁(B_{m₀, l₀})` for some mode `(m₀, l₀) ∈ ℤ²`. -/
theorem exists_mode_eq_firstPosEigenvalue (γ : GeneratingCurve) :
    ∃ m₀ l₀ : ℤ, firstPosEigenvalue γ = modeSchrodingerEigval γ m₀ l₀ 1 := by
  obtain ⟨m₀, l₀, n₀, hn₀, hEq⟩ :=
    mem_kohnPosEigenvalues_iff_mode.mp (isLeast_firstPosEigenvalue γ).1
  have hle : modeSchrodingerEigval γ m₀ l₀ 1 ≤ modeSchrodingerEigval γ m₀ l₀ n₀ :=
    modeSchrodingerEigval_monotone γ m₀ l₀ hn₀
  have hge : firstPosEigenvalue γ ≤ modeSchrodingerEigval γ m₀ l₀ 1 :=
    (isLeast_firstPosEigenvalue γ).2 (mem_kohnPosEigenvalues_iff_mode.mpr ⟨m₀, l₀, 1, le_rfl, rfl⟩)
  exact ⟨m₀, l₀, le_antisymm hge (hle.trans_eq hEq.symm)⟩

/-- For every Fourier mode `(m, l) ∈ ℤ²`, `λ₁(□_b) ≤ λ₁(B_{m,l})` (`(2.11)`). -/
theorem firstPosEigenvalue_le_mode (γ : GeneratingCurve) (m l : ℤ) :
    firstPosEigenvalue γ ≤ modeSchrodingerEigval γ m l 1 :=
  (isLeast_firstPosEigenvalue γ).2 (mem_kohnPosEigenvalues_iff_mode.mpr ⟨m, l, 1, le_rfl, rfl⟩)

/-- Alias for `(2.11)`: `λ₁(B_{m,l}) ≥ λ₁(□_b) > 0`. -/
theorem modeSchrodingerEigval_one_ge_firstPosEigenvalue (γ : GeneratingCurve) (m l : ℤ) :
    0 < firstPosEigenvalue γ ∧ firstPosEigenvalue γ ≤ modeSchrodingerEigval γ m l 1 :=
  ⟨firstPosEigenvalue_pos γ, firstPosEigenvalue_le_mode γ m l⟩

/-- Observation 1 (`main.tex:311`): `λ₁(□_b) ≤ μ` iff `λ₁(B_{m,l}) ≤ μ` for some `(m, l) ∈ ℤ²`. -/
theorem firstPosEigenvalue_le_iff_exists_mode_le (γ : GeneratingCurve) (μ : ℝ) :
    firstPosEigenvalue γ ≤ μ ↔ ∃ m l : ℤ, modeSchrodingerEigval γ m l 1 ≤ μ := by
  constructor
  · intro hle
    obtain ⟨m₀, l₀, hm₀⟩ := exists_mode_eq_firstPosEigenvalue γ
    exact ⟨m₀, l₀, hm₀ ▸ hle⟩
  · rintro ⟨m, l, hle⟩
    exact (firstPosEigenvalue_le_mode γ m l).trans hle

/-- Observation 2 (`main.tex:312`): `μ ≤ λ₁(□_b)` iff `μ ≤ λ₁(B_{m,l})` for all `(m, l) ∈ ℤ²`. -/
theorem le_firstPosEigenvalue_iff_forall_mode_le (γ : GeneratingCurve) (μ : ℝ) :
    μ ≤ firstPosEigenvalue γ ↔ ∀ m l : ℤ, μ ≤ modeSchrodingerEigval γ m l 1 := by
  constructor
  · intro hle m l
    exact hle.trans (firstPosEigenvalue_le_mode γ m l)
  · intro hforall
    obtain ⟨m₀, l₀, hm₀⟩ := exists_mode_eq_firstPosEigenvalue γ
    rw [hm₀]; exact hforall m₀ l₀

end Papers.arxiv_2110_06704
end

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaime Angulo Pava, Ramón G. Plaza,
   "Instability theory of kink and anti-kink profiles for the sine-Gordon equation on Josephson
   tricrystal boundaries", arXiv:2104.09911, https://arxiv.org/abs/2104.09911. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_09911.AntiKinkEssentialKer

import PaperLib.Analysis.UnboundedOperator.FormPerturbation
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import TauCeti.Analysis.Fredholm.CompactPerturbation
import TauCeti.Analysis.Normed.Operator.Compact.Finite.Rank
import TauCeti.Analysis.Normed.Operator.Resolvent.Spectrum
import TauCeti.Analysis.Normed.Operator.Resolvent.Unbounded

/-!
# Spectral Analysis of the Kink Linearized Operator `W_λ`

Formalization of Subsection 3.1.3 (Propositions `\ref{1crystal}`, `\ref{2crystal}`, and Remark
`\ref{fora}`) from Angulo Pava & Plaza (`arXiv:2104.09911`):

1. **Operator `W_λ` & essential spectrum (`Proposition \ref{1crystal}`)**: `kinkPotential`,
   `kinkSchrodingerOp`, `kinkSymSchrodingerOp`, self-adjointness, lower semiboundedness,
   deficiency index bound `n_+(T̃) ≤ 1`, and `σ_ess((W_λ)_ℂ) = [1, ∞)`.
2. **Kernel (`Proposition \ref{1crystal}`)**: `kinkSchrodinger_ker_eq_bot` for
   `λ ≠ -(π/2) ∑ c_j` and `kinkSchrodinger_ker_finrank_eq_two` at `λ = -(π/2) ∑ c_j`.
3. **Morse index `1` on `[-(π/2) ∑ c_j, -∑ c_j)` (`Proposition \ref{2crystal}`, Remark
   `\ref{fora}`)**: Jacobi nonnegativity of `T̃`, negative quadratic-form witness
   `Υ = tricrystalKinkH2`, `HasMorseIndex = 1`, unique negative eigenvalue, and spectral gap on
   `(-(π/2) ∑ c_j, -∑ c_j)`.
-/

public section

noncomputable section

open Complex ContinuousLinearMap Filter MeasureTheory Set
open scoped ComplexConjugate ENNReal InnerProductSpace Interval LinearPMap NNReal Topology

namespace Papers.arxiv_2104_09911

open TauCeti (Complexification W1p Wkp)
open TauCeti.W1p (halfLineOpens)
open TauCeti.Wkp (halfLineH2Deriv halfLineH2SecondDeriv halfLineH2SecondDerivL
  halfLineH2ToH1L halfLineH2Val halfLineH2ValueL eq_zero_of_ae_secondDeriv_eq_mul_halfLine
  integral_halfLine_sturm_green)

/-! ### 1. Kink Linearized Potential, Operator `W_λ`, Self-Adjointness, and Essential Spectrum -/

/-- Linearized kink potential `cos(φ_j(x))` around `tricrystalKinkH2 hc lam`. -/
@[expose] def kinkPotential (c : Fin 3 → ℝ) (hc : ∀ j, 0 < c j) (lam : ℝ)
    (j : Fin 3) (x : ℝ) : ℝ :=
  Real.cos (halfLineH2Val (tricrystalKinkH2 hc lam j) x)

theorem kinkPotential_def (c : Fin 3 → ℝ) (hc : ∀ j, 0 < c j) (lam : ℝ)
    (j : Fin 3) (x : ℝ) :
    kinkPotential c hc lam j x = Real.cos (halfLineH2Val (tricrystalKinkH2 hc lam j) x) := rfl

theorem kinkPotential_eq_cos_kinkComponent {c : Fin 3 → ℝ} (hc : ∀ j, 0 < c j) (lam : ℝ)
    (j : Fin 3) {x : ℝ} (hx : 0 ≤ x) :
    kinkPotential c hc lam j x = Real.cos (kinkComponent (c j) (kinkShiftB c lam j) x) := by
  rw [kinkPotential, tricrystalKinkH2_apply, halfLineH2Val_kinkComponentH2 (hc j) _ hx]

theorem aestronglyMeasurable_kinkPotential (c : Fin 3 → ℝ) (hc : ∀ j, 0 < c j) (lam : ℝ)
    (j : Fin 3) : AEStronglyMeasurable (kinkPotential c hc lam j) (volume.restrict (Ioi 0)) := by
  refine (Real.continuous_cos.comp
    (continuous_kinkComponent (c j) (kinkShiftB c lam j))).aestronglyMeasurable.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  exact (kinkPotential_eq_cos_kinkComponent hc lam j (mem_Ioi.mp hx).le).symm

theorem abs_kinkPotential_le_one (c : Fin 3 → ℝ) (hc : ∀ j, 0 < c j) (lam : ℝ)
    (j : Fin 3) (x : ℝ) : |kinkPotential c hc lam j x| ≤ 1 := by
  rw [kinkPotential]; exact Real.abs_cos_le_one _

theorem kinkPotential_bound (c : Fin 3 → ℝ) (hc : ∀ j, 0 < c j) (lam : ℝ) (j : Fin 3) :
    ∃ C : ℝ, ∀ᵐ x ∂volume.restrict (Ioi 0), |kinkPotential c hc lam j x| ≤ C :=
  ⟨1, Eventually.of_forall (abs_kinkPotential_le_one c hc lam j)⟩

/-- Linearized kink Schrödinger operator `W_λ = T_λ + cos(Π_λ)` on `D(T_λ)`. -/
def kinkSchrodingerOp (c : Fin 3 → ℝ) (hc : ∀ j, 0 < c j) (lam : ℝ) :
    TricrystalL2 →ₗ.[ℝ] TricrystalL2 :=
  tricrystalSchrodingerOp c lam (kinkPotential c hc lam)
    (aestronglyMeasurable_kinkPotential c hc lam) (kinkPotential_bound c hc lam)

theorem kinkSchrodingerOp_def (c : Fin 3 → ℝ) (hc : ∀ j, 0 < c j) (lam : ℝ) :
    kinkSchrodingerOp c hc lam =
      tricrystalSchrodingerOp c lam (kinkPotential c hc lam)
        (aestronglyMeasurable_kinkPotential c hc lam) (kinkPotential_bound c hc lam) := by
  rw [kinkSchrodingerOp]

theorem kinkSchrodingerOp_domain (c : Fin 3 → ℝ) (hc : ∀ j, 0 < c j) (lam : ℝ) :
    (kinkSchrodingerOp c hc lam).domain = tricrystalDeltaPrimeDom c lam :=
  tricrystalSchrodingerOp_domain _ _ _ _ _

theorem kinkSchrodingerOp_domain_le_range_H1 (c : Fin 3 → ℝ) (hc : ∀ j, 0 < c j) (lam : ℝ) :
    (kinkSchrodingerOp c hc lam).domain ≤ LinearMap.range tricrystalH1ToL2CLM.toLinearMap := by
  intro x hx
  rw [kinkSchrodingerOp_domain, mem_tricrystalDeltaPrimeDom_iff] at hx
  obtain ⟨u, _, rfl⟩ := hx
  refine ⟨tricrystalH2ToH1CLM u, ?_⟩
  ext j : 1
  rw [coe_coe, tricrystalH1ToL2CLM_apply, tricrystalH2ToH1CLM_apply, tricrystalH2ToL2CLM_apply,
    TauCeti.Wkp.halfLineH2ValueL_apply]

theorem kinkSchrodingerOp_apply {c : Fin 3 → ℝ} {hc : ∀ j, 0 < c j} {lam : ℝ} {u : TricrystalH2}
    (hx : tricrystalH2ToL2CLM u ∈ (kinkSchrodingerOp c hc lam).domain) :
    kinkSchrodingerOp c hc lam ⟨tricrystalH2ToL2CLM u, hx⟩ =
      potentialCLM (kinkPotential c hc lam) (aestronglyMeasurable_kinkPotential c hc lam)
        (kinkPotential_bound c hc lam) (tricrystalH2ToL2CLM u) +
        tricrystalSecondDerivCLM c u :=
  tricrystalSchrodingerOp_apply hx

/-- Minimal symmetric kink Schrödinger operator `T̃_λ = T + cos(Π_λ)` on `D(T)`. -/
def kinkSymSchrodingerOp (c : Fin 3 → ℝ) (hc : ∀ j, 0 < c j) (lam : ℝ) :
    TricrystalL2 →ₗ.[ℝ] TricrystalL2 :=
  tricrystalSymSchrodingerOp c (kinkPotential c hc lam)
    (aestronglyMeasurable_kinkPotential c hc lam) (kinkPotential_bound c hc lam)

theorem kinkSymSchrodingerOp_domain (c : Fin 3 → ℝ) (hc : ∀ j, 0 < c j) (lam : ℝ) :
    (kinkSymSchrodingerOp c hc lam).domain = tricrystalSymDom c :=
  tricrystalSymSchrodingerOp_domain _ _ _ _

theorem kinkSymSchrodingerOp_apply {c : Fin 3 → ℝ} {hc : ∀ j, 0 < c j} {lam : ℝ}
    {u : TricrystalH2} (hx : tricrystalH2ToL2CLM u ∈ (kinkSymSchrodingerOp c hc lam).domain) :
    kinkSymSchrodingerOp c hc lam ⟨tricrystalH2ToL2CLM u, hx⟩ =
      potentialCLM (kinkPotential c hc lam) (aestronglyMeasurable_kinkPotential c hc lam)
        (kinkPotential_bound c hc lam) (tricrystalH2ToL2CLM u) +
        tricrystalSecondDerivCLM c u :=
  tricrystalSymSchrodingerOp_apply hx

theorem kinkSymSchrodingerOp_le (c : Fin 3 → ℝ) (hc : ∀ j, 0 < c j) (lam : ℝ) :
    kinkSymSchrodingerOp c hc lam ≤ kinkSchrodingerOp c hc lam :=
  tricrystalSymSchrodingerOp_le_schrodingerOp c lam _ _ _

theorem isSelfAdjoint_kinkSchrodingerOp (c : Fin 3 → ℝ) (hc : ∀ j, 0 < c j) (lam : ℝ) :
    IsSelfAdjoint (kinkSchrodingerOp c hc lam) := by
  rw [kinkSchrodingerOp_def, tricrystalSchrodingerOp_eq_vadd]
  exact LinearPMap.isSelfAdjoint_perturb_bounded
    (isSelfAdjoint_tricrystalLaplacianExt c (fun j ↦ (hc j).ne') lam)
    (isSelfAdjoint_potentialCLM _ _ _)

theorem isSelfAdjoint_kinkSchrodingerOp_complexifyL2 (c : Fin 3 → ℝ) (hc : ∀ j, 0 < c j)
    (lam : ℝ) : IsSelfAdjoint (kinkSchrodingerOp c hc lam).complexifyL2 :=
  (LinearPMap.isSelfAdjoint_complexifyL2_iff _).mpr (isSelfAdjoint_kinkSchrodingerOp c hc lam)

theorem isFormalAdjoint_kinkSymSchrodingerOp (c : Fin 3 → ℝ) (hc : ∀ j, 0 < c j) (lam : ℝ) :
    (kinkSymSchrodingerOp c hc lam).IsFormalAdjoint (kinkSymSchrodingerOp c hc lam) := by
  intro x y; have hle := kinkSymSchrodingerOp_le c hc lam
  let x' : (kinkSchrodingerOp c hc lam).domain := ⟨(x : TricrystalL2), hle.1 x.2⟩
  let y' : (kinkSchrodingerOp c hc lam).domain := ⟨(y : TricrystalL2), hle.1 y.2⟩
  rw [hle.2 (x := x) (y := x') rfl, hle.2 (x := y) (y := y') rfl]
  exact (isSelfAdjoint_kinkSchrodingerOp c hc lam).isFormalAdjoint x' y'

theorem dense_kinkSymSchrodingerOp_complexifyL2 (c : Fin 3 → ℝ) (hc : ∀ j, 0 < c j)
    (lam : ℝ) :
    Dense ((kinkSymSchrodingerOp c hc lam).complexifyL2.domain : Set TricrystalL2C) := by
  rw [LinearPMap.dense_domain_complexifyL2_iff, kinkSymSchrodingerOp_domain]
  exact dense_tricrystalSymDom c

theorem kinkSchrodingerOp_hasLowerBound (c : Fin 3 → ℝ) (hc : ∀ j, 0 < c j) (lam : ℝ) :
    ∃ γ : ℝ, (kinkSchrodingerOp c hc lam).HasLowerBound γ := by
  have hT_lb : ∃ γ₀ : ℝ, (tricrystalLaplacianExt c lam).HasLowerBound γ₀ := by
    rcases le_or_gt 0 lam with hge | hlt
    · exact ⟨0, isNonnegative_tricrystalLaplacianExt_of_nonneg c hge⟩
    · obtain ⟨hr₀, _, hspec, _, _⟩ :=
        pointSpectrum_and_morseIndex_tricrystalLaplacianExt_of_neg c (fun j ↦ (hc j).ne') hlt
      let r₀ : ℝ := -((∑ j : Fin 3, |c j|) / lam) ^ 2
      have hC_lb : (tricrystalLaplacianExt c lam).complexifyL2.HasLowerBound r₀ := by
        refine hasLowerBound_of_forall_realSpectrum
          (isSelfAdjoint_tricrystalLaplacianExt_complexifyL2 c (fun j ↦ (hc j).ne') lam)
          fun r hr ↦ ?_
        rcases hspec ▸ hr with heq | ⟨s, hs, hsr⟩
        · exact (Complex.ofReal_injective heq).ge
        · rw [← Complex.ofReal_injective hsr]; exact hr₀.le.trans hs
      refine ⟨r₀, fun x ↦ ?_⟩
      have hxC := hC_lb ⟨WithLp.toLp 2 (Complexification.ofReal (x : TricrystalL2)),
        ofReal_mem_complexifyL2_domain x.2⟩
      simpa [LinearPMap.complexifyL2_ofReal, WithLp.complexification_re_inner,
        WithLp.complexification_norm_sq_eq, real_inner_comm] using hxC
  obtain ⟨γ₀, hγ₀⟩ := hT_lb
  refine ⟨γ₀ - 1, fun x ↦ ?_⟩
  have hx_ext : (x : TricrystalL2) ∈ (tricrystalLaplacianExt c lam).domain := by
    rw [tricrystalLaplacianExt_domain, ← kinkSchrodingerOp_domain c hc lam]; exact x.2
  have hT := hγ₀ ⟨(x : TricrystalL2), hx_ext⟩
  have hV := (abs_le.mp (inner_potentialCLM_norm_le (kinkPotential c hc lam)
    (aestronglyMeasurable_kinkPotential c hc lam) (kinkPotential_bound c hc lam)
    (abs_kinkPotential_le_one c hc lam) (x : TricrystalL2))).1
  have hvadd : kinkSchrodingerOp c hc lam =
      (potentialCLM (kinkPotential c hc lam) (aestronglyMeasurable_kinkPotential c hc lam)
        (kinkPotential_bound c hc lam)).toLinearMap +ᵥ tricrystalLaplacianExt c lam := by
    rw [kinkSchrodingerOp_def, tricrystalSchrodingerOp_eq_vadd]
  have hx_vadd : (x : TricrystalL2) ∈ ((potentialCLM (kinkPotential c hc lam)
      (aestronglyMeasurable_kinkPotential c hc lam)
      (kinkPotential_bound c hc lam)).toLinearMap +ᵥ tricrystalLaplacianExt c lam).domain :=
    (LinearPMap.vadd_domain _ (tricrystalLaplacianExt c lam)).symm ▸ hx_ext
  have hx_eq : kinkSchrodingerOp c hc lam x =
      potentialCLM (kinkPotential c hc lam) (aestronglyMeasurable_kinkPotential c hc lam)
        (kinkPotential_bound c hc lam) (x : TricrystalL2) +
        tricrystalLaplacianExt c lam ⟨(x : TricrystalL2), hx_ext⟩ := by
    rw [pmap_apply_eq_of_eq hvadd x.2 hx_vadd, LinearPMap.vadd_apply]; rfl
  rw [hx_eq, inner_add_right]
  rw [RCLike.re_to_real] at hT ⊢
  change (γ₀ - 1) * ‖(x : TricrystalL2)‖ ^ 2 ≤ _
  change γ₀ * ‖(x : TricrystalL2)‖ ^ 2 ≤ _ at hT
  linarith

theorem deficiencyIndexPlus_kinkSymSchrodingerOp_le_one (c : Fin 3 → ℝ) (hc : ∀ j, 0 < c j)
    (lam : ℝ) : (kinkSymSchrodingerOp c hc lam).complexifyL2.deficiencyIndexPlus ≤ (1 : ℕ) := by
  let w : TricrystalH2 := WithLp.toLp 2 fun j ↦ boundaryExt1D (c j) lam
  have hw_deriv : ∀ j, c j * halfLineH2Deriv (w j) 0 = 1 :=
    fun j ↦ (boundaryExt1D_zero (hc j).ne' lam).1
  have hw_val : ∀ j, c j * halfLineH2Val (w j) 0 = lam / 3 :=
    fun j ↦ (boundaryExt1D_zero (hc j).ne' lam).2
  have hw_dom : InTricrystalDeltaPrimeDom c lam w :=
    ⟨(hw_deriv 0).trans (hw_deriv 1).symm, (hw_deriv 1).trans (hw_deriv 2).symm, by
      simp only [Fin.sum_univ_three, hw_val, hw_deriv 0]; ring⟩
  let aL2 := tricrystalH2ToL2CLM w
  let aC : TricrystalL2C := WithLp.toLp 2 (Complexification.ofReal aL2)
  have haC_dom : aC ∈ (kinkSchrodingerOp c hc lam).complexifyL2.domain :=
    ofReal_mem_complexifyL2_domain ((kinkSchrodingerOp_domain c hc lam).symm ▸
      (mem_tricrystalDeltaPrimeDom_iff c lam _).mpr ⟨w, hw_dom, rfl⟩)
  have hreal_decomp : ∀ v ∈ tricrystalDeltaPrimeDom c lam,
      ∃ (v₀ : TricrystalL2) (t : ℝ), v₀ ∈ tricrystalSymDom c ∧ v = v₀ + t • aL2 := fun v hv ↦ by
    obtain ⟨u, hu, rfl⟩ := (mem_tricrystalDeltaPrimeDom_iff c lam v).mp hv
    let t := c 0 * halfLineH2Deriv (u 0) 0
    have hderiv_all : ∀ j : Fin 3, c j * halfLineH2Deriv (u j) 0 = t := fun j ↦ by
      fin_cases j; exacts [rfl, hu.1.symm, (hu.1.trans hu.2.1).symm]
    have hu₀_sym : InTricrystalSymDom c (u - t • w) := ⟨fun j ↦ by
      rw [PiLp.sub_apply, PiLp.smul_apply, TauCeti.Wkp.halfLineH2Deriv_sub,
        TauCeti.Wkp.halfLineH2Deriv_smul, mul_sub, hderiv_all j, mul_left_comm, hw_deriv j,
        mul_one, sub_self], by
      have hterm : ∀ j : Fin 3, c j * halfLineH2Val ((u - t • w) j) 0 =
          c j * halfLineH2Val (u j) 0 - t * (lam / 3) := fun j ↦ by
        rw [PiLp.sub_apply, PiLp.smul_apply, TauCeti.Wkp.halfLineH2Val_sub,
          TauCeti.Wkp.halfLineH2Val_smul, mul_sub, mul_left_comm, hw_val j]
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
        hu.2.2]
      dsimp only [t]; ring⟩
    exact ⟨tricrystalH2ToL2CLM (u - t • w), t, (mem_tricrystalSymDom_iff c _).mpr
      ⟨u - t • w, hu₀_sym, rfl⟩, by dsimp only [aL2]; rw [map_sub, map_smul, sub_add_cancel]⟩
  refine deficiencyIndexPlus_le_one_of_codim_one (dense_kinkSymSchrodingerOp_complexifyL2 c hc lam)
    (le_complexifyL2 (kinkSymSchrodingerOp_le c hc lam))
    (isSelfAdjoint_kinkSchrodingerOp_complexifyL2 c hc lam) ⟨aC, haC_dom⟩ fun x ↦ ?_
  have hx_mem := ((kinkSchrodingerOp c hc lam).mem_complexifyL2_domain _).mp x.2
  obtain ⟨vr, tr, hvr, _⟩ := hreal_decomp _ (kinkSchrodingerOp_domain c hc lam ▸ hx_mem.1)
  obtain ⟨vi, ti, hvi, _⟩ := hreal_decomp _ (kinkSchrodingerOp_domain c hc lam ▸ hx_mem.2)
  have hx₀_mem : WithLp.toLp 2 (⟨vr, vi⟩ : Complexification TricrystalL2) ∈
      (kinkSymSchrodingerOp c hc lam).complexifyL2.domain :=
    (LinearPMap.mem_complexifyL2_domain _ _).mpr
      ⟨(kinkSymSchrodingerOp_domain c hc lam).symm ▸ hvr,
        (kinkSymSchrodingerOp_domain c hc lam).symm ▸ hvi⟩
  refine ⟨⟨WithLp.toLp 2 ⟨vr, vi⟩, hx₀_mem⟩, ⟨tr, ti⟩, ?_⟩
  apply WithLp.ofLp_injective 2; apply Complexification.ext <;> simpa [aC]

private lemma isCompactOperator_kinkPotentialSubOne_tricrystalH1ToL2 (c : Fin 3 → ℝ)
    (hc : ∀ j, 0 < c j) (lam : ℝ) :
    IsCompactOperator ((potentialCLM (fun j x ↦ kinkPotential c hc lam j x - 1)
      (fun j ↦ (aestronglyMeasurable_kinkPotential c hc lam j).sub aestronglyMeasurable_const)
      (fun j ↦ ⟨2, Eventually.of_forall fun x ↦ by
        linarith [abs_sub (kinkPotential c hc lam j x) 1,
          abs_kinkPotential_le_one c hc lam j x, abs_one (α := ℝ)]⟩)).comp
      tricrystalH1ToL2CLM) := by
  let w : Fin 3 → ℝ → ℝ := fun j x ↦ kinkPotential c hc lam j x - 1
  have hwm : ∀ j, AEStronglyMeasurable (w j) (volume.restrict (Ioi 0)) :=
    fun j ↦ (aestronglyMeasurable_kinkPotential c hc lam j).sub aestronglyMeasurable_const
  have hwb : ∀ j, ∀ᵐ x ∂volume.restrict (Ioi 0), |w j x| ≤ 2 :=
      fun j ↦ Eventually.of_forall fun x ↦ by
    dsimp only [w]; linarith [abs_sub (kinkPotential c hc lam j x) 1,
      abs_kinkPotential_le_one c hc lam j x, abs_one (α := ℝ)]
  let W := potentialCLM w hwm fun j ↦ ⟨2, hwb j⟩
  let comp : Fin 3 → TricrystalH1 →L[ℝ] TricrystalL2 := fun j ↦
    (coordInclL2 j).comp (((potential1DCLM (w j) (hwm j) 2 zero_le_two (hwb j)).comp
      W1p.valueL).comp (PiLp.proj 2 (fun _ : Fin 3 ↦ HalfLineH1) j))
  have hsum : W.comp tricrystalH1ToL2CLM = ∑ j : Fin 3, comp j := by
    ext1 u; ext j : 1; apply Lp.ext
    have hcomp_val : ∀ k : Fin 3, (comp k u j : ℝ → ℝ) =ᵐ[volume.restrict (Ioi 0)]
        fun x ↦ if j = k then w j x * ((tricrystalH1ToL2CLM u j : HalfLineL2) : ℝ → ℝ) x else 0 :=
      fun k ↦ by
        simp only [comp, comp_apply, coordInclL2_apply]
        split_ifs with hjk
        · subst hjk
          let pj : TricrystalH1 →L[ℝ] HalfLineH1 := PiLp.proj 2 (fun _ : Fin 3 ↦ HalfLineH1) j
          filter_upwards [potential1DCLM_apply_ae (w j) (hwm j) 2 zero_le_two (hwb j)
            (W1p.valueL (pj u))] with x hx
          simpa only [W1p.valueL_apply, pj, PiLp.proj_apply, tricrystalH1ToL2CLM_apply] using hx
        · filter_upwards [ae_hl.mp (Lp.coeFn_zero ℝ 2 (volume.restrict (halfLineOpens : Set ℝ)))]
            with x hx
          rw [hx, Pi.zero_apply]
    have hsum_apply : ((∑ k : Fin 3, comp k) u j : HalfLineL2) =
        comp 0 u j + comp 1 u j + comp 2 u j := by simp [Fin.sum_univ_three, add_assoc]
    rw [comp_apply, hsum_apply]
    filter_upwards [ae_hl.mpr (potentialCLM_apply_ae w hwm _ (tricrystalH1ToL2CLM u) j),
      ae_hl.mp (Lp.coeFn_add (comp 0 u j + comp 1 u j) (comp 2 u j)),
      ae_hl.mp (Lp.coeFn_add (comp 0 u j) (comp 1 u j)),
      ae_hl.mpr (hcomp_val 0), ae_hl.mpr (hcomp_val 1), ae_hl.mpr (hcomp_val 2)] with
        x hxW ha1 ha2 hc0 hc1 hc2
    rw [hxW, ha1, Pi.add_apply, ha2, Pi.add_apply, hc0, hc1, hc2]
    fin_cases j <;> simp
  rw [hsum, Fin.sum_univ_three]
  have hcomp_cpt : ∀ j : Fin 3, IsCompactOperator (comp j) := fun j ↦ by
    have h1 := isCompactOperator_decayMul_halfLineH1ToL2 (w j) (hwm j) 2 zero_le_two (hwb j)
      (C := 4 * Real.exp (kinkShiftB c lam j / c j)) (a := 1 / c j)
      (by positivity) (div_pos one_pos (hc j)) <| (ae_restrict_mem measurableSet_Ioi).mono
        fun x hx ↦ by
          dsimp only [w]
          rw [kinkPotential_eq_cos_kinkComponent hc lam j (mem_Ioi.mp hx).le]
          exact abs_cos_kinkComponent_sub_one_le (kinkShiftB c lam j) x
    exact (h1.comp_clm (PiLp.proj 2 (fun _ : Fin 3 ↦ HalfLineH1) j)).clm_comp (coordInclL2 j)
  exact ((hcomp_cpt 0).add (hcomp_cpt 1)).add (hcomp_cpt 2)

/-- **Proposition `\ref{1crystal}` (essential spectrum of `W_λ`)**: for every `λ : ℝ`,
`σ_ess((W_λ)_ℂ) = [1, ∞)`. -/
theorem nonDiscreteSpectrum_kinkSchrodingerOp (c : Fin 3 → ℝ) (hc : ∀ j, 0 < c j) (lam : ℝ) :
    (kinkSchrodingerOp c hc lam).complexifyL2.nonDiscreteSpectrum =
      Complex.ofReal '' Ici (1 : ℝ) := by
  obtain ⟨γ, hγ⟩ := kinkSchrodingerOp_hasLowerBound c hc lam
  let α : ℝ := max 2 (max (Real.sqrt (max 0 (2 - γ))) (|lam|⁻¹ * (∑ j : Fin 3, |c j|) + 2))
  have hα_pos : 0 < α := by positivity
  have hden : lam * α + ∑ j : Fin 3, |c j| ≠ 0 := by
    by_cases hlam0 : lam = 0
    · rw [hlam0, zero_mul, zero_add]
      exact (Finset.sum_pos (fun j _ ↦ abs_pos.mpr (hc j).ne') Finset.univ_nonempty).ne'
    · have hα_ge : |lam|⁻¹ * (∑ j : Fin 3, |c j|) + 2 ≤ α :=
        (le_max_right _ _).trans (le_max_right _ _)
      have hpos : 0 < |lam| := abs_pos.mpr hlam0
      have hmul : ∑ j : Fin 3, |c j| + 2 * |lam| ≤ |lam| * α := by
        calc ∑ j : Fin 3, |c j| + 2 * |lam|
            = |lam| * (|lam|⁻¹ * (∑ j : Fin 3, |c j|) + 2) := by field_simp [hpos.ne']
          _ ≤ |lam| * α := mul_le_mul_of_nonneg_left hα_ge hpos.le
      intro h0
      have h2 := congrArg abs (eq_neg_of_add_eq_zero_left h0)
      rw [abs_mul, abs_of_pos hα_pos, abs_neg,
        abs_of_nonneg (Finset.sum_nonneg fun j _ ↦ abs_nonneg (c j))] at h2
      linarith
  let z : ℂ := ((1 - α ^ 2 : ℝ) : ℂ)
  let W_C := (kinkSchrodingerOp c hc lam).complexifyL2
  let T_C := (tricrystalLaplacianExt c lam).complexifyL2
  let T_shift := T_C.subScalar (-1 : ℂ)
  have hα_sq_ge : 2 - γ ≤ α ^ 2 := by
    have h1 : Real.sqrt (max 0 (2 - γ)) ≤ α := (le_max_left _ _).trans (le_max_right _ _)
    calc 2 - γ ≤ max 0 (2 - γ) := le_max_right _ _
      _ = (Real.sqrt (max 0 (2 - γ))) ^ 2 := (Real.sq_sqrt (le_max_left _ _)).symm
      _ ≤ α ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
  have hz_lt : 1 - α ^ 2 < γ := by linarith [hα_sq_ge]
  have hz_L : z ∈ W_C.resolventSet :=
    LinearPMap.HasLowerBound.ofReal_mem_resolventSet (complexifyL2_hasLowerBound hγ)
      (isSelfAdjoint_kinkSchrodingerOp_complexifyL2 c hc lam) hz_lt
  have hR_ext := isResolventAt_tricrystalLaplacianExt c (fun j ↦ (hc j).ne') lam α hα_pos hden
  have hz_eq : z + (-1 : ℂ) = ((-(α ^ 2) : ℝ) : ℂ) := by dsimp only [z]; push_cast; ring
  have hz_T : z + (-1 : ℂ) ∈ T_C.resolventSet :=
    hz_eq ▸ (isResolventAt_complexifyL2_ofReal hR_ext).mem_resolventSet
  have hz_S : z ∈ T_shift.resolventSet :=
    (TauCeti.LinearPMap.mem_resolventSet_subScalar_iff (A := T_C) (omega := (-1 : ℂ))).mpr hz_T
  let W : TricrystalL2 →L[ℝ] TricrystalL2 := potentialCLM
    (fun j x ↦ kinkPotential c hc lam j x - 1)
    (fun j ↦ (aestronglyMeasurable_kinkPotential c hc lam j).sub aestronglyMeasurable_const)
    (fun j ↦ ⟨2, Eventually.of_forall fun x ↦ by
      linarith [abs_sub (kinkPotential c hc lam j x) 1,
        abs_kinkPotential_le_one c hc lam j x, abs_one (α := ℝ)]⟩)
  have hS_res : T_shift.resolvent z =
      (-tricrystalExtResolventCLM c (fun j ↦ (hc j).ne') lam α hα_pos).complexifyL2 := by
    rw [TauCeti.LinearPMap.resolvent_subScalar hz_T, hz_eq]
    exact LinearPMap.resolvent_eq_of_isResolventAt (isResolventAt_complexifyL2_ofReal hR_ext)
  have hdiff : W_C.resolvent z - T_shift.resolvent z =
      W_C.resolvent z ∘L (W ∘L (-tricrystalExtResolventCLM c (fun j ↦ (hc j).ne') lam α
        hα_pos)).complexifyL2 := by
    have hV_eq : potentialCLM (kinkPotential c hc lam)
          (aestronglyMeasurable_kinkPotential c hc lam) (kinkPotential_bound c hc lam) =
        W + ContinuousLinearMap.id ℝ TricrystalL2 := by
      ext1 g; ext j : 1; apply Lp.ext
      filter_upwards [potentialCLM_apply_ae (kinkPotential c hc lam) _ _ g j,
        ae_hl.mp (Lp.coeFn_add (W g j) (g j)),
        potentialCLM_apply_ae (fun j x ↦ kinkPotential c hc lam j x - 1) _ _ g j]
          with x hx1 hadd hx2
      rw [hx1, add_apply, id_apply, PiLp.add_apply, hadd, Pi.add_apply, hx2]; ring
    have hWc : W_C = (W.complexifyL2 + ContinuousLinearMap.id ℂ TricrystalL2C).toLinearMap +ᵥ
        T_C := by
      have hW_real : kinkSchrodingerOp c hc lam =
          (W + ContinuousLinearMap.id ℝ TricrystalL2).toLinearMap +ᵥ
            tricrystalLaplacianExt c lam := by
        rw [kinkSchrodingerOp_def, tricrystalSchrodingerOp_eq_vadd, hV_eq]
      dsimp only [W_C, T_C]
      rw [hW_real, complexifyL2_vadd, ContinuousLinearMap.complexifyL2_add,
        ContinuousLinearMap.complexifyL2_id]
    ext1 y; rw [sub_apply, comp_apply, complexifyL2_comp, comp_apply, ← hS_res]
    let u := T_shift.resolvent z y
    have hu_S : u ∈ T_shift.domain := LinearPMap.resolvent_mem_domain hz_S y
    have hu_T : u ∈ T_C.domain := by rwa [LinearPMap.subScalar_domain] at hu_S
    have hu_W : u ∈ W_C.domain := by rw [hWc, LinearPMap.vadd_domain]; exact hu_T
    have hu_vadd : u ∈ ((W.complexifyL2 + ContinuousLinearMap.id ℂ TricrystalL2C).toLinearMap +ᵥ
        T_C).domain := by rw [LinearPMap.vadd_domain]; exact hu_T
    have hW_eq : W_C ⟨u, hu_W⟩ = T_shift ⟨u, hu_S⟩ + W.complexifyL2 u := by
      have hW' : W_C ⟨u, hu_W⟩ = W.complexifyL2 u + u + T_C ⟨u, hu_T⟩ := by
        rw [pmap_apply_eq_of_eq hWc hu_W hu_vadd, LinearPMap.vadd_apply, coe_coe, add_apply,
          id_apply]
      have hS' : T_shift ⟨u, hu_S⟩ = u + T_C ⟨u, hu_T⟩ := by
        rw [LinearPMap.subScalar_apply, neg_one_smul, sub_neg_eq_add, add_comm]
      rw [hW', hS']; abel
    have hsmul_u : z • u - T_shift ⟨u, hu_S⟩ = y := LinearPMap.smul_sub_apply_resolvent hz_S y
    have hres_u : W_C.resolvent z (z • u - W_C ⟨u, hu_W⟩) = u :=
      LinearPMap.resolvent_smul_sub_apply hz_L ⟨u, hu_W⟩
    rw [show z • u - W_C ⟨u, hu_W⟩ = y - W.complexifyL2 u by rw [hW_eq, ← sub_sub, hsmul_u],
      map_sub] at hres_u
    change W_C.resolvent z y - W_C.resolvent z (W.complexifyL2 u) = u at hres_u
    dsimp only [u] at hres_u ⊢
    rw [sub_eq_iff_eq_add]; rw [sub_eq_iff_eq_add] at hres_u; rw [hres_u, add_comm]
  let ψL2 := tricrystalH2ToL2CLM (tricrystalExtHomogH2 c (fun j ↦ (hc j).ne') α hα_pos)
  let denom := α * (lam * α + ∑ j : Fin 3, |c j|)
  let R_neu := tricrystalNeumannResolventCLM c (fun j ↦ (hc j).ne') α hα_pos
  let R_rk1 : TricrystalL2 →L[ℝ] TricrystalL2 := ((-denom⁻¹) • innerSL ℝ ψL2).smulRight ψL2
  have hK_real : IsCompactOperator (W ∘L (-tricrystalExtResolventCLM c (fun j ↦ (hc j).ne') lam α
      hα_pos)) := by
    have hdecomp : (-tricrystalExtResolventCLM c (fun j ↦ (hc j).ne') lam α hα_pos) =
        (-R_neu) + (-R_rk1) := by
      dsimp only [R_neu, R_rk1, ψL2, denom]; rw [tricrystalExtResolventCLM_eq, neg_add]
    have hneu_cpt : IsCompactOperator (W ∘L (-R_neu)) := by
      have hfac : W ∘L (-R_neu) = (W ∘L tricrystalH1ToL2CLM) ∘L
          (-(tricrystalH2ToH1CLM ∘L tricrystalNeumannResolventH2CLM c (fun j ↦ (hc j).ne') α
            hα_pos)) := by
        ext1 x; simp only [comp_apply, neg_apply, map_neg]
        congr 1; exact congrArg W (by
          have h12 : ∀ u : TricrystalH2, tricrystalH1ToL2CLM (tricrystalH2ToH1CLM u) =
              tricrystalH2ToL2CLM u := fun u ↦ by
            ext j : 1; rw [tricrystalH1ToL2CLM_apply, tricrystalH2ToH1CLM_apply,
              tricrystalH2ToL2CLM_apply, TauCeti.Wkp.halfLineH2ValueL_apply]
          rw [h12]
          exact tricrystalNeumannResolventCLM_apply _ _ _ _ x)
      rw [hfac]
      exact (isCompactOperator_kinkPotentialSubOne_tricrystalH1ToL2 c hc lam).comp_clm _
    have hrk1_cpt : IsCompactOperator (W ∘L (-R_rk1)) := by
      have hrange : LinearMap.range ((W ∘L (-R_rk1) : TricrystalL2 →L[ℝ] TricrystalL2) :
          TricrystalL2 →ₗ[ℝ] TricrystalL2) ≤ Submodule.span ℝ {W ψL2} := by
        rintro _ ⟨x, rfl⟩
        refine Submodule.mem_span_singleton.mpr ⟨denom⁻¹ * ⟪ψL2, x⟫_ℝ, ?_⟩
        simp only [coe_coe, comp_apply, neg_apply, R_rk1, smulRight_apply, smul_apply,
          innerSL_apply_apply, map_smul, neg_smul, neg_neg, smul_eq_mul]
      have : FiniteDimensional ℝ (Submodule.span ℝ {W ψL2}) :=
        FiniteDimensional.span_of_finite ℝ (Set.finite_singleton _)
      have : FiniteDimensional ℝ (LinearMap.range ((W ∘L (-R_rk1) :
          TricrystalL2 →L[ℝ] TricrystalL2) : TricrystalL2 →ₗ[ℝ] TricrystalL2)) :=
        Submodule.finiteDimensional_of_le hrange
      exact (LinearMap.hasFiniteRange_iff_range.mpr
        (Module.Finite.iff_fg.mp inferInstance)).isCompactOperator
    rw [hdecomp, comp_add]; exact hneu_cpt.add hrk1_cpt
  have hK_C : IsCompactOperator (W_C.resolvent z - T_shift.resolvent z) :=
    hdiff ▸ (isCompactOperator_complexifyL2_self hK_real).clm_comp _
  have hW_SA := isSelfAdjoint_kinkSchrodingerOp_complexifyL2 c hc lam
  have hT_SA := isSelfAdjoint_tricrystalLaplacianExt_complexifyL2 c (fun j ↦ (hc j).ne') lam
  have hS_SA : IsSelfAdjoint T_shift := by
    simpa only [T_shift, Complex.ofReal_neg, Complex.ofReal_one] using
      LinearPMap.isSelfAdjoint_subScalar_ofReal hT_SA (-1)
  rw [hW_SA.nonDiscreteSpectrum_eq_of_isCompactOperator_resolvent_sub hS_SA hz_L hz_S hK_C,
    nonDiscreteSpectrum_subScalar_neg_one hT_SA,
    nonDiscreteSpectrum_tricrystalLaplacianExt c (fun j ↦ (hc j).ne') lam]
  ext μ; simp only [mem_image, mem_Ici]
  exact ⟨fun ⟨_, ⟨r, hr, rfl⟩, hμ⟩ ↦ ⟨r + 1, by linarith, by rw [← hμ]; push_cast; ring⟩,
    fun ⟨r, hr, hμ⟩ ↦ ⟨((r - 1 : ℝ) : ℂ), ⟨r - 1, by linarith, rfl⟩,
      by rw [← hμ]; push_cast; ring⟩⟩

/-! ### 2. Kernel of `W_λ` (`Proposition \ref{1crystal}`) -/

lemma kinkComponentDerivH2_boundary (c : Fin 3 → ℝ) (hc : ∀ j, 0 < c j) {lam : ℝ}
    (hlam : lam < -(∑ j : Fin 3, c j)) (j : Fin 3) :
    let ψ := kinkComponentDerivH2 (hc j) (kinkShiftB c lam j)
    let y := kinkShiftY c lam
    halfLineH2Val ψ 0 < 0 ∧
      c j * halfLineH2Val ψ 0 = -4 * y / (1 + y ^ 2) ∧
      c j ^ 2 * halfLineH2Deriv ψ 0 = 4 * y * (1 - y ^ 2) / (1 + y ^ 2) ^ 2 := by
  dsimp only
  have hy_pos : 0 < kinkShiftY c lam := kinkShiftY_pos hc hlam
  have hE : Real.exp (kinkShiftB c lam j / c j) = kinkShiftY c lam := by
    rw [kinkShiftB_def, mul_div_cancel_left₀ _ (hc j).ne', Real.exp_log hy_pos]
  have hval0 : halfLineH2Val (kinkComponentDerivH2 (hc j) (kinkShiftB c lam j)) 0 =
      kinkComponentDeriv (c j) (kinkShiftB c lam j) 0 :=
    halfLineH2Val_kinkComponentDerivH2 (hc j) _ le_rfl
  refine ⟨hval0 ▸ kinkComponentDeriv_neg (hc j) _ 0, ?_, ?_⟩
  · rw [hval0, mul_kinkComponentDeriv_zero (hc j).ne', hE]
  · have hE0 : Real.exp (-(0 - kinkShiftB c lam j) / c j) = kinkShiftY c lam := by
      rw [zero_sub, neg_neg, hE]
    rw [halfLineH2Deriv_kinkComponentDerivH2 (hc j) _ le_rfl, kinkComponentSecondDeriv_eq, hE0]
    field_simp [(hc j).ne']

lemma kink_ode_ker_eq {c : Fin 3 → ℝ} (hc : ∀ j, 0 < c j) {lam : ℝ} {u : TricrystalH2}
    (hode : potentialCLM (kinkPotential c hc lam) (aestronglyMeasurable_kinkPotential c hc lam)
      (kinkPotential_bound c hc lam) (tricrystalH2ToL2CLM u) + tricrystalSecondDerivCLM c u = 0) :
    ∃ α : Fin 3 → ℝ, ∀ j : Fin 3,
      u j = α j • kinkComponentDerivH2 (hc j) (kinkShiftB c lam j) := by
  let ψ : Fin 3 → HalfLineH2 := fun j ↦ kinkComponentDerivH2 (hc j) (kinkShiftB c lam j)
  have hψ_ode : ∀ j : Fin 3, halfLineH2SecondDeriv (ψ j) =ᵐ[volume.restrict (Ioi 0)]
      fun x ↦ (Real.cos (kinkComponent (c j) (kinkShiftB c lam j) x) / c j ^ 2) *
        halfLineH2Val (ψ j) x := fun j ↦ by
    filter_upwards [halfLineH2SecondDeriv_kinkComponentDerivH2_ae (hc j) (kinkShiftB c lam j),
      ae_restrict_mem measurableSet_Ioi] with x h2 hx
    rw [h2, halfLineH2Val_kinkComponentDerivH2 (hc j) _ (mem_Ioi.mp hx).le]; ring
  have hu_ode : ∀ j : Fin 3, halfLineH2SecondDeriv (u j) =ᵐ[volume.restrict (Ioi 0)]
      fun x ↦ (Real.cos (kinkComponent (c j) (kinkShiftB c lam j) x) / c j ^ 2) *
        halfLineH2Val (u j) x := fun j ↦ by
    have hcomp := congrArg (fun f : TricrystalL2 ↦ f j) hode
    rw [PiLp.add_apply, PiLp.zero_apply, tricrystalSecondDerivCLM_apply] at hcomp
    have hval := TauCeti.Wkp.halfLineH2ValueL_apply (u j) ▸
      W1p.value_ae_eq_halfLineEval (TauCeti.Wkp.halfLineH2ToH1L (u j))
    filter_upwards [ae_hl.mp (Lp.ext_iff.mp hcomp),
      ae_hl.mp (Lp.coeFn_add (potentialCLM (kinkPotential c hc lam) _ _
        (tricrystalH2ToL2CLM u) j) ((-(c j ^ 2)) • halfLineH2SecondDerivL (u j))),
      ae_hl.mp (Lp.coeFn_smul (-(c j ^ 2)) (halfLineH2SecondDerivL (u j))),
      ae_hl.mp (Lp.coeFn_zero ℝ 2 (volume.restrict (halfLineOpens : Set ℝ))),
      potentialCLM_apply_ae (kinkPotential c hc lam) _ _ (tricrystalH2ToL2CLM u) j, hval,
      ae_restrict_mem measurableSet_Ioi] with x hx0 hadd hsm hz hpot hv hx
    rw [hadd, Pi.add_apply, hsm, Pi.smul_apply, smul_eq_mul, hz, Pi.zero_apply, hpot,
      tricrystalH2ToL2CLM_apply, hv, ← TauCeti.Wkp.halfLineH2Val_def,
      kinkPotential_eq_cos_kinkComponent hc lam j (mem_Ioi.mp hx).le] at hx0
    change Real.cos (kinkComponent (c j) (kinkShiftB c lam j) x) * halfLineH2Val (u j) x +
      -c j ^ 2 * halfLineH2SecondDeriv (u j) x = 0 at hx0
    have hc0 := (hc j).ne'; field_simp [hc0]; linarith
  refine ⟨fun j ↦ halfLineH2Val (u j) 0 / halfLineH2Val (ψ j) 0, fun j ↦ ?_⟩
  let α := halfLineH2Val (u j) 0 / halfLineH2Val (ψ j) 0
  let w : HalfLineH2 := u j - α • ψ j
  have hψ0 : halfLineH2Val (ψ j) 0 < 0 := by
    rw [halfLineH2Val_kinkComponentDerivH2 (hc j) _ le_rfl]
    exact kinkComponentDeriv_neg (hc j) _ 0
  have hw0 : halfLineH2Val w 0 = 0 := by
    dsimp only [w, α]; rw [TauCeti.Wkp.halfLineH2Val_sub, TauCeti.Wkp.halfLineH2Val_smul,
      div_mul_cancel₀ _ hψ0.ne, sub_self]
  have hw_ode : halfLineH2SecondDeriv w =ᵐ[volume.restrict (Ioi 0)]
      fun x ↦ (Real.cos (kinkComponent (c j) (kinkShiftB c lam j) x) / c j ^ 2) *
        halfLineH2Val w x := by
    have hsub : halfLineH2SecondDeriv w =ᵐ[volume.restrict (Ioi 0)]
        fun x ↦ halfLineH2SecondDeriv (u j) x - α * halfLineH2SecondDeriv (ψ j) x := by
      have hL : (halfLineH2SecondDerivL (u j - α • ψ j) : HalfLineL2) =
          halfLineH2SecondDerivL (u j) - α • halfLineH2SecondDerivL (ψ j) := by
        rw [map_sub, map_smul]
      filter_upwards [ae_hl.mp (Lp.ext_iff.mp hL),
        ae_hl.mp (Lp.coeFn_sub (halfLineH2SecondDerivL (u j)) (α • halfLineH2SecondDerivL (ψ j))),
        ae_hl.mp (Lp.coeFn_smul α (halfLineH2SecondDerivL (ψ j)))] with x hx hs1 hs2
      exact hx.trans (by rw [hs1, Pi.sub_apply, hs2, Pi.smul_apply, smul_eq_mul]; rfl)
    filter_upwards [hsub, hu_ode j, hψ_ode j] with x hwx hu_x hψ_x
    rw [hwx, hu_x, hψ_x, TauCeti.Wkp.halfLineH2Val_sub, TauCeti.Wkp.halfLineH2Val_smul]; ring
  have hgreen := integral_halfLine_sturm_green w (ψ j)
  have hzero : ∫ x in Ioi (0 : ℝ), (-halfLineH2SecondDeriv w x * halfLineH2Val (ψ j) x +
      halfLineH2Val w x * halfLineH2SecondDeriv (ψ j) x) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hw_ode, hψ_ode j] with x hw1 hψ1
    simp only [Pi.zero_apply]; rw [hw1, hψ1]; ring
  rw [hzero, hw0, zero_mul, sub_zero] at hgreen
  have hwd0 : halfLineH2Deriv w 0 = 0 := (mul_eq_zero.mp hgreen.symm).resolve_right hψ0.ne
  have hloc : ∀ R : ℝ, 0 < R →
      IntegrableOn (fun x ↦ Real.cos (kinkComponent (c j) (kinkShiftB c lam j) x) /
        c j ^ 2) (Ioo 0 R) volume := fun R _ ↦ by
    have hc_cont : ContinuousOn
        (fun x ↦ Real.cos (kinkComponent (c j) (kinkShiftB c lam j) x) / c j ^ 2) (Icc 0 R) :=
      ((Real.continuous_cos.comp (continuous_kinkComponent _ _)).div_const _).continuousOn
    exact (hc_cont.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  exact sub_eq_zero.mp (eq_zero_of_ae_secondDeriv_eq_mul_halfLine hloc hw_ode hw0 hwd0)

private lemma kink_ker_det_pos (c : Fin 3 → ℝ) (hc : ∀ j, 0 < c j) {lam : ℝ}
    (hlam : lam < -(∑ j : Fin 3, c j)) :
    let y := kinkShiftY c lam
    0 < (c 0 + c 1 + c 2) * (1 + y ^ 2) + lam * (1 - y ^ 2) := by
  dsimp only
  set y := kinkShiftY c lam
  have hy : 0 < y := kinkShiftY_pos hc hlam
  have hEq := kinkShift_eq hc hlam
  rw [kinkShiftRatio_def, Fin.sum_univ_three] at hEq
  have hid : (c 0 + c 1 + c 2) * (1 + y ^ 2) + lam * (1 - y ^ 2) =
      (c 0 + c 1 + c 2) * y * (1 + y ^ 2) *
        (1 / y + ((y ^ 2 - 1) / y ^ 2) * Real.arctan y) := by
    have hlam_eq : lam = -(((1 + y ^ 2) / y) * Real.arctan y * (c 0 + c 1 + c 2)) := by
      linarith
    rw [hlam_eq]; field_simp [hy.ne']; ring
  rw [hid]
  exact mul_pos (mul_pos (mul_pos (by linarith [hc 0, hc 1, hc 2]) hy) (by positivity))
    (kinkShiftRatio_deriv_pos hy)

lemma kinkSchrodinger_real_ker_eq_bot (c : Fin 3 → ℝ) (hc : ∀ j, 0 < c j) {lam : ℝ}
    (hlam : lam < -(∑ j : Fin 3, c j)) (hne : lam ≠ -(Real.pi / 2) * (∑ j : Fin 3, c j))
    {x : (kinkSchrodingerOp c hc lam).domain} (hx : kinkSchrodingerOp c hc lam x = 0) :
    (x : TricrystalL2) = 0 := by
  have hx_mem : (x : TricrystalL2) ∈ tricrystalDeltaPrimeDom c lam := by
    rw [← kinkSchrodingerOp_domain c hc lam]; exact x.2
  obtain ⟨u, hu, hu_eq⟩ := (mem_tricrystalDeltaPrimeDom_iff c lam _).mp hx_mem
  have hxm : tricrystalH2ToL2CLM u ∈ (kinkSchrodingerOp c hc lam).domain := hu_eq.symm ▸ x.2
  have hode : potentialCLM (kinkPotential c hc lam) (aestronglyMeasurable_kinkPotential c hc lam)
        (kinkPotential_bound c hc lam) (tricrystalH2ToL2CLM u) +
      tricrystalSecondDerivCLM c u = 0 := by
    rw [← kinkSchrodingerOp_apply hxm,
      show (⟨tricrystalH2ToL2CLM u, hxm⟩ : (kinkSchrodingerOp c hc lam).domain) = x from
        Subtype.ext hu_eq]
    exact hx
  obtain ⟨α, hα⟩ := kink_ode_ker_eq hc hode
  set y := kinkShiftY c lam
  have hy : 0 < y := kinkShiftY_pos hc hlam
  have hy_ne1 : y ≠ 1 := fun hy1 ↦ hne <| by
    have hEq := kinkShift_eq hc hlam
    change kinkShiftRatio y * ∑ j : Fin 3, c j = -lam at hEq
    rw [hy1, kinkShiftRatio_one] at hEq
    linarith
  have h1my2 : 1 - y ^ 2 ≠ 0 := fun h0 ↦ hy_ne1 <| by nlinarith [sq_nonneg (y - 1)]
  have hderiv_j : ∀ j : Fin 3,
      c j * halfLineH2Deriv (u j) 0 = (α j / c j) * (4 * y * (1 - y ^ 2) / (1 + y ^ 2) ^ 2) :=
    fun j ↦ by
      rw [hα j, TauCeti.Wkp.halfLineH2Deriv_smul]
      have hb := (kinkComponentDerivH2_boundary c hc hlam j).2.2
      have hcj := (hc j).ne'
      calc c j * (α j * halfLineH2Deriv (kinkComponentDerivH2 (hc j) _) 0)
          = (α j / c j) * (c j ^ 2 * halfLineH2Deriv (kinkComponentDerivH2 (hc j) _) 0) := by
              field_simp [hcj]
        _ = (α j / c j) * (4 * y * (1 - y ^ 2) / (1 + y ^ 2) ^ 2) := by rw [hb]
  have hden_ne : 4 * y * (1 - y ^ 2) / (1 + y ^ 2) ^ 2 ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero four_ne_zero hy.ne') h1my2) (by positivity)
  have hratio : ∀ j : Fin 3, α j = (α 0 / c 0) * c j := fun j ↦ by
    have hdj : c j * halfLineH2Deriv (u j) 0 = c 0 * halfLineH2Deriv (u 0) 0 := by
      fin_cases j; exacts [rfl, hu.1.symm, (hu.1.trans hu.2.1).symm]
    rw [hderiv_j j, hderiv_j 0] at hdj
    have heq := mul_right_cancel₀ hden_ne hdj
    field_simp [(hc j).ne'] at heq ⊢; linarith
  have hkirch := hu.2.2
  have hval_j : ∀ j : Fin 3,
      c j * halfLineH2Val (u j) 0 = (α 0 / c 0) * c j * (-4 * y / (1 + y ^ 2)) := fun j ↦ by
    rw [hα j, TauCeti.Wkp.halfLineH2Val_smul, hratio j, mul_left_comm,
      (kinkComponentDerivH2_boundary c hc hlam j).2.1]
  simp_rw [hval_j, hderiv_j 0] at hkirch
  have hprod : (α 0 / c 0) * (-4 * y / (1 + y ^ 2) ^ 2) *
      ((c 0 + c 1 + c 2) * (1 + y ^ 2) + lam * (1 - y ^ 2)) = 0 := by
    rw [Fin.sum_univ_three] at hkirch
    have hden : (1 + y ^ 2) ^ 2 ≠ 0 := by positivity
    calc (α 0 / c 0) * (-4 * y / (1 + y ^ 2) ^ 2) *
          ((c 0 + c 1 + c 2) * (1 + y ^ 2) + lam * (1 - y ^ 2))
        = (α 0 / c 0 * c 0 * (-4 * y / (1 + y ^ 2)) +
            α 0 / c 0 * c 1 * (-4 * y / (1 + y ^ 2)) +
            α 0 / c 0 * c 2 * (-4 * y / (1 + y ^ 2))) -
          lam * (α 0 / c 0 * (4 * y * (1 - y ^ 2) / (1 + y ^ 2) ^ 2)) := by
            field_simp [hden]; ring
      _ = 0 := sub_eq_zero.mpr hkirch
  have hfac1 : -4 * y / (1 + y ^ 2) ^ 2 ≠ 0 :=
    div_ne_zero (mul_ne_zero (neg_ne_zero.mpr four_ne_zero) hy.ne') (by positivity)
  have hα0 : α 0 / c 0 = 0 :=
    (mul_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right
      (kink_ker_det_pos c hc hlam).ne')).resolve_right hfac1
  have hu0 : u = 0 := by
    ext j : 1; rw [PiLp.zero_apply, hα j, hratio j, hα0, zero_mul, zero_smul]
  rw [← hu_eq, hu0, map_zero]

/-- **Proposition `\ref{1crystal}` (trivial kernel)**: for `λ < -∑ c_j`, `λ ≠ -(π/2) ∑ c_j`,
`ker((W_λ)_ℂ) = ⊥`. -/
theorem kinkSchrodinger_ker_eq_bot (c : Fin 3 → ℝ) (hc : ∀ j, 0 < c j) {lam : ℝ}
    (hlam : lam < -(∑ j : Fin 3, c j)) (hne : lam ≠ -(Real.pi / 2) * ∑ j : Fin 3, c j) :
    LinearMap.ker ((kinkSchrodingerOp c hc lam).complexifyL2.smulSub 0) = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro x hx
  rw [LinearMap.mem_ker, LinearPMap.smulSub_apply, zero_smul, zero_sub, neg_eq_zero] at hx
  have hx_mem := ((kinkSchrodingerOp c hc lam).mem_complexifyL2_domain _).mp x.2
  have hre := kinkSchrodinger_real_ker_eq_bot c hc hlam hne
    (x := ⟨(x : TricrystalL2C).ofLp.re, hx_mem.1⟩)
    (by
      have h := congrArg (fun z : TricrystalL2C ↦ z.ofLp.re) hx
      simpa only [LinearPMap.complexifyL2_apply_re, WithLp.ofLp_zero, Complexification.zero_re]
        using h)
  have him := kinkSchrodinger_real_ker_eq_bot c hc hlam hne
    (x := ⟨(x : TricrystalL2C).ofLp.im, hx_mem.2⟩)
    (by
      have h := congrArg (fun z : TricrystalL2C ↦ z.ofLp.im) hx
      simpa only [LinearPMap.complexifyL2_apply_im, WithLp.ofLp_zero, Complexification.zero_im]
        using h)
  exact Subtype.ext (WithLp.ofLp_injective 2 (Complexification.ext hre him))

theorem kinkSchrodinger_notMem_pointSpectrum_zero (c : Fin 3 → ℝ) (hc : ∀ j, 0 < c j) {lam : ℝ}
    (hlam : lam < -(∑ j : Fin 3, c j)) (hne : lam ≠ -(Real.pi / 2) * ∑ j : Fin 3, c j) :
    (0 : ℂ) ∉ (kinkSchrodingerOp c hc lam).complexifyL2.pointSpectrum := by
  rintro ⟨x, hx0, hWx⟩
  have hx_ker : x ∈ LinearMap.ker ((kinkSchrodingerOp c hc lam).complexifyL2.smulSub 0) := by
    rw [LinearMap.mem_ker, LinearPMap.smulSub_apply, hWx, zero_smul, sub_self]
  rw [kinkSchrodinger_ker_eq_bot c hc hlam hne] at hx_ker
  exact hx0 (congrArg Subtype.val hx_ker)

/-- **Proposition `\ref{1crystal}` (kernel dimension `2` at threshold)**: at
`λ = -(π/2) ∑ c_j`, `dim ker((W_λ)_ℂ) = 2`. -/
theorem kinkSchrodinger_ker_finrank_eq_two (c : Fin 3 → ℝ) (hc : ∀ j, 0 < c j) :
    Module.finrank ℂ (LinearMap.ker ((kinkSchrodingerOp c hc
      (-(Real.pi / 2) * ∑ j : Fin 3, c j)).complexifyL2.smulSub 0)) = 2 := by
  set lam := -(Real.pi / 2) * ∑ j : Fin 3, c j
  set W := kinkSchrodingerOp c hc lam
  set ψ : Fin 3 → HalfLineH2 := fun j ↦ kinkComponentDerivH2 (hc j) (kinkShiftB c lam j)
  have hlam_lt : lam < -(∑ j : Fin 3, c j) := by
    have hsum : 0 < ∑ j : Fin 3, c j := Finset.sum_pos (fun j _ ↦ hc j) Finset.univ_nonempty
    dsimp only [lam]
    nlinarith [Real.pi_gt_three]
  have hy1 : kinkShiftY c lam = 1 := by
    have hsum : c 0 + c 1 + c 2 ≠ 0 := by linarith [hc 0, hc 1, hc 2]
    rw [kinkShiftY_def]
    dsimp only [lam]
    rw [Fin.sum_univ_three,
      show -(-(Real.pi / 2) * (c 0 + c 1 + c 2)) / (c 0 + c 1 + c 2) =
        Real.pi / 2 by field_simp [hsum], invKinkShift_pi_div_two]
  have hψ0_neg : ∀ j, halfLineH2Val (ψ j) 0 < 0 :=
    fun j ↦ (kinkComponentDerivH2_boundary c hc hlam_lt j).1
  have hψd0 : ∀ j, halfLineH2Deriv (ψ j) 0 = 0 := fun j ↦ by
    have hb := (kinkComponentDerivH2_boundary c hc hlam_lt j).2.2
    rw [hy1, one_pow, sub_self, mul_zero, zero_div, mul_eq_zero] at hb
    exact hb.resolve_left (pow_ne_zero 2 (hc j).ne')
  have hψval0 : ∀ j, c j * halfLineH2Val (ψ j) 0 = -2 := fun j ↦ by
    have hb := (kinkComponentDerivH2_boundary c hc hlam_lt j).2.1
    rw [hy1] at hb; norm_num at hb; exact hb
  have hbasis_vec : ∀ α : Fin 3 → ℝ, α 0 + α 1 + α 2 = 0 →
      let wH2 : TricrystalH2 := WithLp.toLp 2 fun j ↦ α j • ψ j
      tricrystalH2ToL2CLM wH2 ∈ W.domain ∧
        ∀ hx : tricrystalH2ToL2CLM wH2 ∈ W.domain, W ⟨tricrystalH2ToL2CLM wH2, hx⟩ = 0 := by
    intro α hsum wH2
    have hdom : tricrystalH2ToL2CLM wH2 ∈ W.domain := by
      rw [kinkSchrodingerOp_domain, mem_tricrystalDeltaPrimeDom_iff]
      refine ⟨wH2, ?_, rfl⟩
      have hd : ∀ j : Fin 3, c j * halfLineH2Deriv (wH2 j) 0 = 0 := fun j ↦ by
        change c j * halfLineH2Deriv (α j • ψ j) 0 = 0
        rw [TauCeti.Wkp.halfLineH2Deriv_smul, hψd0 j, mul_zero, mul_zero]
      refine ⟨(hd 0).trans (hd 1).symm, (hd 1).trans (hd 2).symm, ?_⟩
      rw [hd 0, mul_zero, Fin.sum_univ_three]
      have hv : ∀ j : Fin 3, c j * halfLineH2Val (wH2 j) 0 = -2 * α j := fun j ↦ by
        change c j * halfLineH2Val (α j • ψ j) 0 = -2 * α j
        rw [TauCeti.Wkp.halfLineH2Val_smul, mul_left_comm, hψval0 j]; ring
      rw [hv 0, hv 1, hv 2]; linarith
    refine ⟨hdom, fun hx ↦ ?_⟩
    rw [kinkSchrodingerOp_apply hx]
    ext j : 1; apply Lp.ext; rw [PiLp.zero_apply]
    have hsmL : (halfLineH2SecondDerivL (α j • ψ j) : HalfLineL2) =
        α j • halfLineH2SecondDerivL (ψ j) := map_smul _ _ _
    have hval := TauCeti.Wkp.halfLineH2ValueL_apply (wH2 j) ▸
      W1p.value_ae_eq_halfLineEval (TauCeti.Wkp.halfLineH2ToH1L (wH2 j))
    rw [PiLp.add_apply, tricrystalSecondDerivCLM_apply]
    filter_upwards [ae_hl.mp (Lp.coeFn_add (potentialCLM (kinkPotential c hc lam) _ _
        (tricrystalH2ToL2CLM wH2) j) _),
      ae_hl.mp (Lp.coeFn_smul (-(c j ^ 2)) (halfLineH2SecondDerivL (wH2 j))),
      ae_hl.mp (Lp.ext_iff.mp hsmL), ae_hl.mp (Lp.coeFn_smul (α j) (halfLineH2SecondDerivL (ψ j))),
      potentialCLM_apply_ae (kinkPotential c hc lam) _ _ (tricrystalH2ToL2CLM wH2) j, hval,
      halfLineH2SecondDeriv_kinkComponentDerivH2_ae (hc j) (kinkShiftB c lam j),
      ae_hl.mp (Lp.coeFn_zero ℝ 2 (volume.restrict (halfLineOpens : Set ℝ))),
      ae_restrict_mem measurableSet_Ioi] with x ha hs hsd hs2 hp hv hode hz hxIoi
    rw [ha, Pi.add_apply, hs, Pi.smul_apply, smul_eq_mul, hp, tricrystalH2ToL2CLM_apply, hv,
      ← TauCeti.Wkp.halfLineH2Val_def, hz, Pi.zero_apply,
      kinkPotential_eq_cos_kinkComponent hc lam j (mem_Ioi.mp hxIoi).le]
    change _ + -(c j ^ 2) * halfLineH2SecondDeriv (α j • ψ j) x = 0
    have hsd' : halfLineH2SecondDeriv (α j • ψ j) x = α j * halfLineH2SecondDeriv (ψ j) x :=
      hsd.trans hs2
    have hval' : halfLineH2Val (wH2 j) x = α j * halfLineH2Val (ψ j) x :=
      TauCeti.Wkp.halfLineH2Val_smul (α j) (ψ j) x
    rw [hsd', hval', hode, halfLineH2Val_kinkComponentDerivH2 (hc j) _ (mem_Ioi.mp hxIoi).le]
    field_simp [(hc j).ne']; ring
  let mkReal : ∀ (α : Fin 3 → ℝ), α 0 + α 1 + α 2 = 0 → W.domain := fun α hsum ↦
    ⟨tricrystalH2ToL2CLM (WithLp.toLp 2 fun j ↦ α j • ψ j), (hbasis_vec α hsum).1⟩
  let mkKer : ∀ (α : Fin 3 → ℝ), α 0 + α 1 + α 2 = 0 →
      LinearMap.ker (W.complexifyL2.smulSub 0) := fun α hsum ↦
    ⟨⟨WithLp.toLp 2 (Complexification.ofReal (mkReal α hsum : TricrystalL2)),
        ofReal_mem_complexifyL2_domain (mkReal α hsum).2⟩, by
      rw [LinearMap.mem_ker, LinearPMap.smulSub_apply, zero_smul, zero_sub, neg_eq_zero,
        LinearPMap.complexifyL2_ofReal, (hbasis_vec α hsum).2 _, Complexification.ofReal_zero]
      rfl⟩
  let v₁ := mkKer ![-1, 1, 0] (by norm_num)
  let v₂ := mkKer ![-1, 0, 1] (by norm_num)
  have hψ_ne0 : ∀ j, halfLineH2ValueL (ψ j) ≠ 0 := fun j h0 ↦ by
    have hval := congrArg (fun u : HalfLineH2 ↦ halfLineH2Val u 0)
      (injective_halfLineH2ValueL (h0.trans (map_zero _).symm))
    rw [TauCeti.Wkp.halfLineH2Val_zero] at hval; linarith [hψ0_neg j]
  have hv_li : LinearIndependent ℂ ![v₁, v₂] := by
    rw [Fintype.linearIndependent_iff]; intro a ha i
    have ha' : (((a 0 • v₁ + a 1 • v₂ : LinearMap.ker (W.complexifyL2.smulSub 0)) :
        W.complexifyL2.domain) : TricrystalL2C) = 0 := by
      simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Submodule.coe_zero] using
        congrArg (fun z : LinearMap.ker (W.complexifyL2.smulSub 0) ↦ (z.1 : TricrystalL2C)) ha
    have hre1 : (a 0).re • halfLineH2ValueL (ψ 1) = 0 := by
      simpa [v₁, v₂, mkKer, mkReal, tricrystalH2ToL2CLM_apply] using
        congrArg (fun z : TricrystalL2C ↦ z.ofLp.re 1) ha'
    have him1 : (a 0).im • halfLineH2ValueL (ψ 1) = 0 := by
      simpa [v₁, v₂, mkKer, mkReal, tricrystalH2ToL2CLM_apply] using
        congrArg (fun z : TricrystalL2C ↦ z.ofLp.im 1) ha'
    have hre2 : (a 1).re • halfLineH2ValueL (ψ 2) = 0 := by
      simpa [v₁, v₂, mkKer, mkReal, tricrystalH2ToL2CLM_apply] using
        congrArg (fun z : TricrystalL2C ↦ z.ofLp.re 2) ha'
    have him2 : (a 1).im • halfLineH2ValueL (ψ 2) = 0 := by
      simpa [v₁, v₂, mkKer, mkReal, tricrystalH2ToL2CLM_apply] using
        congrArg (fun z : TricrystalL2C ↦ z.ofLp.im 2) ha'
    fin_cases i
    · exact Complex.ext ((smul_eq_zero.mp hre1).resolve_right (hψ_ne0 1))
        ((smul_eq_zero.mp him1).resolve_right (hψ_ne0 1))
    · exact Complex.ext ((smul_eq_zero.mp hre2).resolve_right (hψ_ne0 2))
        ((smul_eq_zero.mp him2).resolve_right (hψ_ne0 2))
  have hspan : Submodule.span ℂ (Set.range ![v₁, v₂]) = ⊤ := by
    rw [Submodule.eq_top_iff']; intro x
    have hx := LinearMap.mem_ker.mp x.2
    rw [LinearPMap.smulSub_apply, zero_smul, zero_sub, neg_eq_zero] at hx
    have hreal_span : ∀ (y : TricrystalL2) (hy : y ∈ W.domain), W ⟨y, hy⟩ = 0 →
        ∃ b₁ b₂ : ℝ, y = (b₁ • (mkReal ![-1, 1, 0] (by norm_num) : TricrystalL2)) +
          b₂ • (mkReal ![-1, 0, 1] (by norm_num) : TricrystalL2) := fun y hy hWy ↦ by
      have hy_dp : y ∈ tricrystalDeltaPrimeDom c lam := by
        rw [← kinkSchrodingerOp_domain c hc lam]; exact hy
      obtain ⟨u, hu, rfl⟩ := (mem_tricrystalDeltaPrimeDom_iff c lam y).mp hy_dp
      have hode : potentialCLM (kinkPotential c hc lam)
            (aestronglyMeasurable_kinkPotential c hc lam) (kinkPotential_bound c hc lam)
            (tricrystalH2ToL2CLM u) + tricrystalSecondDerivCLM c u = 0 := by
        rw [← kinkSchrodingerOp_apply hy]; exact hWy
      obtain ⟨α, hα⟩ := kink_ode_ker_eq hc hode
      have hkirch := hu.2.2
      have hderiv0 : halfLineH2Deriv (u 0) 0 = 0 := by
        rw [hα 0, TauCeti.Wkp.halfLineH2Deriv_smul, hψd0 0, mul_zero]
      have hval_j : ∀ j : Fin 3, c j * halfLineH2Val (u j) 0 = -2 * α j := fun j ↦ by
        rw [hα j, TauCeti.Wkp.halfLineH2Val_smul, mul_left_comm, hψval0 j]; ring
      rw [Fin.sum_univ_three, hval_j 0, hval_j 1, hval_j 2, hderiv0, mul_zero, mul_zero] at hkirch
      refine ⟨α 1, α 2, ?_⟩
      have hu_eq : u = α 1 • (WithLp.toLp 2 fun j ↦ (![-1, 1, 0] : Fin 3 → ℝ) j • ψ j) +
          α 2 • (WithLp.toLp 2 fun j ↦ (![-1, 0, 1] : Fin 3 → ℝ) j • ψ j) := by
        ext j : 1; rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, hα j]
        have hα0 : α 0 = -(α 1 + α 2) := by linarith
        fin_cases j
        · change α 0 • ψ 0 = α 1 • (-1 : ℝ) • ψ 0 + α 2 • (-1 : ℝ) • ψ 0
          rw [hα0]; module
        · change α 1 • ψ 1 = α 1 • (1 : ℝ) • ψ 1 + α 2 • (0 : ℝ) • ψ 1
          module
        · change α 2 • ψ 2 = α 1 • (0 : ℝ) • ψ 2 + α 2 • (1 : ℝ) • ψ 2
          module
      rw [hu_eq, map_add, map_smul, map_smul]
    have hxD : (x.1 : TricrystalL2C) ∈ W.complexifyL2.domain := (x : W.complexifyL2.domain).2
    have hx_mem := (W.mem_complexifyL2_domain _).mp hxD
    have hre_app : W ⟨(x.1 : TricrystalL2C).ofLp.re, hx_mem.1⟩ = 0 := by
      have h := congrArg (fun z : TricrystalL2C ↦ z.ofLp.re) hx
      simpa only [LinearPMap.complexifyL2_apply_re, WithLp.ofLp_zero, Complexification.zero_re]
        using h
    have him_app : W ⟨(x.1 : TricrystalL2C).ofLp.im, hx_mem.2⟩ = 0 := by
      have h := congrArg (fun z : TricrystalL2C ↦ z.ofLp.im) hx
      simpa only [LinearPMap.complexifyL2_apply_im, WithLp.ofLp_zero, Complexification.zero_im]
        using h
    obtain ⟨br1, br2, hre_eq⟩ := hreal_span (x.1 : TricrystalL2C).ofLp.re hx_mem.1 hre_app
    obtain ⟨bi1, bi2, him_eq⟩ := hreal_span (x.1 : TricrystalL2C).ofLp.im hx_mem.2 him_app
    have hx_comb : x = (⟨br1, bi1⟩ : ℂ) • v₁ + (⟨br2, bi2⟩ : ℂ) • v₂ := by
      apply Subtype.ext; apply Subtype.ext; apply WithLp.ofLp_injective 2
      apply Complexification.ext
      · simpa [v₁, v₂, mkKer] using hre_eq
      · simpa [v₁, v₂, mkKer] using him_eq
    rw [hx_comb]
    exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  rw [← finrank_top ℂ (LinearMap.ker (W.complexifyL2.smulSub 0)), ← hspan,
    finrank_span_eq_card hv_li, Fintype.card_fin]

/-! ### 3. Morse Index `1` on `[-(π/2) ∑ c_j, -∑ c_j)` (`Proposition \ref{2crystal}`, Remark
`\ref{fora}`) -/

theorem kinkSymSchrodingerOp_hasLowerBound_zero (c : Fin 3 → ℝ) (hc : ∀ j, 0 < c j) {lam : ℝ}
    (hge : -(Real.pi / 2) * ∑ j : Fin 3, c j ≤ lam) (hlt : lam < -(∑ j : Fin 3, c j)) :
    (kinkSymSchrodingerOp c hc lam).HasLowerBound 0 := fun x ↦ by
  rw [RCLike.re_to_real, zero_mul]
  have hx_sym : (x : TricrystalL2) ∈ tricrystalSymDom c := by
    rw [← kinkSymSchrodingerOp_domain c hc lam]; exact x.2
  obtain ⟨u, hu, hu_eq⟩ := (mem_tricrystalSymDom_iff c _).mp hx_sym
  have hxm : tricrystalH2ToL2CLM u ∈ (kinkSymSchrodingerOp c hc lam).domain := hu_eq.symm ▸ x.2
  have hAx : kinkSymSchrodingerOp c hc lam x =
      potentialCLM (kinkPotential c hc lam) (aestronglyMeasurable_kinkPotential c hc lam)
        (kinkPotential_bound c hc lam) (tricrystalH2ToL2CLM u) +
        tricrystalSecondDerivCLM c u := by
    rw [show x = ⟨tricrystalH2ToL2CLM u, hxm⟩ from Subtype.ext hu_eq.symm,
      kinkSymSchrodingerOp_apply hxm]
  rw [show (x : TricrystalL2) = tricrystalH2ToL2CLM u from hu_eq.symm, hAx, inner_add_right,
    real_inner_comm (tricrystalSecondDerivCLM c u) (tricrystalH2ToL2CLM u),
    tricrystalSecondDeriv_inner_eq, tricrystalL2_inner_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_nonneg fun j _ ↦ ?_
  rw [hu.1 j, zero_mul, zero_add]
  have hpot : ⟪tricrystalH2ToL2CLM u j,
        potentialCLM (kinkPotential c hc lam) (aestronglyMeasurable_kinkPotential c hc lam)
          (kinkPotential_bound c hc lam) (tricrystalH2ToL2CLM u) j⟫_ℝ =
      ∫ x in Ioi (0 : ℝ), Real.cos (kinkComponent (c j) (kinkShiftB c lam j) x) *
        (halfLineH2Val (u j) x) ^ 2 := by
    rw [L2.inner_def, setInt_hl]
    refine integral_congr_ae ?_
    have hv := TauCeti.Wkp.halfLineH2ValueL_apply (u j) ▸
      W1p.value_ae_eq_halfLineEval (TauCeti.Wkp.halfLineH2ToH1L (u j))
    filter_upwards [potentialCLM_apply_ae (kinkPotential c hc lam) _ _ (tricrystalH2ToL2CLM u) j,
      hv, ae_restrict_mem measurableSet_Ioi] with x hx hvx hxIoi
    rw [RCLike.inner_apply, conj_trivial, hx, tricrystalH2ToL2CLM_apply, hvx,
      ← TauCeti.Wkp.halfLineH2Val_def, kinkPotential_eq_cos_kinkComponent hc lam j
        (mem_Ioi.mp hxIoi).le]
    ring
  have hjac := halfLine_jacobi_identity (hc j) (kinkShiftB c lam j) (u j)
  have hsec0 : 0 ≤ kinkComponentSecondDeriv (c j) (kinkShiftB c lam j) 0 := by
    rcases hge.eq_or_lt with rfl | hgt
    · exact (tricrystalKink_regime_zero hc j).2.2.1.symm.le
    · exact (tricrystalKink_regime_tail hc hgt hlt j).2 0 le_rfl |>.2.le
  have hnn_lhs : 0 ≤ c j ^ 2 *
      (kinkComponentSecondDeriv (c j) (kinkShiftB c lam j) 0 /
        antiKinkDeriv (c j) (kinkShiftB c lam j) 0) * (halfLineH2Val (u j) 0) ^ 2 :=
    mul_nonneg (mul_nonneg (sq_nonneg _)
      (div_nonneg hsec0 (antiKinkDeriv_pos (hc j) _ 0).le)) (sq_nonneg _)
  rw [hpot]; linarith

private lemma sin_sub_mul_cos_pos_of_mem_Ioo {t : ℝ} (ht0 : 0 < t) (htpi : t ≤ Real.pi) :
    0 < Real.sin t - t * Real.cos t := by
  let g : ℝ → ℝ := fun s ↦ Real.sin s - s * Real.cos s
  have hg : ∀ s : ℝ, HasDerivAt g (s * Real.sin s) s := fun s ↦ by
    have h1 := (Real.hasDerivAt_sin s).sub ((hasDerivAt_id' s).mul (Real.hasDerivAt_cos s))
    exact h1.congr_deriv (by ring)
  have hmono : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ Real.pi → g a ≤ g b := fun a b ha hab hb ↦
    monotoneOn_of_deriv_nonneg (convex_Icc 0 Real.pi) (by fun_prop)
      (fun x _ ↦ (hg x).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ by
        rw [(hg x).deriv]
        have hxI : x ∈ Icc 0 Real.pi := interior_subset hx
        exact mul_nonneg hxI.1 (Real.sin_nonneg_of_nonneg_of_le_pi hxI.1 hxI.2))
      ⟨ha, hab.trans hb⟩ ⟨ha.trans hab, hb⟩ hab
  have hsm : StrictMonoOn g (Icc (t / 4) (t / 2)) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) (by fun_prop) fun s hs ↦ by
      rw [interior_Icc] at hs
      rw [(hg s).deriv]
      exact mul_pos (by linarith [hs.1])
        (Real.sin_pos_of_pos_of_lt_pi (by linarith [hs.1]) (by linarith [hs.2]))
  have hlt : g (t / 4) < g (t / 2) :=
    hsm ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
  have hg0 : g 0 = 0 := by simp [g]
  have hle1 : g 0 ≤ g (t / 4) := hmono 0 (t / 4) le_rfl (by linarith) (by linarith)
  have hle2 : g (t / 2) ≤ g t := hmono (t / 2) t (by linarith) (by linarith) htpi
  linarith

/-- Explicit negative witness `Υ = tricrystalKinkH2 hc lam` (`\eqref{negaqua}`) for all
`λ ∈ [-(π/2) ∑ c_j, -∑ c_j)`. -/
theorem kink_neg_witness_of_mem_Ico (c : Fin 3 → ℝ) (hc : ∀ j, 0 < c j) {lam : ℝ}
    (hge : -(Real.pi / 2) * ∑ j : Fin 3, c j ≤ lam) (hlt : lam < -(∑ j : Fin 3, c j)) :
    let Υ := tricrystalKinkH2 hc lam
    ∃ hdom : tricrystalH2ToL2CLM Υ ∈ (kinkSchrodingerOp c hc lam).domain,
      ⟪tricrystalH2ToL2CLM Υ,
        kinkSchrodingerOp c hc lam ⟨tricrystalH2ToL2CLM Υ, hdom⟩⟫_ℝ < 0 := by
  intro Υ
  have hdom : tricrystalH2ToL2CLM Υ ∈ (kinkSchrodingerOp c hc lam).domain :=
    (kinkSchrodingerOp_domain c hc lam).symm ▸ tricrystalKinkH2_mem_deltaPrimeDom hc hlt
  refine ⟨hdom, ?_⟩
  rw [kinkSchrodingerOp_apply hdom, tricrystalL2_inner_eq]
  have hy_le1 : kinkShiftY c lam ≤ 1 := by
    rcases hge.eq_or_lt with rfl | hgt
    · have hb := (tricrystalKink_regime_zero hc 0).1
      rw [kinkShiftB_def, mul_eq_zero, or_iff_right (hc 0).ne', Real.log_eq_zero] at hb
      have hpos := kinkShiftY_pos hc hlt
      rcases hb with h0 | h1 | hm1 <;> [linarith; exact h1.le; linarith]
    · have hb := (tricrystalKink_regime_tail hc hgt hlt 0).1
      rw [kinkShiftB_def, mul_neg_iff] at hb
      have hneg : Real.log (kinkShiftY c lam) < 0 := by
        rcases hb with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact h2
        · linarith [hc 0]
      exact ((Real.log_neg_iff (kinkShiftY_pos hc hlt)).mp hneg).le
  have hphi_le_pi : ∀ j : Fin 3, ∀ {x : ℝ}, 0 ≤ x →
      kinkComponent (c j) (kinkShiftB c lam j) x ≤ Real.pi := fun j {x} hx ↦ by
    have hE_le : Real.exp (-(x - kinkShiftB c lam j) / c j) ≤ 1 := by
      have hE0 : Real.exp (kinkShiftB c lam j / c j) = kinkShiftY c lam := by
        rw [kinkShiftB_def, mul_div_cancel_left₀ _ (hc j).ne',
          Real.exp_log (kinkShiftY_pos hc hlt)]
      have hsplit : Real.exp (-(x - kinkShiftB c lam j) / c j) =
          Real.exp (kinkShiftB c lam j / c j) * Real.exp (-x / c j) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hsplit, hE0]
      calc kinkShiftY c lam * Real.exp (-x / c j)
          ≤ 1 * 1 := mul_le_mul hy_le1 (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
            (neg_nonpos.mpr hx) (hc j).le)) (Real.exp_pos _).le zero_le_one
        _ = 1 := one_mul 1
    rw [kinkComponent_def]
    linarith [Real.arctan_mono hE_le, Real.arctan_one]
  have hterm : ∀ j : Fin 3,
      ⟪tricrystalH2ToL2CLM Υ j,
        (potentialCLM (kinkPotential c hc lam) (aestronglyMeasurable_kinkPotential c hc lam)
          (kinkPotential_bound c hc lam) (tricrystalH2ToL2CLM Υ) +
          tricrystalSecondDerivCLM c Υ) j⟫_ℝ < 0 := fun j ↦ by
    rw [L2.inner_def, setInt_hl]
    let φ := kinkComponent (c j) (kinkShiftB c lam j)
    let F : ℝ → ℝ := fun x ↦ φ x * (Real.sin (φ x) - φ x * Real.cos (φ x))
    have hF_cont : Continuous F := by
      dsimp only [F, φ]
      have := continuous_kinkComponent (c j) (kinkShiftB c lam j)
      fun_prop
    have hF_pos : ∀ {x : ℝ}, 0 ≤ x → 0 < F x := fun hx ↦
      mul_pos (kinkComponent_pos _ _ _)
        (sin_sub_mul_cos_pos_of_mem_Ioo (kinkComponent_pos _ _ _) (hphi_le_pi j hx))
    have hF_ae :
        (fun x ↦ ⟪(tricrystalH2ToL2CLM Υ j : ℝ → ℝ) x,
          ((potentialCLM (kinkPotential c hc lam) (aestronglyMeasurable_kinkPotential c hc lam)
            (kinkPotential_bound c hc lam) (tricrystalH2ToL2CLM Υ) +
            tricrystalSecondDerivCLM c Υ) j : ℝ → ℝ) x⟫_ℝ)
        =ᵐ[volume.restrict (Ioi 0)] fun x ↦ -(F x) := by
      have hval := TauCeti.Wkp.halfLineH2ValueL_apply (Υ j) ▸
        W1p.value_ae_eq_halfLineEval (TauCeti.Wkp.halfLineH2ToH1L (Υ j))
      filter_upwards [ae_hl.mp (Lp.coeFn_add
          (potentialCLM (kinkPotential c hc lam) _ _ (tricrystalH2ToL2CLM Υ) j)
          (tricrystalSecondDerivCLM c Υ j)),
        potentialCLM_apply_ae (kinkPotential c hc lam) _ _ (tricrystalH2ToL2CLM Υ) j,
        ae_hl.mp (Lp.coeFn_smul (-(c j ^ 2)) (halfLineH2SecondDerivL (Υ j))),
        halfLineH2SecondDeriv_kinkComponentH2_ae (hc j) (kinkShiftB c lam j),
        hval, ae_restrict_mem measurableSet_Ioi] with x ha hp hsm h2 hv hx
      have hu_x : (tricrystalH2ToL2CLM Υ j : ℝ → ℝ) x = φ x := by
        rw [tricrystalH2ToL2CLM_apply]
        change (halfLineH2ValueL (Υ j) : ℝ → ℝ) x = _
        rw [hv, ← TauCeti.Wkp.halfLineH2Val_def, tricrystalKinkH2_apply,
          halfLineH2Val_kinkComponentH2 (hc j) _ (mem_Ioi.mp hx).le]
      rw [RCLike.inner_apply, conj_trivial, PiLp.add_apply, ha, Pi.add_apply, hp, hu_x,
        kinkPotential_eq_cos_kinkComponent hc lam j (mem_Ioi.mp hx).le,
        tricrystalSecondDerivCLM_apply]
      change (Real.cos (φ x) * φ x +
        ((-(c j ^ 2)) • halfLineH2SecondDerivL (Υ j) : HalfLineL2) x) * φ x = -(F x)
      rw [hsm, Pi.smul_apply, smul_eq_mul]
      change (Real.cos (φ x) * φ x + -(c j ^ 2) * halfLineH2SecondDeriv (Υ j) x) * φ x = -(F x)
      rw [tricrystalKinkH2_apply hc lam j, h2]
      have hode := kinkComponent_ode (hc j).ne' (kinkShiftB c lam j) x
      have hsin : -(c j ^ 2) * kinkComponentSecondDeriv (c j) (kinkShiftB c lam j) x =
          -Real.sin (φ x) := by linarith
      rw [hsin]; dsimp only [F]; ring
    have hint_neg : IntegrableOn (fun x ↦ -(F x)) (Ioi 0) volume := by
      have hint_orig : IntegrableOn (fun x ↦ ⟪(tricrystalH2ToL2CLM Υ j : ℝ → ℝ) x,
          ((potentialCLM (kinkPotential c hc lam) (aestronglyMeasurable_kinkPotential c hc lam)
            (kinkPotential_bound c hc lam) (tricrystalH2ToL2CLM Υ) +
            tricrystalSecondDerivCLM c Υ) j : ℝ → ℝ) x⟫_ℝ) (Ioi 0) volume := by
        rw [IntegrableOn, ← TauCeti.W1p.coe_halfLineOpens]
        exact (Lp.memLp _).integrable_mul (Lp.memLp _)
      exact hint_orig.congr_fun_ae hF_ae
    have hint_F : IntegrableOn F (Ioi 0) volume := by
      have h1 := hint_neg.neg
      rwa [show (-fun x ↦ -F x) = F from funext fun _ ↦ neg_neg _] at h1
    have hc_min : ∃ δ > 0, ∀ x ∈ Icc (1 : ℝ) 2, δ ≤ F x := by
      obtain ⟨x₀, hx₀, hmin⟩ := isCompact_Icc.exists_isMinOn
        (nonempty_Icc.mpr one_le_two) hF_cont.continuousOn
      exact ⟨F x₀, hF_pos (by linarith [hx₀.1]), fun x hx ↦ hmin hx⟩
    obtain ⟨δ, hδ, hδ_le⟩ := hc_min
    have hsub : Ioc (1 : ℝ) 2 ⊆ Ioi (0 : ℝ) := fun _ hx ↦ lt_of_lt_of_le zero_lt_one hx.1.le
    have hmono : ∫ x in Ioc (1 : ℝ) 2, F x ≤ ∫ x in Ioi (0 : ℝ), F x :=
      setIntegral_mono_set hint_F ((ae_restrict_mem measurableSet_Ioi).mono fun x hx ↦
        (hF_pos (mem_Ioi.mp hx).le).le) hsub.eventuallySubset
    have hlb : δ ≤ ∫ x in Ioc (1 : ℝ) 2, F x := by
      have h1 : ∫ x in Ioc (1 : ℝ) 2, δ ≤ ∫ x in Ioc (1 : ℝ) 2, F x :=
        setIntegral_mono_on
          (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne))
          (hint_F.mono_set hsub) measurableSet_Ioc fun x hx ↦ hδ_le x (Ioc_subset_Icc_self hx)
      rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
        ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2 - 1)] at h1
      linarith
    rw [integral_congr_ae hF_ae, integral_neg]
    linarith
  exact Finset.sum_neg (fun j _ ↦ hterm j) Finset.univ_nonempty

/-- **Proposition `\ref{2crystal}`**: for `λ ∈ [-(π/2) ∑ c_j, -∑ c_j)`, `W_λ` has Morse index
`1` and a unique negative eigenvalue `λ₀ < 0`. -/
theorem kinkSchrodinger_morseIndex_one_of_mem_Ico (c : Fin 3 → ℝ) (hc : ∀ j, 0 < c j) {lam : ℝ}
    (hge : -(Real.pi / 2) * ∑ j : Fin 3, c j ≤ lam) (hlt : lam < -(∑ j : Fin 3, c j)) :
    HasMorseIndex (kinkSchrodingerOp c hc lam).complexifyL2
      (isSelfAdjoint_kinkSchrodingerOp_complexifyL2 c hc lam) 1 ∧
      ∃ lam₀ : ℝ, lam₀ < 0 ∧
        (lam₀ : ℂ) ∈ (kinkSchrodingerOp c hc lam).complexifyL2.spectrum ∧
        ∀ r : ℝ, r < 0 → (r : ℂ) ∈ (kinkSchrodingerOp c hc lam).complexifyL2.spectrum →
          r = lam₀ := by
  obtain ⟨hdom, hw_neg⟩ := kink_neg_witness_of_mem_Ico c hc hge hlt
  exact hasMorseIndex_one_of_neg_witness
    (dense_kinkSymSchrodingerOp_complexifyL2 c hc lam)
    (isFormalAdjoint_kinkSymSchrodingerOp c hc lam)
    (kinkSymSchrodingerOp_hasLowerBound_zero c hc hge hlt)
    (deficiencyIndexPlus_kinkSymSchrodingerOp_le_one c hc lam)
    (kinkSymSchrodingerOp_le c hc lam)
    (isSelfAdjoint_kinkSchrodingerOp_complexifyL2 c hc lam)
    ⟨⟨tricrystalH2ToL2CLM (tricrystalKinkH2 hc lam), hdom⟩, hw_neg⟩

/-- Open-interval refinement of `Proposition \ref{2crystal}`: on `(-(π/2) ∑ c_j, -∑ c_j)`,
`W_λ` also satisfies `0 ∉ σ((W_λ)_ℂ)` and hence `σ((W_λ)_ℂ) ⊆ {λ₀} ∪ [r₀, ∞)`. -/
theorem kinkSchrodinger_morseIndex_one_and_gap_of_mem_Ioo (c : Fin 3 → ℝ) (hc : ∀ j, 0 < c j)
    {lam : ℝ} (hgt : -(Real.pi / 2) * ∑ j : Fin 3, c j < lam)
    (hlt : lam < -(∑ j : Fin 3, c j)) :
    HasMorseIndex (kinkSchrodingerOp c hc lam).complexifyL2
      (isSelfAdjoint_kinkSchrodingerOp_complexifyL2 c hc lam) 1 ∧
      ∃ (lam₀ r₀ : ℝ), lam₀ < 0 ∧ 0 < r₀ ∧
        (lam₀ : ℂ) ∈ (kinkSchrodingerOp c hc lam).complexifyL2.spectrum ∧
        (kinkSchrodingerOp c hc lam).complexifyL2.spectrum ⊆
          {(lam₀ : ℂ)} ∪ Complex.ofReal '' Ici r₀ := by
  obtain ⟨hmorse, lam₀, hlam₀, hmem, huniq⟩ :=
    kinkSchrodinger_morseIndex_one_of_mem_Ico c hc hgt.le hlt
  have hnd0 : (0 : ℂ) ∉ (kinkSchrodingerOp c hc lam).complexifyL2.nonDiscreteSpectrum := by
    rw [nonDiscreteSpectrum_kinkSchrodingerOp]
    rintro ⟨r, hr, h0⟩
    linarith [mem_Ici.mp hr, Complex.ofReal_injective h0]
  have hpt0 := kinkSchrodinger_notMem_pointSpectrum_zero c hc hlt hgt.ne'
  obtain ⟨r₀, hr₀, hgap⟩ := spectral_gap_of_morseIndex_one
    (isSelfAdjoint_kinkSchrodingerOp_complexifyL2 c hc lam) huniq hnd0 hpt0
  exact ⟨hmorse, lam₀, r₀, hlam₀, hr₀, hmem, hgap⟩

/-- **Remark `\ref{fora}`**: for `λ < -(π/2) ∑ c_j`, `b_j(λ) > 0` so `φ_j''(0) < 0` and
the boundary coefficient in the Jacobi lower bound is strictly negative. -/
theorem kink_remark_fora_neg_boundary (c : Fin 3 → ℝ) (hc : ∀ j, 0 < c j) {lam : ℝ}
    (hlt : lam < -(Real.pi / 2) * ∑ j : Fin 3, c j) (j : Fin 3) :
    c j ^ 2 * (kinkComponentSecondDeriv (c j) (kinkShiftB c lam j) 0 /
      antiKinkDeriv (c j) (kinkShiftB c lam j) 0) < 0 :=
  mul_neg_of_pos_of_neg (sq_pos_of_pos (hc j))
    (div_neg_of_neg_of_pos (tricrystalKink_regime_bump hc hlt j).2.2.2.2
      (antiKinkDeriv_pos (hc j) _ 0))

end Papers.arxiv_2104_09911

end

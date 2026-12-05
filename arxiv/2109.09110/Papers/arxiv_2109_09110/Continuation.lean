module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Małgorzata Moczurad, Piotr Zgliczyński,
   "Central configurations on the plane with $N$ heavy and $k$ light bodies", arXiv:2109.09110
   (v1), https://arxiv.org/abs/2109.09110, DOI: https://doi.org/10.1016/j.cnsns.2022.106533.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_09110.ReducedSystem
public import Papers.arxiv_2109_09110.RestrictedPotential

import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Continuation of Central Configurations with Heavy and Light Bodies

This module proves the continuation theorem producing normalized non-degenerate $(N + k)$-body
planar central configurations from a non-degenerate $N$-body central configuration, a
non-degenerate relative equilibrium of the restricted $(N + 1)$-body problem, and a non-degenerate
$k$-body central configuration of the induced cluster potential $\widetilde{W}$, together with the
light-body center-of-mass normalization asymptotics, formalizing Section 4.3 and Section 7.3.1 of
Moczurad and Zgliczyński, *Central configurations on the plane with $N$ heavy and $k$ light bodies*
(`arXiv:2109.09110v1`).

## Main declarations

- `exists_continuation_isNonDegenerateCC`: existence of a family of normalized
  non-degenerate $(N + k)$-body planar central configurations with masses $(m, \Theta \tilde{\mu})$
  for sufficiently small $\Theta > 0$, satisfying $Q_i(\Theta) = \hat{Q}_i + \mathcal{O}(\Theta)$
  and $P_j(\Theta) = x^* + \Theta^{1/3} \hat{P}_j + \mathcal{O}(\Theta^{2/3})$.
- `rescaledLightCoords`: light-body coordinates $\tilde{p}_j = \Theta^{-1/3}(p_j - c)$
  normalized relative to the light-body barycenter $c = c(\mu, P)$.
- `barycenter_light_sub_isBigO`: asymptotic estimate
  $c(\Theta \tilde{\mu}, P(\Theta)) - x^* = \mathcal{O}(\Theta^{2/3})$ as $\Theta \to 0^+$ when
  $\hat{P}$ is an induced central configuration at a non-degenerate restricted equilibrium $x^*$.
- `rescaledLightCoords_sub_isBigO`: asymptotic agreement
  $\tilde{p}_j(\Theta) - \hat{P}_j = \mathcal{O}(\Theta^{1/3})$ as $\Theta \to 0^+$ between
  barycenter-normalized and $x^*$-normalized rescaled light-body coordinates.

## Source correspondence

From `loc-pot-main.tex`:
- `` (Section 4.3, ``, ``, ``):
  `exists_continuation_isNonDegenerateCC`.
- `` and `` (Section 7.3.1, eqs. (85)–(86)):
  `rescaledLightCoords`, `barycenter_light_sub_isBigO`,
  `rescaledLightCoords_sub_isBigO`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2109_09110

open Dynamics

open Filter Topology
open scoped Asymptotics ContDiff

/-! ### Finite-dimensional block-triangular invertibility and inverse Big-O helpers -/

section LinearAndAsymptoticHelpers

private lemma bijective_lowerTriangular3 {E₁ E₂ E₃ : Type*}
    [AddCommGroup E₂] [AddCommGroup E₃]
    {A₁₁ : E₁ → E₁} {A₂₁ : E₁ → E₂} {A₂₂ : E₂ → E₂}
    {B₃ : E₁ × E₂ → E₃} {A₃₃ : E₃ → E₃}
    (h₁ : Function.Bijective A₁₁) (h₂ : Function.Bijective A₂₂) (h₃ : Function.Bijective A₃₃) :
    Function.Bijective (fun u : E₁ × E₂ × E₃ ↦
      (A₁₁ u.1, A₂₁ u.1 + A₂₂ u.2.1, B₃ (u.1, u.2.1) + A₃₃ u.2.2)) := by
  refine ⟨fun ⟨u₁, u₂, u₃⟩ ⟨v₁, v₂, v₃⟩ h ↦ ?_, fun ⟨y₁, y₂, y₃⟩ ↦ ?_⟩
  · have hu₁ : u₁ = v₁ := h₁.1 (congr_arg Prod.fst h)
    subst hu₁
    have h2 : A₂₁ u₁ + A₂₂ u₂ = A₂₁ u₁ + A₂₂ v₂ := congr_arg (fun p ↦ p.2.1) h
    have hu₂ : u₂ = v₂ := h₂.1 (add_left_cancel h2)
    subst hu₂
    have h3 : B₃ (u₁, u₂) + A₃₃ u₃ = B₃ (u₁, u₂) + A₃₃ v₃ := congr_arg (fun p ↦ p.2.2) h
    have hu₃ : u₃ = v₃ := h₃.1 (add_left_cancel h3)
    subst hu₃
    rfl
  · obtain ⟨x₁, hx₁⟩ := h₁.2 y₁
    obtain ⟨x₂, hx₂⟩ := h₂.2 (y₂ - A₂₁ x₁)
    obtain ⟨x₃, hx₃⟩ := h₃.2 (y₃ - B₃ (x₁, x₂))
    exact ⟨(x₁, x₂, x₃), by simp only [hx₁, hx₂, hx₃, add_sub_cancel]⟩

private lemma isInvertible_of_bijective_finDim {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {L : E →L[ℝ] F} (hL : Function.Bijective L) :
    L.IsInvertible := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  exact ⟨ContinuousLinearEquiv.ofBijective L
      (LinearMap.ker_eq_bot.mpr hL.1) (LinearMap.range_eq_top.mpr hL.2),
    ContinuousLinearEquiv.coe_ofBijective L _ _⟩

private lemma isBigO_sub_of_hasFDerivAt_bijective {α E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {g : E → F} {L : E →L[ℝ] F} {x₀ : E}
    (hg : HasFDerivAt g L x₀) (hg₀ : g x₀ = 0) (hL : Function.Bijective L)
    {l : Filter α} {u : α → E} (hu : Tendsto u l (𝓝 x₀)) :
    (fun t ↦ u t - x₀) =O[l] (fun t ↦ g (u t)) := by
  obtain ⟨e, rfl⟩ := isInvertible_of_bijective_finDim hL
  have hθ := (hg.isTheta_sub e.toHomeomorph.isInducing).2.comp_tendsto hu
  simpa [Function.comp_def, hg₀] using hθ

private lemma isBigO_pow_three_pow_two :
    (fun δ : ℝ ↦ δ ^ 3) =O[𝓝 (0 : ℝ)] (fun δ : ℝ ↦ δ ^ 2) := by
  refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with δ hδ
  have habs : |δ| ≤ 1 := (by simpa [Real.dist_eq] using hδ : |δ| < 1).le
  simp only [Real.norm_eq_abs, one_mul, abs_pow]
  calc
    |δ| ^ 3 = |δ| * |δ| ^ 2 := by ring
    _ ≤ 1 * |δ| ^ 2 := mul_le_mul_of_nonneg_right habs (sq_nonneg _)
    _ = |δ| ^ 2 := one_mul _

end LinearAndAsymptoticHelpers

/-! ### Augmented implicit-function system in the aligned reduced frame -/

section AugmentedSystem

private abbrev planeVec : Type := EuclideanSpace ℝ (Fin 2)

private abbrev augSpace (n k : ℕ) : Type :=
  rsSubmodule (n + 1) (Fin.last n) × planeVec × (Fin k → planeVec)

private noncomputable def heavyConfig {n k : ℕ} (m : Fin (n + 2) → ℝ) (μTilde : Fin k → ℝ)
    (δ : ℝ) (qRed : Fin (n + 1) → planeVec) (x : planeVec) (Ptilde : Fin k → planeVec) :
    Fin (n + 2) → planeVec :=
  comExtend m qRed - Pi.single (Fin.last (n + 1))
    ((m (Fin.last (n + 1)))⁻¹ • (δ ^ 3 • (x + δ • ∑ j : Fin k, μTilde j • Ptilde j)))

@[simp]
private lemma heavyConfig_castSucc {n k : ℕ} (m : Fin (n + 2) → ℝ) (μTilde : Fin k → ℝ)
    (δ : ℝ) (qRed : Fin (n + 1) → planeVec) (x : planeVec) (Ptilde : Fin k → planeVec)
    (i : Fin (n + 1)) :
    heavyConfig m μTilde δ qRed x Ptilde i.castSucc = qRed i := by simp [heavyConfig]

@[simp]
private lemma heavyConfig_last {n k : ℕ} (m : Fin (n + 2) → ℝ) (μTilde : Fin k → ℝ)
    (δ : ℝ) (qRed : Fin (n + 1) → planeVec) (x : planeVec) (Ptilde : Fin k → planeVec) :
    heavyConfig m μTilde δ qRed x Ptilde (Fin.last (n + 1)) =
      comLastBody m qRed -
        (m (Fin.last (n + 1)))⁻¹ • (δ ^ 3 • (x + δ • ∑ j : Fin k, μTilde j • Ptilde j)) := by
  simp [heavyConfig]

@[simp]
private lemma heavyConfig_zero {n k : ℕ} (m : Fin (n + 2) → ℝ) (μTilde : Fin k → ℝ)
    (qRed : Fin (n + 1) → planeVec) (x : planeVec) (Ptilde : Fin k → planeVec) :
    heavyConfig m μTilde 0 qRed x Ptilde = comExtend m qRed := by simp [heavyConfig]

private lemma heavyConfig_sub_comExtend {n k : ℕ} (m : Fin (n + 2) → ℝ) (μTilde : Fin k → ℝ)
    (δ : ℝ) (qRed : Fin (n + 1) → planeVec) (x : planeVec) (Ptilde : Fin k → planeVec) :
    heavyConfig m μTilde δ qRed x Ptilde - comExtend m qRed =
      δ ^ 3 • (-Pi.single (Fin.last (n + 1))
        ((m (Fin.last (n + 1)))⁻¹ • (x + δ • ∑ j : Fin k, μTilde j • Ptilde j))) := by
  ext i; refine Fin.lastCases ?_ (fun _ ↦ ?_) i
  · simp [heavyConfig, smul_comm (m (Fin.last (n + 1)))⁻¹ (δ ^ 3)]
  · simp [heavyConfig]

private lemma sum_smul_lightPos {k : ℕ} {μTilde : Fin k → ℝ} (hμSum : ∑ j, μTilde j = 1)
    (δ : ℝ) (x : planeVec) (Ptilde : Fin k → planeVec) :
    ∑ j : Fin k, μTilde j • (x + δ • Ptilde j) = x + δ • ∑ j : Fin k, μTilde j • Ptilde j := by
  simp only [smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, hμSum, one_smul, Finset.smul_sum]
  exact congr_arg (x + ·) (Finset.sum_congr rfl fun j _ ↦ smul_comm (μTilde j) δ (Ptilde j))

private lemma contDiff_heavyConfig {n k : ℕ} (m : Fin (n + 2) → ℝ) (μTilde : Fin k → ℝ) :
    ContDiff ℝ ⊤ (fun p : ℝ × augSpace n k ↦
      heavyConfig m μTilde p.1 p.2.1.1 p.2.2.1 p.2.2.2) := by
  refine contDiff_pi.mpr (Fin.lastCases ?_ fun i ↦ ?_)
  · simp only [heavyConfig_last]
    have hcom : ContDiff ℝ ⊤ (fun p : ℝ × augSpace n k ↦ comLastBody m p.2.1.1) := by
      have heq : (fun p : ℝ × augSpace n k ↦ comLastBody m p.2.1.1) =
          fun p ↦ comExtendCLM m ((rsSubmodule (n + 1) (Fin.last n)).subtypeL p.2.1)
            (Fin.last (n + 1)) := by ext p; simp
      rw [heq]; fun_prop
    exact hcom.sub (by fun_prop)
  · simp only [heavyConfig_castSucc]
    have heq : (fun p : ℝ × augSpace n k ↦ p.2.1.1 i) =
        fun p ↦ (rsSubmodule (n + 1) (Fin.last n)).subtypeL p.2.1 i := rfl
    rw [heq]; fun_prop

private noncomputable def augComp1 {n k : ℕ} (m : Fin (n + 2) → ℝ) (μTilde : Fin k → ℝ)
    (p : ℝ × augSpace n k) : rsSubmodule (n + 1) (Fin.last n) :=
  let Q := heavyConfig m μTilde p.1 p.2.1.1 p.2.2.1 p.2.2.2
  let P : Fin k → planeVec := fun j ↦ p.2.2.1 + p.1 • p.2.2.2 j
  rsProj (n + 1) (Fin.last n) (fun i : Fin (n + 1) ↦ ccResidual m Q i.castSucc -
    p.1 ^ 3 • ∑ j : Fin k, (m i.castSucc * μTilde j / ‖Q i.castSucc - P j‖ ^ 3) •
      (Q i.castSucc - P j))

private noncomputable def augComp2 {n k : ℕ} (m : Fin (n + 2) → ℝ) (μTilde : Fin k → ℝ)
    (p : ℝ × augSpace n k) : planeVec :=
  restrictedGrad m (heavyConfig m μTilde p.1 p.2.1.1 p.2.2.1 p.2.2.2) p.2.2.1

private noncomputable def augComp3 {n k : ℕ} (m : Fin (n + 2) → ℝ) (μTilde : Fin k → ℝ)
    (p : ℝ × augSpace n k) : Fin k → planeVec :=
  let Q := heavyConfig m μTilde p.1 p.2.1.1 p.2.2.1 p.2.2.2
  fun j ↦ restrictedGradDiffQuot m Q p.2.2.1 (p.2.2.2 j) p.1 + newtonianGrad μTilde p.2.2.2 j

private noncomputable def augMap {n k : ℕ} (m : Fin (n + 2) → ℝ) (μTilde : Fin k → ℝ)
    (p : ℝ × augSpace n k) : augSpace n k :=
  (augComp1 m μTilde p, augComp2 m μTilde p, augComp3 m μTilde p)

private lemma augComp1_zero {n k : ℕ} (m : Fin (n + 2) → ℝ) (μTilde : Fin k → ℝ)
    (u : augSpace n k) : augComp1 m μTilde (0, u) = rsMap m (Fin.last n) u.1 := by
  simp only [augComp1, heavyConfig_zero]
  have hsub : (fun i : Fin (n + 1) ↦ ccResidual m (comExtend m u.1.1) i.castSucc -
      (0 : ℝ) ^ 3 • ∑ j : Fin k, (m i.castSucc * μTilde j /
        ‖comExtend m u.1.1 i.castSucc - (u.2.1 + (0 : ℝ) • u.2.2 j)‖ ^ 3) •
        (comExtend m u.1.1 i.castSucc - (u.2.1 + (0 : ℝ) • u.2.2 j))) = ccResidualRed m u.1.1 := by
    ext i c; simp [ccResidualRed_apply]
  rw [hsub, rsMap_apply]

private lemma augComp2_zero {n k : ℕ} (m : Fin (n + 2) → ℝ) (μTilde : Fin k → ℝ)
    (u : augSpace n k) :
    augComp2 m μTilde (0, u) = restrictedGrad m (comExtend m u.1.1) u.2.1 := by simp [augComp2]

private lemma augComp3_zero_of_ne {n k : ℕ} (m : Fin (n + 2) → ℝ) (μTilde : Fin k → ℝ)
    {u : augSpace n k} (hx : ∀ i : Fin (n + 2), u.2.1 ≠ comExtend m u.1.1 i) :
    augComp3 m μTilde (0, u) = inducedGrad m (comExtend m u.1.1) u.2.1 μTilde u.2.2 := by
  ext j c; simp [augComp3, restrictedGradDiffQuot_zero m hx]

private lemma augMap_zero_base {n k : ℕ} {m : Fin (n + 2) → ℝ} {μTilde : Fin k → ℝ}
    (hμTilde : ∀ j, 0 < μTilde j) {qSub₀ : rsSubmodule (n + 1) (Fin.last n)}
    {xStar : planeVec} {Phat : Fin k → planeVec}
    (hrs_sol : IsReducedSystemSol m (Fin.last n) (comExtend m qSub₀.1))
    (hxStar : IsRestrictedCC m (comExtend m qSub₀.1) xStar)
    (hPhat : IsInducedCC m (comExtend m qSub₀.1) xStar μTilde Phat) :
    augMap m μTilde (0, (qSub₀, xStar, Phat)) = 0 := by
  let u₀ : augSpace n k := (qSub₀, xStar, Phat)
  change (augComp1 m μTilde (0, u₀), augComp2 m μTilde (0, u₀), augComp3 m μTilde (0, u₀)) =
    (0, 0, 0)
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · rw [augComp1_zero]; exact ((isReducedSystemSol_comExtend_iff qSub₀).mp hrs_sol).2
  · rw [augComp2_zero]; exact hxStar.restrictedGrad_eq_zero
  · rw [augComp3_zero_of_ne m μTilde (u := u₀) hxStar.ne_heavy]
    exact ((isInducedCC_iff_inducedGrad_eq_zero hμTilde).mp hPhat).2

private lemma contDiffAt_augMap_base {n k : ℕ} (m : Fin (n + 2) → ℝ) (μTilde : Fin k → ℝ)
    {qSub₀ : rsSubmodule (n + 1) (Fin.last n)}
    {xStar : EuclideanSpace ℝ (Fin 2)} {Phat : Fin k → EuclideanSpace ℝ (Fin 2)}
    (hcf_Q : IsCollisionFree (comExtend m qSub₀.1))
    (hx_ne : ∀ i : Fin (n + 2), xStar ≠ comExtend m qSub₀.1 i)
    (hcf_P : IsCollisionFree Phat) :
    ContDiffAt ℝ ⊤ (augMap m μTilde) (0, (qSub₀, xStar, Phat)) := by
  let p₀ : ℝ × augSpace n k := (0, (qSub₀, xStar, Phat))
  have hQ_cd : ContDiffAt ℝ ⊤
      (fun p : ℝ × augSpace n k ↦ heavyConfig m μTilde p.1 p.2.1.1 p.2.2.1 p.2.2.2) p₀ :=
    (contDiff_heavyConfig m μTilde).contDiffAt
  have hQ₀ : heavyConfig m μTilde p₀.1 p₀.2.1.1 p₀.2.2.1 p₀.2.2.2 = comExtend m qSub₀.1 := by
    simp [p₀]
  have hx_cd : ContDiffAt ℝ ⊤ (fun p : ℝ × augSpace n k ↦ p.2.2.1) p₀ := by fun_prop
  have hδ_cd : ContDiffAt ℝ ⊤ (fun p : ℝ × augSpace n k ↦ p.1) p₀ := contDiffAt_fst
  have hPtilde_cd : ContDiffAt ℝ ⊤ (fun p : ℝ × augSpace n k ↦ p.2.2.2) p₀ := by fun_prop
  have hresQ : ContDiffAt ℝ ⊤
      (fun p : ℝ × augSpace n k ↦
        ccResidual m (heavyConfig m μTilde p.1 p.2.1.1 p.2.2.1 p.2.2.2)) p₀ :=
    (contDiffAt_ccResidual m (hQ₀.symm ▸ hcf_Q)).comp p₀ hQ_cd
  have hc₁ : ContDiffAt ℝ ⊤ (augComp1 m μTilde) p₀ := by
    refine (rsProj (n + 1) (Fin.last n)).contDiff.contDiffAt.comp p₀ (contDiffAt_pi.mpr fun i ↦ ?_)
    have hR_i : ContDiffAt ℝ ⊤
        (fun p : ℝ × augSpace n k ↦
          ccResidual m (heavyConfig m μTilde p.1 p.2.1.1 p.2.2.1 p.2.2.2) i.castSucc) p₀ :=
      (contDiffAt_pi.mp hresQ) i.castSucc
    have hpert_i : ContDiffAt ℝ ⊤
        (fun p : ℝ × augSpace n k ↦
          p.1 ^ 3 • ∑ j : Fin k,
            (m i.castSucc * μTilde j /
              ‖heavyConfig m μTilde p.1 p.2.1.1 p.2.2.1 p.2.2.2 i.castSucc -
                (p.2.2.1 + p.1 • p.2.2.2 j)‖ ^ 3) •
              (heavyConfig m μTilde p.1 p.2.1.1 p.2.2.1 p.2.2.2 i.castSucc -
                (p.2.2.1 + p.1 • p.2.2.2 j))) p₀ := by
      refine (hδ_cd.pow 3).smul (ContDiffAt.sum fun j _ ↦ ?_)
      have hdiff : ContDiffAt ℝ ⊤
          (fun p : ℝ × augSpace n k ↦
            heavyConfig m μTilde p.1 p.2.1.1 p.2.2.1 p.2.2.2 i.castSucc -
              (p.2.2.1 + p.1 • p.2.2.2 j)) p₀ :=
        ((contDiffAt_pi.mp hQ_cd) i.castSucc).sub
          (hx_cd.add (hδ_cd.smul ((contDiffAt_pi.mp hPtilde_cd) j)))
      have hne0 : heavyConfig m μTilde p₀.1 p₀.2.1.1 p₀.2.2.1 p₀.2.2.2 i.castSucc -
          (p₀.2.2.1 + p₀.1 • p₀.2.2.2 j) ≠ 0 := by
        simp only [p₀, heavyConfig_zero, zero_smul, add_zero]
        exact sub_ne_zero.mpr (hx_ne i.castSucc).symm
      exact (contDiffAt_const.div ((hdiff.norm ℝ hne0).pow 3)
        (pow_ne_zero 3 (norm_ne_zero_iff.mpr hne0))).smul hdiff
    exact hR_i.sub hpert_i
  have hc₂ : ContDiffAt ℝ ⊤ (augComp2 m μTilde) p₀ := by
    have hpair : ContDiffAt ℝ ⊤
        (fun p : ℝ × augSpace n k ↦
          (heavyConfig m μTilde p.1 p.2.1.1 p.2.2.1 p.2.2.2, p.2.2.1)) p₀ :=
      hQ_cd.prodMk hx_cd
    have hrg : ContDiffAt ℝ ⊤ (Function.uncurry (restrictedGrad m))
        (heavyConfig m μTilde p₀.1 p₀.2.1.1 p₀.2.2.1 p₀.2.2.2, p₀.2.2.1) :=
      contDiffAt_restrictedGrad_uncurry m (by simpa [p₀, hQ₀] using hx_ne)
    exact hrg.comp p₀ hpair
  have hc₃ : ContDiffAt ℝ ⊤ (augComp3 m μTilde) p₀ := by
    refine contDiffAt_pi.mpr fun j ↦ ?_
    have hPj_cd : ContDiffAt ℝ ⊤ (fun p : ℝ × augSpace n k ↦ p.2.2.2 j) p₀ :=
      (contDiffAt_pi.mp hPtilde_cd) j
    let G_dq : ℝ × augSpace n k →
        (Fin (n + 2) → EuclideanSpace ℝ (Fin 2)) ×
          EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × ℝ :=
      fun p ↦ (heavyConfig m μTilde p.1 p.2.1.1 p.2.2.1 p.2.2.2, p.2.2.1, p.2.2.2 j, p.1)
    let F_dq : (Fin (n + 2) → EuclideanSpace ℝ (Fin 2)) ×
        EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun q ↦ restrictedGradDiffQuot m q.1 q.2.1 q.2.2.1 q.2.2.2
    have htup : ContDiffAt ℝ ⊤ G_dq p₀ := hQ_cd.prodMk (hx_cd.prodMk (hPj_cd.prodMk hδ_cd))
    have hdq₀ : ContDiffAt ℝ ⊤ F_dq (G_dq p₀) :=
      contDiffAt_restrictedGradDiffQuot_uncurry m
        (by simpa [G_dq, p₀, hQ₀] using hx_ne) (by simpa [G_dq, p₀, hQ₀] using hx_ne)
    have hdq : ContDiffAt ℝ ⊤ (F_dq ∘ G_dq) p₀ := hdq₀.comp p₀ htup
    have hng : ContDiffAt ℝ ⊤ (fun p : ℝ × augSpace n k ↦ newtonianGrad μTilde p.2.2.2 j) p₀ :=
      (contDiffAt_pi.mp ((contDiffAt_newtonianGrad (r := ⊤) μTilde hcf_P).comp p₀ hPtilde_cd)) j
    exact hdq.add hng
  exact hc₁.prodMk (hc₂.prodMk hc₃)

private lemma isInvertible_fderiv_augMap_inr {n k : ℕ} {m : Fin (n + 2) → ℝ}
    {μTilde : Fin k → ℝ} (hμTilde : ∀ j, 0 < μTilde j)
    {qSub₀ : rsSubmodule (n + 1) (Fin.last n)}
    {xStar : EuclideanSpace ℝ (Fin 2)} {Phat : Fin k → EuclideanSpace ℝ (Fin 2)}
    (hcf_Q : IsCollisionFree (comExtend m qSub₀.1))
    (hbij₁ : Function.Bijective (fderiv ℝ (rsMap m (Fin.last n)) qSub₀))
    (hxStar : IsNonDegenerateRestrictedCC m (comExtend m qSub₀.1) xStar)
    (hPhat : IsNonDegenerateInducedCC m (comExtend m qSub₀.1) xStar μTilde Phat) :
    (fderiv ℝ (augMap m μTilde) (0, (qSub₀, xStar, Phat)) ∘L
      ContinuousLinearMap.inr ℝ ℝ (augSpace n k)).IsInvertible := by
  let RSub := rsSubmodule (n + 1) (Fin.last n)
  let E₂ := EuclideanSpace ℝ (Fin 2)
  let U := augSpace n k
  let u₀ : U := (qSub₀, xStar, Phat)
  have hx_ne : ∀ i : Fin (n + 2), xStar ≠ comExtend m qSub₀.1 i := hxStar.isRestrictedCC.ne_heavy
  have hcf_P : IsCollisionFree Phat := hPhat.isInducedCC.isCollisionFree
  have hcd := contDiffAt_augMap_base m μTilde hcf_Q hx_ne hcf_P
  have hdiff_aug : DifferentiableAt ℝ (augMap m μTilde) (0, u₀) := hcd.differentiableAt (by simp)
  have hf_slice : HasFDerivAt (fun u : U ↦ augMap m μTilde (0, u))
      (fderiv ℝ (augMap m μTilde) (0, u₀) ∘L ContinuousLinearMap.inr ℝ ℝ U) u₀ :=
    hdiff_aug.hasFDerivAt.comp u₀ ((hasFDerivAt_const (0 : ℝ) u₀).prodMk (hasFDerivAt_id u₀))
  let A₁₁ : RSub →L[ℝ] RSub := fderiv ℝ (rsMap m (Fin.last n)) qSub₀
  have hd₁ : HasFDerivAt (fun u : U ↦ augComp1 m μTilde (0, u))
      (A₁₁.comp (ContinuousLinearMap.fst ℝ RSub (E₂ × (Fin k → E₂)))) u₀ := by
    have heq : (fun u : U ↦ augComp1 m μTilde (0, u)) =
        rsMap m (Fin.last n) ∘ Prod.fst := funext (augComp1_zero m μTilde)
    rw [heq]
    exact (differentiableAt_rsMap m (Fin.last n) hcf_Q).hasFDerivAt.comp u₀ hasFDerivAt_fst
  let g₂ : RSub × E₂ → E₂ := fun p ↦ restrictedGrad m (comExtend m p.1.1) p.2
  have hg₂_diff : DifferentiableAt ℝ g₂ (qSub₀, xStar) := by
    have hlin : ContDiffAt ℝ ⊤
        (fun p : RSub × E₂ ↦ (comExtend m p.1.1, p.2)) (qSub₀, xStar) := by
      have heq : (fun p : RSub × E₂ ↦ (comExtend m p.1.1, p.2)) =
          fun p ↦ (comExtendCLM m (RSub.subtypeL p.1), p.2) := by
        ext p <;> simp
      rw [heq]; fun_prop
    have hrg : ContDiffAt ℝ ⊤ (Function.uncurry (restrictedGrad m)) (comExtend m qSub₀.1, xStar) :=
      contDiffAt_restrictedGrad_uncurry m hx_ne
    exact (hrg.comp (qSub₀, xStar) hlin).differentiableAt (by simp)
  let A₂₁ : RSub →L[ℝ] E₂ := (fderiv ℝ g₂ (qSub₀, xStar)).comp (ContinuousLinearMap.inl ℝ RSub E₂)
  let A₂₂ : E₂ →L[ℝ] E₂ := restrictedHessian m (comExtend m qSub₀.1) xStar
  have hA₂₂_eq : (fderiv ℝ g₂ (qSub₀, xStar)).comp (ContinuousLinearMap.inr ℝ RSub E₂) = A₂₂ := by
    have h₁ : HasFDerivAt (fun x : E₂ ↦ g₂ (qSub₀, x))
        ((fderiv ℝ g₂ (qSub₀, xStar)).comp (ContinuousLinearMap.inr ℝ RSub E₂)) xStar :=
      hg₂_diff.hasFDerivAt.comp xStar
        ((hasFDerivAt_const qSub₀ xStar).prodMk (hasFDerivAt_id xStar))
    have h₂ : HasFDerivAt (fun x : E₂ ↦ g₂ (qSub₀, x)) A₂₂ xStar :=
      hasFDerivAt_restrictedGrad m hx_ne
    exact h₁.unique h₂
  let proj₁₂ : U →L[ℝ] RSub × E₂ :=
    (ContinuousLinearMap.fst ℝ RSub (E₂ × (Fin k → E₂))).prod
      ((ContinuousLinearMap.fst ℝ E₂ (Fin k → E₂)).comp
        (ContinuousLinearMap.snd ℝ RSub (E₂ × (Fin k → E₂))))
  have hd₂ : HasFDerivAt (fun u : U ↦ augComp2 m μTilde (0, u))
      ((fderiv ℝ g₂ (qSub₀, xStar)).comp proj₁₂) u₀ := by
    have heq : (fun u : U ↦ augComp2 m μTilde (0, u)) = g₂ ∘ proj₁₂ :=
      funext fun u ↦ augComp2_zero m μTilde u
    rw [heq]
    have hpt : proj₁₂ u₀ = (qSub₀, xStar) := rfl
    exact (hpt ▸ hg₂_diff.hasFDerivAt).comp u₀ proj₁₂.hasFDerivAt
  let g₃ : U → (Fin k → E₂) := fun u ↦ inducedGrad m (comExtend m u.1.1) u.2.1 μTilde u.2.2
  have hg₃_diff : DifferentiableAt ℝ g₃ u₀ := by
    have hlin : ContDiffAt ℝ ⊤
        (fun u : U ↦ (comExtend m u.1.1, u.2.1, u.2.2)) u₀ := by
      have heq : (fun u : U ↦ (comExtend m u.1.1, u.2.1, u.2.2)) =
          fun u ↦ (comExtendCLM m (RSub.subtypeL u.1), u.2.1, u.2.2) := by
        ext u <;> simp
      rw [heq]; fun_prop
    exact ((contDiffAt_inducedGrad_uncurry m μTilde
      (z := (comExtend m qSub₀.1, xStar, Phat)) hx_ne hcf_P).comp u₀ hlin).differentiableAt
      (by simp)
  have hopen₃ : IsOpen {u : U | ∀ i : Fin (n + 2), u.2.1 ≠ comExtend m u.1.1 i} := by
    have heq : {u : U | ∀ i : Fin (n + 2), u.2.1 ≠ comExtend m u.1.1 i} =
        ⋂ i : Fin (n + 2),
          {u : U | u.2.1 ≠ comExtendCLM m (RSub.subtypeL u.1) i} := by
      ext u; simp
    rw [heq]
    refine isOpen_iInter_of_finite fun i ↦ isOpen_ne_fun (by fun_prop) (by fun_prop)
  have hev₃ : (fun u : U ↦ augComp3 m μTilde (0, u)) =ᶠ[𝓝 u₀] g₃ := by
    filter_upwards [hopen₃.mem_nhds hx_ne] with u hu
    exact augComp3_zero_of_ne m μTilde hu
  have hd₃ : HasFDerivAt (fun u : U ↦ augComp3 m μTilde (0, u)) (fderiv ℝ g₃ u₀) u₀ :=
    hg₃_diff.hasFDerivAt.congr_of_eventuallyEq hev₃
  let inl₁₂ : RSub × E₂ →L[ℝ] U :=
    (ContinuousLinearMap.fst ℝ RSub E₂).prod
      ((ContinuousLinearMap.inl ℝ E₂ (Fin k → E₂)).comp (ContinuousLinearMap.snd ℝ RSub E₂))
  let inr₃ : (Fin k → E₂) →L[ℝ] U :=
    (ContinuousLinearMap.inr ℝ RSub (E₂ × (Fin k → E₂))).comp
      (ContinuousLinearMap.inr ℝ E₂ (Fin k → E₂))
  let B₃ : RSub × E₂ →L[ℝ] (Fin k → E₂) := (fderiv ℝ g₃ u₀).comp inl₁₂
  let A₃₃ : (Fin k → E₂) →L[ℝ] (Fin k → E₂) :=
    fderiv ℝ (inducedGrad m (comExtend m qSub₀.1) xStar μTilde) Phat
  have hA₃₃_eq : (fderiv ℝ g₃ u₀).comp inr₃ = A₃₃ := by
    let emb₃ : (Fin k → E₂) → U := fun P ↦ (qSub₀, xStar, P)
    have hemb₃ : HasFDerivAt emb₃ inr₃ Phat :=
      ((hasFDerivAt_const qSub₀ Phat).prodMk
        ((hasFDerivAt_const xStar Phat).prodMk (hasFDerivAt_id Phat))).congr_fderiv (by
          ext dP <;> rfl)
    have hpt₃ : emb₃ Phat = u₀ := rfl
    have h₁ : HasFDerivAt (g₃ ∘ emb₃) ((fderiv ℝ g₃ u₀).comp inr₃) Phat :=
      (hpt₃ ▸ hg₃_diff.hasFDerivAt).comp Phat hemb₃
    have h₂ : HasFDerivAt (g₃ ∘ emb₃) A₃₃ Phat :=
      ((contDiffAt_inducedGrad m (comExtend m qSub₀.1) xStar μTilde hcf_P).differentiableAt
        (by simp)).hasFDerivAt
    exact h₁.unique h₂
  have hd_prod : HasFDerivAt (fun u : U ↦ augMap m μTilde (0, u))
      ((A₁₁.comp (ContinuousLinearMap.fst ℝ RSub (E₂ × (Fin k → E₂)))).prod
        (((fderiv ℝ g₂ (qSub₀, xStar)).comp proj₁₂).prod (fderiv ℝ g₃ u₀))) u₀ :=
    hd₁.prodMk (hd₂.prodMk hd₃)
  have hL_eq : fderiv ℝ (augMap m μTilde) (0, u₀) ∘L ContinuousLinearMap.inr ℝ ℝ U =
      (A₁₁.comp (ContinuousLinearMap.fst ℝ RSub (E₂ × (Fin k → E₂)))).prod
        (((fderiv ℝ g₂ (qSub₀, xStar)).comp proj₁₂).prod (fderiv ℝ g₃ u₀)) :=
    hf_slice.unique hd_prod
  refine isInvertible_of_bijective_finDim ?_
  rw [hL_eq]
  have hfun : (⇑((A₁₁.comp (ContinuousLinearMap.fst ℝ RSub (E₂ × (Fin k → E₂)))).prod
      (((fderiv ℝ g₂ (qSub₀, xStar)).comp proj₁₂).prod (fderiv ℝ g₃ u₀))) : U → U) =
      fun u ↦ (A₁₁ u.1, A₂₁ u.1 + A₂₂ u.2.1, B₃ (u.1, u.2.1) + A₃₃ u.2.2) := by
    ext ⟨dq, dx, dP⟩ : 1
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · change fderiv ℝ g₂ (qSub₀, xStar) (dq, dx) = A₂₁ dq + A₂₂ dx
      have hsplit : (dq, dx) = (dq, (0 : E₂)) + ((0 : RSub), dx) := by simp
      rw [hsplit, map_add, ← hA₂₂_eq]
      rfl
    · change fderiv ℝ g₃ u₀ (dq, dx, dP) = B₃ (dq, dx) + A₃₃ dP
      have hsplit : (dq, dx, dP) = inl₁₂ (dq, dx) + inr₃ dP :=
        Prod.ext (add_zero dq).symm (Prod.ext (add_zero dx).symm (zero_add dP).symm)
      rw [hsplit, map_add, ← hA₃₃_eq]
      rfl
  rw [hfun]
  exact bijective_lowerTriangular3 hbij₁ hxStar.bijective_restrictedHessian
    ((isNonDegenerateInducedCC_iff_bijective_fderiv_inducedGrad hμTilde).mp hPhat).2

end AugmentedSystem

/-! ### Reordering to $(N + k)$-body $\mathcal{RS}$ and continuation in the aligned frame -/

section AlignedContinuation

private lemma ccResidual_comp_finEquiv {a b : ℕ} (σ : Fin a ≃ Fin b) (m : Fin b → ℝ)
    (q : Fin b → EuclideanSpace ℝ (Fin 2)) :
    ccResidual (m ∘ σ) (q ∘ σ) = ccResidual m q ∘ σ := by
  have hab : a = b := by simpa using Fintype.card_congr σ
  subst hab
  exact ccResidual_comp_equiv σ m q

private lemma isCollisionFree_comp_finEquiv_iff {a b : ℕ} (σ : Fin a ≃ Fin b)
    {q : Fin b → EuclideanSpace ℝ (Fin 2)} :
    IsCollisionFree (q ∘ σ) ↔ IsCollisionFree q := by
  have hab : a = b := by simpa using Fintype.card_congr σ
  subst hab
  exact isCollisionFree_comp_equiv_iff σ

private lemma isNonDegenerateCC_comp_finEquiv_iff {a b : ℕ} (σ : Fin a ≃ Fin b)
    {m : Fin b → ℝ} {q : Fin b → EuclideanSpace ℝ (Fin 2)} :
    IsNonDegenerateCC (m ∘ σ) (q ∘ σ) ↔ IsNonDegenerateCC m q := by
  have hab : a = b := by simpa using Fintype.card_congr σ
  subst hab
  exact isNonDegenerateCC_comp_equiv_iff σ

private def permLast {n k : ℕ} : Fin (((n + 1) + k) + 1) ≃ Fin ((n + 2) + k) where
  toFun := Fin.lastCases (Fin.castAdd k (Fin.last (n + 1)))
    (Fin.addCases (fun i ↦ Fin.castAdd k i.castSucc) (fun j ↦ Fin.natAdd (n + 2) j))
  invFun := Fin.addCases
    (Fin.lastCases (Fin.last ((n + 1) + k)) (fun i ↦ (Fin.castAdd k i).castSucc))
    (fun j ↦ (Fin.natAdd (n + 1) j).castSucc)
  left_inv a := by
    refine Fin.lastCases ?_ (Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_)) a
    · dsimp only; rw [Fin.lastCases_last, Fin.addCases_left, Fin.lastCases_last]
    · dsimp only
      rw [Fin.lastCases_castSucc, Fin.addCases_left, Fin.addCases_left, Fin.lastCases_castSucc]
    · dsimp only; rw [Fin.lastCases_castSucc, Fin.addCases_right, Fin.addCases_right]
  right_inv b := by
    refine Fin.addCases ?_ ?_ b
    · refine Fin.lastCases ?_ (fun i ↦ ?_)
      · dsimp only; rw [Fin.addCases_left, Fin.lastCases_last, Fin.lastCases_last]
      · dsimp only
        rw [Fin.addCases_left, Fin.lastCases_castSucc, Fin.lastCases_castSucc, Fin.addCases_left]
    · intro j; dsimp only; rw [Fin.addCases_right, Fin.lastCases_castSucc, Fin.addCases_right]

@[simp]
private lemma permLast_last {n k : ℕ} :
    permLast (Fin.last ((n + 1) + k)) = Fin.castAdd k (Fin.last (n + 1)) := by
  dsimp only [permLast, Equiv.coe_fn_mk]; rw [Fin.lastCases_last]

@[simp]
private lemma permLast_castSucc_castAdd {n k : ℕ} (i : Fin (n + 1)) :
    permLast (Fin.castAdd k i).castSucc = Fin.castAdd k i.castSucc := by
  dsimp only [permLast, Equiv.coe_fn_mk]; rw [Fin.lastCases_castSucc, Fin.addCases_left]

private lemma permLast_castSucc_natAdd {n k : ℕ} (j : Fin k) :
    permLast (Fin.natAdd (n + 1) j).castSucc = Fin.natAdd (n + 2) j := by
  dsimp only [permLast, Equiv.coe_fn_mk]; rw [Fin.lastCases_castSucc, Fin.addCases_right]

private noncomputable def rsAppendCLE (n k : ℕ) :
    (rsSubmodule (n + 1) (Fin.last n) × (Fin k → EuclideanSpace ℝ (Fin 2))) ≃L[ℝ]
      rsSubmodule ((n + 1) + k) (Fin.castAdd k (Fin.last n)) where
  toFun p := ⟨Fin.append p.1.1 p.2, by
    rw [mem_rsSubmodule_iff, Fin.append_left]; exact mem_rsSubmodule_iff.mp p.1.2⟩
  map_add' p₁ p₂ := Subtype.ext (funext (Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp)))
  map_smul' c p := Subtype.ext (funext (Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp)))
  invFun w :=
    (⟨fun i ↦ w.1 (Fin.castAdd k i), mem_rsSubmodule_iff.mpr (mem_rsSubmodule_iff.mp w.2)⟩,
      fun j ↦ w.1 (Fin.natAdd (n + 1) j))
  left_inv p := Prod.ext (Subtype.ext (funext fun _ ↦ by simp)) (funext fun _ ↦ by simp)
  right_inv w := Subtype.ext (funext (Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp)))
  continuous_toFun := Continuous.subtype_mk
    (continuous_pi (Fin.addCases
      (fun i ↦ by
        rw [show (fun p : rsSubmodule (n + 1) (Fin.last n) × (Fin k → EuclideanSpace ℝ (Fin 2)) ↦
            Fin.append p.1.1 p.2 (Fin.castAdd k i)) =
          fun p ↦ (rsSubmodule (n + 1) (Fin.last n)).subtypeL p.1 i from
          funext fun p ↦ Fin.append_left p.1.1 p.2 i]
        fun_prop)
      (fun j ↦ by
        rw [show (fun p : rsSubmodule (n + 1) (Fin.last n) × (Fin k → EuclideanSpace ℝ (Fin 2)) ↦
            Fin.append p.1.1 p.2 (Fin.natAdd (n + 1) j)) = fun p ↦ p.2 j from
          funext fun p ↦ Fin.append_right p.1.1 p.2 j]
        fun_prop))) _
  continuous_invFun :=
    (Continuous.subtype_mk
      (continuous_pi fun i ↦
        (continuous_apply (Fin.castAdd k i)).comp
          (rsSubmodule ((n + 1) + k) (Fin.castAdd k (Fin.last n))).subtypeL.continuous) _).prodMk
      (continuous_pi fun j ↦
        (continuous_apply (Fin.natAdd (n + 1) j)).comp
          (rsSubmodule ((n + 1) + k) (Fin.castAdd k (Fin.last n))).subtypeL.continuous)

@[simp]
private lemma coe_rsAppendCLE (n k : ℕ)
    (p : rsSubmodule (n + 1) (Fin.last n) × (Fin k → planeVec)) :
    (rsAppendCLE n k p).1 = Fin.append p.1.1 p.2 := rfl

private lemma rsProj_append {n k : ℕ} (vH : Fin (n + 1) → planeVec) (vL : Fin k → planeVec) :
    rsProj ((n + 1) + k) (Fin.castAdd k (Fin.last n)) (Fin.append vH vL) =
      rsAppendCLE n k (rsProj (n + 1) (Fin.last n) vH, vL) := by
  let k₁ : Fin ((n + 1) + k) := Fin.castAdd k (Fin.last n)
  refine Subtype.ext (funext (Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_)))
  · rw [coe_rsAppendCLE, Fin.append_left]
    by_cases hi : i = Fin.last n
    · subst hi
      rw [show Fin.castAdd k (Fin.last n) = k₁ from rfl, rsProj_val_apply_self, Fin.append_left,
        rsProj_val_apply_self]
    · have hne : Fin.castAdd k i ≠ k₁ := fun h ↦
        hi (Fin.ext (by simpa only [k₁, Fin.ext_iff, Fin.val_castAdd] using h))
      rw [rsProj_val_apply_of_ne _ _ _ hne, Fin.append_left, rsProj_val_apply_of_ne _ _ _ hi]
  · have hne : Fin.natAdd (n + 1) j ≠ k₁ := by simp [k₁, Fin.ext_iff]; omega
    rw [coe_rsAppendCLE, Fin.append_right, rsProj_val_apply_of_ne _ _ _ hne, Fin.append_right]

private lemma comExtend_permLast_eq {n k : ℕ} {m : Fin (n + 2) → ℝ} {μTilde : Fin k → ℝ}
    (hμSum : ∑ j, μTilde j = 1) (δ : ℝ) (qRed : Fin (n + 1) → planeVec) (x : planeVec)
    (Ptilde : Fin k → planeVec) :
    let P : Fin k → planeVec := fun j ↦ x + δ • Ptilde j
    let Q := heavyConfig m μTilde δ qRed x Ptilde
    comExtend (Fin.append m (δ ^ 3 • μTilde) ∘ permLast) (Fin.append qRed P) =
      Fin.append Q P ∘ permLast := by
  intro P Q
  refine funext (Fin.lastCases ?_ (Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_)))
  · rw [comExtend_last, Function.comp_apply, permLast_last, Fin.append_left, comLastBody_def,
      Function.comp_apply, permLast_last, Fin.append_left]
    have hsum : ∑ c : Fin ((n + 1) + k),
        (Fin.append m (δ ^ 3 • μTilde) ∘ permLast) c.castSucc • Fin.append qRed P c =
        (∑ i : Fin (n + 1), m i.castSucc • qRed i) +
          δ ^ 3 • (x + δ • ∑ j : Fin k, μTilde j • Ptilde j) := by
      rw [Fin.sum_univ_add]; congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Function.comp_apply, permLast_castSucc_castAdd, Fin.append_left, Fin.append_left]
      · rw [← sum_smul_lightPos hμSum δ x Ptilde, Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Function.comp_apply, permLast_castSucc_natAdd, Fin.append_right, Fin.append_right]
        simp only [P, Pi.smul_apply, smul_eq_mul, mul_smul]
    dsimp only [Q]
    rw [hsum, heavyConfig_last, comLastBody_def, neg_smul, neg_smul, smul_add]; abel_nf
  · dsimp only [Q]
    rw [comExtend_castSucc, Function.comp_apply, permLast_castSucc_castAdd, Fin.append_left,
      Fin.append_left, heavyConfig_castSucc]
  · rw [comExtend_castSucc, Function.comp_apply, permLast_castSucc_natAdd, Fin.append_right,
      Fin.append_right]

private lemma newtonianGrad_rescaled_light {k : ℕ} {δ : ℝ} (hδ : 0 < δ) (μTilde : Fin k → ℝ)
    (x : planeVec) (Ptilde : Fin k → planeVec) (j : Fin k) :
    newtonianGrad (δ ^ 3 • μTilde) (fun l ↦ x + δ • Ptilde l) j =
      δ • newtonianGrad μTilde Ptilde j := by
  have hshift : (fun l : Fin k ↦ x + δ • Ptilde l) = fun l ↦ (δ • Ptilde) l + x := by
    ext l c; simp [add_comm]
  rw [hshift, newtonianGrad_add_const, newtonianGrad_smul_mass,
    newtonianGrad_smul_ne_zero hδ.ne', abs_of_pos hδ]
  simp only [Pi.smul_apply, smul_smul]; congr 1; field_simp [hδ.ne']

private noncomputable def domCLE {n k : ℕ} {δ : ℝ} (hδ : δ ≠ 0) :
    augSpace n k ≃L[ℝ] rsSubmodule ((n + 1) + k) (Fin.castAdd k (Fin.last n)) × planeVec where
  toFun u := (rsAppendCLE n k (u.1, fun j ↦ u.2.1 + δ • u.2.2 j), u.2.1)
  map_add' u v := Prod.ext (Subtype.ext (funext (Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by
    dsimp only
    simp only [coe_rsAppendCLE, Fin.append_right, Submodule.coe_add, Pi.add_apply, Prod.fst_add,
      Prod.snd_add, smul_add]; abel)))) rfl
  map_smul' c u := Prod.ext (Subtype.ext (funext (Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by
    dsimp only
    simp only [coe_rsAppendCLE, Fin.append_right, RingHom.id_apply, Submodule.coe_smul_of_tower,
      Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, smul_add, smul_comm δ c])))) rfl
  invFun wx :=
    let qp := (rsAppendCLE n k).symm wx.1
    (qp.1, wx.2, fun j ↦ δ⁻¹ • (qp.2 j - wx.2))
  left_inv u := by
    dsimp only; simp only [ContinuousLinearEquiv.symm_apply_apply]
    refine Prod.ext rfl (Prod.ext rfl (funext fun j ↦ ?_))
    dsimp only; rw [add_sub_cancel_left, inv_smul_smul₀ hδ]
  right_inv wx := by
    dsimp only; refine Prod.ext ?_ rfl
    have hP : (fun j ↦ wx.2 + δ • (δ⁻¹ • (((rsAppendCLE n k).symm wx.1).2 j - wx.2))) =
        ((rsAppendCLE n k).symm wx.1).2 := funext fun _ ↦ by rw [smul_inv_smul₀ hδ, add_sub_cancel]
    rw [hP, Prod.eta, ContinuousLinearEquiv.apply_symm_apply]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private noncomputable def codCLE {n k : ℕ} {δ : ℝ} (hδ : δ ≠ 0) {μTilde : Fin k → ℝ}
    (hμTilde : ∀ j, 0 < μTilde j) :
    augSpace n k ≃L[ℝ] rsSubmodule ((n + 1) + k) (Fin.castAdd k (Fin.last n)) × planeVec where
  toFun y := (rsAppendCLE n k (y.1, fun j ↦ (δ ^ 3 * μTilde j) • (y.2.1 + δ • y.2.2 j)), y.2.1)
  map_add' y z := Prod.ext (Subtype.ext (funext (Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by
    dsimp only
    simp only [coe_rsAppendCLE, Fin.append_right, Submodule.coe_add, Pi.add_apply, Prod.fst_add,
      Prod.snd_add, smul_add]; abel)))) rfl
  map_smul' c y := Prod.ext (Subtype.ext (funext (Fin.addCases (fun _ ↦ by simp) (fun j ↦ by
    dsimp only
    simp only [coe_rsAppendCLE, Fin.append_right, RingHom.id_apply, Submodule.coe_smul_of_tower,
      Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, smul_add, smul_comm δ c,
      smul_comm (δ ^ 3 * μTilde j) c])))) rfl
  invFun wy :=
    let yL := (rsAppendCLE n k).symm wy.1
    (yL.1, wy.2, fun j ↦ δ⁻¹ • ((δ ^ 3 * μTilde j)⁻¹ • yL.2 j - wy.2))
  left_inv y := by
    dsimp only; simp only [ContinuousLinearEquiv.symm_apply_apply]
    refine Prod.ext rfl (Prod.ext rfl (funext fun j ↦ ?_))
    dsimp only
    have hc : δ ^ 3 * μTilde j ≠ 0 := mul_ne_zero (pow_ne_zero 3 hδ) (hμTilde j).ne'
    rw [inv_smul_smul₀ hc, add_sub_cancel_left, inv_smul_smul₀ hδ]
  right_inv wy := by
    dsimp only; refine Prod.ext ?_ rfl
    have hL : (fun j ↦ (δ ^ 3 * μTilde j) •
        (wy.2 + δ • (δ⁻¹ • ((δ ^ 3 * μTilde j)⁻¹ • ((rsAppendCLE n k).symm wy.1).2 j - wy.2)))) =
        ((rsAppendCLE n k).symm wy.1).2 := funext fun j ↦ by
      have hc : δ ^ 3 * μTilde j ≠ 0 := mul_ne_zero (pow_ne_zero 3 hδ) (hμTilde j).ne'
      rw [smul_inv_smul₀ hδ, add_sub_cancel, smul_inv_smul₀ hc]
    rw [hL, Prod.eta, ContinuousLinearEquiv.apply_symm_apply]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private lemma fst_codCLE_augMap_domCLE_symm {n k : ℕ} {m : Fin (n + 2) → ℝ}
    {μTilde : Fin k → ℝ} (hμTilde : ∀ j, 0 < μTilde j) (hμSum : ∑ j, μTilde j = 1)
    {δ : ℝ} (hδ : 0 < δ)
    {wx : rsSubmodule ((n + 1) + k) (Fin.castAdd k (Fin.last n)) × planeVec}
    (hx_ne : ∀ i : Fin (n + 2),
      wx.2 ≠ (comExtend (Fin.append m (δ ^ 3 • μTilde) ∘ permLast) wx.1.1)
        (permLast.symm (Fin.castAdd k i)))
    (hQP_ne : ∀ (i : Fin (n + 2)) (j : Fin k),
      (comExtend (Fin.append m (δ ^ 3 • μTilde) ∘ permLast) wx.1.1)
        (permLast.symm (Fin.natAdd (n + 2) j)) ≠
      (comExtend (Fin.append m (δ ^ 3 • μTilde) ∘ permLast) wx.1.1)
        (permLast.symm (Fin.castAdd k i))) :
    (codCLE hδ.ne' hμTilde (augMap m μTilde (δ, (domCLE hδ.ne').symm wx))).1 =
      rsMap (Fin.append m (δ ^ 3 • μTilde) ∘ permLast) (Fin.castAdd k (Fin.last n)) wx.1 := by
  let u := (domCLE hδ.ne').symm wx
  let Q := heavyConfig m μTilde δ u.1.1 u.2.1 u.2.2
  let P : Fin k → planeVec := fun j ↦ u.2.1 + δ • u.2.2 j
  have hw_eq : Fin.append u.1.1 P = wx.1.1 := by
    have hd : domCLE hδ.ne' u = wx := ContinuousLinearEquiv.apply_symm_apply _ wx
    simpa [domCLE, P] using congr_arg (fun z ↦ z.1.1) hd
  have hx_u : u.2.1 = wx.2 := rfl
  let mOrd := Fin.append m (δ ^ 3 • μTilde) ∘ permLast
  have hcom : comExtend mOrd wx.1.1 = Fin.append Q P ∘ permLast :=
    hw_eq ▸ comExtend_permLast_eq hμSum δ u.1.1 u.2.1 u.2.2
  have hQ_i : ∀ i : Fin (n + 2),
      (comExtend mOrd wx.1.1) (permLast.symm (Fin.castAdd k i)) = Q i := fun i ↦ by
    rw [hcom, Function.comp_apply, Equiv.apply_symm_apply, Fin.append_left]
  have hP_j : ∀ j : Fin k,
      (comExtend mOrd wx.1.1) (permLast.symm (Fin.natAdd (n + 2) j)) = P j := fun j ↦ by
    rw [hcom, Function.comp_apply, Equiv.apply_symm_apply, Fin.append_right]
  have hxQ : ∀ i : Fin (n + 2), u.2.1 ≠ Q i := fun i ↦ by rw [hx_u, ← hQ_i i]; exact hx_ne i
  have hPQ : ∀ (j : Fin k) (i : Fin (n + 2)), u.2.1 + δ • u.2.2 j ≠ Q i := fun j i ↦ by
    change P j ≠ Q i; rw [← hP_j j, ← hQ_i i]; exact hQP_ne i j
  have hR_red : ∀ c : Fin ((n + 1) + k), ccResidualRed mOrd wx.1.1 c =
      ccResidual (Fin.append m (δ ^ 3 • μTilde)) (Fin.append Q P)
        (permLast c.castSucc) := fun c ↦ by
    rw [ccResidualRed_apply, ccResidualTilde_apply, hcom]
    exact congr_fun
      (ccResidual_comp_finEquiv permLast (Fin.append m (δ ^ 3 • μTilde)) (Fin.append Q P))
      c.castSucc
  have hH_eq : (fun i : Fin (n + 1) ↦ ccResidual m Q i.castSucc -
      δ ^ 3 • ∑ j : Fin k, (m i.castSucc * μTilde j / ‖Q i.castSucc - P j‖ ^ 3) •
        (Q i.castSucc - P j)) = fun i : Fin (n + 1) ↦ ccResidualRed mOrd wx.1.1 (Fin.castAdd k i) :=
    funext fun i ↦ by
      rw [hR_red (Fin.castAdd k i), permLast_castSucc_castAdd, ccResidual_append_heavy,
        Finset.smul_sum]; congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Pi.smul_apply, smul_eq_mul, smul_smul]; congr 1; ring
  have hL_eq : (fun j : Fin k ↦
      (δ ^ 3 * μTilde j) • (augComp2 m μTilde (δ, u) + δ • augComp3 m μTilde (δ, u) j)) =
      fun j : Fin k ↦ ccResidualRed mOrd wx.1.1 (Fin.natAdd (n + 1) j) := funext fun j ↦ by
    rw [hR_red (Fin.natAdd (n + 1) j), permLast_castSucc_natAdd, ccResidual_append_light]
    dsimp only [Pi.smul_apply, smul_eq_mul, augComp2, augComp3]
    have hrg : restrictedGrad m Q u.2.1 + δ • restrictedGradDiffQuot m Q u.2.1 (u.2.2 j) δ =
        restrictedGrad m Q (P j) := by
      rw [smul_restrictedGradDiffQuot m hxQ (hPQ j), add_sub_cancel]
    rw [smul_add δ, ← add_assoc, hrg, ← newtonianGrad_rescaled_light hδ μTilde u.2.1 u.2.2 j]
  have hsplit_red : Fin.append
      (fun i : Fin (n + 1) ↦ ccResidualRed mOrd wx.1.1 (Fin.castAdd k i))
      (fun j : Fin k ↦ ccResidualRed mOrd wx.1.1 (Fin.natAdd (n + 1) j)) =
      ccResidualRed mOrd wx.1.1 := funext (Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp))
  rw [rsMap_apply]
  change rsAppendCLE n k (augComp1 m μTilde (δ, u),
      fun j ↦ (δ ^ 3 * μTilde j) • (augComp2 m μTilde (δ, u) + δ • augComp3 m μTilde (δ, u) j)) =
    rsProj ((n + 1) + k) (Fin.castAdd k (Fin.last n)) (ccResidualRed mOrd wx.1.1)
  rw [augComp1, hH_eq, hL_eq, ← rsProj_append, hsplit_red]

private lemma isNonDegenerateCC_at_pos_delta {n k : ℕ} {m : Fin (n + 2) → ℝ}
    (hm : ∀ i, 0 < m i) {μTilde : Fin k → ℝ} (hμTilde : ∀ j, 0 < μTilde j)
    (hμSum : ∑ j, μTilde j = 1) {δ : ℝ} (hδ : 0 < δ) {u : augSpace n k}
    (hzero : augMap m μTilde (δ, u) = 0)
    (hdiff_u : DifferentiableAt ℝ (fun u' ↦ augMap m μTilde (δ, u')) u)
    (hinv_u : (fderiv ℝ (fun u' ↦ augMap m μTilde (δ, u')) u).IsInvertible)
    (hcf_Q : IsCollisionFree (heavyConfig m μTilde δ u.1.1 u.2.1 u.2.2))
    (hcf_P : IsCollisionFree u.2.2)
    (hx_ne : ∀ i : Fin (n + 2), u.2.1 ≠ heavyConfig m μTilde δ u.1.1 u.2.1 u.2.2 i)
    (hQP_ne : ∀ (i : Fin (n + 2)) (j : Fin k),
      heavyConfig m μTilde δ u.1.1 u.2.1 u.2.2 i ≠ u.2.1 + δ • u.2.2 j)
    (hx_last_ne : (heavyConfig m μTilde δ u.1.1 u.2.1 u.2.2) (Fin.last n).castSucc 0 ≠
      (heavyConfig m μTilde δ u.1.1 u.2.1 u.2.2) (Fin.last (n + 1)) 0) :
    IsNonDegenerateCC (Fin.append m (δ ^ 3 • μTilde))
      (Fin.append (heavyConfig m μTilde δ u.1.1 u.2.1 u.2.2)
        (fun j ↦ u.2.1 + δ • u.2.2 j)) := by
  let Q := heavyConfig m μTilde δ u.1.1 u.2.1 u.2.2
  let P : Fin k → EuclideanSpace ℝ (Fin 2) := fun j ↦ u.2.1 + δ • u.2.2 j
  let mOrd := Fin.append m (δ ^ 3 • μTilde) ∘ permLast
  let qOrd := Fin.append Q P ∘ permLast
  let k₁ : Fin ((n + 1) + k) := Fin.castAdd k (Fin.last n)
  let W := rsSubmodule ((n + 1) + k) k₁
  let E₂ := EuclideanSpace ℝ (Fin 2)
  have hm_app : ∀ a : Fin ((n + 2) + k), 0 < Fin.append m (δ ^ 3 • μTilde) a :=
    Fin.addCases (fun i ↦ by simpa using hm i)
      (fun j ↦ by simpa using mul_pos (pow_pos hδ 3) (hμTilde j))
  have hmOrd : ∀ a, 0 < mOrd a := fun a ↦ hm_app (permLast a)
  have hcf_P_scaled : IsCollisionFree P := by
    have hshift : P = fun j ↦ (δ • u.2.2) j + u.2.1 := by ext j c; simp [P, add_comm]
    rw [hshift, isCollisionFree_add_const_iff, isCollisionFree_smul_iff hδ.ne']
    exact hcf_P
  have hcf_app : IsCollisionFree (Fin.append Q P) :=
    isCollisionFree_append_iff.mpr ⟨hcf_Q, hcf_P_scaled, hQP_ne⟩
  have hcf_ord : IsCollisionFree qOrd :=
    (isCollisionFree_comp_finEquiv_iff permLast (q := Fin.append Q P)).mpr hcf_app
  let wx₀ : W × E₂ := domCLE hδ.ne' u
  have hcom₀ : comExtend mOrd wx₀.1.1 = qOrd :=
    comExtend_permLast_eq (m := m) hμSum δ u.1.1 u.2.1 u.2.2
  have hinit_ord : Fin.init qOrd = wx₀.1.1 := by
    rw [← hcom₀, init_comExtend]
  have hy_ord : qOrd k₁.castSucc 1 = 0 := by
    simpa [qOrd, k₁, Q] using mem_rsSubmodule_iff.mp u.1.2
  have hwx₀_symm : (domCLE hδ.ne').symm wx₀ = u := ContinuousLinearEquiv.symm_apply_apply _ u
  have hQ_lookup : ∀ i : Fin (n + 2),
      (comExtend mOrd wx₀.1.1) (permLast.symm (Fin.castAdd k i)) = Q i := fun i ↦ by
    rw [hcom₀]; dsimp only [qOrd]
    rw [Function.comp_apply, Equiv.apply_symm_apply, Fin.append_left]
  have hP_lookup : ∀ j : Fin k,
      (comExtend mOrd wx₀.1.1) (permLast.symm (Fin.natAdd (n + 2) j)) = P j := fun j ↦ by
    rw [hcom₀]; dsimp only [qOrd]
    rw [Function.comp_apply, Equiv.apply_symm_apply, Fin.append_right]
  have hrs_zero : rsMap mOrd k₁ wx₀.1 = 0 := by
    have hfst := fst_codCLE_augMap_domCLE_symm hμTilde hμSum hδ (wx := wx₀)
      (fun i ↦ by rw [hQ_lookup]; exact hx_ne i)
      (fun i j ↦ by rw [hP_lookup, hQ_lookup]; exact (hQP_ne i j).symm)
    rw [hwx₀_symm, hzero, map_zero, Prod.fst_zero] at hfst
    exact hfst.symm
  have hrs_sol : IsReducedSystemSol mOrd k₁ qOrd := by
    rw [← hcom₀]
    exact (isReducedSystemSol_comExtend_iff wx₀.1).mpr ⟨hcom₀.symm ▸ hcf_ord, hrs_zero⟩
  have hopen : IsOpen {wx : W × E₂ |
      (∀ i : Fin (n + 2),
        wx.2 ≠ (comExtend mOrd wx.1.1) (permLast.symm (Fin.castAdd k i))) ∧
      (∀ (i : Fin (n + 2)) (j : Fin k),
        (comExtend mOrd wx.1.1) (permLast.symm (Fin.natAdd (n + 2) j)) ≠
        (comExtend mOrd wx.1.1) (permLast.symm (Fin.castAdd k i)))} := by
    have heq : {wx : W × E₂ |
        (∀ i : Fin (n + 2),
          wx.2 ≠ (comExtend mOrd wx.1.1) (permLast.symm (Fin.castAdd k i))) ∧
        (∀ (i : Fin (n + 2)) (j : Fin k),
          (comExtend mOrd wx.1.1) (permLast.symm (Fin.natAdd (n + 2) j)) ≠
          (comExtend mOrd wx.1.1) (permLast.symm (Fin.castAdd k i)))} =
        (⋂ i : Fin (n + 2),
          {wx : W × E₂ |
            wx.2 ≠ comExtendCLM mOrd (W.subtypeL wx.1) (permLast.symm (Fin.castAdd k i))}) ∩
        (⋂ (i : Fin (n + 2)) (j : Fin k),
          {wx : W × E₂ |
            comExtendCLM mOrd (W.subtypeL wx.1) (permLast.symm (Fin.natAdd (n + 2) j)) ≠
            comExtendCLM mOrd (W.subtypeL wx.1) (permLast.symm (Fin.castAdd k i))}) := by
      ext wx; simp
    rw [heq]
    exact (isOpen_iInter_of_finite fun i ↦ isOpen_ne_fun (by fun_prop) (by fun_prop)).inter
      (isOpen_iInter_of_finite fun i ↦
        isOpen_iInter_of_finite fun j ↦ isOpen_ne_fun (by fun_prop) (by fun_prop))
  have hmem₀ : wx₀ ∈ {wx : W × E₂ |
      (∀ i : Fin (n + 2),
        wx.2 ≠ (comExtend mOrd wx.1.1) (permLast.symm (Fin.castAdd k i))) ∧
      (∀ (i : Fin (n + 2)) (j : Fin k),
        (comExtend mOrd wx.1.1) (permLast.symm (Fin.natAdd (n + 2) j)) ≠
        (comExtend mOrd wx.1.1) (permLast.symm (Fin.castAdd k i)))} :=
    ⟨fun i ↦ by rw [hQ_lookup]; exact hx_ne i,
     fun i j ↦ by rw [hP_lookup, hQ_lookup]; exact (hQP_ne i j).symm⟩
  let H : W × E₂ → W := fun wx ↦
    (codCLE hδ.ne' hμTilde (augMap m μTilde (δ, (domCLE hδ.ne').symm wx))).1
  have hev_H : H =ᶠ[𝓝 wx₀] rsMap mOrd k₁ ∘ Prod.fst := by
    filter_upwards [hopen.mem_nhds hmem₀] with wx ⟨h₁, h₂⟩
    exact fst_codCLE_augMap_domCLE_symm hμTilde hμSum hδ h₁ h₂
  obtain ⟨eJ, heJ⟩ := hinv_u
  let domInvL : W × E₂ →L[ℝ] augSpace n k := (domCLE (n := n) (k := k) hδ.ne').symm
  let codL : augSpace n k →L[ℝ] W × E₂ := codCLE (n := n) (k := k) hδ.ne' hμTilde
  have hfd_H : HasFDerivAt H
      ((ContinuousLinearMap.fst ℝ W E₂).comp
        (codL.comp ((eJ : augSpace n k →L[ℝ] augSpace n k).comp domInvL))) wx₀ := by
    have hfd_u : HasFDerivAt (fun u' ↦ augMap m μTilde (δ, u'))
        (eJ : augSpace n k →L[ℝ] augSpace n k) (domInvL wx₀) := by
      change HasFDerivAt _ _ ((domCLE hδ.ne').symm wx₀)
      rw [hwx₀_symm, heJ]; exact hdiff_u.hasFDerivAt
    exact (ContinuousLinearMap.fst ℝ W E₂).hasFDerivAt.comp wx₀
      (codL.hasFDerivAt.comp wx₀ (hfd_u.comp wx₀ domInvL.hasFDerivAt))
  have hfd_rs : HasFDerivAt (rsMap mOrd k₁ ∘ Prod.fst)
      ((fderiv ℝ (rsMap mOrd k₁) wx₀.1).comp (ContinuousLinearMap.fst ℝ W E₂)) wx₀ :=
    (differentiableAt_rsMap mOrd k₁ (hcom₀.symm ▸ hcf_ord)).hasFDerivAt.comp wx₀ hasFDerivAt_fst
  have hcomp_eq : (fderiv ℝ (rsMap mOrd k₁) wx₀.1).comp (ContinuousLinearMap.fst ℝ W E₂) =
      (ContinuousLinearMap.fst ℝ W E₂).comp
        (codL.comp ((eJ : augSpace n k →L[ℝ] augSpace n k).comp domInvL)) :=
    (hfd_rs.congr_of_eventuallyEq hev_H).unique hfd_H
  have hsurj_comp : Function.Surjective
      ((fderiv ℝ (rsMap mOrd k₁) wx₀.1).comp (ContinuousLinearMap.fst ℝ W E₂)) := by
    rw [hcomp_eq]
    have hfst_surj : Function.Surjective (ContinuousLinearMap.fst ℝ W E₂) := fun w ↦ ⟨(w, 0), rfl⟩
    exact hfst_surj.comp
      ((codCLE (n := n) (k := k) hδ.ne' hμTilde).surjective.comp
        (eJ.surjective.comp (domCLE (n := n) (k := k) hδ.ne').symm.surjective))
  have hsurj_rs : Function.Surjective (fderiv ℝ (rsMap mOrd k₁) wx₀.1).toLinearMap := fun z ↦ by
    obtain ⟨wx, hwx⟩ := hsurj_comp z
    exact ⟨wx.1, hwx⟩
  have hbij_rs : Function.Bijective (fderiv ℝ (rsMap mOrd k₁) ⟨Fin.init qOrd, hy_ord⟩) := by
    have hsub_eq : (⟨Fin.init qOrd, hy_ord⟩ : W) = wx₀.1 := Subtype.ext hinit_ord
    rw [hsub_eq]
    exact ⟨LinearMap.injective_iff_surjective.mpr hsurj_rs, hsurj_rs⟩
  have hnd_rs : IsNonDegenerateRSSol mOrd k₁ qOrd :=
    isNonDegenerateRSSol_iff.mpr ⟨hy_ord, hrs_sol, hbij_rs⟩
  have hx_ord_ne : qOrd k₁.castSucc 0 ≠ qOrd (Fin.last ((n + 1) + k)) 0 := by
    dsimp only [qOrd, k₁]
    rw [Function.comp_apply, permLast_castSucc_castAdd, Fin.append_left,
      Function.comp_apply, permLast_last, Fin.append_left]
    exact hx_last_ne
  have hnd_ord : IsNonDegenerateCC mOrd qOrd :=
    isNonDegenerateCC_of_isNonDegenerateRSSol hmOrd hnd_rs hx_ord_ne
  exact (isNonDegenerateCC_comp_finEquiv_iff permLast).mp hnd_ord

private lemma isBigO_heavy_aligned_implicitSol {n k : ℕ}
    {m : Fin (n + 2) → ℝ} {μTilde : Fin k → ℝ}
    {qSub₀ : rsSubmodule (n + 1) (Fin.last n)}
    (hcf_Q₀ : IsCollisionFree (comExtend m qSub₀.1))
    (hrs_zero₀ : rsMap m (Fin.last n) qSub₀ = 0)
    (hbij₁ : Function.Bijective (fderiv ℝ (rsMap m (Fin.last n)) qSub₀))
    {xStar : EuclideanSpace ℝ (Fin 2)}
    (hxStar : IsRestrictedCC m (comExtend m qSub₀.1) xStar)
    {Phat : Fin k → EuclideanSpace ℝ (Fin 2)}
    {uSol : ℝ → augSpace n k}
    (huSol_zero : uSol 0 = (qSub₀, xStar, Phat))
    (huSol_cd : ContDiffAt ℝ ⊤ uSol 0)
    (huSol_eq : ∀ᶠ δ in 𝓝 (0 : ℝ), augMap m μTilde (δ, uSol δ) = 0) :
    (fun δ ↦ heavyConfig m μTilde δ (uSol δ).1.1 (uSol δ).2.1 (uSol δ).2.2 -
      comExtend m qSub₀.1) =O[𝓝 (0 : ℝ)] (fun δ ↦ δ ^ 3) := by
  let RSub := rsSubmodule (n + 1) (Fin.last n)
  let Qhat := comExtend m qSub₀.1
  let u₀ : augSpace n k := (qSub₀, xStar, Phat)
  let Qsol : ℝ → Fin (n + 2) → EuclideanSpace ℝ (Fin 2) :=
    fun δ ↦ heavyConfig m μTilde δ (uSol δ).1.1 (uSol δ).2.1 (uSol δ).2.2
  let Psol : ℝ → Fin k → EuclideanSpace ℝ (Fin 2) := fun δ j ↦ (uSol δ).2.1 + δ • (uSol δ).2.2 j
  have huSol_tendsto : Tendsto uSol (𝓝 0) (𝓝 u₀) := by
    rw [show u₀ = uSol 0 from huSol_zero.symm]; exact huSol_cd.continuousAt.tendsto
  have huSol_1 : Tendsto (fun δ ↦ (uSol δ).1) (𝓝 0) (𝓝 qSub₀) :=
    continuous_fst.continuousAt.tendsto.comp huSol_tendsto
  have hQsol_cd : ContDiffAt ℝ ⊤ Qsol 0 :=
    (contDiff_heavyConfig m μTilde).contDiffAt.comp 0 (contDiffAt_id.prodMk huSol_cd)
  have hQsol_zero : Qsol 0 = Qhat := by
    change heavyConfig m μTilde 0 (uSol 0).1.1 (uSol 0).2.1 (uSol 0).2.2 = Qhat
    rw [huSol_zero, heavyConfig_zero]
  have hQsol_tendsto : Tendsto Qsol (𝓝 0) (𝓝 Qhat) := hQsol_zero ▸ hQsol_cd.continuousAt.tendsto
  have hcom_tendsto : Tendsto (fun δ ↦ comExtend m (uSol δ).1.1) (𝓝 0) (𝓝 Qhat) := by
    have hcont : Continuous (fun q : RSub ↦ comExtend m q.1) := by
      have heq : (fun q : RSub ↦ comExtend m q.1) =
          fun q ↦ comExtendCLM m (RSub.subtypeL q) := by ext q; simp
      rw [heq]; fun_prop
    exact (hcont.continuousAt (x := qSub₀)).tendsto.comp huSol_1
  have hQ_sub_com_O : (fun δ ↦ Qsol δ - comExtend m (uSol δ).1.1)
      =O[𝓝 (0 : ℝ)] (fun δ ↦ δ ^ 3) := by
    let tail : ℝ → Fin (n + 2) → EuclideanSpace ℝ (Fin 2) := fun δ ↦
      -Pi.single (Fin.last (n + 1)) ((m (Fin.last (n + 1)))⁻¹ •
        ((uSol δ).2.1 + δ • ∑ j : Fin k, μTilde j • (uSol δ).2.2 j))
    have htail_cd : ContDiffAt ℝ ⊤ tail 0 := by
      refine contDiffAt_pi.mpr (Fin.lastCases ?_ fun i ↦ ?_)
      · simp only [tail, Pi.neg_apply, Pi.single_eq_same]
        exact ((contDiffAt_const (c := (m (Fin.last (n + 1)))⁻¹)).smul
          (huSol_cd.snd.fst.add (contDiffAt_id.smul (ContDiffAt.sum fun j _ ↦
            (contDiffAt_const (c := μTilde j)).smul
              ((contDiffAt_pi.mp huSol_cd.snd.snd) j))))).neg
      · simp only [tail, Pi.neg_apply, Pi.single_eq_of_ne (Fin.castSucc_ne_last i), neg_zero]
        exact contDiffAt_const
    have htail_O :=
      htail_cd.continuousAt.norm.isBoundedUnder_le.isBigO_const (one_ne_zero : (1 : ℝ) ≠ 0)
    refine ((Asymptotics.isBigO_refl (fun δ : ℝ ↦ δ ^ 3) (𝓝 0)).smul htail_O).congr' ?_
      (EventuallyEq.of_eq (funext fun δ ↦ by simp))
    exact EventuallyEq.of_eq (funext fun δ ↦
      (heavyConfig_sub_comExtend m μTilde δ (uSol δ).1.1 (uSol δ).2.1 (uSol δ).2.2).symm)
  have hR_diff_O : (fun δ ↦ ccResidual m (Qsol δ) - ccResidual m (comExtend m (uSol δ).1.1))
      =O[𝓝 (0 : ℝ)] (fun δ ↦ δ ^ 3) :=
    (((contDiffAt_ccResidual (r := ⊤) m hcf_Q₀).hasStrictFDerivAt_fderiv
      (by simp)).isBigO_sub.comp_tendsto
      (hQsol_tendsto.prodMk_nhds hcom_tendsto)).trans hQ_sub_com_O
  have hpert_O : (fun δ : ℝ ↦ rsProj (n + 1) (Fin.last n) (fun i : Fin (n + 1) ↦
        δ ^ 3 • ∑ j : Fin k, (m i.castSucc * μTilde j /
          ‖Qsol δ i.castSucc - Psol δ j‖ ^ 3) • (Qsol δ i.castSucc - Psol δ j)))
      =O[𝓝 (0 : ℝ)] (fun δ ↦ δ ^ 3) := by
    let vec : ℝ → Fin (n + 1) → EuclideanSpace ℝ (Fin 2) := fun δ i ↦
      ∑ j : Fin k, (m i.castSucc * μTilde j / ‖Qsol δ i.castSucc - Psol δ j‖ ^ 3) •
        (Qsol δ i.castSucc - Psol δ j)
    have hvec_cd : ContDiffAt ℝ ⊤ (fun δ ↦ rsProj (n + 1) (Fin.last n) (vec δ)) 0 := by
      refine (rsProj (n + 1) (Fin.last n)).contDiff.contDiffAt.comp 0
        (contDiffAt_pi.mpr fun i ↦ ContDiffAt.sum fun j _ ↦ ?_)
      have hd_cd : ContDiffAt ℝ ⊤ (fun δ ↦ Qsol δ i.castSucc - Psol δ j) 0 :=
        ((contDiffAt_pi.mp hQsol_cd) i.castSucc).sub
          (huSol_cd.snd.fst.add (contDiffAt_id.smul ((contDiffAt_pi.mp huSol_cd.snd.snd) j)))
      have hd_ne : Qsol 0 i.castSucc - Psol 0 j ≠ 0 := by
        have hP0 : Psol 0 j = xStar := by
          change (uSol 0).2.1 + (0 : ℝ) • (uSol 0).2.2 j = xStar; rw [huSol_zero]; simp
        rw [hQsol_zero, hP0]; exact sub_ne_zero.mpr (hxStar.ne_heavy i.castSucc).symm
      exact (contDiffAt_const.div ((hd_cd.norm ℝ hd_ne).pow 3)
        (pow_ne_zero 3 (norm_ne_zero_iff.mpr hd_ne))).smul hd_cd
    have hvec_O :=
      hvec_cd.continuousAt.norm.isBoundedUnder_le.isBigO_const (one_ne_zero : (1 : ℝ) ≠ 0)
    refine ((Asymptotics.isBigO_refl (fun δ : ℝ ↦ δ ^ 3) (𝓝 0)).smul hvec_O).congr' ?_
      (EventuallyEq.of_eq (funext fun δ ↦ by simp))
    exact EventuallyEq.of_eq (funext fun δ ↦ by rw [← (rsProj (n + 1) (Fin.last n)).map_smul]; rfl)
  have hrsMap_O : (fun δ ↦ rsMap m (Fin.last n) (uSol δ).1)
      =O[𝓝 (0 : ℝ)] (fun δ ↦ δ ^ 3) := by
    let initProj : (Fin (n + 2) → EuclideanSpace ℝ (Fin 2)) →L[ℝ] RSub :=
      (rsProj (n + 1) (Fin.last n)).comp
        (ContinuousLinearMap.pi fun i : Fin (n + 1) ↦ ContinuousLinearMap.proj i.castSucc)
    have hinit_diff_O := (initProj.isBigO_comp _ _).trans hR_diff_O
    have hev_rs : (fun δ ↦ rsMap m (Fin.last n) (uSol δ).1) =ᶠ[𝓝 (0 : ℝ)]
        fun δ ↦ rsProj (n + 1) (Fin.last n) (fun i : Fin (n + 1) ↦ δ ^ 3 • ∑ j : Fin k,
            (m i.castSucc * μTilde j / ‖Qsol δ i.castSucc - Psol δ j‖ ^ 3) •
              (Qsol δ i.castSucc - Psol δ j)) -
          initProj (ccResidual m (Qsol δ) - ccResidual m (comExtend m (uSol δ).1.1)) := by
      filter_upwards [huSol_eq] with δ hδ
      have hc₁ : augComp1 m μTilde (δ, uSol δ) = 0 := congr_arg Prod.fst hδ
      have harg : (fun i : Fin (n + 1) ↦ ccResidual m (Qsol δ) i.castSucc - δ ^ 3 • ∑ j : Fin k,
            (m i.castSucc * μTilde j / ‖Qsol δ i.castSucc - Psol δ j‖ ^ 3) •
              (Qsol δ i.castSucc - Psol δ j)) =
          (fun i ↦ ccResidual m (Qsol δ) i.castSucc) - fun i ↦ δ ^ 3 • ∑ j : Fin k,
            (m i.castSucc * μTilde j / ‖Qsol δ i.castSucc - Psol δ j‖ ^ 3) •
              (Qsol δ i.castSucc - Psol δ j) := rfl
      have hsub_map : rsProj (n + 1) (Fin.last n)
            (fun i : Fin (n + 1) ↦ ccResidual m (Qsol δ) i.castSucc) -
          rsProj (n + 1) (Fin.last n) (fun i : Fin (n + 1) ↦ δ ^ 3 • ∑ j : Fin k,
            (m i.castSucc * μTilde j / ‖Qsol δ i.castSucc - Psol δ j‖ ^ 3) •
              (Qsol δ i.castSucc - Psol δ j)) = 0 := by rw [← map_sub, ← harg]; exact hc₁
      have hrs_init : initProj (ccResidual m (comExtend m (uSol δ).1.1)) =
          rsMap m (Fin.last n) (uSol δ).1 := by
        rw [rsMap_apply]
        exact congr_arg (rsProj (n + 1) (Fin.last n)) (funext fun i ↦ by simp [ccResidualRed_apply])
      have hsplit : initProj (ccResidual m (Qsol δ) - ccResidual m (comExtend m (uSol δ).1.1)) =
          rsProj (n + 1) (Fin.last n) (fun i : Fin (n + 1) ↦ ccResidual m (Qsol δ) i.castSucc) -
            rsMap m (Fin.last n) (uSol δ).1 := by rw [map_sub, hrs_init]; rfl
      rw [hsplit, sub_eq_zero.mp hsub_map, sub_sub_cancel]
    exact (hpert_O.sub hinit_diff_O).congr' hev_rs.symm EventuallyEq.rfl
  have hqSub_O : (fun δ ↦ (uSol δ).1 - qSub₀) =O[𝓝 (0 : ℝ)] (fun δ ↦ δ ^ 3) :=
    (isBigO_sub_of_hasFDerivAt_bijective
      (differentiableAt_rsMap m (Fin.last n) hcf_Q₀).hasFDerivAt
      hrs_zero₀ hbij₁ huSol_1).trans hrsMap_O
  let comL : RSub →L[ℝ] (Fin (n + 2) → EuclideanSpace ℝ (Fin 2)) :=
    (comExtendCLM m).comp RSub.subtypeL
  have hcom_O : (fun δ ↦ comExtend m (uSol δ).1.1 - Qhat) =O[𝓝 (0 : ℝ)] (fun δ ↦ δ ^ 3) := by
    have heq : (fun δ ↦ comExtend m (uSol δ).1.1 - Qhat) =
        fun δ ↦ comL ((uSol δ).1 - qSub₀) := funext fun δ ↦ by
      change comExtend m (uSol δ).1.1 - comExtend m qSub₀.1 =
        comExtendCLM m ((uSol δ).1.1 - qSub₀.1)
      rw [map_sub, coe_comExtendCLM]
    rw [heq]; exact (comL.isBigO_comp _ _).trans hqSub_O
  exact (hQ_sub_com_O.add hcom_O).congr'
    (EventuallyEq.of_eq (funext fun δ ↦ by simp [Qsol, Qhat])) EventuallyEq.rfl

private lemma isBigO_light_aligned_implicitSol {n k : ℕ}
    {m : Fin (n + 2) → ℝ} {μTilde : Fin k → ℝ}
    {qSub₀ : rsSubmodule (n + 1) (Fin.last n)}
    {xStar : EuclideanSpace ℝ (Fin 2)}
    (hxStar : IsNonDegenerateRestrictedCC m (comExtend m qSub₀.1) xStar)
    {Phat : Fin k → EuclideanSpace ℝ (Fin 2)}
    {uSol : ℝ → augSpace n k}
    (huSol_zero : uSol 0 = (qSub₀, xStar, Phat))
    (huSol_cd : ContDiffAt ℝ ⊤ uSol 0)
    (huSol_eq : ∀ᶠ δ in 𝓝 (0 : ℝ), augMap m μTilde (δ, uSol δ) = 0)
    (hQsol_O : (fun δ ↦ heavyConfig m μTilde δ (uSol δ).1.1 (uSol δ).2.1 (uSol δ).2.2 -
      comExtend m qSub₀.1) =O[𝓝 (0 : ℝ)] (fun δ ↦ δ ^ 3)) :
    ∀ j : Fin k,
      (fun δ ↦ ((uSol δ).2.1 + δ • (uSol δ).2.2 j) - (xStar + δ • Phat j))
        =O[𝓝 (0 : ℝ)] (fun δ ↦ δ ^ 2) := by
  let RSub := rsSubmodule (n + 1) (Fin.last n)
  let Qhat := comExtend m qSub₀.1
  let u₀ : augSpace n k := (qSub₀, xStar, Phat)
  let Qsol : ℝ → Fin (n + 2) → EuclideanSpace ℝ (Fin 2) :=
    fun δ ↦ heavyConfig m μTilde δ (uSol δ).1.1 (uSol δ).2.1 (uSol δ).2.2
  have huSol_diff : DifferentiableAt ℝ uSol 0 := huSol_cd.differentiableAt (by simp)
  have huSol_tendsto : Tendsto uSol (𝓝 0) (𝓝 u₀) := by
    rw [show u₀ = uSol 0 from huSol_zero.symm]; exact huSol_diff.continuousAt.tendsto
  have huSol_21 : Tendsto (fun δ ↦ (uSol δ).2.1) (𝓝 0) (𝓝 xStar) :=
    (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp huSol_tendsto
  have hQsol_zero : Qsol 0 = Qhat := by
    change heavyConfig m μTilde 0 (uSol 0).1.1 (uSol 0).2.1 (uSol 0).2.2 = Qhat
    rw [huSol_zero, heavyConfig_zero]
  have hQsol_tendsto : Tendsto Qsol (𝓝 0) (𝓝 Qhat) :=
    hQsol_zero ▸ ((contDiff_heavyConfig m μTilde).contDiffAt.comp 0
      (contDiffAt_id.prodMk huSol_cd)).continuousAt.tendsto
  have hx_O : (fun δ ↦ (uSol δ).2.1 - xStar) =O[𝓝 (0 : ℝ)] (fun δ ↦ δ ^ 3) := by
    have hrg_strict := (contDiffAt_restrictedGrad_uncurry m
      (qp := (Qhat, xStar)) hxStar.isRestrictedCC.ne_heavy).hasStrictFDerivAt_fderiv (by simp)
    have hrg_diff_O : (fun δ ↦ restrictedGrad m (Qsol δ) (uSol δ).2.1 -
          restrictedGrad m Qhat (uSol δ).2.1) =O[𝓝 (0 : ℝ)] (fun δ ↦ δ ^ 3) := by
      have hp1 := hQsol_tendsto.prodMk_nhds huSol_21
      have hp2 := (tendsto_const_nhds (x := Qhat)).prodMk_nhds huSol_21
      let inlQ := ContinuousLinearMap.inl ℝ
        (Fin (n + 2) → EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
      have hpair_O : (fun δ ↦ (Qsol δ, (uSol δ).2.1) - (Qhat, (uSol δ).2.1))
          =O[𝓝 (0 : ℝ)] (fun δ ↦ δ ^ 3) := by
        have heq : (fun δ ↦ (Qsol δ, (uSol δ).2.1) - (Qhat, (uSol δ).2.1)) =
            fun δ ↦ inlQ (Qsol δ - Qhat) := by ext δ <;> simp [inlQ]
        rw [heq]; exact (inlQ.isBigO_comp _ _).trans hQsol_O
      exact (hrg_strict.isBigO_sub.comp_tendsto (hp1.prodMk_nhds hp2)).trans hpair_O
    have hrg_Qhat_O : (fun δ ↦ restrictedGrad m Qhat (uSol δ).2.1)
        =O[𝓝 (0 : ℝ)] (fun δ ↦ δ ^ 3) := by
      have hev_rg : (fun δ ↦ restrictedGrad m Qhat (uSol δ).2.1) =ᶠ[𝓝 (0 : ℝ)]
          fun δ ↦ -(restrictedGrad m (Qsol δ) (uSol δ).2.1 -
            restrictedGrad m Qhat (uSol δ).2.1) := by
        filter_upwards [huSol_eq] with δ hδ
        have hc₂ : restrictedGrad m (Qsol δ) (uSol δ).2.1 = 0 := congr_arg (fun z ↦ z.2.1) hδ
        rw [hc₂, zero_sub, neg_neg]
      exact hrg_diff_O.neg_left.congr' hev_rg.symm EventuallyEq.rfl
    exact (isBigO_sub_of_hasFDerivAt_bijective
      (hasFDerivAt_restrictedGrad m hxStar.isRestrictedCC.ne_heavy)
      hxStar.isRestrictedCC.restrictedGrad_eq_zero hxStar.bijective_restrictedHessian
      huSol_21).trans hrg_Qhat_O
  intro j
  have hPtilde_O : (fun δ ↦ (uSol δ).2.2 j - Phat j) =O[𝓝 (0 : ℝ)] (fun δ ↦ δ) := by
    have hu_O : (fun δ ↦ uSol δ - u₀) =O[𝓝 (0 : ℝ)] (fun δ ↦ δ) := by
      simpa [u₀, huSol_zero] using huSol_diff.isBigO_sub
    let proj_j : augSpace n k →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (ContinuousLinearMap.proj j).comp
        ((ContinuousLinearMap.snd ℝ planeVec (Fin k → planeVec)).comp
          (ContinuousLinearMap.snd ℝ RSub (planeVec × (Fin k → planeVec))))
    exact ((proj_j.isBigO_comp _ _).trans hu_O).congr'
      (EventuallyEq.of_eq (funext fun _ ↦ rfl)) EventuallyEq.rfl
  have hx_O2 := hx_O.trans isBigO_pow_three_pow_two
  have hsmul_O2 : (fun δ : ℝ ↦ δ • ((uSol δ).2.2 j - Phat j))
      =O[𝓝 (0 : ℝ)] (fun δ ↦ δ ^ 2) :=
    ((Asymptotics.isBigO_refl (fun δ : ℝ ↦ δ) (𝓝 0)).smul hPtilde_O).congr'
      EventuallyEq.rfl (EventuallyEq.of_eq (funext fun δ ↦ by simp [sq]))
  exact (hx_O2.add hsmul_O2).congr'
    (EventuallyEq.of_eq (funext fun δ ↦ by simp only [smul_sub]; abel_nf)) EventuallyEq.rfl

private theorem exists_continuation_aligned {n k : ℕ}
    {m : Fin (n + 2) → ℝ} (hm : ∀ i, 0 < m i)
    {Qhat : Fin (n + 2) → EuclideanSpace ℝ (Fin 2)}
    (hQhat_rs : IsNonDegenerateRSSol m (Fin.last n) Qhat)
    (hQhat_xne : Qhat (Fin.last n).castSucc 0 ≠ Qhat (Fin.last (n + 1)) 0)
    {xStar : EuclideanSpace ℝ (Fin 2)} (hxStar : IsNonDegenerateRestrictedCC m Qhat xStar)
    {μTilde : Fin k → ℝ} (hμTilde : ∀ j, 0 < μTilde j) (hμSum : ∑ j, μTilde j = 1)
    {Phat : Fin k → EuclideanSpace ℝ (Fin 2)}
    (hPhat : IsNonDegenerateInducedCC m Qhat xStar μTilde Phat) :
    ∃ (Q : ℝ → Fin (n + 2) → EuclideanSpace ℝ (Fin 2))
      (P : ℝ → Fin k → EuclideanSpace ℝ (Fin 2)),
      (∀ᶠ Θ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        IsNonDegenerateCC (Fin.append m (Θ • μTilde)) (Fin.append (Q Θ) (P Θ))) ∧
      (∀ i : Fin (n + 2),
        (fun Θ ↦ Q Θ i - Qhat i) =O[nhdsWithin (0 : ℝ) (Set.Ioi 0)] (fun Θ ↦ Θ)) ∧
      (∀ j : Fin k,
        (fun Θ ↦ P Θ j - (xStar + Θ ^ ((1 : ℝ) / 3) • Phat j))
          =O[nhdsWithin (0 : ℝ) (Set.Ioi 0)] (fun Θ ↦ Θ ^ ((2 : ℝ) / 3))) := by
  let RSub := rsSubmodule (n + 1) (Fin.last n)
  let E₂ := EuclideanSpace ℝ (Fin 2)
  let U := augSpace n k
  have : CompleteSpace RSub := FiniteDimensional.completeSpace ℝ RSub
  obtain ⟨hy₀, hrs_sol, hbij₁⟩ := isNonDegenerateRSSol_iff.mp hQhat_rs
  obtain ⟨hcf_Qhat, hlast_Qhat, _, _, _⟩ := isReducedSystemSol_iff.mp hrs_sol
  let qSub₀ : RSub := ⟨Fin.init Qhat, hy₀⟩
  have hext₀ : comExtend m qSub₀.1 = Qhat := by
    ext j; refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · rw [comExtend_last, hlast_Qhat]
    · simp [qSub₀, Fin.init]
  have hcf_Q₀ : IsCollisionFree (comExtend m qSub₀.1) := hext₀.symm ▸ hcf_Qhat
  have hxStar₀ : IsNonDegenerateRestrictedCC m (comExtend m qSub₀.1) xStar := hext₀.symm ▸ hxStar
  have hPhat₀ : IsNonDegenerateInducedCC m (comExtend m qSub₀.1) xStar μTilde Phat :=
    hext₀.symm ▸ hPhat
  let u₀ : U := (qSub₀, xStar, Phat)
  have hcd_aug : ContDiffAt ℝ ⊤ (augMap m μTilde) (0, u₀) :=
    contDiffAt_augMap_base m μTilde hcf_Q₀ hxStar₀.isRestrictedCC.ne_heavy
      hPhat₀.isInducedCC.isCollisionFree
  have hinv₀ : (fderiv ℝ (augMap m μTilde) (0, u₀) ∘L
      ContinuousLinearMap.inr ℝ ℝ U).IsInvertible :=
    isInvertible_fderiv_augMap_inr hμTilde hcf_Q₀ hbij₁ hxStar₀ hPhat₀
  have hzero_base : augMap m μTilde (0, u₀) = 0 :=
    augMap_zero_base hμTilde (hext₀.symm ▸ hrs_sol) hxStar₀.isRestrictedCC hPhat₀.isInducedCC
  let uSol : ℝ → U := hcd_aug.implicitFunction (by simp) hinv₀
  have huSol_zero : uSol 0 = u₀ := hcd_aug.implicitFunction_apply_self (by simp) hinv₀
  have huSol_cd : ContDiffAt ℝ ⊤ uSol 0 := hcd_aug.contDiffAt_implicitFunction (by simp) hinv₀
  have huSol_tendsto : Tendsto uSol (𝓝 0) (𝓝 u₀) :=
    huSol_zero ▸ huSol_cd.continuousAt.tendsto
  have huSol_21 : Tendsto (fun δ ↦ (uSol δ).2.1) (𝓝 0) (𝓝 xStar) :=
    (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp huSol_tendsto
  have huSol_22 : Tendsto (fun δ ↦ (uSol δ).2.2) (𝓝 0) (𝓝 Phat) :=
    (continuous_snd.comp continuous_snd).continuousAt.tendsto.comp huSol_tendsto
  have huSol_eq : ∀ᶠ δ in 𝓝 (0 : ℝ), augMap m μTilde (δ, uSol δ) = 0 := by
    filter_upwards [hcd_aug.eventually_apply_implicitFunction (by simp) hinv₀] with δ hδ
    exact hδ.trans hzero_base
  let Qsol : ℝ → Fin (n + 2) → E₂ :=
    fun δ ↦ heavyConfig m μTilde δ (uSol δ).1.1 (uSol δ).2.1 (uSol δ).2.2
  let Psol : ℝ → Fin k → E₂ := fun δ j ↦ (uSol δ).2.1 + δ • (uSol δ).2.2 j
  have hQsol_O₀ := isBigO_heavy_aligned_implicitSol hcf_Q₀
    (((isReducedSystemSol_comExtend_iff qSub₀).mp (hext₀.symm ▸ hrs_sol)).2)
    hbij₁ hxStar₀.isRestrictedCC huSol_zero huSol_cd huSol_eq
  have hPsol_O := isBigO_light_aligned_implicitSol hxStar₀ huSol_zero huSol_cd huSol_eq hQsol_O₀
  have hQsol_O : (fun δ ↦ Qsol δ - Qhat) =O[𝓝 (0 : ℝ)] (fun δ ↦ δ ^ 3) := by
    simpa only [hext₀] using hQsol_O₀
  have hQsol_tendsto : Tendsto Qsol (𝓝 0) (𝓝 Qhat) := by
    have hcont : ContinuousAt
        (fun p : ℝ × U ↦ heavyConfig m μTilde p.1 p.2.1.1 p.2.2.1 p.2.2.2) (0, u₀) :=
      (contDiff_heavyConfig m μTilde).continuous.continuousAt
    have hval : heavyConfig m μTilde 0 u₀.1.1 u₀.2.1 u₀.2.2 = Qhat := by
      rw [heavyConfig_zero]; exact hext₀
    exact (hval ▸ hcont.tendsto).comp (tendsto_id.prodMk_nhds huSol_tendsto)
  have hev_nd_delta : ∀ᶠ δ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      IsNonDegenerateCC (Fin.append m (δ ^ 3 • μTilde)) (Fin.append (Qsol δ) (Psol δ)) := by
    have hcd1_ev : ∀ᶠ z in 𝓝 ((0 : ℝ), u₀), ContDiffAt ℝ 1 (augMap m μTilde) z :=
      (hcd_aug.of_le (by simp : (1 : ℕ∞ω) ≤ ⊤)).eventually (by simp)
    let Φ : ℝ × U → (U →L[ℝ] U) :=
      fun z ↦ (fderiv ℝ (augMap m μTilde) z).comp (ContinuousLinearMap.inr ℝ ℝ U)
    have hΦ_cont : ContinuousAt Φ (0, u₀) :=
      (((ContinuousLinearMap.compL ℝ U (ℝ × U) U).flip
        (ContinuousLinearMap.inr ℝ ℝ U)).continuous.continuousAt).comp
        (hcd_aug.continuousAt_fderiv (by simp))
    have hdiff_inv_ev : ∀ᶠ δ in 𝓝 (0 : ℝ),
        DifferentiableAt ℝ (fun u' ↦ augMap m μTilde (δ, u')) (uSol δ) ∧
          (fderiv ℝ (fun u' ↦ augMap m μTilde (δ, u')) (uSol δ)).IsInvertible := by
      filter_upwards [(tendsto_id.prodMk_nhds huSol_tendsto).eventually
        (hcd1_ev.and (hΦ_cont.eventually hinv₀.eventually_nhds))] with δ ⟨hcd1, hinv_z⟩
      have hfd : HasFDerivAt (fun u' : U ↦ augMap m μTilde (δ, u')) (Φ (δ, uSol δ)) (uSol δ) :=
        (hcd1.differentiableAt one_ne_zero).hasFDerivAt.comp (uSol δ)
          ((hasFDerivAt_const δ (uSol δ)).prodMk (hasFDerivAt_id (uSol δ)))
      exact ⟨hfd.differentiableAt, hfd.fderiv.symm ▸ hinv_z⟩
    have hx_ne_ev : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ i : Fin (n + 2), (uSol δ).2.1 ≠ Qsol δ i :=
      eventually_all.mpr fun i ↦
        (huSol_21.prodMk_nhds ((tendsto_pi_nhds.mp hQsol_tendsto) i)).eventually
          ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds
            (hxStar.isRestrictedCC.ne_heavy i))
    have hQP_ne_ev : ∀ᶠ δ in 𝓝 (0 : ℝ),
        ∀ (i : Fin (n + 2)) (j : Fin k), Qsol δ i ≠ Psol δ j :=
      eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦
        (((tendsto_pi_nhds.mp hQsol_tendsto) i).prodMk_nhds
          (by simpa using huSol_21.add (tendsto_id.smul ((tendsto_pi_nhds.mp huSol_22) j)))
        ).eventually ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds
          (hxStar.isRestrictedCC.ne_heavy i).symm)
    have hx_last_ev : ∀ᶠ δ in 𝓝 (0 : ℝ),
        Qsol δ (Fin.last n).castSucc 0 ≠ Qsol δ (Fin.last (n + 1)) 0 := by
      have hc0 : Continuous (fun v : E₂ ↦ v 0) :=
        (PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 2 ↦ ℝ) 0).continuous
      exact ((hc0.continuousAt.tendsto.comp
          ((tendsto_pi_nhds.mp hQsol_tendsto) (Fin.last n).castSucc)).prodMk_nhds
        (hc0.continuousAt.tendsto.comp
          ((tendsto_pi_nhds.mp hQsol_tendsto) (Fin.last (n + 1))))).eventually
        ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds hQhat_xne)
    have hall := huSol_eq.and (hdiff_inv_ev.and
      ((hQsol_tendsto.eventually (isOpen_isCollisionFree.mem_nhds hcf_Qhat)).and
        ((huSol_22.eventually (isOpen_isCollisionFree.mem_nhds hPhat.isInducedCC.isCollisionFree)
          ).and (hx_ne_ev.and (hQP_ne_ev.and hx_last_ev)))))
    filter_upwards [nhdsWithin_le_nhds hall, self_mem_nhdsWithin] with δ
      ⟨hz, ⟨hd_u, hinv_u⟩, hcfQ, hcfP, hxne, hQPne, hxlast⟩ (hδ : 0 < δ)
    exact isNonDegenerateCC_at_pos_delta hm hμTilde hμSum hδ hz hd_u hinv_u hcfQ hcfP hxne hQPne
      hxlast
  let cbrt : ℝ → ℝ := fun Θ ↦ Θ ^ ((1 : ℝ) / 3)
  have hcbrt_nhds : Tendsto cbrt (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (𝓝 0) := by
    have hc : ContinuousAt cbrt 0 :=
      Real.continuousAt_rpow_const 0 ((1 : ℝ) / 3) (Or.inr (by positivity))
    simpa [cbrt, Real.zero_rpow (by norm_num : ((1 : ℝ) / 3) ≠ 0)] using
      hc.tendsto.mono_left nhdsWithin_le_nhds
  have hcbrt_pos : Tendsto cbrt (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within cbrt hcbrt_nhds
      (eventually_mem_nhdsWithin.mono fun Θ (hΘ : 0 < Θ) ↦ Real.rpow_pos_of_pos hΘ _)
  have hcbrt_cube : ∀ Θ : ℝ, 0 < Θ → (cbrt Θ) ^ 3 = Θ := fun Θ hΘ ↦ by
    rw [← Real.rpow_natCast (cbrt Θ) 3, ← Real.rpow_mul hΘ.le]; norm_num
  refine ⟨fun Θ ↦ Qsol (cbrt Θ), fun Θ ↦ Psol (cbrt Θ), ?_, ?_, ?_⟩
  · filter_upwards [hcbrt_pos.eventually hev_nd_delta, self_mem_nhdsWithin] with Θ hnd
      (hΘ : 0 < Θ)
    simpa [hcbrt_cube Θ hΘ] using hnd
  · intro i
    have hi_O : (fun δ ↦ Qsol δ i - Qhat i) =O[𝓝 (0 : ℝ)] (fun δ ↦ δ ^ 3) :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 2) ↦ E₂) i).isBigO_comp _ _).trans
        hQsol_O
    refine (hi_O.comp_tendsto hcbrt_nhds).congr' EventuallyEq.rfl ?_
    filter_upwards [self_mem_nhdsWithin] with Θ (hΘ : 0 < Θ)
    exact hcbrt_cube Θ hΘ
  · intro j
    refine ((hPsol_O j).comp_tendsto hcbrt_nhds).congr' EventuallyEq.rfl ?_
    filter_upwards [self_mem_nhdsWithin] with Θ (hΘ : 0 < Θ)
    dsimp only [Function.comp_apply]
    rw [← Real.rpow_natCast (cbrt Θ) 2, ← Real.rpow_mul hΘ.le]; norm_num

end AlignedContinuation

/-! ### Continuation theorem for $(N + k)$-body central configurations -/

section MainContinuationTheorem

private def blockPermHeavy {N k : ℕ} (τ : Equiv.Perm (Fin N)) :
    Equiv.Perm (Fin (N + k)) where
  toFun := Fin.addCases (fun i ↦ Fin.castAdd k (τ i)) (fun j ↦ Fin.natAdd N j)
  invFun := Fin.addCases (fun i ↦ Fin.castAdd k (τ.symm i)) (fun j ↦ Fin.natAdd N j)
  left_inv a := Fin.addCases (fun i ↦ by simp) (fun j ↦ by simp) a
  right_inv a := Fin.addCases (fun i ↦ by simp) (fun j ↦ by simp) a

/-- **Continuation of non-degenerate central configurations with $N$ heavy and $k$ light bodies**:
if $\hat{Q}$ is a planar non-degenerate normalized central configuration for $N$ positive heavy
masses $m$, $x^*$ is a non-degenerate relative central configuration of $(m, \hat{Q})$, and
$\hat{P}$ is a non-degenerate central configuration of the induced cluster potential $\widetilde{W}$
at $(\hat{Q}, x^*)$ for positive light-mass weights $\tilde{\mu}$ with $\sum_j \tilde{\mu}_j = 1$,
then there exist heavy and light position families $Q(\Theta), P(\Theta)$ forming a planar
non-degenerate normalized $(N + k)$-body central configuration for masses $(m, \Theta \tilde{\mu})$
for all sufficiently small $\Theta > 0$, with $Q_i(\Theta) - \hat{Q}_i = \mathcal{O}(\Theta)$ and
$P_j(\Theta) - (x^* + \Theta^{1/3} \hat{P}_j) = \mathcal{O}(\Theta^{2/3})$. -/
theorem exists_continuation_isNonDegenerateCC {N k : ℕ}
    {m : Fin N → ℝ} (hm : ∀ i, 0 < m i)
    {Qhat : Fin N → EuclideanSpace ℝ (Fin 2)} (hQhat : IsNonDegenerateCC m Qhat)
    {xStar : EuclideanSpace ℝ (Fin 2)} (hxStar : IsNonDegenerateRestrictedCC m Qhat xStar)
    {μTilde : Fin k → ℝ} (hμTilde : ∀ j, 0 < μTilde j) (hμSum : ∑ j, μTilde j = 1)
    {Phat : Fin k → EuclideanSpace ℝ (Fin 2)}
    (hPhat : IsNonDegenerateInducedCC m Qhat xStar μTilde Phat) :
    ∃ (Q : ℝ → Fin N → EuclideanSpace ℝ (Fin 2)) (P : ℝ → Fin k → EuclideanSpace ℝ (Fin 2)),
      (∀ᶠ Θ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        IsNonDegenerateCC (Fin.append m (Θ • μTilde)) (Fin.append (Q Θ) (P Θ))) ∧
      (∀ i : Fin N,
        (fun Θ ↦ Q Θ i - Qhat i) =O[nhdsWithin (0 : ℝ) (Set.Ioi 0)] (fun Θ ↦ Θ)) ∧
      (∀ j : Fin k,
        (fun Θ ↦ P Θ j - (xStar + Θ ^ ((1 : ℝ) / 3) • Phat j))
          =O[nhdsWithin (0 : ℝ) (Set.Ioi 0)] (fun Θ ↦ Θ ^ ((2 : ℝ) / 3))) := by
  obtain ⟨n, rfl⟩ : ∃ n, n + 2 = N :=
    ⟨N - 2, Nat.sub_add_cancel (two_le_of_isNonDegenerateCC_planar hQhat)⟩
  obtain ⟨θ, σ, hQhat'_rs, hQhat'_xne, _⟩ := exists_rot_perm_isNonDegenerateRSSol_succ hm hQhat
  let m' : Fin (n + 2) → ℝ := m ∘ σ
  let Qhat' : Fin (n + 2) → EuclideanSpace ℝ (Fin 2) := fun i ↦ planarRot θ (Qhat (σ i))
  let xStar' : EuclideanSpace ℝ (Fin 2) := planarRot θ xStar
  let Phat' : Fin k → EuclideanSpace ℝ (Fin 2) := fun j ↦ planarRot θ (Phat j)
  have hm' : ∀ i, 0 < m' i := fun i ↦ hm (σ i)
  have hxStar' : IsNonDegenerateRestrictedCC m' Qhat' xStar' :=
    (isNonDegenerateRestrictedCC_comp_linearIsometry_iff (planarRot θ)).mpr
      ((isNonDegenerateRestrictedCC_comp_equiv_iff σ).mpr hxStar)
  have hPhat' : IsNonDegenerateInducedCC m' Qhat' xStar' μTilde Phat' :=
    (isNonDegenerateInducedCC_comp_linearIsometry_iff (planarRot θ)).mpr
      ((isNonDegenerateInducedCC_comp_equiv_iff σ).mpr hPhat)
  obtain ⟨Q', P', hnd', hQ'_O, hP'_O⟩ :=
    exists_continuation_aligned hm' hQhat'_rs hQhat'_xne hxStar' hμTilde hμSum hPhat'
  let rotInv := (planarRot θ).symm
  let Q : ℝ → Fin (n + 2) → EuclideanSpace ℝ (Fin 2) := fun Θ i ↦ rotInv (Q' Θ (σ.symm i))
  let P : ℝ → Fin k → EuclideanSpace ℝ (Fin 2) := fun Θ j ↦ rotInv (P' Θ j)
  refine ⟨Q, P, ?_, ?_, ?_⟩
  · filter_upwards [hnd'] with Θ hΘ
    let τ := blockPermHeavy (k := k) σ.symm
    have hm_tau : Fin.append m' (Θ • μTilde) ∘ τ = Fin.append m (Θ • μTilde) := by
      ext a
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) a <;> simp [τ, blockPermHeavy, m']
    have hq_tau : ⇑rotInv ∘ (Fin.append (Q' Θ) (P' Θ) ∘ τ) = Fin.append (Q Θ) (P Θ) := by
      ext a c
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) a <;> simp [τ, blockPermHeavy, Q, P]
    have h1 := (isNonDegenerateCC_comp_equiv_iff τ).mpr hΘ
    rw [hm_tau] at h1
    have h2 := (isNonDegenerateCC_comp_linearIsometry_iff rotInv).mpr h1
    rwa [hq_tau] at h2
  · intro i
    let rotCLM := rotInv.toContinuousLinearEquiv.toContinuousLinearMap
    have heq : (fun Θ ↦ Q Θ i - Qhat i) =
        fun Θ ↦ rotCLM (Q' Θ (σ.symm i) - Qhat' (σ.symm i)) := by
      funext Θ
      change rotInv (Q' Θ (σ.symm i)) - Qhat i =
        rotInv (Q' Θ (σ.symm i) - planarRot θ (Qhat (σ (σ.symm i))))
      rw [map_sub, Equiv.apply_symm_apply, LinearIsometryEquiv.symm_apply_apply]
    rw [heq]
    exact (rotCLM.isBigO_comp _ _).trans (hQ'_O (σ.symm i))
  · intro j
    let rotCLM := rotInv.toContinuousLinearEquiv.toContinuousLinearMap
    have heq : (fun Θ ↦ P Θ j - (xStar + Θ ^ ((1 : ℝ) / 3) • Phat j)) =
        fun Θ ↦ rotCLM (P' Θ j - (xStar' + Θ ^ ((1 : ℝ) / 3) • Phat' j)) := by
      funext Θ
      change rotInv (P' Θ j) - (xStar + Θ ^ ((1 : ℝ) / 3) • Phat j) =
        rotInv (P' Θ j - (planarRot θ xStar + Θ ^ ((1 : ℝ) / 3) • planarRot θ (Phat j)))
      rw [map_sub, map_add, map_smul, LinearIsometryEquiv.symm_apply_apply,
        LinearIsometryEquiv.symm_apply_apply]
    rw [heq]
    exact (rotCLM.isBigO_comp _ _).trans (hP'_O j)

end MainContinuationTheorem

/-! ### Light-body center-of-mass normalization asymptotics -/

section LightNormalizationAsymptotics

/-- Light-body coordinates $\tilde{p}_j = \Theta^{-1/3}(p_j - c)$ centered at the light-body
barycenter $c = c(\mu, P)$ and rescaled by $\Theta^{1/3}$. -/
noncomputable def rescaledLightCoords {k : ℕ} (Θ : ℝ) (μ : Fin k → ℝ)
    (P : Fin k → EuclideanSpace ℝ (Fin 2)) : Fin k → EuclideanSpace ℝ (Fin 2) :=
  fun j ↦ (Θ ^ ((1 : ℝ) / 3))⁻¹ • (P j - barycenter μ P)

lemma rescaledLightCoords_def {k : ℕ} (Θ : ℝ) (μ : Fin k → ℝ)
    (P : Fin k → EuclideanSpace ℝ (Fin 2)) :
    rescaledLightCoords Θ μ P =
      fun j ↦ (Θ ^ ((1 : ℝ) / 3))⁻¹ • (P j - barycenter μ P) := by
  rfl

@[simp, grind =]
lemma rescaledLightCoords_apply {k : ℕ} (Θ : ℝ) (μ : Fin k → ℝ)
    (P : Fin k → EuclideanSpace ℝ (Fin 2)) (j : Fin k) :
    rescaledLightCoords Θ μ P j = (Θ ^ ((1 : ℝ) / 3))⁻¹ • (P j - barycenter μ P) := by
  rfl

/-- **Light-body barycenter asymptotic**: if $x^*$ is a non-degenerate relative central
configuration of $(m, \hat{Q})$, $\hat{P}$ is an induced central configuration at $x^*$ for unit-sum
weights $\tilde{\mu}$, and $P_j(\Theta) = x^* + \Theta^{1/3} \hat{P}_j + \mathcal{O}(\Theta^{2/3})$
as $\Theta \to 0^+$, then the light-body barycenter satisfies
$c(\Theta \tilde{\mu}, P(\Theta)) - x^* = \mathcal{O}(\Theta^{2/3})$ because the $\Theta^{1/3}$
term cancels by `barycenter μTilde Phat = 0`. -/
theorem barycenter_light_sub_isBigO {N k : ℕ}
    {m : Fin N → ℝ} {Qhat : Fin N → EuclideanSpace ℝ (Fin 2)}
    {xStar : EuclideanSpace ℝ (Fin 2)} (hxStar : IsNonDegenerateRestrictedCC m Qhat xStar)
    {μTilde : Fin k → ℝ} (hμSum : ∑ j, μTilde j = 1)
    {Phat : Fin k → EuclideanSpace ℝ (Fin 2)}
    (hPhat : IsInducedCC m Qhat xStar μTilde Phat)
    {P : ℝ → Fin k → EuclideanSpace ℝ (Fin 2)}
    (hP_asymp : ∀ j : Fin k,
      (fun Θ ↦ P Θ j - (xStar + Θ ^ ((1 : ℝ) / 3) • Phat j))
        =O[nhdsWithin (0 : ℝ) (Set.Ioi 0)] (fun Θ ↦ Θ ^ ((2 : ℝ) / 3))) :
    (fun Θ ↦ barycenter (Θ • μTilde) (P Θ) - xStar)
      =O[nhdsWithin (0 : ℝ) (Set.Ioi 0)] (fun Θ ↦ Θ ^ ((2 : ℝ) / 3)) := by
  have hM : totalMass μTilde = 1 := by rw [totalMass_def, hμSum]
  have hb_hat : barycenter μTilde Phat = 0 :=
    hPhat.barycenter_eq_zero_of_isNonDegenerateRestrictedCC hxStar
  let R : ℝ → Fin k → EuclideanSpace ℝ (Fin 2) :=
    fun Θ j ↦ P Θ j - (xStar + Θ ^ ((1 : ℝ) / 3) • Phat j)
  have hev : (fun Θ ↦ barycenter (Θ • μTilde) (P Θ) - xStar) =ᶠ[nhdsWithin (0 : ℝ) (Set.Ioi 0)]
      (fun Θ ↦ ∑ j : Fin k, μTilde j • R Θ j) := by
    filter_upwards [self_mem_nhdsWithin] with Θ (hΘ : 0 < Θ)
    have hdecomp : P Θ = (fun j ↦ ((Θ ^ ((1 : ℝ) / 3)) • Phat + R Θ) j + xStar) :=
      funext fun j ↦ by simp only [R, Pi.add_apply, Pi.smul_apply]; abel_nf
    rw [barycenter_smul_mass hΘ.ne', hdecomp, barycenter_add_const (by rw [hM]; exact one_ne_zero),
      add_sub_cancel_right, barycenter_add, barycenter_smul, hb_hat, smul_zero, zero_add,
      barycenter_def, hM, inv_one, one_smul]
  have hsum₀ := Asymptotics.IsBigO.sum (s := Finset.univ) fun j _ ↦
    (hP_asymp j).const_smul_left (μTilde j)
  have hsum : (fun Θ ↦ ∑ j : Fin k, μTilde j • R Θ j)
      =O[nhdsWithin (0 : ℝ) (Set.Ioi 0)] (fun Θ ↦ Θ ^ ((2 : ℝ) / 3)) :=
    hsum₀.congr'
      (EventuallyEq.of_eq (funext fun Θ ↦ by simp only [Finset.sum_apply, Pi.smul_apply, R]))
      EventuallyEq.rfl
  exact hsum.congr' hev.symm EventuallyEq.rfl

/-- **Rescaled light-body coordinate asymptotic**: under the hypotheses of
`barycenter_light_sub_isBigO`, the barycenter-normalized rescaled coordinates satisfy
$\tilde{p}_j(\Theta) - \hat{P}_j = \mathcal{O}(\Theta^{1/3})$ as $\Theta \to 0^+$. -/
theorem rescaledLightCoords_sub_isBigO {N k : ℕ}
    {m : Fin N → ℝ} {Qhat : Fin N → EuclideanSpace ℝ (Fin 2)}
    {xStar : EuclideanSpace ℝ (Fin 2)} (hxStar : IsNonDegenerateRestrictedCC m Qhat xStar)
    {μTilde : Fin k → ℝ} (hμSum : ∑ j, μTilde j = 1)
    {Phat : Fin k → EuclideanSpace ℝ (Fin 2)}
    (hPhat : IsInducedCC m Qhat xStar μTilde Phat)
    {P : ℝ → Fin k → EuclideanSpace ℝ (Fin 2)}
    (hP_asymp : ∀ j : Fin k,
      (fun Θ ↦ P Θ j - (xStar + Θ ^ ((1 : ℝ) / 3) • Phat j))
        =O[nhdsWithin (0 : ℝ) (Set.Ioi 0)] (fun Θ ↦ Θ ^ ((2 : ℝ) / 3))) :
    ∀ j : Fin k,
      (fun Θ ↦ rescaledLightCoords Θ (Θ • μTilde) (P Θ) j - Phat j)
        =O[nhdsWithin (0 : ℝ) (Set.Ioi 0)] (fun Θ ↦ Θ ^ ((1 : ℝ) / 3)) := by
  have hb := barycenter_light_sub_isBigO hxStar hμSum hPhat hP_asymp
  intro j
  have hdiff : (fun Θ ↦ (P Θ j - (xStar + Θ ^ ((1 : ℝ) / 3) • Phat j)) -
        (barycenter (Θ • μTilde) (P Θ) - xStar))
      =O[nhdsWithin (0 : ℝ) (Set.Ioi 0)] (fun Θ ↦ Θ ^ ((2 : ℝ) / 3)) :=
    (hP_asymp j).sub hb
  have hsmul := (Asymptotics.isBigO_refl (fun Θ : ℝ ↦ (Θ ^ ((1 : ℝ) / 3))⁻¹)
    (nhdsWithin (0 : ℝ) (Set.Ioi 0))).smul hdiff
  have hev₁ : (fun Θ : ℝ ↦ (Θ ^ ((1 : ℝ) / 3))⁻¹ •
        ((P Θ j - (xStar + Θ ^ ((1 : ℝ) / 3) • Phat j)) -
          (barycenter (Θ • μTilde) (P Θ) - xStar)))
      =ᶠ[nhdsWithin (0 : ℝ) (Set.Ioi 0)]
      (fun Θ ↦ rescaledLightCoords Θ (Θ • μTilde) (P Θ) j - Phat j) := by
    filter_upwards [self_mem_nhdsWithin] with Θ (hΘ : 0 < Θ)
    have hrpow : Θ ^ ((1 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos hΘ _).ne'
    have hsub : (P Θ j - (xStar + Θ ^ ((1 : ℝ) / 3) • Phat j)) -
        (barycenter (Θ • μTilde) (P Θ) - xStar) =
        (P Θ j - barycenter (Θ • μTilde) (P Θ)) - Θ ^ ((1 : ℝ) / 3) • Phat j := by
      abel
    rw [hsub, smul_sub, inv_smul_smul₀ hrpow, rescaledLightCoords_apply]
  have hev₂ : (fun Θ : ℝ ↦ (Θ ^ ((1 : ℝ) / 3))⁻¹ • Θ ^ ((2 : ℝ) / 3))
      =ᶠ[nhdsWithin (0 : ℝ) (Set.Ioi 0)] (fun Θ : ℝ ↦ Θ ^ ((1 : ℝ) / 3)) := by
    filter_upwards [self_mem_nhdsWithin] with Θ (hΘ : 0 < Θ)
    simp only [smul_eq_mul, ← Real.rpow_neg hΘ.le, ← Real.rpow_add hΘ]
    norm_num
  exact hsmul.congr' hev₁ hev₂

end LightNormalizationAsymptotics

end Papers.arxiv_2109_09110

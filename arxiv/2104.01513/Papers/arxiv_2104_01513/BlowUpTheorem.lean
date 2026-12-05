module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haixia Li, "Finite time blow-up for the
   heat flow of H-surface with constant mean curvature", arXiv:2104.01513v1,
   https://arxiv.org/abs/2104.01513v1. Original paper copyright (c) 2021 Haixia Li, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_01513.ConcavityBlowUp
public import Papers.arxiv_2104_01513.Defs
public import Papers.arxiv_2104_01513.EnergyIdentity
public import Papers.arxiv_2104_01513.SpatialIdentities

/-!
# Finite-Time Blow-Up Theorem for the Constant Mean Curvature `H`-Surface Heat Flow

This module formalizes **Theorem 2.1 (`\label{main}`)** of Haixia Li, *Finite time blow-up for the
heat flow of H-surface with constant mean curvature*, arXiv:2104.01513:

1. **Step I (`\eqref{monotonicity}`–`\eqref{monotonicity-5}`)**:
   `step1_no_global_of_energy_nonneg` proves that when `E(u₀) < (λ₁ / 6) ‖u₀‖₂²`, no global regular
   solution can maintain `E(u(t)) ≥ 0` for all `t ≥ 0`, by combining the Gronwall exponential lower
   bound `‖u(t)‖₂² ≥ (‖u₀‖₂² - (6 / λ₁) E(u₀)) exp(λ₁ t)` with the Bochner/Minkowski +
   Cauchy-Schwarz + energy-identity upper bound `‖u(t)‖₂ ≤ ‖u₀‖₂ + √(E(u₀) t)`.
2. **Step II (`\eqref{F}`–`\eqref{T3}`)**:
   `theorem_main_lifespan_bound` establishes the explicit finite-time upper bound
   `T ≤ 16 ‖u₀‖₂² / (λ₁ ‖u₀‖₂² - 6 E(u₀))` for every regular solution on `[0, T)` via Levine's
   auxiliary functional `F(t) = ∫₀ᵗ ‖u(s)‖₂² ds + (T - t) ‖u₀‖₂² + β (t + σ)²` and Lemma 2.2.
3. **Theorem 2.1 (`\label{main}`)**:
   `theorem_main` combines Steps I and II to prove both non-existence of global regular solutions
   and the explicit lifespan upper bound `T ≤ 16 ‖u₀‖₂² / (λ₁ ‖u₀‖₂² - 6 E(u₀))`.

## Main declarations

* `Papers.«arxiv-2104.01513».step1_no_global_of_energy_nonneg`: Step I contradiction for global
  regular solutions with nonnegative potential energy.
* `Papers.«arxiv-2104.01513».theorem_main_lifespan_bound`: Step II explicit upper bound
  `T ≤ 16 ‖u₀‖₂² / (λ₁ ‖u₀‖₂² - 6 E(u₀))` on `[0, T)`.
* `Papers.«arxiv-2104.01513».ne_zero_of_init`: automatic non-degeneracy `H₀ ≠ 0 ∧ u₀ ≠ 0` from
  `E(u₀) < (λ₁ / 6) ‖u₀‖₂²`.
* `Papers.«arxiv-2104.01513».theorem_main`: **Theorem 2.1 (`\label{main}`)** — finite-time
  blow-up and explicit lifespan upper bound.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2104_01513

open Bornology Filter InnerProductSpace Laplacian MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal Gradient InnerProductSpace Topology

private def basisX2 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1

private def basisY2 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1

private lemma norm_basisX2 : ‖basisX2‖ = 1 := by
  simp [basisX2, PiLp.norm_single]

private lemma norm_basisY2 : ‖basisY2‖ = 1 := by
  simp [basisY2, PiLp.norm_single]

private lemma h10Vec3_eq_of_ae_eq {Omega : Opens (EuclideanSpace ℝ (Fin 2))}
    {v₁ v₂ : H10Vec3 Omega} {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    (h1 : ∀ i : Fin 3,
      (TauCeti.W1p.value (v₁ i : TauCeti.W1p volume Omega 2) :
        EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict Omega] fun x ↦ f x i)
    (h2 : ∀ i : Fin 3,
      (TauCeti.W1p.value (v₂ i : TauCeti.W1p volume Omega 2) :
        EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict Omega] fun x ↦ f x i) :
    v₁ = v₂ := by
  refine PiLp.ext fun i ↦ Subtype.ext ?_
  exact TauCeti.W1p.ext_value (p := 2) (Lp.ext ((h1 i).trans (h2 i).symm))

private lemma l2NormSq_pos_of_ne_zero {Omega : Opens (EuclideanSpace ℝ (Fin 2))}
    {u₀ : H10Vec3 Omega} (hu₀ : u₀ ≠ 0) :
    0 < l2NormSq u₀ := by
  by_contra hle
  push Not at hle
  have hzero : l2NormSq u₀ = 0 := le_antisymm hle (l2NormSq_nonneg u₀)
  rw [l2NormSq_def] at hzero
  have hcomp : ∀ i : Fin 3,
      ‖TauCeti.W1p.value (u₀ i : TauCeti.W1p volume Omega 2)‖ ^ 2 = 0 := fun i ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _).1 hzero i (Finset.mem_univ i)
  apply hu₀
  refine PiLp.ext fun i ↦ Subtype.ext ?_
  have hval0 : TauCeti.W1p.value (u₀ i : TauCeti.W1p volume Omega 2) = 0 :=
    norm_eq_zero.1 (sq_eq_zero_iff.1 (hcomp i))
  have hv0 : TauCeti.W1p.value (0 : TauCeti.W1p volume Omega 2) = 0 := by
    rw [← TauCeti.W1p.valueL_apply, map_zero]
  exact TauCeti.W1p.ext_value (p := 2) (hval0.trans hv0.symm)

private lemma l2NormSq_pos_of_init {Omega : Opens (EuclideanSpace ℝ (Fin 2))}
    {H₀ : ℝ} {u₀ : H10Vec3 Omega}
    (hinit : potentialEnergy H₀ u₀ < (firstDirichletEigenvalue2D Omega / 6) * l2NormSq u₀) :
    0 < l2NormSq u₀ := by
  by_cases hu₀ : u₀ = 0
  · subst hu₀
    simp [potentialEnergy_zero, l2NormSq_zero] at hinit
  · exact l2NormSq_pos_of_ne_zero hu₀

private lemma continuous_l2NormSq {Omega : Opens (EuclideanSpace ℝ (Fin 2))} :
    Continuous (fun v : H10Vec3 Omega ↦ l2NormSq v) := by
  rw [funext l2NormSq_def]
  have hcomp (i : Fin 3) : Continuous (fun v : H10Vec3 Omega ↦
      ‖TauCeti.W1p.value (v i : TauCeti.W1p volume Omega 2)‖ ^ 2) := by
    have hv : Continuous (fun v : H10Vec3 Omega ↦
        TauCeti.W1p.valueL (v i : TauCeti.W1p volume Omega 2)) :=
      TauCeti.W1p.valueL.continuous.comp
        ((TauCeti.w1p0Submodule volume Omega 2).toSubmodule.subtypeL.continuous.comp
          (PiLp.continuous_apply (p := 2)
            (β := fun _ : Fin 3 ↦ TauCeti.W1p0 volume Omega 2) i))
    exact ((continuous_norm.comp hv).pow 2).congr fun v ↦ by simp [TauCeti.W1p.valueL_apply]
  simp_rw [Fin.sum_univ_three]
  exact ((hcomp 0).add ((hcomp 1).add (hcomp 2))).congr fun v ↦ by simp [Pi.add_apply]; ring

private lemma continuous_dirichletNormSq {Omega : Opens (EuclideanSpace ℝ (Fin 2))} :
    Continuous (fun v : H10Vec3 Omega ↦ dirichletNormSq v) := by
  rw [funext dirichletNormSq_def]
  have hcomp (i : Fin 3) : Continuous (fun v : H10Vec3 Omega ↦
      ‖TauCeti.W1p.gradient (v i : TauCeti.W1p volume Omega 2)‖ ^ 2) := by
    have hg : Continuous (fun v : H10Vec3 Omega ↦
        TauCeti.W1p.gradientL (v i : TauCeti.W1p volume Omega 2)) :=
      TauCeti.W1p.gradientL.continuous.comp
        ((TauCeti.w1p0Submodule volume Omega 2).toSubmodule.subtypeL.continuous.comp
          (PiLp.continuous_apply (p := 2)
            (β := fun _ : Fin 3 ↦ TauCeti.W1p0 volume Omega 2) i))
    exact ((continuous_norm.comp hg).pow 2).congr fun v ↦ by simp [TauCeti.W1p.gradientL_apply]
  simp_rw [Fin.sum_univ_three]
  exact ((hcomp 0).add ((hcomp 1).add (hcomp 2))).congr fun v ↦ by simp [Pi.add_apply]; ring

private lemma neg_two_nehari_eq_two_inner_ut
    {Omega : Opens (EuclideanSpace ℝ (Fin 2))}
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin 2))))
    {H₀ : ℝ} {uSob : H10Vec3 Omega}
    {u ut : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    {du : EuclideanSpace ℝ (Fin 2) →
      (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3))}
    (hu_cd : ContDiffOn ℝ 2 u (Omega : Set (EuclideanSpace ℝ (Fin 2))))
    (hdu_cl : ContinuousOn du (closure (Omega : Set (EuclideanSpace ℝ (Fin 2)))))
    (hdu_eq : EqOn (fderiv ℝ u) du (Omega : Set (EuclideanSpace ℝ (Fin 2))))
    (hu_h2 : MemLp (iteratedFDeriv ℝ 2 u) 2
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2)))))
    (hu_ae : ∀ i : Fin 3,
      (TauCeti.W1p.value (uSob i : TauCeti.W1p volume Omega 2) :
        EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict Omega] fun x ↦ u x i)
    (hpde : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin 2))),
      ut x = Δ u x - (2 * H₀) • vec3Cross (partialX u x) (partialY u x)) :
    -2 * nehariFunctional H₀ uSob =
      2 * ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin 2))), ⟪u x, ut x⟫_ℝ := by
  have hOm := Omega.isOpen.measurableSet
  have : IsFiniteMeasure (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2)))) :=
    isFiniteMeasure_restrict.2 hOmega_bdd.measure_lt_top.ne
  have hgreen := integral_inner_laplacian_self hu_cd hu_ae hu_h2
  have hvol := tripleVolumeIntegral_eq_setIntegral_of_contDiffOn (hu_cd.of_le one_le_two) hu_ae
  have h1 : Integrable (fun x ↦ ⟪u x, Δ u x⟫_ℝ)
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2)))) := by
    have hi (i : Fin 3) : Integrable (fun x ↦ u x i * Δ u x i)
        (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2)))) := by
      have hm1 : MemLp (fun x ↦ u x i) 2
          (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2)))) :=
        (Lp.memLp (TauCeti.W1p.value (uSob i : TauCeti.W1p volume Omega 2))).ae_eq (hu_ae i)
      have hm2 : MemLp (fun x ↦ Δ u x i) 2
          (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2)))) := by
        refine (memLp_laplacian_coord_of_memLp_iteratedFDeriv hu_cd hu_h2 i).ae_eq ?_
        filter_upwards [ae_restrict_mem hOm] with x hxΩ
        exact (laplacian_apply ((hu_cd x hxΩ).contDiffAt (Omega.isOpen.mem_nhds hxΩ)) i).symm
      exact hm1.integrable_mul hm2
    simp_rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_three]
    exact ((hi 0).add ((hi 1).add (hi 2))).congr
      (Filter.Eventually.of_forall fun x ↦ by simp [Pi.add_apply]; ring)
  obtain ⟨Sdu, hSdu⟩ := hOmega_bdd.isCompact_closure.exists_bound_of_continuousOn hdu_cl
  let Mdu := max Sdu 0
  have h2 : Integrable (fun x ↦ (2 * H₀) * ⟪u x, vec3Cross (partialX u x) (partialY u x)⟫_ℝ)
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2)))) := by
    have hcX : ContinuousOn (partialX u) (Omega : Set (EuclideanSpace ℝ (Fin 2))) :=
      ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 3)) basisX2).continuous
        |>.comp_continuousOn (hdu_cl.mono subset_closure)).congr fun x hx ↦ by
        simp [partialX_def, basisX2, hdu_eq hx]
    have hcY : ContinuousOn (partialY u) (Omega : Set (EuclideanSpace ℝ (Fin 2))) :=
      ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 3)) basisY2).continuous
        |>.comp_continuousOn (hdu_cl.mono subset_closure)).congr fun x hx ↦ by
        simp [partialY_def, basisY2, hdu_eq hx]
    have hm : AEStronglyMeasurable
        (fun x ↦ (2 * H₀) * ⟪u x, vec3Cross (partialX u x) (partialY u x)⟫_ℝ)
        (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2)))) :=
      (continuousOn_const.mul ((hu_cd.continuousOn).inner
        (vec3CrossBilinL.continuous₂.comp_continuousOn
          (hcX.prodMk hcY)))).aestronglyMeasurable hOm
    have hprod : Integrable (fun x ↦ ‖u x‖ * (|2 * H₀| * (Mdu * Mdu)))
        (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2)))) := by
      have hu_norm : Integrable (fun x ↦ ‖u x‖)
          (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2)))) := by
        have hmem_u : MemLp (fun x ↦ ‖u x‖) 2
            (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2)))) := by
          rw [memLp_two_iff_integrable_sq (hu_cd.continuousOn.norm.aestronglyMeasurable hOm)]
          have hi_sq (i : Fin 3) : Integrable
              (fun x ↦ (TauCeti.W1p.value (uSob i : TauCeti.W1p volume Omega 2) x) ^ 2)
              (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2)))) :=
            (memLp_two_iff_integrable_sq
              (Lp.memLp
                (TauCeti.W1p.value (uSob i : TauCeti.W1p volume Omega 2))).aestronglyMeasurable).1
              (Lp.memLp (TauCeti.W1p.value (uSob i : TauCeti.W1p volume Omega 2)))
          have hsum_int : Integrable (fun x ↦
              (TauCeti.W1p.value (uSob 0 : TauCeti.W1p volume Omega 2) x) ^ 2 +
              ((TauCeti.W1p.value (uSob 1 : TauCeti.W1p volume Omega 2) x) ^ 2 +
                (TauCeti.W1p.value (uSob 2 : TauCeti.W1p volume Omega 2) x) ^ 2))
              (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2)))) :=
            (hi_sq 0).add ((hi_sq 1).add (hi_sq 2))
          refine hsum_int.congr ?_
          filter_upwards [ae_all_iff.2 hu_ae] with x hval
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
          simp [Real.norm_eq_abs, sq_abs, hval 0, hval 1, hval 2, add_assoc]
        exact hmem_u.integrable one_le_two
      exact hu_norm.mul_const _
    refine hprod.mono' hm ?_
    filter_upwards [ae_restrict_mem hOm] with x hx
    rw [Real.norm_eq_abs, abs_mul]
    have hpx : ‖partialX u x‖ ≤ Mdu := by
      calc ‖partialX u x‖ = ‖du x basisX2‖ := by simp [partialX_def, basisX2, hdu_eq hx]
        _ ≤ ‖du x‖ * ‖basisX2‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ Mdu * 1 := mul_le_mul ((hSdu x (subset_closure hx)).trans (le_max_left _ _))
            norm_basisX2.le (norm_nonneg _) (le_max_right _ _)
        _ = Mdu := mul_one _
    have hpy : ‖partialY u x‖ ≤ Mdu := by
      calc ‖partialY u x‖ = ‖du x basisY2‖ := by simp [partialY_def, basisY2, hdu_eq hx]
        _ ≤ ‖du x‖ * ‖basisY2‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ Mdu * 1 := mul_le_mul ((hSdu x (subset_closure hx)).trans (le_max_left _ _))
            norm_basisY2.le (norm_nonneg _) (le_max_right _ _)
        _ = Mdu := mul_one _
    have hinner : |⟪u x, vec3Cross (partialX u x) (partialY u x)⟫_ℝ| ≤
        ‖u x‖ * (Mdu * Mdu) :=
      (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left
          ((norm_vec3Cross_le _ _).trans (mul_le_mul hpx hpy (norm_nonneg _) (le_max_right _ _)))
          (norm_nonneg _))
    calc |2 * H₀| * |⟪u x, vec3Cross (partialX u x) (partialY u x)⟫_ℝ|
        ≤ |2 * H₀| * (‖u x‖ * (Mdu * Mdu)) := mul_le_mul_of_nonneg_left hinner (abs_nonneg _)
      _ = ‖u x‖ * (|2 * H₀| * (Mdu * Mdu)) := by ring
  have hint_eq : ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin 2))), ⟪u x, ut x⟫_ℝ =
      ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin 2))),
        (⟪u x, Δ u x⟫_ℝ - (2 * H₀) * ⟪u x, vec3Cross (partialX u x) (partialY u x)⟫_ℝ) := by
    refine setIntegral_congr_fun hOm fun x hx ↦ ?_
    rw [hpde x hx, inner_sub_right, inner_smul_right]
  rw [hint_eq, integral_sub h1 h2, integral_const_mul, hgreen, ← hvol, nehariFunctional_def]
  ring

/-! ### 1. Step I: Non-Existence of Global Regular Solutions with `E(u(t)) ≥ 0` -/

/-- **Theorem 2.1, Step I (`\eqref{monotonicity}`–`\eqref{monotonicity-5}`)**:
suppose `E(u₀) < (λ₁ / 6) ‖u₀‖₂²` on a bounded nonempty open domain `Ω ⊆ ℝ²`. Then there cannot
exist a global regular solution `u : ℝ → ℝ² → ℝ³` to the `H₀`-surface heat flow (`\eqref{1.2}`)
with `E(u(t)) ≥ 0` for all `t ≥ 0`. -/
theorem step1_no_global_of_energy_nonneg
    {Omega : Opens (EuclideanSpace ℝ (Fin 2))}
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin 2))))
    (hOmega_ne : (Omega : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    {H₀ : ℝ} {u₀ : H10Vec3 Omega}
    (hinit : potentialEnergy H₀ u₀ < (firstDirichletEigenvalue2D Omega / 6) * l2NormSq u₀)
    {u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    (hglobal : ∀ T > (0 : ℝ), IsRegularHSurfaceFlow H₀ Omega u₀ T u)
    (hE_nonneg : ∀ T > (0 : ℝ), ∀ (uSob : ℝ → H10Vec3 Omega),
      (∀ t ∈ Ico 0 T, ∀ i : Fin 3,
        (TauCeti.W1p.value (uSob t i : TauCeti.W1p volume Omega 2) :
          EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict Omega] fun x ↦ u t x i) →
      ∀ t ∈ Ico 0 T, 0 ≤ potentialEnergy H₀ (uSob t)) :
    False := by
  let lam1 := firstDirichletEigenvalue2D Omega
  have hlam1 : 0 < lam1 := firstDirichletEigenvalue2D_pos hOmega_bdd hOmega_ne
  let y₀ := l2NormSq u₀
  let E₀ := potentialEnergy H₀ u₀
  have hy₀_nn : 0 ≤ y₀ := l2NormSq_nonneg u₀
  have hc_pos : 0 < y₀ - (6 / lam1) * E₀ := by
    have hmul : 6 * E₀ < lam1 * y₀ := by linarith
    have hdiv : (6 / lam1) * E₀ < y₀ := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ hlam1]
      linarith
    linarith
  have hE₀_nn : 0 ≤ E₀ := by
    obtain ⟨uSob₁, _, huSob₁_0, _, huSob₁_ae, _, _, _, _, _, _⟩ :=
      energy_identity hOmega_bdd (hglobal 1 zero_lt_one)
    have h1 := hE_nonneg 1 zero_lt_one uSob₁ huSob₁_ae 0 ⟨le_rfl, zero_lt_one⟩
    rwa [huSob₁_0] at h1
  obtain ⟨t₀, ht₀_nn, ht₀_contra⟩ :=
    not_exists_global_exponential_vs_sqrt hlam1 hc_pos hy₀_nn hE₀_nn
  let T := t₀ + 1
  have hT : 0 < T := by linarith
  have hflow := hglobal T hT
  obtain ⟨uSob₁, _, _, huSob₁_ae, hy_deriv⟩ := hasDerivAt_l2NormSq hOmega_bdd hflow
  obtain ⟨uSob₂, ut₂, _, _, _, huSob₂_ae, hu_deriv₂, _, _, _, _, _, hE_deriv⟩ :=
    hasDerivAt_potentialEnergy hOmega_bdd hflow
  obtain ⟨uSob, ut, huSob_0, huSob_cont, huSob_ae, hu_deriv, hut_cl, hu_joint, hut_joint,
    hut_int, hei⟩ := energy_identity hOmega_bdd hflow
  have huniq1 : ∀ t ∈ Ico 0 T, uSob₁ t = uSob t := fun t ht ↦
    h10Vec3_eq_of_ae_eq (huSob₁_ae t ht) (huSob_ae t ht)
  have huniq2 : ∀ t ∈ Ico 0 T, uSob₂ t = uSob t := fun t ht ↦
    h10Vec3_eq_of_ae_eq (huSob₂_ae t ht) (huSob_ae t ht)
  let y : ℝ → ℝ := fun t ↦ l2NormSq (uSob t)
  let e : ℝ → ℝ := fun t ↦ potentialEnergy H₀ (uSob t)
  let d : ℝ → ℝ := fun t ↦ ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin 2))), ‖ut t x‖ ^ 2
  let y' : ℝ → ℝ := fun t ↦ -2 * nehariFunctional H₀ (uSob t)
  have hy_cont : ContinuousOn y (Ico 0 T) := fun t ht ↦
    continuous_l2NormSq.continuousAt.tendsto.comp (huSob_cont t ht)
  have he_cont : ContinuousOn e (Ico 0 T) := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · have h1 : ContinuousWithinAt (fun r ↦ (1 / 2 : ℝ) * dirichletNormSq (uSob r)) (Ico 0 T) 0 :=
        continuousWithinAt_const.mul
          (continuous_dirichletNormSq.continuousAt.tendsto.comp (huSob_cont 0 ht))
      have hvol0 : ContinuousWithinAt (fun r ↦ tripleVolumeIntegral (uSob r)) (Ico 0 T) 0 := by
        obtain ⟨_, uSob', _, _, _, _, _, hvol', huSob'_ae, _⟩ := hflow
        have hu' : ∀ r ∈ Ico 0 T, uSob' r = uSob r := fun r hr ↦
          h10Vec3_eq_of_ae_eq (huSob'_ae r hr) (huSob_ae r hr)
        exact (hvol'.mono Ico_subset_Ici_self).congr
          (fun r hr ↦ congrArg tripleVolumeIntegral (hu' r hr).symm)
          (congrArg tripleVolumeIntegral (hu' 0 ht).symm)
      exact h1.add (continuousWithinAt_const.mul hvol0)
    · have hd := (hE_deriv t ⟨ht_pos, ht.2⟩).congr_of_eventuallyEq
        (by
          filter_upwards [Ioo_mem_nhds ht_pos ht.2] with s hs
          exact congrArg (potentialEnergy H₀) (huniq2 s (Ioo_subset_Ico_self hs)).symm)
      exact hd.continuousAt.continuousWithinAt
  have hy_deriv' : ∀ t ∈ Ioo 0 T, HasDerivAt y (y' t) t := by
    intro t ht
    have h1 := (hy_deriv t ht).congr_of_eventuallyEq
      (by
        filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
        exact congrArg l2NormSq (huniq1 s (Ioo_subset_Ico_self hs)).symm)
    have h2 : y' t = -2 * nehariFunctional H₀ (uSob₁ t) := by
      dsimp only [y']
      rw [huniq1 t (Ioo_subset_Ico_self ht)]
    rwa [← h2] at h1
  have he_deriv' : ∀ t ∈ Ioo 0 T, HasDerivAt e (-d t) t := by
    intro t ht
    have h1 := (hE_deriv t ht).congr_of_eventuallyEq
      (by
        filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
        exact congrArg (potentialEnergy H₀) (huniq2 s (Ioo_subset_Ico_self hs)).symm)
    have hd_eq : d t = ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin 2))), ‖ut₂ t x‖ ^ 2 := by
      refine setIntegral_congr_fun Omega.isOpen.measurableSet fun x hx ↦ ?_
      have hut_eq := (hu_deriv t ht x hx).unique (hu_deriv₂ t ht x hx)
      rw [hut_eq]
    rwa [← hd_eq] at h1
  have ht₀_mem : t₀ ∈ Ico 0 T := ⟨ht₀_nn, by linarith⟩
  have he_t₀_nn : 0 ≤ e t₀ := hE_nonneg T hT uSob huSob_ae t₀ ht₀_mem
  have hlower := step1_l2NormSq_lower_bound hT hlam1 hy_cont he_cont hy_deriv' he_deriv'
    (fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    (fun t _ ↦ by
      have hneh := nehariFunctional_le_three_mul H₀ hOmega_bdd (uSob t)
      dsimp only [y', e, y]
      linarith)
    (fun t ht ↦ hE_nonneg T hT uSob huSob_ae t ht) t₀ ht₀_mem
  have hlower' : (y₀ - (6 / lam1) * E₀) * Real.exp (lam1 * t₀) ≤ y t₀ := by
    have hy0 : y 0 = y₀ := by dsimp only [y, y₀]; rw [huSob_0]
    have he0 : e 0 = E₀ := by dsimp only [e, E₀]; rw [huSob_0]
    rwa [hy0, he0] at hlower
  have hupper_norm := bochner_l2_growth_bound hOmega_bdd hT huSob_0 huSob_cont huSob_ae
    hut_cl hu_deriv hu_joint hut_joint hut_int t₀ ht₀_mem
  have hint_le_E₀ : ∫ s in (0 : ℝ)..t₀, d s ≤ E₀ := by
    have hei0 := hei le_rfl ht₀_nn ht₀_mem.2
    have he0 : e 0 = E₀ := by dsimp only [e, E₀]; rw [huSob_0]
    dsimp only [d, e] at hei0 he0 he_t₀_nn ⊢
    linarith
  have hsqrt_y : √(y t₀) ≤ √y₀ + √(E₀ * t₀) := by
    have h1 : √(∫ s in (0 : ℝ)..t₀, d s) ≤ √E₀ := Real.sqrt_le_sqrt hint_le_E₀
    have h2 : √(∫ s in (0 : ℝ)..t₀, d s) * √t₀ ≤ √E₀ * √t₀ :=
      mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
    rw [← Real.sqrt_mul hE₀_nn] at h2
    dsimp only [y, y₀, d] at hupper_norm ⊢
    linarith
  have hupper_sq : y t₀ ≤ (√y₀ + √(E₀ * t₀)) ^ 2 := by
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_y 2
    rwa [Real.sq_sqrt (l2NormSq_nonneg _)] at hsq
  linarith

/-! ### 2. Step II: Explicit Finite-Time Blow-Up Upper Bound (`\eqref{T3}`) -/

/-- **Theorem 2.1, Step II (`\eqref{F}`–`\eqref{T3}`)**:
for every bounded nonempty open domain `Ω ⊆ ℝ²` and every regular solution
`u : Ω × [0, T) → ℝ³` (`T > 0`) to (`\label{1.2}`) with `H ≡ H₀`, `χ = 0`, and initial datum
`u₀ ∈ H¹₀(Ω; ℝ³)` satisfying `E(u₀) < (λ₁ / 6) ‖u₀‖₂²`, the existence time `T` satisfies
`T ≤ 16 ‖u₀‖₂² / (λ₁ ‖u₀‖₂² - 6 E(u₀))`. -/
theorem theorem_main_lifespan_bound
    {Omega : Opens (EuclideanSpace ℝ (Fin 2))}
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin 2))))
    (hOmega_ne : (Omega : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    {H₀ : ℝ} {u₀ : H10Vec3 Omega}
    (hinit : potentialEnergy H₀ u₀ < (firstDirichletEigenvalue2D Omega / 6) * l2NormSq u₀)
    {T : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    (hflow : IsRegularHSurfaceFlow H₀ Omega u₀ T u) :
    T ≤ 16 * l2NormSq u₀ /
      (firstDirichletEigenvalue2D Omega * l2NormSq u₀ - 6 * potentialEnergy H₀ u₀) := by
  let lam1 := firstDirichletEigenvalue2D Omega
  have hlam1 : 0 < lam1 := firstDirichletEigenvalue2D_pos hOmega_bdd hOmega_ne
  let y₀ := l2NormSq u₀
  let E₀ := potentialEnergy H₀ u₀
  have hy₀_pos : 0 < y₀ := l2NormSq_pos_of_init hinit
  have hgap : 0 < lam1 * y₀ - 6 * E₀ := by dsimp only [lam1, y₀, E₀]; linarith
  refine step2_optimize_bound hy₀_pos hgap fun β hβ σ hσ ↦ ?_
  obtain ⟨uSob₁, _, _, huSob₁_ae, hy_deriv₁⟩ := hasDerivAt_l2NormSq hOmega_bdd hflow
  obtain ⟨uSob₂, ut₂, _, _, _, huSob₂_ae, hu_deriv₂, _, _, _, _, _, hE_deriv₂⟩ :=
    hasDerivAt_potentialEnergy hOmega_bdd hflow
  obtain ⟨uSob₃, ut₃, _, _, huSob₃_ae, hu_deriv₃, _, _, _, _, hei₃⟩ :=
    energy_identity hOmega_bdd hflow
  obtain ⟨hT, uSob, ut, du, dut, hu₀, huSob_cont, hvol_cont0, hu_ae, hreg,
    hu_joint, hdu_joint, hut_joint, hdut_joint, hut_int⟩ := hflow
  have huniq1 : ∀ t ∈ Ico 0 T, uSob₁ t = uSob t := fun t ht ↦
    h10Vec3_eq_of_ae_eq (huSob₁_ae t ht) (hu_ae t ht)
  have huniq2 : ∀ t ∈ Ico 0 T, uSob₂ t = uSob t := fun t ht ↦
    h10Vec3_eq_of_ae_eq (huSob₂_ae t ht) (hu_ae t ht)
  have huniq3 : ∀ t ∈ Ico 0 T, uSob₃ t = uSob t := fun t ht ↦
    h10Vec3_eq_of_ae_eq (huSob₃_ae t ht) (hu_ae t ht)
  let y : ℝ → ℝ := fun t ↦ l2NormSq (uSob t)
  let e : ℝ → ℝ := fun t ↦ potentialEnergy H₀ (uSob t)
  let d : ℝ → ℝ := fun t ↦ ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin 2))), ‖ut t x‖ ^ 2
  let y' : ℝ → ℝ := fun t ↦ -2 * nehariFunctional H₀ (uSob t)
  have hy0 : y 0 = y₀ := by dsimp only [y, y₀]; rw [hu₀]
  have he0 : e 0 = E₀ := by dsimp only [e, E₀]; rw [hu₀]
  have hy_cont : ContinuousOn y (Ico 0 T) := fun t ht ↦
    continuous_l2NormSq.continuousAt.tendsto.comp (huSob_cont t ht)
  have he_cont : ContinuousOn e (Ico 0 T) := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · have h1 : ContinuousWithinAt (fun r ↦ (1 / 2 : ℝ) * dirichletNormSq (uSob r)) (Ico 0 T) 0 :=
        continuousWithinAt_const.mul
          (continuous_dirichletNormSq.continuousAt.tendsto.comp (huSob_cont 0 ht))
      exact h1.add (continuousWithinAt_const.mul (hvol_cont0.mono Ico_subset_Ici_self))
    · have hd := (hE_deriv₂ t ⟨ht_pos, ht.2⟩).congr_of_eventuallyEq
        (by
          filter_upwards [Ioo_mem_nhds ht_pos ht.2] with s hs
          exact congrArg (potentialEnergy H₀) (huniq2 s (Ioo_subset_Ico_self hs)).symm)
      exact hd.continuousAt.continuousWithinAt
  have hy_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt y (y' t) t := by
    intro t ht
    have h1 := (hy_deriv₁ t ht).congr_of_eventuallyEq
      (by
        filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
        exact congrArg l2NormSq (huniq1 s (Ioo_subset_Ico_self hs)).symm)
    have h2 : y' t = -2 * nehariFunctional H₀ (uSob₁ t) := by
      dsimp only [y']
      rw [huniq1 t (Ioo_subset_Ico_self ht)]
    rwa [← h2] at h1
  have he_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt e (-d t) t := by
    intro t ht
    have h1 := (hE_deriv₂ t ht).congr_of_eventuallyEq
      (by
        filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
        exact congrArg (potentialEnergy H₀) (huniq2 s (Ioo_subset_Ico_self hs)).symm)
    have hd_eq : d t = ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin 2))), ‖ut₂ t x‖ ^ 2 := by
      refine setIntegral_congr_fun Omega.isOpen.measurableSet fun x hx ↦ ?_
      have hut_eq := ((hreg t ht).2.2.2.2.2.2.2.2.2.2.2 x hx).1.unique (hu_deriv₂ t ht x hx)
      rw [hut_eq]
    rwa [← hd_eq] at h1
  have hei : ∀ {t₁ t₂ : ℝ}, 0 ≤ t₁ → t₁ ≤ t₂ → t₂ < T → (∫ s in t₁..t₂, d s) + e t₂ = e t₁ := by
    intro t₁ t₂ ht₁ ht₁₂ ht₂
    have hbase := hei₃ ht₁ ht₁₂ ht₂
    have hu_t₁ : uSob₃ t₁ = uSob t₁ := huniq3 t₁ ⟨ht₁, ht₁₂.trans_lt ht₂⟩
    have hu_t₂ : uSob₃ t₂ = uSob t₂ := huniq3 t₂ ⟨ht₁.trans ht₁₂, ht₂⟩
    have hint_eq : (∫ s in t₁..t₂,
        ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin 2))), ‖ut₃ s x‖ ^ 2) =
        ∫ s in t₁..t₂, d s := by
      refine intervalIntegral.integral_congr_ae ?_
      rw [uIoc_of_le ht₁₂]
      refine Filter.Eventually.of_forall fun s hs ↦ ?_
      have hs_pos : 0 < s := lt_of_le_of_lt ht₁ hs.1
      have hs_mem : s ∈ Ioo 0 T := ⟨hs_pos, lt_of_le_of_lt hs.2 ht₂⟩
      refine setIntegral_congr_fun Omega.isOpen.measurableSet fun x hx ↦ ?_
      have hut_eq := (hu_deriv₃ s hs_mem x hx).unique
        ((hreg s hs_mem).2.2.2.2.2.2.2.2.2.2.2 x hx).1
      rw [hut_eq]
    rw [hu_t₁, hu_t₂, hint_eq] at hbase
    exact hbase
  refine levine_functional_lifespan_le hT hy0 hy₀_pos.le hβ.1 hσ
    (fun s _ ↦ l2NormSq_nonneg _) hy_cont hy_deriv
    (continuousOn_levineFunctional hy_cont) fun t ht ↦ ?_
  let B : ℝ := ∫ s in (0 : ℝ)..t, d s
  let C : ℝ := ∫ s in (0 : ℝ)..t, ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin 2))), ⟪u s x, ut s x⟫_ℝ
  have hB_nn : 0 ≤ B :=
    intervalIntegral.integral_nonneg ht.1.le fun s _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hy_eq_u : ∀ s ∈ Ioc 0 t,
      y s = ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin 2))), ‖u s x‖ ^ 2 := by
    intro s hs
    have hs_mem : s ∈ Ico 0 T := ⟨hs.1.le, hs.2.trans_lt ht.2⟩
    exact l2NormSq_eq_setIntegral_of_ae_eq (hu_ae s hs_mem)
  have hy'_eq_u : ∀ s ∈ Ioo 0 t,
      y' s = 2 * ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin 2))), ⟪u s x, ut s x⟫_ℝ := by
    intro s hs
    have hs_mem : s ∈ Ioo 0 T := ⟨hs.1, hs.2.trans ht.2⟩
    obtain ⟨hu_cd, _, _, hdu_cl, hdu_eq, hu_h2, _, _, _, _, _, hpde⟩ := hreg s hs_mem
    exact neg_two_nehari_eq_two_inner_ut hOmega_bdd hu_cd hdu_cl hdu_eq hu_h2
      (hu_ae s (Ioo_subset_Ico_self hs_mem)) fun x hx ↦ (hpde x hx).2.2
  have hA_int : IntervalIntegrable
      (fun s ↦ ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin 2))), ‖u s x‖ ^ 2) volume 0 t := by
    have hy_int : IntervalIntegrable y volume 0 t :=
      ContinuousOn.intervalIntegrable_of_Icc ht.1.le (hy_cont.mono (Icc_subset_Ico_right ht.2))
    refine hy_int.congr_ae ?_
    rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_uIoc, uIoc_of_le ht.1.le]
    exact Filter.Eventually.of_forall fun s hs ↦ hy_eq_u s hs
  have hB_int : IntervalIntegrable d volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1.le).2
      (hut_int t ⟨ht.1.le, ht.2⟩)
  have hy'_nonneg : ∀ s ∈ Ioo 0 T, 0 ≤ y' s := by
    intro s hs_mem
    have hlower := step1_gronwall_lower_bound hT hlam1 hy_cont he_cont hy_deriv he_deriv
      (fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      (fun r _ ↦ by
        have hneh := nehariFunctional_le_three_mul H₀ hOmega_bdd (uSob r)
        dsimp only [y', e, y]
        linarith)
      s (Ioo_subset_Ico_self hs_mem)
    rw [hy0, he0] at hlower
    have hc_pos : 0 < y₀ - (6 / lam1) * E₀ := by
      have hdiv : (6 / lam1) * E₀ < y₀ := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ hlam1]
        linarith
      linarith
    have hpos_gron : 0 ≤ y s - (6 / lam1) * e s :=
      (mul_nonneg hc_pos.le (Real.exp_pos _).le).trans hlower
    have hmul_lam : 0 ≤ lam1 * (y s - (6 / lam1) * e s) := mul_nonneg hlam1.le hpos_gron
    have hlam_eq : lam1 * (y s - (6 / lam1) * e s) = lam1 * y s - 6 * e s := by
      field_simp [hlam1.ne']
    have hneh := nehariFunctional_le_three_mul H₀ hOmega_bdd (uSob s)
    dsimp only [y', e, y] at hlam_eq hmul_lam ⊢
    linarith
  have hy_mono_Ico : MonotoneOn y (Ico 0 T) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ico 0 T) hy_cont ?_ ?_
    · intro s hs
      rw [interior_Ico] at hs
      exact (hy_deriv s hs).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Ico] at hs
      rw [(hy_deriv s hs).deriv]
      exact hy'_nonneg s hs
  have hC_int : IntervalIntegrable
      (fun s ↦ ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin 2))), ⟪u s x, ut s x⟫_ℝ) volume 0 t := by
    have hy'_int : IntervalIntegrable (fun s ↦ (1 / 2 : ℝ) * y' s) volume 0 t := by
      have hy_uIcc : ContinuousOn y (uIcc 0 t) := by
        rw [uIcc_of_le ht.1.le]
        exact hy_cont.mono (Icc_subset_Ico_right ht.2)
      have hftc_int := intervalIntegral.intervalIntegrable_deriv_of_nonneg hy_uIcc
        (fun s hs ↦ by
          rw [min_eq_left ht.1.le, max_eq_right ht.1.le] at hs
          exact hy_deriv s ⟨hs.1, hs.2.trans ht.2⟩)
        (fun s hs ↦ by
          rw [min_eq_left ht.1.le, max_eq_right ht.1.le] at hs
          exact hy'_nonneg s ⟨hs.1, hs.2.trans ht.2⟩)
      exact hftc_int.const_mul (1 / 2)
    refine hy'_int.congr_ae ?_
    rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_uIoc, uIoc_of_le ht.1.le]
    have hae_ne : ∀ᵐ s ∂volume, s ≠ t := compl_mem_ae_iff.2 (measure_singleton t)
    filter_upwards [hae_ne] with s hne hs
    have hs_oo : s ∈ Ioo 0 t := ⟨hs.1, lt_of_le_of_ne hs.2 hne⟩
    rw [hy'_eq_u s hs_oo]
    ring
  have hCS : C ^ 2 ≤ (∫ s in (0 : ℝ)..t, y s) * B := by
    have hcs0 := sq_doubleIntegral_inner_le ht.1.le
      (fun s hs ↦ ((hreg s ⟨hs.1, hs.2.trans_lt ht.2⟩).1.continuousOn).aestronglyMeasurable
        Omega.isOpen.measurableSet)
      (fun s hs ↦
        ((hreg s ⟨hs.1, hs.2.trans_lt ht.2⟩).2.2.2.2.2.2.1.continuousOn).aestronglyMeasurable
          Omega.isOpen.measurableSet)
      (fun s hs ↦ by
        have hs_mem : s ∈ Ico 0 T := ⟨hs.1.le, hs.2.trans_lt ht.2⟩
        have hi_sq (i : Fin 3) : Integrable
            (fun x ↦ (TauCeti.W1p.value (uSob s i : TauCeti.W1p volume Omega 2) x) ^ 2)
            (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2)))) :=
          (memLp_two_iff_integrable_sq
            (Lp.memLp
              (TauCeti.W1p.value (uSob s i : TauCeti.W1p volume Omega 2))).aestronglyMeasurable).1
            (Lp.memLp (TauCeti.W1p.value (uSob s i : TauCeti.W1p volume Omega 2)))
        have hsum_int : Integrable (fun x ↦
            (TauCeti.W1p.value (uSob s 0 : TauCeti.W1p volume Omega 2) x) ^ 2 +
            ((TauCeti.W1p.value (uSob s 1 : TauCeti.W1p volume Omega 2) x) ^ 2 +
              (TauCeti.W1p.value (uSob s 2 : TauCeti.W1p volume Omega 2) x) ^ 2))
            (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2)))) :=
          (hi_sq 0).add ((hi_sq 1).add (hi_sq 2))
        refine hsum_int.congr ?_
        filter_upwards [ae_all_iff.2 (hu_ae s hs_mem)] with x hval
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        simp [Real.norm_eq_abs, sq_abs, hval 0, hval 1, hval 2, add_assoc])
      (fun s hs ↦ by
        have hs_mem : s ∈ Ioo 0 T := ⟨hs.1, hs.2.trans_lt ht.2⟩
        have : IsFiniteMeasure (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2)))) :=
          isFiniteMeasure_restrict.2 hOmega_bdd.measure_lt_top.ne
        obtain ⟨Sut, hSut⟩ := hOmega_bdd.isCompact_closure.exists_bound_of_continuousOn
          (hreg s hs_mem).2.2.2.2.2.2.2.1
        refine Integrable.of_bound
          (((hreg s hs_mem).2.2.2.2.2.2.1.continuousOn).norm.pow 2 |>.aestronglyMeasurable
            Omega.isOpen.measurableSet) ((max Sut 0) ^ 2) ?_
        filter_upwards [ae_restrict_mem Omega.isOpen.measurableSet] with x hx
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _)
          ((hSut x (subset_closure hx)).trans (le_max_left _ _)) 2)
      hA_int hB_int hC_int
    have hA_eq : ∫ s in (0 : ℝ)..t, ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin 2))), ‖u s x‖ ^ 2 =
        ∫ s in (0 : ℝ)..t, y s := by
      rw [intervalIntegral.integral_of_le ht.1.le, intervalIntegral.integral_of_le ht.1.le]
      exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ (hy_eq_u s hs).symm
    rwa [hA_eq] at hcs0
  have hC_eq : 2 * C = y t - y₀ := by
    have h2C : 2 * C = ∫ s in (0 : ℝ)..t, y' s := by
      dsimp only [C]
      rw [← intervalIntegral.integral_const_mul,
        intervalIntegral.integral_of_le ht.1.le, intervalIntegral.integral_of_le ht.1.le]
      rw [MeasureTheory.setIntegral_congr_ae measurableSet_Ioc]
      have hae_ne : ∀ᵐ s ∂volume, s ≠ t := compl_mem_ae_iff.2 (measure_singleton t)
      filter_upwards [hae_ne] with s hne hs
      have hs_oo : s ∈ Ioo 0 t := ⟨hs.1, lt_of_le_of_ne hs.2 hne⟩
      exact (hy'_eq_u s hs_oo).symm
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1.le
      (hy_cont.mono (Icc_subset_Ico_right ht.2))
      (fun s hs ↦ hy_deriv s ⟨hs.1, hs.2.trans ht.2⟩)
      (by
        have h2C_int : IntervalIntegrable (fun s ↦ 2 *
            ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin 2))), ⟪u s x, ut s x⟫_ℝ) volume 0 t :=
          hC_int.const_mul 2
        refine h2C_int.congr_ae ?_
        rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_uIoc,
          uIoc_of_le ht.1.le]
        have hae_ne : ∀ᵐ s ∂volume, s ≠ t := compl_mem_ae_iff.2 (measure_singleton t)
        filter_upwards [hae_ne] with s hne hs
        have hs_oo : s ∈ Ioo 0 t := ⟨hs.1, lt_of_le_of_ne hs.2 hne⟩
        exact (hy'_eq_u s hs_oo).symm)
    rw [h2C, hftc, hy0]
  have hEI : e t + B = E₀ := by
    have h := hei le_rfl ht.1.le ht.2
    rw [he0] at h
    linarith
  have hy_mono : y₀ ≤ y t := by
    rw [← hy0]
    exact hy_mono_Ico ⟨le_rfl, hT⟩ (Ioo_subset_Ico_self ht) ht.1.le
  have hy'_ineq : lam1 * y t - 6 * e t ≤ y' t := by
    have hneh := nehariFunctional_le_three_mul H₀ hOmega_bdd (uSob t)
    dsimp only [y', e, y]
    linarith
  exact levine_concavity_ineq (Ioo_subset_Ico_self ht)
    (fun s _ ↦ l2NormSq_nonneg _) hy₀_pos.le hβ.1.le hB_nn hCS hC_eq hEI hy_mono hy'_ineq
    (by linarith [hβ.2]) hlam1.le

/-! ### 3. Main Theorem (Theorem 2.1, `\label{main}`) -/

/-- Any initial datum `u₀ ∈ H¹₀(Ω; ℝ³)` satisfying `E(u₀) < (λ₁ / 6) ‖u₀‖₂²` (`\eqref{initial}`)
automatically satisfies `H₀ ≠ 0` and `u₀ ≠ 0`. -/
theorem ne_zero_of_init
    {Omega : Opens (EuclideanSpace ℝ (Fin 2))}
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin 2))))
    {H₀ : ℝ} {u₀ : H10Vec3 Omega}
    (hinit : potentialEnergy H₀ u₀ < (firstDirichletEigenvalue2D Omega / 6) * l2NormSq u₀) :
    H₀ ≠ 0 ∧ u₀ ≠ 0 := by
  refine ⟨?_, ?_⟩
  · rintro rfl
    have hpoinc := firstDirichletEigenvalue2D_mul_l2NormSq_le hOmega_bdd u₀
    have hdir := dirichletNormSq_nonneg u₀
    rw [potentialEnergy_def] at hinit
    linarith
  · rintro rfl
    simp [potentialEnergy_zero, l2NormSq_zero] at hinit

/-- **Theorem 2.1 (`\label{main}`)**:
for any bounded nonempty open domain `Ω ⊆ ℝ²`, constant mean curvature `H₀ ∈ ℝ`, and initial datum
`u₀ ∈ H¹₀(Ω; ℝ³)` satisfying `E(u₀) < (λ₁ / 6) ‖u₀‖₂²` (`\eqref{initial}`), where `λ₁ > 0` is
the first Dirichlet eigenvalue of `-Δ` on `Ω`:
1. Any regular solution `u` to problem (`\label{1.2}`) blows up in finite time (there is no global
   regular solution on `Ω × [0, ∞)`), and
2. For every regular solution `u` on `Ω × [0, T)`, the lifespan `T` satisfies the explicit upper
   bound `T ≤ 16 ‖u₀‖₂² / (λ₁ ‖u₀‖₂² - 6 E(u₀))`. -/
theorem theorem_main
    {Omega : Opens (EuclideanSpace ℝ (Fin 2))}
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin 2))))
    (hOmega_ne : (Omega : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    {H₀ : ℝ} {u₀ : H10Vec3 Omega}
    (hinit : potentialEnergy H₀ u₀ < (firstDirichletEigenvalue2D Omega / 6) * l2NormSq u₀) :
    (∀ u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3),
      ¬ ∀ T > (0 : ℝ), IsRegularHSurfaceFlow H₀ Omega u₀ T u) ∧
    (∀ {T : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)},
      IsRegularHSurfaceFlow H₀ Omega u₀ T u →
      T ≤ 16 * l2NormSq u₀ /
        (firstDirichletEigenvalue2D Omega * l2NormSq u₀ - 6 * potentialEnergy H₀ u₀)) := by
  refine ⟨?_, fun hflow ↦ theorem_main_lifespan_bound hOmega_bdd hOmega_ne hinit hflow⟩
  intro u hglobal
  let B₀ : ℝ := 16 * l2NormSq u₀ /
    (firstDirichletEigenvalue2D Omega * l2NormSq u₀ - 6 * potentialEnergy H₀ u₀)
  have hB₀_nn : 0 ≤ B₀ := by
    have hy₀ : 0 ≤ l2NormSq u₀ := l2NormSq_nonneg u₀
    have hgap : 0 < firstDirichletEigenvalue2D Omega * l2NormSq u₀ - 6 * potentialEnergy H₀ u₀ := by
      linarith
    positivity
  have hT : 0 < B₀ + 1 := by linarith
  have hle := theorem_main_lifespan_bound hOmega_bdd hOmega_ne hinit (hglobal (B₀ + 1) hT)
  dsimp only [B₀] at hle
  linarith

end Papers.arxiv_2104_01513

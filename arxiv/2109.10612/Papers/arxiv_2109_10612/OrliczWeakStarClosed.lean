module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Freddy Delbaen, "Law of Large Numbers for
   Risk Measures", arXiv:2109.10612, https://arxiv.org/abs/2109.10612. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2109_10612.OrliczDualityDelta2
public import Mathlib.Analysis.Normed.Module.WeakDual

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import TauCeti.MeasureTheory.Function.L1Space.Dual

/-!
# Weak* Compactness of Scenario Sets and Non-$L^1$-Closedness Example

This module formalizes the remaining Section 2 (`line 233`) results of Freddy Delbaen's
*Law of Large Numbers for Risk Measures* (`arXiv:2109.10612`):

* **Weak* ($\sigma(L^\Phi, M^\Psi)$) closedness and compactness
  (`ScenarioSet.isWeakStarClosed_of_inOrlicz`, `ScenarioSet.isCompact_weakStar_of_inOrlicz`,
  `ScenarioSet.isClosed_orlicz_of_inOrlicz`)** of any $L^1$-closed convex scenario set
  $\mathcal{S} \subset L^\Phi$.
* **Counterexample (`exists_orliczClosed_convex_not_L1Closed`)**: a convex set of probability
  densities closed in $L^\Phi$ ($L^2((0,1), m)$) need not be closed in $L^1$.

## Main declarations

* `Papers.arxiv_2109_10612.ScenarioSet.orliczDensities`
* `Papers.arxiv_2109_10612.ScenarioSet.weakStarDensities`
* `Papers.arxiv_2109_10612.ScenarioSet.isWeakStarClosed_of_inOrlicz`
* `Papers.arxiv_2109_10612.ScenarioSet.isCompact_weakStar_of_inOrlicz`
* `Papers.arxiv_2109_10612.ScenarioSet.isClosed_orlicz_of_inOrlicz`
* `Papers.arxiv_2109_10612.exists_orliczClosed_convex_not_L1Closed`

## Source correspondence

* `main.tex`, Section 2 (`line 233`).

## Formalization notes

None.
-/

public noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2109_10612

section WeakStarCompactnessAndCounterexample

namespace ScenarioSet

/-- The scenario set $\mathcal{S}$ viewed inside `OrliczSpace ℝ Φ P`. -/
def orliczDensities {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (S : ScenarioSet Ω P) (Φ : ℝ → ℝ) [Fact (IsNFunction Φ)] : Set (OrliczSpace ℝ Φ P) :=
  {u : OrliczSpace ℝ Φ P | (u : Ω → ℝ) ∈ S.densities}

theorem mem_orliczDensities_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (S : ScenarioSet Ω P) (Φ : ℝ → ℝ) [Fact (IsNFunction Φ)] {u : OrliczSpace ℝ Φ P} :
    u ∈ S.orliczDensities Φ ↔ (u : Ω → ℝ) ∈ S.densities :=
  Iff.rfl

/-- The scenario set $\mathcal{S}$ embedded into `WeakDual ℝ (orliczClosure ℝ (nComplement Φ) P)`
via `OrliczSpace.orliczClosurePairing`, giving the $\sigma(L^\Phi, M^\Psi)$ topology. -/
def weakStarDensities {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (S : ScenarioSet Ω P) (Φ : ℝ → ℝ) [Fact (IsNFunction Φ)] :
    Set (WeakDual ℝ (orliczClosure ℝ (nComplement Φ) P)) :=
  {Λ | ∃ u ∈ S.orliczDensities Φ, WeakDual.toStrongDual Λ = OrliczSpace.orliczClosurePairing u}

theorem mem_weakStarDensities_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (S : ScenarioSet Ω P) (Φ : ℝ → ℝ) [Fact (IsNFunction Φ)]
    {Λ : WeakDual ℝ (orliczClosure ℝ (nComplement Φ) P)} :
    Λ ∈ S.weakStarDensities Φ ↔
      ∃ u ∈ S.orliczDensities Φ, WeakDual.toStrongDual Λ = OrliczSpace.orliczClosurePairing u :=
  Iff.rfl

/-- **Delbaen Section 2 (`line 233`)**: Every convex $L^1$-closed scenario set
$\mathcal{S}$ intersected with $L^\Phi$ (`S.weakStarDensities Φ`) is
$\sigma(L^\Phi, M^\Psi)$-closed (in particular when $\mathcal{S} \subset L^\Phi$). -/
theorem isWeakStarClosed_of_inOrlicz {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] (S : ScenarioSet Ω P) {Φ : ℝ → ℝ} [hΦ : Fact (IsNFunction Φ)] :
    IsClosed (S.weakStarDensities Φ) := by
  rw [← closure_eq_iff_isClosed]
  refine subset_antisymm ?_ subset_closure
  intro Λ₀ hΛ₀
  obtain ⟨u₀, hu₀_eq, _⟩ :=
    OrliczSpace.exists_orliczClosurePairing_eq (Φ := Φ) (μ := P) (WeakDual.toStrongDual Λ₀)
  by_cases hu₀_mem : u₀ ∈ S.orliczDensities Φ
  · exact ⟨u₀, hu₀_mem, hu₀_eq.symm⟩
  · exfalso
    have hu₀_not : (u₀ : Ω → ℝ) ∉ S.densities := hu₀_mem
    have hu₀_int : Integrable (u₀ : Ω → ℝ) P :=
      integrable_of_memOrlicz hΦ.out (OrliczSpace.memOrlicz u₀)
    let K : Set (Lp ℝ 1 P) :=
      {x : Lp ℝ 1 P | ∃ (f : Ω → ℝ) (hf : f ∈ S.densities), x = (S.mem_L1 f hf).toL1 f}
    have hK_conv : Convex ℝ K := by
      rintro _ ⟨f₁, hf₁, rfl⟩ _ ⟨f₂, hf₂, rfl⟩ a b ha hb hab
      refine ⟨a • f₁ + b • f₂, S.convex hf₁ hf₂ ha hb hab, ?_⟩
      ext1
      filter_upwards [Lp.coeFn_add (a • (S.mem_L1 f₁ hf₁).toL1 f₁)
          (b • (S.mem_L1 f₂ hf₂).toL1 f₂),
        Lp.coeFn_smul a ((S.mem_L1 f₁ hf₁).toL1 f₁),
        Lp.coeFn_smul b ((S.mem_L1 f₂ hf₂).toL1 f₂),
        Integrable.coeFn_toL1 (S.mem_L1 f₁ hf₁),
        Integrable.coeFn_toL1 (S.mem_L1 f₂ hf₂),
        Integrable.coeFn_toL1 (S.mem_L1 (a • f₁ + b • f₂) (S.convex hf₁ hf₂ ha hb hab))]
        with ω hadd hsa hsb hf1 hf2 hsum
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hadd hsa hsb ⊢
      rw [hadd, hsa, hsb, hf1, hf2, hsum]
      simp
    have hK_closed : IsClosed K := by
      rw [← closure_eq_iff_isClosed]
      refine subset_antisymm ?_ subset_closure
      intro x hx
      rw [Metric.mem_closure_iff] at hx
      have hx_int : Integrable (x : Ω → ℝ) P := L1.integrable_coeFn x
      have hx_mem : (x : Ω → ℝ) ∈ S.densities := by
        refine S.closed_L1 (x : Ω → ℝ) hx_int fun ε hε ↦ ?_
        obtain ⟨y, ⟨f, hf, rfl⟩, hdist⟩ := hx ε hε
        refine ⟨f, hf, ?_⟩
        have hdist_eq : dist x ((S.mem_L1 f hf).toL1 f) = ∫ ω, |x ω - f ω| ∂P := by
          rw [dist_eq_norm, Lp.norm_def,
            eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable _)]
          have hae : (fun ω ↦ ‖(x - (S.mem_L1 f hf).toL1 f : Lp ℝ 1 P) ω‖ₑ) =ᵐ[P]
              fun ω ↦ ENNReal.ofReal |x ω - f ω| := by
            filter_upwards [Lp.coeFn_sub x ((S.mem_L1 f hf).toL1 f),
              Integrable.coeFn_toL1 (S.mem_L1 f hf)] with ω hsub hfω
            rw [hsub, Pi.sub_apply, hfω, Real.eNorm_eq_ofReal_abs]
          have hint_abs : Integrable (fun ω ↦ |x ω - f ω|) P :=
            (hx_int.sub (S.mem_L1 f hf)).abs
          rw [lintegral_congr_ae hae,
            ← ofReal_integral_eq_lintegral_ofReal hint_abs
              (ae_of_all _ fun _ ↦ abs_nonneg _),
            ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ abs_nonneg _)]
        rwa [← hdist_eq]
      refine ⟨x, hx_mem, ?_⟩
      ext1
      exact (Integrable.coeFn_toL1 hx_int).symm
    let x₀ : Lp ℝ 1 P := hu₀_int.toL1 (u₀ : Ω → ℝ)
    have hx₀_not : x₀ ∉ K := by
      rintro ⟨f, hf, heq⟩
      have hae : f =ᵐ[P] u₀ := by
        have h1 : ((S.mem_L1 f hf).toL1 f : Ω → ℝ) =ᵐ[P] x₀ := by rw [← heq]
        exact (Integrable.coeFn_toL1 (S.mem_L1 f hf)).symm.trans
          (h1.trans (Integrable.coeFn_toL1 hu₀_int))
      exact hu₀_not (S.mem_of_ae_eq hf hae)
    obtain ⟨φ, u, hφ_lt, hφ_gt⟩ := geometric_hahn_banach_point_closed hK_conv hK_closed hx₀_not
    let ψ_inf : Lp ℝ ⊤ P := (Lp.dualOneEquiv ℝ P).symm φ
    let ξ_raw : Ω → ℝ := fun ω ↦ -(ψ_inf ω)
    have hξ_memLp : MemLp ξ_raw ⊤ P := (Lp.memLp ψ_inf).neg
    let M : ℝ := (eLpNorm ξ_raw ⊤ P).toReal
    let ξ : Ω → ℝ := fun ω ↦ max (-M) (min M (hξ_memLp.aestronglyMeasurable.mk ξ_raw ω))
    have hξ_meas : Measurable ξ :=
      measurable_const.max
        (measurable_const.min hξ_memLp.aestronglyMeasurable.stronglyMeasurable_mk.measurable)
    have hξ_bdd : ∀ ω, |ξ ω| ≤ M := fun ω ↦ by
      dsimp only [ξ]
      rw [abs_le]
      exact ⟨le_max_left _ _, max_le (by linarith [ENNReal.toReal_nonneg (a := eLpNorm ξ_raw ⊤ P)])
        (min_le_left _ _)⟩
    have hξ_ae : ξ_raw =ᵐ[P] ξ := by
      have hae_bound : ∀ᵐ ω ∂P, ‖ξ_raw ω‖ ≤ M := by
        filter_upwards [ae_le_eLpNormEssSup (f := ξ_raw) (μ := P)] with ω hω
        have hfin : eLpNormEssSup ξ_raw P ≠ ⊤ := by
          rw [← eLpNorm_exponent_top hξ_memLp.aestronglyMeasurable]
          exact hξ_memLp.eLpNorm_lt_top.ne
        have hM_eq : (eLpNormEssSup ξ_raw P).toReal = M := by
          dsimp only [M]; rw [eLpNorm_exponent_top hξ_memLp.aestronglyMeasurable]
        exact (ENNReal.toReal_mono hfin hω).trans_eq hM_eq
      filter_upwards [hξ_memLp.aestronglyMeasurable.ae_eq_mk, hae_bound] with ω hmk hb
      rw [Real.norm_eq_abs, abs_le] at hb
      dsimp only [ξ]
      rw [← hmk, min_eq_right hb.2, max_eq_right hb.1]
    have hpair : ∀ {f : Ω → ℝ} (hf_int : Integrable f P),
        ∫ ω, ξ ω * f ω ∂P = -φ (hf_int.toL1 f) := by
      intro f hf_int
      have h1 : (fun ω ↦ ξ ω * f ω) =ᵐ[P] fun ω ↦ -(ψ_inf ω * f ω) :=
        hξ_ae.mono fun ω hω ↦ by dsimp only; rw [← hω]; dsimp only [ξ_raw]; ring
      have h2 : (fun ω ↦ ψ_inf ω * f ω) =ᵐ[P] fun ω ↦ ψ_inf ω * hf_int.toL1 f ω :=
        (Integrable.coeFn_toL1 hf_int).mono fun ω hω ↦ by dsimp only; rw [hω]
      rw [integral_congr_ae h1, integral_neg, integral_congr_ae h2,
        MeasureTheory.Lp.integral_dualOneEquiv_symm_mul]
    have h_strict : -u < ∫ ω, ξ ω * u₀ ω ∂P := by rw [hpair hu₀_int]; linarith
    have hξ_orlicz : MemOrlicz (toYoungFunction (nComplement Φ)) ξ P :=
      memOrlicz_of_bdd_support hξ_meas.aestronglyMeasurable MeasurableSet.univ
        (measure_ne_top P univ) (ENNReal.toReal_nonneg) hξ_bdd
        (fun _ hx ↦ False.elim (hx (mem_univ _)))
    have hξ_cl : hξ_orlicz.toOrliczSpace ξ ∈ orliczClosure ℝ (nComplement Φ) P := by
      refine mem_orliczClosure_of_ae_bound_of_support MeasurableSet.univ (measure_ne_top P univ)
        (ENNReal.toReal_nonneg (a := eLpNorm ξ_raw ⊤ P)) ?_
        (Eventually.of_forall fun _ hx ↦ False.elim (hx (mem_univ _)))
      filter_upwards [OrliczSpace.coeFn_toOrliczSpace hξ_orlicz] with ω hω
      rw [hω]
      exact hξ_bdd ω
    let v : orliczClosure ℝ (nComplement Φ) P := ⟨hξ_orlicz.toOrliczSpace ξ, hξ_cl⟩
    let T : Set (WeakDual ℝ (orliczClosure ℝ (nComplement Φ) P)) := {Λ | Λ v ≤ -u}
    have hT_closed : IsClosed T := isClosed_Iic.preimage (WeakDual.eval_continuous v)
    have hsub_T : S.weakStarDensities Φ ⊆ T := by
      rintro Λ ⟨w, hw, hΛ_eq⟩
      change Λ v ≤ -u
      have hΛ_val : Λ v = (WeakDual.toStrongDual Λ) v := rfl
      rw [hΛ_val, hΛ_eq, OrliczSpace.orliczClosurePairing_apply]
      have hcomm : ∫ ω, inner ℝ (w ω) (v.1 ω) ∂P = ∫ ω, ξ ω * w ω ∂P := by
        refine integral_congr_ae ?_
        filter_upwards [OrliczSpace.coeFn_toOrliczSpace hξ_orlicz] with ω hω
        rw [RCLike.inner_apply, conj_trivial]
        dsimp only [v]
        rw [hω]
      rw [hcomm, hpair (S.mem_L1 _ hw)]
      have hmem_K : (S.mem_L1 _ hw).toL1 (w : Ω → ℝ) ∈ K := ⟨w, hw, rfl⟩
      linarith [hφ_gt _ hmem_K]
    have hΛ₀_T : Λ₀ ∈ T := (closure_minimal hsub_T hT_closed) hΛ₀
    change Λ₀ v ≤ -u at hΛ₀_T
    have hΛ₀_val : Λ₀ v = ∫ ω, ξ ω * u₀ ω ∂P := by
      have h1 : Λ₀ v = (WeakDual.toStrongDual Λ₀) v := rfl
      rw [h1, ← hu₀_eq, OrliczSpace.orliczClosurePairing_apply]
      refine integral_congr_ae ?_
      filter_upwards [OrliczSpace.coeFn_toOrliczSpace hξ_orlicz] with ω hω
      rw [RCLike.inner_apply, conj_trivial]
      dsimp only [v]
      rw [hω]
    linarith

/-- **Delbaen Section 2 (`line 233`)**: Every convex $L^1$-closed scenario set
$\mathcal{S} \subset L^\Phi$ is $\sigma(L^\Phi, M^\Psi)$-compact. -/
theorem isCompact_weakStar_of_inOrlicz {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] (S : ScenarioSet Ω P) {Φ : ℝ → ℝ} [hΦ : Fact (IsNFunction Φ)]
    (hS : S.InOrlicz Φ) : IsCompact (S.weakStarDensities Φ) := by
  obtain ⟨R, hR⟩ := S.bddAbove_luxemburgNorm_of_inOrlicz hΦ.out hS
  let R₀ : ℝ := max R 0
  have hsub : S.weakStarDensities Φ ⊆
      WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 (2 * R₀) := by
    rintro Λ ⟨u, hu, hΛ_eq⟩
    simp only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right, hΛ_eq]
    have h1 : ‖OrliczSpace.orliczClosurePairing u‖ ≤ 2 * ‖u‖ :=
      OrliczSpace.norm_orliczClosurePairing_le u
    have h2 : ‖u‖ ≤ R₀ := by
      rw [OrliczSpace.norm_def]
      exact (hR (mem_range_self (⟨u, hu⟩ : S.densities))).trans (le_max_left R 0)
    linarith
  exact (WeakDual.isCompact_closedBall
    (0 : StrongDual ℝ (orliczClosure ℝ (nComplement Φ) P))
    (2 * R₀)).of_isClosed_subset (S.isWeakStarClosed_of_inOrlicz) hsub

/-- **Delbaen Section 2 (`line 233`)**: Every convex $L^1$-closed scenario set
$\mathcal{S}$ intersected with $L^\Phi$ is norm-closed in $L^\Phi$ (in particular when
$\mathcal{S} \subset L^\Phi$). -/
theorem isClosed_orlicz_of_inOrlicz {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] (S : ScenarioSet Ω P) {Φ : ℝ → ℝ} [hΦ : Fact (IsNFunction Φ)] :
    IsClosed (S.orliczDensities Φ) := by
  let f : OrliczSpace ℝ Φ P → WeakDual ℝ (orliczClosure ℝ (nComplement Φ) P) :=
    fun u ↦ StrongDual.toWeakDual (OrliczSpace.orliczClosurePairing u)
  have hf_cont : Continuous f :=
    (NormedSpace.Dual.toWeakDual_continuous (𝕜 := ℝ)
      (E := orliczClosure ℝ (nComplement Φ) P)).comp
      OrliczSpace.orliczClosurePairing.continuous
  have hpre : S.orliczDensities Φ = f ⁻¹' S.weakStarDensities Φ := by
    ext u
    constructor
    · intro hu
      exact ⟨u, hu, rfl⟩
    · rintro ⟨u₁, hu₁, heq⟩
      have heq' : OrliczSpace.orliczClosurePairing u = OrliczSpace.orliczClosurePairing u₁ := heq
      rwa [OrliczSpace.orliczClosurePairing_injective heq']
  rw [hpre]
  exact (S.isWeakStarClosed_of_inOrlicz).preimage hf_cont

end ScenarioSet

/-- **Delbaen Section 2 (`line 233`, remark)**: A convex set of probability densities that is
closed in $L^\Phi$ need not be closed in $L^1$. Specifically, for the quadratic Orlicz space
$L^2((0,1), m)$ (`youngPhi quadYoungDeriv`), the convex set of all $L^2$ probability densities is
$L^2$-closed (`IsClosed` in `OrliczSpace`), yet is not $L^1$-closed. -/
theorem exists_orliczClosed_convex_not_L1Closed :
    ∃ (Φ : ℝ → ℝ) (_ : Fact (IsNFunction Φ)) (S₀ : Set (ℝ → ℝ)),
      S₀.Nonempty ∧ Convex ℝ S₀ ∧
      (∀ h ∈ S₀, MemOrlicz (toYoungFunction Φ) h unitProbMeasure ∧
        Integrable h unitProbMeasure ∧ 0 ≤ᵐ[unitProbMeasure] h ∧
        ∫ t, h t ∂unitProbMeasure = 1) ∧
      (∀ h h' : ℝ → ℝ, h ∈ S₀ → h =ᵐ[unitProbMeasure] h' → h' ∈ S₀) ∧
      IsClosed {u : OrliczSpace ℝ Φ unitProbMeasure | (u : ℝ → ℝ) ∈ S₀} ∧
      ∃ h₀ : ℝ → ℝ, Integrable h₀ unitProbMeasure ∧ 0 ≤ᵐ[unitProbMeasure] h₀ ∧
        (∫ t, h₀ t ∂unitProbMeasure = 1) ∧ h₀ ∉ S₀ ∧
        ∀ ε : ℝ, 0 < ε → ∃ h ∈ S₀, ∫ t, |h t - h₀ t| ∂unitProbMeasure < ε := by
  let Φ : ℝ → ℝ := youngPhi quadYoungDeriv
  have hΦ_nfun : IsNFunction Φ := isYoungDerivative_quadYoungDeriv.isNFunction_youngPhi
  have hΦ_fact : Fact (IsNFunction Φ) := ⟨hΦ_nfun⟩
  let S₀ : Set (ℝ → ℝ) := {h | MemOrlicz (toYoungFunction Φ) h unitProbMeasure ∧
    0 ≤ᵐ[unitProbMeasure] h ∧ ∫ t, h t ∂unitProbMeasure = 1}
  have hS₀_nonempty : S₀.Nonempty := by
    refine ⟨fun _ ↦ 1, ?_, Eventually.of_forall fun _ ↦ zero_le_one, by simp⟩
    exact (memSmallOrlicz_of_memLp_top hΦ_nfun (memLp_const (1 : ℝ))).memOrlicz hΦ_nfun
  have hS₀_conv : Convex ℝ S₀ := by
    rintro h₁ ⟨hm₁, hnn₁, hi₁⟩ h₂ ⟨hm₂, hnn₂, hi₂⟩ a b ha hb hab
    have hl₁ := integrable_of_memOrlicz hΦ_nfun hm₁
    have hl₂ := integrable_of_memOrlicz hΦ_nfun hm₂
    refine ⟨(hm₁.const_smul hΦ_nfun.isYoungFunction a).add hΦ_nfun.isYoungFunction
        (hm₂.const_smul hΦ_nfun.isYoungFunction b), ?_, ?_⟩
    · filter_upwards [hnn₁, hnn₂] with t ht₁ ht₂
      exact add_nonneg (mul_nonneg ha ht₁) (mul_nonneg hb ht₂)
    · have hcomb : (fun t ↦ (a • h₁ + b • h₂) t) = fun t ↦ a * h₁ t + b * h₂ t := by
        ext t; simp [smul_eq_mul]
      rw [hcomb, integral_add (hl₁.const_mul a) (hl₂.const_mul b), integral_const_mul,
        integral_const_mul, hi₁, hi₂]
      linarith
  have hS₀_closed : IsClosed {u : OrliczSpace ℝ Φ unitProbMeasure | (u : ℝ → ℝ) ∈ S₀} := by
    rw [← closure_eq_iff_isClosed]
    refine subset_antisymm ?_ subset_closure
    intro u hu
    rw [Metric.mem_closure_iff] at hu
    have hu_int : Integrable (u : ℝ → ℝ) unitProbMeasure :=
      integrable_of_memOrlicz hΦ_nfun (OrliczSpace.memOrlicz u)
    have h1_one : MemOrlicz (toYoungFunction (nComplement Φ)) (fun _ : ℝ ↦ (1 : ℝ))
        unitProbMeasure :=
      (memSmallOrlicz_of_memLp_top hΦ_nfun.nComplement
        (memLp_const (1 : ℝ))).memOrlicz hΦ_nfun.nComplement
    let onePsi : OrliczSpace ℝ (nComplement Φ) unitProbMeasure :=
      h1_one.toOrliczSpace _
    let C₁ : ℝ := 2 * max ‖onePsi‖ 1
    have hC₁_pos : 0 < C₁ := by positivity
    have hu_one : ∫ t, u t ∂unitProbMeasure = 1 := by
      refine eq_of_forall_dist_le fun ε hε ↦ ?_
      obtain ⟨v, hv, hdist⟩ := hu (ε / C₁) (by positivity)
      have hv_mem := OrliczSpace.memOrlicz v
      have hv_int : Integrable (v : ℝ → ℝ) unitProbMeasure :=
        integrable_of_memOrlicz hΦ_nfun hv_mem
      have hsub_mem : MemOrlicz (toYoungFunction Φ) (fun t ↦ (u - v : OrliczSpace ℝ Φ
          unitProbMeasure) t) unitProbMeasure := OrliczSpace.memOrlicz (u - v)
      have hhol := (integrable_mul_of_memOrlicz_nComplement hΦ_nfun hsub_mem h1_one).2
      have heq_sub : ∫ t, (u - v : OrliczSpace ℝ Φ unitProbMeasure) t * 1 ∂unitProbMeasure =
          ∫ t, u t ∂unitProbMeasure - ∫ t, v t ∂unitProbMeasure := by
        rw [← integral_sub hu_int hv_int]
        refine integral_congr_ae ?_
        filter_upwards [OrliczSpace.coeFn_sub u v] with t ht
        rw [ht, Pi.sub_apply, mul_one]
      have hnorm_u_v : luxemburgNorm Φ (fun t ↦ (u - v : OrliczSpace ℝ Φ unitProbMeasure) t)
          unitProbMeasure = dist u v := by
        rw [dist_eq_norm, OrliczSpace.norm_def]
      have hnorm_1 : luxemburgNorm (nComplement Φ) (fun _ : ℝ ↦ (1 : ℝ)) unitProbMeasure ≤
          max ‖onePsi‖ 1 := by
        have h1 : ‖onePsi‖ =
            luxemburgNorm (nComplement Φ) (fun _ : ℝ ↦ (1 : ℝ)) unitProbMeasure :=
          OrliczSpace.norm_toOrliczSpace h1_one
        linarith [le_max_left ‖onePsi‖ 1]
      rw [heq_sub, hv.2.2] at hhol
      rw [Real.dist_eq]
      have hmul_le : 2 * dist u v * luxemburgNorm (nComplement Φ) (fun _ : ℝ ↦ (1 : ℝ))
          unitProbMeasure ≤ C₁ * dist u v := by
        have h1 : 2 * dist u v * luxemburgNorm (nComplement Φ) (fun _ : ℝ ↦ (1 : ℝ))
            unitProbMeasure ≤ 2 * dist u v * max ‖onePsi‖ 1 :=
          mul_le_mul_of_nonneg_left hnorm_1 (mul_nonneg zero_le_two dist_nonneg)
        dsimp only [C₁]
        linarith
      have hlt_eps : C₁ * dist u v < ε := by
        calc C₁ * dist u v < C₁ * (ε / C₁) := mul_lt_mul_of_pos_left hdist hC₁_pos
          _ = ε := by field_simp [hC₁_pos.ne']
      rw [hnorm_u_v] at hhol
      linarith
    have hu_nn : 0 ≤ᵐ[unitProbMeasure] (u : ℝ → ℝ) := by
      let negSet : Set ℝ := {t | (u : ℝ → ℝ) t < 0}
      have hneg_meas : MeasurableSet negSet :=
        measurableSet_lt (OrliczSpace.stronglyMeasurable u).measurable measurable_const
      have hneg_int_ge0 : 0 ≤ ∫ t in negSet, u t ∂unitProbMeasure := by
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        obtain ⟨v, hv, hdist⟩ := hu (ε / C₁) (by positivity)
        have hv_int : Integrable (v : ℝ → ℝ) unitProbMeasure :=
          integrable_of_memOrlicz hΦ_nfun (OrliczSpace.memOrlicz v)
        let ind : ℝ → ℝ := negSet.indicator (fun _ ↦ (1 : ℝ))
        have hind_mem : MemOrlicz (toYoungFunction (nComplement Φ)) ind unitProbMeasure :=
          memOrlicz_of_bdd_support (measurable_const.indicator hneg_meas).aestronglyMeasurable
            MeasurableSet.univ (measure_ne_top _ _) zero_le_one
            (fun t ↦ by by_cases h : t ∈ negSet <;> simp [ind, h])
            (fun _ hx ↦ False.elim (hx (mem_univ _)))
        have hnorm_ind : luxemburgNorm (nComplement Φ) ind unitProbMeasure ≤ max ‖onePsi‖ 1 := by
          have he : eLuxemburgNorm (toYoungFunction (nComplement Φ)) ind unitProbMeasure ≤
              eLuxemburgNorm (toYoungFunction (nComplement Φ)) (fun _ : ℝ ↦ (1 : ℝ))
                unitProbMeasure :=
            eLuxemburgNorm_mono_ae hΦ_nfun.nComplement.isYoungFunction.monotone
              (ae_of_all _ fun t ↦ by by_cases h : t ∈ negSet <;> simp [ind, h])
          have hto : luxemburgNorm (nComplement Φ) ind unitProbMeasure ≤
              luxemburgNorm (nComplement Φ) (fun _ : ℝ ↦ (1 : ℝ)) unitProbMeasure := by
            rw [luxemburgNorm_def, luxemburgNorm_def]
            exact ENNReal.toReal_mono h1_one.eLuxemburgNorm_lt_top.ne he
          exact hto.trans ((OrliczSpace.norm_toOrliczSpace h1_one).symm.trans_le
            (le_max_left ‖onePsi‖ 1))
        have hsub_mem : MemOrlicz (toYoungFunction Φ)
            (fun t ↦ (u - v : OrliczSpace ℝ Φ unitProbMeasure) t) unitProbMeasure :=
          OrliczSpace.memOrlicz (u - v)
        have hhol := (integrable_mul_of_memOrlicz_nComplement hΦ_nfun hsub_mem hind_mem).2
        have hnorm_uv : luxemburgNorm Φ
            (fun t ↦ (u - v : OrliczSpace ℝ Φ unitProbMeasure) t) unitProbMeasure = dist u v := by
          rw [dist_eq_norm, OrliczSpace.norm_def]
        have heq_sub : ∫ t, (u - v : OrliczSpace ℝ Φ unitProbMeasure) t * ind t ∂unitProbMeasure =
            ∫ t in negSet, u t ∂unitProbMeasure - ∫ t in negSet, v t ∂unitProbMeasure := by
          rw [← integral_sub hu_int.integrableOn hv_int.integrableOn,
            ← MeasureTheory.integral_indicator hneg_meas]
          refine integral_congr_ae ?_
          filter_upwards [OrliczSpace.coeFn_sub u v] with t ht
          by_cases hmem : t ∈ negSet
          · dsimp only [ind]
            rw [indicator_of_mem hmem, ht, Pi.sub_apply, mul_one, indicator_of_mem hmem]
          · simp [ind, hmem]
        have hv_set_nn : 0 ≤ ∫ t in negSet, v t ∂unitProbMeasure :=
          integral_nonneg_of_ae (ae_restrict_of_ae hv.2.1)
        have hmul_le : 2 * dist u v * luxemburgNorm (nComplement Φ) ind unitProbMeasure ≤
            C₁ * dist u v := by
          have h1 : 2 * dist u v * luxemburgNorm (nComplement Φ) ind unitProbMeasure ≤
              2 * dist u v * max ‖onePsi‖ 1 :=
            mul_le_mul_of_nonneg_left hnorm_ind (mul_nonneg zero_le_two dist_nonneg)
          dsimp only [C₁]
          linarith
        have hlt_eps : C₁ * dist u v < ε := by
          calc C₁ * dist u v < C₁ * (ε / C₁) := mul_lt_mul_of_pos_left hdist hC₁_pos
            _ = ε := by field_simp [hC₁_pos.ne']
        rw [hnorm_uv, heq_sub] at hhol
        have hlow : -ε < ∫ t in negSet, u t ∂unitProbMeasure -
            ∫ t in negSet, v t ∂unitProbMeasure :=
          (abs_lt.mp (lt_of_le_of_lt (le_trans hhol hmul_le) hlt_eps)).1
        linarith
      have hneg_ae_le0 : ∀ᵐ t ∂unitProbMeasure.restrict negSet, -u t = 0 := by
        have hneg_nn : 0 ≤ᵐ[unitProbMeasure.restrict negSet] fun t ↦ -u t := by
          filter_upwards [ae_restrict_mem hneg_meas] with t ht
          have ht' : (u : ℝ → ℝ) t < 0 := ht
          change (0 : ℝ) ≤ -u t
          linarith
        have hint_le0 : ∫ t in negSet, -u t ∂unitProbMeasure ≤ 0 := by
          rw [integral_neg]
          linarith
        have hint_eq0 : ∫ t in negSet, -u t ∂unitProbMeasure = 0 :=
          le_antisymm hint_le0 (integral_nonneg_of_ae hneg_nn)
        exact (integral_eq_zero_iff_of_nonneg_ae hneg_nn hu_int.neg.integrableOn).mp hint_eq0
      rw [ae_restrict_iff' hneg_meas] at hneg_ae_le0
      filter_upwards [hneg_ae_le0] with t ht
      change (0 : ℝ) ≤ u t
      by_contra hlt
      push Not at hlt
      have ht0 : -u t = 0 := ht hlt
      linarith
    refine ⟨OrliczSpace.memOrlicz u, hu_nn, hu_one⟩
  have hS₀_ae : ∀ h h' : ℝ → ℝ, h ∈ S₀ → h =ᵐ[unitProbMeasure] h' → h' ∈ S₀ := by
    intro h h' hh hae
    refine ⟨hh.1.congr_ae hae, ?_, (integral_congr_ae hae).symm.trans hh.2.2⟩
    filter_upwards [hh.2.1, hae] with t ht1 ht2
    change (0 : ℝ) ≤ h' t
    rw [← ht2]
    exact ht1
  refine ⟨Φ, hΦ_fact, S₀, hS₀_nonempty, hS₀_conv, fun h hh ↦
    ⟨hh.1, integrable_of_memOrlicz hΦ_nfun hh.1, hh.2.1, hh.2.2⟩, hS₀_ae, hS₀_closed, ?_⟩
  let I : ℕ → Set ℝ := fun n ↦ Ico ((2 : ℝ)⁻¹ ^ (n + 1)) ((2 : ℝ)⁻¹ ^ n)
  let c : ℕ → ℝ := fun n ↦ (1 / 2 : ℝ) * (3 / 2 : ℝ) ^ n
  have hI_meas : ∀ n : ℕ, MeasurableSet (I n) := fun _ ↦ measurableSet_Ico
  have hI_disj : Pairwise fun i j ↦ Disjoint (I i) (I j) := fun i j hij ↦ by
    dsimp only; rw [Set.disjoint_left]
    intro t hi hj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have : (2 : ℝ)⁻¹ ^ j ≤ (2 : ℝ)⁻¹ ^ (i + 1) :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.succ_le_of_lt hlt)
      linarith [hi.1, hj.2]
    · have : (2 : ℝ)⁻¹ ^ i ≤ (2 : ℝ)⁻¹ ^ (j + 1) :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.succ_le_of_lt hgt)
      linarith [hj.1, hi.2]
  have hI_sub : ∀ n : ℕ, I n ⊆ Ioo (0 : ℝ) 1 := fun n t ht ↦ by
    have hpos : 0 < (2 : ℝ)⁻¹ ^ (n + 1) := by positivity
    have hle1 : (2 : ℝ)⁻¹ ^ n ≤ (1 : ℝ) := pow_le_one₀ (by positivity) (by norm_num)
    exact ⟨hpos.trans_le ht.1, ht.2.trans_le hle1⟩
  have hPI : ∀ n : ℕ, unitProbMeasure (I n) = ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (n + 1)) := by
    intro n
    rw [unitProbMeasure_def, Measure.restrict_apply (hI_meas n),
      inter_eq_left.mpr (hI_sub n), Real.volume_Ico]
    have hlen : (2 : ℝ)⁻¹ ^ n - (2 : ℝ)⁻¹ ^ (n + 1) = (2 : ℝ)⁻¹ ^ (n + 1) := by
      rw [pow_succ]; ring
    rw [hlen]
  let h₀ : ℝ → ℝ := fun t ↦ ∑' n : ℕ, (I n).indicator (fun _ ↦ c n) t
  have hh₀_hasSum : ∀ t : ℝ, HasSum (fun n : ℕ ↦ (I n).indicator (fun _ ↦ c n) t) (h₀ t) := by
    intro t
    by_cases hmem : ∃ n : ℕ, t ∈ I n
    · obtain ⟨n₀, hn₀⟩ := hmem
      have hzero : ∀ n ≠ n₀, (I n).indicator (fun _ ↦ c n) t = 0 := fun n hn ↦ by
        have hnot : t ∉ I n := fun h ↦ Set.disjoint_left.mp (hI_disj hn) h hn₀
        simp [hnot]
      have hh₀_val : h₀ t = (I n₀).indicator (fun _ ↦ c n₀) t := tsum_eq_single n₀ hzero
      rw [hh₀_val]
      exact hasSum_single n₀ hzero
    · push Not at hmem
      have hz : (fun n : ℕ ↦ (I n).indicator (fun _ ↦ c n) t) = fun _ ↦ 0 := by
        ext n; simp [hmem n]
      have hh₀0 : h₀ t = 0 := by simp [h₀, hmem]
      rw [hz, hh₀0]
      exact hasSum_zero
  have hh₀_meas : Measurable h₀ := by
    refine measurable_of_tendsto_metrizable
      (f := fun N t ↦ ∑ n ∈ Finset.range N, (I n).indicator (fun _ ↦ c n) t)
      (fun N ↦ Finset.measurable_sum _ fun n _ ↦ measurable_const.indicator (hI_meas n))
      (tendsto_pi_nhds.mpr fun t ↦ (hh₀_hasSum t).tendsto_sum_nat)
  have hh₀_nn : ∀ t : ℝ, 0 ≤ h₀ t := fun t ↦
    tsum_nonneg fun n ↦ by
      by_cases h : t ∈ I n
      · rw [indicator_of_mem h]
        dsimp only [c]
        positivity
      · simp [h]
  have hh₀_on_I : ∀ (n : ℕ) (t : ℝ), t ∈ I n → h₀ t = c n := fun n t ht ↦
    ((hh₀_hasSum t).unique (hasSum_single n fun m hm ↦ by
      have hnot : t ∉ I m := fun h ↦ Set.disjoint_left.mp (hI_disj hm) h ht
      simp [hnot])).trans (by simp [ht])
  have hh₀_off : ∀ t : ℝ, t ∉ (⋃ n : ℕ, I n) → h₀ t = 0 := fun t ht ↦ by
    have hnot : ∀ n : ℕ, t ∉ I n := fun n h ↦ ht (mem_iUnion.mpr ⟨n, h⟩)
    simp [h₀, hnot]
  have hgeom_mass : HasSum (fun n : ℕ ↦ (1 / 4 : ℝ) * (3 / 4 : ℝ) ^ n) 1 := by
    have hg := hasSum_geometric_of_lt_one (r := (3 / 4 : ℝ)) (by norm_num) (by norm_num)
    convert hg.mul_left (1 / 4 : ℝ) using 1
    norm_num
  have hterm_mass : ∀ n : ℕ,
      ∫⁻ t in I n, ENNReal.ofReal (h₀ t) ∂unitProbMeasure =
        ENNReal.ofReal ((1 / 4 : ℝ) * (3 / 4 : ℝ) ^ n) := by
    intro n
    have hae : (fun t ↦ ENNReal.ofReal (h₀ t)) =ᵐ[unitProbMeasure.restrict (I n)]
        fun _ ↦ ENNReal.ofReal (c n) := by
      filter_upwards [ae_restrict_mem (hI_meas n)] with t ht
      rw [hh₀_on_I n t ht]
    rw [lintegral_congr_ae hae, setLIntegral_const, hPI n, ← ENNReal.ofReal_mul (by positivity)]
    have hmul : c n * (2 : ℝ)⁻¹ ^ (n + 1) = (1 / 4 : ℝ) * (3 / 4 : ℝ) ^ n := by
      calc c n * (2 : ℝ)⁻¹ ^ (n + 1)
          = (1 / 2 : ℝ) * (3 / 2 : ℝ) ^ n * ((2 : ℝ)⁻¹ ^ n * (2 : ℝ)⁻¹) := by
            dsimp only [c]; rw [pow_succ]
        _ = (1 / 4 : ℝ) * ((3 / 2 : ℝ) * (2 : ℝ)⁻¹) ^ n := by rw [mul_pow]; ring
        _ = (1 / 4 : ℝ) * (3 / 4 : ℝ) ^ n := by norm_num
    rw [hmul]
  have hh₀_lint : ∫⁻ t, ENNReal.ofReal (h₀ t) ∂unitProbMeasure = 1 := by
    have hsplit : (∫⁻ t, ENNReal.ofReal (h₀ t) ∂unitProbMeasure) =
        (∫⁻ t in ⋃ n : ℕ, I n, ENNReal.ofReal (h₀ t) ∂unitProbMeasure) +
          ∫⁻ t in (⋃ n : ℕ, I n)ᶜ, ENNReal.ofReal (h₀ t) ∂unitProbMeasure := by
      have hm := MeasurableSet.iUnion hI_meas
      rw [← setLIntegral_univ, ← union_compl_self (⋃ n : ℕ, I n),
        lintegral_union hm.compl disjoint_compl_right]
    have hcompl0 :
        ∫⁻ t in (⋃ n : ℕ, I n)ᶜ, ENNReal.ofReal (h₀ t) ∂unitProbMeasure = 0 := by
      have hae : (fun t ↦ ENNReal.ofReal (h₀ t)) =ᵐ[unitProbMeasure.restrict (⋃ n : ℕ, I n)ᶜ]
          fun _ ↦ (0 : ℝ≥0∞) := by
        filter_upwards [ae_restrict_mem (MeasurableSet.iUnion hI_meas).compl] with t ht
        simp [hh₀_off t ht]
      rw [lintegral_congr_ae hae, lintegral_zero]
    rw [hsplit, hcompl0, add_zero, lintegral_iUnion hI_meas hI_disj]
    simp_rw [hterm_mass]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hgeom_mass.summable,
      hgeom_mass.tsum_eq, ENNReal.ofReal_one]
  have hh₀_int : Integrable h₀ unitProbMeasure :=
    (lintegral_ofReal_ne_top_iff_integrable hh₀_meas.aestronglyMeasurable
      (ae_of_all _ hh₀_nn)).mp (by rw [hh₀_lint]; exact ENNReal.one_ne_top)
  have hh₀_one : ∫ t, h₀ t ∂unitProbMeasure = 1 := by
    rw [← ENNReal.toReal_one, ← hh₀_lint,
      ← ofReal_integral_eq_lintegral_ofReal hh₀_int (ae_of_all _ hh₀_nn),
      ENNReal.toReal_ofReal (integral_nonneg hh₀_nn)]
  have hh₀_not_orlicz : ¬ MemOrlicz (toYoungFunction Φ) h₀ unitProbMeasure := by
    intro hm
    obtain ⟨k, hk_pos, hk_int⟩ := exists_integrable_mul_of_memOrlicz hΦ_nfun hm
    have hlt_top : ∫⁻ t, ENNReal.ofReal (Φ (k * h₀ t)) ∂unitProbMeasure < ∞ := by
      rw [← ofReal_integral_eq_lintegral_ofReal hk_int (ae_of_all _ fun _ ↦ hΦ_nfun.nonneg _)]
      exact ENNReal.ofReal_lt_top
    have hge_tsum : ∑' n : ℕ, ENNReal.ofReal (k ^ 2 / 16) ≤
        ∫⁻ t, ENNReal.ofReal (Φ (k * h₀ t)) ∂unitProbMeasure := by
      calc ∑' n : ℕ, ENNReal.ofReal (k ^ 2 / 16)
          ≤ ∑' n : ℕ, ∫⁻ t in I n, ENNReal.ofReal (Φ (k * h₀ t)) ∂unitProbMeasure := by
            refine tsum_le_tsum fun n ↦ ?_
            have hae : (fun t ↦ ENNReal.ofReal (Φ (k * h₀ t))) =ᵐ[unitProbMeasure.restrict (I n)]
                fun _ ↦ ENNReal.ofReal (Φ (k * c n)) := by
              filter_upwards [ae_restrict_mem (hI_meas n)] with t ht
              rw [hh₀_on_I n t ht]
            rw [lintegral_congr_ae hae, setLIntegral_const, hPI n,
              ← ENNReal.ofReal_mul (hΦ_nfun.nonneg _)]
            refine ENNReal.ofReal_le_ofReal ?_
            have hΦ_val : Φ (k * c n) * (2 : ℝ)⁻¹ ^ (n + 1) =
                (k ^ 2 / 16) * (9 / 8 : ℝ) ^ n := by
              change youngPhi quadYoungDeriv (k * c n) * (2 : ℝ)⁻¹ ^ (n + 1) = _
              rw [youngPhi_quadYoungDeriv]
              dsimp only [c]
              have hpow : ((3 / 2 : ℝ) ^ n) ^ 2 * (2 : ℝ)⁻¹ ^ n = (9 / 8 : ℝ) ^ n := by
                rw [← pow_mul, mul_comm n 2, pow_mul, ← mul_pow]
                norm_num
              rw [pow_succ]
              calc (k * ((1 / 2 : ℝ) * (3 / 2 : ℝ) ^ n)) ^ 2 / 2 *
                    ((2 : ℝ)⁻¹ ^ n * (2 : ℝ)⁻¹)
                  = (k ^ 2 / 16) * (((3 / 2 : ℝ) ^ n) ^ 2 * (2 : ℝ)⁻¹ ^ n) := by ring
                _ = (k ^ 2 / 16) * (9 / 8 : ℝ) ^ n := by rw [hpow]
            rw [hΦ_val]
            have hpow_ge : (1 : ℝ) ≤ (9 / 8 : ℝ) ^ n := one_le_pow₀ (by norm_num)
            exact le_mul_of_one_le_right (by positivity) hpow_ge
        _ = ∫⁻ t in ⋃ n : ℕ, I n, ENNReal.ofReal (Φ (k * h₀ t)) ∂unitProbMeasure :=
            (lintegral_iUnion hI_meas hI_disj _).symm
        _ ≤ ∫⁻ t, ENNReal.ofReal (Φ (k * h₀ t)) ∂unitProbMeasure := setLIntegral_le_lintegral _ _
    have hpos_const : (0 : ℝ≥0∞) < ENNReal.ofReal (k ^ 2 / 16) := by
      rw [ENNReal.ofReal_pos]
      positivity
    rw [ENNReal.tsum_const_eq_top_of_ne_zero hpos_const.ne', top_le_iff] at hge_tsum
    exact hlt_top.ne hge_tsum
  refine ⟨h₀, hh₀_int, ae_of_all _ hh₀_nn, hh₀_one, fun hmem ↦ hh₀_not_orlicz hmem.1, ?_⟩
  intro ε hε
  have htend_tail : Tendsto (fun N : ℕ ↦ 2 * (3 / 4 : ℝ) ^ (N + 1)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun N : ℕ ↦ (3 / 4 : ℝ) ^ N) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa [pow_succ', mul_assoc] using (h0.const_mul (2 * (3 / 4 : ℝ)))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (htend_tail.eventually (gt_mem_nhds hε))
  have hN_lt := hN N le_rfl
  let J : Set ℝ := Ioo (0 : ℝ) ((2 : ℝ)⁻¹ ^ (N + 1))
  let hN_fn : ℝ → ℝ := fun t ↦ J.indicator (fun _ ↦ (3 / 2 : ℝ) ^ (N + 1)) t +
    ∑ n ∈ Finset.range (N + 1), (I n).indicator (fun _ ↦ c n) t
  have hJ_meas : MeasurableSet J := measurableSet_Ioo
  have hJ_sub : J ⊆ Ioo (0 : ℝ) 1 := fun t ht ↦
    ⟨ht.1, ht.2.trans_le (pow_le_one₀ (by positivity) (by norm_num))⟩
  have hPJ : unitProbMeasure J = ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (N + 1)) := by
    rw [unitProbMeasure_def, Measure.restrict_apply hJ_meas, inter_eq_left.mpr hJ_sub,
      Real.volume_Ioo, sub_zero]
  have hhN_meas : Measurable hN_fn :=
    (measurable_const.indicator hJ_meas).add
      (Finset.measurable_sum _ fun n _ ↦ measurable_const.indicator (hI_meas n))
  have hhN_nn : ∀ t : ℝ, 0 ≤ hN_fn t := fun t ↦ by
    refine add_nonneg (indicator_nonneg (fun _ _ ↦ by positivity) _) ?_
    exact Finset.sum_nonneg fun n _ ↦ indicator_nonneg (fun _ _ ↦ by positivity) _
  have hJ_disj : ∀ n ∈ Finset.range (N + 1), Disjoint J (I n) := by
    intro n hn
    rw [Finset.mem_range] at hn
    rw [Set.disjoint_left]
    intro t htJ htI
    have hpow : (2 : ℝ)⁻¹ ^ (N + 1) ≤ (2 : ℝ)⁻¹ ^ (n + 1) :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) hn
    linarith [htJ.2, htI.1]
  have hhN_bdd : ∀ t : ℝ, |hN_fn t| ≤ (3 / 2 : ℝ) ^ (N + 1) := fun t ↦ by
    rw [abs_of_nonneg (hhN_nn t)]
    by_cases htJ : t ∈ J
    · have hnot : ∀ n ∈ Finset.range (N + 1), t ∉ I n := fun n hn hI ↦
        Set.disjoint_left.mp (hJ_disj n hn) htJ hI
      have hsum0 : ∑ n ∈ Finset.range (N + 1), (I n).indicator (fun _ ↦ c n) t = 0 :=
        Finset.sum_eq_zero fun n hn ↦ by simp [hnot n hn]
      simp [hN_fn, htJ, hsum0]
    · simp only [hN_fn, indicator_of_notMem htJ, zero_add]
      by_cases hmem : ∃ n ∈ Finset.range (N + 1), t ∈ I n
      · obtain ⟨n₀, hn₀_r, hn₀_I⟩ := hmem
        have hsum_single : ∑ n ∈ Finset.range (N + 1), (I n).indicator (fun _ ↦ c n) t =
            c n₀ := by
          rw [Finset.sum_eq_single n₀]
          · simp [hn₀_I]
          · intro m _ hm
            have hnot : t ∉ I m := fun h ↦ Set.disjoint_left.mp (hI_disj hm) h hn₀_I
            simp [hnot]
          · intro hbad; exact absurd hn₀_r hbad
        rw [hsum_single]
        have hn₀_le : n₀ ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn₀_r)
        have hpow_le : (3 / 2 : ℝ) ^ n₀ ≤ (3 / 2 : ℝ) ^ (N + 1) :=
          pow_le_pow_right₀ (by norm_num) (hn₀_le.trans (Nat.le_succ N))
        dsimp only [c]
        linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2) (N + 1)]
      · push Not at hmem
        have hsum0 : ∑ n ∈ Finset.range (N + 1), (I n).indicator (fun _ ↦ c n) t = 0 :=
          Finset.sum_eq_zero fun n hn ↦ by simp [hmem n hn]
        rw [hsum0]
        positivity
  have hhN_orlicz : MemOrlicz (toYoungFunction Φ) hN_fn unitProbMeasure :=
    memOrlicz_of_bdd_support hhN_meas.aestronglyMeasurable MeasurableSet.univ
      (measure_ne_top _ _) (by positivity) hhN_bdd (fun _ hx ↦ False.elim (hx (mem_univ _)))
  have hsum_fin : ∑ n ∈ Finset.range (N + 1), (1 / 4 : ℝ) * (3 / 4 : ℝ) ^ n =
      1 - (3 / 4 : ℝ) ^ (N + 1) := by
    rw [← Finset.mul_sum, geom_sum_eq (by norm_num : (3 / 4 : ℝ) ≠ 1)]
    ring
  have hterm_int : ∀ n : ℕ,
      ∫ t, (I n).indicator (fun _ ↦ c n) t ∂unitProbMeasure =
        (1 / 4 : ℝ) * (3 / 4 : ℝ) ^ n := by
    intro n
    rw [MeasureTheory.integral_indicator (hI_meas n), setIntegral_const, smul_eq_mul,
      Measure.real_def, hPI n, ENNReal.toReal_ofReal (by positivity), mul_comm]
    calc c n * (2 : ℝ)⁻¹ ^ (n + 1)
        = (1 / 2 : ℝ) * (3 / 2 : ℝ) ^ n * ((2 : ℝ)⁻¹ ^ n * (2 : ℝ)⁻¹) := by
          dsimp only [c]; rw [pow_succ]
      _ = (1 / 4 : ℝ) * ((3 / 2 : ℝ) * (2 : ℝ)⁻¹) ^ n := by rw [mul_pow]; ring
      _ = (1 / 4 : ℝ) * (3 / 4 : ℝ) ^ n := by norm_num
  have hJ_int : ∫ t, J.indicator (fun _ ↦ (3 / 2 : ℝ) ^ (N + 1)) t ∂unitProbMeasure =
      (3 / 4 : ℝ) ^ (N + 1) := by
    rw [MeasureTheory.integral_indicator hJ_meas, setIntegral_const, smul_eq_mul,
      Measure.real_def, hPJ, ENNReal.toReal_ofReal (by positivity), mul_comm, ← mul_pow]
    norm_num
  have hhN_one : ∫ t, hN_fn t ∂unitProbMeasure = 1 := by
    have hint_J : Integrable (J.indicator (fun _ ↦ (3 / 2 : ℝ) ^ (N + 1))) unitProbMeasure :=
      (integrable_const _).indicator hJ_meas
    have hint_I : ∀ n : ℕ, Integrable ((I n).indicator (fun _ ↦ c n)) unitProbMeasure :=
      fun n ↦ (integrable_const _).indicator (hI_meas n)
    have hint_sum : Integrable
        (fun t ↦ ∑ n ∈ Finset.range (N + 1), (I n).indicator (fun _ ↦ c n) t)
        unitProbMeasure := by
      have heq_sum : (fun t ↦ ∑ n ∈ Finset.range (N + 1), (I n).indicator (fun _ ↦ c n) t) =
          ∑ n ∈ Finset.range (N + 1), (I n).indicator (fun _ ↦ c n) := by
        ext t; simp [Finset.sum_apply]
      rw [heq_sum]
      exact Finset.sum_induction _ (fun g ↦ Integrable g unitProbMeasure)
        (fun _ _ ha hb ↦ ha.add hb) (integrable_zero _ _ _) (fun n _ ↦ hint_I n)
    rw [integral_add hint_J hint_sum, hJ_int, integral_finsetSum _ fun n _ ↦ hint_I n]
    simp_rw [hterm_int]
    rw [hsum_fin]
    ring
  have hhN_mem : hN_fn ∈ S₀ := ⟨hhN_orlicz, ae_of_all _ hhN_nn, hhN_one⟩
  refine ⟨hN_fn, hhN_mem, ?_⟩
  let K : Set ℝ := Ico ((2 : ℝ)⁻¹ ^ (N + 1)) 1
  have hK_meas : MeasurableSet K := measurableSet_Ico
  have hagree_on_K : ∀ t ∈ K, hN_fn t = h₀ t := by
    intro t htK
    have htJ : t ∉ J := fun htJ ↦ by linarith [htJ.2, htK.1]
    have hnot_ge : ∀ n : ℕ, N + 1 ≤ n → t ∉ I n := by
      intro n hn htI
      have hpow : (2 : ℝ)⁻¹ ^ n ≤ (2 : ℝ)⁻¹ ^ (N + 1) :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) hn
      linarith [htI.2, htK.1]
    have hh₀_fin : h₀ t = ∑ n ∈ Finset.range (N + 1), (I n).indicator (fun _ ↦ c n) t := by
      refine (hh₀_hasSum t).tsum_eq.symm.trans ?_
      rw [← (hh₀_hasSum t).summable.sum_add_tsum_nat_add (N + 1)]
      have htail0 : (∑' k : ℕ, (I (k + (N + 1))).indicator (fun _ ↦ c (k + (N + 1))) t) = 0 := by
        have hzero_fun :
            (fun k : ℕ ↦ (I (k + (N + 1))).indicator (fun _ ↦ c (k + (N + 1))) t) =
              fun _ ↦ 0 := by
          ext k
          simp [hnot_ge (k + (N + 1)) (Nat.le_add_left _ _)]
        rw [hzero_fun, tsum_zero]
      rw [htail0, add_zero]
    simp [hN_fn, htJ, hh₀_fin]
  have hunion_ae : Ioo (0 : ℝ) 1 ⊆ J ∪ K := fun t ht ↦ by
    rcases lt_or_ge t ((2 : ℝ)⁻¹ ^ (N + 1)) with hlt | hge
    · exact Or.inl ⟨ht.1, hlt⟩
    · exact Or.inr ⟨hge, ht.2⟩
  have hI_in_K : ∀ n ∈ Finset.range (N + 1), I n ⊆ K := by
    intro n hn t ht
    rw [Finset.mem_range] at hn
    exact ⟨(pow_le_pow_of_le_one (by positivity) (by norm_num) hn).trans ht.1,
      ht.2.trans_le (pow_le_one₀ (by positivity) (by norm_num))⟩
  have hh₀_K_int : ∫ t in K, h₀ t ∂unitProbMeasure = 1 - (3 / 4 : ℝ) ^ (N + 1) := by
    have hcongr : EqOn h₀ (fun t ↦ ∑ n ∈ Finset.range (N + 1), (I n).indicator (fun _ ↦ c n) t)
        K := fun t ht ↦ by
      have htJ : t ∉ J := fun htJ ↦ by linarith [htJ.2, ht.1]
      have heq := hagree_on_K t ht
      simp only [hN_fn, indicator_of_notMem htJ, zero_add] at heq
      exact heq.symm
    rw [setIntegral_congr_fun hK_meas hcongr,
      integral_finsetSum _ fun n _ ↦ ((integrable_const _).indicator (hI_meas n)).integrableOn]
    have hsub_int : ∀ n ∈ Finset.range (N + 1),
        ∫ t in K, (I n).indicator (fun _ ↦ c n) t ∂unitProbMeasure =
          (1 / 4 : ℝ) * (3 / 4 : ℝ) ^ n := by
      intro n hn
      rw [MeasureTheory.setIntegral_indicator (hI_meas n), inter_eq_self_of_subset_right
        (hI_in_K n hn), ← MeasureTheory.integral_indicator (hI_meas n), hterm_int n]
    rw [Finset.sum_congr rfl hsub_int, hsum_fin]
  have hJK_null : unitProbMeasure (J ∪ K)ᶜ = 0 := by
    rw [unitProbMeasure_def, Measure.restrict_apply (hJ_meas.union hK_meas).compl,
      show (J ∪ K)ᶜ ∩ Ioo (0 : ℝ) 1 = ∅ from
        eq_empty_of_forall_notMem fun _ ht ↦ ht.1 (hunion_ae ht.2),
      measure_empty]
  have hJK_disj : Disjoint J K := by
    rw [Set.disjoint_left]
    intro t htJ htK
    linarith [htJ.2, htK.1]
  have hh₀_J_int : ∫ t in J, h₀ t ∂unitProbMeasure = (3 / 4 : ℝ) ^ (N + 1) := by
    have huniv : ∫ t in J ∪ K, h₀ t ∂unitProbMeasure = 1 := by
      rw [← MeasureTheory.integral_indicator (hJ_meas.union hK_meas), ← hh₀_one]
      refine integral_congr_ae ?_
      filter_upwards [compl_mem_ae_iff.mpr hJK_null] with t ht
      have hmem : t ∈ J ∪ K := by simpa using ht
      simp [hmem]
    have hadd := setIntegral_union hJK_disj hK_meas hh₀_int.integrableOn hh₀_int.integrableOn
    linarith
  have hhN_int : Integrable hN_fn unitProbMeasure :=
    integrable_of_memOrlicz hΦ_nfun hhN_orlicz
  have hdiff_abs_int : Integrable (fun t ↦ |hN_fn t - h₀ t|) unitProbMeasure :=
    (hhN_int.sub hh₀_int).abs
  have hdiff_split : ∫ t, |hN_fn t - h₀ t| ∂unitProbMeasure =
      ∫ t in J, |hN_fn t - h₀ t| ∂unitProbMeasure := by
    have hsplit_JK : ∫ t in J ∪ K, |hN_fn t - h₀ t| ∂unitProbMeasure =
        ∫ t, |hN_fn t - h₀ t| ∂unitProbMeasure := by
      rw [← MeasureTheory.integral_indicator (hJ_meas.union hK_meas)]
      refine integral_congr_ae ?_
      filter_upwards [compl_mem_ae_iff.mpr hJK_null] with t ht
      have hmem : t ∈ J ∪ K := by simpa using ht
      simp [hmem]
    have hK_zero : ∫ t in K, |hN_fn t - h₀ t| ∂unitProbMeasure = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
      rw [hagree_on_K t ht, sub_self, abs_zero]
    have hadd : ∫ t in J ∪ K, |hN_fn t - h₀ t| ∂unitProbMeasure =
        (∫ t in J, |hN_fn t - h₀ t| ∂unitProbMeasure) +
          ∫ t in K, |hN_fn t - h₀ t| ∂unitProbMeasure :=
      setIntegral_union hJK_disj hK_meas hdiff_abs_int.integrableOn hdiff_abs_int.integrableOn
    rw [← hsplit_JK, hadd, hK_zero, add_zero]
  have hhN_J_int : ∫ t in J, hN_fn t ∂unitProbMeasure = (3 / 4 : ℝ) ^ (N + 1) := by
    have hcongr : EqOn hN_fn (J.indicator fun _ ↦ (3 / 2 : ℝ) ^ (N + 1)) J := fun t ht ↦ by
      have hnot : ∀ n ∈ Finset.range (N + 1), t ∉ I n := fun n hn hI ↦
        Set.disjoint_left.mp (hJ_disj n hn) ht hI
      have hsum0 : ∑ n ∈ Finset.range (N + 1), (I n).indicator (fun _ ↦ c n) t = 0 :=
        Finset.sum_eq_zero fun n hn ↦ by simp [hnot n hn]
      simp [hN_fn, hsum0]
    rw [setIntegral_congr_fun hJ_meas hcongr,
      MeasureTheory.setIntegral_indicator hJ_meas, inter_self,
      ← MeasureTheory.integral_indicator hJ_meas, hJ_int]
  have hle_sum : ∫ t in J, |hN_fn t - h₀ t| ∂unitProbMeasure ≤
      ∫ t in J, (hN_fn t + h₀ t) ∂unitProbMeasure := by
    refine setIntegral_mono_on hdiff_abs_int.integrableOn
      (hhN_int.add hh₀_int).integrableOn hJ_meas fun t _ ↦ ?_
    calc |hN_fn t - h₀ t| ≤ |hN_fn t| + |h₀ t| := abs_sub _ _
      _ = hN_fn t + h₀ t := by rw [abs_of_nonneg (hhN_nn t), abs_of_nonneg (hh₀_nn t)]
  rw [hdiff_split]
  have hsum_val : ∫ t in J, (hN_fn t + h₀ t) ∂unitProbMeasure = 2 * (3 / 4 : ℝ) ^ (N + 1) := by
    rw [integral_add hhN_int.integrableOn hh₀_int.integrableOn, hhN_J_int, hh₀_J_int]
    ring
  linarith

end WeakStarCompactnessAndCounterexample

end Papers.arxiv_2109_10612

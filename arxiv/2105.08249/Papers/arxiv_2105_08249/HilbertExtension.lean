module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Bokalo, O. Sus, "Optimal Control
   Problems for Evolutionary Variational Inequalities with Volterra type Operators",
   arXiv:2105.08249, https://arxiv.org/abs/2105.08249. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Variational.MoreauDecomposition
public import PaperLib.Optimization.MonotoneOperator.MaximalMonotone
public import PaperLib.Optimization.VariationalAnalysis.ProximalCalculus
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Papers.arxiv_2105_08249.Defs

import PaperLib.Analysis.Variational.DirectMethod
import PaperLib.Optimization.MonotoneOperator.ResolventCalculus
import Mathlib.Analysis.LocallyConvex.Separation
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Hilbert Potential Extensions, Maximal Monotonicity, and Pettis Measurability Lifts

Establishes the Hilbert-space extension `Φ_H : H → EReal` of a coercive convex potential
`Φ : V → EReal` across an evolution triple `ι : V →L[ℝ] H`, its properness, convexity, and lower
semicontinuity on `H` (via reflexive weak compactness on `V`), the subdifferential compatibility
`g ∈ ∂Φ_H(ι v) ↔ ι.gelfandDual g ∈ ∂Φ(v)`, maximal monotonicity of `∂Φ_H`, closedness of `ι(B_M)`,
and Pettis strong measurability of bounded lifts from `C([0, T]; H)` into `L^∞(0, T; V)` for
Sections 3–5 of M. Bokalo and O. Sus, *Optimal Control Problems for Evolutionary Variational
Inequalities with Volterra type Operators* (`arXiv:2105.08249`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2105_08249.IsEvolutionTriple.separableSpace`: separability of `H` from
  separability of `V` and dense range of `ι`.
* `Papers.arxiv_2105_08249.hilbertExtension`, `Papers.arxiv_2105_08249.hilbertExtension_def`,
  `Papers.arxiv_2105_08249.hilbertExtension_apply_of_inj`,
  `Papers.arxiv_2105_08249.hilbertExtension_of_notMem_range`,
  `Papers.arxiv_2105_08249.hilbertExtension_nonneg`,
  `Papers.arxiv_2105_08249.hilbertExtension_zero`,
  `Papers.arxiv_2105_08249.isProper_hilbertExtension`,
  `Papers.arxiv_2105_08249.isProperPotential_hilbertExtension`,
  `Papers.arxiv_2105_08249.convex_epigraph_hilbertExtension`,
  `Papers.arxiv_2105_08249.lowerSemicontinuous_hilbertExtension`.
* `Papers.arxiv_2105_08249.mem_subdifferential_hilbertExtension_iff`,
  `Papers.arxiv_2105_08249.isMaximalMonotone_subdifferential_hilbertExtension`,
  `Papers.arxiv_2105_08249.isClosed_image_closedBall_of_reflexive`.
* `Papers.arxiv_2105_08249.aestronglyMeasurable_lift_of_continuous_comp_eq`,
  `Papers.arxiv_2105_08249.memLp_top_lift_of_continuous_comp_eq`.

## Source correspondence

* Section 2: `IsEvolutionTriple.separableSpace`.
* Section 3 and Section 5: `hilbertExtension`, `lowerSemicontinuous_hilbertExtension`,
  `mem_subdifferential_hilbertExtension_iff`, `isMaximalMonotone_subdifferential_hilbertExtension`,
  `isClosed_image_closedBall_of_reflexive`, `aestronglyMeasurable_lift_of_continuous_comp_eq`,
  `memLp_top_lift_of_continuous_comp_eq`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2105_08249

section Separability

/-- If `V` is separable and `ι : V →L[ℝ] H` is an evolution triple (`DenseRange ι`), then the
pivot Hilbert space `H` is also separable. -/
theorem IsEvolutionTriple.separableSpace {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [SeparableSpace V] [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ι : V →L[ℝ] H}
    (hι : IsEvolutionTriple ι) : SeparableSpace H := by
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq V
  exact ⟨⟨Set.range (fun n ↦ ι (d n)), Set.countable_range _, hι.2.1.comp hd ι.continuous⟩⟩

end Separability

section HilbertExtensionBasic
variable {V H : Type*} [AddCommMonoid V] [Module ℝ V] [TopologicalSpace V]
  [AddCommMonoid H] [Module ℝ H] [TopologicalSpace H]

/-- Extension `Φ_H : H → EReal` of a potential `Φ : V → EReal` along `ι : V →L[ℝ] H`, equal to
`Φ v` on `ι v` (for injective `ι`) and `⊤` outside `Set.range ι`. -/
def hilbertExtension (ι : V →L[ℝ] H) (Φ : V → EReal) (h : H) : EReal :=
  by classical exact if hv : ∃ v : V, ι v = h then Φ hv.choose else ⊤

/-- Unfolding identity for `hilbertExtension`. -/
theorem hilbertExtension_def (ι : V →L[ℝ] H) (Φ : V → EReal) (h : H) :
    hilbertExtension ι Φ h =
      by classical exact if hv : ∃ v : V, ι v = h then Φ hv.choose else ⊤ := by rfl

/-- Evaluation of `hilbertExtension ι Φ` on `ι v` when `ι` is injective. -/
theorem hilbertExtension_apply_of_inj {ι : V →L[ℝ] H} (hι : Function.Injective ι)
    (Φ : V → EReal) (v : V) : hilbertExtension ι Φ (ι v) = Φ v := by
  classical
  have hv : ∃ w : V, ι w = ι v := ⟨v, rfl⟩
  simp only [hilbertExtension_def, hv, ↓reduceDIte]
  exact congrArg Φ (hι hv.choose_spec)

/-- `hilbertExtension ι Φ` takes the value `⊤` outside `Set.range ι`. -/
theorem hilbertExtension_of_notMem_range {ι : V →L[ℝ] H} (Φ : V → EReal) {h : H}
    (hh : h ∉ Set.range ι) : hilbertExtension ι Φ h = ⊤ := by
  classical
  have hnot : ¬ ∃ v : V, ι v = h := by simpa [Set.mem_range] using hh
  simp only [hilbertExtension_def, hnot, ↓reduceDIte]

/-- Convexity of the real epigraph of `hilbertExtension ι Φ` under injectivity and `(𝒜₁)`. -/
theorem convex_epigraph_hilbertExtension {ι : V →L[ℝ] H} (hι : Function.Injective ι)
    {Φ : V → EReal} (hconv : IsConvexPotential Φ) :
    Convex ℝ {q : H × ℝ | hilbertExtension ι Φ q.1 ≤ q.2} := by
  rintro ⟨h₁, r₁⟩ hmem₁ ⟨h₂, r₂⟩ hmem₂ a b ha hb hab
  have hmem_range {h : H} {r : ℝ} (hmem : hilbertExtension ι Φ h ≤ r) : h ∈ Set.range ι := by
    by_contra hnot
    rw [hilbertExtension_of_notMem_range Φ hnot] at hmem
    exact (lt_top_iff_ne_top.mpr (EReal.coe_ne_top r)).not_ge hmem
  obtain ⟨v₁, rfl⟩ := hmem_range hmem₁; obtain ⟨v₂, rfl⟩ := hmem_range hmem₂
  simp only [mem_ofPred_eq, hilbertExtension_apply_of_inj hι] at hmem₁ hmem₂
  have hcomb : Φ (a • v₁ + b • v₂) ≤ ((a * r₁ + b * r₂ : ℝ) : EReal) := by
    simpa only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mem_ofPred_eq] using
      (isConvexPotential_iff.mp hconv) (x := (v₁, r₁)) (y := (v₂, r₂)) hmem₁ hmem₂ ha hb hab
  simpa only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mem_ofPred_eq, ← map_smul, ← map_add,
    hilbertExtension_apply_of_inj hι] using hcomb

end HilbertExtensionBasic

section HilbertExtensionCoercive
variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [AddCommMonoid H] [Module ℝ H] [TopologicalSpace H]
  {ι : V →L[ℝ] H} {Φ : V → EReal} {p K : ℝ}

/-- Nonnegativity of `hilbertExtension ι Φ` under coercivity condition `(𝒜₃)`. -/
theorem hilbertExtension_nonneg (hcoerc : IsCoercivePotential Φ p K) (h : H) :
    0 ≤ hilbertExtension ι Φ h := by
  classical
  rw [hilbertExtension_def]
  split_ifs with hv
  · rcases (isCoercivePotential_iff.mp hcoerc) with ⟨-, -, hK, -, hgrow⟩
    rcases eq_or_ne (Φ hv.choose) ⊤ with htop | hne
    · rw [htop]; exact le_top
    · exact (EReal.coe_le_coe_iff.mpr
        (mul_nonneg hK.le (Real.rpow_nonneg (norm_nonneg _) p))).trans (hgrow _ hne)
  · exact le_top

/-- `hilbertExtension ι Φ 0 = 0` for injective `ι` under coercivity condition `(𝒜₃)`. -/
theorem hilbertExtension_zero (hι : Function.Injective ι) (hcoerc : IsCoercivePotential Φ p K) :
    hilbertExtension ι Φ 0 = 0 := by
  have h0 : (0 : H) = ι 0 := (map_zero ι).symm
  rw [h0, hilbertExtension_apply_of_inj hι, (isCoercivePotential_iff.mp hcoerc).2.2.2.1]

/-- Properness (`TauCeti.IsProper`) of `hilbertExtension ι Φ` under injectivity and `(𝒜₃)`. -/
theorem isProper_hilbertExtension (hι : Function.Injective ι)
    (hcoerc : IsCoercivePotential Φ p K) : TauCeti.IsProper (hilbertExtension ι Φ) := by
  classical
  rw [TauCeti.isProper_iff]
  refine ⟨fun h ↦ ?_, 0, by rw [hilbertExtension_zero hι hcoerc]; exact EReal.zero_ne_top⟩
  rw [hilbertExtension_def]
  split_ifs with hv
  · exact (isCoercivePotential_iff.mp hcoerc).1 hv.choose
  · exact top_ne_bot

/-- Properness (`VariationalAnalysis.IsProperPotential`) of `hilbertExtension ι Φ`. -/
theorem isProperPotential_hilbertExtension (hι : Function.Injective ι)
    (hcoerc : IsCoercivePotential Φ p K) :
    VariationalAnalysis.IsProperPotential (hilbertExtension ι Φ) := by
  rw [VariationalAnalysis.isProperPotential_iff]
  exact TauCeti.isProper_iff.mp (isProper_hilbertExtension hι hcoerc)

end HilbertExtensionCoercive

section ReflexiveClosedAndLsc
variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

private lemma eq_of_tendsto_weak_and_strong {ι : V →L[ℝ] H} {v : ℕ → V} {v₀ : V} {h : H}
    (hw : Tendsto (fun k ↦ toWeakSpace ℝ V (v k)) atTop (𝓝 (toWeakSpace ℝ V v₀)))
    (hs : Tendsto (fun k ↦ ι (v k)) atTop (𝓝 h)) : ι v₀ = h := by
  refine sub_eq_zero.mp (SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ) fun f ↦ ?_)
  rw [map_sub, sub_eq_zero]
  exact tendsto_nhds_unique
    (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hw (f.comp ι))
    ((f.continuous.tendsto h).comp hs)

/-- For a reflexive real normed space `V` and `ι : V →L[ℝ] H`, `ι '' closedBall 0 M` is closed. -/
theorem isClosed_image_closedBall_of_reflexive
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ V))
    (ι : V →L[ℝ] H) (M : ℝ) : IsClosed (ι '' Metric.closedBall (0 : V) M) := by
  rw [← isSeqClosed_iff_isClosed]; intro u h hu hlim
  choose v hvM hvu using hu
  obtain ⟨_, ⟨v₀, hv₀M, rfl⟩, φ, hφ_mono, hφ_lim⟩ :=
    TauCeti.isSeqCompact_toWeakSpace_of_isCompact
      (TauCeti.isCompact_toWeakSpace_closedBall hrefl (0 : V) M)
      (fun k ↦ mem_image_of_mem _ (hvM k))
  exact ⟨v₀, hv₀M, eq_of_tendsto_weak_and_strong hφ_lim
    (by simpa only [Function.comp_def, hvu] using hlim.comp hφ_mono.tendsto_atTop)⟩

/-- Lower semicontinuity of `hilbertExtension ι Φ` on `H` for reflexive `V`, injective `ι`, and a
convex, l.s.c., coercive potential `Φ : V → EReal`. -/
theorem lowerSemicontinuous_hilbertExtension {ι : V →L[ℝ] H}
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ V))
    (hι : Function.Injective ι) {Φ : V → EReal} {p K : ℝ}
    (hconv : IsConvexPotential Φ) (hlsc : IsLscPotential Φ)
    (hcoerc : IsCoercivePotential Φ p K) : LowerSemicontinuous (hilbertExtension ι Φ) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]; intro a
  induction a with
  | top => exact (show hilbertExtension ι Φ ⁻¹' Iic ⊤ = univ by ext; simp) ▸ isClosed_univ
  | bot =>
    have hempty : hilbertExtension ι Φ ⁻¹' Iic ⊥ = ∅ := by
      ext h; simp only [mem_preimage, mem_Iic, le_bot_iff, mem_empty_iff_false, iff_false]
      exact (isProper_hilbertExtension hι hcoerc).ne_bot h
    exact hempty ▸ isClosed_empty
  | coe r =>
    rw [← isSeqClosed_iff_isClosed]; intro u h hu hlim
    rcases (isCoercivePotential_iff.mp hcoerc) with ⟨-, hp2, hK, -, hgrow⟩
    have hp_pos : 0 < p := by linarith
    have hex_v (k : ℕ) : ∃ v : V, ι v = u k := by
      by_contra hnot
      have htop := hilbertExtension_of_notMem_range Φ (by simpa [Set.mem_range] using hnot)
      have hk : hilbertExtension ι Φ (u k) ≤ r := hu k
      rw [htop] at hk; exact (lt_top_iff_ne_top.mpr (EReal.coe_ne_top r)).not_ge hk
    choose v hv using hex_v
    let M : ℝ := (max r 0 / K) ^ (1 / p)
    have hv_ball (k : ℕ) : v k ∈ Metric.closedBall (0 : V) M := by
      rw [mem_closedBall_zero_iff]
      have hΦk : Φ (v k) ≤ r := by
        have hk : hilbertExtension ι Φ (u k) ≤ r := hu k
        rwa [← hv k, hilbertExtension_apply_of_inj hι] at hk
      have hKr : K * ‖v k‖ ^ p ≤ r := EReal.coe_le_coe_iff.mp
        ((hgrow (v k) (ne_top_of_le_ne_top (EReal.coe_ne_top r) hΦk)).trans hΦk)
      have h1 : (‖v k‖ ^ p) ^ (1 / p) ≤ M := Real.rpow_le_rpow
        (Real.rpow_nonneg (norm_nonneg _) p) ((le_div_iff₀' hK).mpr (hKr.trans (le_max_left r 0)))
        (by positivity)
      rwa [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp_pos.ne', Real.rpow_one] at h1
    obtain ⟨_, ⟨v₀, -, rfl⟩, φ, hφ_mono, hφ_lim⟩ :=
      TauCeti.isSeqCompact_toWeakSpace_of_isCompact
        (TauCeti.isCompact_toWeakSpace_closedBall hrefl (0 : V) M)
        (fun k ↦ mem_image_of_mem _ (hv_ball k))
    have hιv₀ : ι v₀ = h := eq_of_tendsto_weak_and_strong hφ_lim
      (by simpa only [Function.comp_def, hv] using hlim.comp hφ_mono.tendsto_atTop)
    have hΦ_le : Φ v₀ ≤ r := by
      calc Φ v₀ ≤ liminf (fun k ↦ Φ (v (φ k))) atTop :=
            TauCeti.isWeakSeqLowerSemicontinuous_iff.mp
              ((isLscPotential_iff.mp hlsc).isWeakSeqLowerSemicontinuous_of_convex_epigraph
                (isConvexPotential_iff.mp hconv)) hφ_lim
        _ ≤ liminf (fun _ : ℕ ↦ (r : EReal)) atTop := liminf_le_liminf <| Eventually.of_forall
            fun k ↦ by
              have hk : hilbertExtension ι Φ (u (φ k)) ≤ r := hu (φ k)
              rwa [← hv (φ k), hilbertExtension_apply_of_inj hι] at hk
        _ = r := liminf_const _
    change hilbertExtension ι Φ h ≤ r
    rwa [← hιv₀, hilbertExtension_apply_of_inj hι]

end ReflexiveClosedAndLsc

section SubdifferentialAndPettis
variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Subdifferential compatibility between `Φ_H` in `H` and `Φ` in `V`: for injective `ι`,
`g ∈ ∂Φ_H(ι v)` if and only if `ι.gelfandDual g ∈ ∂Φ(v)`. -/
theorem mem_subdifferential_hilbertExtension_iff {ι : V →L[ℝ] H} (hι : Function.Injective ι)
    {Φ : V → EReal} {v : V} {g : H} :
    g ∈ TauCeti.subdifferential (innerₗ H) (hilbertExtension ι Φ) (ι v) ↔
      ι.gelfandDual g ∈ TauCeti.subdifferential (topDualPairing ℝ V).flip Φ v := by
  simp only [TauCeti.mem_subdifferential_iff, hilbertExtension_apply_of_inj hι]
  have hpair (w : V) : innerₗ H (ι w - ι v) g =
      (topDualPairing ℝ V).flip (w - v) (ι.gelfandDual g) := by
    rw [innerₗ_apply_apply, LinearMap.flip_apply, topDualPairing_apply,
      ContinuousLinearMap.gelfandDual_apply, map_sub, real_inner_comm]
  refine ⟨fun ⟨hbot, htop, hineq⟩ ↦ ⟨hbot, htop, fun w ↦ ?_⟩,
    fun ⟨hbot, htop, hineq⟩ ↦ ⟨hbot, htop, fun h ↦ ?_⟩⟩
  · have hw := hineq (ι w); rwa [hilbertExtension_apply_of_inj hι, hpair w] at hw
  · by_cases hh : h ∈ Set.range ι
    · obtain ⟨w, rfl⟩ := hh; rw [hilbertExtension_apply_of_inj hι, hpair w]; exact hineq w
    · rw [hilbertExtension_of_notMem_range Φ hh]; exact le_top

/-- **Maximal monotonicity of `∂Φ_H`**: for reflexive `V`, Hilbert `H`, injective `ι : V →L[ℝ] H`,
and a potential `Φ : V → EReal` satisfying `(𝒜₁)`–`(𝒜₃)`, `∂Φ_H` is maximally monotone. -/
theorem isMaximalMonotone_subdifferential_hilbertExtension [CompleteSpace H]
    {ι : V →L[ℝ] H} (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ V))
    (hι : Function.Injective ι) {Φ : V → EReal} {p K : ℝ}
    (hconv : IsConvexPotential Φ) (hlsc : IsLscPotential Φ)
    (hcoerc : IsCoercivePotential Φ p K) :
    MonotoneOperator.IsMaximalMonotone
      (TauCeti.subdifferential (innerₗ H) (hilbertExtension ι Φ)) :=
  MonotoneOperator.isMaximalMonotone_subdifferential
    (isProperPotential_hilbertExtension hι hcoerc)
    (convex_epigraph_hilbertExtension hι hconv)
    (lowerSemicontinuous_hilbertExtension hrefl hι hconv hlsc hcoerc)

private lemma denseRange_gelfandDual_of_reflexive_injective {ι : V →L[ℝ] H}
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ V))
    (hι : Function.Injective ι) : DenseRange ι.gelfandDual := by
  let S : Submodule ℝ (StrongDual ℝ V) := LinearMap.range ι.gelfandDual.toLinearMap
  intro ℓ; change ℓ ∈ closure (S : Set (StrongDual ℝ V)); by_contra hℓ
  obtain ⟨Λ, u, hS_lt, hu_lt⟩ :=
    geometric_hahn_banach_closed_point S.convex.closure isClosed_closure hℓ
  have hΛ_zero : ∀ a ∈ (S : Set (StrongDual ℝ V)), Λ a = 0 := fun a ha ↦ by
    by_contra hne
    have hlt := hS_lt _ (subset_closure (S.smul_mem ((|u| + 1) / Λ a) ha))
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hne] at hlt; linarith [le_abs_self u]
  obtain ⟨x, hx⟩ := hrefl Λ
  have hιx : ι x = 0 := (inner_self_eq_zero (𝕜 := ℝ)).mp <| by
    have h0 := hΛ_zero (ι.gelfandDual (ι x)) ⟨ι x, rfl⟩
    rwa [← hx, NormedSpace.dual_def, ContinuousLinearMap.gelfandDual_apply] at h0
  have hΛ0 : Λ = 0 := by rw [← hx, hι (hιx.trans (map_zero ι).symm), map_zero]
  have h0u : 0 < u := by simpa [hΛ0] using hS_lt 0 (subset_closure S.zero_mem)
  simp [hΛ0] at hu_lt; linarith

/-- **Pettis measurability lift**: if `V` is separable and reflexive, `ι : V →L[ℝ] H` is injective
into an inner product space `H`, and `yV : ℝ → V` is a bounded lift on `[0, T]` of a continuous
trajectory `yC ∈ C([0, T]; H)` (`ι (yV t) = yC t` for `t ∈ [0, T]`), then `yV` is strongly
measurable a.e. on `(0, T)`. -/
theorem aestronglyMeasurable_lift_of_continuous_comp_eq [SeparableSpace V]
    {ι : V →L[ℝ] H} (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ V))
    (hι : Function.Injective ι) {T : ℝ} (hT : 0 < T)
    {yC : C(Icc (0 : ℝ) T, H)} {yV : ℝ → V}
    (hlift : ∀ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T), ι (yV t) = yC ⟨t, ht⟩)
    (hbdd : ∃ M : ℝ, ∀ t ∈ Icc (0 : ℝ) T, ‖yV t‖ ≤ M) :
    AEStronglyMeasurable yV (volume.restrict (Ioo (0 : ℝ) T)) := by
  obtain ⟨M, hM⟩ := hbdd
  let M₀ : ℝ := max M 0
  have hM₀_nn : 0 ≤ M₀ := le_max_right M 0
  have hM₀ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : ‖yV t‖ ≤ M₀ := (hM t ht).trans (le_max_left M 0)
  have hdense := denseRange_gelfandDual_of_reflexive_injective hrefl hι
  have hweak_cont (ℓ : StrongDual ℝ V) : Continuous (fun t : Icc (0 : ℝ) T ↦ ℓ (yV t.1)) := by
    rw [Metric.continuous_iff]; intro t₀ ε hε
    obtain ⟨h, hh⟩ := Metric.denseRange_iff.mp hdense ℓ (ε / (3 * (M₀ + 1))) (by positivity)
    have hnorm_diff : ‖ℓ - ι.gelfandDual h‖ < ε / (3 * (M₀ + 1)) := by rwa [dist_eq_norm] at hh
    obtain ⟨δ, hδ, hfh⟩ := Metric.continuous_iff.mp
      (continuous_const.inner yC.continuous : Continuous (fun t : Icc (0 : ℝ) T ↦ ⟪h, yC t⟫_ℝ))
      t₀ (ε / 3) (by positivity)
    refine ⟨δ, hδ, fun t ht ↦ ?_⟩
    have herr (s : Icc (0 : ℝ) T) : |ℓ (yV s.1) - ⟪h, yC s⟫_ℝ| < ε / 3 := by
      have heq : ℓ (yV s.1) - ⟪h, yC s⟫_ℝ = (ℓ - ι.gelfandDual h) (yV s.1) := by
        rw [sub_apply, ContinuousLinearMap.gelfandDual_apply, hlift s.1 s.2]
      rw [heq, ← Real.norm_eq_abs]
      calc ‖(ℓ - ι.gelfandDual h) (yV s.1)‖
          ≤ (ε / (3 * (M₀ + 1))) * M₀ := ((ℓ - ι.gelfandDual h).le_opNorm _).trans
            (mul_le_mul hnorm_diff.le (hM₀ s.1 s.2) (norm_nonneg _) (by positivity))
        _ < (ε / (3 * (M₀ + 1))) * (M₀ + 1) := by gcongr; linarith
        _ = ε / 3 := by field_simp [(by positivity : 3 * (M₀ + 1) ≠ 0)]
    have hmid : |⟪h, yC t⟫_ℝ - ⟪h, yC t₀⟫_ℝ| < ε / 3 := by simpa only [Real.dist_eq] using hfh t ht
    rw [Real.dist_eq]
    linarith [abs_sub_le (ℓ (yV t.1)) ⟪h, yC t⟫_ℝ (ℓ (yV t₀.1)),
      abs_sub_le ⟪h, yC t⟫_ℝ ⟪h, yC t₀⟫_ℝ (ℓ (yV t₀.1)),
      abs_sub_comm ⟪h, yC t₀⟫_ℝ (ℓ (yV t₀.1)), herr t, herr t₀]
  let : MeasurableSpace V := borel V
  have : BorelSpace V := ⟨rfl⟩
  let g : Icc (0 : ℝ) T → V := fun t ↦ yV t.1
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq V
  choose ℓ hℓ_norm hℓ_val using fun n : ℕ ↦ exists_dual_vector'' ℝ (d n)
  have hnorm_iff (z : V) (r : ℝ) : ‖z‖ ≤ r ↔ ∀ n : ℕ, ℓ n z ≤ r := by
    refine ⟨fun hz n ↦ (le_abs_self _).trans (((ℓ n).le_opNorm z).trans
      ((mul_le_mul (hℓ_norm n) hz (norm_nonneg z) zero_le_one).trans_eq (one_mul r))),
      fun hall ↦ le_of_forall_pos_le_add fun ε hε ↦ ?_⟩
    obtain ⟨n, hn⟩ := Metric.denseRange_iff.mp hd z (ε / 2) (half_pos hε)
    have hdn : ‖d n - z‖ < ε / 2 := by rwa [dist_eq_norm, norm_sub_rev] at hn
    have h1 : ‖z‖ ≤ ‖d n‖ + ‖d n - z‖ := by
      simpa only [norm_sub_rev z (d n)] using norm_le_insert' z (d n)
    have h2 : ℓ n (d n - z) ≤ ‖d n - z‖ := (le_abs_self _).trans (((ℓ n).le_opNorm _).trans
      ((mul_le_mul_of_nonneg_right (hℓ_norm n) (norm_nonneg _)).trans_eq (one_mul _)))
    have h3 : ‖d n‖ = ℓ n z + ℓ n (d n - z) := by
      rw [← map_add, add_sub_cancel]; simpa using (hℓ_val n).symm
    linarith [hall n]
  have hball_meas (x₀ : V) (r : ℝ) : MeasurableSet (g ⁻¹' Metric.closedBall x₀ r) := by
    have heq : g ⁻¹' Metric.closedBall x₀ r =
        ⋂ n : ℕ, (fun t : Icc (0 : ℝ) T ↦ ℓ n (yV t.1)) ⁻¹' Iic (r + ℓ n x₀) := by
      ext t; simp only [mem_preimage, Metric.mem_closedBall, dist_eq_norm, mem_iInter, mem_Iic, g,
        hnorm_iff]
      exact forall_congr' fun n ↦ by rw [map_sub, sub_le_iff_le_add]
    rw [heq]
    exact MeasurableSet.iInter fun n ↦
      (isClosed_Iic.preimage (hweak_cont (ℓ n))).measurableSet
  have hg_meas : Measurable g := by
    refine measurable_of_isOpen fun U hU ↦ ?_
    have hU_eq : U = ⋃ (n : ℕ) (k : ℕ) (_ : Metric.closedBall (d n) (1 / ((k : ℝ) + 1)) ⊆ U),
        Metric.closedBall (d n) (1 / ((k : ℝ) + 1)) := by
      ext x; simp only [mem_iUnion, exists_prop]
      refine ⟨fun hx ↦ ?_, fun ⟨_, _, hsub, hx⟩ ↦ hsub hx⟩
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x hx
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show 0 < ε / 3 by positivity)
      obtain ⟨n, hn⟩ := Metric.denseRange_iff.mp hd x (1 / ((k : ℝ) + 1)) (by positivity)
      refine ⟨n, k, fun y hy ↦ hball ?_, Metric.mem_closedBall.mpr hn.le⟩
      rw [Metric.mem_ball]
      have h1 : dist y (d n) ≤ 1 / ((k : ℝ) + 1) := Metric.mem_closedBall.mp hy
      have h2 : dist (d n) x < 1 / ((k : ℝ) + 1) := by rwa [dist_comm] at hn
      linarith [dist_triangle y (d n) x]
    rw [hU_eq, preimage_iUnion]; refine MeasurableSet.iUnion fun n ↦ ?_
    rw [preimage_iUnion]; refine MeasurableSet.iUnion fun k ↦ ?_
    rw [preimage_iUnion]; exact MeasurableSet.iUnion fun _ ↦ hball_meas (d n) (1 / ((k : ℝ) + 1))
  have hcomp_sm : StronglyMeasurable (fun t : ℝ ↦ g (projIcc 0 T hT.le t)) :=
    (hg_meas.comp continuous_projIcc.measurable).stronglyMeasurable
  refine hcomp_sm.aestronglyMeasurable.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  simp only [g, projIcc_of_mem hT.le (Ioo_subset_Icc_self ht)]

/-- **`L^∞(0, T; V)` membership of a bounded Pettis lift**: under the hypotheses of
`aestronglyMeasurable_lift_of_continuous_comp_eq`, the lift `yV` belongs to `L^∞(0, T; V)`. -/
theorem memLp_top_lift_of_continuous_comp_eq [SeparableSpace V]
    {ι : V →L[ℝ] H} (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ V))
    (hι : Function.Injective ι) {T : ℝ} (hT : 0 < T)
    {yC : C(Icc (0 : ℝ) T, H)} {yV : ℝ → V}
    (hlift : ∀ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T), ι (yV t) = yC ⟨t, ht⟩)
    {M : ℝ} (hM : ∀ t ∈ Icc (0 : ℝ) T, ‖yV t‖ ≤ M) :
    MemLp yV ∞ (volume.restrict (Ioo (0 : ℝ) T)) :=
  memLp_top_of_bound
    (aestronglyMeasurable_lift_of_continuous_comp_eq hrefl hι hT hlift ⟨M, hM⟩) M
    ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ hM t (Ioo_subset_Icc_self ht))

end SubdifferentialAndPettis

end Papers.arxiv_2105_08249

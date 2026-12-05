module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdolreza Tahmasebi Birgani, Mohammad
   Sadegh Asgari, "(p, q)-Frame measures on LCA groups: Perturbations and construction",
   arXiv:2103.14993, https://arxiv.org/abs/2103.14993, DOI:
   https://doi.org/10.1016/j.jmaa.2021.125183. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.ZMod.Defs
public import Papers.arxiv_2103_14993.Defs
public import Papers.arxiv_2103_14993.SupportAndLp
public import Papers.arxiv_2103_14993.PerturbationOperators

import Mathlib.Data.ZMod.Basic
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Perturbation Theorem 4.6 for Frame Measures

This module formalizes Theorem 4.6 (`thm4.6`) from `arXiv:2103.14993` under standard Lean axioms:

* Counterexample (`thm4_6_counterexample`) showing failure when `ρ` is not `σ`-finite (nor locally
  finite on compacts, nor finite), even when `S` is an isometric isomorphism,
  `∀ φ : L^2(ρ), Integrable (⇑φ) ρ`, and `(4.1)` holds with `C = D = M = 0` for both
  `inverseFourierTransform` and `synthesisOpL2`.
* Repaired stability theorem (`thm4_6_repaired`) at full `[SigmaFinite ν] [SigmaFinite ρ]`
  generality (with `μ ≠ 0`), using `synthesisOpL2` on `L^2(ν)` and `inverseFourierTransform ρ` on
  the dense subspace `L^1(ρ) ∩ L^2(ρ)` (`Integrable (⇑φ) ρ`), covering arbitrary
  infinite-dimensional `L^2(μ)` spaces.
* Finite-measure specialization (`thm4_6_repaired_of_isFiniteMeasure`) for
  `[IsFiniteMeasure ν] [IsFiniteMeasure ρ]` derived from `thm4_6_repaired` and
  `synthesisOpL2_coeFn`.

## Source correspondence

* `thm4.6` (`main.tex:605-642`): `thm4_6_counterexample`, `thm4_6_repaired`,
  `thm4_6_repaired_of_isFiniteMeasure`.

## Formalization notes

* In `thm4.6` (`main.tex:605-613`), `σ`-finiteness of `ν` and `ρ`, the `L^1(ρ) ∩ L^2(ρ)` /
  `synthesisOpL2` domain restriction, and non-triviality `μ ≠ 0` are omitted from the theorem
  statement. Without `σ`-finiteness of `ρ`, `thm4_6_counterexample` exhibits a counterexample on
  `ZMod 2` where `S : L^2(ρ) ≃L[ℂ] L^2(ν)` is an isometric isomorphism,
  `∀ φ : L^2(ρ), Integrable (⇑φ) ρ`, and `(4.1)` holds with `C = D = M = 0` for both
  `inverseFourierTransform` and `synthesisOpL2`, yet `ρ` is not a frame measure for `μ`.
* At full `[SigmaFinite ν] [SigmaFinite ρ]` generality, `thm4_6_repaired` pairs `synthesisOpL2` on
  `L^2(ν)` with the continuous extension of `φ ↦ inverseFourierTransform ρ φ` from the dense
  subspace `L^1(ρ) ∩ L^2(ρ)` to `L^2(ρ)` via `ContinuousLinearMap.extend` (see
  `pro4_001_counterexample` in `PerturbationOperators.lean` for why `inverseFourierTransform ν` must
  be replaced by `synthesisOpL2` when `ν` is infinite `σ`-finite).
* `thm4_6_repaired_of_isFiniteMeasure` specializes `thm4_6_repaired` to finite Borel measures
  `[IsFiniteMeasure ν] [IsFiniteMeasure ρ]` via `synthesisOpL2_coeFn` (matching
  `pro4_001_repaired_of_isFiniteMeasure`).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2103_14993

/-! ### Private helpers -/

section PrivateHelpers

private lemma one_lt_ofReal_of_one_lt {r : ℝ} (hr : 1 < r) : (1 : ℝ≥0∞) < ENNReal.ofReal r := by
  rw [← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hr)).2 hr

private lemma fact_one_le_ofReal {r : ℝ} (hr : 1 < r) : Fact (1 ≤ ENNReal.ofReal r) :=
  ⟨(one_lt_ofReal_of_one_lt hr).le⟩

private lemma ofReal_two_eq : ENNReal.ofReal 2 = (2 : ℝ≥0∞) := by norm_num

private lemma norm_equiv_pos_of_nontrivial {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] [Nontrivial F]
    (S : E ≃L[ℂ] F) :
    0 < ‖S.toContinuousLinearMap‖ ∧ 0 < ‖S.symm.toContinuousLinearMap‖ ∧
      1 ≤ ‖S.toContinuousLinearMap‖ * ‖S.symm.toContinuousLinearMap‖ := by
  obtain ⟨y, hy0⟩ := exists_ne (0 : F)
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
  let x : E := S.symm y
  have hx_eq : S x = y := S.apply_symm_apply y
  have hx0 : x ≠ 0 := fun hx ↦ hy0 (by rw [← hx_eq, hx, map_zero])
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hS_bound : ‖y‖ ≤ ‖S.toContinuousLinearMap‖ * ‖x‖ := by
    rw [← hx_eq]; exact S.toContinuousLinearMap.le_opNorm x
  have hS_pos : 0 < ‖S.toContinuousLinearMap‖ := by
    by_contra hle
    have h0 : ‖S.toContinuousLinearMap‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg _)
    rw [h0, zero_mul] at hS_bound
    linarith
  have hSinv_bound : ‖x‖ ≤ ‖S.symm.toContinuousLinearMap‖ * ‖y‖ :=
    S.symm.toContinuousLinearMap.le_opNorm y
  have hSinv_pos : 0 < ‖S.symm.toContinuousLinearMap‖ := by
    by_contra hle
    have h0 : ‖S.symm.toContinuousLinearMap‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg _)
    rw [h0, zero_mul] at hSinv_bound
    linarith
  have hprod : ‖y‖ ≤ (‖S.toContinuousLinearMap‖ * ‖S.symm.toContinuousLinearMap‖) * ‖y‖ := by
    calc ‖y‖ ≤ ‖S.toContinuousLinearMap‖ * ‖x‖ := hS_bound
      _ ≤ ‖S.toContinuousLinearMap‖ * (‖S.symm.toContinuousLinearMap‖ * ‖y‖) :=
        mul_le_mul_of_nonneg_left hSinv_bound hS_pos.le
      _ = (‖S.toContinuousLinearMap‖ * ‖S.symm.toContinuousLinearMap‖) * ‖y‖ := by ring
  refine ⟨hS_pos, hSinv_pos, ?_⟩
  nlinarith

private lemma continuous_charPairing_prod {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [LocallyCompactSpace G] :
    Continuous (fun z : G × PontryaginDual (Multiplicative G) ↦ charPairing z.1 z.2) := by
  have _ : LocallyCompactSpace (Multiplicative G) :=
    (Homeomorph.locallyCompactSpace_iff (multiplicativeHomeomorph G)).2 ‹_›
  have h_eval : Continuous (fun p : (Multiplicative G →ₜ* Circle) × Multiplicative G ↦ p.1 p.2) :=
    continuous_eval
  have h_pair : Continuous (fun z : G × PontryaginDual (Multiplicative G) ↦
      ((z.2 : Multiplicative G →ₜ* Circle), Multiplicative.ofAdd z.1)) := by
    have heq : (fun z : G × PontryaginDual (Multiplicative G) ↦
        ((z.2 : Multiplicative G →ₜ* Circle), Multiplicative.ofAdd z.1)) =
        fun z ↦ (z.2, (multiplicativeHomeomorph G).symm z.1) := by ext z <;> simp
    rw [heq]
    exact continuous_snd.prodMk ((multiplicativeHomeomorph G).symm.continuous.comp continuous_fst)
  have hchar_eq : (fun z : G × PontryaginDual (Multiplicative G) ↦ charPairing z.1 z.2) =
      fun z ↦ ((z.2 : Multiplicative G →ₜ* Circle) (Multiplicative.ofAdd z.1) : ℂ) :=
    funext fun z ↦ charPairing_def z.1 z.2
  rw [hchar_eq]
  exact continuous_subtype_val.comp (h_eval.comp h_pair)

private lemma aestronglyMeasurable_fourierTransform {G : Type*} [AddCommGroup G]
    [TopologicalSpace G] [T2Space G] [SigmaCompactSpace G]
    [TopologicalSpace.MetrizableSpace G] [MeasurableSpace G] [BorelSpace G]
    [MeasurableSpace (PontryaginDual (Multiplicative G))]
    [BorelSpace (PontryaginDual (Multiplicative G))] {μ : Measure G} [IsFiniteMeasure μ]
    (ν : Measure (PontryaginDual (Multiplicative G))) {p : ℝ} (hp : 1 < p)
    {f : G → ℂ} (hf : MemLp f (ENNReal.ofReal p) μ) :
    AEStronglyMeasurable (fourierTransform μ f) ν := by
  have hint : Integrable f μ := integrable_of_memLp_of_one_lt hp hf
  exact (continuous_fourierTransform hint).measurable.aestronglyMeasurable

private lemma memLp_inverseFourierTransform_of_integrable {G : Type*} [AddCommGroup G]
    [TopologicalSpace G] [LocallyCompactSpace G] [SigmaCompactSpace G]
    [TopologicalSpace.MetrizableSpace G] [MeasurableSpace G] [BorelSpace G]
    [MeasurableSpace (PontryaginDual (Multiplicative G))]
    [BorelSpace (PontryaginDual (Multiplicative G))]
    {μ : Measure G} [IsFiniteMeasure μ]
    {ρ : Measure (PontryaginDual (Multiplicative G))} [SigmaFinite ρ]
    {φ : PontryaginDual (Multiplicative G) → ℂ} (hφ : Integrable φ ρ) :
    MemLp (inverseFourierTransform ρ φ) 2 μ := by
  have _ : PolishSpace (PontryaginDual (Multiplicative G)) := polishSpace_pontryaginDual G
  have hF_aesm : AEStronglyMeasurable
      (fun z : G × PontryaginDual (Multiplicative G) ↦ φ z.2 * charPairing z.1 z.2)
      (μ.prod ρ) :=
    (hφ.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).mul
      continuous_charPairing_prod.aestronglyMeasurable
  have hinv_eq : inverseFourierTransform ρ φ = fun x ↦ ∫ γ, φ γ * charPairing x γ ∂ρ :=
    funext fun x ↦ inverseFourierTransform_def ρ φ x
  have hinv_aesm : AEStronglyMeasurable (inverseFourierTransform ρ φ) μ := by
    rw [hinv_eq]; exact hF_aesm.integral_prod_right'
  exact MemLp.of_bound hinv_aesm (∫ γ, ‖φ γ‖ ∂ρ)
    (.of_forall fun x ↦ norm_inverseFourierTransform_le ρ φ x)

private lemma integral_star_inverseFourierTransform_mul {G : Type*} [AddCommGroup G]
    [TopologicalSpace G] [LocallyCompactSpace G] [SigmaCompactSpace G]
    [TopologicalSpace.MetrizableSpace G] [MeasurableSpace G] [BorelSpace G]
    [MeasurableSpace (PontryaginDual (Multiplicative G))]
    [BorelSpace (PontryaginDual (Multiplicative G))]
    {μ : Measure G} [IsFiniteMeasure μ]
    {ν : Measure (PontryaginDual (Multiplicative G))} [SigmaFinite ν]
    {g : PontryaginDual (Multiplicative G) → ℂ} (hg : Integrable g ν)
    {f : G → ℂ} (hf : Integrable f μ) :
    ∫ x, star (inverseFourierTransform ν g x) * f x ∂μ =
      ∫ γ, star (g γ) * fourierTransform μ f γ ∂ν := by
  have _ : PolishSpace (PontryaginDual (Multiplicative G)) := polishSpace_pontryaginDual G
  have hprod_int : Integrable (fun z : G × PontryaginDual (Multiplicative G) ↦
      star (g z.2 * charPairing z.1 z.2) * f z.1) (μ.prod ν) := by
    have hF_aesm : AEStronglyMeasurable
        (fun z : G × PontryaginDual (Multiplicative G) ↦ g z.2 * charPairing z.1 z.2)
        (μ.prod ν) :=
      (hg.aestronglyMeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd).mul continuous_charPairing_prod.aestronglyMeasurable
    refine (hf.norm.mul_prod hg.norm).mono'
      (hF_aesm.star.mul (hf.aestronglyMeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_fst))
      (.of_forall fun z ↦ ?_)
    rw [norm_mul, norm_star, norm_mul, norm_charPairing, mul_one, mul_comm]
  have hlhs : ∫ x, star (inverseFourierTransform ν g x) * f x ∂μ =
      ∫ z : G × PontryaginDual (Multiplicative G),
        star (g z.2 * charPairing z.1 z.2) * f z.1 ∂(μ.prod ν) := by
    rw [integral_prod _ hprod_int]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    have hconj : star (inverseFourierTransform ν g x) =
        ∫ γ, star (g γ * charPairing x γ) ∂ν := by
      rw [inverseFourierTransform_def]
      simp_rw [RCLike.star_def]
      exact _root_.integral_conj.symm
    dsimp only
    rw [hconj, ← integral_mul_const]
  have hrhs : ∫ γ, star (g γ) * fourierTransform μ f γ ∂ν =
      ∫ z : G × PontryaginDual (Multiplicative G),
        star (g z.2 * charPairing z.1 z.2) * f z.1 ∂(μ.prod ν) := by
    rw [integral_prod_symm _ hprod_int]
    refine integral_congr_ae (.of_forall fun γ ↦ ?_)
    dsimp only
    rw [fourierTransform_def, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [star_mul']
    ring
  rw [hlhs, hrhs]

private lemma synthesisOpL2_coeFn_of_integrable {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [LocallyCompactSpace G] [SigmaCompactSpace G]
    [TopologicalSpace.MetrizableSpace G] [MeasurableSpace G] [BorelSpace G]
    [MeasurableSpace (PontryaginDual (Multiplicative G))]
    [BorelSpace (PontryaginDual (Multiplicative G))]
    {μ : Measure G} [IsFiniteMeasure μ]
    {ν : Measure (PontryaginDual (Multiplicative G))} [SigmaFinite ν] {B : ℝ}
    (hBessel : IsPQBesselMeasureWith 2 2 B μ ν) {ψ : Lp ℂ 2 ν} (hψ : Integrable (⇑ψ) ν) :
    ⇑(synthesisOpL2 hBessel ψ) =ᵐ[μ] inverseFourierTransform ν (⇑ψ) := by
  let Tψ : Lp ℂ 2 μ := synthesisOpL2 hBessel ψ
  have hT_int : Integrable (⇑Tψ) μ :=
    integrable_of_memLp_of_one_lt one_lt_two
      (ofReal_two_eq.symm ▸ Lp.memLp Tψ : MemLp (⇑Tψ) (ENNReal.ofReal 2) μ)
  have hinv_mem : MemLp (inverseFourierTransform ν (⇑ψ)) 2 μ :=
    memLp_inverseFourierTransform_of_integrable hψ
  have hinv_int : Integrable (inverseFourierTransform ν (⇑ψ)) μ :=
    integrable_of_memLp_of_one_lt one_lt_two
      (ofReal_two_eq.symm ▸ hinv_mem : MemLp _ (ENNReal.ofReal 2) μ)
  have hzero : (fun x ↦ Tψ x - inverseFourierTransform ν (⇑ψ) x) =ᵐ[μ] 0 := by
    refine (hT_int.sub hinv_int).ae_eq_zero_of_forall_setIntegral_eq_zero fun s hs _ ↦ ?_
    let ind : G → ℂ := s.indicator (fun _ ↦ (1 : ℂ))
    have hind_mem : MemLp ind 2 μ :=
      memLp_indicator_const 2 hs.nullMeasurableSet (1 : ℂ) (Or.inr (measure_ne_top μ s))
    have hind_int : Integrable ind μ :=
      memLp_one_iff_integrable.1
        (memLp_indicator_const 1 hs.nullMeasurableSet (1 : ℂ) (Or.inr (measure_ne_top μ s)))
    let u : Lp ℂ 2 μ := hind_mem.toLp ind
    have hpair : ⟪Tψ, u⟫_ℂ = ⟪ψ, analysisOpL2 hBessel u⟫_ℂ := by
      change ⟪synthesisOpL2 hBessel ψ, u⟫_ℂ = _
      rw [← cor4_4 hBessel, ContinuousLinearMap.adjoint_inner_left]
    have hlhs : ⟪Tψ, u⟫_ℂ = star (∫ x in s, Tψ x ∂μ) := by
      rw [L2.inner_def]
      have hae : (fun x ↦ ⟪Tψ x, u x⟫_ℂ) =ᵐ[μ] s.indicator (fun x ↦ star (Tψ x)) := by
        filter_upwards [hind_mem.coeFn_toLp] with x hx
        rw [RCLike.inner_apply, mul_comm, hx]
        dsimp [ind]
        by_cases hxs : x ∈ s <;> simp [hxs]
      rw [integral_congr_ae hae, integral_indicator hs]
      simp_rw [RCLike.star_def]
      exact _root_.integral_conj
    have hrhs : ⟪ψ, analysisOpL2 hBessel u⟫_ℂ =
        star (∫ x in s, inverseFourierTransform ν (⇑ψ) x ∂μ) := by
      have hae1 : (fun γ ↦ ⟪ψ γ, (analysisOpL2 hBessel u) γ⟫_ℂ) =ᵐ[ν]
          (fun γ ↦ star (ψ γ) * fourierTransform μ ind γ) := by
        filter_upwards [analysisOpL2_coeFn hBessel u] with γ hγ
        rw [RCLike.inner_apply, mul_comm, hγ, fourierTransform_congr_ae hind_mem.coeFn_toLp γ,
          RCLike.star_def]
      rw [L2.inner_def, integral_congr_ae hae1,
        ← integral_star_inverseFourierTransform_mul hψ hind_int]
      have heq_ind : (fun x ↦ star (inverseFourierTransform ν (⇑ψ) x) * ind x) =
          s.indicator (fun x ↦ star (inverseFourierTransform ν (⇑ψ) x)) := by
        ext x; dsimp [ind]; by_cases hxs : x ∈ s <;> simp [hxs]
      rw [heq_ind, integral_indicator hs]
      simp_rw [RCLike.star_def]
      exact _root_.integral_conj
    have hset_eq : ∫ x in s, Tψ x ∂μ = ∫ x in s, inverseFourierTransform ν (⇑ψ) x ∂μ :=
      star_injective (hlhs.symm.trans (hpair.trans hrhs))
    change ∫ x in s, Tψ x - inverseFourierTransform ν (⇑ψ) x ∂μ = 0
    rw [integral_sub hT_int.integrableOn hinv_int.integrableOn, hset_eq, sub_self]
  exact hzero.mono fun x hx ↦ sub_eq_zero.mp hx

private lemma synthesisOpL2_coeFn {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [LocallyCompactSpace G] [SigmaCompactSpace G]
    [TopologicalSpace.MetrizableSpace G] [MeasurableSpace G] [BorelSpace G]
    [MeasurableSpace (PontryaginDual (Multiplicative G))]
    [BorelSpace (PontryaginDual (Multiplicative G))]
    {μ : Measure G} [IsFiniteMeasure μ]
    {ν : Measure (PontryaginDual (Multiplicative G))} [IsFiniteMeasure ν] {B : ℝ}
    (hBessel : IsPQBesselMeasureWith 2 2 B μ ν) (ψ : Lp ℂ 2 ν) :
    ⇑(synthesisOpL2 hBessel ψ) =ᵐ[μ] inverseFourierTransform ν (⇑ψ) :=
  synthesisOpL2_coeFn_of_integrable hBessel
    (integrable_of_memLp_of_one_lt one_lt_two
      (ofReal_two_eq.symm ▸ Lp.memLp ψ : MemLp (⇑ψ) (ENNReal.ofReal 2) ν))

private def l1InterL2Submodule {α : Type*} [MeasurableSpace α] (m : Measure α) :
    Submodule ℂ (Lp ℂ 2 m) where
  carrier := { φ : Lp ℂ 2 m | Integrable (⇑φ) m }
  add_mem' {φ₁ φ₂} h₁ h₂ := (h₁.add h₂).congr (Lp.coeFn_add φ₁ φ₂).symm
  zero_mem' := (integrable_zero α ℂ m).congr (Lp.coeFn_zero ℂ 2 m).symm
  smul_mem' c {φ} h := (h.smul c).congr (Lp.coeFn_smul c φ).symm

private lemma denseRange_subtypeL_l1InterL2 {α : Type*} [MeasurableSpace α] (m : Measure α)
    [SigmaFinite m] :
    DenseRange (l1InterL2Submodule m).subtypeL := by
  rw [Metric.denseRange_iff]
  intro φ r hr
  let E : ℕ → Set α := spanningSets m
  let g : ℕ → α → ℂ := fun n ↦ (E n).indicator (⇑φ)
  have hg_mem : ∀ n : ℕ, MemLp (g n) 2 m := fun n ↦
    (Lp.memLp φ).indicator (measurableSet_spanningSets m n).nullMeasurableSet
  let φn : ℕ → Lp ℂ 2 m := fun n ↦ (hg_mem n).toLp (g n)
  have hφn_int : ∀ n : ℕ, Integrable (⇑(φn n)) m := fun n ↦ by
    have _ : Fact (m (E n) < ⊤) := ⟨measure_spanningSets_lt_top m n⟩
    have hmem_on : MemLp (⇑φ) (ENNReal.ofReal 2) (m.restrict (E n)) := by
      rw [ofReal_two_eq]; exact (Lp.memLp φ).restrict (E n)
    have hon : IntegrableOn (⇑φ) (E n) m := integrable_of_memLp_of_one_lt one_lt_two hmem_on
    exact (hon.integrable_indicator (measurableSet_spanningSets m n)).congr
      ((hg_mem n).coeFn_toLp.symm)
  let F : ℕ → α → ℝ≥0∞ := fun n a ↦ ‖(⇑φ) a - g n a‖ₑ ^ (2 : ℝ)
  have hF_meas : ∀ n : ℕ, AEMeasurable (F n) m := fun n ↦ by
    have hsub : AEStronglyMeasurable (fun a ↦ (⇑φ) a - g n a) m :=
      (Lp.aestronglyMeasurable φ).sub
        ((Lp.aestronglyMeasurable φ).indicator (measurableSet_spanningSets m n))
    exact hsub.eNorm.pow_const 2
  have hF_bound : ∀ n : ℕ, F n ≤ᵐ[m] fun a ↦ ‖(⇑φ) a‖ₑ ^ (2 : ℝ) := fun n ↦
    .of_forall fun a ↦ by
      dsimp [F, g]
      by_cases ha : a ∈ E n
      · simp [ha]
      · simp [ha]
  have hF_fin : ∫⁻ a, ‖(⇑φ) a‖ₑ ^ (2 : ℝ) ∂m ≠ ⊤ := by
    rw [← eLpNorm_ofReal_rpow_eq_lintegral one_lt_two (Lp.aestronglyMeasurable φ), ofReal_two_eq]
    exact (ENNReal.rpow_lt_top_of_nonneg (by positivity) (Lp.eLpNorm_lt_top φ).ne).ne
  have hF_lim : ∀ᵐ a ∂m, Tendsto (fun n ↦ F n a) atTop (𝓝 0) :=
    .of_forall fun a ↦ by
      have ha : a ∈ ⋃ n : ℕ, E n := by rw [iUnion_spanningSets]; exact mem_univ a
      obtain ⟨N, hN⟩ := mem_iUnion.1 ha
      refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨N, fun n hn ↦ ?_⟩)
      have ha_n : a ∈ E n := spanningSets_mono hn hN
      simp [F, g, ha_n]
  have htend_int : Tendsto (fun n ↦ ∫⁻ a, F n a ∂m) atTop (𝓝 0) := by
    have h0 := tendsto_lintegral_of_dominated_convergence' (fun a ↦ ‖(⇑φ) a‖ₑ ^ (2 : ℝ))
      hF_meas hF_bound hF_fin hF_lim
    simpa using h0
  have htend_sq : Tendsto (fun n ↦ ‖φ - φn n‖ ^ 2) atTop (𝓝 0) := by
    have heq : (fun n ↦ ‖φ - φn n‖ ^ 2) = fun n ↦ (∫⁻ a, F n a ∂m).toReal := funext fun n ↦ by
      have hae : (⇑(φ - φn n)) =ᵐ[m] fun a ↦ (⇑φ) a - g n a := by
        filter_upwards [Lp.coeFn_sub φ (φn n), (hg_mem n).coeFn_toLp] with a hsub hto
        rw [hsub, Pi.sub_apply, hto]
      have hsub_aesm : AEStronglyMeasurable (fun a ↦ (⇑φ) a - g n a) m :=
        (Lp.aestronglyMeasurable φ).sub
          ((Lp.aestronglyMeasurable φ).indicator (measurableSet_spanningSets m n))
      rw [Lp.norm_def, ← ENNReal.toReal_pow, eLpNorm_congr_ae hae]
      have h2 : eLpNorm (fun a ↦ (⇑φ) a - g n a) 2 m ^ (2 : ℕ) = ∫⁻ a, F n a ∂m := by
        calc eLpNorm (fun a ↦ (⇑φ) a - g n a) 2 m ^ (2 : ℕ)
            = eLpNorm (fun a ↦ (⇑φ) a - g n a) (ENNReal.ofReal 2) m ^ (2 : ℝ) := by
              rw [ofReal_two_eq, ← ENNReal.rpow_natCast]; norm_num
          _ = ∫⁻ a, F n a ∂m := eLpNorm_ofReal_rpow_eq_lintegral one_lt_two hsub_aesm
      rw [h2]
    rw [heq]
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htend_int
  have htend_norm : Tendsto (fun n ↦ ‖φ - φn n‖) atTop (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp htend_sq
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt
  obtain ⟨n, hn⟩ := ((tendsto_order.1 htend_norm).2 r hr).exists
  exact ⟨⟨φn n, hφn_int n⟩, by simpa [dist_eq_norm, Submodule.coe_subtypeL] using hn⟩

end PrivateHelpers

/-! ### Theorem 4.6: Counterexample without `σ`-finiteness and repaired stability theorem -/

section Theorem46

/-- Counterexample showing Theorem 4.6 (`thm4.6`) fails when `ρ` is not `σ`-finite (nor locally
finite on compacts, nor finite): on `G = ZMod 2` with `μ = δ_0`, `ν = δ_1`, and
`ρ = ∞ • δ_1 + δ_{χ₁}`, `μ` and `ν` are finite, `ν` is a `(1, 1)`-frame measure for `μ`,
every `φ : L^2(ρ)` is integrable (`∀ φ, Integrable (⇑φ) ρ`), and there is an isometric
isomorphism `S : L^2(ρ) ≃L[ℂ] L^2(ν)` (`‖S‖ = ‖S⁻¹‖ = 1`) satisfying `(4.1)` with `C = D = M = 0`
for both `inverseFourierTransform` and `synthesisOpL2`, yet `ρ` is not a frame measure for `μ`
(`eLpNorm (fourierTransform μ 1) 2 ρ = ⊤`). See `pro4_001_counterexample` for the `L^1 ∩ L^2` /
`synthesisOpL2` domain restriction required when `ν` is infinite `σ`-finite. -/
theorem thm4_6_counterexample :
    let _ : TopologicalSpace (ZMod 2) := ⊥
    let _ : DiscreteTopology (ZMod 2) := ⟨rfl⟩
    let _ : BorelSpace (ZMod 2) := inferInstance
    let _ : MeasurableSpace (PontryaginDual (Multiplicative (ZMod 2))) := borel _
    let μ : Measure (ZMod 2) := Measure.dirac (0 : ZMod 2)
    let ν : Measure (PontryaginDual (Multiplicative (ZMod 2))) := Measure.dirac 1
    let χ₁ : PontryaginDual (Multiplicative (ZMod 2)) :=
      { toFun := fun g ↦ if g.toAdd = 0 then 1 else -1
        map_one' := by simp
        map_mul' := fun a b ↦ by
          obtain ⟨x, rfl⟩ := Multiplicative.ofAdd.surjective a
          obtain ⟨y, rfl⟩ := Multiplicative.ofAdd.surjective b
          have hx : x = 0 ∨ x = 1 := by fin_cases x; exacts [Or.inl rfl, Or.inr rfl]
          have hy : y = 0 ∨ y = 1 := by fin_cases y; exacts [Or.inl rfl, Or.inr rfl]
          have h10 : (1 : ZMod 2) ≠ 0 := by decide
          have h11 : (1 + 1 : ZMod 2) = 0 := by decide
          rw [← ofAdd_add, toAdd_ofAdd, toAdd_ofAdd, toAdd_ofAdd]
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp [h10, h11]
        continuous_toFun := continuous_of_discreteTopology }
    let ρ : Measure (PontryaginDual (Multiplicative (ZMod 2))) :=
      (⊤ : ℝ≥0∞) • Measure.dirac 1 + Measure.dirac χ₁
    IsFiniteMeasure μ ∧ IsFiniteMeasure ν ∧
      ¬ SigmaFinite ρ ∧ ¬ IsFiniteMeasureOnCompacts ρ ∧ ¬ IsFiniteMeasure ρ ∧
      IsFrameMeasureWith 1 1 μ ν ∧
      (∀ φ : Lp ℂ 2 ρ, Integrable (⇑φ) ρ) ∧
      (∃ S : Lp ℂ 2 ρ ≃L[ℂ] Lp ℂ 2 ν,
        (∀ φ : Lp ℂ 2 ρ, ‖S φ‖ = ‖φ‖) ∧
        ‖S.toContinuousLinearMap‖ = 1 ∧ ‖S.symm.toContinuousLinearMap‖ = 1 ∧
        max (0 + 0 / (Real.sqrt 1 * ‖S.symm.toContinuousLinearMap‖⁻¹)) (0 : ℝ) < 1 ∧
        (∀ φ : Lp ℂ 2 ρ,
          eLpNorm (fun x ↦ inverseFourierTransform ν (⇑(S φ)) x -
            inverseFourierTransform ρ (⇑φ) x) 2 μ = 0) ∧
        (∀ (hF : IsFrameMeasureWith 1 1 μ ν) (φ : Lp ℂ 2 ρ),
          eLpNorm (fun x ↦
            synthesisOpL2 (isFrameMeasureWith_iff.1 hF).toBessel (S φ) x -
              inverseFourierTransform ρ (⇑φ) x) 2 μ = 0)) ∧
      ¬ IsFrameMeasure μ ρ ∧
      eLpNorm (fourierTransform μ (fun _ : ZMod 2 ↦ (1 : ℂ))) 2 ρ = ⊤ := by
  intro tZ dZ bZ mDual μ ν χ₁ ρ
  have _ : BorelSpace (PontryaginDual (Multiplicative (ZMod 2))) := ⟨rfl⟩
  have _ : MeasurableSingletonClass (PontryaginDual (Multiplicative (ZMod 2))) := inferInstance
  have _ : IsFiniteMeasure μ := inferInstance
  have _ : IsFiniteMeasure ν := inferInstance
  have hχ₁_ne : χ₁ ≠ 1 := by
    intro h
    have h1 := congrArg (fun χ ↦ (χ (Multiplicative.ofAdd (1 : ZMod 2)) : ℂ)) h
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    change ((if (1 : ZMod 2) = 0 then (1 : Circle) else -1 : Circle) : ℂ) = 1 at h1
    simp [h10] at h1
    norm_num at h1
  have hρ_not_fin : ¬ IsFiniteMeasure ρ := by
    intro hfin
    have hlt : ρ univ < ⊤ := measure_lt_top ρ univ
    have huniv : ρ univ = ⊤ := by simp [ρ]
    exact hlt.ne huniv
  have hFrame_ν : IsFrameMeasureWith 1 1 μ ν := by
    rw [isFrameMeasureWith_iff, isPQFrameMeasureWith_iff]
    refine ⟨one_lt_two, one_lt_two, zero_lt_one, le_rfl, fun f hf ↦ ?_⟩
    have hft : ∀ γ : PontryaginDual (Multiplicative (ZMod 2)),
        fourierTransform μ f γ = f 0 := fun γ ↦ by
      rw [fourierTransform_def, integral_dirac _ 0, charPairing_zero, star_one, mul_one]
    have hft_eq : fourierTransform μ f = fun _ ↦ f 0 := funext hft
    have hmem : MemLp (fourierTransform μ f) (ENNReal.ofReal 2) ν := by
      rw [hft_eq]; exact memLp_const (f 0)
    have hnorm_ν : eLpNorm (fourierTransform μ f) (ENNReal.ofReal 2) ν ^ (2 : ℝ) =
        ‖f 0‖ₑ ^ (2 : ℝ) := by
      rw [hft_eq, eLpNorm_const (f 0) (ENNReal.ofReal_pos.mpr zero_lt_two).ne'
        (Measure.dirac_ne_zero (a := (1 : PontryaginDual (Multiplicative (ZMod 2)))))]
      simp
    have hnorm_μ : eLpNorm f (ENNReal.ofReal 2) μ ^ (2 : ℝ) = ‖f 0‖ₑ ^ (2 : ℝ) := by
      rw [eLpNorm_ofReal_rpow_eq_lintegral one_lt_two hf.aestronglyMeasurable,
        lintegral_dirac]
    rw [hnorm_ν, hnorm_μ, ENNReal.ofReal_one, one_mul]
    exact ⟨hmem, le_rfl, le_rfl⟩
  have hρ_one_top : ρ {1} = ⊤ := by simp [ρ]
  have hρ_χ₁_one : ρ {χ₁} = 1 := by simp [ρ, hχ₁_ne.symm]
  have hρ_not_sf : ¬ SigmaFinite ρ := by
    intro hsf
    have h1 : (1 : PontryaginDual (Multiplicative (ZMod 2))) ∈ ⋃ n : ℕ, spanningSets ρ n := by
      rw [iUnion_spanningSets]; exact mem_univ _
    rcases mem_iUnion.1 h1 with ⟨n, hn⟩
    have hlt : ρ {1} < ⊤ :=
      (measure_mono (Set.singleton_subset_iff.2 hn)).trans_lt (measure_spanningSets_lt_top ρ n)
    exact hlt.ne hρ_one_top
  have hρ_not_comp : ¬ IsFiniteMeasureOnCompacts ρ := by
    intro hcomp
    have hK : IsCompact ({(1 : PontryaginDual (Multiplicative (ZMod 2)))} : Set _) :=
      isCompact_singleton
    exact hK.measure_lt_top.ne hρ_one_top
  have h_eval_ρ_one : ∀ {g₁ g₂ : PontryaginDual (Multiplicative (ZMod 2)) → ℂ},
      g₁ =ᵐ[ρ] g₂ → g₁ 1 = g₂ 1 := fun hae ↦ by
    by_contra hne
    have h0 : ρ {1} = 0 :=
      measure_mono_null (Set.singleton_subset_iff.mpr hne) (ae_iff.1 hae)
    rw [hρ_one_top] at h0
    exact ENNReal.top_ne_zero h0
  have h_eval_ρ_χ₁ : ∀ {g₁ g₂ : PontryaginDual (Multiplicative (ZMod 2)) → ℂ},
      g₁ =ᵐ[ρ] g₂ → g₁ χ₁ = g₂ χ₁ := fun hae ↦ by
    by_contra hne
    have h0 : ρ {χ₁} = 0 :=
      measure_mono_null (Set.singleton_subset_iff.mpr hne) (ae_iff.1 hae)
    rw [hρ_χ₁_one] at h0
    exact one_ne_zero h0
  have h_eval_ν_one : ∀ {g₁ g₂ : PontryaginDual (Multiplicative (ZMod 2)) → ℂ},
      g₁ =ᵐ[ν] g₂ → g₁ 1 = g₂ 1 := fun hae ↦ by
    by_contra hne
    have h0 : ν {1} = 0 :=
      measure_mono_null (Set.singleton_subset_iff.mpr hne) (ae_iff.1 hae)
    simp [ν] at h0
  have hφ_one_zero : ∀ φ : Lp ℂ 2 ρ, (⇑φ) 1 = 0 := fun φ ↦ by
    by_contra hne
    have hpos : (0 : ℝ≥0∞) < ‖(⇑φ) 1‖ₑ ^ (2 : ℝ) :=
      ENNReal.rpow_pos (eNorm_pos.mpr hne) eNorm_ne_top
    have he := eLpNorm_ofReal_rpow_eq_lintegral one_lt_two (g := ⇑φ) (m := ρ)
      (Lp.aestronglyMeasurable φ)
    rw [ofReal_two_eq] at he
    have h_eq : eLpNorm (⇑φ) 2 ρ ^ (2 : ℝ) =
        (⊤ : ℝ≥0∞) * ‖(⇑φ) 1‖ₑ ^ (2 : ℝ) + ‖(⇑φ) χ₁‖ₑ ^ (2 : ℝ) := by
      rw [he]
      simp only [ρ, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
    have htop : eLpNorm (⇑φ) 2 ρ ^ (2 : ℝ) = ⊤ := by
      rw [h_eq, ENNReal.top_mul hpos.ne', top_add]
    have hlt : eLpNorm (⇑φ) 2 ρ ^ (2 : ℝ) < ⊤ :=
      ENNReal.rpow_lt_top_of_nonneg (by positivity) (Lp.eLpNorm_lt_top φ).ne
    exact hlt.ne htop
  have hφ_norm : ∀ φ : Lp ℂ 2 ρ, ‖φ‖ = ‖(⇑φ) χ₁‖ := fun φ ↦ by
    have he := eLpNorm_ofReal_rpow_eq_lintegral one_lt_two (g := ⇑φ) (m := ρ)
      (Lp.aestronglyMeasurable φ)
    rw [ofReal_two_eq] at he
    have h_eq : eLpNorm (⇑φ) 2 ρ ^ (2 : ℝ) = ‖(⇑φ) χ₁‖ₑ ^ (2 : ℝ) := by
      rw [he]
      simp only [ρ, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac, smul_eq_mul,
        hφ_one_zero φ, eNorm_zero, ENNReal.zero_rpow_of_pos zero_lt_two, mul_zero, zero_add]
    have h_el : eLpNorm (⇑φ) 2 ρ = ‖(⇑φ) χ₁‖ₑ := by
      have h1 := congrArg (· ^ (1 / (2 : ℝ))) h_eq
      rwa [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_one_div_cancel two_ne_zero,
        ENNReal.rpow_one, ENNReal.rpow_one] at h1
    rw [Lp.norm_def, h_el, toReal_eNorm]
  let e_ν : Lp ℂ 2 ν := (memLp_const (1 : ℂ)).toLp (fun _ ↦ (1 : ℂ))
  have he_ν_one : (⇑e_ν) 1 = 1 :=
    h_eval_ν_one ((memLp_const (1 : ℂ)).coeFn_toLp)
  have he_ν_norm : ‖e_ν‖ = 1 := by
    rw [Lp.norm_def, eLpNorm_congr_ae ((memLp_const (1 : ℂ)).coeFn_toLp),
      eLpNorm_const (1 : ℂ) two_ne_zero
        (Measure.dirac_ne_zero (a := (1 : PontryaginDual (Multiplicative (ZMod 2)))))]
    simp
  let ind_χ₁ : PontryaginDual (Multiplicative (ZMod 2)) → ℂ :=
    Set.indicator {χ₁} (fun _ ↦ (1 : ℂ))
  have hind_mem : MemLp ind_χ₁ 2 ρ := by
    have haesm : AEStronglyMeasurable ind_χ₁ ρ :=
      (measurable_const.indicator (measurableSet_singleton χ₁)).aestronglyMeasurable
    have hlt : eLpNorm ind_χ₁ 2 ρ < ⊤ := by
      rw [← ENNReal.rpow_lt_top_iff_of_pos zero_lt_two, ← ofReal_two_eq,
        eLpNorm_ofReal_rpow_eq_lintegral one_lt_two (by simpa [ofReal_two_eq] using haesm)]
      simp [ρ, ind_χ₁, hχ₁_ne.symm]
    exact memLp_iff.2 hlt
  let e_ρ : Lp ℂ 2 ρ := hind_mem.toLp ind_χ₁
  have he_ρ_χ₁ : (⇑e_ρ) χ₁ = 1 := by
    rw [h_eval_ρ_χ₁ hind_mem.coeFn_toLp]
    simp [ind_χ₁]
  have he_ρ_norm : ‖e_ρ‖ = 1 := by
    rw [hφ_norm e_ρ, he_ρ_χ₁, norm_one]
  let S_lin : Lp ℂ 2 ρ →ₗ[ℂ] Lp ℂ 2 ν :=
    { toFun := fun φ ↦ (⇑φ) χ₁ • e_ν
      map_add' := fun φ₁ φ₂ ↦ by
        rw [h_eval_ρ_χ₁ (Lp.coeFn_add φ₁ φ₂), Pi.add_apply, add_smul]
      map_smul' := fun c φ ↦ by
        rw [h_eval_ρ_χ₁ (Lp.coeFn_smul c φ), Pi.smul_apply, RingHom.id_apply, smul_eq_mul,
          mul_smul] }
  let S_inv : Lp ℂ 2 ν →ₗ[ℂ] Lp ℂ 2 ρ :=
    { toFun := fun ψ ↦ (⇑ψ) 1 • e_ρ
      map_add' := fun ψ₁ ψ₂ ↦ by
        rw [h_eval_ν_one (Lp.coeFn_add ψ₁ ψ₂), Pi.add_apply, add_smul]
      map_smul' := fun c ψ ↦ by
        rw [h_eval_ν_one (Lp.coeFn_smul c ψ), Pi.smul_apply, RingHom.id_apply, smul_eq_mul,
          mul_smul] }
  have hS_iso : ∀ φ : Lp ℂ 2 ρ, ‖S_lin φ‖ = ‖φ‖ := fun φ ↦ by
    change ‖(⇑φ) χ₁ • e_ν‖ = ‖φ‖
    rw [norm_smul, he_ν_norm, mul_one, hφ_norm φ]
  let S_clm : Lp ℂ 2 ρ →L[ℂ] Lp ℂ 2 ν :=
    S_lin.mkContinuous 1 fun φ ↦ by rw [one_mul, hS_iso φ]
  have hS_inv_bound : ∀ ψ : Lp ℂ 2 ν, ‖S_inv ψ‖ ≤ 1 * ‖ψ‖ := fun ψ ↦ by
    change ‖(⇑ψ) 1 • e_ρ‖ ≤ 1 * ‖ψ‖
    rw [one_mul, norm_smul, he_ρ_norm, mul_one, Lp.norm_def]
    have he := eLpNorm_ofReal_rpow_eq_lintegral one_lt_two (g := ⇑ψ) (m := ν)
      (Lp.aestronglyMeasurable ψ)
    rw [ofReal_two_eq] at he
    have h_eq : eLpNorm (⇑ψ) 2 ν = ‖(⇑ψ) 1‖ₑ := by
      have h2 : eLpNorm (⇑ψ) 2 ν ^ (2 : ℝ) = ‖(⇑ψ) 1‖ₑ ^ (2 : ℝ) := by
        rw [he]; simp [ν]
      have h1 := congrArg (· ^ (1 / (2 : ℝ))) h2
      rwa [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_one_div_cancel two_ne_zero,
        ENNReal.rpow_one, ENNReal.rpow_one] at h1
    rw [h_eq, toReal_eNorm]
  let S_inv_clm : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ρ := S_inv.mkContinuous 1 hS_inv_bound
  have h_ae_ρ_iff : ∀ {g₁ g₂ : PontryaginDual (Multiplicative (ZMod 2)) → ℂ},
      g₁ 1 = g₂ 1 → g₁ χ₁ = g₂ χ₁ → g₁ =ᵐ[ρ] g₂ := fun {g₁ g₂} h1 h2 ↦ by
    rw [EventuallyEq, ae_iff]
    change ρ {γ | g₁ γ ≠ g₂ γ} = 0
    have h1_not : (1 : PontryaginDual (Multiplicative (ZMod 2))) ∉ {γ | g₁ γ ≠ g₂ γ} :=
      fun hc ↦ hc h1
    have hχ₁_not : χ₁ ∉ {γ | g₁ γ ≠ g₂ γ} := fun hc ↦ hc h2
    simp [ρ, h1_not, hχ₁_not]
  have hφ_int : ∀ φ : Lp ℂ 2 ρ, Integrable (⇑φ) ρ := fun φ ↦ by
    have hae : (⇑φ) =ᵐ[ρ] Set.indicator {χ₁} (⇑φ) := by
      refine h_ae_ρ_iff ?_ ?_
      · rw [hφ_one_zero φ, Set.indicator_of_notMem (by simp [hχ₁_ne.symm])]
      · exact (Set.indicator_of_mem (Set.mem_singleton χ₁) (⇑φ)).symm
    have hon : IntegrableOn (⇑φ) {χ₁} ρ :=
      (integrableOn_singleton_iff).2 (Or.inr (by rw [hρ_χ₁_one]; exact ENNReal.one_lt_top))
    exact (hon.integrable_indicator (measurableSet_singleton χ₁)).congr hae.symm
  have hleft : ∀ φ : Lp ℂ 2 ρ, S_inv_clm (S_clm φ) = φ := fun φ ↦ by
    refine Lp.ext (h_ae_ρ_iff ?_ ?_)
    · have h0 : (⇑(S_inv_clm (S_clm φ))) 1 = 0 := hφ_one_zero (S_inv_clm (S_clm φ))
      rw [h0, hφ_one_zero φ]
    · have he1 : (⇑(S_clm φ)) 1 = (⇑φ) χ₁ := by
        have hcoe : (⇑(S_clm φ)) 1 = ((⇑φ) χ₁) * (⇑e_ν) 1 := by
          simpa [S_clm, S_lin] using h_eval_ν_one (Lp.coeFn_smul ((⇑φ) χ₁) e_ν)
        rw [hcoe, he_ν_one, mul_one]
      have hcoe2 : (⇑(S_inv_clm (S_clm φ))) χ₁ = (⇑(S_clm φ)) 1 * (⇑e_ρ) χ₁ := by
        simpa [S_inv_clm, S_inv] using h_eval_ρ_χ₁ (Lp.coeFn_smul ((⇑(S_clm φ)) 1) e_ρ)
      rw [hcoe2, he1, he_ρ_χ₁, mul_one]
  have hright : ∀ ψ : Lp ℂ 2 ν, S_clm (S_inv_clm ψ) = ψ := fun ψ ↦ by
    refine Lp.ext ?_
    rw [EventuallyEq, ae_iff]
    change ν {γ | (⇑(S_clm (S_inv_clm ψ))) γ ≠ (⇑ψ) γ} = 0
    have h1_eq : (⇑(S_clm (S_inv_clm ψ))) 1 = (⇑ψ) 1 := by
      have hcoe1 : (⇑(S_clm (S_inv_clm ψ))) 1 = (⇑(S_inv_clm ψ)) χ₁ * (⇑e_ν) 1 := by
        simpa [S_clm, S_lin] using h_eval_ν_one (Lp.coeFn_smul ((⇑(S_inv_clm ψ)) χ₁) e_ν)
      have hcoe2 : (⇑(S_inv_clm ψ)) χ₁ = (⇑ψ) 1 * (⇑e_ρ) χ₁ := by
        simpa [S_inv_clm, S_inv] using h_eval_ρ_χ₁ (Lp.coeFn_smul ((⇑ψ) 1) e_ρ)
      rw [hcoe1, hcoe2, he_ν_one, he_ρ_χ₁, mul_one, mul_one]
    have h1_not : (1 : PontryaginDual (Multiplicative (ZMod 2))) ∉
        {γ | (⇑(S_clm (S_inv_clm ψ))) γ ≠ (⇑ψ) γ} := fun hc ↦ hc h1_eq
    simp [ν, h1_not]
  let S : Lp ℂ 2 ρ ≃L[ℂ] Lp ℂ 2 ν :=
    { toLinearMap := S_lin
      invFun := S_inv_clm
      left_inv := hleft
      right_inv := hright
      continuous_toFun := S_clm.continuous
      continuous_invFun := S_inv_clm.continuous }
  have hS_norm_eq : ∀ φ : Lp ℂ 2 ρ, ‖S φ‖ = ‖φ‖ := hS_iso
  have hS_opNorm : ‖S.toContinuousLinearMap‖ = 1 := by
    refine le_antisymm ?_ ?_
    · exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun φ ↦ by
        rw [one_mul]; exact (hS_norm_eq φ).le
    · have h1 : ‖S e_ρ‖ ≤ ‖S.toContinuousLinearMap‖ * ‖e_ρ‖ :=
        S.toContinuousLinearMap.le_opNorm e_ρ
      rw [hS_norm_eq e_ρ, he_ρ_norm, mul_one] at h1
      exact h1
  have hSinv_opNorm : ‖S.symm.toContinuousLinearMap‖ = 1 := by
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ψ ↦ ?_
      change ‖S.symm ψ‖ ≤ 1 * ‖ψ‖
      rw [one_mul, ← hS_norm_eq (S.symm ψ), S.apply_symm_apply ψ]
    · have h1 : ‖S.symm e_ν‖ ≤ ‖S.symm.toContinuousLinearMap‖ * ‖e_ν‖ :=
        S.symm.toContinuousLinearMap.le_opNorm e_ν
      have hnorm_symm : ‖S.symm e_ν‖ = 1 := by
        rw [← hS_norm_eq (S.symm e_ν)]
        rw [S.apply_symm_apply e_ν, he_ν_norm]
      rw [hnorm_symm, he_ν_norm, mul_one] at h1
      exact h1
  have hpert_zero : ∀ φ : Lp ℂ 2 ρ,
      eLpNorm (fun x ↦ inverseFourierTransform ν (⇑(S φ)) x -
        inverseFourierTransform ρ (⇑φ) x) 2 μ = 0 := fun φ ↦ by
    have hinv_ν : inverseFourierTransform ν (⇑(S φ)) 0 = (⇑φ) χ₁ := by
      rw [inverseFourierTransform_def, integral_dirac _ 1, charPairing_zero, mul_one]
      have hcoe : (⇑(S φ)) 1 = (⇑φ) χ₁ * (⇑e_ν) 1 := by
        have hSφ : S φ = (⇑φ) χ₁ • e_ν := rfl
        rw [hSφ]
        simpa using h_eval_ν_one (Lp.coeFn_smul ((⇑φ) χ₁) e_ν)
      rw [hcoe, he_ν_one, mul_one]
    have hinv_ρ : inverseFourierTransform ρ (⇑φ) 0 = (⇑φ) χ₁ := by
      rw [inverseFourierTransform_def]
      have hae0 : (fun γ ↦ (⇑φ) γ * charPairing (0 : ZMod 2) γ) =ᵐ[(⊤ : ℝ≥0∞) • Measure.dirac 1]
          0 := by
        rw [EventuallyEq, ae_iff]
        simp only [Pi.zero_apply]
        have hsub : {γ : PontryaginDual (Multiplicative (ZMod 2)) |
            ¬(⇑φ) γ * charPairing (0 : ZMod 2) γ = 0} ⊆ ({1}ᶜ : Set _) := by
          intro γ hγ h1
          rw [Set.mem_singleton_iff] at h1
          subst h1
          exact hγ (by simp [hφ_one_zero φ])
        refine measure_mono_null hsub ?_
        simp
      have hint1 : Integrable (fun γ ↦ (⇑φ) γ * charPairing (0 : ZMod 2) γ)
          ((⊤ : ℝ≥0∞) • Measure.dirac 1) :=
        (integrable_zero _ _ _).congr hae0.symm
      have hint2 : Integrable (fun γ ↦ (⇑φ) γ * charPairing (0 : ZMod 2) γ)
          (Measure.dirac χ₁) := integrable_dirac (by simp)
      have hint_top : ∫ γ, (⇑φ) γ * charPairing (0 : ZMod 2) γ ∂
          ((⊤ : ℝ≥0∞) • Measure.dirac 1) = 0 := integral_eq_zero_of_ae hae0
      have hadd := integral_add_measure hint1 hint2
      change ∫ γ, (⇑φ) γ * charPairing (0 : ZMod 2) γ ∂ρ = _ at hadd
      rw [hadd, hint_top, zero_add, integral_dirac _ χ₁, charPairing_zero, mul_one]
    have hae_zero : (fun x ↦ inverseFourierTransform ν (⇑(S φ)) x -
        inverseFourierTransform ρ (⇑φ) x) =ᵐ[μ] 0 := by
      rw [EventuallyEq, ae_iff]
      simp only [Pi.zero_apply]
      have hsub : {x : ZMod 2 | ¬inverseFourierTransform ν (⇑(S φ)) x -
            inverseFourierTransform ρ (⇑φ) x = 0} ⊆ ({0}ᶜ : Set (ZMod 2)) := by
        intro x hx h0
        rw [Set.mem_singleton_iff] at h0
        subst h0
        exact hx (by rw [hinv_ν, hinv_ρ, sub_self])
      refine measure_mono_null hsub ?_
      simp [μ]
    rw [eLpNorm_congr_ae hae_zero]
    simp
  have hpert_syn : ∀ (hF : IsFrameMeasureWith 1 1 μ ν) (φ : Lp ℂ 2 ρ),
      eLpNorm (fun x ↦
        synthesisOpL2 (isFrameMeasureWith_iff.1 hF).toBessel (S φ) x -
          inverseFourierTransform ρ (⇑φ) x) 2 μ = 0 := fun hF φ ↦ by
    have hae : (fun x ↦
        synthesisOpL2 (isFrameMeasureWith_iff.1 hF).toBessel (S φ) x -
          inverseFourierTransform ρ (⇑φ) x) =ᵐ[μ]
        (fun x ↦ inverseFourierTransform ν (⇑(S φ)) x -
          inverseFourierTransform ρ (⇑φ) x) := by
      filter_upwards [synthesisOpL2_coeFn (isFrameMeasureWith_iff.1 hF).toBessel (S φ)] with x hx
      rw [hx]
    rw [eLpNorm_congr_ae hae, hpert_zero φ]
  have htop_one : eLpNorm (fourierTransform μ (fun _ : ZMod 2 ↦ (1 : ℂ))) 2 ρ = ⊤ := by
    have hft : fourierTransform μ (fun _ : ZMod 2 ↦ (1 : ℂ)) = fun _ ↦ (1 : ℂ) := by
      ext γ
      rw [fourierTransform_def, integral_dirac _ 0, charPairing_zero, star_one, mul_one]
    rw [hft, ← ofReal_two_eq, ← ENNReal.rpow_eq_top_iff_of_pos zero_lt_two,
      eLpNorm_ofReal_rpow_eq_lintegral one_lt_two aestronglyMeasurable_const]
    simp [ρ]
  have hnot_frame : ¬ IsFrameMeasure μ ρ := by
    intro hF
    rw [isFrameMeasure_iff, isPQFrameMeasure_iff] at hF
    rcases hF with ⟨A, B, hAB⟩
    have hmem_one : MemLp (fun _ : ZMod 2 ↦ (1 : ℂ)) (ENNReal.ofReal 2) μ := memLp_const 1
    have hmem_ft := ((isPQFrameMeasureWith_iff.1 hAB).2.2.2.2 _ hmem_one).1
    have hlt := hmem_ft.eLpNorm_lt_top
    rw [ofReal_two_eq, htop_one] at hlt
    exact lt_irrefl ⊤ hlt
  refine ⟨inferInstance, inferInstance, hρ_not_sf, hρ_not_comp, hρ_not_fin, hFrame_ν, hφ_int,
    ?_, hnot_frame, htop_one⟩
  refine ⟨S, hS_norm_eq, hS_opNorm, hSinv_opNorm, ?_, hpert_zero, hpert_syn⟩
  norm_num [hSinv_opNorm]

private lemma thm4_6_nontrivial_dual {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [MeasurableSpace G] [MeasurableSpace (PontryaginDual (Multiplicative G))]
    {μ : Measure G} [IsFiniteMeasure μ] (hμ : μ ≠ 0)
    {ν : Measure (PontryaginDual (Multiplicative G))}
    {A B : ℝ} (hFrame : IsFrameMeasureWith A B μ ν) :
    Nontrivial (Lp ℂ 2 ν) := by
  have _ : Fact (1 ≤ ENNReal.ofReal 2) := fact_one_le_ofReal one_lt_two
  rcases isPQFrameMeasureWith_iff.1 (isFrameMeasureWith_iff.1 hFrame) with
    ⟨_, _, hA_pos, _, hFrame_spec⟩
  have hf1 : MemLp (fun _ : G ↦ (1 : ℂ)) (ENNReal.ofReal 2) μ := memLp_const 1
  obtain ⟨hft_mem, hft_low, _⟩ := hFrame_spec (fun _ ↦ (1 : ℂ)) hf1
  have hft_ne0 : eLpNorm (fourierTransform μ (fun _ : G ↦ (1 : ℂ))) (ENNReal.ofReal 2) ν ≠ 0 := by
    intro h0
    have hpow0 : eLpNorm (fourierTransform μ (fun _ : G ↦ (1 : ℂ))) (ENNReal.ofReal 2) ν ^
        (2 : ℝ) = 0 := by rw [h0, ENNReal.zero_rpow_of_pos zero_lt_two]
    rw [hpow0, nonpos_iff_eq_zero, mul_eq_zero] at hft_low
    rcases hft_low with hA0 | hf0
    · exact (ENNReal.ofReal_pos.mpr hA_pos).ne' hA0
    · rw [ENNReal.rpow_eq_zero_iff] at hf0
      rcases hf0 with ⟨hf0', _⟩ | ⟨_, hneg⟩
      · rw [eLpNorm_const (1 : ℂ) (ENNReal.ofReal_pos.mpr zero_lt_two).ne' hμ] at hf0'
        simp only [eNorm_one, one_mul, ENNReal.rpow_eq_zero_iff, one_div, inv_pos] at hf0'
        rcases hf0' with ⟨hμ0, _⟩ | ⟨_, hneg2⟩
        · exact hμ (Measure.measure_univ_eq_zero.mp hμ0)
        · have h2p : 0 < (ENNReal.ofReal 2).toReal := by norm_num
          exact absurd hneg2 (not_lt_of_gt (inv_pos.mpr h2p))
      · linarith
  let uν : Lp ℂ 2 ν := lpEquivOfEq ν ofReal_two_eq (hft_mem.toLp (fourierTransform μ (fun _ ↦ 1)))
  refine ⟨⟨uν, 0, fun hu ↦ hft_ne0 ?_⟩⟩
  have h0 : eLpNorm (⇑uν) 2 ν = 0 := by
    rw [hu]; exact (eLpNorm_congr_ae (Lp.coeFn_zero ℂ 2 ν)).trans (by simp)
  have hae : ⇑uν =ᵐ[ν] fourierTransform μ (fun _ : G ↦ (1 : ℂ)) :=
    (lpEquivOfEq_coeFn ν ofReal_two_eq _).trans (MemLp.coeFn_toLp hft_mem)
  rw [ofReal_two_eq, ← eLpNorm_congr_ae hae]
  exact h0

private lemma thm4_6_dense_extension_op {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [LocallyCompactSpace G] [SigmaCompactSpace G]
    [TopologicalSpace.MetrizableSpace G] [MeasurableSpace G] [BorelSpace G]
    [MeasurableSpace (PontryaginDual (Multiplicative G))]
    [BorelSpace (PontryaginDual (Multiplicative G))]
    {μ : Measure G} [IsFiniteMeasure μ]
    {ν ρ : Measure (PontryaginDual (Multiplicative G))} [SigmaFinite ν] [SigmaFinite ρ]
    {B C D M : ℝ} (hC0 : 0 ≤ C) (hD_lt : D < 1)
    (hBessel : IsPQBesselMeasureWith 2 2 B μ ν) (S : Lp ℂ 2 ρ ≃L[ℂ] Lp ℂ 2 ν)
    (hpert : ∀ φ : Lp ℂ 2 ρ, Integrable (⇑φ) ρ →
      (eLpNorm (fun x ↦ synthesisOpL2 hBessel (S φ) x -
        inverseFourierTransform ρ (⇑φ) x) 2 μ).toReal ≤
        C * ‖synthesisOpL2 hBessel (S φ)‖ +
          D * (eLpNorm (inverseFourierTransform ρ (⇑φ)) 2 μ).toReal + M * ‖φ‖) :
    ∃ Tρ : Lp ℂ 2 ρ →L[ℂ] Lp ℂ 2 μ,
      (∀ (φ : Lp ℂ 2 ρ), Integrable (⇑φ) ρ →
        ⇑(Tρ φ) =ᵐ[μ] inverseFourierTransform ρ (⇑φ)) ∧
      (∀ φ : Lp ℂ 2 ρ,
        ‖synthesisOpL2 hBessel (S φ) - Tρ φ‖ ≤
          C * ‖synthesisOpL2 hBessel (S φ)‖ + D * ‖Tρ φ‖ + M * ‖φ‖) := by
  have hB_pos : 0 < B := (isPQBesselMeasureWith_iff.1 hBessel).2.2.1
  let D₀ := l1InterL2Submodule ρ
  let Tν := synthesisOpL2 hBessel
  let Tρ₀_lin : ↥D₀ →ₗ[ℂ] Lp ℂ 2 μ :=
    { toFun := fun φ ↦
        (memLp_inverseFourierTransform_of_integrable (μ := μ) φ.2).toLp
          (inverseFourierTransform ρ (⇑φ.1))
      map_add' := fun φ₁ φ₂ ↦ by
        refine Lp.ext ((MemLp.coeFn_toLp _).trans ?_)
        filter_upwards [Lp.coeFn_add
            ((memLp_inverseFourierTransform_of_integrable (μ := μ) φ₁.2).toLp _)
            ((memLp_inverseFourierTransform_of_integrable (μ := μ) φ₂.2).toLp _),
          MemLp.coeFn_toLp (memLp_inverseFourierTransform_of_integrable (μ := μ) φ₁.2),
          MemLp.coeFn_toLp (memLp_inverseFourierTransform_of_integrable (μ := μ) φ₂.2)] with
          x hadd h1 h2
        rw [hadd, Pi.add_apply, h1, h2, Submodule.coe_add,
          inverseFourierTransform_congr_ae (Lp.coeFn_add φ₁.1 φ₂.1) x]
        exact inverseFourierTransform_add φ₁.2 φ₂.2 x
      map_smul' := fun c φ ↦ by
        refine Lp.ext ((MemLp.coeFn_toLp _).trans ?_)
        filter_upwards [Lp.coeFn_smul c
            ((memLp_inverseFourierTransform_of_integrable (μ := μ) φ.2).toLp _),
          MemLp.coeFn_toLp (memLp_inverseFourierTransform_of_integrable (μ := μ) φ.2)] with
          x hsmul h1
        rw [RingHom.id_apply, hsmul, Pi.smul_apply, smul_eq_mul, h1, Submodule.coe_smul,
          inverseFourierTransform_congr_ae (Lp.coeFn_smul c φ.1) x]
        exact inverseFourierTransform_smul ρ c (⇑φ.1) x }
  let M₀ : ℝ := ((1 + C) * Real.sqrt B * ‖S.toContinuousLinearMap‖ + M) / (1 - D)
  have h1mD_pos : 0 < 1 - D := by linarith
  have hTρ₀_bdd : ∀ φ : ↥D₀, ‖Tρ₀_lin φ‖ ≤ M₀ * ‖φ‖ := fun φ ↦ by
    let hmem := memLp_inverseFourierTransform_of_integrable (μ := μ) φ.2
    have hnorm_Tρ₀ : ‖Tρ₀_lin φ‖ = (eLpNorm (inverseFourierTransform ρ (⇑φ.1)) 2 μ).toReal := by
      change ‖hmem.toLp (inverseFourierTransform ρ (⇑φ.1))‖ = _
      rw [Lp.norm_def, eLpNorm_congr_ae hmem.coeFn_toLp]
    have hnorm_diff : ‖Tν (S φ.1) - Tρ₀_lin φ‖ =
        (eLpNorm (fun x ↦ Tν (S φ.1) x - inverseFourierTransform ρ (⇑φ.1) x) 2 μ).toReal := by
      change ‖Tν (S φ.1) - hmem.toLp (inverseFourierTransform ρ (⇑φ.1))‖ = _
      rw [Lp.norm_def]
      congr 1
      refine eLpNorm_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (Tν (S φ.1)) (hmem.toLp _), hmem.coeFn_toLp] with x hsub hcoe
      rw [hsub, Pi.sub_apply, hcoe]
    have hpert_φ : ‖Tν (S φ.1) - Tρ₀_lin φ‖ ≤
        C * ‖Tν (S φ.1)‖ + D * ‖Tρ₀_lin φ‖ + M * ‖φ‖ := by
      rw [hnorm_diff, hnorm_Tρ₀]
      exact hpert φ.1 φ.2
    have htri : ‖Tρ₀_lin φ‖ ≤ ‖Tν (S φ.1) - Tρ₀_lin φ‖ + ‖Tν (S φ.1)‖ := by
      calc ‖Tρ₀_lin φ‖ = ‖Tν (S φ.1) - (Tν (S φ.1) - Tρ₀_lin φ)‖ := by congr 1; abel
        _ ≤ ‖Tν (S φ.1)‖ + ‖Tν (S φ.1) - Tρ₀_lin φ‖ := norm_sub_le _ _
        _ = ‖Tν (S φ.1) - Tρ₀_lin φ‖ + ‖Tν (S φ.1)‖ := add_comm _ _
    have hTνS : ‖Tν (S φ.1)‖ ≤ Real.sqrt B * ‖S.toContinuousLinearMap‖ * ‖φ‖ := by
      calc ‖Tν (S φ.1)‖ ≤ ‖Tν‖ * ‖S φ.1‖ := Tν.le_opNorm (S φ.1)
        _ ≤ Real.sqrt B * ‖S φ.1‖ :=
            mul_le_mul_of_nonneg_right (norm_synthesisOpL2_le hBessel) (norm_nonneg _)
        _ ≤ Real.sqrt B * (‖S.toContinuousLinearMap‖ * ‖φ.1‖) :=
            mul_le_mul_of_nonneg_left (S.toContinuousLinearMap.le_opNorm φ.1)
              (Real.sqrt_nonneg B)
        _ = Real.sqrt B * ‖S.toContinuousLinearMap‖ * ‖φ‖ := by
            change _ = Real.sqrt B * ‖S.toContinuousLinearMap‖ * ‖φ.1‖; ring
    have h1 : (1 - D) * ‖Tρ₀_lin φ‖ ≤
        ((1 + C) * Real.sqrt B * ‖S.toContinuousLinearMap‖ + M) * ‖φ‖ := by
      have h1C_nn : 0 ≤ 1 + C := by linarith
      nlinarith
    rw [div_mul_eq_mul_div, le_div_iff₀ h1mD_pos]
    linarith
  let Tρ₀ : ↥D₀ →L[ℂ] Lp ℂ 2 μ := Tρ₀_lin.mkContinuous M₀ hTρ₀_bdd
  let Tρ : Lp ℂ 2 ρ →L[ℂ] Lp ℂ 2 μ := Tρ₀.extend D₀.subtypeL
  have h_ui : IsUniformInducing ⇑D₀.subtypeL := by
    rw [Submodule.coe_subtypeL]
    exact isometry_subtype_coe.isUniformInducing
  have hTρ_eq : ∀ (φ : Lp ℂ 2 ρ) (hφ : Integrable (⇑φ) ρ),
      ⇑(Tρ φ) =ᵐ[μ] inverseFourierTransform ρ (⇑φ) := fun φ hφ ↦ by
    have hext : Tρ (D₀.subtypeL ⟨φ, hφ⟩) = Tρ₀ ⟨φ, hφ⟩ :=
      Tρ₀.extend_eq (denseRange_subtypeL_l1InterL2 ρ) h_ui ⟨φ, hφ⟩
    change Tρ φ = Tρ₀ ⟨φ, hφ⟩ at hext
    rw [hext]
    exact MemLp.coeFn_toLp (memLp_inverseFourierTransform_of_integrable (μ := μ) hφ)
  have hpert_op : ∀ φ : Lp ℂ 2 ρ,
      ‖Tν (S φ) - Tρ φ‖ ≤ C * ‖Tν (S φ)‖ + D * ‖Tρ φ‖ + M * ‖φ‖ := fun φ ↦ by
    refine (denseRange_subtypeL_l1InterL2 ρ).induction_on φ ?_ fun ψ ↦ ?_
    · refine isClosed_le ?_ ?_
      · exact ((Tν.continuous.comp S.continuous).sub Tρ.continuous).norm
      · exact ((continuous_const.mul (Tν.continuous.comp S.continuous).norm).add
          (continuous_const.mul Tρ.continuous.norm)).add (continuous_const.mul continuous_norm)
    · have hcoe : D₀.subtypeL ψ = ψ.1 := rfl
      rw [hcoe]
      have hnorm_diff : ‖Tν (S ψ.1) - Tρ ψ.1‖ =
          (eLpNorm (fun x ↦ Tν (S ψ.1) x - inverseFourierTransform ρ (⇑ψ.1) x) 2 μ).toReal := by
        rw [Lp.norm_def]
        congr 1
        refine eLpNorm_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (Tν (S ψ.1)) (Tρ ψ.1), hTρ_eq ψ.1 ψ.2] with x hsub hcoe'
        rw [hsub, Pi.sub_apply, hcoe']
      have hnorm_Tρ : ‖Tρ ψ.1‖ = (eLpNorm (inverseFourierTransform ρ (⇑ψ.1)) 2 μ).toReal := by
        rw [Lp.norm_def]
        congr 1
        exact eLpNorm_congr_ae (hTρ_eq ψ.1 ψ.2)
      rw [hnorm_diff, hnorm_Tρ]
      exact hpert ψ.1 ψ.2
  exact ⟨Tρ, hTρ_eq, hpert_op⟩

private lemma thm4_6_upper_bound {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [MeasurableSpace G] [BorelSpace G]
    [MeasurableSpace (PontryaginDual (Multiplicative G))]
    {μ : Measure G} [IsFiniteMeasure μ]
    {ν ρ : Measure (PontryaginDual (Multiplicative G))} [SigmaFinite ν]
    {B C D M : ℝ} (hC0 : 0 ≤ C) (hD_lt : D < 1)
    (hBessel : IsPQBesselMeasureWith 2 2 B μ ν) (S : Lp ℂ 2 ρ ≃L[ℂ] Lp ℂ 2 ν)
    (Tρ : Lp ℂ 2 ρ →L[ℂ] Lp ℂ 2 μ)
    (hpert_op : ∀ φ : Lp ℂ 2 ρ, ‖synthesisOpL2 hBessel (S φ) - Tρ φ‖ ≤
      C * ‖synthesisOpL2 hBessel (S φ)‖ + D * ‖Tρ φ‖ + M * ‖φ‖)
    {B' : ℝ} (hsqrtB' : Real.sqrt B' =
      ((1 + C) * Real.sqrt B * ‖S.toContinuousLinearMap‖ + M) / (1 - D)) :
    ∀ f : Lp ℂ 2 μ, ‖Tρ.adjoint f‖ ≤ Real.sqrt B' * ‖f‖ := by
  let Tν := synthesisOpL2 hBessel
  have h1mD_pos : 0 < 1 - D := by linarith
  have hTρ_bound : ∀ φ : Lp ℂ 2 ρ, ‖Tρ φ‖ ≤ Real.sqrt B' * ‖φ‖ := fun φ ↦ by
    have htri : ‖Tρ φ‖ ≤ ‖Tν (S φ) - Tρ φ‖ + ‖Tν (S φ)‖ := by
      calc ‖Tρ φ‖ = ‖Tν (S φ) - (Tν (S φ) - Tρ φ)‖ := by congr 1; abel
        _ ≤ ‖Tν (S φ)‖ + ‖Tν (S φ) - Tρ φ‖ := norm_sub_le _ _
        _ = ‖Tν (S φ) - Tρ φ‖ + ‖Tν (S φ)‖ := add_comm _ _
    have h1 : ‖Tρ φ‖ ≤ (1 + C) * ‖Tν (S φ)‖ + D * ‖Tρ φ‖ + M * ‖φ‖ := by
      linarith [htri, hpert_op φ]
    have hTνS : ‖Tν (S φ)‖ ≤ Real.sqrt B * ‖S.toContinuousLinearMap‖ * ‖φ‖ := by
      calc ‖Tν (S φ)‖ ≤ ‖Tν‖ * ‖S φ‖ := Tν.le_opNorm (S φ)
        _ ≤ Real.sqrt B * ‖S φ‖ := mul_le_mul_of_nonneg_right (norm_synthesisOpL2_le hBessel)
            (norm_nonneg _)
        _ ≤ Real.sqrt B * (‖S.toContinuousLinearMap‖ * ‖φ‖) :=
            mul_le_mul_of_nonneg_left (S.toContinuousLinearMap.le_opNorm φ) (Real.sqrt_nonneg B)
        _ = Real.sqrt B * ‖S.toContinuousLinearMap‖ * ‖φ‖ := by ring
    have h2 : (1 - D) * ‖Tρ φ‖ ≤
        ((1 + C) * Real.sqrt B * ‖S.toContinuousLinearMap‖ + M) * ‖φ‖ := by
      have h1C_nn : 0 ≤ 1 + C := by linarith
      nlinarith
    rw [hsqrtB', div_mul_eq_mul_div, le_div_iff₀ h1mD_pos]
    linarith
  intro f
  by_cases hf0 : Tρ.adjoint f = 0
  · rw [hf0, norm_zero]
    exact mul_nonneg (Real.sqrt_nonneg B') (norm_nonneg f)
  · have hpos : 0 < ‖Tρ.adjoint f‖ := norm_pos_iff.mpr hf0
    have hsq : ‖Tρ.adjoint f‖ ^ 2 ≤ (Real.sqrt B' * ‖f‖) * ‖Tρ.adjoint f‖ := by
      calc ‖Tρ.adjoint f‖ ^ 2 = Complex.re ⟪Tρ.adjoint f, Tρ.adjoint f⟫_ℂ := by
            rw [← RCLike.re_to_complex, inner_self_eq_norm_sq]
        _ = Complex.re ⟪f, Tρ (Tρ.adjoint f)⟫_ℂ := by
            rw [ContinuousLinearMap.adjoint_inner_left]
        _ ≤ ‖⟪f, Tρ (Tρ.adjoint f)⟫_ℂ‖ := Complex.re_le_norm _
        _ ≤ ‖f‖ * ‖Tρ (Tρ.adjoint f)‖ := norm_inner_le_norm _ _
        _ ≤ ‖f‖ * (Real.sqrt B' * ‖Tρ.adjoint f‖) :=
            mul_le_mul_of_nonneg_left (hTρ_bound (Tρ.adjoint f)) (norm_nonneg f)
        _ = (Real.sqrt B' * ‖f‖) * ‖Tρ.adjoint f‖ := by ring
    rw [sq] at hsq
    exact le_of_mul_le_mul_right hsq hpos

private lemma thm4_6_lower_bound {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [MeasurableSpace G] [BorelSpace G]
    [MeasurableSpace (PontryaginDual (Multiplicative G))]
    {μ : Measure G} [IsFiniteMeasure μ]
    {ν ρ : Measure (PontryaginDual (Multiplicative G))} [SigmaFinite ν]
    {A B C D M α A' : ℝ} (hA_pos : 0 < A) (hD0 : 0 ≤ D) (hM0 : 0 ≤ M)
    (hD_lt : D < 1) (hα_nn : 0 ≤ α) (hα_lt : α < 1)
    (hFrame : IsFrameMeasureWith A B μ ν) (S : Lp ℂ 2 ρ ≃L[ℂ] Lp ℂ 2 ν)
    (hα_eq : α = C + M / (Real.sqrt A * ‖S.symm.toContinuousLinearMap‖⁻¹))
    (hSinv_pos : 0 < ‖S.symm.toContinuousLinearMap‖)
    (Tρ : Lp ℂ 2 ρ →L[ℂ] Lp ℂ 2 μ)
    (hpert_op : ∀ φ : Lp ℂ 2 ρ,
      ‖synthesisOpL2 (isFrameMeasureWith_iff.1 hFrame).toBessel (S φ) - Tρ φ‖ ≤
        C * ‖synthesisOpL2 (isFrameMeasureWith_iff.1 hFrame).toBessel (S φ)‖ +
          D * ‖Tρ φ‖ + M * ‖φ‖)
    (hsqrtA' : Real.sqrt A' =
      (Real.sqrt A * ‖S.symm.toContinuousLinearMap‖⁻¹) * ((1 - α) / (1 + D))) :
    ∀ f : Lp ℂ 2 μ, Real.sqrt A' * ‖f‖ ≤ ‖Tρ.adjoint f‖ := by
  let Tν := synthesisOpL2 (isFrameMeasureWith_iff.1 hFrame).toBessel
  have h1pD_pos : 0 < 1 + D := by linarith
  have hlow_factor_pos : 0 < (1 - α) / (1 + D) := div_pos (by linarith) h1pD_pos
  obtain ⟨_, ⟨V, hV_coe, hV_symm⟩, _⟩ := cor4_5 hFrame
  let W : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 ν := Tν.adjoint.comp V.symm.toContinuousLinearMap
  have hTW : ∀ f : Lp ℂ 2 μ, Tν (W f) = f := fun f ↦ by
    change (Tν.comp Tν.adjoint) (V.symm f) = f
    rw [← hV_coe]
    exact V.apply_symm_apply f
  have hW_bound : ∀ f : Lp ℂ 2 μ, ‖W f‖ ≤ (Real.sqrt A)⁻¹ * ‖f‖ := fun f ↦ by
    have hsq : ‖W f‖ ^ 2 ≤ A⁻¹ * ‖f‖ ^ 2 := by
      calc ‖W f‖ ^ 2 = ‖Tν.adjoint (V.symm f)‖ ^ 2 := rfl
        _ = Complex.re ⟪Tν.adjoint (V.symm f), Tν.adjoint (V.symm f)⟫_ℂ := by
            rw [← RCLike.re_to_complex, inner_self_eq_norm_sq]
        _ = Complex.re ⟪(Tν.comp Tν.adjoint) (V.symm f), V.symm f⟫_ℂ := by
            rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
        _ = Complex.re ⟪f, V.symm f⟫_ℂ := by
            rw [← hV_coe]; congr 2; exact V.apply_symm_apply f
        _ ≤ ‖⟪f, V.symm f⟫_ℂ‖ := Complex.re_le_norm _
        _ ≤ ‖f‖ * ‖V.symm f‖ := norm_inner_le_norm _ _
        _ ≤ ‖f‖ * (‖V.symm.toContinuousLinearMap‖ * ‖f‖) :=
            mul_le_mul_of_nonneg_left (V.symm.toContinuousLinearMap.le_opNorm f) (norm_nonneg f)
        _ ≤ ‖f‖ * (A⁻¹ * ‖f‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hV_symm (norm_nonneg f)) (norm_nonneg f)
        _ = A⁻¹ * ‖f‖ ^ 2 := by ring
    have hr := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (inv_nonneg.mpr hA_pos.le),
      Real.sqrt_inv, Real.sqrt_sq (norm_nonneg _)] at hr
    exact hr
  let U : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := Tρ.comp (S.symm.toContinuousLinearMap.comp W)
  have hU_pert : ∀ f : Lp ℂ 2 μ, ‖f - U f‖ ≤ α * ‖f‖ + D * ‖U f‖ := fun f ↦ by
    let φ : Lp ℂ 2 ρ := S.symm (W f)
    have hSφ : S φ = W f := S.apply_symm_apply (W f)
    have hTνSφ : Tν (S φ) = f := by rw [hSφ, hTW f]
    have hTρφ : Tρ φ = U f := rfl
    have h1 := hpert_op φ
    rw [hTνSφ, hTρφ] at h1
    have hφ_bound : ‖φ‖ ≤ ‖S.symm.toContinuousLinearMap‖ * (Real.sqrt A)⁻¹ * ‖f‖ := by
      calc ‖φ‖ = ‖S.symm (W f)‖ := rfl
        _ ≤ ‖S.symm.toContinuousLinearMap‖ * ‖W f‖ := S.symm.toContinuousLinearMap.le_opNorm _
        _ ≤ ‖S.symm.toContinuousLinearMap‖ * ((Real.sqrt A)⁻¹ * ‖f‖) :=
            mul_le_mul_of_nonneg_left (hW_bound f) (norm_nonneg _)
        _ = ‖S.symm.toContinuousLinearMap‖ * (Real.sqrt A)⁻¹ * ‖f‖ := by ring
    have hM_bound : M * ‖φ‖ ≤ M / (Real.sqrt A * ‖S.symm.toContinuousLinearMap‖⁻¹) * ‖f‖ := by
      have heq : M / (Real.sqrt A * ‖S.symm.toContinuousLinearMap‖⁻¹) =
          M * (‖S.symm.toContinuousLinearMap‖ * (Real.sqrt A)⁻¹) := by
        have hsqA_ne : Real.sqrt A ≠ 0 := (Real.sqrt_pos.mpr hA_pos).ne'
        field_simp [hsqA_ne, hSinv_pos.ne']
      rw [heq, mul_assoc]
      exact mul_le_mul_of_nonneg_left hφ_bound hM0
    calc ‖f - U f‖ ≤ C * ‖f‖ + D * ‖U f‖ + M * ‖φ‖ := h1
      _ ≤ C * ‖f‖ + D * ‖U f‖ +
          M / (Real.sqrt A * ‖S.symm.toContinuousLinearMap‖⁻¹) * ‖f‖ := by linarith
      _ = α * ‖f‖ + D * ‖U f‖ := by rw [hα_eq]; ring
  obtain ⟨_, Ueq, hUeq_coe, _, hUeq_symm⟩ :=
    pro4_1_repaired hα_nn hα_lt hD0 hD_lt (U := U) hU_pert
  intro f
  by_cases hf0 : f = 0
  · rw [hf0, norm_zero, mul_zero]; exact norm_nonneg _
  · have hf_pos : 0 < ‖f‖ := norm_pos_iff.mpr hf0
    let g : Lp ℂ 2 μ := Ueq.symm f
    have hg_bound : ‖g‖ ≤ ((1 + D) / (1 - α)) * ‖f‖ := (hUeq_symm f).2
    have hUg : U g = f := by
      calc U g = Ueq g := by rw [← hUeq_coe]; rfl
        _ = f := Ueq.apply_symm_apply f
    have hSW_bound : ‖S.symm (W g)‖ ≤
        ‖S.symm.toContinuousLinearMap‖ * (Real.sqrt A)⁻¹ * ((1 + D) / (1 - α)) * ‖f‖ := by
      calc ‖S.symm (W g)‖ ≤ ‖S.symm.toContinuousLinearMap‖ * ‖W g‖ :=
            S.symm.toContinuousLinearMap.le_opNorm _
        _ ≤ ‖S.symm.toContinuousLinearMap‖ * ((Real.sqrt A)⁻¹ * ‖g‖) :=
            mul_le_mul_of_nonneg_left (hW_bound g) (norm_nonneg _)
        _ ≤ ‖S.symm.toContinuousLinearMap‖ * ((Real.sqrt A)⁻¹ * (((1 + D) / (1 - α)) * ‖f‖)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hg_bound (by positivity)) (norm_nonneg _)
        _ = _ := by ring
    have hinner : ‖f‖ ^ 2 ≤
        ‖S.symm.toContinuousLinearMap‖ * (Real.sqrt A)⁻¹ * ((1 + D) / (1 - α)) * ‖f‖ *
          ‖Tρ.adjoint f‖ := by
      calc ‖f‖ ^ 2 = ‖⟪f, f⟫_ℂ‖ := by rw [inner_self_eq_norm_sq_to_K]; simp
        _ = ‖⟪U g, f⟫_ℂ‖ := by rw [hUg]
        _ = ‖⟪Tρ (S.symm (W g)), f⟫_ℂ‖ := rfl
        _ = ‖⟪S.symm (W g), Tρ.adjoint f⟫_ℂ‖ := by rw [ContinuousLinearMap.adjoint_inner_right]
        _ ≤ ‖S.symm (W g)‖ * ‖Tρ.adjoint f‖ := norm_inner_le_norm _ _
        _ ≤ (‖S.symm.toContinuousLinearMap‖ * (Real.sqrt A)⁻¹ * ((1 + D) / (1 - α)) * ‖f‖) *
            ‖Tρ.adjoint f‖ := mul_le_mul_of_nonneg_right hSW_bound (norm_nonneg _)
    have hcancel : ‖f‖ ≤
        ‖S.symm.toContinuousLinearMap‖ * (Real.sqrt A)⁻¹ * ((1 + D) / (1 - α)) *
          ‖Tρ.adjoint f‖ := by
      rw [sq, mul_assoc (‖S.symm.toContinuousLinearMap‖ * (Real.sqrt A)⁻¹ *
          ((1 + D) / (1 - α))) ‖f‖ ‖Tρ.adjoint f‖, mul_comm ‖f‖ ‖Tρ.adjoint f‖,
        ← mul_assoc] at hinner
      exact le_of_mul_le_mul_right hinner hf_pos
    rw [hsqrtA']
    have hK_pos : 0 < Real.sqrt A * ‖S.symm.toContinuousLinearMap‖⁻¹ :=
      mul_pos (Real.sqrt_pos.mpr hA_pos) (inv_pos.mpr hSinv_pos)
    have hfac_eq :
        (Real.sqrt A * ‖S.symm.toContinuousLinearMap‖⁻¹) * ((1 - α) / (1 + D)) *
          (‖S.symm.toContinuousLinearMap‖ * (Real.sqrt A)⁻¹ * ((1 + D) / (1 - α))) = 1 := by
      have h1mα_ne : 1 - α ≠ 0 := by linarith
      have hsqA_ne : Real.sqrt A ≠ 0 := (Real.sqrt_pos.mpr hA_pos).ne'
      field_simp [hSinv_pos.ne', hsqA_ne, h1pD_pos.ne', h1mα_ne]
    calc (Real.sqrt A * ‖S.symm.toContinuousLinearMap‖⁻¹) * ((1 - α) / (1 + D)) * ‖f‖
        ≤ (Real.sqrt A * ‖S.symm.toContinuousLinearMap‖⁻¹) * ((1 - α) / (1 + D)) *
            (‖S.symm.toContinuousLinearMap‖ * (Real.sqrt A)⁻¹ * ((1 + D) / (1 - α)) *
              ‖Tρ.adjoint f‖) :=
          mul_le_mul_of_nonneg_left hcancel (mul_nonneg hK_pos.le hlow_factor_pos.le)
      _ = ((Real.sqrt A * ‖S.symm.toContinuousLinearMap‖⁻¹) * ((1 - α) / (1 + D)) *
            (‖S.symm.toContinuousLinearMap‖ * (Real.sqrt A)⁻¹ * ((1 + D) / (1 - α)))) *
            ‖Tρ.adjoint f‖ := by ring
      _ = ‖Tρ.adjoint f‖ := by rw [hfac_eq, one_mul]

private lemma thm4_6_adjoint_coeFn {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [T2Space G] [LocallyCompactSpace G] [SigmaCompactSpace G]
    [TopologicalSpace.MetrizableSpace G] [MeasurableSpace G] [BorelSpace G]
    [MeasurableSpace (PontryaginDual (Multiplicative G))]
    [BorelSpace (PontryaginDual (Multiplicative G))]
    {μ : Measure G} [IsFiniteMeasure μ]
    {ρ : Measure (PontryaginDual (Multiplicative G))} [SigmaFinite ρ]
    (Tρ : Lp ℂ 2 ρ →L[ℂ] Lp ℂ 2 μ)
    (hTρ_eq : ∀ (φ : Lp ℂ 2 ρ), Integrable (⇑φ) ρ →
      ⇑(Tρ φ) =ᵐ[μ] inverseFourierTransform ρ (⇑φ))
    (f : Lp ℂ 2 μ) :
    ⇑(Tρ.adjoint f) =ᵐ[ρ] fourierTransform μ (⇑f) := by
  have _ : PolishSpace (PontryaginDual (Multiplicative G)) := polishSpace_pontryaginDual G
  have hf_int : Integrable (⇑f) μ :=
    integrable_of_memLp_of_one_lt one_lt_two
      (ofReal_two_eq.symm ▸ Lp.memLp f : MemLp (⇑f) (ENNReal.ofReal 2) μ)
  have hft_aesm : AEStronglyMeasurable (fourierTransform μ (⇑f)) ρ :=
    aestronglyMeasurable_fourierTransform ρ one_lt_two
      (ofReal_two_eq.symm ▸ Lp.memLp f : MemLp (⇑f) (ENNReal.ofReal 2) μ)
  have h_on_span : ∀ n : ℕ,
      (fun γ ↦ (Tρ.adjoint f) γ - fourierTransform μ (⇑f) γ) =ᵐ[ρ.restrict (spanningSets ρ n)]
        0 := fun n ↦ by
    let E := spanningSets ρ n
    have _ : Fact (ρ E < ⊤) := ⟨measure_spanningSets_lt_top ρ n⟩
    have hadj_on : IntegrableOn (⇑(Tρ.adjoint f)) E ρ :=
      integrable_of_memLp_of_one_lt one_lt_two
        (ofReal_two_eq.symm ▸ (Lp.memLp (Tρ.adjoint f)).restrict E :
          MemLp (⇑(Tρ.adjoint f)) (ENNReal.ofReal 2) (ρ.restrict E))
    have hft_on : IntegrableOn (fourierTransform μ (⇑f)) E ρ :=
      (integrable_const (∫ x, ‖f x‖ ∂μ)).mono' hft_aesm.restrict
        (.of_forall fun γ ↦ norm_fourierTransform_le μ (⇑f) γ)
    refine (hadj_on.sub hft_on).ae_eq_zero_of_forall_setIntegral_eq_zero fun s hs _ ↦ ?_
    let F := s ∩ E
    have hF_meas : MeasurableSet F := hs.inter (measurableSet_spanningSets ρ n)
    have hF_lt : ρ F < ⊤ :=
      (measure_mono Set.inter_subset_right).trans_lt (measure_spanningSets_lt_top ρ n)
    let indF : PontryaginDual (Multiplicative G) → ℂ := F.indicator (fun _ ↦ (1 : ℂ))
    have hind_mem : MemLp indF 2 ρ :=
      memLp_indicator_const 2 hF_meas.nullMeasurableSet (1 : ℂ) (Or.inr hF_lt.ne)
    have hind_int : Integrable indF ρ :=
      memLp_one_iff_integrable.1
        (memLp_indicator_const 1 hF_meas.nullMeasurableSet (1 : ℂ) (Or.inr hF_lt.ne))
    let φ : Lp ℂ 2 ρ := hind_mem.toLp indF
    have hφ_int : Integrable (⇑φ) ρ := hind_int.congr hind_mem.coeFn_toLp.symm
    have hlhs : ⟪Tρ φ, f⟫_ℂ = ∫ γ in F, fourierTransform μ (⇑f) γ ∂ρ := by
      have hae1 : (fun x ↦ ⟪Tρ φ x, f x⟫_ℂ) =ᵐ[μ]
          (fun x ↦ star (inverseFourierTransform ρ indF x) * f x) := by
        filter_upwards [hTρ_eq φ hφ_int] with x hx
        rw [RCLike.inner_apply, mul_comm, hx,
          inverseFourierTransform_congr_ae hind_mem.coeFn_toLp x, RCLike.star_def]
      rw [L2.inner_def, integral_congr_ae hae1,
        integral_star_inverseFourierTransform_mul hind_int hf_int]
      have heq_ind : (fun γ ↦ star (indF γ) * fourierTransform μ (⇑f) γ) =
          F.indicator (fun γ ↦ fourierTransform μ (⇑f) γ) := by
        ext γ; dsimp [indF]; by_cases hγ : γ ∈ F <;> simp [hγ]
      rw [heq_ind, integral_indicator hF_meas]
    have hrhs : ⟪Tρ φ, f⟫_ℂ = ∫ γ in F, (Tρ.adjoint f) γ ∂ρ := by
      rw [← ContinuousLinearMap.adjoint_inner_right, L2.inner_def]
      have hae2 : (fun γ ↦ ⟪φ γ, (Tρ.adjoint f) γ⟫_ℂ) =ᵐ[ρ]
          F.indicator (fun γ ↦ (Tρ.adjoint f) γ) := by
        filter_upwards [hind_mem.coeFn_toLp] with γ hγ
        rw [RCLike.inner_apply, mul_comm, hγ]
        dsimp [indF]
        by_cases hγF : γ ∈ F <;> simp [hγF]
      rw [integral_congr_ae hae2, integral_indicator hF_meas]
    have hset_eq : ∫ γ in F, (Tρ.adjoint f) γ ∂ρ = ∫ γ in F, fourierTransform μ (⇑f) γ ∂ρ :=
      hrhs.symm.trans hlhs
    change ∫ γ in s, (Tρ.adjoint f) γ - fourierTransform μ (⇑f) γ ∂(ρ.restrict E) = 0
    rw [Measure.restrict_restrict hs,
      integral_sub (hadj_on.mono_set Set.inter_subset_right)
        (hft_on.mono_set Set.inter_subset_right),
      hset_eq, sub_self]
  have h_ae : ∀ᵐ γ ∂ρ, ∀ n : ℕ, γ ∈ spanningSets ρ n →
      (Tρ.adjoint f) γ - fourierTransform μ (⇑f) γ = 0 :=
    ae_all_iff.2 fun n ↦ (ae_restrict_iff' (measurableSet_spanningSets ρ n)).1 (h_on_span n)
  refine h_ae.mono fun γ hγ ↦ sub_eq_zero.mp ?_
  have hmem : γ ∈ ⋃ n : ℕ, spanningSets ρ n := by rw [iUnion_spanningSets]; exact mem_univ γ
  obtain ⟨n, hn⟩ := mem_iUnion.1 hmem
  exact hγ n hn

private lemma isFrameMeasureWith_of_adj_bounds {G : Type*} [AddCommGroup G]
    [TopologicalSpace G] [MeasurableSpace G]
    [MeasurableSpace (PontryaginDual (Multiplicative G))]
    {μ : Measure G}
    {ρ : Measure (PontryaginDual (Multiplicative G))}
    {A' B' : ℝ} (hA'_pos : 0 < A') (hA'_le_B' : A' ≤ B')
    (Tρ : Lp ℂ 2 ρ →L[ℂ] Lp ℂ 2 μ)
    (hadj : ∀ f : Lp ℂ 2 μ, ⇑(Tρ.adjoint f) =ᵐ[ρ] fourierTransform μ (⇑f))
    (hlow : ∀ f : Lp ℂ 2 μ, Real.sqrt A' * ‖f‖ ≤ ‖Tρ.adjoint f‖)
    (hupp : ∀ f : Lp ℂ 2 μ, ‖Tρ.adjoint f‖ ≤ Real.sqrt B' * ‖f‖) :
    IsFrameMeasureWith A' B' μ ρ := by
  have _ : Fact (1 ≤ ENNReal.ofReal 2) := fact_one_le_ofReal one_lt_two
  have hB'_pos : 0 < B' := hA'_pos.trans_le hA'_le_B'
  rw [isFrameMeasureWith_iff, isPQFrameMeasureWith_iff]
  refine ⟨one_lt_two, one_lt_two, hA'_pos, hA'_le_B', fun f hf ↦ ?_⟩
  let f₂ : Lp ℂ 2 μ := lpEquivOfEq μ ofReal_two_eq (hf.toLp f)
  have hf₂_ae : ⇑f₂ =ᵐ[μ] f :=
    (lpEquivOfEq_coeFn μ ofReal_two_eq (hf.toLp f)).trans (MemLp.coeFn_toLp hf)
  have hf₂_eq : fourierTransform μ (⇑f₂) = fourierTransform μ f :=
    funext fun γ ↦ fourierTransform_congr_ae hf₂_ae γ
  have hTρf_ae : ⇑(Tρ.adjoint f₂) =ᵐ[ρ] fourierTransform μ f :=
    (hadj f₂).trans (EventuallyEq.of_eq hf₂_eq)
  have hft_mem2 : MemLp (fourierTransform μ f) 2 ρ := (Lp.memLp (Tρ.adjoint f₂)).ae_eq hTρf_ae
  have hft_mem : MemLp (fourierTransform μ f) (ENNReal.ofReal 2) ρ := by
    rw [ofReal_two_eq]; exact hft_mem2
  have hnorm_f₂ : ‖f₂‖ = ‖hf.toLp f‖ :=
    (lpEquivOfEq μ ofReal_two_eq).norm_map (hf.toLp f)
  have hadj_eq : (lpEquivOfEq ρ ofReal_two_eq).symm (Tρ.adjoint f₂) =
      hft_mem.toLp (fourierTransform μ f) := by
    refine Lp.ext ?_
    exact (lpEquivOfEq_symm_coeFn ρ ofReal_two_eq _).trans
      (hTρf_ae.trans (MemLp.coeFn_toLp hft_mem).symm)
  have hnorm_adj : ‖Tρ.adjoint f₂‖ = ‖hft_mem.toLp (fourierTransform μ f)‖ := by
    rw [← hadj_eq, (lpEquivOfEq ρ ofReal_two_eq).symm.norm_map]
  have hlow_r : A' * ‖hf.toLp f‖ ^ (2 : ℝ) ≤
      ‖hft_mem.toLp (fourierTransform μ f)‖ ^ (2 : ℝ) := by
    have h1 := hlow f₂
    rw [hnorm_f₂, hnorm_adj] at h1
    have h2 : (Real.sqrt A' * ‖hf.toLp f‖) ^ 2 ≤ ‖hft_mem.toLp (fourierTransform μ f)‖ ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    rw [mul_pow, Real.sq_sqrt hA'_pos.le] at h2
    rwa [← Real.rpow_natCast, ← Real.rpow_natCast] at h2
  have hupp_r : ‖hft_mem.toLp (fourierTransform μ f)‖ ^ (2 : ℝ) ≤
      B' * ‖hf.toLp f‖ ^ (2 : ℝ) := by
    have h1 := hupp f₂
    rw [hnorm_f₂, hnorm_adj] at h1
    have h2 : ‖hft_mem.toLp (fourierTransform μ f)‖ ^ 2 ≤ (Real.sqrt B' * ‖hf.toLp f‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg (hft_mem.toLp (fourierTransform μ f))) h1 2
    rw [mul_pow, Real.sq_sqrt hB'_pos.le] at h2
    rwa [← Real.rpow_natCast, ← Real.rpow_natCast] at h2
  exact ⟨hft_mem,
    (norm_toLp_fourierTransform_rpow_ge_iff one_lt_two hA'_pos.le hf hft_mem).1 hlow_r,
    (norm_toLp_fourierTransform_rpow_le_iff one_lt_two hB'_pos.le hf hft_mem).1 hupp_r⟩

/-- **Repaired Theorem 4.6 (`thm4.6`)**: stability of `(2, 2)`-frame measures under perturbation
for finite Borel `μ ≠ 0` and arbitrary `σ`-finite Borel measures `ν, ρ`, using `synthesisOpL2` on
`L^2(ν)` and `inverseFourierTransform ρ` on the dense subspace `L^1(ρ) ∩ L^2(ρ)`. -/
theorem thm4_6_repaired {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [T2Space G] [LocallyCompactSpace G] [SigmaCompactSpace G] [TopologicalSpace.MetrizableSpace G]
    [MeasurableSpace G] [BorelSpace G]
    [MeasurableSpace (PontryaginDual (Multiplicative G))]
    [BorelSpace (PontryaginDual (Multiplicative G))]
    {μ : Measure G} [IsFiniteMeasure μ] (hμ : μ ≠ 0)
    {ν ρ : Measure (PontryaginDual (Multiplicative G))} [SigmaFinite ν] [SigmaFinite ρ]
    {A B : ℝ} (hFrame : IsFrameMeasureWith A B μ ν) (S : Lp ℂ 2 ρ ≃L[ℂ] Lp ℂ 2 ν)
    {C D M : ℝ} (hC0 : 0 ≤ C) (hD0 : 0 ≤ D) (hM0 : 0 ≤ M)
    (hsmall : max (C + M / (Real.sqrt A * ‖S.symm.toContinuousLinearMap‖⁻¹)) D < 1)
    (hpert : ∀ φ : Lp ℂ 2 ρ, Integrable (⇑φ) ρ →
      (eLpNorm (fun x ↦
          synthesisOpL2 (isFrameMeasureWith_iff.1 hFrame).toBessel (S φ) x -
            inverseFourierTransform ρ (⇑φ) x) 2 μ).toReal ≤
        C * ‖synthesisOpL2 (isFrameMeasureWith_iff.1 hFrame).toBessel (S φ)‖ +
          D * (eLpNorm (inverseFourierTransform ρ (⇑φ)) 2 μ).toReal + M * ‖φ‖) :
    IsFrameMeasureWith
      (A * ‖S.symm.toContinuousLinearMap‖ ^ (-(2 : ℝ)) *
        (1 - (C + D + M / (Real.sqrt A * ‖S.symm.toContinuousLinearMap‖⁻¹)) / (1 + D)) ^ 2)
      (B * ‖S.toContinuousLinearMap‖ ^ 2 *
        (1 + (C + D + M / (Real.sqrt B * ‖S.toContinuousLinearMap‖)) / (1 - D)) ^ 2)
      μ ρ := by
  have hBessel : IsPQBesselMeasureWith 2 2 B μ ν := (isFrameMeasureWith_iff.1 hFrame).toBessel
  rcases isPQFrameMeasureWith_iff.1 (isFrameMeasureWith_iff.1 hFrame) with
    ⟨_, _, hA_pos, hAB, _⟩
  have hB_pos : 0 < B := lt_of_lt_of_le hA_pos hAB
  have _ : Nontrivial (Lp ℂ 2 ν) := thm4_6_nontrivial_dual hμ hFrame
  obtain ⟨_, hSinv_pos, hS_prod⟩ := norm_equiv_pos_of_nontrivial S
  have hα_lt : C + M / (Real.sqrt A * ‖S.symm.toContinuousLinearMap‖⁻¹) < 1 :=
    (le_max_left _ _).trans_lt hsmall
  have hD_lt : D < 1 := (le_max_right _ _).trans_lt hsmall
  have h1mD_pos : 0 < 1 - D := by linarith
  have h1pD_pos : 0 < 1 + D := by linarith
  let α : ℝ := C + M / (Real.sqrt A * ‖S.symm.toContinuousLinearMap‖⁻¹)
  have hα_nn : 0 ≤ α := by positivity
  have hlow_factor_eq :
      1 - (C + D + M / (Real.sqrt A * ‖S.symm.toContinuousLinearMap‖⁻¹)) / (1 + D) =
        (1 - α) / (1 + D) := by
    dsimp [α]; field_simp [h1pD_pos.ne']; ring
  have hlow_factor_pos : 0 < (1 - α) / (1 + D) := div_pos (by linarith) h1pD_pos
  have hlow_factor_le1 : (1 - α) / (1 + D) ≤ 1 := by
    rw [div_le_one h1pD_pos]; linarith
  have hupp_factor_eq :
      1 + (C + D + M / (Real.sqrt B * ‖S.toContinuousLinearMap‖)) / (1 - D) =
        ((1 + C) * Real.sqrt B * ‖S.toContinuousLinearMap‖ + M) /
          ((1 - D) * (Real.sqrt B * ‖S.toContinuousLinearMap‖)) := by
    have hK_ne : Real.sqrt B * ‖S.toContinuousLinearMap‖ ≠ 0 := by positivity
    field_simp [h1mD_pos.ne', hK_ne]; ring
  have hupp_factor_ge1 :
      1 ≤ 1 + (C + D + M / (Real.sqrt B * ‖S.toContinuousLinearMap‖)) / (1 - D) := by
    have h0 : 0 ≤ (C + D + M / (Real.sqrt B * ‖S.toContinuousLinearMap‖)) / (1 - D) := by
      positivity
    linarith
  let A' : ℝ :=
    A * ‖S.symm.toContinuousLinearMap‖ ^ (-(2 : ℝ)) *
      (1 - (C + D + M / (Real.sqrt A * ‖S.symm.toContinuousLinearMap‖⁻¹)) / (1 + D)) ^ 2
  let B' : ℝ :=
    B * ‖S.toContinuousLinearMap‖ ^ 2 *
      (1 + (C + D + M / (Real.sqrt B * ‖S.toContinuousLinearMap‖)) / (1 - D)) ^ 2
  have hA'_pos : 0 < A' := by
    dsimp [A']; rw [hlow_factor_eq]
    have hpow_pos : 0 < ‖S.symm.toContinuousLinearMap‖ ^ (-(2 : ℝ)) :=
      Real.rpow_pos_of_pos hSinv_pos _
    positivity
  have hA'_le_B' : A' ≤ B' := by
    dsimp [A', B']; rw [hlow_factor_eq]
    have hinv_le : ‖S.symm.toContinuousLinearMap‖⁻¹ ≤ ‖S.toContinuousLinearMap‖ := by
      rw [← one_div, div_le_iff₀ hSinv_pos]
      simpa [mul_comm] using hS_prod
    have hpow_le : ‖S.symm.toContinuousLinearMap‖ ^ (-(2 : ℝ)) ≤ ‖S.toContinuousLinearMap‖ ^ 2 := by
      rw [Real.rpow_neg hSinv_pos.le, Real.rpow_two, ← inv_pow]
      exact pow_le_pow_left₀ (by positivity) hinv_le 2
    have hfac_sq : ((1 - α) / (1 + D)) ^ 2 ≤
        (1 + (C + D + M / (Real.sqrt B * ‖S.toContinuousLinearMap‖)) / (1 - D)) ^ 2 :=
      pow_le_pow_left₀ hlow_factor_pos.le (hlow_factor_le1.trans hupp_factor_ge1) 2
    have h1 : A * ‖S.symm.toContinuousLinearMap‖ ^ (-(2 : ℝ)) ≤ B * ‖S.toContinuousLinearMap‖ ^ 2 :=
      mul_le_mul hAB hpow_le (by positivity) hB_pos.le
    exact mul_le_mul h1 hfac_sq (sq_nonneg _) (by positivity)
  have hsqrtB' : Real.sqrt B' = ((1 + C) * Real.sqrt B * ‖S.toContinuousLinearMap‖ + M) /
      (1 - D) := by
    have hf_nn : 0 ≤ 1 + (C + D + M / (Real.sqrt B * ‖S.toContinuousLinearMap‖)) / (1 - D) := by
      positivity
    dsimp [B']
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hB_pos.le, Real.sqrt_sq (norm_nonneg _),
      Real.sqrt_sq hf_nn, hupp_factor_eq]
    have hK_ne : Real.sqrt B * ‖S.toContinuousLinearMap‖ ≠ 0 := by positivity
    field_simp [h1mD_pos.ne', hK_ne]
  have hsqrtA' : Real.sqrt A' =
      (Real.sqrt A * ‖S.symm.toContinuousLinearMap‖⁻¹) * ((1 - α) / (1 + D)) := by
    dsimp [A']
    rw [hlow_factor_eq, Real.sqrt_mul (by positivity), Real.sqrt_mul hA_pos.le,
      Real.sqrt_sq hlow_factor_pos.le]
    have hpow_sqrt : Real.sqrt (‖S.symm.toContinuousLinearMap‖ ^ (-(2 : ℝ))) =
        ‖S.symm.toContinuousLinearMap‖⁻¹ := by
      rw [Real.rpow_neg hSinv_pos.le, Real.sqrt_inv, Real.rpow_two,
        Real.sqrt_sq hSinv_pos.le]
    rw [hpow_sqrt]
  obtain ⟨Tρ, hTρ_eq, hpert_op⟩ :=
    thm4_6_dense_extension_op hC0 hD_lt hBessel S hpert
  have hupp := thm4_6_upper_bound hC0 hD_lt hBessel S Tρ hpert_op hsqrtB'
  have hlow := thm4_6_lower_bound hA_pos hD0 hM0 hD_lt hα_nn hα_lt hFrame S rfl hSinv_pos
    Tρ hpert_op hsqrtA'
  have hadj := thm4_6_adjoint_coeFn Tρ hTρ_eq
  exact isFrameMeasureWith_of_adj_bounds hA'_pos hA'_le_B' Tρ hadj hlow hupp

/-- Finite-measure specialization of `thm4_6_repaired` (`thm4.6`): when `μ ≠ 0`, `ν`, and `ρ`
are all finite Borel measures, `(4.1)` may be written directly with `inverseFourierTransform ν` and
`inverseFourierTransform ρ` on all of `L^2(ρ)`. -/
theorem thm4_6_repaired_of_isFiniteMeasure {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [T2Space G] [LocallyCompactSpace G] [SigmaCompactSpace G] [TopologicalSpace.MetrizableSpace G]
    [MeasurableSpace G] [BorelSpace G]
    [MeasurableSpace (PontryaginDual (Multiplicative G))]
    [BorelSpace (PontryaginDual (Multiplicative G))]
    {μ : Measure G} [IsFiniteMeasure μ] (hμ : μ ≠ 0)
    {ν ρ : Measure (PontryaginDual (Multiplicative G))} [IsFiniteMeasure ν] [IsFiniteMeasure ρ]
    {A B : ℝ} (hFrame : IsFrameMeasureWith A B μ ν) (S : Lp ℂ 2 ρ ≃L[ℂ] Lp ℂ 2 ν)
    {C D M : ℝ} (hC0 : 0 ≤ C) (hD0 : 0 ≤ D) (hM0 : 0 ≤ M)
    (hsmall : max (C + M / (Real.sqrt A * ‖S.symm.toContinuousLinearMap‖⁻¹)) D < 1)
    (hpert : ∀ φ : Lp ℂ 2 ρ,
      (eLpNorm (fun x ↦ inverseFourierTransform ν (⇑(S φ)) x -
        inverseFourierTransform ρ (⇑φ) x) 2 μ).toReal ≤
        C * (eLpNorm (inverseFourierTransform ν (⇑(S φ))) 2 μ).toReal +
          D * (eLpNorm (inverseFourierTransform ρ (⇑φ)) 2 μ).toReal + M * ‖φ‖) :
    IsFrameMeasureWith
      (A * ‖S.symm.toContinuousLinearMap‖ ^ (-(2 : ℝ)) *
        (1 - (C + D + M / (Real.sqrt A * ‖S.symm.toContinuousLinearMap‖⁻¹)) / (1 + D)) ^ 2)
      (B * ‖S.toContinuousLinearMap‖ ^ 2 *
        (1 + (C + D + M / (Real.sqrt B * ‖S.toContinuousLinearMap‖)) / (1 - D)) ^ 2)
      μ ρ := by
  refine thm4_6_repaired hμ hFrame S hC0 hD0 hM0 hsmall fun φ _ ↦ ?_
  have hs := synthesisOpL2_coeFn (isFrameMeasureWith_iff.1 hFrame).toBessel (S φ)
  have h1 : (eLpNorm (fun x ↦
        synthesisOpL2 (isFrameMeasureWith_iff.1 hFrame).toBessel (S φ) x -
          inverseFourierTransform ρ (⇑φ) x) 2 μ).toReal =
      (eLpNorm (fun x ↦ inverseFourierTransform ν (⇑(S φ)) x -
        inverseFourierTransform ρ (⇑φ) x) 2 μ).toReal := by
    congr 1
    refine eLpNorm_congr_ae ?_
    filter_upwards [hs] with x hx
    rw [hx]
  have h2 : ‖synthesisOpL2 (isFrameMeasureWith_iff.1 hFrame).toBessel (S φ)‖ =
      (eLpNorm (inverseFourierTransform ν (⇑(S φ))) 2 μ).toReal := by
    rw [Lp.norm_def]
    congr 1
    exact eLpNorm_congr_ae hs
  rw [h1, h2]
  exact hpert φ

end Theorem46

end Papers.arxiv_2103_14993

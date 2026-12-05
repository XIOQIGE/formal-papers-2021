module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandros Eskenazis, "$$\varepsilon
   $$-Isometric Dimension Reduction for Incompressible Subsets of $$\ell _p$$",
   arXiv:2109.06602, https://arxiv.org/abs/2109.06602, DOI:
   https://doi.org/10.1007/s00454-023-00587-w. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2109_06602.BoundedReduction

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Maurey Factorization and Main Incompressible Dimension Reduction Theorem

Formalization of Section 2.3 (Proposition `\label{thm:maurey}` repaired per Erratum 1, Remark
`\label{rem:mapislinear}` and `\label{eq:operS}`
repaired per Erratum 2a–2b, and Corollary `\label{cor:alg}`) together with Theorem
`\label{thm:main}` and its `(ε ^ (1 / p), 1)`-isometric corollary (Section 1.2)
of Alexandros Eskenazis, *$\varepsilon$-isometric dimension reduction for incompressible subsets of
$\ell_p$* (`quasi-dimension.tex`).

## Main declarations

- `Papers.arxiv_2109_06602.measurable_maxAbsFn`, `Papers.arxiv_2109_06602.maureySupport`,
  `Papers.arxiv_2109_06602.incompressibility_rpow_eq_integral`,
  `Papers.arxiv_2109_06602.incompressibility_pos_iff_exists_ne_zero`,
  `Papers.arxiv_2109_06602.restrict_maureySupport_eq_zero_of_incompressibility_eq_zero`:
  measurability and support characterization of `maxAbsFn x`, `L_p` integral formula for
  `incompressibility x ^ p`, and nullity of `μ.restrict (maureySupport x)` when `x = 0`.
- `Papers.arxiv_2109_06602.maureyDensity`, `Papers.arxiv_2109_06602.maureyMeasure`,
  `Papers.arxiv_2109_06602.isProbabilityMeasure_maureyMeasure`,
  `Papers.arxiv_2109_06602.eLpNorm_mul_maureyDensity_rpow_top_le`,
  `Papers.arxiv_2109_06602.exists_maurey_factorization`:
  explicit Maurey density `\label{eq:cOm}`, probability measure `ν`, `L_∞(ν)` bound
  `\label{eq:fact}`, and repaired Proposition `\label{thm:maurey}` under `∃ i, x i ≠ 0`.
- `Papers.arxiv_2109_06602.restrictToLp`, `Papers.arxiv_2109_06602.maureyTransformFun`,
  `Papers.arxiv_2109_06602.maureyLinearMap`, `Papers.arxiv_2109_06602.norm_maureyLinearMap`:
  restriction map `L_p(μ) →ₗ[ℝ] L_p(V, μ)` and change-of-measure linear isometry
  `L_p(V, μ) →ₗ[ℝ] L_p(ν)` (`L411`).
- `Papers.arxiv_2109_06602.exists_greedy_maurey_lp_epsIsometric`,
  `Papers.arxiv_2109_06602.exists_maurey_linear_factorization`,
  `Papers.arxiv_2109_06602.exists_lp_epsIsometric_of_isIncompressible`,
  `Papers.arxiv_2109_06602.exists_lp_epsIsometric_one_of_isIncompressible`,
  `Papers.arxiv_2109_06602.exists_isEpsIsometricEmbedding_finset_of_isIncompressible`:
  constructive greedy algorithm, linear factorization via `cellAvgOp`
  (`\label{rem:mapislinear}` / `\label{eq:operS}`), Theorem `\label{thm:main}`, and Section 1.2
  `(ε ^ (1 / p), 1)`-isometric embeddings.
- `Papers.arxiv_2109_06602.lebesgue_unit_l3_unbounded_incompressible_witness`:
  continuous infinite-dimensional `L_3((0, 1])` witness with infinite `L_∞` norm and finite
  incompressibility `I(x) = (7 / 4) ^ (1 / 3) ≤ 2`, satisfying Theorem `\label{thm:main}`,
  Remark `\label{rem:mapislinear}`, and Corollary `\label{cor:alg}`.

## Source correspondence

- `quasi-dimension.tex`:
  - Sec. 1.2 (`L136–148`):
    `exists_lp_epsIsometric_of_isIncompressible`, `exists_lp_epsIsometric_one_of_isIncompressible`,
    `exists_isEpsIsometricEmbedding_finset_of_isIncompressible`.
  - Sec. 2.3 (`L393–406`):
    `maureyDensity`, `maureyMeasure`, `exists_maurey_factorization`.
  - Sec. 2.3 (`L410–434`):
    `restrictToLp`, `maureyLinearMap`, `exists_maurey_linear_factorization`,
    `exists_greedy_maurey_lp_epsIsometric`.

## Formalization Notes

1. `\label{thm:maurey}` (`L393–398`) requires `∃ i, x i ≠ 0`
   (equivalently `0 < incompressibility x`); when all `x_i = 0`, any density supported on
   `max_i |x_i|` gives the zero measure (disproved in `ErrataDisproofs.lean`). Repaired in
   `exists_maurey_factorization`.
2. `\label{eq:operS}` (`L421`) divides cell averages by `μ(S_s)` instead of `ν(S_s)`, and
   `\label{rem:mapislinear}` (`L419`) asserts pairwise disjointness of `S₁, ..., S_d` despite
   sampling with replacement (both disproved in `ErrataDisproofs.lean`). Repaired in
   `exists_maurey_linear_factorization` via `cellAvgOp` (`ν.real (S s)`) without disjointness.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2109_06602

section SupportMeasurability

private lemma measurable_finsetSup {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {q : ℝ≥0∞}
    (x : ι → Lp ℝ q μ) (s : Finset ι) :
    Measurable fun ω ↦ ((s.sup fun i : ι ↦ ‖(x i : Ω → ℝ) ω‖₊ : ℝ≥0) : ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [measurable_const]
  | @insert i s _ ih =>
    have hcoe : ∀ u v : ℝ≥0, ((u ⊔ v : ℝ≥0) : ℝ) = (u : ℝ) ⊔ (v : ℝ) := fun u v ↦ by
      rcases le_total u v with h | h <;> simp [h]
    have hfun : (fun ω ↦ (((insert i s).sup fun j : ι ↦ ‖(x j : Ω → ℝ) ω‖₊ : ℝ≥0) : ℝ)) =
        (fun ω ↦ ‖(x i : Ω → ℝ) ω‖) ⊔
          (fun ω ↦ ((s.sup fun j : ι ↦ ‖(x j : Ω → ℝ) ω‖₊ : ℝ≥0) : ℝ)) := by
      ext ω; simp [Finset.sup_insert, hcoe]
    rw [hfun]
    exact (Lp.stronglyMeasurable (x i)).measurable.norm.sup ih

/-- `maxAbsFn x` is measurable for every finite family `x : ι → Lp ℝ q μ`. -/
theorem measurable_maxAbsFn {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {q : ℝ≥0∞}
    [Fintype ι] (x : ι → Lp ℝ q μ) : Measurable (maxAbsFn x) := by
  have hfun : maxAbsFn x =
      fun ω ↦ ((Finset.univ.sup fun i : ι ↦ ‖(x i : Ω → ℝ) ω‖₊ : ℝ≥0) : ℝ) := by
    ext ω; rw [maxAbsFn_apply]
  rw [hfun]
  exact measurable_finsetSup x Finset.univ

/-- Pointwise support set `V = {ω | 0 < maxAbsFn x ω}` of a finite family in `Lp ℝ q μ`. -/
@[expose] def maureySupport {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {q : ℝ≥0∞}
    [Fintype ι] (x : ι → Lp ℝ q μ) : Set Ω :=
  {ω | 0 < maxAbsFn x ω}

/-- Definitional unfolding of `maureySupport`. -/
theorem maureySupport_def {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {q : ℝ≥0∞}
    [Fintype ι] (x : ι → Lp ℝ q μ) : maureySupport x = {ω | 0 < maxAbsFn x ω} := rfl

@[simp, grind =]
theorem mem_maureySupport_iff {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {q : ℝ≥0∞}
    [Fintype ι] (x : ι → Lp ℝ q μ) (ω : Ω) : ω ∈ maureySupport x ↔ 0 < maxAbsFn x ω := Iff.rfl

/-- `maureySupport x` is measurable. -/
theorem measurableSet_maureySupport {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {q : ℝ≥0∞}
    [Fintype ι] (x : ι → Lp ℝ q μ) : MeasurableSet (maureySupport x) := by
  rw [maureySupport_def]
  exact measurableSet_lt measurable_const (measurable_maxAbsFn x)

/-- Membership in `maureySupport x` holds iff some coordinate `(x i : Ω → ℝ) ω` is nonzero. -/
theorem mem_maureySupport_iff_exists_ne_zero {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {q : ℝ≥0∞} [Fintype ι] (x : ι → Lp ℝ q μ) (ω : Ω) :
    ω ∈ maureySupport x ↔ ∃ i : ι, (x i : Ω → ℝ) ω ≠ 0 := by
  rw [mem_maureySupport_iff]
  constructor
  · intro hpos
    by_contra hnone
    push Not at hnone
    have hsup : maxAbsFn x ω = 0 := by
      rw [maxAbsFn_apply]
      have hbot : Finset.univ.sup (fun i : ι ↦ ‖(x i : Ω → ℝ) ω‖₊) = 0 :=
        le_antisymm (Finset.sup_le fun i _ ↦ by simp [hnone i]) bot_le
      rw [hbot, NNReal.coe_zero]
    linarith
  · rintro ⟨i, hi⟩
    exact lt_of_lt_of_le (abs_pos.mpr hi) (abs_apply_le_maxAbsFn x i ω)

/-- Outside `maureySupport x`, `maxAbsFn x ω = 0`. -/
theorem maxAbsFn_eq_zero_of_notMem_maureySupport {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {q : ℝ≥0∞} [Fintype ι] {x : ι → Lp ℝ q μ} {ω : Ω} (hω : ω ∉ maureySupport x) :
    maxAbsFn x ω = 0 :=
  le_antisymm (not_lt.mp (by rwa [mem_maureySupport_iff] at hω)) (maxAbsFn_nonneg x ω)

/-- Outside `maureySupport x`, every representative `(x i : Ω → ℝ) ω` vanishes. -/
theorem apply_eq_zero_of_notMem_maureySupport {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {q : ℝ≥0∞} [Fintype ι] {x : ι → Lp ℝ q μ} {ω : Ω} (hω : ω ∉ maureySupport x) (i : ι) :
    (x i : Ω → ℝ) ω = 0 := by
  by_contra hi
  exact hω ((mem_maureySupport_iff_exists_ne_zero x ω).mpr ⟨i, hi⟩)

/-- For `0 < p`, `ω ↦ maxAbsFn x ω ^ p` is `μ`-integrable. -/
theorem integrable_maxAbsFn_rpow {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [Fintype ι]
    {p : ℝ} (hp : 0 < p) (x : ι → Lp ℝ (ENNReal.ofReal p) μ) :
    Integrable (fun ω ↦ maxAbsFn x ω ^ p) μ := by
  have hm := (memLp_maxAbsFn x).integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr hp)
    ENNReal.ofReal_ne_top
  refine hm.congr (ae_of_all _ fun ω ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal hp.le, Real.norm_of_nonneg (maxAbsFn_nonneg x ω)]

private lemma memLp_rpow_eq_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p : ℝ} (hp : 0 < p) {f : Ω → ℝ} (hf : MemLp f (ENNReal.ofReal p) μ) :
    (eLpNorm f (ENNReal.ofReal p) μ).toReal ^ p = ∫ ω, |f ω| ^ p ∂μ := by
  have hne0 : ENNReal.ofReal p ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hp
  have hint : Integrable (fun ω ↦ |f ω| ^ p) μ := by
    simpa only [ENNReal.toReal_ofReal hp.le, Real.norm_eq_abs] using
      hf.integrable_norm_rpow hne0 ENNReal.ofReal_ne_top
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hne0 ENNReal.ofReal_ne_top hf.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp.le, ← ENNReal.toReal_rpow, ← Real.rpow_mul ENNReal.toReal_nonneg,
    one_div_mul_cancel hp.ne', Real.rpow_one, integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p) hint.aestronglyMeasurable]
  congr 1
  exact lintegral_congr fun ω ↦ by
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]

/-- For `0 < p`, `incompressibility x ^ p = ∫ ω, maxAbsFn x ω ^ p ∂μ`. -/
theorem incompressibility_rpow_eq_integral {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Fintype ι] {p : ℝ} (hp : 0 < p) (x : ι → Lp ℝ (ENNReal.ofReal p) μ) :
    incompressibility x ^ p = ∫ ω, maxAbsFn x ω ^ p ∂μ := by
  rw [incompressibility_def, memLp_rpow_eq_integral hp (memLp_maxAbsFn x)]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  dsimp only
  rw [abs_of_nonneg (maxAbsFn_nonneg x ω)]

/-- For `0 < p`, `0 < incompressibility x ↔ 0 < ∫ ω, maxAbsFn x ω ^ p ∂μ`. -/
theorem incompressibility_pos_iff_integral_pos {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Fintype ι] {p : ℝ} (hp : 0 < p) (x : ι → Lp ℝ (ENNReal.ofReal p) μ) :
    0 < incompressibility x ↔ 0 < ∫ ω, maxAbsFn x ω ^ p ∂μ := by
  rw [← incompressibility_rpow_eq_integral hp x]
  constructor
  · exact fun h ↦ Real.rpow_pos_of_pos h p
  · intro h
    by_contra hle
    have h0 : incompressibility x = 0 :=
      le_antisymm (not_lt.mp hle) (incompressibility_nonneg x)
    rw [h0, Real.zero_rpow hp.ne'] at h
    exact lt_irrefl 0 h

/-- For `0 < p`, `0 < incompressibility x ↔ ∃ i, x i ≠ 0`. -/
theorem incompressibility_pos_iff_exists_ne_zero {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Fintype ι] {p : ℝ} (hp : 0 < p) (x : ι → Lp ℝ (ENNReal.ofReal p) μ) :
    0 < incompressibility x ↔ ∃ i : ι, x i ≠ 0 := by
  constructor
  · intro hpos
    by_contra hnone
    push Not at hnone
    have hae_coord : ∀ i : ι, (x i : Ω → ℝ) =ᵐ[μ] 0 := fun i ↦
      Lp.eq_zero_iff_ae_eq_zero.mp (hnone i)
    have hae_all : ∀ᵐ ω ∂μ, ∀ i : ι, (x i : Ω → ℝ) ω = 0 := ae_all_iff.mpr hae_coord
    have hae_max : maxAbsFn x =ᵐ[μ] 0 := hae_all.mono fun ω hω ↦ by
      by_contra hne
      have hmem : ω ∈ maureySupport x :=
        (mem_maureySupport_iff x ω).mpr (lt_of_le_of_ne (maxAbsFn_nonneg x ω) (Ne.symm hne))
      obtain ⟨i, hi⟩ := (mem_maureySupport_iff_exists_ne_zero x ω).mp hmem
      exact hi (hω i)
    have he0 : incompressibility x = 0 := by
      rw [incompressibility_def, eLpNorm_congr_ae hae_max, eLpNorm_zero, ENNReal.toReal_zero]
    linarith
  · rintro ⟨i, hi⟩
    have hnorm_pos : 0 < ‖x i‖ := by
      by_contra hle
      have h0 : ‖x i‖ = 0 := by
        rw [Lp.norm_def] at hle ⊢
        exact le_antisymm (not_lt.mp hle) ENNReal.toReal_nonneg
      exact hi ((Lp.norm_eq_zero_iff (ENNReal.ofReal_pos.mpr hp)).mp h0)
    exact hnorm_pos.trans_le (norm_le_incompressibility x i)

/-- When `incompressibility x = 0` and `0 < p`, `μ.restrict (maureySupport x) = 0`. -/
theorem restrict_maureySupport_eq_zero_of_incompressibility_eq_zero {Ω ι : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [Fintype ι] {p : ℝ} (hp : 0 < p)
    {x : ι → Lp ℝ (ENNReal.ofReal p) μ} (hx : incompressibility x = 0) :
    μ.restrict (maureySupport x) = 0 := by
  have hint0 : ∫ ω, maxAbsFn x ω ^ p ∂μ = 0 := by
    rw [← incompressibility_rpow_eq_integral hp x, hx, Real.zero_rpow hp.ne']
  have hae0 : (fun ω ↦ maxAbsFn x ω ^ p) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun ω ↦ Real.rpow_nonneg (maxAbsFn_nonneg x ω) p)
      (integrable_maxAbsFn_rpow hp x)).mp hint0
  have hae_max : ∀ᵐ ω ∂μ, ω ∉ maureySupport x := hae0.mono fun ω hω hmem ↦ by
    have hpow_pos : 0 < maxAbsFn x ω ^ p :=
      Real.rpow_pos_of_pos ((mem_maureySupport_iff x ω).mp hmem) p
    change maxAbsFn x ω ^ p = 0 at hω
    linarith
  have hset : {a | ¬a ∉ maureySupport x} = maureySupport x := by
    ext a; simp only [Set.mem_ofPred_eq, not_not]
  exact Measure.restrict_eq_zero.mpr (hset ▸ ae_iff.mp hae_max)

end SupportMeasurability

section MaureyDensityAndMeasure

/-- Explicit Maurey change-of-measure density `\label{eq:cOm}`:
`f ω = maxAbsFn x ω ^ p / ∫ θ, maxAbsFn x θ ^ p ∂μ`. -/
@[expose] noncomputable def maureyDensity {Ω ι : Type*} [MeasurableSpace Ω] (p : ℝ)
    (μ : Measure Ω) {q : ℝ≥0∞} [Fintype ι] (x : ι → Lp ℝ q μ) (ω : Ω) : ℝ :=
  maxAbsFn x ω ^ p / ∫ θ, maxAbsFn x θ ^ p ∂μ

/-- Definitional unfolding of `maureyDensity`. -/
theorem maureyDensity_def {Ω ι : Type*} [MeasurableSpace Ω] (p : ℝ) (μ : Measure Ω)
    {q : ℝ≥0∞} [Fintype ι] (x : ι → Lp ℝ q μ) :
    maureyDensity p μ x = fun ω ↦ maxAbsFn x ω ^ p / ∫ θ, maxAbsFn x θ ^ p ∂μ := rfl

@[simp, grind =]
theorem maureyDensity_apply {Ω ι : Type*} [MeasurableSpace Ω] (p : ℝ) (μ : Measure Ω)
    {q : ℝ≥0∞} [Fintype ι] (x : ι → Lp ℝ q μ) (ω : Ω) :
    maureyDensity p μ x ω = maxAbsFn x ω ^ p / ∫ θ, maxAbsFn x θ ^ p ∂μ := rfl

/-- `maureyDensity` is everywhere nonnegative. -/
theorem maureyDensity_nonneg {Ω ι : Type*} [MeasurableSpace Ω] (p : ℝ) (μ : Measure Ω)
    {q : ℝ≥0∞} [Fintype ι] (x : ι → Lp ℝ q μ) (ω : Ω) : 0 ≤ maureyDensity p μ x ω :=
  div_nonneg (Real.rpow_nonneg (maxAbsFn_nonneg x ω) p)
    (integral_nonneg fun θ ↦ Real.rpow_nonneg (maxAbsFn_nonneg x θ) p)

/-- `maureyDensity p μ x` is measurable. -/
theorem measurable_maureyDensity {Ω ι : Type*} [MeasurableSpace Ω] (p : ℝ) (μ : Measure Ω)
    {q : ℝ≥0∞} [Fintype ι] (x : ι → Lp ℝ q μ) : Measurable (maureyDensity p μ x) := by
  have hfun : maureyDensity p μ x =
      fun ω ↦ maxAbsFn x ω ^ p / ∫ θ, maxAbsFn x θ ^ p ∂μ := rfl
  rw [hfun]
  exact ((measurable_maxAbsFn x).pow_const p).div_const _

/-- For `0 < p` and `0 < incompressibility x`, `0 < maureyDensity p μ x ω ↔ ω ∈ maureySupport x`.
-/
theorem maureyDensity_pos_iff {Ω ι : Type*} [MeasurableSpace Ω] {p : ℝ} (hp : 0 < p)
    {μ : Measure Ω} [Fintype ι] {x : ι → Lp ℝ (ENNReal.ofReal p) μ}
    (hx : 0 < incompressibility x) (ω : Ω) :
    0 < maureyDensity p μ x ω ↔ ω ∈ maureySupport x := by
  have hden : 0 < ∫ θ, maxAbsFn x θ ^ p ∂μ :=
    (incompressibility_pos_iff_integral_pos hp x).mp hx
  rw [maureyDensity_apply, mem_maureySupport_iff, div_pos_iff_of_pos_right hden]
  exact ⟨fun h ↦ by
    by_contra hle
    have h0 : maxAbsFn x ω = 0 := le_antisymm (not_lt.mp hle) (maxAbsFn_nonneg x ω)
    rw [h0, Real.zero_rpow hp.ne'] at h
    exact lt_irrefl 0 h,
    fun h ↦ Real.rpow_pos_of_pos h p⟩

/-- Off `maureySupport x`, `maureyDensity p μ x ω = 0` for `0 < p`. -/
theorem maureyDensity_eq_zero_of_notMem_maureySupport {Ω ι : Type*} [MeasurableSpace Ω]
    {p : ℝ} (hp : 0 < p) {μ : Measure Ω} {q : ℝ≥0∞} [Fintype ι] {x : ι → Lp ℝ q μ}
    {ω : Ω} (hω : ω ∉ maureySupport x) : maureyDensity p μ x ω = 0 := by
  rw [maureyDensity_apply, maxAbsFn_eq_zero_of_notMem_maureySupport hω,
    Real.zero_rpow hp.ne', zero_div]

/-- For `0 < p`, `maureyDensity p μ x` is `μ`-integrable. -/
theorem integrable_maureyDensity {Ω ι : Type*} [MeasurableSpace Ω] {p : ℝ} (hp : 0 < p)
    (μ : Measure Ω) [Fintype ι] (x : ι → Lp ℝ (ENNReal.ofReal p) μ) :
    Integrable (maureyDensity p μ x) μ := by
  have hfun : maureyDensity p μ x =
      fun ω ↦ maxAbsFn x ω ^ p / ∫ θ, maxAbsFn x θ ^ p ∂μ := rfl
  rw [hfun]
  exact (integrable_maxAbsFn_rpow hp x).div_const _

/-- For `0 < p` and `0 < incompressibility x`, `∫ ω, maureyDensity p μ x ω ∂μ = 1`. -/
theorem integral_maureyDensity {Ω ι : Type*} [MeasurableSpace Ω] {p : ℝ} (hp : 0 < p)
    {μ : Measure Ω} [Fintype ι] {x : ι → Lp ℝ (ENNReal.ofReal p) μ}
    (hx : 0 < incompressibility x) : ∫ ω, maureyDensity p μ x ω ∂μ = 1 := by
  have hden : 0 < ∫ θ, maxAbsFn x θ ^ p ∂μ :=
    (incompressibility_pos_iff_integral_pos hp x).mp hx
  have hfun : maureyDensity p μ x =
      fun ω ↦ maxAbsFn x ω ^ p / ∫ θ, maxAbsFn x θ ^ p ∂μ := rfl
  rw [hfun, integral_div, div_self hden.ne']

/-- For `0 < p` and `0 < incompressibility x`,
`∫⁻ ω, ENNReal.ofReal (maureyDensity p μ x ω) ∂μ = 1`. -/
theorem lintegral_ofReal_maureyDensity {Ω ι : Type*} [MeasurableSpace Ω] {p : ℝ} (hp : 0 < p)
    {μ : Measure Ω} [Fintype ι] {x : ι → Lp ℝ (ENNReal.ofReal p) μ}
    (hx : 0 < incompressibility x) :
    ∫⁻ ω, ENNReal.ofReal (maureyDensity p μ x ω) ∂μ = 1 := by
  have hint := integrable_maureyDensity hp μ x
  rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun ω ↦ maureyDensity_nonneg p μ x ω),
    integral_maureyDensity hp hx, ENNReal.ofReal_one]

/-- Maurey reweighted measure `ν = μ.withDensity (fun ω ↦ ENNReal.ofReal (maureyDensity p μ x ω))`.
-/
@[expose] noncomputable def maureyMeasure {Ω ι : Type*} [MeasurableSpace Ω] (p : ℝ) (μ : Measure Ω)
    {q : ℝ≥0∞} [Fintype ι] (x : ι → Lp ℝ q μ) : Measure Ω :=
  μ.withDensity fun ω ↦ ENNReal.ofReal (maureyDensity p μ x ω)

/-- Definitional unfolding of `maureyMeasure`. -/
theorem maureyMeasure_def {Ω ι : Type*} [MeasurableSpace Ω] (p : ℝ) (μ : Measure Ω)
    {q : ℝ≥0∞} [Fintype ι] (x : ι → Lp ℝ q μ) :
    maureyMeasure p μ x = μ.withDensity fun ω ↦ ENNReal.ofReal (maureyDensity p μ x ω) := rfl

/-- When `0 < p` and `0 < incompressibility x`, `maureyMeasure p μ x` is a probability measure. -/
theorem isProbabilityMeasure_maureyMeasure {Ω ι : Type*} [MeasurableSpace Ω] {p : ℝ}
    (hp : 0 < p) {μ : Measure Ω} [Fintype ι] {x : ι → Lp ℝ (ENNReal.ofReal p) μ}
    (hx : 0 < incompressibility x) : IsProbabilityMeasure (maureyMeasure p μ x) := by
  refine ⟨?_⟩
  rw [maureyMeasure_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  exact lintegral_ofReal_maureyDensity hp hx

/-- Restriction representation: `maureyMeasure p μ x = (μ.restrict V).withDensity ...`. -/
theorem maureyMeasure_eq_withDensity_restrict {Ω ι : Type*} [MeasurableSpace Ω] {p : ℝ}
    (hp : 0 < p) (μ : Measure Ω) {q : ℝ≥0∞} [Fintype ι] (x : ι → Lp ℝ q μ) :
    maureyMeasure p μ x = (μ.restrict (maureySupport x)).withDensity
      fun ω ↦ ENNReal.ofReal (maureyDensity p μ x ω) := by
  have hind : (fun ω ↦ ENNReal.ofReal (maureyDensity p μ x ω)) =
      (maureySupport x).indicator fun ω ↦ ENNReal.ofReal (maureyDensity p μ x ω) := by
    ext ω
    by_cases hω : ω ∈ maureySupport x
    · rw [Set.indicator_of_mem hω]
    · rw [Set.indicator_of_notMem hω, maureyDensity_eq_zero_of_notMem_maureySupport hp hω,
        ENNReal.ofReal_zero]
  conv_lhs =>
    rw [maureyMeasure_def, hind, withDensity_indicator (measurableSet_maureySupport x)]

/-- `maureyMeasure p μ x` is absolutely continuous with respect to `μ.restrict (maureySupport x)`.
-/
theorem maureyMeasure_absolutelyContinuous_restrict {Ω ι : Type*} [MeasurableSpace Ω] {p : ℝ}
    (hp : 0 < p) (μ : Measure Ω) {q : ℝ≥0∞} [Fintype ι] (x : ι → Lp ℝ q μ) :
    maureyMeasure p μ x ≪ μ.restrict (maureySupport x) := by
  rw [maureyMeasure_eq_withDensity_restrict hp μ x]
  exact withDensity_absolutelyContinuous _ _

/-- Pointwise Maurey factorization bound: for all `ω : Ω` and `i : ι`,
`|(x i : Ω → ℝ) ω * maureyDensity p μ x ω ^ (-(1 / p))| ≤ incompressibility x`. -/
theorem abs_mul_maureyDensity_rpow_le {Ω ι : Type*} [MeasurableSpace Ω] {p : ℝ} (hp : 0 < p)
    {μ : Measure Ω} [Fintype ι] {x : ι → Lp ℝ (ENNReal.ofReal p) μ}
    (hx : 0 < incompressibility x) (i : ι) (ω : Ω) :
    |(x i : Ω → ℝ) ω * maureyDensity p μ x ω ^ (-(1 / p))| ≤ incompressibility x := by
  by_cases hω : ω ∈ maureySupport x
  · have hM : 0 < maxAbsFn x ω := (mem_maureySupport_iff x ω).mp hω
    have hf : maureyDensity p μ x ω = (maxAbsFn x ω / incompressibility x) ^ p := by
      rw [maureyDensity_apply, ← incompressibility_rpow_eq_integral hp x,
        Real.div_rpow (maxAbsFn_nonneg x ω) hx.le]
    have hf_rpow : maureyDensity p μ x ω ^ (-(1 / p)) = incompressibility x / maxAbsFn x ω := by
      rw [hf, ← Real.rpow_mul (div_nonneg (maxAbsFn_nonneg x ω) hx.le), mul_neg,
        mul_one_div_cancel hp.ne', Real.rpow_neg_one, inv_div]
    rw [hf_rpow, abs_mul, abs_of_nonneg (div_nonneg hx.le hM.le)]
    calc |(x i : Ω → ℝ) ω| * (incompressibility x / maxAbsFn x ω)
        ≤ maxAbsFn x ω * (incompressibility x / maxAbsFn x ω) :=
          mul_le_mul_of_nonneg_right (abs_apply_le_maxAbsFn x i ω) (div_nonneg hx.le hM.le)
      _ = incompressibility x := mul_div_cancel₀ _ hM.ne'
  · rw [apply_eq_zero_of_notMem_maureySupport hω i, zero_mul, abs_zero]
    exact hx.le

/-- `L_∞(ν)` bound for every `x i` under `ν = maureyMeasure p μ x`. -/
theorem eLpNorm_mul_maureyDensity_rpow_top_le {Ω ι : Type*} [MeasurableSpace Ω] {p : ℝ}
    (hp : 0 < p) {μ : Measure Ω} [Fintype ι] {x : ι → Lp ℝ (ENNReal.ofReal p) μ}
    (hx : 0 < incompressibility x) (i : ι) :
    eLpNorm (fun ω ↦ (x i : Ω → ℝ) ω * maureyDensity p μ x ω ^ (-(1 / p))) ⊤
        (maureyMeasure p μ x) ≤ ENNReal.ofReal (incompressibility x) := by
  have hmeas : AEStronglyMeasurable
      (fun ω ↦ (x i : Ω → ℝ) ω * maureyDensity p μ x ω ^ (-(1 / p))) (maureyMeasure p μ x) :=
    ((Lp.stronglyMeasurable (x i)).measurable.mul
      ((measurable_maureyDensity p μ x).pow_const _)).aestronglyMeasurable
  rw [eLpNorm_exponent_top hmeas]
  refine eLpNormEssSup_le_of_ae_eNorm_bound (ae_of_all _ fun ω ↦ ?_)
  rw [Real.eNorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal (abs_mul_maureyDensity_rpow_le hp hx i ω)

/-- **Maurey Factorization Proposition (`\label{thm:maurey}`, Erratum 1 repaired)**:
for `n : ℕ`, `0 < p`, measure `μ`, and `x : Fin n → Lp ℝ (ENNReal.ofReal p) μ`
satisfying `∃ i, x i ≠ 0`, there exists a measurable nonnegative density `f` supported on
`{ω | ∃ i, (x i : Ω → ℝ) ω ≠ 0}` defining a probability measure `ν = μ.withDensity (ofReal ∘ f)`
such that `‖x_i f^{-1/p}‖_{L_∞(ν)} ≤ incompressibility x` for every `i`. -/
theorem exists_maurey_factorization {n : ℕ} {p : ℝ} (hp : 0 < p) {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (x : Fin n → Lp ℝ (ENNReal.ofReal p) μ) (hx : ∃ i : Fin n, x i ≠ 0) :
    ∃ f : Ω → ℝ, Measurable f ∧ (∀ ω, 0 ≤ f ω) ∧
      (∀ ω, f ω ≠ 0 → ∃ i, (x i : Ω → ℝ) ω ≠ 0) ∧
      let ν := μ.withDensity fun ω ↦ ENNReal.ofReal (f ω)
      IsProbabilityMeasure ν ∧
        ∀ i : Fin n,
          eLpNorm (fun ω ↦ (x i : Ω → ℝ) ω * f ω ^ (-(1 / p))) ⊤ ν ≤
            ENNReal.ofReal (incompressibility x) := by
  have hx_pos : 0 < incompressibility x := (incompressibility_pos_iff_exists_ne_zero hp x).mpr hx
  refine ⟨maureyDensity p μ x, measurable_maureyDensity p μ x, maureyDensity_nonneg p μ x,
    fun ω hf ↦ ?_, isProbabilityMeasure_maureyMeasure hp hx_pos,
    eLpNorm_mul_maureyDensity_rpow_top_le hp hx_pos⟩
  have hpos : 0 < maureyDensity p μ x ω :=
    lt_of_le_of_ne (maureyDensity_nonneg p μ x ω) (Ne.symm hf)
  exact (mem_maureySupport_iff_exists_ne_zero x ω).mp ((maureyDensity_pos_iff hp hx_pos ω).mp hpos)

end MaureyDensityAndMeasure

section RestrictionAndChangeOfMeasure

/-- Linear restriction map `L_p(μ) →ₗ[ℝ] L_p(μ.restrict V)`. -/
@[expose] noncomputable def restrictToLp {Ω : Type*} [MeasurableSpace Ω] (q : ℝ≥0∞)
    (μ : Measure Ω) (V : Set Ω) : Lp ℝ q μ →ₗ[ℝ] Lp ℝ q (μ.restrict V) where
  toFun g := ((Lp.memLp g).restrict V).toLp g
  map_add' g₁ g₂ := by
    apply Lp.ext
    filter_upwards [((Lp.memLp (g₁ + g₂)).restrict V).coeFn_toLp,
      Lp.coeFn_add (((Lp.memLp g₁).restrict V).toLp g₁) (((Lp.memLp g₂).restrict V).toLp g₂),
      ((Lp.memLp g₁).restrict V).coeFn_toLp, ((Lp.memLp g₂).restrict V).coeFn_toLp,
      ae_restrict_of_ae (Lp.coeFn_add g₁ g₂)] with ω h12 hadd h1 h2 hg12
    rw [h12, hg12, hadd]
    simp [h1, h2]
  map_smul' c g := by
    apply Lp.ext
    filter_upwards [((Lp.memLp (c • g)).restrict V).coeFn_toLp,
      Lp.coeFn_smul c (((Lp.memLp g).restrict V).toLp g),
      ((Lp.memLp g).restrict V).coeFn_toLp,
      ae_restrict_of_ae (Lp.coeFn_smul c g)] with ω hcg hsmul hg hgc
    simp only [RingHom.id_apply]
    rw [hcg, hgc, hsmul]
    simp [hg]

/-- Definitional unfolding of `restrictToLp`. -/
theorem restrictToLp_def {Ω : Type*} [MeasurableSpace Ω] (q : ℝ≥0∞) (μ : Measure Ω)
    (V : Set Ω) (g : Lp ℝ q μ) :
    restrictToLp q μ V g = ((Lp.memLp g).restrict V).toLp g := rfl

/-- Almost-everywhere representative of `restrictToLp q μ V g` under `μ.restrict V`. -/
theorem coeFn_restrictToLp {Ω : Type*} [MeasurableSpace Ω] (q : ℝ≥0∞) (μ : Measure Ω)
    (V : Set Ω) (g : Lp ℝ q μ) : (restrictToLp q μ V g : Ω → ℝ) =ᵐ[μ.restrict V] g :=
  ((Lp.memLp g).restrict V).coeFn_toLp

/-- `restrictToLp` is a contraction: `‖restrictToLp q μ V g‖ ≤ ‖g‖`. -/
theorem norm_restrictToLp_le {Ω : Type*} [MeasurableSpace Ω] (q : ℝ≥0∞) (μ : Measure Ω)
    (V : Set Ω) (g : Lp ℝ q μ) : ‖restrictToLp q μ V g‖ ≤ ‖g‖ := by
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (coeFn_restrictToLp q μ V g)]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top g) (eLpNorm_restrict_le (g : Ω → ℝ) q μ V)

/-- If `g` vanishes `μ`-a.e. outside a measurable set `V`, restriction preserves its `L_p` norm. -/
theorem norm_restrictToLp_eq_of_ae_eq_zero {Ω : Type*} [MeasurableSpace Ω] {q : ℝ≥0∞}
    {μ : Measure Ω} {V : Set Ω} (hV : MeasurableSet V) {g : Lp ℝ q μ}
    (hg : ∀ᵐ ω ∂μ, ω ∉ V → (g : Ω → ℝ) ω = 0) :
    ‖restrictToLp q μ V g‖ = ‖g‖ := by
  have hind : V.indicator (g : Ω → ℝ) =ᵐ[μ] g := hg.mono fun ω hω ↦ by
    by_cases hmem : ω ∈ V
    · exact Set.indicator_of_mem hmem _
    · exact (Set.indicator_of_notMem hmem _).trans (hω hmem).symm
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (coeFn_restrictToLp q μ V g),
    ← eLpNorm_indicator_eq_eLpNorm_restrict hV.nullMeasurableSet, eLpNorm_congr_ae hind]

/-- On `V = maureySupport x`, `restrictToLp` preserves pairwise distances `‖x i - x j‖`. -/
theorem norm_restrictToLp_sub_eq {Ω ι : Type*} [MeasurableSpace Ω] {q : ℝ≥0∞} {μ : Measure Ω}
    [Fintype ι] (x : ι → Lp ℝ q μ) (i j : ι) :
    ‖restrictToLp q μ (maureySupport x) (x i) - restrictToLp q μ (maureySupport x) (x j)‖ =
      ‖x i - x j‖ := by
  rw [← map_sub]
  refine norm_restrictToLp_eq_of_ae_eq_zero (measurableSet_maureySupport x) ?_
  filter_upwards [Lp.coeFn_sub (x i) (x j)] with ω hsub hω
  rw [hsub, Pi.sub_apply, apply_eq_zero_of_notMem_maureySupport hω i,
    apply_eq_zero_of_notMem_maureySupport hω j, sub_self]

/-- Pointwise Maurey change-of-measure transformation `g ↦ f ^ (-(1 / p)) * g`. -/
@[expose] noncomputable def maureyTransformFun {Ω ι : Type*} [MeasurableSpace Ω] (p : ℝ)
    (μ : Measure Ω) {q : ℝ≥0∞} [Fintype ι] (x : ι → Lp ℝ q μ) (g : Ω → ℝ) (ω : Ω) : ℝ :=
  maureyDensity p μ x ω ^ (-(1 / p)) * g ω

/-- Definitional unfolding of `maureyTransformFun`. -/
theorem maureyTransformFun_def {Ω ι : Type*} [MeasurableSpace Ω] (p : ℝ) (μ : Measure Ω)
    {q : ℝ≥0∞} [Fintype ι] (x : ι → Lp ℝ q μ) (g : Ω → ℝ) :
    maureyTransformFun p μ x g = fun ω ↦ maureyDensity p μ x ω ^ (-(1 / p)) * g ω := rfl

@[simp, grind =]
theorem maureyTransformFun_apply {Ω ι : Type*} [MeasurableSpace Ω] (p : ℝ) (μ : Measure Ω)
    {q : ℝ≥0∞} [Fintype ι] (x : ι → Lp ℝ q μ) (g : Ω → ℝ) (ω : Ω) :
    maureyTransformFun p μ x g ω = maureyDensity p μ x ω ^ (-(1 / p)) * g ω := rfl

/-- Exact `eLpNorm` isometry for `maureyTransformFun p μ x` from `L_p(V, μ)` to `L_p(ν)`. -/
theorem eLpNorm_maureyTransformFun {Ω ι : Type*} [MeasurableSpace Ω] {p : ℝ} (hp : 0 < p)
    {μ : Measure Ω} [Fintype ι] (x : ι → Lp ℝ (ENNReal.ofReal p) μ)
    (hx : 0 < incompressibility x)
    (g : Lp ℝ (ENNReal.ofReal p) (μ.restrict (maureySupport x))) :
    eLpNorm (maureyTransformFun p μ x g) (ENNReal.ofReal p) (maureyMeasure p μ x) =
      eLpNorm (g : Ω → ℝ) (ENNReal.ofReal p) (μ.restrict (maureySupport x)) := by
  let V := maureySupport x
  let f := maureyDensity p μ x
  let ν := maureyMeasure p μ x
  have hne0 : ENNReal.ofReal p ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hp
  have hmeas_density : Measurable fun ω ↦ ENNReal.ofReal (f ω) :=
    (measurable_maureyDensity p μ x).ennreal_ofReal
  have hmeas_g : Measurable (g : Ω → ℝ) := (Lp.stronglyMeasurable g).measurable
  have hmeas_T : Measurable (maureyTransformFun p μ x g) :=
    ((measurable_maureyDensity p μ x).pow_const _).mul hmeas_g
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hne0 ENNReal.ofReal_ne_top
      hmeas_T.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hne0 ENNReal.ofReal_ne_top hmeas_g.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp.le]
  congr 1
  change ∫⁻ ω, ‖maureyTransformFun p μ x g ω‖ₑ ^ p ∂ν =
    ∫⁻ ω, ‖(g : Ω → ℝ) ω‖ₑ ^ p ∂(μ.restrict V)
  have hν_eq : ν = (μ.restrict V).withDensity fun ω ↦ ENNReal.ofReal (f ω) :=
    maureyMeasure_eq_withDensity_restrict hp μ x
  rw [hν_eq, lintegral_withDensity_eq_lintegral_mul _ hmeas_density
    ((hmeas_T.eNorm).pow_const p)]
  refine lintegral_congr_ae ((ae_restrict_mem (measurableSet_maureySupport x)).mono fun ω hω ↦ ?_)
  have hf_pos : 0 < f ω := (maureyDensity_pos_iff hp hx ω).mpr hω
  have hf_rpow_nn : 0 ≤ f ω ^ (-(1 / p)) := Real.rpow_nonneg hf_pos.le _
  have hmul_enorm : ‖f ω ^ (-(1 / p)) * (g : Ω → ℝ) ω‖ₑ =
      ENNReal.ofReal (f ω ^ (-(1 / p))) * ‖(g : Ω → ℝ) ω‖ₑ := by
    rw [eNorm_mul, Real.eNorm_eq_ofReal_abs, abs_of_nonneg hf_rpow_nn]
  have hpow_inv : ENNReal.ofReal (f ω) * (ENNReal.ofReal (f ω ^ (-(1 / p)))) ^ p = 1 := by
    rw [ENNReal.ofReal_rpow_of_nonneg hf_rpow_nn hp.le, ← Real.rpow_mul hf_pos.le,
      neg_mul, one_div_mul_cancel hp.ne', Real.rpow_neg_one, ENNReal.ofReal_inv_of_pos hf_pos]
    exact ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hf_pos).ne' ENNReal.ofReal_ne_top
  simp only [Pi.mul_apply, maureyTransformFun_apply]
  rw [hmul_enorm, ENNReal.mul_rpow_of_nonneg _ _ hp.le, ← mul_assoc, hpow_inv, one_mul]

/-- Every `g ∈ L_p(V, μ)` maps into `MemLp _ p ν` via `maureyTransformFun`. -/
theorem memLp_maureyTransformFun {Ω ι : Type*} [MeasurableSpace Ω] {p : ℝ} (hp : 0 < p)
    {μ : Measure Ω} [Fintype ι] (x : ι → Lp ℝ (ENNReal.ofReal p) μ)
    (hx : 0 < incompressibility x)
    (g : Lp ℝ (ENNReal.ofReal p) (μ.restrict (maureySupport x))) :
    MemLp (maureyTransformFun p μ x g) (ENNReal.ofReal p) (maureyMeasure p μ x) := by
  rw [MemLp, eLpNorm_maureyTransformFun hp x hx g]
  exact Lp.eLpNorm_lt_top g

/-- Linear change-of-measure operator `T : L_p(V, μ) →ₗ[ℝ] L_p(Ω, ν)` (`L411`). -/
@[expose] noncomputable def maureyLinearMap (p : ℝ) (hp : 0 < p) {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [Fintype ι] (x : ι → Lp ℝ (ENNReal.ofReal p) μ)
    (hx : 0 < incompressibility x) :
    Lp ℝ (ENNReal.ofReal p) (μ.restrict (maureySupport x)) →ₗ[ℝ]
      Lp ℝ (ENNReal.ofReal p) (maureyMeasure p μ x) where
  toFun g := (memLp_maureyTransformFun hp x hx g).toLp (maureyTransformFun p μ x g)
  map_add' g₁ g₂ := by
    apply Lp.ext
    have hac := maureyMeasure_absolutelyContinuous_restrict hp μ x
    filter_upwards [(memLp_maureyTransformFun hp x hx (g₁ + g₂)).coeFn_toLp,
      Lp.coeFn_add ((memLp_maureyTransformFun hp x hx g₁).toLp _)
        ((memLp_maureyTransformFun hp x hx g₂).toLp _),
      (memLp_maureyTransformFun hp x hx g₁).coeFn_toLp,
      (memLp_maureyTransformFun hp x hx g₂).coeFn_toLp,
      hac (Lp.coeFn_add g₁ g₂)] with ω h12 hadd h1 h2 hg12
    rw [h12, maureyTransformFun_apply, hg12, Pi.add_apply, mul_add, hadd, Pi.add_apply, h1, h2,
      maureyTransformFun_apply, maureyTransformFun_apply]
  map_smul' c g := by
    apply Lp.ext
    have hac := maureyMeasure_absolutelyContinuous_restrict hp μ x
    filter_upwards [(memLp_maureyTransformFun hp x hx (c • g)).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_maureyTransformFun hp x hx g).toLp _),
      (memLp_maureyTransformFun hp x hx g).coeFn_toLp,
      hac (Lp.coeFn_smul c g)] with ω hcg hsmul hg hgc
    simp only [RingHom.id_apply]
    rw [hcg, maureyTransformFun_apply, hgc, Pi.smul_apply, smul_eq_mul, hsmul, Pi.smul_apply,
      smul_eq_mul, hg, maureyTransformFun_apply]
    ring

/-- Definitional unfolding of `maureyLinearMap`. -/
theorem maureyLinearMap_def (p : ℝ) (hp : 0 < p) {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [Fintype ι] (x : ι → Lp ℝ (ENNReal.ofReal p) μ)
    (hx : 0 < incompressibility x)
    (g : Lp ℝ (ENNReal.ofReal p) (μ.restrict (maureySupport x))) :
    maureyLinearMap p hp μ x hx g =
      (memLp_maureyTransformFun hp x hx g).toLp (maureyTransformFun p μ x g) := rfl

/-- Almost-everywhere formula for `maureyLinearMap p hp μ x hx g` under `maureyMeasure p μ x`. -/
theorem coeFn_maureyLinearMap (p : ℝ) (hp : 0 < p) {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [Fintype ι] (x : ι → Lp ℝ (ENNReal.ofReal p) μ)
    (hx : 0 < incompressibility x)
    (g : Lp ℝ (ENNReal.ofReal p) (μ.restrict (maureySupport x))) :
    (maureyLinearMap p hp μ x hx g : Ω → ℝ) =ᵐ[maureyMeasure p μ x] maureyTransformFun p μ x g :=
  (memLp_maureyTransformFun hp x hx g).coeFn_toLp

/-- `maureyLinearMap p hp μ x hx` is an exact isometry `L_p(V, μ) → L_p(Ω, ν)`. -/
theorem norm_maureyLinearMap (p : ℝ) (hp : 0 < p) {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [Fintype ι] (x : ι → Lp ℝ (ENNReal.ofReal p) μ)
    (hx : 0 < incompressibility x)
    (g : Lp ℝ (ENNReal.ofReal p) (μ.restrict (maureySupport x))) :
    ‖maureyLinearMap p hp μ x hx g‖ = ‖g‖ := by
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (coeFn_maureyLinearMap p hp μ x hx g),
    eLpNorm_maureyTransformFun hp x hx g]

/-- For each `i : ι`, `maureyLinearMap ... (restrictToLp ... (x i))` has `L_∞(ν)` norm bounded by
`incompressibility x`. -/
theorem eLpNorm_maureyLinearMap_restrict_top_le (p : ℝ) (hp : 0 < p) {Ω ι : Type*}
    [MeasurableSpace Ω] (μ : Measure Ω) [Fintype ι] (x : ι → Lp ℝ (ENNReal.ofReal p) μ)
    (hx : 0 < incompressibility x) (i : ι) :
    eLpNorm (maureyLinearMap p hp μ x hx
        (restrictToLp (ENNReal.ofReal p) μ (maureySupport x) (x i)) : Ω → ℝ)
        ⊤ (maureyMeasure p μ x) ≤ ENNReal.ofReal (incompressibility x) := by
  have hac := maureyMeasure_absolutelyContinuous_restrict hp μ x
  have hae : (maureyLinearMap p hp μ x hx
      (restrictToLp (ENNReal.ofReal p) μ (maureySupport x) (x i)) : Ω → ℝ) =ᵐ[maureyMeasure p μ x]
      fun ω ↦ (x i : Ω → ℝ) ω * maureyDensity p μ x ω ^ (-(1 / p)) := by
    filter_upwards [coeFn_maureyLinearMap p hp μ x hx _,
      hac (coeFn_restrictToLp (ENNReal.ofReal p) μ (maureySupport x) (x i))] with ω hT hR
    rw [hT, maureyTransformFun_apply, hR, mul_comm]
  rw [eLpNorm_congr_ae hae]
  exact eLpNorm_mul_maureyDensity_rpow_top_le hp hx i

end RestrictionAndChangeOfMeasure

section MainTheorems

private lemma exists_maurey_bridge {p : ℝ} (hp : 1 ≤ p) {n : ℕ} {K : ℝ}
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (x : Fin n → Lp ℝ (ENNReal.ofReal p) μ) (hx : IsIncompressible K x) :
    ∃ (ν : Measure Ω) (_ : IsProbabilityMeasure ν)
      (T : Lp ℝ (ENNReal.ofReal p) (μ.restrict (maureySupport x)) →ₗ[ℝ]
        Lp ℝ (ENNReal.ofReal p) ν),
      (∀ g, ‖T g‖ = ‖g‖) ∧
      (∀ i, eLpNorm (T (restrictToLp (ENNReal.ofReal p) μ (maureySupport x) (x i)) : Ω → ℝ)
        ⊤ ν ≤ ENNReal.ofReal K) ∧
      (∀ i j, ‖T (restrictToLp (ENNReal.ofReal p) μ (maureySupport x) (x i)) -
        T (restrictToLp (ENNReal.ofReal p) μ (maureySupport x) (x j))‖ = ‖x i - x j‖) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hfact : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  rcases (incompressibility_nonneg x).eq_or_lt with hx0 | hx_pos
  · have hzero : μ.restrict (maureySupport x) = 0 :=
      restrict_maureySupport_eq_zero_of_incompressibility_eq_zero hp0 hx0.symm
    have hzero_el : ∀ {ν : Measure Ω} (f : Lp ℝ (ENNReal.ofReal p) ν),
        ν = 0 → eLpNorm (f : Ω → ℝ) (ENNReal.ofReal p) ν = 0 := by
      rintro ν f rfl
      exact eLpNorm_measure_zero
    refine ⟨μ, inferInstance, 0, fun g ↦ ?_, fun i ↦ ?_, fun i j ↦ ?_⟩
    · have hnorm_g : ‖g‖ = 0 := by
        rw [Lp.norm_def, hzero_el g hzero, ENNReal.toReal_zero]
      simp [hnorm_g]
    · simp only [LinearMap.zero_apply]
      rw [eLpNorm_congr_ae (Lp.coeFn_zero ℝ (ENNReal.ofReal p) μ), eLpNorm_zero]
      exact zero_le
    · simp only [LinearMap.zero_apply, sub_self, norm_zero]
      have hxi0 : ‖x i‖ ≤ 0 := by linarith [norm_le_incompressibility x i]
      have hxj0 : ‖x j‖ ≤ 0 := by linarith [norm_le_incompressibility x j]
      have hsub : ‖x i - x j‖ ≤ 0 := (norm_sub_le (x i) (x j)).trans (by linarith)
      exact (le_antisymm hsub (norm_nonneg _)).symm
  · have hprob := isProbabilityMeasure_maureyMeasure hp0 hx_pos
    let T := maureyLinearMap p hp0 μ x hx_pos
    refine ⟨maureyMeasure p μ x, hprob, T, norm_maureyLinearMap p hp0 μ x hx_pos, fun i ↦ ?_,
      fun i j ↦ ?_⟩
    · exact (eLpNorm_maureyLinearMap_restrict_top_le p hp0 μ x hx_pos i).trans
        (ENNReal.ofReal_le_ofReal ((isIncompressible_iff K x).mp hx))
    · rw [← map_sub, norm_maureyLinearMap p hp0 μ x hx_pos, norm_restrictToLp_sub_eq]

/-- **Constructive Greedy Algorithm**: given `p ∈ [1, ∞)`, `K > 0`, a
`K`-incompressible family `x : Fin n → L_p(μ)`, and `ε ∈ (0, 1)`, constructs the Maurey
probability measure `ν`, the linear isometry `T : L_p(V, μ) →ₗ[ℝ] L_p(ν)`, a finite `ν`-positive
partition `A`, and greedy cell-average outputs `y i = cellAvgOp p hp ν S (T (x i|_V))`
using `PiLp.greedyTopIndices` satisfying the `(ε, p)`-isometry bound. -/
theorem exists_greedy_maurey_lp_epsIsometric (p : ℝ) (hp : 1 ≤ p) {n : ℕ} {K : ℝ} (hK : 0 < K)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (x : Fin n → Lp ℝ (ENNReal.ofReal p) μ) (hx : IsIncompressible K x)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ (ν : Measure Ω) (_ : IsProbabilityMeasure ν)
      (T : Lp ℝ (ENNReal.ofReal p) (μ.restrict (maureySupport x)) →ₗ[ℝ]
        Lp ℝ (ENNReal.ofReal p) ν)
      (d : ℕ) (m : ℕ) (_ : NeZero m) (A : Fin m → Set Ω)
      (t : Fin m → PiLp ∞ (fun _ : Fin (n.choose 2) ↦ ℝ))
      (z : PiLp ∞ (fun _ : Fin (n.choose 2) ↦ ℝ)),
      (∀ g, ‖T g‖ = ‖g‖) ∧
      (d : ℝ) ≤ 32 * Real.exp 1 ^ 2 * (2 * K) ^ (2 * p) * Real.log n / ε ^ 2 ∧
      (∀ k, MeasurableSet (A k) ∧ 0 < ν.real (A k)) ∧
      (∀ k, t k = lpDistVec p ν fun i ↦
        (memLp_const (⨍ ω in A k,
          (T (restrictToLp (ENNReal.ofReal p) μ (maureySupport x) (x i)) : Ω → ℝ) ω
            ∂ν)).toLp _) ∧
      z = ∑ k : Fin m, ν.real (A k) • t k ∧
      let S : Fin d → Set Ω := fun s ↦ A (PiLp.greedyTopIndices t z d s)
      let y : Fin n → PiLp (ENNReal.ofReal p) (fun _ : Fin d ↦ ℝ) :=
        fun i ↦ cellAvgOp p hp ν S
          (T (restrictToLp (ENNReal.ofReal p) μ (maureySupport x) (x i)))
      ∀ i j : Fin n, ‖x i - x j‖ ^ p - ε ≤ ‖y i - y j‖ ^ p ∧
        ‖y i - y j‖ ^ p ≤ ‖x i - x j‖ ^ p + ε := by
  obtain ⟨ν, hprob, T, hT_iso, hT_top, hT_dist⟩ := exists_maurey_bridge hp μ x hx
  let w : Fin n → Lp ℝ (ENNReal.ofReal p) ν :=
    fun i ↦ T (restrictToLp (ENNReal.ofReal p) μ (maureySupport x) (x i))
  obtain ⟨d, m, hm_nz, A, t, z, hd, hA_spec, ht_eq, hz_eq, hdist⟩ :=
    exists_greedy_cellAvg_lp_epsIsometric p hp ν w hK.le hT_top hε0 hε1
  refine ⟨ν, hprob, T, d, m, hm_nz, A, t, z, hT_iso, hd, hA_spec, ht_eq, hz_eq, fun i j ↦ ?_⟩
  simpa [w, hT_dist i j] using hdist i j

/-- **Linear Factorization Remark (`\label{rem:mapislinear}` & `\label{eq:operS}`, Erratum 2a–2b
repaired)**: the embedded points arise via a composite linear operator
`L = (cellAvgOp p hp ν S).comp (T.comp (restrictToLp ...)) : L_p(μ) →ₗ[ℝ] ℓ_p^d`, where
`cellAvgOp` averages over `ν` with `1 / ν(S s)` normalization and without requiring pairwise
disjointness of `S₁, ..., S_d`. -/
theorem exists_maurey_linear_factorization (p : ℝ) (hp : 1 ≤ p) {n : ℕ} {K : ℝ} (hK : 0 < K)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (x : Fin n → Lp ℝ (ENNReal.ofReal p) μ) (hx : IsIncompressible K x)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ (ν : Measure Ω) (_ : IsProbabilityMeasure ν)
      (T : Lp ℝ (ENNReal.ofReal p) (μ.restrict (maureySupport x)) →ₗ[ℝ]
        Lp ℝ (ENNReal.ofReal p) ν)
      (d : ℕ) (S : Fin d → Set Ω)
      (L : Lp ℝ (ENNReal.ofReal p) μ →ₗ[ℝ] PiLp (ENNReal.ofReal p) (fun _ : Fin d ↦ ℝ)),
      (∀ g, ‖T g‖ = ‖g‖) ∧
      (d : ℝ) ≤ 32 * Real.exp 1 ^ 2 * (2 * K) ^ (2 * p) * Real.log n / ε ^ 2 ∧
      (∀ s, MeasurableSet (S s) ∧ 0 < ν.real (S s)) ∧
      L = (cellAvgOp p hp ν S).comp
        (T.comp (restrictToLp (ENNReal.ofReal p) μ (maureySupport x))) ∧
      ∀ i j : Fin n, ‖x i - x j‖ ^ p - ε ≤ ‖L (x i) - L (x j)‖ ^ p ∧
        ‖L (x i) - L (x j)‖ ^ p ≤ ‖x i - x j‖ ^ p + ε := by
  obtain ⟨ν, hprob, T, d, m, hm_nz, A, t, z, hT_iso, hd, hA_spec, _, _, hdist⟩ :=
    exists_greedy_maurey_lp_epsIsometric p hp hK μ x hx hε0 hε1
  let S : Fin d → Set Ω := fun s ↦ A (PiLp.greedyTopIndices t z d s)
  let L : Lp ℝ (ENNReal.ofReal p) μ →ₗ[ℝ] PiLp (ENNReal.ofReal p) (fun _ : Fin d ↦ ℝ) :=
    (cellAvgOp p hp ν S).comp (T.comp (restrictToLp (ENNReal.ofReal p) μ (maureySupport x)))
  exact ⟨ν, hprob, T, d, S, L, hT_iso, hd, fun s ↦ hA_spec _, rfl, hdist⟩

/-- **Main Theorem**: for `p ∈ [1, ∞)`, `K > 0`, a
`K`-incompressible family `x : Fin n → L_p(μ)` on a probability space, and `ε ∈ (0, 1)`, there
exists `d ≤ 32 e² (2K)^{2p} log n / ε²` and points `y₁, ..., yₙ ∈ ℓ_p^d` satisfying
`‖x_i - x_j‖^p - ε ≤ ‖y_i - y_j‖^p ≤ ‖x_i - x_j‖^p + ε`. -/
theorem exists_lp_epsIsometric_of_isIncompressible (p : ℝ) (hp : 1 ≤ p) {n : ℕ} {K : ℝ}
    (hK : 0 < K) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (x : Fin n → Lp ℝ (ENNReal.ofReal p) μ) (hx : IsIncompressible K x)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ (d : ℕ) (y : Fin n → PiLp (ENNReal.ofReal p) (fun _ : Fin d ↦ ℝ)),
      (d : ℝ) ≤ 32 * Real.exp 1 ^ 2 * (2 * K) ^ (2 * p) * Real.log n / ε ^ 2 ∧
      ∀ i j : Fin n, ‖x i - x j‖ ^ p - ε ≤ ‖y i - y j‖ ^ p ∧
        ‖y i - y j‖ ^ p ≤ ‖x i - x j‖ ^ p + ε := by
  obtain ⟨_, _, _, d, _, L, _, hd, _, _, hdist⟩ :=
    exists_maurey_linear_factorization p hp hK μ x hx hε0 hε1
  exact ⟨d, fun i ↦ L (x i), hd, hdist⟩

/-- **Additive `ε ^ (1 / p)`-Isometric Corollary (Sec. 1.2, `L148`)**: for `p ∈ [1, ∞)` and any
`K`-incompressible tuple `x : Fin n → L_p(μ)`, there exists `d ≤ 32 e² (2K)^{2p} log n / ε²` and
`y : Fin n → ℓ_p^d` satisfying `|‖y i - y j‖ - ‖x i - x j‖| ≤ ε ^ (1 / p)`. -/
theorem exists_lp_epsIsometric_one_of_isIncompressible (p : ℝ) (hp : 1 ≤ p) {n : ℕ} {K : ℝ}
    (hK : 0 < K) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (x : Fin n → Lp ℝ (ENNReal.ofReal p) μ) (hx : IsIncompressible K x)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ (d : ℕ) (y : Fin n → PiLp (ENNReal.ofReal p) (fun _ : Fin d ↦ ℝ)),
      (d : ℝ) ≤ 32 * Real.exp 1 ^ 2 * (2 * K) ^ (2 * p) * Real.log n / ε ^ 2 ∧
      ∀ i j : Fin n, ‖x i - x j‖ - ε ^ (1 / p) ≤ ‖y i - y j‖ ∧
        ‖y i - y j‖ ≤ ‖x i - x j‖ + ε ^ (1 / p) := by
  obtain ⟨d, y, hd, hdist⟩ := exists_lp_epsIsometric_of_isIncompressible p hp hK μ x hx hε0 hε1
  have hfact : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  refine ⟨d, y, hd, fun i j ↦ ?_⟩
  obtain ⟨hlo, hhi⟩ := hdist i j
  have habs_pow : |‖y i - y j‖ ^ p - ‖x i - x j‖ ^ p| ≤ ε :=
    abs_sub_le_iff.mpr ⟨sub_le_iff_le_add'.mpr hhi, sub_le_iff_le_add'.mpr (by linarith)⟩
  have habs : |‖y i - y j‖ - ‖x i - x j‖| ≤ ε ^ (1 / p) :=
    (abs_sub_le_abs_rpow_sub_rpow_rpow hp (norm_nonneg _) (norm_nonneg _)).trans <|
      Real.rpow_le_rpow (abs_nonneg _) habs_pow (one_div_nonneg.mpr (zero_le_one.trans hp))
  obtain ⟨h1, h2⟩ := abs_sub_le_iff.mp habs
  exact ⟨by linarith, by linarith⟩

/-- **`IsEpsIsometricEmbedding` Version on Finite Subsets (Sec. 1.2, `L148`)**: every
`K`-incompressible finite subset `S ⊆ L_p(μ)` admits an `(ε ^ (1 / p), 1)`-isometric embedding
into `ℓ_p^d` with `d ≤ 32 e² (2K)^{2p} log S.card / ε²`. -/
theorem exists_isEpsIsometricEmbedding_finset_of_isIncompressible (p : ℝ)
    [Fact (1 ≤ ENNReal.ofReal p)] {K : ℝ} (hK : 0 < K) {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (S : Finset (Lp ℝ (ENNReal.ofReal p) μ))
    (hS : IsIncompressible K (fun u : S ↦ (u : Lp ℝ (ENNReal.ofReal p) μ)))
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ (d : ℕ) (f : S → PiLp (ENNReal.ofReal p) (fun _ : Fin d ↦ ℝ)),
      (d : ℝ) ≤ 32 * Real.exp 1 ^ 2 * (2 * K) ^ (2 * p) * Real.log S.card / ε ^ 2 ∧
      IsEpsIsometricEmbedding (ε ^ (1 / p)) 1 f := by
  have hp : 1 ≤ p := ENNReal.one_le_ofReal.mp Fact.out
  let e : S ≃ Fin S.card := Fintype.equivFinOfCardEq (Fintype.card_coe S)
  let x : Fin S.card → Lp ℝ (ENNReal.ofReal p) μ := fun i ↦ (e.symm i : Lp ℝ (ENNReal.ofReal p) μ)
  have hx_inc : IsIncompressible K x := by
    have hfun : maxAbsFn x = maxAbsFn fun u : S ↦ (u : Lp ℝ (ENNReal.ofReal p) μ) := by
      ext ω
      rw [maxAbsFn_apply, maxAbsFn_apply]
      have hsup : Finset.univ.sup (fun i : Fin S.card ↦ ‖(x i : Ω → ℝ) ω‖₊) =
          Finset.univ.sup (fun u : S ↦ ‖((u : Lp ℝ (ENNReal.ofReal p) μ) : Ω → ℝ) ω‖₊) := by
        apply le_antisymm
        · refine Finset.sup_le fun i _ ↦ ?_
          exact Finset.le_sup (f := fun u : S ↦ ‖((u : Lp ℝ (ENNReal.ofReal p) μ) : Ω → ℝ) ω‖₊)
            (Finset.mem_univ (e.symm i))
        · refine Finset.sup_le fun u _ ↦ ?_
          have h1 := Finset.le_sup (f := fun i : Fin S.card ↦ ‖(x i : Ω → ℝ) ω‖₊)
            (Finset.mem_univ (e u))
          simpa [x] using h1
      rw [hsup]
    rw [isIncompressible_iff, incompressibility_def, hfun, ← incompressibility_def]
    exact (isIncompressible_iff K _).mp hS
  obtain ⟨d, y, hd, hdist⟩ :=
    exists_lp_epsIsometric_of_isIncompressible p hp hK μ x hx_inc hε0 hε1
  refine ⟨d, fun u ↦ y (e u), hd, isEpsIsometricEmbedding_one_of_rpow hp <|
    (isEpsIsometricEmbedding_iff _ _ _).mpr fun u v ↦ ?_⟩
  simpa [dist_eq_norm, Subtype.dist_eq, x] using hdist (e u) (e v)

end MainTheorems

section Witnesses

private noncomputable abbrev witnessMu : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)

private noncomputable abbrev witnessA0 : Set ℝ := Set.Ioc 0 (1 / 4)

private noncomputable abbrev witnessA1 : Set ℝ := Set.Ioc (1 / 4) 1

private lemma witnessA0_sub : witnessA0 ⊆ Set.Ioc 0 1 :=
  fun _ ht ↦ ⟨ht.1, ht.2.trans (by norm_num)⟩

private lemma witnessA1_sub : witnessA1 ⊆ Set.Ioc 0 1 :=
  fun _ ht ↦ ⟨lt_trans (by norm_num) ht.1, ht.2⟩

private lemma witness_disj : Disjoint witnessA0 witnessA1 :=
  Set.disjoint_left.mpr fun _ ht0 ht1 ↦ absurd ht1.1 (not_lt.mpr ht0.2)

private noncomputable def witnessG0 : ℝ → ℝ :=
  witnessA0.indicator fun t ↦ t ^ (-(1 / 6 : ℝ))

private noncomputable def witnessG1 : ℝ → ℝ :=
  witnessA1.indicator fun _ ↦ 1

private instance : IsProbabilityMeasure witnessMu := by
  refine ⟨?_⟩
  simp [Measure.restrict_apply MeasurableSet.univ]

private lemma integrableOn_rpow_neg_half_Ioc :
    IntegrableOn (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ))) witnessA0 volume := by
  have hi : IntervalIntegrable (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ))) volume 0 (1 / 4) :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2))
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 4)).mp hi

private lemma setIntegral_rpow_neg_half_Ioc :
    ∫ t in witnessA0, t ^ (-(1 / 2 : ℝ)) = 1 := by
  have hi := _root_.integral_rpow (a := (0 : ℝ)) (b := 1 / 4) (r := -(1 / 2 : ℝ))
    (Or.inl (by norm_num))
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 4)] at hi
  rw [hi]
  have h0 : (0 : ℝ) ^ (-(1 / 2 : ℝ) + 1) = 0 := Real.zero_rpow (by norm_num)
  have h14 : (1 / 4 : ℝ) ^ (-(1 / 2 : ℝ) + 1) = 1 / 2 := by
    rw [show (-(1 / 2 : ℝ) + 1) = 1 / (2 : ℝ) by norm_num, ← Real.sqrt_eq_rpow,
      show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h14, h0]
  norm_num

private lemma witnessG0_pow3 (t : ℝ) :
    ‖witnessG0 t‖ ^ (3 : ℝ) = witnessA0.indicator (fun u ↦ u ^ (-(1 / 2 : ℝ))) t := by
  by_cases ht : t ∈ witnessA0
  · have ht_nn : 0 ≤ t := ht.1.le
    rw [witnessG0, Set.indicator_of_mem ht, Set.indicator_of_mem ht,
      Real.norm_of_nonneg (Real.rpow_nonneg ht_nn _), ← Real.rpow_mul ht_nn]
    congr 1; norm_num
  · rw [witnessG0, Set.indicator_of_notMem ht, Set.indicator_of_notMem ht, norm_zero,
      Real.zero_rpow (by norm_num)]

private lemma witnessG0_memLp : MemLp witnessG0 (ENNReal.ofReal 3) witnessMu := by
  have hmeas : Measurable witnessG0 :=
    (measurable_id.pow_const (-(1 / 6 : ℝ))).indicator measurableSet_Ioc
  have hint : Integrable (fun t ↦ ‖witnessG0 t‖ ^ (ENNReal.ofReal 3).toReal) witnessMu := by
    rw [ENNReal.toReal_ofReal (by norm_num),
      show (fun t ↦ ‖witnessG0 t‖ ^ (3 : ℝ)) = witnessA0.indicator fun u ↦ u ^ (-(1 / 2 : ℝ))
        from funext witnessG0_pow3,
      integrable_indicator_iff measurableSet_Ioc]
    exact integrableOn_rpow_neg_half_Ioc.mono_measure Measure.restrict_le_self
  exact (integrable_norm_rpow_iff hmeas.aestronglyMeasurable
    (ENNReal.ofReal_ne_zero_iff.mpr (by norm_num)) ENNReal.ofReal_ne_top).mp hint

private lemma witnessG1_memLp : MemLp witnessG1 (ENNReal.ofReal 3) witnessMu := by
  have hmeas : Measurable witnessG1 := measurable_const.indicator measurableSet_Ioc
  refine MemLp.of_bound hmeas.aestronglyMeasurable 1 (ae_of_all _ fun t ↦ ?_)
  by_cases ht : t ∈ witnessA1 <;> simp [witnessG1, ht]

private noncomputable def witnessX : Fin 2 → Lp ℝ (ENNReal.ofReal 3) witnessMu :=
  ![witnessG0_memLp.toLp witnessG0, witnessG1_memLp.toLp witnessG1]

private lemma witnessX_0_ae : (witnessX 0 : ℝ → ℝ) =ᵐ[witnessMu] witnessG0 :=
  witnessG0_memLp.coeFn_toLp

private lemma witnessX_1_ae : (witnessX 1 : ℝ → ℝ) =ᵐ[witnessMu] witnessG1 :=
  witnessG1_memLp.coeFn_toLp

private lemma witness_hint_g0 :
    Integrable (fun t ↦ |witnessG0 t| ^ (3 : ℝ)) witnessMu ∧
      ∫ t, |witnessG0 t| ^ (3 : ℝ) ∂witnessMu = 1 := by
  have hi : Integrable (fun t ↦ |witnessG0 t| ^ (3 : ℝ)) witnessMu := by
    simpa only [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 3), Real.norm_eq_abs] using
      witnessG0_memLp.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr (by norm_num))
        ENNReal.ofReal_ne_top
  have heq : ∫ t, |witnessG0 t| ^ (3 : ℝ) ∂witnessMu = 1 := by
    have hfun : (fun t ↦ |witnessG0 t| ^ (3 : ℝ)) =
        witnessA0.indicator fun u ↦ u ^ (-(1 / 2 : ℝ)) := by
      ext t; rw [← Real.norm_eq_abs, witnessG0_pow3]
    have hμ : witnessMu.restrict witnessA0 = volume.restrict witnessA0 :=
      (Measure.restrict_restrict measurableSet_Ioc).trans
        (by rw [Set.inter_eq_left.mpr witnessA0_sub])
    rw [hfun, integral_indicator measurableSet_Ioc, hμ]
    exact setIntegral_rpow_neg_half_Ioc
  exact ⟨hi, heq⟩

private lemma witness_hint_g1 :
    Integrable (fun t ↦ |witnessG1 t| ^ (3 : ℝ)) witnessMu ∧
      ∫ t, |witnessG1 t| ^ (3 : ℝ) ∂witnessMu = 3 / 4 := by
  have hi : Integrable (fun t ↦ |witnessG1 t| ^ (3 : ℝ)) witnessMu := by
    simpa only [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 3), Real.norm_eq_abs] using
      witnessG1_memLp.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr (by norm_num))
        ENNReal.ofReal_ne_top
  have heq : ∫ t, |witnessG1 t| ^ (3 : ℝ) ∂witnessMu = 3 / 4 := by
    have hfun : (fun t ↦ |witnessG1 t| ^ (3 : ℝ)) = witnessA1.indicator fun _ ↦ (1 : ℝ) := by
      ext t; by_cases ht : t ∈ witnessA1 <;> simp [witnessG1, ht]
    have hμ : witnessMu.restrict witnessA1 = volume.restrict witnessA1 :=
      (Measure.restrict_restrict measurableSet_Ioc).trans
        (by rw [Set.inter_eq_left.mpr witnessA1_sub])
    rw [hfun, integral_indicator measurableSet_Ioc, hμ, setIntegral_const, smul_eq_mul,
      mul_one, measureReal_def, Real.volume_Ioc, ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  exact ⟨hi, heq⟩

private lemma witness_linearIndependent : LinearIndependent ℝ witnessX := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hc' : c 0 • witnessX 0 + c 1 • witnessX 1 = 0 := by
    simpa only [Fin.sum_univ_two] using hc
  have hsum_ae : (fun t : ℝ ↦ c 0 * witnessG0 t + c 1 * witnessG1 t) =ᵐ[witnessMu] 0 := by
    filter_upwards [Lp.eq_zero_iff_ae_eq_zero.mp hc',
      Lp.coeFn_add (c 0 • witnessX 0) (c 1 • witnessX 1),
      Lp.coeFn_smul (c 0) (witnessX 0), Lp.coeFn_smul (c 1) (witnessX 1),
      witnessX_0_ae, witnessX_1_ae] with t h0 hadd hs0 hs1 h0g h1g
    rw [hadd, Pi.add_apply, hs0, hs1, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      h0g, h1g] at h0
    exact h0
  have hdisj_lin : ∀ t : ℝ, |c 0 * witnessG0 t + c 1 * witnessG1 t| ^ (3 : ℝ) =
      |c 0| ^ (3 : ℝ) * |witnessG0 t| ^ (3 : ℝ) + |c 1| ^ (3 : ℝ) * |witnessG1 t| ^ (3 : ℝ) :=
    fun t ↦ by
    by_cases ht0 : t ∈ witnessA0
    · have h10 : witnessG1 t = 0 :=
        Set.indicator_of_notMem (Set.disjoint_left.mp witness_disj ht0) _
      rw [h10, mul_zero, add_zero, abs_zero, Real.zero_rpow (by norm_num), mul_zero, add_zero,
        abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
    · by_cases ht1 : t ∈ witnessA1
      · have h00 : witnessG0 t = 0 := Set.indicator_of_notMem ht0 _
        rw [h00, mul_zero, zero_add, abs_zero, Real.zero_rpow (by norm_num), mul_zero, zero_add,
          abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
      · have h00 : witnessG0 t = 0 := Set.indicator_of_notMem ht0 _
        have h10 : witnessG1 t = 0 := Set.indicator_of_notMem ht1 _
        rw [h00, h10, mul_zero, mul_zero, add_zero, abs_zero, Real.zero_rpow (by norm_num),
          mul_zero, mul_zero, add_zero]
  have hint_zero : ∫ t, |c 0 * witnessG0 t + c 1 * witnessG1 t| ^ (3 : ℝ) ∂witnessMu = 0 :=
    integral_eq_zero_of_ae
      (hsum_ae.mono fun t ht ↦ by simp [ht, Real.zero_rpow (by norm_num : (3 : ℝ) ≠ 0)])
  obtain ⟨hi0, he0⟩ := witness_hint_g0
  obtain ⟨hi1, he1⟩ := witness_hint_g1
  rw [integral_congr_ae (ae_of_all _ hdisj_lin),
    integral_add (hi0.const_mul _) (hi1.const_mul _),
    integral_const_mul, integral_const_mul, he0, he1] at hint_zero
  have h0nn : 0 ≤ |c 0| ^ (3 : ℝ) := Real.rpow_nonneg (abs_nonneg _) _
  have h1nn : 0 ≤ |c 1| ^ (3 : ℝ) := Real.rpow_nonneg (abs_nonneg _) _
  have hkill : ∀ u : ℝ, |u| ^ (3 : ℝ) = 0 → u = 0 := fun u hu ↦ by
    by_contra hne
    have : 0 < |u| ^ (3 : ℝ) := Real.rpow_pos_of_pos (abs_pos.mpr hne) 3
    linarith
  fin_cases i
  · exact hkill (c 0) (by nlinarith)
  · exact hkill (c 1) (by nlinarith)

private lemma witness_eLpNorm_top : eLpNorm (witnessX 0 : ℝ → ℝ) ⊤ witnessMu = ⊤ := by
  by_contra hne
  let M : ℝ := (eLpNorm (witnessX 0 : ℝ → ℝ) ⊤ witnessMu).toReal
  have hM_nn : 0 ≤ M := ENNReal.toReal_nonneg
  have hess : eLpNormEssSup (witnessX 0 : ℝ → ℝ) witnessMu = ENNReal.ofReal M := by
    rw [← eLpNorm_exponent_top (Lp.aestronglyMeasurable _), ENNReal.ofReal_toReal hne]
  let δ : ℝ := min (1 / 4) ((M + 1) ^ (-6 : ℝ)) / 2
  have hMpow_pos : 0 < (M + 1) ^ (-6 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt14 : δ < 1 / 4 := by
    dsimp only [δ]
    linarith [min_le_left (1 / 4 : ℝ) ((M + 1) ^ (-6 : ℝ))]
  have hδ_lt_pow : δ < (M + 1) ^ (-6 : ℝ) := by
    dsimp only [δ]
    linarith [min_le_right (1 / 4 : ℝ) ((M + 1) ^ (-6 : ℝ))]
  let B : Set ℝ := Set.Ioc 0 δ
  have hB_sub : B ⊆ witnessA0 := fun _ ht ↦ ⟨ht.1, ht.2.trans hδ_lt14.le⟩
  have hB_ne0 : witnessMu B ≠ 0 := by
    rw [Measure.restrict_apply measurableSet_Ioc,
      Set.inter_eq_left.mpr (hB_sub.trans witnessA0_sub), Real.volume_Ioc, sub_zero]
    exact (ENNReal.ofReal_pos.mpr hδ_pos).ne'
  have hae_good : ∀ᵐ t ∂witnessMu,
      (witnessX 0 : ℝ → ℝ) t = witnessG0 t ∧ ‖(witnessX 0 : ℝ → ℝ) t‖ₑ ≤ ENNReal.ofReal M :=
    witnessX_0_ae.and (ae_le_eLpNormEssSup.mono fun t ht ↦ ht.trans_eq hess)
  have hex : ∃ t ∈ B,
      (witnessX 0 : ℝ → ℝ) t = witnessG0 t ∧ ‖(witnessX 0 : ℝ → ℝ) t‖ₑ ≤ ENNReal.ofReal M := by
    by_contra hnone
    push Not at hnone
    have hnull : witnessMu {t | ¬ ((witnessX 0 : ℝ → ℝ) t = witnessG0 t ∧
        ‖(witnessX 0 : ℝ → ℝ) t‖ₑ ≤ ENNReal.ofReal M)} = 0 := ae_iff.mp hae_good
    have hsub : B ⊆ {t | ¬ ((witnessX 0 : ℝ → ℝ) t = witnessG0 t ∧
        ‖(witnessX 0 : ℝ → ℝ) t‖ₑ ≤ ENNReal.ofReal M)} :=
      fun t ht hgood ↦ (hnone t ht hgood.1).not_ge hgood.2
    exact hB_ne0 (measure_mono_null hsub hnull)
  rcases hex with ⟨t, htB, htx, htnorm⟩
  rw [htx, witnessG0, Set.indicator_of_mem (hB_sub htB), Real.eNorm_eq_ofReal_abs,
    abs_of_nonneg (Real.rpow_nonneg htB.1.le _), ENNReal.ofReal_le_ofReal_iff hM_nn] at htnorm
  have hlt_pow : t ^ (1 / 6 : ℝ) < ((M + 1) ^ (-6 : ℝ)) ^ (1 / 6 : ℝ) :=
    Real.rpow_lt_rpow htB.1.le (htB.2.trans_lt hδ_lt_pow) (by norm_num)
  have hpow_inv : ((M + 1) ^ (-6 : ℝ)) ^ (1 / 6 : ℝ) = (M + 1)⁻¹ := by
    rw [← Real.rpow_mul (by linarith)]
    norm_num [Real.rpow_neg_one]
  rw [hpow_inv] at hlt_pow
  have hrec : M + 1 < t ^ (-(1 / 6 : ℝ)) := by
    rw [Real.rpow_neg htB.1.le]
    exact (inv_lt_inv₀ (inv_pos.mpr (Real.rpow_pos_of_pos htB.1 _)) (by linarith)).mp
      (by simpa only [inv_inv] using hlt_pow)
  linarith

private lemma witness_sub_norm_rpow : ‖witnessX 0 - witnessX 1‖ ^ (3 : ℝ) = 7 / 4 := by
  rw [Lp.norm_def, memLp_rpow_eq_integral (by norm_num : (0 : ℝ) < 3)
    (Lp.memLp (witnessX 0 - witnessX 1))]
  have hae : (fun t ↦ |((witnessX 0 - witnessX 1 : Lp ℝ (ENNReal.ofReal 3) witnessMu) :
      ℝ → ℝ) t| ^ (3 : ℝ)) =ᵐ[witnessMu]
      fun t ↦ |witnessG0 t| ^ (3 : ℝ) + |witnessG1 t| ^ (3 : ℝ) := by
    filter_upwards [Lp.coeFn_sub (witnessX 0) (witnessX 1), witnessX_0_ae, witnessX_1_ae] with
        t hsub h0g h1g
    rw [hsub, Pi.sub_apply, h0g, h1g]
    by_cases ht0 : t ∈ witnessA0
    · simp [witnessG1, Set.disjoint_left.mp witness_disj ht0]
    · by_cases ht1 : t ∈ witnessA1
      · simp [witnessG0, ht0]
      · simp [witnessG0, witnessG1, ht0, ht1, Real.zero_rpow (by norm_num : (3 : ℝ) ≠ 0)]
  obtain ⟨hi0, he0⟩ := witness_hint_g0
  obtain ⟨hi1, he1⟩ := witness_hint_g1
  rw [integral_congr_ae hae, integral_add hi0 hi1, he0, he1]
  norm_num

private lemma witness_incompressibility_rpow : incompressibility witnessX ^ (3 : ℝ) = 7 / 4 := by
  rw [incompressibility_rpow_eq_integral (by norm_num : (0 : ℝ) < 3) witnessX]
  have hae : (fun t ↦ maxAbsFn witnessX t ^ (3 : ℝ)) =ᵐ[witnessMu]
      fun t ↦ |witnessG0 t| ^ (3 : ℝ) + |witnessG1 t| ^ (3 : ℝ) := by
    filter_upwards [witnessX_0_ae, witnessX_1_ae] with t h0g h1g
    rw [maxAbsFn_apply]
    by_cases ht0 : t ∈ witnessA0
    · have h10 : witnessG1 t = 0 :=
        Set.indicator_of_notMem (Set.disjoint_left.mp witness_disj ht0) _
      have hle0 : ‖witnessG0 t‖₊ ≤
          Finset.univ.sup (fun i : Fin 2 ↦ ‖(witnessX i : ℝ → ℝ) t‖₊) := by
        simpa [h0g] using
          Finset.le_sup (f := fun i : Fin 2 ↦ ‖(witnessX i : ℝ → ℝ) t‖₊) (Finset.mem_univ 0)
      have hsup : Finset.univ.sup (fun i : Fin 2 ↦ ‖(witnessX i : ℝ → ℝ) t‖₊) =
          ‖witnessG0 t‖₊ :=
        le_antisymm (Finset.sup_le fun i _ ↦ by fin_cases i <;> simp [h0g, h1g, h10]) hle0
      rw [hsup, coe_nnNorm, Real.norm_eq_abs, h10, abs_zero,
        Real.zero_rpow (by norm_num : (3 : ℝ) ≠ 0), add_zero]
    · by_cases ht1 : t ∈ witnessA1
      · have h00 : witnessG0 t = 0 := Set.indicator_of_notMem ht0 _
        have hle1 : ‖witnessG1 t‖₊ ≤
            Finset.univ.sup (fun i : Fin 2 ↦ ‖(witnessX i : ℝ → ℝ) t‖₊) := by
          simpa [h1g] using
            Finset.le_sup (f := fun i : Fin 2 ↦ ‖(witnessX i : ℝ → ℝ) t‖₊) (Finset.mem_univ 1)
        have hsup : Finset.univ.sup (fun i : Fin 2 ↦ ‖(witnessX i : ℝ → ℝ) t‖₊) =
            ‖witnessG1 t‖₊ :=
          le_antisymm (Finset.sup_le fun i _ ↦ by fin_cases i <;> simp [h0g, h1g, h00]) hle1
        rw [hsup, coe_nnNorm, Real.norm_eq_abs, h00, abs_zero,
          Real.zero_rpow (by norm_num : (3 : ℝ) ≠ 0), zero_add]
      · have h00 : witnessG0 t = 0 := Set.indicator_of_notMem ht0 _
        have h10 : witnessG1 t = 0 := Set.indicator_of_notMem ht1 _
        have hsup : Finset.univ.sup (fun i : Fin 2 ↦ ‖(witnessX i : ℝ → ℝ) t‖₊) = 0 :=
          le_antisymm (Finset.sup_le fun i _ ↦ by fin_cases i <;> simp [h0g, h1g, h00, h10])
            bot_le
        rw [hsup, NNReal.coe_zero, Real.zero_rpow (by norm_num : (3 : ℝ) ≠ 0), h00, h10,
          abs_zero, Real.zero_rpow (by norm_num : (3 : ℝ) ≠ 0), add_zero]
  obtain ⟨hi0, he0⟩ := witness_hint_g0
  obtain ⟨hi1, he1⟩ := witness_hint_g1
  rw [integral_congr_ae hae, integral_add hi0 hi1, he0, he1]
  norm_num

private lemma witness_isIncompressible : IsIncompressible 2 witnessX := by
  rw [isIncompressible_iff]
  by_contra hlt
  push Not at hlt
  have hpow : (2 : ℝ) ^ (3 : ℝ) < incompressibility witnessX ^ (3 : ℝ) :=
    Real.rpow_lt_rpow (by norm_num) hlt (by norm_num)
  rw [witness_incompressibility_rpow] at hpow
  norm_num at hpow

private lemma witness_pos_of (d : ℕ)
    (y : Fin 2 → PiLp (ENNReal.ofReal 3) (fun _ : Fin d ↦ ℝ))
    (hy_lo : ‖witnessX 0 - witnessX 1‖ ^ (3 : ℝ) - 1 / 4 ≤ ‖y 0 - y 1‖ ^ (3 : ℝ)) :
    0 < d ∧ 0 < ‖y 0 - y 1‖ := by
  have : Fact (1 ≤ ENNReal.ofReal 3) := ⟨by norm_num⟩
  rw [witness_sub_norm_rpow] at hy_lo
  have hy_pos : 0 < ‖y 0 - y 1‖ := by
    by_contra hle
    have h0 : ‖y 0 - y 1‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg (y 0 - y 1))
    rw [h0, Real.zero_rpow (by norm_num)] at hy_lo
    linarith
  have hd_pos : 0 < d := by
    by_contra hd0
    have hd_eq : d = 0 := by omega
    subst hd_eq
    have hsub : y 0 - y 1 = 0 := Subsingleton.elim _ _
    rw [hsub, norm_zero] at hy_pos
    exact lt_irrefl 0 hy_pos
  exact ⟨hd_pos, hy_pos⟩

/-- **Continuous Infinite-Dimensional Unbounded Witness (`L_3((0, 1])`)**:
On `μ₀ = volume.restrict (Set.Ioc (0 : ℝ) 1)` at `p = 3`, `g₀ t = 1_{(0, 1/4]} t ^ (-1/6)` and
`g₁ t = 1_{(1/4, 1]}` satisfy `g₀, g₁ ∈ L_3(μ₀)`, linear independence, unboundedness
`eLpNorm (x 0) ⊤ μ₀ = ⊤` (outside `\label{prop:bounded}`), finite incompressibility
`incompressibility x ^ 3 = 7 / 4` (`IsIncompressible 2 x`), and positive-distance joint
satisfaction of `exists_maurey_linear_factorization` and `exists_greedy_maurey_lp_epsIsometric`
at `K = 2, ε = 1 / 4`. -/
theorem lebesgue_unit_l3_unbounded_incompressible_witness :
    let μ₀ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
    IsProbabilityMeasure μ₀ ∧
    ∃ x : Fin 2 → Lp ℝ (ENNReal.ofReal 3) μ₀,
      LinearIndependent ℝ x ∧
      eLpNorm (x 0 : ℝ → ℝ) ⊤ μ₀ = ⊤ ∧
      incompressibility x ^ (3 : ℝ) = 7 / 4 ∧
      IsIncompressible 2 x ∧
      (∃ (ν : Measure ℝ) (_ : IsProbabilityMeasure ν)
        (T : Lp ℝ (ENNReal.ofReal 3) (μ₀.restrict (maureySupport x)) →ₗ[ℝ]
          Lp ℝ (ENNReal.ofReal 3) ν)
        (d : ℕ) (S : Fin d → Set ℝ)
        (L : Lp ℝ (ENNReal.ofReal 3) μ₀ →ₗ[ℝ] PiLp (ENNReal.ofReal 3) (fun _ : Fin d ↦ ℝ)),
        (∀ g, ‖T g‖ = ‖g‖) ∧
        0 < d ∧
        (d : ℝ) ≤ 32 * Real.exp 1 ^ 2 * (2 * (2 : ℝ)) ^ (2 * (3 : ℝ)) *
          Real.log 2 / (1 / 4) ^ 2 ∧
        (∀ s, MeasurableSet (S s) ∧ 0 < ν.real (S s)) ∧
        L = (cellAvgOp 3 (by norm_num) ν S).comp
          (T.comp (restrictToLp (ENNReal.ofReal 3) μ₀ (maureySupport x))) ∧
        0 < ‖L (x 0) - L (x 1)‖ ∧
        ‖x 0 - x 1‖ ^ (3 : ℝ) - 1 / 4 ≤ ‖L (x 0) - L (x 1)‖ ^ (3 : ℝ) ∧
        ‖L (x 0) - L (x 1)‖ ^ (3 : ℝ) ≤ ‖x 0 - x 1‖ ^ (3 : ℝ) + 1 / 4) ∧
      (∃ (d : ℕ) (m : ℕ) (_ : NeZero m) (A : Fin m → Set ℝ)
        (ν : Measure ℝ) (_ : IsProbabilityMeasure ν)
        (T : Lp ℝ (ENNReal.ofReal 3) (μ₀.restrict (maureySupport x)) →ₗ[ℝ]
          Lp ℝ (ENNReal.ofReal 3) ν)
        (t : Fin m → PiLp ∞ (fun _ : Fin (Nat.choose 2 2) ↦ ℝ))
        (z : PiLp ∞ (fun _ : Fin (Nat.choose 2 2) ↦ ℝ)),
        0 < d ∧
        let S : Fin d → Set ℝ := fun s ↦ A (PiLp.greedyTopIndices t z d s)
        let y : Fin 2 → PiLp (ENNReal.ofReal 3) (fun _ : Fin d ↦ ℝ) :=
          fun i ↦ cellAvgOp 3 (by norm_num) ν S
            (T (restrictToLp (ENNReal.ofReal 3) μ₀ (maureySupport x) (x i)))
        0 < ‖y 0 - y 1‖ ∧
        ‖x 0 - x 1‖ ^ (3 : ℝ) - 1 / 4 ≤ ‖y 0 - y 1‖ ^ (3 : ℝ) ∧
        ‖y 0 - y 1‖ ^ (3 : ℝ) ≤ ‖x 0 - x 1‖ ^ (3 : ℝ) + 1 / 4) := by
  dsimp only
  have : Fact (1 ≤ ENNReal.ofReal 3) := ⟨by norm_num⟩
  obtain ⟨ν₁, hν₁, T₁, d₁, S₁, L₁, hT₁_iso, hd₁_le, hS₁_spec, hL₁_eq, hdist₁⟩ :=
    exists_maurey_linear_factorization 3 (by norm_num) (by norm_num : (0 : ℝ) < 2) witnessMu
      witnessX witness_isIncompressible (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num)
  obtain ⟨hd₁_pos, hy₁_pos⟩ := witness_pos_of d₁ (fun i ↦ L₁ (witnessX i)) (hdist₁ 0 1).1
  obtain ⟨ν₂, hν₂, T₂, d₂, m₂, hm₂_nz, A₂, t₂, z₂, _, _, _, _, _, hdist₂⟩ :=
    exists_greedy_maurey_lp_epsIsometric 3 (by norm_num) (by norm_num : (0 : ℝ) < 2) witnessMu
      witnessX witness_isIncompressible (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num)
  let S₂ : Fin d₂ → Set ℝ := fun s ↦ A₂ (PiLp.greedyTopIndices t₂ z₂ d₂ s)
  let y₂ : Fin 2 → PiLp (ENNReal.ofReal 3) (fun _ : Fin d₂ ↦ ℝ) := fun i ↦
    cellAvgOp 3 (by norm_num) ν₂ S₂
      (T₂ (restrictToLp (ENNReal.ofReal 3) witnessMu (maureySupport witnessX) (witnessX i)))
  obtain ⟨hd₂_pos, hy₂_pos⟩ := witness_pos_of d₂ y₂ (hdist₂ 0 1).1
  refine ⟨inferInstance, witnessX, witness_linearIndependent, witness_eLpNorm_top,
    witness_incompressibility_rpow, witness_isIncompressible,
    ⟨ν₁, hν₁, T₁, d₁, S₁, L₁, hT₁_iso, hd₁_pos, hd₁_le, hS₁_spec, hL₁_eq, hy₁_pos,
      (hdist₁ 0 1).1, (hdist₁ 0 1).2⟩,
    ⟨d₂, m₂, hm₂_nz, A₂, ν₂, hν₂, T₂, t₂, z₂, hd₂_pos, hy₂_pos,
      (hdist₂ 0 1).1, (hdist₂ 0 1).2⟩⟩

end Witnesses

end Papers.arxiv_2109_06602

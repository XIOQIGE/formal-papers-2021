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

public import PaperLib.Analysis.Normed.GreedyMaurey
public import Mathlib.MeasureTheory.Integral.Average
public import Papers.arxiv_2109_06602.EmbeddingDefs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Dimension Reduction in `L_p(μ)` for Uniformly Bounded Vectors

Formalization of the bounded-function half of Section 2.2 (positive cone of `L_p` distance
vectors, cell-averaging operator, partition simple-function approximation,
and the Sampling Remark) of Alexandros Eskenazis, *$\varepsilon$-isometric dimension reduction
for incompressible subsets of $\ell_p$* (`quasi-dimension.tex`).

## Main declarations

- `Papers.arxiv_2109_06602.chooseTwoEquiv`: equivalence between
  `{q : Fin n × Fin n // q.1 < q.2}` and `Fin (n.choose 2)`.
- `Papers.arxiv_2109_06602.lpDistVec`, `Papers.arxiv_2109_06602.lpDistVec_def`,
  `Papers.arxiv_2109_06602.lpDistVec_apply`, `Papers.arxiv_2109_06602.norm_lpDistVec_le`:
  `L_p` distance vector in `ℓ_∞^{n choose 2}` and its norm bound under uniform `L_∞` bounds.
- `Papers.arxiv_2109_06602.IsLpDistVector`, `Papers.arxiv_2109_06602.isLpDistVector_def`,
  `Papers.arxiv_2109_06602.isLpDistVector_iff`, `Papers.arxiv_2109_06602.IsLpDistVector.smul`,
  `Papers.arxiv_2109_06602.IsLpDistVector.convexMix`,
  `Papers.arxiv_2109_06602.convex_isLpDistVector`: positive cone of `L_p` distance vectors and
  convexity.
- `Papers.arxiv_2109_06602.cellAvgOp`, `Papers.arxiv_2109_06602.cellAvgOp_def`,
  `Papers.arxiv_2109_06602.cellAvgOp_apply`,
  `Papers.arxiv_2109_06602.cellAvgOp_apply_of_ae_eq_const`,
  `Papers.arxiv_2109_06602.cellAvgOp_apply_of_eqOn`:
  rescaled cell-averaging linear operator `L_p(ν) →ₗ[ℝ] ℓ_p^d` and sampling identities.
- `Papers.arxiv_2109_06602.exists_cellPartition_lp_approx`: measurable partition simple-function
  approximation with Jensen error control and convex-combination distance identity.
- `Papers.arxiv_2109_06602.exists_greedy_cellAvg_lp_epsIsometric`,
  `Papers.arxiv_2109_06602.exists_cellAvg_lp_epsIsometric`,
  `Papers.arxiv_2109_06602.exists_lp_epsIsometric_of_eLpNorm_top_le`,
  `Papers.arxiv_2109_06602.exists_lp_epsIsometric_of_eLpNorm_top`: greedy cell-average embedding
  and `\label{prop:bounded}` (in both finite-`L` and `[0, ∞]` forms).
- `Papers.arxiv_2109_06602.uniformFinMeasure_four_bounded_witness`: non-degenerate `L_3(μ_4)`
  witness.

## Source correspondence

- `quasi-dimension.tex`:
  - Sec. 2.2 (`L263–278`): `chooseTwoEquiv`, `lpDistVec`,
    `norm_lpDistVec_le`, `IsLpDistVector`, `IsLpDistVector.smul`, `IsLpDistVector.convexMix`,
    `convex_isLpDistVector`.
  - Sec. 2.2 (`L279–316`) & Sec. 2.3 (`L418–424`): `cellAvgOp`,
    `cellAvgOp_apply_of_ae_eq_const`, `cellAvgOp_apply_of_eqOn`,
    `exists_cellPartition_lp_approx`, `exists_greedy_cellAvg_lp_epsIsometric`,
    `exists_cellAvg_lp_epsIsometric`, `exists_lp_epsIsometric_of_eLpNorm_top_le`,
    `exists_lp_epsIsometric_of_eLpNorm_top` (`\label{prop:bounded}` and Sampling Remark).

## Formalization Notes

None.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2109_06602

section Cone

private def pairsLtFinset (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun q : Fin n × Fin n ↦ q.1 < q.2

private lemma card_pairsLtFinset (n : ℕ) : (pairsLtFinset n).card = n.choose 2 := by
  classical
  let P := Finset.powersetCard 2 (Finset.univ : Finset (Fin n))
  have hcardP : P.card = n.choose 2 := by
    simp [P, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [← hcardP]
  refine Finset.card_bij (fun q _ ↦ {q.1, q.2}) ?_ ?_ ?_
  · intro q hq
    exact Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, Finset.card_pair (Finset.mem_filter.mp hq).2.ne⟩
  · intro q₁ hq₁ q₂ hq₂ heq
    have h1 : q₁.1 < q₁.2 := (Finset.mem_filter.mp hq₁).2
    have h2 : q₂.1 < q₂.2 := (Finset.mem_filter.mp hq₂).2
    have hmem1 : q₁.1 ∈ ({q₂.1, q₂.2} : Finset (Fin n)) := by
      rw [← heq]; exact Finset.mem_insert_self _ _
    have hmem2 : q₁.2 ∈ ({q₂.1, q₂.2} : Finset (Fin n)) := by
      rw [← heq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem1 hmem2
    ext <;> rcases hmem1 with h11 | h12 <;> rcases hmem2 with h21 | h22 <;> omega
  · intro s hs
    let iso := s.orderIsoOfFin (Finset.mem_powersetCard.mp hs).2
    refine ⟨((iso 0).1, (iso 1).1),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, iso.strictMono (by decide : (0 : Fin 2) < 1)⟩, ?_⟩
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun h ↦ h.elim (fun hx ↦ hx ▸ (iso 0).2) (fun hx ↦ hx ▸ (iso 1).2), fun hx ↦ ?_⟩
    rcases Fin.exists_fin_two.mp ⟨iso.symm ⟨x, hx⟩, rfl⟩ with h0 | h1
    · exact Or.inl (congrArg Subtype.val (by simpa [h0] using (iso.apply_symm_apply ⟨x, hx⟩).symm))
    · exact Or.inr (congrArg Subtype.val (by simpa [h1] using (iso.apply_symm_apply ⟨x, hx⟩).symm))

/-- Equivalence indexing ordered pairs `{q : Fin n × Fin n // q.1 < q.2}` by `Fin (n.choose 2)`.
-/
noncomputable def chooseTwoEquiv (n : ℕ) : {q : Fin n × Fin n // q.1 < q.2} ≃ Fin (n.choose 2) :=
  (Equiv.subtypeEquivRight fun q ↦ by simp [pairsLtFinset]).trans
    ((pairsLtFinset n).equivFin.trans (finCongr (card_pairsLtFinset n)))

/-- Upper-triangular `L_p` distance vector of `x : Fin n → Lp ℝ (ENNReal.ofReal p) μ` in
`PiLp ∞ (fun _ : Fin (n.choose 2) ↦ ℝ)`. -/
@[expose] noncomputable def lpDistVec {Ω : Type*} [MeasurableSpace Ω] (p : ℝ) (μ : Measure Ω)
    {n : ℕ} (x : Fin n → Lp ℝ (ENNReal.ofReal p) μ) :
    PiLp ∞ (fun _ : Fin (n.choose 2) ↦ ℝ) :=
  WithLp.toLp ∞ fun r : Fin (n.choose 2) ↦
    ‖x ((chooseTwoEquiv n).symm r).1.1 - x ((chooseTwoEquiv n).symm r).1.2‖ ^ p

/-- Definitional unfolding of `lpDistVec`. -/
theorem lpDistVec_def {Ω : Type*} [MeasurableSpace Ω] (p : ℝ) (μ : Measure Ω) {n : ℕ}
    (x : Fin n → Lp ℝ (ENNReal.ofReal p) μ) :
    lpDistVec p μ x = WithLp.toLp ∞ fun r : Fin (n.choose 2) ↦
      ‖x ((chooseTwoEquiv n).symm r).1.1 - x ((chooseTwoEquiv n).symm r).1.2‖ ^ p := rfl

@[simp, grind =]
theorem lpDistVec_apply {Ω : Type*} [MeasurableSpace Ω] (p : ℝ) (μ : Measure Ω) {n : ℕ}
    (x : Fin n → Lp ℝ (ENNReal.ofReal p) μ) (r : Fin (n.choose 2)) :
    lpDistVec p μ x r =
      ‖x ((chooseTwoEquiv n).symm r).1.1 - x ((chooseTwoEquiv n).symm r).1.2‖ ^ p := rfl

private lemma lp_norm_nonneg {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {q : ℝ≥0∞}
    (f : Lp ℝ q μ) : 0 ≤ ‖f‖ := by
  rw [Lp.norm_def]
  exact ENNReal.toReal_nonneg

private lemma lp_norm_le_of_eLpNorm_top_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {p : ℝ} {L : ℝ} (hL : 0 ≤ L)
    {f : Lp ℝ (ENNReal.ofReal p) μ} (hf : eLpNorm (f : Ω → ℝ) ⊤ μ ≤ ENNReal.ofReal L) :
    ‖f‖ ≤ L := by
  have hle : eLpNorm (f : Ω → ℝ) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal L :=
    (eLpNorm_le_eLpNorm_of_exponent_le (le_top : ENNReal.ofReal p ≤ ⊤)).trans hf
  rw [Lp.norm_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq (ENNReal.toReal_ofReal hL)

/-- Under a probability measure `μ` and `1 ≤ p`, if `eLpNorm (x i) ⊤ μ ≤ ENNReal.ofReal L` for
all `i : Fin n`, then `‖lpDistVec p μ x‖ ≤ (2 * L) ^ p`. -/
theorem norm_lpDistVec_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {p : ℝ} (hp : 1 ≤ p) {n : ℕ}
    (x : Fin n → Lp ℝ (ENNReal.ofReal p) μ) {L : ℝ} (hL : 0 ≤ L)
    (hxL : ∀ i, eLpNorm (x i : Ω → ℝ) ⊤ μ ≤ ENNReal.ofReal L) :
    ‖lpDistVec p μ x‖ ≤ (2 * L) ^ p := by
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  have h2L : 0 ≤ (2 * L) ^ p := Real.rpow_nonneg (by linarith) p
  rw [lpDistVec_def, PiLp.norm_toLp, pi_norm_le_iff_of_nonneg h2L]
  intro r
  let i := ((chooseTwoEquiv n).symm r).1.1
  let j := ((chooseTwoEquiv n).symm r).1.2
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  have hdiff : ‖x i - x j‖ ≤ 2 * L := (norm_sub_le (x i) (x j)).trans (by
    linarith [lp_norm_le_of_eLpNorm_top_le hL (hxL i), lp_norm_le_of_eLpNorm_top_le hL (hxL j)])
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
  exact Real.rpow_le_rpow (norm_nonneg _) hdiff hp0

/-- Membership in the positive cone of `L_p` distance vectors in `ℓ_∞^{n choose 2}`. -/
@[expose] def IsLpDistVector.{u} (p : ℝ) (n : ℕ)
    (v : PiLp ∞ (fun _ : Fin (n.choose 2) ↦ ℝ)) : Prop :=
  ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (μ : Measure Ω),
    IsProbabilityMeasure μ ∧ ∃ x : Fin n → Lp ℝ (ENNReal.ofReal p) μ, v = lpDistVec p μ x

/-- Definitional unfolding of `IsLpDistVector`. -/
theorem isLpDistVector_def.{u} (p : ℝ) (n : ℕ)
    (v : PiLp ∞ (fun _ : Fin (n.choose 2) ↦ ℝ)) :
    IsLpDistVector.{u} p n v =
      (∃ (Ω : Type u) (_ : MeasurableSpace Ω) (μ : Measure Ω),
        IsProbabilityMeasure μ ∧ ∃ x : Fin n → Lp ℝ (ENNReal.ofReal p) μ,
          v = lpDistVec p μ x) := rfl

@[simp, grind =]
theorem isLpDistVector_iff.{u} (p : ℝ) (n : ℕ)
    (v : PiLp ∞ (fun _ : Fin (n.choose 2) ↦ ℝ)) :
    IsLpDistVector.{u} p n v ↔
      ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (μ : Measure Ω),
        IsProbabilityMeasure μ ∧ ∃ x : Fin n → Lp ℝ (ENNReal.ofReal p) μ,
          v = lpDistVec p μ x := Iff.rfl

private lemma lp_norm_smul_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {q : ℝ≥0∞} (c : ℝ) (f : Lp ℝ q μ) : ‖c • f‖ = |c| * ‖f‖ := by
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (Lp.coeFn_smul c f),
    eLpNorm_const_smul, ENNReal.toReal_mul, Real.eNorm_eq_ofReal_abs,
    ENNReal.toReal_ofReal (abs_nonneg _)]

/-- Nonnegative scalar closure of `IsLpDistVector` for `0 < p`. -/
theorem IsLpDistVector.smul.{u} {p c : ℝ} {n : ℕ} {v : PiLp ∞ (fun _ : Fin (n.choose 2) ↦ ℝ)}
    (hp : 0 < p) (hc : 0 ≤ c) (hv : IsLpDistVector.{u} p n v) :
    IsLpDistVector.{u} p n (c • v) := by
  rw [isLpDistVector_iff] at hv ⊢
  rcases hv with ⟨Ω, mΩ, μ, hμ, x, rfl⟩
  refine ⟨Ω, mΩ, μ, hμ, fun i ↦ (c ^ (1 / p)) • x i, ?_⟩
  ext r
  let i := ((chooseTwoEquiv n).symm r).1.1
  let j := ((chooseTwoEquiv n).symm r).1.2
  have h1 : ‖(c ^ (1 / p)) • x i - (c ^ (1 / p)) • x j‖ = c ^ (1 / p) * ‖x i - x j‖ := by
    rw [← smul_sub, lp_norm_smul_eq, abs_of_nonneg (Real.rpow_nonneg hc (1 / p))]
  simp only [PiLp.smul_apply, smul_eq_mul, lpDistVec_apply]
  change c * ‖x i - x j‖ ^ p = ‖(c ^ (1 / p)) • x i - (c ^ (1 / p)) • x j‖ ^ p
  rw [h1, Real.mul_rpow (Real.rpow_nonneg hc (1 / p)) (lp_norm_nonneg (x i - x j)),
    ← Real.rpow_mul hc, one_div_mul_cancel hp.ne', Real.rpow_one]

private lemma lp_norm_rpow_eq_lintegral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p : ℝ} (hp : 0 < p) (f : Lp ℝ (ENNReal.ofReal p) μ) :
    ‖f‖ ^ p = (∫⁻ ω, ‖(f : Ω → ℝ) ω‖ₑ ^ p ∂μ).toReal := by
  have hne0 : ENNReal.ofReal p ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hp
  rw [Lp.norm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal hne0 ENNReal.ofReal_ne_top
      (Lp.aestronglyMeasurable f), ENNReal.toReal_ofReal hp.le, ← ENNReal.toReal_rpow,
    ← Real.rpow_mul ENNReal.toReal_nonneg, one_div_mul_cancel hp.ne', Real.rpow_one]

private lemma measurableEmbedding_inl (Ω₁ Ω₂ : Type*) [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] : MeasurableEmbedding (Sum.inl : Ω₁ → Ω₁ ⊕ Ω₂) :=
  ⟨Sum.inl_injective, measurable_inl, fun _ hs ↦ measurableSet_inl_image.mpr hs⟩

private lemma measurableEmbedding_inr (Ω₁ Ω₂ : Type*) [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] : MeasurableEmbedding (Sum.inr : Ω₂ → Ω₁ ⊕ Ω₂) :=
  ⟨Sum.inr_injective, measurable_inr, fun _ hs ↦ measurableSet_inr_image.mpr hs⟩

private lemma lintegral_enorm_rpow_ne_top {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p : ℝ} (hp : 0 < p) (f : Lp ℝ (ENNReal.ofReal p) μ) :
    ∫⁻ ω, ‖(f : Ω → ℝ) ω‖ₑ ^ p ∂μ ≠ ⊤ := by
  have hne0 : ENNReal.ofReal p ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hp
  have heq : eLpNorm (f : Ω → ℝ) (ENNReal.ofReal p) μ =
      (∫⁻ ω, ‖(f : Ω → ℝ) ω‖ₑ ^ p ∂μ) ^ (1 / p) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hne0 ENNReal.ofReal_ne_top
      (Lp.aestronglyMeasurable f), ENNReal.toReal_ofReal hp.le]
  intro htop
  rw [htop, ENNReal.top_rpow_of_pos (one_div_pos.mpr hp)] at heq
  exact (Lp.eLpNorm_lt_top f).ne heq

/-- Convex-combination closure of `IsLpDistVector` for `0 < p` via disjoint union `Ω₁ ⊕ Ω₂`. -/
theorem IsLpDistVector.convexMix.{u} {p t : ℝ} {n : ℕ}
    {v₁ v₂ : PiLp ∞ (fun _ : Fin (n.choose 2) ↦ ℝ)}
    (hp : 0 < p) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hv₁ : IsLpDistVector.{u} p n v₁) (hv₂ : IsLpDistVector.{u} p n v₂) :
    IsLpDistVector.{u} p n ((1 - t) • v₁ + t • v₂) := by
  rw [isLpDistVector_iff] at hv₁ hv₂ ⊢
  rcases hv₁ with ⟨Ω₁, mΩ₁, μ₁, hμ₁, x₁, rfl⟩
  rcases hv₂ with ⟨Ω₂, mΩ₂, μ₂, hμ₂, x₂, rfl⟩
  let ν₁ : Measure (Ω₁ ⊕ Ω₂) := ENNReal.ofReal (1 - t) • μ₁.map (Sum.inl : Ω₁ → Ω₁ ⊕ Ω₂)
  let ν₂ : Measure (Ω₁ ⊕ Ω₂) := ENNReal.ofReal t • μ₂.map (Sum.inr : Ω₂ → Ω₁ ⊕ Ω₂)
  let μ : Measure (Ω₁ ⊕ Ω₂) := ν₁ + ν₂
  have hprob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    have h1 : (μ₁.map (Sum.inl : Ω₁ → Ω₁ ⊕ Ω₂)) Set.univ = 1 := by
      rw [Measure.map_apply measurable_inl MeasurableSet.univ, Set.preimage_univ, hμ₁.measure_univ]
    have h2 : (μ₂.map (Sum.inr : Ω₂ → Ω₁ ⊕ Ω₂)) Set.univ = 1 := by
      rw [Measure.map_apply measurable_inr MeasurableSet.univ, Set.preimage_univ, hμ₂.measure_univ]
    simp only [μ, ν₁, ν₂, add_apply, smul_apply, smul_eq_mul, h1, h2, mul_one]
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr ht1) ht0]
    norm_num
  let q := ENNReal.ofReal p
  have hmem : ∀ i : Fin n, MemLp (Sum.elim (x₁ i : Ω₁ → ℝ) (x₂ i : Ω₂ → ℝ)) q μ := fun i ↦
    (((measurableEmbedding_inl Ω₁ Ω₂).memLp_map_measure_iff.mpr
        (by simpa [Function.comp_def] using Lp.memLp (x₁ i))).smul_measure
      ENNReal.ofReal_ne_top).add_measure
      (((measurableEmbedding_inr Ω₁ Ω₂).memLp_map_measure_iff.mpr
        (by simpa [Function.comp_def] using Lp.memLp (x₂ i))).smul_measure
        ENNReal.ofReal_ne_top)
  let ζ : Fin n → Lp ℝ q μ := fun i ↦ (hmem i).toLp (Sum.elim (x₁ i : Ω₁ → ℝ) (x₂ i : Ω₂ → ℝ))
  refine ⟨Ω₁ ⊕ Ω₂, inferInstance, μ, hprob, ζ, ?_⟩
  ext r
  let i := ((chooseTwoEquiv n).symm r).1.1
  let j := ((chooseTwoEquiv n).symm r).1.2
  have hae : (fun ω : Ω₁ ⊕ Ω₂ ↦ ‖(ζ i - ζ j : Lp ℝ q μ) ω‖ₑ ^ p) =ᵐ[μ]
      fun ω ↦ ‖Sum.elim (x₁ i : Ω₁ → ℝ) (x₂ i : Ω₂ → ℝ) ω -
        Sum.elim (x₁ j : Ω₁ → ℝ) (x₂ j : Ω₂ → ℝ) ω‖ₑ ^ p := by
    filter_upwards [Lp.coeFn_sub (ζ i) (ζ j), (hmem i).coeFn_toLp, (hmem j).coeFn_toLp]
      with ω hsub hi hj
    exact congrArg (fun u : ℝ ↦ ‖u‖ₑ ^ p) (by rw [hsub, Pi.sub_apply, hi, hj])
  have hlint : ∫⁻ ω, ‖(ζ i - ζ j : Lp ℝ q μ) ω‖ₑ ^ p ∂μ =
      ENNReal.ofReal (1 - t) * ∫⁻ ω₁, ‖(x₁ i - x₁ j : Lp ℝ q μ₁) ω₁‖ₑ ^ p ∂μ₁ +
        ENNReal.ofReal t * ∫⁻ ω₂, ‖(x₂ i - x₂ j : Lp ℝ q μ₂) ω₂‖ₑ ^ p ∂μ₂ := by
    rw [lintegral_congr_ae hae, lintegral_add_measure, lintegral_smul_measure,
      lintegral_smul_measure, (measurableEmbedding_inl Ω₁ Ω₂).lintegral_map,
      (measurableEmbedding_inr Ω₁ Ω₂).lintegral_map]
    simp only [Sum.elim_inl, Sum.elim_inr, smul_eq_mul]
    have h1 : (fun ω₁ : Ω₁ ↦ ‖(x₁ i : Ω₁ → ℝ) ω₁ - (x₁ j : Ω₁ → ℝ) ω₁‖ₑ ^ p) =ᵐ[μ₁]
        fun ω₁ ↦ ‖(x₁ i - x₁ j : Lp ℝ q μ₁) ω₁‖ₑ ^ p :=
      (Lp.coeFn_sub (x₁ i) (x₁ j)).symm.mono fun _ hω₁ ↦ congrArg (fun u : ℝ ↦ ‖u‖ₑ ^ p) hω₁
    have h2 : (fun ω₂ : Ω₂ ↦ ‖(x₂ i : Ω₂ → ℝ) ω₂ - (x₂ j : Ω₂ → ℝ) ω₂‖ₑ ^ p) =ᵐ[μ₂]
        fun ω₂ ↦ ‖(x₂ i - x₂ j : Lp ℝ q μ₂) ω₂‖ₑ ^ p :=
      (Lp.coeFn_sub (x₂ i) (x₂ j)).symm.mono fun _ hω₂ ↦ congrArg (fun u : ℝ ↦ ‖u‖ₑ ^ p) hω₂
    rw [lintegral_congr_ae h1, lintegral_congr_ae h2]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, lpDistVec_apply]
  change (1 - t) * ‖x₁ i - x₁ j‖ ^ p + t * ‖x₂ i - x₂ j‖ ^ p = ‖ζ i - ζ j‖ ^ p
  rw [lp_norm_rpow_eq_lintegral hp (ζ i - ζ j), lp_norm_rpow_eq_lintegral hp (x₁ i - x₁ j),
    lp_norm_rpow_eq_lintegral hp (x₂ i - x₂ j), hlint,
    ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (lintegral_enorm_rpow_ne_top hp (x₁ i - x₁ j)))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (lintegral_enorm_rpow_ne_top hp (x₂ i - x₂ j))),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr ht1),
    ENNReal.toReal_ofReal ht0]

/-- The set of `L_p` distance vectors is convex over `ℝ` for every `0 < p`. -/
theorem convex_isLpDistVector.{u} {p : ℝ} (hp : 0 < p) (n : ℕ) :
    Convex ℝ {v : PiLp ∞ (fun _ : Fin (n.choose 2) ↦ ℝ) | IsLpDistVector.{u} p n v} := by
  intro v₁ hv₁ v₂ hv₂ a b ha hb hab
  have h1 : a = 1 - b := by linarith
  have hb1 : b ≤ 1 := by linarith
  simpa [h1] using IsLpDistVector.convexMix hp hb hb1 hv₁ hv₂

end Cone

section CellAvg

/-- Rescaled cell-averaging linear operator `L_p(ν) →ₗ[ℝ] ℓ_p^d` sending `z` to
`s ↦ d ^ (-(1 / p)) * ⨍ ω in S s, z ω ∂ν`. -/
@[expose] noncomputable def cellAvgOp (p : ℝ) (hp : 1 ≤ p) {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsFiniteMeasure ν] {d : ℕ} (S : Fin d → Set Ω) :
    Lp ℝ (ENNReal.ofReal p) ν →ₗ[ℝ] PiLp (ENNReal.ofReal p) (fun _ : Fin d ↦ ℝ) where
  toFun z := WithLp.toLp (ENNReal.ofReal p) fun s ↦
    (d : ℝ) ^ (-(1 / p)) * ⨍ ω in S s, (z : Ω → ℝ) ω ∂ν
  map_add' z₁ z₂ := by
    ext s
    have h1 : Integrable (z₁ : Ω → ℝ) ν := (Lp.memLp z₁).integrable (ENNReal.one_le_ofReal.mpr hp)
    have h2 : Integrable (z₂ : Ω → ℝ) ν := (Lp.memLp z₂).integrable (ENNReal.one_le_ofReal.mpr hp)
    have hcongr : ⨍ ω in S s, ((z₁ + z₂ : Lp ℝ (ENNReal.ofReal p) ν) : Ω → ℝ) ω ∂ν =
        ⨍ ω in S s, (z₁ : Ω → ℝ) ω ∂ν + ⨍ ω in S s, (z₂ : Ω → ℝ) ω ∂ν := by
      simp only [setAverage_eq, smul_eq_mul]
      rw [integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_add z₁ z₂))]
      have hadd : ∫ a in S s, ((z₁ : Ω → ℝ) + (z₂ : Ω → ℝ)) a ∂ν =
          ∫ a in S s, (z₁ : Ω → ℝ) a ∂ν + ∫ a in S s, (z₂ : Ω → ℝ) a ∂ν :=
        integral_add h1.integrableOn h2.integrableOn
      rw [hadd, mul_add]
    simp only [PiLp.add_apply]
    change (d : ℝ) ^ (-(1 / p)) * ⨍ ω in S s, ((z₁ + z₂ : Lp ℝ (ENNReal.ofReal p) ν) : Ω → ℝ) ω ∂ν =
      (d : ℝ) ^ (-(1 / p)) * ⨍ ω in S s, (z₁ : Ω → ℝ) ω ∂ν +
        (d : ℝ) ^ (-(1 / p)) * ⨍ ω in S s, (z₂ : Ω → ℝ) ω ∂ν
    rw [hcongr, mul_add]
  map_smul' c z := by
    ext s
    have hcongr : ⨍ ω in S s, ((c • z : Lp ℝ (ENNReal.ofReal p) ν) : Ω → ℝ) ω ∂ν =
        c * ⨍ ω in S s, (z : Ω → ℝ) ω ∂ν := by
      simp only [setAverage_eq, smul_eq_mul]
      rw [integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_smul c z))]
      simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul]
      ring
    simp only [RingHom.id_apply, PiLp.smul_apply, smul_eq_mul]
    change (d : ℝ) ^ (-(1 / p)) * ⨍ ω in S s, ((c • z : Lp ℝ (ENNReal.ofReal p) ν) : Ω → ℝ) ω ∂ν =
      c * ((d : ℝ) ^ (-(1 / p)) * ⨍ ω in S s, (z : Ω → ℝ) ω ∂ν)
    rw [hcongr]
    ring

/-- Definitional unfolding of `cellAvgOp`. -/
theorem cellAvgOp_def (p : ℝ) (hp : 1 ≤ p) {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsFiniteMeasure ν] {d : ℕ} (S : Fin d → Set Ω)
    (z : Lp ℝ (ENNReal.ofReal p) ν) :
    cellAvgOp p hp ν S z = WithLp.toLp (ENNReal.ofReal p) fun s ↦
      (d : ℝ) ^ (-(1 / p)) * ⨍ ω in S s, (z : Ω → ℝ) ω ∂ν := rfl

@[simp, grind =]
theorem cellAvgOp_apply (p : ℝ) (hp : 1 ≤ p) {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsFiniteMeasure ν] {d : ℕ} (S : Fin d → Set Ω)
    (z : Lp ℝ (ENNReal.ofReal p) ν) (s : Fin d) :
    cellAvgOp p hp ν S z s = (d : ℝ) ^ (-(1 / p)) * ⨍ ω in S s, (z : Ω → ℝ) ω ∂ν := rfl

/-- Sampling formula (`L314–316`): when `z` is `ν.restrict (S s)`-a.e. constant with value `val`
and `0 < ν.real (S s)`, coordinate `s` of `cellAvgOp p hp ν S z` equals
`(d : ℝ) ^ (-(1 / p)) * val`. -/
theorem cellAvgOp_apply_of_ae_eq_const (p : ℝ) (hp : 1 ≤ p) {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} [IsFiniteMeasure ν] {d : ℕ} {S : Fin d → Set Ω}
    {z : Lp ℝ (ENNReal.ofReal p) ν} {s : Fin d} {val : ℝ} (hs : 0 < ν.real (S s))
    (hval : ∀ᵐ ω ∂ν.restrict (S s), (z : Ω → ℝ) ω = val) :
    (cellAvgOp p hp ν S z).ofLp s = (d : ℝ) ^ (-(1 / p)) * val := by
  have hne0 : ν (S s) ≠ 0 := by
    intro h0
    rw [measureReal_def, h0, ENNReal.toReal_zero] at hs
    exact lt_irrefl 0 hs
  have havg : ⨍ ω in S s, (z : Ω → ℝ) ω ∂ν = val := by
    have heq : ⨍ ω in S s, (z : Ω → ℝ) ω ∂ν = ⨍ _ in S s, val ∂ν := by
      simp only [setAverage_eq]
      congr 1
      exact integral_congr_ae hval
    rw [heq, setAverage_const hne0 (measure_ne_top ν (S s))]
  change cellAvgOp p hp ν S z s = _
  rw [cellAvgOp_apply, havg]

/-- Sampling formula (`L314–316`) on a measurable cell `S s` where `z` takes constant value `val`.
-/
theorem cellAvgOp_apply_of_eqOn (p : ℝ) (hp : 1 ≤ p) {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} [IsFiniteMeasure ν] {d : ℕ} {S : Fin d → Set Ω}
    {z : Lp ℝ (ENNReal.ofReal p) ν} {s : Fin d} {val : ℝ}
    (hSm : MeasurableSet (S s)) (hs : 0 < ν.real (S s))
    (hval : Set.EqOn (z : Ω → ℝ) (fun _ ↦ val) (S s)) :
    (cellAvgOp p hp ν S z).ofLp s = (d : ℝ) ^ (-(1 / p)) * val :=
  cellAvgOp_apply_of_ae_eq_const p hp hs ((ae_restrict_mem hSm).mono fun _ hω ↦ hval hω)

private lemma lp_norm_rpow_eq_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p : ℝ} (hp : 0 < p) (f : Lp ℝ (ENNReal.ofReal p) μ) :
    ‖f‖ ^ p = ∫ ω, |(f : Ω → ℝ) ω| ^ p ∂μ := by
  rw [lp_norm_rpow_eq_lintegral hp f]
  have hint : Integrable (fun ω ↦ |(f : Ω → ℝ) ω| ^ p) μ := by
    have hm := (Lp.memLp f).integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr hp)
      ENNReal.ofReal_ne_top
    simpa only [ENNReal.toReal_ofReal hp.le, Real.norm_eq_abs] using hm
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
      hint.aestronglyMeasurable]
  congr 1
  refine lintegral_congr fun ω ↦ ?_
  rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]

private lemma eLpNorm_toLp_sub_lt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p : ℝ} {f : Lp ℝ (ENNReal.ofReal p) μ} {g : Ω → ℝ}
    (hg : MemLp g (ENNReal.ofReal p) μ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hlt : eLpNorm (⇑f - g) (ENNReal.ofReal p) μ < ENNReal.ofReal δ) :
    ‖f - hg.toLp g‖ < δ := by
  have heq : ‖f - hg.toLp g‖ = (eLpNorm (⇑f - g) (ENNReal.ofReal p) μ).toReal := by
    rw [Lp.norm_def]
    congr 1
    exact eLpNorm_congr_ae ((Lp.coeFn_sub f (hg.toLp g)).trans (ae_eq_rfl.sub hg.coeFn_toLp))
  rw [heq]
  exact (ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hlt).trans_eq (ENNReal.toReal_ofReal hδ)

private lemma abs_setAverage_le_of_eLpNorm_top_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {E : Set Ω} (hE : 0 < μ.real E)
    {p : ℝ} {z : Lp ℝ (ENNReal.ofReal p) μ} {L : ℝ} (hL : 0 ≤ L)
    (hz : eLpNorm (z : Ω → ℝ) ⊤ μ ≤ ENNReal.ofReal L) :
    |⨍ ω in E, (z : Ω → ℝ) ω ∂μ| ≤ L := by
  have hae : ∀ᵐ ω ∂μ, |(z : Ω → ℝ) ω| ≤ L := by
    have hess : eLpNormEssSup (z : Ω → ℝ) μ ≤ ENNReal.ofReal L := by
      rwa [← eLpNorm_exponent_top (Lp.aestronglyMeasurable z)]
    filter_upwards [ae_le_eLpNormEssSup (f := (z : Ω → ℝ)) (μ := μ)] with ω hω
    have hpt := hω.trans hess
    rwa [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff hL] at hpt
  have h1 : |∫ ω in E, (z : Ω → ℝ) ω ∂μ| ≤ ∫ _ in E, L ∂μ := by
    calc |∫ ω in E, (z : Ω → ℝ) ω ∂μ|
        ≤ ∫ ω in E, |(z : Ω → ℝ) ω| ∂μ := by
          simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun ω ↦ (z : Ω → ℝ) ω)
      _ ≤ ∫ _ in E, L ∂μ :=
          integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
            ((integrable_const L).integrableOn) (ae_restrict_of_ae hae)
  rw [setIntegral_const, smul_eq_mul] at h1
  rw [setAverage_eq, smul_eq_mul, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr measureReal_nonneg)]
  calc (μ.real E)⁻¹ * |∫ ω in E, (z : Ω → ℝ) ω ∂μ|
      ≤ (μ.real E)⁻¹ * (μ.real E * L) :=
        mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr measureReal_nonneg)
    _ = L := by rw [← mul_assoc, inv_mul_cancel₀ hE.ne', one_mul]

private lemma memLp_finset_sum {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {q : ℝ≥0∞}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, MemLp (f i) q μ) :
    MemLp (fun ω ↦ ∑ i ∈ s, f i ω) q μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω; exact Finset.sum_insert ha
    rw [h1]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma exists_positive_atom_partition {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {n : ℕ} (gs : Fin n → SimpleFunc Ω ℝ) :
    ∃ (m : ℕ) (_ : NeZero m) (A : Fin m → Set Ω) (cval : Fin m → Fin n → ℝ),
      (∀ k, MeasurableSet (A k) ∧ 0 < μ.real (A k)) ∧
      Pairwise (fun k₁ k₂ ↦ Disjoint (A k₁) (A k₂)) ∧
      (⋃ k, A k) = Set.univ ∧ (∑ k, μ.real (A k) = 1) ∧
      (∀ i k, ∀ᵐ ω ∂μ.restrict (A k), gs i ω = cval k i) := by
  classical
  let P : Finset (Fin n → ℝ) := Fintype.piFinset fun i ↦ (gs i).range
  let atom : (Fin n → ℝ) → Set Ω := fun c ↦ ⋂ i : Fin n, (gs i) ⁻¹' {c i}
  have hatom_meas : ∀ c, MeasurableSet (atom c) := fun c ↦
    MeasurableSet.iInter fun i ↦ (gs i).measurable (MeasurableSet.singleton (c i))
  have hatom_disj : Pairwise (fun c₁ c₂ ↦ Disjoint (atom c₁) (atom c₂)) := fun c₁ c₂ hne ↦ by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    rw [Set.disjoint_left]
    intro ω h1 h2
    have h1i : gs i ω = c₁ i := Set.mem_iInter.mp h1 i
    have h2i : gs i ω = c₂ i := Set.mem_iInter.mp h2 i
    exact hi (h1i.symm.trans h2i)
  have hatom_cover : (⋃ c ∈ P, atom c) = Set.univ := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    refine ⟨fun i ↦ gs i ω, Fintype.mem_piFinset.mpr fun i ↦ SimpleFunc.mem_range_self _ _, ?_⟩
    simp [atom]
  let Ppos : Finset (Fin n → ℝ) := P.filter fun c ↦ 0 < μ.real (atom c)
  have hsumP : ∑ c ∈ P, μ.real (atom c) = 1 := by
    rw [← measureReal_biUnion_finset (fun c₁ _ c₂ _ h ↦ hatom_disj h)
      (fun c _ ↦ hatom_meas c), hatom_cover]
    simp [measureReal_def]
  have hPpos_ne : Ppos.Nonempty := by
    by_contra hEmp
    rw [Finset.not_nonempty_iff_eq_empty] at hEmp
    have hs0 : ∑ c ∈ P, μ.real (atom c) = 0 := Finset.sum_eq_zero fun c hc ↦
      le_antisymm (not_lt.mp fun hpos ↦ by
        have hm : c ∈ Ppos := Finset.mem_filter.mpr ⟨hc, hpos⟩
        rw [hEmp] at hm
        exact Finset.notMem_empty _ hm) measureReal_nonneg
    linarith
  let m : ℕ := Ppos.card
  have hm_nz : NeZero m := ⟨(Finset.card_pos.mpr hPpos_ne).ne'⟩
  let e : Fin m ≃ Ppos := Ppos.equivFin.symm
  let N₀ : Set Ω := ⋃ c ∈ P \ Ppos, atom c
  have hN₀_meas : MeasurableSet N₀ :=
    MeasurableSet.biUnion (Finset.countable_toSet _) fun c _ ↦ hatom_meas c
  have hN₀_null : μ N₀ = 0 := by
    change μ (⋃ c ∈ (↑(P \ Ppos) : Set (Fin n → ℝ)), atom c) = 0
    rw [measure_biUnion_null_iff (Finset.countable_toSet _)]
    intro c hc
    rw [Finset.mem_coe, Finset.mem_sdiff] at hc
    have hreal0 : μ.real (atom c) = 0 := le_antisymm
      (not_lt.mp fun hgt ↦ hc.2 (Finset.mem_filter.mpr ⟨hc.1, hgt⟩)) measureReal_nonneg
    rw [measureReal_def] at hreal0
    by_contra h0
    exact ENNReal.toReal_ne_zero.mpr ⟨h0, measure_ne_top μ _⟩ hreal0
  let A : Fin m → Set Ω := fun k ↦ if k = 0 then atom (e 0).1 ∪ N₀ else atom (e k).1
  have hA_meas : ∀ k, MeasurableSet (A k) := fun k ↦ by
    dsimp [A]; split_ifs
    · exact (hatom_meas _).union hN₀_meas
    · exact hatom_meas _
  have hN₀_disj : ∀ k : Fin m, Disjoint N₀ (atom (e k).1) := fun k ↦ by
    rw [Set.disjoint_left]
    rintro ω hωN hωk
    simp only [N₀, Set.mem_iUnion] at hωN
    rcases hωN with ⟨c, hc, hωc⟩
    have hc_ne : c ≠ (e k).1 := fun heq ↦ (Finset.mem_sdiff.mp hc).2 (heq ▸ (e k).2)
    exact Set.disjoint_left.mp (hatom_disj hc_ne) hωc hωk
  have hA_disj : Pairwise (fun k₁ k₂ ↦ Disjoint (A k₁) (A k₂)) := fun k₁ k₂ hne ↦ by
    have he_ne : (e k₁).1 ≠ (e k₂).1 := fun h ↦ hne (e.injective (Subtype.ext h))
    by_cases h1 : k₁ = 0 <;> by_cases h2 : k₂ = 0 <;> simp only [A, h1, h2, ↓reduceIte]
    · exact absurd (h1.trans h2.symm) hne
    · subst h1; exact (hatom_disj he_ne).union_left (hN₀_disj k₂)
    · subst h2; exact (hatom_disj he_ne).union_right (hN₀_disj k₁).symm
    · exact hatom_disj he_ne
  have hA_cover : (⋃ k, A k) = Set.univ := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    have hmemU : ω ∈ ⋃ c ∈ P, atom c := hatom_cover.symm ▸ Set.mem_univ ω
    simp only [Set.mem_iUnion] at hmemU
    rcases hmemU with ⟨c, hcP, hωc⟩
    by_cases hcpos : c ∈ Ppos
    · refine ⟨e.symm ⟨c, hcpos⟩, ?_⟩
      have hec : (e (e.symm ⟨c, hcpos⟩)).1 = c := congrArg Subtype.val (e.apply_symm_apply _)
      by_cases h0 : e.symm ⟨c, hcpos⟩ = 0 <;> simp only [A, h0, ↓reduceIte]
      · exact Or.inl (by rwa [← h0, hec])
      · rwa [hec]
    · refine ⟨0, ?_⟩
      simp only [A, ↓reduceIte]
      exact Or.inr (Set.mem_biUnion (Finset.mem_sdiff.mpr ⟨hcP, hcpos⟩) hωc)
  have hA_pos : ∀ k, 0 < μ.real (A k) := fun k ↦ by
    have hpos_atom : 0 < μ.real (atom (e k).1) := (Finset.mem_filter.mp (e k).2).2
    dsimp [A]; split_ifs with h0
    · exact h0 ▸ lt_of_lt_of_le hpos_atom (measureReal_mono Set.subset_union_left)
    · exact hpos_atom
  have hsumA : ∑ k, μ.real (A k) = 1 := by
    have hbi := measureReal_biUnion_finset (s := Finset.univ)
      (fun k₁ _ k₂ _ h ↦ hA_disj h) (fun k _ ↦ hA_meas k) (fun k _ ↦ measure_ne_top μ (A k))
    simp only [Finset.mem_univ, Set.iUnion_true] at hbi
    rw [← hbi, hA_cover]
    simp [measureReal_def]
  have hgs_ae : ∀ i k, ∀ᵐ ω ∂μ.restrict (A k), gs i ω = (e k).1 i := fun i k ↦ by
    have hae_atom : ∀ᵐ ω ∂μ.restrict (A k), ω ∈ atom (e k).1 := by
      rw [ae_iff]; dsimp [A]; split_ifs with h0
      · subst h0
        rw [Measure.restrict_apply' ((hatom_meas _).union hN₀_meas)]
        exact measure_mono_null (fun ω ⟨hn, h⟩ ↦ h.elim (absurd · hn) id) hN₀_null
      · rw [Measure.restrict_apply' (hatom_meas _)]
        have : {a | ¬a ∈ atom (e k).1} ∩ atom (e k).1 = ∅ := by ext ω; simp [and_comm]
        rw [this, measure_empty]
    exact hae_atom.mono fun ω hω ↦ by simpa [atom] using Set.mem_iInter.mp hω i
  exact ⟨m, hm_nz, A, fun k ↦ (e k).1, fun k ↦ ⟨hA_meas k, hA_pos k⟩, hA_disj, hA_cover, hsumA,
    hgs_ae⟩

private lemma cellPartition_jensen_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {p : ℝ} (hp : 1 ≤ p) {m : ℕ} {A : Fin m → Set Ω}
    (hA_meas : ∀ k, MeasurableSet (A k)) (hA_pos : ∀ k, 0 < μ.real (A k))
    (hA_disj : Pairwise (fun k₁ k₂ ↦ Disjoint (A k₁) (A k₂))) (hA_cover : (⋃ k, A k) = Set.univ)
    {f : Lp ℝ (ENNReal.ofReal p) μ} {s : SimpleFunc Ω ℝ} (hs_mem : MemLp s (ENNReal.ofReal p) μ)
    {c : Fin m → ℝ} (hs_ae : ∀ k, ∀ᵐ ω ∂μ.restrict (A k), s ω = c k)
    {gfun : Ω → ℝ} (hg_mem : MemLp gfun (ENNReal.ofReal p) μ)
    (hg_ae : ∀ k, ∀ᵐ ω ∂μ.restrict (A k), gfun ω = ⨍ ω' in A k, (f : Ω → ℝ) ω' ∂μ) :
    ‖hg_mem.toLp gfun - hs_mem.toLp s‖ ≤ ‖f - hs_mem.toLp s‖ := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  have hint_x : Integrable (fun ω ↦ |(f : Ω → ℝ) ω - s ω| ^ p) μ := by
    simpa [ENNReal.toReal_ofReal hp0.le, Real.norm_eq_abs] using
      ((Lp.memLp f).sub hs_mem).integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr hp0)
        ENNReal.ofReal_ne_top
  have hint_g : Integrable (fun ω ↦ |gfun ω - s ω| ^ p) μ := by
    simpa [ENNReal.toReal_ofReal hp0.le, Real.norm_eq_abs] using
      (hg_mem.sub hs_mem).integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr hp0)
        ENNReal.ofReal_ne_top
  have hcell : ∀ k : Fin m,
      ∫ ω in A k, |gfun ω - s ω| ^ p ∂μ ≤ ∫ ω in A k, |(f : Ω → ℝ) ω - s ω| ^ p ∂μ := by
    intro k
    have hAk_ne0 : μ (A k) ≠ 0 := fun h0 ↦
      lt_irrefl 0 (by simpa [measureReal_def, h0] using hA_pos k)
    have hval_eq : (⨍ ω' in A k, (f : Ω → ℝ) ω' ∂μ) - c k =
        ⨍ ω in A k, ((f : Ω → ℝ) ω - s ω) ∂μ := by
      have hfint : IntegrableOn (f : Ω → ℝ) (A k) μ :=
        ((Lp.memLp f).integrable (ENNReal.one_le_ofReal.mpr hp)).integrableOn
      have hsint : IntegrableOn (s : Ω → ℝ) (A k) μ :=
        (hs_mem.integrable (ENNReal.one_le_ofReal.mpr hp)).integrableOn
      have hsavg : ⨍ ω in A k, s ω ∂μ = c k := by
        have heq : ⨍ ω in A k, s ω ∂μ = ⨍ _ in A k, c k ∂μ := by
          simp only [setAverage_eq]
          congr 1
          exact integral_congr_ae (hs_ae k)
        rw [heq, setAverage_const hAk_ne0 (measure_ne_top μ (A k))]
      change ⨍ ω' in A k, (f : Ω → ℝ) ω' ∂μ - c k = ⨍ ω in A k, ((f : Ω → ℝ) - (s : Ω → ℝ)) ω ∂μ
      rw [setAverage_sub hfint hsint, hsavg]
    have hpow_le : |(⨍ ω' in A k, (f : Ω → ℝ) ω' ∂μ) - c k| ^ p ≤
        ⨍ ω in A k, |(f : Ω → ℝ) ω - s ω| ^ p ∂μ := by
      have hjensen := (convexOn_rpow hp).map_set_average_le
        (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hp0.le) isClosed_Ici
        hAk_ne0 (measure_ne_top μ (A k)) (ae_of_all _ fun _ ↦ Set.mem_Ici.mpr (abs_nonneg _))
        (((Lp.memLp f).sub hs_mem).integrable (ENNReal.one_le_ofReal.mpr hp)).abs.integrableOn
        hint_x.integrableOn
      have habs_avg : |(⨍ ω' in A k, (f : Ω → ℝ) ω' ∂μ) - c k| ≤
          ⨍ ω in A k, |(f : Ω → ℝ) ω - s ω| ∂μ := by
        rw [hval_eq, setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, abs_mul,
          abs_of_nonneg (inv_nonneg.mpr measureReal_nonneg)]
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr measureReal_nonneg)
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
          (fun ω ↦ (f : Ω → ℝ) ω - s ω)
      exact (Real.rpow_le_rpow (abs_nonneg _) habs_avg hp0.le).trans hjensen
    have hmul : μ.real (A k) * |(⨍ ω' in A k, (f : Ω → ℝ) ω' ∂μ) - c k| ^ p ≤
        ∫ ω in A k, |(f : Ω → ℝ) ω - s ω| ^ p ∂μ := by
      have havg_eq : μ.real (A k) * ⨍ ω in A k, |(f : Ω → ℝ) ω - s ω| ^ p ∂μ =
          ∫ ω in A k, |(f : Ω → ℝ) ω - s ω| ^ p ∂μ := by
        rw [setAverage_eq, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (hA_pos k).ne', one_mul]
      exact (mul_le_mul_of_nonneg_left hpow_le measureReal_nonneg).trans_eq havg_eq
    have hae_diff : (fun ω ↦ |gfun ω - s ω| ^ p) =ᵐ[μ.restrict (A k)]
        fun _ ↦ |(⨍ ω' in A k, (f : Ω → ℝ) ω' ∂μ) - c k| ^ p := by
      filter_upwards [hg_ae k, hs_ae k] with ω h1 h2
      exact congrArg (fun t : ℝ ↦ |t| ^ p) (by rw [h1, h2])
    rw [integral_congr_ae hae_diff, setIntegral_const, smul_eq_mul]
    exact hmul
  have hsum_le : ‖hg_mem.toLp gfun - hs_mem.toLp s‖ ^ p ≤ ‖f - hs_mem.toLp s‖ ^ p := by
    have hg_ae' : (fun ω ↦ |(hg_mem.toLp gfun - hs_mem.toLp s : Lp ℝ _ μ) ω| ^ p) =ᵐ[μ]
        fun ω ↦ |gfun ω - s ω| ^ p :=
      ((Lp.coeFn_sub _ _).trans (hg_mem.coeFn_toLp.sub hs_mem.coeFn_toLp)).mono
        fun _ hω ↦ congrArg (fun t : ℝ ↦ |t| ^ p) hω
    have hx_ae' : (fun ω ↦ |(f - hs_mem.toLp s : Lp ℝ _ μ) ω| ^ p) =ᵐ[μ]
        fun ω ↦ |(f : Ω → ℝ) ω - s ω| ^ p :=
      ((Lp.coeFn_sub _ _).trans (ae_eq_rfl.sub hs_mem.coeFn_toLp)).mono
        fun _ hω ↦ congrArg (fun t : ℝ ↦ |t| ^ p) hω
    have hsg := integral_iUnion_fintype hA_meas hA_disj fun k ↦ hint_g.integrableOn
    have hsx := integral_iUnion_fintype hA_meas hA_disj fun k ↦ hint_x.integrableOn
    rw [hA_cover, setIntegral_univ] at hsg hsx
    rw [lp_norm_rpow_eq_integral hp0 _, lp_norm_rpow_eq_integral hp0 _,
      integral_congr_ae hg_ae', integral_congr_ae hx_ae', hsg, hsx]
    exact Finset.sum_le_sum fun k _ ↦ hcell k
  have h1_nn : 0 ≤ ‖hg_mem.toLp gfun - hs_mem.toLp s‖ := norm_nonneg _
  have h2_nn : 0 ≤ ‖f - hs_mem.toLp s‖ := norm_nonneg _
  rw [← Real.rpow_one ‖hg_mem.toLp gfun - hs_mem.toLp s‖, ← Real.rpow_one ‖f - hs_mem.toLp s‖,
    ← mul_one_div_cancel hp0.ne', Real.rpow_mul h1_nn, Real.rpow_mul h2_nn]
  exact Real.rpow_le_rpow (Real.rpow_nonneg h1_nn p) hsum_le (one_div_nonneg.mpr hp0.le)

private lemma lp_norm_rpow_constLp_sub {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {p : ℝ} (hp : 0 < p) (c₁ c₂ : ℝ) :
    ‖(memLp_const (μ := μ) (p := ENNReal.ofReal p) c₁).toLp (fun _ : Ω ↦ c₁) -
      (memLp_const (μ := μ) (p := ENNReal.ofReal p) c₂).toLp (fun _ : Ω ↦ c₂)‖ ^ p =
      |c₁ - c₂| ^ p := by
  have hae : (fun ω ↦
      |((memLp_const (μ := μ) (p := ENNReal.ofReal p) c₁).toLp (fun _ : Ω ↦ c₁) -
        (memLp_const (μ := μ) (p := ENNReal.ofReal p) c₂).toLp (fun _ : Ω ↦ c₂) :
          Lp ℝ _ μ) ω| ^ p) =ᵐ[μ] fun _ ↦ |c₁ - c₂| ^ p := by
    filter_upwards [Lp.coeFn_sub ((memLp_const (μ := μ) (p := ENNReal.ofReal p) c₁).toLp _)
        ((memLp_const (μ := μ) (p := ENNReal.ofReal p) c₂).toLp _),
      (memLp_const (μ := μ) (p := ENNReal.ofReal p) c₁).coeFn_toLp,
      (memLp_const (μ := μ) (p := ENNReal.ofReal p) c₂).coeFn_toLp] with ω h1 h2 h3
    exact congrArg (fun t : ℝ ↦ |t| ^ p) (by rw [h1, Pi.sub_apply, h2, h3])
  rw [lp_norm_rpow_eq_integral hp _, integral_congr_ae hae, integral_const]
  simp [measureReal_def]

/-- Measurable finite-partition simple-function approximation with cell-average Jensen control
and convex-combination identity in the distance cone. -/
theorem exists_cellPartition_lp_approx (p : ℝ) (hp : 1 ≤ p) {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {n : ℕ} (x : Fin n → Lp ℝ (ENNReal.ofReal p) μ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (m : ℕ) (_ : NeZero m) (A : Fin m → Set Ω) (g : Fin n → Lp ℝ (ENNReal.ofReal p) μ),
      (∀ k, MeasurableSet (A k) ∧ 0 < μ.real (A k)) ∧
      Pairwise (fun k₁ k₂ ↦ Disjoint (A k₁) (A k₂)) ∧
      (⋃ k, A k) = Set.univ ∧ (∑ k, μ.real (A k) = 1) ∧
      (∀ i, ‖x i - g i‖ < δ) ∧
      (∀ i k, ∀ᵐ ω ∂μ.restrict (A k), (g i : Ω → ℝ) ω = ⨍ ω' in A k, (x i : Ω → ℝ) ω' ∂μ) ∧
      lpDistVec p μ g = ∑ k : Fin m, μ.real (A k) •
        lpDistVec p μ (fun i ↦ (memLp_const (⨍ ω in A k, (x i : Ω → ℝ) ω ∂μ)).toLp _) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  have hδ2 : 0 < δ / 2 := half_pos hδ
  choose gs hgs_lt hgs_mem using fun i : Fin n ↦
    (Lp.memLp (x i)).exists_simpleFunc_eLpNorm_sub_lt ENNReal.ofReal_ne_top
      (ENNReal.ofReal_pos.mpr hδ2).ne'
  obtain ⟨m, hm_nz, A, cval, hA_spec, hA_disj, hA_cover, hsumA, hgs_ae⟩ :=
    exists_positive_atom_partition μ gs
  let a : Fin n → Fin m → ℝ := fun i k ↦ ⨍ ω in A k, (x i : Ω → ℝ) ω ∂μ
  let gfun : Fin n → Ω → ℝ := fun i ω ↦ ∑ k : Fin m, (A k).indicator (fun _ ↦ a i k) ω
  have hgfun_mem : ∀ i, MemLp (gfun i) (ENNReal.ofReal p) μ := fun i ↦
    memLp_finset_sum Finset.univ fun k _ ↦
      (memLp_const (a i k)).indicator (hA_spec k).1.nullMeasurableSet
  let g : Fin n → Lp ℝ (ENNReal.ofReal p) μ := fun i ↦ (hgfun_mem i).toLp (gfun i)
  have hgfun_ae : ∀ i k, ∀ᵐ ω ∂μ.restrict (A k), gfun i ω = a i k := fun i k ↦
    (ae_restrict_mem (hA_spec k).1).mono fun ω hω ↦ by
      dsimp [gfun]
      rw [Finset.sum_eq_single k]
      · exact Set.indicator_of_mem hω _
      · intro k' _ hk'
        exact Set.indicator_of_notMem (Set.disjoint_left.mp (hA_disj hk'.symm) hω) _
      · intro hk_mem; exact absurd (Finset.mem_univ k) hk_mem
  have hg_ae : ∀ i k, ∀ᵐ ω ∂μ.restrict (A k), (g i : Ω → ℝ) ω = a i k := fun i k ↦ by
    filter_upwards [ae_restrict_of_ae (hgfun_mem i).coeFn_toLp, hgfun_ae i k] with ω h1 h2
    exact h1.trans h2
  have hx_lt : ∀ i, ‖x i - g i‖ < δ := fun i ↦ by
    have h1 : ‖x i - (hgs_mem i).toLp (gs i)‖ < δ / 2 :=
      eLpNorm_toLp_sub_lt (hgs_mem i) hδ2.le (hgs_lt i)
    have h2 : ‖g i - (hgs_mem i).toLp (gs i)‖ ≤ ‖x i - (hgs_mem i).toLp (gs i)‖ :=
      cellPartition_jensen_le hp (fun k ↦ (hA_spec k).1) (fun k ↦ (hA_spec k).2)
        hA_disj hA_cover (hgs_mem i) (fun k ↦ hgs_ae i k) (hgfun_mem i) (hgfun_ae i)
    calc ‖x i - g i‖ = ‖(x i - (hgs_mem i).toLp (gs i)) - (g i - (hgs_mem i).toLp (gs i))‖ := by
          congr 1; abel
      _ ≤ ‖x i - (hgs_mem i).toLp (gs i)‖ + ‖g i - (hgs_mem i).toLp (gs i)‖ := norm_sub_le _ _
      _ < δ / 2 + δ / 2 := by linarith
      _ = δ := add_halves δ
  have hdist_eq : lpDistVec p μ g = ∑ k : Fin m, μ.real (A k) •
      lpDistVec p μ (fun i ↦ (memLp_const (a i k)).toLp _) := by
    ext r
    let i := ((chooseTwoEquiv n).symm r).1.1
    let j := ((chooseTwoEquiv n).symm r).1.2
    have hint_g : Integrable (fun ω ↦ |gfun i ω - gfun j ω| ^ p) μ := by
      simpa [ENNReal.toReal_ofReal hp0.le, Real.norm_eq_abs] using
        ((hgfun_mem i).sub (hgfun_mem j)).integrable_norm_rpow
          (ENNReal.ofReal_ne_zero_iff.mpr hp0) ENNReal.ofReal_ne_top
    have hae_g : (fun ω ↦ |(g i - g j : Lp ℝ _ μ) ω| ^ p) =ᵐ[μ]
        fun ω ↦ |gfun i ω - gfun j ω| ^ p :=
      ((Lp.coeFn_sub (g i) (g j)).trans ((hgfun_mem i).coeFn_toLp.sub
        (hgfun_mem j).coeFn_toLp)).mono fun _ hω ↦ congrArg (fun t : ℝ ↦ |t| ^ p) hω
    have hsplit := integral_iUnion_fintype (fun k ↦ (hA_spec k).1) hA_disj
      fun k ↦ hint_g.integrableOn
    rw [hA_cover, setIntegral_univ] at hsplit
    have hlhs : ‖g i - g j‖ ^ p = ∑ k : Fin m, μ.real (A k) * |a i k - a j k| ^ p := by
      rw [lp_norm_rpow_eq_integral hp0 (g i - g j), integral_congr_ae hae_g, hsplit]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hae_k : (fun ω ↦ |gfun i ω - gfun j ω| ^ p) =ᵐ[μ.restrict (A k)]
          fun _ ↦ |a i k - a j k| ^ p := by
        filter_upwards [hgfun_ae i k, hgfun_ae j k] with ω h1 h2
        exact congrArg (fun t : ℝ ↦ |t| ^ p) (by rw [h1, h2])
      rw [integral_congr_ae hae_k, setIntegral_const, smul_eq_mul]
    simp only [lpDistVec_apply, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
    rw [hlhs]
    exact Finset.sum_congr rfl fun k _ ↦
      congrArg (μ.real (A k) * ·) (lp_norm_rpow_constLp_sub hp0 (a i k) (a j k)).symm
  exact ⟨m, hm_nz, A, g, hA_spec, hA_disj, hA_cover, hsumA, hx_lt, hg_ae, hdist_eq⟩

private lemma cellAvgOp_dist_rpow_eq_avg {p : ℝ} (hp : 1 ≤ p) {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {n m d : ℕ} (hd : 0 < d)
    (x : Fin n → Lp ℝ (ENNReal.ofReal p) μ) (A : Fin m → Set Ω) (idx : Fin d → Fin m)
    {i j : Fin n} (hij : i < j) :
    ((d : ℝ)⁻¹ • ∑ s : Fin d, lpDistVec p μ
        (fun r ↦ (memLp_const (p := ENNReal.ofReal p)
          (⨍ ω in A (idx s), (x r : Ω → ℝ) ω ∂μ)).toLp _))
      (chooseTwoEquiv n ⟨(i, j), hij⟩) =
      ‖cellAvgOp p hp μ (fun s ↦ A (idx s)) (x i) -
        cellAvgOp p hp μ (fun s ↦ A (idx s)) (x j)‖ ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  let a : Fin n → Fin d → ℝ := fun r s ↦ ⨍ ω in A (idx s), (x r : Ω → ℝ) ω ∂μ
  have hlhs : ((d : ℝ)⁻¹ • ∑ s : Fin d,
      lpDistVec p μ (fun r ↦ (memLp_const (p := ENNReal.ofReal p) (a r s)).toLp _))
        (chooseTwoEquiv n ⟨(i, j), hij⟩) =
      (d : ℝ)⁻¹ * ∑ s : Fin d, |a i s - a j s| ^ p := by
    simp only [PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul, lpDistVec_apply,
      Equiv.symm_apply_apply]
    exact congrArg ((d : ℝ)⁻¹ * ·)
      (Finset.sum_congr rfl fun s _ ↦ lp_norm_rpow_constLp_sub hp0 (a i s) (a j s))
  have hrhs : ‖cellAvgOp p hp μ (fun s ↦ A (idx s)) (x i) -
      cellAvgOp p hp μ (fun s ↦ A (idx s)) (x j)‖ ^ p =
      (d : ℝ)⁻¹ * ∑ s : Fin d, |a i s - a j s| ^ p := by
    have hpos_q : 0 < (ENNReal.ofReal p).toReal := by rwa [ENNReal.toReal_ofReal hp0.le]
    rw [PiLp.norm_eq_sum hpos_q, ENNReal.toReal_ofReal hp0.le,
      ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p),
      one_div_mul_cancel hp0.ne', Real.rpow_one]
    have hterm : ∀ s : Fin d,
        ‖(cellAvgOp p hp μ (fun s ↦ A (idx s)) (x i) -
          cellAvgOp p hp μ (fun s ↦ A (idx s)) (x j)) s‖ ^ p =
          (d : ℝ)⁻¹ * |a i s - a j s| ^ p := fun s ↦ by
      rw [PiLp.sub_apply, cellAvgOp_apply, cellAvgOp_apply, ← mul_sub, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (Real.rpow_nonneg hd_pos.le _),
        Real.mul_rpow (Real.rpow_nonneg hd_pos.le _) (abs_nonneg _),
        ← Real.rpow_mul hd_pos.le, neg_mul, one_div_mul_cancel hp0.ne', Real.rpow_neg_one]
    simp_rw [hterm, ← Finset.mul_sum]
  exact hlhs.trans hrhs.symm

private lemma abs_rpow_sub_rpow_le {p R a b : ℝ} (hp : 1 ≤ p) (ha0 : 0 ≤ a) (haR : a ≤ R)
    (hb0 : 0 ≤ b) (hbR : b ≤ R) : |a ^ p - b ^ p| ≤ p * R ^ (p - 1) * |a - b| := by
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  have hp1 : 0 ≤ p - 1 := sub_nonneg.mpr hp
  have aux : ∀ {u v : ℝ}, 0 ≤ u → u ≤ v → v ≤ R → v ^ p - u ^ p ≤ p * R ^ (p - 1) * (v - u) := by
    intro u v hu huv hvR
    rcases huv.eq_or_lt with rfl | hlt
    · simp
    · have hcont : ContinuousOn (fun t : ℝ ↦ t ^ p) (Set.Icc u v) :=
        continuousOn_id.rpow_const fun _ _ ↦ Or.inr hp0
      have hderiv : ∀ c ∈ Set.Ioo u v, HasDerivAt (fun t : ℝ ↦ t ^ p) (p * c ^ (p - 1)) c :=
        fun c hc ↦ by
          simpa using Real.hasDerivAt_rpow_const (p := p) (Or.inl (hu.trans_lt hc.1).ne')
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ p)
        (fun t : ℝ ↦ p * t ^ (p - 1)) hlt hcont hderiv
      have hpow : c ^ (p - 1) ≤ R ^ (p - 1) :=
        Real.rpow_le_rpow (hu.trans hc.1.le) (hc.2.le.trans hvR) hp1
      have hvu : 0 < v - u := sub_pos.mpr hlt
      rw [show v ^ p - u ^ p = (p * c ^ (p - 1)) * (v - u) by
        rw [hslope, div_mul_cancel₀ _ hvu.ne']]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hp0) hvu.le
  rcases le_total a b with hab | hba
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow ha0 hab hp0)),
      abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab)]
    exact aux ha0 hab hbR
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hb0 hba hp0)),
      abs_of_nonneg (sub_nonneg.mpr hba)]
    exact aux hb0 hba haR

private lemma lp_dist_rpow_sub_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p R δ η : ℝ} (hp : 1 ≤ p)
    {x₁ x₂ g₁ g₂ : Lp ℝ (ENNReal.ofReal p) μ}
    (hx₁ : ‖x₁‖ ≤ R) (hx₂ : ‖x₂‖ ≤ R) (hg₁ : ‖g₁‖ ≤ R) (hg₂ : ‖g₂‖ ≤ R)
    (hd₁ : ‖x₁ - g₁‖ < δ) (hd₂ : ‖x₂ - g₂‖ < δ)
    (hbd : p * (2 * R) ^ (p - 1) * (2 * δ) ≤ η) :
    |‖g₁ - g₂‖ ^ p - ‖x₁ - x₂‖ ^ p| ≤ η := by
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  have hx_bd : ‖x₁ - x₂‖ ≤ 2 * R := (norm_sub_le x₁ x₂).trans (by linarith)
  have hg_bd : ‖g₁ - g₂‖ ≤ 2 * R := (norm_sub_le g₁ g₂).trans (by linarith)
  have hdiff_le : |‖g₁ - g₂‖ - ‖x₁ - x₂‖| ≤ 2 * δ := by
    have h1 : |‖g₁ - g₂‖ - ‖x₁ - x₂‖| ≤ ‖(g₁ - g₂) - (x₁ - x₂)‖ := abs_norm_sub_norm_le _ _
    have h2 : ‖(g₁ - g₂) - (x₁ - x₂)‖ = ‖(x₂ - g₂) - (x₁ - g₁)‖ := by congr 1; abel
    have h3 : ‖(x₂ - g₂) - (x₁ - g₁)‖ ≤ ‖x₂ - g₂‖ + ‖x₁ - g₁‖ := norm_sub_le _ _
    linarith
  have hR_nn : 0 ≤ 2 * R := by linarith [norm_nonneg x₁]
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  exact (abs_rpow_sub_rpow_le hp (norm_nonneg _) hg_bd (norm_nonneg _) hx_bd).trans
    ((mul_le_mul_of_nonneg_left hdiff_le (mul_nonneg hp0 (Real.rpow_nonneg hR_nn _))).trans hbd)

end CellAvg

section BoundedProp

/-- Constructive greedy Maurey cell-average `(ε, p)`-isometric embedding for uniformly
`L_∞`-bounded tuples in `L_p(μ)`, explicitly exposing `PiLp.greedyTopIndices`. -/
theorem exists_greedy_cellAvg_lp_epsIsometric (p : ℝ) (hp : 1 ≤ p) {Ω : Type*}
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {n : ℕ}
    (x : Fin n → Lp ℝ (ENNReal.ofReal p) μ) {L : ℝ} (hL : 0 ≤ L)
    (hxL : ∀ i, eLpNorm (x i : Ω → ℝ) ⊤ μ ≤ ENNReal.ofReal L) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ (d : ℕ) (m : ℕ) (_ : NeZero m) (A : Fin m → Set Ω)
      (t : Fin m → PiLp ∞ (fun _ : Fin (n.choose 2) ↦ ℝ))
      (z : PiLp ∞ (fun _ : Fin (n.choose 2) ↦ ℝ)),
      (d : ℝ) ≤ 32 * Real.exp 1 ^ 2 * (2 * L) ^ (2 * p) * Real.log n / ε ^ 2 ∧
      (∀ k, MeasurableSet (A k) ∧ 0 < μ.real (A k)) ∧
      (∀ k, t k = lpDistVec p μ fun i ↦
        (memLp_const (⨍ ω in A k, (x i : Ω → ℝ) ω ∂μ)).toLp _) ∧
      z = ∑ k : Fin m, μ.real (A k) • t k ∧
      let S : Fin d → Set Ω := fun s ↦ A (PiLp.greedyTopIndices t z d s)
      let y : Fin n → PiLp (ENNReal.ofReal p) (fun _ : Fin d ↦ ℝ) :=
        fun i ↦ cellAvgOp p hp μ S (x i)
      ∀ i j : Fin n, ‖x i - x j‖ ^ p - ε ≤ ‖y i - y j‖ ^ p ∧
        ‖y i - y j‖ ^ p ≤ ‖x i - x j‖ ^ p + ε := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  let M : ℝ := 32 * Real.exp 1 ^ 2 * (2 * L) ^ (2 * p) * Real.log n / ε ^ 2
  have hM_nn : 0 ≤ M := by
    have h2L : 0 ≤ (2 * L) ^ (2 * p) := Real.rpow_nonneg (by linarith) _
    have hlog : 0 ≤ Real.log n := by
      rcases le_or_gt n 1 with hn1 | hn2
      · interval_cases n <;> simp
      · exact Real.log_nonneg (by exact_mod_cast hn2.le)
    positivity
  by_cases hM_lt : M < 1
  · obtain ⟨m, hm_nz, A, _, hA_spec, _, _, _, _, _, _⟩ :=
      exists_cellPartition_lp_approx p hp μ x one_pos
    let t : Fin m → PiLp ∞ (fun _ : Fin (n.choose 2) ↦ ℝ) := fun k ↦
      lpDistVec p μ fun i ↦ (memLp_const (⨍ ω in A k, (x i : Ω → ℝ) ω ∂μ)).toLp _
    let z : PiLp ∞ (fun _ : Fin (n.choose 2) ↦ ℝ) := ∑ k : Fin m, μ.real (A k) • t k
    refine ⟨0, m, hm_nz, A, t, z, by simpa only [Nat.cast_zero] using hM_nn,
      hA_spec, fun _ ↦ rfl, rfl, ?_⟩
    intro S y i j
    have hy0 : ‖y i - y j‖ ^ p = 0 := by
      have hsub : y i - y j = 0 := Subsingleton.elim _ _
      rw [hsub, norm_zero, Real.zero_rpow hp0.ne']
    rw [hy0]
    have hx_le : ‖x i - x j‖ ^ p ≤ ε := by
      by_cases hn2 : n < 2
      · have hij : i = j := Fin.ext (by omega)
        simp [hij, Real.zero_rpow hp0.ne', hε0.le]
      · have hn2' : 2 ≤ n := Nat.le_of_not_lt hn2
        rcases hL.eq_or_lt with rfl | hL_pos
        · have hdiff0 : ‖x i - x j‖ ≤ 0 := (norm_sub_le (x i) (x j)).trans (by
            linarith [lp_norm_le_of_eLpNorm_top_le le_rfl (hxL i),
              lp_norm_le_of_eLpNorm_top_le le_rfl (hxL j)])
          have hdiff_eq : ‖x i - x j‖ = 0 := le_antisymm hdiff0 (norm_nonneg _)
          simp [hdiff_eq, Real.zero_rpow hp0.ne', hε0.le]
        · have hlog_n : 0.69 < Real.log n := (lt_trans (by norm_num) Real.log_two_gt_d9).trans_le
            (Real.log_le_log (by norm_num) (by exact_mod_cast hn2'))
          have hexp_gt : 2.7 < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
          have hcoef_gt : 1 < 32 * Real.exp 1 ^ 2 * Real.log n := by nlinarith
          let q0 : ℝ := (2 * L) ^ (2 * p) / ε ^ 2
          have hq0_nn : 0 ≤ q0 := div_nonneg (Real.rpow_nonneg (by linarith) _) (sq_nonneg _)
          have hM_eq : q0 * (32 * Real.exp 1 ^ 2 * Real.log n) = M := by
            dsimp [q0, M]; ring
          have hnum_lt : (2 * L) ^ (2 * p) / ε ^ 2 < 1 := by
            change q0 < 1
            nlinarith
          have h2p : ((2 * L) ^ p) ^ 2 = (2 * L) ^ (2 * p) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
            congr 1; ring
          have hpow_lt : ((2 * L) ^ p) ^ 2 < ε ^ 2 := by
            rw [h2p]; exact (div_lt_one (sq_pos_of_pos hε0)).mp hnum_lt
          have h2L_lt : (2 * L) ^ p < ε := by
            nlinarith [Real.rpow_nonneg (by linarith : 0 ≤ 2 * L) p]
          have hdiff : ‖x i - x j‖ ≤ 2 * L := (norm_sub_le (x i) (x j)).trans (by
            linarith [lp_norm_le_of_eLpNorm_top_le hL (hxL i),
              lp_norm_le_of_eLpNorm_top_le hL (hxL j)])
          exact (Real.rpow_le_rpow (norm_nonneg _) hdiff hp0.le).trans h2L_lt.le
    exact ⟨by linarith, by linarith [Real.rpow_nonneg (norm_nonneg (x i - x j)) p]⟩
  · push Not at hM_lt
    have hn2 : 2 ≤ n := by
      by_contra hlt
      have hn1 : n ≤ 1 := Nat.le_of_not_lt (by omega)
      have hlog0 : Real.log n = 0 := by interval_cases n <;> simp
      have hM0 : M = 0 := by simp [M, hlog0]
      linarith
    have hL_pos : 0 < L := by
      rcases hL.eq_or_lt with rfl | hpos
      · have hM0 : M = 0 := by simp [M, Real.zero_rpow (by linarith : 2 * p ≠ 0)]
        linarith
      · exact hpos
    let d : ℕ := Nat.floor M
    have hd1 : 1 ≤ d := Nat.le_floor (by exact_mod_cast hM_lt)
    have hd_pos : 0 < d := hd1
    have hd_le : (d : ℝ) ≤ M := Nat.floor_le hM_nn
    have hM_lt_2d : M < 2 * (d : ℝ) := by
      have hd_ge1 : (1 : ℝ) ≤ d := by exact_mod_cast hd1
      linarith [Nat.lt_floor_add_one M]
    let C₀ : ℝ := p * (2 * L) ^ (p - 1) + 1
    have hC₀_pos : 0 < C₀ := by
      have : 0 ≤ p * (2 * L) ^ (p - 1) := mul_nonneg hp0.le (Real.rpow_nonneg (by linarith) _)
      linarith
    let δ : ℝ := ε / (8 * C₀)
    have hδ_pos : 0 < δ := by positivity
    obtain ⟨m, hm_nz, A, g, hA_spec, _, hA_cover, hsumA, hxg_lt, hg_ae, hdist_eq⟩ :=
      exists_cellPartition_lp_approx p hp μ x hδ_pos
    let t : Fin m → PiLp ∞ (fun _ : Fin (n.choose 2) ↦ ℝ) := fun k ↦
      lpDistVec p μ fun i ↦ (memLp_const (⨍ ω in A k, (x i : Ω → ℝ) ω ∂μ)).toLp _
    let z : PiLp ∞ (fun _ : Fin (n.choose 2) ↦ ℝ) := ∑ k : Fin m, μ.real (A k) • t k
    refine ⟨d, m, hm_nz, A, t, z, hd_le, hA_spec, fun _ ↦ rfl, rfl, ?_⟩
    intro S y
    have ha_le : ∀ i k, |⨍ ω in A k, (x i : Ω → ℝ) ω ∂μ| ≤ L := fun i k ↦
      abs_setAverage_le_of_eLpNorm_top_le (hA_spec k).2 hL (hxL i)
    have ht_norm : ∀ k, ‖t k‖ ≤ (2 * L) ^ p := fun k ↦
      norm_lpDistVec_le hp _ hL fun i ↦ by
        rw [eLpNorm_congr_ae (memLp_const _).coeFn_toLp,
          eLpNorm_const _ ENNReal.top_ne_zero (NeZero.ne μ)]
        simp only [measure_univ, ENNReal.toReal_top, div_zero, ENNReal.rpow_zero, mul_one,
          Real.eNorm_eq_ofReal_abs]
        exact ENNReal.ofReal_le_ofReal (ha_le i k)
    have hg_norm : ∀ i, ‖g i‖ ≤ L := fun i ↦ by
      have hae_g : ∀ᵐ ω ∂μ, |(g i : Ω → ℝ) ω| ≤ L := by
        have hnull : μ (⋃ k : Fin m, A k ∩ {ω | ¬ |(g i : Ω → ℝ) ω| ≤ L}) = 0 := by
          rw [measure_iUnion_null_iff]
          intro k
          have h1 : (μ.restrict (A k)) {ω | ¬ |(g i : Ω → ℝ) ω| ≤ L} = 0 :=
            ae_iff.mp ((hg_ae i k).mono fun ω hω ↦ by rw [hω]; exact ha_le i k)
          rwa [Measure.restrict_apply' (hA_spec k).1, Set.inter_comm] at h1
        exact ae_iff.mpr (measure_mono_null (fun ω hω ↦ by
          rcases Set.mem_iUnion.mp (hA_cover.symm ▸ Set.mem_univ ω) with ⟨k, hk⟩
          exact Set.mem_iUnion.mpr ⟨k, hk, hω⟩) hnull)
      refine lp_norm_le_of_eLpNorm_top_le hL ?_
      rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable (g i))]
      exact eLpNormEssSup_le_of_ae_eNorm_bound
        (hae_g.mono fun ω hω ↦ by rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal hω)
    have hmaurey := PiLp.norm_greedyTopAvg_sub_choose_two_lt hn2
      (fun _ ↦ measureReal_nonneg) hsumA rfl
      (Real.rpow_pos_of_pos (by linarith) p) ht_norm hd_pos
    have hmaurey_lt : ‖PiLp.greedyTopAvg t z d - z‖ < ε / √2 := by
      refine hmaurey.trans ?_
      have hd_rpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
      have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn2)
      have hnum_pos : 0 < 2 * (2 * L) ^ p * √(2 * Real.exp 1 ^ 2 * Real.log n) := by positivity
      have hsq_lt : (2 * (2 * L) ^ p * √(2 * Real.exp 1 ^ 2 * Real.log n) / √d) ^ 2 <
          (ε / √2) ^ 2 := by
        have hpow2p : ((2 * L) ^ p) ^ 2 = (2 * L) ^ (2 * p) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
          congr 1; ring
        rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), hpow2p,
          Real.sq_sqrt hd_rpos.le, div_pow, Real.sq_sqrt (by norm_num)]
        have hcalc : (2 ^ 2 * (2 * L) ^ (2 * p) * (2 * Real.exp 1 ^ 2 * Real.log n)) / d =
            (M * ε ^ 2) / (4 * d) := by
          dsimp [M]; field_simp [hε0.ne', hd_rpos.ne']; ring
        rw [hcalc]
        have h1 : (M * ε ^ 2) / (4 * d) < (2 * d * ε ^ 2) / (4 * d) :=
          div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hM_lt_2d (sq_pos_of_pos hε0))
            (by positivity)
        have h2 : (2 * d * ε ^ 2) / (4 * d) = ε ^ 2 / 2 := by field_simp [hd_rpos.ne']; ring
        exact h1.trans_eq h2
      nlinarith [div_nonneg hnum_pos.le (Real.sqrt_nonneg d),
        div_nonneg hε0.le (Real.sqrt_nonneg 2)]
    have hpair : ∀ i j : Fin n, i < j → |‖y i - y j‖ ^ p - ‖x i - x j‖ ^ p| ≤ ε := by
      intro i j hij
      let r := chooseTwoEquiv n ⟨(i, j), hij⟩
      have hy_eq : (PiLp.greedyTopAvg t z d) r = ‖y i - y j‖ ^ p := by
        rw [PiLp.greedyTopAvg_def]
        exact cellAvgOp_dist_rpow_eq_avg hp μ hd_pos x A (PiLp.greedyTopIndices t z d) hij
      have hg_eq : z r = ‖g i - g j‖ ^ p := by
        change (∑ k : Fin m, μ.real (A k) • t k) r = ‖g i - g j‖ ^ p
        rw [← hdist_eq, lpDistVec_apply, Equiv.symm_apply_apply]
      have herr1 : |‖y i - y j‖ ^ p - ‖g i - g j‖ ^ p| < ε / √2 := by
        rw [← hy_eq, ← hg_eq, ← PiLp.sub_apply, ← Real.norm_eq_abs]
        exact (PiLp.norm_apply_le (PiLp.greedyTopAvg t z d - z) r).trans_lt hmaurey_lt
      have hbd_2L : p * (2 * L) ^ (p - 1) * (2 * δ) ≤ ε / 4 := by
        have hC₀_lt : p * (2 * L) ^ (p - 1) ≤ C₀ := by dsimp [C₀]; linarith
        calc p * (2 * L) ^ (p - 1) * (2 * δ)
            ≤ C₀ * (2 * (ε / (8 * C₀))) :=
              mul_le_mul_of_nonneg_right hC₀_lt (by positivity)
          _ = ε / 4 := by field_simp [hC₀_pos.ne']; ring
      have herr2 : |‖g i - g j‖ ^ p - ‖x i - x j‖ ^ p| ≤ ε / 4 :=
        lp_dist_rpow_sub_le hp (lp_norm_le_of_eLpNorm_top_le hL (hxL i))
          (lp_norm_le_of_eLpNorm_top_le hL (hxL j)) (hg_norm i) (hg_norm j) (hxg_lt i) (hxg_lt j)
          hbd_2L
      have hsqrt2 : (4 / 3 : ℝ) < √2 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4 / 3)]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      have hinv_sqrt2 : ε / √2 < 3 * ε / 4 := by
        rw [div_lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)]
        nlinarith
      have htot := abs_sub_le (‖y i - y j‖ ^ p) (‖g i - g j‖ ^ p) (‖x i - x j‖ ^ p)
      linarith
    intro i j
    rcases lt_trichotomy i j with hij | rfl | hji
    · have := abs_le.mp (hpair i j hij)
      exact ⟨by linarith, by linarith⟩
    · simp only [sub_self, norm_zero, Real.zero_rpow hp0.ne']
      exact ⟨by linarith, by linarith⟩
    · have := abs_le.mp (hpair j i hji)
      rw [norm_sub_rev (x i) (x j), norm_sub_rev (y i) (y j)]
      exact ⟨by linarith, by linarith⟩

/-- Cell-averaging `(ε, p)`-isometric dimension reduction for uniformly `L_∞`-bounded tuples in
`L_p(μ)`. -/
theorem exists_cellAvg_lp_epsIsometric (p : ℝ) (hp : 1 ≤ p) {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {n : ℕ} (x : Fin n → Lp ℝ (ENNReal.ofReal p) μ)
    {L : ℝ} (hL : 0 ≤ L) (hxL : ∀ i, eLpNorm (x i : Ω → ℝ) ⊤ μ ≤ ENNReal.ofReal L)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ (d : ℕ) (S : Fin d → Set Ω),
      (d : ℝ) ≤ 32 * Real.exp 1 ^ 2 * (2 * L) ^ (2 * p) * Real.log n / ε ^ 2 ∧
      (∀ s, MeasurableSet (S s) ∧ 0 < μ.real (S s)) ∧
      let y : Fin n → PiLp (ENNReal.ofReal p) (fun _ : Fin d ↦ ℝ) :=
        fun i ↦ cellAvgOp p hp μ S (x i)
      ∀ i j : Fin n, ‖x i - x j‖ ^ p - ε ≤ ‖y i - y j‖ ^ p ∧
        ‖y i - y j‖ ^ p ≤ ‖x i - x j‖ ^ p + ε := by
  obtain ⟨d, _, _, A, t, z, hd, hA, _, _, hdist⟩ :=
    exists_greedy_cellAvg_lp_epsIsometric p hp μ x hL hxL hε0 hε1
  exact ⟨d, fun s ↦ A (PiLp.greedyTopIndices t z d s), hd, fun s ↦ hA _, hdist⟩

/-- Finite-`L` form of `(ε, p)`-isometric dimension reduction into `ℓ_p^d` for uniformly
`L_∞`-bounded tuples in `L_p(μ)`. -/
theorem exists_lp_epsIsometric_of_eLpNorm_top_le (p : ℝ) (hp : 1 ≤ p) {Ω : Type*}
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {n : ℕ}
    (x : Fin n → Lp ℝ (ENNReal.ofReal p) μ) {L : ℝ} (hL : 0 ≤ L)
    (hxL : ∀ i, eLpNorm (x i : Ω → ℝ) ⊤ μ ≤ ENNReal.ofReal L) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ (d : ℕ) (y : Fin n → PiLp (ENNReal.ofReal p) (fun _ : Fin d ↦ ℝ)),
      (d : ℝ) ≤ 32 * Real.exp 1 ^ 2 * (2 * L) ^ (2 * p) * Real.log n / ε ^ 2 ∧
      ∀ i j : Fin n, ‖x i - x j‖ ^ p - ε ≤ ‖y i - y j‖ ^ p ∧
        ‖y i - y j‖ ^ p ≤ ‖x i - x j‖ ^ p + ε := by
  obtain ⟨d, S, hd, _, hdist⟩ := exists_cellAvg_lp_epsIsometric p hp μ x hL hxL hε0 hε1
  exact ⟨d, fun i ↦ cellAvgOp p hp μ S (x i), hd, hdist⟩

/-- `(ε, p)`-isometric dimension reduction into `ℓ_p^d` for tuples in `L_p(μ)` with
`L = sup_i ‖x i‖_{L_∞(μ)} ∈ [0, ∞]`. -/
theorem exists_lp_epsIsometric_of_eLpNorm_top (p : ℝ) (hp : 1 ≤ p) {Ω : Type*}
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {n : ℕ}
    (x : Fin n → Lp ℝ (ENNReal.ofReal p) μ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    let L : ℝ≥0∞ := Finset.univ.sup fun i ↦ eLpNorm (x i : Ω → ℝ) ⊤ μ
    ∃ (d : ℕ) (y : Fin n → PiLp (ENNReal.ofReal p) (fun _ : Fin d ↦ ℝ)),
      (d : ℝ≥0∞) ≤ ENNReal.ofReal (32 * Real.exp 1 ^ 2) * (2 * L) ^ (2 * p) *
        ENNReal.ofReal (Real.log n / ε ^ 2) ∧
      ∀ i j : Fin n, ‖x i - x j‖ ^ p - ε ≤ ‖y i - y j‖ ^ p ∧
        ‖y i - y j‖ ^ p ≤ ‖x i - x j‖ ^ p + ε := by
  intro L
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  by_cases hn2 : n < 2
  · refine ⟨0, fun _ ↦ 0, by simp, fun i j ↦ ?_⟩
    have hij : i = j := Fin.ext (by omega)
    simp only [hij, sub_self, norm_zero, Real.zero_rpow hp0.ne']
    exact ⟨by linarith, by linarith⟩
  · have hn2' : 2 ≤ n := Nat.le_of_not_lt hn2
    by_cases hLtop : L = ⊤
    · have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn2')
      have hRHS_top : ENNReal.ofReal (32 * Real.exp 1 ^ 2) * (2 * L) ^ (2 * p) *
          ENNReal.ofReal (Real.log n / ε ^ 2) = ⊤ := by
        rw [hLtop, ENNReal.mul_top (by norm_num), ENNReal.top_rpow_of_pos (by positivity),
          ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne',
          ENNReal.top_mul (ENNReal.ofReal_pos.mpr (by positivity)).ne']
      let R : ℝ := ∑ i : Fin n, ‖x i‖
      have hx_le_R : ∀ i, ‖x i‖ ≤ R + 1 := fun i ↦
        (Finset.single_le_sum (fun j _ ↦ norm_nonneg (x j)) (Finset.mem_univ i)).trans (by linarith)
      let C₀ : ℝ := p * (2 * (R + 1)) ^ (p - 1) + 1
      have hC₀_pos : 0 < C₀ := by
        have hR_nn : 0 ≤ R := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
        have : 0 ≤ p * (2 * (R + 1)) ^ (p - 1) :=
          mul_nonneg hp0.le (Real.rpow_nonneg (by linarith) _)
        linarith
      let δ : ℝ := min (1 / 2) (ε / (8 * C₀))
      have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
      choose gs hgs_lt hgs_mem using fun i : Fin n ↦
        (Lp.memLp (x i)).exists_simpleFunc_eLpNorm_sub_lt ENNReal.ofReal_ne_top
          (ENNReal.ofReal_pos.mpr hδ_pos).ne'
      let g : Fin n → Lp ℝ (ENNReal.ofReal p) μ := fun i ↦ (hgs_mem i).toLp (gs i)
      have hxg_lt : ∀ i, ‖x i - g i‖ < δ := fun i ↦
        eLpNorm_toLp_sub_lt (hgs_mem i) hδ_pos.le (hgs_lt i)
      let L' : ℝ := ∑ i : Fin n, ∑ v ∈ (gs i).range, |v|
      have hL'_nn : 0 ≤ L' := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      have hgL' : ∀ i, eLpNorm (g i : Ω → ℝ) ⊤ μ ≤ ENNReal.ofReal L' := fun i ↦ by
        rw [eLpNorm_congr_ae (hgs_mem i).coeFn_toLp,
          eLpNorm_exponent_top (hgs_mem i).aestronglyMeasurable]
        refine eLpNormEssSup_le_of_ae_eNorm_bound (ae_of_all _ fun ω ↦ ?_)
        have hle_i : |gs i ω| ≤ ∑ v ∈ (gs i).range, |v| :=
          Finset.single_le_sum (fun _ _ ↦ abs_nonneg _) (SimpleFunc.mem_range_self _ _)
        have hle_L' : ∑ v ∈ (gs i).range, |v| ≤ L' :=
          Finset.single_le_sum (f := fun j ↦ ∑ v ∈ (gs j).range, |v|)
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
        rw [Real.eNorm_eq_ofReal_abs]
        exact ENNReal.ofReal_le_ofReal (hle_i.trans hle_L')
      obtain ⟨d, y, _, hdist_g⟩ := exists_lp_epsIsometric_of_eLpNorm_top_le p hp μ g hL'_nn hgL'
        (half_pos hε0) (by linarith)
      refine ⟨d, y, hRHS_top ▸ le_top, fun i j ↦ ?_⟩
      have hg_norm : ∀ k, ‖g k‖ ≤ R + 1 := fun k ↦ by
        have htri : ‖g k‖ ≤ ‖x k‖ + ‖x k - g k‖ := by
          have heq : g k = x k - (x k - g k) := by abel
          calc ‖g k‖ = ‖x k - (x k - g k)‖ := by conv_lhs => rw [heq]
            _ ≤ ‖x k‖ + ‖x k - g k‖ := norm_sub_le _ _
        have hle1 : ‖x k‖ ≤ R :=
          Finset.single_le_sum (fun j _ ↦ norm_nonneg (x j)) (Finset.mem_univ k)
        have hle2 : δ ≤ 1 / 2 := min_le_left _ _
        linarith [hxg_lt k]
      have hbd_R : p * (2 * (R + 1)) ^ (p - 1) * (2 * δ) ≤ ε / 2 := by
        have hR_nn : 0 ≤ R := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
        have hC₀_le : p * (2 * (R + 1)) ^ (p - 1) ≤ C₀ := by dsimp [C₀]; linarith
        have hδ_le : δ ≤ ε / (8 * C₀) := min_le_right _ _
        calc p * (2 * (R + 1)) ^ (p - 1) * (2 * δ)
            ≤ C₀ * (2 * (ε / (8 * C₀))) :=
              mul_le_mul hC₀_le (by linarith) (by positivity) hC₀_pos.le
          _ = ε / 4 := by field_simp [hC₀_pos.ne']; ring
          _ ≤ ε / 2 := by linarith
      have herr := abs_le.mp (lp_dist_rpow_sub_le hp (hx_le_R i) (hx_le_R j)
        (hg_norm i) (hg_norm j) (hxg_lt i) (hxg_lt j) hbd_R)
      rcases hdist_g i j with ⟨h1, h2⟩
      exact ⟨by linarith, by linarith⟩
    · have hxL : ∀ i, eLpNorm (x i : Ω → ℝ) ⊤ μ ≤ ENNReal.ofReal L.toReal := fun i ↦ by
        rw [ENNReal.ofReal_toReal hLtop]
        exact Finset.le_sup (f := fun j ↦ eLpNorm (x j : Ω → ℝ) ⊤ μ) (Finset.mem_univ i)
      obtain ⟨d, y, hd, hdist⟩ :=
        exists_lp_epsIsometric_of_eLpNorm_top_le p hp μ x ENNReal.toReal_nonneg hxL hε0 hε1
      refine ⟨d, y, ?_, hdist⟩
      have hcast : (d : ℝ≥0∞) = ENNReal.ofReal (d : ℝ) := by simp
      have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
      rw [hcast]
      refine (ENNReal.ofReal_le_ofReal hd).trans_eq ?_
      rw [show 32 * Real.exp 1 ^ 2 * (2 * L.toReal) ^ (2 * p) * Real.log n / ε ^ 2 =
          (32 * Real.exp 1 ^ 2) * (2 * L.toReal) ^ (2 * p) * (Real.log n / ε ^ 2) by ring,
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
      congr 1
      congr 1
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_toReal hLtop]

/-- Non-degenerate non-Hilbertian witness in `L_3(μ_4)`: the Rademacher pair `![1, 1, -1, -1]`
and `![1, -1, 1, -1]` satisfies `‖x 0 - x 1‖ ^ 3 = 4`, uniform `L_∞` bound `1`, and admits a
positive-dimensional cell-average `(1 / 2, 3)`-isometric embedding into `ℓ_3^d` preserving
strict positivity of distance. -/
theorem uniformFinMeasure_four_bounded_witness :
    let μ := uniformFinMeasure 4
    let x : Fin 2 → Lp ℝ (ENNReal.ofReal 3) μ :=
      ![(memLp_uniformFinMeasure 4 (ENNReal.ofReal 3) ![1, 1, -1, -1]).toLp ![1, 1, -1, -1],
        (memLp_uniformFinMeasure 4 (ENNReal.ofReal 3) ![1, -1, 1, -1]).toLp ![1, -1, 1, -1]]
    IsProbabilityMeasure μ ∧
    ‖x 0 - x 1‖ ^ (3 : ℝ) = 4 ∧
    (∀ i, eLpNorm (x i : Fin 4 → ℝ) ⊤ μ ≤ ENNReal.ofReal 1) ∧
    ∃ (d : ℕ) (S : Fin d → Set (Fin 4)),
      0 < d ∧
      (d : ℝ) ≤ 32 * Real.exp 1 ^ 2 * (2 * 1) ^ (2 * (3 : ℝ)) * Real.log 2 / (1 / 2) ^ 2 ∧
      (∀ s, MeasurableSet (S s) ∧ 0 < μ.real (S s)) ∧
      let y : Fin 2 → PiLp (ENNReal.ofReal 3) (fun _ : Fin d ↦ ℝ) :=
        fun i ↦ cellAvgOp 3 (by norm_num) μ S (x i)
      0 < ‖y 0 - y 1‖ ∧
      ‖x 0 - x 1‖ ^ (3 : ℝ) - 1 / 2 ≤ ‖y 0 - y 1‖ ^ (3 : ℝ) ∧
      ‖y 0 - y 1‖ ^ (3 : ℝ) ≤ ‖x 0 - x 1‖ ^ (3 : ℝ) + 1 / 2 := by
  let μ := uniformFinMeasure 4
  let x₀ := (memLp_uniformFinMeasure 4 (ENNReal.ofReal 3) ![1, 1, -1, -1]).toLp ![1, 1, -1, -1]
  let x₁ := (memLp_uniformFinMeasure 4 (ENNReal.ofReal 3) ![1, -1, 1, -1]).toLp ![1, -1, 1, -1]
  let x : Fin 2 → Lp ℝ (ENNReal.ofReal 3) μ := ![x₀, x₁]
  have hdiff_pow : ‖x 0 - x 1‖ ^ (3 : ℝ) = 4 := by
    have hsub_eq : x 0 - x 1 =
        (memLp_uniformFinMeasure 4 (ENNReal.ofReal 3) (![1, 1, -1, -1] - ![1, -1, 1, -1])).toLp
          (![1, 1, -1, -1] - ![1, -1, 1, -1]) :=
      ((memLp_uniformFinMeasure 4 (ENNReal.ofReal 3) _).toLp_sub
        (memLp_uniformFinMeasure 4 (ENNReal.ofReal 3) _)).symm
    rw [hsub_eq, norm_toLp_uniformFinMeasure_eq 4
        (ENNReal.ofReal_ne_zero_iff.mpr (by norm_num)) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (by norm_num), ← Real.rpow_mul (by positivity),
      one_div_mul_cancel (by norm_num), Real.rpow_one]
    norm_num [Fin.sum_univ_four]
  have hx_top : ∀ i, eLpNorm (x i : Fin 4 → ℝ) ⊤ μ ≤ ENNReal.ofReal 1 := fun i ↦ by
    have bound_vec : ∀ a : Fin 4 → ℝ, (∀ k, |a k| ≤ 1) →
        eLpNorm ((memLp_uniformFinMeasure 4 (ENNReal.ofReal 3) a).toLp a : Fin 4 → ℝ) ⊤ μ ≤
          ENNReal.ofReal 1 := fun a ha ↦ by
      rw [eLpNorm_congr_ae (memLp_uniformFinMeasure 4 _ a).coeFn_toLp,
        eLpNorm_exponent_top Measurable.of_discrete.aestronglyMeasurable]
      refine eLpNormEssSup_le_of_ae_eNorm_bound (ae_of_all _ fun k ↦ ?_)
      rw [Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (ha k)
    fin_cases i
    · exact bound_vec _ fun k ↦ by fin_cases k <;> norm_num
    · exact bound_vec _ fun k ↦ by fin_cases k <;> norm_num
  obtain ⟨d, S, hd_le, hS_spec, hdist⟩ := exists_cellAvg_lp_epsIsometric 3 (by norm_num) μ x
    zero_le_one hx_top (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  let y : Fin 2 → PiLp (ENNReal.ofReal 3) (fun _ : Fin d ↦ ℝ) :=
    fun i ↦ cellAvgOp 3 (by norm_num) μ S (x i)
  have hy_pow_pos : 0 < ‖y 0 - y 1‖ ^ (3 : ℝ) := by
    have h := (hdist 0 1).1
    rw [hdiff_pow] at h
    linarith
  have hy_pos : 0 < ‖y 0 - y 1‖ := by
    have : Fact (1 ≤ ENNReal.ofReal 3) := ⟨by norm_num⟩
    by_contra hle
    have h0 : ‖y 0 - y 1‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg (y 0 - y 1))
    rw [h0, Real.zero_rpow (by norm_num)] at hy_pow_pos
    exact lt_irrefl 0 hy_pow_pos
  have hd_pos : 0 < d := by
    have : Fact (1 ≤ ENNReal.ofReal 3) := ⟨by norm_num⟩
    by_contra h0
    have hd0 : d = 0 := by omega
    subst hd0
    have hsub : y 0 - y 1 = 0 := Subsingleton.elim _ _
    rw [hsub, norm_zero] at hy_pos
    exact lt_irrefl 0 hy_pos
  exact ⟨inferInstance, hdiff_pow, hx_top, d, S, hd_pos, hd_le, hS_spec, hy_pos,
    (hdist 0 1).1, (hdist 0 1).2⟩

end BoundedProp

end Papers.arxiv_2109_06602

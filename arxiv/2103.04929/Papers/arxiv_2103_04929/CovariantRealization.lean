module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arash Ghaani Farashahi, "Banach Convolution
   Modules of Group Algebras on Covariant Functions of Characters of Normal Subgroups",
   arXiv:2103.04929, https://arxiv.org/abs/2103.04929. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_04929.BanachCompletion

import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Pointwise Function Realization of `CovariantLp` (`arXiv:2103.04929`, Section 4, Part 2b)

This module constructs the locally almost everywhere `ξ`-covariant function realization
`covariantLpToFun : CovariantLp hN μG μN ξ p → G → ℂ` via rapid Cauchy series, proves pointwise
almost-everywhere coset convergence for arbitrary summable-step sequences and subsequence
extraction, and establishes the quotient `L^p` norm formula
`‖𝔄‖^p = ∫_{G/N} quotientNorm N (covariantLpToFun ... 𝔄) q ^ p dλ_{G/N}(q)` (`main.tex` lines
375–392) of Arash Ghaani Farashahi, *"Banach Convolution Modules of Group Algebras on Covariant
Functions of Characters of Normal Subgroups"* (`arXiv:2103.04929v1`), under standard Lean axioms.

## Main declarations

- `quotientNorm`: coset norm representative `q ↦ ‖f (Quotient.out q)‖` on `G ⧸ N`.
- `seriesRealization`, `covariantLpRapidSeq`, `covariantLpToFun`: canonical `ξ`-covariant
  pointwise realization of elements of `CovariantLp`.
- `ae_quotient_tendsto_of_summable_covariantLp`, `locallyAE_tendsto_of_summable_covariantLp`,
  `exists_subseq_locallyAE_tendsto_covariantLpToFun`: locally almost everywhere convergence to
  `covariantLpToFun`.
- `norm_covariantLp_eq_eLpNorm`, `norm_covariantLp_rpow_eq_integral`: integral norm identity on
  `L^p_ξ(G, N)`.

## Source correspondence

- `main.tex` (`arXiv:2103.04929v1`, Section 4):
  - `main.tex:375–392` (Remark ``): `quotientNorm`, `covariantLpToFun`,
    `isCovariant_covariantLpToFun`, `ae_quotient_tendsto_of_summable_covariantLp`,
    `locallyAE_tendsto_of_summable_covariantLp`, `exists_subseq_locallyAE_tendsto_covariantLpToFun`,
    `memLp_quotientNorm_covariantLpToFun`, `norm_covariantLp_rpow_eq_integral`.

## Formalization Notes

None.
-/

open Set Filter Function TopologicalSpace MeasureTheory CompactlySupportedContinuousMap
open scoped Topology Pointwise ENNReal NNReal CompactlySupported

namespace Papers.arxiv_2103_04929

public section

private lemma t2Space_quotient_of_isClosed_realization {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {N : Subgroup G} (hN : IsClosed (N : Set G)) : T2Space (G ⧸ N) := by
  rw [t2_iff_isClosed_diagonal, ← ((QuotientGroup.isOpenQuotientMap_mk (N := N)).prodMap
    (QuotientGroup.isOpenQuotientMap_mk (N := N))).isQuotientMap.isClosed_preimage]
  have hpre : (Prod.map (QuotientGroup.mk : G → G ⧸ N) QuotientGroup.mk) ⁻¹'
      Set.diagonal (G ⧸ N) = (fun p : G × G ↦ p.1⁻¹ * p.2) ⁻¹' (N : Set G) := by
    ext ⟨a, b⟩; simp [Set.mem_diagonal_iff, QuotientGroup.eq]
  rw [hpre]; exact hN.preimage (continuous_fst.inv.mul continuous_snd)

/-! ### Function realization of `CovariantLp` up to `LocallyAE` -/

section QuotientNorm

variable {G : Type*} [Group G] (N : Subgroup G)

/-- Coset norm representative `q ↦ ‖f (Quotient.out q)‖` on `G ⧸ N`; when `‖f ·‖` is right
`N`-invariant (in particular for `ξ`-covariant `f`), this satisfies `quotientNorm N f (x : G ⧸ N) =
‖f x‖` for every `x : G`. -/
noncomputable def quotientNorm (f : G → ℂ) (q : G ⧸ N) : ℝ := ‖f (Quotient.out q)‖

/-- Unfolding equation for `quotientNorm`. -/
theorem quotientNorm_def (f : G → ℂ) (q : G ⧸ N) :
    quotientNorm N f q = ‖f (Quotient.out q)‖ := by rfl

/-- Nonnegativity of `quotientNorm`. -/
theorem quotientNorm_nonneg (f : G → ℂ) (q : G ⧸ N) : 0 ≤ quotientNorm N f q := norm_nonneg _

variable {N}

/-- Coset evaluation of `quotientNorm` for functions with right `N`-invariant norm. -/
theorem quotientNorm_mk_of_norm_mul {f : G → ℂ}
    (hnorm : ∀ (x : G) (s : N), ‖f (x * (s : G))‖ = ‖f x‖) (x : G) :
    quotientNorm N f (x : G ⧸ N) = ‖f x‖ := by
  rw [quotientNorm_def]
  have hrel : x⁻¹ * Quotient.out (x : G ⧸ N) ∈ N := by
    rw [← QuotientGroup.eq]; exact (QuotientGroup.out_eq' (x : G ⧸ N)).symm
  let s : N := ⟨x⁻¹ * Quotient.out (x : G ⧸ N), hrel⟩
  have hmul : x * (s : G) = Quotient.out (x : G ⧸ N) := mul_inv_cancel_left x _
  rw [← hmul, hnorm x s]

/-- Agreement of `quotientNorm` with `descendCoset` for functions with right `N`-invariant norm. -/
theorem quotientNorm_eq_descendCoset {f : G → ℂ}
    (hnorm : ∀ (x : G) (s : N), ‖f (x * (s : G))‖ = ‖f x‖) :
    quotientNorm N f = descendCoset (fun x : G ↦ ‖f x‖) hnorm := by
  ext q; induction q using QuotientGroup.induction_on with
  | H x => exact quotientNorm_mk_of_norm_mul hnorm x

/-- Coset evaluation of `quotientNorm` for right `ξ`-covariant functions. -/
theorem quotientNorm_mk_of_isCovariant [TopologicalSpace G] {ξ : PontryaginDual N} {f : G → ℂ}
    (hf : IsCovariant ξ f) (x : G) : quotientNorm N f (x : G ⧸ N) = ‖f x‖ :=
  quotientNorm_mk_of_norm_mul (fun y s ↦ by rw [hf y s, norm_mul, Circle.norm_coe, one_mul]) x

end QuotientNorm

section PureSeries

variable {G : Type*} [Group G] [TopologicalSpace G] {N : Subgroup G}

private lemma continuous_quotientNorm_covariantSpace {ξ : PontryaginDual N}
    (ψ : CovariantSpace G N ξ) : Continuous (quotientNorm N ψ) := by
  rw [quotientNorm_eq_descendCoset ψ.norm_mul_subgroup]
  exact continuous_descendCoset ψ.continuous.norm ψ.norm_mul_subgroup

/-- Pointwise series realization on `G` built from a sequence `ψ : ℕ → CovariantSpace G N ξ`:
equal to `ψ 0 x + ∑' k, (ψ (k + 1) x - ψ k x)` where the step norms are summable, and `0` on the
coset singular set. -/
noncomputable def seriesRealization {ξ : PontryaginDual N} (ψ : ℕ → CovariantSpace G N ξ) (x : G) :
    ℂ :=
  if ∑' k : ℕ, ‖(ψ (k + 1) - ψ k) x‖ₑ = ∞ then 0
  else ψ 0 x + ∑' k : ℕ, (ψ (k + 1) x - ψ k x)

private lemma seriesRealization_isCovariant {ξ : PontryaginDual N}
    (ψ : ℕ → CovariantSpace G N ξ) : IsCovariant ξ (seriesRealization ψ) := by
  intro x s
  have hnorm_eq : (∑' k : ℕ, ‖(ψ (k + 1) - ψ k) (x * (s : G))‖ₑ) =
      ∑' k : ℕ, ‖(ψ (k + 1) - ψ k) x‖ₑ := tsum_congr fun k ↦ by
    simp only [eNorm_eq_nnNorm, ENNReal.coe_inj, ← norm_toNNReal]
    rw [(ψ (k + 1) - ψ k).norm_mul_subgroup x s]
  dsimp only [seriesRealization]; rw [hnorm_eq]
  split_ifs with htop
  · simp
  · have hcov_term : ∀ k : ℕ, ψ (k + 1) (x * (s : G)) - ψ k (x * (s : G)) =
        (ξ s : ℂ) * (ψ (k + 1) x - ψ k x) := fun k ↦ by
      simpa using (ψ (k + 1) - ψ k).isCovariant x s
    simp_rw [hcov_term, (ψ 0).isCovariant x s, tsum_mul_left]; ring

private lemma summable_step_of_tsum_enorm_ne_top {ξ : PontryaginDual N}
    (ψ : ℕ → CovariantSpace G N ξ) {x : G} (hx : (∑' k : ℕ, ‖(ψ (k + 1) - ψ k) x‖ₑ) ≠ ∞) :
    Summable fun k : ℕ ↦ ψ (k + 1) x - ψ k x := by
  refine Summable.of_norm ?_
  have hnn : Summable fun k : ℕ ↦ ‖(ψ (k + 1) - ψ k) x‖₊ :=
    ENNReal.tsum_coe_ne_top_iff_summable.mp (by simpa [eNorm_eq_nnNorm] using hx)
  exact (NNReal.summable_coe.mpr hnn).congr fun _ ↦ rfl

private lemma tendsto_seriesRealization_of_tsum_enorm_ne_top {ξ : PontryaginDual N}
    (ψ : ℕ → CovariantSpace G N ξ) {x : G} (hx : (∑' k : ℕ, ‖(ψ (k + 1) - ψ k) x‖ₑ) ≠ ∞) :
    Tendsto (fun n ↦ ψ n x) atTop (𝓝 (seriesRealization ψ x)) := by
  have hsum := (summable_step_of_tsum_enorm_ne_top ψ hx).hasSum
  have htele : ∀ n : ℕ, ψ n x = ψ 0 x + ∑ k ∈ Finset.range n, (ψ (k + 1) x - ψ k x) := fun n ↦ by
    induction n with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ← add_assoc, ← ih]; abel
  have htend := tendsto_const_nhds.add hsum.tendsto_sum_nat (a := ψ 0 x)
  rw [show seriesRealization ψ x = ψ 0 x + ∑' k : ℕ, (ψ (k + 1) x - ψ k x) from
    ite_eq_right_iff.mpr fun htop ↦ absurd htop hx]
  exact htend.congr fun n ↦ (htele n).symm

private lemma measurable_seriesRealization [MeasurableSpace G] [BorelSpace G] {ξ : PontryaginDual N}
    (ψ : ℕ → CovariantSpace G N ξ) : Measurable (seriesRealization ψ) := by
  let S : Set G := {x : G | (∑' k : ℕ, ‖(ψ (k + 1) - ψ k) x‖ₑ) ≠ ∞}
  have hS_meas : MeasurableSet S :=
    ((Measurable.tsum fun k ↦ (ψ (k + 1) - ψ k).continuous.eNorm.measurable)
      (measurableSet_singleton ∞)).compl
  refine measurable_of_tendsto_metrizable (f := fun n : ℕ ↦ S.indicator (ψ n))
    (fun n ↦ (ψ n).continuous.measurable.indicator hS_meas) ?_
  rw [tendsto_pi_nhds]; intro x
  by_cases hx : x ∈ S
  · simp only [Set.indicator_of_mem hx]; exact tendsto_seriesRealization_of_tsum_enorm_ne_top ψ hx
  · have htop : (∑' k : ℕ, ‖(ψ (k + 1) - ψ k) x‖ₑ) = ∞ := not_ne_iff.mp hx
    simp only [Set.indicator_of_notMem hx, seriesRealization, htop, ↓reduceIte]
    exact tendsto_const_nhds

/-- Predicate characterizing `ξ`-covariant functions on `G` obtained as pointwise limits of
coset-measurable truncations of sequences in `𝒞_ξ(G, N)`, ensuring Borel measurability of
`quotientNorm N (f₁ - f₂)` on `G ⧸ N` without second-countability assumptions. -/
private def HasQuotientApprox [MeasurableSpace (G ⧸ N)] (ξ : PontryaginDual N) (f : G → ℂ) : Prop :=
  IsCovariant ξ f ∧ ∃ (g : ℕ → CovariantSpace G N ξ) (SQ : Set (G ⧸ N)),
    MeasurableSet SQ ∧ ∀ x : G,
      Tendsto (fun n ↦ ((QuotientGroup.mk : G → G ⧸ N) ⁻¹' SQ).indicator (g n) x)
        atTop (𝓝 (f x))

private lemma hasQuotientApprox_covariantSpace [MeasurableSpace (G ⧸ N)] {ξ : PontryaginDual N}
    (φ : CovariantSpace G N ξ) : HasQuotientApprox ξ φ :=
  ⟨φ.isCovariant', fun _ ↦ φ, Set.univ, MeasurableSet.univ, fun _ ↦ by simp⟩

private lemma hasQuotientApprox_seriesRealization [MeasurableSpace (G ⧸ N)] [BorelSpace (G ⧸ N)]
    {ξ : PontryaginDual N} (ψ : ℕ → CovariantSpace G N ξ) :
    HasQuotientApprox ξ (seriesRealization ψ) := by
  let B : G ⧸ N → ℝ≥0∞ := fun q ↦
    ∑' k : ℕ, ENNReal.ofReal (quotientNorm N ⇑(ψ (k + 1) - ψ k) q)
  have hB_meas : Measurable B := Measurable.tsum fun k ↦
    ENNReal.measurable_ofReal.comp
      (continuous_quotientNorm_covariantSpace (ψ (k + 1) - ψ k)).measurable
  let SQ : Set (G ⧸ N) := {q | B q ≠ ∞}
  refine ⟨seriesRealization_isCovariant ψ, ψ, SQ,
    (hB_meas (measurableSet_singleton ∞)).compl, fun x ↦ ?_⟩
  have hBx : B (x : G ⧸ N) = ∑' k : ℕ, ‖(ψ (k + 1) - ψ k) x‖ₑ :=
    tsum_congr fun k ↦ by
      rw [quotientNorm_mk_of_isCovariant (ψ (k + 1) - ψ k).isCovariant' x, ofReal_norm]
  by_cases hx : (x : G ⧸ N) ∈ SQ
  · have hx' : x ∈ (QuotientGroup.mk : G → G ⧸ N) ⁻¹' SQ := hx
    simp only [Set.indicator_of_mem hx']
    exact tendsto_seriesRealization_of_tsum_enorm_ne_top ψ (hBx ▸ hx)
  · have hx' : x ∉ (QuotientGroup.mk : G → G ⧸ N) ⁻¹' SQ := hx
    have htop : (∑' k : ℕ, ‖(ψ (k + 1) - ψ k) x‖ₑ) = ∞ := hBx ▸ not_ne_iff.mp hx
    simp only [Set.indicator_of_notMem hx', seriesRealization, htop, ↓reduceIte]
    exact tendsto_const_nhds

private lemma measurable_quotientNorm_sub_of_hasQuotientApprox [MeasurableSpace (G ⧸ N)]
    [BorelSpace (G ⧸ N)] {ξ : PontryaginDual N} {f₁ f₂ : G → ℂ}
    (hf₁ : HasQuotientApprox ξ f₁) (hf₂ : HasQuotientApprox ξ f₂) :
    Measurable (quotientNorm N (f₁ - f₂)) := by
  obtain ⟨hc₁, g₁, S₁, hS₁, ht₁⟩ := hf₁
  obtain ⟨hc₂, g₂, S₂, hS₂, ht₂⟩ := hf₂
  let approx : ℕ → G ⧸ N → ℝ := fun n q ↦
    (S₁ ∩ S₂).indicator (quotientNorm N ⇑(g₁ n - g₂ n)) q +
      (S₁ \ S₂).indicator (quotientNorm N ⇑(g₁ n)) q +
      (S₂ \ S₁).indicator (quotientNorm N ⇑(g₂ n)) q
  have hmeas : ∀ n, Measurable (approx n) := fun n ↦
    (((continuous_quotientNorm_covariantSpace (g₁ n - g₂ n)).measurable.indicator
      (hS₁.inter hS₂)).add
      ((continuous_quotientNorm_covariantSpace (g₁ n)).measurable.indicator
        (hS₁.diff hS₂))).add
      ((continuous_quotientNorm_covariantSpace (g₂ n)).measurable.indicator (hS₂.diff hS₁))
  refine measurable_of_tendsto_metrizable hmeas ?_
  rw [tendsto_pi_nhds]; intro q
  induction q using QuotientGroup.induction_on with | H x =>
  have hc_sub : IsCovariant ξ (f₁ - f₂) := fun y s ↦ by
    simp only [Pi.sub_apply, hc₁ y s, hc₂ y s]; ring
  rw [quotientNorm_mk_of_isCovariant hc_sub x]
  refine (((ht₁ x).sub (ht₂ x)).norm).congr fun n ↦ ?_
  dsimp only [approx]
  by_cases h1 : (x : G ⧸ N) ∈ S₁ <;> by_cases h2 : (x : G ⧸ N) ∈ S₂
  · rw [Set.indicator_of_mem (s := QuotientGroup.mk ⁻¹' S₁) h1,
      Set.indicator_of_mem (s := QuotientGroup.mk ⁻¹' S₂) h2,
      Set.indicator_of_mem (s := S₁ ∩ S₂) ⟨h1, h2⟩,
      Set.indicator_of_notMem (s := S₁ \ S₂) (fun h ↦ h.2 h2),
      Set.indicator_of_notMem (s := S₂ \ S₁) (fun h ↦ h.2 h1), add_zero, add_zero,
      quotientNorm_mk_of_isCovariant (g₁ n - g₂ n).isCovariant' x, CovariantSpace.coe_sub,
      Pi.sub_apply]
  · rw [Set.indicator_of_mem (s := QuotientGroup.mk ⁻¹' S₁) h1,
      Set.indicator_of_notMem (s := QuotientGroup.mk ⁻¹' S₂) h2, sub_zero,
      Set.indicator_of_notMem (s := S₁ ∩ S₂) (fun h ↦ h2 h.2),
      Set.indicator_of_mem (s := S₁ \ S₂) ⟨h1, h2⟩,
      Set.indicator_of_notMem (s := S₂ \ S₁) (fun h ↦ h2 h.1), zero_add, add_zero,
      quotientNorm_mk_of_isCovariant (g₁ n).isCovariant' x]
  · rw [Set.indicator_of_notMem (s := QuotientGroup.mk ⁻¹' S₁) h1,
      Set.indicator_of_mem (s := QuotientGroup.mk ⁻¹' S₂) h2, zero_sub, norm_neg,
      Set.indicator_of_notMem (s := S₁ ∩ S₂) (fun h ↦ h1 h.1),
      Set.indicator_of_notMem (s := S₁ \ S₂) (fun h ↦ h1 h.1),
      Set.indicator_of_mem (s := S₂ \ S₁) ⟨h2, h1⟩, add_zero, zero_add,
      quotientNorm_mk_of_isCovariant (g₂ n).isCovariant' x]
  · rw [Set.indicator_of_notMem (s := QuotientGroup.mk ⁻¹' S₁) h1,
      Set.indicator_of_notMem (s := QuotientGroup.mk ⁻¹' S₂) h2, sub_zero, norm_zero,
      Set.indicator_of_notMem (s := S₁ ∩ S₂) (fun h ↦ h1 h.1),
      Set.indicator_of_notMem (s := S₁ \ S₂) (fun h ↦ h1 h.1),
      Set.indicator_of_notMem (s := S₂ \ S₁) (fun h ↦ h2 h.1), add_zero, add_zero]

end PureSeries

section FunctionRealization

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  {N : Subgroup G} [N.Normal] [MeasurableSpace (G ⧸ N)] [BorelSpace (G ⧸ N)]

private lemma memLp_quotientNorm_covariantSpace (hN : IsClosed (N : Set G))
    (μG : Measure G) (μN : Measure N) [μG.IsHaarMeasure] [μN.IsHaarMeasure]
    {ξ : PontryaginDual N} {p : ℝ} (ψ : CovariantSpace G N ξ) :
    MemLp (quotientNorm N ψ) (ENNReal.ofReal p) (normalQuotientHaar hN μG μN) := by
  have : T2Space (G ⧸ N) := t2Space_quotient_of_isClosed_realization hN
  obtain ⟨K, hKc, hK0⟩ := ψ.hasCompactQuotientSupport'
  refine (continuous_quotientNorm_covariantSpace ψ).memLp_of_hasCompactSupport
    (HasCompactSupport.intro' hKc hKc.isClosed fun q hq ↦ ?_)
  induction q using QuotientGroup.induction_on with
  | H y => simp [quotientNorm_mk_of_isCovariant ψ.isCovariant' y, hK0 y hq]

private lemma eLpNorm_quotientNorm_covariantSpace (hN : IsClosed (N : Set G))
    (μG : Measure G) (μN : Measure N) [μG.IsHaarMeasure] [μN.IsHaarMeasure]
    {ξ : PontryaginDual N} {p : ℝ} (hp : 0 < p) (ψ : CovariantSpace G N ξ) :
    eLpNorm (quotientNorm N ψ) (ENNReal.ofReal p) (normalQuotientHaar hN μG μN) =
      ENNReal.ofReal (covariantLpNorm hN μG μN p ψ) := by
  have heq : quotientNorm N ψ =
      descendCoset (fun y : G ↦ ‖ψ y‖) (fun y s ↦ ψ.norm_mul_subgroup y s) :=
    quotientNorm_eq_descendCoset ψ.norm_mul_subgroup
  rw [covariantLpNorm_eq_eLpNorm hN μG μN hp ψ, ← heq,
    ENNReal.ofReal_toReal (memLp_quotientNorm_covariantSpace hN μG μN ψ).eLpNorm_ne_top]

/-- Chosen rapid approximating sequence in `𝒞_ξ(G, N)` for `𝔄 : CovariantLp hN μG μN ξ p`
satisfying `‖ofCovariantSpace ... (ψ n) - 𝔄‖ < 2^{-(n+2)}`. -/
noncomputable def covariantLpRapidSeq (hN : IsClosed (N : Set G)) (μG : Measure G) (μN : Measure N)
    [μG.IsHaarMeasure] [μN.IsHaarMeasure] (ξ : PontryaginDual N) (p : ℝ) [Fact (1 ≤ p)]
    (𝔄 : CovariantLp hN μG μN ξ p) (n : ℕ) : CovariantSpace G N ξ :=
  Classical.choose <| exists_ofCovariantSpace_norm_sub_lt hN μG μN ξ p 𝔄
    (show 0 < (2⁻¹ : ℝ) ^ (n + 2) by positivity)

/-- Rapid error bound `‖ofCovariantSpace ... (covariantLpRapidSeq ... 𝔄 n) - 𝔄‖ < 2^{-(n+2)}`. -/
theorem norm_ofCovariantSpace_covariantLpRapidSeq_sub_lt (hN : IsClosed (N : Set G))
    (μG : Measure G) (μN : Measure N) [μG.IsHaarMeasure] [μN.IsHaarMeasure]
    (ξ : PontryaginDual N) (p : ℝ) [Fact (1 ≤ p)] (𝔄 : CovariantLp hN μG μN ξ p) (n : ℕ) :
    ‖ofCovariantSpace hN μG μN ξ p (covariantLpRapidSeq hN μG μN ξ p 𝔄 n) - 𝔄‖ <
      (2⁻¹ : ℝ) ^ (n + 2) :=
  Classical.choose_spec <| exists_ofCovariantSpace_norm_sub_lt hN μG μN ξ p 𝔄
    (show 0 < (2⁻¹ : ℝ) ^ (n + 2) by positivity)

/-- Convergence of `covariantLpRapidSeq` to `𝔄` in `CovariantLp hN μG μN ξ p`. -/
theorem tendsto_covariantLpRapidSeq (hN : IsClosed (N : Set G)) (μG : Measure G) (μN : Measure N)
    [μG.IsHaarMeasure] [μN.IsHaarMeasure] (ξ : PontryaginDual N) (p : ℝ) [Fact (1 ≤ p)]
    (𝔄 : CovariantLp hN μG μN ξ p) :
    Tendsto (fun n ↦ ofCovariantSpace hN μG μN ξ p (covariantLpRapidSeq hN μG μN ξ p 𝔄 n))
      atTop (𝓝 𝔄) :=
  tendsto_iff_norm_sub_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun n ↦ (norm_ofCovariantSpace_covariantLpRapidSeq_sub_lt hN μG μN ξ p 𝔄 n).le) <|
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num : (2⁻¹ : ℝ) < 1)).comp
      (tendsto_add_atTop_nat 2)

/-- Step-norm bound
`covariantLpNorm ... (covariantLpRapidSeq ... (n+1) - covariantLpRapidSeq ... n) < 2^{-(n+1)}`. -/
theorem covariantLpNorm_covariantLpRapidSeq_step_lt (hN : IsClosed (N : Set G)) (μG : Measure G)
    (μN : Measure N) [μG.IsHaarMeasure] [μN.IsHaarMeasure] (ξ : PontryaginDual N) (p : ℝ)
    [Fact (1 ≤ p)] (𝔄 : CovariantLp hN μG μN ξ p) (n : ℕ) :
    covariantLpNorm hN μG μN p
        (covariantLpRapidSeq hN μG μN ξ p 𝔄 (n + 1) - covariantLpRapidSeq hN μG μN ξ p 𝔄 n) <
      (2⁻¹ : ℝ) ^ (n + 1) := by
  rw [← norm_ofCovariantSpace, map_sub]
  calc
    ‖ofCovariantSpace hN μG μN ξ p (covariantLpRapidSeq hN μG μN ξ p 𝔄 (n + 1)) -
        ofCovariantSpace hN μG μN ξ p (covariantLpRapidSeq hN μG μN ξ p 𝔄 n)‖
        = ‖(ofCovariantSpace hN μG μN ξ p (covariantLpRapidSeq hN μG μN ξ p 𝔄 (n + 1)) - 𝔄) -
            (ofCovariantSpace hN μG μN ξ p (covariantLpRapidSeq hN μG μN ξ p 𝔄 n) - 𝔄)‖ := by
          congr 1; abel
    _ < (2⁻¹ : ℝ) ^ (n + 3) + (2⁻¹ : ℝ) ^ (n + 2) := (norm_sub_le _ _).trans_lt <|
          add_lt_add (norm_ofCovariantSpace_covariantLpRapidSeq_sub_lt hN μG μN ξ p 𝔄 (n + 1))
            (norm_ofCovariantSpace_covariantLpRapidSeq_sub_lt hN μG μN ξ p 𝔄 n)
    _ < (2⁻¹ : ℝ) ^ (n + 1) := by
          have hpos : 0 < (2⁻¹ : ℝ) ^ n := by positivity
          linarith [show (2⁻¹ : ℝ) ^ (n + 3) + (2⁻¹ : ℝ) ^ (n + 2) = (3 / 8 : ℝ) * (2⁻¹ : ℝ) ^ n by
            ring, show (2⁻¹ : ℝ) ^ (n + 1) = (1 / 2 : ℝ) * (2⁻¹ : ℝ) ^ n by ring]

/-- Summability of the step norms of `covariantLpRapidSeq`. -/
theorem summable_covariantLpRapidSeq_step (hN : IsClosed (N : Set G)) (μG : Measure G)
    (μN : Measure N) [μG.IsHaarMeasure] [μN.IsHaarMeasure] (ξ : PontryaginDual N) (p : ℝ)
    [Fact (1 ≤ p)] (𝔄 : CovariantLp hN μG μN ξ p) :
    Summable fun k ↦ covariantLpNorm hN μG μN p
      (covariantLpRapidSeq hN μG μN ξ p 𝔄 (k + 1) - covariantLpRapidSeq hN μG μN ξ p 𝔄 k) :=
  Summable.of_nonneg_of_le (fun _ ↦ covariantLpNorm_nonneg hN μG μN p _)
    (fun k ↦ (covariantLpNorm_covariantLpRapidSeq_step_lt hN μG μN ξ p 𝔄 k).le) <|
    ((summable_geometric_of_lt_one (by positivity) (by norm_num : (2⁻¹ : ℝ) < 1)).mul_right
      (2⁻¹ : ℝ)).congr fun _ ↦ by ring

private lemma seriesRealization_tsum_lt_top (hN : IsClosed (N : Set G)) (μG : Measure G)
    (μN : Measure N) [μG.IsHaarMeasure] [μN.IsHaarMeasure] {ξ : PontryaginDual N}
    {p : ℝ} [hp : Fact (1 ≤ p)] {ψ : ℕ → CovariantSpace G N ξ}
    (hsum : Summable fun k ↦ covariantLpNorm hN μG μN p (ψ (k + 1) - ψ k)) :
    ∫⁻ q : G ⧸ N,
      (∑' k : ℕ, ENNReal.ofReal (quotientNorm N ⇑(ψ (k + 1) - ψ k) q)) ^ p
      ∂(normalQuotientHaar hN μG μN) < ∞ := by
  have : T2Space (G ⧸ N) := t2Space_quotient_of_isClosed_realization hN
  let ν := normalQuotientHaar hN μG μN
  have hp0 : 0 < p := zero_lt_one.trans_le hp.out
  have hp_ne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  let Ψ : ℕ → G ⧸ N → ℝ := fun k ↦ quotientNorm N ⇑(ψ (k + 1) - ψ k)
  let B : G ⧸ N → ℝ≥0∞ := fun q ↦ ∑' k : ℕ, ENNReal.ofReal (Ψ k q)
  let C : ℝ := ∑' k : ℕ, covariantLpNorm hN μG μN p (ψ (k + 1) - ψ k)
  refine lt_of_le_of_lt ?_ (ENNReal.rpow_lt_top_of_nonneg hp0.le (x := ENNReal.ofReal C)
    ENNReal.ofReal_ne_top)
  let S : ℕ → G ⧸ N → ℝ≥0∞ := fun m q ↦ ∑ k ∈ Finset.range m, ENNReal.ofReal (Ψ k q)
  have hS_meas : ∀ m, Measurable (fun q ↦ S m q ^ p) := fun m ↦
    (Finset.measurable_sum _ fun k _ ↦ ENNReal.measurable_ofReal.comp
      (continuous_quotientNorm_covariantSpace (ψ (k + 1) - ψ k)).measurable).pow_const p
  have hS_mono : Monotone (fun m q ↦ S m q ^ p) := fun m₁ m₂ hm q ↦
    ENNReal.rpow_le_rpow (Finset.sum_le_sum_of_subset (Finset.range_mono hm)) hp0.le
  have hS_sup : ∀ q, (⨆ m, S m q ^ p) = B q ^ p := fun q ↦ by
    have htend : Tendsto (fun m ↦ S m q ^ p) atTop (𝓝 (B q ^ p)) :=
      (ENNReal.continuous_rpow_const.tendsto (B q)).comp
        CompleteLattice.summable.hasSum.tendsto_sum_nat
    exact tendsto_nhds_unique (tendsto_atTop_ciSup (fun a b hab ↦ hS_mono hab q) ⟨B q ^ p,
      by rintro _ ⟨m, rfl⟩; exact ENNReal.rpow_le_rpow (sum_le_tsum _) hp0.le⟩) htend
  rw [← lintegral_congr hS_sup, lintegral_iSup hS_meas hS_mono]
  refine iSup_le fun m ↦ ?_
  let Sr : G ⧸ N → ℝ := ∑ k ∈ Finset.range m, Ψ k
  have hSr_mem : MemLp Sr (ENNReal.ofReal p) ν :=
    memLp_finsetSum' (Finset.range m) fun k _ ↦
      memLp_quotientNorm_covariantSpace hN μG μN (ψ (k + 1) - ψ k)
  have hSr_eq : ∀ q, S m q = ‖Sr q‖ₑ := fun q ↦ by
    have hval : Sr q = ∑ k ∈ Finset.range m, Ψ k q := Finset.sum_apply q (Finset.range m) Ψ
    rw [← ofReal_norm, Real.norm_of_nonneg (hval ▸ Finset.sum_nonneg fun k _ ↦
      quotientNorm_nonneg N _ q), hval]
    exact (ENNReal.ofReal_sum_of_nonneg fun k _ ↦ quotientNorm_nonneg N _ q).symm
  have hlint_Sr : ∫⁻ q, S m q ^ p ∂ν = (eLpNorm Sr (ENNReal.ofReal p) ν) ^ p := by
    simp_rw [hSr_eq]
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne ENNReal.ofReal_ne_top
      hSr_mem.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le, ← ENNReal.rpow_mul,
      one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
  rw [hlint_Sr]; refine ENNReal.rpow_le_rpow ?_ hp0.le
  calc
    eLpNorm Sr (ENNReal.ofReal p) ν
        ≤ ∑ k ∈ Finset.range m, eLpNorm (Ψ k) (ENNReal.ofReal p) ν :=
          eLpNorm_sum_le (instFactOneLeOfReal p).out
    _ = ∑ k ∈ Finset.range m, ENNReal.ofReal (covariantLpNorm hN μG μN p (ψ (k + 1) - ψ k)) :=
          Finset.sum_congr rfl fun k _ ↦
            eLpNorm_quotientNorm_covariantSpace hN μG μN hp0 (ψ (k + 1) - ψ k)
    _ = ENNReal.ofReal (∑ k ∈ Finset.range m, covariantLpNorm hN μG μN p (ψ (k + 1) - ψ k)) :=
          (ENNReal.ofReal_sum_of_nonneg fun k _ ↦ covariantLpNorm_nonneg hN μG μN p _).symm
    _ ≤ ENNReal.ofReal C := ENNReal.ofReal_le_ofReal
          (hsum.sum_le_tsum (Finset.range m) fun k _ ↦ covariantLpNorm_nonneg hN μG μN p _)

private lemma seriesRealization_core (hN : IsClosed (N : Set G)) (μG : Measure G)
    (μN : Measure N) [μG.IsHaarMeasure] [μN.IsHaarMeasure] {ξ : PontryaginDual N}
    {p : ℝ} [hp : Fact (1 ≤ p)] {ψ : ℕ → CovariantSpace G N ξ}
    (hsum : Summable fun k ↦ covariantLpNorm hN μG μN p (ψ (k + 1) - ψ k)) :
    (normalQuotientHaar hN μG μN
        {q : G ⧸ N | (∑' k : ℕ, ENNReal.ofReal
          (quotientNorm N ⇑(ψ (k + 1) - ψ k) q)) = ∞} = 0) ∧
      MemLp (quotientNorm N (seriesRealization ψ))
        (ENNReal.ofReal p) (normalQuotientHaar hN μG μN) ∧
      Tendsto (fun n ↦ eLpNorm (quotientNorm N (ψ n - seriesRealization ψ))
        (ENNReal.ofReal p) (normalQuotientHaar hN μG μN)) atTop (𝓝 0) := by
  let ν := normalQuotientHaar hN μG μN
  have hp0 : 0 < p := zero_lt_one.trans_le hp.out
  have hp_ne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hp_top : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  let Ψ : ℕ → G ⧸ N → ℝ := fun k ↦ quotientNorm N ⇑(ψ (k + 1) - ψ k)
  let B : G ⧸ N → ℝ≥0∞ := fun q ↦ ∑' k : ℕ, ENNReal.ofReal (Ψ k q)
  have hB_meas : Measurable B := Measurable.tsum fun k ↦ ENNReal.measurable_ofReal.comp
    (continuous_quotientNorm_covariantSpace (ψ (k + 1) - ψ k)).measurable
  have hBp_lt_top : ∫⁻ q, B q ^ p ∂ν < ∞ := seriesRealization_tsum_lt_top hN μG μN hsum
  have hB_ae_lt : ∀ᵐ q ∂ν, B q < ∞ := by
    filter_upwards [ae_lt_top (hB_meas.pow_const p) hBp_lt_top.ne] with q hq
    by_contra htop
    rw [not_lt_top_iff] at htop; rw [htop, ENNReal.top_rpow_of_pos hp0] at hq
    exact lt_irrefl ∞ hq
  have hE_null : ν {q : G ⧸ N | B q = ∞} = 0 := by
    simpa only [Set.compl_ofPred, not_ne_iff] using ae_iff.mp (hB_ae_lt.mono fun _ hq ↦ hq.ne)
  have hB_memLp : MemLp (fun q ↦ (B q).toReal) (ENNReal.ofReal p) ν := by
    rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hp_ne hp_top
      hB_meas.ennreal_toReal.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le]
    refine lt_of_le_of_lt (lintegral_mono fun q ↦ ENNReal.rpow_le_rpow ?_ hp0.le) hBp_lt_top
    rw [← ofReal_norm, Real.norm_of_nonneg ENNReal.toReal_nonneg]; exact ENNReal.ofReal_toReal_le
  let Maj : G ⧸ N → ℝ := fun q ↦ quotientNorm N ⇑(ψ 0) q + (B q).toReal
  have hMaj_nn : ∀ q, 0 ≤ Maj q := fun q ↦
    add_nonneg (quotientNorm_nonneg N _ q) ENNReal.toReal_nonneg
  have hMaj_memLp : MemLp Maj (ENNReal.ofReal p) ν :=
    (memLp_quotientNorm_covariantSpace hN μG μN (ψ 0)).add hB_memLp
  have hmeas_ser_q : Measurable (quotientNorm N (seriesRealization ψ)) := by
    simpa [sub_zero] using measurable_quotientNorm_sub_of_hasQuotientApprox
      (hasQuotientApprox_seriesRealization ψ) (hasQuotientApprox_covariantSpace 0)
  have hB_mk : ∀ x : G, B (x : G ⧸ N) = ∑' k : ℕ, ‖(ψ (k + 1) - ψ k) x‖ₑ := fun x ↦
    tsum_congr fun k ↦ by
      dsimp only [Ψ]; rw [quotientNorm_mk_of_isCovariant (ψ (k + 1) - ψ k).isCovariant' x,
        ofReal_norm]
  have h_pt_bound_n : ∀ (n : ℕ) (x : G), B (x : G ⧸ N) ≠ ∞ → ‖ψ n x‖ ≤ Maj (x : G ⧸ N) := by
    intro n x hxB
    have htele : ψ n x = ψ 0 x + ∑ k ∈ Finset.range n, (ψ (k + 1) x - ψ k x) := by
      induction n with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, ← add_assoc, ← ih]; abel
    rw [htele]; dsimp only [Maj]; rw [quotientNorm_mk_of_isCovariant (ψ 0).isCovariant' x]
    refine ((norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))).trans
      (add_le_add le_rfl ?_)
    have hle : ENNReal.ofReal (∑ k ∈ Finset.range n, ‖(ψ (k + 1) - ψ k) x‖) ≤ B (x : G ⧸ N) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ norm_nonneg _), hB_mk x]
      simp_rw [ofReal_norm]; exact sum_le_tsum (Finset.range n)
    have htr := ENNReal.toReal_mono hxB hle
    rwa [ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)] at htr
  have h_ser_le_Maj : ∀ q : G ⧸ N, ‖quotientNorm N (seriesRealization ψ) q‖ ≤ Maj q := fun q ↦ by
    induction q using QuotientGroup.induction_on with | H x =>
    rw [quotientNorm_mk_of_isCovariant (seriesRealization_isCovariant ψ) x,
      Real.norm_of_nonneg (norm_nonneg _)]
    by_cases hxB : B (x : G ⧸ N) = ∞
    · have htop : (∑' k : ℕ, ‖(ψ (k + 1) - ψ k) x‖ₑ) = ∞ := (hB_mk x).symm.trans hxB
      simp only [seriesRealization, htop, ↓reduceIte, norm_zero]; exact hMaj_nn (x : G ⧸ N)
    · exact le_of_tendsto (tendsto_seriesRealization_of_tsum_enorm_ne_top ψ
        ((hB_mk x) ▸ hxB)).norm (Eventually.of_forall fun n ↦ h_pt_bound_n n x hxB)
  have hser_memLp : MemLp (quotientNorm N (seriesRealization ψ)) (ENNReal.ofReal p) ν :=
    hMaj_memLp.mono hmeas_ser_q.aestronglyMeasurable
      (Eventually.of_forall fun q ↦ (h_ser_le_Maj q).trans (le_abs_self _))
  let diffQ : ℕ → G ⧸ N → ℝ := fun n ↦ quotientNorm N (ψ n - seriesRealization ψ)
  have hdiffQ_meas : ∀ n, Measurable (diffQ n) := fun n ↦
    measurable_quotientNorm_sub_of_hasQuotientApprox
      (hasQuotientApprox_covariantSpace (ψ n)) (hasQuotientApprox_seriesRealization ψ)
  have hMaj2_int : Integrable (fun q ↦ (2 * Maj q) ^ p) ν := by
    have hrpow := (hMaj_memLp.const_mul 2).integrable_norm_rpow hp_ne hp_top
    rw [ENNReal.toReal_ofReal hp0.le] at hrpow
    exact hrpow.congr (Eventually.of_forall fun q ↦ by
      dsimp only; rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (hMaj_nn q))])
  have hc_sub_n : ∀ n, IsCovariant ξ ((ψ n : G → ℂ) - seriesRealization ψ) := fun n x s ↦ by
    simp only [Pi.sub_apply, (ψ n).isCovariant x s, seriesRealization_isCovariant ψ x s]; ring
  have h_diff_le : ∀ n (x : G), B (x : G ⧸ N) ≠ ∞ →
      diffQ n (x : G ⧸ N) ≤ 2 * Maj (x : G ⧸ N) := fun n x hxB ↦ by
    dsimp only [diffQ]; rw [quotientNorm_mk_of_isCovariant (hc_sub_n n) x, Pi.sub_apply]
    refine (norm_sub_le _ _).trans
      ((add_le_add (h_pt_bound_n n x hxB) ?_).trans_eq (two_mul _).symm)
    simpa [quotientNorm_mk_of_isCovariant (seriesRealization_isCovariant ψ) x]
      using h_ser_le_Maj (x : G ⧸ N)
  have h_dom : ∀ n, ∀ᵐ q ∂ν, ‖diffQ n q ^ p‖ ≤ (2 * Maj q) ^ p := fun n ↦ by
    filter_upwards [hB_ae_lt] with q hq
    induction q using QuotientGroup.induction_on with | H x =>
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (quotientNorm_nonneg N _ _) p)]
    exact Real.rpow_le_rpow (quotientNorm_nonneg N _ _) (h_diff_le n x hq.ne) hp0.le
  have h_ae_zero : ∀ᵐ q ∂ν, Tendsto (fun n ↦ diffQ n q ^ p) atTop (𝓝 0) := by
    filter_upwards [hB_ae_lt] with q hq
    induction q using QuotientGroup.induction_on with | H x =>
    have htend_c := tendsto_seriesRealization_of_tsum_enorm_ne_top ψ ((hB_mk x) ▸ hq.ne)
    have htend_n : Tendsto (fun n ↦ ‖ψ n x - seriesRealization ψ x‖) atTop (𝓝 0) := by
      simpa using (htend_c.sub_const (seriesRealization ψ x)).norm
    have hpow : Tendsto (fun n ↦ ‖ψ n x - seriesRealization ψ x‖ ^ p) atTop (𝓝 0) :=
      (((continuous_id.rpow_const fun _ ↦ Or.inr hp0.le).tendsto' 0 0
        (by simp [Real.zero_rpow hp0.ne'])).comp htend_n).congr fun _ ↦ rfl
    exact hpow.congr fun n ↦ by
      dsimp only [diffQ]; rw [quotientNorm_mk_of_isCovariant (hc_sub_n n) x, Pi.sub_apply]
  have hint_tend : Tendsto (fun n ↦ ∫ q, diffQ n q ^ p ∂ν) atTop (𝓝 0) := by
    simpa using tendsto_integral_of_dominated_convergence (fun q ↦ (2 * Maj q) ^ p)
      (fun n ↦ ((hdiffQ_meas n).pow_const p).aestronglyMeasurable) hMaj2_int h_dom h_ae_zero
  have heLp_tend : Tendsto (fun n ↦ eLpNorm (diffQ n) (ENNReal.ofReal p) ν) atTop (𝓝 0) := by
    have heq : ∀ n, eLpNorm (diffQ n) (ENNReal.ofReal p) ν =
        ENNReal.ofReal ((∫ q, diffQ n q ^ p ∂ν) ^ p⁻¹) := fun n ↦ by
      have hmem_n : MemLp (diffQ n) (ENNReal.ofReal p) ν := by
        refine (hMaj_memLp.const_mul 2).mono (hdiffQ_meas n).aestronglyMeasurable ?_
        filter_upwards [hB_ae_lt] with q hq
        induction q using QuotientGroup.induction_on with | H x =>
        rw [Real.norm_of_nonneg (quotientNorm_nonneg N _ _),
          Real.norm_of_nonneg (mul_nonneg (by positivity) (hMaj_nn (x : G ⧸ N)))]
        exact h_diff_le n x hq.ne
      rw [hmem_n.eLpNorm_eq_integral_rpow_norm hp_ne hp_top, ENNReal.toReal_ofReal hp0.le]
      congr 2; exact integral_congr_ae (Eventually.of_forall fun q ↦ by
        dsimp only; rw [Real.norm_of_nonneg (quotientNorm_nonneg N _ q)])
    simp_rw [heq]
    have hpow0 : Tendsto (fun n ↦ (∫ q, diffQ n q ^ p ∂ν) ^ p⁻¹) atTop (𝓝 0) :=
      (((continuous_id.rpow_const fun _ ↦ Or.inr (inv_nonneg.mpr hp0.le)).tendsto' 0 0
        (by simp [Real.zero_rpow (inv_ne_zero hp0.ne')])).comp hint_tend).congr fun _ ↦ rfl
    exact ((ENNReal.continuous_ofReal.tendsto' 0 0 ENNReal.ofReal_zero).comp hpow0).congr
      fun _ ↦ rfl
  exact ⟨hE_null, hser_memLp, heLp_tend⟩

/-- Pointwise function representative on `G` of an element `𝔄 : CovariantLp hN μG μN ξ p`,
constructed via the rapid Cauchy series of `covariantLpRapidSeq`. -/
noncomputable def covariantLpToFun (hN : IsClosed (N : Set G)) (μG : Measure G)
    (μN : Measure N) [μG.IsHaarMeasure] [μN.IsHaarMeasure] (ξ : PontryaginDual N) (p : ℝ)
    [Fact (1 ≤ p)] (𝔄 : CovariantLp hN μG μN ξ p) : G → ℂ :=
  seriesRealization (covariantLpRapidSeq hN μG μN ξ p 𝔄)

/-- Unfolding equation for `covariantLpToFun`. -/
theorem covariantLpToFun_def (hN : IsClosed (N : Set G)) (μG : Measure G) (μN : Measure N)
    [μG.IsHaarMeasure] [μN.IsHaarMeasure] (ξ : PontryaginDual N) (p : ℝ) [Fact (1 ≤ p)]
    (𝔄 : CovariantLp hN μG μN ξ p) :
    covariantLpToFun hN μG μN ξ p 𝔄 =
      seriesRealization (covariantLpRapidSeq hN μG μN ξ p 𝔄) := by rfl

/-- Pointwise convergence of `covariantLpRapidSeq` to `covariantLpToFun` at every `x : G` where
the step norms are summable. -/
theorem tendsto_covariantLpRapidSeq_of_tsum_ne_top (hN : IsClosed (N : Set G)) (μG : Measure G)
    (μN : Measure N) [μG.IsHaarMeasure] [μN.IsHaarMeasure] (ξ : PontryaginDual N) (p : ℝ)
    [Fact (1 ≤ p)] (𝔄 : CovariantLp hN μG μN ξ p) {x : G}
    (hx : (∑' k : ℕ, ‖(covariantLpRapidSeq hN μG μN ξ p 𝔄 (k + 1) -
      covariantLpRapidSeq hN μG μN ξ p 𝔄 k) x‖ₑ) ≠ ∞) :
    Tendsto (fun n ↦ covariantLpRapidSeq hN μG μN ξ p 𝔄 n x) atTop
      (𝓝 (covariantLpToFun hN μG μN ξ p 𝔄 x)) := by
  rw [covariantLpToFun_def]; exact tendsto_seriesRealization_of_tsum_enorm_ne_top _ hx

/-- `covariantLpToFun hN μG μN ξ p 𝔄` is everywhere right `ξ`-covariant on `G`. -/
theorem isCovariant_covariantLpToFun (hN : IsClosed (N : Set G)) (μG : Measure G) (μN : Measure N)
    [μG.IsHaarMeasure] [μN.IsHaarMeasure] (ξ : PontryaginDual N) (p : ℝ) [Fact (1 ≤ p)]
    (𝔄 : CovariantLp hN μG μN ξ p) :
    IsCovariant ξ (covariantLpToFun hN μG μN ξ p 𝔄) := by
  rw [covariantLpToFun_def]
  exact seriesRealization_isCovariant (covariantLpRapidSeq hN μG μN ξ p 𝔄)

/-- Right `N`-invariance of `x ↦ ‖covariantLpToFun hN μG μN ξ p 𝔄 x‖`. -/
theorem norm_covariantLpToFun_mul_subgroup (hN : IsClosed (N : Set G)) (μG : Measure G)
    (μN : Measure N) [μG.IsHaarMeasure] [μN.IsHaarMeasure] (ξ : PontryaginDual N) (p : ℝ)
    [Fact (1 ≤ p)] (𝔄 : CovariantLp hN μG μN ξ p) (x : G) (s : N) :
    ‖covariantLpToFun hN μG μN ξ p 𝔄 (x * (s : G))‖ = ‖covariantLpToFun hN μG μN ξ p 𝔄 x‖ := by
  rw [isCovariant_covariantLpToFun hN μG μN ξ p 𝔄 x s, norm_mul, Circle.norm_coe, one_mul]

/-- Borel measurability of `covariantLpToFun hN μG μN ξ p 𝔄` on `G`. -/
theorem measurable_covariantLpToFun (hN : IsClosed (N : Set G)) (μG : Measure G) (μN : Measure N)
    [μG.IsHaarMeasure] [μN.IsHaarMeasure] (ξ : PontryaginDual N) (p : ℝ) [Fact (1 ≤ p)]
    (𝔄 : CovariantLp hN μG μN ξ p) :
    Measurable (covariantLpToFun hN μG μN ξ p 𝔄) := by
  rw [covariantLpToFun_def]
  exact measurable_seriesRealization (covariantLpRapidSeq hN μG μN ξ p 𝔄)

/-- The quotient norm `quotientNorm N (covariantLpToFun ... 𝔄)` belongs to
`L^p(G ⧸ N, λ_{G/N})`. -/
theorem memLp_quotientNorm_covariantLpToFun (hN : IsClosed (N : Set G)) (μG : Measure G)
    (μN : Measure N) [μG.IsHaarMeasure] [μN.IsHaarMeasure] (ξ : PontryaginDual N) (p : ℝ)
    [Fact (1 ≤ p)] (𝔄 : CovariantLp hN μG μN ξ p) :
    MemLp (quotientNorm N (covariantLpToFun hN μG μN ξ p 𝔄))
      (ENNReal.ofReal p) (normalQuotientHaar hN μG μN) := by
  rw [covariantLpToFun_def]
  exact (seriesRealization_core hN μG μN (summable_covariantLpRapidSeq_step hN μG μN ξ p 𝔄)).2.1

/-- Any sequence `ψ : ℕ → CovariantSpace G N ξ` converging to `𝔄` in `CovariantLp` with summable
step norms converges pointwise to `covariantLpToFun hN μG μN ξ p 𝔄` on every coset outside a
`normalQuotientHaar`-null set. -/
theorem ae_quotient_tendsto_of_summable_covariantLp (hN : IsClosed (N : Set G)) (μG : Measure G)
    (μN : Measure N) [μG.IsHaarMeasure] [μN.IsHaarMeasure] (ξ : PontryaginDual N) (p : ℝ)
    [hp : Fact (1 ≤ p)] {𝔄 : CovariantLp hN μG μN ξ p} {ψ : ℕ → CovariantSpace G N ξ}
    (htend : Tendsto (fun n ↦ ofCovariantSpace hN μG μN ξ p (ψ n)) atTop (𝓝 𝔄))
    (hsum : Summable fun k ↦ covariantLpNorm hN μG μN p (ψ (k + 1) - ψ k)) :
    ∀ᵐ q ∂(normalQuotientHaar hN μG μN),
      ∀ x : G, (x : G ⧸ N) = q →
        Tendsto (fun n ↦ ψ n x) atTop (𝓝 (covariantLpToFun hN μG μN ξ p 𝔄 x)) := by
  let ν := normalQuotientHaar hN μG μN
  have hp0 : 0 < p := zero_lt_one.trans_le hp.out
  let φ := covariantLpRapidSeq hN μG μN ξ p 𝔄
  obtain ⟨hE_ψ, -, heLp_ψ⟩ := seriesRealization_core hN μG μN hsum
  obtain ⟨-, -, heLp_φ⟩ :=
    seriesRealization_core hN μG μN (summable_covariantLpRapidSeq_step hN μG μN ξ p 𝔄)
  let d_lim : G ⧸ N → ℝ := quotientNorm N (seriesRealization ψ - seriesRealization φ)
  have hd_meas : Measurable d_lim :=
    measurable_quotientNorm_sub_of_hasQuotientApprox
      (hasQuotientApprox_seriesRealization ψ) (hasQuotientApprox_seriesRealization φ)
  have hmid_tend : Tendsto (fun n ↦ eLpNorm (quotientNorm N ⇑(ψ n - φ n)) (ENNReal.ofReal p) ν)
      atTop (𝓝 0) := by
    have heq : ∀ n, eLpNorm (quotientNorm N ⇑(ψ n - φ n)) (ENNReal.ofReal p) ν =
        ENNReal.ofReal ‖ofCovariantSpace hN μG μN ξ p (ψ n) -
          ofCovariantSpace hN μG μN ξ p (φ n)‖ := fun n ↦ by
      rw [eLpNorm_quotientNorm_covariantSpace hN μG μN hp0 (ψ n - φ n),
        ← norm_ofCovariantSpace, map_sub]
    simp_rw [heq]
    have hnorm0 : Tendsto (fun n ↦ ‖ofCovariantSpace hN μG μN ξ p (ψ n) -
        ofCovariantSpace hN μG μN ξ p (φ n)‖) atTop (𝓝 0) := by
      simpa using (htend.sub (tendsto_covariantLpRapidSeq hN μG μN ξ p 𝔄)).norm
    exact ((ENNReal.continuous_ofReal.tendsto' 0 0 ENNReal.ofReal_zero).comp hnorm0).congr
      fun _ ↦ rfl
  have hd_eLp0 : eLpNorm d_lim (ENNReal.ofReal p) ν = 0 := by
    refine le_antisymm ?_ zero_le
    let g₁ : ℕ → G ⧸ N → ℝ := fun n ↦ quotientNorm N (ψ n - seriesRealization ψ)
    let g₂ : ℕ → G ⧸ N → ℝ := fun n ↦ quotientNorm N ⇑(ψ n - φ n)
    let g₃ : ℕ → G ⧸ N → ℝ := fun n ↦ quotientNorm N (φ n - seriesRealization φ)
    have hsum0 : Tendsto (fun n ↦ eLpNorm (g₁ n) (ENNReal.ofReal p) ν +
        eLpNorm (g₂ n) (ENNReal.ofReal p) ν + eLpNorm (g₃ n) (ENNReal.ofReal p) ν)
        atTop (𝓝 0) := by
      have h := (heLp_ψ.add hmid_tend).add heLp_φ
      rwa [add_zero, add_zero] at h
    refine ge_of_tendsto hsum0 (Eventually.of_forall fun n ↦ ?_)
    have hpt : ∀ q, ‖d_lim q‖ ≤ ‖(g₁ n + g₂ n + g₃ n) q‖ := fun q ↦ by
      simp only [d_lim, g₁, g₂, g₃, quotientNorm_def, CovariantSpace.coe_sub, Pi.sub_apply,
        Pi.add_apply, Real.norm_of_nonneg (norm_nonneg _),
        Real.norm_of_nonneg (add_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))
          (norm_nonneg _))]
      let y := Quotient.out q
      calc
        ‖seriesRealization ψ y - seriesRealization φ y‖
            = ‖(seriesRealization ψ y - ψ n y) + (ψ n y - φ n y) +
                (φ n y - seriesRealization φ y)‖ := by congr 1; abel
        _ ≤ ‖seriesRealization ψ y - ψ n y‖ + ‖ψ n y - φ n y‖ +
              ‖φ n y - seriesRealization φ y‖ :=
              (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        _ = ‖ψ n y - seriesRealization ψ y‖ + ‖ψ n y - φ n y‖ +
              ‖φ n y - seriesRealization φ y‖ := by rw [norm_sub_rev]
    calc
      eLpNorm d_lim (ENNReal.ofReal p) ν
          ≤ eLpNorm (g₁ n + g₂ n + g₃ n) (ENNReal.ofReal p) ν :=
            eLpNorm_mono_ae hd_meas.aestronglyMeasurable (Eventually.of_forall hpt)
      _ ≤ eLpNorm (g₁ n + g₂ n) (ENNReal.ofReal p) ν + eLpNorm (g₃ n) (ENNReal.ofReal p) ν :=
            eLpNorm_add_le (instFactOneLeOfReal p).out
      _ ≤ eLpNorm (g₁ n) (ENNReal.ofReal p) ν + eLpNorm (g₂ n) (ENNReal.ofReal p) ν +
            eLpNorm (g₃ n) (ENNReal.ofReal p) ν :=
            add_le_add (eLpNorm_add_le (instFactOneLeOfReal p).out) le_rfl
  have hd_ae0 : ∀ᵐ q ∂ν, d_lim q = 0 :=
    (eLpNorm_eq_zero_iff (ENNReal.ofReal_pos.mpr hp0).ne').mp hd_eLp0
  have hE_ψ_ae : ∀ᵐ q ∂ν, (∑' k : ℕ, ENNReal.ofReal
      (quotientNorm N ⇑(ψ (k + 1) - ψ k) q)) ≠ ∞ := by
    rw [ae_iff]; simpa only [Set.compl_ofPred, not_ne_iff] using hE_ψ
  filter_upwards [hd_ae0, hE_ψ_ae] with q hq0 hq_fin x rfl
  have hc_diff : IsCovariant ξ (seriesRealization ψ - seriesRealization φ) := fun y s ↦ by
    simp only [Pi.sub_apply, seriesRealization_isCovariant ψ y s,
      seriesRealization_isCovariant φ y s]; ring
  have hq0_x : ‖seriesRealization ψ x - seriesRealization φ x‖ = 0 := by
    simpa [d_lim, quotientNorm_mk_of_isCovariant hc_diff x] using hq0
  have hser_eq : seriesRealization ψ x = covariantLpToFun hN μG μN ξ p 𝔄 x := by
    rw [covariantLpToFun_def]; exact sub_eq_zero.mp (norm_eq_zero.mp hq0_x)
  rw [← hser_eq]
  refine tendsto_seriesRealization_of_tsum_enorm_ne_top ψ ?_
  have htsum_eq : (∑' k : ℕ, ‖(ψ (k + 1) - ψ k) x‖ₑ) =
      ∑' k : ℕ, ENNReal.ofReal (quotientNorm N ⇑(ψ (k + 1) - ψ k) (x : G ⧸ N)) :=
    tsum_congr fun k ↦ by
      rw [quotientNorm_mk_of_isCovariant (ψ (k + 1) - ψ k).isCovariant' x, ofReal_norm]
  rwa [htsum_eq]

/-- Locally almost everywhere convergence on `G` of any summable-step approximating sequence in
`𝒞_ξ(G, N)` to `covariantLpToFun hN μG μN ξ p 𝔄`. -/
theorem locallyAE_tendsto_of_summable_covariantLp (hN : IsClosed (N : Set G)) (μG : Measure G)
    (μN : Measure N) [μG.IsHaarMeasure] [μG.Regular] [μN.IsHaarMeasure]
    (ξ : PontryaginDual N) (p : ℝ) [Fact (1 ≤ p)] {𝔄 : CovariantLp hN μG μN ξ p}
    {ψ : ℕ → CovariantSpace G N ξ}
    (htend : Tendsto (fun n ↦ ofCovariantSpace hN μG μN ξ p (ψ n)) atTop (𝓝 𝔄))
    (hsum : Summable fun k ↦ covariantLpNorm hN μG μN p (ψ (k + 1) - ψ k)) :
    LocallyAE (fun x : G ↦
      Tendsto (fun n ↦ ψ n x) atTop (𝓝 (covariantLpToFun hN μG μN ξ p 𝔄 x))) μG :=
  (locallyAE_of_ae_quotient hN μG μN
    (ae_quotient_tendsto_of_summable_covariantLp hN μG μN ξ p htend hsum)).mono fun x hx ↦ hx x rfl

/-- Rapid subsequence extraction for `CovariantLp`: for any sequence `ψ : ℕ → CovariantSpace G N ξ`
converging to `𝔄` in `CovariantLp hN μG μN ξ p`, there exists a strictly increasing subsequence
`ε : ℕ → ℕ` with `‖ψ (ε (n + 1)) - ψ (ε n)‖_{(p)} < 2^{-n}` such that `ψ (ε n) x` converges
locally almost everywhere on `G` to `covariantLpToFun hN μG μN ξ p 𝔄 x`. -/
theorem exists_subseq_locallyAE_tendsto_covariantLpToFun (hN : IsClosed (N : Set G))
    (μG : Measure G) (μN : Measure N) [μG.IsHaarMeasure] [μG.Regular] [μN.IsHaarMeasure]
    (ξ : PontryaginDual N) (p : ℝ) [Fact (1 ≤ p)] {𝔄 : CovariantLp hN μG μN ξ p}
    {ψ : ℕ → CovariantSpace G N ξ}
    (htend : Tendsto (fun n ↦ ofCovariantSpace hN μG μN ξ p (ψ n)) atTop (𝓝 𝔄)) :
    ∃ ε : ℕ → ℕ, StrictMono ε ∧
      (∀ n : ℕ, covariantLpNorm hN μG μN p (ψ (ε (n + 1)) - ψ (ε n)) < (2⁻¹ : ℝ) ^ n) ∧
      LocallyAE (fun x : G ↦
        Tendsto (fun n ↦ ψ (ε n) x) atTop (𝓝 (covariantLpToFun hN μG μN ξ p 𝔄 x))) μG := by
  have hball : ∀ n : ℕ, ∃ N₀ : ℕ, ∀ m ≥ N₀,
      ‖ofCovariantSpace hN μG μN ξ p (ψ m) - 𝔄‖ < (2⁻¹ : ℝ) ^ (n + 2) := fun n ↦ by
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp htend ((2⁻¹ : ℝ) ^ (n + 2)) (by positivity)
    exact ⟨N₀, fun m hm ↦ by simpa [dist_eq_norm] using hN₀ m hm⟩
  choose N₀ hN₀ using hball
  let ε : ℕ → ℕ := fun n ↦ Nat.recOn n (N₀ 0) fun k prev ↦ max (prev + 1) (N₀ (k + 1))
  have hε_mono : StrictMono ε := strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_of_succ_le (le_max_left (ε k + 1) (N₀ (k + 1)))
  have hε_ge : ∀ n : ℕ, N₀ n ≤ ε n := fun n ↦ by
    cases n with | zero => exact le_rfl | succ k => exact le_max_right (ε k + 1) (N₀ (k + 1))
  have hstep : ∀ n : ℕ, covariantLpNorm hN μG μN p (ψ (ε (n + 1)) - ψ (ε n)) < (2⁻¹ : ℝ) ^ n := by
    intro n; rw [← norm_ofCovariantSpace, map_sub]
    calc
      ‖ofCovariantSpace hN μG μN ξ p (ψ (ε (n + 1))) - ofCovariantSpace hN μG μN ξ p (ψ (ε n))‖
          = ‖(ofCovariantSpace hN μG μN ξ p (ψ (ε (n + 1))) - 𝔄) -
              (ofCovariantSpace hN μG μN ξ p (ψ (ε n)) - 𝔄)‖ := by congr 1; abel
      _ < (2⁻¹ : ℝ) ^ (n + 3) + (2⁻¹ : ℝ) ^ (n + 2) := (norm_sub_le _ _).trans_lt <|
            add_lt_add (hN₀ (n + 1) _ (hε_ge (n + 1))) (hN₀ n _ (hε_ge n))
      _ < (2⁻¹ : ℝ) ^ n := by
            have hpos : 0 < (2⁻¹ : ℝ) ^ n := by positivity
            have hcalc : (2⁻¹ : ℝ) ^ (n + 3) + (2⁻¹ : ℝ) ^ (n + 2) =
                (3 / 8 : ℝ) * (2⁻¹ : ℝ) ^ n := by ring
            linarith
  have hsum : Summable fun n ↦ covariantLpNorm hN μG μN p (ψ (ε (n + 1)) - ψ (ε n)) :=
    Summable.of_nonneg_of_le (fun _ ↦ covariantLpNorm_nonneg hN μG μN p _) (fun n ↦ (hstep n).le)
      (summable_geometric_of_lt_one (by positivity) (by norm_num : (2⁻¹ : ℝ) < 1))
  exact ⟨ε, hε_mono, hstep,
    locallyAE_tendsto_of_summable_covariantLp hN μG μN ξ p (htend.comp hε_mono.tendsto_atTop) hsum⟩

/-- For an embedded function `ψ₀ : CovariantSpace G N ξ`, `covariantLpToFun` agrees with `ψ₀`
locally almost everywhere on `G`. -/
theorem locallyAE_covariantLpToFun_ofCovariantSpace (hN : IsClosed (N : Set G)) (μG : Measure G)
    (μN : Measure N) [μG.IsHaarMeasure] [μG.Regular] [μN.IsHaarMeasure]
    (ξ : PontryaginDual N) (p : ℝ) [Fact (1 ≤ p)] (ψ₀ : CovariantSpace G N ξ) :
    LocallyAE (fun x : G ↦
      covariantLpToFun hN μG μN ξ p (ofCovariantSpace hN μG μN ξ p ψ₀) x = ψ₀ x) μG := by
  have hsum0 : Summable fun _ : ℕ ↦ covariantLpNorm hN μG μN p (ψ₀ - ψ₀) :=
    summable_zero.congr fun _ ↦ by
      rw [sub_self, ← norm_ofCovariantSpace hN μG μN ξ p, map_zero, norm_zero]
  exact (locallyAE_tendsto_of_summable_covariantLp hN μG μN ξ p
    (ψ := fun _ ↦ ψ₀) tendsto_const_nhds hsum0).mono fun _ hx ↦
    tendsto_nhds_unique hx tendsto_const_nhds

/-- For every `ψ₀ : CovariantSpace G N ξ` and `𝔄 : CovariantLp hN μG μN ξ p`, the distance
`‖ofCovariantSpace ... ψ₀ - 𝔄‖` equals the quotient `L^p` norm of `quotientNorm N (ψ₀ - ψ)`. -/
theorem norm_ofCovariantSpace_sub_eq_eLpNorm (hN : IsClosed (N : Set G)) (μG : Measure G)
    (μN : Measure N) [μG.IsHaarMeasure] [μN.IsHaarMeasure] (ξ : PontryaginDual N) (p : ℝ)
    [hp : Fact (1 ≤ p)] (ψ₀ : CovariantSpace G N ξ) (𝔄 : CovariantLp hN μG μN ξ p) :
    ‖ofCovariantSpace hN μG μN ξ p ψ₀ - 𝔄‖ =
      (eLpNorm (quotientNorm N ((ψ₀ : G → ℂ) - covariantLpToFun hN μG μN ξ p 𝔄))
        (ENNReal.ofReal p) (normalQuotientHaar hN μG μN)).toReal := by
  let ν := normalQuotientHaar hN μG μN
  have hp0 : 0 < p := zero_lt_one.trans_le hp.out
  let φ := covariantLpRapidSeq hN μG μN ξ p 𝔄
  obtain ⟨-, hser_mem, heLp_φ⟩ :=
    seriesRealization_core hN μG μN (summable_covariantLpRapidSeq_step hN μG μN ξ p 𝔄)
  let g₀ : G ⧸ N → ℝ := quotientNorm N ((ψ₀ : G → ℂ) - covariantLpToFun hN μG μN ξ p 𝔄)
  have hg₀_meas : Measurable g₀ := by
    dsimp only [g₀]; rw [covariantLpToFun_def]
    exact measurable_quotientNorm_sub_of_hasQuotientApprox
      (hasQuotientApprox_covariantSpace ψ₀) (hasQuotientApprox_seriesRealization φ)
  have hg₀_mem : MemLp g₀ (ENNReal.ofReal p) ν := by
    have hser_mem' : MemLp (quotientNorm N (covariantLpToFun hN μG μN ξ p 𝔄))
        (ENNReal.ofReal p) ν := by rwa [covariantLpToFun_def]
    refine ((memLp_quotientNorm_covariantSpace hN μG μN ψ₀).add hser_mem').mono
      hg₀_meas.aestronglyMeasurable (Eventually.of_forall fun q ↦ ?_)
    simp only [g₀, quotientNorm_def, Pi.sub_apply, Pi.add_apply,
      Real.norm_of_nonneg (norm_nonneg _),
      Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact norm_sub_le _ _
  have heLp_tend : Tendsto (fun n ↦ eLpNorm (quotientNorm N ⇑(ψ₀ - φ n)) (ENNReal.ofReal p) ν)
      atTop (𝓝 (eLpNorm g₀ (ENNReal.ofReal p) ν)) := by
    refine (ENNReal.tendsto_nhds hg₀_mem.eLpNorm_ne_top).mpr fun ε hε ↦ ?_
    filter_upwards [(tendsto_order.mp heLp_φ).2 ε hε] with n hn
    let dn : G ⧸ N → ℝ := quotientNorm N ((φ n : G → ℂ) - covariantLpToFun hN μG μN ξ p 𝔄)
    have hdn_lt : eLpNorm dn (ENNReal.ofReal p) ν < ε := by
      dsimp only [dn]; rwa [covariantLpToFun_def]
    have hgn_meas : Measurable (quotientNorm N ⇑(ψ₀ - φ n)) :=
      (continuous_quotientNorm_covariantSpace (ψ₀ - φ n)).measurable
    refine ⟨tsub_le_iff_right.mpr ?_, ?_⟩
    · calc
        eLpNorm g₀ (ENNReal.ofReal p) ν
            ≤ eLpNorm (quotientNorm N ⇑(ψ₀ - φ n) + dn) (ENNReal.ofReal p) ν := by
              refine eLpNorm_mono_ae hg₀_meas.aestronglyMeasurable (Eventually.of_forall fun q ↦ ?_)
              simp only [g₀, dn, quotientNorm_def, CovariantSpace.coe_sub, Pi.sub_apply,
                Pi.add_apply, Real.norm_of_nonneg (norm_nonneg _),
                Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
              have heq_y : ψ₀ (Quotient.out q) - covariantLpToFun hN μG μN ξ p 𝔄 (Quotient.out q) =
                  (ψ₀ (Quotient.out q) - φ n (Quotient.out q)) +
                    (φ n (Quotient.out q) -
                      covariantLpToFun hN μG μN ξ p 𝔄 (Quotient.out q)) := by abel
              rw [heq_y]; exact norm_add_le _ _
        _ ≤ eLpNorm (quotientNorm N ⇑(ψ₀ - φ n)) (ENNReal.ofReal p) ν +
              eLpNorm dn (ENNReal.ofReal p) ν := eLpNorm_add_le (instFactOneLeOfReal p).out
        _ ≤ eLpNorm (quotientNorm N ⇑(ψ₀ - φ n)) (ENNReal.ofReal p) ν + ε :=
              add_le_add le_rfl hdn_lt.le
    · calc
        eLpNorm (quotientNorm N ⇑(ψ₀ - φ n)) (ENNReal.ofReal p) ν
            ≤ eLpNorm (g₀ + dn) (ENNReal.ofReal p) ν := by
              refine eLpNorm_mono_ae hgn_meas.aestronglyMeasurable (Eventually.of_forall fun q ↦ ?_)
              simp only [g₀, dn, quotientNorm_def, CovariantSpace.coe_sub, Pi.sub_apply,
                Pi.add_apply, Real.norm_of_nonneg (norm_nonneg _),
                Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
              have heq_y : ψ₀ (Quotient.out q) - φ n (Quotient.out q) =
                  (ψ₀ (Quotient.out q) - covariantLpToFun hN μG μN ξ p 𝔄 (Quotient.out q)) -
                    (φ n (Quotient.out q) -
                      covariantLpToFun hN μG μN ξ p 𝔄 (Quotient.out q)) := by abel
              rw [heq_y]; exact norm_sub_le _ _
        _ ≤ eLpNorm g₀ (ENNReal.ofReal p) ν + eLpNorm dn (ENNReal.ofReal p) ν :=
              eLpNorm_add_le (instFactOneLeOfReal p).out
        _ ≤ eLpNorm g₀ (ENNReal.ofReal p) ν + ε := add_le_add le_rfl hdn_lt.le
  have hreal_tend : Tendsto (fun n ↦ ‖ofCovariantSpace hN μG μN ξ p ψ₀ -
      ofCovariantSpace hN μG μN ξ p (φ n)‖) atTop (𝓝 (eLpNorm g₀ (ENNReal.ofReal p) ν).toReal) := by
    have heq : ∀ n, ‖ofCovariantSpace hN μG μN ξ p ψ₀ - ofCovariantSpace hN μG μN ξ p (φ n)‖ =
        (eLpNorm (quotientNorm N ⇑(ψ₀ - φ n)) (ENNReal.ofReal p) ν).toReal := fun n ↦ by
      rw [← map_sub, norm_ofCovariantSpace,
        eLpNorm_quotientNorm_covariantSpace hN μG μN hp0 (ψ₀ - φ n),
        ENNReal.toReal_ofReal (covariantLpNorm_nonneg hN μG μN p _)]
    simp_rw [heq]
    exact (ENNReal.continuousAt_toReal hg₀_mem.eLpNorm_ne_top).tendsto.comp heLp_tend
  exact tendsto_nhds_unique
    ((tendsto_const_nhds.sub (tendsto_covariantLpRapidSeq hN μG μN ξ p 𝔄)).norm) hreal_tend

/-- Norm identity `‖𝔄‖ = ‖quotientNorm N (covariantLpToFun ... 𝔄)‖_{L^p(G/N)}` on `CovariantLp`. -/
theorem norm_covariantLp_eq_eLpNorm (hN : IsClosed (N : Set G)) (μG : Measure G) (μN : Measure N)
    [μG.IsHaarMeasure] [μN.IsHaarMeasure] (ξ : PontryaginDual N) (p : ℝ) [Fact (1 ≤ p)]
    (𝔄 : CovariantLp hN μG μN ξ p) :
    ‖𝔄‖ = (eLpNorm (quotientNorm N (covariantLpToFun hN μG μN ξ p 𝔄))
      (ENNReal.ofReal p) (normalQuotientHaar hN μG μN)).toReal := by
  have h := norm_ofCovariantSpace_sub_eq_eLpNorm hN μG μN ξ p 0 𝔄
  rw [map_zero, zero_sub, norm_neg] at h
  exact h.trans (by congr 2; ext q; simp [quotientNorm_def])

/-- Integral formula `‖𝔄‖^p = ∫_{G/N} (quotientNorm N (covariantLpToFun ... 𝔄) q)^p dλ_{G/N}(q)`
for every `𝔄 : CovariantLp hN μG μN ξ p` (`1 ≤ p < ∞`). -/
theorem norm_covariantLp_rpow_eq_integral (hN : IsClosed (N : Set G)) (μG : Measure G)
    (μN : Measure N) [μG.IsHaarMeasure] [μN.IsHaarMeasure] (ξ : PontryaginDual N) (p : ℝ)
    [hp : Fact (1 ≤ p)] (𝔄 : CovariantLp hN μG μN ξ p) :
    ‖𝔄‖ ^ p = ∫ q : G ⧸ N,
      quotientNorm N (covariantLpToFun hN μG μN ξ p 𝔄) q ^ p ∂(normalQuotientHaar hN μG μN) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp.out
  have hmem := memLp_quotientNorm_covariantLpToFun hN μG μN ξ p 𝔄
  rw [norm_covariantLp_eq_eLpNorm hN μG μN ξ p 𝔄,
    hmem.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp0.le, ENNReal.toReal_ofReal
      (Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p) p⁻¹),
    ← Real.rpow_mul (integral_nonneg fun q ↦ Real.rpow_nonneg (norm_nonneg _) p),
    inv_mul_cancel₀ hp0.ne', Real.rpow_one]
  exact integral_congr_ae (Eventually.of_forall fun q ↦ by
    dsimp only; rw [Real.norm_of_nonneg (quotientNorm_nonneg N _ q)])

end FunctionRealization

end

end Papers.arxiv_2103_04929

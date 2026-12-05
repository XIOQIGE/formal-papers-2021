module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maciej Ciesielski, Grzegorz Lewicki,
   "Admissibility of Frechet spaces", arXiv:2112.00349, https://arxiv.org/abs/2112.00349.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_00349.Admissibility
public import Papers.arxiv_2112_00349.ModularAdmissibility
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Klee Admissibility, Fatou Completeness, and Fixed-Point Theorems for Modular Spaces

This module connects Section 3 (`Papers/arxiv-2112.00349/Admissibility.lean`) and Section 4
(`Papers/arxiv-2112.00349/ModularAdmissibility.lean`) of Maciej Ciesielski and Grzegorz Lewicki,
*"Admissibility of Frechet spaces"* (`arXiv:2112.00349v1`), under standard Lean axioms:

1. Combining Theorem 4.7 (`\label{final}`) with Theorem 3.4 (`\label{thm1}`) and Theorems 3.5–3.6
   (`\label{fixpoint}`, `\label{fixpoint2}`), every modular space
   `(modularSubmodule ρ, |·|_f)` whose semimodulars satisfy `IsModularAdmissible` over a
   $\sigma$-finite measure space `(T, μ)` with Banach codomain `W` is Klee admissible
   (`IsAdmissibleSpace`) and satisfies the Schauder–Klee fixed-point theorems for compact continuous
   self-maps and continuous retracts.
2. Using a general $\sigma$-finite diagonal subsequence extraction theorem for Cauchy sequences in
   $F$-admissible spaces (`exists_subseq_ae_tendsto_of_cauchySeq_fNorm`), we prove that sequential
   Fatou lower semicontinuity (`IsSequentialFatou`) implies Fréchet completeness (`IsFrechetFSpace`)
   for both `generatedFNorm` and `generatedSNorm`.
3. Applying Fatou's lemma to `orliczSemimodular`, we obtain **unconditional** completeness, Klee
   admissibility, and fixed-point theorems for:
   - vector-valued non-locally-convex $L^p(T, \mu; W)$ spaces ($0 < p \le 1$, Riedrich's theorem)
     over arbitrary $\sigma$-finite measure spaces `(T, μ)`, and
   - the non-$\Delta_2$ exponential Orlicz sequence space $\ell_{\exp}(\mathbb{N}; W)$
     (Remark 4.8).

## Main declarations

* `Papers.«arxiv-2112.00349».isAdmissibleSpace_generatedFNorm`,
  `Papers.«arxiv-2112.00349».isAdmissibleSpace_generatedFNormTwo`,
  `Papers.«arxiv-2112.00349».isAdmissibleSpace_generatedSNorm`,
  `Papers.«arxiv-2112.00349».isAdmissibleSpace_generatedSNormTwo`: Theorem 4.7 (`\label{final}`)
  yielding `IsAdmissibleSpace` directly on `(modularSubmodule ρ, |·|_f)`.
* `Papers.«arxiv-2112.00349».exists_fixedPoint_generatedFNorm`,
  `Papers.«arxiv-2112.00349».exists_fixedPoint_generatedSNorm`,
  `Papers.«arxiv-2112.00349».exists_fixedPoint_retract_generatedFNorm`,
  `Papers.«arxiv-2112.00349».exists_fixedPoint_retract_generatedSNorm`: fixed-point corollaries on
  modular spaces and their continuous retracts.
* `Papers.«arxiv-2112.00349».exists_subseq_ae_tendsto_of_cauchySeq_fNorm`,
  `Papers.«arxiv-2112.00349».IsSequentialFatou`,
  `Papers.«arxiv-2112.00349».isFrechetFSpace_generatedFNorm_of_fatou`,
  `Papers.«arxiv-2112.00349».isFrechetFSpace_generatedSNorm_of_fatou`: completeness of generated
  modular $F$-spaces under sequential Fatou lower semicontinuity.
* `Papers.«arxiv-2112.00349».isSequentialFatou_orliczSemimodular`,
  `Papers.«arxiv-2112.00349».isModularAdmissible_orliczPow`,
  `Papers.«arxiv-2112.00349».isAdmissibleSpace_orliczPow`,
  `Papers.«arxiv-2112.00349».exists_fixedPoint_orliczPow`,
  `Papers.«arxiv-2112.00349».isAdmissibleSpace_expOrlicz_seq`,
  `Papers.«arxiv-2112.00349».exists_fixedPoint_expOrlicz_seq`: Remark 4.8 unconditional
  instantiations on $L^p(T, \mu; W)$ ($0 < p \le 1$) and $\ell_{\exp}(\mathbb{N}; W)$.

## Source correspondence

* Section 4, Theorem 4.7 (`\label{final}`, lines 871–886) + Section 3, Theorems 3.4–3.6
  (`\label{thm1}`, `\label{fixpoint}`, `\label{fixpoint2}`) ->
  `isAdmissibleSpace_generatedFNorm`, `isAdmissibleSpace_generatedFNormTwo`,
  `isAdmissibleSpace_generatedSNorm`, `isAdmissibleSpace_generatedSNormTwo`,
  `exists_fixedPoint_generatedFNorm`, `exists_fixedPoint_generatedSNorm`,
  `exists_fixedPoint_retract_generatedFNorm`, `exists_fixedPoint_retract_generatedSNorm`
* Section 4, Remark 4.8 (`\label{examples}`, lines 887–892) ->
  `isModularAdmissible_orliczPow`, `isAdmissibleSpace_orliczPow`,
  `exists_fixedPoint_orliczPow`, `isAdmissibleSpace_expOrlicz_seq`,
  `exists_fixedPoint_expOrlicz_seq`

## Formalization notes

None in this module (see `Papers/arxiv-2112.00349/ModularSpaces.lean`,
`Papers/arxiv-2112.00349/Examples.lean`, and `README.md#formalization-notes`).
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped Topology ENNReal NNReal

namespace Papers.arxiv_2112_00349

/-! ### Modular Space Admissibility and Fixed-Point Corollaries -/

/-- Theorem 4.7 (`\label{final}`, generated $F$-norm Klee admissibility): If every `ρ i` satisfies
`IsModularAdmissible 𝕜 μ W (ρ i)` over a $\sigma$-finite measure space `(T, μ)` with Banach
codomain `W`, then `WithFNorm (generatedFNorm ρ f hf)` is Klee admissible. -/
theorem isAdmissibleSpace_generatedFNorm {𝕜 T W : Type*} [RCLike 𝕜] [MeasurableSpace T]
    {μ : Measure T} [SigmaFinite μ] [NormedAddCommGroup W] [NormedSpace 𝕜 W] [CompleteSpace W]
    {m : ℕ} [NeZero m] (ρ : Fin m → Semimodular 𝕜 (T →ₘ[μ] W))
    (hρ : ∀ i, IsModularAdmissible 𝕜 μ W (ρ i))
    (f : FNorm ℝ (Fin (m + 1) → ℝ)) (hf : IsCoordMonotoneFNorm f) :
    IsAdmissibleSpace 𝕜 (WithFNorm (generatedFNorm ρ f hf)) := by
  let _ : NormedSpace ℝ W := NormedSpace.restrictScalars ℝ 𝕜 W
  exact isAdmissibleSpace_of_isFAdmissible (isFAdmissible_generatedFNorm ρ hρ f hf)

/-- Single-semimodular Klee admissibility for `generatedFNormTwo` (Theorem 4.7 + Theorem 4.2). -/
theorem isAdmissibleSpace_generatedFNormTwo {𝕜 T W : Type*} [RCLike 𝕜] [MeasurableSpace T]
    {μ : Measure T} [SigmaFinite μ] [NormedAddCommGroup W] [NormedSpace 𝕜 W] [CompleteSpace W]
    (ρ : Semimodular 𝕜 (T →ₘ[μ] W)) (hρ : IsModularAdmissible 𝕜 μ W ρ)
    (f : FNorm ℝ (Fin 2 → ℝ)) (hf : IsCoordMonotoneFNorm f) :
    IsAdmissibleSpace 𝕜 (WithFNorm (generatedFNormTwo ρ f hf)) := by
  let _ : NormedSpace ℝ W := NormedSpace.restrictScalars ℝ 𝕜 W
  exact isAdmissibleSpace_of_isFAdmissible (isFAdmissible_generatedFNormTwo ρ hρ f hf)

/-- Theorem 4.7 (`\label{final}`, generated $s$-norm Klee admissibility): Under Theorem 4.4 and
modular admissibility of each `ρ i`, `WithFNorm ((generatedSNorm s hs0 ρ hρ_cvx hf).toFNorm hs0)`
is Klee admissible. -/
theorem isAdmissibleSpace_generatedSNorm {𝕜 T W : Type*} [RCLike 𝕜] [MeasurableSpace T]
    {μ : Measure T} [SigmaFinite μ] [NormedAddCommGroup W] [NormedSpace 𝕜 W] [CompleteSpace W]
    {m : ℕ} [NeZero m] (s : ℝ) (hs0 : 0 < s) (ρ : Fin m → Semimodular 𝕜 (T →ₘ[μ] W))
    (hρ_cvx : ∀ i, IsSConvexSemimodular s (ρ i)) (hρ : ∀ i, IsModularAdmissible 𝕜 μ W (ρ i))
    {f : (Fin (m + 1) → ℝ) → ℝ} (hf : IsCoordMonotoneConvex f) :
    IsAdmissibleSpace 𝕜 (WithFNorm ((generatedSNorm s hs0 ρ hρ_cvx hf).toFNorm hs0)) := by
  let _ : NormedSpace ℝ W := NormedSpace.restrictScalars ℝ 𝕜 W
  exact isAdmissibleSpace_of_isFAdmissible
    (isFAdmissible_generatedSNorm s hs0 ρ hρ_cvx hρ hf)

/-- Single-semimodular Klee admissibility for `generatedSNormTwo` (Theorem 4.7 + Theorem 4.5). -/
theorem isAdmissibleSpace_generatedSNormTwo {𝕜 T W : Type*} [RCLike 𝕜] [MeasurableSpace T]
    {μ : Measure T} [SigmaFinite μ] [NormedAddCommGroup W] [NormedSpace 𝕜 W] [CompleteSpace W]
    (s : ℝ) (hs0 : 0 < s) (ρ : Semimodular 𝕜 (T →ₘ[μ] W))
    (hρ_cvx : IsSConvexSemimodular s ρ) (hρ : IsModularAdmissible 𝕜 μ W ρ)
    {f : (Fin 2 → ℝ) → ℝ} (hf : IsCoordMonotoneConvex f) :
    IsAdmissibleSpace 𝕜 (WithFNorm ((generatedSNormTwo s hs0 ρ hρ_cvx hf).toFNorm hs0)) := by
  let _ : NormedSpace ℝ W := NormedSpace.restrictScalars ℝ 𝕜 W
  exact isAdmissibleSpace_of_isFAdmissible
    (isFAdmissible_generatedSNormTwo s hs0 ρ hρ_cvx hρ hf)

/-- Schauder–Klee fixed-point theorem on `(modularSubmodule (Semimodular.sup ρ), generatedFNorm)`
(Theorem 4.7 + Theorem 3.5). -/
theorem exists_fixedPoint_generatedFNorm {𝕜 T W : Type*} [RCLike 𝕜] [MeasurableSpace T]
    {μ : Measure T} [SigmaFinite μ] [NormedAddCommGroup W] [NormedSpace 𝕜 W] [CompleteSpace W]
    {m : ℕ} [NeZero m] (ρ : Fin m → Semimodular 𝕜 (T →ₘ[μ] W))
    (hρ : ∀ i, IsModularAdmissible 𝕜 μ W (ρ i))
    (f : FNorm ℝ (Fin (m + 1) → ℝ)) (hf : IsCoordMonotoneFNorm f)
    (Φ : C(WithFNorm (generatedFNorm ρ f hf), WithFNorm (generatedFNorm ρ f hf)))
    (hcompact : IsCompact (closure (Set.range Φ))) :
    ∃ x : WithFNorm (generatedFNorm ρ f hf), Φ x = x :=
  exists_fixedPoint_of_isAdmissible_fSpace
    (isAdmissibleSpace_generatedFNorm ρ hρ f hf) Φ hcompact

/-- Schauder–Klee fixed-point theorem on `(modularSubmodule (Semimodular.sup ρ), generatedSNorm)`
(Theorem 4.7 + Theorem 3.5). -/
theorem exists_fixedPoint_generatedSNorm {𝕜 T W : Type*} [RCLike 𝕜] [MeasurableSpace T]
    {μ : Measure T} [SigmaFinite μ] [NormedAddCommGroup W] [NormedSpace 𝕜 W] [CompleteSpace W]
    {m : ℕ} [NeZero m] (s : ℝ) (hs0 : 0 < s) (ρ : Fin m → Semimodular 𝕜 (T →ₘ[μ] W))
    (hρ_cvx : ∀ i, IsSConvexSemimodular s (ρ i)) (hρ : ∀ i, IsModularAdmissible 𝕜 μ W (ρ i))
    {f : (Fin (m + 1) → ℝ) → ℝ} (hf : IsCoordMonotoneConvex f)
    (Φ : C(WithFNorm ((generatedSNorm s hs0 ρ hρ_cvx hf).toFNorm hs0),
           WithFNorm ((generatedSNorm s hs0 ρ hρ_cvx hf).toFNorm hs0)))
    (hcompact : IsCompact (closure (Set.range Φ))) :
    ∃ x : WithFNorm ((generatedSNorm s hs0 ρ hρ_cvx hf).toFNorm hs0), Φ x = x :=
  exists_fixedPoint_of_isAdmissible_fSpace
    (isAdmissibleSpace_generatedSNorm s hs0 ρ hρ_cvx hρ hf) Φ hcompact

/-- Continuous-retract fixed-point theorem on `(modularSubmodule (Semimodular.sup ρ),
generatedFNorm)` (Theorem 4.7 + Theorem 3.6). -/
theorem exists_fixedPoint_retract_generatedFNorm {𝕜 T W : Type*} [RCLike 𝕜] [MeasurableSpace T]
    {μ : Measure T} [SigmaFinite μ] [NormedAddCommGroup W] [NormedSpace 𝕜 W] [CompleteSpace W]
    {m : ℕ} [NeZero m] (ρ : Fin m → Semimodular 𝕜 (T →ₘ[μ] W))
    (hρ : ∀ i, IsModularAdmissible 𝕜 μ W (ρ i))
    (f : FNorm ℝ (Fin (m + 1) → ℝ)) (hf : IsCoordMonotoneFNorm f)
    {Z : Set (WithFNorm (generatedFNorm ρ f hf))}
    (r : C(WithFNorm (generatedFNorm ρ f hf), Z)) (hr : ∀ z : Z, r z = z)
    (Φ : C(Z, Z)) (hcompact : IsCompact (closure (Subtype.val '' Set.range Φ))) :
    ∃ z : Z, Φ z = z :=
  exists_fixedPoint_of_retract
    (isAdmissibleSpace_generatedFNorm ρ hρ f hf) r hr Φ hcompact

/-- Continuous-retract fixed-point theorem on `(modularSubmodule (Semimodular.sup ρ),
generatedSNorm)` (Theorem 4.7 + Theorem 3.6). -/
theorem exists_fixedPoint_retract_generatedSNorm {𝕜 T W : Type*} [RCLike 𝕜] [MeasurableSpace T]
    {μ : Measure T} [SigmaFinite μ] [NormedAddCommGroup W] [NormedSpace 𝕜 W] [CompleteSpace W]
    {m : ℕ} [NeZero m] (s : ℝ) (hs0 : 0 < s) (ρ : Fin m → Semimodular 𝕜 (T →ₘ[μ] W))
    (hρ_cvx : ∀ i, IsSConvexSemimodular s (ρ i)) (hρ : ∀ i, IsModularAdmissible 𝕜 μ W (ρ i))
    {f : (Fin (m + 1) → ℝ) → ℝ} (hf : IsCoordMonotoneConvex f)
    {Z : Set (WithFNorm ((generatedSNorm s hs0 ρ hρ_cvx hf).toFNorm hs0))}
    (r : C(WithFNorm ((generatedSNorm s hs0 ρ hρ_cvx hf).toFNorm hs0), Z))
    (hr : ∀ z : Z, r z = z) (Φ : C(Z, Z))
    (hcompact : IsCompact (closure (Subtype.val '' Set.range Φ))) :
    ∃ z : Z, Φ z = z :=
  exists_fixedPoint_of_retract
    (isAdmissibleSpace_generatedSNorm s hs0 ρ hρ_cvx hρ hf) r hr Φ hcompact

/-! ### Sequential Fatou Completeness and Concrete Orlicz / Non-Locally-Convex $L^p$ Spaces -/

/-- Every Cauchy sequence in an $F$-admissible space over a $\sigma$-finite measure space with
Banach codomain `W` admits a subsequence converging $\mu$-almost everywhere to an element of
`T →ₘ[μ] W`. -/
theorem exists_subseq_ae_tendsto_of_cauchySeq_fNorm {𝕜 T W : Type*} [RCLike 𝕜]
    [MeasurableSpace T] {μ : Measure T} [SigmaFinite μ] [NormedAddCommGroup W] [NormedSpace 𝕜 W]
    [CompleteSpace W] {X : Submodule 𝕜 (T →ₘ[μ] W)} {N : FNorm 𝕜 X}
    (hX : IsFAdmissible 𝕜 μ W X N) {xseq : ℕ → WithFNorm N} (hcauchy : CauchySeq xseq) :
    ∃ (g : T →ₘ[μ] W) (φ : ℕ → ℕ), StrictMono φ ∧
      ∀ᵐ t ∂μ, Tendsto (fun k ↦ ((xseq (φ k)).val : T →ₘ[μ] W) t) atTop (𝓝 (g t)) := by
  classical
  by_cases hW : Subsingleton W
  · refine ⟨0, id, strictMono_id, ?_⟩
    filter_upwards [AEEqFun.coeFn_zero (α := T) (β := W) (μ := μ)] with _ _
    exact tendsto_const_nhds.congr fun _ ↦ Subsingleton.elim _ _
  have : Nontrivial W := not_subsingleton_iff_nontrivial.mp hW
  obtain ⟨w₀, hw₀⟩ : ∃ w₀ : W, w₀ ≠ 0 := exists_ne 0
  let A : ℕ → Set T := MeasureTheory.spanningSets μ
  have hAm : ∀ k, MeasurableSet (A k) := measurableSet_spanningSets μ
  have hAmono : Monotone A := monotone_spanningSets μ
  have hAfin : ∀ k, μ (A k) < ⊤ := measure_spanningSets_lt_top μ
  have hAunion : ⋃ k, A k = Set.univ := iUnion_spanningSets μ
  let badSet (k p q : ℕ) : Set T :=
    A k ∩ {t : T | ((1 / 2 : ℝ) ^ k) ≤
      ‖((xseq p).val : T →ₘ[μ] W) t - ((xseq q).val : T →ₘ[μ] W) t‖}
  have hbad_meas (k p q : ℕ) : MeasurableSet (badSet k p q) :=
    (hAm k).inter ((((xseq p).val : T →ₘ[μ] W).stronglyMeasurable.sub
      ((xseq q).val : T →ₘ[μ] W).stronglyMeasurable).norm.measurable measurableSet_Ici)
  have hbad_fin (k p q : ℕ) : μ (badSet k p q) < ⊤ :=
    (measure_mono Set.inter_subset_left).trans_lt (hAfin k)
  have hex_M : ∀ k : ℕ, ∃ M : ℕ, ∀ p ≥ M, ∀ q ≥ M,
      μ (badSet k p q) ≤ ((1 / 2 : ℝ≥0∞) ^ k) := by
    intro k
    by_contra! hno
    choose p hp q hq hgt using hno
    let dk : ℝ := (1 / 2 : ℝ) ^ k
    have hdk : 0 < dk := by positivity
    let zk : W := (((dk / ‖w₀‖ : ℝ) : 𝕜)) • w₀
    have hzk_ne : zk ≠ 0 :=
      smul_ne_zero (RCLike.ofReal_ne_zero.mpr (div_ne_zero hdk.ne' (norm_ne_zero_iff.mpr hw₀))) hw₀
    have hzk_norm : ‖zk‖ = dk := by
      dsimp [zk]
      rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (div_pos hdk (norm_pos_iff.mpr hw₀)),
        div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hw₀)]
    have hN_tend : Tendsto (fun n ↦ N ((xseq (p n)).val - (xseq (q n)).val)) atTop (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨N₀, hN₀⟩ := Metric.cauchySeq_iff.mp hcauchy ε hε
      refine eventually_atTop.mpr ⟨N₀, fun n hn ↦ ?_⟩
      have hd := hN₀ (p n) (hn.trans (hp n)) (q n) (hn.trans (hq n))
      rw [WithFNorm.dist_eq] at hd
      simpa [Real.dist_eq, abs_of_nonneg (N.apply_nonneg _)] using hd
    have hind_tend : Tendsto (fun n ↦
        N (hX.indicatorX (badSet k (p n) (q n)) (hbad_meas k (p n) (q n))
          (hbad_fin k (p n) (q n)) zk)) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ N.apply_nonneg _) (fun n ↦ hX.norm_le_of_ae_le ?_) hN_tend
      filter_upwards [aeIndicator_norm_ae μ (badSet k (p n) (q n)) (hbad_meas k (p n) (q n)) zk,
        AEEqFun.coeFn_sub ((xseq (p n)).val : T →ₘ[μ] W) ((xseq (q n)).val : T →ₘ[μ] W)]
        with t hind hsub
      rw [IsFAdmissible.indicatorX_coe, hind, Submodule.coe_sub, hsub, Pi.sub_apply]
      by_cases ht : t ∈ badSet k (p n) (q n)
      · rw [Set.indicator_of_mem ht, hzk_norm]; exact ht.2
      · rw [Set.indicator_of_notMem ht]; exact norm_nonneg _
    have hmeas_tend := (hX.tendsto_indicator_iff_measure
      (fun n ↦ badSet k (p n) (q n)) (fun n ↦ hbad_meas k (p n) (q n))
      (fun n ↦ hbad_fin k (p n) (q n)) hzk_ne).mp hind_tend
    have hpos : (0 : ℝ≥0∞) < (1 / 2 : ℝ≥0∞) ^ k := ENNReal.pow_pos (by norm_num) k
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp ((ENNReal.tendsto_nhds_zero.mp hmeas_tend) _ hpos)
    exact not_le_of_gt (hgt N₁) (hN₁ N₁ le_rfl)
  choose M hM using hex_M
  let φ : ℕ → ℕ := Nat.rec (M 0) (fun k prev ↦ max (M (k + 1)) (prev + 1))
  have hφ_strict : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦
    lt_of_lt_of_le (Nat.lt_succ_self (φ k)) (le_max_right _ _)
  have hφ_ge : ∀ k, M k ≤ φ k := fun k ↦ by cases k <;> [exact le_rfl; exact le_max_left _ _]
  have h_ae_cauchy_on : ∀ k₀ : ℕ, ∀ᵐ t ∂μ, t ∈ A k₀ →
      CauchySeq (fun k ↦ ((xseq (φ k)).val : T →ₘ[μ] W) t) := by
    intro k₀
    let E : ℕ → Set T := fun k ↦
      if _ : k₀ ≤ k then badSet k (φ (k + 1)) (φ k) else ∅
    have hE_le : ∀ k, μ (E k) ≤ (1 / 2 : ℝ≥0∞) ^ k := by
      intro k; dsimp [E]; split_ifs with hk
      · exact hM k (φ (k + 1)) ((hφ_ge k).trans (hφ_strict (Nat.lt_succ_self k)).le)
          (φ k) (hφ_ge k)
      · simp
    have hsum_ne_top : (∑' k, μ (E k)) ≠ ⊤ := by
      refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hE_le)
      rw [ENNReal.tsum_geometric]
      norm_num
    have hlim0 : μ (atTop.limsup E) = 0 := measure_limsup_atTop_eq_zero hsum_ne_top
    filter_upwards [compl_mem_ae_iff.mpr hlim0] with t ht htk₀
    rw [limsup_eq_iInf_iSup_of_nat] at ht
    simp only [Set.iSup_eq_iUnion, Set.iInf_eq_iInter, Set.mem_iInter, Set.mem_iUnion,
      Set.mem_compl_iff, not_forall, not_exists] at ht
    obtain ⟨K, hK⟩ := ht
    let K' := max K k₀
    have hstep : ∀ k ≥ K',
        dist (((xseq (φ k)).val : T →ₘ[μ] W) t) (((xseq (φ (k + 1))).val : T →ₘ[μ] W) t) ≤
          (1 / 2 : ℝ) ^ k := by
      intro k hk
      have hk_ge_k₀ : k₀ ≤ k := (le_max_right K k₀).trans hk
      have hnotE : t ∉ E k := hK k ((le_max_left K k₀).trans hk)
      dsimp [E] at hnotE
      rw [ite_eq_left hk_ge_k₀] at hnotE
      have htAk : t ∈ A k := hAmono hk_ge_k₀ htk₀
      have hlt : ¬ (1 / 2 : ℝ) ^ k ≤
          ‖((xseq (φ (k + 1))).val : T →ₘ[μ] W) t - ((xseq (φ k)).val : T →ₘ[μ] W) t‖ :=
        fun hle ↦ hnotE ⟨htAk, hle⟩
      rw [dist_comm, dist_eq_norm]
      exact (not_le.mp hlt).le
    let bfn : ℕ → ℝ := fun k ↦ if K' ≤ k then (1 / 2 : ℝ) ^ k else
      dist (((xseq (φ k)).val : T →ₘ[μ] W) t) (((xseq (φ (k + 1))).val : T →ₘ[μ] W) t)
    have hbfn_sum : Summable bfn := by
      refine (summable_nat_add_iff K').mp ?_
      refine (summable_geometric_two.mul_left ((1 / 2 : ℝ) ^ K')).congr fun k ↦ ?_
      dsimp [bfn]
      rw [ite_eq_left (Nat.le_add_left K' k), pow_add, mul_comm]
    exact cauchySeq_of_dist_le_of_summable bfn
      (fun k ↦ by dsimp [bfn]; split_ifs with hk <;> [exact hstep k hk; exact le_rfl]) hbfn_sum
  have h_ae_cauchy : ∀ᵐ t ∂μ, CauchySeq (fun k ↦ ((xseq (φ k)).val : T →ₘ[μ] W) t) := by
    filter_upwards [ae_all_iff.mpr h_ae_cauchy_on] with t ht
    obtain ⟨k₀, htk₀⟩ := Set.mem_iUnion.mp (hAunion ▸ Set.mem_univ t)
    exact ht k₀ htk₀
  have h_ae_conv : ∀ᵐ t ∂μ, ∃ y : W,
      Tendsto (fun k ↦ ((xseq (φ k)).val : T →ₘ[μ] W) t) atTop (𝓝 y) :=
    h_ae_cauchy.mono fun _ hc ↦ cauchySeq_tendsto_of_complete hc
  let g_raw : T → W := fun t ↦
    if h : ∃ y : W, Tendsto (fun k ↦ ((xseq (φ k)).val : T →ₘ[μ] W) t) atTop (𝓝 y)
    then h.choose else 0
  have hg_lim : ∀ᵐ t ∂μ,
      Tendsto (fun k ↦ ((xseq (φ k)).val : T →ₘ[μ] W) t) atTop (𝓝 (g_raw t)) := by
    filter_upwards [h_ae_conv] with t ht
    dsimp [g_raw]
    rw [dite_eq_left ht]
    exact ht.choose_spec
  have hg_meas : AEStronglyMeasurable g_raw μ :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun k ↦ ((xseq (φ k)).val : T →ₘ[μ] W).aestronglyMeasurable) hg_lim
  let g : T →ₘ[μ] W := AEEqFun.mk g_raw hg_meas
  refine ⟨g, φ, hφ_strict, ?_⟩
  filter_upwards [hg_lim, AEEqFun.coeFn_mk g_raw hg_meas] with t ht hmk
  rwa [hmk]

/-- Sequential Fatou lower semicontinuity for a semimodular `ρ` on `T →ₘ[μ] W`: if `fn` converges
$\mu$-almost everywhere to `f`, then `ρ f ≤ liminf_{n → ∞} ρ (fn n)`. -/
def IsSequentialFatou {𝕜 T W : Type*} [RCLike 𝕜] [MeasurableSpace T] {μ : Measure T}
    [NormedAddCommGroup W] [NormedSpace 𝕜 W] (ρ : Semimodular 𝕜 (T →ₘ[μ] W)) : Prop :=
  ∀ (fn : ℕ → T →ₘ[μ] W) (f : T →ₘ[μ] W),
    (∀ᵐ t ∂μ, Tendsto (fun n ↦ fn n t) atTop (𝓝 (f t))) →
    ρ f ≤ liminf (fun n ↦ ρ (fn n)) atTop

theorem isSequentialFatou_def {𝕜 T W : Type*} [RCLike 𝕜] [MeasurableSpace T] {μ : Measure T}
    [NormedAddCommGroup W] [NormedSpace 𝕜 W] (ρ : Semimodular 𝕜 (T →ₘ[μ] W)) :
    IsSequentialFatou ρ =
      ∀ (fn : ℕ → T →ₘ[μ] W) (f : T →ₘ[μ] W),
        (∀ᵐ t ∂μ, Tendsto (fun n ↦ fn n t) atTop (𝓝 (f t))) →
        ρ f ≤ liminf (fun n ↦ ρ (fn n)) atTop :=
  rfl

@[simp, grind =]
theorem isSequentialFatou_iff {𝕜 T W : Type*} [RCLike 𝕜] [MeasurableSpace T] {μ : Measure T}
    [NormedAddCommGroup W] [NormedSpace 𝕜 W] (ρ : Semimodular 𝕜 (T →ₘ[μ] W)) :
    IsSequentialFatou ρ ↔
      ∀ (fn : ℕ → T →ₘ[μ] W) (f : T →ₘ[μ] W),
        (∀ᵐ t ∂μ, Tendsto (fun n ↦ fn n t) atTop (𝓝 (f t))) →
        ρ f ≤ liminf (fun n ↦ ρ (fn n)) atTop :=
  Iff.rfl

private theorem cauchy_modular_of_cauchy_generatedFNorm {𝕜 T W : Type*} [RCLike 𝕜]
    [MeasurableSpace T] {μ : Measure T} [NormedAddCommGroup W] [NormedSpace 𝕜 W]
    {m : ℕ} [NeZero m] (ρ : Fin m → Semimodular 𝕜 (T →ₘ[μ] W))
    (f : FNorm ℝ (Fin (m + 1) → ℝ)) (hf : IsCoordMonotoneFNorm f)
    {xseq : ℕ → WithFNorm (generatedFNorm ρ f hf)} (hcauchy : CauchySeq xseq)
    (u : ℝ) (hu : 0 < u) (i : Fin m) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ p ≥ N₀, ∀ q ≥ N₀,
      ρ i (((u : 𝕜)⁻¹) • ((xseq p).val.1 - (xseq q).val.1)) ≤ ε := by
  by_contra! hbad
  choose p hp q hq hgt using hbad
  have hz_mem : ∀ n, (xseq (p n)).val.1 - (xseq (q n)).val.1 ∈
      modularSubmodule (Semimodular.sup ρ) := fun n ↦ ((xseq (p n)).val - (xseq (q n)).val).2
  have hval_tend : Tendsto (fun n ↦
      generatedFNormVal ρ f ((xseq (p n)).val.1 - (xseq (q n)).val.1)) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro δ hδ
    obtain ⟨N₀, hN₀⟩ := Metric.cauchySeq_iff.mp hcauchy δ hδ
    refine eventually_atTop.mpr ⟨N₀, fun n hn ↦ ?_⟩
    have hd := hN₀ (p n) (hn.trans (hp n)) (q n) (hn.trans (hq n))
    rw [WithFNorm.dist_eq] at hd
    simpa [Real.dist_eq, abs_of_nonneg (generatedFNormVal_nonneg ρ f _)] using hd
  have hρ_tend := (tendsto_generatedFNormVal_zero_iff ρ f hf hz_mem).mp hval_tend u hu i
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp ((ENNReal.tendsto_nhds_zero.mp hρ_tend) ε hε)
  exact not_le_of_gt (hgt N₁) (hN₁ N₁ le_rfl)

/-- Completeness (`IsFrechetFSpace`) of `(modularSubmodule (Semimodular.sup ρ), generatedFNorm)`
whenever each `ρ i` satisfies `IsModularAdmissible` and `IsSequentialFatou`. -/
theorem isFrechetFSpace_generatedFNorm_of_fatou {𝕜 T W : Type*} [RCLike 𝕜]
    [MeasurableSpace T] {μ : Measure T} [SigmaFinite μ] [NormedAddCommGroup W] [NormedSpace 𝕜 W]
    [CompleteSpace W] {m : ℕ} [NeZero m] (ρ : Fin m → Semimodular 𝕜 (T →ₘ[μ] W))
    (hρ : ∀ i, IsModularAdmissible 𝕜 μ W (ρ i)) (hfat : ∀ i, IsSequentialFatou (ρ i))
    (f : FNorm ℝ (Fin (m + 1) → ℝ)) (hf : IsCoordMonotoneFNorm f) :
    IsFrechetFSpace (generatedFNorm ρ f hf) := by
  rw [isFrechetFSpace_iff]
  refine Metric.complete_of_cauchySeq_tendsto fun xseq hcauchy ↦ ?_
  obtain ⟨g, φ, hφ, hg_lim⟩ :=
    exists_subseq_ae_tendsto_of_cauchySeq_fNorm (isFAdmissible_generatedFNorm ρ hρ f hf) hcauchy
  have h_mod_lim : ∀ u : ℝ, 0 < u → ∀ i : Fin m,
      Tendsto (fun n ↦ ρ i (((u : 𝕜)⁻¹) • ((xseq n).val.1 - g))) atTop (𝓝 0) := by
    intro u hu i
    rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := cauchy_modular_of_cauchy_generatedFNorm ρ f hf hcauchy u hu i hε
    refine eventually_atTop.mpr ⟨N₀, fun n hn ↦ ?_⟩
    have hae_u : ∀ᵐ t ∂μ, Tendsto
        (fun k ↦ ((((u : 𝕜)⁻¹) • ((xseq n).val.1 - (xseq (φ k)).val.1) : T →ₘ[μ] W) : T → W) t)
        atTop (𝓝 (((((u : 𝕜)⁻¹) • ((xseq n).val.1 - g) : T →ₘ[μ] W) : T → W) t)) := by
      have hall : ∀ᵐ t ∂μ, ∀ k : ℕ,
          ((((u : 𝕜)⁻¹) • ((xseq n).val.1 - (xseq (φ k)).val.1) : T →ₘ[μ] W) : T → W) t =
            (u : 𝕜)⁻¹ • (((xseq n).val.1 : T → W) t - ((xseq (φ k)).val.1 : T → W) t) := by
        rw [ae_all_iff]; intro k
        filter_upwards [AEEqFun.coeFn_smul ((u : 𝕜)⁻¹) ((xseq n).val.1 - (xseq (φ k)).val.1),
          AEEqFun.coeFn_sub (xseq n).val.1 (xseq (φ k)).val.1] with t hsm hsub
        rw [hsm, Pi.smul_apply, hsub, Pi.sub_apply]
      filter_upwards [hg_lim, hall,
        AEEqFun.coeFn_smul ((u : 𝕜)⁻¹) ((xseq n).val.1 - g),
        AEEqFun.coeFn_sub (xseq n).val.1 g] with t hlim h_eq hsm_g hsub_g
      rw [hsm_g, Pi.smul_apply, hsub_g, Pi.sub_apply]
      exact ((tendsto_const_nhds.sub hlim).const_smul ((u : 𝕜)⁻¹)).congr fun k ↦ (h_eq k).symm
    exact (hfat i _ _ hae_u).trans (liminf_le_of_frequently_le'
      ((hφ.tendsto_atTop.eventually_ge_atTop N₀).frequently.mono fun k hk ↦ hN₀ n hn (φ k) hk))
  have hg_mem : g ∈ modularSubmodule (Semimodular.sup ρ) := by
    rw [mem_modularSubmodule_sup_iff]
    intro i
    rw [mem_modularSubmodule_iff, ENNReal.tendsto_nhds_zero]
    intro ε hε
    rcases eq_or_ne ε ⊤ with rfl | hε_top
    · exact Eventually.of_forall fun _ ↦ le_top
    have hε2 : (0 : ℝ≥0∞) < ε / 2 := ENNReal.div_pos hε.ne' (by norm_num)
    obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp
      ((ENNReal.tendsto_nhds_zero.mp (h_mod_lim (1 / 2) (by norm_num) i)) (ε / 2) hε2)
    have h_diff_le : ρ i ((2 : 𝕜) • (g - (xseq n₀).val.1)) ≤ ε / 2 := by
      have h1 := hn₀ n₀ le_rfl
      have h2eq : (((1 / 2 : ℝ) : 𝕜)⁻¹) • ((xseq n₀).val.1 - g) =
          (-1 : 𝕜) • ((2 : 𝕜) • (g - (xseq n₀).val.1)) := by
        have hinv : (((1 / 2 : ℝ) : 𝕜)⁻¹) = (2 : 𝕜) := by
          rw [← map_inv₀, show (1 / 2 : ℝ)⁻¹ = (2 : ℝ) by norm_num, map_ofNat]
        rw [hinv]
        module
      rw [h2eq, (ρ i).map_smul_of_norm_eq_one (-1) _ (by simp)] at h1
      exact h1
    have hx_mem : (xseq n₀).val.1 ∈ modularSubmodule (ρ i) :=
      (mem_modularSubmodule_sup_iff ρ).mp (xseq n₀).val.2 i
    have hmul : Tendsto (fun t : ℝ ↦ 2 * t) (𝓝[>] (0 : ℝ)) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      have h0 : Tendsto (fun t : ℝ ↦ 2 * t) (𝓝 (0 : ℝ)) (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul
          (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0))
      exact ⟨h0.mono_left nhdsWithin_le_nhds,
        by filter_upwards [self_mem_nhdsWithin] with t ht; exact mul_pos two_pos ht⟩
    have hx2 := (ENNReal.tendsto_nhds_zero.mp (hx_mem.comp hmul)) (ε / 2) hε2
    filter_upwards [hx2, Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht1 ht_ioo
    have hsplit : (t : 𝕜) • g =
        ((1 / 2 : ℝ) : 𝕜) • (((2 * t : ℝ) : 𝕜) • (xseq n₀).val.1) +
          ((1 / 2 : ℝ) : 𝕜) • (((2 * t : ℝ) : 𝕜) • (g - (xseq n₀).val.1)) := by
      have hhalf : ((1 / 2 : ℝ) : 𝕜) * ((2 * t : ℝ) : 𝕜) = (t : 𝕜) := by
        rw [← map_mul]; norm_num
      rw [smul_smul, smul_smul, hhalf, ← smul_add, add_sub_cancel]
    have hmono : ρ i (((2 * t : ℝ) : 𝕜) • (g - (xseq n₀).val.1)) ≤
        ρ i ((2 : 𝕜) • (g - (xseq n₀).val.1)) := by
      have hle : 2 * t ≤ 2 := by linarith [ht_ioo.2]
      simpa [map_ofNat] using
        (ρ i).mono_smul (mul_nonneg two_pos.le ht_ioo.1.le) hle (g - (xseq n₀).val.1)
    calc
      ρ i ((t : 𝕜) • g) ≤ ρ i (((2 * t : ℝ) : 𝕜) • (xseq n₀).val.1) +
          ρ i (((2 * t : ℝ) : 𝕜) • (g - (xseq n₀).val.1)) := by
        rw [hsplit]; exact (ρ i).convex_le (by norm_num) (by norm_num) (by norm_num) _ _
      _ ≤ ε / 2 + ε / 2 := add_le_add ht1 (hmono.trans h_diff_le)
      _ = ε := ENNReal.add_halves ε
  let x_lim : WithFNorm (generatedFNorm ρ f hf) := WithFNorm.ofVal ⟨g, hg_mem⟩
  refine ⟨x_lim, WithFNorm.tendsto_iff_fNorm.mpr ?_⟩
  change Tendsto (fun n ↦ generatedFNormVal ρ f ((xseq n).val.1 - g)) atTop (𝓝 0)
  rw [tendsto_generatedFNormVal_zero_iff ρ f hf
    (fun n ↦ (modularSubmodule (Semimodular.sup ρ)).sub_mem (xseq n).val.2 hg_mem)]
  exact h_mod_lim

/-- Completeness (`IsFrechetFSpace`) of `(modularSubmodule (Semimodular.sup ρ), generatedSNorm)`
whenever each `ρ i` is $s$-convex, `IsModularAdmissible`, and `IsSequentialFatou`. -/
theorem isFrechetFSpace_generatedSNorm_of_fatou {𝕜 T W : Type*} [RCLike 𝕜]
    [MeasurableSpace T] {μ : Measure T} [SigmaFinite μ] [NormedAddCommGroup W] [NormedSpace 𝕜 W]
    [CompleteSpace W] {m : ℕ} [NeZero m] (s : ℝ) (hs0 : 0 < s)
    (ρ : Fin m → Semimodular 𝕜 (T →ₘ[μ] W)) (hρ_cvx : ∀ i, IsSConvexSemimodular s (ρ i))
    (hρ : ∀ i, IsModularAdmissible 𝕜 μ W (ρ i)) (hfat : ∀ i, IsSequentialFatou (ρ i))
    {f : (Fin (m + 1) → ℝ) → ℝ} (hf : IsCoordMonotoneConvex f) :
    IsFrechetFSpace ((generatedSNorm s hs0 ρ hρ_cvx hf).toFNorm hs0) := by
  let N := (generatedSNorm s hs0 ρ hρ_cvx hf).toFNorm hs0
  rw [isFrechetFSpace_iff]
  refine Metric.complete_of_cauchySeq_tendsto fun xseq hcauchy ↦ ?_
  obtain ⟨g, φ, hφ, hg_lim⟩ :=
    exists_subseq_ae_tendsto_of_cauchySeq_fNorm
      (isFAdmissible_generatedSNorm s hs0 ρ hρ_cvx hρ hf) hcauchy
  have hcauchy_mod : ∀ u : ℝ, 0 < u → ∀ i : Fin m, ∀ {ε : ℝ≥0∞}, 0 < ε →
      ∃ N₀ : ℕ, ∀ p ≥ N₀, ∀ q ≥ N₀,
        ρ i (((u : 𝕜)⁻¹) • ((xseq p).val.1 - (xseq q).val.1)) ≤ ε := by
    intro u hu i ε hε
    by_contra! hbad
    choose p hp q hq hgt using hbad
    have hz_mem : ∀ n, (xseq (p n)).val.1 - (xseq (q n)).val.1 ∈
        modularSubmodule (Semimodular.sup ρ) := fun n ↦ ((xseq (p n)).val - (xseq (q n)).val).2
    have hval_tend : Tendsto (fun n ↦
        generatedSNormVal s ρ f ((xseq (p n)).val.1 - (xseq (q n)).val.1)) atTop (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro δ hδ
      obtain ⟨N₀, hN₀⟩ := Metric.cauchySeq_iff.mp hcauchy δ hδ
      refine eventually_atTop.mpr ⟨N₀, fun n hn ↦ ?_⟩
      have hd := hN₀ (p n) (hn.trans (hp n)) (q n) (hn.trans (hq n))
      rw [WithFNorm.dist_eq] at hd
      simpa [N, Real.dist_eq, abs_of_nonneg (generatedSNormVal_nonneg s ρ hf _)] using hd
    have hρ_tend := (tendsto_generatedSNormVal_zero_iff hs0 ρ hρ_cvx hf hz_mem).mp hval_tend u hu i
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp ((ENNReal.tendsto_nhds_zero.mp hρ_tend) ε hε)
    exact not_le_of_gt (hgt N₁) (hN₁ N₁ le_rfl)
  have h_mod_lim : ∀ u : ℝ, 0 < u → ∀ i : Fin m,
      Tendsto (fun n ↦ ρ i (((u : 𝕜)⁻¹) • ((xseq n).val.1 - g))) atTop (𝓝 0) := by
    intro u hu i
    rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := hcauchy_mod u hu i hε
    refine eventually_atTop.mpr ⟨N₀, fun n hn ↦ ?_⟩
    have hae_u : ∀ᵐ t ∂μ, Tendsto
        (fun k ↦ ((((u : 𝕜)⁻¹) • ((xseq n).val.1 - (xseq (φ k)).val.1) : T →ₘ[μ] W) : T → W) t)
        atTop (𝓝 (((((u : 𝕜)⁻¹) • ((xseq n).val.1 - g) : T →ₘ[μ] W) : T → W) t)) := by
      have hall : ∀ᵐ t ∂μ, ∀ k : ℕ,
          ((((u : 𝕜)⁻¹) • ((xseq n).val.1 - (xseq (φ k)).val.1) : T →ₘ[μ] W) : T → W) t =
            (u : 𝕜)⁻¹ • (((xseq n).val.1 : T → W) t - ((xseq (φ k)).val.1 : T → W) t) := by
        rw [ae_all_iff]; intro k
        filter_upwards [AEEqFun.coeFn_smul ((u : 𝕜)⁻¹) ((xseq n).val.1 - (xseq (φ k)).val.1),
          AEEqFun.coeFn_sub (xseq n).val.1 (xseq (φ k)).val.1] with t hsm hsub
        rw [hsm, Pi.smul_apply, hsub, Pi.sub_apply]
      filter_upwards [hg_lim, hall,
        AEEqFun.coeFn_smul ((u : 𝕜)⁻¹) ((xseq n).val.1 - g),
        AEEqFun.coeFn_sub (xseq n).val.1 g] with t hlim h_eq hsm_g hsub_g
      rw [hsm_g, Pi.smul_apply, hsub_g, Pi.sub_apply]
      exact ((tendsto_const_nhds.sub hlim).const_smul ((u : 𝕜)⁻¹)).congr fun k ↦ (h_eq k).symm
    exact (hfat i _ _ hae_u).trans (liminf_le_of_frequently_le'
      ((hφ.tendsto_atTop.eventually_ge_atTop N₀).frequently.mono fun k hk ↦ hN₀ n hn (φ k) hk))
  have hg_mem : g ∈ modularSubmodule (Semimodular.sup ρ) := by
    obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp (Filter.eventually_all.mpr fun i ↦
      (ENNReal.tendsto_nhds_zero.mp (h_mod_lim 1 one_pos i)) 1 one_pos)
    have hdiff_mem : (xseq n₀).val.1 - g ∈ modularSubmodule (Semimodular.sup ρ) := by
      rw [mem_modularSubmodule_sup_iff]
      intro i
      have hfin : (xseq n₀).val.1 - g ∈ finiteRaySet (ρ i) :=
        ⟨1, one_pos, by simpa using (hn₀ n₀ le_rfl i).trans_lt ENNReal.one_lt_top⟩
      rwa [← SetLike.mem_coe, modularSubmodule_eq_finiteRay_of_isSConvex hs0 (hρ_cvx i)]
    have hsub := (modularSubmodule (Semimodular.sup ρ)).sub_mem (xseq n₀).val.2 hdiff_mem
    simpa [sub_sub_cancel] using hsub
  let x_lim : WithFNorm N := WithFNorm.ofVal ⟨g, hg_mem⟩
  refine ⟨x_lim, WithFNorm.tendsto_iff_fNorm.mpr ?_⟩
  change Tendsto (fun n ↦ generatedSNormVal s ρ f ((xseq n).val.1 - g)) atTop (𝓝 0)
  rw [tendsto_generatedSNormVal_zero_iff hs0 ρ hρ_cvx hf
    (fun n ↦ (modularSubmodule (Semimodular.sup ρ)).sub_mem (xseq n).val.2 hg_mem)]
  exact h_mod_lim

/-- Every Orlicz semimodular `orliczSemimodular 𝕜 μ W φ hφ` satisfies `IsSequentialFatou` by
Fatou's lemma and continuity of `φ` on `[0, ∞)`. -/
theorem isSequentialFatou_orliczSemimodular (𝕜 : Type*) [RCLike 𝕜] {T : Type*}
    [MeasurableSpace T] (μ : Measure T) (W : Type*) [NormedAddCommGroup W] [NormedSpace 𝕜 W]
    {s : ℝ} (φ : ℝ → ℝ) (hφ : IsOrliczFunction s φ) :
    IsSequentialFatou (orliczSemimodular 𝕜 μ W φ hφ) := by
  intro fn f hlim
  have hcont : Continuous (fun r : ℝ ↦ ENNReal.ofReal (φ (max r 0))) :=
    ENNReal.continuous_ofReal.comp
      (hφ.continuousOn.comp_continuous (continuous_id.max continuous_const)
        fun r ↦ le_max_right r 0)
  have hae_eq : ∀ᵐ t ∂μ, ENNReal.ofReal (φ ‖f t‖) ≤
      liminf (fun n ↦ ENNReal.ofReal (φ ‖fn n t‖)) atTop := by
    filter_upwards [hlim] with t ht
    have ht' : Tendsto (fun n ↦ ENNReal.ofReal (φ ‖fn n t‖)) atTop
        (𝓝 (ENNReal.ofReal (φ ‖f t‖))) := by
      have hc := (hcont.tendsto ‖f t‖).comp ht.norm
      simpa [Function.comp_def, max_eq_left (norm_nonneg _)] using hc
    exact ht'.liminf_eq.symm.le
  have hmeas : ∀ n, AEMeasurable (fun t ↦ ENNReal.ofReal (φ ‖fn n t‖)) μ := fun n ↦ by
    have hEq : (fun t ↦ ENNReal.ofReal (φ ‖fn n t‖)) =
        fun t ↦ ENNReal.ofReal (φ (max ‖fn n t‖ 0)) := by
      ext t; rw [max_eq_left (norm_nonneg _)]
    rw [hEq]
    exact hcont.measurable.comp_aemeasurable (fn n).aestronglyMeasurable.norm.aemeasurable
  exact (lintegral_mono_ae hae_eq).trans (lintegral_liminf_le' hmeas)

/-- Power Orlicz modular `orliczSemimodular 𝕜 μ W (orliczPow p)` (`0 < p ≤ 1`) is
modular-admissible on **every** measure space `(T, μ)`. -/
theorem isModularAdmissible_orliczPow (𝕜 : Type*) [RCLike 𝕜] {T : Type*} [MeasurableSpace T]
    (μ : Measure T) (W : Type*) [NormedAddCommGroup W] [NormedSpace 𝕜 W]
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    IsModularAdmissible 𝕜 μ W
      (orliczSemimodular 𝕜 μ W (orliczPow p) (isOrliczFunction_orliczPow hp0 hp1)) := by
  let hφ := isOrliczFunction_orliczPow hp0 hp1
  let ρ := orliczSemimodular 𝕜 μ W (orliczPow p) hφ
  have hρ_cvx : IsSConvexSemimodular p ρ := isSConvexSemimodular_orlicz 𝕜 μ W (orliczPow p) hφ
  have hind_eval : ∀ {A : Set T} (hA : MeasurableSet A) (v : W),
      ρ (aeIndicator μ A hA v) = ENNReal.ofReal (‖v‖ ^ p) * μ A := by
    intro A hA v
    have hae : ∀ᵐ t ∂μ, ENNReal.ofReal (orliczPow p ‖(aeIndicator μ A hA v : T → W) t‖) =
        A.indicator (fun _ ↦ ENNReal.ofReal (‖v‖ ^ p)) t := by
      filter_upwards [aeIndicator_norm_ae μ A hA v] with t ht
      rw [ht]
      by_cases htA : t ∈ A
      · simp [htA, orliczPow_apply]
      · simp [htA, orliczPow_apply, Real.zero_rpow hp0.ne']
    change ∫⁻ t, ENNReal.ofReal (orliczPow p ‖(aeIndicator μ A hA v : T → W) t‖) ∂μ = _
    rw [lintegral_congr_ae hae, lintegral_indicator hA, setLIntegral_const]
  refine
    { simple_le := by
        rw [simpleFiniteSupport_def, Submodule.span_le]
        rintro g ⟨A, hA, hμA, w, rfl⟩
        have hfin : aeIndicator μ A hA w ∈ finiteRaySet ρ :=
          ⟨1, one_pos, by
            simpa [hind_eval hA w] using ENNReal.mul_lt_top ENNReal.ofReal_lt_top hμA⟩
        change aeIndicator μ A hA w ∈ (modularSubmodule ρ : Set (T →ₘ[μ] W))
        rwa [modularSubmodule_eq_finiteRay_of_isSConvex hp0 hρ_cvx]
      solid := fun {f g} hle ↦ by
        have hdom : ∀ u : ℝ, 0 < u → ρ (((u : 𝕜)⁻¹) • f) ≤ ρ (((u : 𝕜)⁻¹) • g.1) := by
          intro u _
          refine lintegral_mono_ae ?_
          filter_upwards [hle, AEEqFun.coeFn_smul ((u : 𝕜)⁻¹) f,
            AEEqFun.coeFn_smul ((u : 𝕜)⁻¹) g.1] with t ht hsf hsg
          rw [hsf, hsg, Pi.smul_apply, Pi.smul_apply, norm_smul, norm_smul]
          exact ENNReal.ofReal_le_ofReal (hφ.mono (by positivity)
            (mul_le_mul_of_nonneg_left ht (norm_nonneg _)))
        refine ⟨?_, hdom⟩
        obtain ⟨r, hr, hrg⟩ := modularSubmodule_subset_finiteRaySet ρ g.2
        have hf_fin : f ∈ finiteRaySet ρ := ⟨r, hr, by
          have hd := hdom r⁻¹ (inv_pos.mpr hr)
          rw [show (((r⁻¹ : ℝ) : 𝕜)⁻¹) = (r : 𝕜) by rw [← map_inv₀, inv_inv]] at hd
          exact hd.trans_lt hrg⟩
        rwa [← SetLike.mem_coe, modularSubmodule_eq_finiteRay_of_isSConvex hp0 hρ_cvx]
      tendsto_indicator_of_norm := fun {A} hA hμA w hw u hu ↦ by
        have heq : (fun n ↦ ρ (((u : 𝕜)⁻¹) • aeIndicator μ A hA (w n))) =
            fun n ↦ ENNReal.ofReal ((u⁻¹ * ‖w n‖) ^ p) * μ A := by
          funext n
          rw [← aeIndicator_smul, hind_eval hA, norm_smul, norm_inv, RCLike.norm_ofReal,
            abs_of_pos hu]
        rw [heq]
        have h1 : Tendsto (fun n ↦ (u⁻¹ * ‖w n‖) ^ p) atTop (𝓝 0) := by
          have hm : Tendsto (fun n ↦ u⁻¹ * ‖w n‖) atTop (𝓝 0) := by
            simpa using tendsto_const_nhds.mul hw
          have hrp := (Real.continuousAt_rpow_const 0 p (Or.inr hp0.le)).tendsto
          rw [Real.zero_rpow hp0.ne'] at hrp
          exact hrp.comp hm
        have h2 : Tendsto (fun n ↦ ENNReal.ofReal ((u⁻¹ * ‖w n‖) ^ p)) atTop (𝓝 0) := by
          simpa [Function.comp_def, ENNReal.ofReal_zero] using
            (ENNReal.continuous_ofReal.tendsto 0).comp h1
        simpa using ENNReal.Tendsto.mul_const h2 (Or.inr hμA.ne)
      tendsto_indicator_iff_measure := fun A hA _ {w} hw ↦ by
        constructor
        · intro h_tend
          have h1 := h_tend 1 one_pos
          have heq : (fun n ↦ ρ ((((1 : ℝ) : 𝕜)⁻¹) • aeIndicator μ (A n) (hA n) w)) =
              fun n ↦ ENNReal.ofReal (‖w‖ ^ p) * μ (A n) := by
            funext n; simp [hind_eval (hA n) w]
          dsimp only [ρ] at heq
          rw [heq] at h1
          have hc0 : ENNReal.ofReal (‖w‖ ^ p) ≠ 0 :=
            (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (norm_pos_iff.mpr hw) p)).ne'
          have hmul := ENNReal.Tendsto.const_mul h1
            (a := (ENNReal.ofReal (‖w‖ ^ p))⁻¹) (Or.inr (ENNReal.inv_ne_top.mpr hc0))
          simpa [← mul_assoc, ENNReal.inv_mul_cancel hc0 ENNReal.ofReal_ne_top] using hmul
        · intro hμ u hu
          have heq : (fun n ↦ ρ (((u : 𝕜)⁻¹) • aeIndicator μ (A n) (hA n) w)) =
              fun n ↦ ENNReal.ofReal ((u⁻¹ * ‖w‖) ^ p) * μ (A n) := by
            funext n
            rw [← aeIndicator_smul, hind_eval (hA n), norm_smul, norm_inv, RCLike.norm_ofReal,
              abs_of_pos hu]
          rw [heq]
          simpa using ENNReal.Tendsto.const_mul hμ (Or.inr ENNReal.ofReal_ne_top)
      tendsto_of_ae_tendsto := fun f fn hae hdom u hu ↦ by
        obtain ⟨r, hr, hrf⟩ := modularSubmodule_subset_finiteRaySet ρ f.2
        have hf_int : ∫⁻ t, ENNReal.ofReal (‖(f : T →ₘ[μ] W) t‖ ^ p) ∂μ < ⊤ := by
          have hsc : ∀ᵐ t ∂μ, ENNReal.ofReal (orliczPow p ‖((r : 𝕜) • f.1 : T →ₘ[μ] W) t‖) =
              ENNReal.ofReal (r ^ p) * ENNReal.ofReal (‖(f : T →ₘ[μ] W) t‖ ^ p) := by
            filter_upwards [AEEqFun.coeFn_smul (r : 𝕜) f.1] with t ht
            rw [ht, Pi.smul_apply, norm_smul, RCLike.norm_ofReal, abs_of_pos hr, orliczPow_apply,
              max_eq_left (mul_nonneg hr.le (norm_nonneg _)), Real.mul_rpow hr.le (norm_nonneg _),
              ENNReal.ofReal_mul (Real.rpow_nonneg hr.le p)]
          have hmeas : AEMeasurable (fun t ↦ ENNReal.ofReal (‖(f : T →ₘ[μ] W) t‖ ^ p)) μ :=
            ENNReal.measurable_ofReal.comp_aemeasurable
              (f.1.aestronglyMeasurable.norm.aemeasurable.pow_const p)
          have hlt : ENNReal.ofReal (r ^ p) *
              ∫⁻ t, ENNReal.ofReal (‖(f : T →ₘ[μ] W) t‖ ^ p) ∂μ < ⊤ := by
            rw [← lintegral_const_mul'' _ hmeas, ← lintegral_congr_ae hsc]
            exact hrf
          by_contra htop; rw [not_lt, top_le_iff] at htop
          exact hlt.ne (htop ▸ ENNReal.mul_top
            (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hr p)).ne')
        let bound : T → ℝ≥0∞ := fun t ↦
          ENNReal.ofReal ((2 * u⁻¹) ^ p) * ENNReal.ofReal (‖(f : T →ₘ[μ] W) t‖ ^ p)
        have hbound_ne : (∫⁻ t, bound t ∂μ) ≠ ⊤ := by
          have hmeas : AEMeasurable (fun t ↦ ENNReal.ofReal (‖(f : T →ₘ[μ] W) t‖ ^ p)) μ :=
            ENNReal.measurable_ofReal.comp_aemeasurable
              (f.1.aestronglyMeasurable.norm.aemeasurable.pow_const p)
          rw [lintegral_const_mul'' _ hmeas]
          exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf_int).ne
        have h_le : ∀ n, ∀ᵐ t ∂μ,
            ENNReal.ofReal (orliczPow p ‖((((u : 𝕜)⁻¹) • (fn n - f).1 : T →ₘ[μ] W) : T → W) t‖) ≤
              bound t := by
          intro n
          filter_upwards [hdom n, AEEqFun.coeFn_smul ((u : 𝕜)⁻¹) (fn n - f).1,
            AEEqFun.coeFn_sub (fn n).1 f.1] with t hdt hsm hsub
          rw [hsm, Pi.smul_apply, Submodule.coe_sub, hsub, Pi.sub_apply, norm_smul, norm_inv,
            RCLike.norm_ofReal, abs_of_pos hu, orliczPow_apply, max_eq_left (by positivity)]
          have hn2 : u⁻¹ * ‖(fn n : T →ₘ[μ] W) t - (f : T →ₘ[μ] W) t‖ ≤
              (2 * u⁻¹) * ‖(f : T →ₘ[μ] W) t‖ := by
            have h1 := (norm_sub_le ((fn n : T →ₘ[μ] W) t) ((f : T →ₘ[μ] W) t)).trans
              (add_le_add hdt le_rfl)
            nlinarith [inv_pos.mpr hu]
          exact (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by positivity) hn2 hp0.le)).trans_eq
            (by rw [Real.mul_rpow (by positivity) (norm_nonneg _),
              ENNReal.ofReal_mul (by positivity)])
        have h_lim : ∀ᵐ t ∂μ, Tendsto (fun n ↦ ENNReal.ofReal
            (orliczPow p ‖((((u : 𝕜)⁻¹) • (fn n - f).1 : T →ₘ[μ] W) : T → W) t‖)) atTop (𝓝 0) := by
          have hall : ∀ᵐ t ∂μ, ∀ n : ℕ,
              ((((u : 𝕜)⁻¹) • (fn n - f).1 : T →ₘ[μ] W) : T → W) t =
                (u : 𝕜)⁻¹ • ((fn n : T →ₘ[μ] W) t - (f : T →ₘ[μ] W) t) := by
            rw [ae_all_iff]; intro n
            filter_upwards [AEEqFun.coeFn_smul ((u : 𝕜)⁻¹) (fn n - f).1,
              AEEqFun.coeFn_sub (fn n).1 f.1] with t hsm hsub
            rw [hsm, Pi.smul_apply, Submodule.coe_sub, hsub, Pi.sub_apply]
          filter_upwards [hae, hall] with t ht heq
          have hn0 : Tendsto (fun n ↦
              ‖((((u : 𝕜)⁻¹) • (fn n - f).1 : T →ₘ[μ] W) : T → W) t‖) atTop (𝓝 0) := by
            have hs : Tendsto (fun n ↦
                (u : 𝕜)⁻¹ • ((fn n : T →ₘ[μ] W) t - (f : T →ₘ[μ] W) t)) atTop (𝓝 0) := by
              simpa using (ht.sub_const ((f : T →ₘ[μ] W) t)).const_smul ((u : 𝕜)⁻¹)
            simpa using (hs.congr fun n ↦ (heq n).symm).norm
          have hrp := (Real.continuousAt_rpow_const 0 p (Or.inr hp0.le)).tendsto
          rw [Real.zero_rpow hp0.ne'] at hrp
          have hc : Tendsto (fun n ↦
              ENNReal.ofReal (‖((((u : 𝕜)⁻¹) • (fn n - f).1 : T →ₘ[μ] W) : T → W) t‖ ^ p))
              atTop (𝓝 0) := by
            simpa [Function.comp_def, ENNReal.ofReal_zero] using
              (ENNReal.continuous_ofReal.tendsto 0).comp (hrp.comp hn0)
          exact hc.congr fun n ↦ by simp [orliczPow_apply]
        have h_meas : ∀ n, AEMeasurable (fun t ↦ ENNReal.ofReal
            (orliczPow p ‖((((u : 𝕜)⁻¹) • (fn n - f).1 : T →ₘ[μ] W) : T → W) t‖)) μ := fun n ↦
          ENNReal.measurable_ofReal.comp_aemeasurable (((((u : 𝕜)⁻¹) • (fn n - f).1 :
            T →ₘ[μ] W).aestronglyMeasurable.norm.aemeasurable.max aemeasurable_const).pow_const p)
        simpa [ρ, orliczSemimodular_apply] using
          tendsto_lintegral_of_dominated_convergence' bound h_meas h_le hbound_ne h_lim }

private theorem isFrechetFSpace_generatedSNormTwo_of_fatou {𝕜 T W : Type*} [RCLike 𝕜]
    [MeasurableSpace T] {μ : Measure T} [SigmaFinite μ] [NormedAddCommGroup W] [NormedSpace 𝕜 W]
    [CompleteSpace W] (s : ℝ) (hs0 : 0 < s) (ρ : Semimodular 𝕜 (T →ₘ[μ] W))
    (hρ_cvx : IsSConvexSemimodular s ρ) (hρ : IsModularAdmissible 𝕜 μ W ρ)
    (hfat : IsSequentialFatou ρ) {f : (Fin 2 → ℝ) → ℝ} (hf : IsCoordMonotoneConvex f) :
    IsFrechetFSpace ((generatedSNormTwo s hs0 ρ hρ_cvx hf).toFNorm hs0) := by
  let ρ1 : Fin 1 → Semimodular 𝕜 (T →ₘ[μ] W) := fun _ ↦ ρ
  have hcomp1 := isFrechetFSpace_generatedSNorm_of_fatou s hs0 ρ1 (fun _ ↦ hρ_cvx)
    (fun _ ↦ hρ) (fun _ ↦ hfat) hf
  rw [isFrechetFSpace_iff] at hcomp1 ⊢
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  let e : WithFNorm ((generatedSNorm s hs0 ρ1 (fun _ ↦ hρ_cvx) hf).toFNorm hs0) →
      WithFNorm ((generatedSNormTwo s hs0 ρ hρ_cvx hf).toFNorm hs0) := fun x ↦
    WithFNorm.ofVal ⟨x.val.1, (mem_modularSubmodule_sup_iff ρ1).mp x.val.2 0⟩
  let e_inv : WithFNorm ((generatedSNormTwo s hs0 ρ hρ_cvx hf).toFNorm hs0) →
      WithFNorm ((generatedSNorm s hs0 ρ1 (fun _ ↦ hρ_cvx) hf).toFNorm hs0) := fun y ↦
    WithFNorm.ofVal ⟨y.val.1, (mem_modularSubmodule_sup_iff ρ1).mpr fun _ ↦ y.val.2⟩
  have he_iso : Isometry e := Isometry.of_dist_eq fun x y ↦ by
    rw [WithFNorm.dist_eq, WithFNorm.dist_eq]; rfl
  have h_iso_inv : Isometry e_inv := Isometry.of_dist_eq fun x y ↦ by
    rw [WithFNorm.dist_eq, WithFNorm.dist_eq]; rfl
  let _ : CompleteSpace
      (WithFNorm ((generatedSNorm s hs0 ρ1 (fun _ ↦ hρ_cvx) hf).toFNorm hs0)) := hcomp1
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete (h_iso_inv.uniformContinuous.comp_cauchySeq hu)
  exact ⟨e z, (he_iso.continuous.tendsto z).comp hz⟩

/-- Unconditional Klee admissibility of the non-locally-convex Bochner $L^p(T, \mu; W)$ space
($0 < p \le 1$, vector-valued Riedrich theorem) on any $\sigma$-finite measure space `(T, μ)`,
equipped with any generated $s$-norm `generatedSNormTwo`. -/
theorem isAdmissibleSpace_orliczPow (𝕜 : Type*) [RCLike 𝕜] {T : Type*} [MeasurableSpace T]
    (μ : Measure T) [SigmaFinite μ] (W : Type*) [NormedAddCommGroup W] [NormedSpace 𝕜 W]
    [CompleteSpace W] {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {f : (Fin 2 → ℝ) → ℝ} (hf : IsCoordMonotoneConvex f) :
    IsAdmissibleSpace 𝕜 (WithFNorm
      ((generatedSNormTwo p hp0
        (orliczSemimodular 𝕜 μ W (orliczPow p) (isOrliczFunction_orliczPow hp0 hp1))
        (isSConvexSemimodular_orlicz 𝕜 μ W (orliczPow p) (isOrliczFunction_orliczPow hp0 hp1))
        hf).toFNorm hp0)) := by
  let hφ := isOrliczFunction_orliczPow hp0 hp1
  let ρ := orliczSemimodular 𝕜 μ W (orliczPow p) hφ
  let hρ_cvx := isSConvexSemimodular_orlicz 𝕜 μ W (orliczPow p) hφ
  let hρ_adm := isModularAdmissible_orliczPow 𝕜 μ W hp0 hp1
  exact isAdmissibleSpace_generatedSNormTwo p hp0 ρ hρ_cvx hρ_adm hf

/-- Unconditional Schauder–Klee fixed-point theorem on $L^p(T, \mu; W)$ ($0 < p \le 1$). -/
theorem exists_fixedPoint_orliczPow (𝕜 : Type*) [RCLike 𝕜] {T : Type*} [MeasurableSpace T]
    (μ : Measure T) [SigmaFinite μ] (W : Type*) [NormedAddCommGroup W] [NormedSpace 𝕜 W]
    [CompleteSpace W] {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {f : (Fin 2 → ℝ) → ℝ} (hf : IsCoordMonotoneConvex f)
    (Φ : C(WithFNorm ((generatedSNormTwo p hp0
             (orliczSemimodular 𝕜 μ W (orliczPow p) (isOrliczFunction_orliczPow hp0 hp1))
             (isSConvexSemimodular_orlicz 𝕜 μ W (orliczPow p)
               (isOrliczFunction_orliczPow hp0 hp1)) hf).toFNorm hp0),
           WithFNorm ((generatedSNormTwo p hp0
             (orliczSemimodular 𝕜 μ W (orliczPow p) (isOrliczFunction_orliczPow hp0 hp1))
             (isSConvexSemimodular_orlicz 𝕜 μ W (orliczPow p)
               (isOrliczFunction_orliczPow hp0 hp1)) hf).toFNorm hp0)))
    (hcompact : IsCompact (closure (Set.range Φ))) :
    ∃ x, Φ x = x :=
  exists_fixedPoint_of_isAdmissible_fSpace (isAdmissibleSpace_orliczPow 𝕜 μ W hp0 hp1 hf) Φ hcompact

/-- Unconditional Klee admissibility of the non-$\Delta_2$ exponential Orlicz sequence space
`(modularSubmodule (orliczSemimodular 𝕜 Measure.count W expOrlicz ...), generatedSNormTwo)`
(Remark 4.8 + Theorem 4.7 + Theorem 3.4). -/
theorem isAdmissibleSpace_expOrlicz_seq (𝕜 : Type*) [RCLike 𝕜] (W : Type*)
    [NormedAddCommGroup W] [NormedSpace 𝕜 W] [CompleteSpace W]
    {f : (Fin 2 → ℝ) → ℝ} (hf : IsCoordMonotoneConvex f) :
    IsAdmissibleSpace 𝕜 (WithFNorm
      ((generatedSNormTwo 1 zero_lt_one
        (orliczSemimodular 𝕜 (Measure.count : Measure ℕ) W expOrlicz isOrliczFunction_expOrlicz)
        (isSConvexSemimodular_orlicz 𝕜 (Measure.count : Measure ℕ) W expOrlicz
          isOrliczFunction_expOrlicz)
        hf).toFNorm zero_lt_one)) := by
  let μ : Measure ℕ := Measure.count
  let ρ := orliczSemimodular 𝕜 μ W expOrlicz isOrliczFunction_expOrlicz
  let hρ_cvx := isSConvexSemimodular_orlicz 𝕜 μ W expOrlicz isOrliczFunction_expOrlicz
  let hρ_adm := isModularAdmissible_expOrlicz_seq 𝕜 W
  exact isAdmissibleSpace_generatedSNormTwo 1 zero_lt_one ρ hρ_cvx hρ_adm hf

/-- Unconditional Schauder–Klee fixed-point theorem on the non-$\Delta_2$ exponential Orlicz
sequence space $\ell_{\exp}(\mathbb{N}; W)$ (Remark 4.8 + Theorem 4.7 + Theorem 3.5). -/
theorem exists_fixedPoint_expOrlicz_seq (𝕜 : Type*) [RCLike 𝕜] (W : Type*)
    [NormedAddCommGroup W] [NormedSpace 𝕜 W] [CompleteSpace W]
    {f : (Fin 2 → ℝ) → ℝ} (hf : IsCoordMonotoneConvex f)
    (Φ : C(WithFNorm ((generatedSNormTwo 1 zero_lt_one
             (orliczSemimodular 𝕜 (Measure.count : Measure ℕ) W expOrlicz
               isOrliczFunction_expOrlicz)
             (isSConvexSemimodular_orlicz 𝕜 (Measure.count : Measure ℕ) W expOrlicz
               isOrliczFunction_expOrlicz) hf).toFNorm zero_lt_one),
           WithFNorm ((generatedSNormTwo 1 zero_lt_one
             (orliczSemimodular 𝕜 (Measure.count : Measure ℕ) W expOrlicz
               isOrliczFunction_expOrlicz)
             (isSConvexSemimodular_orlicz 𝕜 (Measure.count : Measure ℕ) W expOrlicz
               isOrliczFunction_expOrlicz) hf).toFNorm zero_lt_one)))
    (hcompact : IsCompact (closure (Set.range Φ))) :
    ∃ x, Φ x = x :=
  exists_fixedPoint_of_isAdmissible_fSpace (isAdmissibleSpace_expOrlicz_seq 𝕜 W hf) Φ hcompact

end Papers.arxiv_2112_00349

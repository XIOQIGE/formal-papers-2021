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

public import Papers.arxiv_2112_00349.Examples
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Measure.Count
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence

/-!
# Section 3 Infinite-Measure Counterexample for Examples 3.7 and 3.8

This module formalizes the Section 3 source discrepancy counterexample for Examples 3.7 and 3.8
(`main.tex:692-699`) of Maciej Ciesielski and Grzegorz Lewicki, *"Admissibility of Frechet spaces"*
(`arXiv:2112.00349v1`), under standard Lean axioms:

On the $\sigma$-finite infinite counting space $(\mathbb{N}, \mathrm{count})$, the weighted Banach
function space $E = \ell^1(\mathbb{N}, 2^{-n})$ (`weightedL1Count`) satisfies all Bennett–Sharpley
axioms `(P1)–(P5)` (including `S_F ⊆ E`, local $L^1$-embedding `weightedL1Count_bennettSharpley_P5`,
and the Fatou property `weightedL1Count_hasFatou`) and is order continuous
(`weightedL1Count_isOrderContinuousBFS`), yet $\|\chi_{\{n\}}\|_E = (1 / 2)^n \to 0$ while
$\mathrm{count}(\{n\}) = 1 \not\to 0$ (`weightedL1Count_counterexample`), so the Köthe–Bochner
space $E(\mathbb{R})$ fails condition (e) of Definition 3.2 (`weightedL1Count_not_isFAdmissible`).

## Main declarations

* `Papers.arxiv_2112_00349.dyadicWeightMeasure`, `Papers.arxiv_2112_00349.weightedL1Count`:
  weighted sequence space $\ell^1(\mathbb{N}, 2^{-n})$ over $(\mathbb{N}, \mathrm{count})$.
* `Papers.arxiv_2112_00349.instMeasurableBFSWeightedL1Count`,
  `Papers.arxiv_2112_00349.weightedL1Count_isOrderContinuousBFS`,
  `Papers.arxiv_2112_00349.weightedL1Count_bennettSharpley_P5`,
  `Papers.arxiv_2112_00349.weightedL1Count_hasFatou`: verification of all Banach function space,
  order-continuity, and Fatou axioms.
* `Papers.arxiv_2112_00349.weightedL1Count_counterexample`,
  `Papers.arxiv_2112_00349.weightedL1Count_not_isFAdmissible`: refutation of the literal
  infinite-measure claim in Examples 3.7 and 3.8.

## Source correspondence

* Section 3, Examples 3.7–3.8 (lines 693–699) -> `weightedL1Count`,
  `weightedL1Count_counterexample`, `weightedL1Count_not_isFAdmissible`.

## Formalization notes

See `README.md#formalization-notes`, Section 1.
-/

public section

open Filter Function MeasureTheory Set
open scoped Topology ENNReal NNReal

namespace Papers.arxiv_2112_00349

/-- Dyadic weight measure $\nu = \sum_{n=0}^\infty 2^{-n} \delta_n$ on $\mathbb{N}$. -/
noncomputable def dyadicWeightMeasure : Measure ℕ :=
  Measure.count.withDensity (fun n : ℕ ↦ ENNReal.ofReal ((1 / 2 : ℝ) ^ n))

private theorem dyadicWeightMeasure_singleton (n : ℕ) :
    dyadicWeightMeasure {n} = ENNReal.ofReal ((1 / 2 : ℝ) ^ n) := by
  rw [dyadicWeightMeasure, withDensity_apply _ (measurableSet_singleton n),
    Measure.restrict_singleton, lintegral_smul_measure,
    lintegral_dirac' _ (measurable_of_countable _), Measure.count_singleton, one_smul]

private theorem dyadicWeightMeasure_univ : dyadicWeightMeasure Set.univ = 2 := by
  rw [dyadicWeightMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_count]
  have h : (fun n : ℕ ↦ ENNReal.ofReal ((1 / 2 : ℝ) ^ n)) = fun n ↦ ((1 / 2 : ℝ≥0∞) ^ n) := by
    funext n
    rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_one,
      ENNReal.ofReal_ofNat]
  rw [h, ENNReal.tsum_geometric]
  norm_num

private instance : IsFiniteMeasure dyadicWeightMeasure :=
  ⟨by rw [dyadicWeightMeasure_univ]; exact ENNReal.ofNat_lt_top⟩

private theorem ae_count_iff' {P : ℕ → Prop} :
    (∀ᵐ n ∂(Measure.count : Measure ℕ), P n) ↔ ∀ n, P n := by
  rw [ae_iff]
  constructor
  · intro h0 n
    by_contra hn
    have hle : (Measure.count : Measure ℕ) {n} ≤ (Measure.count : Measure ℕ) {k | ¬ P k} :=
      measure_mono (Set.singleton_subset_iff.mpr hn)
    rw [h0, Measure.count_singleton] at hle
    exact not_lt_of_ge hle zero_lt_one
  · intro hall
    have h_emp : {k : ℕ | ¬ P k} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun k hk ↦ hk (hall k)
    rw [h_emp, measure_empty]

private theorem ae_dyadicWeightMeasure_iff {P : ℕ → Prop} :
    (∀ᵐ n ∂dyadicWeightMeasure, P n) ↔ ∀ n, P n := by
  rw [ae_iff]
  constructor
  · intro h0 n
    by_contra hn
    have hle : dyadicWeightMeasure {n} ≤ dyadicWeightMeasure {k | ¬ P k} :=
      measure_mono (Set.singleton_subset_iff.mpr hn)
    rw [h0, dyadicWeightMeasure_singleton] at hle
    exact not_lt_of_ge hle (ENNReal.ofReal_pos.mpr (by positivity))
  · intro hall
    have h_emp : {k : ℕ | ¬ P k} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun k hk ↦ hk (hall k)
    rw [h_emp, measure_empty]

private theorem count_finset_eq (s : Finset ℕ) :
    (Measure.count : Measure ℕ) (s : Set ℕ) = s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.coe_insert, Set.insert_eq,
      measure_union (Set.disjoint_singleton_left.mpr ha) (Finset.measurableSet s),
      Measure.count_singleton, ih, Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one,
      add_comm]

private theorem finite_of_count_lt_top {A : Set ℕ}
    (hμA : (Measure.count : Measure ℕ) A < ⊤) : A.Finite := by
  by_contra hinf
  obtain ⟨k, hk⟩ := exists_nat_gt ((Measure.count : Measure ℕ) A).toReal
  obtain ⟨t, htA, htcard⟩ := (Set.not_finite.mp hinf).exists_subset_card_eq (k + 1)
  have hle : ((k + 1 : ℕ) : ℝ≥0∞) ≤ (Measure.count : Measure ℕ) A := by
    calc
      ((k + 1 : ℕ) : ℝ≥0∞) = (t.card : ℝ≥0∞) := by simp [htcard]
      _ = (Measure.count : Measure ℕ) (t : Set ℕ) := (count_finset_eq t).symm
      _ ≤ (Measure.count : Measure ℕ) A := measure_mono htA
  have htr := ENNReal.toReal_mono hμA.ne hle
  rw [ENNReal.toReal_natCast] at htr
  push_cast at htr
  linarith

/-- Weighted Banach function space $E = \ell^1(\mathbb{N}, 2^{-n})$ realized as
`Lp ℝ 1 dyadicWeightMeasure` over the $\sigma$-finite counting measure space
$(\mathbb{N}, \mathrm{count})$. -/
abbrev weightedL1Count : Type := Lp ℝ 1 dyadicWeightMeasure

/-- `weightedL1Count` is a `MeasurableBanachFunctionSpace` over `(ℕ, Measure.count)`. -/
noncomputable instance instMeasurableBFSWeightedL1Count :
    MeasurableBanachFunctionSpace (Measure.count : Measure ℕ) weightedL1Count where
  toL0 :=
    { toFun := fun x ↦ AEEqFun.mk (fun n : ℕ ↦ (x : ℕ → ℝ) n)
        (measurable_of_countable _).aestronglyMeasurable
      map_add' := fun x y ↦ AEEqFun.ext <| by
        have hxy : ∀ n, ((x + y : weightedL1Count) : ℕ → ℝ) n = x n + y n :=
          ae_dyadicWeightMeasure_iff.mp (Lp.coeFn_add x y)
        filter_upwards [AEEqFun.coeFn_mk (fun n : ℕ ↦ ((x + y : weightedL1Count) : ℕ → ℝ) n) _,
          AEEqFun.coeFn_add (AEEqFun.mk (fun n : ℕ ↦ (x : ℕ → ℝ) n) _)
            (AEEqFun.mk (fun n : ℕ ↦ (y : ℕ → ℝ) n) _),
          AEEqFun.coeFn_mk (fun n : ℕ ↦ (x : ℕ → ℝ) n) _,
          AEEqFun.coeFn_mk (fun n : ℕ ↦ (y : ℕ → ℝ) n) _]
          with n h1 h2 hx hy
        rw [h1, h2, Pi.add_apply, hx, hy, hxy n]
      map_smul' := fun c x ↦ AEEqFun.ext <| by
        have hcx : ∀ n, ((c • x : weightedL1Count) : ℕ → ℝ) n = c * x n :=
          ae_dyadicWeightMeasure_iff.mp (Lp.coeFn_smul c x)
        filter_upwards [AEEqFun.coeFn_mk (fun n : ℕ ↦ ((c • x : weightedL1Count) : ℕ → ℝ) n) _,
          AEEqFun.coeFn_smul c (AEEqFun.mk (fun n : ℕ ↦ (x : ℕ → ℝ) n) _),
          AEEqFun.coeFn_mk (fun n : ℕ ↦ (x : ℕ → ℝ) n) _] with n h1 h2 hx
        rw [RingHom.id_apply, h1, h2, Pi.smul_apply, smul_eq_mul, hx, hcx n] }
  toL0_injective x y hxy := by
    refine Lp.ext (ae_dyadicWeightMeasure_iff.mpr fun n ↦ ?_)
    have h_cnt : (AEEqFun.mk (fun k : ℕ ↦ (x : ℕ → ℝ) k)
        (measurable_of_countable _).aestronglyMeasurable : ℕ →ₘ[Measure.count] ℝ) =
        AEEqFun.mk (fun k : ℕ ↦ (y : ℕ → ℝ) k)
          (measurable_of_countable _).aestronglyMeasurable := hxy
    have hae := (AEEqFun.coeFn_mk (fun k : ℕ ↦ (x : ℕ → ℝ) k)
      (measurable_of_countable _).aestronglyMeasurable).symm.trans
      (h_cnt ▸ AEEqFun.coeFn_mk (fun k : ℕ ↦ (y : ℕ → ℝ) k)
        (measurable_of_countable _).aestronglyMeasurable)
    exact (ae_count_iff'.mp hae) n
  ideal f y hdom := by
    have hdom_all : ∀ n, |f n| ≤ |(y : ℕ → ℝ) n| := by
      have hae : ∀ᵐ n ∂(Measure.count : Measure ℕ), |f n| ≤ |(y : ℕ → ℝ) n| := by
        filter_upwards [hdom, AEEqFun.coeFn_mk (fun n : ℕ ↦ (y : ℕ → ℝ) n) _] with n hn hmk
        change |f n| ≤ |(AEEqFun.mk (fun k : ℕ ↦ (y : ℕ → ℝ) k) _ : ℕ →ₘ[Measure.count] ℝ) n| at hn
        rwa [hmk] at hn
      exact ae_count_iff'.mp hae
    have hmem : MemLp (f : ℕ → ℝ) 1 dyadicWeightMeasure :=
      (Lp.memLp y).of_le (measurable_of_countable _).aestronglyMeasurable
        (Eventually.of_forall fun n ↦ by simpa [Real.norm_eq_abs] using hdom_all n)
    refine ⟨(hmem.toLp f : weightedL1Count), AEEqFun.ext ?_, ?_⟩
    · have h1 : ∀ n, ((hmem.toLp f : weightedL1Count) : ℕ → ℝ) n = f n :=
        ae_dyadicWeightMeasure_iff.mp (MemLp.coeFn_toLp hmem)
      filter_upwards [AEEqFun.coeFn_mk (fun n : ℕ ↦ ((hmem.toLp f : weightedL1Count) : ℕ → ℝ) n) _]
        with n hmk
      change (AEEqFun.mk (fun k : ℕ ↦ ((hmem.toLp f : weightedL1Count) : ℕ → ℝ) k) _ :
        ℕ →ₘ[Measure.count] ℝ) n = f n
      rw [hmk, h1 n]
    · rw [Lp.norm_def, Lp.norm_def]
      refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top y)
        (eLpNorm_mono_ae (Lp.aestronglyMeasurable _) ?_)
      exact ae_dyadicWeightMeasure_iff.mpr fun n ↦ by
        have h1 : ((hmem.toLp f : weightedL1Count) : ℕ → ℝ) n = f n :=
          (ae_dyadicWeightMeasure_iff.mp (MemLp.coeFn_toLp hmem)) n
        simpa [Real.norm_eq_abs, h1] using hdom_all n
  exists_strictly_pos := by
    have hmem : MemLp (fun _ : ℕ ↦ (1 : ℝ)) 1 dyadicWeightMeasure := memLp_const (1 : ℝ)
    let u : weightedL1Count := hmem.toLp (fun _ : ℕ ↦ (1 : ℝ))
    refine ⟨u, ?_⟩
    have h1 : ∀ n, (u : ℕ → ℝ) n = 1 :=
      ae_dyadicWeightMeasure_iff.mp (MemLp.coeFn_toLp hmem)
    filter_upwards [AEEqFun.coeFn_mk (fun n : ℕ ↦ (u : ℕ → ℝ) n) _] with n hmk
    change 0 < (AEEqFun.mk (fun k : ℕ ↦ (u : ℕ → ℝ) k) _ : ℕ →ₘ[Measure.count] ℝ) n
    rw [hmk, h1 n]
    exact zero_lt_one
  simple_le := by
    rw [simpleFiniteSupport_def, Submodule.span_le]
    rintro f ⟨A, hA, _, c, rfl⟩
    have hmem : MemLp (A.indicator fun _ : ℕ ↦ c) 1 dyadicWeightMeasure :=
      (memLp_const c).indicator hA.nullMeasurableSet
    let u : weightedL1Count := hmem.toLp (A.indicator fun _ : ℕ ↦ c)
    refine ⟨u, AEEqFun.ext ?_⟩
    have h1 : ∀ n, (u : ℕ → ℝ) n = A.indicator (fun _ ↦ c) n :=
      ae_dyadicWeightMeasure_iff.mp (MemLp.coeFn_toLp hmem)
    filter_upwards [AEEqFun.coeFn_mk (fun n : ℕ ↦ (u : ℕ → ℝ) n) _,
      aeIndicator_coeFn (Measure.count : Measure ℕ) A hA c] with n hmk hind
    change (AEEqFun.mk (fun k : ℕ ↦ (u : ℕ → ℝ) k) _ : ℕ →ₘ[Measure.count] ℝ) n =
      (aeIndicator Measure.count A hA c : ℕ → ℝ) n
    rw [hmk, h1 n, hind]

private theorem weightedL1Count_toL0_apply (x : weightedL1Count) (n : ℕ) :
    MeasurableBanachFunctionSpace.toL0 (μ := (Measure.count : Measure ℕ)) x n = (x : ℕ → ℝ) n :=
  ae_count_iff'.mp (AEEqFun.coeFn_mk (fun k : ℕ ↦ (x : ℕ → ℝ) k) _) n

/-- `weightedL1Count` is order continuous (`IsOrderContinuousBFS`). -/
theorem weightedL1Count_isOrderContinuousBFS :
    IsOrderContinuousBFS (Measure.count : Measure ℕ) weightedL1Count := by
  intro x xn hdom hlim
  have hdom_all : ∀ k n, 0 ≤ (xn k : ℕ → ℝ) n ∧ (xn k : ℕ → ℝ) n ≤ |(x : ℕ → ℝ) n| := by
    intro k n
    have h := ae_count_iff'.mp (hdom k) n
    rwa [weightedL1Count_toL0_apply, weightedL1Count_toL0_apply] at h
  have hlim_all : ∀ n, Tendsto (fun k ↦ (xn k : ℕ → ℝ) n) atTop (𝓝 0) := by
    intro n
    exact (ae_count_iff'.mp hlim n).congr fun k ↦ weightedL1Count_toL0_apply (xn k) n
  have heLp : Tendsto (fun k ↦ eLpNorm (fun n ↦ (xn k : ℕ → ℝ) n - 0) 1 dyadicWeightMeasure)
      atTop (𝓝 0) :=
    TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto (C := 1) (by norm_num : (1 : ℝ≥0∞) ≠ ⊤)
      (f := fun k n ↦ (xn k : ℕ → ℝ) n) (g := fun _ ↦ (0 : ℝ))
      (Eventually.of_forall fun k ↦ (Lp.memLp (xn k)).aestronglyMeasurable) (Lp.memLp x)
      (Eventually.of_forall fun k ↦ Eventually.of_forall fun n ↦ by
        obtain ⟨h1, h2⟩ := hdom_all k n
        change ‖(xn k : ℕ → ℝ) n - 0‖ₑ ≤ 1 * ‖(x : ℕ → ℝ) n‖ₑ
        rw [sub_zero, one_mul, Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs,
          abs_of_nonneg h1]
        exact ENNReal.ofReal_le_ofReal h2)
      (Eventually.of_forall hlim_all)
  simp_rw [Lp.norm_def]
  exact ENNReal.toReal_zero ▸
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (by simpa only [sub_zero] using heLp)

/-- `weightedL1Count` also satisfies Bennett–Sharpley axiom `(P5)`: for every finite-measure subset
`A ⊆ ℕ` (`Measure.count A < ⊤`), integration over `A` is bounded by a constant multiple of the
`weightedL1Count` norm. -/
theorem weightedL1Count_bennettSharpley_P5 {A : Set ℕ} (hμA : Measure.count A < ⊤) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : weightedL1Count,
      (∫ n in A, |MeasurableBanachFunctionSpace.toL0 (μ := Measure.count) x n|
        ∂(Measure.count : Measure ℕ)) ≤ C * ‖x‖ := by
  classical
  have hfin : A.Finite := finite_of_count_lt_top hμA
  set S : Finset ℕ := hfin.toFinset
  let N : ℕ := S.sup id
  refine ⟨(2 : ℝ) ^ N, by positivity, fun x ↦ ?_⟩
  have hint_A : IntegrableOn (fun n ↦ |(x : ℕ → ℝ) n|) A Measure.count := by
    have : IsFiniteMeasure ((Measure.count : Measure ℕ).restrict A) :=
      isFiniteMeasure_restrict.mpr hμA.ne
    obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ n ∈ A, |(x : ℕ → ℝ) n| ≤ M :=
      ⟨∑ n ∈ S, |(x : ℕ → ℝ) n|, fun n hn ↦
        Finset.single_le_sum (f := fun k ↦ |(x : ℕ → ℝ) k|)
          (fun _ _ ↦ abs_nonneg _) (hfin.mem_toFinset.mpr hn)⟩
    exact ⟨(measurable_of_countable _).aestronglyMeasurable,
      HasFiniteIntegral.of_bounded (C := M) ((ae_restrict_iff' hfin.measurableSet).mpr
        (Eventually.of_forall fun n hn ↦ by simpa [Real.norm_eq_abs] using hM n hn))⟩
  have heq_int : (∫ n in A, |MeasurableBanachFunctionSpace.toL0 (μ := Measure.count) x n|
      ∂(Measure.count : Measure ℕ)) = ∑ n ∈ S, |(x : ℕ → ℝ) n| := by
    have hcongr : (∫ n in A, |MeasurableBanachFunctionSpace.toL0 (μ := Measure.count) x n|
        ∂(Measure.count : Measure ℕ)) = ∫ n in A, |(x : ℕ → ℝ) n| ∂(Measure.count : Measure ℕ) :=
      integral_congr_ae (Eventually.of_forall fun n ↦ by
        dsimp only; rw [weightedL1Count_toL0_apply x n])
    have hA_eq : A = (S : Set ℕ) := hfin.coe_toFinset.symm
    rw [hcongr, hA_eq, integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun _ ↦ abs_nonneg _) (measurable_of_countable _).aestronglyMeasurable,
      ← lintegral_indicator S.measurableSet, lintegral_count,
      tsum_eq_sum (s := S) (fun n hn ↦ by simp [hn])]
    have hsum_eq : (∑ b ∈ S, (↑S : Set ℕ).indicator (fun a ↦ ENNReal.ofReal |(x : ℕ → ℝ) a|) b) =
        ∑ b ∈ S, ENNReal.ofReal |(x : ℕ → ℝ) b| :=
      Finset.sum_congr rfl fun b hb ↦ Set.indicator_of_mem (Finset.mem_coe.2 hb) _
    rw [hsum_eq, ENNReal.toReal_sum (fun _ _ ↦ ENNReal.ofReal_ne_top)]
    exact Finset.sum_congr rfl fun n _ ↦ ENNReal.toReal_ofReal (abs_nonneg _)
  rw [heq_int, L1.norm_eq_integral_norm]
  have hlint_eq : (∫ n, ‖(x : ℕ → ℝ) n‖ ∂dyadicWeightMeasure) =
      (∫⁻ n, ENNReal.ofReal ((1 / 2 : ℝ) ^ n * |(x : ℕ → ℝ) n|) ∂Measure.count).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (Lp.aestronglyMeasurable x).norm]
    dsimp only [dyadicWeightMeasure]
    rw [lintegral_withDensity_eq_lintegral_mul _
      (measurable_of_countable _) (measurable_of_countable _)]
    congr 1
    refine lintegral_congr fun n ↦ ?_
    rw [Pi.mul_apply, Real.norm_eq_abs, ← ENNReal.ofReal_mul (by positivity)]
  rw [hlint_eq, lintegral_count]
  have htsum_ne_top :
      (∑' n : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ n * |(x : ℕ → ℝ) n|)) ≠ ⊤ := by
    have heq := Lp.eLpNorm_lt_top x
    rw [eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable x)] at heq
    dsimp only [dyadicWeightMeasure] at heq
    rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_of_countable _)
      (measurable_of_countable _), lintegral_count] at heq
    refine (lt_of_eq_of_lt ?_ heq).ne
    refine tsum_congr fun n ↦ ?_
    rw [Pi.mul_apply, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (by positivity)]; rfl
  have hfin_le : (∑ n ∈ S, ENNReal.ofReal ((1 / 2 : ℝ) ^ n * |(x : ℕ → ℝ) n|)) ≤
      ∑' n : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ n * |(x : ℕ → ℝ) n|) :=
    sum_le_tsum S
  have hreal_le := ENNReal.toReal_mono htsum_ne_top hfin_le
  rw [ENNReal.toReal_sum (fun _ _ ↦ ENNReal.ofReal_ne_top)] at hreal_le
  simp_rw [fun n ↦ ENNReal.toReal_ofReal (mul_nonneg (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n)
    (abs_nonneg ((x : ℕ → ℝ) n)))] at hreal_le
  calc
    (∑ n ∈ S, |(x : ℕ → ℝ) n|) ≤
        (2 : ℝ) ^ N * ∑ n ∈ S, (1 / 2 : ℝ) ^ n * |(x : ℕ → ℝ) n| := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun n hn ↦ ?_
      have hnN : n ≤ N := Finset.le_sup (f := id) hn
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ N * (1 / 2 : ℝ) ^ n := by
        calc
          (1 : ℝ) = (2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n := by
            rw [← mul_pow]; norm_num
          _ ≤ (2 : ℝ) ^ N * (1 / 2 : ℝ) ^ n := by
            gcongr; norm_num
      nlinarith [abs_nonneg ((x : ℕ → ℝ) n)]
    _ ≤ (2 : ℝ) ^ N *
        (∑' n : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ n * |(x : ℕ → ℝ) n|)).toReal :=
      mul_le_mul_of_nonneg_left hreal_le (by positivity)

/-- `weightedL1Count` satisfies the Fatou property over `(ℕ, Measure.count)`. -/
theorem weightedL1Count_hasFatou (xn : ℕ → weightedL1Count)
    (f : ℕ →ₘ[Measure.count] ℝ)
    (hnn : ∀ k, ∀ᵐ n ∂(Measure.count : Measure ℕ),
      0 ≤ MeasurableBanachFunctionSpace.toL0 (μ := Measure.count) (xn k) n)
    (hmono : ∀ k, ∀ᵐ n ∂(Measure.count : Measure ℕ),
      MeasurableBanachFunctionSpace.toL0 (μ := Measure.count) (xn k) n ≤
        MeasurableBanachFunctionSpace.toL0 (μ := Measure.count) (xn (k + 1)) n)
    (hbdd : BddAbove (Set.range fun k ↦ ‖xn k‖))
    (hlim : ∀ᵐ n ∂(Measure.count : Measure ℕ),
      Tendsto (fun k ↦ MeasurableBanachFunctionSpace.toL0 (μ := Measure.count) (xn k) n)
        atTop (𝓝 (f n))) :
    ∃ x : weightedL1Count,
      MeasurableBanachFunctionSpace.toL0 (μ := Measure.count) x = f ∧
        Tendsto (fun k ↦ ‖xn k‖) atTop (𝓝 ‖x‖) := by
  obtain ⟨M, hM⟩ := hbdd
  let M' : ℝ := max M 0
  have hnorm_le (k : ℕ) : ‖xn k‖ ≤ M' := (hM ⟨k, rfl⟩).trans (le_max_left _ _)
  have hnn_all (k n : ℕ) : 0 ≤ (xn k : ℕ → ℝ) n :=
    weightedL1Count_toL0_apply (xn k) n ▸ ae_count_iff'.mp (hnn k) n
  have hmono_all (k n : ℕ) : (xn k : ℕ → ℝ) n ≤ (xn (k + 1) : ℕ → ℝ) n := by
    have h := ae_count_iff'.mp (hmono k) n
    rwa [weightedL1Count_toL0_apply, weightedL1Count_toL0_apply] at h
  have hlim_all (n : ℕ) : Tendsto (fun k ↦ (xn k : ℕ → ℝ) n) atTop (𝓝 (f n)) :=
    (ae_count_iff'.mp hlim n).congr fun k ↦ weightedL1Count_toL0_apply (xn k) n
  have hf_nn (n : ℕ) : 0 ≤ f n := ge_of_tendsto' (hlim_all n) fun k ↦ hnn_all k n
  have hlint_k (k : ℕ) :
      ∫⁻ n, ENNReal.ofReal ((xn k : ℕ → ℝ) n) ∂dyadicWeightMeasure = ENNReal.ofReal ‖xn k‖ := by
    have heq := eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable (xn k))
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top (xn k)), heq]
    exact lintegral_congr fun n ↦ by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hnn_all k n)]
  have hlint_f : ∫⁻ n, ENNReal.ofReal (f n) ∂dyadicWeightMeasure =
      ⨆ k, ENNReal.ofReal ‖xn k‖ := by
    have hsup : (fun n ↦ ENNReal.ofReal (f n)) =
        fun n ↦ ⨆ k, ENNReal.ofReal ((xn k : ℕ → ℝ) n) := by
      ext n
      exact tendsto_nhds_unique ((ENNReal.continuous_ofReal.tendsto (f n)).comp (hlim_all n))
        (tendsto_atTop_ciSup (fun i j hij ↦ ENNReal.ofReal_le_ofReal
          (monotone_nat_of_le_succ (fun k ↦ hmono_all k n) hij)) ⟨⊤, fun _ _ ↦ le_top⟩)
    rw [hsup, lintegral_iSup (fun _ ↦ measurable_of_countable _)
      (fun i j hij n ↦ ENNReal.ofReal_le_ofReal
        (monotone_nat_of_le_succ (fun k ↦ hmono_all k n) hij))]
    exact iSup_congr hlint_k
  have hf_meas : AEStronglyMeasurable (f : ℕ → ℝ) dyadicWeightMeasure :=
    (measurable_of_countable (f : ℕ → ℝ)).aestronglyMeasurable
  have hf_mem : MemLp (f : ℕ → ℝ) 1 dyadicWeightMeasure := by
    rw [MemLp, eLpNorm_one_eq_lintegral_eNorm hf_meas,
      show (∫⁻ n, ‖f n‖ₑ ∂dyadicWeightMeasure) =
        ∫⁻ n, ENNReal.ofReal (f n) ∂dyadicWeightMeasure from
      lintegral_congr fun n ↦ by rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hf_nn n)],
      hlint_f]
    exact (iSup_le fun k ↦ ENNReal.ofReal_le_ofReal (hnorm_le k)).trans_lt ENNReal.ofReal_lt_top
  let x : weightedL1Count := hf_mem.toLp (f : ℕ → ℝ)
  have hx_fn : ∀ n, (x : ℕ → ℝ) n = f n :=
    ae_dyadicWeightMeasure_iff.mp (MemLp.coeFn_toLp hf_mem)
  refine ⟨x, AEEqFun.ext ?_, ?_⟩
  · filter_upwards [AEEqFun.coeFn_mk (fun n : ℕ ↦ (x : ℕ → ℝ) n) _] with n hmk
    change (AEEqFun.mk (fun k : ℕ ↦ (x : ℕ → ℝ) k) _ : ℕ →ₘ[Measure.count] ℝ) n = f n
    rw [hmk, hx_fn n]
  · have hnorm_mono : Monotone (fun k ↦ ‖xn k‖) := fun i j hij ↦
      MeasurableBanachFunctionSpace.norm_le_of_abs_le_ae (μ := Measure.count) (ae_count_iff'.mpr
        fun n ↦ by
          rw [weightedL1Count_toL0_apply, weightedL1Count_toL0_apply,
            abs_of_nonneg (hnn_all i n), abs_of_nonneg (hnn_all j n)]
          exact monotone_nat_of_le_succ (fun k ↦ hmono_all k n) hij)
    let L : ℝ := ⨆ k, ‖xn k‖
    have hL : Tendsto (fun k ↦ ‖xn k‖) atTop (𝓝 L) :=
      tendsto_atTop_ciSup hnorm_mono ⟨M', by rintro _ ⟨k, rfl⟩; exact hnorm_le k⟩
    have hL_nn : 0 ≤ L := ge_of_tendsto' hL fun k ↦ norm_nonneg _
    have hx_lint : ENNReal.ofReal ‖x‖ = ⨆ k, ENNReal.ofReal ‖xn k‖ := by
      rw [← hlint_f, Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top x),
        eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable x)]
      exact lintegral_congr fun n ↦ by
        rw [hx_fn n, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hf_nn n)]
    have hEq : ENNReal.ofReal ‖x‖ = ENNReal.ofReal L :=
      hx_lint.trans (tendsto_nhds_unique
        (tendsto_atTop_ciSup (fun i j hij ↦ ENNReal.ofReal_le_ofReal (hnorm_mono hij))
          ⟨⊤, fun _ _ ↦ le_top⟩)
        ((ENNReal.continuous_ofReal.tendsto L).comp hL))
    have hxL : ‖x‖ = L := by
      have h1 := congrArg ENNReal.toReal hEq
      rwa [ENNReal.toReal_ofReal (norm_nonneg x), ENNReal.toReal_ofReal hL_nn] at h1
    exact hxL ▸ hL

/-- Counterexample witnessing the Section 3 discrepancy in Examples 3.7 and 3.8: on
$(\mathbb{N}, \mathrm{count})$, the order-continuous Banach function space `weightedL1Count`
satisfies $\|\chi_{\{n\}}\| = (1 / 2)^n \to 0$ while $\mathrm{count}(\{n\}) = 1 \not\to 0$. -/
theorem weightedL1Count_counterexample :
    (∀ n : ℕ, MeasurableSet ({n} : Set ℕ) ∧ (Measure.count : Measure ℕ) {n} = 1) ∧
    (∀ n : ℕ, ‖MeasurableBanachFunctionSpace.indicator (Measure.count : Measure ℕ) weightedL1Count
      {n} (measurableSet_singleton n) (by simp)‖ = (1 / 2 : ℝ) ^ n) ∧
    Tendsto (fun n : ℕ ↦ ‖MeasurableBanachFunctionSpace.indicator (Measure.count : Measure ℕ)
      weightedL1Count {n} (measurableSet_singleton n) (by simp)‖) atTop (𝓝 0) ∧
    ¬ Tendsto (fun n : ℕ ↦ (Measure.count : Measure ℕ) {n}) atTop (𝓝 0) := by
  have hind_norm : ∀ n : ℕ,
      ‖MeasurableBanachFunctionSpace.indicator (Measure.count : Measure ℕ) weightedL1Count
        {n} (measurableSet_singleton n) (by simp)‖ = (1 / 2 : ℝ) ^ n := by
    intro n
    have hfin : dyadicWeightMeasure {n} ≠ ⊤ := by
      rw [dyadicWeightMeasure_singleton]; exact ENNReal.ofReal_ne_top
    have heq : MeasurableBanachFunctionSpace.indicator (Measure.count : Measure ℕ) weightedL1Count
        {n} (measurableSet_singleton n) (by simp) =
        (indicatorConstLp 1 (measurableSet_singleton n) hfin (1 : ℝ) : weightedL1Count) := by
      apply MeasurableBanachFunctionSpace.toL0_injective (μ := (Measure.count : Measure ℕ))
      rw [MeasurableBanachFunctionSpace.toL0_indicator]
      apply AEEqFun.ext
      have h1 : ∀ k, ((indicatorConstLp 1 (measurableSet_singleton n) hfin (1 : ℝ) :
          weightedL1Count) : ℕ → ℝ) k = ({n} : Set ℕ).indicator (fun _ ↦ (1 : ℝ)) k :=
        ae_dyadicWeightMeasure_iff.mp
          (indicatorConstLp_coeFn (p := 1) (hs := measurableSet_singleton n) (hμs := hfin)
            (c := (1 : ℝ)))
      filter_upwards [aeIndicator_coeFn (Measure.count : Measure ℕ) {n}
          (measurableSet_singleton n) (1 : ℝ),
        AEEqFun.coeFn_mk (fun k : ℕ ↦ ((indicatorConstLp 1 (measurableSet_singleton n) hfin
          (1 : ℝ) : weightedL1Count) : ℕ → ℝ) k) _] with k hind hmk
      change (aeIndicator Measure.count {n} (measurableSet_singleton n) (1 : ℝ) : ℕ → ℝ) k =
        (AEEqFun.mk (fun j : ℕ ↦ ((indicatorConstLp 1 (measurableSet_singleton n) hfin
          (1 : ℝ) : weightedL1Count) : ℕ → ℝ) j) _ : ℕ →ₘ[Measure.count] ℝ) k
      rw [hind, hmk, h1 k]
    rw [heq, norm_indicatorConstLp (by norm_num : (1 : ℝ≥0∞) ≠ 0) (by norm_num : (1 : ℝ≥0∞) ≠ ⊤),
      norm_one, one_mul, ENNReal.toReal_one, div_one, Real.rpow_one, Measure.real,
      dyadicWeightMeasure_singleton, ENNReal.toReal_ofReal (by positivity)]
  refine ⟨fun n ↦ ⟨measurableSet_singleton n, Measure.count_singleton n⟩, hind_norm, ?_, ?_⟩
  · simp_rw [hind_norm]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
  · simp_rw [Measure.count_singleton]
    exact fun h0 ↦ one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h0)

/-- Corollary of `weightedL1Count_counterexample`: the order-continuous Köthe–Bochner space
`weightedL1Count(ℝ)` over `(ℕ, Measure.count)` does **not** satisfy `IsFAdmissible`
(refuting the literal infinite-measure statement of Examples 3.7 and 3.8). -/
theorem weightedL1Count_not_isFAdmissible :
    ¬ IsFAdmissible ℝ (Measure.count : Measure ℕ) ℝ
      (kotheBochnerSubmodule (Measure.count : Measure ℕ) weightedL1Count ℝ ℝ)
      (kotheBochnerFNorm (Measure.count : Measure ℕ) weightedL1Count ℝ ℝ) := by
  intro hadm
  obtain ⟨_, hind_norm, htend_norm, hnot_meas⟩ := weightedL1Count_counterexample
  have hiff := hadm.tendsto_indicator_iff_measure (fun n : ℕ ↦ ({n} : Set ℕ))
    (fun n ↦ measurableSet_singleton n) (fun n ↦ by simp) (w := (1 : ℝ)) one_ne_zero
  apply hnot_meas
  refine hiff.mp ?_
  refine htend_norm.congr fun n ↦ ?_
  have heq : MeasurableBanachFunctionSpace.indicator (Measure.count : Measure ℕ) weightedL1Count
      {n} (measurableSet_singleton n) (by simp) =
    MeasurableBanachFunctionSpace.ofMemRange (μ := (Measure.count : Measure ℕ))
      (E := weightedL1Count)
      ((mem_kotheBochnerSubmodule_iff (Measure.count : Measure ℕ) weightedL1Count ℝ ℝ _).mp
        (hadm.simple_le (aeIndicator_mem_simpleFiniteSupport ℝ
          (Measure.count : Measure ℕ) ℝ (measurableSet_singleton n) (by simp) (1 : ℝ)))) := by
    apply MeasurableBanachFunctionSpace.toL0_injective (μ := (Measure.count : Measure ℕ))
    rw [MeasurableBanachFunctionSpace.toL0_indicator, MeasurableBanachFunctionSpace.toL0_ofMemRange]
    apply AEEqFun.ext
    filter_upwards [aeIndicator_coeFn (Measure.count : Measure ℕ) {n}
        (measurableSet_singleton n) (1 : ℝ),
      AEEqFun.coeFn_mk (fun k ↦ ‖(aeIndicator (Measure.count : Measure ℕ) {n}
        (measurableSet_singleton n) (1 : ℝ) : ℕ → ℝ) k‖) _,
      aeIndicator_norm_ae (Measure.count : Measure ℕ) {n} (measurableSet_singleton n) (1 : ℝ)]
      with k h1 h2 h3
    change (aeIndicator Measure.count {n} (measurableSet_singleton n) (1 : ℝ) : ℕ → ℝ) k =
      (AEEqFun.mk (fun k ↦ ‖(aeIndicator Measure.count {n}
        (measurableSet_singleton n) (1 : ℝ) : ℕ → ℝ) k‖) _ : ℕ →ₘ[Measure.count] ℝ) k
    rw [h1, h2, h3]
    by_cases hk : k = n <;> simp [hk]
  rw [kotheBochnerFNorm_apply]
  exact congrArg norm heq

end Papers.arxiv_2112_00349

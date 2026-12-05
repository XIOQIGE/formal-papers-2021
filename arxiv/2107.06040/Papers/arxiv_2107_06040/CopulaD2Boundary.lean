module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingya Long, Zhengbang Li, Wei Zhang,
   Qizhai Li, "The Cauchy Combination Test under Arbitrary Dependence Structures",
   arXiv:2107.06040 (v4), https://arxiv.org/abs/2107.06040. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Probability.Copula.Measure
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2107_06040.CopulaBoundary

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Probability.CDF

/-!
# Condition (D2) Boundary and General-Weight Counterexamples (Product, FGM, Survival, AMH)

Formal counterexamples demonstrating sharpness of the exponent ranges and parameter boundaries
established in `CopulaConditions.lean` and `CopulaBoundary.lean` for Condition (D2) and Theorem 4
(`TSA-MAIN-With-Details-With_supp.tex:250–279`) across the Product, FGM, Survival
(Gumbel–Barnett), and Ali–Mikhail–Haq (AMH) copula families (Cuadras–Augé and Normal thresholds
appear in `CopulaD2ThresholdBoundary.lean`):

1. **Equal-weight upper endpoint (`γ = 1`)**: Condition (D2) fails at `γ = 1` with
   `m(t) = max 2 ⌊t^{1/2}⌋₊` and equal weights `ω_i = 1 / m(t)` universally for `Product`,
   `FGM` (`θ ∈ [0, 1]`), `AMH` (`θ ∈ [0, 1]`), and mixed-pair `Survival` (`θ ∈ [0, 1]`), and is
   constructively inhabited via `pairWithInfinitePiMeasure` for **all** valid parameters
   (`FGM` `θ ∈ [-1, 1]`, `AMH` `θ ∈ [-1, 1]`, `Survival` `θ ∈ [0, 1]`). (Since `ω_i m = 1`, `γ = 1`
   likewise fails under v4's `m = o(t^{1/2})` rate.)
2. **General-weight sharp threshold (`γ = 1 / 2`)**: under non-vanishing coordinate weights
   `ω_t = ![1/2, 1/2, 0, ...]`, Condition (D2) fails at `γ = 1 / 2` with `m(t) = max 2
   ⌊t^{1/4}⌋₊ = Θ(t^{1/4})`
   for `Product`, `FGM`, `AMH`, and `Survival`. Note that under v4's `m = o(t^{γ/2})` rate, (D2)
   holds at `γ = 1 / 2` and fails for `γ > 1 / 2`.
3. **Comonotonic AMH boundary (`θ = 1`) across `0 < γ ≤ 1`**: Condition (D2) fails for every
   `γ ∈ (0, 1]` under equal weights.

## Main declarations

- `Papers.arxiv_2107_06040.productCopula_not_satisfiesCondD2_at_one`
- `Papers.arxiv_2107_06040.productCopula_uniformWeights_at_one_counterexample`
- `Papers.arxiv_2107_06040.productCopula_generalWeights_not_satisfiesCondD2_half`
- `Papers.arxiv_2107_06040.productCopula_generalWeights_half_counterexample`
- `Papers.arxiv_2107_06040.fgmCopula_not_satisfiesCondD2_at_one`
- `Papers.arxiv_2107_06040.fgmCopula_uniformWeights_at_one_counterexample`
- `Papers.arxiv_2107_06040.fgmCopula_generalWeights_not_satisfiesCondD2_half`
- `Papers.arxiv_2107_06040.fgmCopula_generalWeights_half_counterexample`
- `Papers.arxiv_2107_06040.survivalGBCopula_not_satisfiesCondD2_at_one`
- `Papers.arxiv_2107_06040.survivalGBCopula_uniformWeights_at_one_counterexample`
- `Papers.arxiv_2107_06040.survivalGBCopula_generalWeights_not_satisfiesCondD2_half`
- `Papers.arxiv_2107_06040.survivalGBCopula_generalWeights_half_counterexample`
- `Papers.arxiv_2107_06040.amhCopula_not_satisfiesCondD2_at_one`
- `Papers.arxiv_2107_06040.amhCopula_uniformWeights_at_one_counterexample`
- `Papers.arxiv_2107_06040.amhCopula_generalWeights_not_satisfiesCondD2_half`
- `Papers.arxiv_2107_06040.amhCopula_one_not_satisfiesCondD2`
- `Papers.arxiv_2107_06040.amhCopula_generalWeights_half_counterexample`

## Source correspondence

- `TSA-MAIN-With-Details-With_supp.tex` (`arXiv:2107.06040v4`), Section 2.2 (lines 250–279) and
  Supplementary Materials.

## Formalization notes

- Refutes the unrestricted claim (`TSA-MAIN-With-Details-With_supp.tex:277–279`) that Condition
  (D2) holds for all `0 < γ ≤ 1`, arbitrary `IsCctWeights` weights, and boundary `θ = 1`.
-/

public section

noncomputable section

namespace Papers.arxiv_2107_06040

open Filter MeasureTheory ProbabilityTheory Real Set Asymptotics TauCeti.Probability
open scoped ENNReal NNReal Topology

/-! ### 1. General (D2) Lower-Bound Drivers and Dimension Growth Helpers -/

private lemma sSup_condD2_lower_of_quadrant {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ} (hm2 : 2 ≤ m)
    {ω : Fin m → ℝ} {p : Fin m → Ω → ℝ} {C : Fin m → Fin m → Copula}
    (hC : HasPairwiseCopulas P p C) {t δ : ℝ} :
    let i : Fin m := ⟨0, by omega⟩
    let j : Fin m := ⟨1, by omega⟩
    let a : ℝ := (ω i / π) * ((m : ℝ) / t)
    let a' : ℝ := (ω i / π) * ((m : ℝ) / ((1 + δ) * t))
    let b : ℝ := (ω j / π) * ((m : ℝ) / (δ * t))
    let b' : ℝ := min b 1
    ∀ (ha : a ∈ Icc (0 : ℝ) 1) (ha' : a' ∈ Icc (0 : ℝ) 1) (hb' : b' ∈ Icc (0 : ℝ) 1),
      C i j ⟨a, ha⟩ ⟨b', hb'⟩ ≤
        sSup (Set.range fun q : {q : Fin m × Fin m // q.1 ≠ q.2} ↦
          P.real {x | 0 < p q.1.1 x ∧ p q.1.1 x < (ω q.1.1 / π) * ((m : ℝ) / t) ∧
            0 < p q.1.2 x ∧ p q.1.2 x < (ω q.1.2 / π) * ((m : ℝ) / (δ * t))}) ∧
      a' - C i j ⟨a', ha'⟩ ⟨1 - b', ⟨sub_nonneg.mpr hb'.2, sub_le_self 1 hb'.1⟩⟩ ≤
        sSup (Set.range fun q : {q : Fin m × Fin m // q.1 ≠ q.2} ↦
          P.real {x | 0 < p q.1.1 x ∧
            p q.1.1 x < (ω q.1.1 / π) * ((m : ℝ) / ((1 + δ) * t)) ∧
            1 - (ω q.1.2 / π) * ((m : ℝ) / (δ * t)) < p q.1.2 x ∧ p q.1.2 x < 1}) := by
  intro i j a a' b b' ha ha' hb'
  have hij : i ≠ j := by simp [i, j, Fin.ext_iff]
  have hbdd : ∀ (f : {q : Fin m × Fin m // q.1 ≠ q.2} → Set Ω),
      BddAbove (Set.range fun q ↦ P.real (f q)) := fun _ ↦
    ⟨1, by rintro _ ⟨_, rfl⟩; exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ⟩
  have hb'_le : b' ≤ b := min_le_left _ _
  refine ⟨?_, ?_⟩
  · have hsub : {x | 0 < p i x ∧ p i x < a ∧ 0 < p j x ∧ p j x < b'} ⊆
        {x | 0 < p i x ∧ p i x < (ω i / π) * ((m : ℝ) / t) ∧
          0 < p j x ∧ p j x < (ω j / π) * ((m : ℝ) / (δ * t))} :=
      fun _ ⟨hx1, hx2, hx3, hx4⟩ ↦ ⟨hx1, hx2, hx3, hx4.trans_le hb'_le⟩
    rw [← hC.measureReal_Ioo_copula hij ha hb']
    exact (measureReal_mono hsub (measure_ne_top P _)).trans
      (le_csSup (hbdd _) ⟨⟨(i, j), hij⟩, rfl⟩)
  · have hsub : {x | 0 < p i x ∧ p i x < a' ∧ 1 - b' < p j x ∧ p j x < 1} ⊆
        {x | 0 < p i x ∧ p i x < (ω i / π) * ((m : ℝ) / ((1 + δ) * t)) ∧
          1 - (ω j / π) * ((m : ℝ) / (δ * t)) < p j x ∧ p j x < 1} :=
      fun x ⟨hx1, hx2, hx3, hx4⟩ ↦ ⟨hx1, hx2, (by linarith : 1 - b < p j x), hx4⟩
    rw [← hC.measureReal_Ioo_one_sub_copula hij ha' hb']
    exact (measureReal_mono hsub (measure_ne_top P _)).trans
      (le_csSup (hbdd _) ⟨⟨(i, j), hij⟩, rfl⟩)

/-- **General Condition (D2) refutation driver**: if for every admissible `δ_t` sequence, one of
the `(0, 1)`-quadrant copula values eventually exceeds `c * t^{-(1 + γ)}` (`c > 0`), then
`SatisfiesCondD2 P γ m ω p` fails. -/
theorem condD2_refute_from_quadrant_event {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {γ : ℝ} {m : ℝ → ℕ}
    {ω : ∀ t, Fin (m t) → ℝ} {p : ∀ t, Fin (m t) → Ω → ℝ}
    {C : ∀ t, Fin (m t) → Fin (m t) → Copula}
    (hm2 : ∀ᶠ t in atTop, 2 ≤ m t)
    (hC : ∀ᶠ t in atTop, HasPairwiseCopulas P (p t) (C t))
    (hω : ∀ᶠ t in atTop, IsCctWeights (ω t))
    (hm_t : Tendsto (fun t : ℝ ↦ (m t : ℝ) / t) atTop (𝓝 0))
    {c : ℝ} (hc : 0 < c)
    (h_contra : ∀ (δ : ℝ → ℝ),
      (∀ᶠ t in atTop, 0 < δ t) → Tendsto δ atTop (𝓝 0) →
      Tendsto (fun t ↦ δ t * t) atTop atTop →
      ∀ᶠ t in atTop, 0 < t → 0 < δ t → δ t ≤ 1 →
        ∀ (hm : 2 ≤ m t)
          (ha : ((ω t ⟨0, by omega⟩ / π) * ((m t : ℝ) / t)) ∈ Icc (0 : ℝ) 1)
          (ha' : ((ω t ⟨0, by omega⟩ / π) * ((m t : ℝ) / ((1 + δ t) * t))) ∈ Icc (0 : ℝ) 1)
          (hb' : min ((ω t ⟨1, by omega⟩ / π) * ((m t : ℝ) / (δ t * t))) 1 ∈ Icc (0 : ℝ) 1),
          let i : Fin (m t) := ⟨0, by omega⟩
          let j : Fin (m t) := ⟨1, by omega⟩
          let a : ℝ := (ω t i / π) * ((m t : ℝ) / t)
          let a' : ℝ := (ω t i / π) * ((m t : ℝ) / ((1 + δ t) * t))
          let b' : ℝ := min ((ω t j / π) * ((m t : ℝ) / (δ t * t))) 1
          c * (1 / t ^ (1 + γ)) < C t i j ⟨a, ha⟩ ⟨b', hb'⟩ ∨
            c * (1 / t ^ (1 + γ)) <
              a' - C t i j ⟨a', ha'⟩ ⟨1 - b', ⟨sub_nonneg.mpr hb'.2, sub_le_self 1 hb'.1⟩⟩) :
    ¬ SatisfiesCondD2 P γ m ω p := by
  intro hD2
  rw [satisfiesCondD2_def] at hD2
  obtain ⟨δ, hδ_pos, hδ_zero, hδt, h1_o, h2_o⟩ := hD2
  have ho1 := Asymptotics.isLittleO_iff.mp h1_o hc
  have ho2 := Asymptotics.isLittleO_iff.mp h2_o hc
  have hpi1 : (1 : ℝ) ≤ π := by linarith [Real.pi_gt_three]
  have hm_div_le : ∀ᶠ t in atTop, (m t : ℝ) / t ≤ 1 := hm_t.eventually (Iic_mem_nhds zero_lt_one)
  have hev : ∀ᶠ t : ℝ in atTop, False := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), hm2, hC, hω, hm_div_le,
      hδ_pos, hδ_zero.eventually (Iic_mem_nhds zero_lt_one),
      h_contra δ hδ_pos hδ_zero hδt, ho1, ho2] with
      t ht hmt hCt hωt hmt_le hδ hδ1 hcl hbd1 hbd2
    have hlaw0 : HasLaw (p t ⟨0, by omega⟩) unitUniformMeasure P :=
      ((hasPairwiseCopulas_iff _ _ _).mp hCt).1 ⟨0, by omega⟩
    have : IsProbabilityMeasure P := hlaw0.isProbabilityMeasure
    let i : Fin (m t) := ⟨0, by omega⟩
    let j : Fin (m t) := ⟨1, by omega⟩
    have hwi : ω t i / π ≤ 1 := div_le_one_of_le₀ ((hωt.le_one i).trans hpi1) pi_pos.le
    have hwi0 : 0 ≤ ω t i := hωt.1 i
    have hwj0 : 0 ≤ ω t j := hωt.1 j
    have ha : (ω t i / π) * ((m t : ℝ) / t) ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, (mul_le_mul hwi hmt_le (by positivity) zero_le_one).trans_eq (one_mul 1)⟩
    have ha' : (ω t i / π) * ((m t : ℝ) / ((1 + δ t) * t)) ∈ Icc (0 : ℝ) 1 := by
      have hm_1δ : (m t : ℝ) / ((1 + δ t) * t) ≤ (m t : ℝ) / t :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) ht (by nlinarith)
      exact ⟨by positivity,
        (mul_le_mul hwi (hm_1δ.trans hmt_le) (by positivity) zero_le_one).trans_eq (one_mul 1)⟩
    have hb' : min ((ω t j / π) * ((m t : ℝ) / (δ t * t))) 1 ∈ Icc (0 : ℝ) 1 :=
      ⟨le_min (by positivity) zero_le_one, min_le_right _ _⟩
    obtain ⟨hsup1, hsup2⟩ := sSup_condD2_lower_of_quadrant hmt hCt ha ha' hb'
    have hnn1 : 0 ≤ sSup (Set.range fun q : {q : Fin (m t) × Fin (m t) // q.1 ≠ q.2} ↦
        P.real {x | 0 < p t q.1.1 x ∧ p t q.1.1 x < (ω t q.1.1 / π) * ((m t : ℝ) / t) ∧
          0 < p t q.1.2 x ∧ p t q.1.2 x < (ω t q.1.2 / π) * ((m t : ℝ) / (δ t * t))}) :=
      ((C t i j).nonneg _ _).trans hsup1
    have hnn2 : 0 ≤ sSup (Set.range fun q : {q : Fin (m t) × Fin (m t) // q.1 ≠ q.2} ↦
        P.real {x | 0 < p t q.1.1 x ∧
          p t q.1.1 x < (ω t q.1.1 / π) * ((m t : ℝ) / ((1 + δ t) * t)) ∧
          1 - (ω t q.1.2 / π) * ((m t : ℝ) / (δ t * t)) < p t q.1.2 x ∧ p t q.1.2 x < 1}) :=
      (sub_nonneg.mpr ((C t i j).le_left ⟨_, ha'⟩ _)).trans hsup2
    rw [Real.norm_of_nonneg hnn1, Real.norm_of_nonneg (by positivity)] at hbd1
    rw [Real.norm_of_nonneg hnn2, Real.norm_of_nonneg (by positivity)] at hbd2
    rcases hcl ht hδ hδ1 hmt ha ha' hb' with h1 | h2
    · linarith
    · linarith
  exact hev.exists.choose_spec

/-- Dimension sequence `max 2 ⌊t ^ (γ / 2)⌋₊` is `O(t ^ (γ / 2))` for `γ > 0`. -/
lemma max_two_floor_rpow_isBigO {γ : ℝ} (hγ : 0 < γ) :
    (fun t : ℝ ↦ ((max 2 ⌊t ^ (γ / 2)⌋₊ : ℕ) : ℝ)) =O[atTop] (fun t : ℝ ↦ t ^ (γ / 2)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨1, ?_⟩
  filter_upwards [(tendsto_rpow_atTop (half_pos hγ)).eventually (eventually_ge_atTop (2 : ℝ))] with
    t ht2
  have ht_pos : 0 ≤ t ^ (γ / 2) := (by norm_num : (0 : ℝ) ≤ 2).trans ht2
  have hfl : 2 ≤ ⌊t ^ (γ / 2)⌋₊ := Nat.le_floor ht2
  rw [max_eq_right hfl, one_mul, Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg ht_pos]
  exact Nat.floor_le ht_pos

/-- Dimension ratio `(max 2 ⌊t ^ (γ / 2)⌋₊ : ℝ) / t` tends to `0` for `0 < γ ≤ 1`. -/
lemma tendsto_max_two_floor_div_t {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    Tendsto (fun t : ℝ ↦ ((max 2 ⌊t ^ (γ / 2)⌋₊ : ℕ) : ℝ) / t) atTop (𝓝 0) :=
  (tendsto_div_rpow_zero (max_two_floor_rpow_isBigO hγ0)
    (by linarith : γ / 2 < 1)).congr (fun _ ↦ by rw [Real.rpow_one])

/-- Lower bound `(1 / 2) * t ^ (γ / 2) ≤ max 2 ⌊t ^ (γ / 2)⌋₊` eventually for `γ > 0`. -/
lemma half_rpow_le_max_two_floor {γ : ℝ} (hγ : 0 < γ) :
    ∀ᶠ t : ℝ in atTop, (1 / 2 : ℝ) * t ^ (γ / 2) ≤ ((max 2 ⌊t ^ (γ / 2)⌋₊ : ℕ) : ℝ) := by
  filter_upwards [(tendsto_rpow_atTop (half_pos hγ)).eventually (eventually_ge_atTop (2 : ℝ))] with
    t ht2
  have hfl : 2 ≤ ⌊t ^ (γ / 2)⌋₊ := Nat.le_floor ht2
  rw [max_eq_right hfl]
  have hlt := Nat.lt_floor_add_one (t ^ (γ / 2))
  have h1 : (1 : ℝ) ≤ (⌊t ^ (γ / 2)⌋₊ : ℝ) := by exact_mod_cast (by omega : 1 ≤ ⌊t ^ (γ / 2)⌋₊)
  linarith

/-- Eventually `IsCctWeights (uniformCctWeights (m t))` whenever `2 ≤ m t` eventually. -/
lemma eventually_uniformCctWeights_max_two (m : ℝ → ℕ) (hm : ∀ᶠ t in atTop, 2 ≤ m t) :
    ∀ᶠ t in atTop, IsCctWeights (uniformCctWeights (m t)) := by
  filter_upwards [hm] with t hmt
  have : NeZero (m t) := ⟨by omega⟩
  exact (isPosCctWeights_uniformCctWeights (m t)).isCctWeights

/-- Weights supported equally on coordinates `0, 1` (`1/2, 1/2, 0, ...`) satisfy `IsCctWeights`
whenever `2 ≤ m`. -/
lemma isCctWeights_two_support {m : ℕ} (hm : 2 ≤ m) :
    IsCctWeights (fun j : Fin m ↦ if (j : ℕ) < 2 then (1 / 2 : ℝ) else 0) := by
  refine ⟨fun j ↦ by dsimp only; split_ifs <;> norm_num, ?_⟩
  let i0 : Fin m := ⟨0, by omega⟩
  let i1 : Fin m := ⟨1, by omega⟩
  let s2 : Finset (Fin m) := {i0, i1}
  have hne01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  have h_univ : ∑ j : Fin m, (if (j : ℕ) < 2 then (1 / 2 : ℝ) else 0) =
      ∑ j ∈ s2, (if (j : ℕ) < 2 then (1 / 2 : ℝ) else 0) := by
    refine (Finset.sum_subset (Finset.subset_univ s2) fun j _ hj ↦ ?_).symm
    dsimp only [s2, i0, i1] at hj
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, not_or] at hj
    have hj2 : ¬((j : ℕ) < 2) := by omega
    exact ite_eq_right_iff.mpr fun h ↦ absurd h hj2
  rw [h_univ, Finset.sum_insert (Finset.notMem_singleton.mpr hne01), Finset.sum_singleton]
  have h0 : ((if (i0 : ℕ) < 2 then (1 / 2 : ℝ) else 0)) = 1 / 2 := by dsimp only [i0]; norm_num
  have h1 : ((if (i1 : ℕ) < 2 then (1 / 2 : ℝ) else 0)) = 1 / 2 := by dsimp only [i1]; norm_num
  rw [h0, h1]; norm_num

private lemma condD2_uniform_at_one_of_quadrant_prod {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {p : ∀ t, Fin (max 2 ⌊t ^ (1 / 2 : ℝ)⌋₊) → Ω → ℝ}
    {C : ∀ t, Fin (max 2 ⌊t ^ (1 / 2 : ℝ)⌋₊) → Fin (max 2 ⌊t ^ (1 / 2 : ℝ)⌋₊) → Copula}
    (hC : ∀ᶠ t in atTop, HasPairwiseCopulas P (p t) (C t))
    (hquad : ∀ t (hm : 2 ≤ max 2 ⌊t ^ (1 / 2 : ℝ)⌋₊)
      {a a' b' : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (ha' : a' ∈ Icc (0 : ℝ) 1)
      (hb' : b' ∈ Icc (0 : ℝ) 1),
      a * b' ≤ C t ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨a, ha⟩ ⟨b', hb'⟩ ∨
        a' * b' ≤ a' - C t ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨a', ha'⟩
          ⟨1 - b', ⟨sub_nonneg.mpr hb'.2, sub_le_self 1 hb'.1⟩⟩) :
    let m : ℝ → ℕ := fun t ↦ max 2 ⌊t ^ (1 / 2 : ℝ)⌋₊
    ¬ SatisfiesCondD2 P 1 m (fun t ↦ uniformCctWeights (m t)) p := by
  intro m
  have hm2 : ∀ᶠ t in atTop, 2 ≤ m t := Eventually.of_forall fun t ↦ le_max_left _ _
  refine condD2_refute_from_quadrant_event hm2 hC (eventually_uniformCctWeights_max_two m hm2)
    (tendsto_max_two_floor_div_t zero_lt_one le_rfl) (hc := zero_lt_one)
    fun δ hδ_pos hδ_zero hδt ↦ ?_
  filter_upwards [((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hδt).eventually
      (Iic_mem_nhds zero_lt_one),
    hδ_zero.eventually (Iio_mem_nhds (by positivity : 0 < 1 / (2 * π ^ 2)))] with
    t hδt1 hδ_small ht hδ _ hmt ha ha' hb'
  have hm_ne : ((m t : ℕ) : ℝ) ≠ 0 := by positivity
  have ha_eq : (uniformCctWeights (m t) ⟨0, by omega⟩ / π) * ((m t : ℝ) / t) = 1 / (π * t) := by
    simp [uniformCctWeights_apply]; field_simp [hm_ne, pi_ne_zero, ht.ne']
  have ha'_eq : (uniformCctWeights (m t) ⟨0, by omega⟩ / π) * ((m t : ℝ) / ((1 + δ t) * t)) =
      1 / (π * ((1 + δ t) * t)) := by
    simp [uniformCctWeights_apply]
    field_simp [hm_ne, pi_ne_zero, ht.ne', (show 1 + δ t ≠ 0 by linarith)]
  have hb_eq : (uniformCctWeights (m t) ⟨1, by omega⟩ / π) * ((m t : ℝ) / (δ t * t)) =
      1 / (π * (δ t * t)) := by
    simp [uniformCctWeights_apply]; field_simp [hm_ne, pi_ne_zero, hδ.ne', ht.ne']
  have hdt1 : 1 ≤ δ t * t := (div_le_one (mul_pos hδ ht)).mp hδt1
  have hpi1 : (1 : ℝ) ≤ π := by linarith [Real.pi_gt_three]
  have hb_le1 : (uniformCctWeights (m t) ⟨1, by omega⟩ / π) * ((m t : ℝ) / (δ t * t)) ≤ 1 := by
    rw [hb_eq]; exact div_le_one_of_le₀ (by nlinarith) (by positivity)
  have hb'_eq : min ((uniformCctWeights (m t) ⟨1, by omega⟩ / π) * ((m t : ℝ) / (δ t * t))) 1 =
      1 / (π * (δ t * t)) := (min_eq_left hb_le1).trans hb_eq
  have h1δ_le2 : 1 + δ t ≤ 2 := by
    have hpi2 : (1 : ℝ) ≤ 2 * π ^ 2 := by nlinarith [Real.two_le_pi]
    have h1 : δ t < 1 := hδ_small.trans_le (div_le_one_of_le₀ hpi2 (by positivity))
    linarith
  have h_prod_gt : 1 * (1 / t ^ (1 + (1 : ℝ))) <
      (1 / (π * ((1 + δ t) * t))) * (1 / (π * (δ t * t))) := by
    have hnum : 2 * π ^ 2 * δ t < 1 := by
      have := mul_lt_mul_of_pos_left hδ_small (by positivity : 0 < 2 * π ^ 2)
      rwa [mul_div_cancel₀ _ (by positivity)] at this
    have hlhs : 1 * (1 / t ^ (1 + (1 : ℝ))) = 1 / t ^ 2 := by norm_num
    have hrhs_ge : 1 / (2 * π ^ 2 * δ t * t ^ 2) ≤
        (1 / (π * ((1 + δ t) * t))) * (1 / (π * (δ t * t))) := by
      have heq : (1 / (π * ((1 + δ t) * t))) * (1 / (π * (δ t * t))) =
          1 / (π ^ 2 * (1 + δ t) * δ t * t ^ 2) := by
        field_simp [pi_ne_zero, ht.ne', hδ.ne', (show 1 + δ t ≠ 0 by linarith)]
      rw [heq]
      refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
      have hnonneg : 0 ≤ π ^ 2 * δ t * t ^ 2 := by positivity
      calc π ^ 2 * (1 + δ t) * δ t * t ^ 2 = (1 + δ t) * (π ^ 2 * δ t * t ^ 2) := by ring
        _ ≤ 2 * (π ^ 2 * δ t * t ^ 2) := mul_le_mul_of_nonneg_right h1δ_le2 hnonneg
        _ = 2 * π ^ 2 * δ t * t ^ 2 := by ring
    have hlt : 1 / t ^ 2 < 1 / (2 * π ^ 2 * δ t * t ^ 2) := by
      refine div_lt_div_of_pos_left zero_lt_one (by positivity) ?_
      calc 2 * π ^ 2 * δ t * t ^ 2 < 1 * t ^ 2 :=
            mul_lt_mul_of_pos_right hnum (sq_pos_of_pos ht)
        _ = t ^ 2 := one_mul _
    linarith
  have ha_ge_a' : (1 / (π * ((1 + δ t) * t))) * (1 / (π * (δ t * t))) ≤
      (1 / (π * t)) * (1 / (π * (δ t * t))) := by
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have hpt : 0 ≤ π * t := by positivity
    exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith [hδ, hpt])
  rcases hquad t hmt ha ha' hb' with h1 | h2
  · left
    have h_a_eq' : ((uniformCctWeights (m t) ⟨0, by omega⟩ / π) * ((m t : ℝ) / t)) *
        min ((uniformCctWeights (m t) ⟨1, by omega⟩ / π) * ((m t : ℝ) / (δ t * t))) 1 =
        (1 / (π * t)) * (1 / (π * (δ t * t))) := by rw [ha_eq, hb'_eq]
    linarith
  · right
    have h_a'_eq' : ((uniformCctWeights (m t) ⟨0, by omega⟩ / π) *
          ((m t : ℝ) / ((1 + δ t) * t))) *
        min ((uniformCctWeights (m t) ⟨1, by omega⟩ / π) * ((m t : ℝ) / (δ t * t))) 1 =
        (1 / (π * ((1 + δ t) * t))) * (1 / (π * (δ t * t))) := by rw [ha'_eq, hb'_eq]
    linarith

private lemma condD2_generalWeights_half_of_quadrant_prod {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {p : ∀ t, Fin (max 2 ⌊t ^ (1 / 4 : ℝ)⌋₊) → Ω → ℝ}
    {C : ∀ t, Fin (max 2 ⌊t ^ (1 / 4 : ℝ)⌋₊) → Fin (max 2 ⌊t ^ (1 / 4 : ℝ)⌋₊) → Copula}
    (hC : ∀ᶠ t in atTop, HasPairwiseCopulas P (p t) (C t))
    (hquad : ∀ t (hm : 2 ≤ max 2 ⌊t ^ (1 / 4 : ℝ)⌋₊)
      {a a' b' : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (ha' : a' ∈ Icc (0 : ℝ) 1)
      (hb' : b' ∈ Icc (0 : ℝ) 1),
      a * b' ≤ C t ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨a, ha⟩ ⟨b', hb'⟩ ∨
        a' * b' ≤ a' - C t ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨a', ha'⟩
          ⟨1 - b', ⟨sub_nonneg.mpr hb'.2, sub_le_self 1 hb'.1⟩⟩) :
    let m : ℝ → ℕ := fun t ↦ max 2 ⌊t ^ (1 / 4 : ℝ)⌋₊
    let ω : ∀ t, Fin (m t) → ℝ := fun _ j ↦ if (j : ℕ) < 2 then 1 / 2 else 0
    ¬ SatisfiesCondD2 P (1 / 2) m ω p := by
  intro m ω
  have hm2 : ∀ᶠ t in atTop, 2 ≤ m t := Eventually.of_forall fun t ↦ le_max_left _ _
  have hω_valid : ∀ᶠ t in atTop, IsCctWeights (ω t) :=
    Eventually.of_forall fun t ↦ isCctWeights_two_support (le_max_left 2 _)
  have hm_t : Tendsto (fun t : ℝ ↦ (m t : ℝ) / t) atTop (𝓝 0) :=
    (tendsto_max_two_floor_div_t (γ := 1 / 2) (by norm_num) (by norm_num)).congr
      (fun t ↦ by dsimp only [m]; rw [show (1 / 2 : ℝ) / 2 = 1 / 4 by norm_num])
  refine condD2_refute_from_quadrant_event hm2 hC hω_valid hm_t (hc := zero_lt_one)
    fun δ hδ_pos hδ_zero hδt ↦ ?_
  have h_t_big : ∀ᶠ t : ℝ in atTop, (8 * π : ℝ) ^ (4 / 3 : ℝ) < t := eventually_gt_atTop _
  have hm_half : ∀ᶠ t : ℝ in atTop, (1 / 2 : ℝ) * t ^ (1 / 4 : ℝ) ≤ (m t : ℝ) := by
    have h4 : (1 / 2 : ℝ) / 2 = 1 / 4 := by norm_num
    exact (half_rpow_le_max_two_floor (γ := 1 / 2) (by norm_num)).mono fun t ht ↦ by
      dsimp only [m]; rwa [← h4]
  filter_upwards [eventually_gt_atTop (1 : ℝ), hm_half, h_t_big,
    hδ_zero.eventually (Iio_mem_nhds (by positivity : 0 < 1 / (32 * π ^ 2)))] with
    t ht1 hm_ge ht_big hδ_small ht hδ hδ1 hmt ha ha' hb'
  have hω0 : ω t ⟨0, by omega⟩ = 1 / 2 := by dsimp only [ω]; norm_num
  have hω1 : ω t ⟨1, by omega⟩ = 1 / 2 := by dsimp only [ω]; norm_num
  set a : ℝ := (ω t ⟨0, by omega⟩ / π) * ((m t : ℝ) / t)
  set a' : ℝ := (ω t ⟨0, by omega⟩ / π) * ((m t : ℝ) / ((1 + δ t) * t))
  set b : ℝ := (ω t ⟨1, by omega⟩ / π) * ((m t : ℝ) / (δ t * t))
  set b' : ℝ := min b 1
  have ha'_nn : 0 ≤ a' := ha'.1
  have hb'_nn : 0 ≤ b' := hb'.1
  have h_t_pow : t ^ (-(3 / 4 : ℝ)) = t ^ (1 / 4 : ℝ) / t := by
    rw [show -(3 / 4 : ℝ) = 1 / 4 - 1 by norm_num, Real.rpow_sub ht, Real.rpow_one]
  have ha'_ge : (1 / (8 * π)) * t ^ (-(3 / 4 : ℝ)) ≤ a' := by
    dsimp only [a']; rw [hω0, h_t_pow]
    have h1 : (1 / 2 : ℝ) * t ^ (1 / 4 : ℝ) / (2 * t) ≤ (m t : ℝ) / ((1 + δ t) * t) :=
      div_le_div₀ (by positivity) hm_ge (by positivity) (by nlinarith)
    calc (1 / (8 * π)) * (t ^ (1 / 4 : ℝ) / t)
        = (1 / 2 / π) * ((1 / 2 : ℝ) * t ^ (1 / 4 : ℝ) / (2 * t)) := by ring
      _ ≤ (1 / 2 / π) * ((m t : ℝ) / ((1 + δ t) * t)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
  have ha_ge : a' ≤ a := by
    dsimp only [a, a']; rw [hω0]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) ht (by nlinarith)
  have hb_ge : (1 / (4 * π)) * (δ t)⁻¹ * t ^ (-(3 / 4 : ℝ)) ≤ b := by
    dsimp only [b]; rw [hω1, h_t_pow]
    have h1 : (1 / 2 : ℝ) * t ^ (1 / 4 : ℝ) / (δ t * t) ≤ (m t : ℝ) / (δ t * t) :=
      div_le_div_of_nonneg_right hm_ge (by positivity)
    calc (1 / (4 * π)) * (δ t)⁻¹ * (t ^ (1 / 4 : ℝ) / t)
        = (1 / 2 / π) * ((1 / 2 : ℝ) * t ^ (1 / 4 : ℝ) / (δ t * t)) := by
          field_simp [pi_ne_zero, hδ.ne', ht.ne']; ring
      _ ≤ (1 / 2 / π) * ((m t : ℝ) / (δ t * t)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
  have ht_32 : t ^ (1 + (1 / 2 : ℝ)) = t ^ (3 / 2 : ℝ) := by norm_num
  have ht_inv_gt : 1 * (1 / t ^ (1 + (1 / 2 : ℝ))) < a' * b' := by
    rw [ht_32, one_mul, one_div]
    by_cases hb1 : 1 ≤ b
    · have hb'1 : b' = 1 := min_eq_right hb1
      rw [hb'1, mul_one]
      have hlt_rpow : (8 * π : ℝ) < t ^ (3 / 4 : ℝ) := by
        have hr := Real.rpow_lt_rpow (by positivity) ht_big (by norm_num : (0 : ℝ) < 3 / 4)
        rwa [← Real.rpow_mul (by positivity), show (4 / 3 : ℝ) * (3 / 4 : ℝ) = 1 by norm_num,
          Real.rpow_one] at hr
      have h_pow_split : (t ^ (3 / 2 : ℝ))⁻¹ < (1 / (8 * π)) * t ^ (-(3 / 4 : ℝ)) := by
        have hlt_inv : t ^ (-(3 / 4 : ℝ)) < 1 / (8 * π) := by
          rw [Real.rpow_neg ht.le, one_div]
          exact inv_strictAnti₀ (by positivity) hlt_rpow
        have h_eq : (t ^ (3 / 2 : ℝ))⁻¹ = t ^ (-(3 / 4 : ℝ)) * t ^ (-(3 / 4 : ℝ)) := by
          rw [← Real.rpow_add ht, ← Real.rpow_neg ht.le]; norm_num
        rw [h_eq]
        exact mul_lt_mul_of_pos_right hlt_inv (Real.rpow_pos_of_pos ht _)
      exact h_pow_split.trans_le ha'_ge
    · have hb'b : b' = b := min_eq_left (le_of_not_ge hb1)
      rw [hb'b]
      have hprod_pow : t ^ (-(3 / 4 : ℝ)) * t ^ (-(3 / 4 : ℝ)) = (t ^ (3 / 2 : ℝ))⁻¹ := by
        rw [← Real.rpow_add ht, ← Real.rpow_neg ht.le]; norm_num
      have hcoeff : 1 < (1 / (8 * π)) * ((1 / (4 * π)) * (δ t)⁻¹) := by
        have h32 : 32 * π ^ 2 * δ t < 1 := by
          have := mul_lt_mul_of_pos_left hδ_small (by positivity : 0 < 32 * π ^ 2)
          rwa [mul_div_cancel₀ _ (by positivity)] at this
        have hlt_inv : 32 * π ^ 2 < (δ t)⁻¹ := by
          rw [← one_div, lt_div_iff₀ hδ]
          exact h32
        calc (1 : ℝ) = (1 / (8 * π)) * ((1 / (4 * π)) * (32 * π ^ 2)) := by
              field_simp [pi_ne_zero]; norm_num
          _ < (1 / (8 * π)) * ((1 / (4 * π)) * (δ t)⁻¹) :=
              mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hlt_inv (by positivity))
                (by positivity)
      calc (t ^ (3 / 2 : ℝ))⁻¹ = 1 * (t ^ (3 / 2 : ℝ))⁻¹ := (one_mul _).symm
        _ < ((1 / (8 * π)) * ((1 / (4 * π)) * (δ t)⁻¹)) * (t ^ (3 / 2 : ℝ))⁻¹ :=
            mul_lt_mul_of_pos_right hcoeff (inv_pos.mpr (Real.rpow_pos_of_pos ht _))
        _ = ((1 / (8 * π)) * t ^ (-(3 / 4 : ℝ))) *
              ((1 / (4 * π)) * (δ t)⁻¹ * t ^ (-(3 / 4 : ℝ))) := by
            rw [← hprod_pow]; ring
        _ ≤ a' * b := mul_le_mul ha'_ge hb_ge (by positivity) ha'_nn
  have ha_mul_ge : a' * b' ≤ a * b' := mul_le_mul_of_nonneg_right ha_ge hb'_nn
  rcases hquad t hmt ha ha' hb' with h1 | h2
  · left; exact lt_of_lt_of_le ht_inv_gt (ha_mul_ge.trans h1)
  · right; exact lt_of_lt_of_le ht_inv_gt h2

/-! ### 2. Quadrant Lower Bounds and Non-Vacuous Measure Realizations -/

private lemma fgmCopula_quadrant_lb {θ : ℝ} (hθ : θ ∈ Icc (-1 : ℝ) 1)
    {a a' b' : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (ha' : a' ∈ Icc (0 : ℝ) 1) (hb' : b' ∈ Icc (0 : ℝ) 1) :
    a * b' ≤ fgmCopula θ hθ ⟨a, ha⟩ ⟨b', hb'⟩ ∨
      a' * b' ≤ a' - fgmCopula θ hθ ⟨a', ha'⟩
        ⟨1 - b', ⟨sub_nonneg.mpr hb'.2, sub_le_self 1 hb'.1⟩⟩ := by
  rcases le_total 0 θ with hθ_nn | hθ_np
  · left
    rw [fgmCopula_apply θ hθ]
    have h1a : 0 ≤ 1 - a := sub_nonneg.mpr ha.2
    have h1b : 0 ≤ 1 - b' := sub_nonneg.mpr hb'.2
    have hfac : 1 ≤ 1 + θ * (1 - a) * (1 - b') := by nlinarith [mul_nonneg hθ_nn h1a]
    exact le_mul_of_one_le_right (mul_nonneg ha.1 hb'.1) hfac
  · right
    rw [fgmCopula_apply θ hθ]
    have heq : a' - a' * (1 - b') * (1 + θ * (1 - a') * (1 - (1 - b'))) =
        (a' * b') * (1 - θ * (1 - a') * (1 - b')) := by ring
    rw [heq]
    have h1a' : 0 ≤ 1 - a' := sub_nonneg.mpr ha'.2
    have h1b : 0 ≤ 1 - b' := sub_nonneg.mpr hb'.2
    have hfac : 1 ≤ 1 - θ * (1 - a') * (1 - b') := by
      have hp : 0 ≤ (-θ) * (1 - a') * (1 - b') :=
        mul_nonneg (mul_nonneg (neg_nonneg.mpr hθ_np) h1a') h1b
      linarith
    exact le_mul_of_one_le_right (mul_nonneg ha'.1 hb'.1) hfac

private lemma amhCopula_quadrant_lb {θ : ℝ} (hθ : θ ∈ Icc (-1 : ℝ) 1)
    {a a' b' : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (ha' : a' ∈ Icc (0 : ℝ) 1) (hb' : b' ∈ Icc (0 : ℝ) 1) :
    a * b' ≤ amhCopula θ hθ ⟨a, ha⟩ ⟨b', hb'⟩ ∨
      a' * b' ≤ a' - amhCopula θ hθ ⟨a', ha'⟩
        ⟨1 - b', ⟨sub_nonneg.mpr hb'.2, sub_le_self 1 hb'.1⟩⟩ := by
  rcases le_total 0 θ with hθ_nn | hθ_np
  · left
    rw [amhCopula_apply θ hθ]
    have h1a : 1 - a ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr ha.2, sub_le_self 1 ha.1⟩
    have h1b : 1 - b' ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hb'.2, sub_le_self 1 hb'.1⟩
    have hprod_le1 : (1 - a) * (1 - b') ≤ 1 := (mul_le_of_le_one_left h1b.1 h1a.2).trans h1b.2
    have hprod_nn : 0 ≤ (1 - a) * (1 - b') := mul_nonneg h1a.1 h1b.1
    have hden_le1 : 1 - θ * (1 - a) * (1 - b') ≤ 1 := by nlinarith
    rcases eq_or_lt_of_le (show 0 ≤ 1 - θ * (1 - a) * (1 - b') by
        have h1 : θ * ((1 - a) * (1 - b')) ≤ 1 * ((1 - a) * (1 - b')) :=
          mul_le_mul_of_nonneg_right hθ.2 hprod_nn
        linarith) with hden0 | hden_pos
    · have ha0_or_hb0 : a = 0 ∨ b' = 0 := by
        have hmul1 : θ * ((1 - a) * (1 - b')) = 1 := by linarith
        have h1 : θ * ((1 - a) * (1 - b')) ≤ 1 * ((1 - a) * (1 - b')) :=
          mul_le_mul_of_nonneg_right hθ.2 hprod_nn
        have hp1 : (1 - a) * (1 - b') = 1 := le_antisymm hprod_le1 (by linarith)
        have h1a1 : 1 - a = 1 := by
          rcases eq_or_lt_of_le h1a.1 with h0 | hpos
          · exfalso; rw [← h0, zero_mul] at hp1; norm_num at hp1
          · nlinarith [h1a.2, h1b.1, h1b.2]
        left; linarith
      rcases ha0_or_hb0 with rfl | rfl <;> simp
    · exact le_div_iff₀ hden_pos |>.mpr (mul_le_of_le_one_right (mul_nonneg ha.1 hb'.1) hden_le1)
  · right
    rw [amhCopula_apply θ hθ]
    have h1a' : 1 - a' ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr ha'.2, sub_le_self 1 ha'.1⟩
    have hneg : 0 ≤ -θ * (1 - a') := mul_nonneg (neg_nonneg.mpr hθ_np) h1a'.1
    have hden_eq : 1 - θ * (1 - a') * (1 - (1 - b')) = 1 + (-θ * (1 - a')) * b' := by ring
    have hden_pos : 0 < 1 + (-θ * (1 - a')) * b' := by
      have : 0 ≤ (-θ * (1 - a')) * b' := mul_nonneg hneg hb'.1
      linarith
    change _ ≤ a' - a' * (1 - b') / (1 - θ * (1 - a') * (1 - (1 - b')))
    rw [hden_eq]
    have heq : a' - a' * (1 - b') / (1 + (-θ * (1 - a')) * b') =
        (a' * b') * ((1 + (-θ * (1 - a'))) / (1 + (-θ * (1 - a')) * b')) := by
      rw [sub_div' hden_pos.ne', mul_div_assoc']
      congr 1; ring
    rw [heq]
    have hfrac : 1 ≤ (1 + (-θ * (1 - a'))) / (1 + (-θ * (1 - a')) * b') := by
      rw [one_le_div hden_pos]
      have : (-θ * (1 - a')) * b' ≤ (-θ * (1 - a')) * 1 := mul_le_mul_of_nonneg_left hb'.2 hneg
      linarith
    exact le_mul_of_one_le_right (mul_nonneg ha'.1 hb'.1) hfrac

private lemma survivalGBCopula_quadrant_lb {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1)
    {a' b' : ℝ} (ha' : a' ∈ Icc (0 : ℝ) 1) (hb' : b' ∈ Icc (0 : ℝ) 1) :
    a' * b' ≤ a' - survivalGBCopula θ hθ ⟨a', ha'⟩
      ⟨1 - b', ⟨sub_nonneg.mpr hb'.2, sub_le_self 1 hb'.1⟩⟩ := by
  have h1b' : 1 - b' ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hb'.2, sub_le_self 1 hb'.1⟩
  rcases ha'.1.eq_or_lt with ha'0 | ha'_pos
  · have : (⟨a', ha'⟩ : unitInterval) = 0 := Subtype.ext ha'0.symm
    rw [this, Copula.zero_left, ← ha'0]; simp
  · rcases eq_or_lt_of_le hb'.2 with hb'1 | hb'_lt1
    · have h10 : (⟨1 - b', h1b'⟩ : unitInterval) = 0 := by ext; simp [hb'1]
      rw [h10, Copula.zero_right, sub_zero, hb'1, mul_one]
    · have h1b'_pos : 0 < 1 - b' := sub_pos.mpr hb'_lt1
      rw [survivalGBCopula_apply_of_pos θ hθ ha'_pos h1b'_pos]
      have hla' : Real.log a' ≤ 0 := Real.log_nonpos ha'.1 ha'.2
      have hl1b' : Real.log (1 - b') ≤ 0 := Real.log_nonpos h1b'.1 h1b'.2
      have harg_np : -θ * Real.log a' * Real.log (1 - b') ≤ 0 := by
        have hp : 0 ≤ θ * ((-Real.log a') * (-Real.log (1 - b'))) :=
          mul_nonneg hθ.1 (mul_nonneg (neg_nonneg.mpr hla') (neg_nonneg.mpr hl1b'))
        linarith [show -θ * Real.log a' * Real.log (1 - b') =
          -(θ * ((-Real.log a') * (-Real.log (1 - b')))) by ring]
      have hexp_le1 : Real.exp (-θ * Real.log a' * Real.log (1 - b')) ≤ 1 :=
        Real.exp_le_one_iff.mpr harg_np
      have hmul : a' * (1 - b') * Real.exp (-θ * Real.log a' * Real.log (1 - b')) ≤
          a' * (1 - b') :=
        mul_le_of_le_one_right (mul_nonneg ha'.1 h1b'.1) hexp_le1
      linarith

/-- The infinite product `Measure.infinitePi (fun _ : ℕ ↦ unitUniformMeasure)` on `ℕ → ℝ`
realizes `HasPairwiseCopulas` for the product copula in every finite dimension `m`. -/
private lemma hasPairwiseCopulas_infinitePi_product (m : ℕ) :
    HasPairwiseCopulas (Measure.infinitePi (fun _ : ℕ ↦ unitUniformMeasure))
      (fun i : Fin m ↦ fun ω : ℕ → ℝ ↦ ω (i : ℕ)) (fun _ _ ↦ productCopula) := by
  let P : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ unitUniformMeasure)
  have hlaw : ∀ k : ℕ, HasLaw (fun ω : ℕ → ℝ ↦ ω k) unitUniformMeasure P := by
    intro k
    have hm : Measurable (fun ω : ℕ → ℝ ↦ ω k) := measurable_pi_apply k
    refine ⟨hm.aemeasurable, ?_⟩
    have : IsProbabilityMeasure (P.map fun ω : ℕ → ℝ ↦ ω k) :=
      (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
    refine Measure.eq_of_cdf (P.map fun ω : ℕ → ℝ ↦ ω k) unitUniformMeasure
      (StieltjesFunction.ext fun x ↦ ?_)
    rw [cdf_eq_real, cdf_eq_real, map_measureReal_apply hm measurableSet_Iic]
    have hpre : (fun ω : ℕ → ℝ ↦ ω k) ⁻¹' Iic x =
        Set.pi ({k} : Finset ℕ) (fun _ ↦ Iic x) := by
      ext ω; simp
    rw [hpre, measureReal_def]
    dsimp only [P]
    rw [Measure.infinitePi_pi (fun _ : ℕ ↦ unitUniformMeasure) (fun _ _ ↦ measurableSet_Iic),
      Finset.prod_singleton, ← measureReal_def]
  rw [hasPairwiseCopulas_iff_jointCdf (fun i ↦ (hlaw (i : ℕ)).aemeasurable)]
  refine ⟨fun i ↦ hlaw (i : ℕ), fun i j hij u v ↦ ?_⟩
  have hne : (i : ℕ) ≠ (j : ℕ) := Fin.val_ne_of_ne hij
  have hpre : {ω : ℕ → ℝ | ω (i : ℕ) ≤ u ∧ ω (j : ℕ) ≤ v} =
      Set.pi ({(i : ℕ), (j : ℕ)} : Finset ℕ) (fun k ↦ if k = (i : ℕ) then Iic u else Iic v) := by
    ext ω
    simp only [mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨hu, hv⟩ k (rfl | rfl)
      · simp [hu]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hne)]; exact hv
    · intro h
      refine ⟨?_, ?_⟩
      · simpa using h (i : ℕ) (Or.inl rfl)
      · have h2 := h (j : ℕ) (Or.inr rfl)
        rwa [ite_eq_right_iff.mpr (fun h' ↦ absurd h'.symm hne)] at h2
  rw [hpre, measureReal_def]
  dsimp only [P]
  rw [Measure.infinitePi_pi (fun _ : ℕ ↦ unitUniformMeasure)
      (fun k _ ↦ by split_ifs <;> exact measurableSet_Iic),
    Finset.prod_insert (Finset.notMem_singleton.mpr hne), Finset.prod_singleton]
  simp only [↓reduceIte]
  rw [ite_eq_right_iff.mpr (fun h : (j : ℕ) = (i : ℕ) ↦ absurd h.symm hne),
    ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def, ← cdf_eq_real, ← cdf_eq_real,
    cdf_unitUniformMeasure, cdf_unitUniformMeasure, Copula.cdf_def, productCopula_apply,
    Set.coe_projIcc, Set.coe_projIcc, min_comm 1 u, min_comm 1 v]

/-- Given any symmetric copula `C`,
`(C.measure).prod (Measure.infinitePi (fun _ : ℕ ↦ unitUniformMeasure))` on `(ℝ × ℝ) × (ℕ → ℝ)`
realizes `HasPairwiseCopulas` where pair `(0, 1)` (and `(1, 0)`) has copula `C` and all other
distinct pairs have `productCopula`. -/
private lemma hasPairwiseCopulas_pairWithInfinitePi (C : Copula) (hswap : C.swap = C) (m : ℕ) :
    let P : Measure ((ℝ × ℝ) × (ℕ → ℝ)) :=
      C.measure.prod (Measure.infinitePi (fun _ : ℕ ↦ unitUniformMeasure))
    let p : Fin m → (ℝ × ℝ) × (ℕ → ℝ) → ℝ := fun i ω ↦
      if (i : ℕ) = 0 then ω.1.1 else if (i : ℕ) = 1 then ω.1.2 else ω.2 (i : ℕ)
    HasPairwiseCopulas P p
      (fun i j ↦ if (i : ℕ) < 2 ∧ (j : ℕ) < 2 then C else productCopula) := by
  intro P p
  let μpi : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ unitUniformMeasure)
  have hmeas_p : ∀ i : Fin m, Measurable (p i) := fun i ↦ by
    dsimp only [p]; split_ifs <;> fun_prop
  have hfst_apply : ∀ s : Set ℝ, MeasurableSet s →
      C.measure.real (s ×ˢ (univ : Set ℝ)) = unitUniformMeasure.real s := fun s hs ↦ by
    rw [show s ×ˢ (univ : Set ℝ) = Prod.fst ⁻¹' s by ext ⟨a, b⟩; simp,
      measureReal_def, ← Measure.fst_apply hs, C.fst_measure, ← measureReal_def]
  have hsnd_apply : ∀ s : Set ℝ, MeasurableSet s →
      C.measure.real ((univ : Set ℝ) ×ˢ s) = unitUniformMeasure.real s := fun s hs ↦ by
    rw [show (univ : Set ℝ) ×ˢ s = Prod.snd ⁻¹' s by ext ⟨a, b⟩; simp,
      measureReal_def, ← Measure.snd_apply hs, C.snd_measure, ← measureReal_def]
  have hlaw_p : ∀ i : Fin m, HasLaw (p i) unitUniformMeasure P := fun i ↦ by
    refine ⟨(hmeas_p i).aemeasurable, ?_⟩
    have : IsProbabilityMeasure (P.map (p i)) :=
      (Measure.isProbabilityMeasure_map_iff (hmeas_p i).aemeasurable).mpr inferInstance
    refine Measure.eq_of_cdf (P.map (p i)) unitUniformMeasure (StieltjesFunction.ext fun x ↦ ?_)
    rw [cdf_eq_real, cdf_eq_real, map_measureReal_apply (hmeas_p i) measurableSet_Iic]
    rcases eq_or_ne (i : ℕ) 0 with hi0 | hi0
    · have hpre : p i ⁻¹' Iic x = (Iic x ×ˢ univ) ×ˢ (univ : Set (ℕ → ℝ)) := by
        ext ⟨⟨a, b⟩, r⟩; simp [p, hi0]
      rw [hpre, measureReal_def, Measure.prod_prod, measure_univ, mul_one, ← measureReal_def,
        hfst_apply (Iic x) measurableSet_Iic]
    · rcases eq_or_ne (i : ℕ) 1 with hi1 | hi1
      · have hpre : p i ⁻¹' Iic x = (univ ×ˢ Iic x) ×ˢ (univ : Set (ℕ → ℝ)) := by
          ext ⟨⟨a, b⟩, r⟩; simp [p, hi1]
        rw [hpre, measureReal_def, Measure.prod_prod, measure_univ, mul_one, ← measureReal_def,
          hsnd_apply (Iic x) measurableSet_Iic]
      · have hpre : p i ⁻¹' Iic x =
            (univ : Set (ℝ × ℝ)) ×ˢ Set.pi (({(i : ℕ)} : Finset ℕ) : Set ℕ) (fun _ ↦ Iic x) := by
          ext ⟨⟨a, b⟩, r⟩; simp [p, hi0, hi1]
        rw [hpre, measureReal_def, Measure.prod_prod, measure_univ, one_mul]
        rw [Measure.infinitePi_pi (fun _ : ℕ ↦ unitUniformMeasure) (fun _ _ ↦ measurableSet_Iic),
          Finset.prod_singleton, ← measureReal_def]
  rw [hasPairwiseCopulas_iff_jointCdf (fun i ↦ (hlaw_p i).aemeasurable)]
  refine ⟨hlaw_p, fun i j hij u v ↦ ?_⟩
  have hne : (i : ℕ) ≠ (j : ℕ) := Fin.val_ne_of_ne hij
  have h1_set : ∀ (A : Set (ℝ × ℝ)) (B : Set (ℕ → ℝ)),
      P.real (A ×ˢ B) = C.measure.real A * μpi.real B := fun A B ↦ by
    rw [measureReal_def, Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def,
      ← measureReal_def]
  have hpi_sing : ∀ (k : ℕ) (w : ℝ),
      μpi.real (Set.pi (({k} : Finset ℕ) : Set ℕ) (fun _ ↦ Iic w)) =
        unitUniformMeasure.real (Iic w) := fun k w ↦ by
    rw [measureReal_def]
    dsimp only [μpi]
    rw [Measure.infinitePi_pi (fun _ : ℕ ↦ unitUniformMeasure) (fun _ _ ↦ measurableSet_Iic),
      Finset.prod_singleton, ← measureReal_def]
  have hprod_cdf : productCopula.cdf u v =
      unitUniformMeasure.real (Iic u) * unitUniformMeasure.real (Iic v) := by
    rw [Copula.cdf_def, productCopula_apply, Set.coe_projIcc, Set.coe_projIcc,
      min_comm 1 u, min_comm 1 v, ← cdf_unitUniformMeasure, ← cdf_unitUniformMeasure,
      cdf_eq_real, cdf_eq_real]
  by_cases hi2 : (i : ℕ) < 2 <;> by_cases hj2 : (j : ℕ) < 2
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hi2, hj2⟩ h)]
    have hcases : ((i : ℕ) = 0 ∧ (j : ℕ) = 1) ∨ ((i : ℕ) = 1 ∧ (j : ℕ) = 0) := by omega
    rcases hcases with ⟨hi0, hj1⟩ | ⟨hi1, hj0⟩
    · have hpre : {ω : (ℝ × ℝ) × (ℕ → ℝ) | p i ω ≤ u ∧ p j ω ≤ v} =
          (Iic u ×ˢ Iic v) ×ˢ (univ : Set (ℕ → ℝ)) := by
        ext ⟨⟨a, b⟩, r⟩; simp [p, hi0, hj1]
      rw [hpre, h1_set, probReal_univ, mul_one]
      simpa [jointCdf_def] using C.jointCdf_measure u v
    · have hpre : {ω : (ℝ × ℝ) × (ℕ → ℝ) | p i ω ≤ u ∧ p j ω ≤ v} =
          (Iic v ×ˢ Iic u) ×ˢ (univ : Set (ℕ → ℝ)) := by
        ext ⟨⟨a, b⟩, r⟩; simp [p, hi1, hj0, and_comm]
      rw [hpre, h1_set, probReal_univ, mul_one]
      have h1 : C.measure.real (Iic v ×ˢ Iic u) = C.cdf v u := by
        simpa [jointCdf_def] using C.jointCdf_measure v u
      rw [h1, Copula.cdf_def, Copula.cdf_def]
      calc C (projIcc 0 1 zero_le_one v) (projIcc 0 1 zero_le_one u)
          = C.swap (projIcc 0 1 zero_le_one u) (projIcc 0 1 zero_le_one v) :=
            (C.swap_apply _ _).symm
        _ = C (projIcc 0 1 zero_le_one u) (projIcc 0 1 zero_le_one v) := by rw [hswap]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by tauto))]
    have hj0 : (j : ℕ) ≠ 0 := by omega
    have hj1 : (j : ℕ) ≠ 1 := by omega
    rcases (by omega : (i : ℕ) = 0 ∨ (i : ℕ) = 1) with hi0 | hi1
    · have hpre : {ω : (ℝ × ℝ) × (ℕ → ℝ) | p i ω ≤ u ∧ p j ω ≤ v} =
          (Iic u ×ˢ univ) ×ˢ Set.pi (({(j : ℕ)} : Finset ℕ) : Set ℕ) (fun _ ↦ Iic v) := by
        ext ⟨⟨a, b⟩, r⟩; simp [p, hi0, hj0, hj1]
      rw [hpre, h1_set, hfst_apply (Iic u) measurableSet_Iic, hpi_sing (j : ℕ) v, hprod_cdf]
    · have hpre : {ω : (ℝ × ℝ) × (ℕ → ℝ) | p i ω ≤ u ∧ p j ω ≤ v} =
          (univ ×ˢ Iic u) ×ˢ Set.pi (({(j : ℕ)} : Finset ℕ) : Set ℕ) (fun _ ↦ Iic v) := by
        ext ⟨⟨a, b⟩, r⟩; simp [p, hi1, hj0, hj1]
      rw [hpre, h1_set, hsnd_apply (Iic u) measurableSet_Iic, hpi_sing (j : ℕ) v, hprod_cdf]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by tauto))]
    have hi0 : (i : ℕ) ≠ 0 := by omega
    have hi1 : (i : ℕ) ≠ 1 := by omega
    rcases (by omega : (j : ℕ) = 0 ∨ (j : ℕ) = 1) with hj0 | hj1
    · have hpre : {ω : (ℝ × ℝ) × (ℕ → ℝ) | p i ω ≤ u ∧ p j ω ≤ v} =
          (Iic v ×ˢ univ) ×ˢ Set.pi (({(i : ℕ)} : Finset ℕ) : Set ℕ) (fun _ ↦ Iic u) := by
        ext ⟨⟨a, b⟩, r⟩; simp [p, hi0, hi1, hj0, and_comm]
      rw [hpre, h1_set, hfst_apply (Iic v) measurableSet_Iic, hpi_sing (i : ℕ) u, hprod_cdf,
        mul_comm]
    · have hpre : {ω : (ℝ × ℝ) × (ℕ → ℝ) | p i ω ≤ u ∧ p j ω ≤ v} =
          (univ ×ˢ Iic v) ×ˢ Set.pi (({(i : ℕ)} : Finset ℕ) : Set ℕ) (fun _ ↦ Iic u) := by
        ext ⟨⟨a, b⟩, r⟩; simp [p, hi0, hi1, hj1, and_comm]
      rw [hpre, h1_set, hsnd_apply (Iic v) measurableSet_Iic, hpi_sing (i : ℕ) u, hprod_cdf,
        mul_comm]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by tauto))]
    have hi0 : (i : ℕ) ≠ 0 := by omega
    have hi1 : (i : ℕ) ≠ 1 := by omega
    have hj0 : (j : ℕ) ≠ 0 := by omega
    have hj1 : (j : ℕ) ≠ 1 := by omega
    have hpre : {ω : (ℝ × ℝ) × (ℕ → ℝ) | p i ω ≤ u ∧ p j ω ≤ v} =
        (univ : Set (ℝ × ℝ)) ×ˢ Set.pi ({(i : ℕ), (j : ℕ)} : Finset ℕ)
          (fun k ↦ if k = (i : ℕ) then Iic u else Iic v) := by
      ext ⟨⟨a, b⟩, r⟩
      simp only [mem_ofPred_eq, mem_prod, mem_univ, true_and, Set.mem_pi, Finset.mem_coe,
        Finset.mem_insert, Finset.mem_singleton, p, hi0, hi1, hj0, hj1, ↓reduceIte]
      constructor
      · rintro ⟨hu, hv⟩ k (rfl | rfl)
        · simp [hu]
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hne)]; exact hv
      · intro h
        refine ⟨?_, ?_⟩
        · simpa using h (i : ℕ) (Or.inl rfl)
        · have h2 := h (j : ℕ) (Or.inr rfl)
          rwa [ite_eq_right_iff.mpr (fun h' ↦ absurd h'.symm hne)] at h2
    rw [hpre, h1_set, probReal_univ, one_mul, measureReal_def]
    dsimp only [μpi]
    rw [Measure.infinitePi_pi (fun _ : ℕ ↦ unitUniformMeasure)
        (fun k _ ↦ by split_ifs <;> exact measurableSet_Iic),
      Finset.prod_insert (Finset.notMem_singleton.mpr hne), Finset.prod_singleton]
    simp only [↓reduceIte]
    rw [ite_eq_right_iff.mpr (fun h : (j : ℕ) = (i : ℕ) ↦ absurd h.symm hne),
      ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def, ← hprod_cdf]

/-! ### 3. Counterexamples for Product, FGM, Survival, and AMH Copulas -/

/-- **Failure of (D2) at `γ = 1` for the Product copula** under equal weights
`ω_i = 1 / m(t)` with `m(t) = max 2 ⌊t^{1/2}⌋₊ = O(t^{1/2})`. -/
theorem productCopula_not_satisfiesCondD2_at_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p : ∀ t : ℝ, Fin (max 2 ⌊t ^ (1 / 2 : ℝ)⌋₊) → Ω → ℝ}
    (hC : ∀ᶠ t in atTop, HasPairwiseCopulas P (p t) (fun _ _ ↦ productCopula)) :
    let m : ℝ → ℕ := fun t ↦ max 2 ⌊t ^ (1 / 2 : ℝ)⌋₊
    ¬ SatisfiesCondD2 P 1 m (fun t ↦ uniformCctWeights (m t)) p :=
  condD2_uniform_at_one_of_quadrant_prod hC fun _ _ _ _ _ ha _ hb' ↦
    Or.inl (by rw [productCopula_apply])

/-- **Inhabited counterexample for Product copula (D2) at `γ = 1`**: on `ℕ → ℝ` with
`Measure.infinitePi (fun _ ↦ unitUniformMeasure)`, all pairwise copulas are `productCopula`
yet Condition (D2) fails at `γ = 1` under equal weights. -/
theorem productCopula_uniformWeights_at_one_counterexample :
    let P : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ unitUniformMeasure)
    let m : ℝ → ℕ := fun t ↦ max 2 ⌊t ^ (1 / 2 : ℝ)⌋₊
    let p : ∀ t, Fin (m t) → (ℕ → ℝ) → ℝ := fun _ i ω ↦ ω (i : ℕ)
    (fun t : ℝ ↦ (m t : ℝ)) =O[atTop] (fun t : ℝ ↦ t ^ ((1 : ℝ) / 2)) ∧
      (∀ᶠ t in atTop, IsCctWeights (uniformCctWeights (m t))) ∧
      (∀ t, HasPairwiseCopulas P (p t) (fun _ _ ↦ productCopula)) ∧
      ¬ SatisfiesCondD2 P 1 m (fun t ↦ uniformCctWeights (m t)) p := by
  intro P m p
  have hm2 : ∀ᶠ t in atTop, 2 ≤ m t := Eventually.of_forall fun t ↦ le_max_left _ _
  have hC : ∀ t, HasPairwiseCopulas P (p t) (fun _ _ ↦ productCopula) :=
    fun t ↦ hasPairwiseCopulas_infinitePi_product (m t)
  exact ⟨max_two_floor_rpow_isBigO zero_lt_one, eventually_uniformCctWeights_max_two m hm2, hC,
    productCopula_not_satisfiesCondD2_at_one (Eventually.of_forall hC)⟩

/-- **Failure of (D2) at `γ = 1 / 2` for the Product copula** under general weights
`ω_t = ![1/2, 1/2, 0, ...]`. -/
theorem productCopula_generalWeights_not_satisfiesCondD2_half {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {p : ∀ t : ℝ, Fin (max 2 ⌊t ^ (1 / 4 : ℝ)⌋₊) → Ω → ℝ}
    (hC : ∀ᶠ t in atTop, HasPairwiseCopulas P (p t) (fun _ _ ↦ productCopula)) :
    let m : ℝ → ℕ := fun t ↦ max 2 ⌊t ^ (1 / 4 : ℝ)⌋₊
    let ω : ∀ t, Fin (m t) → ℝ := fun _ j ↦ if (j : ℕ) < 2 then 1 / 2 else 0
    ¬ SatisfiesCondD2 P (1 / 2) m ω p :=
  condD2_generalWeights_half_of_quadrant_prod hC fun _ _ _ _ _ ha _ hb' ↦
    Or.inl (by rw [productCopula_apply])

/-- **Inhabited general-weight counterexample for Product copula (D2) at `γ = 1 / 2`**. -/
theorem productCopula_generalWeights_half_counterexample :
    let P : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ unitUniformMeasure)
    let m : ℝ → ℕ := fun t ↦ max 2 ⌊t ^ (1 / 4 : ℝ)⌋₊
    let ω : ∀ t, Fin (m t) → ℝ := fun _ j ↦ if (j : ℕ) < 2 then 1 / 2 else 0
    let p : ∀ t, Fin (m t) → (ℕ → ℝ) → ℝ := fun _ i ω ↦ ω (i : ℕ)
    (fun t : ℝ ↦ (m t : ℝ)) =O[atTop] (fun t : ℝ ↦ t ^ ((1 / 2 : ℝ) / 2)) ∧
      (∀ t, IsCctWeights (ω t)) ∧
      (∀ t, HasPairwiseCopulas P (p t) (fun _ _ ↦ productCopula)) ∧
      ¬ SatisfiesCondD2 P (1 / 2) m ω p := by
  intro P m ω p
  have hC : ∀ t, HasPairwiseCopulas P (p t) (fun _ _ ↦ productCopula) :=
    fun t ↦ hasPairwiseCopulas_infinitePi_product (m t)
  refine ⟨?_, fun _ ↦ isCctWeights_two_support (le_max_left 2 _), hC,
    productCopula_generalWeights_not_satisfiesCondD2_half (Eventually.of_forall hC)⟩
  exact (max_two_floor_rpow_isBigO (by norm_num : (0 : ℝ) < 1 / 2)).congr
    (fun t ↦ by dsimp only [m]; rw [show (1 / 2 : ℝ) / 2 = 1 / 4 by norm_num]) (fun _ ↦ rfl)

/-- **Failure of (D2) at `γ = 1` for the FGM copula** for nonnegative `θ ∈ [0, 1]`, equal
weights. (For `θ ∈ [-1, 0)`, no joint distribution on `m(t) → ∞` coordinates realizes all pairs
equal to `fgmCopula θ`; see `fgmCopula_uniformWeights_at_one_counterexample`.) -/
theorem fgmCopula_not_satisfiesCondD2_at_one {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p : ∀ t : ℝ, Fin (max 2 ⌊t ^ (1 / 2 : ℝ)⌋₊) → Ω → ℝ}
    (hC : ∀ᶠ t in atTop,
      HasPairwiseCopulas P (p t) (fun _ _ ↦ fgmCopula θ ⟨by linarith [hθ.1], hθ.2⟩)) :
    let m : ℝ → ℕ := fun t ↦ max 2 ⌊t ^ (1 / 2 : ℝ)⌋₊
    ¬ SatisfiesCondD2 P 1 m (fun t ↦ uniformCctWeights (m t)) p :=
  condD2_uniform_at_one_of_quadrant_prod hC fun _ _ _ _ _ ha ha' hb' ↦
    fgmCopula_quadrant_lb ⟨by linarith [hθ.1], hθ.2⟩ ha ha' hb'

/-- **Failure of (D2) at `γ = 1 / 2` for the FGM copula** for nonnegative `θ ∈ [0, 1]` under
`ω_t = ![1/2, 1/2, 0, ...]`. -/
theorem fgmCopula_generalWeights_not_satisfiesCondD2_half {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p : ∀ t : ℝ, Fin (max 2 ⌊t ^ (1 / 4 : ℝ)⌋₊) → Ω → ℝ}
    (hC : ∀ᶠ t in atTop,
      HasPairwiseCopulas P (p t) (fun _ _ ↦ fgmCopula θ ⟨by linarith [hθ.1], hθ.2⟩)) :
    let m : ℝ → ℕ := fun t ↦ max 2 ⌊t ^ (1 / 4 : ℝ)⌋₊
    let ω : ∀ t, Fin (m t) → ℝ := fun _ j ↦ if (j : ℕ) < 2 then 1 / 2 else 0
    ¬ SatisfiesCondD2 P (1 / 2) m ω p :=
  condD2_generalWeights_half_of_quadrant_prod hC fun _ _ _ _ _ ha ha' hb' ↦
    fgmCopula_quadrant_lb ⟨by linarith [hθ.1], hθ.2⟩ ha ha' hb'

/-- Product measure pairing a bivariate copula `C0` on the first two coordinates with i.i.d.
`Unif(0, 1)` tails on `ℕ → ℝ`. -/
abbrev pairWithInfinitePiMeasure (C0 : Copula) : Measure ((ℝ × ℝ) × (ℕ → ℝ)) :=
  C0.measure.prod (Measure.infinitePi fun _ : ℕ ↦ unitUniformMeasure)

/-- Coordinate projection on `(ℝ × ℝ) × (ℕ → ℝ)` extracting `x.1.1`, `x.1.2`, or `x.2 i`. -/
abbrev pairWithInfinitePiCoord (m : ℕ) (i : Fin m) (x : (ℝ × ℝ) × (ℕ → ℝ)) : ℝ :=
  if (i : ℕ) = 0 then x.1.1 else if (i : ℕ) = 1 then x.1.2 else x.2 (i : ℕ)

/-- General weight vector placing `1 / 2` on coordinates `0` and `1` and `0` elsewhere. -/
abbrev twoCoordHalfWeights (m : ℕ) (j : Fin m) : ℝ :=
  if (j : ℕ) < 2 then 1 / 2 else 0

private lemma pairWithInfinitePi_uniformWeights_at_one_counterexample
    (C0 : Copula) (hswap : C0.swap = C0)
    (hlb : ∀ ⦃a a' b' : ℝ⦄ (ha : a ∈ Icc (0 : ℝ) 1) (ha' : a' ∈ Icc (0 : ℝ) 1)
      (hb' : b' ∈ Icc (0 : ℝ) 1),
      a * b' ≤ C0 ⟨a, ha⟩ ⟨b', hb'⟩ ∨
        a' * b' ≤ a' - C0 ⟨a', ha'⟩ ⟨1 - b', ⟨sub_nonneg.mpr hb'.2, sub_le_self 1 hb'.1⟩⟩) :
    let m : ℝ → ℕ := fun t ↦ max 2 ⌊t ^ (1 / 2 : ℝ)⌋₊
    (fun t : ℝ ↦ (m t : ℝ)) =O[atTop] (fun t : ℝ ↦ t ^ ((1 : ℝ) / 2)) ∧
      (∀ᶠ t in atTop, IsCctWeights (uniformCctWeights (m t))) ∧
      (∀ t, HasPairwiseCopulas (pairWithInfinitePiMeasure C0)
        (pairWithInfinitePiCoord (m t))
        (fun i j ↦ if (i : ℕ) < 2 ∧ (j : ℕ) < 2 then C0 else productCopula)) ∧
      ¬ SatisfiesCondD2 (pairWithInfinitePiMeasure C0) 1 m
        (fun t ↦ uniformCctWeights (m t)) (fun t ↦ pairWithInfinitePiCoord (m t)) := by
  intro m
  have hm2 : ∀ᶠ t in atTop, 2 ≤ m t := Eventually.of_forall fun t ↦ le_max_left _ _
  have hC : ∀ t, HasPairwiseCopulas (pairWithInfinitePiMeasure C0)
      (pairWithInfinitePiCoord (m t))
      (fun i j ↦ if (i : ℕ) < 2 ∧ (j : ℕ) < 2 then C0 else productCopula) :=
    fun t ↦ hasPairwiseCopulas_pairWithInfinitePi C0 hswap (m t)
  refine ⟨max_two_floor_rpow_isBigO zero_lt_one, eventually_uniformCctWeights_max_two m hm2,
    hC, ?_⟩
  exact condD2_uniform_at_one_of_quadrant_prod (Eventually.of_forall hC)
    fun t hm a a' b' ha ha' hb' ↦ by
      have h01 : (⟨0, Nat.lt_of_lt_of_le (by norm_num) hm⟩ : Fin (m t)).1 < 2 ∧
          (⟨1, Nat.lt_of_lt_of_le (by norm_num) hm⟩ : Fin (m t)).1 < 2 := by simp
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd h01 h)]
      exact hlb ha ha' hb'

private lemma pairWithInfinitePi_generalWeights_half_counterexample
    (C0 : Copula) (hswap : C0.swap = C0)
    (hlb : ∀ ⦃a a' b' : ℝ⦄ (ha : a ∈ Icc (0 : ℝ) 1) (ha' : a' ∈ Icc (0 : ℝ) 1)
      (hb' : b' ∈ Icc (0 : ℝ) 1),
      a * b' ≤ C0 ⟨a, ha⟩ ⟨b', hb'⟩ ∨
        a' * b' ≤ a' - C0 ⟨a', ha'⟩ ⟨1 - b', ⟨sub_nonneg.mpr hb'.2, sub_le_self 1 hb'.1⟩⟩) :
    let m : ℝ → ℕ := fun t ↦ max 2 ⌊t ^ (1 / 4 : ℝ)⌋₊
    (fun t : ℝ ↦ (m t : ℝ)) =O[atTop] (fun t : ℝ ↦ t ^ ((1 / 2 : ℝ) / 2)) ∧
      (∀ t, IsCctWeights (twoCoordHalfWeights (m t))) ∧
      (∀ t, HasPairwiseCopulas (pairWithInfinitePiMeasure C0)
        (pairWithInfinitePiCoord (m t))
        (fun i j ↦ if (i : ℕ) < 2 ∧ (j : ℕ) < 2 then C0 else productCopula)) ∧
      ¬ SatisfiesCondD2 (pairWithInfinitePiMeasure C0) (1 / 2) m
        (fun t ↦ twoCoordHalfWeights (m t)) (fun t ↦ pairWithInfinitePiCoord (m t)) := by
  intro m
  have hC : ∀ t, HasPairwiseCopulas (pairWithInfinitePiMeasure C0)
      (pairWithInfinitePiCoord (m t))
      (fun i j ↦ if (i : ℕ) < 2 ∧ (j : ℕ) < 2 then C0 else productCopula) :=
    fun t ↦ hasPairwiseCopulas_pairWithInfinitePi C0 hswap (m t)
  refine ⟨?_, fun _ ↦ isCctWeights_two_support (le_max_left 2 _), hC, ?_⟩
  · exact (max_two_floor_rpow_isBigO (by norm_num : (0 : ℝ) < 1 / 2)).congr
      (fun t ↦ by dsimp only [m]; rw [show (1 / 2 : ℝ) / 2 = 1 / 4 by norm_num]) (fun _ ↦ rfl)
  · exact condD2_generalWeights_half_of_quadrant_prod (Eventually.of_forall hC)
      fun t hm a a' b' ha ha' hb' ↦ by
        have h01 : (⟨0, Nat.lt_of_lt_of_le (by norm_num) hm⟩ : Fin (m t)).1 < 2 ∧
            (⟨1, Nat.lt_of_lt_of_le (by norm_num) hm⟩ : Fin (m t)).1 < 2 := by simp
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd h01 h)]
        exact hlb ha ha' hb'

/-- **Inhabited equal-weight counterexample for FGM copula (D2) at `γ = 1`** for every
`θ ∈ [-1, 1]`. -/
theorem fgmCopula_uniformWeights_at_one_counterexample {θ : ℝ} (hθ : θ ∈ Icc (-1 : ℝ) 1) :
    let m : ℝ → ℕ := fun t ↦ max 2 ⌊t ^ (1 / 2 : ℝ)⌋₊
    (fun t : ℝ ↦ (m t : ℝ)) =O[atTop] (fun t : ℝ ↦ t ^ ((1 : ℝ) / 2)) ∧
      (∀ᶠ t in atTop, IsCctWeights (uniformCctWeights (m t))) ∧
      (∀ t, HasPairwiseCopulas (pairWithInfinitePiMeasure (fgmCopula θ hθ))
        (pairWithInfinitePiCoord (m t))
        (fun i j ↦ if (i : ℕ) < 2 ∧ (j : ℕ) < 2 then fgmCopula θ hθ else productCopula)) ∧
      ¬ SatisfiesCondD2 (pairWithInfinitePiMeasure (fgmCopula θ hθ)) 1 m
        (fun t ↦ uniformCctWeights (m t)) (fun t ↦ pairWithInfinitePiCoord (m t)) := by
  refine pairWithInfinitePi_uniformWeights_at_one_counterexample (fgmCopula θ hθ) ?_ ?_
  · ext u v; simp [Copula.swap_apply]; ring
  · exact fun _ _ _ ha ha' hb' ↦ fgmCopula_quadrant_lb hθ ha ha' hb'

/-- **Inhabited general-weight counterexample for FGM copula (D2) at `γ = 1 / 2`** for every
`θ ∈ [-1, 1]`. -/
theorem fgmCopula_generalWeights_half_counterexample {θ : ℝ} (hθ : θ ∈ Icc (-1 : ℝ) 1) :
    let m : ℝ → ℕ := fun t ↦ max 2 ⌊t ^ (1 / 4 : ℝ)⌋₊
    (fun t : ℝ ↦ (m t : ℝ)) =O[atTop] (fun t : ℝ ↦ t ^ ((1 / 2 : ℝ) / 2)) ∧
      (∀ t, IsCctWeights (twoCoordHalfWeights (m t))) ∧
      (∀ t, HasPairwiseCopulas (pairWithInfinitePiMeasure (fgmCopula θ hθ))
        (pairWithInfinitePiCoord (m t))
        (fun i j ↦ if (i : ℕ) < 2 ∧ (j : ℕ) < 2 then fgmCopula θ hθ else productCopula)) ∧
      ¬ SatisfiesCondD2 (pairWithInfinitePiMeasure (fgmCopula θ hθ)) (1 / 2) m
        (fun t ↦ twoCoordHalfWeights (m t)) (fun t ↦ pairWithInfinitePiCoord (m t)) := by
  refine pairWithInfinitePi_generalWeights_half_counterexample (fgmCopula θ hθ) ?_ ?_
  · ext u v; simp [Copula.swap_apply]; ring
  · exact fun _ _ _ ha ha' hb' ↦ fgmCopula_quadrant_lb hθ ha ha' hb'

/-- **Failure of (D2) at `γ = 1` for the Survival (Gumbel–Barnett) copula** in the realizable
mixed-pair family (`survivalGBCopula θ` on pair `(0, 1)` and `productCopula` elsewhere) for all
`θ ∈ [0, 1]`, equal weights. -/
theorem survivalGBCopula_not_satisfiesCondD2_at_one {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p : ∀ t : ℝ, Fin (max 2 ⌊t ^ (1 / 2 : ℝ)⌋₊) → Ω → ℝ}
    (hC : ∀ᶠ t in atTop, HasPairwiseCopulas P (p t)
      (fun i j ↦ if (i : ℕ) < 2 ∧ (j : ℕ) < 2 then survivalGBCopula θ hθ else productCopula)) :
    let m : ℝ → ℕ := fun t ↦ max 2 ⌊t ^ (1 / 2 : ℝ)⌋₊
    ¬ SatisfiesCondD2 P 1 m (fun t ↦ uniformCctWeights (m t)) p :=
  condD2_uniform_at_one_of_quadrant_prod hC fun _ hm _ _ _ _ ha' hb' ↦ by
    have h01 : (⟨0, Nat.lt_of_lt_of_le (by norm_num) hm⟩ : Fin _).1 < 2 ∧
        (⟨1, Nat.lt_of_lt_of_le (by norm_num) hm⟩ : Fin _).1 < 2 := by simp
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd h01 h)]
    exact Or.inr (survivalGBCopula_quadrant_lb hθ ha' hb')

/-- **Failure of (D2) at `γ = 1 / 2` for the Survival copula** in the realizable mixed-pair
family under `ω_t = ![1/2, 1/2, 0, ...]`. -/
theorem survivalGBCopula_generalWeights_not_satisfiesCondD2_half {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p : ∀ t : ℝ, Fin (max 2 ⌊t ^ (1 / 4 : ℝ)⌋₊) → Ω → ℝ}
    (hC : ∀ᶠ t in atTop, HasPairwiseCopulas P (p t)
      (fun i j ↦ if (i : ℕ) < 2 ∧ (j : ℕ) < 2 then survivalGBCopula θ hθ else productCopula)) :
    let m : ℝ → ℕ := fun t ↦ max 2 ⌊t ^ (1 / 4 : ℝ)⌋₊
    let ω : ∀ t, Fin (m t) → ℝ := fun _ j ↦ if (j : ℕ) < 2 then 1 / 2 else 0
    ¬ SatisfiesCondD2 P (1 / 2) m ω p :=
  condD2_generalWeights_half_of_quadrant_prod hC fun _ hm _ _ _ _ ha' hb' ↦ by
    have h01 : (⟨0, Nat.lt_of_lt_of_le (by norm_num) hm⟩ : Fin _).1 < 2 ∧
        (⟨1, Nat.lt_of_lt_of_le (by norm_num) hm⟩ : Fin _).1 < 2 := by simp
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd h01 h)]
    exact Or.inr (survivalGBCopula_quadrant_lb hθ ha' hb')

/-- **Inhabited equal-weight counterexample for Survival copula (D2) at `γ = 1`** for every
`θ ∈ [0, 1]`. -/
theorem survivalGBCopula_uniformWeights_at_one_counterexample {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    let m : ℝ → ℕ := fun t ↦ max 2 ⌊t ^ (1 / 2 : ℝ)⌋₊
    (fun t : ℝ ↦ (m t : ℝ)) =O[atTop] (fun t : ℝ ↦ t ^ ((1 : ℝ) / 2)) ∧
      (∀ᶠ t in atTop, IsCctWeights (uniformCctWeights (m t))) ∧
      (∀ t, HasPairwiseCopulas (pairWithInfinitePiMeasure (survivalGBCopula θ hθ))
        (pairWithInfinitePiCoord (m t))
        (fun i j ↦ if (i : ℕ) < 2 ∧ (j : ℕ) < 2 then survivalGBCopula θ hθ else productCopula)) ∧
      ¬ SatisfiesCondD2 (pairWithInfinitePiMeasure (survivalGBCopula θ hθ)) 1 m
        (fun t ↦ uniformCctWeights (m t)) (fun t ↦ pairWithInfinitePiCoord (m t)) := by
  refine pairWithInfinitePi_uniformWeights_at_one_counterexample (survivalGBCopula θ hθ) ?_ ?_
  · rcases hθ.1.eq_or_lt with rfl | hθ₀
    · rw [survivalGBCopula_zero hθ, Copula.swap_indep]
    · rw [survivalGBCopula_of_pos hθ₀ hθ.2, Copula.swap_gumbelBarnett]
  · exact fun _ _ _ _ ha' hb' ↦ Or.inr (survivalGBCopula_quadrant_lb hθ ha' hb')

/-- **Inhabited general-weight counterexample for Survival copula (D2) at `γ = 1 / 2`** for every
`θ ∈ [0, 1]`. -/
theorem survivalGBCopula_generalWeights_half_counterexample {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    let m : ℝ → ℕ := fun t ↦ max 2 ⌊t ^ (1 / 4 : ℝ)⌋₊
    (fun t : ℝ ↦ (m t : ℝ)) =O[atTop] (fun t : ℝ ↦ t ^ ((1 / 2 : ℝ) / 2)) ∧
      (∀ t, IsCctWeights (twoCoordHalfWeights (m t))) ∧
      (∀ t, HasPairwiseCopulas (pairWithInfinitePiMeasure (survivalGBCopula θ hθ))
        (pairWithInfinitePiCoord (m t))
        (fun i j ↦ if (i : ℕ) < 2 ∧ (j : ℕ) < 2 then survivalGBCopula θ hθ else productCopula)) ∧
      ¬ SatisfiesCondD2 (pairWithInfinitePiMeasure (survivalGBCopula θ hθ)) (1 / 2) m
        (fun t ↦ twoCoordHalfWeights (m t)) (fun t ↦ pairWithInfinitePiCoord (m t)) := by
  refine pairWithInfinitePi_generalWeights_half_counterexample (survivalGBCopula θ hθ) ?_ ?_
  · rcases hθ.1.eq_or_lt with rfl | hθ₀
    · rw [survivalGBCopula_zero hθ, Copula.swap_indep]
    · rw [survivalGBCopula_of_pos hθ₀ hθ.2, Copula.swap_gumbelBarnett]
  · exact fun _ _ _ _ ha' hb' ↦ Or.inr (survivalGBCopula_quadrant_lb hθ ha' hb')

/-- **Failure of (D2) at `γ = 1` for the AMH copula** for nonnegative `θ ∈ [0, 1]`, equal
weights. (For `θ ∈ [-1, 0)`, no joint distribution on `m(t) → ∞` coordinates realizes all pairs
equal to `amhCopula θ`; see `amhCopula_uniformWeights_at_one_counterexample`.) -/
theorem amhCopula_not_satisfiesCondD2_at_one {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p : ∀ t : ℝ, Fin (max 2 ⌊t ^ (1 / 2 : ℝ)⌋₊) → Ω → ℝ}
    (hC : ∀ᶠ t in atTop,
      HasPairwiseCopulas P (p t) (fun _ _ ↦ amhCopula θ ⟨by linarith [hθ.1], hθ.2⟩)) :
    let m : ℝ → ℕ := fun t ↦ max 2 ⌊t ^ (1 / 2 : ℝ)⌋₊
    ¬ SatisfiesCondD2 P 1 m (fun t ↦ uniformCctWeights (m t)) p :=
  condD2_uniform_at_one_of_quadrant_prod hC fun _ _ _ _ _ ha ha' hb' ↦
    amhCopula_quadrant_lb ⟨by linarith [hθ.1], hθ.2⟩ ha ha' hb'

/-- **Failure of (D2) at `γ = 1 / 2` for the AMH copula** for nonnegative `θ ∈ [0, 1]` under
`ω_t = ![1/2, 1/2, 0, ...]`. -/
theorem amhCopula_generalWeights_not_satisfiesCondD2_half {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p : ∀ t : ℝ, Fin (max 2 ⌊t ^ (1 / 4 : ℝ)⌋₊) → Ω → ℝ}
    (hC : ∀ᶠ t in atTop,
      HasPairwiseCopulas P (p t) (fun _ _ ↦ amhCopula θ ⟨by linarith [hθ.1], hθ.2⟩)) :
    let m : ℝ → ℕ := fun t ↦ max 2 ⌊t ^ (1 / 4 : ℝ)⌋₊
    let ω : ∀ t, Fin (m t) → ℝ := fun _ j ↦ if (j : ℕ) < 2 then 1 / 2 else 0
    ¬ SatisfiesCondD2 P (1 / 2) m ω p :=
  condD2_generalWeights_half_of_quadrant_prod hC fun _ _ _ _ _ ha ha' hb' ↦
    amhCopula_quadrant_lb ⟨by linarith [hθ.1], hθ.2⟩ ha ha' hb'

/-- **Inhabited equal-weight counterexample for AMH copula (D2) at `γ = 1`** for every
`θ ∈ [-1, 1]`. -/
theorem amhCopula_uniformWeights_at_one_counterexample {θ : ℝ} (hθ : θ ∈ Icc (-1 : ℝ) 1) :
    let m : ℝ → ℕ := fun t ↦ max 2 ⌊t ^ (1 / 2 : ℝ)⌋₊
    (fun t : ℝ ↦ (m t : ℝ)) =O[atTop] (fun t : ℝ ↦ t ^ ((1 : ℝ) / 2)) ∧
      (∀ᶠ t in atTop, IsCctWeights (uniformCctWeights (m t))) ∧
      (∀ t, HasPairwiseCopulas (pairWithInfinitePiMeasure (amhCopula θ hθ))
        (pairWithInfinitePiCoord (m t))
        (fun i j ↦ if (i : ℕ) < 2 ∧ (j : ℕ) < 2 then amhCopula θ hθ else productCopula)) ∧
      ¬ SatisfiesCondD2 (pairWithInfinitePiMeasure (amhCopula θ hθ)) 1 m
        (fun t ↦ uniformCctWeights (m t)) (fun t ↦ pairWithInfinitePiCoord (m t)) :=
  pairWithInfinitePi_uniformWeights_at_one_counterexample (amhCopula θ hθ) (swap_amhCopula θ hθ)
    fun _ _ _ ha ha' hb' ↦ amhCopula_quadrant_lb hθ ha ha' hb'

/-- **Failure of (D2) at `θ = 1` for the AMH copula** for every `γ ∈ (0, 1]` under equal
weights. -/
theorem amhCopula_one_not_satisfiesCondD2 {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p : ∀ t : ℝ, Fin (max 2 ⌊t ^ (γ / 2)⌋₊) → Ω → ℝ}
    (hC : ∀ᶠ t in atTop, HasPairwiseCopulas P (p t)
      (fun _ _ ↦ amhCopula 1 ⟨by norm_num, le_rfl⟩)) :
    let m : ℝ → ℕ := fun t ↦ max 2 ⌊t ^ (γ / 2)⌋₊
    ¬ SatisfiesCondD2 P γ m (fun t ↦ uniformCctWeights (m t)) p := by
  intro m
  have hm2 : ∀ᶠ t in atTop, 2 ≤ m t := Eventually.of_forall fun t ↦ le_max_left _ _
  refine condD2_refute_from_quadrant_event hm2 hC (eventually_uniformCctWeights_max_two m hm2)
    (tendsto_max_two_floor_div_t hγ0 hγ1) (hc := zero_lt_one)
    fun δ hδ_pos hδ_zero hδt ↦ ?_
  have hrpow_gt : ∀ᶠ t : ℝ in atTop, 2 * π < t ^ γ :=
    (tendsto_rpow_atTop hγ0).eventually (eventually_gt_atTop (2 * π))
  filter_upwards [eventually_gt_atTop (1 : ℝ), hrpow_gt,
    ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hδt).eventually
      (Iic_mem_nhds zero_lt_one)] with
    t ht1 hpow ht_div ht hδ hδ1 hmt ha ha' hb'
  have hm_ne : ((m t : ℕ) : ℝ) ≠ 0 := by positivity
  have ha_eq : (uniformCctWeights (m t) ⟨0, by omega⟩ / π) * ((m t : ℝ) / t) = 1 / (π * t) := by
    simp [uniformCctWeights_apply]; field_simp [hm_ne, pi_ne_zero, ht.ne']
  have hb_eq : (uniformCctWeights (m t) ⟨1, by omega⟩ / π) * ((m t : ℝ) / (δ t * t)) =
      1 / (π * (δ t * t)) := by
    simp [uniformCctWeights_apply]; field_simp [hm_ne, pi_ne_zero, hδ.ne', ht.ne']
  have hdt1 : 1 ≤ δ t * t := (div_le_one (mul_pos hδ ht)).mp ht_div
  have hpi1 : (1 : ℝ) ≤ π := by linarith [Real.pi_gt_three]
  have hb_le1 : (uniformCctWeights (m t) ⟨1, by omega⟩ / π) * ((m t : ℝ) / (δ t * t)) ≤ 1 := by
    rw [hb_eq]; exact div_le_one_of_le₀ (by nlinarith) (by positivity)
  have hb'_eq : min ((uniformCctWeights (m t) ⟨1, by omega⟩ / π) * ((m t : ℝ) / (δ t * t))) 1 =
      1 / (π * (δ t * t)) := (min_eq_left hb_le1).trans hb_eq
  left
  set a := 1 / (π * t)
  set b := 1 / (π * (δ t * t))
  have ha_pos : 0 < a := by positivity
  have ha_lt1 : a < 1 := by dsimp only [a]; rw [div_lt_one (by positivity)]; nlinarith
  have ha_le_b : a ≤ b :=
    div_le_div_of_nonneg_left zero_le_one (by positivity)
      (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left ht.le hδ1) pi_pos.le)
  have hb_pos : 0 < b := ha_pos.trans_le ha_le_b
  have hb_le1' : b ≤ 1 := by rw [← hb'_eq]; exact hb'.2
  have hden_pos : 0 < 1 - 1 * (1 - a) * (1 - b) := by nlinarith
  have hden_le : 1 - 1 * (1 - a) * (1 - b) ≤ a + b := by nlinarith
  let h1_icc : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  have hval : 1 / (2 * π * t) ≤
      amhCopula 1 h1_icc ⟨_, ha⟩ ⟨_, hb'⟩ := by
    rw [amhCopula_apply 1 h1_icc]; dsimp only
    rw [ha_eq, hb'_eq]
    have h1 : a * b / (a + b) ≤ a * b / (1 - 1 * (1 - a) * (1 - b)) :=
      div_le_div_of_nonneg_left (mul_nonneg ha_pos.le hb_pos.le) hden_pos hden_le
    have h2 : a / 2 ≤ a * b / (a + b) := by
      rw [div_le_div_iff₀ zero_lt_two (by positivity)]; nlinarith
    have h3 : 1 / (2 * π * t) = a / 2 := by dsimp only [a]; ring
    linarith
  have hlt : 1 * (1 / t ^ (1 + γ)) < 1 / (2 * π * t) := by
    rw [one_mul, Real.rpow_add ht, Real.rpow_one]
    have heq : 1 / (t * t ^ γ) < 1 / (2 * π * t) ↔ 2 * π * t < t * t ^ γ :=
      div_lt_div_iff₀ (mul_pos ht (Real.rpow_pos_of_pos ht _)) (by positivity) |>.trans (by simp)
    rw [heq]; simpa [mul_comm] using mul_lt_mul_of_pos_right hpow ht
  exact hlt.trans_le hval

/-- **Inhabited general-weight counterexample for AMH copula (D2) at `γ = 1 / 2`** for every
`θ ∈ [-1, 1]`. -/
theorem amhCopula_generalWeights_half_counterexample {θ : ℝ} (hθ : θ ∈ Icc (-1 : ℝ) 1) :
    let m : ℝ → ℕ := fun t ↦ max 2 ⌊t ^ (1 / 4 : ℝ)⌋₊
    (fun t : ℝ ↦ (m t : ℝ)) =O[atTop] (fun t : ℝ ↦ t ^ ((1 / 2 : ℝ) / 2)) ∧
      (∀ t, IsCctWeights (twoCoordHalfWeights (m t))) ∧
      (∀ t, HasPairwiseCopulas (pairWithInfinitePiMeasure (amhCopula θ hθ))
        (pairWithInfinitePiCoord (m t))
        (fun i j ↦ if (i : ℕ) < 2 ∧ (j : ℕ) < 2 then amhCopula θ hθ else productCopula)) ∧
      ¬ SatisfiesCondD2 (pairWithInfinitePiMeasure (amhCopula θ hθ)) (1 / 2) m
        (fun t ↦ twoCoordHalfWeights (m t)) (fun t ↦ pairWithInfinitePiCoord (m t)) :=
  pairWithInfinitePi_generalWeights_half_counterexample (amhCopula θ hθ) (swap_amhCopula θ hθ)
    fun _ _ _ ha ha' hb' ↦ amhCopula_quadrant_lb hθ ha ha' hb'

end Papers.arxiv_2107_06040

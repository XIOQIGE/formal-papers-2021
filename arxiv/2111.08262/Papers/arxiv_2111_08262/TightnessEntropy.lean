module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Christandl, Omar Fawzi, Hoang Ta,
   Jeroen Zuiddam, "Larger Corner-Free Sets from Combinatorial Degenerations", arXiv:2111.08262,
   https://arxiv.org/abs/2111.08262, DOI: https://doi.org/10.4230/LIPIcs.ITCS.2022.48. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.SourceCoding
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2111_08262.InducedMatchings

import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Topology.Order.Compact
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Tight Sets, Marginal Entropy Toolkit, and Theorem 31 Upper Bound

This module formalizes Section 3.3 (L1872-1905) of Christandl, Fawzi, Ta, and Zuiddam
(`arXiv:2111.08262v1`): Strassen's tight sets (`\label{Tighttensor}`), discrete base-2 Shannon
entropy tools for finite distributions (uniform distributions on finsets, support-injective
pushforwards, coordinate subadditivity via Gibbs' inequality, and concavity under finite averages),
compactness attainment of the maximum minimum-marginal-entropy objective over probability
distributions supported on a finite nonempty set, and the upper bound direction of Theorem 31
(`\label{thm:tight}`), proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2111.08262».IsTightPi`, `Papers.«arxiv-2111.08262».IsTightSet`,
  `Papers.«arxiv-2111.08262».eq_of_mem_of_isTightSet`: Definition 30 (`\label{Tighttensor}`) and
  the coordinate-determination property of tight sets.
* `Papers.«arxiv-2111.08262».uniformFinsetPMF`,
  `Papers.«arxiv-2111.08262».pmfEntropyBase_le_logb_card_support`,
  `Papers.«arxiv-2111.08262».pmfEntropyBase_uniform_finset`,
  `Papers.«arxiv-2111.08262».pmfEntropyBase_map_injective`,
  `Papers.«arxiv-2111.08262».pmfEntropyBase_le_sum_marginals`,
  `Papers.«arxiv-2111.08262».avgPMF`, `Papers.«arxiv-2111.08262».pmfEntropyBase_avg_le`:
  entropy toolkit for finite `PMF`s.
* `Papers.«arxiv-2111.08262».minMarginalEntropyPow`,
  `Papers.«arxiv-2111.08262».exists_max_minMarginalEntropyPow`,
  `Papers.«arxiv-2111.08262».exists_eq_sSup_minMarginalEntropyPow`: marginal-entropy objective and
  compactness attainment over distributions supported on `Φ`.
* `Papers.«arxiv-2111.08262».rpow_inducedMatchingNum_supportPow_le_max_entropy`,
  `Papers.«arxiv-2111.08262».asympInducedMatchingNum_le_max_entropy`: upper bound of Theorem 31
  (`\label{thm:tight}`).

## Source correspondence

* `larger-corner-free-sets-itcs-arxiv.tex`, Section 3.3 (L1872-1905):
  Definition 30 (`\label{Tighttensor}`, L1877-1883) and upper bound of Theorem 31
  (`\label{thm:tight}`, L1896-1902).

-/

public section

namespace Papers.arxiv_2111_08262

open scoped BigOperators ENNReal

/-! ### Definition 30: Tight sets -/

/-- A subset `Φ` of a finite Cartesian product `∀ i : Fin k, I i` is tight if there exist
injective maps `u i : I i → ℤ` such that `∑ i, u i (a i) = 0` for all `a ∈ Φ`. -/
def IsTightPi {k : ℕ} {I : Fin k → Type*} (Φ : Set (∀ i, I i)) : Prop :=
  ∃ u : ∀ i : Fin k, I i → ℤ,
    (∀ i, Function.Injective (u i)) ∧ ∀ a ∈ Φ, ∑ i : Fin k, u i (a i) = 0

/-- Definitional unfolding of `IsTightPi`. -/
lemma isTightPi_def {k : ℕ} {I : Fin k → Type*} (Φ : Set (∀ i, I i)) :
    IsTightPi Φ =
      (∃ u : ∀ i : Fin k, I i → ℤ,
        (∀ i, Function.Injective (u i)) ∧ ∀ a ∈ Φ, ∑ i : Fin k, u i (a i) = 0) := by
  rfl

/-- Equivalence characterization of `IsTightPi`. -/
@[simp]
lemma isTightPi_iff {k : ℕ} {I : Fin k → Type*} {Φ : Set (∀ i, I i)} :
    IsTightPi Φ ↔
      ∃ u : ∀ i : Fin k, I i → ℤ,
        (∀ i, Function.Injective (u i)) ∧ ∀ a ∈ Φ, ∑ i : Fin k, u i (a i) = 0 := by
  rfl

/-- A subset `Φ ⊆ Fin k → V` is tight if it satisfies `IsTightPi Φ`. -/
def IsTightSet {k : ℕ} {V : Type*} (Φ : Set (Fin k → V)) : Prop :=
  IsTightPi Φ

/-- Definitional unfolding of `IsTightSet`. -/
lemma isTightSet_def {k : ℕ} {V : Type*} (Φ : Set (Fin k → V)) :
    IsTightSet Φ = IsTightPi Φ := by
  rfl

/-- Equivalence characterization of `IsTightSet`. -/
@[simp]
lemma isTightSet_iff {k : ℕ} {V : Type*} {Φ : Set (Fin k → V)} :
    IsTightSet Φ ↔
      ∃ u : Fin k → V → ℤ,
        (∀ i, Function.Injective (u i)) ∧ ∀ a ∈ Φ, ∑ i : Fin k, u i (a i) = 0 := by
  rfl

/-- In a tight subset `Φ` of a finite product, any `k - 1` coordinates uniquely determine the
remaining coordinate. -/
theorem eq_of_mem_of_isTightPi {k : ℕ} {I : Fin k → Type*} {Φ : Set (∀ i, I i)}
    (hΦ : IsTightPi Φ) {a b : ∀ i, I i} (ha : a ∈ Φ) (hb : b ∈ Φ) (i₀ : Fin k)
    (heq : ∀ i : Fin k, i ≠ i₀ → a i = b i) : a i₀ = b i₀ := by
  classical
  rcases isTightPi_iff.mp hΦ with ⟨u, hinj, hsum⟩
  have ha0 : u i₀ (a i₀) + ∑ i ∈ Finset.univ.erase i₀, u i (a i) = 0 := by
    rw [Finset.add_sum_erase Finset.univ (fun i ↦ u i (a i)) (Finset.mem_univ i₀)]
    exact hsum a ha
  have hb0 : u i₀ (b i₀) + ∑ i ∈ Finset.univ.erase i₀, u i (b i) = 0 := by
    rw [Finset.add_sum_erase Finset.univ (fun i ↦ u i (b i)) (Finset.mem_univ i₀)]
    exact hsum b hb
  have hrest : ∑ i ∈ Finset.univ.erase i₀, u i (a i) =
      ∑ i ∈ Finset.univ.erase i₀, u i (b i) :=
    Finset.sum_congr rfl fun i hi ↦ by
      rw [heq i (Finset.mem_erase.mp hi).1]
  exact hinj i₀ (by linarith)

/-- In a tight set `Φ ⊆ Fin k → V`, two tuples in `Φ` agreeing off `i₀` also agree at `i₀`. -/
theorem eq_of_mem_of_isTightSet {k : ℕ} {V : Type*} {Φ : Set (Fin k → V)}
    (hΦ : IsTightSet Φ) {a b : Fin k → V} (ha : a ∈ Φ) (hb : b ∈ Φ) (i₀ : Fin k)
    (heq : ∀ i : Fin k, i ≠ i₀ → a i = b i) : a i₀ = b i₀ :=
  eq_of_mem_of_isTightPi (isTightSet_def Φ ▸ hΦ) ha hb i₀ heq

/-- In a tight set `Φ ⊆ Fin k → V`, two tuples in `Φ` agreeing off `i₀` are equal. -/
theorem eq_tuple_of_mem_of_isTightSet {k : ℕ} {V : Type*} {Φ : Set (Fin k → V)}
    (hΦ : IsTightSet Φ) {a b : Fin k → V} (ha : a ∈ Φ) (hb : b ∈ Φ) (i₀ : Fin k)
    (heq : ∀ i : Fin k, i ≠ i₀ → a i = b i) : a = b :=
  funext fun i ↦ by
    by_cases hi : i = i₀
    · subst hi; exact eq_of_mem_of_isTightSet hΦ ha hb i heq
    · exact heq i hi

/-! ### Entropy toolkit for finite probability mass functions -/

/-- The uniform probability mass function on a finite nonempty subset `D : Finset X`. -/
noncomputable def uniformFinsetPMF {X : Type*} (D : Finset X) (hD : D.Nonempty) : PMF X :=
  PMF.ofFinset ((D : Set X).indicator fun _ ↦ (D.card : ℝ≥0∞)⁻¹) D
    (by
      rw [Finset.sum_congr rfl fun x hx ↦ Set.indicator_of_mem (Finset.mem_coe.mpr hx) _,
        Finset.sum_const, nsmul_eq_mul,
        ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hD.card_ne_zero) (ENNReal.natCast_ne_top _)])
    (fun x hx ↦ Set.indicator_of_notMem (Finset.mem_coe.not.mpr hx) _)

/-- Definitional unfolding of `uniformFinsetPMF`. -/
lemma uniformFinsetPMF_def {X : Type*} (D : Finset X) (hD : D.Nonempty) :
    uniformFinsetPMF D hD =
      PMF.ofFinset ((D : Set X).indicator fun _ ↦ (D.card : ℝ≥0∞)⁻¹) D
        (by
          rw [Finset.sum_congr rfl fun x hx ↦ Set.indicator_of_mem (Finset.mem_coe.mpr hx) _,
            Finset.sum_const, nsmul_eq_mul,
            ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hD.card_ne_zero)
              (ENNReal.natCast_ne_top _)])
        (fun x hx ↦ Set.indicator_of_notMem (Finset.mem_coe.not.mpr hx) _) := by
  rfl

/-- Pointwise mass of `uniformFinsetPMF D hD`. -/
@[simp]
lemma uniformFinsetPMF_apply {X : Type*} {D : Finset X} (hD : D.Nonempty) (x : X) :
    uniformFinsetPMF D hD x = (D : Set X).indicator (fun _ ↦ (D.card : ℝ≥0∞)⁻¹) x := by
  rfl

/-- Inside `D`, `uniformFinsetPMF D hD` assigns mass `(D.card : ℝ≥0∞)⁻¹`. -/
lemma uniformFinsetPMF_apply_of_mem {X : Type*} {D : Finset X} (hD : D.Nonempty) {x : X}
    (hx : x ∈ D) : uniformFinsetPMF D hD x = (D.card : ℝ≥0∞)⁻¹ := by
  rw [uniformFinsetPMF_apply]
  exact Set.indicator_of_mem (Finset.mem_coe.mpr hx) _

/-- Outside `D`, `uniformFinsetPMF D hD` assigns mass `0`. -/
lemma uniformFinsetPMF_apply_of_notMem {X : Type*} {D : Finset X} (hD : D.Nonempty) {x : X}
    (hx : x ∉ D) : uniformFinsetPMF D hD x = 0 := by
  rw [uniformFinsetPMF_apply]
  exact Set.indicator_of_notMem (Finset.mem_coe.not.mpr hx) _

/-- The support of `uniformFinsetPMF D hD` is `(D : Set X)`. -/
@[simp]
lemma support_uniformFinsetPMF {X : Type*} {D : Finset X} (hD : D.Nonempty) :
    (uniformFinsetPMF D hD).support = (D : Set X) := by
  ext x
  by_cases hx : x ∈ D <;> simp [hx, ENNReal.natCast_ne_top]

/-- The base-`B` Shannon entropy of a `PMF` on a finite type is at most `log_B |supp P|`. -/
theorem pmfEntropyBase_le_logb_card_support {X : Type*} [Fintype X] (B : ℕ) (P : PMF X) :
    InformationTheory.pmfEntropyBase B P ≤ Real.logb B (P.support.ncard : ℝ) := by
  classical
  rw [InformationTheory.pmfEntropyBase_def, Real.logb]
  rcases Nat.lt_trichotomy B 1 with hB0 | rfl | hB1
  · have hB : B = 0 := by omega
    subst hB; simp
  · simp
  · have hlogB_pos : 0 < Real.log (B : ℝ) :=
      Real.log_pos (by exact_mod_cast hB1)
    refine div_le_div_of_nonneg_right ?_ hlogB_pos.le
    let S : Finset X := P.support.toFinset
    have hSne : S.Nonempty := by
      obtain ⟨x₀, hx₀⟩ := P.support_nonempty
      exact ⟨x₀, Set.mem_toFinset.mpr hx₀⟩
    have hS_card_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hSne.card_pos
    have hS_ncard : S.card = P.support.ncard := by
      rw [← Set.ncard_coe_finset S, Set.coe_toFinset]
    have hw0 : ∀ x ∈ S, 0 ≤ (S.card : ℝ)⁻¹ := fun _ _ ↦ inv_nonneg.mpr hS_card_pos.le
    have hw1 : ∑ _ ∈ S, (S.card : ℝ)⁻¹ = 1 := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hS_card_pos.ne']
    have hz : ∀ x ∈ S, (P x).toReal ∈ Set.Ici (0 : ℝ) := fun _ _ ↦ ENNReal.toReal_nonneg
    have hjensen := Real.concaveOn_negMulLog.le_map_sum hw0 hw1 hz
    have hsum_neg : ∑ x : X, Real.negMulLog (P x).toReal =
        ∑ x ∈ S, Real.negMulLog (P x).toReal := by
      refine (Finset.sum_subset (Finset.subset_univ S) fun x _ hx ↦ ?_).symm
      have hPx : P x = 0 := by
        simpa [S, PMF.mem_support_iff] using hx
      simp [hPx]
    have hsum_prob : ∑ x ∈ S, (P x).toReal = 1 := by
      rw [← P.sum_toReal_eq_one]
      refine Finset.sum_subset (Finset.subset_univ S) fun x _ hx ↦ ?_
      have hPx : P x = 0 := by
        simpa [S, PMF.mem_support_iff] using hx
      simp [hPx]
    have h_avg_p : ∑ x ∈ S, (S.card : ℝ)⁻¹ • (P x).toReal = (S.card : ℝ)⁻¹ := by
      simp_rw [smul_eq_mul, ← Finset.mul_sum, hsum_prob, mul_one]
    have h_avg_ent : ∑ x ∈ S, (S.card : ℝ)⁻¹ • Real.negMulLog (P x).toReal =
        (S.card : ℝ)⁻¹ * ∑ x ∈ S, Real.negMulLog (P x).toReal := by
      simp_rw [smul_eq_mul, ← Finset.mul_sum]
    rw [h_avg_ent, h_avg_p, Real.negMulLog_def] at hjensen
    dsimp only at hjensen
    rw [Real.log_inv] at hjensen
    have hmul : (S.card : ℝ)⁻¹ * ∑ x : X, Real.negMulLog (P x).toReal ≤
        (S.card : ℝ)⁻¹ * Real.log (S.card : ℝ) := by
      rw [hsum_neg]
      exact hjensen.trans_eq (by ring)
    have hle := le_of_mul_le_mul_left hmul (inv_pos.mpr hS_card_pos)
    rwa [← hS_ncard]

/-- The base-`B` Shannon entropy of a `PMF` on a finite type is at most `log_B |X|`. -/
theorem pmfEntropyBase_le_logb_card {X : Type*} [Fintype X] (B : ℕ) (P : PMF X) :
    InformationTheory.pmfEntropyBase B P ≤ Real.logb B (Fintype.card X : ℝ) := by
  refine (pmfEntropyBase_le_logb_card_support B P).trans ?_
  rcases Nat.lt_trichotomy B 1 with hB0 | rfl | hB1
  · have hB : B = 0 := by omega
    subst hB; simp
  · simp
  · have hB_gt1 : (1 : ℝ) < (B : ℝ) := by exact_mod_cast hB1
    have hpos : (0 : ℝ) < (P.support.ncard : ℝ) := by
      exact_mod_cast (Set.ncard_pos (Set.toFinite P.support)).mpr P.support_nonempty
    have hle : (P.support.ncard : ℝ) ≤ (Fintype.card X : ℝ) := by
      exact_mod_cast (Set.ncard_le_card P.support).trans_eq Nat.card_eq_fintype_card
    exact Real.logb_le_logb_of_le hB_gt1 hpos hle

/-- The base-2 Shannon entropy of the uniform distribution on a nonempty `D : Finset X` is
`log_2 |D|`. -/
theorem pmfEntropyBase_uniform_finset {X : Type*} [Fintype X] (D : Finset X) (hD : D.Nonempty) :
    InformationTheory.pmfEntropyBase 2 (uniformFinsetPMF D hD) = Real.logb 2 (D.card : ℝ) := by
  classical
  rw [InformationTheory.pmfEntropyBase_def, Real.logb]
  congr 1
  have hterm : ∀ x : X,
      Real.negMulLog ((uniformFinsetPMF D hD x).toReal) =
        if x ∈ D then Real.negMulLog ((D.card : ℝ)⁻¹) else 0 := fun x ↦ by
    by_cases hx : x ∈ D
    · simp [uniformFinsetPMF_apply_of_mem hD hx, hx]
    · simp [uniformFinsetPMF_apply_of_notMem hD hx, hx]
  simp_rw [hterm, ← Finset.sum_filter, Finset.filter_univ_mem, Finset.sum_const, nsmul_eq_mul,
    Real.negMulLog_def, Real.log_inv]
  have hDpos : (D.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr hD.card_pos).ne'
  field_simp [hDpos]

/-- Pushing forward a `PMF` along a function injective on its support preserves base-`D`
Shannon entropy. -/
theorem pmfEntropyBase_map_injective {X Y : Type*} [Fintype X] [Fintype Y] (D : ℕ)
    {P : PMF X} {f : X → Y} (hf : Set.InjOn f P.support) :
    InformationTheory.pmfEntropyBase D (P.map f) = InformationTheory.pmfEntropyBase D P := by
  classical
  rw [InformationTheory.pmfEntropyBase_def, InformationTheory.pmfEntropyBase_def]
  congr 1
  let S : Finset X := P.support.toFinset
  have hmap_eq : ∀ x ∈ S, P.map f (f x) = P x := fun x hx ↦ by
    have hx_supp : x ∈ P.support := Set.mem_toFinset.mp hx
    rw [PMF.map_apply, tsum_eq_single x]
    · simp
    · intro a hax
      by_cases hfa : f x = f a
      · have ha_not : a ∉ P.support := fun ha_supp ↦ hax (hf ha_supp hx_supp hfa.symm)
        rw [PMF.mem_support_iff, not_not] at ha_not
        simp [ha_not]
      · simp [hfa]
  have hsum_Y : ∑ y : Y, Real.negMulLog ((P.map f y).toReal) =
      ∑ y ∈ S.image f, Real.negMulLog ((P.map f y).toReal) := by
    refine (Finset.sum_subset (Finset.subset_univ (S.image f)) fun y _ hy ↦ ?_).symm
    have hy_not : y ∉ (P.map f).support := by
      rw [PMF.support_map]
      rintro ⟨x, hx, rfl⟩
      exact hy (Finset.mem_image_of_mem f (Set.mem_toFinset.mpr hx))
    rw [PMF.mem_support_iff, not_not] at hy_not
    simp [hy_not]
  have hsum_X : ∑ x : X, Real.negMulLog (P x).toReal =
      ∑ x ∈ S, Real.negMulLog (P x).toReal := by
    refine (Finset.sum_subset (Finset.subset_univ S) fun x _ hx ↦ ?_).symm
    have hx_not : x ∉ P.support := by simpa [S] using hx
    rw [PMF.mem_support_iff, not_not] at hx_not
    simp [hx_not]
  rw [hsum_Y, hsum_X, Finset.sum_image (fun x₁ hx₁ x₂ hx₂ ↦
    hf (Set.mem_toFinset.mp hx₁) (Set.mem_toFinset.mp hx₂))]
  exact Finset.sum_congr rfl fun x hx ↦ by rw [hmap_eq x hx]

/-- Subadditivity of base-2 Shannon entropy across finite coordinates (`Fin n → V`). -/
theorem pmfEntropyBase_le_sum_marginals {V : Type*} [Fintype V] (n : ℕ)
    (R : PMF (Fin n → V)) :
    InformationTheory.pmfEntropyBase 2 R ≤
      ∑ j : Fin n, InformationTheory.pmfEntropyBase 2 (R.map fun f ↦ f j) := by
  classical
  let M : Fin n → PMF V := fun j ↦ R.map fun f ↦ f j
  let p : (Fin n → V) → ℝ := fun f ↦ (R f).toReal
  let q : (Fin n → V) → ℝ := fun f ↦ (PMF.pi M f).toReal
  have hp0 : ∀ f, 0 ≤ p f := fun _ ↦ ENNReal.toReal_nonneg
  have hq0 : ∀ f, 0 ≤ q f := fun _ ↦ ENNReal.toReal_nonneg
  have hp_sum : ∑ f, p f = 1 := R.sum_toReal_eq_one
  have hq_sum : ∑ f, q f = 1 := (PMF.pi M).sum_toReal_eq_one
  have hq_prod : ∀ f, q f = ∏ j : Fin n, (M j (f j)).toReal := fun f ↦ by
    simp [q, PMF.pi_apply, ENNReal.toReal_prod]
  have hM_ne : ∀ f, p f ≠ 0 → ∀ j : Fin n, (M j (f j)).toReal ≠ 0 := fun f hpf j ↦ by
    have hRf : R f ≠ 0 := fun h ↦ hpf (by simp [p, h])
    have hfj_supp : f j ∈ (M j).support :=
      (PMF.mem_support_map_iff _ R (f j)).mpr ⟨f, (R.mem_support_iff f).mpr hRf, rfl⟩
    have hMj_ne : M j (f j) ≠ 0 := (PMF.mem_support_iff _ (f j)).mp hfj_supp
    exact (ENNReal.toReal_pos hMj_ne ((M j).apply_ne_top _)).ne'
  have hpoint : ∀ f : Fin n → V,
      p f - q f ≤ -Real.negMulLog (p f) - ∑ j : Fin n, p f * Real.log ((M j (f j)).toReal) := by
    intro f
    by_cases hpf : p f = 0
    · simp only [hpf, zero_sub, Real.negMulLog_zero, neg_zero, zero_mul, Finset.sum_const_zero,
        sub_zero]
      linarith [hq0 f]
    · have hpf_pos : 0 < p f := lt_of_le_of_ne (hp0 f) (Ne.symm hpf)
      have hMj_ne := hM_ne f hpf
      have hq_pos : 0 < q f := by
        rw [hq_prod]
        exact Finset.prod_pos fun j _ ↦
          lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm (hMj_ne j))
      have hlog := Real.self_sub_one_le_mul_log (div_nonneg hpf_pos.le hq_pos.le)
      have hmul := mul_le_mul_of_nonneg_left hlog hq_pos.le
      have h1 : q f * (p f / q f - 1) = p f - q f := by field_simp [hq_pos.ne']
      have h2 : q f * ((p f / q f) * Real.log (p f / q f)) =
          p f * Real.log (p f) - p f * Real.log (q f) := by
        rw [Real.log_div hpf_pos.ne' hq_pos.ne']
        field_simp [hq_pos.ne']
      have hlog_q : Real.log (q f) = ∑ j : Fin n, Real.log ((M j (f j)).toReal) := by
        rw [hq_prod, Real.log_prod fun j _ ↦ hMj_ne j]
      rw [h1, h2, hlog_q, Finset.mul_sum] at hmul
      rw [Real.negMulLog_def]
      linarith
  have hsum_ineq : ∑ f : Fin n → V, (p f - q f) ≤
      ∑ f : Fin n → V,
        (-Real.negMulLog (p f) - ∑ j : Fin n, p f * Real.log ((M j (f j)).toReal)) :=
    Finset.sum_le_sum fun f _ ↦ hpoint f
  rw [Finset.sum_sub_distrib, hp_sum, hq_sum, sub_self,
    Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.sum_comm] at hsum_ineq
  have hmarg : ∀ j : Fin n,
      ∑ f : Fin n → V, p f * Real.log ((M j (f j)).toReal) =
        -∑ v : V, Real.negMulLog ((M j v).toReal) := fun j ↦ by
    have hsplit : ∑ f : Fin n → V, p f * Real.log ((M j (f j)).toReal) =
        ∑ v : V, (∑ f ∈ Finset.univ.filter (fun f ↦ f j = v), p f) *
          Real.log ((M j v).toReal) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun f : Fin n → V ↦ f j)
        (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun f hf ↦ ?_
      rw [(Finset.mem_filter.mp hf).2]
    have hMv : ∀ v : V,
        (∑ f ∈ Finset.univ.filter (fun f ↦ f j = v), p f) = (M j v).toReal := fun v ↦ by
      have hM_eq : M j v = ∑ f ∈ Finset.univ.filter (fun f ↦ f j = v), R f := by
        rw [PMF.map_apply, tsum_fintype, ← Finset.sum_filter]
        refine Finset.sum_congr (by ext f; simp [eq_comm]) fun _ _ ↦ rfl
      rw [hM_eq, ENNReal.toReal_sum fun f _ ↦ R.apply_ne_top f]
    simp_rw [hsplit, hMv, Real.negMulLog_def, neg_mul, Finset.sum_neg_distrib, neg_neg]
  simp_rw [hmarg, Finset.sum_neg_distrib, sub_neg_eq_add] at hsum_ineq
  have hsum_le : ∑ f : Fin n → V, Real.negMulLog (R f).toReal ≤
      ∑ j : Fin n, ∑ v : V, Real.negMulLog ((M j v).toReal) := by
    change ∑ f : Fin n → V, Real.negMulLog (p f) ≤
      ∑ j : Fin n, ∑ v : V, Real.negMulLog ((M j v).toReal)
    linarith
  have hlog2_pos : 0 < Real.log ((2 : ℕ) : ℝ) := Real.log_pos (by norm_num)
  simpa only [InformationTheory.pmfEntropyBase_def, ← Finset.sum_div] using
    div_le_div_of_nonneg_right hsum_le hlog2_pos.le

/-- Uniform average of a nonempty finite family `Q : ι → PMF X`. -/
noncomputable def avgPMF {ι X : Type*} [Fintype ι] [Nonempty ι] (Q : ι → PMF X) : PMF X :=
  ⟨fun x ↦ (Fintype.card ι : ℝ≥0∞)⁻¹ * ∑ j : ι, Q j x,
    CompleteLattice.summable.hasSum_iff.2 <| by
      rw [ENNReal.tsum_mul_left, Summable.tsum_finsetSum (fun _ _ ↦ CompleteLattice.summable)]
      simp_rw [PMF.tsum_coe, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
        (ENNReal.natCast_ne_top _)⟩

/-- Definitional unfolding of `avgPMF`. -/
lemma avgPMF_def {ι X : Type*} [Fintype ι] [Nonempty ι] (Q : ι → PMF X) :
    (avgPMF Q : X → ℝ≥0∞) = fun x ↦ (Fintype.card ι : ℝ≥0∞)⁻¹ * ∑ j : ι, Q j x := by
  rfl

/-- Pointwise mass of `avgPMF Q`. -/
@[simp]
lemma avgPMF_apply {ι X : Type*} [Fintype ι] [Nonempty ι] (Q : ι → PMF X) (x : X) :
    avgPMF Q x = (Fintype.card ι : ℝ≥0∞)⁻¹ * ∑ j : ι, Q j x := by
  rfl

/-- Real-valued pointwise mass of `avgPMF Q`. -/
lemma toReal_avgPMF_apply {ι X : Type*} [Fintype ι] [Nonempty ι] (Q : ι → PMF X) (x : X) :
    (avgPMF Q x).toReal = (Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, (Q j x).toReal := by
  rw [avgPMF_apply, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_sum fun j _ ↦ (Q j).apply_ne_top x]

/-- The support of `avgPMF Q` is contained in `Φ` whenever every `(Q j).support ⊆ Φ`. -/
lemma avgPMF_support_subset {ι X : Type*} [Fintype ι] [Nonempty ι] {Q : ι → PMF X} {Φ : Set X}
    (hQ : ∀ j : ι, (Q j).support ⊆ Φ) : (avgPMF Q).support ⊆ Φ := by
  intro x hx
  rw [PMF.mem_support_iff, avgPMF_apply, mul_ne_zero_iff] at hx
  obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx.2
  exact hQ j ((PMF.mem_support_iff (Q j) x).mpr hj)

/-- Mapping `avgPMF Q` along `f : X → Y` commutes with taking the average. -/
lemma avgPMF_map {ι X Y : Type*} [Fintype ι] [Nonempty ι] (Q : ι → PMF X) (f : X → Y) :
    (avgPMF Q).map f = avgPMF fun j : ι ↦ (Q j).map f := by
  classical
  ext y
  rw [PMF.map_apply, avgPMF_apply]
  simp_rw [avgPMF_apply, PMF.map_apply]
  have hite : ∀ x : X,
      (if y = f x then (Fintype.card ι : ℝ≥0∞)⁻¹ * ∑ j : ι, Q j x else 0) =
        (Fintype.card ι : ℝ≥0∞)⁻¹ * ∑ j : ι, (if y = f x then Q j x else 0) := fun x ↦ by
    split_ifs <;> simp
  simp_rw [hite, ENNReal.tsum_mul_left,
    Summable.tsum_finsetSum (fun _ _ ↦ CompleteLattice.summable)]

/-- Concavity of base-2 Shannon entropy under finite uniform mixtures `avgPMF Q`. -/
theorem pmfEntropyBase_avg_le {ι X : Type*} [Fintype ι] [Nonempty ι] [Fintype X]
    (Q : ι → PMF X) :
    (Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, InformationTheory.pmfEntropyBase 2 (Q j) ≤
      InformationTheory.pmfEntropyBase 2 (avgPMF Q) := by
  have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hw0 : ∀ j ∈ (Finset.univ : Finset ι), 0 ≤ (Fintype.card ι : ℝ)⁻¹ :=
    fun _ _ ↦ inv_nonneg.mpr hcard_pos.le
  have hw1 : ∑ _ ∈ (Finset.univ : Finset ι), (Fintype.card ι : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hcard_pos.ne']
  have hpt : ∀ x : X,
      (Fintype.card ι : ℝ)⁻¹ * ∑ j : ι, Real.negMulLog (Q j x).toReal ≤
        Real.negMulLog (avgPMF Q x).toReal := fun x ↦ by
    have hj := Real.concaveOn_negMulLog.le_map_sum hw0 hw1
      (fun j _ ↦ ENNReal.toReal_nonneg (a := Q j x))
    rw [Finset.mul_sum]
    refine hj.trans_eq ?_
    simp_rw [smul_eq_mul, ← Finset.mul_sum, toReal_avgPMF_apply]
  have hsum := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) ↦ hpt x
  rw [← Finset.mul_sum, Finset.sum_comm] at hsum
  have hlog2_pos : 0 < Real.log ((2 : ℕ) : ℝ) := Real.log_pos (by norm_num)
  have hdiv := div_le_div_of_nonneg_right hsum hlog2_pos.le
  rw [mul_div_assoc] at hdiv
  simpa only [InformationTheory.pmfEntropyBase_def, Finset.mul_sum, ← Finset.sum_div] using hdiv

/-! ### Marginal entropy objective and compactness attainment -/

/-- The objective `\min_{i \in [k]} 2^{H(P_i)}` for `P : PMF (Fin k → V)` (`1 ≤ k`). -/
noncomputable def minMarginalEntropyPow {k : ℕ} (hk : 1 ≤ k) {V : Type*} [Fintype V]
    (P : PMF (Fin k → V)) : ℝ :=
  Finset.univ.inf' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ fun i : Fin k ↦
    (2 : ℝ) ^ InformationTheory.pmfEntropyBase 2 (P.map fun e ↦ e i)

/-- Definitional unfolding of `minMarginalEntropyPow`. -/
lemma minMarginalEntropyPow_def {k : ℕ} (hk : 1 ≤ k) {V : Type*} [Fintype V]
    (P : PMF (Fin k → V)) :
    minMarginalEntropyPow hk P =
      Finset.univ.inf' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ fun i : Fin k ↦
        (2 : ℝ) ^ InformationTheory.pmfEntropyBase 2 (P.map fun e ↦ e i) := by
  rfl

/-- `minMarginalEntropyPow hk P` is at least `1`. -/
theorem one_le_minMarginalEntropyPow {k : ℕ} (hk : 1 ≤ k) {V : Type*} [Fintype V]
    (P : PMF (Fin k → V)) : 1 ≤ minMarginalEntropyPow hk P := by
  rw [minMarginalEntropyPow_def]
  refine Finset.le_inf' _ _ fun i _ ↦ ?_
  simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
    (InformationTheory.pmfEntropyBase_nonneg 2 (P.map fun e ↦ e i))

/-- `minMarginalEntropyPow hk P` is nonnegative. -/
theorem minMarginalEntropyPow_nonneg {k : ℕ} (hk : 1 ≤ k) {V : Type*} [Fintype V]
    (P : PMF (Fin k → V)) : 0 ≤ minMarginalEntropyPow hk P :=
  zero_le_one.trans (one_le_minMarginalEntropyPow hk P)

/-- Coordinate upper bound on `minMarginalEntropyPow hk P`. -/
lemma minMarginalEntropyPow_le {k : ℕ} (hk : 1 ≤ k) {V : Type*} [Fintype V]
    (P : PMF (Fin k → V)) (i : Fin k) :
    minMarginalEntropyPow hk P ≤
      (2 : ℝ) ^ InformationTheory.pmfEntropyBase 2 (P.map fun e ↦ e i) :=
  Finset.inf'_le _ (Finset.mem_univ i)

/-- Lower bound criterion for `minMarginalEntropyPow hk P`. -/
lemma le_minMarginalEntropyPow {k : ℕ} (hk : 1 ≤ k) {V : Type*} [Fintype V]
    {P : PMF (Fin k → V)} {r : ℝ}
    (hr : ∀ i : Fin k, r ≤ (2 : ℝ) ^ InformationTheory.pmfEntropyBase 2 (P.map fun e ↦ e i)) :
    r ≤ minMarginalEntropyPow hk P :=
  Finset.le_inf' _ _ fun i _ ↦ hr i

/-- Upper bound `minMarginalEntropyPow hk P ≤ |V|`. -/
theorem minMarginalEntropyPow_le_card {k : ℕ} (hk : 1 ≤ k) {V : Type*} [Fintype V]
    (P : PMF (Fin k → V)) : minMarginalEntropyPow hk P ≤ (Fintype.card V : ℝ) := by
  let i₀ : Fin k := ⟨0, hk⟩
  let Q : PMF V := P.map fun e ↦ e i₀
  have hV_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by
    obtain ⟨v, _⟩ := Q.support_nonempty
    exact Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨v⟩)
  refine (minMarginalEntropyPow_le hk P i₀).trans ?_
  calc
    (2 : ℝ) ^ InformationTheory.pmfEntropyBase 2 Q
      ≤ (2 : ℝ) ^ Real.logb 2 (Fintype.card V : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (pmfEntropyBase_le_logb_card 2 Q)
    _ = (Fintype.card V : ℝ) := Real.rpow_logb (by norm_num) (by norm_num) hV_pos

private noncomputable def marginalRealEntropy {k : ℕ} {V : Type*} [Fintype V]
    (p : (Fin k → V) → ℝ) (i : Fin k) : ℝ :=
  by classical
    exact (∑ v : V, Real.negMulLog (∑ e : Fin k → V with e i = v, p e)) / Real.log 2

private noncomputable def minMarginalRealObj {k : ℕ} (hk : 1 ≤ k) {V : Type*} [Fintype V]
    (p : (Fin k → V) → ℝ) : ℝ :=
  Finset.univ.inf' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ fun i : Fin k ↦
    (2 : ℝ) ^ marginalRealEntropy p i

private lemma continuous_minMarginalRealObj {k : ℕ} (hk : 1 ≤ k) {V : Type*} [Fintype V] :
    Continuous (minMarginalRealObj hk (V := V)) := by
  classical
  have hm : ∀ i : Fin k, Continuous fun p : (Fin k → V) → ℝ ↦
      (2 : ℝ) ^ marginalRealEntropy p i := fun i ↦ by
    have hent : Continuous fun p : (Fin k → V) → ℝ ↦ marginalRealEntropy p i := by
      unfold marginalRealEntropy
      refine Continuous.div_const (continuous_finsetSum _ fun v _ ↦ ?_) _
      exact Real.continuous_negMulLog.comp
        (continuous_finsetSum _ fun e _ ↦ continuous_apply e)
    exact Continuous.rpow continuous_const hent fun _ ↦ Or.inl (by norm_num)
  unfold minMarginalRealObj
  exact Continuous.finset_inf'_apply ⟨⟨0, hk⟩, Finset.mem_univ _⟩ fun i _ ↦ hm i

private lemma minMarginalEntropyPow_eq_obj {k : ℕ} (hk : 1 ≤ k) {V : Type*} [Fintype V]
    (P : PMF (Fin k → V)) :
    minMarginalEntropyPow hk P = minMarginalRealObj hk (fun e ↦ (P e).toReal) := by
  classical
  rw [minMarginalEntropyPow_def]
  unfold minMarginalRealObj
  congr 1; funext i
  congr 1
  rw [InformationTheory.pmfEntropyBase_def]
  unfold marginalRealEntropy
  congr 1
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  congr 1
  have hmap : P.map (fun e : Fin k → V ↦ e i) v =
      ∑ e ∈ Finset.univ.filter (fun e : Fin k → V ↦ e i = v), P e := by
    rw [PMF.map_apply, tsum_fintype, ← Finset.sum_filter]
    refine Finset.sum_congr (by ext e; simp [eq_comm]) fun _ _ ↦ rfl
  rw [hmap, ENNReal.toReal_sum fun e _ ↦ P.apply_ne_top e]

/-- Compactness attainment: on any nonempty `Φ : Set (Fin k → V)` (`1 ≤ k`, `[Fintype V]`),
`minMarginalEntropyPow hk` attains its maximum over distributions `P` with `P.support ⊆ Φ`. -/
theorem exists_max_minMarginalEntropyPow {k : ℕ} (hk : 1 ≤ k) {V : Type*} [Fintype V]
    {Φ : Set (Fin k → V)} (hΦ : Φ.Nonempty) :
    ∃ P : PMF (Fin k → V), P.support ⊆ Φ ∧
      ∀ Q : PMF (Fin k → V), Q.support ⊆ Φ →
        minMarginalEntropyPow hk Q ≤ minMarginalEntropyPow hk P := by
  classical
  let S : Set ((Fin k → V) → ℝ) :=
    {p | (∀ e, 0 ≤ p e) ∧ (∀ e ∉ Φ, p e = 0) ∧ ∑ e, p e = 1}
  obtain ⟨e₀, he₀⟩ := hΦ
  have hS_ne : S.Nonempty := by
    refine ⟨fun e ↦ if e = e₀ then 1 else 0, fun e ↦ by dsimp only; split_ifs <;> norm_num,
      fun e he ↦ ?_, by simp⟩
    have hne : e ≠ e₀ := fun h ↦ he (h ▸ he₀)
    simp [hne]
  have hS_closed : IsClosed S := by
    have hS_eq : S = (⋂ e : Fin k → V, {p : (Fin k → V) → ℝ | 0 ≤ p e}) ∩
        ((⋂ e : Fin k → V, ⋂ (_ : e ∉ Φ), {p : (Fin k → V) → ℝ | p e = 0}) ∩
          {p : (Fin k → V) → ℝ | ∑ e, p e = 1}) := by
      ext p; simp [S]
    rw [hS_eq]
    refine IsClosed.inter (isClosed_iInter fun e ↦ isClosed_le continuous_const
      (continuous_apply e)) (IsClosed.inter (isClosed_iInter fun e ↦ isClosed_iInter fun _ ↦
        isClosed_eq (continuous_apply e) continuous_const)
      (isClosed_eq (continuous_finsetSum _ fun e _ ↦ continuous_apply e) continuous_const))
  have hS_sub : S ⊆ Metric.closedBall 0 1 := fun p hp ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro e
    rw [Real.norm_of_nonneg (hp.1 e)]
    calc
      p e ≤ ∑ e', p e' := Finset.single_le_sum (fun e' _ ↦ hp.1 e') (Finset.mem_univ e)
      _ = 1 := hp.2.2
  have hS_compact : IsCompact S := (isCompact_closedBall 0 1).of_isClosed_subset hS_closed hS_sub
  obtain ⟨p₀, hp₀_mem, hp₀_max⟩ :=
    hS_compact.exists_isMaxOn hS_ne (continuous_minMarginalRealObj hk).continuousOn
  have hp₀_sum_enn : ∑ e : Fin k → V, ENNReal.ofReal (p₀ e) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg fun e _ ↦ hp₀_mem.1 e, hp₀_mem.2.2, ENNReal.ofReal_one]
  let P₀ : PMF (Fin k → V) := PMF.ofFintype (fun e ↦ ENNReal.ofReal (p₀ e)) hp₀_sum_enn
  have hP₀_toReal : (fun e ↦ (P₀ e).toReal) = p₀ :=
    funext fun e ↦ ENNReal.toReal_ofReal (hp₀_mem.1 e)
  have hP₀_supp : P₀.support ⊆ Φ := fun e he ↦ by
    by_contra heΦ
    rw [PMF.mem_support_iff] at he
    have h0 : p₀ e = 0 := hp₀_mem.2.1 e heΦ
    exact he (by simp [P₀, h0])
  refine ⟨P₀, hP₀_supp, fun Q hQ ↦ ?_⟩
  let q : (Fin k → V) → ℝ := fun e ↦ (Q e).toReal
  have hq_mem : q ∈ S := by
    refine ⟨fun _ ↦ ENNReal.toReal_nonneg, fun e he ↦ ?_, Q.sum_toReal_eq_one⟩
    have he_not : e ∉ Q.support := fun h ↦ he (hQ h)
    rw [PMF.mem_support_iff, not_not] at he_not
    simp [q, he_not]
  rw [minMarginalEntropyPow_eq_obj hk Q, minMarginalEntropyPow_eq_obj hk P₀, hP₀_toReal]
  exact hp₀_max hq_mem

/-- Boundedness above of `{val | ∃ P, P.support ⊆ Φ ∧ val = minMarginalEntropyPow hk P}`. -/
lemma bddAbove_minMarginalEntropyPow {k : ℕ} (hk : 1 ≤ k) {V : Type*} [Fintype V]
    (Φ : Set (Fin k → V)) :
    BddAbove {val : ℝ | ∃ P : PMF (Fin k → V), P.support ⊆ Φ ∧ val = minMarginalEntropyPow hk P} :=
  ⟨Fintype.card V, by
    rintro _ ⟨P, _, rfl⟩
    exact minMarginalEntropyPow_le_card hk P⟩

/-- Every distribution `Q` supported on `Φ` has `minMarginalEntropyPow hk Q` at most the
supremum over distributions supported on `Φ`. -/
lemma minMarginalEntropyPow_le_sSup {k : ℕ} (hk : 1 ≤ k) {V : Type*} [Fintype V]
    {Φ : Set (Fin k → V)} {Q : PMF (Fin k → V)} (hQ : Q.support ⊆ Φ) :
    minMarginalEntropyPow hk Q ≤
      sSup {val : ℝ | ∃ P : PMF (Fin k → V), P.support ⊆ Φ ∧ val = minMarginalEntropyPow hk P} :=
  le_csSup (bddAbove_minMarginalEntropyPow hk Φ) ⟨Q, hQ, rfl⟩

/-- Attainment of the `sSup` in the marginal entropy optimization over nonempty `Φ`. -/
theorem exists_eq_sSup_minMarginalEntropyPow {k : ℕ} (hk : 1 ≤ k) {V : Type*} [Fintype V]
    {Φ : Set (Fin k → V)} (hΦ : Φ.Nonempty) :
    ∃ P : PMF (Fin k → V), P.support ⊆ Φ ∧
      minMarginalEntropyPow hk P =
        sSup {val : ℝ | ∃ Q : PMF (Fin k → V),
          Q.support ⊆ Φ ∧ val = minMarginalEntropyPow hk Q} := by
  obtain ⟨P, hP_supp, hP_max⟩ := exists_max_minMarginalEntropyPow hk hΦ
  refine ⟨P, hP_supp, le_antisymm (minMarginalEntropyPow_le_sSup hk hP_supp) ?_⟩
  refine csSup_le ⟨minMarginalEntropyPow hk P, P, hP_supp, rfl⟩ ?_
  rintro _ ⟨Q, hQ_supp, rfl⟩
  exact hP_max Q hQ_supp

/-! ### Theorem 31 upper bound -/

/-- Upper bound for every finite power `n ≥ 1` on the `n`-th root of `inducedMatchingNum` of
`supportPow Φ n`, holding for arbitrary nonempty `Φ : Set (Fin k → V)` (`1 ≤ k`) without
requiring tightness. -/
theorem rpow_inducedMatchingNum_supportPow_le_max_entropy {k : ℕ} (hk : 1 ≤ k) {V : Type*}
    [Fintype V] {Φ : Set (Fin k → V)} (hΦ : Φ.Nonempty) {n : ℕ} (hn : 1 ≤ n) :
    (inducedMatchingNum (supportPow Φ n) : ℝ) ^ (1 / (n : ℝ)) ≤
      sSup {val : ℝ | ∃ P : PMF (Fin k → V), P.support ⊆ Φ ∧ val = minMarginalEntropyPow hk P} := by
  obtain ⟨D, hDcard, hD⟩ :=
    exists_isInducedMatching_card_eq_inducedMatchingNum hk (supportPow Φ n)
  obtain ⟨hD_match, _⟩ := isInducedMatching_iff.mp hD
  obtain ⟨hD_sub, hD_diff⟩ := isTupleMatching_iff.mp hD_match
  rw [← hDcard]
  rcases D.eq_empty_or_nonempty with rfl | hDne
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    rw [Finset.card_empty, Nat.cast_zero, Real.zero_rpow (one_div_ne_zero hn_pos.ne')]
    obtain ⟨a, ha⟩ := hΦ
    have ha_supp : (PMF.pure a).support ⊆ Φ := by
      simp [PMF.support_pure, ha]
    exact (minMarginalEntropyPow_nonneg hk (PMF.pure a)).trans
      (minMarginalEntropyPow_le_sSup hk ha_supp)
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    let Q : PMF (Fin k → Fin n → V) := uniformFinsetPMF D hDne
    let Qj : Fin n → PMF (Fin k → V) := fun j ↦ Q.map fun x i ↦ x i j
    let P : PMF (Fin k → V) := avgPMF Qj
    have hP_supp : P.support ⊆ Φ := by
      refine avgPMF_support_subset fun j y hy ↦ ?_
      rw [PMF.mem_support_iff] at hy
      have hy_supp : y ∈ (Qj j).support := (PMF.mem_support_iff _ y).mpr hy
      rw [PMF.support_map] at hy_supp
      obtain ⟨x, hxQ, rfl⟩ := hy_supp
      rw [support_uniformFinsetPMF hDne] at hxQ
      exact (mem_supportPow_iff.mp (hD_sub hxQ)) j
    refine (le_minMarginalEntropyPow hk fun i ↦ ?_).trans
      (minMarginalEntropyPow_le_sSup hk hP_supp)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hD_pos : (0 : ℝ) < (D.card : ℝ) := Nat.cast_pos.mpr hDne.card_pos
    have hinj : Set.InjOn (fun x : Fin k → Fin n → V ↦ x i) Q.support := by
      rw [support_uniformFinsetPMF hDne]
      intro x₁ hx₁ x₂ hx₂ heq
      by_contra hne
      exact hD_diff x₁ hx₁ x₂ hx₂ hne i heq
    have hlog_eq : Real.logb 2 (D.card : ℝ) =
        InformationTheory.pmfEntropyBase 2 (Q.map fun x : Fin k → Fin n → V ↦ x i) := by
      rw [pmfEntropyBase_map_injective 2 hinj, pmfEntropyBase_uniform_finset D hDne]
    have hsub : InformationTheory.pmfEntropyBase 2 (Q.map fun x : Fin k → Fin n → V ↦ x i) ≤
        ∑ j : Fin n, InformationTheory.pmfEntropyBase 2
          ((Q.map fun x : Fin k → Fin n → V ↦ x i).map fun f ↦ f j) :=
      pmfEntropyBase_le_sum_marginals n (Q.map fun x : Fin k → Fin n → V ↦ x i)
    have hmap_comm : ∀ j : Fin n,
        (Q.map fun x : Fin k → Fin n → V ↦ x i).map (fun f ↦ f j) =
          (Qj j).map (fun e ↦ e i) := fun j ↦ by
      rw [PMF.map_comp, PMF.map_comp]
      rfl
    have hP_marg : P.map (fun e ↦ e i) = avgPMF fun j : Fin n ↦ (Qj j).map (fun e ↦ e i) :=
      avgPMF_map Qj fun e ↦ e i
    have hconc : (n : ℝ)⁻¹ * ∑ j : Fin n,
        InformationTheory.pmfEntropyBase 2 ((Qj j).map fun e ↦ e i) ≤
          InformationTheory.pmfEntropyBase 2 (P.map fun e ↦ e i) := by
      rw [hP_marg]
      simpa [Fintype.card_fin] using pmfEntropyBase_avg_le fun j : Fin n ↦ (Qj j).map fun e ↦ e i
    have hlog_le : Real.logb 2 (D.card : ℝ) / (n : ℝ) ≤
        InformationTheory.pmfEntropyBase 2 (P.map fun e ↦ e i) := by
      rw [hlog_eq]
      have hsum_le : InformationTheory.pmfEntropyBase 2 (Q.map fun x : Fin k → Fin n → V ↦ x i) ≤
          (n : ℝ) * InformationTheory.pmfEntropyBase 2 (P.map fun e ↦ e i) := by
        calc
          InformationTheory.pmfEntropyBase 2 (Q.map fun x : Fin k → Fin n → V ↦ x i)
            ≤ ∑ j : Fin n, InformationTheory.pmfEntropyBase 2 ((Qj j).map fun e ↦ e i) := by
              simpa [hmap_comm] using hsub
          _ ≤ (n : ℝ) * InformationTheory.pmfEntropyBase 2 (P.map fun e ↦ e i) := by
              have hmul := mul_le_mul_of_nonneg_left hconc hn_pos.le
              rwa [← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul] at hmul
      exact (div_le_iff₀ hn_pos).mpr (by linarith)
    calc
      (D.card : ℝ) ^ (1 / (n : ℝ))
        = ((2 : ℝ) ^ Real.logb 2 (D.card : ℝ)) ^ (1 / (n : ℝ)) := by
          rw [Real.rpow_logb (by norm_num) (by norm_num) hD_pos]
      _ = (2 : ℝ) ^ (Real.logb 2 (D.card : ℝ) / (n : ℝ)) := by
          rw [← Real.rpow_mul (by norm_num), mul_one_div]
      _ ≤ (2 : ℝ) ^ InformationTheory.pmfEntropyBase 2 (P.map fun e ↦ e i) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hlog_le

/-- Marginal-entropy upper bound on the asymptotic induced matching number: for any nonempty
`Φ : Set (Fin k → V)` (`1 ≤ k`, `[Fintype V]`), `asympInducedMatchingNum Φ` is at most
`\sup_{P : \mathrm{supp}(P) \subseteq \Phi} \min_{i \in [k]} 2^{H(P_i)}`. -/
theorem asympInducedMatchingNum_le_max_entropy {k : ℕ} (hk : 1 ≤ k) {V : Type*} [Fintype V]
    {Φ : Set (Fin k → V)} (hΦ : Φ.Nonempty) :
    asympInducedMatchingNum Φ ≤
      sSup {val : ℝ | ∃ P : PMF (Fin k → V), P.support ⊆ Φ ∧ val = minMarginalEntropyPow hk P} := by
  have : Nonempty {n : ℕ // 1 ≤ n} := ⟨⟨1, le_rfl⟩⟩
  rw [asympInducedMatchingNum_def]
  exact ciSup_le fun ⟨n, hn⟩ ↦ rpow_inducedMatchingNum_supportPow_le_max_entropy hk hΦ hn

end Papers.arxiv_2111_08262

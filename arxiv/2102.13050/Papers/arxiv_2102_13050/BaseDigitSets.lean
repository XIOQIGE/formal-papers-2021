module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Machiel van Frankenhuijsen, Clayton Moore
   Williams, "The Fractal Dimension of Product Sets", arXiv:2102.13050 (v2),
   https://arxiv.org/abs/2102.13050. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.OfDigits
public import Papers.arxiv_2102_13050.ProductDimension

import TauCeti.Analysis.Real.OfDigits

/-!
# Base-`d` Digit-Support Sets, Sumset Decomposition, and Freedom Densities

Formalizes the digit-support sets `baseSet d S ⊆ [0, 1] ⊆ EuclideanSpace ℝ (Fin 1)`, the sumset
identity `baseSet d S + baseSet d Sᶜ = [0, 1]`, the freedom-count function `freedomCount S m`,
two-sided ball and cube covering-number bounds, and exact upper, lower, standard, and Hausdorff
dimension formulas in terms of `freedomCount S m / m` from Section 4 and Section 4.1 of Machiel van
Frankenhuijsen and Clayton Moore Williams, *The Fractal Dimension of Product Sets*
(arXiv:2102.13050v2).

## Main declarations

* `baseSet`, `isBounded_baseSet`, `nonempty_baseSet`,
  `exists_ofDigits_add_eq_of_mem_Icc`, `baseSet_sum_real_eq_Icc`,
  `baseSet_sum_eq_unitInterval`, `hasMinkowskiDim_baseSet_sum`,
  `minkowskiDim_baseSet_sum`
* `freedomCount`, `freedomCount_eq_card_filter`, `freedomCount_add_compl`,
  `ballCoverNumber_baseSet_bounds`, `cubeCoverNumber_baseSet_bounds`,
  `abs_minkowskiLogRatio_baseSet_sub_le`
* `upperMinkowskiDim_baseSet`, `lowerMinkowskiDim_baseSet`,
  `hasMinkowskiDim_baseSet_iff`, `lowerMinkowskiDim_baseSet_eq_zero_of_subseq`,
  `dimH_baseSet_eq_zero_of_subseq`, `upperMinkowskiDim_baseSet_eq_one_of_subseq`

## Source correspondence

* `main.tex` (arXiv:2102.13050v2):
  - Section 4 (`\label{sets not product summable section}`, lines 401–436):
    `baseSet`, `freedomCount`, `freedomCount_add_compl`,
    `ballCoverNumber_baseSet_bounds`, `cubeCoverNumber_baseSet_bounds`,
    `abs_minkowskiLogRatio_baseSet_sub_le`, `upperMinkowskiDim_baseSet`,
    `lowerMinkowskiDim_baseSet`, `hasMinkowskiDim_baseSet_iff`
  - Section 4.1 (`\label{minkgeqhaus}`, lines 437–461):
    `baseSet_sum_eq_unitInterval`, `minkowskiDim_baseSet_sum`,
    `lowerMinkowskiDim_baseSet_eq_zero_of_subseq`, `dimH_baseSet_eq_zero_of_subseq`,
    `upperMinkowskiDim_baseSet_eq_one_of_subseq`
-/

@[expose] public section

namespace Papers.arxiv_2102_13050

open Bornology Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

/-! ### Base-`d` Digit-Support Sets, Sumset Identity, and Degrees of Freedom -/

section BaseSetAndFreedom

/-- Subset of `EuclideanSpace ℝ (Fin 1)` consisting of points whose `0`-indexed base-`d` expansion
`Real.ofDigits a` vanishes at every digit index outside `S`. -/
def baseSet (d : ℕ) (S : Set ℕ) : Set (EuclideanSpace ℝ (Fin 1)) :=
  {x | ∃ a : ℕ → Fin d, (∀ i, i ∉ S → (a i : ℕ) = 0) ∧
    x = WithLp.toLp 2 (fun _ ↦ Real.ofDigits a)}

/-- Definitional unfolding of `baseSet`. -/
theorem baseSet_def (d : ℕ) (S : Set ℕ) :
    baseSet d S = {x | ∃ a : ℕ → Fin d, (∀ i, i ∉ S → (a i : ℕ) = 0) ∧
      x = WithLp.toLp 2 (fun _ ↦ Real.ofDigits a)} := rfl

@[simp, grind =]
theorem mem_baseSet_iff {d : ℕ} {S : Set ℕ} {x : EuclideanSpace ℝ (Fin 1)} :
    x ∈ baseSet d S ↔ ∃ a : ℕ → Fin d, (∀ i, i ∉ S → (a i : ℕ) = 0) ∧
      x = WithLp.toLp 2 (fun _ ↦ Real.ofDigits a) := Iff.rfl

@[simp]
theorem baseSet_zero (S : Set ℕ) : baseSet 0 S = ∅ := by
  ext x; simp only [mem_baseSet_iff, mem_empty_iff_false, iff_false]
  rintro ⟨a, -, -⟩; exact Fin.elim0 (a 0)

/-- Every element of `baseSet d S` lies in the embedded unit interval `[0, 1] ⊆ ℝ¹`. -/
theorem baseSet_subset_unitInterval (d : ℕ) (S : Set ℕ) :
    baseSet d S ⊆ {x : EuclideanSpace ℝ (Fin 1) | x.ofLp 0 ∈ Set.Icc (0 : ℝ) 1} := by
  rintro x ⟨a, -, rfl⟩; exact ⟨Real.ofDigits_nonneg a, Real.ofDigits_le_one a⟩

private lemma isBounded_unitInterval_fin_one :
    Bornology.IsBounded {x : EuclideanSpace ℝ (Fin 1) | x.ofLp 0 ∈ Set.Icc (0 : ℝ) 1} := by
  refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 1)))
    (r := 1)).subset fun x hx ↦ ?_
  rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_one.mpr ?_
  simp only [Fin.sum_univ_one, Real.norm_of_nonneg hx.1]; nlinarith [hx.1, hx.2]

/-- `baseSet d S` is bounded in `EuclideanSpace ℝ (Fin 1)`. -/
theorem isBounded_baseSet (d : ℕ) (S : Set ℕ) : Bornology.IsBounded (baseSet d S) :=
  isBounded_unitInterval_fin_one.subset (baseSet_subset_unitInterval d S)

/-- For `0 < d`, the origin belongs to `baseSet d S`. -/
theorem zero_mem_baseSet {d : ℕ} (hd : 0 < d) (S : Set ℕ) :
    (0 : EuclideanSpace ℝ (Fin 1)) ∈ baseSet d S := by
  have hne : NeZero d := ⟨hd.ne'⟩
  refine ⟨fun _ ↦ (0 : Fin d), fun _ _ ↦ rfl, ?_⟩
  apply WithLp.ofLp_injective 2; ext i; exact (Real.ofDigits_const_zero (b := d)).symm

/-- For `0 < d`, `baseSet d S` is nonempty. -/
theorem nonempty_baseSet {d : ℕ} (hd : 0 < d) (S : Set ℕ) : (baseSet d S).Nonempty :=
  ⟨0, zero_mem_baseSet hd S⟩

/-- Every `z ∈ [0, 1]` decomposes in base `d ≥ 2` as `Real.ofDigits a + Real.ofDigits b = z` with
`a` supported on `S` and `b` supported on `Sᶜ`. -/
theorem exists_ofDigits_add_eq_of_mem_Icc {d : ℕ} (hd : 2 ≤ d) (S : Set ℕ) {z : ℝ}
    (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    ∃ a b : ℕ → Fin d, (∀ i, i ∉ S → (a i : ℕ) = 0) ∧ (∀ i, i ∈ S → (b i : ℕ) = 0) ∧
      Real.ofDigits a + Real.ofDigits b = z := by
  classical
  obtain ⟨c, -, rfl⟩ := Real.ofDigits_SurjOn (by omega : 1 < d) hz
  let z0 : Fin d := ⟨0, by omega⟩
  let a : ℕ → Fin d := fun i ↦ if i ∈ S then c i else z0
  let b : ℕ → Fin d := fun i ↦ if i ∈ S then z0 else c i
  refine ⟨a, b, fun i hi ↦ by simp [a, z0, hi], fun i hi ↦ by simp [b, z0, hi], ?_⟩
  simp only [Real.ofDigits]
  rw [← Summable.tsum_add Real.summable_ofDigitsTerm Real.summable_ofDigitsTerm]
  exact tsum_congr fun i ↦ by by_cases hi : i ∈ S <;> simp [Real.ofDigitsTerm, a, b, z0, hi]

/-- Coordinatewise sumset identity `{x₀ + y₀ | x ∈ baseSet d S, y ∈ baseSet d Sᶜ} = [0, 1]` for
`2 ≤ d` and any `S : Set ℕ`. -/
theorem baseSet_sum_real_eq_Icc {d : ℕ} (hd : 2 ≤ d) (S : Set ℕ) :
    {z : ℝ | ∃ x ∈ baseSet d S, ∃ y ∈ baseSet d Sᶜ, x.ofLp 0 + y.ofLp 0 = z} =
      Set.Icc (0 : ℝ) 1 := by
  ext z; constructor
  · rintro ⟨x, ⟨a, ha, rfl⟩, y, ⟨b, hb, rfl⟩, rfl⟩
    let c : ℕ → Fin d := fun i ↦ ⟨(a i : ℕ) + (b i : ℕ), by
      by_cases hi : i ∈ S
      · have hb0 := hb i (by simp [hi]); omega
      · have ha0 := ha i hi; omega⟩
    have hsum : Real.ofDigits a + Real.ofDigits b = Real.ofDigits c := by
      simp only [Real.ofDigits]
      rw [← Summable.tsum_add Real.summable_ofDigitsTerm Real.summable_ofDigitsTerm]
      exact tsum_congr fun i ↦ by simp only [Real.ofDigitsTerm, c, Nat.cast_add]; ring
    change Real.ofDigits a + Real.ofDigits b ∈ Set.Icc (0 : ℝ) 1
    rw [hsum]; exact ⟨Real.ofDigits_nonneg c, Real.ofDigits_le_one c⟩
  · intro hz
    obtain ⟨a, b, ha, hb, hab⟩ := exists_ofDigits_add_eq_of_mem_Icc hd S hz
    exact ⟨WithLp.toLp 2 (fun _ ↦ Real.ofDigits a), ⟨a, ha, rfl⟩,
      WithLp.toLp 2 (fun _ ↦ Real.ofDigits b),
      ⟨b, fun i hi ↦ hb i (Set.notMem_compl_iff.mp hi), rfl⟩, hab⟩

/-- Embedded sumset identity `{x + y | x ∈ baseSet d S, y ∈ baseSet d Sᶜ} = [0, 1] ⊆ ℝ¹` for
`2 ≤ d` and any `S : Set ℕ`. -/
theorem baseSet_sum_eq_unitInterval {d : ℕ} (hd : 2 ≤ d) (S : Set ℕ) :
    {z : EuclideanSpace ℝ (Fin 1) | ∃ x ∈ baseSet d S, ∃ y ∈ baseSet d Sᶜ, x + y = z} =
      {z : EuclideanSpace ℝ (Fin 1) | z.ofLp 0 ∈ Set.Icc (0 : ℝ) 1} := by
  ext z
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, ← baseSet_sum_real_eq_Icc hd S, Set.mem_ofPred_eq]
  refine ⟨fun ⟨x, hx, y, hy, hxy⟩ ↦ ⟨x, hx, y, hy, congrArg (fun w ↦ w.ofLp 0) hxy⟩,
    fun ⟨x, hx, y, hy, hxy⟩ ↦ ⟨x, hx, y, hy, ?_⟩⟩
  apply WithLp.ofLp_injective 2; ext i; rw [Fin.eq_zero i]; exact hxy

/-- The sumset `baseSet d S + baseSet d Sᶜ` in `EuclideanSpace ℝ (Fin 1)` has standard Minkowski
dimension `1` for every `2 ≤ d` and `S : Set ℕ`. -/
theorem hasMinkowskiDim_baseSet_sum {d : ℕ} (hd : 2 ≤ d) (S : Set ℕ) :
    HasMinkowskiDim
      {z : EuclideanSpace ℝ (Fin 1) | ∃ x ∈ baseSet d S, ∃ y ∈ baseSet d Sᶜ, x + y = z} 1 := by
  rw [baseSet_sum_eq_unitInterval hd S]
  let I : Set (EuclideanSpace ℝ (Fin 1)) := {z | z.ofLp 0 ∈ Set.Icc (0 : ℝ) 1}
  let f : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ WithLp.toLp 2 (fun _ ↦ t)
  have hf_img : f '' Set.Icc (0 : ℝ) 1 = I := by
    ext z; simp only [Set.mem_image, Set.mem_Icc, Set.mem_ofPred_eq, I]
    refine ⟨fun ⟨t, ht, h⟩ ↦ h ▸ ht, fun hz ↦ ⟨z.ofLp 0, hz, ?_⟩⟩
    apply WithLp.ofLp_injective 2; ext i; rw [Fin.eq_zero i]
  have hf_bi : BiLipschitzOnWith 1 1 f (Set.Icc (0 : ℝ) 1) := by
    refine biLipschitzOnWith_iff_dist.mpr fun t₁ _ t₂ _ ↦ ?_
    have hdist : dist (f t₁) (f t₂) = dist t₁ t₂ := by
      rw [EuclideanSpace.dist_eq]; simp [f, Real.sqrt_sq dist_nonneg]
    simp [hdist]
  have hI_bdd : Bornology.IsBounded I := isBounded_unitInterval_fin_one
  have hlow : lowerMinkowskiDim I = 1 := by
    have h1 := ennreal_ofReal_lowerMinkowskiDim_eq_lowerBoxDim_euclidean hI_bdd
    have hbox : lowerBoxDim I = 1 := by
      rw [← hf_img, hf_bi.lowerBoxDim_image, lowerBoxDim_Icc_zero_one]
    rw [hbox] at h1; exact ENNReal.ofReal_eq_one.mp h1
  have hup : upperMinkowskiDim I = 1 := le_antisymm
    ((upperMinkowskiDim_le_euclidean hI_bdd).trans_eq Nat.cast_one)
    (hlow ▸ lowerMinkowskiDim_le_upperMinkowskiDim
      (hasFiniteUpperBoxDim_of_isBounded_euclidean hI_bdd))
  have hhas := hasMinkowskiDim_of_lower_eq_upper_euclidean hI_bdd (hlow.trans hup.symm)
  rwa [hup] at hhas

/-- For `2 ≤ d` and any `S : Set ℕ`, `minkowskiDim (baseSet d S + baseSet d Sᶜ) = 1`. -/
theorem minkowskiDim_baseSet_sum {d : ℕ} (hd : 2 ≤ d) (S : Set ℕ) :
    minkowskiDim
      {z : EuclideanSpace ℝ (Fin 1) | ∃ x ∈ baseSet d S, ∃ y ∈ baseSet d Sᶜ, x + y = z} = 1 :=
  (hasMinkowskiDim_baseSet_sum hd S).minkowskiDim_eq

/-- Number of free digit positions of `S` among the first `m` base-`d` coordinates
`{0, ..., m - 1}`. -/
noncomputable def freedomCount (S : Set ℕ) (m : ℕ) : ℕ := (S ∩ Set.Iio m).ncard

/-- Definitional unfolding of `freedomCount`. -/
theorem freedomCount_def (S : Set ℕ) (m : ℕ) : freedomCount S m = (S ∩ Set.Iio m).ncard := rfl

/-- Finset-filter representation of `freedomCount`. -/
theorem freedomCount_eq_card_filter (S : Set ℕ) [DecidablePred (· ∈ S)] (m : ℕ) :
    freedomCount S m = ((Finset.range m).filter (fun i ↦ i ∈ S)).card := by
  have heq : S ∩ Set.Iio m = ↑((Finset.range m).filter (fun i ↦ i ∈ S)) := by
    ext i; simp [Set.mem_Iio, and_comm]
  rw [freedomCount_def, heq, Set.ncard_coe_finset]

@[simp]
theorem freedomCount_zero (S : Set ℕ) : freedomCount S 0 = 0 := by
  classical rw [freedomCount_eq_card_filter]; simp

/-- Step bound `freedomCount S (m + 1) ≤ freedomCount S m + 1`. -/
theorem freedomCount_succ_le (S : Set ℕ) (m : ℕ) :
    freedomCount S (m + 1) ≤ freedomCount S m + 1 := by
  classical
  rw [freedomCount_eq_card_filter S (m + 1), freedomCount_eq_card_filter S m,
    Finset.range_add_one, Finset.filter_insert]
  split_ifs
  · rw [Finset.card_insert_of_notMem (by simp)]
  · exact Nat.le_succ _

/-- Upper bound `freedomCount S m ≤ m`. -/
theorem freedomCount_le (S : Set ℕ) (m : ℕ) : freedomCount S m ≤ m := by
  classical
  rw [freedomCount_eq_card_filter]
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range m)

/-- Partition identity `freedomCount S m + freedomCount Sᶜ m = m` across complementary digit-index
sets. -/
theorem freedomCount_add_compl (S : Set ℕ) (m : ℕ) :
    freedomCount S m + freedomCount Sᶜ m = m := by
  classical
  rw [freedomCount_eq_card_filter S m, freedomCount_eq_card_filter Sᶜ m]
  simpa only [Set.mem_compl_iff, Finset.card_range] using
    Finset.card_filter_add_card_filter_not (s := Finset.range m) (p := fun i ↦ i ∈ S)

end BaseSetAndFreedom

/-! ### Covering-Number Bounds and Logarithmic Ratio Asymptotics -/

section CoveringAndLogRatio

private def baseEval (d : ℕ) : ∀ {m : ℕ}, (Fin m → Fin d) → ℕ
  | 0, _ => 0
  | _ + 1, p => baseEval d (Fin.init p) * d + (p (Fin.last _) : ℕ)

private lemma baseEval_injective {d : ℕ} (hd : 0 < d) :
    ∀ {m : ℕ}, Function.Injective (@baseEval d m)
  | 0, _, _, _ => funext fun i ↦ Fin.elim0 i
  | m + 1, p, q, heq => by
    change baseEval d (Fin.init p) * d + (p (Fin.last m) : ℕ) =
      baseEval d (Fin.init q) * d + (q (Fin.last m) : ℕ) at heq
    have hdiv : ∀ r : Fin (m + 1) → Fin d,
        (baseEval d (Fin.init r) * d + (r (Fin.last m) : ℕ)) / d = baseEval d (Fin.init r) :=
      fun r ↦ by rw [add_comm, Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt (r _).isLt, zero_add]
    have hinit : Fin.init p = Fin.init q :=
      baseEval_injective hd (by rw [← hdiv p, heq, hdiv q])
    have hlast : p (Fin.last m) = q (Fin.last m) := Fin.ext (by rw [hinit] at heq; omega)
    rw [← Fin.snoc_init_self p, ← Fin.snoc_init_self q, hinit, hlast]

private def extZeroPrefix {d : ℕ} (hd : 0 < d) {m : ℕ} (p : Fin m → Fin d) : ℕ → Fin d :=
  fun i ↦ if hi : i < m then p ⟨i, hi⟩ else ⟨0, hd⟩

private lemma ofDigits_tail_extZeroPrefix {d : ℕ} (hd : 0 < d) {m : ℕ} (p : Fin m → Fin d) :
    Real.ofDigits (fun i ↦ extZeroPrefix hd p (i + m)) = 0 := by
  have hne : NeZero d := ⟨hd.ne'⟩
  have h0 : (fun i ↦ extZeroPrefix hd p (i + m)) = fun _ ↦ (0 : Fin d) := by
    ext i; have hlt : ¬ i + m < m := by omega
    simp [extZeroPrefix, hlt]
  rw [h0, Real.ofDigits_const_zero]

private lemma sum_ofDigitsTerm_extZeroPrefix {d : ℕ} (hd : 0 < d) :
    ∀ {m : ℕ} (p : Fin m → Fin d),
      (∑ i ∈ Finset.range m, Real.ofDigitsTerm (extZeroPrefix hd p) i) =
        (baseEval d p : ℝ) * ((d : ℝ) ^ m)⁻¹
  | 0, _ => by simp [baseEval]
  | m + 1, p => by
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    rw [Finset.sum_range_succ]
    have hsum_eq : (∑ i ∈ Finset.range m, Real.ofDigitsTerm (extZeroPrefix hd p) i) =
        ∑ i ∈ Finset.range m, Real.ofDigitsTerm (extZeroPrefix hd (Fin.init p)) i := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have him : i < m := Finset.mem_range.mp hi
      have him1 : i < m + 1 := Nat.lt_succ_of_lt him
      simp only [Real.ofDigitsTerm, extZeroPrefix, him, him1, ↓reduceDIte, Fin.init]; rfl
    have hlast_term : Real.ofDigitsTerm (extZeroPrefix hd p) m =
        (p (Fin.last m) : ℝ) * ((d : ℝ) ^ (m + 1))⁻¹ := by
      simp [Real.ofDigitsTerm, extZeroPrefix, Fin.last]
    rw [hsum_eq, sum_ofDigitsTerm_extZeroPrefix hd (Fin.init p), hlast_term]
    change (baseEval d (Fin.init p) : ℝ) * ((d : ℝ) ^ m)⁻¹ +
        (p (Fin.last m) : ℝ) * ((d : ℝ) ^ (m + 1))⁻¹ =
      (((baseEval d (Fin.init p) * d + (p (Fin.last m) : ℕ) : ℕ) : ℝ)) * ((d : ℝ) ^ (m + 1))⁻¹
    push_cast; rw [pow_succ (d : ℝ) m, mul_inv]; field_simp [hd_pos.ne']

private lemma ofDigits_extZeroPrefix {d : ℕ} (hd : 0 < d) {m : ℕ} (p : Fin m → Fin d) :
    Real.ofDigits (extZeroPrefix hd p) = (baseEval d p : ℝ) * ((d : ℝ) ^ m)⁻¹ := by
  rw [Real.ofDigits_eq_sum_add_ofDigits (extZeroPrefix hd p) m,
    ofDigits_tail_extZeroPrefix hd p, mul_zero, add_zero, sum_ofDigitsTerm_extZeroPrefix hd p]

private noncomputable def validPrefixes (d : ℕ) (S : Set ℕ) (m : ℕ) : Finset (Fin m → Fin d) := by
  classical
  exact Finset.univ.filter fun p : Fin m → Fin d ↦ ∀ i : Fin m, (i : ℕ) ∉ S → (p i : ℕ) = 0

private lemma mem_validPrefixes_iff {d : ℕ} {S : Set ℕ} {m : ℕ} {p : Fin m → Fin d} :
    p ∈ validPrefixes d S m ↔ ∀ i : Fin m, (i : ℕ) ∉ S → (p i : ℕ) = 0 := by
  classical simp [validPrefixes]

private lemma card_validPrefixes {d : ℕ} (hd : 0 < d) (S : Set ℕ) :
    ∀ m : ℕ, (validPrefixes d S m).card = d ^ freedomCount S m
  | 0 => by
    classical
    rw [freedomCount_zero, pow_zero]
    have heq : validPrefixes d S 0 = {Fin.elim0} := by
      ext p; simp only [mem_validPrefixes_iff, Finset.mem_singleton]
      exact ⟨fun _ ↦ funext fun i ↦ Fin.elim0 i, fun _ i ↦ Fin.elim0 i⟩
    rw [heq, Finset.card_singleton]
  | m + 1 => by
    classical
    have hstep : freedomCount S (m + 1) = freedomCount S m + (if m ∈ S then 1 else 0) := by
      rw [freedomCount_eq_card_filter S (m + 1), freedomCount_eq_card_filter S m,
        Finset.range_add_one, Finset.filter_insert]
      split_ifs
      · rw [Finset.card_insert_of_notMem (by simp)]
      · rfl
    let T : Finset (Fin d) := if m ∈ S then Finset.univ else {⟨0, hd⟩}
    have hmem_T : ∀ x : Fin d, x ∈ T ↔ (m ∉ S → (x : ℕ) = 0) := fun x ↦ by
      by_cases hm : m ∈ S <;> simp [T, hm, Fin.ext_iff]
    let P : Finset ((Fin m → Fin d) × Fin d) := validPrefixes d S m ×ˢ T
    let f : (Fin m → Fin d) × Fin d → (Fin (m + 1) → Fin d) := fun q ↦ Fin.snoc q.1 q.2
    have hf_inj : Set.InjOn f ↑P := fun q₁ _ q₂ _ hq ↦ by
      have hinit := congrArg Fin.init hq
      have hlast := congrFun hq (Fin.last m)
      simp only [f, Fin.init_snoc, Fin.snoc_last] at hinit hlast
      exact Prod.ext hinit hlast
    have hf_img : P.image f = validPrefixes d S (m + 1) := by
      ext p; simp only [P, Finset.mem_image, Finset.mem_product, Prod.exists,
        mem_validPrefixes_iff, hmem_T]
      constructor
      · rintro ⟨q, x, ⟨hq, hx⟩, rfl⟩ i
        refine Fin.lastCases (fun hi ↦ ?_) (fun j hi ↦ ?_) i
        · simpa [f, Fin.snoc_last] using hx (by simpa [Fin.val_last] using hi)
        · simpa [f, Fin.snoc_castSucc] using hq j (by simpa [Fin.val_castSucc] using hi)
      · intro hp
        refine ⟨Fin.init p, p (Fin.last m), ⟨fun j hj ↦ ?_, fun hm ↦ ?_⟩, Fin.snoc_init_self p⟩
        · simpa [Fin.init] using hp j.castSucc (by simpa [Fin.val_castSucc] using hj)
        · exact hp (Fin.last m) (by simpa [Fin.val_last] using hm)
    have hcard_T : T.card = d ^ (if m ∈ S then 1 else 0) := by
      by_cases hm : m ∈ S <;> simp [T, hm]
    rw [← hf_img, Finset.card_image_of_injOn hf_inj, Finset.card_product,
      card_validPrefixes hd S m, hcard_T, hstep, pow_add]

private lemma extZeroPt_mem_baseSet {d : ℕ} (hd0 : 0 < d) (S : Set ℕ) {m : ℕ}
    {p : Fin m → Fin d} (hp : p ∈ validPrefixes d S m) :
    WithLp.toLp 2 (fun _ ↦ Real.ofDigits (extZeroPrefix hd0 p)) ∈ baseSet d S := by
  refine ⟨extZeroPrefix hd0 p, fun i hi ↦ ?_, rfl⟩
  by_cases him : i < m
  · simpa [extZeroPrefix, him] using (mem_validPrefixes_iff.mp hp) ⟨i, him⟩ hi
  · simp [extZeroPrefix, him]

/-- Lower ball-covering bound `d ^ freedomCount S m ≤ 3 * ballCoverNumber (baseSet d S) ε` for
`2 ≤ d` and `0 < ε ≤ d^{-m}`. -/
theorem pow_freedomCount_le_three_mul_ballCoverNumber_baseSet {d : ℕ} (hd : 2 ≤ d) (S : Set ℕ)
    (m : ℕ) {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ ((d : ℝ) ^ m)⁻¹) :
    d ^ freedomCount S m ≤ 3 * ballCoverNumber (baseSet d S) ε := by
  classical
  have hd0 : 0 < d := by omega
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd0
  have hdm_pos : (0 : ℝ) < (d : ℝ) ^ m := pow_pos hd_pos m
  obtain ⟨C, hC_card, hC_cov, -⟩ := exists_finset_closedBall_cover_card_eq_ballCoverNumber
    (hasFiniteUpperBoxDim_of_isBounded_euclidean (isBounded_baseSet d S)).totallyBounded hε_pos
  let pt : (Fin m → Fin d) → EuclideanSpace ℝ (Fin 1) :=
    fun p ↦ WithLp.toLp 2 (fun _ ↦ Real.ofDigits (extZeroPrefix hd0 p))
  have hsub : validPrefixes d S m ⊆
      C.biUnion fun c ↦ (validPrefixes d S m).filter (fun p ↦ pt p ∈ Metric.closedBall c ε) := by
    intro p hp
    obtain ⟨c, hcC, hpc⟩ := Set.mem_iUnion₂.mp (hC_cov (extZeroPt_mem_baseSet hd0 S hp))
    exact Finset.mem_biUnion.mpr ⟨c, hcC, Finset.mem_filter.mpr ⟨hp, hpc⟩⟩
  have hfiber_le : ∀ c : EuclideanSpace ℝ (Fin 1),
      ((validPrefixes d S m).filter (fun p ↦ pt p ∈ Metric.closedBall c ε)).card ≤ 3 := fun c ↦ by
    let k₀ : ℤ := ⌊c.ofLp 0 * (d : ℝ) ^ m⌋
    let T : Finset ℤ := {k₀ - 1, k₀, k₀ + 1}
    let code : (Fin m → Fin d) → ℤ := fun p ↦ (baseEval d p : ℤ)
    have hcode_inj : Function.Injective code :=
      Nat.cast_injective.comp (baseEval_injective hd0)
    have himg : ((validPrefixes d S m).filter (fun p ↦ pt p ∈ Metric.closedBall c ε)).image code ⊆
        T := by
      rintro z hz
      obtain ⟨p, hp_filt, rfl⟩ := Finset.mem_image.mp hz
      have hpc : pt p ∈ Metric.closedBall c ε := (Finset.mem_filter.mp hp_filt).2
      rw [Metric.mem_closedBall, EuclideanSpace.dist_eq] at hpc
      have habs : |Real.ofDigits (extZeroPrefix hd0 p) - c.ofLp 0| ≤ ((d : ℝ) ^ m)⁻¹ :=
        (by simpa [pt, Real.dist_eq, Real.sqrt_sq_eq_abs] using hpc : _ ≤ ε).trans hε_le
      rw [ofDigits_extZeroPrefix hd0 p] at habs
      obtain ⟨h1, h2⟩ := abs_le.mp habs
      have hlo := mul_le_mul_of_nonneg_right h1 hdm_pos.le
      have hhi := mul_le_mul_of_nonneg_right h2 hdm_pos.le
      rw [sub_mul, inv_mul_cancel_right₀ hdm_pos.ne', neg_mul, inv_mul_cancel₀ hdm_pos.ne'] at hlo
      rw [sub_mul, inv_mul_cancel_right₀ hdm_pos.ne', inv_mul_cancel₀ hdm_pos.ne'] at hhi
      have hk_lo : (k₀ : ℝ) ≤ c.ofLp 0 * (d : ℝ) ^ m := Int.floor_le _
      have hk_hi : c.ofLp 0 * (d : ℝ) ^ m < (k₀ : ℝ) + 1 := Int.lt_floor_add_one _
      have hz_lo : k₀ - 1 ≤ code p :=
        (Int.cast_le (R := ℝ)).mp (by dsimp [code]; push_cast; linarith)
      have hz_hi : code p < k₀ + 2 :=
        (Int.cast_lt (R := ℝ)).mp (by dsimp [code]; push_cast; linarith)
      simp only [T, Finset.mem_insert, Finset.mem_singleton]; omega
    calc ((validPrefixes d S m).filter (fun p ↦ pt p ∈ Metric.closedBall c ε)).card
      _ = (((validPrefixes d S m).filter
            (fun p ↦ pt p ∈ Metric.closedBall c ε)).image code).card :=
          (Finset.card_image_of_injective _ hcode_inj).symm
      _ ≤ T.card := Finset.card_le_card himg
      _ ≤ 3 := (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two 1)
  calc d ^ freedomCount S m
    _ = (validPrefixes d S m).card := (card_validPrefixes hd0 S m).symm
    _ ≤ (C.biUnion fun c ↦
          (validPrefixes d S m).filter (fun p ↦ pt p ∈ Metric.closedBall c ε)).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ c ∈ C, ((validPrefixes d S m).filter (fun p ↦ pt p ∈ Metric.closedBall c ε)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _c ∈ C, 3 := Finset.sum_le_sum fun c _ ↦ hfiber_le c
    _ = 3 * ballCoverNumber (baseSet d S) ε := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm, hC_card]

private lemma cubeCoverNumber_baseSet_le_pow_freedomCount {d : ℕ} (hd : 2 ≤ d) (S : Set ℕ)
    (k : ℕ) {ε : ℝ} (hε : ((d : ℝ) ^ k)⁻¹ ≤ ε) :
    cubeCoverNumber (baseSet d S) ε ≤ d ^ freedomCount S k := by
  classical
  have hd0 : 0 < d := by omega
  let mid : (Fin k → Fin d) → EuclideanSpace ℝ (Fin 1) := fun p ↦
    WithLp.toLp 2 (fun _ ↦ Real.ofDigits (extZeroPrefix hd0 p) + ((d : ℝ) ^ k)⁻¹ / 2)
  let C : Finset (EuclideanSpace ℝ (Fin 1)) := (validPrefixes d S k).image mid
  have hcov : baseSet d S ⊆ ⋃ c ∈ C, centeredCube c ε := by
    rintro x ⟨a, ha, rfl⟩
    let p : Fin k → Fin d := fun i ↦ a i.1
    have hp : p ∈ validPrefixes d S k := mem_validPrefixes_iff.mpr fun i hi ↦ ha i.1 hi
    refine Set.mem_iUnion₂.mpr ⟨mid p, Finset.mem_image_of_mem mid hp, ?_⟩
    rw [mem_centeredCube_iff]; intro j; rw [Fin.eq_zero j]
    have hsum_eq : (∑ i ∈ Finset.range k, Real.ofDigitsTerm a i) =
        Real.ofDigits (extZeroPrefix hd0 p) := by
      rw [Real.ofDigits_eq_sum_add_ofDigits (extZeroPrefix hd0 p) k,
        ofDigits_tail_extZeroPrefix hd0 p, mul_zero, add_zero]
      exact Finset.sum_congr rfl fun i hi ↦ by
        simp [Real.ofDigitsTerm, extZeroPrefix, Finset.mem_range.mp hi, p]
    have hlo : Real.ofDigits (extZeroPrefix hd0 p) ≤ Real.ofDigits a :=
      hsum_eq ▸ Real.sum_ofDigitsTerm_le_ofDigits a k
    have hhi : Real.ofDigits a ≤ Real.ofDigits (extZeroPrefix hd0 p) + ((d : ℝ) ^ k)⁻¹ :=
      hsum_eq ▸ Real.ofDigits_le_sum_ofDigitsTerm_add a k
    change |Real.ofDigits a - (Real.ofDigits (extZeroPrefix hd0 p) + ((d : ℝ) ^ k)⁻¹ / 2)| ≤ ε / 2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  exact (cubeCoverNumber_le_of_cover hcov).trans
    (Finset.card_image_le.trans_eq (card_validPrefixes hd0 S k))

/-- Upper ball-covering bound `ballCoverNumber (baseSet d S) ε ≤ d ^ freedomCount S (m + 1)`
whenever `d^{-(m+1)} ≤ 2 * ε` (`2 ≤ d`). -/
theorem ballCoverNumber_baseSet_le_pow_freedomCount_succ {d : ℕ} (hd : 2 ≤ d) (S : Set ℕ)
    (m : ℕ) {ε : ℝ} (hε : ((d : ℝ) ^ (m + 1))⁻¹ ≤ 2 * ε) :
    ballCoverNumber (baseSet d S) ε ≤ d ^ freedomCount S (m + 1) := by
  have hd_pos : (0 : ℝ) < d := by positivity
  have h2ε_pos : 0 < 2 * ε := lt_of_lt_of_le (inv_pos.mpr (pow_pos hd_pos (m + 1))) hε
  have hball_le_cube : ballCoverNumber (baseSet d S) ε ≤ cubeCoverNumber (baseSet d S) (2 * ε) := by
    have h := ballCoverNumber_sqrt_half_le_cubeCoverNumber zero_lt_one (isBounded_baseSet d S)
      h2ε_pos
    simpa only [Nat.cast_one, Real.sqrt_one, one_mul, mul_div_cancel_left₀ ε (two_ne_zero' ℝ)]
      using h
  exact hball_le_cube.trans (cubeCoverNumber_baseSet_le_pow_freedomCount hd S (m + 1) hε)

private lemma pow_freedomCount_succ_le_mul {d : ℕ} (hd : 0 < d) (S : Set ℕ) (m : ℕ) :
    d ^ freedomCount S (m + 1) ≤ d * d ^ freedomCount S m :=
  (Nat.pow_le_pow_right hd (freedomCount_succ_le S m)).trans_eq (by rw [pow_succ, mul_comm])

/-- Two-sided ball-covering bounds `(d ^ freedomCount S m) / 3 ≤ ballCoverNumber (baseSet d S) ε ≤
d * d ^ freedomCount S m` for `2 ≤ d` and `d^{-(m+1)} < ε ≤ d^{-m}`. -/
theorem ballCoverNumber_baseSet_bounds {d : ℕ} (hd : 2 ≤ d) (S : Set ℕ) (m : ℕ) {ε : ℝ}
    (hε_gt : ((d : ℝ) ^ (m + 1))⁻¹ < ε) (hε_le : ε ≤ ((d : ℝ) ^ m)⁻¹) :
    ((d : ℝ) ^ freedomCount S m) / 3 ≤ (ballCoverNumber (baseSet d S) ε : ℝ) ∧
      (ballCoverNumber (baseSet d S) ε : ℝ) ≤ (d : ℝ) * (d : ℝ) ^ freedomCount S m := by
  have hε_pos : 0 < ε := lt_trans (inv_pos.mpr (pow_pos (by positivity) (m + 1))) hε_gt
  have hlo : ((d : ℝ) ^ freedomCount S m) ≤ 3 * (ballCoverNumber (baseSet d S) ε : ℝ) := by
    exact_mod_cast pow_freedomCount_le_three_mul_ballCoverNumber_baseSet hd S m hε_pos hε_le
  have hhi := (ballCoverNumber_baseSet_le_pow_freedomCount_succ hd S m (ε := ε) (by linarith)).trans
    (pow_freedomCount_succ_le_mul (by omega) S m)
  exact ⟨by linarith, by exact_mod_cast hhi⟩

/-- Two-sided centered-cube covering bounds `(d ^ freedomCount S m) / 3 ≤
cubeCoverNumber (baseSet d S) ε ≤ d * d ^ freedomCount S m` for `2 ≤ d` and
`d^{-(m+1)} < ε ≤ d^{-m}`. -/
theorem cubeCoverNumber_baseSet_bounds {d : ℕ} (hd : 2 ≤ d) (S : Set ℕ) (m : ℕ) {ε : ℝ}
    (hε_gt : ((d : ℝ) ^ (m + 1))⁻¹ < ε) (hε_le : ε ≤ ((d : ℝ) ^ m)⁻¹) :
    ((d : ℝ) ^ freedomCount S m) / 3 ≤ (cubeCoverNumber (baseSet d S) ε : ℝ) ∧
      (cubeCoverNumber (baseSet d S) ε : ℝ) ≤ (d : ℝ) * (d : ℝ) ^ freedomCount S m := by
  have hε_pos : 0 < ε := lt_trans (inv_pos.mpr (pow_pos (by positivity) (m + 1))) hε_gt
  have hbc : ballCoverNumber (baseSet d S) (ε / 2) ≤ cubeCoverNumber (baseSet d S) ε := by
    simpa only [Nat.cast_one, Real.sqrt_one, one_mul] using
      ballCoverNumber_sqrt_half_le_cubeCoverNumber zero_lt_one (isBounded_baseSet d S) hε_pos
  have hlo : ((d : ℝ) ^ freedomCount S m) ≤ 3 * (cubeCoverNumber (baseSet d S) ε : ℝ) := by
    exact_mod_cast (pow_freedomCount_le_three_mul_ballCoverNumber_baseSet hd S m (half_pos hε_pos)
      (by linarith)).trans (Nat.mul_le_mul_left 3 hbc)
  have hhi := (cubeCoverNumber_baseSet_le_pow_freedomCount hd S (m + 1) hε_gt.le).trans
    (pow_freedomCount_succ_le_mul (by omega) S m)
  exact ⟨by linarith, by exact_mod_cast hhi⟩

/-- Quantitative error bound between `minkowskiLogRatio (baseSet d S) ε` and
`(freedomCount S m : ℝ) / m` on `d^{-(m+1)} < ε ≤ d^{-m}` for `2 ≤ d` and `1 ≤ m`. -/
theorem abs_minkowskiLogRatio_baseSet_sub_le {d : ℕ} (hd : 2 ≤ d) (S : Set ℕ) {m : ℕ}
    (hm : 1 ≤ m) {ε : ℝ} (hε_gt : ((d : ℝ) ^ (m + 1))⁻¹ < ε) (hε_le : ε ≤ ((d : ℝ) ^ m)⁻¹) :
    |minkowskiLogRatio (baseSet d S) ε - (freedomCount S m : ℝ) / (m : ℝ)| ≤
      (1 + Real.log 3 / Real.log d) / (m : ℝ) := by
  have hd_gt1 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  have hd_pos : (0 : ℝ) < d := zero_lt_one.trans hd_gt1
  have hlogd : 0 < Real.log d := Real.log_pos hd_gt1
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by linarith
  have hε_pos : 0 < ε := lt_trans (inv_pos.mpr (pow_pos hd_pos (m + 1))) hε_gt
  have hlog_ge : (m : ℝ) * Real.log d ≤ Real.log (1 / ε) := by
    simpa [Real.log_pow, one_div] using Real.log_le_log (pow_pos hd_pos m)
      ((le_inv_comm₀ (pow_pos hd_pos m) hε_pos).mpr hε_le)
  have hlog_le : Real.log (1 / ε) ≤ ((m : ℝ) + 1) * Real.log d := by
    simpa [Real.log_pow, Nat.cast_add, Nat.cast_one, one_div] using
      Real.log_le_log (inv_pos.mpr hε_pos)
        ((inv_lt_comm₀ (pow_pos hd_pos (m + 1)) hε_pos).mp hε_gt).le
  have hlog_pos : 0 < Real.log (1 / ε) := (mul_pos hm_pos hlogd).trans_le hlog_ge
  obtain ⟨hcov_lo, hcov_hi⟩ := ballCoverNumber_baseSet_bounds hd S m hε_gt hε_le
  have hN_pos : (0 : ℝ) < ballCoverNumber (baseSet d S) ε := lt_of_lt_of_le (by positivity) hcov_lo
  have hlog3_nn : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3)
  have hupper : minkowskiLogRatio (baseSet d S) ε ≤
      (freedomCount S m : ℝ) / (m : ℝ) + 1 / (m : ℝ) := by
    have hlogN_le : Real.log (ballCoverNumber (baseSet d S) ε : ℝ) ≤
        ((freedomCount S m : ℝ) + 1) * Real.log d :=
      (Real.log_le_log hN_pos hcov_hi).trans_eq
        (by rw [Real.log_mul hd_pos.ne' (pow_pos hd_pos _).ne', Real.log_pow]; ring)
    calc minkowskiLogRatio (baseSet d S) ε
      _ ≤ (((freedomCount S m : ℝ) + 1) * Real.log d) / Real.log (1 / ε) := by
          rw [minkowskiLogRatio_def]; exact div_le_div_of_nonneg_right hlogN_le hlog_pos.le
      _ ≤ (((freedomCount S m : ℝ) + 1) * Real.log d) / ((m : ℝ) * Real.log d) :=
          div_le_div_of_nonneg_left (by positivity) (mul_pos hm_pos hlogd) hlog_ge
      _ = (freedomCount S m : ℝ) / (m : ℝ) + 1 / (m : ℝ) := by
          rw [mul_div_mul_right _ _ hlogd.ne', add_div]
  have hlower : (freedomCount S m : ℝ) / (m : ℝ) -
      (1 + Real.log 3 / Real.log d) / (m : ℝ) ≤ minkowskiLogRatio (baseSet d S) ε := by
    have hlogN_ge : (freedomCount S m : ℝ) * Real.log d ≤
        Real.log 3 + Real.log (ballCoverNumber (baseSet d S) ε : ℝ) :=
      ((Real.log_pow d _).symm.trans_le (Real.log_le_log (pow_pos hd_pos _) (by linarith))).trans_eq
        (Real.log_mul (by norm_num) hN_pos.ne')
    have hdiv_ge : (freedomCount S m : ℝ) / ((m : ℝ) + 1) ≤
        Real.log 3 / ((m : ℝ) * Real.log d) + minkowskiLogRatio (baseSet d S) ε :=
      calc (freedomCount S m : ℝ) / ((m : ℝ) + 1)
        _ = ((freedomCount S m : ℝ) * Real.log d) / (((m : ℝ) + 1) * Real.log d) :=
            (mul_div_mul_right _ _ hlogd.ne').symm
        _ ≤ ((freedomCount S m : ℝ) * Real.log d) / Real.log (1 / ε) :=
            div_le_div_of_nonneg_left (by positivity) hlog_pos hlog_le
        _ ≤ (Real.log 3 + Real.log (ballCoverNumber (baseSet d S) ε : ℝ)) / Real.log (1 / ε) :=
            div_le_div_of_nonneg_right hlogN_ge hlog_pos.le
        _ ≤ Real.log 3 / ((m : ℝ) * Real.log d) + minkowskiLogRatio (baseSet d S) ε := by
            rw [add_div, minkowskiLogRatio_def]
            exact add_le_add
              (div_le_div_of_nonneg_left hlog3_nn (mul_pos hm_pos hlogd) hlog_ge) le_rfl
    have hfc_le : (freedomCount S m : ℝ) ≤ m := by exact_mod_cast freedomCount_le S m
    have hgap : (freedomCount S m : ℝ) / (m : ℝ) - (freedomCount S m : ℝ) / ((m : ℝ) + 1) ≤
        1 / (m : ℝ) := by
      have heq : (freedomCount S m : ℝ) / (m : ℝ) - (freedomCount S m : ℝ) / ((m : ℝ) + 1) =
          (freedomCount S m : ℝ) / ((m : ℝ) * ((m : ℝ) + 1)) := by
        field_simp [hm_pos.ne', hm1_pos.ne']; ring
      rw [heq, div_le_div_iff₀ (mul_pos hm_pos hm1_pos) hm_pos]; nlinarith
    have hlog3_eq : Real.log 3 / ((m : ℝ) * Real.log d) =
        (Real.log 3 / Real.log d) / (m : ℝ) := by rw [div_div, mul_comm (m : ℝ)]
    rw [hlog3_eq] at hdiv_ge; rw [add_div]; linarith
  have hnonneg : 0 ≤ (Real.log 3 / Real.log d) / (m : ℝ) :=
    div_nonneg (div_nonneg hlog3_nn hlogd.le) hm_pos.le
  rw [abs_le]; refine ⟨by linarith, ?_⟩; rw [add_div]; linarith

/-- Base-`d` scale index `m = ⌊log(1 / ε) / log d⌋₊` satisfies `d^{-(m+1)} < ε ≤ d^{-m}`.
-/
theorem scaleIndex_spec {d : ℕ} (hd : 2 ≤ d) {ε : ℝ} (hε0 : 0 < ε) (hε_d : ε ≤ (d : ℝ)⁻¹) :
    let m : ℕ := ⌊Real.log (1 / ε) / Real.log d⌋₊
    1 ≤ m ∧ ((d : ℝ) ^ (m + 1))⁻¹ < ε ∧ ε ≤ ((d : ℝ) ^ m)⁻¹ := by
  intro m
  have hd_gt1 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  have hd_pos : (0 : ℝ) < d := zero_lt_one.trans hd_gt1
  have hlogd : 0 < Real.log d := Real.log_pos hd_gt1
  have hquot_ge1 : 1 ≤ Real.log (1 / ε) / Real.log d := (one_le_div hlogd).mpr
    (Real.log_le_log hd_pos (by rw [one_div]; exact (le_inv_comm₀ hd_pos hε0).mpr hε_d))
  have hm_ge1 : 1 ≤ m := Nat.le_floor (by simpa using hquot_ge1)
  have hlog_ge : (m : ℝ) * Real.log d ≤ Real.log (1 / ε) :=
    (le_div_iff₀ hlogd).mp (Nat.floor_le (zero_le_one.trans hquot_ge1))
  have hlog_lt : Real.log (1 / ε) < ((m : ℝ) + 1) * Real.log d :=
    (div_lt_iff₀ hlogd).mp (Nat.lt_floor_add_one _)
  have hexp_ge : (d : ℝ) ^ m ≤ ε⁻¹ := by
    have h := Real.exp_le_exp.mpr hlog_ge
    rwa [one_div, Real.exp_log (inv_pos.mpr hε0), ← Real.log_pow,
      Real.exp_log (pow_pos hd_pos m)] at h
  have hexp_lt : ε⁻¹ < (d : ℝ) ^ (m + 1) := by
    have h := Real.exp_lt_exp.mpr hlog_lt
    have hpow : ((m : ℝ) + 1) * Real.log d = Real.log ((d : ℝ) ^ (m + 1)) := by
      rw [Real.log_pow, Nat.cast_add, Nat.cast_one]
    rwa [one_div, Real.exp_log (inv_pos.mpr hε0), hpow, Real.exp_log (pow_pos hd_pos (m + 1))] at h
  exact ⟨hm_ge1, (inv_lt_comm₀ hε0 (pow_pos hd_pos (m + 1))).mp hexp_lt,
    (le_inv_comm₀ (pow_pos hd_pos m) hε0).mp hexp_ge⟩

/-- As `ε → 0⁺`, the base-`d` scale index `⌊log(1 / ε) / log d⌋₊` tends to `∞`.
-/
theorem tendsto_scaleIndex_atTop {d : ℕ} (hd : 2 ≤ d) :
    Filter.Tendsto (fun ε : ℝ ↦ ⌊Real.log (1 / ε) / Real.log d⌋₊) (𝓝[>] 0) Filter.atTop := by
  have hd_gt1 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  have hlogd : 0 < Real.log d := Real.log_pos hd_gt1
  have hlog_top : Filter.Tendsto (fun ε : ℝ ↦ Real.log (1 / ε) / Real.log d)
      (𝓝[>] 0) Filter.atTop := by
    have hneg : Filter.Tendsto (fun ε : ℝ ↦ -Real.log ε) (𝓝[>] 0) Filter.atTop :=
      Filter.tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
    have hfn : (fun ε : ℝ ↦ Real.log (1 / ε) / Real.log d) =
        fun ε : ℝ ↦ (-Real.log ε) * (Real.log d)⁻¹ := by
      ext ε; rw [one_div, Real.log_inv, div_eq_mul_inv]
    rw [hfn]; exact Filter.Tendsto.atTop_mul_const (inv_pos.mpr hlogd) hneg
  exact Filter.tendsto_atTop.mpr fun N ↦
    (hlog_top.eventually_ge_atTop (N : ℝ)).mono fun _ hε ↦ Nat.le_floor hε

private lemma tendsto_pow_inv_nhdsGT_zero {d : ℕ} (hd : 2 ≤ d) :
    Filter.Tendsto (fun m : ℕ ↦ ((d : ℝ) ^ m)⁻¹) Filter.atTop (𝓝[>] 0) := by
  have hd_gt1 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  have hd_pos : (0 : ℝ) < d := zero_lt_one.trans hd_gt1
  have hzero : Filter.Tendsto (fun m : ℕ ↦ ((d : ℝ) ^ m)⁻¹) Filter.atTop (𝓝 0) := by
    simpa only [inv_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one
      (inv_nonneg.mpr hd_pos.le) (inv_lt_one_of_one_lt₀ hd_gt1)
  exact tendsto_nhdsWithin_iff.mpr
    ⟨hzero, Filter.Eventually.of_forall fun m ↦ inv_pos.mpr (pow_pos hd_pos m)⟩

private lemma freedomRatio_bdd (S : Set ℕ) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun m : ℕ ↦ (freedomCount S m : ℝ) / (m : ℝ)) ∧
      Filter.IsBoundedUnder (· ≥ ·) Filter.atTop
        (fun m : ℕ ↦ (freedomCount S m : ℝ) / (m : ℝ)) := by
  refine ⟨Filter.isBoundedUnder_of_eventually_le (a := 1) (Filter.Eventually.of_forall fun m ↦ ?_),
    Filter.isBoundedUnder_of_eventually_ge (a := 0)
      (Filter.Eventually.of_forall fun _ ↦ by positivity)⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · exact (div_le_one (Nat.cast_pos.mpr hm)).mpr (by exact_mod_cast freedomCount_le S m)

private lemma minkowskiLogRatio_baseSet_bdd (d : ℕ) (S : Set ℕ) :
    Filter.IsBoundedUnder (· ≤ ·) (𝓝[>] 0) (minkowskiLogRatio (baseSet d S)) ∧
      Filter.IsBoundedUnder (· ≥ ·) (𝓝[>] 0) (minkowskiLogRatio (baseSet d S)) := by
  obtain ⟨M, hM⟩ := exists_bound_minkowskiLogRatio_euclidean (isBounded_baseSet d S)
  have hev := Filter.eventually_of_mem (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)) hM
  exact ⟨Filter.isBoundedUnder_of_eventually_le (a := M) (hev.mono fun _ h ↦ h.2),
    Filter.isBoundedUnder_of_eventually_ge (a := 0) (hev.mono fun _ h ↦ h.1)⟩

private lemma pow_inv_gt_succ {d : ℕ} (hd : 2 ≤ d) (m : ℕ) :
    ((d : ℝ) ^ (m + 1))⁻¹ < ((d : ℝ) ^ m)⁻¹ := by
  have hd_gt1 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  exact inv_strictAnti₀ (pow_pos (zero_lt_one.trans hd_gt1) m)
    (pow_lt_pow_right₀ hd_gt1 (Nat.lt_succ_self m))

/-- Exact upper Minkowski dimension formula
`upperMinkowskiDim (baseSet d S) = limsup_{m → ∞} (freedomCount S m / m)` for `2 ≤ d`. -/
theorem upperMinkowskiDim_baseSet {d : ℕ} (hd : 2 ≤ d) (S : Set ℕ) :
    upperMinkowskiDim (baseSet d S) =
      Filter.limsup (fun m : ℕ ↦ (freedomCount S m : ℝ) / (m : ℝ)) Filter.atTop := by
  let q : ℕ → ℝ := fun m ↦ (freedomCount S m : ℝ) / (m : ℝ)
  let C : ℝ := 1 + Real.log 3 / Real.log d
  obtain ⟨hq_le, hq_ge⟩ := freedomRatio_bdd S
  obtain ⟨hM_le, hM_ge⟩ := minkowskiLogRatio_baseSet_bdd d S
  have hC_tend : Filter.Tendsto (fun m : ℕ ↦ C / (m : ℝ)) Filter.atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  rw [upperMinkowskiDim_def]; refine le_antisymm ?_ ?_
  · refine le_of_forall_gt_imp_ge_of_dense fun y hy ↦ ?_
    let δ : ℝ := (y - Filter.limsup q Filter.atTop) / 2
    have hδ : 0 < δ := half_pos (sub_pos.mpr hy)
    have hm_ev := (tendsto_scaleIndex_atTop hd).eventually
      ((Filter.eventually_lt_of_limsup_lt (lt_add_of_pos_right _ hδ) hq_le).and
        (hC_tend.eventually (Iio_mem_nhds hδ)))
    refine Filter.limsup_le_of_le hM_ge.isCoboundedUnder_le ?_
    filter_upwards [Ioc_mem_nhdsGT (inv_pos.mpr (by positivity : (0 : ℝ) < d)), hm_ev]
      with ε hε ⟨hq_lt, hC_lt⟩
    obtain ⟨hm1, hgt, hle⟩ := scaleIndex_spec hd hε.1 hε.2
    have herr := (abs_le.mp (abs_minkowskiLogRatio_baseSet_sub_le hd S hm1 hgt hle)).2
    change q ⌊Real.log (1 / ε) / Real.log d⌋₊ < Filter.limsup q Filter.atTop + δ at hq_lt
    change C / (⌊Real.log (1 / ε) / Real.log d⌋₊ : ℝ) < δ at hC_lt
    dsimp [δ, q, C] at herr hq_lt hC_lt; linarith
  · refine le_of_forall_lt_imp_le_of_dense fun y hy ↦ ?_
    let δ : ℝ := (Filter.limsup q Filter.atTop - y) / 2
    have hδ : 0 < δ := half_pos (sub_pos.mpr hy)
    have hfreq_m : ∃ᶠ m in Filter.atTop,
        y ≤ minkowskiLogRatio (baseSet d S) (((d : ℝ) ^ m)⁻¹) := by
      refine ((Filter.frequently_lt_of_lt_limsup hq_ge.isCoboundedUnder_le
        (sub_lt_self _ hδ)).and_eventually
          ((hC_tend.eventually (Iio_mem_nhds hδ)).and (Filter.eventually_ge_atTop 1))).mono
        fun m ⟨hqm, hCm, hm1⟩ ↦ ?_
      have herr := (abs_le.mp (abs_minkowskiLogRatio_baseSet_sub_le hd S hm1
        (pow_inv_gt_succ hd m) le_rfl)).1
      change C / (m : ℝ) < δ at hCm; dsimp [δ, q, C] at herr hqm hCm; linarith
    exact Filter.le_limsup_of_frequently_le
      (fun h ↦ hfreq_m ((tendsto_pow_inv_nhdsGT_zero hd).eventually h)) hM_le

/-- Exact lower Minkowski dimension formula
`lowerMinkowskiDim (baseSet d S) = liminf_{m → ∞} (freedomCount S m / m)` for `2 ≤ d`. -/
theorem lowerMinkowskiDim_baseSet {d : ℕ} (hd : 2 ≤ d) (S : Set ℕ) :
    lowerMinkowskiDim (baseSet d S) =
      Filter.liminf (fun m : ℕ ↦ (freedomCount S m : ℝ) / (m : ℝ)) Filter.atTop := by
  let q : ℕ → ℝ := fun m ↦ (freedomCount S m : ℝ) / (m : ℝ)
  let C : ℝ := 1 + Real.log 3 / Real.log d
  obtain ⟨hq_le, hq_ge⟩ := freedomRatio_bdd S
  obtain ⟨hM_le, hM_ge⟩ := minkowskiLogRatio_baseSet_bdd d S
  have hC_tend : Filter.Tendsto (fun m : ℕ ↦ C / (m : ℝ)) Filter.atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  rw [lowerMinkowskiDim_def]; refine le_antisymm ?_ ?_
  · refine le_of_forall_gt_imp_ge_of_dense fun y hy ↦ ?_
    let δ : ℝ := (y - Filter.liminf q Filter.atTop) / 2
    have hδ : 0 < δ := half_pos (sub_pos.mpr hy)
    have hfreq_m : ∃ᶠ m in Filter.atTop,
        minkowskiLogRatio (baseSet d S) (((d : ℝ) ^ m)⁻¹) ≤ y := by
      refine ((Filter.frequently_lt_of_liminf_lt hq_le.isCoboundedUnder_ge
        (lt_add_of_pos_right _ hδ)).and_eventually
          ((hC_tend.eventually (Iio_mem_nhds hδ)).and (Filter.eventually_ge_atTop 1))).mono
        fun m ⟨hqm, hCm, hm1⟩ ↦ ?_
      have herr := (abs_le.mp (abs_minkowskiLogRatio_baseSet_sub_le hd S hm1
        (pow_inv_gt_succ hd m) le_rfl)).2
      change C / (m : ℝ) < δ at hCm; dsimp [δ, q, C] at herr hqm hCm; linarith
    exact Filter.liminf_le_of_frequently_le
      (fun h ↦ hfreq_m ((tendsto_pow_inv_nhdsGT_zero hd).eventually h)) hM_ge
  · refine le_of_forall_lt_imp_le_of_dense fun y hy ↦ ?_
    let δ : ℝ := (Filter.liminf q Filter.atTop - y) / 2
    have hδ : 0 < δ := half_pos (sub_pos.mpr hy)
    have hm_ev := (tendsto_scaleIndex_atTop hd).eventually
      ((Filter.eventually_lt_of_lt_liminf (sub_lt_self _ hδ) hq_ge).and
        (hC_tend.eventually (Iio_mem_nhds hδ)))
    refine Filter.le_liminf_of_le hM_le.isCoboundedUnder_ge ?_
    filter_upwards [Ioc_mem_nhdsGT (inv_pos.mpr (by positivity : (0 : ℝ) < d)), hm_ev]
      with ε hε ⟨hq_gt, hC_lt⟩
    obtain ⟨hm1, hgt, hle⟩ := scaleIndex_spec hd hε.1 hε.2
    have herr := (abs_le.mp (abs_minkowskiLogRatio_baseSet_sub_le hd S hm1 hgt hle)).1
    change Filter.liminf q Filter.atTop - δ < q ⌊Real.log (1 / ε) / Real.log d⌋₊ at hq_gt
    change C / (⌊Real.log (1 / ε) / Real.log d⌋₊ : ℝ) < δ at hC_lt
    dsimp [δ, q, C] at herr hq_gt hC_lt; linarith

/-- Characterization of standard Minkowski dimension on `baseSet d S` (`2 ≤ d`) in terms of
convergence of the freedom-density sequence `freedomCount S m / m`. -/
theorem hasMinkowskiDim_baseSet_iff {d : ℕ} (hd : 2 ≤ d) (S : Set ℕ) {α : ℝ} :
    HasMinkowskiDim (baseSet d S) α ↔
      Filter.Tendsto (fun m : ℕ ↦ (freedomCount S m : ℝ) / (m : ℝ)) Filter.atTop (𝓝 α) := by
  constructor
  · intro h; obtain ⟨hq_le, hq_ge⟩ := freedomRatio_bdd S
    exact tendsto_of_liminf_eq_limsup
      ((lowerMinkowskiDim_baseSet hd S).symm.trans h.lowerMinkowskiDim_eq)
      ((upperMinkowskiDim_baseSet hd S).symm.trans h.upperMinkowskiDim_eq) hq_le hq_ge
  · intro h
    have hlow := (lowerMinkowskiDim_baseSet hd S).trans h.liminf_eq
    have hup := (upperMinkowskiDim_baseSet hd S).trans h.limsup_eq
    have hhas := hasMinkowskiDim_of_lower_eq_upper_euclidean (isBounded_baseSet d S)
      (hlow.trans hup.symm)
    rwa [hup] at hhas

/-- If `freedomCount S (n k) / n k → 0` along a sequence `n k → ∞`, then
`lowerMinkowskiDim (baseSet d S) = 0`. -/
theorem lowerMinkowskiDim_baseSet_eq_zero_of_subseq {d : ℕ} (hd : 2 ≤ d) {S : Set ℕ}
    {n : ℕ → ℕ} (hn : Filter.Tendsto n Filter.atTop Filter.atTop)
    (hlim : Filter.Tendsto (fun k ↦ (freedomCount S (n k) : ℝ) / (n k : ℝ))
      Filter.atTop (𝓝 0)) :
    lowerMinkowskiDim (baseSet d S) = 0 := by
  refine le_antisymm ?_ (lowerMinkowskiDim_nonneg
    (hasFiniteUpperBoxDim_of_isBounded_euclidean (isBounded_baseSet d S)))
  rw [lowerMinkowskiDim_baseSet hd S]
  obtain ⟨_, hq_ge⟩ := freedomRatio_bdd S
  refine le_of_forall_gt_imp_ge_of_dense fun y hy ↦ ?_
  have hfreq := ((hlim.eventually (Iio_mem_nhds hy)).mono fun _ h ↦ h.le).frequently
  exact Filter.liminf_le_of_frequently_le (fun h ↦ hfreq (hn.eventually h)) hq_ge

/-- If `freedomCount S (n k) / n k → 0` along a sequence `n k → ∞`, then
`dimH (baseSet d S) = 0`. -/
theorem dimH_baseSet_eq_zero_of_subseq {d : ℕ} (hd : 2 ≤ d) {S : Set ℕ}
    {n : ℕ → ℕ} (hn : Filter.Tendsto n Filter.atTop Filter.atTop)
    (hlim : Filter.Tendsto (fun k ↦ (freedomCount S (n k) : ℝ) / (n k : ℝ))
      Filter.atTop (𝓝 0)) :
    dimH (baseSet d S) = 0 := by
  refine le_antisymm ?_ zero_le
  calc dimH (baseSet d S)
    _ ≤ lowerBoxDim (baseSet d S) := dimH_le_lowerBoxDim _
    _ = ENNReal.ofReal (lowerMinkowskiDim (baseSet d S)) :=
        (ennreal_ofReal_lowerMinkowskiDim_eq_lowerBoxDim_euclidean (isBounded_baseSet d S)).symm
    _ = 0 := by rw [lowerMinkowskiDim_baseSet_eq_zero_of_subseq hd hn hlim, ENNReal.ofReal_zero]

/-- If `freedomCount S (m k) / m k → 1` along a sequence `m k → ∞`, then
`upperMinkowskiDim (baseSet d S) = 1`. -/
theorem upperMinkowskiDim_baseSet_eq_one_of_subseq {d : ℕ} (hd : 2 ≤ d) {S : Set ℕ}
    {m : ℕ → ℕ} (hm : Filter.Tendsto m Filter.atTop Filter.atTop)
    (hlim : Filter.Tendsto (fun k ↦ (freedomCount S (m k) : ℝ) / (m k : ℝ))
      Filter.atTop (𝓝 1)) :
    upperMinkowskiDim (baseSet d S) = 1 := by
  refine le_antisymm
    ((upperMinkowskiDim_le_euclidean (isBounded_baseSet d S)).trans_eq Nat.cast_one) ?_
  rw [upperMinkowskiDim_baseSet hd S]
  obtain ⟨hq_le, _⟩ := freedomRatio_bdd S
  refine le_of_forall_lt_imp_le_of_dense fun y hy ↦ ?_
  have hfreq := ((hlim.eventually (Ioi_mem_nhds hy)).mono fun _ h ↦ h.le).frequently
  exact Filter.le_limsup_of_frequently_le (fun h ↦ hfreq (hm.eventually h)) hq_le

end CoveringAndLogRatio


end Papers.arxiv_2102_13050

end

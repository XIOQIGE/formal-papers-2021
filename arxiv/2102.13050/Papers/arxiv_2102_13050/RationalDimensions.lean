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

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Topology.Instances.CantorSet
public import Papers.arxiv_2102_13050.ProductDimension

/-!
# Generating Sets of Rational and Arbitrary Minkowski Dimension

Formalizes supplementary material retained from Section 4.2 ("Generating Sets of Any Dimension",
removed from compiled `arXiv:2102.13050v2` `main.tex`) of Machiel van Frankenhuijsen and Clayton
Moore Williams, *The Fractal Dimension of Product Sets* (`arXiv:2102.13050v1`):
- Base-`d` digit-restricted subsets of `[0, 1]` and the degree-of-freedom dimension lemma
  establishing `dim_M(X) = log_d(f)` both in `ℝ` and in `EuclideanSpace ℝ (Fin 1)`,
- Identification of the ternary Cantor set `cantorSet` with `baseRestrictedSet 3 {0, 2}` and
  exact evaluation `dim_M(cantorSet) = log 2 / log 3`,
- Construction of subsets of `[0, 1]` of every rational Minkowski dimension
  `r / s` (`r < s`, and more generally `r ≤ s` with `0 < s`, covering all of `ℚ ∩ [0, 1]`) and
  subsets of `[0, 1]` whose Minkowski dimension lies within `ε > 0` of any target in `[0, 1]`,
- `n`-fold Euclidean power sets `euclideanPowSet n A` and the final Corollary constructing
  bounded nonempty subsets of `ℝⁿ` (`n > a`) whose Minkowski dimension is within `ε > 0` of any
  `a > 0`, as well as sets of exact rational dimension `q ≥ 0` in `ℝⁿ` (`n ≥ q`).

## Main declarations

* `baseRestrictedSet`, `euclideanBaseRestrictedSet`,
  `baseRestrictedSet_subset_Icc`, `baseRestrictedSet_univ`,
  `ballCoverNumber_baseRestrictedSet_le`, `pow_le_ballCoverNumber_baseRestrictedSet`,
  `hasMinkowskiDim_baseRestrictedSet`, `minkowskiDim_baseRestrictedSet`,
  `minkowskiDim_baseRestrictedSet_eq_logb`,
  `hasMinkowskiDim_euclideanBaseRestrictedSet`,
  `minkowskiDim_euclideanBaseRestrictedSet`
* `cantorSet_eq_baseRestrictedSet`, `hasMinkowskiDim_cantorSet`,
  `minkowskiDim_cantorSet`
* `exists_subset_Icc_hasMinkowskiDim_div_of_lt`,
  `exists_subset_Icc_hasMinkowskiDim_div`,
  `exists_subset_Icc_hasMinkowskiDim_rat`,
  `exists_subset_Icc_hasMinkowskiDim_close`
* `euclideanPowSet`, `dyadicCoverNumber_euclideanPowSet`,
  `dyadicLogRatio_euclideanPowSet`, `hasMinkowskiDim_euclideanPowSet`,
  `minkowskiDim_euclideanPowSet`,
  `exists_subset_euclidean_hasMinkowskiDim_close`,
  `exists_subset_euclidean_minkowskiDim_close`,
  `exists_subset_euclidean_hasMinkowskiDim_rat`

## Source correspondence

* Supplementary (`arXiv:2102.13050v1` Section 4.2, removed from compiled `arXiv:2102.13050v2`
  `main.tex`):
  - Lemma `\label{mink dim and deg freedom}` and equation `\label{minkdimfreedomeq}`:
    `baseRestrictedSet`, `euclideanBaseRestrictedSet`, `ballCoverNumber_baseRestrictedSet_le`,
    `pow_le_ballCoverNumber_baseRestrictedSet`, `hasMinkowskiDim_baseRestrictedSet`,
    `minkowskiDim_baseRestrictedSet`, `minkowskiDim_baseRestrictedSet_eq_logb`,
    `hasMinkowskiDim_euclideanBaseRestrictedSet`, `minkowskiDim_euclideanBaseRestrictedSet`
  - Cantor set example and `[0, 1]` approximation remark: `cantorSet_eq_baseRestrictedSet`,
    `hasMinkowskiDim_cantorSet`, `minkowskiDim_cantorSet`,
    `exists_subset_Icc_hasMinkowskiDim_rat`, `exists_subset_Icc_hasMinkowskiDim_close`
  - Theorem `\label{qdimepsthm}`: `exists_subset_Icc_hasMinkowskiDim_div_of_lt`,
    `exists_subset_Icc_hasMinkowskiDim_div`
  - Corollary and rational-dimension note: `euclideanPowSet`, `dyadicCoverNumber_euclideanPowSet`,
    `dyadicLogRatio_euclideanPowSet`, `hasMinkowskiDim_euclideanPowSet`,
    `minkowskiDim_euclideanPowSet`, `exists_subset_euclidean_hasMinkowskiDim_close`,
    `exists_subset_euclidean_minkowskiDim_close`, `exists_subset_euclidean_hasMinkowskiDim_rat`
-/

@[expose] public section

namespace Papers.arxiv_2102_13050

open Bornology Filter Set
open scoped Topology

/-! ### Isometric Bridge Between `ℝ` and `EuclideanSpace ℝ (Fin 1)` -/

section OneDimensionalBridge

private lemma dist_toLp_fin_one (x y : ℝ) :
    dist (WithLp.toLp 2 (fun _ : Fin 1 ↦ x)) (WithLp.toLp 2 (fun _ : Fin 1 ↦ y)) = dist x y := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_one]
  exact Real.sqrt_sq dist_nonneg

private lemma isBounded_image_toLp_fin_one {A : Set ℝ} (hA : Bornology.IsBounded A) :
    Bornology.IsBounded ((fun x : ℝ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ x)) '' A) := by
  rw [Metric.isBounded_iff] at hA ⊢
  obtain ⟨C, hC⟩ := hA
  refine ⟨C, ?_⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  rw [dist_toLp_fin_one]
  exact hC hx hy

private lemma ballCoverNumber_image_toLp_fin_one {A : Set ℝ} (hA : Bornology.IsBounded A)
    {ε : ℝ} (hε : 0 < ε) :
    ballCoverNumber ((fun x : ℝ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ x)) '' A) ε =
      ballCoverNumber A ε := by
  classical
  let f : ℝ → EuclideanSpace ℝ (Fin 1) := fun x ↦ WithLp.toLp 2 (fun _ ↦ x)
  have hA_tb : TotallyBounded A :=
    (hasFiniteUpperBoxDim_and_upperBoxDim_le_real hA).1.totallyBounded
  have hfA_tb : TotallyBounded (f '' A) :=
    (hasFiniteUpperBoxDim_of_isBounded_euclidean (isBounded_image_toLp_fin_one hA)).totallyBounded
  obtain ⟨C, hC_card, hC_cov, hC_min⟩ :=
    exists_finset_closedBall_cover_card_eq_ballCoverNumber hA_tb hε
  obtain ⟨D, hD_card, hD_cov, hD_min⟩ :=
    exists_finset_closedBall_cover_card_eq_ballCoverNumber hfA_tb hε
  refine le_antisymm ?_ ?_
  · have hcov : f '' A ⊆ ⋃ z ∈ C.image f, Metric.closedBall z ε := by
      rintro _ ⟨x, hxA, rfl⟩
      obtain ⟨c, hcC, hxc⟩ := Set.mem_iUnion₂.mp (hC_cov hxA)
      refine Set.mem_iUnion₂.mpr ⟨f c, Finset.mem_image_of_mem f hcC, ?_⟩
      rw [Metric.mem_closedBall, dist_toLp_fin_one]
      exact Metric.mem_closedBall.mp hxc
    exact (hD_min (C.image f) hcov).trans (Finset.card_image_le.trans_eq hC_card)
  · have hcov : A ⊆ ⋃ c ∈ D.image (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0),
        Metric.closedBall c ε := by
      intro x hxA
      obtain ⟨z, hzD, hfxz⟩ := Set.mem_iUnion₂.mp (hD_cov (Set.mem_image_of_mem f hxA))
      have hfz : f (z 0) = z := by
        apply WithLp.ofLp_injective 2
        ext i
        rw [Fin.eq_zero i]
      refine Set.mem_iUnion₂.mpr ⟨z 0, Finset.mem_image_of_mem _ hzD, ?_⟩
      rw [Metric.mem_closedBall, ← dist_toLp_fin_one]
      change dist (f x) (f (z 0)) ≤ ε
      rw [hfz]
      exact Metric.mem_closedBall.mp hfxz
    exact (hC_min _ hcov).trans (Finset.card_image_le.trans_eq hD_card)

private lemma hasMinkowskiDim_image_toLp_fin_one_iff {A : Set ℝ} (hA : Bornology.IsBounded A)
    {d : ℝ} :
    HasMinkowskiDim ((fun x : ℝ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ x)) '' A) d ↔
      HasMinkowskiDim A d := by
  rw [hasMinkowskiDim_iff, hasMinkowskiDim_iff]
  refine tendsto_congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  rw [minkowskiLogRatio_def, minkowskiLogRatio_def, ballCoverNumber_image_toLp_fin_one hA hε]

end OneDimensionalBridge

/-! ### Base-Restricted Digit Sets and Minkowski Dimension via Degrees of Freedom -/

section BaseRestrictedSets

/-- Subset of `[0, 1]` consisting of all real numbers admitting a base-`d` expansion
`Real.ofDigits a` whose digits `a i` all belong to `D ⊆ Fin d`. -/
def baseRestrictedSet (d : ℕ) (D : Set (Fin d)) : Set ℝ :=
  {x : ℝ | ∃ a : ℕ → Fin d, (∀ i, a i ∈ D) ∧ Real.ofDigits a = x}

/-- Definitional unfolding of `baseRestrictedSet`. -/
theorem baseRestrictedSet_def (d : ℕ) (D : Set (Fin d)) :
    baseRestrictedSet d D = {x : ℝ | ∃ a : ℕ → Fin d, (∀ i, a i ∈ D) ∧ Real.ofDigits a = x} :=
  rfl

@[simp, grind =]
theorem mem_baseRestrictedSet_iff {d : ℕ} {D : Set (Fin d)} {x : ℝ} :
    x ∈ baseRestrictedSet d D ↔ ∃ a : ℕ → Fin d, (∀ i, a i ∈ D) ∧ Real.ofDigits a = x :=
  Iff.rfl

@[simp]
theorem baseRestrictedSet_empty (d : ℕ) : baseRestrictedSet d ∅ = ∅ := by
  ext x
  simp

/-- Embedding of `baseRestrictedSet d D` into one-dimensional Euclidean space
`EuclideanSpace ℝ (Fin 1)`. -/
def euclideanBaseRestrictedSet (d : ℕ) (D : Set (Fin d)) : Set (EuclideanSpace ℝ (Fin 1)) :=
  (fun x : ℝ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ x)) '' baseRestrictedSet d D

/-- Definitional unfolding of `euclideanBaseRestrictedSet`. -/
theorem euclideanBaseRestrictedSet_def (d : ℕ) (D : Set (Fin d)) :
    euclideanBaseRestrictedSet d D =
      (fun x : ℝ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ x)) '' baseRestrictedSet d D :=
  rfl

@[simp, grind =]
theorem mem_euclideanBaseRestrictedSet_iff {d : ℕ} {D : Set (Fin d)}
    {z : EuclideanSpace ℝ (Fin 1)} :
    z ∈ euclideanBaseRestrictedSet d D ↔ z 0 ∈ baseRestrictedSet d D := by
  rw [euclideanBaseRestrictedSet_def]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hx
  · intro hz
    refine ⟨z 0, hz, ?_⟩
    apply WithLp.ofLp_injective 2
    ext i
    rw [Fin.eq_zero i]

@[simp]
theorem euclideanBaseRestrictedSet_empty (d : ℕ) : euclideanBaseRestrictedSet d ∅ = ∅ := by
  ext z
  simp

/-- Every base-restricted digit set lies inside the unit interval `[0, 1]`. -/
theorem baseRestrictedSet_subset_Icc (d : ℕ) (D : Set (Fin d)) :
    baseRestrictedSet d D ⊆ Set.Icc 0 1 := by
  rintro _ ⟨a, -, rfl⟩
  exact ⟨Real.ofDigits_nonneg a, Real.ofDigits_le_one a⟩

/-- Every base-restricted digit set is bounded in `ℝ`. -/
theorem isBounded_baseRestrictedSet (d : ℕ) (D : Set (Fin d)) :
    Bornology.IsBounded (baseRestrictedSet d D) :=
  (Metric.isBounded_Icc 0 1).subset (baseRestrictedSet_subset_Icc d D)

/-- If the allowed digit set `D` is nonempty, `baseRestrictedSet d D` is nonempty. -/
theorem nonempty_baseRestrictedSet {d : ℕ} {D : Set (Fin d)} (hD : D.Nonempty) :
    (baseRestrictedSet d D).Nonempty := by
  obtain ⟨d₀, hd₀⟩ := hD
  exact ⟨Real.ofDigits (fun _ ↦ d₀), ⟨fun _ ↦ d₀, fun _ ↦ hd₀, rfl⟩⟩

/-- Every `euclideanBaseRestrictedSet d D` is bounded in `EuclideanSpace ℝ (Fin 1)`. -/
theorem isBounded_euclideanBaseRestrictedSet (d : ℕ) (D : Set (Fin d)) :
    Bornology.IsBounded (euclideanBaseRestrictedSet d D) :=
  isBounded_image_toLp_fin_one (isBounded_baseRestrictedSet d D)

/-- If `D` is nonempty, `euclideanBaseRestrictedSet d D` is nonempty. -/
theorem nonempty_euclideanBaseRestrictedSet {d : ℕ} {D : Set (Fin d)} (hD : D.Nonempty) :
    (euclideanBaseRestrictedSet d D).Nonempty :=
  (nonempty_baseRestrictedSet hD).image _

/-- When `2 ≤ d` and all digits `Set.univ : Set (Fin d)` are permitted, `baseRestrictedSet`
equals the full unit interval `[0, 1]`. -/
theorem baseRestrictedSet_univ {d : ℕ} (hd : 2 ≤ d) :
    baseRestrictedSet d Set.univ = Set.Icc 0 1 := by
  refine Subset.antisymm (baseRestrictedSet_subset_Icc d Set.univ) fun x hx ↦ ?_
  obtain ⟨a, -, rfl⟩ := Real.ofDigits_SurjOn (Nat.lt_of_lt_of_le one_lt_two hd) hx
  exact ⟨a, fun _ ↦ Set.mem_univ _, rfl⟩

private def prefixNat {d : ℕ} (a : ℕ → Fin d) : ℕ → ℕ
  | 0 => 0
  | j + 1 => d * prefixNat a j + (a j : ℕ)

private lemma prefixNat_eq_iff {d : ℕ} (a b : ℕ → Fin d) (j : ℕ) :
    prefixNat a j = prefixNat b j ↔ ∀ i < j, a i = b i := by
  induction j with
  | zero => simp [prefixNat]
  | succ j ih =>
    constructor
    · intro h
      have ha : (a j : ℕ) < d := (a j).isLt
      have hb : (b j : ℕ) < d := (b j).isLt
      change d * prefixNat a j + (a j : ℕ) = d * prefixNat b j + (b j : ℕ) at h
      have hpre : prefixNat a j = prefixNat b j := by
        rcases lt_trichotomy (prefixNat a j) (prefixNat b j) with hlt | heq | hgt
        · have hmul : d * (prefixNat a j + 1) ≤ d * prefixNat b j := Nat.mul_le_mul_left d hlt
          rw [Nat.mul_add, Nat.mul_one] at hmul
          omega
        · exact heq
        · have hmul : d * (prefixNat b j + 1) ≤ d * prefixNat a j := Nat.mul_le_mul_left d hgt
          rw [Nat.mul_add, Nat.mul_one] at hmul
          omega
      have haj : a j = b j := Fin.ext (by rw [hpre] at h; omega)
      intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · exact ih.mp hpre i hlt
      · exact haj
    · intro h
      have hpre : prefixNat a j = prefixNat b j :=
        ih.mpr fun i hi ↦ h i (Nat.lt_succ_of_lt hi)
      have haj : a j = b j := h j (Nat.lt_succ_self j)
      simp [prefixNat, hpre, haj]

private lemma prefixNat_mul_inv_pow {d : ℕ} (hd : 0 < d) (a : ℕ → Fin d) (j : ℕ) :
    (prefixNat a j : ℝ) * ((d : ℝ) ^ j)⁻¹ = ∑ i ∈ Finset.range j, Real.ofDigitsTerm a i := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  induction j with
  | zero => simp [prefixNat]
  | succ j ih =>
    rw [Finset.sum_range_succ, ← ih]
    change ((d * prefixNat a j + (a j : ℕ) : ℕ) : ℝ) * ((d : ℝ) ^ (j + 1))⁻¹ =
      (prefixNat a j : ℝ) * ((d : ℝ) ^ j)⁻¹ + (a j : ℝ) * ((d : ℝ) ^ (j + 1))⁻¹
    push_cast
    rw [pow_succ]
    field_simp [hd0]

private lemma inv_pow_le_dist_ofDigits_of_ne_before {d : ℕ} (hd : 0 < d) {a b : ℕ → Fin d}
    {j : ℕ} (hne : ∃ i < j, a i ≠ b i) (htail : ∀ i, a (i + j) = b (i + j)) :
    ((d : ℝ) ^ j)⁻¹ ≤ dist (Real.ofDigits a) (Real.ofDigits b) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hpow_pos : (0 : ℝ) < ((d : ℝ) ^ j)⁻¹ := inv_pos.mpr (pow_pos hd_pos j)
  have htail_eq : (fun i ↦ a (i + j)) = fun i ↦ b (i + j) := funext htail
  rw [Real.dist_eq, Real.ofDigits_eq_sum_add_ofDigits a j, Real.ofDigits_eq_sum_add_ofDigits b j,
    htail_eq, add_sub_add_right_eq_sub, ← prefixNat_mul_inv_pow hd a j,
    ← prefixNat_mul_inv_pow hd b j, ← sub_mul, abs_mul, abs_of_pos hpow_pos]
  have hne_nat : prefixNat a j ≠ prefixNat b j := fun h ↦ by
    obtain ⟨i, hij, hab⟩ := hne
    exact hab ((prefixNat_eq_iff a b j).mp h i hij)
  have h1 : (1 : ℝ) ≤ |(prefixNat a j : ℝ) - (prefixNat b j : ℝ)| := by
    rcases lt_or_gt_of_ne hne_nat with hlt | hgt
    · have hle : (prefixNat a j : ℝ) + 1 ≤ (prefixNat b j : ℝ) := by exact_mod_cast hlt
      rw [abs_of_nonpos (by linarith)]
      linarith
    · have hle : (prefixNat b j : ℝ) + 1 ≤ (prefixNat a j : ℝ) := by exact_mod_cast hgt
      rw [abs_of_nonneg (by linarith)]
      linarith
  simpa only [one_mul] using mul_le_mul_of_nonneg_right h1 hpow_pos.le

/-- Upper bound on the ball covering number of `baseRestrictedSet d D`: whenever
`((d : ℝ) ^ j)⁻¹ ≤ ε` and `0 < ε`, at most `D.ncard ^ j` closed balls of radius `ε` cover
`baseRestrictedSet d D`. -/
theorem ballCoverNumber_baseRestrictedSet_le {d : ℕ} {D : Set (Fin d)} (hD : D.Nonempty)
    (j : ℕ) {ε : ℝ} (hε0 : 0 < ε) (hε : ((d : ℝ) ^ j)⁻¹ ≤ ε) :
    ballCoverNumber (baseRestrictedSet d D) ε ≤ D.ncard ^ j := by
  classical
  obtain ⟨d₀, hd₀⟩ := hD
  let F : Finset (Fin d) := D.toFinset
  have hF_card : F.card = D.ncard := (Set.ncard_eq_toFinset_card' D).symm
  let extSeq : (Fin j → F) → (ℕ → Fin d) :=
    fun p i ↦ if hi : i < j then (p ⟨i, hi⟩).1 else d₀
  let C : Finset ℝ := Finset.univ.image (fun p : Fin j → F ↦ Real.ofDigits (extSeq p))
  have htb : TotallyBounded (baseRestrictedSet d D) :=
    (hasFiniteUpperBoxDim_and_upperBoxDim_le_real
      (isBounded_baseRestrictedSet d D)).1.totallyBounded
  obtain ⟨_, _, _, hmin⟩ := exists_finset_closedBall_cover_card_eq_ballCoverNumber htb hε0
  have hcov : baseRestrictedSet d D ⊆ ⋃ c ∈ C, Metric.closedBall c ε := by
    rintro _ ⟨a, haD, rfl⟩
    let p : Fin j → F := fun k ↦ ⟨a k.1, Set.mem_toFinset.mpr (haD k.1)⟩
    refine Set.mem_iUnion₂.mpr ⟨Real.ofDigits (extSeq p),
      Finset.mem_image_of_mem _ (Finset.mem_univ p), ?_⟩
    rw [Metric.mem_closedBall, Real.dist_eq]
    refine (Real.abs_ofDigits_sub_ofDigits_le fun i hi ↦ ?_).trans hε
    simp [extSeq, hi, p]
  have hcard : C.card ≤ D.ncard ^ j := by
    calc C.card
      _ ≤ (Finset.univ : Finset (Fin j → F)).card := Finset.card_image_le
      _ = F.card ^ j := by simp
      _ = D.ncard ^ j := by rw [hF_card]
  exact (hmin C hcov).trans hcard

/-- Lower bound on the ball covering number of `baseRestrictedSet d D`: whenever `0 < d`,
`0 < ε`, and `2 * ε < ((d : ℝ) ^ j)⁻¹`, at least `D.ncard ^ j` closed balls of radius `ε` are
required to cover `baseRestrictedSet d D`. -/
theorem pow_le_ballCoverNumber_baseRestrictedSet {d : ℕ} (hd : 0 < d) {D : Set (Fin d)}
    (hD : D.Nonempty) (j : ℕ) {ε : ℝ} (hε0 : 0 < ε) (h2ε : 2 * ε < ((d : ℝ) ^ j)⁻¹) :
    D.ncard ^ j ≤ ballCoverNumber (baseRestrictedSet d D) ε := by
  classical
  obtain ⟨d₀, hd₀⟩ := hD
  let F : Finset (Fin d) := D.toFinset
  have hF_card : F.card = D.ncard := (Set.ncard_eq_toFinset_card' D).symm
  let extSeq : (Fin j → F) → (ℕ → Fin d) :=
    fun p i ↦ if hi : i < j then (p ⟨i, hi⟩).1 else d₀
  have hmem : ∀ p : Fin j → F, Real.ofDigits (extSeq p) ∈ baseRestrictedSet d D := fun p ↦
    ⟨extSeq p, fun i ↦ by
      dsimp [extSeq]
      split_ifs with hi
      · exact Set.mem_toFinset.mp (p ⟨i, hi⟩).2
      · exact hd₀, rfl⟩
  have htb : TotallyBounded (baseRestrictedSet d D) :=
    (hasFiniteUpperBoxDim_and_upperBoxDim_le_real
      (isBounded_baseRestrictedSet d D)).1.totallyBounded
  obtain ⟨C, hC_card, hC_cov, _⟩ := exists_finset_closedBall_cover_card_eq_ballCoverNumber htb hε0
  choose center hcenterC hdist using fun p : Fin j → F ↦ Set.mem_iUnion₂.mp (hC_cov (hmem p))
  let U : Finset (Fin j → F) := Finset.univ
  have hinj : Set.InjOn center (U : Set (Fin j → F)) := by
    intro p₁ _ p₂ _ heq
    by_contra hne
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hne
    have hne_before : ∃ i < j, extSeq p₁ i ≠ extSeq p₂ i := by
      refine ⟨k.1, k.2, ?_⟩
      simp only [extSeq, k.2, ↓reduceDIte]
      exact fun hval ↦ hk (Subtype.ext hval)
    have htail : ∀ i, extSeq p₁ (i + j) = extSeq p₂ (i + j) := fun i ↦ by
      have hi : ¬ i + j < j := by omega
      simp [extSeq, hi]
    have hsep := inv_pow_le_dist_ofDigits_of_ne_before hd hne_before htail
    have htri : dist (Real.ofDigits (extSeq p₁)) (Real.ofDigits (extSeq p₂)) ≤ 2 * ε := by
      have hd₁ : dist (Real.ofDigits (extSeq p₁)) (center p₁) ≤ ε :=
        Metric.mem_closedBall.mp (hdist p₁)
      have hd₂ : dist (Real.ofDigits (extSeq p₂)) (center p₁) ≤ ε := by
        rw [heq]
        exact Metric.mem_closedBall.mp (hdist p₂)
      have ht := dist_triangle_right (Real.ofDigits (extSeq p₁)) (Real.ofDigits (extSeq p₂))
        (center p₁)
      linarith
    linarith
  have hmaps : Set.MapsTo center (U : Set (Fin j → F)) (C : Set ℝ) :=
    fun p _ ↦ hcenterC p
  calc D.ncard ^ j
    _ = F.card ^ j := by rw [hF_card]
    _ = U.card := by simp [U]
    _ ≤ C.card := Finset.card_le_card_of_injOn center hmaps hinj
    _ = ballCoverNumber (baseRestrictedSet d D) ε := hC_card

private lemma tendsto_const_div_log_inv_aux (C : ℝ) :
    Filter.Tendsto (fun ε : ℝ ↦ C / Real.log (1 / ε)) (𝓝[>] 0) (𝓝 0) := by
  have hneg : Filter.Tendsto (fun ε : ℝ ↦ -Real.log ε) (𝓝[>] 0) Filter.atTop :=
    Filter.tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  simpa only [one_div, Real.log_inv] using tendsto_const_nhds.div_atTop hneg

/-- For any base `2 ≤ d` and nonempty allowed digit set `D ⊆ Fin d`, `baseRestrictedSet d D`
has standard Minkowski dimension `Real.log (D.ncard : ℝ) / Real.log (d : ℝ)`. -/
theorem hasMinkowskiDim_baseRestrictedSet {d : ℕ} {D : Set (Fin d)} (hd : 2 ≤ d)
    (hD : D.Nonempty) :
    HasMinkowskiDim (baseRestrictedSet d D) (Real.log (D.ncard : ℝ) / Real.log (d : ℝ)) := by
  set X : Set ℝ := baseRestrictedSet d D
  set f : ℕ := D.ncard
  set target : ℝ := Real.log (f : ℝ) / Real.log (d : ℝ)
  have hd_pos : 0 < d := Nat.lt_of_lt_of_le zero_lt_two hd
  have hd1 : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le one_lt_two hd)
  have hlogd_pos : 0 < Real.log (d : ℝ) := Real.log_pos hd1
  have hf_pos : 0 < f := (Set.ncard_pos D.toFinite).mpr hD
  have hlogf_nn : 0 ≤ Real.log (f : ℝ) := Real.log_nonneg (by exact_mod_cast hf_pos)
  rw [hasMinkowskiDim_iff]
  suffices hsub : Filter.Tendsto (fun ε : ℝ ↦ minkowskiLogRatio X ε - target) (𝓝[>] 0) (𝓝 0) by
    simpa only [sub_add_cancel, zero_add] using hsub.add_const target
  refine squeeze_zero_norm' ?_ (tendsto_const_div_log_inv_aux (3 * Real.log (f : ℝ)))
  filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < ((d : ℝ) ^ 2)⁻¹)] with ε ⟨hε0, hε_hi⟩
  have hd2_gt1 : (1 : ℝ) < (d : ℝ) ^ 2 := one_lt_pow₀ hd1 two_ne_zero
  have hε1 : ε < 1 := hε_hi.trans (inv_lt_one_of_one_lt₀ hd2_gt1)
  have hlog_inv_pos : 0 < Real.log (1 / ε) := by
    rw [one_div, Real.log_inv]
    exact neg_pos.mpr (Real.log_neg hε0 hε1)
  set L : ℝ := Real.log (1 / ε) / Real.log (d : ℝ)
  have hL_pos : 0 < L := div_pos hlog_inv_pos hlogd_pos
  have hlog_eq : Real.log (1 / ε) = L * Real.log (d : ℝ) :=
    (div_mul_cancel₀ (Real.log (1 / ε)) hlogd_pos.ne').symm
  set j : ℕ := ⌊L⌋₊
  have h2_lt_L : 2 < L := by
    have hd2_pos : (0 : ℝ) < (d : ℝ) ^ 2 := by positivity
    have h1div_gt : (d : ℝ) ^ 2 < 1 / ε := by
      rw [lt_div_iff₀ hε0]
      simpa only [mul_inv_cancel₀ hd2_pos.ne'] using mul_lt_mul_of_pos_left hε_hi hd2_pos
    have hlog_gt := Real.log_lt_log hd2_pos h1div_gt
    rw [Real.log_pow, Nat.cast_ofNat, hlog_eq] at hlog_gt
    exact lt_of_mul_lt_mul_right hlog_gt hlogd_pos.le
  have hj2 : 2 ≤ j := Nat.le_floor h2_lt_L.le
  have hj_le_L : (j : ℝ) ≤ L := Nat.floor_le hL_pos.le
  have hL_lt_j1 : L < (j : ℝ) + 1 := Nat.lt_floor_add_one L
  have hε_le : ε ≤ ((d : ℝ) ^ j)⁻¹ := by
    have hdj_pos : (0 : ℝ) < (d : ℝ) ^ j := by positivity
    have hlog_le : Real.log ((d : ℝ) ^ j) ≤ Real.log (1 / ε) := by
      rw [Real.log_pow, hlog_eq]
      exact mul_le_mul_of_nonneg_right hj_le_L hlogd_pos.le
    have hpow_le : (d : ℝ) ^ j ≤ 1 / ε :=
      (Real.log_le_log_iff hdj_pos (one_div_pos.mpr hε0)).mp hlog_le
    have hmul_le : (d : ℝ) ^ j * ε ≤ 1 := (le_div_iff₀ hε0).mp hpow_le
    calc ε
      _ = ((d : ℝ) ^ j)⁻¹ * ((d : ℝ) ^ j * ε) := by field_simp [hdj_pos.ne']
      _ ≤ ((d : ℝ) ^ j)⁻¹ * 1 := mul_le_mul_of_nonneg_left hmul_le (inv_nonneg.mpr hdj_pos.le)
      _ = ((d : ℝ) ^ j)⁻¹ := mul_one _
  have hinv_le_ε : ((d : ℝ) ^ (j + 1))⁻¹ ≤ ε := by
    have hdj1_pos : (0 : ℝ) < (d : ℝ) ^ (j + 1) := by positivity
    have hlog_lt : Real.log (1 / ε) < Real.log ((d : ℝ) ^ (j + 1)) := by
      rw [Real.log_pow, Nat.cast_add, Nat.cast_one, hlog_eq]
      exact mul_lt_mul_of_pos_right hL_lt_j1 hlogd_pos
    have hpow_lt : 1 / ε < (d : ℝ) ^ (j + 1) :=
      (Real.log_lt_log_iff (one_div_pos.mpr hε0) hdj1_pos).mp hlog_lt
    have hmul_lt : 1 < (d : ℝ) ^ (j + 1) * ε := (div_lt_iff₀ hε0).mp hpow_lt
    calc ((d : ℝ) ^ (j + 1))⁻¹
      _ = ((d : ℝ) ^ (j + 1))⁻¹ * 1 := (mul_one _).symm
      _ ≤ ((d : ℝ) ^ (j + 1))⁻¹ * ((d : ℝ) ^ (j + 1) * ε) :=
          mul_le_mul_of_nonneg_left hmul_lt.le (inv_nonneg.mpr hdj1_pos.le)
      _ = ε := by field_simp [hdj1_pos.ne']
  have h2ε_lt : 2 * ε < ((d : ℝ) ^ (j - 2))⁻¹ := by
    have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hd2_gt2 : (2 : ℝ) < (d : ℝ) ^ 2 := by nlinarith
    have hj_split : (j - 2) + 2 = j := by omega
    have hpow_eq : ((d : ℝ) ^ j)⁻¹ = ((d : ℝ) ^ 2)⁻¹ * ((d : ℝ) ^ (j - 2))⁻¹ := by
      conv_lhs => rw [← hj_split]
      rw [pow_add, mul_inv, mul_comm]
    calc 2 * ε
      _ ≤ 2 * ((d : ℝ) ^ j)⁻¹ := mul_le_mul_of_nonneg_left hε_le zero_le_two
      _ = (2 * ((d : ℝ) ^ 2)⁻¹) * ((d : ℝ) ^ (j - 2))⁻¹ := by rw [hpow_eq, mul_assoc]
      _ < 1 * ((d : ℝ) ^ (j - 2))⁻¹ := by
          refine mul_lt_mul_of_pos_right ?_ (by positivity)
          exact (mul_inv_lt_iff₀ (by positivity)).mpr (by simpa only [one_mul] using hd2_gt2)
      _ = ((d : ℝ) ^ (j - 2))⁻¹ := one_mul _
  have hcov_up : ballCoverNumber X ε ≤ f ^ (j + 1) :=
    ballCoverNumber_baseRestrictedSet_le hD (j + 1) hε0 hinv_le_ε
  have hcov_lo : f ^ (j - 2) ≤ ballCoverNumber X ε :=
    pow_le_ballCoverNumber_baseRestrictedSet hd_pos hD (j - 2) hε0 h2ε_lt
  have hpow_lo_pos : (0 : ℝ) < ((f ^ (j - 2) : ℕ) : ℝ) := by
    exact_mod_cast Nat.pow_pos hf_pos
  have hcov_pos : (0 : ℝ) < (ballCoverNumber X ε : ℝ) :=
    lt_of_lt_of_le hpow_lo_pos (by exact_mod_cast hcov_lo)
  have hlog_up : Real.log (ballCoverNumber X ε : ℝ) ≤ (L + 3) * Real.log (f : ℝ) := by
    calc Real.log (ballCoverNumber X ε : ℝ)
      _ ≤ Real.log ((f ^ (j + 1) : ℕ) : ℝ) := Real.log_le_log hcov_pos (by exact_mod_cast hcov_up)
      _ = ((j : ℝ) + 1) * Real.log (f : ℝ) := by
          rw [Nat.cast_pow, Real.log_pow, Nat.cast_add, Nat.cast_one]
      _ ≤ (L + 3) * Real.log (f : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith) hlogf_nn
  have hlog_lo : (L - 3) * Real.log (f : ℝ) ≤ Real.log (ballCoverNumber X ε : ℝ) := by
    calc (L - 3) * Real.log (f : ℝ)
      _ ≤ ((j - 2 : ℕ) : ℝ) * Real.log (f : ℝ) := by
          rw [Nat.cast_sub hj2, Nat.cast_ofNat]
          exact mul_le_mul_of_nonneg_right (by linarith) hlogf_nn
      _ = Real.log ((f ^ (j - 2) : ℕ) : ℝ) := by
          rw [Nat.cast_pow, Real.log_pow]
      _ ≤ Real.log (ballCoverNumber X ε : ℝ) :=
          Real.log_le_log hpow_lo_pos (by exact_mod_cast hcov_lo)
  have hdiv_up : minkowskiLogRatio X ε ≤ target + (3 * Real.log (f : ℝ)) / Real.log (1 / ε) := by
    rw [minkowskiLogRatio_def]
    calc Real.log (ballCoverNumber X ε : ℝ) / Real.log (1 / ε)
      _ ≤ ((L + 3) * Real.log (f : ℝ)) / Real.log (1 / ε) :=
          div_le_div_of_nonneg_right hlog_up hlog_inv_pos.le
      _ = target + (3 * Real.log (f : ℝ)) / Real.log (1 / ε) := by
          rw [hlog_eq]
          dsimp [target]
          field_simp [hL_pos.ne', hlogd_pos.ne']
  have hdiv_lo : target - (3 * Real.log (f : ℝ)) / Real.log (1 / ε) ≤ minkowskiLogRatio X ε := by
    rw [minkowskiLogRatio_def]
    calc target - (3 * Real.log (f : ℝ)) / Real.log (1 / ε)
      _ = ((L - 3) * Real.log (f : ℝ)) / Real.log (1 / ε) := by
          rw [hlog_eq]
          dsimp [target]
          field_simp [hL_pos.ne', hlogd_pos.ne']
      _ ≤ Real.log (ballCoverNumber X ε : ℝ) / Real.log (1 / ε) :=
          div_le_div_of_nonneg_right hlog_lo hlog_inv_pos.le
  rw [Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- For any base `2 ≤ d` and nonempty allowed digit set `D ⊆ Fin d`, `minkowskiDim
(baseRestrictedSet d D) = Real.log (D.ncard : ℝ) / Real.log (d : ℝ)`. -/
theorem minkowskiDim_baseRestrictedSet {d : ℕ} {D : Set (Fin d)} (hd : 2 ≤ d)
    (hD : D.Nonempty) :
    minkowskiDim (baseRestrictedSet d D) = Real.log (D.ncard : ℝ) / Real.log (d : ℝ) :=
  (hasMinkowskiDim_baseRestrictedSet hd hD).minkowskiDim_eq

/-- Base-`d` logarithm formulation `minkowskiDim (baseRestrictedSet d D) =
Real.logb (d : ℝ) (D.ncard : ℝ)` for `2 ≤ d` and nonempty `D ⊆ Fin d`. -/
theorem minkowskiDim_baseRestrictedSet_eq_logb {d : ℕ} {D : Set (Fin d)} (hd : 2 ≤ d)
    (hD : D.Nonempty) :
    minkowskiDim (baseRestrictedSet d D) = Real.logb (d : ℝ) (D.ncard : ℝ) := by
  rw [minkowskiDim_baseRestrictedSet hd hD, Real.logb]

/-- One-dimensional Euclidean version: for `2 ≤ d` and nonempty `D ⊆ Fin d`,
`euclideanBaseRestrictedSet d D` has standard Minkowski dimension
`Real.log (D.ncard : ℝ) / Real.log (d : ℝ)`. -/
theorem hasMinkowskiDim_euclideanBaseRestrictedSet {d : ℕ} {D : Set (Fin d)} (hd : 2 ≤ d)
    (hD : D.Nonempty) :
    HasMinkowskiDim (euclideanBaseRestrictedSet d D)
      (Real.log (D.ncard : ℝ) / Real.log (d : ℝ)) := by
  rw [euclideanBaseRestrictedSet_def,
    hasMinkowskiDim_image_toLp_fin_one_iff (isBounded_baseRestrictedSet d D)]
  exact hasMinkowskiDim_baseRestrictedSet hd hD

/-- One-dimensional Euclidean version: for `2 ≤ d` and nonempty `D ⊆ Fin d`,
`minkowskiDim (euclideanBaseRestrictedSet d D) =
Real.log (D.ncard : ℝ) / Real.log (d : ℝ)`. -/
theorem minkowskiDim_euclideanBaseRestrictedSet {d : ℕ} {D : Set (Fin d)} (hd : 2 ≤ d)
    (hD : D.Nonempty) :
    minkowskiDim (euclideanBaseRestrictedSet d D) =
      Real.log (D.ncard : ℝ) / Real.log (d : ℝ) :=
  (hasMinkowskiDim_euclideanBaseRestrictedSet hd hD).minkowskiDim_eq

end BaseRestrictedSets

/-! ### Minkowski Dimension of the Ternary Cantor Set -/

section CantorSetDimension

/-- The ternary Cantor set `cantorSet` coincides with `baseRestrictedSet 3 {0, 2}`. -/
theorem cantorSet_eq_baseRestrictedSet :
    cantorSet = baseRestrictedSet 3 ({0, 2} : Set (Fin 3)) := by
  rw [cantorSet_eq_zero_two_ofDigits]
  ext x
  simp only [mem_baseRestrictedSet_iff, Set.mem_ofPred_eq]
  refine exists_congr fun a ↦ and_congr_left fun _ ↦ forall_congr' fun i ↦ ?_
  generalize a i = y
  fin_cases y <;> simp

/-- The ternary Cantor set `cantorSet ⊆ ℝ` has standard Minkowski dimension
`Real.log 2 / Real.log 3`. -/
theorem hasMinkowskiDim_cantorSet : HasMinkowskiDim cantorSet (Real.log 2 / Real.log 3) := by
  have hcard : (({0, 2} : Set (Fin 3)).ncard : ℝ) = 2 := by
    rw [Set.ncard_pair (by decide : (0 : Fin 3) ≠ 2), Nat.cast_ofNat]
  have hne : ({0, 2} : Set (Fin 3)).Nonempty := ⟨0, by simp⟩
  have hdim := hasMinkowskiDim_baseRestrictedSet (d := 3) (D := {0, 2}) (by omega) hne
  rw [← cantorSet_eq_baseRestrictedSet, hcard, Nat.cast_ofNat] at hdim
  exact hdim

/-- Exact Minkowski dimension of the ternary Cantor set:
`minkowskiDim cantorSet = Real.log 2 / Real.log 3`. -/
theorem minkowskiDim_cantorSet : minkowskiDim cantorSet = Real.log 2 / Real.log 3 :=
  hasMinkowskiDim_cantorSet.minkowskiDim_eq

end CantorSetDimension

/-! ### Subsets of `[0, 1]` of Arbitrary Rational Minkowski Dimension -/

section UnitIntervalRationalDimensions

/-- For any natural numbers `r ≤ s` with `0 < s`, there exists a nonempty subset `X ⊆ [0, 1]`
whose standard Minkowski dimension exists and equals `(r : ℝ) / (s : ℝ)`. -/
theorem exists_subset_Icc_hasMinkowskiDim_div {r s : ℕ} (hrs : r ≤ s) (hs : 0 < s) :
    ∃ X : Set ℝ, X ⊆ Set.Icc 0 1 ∧ X.Nonempty ∧
      HasMinkowskiDim X ((r : ℝ) / (s : ℝ)) ∧ minkowskiDim X = (r : ℝ) / (s : ℝ) := by
  have hd : 2 ≤ 2 ^ s := by
    simpa only [pow_one] using Nat.pow_le_pow_right two_pos hs
  have hpow_le : 2 ^ r ≤ 2 ^ s := Nat.pow_le_pow_right two_pos hrs
  let emb : Fin (2 ^ r) ↪ Fin (2 ^ s) := ⟨Fin.castLE hpow_le, Fin.castLE_injective hpow_le⟩
  let F : Finset (Fin (2 ^ s)) := Finset.univ.map emb
  let D : Set (Fin (2 ^ s)) := (F : Set (Fin (2 ^ s)))
  have hD_card : D.ncard = 2 ^ r := by
    rw [Set.ncard_coe_finset]
    simp [F]
  have hD_ne : D.Nonempty := by
    refine (Set.ncard_pos D.toFinite).mp ?_
    rw [hD_card]
    exact Nat.pow_pos two_pos
  have hhas := hasMinkowskiDim_baseRestrictedSet hd hD_ne
  have hlog_eq :
      Real.log (D.ncard : ℝ) / Real.log ((2 ^ s : ℕ) : ℝ) = (r : ℝ) / (s : ℝ) := by
    rw [hD_card, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Real.log_pow,
      mul_div_mul_right (r : ℝ) (s : ℝ) (Real.log_pos one_lt_two).ne']
  rw [hlog_eq] at hhas
  exact ⟨baseRestrictedSet (2 ^ s) D, baseRestrictedSet_subset_Icc _ _,
    nonempty_baseRestrictedSet hD_ne, hhas, hhas.minkowskiDim_eq⟩

/-- Strict-inequality specialization (`r < s`): for any natural numbers `r < s`, there exists a
nonempty subset `X ⊆ [0, 1]` whose standard Minkowski dimension exists and equals
`(r : ℝ) / (s : ℝ)`. -/
theorem exists_subset_Icc_hasMinkowskiDim_div_of_lt {r s : ℕ} (hrs : r < s) :
    ∃ X : Set ℝ, X ⊆ Set.Icc 0 1 ∧ X.Nonempty ∧
      HasMinkowskiDim X ((r : ℝ) / (s : ℝ)) ∧ minkowskiDim X = (r : ℝ) / (s : ℝ) :=
  exists_subset_Icc_hasMinkowskiDim_div hrs.le (Nat.zero_lt_of_lt hrs)

/-- For every rational number `q` with `0 ≤ q ≤ 1`, there exists a nonempty subset `X ⊆ [0, 1]`
whose standard Minkowski dimension exists and equals `(q : ℝ)`. -/
theorem exists_subset_Icc_hasMinkowskiDim_rat {q : ℚ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    ∃ X : Set ℝ, X ⊆ Set.Icc 0 1 ∧ X.Nonempty ∧
      HasMinkowskiDim X (q : ℝ) ∧ minkowskiDim X = (q : ℝ) := by
  have hnum_nn : 0 ≤ q.num := Rat.num_nonneg.mpr hq0
  have hnum_le : q.num.toNat ≤ q.den := by
    have hq1_real : (q : ℝ) ≤ 1 := by exact_mod_cast hq1
    rw [Rat.cast_def, div_le_one (Nat.cast_pos.mpr q.den_pos)] at hq1_real
    have hle : q.num ≤ (q.den : ℤ) := by exact_mod_cast hq1_real
    omega
  obtain ⟨X, hX_sub, hX_ne, hX_dim, hX_eq⟩ :=
    exists_subset_Icc_hasMinkowskiDim_div hnum_le q.den_pos
  have hq_eq : ((q.num.toNat : ℝ) / (q.den : ℝ)) = (q : ℝ) := by
    have hcast : ((q.num.toNat : ℤ) : ℝ) = (q.num : ℝ) := by
      congr 1
      exact Int.toNat_of_nonneg hnum_nn
    rw [← Int.cast_natCast q.num.toNat, hcast, ← Rat.cast_def]
  rw [hq_eq] at hX_dim hX_eq
  exact ⟨X, hX_sub, hX_ne, hX_dim, hX_eq⟩

/-- For any target `a ∈ [0, 1]` and tolerance `ε > 0`, there exists a nonempty subset `X ⊆ [0, 1]`
possessing a standard Minkowski dimension `d` with `|d - a| < ε`. -/
theorem exists_subset_Icc_hasMinkowskiDim_close {a ε : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hε : 0 < ε) :
    ∃ X : Set ℝ, X ⊆ Set.Icc 0 1 ∧ X.Nonempty ∧ ∃ d : ℝ, HasMinkowskiDim X d ∧ |d - a| < ε := by
  rcases ha0.eq_or_lt with rfl | ha_pos
  · obtain ⟨X, hX_sub, hX_ne, hX_dim, _⟩ :=
      exists_subset_Icc_hasMinkowskiDim_rat (q := 0) le_rfl zero_le_one
    exact ⟨X, hX_sub, hX_ne, 0, by simpa using hX_dim, by simpa [abs_of_pos hε] using hε⟩
  · obtain ⟨q, hq_lo, hq_hi⟩ := exists_rat_btwn (max_lt ha_pos (sub_lt_self a hε))
    have hq0 : 0 ≤ q := by
      exact_mod_cast (le_max_left 0 (a - ε)).trans hq_lo.le
    have hq1 : q ≤ 1 := by
      exact_mod_cast hq_hi.le.trans ha1
    obtain ⟨X, hX_sub, hX_ne, hX_dim, _⟩ := exists_subset_Icc_hasMinkowskiDim_rat hq0 hq1
    have hsub_lt : a - ε < (q : ℝ) := (le_max_right 0 (a - ε)).trans_lt hq_lo
    exact ⟨X, hX_sub, hX_ne, (q : ℝ), hX_dim, abs_lt.mpr ⟨by linarith, by linarith⟩⟩

end UnitIntervalRationalDimensions

/-! ### `n`-Fold Euclidean Power Sets and Arbitrary Positive Target Dimensions -/

section EuclideanPowerSets

/-- The `n`-fold Cartesian power `A^n` embedded as coordinatewise membership in
`EuclideanSpace ℝ (Fin n)`. -/
def euclideanPowSet (n : ℕ) (A : Set ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {z : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, z i ∈ A}

/-- Definitional unfolding of `euclideanPowSet`. -/
theorem euclideanPowSet_def (n : ℕ) (A : Set ℝ) :
    euclideanPowSet n A = {z : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, z i ∈ A} :=
  rfl

@[simp, grind =]
theorem mem_euclideanPowSet_iff {n : ℕ} {A : Set ℝ} {z : EuclideanSpace ℝ (Fin n)} :
    z ∈ euclideanPowSet n A ↔ ∀ i : Fin n, z i ∈ A :=
  Iff.rfl

private lemma euclideanPowSet_one_eq_image (A : Set ℝ) :
    euclideanPowSet 1 A = (fun x : ℝ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ x)) '' A := by
  ext z
  simp only [mem_euclideanPowSet_iff, Set.mem_image]
  constructor
  · intro hz
    refine ⟨z 0, hz 0, ?_⟩
    apply WithLp.ofLp_injective 2
    ext i
    rw [Fin.eq_zero i]
  · rintro ⟨x, hx, rfl⟩ i
    exact hx

/-- Boundedness is preserved under `euclideanPowSet`. -/
theorem isBounded_euclideanPowSet {n : ℕ} {A : Set ℝ} (hA : Bornology.IsBounded A) :
    Bornology.IsBounded (euclideanPowSet n A) := by
  obtain ⟨R, hR⟩ := hA.subset_closedBall 0
  let R' : ℝ := max R 0
  have hR'_nn : 0 ≤ R' := le_max_right R 0
  refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin n)))
    (r := Real.sqrt ((n : ℝ) * R' ^ 2))).subset fun z hz ↦ ?_
  rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ i : Fin n, ‖z i‖ ^ 2
    _ ≤ ∑ _i : Fin n, R' ^ 2 := Finset.sum_le_sum fun i _ ↦ by
        have hzi : ‖z i‖ ≤ R' := (mem_closedBall_zero_iff.mp (hR (hz i))).trans (le_max_left R 0)
        exact pow_le_pow_left₀ (norm_nonneg _) hzi 2
    _ = (n : ℝ) * R' ^ 2 := by simp

/-- Nonemptiness is preserved under `euclideanPowSet`. -/
theorem nonempty_euclideanPowSet {n : ℕ} {A : Set ℝ} (hA : A.Nonempty) :
    (euclideanPowSet n A).Nonempty := by
  obtain ⟨x, hx⟩ := hA
  exact ⟨WithLp.toLp 2 (fun _ : Fin n ↦ x), fun _ ↦ hx⟩

/-- Exact multiplicativity of the dyadic covering number on `n`-fold Euclidean powers:
`dyadicCoverNumber (euclideanPowSet n A) ε = (dyadicCoverNumber (euclideanPowSet 1 A) ε) ^ n`. -/
theorem dyadicCoverNumber_euclideanPowSet (n : ℕ) {A : Set ℝ} (hA : Bornology.IsBounded A)
    (ε : ℝ) :
    dyadicCoverNumber (euclideanPowSet n A) ε =
      (dyadicCoverNumber (euclideanPowSet 1 A) ε) ^ n := by
  classical
  set m : ℤ := dyadicScale ε
  let S : Set ℤ := (fun x : ℝ ↦ ⌊x * (2 : ℝ) ^ m⌋) '' A
  have hS_eq : S = (fun q : Fin 1 → ℤ ↦ q 0) '' (dyadicIndex m '' euclideanPowSet 1 A) := by
    ext k
    simp only [S, Set.mem_image, mem_euclideanPowSet_iff]
    constructor
    · rintro ⟨x, hxA, rfl⟩
      exact ⟨dyadicIndex m (WithLp.toLp 2 (fun _ : Fin 1 ↦ x)),
        ⟨WithLp.toLp 2 (fun _ : Fin 1 ↦ x), fun _ ↦ hxA, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨z 0, hz 0, rfl⟩
  have hproj_inj : Function.Injective (fun q : Fin 1 → ℤ ↦ q 0) := fun q₁ q₂ h ↦
    funext fun i ↦ by rw [Fin.eq_zero i]; exact h
  have h1_fin : (dyadicIndex m '' euclideanPowSet 1 A).Finite :=
    finite_image_dyadicIndex (isBounded_euclideanPowSet hA) m
  have hS_fin : S.Finite := by
    rw [hS_eq]
    exact h1_fin.image _
  have hS_ncard : S.ncard = dyadicCoverNumber (euclideanPowSet 1 A) ε := by
    rw [hS_eq, Set.ncard_image_of_injective _ hproj_inj,
      dyadicCoverNumber_eq_ncard_image_dyadicIndex (isBounded_euclideanPowSet hA) ε]
  have himg_n : dyadicIndex m '' euclideanPowSet n A = Set.univ.pi (fun _ : Fin n ↦ S) := by
    ext q
    simp only [Set.mem_image, mem_euclideanPowSet_iff, Set.mem_pi, Set.mem_univ, forall_true_left,
      S]
    constructor
    · rintro ⟨z, hz, rfl⟩ i
      exact ⟨z i, hz i, by rw [dyadicIndex_apply]⟩
    · intro hq
      choose w hwA hwq using hq
      refine ⟨WithLp.toLp 2 w, hwA, ?_⟩
      ext i
      rw [dyadicIndex_apply]
      exact hwq i
  let F : Finset ℤ := hS_fin.toFinset
  have hpi_eq : Set.univ.pi (fun _ : Fin n ↦ S) =
      ((Fintype.piFinset fun _ : Fin n ↦ F : Finset (Fin n → ℤ)) : Set (Fin n → ℤ)) := by
    ext q
    simp [F]
  rw [dyadicCoverNumber_eq_ncard_image_dyadicIndex (isBounded_euclideanPowSet hA) ε, himg_n, hpi_eq,
    Set.ncard_coe_finset, Fintype.card_piFinset_const, ← Set.ncard_coe_finset,
    hS_fin.coe_toFinset, hS_ncard]

/-- Exact logarithmic dyadic ratio scaling on `n`-fold Euclidean powers:
`dyadicLogRatio (euclideanPowSet n A) ε = (n : ℝ) * dyadicLogRatio (euclideanPowSet 1 A) ε`. -/
theorem dyadicLogRatio_euclideanPowSet (n : ℕ) {A : Set ℝ} (hA : Bornology.IsBounded A)
    (ε : ℝ) :
    dyadicLogRatio (euclideanPowSet n A) ε =
      (n : ℝ) * dyadicLogRatio (euclideanPowSet 1 A) ε := by
  rw [dyadicLogRatio_def, dyadicLogRatio_def, dyadicCoverNumber_euclideanPowSet n hA ε,
    Nat.cast_pow, Real.log_pow, mul_div_assoc]

/-- If a bounded nonempty set `A ⊆ ℝ` has standard Minkowski dimension `d`, then its `n`-fold
Euclidean power `euclideanPowSet n A ⊆ ℝⁿ` has standard Minkowski dimension `(n : ℝ) * d`.
-/
theorem hasMinkowskiDim_euclideanPowSet (n : ℕ) {A : Set ℝ} {d : ℝ} (hA : Bornology.IsBounded A)
    (hne : A.Nonempty) (hd : HasMinkowskiDim A d) :
    HasMinkowskiDim (euclideanPowSet n A) ((n : ℝ) * d) := by
  have hd1 : HasMinkowskiDim (euclideanPowSet 1 A) d := by
    rw [euclideanPowSet_one_eq_image, hasMinkowskiDim_image_toLp_fin_one_iff hA]
    exact hd
  have ht1 := (hasMinkowskiDim_iff_tendsto_dyadicLogRatio (isBounded_euclideanPowSet hA)
    (nonempty_euclideanPowSet hne)).mp hd1
  rw [hasMinkowskiDim_iff_tendsto_dyadicLogRatio (isBounded_euclideanPowSet hA)
    (nonempty_euclideanPowSet hne)]
  have hfn : dyadicLogRatio (euclideanPowSet n A) =
      fun ε ↦ (n : ℝ) * dyadicLogRatio (euclideanPowSet 1 A) ε :=
    funext (dyadicLogRatio_euclideanPowSet n hA)
  rw [hfn]
  exact tendsto_const_nhds.mul ht1

/-- When a bounded nonempty set `A ⊆ ℝ` possesses a standard Minkowski dimension,
`minkowskiDim (euclideanPowSet n A) = (n : ℝ) * minkowskiDim A`. -/
theorem minkowskiDim_euclideanPowSet (n : ℕ) {A : Set ℝ} (hA : Bornology.IsBounded A)
    (hne : A.Nonempty) (hd : ∃ d, HasMinkowskiDim A d) :
    minkowskiDim (euclideanPowSet n A) = (n : ℝ) * minkowskiDim A := by
  obtain ⟨d, hd⟩ := hd
  rw [(hasMinkowskiDim_euclideanPowSet n hA hne hd).minkowskiDim_eq, hd.minkowskiDim_eq]

/-- For any `a > 0`, `ε > 0`, and `n : ℕ` with `a < n`, there exists a bounded nonempty subset
`X ⊆ EuclideanSpace ℝ (Fin n)` possessing a standard Minkowski dimension `d` with `|d - a| < ε`. -/
theorem exists_subset_euclidean_hasMinkowskiDim_close {a ε : ℝ} {n : ℕ}
    (ha : 0 < a) (hε : 0 < ε) (hn : a < (n : ℝ)) :
    ∃ X : Set (EuclideanSpace ℝ (Fin n)),
      Bornology.IsBounded X ∧ X.Nonempty ∧ ∃ d : ℝ, HasMinkowskiDim X d ∧ |d - a| < ε := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := ha.trans hn
  have han_pos : 0 < a / (n : ℝ) := div_pos ha hn_pos
  have han_lt1 : a / (n : ℝ) < 1 := (div_lt_one hn_pos).mpr hn
  have hεn_pos : 0 < ε / (n : ℝ) := div_pos hε hn_pos
  let lo : ℝ := max 0 (a / (n : ℝ) - ε / (n : ℝ))
  let hi : ℝ := min 1 (a / (n : ℝ) + ε / (n : ℝ))
  have hlo_lt_hi : lo < hi :=
    (max_lt han_pos (sub_lt_self _ hεn_pos)).trans (lt_min han_lt1 (lt_add_of_pos_right _ hεn_pos))
  obtain ⟨q, hq_lo, hq_hi⟩ := exists_rat_btwn hlo_lt_hi
  have hq_pos : 0 < q := by
    exact_mod_cast (le_max_left 0 (a / (n : ℝ) - ε / (n : ℝ))).trans_lt hq_lo
  have hq_lt1 : q < 1 := by
    exact_mod_cast hq_hi.trans_le (min_le_left 1 (a / (n : ℝ) + ε / (n : ℝ)))
  have hnum_pos : 0 < q.num := Rat.num_pos.mpr hq_pos
  have hnum_lt : q.num.toNat < q.den := by
    have hq1_real : (q : ℝ) < 1 := by exact_mod_cast hq_lt1
    rw [Rat.cast_def, div_lt_one (Nat.cast_pos.mpr q.den_pos)] at hq1_real
    have hlt : q.num < (q.den : ℤ) := by exact_mod_cast hq1_real
    omega
  obtain ⟨A, hA_sub, hA_ne, hA_dim, _⟩ := exists_subset_Icc_hasMinkowskiDim_div_of_lt hnum_lt
  have hq_eq : ((q.num.toNat : ℝ) / (q.den : ℝ)) = (q : ℝ) := by
    have hcast : ((q.num.toNat : ℤ) : ℝ) = (q.num : ℝ) := by
      congr 1
      exact Int.toNat_of_nonneg hnum_pos.le
    rw [← Int.cast_natCast q.num.toNat, hcast, ← Rat.cast_def]
  rw [hq_eq] at hA_dim
  have hA_bdd : Bornology.IsBounded A := (Metric.isBounded_Icc 0 1).subset hA_sub
  have hX_dim := hasMinkowskiDim_euclideanPowSet n hA_bdd hA_ne hA_dim
  have hq_gt : a / (n : ℝ) - ε / (n : ℝ) < (q : ℝ) :=
    (le_max_right 0 (a / (n : ℝ) - ε / (n : ℝ))).trans_lt hq_lo
  have hq_lt : (q : ℝ) < a / (n : ℝ) + ε / (n : ℝ) :=
    hq_hi.trans_le (min_le_right 1 (a / (n : ℝ) + ε / (n : ℝ)))
  have habs : |(n : ℝ) * (q : ℝ) - a| < ε := by
    have h1 : a - ε < (n : ℝ) * (q : ℝ) := by
      have hm := mul_lt_mul_of_pos_left hq_gt hn_pos
      have hlhs : (n : ℝ) * (a / (n : ℝ) - ε / (n : ℝ)) = a - ε := by
        field_simp [hn_pos.ne']
      linarith
    have h2 : (n : ℝ) * (q : ℝ) < a + ε := by
      have hm := mul_lt_mul_of_pos_left hq_lt hn_pos
      have hrhs : (n : ℝ) * (a / (n : ℝ) + ε / (n : ℝ)) = a + ε := by
        field_simp [hn_pos.ne']
      linarith
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  exact ⟨euclideanPowSet n A, isBounded_euclideanPowSet hA_bdd, nonempty_euclideanPowSet hA_ne,
    (n : ℝ) * (q : ℝ), hX_dim, habs⟩

/-- Direct `minkowskiDim` formulation: for any `a > 0`, `ε > 0`, and `n : ℕ` with `a < n`,
there exists a bounded nonempty subset `X ⊆ EuclideanSpace ℝ (Fin n)` whose standard Minkowski
dimension exists and satisfies `|minkowskiDim X - a| < ε`. -/
theorem exists_subset_euclidean_minkowskiDim_close {a ε : ℝ} {n : ℕ}
    (ha : 0 < a) (hε : 0 < ε) (hn : a < (n : ℝ)) :
    ∃ X : Set (EuclideanSpace ℝ (Fin n)),
      Bornology.IsBounded X ∧ X.Nonempty ∧
      HasMinkowskiDim X (minkowskiDim X) ∧ |minkowskiDim X - a| < ε := by
  obtain ⟨X, hX_bdd, hX_ne, d, hd, habs⟩ :=
    exists_subset_euclidean_hasMinkowskiDim_close ha hε hn
  have heq : minkowskiDim X = d := hd.minkowskiDim_eq
  rw [← heq] at hd habs
  exact ⟨X, hX_bdd, hX_ne, hd, habs⟩

/-- Exact rational Minkowski dimension in `ℝⁿ`: for every nonnegative rational `q` and every
ambient dimension `n : ℕ` with `(q : ℝ) ≤ n`, there exists a bounded nonempty subset
`X ⊆ EuclideanSpace ℝ (Fin n)` whose standard Minkowski dimension exists and equals `(q : ℝ)`. -/
theorem exists_subset_euclidean_hasMinkowskiDim_rat {q : ℚ} {n : ℕ}
    (hq : 0 ≤ q) (hn : (q : ℝ) ≤ (n : ℝ)) :
    ∃ X : Set (EuclideanSpace ℝ (Fin n)),
      Bornology.IsBounded X ∧ X.Nonempty ∧
      HasMinkowskiDim X (q : ℝ) ∧ minkowskiDim X = (q : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have hq0 : q = 0 := by
      have hle : q ≤ 0 := by exact_mod_cast hn
      exact le_antisymm hle hq
    subst hq0
    have hA_bdd : Bornology.IsBounded (Set.Icc (0 : ℝ) 1) := Metric.isBounded_Icc 0 1
    have hA_ne : (Set.Icc (0 : ℝ) 1).Nonempty := ⟨0, le_rfl, zero_le_one⟩
    have hdim : HasMinkowskiDim (euclideanPowSet 0 (Set.Icc (0 : ℝ) 1)) ((0 : ℚ) : ℝ) := by
      simpa only [Nat.cast_zero, zero_mul, Rat.cast_zero] using
        hasMinkowskiDim_euclideanPowSet 0 hA_bdd hA_ne hasMinkowskiDim_Icc_zero_one
    exact ⟨euclideanPowSet 0 (Set.Icc 0 1), isBounded_euclideanPowSet hA_bdd,
      nonempty_euclideanPowSet hA_ne, hdim, hdim.minkowskiDim_eq⟩
  · let q' : ℚ := q / (n : ℚ)
    have hn_rat_pos : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr hn_pos
    have hq'0 : 0 ≤ q' := div_nonneg hq hn_rat_pos.le
    have hq'1 : q' ≤ 1 := (div_le_one hn_rat_pos).mpr (by exact_mod_cast hn)
    obtain ⟨A, hA_sub, hA_ne, hA_dim, _⟩ := exists_subset_Icc_hasMinkowskiDim_rat hq'0 hq'1
    have hA_bdd : Bornology.IsBounded A := (Metric.isBounded_Icc 0 1).subset hA_sub
    have hX_dim := hasMinkowskiDim_euclideanPowSet n hA_bdd hA_ne hA_dim
    have hmul_eq : (n : ℝ) * (q' : ℝ) = (q : ℝ) := by
      dsimp [q']
      push_cast
      exact mul_div_cancel₀ (q : ℝ) (Nat.cast_ne_zero.mpr hn_pos.ne')
    rw [hmul_eq] at hX_dim
    exact ⟨euclideanPowSet n A, isBounded_euclideanPowSet hA_bdd, nonempty_euclideanPowSet hA_ne,
      hX_dim, hX_dim.minkowskiDim_eq⟩

end EuclideanPowerSets

end Papers.arxiv_2102_13050

end

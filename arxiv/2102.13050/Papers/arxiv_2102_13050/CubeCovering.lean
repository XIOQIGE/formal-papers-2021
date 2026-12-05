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


public import Papers.arxiv_2102_13050.MinkowskiDimension

/-!
# Centered Cubes, Doubling Lemma, Dyadic Scale, and Dyadic Cube Covers

Formalizes Section 2 cube covering numbers (Definition 2.1), the cube covering doubling bound
(Lemma 2.3), and dyadic scale quantization `dyadicScale`, half-open dyadic cubes `dyadicCube`,
and dyadic covering numbers `dyadicCoverNumber` (Lemma 2.4) of Machiel van Frankenhuijsen and
Clayton Moore Williams, *The Fractal Dimension of Product Sets* (arXiv:2102.13050v2).
Supplementary v1 declarations—the ball-vs-cube covering comparisons and closed dyadic cubes
`closedDyadicCube` / `closedDyadicCoverNumber`—are retained for compatibility.

## Main declarations

* `centeredCube`, `cubeCoverNumber`, `cubeCoverNumber_div_le_pow_mul_cubeCoverNumber`,
  `cubeCoverNumber_le_two_pow_mul_cubeCoverNumber_two_mul`
* Supplementary v1 ball-vs-cube comparisons:
  `closedBall_half_subset_centeredCube`, `centeredCube_subset_closedBall`,
  `cubeCoverNumber_le_ballCoverNumber_half`, `ballCoverNumber_sqrt_half_le_cubeCoverNumber`,
  `cubeCoverNumber_two_mul_le_ballCoverNumber`, `cubeCoverNumber_le_two_pow_mul_ballCoverNumber`,
  `ballCoverNumber_le_mul_cubeCoverNumber`
* `dyadicScale`, `dyadicScale_spec`, `dyadicScale_eq_iff`, `dyadicScale_two_pow_neg`,
  `dyadicCube`, `dyadicIndex`, `dyadicCoverNumber`,
  `dyadicCoverNumber_eq_ncard_image_dyadicIndex`, `dyadicCoverNumber_two_pow_neg_succ_le`
* Supplementary v1 closed dyadic cubes: `closedDyadicCube`, `closedDyadicCoverNumber`

## Source correspondence

* `main.tex` (arXiv:2102.13050v2):
  - Section 2 (`\label{coveringnum}`, lines 199–201): `centeredCube`, `cubeCoverNumber`
  - Section 2 (`\label{doubling lemma}`, lines 216–224):
    `cubeCoverNumber_div_le_pow_mul_cubeCoverNumber`,
    `cubeCoverNumber_le_two_pow_mul_cubeCoverNumber_two_mul`
  - Section 2 (`\label{dyadic cubes lemma}`, lines 225–237): `dyadicScale`,
    `dyadicScale_two_pow_neg`, `dyadicCube`, `dyadicIndex`, `dyadicCoverNumber`,
    `dyadicCoverNumber_two_pow_neg_succ_le`
  - Supplementary v1 results retained for compatibility (`arXiv:2102.13050v1`): ball-vs-cube
    comparisons (`\label{ballorsquare}`) and `closedDyadicCube` / `closedDyadicCoverNumber`
-/

@[expose] public section

namespace Papers.arxiv_2102_13050

open Bornology Filter Set
open scoped Topology


/-! ### Closed Cubes and Ball-vs-Cube Covering Comparisons -/

section CenteredCubes

/-- Closed axis-aligned cube of side length `ε` centered at `c` in `EuclideanSpace ℝ (Fin k)`. -/
def centeredCube {k : ℕ} (c : EuclideanSpace ℝ (Fin k)) (ε : ℝ) :
    Set (EuclideanSpace ℝ (Fin k)) :=
  {x | ∀ i : Fin k, |x i - c i| ≤ ε / 2}

/-- Definitional unfolding of `centeredCube`. -/
theorem centeredCube_def {k : ℕ} (c : EuclideanSpace ℝ (Fin k)) (ε : ℝ) :
    centeredCube c ε = {x : EuclideanSpace ℝ (Fin k) | ∀ i : Fin k, |x i - c i| ≤ ε / 2} :=
  rfl

@[simp, grind =] theorem mem_centeredCube_iff {k : ℕ} {c x : EuclideanSpace ℝ (Fin k)} {ε : ℝ} :
    x ∈ centeredCube c ε ↔ ∀ i : Fin k, |x i - c i| ≤ ε / 2 :=
  Iff.rfl

/-- Monotonicity of `centeredCube` in the side length `ε`. -/
theorem centeredCube_mono {k : ℕ} (c : EuclideanSpace ℝ (Fin k)) {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    centeredCube c ε₁ ⊆ centeredCube c ε₂ := fun _ hx i ↦
  (hx i).trans (div_le_div_of_nonneg_right hε zero_le_two)

/-- For `0 ≤ ε`, the center `c` lies in `centeredCube c ε`. -/
theorem self_mem_centeredCube {k : ℕ} (c : EuclideanSpace ℝ (Fin k)) {ε : ℝ} (hε : 0 ≤ ε) :
    c ∈ centeredCube c ε := fun i ↦ by
  simpa only [sub_self, abs_zero] using div_nonneg hε zero_le_two

/-- Every closed ball of radius `ε / 2` is contained in the centered cube of side length `ε`. -/
theorem closedBall_half_subset_centeredCube {k : ℕ} (c : EuclideanSpace ℝ (Fin k)) (ε : ℝ) :
    Metric.closedBall c (ε / 2) ⊆ centeredCube c ε := fun x hx i ↦ by
  rw [Metric.mem_closedBall, dist_eq_norm] at hx
  have hle : |x i - c i| ≤ ‖x - c‖ := by
    simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (x - c) i
  exact hle.trans hx

/-- Every centered cube of side length `ε ≥ 0` is contained in the closed ball of radius
`Real.sqrt k * ε / 2`. -/
theorem centeredCube_subset_closedBall {k : ℕ} (c : EuclideanSpace ℝ (Fin k)) {ε : ℝ}
    (hε : 0 ≤ ε) : centeredCube c ε ⊆ Metric.closedBall c (Real.sqrt k * ε / 2) := fun x hx ↦ by
  rw [Metric.mem_closedBall, EuclideanSpace.dist_eq]
  have hsum : ∑ i : Fin k, dist (x i) (c i) ^ 2 ≤ (k : ℝ) * (ε / 2) ^ 2 := by
    calc ∑ i : Fin k, dist (x i) (c i) ^ 2
      _ ≤ ∑ _i : Fin k, (ε / 2) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          rw [Real.dist_eq, sq_abs]
          exact sq_le_sq' (abs_le.mp (hx i)).1 (abs_le.mp (hx i)).2
      _ = (k : ℝ) * (ε / 2) ^ 2 := by simp
  calc Real.sqrt (∑ i : Fin k, dist (x i) (c i) ^ 2)
    _ ≤ Real.sqrt ((k : ℝ) * (ε / 2) ^ 2) := Real.sqrt_le_sqrt hsum
    _ = Real.sqrt k * (ε / 2) := by
        rw [Real.sqrt_mul (Nat.cast_nonneg k), Real.sqrt_sq (div_nonneg hε zero_le_two)]
    _ = Real.sqrt k * ε / 2 := by ring

/-- Minimum number of closed cubes of side length `ε` needed to cover `A`. -/
noncomputable def cubeCoverNumber {k : ℕ} (A : Set (EuclideanSpace ℝ (Fin k))) (ε : ℝ) : ℕ :=
  sInf {m : ℕ | ∃ C : Finset (EuclideanSpace ℝ (Fin k)),
    C.card = m ∧ A ⊆ ⋃ c ∈ C, centeredCube c ε}

/-- Definitional unfolding of `cubeCoverNumber`. -/
theorem cubeCoverNumber_def {k : ℕ} (A : Set (EuclideanSpace ℝ (Fin k))) (ε : ℝ) :
    cubeCoverNumber A ε = sInf {m : ℕ | ∃ C : Finset (EuclideanSpace ℝ (Fin k)),
      C.card = m ∧ A ⊆ ⋃ c ∈ C, centeredCube c ε} :=
  rfl

@[simp] theorem cubeCoverNumber_empty {k : ℕ} (ε : ℝ) :
    cubeCoverNumber (∅ : Set (EuclideanSpace ℝ (Fin k))) ε = 0 := by
  have h0 : 0 ∈ {m : ℕ | ∃ C : Finset (EuclideanSpace ℝ (Fin k)),
      C.card = m ∧ (∅ : Set (EuclideanSpace ℝ (Fin k))) ⊆ ⋃ c ∈ C, centeredCube c ε} :=
    ⟨∅, Finset.card_empty, empty_subset _⟩
  exact Nat.eq_zero_of_le_zero (Nat.sInf_le h0)

/-- Any finite cover of `A` by centered cubes of side length `ε` upper-bounds
`cubeCoverNumber A ε`. -/
theorem cubeCoverNumber_le_of_cover {k : ℕ} {A : Set (EuclideanSpace ℝ (Fin k))} {ε : ℝ}
    {C : Finset (EuclideanSpace ℝ (Fin k))} (hC : A ⊆ ⋃ c ∈ C, centeredCube c ε) :
    cubeCoverNumber A ε ≤ C.card :=
  Nat.sInf_le ⟨C, rfl, hC⟩

private lemma exists_finset_cube_cover {k : ℕ} {A : Set (EuclideanSpace ℝ (Fin k))}
    (hA : Bornology.IsBounded A) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : Finset (EuclideanSpace ℝ (Fin k)),
      C.card = ballCoverNumber A (ε / 2) ∧ A ⊆ ⋃ c ∈ C, centeredCube c ε := by
  obtain ⟨C, hC_card, hC_cov, _⟩ := exists_finset_closedBall_cover_card_eq_ballCoverNumber
    (hasFiniteUpperBoxDim_of_isBounded_euclidean hA).totallyBounded (half_pos hε)
  refine ⟨C, hC_card, hC_cov.trans ?_⟩
  exact iUnion₂_mono fun c _ ↦ closedBall_half_subset_centeredCube c ε

/-- For bounded `A` and `0 < ε`, there exists a finite cover of `A` by `cubeCoverNumber A ε`
centered cubes of side length `ε`. -/
theorem exists_finset_cube_cover_card_eq_cubeCoverNumber {k : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin k))} (hA : Bornology.IsBounded A) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : Finset (EuclideanSpace ℝ (Fin k)),
      C.card = cubeCoverNumber A ε ∧ A ⊆ ⋃ c ∈ C, centeredCube c ε := by
  obtain ⟨C₀, _, hC₀⟩ := exists_finset_cube_cover hA hε
  have hne : {m : ℕ | ∃ C : Finset (EuclideanSpace ℝ (Fin k)),
      C.card = m ∧ A ⊆ ⋃ c ∈ C, centeredCube c ε}.Nonempty :=
    ⟨C₀.card, C₀, rfl, hC₀⟩
  exact Nat.sInf_mem hne

/-- A nonempty bounded subset requires at least one centered cube of side `ε > 0` to cover it. -/
theorem cubeCoverNumber_pos_of_nonempty {k : ℕ} {A : Set (EuclideanSpace ℝ (Fin k))}
    (hA : Bornology.IsBounded A) (hne : A.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    0 < cubeCoverNumber A ε := by
  obtain ⟨C, hcard, hcov⟩ := exists_finset_cube_cover_card_eq_cubeCoverNumber hA hε
  obtain ⟨x, hx⟩ := hne
  obtain ⟨c, hcC, _⟩ := mem_iUnion₂.mp (hcov hx)
  rw [← hcard]
  exact Finset.card_pos.mpr ⟨c, hcC⟩

/-- Monotonicity of `cubeCoverNumber` with respect to set inclusion on bounded sets. -/
theorem cubeCoverNumber_mono {k : ℕ} {A B : Set (EuclideanSpace ℝ (Fin k))}
    (hB : Bornology.IsBounded B) (hAB : A ⊆ B) {ε : ℝ} (hε : 0 < ε) :
    cubeCoverNumber A ε ≤ cubeCoverNumber B ε := by
  obtain ⟨C, hcard, hcov⟩ := exists_finset_cube_cover_card_eq_cubeCoverNumber hB hε
  exact hcard ▸ cubeCoverNumber_le_of_cover (hAB.trans hcov)

/-- Antitonicity of `cubeCoverNumber` in the side length on bounded sets. -/
theorem cubeCoverNumber_anti {k : ℕ} {A : Set (EuclideanSpace ℝ (Fin k))}
    (hA : Bornology.IsBounded A) {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε : ε₁ ≤ ε₂) :
    cubeCoverNumber A ε₂ ≤ cubeCoverNumber A ε₁ := by
  obtain ⟨C, hcard, hcov⟩ := exists_finset_cube_cover_card_eq_cubeCoverNumber hA hε₁
  exact hcard ▸ cubeCoverNumber_le_of_cover
    (hcov.trans (iUnion₂_mono fun c _ ↦ centeredCube_mono c hε))

/-- Finite subadditivity of `cubeCoverNumber` for bounded sets. -/
theorem cubeCoverNumber_union_le {k : ℕ} {A B : Set (EuclideanSpace ℝ (Fin k))}
    (hA : Bornology.IsBounded A) (hB : Bornology.IsBounded B) {ε : ℝ} (hε : 0 < ε) :
    cubeCoverNumber (A ∪ B) ε ≤ cubeCoverNumber A ε + cubeCoverNumber B ε := by
  classical
  obtain ⟨C₁, hC₁_card, hC₁_cov⟩ := exists_finset_cube_cover_card_eq_cubeCoverNumber hA hε
  obtain ⟨C₂, hC₂_card, hC₂_cov⟩ := exists_finset_cube_cover_card_eq_cubeCoverNumber hB hε
  have hcov : A ∪ B ⊆ ⋃ c ∈ C₁ ∪ C₂, centeredCube c ε := by
    rintro x (hx | hx)
    · obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.mp (hC₁_cov hx)
      exact mem_iUnion₂.mpr ⟨c, Finset.mem_union_left C₂ hc, hxc⟩
    · obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.mp (hC₂_cov hx)
      exact mem_iUnion₂.mpr ⟨c, Finset.mem_union_right C₁ hc, hxc⟩
  exact (cubeCoverNumber_le_of_cover hcov).trans
    ((Finset.card_union_le C₁ C₂).trans_eq (by rw [hC₁_card, hC₂_card]))

private lemma centeredCube_subdivision {k : ℕ} (c : EuclideanSpace ℝ (Fin k)) {ε : ℝ}
    (hε : 0 < ε) {m : ℕ} (hm : 0 < m) :
    ∃ S : Finset (EuclideanSpace ℝ (Fin k)),
      S.card ≤ m ^ k ∧ centeredCube c ε ⊆ ⋃ c' ∈ S, centeredCube c' (ε / m) := by
  classical
  let sub : (Fin k → Fin m) → EuclideanSpace ℝ (Fin k) := fun j ↦
    WithLp.toLp 2 fun i ↦ c i - ε / 2 + ((j i : ℝ) + 1 / 2) * (ε / m)
  refine ⟨Finset.univ.image sub, ?_, ?_⟩
  · exact Finset.card_image_le.trans_eq (by simp)
  · intro x hx
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hstep_pos : 0 < ε / m := div_pos hε hm_pos
    let t : Fin k → ℝ := fun i ↦ (x i - (c i - ε / 2)) / (ε / m)
    let idx : Fin k → ℕ := fun i ↦ min (Nat.floor (t i)) (m - 1)
    have hidx_lt : ∀ i : Fin k, idx i < m := fun i ↦
      lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hm zero_lt_one)
    let j : Fin k → Fin m := fun i ↦ ⟨idx i, hidx_lt i⟩
    refine mem_iUnion₂.mpr ⟨sub j, Finset.mem_image_of_mem sub (Finset.mem_univ j), fun i ↦ ?_⟩
    obtain ⟨hx_lo, hx_hi⟩ := abs_le.mp (hx i)
    have ht_nonneg : 0 ≤ t i := div_nonneg (by linarith) hstep_pos.le
    have ht_le : t i ≤ (m : ℝ) := by
      rw [div_le_iff₀ hstep_pos]
      calc x i - (c i - ε / 2)
        _ ≤ ε := by linarith
        _ = (m : ℝ) * (ε / m) := by field_simp [hm_pos.ne']
    have hidx_bounds : (idx i : ℝ) ≤ t i ∧ t i ≤ (idx i : ℝ) + 1 := by
      by_cases hfl : Nat.floor (t i) ≤ m - 1
      · have heq : idx i = Nat.floor (t i) := min_eq_left hfl
        rw [heq]
        exact ⟨Nat.floor_le ht_nonneg, (Nat.lt_floor_add_one (t i)).le⟩
      · have hge : m ≤ Nat.floor (t i) := by omega
        have heq : idx i = m - 1 := min_eq_right (by omega)
        have hfl_le : (m : ℝ) ≤ Nat.floor (t i) := by exact_mod_cast hge
        have ht_ge_m : (m : ℝ) ≤ t i := hfl_le.trans (Nat.floor_le ht_nonneg)
        have hm_sub : ((m - 1 : ℕ) : ℝ) + 1 = m := by
          rw [Nat.cast_sub hm, Nat.cast_one]; ring
        rw [heq]
        exact ⟨by linarith [hm_sub], by linarith [hm_sub, ht_le]⟩
    have hsub_eq : sub j i = c i - ε / 2 + (((idx i : ℝ) + 1 / 2) * (ε / m)) := rfl
    have hx_eq : x i = c i - ε / 2 + t i * (ε / m) := by
      dsimp [t]; field_simp [hstep_pos.ne']; ring
    rw [hsub_eq, hx_eq, abs_le]
    have h1 : -((ε / m) / 2) ≤ (t i - ((idx i : ℝ) + 1 / 2)) * (ε / m) := by
      nlinarith [hidx_bounds.1]
    have h2 : (t i - ((idx i : ℝ) + 1 / 2)) * (ε / m) ≤ (ε / m) / 2 := by
      nlinarith [hidx_bounds.2]
    constructor <;> linarith

/-- Subdivision upper bound `cubeCoverNumber A (ε / m) ≤ m ^ k * cubeCoverNumber A ε`.
-/
theorem cubeCoverNumber_div_le_pow_mul_cubeCoverNumber {k : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin k))} (hA : Bornology.IsBounded A) {ε : ℝ} (hε : 0 < ε)
    {m : ℕ} (hm : 0 < m) :
    cubeCoverNumber A (ε / m) ≤ m ^ k * cubeCoverNumber A ε := by
  classical
  obtain ⟨C, hcard, hcov⟩ := exists_finset_cube_cover_card_eq_cubeCoverNumber hA hε
  choose S hS_card hS_cov using fun c : EuclideanSpace ℝ (Fin k) ↦ centeredCube_subdivision c hε hm
  let D : Finset (EuclideanSpace ℝ (Fin k)) := C.biUnion S
  have hD_cov : A ⊆ ⋃ c' ∈ D, centeredCube c' (ε / m) := fun x hx ↦ by
    obtain ⟨c, hcC, hxc⟩ := mem_iUnion₂.mp (hcov hx)
    obtain ⟨c', hc'S, hxc'⟩ := mem_iUnion₂.mp (hS_cov c hxc)
    exact mem_iUnion₂.mpr ⟨c', Finset.mem_biUnion.mpr ⟨c, hcC, hc'S⟩, hxc'⟩
  have hD_card : D.card ≤ m ^ k * C.card := calc
    D.card ≤ ∑ c ∈ C, (S c).card := Finset.card_biUnion_le
    _ ≤ ∑ _c ∈ C, m ^ k := Finset.sum_le_sum fun c _ ↦ hS_card c
    _ = C.card * m ^ k := by simp
    _ = m ^ k * C.card := mul_comm _ _
  exact (cubeCoverNumber_le_of_cover hD_cov).trans (hD_card.trans_eq (by rw [hcard]))

/-- Doubling inequality for cube covering numbers: `cubeCoverNumber A ε ≤ 2 ^ k *
cubeCoverNumber A (2 * ε)` for bounded `A` and `0 < ε`. -/
theorem cubeCoverNumber_le_two_pow_mul_cubeCoverNumber_two_mul {k : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin k))} (hA : Bornology.IsBounded A) {ε : ℝ} (hε : 0 < ε) :
    cubeCoverNumber A ε ≤ 2 ^ k * cubeCoverNumber A (2 * ε) := by
  have hdiv : (2 * ε) / ((2 : ℕ) : ℝ) = ε := by norm_num
  simpa only [hdiv] using
    cubeCoverNumber_div_le_pow_mul_cubeCoverNumber hA (mul_pos two_pos hε) (m := 2) zero_lt_two

/-- `cubeCoverNumber A ε ≤ ballCoverNumber A (ε / 2)` for bounded `A` and `0 < ε`. -/
theorem cubeCoverNumber_le_ballCoverNumber_half {k : ℕ} {A : Set (EuclideanSpace ℝ (Fin k))}
    (hA : Bornology.IsBounded A) {ε : ℝ} (hε : 0 < ε) :
    cubeCoverNumber A ε ≤ ballCoverNumber A (ε / 2) := by
  obtain ⟨C, hC_card, hC_cov⟩ := exists_finset_cube_cover hA hε
  exact (cubeCoverNumber_le_of_cover hC_cov).trans_eq hC_card

/-- `ballCoverNumber A (Real.sqrt k * ε / 2) ≤ cubeCoverNumber A ε` for `0 < k`, bounded `A`,
and `0 < ε`. -/
theorem ballCoverNumber_sqrt_half_le_cubeCoverNumber {k : ℕ} (hk : 0 < k)
    {A : Set (EuclideanSpace ℝ (Fin k))} (hA : Bornology.IsBounded A) {ε : ℝ} (hε : 0 < ε) :
    ballCoverNumber A (Real.sqrt k * ε / 2) ≤ cubeCoverNumber A ε := by
  have hr : 0 < Real.sqrt k * ε / 2 := by
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    exact div_pos (mul_pos (Real.sqrt_pos.mpr hk_pos) hε) zero_lt_two
  obtain ⟨C, hC_card, hC_cov⟩ := exists_finset_cube_cover_card_eq_cubeCoverNumber hA hε
  obtain ⟨_, _, _, hmin⟩ := exists_finset_closedBall_cover_card_eq_ballCoverNumber
    (hasFiniteUpperBoxDim_of_isBounded_euclidean hA).totallyBounded hr
  have hball_cov : A ⊆ ⋃ c ∈ C, Metric.closedBall c (Real.sqrt k * ε / 2) :=
    hC_cov.trans (iUnion₂_mono fun c _ ↦ centeredCube_subset_closedBall c hε.le)
  exact (hmin C hball_cov).trans_eq hC_card

/-- `cubeCoverNumber A (2 * ε) ≤ ballCoverNumber A ε` for bounded `A` and `0 < ε`. -/
theorem cubeCoverNumber_two_mul_le_ballCoverNumber {k : ℕ} {A : Set (EuclideanSpace ℝ (Fin k))}
    (hA : Bornology.IsBounded A) {ε : ℝ} (hε : 0 < ε) :
    cubeCoverNumber A (2 * ε) ≤ ballCoverNumber A ε := by
  simpa only [mul_div_cancel_left₀ ε two_ne_zero] using
    cubeCoverNumber_le_ballCoverNumber_half hA (mul_pos two_pos hε)

/-- `cubeCoverNumber A ε ≤ 2 ^ k * ballCoverNumber A ε` for bounded `A` and `0 < ε`. -/
theorem cubeCoverNumber_le_two_pow_mul_ballCoverNumber {k : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin k))} (hA : Bornology.IsBounded A) {ε : ℝ} (hε : 0 < ε) :
    cubeCoverNumber A ε ≤ 2 ^ k * ballCoverNumber A ε :=
  (cubeCoverNumber_le_two_pow_mul_cubeCoverNumber_two_mul hA hε).trans
    (Nat.mul_le_mul_left (2 ^ k) (cubeCoverNumber_two_mul_le_ballCoverNumber hA hε))

/-- `ballCoverNumber A ε ≤ (k + 1) ^ k * cubeCoverNumber A ε` for bounded `A` and `0 < ε`. -/
theorem ballCoverNumber_le_mul_cubeCoverNumber {k : ℕ} {A : Set (EuclideanSpace ℝ (Fin k))}
    (hA : Bornology.IsBounded A) {ε : ℝ} (hε : 0 < ε) :
    ballCoverNumber A ε ≤ (k + 1) ^ k * cubeCoverNumber A ε := by
  have hε_sub : 0 < ε / ((k + 1 : ℕ) : ℝ) := div_pos hε (Nat.cast_pos.mpr (Nat.succ_pos k))
  obtain ⟨C, hC_card, hC_cov⟩ :=
    exists_finset_cube_cover_card_eq_cubeCoverNumber hA hε_sub
  obtain ⟨_, _, _, hmin⟩ := exists_finset_closedBall_cover_card_eq_ballCoverNumber
    (hasFiniteUpperBoxDim_of_isBounded_euclidean hA).totallyBounded hε
  have hsqrt_le : Real.sqrt k * (ε / ((k + 1 : ℕ) : ℝ)) / 2 ≤ ε := by
    have hk_sq : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ 2 := by
      push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k]
    have hsqrt_k : Real.sqrt k ≤ ((k + 1 : ℕ) : ℝ) :=
      (Real.sqrt_le_sqrt hk_sq).trans_eq (Real.sqrt_sq (Nat.cast_nonneg _))
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
    have h1 : Real.sqrt k * (ε / ((k + 1 : ℕ) : ℝ)) ≤
        ((k + 1 : ℕ) : ℝ) * (ε / ((k + 1 : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_right hsqrt_k hε_sub.le
    rw [mul_div_cancel₀ _ hk1_pos.ne'] at h1
    linarith
  have hball_cov : A ⊆ ⋃ c ∈ C, Metric.closedBall c ε :=
    hC_cov.trans (iUnion₂_mono fun c _ ↦
      (centeredCube_subset_closedBall c hε_sub.le).trans
        (Metric.closedBall_subset_closedBall hsqrt_le))
  exact (hmin C hball_cov).trans
    (hC_card.symm ▸ cubeCoverNumber_div_le_pow_mul_cubeCoverNumber hA hε (Nat.succ_pos k))

end CenteredCubes

/-! ### Dyadic Scale, Half-Open Dyadic Cubes, and Closed Dyadic Cubes -/

section DyadicCubes

/-- The unique integer scale `n` with `2 ^ (-(n + 1)) < ε ≤ 2 ^ (-n)` for `0 < ε`. -/
noncomputable def dyadicScale (ε : ℝ) : ℤ :=
  ⌊-Real.log ε / Real.log 2⌋

/-- Definitional unfolding of `dyadicScale`. -/
theorem dyadicScale_def (ε : ℝ) : dyadicScale ε = ⌊-Real.log ε / Real.log 2⌋ :=
  rfl

/-- For `0 < ε`, `dyadicScale ε` satisfies `2 ^ (-(dyadicScale ε + 1)) < ε ≤ 2 ^
(-dyadicScale ε)`. -/
theorem dyadicScale_spec {ε : ℝ} (hε : 0 < ε) :
    (2 : ℝ) ^ (-(dyadicScale ε + 1)) < ε ∧ ε ≤ (2 : ℝ) ^ (-dyadicScale ε) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hfl1 : (dyadicScale ε : ℝ) ≤ -Real.log ε / Real.log 2 :=
    Int.floor_le (-Real.log ε / Real.log 2)
  have hfl2 : -Real.log ε / Real.log 2 < (dyadicScale ε : ℝ) + 1 :=
    Int.lt_floor_add_one (-Real.log ε / Real.log 2)
  have hle_log : Real.log ε ≤ (-(dyadicScale ε : ℝ)) * Real.log 2 := by
    have hmul := (le_div_iff₀ hlog2).mp hfl1
    linarith
  have hlt_log : (-(dyadicScale ε + 1 : ℤ) : ℝ) * Real.log 2 < Real.log ε := by
    have hmul := (div_lt_iff₀ hlog2).mp hfl2
    push_cast
    linarith
  constructor
  · have hlt := Real.exp_lt_exp.mpr hlt_log
    rw [Real.exp_log hε, mul_comm, ← Real.rpow_def_of_pos two_pos,
      show (-(dyadicScale ε + 1 : ℤ) : ℝ) = ((-(dyadicScale ε + 1) : ℤ) : ℝ) by push_cast; rfl,
      Real.rpow_intCast] at hlt
    exact hlt
  · have hle := Real.exp_le_exp.mpr hle_log
    rw [Real.exp_log hε, mul_comm, ← Real.rpow_def_of_pos two_pos,
      show (-(dyadicScale ε : ℝ)) = ((-dyadicScale ε : ℤ) : ℝ) by push_cast; rfl,
      Real.rpow_intCast] at hle
    exact hle

/-- Characterization of `dyadicScale ε = n` for `0 < ε`. -/
theorem dyadicScale_eq_iff {ε : ℝ} (hε : 0 < ε) {n : ℤ} :
    dyadicScale ε = n ↔ (2 : ℝ) ^ (-(n + 1)) < ε ∧ ε ≤ (2 : ℝ) ^ (-n) := by
  refine ⟨fun h ↦ h ▸ dyadicScale_spec hε, fun ⟨hlo, hhi⟩ ↦ ?_⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h1 : (n : ℝ) ≤ -Real.log ε / Real.log 2 := by
    rw [le_div_iff₀ hlog2]
    have hlog := Real.log_le_log hε hhi
    rw [← Real.rpow_intCast, Real.log_rpow two_pos] at hlog
    push_cast at hlog
    linarith
  have h2 : -Real.log ε / Real.log 2 < (n : ℝ) + 1 := by
    rw [div_lt_iff₀ hlog2]
    have hlog := Real.log_lt_log (by positivity) hlo
    rw [← Real.rpow_intCast, Real.log_rpow two_pos] at hlog
    push_cast at hlog
    linarith
  exact Int.floor_eq_iff.mpr ⟨h1, h2⟩

/-- At exact dyadic scales `2 ^ (-k)`, `dyadicScale ((2 : ℝ) ^ (-k)) = k`. -/
theorem dyadicScale_two_pow_neg (k : ℤ) : dyadicScale ((2 : ℝ) ^ (-k)) = k :=
  (dyadicScale_eq_iff (by positivity)).mpr ⟨zpow_lt_zpow_right₀ one_lt_two (by omega), le_rfl⟩

/-- Half-open dyadic cube of scale `2 ^ (-n)` and integer coordinate tuple `m : Fin k → ℤ`. -/
def dyadicCube {k : ℕ} (n : ℤ) (m : Fin k → ℤ) : Set (EuclideanSpace ℝ (Fin k)) :=
  {x | ∀ i : Fin k, x i ∈ Set.Ico ((m i : ℝ) * (2 : ℝ) ^ (-n)) (((m i : ℝ) + 1) * (2 : ℝ) ^ (-n))}

/-- Definitional unfolding of `dyadicCube`. -/
theorem dyadicCube_def {k : ℕ} (n : ℤ) (m : Fin k → ℤ) :
    dyadicCube n m = {x : EuclideanSpace ℝ (Fin k) | ∀ i : Fin k,
      x i ∈ Set.Ico ((m i : ℝ) * (2 : ℝ) ^ (-n)) (((m i : ℝ) + 1) * (2 : ℝ) ^ (-n))} :=
  rfl

@[simp, grind =] theorem mem_dyadicCube_iff {k : ℕ} {n : ℤ} {m : Fin k → ℤ}
    {x : EuclideanSpace ℝ (Fin k)} :
    x ∈ dyadicCube n m ↔
      ∀ i : Fin k, x i ∈ Set.Ico ((m i : ℝ) * (2 : ℝ) ^ (-n)) (((m i : ℝ) + 1) * (2 : ℝ) ^ (-n)) :=
  Iff.rfl

/-- Dyadic grid index tuple `i ↦ ⌊x i * 2 ^ n⌋` of `x` at scale `2 ^ (-n)`. -/
noncomputable def dyadicIndex {k : ℕ} (n : ℤ) (x : EuclideanSpace ℝ (Fin k)) : Fin k → ℤ :=
  fun i ↦ ⌊x i * (2 : ℝ) ^ n⌋

/-- Definitional unfolding of `dyadicIndex`. -/
theorem dyadicIndex_def {k : ℕ} (n : ℤ) (x : EuclideanSpace ℝ (Fin k)) :
    dyadicIndex n x = fun i ↦ ⌊x i * (2 : ℝ) ^ n⌋ :=
  rfl

@[simp, grind =] theorem dyadicIndex_apply {k : ℕ} (n : ℤ) (x : EuclideanSpace ℝ (Fin k))
    (i : Fin k) : dyadicIndex n x i = ⌊x i * (2 : ℝ) ^ n⌋ :=
  rfl

/-- Membership in a half-open dyadic cube is equivalent to matching `dyadicIndex`. -/
theorem mem_dyadicCube_iff_dyadicIndex_eq {k : ℕ} {n : ℤ} {m : Fin k → ℤ}
    {x : EuclideanSpace ℝ (Fin k)} :
    x ∈ dyadicCube n m ↔ dyadicIndex n x = m := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have h2inv : (2 : ℝ) ^ (-n) = ((2 : ℝ) ^ n)⁻¹ := zpow_neg 2 n
  simp only [mem_dyadicCube_iff, Set.mem_Ico, funext_iff, dyadicIndex_apply, Int.floor_eq_iff,
    h2inv]
  refine forall_congr' fun i ↦ ?_
  rw [mul_inv_le_iff₀ h2pos, lt_mul_inv_iff₀ h2pos]

/-- Every point `x` lies in its own `dyadicIndex n x` cube. -/
theorem mem_dyadicCube_dyadicIndex {k : ℕ} (n : ℤ) (x : EuclideanSpace ℝ (Fin k)) :
    x ∈ dyadicCube n (dyadicIndex n x) :=
  mem_dyadicCube_iff_dyadicIndex_eq.mpr rfl

/-- Distinct half-open dyadic cubes at the same scale `2 ^ (-n)` are pairwise disjoint. -/
theorem dyadicCube_pairwiseDisjoint {k : ℕ} (n : ℤ) :
    (Set.univ : Set (Fin k → ℤ)).PairwiseDisjoint (dyadicCube (k := k) n) := by
  intro m₁ _ m₂ _ hne
  refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ hne ?_
  exact (mem_dyadicCube_iff_dyadicIndex_eq.mp hx₁).symm.trans
    (mem_dyadicCube_iff_dyadicIndex_eq.mp hx₂)

/-- Every half-open dyadic cube is nonempty. -/
theorem dyadicCube_nonempty {k : ℕ} (n : ℤ) (m : Fin k → ℤ) :
    (dyadicCube n m).Nonempty := by
  refine ⟨WithLp.toLp 2 fun i ↦ (m i : ℝ) * (2 : ℝ) ^ (-n), fun i ↦ ⟨le_rfl, ?_⟩⟩
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (-n) := by positivity
  change (m i : ℝ) * (2 : ℝ) ^ (-n) < ((m i : ℝ) + 1) * (2 : ℝ) ^ (-n)
  exact mul_lt_mul_of_pos_right (lt_add_one _) h2pos

/-- Minimum number of half-open dyadic cubes at scale `dyadicScale ε` needed to cover `A`. -/
noncomputable def dyadicCoverNumber {k : ℕ} (A : Set (EuclideanSpace ℝ (Fin k))) (ε : ℝ) : ℕ :=
  sInf {m : ℕ | ∃ C : Finset (Fin k → ℤ),
    C.card = m ∧ A ⊆ ⋃ q ∈ C, dyadicCube (dyadicScale ε) q}

/-- Definitional unfolding of `dyadicCoverNumber`. -/
theorem dyadicCoverNumber_def {k : ℕ} (A : Set (EuclideanSpace ℝ (Fin k))) (ε : ℝ) :
    dyadicCoverNumber A ε = sInf {m : ℕ | ∃ C : Finset (Fin k → ℤ),
      C.card = m ∧ A ⊆ ⋃ q ∈ C, dyadicCube (dyadicScale ε) q} :=
  rfl

@[simp] theorem dyadicCoverNumber_empty {k : ℕ} (ε : ℝ) :
    dyadicCoverNumber (∅ : Set (EuclideanSpace ℝ (Fin k))) ε = 0 := by
  have h0 : 0 ∈ {m : ℕ | ∃ C : Finset (Fin k → ℤ),
      C.card = m ∧ (∅ : Set (EuclideanSpace ℝ (Fin k))) ⊆
        ⋃ q ∈ C, dyadicCube (dyadicScale ε) q} :=
    ⟨∅, Finset.card_empty, empty_subset _⟩
  exact Nat.eq_zero_of_le_zero (Nat.sInf_le h0)

/-- Any finite cover of `A` by half-open dyadic cubes at scale `dyadicScale ε` upper-bounds
`dyadicCoverNumber A ε`. -/
theorem dyadicCoverNumber_le_of_cover {k : ℕ} {A : Set (EuclideanSpace ℝ (Fin k))} {ε : ℝ}
    {C : Finset (Fin k → ℤ)} (hC : A ⊆ ⋃ q ∈ C, dyadicCube (dyadicScale ε) q) :
    dyadicCoverNumber A ε ≤ C.card :=
  Nat.sInf_le ⟨C, rfl, hC⟩

/-- For any bounded set `A` and scale `n : ℤ`, the image `dyadicIndex n '' A` is finite. -/
theorem finite_image_dyadicIndex {k : ℕ} {A : Set (EuclideanSpace ℝ (Fin k))}
    (hA : Bornology.IsBounded A) (n : ℤ) : (dyadicIndex n '' A).Finite := by
  obtain ⟨R, hR⟩ := hA.subset_closedBall 0
  let M : ℤ := ⌈|R| * (2 : ℝ) ^ n⌉ + 1
  have hsub : dyadicIndex n '' A ⊆ {q : Fin k → ℤ | ∀ i, q i ∈ Set.Icc (-M) M} := by
    rintro q ⟨x, hxA, rfl⟩ i
    have hxR : ‖x‖ ≤ R := mem_closedBall_zero_iff.mp (hR hxA)
    have hxi : |x i| ≤ |R| :=
      (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i : |x i| ≤ ‖x‖).trans
        (hxR.trans (le_abs_self R))
    have hmul_abs : |x i * (2 : ℝ) ^ n| ≤ |R| * (2 : ℝ) ^ n := by
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      rw [abs_mul, abs_of_pos h2pos]
      exact mul_le_mul_of_nonneg_right hxi h2pos.le
    obtain ⟨hlo, hhi⟩ := abs_le.mp hmul_abs
    have hM_ge : |R| * (2 : ℝ) ^ n ≤ (M : ℝ) - 1 := by
      have hceil := Int.le_ceil (|R| * (2 : ℝ) ^ n)
      push_cast [M]
      linarith
    have hfl_lt : (⌊x i * (2 : ℝ) ^ n⌋ : ℝ) < (M : ℝ) := by
      have := Int.floor_le (x i * (2 : ℝ) ^ n)
      linarith
    have hfl_gt : -(M : ℝ) ≤ (⌊x i * (2 : ℝ) ^ n⌋ : ℝ) := by
      have := Int.lt_floor_add_one (x i * (2 : ℝ) ^ n)
      linarith
    exact ⟨by exact_mod_cast hfl_gt, by exact_mod_cast hfl_lt.le⟩
  exact (Set.Finite.pi' fun _ ↦ Set.finite_Icc (-M) M).subset hsub

/-- For bounded `A` and any `ε : ℝ`, `dyadicCoverNumber A ε` equals the cardinality of
`dyadicIndex (dyadicScale ε) '' A`. -/
theorem dyadicCoverNumber_eq_ncard_image_dyadicIndex {k : ℕ} {A : Set (EuclideanSpace ℝ (Fin k))}
    (hA : Bornology.IsBounded A) (ε : ℝ) :
    dyadicCoverNumber A ε = (dyadicIndex (dyadicScale ε) '' A).ncard := by
  set n := dyadicScale ε
  have hfin : (dyadicIndex n '' A).Finite := finite_image_dyadicIndex hA n
  let F : Finset (Fin k → ℤ) := hfin.toFinset
  have hF_cov : A ⊆ ⋃ q ∈ F, dyadicCube n q := fun x hx ↦
    mem_iUnion₂.mpr ⟨dyadicIndex n x, hfin.mem_toFinset.mpr (mem_image_of_mem _ hx),
      mem_dyadicCube_dyadicIndex n x⟩
  refine le_antisymm ?_ ?_
  · exact (dyadicCoverNumber_le_of_cover hF_cov).trans_eq (by
      rw [← Set.ncard_coe_finset, hfin.coe_toFinset])
  · refine le_csInf ⟨F.card, F, rfl, hF_cov⟩ ?_
    rintro m ⟨C, rfl, hC⟩
    have himg : dyadicIndex n '' A ⊆ (C : Set (Fin k → ℤ)) := by
      rintro q ⟨x, hxA, rfl⟩
      obtain ⟨q', hq'C, hxq'⟩ := mem_iUnion₂.mp (hC hxA)
      rwa [mem_dyadicCube_iff_dyadicIndex_eq.mp hxq']
    exact (Set.ncard_le_ncard himg C.finite_toSet).trans_eq (Set.ncard_coe_finset C)

/-- For bounded `A` and `ε : ℝ`, there exists a finite cover of `A` by `dyadicCoverNumber A ε`
half-open dyadic cubes at scale `dyadicScale ε`. -/
theorem exists_finset_dyadic_cover_card_eq_dyadicCoverNumber {k : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin k))} (hA : Bornology.IsBounded A) (ε : ℝ) :
    ∃ C : Finset (Fin k → ℤ),
      C.card = dyadicCoverNumber A ε ∧ A ⊆ ⋃ q ∈ C, dyadicCube (dyadicScale ε) q := by
  have hfin : (dyadicIndex (dyadicScale ε) '' A).Finite :=
    finite_image_dyadicIndex hA (dyadicScale ε)
  refine ⟨hfin.toFinset, ?_, fun x hx ↦ mem_iUnion₂.mpr
    ⟨dyadicIndex (dyadicScale ε) x, hfin.mem_toFinset.mpr (mem_image_of_mem _ hx),
      mem_dyadicCube_dyadicIndex _ x⟩⟩
  rw [dyadicCoverNumber_eq_ncard_image_dyadicIndex hA ε, ← Set.ncard_coe_finset, hfin.coe_toFinset]

/-- A nonempty bounded subset requires at least one dyadic cube to cover it. -/
theorem dyadicCoverNumber_pos_of_nonempty {k : ℕ} {A : Set (EuclideanSpace ℝ (Fin k))}
    (hA : Bornology.IsBounded A) (hne : A.Nonempty) (ε : ℝ) :
    0 < dyadicCoverNumber A ε := by
  rw [dyadicCoverNumber_eq_ncard_image_dyadicIndex hA ε]
  exact Set.ncard_pos (finite_image_dyadicIndex hA (dyadicScale ε)) |>.mpr (hne.image _)

/-- Monotonicity of `dyadicCoverNumber` with respect to set inclusion on bounded sets. -/
theorem dyadicCoverNumber_mono {k : ℕ} {A B : Set (EuclideanSpace ℝ (Fin k))}
    (hB : Bornology.IsBounded B) (hAB : A ⊆ B) (ε : ℝ) :
    dyadicCoverNumber A ε ≤ dyadicCoverNumber B ε := by
  rw [dyadicCoverNumber_eq_ncard_image_dyadicIndex (hB.subset hAB) ε,
    dyadicCoverNumber_eq_ncard_image_dyadicIndex hB ε]
  exact Set.ncard_le_ncard (image_mono hAB) (finite_image_dyadicIndex hB (dyadicScale ε))

/-- Finite subadditivity of `dyadicCoverNumber` for bounded sets. -/
theorem dyadicCoverNumber_union_le {k : ℕ} {A B : Set (EuclideanSpace ℝ (Fin k))}
    (hA : Bornology.IsBounded A) (hB : Bornology.IsBounded B) (ε : ℝ) :
    dyadicCoverNumber (A ∪ B) ε ≤ dyadicCoverNumber A ε + dyadicCoverNumber B ε := by
  rw [dyadicCoverNumber_eq_ncard_image_dyadicIndex (hA.union hB) ε,
    dyadicCoverNumber_eq_ncard_image_dyadicIndex hA ε,
    dyadicCoverNumber_eq_ncard_image_dyadicIndex hB ε, Set.image_union]
  exact Set.ncard_union_le _ _

/-- Lower bound `max (dyadicCoverNumber A ε) (dyadicCoverNumber B ε) ≤ dyadicCoverNumber (A ∪ B) ε`
for bounded sets. -/
theorem max_le_dyadicCoverNumber_union {k : ℕ} {A B : Set (EuclideanSpace ℝ (Fin k))}
    (hA : Bornology.IsBounded A) (hB : Bornology.IsBounded B) (ε : ℝ) :
    max (dyadicCoverNumber A ε) (dyadicCoverNumber B ε) ≤ dyadicCoverNumber (A ∪ B) ε :=
  max_le (dyadicCoverNumber_mono (hA.union hB) subset_union_left ε)
    (dyadicCoverNumber_mono (hA.union hB) subset_union_right ε)

/-- Doubling inequality for half-open dyadic cubes: `dyadicCoverNumber A ((2 : ℝ) ^ (-(k + 1))) ≤
2 ^ d * dyadicCoverNumber A ((2 : ℝ) ^ (-k))` for bounded `A` and `k : ℤ`. -/
theorem dyadicCoverNumber_two_pow_neg_succ_le {d : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : Bornology.IsBounded A) (k : ℤ) :
    dyadicCoverNumber A ((2 : ℝ) ^ (-(k + 1))) ≤ 2 ^ d * dyadicCoverNumber A ((2 : ℝ) ^ (-k)) := by
  classical
  rw [dyadicCoverNumber_eq_ncard_image_dyadicIndex hA ((2 : ℝ) ^ (-(k + 1))),
    dyadicCoverNumber_eq_ncard_image_dyadicIndex hA ((2 : ℝ) ^ (-k)),
    dyadicScale_two_pow_neg (k + 1), dyadicScale_two_pow_neg k]
  let S : Finset (Fin d → ℤ) := (finite_image_dyadicIndex hA k).toFinset
  let children : (Fin d → ℤ) → Finset (Fin d → ℤ) :=
    fun q ↦ Fintype.piFinset fun i ↦ Finset.Icc (2 * q i) (2 * q i + 1)
  let D : Finset (Fin d → ℤ) := S.biUnion children
  have hsub : dyadicIndex (k + 1) '' A ⊆ (D : Set (Fin d → ℤ)) := by
    rintro r ⟨x, hxA, rfl⟩
    rw [Finset.mem_coe, Finset.mem_biUnion]
    refine ⟨dyadicIndex k x,
      (finite_image_dyadicIndex hA k).mem_toFinset.mpr (mem_image_of_mem _ hxA), ?_⟩
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_Icc, dyadicIndex_apply, dyadicIndex_apply]
    have hpow : (2 : ℝ) ^ (k + 1) = (2 : ℝ) ^ k * 2 := by rw [zpow_add₀ two_ne_zero, zpow_one]
    have hmul : x i * (2 : ℝ) ^ (k + 1) = 2 * (x i * (2 : ℝ) ^ k) := by rw [hpow]; ring
    rw [hmul]
    refine ⟨Int.le_floor.mpr ?_, Int.floor_le_iff.mpr ?_⟩
    · push_cast; linarith [Int.floor_le (x i * (2 : ℝ) ^ k)]
    · push_cast; linarith [Int.lt_floor_add_one (x i * (2 : ℝ) ^ k)]
  have hchild_card : ∀ q : Fin d → ℤ, (children q).card = 2 ^ d := fun q ↦ by
    dsimp [children]
    rw [Fintype.card_piFinset]
    have hcard_i : ∀ a : ℤ, (Finset.Icc a (a + 1)).card = 2 := fun a ↦ by
      rw [Int.card_Icc]; omega
    simp only [hcard_i, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hD_card : D.card ≤ 2 ^ d * S.card := calc
    D.card ≤ ∑ q ∈ S, (children q).card := Finset.card_biUnion_le
    _ = ∑ _q ∈ S, 2 ^ d := Finset.sum_congr rfl fun q _ ↦ hchild_card q
    _ = S.card * 2 ^ d := by simp only [Finset.sum_const, smul_eq_mul]
    _ = 2 ^ d * S.card := mul_comm _ _
  calc (dyadicIndex (k + 1) '' A).ncard
    _ ≤ (D : Set (Fin d → ℤ)).ncard := Set.ncard_le_ncard hsub D.finite_toSet
    _ = D.card := Set.ncard_coe_finset D
    _ ≤ 2 ^ d * S.card := hD_card
    _ = 2 ^ d * (dyadicIndex k '' A).ncard := by
        rw [← Set.ncard_coe_finset S, (finite_image_dyadicIndex hA k).coe_toFinset]

/-- Closed dyadic cube of scale `2 ^ (-n)` and integer coordinate tuple `m : Fin k → ℤ`. -/
def closedDyadicCube {k : ℕ} (n : ℤ) (m : Fin k → ℤ) : Set (EuclideanSpace ℝ (Fin k)) :=
  {x | ∀ i : Fin k, x i ∈ Set.Icc ((m i : ℝ) * (2 : ℝ) ^ (-n)) (((m i : ℝ) + 1) * (2 : ℝ) ^ (-n))}

/-- Definitional unfolding of `closedDyadicCube`. -/
theorem closedDyadicCube_def {k : ℕ} (n : ℤ) (m : Fin k → ℤ) :
    closedDyadicCube n m = {x : EuclideanSpace ℝ (Fin k) | ∀ i : Fin k,
      x i ∈ Set.Icc ((m i : ℝ) * (2 : ℝ) ^ (-n)) (((m i : ℝ) + 1) * (2 : ℝ) ^ (-n))} :=
  rfl

@[simp, grind =] theorem mem_closedDyadicCube_iff {k : ℕ} {n : ℤ} {m : Fin k → ℤ}
    {x : EuclideanSpace ℝ (Fin k)} :
    x ∈ closedDyadicCube n m ↔
      ∀ i : Fin k, x i ∈ Set.Icc ((m i : ℝ) * (2 : ℝ) ^ (-n)) (((m i : ℝ) + 1) * (2 : ℝ) ^ (-n)) :=
  Iff.rfl

/-- Every half-open dyadic cube is contained in the corresponding closed dyadic cube. -/
theorem dyadicCube_subset_closedDyadicCube {k : ℕ} (n : ℤ) (m : Fin k → ℤ) :
    dyadicCube n m ⊆ closedDyadicCube n m := fun _ hx i ↦
  Set.Ico_subset_Icc_self (hx i)

/-- Minimum number of closed dyadic cubes at scale `dyadicScale ε` needed to cover `A`. -/
noncomputable def closedDyadicCoverNumber {k : ℕ} (A : Set (EuclideanSpace ℝ (Fin k))) (ε : ℝ) :
    ℕ :=
  sInf {m : ℕ | ∃ C : Finset (Fin k → ℤ),
    C.card = m ∧ A ⊆ ⋃ q ∈ C, closedDyadicCube (dyadicScale ε) q}

/-- Definitional unfolding of `closedDyadicCoverNumber`. -/
theorem closedDyadicCoverNumber_def {k : ℕ} (A : Set (EuclideanSpace ℝ (Fin k))) (ε : ℝ) :
    closedDyadicCoverNumber A ε = sInf {m : ℕ | ∃ C : Finset (Fin k → ℤ),
      C.card = m ∧ A ⊆ ⋃ q ∈ C, closedDyadicCube (dyadicScale ε) q} :=
  rfl

@[simp] theorem closedDyadicCoverNumber_empty {k : ℕ} (ε : ℝ) :
    closedDyadicCoverNumber (∅ : Set (EuclideanSpace ℝ (Fin k))) ε = 0 := by
  have h0 : 0 ∈ {m : ℕ | ∃ C : Finset (Fin k → ℤ),
      C.card = m ∧ (∅ : Set (EuclideanSpace ℝ (Fin k))) ⊆
        ⋃ q ∈ C, closedDyadicCube (dyadicScale ε) q} :=
    ⟨∅, Finset.card_empty, empty_subset _⟩
  exact Nat.eq_zero_of_le_zero (Nat.sInf_le h0)

/-- Any finite cover of `A` by closed dyadic cubes at scale `dyadicScale ε` upper-bounds
`closedDyadicCoverNumber A ε`. -/
theorem closedDyadicCoverNumber_le_of_cover {k : ℕ} {A : Set (EuclideanSpace ℝ (Fin k))} {ε : ℝ}
    {C : Finset (Fin k → ℤ)} (hC : A ⊆ ⋃ q ∈ C, closedDyadicCube (dyadicScale ε) q) :
    closedDyadicCoverNumber A ε ≤ C.card :=
  Nat.sInf_le ⟨C, rfl, hC⟩

/-- Closed dyadic cube covering number is bounded above by half-open dyadic cube covering number.
-/
theorem closedDyadicCoverNumber_le_dyadicCoverNumber {k : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin k))} (hA : Bornology.IsBounded A) (ε : ℝ) :
    closedDyadicCoverNumber A ε ≤ dyadicCoverNumber A ε := by
  obtain ⟨C, hcard, hcov⟩ := exists_finset_dyadic_cover_card_eq_dyadicCoverNumber hA ε
  exact (closedDyadicCoverNumber_le_of_cover
    (hcov.trans (iUnion₂_mono fun q _ ↦ dyadicCube_subset_closedDyadicCube _ q))).trans_eq hcard

/-- Every closed dyadic cube is bounded; hence a bounded cover of `A` by `closedDyadicCoverNumber`
cubes exists for bounded `A` and any `ε : ℝ`. -/
theorem exists_finset_closedDyadic_cover_card_eq_closedDyadicCoverNumber {k : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin k))} (hA : Bornology.IsBounded A) (ε : ℝ) :
    ∃ C : Finset (Fin k → ℤ),
      C.card = closedDyadicCoverNumber A ε ∧ A ⊆ ⋃ q ∈ C, closedDyadicCube (dyadicScale ε) q := by
  obtain ⟨C₀, _, hC₀⟩ := exists_finset_dyadic_cover_card_eq_dyadicCoverNumber hA ε
  have hne : {m : ℕ | ∃ C : Finset (Fin k → ℤ),
      C.card = m ∧ A ⊆ ⋃ q ∈ C, closedDyadicCube (dyadicScale ε) q}.Nonempty :=
    ⟨C₀.card, C₀, rfl, hC₀.trans (iUnion₂_mono fun q _ ↦ dyadicCube_subset_closedDyadicCube _ q)⟩
  exact Nat.sInf_mem hne

/-- A nonempty bounded subset requires at least one closed dyadic cube to cover it. -/
theorem closedDyadicCoverNumber_pos_of_nonempty {k : ℕ} {A : Set (EuclideanSpace ℝ (Fin k))}
    (hA : Bornology.IsBounded A) (hne : A.Nonempty) (ε : ℝ) :
    0 < closedDyadicCoverNumber A ε := by
  obtain ⟨C, hcard, hcov⟩ :=
    exists_finset_closedDyadic_cover_card_eq_closedDyadicCoverNumber hA ε
  obtain ⟨x, hx⟩ := hne
  obtain ⟨q, hqC, _⟩ := mem_iUnion₂.mp (hcov hx)
  rw [← hcard]
  exact Finset.card_pos.mpr ⟨q, hqC⟩

end DyadicCubes

end Papers.arxiv_2102_13050

end

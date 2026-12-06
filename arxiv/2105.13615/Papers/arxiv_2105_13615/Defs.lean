module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gal Yehuda, Amir Yehudayoff, "A Lower Bound
   for Essential Covers of the Cube", arXiv:2105.13615 (v1), https://arxiv.org/abs/2105.13615,
   DOI: https://doi.org/10.1007/s00493-024-00093-4. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Polytope.CubeCover.BangEscape
public import PaperLib.Combinatorics.SignCube
public import PaperLib.Probability.Combinatorics.LittlewoodOfford
public import PaperLib.Probability.Combinatorics.ManyScales
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Core Definitions and Sparsity Bound for Essential Covers of the Hypercube

This module formalizes the foundational definitions, canonical-carrier bridges, and the
Linial–Radhakrishnan sparsity bound for Gal Yehuda and Amir Yehudayoff,
*A lower bound for essential covers of the cube* (`arXiv:2105.13615v1`), Sections 1, 2.1, and 3:

- **Sign hypercube and uniform measure**: Built directly on the canonical carriers
  `SignCube.vertex`, `SignCube.IsSignVec`, `SignCube.IsEssentialCover`, `BooleanCube.rowSupport`,
  `BooleanCube.colSupport`, Mathlib's `dotProduct` (`⬝ᵥ`), and `(Function.support v).ncard`,
  together with `uniformSignCubeMeasure` pushing forward
  `ProbabilityTheory.uniformBoolCubeMeasure` onto `{-1, 1}^ι`.
- **Minimum essential cover size `e(n)`**: `exists_isEssentialCover` and `minEssentialCoverSize`,
  with `1 ≤ minEssentialCoverSize n ≤ n + 1`.
- **Linial–Radhakrishnan sparsity bound**: `card_rowSupport_lt_two_mul_of_isEssentialCover` and
  `ncard_support_lt_two_mul_of_isEssentialCover`, deduced from
  `SignCube.card_rowSupport_le_two_mul_sub_two` and `SignCube.IsEssentialCover.nonempty_rows`.
- **Many-scales vectors on the cube**: `scaleCount n = ⌊n^{0.001}⌋`, `HasManyScalesCube`, and
  `HasManyScalesCubeWithSmallest`, built on `ProbabilityTheory.HasManyScales` and
  `ProbabilityTheory.HasManyScalesWithSmallest`.
- **Structured matrix decomposition**: `MatrixDecomp` packaging the four-row, three-column
  decomposition of an essential cover matrix `V : Fin k → Fin n → ℝ`.

## Main declarations

- `Papers.arxiv_2105_13615.uniformSignCubeMeasure`
- `Papers.arxiv_2105_13615.exists_isEssentialCover`
- `Papers.arxiv_2105_13615.minEssentialCoverSize`
- `Papers.arxiv_2105_13615.card_rowSupport_lt_two_mul_of_isEssentialCover`
- `Papers.arxiv_2105_13615.ncard_support_lt_two_mul_of_isEssentialCover`
- `Papers.arxiv_2105_13615.scaleCount`
- `Papers.arxiv_2105_13615.HasManyScalesCube`
- `Papers.arxiv_2105_13615.HasManyScalesCubeWithSmallest`
- `Papers.arxiv_2105_13615.MatrixDecomp`

## Source correspondence

- `main.tex`:
  - Section 1 (`Definition 1`, ``,
    ``, ``):
    reused via `SignCube.IsEssentialCover`, paired with `minEssentialCoverSize` (`e(n)`).
  - Section 2.1 (`Definition 2`, ``): `scaleCount`,
    `HasManyScalesCube`, `HasManyScalesCubeWithSmallest`.
  - Section 2.1 (`Lemma 3`, ``): `MatrixDecomp`.
  - Section 3 (`Lemma 13`, ``):
    `card_rowSupport_lt_two_mul_of_isEssentialCover`,
    `ncard_support_lt_two_mul_of_isEssentialCover`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_13615

open MeasureTheory ProbabilityTheory Real
open PaperLib
open scoped BigOperators Finset ENNReal

/-! ### 1. Sign hypercube helpers and uniform measure -/

section SignCubeMeasure

/-- The all-ones vector belongs to `{-1, 1}^ι`. -/
theorem isSignVec_one (ι : Type*) : SignCube.IsSignVec (fun _ : ι ↦ (1 : ℝ)) :=
  fun _ ↦ Or.inl rfl

/-- The all-minus-ones vector belongs to `{-1, 1}^ι`. -/
theorem isSignVec_neg_one (ι : Type*) : SignCube.IsSignVec (fun _ : ι ↦ (-1 : ℝ)) :=
  fun _ ↦ Or.inr rfl

/-- Coordinatewise product preserves `SignCube.IsSignVec`. -/
theorem isSignVec_mul {ι : Type*} {x y : ι → ℝ}
    (hx : SignCube.IsSignVec x) (hy : SignCube.IsSignVec y) :
    SignCube.IsSignVec (fun j ↦ x j * y j) := fun j ↦ by
  rcases hx j with h₁ | h₁ <;> rcases hy j with h₂ | h₂ <;> simp [h₁, h₂]

/-- Every coordinate of `x ∈ {-1, 1}^ι` squares to `1`. -/
theorem sq_eq_one_of_isSignVec {ι : Type*} {x : ι → ℝ} (hx : SignCube.IsSignVec x) (j : ι) :
    x j ^ 2 = 1 := by
  rcases hx j with h | h <;> simp [h]

/-- Every coordinate of `x ∈ {-1, 1}^ι` has absolute value `1`. -/
theorem abs_eq_one_of_isSignVec {ι : Type*} {x : ι → ℝ} (hx : SignCube.IsSignVec x) (j : ι) :
    |x j| = 1 := by
  rcases hx j with h | h <;> simp [h]

/-- `SignCube.vertex` is measurable from `ι → Bool` to `ι → ℝ`. -/
theorem measurable_signCubeVertex (ι : Type*) :
    Measurable (SignCube.vertex : (ι → Bool) → (ι → ℝ)) :=
  Measurable.of_eval fun j ↦
    (measurable_of_countable (fun b : Bool ↦ if b then (1 : ℝ) else -1)).comp
      (measurable_pi_apply j)

/-- The uniform probability measure on `{-1, 1}^ι`, obtained as the pushforward of
`ProbabilityTheory.uniformBoolCubeMeasure ι` under `SignCube.vertex`. -/
noncomputable def uniformSignCubeMeasure (ι : Type*) [Fintype ι] : Measure (ι → ℝ) :=
  (uniformBoolCubeMeasure ι).map SignCube.vertex

/-- Definitional expansion of `uniformSignCubeMeasure`. -/
theorem uniformSignCubeMeasure_def (ι : Type*) [Fintype ι] :
    uniformSignCubeMeasure ι = (uniformBoolCubeMeasure ι).map SignCube.vertex := by rfl

/-- `uniformSignCubeMeasure ι` is a probability measure on `ι → ℝ`. -/
instance instIsProbabilityMeasureUniformSignCubeMeasure (ι : Type*) [Fintype ι] :
    IsProbabilityMeasure (uniformSignCubeMeasure ι) :=
  ⟨by rw [uniformSignCubeMeasure_def, Measure.map_apply (measurable_signCubeVertex ι)
    MeasurableSet.univ]; simp⟩

/-- Real probability of a measurable event `S : Set (ι → ℝ)` under `uniformSignCubeMeasure ι`
equals the real probability of `SignCube.vertex ⁻¹' S` under `uniformBoolCubeMeasure ι`. -/
theorem uniformSignCubeMeasure_real_apply (ι : Type*) [Fintype ι] {S : Set (ι → ℝ)}
    (hS : MeasurableSet S) :
    (uniformSignCubeMeasure ι).real S =
      (uniformBoolCubeMeasure ι).real (SignCube.vertex ⁻¹' S) := by
  rw [uniformSignCubeMeasure_def, measureReal_def,
    Measure.map_apply (measurable_signCubeVertex ι) hS, measureReal_def]

/-- Affine identity relating `SignCube.vertex b ⬝ᵥ v` to the `{0, 1}` Boolean sum:
`SignCube.vertex b ⬝ᵥ v = 2 * ∑ j, (if b j then v j else 0) - ∑ j, v j`. -/
theorem dotProduct_signCubeVertex {ι : Type*} [Fintype ι] (b : ι → Bool) (v : ι → ℝ) :
    SignCube.vertex b ⬝ᵥ v = 2 * (∑ j : ι, if b j then v j else 0) - ∑ j : ι, v j := by
  rw [dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  cases hb : b j <;> simp [hb]; ring

/-- Cauchy–Schwarz bound on `{-1, 1}^ι`: for `x` satisfying `SignCube.IsSignVec x` and any
`v : ι → ℝ`, `|x ⬝ᵥ v| ≤ √|ι| * √(∑ j, v j ^ 2)`. -/
theorem abs_dotProduct_le_sqrt_card_mul_sqrt_sum_sq {ι : Type*} [Fintype ι] {x : ι → ℝ}
    (hx : SignCube.IsSignVec x) (v : ι → ℝ) :
    |x ⬝ᵥ v| ≤ Real.sqrt (Fintype.card ι) * Real.sqrt (∑ j : ι, v j ^ 2) := by
  have hsq : (x ⬝ᵥ v) ^ 2 ≤
      (Real.sqrt (Fintype.card ι) * Real.sqrt (∑ j : ι, v j ^ 2)) ^ 2 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι) x v
    have hx2 : ∑ j : ι, x j ^ 2 = (Fintype.card ι : ℝ) := by
      simp_rw [sq_eq_one_of_isSignVec hx, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_one]
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _),
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), ← hx2]
    exact hcs
  exact abs_le.mpr (abs_le_of_sq_le_sq' hsq (by positivity))

end SignCubeMeasure

/-! ### 2. Support cardinality bridges -/

section SupportBridges

/-- `(Function.support v).ncard` equals the cardinality of `{j : ι | v j ≠ 0}`. -/
theorem ncard_support_eq_card_filter {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    (Function.support v).ncard =
      (by classical exact (Finset.univ.filter (fun j : ι ↦ v j ≠ 0)).card) := by
  classical
  rw [← Set.ncard_coe_finset]
  congr 1
  ext j
  simp [Function.mem_support]

/-- `(Function.support (v i)).ncard` agrees with `(BooleanCube.rowSupport v i).card`. -/
theorem ncard_support_row_eq_card_rowSupport {κ ι : Type*} [Fintype ι]
    (v : κ → ι → ℝ) (i : κ) :
    (Function.support (v i)).ncard = (BooleanCube.rowSupport v i).card := by
  classical
  rw [ncard_support_eq_card_filter, BooleanCube.rowSupport_def]

/-- `(Function.support v).ncard` is positive if and only if `v ≠ 0`. -/
theorem ncard_support_pos_iff {ι : Type*} [Finite ι] (v : ι → ℝ) :
    0 < (Function.support v).ncard ↔ v ≠ 0 := by
  classical
  cases nonempty_fintype ι
  rw [ncard_support_eq_card_filter, Finset.card_pos]
  simp [Finset.Nonempty, Function.ne_iff]

end SupportBridges

/-! ### 3. Minimum essential cover size and Linial–Radhakrishnan sparsity bound -/

section EssentialCoverSize

/-- For every dimension `n : ℕ`, there exists an essential cover of `{-1, 1}^n` consisting of
`n + 1` hyperplanes: the coordinate hyperplanes `{x_j = 1}` (`j < n`) together with
`{∑_{j < n} 3^j x_j = -∑_{j < n} 3^j}`. -/
theorem exists_isEssentialCover (n : ℕ) :
    ∃ (v : Fin (n + 1) → Fin n → ℝ) (μ : Fin (n + 1) → ℝ), SignCube.IsEssentialCover v μ := by
  let last : Fin (n + 1) := Fin.last n
  let wLast : Fin n → ℝ := fun j ↦ (3 : ℝ) ^ j.1
  let v : Fin (n + 1) → Fin n → ℝ := fun i ↦
    if _ : i = last then wLast else fun j ↦ if j.1 = i.1 then 1 else 0
  let μ : Fin (n + 1) → ℝ := fun i ↦
    if i = last then -∑ j : Fin n, wLast j else 1
  have hv_last : v last = wLast := by simp [v, last]
  have hμ_last : μ last = -∑ j : Fin n, wLast j := by simp [μ, last]
  have hv_coord : ∀ j : Fin n, v j.castSucc = fun r ↦ if r.1 = j.1 then 1 else 0 := fun j ↦ by
    have hne : j.castSucc ≠ last := Fin.ne_of_lt (Fin.castSucc_lt_last j)
    simp [v, hne]
  have hμ_coord : ∀ j : Fin n, μ j.castSucc = 1 := fun j ↦ by
    have hne : j.castSucc ≠ last := Fin.ne_of_lt (Fin.castSucc_lt_last j)
    simp [μ, hne]
  have hdot_coord : ∀ (x : Fin n → ℝ) (j : Fin n), v j.castSucc ⬝ᵥ x = x j := fun x j ↦ by
    rw [hv_coord, dotProduct]
    simp [Fin.val_inj]
  have hdot_neg_one : wLast ⬝ᵥ (fun _ : Fin n ↦ (-1 : ℝ)) = -∑ j : Fin n, wLast j := by
    simp [dotProduct, Finset.sum_neg_distrib]
  refine ⟨v, μ, (SignCube.isEssentialCover_iff_forall_isSignVec v μ).mpr ⟨?_, ?_, ?_⟩⟩
  · intro x hx
    by_cases hall : ∀ j : Fin n, x j = -1
    · refine ⟨last, ?_⟩
      rw [funext hall, hv_last, hμ_last, hdot_neg_one]
    · push Not at hall
      obtain ⟨j, hj⟩ := hall
      exact ⟨j.castSucc, by rw [hdot_coord, hμ_coord, (hx j).resolve_right hj]⟩
  · intro j
    rw [show (∃ i, v i j ≠ 0) ↔ _ from Iff.rfl]
    exact ⟨last, by rw [hv_last]; exact pow_ne_zero j.1 (by norm_num)⟩
  · intro i
    refine Fin.lastCases ?_ ?_ i
    · refine ⟨fun _ ↦ (-1 : ℝ), isSignVec_neg_one (Fin n), ?_, ?_⟩
      · rw [hv_last, hμ_last, hdot_neg_one]
      · intro i' hi'
        obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hi'
        rw [hdot_coord, hμ_coord]; norm_num
    · intro j
      let xj : Fin n → ℝ := fun r ↦ if r = j then 1 else -1
      have hxj_sign : SignCube.IsSignVec xj := fun r ↦ by
        by_cases hr : r = j <;> simp [xj, hr]
      refine ⟨xj, hxj_sign, ?_, ?_⟩
      · rw [hdot_coord, hμ_coord]; simp [xj]
      · intro i' hi'
        by_cases hilast : i' = last
        · subst hilast
          rw [hv_last, hμ_last, dotProduct]
          have hdiff : (∑ r : Fin n, wLast r * xj r) - (-∑ r : Fin n, wLast r) =
              2 * wLast j := by
            rw [sub_neg_eq_add, ← Finset.sum_add_distrib,
              ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
            have hrest : ∑ r ∈ Finset.univ.erase j, (wLast r * xj r + wLast r) = 0 :=
              Finset.sum_eq_zero fun r hr ↦ by simp [xj, (Finset.mem_erase.mp hr).1]
            rw [hrest, add_zero]; simp [xj]; ring
          intro heq
          have hwpos : 0 < wLast j := pow_pos (by norm_num) j.1
          linarith
        · obtain ⟨r, rfl⟩ := Fin.exists_castSucc_eq.mpr hilast
          have hrne : r ≠ j := fun h ↦ hi' (congrArg Fin.castSucc h)
          rw [hdot_coord, hμ_coord]
          simp only [xj, hrne, ↓reduceIte]
          norm_num

/-- The minimum number `e(n)` of hyperplanes in an essential cover of `{-1, 1}^n`. -/
noncomputable def minEssentialCoverSize (n : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ (v : Fin k → Fin n → ℝ) (μ : Fin k → ℝ), SignCube.IsEssentialCover v μ}

/-- Definitional expansion of `minEssentialCoverSize`. -/
theorem minEssentialCoverSize_def (n : ℕ) :
    minEssentialCoverSize n =
      sInf {k : ℕ | ∃ (v : Fin k → Fin n → ℝ) (μ : Fin k → ℝ), SignCube.IsEssentialCover v μ} := by
  rfl

/-- For every `n : ℕ`, there exists an essential cover of `{-1, 1}^n` achieving size
`minEssentialCoverSize n`. -/
theorem exists_minEssentialCoverSize_cover (n : ℕ) :
    ∃ (v : Fin (minEssentialCoverSize n) → Fin n → ℝ)
      (μ : Fin (minEssentialCoverSize n) → ℝ), SignCube.IsEssentialCover v μ := by
  rw [minEssentialCoverSize_def]
  exact Nat.sInf_mem
    (⟨n + 1, exists_isEssentialCover n⟩ :
      {k : ℕ | ∃ (v : Fin k → Fin n → ℝ) (μ : Fin k → ℝ), SignCube.IsEssentialCover v μ}.Nonempty)

/-- Upper bound `minEssentialCoverSize n ≤ n + 1` for every `n : ℕ`. -/
theorem minEssentialCoverSize_le_succ (n : ℕ) :
    minEssentialCoverSize n ≤ n + 1 := by
  rw [minEssentialCoverSize_def]
  exact Nat.sInf_le (exists_isEssentialCover n)

/-- Every essential cover of `{-1, 1}^n` has at least one hyperplane, so
`1 ≤ minEssentialCoverSize n`. -/
theorem one_le_minEssentialCoverSize (n : ℕ) :
    1 ≤ minEssentialCoverSize n := by
  obtain ⟨v, μ, hcov⟩ := exists_minEssentialCoverSize_cover n
  obtain ⟨i⟩ := hcov.nonempty_rows
  exact Fin.pos i

/-- Any lower bound `m ≤ k` valid for all essential covers of `{-1, 1}^n` transfers to
`m ≤ minEssentialCoverSize n`. -/
theorem le_minEssentialCoverSize {n m : ℕ}
    (hm : ∀ (k : ℕ) (v : Fin k → Fin n → ℝ) (μ : Fin k → ℝ),
      SignCube.IsEssentialCover v μ → m ≤ k) :
    m ≤ minEssentialCoverSize n := by
  obtain ⟨v, μ, hcov⟩ := exists_minEssentialCoverSize_cover n
  exact hm (minEssentialCoverSize n) v μ hcov

/-- In any essential cover `(v, μ)` of `{-1, 1}^ι` indexed by `κ`, every normal vector `v i`
has support size strictly less than `2 * |κ|`. -/
theorem card_rowSupport_lt_two_mul_of_isEssentialCover {ι κ : Type*} [Fintype ι] [Fintype κ]
    {v : κ → ι → ℝ} {μ : κ → ℝ} (hcov : SignCube.IsEssentialCover v μ) (i : κ) :
    (BooleanCube.rowSupport v i).card < 2 * Fintype.card κ := by
  have hk : 1 ≤ Fintype.card κ := Fintype.card_pos_iff.mpr hcov.nonempty_rows
  have hle := SignCube.card_rowSupport_le_two_mul_sub_two hcov i
  omega

/-- Support-ncard form of the Linial–Radhakrishnan sparsity bound: in any essential cover
`(v, μ)` of `{-1, 1}^ι` indexed by `κ`, `(Function.support (v i)).ncard < 2 * |κ|`. -/
theorem ncard_support_lt_two_mul_of_isEssentialCover {ι κ : Type*} [Fintype ι] [Fintype κ]
    {v : κ → ι → ℝ} {μ : κ → ℝ} (hcov : SignCube.IsEssentialCover v μ) (i : κ) :
    (Function.support (v i)).ncard < 2 * Fintype.card κ := by
  rw [ncard_support_row_eq_card_rowSupport]
  exact card_rowSupport_lt_two_mul_of_isEssentialCover hcov i

end EssentialCoverSize

/-! ### 4. Many-scales vectors on the cube and structured matrix decomposition -/

section ManyScalesAndDecomp

/-- The number of scales `S = ⌊n^{0.001}⌋` for ambient dimension `n`. -/
noncomputable def scaleCount (n : ℕ) : ℕ :=
  Nat.floor ((n : ℝ) ^ ((1 : ℝ) / 1000))

/-- Definitional expansion of `scaleCount`. -/
theorem scaleCount_def (n : ℕ) :
    scaleCount n = Nat.floor ((n : ℝ) ^ ((1 : ℝ) / 1000)) := by rfl

/-- Real cast bound `(scaleCount n : ℝ) ≤ n^{0.001}`. -/
theorem scaleCount_cast_le (n : ℕ) :
    (scaleCount n : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 1000) := by
  rw [scaleCount_def]
  exact Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg n) _)

/-- For `1000 ≤ n`, `1 ≤ scaleCount n`. -/
theorem one_le_scaleCount {n : ℕ} (hn : 1000 ≤ n) : 1 ≤ scaleCount n := by
  rw [scaleCount_def, Nat.one_le_floor_iff]
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  exact Real.one_le_rpow hn1 (by norm_num)

/-- For `2 ^ 1000 ≤ n`, `2 ≤ scaleCount n`. -/
theorem two_le_scaleCount {n : ℕ} (hn : 2 ^ 1000 ≤ n) : 2 ≤ scaleCount n := by
  rw [scaleCount_def]
  have hcast : ((2 : ℝ) ^ (1000 : ℝ)) ≤ (n : ℝ) := by
    have h1 : ((2 ^ 1000 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast] at h1
    exact_mod_cast h1
  refine Nat.le_floor ?_
  calc
    (2 : ℝ) = ((2 : ℝ) ^ (1000 : ℝ)) ^ ((1 : ℝ) / 1000) := by
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
    _ ≤ (n : ℝ) ^ ((1 : ℝ) / 1000) :=
      Real.rpow_le_rpow (by positivity) hcast (by norm_num)

/-- A vector `v : ι → ℝ` has many scales for ambient cube dimension `n` if it admits a
`scaleCount n`-part partition whose `ℓ₂`-norms decay by at least `ProbabilityTheory.yehudaC1`
at each step. -/
def HasManyScalesCube {ι : Type*} (v : ι → ℝ) (n : ℕ) : Prop :=
  HasManyScales v (scaleCount n)

/-- Definitional expansion of `HasManyScalesCube`. -/
theorem hasManyScalesCube_def {ι : Type*} (v : ι → ℝ) (n : ℕ) :
    HasManyScalesCube v n = HasManyScales v (scaleCount n) := by rfl

@[simp]
theorem hasManyScalesCube_iff {ι : Type*} (v : ι → ℝ) (n : ℕ) :
    HasManyScalesCube v n ↔ HasManyScales v (scaleCount n) := by rfl

/-- A vector `v : ι → ℝ` has many scales for ambient cube dimension `n` with smallest scale `δ`
if `HasManyScalesWithSmallest v (scaleCount n) δ`. -/
def HasManyScalesCubeWithSmallest {ι : Type*} (v : ι → ℝ) (n : ℕ) (δ : ℝ) : Prop :=
  HasManyScalesWithSmallest v (scaleCount n) δ

/-- Definitional expansion of `HasManyScalesCubeWithSmallest`. -/
theorem hasManyScalesCubeWithSmallest_def {ι : Type*} (v : ι → ℝ) (n : ℕ) (δ : ℝ) :
    HasManyScalesCubeWithSmallest v n δ = HasManyScalesWithSmallest v (scaleCount n) δ := by rfl

@[simp]
theorem hasManyScalesCubeWithSmallest_iff {ι : Type*} (v : ι → ℝ) (n : ℕ) (δ : ℝ) :
    HasManyScalesCubeWithSmallest v n δ ↔ HasManyScalesWithSmallest v (scaleCount n) δ := by rfl

/-- `HasManyScalesCubeWithSmallest` implies `HasManyScalesCube`. -/
theorem HasManyScalesCubeWithSmallest.hasManyScalesCube {ι : Type*} {v : ι → ℝ} {n : ℕ} {δ : ℝ}
    (hv : HasManyScalesCubeWithSmallest v n δ) : HasManyScalesCube v n := by
  rw [hasManyScalesCubeWithSmallest_iff] at hv
  exact HasManyScalesWithSmallest.hasManyScales hv

/-- Partition of the rows `Fin k = K₁ ∪ K₂ ∪ K₃ ∪ K₄` and columns `Fin n = N₁ ∪ N₂ ∪ N₃` of a
matrix `V : Fin k → Fin n → ℝ`, together with row-normalization factors `φ : Fin k → ℝ` on `K₃`,
satisfying `|N₁| ≥ n / 2`, column sparsity `≤ n^{0.04}` on `N₁ ∪ N₂`, vanishing of `K₁` on
`N₁ ∪ N₂`, vanishing of `K₂` on `N₁` with support `≥ 4 |K₂|^2` on `N₂`, normalized column
`ℓ₂`-squared mass `< n^{-0.196}` and `ℓ₁`-mass `< n^{-0.078}` on `K₃ × N₁`, and a `scaleCount n`
scales partition on `N₁ ∪ N₂` with non-zero smallest scale containing `N₁` for every row in
`K₄`. -/
structure MatrixDecomp {n k : ℕ} (V : Fin k → Fin n → ℝ) where
  /-- Rows supported exclusively on `N₃` (resolved in Phase I). -/
  K₁ : Finset (Fin k)
  /-- Rows supported on `N₂ ∪ N₃` with large support on `N₂` (resolved in Phase II). -/
  K₂ : Finset (Fin k)
  /-- Rows resolved in Phase III via Bang's plank lemma and randomized rounding. -/
  K₃ : Finset (Fin k)
  /-- Rows having `scaleCount n` scales on `N₁ ∪ N₂` with smallest scale containing `N₁`. -/
  K₄ : Finset (Fin k)
  /-- First column block (`|N₁| ≥ n / 2`), held open until Phase III. -/
  N₁ : Finset (Fin n)
  /-- Second column block, fixed during Phase II. -/
  N₂ : Finset (Fin n)
  /-- Third column block, fixed during Phase I. -/
  N₃ : Finset (Fin n)
  /-- Positive row-scaling factors normalizing rows of `K₃` to unit `ℓ₂`-norm on `N₁`. -/
  φ : Fin k → ℝ
  /-- Disjointness of `K₁` and `K₂`. -/
  disj_K₁₂ : Disjoint K₁ K₂
  /-- Disjointness of `K₁` and `K₃`. -/
  disj_K₁₃ : Disjoint K₁ K₃
  /-- Disjointness of `K₁` and `K₄`. -/
  disj_K₁₄ : Disjoint K₁ K₄
  /-- Disjointness of `K₂` and `K₃`. -/
  disj_K₂₃ : Disjoint K₂ K₃
  /-- Disjointness of `K₂` and `K₄`. -/
  disj_K₂₄ : Disjoint K₂ K₄
  /-- Disjointness of `K₃` and `K₄`. -/
  disj_K₃₄ : Disjoint K₃ K₄
  /-- Exhaustiveness `K₁ ∪ K₂ ∪ K₃ ∪ K₄ = Fin k`. -/
  union_K : K₁ ∪ K₂ ∪ K₃ ∪ K₄ = Finset.univ
  /-- Disjointness of `N₁` and `N₂`. -/
  disj_N₁₂ : Disjoint N₁ N₂
  /-- Disjointness of `N₁` and `N₃`. -/
  disj_N₁₃ : Disjoint N₁ N₃
  /-- Disjointness of `N₂` and `N₃`. -/
  disj_N₂₃ : Disjoint N₂ N₃
  /-- Exhaustiveness `N₁ ∪ N₂ ∪ N₃ = Fin n`. -/
  union_N : N₁ ∪ N₂ ∪ N₃ = Finset.univ
  /-- Size lower bound `|N₁| ≥ n / 2`. -/
  half_le_card_N₁ : (n : ℝ) / 2 ≤ N₁.card
  /-- Every column in `N₁ ∪ N₂` has at most `n^{0.04}` nonzero entries. -/
  col_sparse : ∀ j ∈ N₁ ∪ N₂,
    ((BooleanCube.colSupport V j).card : ℝ) ≤ (n : ℝ) ^ ((4 : ℝ) / 100)
  /-- Every row in `K₁` vanishes on `N₁ ∪ N₂`. -/
  K₁_zero : ∀ i ∈ K₁, ∀ j ∈ N₁ ∪ N₂, V i j = 0
  /-- Every row in `K₂` vanishes on `N₁`. -/
  K₂_zero_N₁ : ∀ i ∈ K₂, ∀ j ∈ N₁, V i j = 0
  /-- Every row in `K₂` has at least `4 |K₂|^2` nonzero entries on `N₂`. -/
  K₂_sparse_N₂ : ∀ i ∈ K₂, 4 * K₂.card ^ 2 ≤ (N₂.filter (fun j ↦ V i j ≠ 0)).card
  /-- Every row in `K₃` has a nonzero entry on `N₁`. -/
  K₃_nonzero : ∀ i ∈ K₃, ∃ j ∈ N₁, V i j ≠ 0
  /-- Positivity `0 < φ i` for every `i ∈ K₃`. -/
  φ_pos : ∀ i ∈ K₃, 0 < φ i
  /-- Unit `ℓ₂`-normalization `φ_i^2 ∑_{j ∈ N₁} V_{i,j}^2 = 1` for every `i ∈ K₃`. -/
  φ_norm : ∀ i ∈ K₃, φ i ^ 2 * ∑ j ∈ N₁, V i j ^ 2 = 1
  /-- Small column `ℓ₂`-squared mass `< n^{-0.196}` on `K₃ × N₁`. -/
  K₃_small_l2 : ∀ j ∈ N₁, ∑ i ∈ K₃, φ i ^ 2 * V i j ^ 2 < (n : ℝ) ^ (-(196 : ℝ) / 1000)
  /-- Small column `ℓ₁`-mass `< √(n^{0.04} n^{-0.196}) = n^{-0.078}` on `K₃ × N₁`. -/
  K₃_small_linf : ∀ j ∈ N₁, ∑ i ∈ K₃, |φ i * V i j| < (n : ℝ) ^ (-(78 : ℝ) / 1000)
  /-- Every row in `K₄` has a nonzero entry on `N₁`. -/
  K₄_nonzero : ∀ i ∈ K₄, ∃ j ∈ N₁, V i j ≠ 0
  /-- Every row in `K₄` admits a `scaleCount n` scales partition on `N₁ ∪ N₂` whose smallest
  scale contains `N₁`. -/
  K₄_many_scales : ∀ i ∈ K₄,
    ∃ (hS : 0 < scaleCount n) (P : Fin (scaleCount n) → Finset ↥(N₁ ∪ N₂)),
      ProbabilityTheory.HasScalesPartition (fun j : ↥(N₁ ∪ N₂) ↦ V i j.1) P ∧
      ∀ (j : Fin n) (hj : j ∈ N₁),
        (⟨j, Finset.mem_union_left _ hj⟩ : ↥(N₁ ∪ N₂)) ∈
          P ⟨scaleCount n - 1, Nat.sub_lt hS zero_lt_one⟩

/-- For every row `i ∈ d.K₄`, the projection of `V i` to `d.N₁ ∪ d.N₂` satisfies
`HasManyScalesCubeWithSmallest` with strictly positive smallest scale `δ > 0` (and in particular
`HasManyScalesCube`). -/
theorem MatrixDecomp.exists_hasManyScalesCubeWithSmallest_K₄ {n k : ℕ}
    {V : Fin k → Fin n → ℝ} (d : MatrixDecomp V) {i : Fin k} (hi : i ∈ d.K₄) :
    ∃ δ : ℝ, 0 < δ ∧
      HasManyScalesCubeWithSmallest (fun j : ↥(d.N₁ ∪ d.N₂) ↦ V i j.1) n δ ∧
      HasManyScalesCube (fun j : ↥(d.N₁ ∪ d.N₂) ↦ V i j.1) n := by
  obtain ⟨hS, P, hP, hN₁_sub⟩ := d.K₄_many_scales i hi
  obtain ⟨j₀, hj₀, hv₀⟩ := d.K₄_nonzero i hi
  let last : Fin (scaleCount n) := ⟨scaleCount n - 1, Nat.sub_lt hS zero_lt_one⟩
  let δ : ℝ := Real.sqrt (∑ j ∈ P last, V i j.1 ^ 2)
  have hδ_pos : 0 < δ := Real.sqrt_pos.mpr <|
    lt_of_lt_of_le (sq_pos_of_ne_zero hv₀)
      (Finset.single_le_sum (f := fun j : ↥(d.N₁ ∪ d.N₂) ↦ V i j.1 ^ 2)
        (fun _ _ ↦ sq_nonneg _) (hN₁_sub j₀ hj₀))
  have hms : HasManyScalesCubeWithSmallest (fun j : ↥(d.N₁ ∪ d.N₂) ↦ V i j.1) n δ :=
    ⟨hS, P, hP, rfl⟩
  exact ⟨δ, hδ_pos, hms, hms.hasManyScalesCube⟩

end ManyScalesAndDecomp

end Papers.arxiv_2105_13615

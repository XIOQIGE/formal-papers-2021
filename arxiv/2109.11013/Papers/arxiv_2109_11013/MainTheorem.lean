module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sai Teja Somu, Vidyanshu Mishra, "On a
   Generalization of Tupper's Formula for $m$ Colours and $n$ Dimensions", arXiv:2109.11013,
   https://arxiv.org/abs/2109.11013. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_11013.Lemmas
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Sigma
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Main Theorem and Multi-Colour 2D Specializations of Tupper's Formula

This module proves Theorem 1 (`\begin{Main}`) of `arXiv:2109.11013v1`, establishing that for any
integers `n ≥ 2`, `m ≥ 1`, and `A₁, ..., Aₙ ≥ 1` with `R = A₁ + ⋯ + Aₙ + m`, any `m` pairwise
disjoint subsets `S₁, ..., Sₘ` of `[0, A₁) × ⋯ × [0, Aₙ) ∩ ℤⁿ` are simultaneously encoded in the
`m` inequalities `1 / 2 < fᵢ(x₁, ..., xₙ)` on `[0, A₁) × ⋯ × [0, Aₙ₋₁) × [k, k + Aₙ)` via an
explicit natural number `k`.

It also formalizes the 3-colour `50 × 15` (`R = 68`) specialization (Equations (2)–(4) of
Section 1), the `106 × 17` 2D specialization, the multi-colour hypervoxel partition corollary, and
a concrete non-degenerate 3-colour pixel witness verifying joint satisfiability of all theorem
hypotheses.

## Main declarations

* `Papers.arxiv_2109_11013.tupper_generalization`: main theorem (Theorem 1 / `\begin{Main}`) for
  `m` colours and `n` dimensions.
* `Papers.arxiv_2109_11013.tupper_colour_partition`: pairwise disjointness and union recovery of
  coloured hypervoxel sets from the `m` Tupper inequalities.
* `Papers.arxiv_2109_11013.threeColourDimensions`: dimension vector `![50, 15]` for Equations
  (2)–(4).
* `Papers.arxiv_2109_11013.threeColourFormula_eq`: explicit algebraic form of Equations (2)–(4)
  with base `R = 68`.
* `Papers.arxiv_2109_11013.tupper_three_colour_2d`: specialization of Theorem 1 to `n = 2`,
  `m = 3`, `A₁ = 50`, `A₂ = 15`.
* `Papers.arxiv_2109_11013.nonvacuous_three_colour_witness`: concrete non-degenerate 3-colour
  `50 × 15` pixel witness satisfying all hypotheses of Theorem 1.

## Source correspondence

* Equations (2)–(4) (lines 44–48), Theorem 1 (`\begin{Main}`, lines 67–76), and Section 2 proof
  (lines 96–105) of `Tuppersformulageneralizationformcoloursandndimensions_arxiv.tex`
  (`arXiv:2109.11013v1`).
-/

public section

namespace Papers.arxiv_2109_11013

open Function

/-- On `x ∈ shiftedRealBox A k`, the exponent inside `tupperFormula hn A i x` simplifies to
`- voxelExponent (baseParam m A) (shiftedFloorTuple k x) (i.val + 1)`. -/
private lemma tupperFormula_exponent_eq {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (A : Fin n → ℕ) (S : Fin m → Set (Fin n → ℤ)) (hS : ∀ j, S j ⊆ voxelBox A)
    (i : Fin m) {x : Fin n → ℝ} (hx : x ∈ shiftedRealBox A (encodeConstant A S hS)) :
    -(∑ r : Fin n,
        if r.val + 1 = n then (baseParam m A : ℤ) * (⌊x r⌋ % (baseParam m A : ℤ))
        else (baseParam m A : ℤ) ^ (n - r.val) * ⌊x r⌋) - ((i.val + 1 : ℕ) : ℤ) =
      -voxelExponent (baseParam m A) (shiftedFloorTuple (encodeConstant A S hS) x)
        (i.val + 1) := by
  let last : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  have hxlast : 0 ≤ x last - (encodeConstant A S hS : ℝ) ∧
      x last - (encodeConstant A S hS : ℝ) < (A last : ℝ) := by
    have h := (mem_shiftedRealBox_iff A (encodeConstant A S hS) x).mp hx last
    have hlast_eq : last.val + 1 = n := by dsimp [last]; omega
    simpa [hlast_eq] using h
  have heq_emod := floor_last_emod_baseParam hn hm A S hS x hxlast
  dsimp only at heq_emod
  rw [voxelExponent_def]
  have hsum_eq :
      (∑ r : Fin n,
        if r.val + 1 = n then (baseParam m A : ℤ) * (⌊x r⌋ % (baseParam m A : ℤ))
        else (baseParam m A : ℤ) ^ (n - r.val) * ⌊x r⌋) =
      ∑ r : Fin n,
        shiftedFloorTuple (encodeConstant A S hS) x r * (baseParam m A : ℤ) ^ (n - r.val) := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [shiftedFloorTuple_apply]
    split_ifs with hr
    · have hr_last : r = last := Fin.ext (by dsimp [last]; omega)
      have hpow1 : n - last.val = 1 := by dsimp [last]; omega
      rw [hr_last, heq_emod, hpow1, pow_one, mul_comm]
    · rw [mul_comm]
  rw [hsum_eq]
  push_cast
  ring

/-- For pairwise disjoint subsets `S : Fin m → Set (Fin n → ℤ)` of `voxelBox A`, membership
`y ∈ S i` (given `y ∈ voxelBox A`) is equivalent to `0` lying in the image of `Σ j, S_fin j`
under `p ↦ voxelExponent R p.2 (p.1.val + 1) - voxelExponent R y (i.val + 1)`. -/
private lemma zero_mem_exponent_diff_image_iff {n m : ℕ} (hn : 2 ≤ n) (hm : 0 < m)
    {A : Fin n → ℕ} (hA : ∀ r, 0 < A r)
    (S : Fin m → Set (Fin n → ℤ)) (hS : ∀ j, S j ⊆ voxelBox A)
    (hDisj : Pairwise (Disjoint on S))
    (i : Fin m) {y : Fin n → ℤ} (hy : y ∈ voxelBox A) :
    let R := baseParam m A
    let S_fin : Fin m → Finset (Fin n → ℤ) :=
      fun j ↦ ((finite_voxelBox A).subset (hS j)).toFinset
    let pairs : Finset ((_ : Fin m) × (Fin n → ℤ)) := Finset.univ.sigma S_fin
    let φ : (_ : Fin m) × (Fin n → ℤ) → ℤ :=
      fun p ↦ voxelExponent R p.2 (p.1.val + 1) - voxelExponent R y (i.val + 1)
    (0 : ℤ) ∈ pairs.image φ ↔ y ∈ S i := by
  dsimp only
  set R := baseParam m A
  let S_fin : Fin m → Finset (Fin n → ℤ) :=
    fun j ↦ ((finite_voxelBox A).subset (hS j)).toFinset
  let pairs : Finset ((_ : Fin m) × (Fin n → ℤ)) := Finset.univ.sigma S_fin
  let φ : (_ : Fin m) × (Fin n → ℤ) → ℤ :=
    fun p ↦ voxelExponent R p.2 (p.1.val + 1) - voxelExponent R y (i.val + 1)
  have hinj := voxelExponent_injOn hn hm hA
  constructor
  · intro h0
    rcases Finset.mem_image.mp h0 with ⟨⟨j, v⟩, hp, hφ⟩
    have hv_mem : v ∈ S j := by
      have hv_fin : v ∈ S_fin j := (Finset.mem_sigma.mp hp).2
      exact (Set.Finite.mem_toFinset _).mp hv_fin
    have heq : voxelExponent R v (j.val + 1) = voxelExponent R y (i.val + 1) :=
      sub_eq_zero.mp hφ
    have hpair_eq : (j, v) = (i, y) := hinj (hS j hv_mem) hy heq
    have hji : j = i := congrArg Prod.fst hpair_eq
    have hvy : v = y := congrArg Prod.snd hpair_eq
    subst hji
    subst hvy
    exact hv_mem
  · intro hyi
    have hy_fin : y ∈ S_fin i := (Set.Finite.mem_toFinset _).mpr hyi
    have hnot_other : ∀ j ≠ i, y ∉ S j := fun j hji hyj ↦
      Set.disjoint_left.mp (hDisj hji) hyj hyi
    have _ := hnot_other
    refine Finset.mem_image.mpr ⟨⟨i, y⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ i, hy_fin⟩, ?_⟩
    simp

/-- On `x ∈ shiftedRealBox A k`, `1 / 2 < (tupperFormula (by omega) A i x : ℝ)` is equivalent
to `shiftedFloorTuple k x ∈ S i`. -/
private lemma half_lt_tupperFormula_iff_of_mem_shiftedRealBox {n m : ℕ} (hn : 2 ≤ n) (hm : 0 < m)
    {A : Fin n → ℕ} (hA : ∀ r, 0 < A r)
    (S : Fin m → Set (Fin n → ℤ)) (hS : ∀ j, S j ⊆ voxelBox A)
    (hDisj : Pairwise (Disjoint on S))
    (i : Fin m) {x : Fin n → ℝ} (hx : x ∈ shiftedRealBox A (encodeConstant A S hS)) :
    (1 / 2 : ℝ) < (tupperFormula (by omega) A i x : ℝ) ↔
      shiftedFloorTuple (encodeConstant A S hS) x ∈ S i := by
  set R := baseParam m A
  set k := encodeConstant A S hS
  have hn0 : 0 < n := by omega
  let S_fin : Fin m → Finset (Fin n → ℤ) :=
    fun j ↦ ((finite_voxelBox A).subset (hS j)).toFinset
  let pairs : Finset ((_ : Fin m) × (Fin n → ℤ)) := Finset.univ.sigma S_fin
  set y := shiftedFloorTuple k x
  have hy_box : y ∈ voxelBox A := (shiftedFloorTuple_mem_voxelBox_iff A k x).mpr hx
  let φ : (_ : Fin m) × (Fin n → ℤ) → ℤ :=
    fun p ↦ voxelExponent R p.2 (p.1.val + 1) - voxelExponent R y (i.val + 1)
  have hφ_inj : Set.InjOn φ pairs := by
    intro p hp q hq heq
    have hp_box : p.2 ∈ voxelBox A :=
      hS p.1 ((Set.Finite.mem_toFinset _).mp (Finset.mem_sigma.mp hp).2)
    have hq_box : q.2 ∈ voxelBox A :=
      hS q.1 ((Set.Finite.mem_toFinset _).mp (Finset.mem_sigma.mp hq).2)
    have hv_eq : voxelExponent (baseParam m A) p.2 (p.1.val + 1) =
        voxelExponent (baseParam m A) q.2 (q.1.val + 1) := by
      dsimp [φ] at heq
      linarith
    have hprod := voxelExponent_injOn hn hm hA (x₁ := (p.1, p.2)) (x₂ := (q.1, q.2))
      hp_box hq_box hv_eq
    rcases p with ⟨pj, pv⟩
    rcases q with ⟨qj, qv⟩
    cases congrArg Prod.fst hprod
    cases congrArg Prod.snd hprod
    rfl
  let last : Fin n := ⟨n - 1, Nat.sub_lt hn0 Nat.one_pos⟩
  have hxlast : 0 ≤ x last - (k : ℝ) ∧ x last - (k : ℝ) < (A last : ℝ) := by
    have h := (mem_shiftedRealBox_iff A k x).mp hx last
    have hlast_eq : last.val + 1 = n := by dsimp [last]; omega
    simpa [hlast_eq] using h
  have hdiv := floor_last_div_baseParam hn0 hm A S hS x hxlast
  dsimp only at hdiv
  have hexp := tupperFormula_exponent_eq hn0 hm A S hS i hx
  have hval :
      (⌊x last / (R : ℝ)⌋ : ℝ) *
        (2 : ℝ) ^
          (-(∑ r : Fin n,
            if r.val + 1 = n then (R : ℤ) * (⌊x r⌋ % (R : ℤ))
            else (R : ℤ) ^ (n - r.val) * ⌊x r⌋) - ((i.val + 1 : ℕ) : ℤ)) =
      ∑ a ∈ pairs.image φ, (2 : ℝ) ^ a := by
    rw [hdiv, hexp, Finset.sum_image hφ_inj]
    push_cast
    rw [Finset.sum_mul, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    have hv_box : v ∈ voxelBox A := hS j ((Set.Finite.mem_toFinset _).mp hv)
    rw [← zpow_natCast (2 : ℝ), natVoxelExponent_cast hv_box (Nat.succ_pos j.val),
      ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    congr 1
  rw [tupperFormula_def, hval, half_lt_floor_realMod_two_pow_sum_iff]
  exact zero_mem_exponent_diff_image_iff hn hm hA S hS hDisj i hy_box

/-- Theorem 1 (`\begin{Main}` of `arXiv:2109.11013v1`): for any integers `n ≥ 2`, `m ≥ 1`, and
`A₁, ..., Aₙ ≥ 1` with `R = A₁ + ⋯ + Aₙ + m`, and any `m` pairwise disjoint subsets
`S₁, ..., Sₘ` of `S = [0, A₁) × ⋯ × [0, Aₙ) ∩ ℤⁿ`, there exists a natural number `k` (given by
`encodeConstant A S hS`) such that for every `i : Fin m`, the set of `(x₁, ..., xₙ)` in
`[0, A₁) × ⋯ × [0, Aₙ₋₁) × [k, k + Aₙ)` satisfying `1 / 2 < fᵢ(x₁, ..., xₙ)` equals
`{(x₁, ..., xₙ) | (⌊x₁⌋, ..., ⌊xₙ₋₁⌋, ⌊xₙ - k⌋) ∈ Sᵢ}`. -/
theorem tupper_generalization {n m : ℕ} (hn : 2 ≤ n) (hm : 0 < m)
    {A : Fin n → ℕ} (hA : ∀ r, 0 < A r)
    (S : Fin m → Set (Fin n → ℤ)) (hS : ∀ j, S j ⊆ voxelBox A)
    (hDisj : Pairwise (Disjoint on S)) :
    let k := encodeConstant A S hS
    ∀ i : Fin m,
      {x : Fin n → ℝ | (1 / 2 : ℝ) < (tupperFormula (by omega) A i x : ℝ) ∧
        x ∈ shiftedRealBox A k} =
      {x : Fin n → ℝ | shiftedFloorTuple k x ∈ S i} := by
  dsimp only
  intro i
  ext x
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hgt, hx⟩
    exact (half_lt_tupperFormula_iff_of_mem_shiftedRealBox hn hm hA S hS hDisj i hx).mp hgt
  · intro hyi
    have hx : x ∈ shiftedRealBox A (encodeConstant A S hS) :=
      (shiftedFloorTuple_mem_voxelBox_iff A (encodeConstant A S hS) x).mp (hS i hyi)
    exact ⟨(half_lt_tupperFormula_iff_of_mem_shiftedRealBox hn hm hA S hS hDisj i hx).mpr hyi, hx⟩

/-- Multi-colour hypervoxel reconstruction corollary (lines 77 of `arXiv:2109.11013v1`): the `m`
coloured graph sets in `[0, A₁) × ⋯ × [0, Aₙ₋₁) × [k, k + Aₙ)` are pairwise disjoint and their
union equals the preimage of `⋃ i, Sᵢ` under `shiftedFloorTuple k`. -/
theorem tupper_colour_partition {n m : ℕ} (hn : 2 ≤ n) (hm : 0 < m)
    {A : Fin n → ℕ} (hA : ∀ r, 0 < A r)
    (S : Fin m → Set (Fin n → ℤ)) (hS : ∀ j, S j ⊆ voxelBox A)
    (hDisj : Pairwise (Disjoint on S)) :
    let k := encodeConstant A S hS
    let G : Fin m → Set (Fin n → ℝ) := fun i ↦
      {x : Fin n → ℝ | (1 / 2 : ℝ) < (tupperFormula (by omega) A i x : ℝ) ∧
        x ∈ shiftedRealBox A k}
    Pairwise (Disjoint on G) ∧ (⋃ i, G i) = (shiftedFloorTuple k) ⁻¹' (⋃ i, S i) := by
  dsimp only
  have hmain := tupper_generalization hn hm hA S hS hDisj
  dsimp only at hmain
  refine ⟨?_, ?_⟩
  · intro i j hij
    dsimp only [Function.onFun]
    rw [hmain i, hmain j]
    exact (hDisj hij).preimage (shiftedFloorTuple (encodeConstant A S hS))
  · ext x
    simp only [Set.mem_iUnion, Set.mem_preimage]
    exact exists_congr fun i ↦ Set.ext_iff.mp (hmain i) x

/-- Dimension bounds `A₁ = 50, A₂ = 15` for the 3-colour 2D examples in Section 1
(Equations (2)–(4), Figures 2 and 3). -/
def threeColourDimensions : Fin 2 → ℕ :=
  ![50, 15]

/-- For `m = 3` colours and `A = ![50, 15]`, the base parameter equals `R = 50 + 15 + 3 = 68`. -/
@[simp]
lemma baseParam_threeColourDimensions : baseParam 3 threeColourDimensions = 68 := by
  rw [baseParam_def]
  decide

/-- Explicit algebraic form of Equations (2), (3), and (4) (`i : Fin 3`, corresponding to
colours `1, 2, 3` = blue, red, green) on `(x, y) : ℝ × ℝ`:
`fᵢ(x, y) = ⌊bmod(⌊y / 68⌋ * 2^(-68² ⌊x⌋ - 68 (⌊y⌋ % 68) - (i + 1)), 2)⌋`. -/
theorem threeColourFormula_eq (i : Fin 3) (x y : ℝ) :
    tupperFormula (by decide) threeColourDimensions i ![x, y] =
      ⌊realMod
        ((⌊y / 68⌋ : ℝ) *
          (2 : ℝ) ^ (-(68 : ℤ) ^ 2 * ⌊x⌋ - 68 * (⌊y⌋ % 68) - ((i.val + 1 : ℕ) : ℤ)))
        2⌋ := by
  rw [tupperFormula_def]
  simp only [baseParam_threeColourDimensions, Fin.sum_univ_two, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Nat.reduceSubDiff]
  norm_num
  congr 4
  ring

/-- Specialization of Theorem 1 to the 3-colour `50 × 15` (`R = 68`) case of Equations (2)–(4). -/
theorem tupper_three_colour_2d (S : Fin 3 → Set (Fin 2 → ℤ))
    (hS : ∀ j, S j ⊆ voxelBox threeColourDimensions)
    (hDisj : Pairwise (Disjoint on S)) :
    let k := encodeConstant threeColourDimensions S hS
    ∀ i : Fin 3,
      {p : Fin 2 → ℝ | (1 / 2 : ℝ) < (tupperFormula (by decide) threeColourDimensions i p : ℝ) ∧
        p ∈ shiftedRealBox threeColourDimensions k} =
      {p : Fin 2 → ℝ | shiftedFloorTuple k p ∈ S i} :=
  tupper_generalization (by decide) (by decide)
    (fun r ↦ by fin_cases r <;> decide) S hS hDisj

/-- Dimension bounds `A₁ = 106, A₂ = 17` for the `106 × 17` monochrome 2D grid of Section 1. -/
def monochromeDimensions : Fin 2 → ℕ :=
  ![106, 17]

/-- Specialization of Theorem 1 to `m = 1` colour and `106 × 17` 2D dimensions. -/
theorem tupper_monochrome_2d (S : Fin 1 → Set (Fin 2 → ℤ))
    (hS : ∀ j, S j ⊆ voxelBox monochromeDimensions) :
    let k := encodeConstant monochromeDimensions S hS
    {p : Fin 2 → ℝ |
      (1 / 2 : ℝ) < (tupperFormula (by decide) monochromeDimensions (0 : Fin 1) p : ℝ) ∧
      p ∈ shiftedRealBox monochromeDimensions k} =
    {p : Fin 2 → ℝ | shiftedFloorTuple k p ∈ S (0 : Fin 1)} :=
  tupper_generalization (by decide) (by decide)
    (fun r ↦ by fin_cases r <;> decide) S hS
    (fun i j hij ↦ absurd (Subsingleton.elim i j) hij) (0 : Fin 1)

/-- Concrete non-degenerate 3-colour `50 × 15` pixel witness verifying that all hypotheses of
Theorem 1 (`n ≥ 2`, `m ≥ 1`, `Aᵣ ≥ 1`, pairwise disjoint nonempty `S₁, S₂, S₃ ⊆ voxelBox A`)
are jointly satisfiable and separate points across distinct colours. -/
theorem nonvacuous_three_colour_witness :
    ∃ (S : Fin 3 → Set (Fin 2 → ℤ)) (hS : ∀ j, S j ⊆ voxelBox threeColourDimensions),
      Pairwise (Disjoint on S) ∧
      (∀ j, (S j).Nonempty) ∧
      let k := encodeConstant threeColourDimensions S hS
      (![(1 / 2 : ℝ), (k : ℝ) + 1 / 2] ∈
        {p : Fin 2 → ℝ |
          (1 / 2 : ℝ) < (tupperFormula (by decide) threeColourDimensions (0 : Fin 3) p : ℝ) ∧
          p ∈ shiftedRealBox threeColourDimensions k}) ∧
      (![(3 / 2 : ℝ), (k : ℝ) + 5 / 2] ∈
        {p : Fin 2 → ℝ |
          (1 / 2 : ℝ) < (tupperFormula (by decide) threeColourDimensions (1 : Fin 3) p : ℝ) ∧
          p ∈ shiftedRealBox threeColourDimensions k}) ∧
      (![(99 / 2 : ℝ), (k : ℝ) + 29 / 2] ∈
        {p : Fin 2 → ℝ |
          (1 / 2 : ℝ) < (tupperFormula (by decide) threeColourDimensions (2 : Fin 3) p : ℝ) ∧
          p ∈ shiftedRealBox threeColourDimensions k}) := by
  let S : Fin 3 → Set (Fin 2 → ℤ) :=
    ![{![(0 : ℤ), 0]}, {![(1 : ℤ), 2]}, {![(49 : ℤ), 14]}]
  have hS : ∀ j, S j ⊆ voxelBox threeColourDimensions := by
    intro j v hv
    fin_cases j <;>
      · simp only [S, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Fin.mk_one, Fin.reduceFinMk, Set.mem_singleton_iff] at hv
        subst hv
        rw [mem_voxelBox_iff]
        intro r
        fin_cases r <;> decide
  have hDisj : Pairwise (Disjoint on S) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    intro v hvi hvj
    fin_cases i <;> fin_cases j <;> simp at hij
    all_goals
      simp only [S, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Fin.mk_one, Fin.reduceFinMk, Set.mem_singleton_iff] at hvi hvj
      rw [hvi] at hvj
      have h0 := congrFun hvj 0
      have h1 := congrFun hvj 1
      simp at h0 h1
  have hNonempty : ∀ j, (S j).Nonempty := by
    intro j
    fin_cases j
    · exact ⟨![0, 0], by simp [S]⟩
    · exact ⟨![1, 2], by simp [S]⟩
    · exact ⟨![49, 14], by simp [S]⟩
  refine ⟨S, hS, hDisj, hNonempty, ?_, ?_, ?_⟩
  · rw [tupper_three_colour_2d S hS hDisj 0]
    ext r
    fin_cases r <;> simp [S, shiftedFloorTuple_apply] <;> norm_num
  · rw [tupper_three_colour_2d S hS hDisj 1]
    ext r
    fin_cases r <;> simp [S, shiftedFloorTuple_apply] <;> norm_num
  · rw [tupper_three_colour_2d S hS hDisj 2]
    ext r
    fin_cases r <;> simp [S, shiftedFloorTuple_apply] <;> norm_num

end Papers.arxiv_2109_11013

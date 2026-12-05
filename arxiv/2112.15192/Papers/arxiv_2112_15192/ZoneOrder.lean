module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Cook, Stephan Held, Keld Helsgaun,
   "Constrained Local Search for Last-Mile Routing", arXiv:2112.15192,
   https://arxiv.org/abs/2112.15192. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_15192.ClusterConstraints
import Mathlib.Data.List.Destutter

/-!
# Driver Zone Order, Neighbor/Path Constraints, and Big-M Transformations

Formalizes Section 4.4 of William Cook, Stephan Held, and Keld
Helsgaun, *Constrained Local Search for Last-Mile Routing* (`arXiv:2112.15192`), in Lean with
standard axioms:

1. **Final-subsequence zone position `zoneVisit`**:
   1-based `lastOneBasedPos` (with single-pass fold equivalence), `zoneVisit` and `optZoneVisit`
   assigning `0` to the depot zone `none`, injectivity on visited zones, and bijection onto
   `{1, ..., k}` on clustered tours.
2. **Neighbor and path zone constraints**:
   `SatisfiesNeighborConstraint` (`|visit(a) - visit(b)| = 1`), `SatisfiesPathConstraint`
   (`visit(a) = visit(b) - 1`), single-pass violation penalty `zoneOrderPenalty`, and exact
   unique enforcement of a target driver zone order `[z₁, ..., zₖ]` via `(z₁, z₂)` path and
   `(zᵢ, zᵢ₊₁)` neighbor constraints (`compressedZones_eq_iff_path_and_neighbors`) plus sharpness.
3. **Neighbor and path Big-$M$ travel-time transformations**:
   `neighborBoundaryCount` (`2` vs `4`), `neighborTransformedCost`, and neighbor Big-$M$
   sufficiency (`satisfiesNeighborConstraint_of_neighborTransformedCost_le`); `reverseZoneArcCount`
   (`1` vs `0`), `pathPenaltyArcCount` (`2` vs `3` vs `4`), `pathTransformedCost`, and path
   Big-$M$ sufficiency (`satisfiesPathConstraint_of_pathTransformedCost_le`).
4. **Concrete multi-zone non-vacuity benchmark**:
   6-stop, 3-zone routing instance with depot and delivery time windows verifying clustered, split,
   and reversed tours jointly.

## Main declarations

- `Papers.arxiv_2112_15192.lastOneBasedPos`, `Papers.arxiv_2112_15192.zoneVisit`,
  `Papers.arxiv_2112_15192.optZoneVisit`,
  `Papers.arxiv_2112_15192.bijOn_zoneVisit_of_isZoneClustered`
- `Papers.arxiv_2112_15192.SatisfiesNeighborConstraint`,
  `Papers.arxiv_2112_15192.SatisfiesPathConstraint`,
  `Papers.arxiv_2112_15192.zoneOrderPenalty`,
  `Papers.arxiv_2112_15192.compressedZones_eq_iff_path_and_neighbors`,
  `Papers.arxiv_2112_15192.exists_unclustered_path_not_compressedZones_eq`
- `Papers.arxiv_2112_15192.neighborBoundaryCount`,
  `Papers.arxiv_2112_15192.neighborTransformedCost`,
  `Papers.arxiv_2112_15192.neighborBoundaryCount_eq_two_iff`,
  `Papers.arxiv_2112_15192.rootedTourCost_neighborTransformedCost_eq_add_two_mul_iff`,
  `Papers.arxiv_2112_15192.satisfiesNeighborConstraint_of_neighborTransformedCost_le`,
  `Papers.arxiv_2112_15192.reverseZoneArcCount`,
  `Papers.arxiv_2112_15192.pathPenaltyArcCount`,
  `Papers.arxiv_2112_15192.pathTransformedCost`,
  `Papers.arxiv_2112_15192.rootedTourCost_pathTransformedCost_eq_add_two_mul_iff`,
  `Papers.arxiv_2112_15192.satisfiesPathConstraint_of_pathTransformedCost_le`
- `Papers.arxiv_2112_15192.multiZoneBenchmark_nonvacuity`

## Source correspondence

- `jpt.tex`:  (lines 527–574).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2112_15192

open PaperLib

private lemma destutter_cons_same' {α : Type*} [DecidableEq α] (x : α) (xs : List α) :
    (x :: x :: xs).destutter (· ≠ ·) = (x :: xs).destutter (· ≠ ·) := by simp [List.destutter_cons']

private lemma destutter_cons_ne' {α : Type*} [DecidableEq α] {x y : α} (hxy : x ≠ y)
    (xs : List α) : (x :: y :: xs).destutter (· ≠ ·) = x :: (y :: xs).destutter (· ≠ ·) := by
  simp [List.destutter_cons', hxy]

private lemma mem_destutter_ne' {α : Type*} [DecidableEq α] {z : α} {l : List α} :
    z ∈ l.destutter (· ≠ ·) ↔ z ∈ l := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    cases xs with
    | nil => simp
    | cons y ys =>
      by_cases hxy : x = y
      · subst hxy; rw [destutter_cons_same', ih]; simp
      · rw [destutter_cons_ne' hxy]; simp [ih]

/-! ### §4.4 Driver Zone Order, `zoneVisit`, Neighbor/Path Constraints, and Transformations -/

/-- 1-based position of the final occurrence of `z` in a list `cs` (`0` if `z ∉ cs`). -/
def lastOneBasedPos {Z : Type*} [DecidableEq Z] (z : Z) : List Z → ℕ
  | [] => 0
  | c :: cs =>
      let tailPos := lastOneBasedPos z cs
      if tailPos ≠ 0 then tailPos + 1 else if c = z then 1 else 0

@[simp, grind =] lemma lastOneBasedPos_nil {Z : Type*} [DecidableEq Z] (z : Z) :
    lastOneBasedPos z [] = 0 := rfl

lemma lastOneBasedPos_cons {Z : Type*} [DecidableEq Z] (z c : Z) (cs : List Z) :
    lastOneBasedPos z (c :: cs) =
      if lastOneBasedPos z cs ≠ 0 then lastOneBasedPos z cs + 1
      else if c = z then 1 else 0 := rfl

@[simp, grind =] theorem lastOneBasedPos_eq_zero_iff {Z : Type*} [DecidableEq Z] {z : Z}
    {cs : List Z} : lastOneBasedPos z cs = 0 ↔ z ∉ cs := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    rw [lastOneBasedPos_cons]
    by_cases htail : lastOneBasedPos z cs = 0
    · have hnot : z ∉ cs := ih.mp htail
      by_cases hcz : c = z
      · subst hcz; simp [htail]
      · simp [htail, hnot, hcz, Ne.symm hcz]
    · have hmem : z ∈ cs := by by_contra hnot; exact htail (ih.mpr hnot)
      simp [htail, hmem]

theorem one_le_lastOneBasedPos_iff {Z : Type*} [DecidableEq Z] {z : Z} {cs : List Z} :
    1 ≤ lastOneBasedPos z cs ↔ z ∈ cs := by rw [← not_iff_not]; simp

theorem lastOneBasedPos_le_length {Z : Type*} [DecidableEq Z] (z : Z) (cs : List Z) :
    lastOneBasedPos z cs ≤ cs.length := by
  induction cs with
  | nil => simp
  | cons c cs ih => rw [lastOneBasedPos_cons, List.length_cons]; split_ifs <;> omega

theorem getElem_lastOneBasedPos {Z : Type*} [DecidableEq Z] {z : Z} {cs : List Z} (hz : z ∈ cs) :
    cs[lastOneBasedPos z cs - 1]'(by
      have h1 := one_le_lastOneBasedPos_iff.mpr hz
      have h2 := lastOneBasedPos_le_length z cs; omega) = z := by
  induction cs with
  | nil => simp at hz
  | cons c cs ih =>
    by_cases htail : z ∈ cs
    · have hpos : lastOneBasedPos z cs ≠ 0 := by
        have h1 := one_le_lastOneBasedPos_iff.mpr htail; omega
      have hval : lastOneBasedPos z (c :: cs) - 1 = (lastOneBasedPos z cs - 1) + 1 := by
        rw [lastOneBasedPos_cons, ite_eq_left hpos]; omega
      simp only [hval, List.getElem_cons_succ]; exact ih htail
    · have hzero : lastOneBasedPos z cs = 0 := lastOneBasedPos_eq_zero_iff.mpr htail
      have hcz : c = z := ((List.mem_cons.mp hz).resolve_right htail).symm
      subst hcz
      have hval : lastOneBasedPos c (c :: cs) - 1 = 0 := by simp [lastOneBasedPos_cons, hzero]
      simp only [hval, List.getElem_cons_zero]

theorem lastOneBasedPos_getElem_of_nodup {Z : Type*} [DecidableEq Z] {cs : List Z}
    (hnd : cs.Nodup) {i : ℕ} (hi : i < cs.length) : lastOneBasedPos cs[i] cs = i + 1 := by
  have hmem : cs[i] ∈ cs := List.getElem_mem hi
  have h1 := one_le_lastOneBasedPos_iff.mpr hmem
  have hinj := (List.Nodup.getElem_inj_iff hnd).mp (getElem_lastOneBasedPos hmem); omega

theorem lastOneBasedPos_eq_idxOf_add_one_of_nodup {Z : Type*} [DecidableEq Z] {cs : List Z}
    (hnd : cs.Nodup) {z : Z} (hz : z ∈ cs) : lastOneBasedPos z cs = cs.idxOf z + 1 := by
  have hlt : cs.idxOf z < cs.length := List.idxOf_lt_length_of_mem hz
  simpa [List.getElem_idxOf hlt] using lastOneBasedPos_getElem_of_nodup hnd hlt

/-- Single-pass fold equivalence for `lastOneBasedPos`. -/
theorem lastOneBasedPos_eq_singlePass {Z : Type*} [DecidableEq Z] (z : Z) (cs : List Z) :
    lastOneBasedPos z cs =
      (cs.foldl (fun (st : ℕ × ℕ) c ↦ (st.1 + 1, if c = z then st.1 else st.2)) (1, 0)).2 := by
  have haux : ∀ (l : List Z) (idx acc : ℕ), 1 ≤ idx →
      (l.foldl (fun (st : ℕ × ℕ) c ↦ (st.1 + 1, if c = z then st.1 else st.2)) (idx, acc)).2 =
        if lastOneBasedPos z l = 0 then acc else idx - 1 + lastOneBasedPos z l := by
    intro l; induction l with
    | nil => simp
    | cons c l ih =>
      intro idx acc hidx
      rw [List.foldl_cons, ih (idx + 1) _ (by omega), lastOneBasedPos_cons]
      by_cases ht : lastOneBasedPos z l = 0
      · by_cases hcz : c = z <;> simp [ht, hcz]; omega
      · rw [ite_eq_right ht, ite_eq_left ht]
        have hnz : lastOneBasedPos z l + 1 ≠ 0 := by omega
        rw [ite_eq_right hnz]; omega
  rw [haux cs 1 0 (by omega)]; by_cases ht : lastOneBasedPos z cs = 0 <;> simp [ht]

/-- Position `visit(z)` of customer zone `z` in tour `T`: the 1-based index of the final
subsequence of `z` in `compressedZones zoneOf T` (`0` if `z` is not visited in `T`). -/
def zoneVisit {N Z : Type*} [DecidableEq Z] (zoneOf : N → Z) (T : List N) (z : Z) : ℕ :=
  lastOneBasedPos z (compressedZones zoneOf T)

lemma zoneVisit_def {N Z : Type*} [DecidableEq Z] (zoneOf : N → Z) (T : List N) (z : Z) :
    zoneVisit zoneOf T z = lastOneBasedPos z (compressedZones zoneOf T) := rfl

/-- Extended zone visit position on `Option Z`, assigning `0` to the depot zone `none`. -/
def optZoneVisit {N Z : Type*} [DecidableEq Z] (zoneOf : N → Z) (T : List N) : Option Z → ℕ
  | none => 0
  | some z => zoneVisit zoneOf T z

lemma optZoneVisit_def {N Z : Type*} [DecidableEq Z] (zoneOf : N → Z) (T : List N)
    (oz : Option Z) :
    optZoneVisit zoneOf T oz = match oz with | none => 0 | some z => zoneVisit zoneOf T z := rfl

@[simp, grind =] lemma optZoneVisit_none {N Z : Type*} [DecidableEq Z] (zoneOf : N → Z)
    (T : List N) : optZoneVisit zoneOf T none = 0 := rfl

@[simp, grind =] lemma optZoneVisit_some {N Z : Type*} [DecidableEq Z] (zoneOf : N → Z)
    (T : List N) (z : Z) : optZoneVisit zoneOf T (some z) = zoneVisit zoneOf T z := rfl

@[simp, grind =] lemma zoneVisit_nil {N Z : Type*} [DecidableEq Z] (zoneOf : N → Z) (z : Z) :
    zoneVisit zoneOf [] z = 0 := rfl

@[simp, grind =] theorem zoneVisit_eq_zero_iff {N Z : Type*} [DecidableEq Z] {zoneOf : N → Z}
    {T : List N} {z : Z} : zoneVisit zoneOf T z = 0 ↔ z ∉ T.map zoneOf := by simp [zoneVisit_def]

theorem one_le_zoneVisit_iff {N Z : Type*} [DecidableEq Z] {zoneOf : N → Z} {T : List N}
    {z : Z} : 1 ≤ zoneVisit zoneOf T z ↔ z ∈ T.map zoneOf := by
  rw [zoneVisit_def, one_le_lastOneBasedPos_iff, mem_compressedZones_iff]

theorem zoneVisit_le_length_compressedZones {N Z : Type*} [DecidableEq Z] (zoneOf : N → Z)
    (T : List N) (z : Z) : zoneVisit zoneOf T z ≤ (compressedZones zoneOf T).length :=
  lastOneBasedPos_le_length z (compressedZones zoneOf T)

/-- Even when `T` splits zones, `zoneVisit zoneOf T` is injective on visited customer zones. -/
theorem zoneVisit_injOn {N Z : Type*} [DecidableEq Z] (zoneOf : N → Z) (T : List N) :
    Set.InjOn (zoneVisit zoneOf T) {z : Z | z ∈ T.map zoneOf} := by
  intro z₁ hz₁ z₂ hz₂ heq
  have hg₁ := getElem_lastOneBasedPos (mem_compressedZones_iff.mpr hz₁)
  have hg₂ := getElem_lastOneBasedPos (mem_compressedZones_iff.mpr hz₂)
  have hidx : lastOneBasedPos z₁ (compressedZones zoneOf T) - 1 =
      lastOneBasedPos z₂ (compressedZones zoneOf T) - 1 := by
    rw [← zoneVisit_def, ← zoneVisit_def, heq]
  rw [← hg₁, ← hg₂]; exact getElem_congr_idx hidx

/-- On a zone-clustered tour `T`, `(compressedZones zoneOf T).length` equals visited zone card. -/
theorem length_compressedZones_of_isZoneClustered {N Z : Type*} [DecidableEq Z]
    {zoneOf : N → Z} {T : List N} (hC : IsZoneClustered zoneOf T) :
    (compressedZones zoneOf T).length = (T.map zoneOf).toFinset.card := by
  rw [← toFinset_compressedZones,
    List.toFinset_card_of_nodup ((isZoneClustered_iff_nodup_compressedZones zoneOf T).mp hC)]

/-- On a zone-clustered tour `T`, `zoneVisit` assigns `i + 1` to `(compressedZones zoneOf T)[i]`. -/
theorem zoneVisit_getElem_of_isZoneClustered {N Z : Type*} [DecidableEq Z] {zoneOf : N → Z}
    {T : List N} (hC : IsZoneClustered zoneOf T) {i : ℕ}
    (hi : i < (compressedZones zoneOf T).length) :
    zoneVisit zoneOf T (compressedZones zoneOf T)[i] = i + 1 :=
  lastOneBasedPos_getElem_of_nodup ((isZoneClustered_iff_nodup_compressedZones zoneOf T).mp hC) hi

/-- On a zone-clustered tour `T`, first-occurrence and final-subsequence positions coincide. -/
theorem zoneVisit_eq_idxOf_add_one_of_isZoneClustered {N Z : Type*} [DecidableEq Z]
    {zoneOf : N → Z} {T : List N} (hC : IsZoneClustered zoneOf T) {z : Z} (hz : z ∈ T.map zoneOf) :
    zoneVisit zoneOf T z = (compressedZones zoneOf T).idxOf z + 1 :=
  lastOneBasedPos_eq_idxOf_add_one_of_nodup
    ((isZoneClustered_iff_nodup_compressedZones zoneOf T).mp hC) (mem_compressedZones_iff.mpr hz)

/-- On a zone-clustered tour `T`, `zoneVisit` bijects visited customer zones onto `{1, ..., k}`. -/
theorem bijOn_zoneVisit_of_isZoneClustered {N Z : Type*} [DecidableEq Z] {zoneOf : N → Z}
    {T : List N} (hC : IsZoneClustered zoneOf T) :
    Set.BijOn (zoneVisit zoneOf T) (↑(T.map zoneOf).toFinset)
      (Set.Icc 1 (compressedZones zoneOf T).length) := by
  refine ⟨fun z hz ↦ ⟨one_le_zoneVisit_iff.mpr (List.mem_toFinset.mp hz),
      zoneVisit_le_length_compressedZones zoneOf T z⟩,
    fun _ hz₁ _ hz₂ heq ↦
      zoneVisit_injOn zoneOf T (List.mem_toFinset.mp hz₁) (List.mem_toFinset.mp hz₂) heq,
    fun m ⟨hm1, hmk⟩ ↦ ?_⟩
  have hi : m - 1 < (compressedZones zoneOf T).length := by omega
  refine ⟨(compressedZones zoneOf T)[m - 1],
    List.mem_toFinset.mpr (mem_compressedZones_iff.mp (List.getElem_mem hi)), ?_⟩
  rw [zoneVisit_getElem_of_isZoneClustered hC hi]; omega

/-- Neighbor constraint on customer zones `(a, b)`: `|visit(a) - visit(b)| = 1` over `ℤ`. -/
def SatisfiesNeighborConstraint {N Z : Type*} [DecidableEq Z] (zoneOf : N → Z) (T : List N)
    (a b : Z) : Prop := |(zoneVisit zoneOf T a : ℤ) - (zoneVisit zoneOf T b : ℤ)| = 1

lemma satisfiesNeighborConstraint_def {N Z : Type*} [DecidableEq Z] (zoneOf : N → Z) (T : List N)
    (a b : Z) :
    SatisfiesNeighborConstraint zoneOf T a b =
      (|(zoneVisit zoneOf T a : ℤ) - (zoneVisit zoneOf T b : ℤ)| = 1) := rfl

@[simp, grind =] lemma satisfiesNeighborConstraint_iff {N Z : Type*} [DecidableEq Z]
    {zoneOf : N → Z} {T : List N} {a b : Z} :
    SatisfiesNeighborConstraint zoneOf T a b ↔
      |(zoneVisit zoneOf T a : ℤ) - (zoneVisit zoneOf T b : ℤ)| = 1 := Iff.rfl

instance decidableSatisfiesNeighborConstraint {N Z : Type*} [DecidableEq Z] (zoneOf : N → Z)
    (T : List N) (a b : Z) : Decidable (SatisfiesNeighborConstraint zoneOf T a b) :=
  inferInstanceAs (Decidable (|(zoneVisit zoneOf T a : ℤ) - (zoneVisit zoneOf T b : ℤ)| = 1))

/-- Path constraint on customer zones `(a, b)`: `visit(a) = visit(b) - 1` over `ℤ`. -/
def SatisfiesPathConstraint {N Z : Type*} [DecidableEq Z] (zoneOf : N → Z) (T : List N)
    (a b : Z) : Prop := (zoneVisit zoneOf T a : ℤ) = (zoneVisit zoneOf T b : ℤ) - 1

lemma satisfiesPathConstraint_def {N Z : Type*} [DecidableEq Z] (zoneOf : N → Z) (T : List N)
    (a b : Z) :
    SatisfiesPathConstraint zoneOf T a b =
      ((zoneVisit zoneOf T a : ℤ) = (zoneVisit zoneOf T b : ℤ) - 1) := rfl

@[simp, grind =] lemma satisfiesPathConstraint_iff_add_one {N Z : Type*} [DecidableEq Z]
    {zoneOf : N → Z} {T : List N} {a b : Z} :
    SatisfiesPathConstraint zoneOf T a b ↔ zoneVisit zoneOf T a + 1 = zoneVisit zoneOf T b := by
  rw [satisfiesPathConstraint_def]; omega

instance decidableSatisfiesPathConstraint {N Z : Type*} [DecidableEq Z] (zoneOf : N → Z)
    (T : List N) (a b : Z) : Decidable (SatisfiesPathConstraint zoneOf T a b) :=
  inferInstanceAs (Decidable ((zoneVisit zoneOf T a : ℤ) = (zoneVisit zoneOf T b : ℤ) - 1))

/-- Every satisfied path constraint implies the corresponding neighbor constraint. -/
theorem SatisfiesPathConstraint.satisfiesNeighborConstraint {N Z : Type*} [DecidableEq Z]
    {zoneOf : N → Z} {T : List N} {a b : Z} (h : SatisfiesPathConstraint zoneOf T a b) :
    SatisfiesNeighborConstraint zoneOf T a b := by
  rw [satisfiesPathConstraint_def] at h; rw [satisfiesNeighborConstraint_def]
  have hsub : (zoneVisit zoneOf T a : ℤ) - (zoneVisit zoneOf T b : ℤ) = -1 := by omega
  rw [hsub]; norm_num

/-- Symmetry of `SatisfiesNeighborConstraint`. -/
theorem satisfiesNeighborConstraint_comm {N Z : Type*} [DecidableEq Z] (zoneOf : N → Z)
    (T : List N) (a b : Z) :
    SatisfiesNeighborConstraint zoneOf T a b ↔ SatisfiesNeighborConstraint zoneOf T b a := by
  rw [satisfiesNeighborConstraint_def, satisfiesNeighborConstraint_def, abs_sub_comm]

/-- A neighbor constraint on `(a, b)` holds iff either `(a, b)` or `(b, a)` is a path. -/
theorem satisfiesNeighborConstraint_iff_or_path {N Z : Type*} [DecidableEq Z] (zoneOf : N → Z)
    (T : List N) (a b : Z) :
    SatisfiesNeighborConstraint zoneOf T a b ↔
      SatisfiesPathConstraint zoneOf T a b ∨ SatisfiesPathConstraint zoneOf T b a := by
  rw [satisfiesNeighborConstraint_def, satisfiesPathConstraint_def, satisfiesPathConstraint_def,
    abs_eq (by norm_num : (0 : ℤ) ≤ 1)]; omega

/-- Penalty function charging `ρ_neigh` per violated neighbor constraint and `ρ_path` per violated
path constraint. -/
def zoneOrderPenalty {N Z : Type*} [DecidableEq Z] (ρ_neigh ρ_path : ℝ)
    (neighList pathList : List (Z × Z)) (zoneOf : N → Z) (T : List N) : ℝ :=
  ρ_neigh *
      ((neighList.countP
        (fun p ↦ !decide (SatisfiesNeighborConstraint zoneOf T p.1 p.2)) : ℕ) : ℝ) +
    ρ_path *
      ((pathList.countP
        (fun p ↦ !decide (SatisfiesPathConstraint zoneOf T p.1 p.2)) : ℕ) : ℝ)

lemma zoneOrderPenalty_def {N Z : Type*} [DecidableEq Z] (ρ_neigh ρ_path : ℝ)
    (neighList pathList : List (Z × Z)) (zoneOf : N → Z) (T : List N) :
    zoneOrderPenalty ρ_neigh ρ_path neighList pathList zoneOf T =
      ρ_neigh *
        ((neighList.countP
          (fun p ↦ !decide (SatisfiesNeighborConstraint zoneOf T p.1 p.2)) : ℕ) : ℝ) +
      ρ_path *
        ((pathList.countP
          (fun p ↦ !decide (SatisfiesPathConstraint zoneOf T p.1 p.2)) : ℕ) : ℝ) := rfl

/-- Nonnegativity of `zoneOrderPenalty` when `0 ≤ ρ_neigh` and `0 ≤ ρ_path`. -/
theorem zoneOrderPenalty_nonneg {N Z : Type*} [DecidableEq Z] {ρ_neigh ρ_path : ℝ}
    (h_neigh : 0 ≤ ρ_neigh) (h_path : 0 ≤ ρ_path) (neighList pathList : List (Z × Z))
    (zoneOf : N → Z) (T : List N) :
    0 ≤ zoneOrderPenalty ρ_neigh ρ_path neighList pathList zoneOf T := by
  rw [zoneOrderPenalty_def]; positivity

/-- For `0 < ρ_neigh` and `0 < ρ_path`, `zoneOrderPenalty = 0` iff all constraints hold. -/
theorem zoneOrderPenalty_eq_zero_iff {N Z : Type*} [DecidableEq Z] {ρ_neigh ρ_path : ℝ}
    (h_neigh : 0 < ρ_neigh) (h_path : 0 < ρ_path) (neighList pathList : List (Z × Z))
    (zoneOf : N → Z) (T : List N) :
    zoneOrderPenalty ρ_neigh ρ_path neighList pathList zoneOf T = 0 ↔
      (∀ p ∈ neighList, SatisfiesNeighborConstraint zoneOf T p.1 p.2) ∧
        (∀ p ∈ pathList, SatisfiesPathConstraint zoneOf T p.1 p.2) := by
  rw [zoneOrderPenalty_def]
  set cN := neighList.countP (fun p ↦ !decide (SatisfiesNeighborConstraint zoneOf T p.1 p.2))
  set cP := pathList.countP (fun p ↦ !decide (SatisfiesPathConstraint zoneOf T p.1 p.2))
  have hcN_nn : 0 ≤ ρ_neigh * (cN : ℝ) := by positivity
  have hcP_nn : 0 ≤ ρ_path * (cP : ℝ) := by positivity
  have hzero : ρ_neigh * (cN : ℝ) + ρ_path * (cP : ℝ) = 0 ↔ cN = 0 ∧ cP = 0 := by
    refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ by simp [h1, h2]⟩
    have hcN0 : (cN : ℝ) = 0 := (mul_eq_zero.mp (by linarith)).resolve_left h_neigh.ne'
    have hcP0 : (cP : ℝ) = 0 := (mul_eq_zero.mp (by linarith)).resolve_left h_path.ne'
    exact ⟨by exact_mod_cast hcN0, by exact_mod_cast hcP0⟩
  rw [hzero]; simp [cN, cP, List.countP_eq_zero]

private lemma injective_path_neighbors_eq_id {k : ℕ} (hk : 2 ≤ k) {f : ℕ → ℕ}
    (h_inj : ∀ i < k, ∀ j < k, f i = f j → i = j)
    (h_bound : ∀ i < k, 1 ≤ f i ∧ f i ≤ k)
    (h_path : f 0 + 1 = f 1)
    (h_neigh : ∀ i, 1 ≤ i → i + 1 < k → f i + 1 = f (i + 1) ∨ f (i + 1) + 1 = f i) :
    ∀ i < k, f i = i + 1 := by
  have hstep : ∀ m < k, f m = f 0 + m := by
    intro m; induction m using Nat.strongRecOn with
    | ind m ih =>
      intro hm
      rcases m with _ | _ | m'
      · simp
      · exact h_path.symm
      · have ihm1 := ih (m' + 1) (by omega) (by omega)
        have ihm0 := ih m' (by omega) (by omega)
        have hidx2 : m' + 1 + 1 = m' + 2 := rfl
        rcases h_neigh (m' + 1) (by omega) hm with hfwd | hbwd
        · rw [hidx2] at hfwd ⊢; omega
        · exfalso
          rw [hidx2] at hbwd
          have heq : f (m' + 2) = f m' := by omega
          have hidx := h_inj (m' + 2) hm m' (by omega) heq; omega
  have h0 : 1 ≤ f 0 := (h_bound 0 (by omega)).1
  have hlast : f (k - 1) ≤ k := (h_bound (k - 1) (by omega)).2
  have hlast_eq := hstep (k - 1) (by omega)
  have hf0 : f 0 = 1 := by omega
  intro i hi; rw [hstep i hi, hf0]; omega

/-- Enforcing full driver zone order: for any duplicate-free target zone sequence
`zs = [z₁, ..., zₖ]` and any zone-clustered tour `T` visiting the exact same customer zones as
`zs`, a single path constraint on `(zs[0], zs[1])` (when `2 ≤ zs.length`) together with neighbor
constraints on `(zs[i], zs[i + 1])` for `1 ≤ i` (`i + 1 < zs.length`, i.e., 1-based
`i = 2, ..., k - 1`) uniquely forces `compressedZones zoneOf T = zs`. -/
theorem compressedZones_eq_iff_path_and_neighbors {N Z : Type*} [DecidableEq Z]
    {zoneOf : N → Z} {T : List N} {zs : List Z} (hC : IsZoneClustered zoneOf T)
    (hzs_nd : zs.Nodup) (hVisited : ∀ z : Z, z ∈ T.map zoneOf ↔ z ∈ zs) :
    compressedZones zoneOf T = zs ↔
      (∀ _h2 : 2 ≤ zs.length, SatisfiesPathConstraint zoneOf T zs[0] zs[1]) ∧
        (∀ (i : ℕ) (_hi1 : 1 ≤ i) (hi2 : i + 1 < zs.length),
          SatisfiesNeighborConstraint zoneOf T (zs[i]'(by omega)) zs[i + 1]) := by
  have hcs_nd := (isZoneClustered_iff_nodup_compressedZones zoneOf T).mp hC
  have hperm : (compressedZones zoneOf T).Perm zs :=
    (List.perm_ext_iff_of_nodup hcs_nd hzs_nd).mpr fun z ↦
      mem_compressedZones_iff.trans (hVisited z)
  have hlen : (compressedZones zoneOf T).length = zs.length := hperm.length_eq
  refine ⟨fun heq ↦ ⟨fun h2 ↦ ?_, fun i _ hi2 ↦ ?_⟩, fun ⟨hpath, hneigh⟩ ↦ ?_⟩
  · subst heq
    rw [satisfiesPathConstraint_iff_add_one,
      zoneVisit_getElem_of_isZoneClustered hC (by omega),
      zoneVisit_getElem_of_isZoneClustered hC (by omega)]
  · subst heq
    apply SatisfiesPathConstraint.satisfiesNeighborConstraint
    rw [satisfiesPathConstraint_iff_add_one,
      zoneVisit_getElem_of_isZoneClustered hC (by omega),
      zoneVisit_getElem_of_isZoneClustered hC hi2]
  · rcases lt_or_ge zs.length 2 with hlt2 | hge2
    · rcases zs with _ | ⟨z₀, _ | ⟨z₁, zs_tl⟩⟩
      · exact List.length_eq_zero_iff.mp hlen
      · obtain ⟨c, hc⟩ := List.length_eq_one_iff.mp hlen
        have hmem : c ∈ [z₀] := (hVisited c).mp (mem_compressedZones_iff.mp (by simp [hc]))
        rw [hc, List.mem_singleton.mp hmem]
      · simp at hlt2
    · let f : ℕ → ℕ := fun i ↦ if hi : i < zs.length then zoneVisit zoneOf T zs[i] else 0
      have hf_eq : ∀ i (hi : i < zs.length), f i = zoneVisit zoneOf T zs[i] := by
        intro i hi; simp [f, hi]
      have hf_id : ∀ i < zs.length, f i = i + 1 := injective_path_neighbors_eq_id hge2
        (fun i hi j hj heq ↦ by
          rw [hf_eq i hi, hf_eq j hj] at heq
          exact (List.Nodup.getElem_inj_iff hzs_nd).mp (zoneVisit_injOn zoneOf T
            ((hVisited _).mpr (List.getElem_mem hi))
            ((hVisited _).mpr (List.getElem_mem hj)) heq))
        (fun i hi ↦ by
          rw [hf_eq i hi]
          exact ⟨one_le_zoneVisit_iff.mpr ((hVisited _).mpr (List.getElem_mem hi)),
            hlen ▸ zoneVisit_le_length_compressedZones zoneOf T zs[i]⟩)
        (by
          rw [hf_eq 0 (by omega), hf_eq 1 (by omega)]
          exact satisfiesPathConstraint_iff_add_one.mp (hpath hge2))
        (fun i hi1 hi2 ↦ by
          rw [hf_eq i (by omega), hf_eq (i + 1) hi2]
          simpa only [satisfiesNeighborConstraint_iff_or_path, satisfiesPathConstraint_iff_add_one]
            using hneigh i hi1 hi2)
      refine List.ext_getElem hlen fun i hi₁ hi₂ ↦ ?_
      have hvi : zoneVisit zoneOf T zs[i] = i + 1 := by rw [← hf_eq i hi₂]; exact hf_id i hi₂
      have hci := zoneVisit_getElem_of_isZoneClustered hC hi₁
      exact zoneVisit_injOn zoneOf T
        (mem_compressedZones_iff.mp (List.getElem_mem hi₁))
        ((hVisited _).mpr (List.getElem_mem hi₂)) (hci.trans hvi.symm)

/-- Sharpness witness for `IsZoneClustered`: the unclustered tour `T = [1, 0, 1]` on `Fin 2` visits
both zones `{0, 1}` and satisfies `SatisfiesPathConstraint id T 0 1` (`visit(0) = 2`,
`visit(1) = 3`), yet `compressedZones id T = [1, 0, 1] ≠ [0, 1]`. -/
theorem exists_unclustered_path_not_compressedZones_eq :
    ∃ T : List (Fin 2),
      ¬ IsZoneClustered id T ∧
      (∀ z : Fin 2, z ∈ T.map id ↔ z ∈ ([0, 1] : List (Fin 2))) ∧
      SatisfiesPathConstraint id T 0 1 ∧
      compressedZones id T ≠ [0, 1] :=
  ⟨[1, 0, 1], by decide, by decide, by decide, by decide⟩

/-! ### Neighbor and Path Big-M Travel-Time Transformations -/

private lemma countChain_false_append_false_destutter :
    ∀ l : List Bool,
      countChain (· != ·) (false :: l ++ [false]) = 2 * (l.destutter (· ≠ ·)).count true
  | [] => rfl
  | [b] => by cases b <;> rfl
  | false :: false :: rest => by
    rw [destutter_cons_same']
    have ih := countChain_false_append_false_destutter (false :: rest)
    change countChain (· != ·) (false :: false :: (false :: rest ++ [false])) = _
    rw [countChain_cons_cons]; simpa using ih
  | false :: true :: rest => by
    rw [destutter_cons_ne' (by decide)]
    have ih := countChain_false_append_false_destutter (true :: rest)
    change countChain (· != ·) (false :: false :: (true :: rest ++ [false])) = _
    rw [countChain_cons_cons]; simpa using ih
  | true :: false :: rest => by
    rw [destutter_cons_ne' (by decide), List.count_cons_self]
    have ih := countChain_false_append_false_destutter (false :: rest)
    have hstep : countChain (· != ·) (false :: true :: false :: rest ++ [false]) =
        2 + countChain (· != ·) (false :: false :: rest ++ [false]) := by
      change countChain (· != ·) (false :: true :: false :: (rest ++ [false])) =
        2 + countChain (· != ·) (false :: false :: (rest ++ [false]))
      rw [countChain_cons_cons, countChain_cons_cons, countChain_cons_cons]; simp; omega
    rw [hstep, ih]; omega
  | true :: true :: rest => by
    rw [destutter_cons_same']
    have ih := countChain_false_append_false_destutter (true :: rest)
    have hstep : countChain (· != ·) (false :: true :: true :: rest ++ [false]) =
        countChain (· != ·) (false :: true :: rest ++ [false]) := by
      change countChain (· != ·) (false :: true :: true :: (rest ++ [false])) =
        countChain (· != ·) (false :: true :: (rest ++ [false]))
      rw [countChain_cons_cons, countChain_cons_cons, countChain_cons_cons]; simp
    exact hstep.trans ih

private lemma destutter_count_true_eq_one_of_count_one :
    ∀ {bs : List Bool}, bs.count true = 1 → (bs.destutter (· ≠ ·)).count true = 1
  | [], h => by simp at h
  | [b], h => by cases b <;> simp_all
  | a :: b :: rest, h => by
    cases a <;> cases b
    · rw [destutter_cons_same']
      exact destutter_count_true_eq_one_of_count_one (by simpa using h)
    · rw [destutter_cons_ne' (by decide), List.count_cons_of_ne (by decide)]
      have h' : (true :: rest).count true = 1 := by simpa using h
      exact destutter_count_true_eq_one_of_count_one h'
    · rw [destutter_cons_ne' (by decide), List.count_cons_self]
      have h0 : ((false :: rest).destutter (· ≠ ·)).count true = 0 := by
        rw [List.count_eq_zero, mem_destutter_ne']
        exact List.count_eq_zero.mp (by simp only [List.count_cons_self] at h; omega)
      omega
    · simp only [List.count_cons_self] at h; omega

private lemma count_true_ge_two_of_adj_true :
    ∀ {l : List Bool} {i : ℕ} (hi : i + 1 < l.length),
      l[i] = true → l[i + 1] = true → 2 ≤ l.count true
  | [], _, hi, _, _ => by simp at hi
  | [_], _, hi, _, _ => by simp at hi
  | a :: b :: rest, 0, _, h1, h2 => by
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h1 h2
    cases a <;> simp_all
  | a :: b :: rest, i' + 1, hi, h1, h2 => by
    have ih := count_true_ge_two_of_adj_true (l := b :: rest) (i := i')
      (by simp at hi ⊢; omega) h1 h2
    cases a
    · simp only [List.count_cons_of_ne (by decide : false ≠ true)]; exact ih
    · simp only [List.count_cons_self]; omega

private lemma destutter_count_true_of_count_two :
    ∀ {bs : List Bool}, bs.count true = 2 →
      ((bs.destutter (· ≠ ·)).count true = 1 ↔
        ∃ (i : ℕ) (hi : i + 1 < bs.length), bs[i] = true ∧ bs[i + 1] = true) ∧
      ((bs.destutter (· ≠ ·)).count true = 1 ∨ (bs.destutter (· ≠ ·)).count true = 2)
  | [], h => by simp at h
  | [b], h => by cases b <;> simp at h
  | false :: b :: rest, h => by
    have hbs : (b :: rest).count true = 2 := by simpa using h
    obtain ⟨ih_iff, ih_or⟩ := destutter_count_true_of_count_two hbs
    have hiff :
        (∃ (i : ℕ) (hi : i + 1 < (b :: rest).length),
          (b :: rest)[i] = true ∧ (b :: rest)[i + 1] = true) ↔
        (∃ (i : ℕ) (hi : i + 1 < (false :: b :: rest).length),
          (false :: b :: rest)[i] = true ∧ (false :: b :: rest)[i + 1] = true) := by
      refine ⟨fun ⟨i, hi, h1, h2⟩ ↦ ⟨i + 1, by simp at hi ⊢; omega, h1, h2⟩,
        fun ⟨i, hi, h1, h2⟩ ↦ ?_⟩
      cases i with | zero => simp at h1 | succ i' => exact ⟨i', by simp at hi ⊢; omega, h1, h2⟩
    cases b
    · rw [destutter_cons_same']; exact ⟨ih_iff.trans hiff, ih_or⟩
    · rw [destutter_cons_ne' (by decide), List.count_cons_of_ne (by decide)]
      exact ⟨ih_iff.trans hiff, ih_or⟩
  | true :: true :: rest, h => by
    have hrest : rest.count true = 0 := by simp only [List.count_cons_self] at h; omega
    rw [destutter_cons_same']
    have h1 := destutter_count_true_eq_one_of_count_one (bs := true :: rest) (by simp [hrest])
    refine ⟨⟨fun _ ↦ ⟨0, by simp, rfl, rfl⟩, fun _ ↦ h1⟩, Or.inl h1⟩
  | true :: false :: rest, h => by
    have hrest : rest.count true = 1 := by
      have hc : (true :: false :: rest).count true = rest.count true + 1 := by simp
      omega
    rw [destutter_cons_ne' (by decide), List.count_cons_self]
    have hc1 := destutter_count_true_eq_one_of_count_one (bs := false :: rest) (by simp [hrest])
    rw [hc1]
    have hno : ¬ ∃ (i : ℕ) (hi : i + 1 < (true :: false :: rest).length),
        (true :: false :: rest)[i] = true ∧ (true :: false :: rest)[i + 1] = true := by
      rintro ⟨i, hi, h1, h2⟩
      rcases i with _ | _ | i''
      · simp at h2
      · simp at h1
      · have hc := count_true_ge_two_of_adj_true (l := rest) (i := i'') (by simp at hi; omega) h1 h2
        omega
    exact ⟨⟨fun h12 ↦ False.elim (by omega), fun hex ↦ False.elim (hno hex)⟩, Or.inr rfl⟩

/-- Boolean indicator testing whether node `u : Option N` belongs to customer zones `Z_a ∪ Z_b`. -/
def inZonePair {N Z : Type*} [DecidableEq Z] (zoneOf : N → Z) (a b : Z) (u : Option N) : Bool :=
  decide (nodeZone zoneOf u = some a ∨ nodeZone zoneOf u = some b)

lemma inZonePair_def {N Z : Type*} [DecidableEq Z] (zoneOf : N → Z) (a b : Z) (u : Option N) :
    inZonePair zoneOf a b u = decide (nodeZone zoneOf u = some a ∨ nodeZone zoneOf u = some b) :=
  rfl

@[simp, grind =] lemma inZonePair_none {N Z : Type*} [DecidableEq Z] (zoneOf : N → Z) (a b : Z) :
    inZonePair zoneOf a b none = false := by simp [inZonePair_def]

@[simp, grind =] lemma inZonePair_some {N Z : Type*} [DecidableEq Z] (zoneOf : N → Z) (a b : Z)
    (v : N) : inZonePair zoneOf a b (some v) = decide (zoneOf v = a ∨ zoneOf v = b) := by
  simp [inZonePair_def]

/-- Number of boundary arcs of `Z_a ∪ Z_b` around the closed rooted tour `T`. -/
def neighborBoundaryCount {N Z : Type*} [DecidableEq Z] (zoneOf : N → Z) (a b : Z)
    (T : List N) : ℕ :=
  (rootedTourArcs T).countP (fun e ↦ inZonePair zoneOf a b e.1 != inZonePair zoneOf a b e.2)

lemma neighborBoundaryCount_def {N Z : Type*} [DecidableEq Z] (zoneOf : N → Z) (a b : Z)
    (T : List N) :
    neighborBoundaryCount zoneOf a b T =
      (rootedTourArcs T).countP
        (fun e ↦ inZonePair zoneOf a b e.1 != inZonePair zoneOf a b e.2) := rfl

/-- Travel-time transformation for a neighbor constraint `(a, b)`, adding `M` to boundary arcs. -/
def neighborTransformedCost {N Z : Type*} [DecidableEq Z] (cost : Option N → Option N → ℝ)
    (zoneOf : N → Z) (a b : Z) (M : ℝ) (u v : Option N) : ℝ :=
  cost u v + if inZonePair zoneOf a b u != inZonePair zoneOf a b v then M else 0

lemma neighborTransformedCost_def {N Z : Type*} [DecidableEq Z] (cost : Option N → Option N → ℝ)
    (zoneOf : N → Z) (a b : Z) (M : ℝ) (u v : Option N) :
    neighborTransformedCost cost zoneOf a b M u v =
      cost u v + if inZonePair zoneOf a b u != inZonePair zoneOf a b v then M else 0 := rfl

/-- Exact cost decomposition for `neighborTransformedCost`. -/
theorem rootedTourCost_neighborTransformedCost {N Z : Type*} [DecidableEq Z]
    (cost : Option N → Option N → ℝ) (zoneOf : N → Z) (a b : Z) (M : ℝ) (T : List N) :
    rootedTourCost (neighborTransformedCost cost zoneOf a b M) T =
      rootedTourCost cost T + M * (neighborBoundaryCount zoneOf a b T : ℝ) := by
  unfold neighborTransformedCost
  rw [rootedTourCost_add,
    rootedTourCost_ite_const (fun e ↦ inZonePair zoneOf a b e.1 != inZonePair zoneOf a b e.2),
    ← neighborBoundaryCount_def]

private lemma count_true_map_pred {Z : Type*} (p : Z → Bool) :
    ∀ cs : List Z, (cs.map p).count true = (cs.filter p).length
  | [] => rfl
  | c :: cs => by cases hp : p c <;> simp [hp, count_true_map_pred p cs]

private lemma filter_pair_length_of_nodup {Z : Type*} [DecidableEq Z] {cs : List Z}
    (hnd : cs.Nodup) {a b : Z} (hab : a ≠ b) (ha : a ∈ cs) (hb : b ∈ cs) :
    (cs.filter (fun z ↦ decide (z = a ∨ z = b))).length = 2 := by
  rw [← List.toFinset_card_of_nodup (hnd.filter _)]
  have hset : (cs.filter (fun z ↦ decide (z = a ∨ z = b))).toFinset = {a, b} := by
    ext z
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, Finset.mem_insert,
      Finset.mem_singleton]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨by rcases h with rfl | rfl <;> assumption, h⟩⟩
  rw [hset, Finset.card_pair hab]

/-- Exact boundary-arc formula on clustered tours: `2` when `(a, b)` are neighbors, else `4`. -/
theorem neighborBoundaryCount_eq_ite_of_isZoneClustered {N Z : Type*} [DecidableEq Z]
    {zoneOf : N → Z} {T : List N} (hC : IsZoneClustered zoneOf T) {a b : Z} (hab : a ≠ b)
    (ha : a ∈ T.map zoneOf) (hb : b ∈ T.map zoneOf) :
    neighborBoundaryCount zoneOf a b T =
      if SatisfiesNeighborConstraint zoneOf T a b then 2 else 4 := by
  have hT : T ≠ [] := fun hnil ↦ by simp [hnil] at ha
  let pOz : Option Z → Bool := fun oz ↦ decide (oz = some a ∨ oz = some b)
  let pZ : Z → Bool := fun z ↦ decide (z = a ∨ z = b)
  have hin : ∀ u : Option N, inZonePair zoneOf a b u = pOz (nodeZone zoneOf u) := fun _ ↦ rfl
  rw [neighborBoundaryCount_def, rootedTourArcs_def]
  simp_rw [hin]
  rw [countChain_map_pair (nodeZone zoneOf) (fun x y ↦ pOz x != pOz y)]
  have hmap : (Optimization.tourNodes T).map (nodeZone zoneOf) =
      none :: (T.map zoneOf).map some ++ [none] := by
    simp [Optimization.tourNodes_def, nodeZone_def, List.map_map]
  rw [hmap, countChain_eq_destutter_ne _ (fun _ ↦ by simp),
    destutter_ne_none_cons_map_some_append_none (by simp [hT]), ← compressedZones_def]
  have hbool :
      countChain (fun x y ↦ pOz x != pOz y)
          (none :: (compressedZones zoneOf T).map some ++ [none]) =
        countChain (· != ·) (false :: (compressedZones zoneOf T).map pZ ++ [false]) := by
    have hmap2 :
        (none :: (compressedZones zoneOf T).map some ++ [none]).map pOz =
          false :: (compressedZones zoneOf T).map pZ ++ [false] := by
      simp [pOz, pZ, List.map_map, Function.comp_def]
    rw [← hmap2]
    change List.countP (fun p ↦ pOz p.1 != pOz p.2)
        ((none :: (compressedZones zoneOf T).map some ++ [none]).zip
          (none :: (compressedZones zoneOf T).map some ++ [none]).tail) =
      countChain (· != ·) ((none :: (compressedZones zoneOf T).map some ++ [none]).map pOz)
    exact countChain_map_pair pOz (· != ·) _
  rw [hbool, countChain_false_append_false_destutter]
  have hcs_nd := (isZoneClustered_iff_nodup_compressedZones zoneOf T).mp hC
  have ha_cs : a ∈ compressedZones zoneOf T := mem_compressedZones_iff.mpr ha
  have hb_cs : b ∈ compressedZones zoneOf T := mem_compressedZones_iff.mpr hb
  have hcnt2 : ((compressedZones zoneOf T).map pZ).count true = 2 := by
    rw [count_true_map_pred]; exact filter_pair_length_of_nodup hcs_nd hab ha_cs hb_cs
  obtain ⟨hc_iff, hc_or⟩ := destutter_count_true_of_count_two hcnt2
  have hadj_iff :
      (∃ (i : ℕ) (hi : i + 1 < ((compressedZones zoneOf T).map pZ).length),
        ((compressedZones zoneOf T).map pZ)[i] = true ∧
          ((compressedZones zoneOf T).map pZ)[i + 1] = true) ↔
        SatisfiesNeighborConstraint zoneOf T a b := by
    rw [satisfiesNeighborConstraint_iff_or_path]
    simp only [List.length_map, List.getElem_map]
    refine ⟨fun ⟨i, hi, hi1, hi2⟩ ↦ ?_, fun hpath ↦ ?_⟩
    · have hi1' := decide_eq_true_eq.mp hi1
      have hi2' := decide_eq_true_eq.mp hi2
      have hne_adj : (compressedZones zoneOf T)[i] ≠ (compressedZones zoneOf T)[i + 1] :=
        (List.Nodup.getElem_inj_iff hcs_nd).ne.mpr (by omega)
      have hvi := zoneVisit_getElem_of_isZoneClustered hC (i := i) (by omega)
      have hvi1 := zoneVisit_getElem_of_isZoneClustered hC (i := i + 1) hi
      rcases hi1' with ha_eq | hb_eq <;> rcases hi2' with ha_eq2 | hb_eq2
      · exact False.elim (hne_adj (ha_eq.trans ha_eq2.symm))
      · left; rw [satisfiesPathConstraint_iff_add_one]
        have hva : zoneVisit zoneOf T a = i + 1 := ha_eq ▸ hvi
        have hvb : zoneVisit zoneOf T b = i + 2 := hb_eq2 ▸ hvi1
        omega
      · right; rw [satisfiesPathConstraint_iff_add_one]
        have hvb : zoneVisit zoneOf T b = i + 1 := hb_eq ▸ hvi
        have hva : zoneVisit zoneOf T a = i + 2 := ha_eq2 ▸ hvi1
        omega
      · exact False.elim (hne_adj (hb_eq.trans hb_eq2.symm))
    · obtain ⟨ia, hia, rfl_a⟩ := List.getElem_of_mem ha_cs
      obtain ⟨ib, hib, rfl_b⟩ := List.getElem_of_mem hb_cs
      have hva : zoneVisit zoneOf T a = ia + 1 :=
        rfl_a ▸ zoneVisit_getElem_of_isZoneClustered hC hia
      have hvb : zoneVisit zoneOf T b = ib + 1 :=
        rfl_b ▸ zoneVisit_getElem_of_isZoneClustered hC hib
      rcases hpath with hfwd | hbwd
      · rw [satisfiesPathConstraint_iff_add_one, hva, hvb] at hfwd
        have hib' : ia + 1 = ib := by omega
        refine ⟨ia, by omega, decide_eq_true_eq.mpr (Or.inl rfl_a),
          decide_eq_true_eq.mpr (Or.inr ?_)⟩
        simpa [hib'] using rfl_b
      · rw [satisfiesPathConstraint_iff_add_one, hva, hvb] at hbwd
        have hia' : ib + 1 = ia := by omega
        refine ⟨ib, by omega, decide_eq_true_eq.mpr (Or.inr rfl_b),
          decide_eq_true_eq.mpr (Or.inl ?_)⟩
        simpa [hia'] using rfl_a
  split_ifs with hN
  · rw [hc_iff.mpr (hadj_iff.mpr hN)]
  · have hne1 : (((compressedZones zoneOf T).map pZ).destutter (· ≠ ·)).count true ≠ 1 :=
      fun h1 ↦ hN (hadj_iff.mp (hc_iff.mp h1))
    omega

/-- In any zone-clustered tour visiting distinct zones `a` and `b`, `2 ≤ neighborBoundaryCount`. -/
theorem two_le_neighborBoundaryCount {N Z : Type*} [DecidableEq Z] {zoneOf : N → Z} {T : List N}
    (hC : IsZoneClustered zoneOf T) {a b : Z} (hab : a ≠ b) (ha : a ∈ T.map zoneOf)
    (hb : b ∈ T.map zoneOf) : 2 ≤ neighborBoundaryCount zoneOf a b T := by
  rw [neighborBoundaryCount_eq_ite_of_isZoneClustered hC hab ha hb]; split_ifs <;> omega

/-- Exactness of the neighbor boundary count: equals `2` iff `SatisfiesNeighborConstraint`. -/
theorem neighborBoundaryCount_eq_two_iff {N Z : Type*} [DecidableEq Z] {zoneOf : N → Z}
    {T : List N} (hC : IsZoneClustered zoneOf T) {a b : Z} (hab : a ≠ b) (ha : a ∈ T.map zoneOf)
    (hb : b ∈ T.map zoneOf) :
    neighborBoundaryCount zoneOf a b T = 2 ↔ SatisfiesNeighborConstraint zoneOf T a b := by
  rw [neighborBoundaryCount_eq_ite_of_isZoneClustered hC hab ha hb]
  split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
  · exact ⟨by omega, fun hc ↦ False.elim (h hc)⟩

/-- Lower bound `rootedTourCost cost T + 2 * M ≤ neighborTransformedCost` on clustered tours. -/
theorem rootedTourCost_add_two_mul_le_neighborTransformedCost {N Z : Type*} [DecidableEq Z]
    (cost : Option N → Option N → ℝ) {zoneOf : N → Z} {T : List N} (hC : IsZoneClustered zoneOf T)
    {a b : Z} (hab : a ≠ b) (ha : a ∈ T.map zoneOf) (hb : b ∈ T.map zoneOf) {M : ℝ}
    (hM : 0 ≤ M) :
    rootedTourCost cost T + 2 * M ≤
      rootedTourCost (neighborTransformedCost cost zoneOf a b M) T := by
  rw [rootedTourCost_neighborTransformedCost]
  have h2 : (2 : ℝ) ≤ (neighborBoundaryCount zoneOf a b T : ℝ) := by
    exact_mod_cast two_le_neighborBoundaryCount hC hab ha hb
  nlinarith

/-- Exact Big-$M$ characterization of `neighborTransformedCost`: equals `cost + 2 * M` iff
`(a, b)` are neighboring zones. -/
theorem rootedTourCost_neighborTransformedCost_eq_add_two_mul_iff {N Z : Type*} [DecidableEq Z]
    (cost : Option N → Option N → ℝ) {zoneOf : N → Z} {T : List N} (hC : IsZoneClustered zoneOf T)
    {a b : Z} (hab : a ≠ b) (ha : a ∈ T.map zoneOf) (hb : b ∈ T.map zoneOf) {M : ℝ}
    (hM : 0 < M) :
    rootedTourCost (neighborTransformedCost cost zoneOf a b M) T =
        rootedTourCost cost T + 2 * M ↔
      SatisfiesNeighborConstraint zoneOf T a b := by
  rw [rootedTourCost_neighborTransformedCost, ← neighborBoundaryCount_eq_two_iff hC hab ha hb]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]; push_cast; ring⟩
  have h0 := (mul_eq_zero.mp (show M * ((neighborBoundaryCount zoneOf a b T : ℝ) - 2) = 0 by
    linarith)).resolve_left hM.ne'
  exact_mod_cast (show (neighborBoundaryCount zoneOf a b T : ℝ) = 2 by linarith)

/-- Big-$M$ sufficiency for `neighborTransformedCost` on clustered tours: since non-neighboring
clustered tours incur `4` boundary arcs versus `2` for a neighbor-feasible clustered tour `T₀`
(a penalty gap of `2 * M`), `rootedTourCost cost T₀ - L_min < 2 * M` ensures any clustered tour `T`
with `L_min ≤ rootedTourCost cost T` and no larger transformed cost satisfies the neighbor
constraint. -/
theorem satisfiesNeighborConstraint_of_neighborTransformedCost_le {N Z : Type*} [DecidableEq Z]
    {cost : Option N → Option N → ℝ} {zoneOf : N → Z} {a b : Z} (hab : a ≠ b)
    {M L_min : ℝ} {T₀ T : List N} (hC₀ : IsZoneClustered zoneOf T₀)
    (ha₀ : a ∈ T₀.map zoneOf) (hb₀ : b ∈ T₀.map zoneOf)
    (hN₀ : SatisfiesNeighborConstraint zoneOf T₀ a b)
    (hC : IsZoneClustered zoneOf T) (ha : a ∈ T.map zoneOf) (hb : b ∈ T.map zoneOf)
    (hLmin : L_min ≤ rootedTourCost cost T)
    (hM : rootedTourCost cost T₀ - L_min < 2 * M)
    (hle : rootedTourCost (neighborTransformedCost cost zoneOf a b M) T ≤
      rootedTourCost (neighborTransformedCost cost zoneOf a b M) T₀) :
    SatisfiesNeighborConstraint zoneOf T a b := by
  by_contra hnot
  have hc₀ : neighborBoundaryCount zoneOf a b T₀ = 2 :=
    (neighborBoundaryCount_eq_two_iff hC₀ hab ha₀ hb₀).mpr hN₀
  have hc : neighborBoundaryCount zoneOf a b T = 4 := by
    rw [neighborBoundaryCount_eq_ite_of_isZoneClustered hC hab ha hb]
    exact ite_eq_right hnot
  rw [rootedTourCost_neighborTransformedCost, rootedTourCost_neighborTransformedCost, hc, hc₀]
    at hle
  push_cast at hle
  linarith

/-- Number of tour arcs directed from zone `b` to zone `a`. -/
def reverseZoneArcCount {N Z : Type*} [DecidableEq Z] (zoneOf : N → Z) (a b : Z) (T : List N) : ℕ :=
  (rootedTourArcs T).countP
    (fun e ↦ decide (nodeZone zoneOf e.1 = some b ∧ nodeZone zoneOf e.2 = some a))

lemma reverseZoneArcCount_def {N Z : Type*} [DecidableEq Z] (zoneOf : N → Z) (a b : Z)
    (T : List N) :
    reverseZoneArcCount zoneOf a b T =
      (rootedTourArcs T).countP
        (fun e ↦ decide (nodeZone zoneOf e.1 = some b ∧ nodeZone zoneOf e.2 = some a)) := rfl

/-- Total Big-$M$ arc multiplicity for a path constraint `(a, b)`. -/
def pathPenaltyArcCount {N Z : Type*} [DecidableEq Z] (zoneOf : N → Z) (a b : Z) (T : List N) : ℕ :=
  neighborBoundaryCount zoneOf a b T + reverseZoneArcCount zoneOf a b T

lemma pathPenaltyArcCount_def {N Z : Type*} [DecidableEq Z] (zoneOf : N → Z) (a b : Z)
    (T : List N) :
    pathPenaltyArcCount zoneOf a b T =
      neighborBoundaryCount zoneOf a b T + reverseZoneArcCount zoneOf a b T := rfl

/-- Travel-time transformation for a path constraint `(a, b)`. -/
def pathTransformedCost {N Z : Type*} [DecidableEq Z] (cost : Option N → Option N → ℝ)
    (zoneOf : N → Z) (a b : Z) (M : ℝ) (u v : Option N) : ℝ :=
  neighborTransformedCost cost zoneOf a b M u v +
    if nodeZone zoneOf u = some b ∧ nodeZone zoneOf v = some a then M else 0

lemma pathTransformedCost_def {N Z : Type*} [DecidableEq Z] (cost : Option N → Option N → ℝ)
    (zoneOf : N → Z) (a b : Z) (M : ℝ) (u v : Option N) :
    pathTransformedCost cost zoneOf a b M u v =
      neighborTransformedCost cost zoneOf a b M u v +
        if nodeZone zoneOf u = some b ∧ nodeZone zoneOf v = some a then M else 0 := rfl

/-- Exact cost decomposition for `pathTransformedCost`. -/
theorem rootedTourCost_pathTransformedCost {N Z : Type*} [DecidableEq Z]
    (cost : Option N → Option N → ℝ) (zoneOf : N → Z) (a b : Z) (M : ℝ) (T : List N) :
    rootedTourCost (pathTransformedCost cost zoneOf a b M) T =
      rootedTourCost cost T + M * (pathPenaltyArcCount zoneOf a b T : ℝ) := by
  have hfun : pathTransformedCost cost zoneOf a b M = fun u v ↦
      neighborTransformedCost cost zoneOf a b M u v +
        if decide (nodeZone zoneOf u = some b ∧ nodeZone zoneOf v = some a) then M else 0 := by
    ext u v
    by_cases h : nodeZone zoneOf u = some b ∧ nodeZone zoneOf v = some a <;>
      simp [pathTransformedCost_def, h]
  rw [hfun, rootedTourCost_add, rootedTourCost_neighborTransformedCost,
    rootedTourCost_ite_const
      (fun e ↦ decide (nodeZone zoneOf e.1 = some b ∧ nodeZone zoneOf e.2 = some a)),
    ← reverseZoneArcCount_def, pathPenaltyArcCount_def]
  push_cast; ring

private lemma countChain_pair_of_nodup {Z : Type*} [DecidableEq Z] (b a : Z) :
    ∀ {cs : List Z}, cs.Nodup →
      ((countChain (fun x y ↦ decide (x = b ∧ y = a)) cs = 1 ↔
          ∃ (i : ℕ) (hi : i + 1 < cs.length), cs[i] = b ∧ cs[i + 1] = a) ∧
        countChain (fun x y ↦ decide (x = b ∧ y = a)) cs ≤ 1)
  | [], _ => by simp [countChain]
  | [_], _ => by
    simp only [countChain, List.tail_cons, List.zip_nil_right, List.countP_nil,
      Nat.reduceEqDiff, List.length_singleton, false_iff, zero_le, and_true]
    rintro ⟨i, hi, _⟩; omega
  | x :: y :: rest, hnd => by
    obtain ⟨hx_not, htail_nd⟩ := List.nodup_cons.mp hnd
    obtain ⟨ih_iff, ih_le⟩ := countChain_pair_of_nodup b a htail_nd
    rw [countChain_cons_cons]
    by_cases hxy : x = b ∧ y = a
    · obtain ⟨hxb, hya⟩ := hxy
      have hno_tail : ¬ ∃ (i : ℕ) (hi : i + 1 < (y :: rest).length),
          (y :: rest)[i] = b ∧ (y :: rest)[i + 1] = a := by
        rintro ⟨i, hi, h1, _⟩
        have hmem : (y :: rest)[i]'(by omega) ∈ y :: rest := List.getElem_mem (by omega)
        rw [h1, ← hxb] at hmem; exact hx_not hmem
      have htail_zero : countChain (fun u v ↦ decide (u = b ∧ v = a)) (y :: rest) = 0 := by
        have hne1 : countChain (fun u v ↦ decide (u = b ∧ v = a)) (y :: rest) ≠ 1 :=
          fun h1 ↦ hno_tail (ih_iff.mp h1)
        omega
      rw [htail_zero]
      simp only [hxb, hya, and_self, decide_true, ↓reduceIte, Nat.add_zero, true_iff, le_refl,
        and_true]
      exact ⟨0, by simp, rfl, rfl⟩
    · simp only [hxy, decide_false, Bool.false_eq_true, ↓reduceIte, zero_add]
      refine ⟨ih_iff.trans ?_, ih_le⟩
      refine ⟨fun ⟨i, hi, h1, h2⟩ ↦ ⟨i + 1, by simp at hi ⊢; omega, h1, h2⟩,
        fun ⟨i, hi, h1, h2⟩ ↦ ?_⟩
      cases i with
      | zero => exact False.elim (hxy ⟨h1, h2⟩)
      | succ i' => exact ⟨i', by simp at hi ⊢; omega, h1, h2⟩

/-- Exact `Z_b → Z_a` arc count on clustered tours: `1` if `b` precedes `a`, else `0`. -/
theorem reverseZoneArcCount_eq_ite_of_isZoneClustered {N Z : Type*} [DecidableEq Z]
    {zoneOf : N → Z} {T : List N} (hC : IsZoneClustered zoneOf T) {a b : Z} (hab : a ≠ b)
    (ha : a ∈ T.map zoneOf) (hb : b ∈ T.map zoneOf) :
    reverseZoneArcCount zoneOf a b T =
      if SatisfiesPathConstraint zoneOf T b a then 1 else 0 := by
  have hT : T ≠ [] := fun hnil ↦ by simp [hnil] at ha
  rw [reverseZoneArcCount_def, rootedTourArcs_def,
    countChain_map_pair (nodeZone zoneOf) (fun x y ↦ decide (x = some b ∧ y = some a))]
  have hmap : (Optimization.tourNodes T).map (nodeZone zoneOf) =
      none :: (T.map zoneOf).map some ++ [none] := by
    simp [Optimization.tourNodes_def, nodeZone_def, List.map_map]
  have hdiag : ∀ oz : Option Z, decide (oz = some b ∧ oz = some a) = false := by
    rintro (_ | z)
    · rfl
    · simp only [Option.some.injEq, decide_eq_false_iff_not, not_and]; rintro rfl rfl; exact hab rfl
  rw [hmap, countChain_eq_destutter_ne _ hdiag,
    destutter_ne_none_cons_map_some_append_none (by simp [hT]), ← compressedZones_def]
  have hcs_ne : compressedZones zoneOf T ≠ [] := by simp [hT]
  have hstrip :
      countChain (fun x y ↦ decide (x = some b ∧ y = some a))
          (none :: (compressedZones zoneOf T).map some ++ [none]) =
        countChain (fun x y ↦ decide (x = b ∧ y = a)) (compressedZones zoneOf T) := by
    cases hcs : compressedZones zoneOf T with
    | nil => exact False.elim (hcs_ne hcs)
    | cons z zs =>
      change countChain (fun x y ↦ decide (x = some b ∧ y = some a))
          (none :: some z :: (zs.map some ++ [none])) =
        countChain (fun x y ↦ decide (x = b ∧ y = a)) (z :: zs)
      rw [countChain_cons_cons]
      simp only [reduceCtorEq, false_and, decide_false, Bool.false_eq_true, ↓reduceIte, zero_add]
      clear hcs_ne hcs
      induction zs generalizing z with
      | nil =>
        rw [List.map_nil, List.nil_append, countChain_cons_cons]
        have hsn : decide (some z = some b ∧ (none : Option Z) = some a) = false := by simp
        have hs0 : countChain (fun x y ↦ decide (x = some b ∧ y = some a)) [none] = 0 := rfl
        have hz0 : countChain (fun x y ↦ decide (x = b ∧ y = a)) [z] = 0 := rfl
        rw [hsn, hs0, hz0]; simp
      | cons w ws ih =>
        change countChain (fun x y ↦ decide (x = some b ∧ y = some a))
            (some z :: some w :: (ws.map some ++ [none])) =
          countChain (fun x y ↦ decide (x = b ∧ y = a)) (z :: w :: ws)
        rw [countChain_cons_cons, countChain_cons_cons, ih w]
        simp only [Option.some.injEq]
  rw [hstrip]
  have hcs_nd := (isZoneClustered_iff_nodup_compressedZones zoneOf T).mp hC
  obtain ⟨hc_iff, hc_le⟩ := countChain_pair_of_nodup b a hcs_nd
  have hiff :
      (∃ (i : ℕ) (hi : i + 1 < (compressedZones zoneOf T).length),
        (compressedZones zoneOf T)[i] = b ∧ (compressedZones zoneOf T)[i + 1] = a) ↔
        SatisfiesPathConstraint zoneOf T b a := by
    refine ⟨fun ⟨i, hi, hb_eq, ha_eq⟩ ↦ ?_, fun hba ↦ ?_⟩
    · have hvi := zoneVisit_getElem_of_isZoneClustered hC (i := i) (by omega)
      have hvi1 := zoneVisit_getElem_of_isZoneClustered hC (i := i + 1) hi
      rw [satisfiesPathConstraint_iff_add_one, ← hb_eq, ← ha_eq, hvi, hvi1]
    · obtain ⟨ib, hib, rfl_b⟩ := List.getElem_of_mem (mem_compressedZones_iff.mpr hb)
      obtain ⟨ia, hia, rfl_a⟩ := List.getElem_of_mem (mem_compressedZones_iff.mpr ha)
      have hvb := zoneVisit_getElem_of_isZoneClustered hC hib
      have hva := zoneVisit_getElem_of_isZoneClustered hC hia
      rw [satisfiesPathConstraint_iff_add_one, ← rfl_b, ← rfl_a, hvb, hva] at hba
      have hia' : ib + 1 = ia := by omega
      exact ⟨ib, by omega, rfl_b, by simpa [hia'] using rfl_a⟩
  split_ifs with hP
  · exact hc_iff.mpr (hiff.mpr hP)
  · have hne1 : countChain (fun x y ↦ decide (x = b ∧ y = a)) (compressedZones zoneOf T) ≠ 1 :=
      fun h1 ↦ hP (hiff.mp (hc_iff.mp h1))
    omega

/-- Exact three-regime formula (`2`, `3`, or `4`) for `pathPenaltyArcCount` on clustered tours. -/
theorem pathPenaltyArcCount_eq_of_isZoneClustered {N Z : Type*} [DecidableEq Z]
    {zoneOf : N → Z} {T : List N} (hC : IsZoneClustered zoneOf T) {a b : Z} (hab : a ≠ b)
    (ha : a ∈ T.map zoneOf) (hb : b ∈ T.map zoneOf) :
    pathPenaltyArcCount zoneOf a b T =
      if SatisfiesPathConstraint zoneOf T a b then 2
      else if SatisfiesPathConstraint zoneOf T b a then 3 else 4 := by
  rw [pathPenaltyArcCount_def, neighborBoundaryCount_eq_ite_of_isZoneClustered hC hab ha hb,
    reverseZoneArcCount_eq_ite_of_isZoneClustered hC hab ha hb]
  by_cases hpab : SatisfiesPathConstraint zoneOf T a b
  · have hnot_ba : ¬ SatisfiesPathConstraint zoneOf T b a := by
      rw [satisfiesPathConstraint_iff_add_one] at hpab ⊢; omega
    rw [ite_eq_left hpab.satisfiesNeighborConstraint, ite_eq_right hnot_ba, ite_eq_left hpab]
  · by_cases hpba : SatisfiesPathConstraint zoneOf T b a
    · have hN := (satisfiesNeighborConstraint_comm zoneOf T b a).mp hpba.satisfiesNeighborConstraint
      rw [ite_eq_left hN, ite_eq_left hpba, ite_eq_right hpab, ite_eq_left hpba]
    · have hnotN : ¬ SatisfiesNeighborConstraint zoneOf T a b := by
        rw [satisfiesNeighborConstraint_iff_or_path]; tauto
      rw [ite_eq_right hnotN, ite_eq_right hpba, ite_eq_right hpab, ite_eq_right hpba]

/-- Lower bound `2 ≤ pathPenaltyArcCount zoneOf a b T` on clustered tours visiting `a ≠ b`. -/
theorem two_le_pathPenaltyArcCount {N Z : Type*} [DecidableEq Z] {zoneOf : N → Z} {T : List N}
    (hC : IsZoneClustered zoneOf T) {a b : Z} (hab : a ≠ b) (ha : a ∈ T.map zoneOf)
    (hb : b ∈ T.map zoneOf) : 2 ≤ pathPenaltyArcCount zoneOf a b T := by
  rw [pathPenaltyArcCount_eq_of_isZoneClustered hC hab ha hb]; split_ifs <;> omega

/-- Exactness of `pathPenaltyArcCount`: equals `2` iff `SatisfiesPathConstraint` holds. -/
theorem pathPenaltyArcCount_eq_two_iff {N Z : Type*} [DecidableEq Z] {zoneOf : N → Z}
    {T : List N} (hC : IsZoneClustered zoneOf T) {a b : Z} (hab : a ≠ b) (ha : a ∈ T.map zoneOf)
    (hb : b ∈ T.map zoneOf) :
    pathPenaltyArcCount zoneOf a b T = 2 ↔ SatisfiesPathConstraint zoneOf T a b := by
  rw [pathPenaltyArcCount_eq_of_isZoneClustered hC hab ha hb]
  split_ifs with hpab
  · exact ⟨fun _ ↦ hpab, fun _ ↦ rfl⟩
  · exact ⟨by omega, fun h ↦ False.elim (hpab h)⟩
  · exact ⟨by omega, fun h ↦ False.elim (hpab h)⟩

/-- For `0 ≤ M`, `pathTransformedCost` adds at least `2 * M` on clustered tours visiting `a, b`. -/
theorem rootedTourCost_add_two_mul_le_pathTransformedCost {N Z : Type*} [DecidableEq Z]
    (cost : Option N → Option N → ℝ) {zoneOf : N → Z} {T : List N} (hC : IsZoneClustered zoneOf T)
    {a b : Z} (hab : a ≠ b) (ha : a ∈ T.map zoneOf) (hb : b ∈ T.map zoneOf) {M : ℝ}
    (hM : 0 ≤ M) :
    rootedTourCost cost T + 2 * M ≤ rootedTourCost (pathTransformedCost cost zoneOf a b M) T := by
  rw [rootedTourCost_pathTransformedCost]
  have h2 : (2 : ℝ) ≤ (pathPenaltyArcCount zoneOf a b T : ℝ) := by
    exact_mod_cast two_le_pathPenaltyArcCount hC hab ha hb
  nlinarith

/-- Exact Big-$M$ characterization of `pathTransformedCost`: equals `cost + 2 * M` iff `a → b`. -/
theorem rootedTourCost_pathTransformedCost_eq_add_two_mul_iff {N Z : Type*} [DecidableEq Z]
    (cost : Option N → Option N → ℝ) {zoneOf : N → Z} {T : List N} (hC : IsZoneClustered zoneOf T)
    {a b : Z} (hab : a ≠ b) (ha : a ∈ T.map zoneOf) (hb : b ∈ T.map zoneOf) {M : ℝ}
    (hM : 0 < M) :
    rootedTourCost (pathTransformedCost cost zoneOf a b M) T = rootedTourCost cost T + 2 * M ↔
      SatisfiesPathConstraint zoneOf T a b := by
  rw [rootedTourCost_pathTransformedCost, ← pathPenaltyArcCount_eq_two_iff hC hab ha hb]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]; push_cast; ring⟩
  have h0 := (mul_eq_zero.mp (show M * ((pathPenaltyArcCount zoneOf a b T : ℝ) - 2) = 0 by
    linarith)).resolve_left hM.ne'
  exact_mod_cast (show (pathPenaltyArcCount zoneOf a b T : ℝ) = 2 by linarith)

/-- Big-$M$ sufficiency for `pathTransformedCost` on clustered tours. -/
theorem satisfiesPathConstraint_of_pathTransformedCost_le {N Z : Type*} [DecidableEq Z]
    {stops : Finset N} {cost : Option N → Option N → ℝ} {zoneOf : N → Z} {a b : Z} (hab : a ≠ b)
    {M L_min : ℝ} {T₀ T : List N} (hT₀ : IsRouteTour stops T₀) (hC₀ : IsZoneClustered zoneOf T₀)
    (ha₀ : a ∈ T₀.map zoneOf) (hb₀ : b ∈ T₀.map zoneOf)
    (hP₀ : SatisfiesPathConstraint zoneOf T₀ a b)
    (hLmin : ∀ T', IsRouteTour stops T' → IsZoneClustered zoneOf T' →
      L_min ≤ rootedTourCost cost T')
    (hM : rootedTourCost cost T₀ - L_min < M)
    (hT : IsRouteTour stops T) (hC : IsZoneClustered zoneOf T)
    (hle : rootedTourCost (pathTransformedCost cost zoneOf a b M) T ≤
      rootedTourCost (pathTransformedCost cost zoneOf a b M) T₀) :
    SatisfiesPathConstraint zoneOf T a b := by
  have hmem_z : ∀ z : Z, z ∈ T.map zoneOf ↔ z ∈ T₀.map zoneOf := fun z ↦ by simp [hT.2, hT₀.2]
  have ha : a ∈ T.map zoneOf := (hmem_z a).mpr ha₀
  have hb : b ∈ T.map zoneOf := (hmem_z b).mpr hb₀
  by_contra hnot
  have hc₀ := (pathPenaltyArcCount_eq_two_iff hC₀ hab ha₀ hb₀).mpr hP₀
  have hgt2 : 3 ≤ pathPenaltyArcCount zoneOf a b T := by
    have hge2 := two_le_pathPenaltyArcCount hC hab ha hb
    have hne2 : pathPenaltyArcCount zoneOf a b T ≠ 2 :=
      fun heq ↦ hnot ((pathPenaltyArcCount_eq_two_iff hC hab ha hb).mp heq)
    omega
  have hM_pos : 0 < M := by linarith [hLmin T₀ hT₀ hC₀]
  have h3_real : (3 : ℝ) ≤ (pathPenaltyArcCount zoneOf a b T : ℝ) := by exact_mod_cast hgt2
  rw [rootedTourCost_pathTransformedCost, rootedTourCost_pathTransformedCost, hc₀] at hle
  push_cast at hle; nlinarith [hLmin T hT hC]

/-! ### Concrete Multi-Zone Benchmark Non-Vacuity Witnesses -/

/-- Zone assignment for a 6-stop, 3-zone delivery route (`0, 1 ↦ 0`, `2, 3 ↦ 1`, `4, 5 ↦ 2`). -/
def benchmarkZoneOf (i : Fin 6) : Fin 3 := ⟨i.1 / 2, by omega⟩

/-- Asymmetric positive arc travel times (in seconds) on `Option (Fin 6)`. -/
def benchmarkCost (u v : Option (Fin 6)) : ℝ := if u = v then 0 else 10

/-- Stop service durations (30 seconds per customer delivery stop, 0 at the depot). -/
def benchmarkService : Option (Fin 6) → ℝ | none => 0 | some _ => 30

/-- Delivery time windows on stops `0` (`[20, 50]`), `2` (`[90, 150]`), and `5` (`[200, 260]`). -/
def benchmarkWindow : Option (Fin 6) → Option TimeWindow
  | none => none
  | some i =>
      if i = 0 then some ⟨20, 50, by norm_num⟩
      else if i = 2 then some ⟨90, 150, by norm_num⟩
      else if i = 5 then some ⟨200, 260, by norm_num⟩
      else none

/-- Clustered driver-ordered tour `[0, 1, 2, 3, 4, 5]`. -/
def benchmarkClusteredTour : List (Fin 6) := [0, 1, 2, 3, 4, 5]

/-- Split-zone tour `[0, 2, 1, 3, 4, 5]` interleaving zones `0` and `1`. -/
def benchmarkSplitTour : List (Fin 6) := [0, 2, 1, 3, 4, 5]

/-- Reversed-zone clustered tour `[4, 5, 2, 3, 0, 1]` satisfying neighbor constraints `(0, 1)` and
`(1, 2)` while violating the orientation path constraint `(0, 1)` and time windows. -/
def benchmarkReversedTour : List (Fin 6) := [4, 5, 2, 3, 0, 1]

/-- Joint non-vacuity verification on the 6-stop, 3-zone routing benchmark. -/
theorem multiZoneBenchmark_nonvacuity :
    IsValidCustomerTour benchmarkClusteredTour ∧
    IsZoneClustered benchmarkZoneOf benchmarkClusteredTour ∧
    activeClusterCount benchmarkZoneOf benchmarkClusteredTour = 4 ∧
    tourCrossings benchmarkZoneOf benchmarkClusteredTour = 4 ∧
    clusterPenalty 1000 benchmarkZoneOf benchmarkClusteredTour = 0 ∧
    compressedZones benchmarkZoneOf benchmarkClusteredTour = [0, 1, 2] ∧
    timeWindowPenalty benchmarkCost benchmarkService benchmarkWindow 0 benchmarkClusteredTour = 0 ∧
    (∃ r ∈ customerSchedule benchmarkCost benchmarkService benchmarkWindow 0
        benchmarkClusteredTour, r.wait = 10) ∧
    zoneOrderPenalty 1 1000 [(1, 2)] [(0, 1)] benchmarkZoneOf benchmarkClusteredTour = 0 ∧
    neighborBoundaryCount benchmarkZoneOf 0 1 benchmarkClusteredTour = 2 ∧
    neighborBoundaryCount benchmarkZoneOf 0 2 benchmarkClusteredTour = 4 ∧
    pathPenaltyArcCount benchmarkZoneOf 0 1 benchmarkClusteredTour = 2 ∧
    pathPenaltyArcCount benchmarkZoneOf 1 0 benchmarkClusteredTour = 3 ∧
    (IsValidCustomerTour benchmarkSplitTour ∧
      ¬ IsZoneClustered benchmarkZoneOf benchmarkSplitTour ∧
      tourCrossings benchmarkZoneOf benchmarkSplitTour = 6 ∧
      clusterPenalty 1000 benchmarkZoneOf benchmarkSplitTour = 2000) ∧
    (IsValidCustomerTour benchmarkReversedTour ∧
      IsZoneClustered benchmarkZoneOf benchmarkReversedTour ∧
      SatisfiesNeighborConstraint benchmarkZoneOf benchmarkReversedTour 0 1 ∧
      SatisfiesNeighborConstraint benchmarkZoneOf benchmarkReversedTour 1 2 ∧
      ¬ SatisfiesPathConstraint benchmarkZoneOf benchmarkReversedTour 0 1 ∧
      pathPenaltyArcCount benchmarkZoneOf 0 1 benchmarkReversedTour = 3 ∧
      0 < timeWindowPenalty benchmarkCost benchmarkService benchmarkWindow 0
        benchmarkReversedTour) ∧
    (∀ T : List (Fin 6),
      IsValidCustomerTour T → IsZoneClustered benchmarkZoneOf T →
      SatisfiesPathConstraint benchmarkZoneOf T 0 1 →
      SatisfiesNeighborConstraint benchmarkZoneOf T 1 2 →
      compressedZones benchmarkZoneOf T = [0, 1, 2]) := by
  have hgood_valid : IsValidCustomerTour benchmarkClusteredTour :=
    ⟨by decide, fun v ↦ by fin_cases v <;> decide⟩
  have hsplit_valid : IsValidCustomerTour benchmarkSplitTour :=
    ⟨by decide, fun v ↦ by fin_cases v <;> decide⟩
  have hrev_valid : IsValidCustomerTour benchmarkReversedTour :=
    ⟨by decide, fun v ↦ by fin_cases v <;> decide⟩
  have htw_good :
      timeWindowPenalty benchmarkCost benchmarkService benchmarkWindow 0
        benchmarkClusteredTour = 0 := by
    have h1 : ∀ u (arr : ℝ), (stepScheduleRecord benchmarkService benchmarkWindow u arr).lateness =
        stopLateSeconds benchmarkWindow u arr := fun _ _ ↦ rfl
    have h2 : ∀ u (arr : ℝ), (stepScheduleRecord benchmarkService benchmarkWindow u arr).departure =
        stopDepartureTime benchmarkService benchmarkWindow u arr := fun _ _ ↦ rfl
    rw [timeWindowPenalty_def, tourSchedule_def, Optimization.tourNodes_def]
    simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.tail_cons,
      benchmarkClusteredTour, propagateSchedule_cons, propagateSchedule_nil, h1, h2,
      List.sum_cons, List.sum_nil]
    norm_num [stopDepartureTime_def, stopStartTime_def, stopLateSeconds_def,
      benchmarkCost, benchmarkService, benchmarkWindow]
  have hwait_good :
      ∃ r ∈ customerSchedule benchmarkCost benchmarkService benchmarkWindow 0
        benchmarkClusteredTour, r.wait = 10 := by
    have hw : ∀ u (arr : ℝ), (stepScheduleRecord benchmarkService benchmarkWindow u arr).wait =
        stopWaitTime benchmarkWindow u arr := fun _ _ ↦ rfl
    refine ⟨stepScheduleRecord benchmarkService benchmarkWindow (some 0)
        (0 + benchmarkCost none (some 0)), ?_, ?_⟩
    · rw [customerSchedule_def]
      simp only [benchmarkClusteredTour, List.map_cons, propagateSchedule_cons]
      exact List.mem_cons_self ..
    · simp only [hw, stopWaitTime_def]
      norm_num [benchmarkCost, benchmarkWindow]
  have htw_rev :
      0 < timeWindowPenalty benchmarkCost benchmarkService benchmarkWindow 0
        benchmarkReversedTour := by
    have h1 : ∀ u (arr : ℝ), (stepScheduleRecord benchmarkService benchmarkWindow u arr).lateness =
        stopLateSeconds benchmarkWindow u arr := fun _ _ ↦ rfl
    have h2 : ∀ u (arr : ℝ), (stepScheduleRecord benchmarkService benchmarkWindow u arr).departure =
        stopDepartureTime benchmarkService benchmarkWindow u arr := fun _ _ ↦ rfl
    rw [timeWindowPenalty_def, tourSchedule_def, Optimization.tourNodes_def]
    simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.tail_cons,
      benchmarkReversedTour, propagateSchedule_cons, propagateSchedule_nil, h1, h2,
      List.sum_cons, List.sum_nil]
    norm_num [stopDepartureTime_def, stopStartTime_def, stopLateSeconds_def,
      benchmarkCost, benchmarkService, benchmarkWindow]
  have hunique :
      ∀ T : List (Fin 6),
        IsValidCustomerTour T → IsZoneClustered benchmarkZoneOf T →
        SatisfiesPathConstraint benchmarkZoneOf T 0 1 →
        SatisfiesNeighborConstraint benchmarkZoneOf T 1 2 →
        compressedZones benchmarkZoneOf T = [0, 1, 2] := by
    intro T hT hC hP hN
    have hVisited : ∀ z : Fin 3, z ∈ T.map benchmarkZoneOf ↔ z ∈ ([0, 1, 2] : List (Fin 3)) := by
      intro z; fin_cases z
      · exact ⟨fun _ ↦ by decide, fun _ ↦ List.mem_map.mpr ⟨0, hT.2 0, rfl⟩⟩
      · exact ⟨fun _ ↦ by decide, fun _ ↦ List.mem_map.mpr ⟨2, hT.2 2, rfl⟩⟩
      · exact ⟨fun _ ↦ by decide, fun _ ↦ List.mem_map.mpr ⟨4, hT.2 4, rfl⟩⟩
    refine (compressedZones_eq_iff_path_and_neighbors hC (by decide) hVisited).mpr
      ⟨fun _ ↦ hP, fun i _ hi2 ↦ ?_⟩
    have hi_eq : i = 1 := by simp only [List.length_cons, List.length_nil] at hi2; omega
    subst hi_eq; exact hN
  refine ⟨hgood_valid, by decide, by decide, by decide, ?_, by decide, htw_good, hwait_good, ?_,
    by decide, by decide, by decide, by decide,
    ⟨hsplit_valid, by decide, by decide, ?_⟩,
    ⟨hrev_valid, by decide, by decide, by decide, by decide, by decide, htw_rev⟩,
    hunique⟩
  · exact (clusterPenalty_eq_zero_iff (by norm_num) benchmarkZoneOf benchmarkClusteredTour).mpr
      (by decide)
  · refine (zoneOrderPenalty_eq_zero_iff (by norm_num) (by norm_num) [(1, 2)] [(0, 1)]
      benchmarkZoneOf benchmarkClusteredTour).mpr ⟨?_, ?_⟩
    · simp only [List.mem_singleton, forall_eq]; decide
    · simp only [List.mem_singleton, forall_eq]; decide
  · have hc6 : tourCrossings benchmarkZoneOf benchmarkSplitTour = 6 := by decide
    have ha4 : activeClusterCount benchmarkZoneOf benchmarkSplitTour = 4 := by decide
    norm_num [clusterPenalty_def, hc6, ha4]

end Papers.arxiv_2112_15192

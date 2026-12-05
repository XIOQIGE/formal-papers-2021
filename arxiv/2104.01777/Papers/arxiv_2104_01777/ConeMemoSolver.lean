module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thong Le, Dan Gusfield, "Matrix Chain
   Multiplication and Polygon Triangulation Revisited and Generalized", arXiv:2104.01777,
   https://arxiv.org/abs/2104.01777. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_01777.BSTRecurrence

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Memoized Depth-First Cone Solver (Section 3)

Formalization of the complete $O(n^2)$-time depth-first memoized branching search-tree algorithm
(`main.tex:505-615`) in `Cslib.Algorithms.Lean.TimeM ℕ` for any monotone triangle-weight function
`f` and distinct vertex weights `w`.

## Main definitions

- `ConeKey n`: triple `(u, v, k) : Fin n × Fin n × Option (Fin n)` indexing the $n \times n \times
  (n + 1)$ memoization array `D` (`main.tex:542-548`), where `none` denotes `k = 0` (degenerate
  cone) and `some z` denotes `k > 0` (apex cone).
- `subpolyOfKey`, `IsValidKey`, `IsConeKey`: sub-polygon and validity invariants for `ConeKey`.
- `solveKey`: depth-first memoized cone solver using `S` for $O(1)$ Step 3 branching and `D` for
  $O(1)$ Step 1/2 lookup and storage.
- `memoizedBSTSolve`: end-to-end $O(n^2)$-time solver combining `findBridgesAndTables` with the
  root expansion and `solveKey`.

## Main results

- `memoizedBSTSolve_ret_eq_optWeight`: exact optimality `(memoizedBSTSolve f w hn).ret =
  optWeight f w hn` for any monotonic `f` on `Set.range w` and injective `w`.
- `memoizedBSTSolve_time_le`: explicit quadratic step bound
  `(memoizedBSTSolve f w hn).time ≤ 14 * n ^ 2 + 4 * n + 10` (and `≤ 16 * n ^ 2` for `n ≥ 4`).
- `memoizedBSTSolve_time_isBigO`: asymptotic `O(n^2)` time complexity (`Asymptotics.IsBigO`).
-/

public section

namespace Papers.arxiv_2104_01777

open Cslib.Algorithms.Lean

/-! ### Section 1: Cone Keys, Validity, and Potential Measure -/

/-- Descriptor `(u, v, k)` indexing the $n \times n \times (n + 1)$ memoization array `D`
(`main.tex:542-548`): `none` encodes `k = 0` (degenerate cone), `some z` encodes `k > 0`. -/
abbrev ConeKey (n : ℕ) := Fin n × Fin n × Option (Fin n)

/-- Memoization array `D : ConeKey n → Option ℝ` (`none` = unsolved sentinel). -/
abbrev MemoTable (n : ℕ) := ConeKey n → Option ℝ

/-- The vertex subset of `P(n, w)` represented by a cone descriptor `(u, v, k)`. -/
def subpolyOfKey {n : ℕ} : ConeKey n → Finset (Fin n)
  | (u, v, none) => cwArc u v
  | (u, v, some z) => insert z (cwArc u v)

/-- Validity of a cone/triangle descriptor `(u, v, k)` with respect to `w`. -/
def IsValidKey {n : ℕ} (w : Fin n → ℝ) : ConeKey n → Prop
  | (u, v, none) => IsBridge w u v
  | (u, v, some z) => u ≠ v ∧ InStrictArc v u z ∧ w z < w u ∧ w z < w v ∧
      ∀ x : Fin n, InStrictArc u v x → w u < w x ∧ w v < w x


@[simp] theorem subpolyOfKey_none {n : ℕ} (u v : Fin n) :
    subpolyOfKey (u, v, none) = cwArc u v := by unfold subpolyOfKey; rfl

@[simp] theorem subpolyOfKey_some {n : ℕ} (u v z : Fin n) :
    subpolyOfKey (u, v, some z) = insert z (cwArc u v) := by unfold subpolyOfKey; rfl

theorem isValidKey_none_iff {n : ℕ} {w : Fin n → ℝ} {u v : Fin n} :
    IsValidKey w (u, v, none) ↔ IsBridge w u v := Iff.rfl

theorem isValidKey_some_iff {n : ℕ} {w : Fin n → ℝ} {u v z : Fin n} :
    IsValidKey w (u, v, some z) ↔
      u ≠ v ∧ InStrictArc v u z ∧ w z < w u ∧ w z < w v ∧
      ∀ x : Fin n, InStrictArc u v x → w u < w x ∧ w v < w x := Iff.rfl

/-- A valid key whose sub-polygon has at least 4 vertices (i.e., a non-triangle cone). -/
def IsConeKey {n : ℕ} (w : Fin n → ℝ) (k : ConeKey n) : Prop :=
  IsValidKey w k ∧ 4 ≤ (subpolyOfKey k).card

/-- Strictly decreasing termination measure for depth-first cone expansion. -/
def keyMeasure {n : ℕ} : ConeKey n → ℕ
  | (u, v, none) => 2 * cwDist u v
  | (u, v, some _) => 2 * cwDist u v + 1

theorem keyMeasure_lt {n : ℕ} (k : ConeKey n) : keyMeasure k < 2 * n := by
  rcases k with ⟨u, v, _ | z⟩ <;> simp only [keyMeasure] <;> have := cwDist_lt u v <;> omega

theorem isValidKey_card_ge3 {n : ℕ} {w : Fin n → ℝ} {k : ConeKey n} (hk : IsValidKey w k) :
    3 ≤ (subpolyOfKey k).card := by
  rcases k with ⟨u, v, _ | z⟩
  · simp only [subpolyOfKey, card_cwArc]
    have := (isBridge_iff.mp hk).1; omega
  · rcases hk with ⟨huv, hz_arc, _, _, _⟩
    have hz_not : z ∉ cwArc u v := not_mem_cwArc_of_inStrictArc huv hz_arc
    have hpos : 0 < cwDist u v := Nat.pos_of_ne_zero fun h ↦ huv (cwDist_eq_zero_iff.mp h)
    simp only [subpolyOfKey, Finset.card_insert_of_notMem hz_not, card_cwArc]; omega

/-- Convert an `IsConeKey` to a genuine `Cone w` with identical sub-polygon. -/
private def coneOfConeKey {n : ℕ} {w : Fin n → ℝ} {k : ConeKey n} (hk : IsConeKey w k) :
    Cone w :=
  match k, hk with
  | (u, v, none), ⟨hbr, _⟩ => ⟨u, v, none, hbr, fun _ h ↦ by simp at h⟩
  | (u, v, some z), ⟨⟨huv, hz_arc, hzu, hzv, hmin⟩, h4⟩ =>
    have hd2 : 2 ≤ cwDist u v := by
      have hz_not : z ∉ cwArc u v := not_mem_cwArc_of_inStrictArc huv hz_arc
      have hcard : (insert z (cwArc u v)).card = cwDist u v + 2 := by
        rw [Finset.card_insert_of_notMem hz_not, card_cwArc]
      simp only [subpolyOfKey] at h4; omega
    ⟨u, v, some z, isBridge_iff.mpr ⟨hd2, hmin⟩, fun z' h ↦ by cases h; exact ⟨hz_arc, hzu, hzv⟩⟩

private theorem coneOfConeKey_subpolygon {n : ℕ} {w : Fin n → ℝ} {k : ConeKey n}
    (hk : IsConeKey w k) : (coneOfConeKey hk).subpolygon = subpolyOfKey k := by
  rcases k with ⟨u, v, _ | z⟩
  · exact Cone.subpolygon_none _ rfl
  · exact Cone.subpolygon_some _ rfl

/-- Number of valid cone keys not yet stored in `D` (potential function `Φ(D)`). -/
noncomputable def unsolvedCount {n : ℕ} (w : Fin n → ℝ) (D : MemoTable n) : ℕ :=
  let _ := Classical.decPred (fun k : ConeKey n ↦ IsConeKey w k ∧ D k = none)
  (Finset.univ.filter fun k : ConeKey n ↦ IsConeKey w k ∧ D k = none).card

theorem unsolvedCount_empty_le {n : ℕ} (hn : 3 ≤ n) {w : Fin n → ℝ}
    (hw : Function.Injective w) :
    unsolvedCount w (fun _ ↦ none) ≤ (n - 2) ^ 2 := by
  classical
  let F := Finset.univ.filter fun k : ConeKey n ↦
    IsConeKey w k ∧ (fun _ : ConeKey n ↦ (none : Option ℝ)) k = none
  have hcard_eq : unsolvedCount w (fun _ ↦ none) = F.card := by
    unfold unsolvedCount; dsimp only; congr 1; ext k; simp [F]
  rw [hcard_eq]
  have hle : F.card ≤ Fintype.card (Cone w) := by
    let g : {k : ConeKey n // k ∈ F} → Cone w := fun x ↦
      coneOfConeKey ((Finset.mem_filter.mp x.2).2.1)
    have hginj : Function.Injective g := by
      intro x y hxy
      rcases x with ⟨⟨u₁, v₁, a₁⟩, hx⟩
      rcases y with ⟨⟨u₂, v₂, a₂⟩, hy⟩
      have hu : u₁ = u₂ := by
        have := congrArg Cone.u hxy
        cases a₁ <;> cases a₂ <;> exact this
      have hv : v₁ = v₂ := by
        have := congrArg Cone.v hxy
        cases a₁ <;> cases a₂ <;> exact this
      have ha : a₁ = a₂ := by
        have := congrArg Cone.apex hxy
        cases a₁ <;> cases a₂ <;> exact this
      exact Subtype.ext (by simp [hu, hv, ha])
    have := Fintype.card_le_of_injective g hginj
    simpa [Fintype.card_coe] using this
  exact le_trans hle (card_cones_le hn hw)

private theorem unsolvedCount_update_lt {n : ℕ} {w : Fin n → ℝ} {D : MemoTable n}
    {k : ConeKey n} (hk : IsConeKey w k) (hnone : D k = none) (val : ℝ) :
    unsolvedCount w (fun x ↦ if x = k then some val else D x) + 1 = unsolvedCount w D := by
  classical
  let D' : MemoTable n := fun x ↦ if x = k then some val else D x
  let A := Finset.univ.filter fun x : ConeKey n ↦ IsConeKey w x ∧ D x = none
  let B := Finset.univ.filter fun x : ConeKey n ↦ IsConeKey w x ∧ D' x = none
  have hA : unsolvedCount w D = A.card := by
    unfold unsolvedCount; dsimp only; congr 1; ext x; simp [A]
  have hB : unsolvedCount w D' = B.card := by
    unfold unsolvedCount; dsimp only; congr 1; ext x; simp [B]
  have hBeq : B = A.erase k := by
    ext x; simp only [A, B, D', Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hxk : x = k
    · subst hxk; simp
    · simp [hxk]
  have hkA : k ∈ A := by simp [A, hk, hnone]
  rw [hA, hB, hBeq]
  exact Finset.card_erase_add_one hkA

/-- Soundness invariant of the memoization table `D`: every stored entry equals the true optimal
weight of its sub-polygon. -/
def TableSound {n : ℕ} (f : TriangleWeightFn) (w : Fin n → ℝ) (D : MemoTable n) : Prop :=
  ∀ k : ConeKey n, ∀ val : ℝ, D k = some val →
    ∃ h : 3 ≤ (subpolyOfKey k).card, val = subOptWeight f w (subpolyOfKey k) h

theorem tableSound_empty {n : ℕ} (f : TriangleWeightFn) (w : Fin n → ℝ) :
    TableSound f w (fun _ ↦ none) := fun _ _ h ↦ by simp at h

/-! ### Section 2: Geometric & Recurrence Helpers -/

theorem cwArc_of_cwNext_left {n : ℕ} {z u v : Fin n}
    (hzu : cwDist z u = 1) (huv : u ≠ v) (hzv : z ≠ v) :
    cwArc z v = insert z (cwArc u v) ∧ InStrictArc v u z := by
  have hzu_ne : z ≠ u := fun h ↦ by rw [h, cwDist_self] at hzu; omega
  have hzv_pos : 0 < cwDist z v := Nat.pos_of_ne_zero fun h ↦ hzv (cwDist_eq_zero_iff.mp h)
  have hzv_ne1 : cwDist z v ≠ 1 := fun h ↦
    huv (by rw [← cwShift_cwDist z u, hzu, ← h, cwShift_cwDist])
  have hu_in : InStrictArc z v u := inStrictArc_iff.mpr ⟨by omega, by omega⟩
  have hsum := cwDist_add_of_inStrictArc hu_in
  have hzu_n := cwDist_add_symm hzu_ne
  have huv_n := cwDist_add_symm huv
  have hzv_n := cwDist_add_symm hzv
  have hvz_pos : 0 < cwDist v z := Nat.pos_of_ne_zero fun h ↦ hzv.symm (cwDist_eq_zero_iff.mp h)
  have hz_arc : InStrictArc v u z := inStrictArc_iff.mpr ⟨by omega, by omega⟩
  refine ⟨?_, hz_arc⟩
  ext x; simp only [Finset.mem_insert]
  constructor
  · intro hx
    by_cases hxz : x = z
    · exact Or.inl hxz
    · right
      by_cases hxu : x = u
      · rw [hxu, mem_cwArc, cwDist_self]; exact Nat.zero_le _
      · by_cases hxv : x = v
        · rw [hxv, mem_cwArc]
        · have hx_in : InStrictArc z v x := inStrictArc_of_mem_cwArc_ne hx hxz hxv
          have hx_ge : 1 < cwDist z x := by
            have h1 := (inStrictArc_iff.mp hx_in).1
            have hne : cwDist z x ≠ 1 := fun h ↦ hxu (by
              rw [← cwShift_cwDist z x, h, ← hzu, cwShift_cwDist])
            omega
          exact mem_cwArc_of_inStrictArc (inStrictArc_right_of_lt_cwDist hu_in hx_in (by omega))
  · rintro (rfl | hx)
    · rw [mem_cwArc, cwDist_self]; exact Nat.zero_le _
    · exact (Finset.mem_inter.mp ((cwArc_inter_cwArc_right hu_in).symm ▸ hx)).1

theorem cwArc_of_cwPrev_right {n : ℕ} {u v z : Fin n}
    (hvz : cwDist v z = 1) (huv : u ≠ v) (huz : u ≠ z) :
    cwArc u z = insert z (cwArc u v) ∧ InStrictArc v u z := by
  have hvz_ne : v ≠ z := fun h ↦ by rw [h, cwDist_self] at hvz; omega
  have huv_n := cwDist_add_symm huv
  have huz_n := cwDist_add_symm huz
  have hvz_n := cwDist_add_symm hvz_ne
  have hzu_pos : 0 < cwDist z u := Nat.pos_of_ne_zero fun h ↦ huz.symm (cwDist_eq_zero_iff.mp h)
  have hvu_ne1 : cwDist v u ≠ 1 := fun h ↦
    huz (by rw [← cwShift_cwDist v z, hvz, ← h, cwShift_cwDist])
  have hvu_pos : 0 < cwDist v u := Nat.pos_of_ne_zero fun h ↦ huv.symm (cwDist_eq_zero_iff.mp h)
  have hz_arc : InStrictArc v u z := inStrictArc_iff.mpr ⟨by omega, by omega⟩
  have hsum := cwDist_add_of_inStrictArc hz_arc
  have hv_in : InStrictArc u z v := by
    have huv_pos : 0 < cwDist u v := Nat.pos_of_ne_zero fun h ↦ huv (cwDist_eq_zero_iff.mp h)
    exact inStrictArc_iff.mpr ⟨by omega, by omega⟩
  refine ⟨?_, hz_arc⟩
  ext x; simp only [Finset.mem_insert]
  constructor
  · intro hx
    by_cases hxz : x = z
    · exact Or.inl hxz
    · right
      have hle := mem_cwArc.mp hx
      have hne : cwDist u x ≠ cwDist u z := fun h ↦ hxz (by
        rw [← cwShift_cwDist u x, h, cwShift_cwDist])
      rw [mem_cwArc]; omega
  · rintro (rfl | hx)
    · rw [mem_cwArc]
    · exact (Finset.mem_inter.mp ((cwArc_inter_cwArc_left hv_in).symm ▸ hx)).1

theorem min_eq_of_bstBranches_two {n : ℕ} {f : TriangleWeightFn} {w : Fin n → ℝ}
    (hf : f.IsMonotonicOn (Set.range w)) (hw : Function.Injective w)
    (P : Finset (Fin n)) (hP : 4 ≤ P.card) {B₁ B₂ : List (Finset (Fin n))}
    (hEq : bstBranches w P hP = [B₁, B₂]) :
    min (branchWeight f w B₁) (branchWeight f w B₂) = subOptWeight f w P (by omega) := by
  obtain ⟨hle, B, hB, heq⟩ := bstBranches_optimal_recurrence hf hw P hP
  rw [hEq] at hle hB
  have h1 := hle B₁ List.mem_cons_self
  have h2 := hle B₂ (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
  rcases hB with rfl | rfl
  · rw [min_eq_left (by linarith), heq]
  · rw [min_eq_right (by linarith), heq]

theorem eq_of_bstBranches_one {n : ℕ} {f : TriangleWeightFn} {w : Fin n → ℝ}
    (hf : f.IsMonotonicOn (Set.range w)) (hw : Function.Injective w)
    (P : Finset (Fin n)) (hP : 4 ≤ P.card) {B₁ : List (Finset (Fin n))}
    (hEq : bstBranches w P hP = [B₁]) :
    branchWeight f w B₁ = subOptWeight f w P (by omega) := by
  obtain ⟨_, B, hB, heq⟩ := bstBranches_optimal_recurrence hf hw P hP
  rw [hEq] at hB
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
  subst hB; exact heq


private theorem subEmb_rankVert_congr {n : ℕ} (w : Fin n → ℝ) {S T : Finset (Fin n)} (h : S = T)
    (k : ℕ) (hk : k < S.card) :
    subEmb S (rankVert (subWeight w S) ⟨k, hk⟩) =
      subEmb T (rankVert (subWeight w T) ⟨k, h ▸ hk⟩) := by
  subst h; rfl

/-! ### Section 3: Depth-First Memoized Cone Solver (`solveKey`) -/

/-- Depth-first memoized solver for any cone/triangle key `(u, v, k)` (`main.tex:507-608`).
Uses `D` for $O(1)$ Step 1/2 lookup and storage and `S` for $O(1)$ Step 3 third/fourth vertex
extraction. Structural `fuel` bounds recursion depth (`2 * n` suffices for every valid key). -/
noncomputable def solveKey {n : ℕ} (f : TriangleWeightFn) (w : Fin n → ℝ)
    (S : Fin n → Fin n → Option (Fin n)) :
    ℕ → ConeKey n → MemoTable n → TimeM ℕ (ℝ × MemoTable n)
  | 0, _, D => pure (0, D)
  | fuel + 1, (u, v, none), D =>
    if cwDist u v = 2 then do
      TimeM.tick 1
      pure (f.val (w u) (w (cwNext u)) (w v), D)
    else do
      TimeM.tick 1
      match D (u, v, none) with
      | some val => pure (val, D)
      | none =>
        let _ : Decidable (w u < w v) := Classical.propDecidable _
        TimeM.tick 1
        let v₃ := (S u v).getD u
        if w u < w v then
          if v₃ = cwNext u then do
            TimeM.tick 1
            let v₄ := (S v₃ v).getD u
            let (w1, D1) ← solveKey f w S fuel (v₃, v, none) D
            let b1 := f.val (w u) (w v₃) (w v) + w1
            let (w2a, D2) ← solveKey f w S fuel (v₃, v₄, some u) D1
            let (w2b, D3) ← solveKey f w S fuel (v₄, v, some u) D2
            let val := min b1 (w2a + w2b)
            TimeM.tick 1
            pure (val, fun x ↦ if x = (u, v, none) then some val else D3 x)
          else do
            let (w1, D1) ← solveKey f w S fuel (u, v₃, none) D
            let (w2, D2) ← solveKey f w S fuel (v₃, v, some u) D1
            let val := w1 + w2
            TimeM.tick 1
            pure (val, fun x ↦ if x = (u, v, none) then some val else D2 x)
        else
          if v₃ = cwPrev v then do
            TimeM.tick 1
            let v₄ := (S u v₃).getD u
            let (w1, D1) ← solveKey f w S fuel (u, v₃, none) D
            let b1 := w1 + f.val (w v₃) (w v) (w u)
            let (w2a, D2) ← solveKey f w S fuel (u, v₄, some v) D1
            let (w2b, D3) ← solveKey f w S fuel (v₄, v₃, some v) D2
            let val := min b1 (w2a + w2b)
            TimeM.tick 1
            pure (val, fun x ↦ if x = (u, v, none) then some val else D3 x)
          else do
            let (w1, D1) ← solveKey f w S fuel (u, v₃, some v) D
            let (w2, D2) ← solveKey f w S fuel (v₃, v, none) D1
            let val := w1 + w2
            TimeM.tick 1
            pure (val, fun x ↦ if x = (u, v, none) then some val else D2 x)
  | fuel + 1, (u, v, some z), D =>
    if cwDist u v = 1 then do
      TimeM.tick 1
      pure (f.val (w z) (w u) (w v), D)
    else do
      TimeM.tick 1
      match D (u, v, some z) with
      | some val => pure (val, D)
      | none => do
        TimeM.tick 1
        let v₄ := (S u v).getD u
        let (w1, D1) ← solveKey f w S fuel (u, v, none) D
        let b1 := f.val (w z) (w u) (w v) + w1
        let (w2a, D2) ← solveKey f w S fuel (u, v₄, some z) D1
        let (w2b, D3) ← solveKey f w S fuel (v₄, v, some z) D2
        let val := min b1 (w2a + w2b)
        TimeM.tick 1
        pure (val, fun x ↦ if x = (u, v, some z) then some val else D3 x)

/-- Core inductive invariant of `solveKey`: exact optimality, table soundness, monotonicity with
strict-measure preservation, and amortized potential bound `time + 12 * Φ(D') ≤ 2 + 12 * Φ(D)`. -/
theorem solveKey_spec {n : ℕ} {f : TriangleWeightFn} {w : Fin n → ℝ}
    (hf : f.IsMonotonicOn (Set.range w)) (hw : Function.Injective w)
    {S : Fin n → Fin n → Option (Fin n)} (hS_spec : BridgeTableSpec w S) :
    ∀ (fuel : ℕ) (k : ConeKey n) (D : MemoTable n)
      (hk : IsValidKey w k), keyMeasure k < fuel → TableSound f w D →
      let res := solveKey f w S fuel k D
      let val := res.ret.1
      let D' := res.ret.2
      (val = subOptWeight f w (subpolyOfKey k) (isValidKey_card_ge3 hk)) ∧
      TableSound f w D' ∧
      (∀ k' v', D k' = some v' → D' k' = some v') ∧
      (∀ k', D k' = none → D' k' ≠ none → keyMeasure k' ≤ keyMeasure k) ∧
      res.time + 12 * unsolvedCount w D' ≤ 2 + 12 * unsolvedCount w D := by
  intro fuel
  induction fuel with
  | zero => intro k _ _ hlt; omega
  | succ fuel ih =>
    intro k D hk hlt hD
    rcases k with ⟨u, v, _ | z⟩
    · -- Case 1: Degenerate key `(u, v, none)` (`IsBridge w u v`).
      have hbr := isBridge_iff.mp hk
      have huv_ne : u ≠ v := hk.ne
      by_cases hd2 : cwDist u v = 2
      · -- Base triangle `{u, cwNext u, v}`.
        have hPeq : cwArc u v = {u, cwNext u, v} := by
          have hn3 : 3 ≤ n := by have := cwDist_lt u v; omega
          have h1 : cwDist u (cwNext u) = 1 := cwDist_cwNext (by omega) u
          ext x
          simp only [mem_cwArc, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro hx
            have hx_le : cwDist u x ≤ 2 := by omega
            have hcases : cwDist u x = 0 ∨ cwDist u x = 1 ∨ cwDist u x = 2 := by omega
            rcases hcases with h0 | h1' | h2'
            · exact Or.inl (cwDist_eq_zero_iff.mp h0).symm
            · exact Or.inr (Or.inl ((cwDist_eq_one_iff (by omega)).mp h1'))
            · exact Or.inr (Or.inr (by rw [← cwShift_cwDist u x, h2', ← hd2, cwShift_cwDist]))
          · rintro (rfl | rfl | rfl)
            · rw [cwDist_self]; exact Nat.zero_le _
            · omega
            · exact le_rfl
        simp only [solveKey, hd2, ↓reduceIte, TimeM.ret_bind, TimeM.ret_pure,
          TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero]
        refine ⟨?_, hD, fun _ _ h ↦ h, fun _ h1 h2 ↦ absurd h1 h2, by omega⟩
        exact (subOptWeight_triple f w (isValidKey_card_ge3 hk) hPeq).symm
      · -- Non-triangle degenerate cone (`cwDist u v ≥ 3`, card ≥ 4).
        have hd3 : 3 ≤ cwDist u v := by omega
        have hn4 : 4 ≤ n := by have := cwDist_lt u v; omega
        have hcard4 : 4 ≤ (subpolyOfKey (u, v, none)).card := by
          simp only [subpolyOfKey, card_cwArc]; omega
        have hck : IsConeKey w (u, v, none) := ⟨hk, hcard4⟩
        let c : Cone w := coneOfConeKey hck
        have hc_sub : c.subpolygon = cwArc u v := coneOfConeKey_subpolygon hck
        cases hDk : D (u, v, none) with
        | some val =>
          obtain ⟨h3, rfl⟩ := hD (u, v, none) val hDk
          simp only [solveKey, hd2, hDk, ↓reduceIte, TimeM.ret_bind, TimeM.ret_pure,
            TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero]
          exact ⟨trivial, hD, fun _ _ h ↦ h, fun _ h1 h2 ↦ absurd h1 h2, by omega⟩
        | none =>
          -- Cache miss on degenerate cone `(u, v, none)`.
          have hc4 : 4 ≤ c.subpolygon.card := hc_sub.symm ▸ hcard4
          have hS3 : S u v = some (subEmb c.subpolygon
              (rankVert (subWeight w c.subpolygon) ⟨2, by omega⟩)) :=
            step3_degenerate_third hw hS_spec c rfl hc4
          obtain ⟨v₃, hv3_S, hv3_arc, hv3_min⟩ := hS_spec.of_isBridge hk
          have hv3_getD : (S u v).getD u = v₃ := by rw [hv3_S]; rfl
          have hv3_eq_rank : subEmb (cwArc u v)
              (rankVert (subWeight w (cwArc u v)) ⟨2, by rw [card_cwArc]; omega⟩) = v₃ := by
            have h1 : S u v = some (subEmb (cwArc u v)
                (rankVert (subWeight w (cwArc u v)) ⟨2, by rw [card_cwArc]; omega⟩)) := by
              rw [hS3, subEmb_rankVert_congr w hc_sub 2 (by omega)]
            rw [hv3_S] at h1; exact (Option.some.inj h1).symm
          set P := cwArc u v
          have hPcard : 4 ≤ P.card := hcard4
          have hwP : Function.Injective (subWeight w P) := subWeight_injective hw P
          have hu_mem : u ∈ P := by rw [mem_cwArc, cwDist_self]; exact Nat.zero_le _
          have hv_mem : v ∈ P := by rw [mem_cwArc]
          obtain ⟨iu, hiu⟩ := subEmb_surj hu_mem
          obtain ⟨iv, hiv⟩ := subEmb_surj hv_mem
          obtain ⟨i3, hi3⟩ := subEmb_surj (mem_cwArc_of_inStrictArc hv3_arc)
          have hadj_uv : IsBoundaryAdj iu iv := by
            have hne : iu ≠ iv := fun h ↦ huv_ne (by rw [← hiu, h, hiv])
            rw [isBoundaryAdj_subEmb_iff P iu iv hne, hiu, hiv]
            right; ext x
            simp only [Finset.mem_inter, mem_strictArc, Finset.notMem_empty, iff_false, not_and]
            exact not_inStrictArc_of_mem_cwArc huv_ne
          have h_other : ∀ y ∈ P, y ≠ u → y ≠ v → InStrictArc u v y :=
            fun y hy hyu hyv ↦ inStrictArc_of_mem_cwArc_ne hy hyu hyv
          have hvu_pos : 0 < cwDist v u :=
            Nat.pos_of_ne_zero fun h ↦ huv_ne.symm (cwDist_eq_zero_iff.mp h)
          have hvu_sum := cwDist_add_symm huv_ne
          have h3_sum := cwDist_add_of_inStrictArc hv3_arc
          have h3v_pos : 0 < cwDist v₃ v :=
            Nat.pos_of_ne_zero fun h ↦ (inStrictArc_ne_right hv3_arc) (cwDist_eq_zero_iff.mp h)
          have hu3_pos := (inStrictArc_iff.mp hv3_arc).1
          by_cases huv_lt : w u < w v
          · -- Subcase `w u < w v`: `r₁ = iu`, `r₂ = iv`, `r₃ = i3`.
            have hr0 : rankVert (subWeight w P) ⟨0, by omega⟩ = iu :=
              rankVert_zero_eq_of_isMin (by omega) hwP (isMinVert_iff.mpr fun i hi ↦ by
                simp only [subWeight_apply, hiu]
                have hne_u : subEmb P i ≠ u := fun h ↦ hi ((subEmb P).injective (h.trans hiu.symm))
                by_cases hyv : subEmb P i = v
                · rwa [hyv]
                · exact (hbr.2 _ (h_other _ (subEmb_mem P i) hne_u hyv)).1)
            have hr1 : rankVert (subWeight w P) ⟨1, by omega⟩ = iv :=
              rankVert_one_eq_of_isSecond (by omega) hwP hr0 (isSecondMinVert_iff.mpr
                ⟨fun h ↦ huv_ne (by rw [← hiu, ← hiv, h]), fun i hi1 hi2 ↦ by
                  simp only [subWeight_apply, hiv]
                  have hne_u : subEmb P i ≠ u :=
                    fun h ↦ hi1 ((subEmb P).injective (h.trans hiu.symm))
                  have hne_v : subEmb P i ≠ v :=
                    fun h ↦ hi2 ((subEmb P).injective (h.trans hiv.symm))
                  exact (hbr.2 _ (h_other _ (subEmb_mem P i) hne_u hne_v)).2⟩)
            have hr2 : rankVert (subWeight w P) ⟨2, by omega⟩ = i3 :=
              (subEmb P).injective (hv3_eq_rank.trans hi3.symm)
            by_cases hv3_nxt : v₃ = cwNext u
            · -- Case A (`v₃ = cwNext u`): 3 recursive calls + 1 triangle.
              have hS4_both := step3_degenerate_fourth_left hw hS_spec c rfl
                hc4 huv_lt (by
                  rw [subEmb_rankVert_congr w hc_sub 2 (by omega)]
                  exact hv3_eq_rank.trans hv3_nxt)
              have hbr_3v : IsBridge w v₃ v := hv3_nxt.symm ▸ hS4_both.1
              obtain ⟨v₄, hv4_S, hv4_arc, hv4_min⟩ := hS_spec.of_isBridge hbr_3v
              have hv4_getD : (S v₃ v).getD u = v₄ := by rw [hv4_S]; rfl
              have hv4_eq_rank : subEmb P (rankVert (subWeight w P) ⟨3, by omega⟩) = v₄ := by
                have h1 : S v₃ v = some (subEmb P (rankVert (subWeight w P) ⟨3, by omega⟩)) := by
                  have h2 := hS4_both.2
                  rw [subEmb_rankVert_congr w hc_sub 3 (by omega)] at h2
                  simpa only [c, coneOfConeKey, ← hv3_nxt] using h2
                rw [hv4_S] at h1; exact (Option.some.inj h1).symm
              have hd_u3 : cwDist u v₃ = 1 := hv3_nxt ▸ cwDist_cwNext (by omega) u
              have hadj_u3 : IsBoundaryAdj iu i3 := by
                have hne : iu ≠ i3 := fun h ↦ inStrictArc_ne_left hv3_arc (by rw [← hiu, h, hi3])
                rw [isBoundaryAdj_subEmb_iff P iu i3 hne, hiu, hi3]
                left; ext x
                simp only [Finset.mem_inter, mem_strictArc, Finset.notMem_empty, iff_false, not_and]
                intro _ hx; have := inStrictArc_iff.mp hx; omega
              have hv4_uv : InStrictArc u v v₄ := inStrictArc_trans_right hv3_arc hv4_arc
              have h4_sum := cwDist_add_of_inStrictArc hv4_uv
              have h43_sum := cwDist_add_of_inStrictArc hv4_arc
              have h34_pos := (inStrictArc_iff.mp hv4_arc).1
              have h4v_pos : 0 < cwDist v₄ v :=
                Nat.pos_of_ne_zero fun h ↦ (inStrictArc_ne_right hv4_arc) (cwDist_eq_zero_iff.mp h)
              -- Validity of the 3 child keys: `(v₃, v, none)`, `(v₃, v₄, some u)`, `(v₄, v, some
              -- u)`.
              have hk1 : IsValidKey w (v₃, v, none) := hbr_3v
              obtain ⟨h_u4_eq, hu_arc_43⟩ :=
                cwArc_of_cwNext_left hd_u3 (inStrictArc_ne_left hv4_arc).symm
                  (inStrictArc_ne_left hv4_uv).symm
              have hk2 : IsValidKey w (v₃, v₄, some u) :=
                ⟨(inStrictArc_ne_left hv4_arc).symm, hu_arc_43,
                  (hbr.2 v₃ hv3_arc).1, (hbr.2 v₄ hv4_uv).1, fun x hx ↦
                  let hx_3v := inStrictArc_trans_left hv4_arc hx
                  let hx_uv := inStrictArc_trans_right hv3_arc hx_3v
                  ⟨hv3_min x hx_uv (inStrictArc_ne_left hx_3v),
                   hv4_min x hx_3v (inStrictArc_ne_right hx)⟩⟩
              have hu_arc_v4 : InStrictArc v v₄ u :=
                inStrictArc_of_sum_lt hvu_pos (inStrictArc_iff.mp hv4_uv).1 (by omega)
              have hk3 : IsValidKey w (v₄, v, some u) :=
                ⟨inStrictArc_ne_right hv4_uv, hu_arc_v4, (hbr.2 v₄ hv4_uv).1, huv_lt, fun x hx ↦
                  let hx_3v := inStrictArc_trans_right hv4_arc hx
                  let hx_uv := inStrictArc_trans_right hv3_arc hx_3v
                  ⟨hv4_min x hx_3v (inStrictArc_ne_left hx), (hbr.2 x hx_uv).2⟩⟩
              have hm1 : keyMeasure (v₃, v, none) < keyMeasure (u, v, none) := by
                simp only [keyMeasure]; omega
              have hm2 : keyMeasure (v₃, v₄, some u) < keyMeasure (u, v, none) := by
                simp only [keyMeasure]; omega
              have hm3 : keyMeasure (v₄, v, some u) < keyMeasure (u, v, none) := by
                simp only [keyMeasure]; omega
              -- Run the 3 inductive hypotheses sequentially!
              have hih1 := ih (v₃, v, none) D hk1 (by omega) hD
              set r1 := solveKey f w S fuel (v₃, v, none) D
              have hih2 := ih (v₃, v₄, some u) r1.ret.2 hk2 (by omega) hih1.2.1
              set r2 := solveKey f w S fuel (v₃, v₄, some u) r1.ret.2
              have hih3 := ih (v₄, v, some u) r2.ret.2 hk3 (by omega) hih2.2.1
              set r3 := solveKey f w S fuel (v₄, v, some u) r2.ret.2
              -- `D3 (u, v, none) = none` since every child has strictly smaller measure.
              have hD3_none : r3.ret.2 (u, v, none) = none := by
                by_contra hne
                by_cases hD2 : r2.ret.2 (u, v, none) = none
                · have := hih3.2.2.2.1 _ hD2 hne; omega
                · by_cases hD1 : r1.ret.2 (u, v, none) = none
                  · have := hih2.2.2.2.1 _ hD1 hD2; omega
                  · have := hih1.2.2.2.1 _ hDk hD1; omega
              -- Match `bstBranches_caseA` to prove exact optimal weight.
              have hbst :=
                bstBranches_caseA w P hPcard hr0.symm hr1.symm hr2.symm rfl hadj_uv hadj_u3
              rw [hiu, hiv, hi3, hv4_eq_rank] at hbst
              have hmin_eq := min_eq_of_bstBranches_two hf hw P hPcard hbst
              have htri_eq : P ∩ cwArc v v₃ = {v, u, v₃} := by
                rw [cwArc_inter_cwArc_wrap_left hv3_arc]
                ext x; simp only [Finset.mem_insert, Finset.mem_singleton, mem_cwArc]
                constructor
                · rintro (rfl | hx)
                  · exact Or.inl rfl
                  · have hle : cwDist u x ≤ 1 := by omega
                    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
                    · exact Or.inr (Or.inl (cwDist_eq_zero_iff.mp h0).symm)
                    · exact Or.inr (Or.inr (by rw [← cwShift_cwDist u x, h1, ← hd_u3,
                      cwShift_cwDist]))
                · rintro (rfl | rfl | rfl)
                  · exact Or.inl rfl
                  · exact Or.inr (by rw [cwDist_self]; exact Nat.zero_le _)
                  · exact Or.inr le_rfl
              have htri_card : 3 ≤ (P ∩ cwArc v v₃).card := by
                rw [cwArc_inter_cwArc_wrap_left hv3_arc]
                have hv_not : v ∉ cwArc u v₃ := fun h ↦ by
                  have := mem_cwArc.mp h; have := (inStrictArc_iff.mp hv3_arc).2; omega
                rw [Finset.card_insert_of_notMem hv_not, card_cwArc, hd_u3]
              have hb1_eq : f.val (w u) (w v₃) (w v) + r1.ret.1 =
                  branchWeight f w [P ∩ cwArc v v₃, P ∩ cwArc v₃ v] := by
                have h1 : subOptWeight0 f w (P ∩ cwArc v v₃) = f.val (w u) (w v₃) (w v) := by
                  rw [subOptWeight0_eq f w htri_card, subOptWeight_triple f w htri_card htri_eq]
                  exact f.symm_cyc (w v) (w u) (w v₃)
                have h2 : P ∩ cwArc v₃ v = subpolyOfKey (v₃, v, none) :=
                  cwArc_inter_cwArc_right hv3_arc
                simp only [branchWeight_pair, h1, h2,
                  subOptWeight0_eq f w (isValidKey_card_ge3 hk1), hih1.1]
              have hb2_eq : r2.ret.1 + r3.ret.1 =
                  branchWeight f w [P ∩ cwArc u v₄, P ∩ cwArc v₄ u] := by
                have h1 : P ∩ cwArc u v₄ = subpolyOfKey (v₃, v₄, some u) :=
                  (cwArc_inter_cwArc_left hv4_uv).trans h_u4_eq
                have h2 : P ∩ cwArc v₄ u = subpolyOfKey (v₄, v, some u) :=
                  cwArc_inter_cwArc_wrap hv4_uv
                simp only [branchWeight_pair, h1, h2,
                  subOptWeight0_eq f w (isValidKey_card_ge3 hk2),
                  subOptWeight0_eq f w (isValidKey_card_ge3 hk3), hih2.1, hih3.1]
              set val := min (f.val (w u) (w v₃) (w v) + r1.ret.1) (r2.ret.1 + r3.ret.1)
              have hval_eq : val = subOptWeight f w P (isValidKey_card_ge3 hk) := by
                dsimp [val]; rw [hb1_eq, hb2_eq, hmin_eq]
              have hret_eq : (solveKey f w S (fuel + 1) (u, v, none) D).ret =
                  (val, fun x ↦ if x = (u, v, none) then some val else r3.ret.2 x) := by
                simp only [solveKey, hd2, ↓reduceIte, TimeM.ret_bind, TimeM.ret_pure, hDk,
                  hv3_getD, huv_lt, eq_true hv3_nxt, hv4_getD]
                rfl
              have htime_eq : (solveKey f w S (fuel + 1) (u, v, none) D).time =
                  4 + r1.time + r2.time + r3.time := by
                simp only [solveKey, hd2, ↓reduceIte, TimeM.time_bind, TimeM.time_tick,
                  TimeM.time_pure, hDk, hv3_getD, huv_lt, eq_true hv3_nxt,
                    hv4_getD, add_zero]
                dsimp only [r1, r2, r3]; omega
              refine ⟨by rw [hret_eq]; exact hval_eq, ?_, ?_, ?_, ?_⟩
              · rw [hret_eq]; intro k' v' hk'
                by_cases heqk : k' = (u, v, none)
                · subst heqk; simp only [↓reduceIte, Option.some.injEq] at hk'
                  exact ⟨isValidKey_card_ge3 hk, hk'.symm.trans hval_eq⟩
                · simp only [heqk, ↓reduceIte] at hk'; exact hih3.2.1 k' v' hk'
              · rw [hret_eq]; intro k' v' hD'
                have hne : k' ≠ (u, v, none) := fun h ↦ by rw [h, hDk] at hD'; simp at hD'
                simp only [hne, ↓reduceIte]
                exact hih3.2.2.1 k' v' (hih2.2.2.1 k' v' (hih1.2.2.1 k' v' hD'))
              · rw [hret_eq]; intro k' hD' hne'
                by_cases heqk : k' = (u, v, none)
                · subst heqk; exact le_rfl
                · simp only [heqk, ↓reduceIte] at hne'
                  by_cases hD2 : r2.ret.2 k' = none
                  · exact le_trans (hih3.2.2.2.1 k' hD2 hne') hm3.le
                  · by_cases hD1 : r1.ret.2 k' = none
                    · exact le_trans (hih2.2.2.2.1 k' hD1 hD2) hm2.le
                    · exact le_trans (hih1.2.2.2.1 k' hD' hD1) hm1.le
              · have hpot : unsolvedCount w (solveKey f w S (fuel + 1) (u, v, none) D).ret.2 + 1 =
                    unsolvedCount w r3.ret.2 := by
                  rw [hret_eq]; exact unsolvedCount_update_lt hck hD3_none val
                have ht1 : r1.time + 12 * unsolvedCount w r1.ret.2 ≤ 2 + 12 * unsolvedCount w D :=
                  hih1.2.2.2.2
                have ht2 : r2.time + 12 * unsolvedCount w r2.ret.2 ≤
                    2 + 12 * unsolvedCount w r1.ret.2 := hih2.2.2.2.2
                have ht3 : r3.time + 12 * unsolvedCount w r3.ret.2 ≤
                    2 + 12 * unsolvedCount w r2.ret.2 := hih3.2.2.2.2
                rw [htime_eq]; omega
            · -- Case B1 (`v₃ ≠ cwNext u`): 2 recursive calls `(u, v₃, none)` and `(v₃, v, some u)`.
              have hd_u3 : 2 ≤ cwDist u v₃ := by
                by_contra hlt2; have hd1 : cwDist u v₃ = 1 := by omega
                exact hv3_nxt ((cwDist_eq_one_iff (by omega)).mp hd1)
              have hnot_adj_u3 : ¬ IsBoundaryAdj iu i3 := by
                intro hadj
                have hne : iu ≠ i3 := fun h ↦ inStrictArc_ne_left hv3_arc (by rw [← hiu, h, hi3])
                rw [isBoundaryAdj_subEmb_iff P iu i3 hne, hiu, hi3] at hadj
                rcases hadj with hL | hR
                · let x := cwShift 1 u
                  have hx_u3 : InStrictArc u v₃ x := by
                    rw [inStrictArc_iff, cwDist_cwShift_self u (by omega)]; omega
                  have hmem : x ∈ P ∩ strictArc u v₃ := Finset.mem_inter.mpr
                    ⟨mem_cwArc_of_inStrictArc (inStrictArc_trans_left hv3_arc hx_u3),
                     mem_strictArc.mpr hx_u3⟩
                  rw [hL] at hmem; exact Finset.notMem_empty _ hmem
                · have hv_in : InStrictArc v₃ u v := inStrictArc_iff.mpr ⟨h3v_pos, by
                    have h2 := cwDist_add_symm (inStrictArc_ne_left hv3_arc)
                    have h3 := cwDist_lt u v; omega⟩
                  have hmem : v ∈ P ∩ strictArc v₃ u :=
                    Finset.mem_inter.mpr ⟨hv_mem, mem_strictArc.mpr hv_in⟩
                  rw [hR] at hmem; exact Finset.notMem_empty _ hmem
              have hk1 : IsValidKey w (u, v₃, none) := isBridge_iff.mpr ⟨hd_u3, fun x hx ↦
                let hx_uv := inStrictArc_trans_left hv3_arc hx
                ⟨(hbr.2 x hx_uv).1, hv3_min x hx_uv (inStrictArc_ne_right hx)⟩⟩
              have hu_arc_v3 : InStrictArc v v₃ u :=
                inStrictArc_of_sum_lt hvu_pos hu3_pos (by omega)
              have hk2 : IsValidKey w (v₃, v, some u) :=
                ⟨inStrictArc_ne_right hv3_arc, hu_arc_v3, (hbr.2 v₃ hv3_arc).1, huv_lt, fun x hx ↦
                  let hx_uv := inStrictArc_trans_right hv3_arc hx
                  ⟨hv3_min x hx_uv (inStrictArc_ne_left hx), (hbr.2 x hx_uv).2⟩⟩
              have hm1 : keyMeasure (u, v₃, none) < keyMeasure (u, v, none) := by
                simp only [keyMeasure]; omega
              have hm2 : keyMeasure (v₃, v, some u) < keyMeasure (u, v, none) := by
                simp only [keyMeasure]; omega
              have hih1 := ih (u, v₃, none) D hk1 (by omega) hD
              set r1 := solveKey f w S fuel (u, v₃, none) D
              have hih2 := ih (v₃, v, some u) r1.ret.2 hk2 (by omega) hih1.2.1
              set r2 := solveKey f w S fuel (v₃, v, some u) r1.ret.2
              have hD2_none : r2.ret.2 (u, v, none) = none := by
                by_contra hne
                by_cases hD1 : r1.ret.2 (u, v, none) = none
                · have := hih2.2.2.2.1 _ hD1 hne; omega
                · have := hih1.2.2.2.1 _ hDk hD1; omega
              have hbst :=
                bstBranches_caseB1 w P hPcard hr0.symm hr1.symm hr2.symm hadj_uv hnot_adj_u3
              rw [hiu, hi3] at hbst
              have heq_opt := eq_of_bstBranches_one hf hw P hPcard hbst
              set val := r1.ret.1 + r2.ret.1
              have hval_eq : val = subOptWeight f w P (isValidKey_card_ge3 hk) := by
                have h1 : P ∩ cwArc u v₃ = subpolyOfKey (u, v₃, none) :=
                  cwArc_inter_cwArc_left hv3_arc
                have h2 : P ∩ cwArc v₃ u = subpolyOfKey (v₃, v, some u) :=
                  cwArc_inter_cwArc_wrap hv3_arc
                rw [← heq_opt]
                simp only [val, branchWeight_pair, h1, h2,
                  subOptWeight0_eq f w (isValidKey_card_ge3 hk1),
                  subOptWeight0_eq f w (isValidKey_card_ge3 hk2), hih1.1, hih2.1]
              have hret_eq : (solveKey f w S (fuel + 1) (u, v, none) D).ret =
                  (val, fun x ↦ if x = (u, v, none) then some val else r2.ret.2 x) := by
                simp only [solveKey, hd2, ↓reduceIte, TimeM.ret_bind, TimeM.ret_pure, hDk,
                  hv3_getD, huv_lt, hv3_nxt]
                rfl
              have htime_eq : (solveKey f w S (fuel + 1) (u, v, none) D).time =
                  3 + r1.time + r2.time := by
                simp only [solveKey, hd2, ↓reduceIte, TimeM.time_bind, TimeM.time_tick,
                  TimeM.time_pure, hDk, hv3_getD, huv_lt, hv3_nxt, add_zero]
                dsimp only [r1, r2]; omega
              refine ⟨by rw [hret_eq]; exact hval_eq, ?_, ?_, ?_, ?_⟩
              · rw [hret_eq]; intro k' v' hk'
                by_cases heqk : k' = (u, v, none)
                · subst heqk; simp only [↓reduceIte, Option.some.injEq] at hk'
                  exact ⟨isValidKey_card_ge3 hk, hk'.symm.trans hval_eq⟩
                · simp only [heqk, ↓reduceIte] at hk'; exact hih2.2.1 k' v' hk'
              · rw [hret_eq]; intro k' v' hD'
                have hne : k' ≠ (u, v, none) := fun h ↦ by rw [h, hDk] at hD'; simp at hD'
                simp only [hne, ↓reduceIte]
                exact hih2.2.2.1 k' v' (hih1.2.2.1 k' v' hD')
              · rw [hret_eq]; intro k' hD' hne'
                by_cases heqk : k' = (u, v, none)
                · subst heqk; exact le_rfl
                · simp only [heqk, ↓reduceIte] at hne'
                  by_cases hD1 : r1.ret.2 k' = none
                  · exact le_trans (hih2.2.2.2.1 k' hD1 hne') hm2.le
                  · exact le_trans (hih1.2.2.2.1 k' hD' hD1) hm1.le
              · have hpot : unsolvedCount w (solveKey f w S (fuel + 1) (u, v, none) D).ret.2 + 1 =
                    unsolvedCount w r2.ret.2 := by
                  rw [hret_eq]; exact unsolvedCount_update_lt hck hD2_none val
                have ht1 : r1.time + 12 * unsolvedCount w r1.ret.2 ≤ 2 + 12 * unsolvedCount w D :=
                  hih1.2.2.2.2
                have ht2 : r2.time + 12 * unsolvedCount w r2.ret.2 ≤
                    2 + 12 * unsolvedCount w r1.ret.2 := hih2.2.2.2.2
                rw [htime_eq]; omega
          · -- Subcase `w v < w u`: symmetric (`r₁ = iv`, `r₂ = iu`, `r₃ = i3`).
            have hvu_lt : w v < w u := lt_of_le_of_ne (le_of_not_gt huv_lt) (hw.ne huv_ne.symm)
            have hr0 : rankVert (subWeight w P) ⟨0, by omega⟩ = iv :=
              rankVert_zero_eq_of_isMin (by omega) hwP (isMinVert_iff.mpr fun i hi ↦ by
                simp only [subWeight_apply, hiv]
                have hne_v : subEmb P i ≠ v := fun h ↦ hi ((subEmb P).injective (h.trans hiv.symm))
                by_cases hyu : subEmb P i = u
                · rwa [hyu]
                · exact (hbr.2 _ (h_other _ (subEmb_mem P i) hyu hne_v)).2)
            have hr1 : rankVert (subWeight w P) ⟨1, by omega⟩ = iu :=
              rankVert_one_eq_of_isSecond (by omega) hwP hr0 (isSecondMinVert_iff.mpr
                ⟨fun h ↦ huv_ne (by rw [← hiu, ← hiv, h]), fun i hi1 hi2 ↦ by
                  simp only [subWeight_apply, hiu]
                  have hne_v : subEmb P i ≠ v :=
                    fun h ↦ hi1 ((subEmb P).injective (h.trans hiv.symm))
                  have hne_u : subEmb P i ≠ u :=
                    fun h ↦ hi2 ((subEmb P).injective (h.trans hiu.symm))
                  exact (hbr.2 _ (h_other _ (subEmb_mem P i) hne_u hne_v)).1⟩)
            have hr2 : rankVert (subWeight w P) ⟨2, by omega⟩ = i3 :=
              (subEmb P).injective (hv3_eq_rank.trans hi3.symm)
            have hadj_vu : IsBoundaryAdj iv iu := isBoundaryAdj_symm hadj_uv
            by_cases hv3_prv : v₃ = cwPrev v
            · -- Case A symmetric (`v₃ = cwPrev v`): 3 recursive calls + 1 triangle.
              have hS4_both := step3_degenerate_fourth_right hw hS_spec c rfl
                hc4 hvu_lt (by
                  rw [subEmb_rankVert_congr w hc_sub 2 (by omega)]
                  exact hv3_eq_rank.trans hv3_prv)
              have hbr_u3 : IsBridge w u v₃ := hv3_prv.symm ▸ hS4_both.1
              obtain ⟨v₄, hv4_S, hv4_arc, hv4_min⟩ := hS_spec.of_isBridge hbr_u3
              have hv4_getD : (S u v₃).getD u = v₄ := by rw [hv4_S]; rfl
              have hv4_eq_rank : subEmb P (rankVert (subWeight w P) ⟨3, by omega⟩) = v₄ := by
                have h1 : S u v₃ = some (subEmb P (rankVert (subWeight w P) ⟨3, by omega⟩)) := by
                  have h2 := hS4_both.2
                  rw [subEmb_rankVert_congr w hc_sub 3 (by omega)] at h2
                  simpa only [c, coneOfConeKey, ← hv3_prv] using h2
                rw [hv4_S] at h1; exact (Option.some.inj h1).symm
              have hd_3v : cwDist v₃ v = 1 := hv3_prv ▸ cwDist_cwPrev_self (by omega) v
              have hadj_v3 : IsBoundaryAdj iv i3 := by
                have hne : iv ≠ i3 := fun h ↦ inStrictArc_ne_right hv3_arc (by rw [← hiv, h, hi3])
                rw [isBoundaryAdj_subEmb_iff P iv i3 hne, hiv, hi3]
                right; ext x
                simp only [Finset.mem_inter, mem_strictArc, Finset.notMem_empty, iff_false, not_and]
                intro _ hx; have := inStrictArc_iff.mp hx; omega
              have hv4_uv : InStrictArc u v v₄ := inStrictArc_trans_left hv3_arc hv4_arc
              have h4_sum := cwDist_add_of_inStrictArc hv4_uv
              have h43_sum := cwDist_add_of_inStrictArc hv4_arc
              have hu4_pos := (inStrictArc_iff.mp hv4_arc).1
              have h43_pos : 0 < cwDist v₄ v₃ :=
                Nat.pos_of_ne_zero fun h ↦ (inStrictArc_ne_right hv4_arc) (cwDist_eq_zero_iff.mp h)
              have h4v_pos : 0 < cwDist v₄ v :=
                Nat.pos_of_ne_zero fun h ↦ (inStrictArc_ne_right hv4_uv) (cwDist_eq_zero_iff.mp h)
              have hk1 : IsValidKey w (u, v₃, none) := hbr_u3
              have hv_arc_4u : InStrictArc v₄ u v :=
                inStrictArc_of_sum_lt h4v_pos hvu_pos (by omega)
              have hk2 : IsValidKey w (u, v₄, some v) :=
                ⟨(inStrictArc_ne_left hv4_uv).symm, hv_arc_4u, hvu_lt, (hbr.2 v₄ hv4_uv).2,
                  fun x hx ↦
                    let hx_u3 := inStrictArc_trans_left hv4_arc hx
                    let hx_uv := inStrictArc_trans_left hv3_arc hx_u3
                    ⟨(hbr.2 x hx_uv).1, hv4_min x hx_u3 (inStrictArc_ne_right hx)⟩⟩
              obtain ⟨h_4v_eq, hv_arc_34⟩ :=
                cwArc_of_cwPrev_right hd_3v (inStrictArc_ne_right hv4_arc)
                  (inStrictArc_ne_right hv4_uv)
              have hk3 : IsValidKey w (v₄, v₃, some v) :=
                ⟨inStrictArc_ne_right hv4_arc, hv_arc_34, (hbr.2 v₄ hv4_uv).2,
                  (hbr.2 v₃ hv3_arc).2, fun x hx ↦
                    let hx_u3 := inStrictArc_trans_right hv4_arc hx
                    let hx_uv := inStrictArc_trans_left hv3_arc hx_u3
                    ⟨hv4_min x hx_u3 (inStrictArc_ne_left hx),
                     hv3_min x hx_uv (inStrictArc_ne_right hx_u3)⟩⟩
              have hm1 : keyMeasure (u, v₃, none) < keyMeasure (u, v, none) := by
                simp only [keyMeasure]; omega
              have hm2 : keyMeasure (u, v₄, some v) < keyMeasure (u, v, none) := by
                simp only [keyMeasure]; omega
              have hm3 : keyMeasure (v₄, v₃, some v) < keyMeasure (u, v, none) := by
                simp only [keyMeasure]; omega
              have hih1 := ih (u, v₃, none) D hk1 (by omega) hD
              set r1 := solveKey f w S fuel (u, v₃, none) D
              have hih2 := ih (u, v₄, some v) r1.ret.2 hk2 (by omega) hih1.2.1
              set r2 := solveKey f w S fuel (u, v₄, some v) r1.ret.2
              have hih3 := ih (v₄, v₃, some v) r2.ret.2 hk3 (by omega) hih2.2.1
              set r3 := solveKey f w S fuel (v₄, v₃, some v) r2.ret.2
              have hD3_none : r3.ret.2 (u, v, none) = none := by
                by_contra hne
                by_cases hD2 : r2.ret.2 (u, v, none) = none
                · have := hih3.2.2.2.1 _ hD2 hne; omega
                · by_cases hD1 : r1.ret.2 (u, v, none) = none
                  · have := hih2.2.2.2.1 _ hD1 hD2; omega
                  · have := hih1.2.2.2.1 _ hDk hD1; omega
              have hbst :=
                bstBranches_caseA w P hPcard hr0.symm hr1.symm hr2.symm rfl hadj_vu hadj_v3
              rw [hiv, hiu, hi3, hv4_eq_rank] at hbst
              have hmin_eq := min_eq_of_bstBranches_two hf hw P hPcard hbst
              have htri_eq : P ∩ cwArc v₃ u = {u, v₃, v} := by
                rw [cwArc_inter_cwArc_wrap hv3_arc]
                ext x; simp only [Finset.mem_insert, Finset.mem_singleton, mem_cwArc]
                constructor
                · rintro (rfl | hx)
                  · exact Or.inl rfl
                  · have hle : cwDist v₃ x ≤ 1 := by omega
                    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
                    · exact Or.inr (Or.inl (cwDist_eq_zero_iff.mp h0).symm)
                    · exact Or.inr (Or.inr (by rw [← cwShift_cwDist v₃ x, h1, ← hd_3v,
                      cwShift_cwDist]))
                · rintro (rfl | rfl | rfl)
                  · exact Or.inl rfl
                  · exact Or.inr (by rw [cwDist_self]; exact Nat.zero_le _)
                  · exact Or.inr le_rfl
              have htri_card : 3 ≤ (P ∩ cwArc v₃ u).card := by
                rw [cwArc_inter_cwArc_wrap hv3_arc]
                have hu_not : u ∉ cwArc v₃ v := fun h ↦
                  inStrictArc_ne_left (inStrictArc_trans_right hv3_arc
                    (inStrictArc_of_mem_cwArc_ne h (inStrictArc_ne_left hv3_arc).symm huv_ne)) rfl
                rw [Finset.card_insert_of_notMem hu_not, card_cwArc, hd_3v]
              have hb1_eq : r1.ret.1 + f.val (w v₃) (w v) (w u) =
                  branchWeight f w [P ∩ cwArc u v₃, P ∩ cwArc v₃ u] := by
                have h1 : P ∩ cwArc u v₃ = subpolyOfKey (u, v₃, none) :=
                  cwArc_inter_cwArc_left hv3_arc
                have h2 : subOptWeight0 f w (P ∩ cwArc v₃ u) = f.val (w v₃) (w v) (w u) := by
                  rw [subOptWeight0_eq f w htri_card, subOptWeight_triple f w htri_card htri_eq]
                  exact f.symm_cyc (w u) (w v₃) (w v)
                simp only [branchWeight_pair, h1, h2,
                  subOptWeight0_eq f w (isValidKey_card_ge3 hk1), hih1.1]
              have hb2_eq : r2.ret.1 + r3.ret.1 =
                  branchWeight f w [P ∩ cwArc v v₄, P ∩ cwArc v₄ v] := by
                have h1 : P ∩ cwArc v v₄ = subpolyOfKey (u, v₄, some v) :=
                  cwArc_inter_cwArc_wrap_left hv4_uv
                have h2 : P ∩ cwArc v₄ v = subpolyOfKey (v₄, v₃, some v) :=
                  (cwArc_inter_cwArc_right hv4_uv).trans h_4v_eq
                simp only [branchWeight_pair, h1, h2,
                  subOptWeight0_eq f w (isValidKey_card_ge3 hk2),
                  subOptWeight0_eq f w (isValidKey_card_ge3 hk3), hih2.1, hih3.1]
              set val := min (r1.ret.1 + f.val (w v₃) (w v) (w u)) (r2.ret.1 + r3.ret.1)
              have hval_eq : val = subOptWeight f w P (isValidKey_card_ge3 hk) := by
                dsimp [val]; rw [hb1_eq, hb2_eq, hmin_eq]
              have hret_eq : (solveKey f w S (fuel + 1) (u, v, none) D).ret =
                  (val, fun x ↦ if x = (u, v, none) then some val else r3.ret.2 x) := by
                simp only [solveKey, hd2, ↓reduceIte, TimeM.ret_bind, TimeM.ret_pure, hDk,
                  hv3_getD, huv_lt, eq_true hv3_prv, hv4_getD]
                rfl
              have htime_eq : (solveKey f w S (fuel + 1) (u, v, none) D).time =
                  4 + r1.time + r2.time + r3.time := by
                simp only [solveKey, hd2, ↓reduceIte, TimeM.time_bind, TimeM.time_tick,
                  TimeM.time_pure, hDk, hv3_getD, huv_lt, eq_true hv3_prv,
                    hv4_getD, add_zero]
                dsimp only [r1, r2, r3]; omega
              refine ⟨by rw [hret_eq]; exact hval_eq, ?_, ?_, ?_, ?_⟩
              · rw [hret_eq]; intro k' v' hk'
                by_cases heqk : k' = (u, v, none)
                · subst heqk; simp only [↓reduceIte, Option.some.injEq] at hk'
                  exact ⟨isValidKey_card_ge3 hk, hk'.symm.trans hval_eq⟩
                · simp only [heqk, ↓reduceIte] at hk'; exact hih3.2.1 k' v' hk'
              · rw [hret_eq]; intro k' v' hD'
                have hne : k' ≠ (u, v, none) := fun h ↦ by rw [h, hDk] at hD'; simp at hD'
                simp only [hne, ↓reduceIte]
                exact hih3.2.2.1 k' v' (hih2.2.2.1 k' v' (hih1.2.2.1 k' v' hD'))
              · rw [hret_eq]; intro k' hD' hne'
                by_cases heqk : k' = (u, v, none)
                · subst heqk; exact le_rfl
                · simp only [heqk, ↓reduceIte] at hne'
                  by_cases hD2 : r2.ret.2 k' = none
                  · exact le_trans (hih3.2.2.2.1 k' hD2 hne') hm3.le
                  · by_cases hD1 : r1.ret.2 k' = none
                    · exact le_trans (hih2.2.2.2.1 k' hD1 hD2) hm2.le
                    · exact le_trans (hih1.2.2.2.1 k' hD' hD1) hm1.le
              · have hpot : unsolvedCount w (solveKey f w S (fuel + 1) (u, v, none) D).ret.2 + 1 =
                    unsolvedCount w r3.ret.2 := by
                  rw [hret_eq]; exact unsolvedCount_update_lt hck hD3_none val
                have ht1 : r1.time + 12 * unsolvedCount w r1.ret.2 ≤ 2 + 12 * unsolvedCount w D :=
                  hih1.2.2.2.2
                have ht2 : r2.time + 12 * unsolvedCount w r2.ret.2 ≤
                    2 + 12 * unsolvedCount w r1.ret.2 := hih2.2.2.2.2
                have ht3 : r3.time + 12 * unsolvedCount w r3.ret.2 ≤
                    2 + 12 * unsolvedCount w r2.ret.2 := hih3.2.2.2.2
                rw [htime_eq]; omega
            · -- Case B1 symmetric (`v₃ ≠ cwPrev v`): 2 calls `(u, v₃, some v)` and `(v₃, v, none)`.
              have hd_3v : 2 ≤ cwDist v₃ v := by
                by_contra hlt2; have hd1 : cwDist v₃ v = 1 := by omega
                have hnx : cwNext v₃ = v := ((cwDist_eq_one_iff (by omega)).mp hd1).symm
                exact hv3_prv (by rw [← hnx, cwPrev_cwNext])
              have hnot_adj_v3 : ¬ IsBoundaryAdj iv i3 := by
                intro hadj
                have hne : iv ≠ i3 := fun h ↦ inStrictArc_ne_right hv3_arc (by rw [← hiv, h, hi3])
                rw [isBoundaryAdj_subEmb_iff P iv i3 hne, hiv, hi3] at hadj
                rcases hadj with hL | hR
                · have hu_in : InStrictArc v v₃ u :=
                  inStrictArc_of_sum_lt hvu_pos hu3_pos (by omega)
                  have hmem : u ∈ P ∩ strictArc v v₃ :=
                    Finset.mem_inter.mpr ⟨hu_mem, mem_strictArc.mpr hu_in⟩
                  rw [hL] at hmem; exact Finset.notMem_empty _ hmem
                · let x := cwShift 1 v₃
                  have hx_3v : InStrictArc v₃ v x := by
                    rw [inStrictArc_iff, cwDist_cwShift_self v₃ (by omega)]; omega
                  have hmem : x ∈ P ∩ strictArc v₃ v := Finset.mem_inter.mpr
                    ⟨mem_cwArc_of_inStrictArc (inStrictArc_trans_right hv3_arc hx_3v),
                     mem_strictArc.mpr hx_3v⟩
                  rw [hR] at hmem; exact Finset.notMem_empty _ hmem
              have hv_arc_3u : InStrictArc v₃ u v :=
                inStrictArc_of_sum_lt h3v_pos hvu_pos (by omega)
              have hk1 : IsValidKey w (u, v₃, some v) :=
                ⟨(inStrictArc_ne_left hv3_arc).symm, hv_arc_3u, hvu_lt, (hbr.2 v₃ hv3_arc).2,
                  fun x hx ↦
                    let hx_uv := inStrictArc_trans_left hv3_arc hx
                    ⟨(hbr.2 x hx_uv).1, hv3_min x hx_uv (inStrictArc_ne_right hx)⟩⟩
              have hk2 : IsValidKey w (v₃, v, none) := isBridge_iff.mpr ⟨hd_3v, fun x hx ↦
                let hx_uv := inStrictArc_trans_right hv3_arc hx
                ⟨hv3_min x hx_uv (inStrictArc_ne_left hx), (hbr.2 x hx_uv).2⟩⟩
              have hm1 : keyMeasure (u, v₃, some v) < keyMeasure (u, v, none) := by
                simp only [keyMeasure]; omega
              have hm2 : keyMeasure (v₃, v, none) < keyMeasure (u, v, none) := by
                simp only [keyMeasure]; omega
              have hih1 := ih (u, v₃, some v) D hk1 (by omega) hD
              set r1 := solveKey f w S fuel (u, v₃, some v) D
              have hih2 := ih (v₃, v, none) r1.ret.2 hk2 (by omega) hih1.2.1
              set r2 := solveKey f w S fuel (v₃, v, none) r1.ret.2
              have hD2_none : r2.ret.2 (u, v, none) = none := by
                by_contra hne
                by_cases hD1 : r1.ret.2 (u, v, none) = none
                · have := hih2.2.2.2.1 _ hD1 hne; omega
                · have := hih1.2.2.2.1 _ hDk hD1; omega
              have hbst :=
                bstBranches_caseB1 w P hPcard hr0.symm hr1.symm hr2.symm hadj_vu hnot_adj_v3
              rw [hiv, hi3] at hbst
              have heq_opt := eq_of_bstBranches_one hf hw P hPcard hbst
              set val := r1.ret.1 + r2.ret.1
              have hval_eq : val = subOptWeight f w P (isValidKey_card_ge3 hk) := by
                have h1 : P ∩ cwArc v v₃ = subpolyOfKey (u, v₃, some v) :=
                  cwArc_inter_cwArc_wrap_left hv3_arc
                have h2 : P ∩ cwArc v₃ v = subpolyOfKey (v₃, v, none) :=
                  cwArc_inter_cwArc_right hv3_arc
                rw [← heq_opt]
                simp only [val, branchWeight_pair, h1, h2,
                  subOptWeight0_eq f w (isValidKey_card_ge3 hk1),
                  subOptWeight0_eq f w (isValidKey_card_ge3 hk2), hih1.1, hih2.1]
              have hret_eq : (solveKey f w S (fuel + 1) (u, v, none) D).ret =
                  (val, fun x ↦ if x = (u, v, none) then some val else r2.ret.2 x) := by
                simp only [solveKey, hd2, ↓reduceIte, TimeM.ret_bind, TimeM.ret_pure, hDk,
                  hv3_getD, huv_lt, hv3_prv]
                rfl
              have htime_eq : (solveKey f w S (fuel + 1) (u, v, none) D).time =
                  3 + r1.time + r2.time := by
                simp only [solveKey, hd2, ↓reduceIte, TimeM.time_bind, TimeM.time_tick,
                  TimeM.time_pure, hDk, hv3_getD, huv_lt, hv3_prv, add_zero]
                dsimp only [r1, r2]; omega
              refine ⟨by rw [hret_eq]; exact hval_eq, ?_, ?_, ?_, ?_⟩
              · rw [hret_eq]; intro k' v' hk'
                by_cases heqk : k' = (u, v, none)
                · subst heqk; simp only [↓reduceIte, Option.some.injEq] at hk'
                  exact ⟨isValidKey_card_ge3 hk, hk'.symm.trans hval_eq⟩
                · simp only [heqk, ↓reduceIte] at hk'; exact hih2.2.1 k' v' hk'
              · rw [hret_eq]; intro k' v' hD'
                have hne : k' ≠ (u, v, none) := fun h ↦ by rw [h, hDk] at hD'; simp at hD'
                simp only [hne, ↓reduceIte]
                exact hih2.2.2.1 k' v' (hih1.2.2.1 k' v' hD')
              · rw [hret_eq]; intro k' hD' hne'
                by_cases heqk : k' = (u, v, none)
                · subst heqk; exact le_rfl
                · simp only [heqk, ↓reduceIte] at hne'
                  by_cases hD1 : r1.ret.2 k' = none
                  · exact le_trans (hih2.2.2.2.1 k' hD1 hne') hm2.le
                  · exact le_trans (hih1.2.2.2.1 k' hD' hD1) hm1.le
              · have hpot : unsolvedCount w (solveKey f w S (fuel + 1) (u, v, none) D).ret.2 + 1 =
                    unsolvedCount w r2.ret.2 := by
                  rw [hret_eq]; exact unsolvedCount_update_lt hck hD2_none val
                have ht1 : r1.time + 12 * unsolvedCount w r1.ret.2 ≤ 2 + 12 * unsolvedCount w D :=
                  hih1.2.2.2.2
                have ht2 : r2.time + 12 * unsolvedCount w r2.ret.2 ≤
                    2 + 12 * unsolvedCount w r1.ret.2 := hih2.2.2.2.2
                rw [htime_eq]; omega
    · -- Case 2: Apex key `(u, v, some z)`.
      rcases hk with ⟨huv_ne, hz_arc, hzu, hzv, hmin⟩
      have hz_not : z ∉ cwArc u v := not_mem_cwArc_of_inStrictArc huv_ne hz_arc
      have huv_pos : 0 < cwDist u v := Nat.pos_of_ne_zero fun h ↦ huv_ne (cwDist_eq_zero_iff.mp h)
      by_cases hd1 : cwDist u v = 1
      · -- Base triangle `{z, u, v}`.
        have hPeq : insert z (cwArc u v) = {z, u, v} := by
          ext x; simp only [Finset.mem_insert, Finset.mem_singleton, mem_cwArc]
          constructor
          · rintro (rfl | hx)
            · exact Or.inl rfl
            · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hd1 ▸ hx) with h0 | h1
              · exact Or.inr (Or.inl (cwDist_eq_zero_iff.mp h0).symm)
              · exact Or.inr (Or.inr (by rw [← cwShift_cwDist u x, h1, ← hd1, cwShift_cwDist]))
          · rintro (rfl | rfl | rfl)
            · exact Or.inl rfl
            · exact Or.inr (by rw [cwDist_self]; exact Nat.zero_le _)
            · exact Or.inr le_rfl
        simp only [solveKey, hd1, ↓reduceIte, TimeM.ret_bind, TimeM.ret_pure,
          TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero]
        refine ⟨?_, hD, fun _ _ h ↦ h, fun _ h1 h2 ↦ absurd h1 h2, by omega⟩
        exact (subOptWeight_triple f w (isValidKey_card_ge3 (k := (u, v, some z))
          ⟨huv_ne, hz_arc, hzu, hzv, hmin⟩) hPeq).symm
      · -- Non-triangle apex cone (`cwDist u v ≥ 2`, card ≥ 4).
        have hd2 : 2 ≤ cwDist u v := by omega
        have hbr : IsBridge w u v := isBridge_iff.mpr ⟨hd2, hmin⟩
        have hcard4 : 4 ≤ (subpolyOfKey (u, v, some z)).card := by
          simp only [subpolyOfKey, Finset.card_insert_of_notMem hz_not, card_cwArc]; omega
        have hck : IsConeKey w (u, v, some z) := ⟨⟨huv_ne, hz_arc, hzu, hzv, hmin⟩, hcard4⟩
        let c : Cone w := coneOfConeKey hck
        have hc_sub : c.subpolygon = insert z (cwArc u v) := coneOfConeKey_subpolygon hck
        cases hDk : D (u, v, some z) with
        | some val =>
          obtain ⟨h3, rfl⟩ := hD (u, v, some z) val hDk
          simp only [solveKey, hd1, hDk, ↓reduceIte, TimeM.ret_bind, TimeM.ret_pure,
            TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero]
          exact ⟨trivial, hD, fun _ _ h ↦ h, fun _ h1 h2 ↦ absurd h1 h2, by omega⟩
        | none =>
          have hc4 : 4 ≤ c.subpolygon.card := hc_sub.symm ▸ hcard4
          have hS4 : S u v = some (subEmb c.subpolygon
              (rankVert (subWeight w c.subpolygon) ⟨3, by omega⟩)) :=
            step3_apex_fourth hw hS_spec c rfl hc4
          obtain ⟨v₄, hv4_S, hv4_arc, hv4_min⟩ := hS_spec.of_isBridge hbr
          have hv4_getD : (S u v).getD u = v₄ := by rw [hv4_S]; rfl
          set P := insert z (cwArc u v)
          have hPcard : 4 ≤ P.card := hcard4
          have hv4_eq_rank : subEmb P (rankVert (subWeight w P) ⟨3, by omega⟩) = v₄ := by
            have h1 : S u v = some (subEmb P (rankVert (subWeight w P) ⟨3, by omega⟩)) := by
              rw [hS4, subEmb_rankVert_congr w hc_sub 3 (by omega)]
            rw [hv4_S] at h1; exact (Option.some.inj h1).symm
          have h1 := cwDist_add_of_inStrictArc hv4_arc
          have h2 := cwDist_add_of_inStrictArc hz_arc
          have h3 := cwDist_add_symm huv_ne
          have h4v_pos : 0 < cwDist v₄ v :=
            Nat.pos_of_ne_zero fun h ↦ (inStrictArc_ne_right hv4_arc) (cwDist_eq_zero_iff.mp h)
          have hzu_pos : 0 < cwDist z u :=
            Nat.pos_of_ne_zero fun h ↦ (inStrictArc_ne_right hz_arc) (cwDist_eq_zero_iff.mp h)
          have hu4_pos := (inStrictArc_iff.mp hv4_arc).1
          have hvz_pos := (inStrictArc_iff.mp hz_arc).1
          have hd4z : cwDist v₄ z = cwDist v₄ v + cwDist v z := cwDist_add_of_sum_lt (by omega)
          have hd4u : cwDist v₄ u = cwDist v₄ v + cwDist v u := cwDist_add_of_sum_lt (by omega)
          have hdv4 : cwDist v v₄ = cwDist v u + cwDist u v₄ := cwDist_add_of_sum_lt (by omega)
          have hdz4 : cwDist z v₄ = cwDist z u + cwDist u v₄ := cwDist_add_of_sum_lt (by omega)
          have hz_in_4u : InStrictArc v₄ u z := inStrictArc_iff.mpr ⟨by omega, by omega⟩
          have hz_in_v4 : InStrictArc v v₄ z := inStrictArc_iff.mpr ⟨by omega, by omega⟩
          have hu_in_z4 : InStrictArc z v₄ u := inStrictArc_iff.mpr ⟨by omega, by omega⟩
          have hv_in_4z : InStrictArc v₄ z v := inStrictArc_iff.mpr ⟨by omega, by omega⟩
          -- Validity of the 3 child keys: `(u, v, none)`, `(u, v₄, some z)`, `(v₄, v, some z)`.
          have hk1 : IsValidKey w (u, v, none) := hbr
          have hk2 : IsValidKey w (u, v₄, some z) :=
            ⟨(inStrictArc_ne_left hv4_arc).symm, hz_in_4u, hzu,
              lt_trans hzu (hmin v₄ hv4_arc).1, fun x hx ↦
                let hx_uv := inStrictArc_trans_left hv4_arc hx
                ⟨(hmin x hx_uv).1, hv4_min x hx_uv (inStrictArc_ne_right hx)⟩⟩
          have hk3 : IsValidKey w (v₄, v, some z) :=
            ⟨inStrictArc_ne_right hv4_arc, hz_in_v4,
              lt_trans hzu (hmin v₄ hv4_arc).1, hzv, fun x hx ↦
                let hx_uv := inStrictArc_trans_right hv4_arc hx
                ⟨hv4_min x hx_uv (inStrictArc_ne_left hx), (hmin x hx_uv).2⟩⟩
          have hm1 : keyMeasure (u, v, none) < keyMeasure (u, v, some z) := by
            simp only [keyMeasure]; omega
          have hm2 : keyMeasure (u, v₄, some z) < keyMeasure (u, v, some z) := by
            simp only [keyMeasure]; omega
          have hm3 : keyMeasure (v₄, v, some z) < keyMeasure (u, v, some z) := by
            simp only [keyMeasure]; omega
          have hih1 := ih (u, v, none) D hk1 (by omega) hD
          set r1 := solveKey f w S fuel (u, v, none) D
          have hih2 := ih (u, v₄, some z) r1.ret.2 hk2 (by omega) hih1.2.1
          set r2 := solveKey f w S fuel (u, v₄, some z) r1.ret.2
          have hih3 := ih (v₄, v, some z) r2.ret.2 hk3 (by omega) hih2.2.1
          set r3 := solveKey f w S fuel (v₄, v, some z) r2.ret.2
          have hD3_none : r3.ret.2 (u, v, some z) = none := by
            by_contra hne
            by_cases hD2 : r2.ret.2 (u, v, some z) = none
            · have := hih3.2.2.2.1 _ hD2 hne; omega
            · by_cases hD1 : r1.ret.2 (u, v, some z) = none
              · have := hih2.2.2.2.1 _ hD1 hD2; omega
              · have := hih1.2.2.2.1 _ hDk hD1; omega
          -- Match `bstBranches_caseA` on `P = insert z (cwArc u v)`.
          have hwP : Function.Injective (subWeight w P) := subWeight_injective hw P
          have hz_mem : z ∈ P := Finset.mem_insert_self z (cwArc u v)
          have hu_mem : u ∈ P := Finset.mem_insert_of_mem
            (by rw [mem_cwArc, cwDist_self]; exact Nat.zero_le _)
          have hv_mem : v ∈ P := Finset.mem_insert_of_mem (by rw [mem_cwArc])
          obtain ⟨iz, hiz⟩ := subEmb_surj hz_mem
          obtain ⟨iu, hiu⟩ := subEmb_surj hu_mem
          obtain ⟨iv, hiv⟩ := subEmb_surj hv_mem
          have h_other : ∀ y ∈ P, y ≠ z → y ≠ u → y ≠ v → InStrictArc u v y :=
            fun y hy hyz hyu hyv ↦
              inStrictArc_of_mem_cwArc_ne ((Finset.mem_insert.mp hy).resolve_left hyz) hyu hyv
          have hr0 : rankVert (subWeight w P) ⟨0, by omega⟩ = iz :=
            rankVert_zero_eq_of_isMin (by omega) hwP (isMinVert_iff.mpr fun i hi ↦ by
              simp only [subWeight_apply, hiz]
              have hne_z : subEmb P i ≠ z := fun h ↦ hi ((subEmb P).injective (h.trans hiz.symm))
              by_cases hyu : subEmb P i = u
              · rwa [hyu]
              · by_cases hyv : subEmb P i = v
                · rwa [hyv]
                · exact lt_trans hzu (hmin _ (h_other _ (subEmb_mem P i) hne_z hyu hyv)).1)
          have hadj_zu : IsBoundaryAdj iz iu := by
            have hne : iz ≠ iu := fun h ↦ hz_not (by
              have : z = u := by rw [← hiz, h, hiu]
              rw [this, mem_cwArc, cwDist_self]; exact Nat.zero_le _)
            rw [isBoundaryAdj_subEmb_iff P iz iu hne, hiz, hiu]
            left; ext x
            simp only [Finset.mem_inter, mem_strictArc, Finset.notMem_empty, iff_false, not_and]
            intro hxP hx_arc; rcases Finset.mem_insert.mp hxP with rfl | hcw
            · exact inStrictArc_ne_left hx_arc rfl
            · exact not_inStrictArc_of_mem_cwArc huv_ne hcw (inStrictArc_trans_right hz_arc hx_arc)
          have hadj_zv : IsBoundaryAdj iz iv := by
            have hne : iz ≠ iv := fun h ↦ hz_not (by
              have : z = v := by rw [← hiz, h, hiv]
              rw [this, mem_cwArc])
            rw [isBoundaryAdj_subEmb_iff P iz iv hne, hiz, hiv]
            right; ext x
            simp only [Finset.mem_inter, mem_strictArc, Finset.notMem_empty, iff_false, not_and]
            intro hxP hx_arc; rcases Finset.mem_insert.mp hxP with rfl | hcw
            · exact inStrictArc_ne_right hx_arc rfl
            · exact not_inStrictArc_of_mem_cwArc huv_ne hcw (inStrictArc_trans_left hz_arc hx_arc)
          have h_uv_inter : P ∩ cwArc u v = cwArc u v := by
            ext x; simp only [P, Finset.mem_inter, Finset.mem_insert, and_iff_right_iff_imp]
            exact Or.inr
          have h_vu_inter : P ∩ cwArc v u = {z, u, v} := by
            ext x; simp only [P, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | h1x, h2x⟩
              · exact Or.inl rfl
              · by_cases hxu : x = u
                · exact Or.inr (Or.inl hxu)
                · by_cases hxv : x = v
                  · exact Or.inr (Or.inr hxv)
                  · exfalso; exact not_inStrictArc_of_mem_cwArc huv_ne.symm h2x
                      (inStrictArc_of_mem_cwArc_ne h1x hxu hxv)
            · rintro (rfl | rfl | rfl)
              · exact ⟨Or.inl rfl, mem_cwArc_of_inStrictArc hz_arc⟩
              · exact ⟨Or.inr (by rw [mem_cwArc, cwDist_self]; exact Nat.zero_le _),
                by rw [mem_cwArc]⟩
              · exact ⟨Or.inr (by rw [mem_cwArc]),
                  by rw [mem_cwArc, cwDist_self]; exact Nat.zero_le _⟩
          have htri_card : 3 ≤ ({z, u, v} : Finset (Fin n)).card := by
            have hzu_ne : z ≠ u := fun h ↦ hz_not (by
              rw [h, mem_cwArc, cwDist_self]; exact Nat.zero_le _)
            have hzv_ne : z ≠ v := fun h ↦ hz_not (by rw [h, mem_cwArc])
            rw [Finset.card_insert_of_notMem (by simp [hzu_ne, hzv_ne]),
              Finset.card_insert_of_notMem (by simp [huv_ne]), Finset.card_singleton]
          have h_z4_eq : P ∩ cwArc z v₄ = subpolyOfKey (u, v₄, some z) := by
            ext x; simp only [P, subpolyOfKey, Finset.mem_inter, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | h1x, h2x⟩
              · exact Or.inl rfl
              · right
                rcases mem_cwArc_or_mem_cwArc_of_inStrictArc hv4_arc h1x with hL | hR
                · exact hL
                · by_cases hx4 : x = v₄
                  · rw [hx4, mem_cwArc]
                  · exfalso
                    have hx_in : InStrictArc v₄ z x := by
                      by_cases hxv : x = v
                      · rwa [hxv]
                      · exact inStrictArc_trans_left hv_in_4z
                          (inStrictArc_of_mem_cwArc_ne hR hx4 hxv)
                    exact not_inStrictArc_of_mem_cwArc (inStrictArc_ne_left hz_in_4u) h2x hx_in
            · rintro (rfl | hx)
              · exact ⟨Or.inl rfl, by rw [mem_cwArc, cwDist_self]; exact Nat.zero_le _⟩
              · exact ⟨Or.inr (Finset.mem_inter.mp ((cwArc_inter_cwArc_left hv4_arc).symm ▸ hx)).1,
                  (Finset.mem_inter.mp ((cwArc_inter_cwArc_right hu_in_z4).symm ▸ hx)).1⟩
          have h_4z_eq : P ∩ cwArc v₄ z = subpolyOfKey (v₄, v, some z) := by
            ext x; simp only [P, subpolyOfKey, Finset.mem_inter, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | h1x, h2x⟩
              · exact Or.inl rfl
              · right
                rcases mem_cwArc_or_mem_cwArc_of_inStrictArc hv4_arc h1x with hL | hR
                · by_cases hx4 : x = v₄
                  · rw [hx4, mem_cwArc, cwDist_self]; exact Nat.zero_le _
                  · exfalso
                    have hx_in : InStrictArc z v₄ x := by
                      by_cases hxu : x = u
                      · rwa [hxu]
                      · exact inStrictArc_trans_right hu_in_z4
                          (inStrictArc_of_mem_cwArc_ne hL hxu hx4)
                    exact not_inStrictArc_of_mem_cwArc (inStrictArc_ne_left hz_in_4u).symm h2x hx_in
                · exact hR
            · rintro (rfl | hx)
              · exact ⟨Or.inl rfl, by rw [mem_cwArc]⟩
              · exact ⟨Or.inr (Finset.mem_inter.mp ((cwArc_inter_cwArc_right hv4_arc).symm ▸ hx)).1,
                  (Finset.mem_inter.mp ((cwArc_inter_cwArc_left hv_in_4z).symm ▸ hx)).1⟩
          have hval_eq : min (f.val (w z) (w u) (w v) + r1.ret.1) (r2.ret.1 + r3.ret.1) =
              subOptWeight f w P (isValidKey_card_ge3 (k :=
                (u, v, some z)) ⟨huv_ne, hz_arc, hzu, hzv, hmin⟩) := by
            have hb2_eq : r2.ret.1 + r3.ret.1 =
                branchWeight f w [P ∩ cwArc z v₄, P ∩ cwArc v₄ z] := by
              simp only [branchWeight_pair, h_z4_eq, h_4z_eq,
                subOptWeight0_eq f w (isValidKey_card_ge3 hk2),
                subOptWeight0_eq f w (isValidKey_card_ge3 hk3), hih2.1, hih3.1]
            rcases lt_or_gt_of_ne (hw.ne huv_ne) with huv | hvu
            · have hr1 : rankVert (subWeight w P) ⟨1, by omega⟩ = iu :=
                rankVert_one_eq_of_isSecond (by omega) hwP hr0 (isSecondMinVert_iff.mpr
                  ⟨fun h ↦ hz_not (by
                    have : u = z := by rw [← hiu, h, hiz]
                    rw [← this, mem_cwArc, cwDist_self]; exact Nat.zero_le _),
                   fun i hi1 hi2 ↦ by
                    simp only [subWeight_apply, hiu]
                    have hne_z : subEmb P i ≠ z :=
                      fun h ↦ hi1 ((subEmb P).injective (h.trans hiz.symm))
                    have hne_u : subEmb P i ≠ u :=
                      fun h ↦ hi2 ((subEmb P).injective (h.trans hiu.symm))
                    by_cases hyv : subEmb P i = v
                    · rwa [hyv]
                    · exact (hmin _ (h_other _ (subEmb_mem P i) hne_z hne_u hyv)).1⟩)
              have hr2 : rankVert (subWeight w P) ⟨2, by omega⟩ = iv :=
                rankVert_two_eq_of_isThird (by omega) hwP hr0 hr1 (isThirdMinVert_iff.mpr
                  ⟨fun h ↦ hz_not (by
                    have : v = z := by rw [← hiv, h, hiz]
                    rw [← this, mem_cwArc]),
                   fun h ↦ huv_ne (by rw [← hiu, ← hiv, h]), fun i hi1 hi2 hi3 ↦ by
                    simp only [subWeight_apply, hiv]
                    have hne_z : subEmb P i ≠ z :=
                      fun h ↦ hi1 ((subEmb P).injective (h.trans hiz.symm))
                    have hne_u : subEmb P i ≠ u :=
                      fun h ↦ hi2 ((subEmb P).injective (h.trans hiu.symm))
                    have hne_v : subEmb P i ≠ v :=
                      fun h ↦ hi3 ((subEmb P).injective (h.trans hiv.symm))
                    exact (hmin _ (h_other _ (subEmb_mem P i) hne_z hne_u hne_v)).2⟩)
              have hbst :=
                bstBranches_caseA w P hPcard hr0.symm hr1.symm hr2.symm rfl hadj_zu hadj_zv
              rw [hiz, hiu, hiv, hv4_eq_rank] at hbst
              have hmin_eq := min_eq_of_bstBranches_two hf hw P hPcard hbst
              have hb1_eq : f.val (w z) (w u) (w v) + r1.ret.1 =
                  branchWeight f w [P ∩ cwArc u v, P ∩ cwArc v u] := by
                rw [branchWeight_pair, h_uv_inter, h_vu_inter, ← subpolyOfKey_none,
                  subOptWeight0_eq f w (isValidKey_card_ge3 hk1),
                  subOptWeight0_eq f w htri_card, subOptWeight_triple f w htri_card rfl, hih1.1,
                  add_comm]
              rw [hb1_eq, hb2_eq, hmin_eq]
            · have hr1 : rankVert (subWeight w P) ⟨1, by omega⟩ = iv :=
                rankVert_one_eq_of_isSecond (by omega) hwP hr0 (isSecondMinVert_iff.mpr
                  ⟨fun h ↦ hz_not (by
                    have : v = z := by rw [← hiv, h, hiz]
                    rw [← this, mem_cwArc]), fun i hi1 hi2 ↦ by
                    simp only [subWeight_apply, hiv]
                    have hne_z : subEmb P i ≠ z :=
                      fun h ↦ hi1 ((subEmb P).injective (h.trans hiz.symm))
                    have hne_v : subEmb P i ≠ v :=
                      fun h ↦ hi2 ((subEmb P).injective (h.trans hiv.symm))
                    by_cases hyu : subEmb P i = u
                    · rwa [hyu]
                    · exact (hmin _ (h_other _ (subEmb_mem P i) hne_z hyu hne_v)).2⟩)
              have hr2 : rankVert (subWeight w P) ⟨2, by omega⟩ = iu :=
                rankVert_two_eq_of_isThird (by omega) hwP hr0 hr1 (isThirdMinVert_iff.mpr
                  ⟨fun h ↦ hz_not (by
                    have : u = z := by rw [← hiu, h, hiz]
                    rw [← this, mem_cwArc, cwDist_self]; exact Nat.zero_le _),
                   fun h ↦ huv_ne (by rw [← hiu, ← hiv, h]), fun i hi1 hi2 hi3 ↦ by
                    simp only [subWeight_apply, hiu]
                    have hne_z : subEmb P i ≠ z :=
                      fun h ↦ hi1 ((subEmb P).injective (h.trans hiz.symm))
                    have hne_v : subEmb P i ≠ v :=
                      fun h ↦ hi2 ((subEmb P).injective (h.trans hiv.symm))
                    have hne_u : subEmb P i ≠ u :=
                      fun h ↦ hi3 ((subEmb P).injective (h.trans hiu.symm))
                    exact (hmin _ (h_other _ (subEmb_mem P i) hne_z hne_u hne_v)).1⟩)
              have hbst :=
                bstBranches_caseA w P hPcard hr0.symm hr1.symm hr2.symm rfl hadj_zv hadj_zu
              rw [hiz, hiu, hiv, hv4_eq_rank] at hbst
              have hmin_eq := min_eq_of_bstBranches_two hf hw P hPcard hbst
              have hb1_eq : f.val (w z) (w u) (w v) + r1.ret.1 =
                  branchWeight f w [P ∩ cwArc v u, P ∩ cwArc u v] := by
                rw [branchWeight_pair, h_uv_inter, h_vu_inter, ← subpolyOfKey_none,
                  subOptWeight0_eq f w (isValidKey_card_ge3 hk1),
                  subOptWeight0_eq f w htri_card, subOptWeight_triple f w htri_card rfl, hih1.1]
              rw [hb1_eq, hb2_eq, hmin_eq]
          set val := min (f.val (w z) (w u) (w v) + r1.ret.1) (r2.ret.1 + r3.ret.1)
          have hret_eq : (solveKey f w S (fuel + 1) (u, v, some z) D).ret =
              (val, fun x ↦ if x = (u, v, some z) then some val else r3.ret.2 x) := by
            simp only [solveKey, hd1, ↓reduceIte, TimeM.ret_bind, TimeM.ret_pure, hDk, hv4_getD]
            rfl
          have htime_eq : (solveKey f w S (fuel + 1) (u, v, some z) D).time =
              3 + r1.time + r2.time + r3.time := by
            simp only [solveKey, hd1, ↓reduceIte, TimeM.time_bind, TimeM.time_tick,
              TimeM.time_pure, hDk, hv4_getD, add_zero]
            dsimp only [r1, r2, r3]; omega
          refine ⟨by rw [hret_eq]; exact hval_eq, ?_, ?_, ?_, ?_⟩
          · rw [hret_eq]; intro k' v' hk'
            by_cases heqk : k' = (u, v, some z)
            · subst heqk; simp only [↓reduceIte, Option.some.injEq] at hk'
              exact ⟨isValidKey_card_ge3 (k := (u, v, some z)) ⟨huv_ne, hz_arc, hzu, hzv, hmin⟩,
                hk'.symm.trans hval_eq⟩
            · simp only [heqk, ↓reduceIte] at hk'; exact hih3.2.1 k' v' hk'
          · rw [hret_eq]; intro k' v' hD'
            have hne : k' ≠ (u, v, some z) := fun h ↦ by rw [h, hDk] at hD'; simp at hD'
            simp only [hne, ↓reduceIte]
            exact hih3.2.2.1 k' v' (hih2.2.2.1 k' v' (hih1.2.2.1 k' v' hD'))
          · rw [hret_eq]; intro k' hD' hne'
            by_cases heqk : k' = (u, v, some z)
            · subst heqk; exact le_rfl
            · simp only [heqk, ↓reduceIte] at hne'
              by_cases hD2 : r2.ret.2 k' = none
              · exact le_trans (hih3.2.2.2.1 k' hD2 hne') hm3.le
              · by_cases hD1 : r1.ret.2 k' = none
                · exact le_trans (hih2.2.2.2.1 k' hD1 hD2) hm2.le
                · exact le_trans (hih1.2.2.2.1 k' hD' hD1) hm1.le
          · have hpot : unsolvedCount w (solveKey f w S (fuel + 1) (u, v, some z) D).ret.2 + 1 =
                unsolvedCount w r3.ret.2 := by
              rw [hret_eq]; exact unsolvedCount_update_lt hck hD3_none val
            have ht1 : r1.time + 12 * unsolvedCount w r1.ret.2 ≤ 2 + 12 * unsolvedCount w D :=
              hih1.2.2.2.2
            have ht2 : r2.time + 12 * unsolvedCount w r2.ret.2 ≤
                2 + 12 * unsolvedCount w r1.ret.2 := hih2.2.2.2.2
            have ht3 : r3.time + 12 * unsolvedCount w r3.ret.2 ≤
                2 + 12 * unsolvedCount w r2.ret.2 := hih3.2.2.2.2
            rw [htime_eq]; omega


end Papers.arxiv_2104_01777

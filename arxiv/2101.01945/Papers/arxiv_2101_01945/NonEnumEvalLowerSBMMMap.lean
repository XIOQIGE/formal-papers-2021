module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katrin Casel, Markus L. Schmid,
   "Fine-Grained Complexity of Regular Path Queries", arXiv:2101.01945,
   https://arxiv.org/abs/2101.01945, DOI: https://doi.org/10.46298/lmcs-19(4:15)2023. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_01945.NonEnumEvalLowerPrep

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 5.2 (Sparse `SBMM → RPQ-Eval` Active-Vertex Compression & Preprocessing Kernel)

Constructs the compressed three-layer graph database `sbmmDB I` for an `SBMMInst I` using
zero-initialized RAM lookup tables in `O(|listA| + |listB|)` time (independent of matrix
dimension `n`):
- `SBMMMap` & `sbmmMap`: exact pure model of the two-pass active-vertex ID assignment.
- `sbmmDB`: compressed `AdjGraphDB (Fin 1)` with `|V| ≤ 2(|listA| + |listB|)` and
  `|E| = |listA| + |listB|`.
- `sbmmDB_rpqEvalNat`: exact bijection between `(sbmmDB I).rpqEvalNat qTwoA` and `I.prodSet`.
- `sbmmPrep` & `sbmmPrep_spec`: 5-pass Word-RAM construction of `encodeDBQuery (sbmmDB I, qTwoA)`
  in `O(|listA| + |listB|)` time while preserving `orig` in bank `23`.
-/

namespace Papers.arxiv_2101_01945

public section

/-! ### 1. Pure Active-Vertex Compression Map `SBMMMap` -/

/-- State of the two-pass active-vertex compression tables (`id0`, `id1`, `id2`, `orig`, plus ghost
`layer ∈ {0, 1, 2}`). -/
structure SBMMMap where
  /-- Number of distinct active vertices assigned so far. -/
  numV : ℕ
  /-- Layer-0 lookup: `0` if unseen, else `vid + 1`. -/
  id0 : ℕ → ℕ
  /-- Layer-1 lookup: `0` if unseen, else `vid + 1`. -/
  id1 : ℕ → ℕ
  /-- Layer-2 lookup: `0` if unseen, else `vid + 1`. -/
  id2 : ℕ → ℕ
  /-- Reverse map from compressed vertex ID `vid < numV` to original coordinate `< n`. -/
  orig : ℕ → ℕ
  /-- Ghost layer tag (`0`, `1`, or `2`) for each assigned vertex `vid < numV`. -/
  layer : ℕ → ℕ

namespace SBMMMap

/-- Empty initial compression state. -/
@[expose] def empty : SBMMMap where
  numV := 0
  id0 := fun _ ↦ 0
  id1 := fun _ ↦ 0
  id2 := fun _ ↦ 0
  orig := fun _ ↦ 0
  layer := fun _ ↦ 0

theorem empty_eq :
    empty =
      { numV := 0
        id0 := fun _ ↦ 0
        id1 := fun _ ↦ 0
        id2 := fun _ ↦ 0
        orig := fun _ ↦ 0
        layer := fun _ ↦ 0 } := rfl

/-- Register layer-0 coordinate `i` if not yet assigned. -/
@[expose] def add0 (m : SBMMMap) (i : ℕ) : SBMMMap :=
  if m.id0 i = 0 then
    { numV := m.numV + 1
      id0 := Function.update m.id0 i (m.numV + 1)
      id1 := m.id1
      id2 := m.id2
      orig := Function.update m.orig m.numV i
      layer := Function.update m.layer m.numV 0 }
  else m

theorem add0_eq (m : SBMMMap) (i : ℕ) :
    add0 m i =
      if m.id0 i = 0 then
          { numV := m.numV + 1
            id0 := Function.update m.id0 i (m.numV + 1)
            id1 := m.id1
            id2 := m.id2
            orig := Function.update m.orig m.numV i
            layer := Function.update m.layer m.numV 0 }
        else m := rfl

/-- Register layer-1 coordinate `k` if not yet assigned. -/
@[expose] def add1 (m : SBMMMap) (k : ℕ) : SBMMMap :=
  if m.id1 k = 0 then
    { numV := m.numV + 1
      id0 := m.id0
      id1 := Function.update m.id1 k (m.numV + 1)
      id2 := m.id2
      orig := Function.update m.orig m.numV k
      layer := Function.update m.layer m.numV 1 }
  else m

theorem add1_eq (m : SBMMMap) (k : ℕ) :
    add1 m k =
      if m.id1 k = 0 then
          { numV := m.numV + 1
            id0 := m.id0
            id1 := Function.update m.id1 k (m.numV + 1)
            id2 := m.id2
            orig := Function.update m.orig m.numV k
            layer := Function.update m.layer m.numV 1 }
        else m := rfl

/-- Register layer-2 coordinate `j` if not yet assigned. -/
@[expose] def add2 (m : SBMMMap) (j : ℕ) : SBMMMap :=
  if m.id2 j = 0 then
    { numV := m.numV + 1
      id0 := m.id0
      id1 := m.id1
      id2 := Function.update m.id2 j (m.numV + 1)
      orig := Function.update m.orig m.numV j
      layer := Function.update m.layer m.numV 2 }
  else m

theorem add2_eq (m : SBMMMap) (j : ℕ) :
    add2 m j =
      if m.id2 j = 0 then
          { numV := m.numV + 1
            id0 := m.id0
            id1 := m.id1
            id2 := Function.update m.id2 j (m.numV + 1)
            orig := Function.update m.orig m.numV j
            layer := Function.update m.layer m.numV 2 }
        else m := rfl

/-- Well-formedness invariant of `SBMMMap` for coordinates `< n`. -/
@[expose] def Wf (n : ℕ) (m : SBMMMap) : Prop :=
  (∀ i, m.id0 i ≤ m.numV) ∧
  (∀ k, m.id1 k ≤ m.numV) ∧
  (∀ j, m.id2 j ≤ m.numV) ∧
  (∀ v < m.numV, m.orig v < n) ∧
  (∀ v ≥ m.numV, m.orig v = 0) ∧
  (∀ i, m.id0 i ≠ 0 → m.orig (m.id0 i - 1) = i ∧ m.layer (m.id0 i - 1) = 0) ∧
  (∀ k, m.id1 k ≠ 0 → m.orig (m.id1 k - 1) = k ∧ m.layer (m.id1 k - 1) = 1) ∧
  (∀ j, m.id2 j ≠ 0 → m.orig (m.id2 j - 1) = j ∧ m.layer (m.id2 j - 1) = 2) ∧
  (∀ v < m.numV,
    (m.layer v = 0 ∧ m.id0 (m.orig v) = v + 1) ∨
    (m.layer v = 1 ∧ m.id1 (m.orig v) = v + 1) ∨
    (m.layer v = 2 ∧ m.id2 (m.orig v) = v + 1))

theorem wf_empty (n : ℕ) : empty.Wf n := by
  dsimp only [Wf, empty]
  refine ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl, fun _ ↦ le_rfl, fun _ h ↦ by omega, fun _ _ ↦ rfl,
    fun _ h ↦ absurd rfl h, fun _ h ↦ absurd rfl h, fun _ h ↦ absurd rfl h, fun _ h ↦ by omega⟩

theorem wf_add0 {n : ℕ} {m : SBMMMap} (hm : m.Wf n) {i : ℕ} (hi : i < n) :
    (m.add0 i).Wf n ∧ (m.add0 i).id0 i ≠ 0 ∧ (m.add0 i).numV ≤ m.numV + 1 ∧
    (∀ x, m.id0 x ≠ 0 → (m.add0 i).id0 x = m.id0 x) ∧
    (∀ x, (m.add0 i).id1 x = m.id1 x) ∧
    (∀ x, (m.add0 i).id2 x = m.id2 x) ∧
    (∀ v < m.numV, (m.add0 i).orig v = m.orig v ∧ (m.add0 i).layer v = m.layer v) := by
  rcases hm with ⟨h0le, h1le, h2le, horig, horig0, h0inv, h1inv, h2inv, hcov⟩
  dsimp only [add0]
  split_ifs with h0
  · dsimp only [Wf]
    refine ⟨⟨fun x ↦ by
        by_cases hx : x = i
        · subst hx; simp [Function.update]
        · simp only [Function.update, hx, ↓reduceDIte]; exact (h0le x).trans (by omega),
      fun k ↦ (h1le k).trans (by omega), fun j ↦ (h2le j).trans (by omega),
      fun v hv ↦ by
        by_cases hve : v = m.numV
        · subst hve; simp [hi]
        · simp [Function.update, hve, horig v (by omega)],
      fun v hv ↦ by simp [Function.update, show v ≠ m.numV by omega, horig0 v (by omega)],
      fun x hx ↦ by
        by_cases hxi : x = i
        · subst hxi; simp
        · simp only [Function.update, hxi, ↓reduceDIte] at hx ⊢
          have hlt : m.id0 x - 1 < m.numV := by have := h0le x; omega
          simp [show m.id0 x - 1 ≠ m.numV by omega, h0inv x hx],
      fun k hk ↦ by
        have hlt : m.id1 k - 1 < m.numV := by have := h1le k; omega
        simp [Function.update, show m.id1 k - 1 ≠ m.numV by omega, h1inv k hk],
      fun j hj ↦ by
        have hlt : m.id2 j - 1 < m.numV := by have := h2le j; omega
        simp [Function.update, show m.id2 j - 1 ≠ m.numV by omega, h2inv j hj],
      fun v hv ↦ by
        by_cases hve : v = m.numV
        · subst hve; left; simp
        · have hvlt : v < m.numV := by omega
          simp only [Function.update, hve, ↓reduceDIte]
          rcases hcov v hvlt with ⟨hl, hid⟩ | ⟨hl, hid⟩ | ⟨hl, hid⟩
          · left; refine ⟨hl, ?_⟩
            by_cases hoi : m.orig v = i
            · rw [hoi] at hid; omega
            · simp [hoi, hid]
          · right; left; exact ⟨hl, hid⟩
          · right; right; exact ⟨hl, hid⟩⟩,
      by simp, le_rfl,
      fun x hx ↦ by
        have hxi : x ≠ i := fun heq ↦ hx (heq ▸ h0)
        simp [Function.update, hxi],
      fun _ ↦ rfl, fun _ ↦ rfl,
      fun v hv ↦ by simp [Function.update, show v ≠ m.numV by omega]⟩
  · refine ⟨⟨h0le, h1le, h2le, horig, horig0, h0inv, h1inv, h2inv, hcov⟩, h0, by omega,
      fun _ _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ _ ↦ ⟨rfl, rfl⟩⟩

theorem wf_add1 {n : ℕ} {m : SBMMMap} (hm : m.Wf n) {k : ℕ} (hk : k < n) :
    (m.add1 k).Wf n ∧ (m.add1 k).id1 k ≠ 0 ∧ (m.add1 k).numV ≤ m.numV + 1 ∧
    (∀ x, (m.add1 k).id0 x = m.id0 x) ∧
    (∀ x, m.id1 x ≠ 0 → (m.add1 k).id1 x = m.id1 x) ∧
    (∀ x, (m.add1 k).id2 x = m.id2 x) ∧
    (∀ v < m.numV, (m.add1 k).orig v = m.orig v ∧ (m.add1 k).layer v = m.layer v) := by
  rcases hm with ⟨h0le, h1le, h2le, horig, horig0, h0inv, h1inv, h2inv, hcov⟩
  dsimp only [add1]
  split_ifs with h1
  · dsimp only [Wf]
    refine ⟨⟨fun i ↦ (h0le i).trans (by omega),
      fun x ↦ by
        by_cases hx : x = k
        · subst hx; simp [Function.update]
        · simp only [Function.update, hx, ↓reduceDIte]; exact (h1le x).trans (by omega),
      fun j ↦ (h2le j).trans (by omega),
      fun v hv ↦ by
        by_cases hve : v = m.numV
        · subst hve; simp [hk]
        · simp [Function.update, hve, horig v (by omega)],
      fun v hv ↦ by simp [Function.update, show v ≠ m.numV by omega, horig0 v (by omega)],
      fun i hi ↦ by
        have hlt : m.id0 i - 1 < m.numV := by have := h0le i; omega
        simp [Function.update, show m.id0 i - 1 ≠ m.numV by omega, h0inv i hi],
      fun x hx ↦ by
        by_cases hxk : x = k
        · subst hxk; simp
        · simp only [Function.update, hxk, ↓reduceDIte] at hx ⊢
          have hlt : m.id1 x - 1 < m.numV := by have := h1le x; omega
          simp [show m.id1 x - 1 ≠ m.numV by omega, h1inv x hx],
      fun j hj ↦ by
        have hlt : m.id2 j - 1 < m.numV := by have := h2le j; omega
        simp [Function.update, show m.id2 j - 1 ≠ m.numV by omega, h2inv j hj],
      fun v hv ↦ by
        by_cases hve : v = m.numV
        · subst hve; right; left; simp
        · have hvlt : v < m.numV := by omega
          simp only [Function.update, hve, ↓reduceDIte]
          rcases hcov v hvlt with ⟨hl, hid⟩ | ⟨hl, hid⟩ | ⟨hl, hid⟩
          · left; exact ⟨hl, hid⟩
          · right; left; refine ⟨hl, ?_⟩
            by_cases hok : m.orig v = k
            · rw [hok] at hid; omega
            · simp [hok, hid]
          · right; right; exact ⟨hl, hid⟩⟩,
      by simp, le_rfl, fun _ ↦ rfl,
      fun x hx ↦ by
        have hxk : x ≠ k := fun heq ↦ hx (heq ▸ h1)
        simp [Function.update, hxk],
      fun _ ↦ rfl,
      fun v hv ↦ by simp [Function.update, show v ≠ m.numV by omega]⟩
  · refine ⟨⟨h0le, h1le, h2le, horig, horig0, h0inv, h1inv, h2inv, hcov⟩, h1, by omega,
      fun _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ rfl, fun _ _ ↦ ⟨rfl, rfl⟩⟩

theorem wf_add2 {n : ℕ} {m : SBMMMap} (hm : m.Wf n) {j : ℕ} (hj : j < n) :
    (m.add2 j).Wf n ∧ (m.add2 j).id2 j ≠ 0 ∧ (m.add2 j).numV ≤ m.numV + 1 ∧
    (∀ x, (m.add2 j).id0 x = m.id0 x) ∧
    (∀ x, (m.add2 j).id1 x = m.id1 x) ∧
    (∀ x, m.id2 x ≠ 0 → (m.add2 j).id2 x = m.id2 x) ∧
    (∀ v < m.numV, (m.add2 j).orig v = m.orig v ∧ (m.add2 j).layer v = m.layer v) := by
  rcases hm with ⟨h0le, h1le, h2le, horig, horig0, h0inv, h1inv, h2inv, hcov⟩
  dsimp only [add2]
  split_ifs with h2
  · dsimp only [Wf]
    refine ⟨⟨fun i ↦ (h0le i).trans (by omega), fun k ↦ (h1le k).trans (by omega),
      fun x ↦ by
        by_cases hx : x = j
        · subst hx; simp [Function.update]
        · simp only [Function.update, hx, ↓reduceDIte]; exact (h2le x).trans (by omega),
      fun v hv ↦ by
        by_cases hve : v = m.numV
        · subst hve; simp [hj]
        · simp [Function.update, hve, horig v (by omega)],
      fun v hv ↦ by simp [Function.update, show v ≠ m.numV by omega, horig0 v (by omega)],
      fun i hi ↦ by
        have hlt : m.id0 i - 1 < m.numV := by have := h0le i; omega
        simp [Function.update, show m.id0 i - 1 ≠ m.numV by omega, h0inv i hi],
      fun k hk ↦ by
        have hlt : m.id1 k - 1 < m.numV := by have := h1le k; omega
        simp [Function.update, show m.id1 k - 1 ≠ m.numV by omega, h1inv k hk],
      fun x hx ↦ by
        by_cases hxj : x = j
        · subst hxj; simp
        · simp only [Function.update, hxj, ↓reduceDIte] at hx ⊢
          have hlt : m.id2 x - 1 < m.numV := by have := h2le x; omega
          simp [show m.id2 x - 1 ≠ m.numV by omega, h2inv x hx],
      fun v hv ↦ by
        by_cases hve : v = m.numV
        · subst hve; right; right; simp
        · have hvlt : v < m.numV := by omega
          simp only [Function.update, hve, ↓reduceDIte]
          rcases hcov v hvlt with ⟨hl, hid⟩ | ⟨hl, hid⟩ | ⟨hl, hid⟩
          · left; exact ⟨hl, hid⟩
          · right; left; exact ⟨hl, hid⟩
          · right; right; refine ⟨hl, ?_⟩
            by_cases hoj : m.orig v = j
            · rw [hoj] at hid; omega
            · simp [hoj, hid]⟩,
      by simp, le_rfl, fun _ ↦ rfl, fun _ ↦ rfl,
      fun x hx ↦ by
        have hxj : x ≠ j := fun heq ↦ hx (heq ▸ h2)
        simp [Function.update, hxj],
      fun v hv ↦ by simp [Function.update, show v ≠ m.numV by omega]⟩
  · refine ⟨⟨h0le, h1le, h2le, horig, horig0, h0inv, h1inv, h2inv, hcov⟩, h2, by omega,
      fun _ ↦ rfl, fun _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ ⟨rfl, rfl⟩⟩

end SBMMMap

/-- Compression state after scanning the first `t` entries of `I.listA`. -/
@[expose] def sbmmMapA (I : SBMMInst) (t : ℕ) : SBMMMap :=
  (I.listA.take t).foldl (fun m p ↦ (m.add0 p.1.val).add1 p.2.val) SBMMMap.empty

theorem sbmmMapA_eq (I : SBMMInst) (t : ℕ) :
    sbmmMapA I t =
      (I.listA.take t).foldl (fun m p ↦ (m.add0 p.1.val).add1 p.2.val) SBMMMap.empty := rfl

/-- Compression state after scanning all of `I.listA` and the first `t` entries of `I.listB`. -/
@[expose] def sbmmMapB (I : SBMMInst) (t : ℕ) : SBMMMap :=
  (I.listB.take t).foldl (fun m p ↦ (m.add1 p.1.val).add2 p.2.val) (sbmmMapA I I.listA.length)

/-- Final active-vertex compression state for `I : SBMMInst`. -/
@[expose] def sbmmMap (I : SBMMInst) : SBMMMap :=
  sbmmMapB I I.listB.length

theorem sbmmMapA_succ (I : SBMMInst) {t : ℕ} (ht : t < I.listA.length) :
    sbmmMapA I (t + 1) =
      ((sbmmMapA I t).add0 I.listA[t].1.val).add1 I.listA[t].2.val := by
  dsimp only [sbmmMapA]
  rw [List.take_succ_eq_append_getElem ht, List.foldl_append]; rfl

theorem sbmmMapB_succ (I : SBMMInst) {t : ℕ} (ht : t < I.listB.length) :
    sbmmMapB I (t + 1) =
      ((sbmmMapB I t).add1 I.listB[t].1.val).add2 I.listB[t].2.val := by
  dsimp only [sbmmMapB]
  rw [List.take_succ_eq_append_getElem ht, List.foldl_append]; rfl

theorem sbmmMapA_spec (I : SBMMInst) :
    ∀ t ≤ I.listA.length,
      (sbmmMapA I t).Wf I.n ∧
      (sbmmMapA I t).numV ≤ 2 * t ∧
      (∀ p ∈ I.listA.take t, (sbmmMapA I t).id0 p.1.val ≠ 0 ∧ (sbmmMapA I t).id1 p.2.val ≠ 0) ∧
      (∀ x, (sbmmMapA I t).id2 x = 0) := by
  intro t
  induction t with
  | zero =>
    intro _; exact ⟨SBMMMap.wf_empty I.n, by simp [sbmmMapA, SBMMMap.empty],
      by simp, fun _ ↦ rfl⟩
  | succ t ih =>
    intro ht
    obtain ⟨hwf, hnum, hmem, h2z⟩ := ih (by omega)
    rw [sbmmMapA_succ I (by omega)]
    set p := I.listA[t]
    obtain ⟨hwf0, h0ne, hnum0, h0p, h1p0, h2p0, _⟩ := SBMMMap.wf_add0 hwf p.1.isLt
    obtain ⟨hwf1, h1ne, hnum1, h0p1, h1p1, h2p1, _⟩ := SBMMMap.wf_add1 hwf0 p.2.isLt
    refine ⟨hwf1, by omega, fun q hq ↦ ?_, fun x ↦ by rw [h2p1, h2p0, h2z]⟩
    rw [List.take_succ_eq_append_getElem (by omega), List.mem_append, List.mem_singleton] at hq
    rcases hq with hq | rfl
    · obtain ⟨hq0, hq1⟩ := hmem q hq
      exact ⟨by rw [h0p1, h0p _ hq0]; exact hq0,
        by rw [h1p1 _ (by rw [h1p0]; exact hq1), h1p0]; exact hq1⟩
    · exact ⟨by rw [h0p1]; exact h0ne, h1ne⟩

theorem sbmmMapB_spec (I : SBMMInst) :
    ∀ t ≤ I.listB.length,
      (sbmmMapB I t).Wf I.n ∧
      (sbmmMapB I t).numV ≤ 2 * (I.listA.length + t) ∧
      (∀ x, (sbmmMapB I t).id0 x = (sbmmMapA I I.listA.length).id0 x) ∧
      (∀ p ∈ I.listA, (sbmmMapB I t).id0 p.1.val ≠ 0 ∧ (sbmmMapB I t).id1 p.2.val ≠ 0) ∧
      (∀ p ∈ I.listB.take t, (sbmmMapB I t).id1 p.1.val ≠ 0 ∧ (sbmmMapB I t).id2 p.2.val ≠ 0) := by
  intro t
  induction t with
  | zero =>
    intro _
    obtain ⟨hwf, hnum, hmem, _⟩ := sbmmMapA_spec I I.listA.length le_rfl
    have htake : I.listA.take I.listA.length = I.listA := List.take_of_length_le le_rfl
    rw [htake] at hmem
    refine ⟨hwf, by simpa [sbmmMapB] using hnum, fun _ ↦ rfl, hmem, by simp⟩
  | succ t ih =>
    intro ht
    obtain ⟨hwf, hnum, h0eq, hmemA, hmemB⟩ := ih (by omega)
    rw [sbmmMapB_succ I (by omega)]
    set p := I.listB[t]
    obtain ⟨hwf1, h1ne, hnum1, h0p1, h1p1, h2p1, _⟩ := SBMMMap.wf_add1 hwf p.1.isLt
    obtain ⟨hwf2, h2ne, hnum2, h0p2, h1p2, h2p2, _⟩ := SBMMMap.wf_add2 hwf1 p.2.isLt
    refine ⟨hwf2, by omega, fun x ↦ by rw [h0p2, h0p1, h0eq],
      fun q hq ↦ by
        obtain ⟨hq0, hq1⟩ := hmemA q hq
        exact ⟨by rw [h0p2, h0p1]; exact hq0, by rw [h1p2, h1p1 _ hq1]; exact hq1⟩,
      fun q hq ↦ ?_⟩
    rw [List.take_succ_eq_append_getElem (by omega), List.mem_append, List.mem_singleton] at hq
    rcases hq with hq | rfl
    · obtain ⟨hq1, hq2⟩ := hmemB q hq
      exact ⟨by rw [h1p2, h1p1 _ hq1]; exact hq1,
        by rw [h2p2 _ (by rw [h2p1]; exact hq2), h2p1]; exact hq2⟩
    · exact ⟨by rw [h1p2]; exact h1ne, h2ne⟩

theorem sbmmMap_spec (I : SBMMInst) :
    (sbmmMap I).Wf I.n ∧
    (sbmmMap I).numV ≤ 2 * (I.listA.length + I.listB.length) ∧
    (∀ p ∈ I.listA, (sbmmMap I).id0 p.1.val ≠ 0 ∧ (sbmmMap I).id1 p.2.val ≠ 0) ∧
    (∀ p ∈ I.listB, (sbmmMap I).id1 p.1.val ≠ 0 ∧ (sbmmMap I).id2 p.2.val ≠ 0) := by
  obtain ⟨hwf, hnum, _, hmemA, hmemB⟩ := sbmmMapB_spec I I.listB.length le_rfl
  rw [List.take_of_length_le le_rfl] at hmemB
  exact ⟨hwf, hnum, hmemA, hmemB⟩

theorem sbmmMap_id0_eq_A (I : SBMMInst) (x : ℕ) :
    (sbmmMap I).id0 x = (sbmmMapA I I.listA.length).id0 x :=
  (sbmmMapB_spec I I.listB.length le_rfl).2.2.1 x

/-! ### 2. Compressed Three-Layer Graph Database `sbmmDB` -/

/-- Outgoing neighbor list (as natural numbers `< (sbmmMap I).numV`) of compressed vertex `u`. -/
@[expose] def sbmmAdjNat (I : SBMMInst) (u : ℕ) : List ℕ :=
  let m := sbmmMap I
  if m.layer u = 0 then
    (I.listA.filter (fun p ↦ p.1.val = m.orig u)).map (fun p ↦ m.id1 p.2.val - 1)
  else if m.layer u = 1 then
    (I.listB.filter (fun p ↦ p.1.val = m.orig u)).map (fun p ↦ m.id2 p.2.val - 1)
  else []

theorem sbmmAdjNat_eq (I : SBMMInst) (u : ℕ) :
    sbmmAdjNat I u =
      let m := sbmmMap I
        if m.layer u = 0 then
          (I.listA.filter (fun p ↦ p.1.val = m.orig u)).map (fun p ↦ m.id1 p.2.val - 1)
        else if m.layer u = 1 then
          (I.listB.filter (fun p ↦ p.1.val = m.orig u)).map (fun p ↦ m.id2 p.2.val - 1)
        else [] := rfl

theorem sbmmAdjNat_lt (I : SBMMInst) (u w : ℕ) (hw : w ∈ sbmmAdjNat I u) :
    w < (sbmmMap I).numV := by
  obtain ⟨hwf, _, hmemA, hmemB⟩ := sbmmMap_spec I
  dsimp only [sbmmAdjNat] at hw
  split_ifs at hw
  · rcases List.mem_map.mp hw with ⟨p, hp, rfl⟩
    have hpA : p ∈ I.listA := (List.mem_filter.mp hp).1
    have h1ne := (hmemA p hpA).2
    have h1le := hwf.2.1 p.2.val
    omega
  · rcases List.mem_map.mp hw with ⟨p, hp, rfl⟩
    have hpB : p ∈ I.listB := (List.mem_filter.mp hp).1
    have h2ne := (hmemB p hpB).2
    have h2le := hwf.2.2.1 p.2.val
    omega
  · simp at hw

theorem sbmmAdjNat_nodup (I : SBMMInst) (u : ℕ) : (sbmmAdjNat I u).Nodup := by
  obtain ⟨hwf, _, hmemA, hmemB⟩ := sbmmMap_spec I
  dsimp only [sbmmAdjNat]
  split_ifs
  · refine (I.hA.1.filter _).map_on ?_
    intro p₁ hp₁ p₂ hp₂ heq
    rcases List.mem_filter.mp hp₁ with ⟨hp1A, h1eq⟩
    rcases List.mem_filter.mp hp₂ with ⟨hp2A, h2eq⟩
    simp only [decide_eq_true_eq] at h1eq h2eq
    have hne1 := (hmemA p₁ hp1A).2
    have hne2 := (hmemA p₂ hp2A).2
    have ho1 := (hwf.2.2.2.2.2.2.1 p₁.2.val hne1).1
    have ho2 := (hwf.2.2.2.2.2.2.1 p₂.2.val hne2).1
    rw [heq] at ho1
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  · refine (I.hB.1.filter _).map_on ?_
    intro p₁ hp₁ p₂ hp₂ heq
    rcases List.mem_filter.mp hp₁ with ⟨hp1B, h1eq⟩
    rcases List.mem_filter.mp hp₂ with ⟨hp2B, h2eq⟩
    simp only [decide_eq_true_eq] at h1eq h2eq
    have hne1 := (hmemB p₁ hp1B).2
    have hne2 := (hmemB p₂ hp2B).2
    have ho1 := (hwf.2.2.2.2.2.2.2.1 p₁.2.val hne1).1
    have ho2 := (hwf.2.2.2.2.2.2.2.1 p₂.2.val hne2).1
    rw [heq] at ho1
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  · exact List.nodup_nil

/-- Compressed three-layer `AdjGraphDB (Fin 1)` for `I : SBMMInst`. -/
@[expose] def sbmmDB (I : SBMMInst) : AdjGraphDB (Fin 1) where
  numVerts := (sbmmMap I).numV
  adj u x :=
    match x with
    | none => []
    | some _ => (sbmmAdjNat I u.val).attach.map fun w ↦ ⟨w.1, sbmmAdjNat_lt I u.val w.1 w.2⟩
  adj_nodup u x := by
    cases x with
    | none => exact List.nodup_nil
    | some _ =>
      refine (sbmmAdjNat_nodup I u.val).attach.map ?_
      intro a b h
      exact Subtype.ext (congrArg Fin.val h)
  adj_none_empty _ := rfl

theorem sbmmDB_numVerts (I : SBMMInst) :
    (sbmmDB I).numVerts = (sbmmMap I).numV := rfl
theorem sbmmDB_adj (I : SBMMInst) :
    (sbmmDB I).adj =
      fun u x ↦ match x with
        | none => []
        | some _ => (sbmmAdjNat I u.val).attach.map fun w ↦ ⟨w.1, sbmmAdjNat_lt I u.val w.1 w.2⟩ :=
  rfl

theorem sbmmDB_adj_map_val (I : SBMMInst) (u : Fin (sbmmMap I).numV) :
    ((sbmmDB I).adj u (some 0)).map Fin.val = sbmmAdjNat I u.val := by
  simp [sbmmDB, List.map_map, Function.comp_def]

theorem sbmmDB_mem_edges (I : SBMMInst) (u v : Fin (sbmmDB I).numVerts) (x : Option (Fin 1)) :
    (u, x, v) ∈ (sbmmDB I).toGraphDB.graph.edges ↔
      x = some 0 ∧
      (((sbmmMap I).layer u.val = 0 ∧
          ∃ p ∈ I.listA, p.1.val = (sbmmMap I).orig u.val ∧
            v.val = (sbmmMap I).id1 p.2.val - 1) ∨
       ((sbmmMap I).layer u.val = 1 ∧
          ∃ p ∈ I.listB, p.1.val = (sbmmMap I).orig u.val ∧
            v.val = (sbmmMap I).id2 p.2.val - 1)) := by
  change (u, x, v) ∈ (sbmmDB I).toAdjSigmaGraph.toSigmaGraph.edges ↔ _
  rw [AdjSigmaGraph.mem_toSigmaGraph_edges]
  cases x with
  | none => simp only [sbmmDB, reduceCtorEq, false_and, iff_false]; exact List.not_mem_nil
  | some a =>
    have ha : a = 0 := Subsingleton.elim a 0
    subst ha
    have hmem_val : v ∈ (sbmmDB I).adj u (some 0) ↔ v.val ∈ sbmmAdjNat I u.val := by
      rw [← sbmmDB_adj_map_val I u, List.mem_map]
      exact ⟨fun hv ↦ ⟨v, hv, rfl⟩, fun ⟨w, hw, hweq⟩ ↦ (Fin.ext hweq) ▸ hw⟩
    rw [hmem_val]
    simp only [true_and, sbmmAdjNat]
    split_ifs with h0 h1
    · simp only [List.mem_map, List.mem_filter, decide_eq_true_eq, h0, true_and,
        show (0 : ℕ) ≠ 1 by omega, false_and, or_false]
      exact ⟨fun ⟨p, ⟨hpA, h1⟩, h2⟩ ↦ ⟨p, hpA, h1, h2.symm⟩,
        fun ⟨p, hpA, h1, h2⟩ ↦ ⟨p, ⟨hpA, h1⟩, h2.symm⟩⟩
    · simp only [List.mem_map, List.mem_filter, decide_eq_true_eq, h1, one_ne_zero, false_and,
        true_and, false_or]
      exact ⟨fun ⟨p, ⟨hpB, h1⟩, h2⟩ ↦ ⟨p, hpB, h1, h2.symm⟩,
        fun ⟨p, hpB, h1, h2⟩ ↦ ⟨p, ⟨hpB, h1⟩, h2.symm⟩⟩
    · simp [h0, h1]

theorem sbmmDB_rpqEvalNat (I : SBMMInst) (u v : ℕ) :
    (u, v) ∈ (sbmmDB I).rpqEvalNat qTwoA ↔
      ∃ p ∈ I.prodSet, u = (sbmmMap I).id0 p.1.val - 1 ∧ v = (sbmmMap I).id2 p.2.val - 1 := by
  obtain ⟨hwf, _, hmemA, hmemB⟩ := sbmmMap_spec I
  rw [AdjGraphDB.mem_rpqEvalNat_iff]
  constructor
  · rintro ⟨hu, hv, _, _, path, hpath⟩
    rw [mem_qTwoA_lang] at hpath
    cases path with
    | nil _ => simp at hpath
    | cons he1 p1 =>
      rename_i x1 w1
      have he1' := (sbmmDB_mem_edges I ⟨u, hu⟩ x1 w1).mp he1
      rcases he1' with ⟨rfl, he1'⟩
      cases p1 with
      | nil _ => simp at hpath
      | cons he2 p2 =>
        rename_i x2 w2
        have he2' := (sbmmDB_mem_edges I x1 x2 w2).mp he2
        rcases he2' with ⟨rfl, he2'⟩
        cases p2 with
        | nil _ =>
          rcases he1' with ⟨hu0, pA, hpA, hpA1, hw1_eq⟩ | ⟨hu1, pB, hpB, hpB1, hw1_eq⟩
          · have h1ne := (hmemA pA hpA).2
            have hw1_inv := hwf.2.2.2.2.2.2.1 pA.2.val h1ne
            rw [← hw1_eq] at hw1_inv
            rcases he2' with ⟨hw1_0, _⟩ | ⟨_, pB, hpB, hpB1, hv_eq⟩
            · omega
            · have hp1_eq : pB.1 = pA.2 := Fin.ext (by rw [hpB1, hw1_inv.1])
              have h0ne := (hmemA pA hpA).1
              have h2ne := (hmemB pB hpB).2
              have hu_eq : u = (sbmmMap I).id0 pA.1.val - 1 := by
                dsimp only at hu0
                rcases hwf.2.2.2.2.2.2.2.2 u hu with ⟨_, hid⟩ | ⟨hl, _⟩ | ⟨hl, _⟩
                · rw [← hpA1] at hid; omega
                · omega
                · omega
              refine ⟨(pA.1, pB.2), ?_, hu_eq, hv_eq⟩
              simp only [SBMMInst.prodSet_eq, Finset.mem_filter, Finset.mem_univ, true_and]
              refine ⟨pA.2, (I.hA.2 pA).mp hpA, ?_⟩
              rw [← hp1_eq]; exact (I.hB.2 pB).mp hpB
          · have h2ne := (hmemB pB hpB).2
            have hw1_inv := hwf.2.2.2.2.2.2.2.1 pB.2.val h2ne
            rw [← hw1_eq] at hw1_inv
            rcases he2' with ⟨hw1_0, _⟩ | ⟨hw1_1, _⟩ <;> omega
        | cons he3 p3 =>
          have he3' := (sbmmDB_mem_edges I _ _ _).mp he3
          rcases he3' with ⟨rfl, _⟩
          simp at hpath
  · rintro ⟨⟨i, j⟩, hprod, rfl, rfl⟩
    simp only [SBMMInst.prodSet_eq, Finset.mem_filter, Finset.mem_univ, true_and] at hprod
    rcases hprod with ⟨k, hAik, hBkj⟩
    have hpA : (i, k) ∈ I.listA := (I.hA.2 (i, k)).mpr hAik
    have hpB : (k, j) ∈ I.listB := (I.hB.2 (k, j)).mpr hBkj
    have h0ne : (sbmmMap I).id0 i.val ≠ 0 := (hmemA (i, k) hpA).1
    have h1ne : (sbmmMap I).id1 k.val ≠ 0 := (hmemA (i, k) hpA).2
    have h2ne : (sbmmMap I).id2 j.val ≠ 0 := (hmemB (k, j) hpB).2
    have hu : (sbmmMap I).id0 i.val - 1 < (sbmmDB I).numVerts := by
      have := hwf.1 i.val; dsimp [sbmmDB]; omega
    have hw : (sbmmMap I).id1 k.val - 1 < (sbmmDB I).numVerts := by
      have := hwf.2.1 k.val; dsimp [sbmmDB]; omega
    have hv : (sbmmMap I).id2 j.val - 1 < (sbmmDB I).numVerts := by
      have := hwf.2.2.1 j.val; dsimp [sbmmDB]; omega
    have h0inv := hwf.2.2.2.2.2.1 i.val h0ne
    have h1inv := hwf.2.2.2.2.2.2.1 k.val h1ne
    refine ⟨hu, hv, Finset.mem_univ _, Finset.mem_univ _, ?_⟩
    have he1 : (⟨(sbmmMap I).id0 i.val - 1, hu⟩, some (0 : Fin 1),
        ⟨(sbmmMap I).id1 k.val - 1, hw⟩) ∈ (sbmmDB I).toGraphDB.graph.edges := by
      rw [sbmmDB_mem_edges]
      exact ⟨rfl, Or.inl ⟨h0inv.2, (i, k), hpA, h0inv.1.symm, rfl⟩⟩
    have he2 : (⟨(sbmmMap I).id1 k.val - 1, hw⟩, some (0 : Fin 1),
        ⟨(sbmmMap I).id2 j.val - 1, hv⟩) ∈ (sbmmDB I).toGraphDB.graph.edges := by
      rw [sbmmDB_mem_edges]
      exact ⟨rfl, Or.inr ⟨h1inv.2, (k, j), hpB, h1inv.1.symm, rfl⟩⟩
    exact ⟨SigmaGraph.Path.cons he1 (SigmaGraph.Path.cons he2
      (SigmaGraph.Path.nil (Finset.mem_univ _))), by rw [mem_qTwoA_lang]; rfl⟩

theorem sbmmDB_eval_image_orig (I : SBMMInst) :
    ((sbmmDB I).rpqEvalNat qTwoA).image (fun p ↦ ((sbmmMap I).orig p.1, (sbmmMap I).orig p.2)) =
      I.prodSet.image (fun p ↦ (p.1.val, p.2.val)) := by
  obtain ⟨hwf, _, hmemA, hmemB⟩ := sbmmMap_spec I
  ext ⟨x, y⟩
  simp only [Finset.mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨u, v⟩, huv, rfl, rfl⟩
    rw [sbmmDB_rpqEvalNat] at huv
    rcases huv with ⟨⟨i, j⟩, hprod, rfl, rfl⟩
    simp only [SBMMInst.prodSet_eq, Finset.mem_filter, Finset.mem_univ, true_and] at hprod
    rcases hprod with ⟨k, hA, hB⟩
    have h0ne := (hmemA (i, k) ((I.hA.2 _).mpr hA)).1
    have h2ne := (hmemB (k, j) ((I.hB.2 _).mpr hB)).2
    refine ⟨(i, j), ?_,
      (hwf.2.2.2.2.2.1 i.val h0ne).1.symm, (hwf.2.2.2.2.2.2.2.1 j.val h2ne).1.symm⟩
    simp only [SBMMInst.prodSet_eq, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨k, hA, hB⟩
  · rintro ⟨⟨i, j⟩, hprod, rfl, rfl⟩
    have hprod' := hprod
    simp only [SBMMInst.prodSet_eq, Finset.mem_filter, Finset.mem_univ, true_and] at hprod'
    rcases hprod' with ⟨k, hA, hB⟩
    have h0ne := (hmemA (i, k) ((I.hA.2 _).mpr hA)).1
    have h2ne := (hmemB (k, j) ((I.hB.2 _).mpr hB)).2
    exact ⟨((sbmmMap I).id0 i.val - 1, (sbmmMap I).id2 j.val - 1),
      (sbmmDB_rpqEvalNat I _ _).mpr ⟨(i, j), hprod, rfl, rfl⟩,
      (hwf.2.2.2.2.2.1 i.val h0ne).1, (hwf.2.2.2.2.2.2.2.1 j.val h2ne).1⟩

theorem sbmmDB_eval_card (I : SBMMInst) :
    ((sbmmDB I).rpqEvalNat qTwoA).card = I.prodSet.card := by
  obtain ⟨hwf, _, hmemA, hmemB⟩ := sbmmMap_spec I
  have hinj1 : Set.InjOn (fun p : ℕ × ℕ ↦ ((sbmmMap I).orig p.1, (sbmmMap I).orig p.2))
      ((sbmmDB I).rpqEvalNat qTwoA : Set (ℕ × ℕ)) := by
    intro ⟨u₁, v₁⟩ h1 ⟨u₂, v₂⟩ h2 heq
    simp only [Finset.mem_coe, sbmmDB_rpqEvalNat] at h1 h2
    rcases h1 with ⟨⟨i₁, j₁⟩, hp1, rfl, rfl⟩
    rcases h2 with ⟨⟨i₂, j₂⟩, hp2, rfl, rfl⟩
    simp only [SBMMInst.prodSet_eq, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
    rcases hp1 with ⟨k₁, hA1, hB1⟩
    rcases hp2 with ⟨k₂, hA2, hB2⟩
    have ho1 := (hwf.2.2.2.2.2.1 i₁.val (hmemA (i₁, k₁) ((I.hA.2 (i₁, k₁)).mpr hA1)).1).1
    have ho2 := (hwf.2.2.2.2.2.1 i₂.val (hmemA (i₂, k₂) ((I.hA.2 (i₂, k₂)).mpr hA2)).1).1
    have hv1 := (hwf.2.2.2.2.2.2.2.1 j₁.val (hmemB (k₁, j₁) ((I.hB.2 (k₁, j₁)).mpr hB1)).2).1
    have hv2 := (hwf.2.2.2.2.2.2.2.1 j₂.val (hmemB (k₂, j₂) ((I.hB.2 (k₂, j₂)).mpr hB2)).2).1
    simp only [Prod.mk.injEq, ho1, ho2, hv1, hv2] at heq
    rw [heq.1, heq.2]
  have hinj2 : Function.Injective (fun p : Fin I.n × Fin I.n ↦ (p.1.val, p.2.val)) := by
    intro p₁ p₂ h; simp only [Prod.mk.injEq] at h
    exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)
  rw [← Finset.card_image_of_injOn hinj1, sbmmDB_eval_image_orig,
    Finset.card_image_of_injective _ hinj2]

theorem sbmmDB_card_edges (I : SBMMInst) :
    (sbmmDB I).toGraphDB.edges.card = I.listA.length + I.listB.length := by
  obtain ⟨hwf, _, hmemA, hmemB⟩ := sbmmMap_spec I
  set m := sbmmMap I
  have hsum : ∑ u ∈ Finset.range m.numV, (sbmmAdjNat I u).length =
      I.listA.length + I.listB.length := by
    have hsplit : ∀ u < m.numV, (sbmmAdjNat I u).length =
        (if m.layer u = 0 then (I.listA.filter (fun p ↦ p.1.val = m.orig u)).length else 0) +
        (if m.layer u = 1 then (I.listB.filter (fun p ↦ p.1.val = m.orig u)).length else 0) := by
      intro u _
      dsimp only [sbmmAdjNat, m]
      by_cases h0 : (sbmmMap I).layer u = 0
      · simp [h0]
      · by_cases h1 : (sbmmMap I).layer u = 1 <;> simp [h0, h1]
    rw [Finset.sum_congr rfl fun u hu ↦ hsplit u (Finset.mem_range.mp hu), Finset.sum_add_distrib]
    have hsumA : ∀ (xs : List (Fin I.n × Fin I.n)),
        (∀ p ∈ xs, m.id0 p.1.val ≠ 0) →
        ∑ u ∈ Finset.range m.numV,
          (if m.layer u = 0 then (xs.filter (fun p ↦ p.1.val = m.orig u)).length else 0) =
        xs.length := by
      intro xs
      induction xs with
      | nil => intro _; simp
      | cons p tl ih =>
        intro hne
        have hp0 : m.id0 p.1.val ≠ 0 := hne p List.mem_cons_self
        have hlt : m.id0 p.1.val - 1 < m.numV := by have := hwf.1 p.1.val; omega
        have hinv := hwf.2.2.2.2.2.1 p.1.val hp0
        have hcons : ∀ u ∈ Finset.range m.numV,
            (if m.layer u = 0 then ((p :: tl).filter (fun q ↦ q.1.val = m.orig u)).length else 0) =
            (if u = m.id0 p.1.val - 1 then 1 else 0) +
            (if m.layer u = 0 then (tl.filter (fun q ↦ q.1.val = m.orig u)).length else 0) := by
          intro u hu
          have hu_lt : u < m.numV := Finset.mem_range.mp hu
          by_cases heq : u = m.id0 p.1.val - 1
          · subst heq; simp [hinv.1, hinv.2]; omega
          · have hnot : ¬ (m.layer u = 0 ∧ p.1.val = m.orig u) := by
              rintro ⟨hl0, ho⟩
              rcases hwf.2.2.2.2.2.2.2.2 u hu_lt with ⟨_, hid⟩ | ⟨hl, _⟩ | ⟨hl, _⟩
              · rw [← ho] at hid; omega
              · omega
              · omega
            by_cases hl0 : m.layer u = 0
            · have hne_p : ¬ p.1.val = m.orig u := fun ho ↦ hnot ⟨hl0, ho⟩
              simp [heq, hl0, hne_p]
            · simp [heq, hl0]
        rw [Finset.sum_congr rfl hcons, Finset.sum_add_distrib, Finset.sum_ite_eq',
          ih (fun q hq ↦ hne q (List.mem_cons_of_mem p hq))]
        simp only [Finset.mem_range.mpr hlt, ↓reduceIte]
        simp; omega
    have hsumB : ∀ (xs : List (Fin I.n × Fin I.n)),
        (∀ p ∈ xs, m.id1 p.1.val ≠ 0) →
        ∑ u ∈ Finset.range m.numV,
          (if m.layer u = 1 then (xs.filter (fun p ↦ p.1.val = m.orig u)).length else 0) =
        xs.length := by
      intro xs
      induction xs with
      | nil => intro _; simp
      | cons p tl ih =>
        intro hne
        have hp1 : m.id1 p.1.val ≠ 0 := hne p List.mem_cons_self
        have hlt : m.id1 p.1.val - 1 < m.numV := by have := hwf.2.1 p.1.val; omega
        have hinv := hwf.2.2.2.2.2.2.1 p.1.val hp1
        have hcons : ∀ u ∈ Finset.range m.numV,
            (if m.layer u = 1 then ((p :: tl).filter (fun q ↦ q.1.val = m.orig u)).length else 0) =
            (if u = m.id1 p.1.val - 1 then 1 else 0) +
            (if m.layer u = 1 then (tl.filter (fun q ↦ q.1.val = m.orig u)).length else 0) := by
          intro u hu
          have hu_lt : u < m.numV := Finset.mem_range.mp hu
          by_cases heq : u = m.id1 p.1.val - 1
          · subst heq; simp [hinv.1, hinv.2]; omega
          · have hnot : ¬ (m.layer u = 1 ∧ p.1.val = m.orig u) := by
              rintro ⟨hl1, ho⟩
              rcases hwf.2.2.2.2.2.2.2.2 u hu_lt with ⟨hl, _⟩ | ⟨_, hid⟩ | ⟨hl, _⟩
              · omega
              · rw [← ho] at hid; omega
              · omega
            by_cases hl1 : m.layer u = 1
            · have hne_p : ¬ p.1.val = m.orig u := fun ho ↦ hnot ⟨hl1, ho⟩
              simp [heq, hl1, hne_p]
            · simp [heq, hl1]
        rw [Finset.sum_congr rfl hcons, Finset.sum_add_distrib, Finset.sum_ite_eq',
          ih (fun q hq ↦ hne q (List.mem_cons_of_mem p hq))]
        simp only [Finset.mem_range.mpr hlt, ↓reduceIte]
        simp; omega
    rw [hsumA I.listA (fun p hp ↦ (hmemA p hp).1), hsumB I.listB (fun p hp ↦ (hmemB p hp).1)]
  change (sbmmDB I).toAdjSigmaGraph.toSigmaGraph.edges.card = _
  rw [AdjSigmaGraph.card_toSigmaGraph_edges, ← hsum]
  have hsum_fin : ∑ u : Fin (sbmmDB I).numVerts,
      ∑ x : Option (Fin 1), ((sbmmDB I).adj u x).length =
      ∑ u ∈ Finset.range m.numV,
        if h : u < m.numV then ∑ x : Option (Fin 1), ((sbmmDB I).adj ⟨u, h⟩ x).length else 0 := by
    calc ∑ u : Fin (sbmmDB I).numVerts, ∑ x : Option (Fin 1), ((sbmmDB I).adj u x).length
        = ∑ u : Fin m.numV,
            if h : u.val < m.numV then ∑ x : Option (Fin 1), ((sbmmDB I).adj ⟨u.val, h⟩ x).length
            else 0 := Finset.sum_congr rfl fun u _ ↦ by
              have hu : u.val < m.numV := u.isLt
              simp only [hu, ↓reduceDIte]
      _ = _ := Fin.sum_univ_eq_sum_range (fun u ↦
            if h : u < m.numV then ∑ x : Option (Fin 1), ((sbmmDB I).adj ⟨u, h⟩ x).length else 0)
            m.numV
  rw [hsum_fin]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  have hu_lt : u < m.numV := Finset.mem_range.mp hu
  simp only [hu_lt, ↓reduceDIte, Fintype.sum_option, List.length_nil,
    Nat.zero_add, Fintype.sum_unique, sbmmDB, List.length_map, List.length_attach]

theorem sbmmDB_size_le (I : SBMMInst) :
    (sbmmDB I).toGraphDB.graph.size ≤ 3 * (I.listA.length + I.listB.length) := by
  have hv : (sbmmDB I).toGraphDB.graph.verts.card = (sbmmMap I).numV := by
    rw [show (sbmmDB I).toGraphDB.graph.verts = Finset.univ from rfl,
      Finset.card_univ, Fintype.card_fin]
    rfl
  have hnum := (sbmmMap_spec I).2.1
  have he := sbmmDB_card_edges I
  rw [SigmaGraph.size_eq]
  have he' : (sbmmDB I).toGraphDB.graph.edges.card = I.listA.length + I.listB.length := he
  omega

/-! ### 3. 5-Pass Linear-Time Word-RAM Preprocessing Kernel `sbmmPrep` -/

/-- 5-pass Word-RAM preprocessing program constructing `encodeDBQuery (sbmmDB I, qTwoA)` in
banks `10..13` from `encodeSBMM I` in `O(|listA| + |listB|)` time.
Workspace banks: `20` = `id0`, `21` = `id1`, `22` = `id2`, `23` = `orig` (preserved for post-pass!),
`24` = `deg`, `25` = `cur`. Bank `0`, `1`, and banks `≥ 400` remain zero; registers `≥ 40` remain
zero. -/
@[expose] def sbmmPrep : RAMProg :=
  RAMProg.seqList
    [ .readIn 0 0 (.lit 0)  -- n
    , .readIn 1 0 (.lit 1)  -- lenA
    , .readIn 2 0 (.lit 2)  -- lenB
    , .assign 3 (.lit 0)    -- numV
    -- Pass 1: assign layer-0/1 IDs and count out-degrees from listA
    , .forRange 4 (.reg 1)
        (RAMProg.seqList
          [ .readIn 5 1 (.reg 4) -- i
          , .readIn 6 2 (.reg 4) -- k
          , .load 7 (.lit 20) (.reg 5)
          , .ite (.binOp .eq (.reg 7) (.lit 0))
              (RAMProg.seqList
                [ .store (.lit 20) (.reg 5) (.binOp .add (.reg 3) (.lit 1))
                , .store (.lit 23) (.reg 3) (.reg 5)
                , .assign 3 (.binOp .add (.reg 3) (.lit 1))
                ])
              .skip
          , .load 7 (.lit 21) (.reg 6)
          , .ite (.binOp .eq (.reg 7) (.lit 0))
              (RAMProg.seqList
                [ .store (.lit 21) (.reg 6) (.binOp .add (.reg 3) (.lit 1))
                , .store (.lit 23) (.reg 3) (.reg 6)
                , .assign 3 (.binOp .add (.reg 3) (.lit 1))
                ])
              .skip
          , .load 7 (.lit 20) (.reg 5)
          , .assign 8 (.binOp .sub (.reg 7) (.lit 1))
          , .load 9 (.lit 24) (.reg 8)
          , .store (.lit 24) (.reg 8) (.binOp .add (.reg 9) (.lit 1))
          ])
    -- Pass 2: assign layer-1/2 IDs and count out-degrees from listB
    , .forRange 4 (.reg 2)
        (RAMProg.seqList
          [ .readIn 5 3 (.reg 4) -- k
          , .readIn 6 4 (.reg 4) -- j
          , .load 7 (.lit 21) (.reg 5)
          , .ite (.binOp .eq (.reg 7) (.lit 0))
              (RAMProg.seqList
                [ .store (.lit 21) (.reg 5) (.binOp .add (.reg 3) (.lit 1))
                , .store (.lit 23) (.reg 3) (.reg 5)
                , .assign 3 (.binOp .add (.reg 3) (.lit 1))
                ])
              .skip
          , .load 7 (.lit 22) (.reg 6)
          , .ite (.binOp .eq (.reg 7) (.lit 0))
              (RAMProg.seqList
                [ .store (.lit 22) (.reg 6) (.binOp .add (.reg 3) (.lit 1))
                , .store (.lit 23) (.reg 3) (.reg 6)
                , .assign 3 (.binOp .add (.reg 3) (.lit 1))
                ])
              .skip
          , .load 7 (.lit 21) (.reg 5)
          , .assign 8 (.binOp .sub (.reg 7) (.lit 1))
          , .load 9 (.lit 24) (.reg 8)
          , .store (.lit 24) (.reg 8) (.binOp .add (.reg 9) (.lit 1))
          ])
    -- Pass 3: prefix sum degrees into CSR bank 11 (off) and write cursors bank 25 (cur)
    , .assign 10 (.lit 0) -- acc
    , .forRange 4 (.reg 3)
        (RAMProg.seqList
          [ .store (.lit 11) (.binOp .mul (.lit 2) (.reg 4)) (.reg 10)
          , .store (.lit 11) (.binOp .add (.binOp .mul (.lit 2) (.reg 4)) (.lit 1)) (.reg 10)
          , .store (.lit 25) (.reg 4) (.reg 10)
          , .load 7 (.lit 24) (.reg 4)
          , .assign 10 (.binOp .add (.reg 10) (.reg 7))
          ])
    , .store (.lit 11) (.binOp .mul (.lit 2) (.reg 3)) (.reg 10)
    -- Pass 4: scatter listA edges into CSR bank 12 (dst)
    , .forRange 4 (.reg 1)
        (RAMProg.seqList
          [ .readIn 5 1 (.reg 4)
          , .readIn 6 2 (.reg 4)
          , .load 7 (.lit 20) (.reg 5)
          , .assign 8 (.binOp .sub (.reg 7) (.lit 1))
          , .load 7 (.lit 21) (.reg 6)
          , .assign 9 (.binOp .sub (.reg 7) (.lit 1))
          , .load 11 (.lit 25) (.reg 8)
          , .store (.lit 12) (.reg 11) (.reg 9)
          , .store (.lit 25) (.reg 8) (.binOp .add (.reg 11) (.lit 1))
          ])
    -- Pass 5: scatter listB edges into CSR bank 12 (dst)
    , .forRange 4 (.reg 2)
        (RAMProg.seqList
          [ .readIn 5 3 (.reg 4)
          , .readIn 6 4 (.reg 4)
          , .load 7 (.lit 21) (.reg 5)
          , .assign 8 (.binOp .sub (.reg 7) (.lit 1))
          , .load 7 (.lit 22) (.reg 6)
          , .assign 9 (.binOp .sub (.reg 7) (.lit 1))
          , .load 11 (.lit 25) (.reg 8)
          , .store (.lit 12) (.reg 11) (.reg 9)
          , .store (.lit 25) (.reg 8) (.binOp .add (.reg 11) (.lit 1))
          ])
    -- Metadata bank 10, query bank 13, interface registers 30..39
    , .store (.lit 10) (.lit 0) (.reg 3)
    , .store (.lit 10) (.lit 1) (.lit 2)
    , .store (.lit 10) (.lit 2) (.reg 10)
    , .store (.lit 13) (.lit 0) (.lit 3)
    , .store (.lit 13) (.lit 1) (.lit 1)
    , .store (.lit 13) (.lit 2) (.lit 1)
    , .assign 30 (.lit 3)
    , .assign 31 (.binOp .add (.binOp .mul (.lit 2) (.reg 3)) (.lit 1))
    , .assign 32 (.reg 10)
    , .assign 33 (.lit 3)
    , .assign 38 (.lit 0)
    , .assign 34 (.lit 10)
    , .assign 35 (.lit 11)
    , .assign 36 (.lit 12)
    , .assign 37 (.lit 13)
    , .assign 39 (.lit 14)
    ]

theorem encodeSBMM_reads (I : SBMMInst) :
    (encodeSBMM I).read 0 0 = I.n ∧
    (encodeSBMM I).read 0 1 = I.listA.length ∧
    (encodeSBMM I).read 0 2 = I.listB.length ∧
    (∀ t (ht : t < I.listA.length), (encodeSBMM I).read 1 t = I.listA[t].1.val ∧
      (encodeSBMM I).read 2 t = I.listA[t].2.val) ∧
    (∀ t (ht : t < I.listB.length), (encodeSBMM I).read 3 t = I.listB[t].1.val ∧
      (encodeSBMM I).read 4 t = I.listB[t].2.val) := by
  refine ⟨by simp [encodeSBMM_eq], by simp [encodeSBMM_eq],
    by simp [encodeSBMM_eq], fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · constructor <;> simp [encodeSBMM_eq, ht]
  · constructor <;> simp [encodeSBMM_eq, ht]

theorem sbmm_csr_step_aux (I : SBMMInst) (u : Fin (sbmmMap I).numV)
    (c : Fin (Fintype.card (Fin 1) + 1)) :
    ((sbmmDB I).toAdjSigmaGraph.adj u (optionCode.symm c)).map Fin.val =
      if c.val = 0 then [] else sbmmAdjNat I u.val := by
  have hc_lt : c.val < 2 := by simpa using c.isLt
  rcases (by omega : c.val = 0 ∨ c.val = 1) with hc0 | hc1
  · have hce : c = ⟨0, by decide⟩ := Fin.ext hc0
    rw [hce, optionCode_symm_fin1_0]; simp [sbmmDB]
  · have hce : c = ⟨1, by decide⟩ := Fin.ext hc1
    rw [hce, optionCode_symm_fin1_1]
    simp only [one_ne_zero, ↓reduceIte]
    exact sbmmDB_adj_map_val I u

end

end Papers.arxiv_2101_01945

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aya Bernstine, Yehonatan Mizrahi,
   "Efficiently Enumerating Scaled Copies of Point Set Patterns", arXiv:2112.14980v1,
   https://arxiv.org/abs/2112.14980. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_14980.WordRAM.GeneralPatternGeom

import CslibFrontier.Computability.WordRAM.Realization.BoundedTactic
import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# General-Dimension (`d ≥ 2`) Memory Layout and Batched Pattern Lookups

This module defines the `O_Q(n)` flat memory layout for `d ≥ 2` scaled-copy enumeration and
certifies the prefix key-pointer initializer plus the four batched `d`-key lookup stages
(`lookupP1Prog`, `lookupP0Prog`, `lookupSimplexVertsProg`, `lookupExtrasProg`) used in Theorem 3.2
(`main.tex:294–296`).

## Main definitions

* `patNumFuncs`, `patCardOf`, `patRaw`, `patOrd`, `patTmp1`, `patLblBase`, `patLbl`,
  `patIsHeavyBase`, `patIsHeavy`, `patFlatEnd`, `patGEnd`, `patHeavyRep`, `patDummyRep`,
  `patDummyHeavy`, `patNextHeavy`, `patQU`, `patQW`, `patArr`, `patTmp2`, `patCnt`,
  `patKeyPtrs`, `patMatchBase`, `patMatch`, `patOut`, `patAllocSz`: flat `O_Q(n)` layout.
* `PatPreserveExcept`: framing invariant preserving all non-scratch arrays and all match buffers
  except the target buffer `m`.
* `writePrefixKeyPtrsProg`: initializes `keyPtrs[0..d)` with `(σ_d, …, σ_1)` label-table bases.
* `lookupP1Prog`, `lookupP0Prog`, `lookupSimplexVertsProg`, `lookupExtrasProg`: certified batched
  `d`-key lookups for `p₁`, `p₀`, remaining simplex vertices `p_2, …, p_d`, and extra pattern
  points `q_0, …, q_{e - 1}`.

## Main results

* `writePrefixKeyPtrsProg_spec`, `writePrefixKeyPtrsProg_realizesBounded`
* `lookupP1Prog_spec`, `lookupP1Prog_realizesBounded`
* `lookupP0Prog_spec`, `lookupP0Prog_realizesBounded`
* `lookupSimplexVertsProg_spec`, `lookupSimplexVertsProg_realizesBounded`
* `lookupExtrasProg_spec`, `lookupExtrasProg_realizesBounded`
-/

public section

namespace Papers.arxiv_2112_14980

open Cslib.DataStructure
open Cslib.WordRAM
open Cslib.WordRAM.Realization

/-! ### Flat `O_Q(n)` Memory Layout for General Dimension `d ≥ 2` -/

/-- Number of precomputed linear functionals `L = (2 + e) * d`. -/
abbrev patNumFuncs (d e : ℕ) : ℕ := (2 + e) * d
/-- Total pattern cardinality `s = d + 1 + e`. -/
abbrev patCardOf (d e : ℕ) : ℕ := d + 1 + e
/-- Raw functional-evaluation array base address. -/
abbrev patRaw (b : ℕ) : ℕ := b
/-- Prefix-sorted point-index array base address. -/
abbrev patOrd (b n : ℕ) : ℕ := b + n
/-- Merge-sort scratch buffer base address. -/
abbrev patTmp1 (b n : ℕ) : ℕ := b + 2 * n
/-- Base address of all compressed functional-label tables. -/
abbrev patLblBase (b n : ℕ) : ℕ := b + 3 * n
/-- Base address of the `l`-th functional's `2 * n`-word label/query table. -/
abbrev patLbl (b n l : ℕ) : ℕ := b + 3 * n + l * (2 * n)
/-- Base address of the `d` heavy-flat indicator arrays. -/
abbrev patIsHeavyBase (b d e n : ℕ) : ℕ := b + 3 * n + patNumFuncs d e * (2 * n)
/-- Base address of stage `k0 + 1` heavy-flat indicator array. -/
abbrev patIsHeavy (b d e n k0 : ℕ) : ℕ := b + 3 * n + patNumFuncs d e * (2 * n) + k0 * n
/-- Current-stage `k`-flat run-end array base address. -/
abbrev patFlatEnd (b d e n : ℕ) : ℕ := b + 3 * n + patNumFuncs d e * (2 * n) + d * n
/-- Current-stage masked `(k + 1)`-flat end array base address. -/
abbrev patGEnd (b d e n : ℕ) : ℕ := b + 3 * n + patNumFuncs d e * (2 * n) + d * n + n
/-- Current-stage heavy-flat representative indicator array base address. -/
abbrev patHeavyRep (b d e n : ℕ) : ℕ := b + 3 * n + patNumFuncs d e * (2 * n) + d * n + 2 * n
/-- Scratch representative buffer used during non-representative flat marking. -/
abbrev patDummyRep (b d e n : ℕ) : ℕ := b + 3 * n + patNumFuncs d e * (2 * n) + d * n + 3 * n
/-- Scratch heavy-indicator buffer used during `(k + 1)`-flat marking. -/
abbrev patDummyHeavy (b d e n : ℕ) : ℕ := b + 3 * n + patNumFuncs d e * (2 * n) + d * n + 4 * n
/-- Next-heavy-representative jump table base address. -/
abbrev patNextHeavy (b d e n : ℕ) : ℕ := b + 3 * n + patNumFuncs d e * (2 * n) + d * n + 5 * n
/-- Batch first-endpoint (`u`) pair buffer base address. -/
abbrev patQU (b d e n : ℕ) : ℕ := b + 3 * n + patNumFuncs d e * (2 * n) + d * n + 6 * n + 1
/-- Batch second-endpoint (`wH`) pair buffer base address. -/
abbrev patQW (b d e n : ℕ) : ℕ := b + 3 * n + patNumFuncs d e * (2 * n) + d * n + 7 * n + 1
/-- Radix-sort index buffer base address (`2 * n` words). -/
abbrev patArr (b d e n : ℕ) : ℕ := b + 3 * n + patNumFuncs d e * (2 * n) + d * n + 8 * n + 1
/-- Radix-sort scratch buffer base address (`2 * n` words). -/
abbrev patTmp2 (b d e n : ℕ) : ℕ := b + 3 * n + patNumFuncs d e * (2 * n) + d * n + 10 * n + 1
/-- Counting-sort histogram buffer base address (`n` words). -/
abbrev patCnt (b d e n : ℕ) : ℕ := b + 3 * n + patNumFuncs d e * (2 * n) + d * n + 12 * n + 1
/-- `d`-word key-pointer table base address for `lookupDProg`. -/
abbrev patKeyPtrs (b d e n : ℕ) : ℕ := b + 3 * n + patNumFuncs d e * (2 * n) + d * n + 13 * n + 1
/-- Base address of the `patCardOf d e` match-result buffers. -/
abbrev patMatchBase (b d e n : ℕ) : ℕ :=
  b + 3 * n + patNumFuncs d e * (2 * n) + d * n + 13 * n + 1 + d
/-- Base address of the `m`-th match-result buffer (`n` words). -/
abbrev patMatch (b d e n m : ℕ) : ℕ :=
  b + 3 * n + patNumFuncs d e * (2 * n) + d * n + 13 * n + 1 + d + m * n
/-- Length-prefixed output batch buffer base address. -/
abbrev patOut (b d e n : ℕ) : ℕ :=
  b + 3 * n + patNumFuncs d e * (2 * n) + d * n + 13 * n + 1 + d + patCardOf d e * n
/-- Total allocated scratch size `O_{d,e}(n)`. -/
abbrev patAllocSz (d e n : ℕ) : ℕ :=
  3 * n + patNumFuncs d e * (2 * n) + d * n + 13 * n + 1 + d +
    patCardOf d e * n + patCardOf d e * n + patNumFuncs d e + patCardOf d e + 20

theorem patNumFuncs_val (d e : ℕ) : patNumFuncs d e = (2 + e) * d := rfl
theorem patCardOf_val (d e : ℕ) : patCardOf d e = d + 1 + e := rfl
theorem patRaw_addr (b : ℕ) : patRaw b = b := rfl
theorem patOrd_addr (b n : ℕ) : patOrd b n = b + n := rfl
theorem patTmp1_addr (b n : ℕ) : patTmp1 b n = b + 2 * n := rfl
theorem patLblBase_addr (b n : ℕ) : patLblBase b n = b + 3 * n := rfl
theorem patLbl_addr (b n l : ℕ) : patLbl b n l = b + 3 * n + l * (2 * n) := rfl
theorem patIsHeavyBase_addr (b d e n : ℕ) :
    patIsHeavyBase b d e n = b + 3 * n + patNumFuncs d e * (2 * n) := rfl
theorem patIsHeavy_addr (b d e n k0 : ℕ) :
    patIsHeavy b d e n k0 = b + 3 * n + patNumFuncs d e * (2 * n) + k0 * n := rfl
theorem patFlatEnd_addr (b d e n : ℕ) :
    patFlatEnd b d e n = b + 3 * n + patNumFuncs d e * (2 * n) + d * n := rfl
theorem patGEnd_addr (b d e n : ℕ) :
    patGEnd b d e n = b + 3 * n + patNumFuncs d e * (2 * n) + d * n + n := rfl
theorem patHeavyRep_addr (b d e n : ℕ) :
    patHeavyRep b d e n = b + 3 * n + patNumFuncs d e * (2 * n) + d * n + 2 * n := rfl
theorem patDummyRep_addr (b d e n : ℕ) :
    patDummyRep b d e n = b + 3 * n + patNumFuncs d e * (2 * n) + d * n + 3 * n := rfl
theorem patDummyHeavy_addr (b d e n : ℕ) :
    patDummyHeavy b d e n = b + 3 * n + patNumFuncs d e * (2 * n) + d * n + 4 * n := rfl
theorem patNextHeavy_addr (b d e n : ℕ) :
    patNextHeavy b d e n = b + 3 * n + patNumFuncs d e * (2 * n) + d * n + 5 * n := rfl
theorem patQU_addr (b d e n : ℕ) :
    patQU b d e n = b + 3 * n + patNumFuncs d e * (2 * n) + d * n + 6 * n + 1 := rfl
theorem patQW_addr (b d e n : ℕ) :
    patQW b d e n = b + 3 * n + patNumFuncs d e * (2 * n) + d * n + 7 * n + 1 := rfl
theorem patArr_addr (b d e n : ℕ) :
    patArr b d e n = b + 3 * n + patNumFuncs d e * (2 * n) + d * n + 8 * n + 1 := rfl
theorem patTmp2_addr (b d e n : ℕ) :
    patTmp2 b d e n = b + 3 * n + patNumFuncs d e * (2 * n) + d * n + 10 * n + 1 := rfl
theorem patCnt_addr (b d e n : ℕ) :
    patCnt b d e n = b + 3 * n + patNumFuncs d e * (2 * n) + d * n + 12 * n + 1 := rfl
theorem patKeyPtrs_addr (b d e n : ℕ) :
    patKeyPtrs b d e n = b + 3 * n + patNumFuncs d e * (2 * n) + d * n + 13 * n + 1 := rfl
theorem patMatchBase_addr (b d e n : ℕ) :
    patMatchBase b d e n = b + 3 * n + patNumFuncs d e * (2 * n) + d * n + 13 * n + 1 + d := rfl
theorem patMatch_addr (b d e n m : ℕ) :
    patMatch b d e n m =
      b + 3 * n + patNumFuncs d e * (2 * n) + d * n + 13 * n + 1 + d + m * n := rfl
theorem patOut_addr (b d e n : ℕ) :
    patOut b d e n =
      b + 3 * n + patNumFuncs d e * (2 * n) + d * n + 13 * n + 1 + d + patCardOf d e * n := rfl
theorem patAllocSz_size (d e n : ℕ) :
    patAllocSz d e n =
      3 * n + patNumFuncs d e * (2 * n) + d * n + 13 * n + 1 + d +
        patCardOf d e * n + patCardOf d e * n + patNumFuncs d e + patCardOf d e + 20 := rfl

theorem two_mul_le_patNumFuncs (d e : ℕ) : 2 * d ≤ patNumFuncs d e := by
  dsimp only [patNumFuncs]; rw [Nat.add_mul]; exact Nat.le_add_right _ _

theorem two_mul_le_patAllocSz (d e n : ℕ) : 2 * n ≤ patAllocSz d e n := by
  dsimp only [patAllocSz]; omega

theorem patLbl_end_le_isHeavyBase {b d e n l : ℕ} (hl : l < patNumFuncs d e) :
    patLbl b n l + 2 * n ≤ patIsHeavyBase b d e n := by
  have h1 : (l + 1) * (2 * n) ≤ patNumFuncs d e * (2 * n) := Nat.mul_le_mul_right _ hl
  rw [Nat.add_mul, one_mul] at h1
  dsimp only [patLbl, patIsHeavyBase]; omega

theorem patLbl_disjoint {b n l₁ l₂ : ℕ} (hne : l₁ ≠ l₂) :
    patLbl b n l₁ + 2 * n ≤ patLbl b n l₂ ∨ patLbl b n l₂ + 2 * n ≤ patLbl b n l₁ := by
  rcases lt_or_gt_of_ne hne with h | h
  · left
    have h1 : (l₁ + 1) * (2 * n) ≤ l₂ * (2 * n) := Nat.mul_le_mul_right _ h
    rw [Nat.add_mul, one_mul] at h1; dsimp only [patLbl]; omega
  · right
    have h1 : (l₂ + 1) * (2 * n) ≤ l₁ * (2 * n) := Nat.mul_le_mul_right _ h
    rw [Nat.add_mul, one_mul] at h1; dsimp only [patLbl]; omega

theorem patIsHeavy_end_le_flatEnd {b d e n k0 : ℕ} (hk : k0 < d) :
    patIsHeavy b d e n k0 + n ≤ patFlatEnd b d e n := by
  have h1 : (k0 + 1) * n ≤ d * n := Nat.mul_le_mul_right _ hk
  rw [Nat.add_mul, one_mul] at h1; dsimp only [patIsHeavy, patFlatEnd]; omega

theorem patMatch_end_le_out {b d e n m : ℕ} (hm : m < patCardOf d e) :
    patMatch b d e n m + n ≤ patOut b d e n := by
  have h1 : (m + 1) * n ≤ patCardOf d e * n := Nat.mul_le_mul_right _ hm
  rw [Nat.add_mul, one_mul] at h1; dsimp only [patMatch, patOut]; omega

theorem patMatch_disjoint {b d e n m₁ m₂ : ℕ} (hne : m₁ ≠ m₂) :
    patMatch b d e n m₁ + n ≤ patMatch b d e n m₂ ∨
      patMatch b d e n m₂ + n ≤ patMatch b d e n m₁ := by
  rcases lt_or_gt_of_ne hne with h | h
  · left
    have h1 : (m₁ + 1) * n ≤ m₂ * n := Nat.mul_le_mul_right _ h
    rw [Nat.add_mul, one_mul] at h1; dsimp only [patMatch]; omega
  · right
    have h1 : (m₂ + 1) * n ≤ m₁ * n := Nat.mul_le_mul_right _ h
    rw [Nat.add_mul, one_mul] at h1; dsimp only [patMatch]; omega

theorem patOut_end_le_alloc {b d e n : ℕ} :
    patOut b d e n + 1 + patCardOf d e * n ≤ b + patAllocSz d e n := by
  dsimp only [patOut, patAllocSz]; omega

/-- Framing predicate for lookup phases: preserves frontier, everything before `lblBase`, all
point halves `[0..n)` of all `L` label tables, all control/stage arrays in `[isHeavyBase, arr)`,
all match buffers `m' ≠ m` (in `[0, s)`), and `outBuf` onward. -/
@[expose] def PatPreserveExcept (b d e n m : ℕ) (s s' : Memory.State) : Prop :=
  s'.frontier = s.frontier ∧
  (∀ a < patLblBase b n, s'.mem a = s.mem a) ∧
  (∀ l < patNumFuncs d e, ∀ p < n, s'.mem (patLbl b n l + p) = s.mem (patLbl b n l + p)) ∧
  (∀ a, patIsHeavyBase b d e n ≤ a → a < patArr b d e n → s'.mem a = s.mem a) ∧
  (∀ m' < patCardOf d e, m' ≠ m → ∀ t < n,
    s'.mem (patMatch b d e n m' + t) = s.mem (patMatch b d e n m' + t)) ∧
  (∀ a, patOut b d e n ≤ a → s'.mem a = s.mem a)

/-- Stronger framing: preserves ALL match buffers (e.g. during key preparation). -/
@[expose] def PatPreserveAll (b d e n : ℕ) (s s' : Memory.State) : Prop :=
  s'.frontier = s.frontier ∧
  (∀ a < patLblBase b n, s'.mem a = s.mem a) ∧
  (∀ l < patNumFuncs d e, ∀ p < n, s'.mem (patLbl b n l + p) = s.mem (patLbl b n l + p)) ∧
  (∀ a, patIsHeavyBase b d e n ≤ a → a < patArr b d e n → s'.mem a = s.mem a) ∧
  (∀ m' < patCardOf d e, ∀ t < n,
    s'.mem (patMatch b d e n m' + t) = s.mem (patMatch b d e n m' + t)) ∧
  (∀ a, patOut b d e n ≤ a → s'.mem a = s.mem a)

theorem PatPreserveAll.refl (b d e n : ℕ) (s : Memory.State) : PatPreserveAll b d e n s s :=
  ⟨rfl, fun _ _ ↦ rfl, fun _ _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl, fun _ _ ↦ rfl⟩

theorem PatPreserveAll.trans {b d e n : ℕ} {s₁ s₂ s₃ : Memory.State}
    (h1 : PatPreserveAll b d e n s₁ s₂) (h2 : PatPreserveAll b d e n s₂ s₃) :
    PatPreserveAll b d e n s₁ s₃ :=
  ⟨h2.1.trans h1.1,
    fun a ha ↦ (h2.2.1 a ha).trans (h1.2.1 a ha),
    fun l hl p hp ↦ (h2.2.2.1 l hl p hp).trans (h1.2.2.1 l hl p hp),
    fun a h1a h2a ↦ (h2.2.2.2.1 a h1a h2a).trans (h1.2.2.2.1 a h1a h2a),
    fun m hm t ht ↦ (h2.2.2.2.2.1 m hm t ht).trans (h1.2.2.2.2.1 m hm t ht),
    fun a ha ↦ (h2.2.2.2.2.2 a ha).trans (h1.2.2.2.2.2 a ha)⟩

theorem PatPreserveAll.toExcept {b d e n m : ℕ} {s₁ s₂ : Memory.State}
    (h : PatPreserveAll b d e n s₁ s₂) : PatPreserveExcept b d e n m s₁ s₂ :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun m' hm' _ t ht ↦ h.2.2.2.2.1 m' hm' t ht, h.2.2.2.2.2⟩

theorem PatPreserveAll.transExcept {b d e n m : ℕ} {s₁ s₂ s₃ : Memory.State}
    (h1 : PatPreserveAll b d e n s₁ s₂) (h2 : PatPreserveExcept b d e n m s₂ s₃) :
    PatPreserveExcept b d e n m s₁ s₃ :=
  ⟨h2.1.trans h1.1,
    fun a ha ↦ (h2.2.1 a ha).trans (h1.2.1 a ha),
    fun l hl p hp ↦ (h2.2.2.1 l hl p hp).trans (h1.2.2.1 l hl p hp),
    fun a h1a h2a ↦ (h2.2.2.2.1 a h1a h2a).trans (h1.2.2.2.1 a h1a h2a),
    fun m' hm' hne t ht ↦ (h2.2.2.2.2.1 m' hm' hne t ht).trans (h1.2.2.2.2.1 m' hm' t ht),
    fun a ha ↦ (h2.2.2.2.2.2 a ha).trans (h1.2.2.2.2.2 a ha)⟩

theorem PatPreserveAll.ofModQueryHalf {b d e n l q : ℕ} {s s' : Memory.State}
    (hl : l < patNumFuncs d e) (hq : q ≤ n)
    (hm : ModifiesRange (patLbl b n l + n) q s s') : PatPreserveAll b d e n s s' := by
  have hle := patLbl_end_le_isHeavyBase (b := b) (d := d) (e := e) (n := n) hl
  refine ⟨hm.1, fun a ha ↦ hm.2 a (Or.inl (by dsimp only [patLbl, patLblBase] at ha ⊢; omega)), ?_,
    fun a h1 _ ↦ hm.2 a (Or.inr (by omega)),
    fun m' _ t _ ↦ hm.2 _ (Or.inr (by
      have : patIsHeavyBase b d e n ≤ patMatch b d e n m' := by
        dsimp only [patIsHeavyBase, patMatch]; omega
      omega)),
    fun a ha ↦ hm.2 a (Or.inr (by
      have : patIsHeavyBase b d e n ≤ patOut b d e n := by
        dsimp only [patIsHeavyBase, patOut]; omega
      omega))⟩
  intro l' hl' p hp
  by_cases hll : l' = l
  · subst hll; exact hm.2 _ (Or.inl (by omega))
  · rcases patLbl_disjoint (b := b) (n := n) hll with h | h
    · exact hm.2 _ (Or.inl (by omega))
    · exact hm.2 _ (Or.inr (by omega))

theorem PatPreserveAll.ofWriteKeyPtr {b d e n j v : ℕ} {s : Memory.State} (hj : j < d) :
    PatPreserveAll b d e n s ⟨Function.update s.mem (patKeyPtrs b d e n + j) v, s.frontier⟩ := by
  have h1 : patArr b d e n ≤ patKeyPtrs b d e n := by dsimp only [patArr, patKeyPtrs]; omega
  have h2 : patIsHeavyBase b d e n ≤ patArr b d e n := by dsimp only [patIsHeavyBase, patArr]; omega
  have h2b : patLblBase b n ≤ patIsHeavyBase b d e n := by
    dsimp only [patLblBase, patIsHeavyBase]; omega
  have h3 : patKeyPtrs b d e n + d ≤ patMatchBase b d e n := by
    dsimp only [patKeyPtrs, patMatchBase]; omega
  have h4 : patMatchBase b d e n ≤ patOut b d e n := by dsimp only [patMatchBase, patOut]; omega
  refine ⟨rfl,
    fun a ha ↦ Function.update_of_ne (by omega) v s.mem,
    fun l hl p hp ↦ Function.update_of_ne (by
      have := patLbl_end_le_isHeavyBase (b := b) (d := d) (e := e) (n := n) hl; omega) v s.mem,
    fun a _ ha2 ↦ Function.update_of_ne (by omega) v s.mem,
    fun m' _ t _ ↦ Function.update_of_ne (by
      have : patMatchBase b d e n ≤ patMatch b d e n m' := by
        dsimp only [patMatchBase, patMatch]; omega
      omega) v s.mem,
    fun a ha ↦ Function.update_of_ne (by omega) v s.mem⟩

/-- Common precondition for `lookupDProg` inside our flat layout: all point halves of label tables
hold values `< n`, and `b + patAllocSz d e n ≤ s.frontier`. -/
@[expose] def PatLblsBounded (b d e n : ℕ) (s : Memory.State) : Prop :=
  0 < s.frontier ∧
  b + patAllocSz d e n ≤ s.frontier ∧
  (∀ l < patNumFuncs d e, ∀ p < n, s.mem (patLbl b n l + p) < n)

/-! ### Prefix Key-Pointer Initialization (`writePrefixKeyPtrsProg`) -/

private def writePrefixKeyStep (d e : ℕ) (env : (ℕ × ℕ) × ℕ) : Memory.Prog ℕ := do
  let _ ← Memory.read 0
  let b := env.1.1
  let n := env.1.2
  let c := env.2
  Memory.write (patKeyPtrs b d e n + c) (patLbl b n (2 * d - 1 - c))
  pure (c + 1)

/-- Fill `patKeyPtrs[c] = patLbl b n (2 * d - 1 - c)` for `c = 0..d-1` (order `σ_d, …, σ_1`). -/
def writePrefixKeyPtrsProg (d e : ℕ) (args : ℕ × ℕ) : Memory.Prog Unit := do
  let _ ← iterate (writePrefixKeyStep d e) args d 0
  pure ()

theorem writePrefixKeyPtrsProg_spec {w d e : ℕ} (hd : 1 ≤ d) (b n : ℕ) {s : Memory.State}
    (hfr0 : 0 < s.frontier) (hfr : b + patAllocSz d e n ≤ s.frontier)
    (hfit : Fits w (b + patAllocSz d e n)) :
    let s' := (Memory.spec 0).clientState s (writePrefixKeyPtrsProg d e (b, n))
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (writePrefixKeyPtrsProg d e (b, n))) ∧
    ModifiesRange (patKeyPtrs b d e n) d s s' ∧
    (∀ c < d, s'.mem (patKeyPtrs b d e n + c) = patLbl b n (2 * d - 1 - c)) ∧
    memoryCost (writePrefixKeyPtrsProg d e (b, n)) s ≤ 2 * d := by
  have hkp_end : patKeyPtrs b d e n + d ≤ b + patAllocSz d e n := by
    dsimp only [patKeyPtrs, patAllocSz]; omega
  have hloop : ∀ k c₀ u, c₀ + k = d →
      ModifiesRange (patKeyPtrs b d e n) d s u →
      (∀ c < c₀, u.mem (patKeyPtrs b d e n + c) = patLbl b n (2 * d - 1 - c)) →
      let u' := (Memory.spec 0).clientState u (iterate (writePrefixKeyStep d e) (b, n) k c₀)
      (Memory.spec w).ValidHistory u
        ((Memory.spec w).clientHistory u (iterate (writePrefixKeyStep d e) (b, n) k c₀)) ∧
      ModifiesRange (patKeyPtrs b d e n) d s u' ∧
      (∀ c < d, u'.mem (patKeyPtrs b d e n + c) = patLbl b n (2 * d - 1 - c)) ∧
      memoryCost (iterate (writePrefixKeyStep d e) (b, n) k c₀) u ≤ 2 * k := by
    intro k; induction k with
    | zero =>
      intro c₀ u hc hm hp
      exact ⟨validHistory_pure w u _, hm, fun c h ↦ hp c (by omega), by simp [iterate]⟩
    | succ k ih =>
      intro c₀ u hc hm hp
      have hl_lt : 2 * d - 1 - c₀ < patNumFuncs d e := by
        have := two_mul_le_patNumFuncs d e; omega
      have hlbl_le : patLbl b n (2 * d - 1 - c₀) ≤ b + patAllocSz d e n := by
        have h1 := patLbl_end_le_isHeavyBase (b := b) (d := d) (e := e) (n := n) hl_lt
        have h2 : patIsHeavyBase b d e n ≤ patKeyPtrs b d e n := by
          dsimp only [patIsHeavyBase, patKeyPtrs]; omega
        omega
      let u₁ : Memory.State :=
        ⟨Function.update u.mem (patKeyPtrs b d e n + c₀) (patLbl b n (2 * d - 1 - c₀)), u.frontier⟩
      have hv1 : (Memory.spec w).ValidHistory u
          ((Memory.spec w).clientHistory u (writePrefixKeyStep d e ((b, n), c₀))) := by
        unfold writePrefixKeyStep; dsimp only
        refine validHistory_read_bind (by rw [hm.1]; exact hfr0) ?_
        exact validHistory_write_bind (by rw [hm.1]; omega) (hfit.of_le hlbl_le)
          (validHistory_pure w _ _)
      have hst1 : (Memory.spec 0).clientState u (writePrefixKeyStep d e ((b, n), c₀)) = u₁ := by
        unfold writePrefixKeyStep; dsimp only
        rw [clientState_bind_read, clientState_bind_write, StateTransitionSpec.clientState_pure]
      have hres1 : (Memory.spec 0).clientResult u (writePrefixKeyStep d e ((b, n), c₀)) =
          c₀ + 1 := by
        unfold writePrefixKeyStep; dsimp only
        rw [clientResult_bind_read, clientResult_bind_write, StateTransitionSpec.clientResult_pure]
      have hc1 : memoryCost (writePrefixKeyStep d e ((b, n), c₀)) u = 2 := by
        unfold writePrefixKeyStep; dsimp only
        rw [memoryCost_bind', memoryCost_read, clientState_read, memoryCost_bind',
          memoryCost_write, memoryCost_pure]
      have hm1 : ModifiesRange (patKeyPtrs b d e n) d s u₁ :=
        hm.trans (ModifiesRange.write (by omega) (by omega))
      have hp1 : ∀ c < c₀ + 1, u₁.mem (patKeyPtrs b d e n + c) = patLbl b n (2 * d - 1 - c) :=
        fun c h ↦ by
          by_cases heq : c = c₀
          · subst heq; simp [u₁]
          · simp only [u₁, Function.update_of_ne (by omega :
              patKeyPtrs b d e n + c ≠ patKeyPtrs b d e n + c₀)]
            exact hp c (by omega)
      obtain ⟨hv2, hm2, hp2, hc2⟩ := ih (c₀ + 1) u₁ (by omega) hm1 hp1
      refine ⟨(validHistory_bind w _ _ u).mpr ⟨hv1, by
          rw [clientResult_width, clientState_width, hres1, hst1]; exact hv2⟩,
        by rw [clientState_iterate_succ, hres1, hst1]; exact hm2,
        by rw [clientState_iterate_succ, hres1, hst1]; exact hp2, ?_⟩
      rw [show iterate (writePrefixKeyStep d e) (b, n) (k + 1) c₀ =
          (writePrefixKeyStep d e ((b, n), c₀)).bind (iterate (writePrefixKeyStep d e) (b, n) k)
          from rfl,
        memoryCost_bind, hres1, hst1]
      omega
  obtain ⟨hv, hm, hp, hc⟩ := hloop d 0 s (by omega) (ModifiesRange.refl _ _ _) (fun _ h ↦ by omega)
  unfold writePrefixKeyPtrsProg
  refine ⟨validHistory_bind_step hv (validHistory_pure w _ _),
    by rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_pure]; exact hm,
    by intro c h; rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_pure]
       exact hp c h,
    by rw [memoryCost_bind', memoryCost_pure, Nat.add_zero]; exact hc⟩

/-- Named precondition for `writePrefixKeyPtrsProg_realizesBounded`. -/
@[expose] def WritePrefixKeyPre (d e w : ℕ) (args : ℕ × ℕ) (_ : Memory.State) : Prop :=
  1 ≤ d ∧ Fits w (args.1 + patAllocSz d e args.2)

theorem writePrefixKeyPtrsProg_realizesBounded (dim e : ℕ) :
    RealizesBounded .exact (writePrefixKeyPtrsProg dim e) WordEncoding.encode WordEncoding.encode
      (WritePrefixKeyPre dim e) (fun _ _ ↦ 0) := by
  unfold writePrefixKeyPtrsProg
  realize
  · have h2d := two_mul_le_patNumFuncs dim e
    exact h.2.of_le (by dsimp only [patAllocSz]; omega)
  · obtain ⟨hd, hfit⟩ := h
    have hkp_end : patKeyPtrs d.1 dim e d.2 + dim ≤ d.1 + patAllocSz dim e d.2 := by
      dsimp only [patKeyPtrs, patAllocSz]; omega
    have his_le : patIsHeavyBase d.1 dim e d.2 ≤ d.1 + patAllocSz dim e d.2 := by
      dsimp only [patIsHeavyBase, patAllocSz]; omega
    have h2d := two_mul_le_patNumFuncs dim e
    refine iterationSafe_of_stepInv _ _ w _ (fun k c _ ↦ c + k = dim) (fun k c _ hck ↦ ?_)
      (by omega)
    have hl_lt : 2 * dim - 1 - c < patNumFuncs dim e := by omega
    have hlbl := patLbl_end_le_isHeavyBase (b := d.1) (d := dim) (e := e) (n := d.2) hl_lt
    dsimp only [writePrefixKeyStep]
    refine ⟨?_, ?_⟩
    · repeat' apply And.intro
      all_goals first
        | omega
        | exact hfit.of_le (by dsimp only [patKeyPtrs, patLbl, patAllocSz] at *; omega)
    · rw [clientResult_bind_read, clientResult_bind_write, StateTransitionSpec.clientResult_pure]
      omega

/-! ### Runtime Arguments for Batched `d`-Key Lookups -/

/-- Runtime arguments `(b, n, q, stage)` for Stage-`stage` `p₁` lookup. -/
structure PatBatchStageArgs where
  /-- Workspace base address. -/ b : ℕ
  /-- Input point count `n`. -/ n : ℕ
  /-- Number of candidate pairs in the current batch. -/ q : ℕ
  /-- Current stage `k ∈ [1, d]`. -/ stage : ℕ

/-- Word-encoding equivalence for `PatBatchStageArgs`. -/
@[expose] def PatBatchStageArgs.equiv : PatBatchStageArgs ≃ ((ℕ × ℕ) × ℕ) × ℕ where
  toFun a := (((a.b, a.n), a.q), a.stage)
  invFun := fun (((b, n), q), st) ↦ ⟨b, n, q, st⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : WordEncoding PatBatchStageArgs := .ofEquiv PatBatchStageArgs.equiv

/-- Runtime arguments `(b, n, q)` for `p₀`, simplex vertices, and extra-point lookups. -/
structure PatBatchArgs where
  /-- Workspace base address. -/ b : ℕ
  /-- Input point count `n`. -/ n : ℕ
  /-- Number of candidate pairs in the current batch. -/ q : ℕ

/-- Word-encoding equivalence for `PatBatchArgs`. -/
@[expose] def PatBatchArgs.equiv : PatBatchArgs ≃ (ℕ × ℕ) × ℕ where
  toFun a := ((a.b, a.n), a.q)
  invFun := fun ((b, n), q) ↦ ⟨b, n, q⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : WordEncoding PatBatchArgs := .ofEquiv PatBatchArgs.equiv

/-! ### Helper: Build `LookupDValid` from Layout + Key Table Spec -/

theorem mk_lookupDValid {b d e n q m : ℕ} {s : Memory.State}
    (hq : q ≤ n) (hm : m < patCardOf d e)
    (hfr : b + patAllocSz d e n ≤ s.frontier)
    (hkp : ∀ c < d, ∃ l < patNumFuncs d e,
      s.mem (patKeyPtrs b d e n + c) = patLbl b n l ∧
      ∀ x < n + q, s.mem (patLbl b n l + x) < n) :
    LookupDValid ⟨patArr b d e n, patTmp2 b d e n, patCnt b d e n, patKeyPtrs b d e n,
      patMatch b d e n m, d, n, q⟩ s := by
  have hout := patOut_end_le_alloc (b := b) (d := d) (e := e) (n := n)
  have hm_end := patMatch_end_le_out (b := b) (d := d) (e := e) (n := n) hm
  refine ⟨by dsimp only [patArr, patAllocSz] at *; omega,
    by dsimp only [patTmp2, patAllocSz] at *; omega,
    by dsimp only [patCnt, patAllocSz] at *; omega,
    by dsimp only [patKeyPtrs, patAllocSz] at *; omega,
    by dsimp only; omega,
    Or.inl (by dsimp only [patTmp2, patArr]; omega),
    Or.inl (by dsimp only [patCnt, patArr]; omega),
    Or.inl (by dsimp only [patCnt, patTmp2]; omega),
    Or.inl (by dsimp only [patKeyPtrs, patArr]; omega),
    Or.inl (by dsimp only [patKeyPtrs, patTmp2]; omega),
    Or.inl (by dsimp only [patKeyPtrs, patCnt]; omega),
    Or.inl (by dsimp only [patMatch, patArr]; omega),
    Or.inl (by dsimp only [patMatch, patKeyPtrs]; omega), ?_⟩
  intro c hc
  obtain ⟨l, hl, hptr, hlt⟩ := hkp c hc
  have hle := patLbl_end_le_isHeavyBase (b := b) (d := d) (e := e) (n := n) hl
  have hih_le : patIsHeavyBase b d e n ≤ patArr b d e n := by
    dsimp only [patIsHeavyBase, patArr]; omega
  dsimp only
  rw [hptr]
  refine ⟨by have : patArr b d e n ≤ b + patAllocSz d e n := by
               dsimp only [patArr, patAllocSz]; omega
             omega,
    Or.inl (by omega),
    Or.inl (by have : patArr b d e n ≤ patTmp2 b d e n := by dsimp only [patArr, patTmp2]; omega
               omega),
    Or.inl (by have : patArr b d e n ≤ patCnt b d e n := by dsimp only [patArr, patCnt]; omega
               omega),
    Or.inl (by have : patArr b d e n ≤ patMatch b d e n m := by dsimp only [patArr, patMatch]; omega
               omega),
    hlt⟩

theorem lookupD_preserveExcept {b d e n q m : ℕ} {s s' : Memory.State}
    (hq : q ≤ n) (hm : m < patCardOf d e)
    (hfr : s'.frontier = s.frontier)
    (hmem : ∀ a,
      (a < patArr b d e n ∨ patArr b d e n + (n + q) ≤ a) →
      (a < patTmp2 b d e n ∨ patTmp2 b d e n + (n + q) ≤ a) →
      (a < patCnt b d e n ∨ patCnt b d e n + n ≤ a) →
      (a < patMatch b d e n m ∨ patMatch b d e n m + q ≤ a) →
      s'.mem a = s.mem a) :
    PatPreserveExcept b d e n m s s' := by
  have h1 : patIsHeavyBase b d e n ≤ patArr b d e n := by dsimp only [patIsHeavyBase, patArr]; omega
  have h2 : patLblBase b n ≤ patIsHeavyBase b d e n := by
    dsimp only [patLblBase, patIsHeavyBase]; omega
  have h3 : patArr b d e n + 2 * n ≤ patTmp2 b d e n := by dsimp only [patArr, patTmp2]; omega
  have h4 : patTmp2 b d e n + 2 * n ≤ patCnt b d e n := by dsimp only [patTmp2, patCnt]; omega
  have h5 : patCnt b d e n + n ≤ patMatchBase b d e n := by dsimp only [patCnt, patMatchBase]; omega
  have h6 : patMatchBase b d e n ≤ patMatch b d e n m := by
    dsimp only [patMatchBase, patMatch]; omega
  have h7 := patMatch_end_le_out (b := b) (d := d) (e := e) (n := n) hm
  refine ⟨hfr,
    fun a ha ↦ hmem a (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
      (Or.inl (by omega)),
    fun l hl p hp ↦ by
      have := patLbl_end_le_isHeavyBase (b := b) (d := d) (e := e) (n := n) hl
      exact hmem _ (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)),
    fun a _ ha2 ↦ hmem a (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
      (Or.inl (by omega)),
    fun m' hm' hne t ht ↦ by
      have hmb : patMatchBase b d e n ≤ patMatch b d e n m' := by
        dsimp only [patMatchBase, patMatch]; omega
      exact hmem _ (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega)) (by
        rcases patMatch_disjoint (b := b) (d := d) (e := e) (n := n) hne with h | h
        · exact Or.inl (by omega)
        · exact Or.inr (by omega)),
    fun a ha ↦ hmem a (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega))
      (Or.inr (by omega))⟩

/-! ### Stage Lookup 1: `p₁` (`lookupP1Prog`) -/

/-- Functional index for key `j < d` of the `p₁` lookup at `stage ∈ [1, d]`. -/
@[expose] def p1KeyFunc (d stage j : ℕ) : ℕ :=
  if j = 0 then d + stage - 1 else j

theorem p1KeyFunc_eq (d stage j : ℕ) :
    p1KeyFunc d stage j = if j = 0 then d + stage - 1 else j := rfl

private def prepP1KeyStep (d e : ℕ) (env : PatBatchStageArgs × ℕ) : Memory.Prog ℕ := do
  let _ ← Memory.read 0
  let a := env.1
  let j := env.2
  if j = 0 then
    let lbl := patLbl a.b a.n (d + a.stage - 1)
    Memory.write (patKeyPtrs a.b d e a.n) lbl
    fillQueryFromIdxProg ⟨patQW a.b d e a.n, lbl, a.n, a.q⟩
    pure (j + 1)
  else if j < a.stage then
    let lbl := patLbl a.b a.n j
    Memory.write (patKeyPtrs a.b d e a.n + j) lbl
    fillQueryFromIdxProg ⟨patQU a.b d e a.n, lbl, a.n, a.q⟩
    pure (j + 1)
  else
    let lbl := patLbl a.b a.n j
    Memory.write (patKeyPtrs a.b d e a.n + j) lbl
    fillQueryFromIdxProg ⟨patQW a.b d e a.n, lbl, a.n, a.q⟩
    pure (j + 1)

/-- Batched `d`-key lookup for `p₁` (writes `patMatch b d e n 1 [0..q)`). -/
def lookupP1Prog (d e : ℕ) (args : PatBatchStageArgs) : Memory.Prog Unit := do
  let _ ← iterate (prepP1KeyStep d e) args d 0
  lookupDProg ⟨patArr args.b d e args.n, patTmp2 args.b d e args.n, patCnt args.b d e args.n,
    patKeyPtrs args.b d e args.n, patMatch args.b d e args.n 1, d, args.n, args.q⟩

private theorem prepP1_spec {w d e : ℕ} (hd2 : 2 ≤ d) (args : PatBatchStageArgs)
    {s : Memory.State} (hst1 : 1 ≤ args.stage) (hstd : args.stage ≤ d) (hq : args.q ≤ args.n)
    (hlb : PatLblsBounded args.b d e args.n s) (hwf : Memory.WellFormed w s)
    (hfit : Fits w (args.b + patAllocSz d e args.n))
    (hqu : ∀ t < args.q, s.mem (patQU args.b d e args.n + t) < args.n)
    (hqw : ∀ t < args.q, s.mem (patQW args.b d e args.n + t) < args.n) :
    let s₁ := (Memory.spec 0).clientState s (iterate (prepP1KeyStep d e) args d 0)
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (iterate (prepP1KeyStep d e) args d 0)) ∧
    PatPreserveAll args.b d e args.n s s₁ ∧
    (∀ c < d, s₁.mem (patKeyPtrs args.b d e args.n + c) =
        patLbl args.b args.n (p1KeyFunc d args.stage c) ∧
      ∀ t < args.q, s₁.mem (patLbl args.b args.n (p1KeyFunc d args.stage c) + (args.n + t)) =
        s.mem (patLbl args.b args.n (p1KeyFunc d args.stage c) +
          s.mem ((if c = 0 then patQW args.b d e args.n
            else if c < args.stage then patQU args.b d e args.n
            else patQW args.b d e args.n) + t))) ∧
    memoryCost (iterate (prepP1KeyStep d e) args d 0) s ≤ d * (3 * args.q + 2) := by
  have hout := patOut_end_le_alloc (b := args.b) (d := d) (e := e) (n := args.n)
  have hfr := hlb.2.1
  have hloop : ∀ k j₀ u, j₀ + k = d →
      PatPreserveAll args.b d e args.n s u →
      Memory.WellFormed w u →
      (∀ c < j₀, u.mem (patKeyPtrs args.b d e args.n + c) =
          patLbl args.b args.n (p1KeyFunc d args.stage c) ∧
        ∀ t < args.q, u.mem (patLbl args.b args.n (p1KeyFunc d args.stage c) + (args.n + t)) =
          s.mem (patLbl args.b args.n (p1KeyFunc d args.stage c) +
            s.mem ((if c = 0 then patQW args.b d e args.n
              else if c < args.stage then patQU args.b d e args.n
              else patQW args.b d e args.n) + t))) →
      let u' := (Memory.spec 0).clientState u (iterate (prepP1KeyStep d e) args k j₀)
      (Memory.spec w).ValidHistory u
        ((Memory.spec w).clientHistory u (iterate (prepP1KeyStep d e) args k j₀)) ∧
      PatPreserveAll args.b d e args.n s u' ∧
      (∀ c < d, u'.mem (patKeyPtrs args.b d e args.n + c) =
          patLbl args.b args.n (p1KeyFunc d args.stage c) ∧
        ∀ t < args.q, u'.mem (patLbl args.b args.n (p1KeyFunc d args.stage c) + (args.n + t)) =
          s.mem (patLbl args.b args.n (p1KeyFunc d args.stage c) +
            s.mem ((if c = 0 then patQW args.b d e args.n
              else if c < args.stage then patQU args.b d e args.n
              else patQW args.b d e args.n) + t))) ∧
      memoryCost (iterate (prepP1KeyStep d e) args k j₀) u ≤ k * (3 * args.q + 2) := by
    intro k; induction k with
    | zero =>
      intro j₀ u hj hp _ hd
      exact ⟨validHistory_pure w u _, hp, fun c hc ↦ hd c (by omega), by simp [iterate]⟩
    | succ k ih =>
      intro j₀ u hj hp hwf_u hd
      let l := p1KeyFunc d args.stage j₀
      let src := if j₀ = 0 then patQW args.b d e args.n
        else if j₀ < args.stage then patQU args.b d e args.n
        else patQW args.b d e args.n
      have hl_lt : l < patNumFuncs d e := by
        have := two_mul_le_patNumFuncs d e; dsimp only [l, p1KeyFunc]; split_ifs <;> omega
      have hlbl_end := patLbl_end_le_isHeavyBase (b := args.b) (d := d) (e := e) (n := args.n) hl_lt
      obtain ⟨hsrc_ge, hsrc_le⟩ : patIsHeavyBase args.b d e args.n ≤ src ∧
          src + args.q ≤ patArr args.b d e args.n := by
        dsimp only [src]; split_ifs <;>
        · dsimp only [patIsHeavyBase, patArr, patQW, patQU]; omega
      have hkp_in : patKeyPtrs args.b d e args.n + j₀ < u.frontier := by
        rw [hp.1]
        have : patKeyPtrs args.b d e args.n + d ≤ args.b + patAllocSz d e args.n := by
          dsimp only [patKeyPtrs, patAllocSz]; omega
        omega
      have hlbl_fit : Fits w (patLbl args.b args.n l) := hfit.of_le (by
        have : patIsHeavyBase args.b d e args.n ≤ args.b + patAllocSz d e args.n := by
          dsimp only [patIsHeavyBase, patAllocSz]; omega
        omega)
      let u₀ : Memory.State :=
        ⟨Function.update u.mem (patKeyPtrs args.b d e args.n + j₀) (patLbl args.b args.n l),
          u.frontier⟩
      have hu0_wf : Memory.WellFormed w u₀ := by
        refine ⟨hwf_u.1, fun a ↦ ?_⟩
        by_cases ha : a = patKeyPtrs args.b d e args.n + j₀
        · subst ha; simp only [u₀, Function.update_self]; exact hlbl_fit
        · simp only [u₀, Function.update_of_ne ha]; exact hwf_u.2 a
      have hp0 : PatPreserveAll args.b d e args.n u u₀ :=
        PatPreserveAll.ofWriteKeyPtr (b := args.b) (d := d) (e := e) (n := args.n) (by omega)
      have hsrc_u0 : ∀ t < args.q, u₀.mem (src + t) = s.mem (src + t) := fun t ht ↦
        ((hp.trans hp0).2.2.2.1 (src + t) (by omega) (by omega))
      have hsrc_lt : ∀ t < args.q, u₀.mem (src + t) < args.n := fun t ht ↦ by
        rw [hsrc_u0 t ht]; dsimp only [src]; split_ifs
        · exact hqw t ht
        · exact hqu t ht
        · exact hqw t ht
      have hfr_u0 : u₀.frontier = s.frontier := (hp.trans hp0).1
      obtain ⟨hv_fq, hm_fq, hval_fq, hc_fq⟩ := fillQueryFromIdxProg_spec (w := w) (s := u₀)
        ⟨src, patLbl args.b args.n l, args.n, args.q⟩
        (by dsimp only; rw [hfr_u0]
            have : patArr args.b d e args.n ≤ args.b + patAllocSz d e args.n := by
              dsimp only [patArr, patAllocSz]; omega
            omega)
        (by dsimp only; rw [hfr_u0]
            have : patIsHeavyBase args.b d e args.n ≤ args.b + patAllocSz d e args.n := by
              dsimp only [patIsHeavyBase, patAllocSz]; omega
            omega)
        (Or.inr (by dsimp only; omega)) hsrc_lt hu0_wf
      dsimp only at hm_fq hval_fq hc_fq
      let u₁ := (Memory.spec 0).clientState u₀
        (fillQueryFromIdxProg ⟨src, patLbl args.b args.n l, args.n, args.q⟩)
      have hstep_eq : prepP1KeyStep d e (args, j₀) = (do
          let _ ← Memory.read 0
          Memory.write (patKeyPtrs args.b d e args.n + j₀) (patLbl args.b args.n l)
          fillQueryFromIdxProg ⟨src, patLbl args.b args.n l, args.n, args.q⟩
          pure (j₀ + 1)) := by
        unfold prepP1KeyStep; dsimp only [l, p1KeyFunc, src]
        by_cases hj0 : j₀ = 0
        · subst hj0; simp
        · by_cases hjs : j₀ < args.stage <;> simp [hj0, hjs]
      have hv1 : (Memory.spec w).ValidHistory u
          ((Memory.spec w).clientHistory u (prepP1KeyStep d e (args, j₀))) := by
        rw [hstep_eq]
        refine validHistory_read_bind (by rw [hp.1]; exact hlb.1) ?_
        refine validHistory_write_bind hkp_in hlbl_fit ?_
        exact validHistory_bind_step hv_fq (validHistory_pure w _ _)
      have hst1 : (Memory.spec 0).clientState u (prepP1KeyStep d e (args, j₀)) = u₁ := by
        rw [hstep_eq, clientState_bind_read, clientState_bind_write,
          StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_pure]
      have hres1 : (Memory.spec 0).clientResult u (prepP1KeyStep d e (args, j₀)) = j₀ + 1 := by
        rw [hstep_eq, clientResult_bind_read, clientResult_bind_write,
          StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_pure]
      have hc1 : memoryCost (prepP1KeyStep d e (args, j₀)) u ≤ 3 * args.q + 2 := by
        rw [hstep_eq, memoryCost_bind', memoryCost_read, clientState_read, memoryCost_bind',
          memoryCost_write, clientState_write, memoryCost_bind', memoryCost_pure, Nat.add_zero]
        change 1 + (1 + memoryCost (fillQueryFromIdxProg ⟨src, patLbl args.b args.n l,
          args.n, args.q⟩) u₀) ≤ _
        omega
      have hp1 : PatPreserveAll args.b d e args.n s u₁ :=
        (hp.trans hp0).trans (PatPreserveAll.ofModQueryHalf hl_lt hq hm_fq)
      have hwf1 : Memory.WellFormed w u₁ := wellFormed_clientState _ hu0_wf hv_fq
      have hd1 : ∀ c < j₀ + 1, u₁.mem (patKeyPtrs args.b d e args.n + c) =
          patLbl args.b args.n (p1KeyFunc d args.stage c) ∧
        ∀ t < args.q, u₁.mem (patLbl args.b args.n (p1KeyFunc d args.stage c) + (args.n + t)) =
          s.mem (patLbl args.b args.n (p1KeyFunc d args.stage c) +
            s.mem ((if c = 0 then patQW args.b d e args.n
              else if c < args.stage then patQU args.b d e args.n
              else patQW args.b d e args.n) + t)) := by
        intro c hc
        have hkp_gt : patLbl args.b args.n l + args.n + args.q ≤ patKeyPtrs args.b d e args.n := by
          have : patIsHeavyBase args.b d e args.n ≤ patKeyPtrs args.b d e args.n := by
            dsimp only [patIsHeavyBase, patKeyPtrs]; omega
          omega
        rcases eq_or_lt_of_le (show c ≤ j₀ by omega) with rfl | hlt
        · refine ⟨?_, fun t ht ↦ ?_⟩
          · rw [hm_fq.2 _ (Or.inr (by omega))]; simp [u₀, l]
          · rw [hval_fq t ht, hsrc_u0 t ht]
            exact (hp.trans hp0).2.2.1 l hl_lt _ (by rw [← hsrc_u0 t ht]; exact hsrc_lt t ht)
        · have hne_l : p1KeyFunc d args.stage c ≠ l := by
            dsimp only [l, p1KeyFunc]; split_ifs <;> omega
          refine ⟨?_, fun t ht ↦ ?_⟩
          · rw [hm_fq.2 _ (Or.inr (by omega))]
            simp only [u₀, Function.update_of_ne (by omega :
              patKeyPtrs args.b d e args.n + c ≠ patKeyPtrs args.b d e args.n + j₀)]
            exact (hd c hlt).1
          · rw [hm_fq.2 _ (by
              rcases patLbl_disjoint (b := args.b) (n := args.n) hne_l with h | h
              · exact Or.inl (by omega)
              · exact Or.inr (by omega))]
            have hlt_c : p1KeyFunc d args.stage c < patNumFuncs d e := by
              have := two_mul_le_patNumFuncs d e; dsimp only [p1KeyFunc]; split_ifs <;> omega
            have hle_c := patLbl_end_le_isHeavyBase (b := args.b) (d := d) (e := e) (n := args.n)
              hlt_c
            have hne_kp : patLbl args.b args.n (p1KeyFunc d args.stage c) + (args.n + t) ≠
                patKeyPtrs args.b d e args.n + j₀ := by
              have : patIsHeavyBase args.b d e args.n ≤ patKeyPtrs args.b d e args.n := by
                dsimp only [patIsHeavyBase, patKeyPtrs]; omega
              omega
            simp only [u₀, Function.update_of_ne hne_kp]
            exact (hd c hlt).2 t ht
      obtain ⟨hv2, hp2, hd2, hc2⟩ := ih (j₀ + 1) u₁ (by omega) hp1 hwf1 hd1
      refine ⟨(validHistory_bind w _ _ u).mpr ⟨hv1, by
          rw [clientResult_width, clientState_width, hres1, hst1]; exact hv2⟩,
        by rw [clientState_iterate_succ, hres1, hst1]; exact hp2,
        by rw [clientState_iterate_succ, hres1, hst1]; exact hd2, ?_⟩
      rw [show iterate (prepP1KeyStep d e) args (k + 1) j₀ =
          (prepP1KeyStep d e (args, j₀)).bind (iterate (prepP1KeyStep d e) args k) from rfl,
        memoryCost_bind, hres1, hst1]
      have hmul : (k + 1) * (3 * args.q + 2) = k * (3 * args.q + 2) + (3 * args.q + 2) := by ring
      omega
  exact hloop d 0 s (by omega) (PatPreserveAll.refl _ _ _ _ _) hwf (fun _ h ↦ by omega)

/-- Full specification of `lookupP1Prog`. -/
theorem lookupP1Prog_spec {w d e : ℕ} (hd2 : 2 ≤ d) (args : PatBatchStageArgs)
    {s : Memory.State} (hst1 : 1 ≤ args.stage) (hstd : args.stage ≤ d) (hq : args.q ≤ args.n)
    (hlb : PatLblsBounded args.b d e args.n s) (hwf : Memory.WellFormed w s)
    (hfit : Fits w (args.b + patAllocSz d e args.n))
    (hqu : ∀ t < args.q, s.mem (patQU args.b d e args.n + t) < args.n)
    (hqw : ∀ t < args.q, s.mem (patQW args.b d e args.n + t) < args.n) :
    let s' := (Memory.spec 0).clientState s (lookupP1Prog d e args)
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (lookupP1Prog d e args)) ∧
    PatPreserveExcept args.b d e args.n 1 s s' ∧
    (∀ t < args.q,
      (s'.mem (patMatch args.b d e args.n 1 + t) = 0 →
        ∀ p < args.n, ¬ ∀ c < d,
          s.mem (patLbl args.b args.n (p1KeyFunc d args.stage c) + p) =
            s.mem (patLbl args.b args.n (p1KeyFunc d args.stage c) +
              s.mem ((if c = 0 then patQW args.b d e args.n
                else if c < args.stage then patQU args.b d e args.n
                else patQW args.b d e args.n) + t))) ∧
      (∀ p, s'.mem (patMatch args.b d e args.n 1 + t) = p + 1 →
        p < args.n ∧ ∀ c < d,
          s.mem (patLbl args.b args.n (p1KeyFunc d args.stage c) + p) =
            s.mem (patLbl args.b args.n (p1KeyFunc d args.stage c) +
              s.mem ((if c = 0 then patQW args.b d e args.n
                else if c < args.stage then patQU args.b d e args.n
                else patQW args.b d e args.n) + t)))) ∧
    memoryCost (lookupP1Prog d e args) s ≤ (35 * d + 6) * args.n + 3 * d := by
  obtain ⟨hv1, hp1, hk1, hc1⟩ := prepP1_spec hd2 args hst1 hstd hq hlb hwf hfit hqu hqw
  let s₁ := (Memory.spec 0).clientState s (iterate (prepP1KeyStep d e) args d 0)
  have hwf1 : Memory.WellFormed w s₁ := wellFormed_clientState _ hwf hv1
  have hldv : LookupDValid ⟨patArr args.b d e args.n, patTmp2 args.b d e args.n,
      patCnt args.b d e args.n, patKeyPtrs args.b d e args.n, patMatch args.b d e args.n 1,
      d, args.n, args.q⟩ s₁ := by
    refine mk_lookupDValid hq (by dsimp only [patCardOf]; omega) (by rw [hp1.1]; exact hlb.2.1) ?_
    intro c hc
    have hl_lt : p1KeyFunc d args.stage c < patNumFuncs d e := by
      have := two_mul_le_patNumFuncs d e; dsimp only [p1KeyFunc]; split_ifs <;> omega
    refine ⟨p1KeyFunc d args.stage c, hl_lt, (hk1 c hc).1, fun x hx ↦ ?_⟩
    by_cases hxn : x < args.n
    · rw [hp1.2.2.1 _ hl_lt x hxn]; exact hlb.2.2 _ hl_lt x hxn
    · have ht : x - args.n < args.q := by omega
      rw [show x = args.n + (x - args.n) by omega, (hk1 c hc).2 _ ht]
      apply hlb.2.2 _ hl_lt
      split_ifs
      · exact hqw _ ht
      · exact hqu _ ht
      · exact hqw _ ht
  have h2n_fit : Fits w (args.n + args.q) := hfit.of_le (by
    have := two_mul_le_patAllocSz d e args.n; omega)
  obtain ⟨hv2, hfr2, hmem2, hres2, hc2⟩ := lookupDProg_spec (w := w) (s := s₁)
    ⟨patArr args.b d e args.n, patTmp2 args.b d e args.n, patCnt args.b d e args.n,
      patKeyPtrs args.b d e args.n, patMatch args.b d e args.n 1, d, args.n, args.q⟩
    hldv hwf1 h2n_fit
  dsimp only at hfr2 hmem2 hres2 hc2
  unfold lookupP1Prog
  refine ⟨validHistory_bind_step hv1 (by rw [clientState_width]; exact hv2),
    by rw [StateTransitionSpec.clientState_bind]
       exact hp1.transExcept (lookupD_preserveExcept hq (by dsimp only [patCardOf]; omega)
         hfr2 hmem2),
    ?_, ?_⟩
  · intro t ht
    rw [StateTransitionSpec.clientState_bind]
    have hkeq : ∀ p < args.n, ∀ c < d,
        (s₁.mem (s₁.mem (patKeyPtrs args.b d e args.n + c) + (args.n + t)) =
          s₁.mem (s₁.mem (patKeyPtrs args.b d e args.n + c) + p)) ↔
        (s.mem (patLbl args.b args.n (p1KeyFunc d args.stage c) + p) =
          s.mem (patLbl args.b args.n (p1KeyFunc d args.stage c) +
            s.mem ((if c = 0 then patQW args.b d e args.n
              else if c < args.stage then patQU args.b d e args.n
              else patQW args.b d e args.n) + t))) := fun p hp c hc ↦ by
      have hl_lt : p1KeyFunc d args.stage c < patNumFuncs d e := by
        have := two_mul_le_patNumFuncs d e; dsimp only [p1KeyFunc]; split_ifs <;> omega
      rw [(hk1 c hc).1, (hk1 c hc).2 t ht, hp1.2.2.1 _ hl_lt p hp, eq_comm]
    obtain ⟨h0, h1⟩ := hres2 t ht
    exact ⟨fun hz p hp hall ↦ h0 hz p hp (fun c hc ↦ (hkeq p hp c hc).mpr (hall c hc)),
      fun p hp ↦ ⟨(h1 p hp).1, fun c hc ↦ (hkeq p (h1 p hp).1 c hc).mp ((h1 p hp).2 c hc)⟩⟩
  · rw [memoryCost_bind']
    change memoryCost (iterate (prepP1KeyStep d e) args d 0) s +
      memoryCost (lookupDProg ⟨patArr args.b d e args.n, patTmp2 args.b d e args.n,
        patCnt args.b d e args.n, patKeyPtrs args.b d e args.n, patMatch args.b d e args.n 1,
        d, args.n, args.q⟩) s₁ ≤ _
    have hmul1 : d * (3 * args.q + 2) ≤ 3 * d * args.n + 2 * d := by nlinarith
    have hmul2 : (14 * d + 3) * args.q ≤ (14 * d + 3) * args.n := Nat.mul_le_mul_left _ hq
    nlinarith

theorem PatPreserveExcept.preserves_lblsBounded {b d e n m : ℕ} {s s' : Memory.State}
    (hp : PatPreserveExcept b d e n m s s') (hlb : PatLblsBounded b d e n s) :
    PatLblsBounded b d e n s' :=
  ⟨by rw [hp.1]; exact hlb.1, by rw [hp.1]; exact hlb.2.1,
    fun l hl p hpn ↦ by rw [hp.2.2.1 l hl p hpn]; exact hlb.2.2 l hl p hpn⟩

theorem patMatch_end_le_alloc {b d e n m : ℕ} (hm : m < patCardOf d e) :
    patMatch b d e n m + n ≤ b + patAllocSz d e n := by
  have hout := patOut_end_le_alloc (b := b) (d := d) (e := e) (n := n)
  have hle : (m + 1) * n ≤ patCardOf d e * n := Nat.mul_le_mul_right n hm
  rw [Nat.add_mul, one_mul] at hle
  dsimp only [patOut, patMatch] at hout ⊢; omega

theorem patLbl_end_le_patMatch {b d e n l m : ℕ} (hl : l < patNumFuncs d e) :
    patLbl b n l + 2 * n ≤ patMatch b d e n m := by
  have h1 := patLbl_end_le_isHeavyBase (b := b) (d := d) (e := e) (n := n) hl
  have h2 : patIsHeavyBase b d e n ≤ patMatch b d e n m := by
    dsimp only [patIsHeavyBase, patMatch]; omega
  omega

/-- Named precondition for `lookupP1Prog_realizesBounded`. -/
@[expose] def LookupP1Pre (d e w : ℕ) (args : PatBatchStageArgs) (s : Memory.State) : Prop :=
  2 ≤ d ∧ 1 ≤ args.stage ∧ args.stage ≤ d ∧ args.q ≤ args.n ∧
  PatLblsBounded args.b d e args.n s ∧
  Fits w (args.b + patAllocSz d e args.n) ∧
  (∀ t < args.q, s.mem (patQU args.b d e args.n + t) < args.n) ∧
  (∀ t < args.q, s.mem (patQW args.b d e args.n + t) < args.n)

private theorem prepP1_lookupDValid {w d e : ℕ} (hd2 : 2 ≤ d) (args : PatBatchStageArgs)
    {s : Memory.State} (hst1 : 1 ≤ args.stage) (hstd : args.stage ≤ d) (hq : args.q ≤ args.n)
    (hlb : PatLblsBounded args.b d e args.n s) (hwf : Memory.WellFormed w s)
    (hfit : Fits w (args.b + patAllocSz d e args.n))
    (hqu : ∀ t < args.q, s.mem (patQU args.b d e args.n + t) < args.n)
    (hqw : ∀ t < args.q, s.mem (patQW args.b d e args.n + t) < args.n) :
    LookupDValid ⟨patArr args.b d e args.n, patTmp2 args.b d e args.n, patCnt args.b d e args.n,
      patKeyPtrs args.b d e args.n, patMatch args.b d e args.n 1, d, args.n, args.q⟩
      ((Memory.spec 0).clientState s (iterate (prepP1KeyStep d e) args d 0)) := by
  obtain ⟨_, hp1, hk1, _⟩ := prepP1_spec hd2 args hst1 hstd hq hlb hwf hfit hqu hqw
  refine mk_lookupDValid hq (by dsimp only [patCardOf]; omega) (by rw [hp1.1]; exact hlb.2.1) ?_
  intro c hc
  have hl_lt : p1KeyFunc d args.stage c < patNumFuncs d e := by
    have := two_mul_le_patNumFuncs d e; dsimp only [p1KeyFunc]; split_ifs <;> omega
  refine ⟨p1KeyFunc d args.stage c, hl_lt, (hk1 c hc).1, fun x hx ↦ ?_⟩
  by_cases hxn : x < args.n
  · rw [hp1.2.2.1 _ hl_lt x hxn]; exact hlb.2.2 _ hl_lt x hxn
  · have ht : x - args.n < args.q := by omega
    rw [show x = args.n + (x - args.n) by omega, (hk1 c hc).2 _ ht]
    apply hlb.2.2 _ hl_lt
    split_ifs
    · exact hqw _ ht
    · exact hqu _ ht
    · exact hqw _ ht

theorem lookupP1Prog_realizesBounded (dim e : ℕ) :
    RealizesBounded .exact (lookupP1Prog dim e) WordEncoding.encode WordEncoding.encode
      (LookupP1Pre dim e) (fun _ _ ↦ 0) := by
  have hfq := fillQueryFromIdxProg_realizesBounded
  have hld := lookupDProg_realizesBounded
  unfold lookupP1Prog
  realize
  · have h2d := two_mul_le_patNumFuncs dim e
    exact h.2.2.2.2.2.1.of_le (by dsimp only [patAllocSz]; omega)
  · obtain ⟨hd2, hst1, hstd, hq, hlb, hfit, hqu, hqw⟩ := h
    have hfr := hlb.2.1
    refine iterationSafe_of_stepInv _ _ w _
      (fun k j u ↦ j + k = dim ∧ PatPreserveAll d.b dim e d.n s u ∧ Memory.WellFormed w u)
      (fun k j u ⟨hjk, hp, hwfu⟩ ↦ ?_) ⟨by omega, PatPreserveAll.refl _ _ _ _ _, hmem⟩
    have hu_qu : ∀ t < d.q, u.mem (patQU d.b dim e d.n + t) < d.n := fun t ht ↦ by
      rw [hp.2.2.2.1 _ (by dsimp only [patIsHeavyBase, patQU]; omega)
        (by dsimp only [patQU, patArr]; omega)]
      exact hqu t ht
    have hu_qw : ∀ t < d.q, u.mem (patQW d.b dim e d.n + t) < d.n := fun t ht ↦ by
      rw [hp.2.2.2.1 _ (by dsimp only [patIsHeavyBase, patQW]; omega)
        (by dsimp only [patQW, patArr]; omega)]
      exact hqw t ht
    have hl_le : ∀ l < patNumFuncs dim e, patLbl d.b d.n l + 2 * d.n ≤
        d.b + patAllocSz dim e d.n := fun l hl ↦ by
      have h1 := patLbl_end_le_isHeavyBase (b := d.b) (d := dim) (e := e) (n := d.n) hl
      have h2 : patIsHeavyBase d.b dim e d.n ≤ d.b + patAllocSz dim e d.n := by
        dsimp only [patIsHeavyBase, patAllocSz]; omega
      omega
    have hdisj_qu : ∀ l < patNumFuncs dim e,
        patLbl d.b d.n l + (d.n + d.q) ≤ patQU d.b dim e d.n := fun l hl ↦ by
      have := patLbl_end_le_isHeavyBase (b := d.b) (d := dim) (e := e) (n := d.n) hl
      have : patIsHeavyBase d.b dim e d.n ≤ patQU d.b dim e d.n := by
        dsimp only [patIsHeavyBase, patQU]; omega
      omega
    have hdisj_qw : ∀ l < patNumFuncs dim e,
        patLbl d.b d.n l + (d.n + d.q) ≤ patQW d.b dim e d.n := fun l hl ↦ by
      have := patLbl_end_le_isHeavyBase (b := d.b) (d := dim) (e := e) (n := d.n) hl
      have : patIsHeavyBase d.b dim e d.n ≤ patQW d.b dim e d.n := by
        dsimp only [patIsHeavyBase, patQW]; omega
      omega
    have hqu_end : patQU d.b dim e d.n + d.q ≤ d.b + patAllocSz dim e d.n := by
      dsimp only [patQU, patAllocSz]; omega
    have hqw_end : patQW d.b dim e d.n + d.q ≤ d.b + patAllocSz dim e d.n := by
      dsimp only [patQW, patAllocSz]; omega
    have hkp_end : patKeyPtrs d.b dim e d.n + dim ≤ d.b + patAllocSz dim e d.n := by
      dsimp only [patKeyPtrs, patAllocSz]; omega
    have hlt_l0 : dim + d.stage - 1 < patNumFuncs dim e := by
      have := two_mul_le_patNumFuncs dim e; omega
    have hlt_lj : j < patNumFuncs dim e := by
      have := two_mul_le_patNumFuncs dim e; omega
    have hstep_branch : ∀ (l src : ℕ) (hl : l < patNumFuncs dim e)
        (hsrc_ge : patIsHeavyBase d.b dim e d.n ≤ src)
        (hsrc_le : src + d.q ≤ patArr d.b dim e d.n)
        (hsrc_lt : ∀ t < d.q, u.mem (src + t) < d.n),
        let u₀ : Memory.State :=
          ⟨Function.update u.mem (patKeyPtrs d.b dim e d.n + j) (patLbl d.b d.n l),
            u.frontier⟩
        PatPreserveAll d.b dim e d.n s
          ((Memory.spec 0).clientState u₀
            (fillQueryFromIdxProg ⟨src, patLbl d.b d.n l, d.n, d.q⟩)) ∧
        Memory.WellFormed w
          ((Memory.spec 0).clientState u₀
            (fillQueryFromIdxProg ⟨src, patLbl d.b d.n l, d.n, d.q⟩)) := by
      intro l src hl hsrc_ge hsrc_le hsrc_lt u₀
      have hp0 : PatPreserveAll d.b dim e d.n u u₀ :=
        PatPreserveAll.ofWriteKeyPtr (b := d.b) (d := dim) (e := e) (n := d.n) (by omega)
      have hwf0 : Memory.WellFormed w u₀ := by
        refine ⟨hwfu.1, fun a ↦ ?_⟩
        by_cases ha : a = patKeyPtrs d.b dim e d.n + j
        · subst ha; simp only [u₀, Function.update_self]
          exact hfit.of_le (by have := hl_le l hl; omega)
        · simp only [u₀, Function.update_of_ne ha]; exact hwfu.2 a
      have hle_l := patLbl_end_le_isHeavyBase (b := d.b) (d := dim) (e := e) (n := d.n) hl
      have harr_le : patArr d.b dim e d.n ≤ d.b + patAllocSz dim e d.n := by
        dsimp only [patArr, patAllocSz]; omega
      obtain ⟨hv_fq, hm_fq, _, _⟩ := fillQueryFromIdxProg_spec (w := w) (s := u₀)
        ⟨src, patLbl d.b d.n l, d.n, d.q⟩
        (by dsimp only; rw [hp0.1, hp.1]; omega)
        (by dsimp only; rw [hp0.1, hp.1]; have := hl_le l hl; omega)
        (Or.inr (by dsimp only; omega))
        (fun t ht ↦ by
          dsimp only at ht ⊢; rw [hp0.2.2.2.1 _ (by omega) (by omega)]; exact hsrc_lt t ht)
        hwf0
      exact ⟨(hp.trans hp0).trans (PatPreserveAll.ofModQueryHalf hl hq hm_fq),
        wellFormed_clientState _ hwf0 hv_fq⟩
    have h2d := two_mul_le_patNumFuncs dim e
    dsimp only [prepP1KeyStep]
    refine ⟨?_, ?_, ?_⟩
    · split_ifs with h0 hj
      · subst h0
        have hlbl_l0 := hl_le _ hlt_l0
        repeat' apply And.intro
        all_goals first
          | omega
          | exact hfit.of_le (by dsimp only [patKeyPtrs, patLbl, patQW, patAllocSz] at *; omega)
          | exact Or.inr (hdisj_qw _ hlt_l0)
          | (intro t ht
             rw [Function.update_of_ne (by dsimp only [patKeyPtrs, patQW]; omega)]
             exact hu_qw t ht)
      · have hlbl_lj := hl_le _ hlt_lj
        repeat' apply And.intro
        all_goals first
          | omega
          | exact hfit.of_le (by dsimp only [patKeyPtrs, patLbl, patQU, patAllocSz] at *; omega)
          | exact Or.inr (hdisj_qu _ hlt_lj)
          | (intro t ht
             rw [Function.update_of_ne (by dsimp only [patKeyPtrs, patQU]; omega)]
             exact hu_qu t ht)
      · have hlbl_lj := hl_le _ hlt_lj
        repeat' apply And.intro
        all_goals first
          | omega
          | exact hfit.of_le (by dsimp only [patKeyPtrs, patLbl, patQW, patAllocSz] at *; omega)
          | exact Or.inr (hdisj_qw _ hlt_lj)
          | (intro t ht
             rw [Function.update_of_ne (by dsimp only [patKeyPtrs, patQW]; omega)]
             exact hu_qw t ht)
    · rw [clientResult_bind_read]
      split_ifs <;>
        rw [clientResult_bind_write, StateTransitionSpec.clientResult_bind,
          StateTransitionSpec.clientResult_pure] <;> omega
    · rw [clientState_bind_read]
      split_ifs with h0 hj
      · subst h0
        rw [clientState_bind_write, StateTransitionSpec.clientState_bind,
          StateTransitionSpec.clientState_pure]
        have hstep0 := hstep_branch (dim + d.stage - 1) (patQW d.b dim e d.n) hlt_l0
          (by dsimp only [patIsHeavyBase, patQW]; omega)
          (by dsimp only [patQW, patArr]; omega) hu_qw
        simpa only [Nat.add_zero] using hstep0
      · rw [clientState_bind_write, StateTransitionSpec.clientState_bind,
          StateTransitionSpec.clientState_pure]
        exact hstep_branch j (patQU d.b dim e d.n) hlt_lj
          (by dsimp only [patIsHeavyBase, patQU]; omega)
          (by dsimp only [patQU, patArr]; omega) hu_qu
      · rw [clientState_bind_write, StateTransitionSpec.clientState_bind,
          StateTransitionSpec.clientState_pure]
        exact hstep_branch j (patQW d.b dim e d.n) hlt_lj
          (by dsimp only [patIsHeavyBase, patQW]; omega)
          (by dsimp only [patQW, patArr]; omega) hu_qw
  all_goals first
    | exact prepP1_lookupDValid h.1 d h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 hmem h.2.2.2.2.2.1
        h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2
    | (have hq := h.2.2.2.1; have hd2 := h.1
       have h2d := two_mul_le_patNumFuncs dim e
       have hm1 := patMatch_end_le_alloc (b := d.b) (d := dim) (e := e) (n := d.n) (m := 1)
         (by dsimp only [patCardOf]; omega)
       exact h.2.2.2.2.2.1.of_le (by
         dsimp only [patAllocSz, patOut, patMatch, patMatchBase, patKeyPtrs, patCnt, patTmp2,
           patArr] at *; omega))

/-! ### Stage-Independent Batched Anchor (`p₀`) Lookup (`lookupP0Prog`) -/

private def prepP0KeyStep (d e : ℕ) (env : PatBatchArgs × ℕ) : Memory.Prog ℕ := do
  let _ ← Memory.read 0
  let a := env.1
  let j := env.2
  let lbl := patLbl a.b a.n j
  Memory.write (patKeyPtrs a.b d e a.n + j) lbl
  if j = 0 then
    fillQueryFromIdxProg ⟨patQU a.b d e a.n, lbl, a.n, a.q⟩
    pure (j + 1)
  else
    fillQueryFromMatchProg ⟨patMatch a.b d e a.n 1, lbl, a.n, a.q⟩
    pure (j + 1)

/-- Batched `d`-key lookup for `p₀` (`y_0(u)` + `y_1(p₁), …, y_{d-1}(p₁)`), writing
`patMatch b d e n 0 [0..q)`. -/
def lookupP0Prog (d e : ℕ) (args : PatBatchArgs) : Memory.Prog Unit := do
  let _ ← iterate (prepP0KeyStep d e) args d 0
  lookupDProg ⟨patArr args.b d e args.n, patTmp2 args.b d e args.n, patCnt args.b d e args.n,
    patKeyPtrs args.b d e args.n, patMatch args.b d e args.n 0, d, args.n, args.q⟩

private theorem prepP0_spec {w d e : ℕ} (hd2 : 2 ≤ d) (args : PatBatchArgs)
    {s : Memory.State} (hq : args.q ≤ args.n)
    (hlb : PatLblsBounded args.b d e args.n s) (hwf : Memory.WellFormed w s)
    (hfit : Fits w (args.b + patAllocSz d e args.n))
    (hqu : ∀ t < args.q, s.mem (patQU args.b d e args.n + t) < args.n)
    (hm1 : ∀ t < args.q, s.mem (patMatch args.b d e args.n 1 + t) ≤ args.n) :
    let s₁ := (Memory.spec 0).clientState s (iterate (prepP0KeyStep d e) args d 0)
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (iterate (prepP0KeyStep d e) args d 0)) ∧
    PatPreserveAll args.b d e args.n s s₁ ∧
    (∀ c < d, s₁.mem (patKeyPtrs args.b d e args.n + c) = patLbl args.b args.n c ∧
      ∀ t < args.q, s₁.mem (patLbl args.b args.n c + (args.n + t)) =
        if c = 0 then s.mem (patLbl args.b args.n 0 + s.mem (patQU args.b d e args.n + t))
        else if s.mem (patMatch args.b d e args.n 1 + t) = 0 then 0
        else s.mem (patLbl args.b args.n c + (s.mem (patMatch args.b d e args.n 1 + t) - 1))) ∧
    memoryCost (iterate (prepP0KeyStep d e) args d 0) s ≤ d * (3 * args.q + 2) := by
  have hout := patOut_end_le_alloc (b := args.b) (d := d) (e := e) (n := args.n)
  have hfr := hlb.2.1
  have hloop : ∀ k j₀ u, j₀ + k = d →
      PatPreserveAll args.b d e args.n s u →
      Memory.WellFormed w u →
      (∀ c < j₀, u.mem (patKeyPtrs args.b d e args.n + c) = patLbl args.b args.n c ∧
        ∀ t < args.q, u.mem (patLbl args.b args.n c + (args.n + t)) =
          if c = 0 then s.mem (patLbl args.b args.n 0 + s.mem (patQU args.b d e args.n + t))
          else if s.mem (patMatch args.b d e args.n 1 + t) = 0 then 0
          else s.mem (patLbl args.b args.n c + (s.mem (patMatch args.b d e args.n 1 + t) - 1))) →
      let u' := (Memory.spec 0).clientState u (iterate (prepP0KeyStep d e) args k j₀)
      (Memory.spec w).ValidHistory u
        ((Memory.spec w).clientHistory u (iterate (prepP0KeyStep d e) args k j₀)) ∧
      PatPreserveAll args.b d e args.n s u' ∧
      (∀ c < d, u'.mem (patKeyPtrs args.b d e args.n + c) = patLbl args.b args.n c ∧
        ∀ t < args.q, u'.mem (patLbl args.b args.n c + (args.n + t)) =
          if c = 0 then s.mem (patLbl args.b args.n 0 + s.mem (patQU args.b d e args.n + t))
          else if s.mem (patMatch args.b d e args.n 1 + t) = 0 then 0
          else s.mem (patLbl args.b args.n c + (s.mem (patMatch args.b d e args.n 1 + t) - 1))) ∧
      memoryCost (iterate (prepP0KeyStep d e) args k j₀) u ≤ k * (3 * args.q + 2) := by
    intro k; induction k with
    | zero =>
      intro j₀ u hj hp _ hd
      exact ⟨validHistory_pure w u _, hp, fun c hc ↦ hd c (by omega), by simp [iterate]⟩
    | succ k ih =>
      intro j₀ u hj hp hwf_u hd
      have hl_lt : j₀ < patNumFuncs d e := by have := two_mul_le_patNumFuncs d e; omega
      have hlbl_end := patLbl_end_le_isHeavyBase (b := args.b) (d := d) (e := e) (n := args.n) hl_lt
      have hkp_in : patKeyPtrs args.b d e args.n + j₀ < u.frontier := by
        rw [hp.1]
        have : patKeyPtrs args.b d e args.n + d ≤ args.b + patAllocSz d e args.n := by
          dsimp only [patKeyPtrs, patAllocSz]; omega
        omega
      have hlbl_le : patLbl args.b args.n j₀ + 2 * args.n ≤ args.b + patAllocSz d e args.n := by
        have : patIsHeavyBase args.b d e args.n ≤ args.b + patAllocSz d e args.n := by
          dsimp only [patIsHeavyBase, patAllocSz]; omega
        omega
      let u₀ : Memory.State :=
        ⟨Function.update u.mem (patKeyPtrs args.b d e args.n + j₀) (patLbl args.b args.n j₀),
          u.frontier⟩
      have hu0_wf : Memory.WellFormed w u₀ := by
        refine ⟨hwf_u.1, fun a ↦ ?_⟩
        by_cases ha : a = patKeyPtrs args.b d e args.n + j₀
        · subst ha; simp only [u₀, Function.update_self]; exact hfit.of_le (by omega)
        · simp only [u₀, Function.update_of_ne ha]; exact hwf_u.2 a
      have hp0 : PatPreserveAll args.b d e args.n u u₀ :=
        PatPreserveAll.ofWriteKeyPtr (b := args.b) (d := d) (e := e) (n := args.n) (by omega)
      have hfr_u0 : u₀.frontier = s.frontier := (hp.trans hp0).1
      have hstep_fq :
          let prog := if j₀ = 0 then
              fillQueryFromIdxProg ⟨patQU args.b d e args.n, patLbl args.b args.n j₀, args.n,
                args.q⟩
            else
              fillQueryFromMatchProg ⟨patMatch args.b d e args.n 1, patLbl args.b args.n j₀, args.n,
                args.q⟩
          let u₁ := (Memory.spec 0).clientState u₀ prog
          (Memory.spec w).ValidHistory u₀ ((Memory.spec w).clientHistory u₀ prog) ∧
          ModifiesRange (patLbl args.b args.n j₀ + args.n) args.q u₀ u₁ ∧
          (∀ t < args.q, u₁.mem (patLbl args.b args.n j₀ + (args.n + t)) =
            if j₀ = 0 then s.mem (patLbl args.b args.n 0 + s.mem (patQU args.b d e args.n + t))
            else if s.mem (patMatch args.b d e args.n 1 + t) = 0 then 0
            else s.mem (patLbl args.b args.n j₀ + (s.mem (patMatch args.b d e args.n 1 + t) - 1))) ∧
          memoryCost prog u₀ ≤ 3 * args.q := by
        by_cases hj0 : j₀ = 0
        · subst hj0
          simp only [↓reduceIte]
          have hqu_u0 : ∀ t < args.q, u₀.mem (patQU args.b d e args.n + t) =
              s.mem (patQU args.b d e args.n + t) := fun t ht ↦
            (hp.trans hp0).2.2.2.1 _ (by dsimp only [patIsHeavyBase, patQU]; omega)
              (by dsimp only [patQU, patArr]; omega)
          have hqu_le : patQU args.b d e args.n + args.q ≤ args.b + patAllocSz d e args.n := by
            dsimp only [patQU, patAllocSz]; omega
          have hqu_ge : patIsHeavyBase args.b d e args.n ≤ patQU args.b d e args.n := by
            dsimp only [patIsHeavyBase, patQU]; omega
          obtain ⟨hv_f, hm_f, hval_f, hc_f⟩ := fillQueryFromIdxProg_spec (w := w) (s := u₀)
            ⟨patQU args.b d e args.n, patLbl args.b args.n 0, args.n, args.q⟩
            (by dsimp only; rw [hfr_u0]; omega) (by dsimp only; rw [hfr_u0]; omega)
            (Or.inr (by dsimp only; omega))
            (fun t ht ↦ by rw [hqu_u0 t ht]; exact hqu t ht) hu0_wf
          refine ⟨hv_f, hm_f, fun t ht ↦ ?_, hc_f⟩
          rw [hval_f t ht, hqu_u0 t ht, (hp.trans hp0).2.2.1 0 hl_lt _ (hqu t ht)]
        · simp only [hj0, ↓reduceIte]
          have hm1_u0 : ∀ t < args.q, u₀.mem (patMatch args.b d e args.n 1 + t) =
              s.mem (patMatch args.b d e args.n 1 + t) := fun t ht ↦
            (hp.trans hp0).2.2.2.2.1 1 (by dsimp only [patCardOf]; omega) t (by omega)
          have hdisj_m : patLbl args.b args.n j₀ + (args.n + args.q) ≤
              patMatch args.b d e args.n 1 := by
            have := patLbl_end_le_patMatch (b := args.b) (d := d) (e := e) (n := args.n) (m := 1)
              hl_lt
            omega
          have hm1_end : patMatch args.b d e args.n 1 + args.q ≤
              args.b + patAllocSz d e args.n := by
            have := patMatch_end_le_alloc (b := args.b) (d := d) (e := e) (n := args.n) (m := 1)
              (by dsimp only [patCardOf]; omega)
            omega
          obtain ⟨hv_f, hm_f, hval_f, hc_f⟩ := fillQueryFromMatchProg_spec (w := w) (s := u₀)
            ⟨patMatch args.b d e args.n 1, patLbl args.b args.n j₀, args.n, args.q⟩
            (by dsimp only; rw [hfr_u0]; omega) (by dsimp only; rw [hfr_u0]; omega)
            (Or.inr hdisj_m)
            (fun t ht ↦ by rw [hm1_u0 t ht]; exact hm1 t ht) hu0_wf
          refine ⟨hv_f, hm_f, fun t ht ↦ ?_, hc_f⟩
          rw [hval_f t ht, hm1_u0 t ht]
          split_ifs with hz
          · rfl
          · have hlt_m : s.mem (patMatch args.b d e args.n 1 + t) - 1 < args.n := by
              have := hm1 t ht; omega
            exact (hp.trans hp0).2.2.1 j₀ hl_lt _ hlt_m
      obtain ⟨hv_f, hm_f, hval_f, hc_f⟩ := hstep_fq
      let prog := if j₀ = 0 then
          fillQueryFromIdxProg ⟨patQU args.b d e args.n, patLbl args.b args.n j₀, args.n, args.q⟩
        else
          fillQueryFromMatchProg ⟨patMatch args.b d e args.n 1, patLbl args.b args.n j₀, args.n,
            args.q⟩
      let u₁ := (Memory.spec 0).clientState u₀ prog
      have hwf1 : Memory.WellFormed w u₁ := wellFormed_clientState _ hu0_wf hv_f
      have hp1 : PatPreserveAll args.b d e args.n s u₁ :=
        (hp.trans hp0).trans (PatPreserveAll.ofModQueryHalf hl_lt hq hm_f)
      have hstep_eq : prepP0KeyStep d e (args, j₀) = (do
          let _ ← Memory.read 0
          Memory.write (patKeyPtrs args.b d e args.n + j₀) (patLbl args.b args.n j₀)
          prog
          pure (j₀ + 1)) := by
        unfold prepP0KeyStep; dsimp only [prog]
        by_cases hj0 : j₀ = 0 <;> simp [hj0]
      have hv1 : (Memory.spec w).ValidHistory u
          ((Memory.spec w).clientHistory u (prepP0KeyStep d e (args, j₀))) := by
        rw [hstep_eq]
        refine validHistory_read_bind (by rw [hp.1]; exact hlb.1) ?_
        refine validHistory_write_bind hkp_in (hfit.of_le (by omega)) ?_
        exact validHistory_bind_step hv_f (validHistory_pure w _ _)
      have hst1 : (Memory.spec 0).clientState u (prepP0KeyStep d e (args, j₀)) = u₁ := by
        rw [hstep_eq, clientState_bind_read, clientState_bind_write,
          StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_pure]
      have hres1 : (Memory.spec 0).clientResult u (prepP0KeyStep d e (args, j₀)) = j₀ + 1 := by
        rw [hstep_eq, clientResult_bind_read, clientResult_bind_write,
          StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_pure]
      have hc1 : memoryCost (prepP0KeyStep d e (args, j₀)) u ≤ 3 * args.q + 2 := by
        rw [hstep_eq, memoryCost_bind', memoryCost_read, clientState_read, memoryCost_bind',
          memoryCost_write, clientState_write, memoryCost_bind', memoryCost_pure, Nat.add_zero]
        change 1 + (1 + memoryCost prog u₀) ≤ _
        dsimp only [prog]; omega
      have hd1 : ∀ c < j₀ + 1, u₁.mem (patKeyPtrs args.b d e args.n + c) = patLbl args.b args.n c ∧
          ∀ t < args.q, u₁.mem (patLbl args.b args.n c + (args.n + t)) =
            if c = 0 then s.mem (patLbl args.b args.n 0 + s.mem (patQU args.b d e args.n + t))
            else if s.mem (patMatch args.b d e args.n 1 + t) = 0 then 0
            else s.mem (patLbl args.b args.n c + (s.mem (patMatch args.b d e args.n 1 +
              t) - 1)) := by
        intro c hc
        have hkp_ge : patIsHeavyBase args.b d e args.n ≤ patKeyPtrs args.b d e args.n := by
          dsimp only [patIsHeavyBase, patKeyPtrs]; omega
        rcases eq_or_lt_of_le (show c ≤ j₀ by omega) with rfl | hlt
        · refine ⟨?_, hval_f⟩
          rw [hm_f.2 _ (Or.inr (by omega))]
          simp only [u₀, Function.update_self]
        · refine ⟨?_, fun t ht ↦ ?_⟩
          · rw [hm_f.2 _ (Or.inr (by omega))]
            simp only [u₀, Function.update_of_ne (by omega :
              patKeyPtrs args.b d e args.n + c ≠ patKeyPtrs args.b d e args.n + j₀)]
            exact (hd c hlt).1
          · rw [hm_f.2 _ (by
              rcases patLbl_disjoint (b := args.b) (n := args.n) (by omega : c ≠ j₀) with h | h
              · exact Or.inl (by omega)
              · exact Or.inr (by omega))]
            have hle_c := patLbl_end_le_isHeavyBase (b := args.b) (d := d) (e := e) (n := args.n)
              (by dsimp only [patNumFuncs]; nlinarith : c < patNumFuncs d e)
            simp only [u₀, Function.update_of_ne (by omega :
              patLbl args.b args.n c + (args.n + t) ≠ patKeyPtrs args.b d e args.n + j₀)]
            exact (hd c hlt).2 t ht
      obtain ⟨hv2, hp2, hd2, hc2⟩ := ih (j₀ + 1) u₁ (by omega) hp1 hwf1 hd1
      refine ⟨(validHistory_bind w _ _ u).mpr ⟨hv1, by
          rw [clientResult_width, clientState_width, hres1, hst1]; exact hv2⟩,
        by rw [clientState_iterate_succ, hres1, hst1]; exact hp2,
        by rw [clientState_iterate_succ, hres1, hst1]; exact hd2, ?_⟩
      rw [show iterate (prepP0KeyStep d e) args (k + 1) j₀ =
          (prepP0KeyStep d e (args, j₀)).bind (iterate (prepP0KeyStep d e) args k) from rfl,
        memoryCost_bind, hres1, hst1]
      have hmul : (k + 1) * (3 * args.q + 2) = k * (3 * args.q + 2) + (3 * args.q + 2) := by ring
      omega
  exact hloop d 0 s (by omega) (PatPreserveAll.refl _ _ _ _ _) hwf (fun _ h ↦ by omega)

private theorem prepP0_lookupDValid {w d e : ℕ} (hd2 : 2 ≤ d) (args : PatBatchArgs)
    {s : Memory.State} (hq : args.q ≤ args.n)
    (hlb : PatLblsBounded args.b d e args.n s) (hwf : Memory.WellFormed w s)
    (hfit : Fits w (args.b + patAllocSz d e args.n))
    (hqu : ∀ t < args.q, s.mem (patQU args.b d e args.n + t) < args.n)
    (hm1 : ∀ t < args.q, s.mem (patMatch args.b d e args.n 1 + t) ≤ args.n) :
    LookupDValid ⟨patArr args.b d e args.n, patTmp2 args.b d e args.n, patCnt args.b d e args.n,
      patKeyPtrs args.b d e args.n, patMatch args.b d e args.n 0, d, args.n, args.q⟩
      ((Memory.spec 0).clientState s (iterate (prepP0KeyStep d e) args d 0)) := by
  obtain ⟨_, hp1, hk1, _⟩ := prepP0_spec hd2 args hq hlb hwf hfit hqu hm1
  refine mk_lookupDValid hq (by dsimp only [patCardOf]; omega) (by rw [hp1.1]; exact hlb.2.1) ?_
  intro c hc
  have hl_lt : c < patNumFuncs d e := by have := two_mul_le_patNumFuncs d e; omega
  refine ⟨c, hl_lt, (hk1 c hc).1, fun x hx ↦ ?_⟩
  by_cases hxn : x < args.n
  · rw [hp1.2.2.1 _ hl_lt x hxn]; exact hlb.2.2 _ hl_lt x hxn
  · have ht : x - args.n < args.q := by omega
    rw [show x = args.n + (x - args.n) by omega, (hk1 c hc).2 _ ht]
    split_ifs with hc0 hm0
    · subst hc0; exact hlb.2.2 0 hl_lt _ (hqu _ ht)
    · omega
    · exact hlb.2.2 c hl_lt _ (by have := hm1 _ ht; omega)

/-- Full specification of `lookupP0Prog`. -/
theorem lookupP0Prog_spec {w d e : ℕ} (hd2 : 2 ≤ d) (args : PatBatchArgs)
    {s : Memory.State} (hq : args.q ≤ args.n)
    (hlb : PatLblsBounded args.b d e args.n s) (hwf : Memory.WellFormed w s)
    (hfit : Fits w (args.b + patAllocSz d e args.n))
    (hqu : ∀ t < args.q, s.mem (patQU args.b d e args.n + t) < args.n)
    (hm1 : ∀ t < args.q, s.mem (patMatch args.b d e args.n 1 + t) ≤ args.n) :
    let s' := (Memory.spec 0).clientState s (lookupP0Prog d e args)
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (lookupP0Prog d e args)) ∧
    PatPreserveExcept args.b d e args.n 0 s s' ∧
    (∀ t < args.q,
      (s'.mem (patMatch args.b d e args.n 0 + t) = 0 →
        ∀ p < args.n, ¬ ∀ c < d,
          s.mem (patLbl args.b args.n c + p) =
            if c = 0 then s.mem (patLbl args.b args.n 0 + s.mem (patQU args.b d e args.n + t))
            else if s.mem (patMatch args.b d e args.n 1 + t) = 0 then 0
            else s.mem (patLbl args.b args.n c + (s.mem (patMatch args.b d e args.n 1 + t) - 1))) ∧
      (∀ p, s'.mem (patMatch args.b d e args.n 0 + t) = p + 1 →
        p < args.n ∧ ∀ c < d,
          s.mem (patLbl args.b args.n c + p) =
            if c = 0 then s.mem (patLbl args.b args.n 0 + s.mem (patQU args.b d e args.n + t))
            else if s.mem (patMatch args.b d e args.n 1 + t) = 0 then 0
            else s.mem (patLbl args.b args.n c + (s.mem (patMatch args.b d e args.n 1 + t) - 1)))) ∧
    memoryCost (lookupP0Prog d e args) s ≤ (35 * d + 6) * args.n + 3 * d := by
  obtain ⟨hv1, hp1, hk1, hc1⟩ := prepP0_spec hd2 args hq hlb hwf hfit hqu hm1
  let s₁ := (Memory.spec 0).clientState s (iterate (prepP0KeyStep d e) args d 0)
  have hwf1 : Memory.WellFormed w s₁ := wellFormed_clientState _ hwf hv1
  have hldv := prepP0_lookupDValid hd2 args hq hlb hwf hfit hqu hm1
  have h2n_fit : Fits w (args.n + args.q) := hfit.of_le (by
    have := two_mul_le_patAllocSz d e args.n; omega)
  obtain ⟨hv2, hfr2, hmem2, hres2, hc2⟩ := lookupDProg_spec (w := w) (s := s₁)
    ⟨patArr args.b d e args.n, patTmp2 args.b d e args.n, patCnt args.b d e args.n,
      patKeyPtrs args.b d e args.n, patMatch args.b d e args.n 0, d, args.n, args.q⟩
    hldv hwf1 h2n_fit
  dsimp only at hfr2 hmem2 hres2 hc2
  unfold lookupP0Prog
  refine ⟨validHistory_bind_step hv1 (by rw [clientState_width]; exact hv2),
    by rw [StateTransitionSpec.clientState_bind]
       exact hp1.transExcept (lookupD_preserveExcept hq (by dsimp only [patCardOf]; omega)
         hfr2 hmem2),
    ?_, ?_⟩
  · intro t ht
    rw [StateTransitionSpec.clientState_bind]
    have hkeq : ∀ p < args.n, ∀ c < d,
        (s₁.mem (s₁.mem (patKeyPtrs args.b d e args.n + c) + (args.n + t)) =
          s₁.mem (s₁.mem (patKeyPtrs args.b d e args.n + c) + p)) ↔
        (s.mem (patLbl args.b args.n c + p) =
          if c = 0 then s.mem (patLbl args.b args.n 0 + s.mem (patQU args.b d e args.n + t))
          else if s.mem (patMatch args.b d e args.n 1 + t) = 0 then 0
          else s.mem (patLbl args.b args.n c + (s.mem (patMatch args.b d e args.n 1 + t) - 1))) :=
      fun p hp c hc ↦ by
        have hl_lt : c < patNumFuncs d e := by have := two_mul_le_patNumFuncs d e; omega
        rw [(hk1 c hc).1, (hk1 c hc).2 t ht, hp1.2.2.1 _ hl_lt p hp, eq_comm]
    obtain ⟨h0, h1⟩ := hres2 t ht
    exact ⟨fun hz p hp hall ↦ h0 hz p hp (fun c hc ↦ (hkeq p hp c hc).mpr (hall c hc)),
      fun p hp ↦ ⟨(h1 p hp).1, fun c hc ↦ (hkeq p (h1 p hp).1 c hc).mp ((h1 p hp).2 c hc)⟩⟩
  · rw [memoryCost_bind']
    change memoryCost (iterate (prepP0KeyStep d e) args d 0) s +
      memoryCost (lookupDProg ⟨patArr args.b d e args.n, patTmp2 args.b d e args.n,
        patCnt args.b d e args.n, patKeyPtrs args.b d e args.n, patMatch args.b d e args.n 0,
        d, args.n, args.q⟩) s₁ ≤ _
    have hmul1 : d * (3 * args.q + 2) ≤ 3 * d * args.n + 2 * d := by nlinarith
    have hmul2 : (14 * d + 3) * args.q ≤ (14 * d + 3) * args.n := Nat.mul_le_mul_left _ hq
    nlinarith

/-- Named precondition for `lookupP0Prog_realizesBounded`. -/
@[expose] def LookupP0Pre (d e w : ℕ) (args : PatBatchArgs) (s : Memory.State) : Prop :=
  2 ≤ d ∧ args.q ≤ args.n ∧
  PatLblsBounded args.b d e args.n s ∧
  Fits w (args.b + patAllocSz d e args.n) ∧
  (∀ t < args.q, s.mem (patQU args.b d e args.n + t) < args.n) ∧
  (∀ t < args.q, s.mem (patMatch args.b d e args.n 1 + t) ≤ args.n)

theorem lookupP0Prog_realizesBounded (dim e : ℕ) :
    RealizesBounded .exact (lookupP0Prog dim e) WordEncoding.encode WordEncoding.encode
      (LookupP0Pre dim e) (fun _ _ ↦ 0) := by
  have hfi := fillQueryFromIdxProg_realizesBounded
  have hfm := fillQueryFromMatchProg_realizesBounded
  have hld := lookupDProg_realizesBounded
  unfold lookupP0Prog
  realize
  · have h2d := two_mul_le_patNumFuncs dim e
    exact h.2.2.2.1.of_le (by dsimp only [patAllocSz]; omega)
  · obtain ⟨hd2, hq, hlb, hfit, hqu, hm1⟩ := h
    have hfr := hlb.2.1
    refine iterationSafe_of_stepInv _ _ w _
      (fun k j u ↦ j + k = dim ∧ PatPreserveAll d.b dim e d.n s u ∧ Memory.WellFormed w u)
      (fun k j u ⟨hjk, hp, hwfu⟩ ↦ ?_) ⟨by omega, PatPreserveAll.refl _ _ _ _ _, hmem⟩
    have hl_lt : j < patNumFuncs dim e := by have := two_mul_le_patNumFuncs dim e; omega
    have hl_le : patLbl d.b d.n j + 2 * d.n ≤ d.b + patAllocSz dim e d.n := by
      have h1 := patLbl_end_le_isHeavyBase (b := d.b) (d := dim) (e := e) (n := d.n) hl_lt
      have h2 : patIsHeavyBase d.b dim e d.n ≤ d.b + patAllocSz dim e d.n := by
        dsimp only [patIsHeavyBase, patAllocSz]; omega
      omega
    have hkp_end : patKeyPtrs d.b dim e d.n + dim ≤ d.b + patAllocSz dim e d.n := by
      dsimp only [patKeyPtrs, patAllocSz]; omega
    have hqu_end : patQU d.b dim e d.n + d.q ≤ d.b + patAllocSz dim e d.n := by
      dsimp only [patQU, patAllocSz]; omega
    have hm1_end : patMatch d.b dim e d.n 1 + d.q ≤ d.b + patAllocSz dim e d.n := by
      have := patMatch_end_le_alloc (b := d.b) (d := dim) (e := e) (n := d.n) (m := 1)
        (by dsimp only [patCardOf]; omega)
      omega
    have hdisj_qu : patLbl d.b d.n j + (d.n + d.q) ≤ patQU d.b dim e d.n := by
      have := patLbl_end_le_isHeavyBase (b := d.b) (d := dim) (e := e) (n := d.n) hl_lt
      have : patIsHeavyBase d.b dim e d.n ≤ patQU d.b dim e d.n := by
        dsimp only [patIsHeavyBase, patQU]; omega
      omega
    have hdisj_m1 : patLbl d.b d.n j + (d.n + d.q) ≤ patMatch d.b dim e d.n 1 := by
      have := patLbl_end_le_patMatch (b := d.b) (d := dim) (e := e) (n := d.n) (m := 1) hl_lt
      omega
    let u₀ : Memory.State :=
      ⟨Function.update u.mem (patKeyPtrs d.b dim e d.n + j) (patLbl d.b d.n j), u.frontier⟩
    have hp0 : PatPreserveAll d.b dim e d.n u u₀ :=
      PatPreserveAll.ofWriteKeyPtr (b := d.b) (d := dim) (e := e) (n := d.n) (by omega)
    have hwf0 : Memory.WellFormed w u₀ := by
      refine ⟨hwfu.1, fun a ↦ ?_⟩
      by_cases ha : a = patKeyPtrs d.b dim e d.n + j
      · subst ha; simp only [u₀, Function.update_self]; exact hfit.of_le (by omega)
      · simp only [u₀, Function.update_of_ne ha]; exact hwfu.2 a
    have hu0_qu : ∀ t < d.q, u₀.mem (patQU d.b dim e d.n + t) < d.n := fun t ht ↦ by
      rw [(hp.trans hp0).2.2.2.1 _ (by dsimp only [patIsHeavyBase, patQU]; omega)
        (by dsimp only [patQU, patArr]; omega)]
      exact hqu t ht
    have hu0_m1 : ∀ t < d.q, u₀.mem (patMatch d.b dim e d.n 1 + t) ≤ d.n := fun t ht ↦ by
      rw [(hp.trans hp0).2.2.2.2.1 1 (by dsimp only [patCardOf]; omega) t (by omega)]
      exact hm1 t ht
    have h2d := two_mul_le_patNumFuncs dim e
    dsimp only [prepP0KeyStep]
    refine ⟨?_, ?_, ?_⟩
    · repeat' apply And.intro
      all_goals first
        | exact hfit.of_le (by dsimp only [patKeyPtrs, patLbl, patAllocSz] at *; omega)
        | (split_ifs with h0
           · repeat' apply And.intro
             all_goals first
               | exact Or.inr hdisj_qu
               | exact hu0_qu
               | exact hfit.of_le (by
                   dsimp only [patQU, patLbl, patAllocSz] at *; omega)
           · repeat' apply And.intro
             all_goals first
               | exact Or.inr hdisj_m1
               | exact hu0_m1
               | exact hfit.of_le (by
                   dsimp only [patMatch, patLbl, patAllocSz] at *; omega))
    · rw [clientResult_bind_read, clientResult_bind_write]
      split_ifs <;>
        rw [StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_pure] <;> omega
    · rw [clientState_bind_read, clientState_bind_write]
      split_ifs with h0
      · rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_pure]
        obtain ⟨hv_f, hm_f, _, _⟩ := fillQueryFromIdxProg_spec (w := w) (s := u₀)
          ⟨patQU d.b dim e d.n, patLbl d.b d.n j, d.n, d.q⟩
          (by dsimp only; rw [(hp.trans hp0).1]; omega)
          (by dsimp only; rw [(hp.trans hp0).1]; omega)
          (Or.inr (by dsimp only; exact hdisj_qu)) hu0_qu hwf0
        exact ⟨(hp.trans hp0).trans (PatPreserveAll.ofModQueryHalf hl_lt hq hm_f),
          wellFormed_clientState _ hwf0 hv_f⟩
      · rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_pure]
        obtain ⟨hv_f, hm_f, _, _⟩ := fillQueryFromMatchProg_spec (w := w) (s := u₀)
          ⟨patMatch d.b dim e d.n 1, patLbl d.b d.n j, d.n, d.q⟩
          (by dsimp only; rw [(hp.trans hp0).1]; omega)
          (by dsimp only; rw [(hp.trans hp0).1]; omega)
          (Or.inr (by dsimp only; exact hdisj_m1)) hu0_m1 hwf0
        exact ⟨(hp.trans hp0).trans (PatPreserveAll.ofModQueryHalf hl_lt hq hm_f),
          wellFormed_clientState _ hwf0 hv_f⟩
  all_goals first
    | exact prepP0_lookupDValid h.1 d h.2.1 h.2.2.1 hmem h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2
    | (have hq := h.2.1; have hd2 := h.1
       have h2d := two_mul_le_patNumFuncs dim e
       have hm0 := patMatch_end_le_alloc (b := d.b) (d := dim) (e := e) (n := d.n) (m := 0)
         (by dsimp only [patCardOf]; omega)
       exact h.2.2.2.1.of_le (by
         dsimp only [patAllocSz, patOut, patMatch, patMatchBase, patKeyPtrs, patCnt, patTmp2,
           patArr] at *; omega))

end Papers.arxiv_2112_14980

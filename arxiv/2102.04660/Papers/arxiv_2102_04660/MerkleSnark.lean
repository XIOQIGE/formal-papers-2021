module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Drew Stone, "Trustless, privacy-preserving
   blockchain bridges", arXiv:2102.04660, https://arxiv.org/abs/2102.04660. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.Circuit.Composition
public import CslibFrontier.Crypto.Computational.MerkleTree.Binding
public import Papers.arxiv_2102_04660.Primitives
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import Mathlib.Data.List.GetD
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring

/-!
# Binary Merkle Trees, Arithmetic Circuits, and Proposition 1 (`arXiv:2102.04660`, Section 2.3)

This module formalizes Section 2.3 (`main.tex:136-165`) of Drew Stone, *Trustless,
privacy-preserving blockchain bridges* (`arXiv:2102.04660`):

- Fixed-height binary Merkle trees over a prime finite field `ZMod p`, with leaf insertion
  (`Add`), authentication paths (`path_I`), root recomputation (`Verify`), completeness of
  honest paths, and constructive hash-collision extraction on forged openings, plus direct
  bridges to `CslibFrontier`'s bit-string Merkle tree position-binding theorems.
- The single-root Merkle-membership zkSNARK relation `ℛ_{MR_I}` (`main.tex:146-152`) and the
  dual-root OR relation `ℛ_{MR_A} ∪ ℛ_{MR_B}` (`main.tex:158`).
- Explicit arithmetic-circuit constructions `singleMerkleCircuit` and `dualMerkleCircuit` in
  `Cslib.Circuits.Circuit (Cslib.Circuits.arithSignature (ZMod p))` given arithmetic circuits
  for the hash functions, with exact linear-in-`h` gate-count bounds and exact soundness and
  completeness equivalences over `ZMod p` (`[Fact p.Prime]`).
- **Definition 3 (`main.tex:140-156`)** and **Proposition 1 (`main.tex:159-164`)**: the
  `(Setup, Prove, Verify_Snark)` algorithms define a zkSNARK protocol preserving completeness,
  soundness, zero-knowledge, succinctness, witness-extractability, and
  simulation-extractability (for both single-root and dual-root OR relations).

## Main definitions

- `Papers.arxiv_2102_04660.FieldMerkleTree`, `MerklePath`, `MerkleWitness`: fixed-height
  field-valued Merkle tree, authentication path, and membership witness `(r, s, path)`.
- `Papers.arxiv_2102_04660.merkleRelation`, `dualMerkleRelation`: relations `ℛ_{MR}` and
  `ℛ_{MR_A} ∪ ℛ_{MR_B}`.
- `Papers.arxiv_2102_04660.singleMerkleCircuit`, `dualMerkleCircuit`: explicit arithmetic
  circuits over `ZMod p` verifying `merkleRelation` and `dualMerkleRelation`.
- `Papers.arxiv_2102_04660.merkleSnarkProtocol`, `dualMerkleSnarkProtocol`: Definition 3
  (`main.tex:140-156`) instantiated on the Merkle circuits.

## Main results

- `Papers.arxiv_2102_04660.verifyMerklePath_pathOf`: honest Merkle paths always verify.
- `Papers.arxiv_2102_04660.eq_leafAt_or_exists_compress_collision`: Merkle path binding
  (constructive compression-function collision extraction).
- `Papers.arxiv_2102_04660.bitMerkleVerify_honest`,
  `bitMerkle_positionBinding_of_hashFamily`: direct bridges to `CslibFrontier`'s bit-string
  Merkle path verification and position-binding theorems.
- `Papers.arxiv_2102_04660.singleMerkleCircuit_satisfied_iff`,
  `dualMerkleCircuit_satisfied_iff`: exact equivalence between arithmetic-circuit satisfaction
  and Merkle membership (single-root and dual-root OR).
- `Papers.arxiv_2102_04660.size_singleMerkleCircuit`, `size_dualMerkleCircuit`,
  `polynomiallyBounded_singleMerkleCircuit_size`, `polynomiallyBounded_dualMerkleCircuit_size`:
  explicit gate counts and polynomial-size preservation.
- `Papers.arxiv_2102_04660.proposition_1_merkle_snark_preserves_properties`,
  `proposition_1_dual_merkle_snark_preserves_properties`,
  `proposition_1_merkle_snark_simulation_extractable`,
  `proposition_1_dual_merkle_snark_simulation_extractable`: Proposition 1 (`main.tex:159-164`).
-/

public section

namespace Papers.arxiv_2102_04660

open Cslib.Circuits

/-! ### Fixed-Height Binary Merkle Trees over `ZMod p` -/

/-- A fixed-height binary Merkle tree instance `I` over `ZMod p` of height `h`, holding up to
`2 ^ h` inserted leaves (`main.tex:137-144`). -/
@[ext]
public structure FieldMerkleTree (p h : ℕ) where
  /-- Leaves inserted so far into the tree. -/
  leaves : List (ZMod p)
  /-- Capacity bound: at most `2 ^ h` leaves fit in a binary tree of height `h`. -/
  length_le : leaves.length ≤ 2 ^ h
  deriving DecidableEq

/-- The empty Merkle tree instance of height `h`. -/
public def FieldMerkleTree.empty (p h : ℕ) : FieldMerkleTree p h :=
  ⟨[], Nat.zero_le _⟩

@[simp]
public theorem FieldMerkleTree.empty_leaves (p h : ℕ) :
    (FieldMerkleTree.empty p h).leaves = [] := by rfl

/-- `Add(y, I)` (`main.tex:144`): appends leaf `y ∈ 𝔽_p` to `I` if capacity permits, returning
`(true, I')` on success or `(false, I)` when the tree is full. -/
public def FieldMerkleTree.add {p h : ℕ} (y : ZMod p) (I : FieldMerkleTree p h) :
    Bool × FieldMerkleTree p h :=
  if hlt : I.leaves.length < 2 ^ h then
    (true, ⟨I.leaves ++ [y], by simp only [List.length_append, List.length_singleton]; omega⟩)
  else
    (false, I)

/-- Adding a leaf below capacity succeeds and appends the leaf. -/
public theorem FieldMerkleTree.add_of_lt {p h : ℕ} {y : ZMod p} {I : FieldMerkleTree p h}
    (hlt : I.leaves.length < 2 ^ h) :
    (I.add y).1 = true ∧ (I.add y).2.leaves = I.leaves ++ [y] := by
  simp [FieldMerkleTree.add, hlt]

/-- Adding a leaf when full fails and leaves the tree unchanged. -/
public theorem FieldMerkleTree.add_of_ge {p h : ℕ} {y : ZMod p} {I : FieldMerkleTree p h}
    (hge : 2 ^ h ≤ I.leaves.length) :
    I.add y = (false, I) := by
  have hnot : ¬ I.leaves.length < 2 ^ h := by omega
  simp [FieldMerkleTree.add, hnot]

/-- The leaf stored at position `idx : Fin (2 ^ h)`, defaulting to `defaultLeaf` for empty
slots. -/
public def FieldMerkleTree.leafAt {p h : ℕ} (defaultLeaf : ZMod p)
    (I : FieldMerkleTree p h) (idx : Fin (2 ^ h)) : ZMod p :=
  I.leaves.getD idx.val defaultLeaf

/-- At any inserted position `i < I.leaves.length`, `leafAt` returns `I.leaves[i]`. -/
public theorem FieldMerkleTree.leafAt_of_lt {p h : ℕ} (defaultLeaf : ZMod p)
    (I : FieldMerkleTree p h) {i : ℕ} (hi : i < I.leaves.length) :
    I.leafAt defaultLeaf ⟨i, Nat.lt_of_lt_of_le hi I.length_le⟩ = I.leaves[i] := by
  unfold FieldMerkleTree.leafAt
  exact List.getD_eq_getElem I.leaves defaultLeaf hi

/-- Bottom-up binary Merkle root over a full vector of `2 ^ h` leaves (`main.tex:137-139`). -/
public def merkleRootVec {p : ℕ} (compress : ZMod p → ZMod p → ZMod p) :
    {h : ℕ} → (Fin (2 ^ h) → ZMod p) → ZMod p
  | 0, f => f ⟨0, by norm_num⟩
  | h + 1, f =>
    merkleRootVec compress (h := h) fun i ↦
      compress (f ⟨2 * i.val, by have hi := i.isLt; have hp := pow_succ' 2 h; omega⟩)
        (f ⟨2 * i.val + 1, by have hi := i.isLt; have hp := pow_succ' 2 h; omega⟩)

/-- The Merkle root `MR_I` of a `FieldMerkleTree` instance `I` (`main.tex:139`). -/
public def FieldMerkleTree.root {p h : ℕ} (compress : ZMod p → ZMod p → ZMod p)
    (defaultLeaf : ZMod p) (I : FieldMerkleTree p h) : ZMod p :=
  merkleRootVec compress (I.leafAt defaultLeaf)

/-- A Merkle authentication path of height `h` (`path_I(y)`, `main.tex:139`): at each level
`j : Fin h` from leaves to root, `dirs j` indicates whether the current node is the right
child (`true`) or left child (`false`), and `siblings j` is its sibling digest. -/
@[ext]
public structure MerklePath (p h : ℕ) where
  /-- Direction bits (`false` = left child, `true` = right child) from leaf to root. -/
  dirs : Fin h → Bool
  /-- Sibling hash values along the path from leaf to root. -/
  siblings : Fin h → ZMod p
  deriving DecidableEq

/-- Decode the leaf position `Fin (2 ^ h)` from LSB-first direction bits `dirs : Fin h → Bool`. -/
public def indexOfDirs : {h : ℕ} → (Fin h → Bool) → Fin (2 ^ h)
  | 0, _ => ⟨0, by norm_num⟩
  | h + 1, dirs =>
    let k := indexOfDirs (h := h) (fun i ↦ dirs i.succ)
    ⟨2 * k.val + if dirs 0 then 1 else 0, by
      have hk := k.isLt
      have hp := pow_succ' 2 h
      cases hd : dirs 0
      · simp only [Bool.false_eq_true, ite_false]; omega
      · simp only [ite_true]; omega⟩

/-- Extract the authentication path for leaf position `idx : Fin (2 ^ h)` in a full height-`h`
leaf vector (`path_I`, `main.tex:139`). -/
public def merklePathVec {p : ℕ} (compress : ZMod p → ZMod p → ZMod p) :
    {h : ℕ} → (Fin (2 ^ h) → ZMod p) → Fin (2 ^ h) → MerklePath p h
  | 0, _, _ => ⟨Fin.elim0, Fin.elim0⟩
  | h + 1, f, idx =>
    let parent : Fin (2 ^ h) → ZMod p := fun i ↦
      compress (f ⟨2 * i.val, by have hi := i.isLt; have hp := pow_succ' 2 h; omega⟩)
        (f ⟨2 * i.val + 1, by have hi := i.isLt; have hp := pow_succ' 2 h; omega⟩)
    let tail := merklePathVec compress (h := h) parent
      ⟨idx.val / 2, by have hidx := idx.isLt; have hp := pow_succ' 2 h; omega⟩
    let d0 : Bool := decide (idx.val % 2 = 1)
    let sibIdx : Fin (2 ^ (h + 1)) :=
      if hmod : idx.val % 2 = 0 then
        ⟨idx.val + 1, by have hidx := idx.isLt; have hp := pow_succ' 2 h; omega⟩
      else
        ⟨idx.val - 1, by have hidx := idx.isLt; omega⟩
    ⟨Fin.cons d0 tail.dirs, Fin.cons (f sibIdx) tail.siblings⟩

/-- Extract the authentication path of leaf position `idx` in tree instance `I`. -/
public def FieldMerkleTree.pathOf {p h : ℕ} (compress : ZMod p → ZMod p → ZMod p)
    (defaultLeaf : ZMod p) (I : FieldMerkleTree p h) (idx : Fin (2 ^ h)) : MerklePath p h :=
  merklePathVec compress (I.leafAt defaultLeaf) idx

/-- Recompute the Merkle root `MR_B` from a leaf and its authentication path (`main.tex:145`). -/
public def recomputeRoot {p : ℕ} (compress : ZMod p → ZMod p → ZMod p) :
    {h : ℕ} → ZMod p → (Fin h → Bool) → (Fin h → ZMod p) → ZMod p
  | 0, leaf, _, _ => leaf
  | h + 1, leaf, dirs, sibs =>
    let next := if dirs 0 then compress (sibs 0) leaf else compress leaf (sibs 0)
    recomputeRoot compress (h := h) next (fun i ↦ dirs i.succ) (fun i ↦ sibs i.succ)

/-- `Verify(y, path, MR)` (`main.tex:145`): returns `true` iff recomputing the Merkle root from
`leaf` along `path` yields `root`. -/
public def verifyMerklePath {p h : ℕ} (compress : ZMod p → ZMod p → ZMod p)
    (leaf : ZMod p) (path : MerklePath p h) (root : ZMod p) : Bool :=
  decide (recomputeRoot compress leaf path.dirs path.siblings = root)

/-- Equivalence between Boolean `verifyMerklePath` and root equality. -/
public theorem verifyMerklePath_eq_true_iff {p h : ℕ}
    {compress : ZMod p → ZMod p → ZMod p} {leaf : ZMod p} {path : MerklePath p h}
    {root : ZMod p} :
    verifyMerklePath compress leaf path root = true ↔
      recomputeRoot compress leaf path.dirs path.siblings = root := by
  unfold verifyMerklePath
  exact decide_eq_true_iff

/-- The direction bits extracted by `merklePathVec` decode back to `idx`. -/
public theorem indexOfDirs_merklePathVec {p : ℕ} (compress : ZMod p → ZMod p → ZMod p) :
    ∀ {h : ℕ} (f : Fin (2 ^ h) → ZMod p) (idx : Fin (2 ^ h)),
      indexOfDirs (merklePathVec compress f idx).dirs = idx
  | 0, _, idx => by
    ext
    have hidx := idx.isLt
    change (0 : ℕ) = idx.val
    omega
  | h + 1, f, idx => by
    ext
    simp only [merklePathVec, indexOfDirs, Fin.cons_zero, Fin.cons_succ]
    have hidx := idx.isLt
    have hp := pow_succ' 2 h
    have ih := congrArg Fin.val (indexOfDirs_merklePathVec compress
      (fun i : Fin (2 ^ h) ↦
        compress (f ⟨2 * i.val, by have hi := i.isLt; omega⟩)
          (f ⟨2 * i.val + 1, by have hi := i.isLt; omega⟩))
      ⟨idx.val / 2, by omega⟩)
    dsimp only at ih
    rw [ih]
    by_cases hmod : idx.val % 2 = 1
    · simp only [hmod, decide_true, ite_true]
      omega
    · simp only [hmod, decide_false, Bool.false_eq_true, ite_false]
      omega

/-- Honest authentication paths always recompute the exact Merkle root (`main.tex:145`). -/
public theorem recomputeRoot_merklePathVec {p : ℕ} (compress : ZMod p → ZMod p → ZMod p) :
    ∀ {h : ℕ} (f : Fin (2 ^ h) → ZMod p) (idx : Fin (2 ^ h)),
      recomputeRoot compress (f idx) (merklePathVec compress f idx).dirs
        (merklePathVec compress f idx).siblings = merkleRootVec compress f
  | 0, f, idx => by
    have hidx : idx = ⟨0, by norm_num⟩ := by
      ext
      have hlt := idx.isLt
      change idx.val = 0
      omega
    subst hidx
    rfl
  | h + 1, f, idx => by
    have hidx := idx.isLt
    have hp := pow_succ' 2 h
    let parent : Fin (2 ^ h) → ZMod p := fun i ↦
      compress (f ⟨2 * i.val, by have hi := i.isLt; omega⟩)
        (f ⟨2 * i.val + 1, by have hi := i.isLt; omega⟩)
    let pIdx : Fin (2 ^ h) := ⟨idx.val / 2, by omega⟩
    let sibIdx : Fin (2 ^ (h + 1)) :=
      if hmod : idx.val % 2 = 0 then
        ⟨idx.val + 1, by omega⟩
      else
        ⟨idx.val - 1, by omega⟩
    have hstep :
        (if decide (idx.val % 2 = 1) then compress (f sibIdx) (f idx)
          else compress (f idx) (f sibIdx)) = parent pIdx := by
      by_cases hmod : idx.val % 2 = 0
      · have hne : idx.val % 2 ≠ 1 := by omega
        have hEqL : idx = ⟨2 * pIdx.val, by have hi := pIdx.isLt; omega⟩ := by
          ext; dsimp only [pIdx]; omega
        have hEqR : sibIdx = ⟨2 * pIdx.val + 1, by have hi := pIdx.isLt; omega⟩ := by
          ext; simp only [sibIdx, hmod, ↓reduceDIte, pIdx]; omega
        simp only [hne, decide_false, Bool.false_eq_true, ite_false, parent]
        exact congrArg₂ compress (congrArg f hEqL) (congrArg f hEqR)
      · have hone : idx.val % 2 = 1 := by omega
        have hEqL : sibIdx = ⟨2 * pIdx.val, by have hi := pIdx.isLt; omega⟩ := by
          ext; simp only [sibIdx, hmod, ↓reduceDIte, pIdx]; omega
        have hEqR : idx = ⟨2 * pIdx.val + 1, by have hi := pIdx.isLt; omega⟩ := by
          ext; dsimp only [pIdx]; omega
        simp only [hone, decide_true, ite_true, parent]
        exact congrArg₂ compress (congrArg f hEqL) (congrArg f hEqR)
    simp only [merklePathVec, recomputeRoot, merkleRootVec, Fin.cons_zero, Fin.cons_succ]
    change recomputeRoot compress
        (if decide (idx.val % 2 = 1) then compress (f sibIdx) (f idx)
          else compress (f idx) (f sibIdx))
        (merklePathVec compress parent pIdx).dirs
        (merklePathVec compress parent pIdx).siblings =
      merkleRootVec compress parent
    rw [hstep]
    exact recomputeRoot_merklePathVec compress parent pIdx

/-- **Merkle path completeness**: every position `idx : Fin (2 ^ h)` in tree `I` passes
`verifyMerklePath` with its honest path `I.pathOf compress defaultLeaf idx`. -/
public theorem verifyMerklePath_pathOf {p h : ℕ} (compress : ZMod p → ZMod p → ZMod p)
    (defaultLeaf : ZMod p) (I : FieldMerkleTree p h) (idx : Fin (2 ^ h)) :
    verifyMerklePath compress (I.leafAt defaultLeaf idx) (I.pathOf compress defaultLeaf idx)
      (I.root compress defaultLeaf) = true :=
  verifyMerklePath_eq_true_iff.mpr (recomputeRoot_merklePathVec compress (I.leafAt defaultLeaf) idx)

/-- **Constructive Merkle tree binding**: if `(leaf, dirs, sibs)` recomputes the root of leaf
vector `f`, then either `leaf = f (indexOfDirs dirs)` or `compress` admits a hash collision. -/
public theorem eq_leaf_or_exists_compress_collision {p : ℕ}
    (compress : ZMod p → ZMod p → ZMod p) :
    ∀ {h : ℕ} {f : Fin (2 ^ h) → ZMod p} {leaf : ZMod p}
      {dirs : Fin h → Bool} {sibs : Fin h → ZMod p},
      recomputeRoot compress leaf dirs sibs = merkleRootVec compress f →
      leaf = f (indexOfDirs dirs) ∨
        ∃ a₁ b₁ a₂ b₂ : ZMod p, (a₁, b₁) ≠ (a₂, b₂) ∧ compress a₁ b₁ = compress a₂ b₂
  | 0, f, leaf, dirs, sibs, hEq => Or.inl hEq
  | h + 1, f, leaf, dirs, sibs, hEq => by
    have hp := pow_succ' 2 h
    let parent : Fin (2 ^ h) → ZMod p := fun i ↦
      compress (f ⟨2 * i.val, by have hi := i.isLt; omega⟩)
        (f ⟨2 * i.val + 1, by have hi := i.isLt; omega⟩)
    let next := if dirs 0 then compress (sibs 0) leaf else compress leaf (sibs 0)
    have hIH := eq_leaf_or_exists_compress_collision compress (h := h) (f := parent)
      (leaf := next) (dirs := fun i ↦ dirs i.succ) (sibs := fun i ↦ sibs i.succ) hEq
    rcases hIH with hNext | hCol
    · set k := indexOfDirs (h := h) (fun i ↦ dirs i.succ)
      cases hd : dirs 0 with
      | false =>
        have hIdx : indexOfDirs dirs = ⟨2 * k.val, by have hk := k.isLt; omega⟩ := by
          ext; simp [indexOfDirs, k, hd]
        rw [hIdx]
        by_cases hL : leaf = f ⟨2 * k.val, by have hk := k.isLt; omega⟩
        · exact Or.inl hL
        · right
          refine ⟨leaf, sibs 0,
            f ⟨2 * k.val, by have hk := k.isLt; omega⟩,
            f ⟨2 * k.val + 1, by have hk := k.isLt; omega⟩, ?_, ?_⟩
          · intro hPair
            exact hL (Prod.mk.inj hPair).1
          · simpa [next, hd, parent] using hNext
      | true =>
        have hIdx : indexOfDirs dirs = ⟨2 * k.val + 1, by have hk := k.isLt; omega⟩ := by
          ext; simp [indexOfDirs, k, hd]
        rw [hIdx]
        by_cases hL : leaf = f ⟨2 * k.val + 1, by have hk := k.isLt; omega⟩
        · exact Or.inl hL
        · right
          refine ⟨sibs 0, leaf,
            f ⟨2 * k.val, by have hk := k.isLt; omega⟩,
            f ⟨2 * k.val + 1, by have hk := k.isLt; omega⟩, ?_, ?_⟩
          · intro hPair
            exact hL (Prod.mk.inj hPair).2
          · simpa [next, hd, parent] using hNext
    · exact Or.inr hCol

/-- **Merkle tree membership binding**: any accepted path opening against `I.root` opens either
the genuine leaf at `indexOfDirs path.dirs` (which belongs to `I.leaves` whenever
`leaf ≠ defaultLeaf`) or yields a compression-function collision. -/
public theorem eq_leafAt_or_exists_compress_collision {p h : ℕ}
    {compress : ZMod p → ZMod p → ZMod p} {defaultLeaf : ZMod p}
    {I : FieldMerkleTree p h} {leaf : ZMod p} {path : MerklePath p h}
    (hVer : verifyMerklePath compress leaf path (I.root compress defaultLeaf) = true) :
    leaf = I.leafAt defaultLeaf (indexOfDirs path.dirs) ∨
      ∃ a₁ b₁ a₂ b₂ : ZMod p, (a₁, b₁) ≠ (a₂, b₂) ∧ compress a₁ b₁ = compress a₂ b₂ :=
  eq_leaf_or_exists_compress_collision compress (verifyMerklePath_eq_true_iff.mp hVer)

/-- If a non-default leaf verifies against `I.root`, then either `leaf ∈ I.leaves` or
`compress` has a collision. -/
public theorem mem_leaves_or_exists_compress_collision {p h : ℕ}
    {compress : ZMod p → ZMod p → ZMod p} {defaultLeaf : ZMod p}
    {I : FieldMerkleTree p h} {leaf : ZMod p} {path : MerklePath p h}
    (hVer : verifyMerklePath compress leaf path (I.root compress defaultLeaf) = true)
    (hne : leaf ≠ defaultLeaf) :
    leaf ∈ I.leaves ∨
      ∃ a₁ b₁ a₂ b₂ : ZMod p, (a₁, b₁) ≠ (a₂, b₂) ∧ compress a₁ b₁ = compress a₂ b₂ := by
  rcases eq_leafAt_or_exists_compress_collision hVer with hEq | hCol
  · left
    set idx := indexOfDirs path.dirs
    by_cases hlt : idx.val < I.leaves.length
    · rw [hEq, FieldMerkleTree.leafAt, List.getD_eq_getElem I.leaves defaultLeaf hlt]
      exact List.getElem_mem hlt
    · exfalso
      apply hne
      rw [hEq, FieldMerkleTree.leafAt, List.getD_eq_default I.leaves defaultLeaf (by omega)]
  · exact Or.inr hCol

/-! ### Upstream `CslibFrontier` Bit-String Merkle Position Binding Bridge -/

/-- Direct bridge to `Cslib.Crypto.merkleVerify_merklePath`: honest bit-string Merkle paths
verify. -/
public theorem bitMerkleVerify_honest {H : List Bool → List Bool → List Bool} {k : List Bool}
    {ℓ : ℕ} (hlen : ∀ x, (H k x).length = ℓ) (leaves : List (List Bool)) {i : ℕ}
    (hi : i < 2 ^ Nat.clog 2 leaves.length) :
    Cslib.Crypto.merkleVerify H k (Nat.clog 2 leaves.length) (Cslib.Crypto.merkleRoot H k leaves)
      i (leaves.getD i []) (Cslib.Crypto.merklePath H k leaves i) = true :=
  Cslib.Crypto.merkleVerify_merklePath hlen leaves hi

/-- Direct bridge to `Cslib.Crypto.merklePositionBinding_of_hashFamily`: any collision-resistant
bit-string hash family induces position-binding Merkle trees. -/
public theorem bitMerkle_positionBinding_of_hashFamily {H : List Bool → List Bool → List Bool}
    (hH : BitHashFamily H) (leafSpace : ℕ → List Bool → Bool) :
    Cslib.Crypto.MerklePositionBinding H leafSpace :=
  Cslib.Crypto.merklePositionBinding_of_hashFamily hH leafSpace

/-! ### Merkle Membership Relations (`main.tex:146-158`) -/

/-- Private witness `w = (r, s, path)` for Merkle deposit membership (`main.tex:148-151`). -/
@[ext]
public structure MerkleWitness (p h : ℕ) where
  /-- Secret nullifier preimage `r ∈ 𝔽_p`. -/
  r : ZMod p
  /-- Secret randomness `s ∈ 𝔽_p` forming commitment `H(r || s)`. -/
  s : ZMod p
  /-- Authentication path `path_I(H(r || s))`. -/
  path : MerklePath p h
  deriving DecidableEq

/-- Single-root Merkle-membership relation `ℛ_{MR_I}` (`main.tex:148-151`): public statement
`x = (MR_I, sn)` and private witness `w = (r, s, path)` satisfy `sn = H₁(r)` and
`Verify(H₂(r, s), path, MR_I) = 1`. -/
public def merkleRelation {p h : ℕ} (hash1 : ZMod p → ZMod p)
    (hash2 : ZMod p → ZMod p → ZMod p) (x : ZMod p × ZMod p) (w : MerkleWitness p h) : Prop :=
  x.2 = hash1 w.r ∧ verifyMerklePath hash2 (hash2 w.r w.s) w.path x.1 = true

/-- Characterization of `merkleRelation` without unfolding the definition across modules. -/
public theorem merkleRelation_iff {p h : ℕ} {hash1 : ZMod p → ZMod p}
    {hash2 : ZMod p → ZMod p → ZMod p} {mr sn : ZMod p} {w : MerkleWitness p h} :
    merkleRelation hash1 hash2 (mr, sn) w ↔
      sn = hash1 w.r ∧ verifyMerklePath hash2 (hash2 w.r w.s) w.path mr = true :=
  Iff.rfl

/-- Dual-root OR Merkle-membership relation `ℛ_{MR_A} ∪ ℛ_{MR_B}` (`main.tex:158`): public
statement `x = (MR_A, MR_B, sn)` and witness `w = (r, s, path)` satisfy membership in either
`MR_A` or `MR_B` with nullifier `sn = H₁(r)`. -/
public def dualMerkleRelation {p h : ℕ} (hash1 : ZMod p → ZMod p)
    (hash2 : ZMod p → ZMod p → ZMod p)
    (x : ZMod p × ZMod p × ZMod p) (w : MerkleWitness p h) : Prop :=
  merkleRelation hash1 hash2 (x.1, x.2.2) w ∨ merkleRelation hash1 hash2 (x.2.1, x.2.2) w

/-- Lifting a single-root witness for `MR_A` to the dual-root OR relation
`ℛ_{MR_A} ∪ ℛ_{MR_B}`. -/
public theorem dualMerkleRelation_of_left {p h : ℕ} {hash1 : ZMod p → ZMod p}
    {hash2 : ZMod p → ZMod p → ZMod p} {mrA mrB sn : ZMod p} {w : MerkleWitness p h}
    (hRel : merkleRelation hash1 hash2 (mrA, sn) w) :
    dualMerkleRelation hash1 hash2 (mrA, mrB, sn) w :=
  Or.inl hRel

/-- Lifting a single-root witness for `MR_B` to the dual-root OR relation
`ℛ_{MR_A} ∪ ℛ_{MR_B}`. -/
public theorem dualMerkleRelation_of_right {p h : ℕ} {hash1 : ZMod p → ZMod p}
    {hash2 : ZMod p → ZMod p → ZMod p} {mrA mrB sn : ZMod p} {w : MerkleWitness p h}
    (hRel : merkleRelation hash1 hash2 (mrB, sn) w) :
    dualMerkleRelation hash1 hash2 (mrA, mrB, sn) w :=
  Or.inr hRel

/-- Characterizing `dualMerkleRelation` directly via nullifier equality and root disjunction. -/
public theorem dualMerkleRelation_iff {p h : ℕ} {hash1 : ZMod p → ZMod p}
    {hash2 : ZMod p → ZMod p → ZMod p} {mrA mrB sn : ZMod p} {w : MerkleWitness p h} :
    dualMerkleRelation hash1 hash2 (mrA, mrB, sn) w ↔
      sn = hash1 w.r ∧
        (recomputeRoot hash2 (hash2 w.r w.s) w.path.dirs w.path.siblings = mrA ∨
          recomputeRoot hash2 (hash2 w.r w.s) w.path.dirs w.path.siblings = mrB) := by
  unfold dualMerkleRelation merkleRelation
  simp only [verifyMerklePath_eq_true_iff]
  tauto

/-! ### Explicit Arithmetic Circuits over `ZMod p` for `ℛ_{MR}` and `ℛ_{MR_A} ∪ ℛ_{MR_B}` -/

/-- A 3-gate arithmetic circuit computing subtraction `(x₀, x₁) ↦ x₀ - x₁` over `ZMod p`. -/
public def subCircuit (p : ℕ) : ArithCircuit p 2 1 where
  size := 3
  program :=
    let p0 : Program (arithSignature (ZMod p)) 2 0 := .empty
    let p1 := p0.gate ⟨.const (-1), Fin.elim0⟩
    let p2 := p1.gate ⟨.mul, ![.gate (Fin.last 0), .input 1]⟩
    p2.gate ⟨.add, ![.input 0, .gate (Fin.last 1)]⟩
  outputs := fun _ ↦ .gate (Fin.last 2)

@[simp]
public theorem size_subCircuit (p : ℕ) : (subCircuit p).size = 3 := by rfl

@[simp]
public theorem eval_subCircuit (p : ℕ) (x : Fin 2 → ZMod p) (j : Fin 1) :
    evalArithCircuit (subCircuit p) x j = x 0 - x 1 := by
  have hj : j = 0 := Subsingleton.elim j 0
  subst hj
  rw [subCircuit, evalArithCircuit_mk]
  simp only [Function.comp_apply, Program.trace, Wire.elim, Program.eval_gate_last,
    Line.eval, arithInterpretation, arithInterpretationWith,
    Matrix.cons_val_zero, Matrix.cons_val_one, id_eq]
  ring

/-- A 3-gate arithmetic circuit computing Booleanity `x ↦ x * (x - 1)` over `ZMod p`. -/
public def boolCheckCircuit (p : ℕ) : ArithCircuit p 1 1 where
  size := 3
  program :=
    let p0 : Program (arithSignature (ZMod p)) 1 0 := .empty
    let p1 := p0.gate ⟨.const (-1), Fin.elim0⟩
    let p2 := p1.gate ⟨.add, ![.input 0, .gate (Fin.last 0)]⟩
    p2.gate ⟨.mul, ![.input 0, .gate (Fin.last 1)]⟩
  outputs := fun _ ↦ .gate (Fin.last 2)

@[simp]
public theorem size_boolCheckCircuit (p : ℕ) : (boolCheckCircuit p).size = 3 := by rfl

@[simp]
public theorem eval_boolCheckCircuit (p : ℕ) (x : Fin 1 → ZMod p) (j : Fin 1) :
    evalArithCircuit (boolCheckCircuit p) x j = x 0 * (x 0 - 1) := by
  have hj : j = 0 := Subsingleton.elim j 0
  subst hj
  rw [boolCheckCircuit, evalArithCircuit_mk]
  simp only [Function.comp_apply, Program.trace, Wire.elim, Program.eval_gate_last,
    Line.eval, arithInterpretation, arithInterpretationWith,
    Matrix.cons_val_zero, Matrix.cons_val_one, id_eq]
  ring

/-- A 7-gate arithmetic multiplexer `(cur, sib, b) ↦ (cur + b*(sib - cur), sib - b*(sib - cur))`.
For `b = 0` it outputs `(cur, sib)`; for `b = 1` it outputs `(sib, cur)`. -/
public def selectSwapCircuit (p : ℕ) : ArithCircuit p 3 2 where
  size := 7
  program :=
    let p0 : Program (arithSignature (ZMod p)) 3 0 := .empty
    let p1 := p0.gate ⟨.const (-1), Fin.elim0⟩
    let p2 := p1.gate ⟨.mul, ![.gate (Fin.last 0), .input 0]⟩
    let p3 := p2.gate ⟨.add, ![.input 1, .gate (Fin.last 1)]⟩
    let p4 := p3.gate ⟨.mul, ![.input 2, .gate (Fin.last 2)]⟩
    let p5 := p4.gate ⟨.add, ![.input 0, .gate (Fin.last 3)]⟩
    let p6 := p5.gate
      ⟨.mul, ![.gate (Fin.last 0).castSucc.castSucc.castSucc.castSucc, .gate (Fin.last 3).castSucc]⟩
    p6.gate ⟨.add, ![.input 1, .gate (Fin.last 5)]⟩
  outputs := ![.gate (Fin.last 4).castSucc.castSucc, .gate (Fin.last 6)]

@[simp]
public theorem size_selectSwapCircuit (p : ℕ) : (selectSwapCircuit p).size = 7 := by rfl

/-- Evaluation of `selectSwapCircuit` on `(cur, sib, b)` at both output wires. -/
public theorem eval_selectSwapCircuit (p : ℕ) (x : Fin 3 → ZMod p) :
    evalArithCircuit (selectSwapCircuit p) x =
      ![x 0 + x 2 * (x 1 - x 0), x 1 - x 2 * (x 1 - x 0)] := by
  funext j
  fin_cases j
  · change evalArithCircuit (selectSwapCircuit p) x 0 =
      (![x 0 + x 2 * (x 1 - x 0), x 1 - x 2 * (x 1 - x 0)] : Fin 2 → ZMod p) 0
    rw [selectSwapCircuit, evalArithCircuit_mk]
    simp only [Function.comp_apply, Program.trace, Wire.elim, Program.eval_gate_last,
      Program.eval_gate_castSucc, Line.eval, arithInterpretation, arithInterpretationWith,
      Matrix.cons_val_zero, Matrix.cons_val_one, id_eq]
    ring
  · change evalArithCircuit (selectSwapCircuit p) x 1 =
      (![x 0 + x 2 * (x 1 - x 0), x 1 - x 2 * (x 1 - x 0)] : Fin 2 → ZMod p) 1
    rw [selectSwapCircuit, evalArithCircuit_mk]
    simp only [Function.comp_apply, Program.trace, Wire.elim, Program.eval_gate_last,
      Program.eval_gate_castSucc, Line.eval, arithInterpretation, arithInterpretationWith,
      Matrix.cons_val_zero, Matrix.cons_val_one, id_eq]
    ring

/-- A 6-gate arithmetic circuit computing `(val, rootA, rootB) ↦ (val - rootA) * (val - rootB)`,
encoding the OR relation `val = rootA ∨ val = rootB` over an integral domain `ZMod p`. -/
public def orEqCircuit (p : ℕ) : ArithCircuit p 3 1 where
  size := 6
  program :=
    let p0 : Program (arithSignature (ZMod p)) 3 0 := .empty
    let p1 := p0.gate ⟨.const (-1), Fin.elim0⟩
    let p2 := p1.gate ⟨.mul, ![.gate (Fin.last 0), .input 1]⟩
    let p3 := p2.gate ⟨.add, ![.input 0, .gate (Fin.last 1)]⟩
    let p4 := p3.gate ⟨.mul, ![.gate (Fin.last 0).castSucc.castSucc, .input 2]⟩
    let p5 := p4.gate ⟨.add, ![.input 0, .gate (Fin.last 3)]⟩
    p5.gate ⟨.mul, ![.gate (Fin.last 2).castSucc.castSucc, .gate (Fin.last 4)]⟩
  outputs := fun _ ↦ .gate (Fin.last 5)

@[simp]
public theorem size_orEqCircuit (p : ℕ) : (orEqCircuit p).size = 6 := by rfl

@[simp]
public theorem eval_orEqCircuit (p : ℕ) (x : Fin 3 → ZMod p) (j : Fin 1) :
    evalArithCircuit (orEqCircuit p) x j = (x 0 - x 1) * (x 0 - x 2) := by
  have hj : j = 0 := Subsingleton.elim j 0
  subst hj
  rw [orEqCircuit, evalArithCircuit_mk]
  simp only [Function.comp_apply, Program.trace, Wire.elim, Program.eval_gate_last,
    Program.eval_gate_castSucc, Line.eval, arithInterpretation, arithInterpretationWith,
    Matrix.cons_val_zero, Matrix.cons_val_one, id_eq]
  ring

/-- One Merkle hashing step circuit: given `(cur, sib, b)` and binary hash circuit `cHash2`,
swaps `(cur, sib)` when `b = 1` and evaluates `cHash2`. -/
public def merkleStepCircuit {p : ℕ} (cHash2 : ArithCircuit p 2 1) : ArithCircuit p 3 1 :=
  cHash2.comp (selectSwapCircuit p)

@[simp]
public theorem size_merkleStepCircuit {p : ℕ} (cHash2 : ArithCircuit p 2 1) :
    (merkleStepCircuit cHash2).size = 7 + cHash2.size := by
  simp [merkleStepCircuit]

/-- On Boolean `b ∈ {false, true}` encoded as `0`/`1`, `merkleStepCircuit` computes
`if b then hash2 sib cur else hash2 cur sib`. -/
public theorem eval_merkleStepCircuit_bool {p : ℕ} {cHash2 : ArithCircuit p 2 1}
    {hash2 : ZMod p → ZMod p → ZMod p}
    (hC2 : ∀ a b, evalArithCircuit cHash2 ![a, b] 0 = hash2 a b)
    (cur sib : ZMod p) (b : Bool) :
    evalArithCircuit (merkleStepCircuit cHash2) ![cur, sib, if b then 1 else 0] 0 =
      if b then hash2 sib cur else hash2 cur sib := by
  have hswap := eval_selectSwapCircuit p ![cur, sib, if b then 1 else 0]
  rw [merkleStepCircuit, evalArithCircuit_comp, hswap]
  cases b with
  | false =>
    have hVec :
        ![(![cur, sib, (0 : ZMod p)] : Fin 3 → ZMod p) 0 +
            (![cur, sib, (0 : ZMod p)] : Fin 3 → ZMod p) 2 *
              ((![cur, sib, (0 : ZMod p)] : Fin 3 → ZMod p) 1 -
                (![cur, sib, (0 : ZMod p)] : Fin 3 → ZMod p) 0),
          (![cur, sib, (0 : ZMod p)] : Fin 3 → ZMod p) 1 -
            (![cur, sib, (0 : ZMod p)] : Fin 3 → ZMod p) 2 *
              ((![cur, sib, (0 : ZMod p)] : Fin 3 → ZMod p) 1 -
                (![cur, sib, (0 : ZMod p)] : Fin 3 → ZMod p) 0)] = ![cur, sib] := by
      funext k; fin_cases k <;> simp
    simpa only [Bool.false_eq_true, ite_false, hVec] using hC2 cur sib
  | true =>
    have hVec :
        ![(![cur, sib, (1 : ZMod p)] : Fin 3 → ZMod p) 0 +
            (![cur, sib, (1 : ZMod p)] : Fin 3 → ZMod p) 2 *
              ((![cur, sib, (1 : ZMod p)] : Fin 3 → ZMod p) 1 -
                (![cur, sib, (1 : ZMod p)] : Fin 3 → ZMod p) 0),
          (![cur, sib, (1 : ZMod p)] : Fin 3 → ZMod p) 1 -
            (![cur, sib, (1 : ZMod p)] : Fin 3 → ZMod p) 2 *
              ((![cur, sib, (1 : ZMod p)] : Fin 3 → ZMod p) 1 -
                (![cur, sib, (1 : ZMod p)] : Fin 3 → ZMod p) 0)] = ![sib, cur] := by
      funext k; fin_cases k <;> simp
    simpa only [ite_true, hVec] using hC2 sib cur

/-- Wire selector pulling `(cur, sibs 0, dirs 0)` from `(![cur] ++ (dirs ++ sibs))`. -/
private def foldStepSelect (h : ℕ) : Fin 3 → Fin (1 + ((h + 1) + (h + 1))) :=
  ![Fin.castAdd ((h + 1) + (h + 1)) 0,
    Fin.natAdd 1 (Fin.natAdd (h + 1) 0),
    Fin.natAdd 1 (Fin.castAdd (h + 1) 0)]

/-- Wire selector forwarding `(tail_dirs, tail_sibs)` from `(![cur] ++ (dirs ++ sibs))`. -/
private def foldRestSelect (h : ℕ) : Fin (h + h) → Fin (1 + ((h + 1) + (h + 1))) :=
  Fin.addCases
    (fun i ↦ Fin.natAdd 1 (Fin.castAdd (h + 1) i.succ))
    (fun i ↦ Fin.natAdd 1 (Fin.natAdd (h + 1) i.succ))

/-- Iterative height-`h` Merkle root-recomputation circuit taking `![cur] ++ (dirs ++ sibs)` of
width `1 + (h + h)` and outputting the recomputed root (`main.tex:143, 163`). -/
public def merkleFoldCircuit {p : ℕ} (cHash2 : ArithCircuit p 2 1) :
    (h : ℕ) → ArithCircuit p (1 + (h + h)) 1
  | 0 => Circuit.wiring _ (fun _ ↦ 0)
  | h + 1 =>
    let step := (merkleStepCircuit cHash2).mapInputs (foldStepSelect h)
    let rest := Circuit.wiring (arithSignature (ZMod p)) (foldRestSelect h)
    (merkleFoldCircuit cHash2 h).comp (step.append rest)

/-- Exact gate count of `merkleFoldCircuit`: linear in height `h` and `cHash2.size`. -/
@[simp]
public theorem size_merkleFoldCircuit {p : ℕ} (cHash2 : ArithCircuit p 2 1) (h : ℕ) :
    (merkleFoldCircuit cHash2 h).size = h * (7 + cHash2.size) := by
  induction h with
  | zero => simp [merkleFoldCircuit]
  | succ h ih =>
    simp only [merkleFoldCircuit, Circuit.size_comp, Circuit.size_append, Circuit.mapInputs_size,
      size_merkleStepCircuit, Circuit.size_wiring, add_zero, ih]
    ring

/-- On Boolean-encoded direction bits `dirs i = if b i then 1 else 0`, `merkleFoldCircuit`
computes `recomputeRoot hash2 cur b sibs`. -/
public theorem eval_merkleFoldCircuit {p : ℕ} {cHash2 : ArithCircuit p 2 1}
    {hash2 : ZMod p → ZMod p → ZMod p}
    (hC2 : ∀ a b, evalArithCircuit cHash2 ![a, b] 0 = hash2 a b) :
    ∀ {h : ℕ} (cur : ZMod p) (b : Fin h → Bool) (sibs : Fin h → ZMod p),
      evalArithCircuit (merkleFoldCircuit cHash2 h)
        (Fin.append ![cur] (Fin.append (fun i ↦ if b i then 1 else 0) sibs)) 0 =
        recomputeRoot hash2 cur b sibs
  | 0, cur, _, _ => by
    rfl
  | h + 1, cur, b, sibs => by
    let inp : Fin (1 + ((h + 1) + (h + 1))) → ZMod p :=
      Fin.append ![cur] (Fin.append (fun i ↦ if b i then 1 else 0) sibs)
    have hstepIn : inp ∘ foldStepSelect h = ![cur, sibs 0, if b 0 then 1 else 0] := by
      funext k
      fin_cases k
      · change inp (Fin.castAdd ((h + 1) + (h + 1)) 0) = cur
        simp only [inp, Fin.append_left, Matrix.cons_val_zero]
      · change inp (Fin.natAdd 1 (Fin.natAdd (h + 1) 0)) = sibs 0
        simp only [inp, Fin.append_right]
      · change inp (Fin.natAdd 1 (Fin.castAdd (h + 1) 0)) = if b 0 then 1 else 0
        simp only [inp, Fin.append_right, Fin.append_left]
    have hrestIn : inp ∘ foldRestSelect h =
        Fin.append (fun i : Fin h ↦ if b i.succ then 1 else 0) (fun i : Fin h ↦ sibs i.succ) := by
      funext k
      induction k using Fin.addCases with
      | left i =>
        simp only [Function.comp_apply, inp, foldRestSelect, Fin.addCases_left, Fin.append_right,
          Fin.append_left]
      | right i =>
        simp only [Function.comp_apply, inp, foldRestSelect, Fin.addCases_right, Fin.append_right]
    let next := if b 0 then hash2 (sibs 0) cur else hash2 cur (sibs 0)
    have hstage :
        evalArithCircuit (((merkleStepCircuit cHash2).mapInputs (foldStepSelect h)).append
          (Circuit.wiring (arithSignature (ZMod p)) (foldRestSelect h))) inp =
          Fin.append ![next] (Fin.append (fun i : Fin h ↦ if b i.succ then 1 else 0)
            (fun i : Fin h ↦ sibs i.succ)) := by
      funext k
      rw [evalArithCircuit_append]
      induction k using Fin.addCases with
      | left j =>
        have hj : j = 0 := Subsingleton.elim j 0
        subst hj
        simp only [Fin.append_left, evalArithCircuit_mapInputs, hstepIn, Matrix.cons_val_zero]
        exact eval_merkleStepCircuit_bool hC2 cur (sibs 0) (b 0)
      | right j =>
        simp only [Fin.append_right, evalArithCircuit_wiring, hrestIn]
    rw [merkleFoldCircuit, evalArithCircuit_comp, hstage]
    exact eval_merkleFoldCircuit hC2 next (fun i ↦ b i.succ) (fun i ↦ sibs i.succ)

/-- Parallel Booleanity-check circuit applying `x_i * (x_i - 1)` to all `h` direction wires. -/
public def boolVecCircuit (p : ℕ) : (h : ℕ) → ArithCircuit p h h
  | 0 => Circuit.wiring _ Fin.elim0
  | h + 1 =>
    ((boolVecCircuit p h).mapInputs Fin.castSucc).append
      ((boolCheckCircuit p).mapInputs (fun _ ↦ Fin.last h))

@[simp]
public theorem size_boolVecCircuit (p h : ℕ) : (boolVecCircuit p h).size = 3 * h := by
  induction h with
  | zero => simp [boolVecCircuit]
  | succ h ih =>
    simp only [boolVecCircuit, Circuit.size_append, Circuit.mapInputs_size, size_boolCheckCircuit,
      ih]
    ring

@[simp]
public theorem eval_boolVecCircuit (p : ℕ) :
    ∀ {h : ℕ} (d : Fin h → ZMod p) (i : Fin h),
      evalArithCircuit (boolVecCircuit p h) d i = d i * (d i - 1)
  | 0, _, i => i.elim0
  | h + 1, d, i => by
    rw [boolVecCircuit, evalArithCircuit_append]
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · have hEq : Fin.last h = Fin.natAdd h (0 : Fin 1) := by ext; simp
      rw [hEq, Fin.append_right, evalArithCircuit_mapInputs]
      exact eval_boolCheckCircuit p (d ∘ fun _ ↦ Fin.last h) 0
    · have hEq : j.castSucc = Fin.castAdd 1 j := by ext; simp
      rw [hEq, Fin.append_left, evalArithCircuit_mapInputs]
      exact eval_boolVecCircuit p (d ∘ Fin.castSucc) j

/-- Wire layout helpers for `singleMerkleCircuit` (`2` public inputs `root, sn` and
`2 + (h + h)` witness inputs `r, s, dirs, sibs`). -/
private def singleSelectR (h : ℕ) : Fin 1 → Fin (2 + (2 + (h + h))) :=
  fun _ ↦ Fin.natAdd 2 (Fin.castAdd (h + h) 0)

private def singleSelectRS (h : ℕ) : Fin 2 → Fin (2 + (2 + (h + h))) :=
  ![Fin.natAdd 2 (Fin.castAdd (h + h) 0), Fin.natAdd 2 (Fin.castAdd (h + h) 1)]

private def singleSelectSn (h : ℕ) : Fin 1 → Fin (2 + (2 + (h + h))) :=
  fun _ ↦ Fin.castAdd (2 + (h + h)) 1

private def singleSelectRoot (h : ℕ) : Fin 1 → Fin (2 + (2 + (h + h))) :=
  fun _ ↦ Fin.castAdd (2 + (h + h)) 0

private def singleSelectDirs (h : ℕ) : Fin h → Fin (2 + (2 + (h + h))) :=
  fun i ↦ Fin.natAdd 2 (Fin.natAdd 2 (Fin.castAdd h i))

private def singleSelectDirsSibs (h : ℕ) : Fin (h + h) → Fin (2 + (2 + (h + h))) :=
  fun i ↦ Fin.natAdd 2 (Fin.natAdd 2 i)

/-- **Single-root Merkle membership arithmetic circuit** (`main.tex:146-152, 163`) over `ZMod p`:
public inputs `![root, sn]`, private witness `![r, s]` concatenated with `(dirs, sibs)`,
outputting `2 + h` constraints:
- `0`: `cHash1(r) - sn = 0`
- `1`: `merkleFold(cHash2(r, s), dirs, sibs) - root = 0`
- `2 + j`: `dirs j * (dirs j - 1) = 0`. -/
public def singleMerkleCircuit {p : ℕ} (h : ℕ) (cHash1 : ArithCircuit p 1 1)
    (cHash2 : ArithCircuit p 2 1) :
    ArithCircuit p (2 + (2 + (h + h))) (2 + h) :=
  let snDiff := (subCircuit p).comp
    ((cHash1.mapInputs (singleSelectR h)).append (Circuit.wiring _ (singleSelectSn h)))
  let rootComputed := (merkleFoldCircuit cHash2 h).comp
    ((cHash2.mapInputs (singleSelectRS h)).append (Circuit.wiring _ (singleSelectDirsSibs h)))
  let rootDiff := (subCircuit p).comp
    (rootComputed.append (Circuit.wiring _ (singleSelectRoot h)))
  let boolChecks := (boolVecCircuit p h).mapInputs (singleSelectDirs h)
  (snDiff.append rootDiff).append boolChecks

/-- Exact gate count of `singleMerkleCircuit`: linear in `h`, `cHash1.size`, and `cHash2.size`. -/
public theorem size_singleMerkleCircuit {p : ℕ} (h : ℕ) (cHash1 : ArithCircuit p 1 1)
    (cHash2 : ArithCircuit p 2 1) :
    (singleMerkleCircuit h cHash1 cHash2).size =
      cHash1.size + (h + 1) * cHash2.size + 10 * h + 6 := by
  simp only [singleMerkleCircuit, Circuit.size_append, Circuit.size_comp, Circuit.mapInputs_size,
    Circuit.size_wiring, size_subCircuit, size_merkleFoldCircuit, size_boolVecCircuit]
  ring

/-- Polynomial-size preservation for `singleMerkleCircuit` (`main.tex:163`): if height `h(λ)`
and hash circuit sizes are polynomially bounded in `λ`, so is the Merkle circuit size. -/
public theorem polynomiallyBounded_singleMerkleCircuit_size {p : ℕ → ℕ} {h : ℕ → ℕ}
    {cHash1 : ∀ lam, ArithCircuit (p lam) 1 1} {cHash2 : ∀ lam, ArithCircuit (p lam) 2 1}
    (hh : PolynomiallyBounded h)
    (h1 : PolynomiallyBounded (fun lam ↦ (cHash1 lam).size))
    (h2 : PolynomiallyBounded (fun lam ↦ (cHash2 lam).size)) :
    PolynomiallyBounded
      (fun lam ↦ (singleMerkleCircuit (h lam) (cHash1 lam) (cHash2 lam)).size) := by
  have hEq : (fun lam ↦ (singleMerkleCircuit (h lam) (cHash1 lam) (cHash2 lam)).size) =
      fun lam ↦ (cHash1 lam).size + (h lam + 1) * (cHash2 lam).size + 10 * h lam + 6 := by
    funext lam
    exact size_singleMerkleCircuit (h lam) (cHash1 lam) (cHash2 lam)
  rw [hEq]
  have h10 : PolynomiallyBounded (fun lam ↦ 10 * h lam) :=
    (Cslib.PolynomiallyBounded.const 10).mul hh
  have hMul : PolynomiallyBounded (fun lam ↦ (h lam + 1) * (cHash2 lam).size) :=
    (hh.add (Cslib.PolynomiallyBounded.const 1)).mul h2
  exact ((h1.add hMul).add h10).add (Cslib.PolynomiallyBounded.const 6)

/-- Wire layout helpers for `dualMerkleCircuit` (`3` public inputs `rootA, rootB, sn` and
`2 + (h + h)` witness inputs `r, s, dirs, sibs`). -/
private def dualSelectR (h : ℕ) : Fin 1 → Fin (3 + (2 + (h + h))) :=
  fun _ ↦ Fin.natAdd 3 (Fin.castAdd (h + h) 0)

private def dualSelectRS (h : ℕ) : Fin 2 → Fin (3 + (2 + (h + h))) :=
  ![Fin.natAdd 3 (Fin.castAdd (h + h) 0), Fin.natAdd 3 (Fin.castAdd (h + h) 1)]

private def dualSelectSn (h : ℕ) : Fin 1 → Fin (3 + (2 + (h + h))) :=
  fun _ ↦ Fin.castAdd (2 + (h + h)) 2

private def dualSelectRoots (h : ℕ) : Fin 2 → Fin (3 + (2 + (h + h))) :=
  ![Fin.castAdd (2 + (h + h)) 0, Fin.castAdd (2 + (h + h)) 1]

private def dualSelectDirs (h : ℕ) : Fin h → Fin (3 + (2 + (h + h))) :=
  fun i ↦ Fin.natAdd 3 (Fin.natAdd 2 (Fin.castAdd h i))

private def dualSelectDirsSibs (h : ℕ) : Fin (h + h) → Fin (3 + (2 + (h + h))) :=
  fun i ↦ Fin.natAdd 3 (Fin.natAdd 2 i)

/-- **Dual-root OR Merkle membership arithmetic circuit** (`main.tex:158, 163`) over `ZMod p`:
public inputs `![rootA, rootB, sn]`, private witness `![r, s]` concatenated with `(dirs, sibs)`,
outputting `2 + h` constraints:
- `0`: `cHash1(r) - sn = 0`
- `1`: `(merkleFold(cHash2(r, s), dirs, sibs) - rootA) * (merkleFold(...) - rootB) = 0`
- `2 + j`: `dirs j * (dirs j - 1) = 0`. -/
public def dualMerkleCircuit {p : ℕ} (h : ℕ) (cHash1 : ArithCircuit p 1 1)
    (cHash2 : ArithCircuit p 2 1) :
    ArithCircuit p (3 + (2 + (h + h))) (2 + h) :=
  let snDiff := (subCircuit p).comp
    ((cHash1.mapInputs (dualSelectR h)).append (Circuit.wiring _ (dualSelectSn h)))
  let rootComputed := (merkleFoldCircuit cHash2 h).comp
    ((cHash2.mapInputs (dualSelectRS h)).append (Circuit.wiring _ (dualSelectDirsSibs h)))
  let rootOr := (orEqCircuit p).comp
    (rootComputed.append (Circuit.wiring _ (dualSelectRoots h)))
  let boolChecks := (boolVecCircuit p h).mapInputs (dualSelectDirs h)
  (snDiff.append rootOr).append boolChecks

/-- Exact gate count of `dualMerkleCircuit`: linear in `h`, `cHash1.size`, and `cHash2.size`. -/
public theorem size_dualMerkleCircuit {p : ℕ} (h : ℕ) (cHash1 : ArithCircuit p 1 1)
    (cHash2 : ArithCircuit p 2 1) :
    (dualMerkleCircuit h cHash1 cHash2).size =
      cHash1.size + (h + 1) * cHash2.size + 10 * h + 9 := by
  simp only [dualMerkleCircuit, Circuit.size_append, Circuit.size_comp, Circuit.mapInputs_size,
    Circuit.size_wiring, size_subCircuit, size_orEqCircuit, size_merkleFoldCircuit,
    size_boolVecCircuit]
  ring

/-- Polynomial-size preservation for `dualMerkleCircuit` (`main.tex:158, 163`). -/
public theorem polynomiallyBounded_dualMerkleCircuit_size {p : ℕ → ℕ} {h : ℕ → ℕ}
    {cHash1 : ∀ lam, ArithCircuit (p lam) 1 1} {cHash2 : ∀ lam, ArithCircuit (p lam) 2 1}
    (hh : PolynomiallyBounded h)
    (h1 : PolynomiallyBounded (fun lam ↦ (cHash1 lam).size))
    (h2 : PolynomiallyBounded (fun lam ↦ (cHash2 lam).size)) :
    PolynomiallyBounded
      (fun lam ↦ (dualMerkleCircuit (h lam) (cHash1 lam) (cHash2 lam)).size) := by
  have hEq : (fun lam ↦ (dualMerkleCircuit (h lam) (cHash1 lam) (cHash2 lam)).size) =
      fun lam ↦ (cHash1 lam).size + (h lam + 1) * (cHash2 lam).size + 10 * h lam + 9 := by
    funext lam
    exact size_dualMerkleCircuit (h lam) (cHash1 lam) (cHash2 lam)
  rw [hEq]
  have h10 : PolynomiallyBounded (fun lam ↦ 10 * h lam) :=
    (Cslib.PolynomiallyBounded.const 10).mul hh
  have hMul : PolynomiallyBounded (fun lam ↦ (h lam + 1) * (cHash2 lam).size) :=
    (hh.add (Cslib.PolynomiallyBounded.const 1)).mul h2
  exact ((h1.add hMul).add h10).add (Cslib.PolynomiallyBounded.const 9)

/-! ### Encoding, Decoding, and Exact Circuit Satisfaction Equivalences -/

/-- Encode a single-root statement `(MR, sn)` as a `Fin 2 → ZMod p` public input. -/
public def encodeSingleStmt {p : ℕ} (x : ZMod p × ZMod p) : Fin 2 → ZMod p :=
  ![x.1, x.2]

/-- `encodeSingleStmt` is injective. -/
public theorem encodeSingleStmt_injective (p : ℕ) :
    Function.Injective (encodeSingleStmt (p := p)) := by
  rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
  have h0 : a₁ = a₂ := congrFun h 0
  have h1 : b₁ = b₂ := congrFun h 1
  exact Prod.ext h0 h1

/-- Encode a dual-root statement `(MR_A, MR_B, sn)` as a `Fin 3 → ZMod p` public input. -/
public def encodeDualStmt {p : ℕ} (x : ZMod p × ZMod p × ZMod p) : Fin 3 → ZMod p :=
  ![x.1, x.2.1, x.2.2]

/-- `encodeDualStmt` is injective. -/
public theorem encodeDualStmt_injective (p : ℕ) :
    Function.Injective (encodeDualStmt (p := p)) := by
  rintro ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩ h
  have h0 : a₁ = a₂ := congrFun h 0
  have h1 : b₁ = b₂ := congrFun h 1
  have h2 : c₁ = c₂ := congrFun h 2
  exact Prod.ext h0 (Prod.ext h1 h2)

/-- Encode a `MerkleWitness` `(r, s, path)` as a `Fin (2 + (h + h)) → ZMod p` witness vector. -/
public def encodeMerkleWitness {p h : ℕ} (w : MerkleWitness p h) :
    Fin (2 + (h + h)) → ZMod p :=
  Fin.append ![w.r, w.s] (Fin.append (fun i ↦ if w.path.dirs i then 1 else 0) w.path.siblings)

/-- Decode a field witness vector `wc : Fin (2 + (h + h)) → ZMod p` into a `MerkleWitness`. -/
public def decodeMerkleWitness {p h : ℕ} (wc : Fin (2 + (h + h)) → ZMod p) :
    MerkleWitness p h where
  r := wc (Fin.castAdd (h + h) 0)
  s := wc (Fin.castAdd (h + h) 1)
  path :=
    { dirs := fun i ↦ decide (wc (Fin.natAdd 2 (Fin.castAdd h i)) = 1)
      siblings := fun i ↦ wc (Fin.natAdd 2 (Fin.natAdd h i)) }

/-- Over a prime field `ZMod p`, `x * (x - 1) = 0` forces `x = if decide (x = 1) then 1 else 0`. -/
private theorem zmod_eq_ite_of_mul_sub_one_eq_zero {p : ℕ} [Fact p.Prime] {x : ZMod p}
    (hx : x * (x - 1) = 0) : x = if decide (x = 1) then 1 else 0 := by
  rcases mul_eq_zero.mp hx with rfl | h1
  · have h01 : (0 : ZMod p) ≠ 1 := zero_ne_one
    simp [h01]
  · have hx1 : x = 1 := sub_eq_zero.mp h1
    simp [hx1]

/-- Helper: decoding an encoded `MerkleWitness` over a prime field recovers `w`. -/
private theorem decodeMerkleWitness_encode {p h : ℕ} [Fact p.Prime] (w : MerkleWitness p h) :
    decodeMerkleWitness (encodeMerkleWitness w) = w := by
  ext i
  · simp only [decodeMerkleWitness, encodeMerkleWitness, Fin.append_left, Matrix.cons_val_zero]
  · simp only [decodeMerkleWitness, encodeMerkleWitness, Fin.append_left, Matrix.cons_val_one,
      Matrix.cons_val_zero]
  · simp only [decodeMerkleWitness, encodeMerkleWitness, Fin.append_right, Fin.append_left]
    cases w.path.dirs i with
    | false =>
      have h01 : (0 : ZMod p) ≠ 1 := zero_ne_one
      simp [h01]
    | true => simp
  · simp only [decodeMerkleWitness, encodeMerkleWitness, Fin.append_right]

/-- Helper evaluating the `0`, `1`, and `2 + j` outputs of `singleMerkleCircuit`. -/
private theorem eval_singleMerkleCircuit_outputs {p h : ℕ}
    {cHash1 : ArithCircuit p 1 1} {cHash2 : ArithCircuit p 2 1}
    {hash1 : ZMod p → ZMod p} {hash2 : ZMod p → ZMod p → ZMod p}
    (hC1 : ∀ a, evalArithCircuit cHash1 ![a] 0 = hash1 a)
    (hC2 : ∀ a b, evalArithCircuit cHash2 ![a, b] 0 = hash2 a b)
    (x : ZMod p × ZMod p) (wc : Fin (2 + (h + h)) → ZMod p)
    (hBool : ∀ i : Fin h,
      wc (Fin.natAdd 2 (Fin.castAdd h i)) =
        if decide (wc (Fin.natAdd 2 (Fin.castAdd h i)) = 1) then 1 else 0) :
    let inp := Fin.append (encodeSingleStmt x) wc
    let w := decodeMerkleWitness wc
    evalArithCircuit (singleMerkleCircuit h cHash1 cHash2) inp
        (Fin.castAdd h (Fin.castAdd 1 (0 : Fin 1))) = hash1 w.r - x.2 ∧
      evalArithCircuit (singleMerkleCircuit h cHash1 cHash2) inp
        (Fin.castAdd h (Fin.natAdd 1 (0 : Fin 1))) =
        recomputeRoot hash2 (hash2 w.r w.s) w.path.dirs w.path.siblings - x.1 ∧
      ∀ j : Fin h,
        evalArithCircuit (singleMerkleCircuit h cHash1 cHash2) inp (Fin.natAdd 2 j) =
          wc (Fin.natAdd 2 (Fin.castAdd h j)) * (wc (Fin.natAdd 2 (Fin.castAdd h j)) - 1) := by
  intro inp w
  have hInR : inp ∘ singleSelectR h = ![w.r] := by
    funext k; fin_cases k
    change inp (Fin.natAdd 2 (Fin.castAdd (h + h) 0)) = w.r
    simp only [inp, w, decodeMerkleWitness, Fin.append_right]
  have hInRS : inp ∘ singleSelectRS h = ![w.r, w.s] := by
    funext k; fin_cases k
    · change inp (Fin.natAdd 2 (Fin.castAdd (h + h) 0)) = w.r
      simp only [inp, w, decodeMerkleWitness, Fin.append_right]
    · change inp (Fin.natAdd 2 (Fin.castAdd (h + h) 1)) = w.s
      simp only [inp, w, decodeMerkleWitness, Fin.append_right]
  have hInSn : inp ∘ singleSelectSn h = ![x.2] := by
    funext k; fin_cases k
    change inp (Fin.castAdd (2 + (h + h)) 1) = x.2
    simp only [inp, encodeSingleStmt, Fin.append_left, Matrix.cons_val_one, Matrix.cons_val_zero]
  have hInRoot : inp ∘ singleSelectRoot h = ![x.1] := by
    funext k; fin_cases k
    change inp (Fin.castAdd (2 + (h + h)) 0) = x.1
    simp only [inp, encodeSingleStmt, Fin.append_left, Matrix.cons_val_zero]
  have hInDS : inp ∘ singleSelectDirsSibs h =
      Fin.append (fun i : Fin h ↦ if w.path.dirs i then 1 else 0) w.path.siblings := by
    funext k
    induction k using Fin.addCases with
    | left i =>
      simp only [Function.comp_apply, inp, singleSelectDirsSibs, Fin.append_right, Fin.append_left]
      exact hBool i
    | right i =>
      simp only [Function.comp_apply, inp, w, decodeMerkleWitness, singleSelectDirsSibs,
        Fin.append_right]
  have hInDirs : inp ∘ singleSelectDirs h =
      fun i : Fin h ↦ wc (Fin.natAdd 2 (Fin.castAdd h i)) := by
    funext i
    simp only [Function.comp_apply, inp, singleSelectDirs, Fin.append_right]
  have hLeafVec :
      evalArithCircuit (cHash2.mapInputs (singleSelectRS h)) inp = ![hash2 w.r w.s] := by
    funext k
    have hk : k = 0 := Subsingleton.elim k 0
    subst hk
    simp only [evalArithCircuit_mapInputs, hInRS, Matrix.cons_val_zero]
    exact hC2 w.r w.s
  refine ⟨?_, ?_, ?_⟩
  · rw [singleMerkleCircuit, evalArithCircuit_append, Fin.append_left, evalArithCircuit_append,
      Fin.append_left, evalArithCircuit_comp, eval_subCircuit]
    have h0eq : (0 : Fin (1 + 1)) = Fin.castAdd 1 (0 : Fin 1) := rfl
    have h1eq : (1 : Fin (1 + 1)) = Fin.natAdd 1 (0 : Fin 1) := rfl
    rw [h0eq, h1eq]
    simp only [evalArithCircuit_append, Fin.append_left, Fin.append_right,
      evalArithCircuit_mapInputs, evalArithCircuit_wiring, hInR, hInSn, Matrix.cons_val_zero]
    exact congrArg (· - x.2) (hC1 w.r)
  · rw [singleMerkleCircuit, evalArithCircuit_append, Fin.append_left, evalArithCircuit_append,
      Fin.append_right, evalArithCircuit_comp, eval_subCircuit]
    have h0eq : (0 : Fin (1 + 1)) = Fin.castAdd 1 (0 : Fin 1) := rfl
    have h1eq : (1 : Fin (1 + 1)) = Fin.natAdd 1 (0 : Fin 1) := rfl
    rw [h0eq, h1eq]
    simp only [evalArithCircuit_append, Fin.append_left, Fin.append_right,
      evalArithCircuit_wiring, hInRoot, Matrix.cons_val_zero, evalArithCircuit_comp]
    rw [hLeafVec, hInDS]
    exact congrArg (· - x.1)
      (eval_merkleFoldCircuit hC2 (hash2 w.r w.s) w.path.dirs w.path.siblings)
  · intro j
    rw [singleMerkleCircuit, evalArithCircuit_append, Fin.append_right,
      evalArithCircuit_mapInputs, hInDirs]
    exact eval_boolVecCircuit p (fun i ↦ wc (Fin.natAdd 2 (Fin.castAdd h i))) j

/-- **Exact completeness of `singleMerkleCircuit`**: encoding any valid witness
`(x, w) ∈ ℛ_{MR}` satisfies all constraints of `singleMerkleCircuit`. -/
public theorem circuitSatisfies_singleMerkleCircuit_of_merkleRelation {p h : ℕ} [Fact p.Prime]
    {cHash1 : ArithCircuit p 1 1} {cHash2 : ArithCircuit p 2 1}
    {hash1 : ZMod p → ZMod p} {hash2 : ZMod p → ZMod p → ZMod p}
    (hC1 : ∀ a, evalArithCircuit cHash1 ![a] 0 = hash1 a)
    (hC2 : ∀ a b, evalArithCircuit cHash2 ![a, b] 0 = hash2 a b)
    {x : ZMod p × ZMod p} {w : MerkleWitness p h}
    (hRel : merkleRelation hash1 hash2 x w) :
    circuitSatisfies (singleMerkleCircuit h cHash1 cHash2)
      (encodeSingleStmt x) (encodeMerkleWitness w) := by
  have hBool : ∀ i : Fin h,
      encodeMerkleWitness w (Fin.natAdd 2 (Fin.castAdd h i)) =
        if decide (encodeMerkleWitness w (Fin.natAdd 2 (Fin.castAdd h i)) = 1) then 1 else 0 := by
    intro i
    simp only [encodeMerkleWitness, Fin.append_right, Fin.append_left]
    cases w.path.dirs i with
    | false =>
      have h01 : (0 : ZMod p) ≠ 1 := zero_ne_one
      simp [h01]
    | true => simp
  have hDec := decodeMerkleWitness_encode w
  have ⟨h0, h1, h2⟩ := eval_singleMerkleCircuit_outputs hC1 hC2 x (encodeMerkleWitness w) hBool
  rw [hDec] at h0 h1
  intro j
  induction j using Fin.addCases with
  | left k =>
    fin_cases k
    · change evalArithCircuit (singleMerkleCircuit h cHash1 cHash2) _
        (Fin.castAdd h (Fin.castAdd 1 (0 : Fin 1))) = 0
      rw [h0, ← hRel.1, sub_self]
    · change evalArithCircuit (singleMerkleCircuit h cHash1 cHash2) _
        (Fin.castAdd h (Fin.natAdd 1 (0 : Fin 1))) = 0
      rw [h1, verifyMerklePath_eq_true_iff.mp hRel.2, sub_self]
  | right i =>
    rw [h2 i]
    simp only [encodeMerkleWitness, Fin.append_right, Fin.append_left]
    cases w.path.dirs i <;> simp

/-- **Exact soundness of `singleMerkleCircuit`**: over a prime field `ZMod p`, any satisfying
circuit witness `wc` decodes via `decodeMerkleWitness` to a valid Merkle witness in `ℛ_{MR}`. -/
public theorem merkleRelation_decode_of_circuitSatisfies_single {p h : ℕ} [Fact p.Prime]
    {cHash1 : ArithCircuit p 1 1} {cHash2 : ArithCircuit p 2 1}
    {hash1 : ZMod p → ZMod p} {hash2 : ZMod p → ZMod p → ZMod p}
    (hC1 : ∀ a, evalArithCircuit cHash1 ![a] 0 = hash1 a)
    (hC2 : ∀ a b, evalArithCircuit cHash2 ![a, b] 0 = hash2 a b)
    {x : ZMod p × ZMod p} {wc : Fin (2 + (h + h)) → ZMod p}
    (hSat : circuitSatisfies (singleMerkleCircuit h cHash1 cHash2) (encodeSingleStmt x) wc) :
    merkleRelation hash1 hash2 x (decodeMerkleWitness wc) := by
  have hBool : ∀ i : Fin h,
      wc (Fin.natAdd 2 (Fin.castAdd h i)) =
        if decide (wc (Fin.natAdd 2 (Fin.castAdd h i)) = 1) then 1 else 0 := by
    intro i
    have hi := hSat (Fin.natAdd 2 i)
    rw [singleMerkleCircuit, evalArithCircuit_append, Fin.append_right,
      evalArithCircuit_mapInputs] at hi
    have hdir : (Fin.append (encodeSingleStmt x) wc) ∘ singleSelectDirs h =
        fun j : Fin h ↦ wc (Fin.natAdd 2 (Fin.castAdd h j)) := by
      funext j; simp only [Function.comp_apply, singleSelectDirs, Fin.append_right]
    rw [hdir, eval_boolVecCircuit] at hi
    exact zmod_eq_ite_of_mul_sub_one_eq_zero hi
  have ⟨h0, h1, _⟩ := eval_singleMerkleCircuit_outputs hC1 hC2 x wc hBool
  have hSn : hash1 (decodeMerkleWitness wc).r - x.2 = 0 :=
    h0.symm.trans (hSat (Fin.castAdd h (Fin.castAdd 1 (0 : Fin 1))))
  have hRoot : recomputeRoot hash2
      (hash2 (decodeMerkleWitness wc).r (decodeMerkleWitness wc).s)
      (decodeMerkleWitness wc).path.dirs (decodeMerkleWitness wc).path.siblings - x.1 = 0 :=
    h1.symm.trans (hSat (Fin.castAdd h (Fin.natAdd 1 (0 : Fin 1))))
  exact ⟨(sub_eq_zero.mp hSn).symm, verifyMerklePath_eq_true_iff.mpr (sub_eq_zero.mp hRoot)⟩

/-- **Exact satisfaction equivalence for `singleMerkleCircuit`**: the arithmetic circuit is
satisfiable for `(MR, sn)` iff `(MR, sn)` admits a valid Merkle-membership witness in `ℛ_{MR}`. -/
public theorem singleMerkleCircuit_satisfied_iff {p h : ℕ} [Fact p.Prime]
    {cHash1 : ArithCircuit p 1 1} {cHash2 : ArithCircuit p 2 1}
    {hash1 : ZMod p → ZMod p} {hash2 : ZMod p → ZMod p → ZMod p}
    (hC1 : ∀ a, evalArithCircuit cHash1 ![a] 0 = hash1 a)
    (hC2 : ∀ a b, evalArithCircuit cHash2 ![a, b] 0 = hash2 a b)
    (x : ZMod p × ZMod p) :
    (∃ wc, circuitSatisfies (singleMerkleCircuit h cHash1 cHash2) (encodeSingleStmt x) wc) ↔
      ∃ w : MerkleWitness p h, merkleRelation hash1 hash2 x w :=
  ⟨fun ⟨wc, hSat⟩ ↦ ⟨decodeMerkleWitness wc,
      merkleRelation_decode_of_circuitSatisfies_single hC1 hC2 hSat⟩,
    fun ⟨w, hRel⟩ ↦ ⟨encodeMerkleWitness w,
      circuitSatisfies_singleMerkleCircuit_of_merkleRelation hC1 hC2 hRel⟩⟩

/-- Helper evaluating the `0`, `1`, and `2 + j` outputs of `dualMerkleCircuit`. -/
private theorem eval_dualMerkleCircuit_outputs {p h : ℕ}
    {cHash1 : ArithCircuit p 1 1} {cHash2 : ArithCircuit p 2 1}
    {hash1 : ZMod p → ZMod p} {hash2 : ZMod p → ZMod p → ZMod p}
    (hC1 : ∀ a, evalArithCircuit cHash1 ![a] 0 = hash1 a)
    (hC2 : ∀ a b, evalArithCircuit cHash2 ![a, b] 0 = hash2 a b)
    (x : ZMod p × ZMod p × ZMod p) (wc : Fin (2 + (h + h)) → ZMod p)
    (hBool : ∀ i : Fin h,
      wc (Fin.natAdd 2 (Fin.castAdd h i)) =
        if decide (wc (Fin.natAdd 2 (Fin.castAdd h i)) = 1) then 1 else 0) :
    let inp := Fin.append (encodeDualStmt x) wc
    let w := decodeMerkleWitness wc
    let mr := recomputeRoot hash2 (hash2 w.r w.s) w.path.dirs w.path.siblings
    evalArithCircuit (dualMerkleCircuit h cHash1 cHash2) inp
        (Fin.castAdd h (Fin.castAdd 1 (0 : Fin 1))) = hash1 w.r - x.2.2 ∧
      evalArithCircuit (dualMerkleCircuit h cHash1 cHash2) inp
        (Fin.castAdd h (Fin.natAdd 1 (0 : Fin 1))) = (mr - x.1) * (mr - x.2.1) ∧
      ∀ j : Fin h,
        evalArithCircuit (dualMerkleCircuit h cHash1 cHash2) inp (Fin.natAdd 2 j) =
          wc (Fin.natAdd 2 (Fin.castAdd h j)) * (wc (Fin.natAdd 2 (Fin.castAdd h j)) - 1) := by
  intro inp w mr
  have hInR : inp ∘ dualSelectR h = ![w.r] := by
    funext k; fin_cases k
    change inp (Fin.natAdd 3 (Fin.castAdd (h + h) 0)) = w.r
    simp only [inp, w, decodeMerkleWitness, Fin.append_right]
  have hInRS : inp ∘ dualSelectRS h = ![w.r, w.s] := by
    funext k; fin_cases k
    · change inp (Fin.natAdd 3 (Fin.castAdd (h + h) 0)) = w.r
      simp only [inp, w, decodeMerkleWitness, Fin.append_right]
    · change inp (Fin.natAdd 3 (Fin.castAdd (h + h) 1)) = w.s
      simp only [inp, w, decodeMerkleWitness, Fin.append_right]
  have hInSn : inp ∘ dualSelectSn h = ![x.2.2] := by
    funext k; fin_cases k
    change inp (Fin.castAdd (2 + (h + h)) 2) = x.2.2
    simp only [inp, encodeDualStmt, Fin.append_left, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
  have hInRoots : inp ∘ dualSelectRoots h = ![x.1, x.2.1] := by
    funext k; fin_cases k
    · change inp (Fin.castAdd (2 + (h + h)) 0) = x.1
      simp only [inp, encodeDualStmt, Fin.append_left, Matrix.cons_val_zero]
    · change inp (Fin.castAdd (2 + (h + h)) 1) = x.2.1
      simp only [inp, encodeDualStmt, Fin.append_left, Matrix.cons_val_one, Matrix.cons_val_zero]
  have hInDS : inp ∘ dualSelectDirsSibs h =
      Fin.append (fun i : Fin h ↦ if w.path.dirs i then 1 else 0) w.path.siblings := by
    funext k
    induction k using Fin.addCases with
    | left i =>
      simp only [Function.comp_apply, inp, dualSelectDirsSibs, Fin.append_right, Fin.append_left]
      exact hBool i
    | right i =>
      simp only [Function.comp_apply, inp, w, decodeMerkleWitness, dualSelectDirsSibs,
        Fin.append_right]
  have hInDirs : inp ∘ dualSelectDirs h =
      fun i : Fin h ↦ wc (Fin.natAdd 2 (Fin.castAdd h i)) := by
    funext i
    simp only [Function.comp_apply, inp, dualSelectDirs, Fin.append_right]
  have hLeafVec :
      evalArithCircuit (cHash2.mapInputs (dualSelectRS h)) inp = ![hash2 w.r w.s] := by
    funext k
    have hk : k = 0 := Subsingleton.elim k 0
    subst hk
    simp only [evalArithCircuit_mapInputs, hInRS, Matrix.cons_val_zero]
    exact hC2 w.r w.s
  refine ⟨?_, ?_, ?_⟩
  · rw [dualMerkleCircuit, evalArithCircuit_append, Fin.append_left, evalArithCircuit_append,
      Fin.append_left, evalArithCircuit_comp, eval_subCircuit]
    have h0eq : (0 : Fin (1 + 1)) = Fin.castAdd 1 (0 : Fin 1) := rfl
    have h1eq : (1 : Fin (1 + 1)) = Fin.natAdd 1 (0 : Fin 1) := rfl
    rw [h0eq, h1eq]
    simp only [evalArithCircuit_append, Fin.append_left, Fin.append_right,
      evalArithCircuit_mapInputs, evalArithCircuit_wiring, hInR, hInSn, Matrix.cons_val_zero]
    exact congrArg (· - x.2.2) (hC1 w.r)
  · rw [dualMerkleCircuit, evalArithCircuit_append, Fin.append_left, evalArithCircuit_append,
      Fin.append_right, evalArithCircuit_comp, eval_orEqCircuit]
    have h0eq : (0 : Fin (1 + 2)) = Fin.castAdd 2 (0 : Fin 1) := rfl
    have h1eq : (1 : Fin (1 + 2)) = Fin.natAdd 1 (0 : Fin 2) := rfl
    have h2eq : (2 : Fin (1 + 2)) = Fin.natAdd 1 (1 : Fin 2) := rfl
    rw [evalArithCircuit_append, h0eq, h1eq, h2eq]
    simp only [Fin.append_left, Fin.append_right, evalArithCircuit_wiring, hInRoots,
      Matrix.cons_val_zero, Matrix.cons_val_one, evalArithCircuit_comp, evalArithCircuit_append,
      hLeafVec, hInDS, eval_merkleFoldCircuit hC2]
    rfl
  · intro j
    rw [dualMerkleCircuit, evalArithCircuit_append, Fin.append_right,
      evalArithCircuit_mapInputs, hInDirs]
    exact eval_boolVecCircuit p (fun i ↦ wc (Fin.natAdd 2 (Fin.castAdd h i))) j

/-- **Exact completeness of `dualMerkleCircuit`**: any witness in `ℛ_{MR_A} ∪ ℛ_{MR_B}`
satisfies all constraints of `dualMerkleCircuit`. -/
public theorem circuitSatisfies_dualMerkleCircuit_of_dualMerkleRelation {p h : ℕ} [Fact p.Prime]
    {cHash1 : ArithCircuit p 1 1} {cHash2 : ArithCircuit p 2 1}
    {hash1 : ZMod p → ZMod p} {hash2 : ZMod p → ZMod p → ZMod p}
    (hC1 : ∀ a, evalArithCircuit cHash1 ![a] 0 = hash1 a)
    (hC2 : ∀ a b, evalArithCircuit cHash2 ![a, b] 0 = hash2 a b)
    {x : ZMod p × ZMod p × ZMod p} {w : MerkleWitness p h}
    (hRel : dualMerkleRelation hash1 hash2 x w) :
    circuitSatisfies (dualMerkleCircuit h cHash1 cHash2)
      (encodeDualStmt x) (encodeMerkleWitness w) := by
  have hBool : ∀ i : Fin h,
      encodeMerkleWitness w (Fin.natAdd 2 (Fin.castAdd h i)) =
        if decide (encodeMerkleWitness w (Fin.natAdd 2 (Fin.castAdd h i)) = 1) then 1 else 0 := by
    intro i
    simp only [encodeMerkleWitness, Fin.append_right, Fin.append_left]
    cases w.path.dirs i with
    | false =>
      have h01 : (0 : ZMod p) ≠ 1 := zero_ne_one
      simp [h01]
    | true => simp
  have hDec := decodeMerkleWitness_encode w
  have ⟨h0, h1, h2⟩ := eval_dualMerkleCircuit_outputs hC1 hC2 x (encodeMerkleWitness w) hBool
  rw [hDec] at h0 h1
  obtain ⟨hSn, hOr⟩ := dualMerkleRelation_iff.mp hRel
  intro j
  induction j using Fin.addCases with
  | left k =>
    fin_cases k
    · change evalArithCircuit (dualMerkleCircuit h cHash1 cHash2) _
        (Fin.castAdd h (Fin.castAdd 1 (0 : Fin 1))) = 0
      rw [h0, ← hSn, sub_self]
    · change evalArithCircuit (dualMerkleCircuit h cHash1 cHash2) _
        (Fin.castAdd h (Fin.natAdd 1 (0 : Fin 1))) = 0
      rw [h1]
      rcases hOr with hA | hB
      · rw [hA, sub_self, zero_mul]
      · rw [hB, sub_self, mul_zero]
  | right i =>
    rw [h2 i]
    simp only [encodeMerkleWitness, Fin.append_right, Fin.append_left]
    cases w.path.dirs i <;> simp

/-- **Exact soundness of `dualMerkleCircuit`**: over a prime field `ZMod p` (an integral domain),
any satisfying circuit witness decodes to a valid witness in `ℛ_{MR_A} ∪ ℛ_{MR_B}`. -/
public theorem dualMerkleRelation_decode_of_circuitSatisfies_dual {p h : ℕ} [Fact p.Prime]
    {cHash1 : ArithCircuit p 1 1} {cHash2 : ArithCircuit p 2 1}
    {hash1 : ZMod p → ZMod p} {hash2 : ZMod p → ZMod p → ZMod p}
    (hC1 : ∀ a, evalArithCircuit cHash1 ![a] 0 = hash1 a)
    (hC2 : ∀ a b, evalArithCircuit cHash2 ![a, b] 0 = hash2 a b)
    {x : ZMod p × ZMod p × ZMod p} {wc : Fin (2 + (h + h)) → ZMod p}
    (hSat : circuitSatisfies (dualMerkleCircuit h cHash1 cHash2) (encodeDualStmt x) wc) :
    dualMerkleRelation hash1 hash2 x (decodeMerkleWitness wc) := by
  have hBool : ∀ i : Fin h,
      wc (Fin.natAdd 2 (Fin.castAdd h i)) =
        if decide (wc (Fin.natAdd 2 (Fin.castAdd h i)) = 1) then 1 else 0 := by
    intro i
    have hi := hSat (Fin.natAdd 2 i)
    rw [dualMerkleCircuit, evalArithCircuit_append, Fin.append_right,
      evalArithCircuit_mapInputs] at hi
    have hdir : (Fin.append (encodeDualStmt x) wc) ∘ dualSelectDirs h =
        fun j : Fin h ↦ wc (Fin.natAdd 2 (Fin.castAdd h j)) := by
      funext j; simp only [Function.comp_apply, dualSelectDirs, Fin.append_right]
    rw [hdir, eval_boolVecCircuit] at hi
    exact zmod_eq_ite_of_mul_sub_one_eq_zero hi
  have ⟨h0, h1, _⟩ := eval_dualMerkleCircuit_outputs hC1 hC2 x wc hBool
  have hSn : hash1 (decodeMerkleWitness wc).r - x.2.2 = 0 :=
    h0.symm.trans (hSat (Fin.castAdd h (Fin.castAdd 1 (0 : Fin 1))))
  have hOrMul : (recomputeRoot hash2
      (hash2 (decodeMerkleWitness wc).r (decodeMerkleWitness wc).s)
      (decodeMerkleWitness wc).path.dirs (decodeMerkleWitness wc).path.siblings - x.1) *
      (recomputeRoot hash2
      (hash2 (decodeMerkleWitness wc).r (decodeMerkleWitness wc).s)
      (decodeMerkleWitness wc).path.dirs (decodeMerkleWitness wc).path.siblings - x.2.1) = 0 :=
    h1.symm.trans (hSat (Fin.castAdd h (Fin.natAdd 1 (0 : Fin 1))))
  apply dualMerkleRelation_iff.mpr
  refine ⟨(sub_eq_zero.mp hSn).symm, ?_⟩
  rcases mul_eq_zero.mp hOrMul with hA | hB
  · exact Or.inl (sub_eq_zero.mp hA)
  · exact Or.inr (sub_eq_zero.mp hB)

/-- **Exact satisfaction equivalence for `dualMerkleCircuit`**: satisfiability of the dual-root
arithmetic circuit is equivalent to membership in `ℛ_{MR_A} ∪ ℛ_{MR_B}`. -/
public theorem dualMerkleCircuit_satisfied_iff {p h : ℕ} [Fact p.Prime]
    {cHash1 : ArithCircuit p 1 1} {cHash2 : ArithCircuit p 2 1}
    {hash1 : ZMod p → ZMod p} {hash2 : ZMod p → ZMod p → ZMod p}
    (hC1 : ∀ a, evalArithCircuit cHash1 ![a] 0 = hash1 a)
    (hC2 : ∀ a b, evalArithCircuit cHash2 ![a, b] 0 = hash2 a b)
    (x : ZMod p × ZMod p × ZMod p) :
    (∃ wc, circuitSatisfies (dualMerkleCircuit h cHash1 cHash2) (encodeDualStmt x) wc) ↔
      ∃ w : MerkleWitness p h, dualMerkleRelation hash1 hash2 x w :=
  ⟨fun ⟨wc, hSat⟩ ↦ ⟨decodeMerkleWitness wc,
      dualMerkleRelation_decode_of_circuitSatisfies_dual hC1 hC2 hSat⟩,
    fun ⟨w, hRel⟩ ↦ ⟨encodeMerkleWitness w,
      circuitSatisfies_dualMerkleCircuit_of_dualMerkleRelation hC1 hC2 hRel⟩⟩

/-! ### Definition 3 & Proposition 1 (`main.tex:140-164`) -/

/-- **Definition 3 (`main.tex:140-156`)**: The Merkle-tree zkSNARK protocol
`(Setup, Prove, Verify_Snark)` for `ℛ_{MR_I}` induced by running an underlying arithmetic-circuit
zkSNARK `zk` on `singleMerkleCircuit`. -/
public def merkleSnarkProtocol {p h ppDim : ℕ} {Proof : Type*}
    (zk : ArithSnarkProtocol p ppDim 2 (2 + (h + h)) Proof) :
    SnarkProtocol (Fin ppDim → ZMod p) (ZMod p × ZMod p) (MerkleWitness p h) Proof :=
  zk.pullback encodeSingleStmt encodeMerkleWitness

/-- **Definition 3 + Note (`main.tex:140-158`)**: The dual-root OR Merkle-tree zkSNARK protocol
`(Setup, Prove, Verify_Snark)` for `ℛ_{MR_A} ∪ ℛ_{MR_B}` induced by running an underlying
arithmetic-circuit zkSNARK `zk` on `dualMerkleCircuit`. -/
public def dualMerkleSnarkProtocol {p h ppDim : ℕ} {Proof : Type*}
    (zk : ArithSnarkProtocol p ppDim 3 (2 + (h + h)) Proof) :
    SnarkProtocol (Fin ppDim → ZMod p) (ZMod p × ZMod p × ZMod p) (MerkleWitness p h) Proof :=
  zk.pullback encodeDualStmt encodeMerkleWitness

/-- **Proposition 1 (`main.tex:159-164`, single-root)**: When the hash functions admit arithmetic
circuits `cHash1, cHash2` over `ZMod p` and `zk` is a zkSNARK protocol for
`singleMerkleCircuit h cHash1 cHash2`, the `(Setup, Prove, Verify_Snark)` algorithms of
Definition 3 define a zkSNARK protocol for `ℛ_{MR_I}` preserving completeness, soundness,
zero-knowledge, succinctness, and witness-extractability. -/
public theorem proposition_1_merkle_snark_preserves_properties {p h ppDim : ℕ} [Fact p.Prime]
    {Proof : Type*}
    {cHash1 : ArithCircuit p 1 1} {cHash2 : ArithCircuit p 2 1}
    {hash1 : ZMod p → ZMod p} {hash2 : ZMod p → ZMod p → ZMod p}
    (hC1 : ∀ a, evalArithCircuit cHash1 ![a] 0 = hash1 a)
    (hC2 : ∀ a b, evalArithCircuit cHash2 ![a, b] 0 = hash2 a b)
    {zk : ArithSnarkProtocol p ppDim 2 (2 + (h + h)) Proof}
    {proofSize : Proof → ℕ}
    {AdmP₁ : SnarkProverAdv (Fin ppDim → ZMod p) (ZMod p × ZMod p) Proof → Prop}
    {AdmP₂ : SnarkProverAdv (Fin ppDim → ZMod p) (Fin 2 → ZMod p) Proof → Prop}
    {AdmD₁ : SnarkDistinguisher (Fin ppDim → ZMod p) (ZMod p × ZMod p) Proof → Prop}
    {AdmD₂ : SnarkDistinguisher (Fin ppDim → ZMod p) (Fin 2 → ZMod p) Proof → Prop}
    (hAdmP : ∀ A, AdmP₁ A → AdmP₂ (mapProverAdv encodeSingleStmt A))
    (hAdmD : ∀ D, AdmD₁ D → ∀ x, AdmD₂ (constDistinguisher D x))
    (hZK : IsZkSnark zk (circuitSatisfies (singleMerkleCircuit h cHash1 cHash2))
      proofSize AdmP₂ AdmD₂) :
    IsZkSnark (merkleSnarkProtocol zk) (merkleRelation hash1 hash2)
      proofSize AdmP₁ AdmD₁ :=
  isZkSnark_pullback encodeSingleStmt encodeMerkleWitness (some ∘ decodeMerkleWitness)
    (fun _ _ hRel ↦ circuitSatisfies_singleMerkleCircuit_of_merkleRelation hC1 hC2 hRel)
    (fun _ wc hSat ↦ ⟨decodeMerkleWitness wc, rfl,
      merkleRelation_decode_of_circuitSatisfies_single hC1 hC2 hSat⟩)
    hAdmP hAdmD hZK

/-- **Proposition 1 (`main.tex:158-164`, dual-root OR)**: When the hash functions admit
arithmetic circuits `cHash1, cHash2` over `ZMod p` and `zk` is a zkSNARK protocol for
`dualMerkleCircuit h cHash1 cHash2`, the dual-root `(Setup, Prove, Verify_Snark)` algorithms
preserve completeness, soundness, zero-knowledge, succinctness, and witness-extractability for
`ℛ_{MR_A} ∪ ℛ_{MR_B}`. -/
public theorem proposition_1_dual_merkle_snark_preserves_properties {p h ppDim : ℕ} [Fact p.Prime]
    {Proof : Type*}
    {cHash1 : ArithCircuit p 1 1} {cHash2 : ArithCircuit p 2 1}
    {hash1 : ZMod p → ZMod p} {hash2 : ZMod p → ZMod p → ZMod p}
    (hC1 : ∀ a, evalArithCircuit cHash1 ![a] 0 = hash1 a)
    (hC2 : ∀ a b, evalArithCircuit cHash2 ![a, b] 0 = hash2 a b)
    {zk : ArithSnarkProtocol p ppDim 3 (2 + (h + h)) Proof}
    {proofSize : Proof → ℕ}
    {AdmP₁ : SnarkProverAdv (Fin ppDim → ZMod p) (ZMod p × ZMod p × ZMod p) Proof → Prop}
    {AdmP₂ : SnarkProverAdv (Fin ppDim → ZMod p) (Fin 3 → ZMod p) Proof → Prop}
    {AdmD₁ : SnarkDistinguisher (Fin ppDim → ZMod p) (ZMod p × ZMod p × ZMod p) Proof → Prop}
    {AdmD₂ : SnarkDistinguisher (Fin ppDim → ZMod p) (Fin 3 → ZMod p) Proof → Prop}
    (hAdmP : ∀ A, AdmP₁ A → AdmP₂ (mapProverAdv encodeDualStmt A))
    (hAdmD : ∀ D, AdmD₁ D → ∀ x, AdmD₂ (constDistinguisher D x))
    (hZK : IsZkSnark zk (circuitSatisfies (dualMerkleCircuit h cHash1 cHash2))
      proofSize AdmP₂ AdmD₂) :
    IsZkSnark (dualMerkleSnarkProtocol zk) (dualMerkleRelation hash1 hash2)
      proofSize AdmP₁ AdmD₁ :=
  isZkSnark_pullback encodeDualStmt encodeMerkleWitness (some ∘ decodeMerkleWitness)
    (fun _ _ hRel ↦ circuitSatisfies_dualMerkleCircuit_of_dualMerkleRelation hC1 hC2 hRel)
    (fun _ wc hSat ↦ ⟨decodeMerkleWitness wc, rfl,
      dualMerkleRelation_decode_of_circuitSatisfies_dual hC1 hC2 hSat⟩)
    hAdmP hAdmD hZK

/-- **Proposition 1 (`main.tex:159-164`, simulation-extractability, single-root)**:
simulation-extractability of the underlying arithmetic-circuit zkSNARK transfers directly to
`merkleSnarkProtocol` for `ℛ_{MR_I}`. -/
public theorem proposition_1_merkle_snark_simulation_extractable {p h ppDim : ℕ} [Fact p.Prime]
    {Proof : Type*}
    {cHash1 : ArithCircuit p 1 1} {cHash2 : ArithCircuit p 2 1}
    {hash1 : ZMod p → ZMod p} {hash2 : ZMod p → ZMod p → ZMod p}
    (hC1 : ∀ a, evalArithCircuit cHash1 ![a] 0 = hash1 a)
    (hC2 : ∀ a b, evalArithCircuit cHash2 ![a, b] 0 = hash2 a b)
    {zk : ArithSnarkProtocol p ppDim 2 (2 + (h + h)) Proof}
    {simTranscript : ℕ → (Fin ppDim → ZMod p) → PMF (List ((ZMod p × ZMod p) × Proof))}
    {AdmS₁ : SnarkSimProverAdv (Fin ppDim → ZMod p) (ZMod p × ZMod p) Proof → Prop}
    {AdmS₂ : SnarkSimProverAdv (Fin ppDim → ZMod p) (Fin 2 → ZMod p) Proof → Prop}
    (hAdmS : ∀ A, AdmS₁ A →
      ∃ A₂, AdmS₂ A₂ ∧ ∀ lam pp q,
        A₂ lam pp (q.map fun item ↦ (encodeSingleStmt item.1, item.2)) =
          (A lam pp q).map fun item ↦ (encodeSingleStmt item.1, item.2))
    (hSimExt : SnarkSimulationExtractability zk
      (circuitSatisfies (singleMerkleCircuit h cHash1 cHash2))
      (fun lam pp ↦ (simTranscript lam pp).map
        (List.map fun item ↦ (encodeSingleStmt item.1, item.2)))
      AdmS₂) :
    SnarkSimulationExtractability (merkleSnarkProtocol zk) (merkleRelation hash1 hash2)
      simTranscript AdmS₁ :=
  snarkSimulationExtractability_pullback encodeSingleStmt encodeMerkleWitness
    (some ∘ decodeMerkleWitness) (encodeSingleStmt_injective p)
    (fun _ wc hSat ↦ ⟨decodeMerkleWitness wc, rfl,
      merkleRelation_decode_of_circuitSatisfies_single hC1 hC2 hSat⟩)
    hAdmS hSimExt

/-- **Proposition 1 (`main.tex:158-164`, simulation-extractability, dual-root OR)**:
simulation-extractability of the underlying arithmetic-circuit zkSNARK transfers directly to
`dualMerkleSnarkProtocol` for `ℛ_{MR_A} ∪ ℛ_{MR_B}`. -/
public theorem proposition_1_dual_merkle_snark_simulation_extractable {p h ppDim : ℕ} [Fact p.Prime]
    {Proof : Type*}
    {cHash1 : ArithCircuit p 1 1} {cHash2 : ArithCircuit p 2 1}
    {hash1 : ZMod p → ZMod p} {hash2 : ZMod p → ZMod p → ZMod p}
    (hC1 : ∀ a, evalArithCircuit cHash1 ![a] 0 = hash1 a)
    (hC2 : ∀ a b, evalArithCircuit cHash2 ![a, b] 0 = hash2 a b)
    {zk : ArithSnarkProtocol p ppDim 3 (2 + (h + h)) Proof}
    {simTranscript : ℕ → (Fin ppDim → ZMod p) →
      PMF (List ((ZMod p × ZMod p × ZMod p) × Proof))}
    {AdmS₁ : SnarkSimProverAdv (Fin ppDim → ZMod p) (ZMod p × ZMod p × ZMod p) Proof → Prop}
    {AdmS₂ : SnarkSimProverAdv (Fin ppDim → ZMod p) (Fin 3 → ZMod p) Proof → Prop}
    (hAdmS : ∀ A, AdmS₁ A →
      ∃ A₂, AdmS₂ A₂ ∧ ∀ lam pp q,
        A₂ lam pp (q.map fun item ↦ (encodeDualStmt item.1, item.2)) =
          (A lam pp q).map fun item ↦ (encodeDualStmt item.1, item.2))
    (hSimExt : SnarkSimulationExtractability zk
      (circuitSatisfies (dualMerkleCircuit h cHash1 cHash2))
      (fun lam pp ↦ (simTranscript lam pp).map
        (List.map fun item ↦ (encodeDualStmt item.1, item.2)))
      AdmS₂) :
    SnarkSimulationExtractability (dualMerkleSnarkProtocol zk) (dualMerkleRelation hash1 hash2)
      simTranscript AdmS₁ :=
  snarkSimulationExtractability_pullback encodeDualStmt encodeMerkleWitness
    (some ∘ decodeMerkleWitness) (encodeDualStmt_injective p)
    (fun _ wc hSat ↦ ⟨decodeMerkleWitness wc, rfl,
      dualMerkleRelation_decode_of_circuitSatisfies_dual hC1 hC2 hSat⟩)
    hAdmS hSimExt

end Papers.arxiv_2102_04660

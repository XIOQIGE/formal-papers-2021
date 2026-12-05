module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Michael Fuchs, Hexuan Liu, Guan-Ru Yu,
"A Short Note on the Exact Counting of Tree-Child Networks", arXiv:2110.03842 (v1),
https://arxiv.org/abs/2110.03842. Original paper copyright (c) 2021 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2110_03842.Network
public import Papers.arxiv_2110_03842.WordSplitting

/-!
# Reconstructed Vertex Type and Digraph for the Inverse Map

This module defines the $2n + 2k$-element vertex type `ReconstructedVert n k`, the position-to-
vertex map `posVert`, the reconstructed digraph `reconstructedDAG`, and its acyclicity proof
for the inverse construction of Theorem 1 (Section 2, lines 170–194 and Figures 2–3) of
Michael Fuchs, Hexuan Liu, and Guan-Ru Yu, *"A Short Note on the Exact Counting of Tree-Child
Networks"* (`arXiv:2110.03842v1`).

## Main declarations

- `ReconstructedVert`, `card_reconstructedVert`
- `treeLeafAt`, `unaryLetter`, `unaryIndex`, `binaryLetter`, `binaryIndex`, `posVert`, `vertRank`
- `rCut`, `existsUnique_slice`, `reconstructedDAG`, `reconstructedLeafEmb`,
  `isAcyclic_reconstructedDAG`

## Source correspondence

- `bij-OTCs.tex`: Section 2, *"From
  $\mathcal{H}_{n-1,k}\times\{1,\ldots,n\}^{\underline{k}}$ to $\mathcal{OTC}_{n,k}$"*
  (lines 170–194 and Figures 2–3).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2110_03842

open Finset Function Relation Digraph

/-! ### Section 1: Reconstructed Vertex Type and Position-to-Vertex Assignment -/

/-- Canonical $2n + 2k$-element vertex type for the inverse construction of Section 2
(lines 183–187 of `arXiv:2110.03842v1`):
- `root`: the unique root;
- `binary j`: the $n - 1 - k$ binary internal nodes indexed by `Fin (n - 1 - k)`;
- `unary i occ`: the $2k$ unary internal nodes (two occurrences per element of `A`);
- `ret i`: the $k$ reticulation nodes;
- `leaf x`: the $n$ labeled leaves (`x : Finset.Icc 1 n`). -/
inductive ReconstructedVert (n k : ℕ) : Type
  | root
  | binary (j : Fin (n - 1 - k))
  | unary (i : Fin k) (occ : Bool)
  | ret (i : Fin k)
  | leaf (x : Finset.Icc 1 n)
  deriving DecidableEq

/-- Equivalence between `ReconstructedVert n k` and an explicit sum of `Fin` types. -/
def reconstructedVertEquivSum (n k : ℕ) :
    ReconstructedVert n k ≃
      Unit ⊕ Fin (n - 1 - k) ⊕ (Fin k × Bool) ⊕ Fin k ⊕ Finset.Icc 1 n where
  toFun
    | .root => .inl ()
    | .binary j => .inr (.inl j)
    | .unary i occ => .inr (.inr (.inl (i, occ)))
    | .ret i => .inr (.inr (.inr (.inl i)))
    | .leaf x => .inr (.inr (.inr (.inr x)))
  invFun
    | .inl () => .root
    | .inr (.inl j) => .binary j
    | .inr (.inr (.inl (i, occ))) => .unary i occ
    | .inr (.inr (.inr (.inl i))) => .ret i
    | .inr (.inr (.inr (.inr x))) => .leaf x
  left_inv v := by cases v <;> rfl
  right_inv s := by
    rcases s with _ | _ | ⟨_, _⟩ | _ | _ <;> rfl

instance instFintypeReconstructedVert (n k : ℕ) : Fintype (ReconstructedVert n k) :=
  Fintype.ofEquiv _ (reconstructedVertEquivSum n k).symm

/-- For `k < n`, `Fintype.card (ReconstructedVert n k) = 2 * n + 2 * k`. -/
@[simp] theorem card_reconstructedVert {n k : ℕ} (hk : k < n) :
    Fintype.card (ReconstructedVert n k) = 2 * n + 2 * k := by
  rw [Fintype.card_congr (reconstructedVertEquivSum n k)]
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin, Fintype.card_prod,
    Fintype.card_bool, Fintype.card_coe, Nat.card_Icc]
  omega

/-- Cardinality of `τ.treeLeaves` when `k < n`. -/
theorem card_treeLeaves_of_lt {n k : ℕ} (hk : k < n) (τ : KTuple n k) :
    τ.treeLeaves.card = n - k := by
  rw [KTuple.treeLeaves_def, Finset.card_sdiff_of_subset (Finset.subset_univ _),
    Finset.card_univ, Fintype.card_coe, Nat.card_Icc, τ.card_retLeaves]
  omega

/-- The `r`-th tree leaf label (`r : Fin (n - k)`) in increasing order outside `τ.retLeaves`. -/
def treeLeafAt {n k : ℕ} (hk : k < n) (τ : KTuple n k) (r : Fin (n - k)) : Finset.Icc 1 n :=
  (τ.treeLeaves.orderIsoOfFin (card_treeLeaves_of_lt hk τ) r).1

/-- `treeLeafAt hk τ` is strictly monotone. -/
theorem treeLeafAt_strictMono {n k : ℕ} (hk : k < n) (τ : KTuple n k) :
    StrictMono (treeLeafAt hk τ) :=
  fun _ _ hab ↦ (τ.treeLeaves.orderIsoOfFin (card_treeLeaves_of_lt hk τ)).strictMono hab

/-- `treeLeafAt hk τ` is injective. -/
theorem treeLeafAt_injective {n k : ℕ} (hk : k < n) (τ : KTuple n k) :
    Function.Injective (treeLeafAt hk τ) :=
  (treeLeafAt_strictMono hk τ).injective

/-- Every `treeLeafAt hk τ r` belongs to `τ.treeLeaves` (i.e. is not in `τ.retLeaves`). -/
theorem treeLeafAt_mem_treeLeaves {n k : ℕ} (hk : k < n) (τ : KTuple n k) (r : Fin (n - k)) :
    treeLeafAt hk τ r ∈ τ.treeLeaves :=
  (τ.treeLeaves.orderIsoOfFin (card_treeLeaves_of_lt hk τ) r).2

/-- Every `x ∈ τ.treeLeaves` equals `treeLeafAt hk τ r` for a unique `r : Fin (n - k)`. -/
theorem existsUnique_treeLeafAt_eq {n k : ℕ} (hk : k < n) (τ : KTuple n k)
    {x : Finset.Icc 1 n} (hx : x ∈ τ.treeLeaves) :
    ∃! r : Fin (n - k), treeLeafAt hk τ r = x := by
  let iso := τ.treeLeaves.orderIsoOfFin (card_treeLeaves_of_lt hk τ)
  refine ⟨iso.symm ⟨x, hx⟩, congrArg Subtype.val (iso.apply_symm_apply ⟨x, hx⟩), ?_⟩
  intro r hr
  exact treeLeafAt_injective hk τ
    (hr.trans (congrArg Subtype.val (iso.apply_symm_apply ⟨x, hx⟩)).symm)

/-- The `i`-th element of `A.1` in increasing order (`i : Fin k`). -/
def unaryLetter {m k : ℕ} (A : {A : Finset (Fin m) // A.card = k}) (i : Fin k) : Fin m :=
  A.1.orderEmbOfFin A.2 i

/-- `unaryLetter A` is strictly monotone. -/
theorem unaryLetter_strictMono {m k : ℕ} (A : {A : Finset (Fin m) // A.card = k}) :
    StrictMono (unaryLetter A) :=
  (A.1.orderEmbOfFin A.2).strictMono

/-- `unaryLetter A` is injective. -/
theorem unaryLetter_injective {m k : ℕ} (A : {A : Finset (Fin m) // A.card = k}) :
    Function.Injective (unaryLetter A) :=
  (A.1.orderEmbOfFin A.2).injective

/-- `unaryLetter A i ∈ A.1`. -/
theorem unaryLetter_mem {m k : ℕ} (A : {A : Finset (Fin m) // A.card = k}) (i : Fin k) :
    unaryLetter A i ∈ A.1 :=
  Finset.orderEmbOfFin_mem A.1 A.2 i

/-- Unique index `i : Fin k` with `unaryLetter A i = a` for `a ∈ A.1`. -/
def unaryIndex {m k : ℕ} (A : {A : Finset (Fin m) // A.card = k}) {a : Fin m} (ha : a ∈ A.1) :
    Fin k :=
  (A.1.orderIsoOfFin A.2).symm ⟨a, ha⟩

/-- `unaryLetter A (unaryIndex A ha) = a`. -/
@[simp] theorem unaryLetter_unaryIndex {m k : ℕ} (A : {A : Finset (Fin m) // A.card = k})
    {a : Fin m} (ha : a ∈ A.1) : unaryLetter A (unaryIndex A ha) = a := by
  unfold unaryLetter unaryIndex
  rw [← Finset.coe_orderIsoOfFin_apply A.1 A.2]
  exact congrArg Subtype.val ((A.1.orderIsoOfFin A.2).apply_symm_apply ⟨a, ha⟩)

/-- `unaryIndex A (unaryLetter_mem A i) = i`. -/
@[simp] theorem unaryIndex_unaryLetter {m k : ℕ} (A : {A : Finset (Fin m) // A.card = k})
    (i : Fin k) : unaryIndex A (unaryLetter_mem A i) = i :=
  unaryLetter_injective A (unaryLetter_unaryIndex A (unaryLetter_mem A i))

/-- The `j`-th element of `Finset.univ \ A.1` in increasing order (`j : Fin (m - k)`). -/
def binaryLetter {m k : ℕ} (A : {A : Finset (Fin m) // A.card = k}) (j : Fin (m - k)) : Fin m :=
  compOrderEmb A.1 A.2 j

/-- `binaryLetter A` is strictly monotone. -/
theorem binaryLetter_strictMono {m k : ℕ} (A : {A : Finset (Fin m) // A.card = k}) :
    StrictMono (binaryLetter A) :=
  (compOrderEmb A.1 A.2).strictMono

/-- `binaryLetter A` is injective. -/
theorem binaryLetter_injective {m k : ℕ} (A : {A : Finset (Fin m) // A.card = k}) :
    Function.Injective (binaryLetter A) :=
  (compOrderEmb A.1 A.2).injective

/-- `binaryLetter A j ∉ A.1`. -/
theorem binaryLetter_not_mem {m k : ℕ} (A : {A : Finset (Fin m) // A.card = k})
    (j : Fin (m - k)) : binaryLetter A j ∉ A.1 := by
  have hmem := Finset.orderEmbOfFin_mem (Finset.univ \ A.1)
    (by rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin, A.2]) j
  exact (Finset.mem_sdiff.mp hmem).2

/-- Unique index `j : Fin (m - k)` with `binaryLetter A j = b` for `b ∉ A.1`. -/
def binaryIndex {m k : ℕ} (A : {A : Finset (Fin m) // A.card = k}) {b : Fin m} (hb : b ∉ A.1) :
    Fin (m - k) :=
  ((Finset.univ \ A.1).orderIsoOfFin
    (by rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin, A.2])).symm ⟨b, Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, hb⟩⟩

/-- `binaryLetter A (binaryIndex A hb) = b`. -/
@[simp] theorem binaryLetter_binaryIndex {m k : ℕ} (A : {A : Finset (Fin m) // A.card = k})
    {b : Fin m} (hb : b ∉ A.1) : binaryLetter A (binaryIndex A hb) = b := by
  unfold binaryLetter binaryIndex
  change (((Finset.univ \ A.1).orderEmbOfFin _)
    (((Finset.univ \ A.1).orderIsoOfFin _).symm ⟨b, _⟩)) = b
  rw [← Finset.coe_orderIsoOfFin_apply]
  exact congrArg Subtype.val (((Finset.univ \ A.1).orderIsoOfFin _).apply_symm_apply _)

/-- `binaryIndex A (binaryLetter_not_mem A j) = j`. -/
@[simp] theorem binaryIndex_binaryLetter {m k : ℕ} (A : {A : Finset (Fin m) // A.card = k})
    (j : Fin (m - k)) : binaryIndex A (binaryLetter_not_mem A j) = j :=
  binaryLetter_injective A (binaryLetter_binaryIndex A (binaryLetter_not_mem A j))

/-- The internal tree vertex of `ReconstructedVert n k` for position `idx` in `w₀.1`. -/
def posVert {n k : ℕ} (w₀ : CWord (n - 1) 0)
    (A : {A : Finset (Fin (n - 1)) // A.card = k})
    (idx : ℕ) (hidx : idx < w₀.1.length) : ReconstructedVert n k :=
  let c := w₀.1[idx]'hidx
  if hc : c ∈ A.1 then
    if idx = firstOccIdx w₀.1 c then .unary (unaryIndex A hc) false
    else .unary (unaryIndex A hc) true
  else
    .binary (binaryIndex A hc)

/-- Definitional unfolding of `posVert`. -/
lemma posVert_def {n k : ℕ} (w₀ : CWord (n - 1) 0)
    (A : {A : Finset (Fin (n - 1)) // A.card = k})
    (idx : ℕ) (hidx : idx < w₀.1.length) :
    posVert w₀ A idx hidx =
      let c := w₀.1[idx]'hidx
      if hc : c ∈ A.1 then
        if idx = firstOccIdx w₀.1 c then .unary (unaryIndex A hc) false
        else .unary (unaryIndex A hc) true
      else
        .binary (binaryIndex A hc) := rfl

/-- Topological rank of `ReconstructedVert n k` used to prove acyclicity of `reconstructedDAG`. -/
def vertRank {n k : ℕ} (w₀ : CWord (n - 1) 0)
    (A : {A : Finset (Fin (n - 1)) // A.card = k}) : ReconstructedVert n k → ℕ
  | .root => 0
  | .binary j => firstOccIdx w₀.1 (binaryLetter A j) + 1
  | .unary i false => firstOccIdx w₀.1 (unaryLetter A i) + 1
  | .unary i true => secondOccIdx w₀.1 (unaryLetter A i) + 1
  | .ret _ => 2 * (n - 1) + 1
  | .leaf _ => 2 * (n - 1) + 2

/-! ### Section 2: Reconstructed Digraph and Acyclicity -/

/-- Shorthand for the `r`-th cut position `splitCutPos w₀.1 A.1 A.2 r`. -/
def rCut {n k : ℕ} (w₀ : CWord (n - 1) 0)
    (A : {A : Finset (Fin (n - 1)) // A.card = k}) (r : ℕ) : ℕ :=
  splitCutPos w₀.1 A.1 A.2 r

/-- `rCut w₀ A 0 = 0`. -/
@[simp] theorem rCut_zero {n k : ℕ} (w₀ : CWord (n - 1) 0)
    (A : {A : Finset (Fin (n - 1)) // A.card = k}) : rCut w₀ A 0 = 0 := rfl

/-- For `k < n`, `rCut w₀ A (n - k) = w₀.1.length`. -/
@[simp] theorem rCut_end {n k : ℕ} (hk : k < n) (w₀ : CWord (n - 1) 0)
    (A : {A : Finset (Fin (n - 1)) // A.card = k}) :
    rCut w₀ A (n - k) = w₀.1.length := by
  have heq : n - 1 + 1 - k = n - k := by omega
  unfold rCut
  rw [← heq]
  exact splitCutPos_end w₀.1 A.1 A.2

/-- `rCut w₀ A` is monotone. -/
theorem rCut_mono {n k : ℕ} (w₀ : CWord (n - 1) 0)
    (A : {A : Finset (Fin (n - 1)) // A.card = k}) : Monotone (rCut w₀ A) :=
  w₀.2.splitCutPos_mono A.1 A.2

/-- For `1 ≤ r ≤ n - 1 - k`, `rCut w₀ A r = secondOccIdx w₀.1 (binaryLetter A ⟨r - 1, _⟩)`. -/
theorem rCut_of_pos {n k : ℕ} (w₀ : CWord (n - 1) 0)
    (A : {A : Finset (Fin (n - 1)) // A.card = k}) {r : ℕ} (hr1 : 1 ≤ r) (hr2 : r ≤ n - 1 - k) :
    rCut w₀ A r = secondOccIdx w₀.1 (binaryLetter A ⟨r - 1, by omega⟩) := by
  change (if r = 0 then 0
    else if hr : r - 1 < n - 1 - k then secondOccIdx w₀.1 (compOrderEmb A.1 A.2 ⟨r - 1, hr⟩)
    else w₀.1.length) = secondOccIdx w₀.1 (compOrderEmb A.1 A.2 ⟨r - 1, by omega⟩)
  rw [ite_eq_right (by omega), dite_eq_left (by omega)]

/-- For `1 ≤ r ≤ n - 1 - k`, `rCut w₀ A r < rCut w₀ A (r + 1)`. -/
theorem rCut_lt_succ {n k : ℕ} (w₀ : CWord (n - 1) 0)
    (A : {A : Finset (Fin (n - 1)) // A.card = k}) {r : ℕ} (hr1 : 1 ≤ r) (hr2 : r ≤ n - 1 - k) :
    rCut w₀ A r < rCut w₀ A (r + 1) :=
  w₀.2.splitCutPos_lt_succ A.1 A.2 hr1 hr2

/-- For `k < n`, every `idx < w₀.1.length` lies in a unique slice `[rCut r.1, rCut (r.1 + 1))`
for `r : Fin (n - k)`. -/
theorem existsUnique_slice {n k : ℕ} (hk : k < n) (w₀ : CWord (n - 1) 0)
    (A : {A : Finset (Fin (n - 1)) // A.card = k}) {idx : ℕ} (hidx : idx < w₀.1.length) :
    ∃! r : Fin (n - k), rCut w₀ A r.1 ≤ idx ∧ idx < rCut w₀ A (r.1 + 1) := by
  have hex : ∃ m : ℕ, m < n - k ∧ rCut w₀ A m ≤ idx ∧ idx < rCut w₀ A (m + 1) := by
    suffices h : ∀ p ≤ n - k, idx < rCut w₀ A p →
        ∃ m < p, rCut w₀ A m ≤ idx ∧ idx < rCut w₀ A (m + 1) by
      obtain ⟨m, hm1, hm2⟩ := h (n - k) le_rfl (by rw [rCut_end hk]; exact hidx)
      exact ⟨m, hm1, hm2⟩
    intro p
    induction p with
    | zero => intro _ hlt; simp at hlt
    | succ q ih =>
      intro hq hlt
      by_cases hq_le : rCut w₀ A q ≤ idx
      · exact ⟨q, Nat.lt_succ_self q, hq_le, hlt⟩
      · obtain ⟨m, hm1, hm2⟩ := ih (by omega) (not_le.mp hq_le)
        exact ⟨m, Nat.lt_succ_of_lt hm1, hm2⟩
  obtain ⟨m, hm_lt, hm1, hm2⟩ := hex
  refine ⟨⟨m, hm_lt⟩, ⟨hm1, hm2⟩, fun r ⟨hr1, hr2⟩ ↦ ?_⟩
  ext
  dsimp only
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := rCut_mono w₀ A (show r.1 + 1 ≤ m by omega); omega
  · have := rCut_mono w₀ A (show m + 1 ≤ r.1 by omega); omega

/-- The reconstructed digraph on `ReconstructedVert n k` associated to `(w₀, A, τ)` for `k < n`
(Section 2, lines 183–187 and Figures 2–3 of `arXiv:2110.03842v1`). -/
def reconstructedDAG {n k : ℕ} (hk : k < n) (w₀ : CWord (n - 1) 0)
    (A : {A : Finset (Fin (n - 1)) // A.card = k}) (τ : KTuple n k) :
    Digraph (ReconstructedVert n k) where
  Adj u v :=
    (∃ (r : Fin (n - k)) (idx : ℕ) (h1 : rCut w₀ A r.1 ≤ idx) (h2 : idx + 1 < rCut w₀ A (r.1 + 1)),
      have hidx1 : idx + 1 < w₀.1.length :=
        h2.trans_le (rCut_end hk w₀ A ▸ rCut_mono w₀ A (show r.1 + 1 ≤ n - k by omega))
      have hidx : idx < w₀.1.length := lt_trans (Nat.lt_add_one idx) hidx1
      u = posVert w₀ A idx hidx ∧ v = posVert w₀ A (idx + 1) hidx1) ∨
    (∃ h0 : 0 < rCut w₀ A 1,
      have hlen : 0 < w₀.1.length :=
        h0.trans_le (rCut_end hk w₀ A ▸ rCut_mono w₀ A (by omega))
      u = .root ∧ v = posVert w₀ A 0 hlen) ∨
    (rCut w₀ A 1 = 0 ∧ u = .root ∧ v = .leaf (treeLeafAt hk τ ⟨0, by omega⟩)) ∨
    (∃ (r : Fin (n - k)) (hpos : 0 < rCut w₀ A (r.1 + 1)),
      have hidx : rCut w₀ A (r.1 + 1) - 1 < w₀.1.length := by
        have hle := rCut_end hk w₀ A ▸ rCut_mono w₀ A (show r.1 + 1 ≤ n - k by omega)
        omega
      u = posVert w₀ A (rCut w₀ A (r.1 + 1) - 1) hidx ∧ v = .leaf (treeLeafAt hk τ r)) ∨
    (∃ (i : Fin k) (occ : Bool), u = .unary i occ ∧ v = .ret i) ∨
    (∃ i : Fin k, u = .ret i ∧ v = .leaf (τ i))

/-- Adjacency characterization for `reconstructedDAG`. -/
theorem reconstructedDAG_adj {n k : ℕ} (hk : k < n) (w₀ : CWord (n - 1) 0)
    (A : {A : Finset (Fin (n - 1)) // A.card = k}) (τ : KTuple n k)
    (u v : ReconstructedVert n k) :
    (reconstructedDAG hk w₀ A τ).Adj u v ↔
      (∃ (r : Fin (n - k)) (idx : ℕ) (_h1 : rCut w₀ A r.1 ≤ idx)
          (h2 : idx + 1 < rCut w₀ A (r.1 + 1)),
        have hidx1 : idx + 1 < w₀.1.length :=
          h2.trans_le (rCut_end hk w₀ A ▸ rCut_mono w₀ A (show r.1 + 1 ≤ n - k by omega))
        have hidx : idx < w₀.1.length := lt_trans (Nat.lt_add_one idx) hidx1
        u = posVert w₀ A idx hidx ∧ v = posVert w₀ A (idx + 1) hidx1) ∨
      (∃ h0 : 0 < rCut w₀ A 1,
        have hlen : 0 < w₀.1.length :=
          h0.trans_le (rCut_end hk w₀ A ▸ rCut_mono w₀ A (by omega))
        u = .root ∧ v = posVert w₀ A 0 hlen) ∨
      (rCut w₀ A 1 = 0 ∧ u = .root ∧ v = .leaf (treeLeafAt hk τ ⟨0, by omega⟩)) ∨
      (∃ (r : Fin (n - k)) (_hpos : 0 < rCut w₀ A (r.1 + 1)),
        have hidx : rCut w₀ A (r.1 + 1) - 1 < w₀.1.length := by
          have hle := rCut_end hk w₀ A ▸ rCut_mono w₀ A (show r.1 + 1 ≤ n - k by omega)
          omega
        u = posVert w₀ A (rCut w₀ A (r.1 + 1) - 1) hidx ∧ v = .leaf (treeLeafAt hk τ r)) ∨
      (∃ (i : Fin k) (occ : Bool), u = .unary i occ ∧ v = .ret i) ∨
      (∃ i : Fin k, u = .ret i ∧ v = .leaf (τ i)) := Iff.rfl

/-- The canonical leaf embedding `Finset.Icc 1 n ↪ ReconstructedVert n k`. -/
def reconstructedLeafEmb (n k : ℕ) : Finset.Icc 1 n ↪ ReconstructedVert n k where
  toFun := ReconstructedVert.leaf
  inj' _ _ h := ReconstructedVert.leaf.inj h

section ReconstructedProperties

variable {n k : ℕ} (hk : k < n) (w₀ : CWord (n - 1) 0)
  (A : {A : Finset (Fin (n - 1)) // A.card = k}) (τ : KTuple n k)

private theorem count_eq_two (c : Fin (n - 1)) : w₀.1.count c = 2 :=
  (isCWord_zero_iff.mp w₀.2).1 c

private theorem posVert_of_not_mem {idx : ℕ} (hidx : idx < w₀.1.length)
    (hc : w₀.1[idx]'hidx ∉ A.1) :
    posVert w₀ A idx hidx = .binary (binaryIndex A hc) := by
  unfold posVert; rw [dite_eq_right hc]

private theorem posVert_of_mem_first {idx : ℕ} (hidx : idx < w₀.1.length)
    (hc : w₀.1[idx]'hidx ∈ A.1) (hf : idx = firstOccIdx w₀.1 (w₀.1[idx]'hidx)) :
    posVert w₀ A idx hidx = .unary (unaryIndex A hc) false := by
  unfold posVert; rw [dite_eq_left hc, ite_eq_left hf]

private theorem posVert_of_mem_second {idx : ℕ} (hidx : idx < w₀.1.length)
    (hc : w₀.1[idx]'hidx ∈ A.1) (hf : idx ≠ firstOccIdx w₀.1 (w₀.1[idx]'hidx)) :
    posVert w₀ A idx hidx = .unary (unaryIndex A hc) true := by
  unfold posVert; rw [dite_eq_left hc, ite_eq_right hf]

private theorem vertRank_posVert_le_succ {idx : ℕ} (hidx : idx < w₀.1.length) :
    vertRank w₀ A (posVert w₀ A idx hidx) ≤ idx + 1 := by
  by_cases hc : w₀.1[idx]'hidx ∈ A.1
  · by_cases hf : idx = firstOccIdx w₀.1 (w₀.1[idx]'hidx)
    · rw [posVert_of_mem_first w₀ A hidx hc hf]
      simp [vertRank, unaryLetter_unaryIndex, ← hf]
    · rw [posVert_of_mem_second w₀ A hidx hc hf]
      have hor := eq_firstOccIdx_or_secondOccIdx_of_count_eq_two (count_eq_two w₀ _) hidx rfl
      have hs : idx = secondOccIdx w₀.1 (w₀.1[idx]'hidx) := hor.resolve_left hf
      simp [vertRank, unaryLetter_unaryIndex, ← hs]
  · rw [posVert_of_not_mem w₀ A hidx hc]
    have hor := eq_firstOccIdx_or_secondOccIdx_of_count_eq_two (count_eq_two w₀ _) hidx rfl
    rcases hor with hf | hs
    · simp only [vertRank, binaryLetter_binaryIndex]
      omega
    · have hlt : firstOccIdx w₀.1 (w₀.1[idx]'hidx) <
          secondOccIdx w₀.1 (w₀.1[idx]'hidx) := firstOccIdx_lt_secondOccIdx
      simp only [vertRank, binaryLetter_binaryIndex]
      omega

/-- Exact topological rank `idx + 1` for vertices strictly inside a slice
`(rCut w₀ A r.1, rCut w₀ A (r.1 + 1))`. -/
theorem vertRank_posVert_eq_succ_of_strict_slice {r : Fin (n - k)}
    {idx : ℕ} (h1 : rCut w₀ A r.1 < idx) (h2 : idx < rCut w₀ A (r.1 + 1))
    (hidx : idx < w₀.1.length) :
    vertRank w₀ A (posVert w₀ A idx hidx) = idx + 1 := by
  by_cases hc : w₀.1[idx]'hidx ∈ A.1
  · by_cases hf : idx = firstOccIdx w₀.1 (w₀.1[idx]'hidx)
    · rw [posVert_of_mem_first w₀ A hidx hc hf]
      simp [vertRank, unaryLetter_unaryIndex, ← hf]
    · rw [posVert_of_mem_second w₀ A hidx hc hf]
      have hor := eq_firstOccIdx_or_secondOccIdx_of_count_eq_two (count_eq_two w₀ _) hidx rfl
      have hs : idx = secondOccIdx w₀.1 (w₀.1[idx]'hidx) := hor.resolve_left hf
      simp [vertRank, unaryLetter_unaryIndex, ← hs]
  · rw [posVert_of_not_mem w₀ A hidx hc]
    have hor := eq_firstOccIdx_or_secondOccIdx_of_count_eq_two (count_eq_two w₀ _) hidx rfl
    rcases hor with hf | hs
    · simp only [vertRank, binaryLetter_binaryIndex]
      omega
    · exfalso
      let j := binaryIndex A hc
      have hj2 : j.1 < n - 1 - k := j.2
      have hr2 : r.1 < n - k := r.2
      have hj_sub : (⟨j.1 + 1 - 1, by omega⟩ : Fin (n - 1 - k)) = j := Fin.ext (by simp)
      have hcut_j : rCut w₀ A (j.1 + 1) = idx := by
        rw [rCut_of_pos w₀ A (by omega) (Nat.lt_iff_add_one_le.mp j.2), hj_sub]
        simp only [j, binaryLetter_binaryIndex, ← hs]
      by_cases hrj : j.1 + 1 ≤ r.1
      · have hle := rCut_mono w₀ A hrj; omega
      · have hle := rCut_mono w₀ A (show r.1 + 1 ≤ j.1 + 1 by omega); omega

private theorem vertRank_posVert_le_two_mul {idx : ℕ} (hidx : idx < w₀.1.length) :
    vertRank w₀ A (posVert w₀ A idx hidx) ≤ 2 * (n - 1) := by
  have hlen : w₀.1.length = 2 * (n - 1) := w₀.2.length_eq
  by_cases hc : w₀.1[idx]'hidx ∈ A.1
  · by_cases hf : idx = firstOccIdx w₀.1 (w₀.1[idx]'hidx)
    · rw [posVert_of_mem_first w₀ A hidx hc hf]
      simp only [vertRank, unaryLetter_unaryIndex]
      have hlt12 : firstOccIdx w₀.1 (w₀.1[idx]'hidx) <
          secondOccIdx w₀.1 (w₀.1[idx]'hidx) := firstOccIdx_lt_secondOccIdx
      have := secondOccIdx_lt_length (w := w₀.1) (x := w₀.1[idx]'hidx) (by rw [count_eq_two])
      omega
    · rw [posVert_of_mem_second w₀ A hidx hc hf]
      simp only [vertRank, unaryLetter_unaryIndex]
      have := secondOccIdx_lt_length (w := w₀.1) (x := w₀.1[idx]'hidx) (by rw [count_eq_two])
      omega
  · rw [posVert_of_not_mem w₀ A hidx hc]
    simp only [vertRank, binaryLetter_binaryIndex]
    have hlt12 : firstOccIdx w₀.1 (w₀.1[idx]'hidx) <
        secondOccIdx w₀.1 (w₀.1[idx]'hidx) := firstOccIdx_lt_secondOccIdx
    have := secondOccIdx_lt_length (w := w₀.1) (x := w₀.1[idx]'hidx) (by rw [count_eq_two])
    omega

private theorem vertRank_lt_of_adj {u v : ReconstructedVert n k}
    (hadj : (reconstructedDAG hk w₀ A τ).Adj u v) :
    vertRank w₀ A u < vertRank w₀ A v := by
  dsimp only [reconstructedDAG] at hadj
  rcases hadj with ⟨r, idx, h1, h2, rfl, rfl⟩ | ⟨h0, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ |
      ⟨r, hpos, rfl, rfl⟩ | ⟨i, occ, rfl, rfl⟩ | ⟨i, rfl, rfl⟩
  · have hidx2 : idx + 1 < w₀.1.length :=
      h2.trans_le (rCut_end hk w₀ A ▸ rCut_mono w₀ A r.2)
    have hle1 := vertRank_posVert_le_succ w₀ A (by omega : idx < w₀.1.length)
    have heq2 := vertRank_posVert_eq_succ_of_strict_slice w₀ A (by omega) h2 hidx2
    omega
  · have hidx0 : 0 < w₀.1.length :=
      h0.trans_le (rCut_end hk w₀ A ▸ rCut_mono w₀ A (by omega))
    have hpos_v : 0 < vertRank w₀ A (posVert w₀ A 0 hidx0) := by
      cases hpv : posVert w₀ A 0 hidx0 with
      | root => dsimp only [posVert] at hpv; split_ifs at hpv
      | unary _ occ => cases occ <;> simp [vertRank]
      | _ => simp [vertRank]
    exact hpos_v
  · simp [vertRank]
  · have hr2 : r.1 < n - k := r.2
    have hidx_last : rCut w₀ A (r.1 + 1) - 1 < w₀.1.length := by
      have hle := rCut_end hk w₀ A ▸ rCut_mono w₀ A (show r.1 + 1 ≤ n - k by omega)
      omega
    have hle := vertRank_posVert_le_two_mul w₀ A hidx_last
    change vertRank w₀ A (posVert w₀ A (rCut w₀ A (r.1 + 1) - 1) hidx_last) < 2 * (n - 1) + 2
    omega
  · cases occ
    · simp only [vertRank]
      have hlt12 : firstOccIdx w₀.1 (unaryLetter A i) <
          secondOccIdx w₀.1 (unaryLetter A i) := firstOccIdx_lt_secondOccIdx
      have := secondOccIdx_lt_length (w := w₀.1) (x := unaryLetter A i) (by rw [count_eq_two])
      rw [w₀.2.length_eq] at this; omega
    · simp only [vertRank]
      have := secondOccIdx_lt_length (w := w₀.1) (x := unaryLetter A i) (by rw [count_eq_two])
      rw [w₀.2.length_eq] at this; omega
  · simp [vertRank]

/-- The reconstructed digraph `reconstructedDAG hk w₀ A τ` is acyclic. -/
theorem isAcyclic_reconstructedDAG :
    (reconstructedDAG hk w₀ A τ).IsAcyclic := by
  intro v hcyc
  have hlt : ∀ {u w : ReconstructedVert n k},
      TransGen (reconstructedDAG hk w₀ A τ).Adj u w → vertRank w₀ A u < vertRank w₀ A w := by
    intro u w htr
    induction htr with
    | single h => exact vertRank_lt_of_adj hk w₀ A τ h
    | tail _ h ih => exact lt_trans ih (vertRank_lt_of_adj hk w₀ A τ h)
  exact lt_irrefl _ (hlt hcyc)

end ReconstructedProperties

/-- The canonical leaf embedding applies as `ReconstructedVert.leaf`. -/
@[simp] theorem reconstructedLeafEmb_apply (n k : ℕ) (x : Finset.Icc 1 n) :
    reconstructedLeafEmb n k x = .leaf x := rfl

end Papers.arxiv_2110_03842

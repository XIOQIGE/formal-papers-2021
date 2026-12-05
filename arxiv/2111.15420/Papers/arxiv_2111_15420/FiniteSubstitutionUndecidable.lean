module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vesa Halava, "Undecidability in Finite
   Transducers, Defense Systems and Finite Substitutions", arXiv:2111.15420,
   https://arxiv.org/abs/2111.15420. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Computability.RE
public import Papers.arxiv_2111_15420.DefenseSystem
public import Papers.arxiv_2111_15420.FiniteSubstitution
import Mathlib.Computability.Reduce
import Papers.arxiv_2111_15420.DefenseSystemUndecidable

/-!
# Undecidability of Pointwise Equivalence for `ε`-Free Finite Substitutions (`main.tex:807-1069`)

This module formalizes Theorem 4.1 (`main.tex:807-1069`) of Vesa Halava, *Undecidability in
Finite Transducers, Defense Systems and Finite Substitutions* (`arXiv:2111.15420`), originally
due to Lisovik (1997):

- Block-coordinate encoding `encodeBlocks : List ℕ → List Bool` (`m ↦ 0^m 1`) and the coding
  words `w`, `α_k`, `β_k`, `F(k, z, j)`, `F(k, z)` (`main.tex:820-832`).
- Halava–Lisovik's `ε`-free finite substitutions `subPhi V` and `subXi V` associated to a
  nondeterministic defense system `V` (`main.tex:834-846`), together with primitive recursiveness
  (`primrec_subPhi`, `primrec_subXi`).
- **Core reduction equivalence** (`subPhi_pointwiseEquivOn_subXi_iff`): `subPhi V` and `subXi V`
  are pointwise equivalent on `L = b{0, 1}^*c` (`∀ w ∈ L, φ(w) = ξ(w)`) if and only if `V` is
  reliable (`main.tex:854-1067`).
- **Case-1 concrete counterexample** (`counterexample_shiftFalseNDS_imageEquivOn`): on the
  unreliable 1-line defense system `shiftFalseNDS`, `subPhi shiftFalseNDS` and
  `subXi shiftFalseNDS` fail pointwise equivalence on `L = b{0, 1}^*c` yet satisfy literal
  set-image equality `φ(L) = ξ(L)` (`main.tex:787-790`), demonstrating directly why Halava's
  reduction and Theorem 4.1 require pointwise equivalence.
- **Theorem 4.1 (repaired to pointwise equivalence)**
  (`not_computablePred_epsFree_pointwiseEquivOn_langB01C`): the pointwise equivalence problem
  for `ε`-free finite substitutions on `L = b{0, 1}^*c` is undecidable.

## Main definitions

- `Papers.arxiv_2111_15420.subPhi`, `Papers.arxiv_2111_15420.subXi`: Halava–Lisovik's
  `ε`-free finite substitutions constructed from a rational NDS `V`.

## Main results

- `Papers.arxiv_2111_15420.subPhi_pointwiseEquivOn_subXi_iff`: pointwise equivalence of
  `subPhi V` and `subXi V` on `langB01C` iff `V.IsReliable`.
- `Papers.arxiv_2111_15420.counterexample_shiftFalseNDS_imageEquivOn`: concrete counterexample
  separating literal set-image equivalence `φ(L) = ξ(L)` from pointwise equivalence and NDS
  reliability.
- `Papers.arxiv_2111_15420.not_computablePred_epsFree_pointwiseEquivOn_langB01C`: Theorem 4.1
  (undecidability of pointwise equivalence for `ε`-free finite substitutions on `b{0, 1}^*c`).
-/

public section

namespace Papers.arxiv_2111_15420

/-! ### Block encoding `m ↦ 0^m 1` and Halava's coding words (`main.tex:820-832`) -/

/-- Binary block `0^m 1` encoding a natural number `m`. -/
def blockBit (m : ℕ) : List Bool :=
  List.replicate m false ++ [true]

/-- Encode a list of block lengths `[m₁, ..., m_r]` as `0^{m₁}1 ... 0^{m_r}1`. -/
def encodeBlocks (l : List ℕ) : List Bool :=
  (l.map blockBit).flatten

private theorem blockBit_ne_nil (m : ℕ) : blockBit m ≠ [] := by
  simp [blockBit]

private theorem blockBit_append_inj {m₁ m₂ : ℕ} {r₁ r₂ : List Bool}
    (h : blockBit m₁ ++ r₁ = blockBit m₂ ++ r₂) : m₁ = m₂ ∧ r₁ = r₂ := by
  induction m₁ generalizing m₂ with
  | zero =>
    cases m₂ with
    | zero => simpa [blockBit] using h
    | succ m₂ => simp [blockBit, List.replicate_succ] at h
  | succ m₁ ih =>
    cases m₂ with
    | zero => simp [blockBit, List.replicate_succ] at h
    | succ m₂ =>
      simp only [blockBit, List.replicate_succ, List.cons_append, List.cons.injEq,
        true_and] at h
      obtain ⟨rfl, rfl⟩ := ih h
      exact ⟨rfl, rfl⟩

/-- `encodeBlocks` maps `[]` to `[]`. -/
@[simp]
theorem encodeBlocks_nil : encodeBlocks [] = [] := by rfl

/-- `encodeBlocks` on `m :: l`. -/
@[simp]
theorem encodeBlocks_cons (m : ℕ) (l : List ℕ) :
    encodeBlocks (m :: l) = blockBit m ++ encodeBlocks l := by rfl

/-- `encodeBlocks` distributes over list concatenation. -/
theorem encodeBlocks_append (l₁ l₂ : List ℕ) :
    encodeBlocks (l₁ ++ l₂) = encodeBlocks l₁ ++ encodeBlocks l₂ := by
  simp [encodeBlocks]

/-- `encodeBlocks` distributes over `List.flatten`. -/
theorem encodeBlocks_flatten (ls : List (List ℕ)) :
    encodeBlocks ls.flatten = (ls.map encodeBlocks).flatten := by
  induction ls with
  | nil => rfl
  | cons l ls ih => simp [encodeBlocks_append, ih]

/-- `encodeBlocks l = []` iff `l = []`. -/
theorem encodeBlocks_eq_nil_iff (l : List ℕ) : encodeBlocks l = [] ↔ l = [] := by
  cases l with
  | nil => simp
  | cons m l => simp [blockBit]

/-- `encodeBlocks` is injective. -/
theorem encodeBlocks_injective : Function.Injective encodeBlocks := by
  intro l₁
  induction l₁ with
  | nil =>
    intro l₂ h
    exact ((encodeBlocks_eq_nil_iff l₂).mp h.symm).symm
  | cons m₁ l₁ ih =>
    intro l₂ h
    cases l₂ with
    | nil => exact absurd ((encodeBlocks_eq_nil_iff _).mp h) (List.cons_ne_nil _ _)
    | cons m₂ l₂ =>
      simp only [encodeBlocks_cons] at h
      obtain ⟨rfl, hr⟩ := blockBit_append_inj h
      exact congrArg (m₁ :: ·) (ih hr)

/-- Block word `W = [1, 2, ..., s + 1]` representing `w = 01 001 ... 0^{s+1}1` (`main.tex:824`). -/
def blockW (s : ℕ) : List ℕ :=
  (List.range (s + 1)).map (· + 1)

/-- Block prefix `α_{k+1} = [1, ..., k + 1]` for `0 ≤ k < s` (`main.tex:825`). -/
def blockAlpha (k : ℕ) : List ℕ :=
  (List.range (k + 1)).map (· + 1)

/-- Block suffix `β_{k+1} = [k + 2, ..., s + 1]` for `0 ≤ k < s` (`main.tex:825`). -/
def blockBeta (s k : ℕ) : List ℕ :=
  (List.range (s - k)).map (· + (k + 2))

/-- Power `W^r` in block coordinates (`main.tex:824`). -/
def blockWPow (s r : ℕ) : List ℕ :=
  (List.replicate r (blockW s)).flatten

/-- Shift exponent `z + 1 ∈ {0, 1, 2}` (`main.tex:826`). -/
def shiftExp : Shift → ℕ
  | Shift.left => 0
  | Shift.stay => 1
  | Shift.right => 2

/-- `(shiftExp z : ℤ) = z.toInt + 1`. -/
theorem shiftExp_cast (z : Shift) : (shiftExp z : ℤ) = z.toInt + 1 := by
  cases z <;> simp [shiftExp]

/-- Block word `F(k, z, j) = β_k W^{z+1} α_j` (`main.tex:826`). -/
def blockF (s k : ℕ) (z : Shift) (j : ℕ) : List ℕ :=
  blockBeta s k ++ blockWPow s (shiftExp z) ++ blockAlpha j

/-- Block word `F(k, z) = β_k W^{z+2}` (`main.tex:827`). -/
def blockFC (s k : ℕ) (z : Shift) : List ℕ :=
  blockBeta s k ++ blockWPow s (shiftExp z + 1)

private theorem blockAlpha_append_blockBeta {s k : ℕ} (hk : k < s) :
    blockAlpha k ++ blockBeta s k = blockW s := by
  simp only [blockAlpha, blockBeta, blockW]
  have hs : s + 1 = (k + 1) + (s - k) := by omega
  conv_rhs => rw [hs, List.range_add, List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro x _
  simp only [Function.comp_def]
  omega

private theorem blockWPow_zero (s : ℕ) : blockWPow s 0 = [] := by rfl

private theorem blockWPow_one (s : ℕ) : blockWPow s 1 = blockW s := by
  simp [blockWPow]

private theorem blockWPow_succ (s r : ℕ) :
    blockWPow s (r + 1) = blockW s ++ blockWPow s r := by
  simp [blockWPow, List.replicate_succ]

private theorem blockWPow_add (s r₁ r₂ : ℕ) :
    blockWPow s (r₁ + r₂) = blockWPow s r₁ ++ blockWPow s r₂ := by
  induction r₁ with
  | zero => simp [blockWPow]
  | succ r₁ ih =>
    rw [Nat.succ_add, blockWPow_succ, blockWPow_succ, ih, List.append_assoc]

private theorem length_blockW (s : ℕ) : (blockW s).length = s + 1 := by
  simp [blockW]

private theorem length_blockWPow (s r : ℕ) : (blockWPow s r).length = r * (s + 1) := by
  induction r with
  | zero => simp [blockWPow]
  | succ r ih =>
    rw [blockWPow_succ, List.length_append, length_blockW, ih, Nat.succ_mul]
    omega

private theorem blockF_append_blockBeta {s k j : ℕ} (z : Shift) (hj : j < s) :
    blockF s k z j ++ blockBeta s j = blockFC s k z := by
  simp only [blockF, blockFC, List.append_assoc]
  rw [blockAlpha_append_blockBeta hj, blockWPow_add, blockWPow_one]

private theorem blockW_ne_nil (s : ℕ) : blockW s ≠ [] := by
  intro h; have := congrArg List.length h; simp [blockW] at this

private theorem blockAlpha_ne_nil (k : ℕ) : blockAlpha k ≠ [] := by
  intro h; have := congrArg List.length h; simp [blockAlpha] at this

private theorem blockBeta_ne_nil {s k : ℕ} (hk : k < s) : blockBeta s k ≠ [] := by
  intro h; have := congrArg List.length h; simp [blockBeta] at this; omega

/-! ### Halava–Lisovik `ε`-free finite substitutions `subPhi` and `subXi` (`main.tex:834-846`) -/

/-- Block-level image of `b` under `ξ`: `S ∪ MN` (`main.tex:836`). -/
def subXiBlocksB (s : ℕ) : List (List ℕ) :=
  blockAlpha 0 :: (List.range s).map fun k => blockW s ++ blockBeta s k

/-- Block-level image of `b` under `φ`: `M ∪ S ∪ MN` (`main.tex:837`). -/
def subPhiBlocksB (s : ℕ) : List (List ℕ) :=
  blockW s :: subXiBlocksB s

/-- Block-level image of `c` under `φ` and `ξ`: `M ∪ NM` (`main.tex:838`). -/
def subBlocksC (s : ℕ) : List (List ℕ) :=
  blockW s :: (List.range s).map fun k => blockBeta s k ++ blockW s

/-- Block-level image of bit `a ∈ {0, 1}` under `φ` and `ξ`:
`B ∪ T_a ∪ N T_a ∪ C_a N ∪ N C_a N` (`main.tex:839-845`). -/
def subBlocksA (V : DefenseSystem) (a : Bool) : List (List ℕ) :=
  let s := V.numLines
  let da := V.supportTriples a
  let ks := List.range s
  [blockWPow s 2] ++
  (da.map fun t => blockF s t.1 t.2.1 t.2.2) ++
  (ks.flatMap fun l => da.map fun t => blockBeta s l ++ blockF s t.1 t.2.1 t.2.2) ++
  (da.flatMap fun t => ks.map fun l => blockFC s t.1 t.2.1 ++ blockBeta s l) ++
  (ks.flatMap fun l₁ => da.flatMap fun t =>
    ks.map fun l₂ => blockBeta s l₁ ++ blockFC s t.1 t.2.1 ++ blockBeta s l₂)

/-- Raw finite substitution `ξ` associated to NDS `V` (`main.tex:836-845`). -/
def subXiRaw (V : DefenseSystem) : FinSubstitution where
  imgB := (subXiBlocksB V.numLines).map encodeBlocks
  imgZero := (subBlocksA V false).map encodeBlocks
  imgOne := (subBlocksA V true).map encodeBlocks
  imgC := (subBlocksC V.numLines).map encodeBlocks

/-- Raw finite substitution `φ` associated to NDS `V` (`main.tex:836-845`). -/
def subPhiRaw (V : DefenseSystem) : FinSubstitution where
  imgB := (subPhiBlocksB V.numLines).map encodeBlocks
  imgZero := (subBlocksA V false).map encodeBlocks
  imgOne := (subBlocksA V true).map encodeBlocks
  imgC := (subBlocksC V.numLines).map encodeBlocks

private theorem nil_not_mem_subXiBlocksB (s : ℕ) : [] ∉ subXiBlocksB s := by
  simp only [subXiBlocksB, List.mem_cons, List.mem_map, List.mem_range, not_or]
  refine ⟨(blockAlpha_ne_nil 0).symm, ?_⟩
  rintro ⟨k, -, h⟩
  exact blockW_ne_nil s (List.append_eq_nil_iff.mp h).1

private theorem nil_not_mem_subPhiBlocksB (s : ℕ) : [] ∉ subPhiBlocksB s := by
  simp only [subPhiBlocksB, List.mem_cons, not_or]
  exact ⟨(blockW_ne_nil s).symm, nil_not_mem_subXiBlocksB s⟩

private theorem nil_not_mem_subBlocksC (s : ℕ) : [] ∉ subBlocksC s := by
  simp only [subBlocksC, List.mem_cons, List.mem_map, List.mem_range, not_or]
  refine ⟨(blockW_ne_nil s).symm, ?_⟩
  rintro ⟨k, -, h⟩
  exact blockW_ne_nil s (List.append_eq_nil_iff.mp h).2

private theorem nil_not_mem_subBlocksA (V : DefenseSystem) (a : Bool) :
    [] ∉ subBlocksA V a := by
  intro h
  simp only [subBlocksA, List.mem_append, List.mem_singleton, List.mem_map, List.mem_flatMap,
    List.mem_range] at h
  rcases h with (((h | ⟨t, -, h⟩) | ⟨l, hl, t, -, h⟩) | ⟨t, -, l, hl, h⟩) |
      ⟨l₁, hl₁, t, -, l₂, -, h⟩
  · have := congrArg List.length h
    rw [length_blockWPow] at this
    simp at this
  · exact blockAlpha_ne_nil t.2.2 (List.append_eq_nil_iff.mp h).2
  · exact blockBeta_ne_nil hl (List.append_eq_nil_iff.mp h).1
  · exact blockBeta_ne_nil hl (List.append_eq_nil_iff.mp h).2
  · exact blockBeta_ne_nil hl₁ (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp h).1).1

private theorem nil_not_mem_map_encodeBlocks {ls : List (List ℕ)} (h : [] ∉ ls) :
    [] ∉ ls.map encodeBlocks := by
  intro hmem
  rcases List.mem_map.mp hmem with ⟨l, hl, heq⟩
  rw [encodeBlocks_eq_nil_iff] at heq
  subst heq
  exact h hl

private theorem subXiRaw_isEpsFree (V : DefenseSystem) : (subXiRaw V).IsEpsFree := by
  rw [FinSubstitution.isEpsFree_iff_lists]
  exact ⟨nil_not_mem_map_encodeBlocks (nil_not_mem_subXiBlocksB V.numLines),
    nil_not_mem_map_encodeBlocks (nil_not_mem_subBlocksA V false),
    nil_not_mem_map_encodeBlocks (nil_not_mem_subBlocksA V true),
    nil_not_mem_map_encodeBlocks (nil_not_mem_subBlocksC V.numLines)⟩

private theorem subPhiRaw_isEpsFree (V : DefenseSystem) : (subPhiRaw V).IsEpsFree := by
  rw [FinSubstitution.isEpsFree_iff_lists]
  exact ⟨nil_not_mem_map_encodeBlocks (nil_not_mem_subPhiBlocksB V.numLines),
    nil_not_mem_map_encodeBlocks (nil_not_mem_subBlocksA V false),
    nil_not_mem_map_encodeBlocks (nil_not_mem_subBlocksA V true),
    nil_not_mem_map_encodeBlocks (nil_not_mem_subBlocksC V.numLines)⟩

/-- Halava–Lisovik's `ε`-free finite substitution `ξ` for NDS `V` (`main.tex:834-846`). -/
def subXi (V : DefenseSystem) : EpsFreeFinSubstitution :=
  ⟨subXiRaw V, subXiRaw_isEpsFree V⟩

/-- Halava–Lisovik's `ε`-free finite substitution `φ` for NDS `V` (`main.tex:834-846`). -/
def subPhi (V : DefenseSystem) : EpsFreeFinSubstitution :=
  ⟨subPhiRaw V, subPhiRaw_isEpsFree V⟩

/-! ### Block-level characterization of `(subXi V).lift` and `(subPhi V).lift` -/

private theorem mem_subRaw_lift_wrapB01C_iff (V : DefenseSystem) (lB : List (List ℕ))
    (bs : List Bool) (u : List Bool) :
    u ∈ ({ imgB := lB.map encodeBlocks
           imgZero := (subBlocksA V false).map encodeBlocks
           imgOne := (subBlocksA V true).map encodeBlocks
           imgC := (subBlocksC V.numLines).map encodeBlocks } : FinSubstitution).toSubstitution.lift
        (wrapB01C bs) ↔
      ∃ l₀ ∈ lB,
      ∃ ls : List (List ℕ), List.Forall₂ (fun a l => l ∈ subBlocksA V a) bs ls ∧
      ∃ lc ∈ subBlocksC V.numLines,
        u = encodeBlocks (l₀ ++ ls.flatten ++ lc) := by
  rw [wrapB01C_eq, Substitution.lift_cons, Substitution.lift_append, Substitution.lift_singleton]
  simp only [Language.mem_mul, FinSubstitution.mem_toSubstitution_letter,
    FinSubstitution.letter_b, FinSubstitution.letter_c, List.mem_map]
  constructor
  · rintro ⟨ub, ⟨l₀, hl₀, rfl⟩, rest, ⟨umid, hmid, uc, ⟨lc, hlc, rfl⟩, rfl⟩, rfl⟩
    rw [Substitution.mem_lift_iff] at hmid
    rcases hmid with ⟨us, hfa, rfl⟩
    have hex : ∃ ls : List (List ℕ), List.Forall₂ (fun a l => l ∈ subBlocksA V a) bs ls ∧
        us = ls.map encodeBlocks := by
      clear hl₀ hlc
      induction bs generalizing us with
      | nil => cases hfa; exact ⟨[], List.Forall₂.nil, rfl⟩
      | cons a bs ih =>
        cases hfa with
        | @cons _ b _ _ ha hrest =>
          rcases ih _ hrest with ⟨ls, hls, rfl⟩
          have ha' : ∃ l ∈ subBlocksA V a, encodeBlocks l = b := by
            cases a <;> rw [FinSubstitution.mem_toSubstitution_letter] at ha <;>
              simpa [bitToSubAlpha_false, bitToSubAlpha_true] using ha
          rcases ha' with ⟨l, hl, rfl⟩
          exact ⟨l :: ls, List.Forall₂.cons hl hls, rfl⟩
    rcases hex with ⟨ls, hls, rfl⟩
    refine ⟨l₀, hl₀, ls, hls, lc, hlc, ?_⟩
    rw [encodeBlocks_append, encodeBlocks_append, encodeBlocks_flatten, List.append_assoc]
  · rintro ⟨l₀, hl₀, ls, hls, lc, hlc, rfl⟩
    refine ⟨encodeBlocks l₀, ⟨l₀, hl₀, rfl⟩, encodeBlocks ls.flatten ++ encodeBlocks lc,
      ⟨encodeBlocks ls.flatten, ?_, encodeBlocks lc, ⟨lc, hlc, rfl⟩, rfl⟩, ?_⟩
    · rw [Substitution.mem_lift_iff]
      refine ⟨ls.map encodeBlocks, ?_, encodeBlocks_flatten ls⟩
      clear hl₀ hlc
      induction hls with
      | nil => exact List.Forall₂.nil
      | @cons a l bs' ls' hl _ ih =>
        refine List.Forall₂.cons ?_ ih
        cases a <;>
          simp only [bitToSubAlpha_false, bitToSubAlpha_true,
            FinSubstitution.mem_toSubstitution_letter, FinSubstitution.letter_zero,
            FinSubstitution.letter_one, List.mem_map] <;>
          exact ⟨l, hl, rfl⟩
    · rw [encodeBlocks_append, encodeBlocks_append, List.append_assoc]

private theorem mem_subXi_lift_wrapB01C_iff (V : DefenseSystem) (bs : List Bool) (u : List Bool) :
    u ∈ (subXi V).toSubstitution.lift (wrapB01C bs) ↔
      ∃ l₀ ∈ subXiBlocksB V.numLines,
      ∃ ls : List (List ℕ), List.Forall₂ (fun a l => l ∈ subBlocksA V a) bs ls ∧
      ∃ lc ∈ subBlocksC V.numLines,
        u = encodeBlocks (l₀ ++ ls.flatten ++ lc) := by
  rw [EpsFreeFinSubstitution.toSubstitution_eq]
  exact mem_subRaw_lift_wrapB01C_iff V (subXiBlocksB V.numLines) bs u

private theorem mem_subPhi_lift_wrapB01C_iff (V : DefenseSystem) (bs : List Bool) (u : List Bool) :
    u ∈ (subPhi V).toSubstitution.lift (wrapB01C bs) ↔
      ∃ l₀ ∈ subPhiBlocksB V.numLines,
      ∃ ls : List (List ℕ), List.Forall₂ (fun a l => l ∈ subBlocksA V a) bs ls ∧
      ∃ lc ∈ subBlocksC V.numLines,
        u = encodeBlocks (l₀ ++ ls.flatten ++ lc) := by
  rw [EpsFreeFinSubstitution.toSubstitution_eq]
  exact mem_subRaw_lift_wrapB01C_iff V (subPhiBlocksB V.numLines) bs u

private theorem forall₂_append' {α β : Type*} {R : α → β → Prop}
    {a₁ a₂ : List α} {b₁ b₂ : List β}
    (h₁ : List.Forall₂ R a₁ b₁) (h₂ : List.Forall₂ R a₂ b₂) :
    List.Forall₂ R (a₁ ++ a₂) (b₁ ++ b₂) := by
  induction h₁ with
  | nil => exact h₂
  | cons hr _ ih => exact List.Forall₂.cons hr ih

/-! ### Direction 1: reliability implies pointwise equivalence (`main.tex:854-998`) -/

private theorem mem_subBlocksA_B (V : DefenseSystem) (a : Bool) :
    blockWPow V.numLines 2 ∈ subBlocksA V a := by
  simp [subBlocksA]

private theorem mem_subBlocksA_T {V : DefenseSystem} {a : Bool} {k j : ℕ} {z : Shift}
    (ht : (k, z, j) ∈ V.supportTriples a) :
    blockF V.numLines k z j ∈ subBlocksA V a := by
  simp only [subBlocksA, List.mem_append, List.mem_map]
  exact Or.inl (Or.inl (Or.inl (Or.inr ⟨(k, z, j), ht, rfl⟩)))

private theorem mem_subBlocksA_NT {V : DefenseSystem} {a : Bool} {l k j : ℕ} {z : Shift}
    (hl : l < V.numLines) (ht : (k, z, j) ∈ V.supportTriples a) :
    blockBeta V.numLines l ++ blockF V.numLines k z j ∈ subBlocksA V a := by
  simp only [subBlocksA, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
  exact Or.inl (Or.inl (Or.inr ⟨l, hl, (k, z, j), ht, rfl⟩))

private theorem mem_subBlocksA_CN {V : DefenseSystem} {a : Bool} {k j l : ℕ} {z : Shift}
    (ht : (k, z, j) ∈ V.supportTriples a) (hl : l < V.numLines) :
    blockFC V.numLines k z ++ blockBeta V.numLines l ∈ subBlocksA V a := by
  simp only [subBlocksA, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
  exact Or.inl (Or.inr ⟨(k, z, j), ht, l, hl, rfl⟩)

private theorem mem_subBlocksA_NCN {V : DefenseSystem} {a : Bool} {l₁ k j l₂ : ℕ} {z : Shift}
    (hl₁ : l₁ < V.numLines) (ht : (k, z, j) ∈ V.supportTriples a) (hl₂ : l₂ < V.numLines) :
    blockBeta V.numLines l₁ ++ blockFC V.numLines k z ++ blockBeta V.numLines l₂ ∈
      subBlocksA V a := by
  simp only [subBlocksA, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
  exact Or.inr ⟨l₁, hl₁, (k, z, j), ht, l₂, hl₂, rfl⟩

private theorem path_node_diff_ge {V : RealDefenseSystem} {i₁ i₂ : ℤ} {k₁ k₂ : Fin V.numLines}
    {xs : List Bool} (h : V.Path i₁ k₁ xs i₂ k₂) :
    -(xs.length : ℤ) ≤ i₂ - i₁ := by
  induction h with
  | nil _ _ => simp
  | @cons i₁' _ _ _ _ _ z _ _ _ ih =>
    have hz : -1 ≤ z.toInt := by cases z <;> simp
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    omega

/-- Any path `Path i₁ k₁ xs i₂ k₂` in `V.toReal` yields a sequence of `T_a`-blocks telescoping
from `α_{k₁}` to `W^{2|xs| + (i₂ - i₁)} α_{k₂}` (`main.tex:926-941`). -/
private theorem blockT_of_path {V : DefenseSystem} {i₁ i₂ : ℤ}
    {k₁ k₂ : Fin V.toReal.numLines} {xs : List Bool} (h : V.toReal.Path i₁ k₁ xs i₂ k₂) :
    ∃ ls : List (List ℕ),
      List.Forall₂ (fun a l => l ∈ subBlocksA V a) xs ls ∧
      blockAlpha k₁.val ++ ls.flatten =
        blockWPow V.numLines ((2 * (xs.length : ℤ) + (i₂ - i₁)).toNat) ++ blockAlpha k₂.val := by
  induction h with
  | nil i k =>
    exact ⟨[], List.Forall₂.nil, by simp [blockWPow_zero]⟩
  | @cons i₁' i₂' k₁' kmid k₂' a z xs' hp hrest ih =>
    rcases ih with ⟨ls', hfa', hflat'⟩
    have ht : (k₁'.val, z, kmid.val) ∈ V.supportTriples a :=
      (V.mem_supportTriples_iff a k₁' kmid z).mpr hp
    have hk1lt : k₁'.val < V.numLines := V.toReal_numLines ▸ k₁'.isLt
    refine ⟨blockF V.numLines k₁'.val z kmid.val :: ls',
      List.Forall₂.cons (mem_subBlocksA_T ht) hfa', ?_⟩
    have hge := path_node_diff_ge hrest
    have hz := shiftExp_cast z
    have hexp : 1 + shiftExp z + (2 * (xs'.length : ℤ) + (i₂' - (i₁' + z.toInt))).toNat =
        (2 * ((a :: xs').length : ℤ) + (i₂' - i₁')).toNat := by
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
      omega
    calc
      blockAlpha k₁'.val ++ (blockF V.numLines k₁'.val z kmid.val :: ls').flatten
          = (blockAlpha k₁'.val ++ blockBeta V.numLines k₁'.val) ++
              blockWPow V.numLines (shiftExp z) ++ (blockAlpha kmid.val ++ ls'.flatten) := by
            simp only [List.flatten_cons, blockF, List.append_assoc]
      _ = blockWPow V.numLines 1 ++ blockWPow V.numLines (shiftExp z) ++
            (blockWPow V.numLines (2 * (xs'.length : ℤ) + (i₂' - (i₁' + z.toInt))).toNat ++
              blockAlpha k₂'.val) := by
            rw [blockAlpha_append_blockBeta hk1lt, ← blockWPow_one, hflat']
      _ = blockWPow V.numLines
            (1 + shiftExp z + (2 * (xs'.length : ℤ) + (i₂' - (i₁' + z.toInt))).toNat) ++
            blockAlpha k₂'.val := by
            rw [← List.append_assoc, ← blockWPow_add, ← blockWPow_add]
      _ = blockWPow V.numLines (2 * ((a :: xs').length : ℤ) + (i₂' - i₁')).toNat ++
            blockAlpha k₂'.val := by
            rw [hexp]

private theorem path_nil_inv {V : RealDefenseSystem} {i₁ i₂ : ℤ} {k₁ k₂ : Fin V.numLines}
    (h : V.Path i₁ k₁ [] i₂ k₂) : i₁ = i₂ ∧ k₁ = k₂ := by
  cases h; exact ⟨rfl, rfl⟩

/-- Two-mode path factoring for a nonempty 0-shift path `Path 0 0 xs 0 j`:
(1) `T`-sequence telescoping to `W^{2|xs|} α_j`, and
(2) for any `l < s`, modifying the final block to `C_a N` telescopes to `W^{2|xs|+1} β_l`
(`main.tex:926-996`). -/
private theorem block_factor_of_nonempty_zero_path {V : DefenseSystem}
    {xs : List Bool} (hxs : xs ≠ []) {j : Fin V.toReal.numLines}
    (hpath : V.toReal.Path 0 ⟨0, V.toReal.numLines_pos⟩ xs 0 j) :
    (∃ ls : List (List ℕ),
      List.Forall₂ (fun a l => l ∈ subBlocksA V a) xs ls ∧
      blockAlpha 0 ++ ls.flatten ++ blockBeta V.numLines j.val =
        blockWPow V.numLines (2 * xs.length + 1)) ∧
    (∀ l < V.numLines, ∃ ls : List (List ℕ),
      List.Forall₂ (fun a l => l ∈ subBlocksA V a) xs ls ∧
      blockAlpha 0 ++ ls.flatten =
        blockWPow V.numLines (2 * xs.length + 1) ++ blockBeta V.numLines l) := by
  have hjlt : j.val < V.numLines := V.toReal_numLines ▸ j.isLt
  constructor
  · rcases blockT_of_path hpath with ⟨ls, hfa, hflat⟩
    refine ⟨ls, hfa, ?_⟩
    have hexp : (2 * (xs.length : ℤ) + (0 - 0)).toNat = 2 * xs.length := by omega
    rw [hexp] at hflat
    rw [hflat, List.append_assoc, blockAlpha_append_blockBeta hjlt, ← blockWPow_one,
      ← blockWPow_add]
  · intro l hl
    have hcat : xs.dropLast ++ [xs.getLast hxs] = xs := List.dropLast_append_getLast hxs
    generalize xs.dropLast = pre at hcat
    generalize xs.getLast hxs = alast at hcat
    subst hcat
    rcases hpath.split with ⟨imid, kmid, hpre, hlast⟩
    cases hlast with
    | @cons _ _ _ knext _ _ z _ hp hnil =>
      obtain ⟨hz0, hkj⟩ := path_nil_inv hnil
      rw [hkj] at hp
      have ht : (kmid.val, z, j.val) ∈ V.supportTriples alast :=
        (V.mem_supportTriples_iff alast kmid j z).mpr hp
      have hkmid_lt : kmid.val < V.numLines := V.toReal_numLines ▸ kmid.isLt
      rcases blockT_of_path hpre with ⟨ls', hfa', hflat'⟩
      refine ⟨ls' ++ [blockFC V.numLines kmid.val z ++ blockBeta V.numLines l],
        forall₂_append' hfa' (List.Forall₂.cons (mem_subBlocksA_CN ht hl) List.Forall₂.nil), ?_⟩
      have hge := path_node_diff_ge hpre
      have hzc := shiftExp_cast z
      have hexp : (2 * (pre.length : ℤ) + (imid - 0)).toNat + 1 + (shiftExp z + 1) =
          2 * (pre ++ [alast]).length + 1 := by
        simp only [List.length_append, List.length_singleton]
        omega
      calc
        blockAlpha 0 ++ (ls' ++ [blockFC V.numLines kmid.val z ++ blockBeta V.numLines l]).flatten
            = (blockAlpha 0 ++ ls'.flatten) ++
                (blockBeta V.numLines kmid.val ++ blockWPow V.numLines (shiftExp z + 1) ++
                  blockBeta V.numLines l) := by
              simp only [List.flatten_append, List.flatten_singleton, blockFC, List.append_assoc]
        _ = blockWPow V.numLines (2 * (pre.length : ℤ) + (imid - 0)).toNat ++
              (blockAlpha kmid.val ++ blockBeta V.numLines kmid.val) ++
              blockWPow V.numLines (shiftExp z + 1) ++ blockBeta V.numLines l := by
              rw [hflat']; simp only [List.append_assoc]
        _ = blockWPow V.numLines
              ((2 * (pre.length : ℤ) + (imid - 0)).toNat + 1 + (shiftExp z + 1)) ++
              blockBeta V.numLines l := by
              rw [blockAlpha_append_blockBeta hkmid_lt, ← blockWPow_one,
                ← blockWPow_add, ← blockWPow_add]
        _ = blockWPow V.numLines (2 * (pre ++ [alast]).length + 1) ++ blockBeta V.numLines l := by
              rw [hexp]

/-- Case-split on the non-`B` tail after a `W^{2t+1}` prefix (`main.tex:869-903, 944-996`).
Handles both `t = 0` (`u₀ = W`, zero-length prefix) and `t ≥ 1` (0-shift path of length `t`). -/
private theorem block_subPhi_w_mem_subXi {V : DefenseSystem}
    {bs : List Bool} {ls : List (List ℕ)} {lc : List ℕ}
    (hfa : List.Forall₂ (fun a l => l ∈ subBlocksA V a) bs ls)
    (hlc : lc ∈ subBlocksC V.numLines)
    (hpath_pre : ∀ (pre : List Bool), pre.length ≤ bs.length →
      pre = bs.take pre.length →
      (∀ x ∈ ls.take pre.length, x = blockWPow V.numLines 2) →
      ∃ j : Fin V.toReal.numLines, V.toReal.Path 0 ⟨0, V.toReal.numLines_pos⟩ pre 0 j) :
    ∃ l₀' ∈ subXiBlocksB V.numLines,
    ∃ ls' : List (List ℕ), List.Forall₂ (fun a l => l ∈ subBlocksA V a) bs ls' ∧
    ∃ lc' ∈ subBlocksC V.numLines,
      l₀' ++ ls'.flatten ++ lc' = blockW V.numLines ++ ls.flatten ++ lc := by
  set s := V.numLines
  have hspos : 0 < s := V.numLines_pos
  -- Find maximal prefix of `ls` whose elements all equal `blockWPow s 2`.
  have hsplit : ∃ (bs₁ bs₂ : List Bool) (ls₁ ls₂ : List (List ℕ)),
      bs = bs₁ ++ bs₂ ∧ ls = ls₁ ++ ls₂ ∧
      List.Forall₂ (fun a l => l ∈ subBlocksA V a) bs₁ ls₁ ∧
      List.Forall₂ (fun a l => l ∈ subBlocksA V a) bs₂ ls₂ ∧
      (∀ x ∈ ls₁, x = blockWPow s 2) ∧
      (∀ a bs₂' x ls₂', bs₂ = a :: bs₂' → ls₂ = x :: ls₂' → x ≠ blockWPow s 2) := by
    clear hpath_pre
    induction hfa with
    | nil =>
      exact ⟨[], [], [], [], rfl, rfl, List.Forall₂.nil, List.Forall₂.nil,
        (fun _ h => nomatch h), (fun _ _ _ _ h _ => nomatch h)⟩
    | @cons a x bs' ls' hx hrest ih =>
      by_cases hB : x = blockWPow s 2
      · rcases ih with ⟨bs₁, bs₂, ls₁, ls₂, rfl, rfl, h1, h2, hall, hhead⟩
        refine ⟨a :: bs₁, bs₂, x :: ls₁, ls₂, rfl, rfl, List.Forall₂.cons hx h1, h2, ?_, hhead⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact hB
        · exact hall y hy'
      · exact ⟨[], a :: bs', [], x :: ls', rfl, rfl, List.Forall₂.nil,
          List.Forall₂.cons hx hrest, (fun _ h => nomatch h),
          (fun _ _ _ _ h1 h2 => by cases h1; cases h2; exact hB)⟩
  rcases hsplit with ⟨bs₁, bs₂, ls₁, ls₂, rfl, rfl, hfa₁, hfa₂, hallB, hhead⟩
  have hlen₁ : ls₁.length = bs₁.length := hfa₁.length_eq.symm
  have hflat₁ : blockW s ++ ls₁.flatten = blockWPow s (2 * bs₁.length + 1) := by
    have hfl : ls₁.flatten = blockWPow s (2 * ls₁.length) := by
      clear hfa hfa₁ hfa₂ hhead hpath_pre hlen₁
      induction ls₁ with
      | nil => simp [blockWPow_zero]
      | cons x xs ih =>
        have hx := hallB x List.mem_cons_self
        have hxs := ih fun y hy => hallB y (List.mem_cons_of_mem _ hy)
        rw [List.flatten_cons, hx, hxs, ← blockWPow_add, List.length_cons]
        congr 1; omega
    rw [hfl, hlen₁, ← blockWPow_one, ← blockWPow_add]
    congr 1; omega
  -- Helper: either `bs₁ = []` (Cases (i)–(ii)) or `bs₁ ≠ []` (Case (iii)).
  cases bs₁ with
  | nil =>
    cases hfa₁
    -- `ls₁ = []`, so we just transform `blockW s` against `ls₂` or `lc` (`main.tex:869-903`).
    cases hfa₂ with
    | nil =>
      -- Case (i): `bs = []` (`main.tex:869-874`).
      simp only [subBlocksC, List.mem_cons, List.mem_map, List.mem_range] at hlc
      rcases hlc with rfl | ⟨k, hk, rfl⟩
      · refine ⟨blockAlpha 0, by simp [subXiBlocksB], [], List.Forall₂.nil,
          blockBeta s 0 ++ blockW s, ?_, ?_⟩
        · simp only [subBlocksC, List.mem_cons, List.mem_map, List.mem_range]
          exact Or.inr ⟨0, hspos, rfl⟩
        · simp only [List.flatten_nil, List.append_nil, ← List.append_assoc,
            blockAlpha_append_blockBeta hspos]
      · refine ⟨blockW s ++ blockBeta s k, ?_, [], List.Forall₂.nil, blockW s,
          by simp [subBlocksC], ?_⟩
        · simp only [subXiBlocksB, List.mem_cons, List.mem_map, List.mem_range]
          exact Or.inr ⟨k, hk, rfl⟩
        · simp [List.append_assoc]
    | @cons a x bs₂' ls₂' hx hrest₂ =>
      -- Case (ii): `x ≠ W^2`, split on `T_a / N T_a / C_a N / N C_a N` (`main.tex:877-903`).
      have hxne : x ≠ blockWPow s 2 := hhead a bs₂' x ls₂' rfl rfl
      simp only [subBlocksA, List.mem_append, List.mem_singleton, List.mem_map, List.mem_flatMap,
        List.mem_range] at hx
      rcases hx with (((rfl | ⟨t, ht, rfl⟩) | ⟨l, hl, t, ht, rfl⟩) | ⟨t, ht, l, hl, rfl⟩) |
          ⟨l₁, hl₁, t, ht, l₂, hl₂, rfl⟩
      · exact absurd rfl hxne
      · refine ⟨blockAlpha 0, by simp [subXiBlocksB],
          (blockBeta s 0 ++ blockF s t.1 t.2.1 t.2.2) :: ls₂',
          List.Forall₂.cons (mem_subBlocksA_NT hspos ht) hrest₂, lc, hlc, ?_⟩
        simp only [List.flatten_cons, List.nil_append, ← List.append_assoc,
          blockAlpha_append_blockBeta hspos, s]
      · refine ⟨blockW s ++ blockBeta s l, ?_, blockF s t.1 t.2.1 t.2.2 :: ls₂',
          List.Forall₂.cons (mem_subBlocksA_T ht) hrest₂, lc, hlc, ?_⟩
        · simp only [subXiBlocksB, List.mem_cons, List.mem_map, List.mem_range]
          exact Or.inr ⟨l, hl, rfl⟩
        · simp [List.append_assoc, s]
      · refine ⟨blockAlpha 0, by simp [subXiBlocksB],
          (blockBeta s 0 ++ blockFC s t.1 t.2.1 ++ blockBeta s l) :: ls₂',
          List.Forall₂.cons (mem_subBlocksA_NCN hspos ht hl) hrest₂, lc, hlc, ?_⟩
        simp only [List.flatten_cons, List.nil_append, ← List.append_assoc,
          blockAlpha_append_blockBeta hspos, s]
      · refine ⟨blockW s ++ blockBeta s l₁, ?_,
          (blockFC s t.1 t.2.1 ++ blockBeta s l₂) :: ls₂',
          List.Forall₂.cons (mem_subBlocksA_CN ht hl₂) hrest₂, lc, hlc, ?_⟩
        · simp only [subXiBlocksB, List.mem_cons, List.mem_map, List.mem_range]
          exact Or.inr ⟨l₁, hl₁, rfl⟩
        · simp [List.append_assoc, s]
  | cons a₀ bs₁' =>
    -- Case (iii): nonempty `WW`-prefix `a₀ :: bs₁'` (`main.tex:907-996`).
    set pre := a₀ :: bs₁'
    have hpre_take : pre = (pre ++ bs₂).take pre.length := by simp
    have hls_take : (ls₁ ++ ls₂).take pre.length = ls₁ := by
      rw [← hlen₁]; exact List.take_left
    rcases hpath_pre pre (by simp) hpre_take (by rw [hls_take]; exact hallB) with ⟨j, hpath⟩
    have hjlt : j.val < V.numLines := V.toReal_numLines ▸ j.isLt
    obtain ⟨⟨vsT, hvsT, hvsT_eq⟩, hvsCN⟩ :=
      block_factor_of_nonempty_zero_path (List.cons_ne_nil a₀ bs₁') hpath
    cases hfa₂ with
    | nil =>
      -- Subcase `t = n + 1`: `bs₂ = []`, split on `lc ∈ M ∪ NM` (`main.tex:945-957`).
      simp only [subBlocksC, List.mem_cons, List.mem_map, List.mem_range] at hlc
      rcases hlc with rfl | ⟨k, hk, rfl⟩
      · refine ⟨blockAlpha 0, by simp [subXiBlocksB], vsT, by simpa using hvsT,
          blockBeta s j.val ++ blockW s, ?_, ?_⟩
        · simp only [subBlocksC, List.mem_cons, List.mem_map, List.mem_range]
          exact Or.inr ⟨j.val, hjlt, rfl⟩
        · simp only [List.append_nil]
          rw [← List.append_assoc (blockAlpha 0 ++ vsT.flatten), hvsT_eq, ← hflat₁,
            List.append_assoc]
      · rcases hvsCN k hk with ⟨vsC, hvsC, hvsC_eq⟩
        refine ⟨blockAlpha 0, by simp [subXiBlocksB], vsC, by simpa using hvsC,
          blockW s, by simp [subBlocksC], ?_⟩
        simp only [List.append_nil]
        rw [hvsC_eq, ← hflat₁, List.append_assoc, List.append_assoc]
    | @cons a x bs₂' ls₂' hx hrest₂ =>
      -- Subcase `t ≤ n`: split on `x ∈ T_a ∪ N T_a ∪ C_a N ∪ N C_a N` (`main.tex:959-996`).
      have hxne : x ≠ blockWPow s 2 := hhead a bs₂' x ls₂' rfl rfl
      simp only [subBlocksA, List.mem_append, List.mem_singleton, List.mem_map, List.mem_flatMap,
        List.mem_range] at hx
      rcases hx with (((rfl | ⟨t, ht, rfl⟩) | ⟨l, hl, t, ht, rfl⟩) | ⟨t, ht, l, hl, rfl⟩) |
          ⟨l₁, hl₁, t, ht, l₂, hl₂, rfl⟩
      · exact absurd rfl hxne
      · refine ⟨blockAlpha 0, by simp [subXiBlocksB],
          vsT ++ (blockBeta s j.val ++ blockF s t.1 t.2.1 t.2.2) :: ls₂',
          forall₂_append' hvsT (List.Forall₂.cons (mem_subBlocksA_NT hjlt ht) hrest₂), lc, hlc, ?_⟩
        simp only [List.flatten_append, List.flatten_cons, ← List.append_assoc]
        rw [hvsT_eq, ← hflat₁]
      · rcases hvsCN l hl with ⟨vsC, hvsC, hvsC_eq⟩
        refine ⟨blockAlpha 0, by simp [subXiBlocksB],
          vsC ++ blockF s t.1 t.2.1 t.2.2 :: ls₂',
          forall₂_append' hvsC (List.Forall₂.cons (mem_subBlocksA_T ht) hrest₂), lc, hlc, ?_⟩
        simp only [List.flatten_append, List.flatten_cons, ← List.append_assoc]
        rw [hvsC_eq, ← hflat₁]
      · refine ⟨blockAlpha 0, by simp [subXiBlocksB],
          vsT ++ (blockBeta s j.val ++ blockFC s t.1 t.2.1 ++ blockBeta s l) :: ls₂',
          forall₂_append' hvsT (List.Forall₂.cons (mem_subBlocksA_NCN hjlt ht hl) hrest₂),
          lc, hlc, ?_⟩
        simp only [List.flatten_append, List.flatten_cons, ← List.append_assoc]
        rw [hvsT_eq, ← hflat₁]
      · rcases hvsCN l₁ hl₁ with ⟨vsC, hvsC, hvsC_eq⟩
        refine ⟨blockAlpha 0, by simp [subXiBlocksB],
          vsC ++ (blockFC s t.1 t.2.1 ++ blockBeta s l₂) :: ls₂',
          forall₂_append' hvsC (List.Forall₂.cons (mem_subBlocksA_CN ht hl₂) hrest₂), lc, hlc, ?_⟩
        simp only [List.flatten_append, List.flatten_cons, ← List.append_assoc]
        rw [hvsC_eq, ← hflat₁]

private theorem pointwiseEquivOn_of_isReliable {V : DefenseSystem} (hrel : V.IsReliable) :
    Substitution.PointwiseEquivOn (subPhi V).toSubstitution (subXi V).toSubstitution langB01C := by
  rw [DefenseSystem.isReliable_iff_not_isUnreliable, DefenseSystem.isUnreliable_iff] at hrel
  rw [Substitution.pointwiseEquivOn_iff]
  intro w hw
  rw [mem_langB01C_iff] at hw
  rcases hw with ⟨bs, rfl⟩
  apply Language.ext
  intro u
  rw [mem_subPhi_lift_wrapB01C_iff, mem_subXi_lift_wrapB01C_iff]
  constructor
  · rintro ⟨l₀, hl₀, ls, hfa, lc, hlc, rfl⟩
    simp only [subPhiBlocksB, List.mem_cons] at hl₀
    rcases hl₀ with rfl | hl₀'
    · have hpath_pre : ∀ (pre : List Bool), pre.length ≤ bs.length →
          pre = bs.take pre.length →
          (∀ x ∈ ls.take pre.length, x = blockWPow V.numLines 2) →
          ∃ j : Fin V.toReal.numLines, V.toReal.Path 0 ⟨0, V.toReal.numLines_pos⟩ pre 0 j := by
        intro pre _ _ _
        have hnc : ¬ V.IsCritical pre := fun hc => hrel ⟨pre, hc⟩
        rw [DefenseSystem.isCritical_iff, RealDefenseSystem.isCritical_iff_no_path] at hnc
        push Not at hnc
        exact hnc
      rcases block_subPhi_w_mem_subXi hfa hlc hpath_pre with ⟨l₀', hl₀', ls', hfa', lc', hlc', heq⟩
      exact ⟨l₀', hl₀', ls', hfa', lc', hlc', by rw [heq]⟩
    · exact ⟨l₀, hl₀', ls, hfa, lc, hlc, rfl⟩
  · rintro ⟨l₀, hl₀, ls, hfa, lc, hlc, rfl⟩
    exact ⟨l₀, List.mem_cons_of_mem _ hl₀, ls, hfa, lc, hlc, rfl⟩

/-! ### Direction 2: unreliability fails pointwise equivalence (`main.tex:1001-1067`) -/

/-- Cyclic successor property on block sequences: every adjacent pair `(x, y)` satisfies
`y = 1` if `x = s + 1`, else `y = x + 1`. -/
private def IsCyclicSeq (s : ℕ) (l : List ℕ) : Prop :=
  ∀ i (hi : i + 1 < l.length),
    l[i + 1] = if l[i]'(by omega) = s + 1 then 1 else l[i]'(by omega) + 1

private theorem isCyclicSeq_sublist_prefix {s : ℕ} {l₁ l₂ : List ℕ}
    (h : IsCyclicSeq s (l₁ ++ l₂)) : IsCyclicSeq s l₁ := by
  intro i hi
  have hi' : i + 1 < (l₁ ++ l₂).length := by simp; omega
  have h1 := h i hi'
  simpa [List.getElem_append_left hi, List.getElem_append_left (show i < l₁.length by omega)]
    using h1

private theorem isCyclicSeq_sublist_suffix {s : ℕ} {l₁ l₂ : List ℕ}
    (h : IsCyclicSeq s (l₁ ++ l₂)) : IsCyclicSeq s l₂ := by
  intro i hi
  have hi' : (l₁.length + i) + 1 < (l₁ ++ l₂).length := by simp; omega
  have h1 := h (l₁.length + i) hi'
  have hidx1 : (l₁ ++ l₂)[l₁.length + i + 1] = l₂[i + 1] := by
    have : l₁.length + i + 1 = l₁.length + (i + 1) := by omega
    simp only [this, List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  have hidx0 : (l₁ ++ l₂)[l₁.length + i]'(by omega) = l₂[i]'(by omega) := by
    simp only [List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  rw [hidx1, hidx0] at h1
  exact h1

private theorem isCyclicSeq_boundary {s : ℕ} {l₁ l₂ : List ℕ}
    (h : IsCyclicSeq s (l₁ ++ l₂)) (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []) :
    l₂[0]'(List.length_pos_of_ne_nil h₂) =
      if l₁[l₁.length - 1]'(by have := List.length_pos_of_ne_nil h₁; omega) = s + 1 then 1
      else l₁[l₁.length - 1]'(by have := List.length_pos_of_ne_nil h₁; omega) + 1 := by
  have hpos₁ : 0 < l₁.length := List.length_pos_of_ne_nil h₁
  have hpos₂ : 0 < l₂.length := List.length_pos_of_ne_nil h₂
  have hi : (l₁.length - 1) + 1 < (l₁ ++ l₂).length := by simp; omega
  have hstep := h (l₁.length - 1) hi
  have hidx1 : (l₁ ++ l₂)[l₁.length - 1 + 1] = l₂[0] := by
    have heq : l₁.length - 1 + 1 = l₁.length := by omega
    simp only [heq, List.getElem_append_right (le_refl _), Nat.sub_self]
  have hidx0 : (l₁ ++ l₂)[l₁.length - 1]'(by omega) = l₁[l₁.length - 1] := by
    exact List.getElem_append_left (by omega)
  rw [hidx1, hidx0] at hstep
  exact hstep

private theorem blockW_getElem (s i : ℕ) (hi : i < (blockW s).length) :
    (blockW s)[i] = i + 1 := by
  simp [blockW]

private theorem blockAlpha_getElem (k i : ℕ) (hi : i < (blockAlpha k).length) :
    (blockAlpha k)[i] = i + 1 := by
  simp [blockAlpha]

private theorem blockBeta_getElem (s k i : ℕ) (hi : i < (blockBeta s k).length) :
    (blockBeta s k)[i] = i + (k + 2) := by
  simp [blockBeta]

private theorem isCyclicSeq_blockW (s : ℕ) : IsCyclicSeq s (blockW s) := by
  intro i hi
  rw [length_blockW] at hi
  rw [blockW_getElem, blockW_getElem]
  have hne : i + 1 ≠ s + 1 := by omega
  simp only [hne, ↓reduceIte]

private theorem isCyclicSeq_blockWPow (s r : ℕ) : IsCyclicSeq s (blockWPow s r) := by
  induction r with
  | zero => intro i hi; simp [blockWPow] at hi
  | succ r ih =>
    rw [blockWPow_succ]
    intro i hi
    by_cases h1 : i + 1 < (blockW s).length
    · rw [List.getElem_append_left h1, List.getElem_append_left (by omega)]
      exact isCyclicSeq_blockW s i h1
    · by_cases h2 : i + 1 = (blockW s).length
      · have hi0 : i < (blockW s).length := by omega
        rw [List.getElem_append_left hi0, blockW_getElem]
        have hlenW := length_blockW s
        have heq : i + 1 = s + 1 := by omega
        simp only [heq, ↓reduceIte]
        rw [List.getElem_append_right (by omega)]
        simp only [length_blockW, Nat.sub_self]
        cases r with
        | zero => simp [blockWPow] at hi; omega
        | succ r' =>
          have h0 : 0 < (blockW s).length := by rw [length_blockW]; omega
          simp only [blockWPow_succ, List.getElem_append_left h0, blockW_getElem]
      · have hge : (blockW s).length ≤ i := by omega
        rw [List.getElem_append_right (by omega), List.getElem_append_right hge]
        have hsub : i + 1 - (blockW s).length = (i - (blockW s).length) + 1 := by omega
        simp only [hsub]
        have hi' : (i - (blockW s).length) + 1 < (blockWPow s r).length := by
          simp only [List.length_append] at hi; omega
        exact ih (i - (blockW s).length) hi'

private theorem blockW_last (s : ℕ) :
    (blockW s)[(blockW s).length - 1]'(by rw [length_blockW]; omega) = s + 1 := by
  rw [blockW_getElem, length_blockW]; omega

private theorem blockAlpha_last (k : ℕ) :
    (blockAlpha k)[(blockAlpha k).length - 1]'(by simp [blockAlpha]) = k + 1 := by
  rw [blockAlpha_getElem]; simp [blockAlpha]

private theorem blockBeta_first {s k : ℕ} (hk : k < s) :
    (blockBeta s k)[0]'(by simp [blockBeta]; omega) = k + 2 := by
  rw [blockBeta_getElem]; omega

private theorem blockBeta_last {s k : ℕ} (hk : k < s) :
    (blockBeta s k)[(blockBeta s k).length - 1]'(by simp [blockBeta]; omega) = s + 1 := by
  rw [blockBeta_getElem]; simp [blockBeta]; omega

private theorem blockWPow_last {s r : ℕ} (hr : 0 < r) :
    (blockWPow s r)[(blockWPow s r).length - 1]'
      (Nat.sub_lt (by rw [length_blockWPow]; exact Nat.mul_pos hr (Nat.succ_pos s)) Nat.one_pos) =
      s + 1 := by
  cases r with
  | zero => omega
  | succ r =>
    simp only [blockWPow_add, blockWPow_one]
    rw [List.getElem_append_right (by simp [length_blockW])]
    have hidx : (blockWPow s r ++ blockW s).length - 1 - (blockWPow s r).length = s := by
      simp [length_blockW]
    simp only [hidx, blockW_getElem]

/-- `blockBeta s l` cannot immediately follow a block ending in `s + 1` in a cyclic sequence. -/
private theorem not_isCyclicSeq_last_succ_append_beta {s k : ℕ} (hk : k < s)
    {p q : List ℕ} (hp : p ≠ [])
    (hlast : p[p.length - 1]'(by have := List.length_pos_of_ne_nil hp; omega) = s + 1)
    (hcyc : IsCyclicSeq s (p ++ blockBeta s k ++ q)) : False := by
  have hpre := isCyclicSeq_sublist_prefix hcyc
  have hb := isCyclicSeq_boundary hpre hp (blockBeta_ne_nil hk)
  rw [hlast, blockBeta_first hk] at hb
  simp at hb

/-- Any cyclic sequence starting with `blockAlpha k ++ l` where `l ∈ subBlocksA V a` forces
`l = blockF s k z j` for some `(k, z, j) ∈ V.supportTriples a` (`main.tex:1043-1064`). -/
private theorem cyclic_step_subBlocksA {V : DefenseSystem} {a : Bool} {k : ℕ} (hk : k < V.numLines)
    {l rem : List ℕ} (hl : l ∈ subBlocksA V a)
    (hcyc : IsCyclicSeq V.numLines (blockAlpha k ++ l ++ rem)) :
    ∃ z j, (k, z, j) ∈ V.supportTriples a ∧ l = blockF V.numLines k z j := by
  set s := V.numLines
  simp only [subBlocksA, List.mem_append, List.mem_singleton, List.mem_map, List.mem_flatMap,
    List.mem_range] at hl
  rcases hl with (((rfl | ⟨⟨k', z, j⟩, ht, rfl⟩) | ⟨l₁, hl₁, ⟨k', z, j⟩, ht, rfl⟩) |
      ⟨⟨k', z, j⟩, ht, l₁, hl₁, rfl⟩) | ⟨l₁, hl₁, ⟨k', z, j⟩, ht, l₂, hl₂, rfl⟩
  · -- `l = W^2`: starts with `1 ≠ k + 2`.
    have hpre := isCyclicSeq_sublist_prefix hcyc
    have hne : blockWPow s 2 ≠ [] := by
      intro h; have := congrArg List.length h; rw [length_blockWPow] at this; simp at this
    have hb := isCyclicSeq_boundary hpre (blockAlpha_ne_nil k) hne
    rw [blockAlpha_last] at hb
    have hneS : k + 1 ≠ s + 1 := by omega
    simp only [hneS, ↓reduceIte] at hb
    have h0 : (blockWPow V.numLines 2)[0]'(by rw [length_blockWPow]; omega) = 1 := by
      simp [blockWPow, blockW]
    rw [h0] at hb
    omega
  · -- `l = blockF s k' z j = β_{k'} W^{z+1} α_j`: boundary forces `k' = k`.
    have hk'lt : k' < s := (V.mem_supportTriples_lt ht).1
    have hpre : IsCyclicSeq s (blockAlpha k ++ blockBeta s k') := by
      have h1 := isCyclicSeq_sublist_prefix hcyc
      simp only [blockF, List.append_assoc] at h1
      rw [← List.append_assoc (blockAlpha k)] at h1
      exact isCyclicSeq_sublist_prefix h1
    have hb := isCyclicSeq_boundary hpre (blockAlpha_ne_nil k) (blockBeta_ne_nil hk'lt)
    rw [blockAlpha_last, blockBeta_first hk'lt] at hb
    have hneS : k + 1 ≠ s + 1 := by omega
    simp only [hneS, ↓reduceIte] at hb
    have hkeq : k' = k := by omega
    subst hkeq
    exact ⟨z, j, ht, rfl⟩
  · -- `l ∈ N T_a`: internal boundary `(last β_{l₁} = s + 1, first β_{k'} = k' + 2)`.
    have hk'lt : k' < s := (V.mem_supportTriples_lt ht).1
    have hsuf := isCyclicSeq_sublist_suffix (l₁ := blockAlpha k)
      (by simpa [List.append_assoc] using hcyc)
    simp only [blockF, List.append_assoc] at hsuf
    rw [← List.append_assoc (blockBeta s l₁)] at hsuf
    exact False.elim (not_isCyclicSeq_last_succ_append_beta hk'lt (blockBeta_ne_nil hl₁)
      (blockBeta_last hl₁) hsuf)
  · -- `l ∈ C_a N`: internal boundary `(last W^{z+2} = s + 1, first β_{l₁} = l₁ + 2)`.
    have hsuf := isCyclicSeq_sublist_suffix (l₁ := blockAlpha k)
      (by simpa [List.append_assoc] using hcyc)
    simp only [blockFC, List.append_assoc] at hsuf
    have hsuf2 := isCyclicSeq_sublist_suffix (l₁ := blockBeta s k') hsuf
    rw [← List.append_assoc (blockWPow s (shiftExp z + 1))] at hsuf2
    have hneW : blockWPow s (shiftExp z + 1) ≠ [] := by
      intro h; have := congrArg List.length h; rw [length_blockWPow] at this
      exact absurd this (Nat.ne_of_gt (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)))
    exact False.elim (not_isCyclicSeq_last_succ_append_beta hl₁ hneW
      (blockWPow_last (Nat.succ_pos _)) hsuf2)
  · -- `l ∈ N C_a N`: internal boundary `(last β_{l₁} = s + 1, first β_{k'} = k' + 2)`.
    have hk'lt : k' < s := (V.mem_supportTriples_lt ht).1
    have hsuf := isCyclicSeq_sublist_suffix (l₁ := blockAlpha k)
      (by simpa [List.append_assoc] using hcyc)
    simp only [blockFC, List.append_assoc] at hsuf
    rw [← List.append_assoc (blockBeta s l₁)] at hsuf
    exact False.elim (not_isCyclicSeq_last_succ_append_beta hk'lt (blockBeta_ne_nil hl₁)
      (blockBeta_last hl₁) hsuf)

/-- Induction along `x'`: if `blockAlpha k₀ ++ ls.flatten ++ rem` is cyclic with
`Forall₂ (∈ subBlocksA V) x' ls`, then `ls` encodes a positive-probability path in `V.toReal`
from `(0, k₀)` to `(d, k_end)` (`main.tex:1010-1064`). -/
private theorem path_of_cyclic_subBlocksA {V : DefenseSystem} :
    ∀ (x' : List Bool) (ls : List (List ℕ)) (rem : List ℕ) (k₀ : Fin V.toReal.numLines),
      List.Forall₂ (fun a l => l ∈ subBlocksA V a) x' ls →
      IsCyclicSeq V.numLines (blockAlpha k₀.val ++ ls.flatten ++ rem) →
      ∃ (d : ℤ) (k_end : Fin V.toReal.numLines),
        V.toReal.Path 0 k₀ x' d k_end ∧
        blockAlpha k₀.val ++ ls.flatten =
          blockWPow V.numLines (2 * (x'.length : ℤ) + d).toNat ++ blockAlpha k_end.val := by
  intro x'
  induction x' with
  | nil =>
    intro ls rem k₀ hfa _
    cases hfa
    exact ⟨0, k₀, RealDefenseSystem.Path.nil 0 k₀, by simp [blockWPow_zero]⟩
  | cons a x' ih =>
    intro ls rem k₀ hfa hcyc
    cases hfa with
    | cons hl hrest =>
      rename_i l ls'
      have hk0lt : k₀.val < V.numLines := V.toReal_numLines ▸ k₀.isLt
      have hcyc1 : IsCyclicSeq V.numLines (blockAlpha k₀.val ++ l ++ (ls'.flatten ++ rem)) := by
        simpa [List.flatten_cons, List.append_assoc] using hcyc
      obtain ⟨z, j, ht, rfl⟩ := cyclic_step_subBlocksA hk0lt hl hcyc1
      have hjlt : j < V.toReal.numLines := by
        rw [V.toReal_numLines]; exact (V.mem_supportTriples_lt ht).2
      let k₁ : Fin V.toReal.numLines := ⟨j, hjlt⟩
      have hp : 0 < V.toReal.prob a k₀ k₁ z := (V.mem_supportTriples_iff a k₀ k₁ z).mp ht
      have hrew : blockAlpha k₀.val ++ blockF V.numLines k₀.val z j ++ (ls'.flatten ++ rem) =
          (blockW V.numLines ++ blockWPow V.numLines (shiftExp z)) ++
            (blockAlpha k₁.val ++ ls'.flatten ++ rem) := by
        simp only [blockF, List.append_assoc]
        rw [← List.append_assoc (blockAlpha k₀.val), blockAlpha_append_blockBeta hk0lt]
      rw [hrew] at hcyc1
      have hcyc_tail := isCyclicSeq_sublist_suffix hcyc1
      rcases ih ls' rem k₁ hrest hcyc_tail with ⟨d', kend, hpath', hflat'⟩
      have hge := path_node_diff_ge hpath'
      have hzc := shiftExp_cast z
      have hpath : V.toReal.Path 0 k₀ (a :: x') (d' + z.toInt) kend := by
        have hsh := hpath'.shiftNode z.toInt
        exact RealDefenseSystem.Path.cons (i₁ := 0) hp (by simpa [zero_add] using hsh)
      refine ⟨d' + z.toInt, kend, hpath, ?_⟩
      have hexp : 1 + shiftExp z + (2 * (x'.length : ℤ) + d').toNat =
          (2 * ((a :: x').length : ℤ) + (d' + z.toInt)).toNat := by
        simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
        omega
      calc
        blockAlpha k₀.val ++ (blockF V.numLines k₀.val z j :: ls').flatten
            = (blockAlpha k₀.val ++ blockBeta V.numLines k₀.val) ++
                blockWPow V.numLines (shiftExp z) ++ (blockAlpha k₁.val ++ ls'.flatten) := by
              simp only [List.flatten_cons, blockF, List.append_assoc, k₁]
        _ = blockWPow V.numLines 1 ++ blockWPow V.numLines (shiftExp z) ++
              (blockWPow V.numLines (2 * (x'.length : ℤ) + d').toNat ++ blockAlpha kend.val) := by
              rw [blockAlpha_append_blockBeta hk0lt, ← blockWPow_one, hflat']
        _ = blockWPow V.numLines (1 + shiftExp z + (2 * (x'.length : ℤ) + d').toNat) ++
              blockAlpha kend.val := by
              rw [← List.append_assoc, ← blockWPow_add, ← blockWPow_add]
        _ = blockWPow V.numLines (2 * ((a :: x').length : ℤ) + (d' + z.toInt)).toNat ++
              blockAlpha kend.val := by
              rw [hexp]

private theorem not_pointwiseEquivOn_of_isUnreliable {V : DefenseSystem} (hunrel : V.IsUnreliable) :
    ¬ Substitution.PointwiseEquivOn
      (subPhi V).toSubstitution (subXi V).toSubstitution langB01C := by
  intro heq
  rw [Substitution.pointwiseEquivOn_iff] at heq
  rw [DefenseSystem.isUnreliable_iff] at hunrel
  rcases hunrel with ⟨x', hcrit⟩
  rw [DefenseSystem.isCritical_iff, RealDefenseSystem.isCritical_iff_no_path] at hcrit
  set s := V.numLines
  -- Show `W^{2|x'| + 2} ∈ φ(b x' c)`.
  have hmemPhi : encodeBlocks (blockWPow s (2 * x'.length + 2)) ∈
      (subPhi V).toSubstitution.lift (wrapB01C x') := by
    rw [mem_subPhi_lift_wrapB01C_iff]
    refine ⟨blockW s, by simp [subPhiBlocksB, s], List.replicate x'.length (blockWPow s 2), ?_,
      blockW s, by simp [subBlocksC, s], ?_⟩
    · clear hcrit
      induction x' with
      | nil => exact List.Forall₂.nil
      | cons a xs ih => exact List.Forall₂.cons (mem_subBlocksA_B V a) ih
    · have hflat : (List.replicate x'.length (blockWPow s 2)).flatten =
          blockWPow s (2 * x'.length) := by
        clear hcrit
        induction x'.length with
        | zero => simp [blockWPow_zero]
        | succ n ih =>
          rw [List.replicate_succ, List.flatten_cons, ih, ← blockWPow_add]
          congr 1; omega
      rw [hflat, ← blockWPow_one, ← blockWPow_add, ← blockWPow_add]
      congr 2; omega
  -- By pointwise equivalence, `W^{2|x'| + 2} ∈ ξ(b x' c)`.
  have hmemXi : encodeBlocks (blockWPow s (2 * x'.length + 2)) ∈
      (subXi V).toSubstitution.lift (wrapB01C x') := by
    rw [← heq (wrapB01C x') (wrapB01C_mem_langB01C x')]
    exact hmemPhi
  rw [mem_subXi_lift_wrapB01C_iff] at hmemXi
  rcases hmemXi with ⟨l₀, hl₀, ls, hfa, lc, hlc, henc⟩
  have hblk : l₀ ++ ls.flatten ++ lc = blockWPow s (2 * x'.length + 2) :=
    (encodeBlocks_injective henc).symm
  have hcyc : IsCyclicSeq s (l₀ ++ ls.flatten ++ lc) := by
    rw [hblk]; exact isCyclicSeq_blockWPow s _
  -- Step 1: `l₀` must be `blockAlpha 0` (`main.tex:1034-1035`).
  simp only [subXiBlocksB, List.mem_cons, List.mem_map, List.mem_range] at hl₀
  rcases hl₀ with rfl | ⟨k, hk, rfl⟩
  · -- Step 2: every step of `ls` is a `T_a`-block tracing a path in `V.toReal`.
    rcases path_of_cyclic_subBlocksA x' ls lc ⟨0, V.toReal.numLines_pos⟩ hfa hcyc with
      ⟨d, kend, hpath, hflat⟩
    have hkend_lt : kend.val < V.numLines := V.toReal_numLines ▸ kend.isLt
    rw [hflat] at hblk hcyc
    -- Step 3: `lc` must be `blockBeta s kend.val ++ blockW s` (`main.tex:1058-1060`).
    have hcyc_end : IsCyclicSeq s (blockAlpha kend.val ++ lc) :=
      isCyclicSeq_sublist_suffix (l₁ := blockWPow s (2 * (x'.length : ℤ) + d).toNat)
        (by simpa [List.append_assoc, s] using hcyc)
    simp only [subBlocksC, List.mem_cons, List.mem_map, List.mem_range] at hlc
    rcases hlc with rfl | ⟨m, hm, rfl⟩
    · have hb := isCyclicSeq_boundary hcyc_end (blockAlpha_ne_nil kend.val) (blockW_ne_nil s)
      rw [blockAlpha_last, blockW_getElem] at hb
      have hneS : kend.val + 1 ≠ s + 1 := by omega
      simp only [hneS, ↓reduceIte] at hb
      omega
    · have hcyc_m : IsCyclicSeq s (blockAlpha kend.val ++ blockBeta s m) :=
        isCyclicSeq_sublist_prefix (l₂ := blockW s)
          (by simpa [List.append_assoc, s] using hcyc_end)
      have hb := isCyclicSeq_boundary hcyc_m (blockAlpha_ne_nil kend.val) (blockBeta_ne_nil hm)
      rw [blockAlpha_last, blockBeta_first hm] at hb
      have hneS : kend.val + 1 ≠ s + 1 := by omega
      simp only [hneS, ↓reduceIte] at hb
      have hmeq : m = kend.val := by omega
      subst hmeq
      -- Step 4: compare total block lengths to force `d = 0` (`main.tex:1023-1028`).
      have htot : blockWPow s (2 * (x'.length : ℤ) + d).toNat ++ blockAlpha kend.val ++
          (blockBeta s kend.val ++ blockW s) =
          blockWPow s ((2 * (x'.length : ℤ) + d).toNat + 2) := by
        rw [List.append_assoc, ← List.append_assoc (blockAlpha kend.val),
          blockAlpha_append_blockBeta hkend_lt, ← blockWPow_one, ← blockWPow_add,
          ← blockWPow_add]
      rw [htot] at hblk
      have hlen := congrArg List.length hblk
      rw [length_blockWPow, length_blockWPow] at hlen
      have hge := path_node_diff_ge hpath
      have hs1 : 0 < s + 1 := Nat.succ_pos s
      have hexp_eq : (2 * (x'.length : ℤ) + d).toNat + 2 = 2 * x'.length + 2 :=
        Nat.eq_of_mul_eq_mul_right hs1 hlen
      have hd0 : d = 0 := by omega
      subst hd0
      exact hcrit kend hpath
  · -- `l₀ = blockW s ++ blockBeta s k`: forbidden `(s + 1, k + 2)` boundary.
    rw [List.append_assoc, List.append_assoc] at hcyc
    rw [← List.append_assoc (blockW s)] at hcyc
    exact not_isCyclicSeq_last_succ_append_beta hk (blockW_ne_nil s) (blockW_last s) hcyc

/-- **Core reduction equivalence** (`main.tex:854-1067`): for any rational defense system `V`,
the `ε`-free finite substitutions `subPhi V` and `subXi V` are pointwise equivalent on
`L = b{0, 1}^*c` if and only if `V` is reliable. -/
theorem subPhi_pointwiseEquivOn_subXi_iff (V : DefenseSystem) :
    Substitution.PointwiseEquivOn (subPhi V).toSubstitution (subXi V).toSubstitution langB01C ↔
      V.IsReliable := by
  constructor
  · intro h
    rw [DefenseSystem.isReliable_iff_not_isUnreliable]
    intro hunrel
    exact not_pointwiseEquivOn_of_isUnreliable hunrel h
  · exact pointwiseEquivOn_of_isReliable

/-! ### Case-1 Concrete Counterexample on `shiftFalseNDS` (`main.tex:787-790` vs `854-1067`) -/

/-- **Case-1 concrete counterexample**: on the unreliable 1-line defense system `shiftFalseNDS`
(which shifts `+1` on `0` and stays on `1`), the Halava–Lisovik substitutions `subPhi` and `subXi`
fail pointwise equivalence on `L = b{0, 1}^*c`, yet satisfy literal set-image equality
`φ(L) = ξ(L)`. -/
theorem counterexample_shiftFalseNDS_imageEquivOn :
    shiftFalseNDS.IsUnreliable ∧
    ¬ Substitution.PointwiseEquivOn (subPhi shiftFalseNDS).toSubstitution
        (subXi shiftFalseNDS).toSubstitution langB01C ∧
    Substitution.ImageEquivOn (subPhi shiftFalseNDS).toSubstitution
        (subXi shiftFalseNDS).toSubstitution langB01C := by
  refine ⟨shiftFalseNDS_isUnreliable,
    not_pointwiseEquivOn_of_isUnreliable shiftFalseNDS_isUnreliable, ?_⟩
  rw [Substitution.imageEquivOn_iff]
  apply Language.ext
  intro u
  rw [Substitution.mem_applyLang_iff, Substitution.mem_applyLang_iff]
  constructor
  · rintro ⟨w, hw, hu⟩
    rw [mem_langB01C_iff] at hw
    rcases hw with ⟨bs, rfl⟩
    rw [mem_subPhi_lift_wrapB01C_iff] at hu
    rcases hu with ⟨l₀, hl₀, ls, hfa, lc, hlc, rfl⟩
    simp only [subPhiBlocksB, List.mem_cons] at hl₀
    rcases hl₀ with rfl | hl₀'
    · -- Split off the maximal leading `B`-prefix `bs₁` of `bs`, and replace `bs₁` with `true`s!
      have hsplit : ∃ (bs₁ bs₂ : List Bool) (ls₁ ls₂ : List (List ℕ)),
          bs = bs₁ ++ bs₂ ∧ ls = ls₁ ++ ls₂ ∧
          List.Forall₂ (fun a l => l ∈ subBlocksA shiftFalseNDS a) bs₁ ls₁ ∧
          List.Forall₂ (fun a l => l ∈ subBlocksA shiftFalseNDS a) bs₂ ls₂ ∧
          (∀ x ∈ ls₁, x = blockWPow shiftFalseNDS.numLines 2) ∧
          (∀ a bs₂' x ls₂', bs₂ = a :: bs₂' → ls₂ = x :: ls₂' →
            x ≠ blockWPow shiftFalseNDS.numLines 2) := by
        induction hfa with
        | nil =>
          exact ⟨[], [], [], [], rfl, rfl, List.Forall₂.nil, List.Forall₂.nil,
            (fun _ h => nomatch h), (fun _ _ _ _ h _ => nomatch h)⟩
        | @cons a x bs' ls' hx hrest ih =>
          by_cases hB : x = blockWPow shiftFalseNDS.numLines 2
          · rcases ih with ⟨bs₁, bs₂, ls₁, ls₂, rfl, rfl, h1, h2, hall, hhead⟩
            refine ⟨a :: bs₁, bs₂, x :: ls₁, ls₂, rfl, rfl, List.Forall₂.cons hx h1, h2, ?_, hhead⟩
            intro y hy
            rcases List.mem_cons.mp hy with rfl | hy'
            · exact hB
            · exact hall y hy'
          · exact ⟨[], a :: bs', [], x :: ls', rfl, rfl, List.Forall₂.nil,
              List.Forall₂.cons hx hrest, (fun _ h => nomatch h),
              (fun _ _ _ _ h1 h2 => by cases h1; cases h2; exact hB)⟩
      rcases hsplit with ⟨bs₁, bs₂, ls₁, ls₂, rfl, rfl, hfa₁, hfa₂, hallB, hhead⟩
      let bs' : List Bool := List.replicate bs₁.length true ++ bs₂
      have hlen₁ : ls₁.length = bs₁.length := hfa₁.length_eq.symm
      have hfa₁' : List.Forall₂ (fun a l => l ∈ subBlocksA shiftFalseNDS a)
          (List.replicate bs₁.length true) ls₁ := by
        rw [← hlen₁]
        clear hfa hfa₁ hfa₂ hhead hlen₁
        induction ls₁ with
        | nil => exact List.Forall₂.nil
        | cons x xs ih =>
          have hx := hallB x List.mem_cons_self
          subst hx
          exact List.Forall₂.cons (mem_subBlocksA_B shiftFalseNDS true)
            (ih fun y hy => hallB y (List.mem_cons_of_mem _ hy))
      have hfa' : List.Forall₂ (fun a l => l ∈ subBlocksA shiftFalseNDS a) bs' (ls₁ ++ ls₂) :=
        forall₂_append' hfa₁' hfa₂
      -- Any `B`-only prefix lies inside `replicate |bs₁| true`, where `shiftFalseNDS` stays at `0`.
      have hstay : ∀ n : ℕ, shiftFalseNDS.toReal.Path 0 ⟨0, shiftFalseNDS.toReal.numLines_pos⟩
          (List.replicate n true) 0 ⟨0, shiftFalseNDS.toReal.numLines_pos⟩ := by
        intro n
        induction n with
        | zero => exact RealDefenseSystem.Path.nil 0 _
        | succ n ih =>
          have hp : 0 < shiftFalseNDS.toReal.prob true ⟨0, shiftFalseNDS.toReal.numLines_pos⟩
              ⟨0, shiftFalseNDS.toReal.numLines_pos⟩ Shift.stay := by
            rw [← shiftFalseNDS.mem_supportTriples_iff, shiftFalseNDS_supportTriples_true]
            simp
          exact RealDefenseSystem.Path.cons hp (by simpa using ih)
      have hpath_pre : ∀ (pre : List Bool), pre.length ≤ bs'.length →
          pre = bs'.take pre.length →
          (∀ x ∈ (ls₁ ++ ls₂).take pre.length, x = blockWPow shiftFalseNDS.numLines 2) →
          ∃ j : Fin shiftFalseNDS.toReal.numLines,
            shiftFalseNDS.toReal.Path 0 ⟨0, shiftFalseNDS.toReal.numLines_pos⟩ pre 0 j := by
        intro pre _ hpre hall
        have hle : pre.length ≤ bs₁.length := by
          by_contra hgt
          push Not at hgt
          cases bs₂ with
          | nil =>
            have : pre.length ≤ bs'.length := by assumption
            simp only [bs', List.append_nil, List.length_replicate] at this
            omega
          | cons a bs₂' =>
            cases hfa₂ with
            | @cons _ x _ ls₂' _ _ =>
              have hxmem : x ∈ (ls₁ ++ x :: ls₂').take pre.length := by
                have hlt : ls₁.length < ((ls₁ ++ x :: ls₂').take pre.length).length := by
                  simp only [List.length_take, List.length_append, List.length_cons]
                  omega
                have hget : ((ls₁ ++ x :: ls₂').take pre.length)[ls₁.length]'hlt = x := by
                  simp [List.getElem_take, List.getElem_append_right]
                have hmem := List.getElem_mem hlt
                rw [hget] at hmem
                exact hmem
              exact hhead a bs₂' x ls₂' rfl rfl (hall x hxmem)
        have hpre_eq : pre = List.replicate pre.length true := by
          conv_lhs => rw [hpre]
          simp only [bs']
          rw [List.take_append_of_le_length (by simp; omega), List.take_replicate,
            Nat.min_eq_left hle]
        rw [hpre_eq]
        exact ⟨⟨0, shiftFalseNDS.toReal.numLines_pos⟩, hstay pre.length⟩
      rcases block_subPhi_w_mem_subXi hfa' hlc hpath_pre with
        ⟨l₀', hl₀', ls', hfa'', lc', hlc', heq⟩
      refine ⟨wrapB01C bs', wrapB01C_mem_langB01C bs', ?_⟩
      rw [mem_subXi_lift_wrapB01C_iff]
      exact ⟨l₀', hl₀', ls', hfa'', lc', hlc', by rw [heq]⟩
    · refine ⟨wrapB01C bs, wrapB01C_mem_langB01C bs, ?_⟩
      rw [mem_subXi_lift_wrapB01C_iff]
      exact ⟨l₀, hl₀', ls, hfa, lc, hlc, rfl⟩
  · rintro ⟨w, hw, hu⟩
    rw [mem_langB01C_iff] at hw
    rcases hw with ⟨bs, rfl⟩
    rw [mem_subXi_lift_wrapB01C_iff] at hu
    rcases hu with ⟨l₀, hl₀, ls, hfa, lc, hlc, rfl⟩
    refine ⟨wrapB01C bs, wrapB01C_mem_langB01C bs, ?_⟩
    rw [mem_subPhi_lift_wrapB01C_iff]
    exact ⟨l₀, List.mem_cons_of_mem _ hl₀, ls, hfa, lc, hlc, rfl⟩

/-! ### Primitive recursiveness of `subPhi`/`subXi` and Theorem 4.1 (`main.tex:807-810`) -/

private theorem primrec_list_flatten {α : Type*} [Primcodable α] :
    Primrec (List.flatten : List (List α) → List α) :=
  (Primrec.list_flatMap (Primrec.id (α := List (List α)))
    (Primrec.snd (α := List (List α)) (β := List α)).to₂).of_eq fun l => by
      simp [List.flatMap_id']

private theorem primrec_list_replicate {α : Type*} [Primcodable α] :
    Primrec fun p : ℕ × α => List.replicate p.1 p.2 := by
  have h : Primrec fun p : ℕ × α => (fun l => p.2 :: l)^[p.1] ([] : List α) :=
    (Primrec.nat_iterate Primrec.fst (Primrec.const ([] : List α))
      (Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).of_eq fun _ => rfl
  refine h.of_eq fun ⟨n, x⟩ => ?_
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, List.replicate_succ]

private theorem primrec_encodeBlocks : Primrec encodeBlocks := by
  have hbit : Primrec blockBit :=
    (Primrec.list_append.comp
      (primrec_list_replicate.comp (Primrec.id.pair (Primrec.const false)))
      (Primrec.const [true])).of_eq fun _ => rfl
  exact (primrec_list_flatten.comp
    (Primrec.list_map Primrec.id (hbit.comp Primrec.snd).to₂)).of_eq fun _ => rfl

private theorem primrec_blockW : Primrec blockW :=
  (Primrec.list_map (Primrec.list_range.comp Primrec.succ)
    (Primrec.succ.comp Primrec.snd).to₂).of_eq fun _ => rfl

private theorem primrec_blockAlpha : Primrec blockAlpha :=
  (Primrec.list_map (Primrec.list_range.comp Primrec.succ)
    (Primrec.succ.comp Primrec.snd).to₂).of_eq fun _ => rfl

private theorem primrec_blockBeta : Primrec fun p : ℕ × ℕ => blockBeta p.1 p.2 :=
  (Primrec.list_map (Primrec.list_range.comp (Primrec.nat_sub.comp Primrec.fst Primrec.snd))
    (Primrec.nat_add.comp Primrec.snd
      (Primrec.nat_add.comp (Primrec.snd.comp Primrec.fst) (Primrec.const 2))).to₂).of_eq
    fun _ => rfl

private theorem primrec_blockWPow : Primrec fun p : ℕ × ℕ => blockWPow p.1 p.2 :=
  (primrec_list_flatten.comp
    (primrec_list_replicate.comp (Primrec.snd.pair (primrec_blockW.comp Primrec.fst)))).of_eq
    fun _ => rfl

private theorem primrec_shiftExp : Primrec shiftExp := by
  have h1 : PrimrecPred fun z : Shift => z = Shift.left :=
    Primrec.eq.comp Primrec.id (Primrec.const Shift.left)
  have h2 : PrimrecPred fun z : Shift => z = Shift.stay :=
    Primrec.eq.comp Primrec.id (Primrec.const Shift.stay)
  exact (Primrec.ite h1 (Primrec.const 0)
    (Primrec.ite h2 (Primrec.const 1) (Primrec.const 2))).of_eq fun z => by
      cases z <;> rfl

private theorem primrec_blockF :
    Primrec fun x : ℕ × (ℕ × Shift × ℕ) => blockF x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  have hb : Primrec fun x : ℕ × (ℕ × Shift × ℕ) => blockBeta x.1 x.2.1 :=
    primrec_blockBeta.comp (Primrec.fst.pair (Primrec.fst.comp Primrec.snd))
  have hw : Primrec fun x : ℕ × (ℕ × Shift × ℕ) => blockWPow x.1 (shiftExp x.2.2.1) :=
    primrec_blockWPow.comp
      (Primrec.fst.pair (primrec_shiftExp.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))))
  have ha : Primrec fun x : ℕ × (ℕ × Shift × ℕ) => blockAlpha x.2.2.2 :=
    primrec_blockAlpha.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  exact (Primrec.list_append.comp (Primrec.list_append.comp hb hw) ha).of_eq fun _ => rfl

private theorem primrec_blockFC :
    Primrec fun x : ℕ × (ℕ × Shift × ℕ) => blockFC x.1 x.2.1 x.2.2.1 := by
  have hb : Primrec fun x : ℕ × (ℕ × Shift × ℕ) => blockBeta x.1 x.2.1 :=
    primrec_blockBeta.comp (Primrec.fst.pair (Primrec.fst.comp Primrec.snd))
  have hw : Primrec fun x : ℕ × (ℕ × Shift × ℕ) => blockWPow x.1 (shiftExp x.2.2.1 + 1) :=
    primrec_blockWPow.comp
      (Primrec.fst.pair
        (Primrec.succ.comp (primrec_shiftExp.comp
          (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))))
  exact (Primrec.list_append.comp hb hw).of_eq fun _ => rfl

private theorem primrec_subXiBlocksB : Primrec subXiBlocksB := by
  have hmap : Primrec fun s : ℕ => (List.range s).map fun k => blockW s ++ blockBeta s k :=
    Primrec.list_map Primrec.list_range
      (Primrec.list_append.comp (primrec_blockW.comp (Primrec.fst (α := ℕ) (β := ℕ)))
        primrec_blockBeta).to₂
  exact (Primrec.list_cons.comp (Primrec.const (blockAlpha 0)) hmap).of_eq fun _ => rfl

private theorem primrec_subPhiBlocksB : Primrec subPhiBlocksB :=
  (Primrec.list_cons.comp primrec_blockW primrec_subXiBlocksB).of_eq fun _ => rfl

private theorem primrec_subBlocksC : Primrec subBlocksC := by
  have hmap : Primrec fun s : ℕ => (List.range s).map fun k => blockBeta s k ++ blockW s :=
    Primrec.list_map Primrec.list_range
      (Primrec.list_append.comp primrec_blockBeta
        (primrec_blockW.comp (Primrec.fst (α := ℕ) (β := ℕ)))).to₂
  exact (Primrec.list_cons.comp primrec_blockW hmap).of_eq fun _ => rfl

private theorem primrec_subBlocksA (a : Bool) :
    Primrec fun V : DefenseSystem => subBlocksA V a := by
  have hs : Primrec fun V : DefenseSystem => V.numLines := DefenseSystem.primrec_numLines
  have hda : Primrec fun V : DefenseSystem => V.supportTriples a :=
    DefenseSystem.primrec₂_supportTriples.comp Primrec.id (Primrec.const a)
  have hks : Primrec fun V : DefenseSystem => List.range V.numLines :=
    Primrec.list_range.comp hs
  have hB : Primrec fun V : DefenseSystem => [blockWPow V.numLines 2] :=
    Primrec.list_cons.comp (primrec_blockWPow.comp (hs.pair (Primrec.const 2))) (Primrec.const [])
  have hT : Primrec fun V : DefenseSystem =>
      (V.supportTriples a).map fun t => blockF V.numLines t.1 t.2.1 t.2.2 :=
    (Primrec.list_map hda
      (primrec_blockF.comp ((hs.comp Primrec.fst).pair Primrec.snd)).to₂).of_eq fun _ => rfl
  have hNT : Primrec fun V : DefenseSystem =>
      (List.range V.numLines).flatMap fun l =>
        (V.supportTriples a).map fun t =>
          blockBeta V.numLines l ++ blockF V.numLines t.1 t.2.1 t.2.2 := by
    have hinner : Primrec fun p : DefenseSystem × ℕ =>
        (p.1.supportTriples a).map fun t =>
          blockBeta p.1.numLines p.2 ++ blockF p.1.numLines t.1 t.2.1 t.2.2 := by
      have harg : Primrec fun q : (DefenseSystem × ℕ) × (ℕ × Shift × ℕ) =>
          blockBeta q.1.1.numLines q.1.2 ++ blockF q.1.1.numLines q.2.1 q.2.2.1 q.2.2.2 :=
        (Primrec.list_append.comp
          (primrec_blockBeta.comp ((hs.comp (Primrec.fst.comp Primrec.fst)).pair
            (Primrec.snd.comp Primrec.fst)))
          (primrec_blockF.comp ((hs.comp (Primrec.fst.comp Primrec.fst)).pair Primrec.snd))).of_eq
          fun _ => rfl
      exact (Primrec.list_map (hda.comp Primrec.fst) harg.to₂).of_eq fun _ => rfl
    exact (Primrec.list_flatMap hks hinner.to₂).of_eq fun _ => rfl
  have hCN : Primrec fun V : DefenseSystem =>
      (V.supportTriples a).flatMap fun t =>
        (List.range V.numLines).map fun l =>
          blockFC V.numLines t.1 t.2.1 ++ blockBeta V.numLines l := by
    have hinner : Primrec fun p : DefenseSystem × (ℕ × Shift × ℕ) =>
        (List.range p.1.numLines).map fun l =>
          blockFC p.1.numLines p.2.1 p.2.2.1 ++ blockBeta p.1.numLines l := by
      have harg : Primrec fun q : (DefenseSystem × (ℕ × Shift × ℕ)) × ℕ =>
          blockFC q.1.1.numLines q.1.2.1 q.1.2.2.1 ++ blockBeta q.1.1.numLines q.2 :=
        (Primrec.list_append.comp
          (primrec_blockFC.comp ((hs.comp (Primrec.fst.comp Primrec.fst)).pair
            (Primrec.snd.comp Primrec.fst)))
          (primrec_blockBeta.comp
            ((hs.comp (Primrec.fst.comp Primrec.fst)).pair Primrec.snd))).of_eq fun _ => rfl
      exact (Primrec.list_map (hks.comp Primrec.fst) harg.to₂).of_eq fun _ => rfl
    exact (Primrec.list_flatMap hda hinner.to₂).of_eq fun _ => rfl
  have hNCN : Primrec fun V : DefenseSystem =>
      (List.range V.numLines).flatMap fun l₁ =>
        (V.supportTriples a).flatMap fun t =>
          (List.range V.numLines).map fun l₂ =>
            blockBeta V.numLines l₁ ++ blockFC V.numLines t.1 t.2.1 ++ blockBeta V.numLines l₂ := by
    have hinner1 : Primrec fun p : DefenseSystem × ℕ =>
        (p.1.supportTriples a).flatMap fun t =>
          (List.range p.1.numLines).map fun l₂ =>
            blockBeta p.1.numLines p.2 ++ blockFC p.1.numLines t.1 t.2.1 ++
              blockBeta p.1.numLines l₂ := by
      have hinner2 : Primrec fun q : (DefenseSystem × ℕ) × (ℕ × Shift × ℕ) =>
          (List.range q.1.1.numLines).map fun l₂ =>
            blockBeta q.1.1.numLines q.1.2 ++ blockFC q.1.1.numLines q.2.1 q.2.2.1 ++
              blockBeta q.1.1.numLines l₂ := by
        have harg : Primrec fun r : ((DefenseSystem × ℕ) × (ℕ × Shift × ℕ)) × ℕ =>
            blockBeta r.1.1.1.numLines r.1.1.2 ++ blockFC r.1.1.1.numLines r.1.2.1 r.1.2.2.1 ++
              blockBeta r.1.1.1.numLines r.2 :=
          (Primrec.list_append.comp
            (Primrec.list_append.comp
              (primrec_blockBeta.comp
                ((hs.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))).pair
                  (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))))
              (primrec_blockFC.comp
                ((hs.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))).pair
                  (Primrec.snd.comp Primrec.fst))))
            (primrec_blockBeta.comp
              ((hs.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))).pair
                Primrec.snd))).of_eq fun _ => rfl
        exact (Primrec.list_map (hks.comp (Primrec.fst.comp Primrec.fst)) harg.to₂).of_eq
          fun _ => rfl
      exact (Primrec.list_flatMap (hda.comp Primrec.fst) hinner2.to₂).of_eq fun _ => rfl
    exact (Primrec.list_flatMap hks hinner1.to₂).of_eq fun _ => rfl
  exact (Primrec.list_append.comp
    (Primrec.list_append.comp
      (Primrec.list_append.comp (Primrec.list_append.comp hB hT) hNT) hCN) hNCN).of_eq fun _ => rfl

/-- `subXi` is primitive recursive. -/
theorem primrec_subXi : Primrec subXi := by
  have hmap {f : DefenseSystem → List (List ℕ)} (hf : Primrec f) :
      Primrec fun V : DefenseSystem => (f V).map encodeBlocks :=
    (Primrec.list_map hf (primrec_encodeBlocks.comp Primrec.snd).to₂).of_eq fun _ => rfl
  have hraw : Primrec subXiRaw :=
    (FinSubstitution.primrec_mk
      (hmap (primrec_subXiBlocksB.comp DefenseSystem.primrec_numLines))
      (hmap (primrec_subBlocksA false))
      (hmap (primrec_subBlocksA true))
      (hmap (primrec_subBlocksC.comp DefenseSystem.primrec_numLines))).of_eq fun _ => rfl
  exact (EpsFreeFinSubstitution.primrec_mk hraw subXiRaw_isEpsFree).of_eq fun _ => rfl

/-- `subPhi` is primitive recursive. -/
theorem primrec_subPhi : Primrec subPhi := by
  have hmap {f : DefenseSystem → List (List ℕ)} (hf : Primrec f) :
      Primrec fun V : DefenseSystem => (f V).map encodeBlocks :=
    (Primrec.list_map hf (primrec_encodeBlocks.comp Primrec.snd).to₂).of_eq fun _ => rfl
  have hraw : Primrec subPhiRaw :=
    (FinSubstitution.primrec_mk
      (hmap (primrec_subPhiBlocksB.comp DefenseSystem.primrec_numLines))
      (hmap (primrec_subBlocksA false))
      (hmap (primrec_subBlocksA true))
      (hmap (primrec_subBlocksC.comp DefenseSystem.primrec_numLines))).of_eq fun _ => rfl
  exact (EpsFreeFinSubstitution.primrec_mk hraw subPhiRaw_isEpsFree).of_eq fun _ => rfl

/-- **Theorem 4.1 (repaired to pointwise equivalence)** (`main.tex:807-810, 854-1069`):
the pointwise equivalence problem `∀ w ∈ b{0, 1}^*c, φ(w) = ξ(w)` for `ε`-free finite
substitutions on the regular language `b{0, 1}^*c` is undecidable. -/
theorem not_computablePred_epsFree_pointwiseEquivOn_langB01C :
    ¬ ComputablePred fun p : EpsFreeFinSubstitution × EpsFreeFinSubstitution =>
      Substitution.PointwiseEquivOn p.1.toSubstitution p.2.toSubstitution langB01C := by
  intro h
  have hred : DefenseSystem.IsReliable ≤₀
      fun p : EpsFreeFinSubstitution × EpsFreeFinSubstitution =>
        Substitution.PointwiseEquivOn p.1.toSubstitution p.2.toSubstitution langB01C := by
    refine ⟨fun V => (subPhi V, subXi V), (primrec_subPhi.pair primrec_subXi).to_comp, fun V => ?_⟩
    exact (subPhi_pointwiseEquivOn_subXi_iff V).symm
  exact not_computablePred_nds_reliable (ComputablePred.computable_of_manyOneReducible hred h)

/-- Non-vacuity witness: `subPhi trivialReliableNDS` and `subXi trivialReliableNDS` are two
distinct `ε`-free finite substitutions (differing on letter `b`) that are pointwise equivalent on
`langB01C`. -/
theorem exists_distinct_epsFree_pointwiseEquiv_witness :
    ∃ φ ξ : EpsFreeFinSubstitution,
      φ.toSubstitution.letter SubAlpha.b ≠ ξ.toSubstitution.letter SubAlpha.b ∧
      Substitution.PointwiseEquivOn φ.toSubstitution ξ.toSubstitution langB01C := by
  refine ⟨subPhi trivialReliableNDS, subXi trivialReliableNDS, ?_,
    (subPhi_pointwiseEquivOn_subXi_iff trivialReliableNDS).mpr trivialReliableNDS_isReliable⟩
  intro h
  have hmem : encodeBlocks (blockW trivialReliableNDS.numLines) ∈
      (subPhi trivialReliableNDS).toSubstitution.letter SubAlpha.b := by
    rw [EpsFreeFinSubstitution.toSubstitution_eq]
    simp [subPhi, subPhiRaw, subPhiBlocksB]
  rw [h, EpsFreeFinSubstitution.toSubstitution_eq] at hmem
  simp only [subXi, subXiRaw, subXiBlocksB,
    FinSubstitution.mem_toSubstitution_letter, FinSubstitution.letter_b, List.mem_map,
    List.mem_cons, List.mem_range] at hmem
  rcases hmem with ⟨l, rfl | ⟨k, hk, rfl⟩, henc⟩
  · have hblk := encodeBlocks_injective henc
    have := congrArg List.length hblk
    have hpos := trivialReliableNDS.numLines_pos
    simp [blockAlpha, blockW] at this
    omega
  · have hblk := encodeBlocks_injective henc
    have := congrArg List.length hblk
    simp [blockW, blockBeta] at this
    omega

end Papers.arxiv_2111_15420

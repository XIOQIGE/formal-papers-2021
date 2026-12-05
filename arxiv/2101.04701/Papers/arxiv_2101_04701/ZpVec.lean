module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saeed Shaebani, Meysam Alishahi,
   "Frequency-Constrained Edge Coloring of Hypergraphs", arXiv:2101.04701v2,
   https://arxiv.org/abs/2101.04701. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.ZMod.Basic

import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Tactic.FinCases

/-!
# Signed Cyclic-Group Vectors, Equivariance, and Alternation Numbers

This module develops vectors over `(ℤ_r ∪ {0})^n`, the multiplicative `ℤ_r`-action on nonzero
vectors, coordinatewise level sets `X^ε`, the componentwise extension order `X₁ ⊂ X₂`, alternating
subsequences and alternation numbers `alt(X)`, and first-nonzero coordinate stability from
Shaebani and Alishahi, *Frequency-Constrained Edge Coloring of Hypergraphs*
(`arXiv:2101.04701v2`).

## Main declarations

- `ZpVec`, `ZpVec.smul`, `ZpVec.smulNonzero`, `ZpVec.levelSet`, `ZpVec.Subvec`: vectors over
  `(ℤ_r ∪ {0})^n`, multiplicative `ℤ_r`-action, level sets `X^ε`, and coordinatewise level-set
  containment `X₁ ⊂ X₂`.
- `ZpVec.IsAlternatingSubseq`, `ZpVec.alt`, `ZpVec.firstNonzeroIdx`, `ZpVec.firstNonzeroVal`,
  `ZpVec.firstNonzeroVal_eq_of_subvec_of_alt_eq`, `ZpVec.paperExampleVec`,
  `ZpVec.alt_paperExampleVec`: alternating subsequences, maximum alternating subsequence length
  `alt(X)`, equivariance and constant-`alt` subvector stability of the first nonzero coordinate,
  and the concrete benchmark `alt(ω², 0, 0, ω², ω, 0, ω³, 0, ω², ω³, 0, ω³, ω, 0) = 6`.

## Source correspondence

- Section 2 (`Frequency.tex`, lines 136–154):
  `ZpVec`, `ZpVec.levelSet`, `ZpVec.IsAlternatingSubseq`, `ZpVec.alt`, `ZpVec.paperExampleVec`,
  `ZpVec.alt_paperExampleVec`.
- Auxiliary equivariance and first-nonzero stability API: `ZpVec.Subvec`,
  `ZpVec.firstNonzeroIdx`, `ZpVec.firstNonzeroVal`, `ZpVec.firstNonzeroVal_smulNonzero`,
  `ZpVec.firstNonzeroVal_eq_of_subvec_of_alt_eq`.
-/

public section

open scoped Finset

namespace Papers.arxiv_2101_04701

/-- An `n`-tuple with entries in `ℤ_r ∪ {0}`, represented as
`Fin n → WithZero (Multiplicative (ZMod r))` where `Multiplicative (ZMod r)` models the
multiplicative cyclic group of order `r` and `0` is the adjoined zero coordinate. -/
abbrev ZpVec (r n : ℕ) : Type :=
  Fin n → WithZero (Multiplicative (ZMod r))

namespace ZpVec

section GroupActionAndLevelSets

variable {r n : ℕ}

/-- Coordinatewise scalar action of `g : Multiplicative (ZMod r)` on `X : ZpVec r n`, multiplying
every entry by `(g : WithZero (Multiplicative (ZMod r)))` (fixing `0` coordinates). -/
@[expose] def smul (g : Multiplicative (ZMod r)) (X : ZpVec r n) : ZpVec r n :=
  fun j ↦ (g : WithZero (Multiplicative (ZMod r))) * X j

lemma smul_def (g : Multiplicative (ZMod r)) (X : ZpVec r n) :
    smul g X = fun j ↦ (g : WithZero (Multiplicative (ZMod r))) * X j := rfl

@[simp, grind =]
theorem smul_apply (g : Multiplicative (ZMod r)) (X : ZpVec r n) (j : Fin n) :
    smul g X j = (g : WithZero (Multiplicative (ZMod r))) * X j := rfl

@[simp]
theorem smul_one (X : ZpVec r n) : smul 1 X = X := by
  ext j; simp [smul_apply]

@[simp]
theorem smul_zero (g : Multiplicative (ZMod r)) : smul g (0 : ZpVec r n) = 0 := by
  ext j; simp [smul_apply]

/-- Associativity of the `Multiplicative (ZMod r)`-action on `ZpVec r n`. -/
theorem smul_mul (g₁ g₂ : Multiplicative (ZMod r)) (X : ZpVec r n) :
    smul (g₁ * g₂) X = smul g₁ (smul g₂ X) := by
  ext j; simp [smul_apply, mul_assoc]

@[simp]
theorem smul_eq_zero_iff {g : Multiplicative (ZMod r)} {X : ZpVec r n} :
    smul g X = 0 ↔ X = 0 := by
  refine ⟨fun h ↦ funext fun j ↦ ?_, ?_⟩
  · exact (mul_eq_zero.mp (congrFun h j)).resolve_left WithZero.coe_ne_zero
  · rintro rfl; exact smul_zero g

/-- Scalar multiplication by `g : Multiplicative (ZMod r)` preserves nonzeroness of vectors. -/
theorem smul_ne_zero_iff {g : Multiplicative (ZMod r)} {X : ZpVec r n} :
    smul g X ≠ 0 ↔ X ≠ 0 :=
  not_congr smul_eq_zero_iff

/-- Restricted `Multiplicative (ZMod r)`-action on nonzero vectors `{X : ZpVec r n // X ≠ 0}`. -/
@[expose] def smulNonzero (g : Multiplicative (ZMod r)) (X : {X : ZpVec r n // X ≠ 0}) :
    {X : ZpVec r n // X ≠ 0} :=
  ⟨smul g X.1, smul_ne_zero_iff.mpr X.2⟩

lemma smulNonzero_def (g : Multiplicative (ZMod r)) (X : {X : ZpVec r n // X ≠ 0}) :
    smulNonzero g X = ⟨smul g X.1, smul_ne_zero_iff.mpr X.2⟩ := rfl

@[simp]
theorem val_smulNonzero (g : Multiplicative (ZMod r)) (X : {X : ZpVec r n // X ≠ 0}) :
    (smulNonzero g X).1 = smul g X.1 := rfl

@[simp]
theorem smulNonzero_one (X : {X : ZpVec r n // X ≠ 0}) : smulNonzero 1 X = X :=
  Subtype.ext (smul_one X.1)

/-- Associativity of the restricted `Multiplicative (ZMod r)`-action on nonzero vectors. -/
theorem smulNonzero_mul (g₁ g₂ : Multiplicative (ZMod r)) (X : {X : ZpVec r n // X ≠ 0}) :
    smulNonzero (g₁ * g₂) X = smulNonzero g₁ (smulNonzero g₂ X) :=
  Subtype.ext (smul_mul g₁ g₂ X.1)

/-- The `ε`-level set `X^ε = {j : Fin n | X j = ε}` of a vector `X : ZpVec r n` for
`ε : Multiplicative (ZMod r)`. -/
@[expose] def levelSet (X : ZpVec r n) (ε : Multiplicative (ZMod r)) : Set (Fin n) :=
  {j : Fin n | X j = (ε : WithZero (Multiplicative (ZMod r)))}

lemma levelSet_def (X : ZpVec r n) (ε : Multiplicative (ZMod r)) :
    levelSet X ε = {j : Fin n | X j = (ε : WithZero (Multiplicative (ZMod r)))} := rfl

@[simp, grind =]
theorem mem_levelSet {X : ZpVec r n} {ε : Multiplicative (ZMod r)} {j : Fin n} :
    j ∈ levelSet X ε ↔ X j = (ε : WithZero (Multiplicative (ZMod r))) := Iff.rfl

@[simp]
theorem levelSet_zero (ε : Multiplicative (ZMod r)) : levelSet (0 : ZpVec r n) ε = ∅ := by
  ext j; simp

/-- Level-set equivariance under `smul`: `(g • X)^ε = X^{g⁻¹ ε}`. -/
@[simp]
theorem levelSet_smul (g : Multiplicative (ZMod r)) (X : ZpVec r n)
    (ε : Multiplicative (ZMod r)) :
    levelSet (smul g X) ε = levelSet X (g⁻¹ * ε) := by
  ext j
  simp only [mem_levelSet, smul_apply, WithZero.coe_mul]
  constructor
  · intro h
    calc
      X j = ((g⁻¹ : Multiplicative (ZMod r)) : WithZero (Multiplicative (ZMod r))) *
          ((g : WithZero (Multiplicative (ZMod r))) * X j) := by
        rw [← mul_assoc, ← WithZero.coe_mul, inv_mul_cancel, WithZero.coe_one, one_mul]
      _ = ((g⁻¹ : Multiplicative (ZMod r)) : WithZero (Multiplicative (ZMod r))) *
          (ε : WithZero (Multiplicative (ZMod r))) := by rw [h]
  · intro h
    rw [h, ← mul_assoc, ← WithZero.coe_mul, mul_inv_cancel, WithZero.coe_one, one_mul]

/-- Shifted level-set identity `(g • X)^{g ε} = X^ε`. -/
theorem levelSet_smul_mul (g : Multiplicative (ZMod r)) (X : ZpVec r n)
    (ε : Multiplicative (ZMod r)) :
    levelSet (smul g X) (g * ε) = levelSet X ε := by
  simp [levelSet_smul]

/-- Distinct group elements have disjoint level sets in every `X : ZpVec r n`. -/
theorem disjoint_levelSet_of_ne (X : ZpVec r n) {ε₁ ε₂ : Multiplicative (ZMod r)}
    (hne : ε₁ ≠ ε₂) : Disjoint (levelSet X ε₁) (levelSet X ε₂) :=
  Set.disjoint_left.mpr fun _ hj₁ hj₂ ↦
    hne (WithZero.coe_inj.mp ((mem_levelSet.mp hj₁).symm.trans (mem_levelSet.mp hj₂)))

/-- Componentwise nonzero-extension order `X₁ ⊂ X₂` on `ZpVec r n`: every level set `X₁^ε` is
contained in `X₂^ε`. -/
@[expose] def Subvec (X₁ X₂ : ZpVec r n) : Prop :=
  ∀ ε : Multiplicative (ZMod r), levelSet X₁ ε ⊆ levelSet X₂ ε

lemma subvec_def (X₁ X₂ : ZpVec r n) :
    Subvec X₁ X₂ ↔ ∀ ε : Multiplicative (ZMod r), levelSet X₁ ε ⊆ levelSet X₂ ε := Iff.rfl

/-- `Subvec X₁ X₂` holds if and only if `X₂` agrees with `X₁` on every nonzero coordinate of
`X₁`. -/
theorem subvec_iff_forall_ne_zero {X₁ X₂ : ZpVec r n} :
    Subvec X₁ X₂ ↔ ∀ j : Fin n, X₁ j ≠ 0 → X₂ j = X₁ j := by
  rw [subvec_def]
  constructor
  · intro h j hj
    let ε : Multiplicative (ZMod r) := WithZero.unzero hj
    have hj₁ : j ∈ levelSet X₁ ε := mem_levelSet.mpr (WithZero.coe_unzero hj).symm
    exact (mem_levelSet.mp (h ε hj₁)).trans (WithZero.coe_unzero hj)
  · intro h ε j hj
    rw [mem_levelSet] at hj ⊢
    exact (h j (hj ▸ WithZero.coe_ne_zero)).trans hj

/-- Reflexivity of `Subvec`. -/
@[refl]
theorem Subvec.refl (X : ZpVec r n) : Subvec X X :=
  fun _ ↦ Set.Subset.rfl

/-- Transitivity of `Subvec`. -/
theorem Subvec.trans {X₁ X₂ X₃ : ZpVec r n} (h₁₂ : Subvec X₁ X₂) (h₂₃ : Subvec X₂ X₃) :
    Subvec X₁ X₃ :=
  fun ε ↦ (h₁₂ ε).trans (h₂₃ ε)

/-- Antisymmetry of `Subvec`. -/
theorem Subvec.antisymm {X₁ X₂ : ZpVec r n} (h₁₂ : Subvec X₁ X₂) (h₂₁ : Subvec X₂ X₁) :
    X₁ = X₂ := by
  ext j
  by_cases hj₁ : X₁ j = 0
  · by_cases hj₂ : X₂ j = 0
    · exact hj₁.trans hj₂.symm
    · exact ((hj₁ ▸ (subvec_iff_forall_ne_zero.mp h₂₁ j hj₂).symm) |> hj₂).elim
  · exact (subvec_iff_forall_ne_zero.mp h₁₂ j hj₁).symm

@[simp]
theorem zero_subvec (X : ZpVec r n) : Subvec 0 X := by
  simp [subvec_iff_forall_ne_zero]

@[simp]
theorem subvec_zero_iff {X : ZpVec r n} : Subvec X 0 ↔ X = 0 := by
  refine ⟨fun h ↦ Subvec.antisymm h (zero_subvec X), ?_⟩
  rintro rfl
  exact Subvec.refl 0

@[simp]
theorem subvec_smul_iff {g : Multiplicative (ZMod r)} {X₁ X₂ : ZpVec r n} :
    Subvec (smul g X₁) (smul g X₂) ↔ Subvec X₁ X₂ := by
  simp only [subvec_iff_forall_ne_zero, smul_apply, ne_eq, mul_eq_zero, WithZero.coe_ne_zero,
    false_or]
  exact forall₂_congr fun _ _ ↦ mul_right_inj' WithZero.coe_ne_zero

end GroupActionAndLevelSets

section AlternationAndFirstNonzero

variable {r n : ℕ}

/-- A strictly increasing index map `idx : Fin k → Fin n` is an *alternating subsequence* of
`X : ZpVec r n` if every selected coordinate `X (idx i)` is nonzero and consecutive selected
coordinates differ. -/
@[expose] def IsAlternatingSubseq {k : ℕ} (X : ZpVec r n) (idx : Fin k → Fin n) : Prop :=
  StrictMono idx ∧ (∀ i : Fin k, X (idx i) ≠ 0) ∧
    (∀ i : Fin k, ∀ h : i.1 + 1 < k, X (idx i) ≠ X (idx ⟨i.1 + 1, h⟩))

lemma isAlternatingSubseq_def {k : ℕ} (X : ZpVec r n) (idx : Fin k → Fin n) :
    IsAlternatingSubseq X idx ↔
      StrictMono idx ∧ (∀ i : Fin k, X (idx i) ≠ 0) ∧
        (∀ i : Fin k, ∀ h : i.1 + 1 < k, X (idx i) ≠ X (idx ⟨i.1 + 1, h⟩)) :=
  Iff.rfl

/-- Every `Fin 0 → Fin n` map is vacuously an alternating subsequence of length `0`. -/
theorem isAlternatingSubseq_fin_zero (X : ZpVec r n) (idx : Fin 0 → Fin n) :
    IsAlternatingSubseq X idx :=
  ⟨fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩

/-- Alternating subsequences of the zero vector exist only at length `k = 0`. -/
@[simp]
theorem isAlternatingSubseq_zero {k : ℕ} {idx : Fin k → Fin n} :
    IsAlternatingSubseq (0 : ZpVec r n) idx ↔ k = 0 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · rfl
    · exact (h.2.1 ⟨0, hk⟩ rfl).elim
  · rintro rfl
    exact isAlternatingSubseq_fin_zero 0 idx

@[simp]
theorem isAlternatingSubseq_smul_iff {k : ℕ} (g : Multiplicative (ZMod r)) {X : ZpVec r n}
    {idx : Fin k → Fin n} :
    IsAlternatingSubseq (smul g X) idx ↔ IsAlternatingSubseq X idx := by
  simp only [isAlternatingSubseq_def, smul_apply, ne_eq, mul_eq_zero, WithZero.coe_ne_zero,
    false_or]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  exact forall_congr' fun _ ↦ forall_congr' fun _ ↦ not_congr (mul_right_inj' WithZero.coe_ne_zero)

/-- The length `k` of any alternating subsequence of `X : ZpVec r n` is at most `n`. -/
theorem IsAlternatingSubseq.le_n {k : ℕ} {X : ZpVec r n} {idx : Fin k → Fin n}
    (h : IsAlternatingSubseq X idx) : k ≤ n := by
  simpa using Fintype.card_le_of_injective idx h.1.injective

/-- Alternating subsequences transfer upward along `Subvec`. -/
theorem IsAlternatingSubseq.mono_subvec {k : ℕ} {X₁ X₂ : ZpVec r n} {idx : Fin k → Fin n}
    (h : IsAlternatingSubseq X₁ idx) (hsub : Subvec X₁ X₂) :
    IsAlternatingSubseq X₂ idx := by
  have heq : ∀ i : Fin k, X₂ (idx i) = X₁ (idx i) :=
    fun i ↦ subvec_iff_forall_ne_zero.mp hsub (idx i) (h.2.1 i)
  refine ⟨h.1, fun i ↦ heq i ▸ h.2.1 i, fun i hi ↦ ?_⟩
  rw [heq i, heq ⟨i.1 + 1, hi⟩]
  exact h.2.2 i hi

private lemma isAlternatingSubseq_cons {k : ℕ} {X : ZpVec r n} {j : Fin n}
    {idx : Fin k → Fin n} (hj : X j ≠ 0) (hidx : IsAlternatingSubseq X idx)
    (h0 : ∀ hk : 0 < k, j < idx ⟨0, hk⟩ ∧ X j ≠ X (idx ⟨0, hk⟩)) :
    IsAlternatingSubseq X (Fin.cons j idx) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b hab
    rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a', rfl⟩ <;>
      rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b', rfl⟩
    · exact (lt_irrefl _ hab).elim
    · have hk : 0 < k := Nat.zero_lt_of_lt b'.2
      have h0b : (⟨0, hk⟩ : Fin k) ≤ b' := Nat.zero_le b'.1
      simpa using (h0 hk).1.trans_le (hidx.1.monotone h0b)
    · exact (Fin.not_lt_zero _ hab).elim
    · simpa using hidx.1 (Fin.succ_lt_succ_iff.mp hab)
  · intro i
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
    · simpa using hj
    · simpa using hidx.2.1 i'
  · intro i hi
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
    · have hk : 0 < k := by simpa using hi
      have h1 : (⟨(0 : Fin (k + 1)).1 + 1, hi⟩ : Fin (k + 1)) = Fin.succ ⟨0, hk⟩ := by
        ext; simp
      rw [Fin.cons_zero, h1, Fin.cons_succ]
      exact (h0 hk).2
    · have hk' : i'.1 + 1 < k := by simp only [Fin.val_succ] at hi; omega
      have hsucc : (⟨(Fin.succ i').1 + 1, hi⟩ : Fin (k + 1)) = Fin.succ ⟨i'.1 + 1, hk'⟩ := by
        ext; simp
      rw [Fin.cons_succ, hsucc, Fin.cons_succ]
      exact hidx.2.2 i' hk'

/-- The *alternation number* `alt(X)` of a vector `X : ZpVec r n`: the maximum length `k` of an
alternating subsequence of `X` (equal to `0` when `X = 0`). -/
@[expose] noncomputable def alt (X : ZpVec r n) : ℕ :=
  sSup {k : ℕ | ∃ idx : Fin k → Fin n, IsAlternatingSubseq X idx}

lemma alt_def (X : ZpVec r n) :
    alt X = sSup {k : ℕ | ∃ idx : Fin k → Fin n, IsAlternatingSubseq X idx} := rfl

private lemma bddAbove_alternatingLengths (X : ZpVec r n) :
    BddAbove {k : ℕ | ∃ idx : Fin k → Fin n, IsAlternatingSubseq X idx} :=
  ⟨n, fun _ ⟨_, h⟩ ↦ h.le_n⟩

private lemma nonempty_alternatingLengths (X : ZpVec r n) :
    {k : ℕ | ∃ idx : Fin k → Fin n, IsAlternatingSubseq X idx}.Nonempty :=
  ⟨0, Fin.elim0, isAlternatingSubseq_fin_zero X Fin.elim0⟩

/-- Every alternating subsequence of `X` has length at most `alt X`. -/
theorem le_alt_of_isAlternatingSubseq {k : ℕ} {X : ZpVec r n} {idx : Fin k → Fin n}
    (h : IsAlternatingSubseq X idx) : k ≤ alt X :=
  le_csSup (bddAbove_alternatingLengths X) ⟨idx, h⟩

@[simp]
theorem alt_zero : alt (0 : ZpVec r n) = 0 :=
  le_antisymm
    (csSup_le (nonempty_alternatingLengths 0) fun _ ⟨_, h⟩ ↦ (isAlternatingSubseq_zero.mp h).le)
    (Nat.zero_le _)

/-- The alternation number `alt X` of any `X : ZpVec r n` is at most `n`. -/
theorem alt_le (X : ZpVec r n) : alt X ≤ n :=
  csSup_le (nonempty_alternatingLengths X) fun _ ⟨_, h⟩ ↦ h.le_n

/-- The alternation number `alt X` is at most the number of nonzero coordinates of `X`. -/
theorem alt_le_ncard_support (X : ZpVec r n) : alt X ≤ {j : Fin n | X j ≠ 0}.ncard := by
  refine csSup_le (nonempty_alternatingLengths X) ?_
  rintro k ⟨idx, h⟩
  have hsub : Set.range idx ⊆ {j : Fin n | X j ≠ 0} := by
    rintro _ ⟨i, rfl⟩
    exact h.2.1 i
  calc
    k = Nat.card (Fin k) := (Nat.card_fin k).symm
    _ = (Set.range idx).ncard := (Set.ncard_range_of_injective h.1.injective).symm
    _ ≤ {j : Fin n | X j ≠ 0}.ncard := Set.ncard_le_ncard hsub (Set.toFinite _)

/-- Every nonzero vector `X : ZpVec r n` has alternation number at least `1`. -/
theorem one_le_alt_of_ne_zero {X : ZpVec r n} (hX : X ≠ 0) : 1 ≤ alt X := by
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hX
  exact le_alt_of_isAlternatingSubseq (idx := fun _ : Fin 1 ↦ j₀)
    ⟨Subsingleton.strictMono _, fun _ ↦ hj₀, fun i hi ↦ by omega⟩

/-- There exists an alternating subsequence of `X` of length `alt X`. -/
theorem exists_isAlternatingSubseq_alt (X : ZpVec r n) :
    ∃ idx : Fin (alt X) → Fin n, IsAlternatingSubseq X idx :=
  Nat.sSup_mem (nonempty_alternatingLengths X) (bddAbove_alternatingLengths X)

@[simp]
theorem alt_smul (g : Multiplicative (ZMod r)) (X : ZpVec r n) :
    alt (smul g X) = alt X := by
  simp only [alt_def, isAlternatingSubseq_smul_iff]

@[simp]
theorem alt_eq_zero_iff {X : ZpVec r n} : alt X = 0 ↔ X = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ alt_zero⟩
  by_contra hne
  have h1 := one_le_alt_of_ne_zero hne
  omega

/-- Monotonicity of `alt` with respect to `Subvec`. -/
theorem Subvec.alt_le {X₁ X₂ : ZpVec r n} (h : Subvec X₁ X₂) : alt X₁ ≤ alt X₂ := by
  obtain ⟨idx, hidx⟩ := exists_isAlternatingSubseq_alt X₁
  exact le_alt_of_isAlternatingSubseq (hidx.mono_subvec h)

/-- The least index `j : Fin n` at which a nonzero vector `X : {X : ZpVec r n // X ≠ 0}` is
nonzero. -/
@[expose] noncomputable def firstNonzeroIdx (X : {X : ZpVec r n // X ≠ 0}) : Fin n := by
  classical
  exact (Finset.univ.filter fun j : Fin n ↦ X.1 j ≠ 0).min' (by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp X.2
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩)

lemma firstNonzeroIdx_def (X : {X : ZpVec r n // X ≠ 0}) :
    firstNonzeroIdx X = by
      classical
      exact (Finset.univ.filter fun j : Fin n ↦ X.1 j ≠ 0).min' (by
        obtain ⟨j, hj⟩ := Function.ne_iff.mp X.2
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩) := rfl

/-- The coordinate of `X` at `firstNonzeroIdx X` is nonzero. -/
theorem apply_firstNonzeroIdx_ne_zero (X : {X : ZpVec r n // X ≠ 0}) :
    X.1 (firstNonzeroIdx X) ≠ 0 := by
  classical
  have hmem := Finset.min'_mem (Finset.univ.filter fun j : Fin n ↦ X.1 j ≠ 0) (by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp X.2
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩)
  exact (Finset.mem_filter.mp hmem).2

/-- Minimality of `firstNonzeroIdx X` among nonzero coordinates of `X`. -/
theorem firstNonzeroIdx_le (X : {X : ZpVec r n // X ≠ 0}) {j : Fin n} (hj : X.1 j ≠ 0) :
    firstNonzeroIdx X ≤ j := by
  classical
  exact Finset.min'_le _ j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)

/-- Every coordinate strictly preceding `firstNonzeroIdx X` is `0`. -/
theorem eq_zero_of_lt_firstNonzeroIdx (X : {X : ZpVec r n // X ≠ 0}) {j : Fin n}
    (hj : j < firstNonzeroIdx X) : X.1 j = 0 := by
  by_contra hne
  exact not_le_of_gt hj (firstNonzeroIdx_le X hne)

@[simp]
theorem firstNonzeroIdx_smulNonzero (g : Multiplicative (ZMod r))
    (X : {X : ZpVec r n // X ≠ 0}) :
    firstNonzeroIdx (smulNonzero g X) = firstNonzeroIdx X := by
  refine le_antisymm ?_ ?_
  · refine firstNonzeroIdx_le _ ?_
    rw [val_smulNonzero, smul_apply]
    exact mul_ne_zero WithZero.coe_ne_zero (apply_firstNonzeroIdx_ne_zero X)
  · refine firstNonzeroIdx_le _ ?_
    have hne := apply_firstNonzeroIdx_ne_zero (smulNonzero g X)
    rw [val_smulNonzero, smul_apply] at hne
    exact right_ne_zero_of_mul hne

/-- The value in `Multiplicative (ZMod r)` of the first nonzero coordinate of
`X : {X : ZpVec r n // X ≠ 0}`. -/
@[expose] noncomputable def firstNonzeroVal (X : {X : ZpVec r n // X ≠ 0}) :
    Multiplicative (ZMod r) :=
  WithZero.unzero (apply_firstNonzeroIdx_ne_zero X)

lemma firstNonzeroVal_def (X : {X : ZpVec r n // X ≠ 0}) :
    firstNonzeroVal X = WithZero.unzero (apply_firstNonzeroIdx_ne_zero X) := rfl

@[simp]
theorem coe_firstNonzeroVal (X : {X : ZpVec r n // X ≠ 0}) :
    ((firstNonzeroVal X : Multiplicative (ZMod r)) : WithZero (Multiplicative (ZMod r))) =
      X.1 (firstNonzeroIdx X) :=
  WithZero.coe_unzero (apply_firstNonzeroIdx_ne_zero X)

/-- Equivariance of `firstNonzeroVal` under the `Multiplicative (ZMod r)`-action. -/
@[simp]
theorem firstNonzeroVal_smulNonzero (g : Multiplicative (ZMod r))
    (X : {X : ZpVec r n // X ≠ 0}) :
    firstNonzeroVal (smulNonzero g X) = g * firstNonzeroVal X := by
  apply WithZero.coe_inj.mp
  rw [WithZero.coe_mul, coe_firstNonzeroVal, firstNonzeroIdx_smulNonzero, val_smulNonzero,
    smul_apply, coe_firstNonzeroVal]

private lemma apply_zero_eq_firstNonzero_of_isAlternatingSubseq_of_eq_alt {k : ℕ}
    (X : {X : ZpVec r n // X ≠ 0}) {idx : Fin k → Fin n} (hidx : IsAlternatingSubseq X.1 idx)
    (hk_eq : k = alt X.1) (hk : 0 < k) :
    X.1 (idx ⟨0, hk⟩) = X.1 (firstNonzeroIdx X) := by
  by_contra hne
  have hle : firstNonzeroIdx X ≤ idx ⟨0, hk⟩ := firstNonzeroIdx_le X (hidx.2.1 ⟨0, hk⟩)
  have hlt : firstNonzeroIdx X < idx ⟨0, hk⟩ :=
    lt_of_le_of_ne hle fun heq ↦ hne (congrArg X.1 heq.symm)
  have hcons : IsAlternatingSubseq X.1 (Fin.cons (firstNonzeroIdx X) idx) :=
    isAlternatingSubseq_cons (apply_firstNonzeroIdx_ne_zero X) hidx
      fun _ ↦ ⟨hlt, Ne.symm hne⟩
  have hle_alt : k + 1 ≤ alt X.1 := le_alt_of_isAlternatingSubseq hcons
  omega

/-- **First-nonzero stability along `Subvec` at equal alternation number.** If `Subvec X₁.1 X₂.1`
and `alt X₁.1 = alt X₂.1` for nonzero vectors `X₁, X₂`, then
`firstNonzeroVal X₁ = firstNonzeroVal X₂`. -/
theorem firstNonzeroVal_eq_of_subvec_of_alt_eq {X₁ X₂ : {X : ZpVec r n // X ≠ 0}}
    (hsub : Subvec X₁.1 X₂.1) (halt : alt X₁.1 = alt X₂.1) :
    firstNonzeroVal X₁ = firstNonzeroVal X₂ := by
  obtain ⟨idx, hidx₁⟩ := exists_isAlternatingSubseq_alt X₁.1
  have hk : 0 < alt X₁.1 := one_le_alt_of_ne_zero X₁.2
  have h₁ := apply_zero_eq_firstNonzero_of_isAlternatingSubseq_of_eq_alt X₁ hidx₁ rfl hk
  have h₂ := apply_zero_eq_firstNonzero_of_isAlternatingSubseq_of_eq_alt X₂
    (hidx₁.mono_subvec hsub) halt hk
  have hmid : X₂.1 (idx ⟨0, hk⟩) = X₁.1 (idx ⟨0, hk⟩) :=
    subvec_iff_forall_ne_zero.mp hsub (idx ⟨0, hk⟩) (hidx₁.2.1 ⟨0, hk⟩)
  apply WithZero.coe_inj.mp
  rw [coe_firstNonzeroVal, coe_firstNonzeroVal, ← h₁, ← h₂, hmid]

private lemma ite_nat_le_one (c k : ℕ) : (if c ≤ k then 1 else 0) ≤ 1 := by
  split_ifs <;> omega

private lemma ite_nat_mono (c : ℕ) {a b : ℕ} (h : a ≤ b) :
    (if c ≤ a then 1 else 0) ≤ (if c ≤ b then 1 else 0) := by
  split_ifs <;> omega

private def paperExampleBlock (j : Fin 14) : Fin 6 :=
  ⟨(if 4 ≤ j.1 then 1 else 0) + (if 6 ≤ j.1 then 1 else 0) + (if 8 ≤ j.1 then 1 else 0) +
    (if 9 ≤ j.1 then 1 else 0) + (if 12 ≤ j.1 then 1 else 0), by
    have := ite_nat_le_one 4 j.1; have := ite_nat_le_one 6 j.1
    have := ite_nat_le_one 8 j.1; have := ite_nat_le_one 9 j.1
    have := ite_nat_le_one 12 j.1; omega⟩

private lemma paperExampleBlock_monotone : Monotone paperExampleBlock := by
  intro a b hab
  change (paperExampleBlock a).1 ≤ (paperExampleBlock b).1
  simp only [paperExampleBlock]
  have := ite_nat_mono 4 hab; have := ite_nat_mono 6 hab
  have := ite_nat_mono 8 hab; have := ite_nat_mono 9 hab
  have := ite_nat_mono 12 hab; omega

private def paperExampleBlockVal : Fin 6 → WithZero (Multiplicative (ZMod 3)) :=
  let ω : Multiplicative (ZMod 3) := Multiplicative.ofAdd (1 : ZMod 3)
  fun
    | 0 => ((ω ^ 2 : Multiplicative (ZMod 3)) : WithZero (Multiplicative (ZMod 3)))
    | 1 => ((ω : Multiplicative (ZMod 3)) : WithZero (Multiplicative (ZMod 3)))
    | 2 => ((ω ^ 3 : Multiplicative (ZMod 3)) : WithZero (Multiplicative (ZMod 3)))
    | 3 => ((ω ^ 2 : Multiplicative (ZMod 3)) : WithZero (Multiplicative (ZMod 3)))
    | 4 => ((ω ^ 3 : Multiplicative (ZMod 3)) : WithZero (Multiplicative (ZMod 3)))
    | 5 => ((ω : Multiplicative (ZMod 3)) : WithZero (Multiplicative (ZMod 3)))

/-- The concrete vector `(ω², 0, 0, ω², ω, 0, ω³, 0, ω², ω³, 0, ω³, ω, 0) ∈ (ℤ_3 ∪ {0})^14`
with generator `ω = Multiplicative.ofAdd (1 : ZMod 3)`. -/
@[expose] def paperExampleVec : ZpVec 3 14 :=
  let ω : Multiplicative (ZMod 3) := Multiplicative.ofAdd (1 : ZMod 3)
  fun
    | 0 => ((ω ^ 2 : Multiplicative (ZMod 3)) : WithZero (Multiplicative (ZMod 3)))
    | 1 => 0
    | 2 => 0
    | 3 => ((ω ^ 2 : Multiplicative (ZMod 3)) : WithZero (Multiplicative (ZMod 3)))
    | 4 => ((ω : Multiplicative (ZMod 3)) : WithZero (Multiplicative (ZMod 3)))
    | 5 => 0
    | 6 => ((ω ^ 3 : Multiplicative (ZMod 3)) : WithZero (Multiplicative (ZMod 3)))
    | 7 => 0
    | 8 => ((ω ^ 2 : Multiplicative (ZMod 3)) : WithZero (Multiplicative (ZMod 3)))
    | 9 => ((ω ^ 3 : Multiplicative (ZMod 3)) : WithZero (Multiplicative (ZMod 3)))
    | 10 => 0
    | 11 => ((ω ^ 3 : Multiplicative (ZMod 3)) : WithZero (Multiplicative (ZMod 3)))
    | 12 => ((ω : Multiplicative (ZMod 3)) : WithZero (Multiplicative (ZMod 3)))
    | 13 => 0

lemma paperExampleVec_def :
    paperExampleVec =
      let ω : Multiplicative (ZMod 3) := Multiplicative.ofAdd (1 : ZMod 3)
      fun
        | 0 => ((ω ^ 2 : Multiplicative (ZMod 3)) : WithZero (Multiplicative (ZMod 3)))
        | 1 => 0
        | 2 => 0
        | 3 => ((ω ^ 2 : Multiplicative (ZMod 3)) : WithZero (Multiplicative (ZMod 3)))
        | 4 => ((ω : Multiplicative (ZMod 3)) : WithZero (Multiplicative (ZMod 3)))
        | 5 => 0
        | 6 => ((ω ^ 3 : Multiplicative (ZMod 3)) : WithZero (Multiplicative (ZMod 3)))
        | 7 => 0
        | 8 => ((ω ^ 2 : Multiplicative (ZMod 3)) : WithZero (Multiplicative (ZMod 3)))
        | 9 => ((ω ^ 3 : Multiplicative (ZMod 3)) : WithZero (Multiplicative (ZMod 3)))
        | 10 => 0
        | 11 => ((ω ^ 3 : Multiplicative (ZMod 3)) : WithZero (Multiplicative (ZMod 3)))
        | 12 => ((ω : Multiplicative (ZMod 3)) : WithZero (Multiplicative (ZMod 3)))
        | 13 => 0 := rfl

/-- The concrete benchmark vector
`paperExampleVec = (ω², 0, 0, ω², ω, 0, ω³, 0, ω², ω³, 0, ω³, ω, 0)` has alternation
number `6`. -/
theorem alt_paperExampleVec : alt paperExampleVec = 6 := by
  refine le_antisymm ?_ ?_
  · refine csSup_le (nonempty_alternatingLengths paperExampleVec) ?_
    rintro k ⟨idx, hmono, hnz, halt⟩
    have hval_eq : ∀ j : Fin 14, paperExampleVec j ≠ 0 →
        paperExampleVec j = paperExampleBlockVal (paperExampleBlock j) := by
      intro j hj
      fin_cases j <;> first
        | exact (hj rfl).elim
        | rfl
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact Nat.zero_le 6
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
      have hstrict : StrictMono (paperExampleBlock ∘ idx) := by
        refine Fin.strictMono_iff_lt_succ.mpr fun i ↦ ?_
        have hi : (i.castSucc : Fin (m + 1)).1 + 1 < m + 1 := by simp
        have hle : paperExampleBlock (idx i.castSucc) ≤ paperExampleBlock (idx i.succ) :=
          paperExampleBlock_monotone (hmono (Fin.castSucc_lt_succ (i := i))).le
        refine lt_of_le_of_ne hle fun heq ↦ ?_
        have h₁ := hval_eq (idx i.castSucc) (hnz i.castSucc)
        have h₂ := hval_eq (idx i.succ) (hnz i.succ)
        exact halt i.castSucc hi (h₁.trans ((congrArg paperExampleBlockVal heq).trans h₂.symm))
      simpa using Fintype.card_le_of_injective (paperExampleBlock ∘ idx) hstrict.injective
  · let idx : Fin 6 → Fin 14 := fun | 0 => 0 | 1 => 4 | 2 => 6 | 3 => 8 | 4 => 9 | 5 => 12
    let ω : Multiplicative (ZMod 3) := Multiplicative.ofAdd (1 : ZMod 3)
    have hω : ω ^ 2 ≠ ω ∧ ω ≠ ω ^ 3 ∧ ω ^ 3 ≠ ω ^ 2 := by
      refine ⟨?_, ?_, ?_⟩ <;> intro h <;>
        have hv := congrArg (fun x : Multiplicative (ZMod 3) ↦ (Multiplicative.toAdd x).val) h <;>
        simp [ω, pow_succ, pow_zero, toAdd_mul, ZMod.val_add, ZMod.val_one] at hv
    let coeWZ : Multiplicative (ZMod 3) → WithZero (Multiplicative (ZMod 3)) := WithZero.coe
    refine le_alt_of_isAlternatingSubseq (idx := idx) ⟨?_, ?_, ?_⟩
    · exact Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i <;> simp [idx, Fin.lt_def]
    · intro i
      fin_cases i <;> exact WithZero.coe_ne_zero
    · intro i hi
      fin_cases i
      · change coeWZ (ω ^ 2) ≠ coeWZ ω
        exact fun h ↦ hω.1 (WithZero.coe_inj.mp h)
      · change coeWZ ω ≠ coeWZ (ω ^ 3)
        exact fun h ↦ hω.2.1 (WithZero.coe_inj.mp h)
      · change coeWZ (ω ^ 3) ≠ coeWZ (ω ^ 2)
        exact fun h ↦ hω.2.2 (WithZero.coe_inj.mp h)
      · change coeWZ (ω ^ 2) ≠ coeWZ (ω ^ 3)
        exact fun h ↦ hω.2.2.symm (WithZero.coe_inj.mp h)
      · change coeWZ (ω ^ 3) ≠ coeWZ ω
        exact fun h ↦ hω.2.1.symm (WithZero.coe_inj.mp h)
      · simp at hi

end AlternationAndFirstNonzero

end ZpVec

end Papers.arxiv_2101_04701

end

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adel Alahmadi, Krishna Gopal Benerjee,
   Sourav Deb, Manish K Gupta, "DNA Codes over the Ring $\mathbb{Z}_4 + w\mathbb{Z}_4$",
   arXiv:2110.09089 (v1), https://arxiv.org/abs/2110.09089. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.InformationTheory.Hamming
public import Papers.arxiv_2110_09089.RingStructure

import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

/-!
# Generalized Gau Map, Generalized Gau Distance, and DNA Isometry

Formalization of the DNA nucleotide alphabet $\Sigma_{DNA} = \{A, G, C, T\}$, Watson–Crick
complement and strand reversal operations, exact enumeration of Generalized Gau Maps
(`2^{11} = 2048` maps per $\lambda \in \{2, 2w, 2+2w\}$), Matrix $\mathscr{M}$, Generalized Gau
distance `gauDist` with metric axioms and Hamming isometry, and algebraic reverse and complement
characterizations for $\mathcal{R}_\theta$-linear codes (`arXiv:2110.09089v1`, under standard
Lean axioms).

## Main declarations

* `Papers.arxiv_2110_09089.DnaBase`: inductive type $\{A, G, C, T\}$.
* `Papers.arxiv_2110_09089.DnaBase.complement`, `Papers.arxiv_2110_09089.revWord`,
  `Papers.arxiv_2110_09089.compWord`, `Papers.arxiv_2110_09089.rcWord`: DNA strand operations.
* `Papers.arxiv_2110_09089.IsValidGauTuple`, `Papers.arxiv_2110_09089.IsGeneralizedGauMap`,
  `Papers.arxiv_2110_09089.natCard_isGeneralizedGauMap`: exact enumeration (`2^{11} = 2048`)
  of Generalized Gau Maps `φ : RingTheta θ → DnaBase × DnaBase` for each
  $\lambda \in \{2, 2w, 2+2w\}$.
* `Papers.arxiv_2110_09089.gauMatrix`, `Papers.arxiv_2110_09089.gauPair`,
  `Papers.arxiv_2110_09089.gauVec`: Matrix $\mathscr{M}$ and the Generalized Gau Map
  $\phi : \mathcal{R}_\theta^n \to \Sigma_{DNA}^{2n}$, together with matrix-induced generalized
  maps `gauPairOfMatrix` and `gauVecOfMatrix`.
* `Papers.arxiv_2110_09089.gauDist`, `Papers.arxiv_2110_09089.gauVecDist`: Generalized Gau
  distance on `RingTheta θ` and `Fin n → RingTheta θ`.
* `Papers.arxiv_2110_09089.hammingDist_gauVec`: Hamming isometry
  `hammingDist (gauVec θ x) (gauVec θ y) = gauVecDist θ x y`.
* `Papers.arxiv_2110_09089.isReversibleDnaCode_rowSpanCode_iff`,
  `Papers.arxiv_2110_09089.isComplementDnaCode_linearCode_iff`,
  `Papers.arxiv_2110_09089.isComplementDnaCode_gauVecOfMatrix_iff`: algebraic row/constant-word
  characterizations of reverse and complement closure.

## Source correspondence

* `main.tex` (Section 3, Conditions 1–3, Table 2, Remark 1, Note 1, Matrix $\mathscr{M}$
  Eq. (4), Theorem 2, Remarks 2–7, Lemmas 1–3, lines 250–483).

## Formalization notes

* Condition 3 (line 264) misprints `3x = x + \lambda` where `3x \neq x + \lambda` is required;
  Table 2 (lines 269–295) exchanges `CT ↔ TC` on `{3+2w, 1+2w}` and `GT ↔ TG` on `{2+3w, 2+w}`
  relative to Matrix $\mathscr{M}$ (formalized with counterexamples in `Errata.lean`).
-/

public section

namespace Papers.arxiv_2110_09089

open Matrix TauCeti

/-! ### DNA Alphabet and Strand Operations -/

/-- The four DNA nucleotide bases $A, G, C, T$. -/
inductive DnaBase : Type
  | A | G | C | T
  deriving DecidableEq

namespace DnaBase

/-- Indexing `DnaBase` by `Fin 4` matching Matrix $\mathscr{M}$ order `(A, G, C, T)`. -/
@[expose] def ofFin4 : Fin 4 → DnaBase
  | 0 => A
  | 1 => G
  | 2 => C
  | 3 => T

/-- Inverse index `DnaBase → Fin 4` sending `(A, G, C, T)` to `(0, 1, 2, 3)`. -/
@[expose] def toFin4 : DnaBase → Fin 4
  | A => 0
  | G => 1
  | C => 2
  | T => 3

@[simp] theorem ofFin4_toFin4 (b : DnaBase) : ofFin4 (toFin4 b) = b := by
  cases b <;> rfl

@[simp] theorem toFin4_ofFin4 (i : Fin 4) : toFin4 (ofFin4 i) = i := by
  rcases i with ⟨i, hi⟩
  interval_cases i <;> rfl

/-- Equivalence `DnaBase ≃ Fin 4`. -/
@[expose] def equivFin4 : DnaBase ≃ Fin 4 where
  toFun := toFin4
  invFun := ofFin4
  left_inv := ofFin4_toFin4
  right_inv := toFin4_ofFin4

/-- Canonical `Fintype` instance on `DnaBase` via `equivFin4`. -/
instance instFintypeDnaBase : Fintype DnaBase :=
  Fintype.ofEquiv (Fin 4) equivFin4.symm

/-- `|DnaBase| = 4`. -/
@[simp] theorem card_eq : Fintype.card DnaBase = 4 := by
  rw [Fintype.card_congr equivFin4, Fintype.card_fin]

/-- Watson–Crick complement: $A^c = T$, $G^c = C$, $C^c = G$, $T^c = A$. -/
@[expose] def complement : DnaBase → DnaBase
  | A => T
  | G => C
  | C => G
  | T => A

@[simp] theorem complement_A : complement A = T := rfl
@[simp] theorem complement_G : complement G = C := rfl
@[simp] theorem complement_C : complement C = G := rfl
@[simp] theorem complement_T : complement T = A := rfl

/-- Complement is an involution: `(b.complement).complement = b`. -/
@[simp] theorem complement_complement (b : DnaBase) : b.complement.complement = b := by
  cases b <;> rfl

/-- Complement is injective. -/
theorem complement_injective : Function.Injective complement := by
  intro a b h
  cases a <;> cases b <;> simp_all

@[simp] theorem complement_inj {a b : DnaBase} : a.complement = b.complement ↔ a = b :=
  complement_injective.eq_iff

/-- Complement has no fixed points. -/
@[simp] theorem complement_ne (b : DnaBase) : b.complement ≠ b := by
  cases b <;> decide

@[simp] theorem toFin4_complement (b : DnaBase) :
    toFin4 b.complement = 3 - toFin4 b := by
  cases b <;> rfl

@[simp] theorem ofFin4_three_sub (i : Fin 4) :
    ofFin4 (3 - i) = (ofFin4 i).complement := by
  rcases i with ⟨i, hi⟩
  interval_cases i <;> rfl

end DnaBase

/-- Reverse of a finite-length word `Fin n → α`. -/
@[expose] def revWord {α : Type*} {n : ℕ} (x : Fin n → α) : Fin n → α :=
  fun i ↦ x (Fin.rev i)

@[simp] theorem revWord_apply {α : Type*} {n : ℕ} (x : Fin n → α) (i : Fin n) :
    revWord x i = x (Fin.rev i) := rfl

@[simp] theorem revWord_revWord {α : Type*} {n : ℕ} (x : Fin n → α) :
    revWord (revWord x) = x := by
  ext i
  simp

theorem revWord_injective {α : Type*} {n : ℕ} :
    Function.Injective (revWord (α := α) (n := n)) :=
  Function.LeftInverse.injective revWord_revWord

@[simp] theorem revWord_inj {α : Type*} {n : ℕ} {x y : Fin n → α} :
    revWord x = revWord y ↔ x = y :=
  revWord_injective.eq_iff

@[simp] theorem revWord_add {R : Type*} [Add R] {n : ℕ} (x y : Fin n → R) :
    revWord (x + y) = revWord x + revWord y := rfl

@[simp] theorem revWord_smul {R S : Type*} [SMul R S] {n : ℕ} (c : R) (x : Fin n → S) :
    revWord (c • x) = c • revWord x := rfl

@[simp] theorem revWord_zero {R : Type*} [Zero R] {n : ℕ} :
    revWord (0 : Fin n → R) = 0 := rfl

@[simp] theorem revWord_sum {R : Type*} [AddCommMonoid R] {ι : Type*} {n : ℕ}
    (s : Finset ι) (f : ι → Fin n → R) :
    revWord (∑ i ∈ s, f i) = ∑ i ∈ s, revWord (f i) := by
  ext j
  simp

/-- Coordinatewise Watson–Crick complement of a DNA string. -/
@[expose] def compWord {n : ℕ} (x : Fin n → DnaBase) : Fin n → DnaBase :=
  fun i ↦ (x i).complement

@[simp] theorem compWord_apply {n : ℕ} (x : Fin n → DnaBase) (i : Fin n) :
    compWord x i = (x i).complement := rfl

@[simp] theorem compWord_compWord {n : ℕ} (x : Fin n → DnaBase) :
    compWord (compWord x) = x := by
  ext i
  simp

theorem compWord_injective {n : ℕ} : Function.Injective (compWord (n := n)) :=
  Function.LeftInverse.injective compWord_compWord

@[simp] theorem compWord_inj {n : ℕ} {x y : Fin n → DnaBase} :
    compWord x = compWord y ↔ x = y :=
  compWord_injective.eq_iff

/-- Reverse-complement of a DNA string: $\mathbf{x}^{rc} = (x_n^c, \dots, x_1^c)$. -/
@[expose] def rcWord {n : ℕ} (x : Fin n → DnaBase) : Fin n → DnaBase :=
  fun i ↦ (x (Fin.rev i)).complement

@[simp] theorem rcWord_apply {n : ℕ} (x : Fin n → DnaBase) (i : Fin n) :
    rcWord x i = (x (Fin.rev i)).complement := rfl

theorem rcWord_eq_compWord_revWord {n : ℕ} (x : Fin n → DnaBase) :
    rcWord x = compWord (revWord x) := rfl

theorem rcWord_eq_revWord_compWord {n : ℕ} (x : Fin n → DnaBase) :
    rcWord x = revWord (compWord x) := rfl

@[simp] theorem rcWord_rcWord {n : ℕ} (x : Fin n → DnaBase) :
    rcWord (rcWord x) = x := by
  ext i
  simp

/-- A DNA code `C ⊆ Fin n → DnaBase` is reversible if `x ∈ C → revWord x ∈ C`. -/
@[expose] def IsReversibleDnaCode {n : ℕ} (C : Set (Fin n → DnaBase)) : Prop :=
  ∀ x ∈ C, revWord x ∈ C

/-- A DNA code `C ⊆ Fin n → DnaBase` is complement if `x ∈ C → compWord x ∈ C`. -/
@[expose] def IsComplementDnaCode {n : ℕ} (C : Set (Fin n → DnaBase)) : Prop :=
  ∀ x ∈ C, compWord x ∈ C

/-- A DNA code `C ⊆ Fin n → DnaBase` is reversible-complement if `x ∈ C → rcWord x ∈ C`. -/
@[expose] def IsReversibleComplementDnaCode {n : ℕ} (C : Set (Fin n → DnaBase)) : Prop :=
  ∀ x ∈ C, rcWord x ∈ C

theorem isReversibleDnaCode_def {n : ℕ} (C : Set (Fin n → DnaBase)) :
    IsReversibleDnaCode C ↔ ∀ x ∈ C, revWord x ∈ C := Iff.rfl

theorem isComplementDnaCode_def {n : ℕ} (C : Set (Fin n → DnaBase)) :
    IsComplementDnaCode C ↔ ∀ x ∈ C, compWord x ∈ C := Iff.rfl

theorem isReversibleComplementDnaCode_def {n : ℕ} (C : Set (Fin n → DnaBase)) :
    IsReversibleComplementDnaCode C ↔ ∀ x ∈ C, rcWord x ∈ C := Iff.rfl

/-- If a DNA code is reversible and complement, then it is reversible-complement. -/
theorem isReversibleComplementDnaCode_of_reversible_of_complement {n : ℕ}
    {C : Set (Fin n → DnaBase)} (hrev : IsReversibleDnaCode C) (hcomp : IsComplementDnaCode C) :
    IsReversibleComplementDnaCode C := by
  intro x hx
  exact hcomp (revWord x) (hrev x hx)

/-! ### Generalized Gau Matrix $\mathscr{M}$ and Enumeration ($2^{11}$) -/

/-- Valid Generalized Gau Map shift parameter set `{2, 2w, 2+2w}` in coordinates. -/
@[expose] def gauLamSet : Finset (ZMod 4 × ZMod 4) :=
  {(2, 0), (0, 2), (2, 2)}

/-- The 6-parameter restriction predicate (with `3 • x ≠ x + lam` on `a₁₂, a₁₃`) for a
Generalized Gau Map with shift parameter `lam`. -/
@[expose] def IsValidGauTuple (lam : ZMod 4 × ZMod 4)
    (a₁₁ a₂₂ a₁₄ a₂₃ a₁₂ a₁₃ : ZMod 4 × ZMod 4) : Prop :=
  2 • a₁₁ = 0 ∧ 2 • a₂₂ = 0 ∧ a₁₁ ≠ a₂₂ ∧ a₁₁ ≠ a₂₂ + lam ∧
  3 • a₁₄ = a₁₄ + lam ∧ 3 • a₂₃ = a₂₃ + lam ∧ a₁₄ ≠ a₂₃ ∧ a₁₄ ≠ a₂₃ + lam ∧
  a₁₂ ≠ 3 • a₁₂ ∧ 3 • a₁₂ ≠ a₁₂ + lam ∧
  a₁₃ ≠ 3 • a₁₃ ∧ 3 • a₁₃ ≠ a₁₃ + lam ∧
  a₁₂ ≠ a₁₃ ∧ a₁₂ ≠ a₁₃ + lam ∧ a₁₂ ≠ 3 • a₁₃ ∧ a₁₂ ≠ 3 • a₁₃ + lam

/-- The `4 × 4` matrix $\mathscr{M}(i, j)$ in `ZMod 4 × ZMod 4` built from parameters
`(lam, a₁₁, a₂₂, a₁₄, a₂₃, a₁₂, a₁₃)`. -/
@[expose] def gauMatrixOfTuple (lam a₁₁ a₂₂ a₁₄ a₂₃ a₁₂ a₁₃ : ZMod 4 × ZMod 4) :
    Fin 4 → Fin 4 → ZMod 4 × ZMod 4
  | 0, 0 => a₁₁
  | 0, 1 => a₁₂
  | 0, 2 => a₁₃
  | 0, 3 => a₁₄
  | 1, 0 => 3 • a₁₂
  | 1, 1 => a₂₂
  | 1, 2 => a₂₃
  | 1, 3 => 3 • a₁₃ + lam
  | 2, 0 => 3 • a₁₃
  | 2, 1 => 3 • a₂₃
  | 2, 2 => a₂₂ + lam
  | 2, 3 => 3 • a₁₂ + lam
  | 3, 0 => 3 • a₁₄
  | 3, 1 => a₁₃ + lam
  | 3, 2 => a₁₂ + lam
  | 3, 3 => a₁₁ + lam

/-- Reversal of a pair of DNA bases `(b₀, b₁) ↦ (b₁, b₀)`. -/
@[expose] def revDnaPair (p : DnaBase × DnaBase) : DnaBase × DnaBase := (p.2, p.1)

/-- Complement of a pair of DNA bases `(b₀, b₁) ↦ (b₀^c, b₁^c)`. -/
@[expose] def compDnaPair (p : DnaBase × DnaBase) : DnaBase × DnaBase :=
  (p.1.complement, p.2.complement)

/-- Pair-diagonal valid choices `(a₁₁, a₂₂)` for a given `lam`. -/
@[expose] def gauDiagPairs (lam : ZMod 4 × ZMod 4) :
    Finset ((ZMod 4 × ZMod 4) × (ZMod 4 × ZMod 4)) :=
  let diag := Finset.univ.filter fun x : ZMod 4 × ZMod 4 ↦ 2 • x = 0
  (diag ×ˢ diag).filter fun p ↦ p.1 ≠ p.2 ∧ p.1 ≠ p.2 + lam

/-- Pair-antidiagonal valid choices `(a₁₄, a₂₃)` for a given `lam`. -/
@[expose] def gauAntiPairs (lam : ZMod 4 × ZMod 4) :
    Finset ((ZMod 4 × ZMod 4) × (ZMod 4 × ZMod 4)) :=
  let anti := Finset.univ.filter fun x : ZMod 4 × ZMod 4 ↦ 3 • x = x + lam
  (anti ×ˢ anti).filter fun p ↦ p.1 ≠ p.2 ∧ p.1 ≠ p.2 + lam

/-- Pair-off-diagonal valid choices `(a₁₂, a₁₃)` for a given `lam`. -/
@[expose] def gauOffPairs (lam : ZMod 4 × ZMod 4) :
    Finset ((ZMod 4 × ZMod 4) × (ZMod 4 × ZMod 4)) :=
  let off := Finset.univ.filter fun x : ZMod 4 × ZMod 4 ↦ x ≠ 3 • x ∧ 3 • x ≠ x + lam
  (off ×ˢ off).filter fun p ↦
    p.1 ≠ p.2 ∧ p.1 ≠ p.2 + lam ∧ p.1 ≠ 3 • p.2 ∧ p.1 ≠ 3 • p.2 + lam

@[simp] theorem card_gauDiagPairs {lam : ZMod 4 × ZMod 4} (hlam : lam ∈ gauLamSet) :
    (gauDiagPairs lam).card = 8 := by
  have h : ∀ l ∈ gauLamSet, (gauDiagPairs l).card = 8 := by decide
  exact h lam hlam

@[simp] theorem card_gauAntiPairs {lam : ZMod 4 × ZMod 4} (hlam : lam ∈ gauLamSet) :
    (gauAntiPairs lam).card = 8 := by
  have h : ∀ l ∈ gauLamSet, (gauAntiPairs l).card = 8 := by decide
  exact h lam hlam

@[simp] theorem card_gauOffPairs {lam : ZMod 4 × ZMod 4} (hlam : lam ∈ gauLamSet) :
    (gauOffPairs lam).card = 32 := by
  have h : ∀ l ∈ gauLamSet, (gauOffPairs l).card = 32 := by decide
  exact h lam hlam

/-- Constructive enumeration of all valid 6-tuples `(a₁₁, a₂₂, a₁₄, a₂₃, a₁₂, a₁₃)` as
`(gauDiagPairs lam ×ˢ (gauAntiPairs lam ×ˢ gauOffPairs lam))` (`8 * 8 * 32 = 2^11`). -/
@[expose] def gauParamTuples (lam : ZMod 4 × ZMod 4) :
    Finset ((ZMod 4 × ZMod 4) × (ZMod 4 × ZMod 4) × (ZMod 4 × ZMod 4) ×
      (ZMod 4 × ZMod 4) × (ZMod 4 × ZMod 4) × (ZMod 4 × ZMod 4)) :=
  (gauDiagPairs lam ×ˢ (gauAntiPairs lam ×ˢ gauOffPairs lam)).map
    ⟨fun ⟨⟨a₁₁, a₂₂⟩, ⟨⟨a₁₄, a₂₃⟩, ⟨a₁₂, a₁₃⟩⟩⟩ ↦ (a₁₁, a₂₂, a₁₄, a₂₃, a₁₂, a₁₃),
      fun ⟨⟨_, _⟩, ⟨⟨_, _⟩, ⟨_, _⟩⟩⟩ ⟨⟨_, _⟩, ⟨⟨_, _⟩, ⟨_, _⟩⟩⟩ h ↦ by
        cases h; rfl⟩

/-- Exact cardinality `2^11 = 2048` of valid Generalized Gau Map parameter tuples
for each $\lambda \in \{2, 2w, 2+2w\}$. -/
theorem card_gauParamTuples {lam : ZMod 4 × ZMod 4} (hlam : lam ∈ gauLamSet) :
    (gauParamTuples lam).card = 2 ^ 11 := by
  rw [gauParamTuples, Finset.card_map, Finset.card_product, Finset.card_product,
    card_gauDiagPairs hlam, card_gauAntiPairs hlam, card_gauOffPairs hlam]
  norm_num

private lemma mem_gauParamTuples_iff (lam a₁₁ a₂₂ a₁₄ a₂₃ a₁₂ a₁₃ : ZMod 4 × ZMod 4) :
    (a₁₁, a₂₂, a₁₄, a₂₃, a₁₂, a₁₃) ∈ gauParamTuples lam ↔
      IsValidGauTuple lam a₁₁ a₂₂ a₁₄ a₂₃ a₁₂ a₁₃ := by
  simp only [gauParamTuples, gauDiagPairs, gauAntiPairs, gauOffPairs, Finset.mem_map,
    Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, IsValidGauTuple]
  constructor
  · rintro ⟨⟨⟨x₁, x₂⟩, ⟨⟨x₃, x₄⟩, ⟨x₅, x₆⟩⟩⟩, ⟨⟨⟨h1, h2⟩, h3, h4⟩,
      ⟨⟨h5, h6⟩, h7, h8⟩, ⟨⟨⟨h9, h10⟩, h11, h12⟩, h13, h14, h15, h16⟩⟩, heq⟩
    cases heq
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩
    exact ⟨⟨⟨a₁₁, a₂₂⟩, ⟨⟨a₁₄, a₂₃⟩, ⟨a₁₂, a₁₃⟩⟩⟩,
      ⟨⟨⟨h1, h2⟩, h3, h4⟩, ⟨⟨h5, h6⟩, h7, h8⟩,
        ⟨⟨⟨h9, h10⟩, h11, h12⟩, h13, h14, h15, h16⟩⟩, rfl⟩

private lemma gauMatrixOfTuple_symm_of_valid {lam a₁₁ a₂₂ a₁₄ a₂₃ a₁₂ a₁₃ : ZMod 4 × ZMod 4}
    (h : IsValidGauTuple lam a₁₁ a₂₂ a₁₄ a₂₃ a₁₂ a₁₃)
    (hlam : lam ∈ gauLamSet) :
    (∀ i j : Fin 4,
      gauMatrixOfTuple lam a₁₁ a₂₂ a₁₄ a₂₃ a₁₂ a₁₃ j i =
        3 • gauMatrixOfTuple lam a₁₁ a₂₂ a₁₄ a₂₃ a₁₂ a₁₃ i j) ∧
    (∀ i j : Fin 4,
      gauMatrixOfTuple lam a₁₁ a₂₂ a₁₄ a₂₃ a₁₂ a₁₃ (3 - i) (3 - j) =
        gauMatrixOfTuple lam a₁₁ a₂₂ a₁₄ a₂₃ a₁₂ a₁₃ i j + lam) := by
  have h2lam : ∀ l ∈ gauLamSet, ∀ x : ZMod 4 × ZMod 4, 2 • x = 0 →
      x + l = 3 • (x + l) := by decide
  have hanti : ∀ l ∈ gauLamSet, ∀ x : ZMod 4 × ZMod 4, 3 • x = x + l →
      (3 • x) + l = x := by decide
  have h3x : ∀ x : ZMod 4 × ZMod 4, x = 3 • (3 • x) := by decide
  have h2l : ∀ l ∈ gauLamSet, ∀ x : ZMod 4 × ZMod 4, (x + l) + l = x := by decide
  have h3l : ∀ l ∈ gauLamSet, ∀ x : ZMod 4 × ZMod 4, x + l = 3 • (3 • x + l) := by decide
  have h3l' : ∀ l ∈ gauLamSet, ∀ x : ZMod 4 × ZMod 4, 3 • x + l = 3 • (x + l) := by decide
  have h3d : ∀ x : ZMod 4 × ZMod 4, 2 • x = 0 → x = 3 • x := by decide
  rcases h with ⟨ha₁₁, ha₂₂, _, _, ha₁₄, ha₂₃, _, _, _⟩
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
  · have hi0123 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp
    have hj0123 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by fin_cases j <;> simp
    rcases hi0123 with rfl | rfl | rfl | rfl <;> rcases hj0123 with rfl | rfl | rfl | rfl <;>
      dsimp only [gauMatrixOfTuple]
    · exact h3d a₁₁ ha₁₁
    · exact h3x a₁₂
    · exact h3d a₂₂ ha₂₂
    · exact h3l lam hlam a₁₃
    · exact h3x a₁₃
    · exact h3x a₂₃
    · exact h2lam lam hlam a₂₂ ha₂₂
    · exact h3l lam hlam a₁₂
    · exact h3x a₁₄
    · exact h3l' lam hlam a₁₃
    · exact h3l' lam hlam a₁₂
    · exact h2lam lam hlam a₁₁ ha₁₁
  · have hi0123 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp
    have hj0123 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by fin_cases j <;> simp
    rcases hi0123 with rfl | rfl | rfl | rfl <;> rcases hj0123 with rfl | rfl | rfl | rfl <;>
      simp only [show (3 - 0 : Fin 4) = 3 by rfl, show (3 - 1 : Fin 4) = 2 by rfl,
        show (3 - 2 : Fin 4) = 1 by rfl, show (3 - 3 : Fin 4) = 0 by rfl, gauMatrixOfTuple]
    · exact ha₁₄
    · exact ha₂₃
    · exact (h2l lam hlam (3 • a₁₃)).symm
    · exact (hanti lam hlam a₂₃ ha₂₃).symm
    · exact (h2l lam hlam a₂₂).symm
    · exact (h2l lam hlam (3 • a₁₂)).symm
    · exact (hanti lam hlam a₁₄ ha₁₄).symm
    · exact (h2l lam hlam a₁₃).symm
    · exact (h2l lam hlam a₁₂).symm
    · exact (h2l lam hlam a₁₁).symm

private lemma gauMatrixOfTuple_injective_of_valid
    {lam a₁₁ a₂₂ a₁₄ a₂₃ a₁₂ a₁₃ : ZMod 4 × ZMod 4}
    (hlam : lam ∈ gauLamSet) (h : IsValidGauTuple lam a₁₁ a₂₂ a₁₄ a₂₃ a₁₂ a₁₃) :
    Function.Injective (fun p : Fin 4 × Fin 4 ↦
      gauMatrixOfTuple lam a₁₁ a₂₂ a₁₄ a₂₃ a₁₂ a₁₃ p.1 p.2) := by
  have hdiag4 : ∀ l ∈ gauLamSet, ∀ u v : ZMod 4 × ZMod 4,
      2 • u = 0 → 2 • v = 0 → u ≠ v → u ≠ v + l →
      [u, v, v + l, u + l].Nodup := by decide
  have hanti4 : ∀ l ∈ gauLamSet, ∀ u v : ZMod 4 × ZMod 4,
      3 • u = u + l → 3 • v = v + l → u ≠ v → u ≠ v + l →
      [u, v, 3 • v, 3 • u].Nodup := by decide
  have hoff8 : ∀ l ∈ gauLamSet, ∀ u v : ZMod 4 × ZMod 4,
      u ≠ 3 • u → 3 • u ≠ u + l → v ≠ 3 • v → 3 • v ≠ v + l →
      u ≠ v → u ≠ v + l → u ≠ 3 • v → u ≠ 3 • v + l →
      [u, v, 3 • u, 3 • u + l, 3 • v, 3 • v + l, v + l, u + l].Nodup := by decide
  have hdisj_da : ∀ l ∈ gauLamSet, ∀ x y : ZMod 4 × ZMod 4,
      2 • x = 0 → 3 • y = y + l → x ≠ y := by decide
  have hdisj_do : ∀ l ∈ gauLamSet, ∀ x y : ZMod 4 × ZMod 4,
      2 • x = 0 → y ≠ 3 • y → 3 • y ≠ y + l → x ≠ y := by decide
  have hdisj_ao : ∀ l ∈ gauLamSet, ∀ x y : ZMod 4 × ZMod 4,
      3 • x = x + l → y ≠ 3 • y → 3 • y ≠ y + l → x ≠ y := by decide
  have hdiag_cl : ∀ l ∈ gauLamSet, ∀ x : ZMod 4 × ZMod 4,
      2 • x = 0 → 2 • (x + l) = 0 := by decide
  have hanti_cl : ∀ l ∈ gauLamSet, ∀ x : ZMod 4 × ZMod 4,
      3 • x = x + l → 3 • (3 • x) = (3 • x) + l := by decide
  have hoff_cl : ∀ l ∈ gauLamSet, ∀ x : ZMod 4 × ZMod 4,
      x ≠ 3 • x → 3 • x ≠ x + l →
      (3 • x ≠ 3 • (3 • x) ∧ 3 • (3 • x) ≠ (3 • x) + l) ∧
      ((x + l) ≠ 3 • (x + l) ∧ 3 • (x + l) ≠ (x + l) + l) ∧
      ((3 • x + l) ≠ 3 • (3 • x + l) ∧ 3 • (3 • x + l) ≠ (3 • x + l) + l) := by decide
  rcases h with ⟨ha₁₁, ha₂₂, h12_d, h12l_d, ha₁₄, ha₂₃, h43_a, h43l_a,
    h12r, h12rl, h13r, h13rl, ho1, ho2, ho3, ho4⟩
  have hnodup_d := hdiag4 lam hlam a₁₁ a₂₂ ha₁₁ ha₂₂ h12_d h12l_d
  have hnodup_a := hanti4 lam hlam a₁₄ a₂₃ ha₁₄ ha₂₃ h43_a h43l_a
  have hnodup_o := hoff8 lam hlam a₁₂ a₁₃ h12r h12rl h13r h13rl ho1 ho2 ho3 ho4
  let M := gauMatrixOfTuple lam a₁₁ a₂₂ a₁₄ a₂₃ a₁₂ a₁₃
  let idxD_pair : Fin 4 → Fin 4 × Fin 4
    | 0 => (0, 0) | 1 => (1, 1) | 2 => (2, 2) | 3 => (3, 3)
  let idxA_pair : Fin 4 → Fin 4 × Fin 4
    | 0 => (0, 3) | 1 => (1, 2) | 2 => (2, 1) | 3 => (3, 0)
  let idxO_pair : Fin 8 → Fin 4 × Fin 4
    | 0 => (0, 1) | 1 => (0, 2) | 2 => (1, 0) | 3 => (2, 3)
    | 4 => (2, 0) | 5 => (1, 3) | 6 => (3, 1) | 7 => (3, 2)
  let valD : Fin 4 → ZMod 4 × ZMod 4
    | 0 => a₁₁ | 1 => a₂₂ | 2 => a₂₂ + lam | 3 => a₁₁ + lam
  let valA : Fin 4 → ZMod 4 × ZMod 4
    | 0 => a₁₄ | 1 => a₂₃ | 2 => 3 • a₂₃ | 3 => 3 • a₁₄
  let valO : Fin 8 → ZMod 4 × ZMod 4
    | 0 => a₁₂ | 1 => a₁₃ | 2 => 3 • a₁₂ | 3 => 3 • a₁₂ + lam
    | 4 => 3 • a₁₃ | 5 => 3 • a₁₃ + lam | 6 => a₁₃ + lam | 7 => a₁₂ + lam
  have hsplit : ∀ i j : Fin 4,
      (2 • M i j = 0 ∧ ∃ k : Fin 4, M i j = valD k ∧ (i, j) = idxD_pair k) ∨
      (3 • M i j = M i j + lam ∧ ∃ k : Fin 4, M i j = valA k ∧ (i, j) = idxA_pair k) ∨
      ((M i j ≠ 3 • M i j ∧ 3 • M i j ≠ M i j + lam) ∧
        ∃ k : Fin 8, M i j = valO k ∧ (i, j) = idxO_pair k) := by
    intro i j
    fin_cases i <;> fin_cases j
    · exact Or.inl ⟨ha₁₁, 0, rfl, rfl⟩
    · exact Or.inr (Or.inr ⟨⟨h12r, h12rl⟩, 0, rfl, rfl⟩)
    · exact Or.inr (Or.inr ⟨⟨h13r, h13rl⟩, 1, rfl, rfl⟩)
    · exact Or.inr (Or.inl ⟨ha₁₄, 0, rfl, rfl⟩)
    · exact Or.inr (Or.inr ⟨(hoff_cl lam hlam a₁₂ h12r h12rl).1, 2, rfl, rfl⟩)
    · exact Or.inl ⟨ha₂₂, 1, rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨ha₂₃, 1, rfl, rfl⟩)
    · exact Or.inr (Or.inr ⟨(hoff_cl lam hlam a₁₃ h13r h13rl).2.2, 5, rfl, rfl⟩)
    · exact Or.inr (Or.inr ⟨(hoff_cl lam hlam a₁₃ h13r h13rl).1, 4, rfl, rfl⟩)
    · exact Or.inr (Or.inl ⟨hanti_cl lam hlam a₂₃ ha₂₃, 2, rfl, rfl⟩)
    · exact Or.inl ⟨hdiag_cl lam hlam a₂₂ ha₂₂, 2, rfl, rfl⟩
    · exact Or.inr (Or.inr ⟨(hoff_cl lam hlam a₁₂ h12r h12rl).2.2, 3, rfl, rfl⟩)
    · exact Or.inr (Or.inl ⟨hanti_cl lam hlam a₁₄ ha₁₄, 3, rfl, rfl⟩)
    · exact Or.inr (Or.inr ⟨(hoff_cl lam hlam a₁₃ h13r h13rl).2.1, 6, rfl, rfl⟩)
    · exact Or.inr (Or.inr ⟨(hoff_cl lam hlam a₁₂ h12r h12rl).2.1, 7, rfl, rfl⟩)
    · exact Or.inl ⟨hdiag_cl lam hlam a₁₁ ha₁₁, 3, rfl, rfl⟩
  have huniqD : Function.Injective valD := by
    have hinj := List.nodup_iff_injective_getElem.mp hnodup_d
    intro k₁ k₂ hk
    have hval : ∀ k : Fin 4, valD k =
        [a₁₁, a₂₂, a₂₂ + lam, a₁₁ + lam][k.1]'(by simp) := fun k ↦ by
      fin_cases k <;> rfl
    have heq := hinj (a₁ := ⟨k₁.1, by simp⟩) (a₂ := ⟨k₂.1, by simp⟩)
      ((hval k₁).symm.trans (hk.trans (hval k₂)))
    exact Fin.ext (congrArg Fin.val heq)
  have huniqA : Function.Injective valA := by
    have hinj := List.nodup_iff_injective_getElem.mp hnodup_a
    intro k₁ k₂ hk
    have hval : ∀ k : Fin 4, valA k =
        [a₁₄, a₂₃, 3 • a₂₃, 3 • a₁₄][k.1]'(by simp) := fun k ↦ by
      fin_cases k <;> rfl
    have heq := hinj (a₁ := ⟨k₁.1, by simp⟩) (a₂ := ⟨k₂.1, by simp⟩)
      ((hval k₁).symm.trans (hk.trans (hval k₂)))
    exact Fin.ext (congrArg Fin.val heq)
  have huniqO : Function.Injective valO := by
    have hinj := List.nodup_iff_injective_getElem.mp hnodup_o
    intro k₁ k₂ hk
    have hval : ∀ k : Fin 8, valO k =
        [a₁₂, a₁₃, 3 • a₁₂, 3 • a₁₂ + lam, 3 • a₁₃, 3 • a₁₃ + lam,
          a₁₃ + lam, a₁₂ + lam][k.1]'(by simp) := fun k ↦ by
      fin_cases k <;> rfl
    have heq := hinj (a₁ := ⟨k₁.1, by simp⟩) (a₂ := ⟨k₂.1, by simp⟩)
      ((hval k₁).symm.trans (hk.trans (hval k₂)))
    exact Fin.ext (congrArg Fin.val heq)
  intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ hpq
  change M i₁ j₁ = M i₂ j₂ at hpq
  rcases hsplit i₁ j₁ with ⟨hd₁, k₁, hk₁, hp₁⟩ | ⟨ha₁, k₁, hk₁, hp₁⟩ | ⟨ho₁, k₁, hk₁, hp₁⟩ <;>
    rcases hsplit i₂ j₂ with ⟨hd₂, k₂, hk₂, hp₂⟩ | ⟨ha₂, k₂, hk₂, hp₂⟩ | ⟨ho₂, k₂, hk₂, hp₂⟩
  · have hk := huniqD (hk₁.symm.trans (hpq.trans hk₂))
    exact hp₁.trans (congrArg idxD_pair hk |>.trans hp₂.symm)
  · exact absurd hpq (hdisj_da lam hlam _ _ hd₁ ha₂)
  · exact absurd hpq (hdisj_do lam hlam _ _ hd₁ ho₂.1 ho₂.2)
  · exact absurd hpq.symm (hdisj_da lam hlam _ _ hd₂ ha₁)
  · have hk := huniqA (hk₁.symm.trans (hpq.trans hk₂))
    exact hp₁.trans (congrArg idxA_pair hk |>.trans hp₂.symm)
  · exact absurd hpq (hdisj_ao lam hlam _ _ ha₁ ho₂.1 ho₂.2)
  · exact absurd hpq.symm (hdisj_do lam hlam _ _ hd₂ ho₁.1 ho₁.2)
  · exact absurd hpq.symm (hdisj_ao lam hlam _ _ ha₂ ho₁.1 ho₁.2)
  · have hk := huniqO (hk₁.symm.trans (hpq.trans hk₂))
    exact hp₁.trans (congrArg idxO_pair hk |>.trans hp₂.symm)

/-- Any `lam ∈ gauLamSet` and parameter tuple satisfying `IsValidGauTuple` yields a bijection
`Fin 4 × Fin 4 ≃ ZMod 4 × ZMod 4` satisfying `M j i = 3 • M i j` and
`M (3 - i) (3 - j) = M i j + lam`. -/
theorem gauMatrixOfTuple_bijective_and_symm {lam : ZMod 4 × ZMod 4} (hlam : lam ∈ gauLamSet)
    {a₁₁ a₂₂ a₁₄ a₂₃ a₁₂ a₁₃ : ZMod 4 × ZMod 4}
    (h : IsValidGauTuple lam a₁₁ a₂₂ a₁₄ a₂₃ a₁₂ a₁₃) :
    Function.Bijective (fun p : Fin 4 × Fin 4 ↦
        gauMatrixOfTuple lam a₁₁ a₂₂ a₁₄ a₂₃ a₁₂ a₁₃ p.1 p.2) ∧
      (∀ i j : Fin 4,
        gauMatrixOfTuple lam a₁₁ a₂₂ a₁₄ a₂₃ a₁₂ a₁₃ j i =
          3 • gauMatrixOfTuple lam a₁₁ a₂₂ a₁₄ a₂₃ a₁₂ a₁₃ i j) ∧
      (∀ i j : Fin 4,
        gauMatrixOfTuple lam a₁₁ a₂₂ a₁₄ a₂₃ a₁₂ a₁₃ (3 - i) (3 - j) =
          gauMatrixOfTuple lam a₁₁ a₂₂ a₁₄ a₂₃ a₁₂ a₁₃ i j + lam) := by
  have hinj := gauMatrixOfTuple_injective_of_valid hlam h
  have hbij : Function.Bijective (fun p : Fin 4 × Fin 4 ↦
      gauMatrixOfTuple lam a₁₁ a₂₂ a₁₄ a₂₃ a₁₂ a₁₃ p.1 p.2) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, by decide⟩
  exact ⟨hbij, gauMatrixOfTuple_symm_of_valid h hlam⟩

/-- A matrix `M : Fin 4 → Fin 4 → ZMod 4 × ZMod 4` specifies a Generalized Gau map for parameter
`lam` whenever `M` satisfies the Gau matrix symmetries `M j i = 3 • M i j` and
`M (3 - i) (3 - j) = M i j + lam` and is bijective on `Fin 4 × Fin 4`. -/
@[expose] def IsGauMatrixFor (lam : ZMod 4 × ZMod 4) (M : Fin 4 → Fin 4 → ZMod 4 × ZMod 4) : Prop :=
  Function.Bijective (fun p : Fin 4 × Fin 4 ↦ M p.1 p.2) ∧
    (∀ i j : Fin 4, M j i = 3 • M i j) ∧
    (∀ i j : Fin 4, M (3 - i) (3 - j) = M i j + lam)

/-- Predicate asserting that `φ : RingTheta θ → DnaBase × DnaBase` is a Generalized Gau Map with
shift `lam`: `φ` is bijective and satisfies `φ (3 * x) = revDnaPair (φ x)` and
`φ (x + lam) = compDnaPair (φ x)` for every `x : RingTheta θ`. -/
@[expose] def IsGeneralizedGauMap (θ : ZMod 4 × ZMod 4) (lam : RingTheta θ)
    (φ : RingTheta θ → DnaBase × DnaBase) : Prop :=
  Function.Bijective φ ∧
    (∀ x : RingTheta θ, φ (3 * x) = revDnaPair (φ x)) ∧
    (∀ x : RingTheta θ, φ (x + lam) = compDnaPair (φ x))

/-- Distinct parameter tuples determine distinct matrices `gauMatrixOfTuple lam ...`. -/
theorem gauMatrixOfTuple_injective_on_params (lam : ZMod 4 × ZMod 4) :
    Function.Injective fun
      t : (ZMod 4 × ZMod 4) × (ZMod 4 × ZMod 4) × (ZMod 4 × ZMod 4) ×
        (ZMod 4 × ZMod 4) × (ZMod 4 × ZMod 4) × (ZMod 4 × ZMod 4) ↦
      gauMatrixOfTuple lam t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2 := by
  intro t₁ t₂ h
  have h00 := congrFun (congrFun h 0) 0
  have h11 := congrFun (congrFun h 1) 1
  have h03 := congrFun (congrFun h 0) 3
  have h12 := congrFun (congrFun h 1) 2
  have h01 := congrFun (congrFun h 0) 1
  have h02 := congrFun (congrFun h 0) 2
  rcases t₁ with ⟨a₁, b₁, c₁, d₁, e₁, f₁⟩
  rcases t₂ with ⟨a₂, b₂, c₂, d₂, e₂, f₂⟩
  simp only [gauMatrixOfTuple] at h00 h11 h03 h12 h01 h02
  subst h00; subst h11; subst h03; subst h12; subst h01; subst h02
  rfl

/-- Every Generalized Gau Matrix `M` satisfying `IsGauMatrixFor lam M` arises uniquely from a
tuple in `gauParamTuples lam`. -/
theorem isGauMatrixFor_iff_exists_mem_gauParamTuples {lam : ZMod 4 × ZMod 4}
    (hlam : lam ∈ gauLamSet) (M : Fin 4 → Fin 4 → ZMod 4 × ZMod 4) :
    IsGauMatrixFor lam M ↔
      ∃ t ∈ gauParamTuples lam,
        M = gauMatrixOfTuple lam t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2 := by
  constructor
  · rintro ⟨hbij, hrev, hcomp⟩
    have hdiag : ∀ x : ZMod 4 × ZMod 4, 2 • x = 0 ↔ x = 3 • x := by decide
    have hneq : ∀ {i j i' j' : Fin 4}, (i, j) ≠ (i', j') → M i j ≠ M i' j' :=
      fun {i j i' j'} hne h ↦ hne (hbij.1 (a₁ := (i, j)) (a₂ := (i', j')) h)
    have h30 : M 3 0 = M 0 3 + lam := by simpa using hcomp 0 3
    have h21 : M 2 1 = M 1 2 + lam := by simpa using hcomp 1 2
    have h32 : M 3 2 = M 0 1 + lam := by simpa using hcomp 0 1
    have h31 : M 3 1 = M 0 2 + lam := by simpa using hcomp 0 2
    have h22 : M 2 2 = M 1 1 + lam := by simpa using hcomp 1 1
    have h13 : M 1 3 = M 2 0 + lam := by simpa using hcomp 2 0
    have h23 : M 2 3 = M 1 0 + lam := by simpa using hcomp 1 0
    have h33 : M 3 3 = M 0 0 + lam := by simpa using hcomp 0 0
    have hmem : (M 0 0, M 1 1, M 0 3, M 1 2, M 0 1, M 0 2) ∈ gauParamTuples lam := by
      rw [mem_gauParamTuples_iff]
      refine ⟨(hdiag _).mpr (hrev 0 0), (hdiag _).mpr (hrev 1 1),
        hneq (show ((0 : Fin 4), (0 : Fin 4)) ≠ (1, 1) by decide), ?_, ?_, ?_,
        hneq (show ((0 : Fin 4), (3 : Fin 4)) ≠ (1, 2) by decide), ?_,
        ?_, ?_, ?_, ?_,
        hneq (show ((0 : Fin 4), (1 : Fin 4)) ≠ (0, 2) by decide), ?_, ?_, ?_⟩
      · intro h; exact hneq (show ((0 : Fin 4), (0 : Fin 4)) ≠ (2, 2) by decide) (h.trans h22.symm)
      · rw [← hrev 0 3]; exact h30
      · rw [← hrev 1 2]; exact h21
      · intro h; exact hneq (show ((0 : Fin 4), (3 : Fin 4)) ≠ (2, 1) by decide) (h.trans h21.symm)
      · intro h
        exact hneq (show ((0 : Fin 4), (1 : Fin 4)) ≠ (1, 0) by decide) (h.trans (hrev 0 1).symm)
      · intro h
        exact hneq (show ((1 : Fin 4), (0 : Fin 4)) ≠ (3, 2) by decide)
          ((hrev 0 1).trans (h.trans h32.symm))
      · intro h
        exact hneq (show ((0 : Fin 4), (2 : Fin 4)) ≠ (2, 0) by decide) (h.trans (hrev 0 2).symm)
      · intro h
        exact hneq (show ((2 : Fin 4), (0 : Fin 4)) ≠ (3, 1) by decide)
          ((hrev 0 2).trans (h.trans h31.symm))
      · intro h; exact hneq (show ((0 : Fin 4), (1 : Fin 4)) ≠ (3, 1) by decide) (h.trans h31.symm)
      · intro h
        exact hneq (show ((0 : Fin 4), (1 : Fin 4)) ≠ (2, 0) by decide) (h.trans (hrev 0 2).symm)
      · intro h
        have hc : M 0 1 = M 1 3 := by
          rw [h, ← hrev 0 2]; exact h13.symm
        exact hneq (show ((0 : Fin 4), (1 : Fin 4)) ≠ (1, 3) by decide) hc
    refine ⟨(M 0 0, M 1 1, M 0 3, M 1 2, M 0 1, M 0 2), hmem, ?_⟩
    funext i j
    fin_cases i <;> fin_cases j <;> dsimp only [gauMatrixOfTuple]
    · rfl
    · rfl
    · rfl
    · rfl
    · exact hrev 0 1
    · rfl
    · rfl
    · rw [← hrev 0 2]; exact h13
    · exact hrev 0 2
    · exact hrev 1 2
    · exact h22
    · rw [← hrev 0 1]; exact h23
    · exact hrev 0 3
    · exact h31
    · exact h32
    · exact h33
  · rintro ⟨t, ht, rfl⟩
    exact gauMatrixOfTuple_bijective_and_symm hlam ((mem_gauParamTuples_iff _ _ _ _ _ _ _).mp ht)

/-- Generalized Gau pair map induced by any valid Gau matrix `M` satisfying `IsGauMatrixFor lam M`:
maps `mkR θ (M i j).1 (M i j).2` to `(DnaBase.ofFin4 i, DnaBase.ofFin4 j)`. -/
@[expose] noncomputable def gauPairOfMatrix (θ : ZMod 4 × ZMod 4)
    (M : Fin 4 → Fin 4 → ZMod 4 × ZMod 4)
    (hbij : Function.Bijective fun p : Fin 4 × Fin 4 ↦ M p.1 p.2)
    (x : RingTheta θ) : DnaBase × DnaBase :=
  let p := (Equiv.ofBijective (fun p : Fin 4 × Fin 4 ↦ M p.1 p.2) hbij).symm (x.re, x.im)
  (DnaBase.ofFin4 p.1, DnaBase.ofFin4 p.2)

/-- Vector extension `gauVecOfMatrix` of a valid Generalized Gau matrix `M`. -/
@[expose] noncomputable def gauVecOfMatrix (θ : ZMod 4 × ZMod 4)
    (M : Fin 4 → Fin 4 → ZMod 4 × ZMod 4)
    (hbij : Function.Bijective fun p : Fin 4 × Fin 4 ↦ M p.1 p.2)
    {n : ℕ} (x : Fin n → RingTheta θ) : Fin (2 * n) → DnaBase :=
  fun k ↦
    if k.1 % 2 = 0 then (gauPairOfMatrix θ M hbij (x ⟨k.1 / 2, by have := k.isLt; omega⟩)).1
    else (gauPairOfMatrix θ M hbij (x ⟨k.1 / 2, by have := k.isLt; omega⟩)).2

theorem gauPairOfMatrix_bijective (θ : ZMod 4 × ZMod 4)
    (M : Fin 4 → Fin 4 → ZMod 4 × ZMod 4)
    (hbij : Function.Bijective fun p : Fin 4 × Fin 4 ↦ M p.1 p.2) :
    Function.Bijective (gauPairOfMatrix θ M hbij) := by
  let eM := Equiv.ofBijective (fun p : Fin 4 × Fin 4 ↦ M p.1 p.2) hbij
  let eR : RingTheta θ ≃ ZMod 4 × ZMod 4 := QuadraticAlgebra.equivProd θ.1 θ.2
  let eD : Fin 4 × Fin 4 ≃ DnaBase × DnaBase :=
    Equiv.prodCongr DnaBase.equivFin4.symm DnaBase.equivFin4.symm
  change Function.Bijective (fun x : RingTheta θ ↦ eD (eM.symm (eR x)))
  exact (eR.trans (eM.symm.trans eD)).bijective

theorem gauVecOfMatrix_bijective (θ : ZMod 4 × ZMod 4)
    (M : Fin 4 → Fin 4 → ZMod 4 × ZMod 4)
    (hbij : Function.Bijective fun p : Fin 4 × Fin 4 ↦ M p.1 p.2) (n : ℕ) :
    Function.Bijective (gauVecOfMatrix θ M hbij (n := n)) := by
  classical
  let eP := Equiv.ofBijective (gauPairOfMatrix θ M hbij) (gauPairOfMatrix_bijective θ M hbij)
  let eVec : (Fin n → RingTheta θ) ≃ (Fin (2 * n) → DnaBase) :=
    { toFun := gauVecOfMatrix θ M hbij
      invFun := fun y i ↦ eP.symm (y ⟨2 * i.1, by have := i.isLt; omega⟩,
        y ⟨2 * i.1 + 1, by have := i.isLt; omega⟩)
      left_inv := fun x ↦ funext fun i ↦ by
        have h0 : (2 * i.1) % 2 = 0 := by omega
        have hd0 : (2 * i.1) / 2 = i.1 := by omega
        have hd1 : (2 * i.1 + 1) / 2 = i.1 := by omega
        simp [gauVecOfMatrix, h0, hd0, hd1, eP]
      right_inv := fun y ↦ funext fun k ↦ by
        have hklt := k.isLt
        rw [gauVecOfMatrix]
        dsimp only
        have hright : ∀ p : DnaBase × DnaBase,
            gauPairOfMatrix θ M hbij (eP.symm p) = p := fun p ↦ eP.apply_symm_apply p
        rw [hright]
        split_ifs with hk
        · exact congrArg y (Fin.ext (by dsimp; omega))
        · exact congrArg y (Fin.ext (by dsimp; omega)) }
  exact eVec.bijective

private lemma three_mul_coords {θ : ZMod 4 × ZMod 4} (x : RingTheta θ) :
    ((3 * x).re, (3 * x).im) = 3 • (x.re, x.im) := by
  have hre : (3 : RingTheta θ).re = 3 := rfl
  have him : (3 : RingTheta θ).im = 0 := rfl
  ext <;> simp [hre, him, mul_comm, nsmul_eq_mul]

private lemma add_mkR_coords {θ : ZMod 4 × ZMod 4} (x : RingTheta θ) (p : ZMod 4 × ZMod 4) :
    ((x + mkR θ p.1 p.2).re, (x + mkR θ p.1 p.2).im) = (x.re, x.im) + p := by
  ext <;> simp [mkR_def]

private lemma gauPairOfMatrix_three_mul {θ : ZMod 4 × ZMod 4} {lam : ZMod 4 × ZMod 4}
    {M : Fin 4 → Fin 4 → ZMod 4 × ZMod 4} (hM : IsGauMatrixFor lam M) (x : RingTheta θ) :
    gauPairOfMatrix θ M hM.1 (3 * x) = revDnaPair (gauPairOfMatrix θ M hM.1 x) := by
  let eM := Equiv.ofBijective (fun p : Fin 4 × Fin 4 ↦ M p.1 p.2) hM.1
  let p := eM.symm (x.re, x.im)
  have hp : M p.1 p.2 = (x.re, x.im) := eM.apply_symm_apply (x.re, x.im)
  have hswap : eM.symm ((3 * x).re, (3 * x).im) = (p.2, p.1) := by
    apply eM.injective
    rw [eM.apply_symm_apply, three_mul_coords]
    change 3 • (x.re, x.im) = M p.2 p.1
    rw [hM.2.1 p.1 p.2, hp]
  change (DnaBase.ofFin4 (eM.symm ((3 * x).re, (3 * x).im)).1,
      DnaBase.ofFin4 (eM.symm ((3 * x).re, (3 * x).im)).2) =
    (DnaBase.ofFin4 p.2, DnaBase.ofFin4 p.1)
  rw [hswap]

private lemma gauPairOfMatrix_add_lam {θ : ZMod 4 × ZMod 4} {lam : ZMod 4 × ZMod 4}
    {M : Fin 4 → Fin 4 → ZMod 4 × ZMod 4} (hM : IsGauMatrixFor lam M) (x : RingTheta θ) :
    gauPairOfMatrix θ M hM.1 (x + mkR θ lam.1 lam.2) =
      compDnaPair (gauPairOfMatrix θ M hM.1 x) := by
  let eM := Equiv.ofBijective (fun p : Fin 4 × Fin 4 ↦ M p.1 p.2) hM.1
  let p := eM.symm (x.re, x.im)
  have hp : M p.1 p.2 = (x.re, x.im) := eM.apply_symm_apply (x.re, x.im)
  have hcomp : eM.symm ((x + mkR θ lam.1 lam.2).re, (x + mkR θ lam.1 lam.2).im) =
      (3 - p.1, 3 - p.2) := by
    apply eM.injective
    rw [eM.apply_symm_apply, add_mkR_coords]
    change (x.re, x.im) + lam = M (3 - p.1) (3 - p.2)
    rw [hM.2.2 p.1 p.2, hp]
  change (DnaBase.ofFin4 (eM.symm _).1, DnaBase.ofFin4 (eM.symm _).2) =
    ((DnaBase.ofFin4 p.1).complement, (DnaBase.ofFin4 p.2).complement)
  rw [hcomp, DnaBase.ofFin4_three_sub, DnaBase.ofFin4_three_sub]

/-- Every matrix `M` satisfying `IsGauMatrixFor lam M` induces a Generalized Gau Map
`gauPairOfMatrix θ M hM.1` satisfying `IsGeneralizedGauMap θ (mkR θ lam.1 lam.2)`. -/
theorem isGeneralizedGauMap_gauPairOfMatrix (θ : ZMod 4 × ZMod 4) {lam : ZMod 4 × ZMod 4}
    {M : Fin 4 → Fin 4 → ZMod 4 × ZMod 4} (hM : IsGauMatrixFor lam M) :
    IsGeneralizedGauMap θ (mkR θ lam.1 lam.2) (gauPairOfMatrix θ M hM.1) :=
  ⟨gauPairOfMatrix_bijective θ M hM.1,
    gauPairOfMatrix_three_mul hM, gauPairOfMatrix_add_lam hM⟩

/-- Matrix extracted from a Generalized Gau Map `φ` satisfying `IsGeneralizedGauMap θ lam φ`. -/
@[expose] noncomputable def matrixOfGeneralizedGauMap (θ : ZMod 4 × ZMod 4)
    (φ : RingTheta θ → DnaBase × DnaBase) (hbij : Function.Bijective φ)
    (i j : Fin 4) : ZMod 4 × ZMod 4 :=
  let x := (Equiv.ofBijective φ hbij).symm (DnaBase.ofFin4 i, DnaBase.ofFin4 j)
  (x.re, x.im)

private lemma isGauMatrixFor_matrixOfGeneralizedGauMap {θ : ZMod 4 × ZMod 4}
    {lam : ZMod 4 × ZMod 4} {φ : RingTheta θ → DnaBase × DnaBase}
    (hφ : IsGeneralizedGauMap θ (mkR θ lam.1 lam.2) φ) :
    IsGauMatrixFor lam (matrixOfGeneralizedGauMap θ φ hφ.1) := by
  let eφ := Equiv.ofBijective φ hφ.1
  let eD : Fin 4 × Fin 4 ≃ DnaBase × DnaBase :=
    Equiv.prodCongr DnaBase.equivFin4.symm DnaBase.equivFin4.symm
  let eR : RingTheta θ ≃ ZMod 4 × ZMod 4 := QuadraticAlgebra.equivProd θ.1 θ.2
  have hbijM : Function.Bijective (fun p : Fin 4 × Fin 4 ↦
      matrixOfGeneralizedGauMap θ φ hφ.1 p.1 p.2) := by
    change Function.Bijective (fun p : Fin 4 × Fin 4 ↦ eR (eφ.symm (eD p)))
    exact (eD.trans (eφ.symm.trans eR)).bijective
  refine ⟨hbijM, fun i j ↦ ?_, fun i j ↦ ?_⟩
  · let x := eφ.symm (DnaBase.ofFin4 i, DnaBase.ofFin4 j)
    have hrev := hφ.2.1 x
    have hx : φ x = (DnaBase.ofFin4 i, DnaBase.ofFin4 j) := eφ.apply_symm_apply _
    have h3 : 3 * x = eφ.symm (DnaBase.ofFin4 j, DnaBase.ofFin4 i) := by
      apply eφ.injective
      change φ (3 * x) = eφ (eφ.symm (DnaBase.ofFin4 j, DnaBase.ofFin4 i))
      rw [eφ.apply_symm_apply, hrev, hx, revDnaPair]
    change (((eφ.symm (DnaBase.ofFin4 j, DnaBase.ofFin4 i)).re,
        (eφ.symm (DnaBase.ofFin4 j, DnaBase.ofFin4 i)).im) : ZMod 4 × ZMod 4) =
      3 • (x.re, x.im)
    rw [← h3, three_mul_coords]
  · let x := eφ.symm (DnaBase.ofFin4 i, DnaBase.ofFin4 j)
    have hcomp := hφ.2.2 x
    have hx : φ x = (DnaBase.ofFin4 i, DnaBase.ofFin4 j) := eφ.apply_symm_apply _
    have hadd : x + mkR θ lam.1 lam.2 =
        eφ.symm (DnaBase.ofFin4 (3 - i), DnaBase.ofFin4 (3 - j)) := by
      apply eφ.injective
      change φ (x + mkR θ lam.1 lam.2) =
        eφ (eφ.symm (DnaBase.ofFin4 (3 - i), DnaBase.ofFin4 (3 - j)))
      rw [eφ.apply_symm_apply, hcomp, hx, compDnaPair, DnaBase.ofFin4_three_sub,
        DnaBase.ofFin4_three_sub]
    change (((eφ.symm (DnaBase.ofFin4 (3 - i), DnaBase.ofFin4 (3 - j))).re,
        (eφ.symm (DnaBase.ofFin4 (3 - i), DnaBase.ofFin4 (3 - j))).im) : ZMod 4 × ZMod 4) =
      (x.re, x.im) + lam
    rw [← hadd, add_mkR_coords]

private lemma gauPairOfMatrix_matrixOfGeneralizedGauMap {θ : ZMod 4 × ZMod 4}
    {lam : ZMod 4 × ZMod 4} {φ : RingTheta θ → DnaBase × DnaBase}
    (hφ : IsGeneralizedGauMap θ (mkR θ lam.1 lam.2) φ)
    (hM : IsGauMatrixFor lam (matrixOfGeneralizedGauMap θ φ hφ.1)) :
    gauPairOfMatrix θ (matrixOfGeneralizedGauMap θ φ hφ.1) hM.1 = φ := by
  funext x
  let eφ := Equiv.ofBijective φ hφ.1
  let eM := Equiv.ofBijective
    (fun p : Fin 4 × Fin 4 ↦ matrixOfGeneralizedGauMap θ φ hφ.1 p.1 p.2) hM.1
  let b := φ x
  let p : Fin 4 × Fin 4 := (DnaBase.toFin4 b.1, DnaBase.toFin4 b.2)
  have hp_eq : (DnaBase.ofFin4 p.1, DnaBase.ofFin4 p.2) = b := by
    simp [p]
  have hMp : matrixOfGeneralizedGauMap θ φ hφ.1 p.1 p.2 = (x.re, x.im) := by
    change ((eφ.symm (DnaBase.ofFin4 p.1, DnaBase.ofFin4 p.2)).re,
        (eφ.symm (DnaBase.ofFin4 p.1, DnaBase.ofFin4 p.2)).im) = (x.re, x.im)
    rw [hp_eq]
    have hx : eφ.symm b = x := eφ.symm_apply_apply x
    rw [hx]
  have heM : eM.symm (x.re, x.im) = p := by
    apply eM.injective
    rw [eM.apply_symm_apply]
    exact hMp.symm
  change (DnaBase.ofFin4 (eM.symm (x.re, x.im)).1,
      DnaBase.ofFin4 (eM.symm (x.re, x.im)).2) = b
  rw [heM, hp_eq]

private lemma matrixOfGeneralizedGauMap_gauPairOfMatrix {θ : ZMod 4 × ZMod 4}
    {lam : ZMod 4 × ZMod 4} {M : Fin 4 → Fin 4 → ZMod 4 × ZMod 4}
    (hM : IsGauMatrixFor lam M) :
    matrixOfGeneralizedGauMap θ (gauPairOfMatrix θ M hM.1)
        (gauPairOfMatrix_bijective θ M hM.1) = M := by
  funext i j
  let eφ := Equiv.ofBijective (gauPairOfMatrix θ M hM.1) (gauPairOfMatrix_bijective θ M hM.1)
  let eM := Equiv.ofBijective (fun p : Fin 4 × Fin 4 ↦ M p.1 p.2) hM.1
  let x : RingTheta θ := mkR θ (M i j).1 (M i j).2
  have hx_coord : (x.re, x.im) = M i j := rfl
  have heM : eM.symm (x.re, x.im) = (i, j) := by
    apply eM.injective
    rw [eM.apply_symm_apply]
    exact hx_coord.symm
  have hφx : eφ x = (DnaBase.ofFin4 i, DnaBase.ofFin4 j) := by
    change (DnaBase.ofFin4 (eM.symm (x.re, x.im)).1,
        DnaBase.ofFin4 (eM.symm (x.re, x.im)).2) = _
    rw [heM]
  have hsymm : eφ.symm (DnaBase.ofFin4 i, DnaBase.ofFin4 j) = x := by
    rw [← hφx]
    exact eφ.symm_apply_apply x
  change ((eφ.symm (DnaBase.ofFin4 i, DnaBase.ofFin4 j)).re,
      (eφ.symm (DnaBase.ofFin4 i, DnaBase.ofFin4 j)).im) = M i j
  rw [hsymm, hx_coord]

/-- Exact enumeration: for any ring parameter `θ` and any shift `lam ∈ gauLamSet`, there are
exactly `2 ^ 11 = 2048` bijective Generalized Gau Maps `φ : RingTheta θ → DnaBase × DnaBase`
satisfying `φ (3 * x) = revDnaPair (φ x)` and `φ (x + lam) = compDnaPair (φ x)`. -/
theorem natCard_isGeneralizedGauMap (θ : ZMod 4 × ZMod 4) {lam : ZMod 4 × ZMod 4}
    (hlam : lam ∈ gauLamSet) :
    Nat.card {φ : RingTheta θ → DnaBase × DnaBase //
      IsGeneralizedGauMap θ (mkR θ lam.1 lam.2) φ} = 2 ^ 11 := by
  classical
  let e : gauParamTuples lam ≃
      {φ : RingTheta θ → DnaBase × DnaBase // IsGeneralizedGauMap θ (mkR θ lam.1 lam.2) φ} :=
    { toFun := fun t ↦
        let M := gauMatrixOfTuple lam t.1.1 t.1.2.1 t.1.2.2.1 t.1.2.2.2.1
          t.1.2.2.2.2.1 t.1.2.2.2.2.2
        have hM : IsGauMatrixFor lam M :=
          (isGauMatrixFor_iff_exists_mem_gauParamTuples hlam M).mpr ⟨t.1, t.2, rfl⟩
        ⟨gauPairOfMatrix θ M hM.1, isGeneralizedGauMap_gauPairOfMatrix θ hM⟩
      invFun := fun φ ↦
        let M := matrixOfGeneralizedGauMap θ φ.1 φ.2.1
        have hM : IsGauMatrixFor lam M := isGauMatrixFor_matrixOfGeneralizedGauMap φ.2
        let hex := (isGauMatrixFor_iff_exists_mem_gauParamTuples hlam M).mp hM
        ⟨hex.choose, hex.choose_spec.1⟩
      left_inv := fun t ↦ Subtype.ext <| by
        dsimp only
        let M := gauMatrixOfTuple lam t.1.1 t.1.2.1 t.1.2.2.1 t.1.2.2.2.1
          t.1.2.2.2.2.1 t.1.2.2.2.2.2
        have hM : IsGauMatrixFor lam M :=
          (isGauMatrixFor_iff_exists_mem_gauParamTuples hlam M).mpr ⟨t.1, t.2, rfl⟩
        let M' := matrixOfGeneralizedGauMap θ (gauPairOfMatrix θ M hM.1)
          (isGeneralizedGauMap_gauPairOfMatrix θ hM).1
        have hM' : IsGauMatrixFor lam M' :=
          isGauMatrixFor_matrixOfGeneralizedGauMap (isGeneralizedGauMap_gauPairOfMatrix θ hM)
        have hMM' : M' = M := matrixOfGeneralizedGauMap_gauPairOfMatrix hM
        have hspec := ((isGauMatrixFor_iff_exists_mem_gauParamTuples hlam M').mp hM').choose_spec.2
        exact gauMatrixOfTuple_injective_on_params lam (hspec.symm.trans hMM')
      right_inv := fun φ ↦ Subtype.ext <| by
        dsimp only
        let M := matrixOfGeneralizedGauMap θ φ.1 φ.2.1
        have hM : IsGauMatrixFor lam M := isGauMatrixFor_matrixOfGeneralizedGauMap φ.2
        let hex := (isGauMatrixFor_iff_exists_mem_gauParamTuples hlam M).mp hM
        let M' := gauMatrixOfTuple lam hex.choose.1 hex.choose.2.1 hex.choose.2.2.1
          hex.choose.2.2.2.1 hex.choose.2.2.2.2.1 hex.choose.2.2.2.2.2
        have hMM' : M = M' := hex.choose_spec.2
        have hback := gauPairOfMatrix_matrixOfGeneralizedGauMap φ.2 hM
        refine Eq.trans ?_ hback
        congr 1
        exact hMM'.symm }
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, card_gauParamTuples hlam]

/-! ### Canonical Generalized Gau Map ($\lambda = 2 + 2w$) and Matrix $\mathscr{M}$ -/

/-- Canonical parameter tuple (`λ = 2+2w`) specifying Matrix $\mathscr{M}$:
`a₁₁ = 2+2w, a₂₂ = 2w, a₁₄ = 1+w, a₂₃ = 3+w, a₁₂ = 1, a₁₃ = w`. -/
@[expose] def canonGauMatrix : Fin 4 → Fin 4 → ZMod 4 × ZMod 4 :=
  gauMatrixOfTuple (2, 2) (2, 2) (0, 2) (1, 1) (3, 1) (1, 0) (0, 1)

theorem isGauMatrixFor_canonGauMatrix : IsGauMatrixFor (2, 2) canonGauMatrix := by
  refine gauMatrixOfTuple_bijective_and_symm (by decide) ?_
  unfold IsValidGauTuple
  decide

/-- Forward coordinate map `Fin 4 × Fin 4 → RingTheta θ` of the canonical Matrix $\mathscr{M}$. -/
@[expose] def gauMatrix (θ : ZMod 4 × ZMod 4) (i j : Fin 4) : RingTheta θ :=
  mkR θ (canonGauMatrix i j).1 (canonGauMatrix i j).2

/-- Inverse lookup sending a pair `(a, b) : ZMod 4 × ZMod 4` to its unique matrix indices
`Fin 4 × Fin 4` in `canonGauMatrix`. -/
@[expose] def gauCoordToIdx (p : ZMod 4 × ZMod 4) : Fin 4 × Fin 4 :=
  match p with
  | (2, 2) => (0, 0)
  | (1, 0) => (0, 1)
  | (0, 1) => (0, 2)
  | (1, 1) => (0, 3)
  | (3, 0) => (1, 0)
  | (0, 2) => (1, 1)
  | (3, 1) => (1, 2)
  | (2, 1) => (1, 3)
  | (0, 3) => (2, 0)
  | (1, 3) => (2, 1)
  | (2, 0) => (2, 2)
  | (1, 2) => (2, 3)
  | (3, 3) => (3, 0)
  | (2, 3) => (3, 1)
  | (3, 2) => (3, 2)
  | (0, 0) => (3, 3)

theorem canonGauMatrix_gauCoordToIdx (p : ZMod 4 × ZMod 4) :
    canonGauMatrix (gauCoordToIdx p).1 (gauCoordToIdx p).2 = p := by
  revert p
  decide

theorem gauCoordToIdx_canonGauMatrix (i j : Fin 4) :
    gauCoordToIdx (canonGauMatrix i j) = (i, j) := by
  revert i j
  decide

/-- The Generalized Gau Map $\phi : \mathcal{R}_\theta \to \Sigma_{DNA} \times \Sigma_{DNA}$. -/
@[expose] def gauPair (θ : ZMod 4 × ZMod 4) (x : RingTheta θ) : DnaBase × DnaBase :=
  let idx := gauCoordToIdx (x.re, x.im)
  (DnaBase.ofFin4 idx.1, DnaBase.ofFin4 idx.2)

/-- Inverse of the Generalized Gau Map
$\phi^{-1} : \Sigma_{DNA} \times \Sigma_{DNA} \to \mathcal{R}_\theta$. -/
@[expose] def gauPairInv (θ : ZMod 4 × ZMod 4) (p : DnaBase × DnaBase) : RingTheta θ :=
  gauMatrix θ (DnaBase.toFin4 p.1) (DnaBase.toFin4 p.2)

@[simp] theorem gauPairInv_gauPair (θ : ZMod 4 × ZMod 4) (x : RingTheta θ) :
    gauPairInv θ (gauPair θ x) = x := by
  rw [gauPairInv, gauPair]
  simp only [DnaBase.toFin4_ofFin4]
  have h := canonGauMatrix_gauCoordToIdx (x.re, x.im)
  ext
  · exact congrArg Prod.fst h
  · exact congrArg Prod.snd h

@[simp] theorem gauPair_gauPairInv (θ : ZMod 4 × ZMod 4) (p : DnaBase × DnaBase) :
    gauPair θ (gauPairInv θ p) = p := by
  rw [gauPair, gauPairInv, gauMatrix]
  have h : gauCoordToIdx (canonGauMatrix (DnaBase.toFin4 p.1) (DnaBase.toFin4 p.2)) =
      (DnaBase.toFin4 p.1, DnaBase.toFin4 p.2) :=
    gauCoordToIdx_canonGauMatrix (DnaBase.toFin4 p.1) (DnaBase.toFin4 p.2)
  rcases p with ⟨b₁, b₂⟩
  simp only [mkR_re, mkR_im]
  rw [h]
  simp

/-- Bundled bijection $\phi : \mathcal{R}_\theta \simeq \Sigma_{DNA} \times \Sigma_{DNA}$. -/
@[expose] def gauEquiv (θ : ZMod 4 × ZMod 4) : RingTheta θ ≃ DnaBase × DnaBase where
  toFun := gauPair θ
  invFun := gauPairInv θ
  left_inv := gauPairInv_gauPair θ
  right_inv := gauPair_gauPairInv θ

theorem gauPair_bijective (θ : ZMod 4 × ZMod 4) : Function.Bijective (gauPair θ) :=
  (gauEquiv θ).bijective

@[simp] theorem gauPair_three_mul (θ : ZMod 4 × ZMod 4) (x : RingTheta θ) :
    gauPair θ (3 * x) = revDnaPair (gauPair θ x) := by
  have h : ∀ p : ZMod 4 × ZMod 4, gauCoordToIdx (3 • p) =
      ((gauCoordToIdx p).2, (gauCoordToIdx p).1) := by decide
  have h3re : (3 * x).re = 3 * x.re := by
    have hre : (3 : RingTheta θ).re = 3 := by rfl
    have him : (3 : RingTheta θ).im = 0 := by rfl
    simp [hre, him]
  have h3im : (3 * x).im = 3 * x.im := by
    have hre : (3 : RingTheta θ).re = 3 := by rfl
    have him : (3 : RingTheta θ).im = 0 := by rfl
    simp [hre, him, mul_comm]
  have h3 : ((3 * x).re, (3 * x).im) = 3 • (x.re, x.im) := by
    ext <;> simp [h3re, h3im, nsmul_eq_mul]
  rw [gauPair, h3, h (x.re, x.im), revDnaPair, gauPair]

@[simp] theorem gauPair_add_two_add_two_w (θ : ZMod 4 × ZMod 4) (x : RingTheta θ) :
    gauPair θ (x + (2 + 2 * wElem θ)) = compDnaPair (gauPair θ x) := by
  have h : ∀ p : ZMod 4 × ZMod 4, gauCoordToIdx (p + (2, 2)) =
      (3 - (gauCoordToIdx p).1, 3 - (gauCoordToIdx p).2) := by decide
  have ha : ((x + (2 + 2 * wElem θ)).re, (x + (2 + 2 * wElem θ)).im) =
      (x.re, x.im) + (2, 2) := by
    have hre2 : (2 : RingTheta θ).re = 2 := by rfl
    have him2 : (2 : RingTheta θ).im = 0 := by rfl
    ext <;> simp [wElem_def, hre2, him2]
  rw [gauPair, ha, h (x.re, x.im), compDnaPair, gauPair]
  simp

/-- Vector Generalized Gau Map $\phi : \mathcal{R}_\theta^n \to \Sigma_{DNA}^{2n}$, mapping
`x i` to `(φ(x i).1, φ(x i).2)` at positions `2*i, 2*i + 1`. -/
@[expose] def gauVec (θ : ZMod 4 × ZMod 4) {n : ℕ} (x : Fin n → RingTheta θ) :
    Fin (2 * n) → DnaBase :=
  fun k ↦
    if k.1 % 2 = 0 then (gauPair θ (x ⟨k.1 / 2, by have := k.isLt; omega⟩)).1
    else (gauPair θ (x ⟨k.1 / 2, by have := k.isLt; omega⟩)).2

/-- Inverse of `gauVec`: $\phi^{-1} : \Sigma_{DNA}^{2n} \to \mathcal{R}_\theta^n$. -/
@[expose] def gauVecInv (θ : ZMod 4 × ZMod 4) {n : ℕ} (y : Fin (2 * n) → DnaBase) :
    Fin n → RingTheta θ :=
  fun i ↦ gauPairInv θ (y ⟨2 * i.1, by have := i.isLt; omega⟩,
    y ⟨2 * i.1 + 1, by have := i.isLt; omega⟩)

@[simp] theorem gauVecInv_gauVec (θ : ZMod 4 × ZMod 4) {n : ℕ} (x : Fin n → RingTheta θ) :
    gauVecInv θ (gauVec θ x) = x := by
  ext i
  · rw [gauVecInv, gauVec, gauVec]
    have h0 : (2 * i.1) % 2 = 0 := by omega
    have h1 : (2 * i.1 + 1) % 2 ≠ 0 := by omega
    have hd0 : (2 * i.1) / 2 = i.1 := by omega
    have hd1 : (2 * i.1 + 1) / 2 = i.1 := by omega
    simp only [h0, ↓reduceIte, h1, hd0, hd1, Fin.eta, Prod.mk.eta, gauPairInv_gauPair]
  · rw [gauVecInv, gauVec, gauVec]
    have h0 : (2 * i.1) % 2 = 0 := by omega
    have h1 : (2 * i.1 + 1) % 2 ≠ 0 := by omega
    have hd0 : (2 * i.1) / 2 = i.1 := by omega
    have hd1 : (2 * i.1 + 1) / 2 = i.1 := by omega
    simp only [h0, ↓reduceIte, h1, hd0, hd1, Fin.eta, Prod.mk.eta, gauPairInv_gauPair]

@[simp] theorem gauVec_gauVecInv (θ : ZMod 4 × ZMod 4) {n : ℕ} (y : Fin (2 * n) → DnaBase) :
    gauVec θ (gauVecInv θ y) = y := by
  ext k
  have hklt := k.isLt
  rw [gauVec, gauVecInv, gauPair_gauPairInv]
  split_ifs with hk
  · have heq : (⟨2 * (k.1 / 2), by omega⟩ : Fin (2 * n)) = k := Fin.ext (by dsimp; omega)
    exact congrArg y heq
  · have heq : (⟨2 * (k.1 / 2) + 1, by omega⟩ : Fin (2 * n)) = k := Fin.ext (by dsimp; omega)
    exact congrArg y heq

/-- Bundled equivalence `gauVecEquiv θ n : (Fin n → RingTheta θ) ≃ (Fin (2 * n) → DnaBase)`. -/
@[expose] def gauVecEquiv (θ : ZMod 4 × ZMod 4) (n : ℕ) :
    (Fin n → RingTheta θ) ≃ (Fin (2 * n) → DnaBase) where
  toFun := gauVec θ
  invFun := gauVecInv θ
  left_inv := gauVecInv_gauVec θ
  right_inv := gauVec_gauVecInv θ

theorem gauVec_bijective (θ : ZMod 4 × ZMod 4) (n : ℕ) :
    Function.Bijective (gauVec θ (n := n)) :=
  (gauVecEquiv θ n).bijective

theorem gauVec_injective (θ : ZMod 4 × ZMod 4) (n : ℕ) :
    Function.Injective (gauVec θ (n := n)) :=
  (gauVecEquiv θ n).injective

@[simp] theorem gauVec_inj {θ : ZMod 4 × ZMod 4} {n : ℕ} {x y : Fin n → RingTheta θ} :
    gauVec θ x = gauVec θ y ↔ x = y :=
  (gauVec_injective θ n).eq_iff

private lemma rev_mod_two {n : ℕ} (k : Fin (2 * n)) :
    (Fin.rev k).1 / 2 = n - 1 - k.1 / 2 ∧
      ((Fin.rev k).1 % 2 = 0 ↔ k.1 % 2 ≠ 0) := by
  have hk := k.isLt
  have hr : (Fin.rev k).1 = 2 * n - (k.1 + 1) := Fin.val_rev k
  omega

/-- Key reverse identity on vectors: $\phi(\mathbf{x})^r = \phi(3\mathbf{x}^r)$. -/
@[simp] theorem revWord_gauVec (θ : ZMod 4 × ZMod 4) {n : ℕ} (x : Fin n → RingTheta θ) :
    revWord (gauVec θ x) = gauVec θ ((3 : RingTheta θ) • revWord x) := by
  ext k
  obtain ⟨hdiv, hmod⟩ := rev_mod_two k
  rw [revWord_apply, gauVec, gauVec]
  have hrev_idx : (⟨(Fin.rev k).1 / 2, by have := (Fin.rev k).isLt; omega⟩ : Fin n) =
      Fin.rev ⟨k.1 / 2, by have := k.isLt; omega⟩ := by
    apply Fin.ext
    change (Fin.rev k).1 / 2 = (Fin.rev ⟨k.1 / 2, _⟩).1
    rw [hdiv, Fin.val_rev]
    dsimp
    omega
  simp only [Pi.smul_apply, smul_eq_mul, revWord_apply, gauPair_three_mul, revDnaPair]
  have hsub : x ⟨(Fin.rev k).1 / 2, by have := (Fin.rev k).isLt; omega⟩ =
      x (Fin.rev ⟨k.1 / 2, by have := k.isLt; omega⟩) :=
    congrArg x hrev_idx
  rw [hsub]
  split_ifs with h1 h2 h2
  · exfalso; exact (hmod.mp h1) h2
  · rfl
  · rfl
  · exfalso; exact h1 (hmod.mpr h2)

/-- Key complement identity on vectors:
$\phi(\mathbf{x})^c = \phi(\mathbf{x} + \mathbf{2+2w})$. -/
@[simp] theorem compWord_gauVec (θ : ZMod 4 × ZMod 4) {n : ℕ} (x : Fin n → RingTheta θ) :
    compWord (gauVec θ x) = gauVec θ (x + fun _ ↦ 2 + 2 * wElem θ) := by
  ext k
  simp only [compWord_apply, gauVec, Pi.add_apply, gauPair_add_two_add_two_w, compDnaPair]
  split_ifs <;> rfl

/-- Key reverse-complement identity on vectors:
$\phi(\mathbf{x})^{rc} = \phi(3\mathbf{x}^r + \mathbf{2+2w})$. -/
@[simp] theorem rcWord_gauVec (θ : ZMod 4 × ZMod 4) {n : ℕ} (x : Fin n → RingTheta θ) :
    rcWord (gauVec θ x) =
      gauVec θ ((3 : RingTheta θ) • revWord x + fun _ ↦ 2 + 2 * wElem θ) := by
  rw [rcWord_eq_compWord_revWord, revWord_gauVec, compWord_gauVec]

/-! ### Generalized Gau Distance, Metric Axioms, and Hamming Isometry -/

/-- Elementwise Generalized Gau Distance $d_{G(\theta)}(x, y)$ on `RingTheta θ` via Matrix
$\mathscr{M}$ index differences `min 1 (i + 3 * i') + min 1 (j + 3 * j')` in `ZMod 4`. -/
@[expose] def gauDist (θ : ZMod 4 × ZMod 4) (x y : RingTheta θ) : ℕ :=
  let px := gauCoordToIdx (x.re, x.im)
  let py := gauCoordToIdx (y.re, y.im)
  min 1 ((px.1 + 3 * py.1 : Fin 4).1) + min 1 ((px.2 + 3 * py.2 : Fin 4).1)

/-- Vector Generalized Gau Distance $d_{G(\theta)}(\mathbf{x}, \mathbf{y}) =
\sum_i d_{G(\theta)}(x_i, y_i)$ on `Fin n → RingTheta θ`. -/
@[expose] def gauVecDist (θ : ZMod 4 × ZMod 4) {n : ℕ} (x y : Fin n → RingTheta θ) : ℕ :=
  ∑ i : Fin n, gauDist θ (x i) (y i)

/-- Single-coordinate Hamming isometry (`d_{G(\theta)}(x, y) = d_H(\phi(x), \phi(y))`). -/
theorem gauDist_eq_hammingDist_pair (θ : ZMod 4 × ZMod 4) (x y : RingTheta θ) :
    gauDist θ x y =
      (if (gauPair θ x).1 ≠ (gauPair θ y).1 then 1 else 0) +
      (if (gauPair θ x).2 ≠ (gauPair θ y).2 then 1 else 0) := by
  have h : ∀ p q : ZMod 4 × ZMod 4,
      let px := gauCoordToIdx p
      let py := gauCoordToIdx q
      min 1 ((px.1 + 3 * py.1 : Fin 4).1) + min 1 ((px.2 + 3 * py.2 : Fin 4).1) =
        (if DnaBase.ofFin4 px.1 ≠ DnaBase.ofFin4 py.1 then 1 else 0) +
        (if DnaBase.ofFin4 px.2 ≠ DnaBase.ofFin4 py.2 then 1 else 0) := by decide
  exact h (x.re, x.im) (y.re, y.im)

theorem gauDist_le_two (θ : ZMod 4 × ZMod 4) (x y : RingTheta θ) : gauDist θ x y ≤ 2 := by
  rw [gauDist_eq_hammingDist_pair]
  split_ifs <;> omega

theorem gauDist_self (θ : ZMod 4 × ZMod 4) (x : RingTheta θ) : gauDist θ x x = 0 := by
  simp [gauDist_eq_hammingDist_pair]

theorem gauDist_eq_zero_iff (θ : ZMod 4 × ZMod 4) (x y : RingTheta θ) :
    gauDist θ x y = 0 ↔ x = y := by
  rw [gauDist_eq_hammingDist_pair]
  constructor
  · intro h
    have h1 : (gauPair θ x).1 = (gauPair θ y).1 := by
      by_contra hne; simp [hne] at h
    have h2 : (gauPair θ x).2 = (gauPair θ y).2 := by
      by_contra hne; simp [hne] at h
    exact (gauPair_bijective θ).1 (Prod.ext h1 h2)
  · rintro rfl; simp

theorem gauDist_comm (θ : ZMod 4 × ZMod 4) (x y : RingTheta θ) :
    gauDist θ x y = gauDist θ y x := by
  simp only [gauDist_eq_hammingDist_pair, ne_comm]

theorem gauDist_triangle (θ : ZMod 4 × ZMod 4) (x y z : RingTheta θ) :
    gauDist θ x z ≤ gauDist θ x y + gauDist θ y z := by
  simp only [gauDist_eq_hammingDist_pair]
  split_ifs <;> simp_all

/-- `gauVecDist θ` is zero on identical words (`d_{G(\theta)}(x, x) = 0`). -/
theorem gauVecDist_self (θ : ZMod 4 × ZMod 4) {n : ℕ} (x : Fin n → RingTheta θ) :
    gauVecDist θ x x = 0 := by
  simp [gauVecDist, gauDist_self]

theorem gauVecDist_eq_zero_iff (θ : ZMod 4 × ZMod 4) {n : ℕ} (x y : Fin n → RingTheta θ) :
    gauVecDist θ x y = 0 ↔ x = y := by
  simp only [gauVecDist, Finset.sum_eq_zero_iff, Finset.mem_univ, true_implies,
    gauDist_eq_zero_iff, funext_iff]

theorem gauVecDist_comm (θ : ZMod 4 × ZMod 4) {n : ℕ} (x y : Fin n → RingTheta θ) :
    gauVecDist θ x y = gauVecDist θ y x := by
  simp only [gauVecDist, gauDist_comm]

theorem gauVecDist_triangle (θ : ZMod 4 × ZMod 4) {n : ℕ} (x y z : Fin n → RingTheta θ) :
    gauVecDist θ x z ≤ gauVecDist θ x y + gauVecDist θ y z := by
  simp only [gauVecDist, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ gauDist_triangle θ (x i) (y i) (z i)

theorem gauVecDist_le_two_mul (θ : ZMod 4 × ZMod 4) {n : ℕ} (x y : Fin n → RingTheta θ) :
    gauVecDist θ x y ≤ 2 * n := by
  calc gauVecDist θ x y = ∑ i : Fin n, gauDist θ (x i) (y i) := rfl
    _ ≤ ∑ _i : Fin n, 2 := Finset.sum_le_sum fun i _ ↦ gauDist_le_two θ (x i) (y i)
    _ = 2 * n := by simp [mul_comm]

/-- The Generalized Gau Map
$\phi : (\mathcal{R}_\theta^n, d_{G(\theta)}) \to (\Sigma_{DNA}^{2n}, d_H)$ is an isometry. -/
theorem hammingDist_gauVec (θ : ZMod 4 × ZMod 4) {n : ℕ} (x y : Fin n → RingTheta θ) :
    hammingDist (gauVec θ x) (gauVec θ y) = gauVecDist θ x y := by
  classical
  have hsum : ∀ m (f g : Fin (2 * m) → DnaBase),
      (Finset.univ.filter fun k : Fin (2 * m) ↦ f k ≠ g k).card =
        ∑ i : Fin m, ((if f ⟨2 * i.1, by have := i.isLt; omega⟩ ≠
            g ⟨2 * i.1, by have := i.isLt; omega⟩ then 1 else 0) +
          (if f ⟨2 * i.1 + 1, by have := i.isLt; omega⟩ ≠
            g ⟨2 * i.1 + 1, by have := i.isLt; omega⟩ then 1 else 0)) := by
    intro m f g
    let e : Fin m × Fin 2 ≃ Fin (2 * m) :=
      { toFun := fun ⟨i, j⟩ ↦ ⟨2 * i.1 + j.1, by have := i.isLt; have := j.isLt; omega⟩
        invFun := fun k ↦ (⟨k.1 / 2, by have := k.isLt; omega⟩, ⟨k.1 % 2, by omega⟩)
        left_inv := fun ⟨i, j⟩ ↦ by
          have hi := i.isLt
          have hj := j.isLt
          exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
        right_inv := fun k ↦ by
          have hk := k.isLt
          exact Fin.ext (by dsimp; omega) }
    rw [Finset.card_filter,
      ← Fintype.sum_equiv e (fun p ↦ if f (e p) ≠ g (e p) then 1 else 0)
        (fun k ↦ if f k ≠ g k then 1 else 0) (fun _ ↦ rfl)]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, e]
    simp
  rw [hammingDist, hsum n (gauVec θ x) (gauVec θ y), gauVecDist]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [gauDist_eq_hammingDist_pair]
  simp [gauVec, show (2 * i.1) % 2 = 0 by omega, show (2 * i.1 + 1) / 2 = i.1 by omega,
    show (2 * i.1) / 2 = i.1 by omega]

/-! ### Algebraic Reverse & Complement Characterizations -/

/-- For any code $C \subseteq \mathcal{R}_\theta^n$, $\phi(C)$ is reversible if and only if
$\phi^{-1}(\phi(\mathbf{x})^r) \in C$ for all $\mathbf{x} \in C$. -/
theorem isReversibleDnaCode_image_iff (θ : ZMod 4 × ZMod 4) {n : ℕ}
    (C : Set (Fin n → RingTheta θ)) :
    IsReversibleDnaCode (gauVec θ '' C) ↔
      ∀ x ∈ C, gauVecInv θ (revWord (gauVec θ x)) ∈ C := by
  constructor
  · intro h x hx
    obtain ⟨y, hyC, hy⟩ := h (gauVec θ x) ⟨x, hx, rfl⟩
    have hy' : gauVecInv θ (revWord (gauVec θ x)) = y := by
      rw [← hy, gauVecInv_gauVec]
    exact hy' ▸ hyC
  · intro h y hy
    rcases hy with ⟨x, hx, rfl⟩
    exact ⟨gauVecInv θ (revWord (gauVec θ x)), h x hx, gauVec_gauVecInv θ _⟩

/-- For any code $C \subseteq \mathcal{R}_\theta^n$, $\phi(C)$ is complement if and only if
$\phi^{-1}(\phi(\mathbf{x})^c) \in C$ for all $\mathbf{x} \in C$. -/
theorem isComplementDnaCode_image_iff (θ : ZMod 4 × ZMod 4) {n : ℕ}
    (C : Set (Fin n → RingTheta θ)) :
    IsComplementDnaCode (gauVec θ '' C) ↔
      ∀ x ∈ C, gauVecInv θ (compWord (gauVec θ x)) ∈ C := by
  constructor
  · intro h x hx
    obtain ⟨y, hyC, hy⟩ := h (gauVec θ x) ⟨x, hx, rfl⟩
    have hy' : gauVecInv θ (compWord (gauVec θ x)) = y := by
      rw [← hy, gauVecInv_gauVec]
    exact hy' ▸ hyC
  · intro h y hy
    rcases hy with ⟨x, hx, rfl⟩
    exact ⟨gauVecInv θ (compWord (gauVec θ x)), h x hx, gauVec_gauVecInv θ _⟩

/-- For any finite linear combination $\sum_i a_i \mathbf{x}_i$ over $\mathcal{R}_\theta$,
$(\sum_i a_i \mathbf{x}_i)^r = \sum_i a_i \mathbf{x}_i^r$. -/
theorem revWord_sum_smul {θ : ZMod 4 × ZMod 4} {ι : Type*} (s : Finset ι) {n : ℕ}
    (a : ι → RingTheta θ) (x : ι → Fin n → RingTheta θ) :
    revWord (∑ i ∈ s, a i • x i) = ∑ i ∈ s, a i • revWord (x i) := by
  simp

/-- For a linear combination $\sum_{i \in s} a_i \mathbf{x}_i$,
$\phi^{-1}(\phi(\sum_i a_i \mathbf{x}_i)^r) = \sum_i a_i \phi^{-1}(\phi(\mathbf{x}_i)^r)$. -/
theorem gauVecInv_revWord_gauVec_sum_smul (θ : ZMod 4 × ZMod 4) {ι : Type*}
    (s : Finset ι) {n : ℕ}
    (a : ι → RingTheta θ) (x : ι → Fin n → RingTheta θ) :
    gauVecInv θ (revWord (gauVec θ (∑ i ∈ s, a i • x i))) =
      ∑ i ∈ s, a i • gauVecInv θ (revWord (gauVec θ (x i))) := by
  simp only [revWord_gauVec, gauVecInv_gauVec, revWord_sum, revWord_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_smul, smul_smul, mul_comm (a i) (3 : RingTheta θ)]

/-- For any generator matrix $G_\theta$, $\phi(\langle G_\theta \rangle)$ satisfies the reverse
constraint if and only if $\phi^{-1}(\phi(\mathbf{x})^r) \in \langle G_\theta \rangle$ for
every row $\mathbf{x}$ of $G_\theta$. -/
theorem isReversibleDnaCode_rowSpanCode_iff {θ : ZMod 4 × ZMod 4} {ρ : Type*} [Fintype ρ]
    {n : ℕ} (G : Matrix ρ (Fin n) (RingTheta θ)) :
    IsReversibleDnaCode (gauVec θ '' (rowSpanCode G : Set (Fin n → RingTheta θ))) ↔
      ∀ r : ρ, gauVecInv θ (revWord (gauVec θ (G.row r))) ∈ rowSpanCode G := by
  rw [isReversibleDnaCode_image_iff]
  constructor
  · intro h r
    exact h (G.row r) (row_mem_rowSpanCode G r)
  · intro h x hx
    obtain ⟨a, rfl⟩ := mem_rowSpanCode_iff.mp hx
    have hsum : a ᵥ* G = ∑ r : ρ, a r • G.row r := by
      ext c <;> simp [Matrix.vecMul_apply, dotProduct, Finset.sum_apply, Matrix.row_apply]
    rw [hsum, gauVecInv_revWord_gauVec_sum_smul]
    exact Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _ (h r)

/-- Constant vector `(c, ..., c)` in `Fin n → R`. -/
@[expose] def constVec {R : Type*} {n : ℕ} (c : R) : Fin n → R := fun _ ↦ c

/-- For any linear code $C$, the DNA code $\phi(C)$ satisfies the complement constraint if and only
if $\mathbf{2+2w} \in C$. -/
theorem isComplementDnaCode_linearCode_iff {θ : ZMod 4 × ZMod 4} {n : ℕ}
    (C : LinearCode (RingTheta θ) (Fin n)) :
    IsComplementDnaCode (gauVec θ '' (C : Set (Fin n → RingTheta θ))) ↔
      constVec (2 + 2 * wElem θ) ∈ C := by
  rw [isComplementDnaCode_image_iff]
  constructor
  · intro h
    have h0 := h 0 C.zero_mem
    simp only [compWord_gauVec, zero_add, gauVecInv_gauVec] at h0
    exact h0
  · intro h x hx
    simp only [compWord_gauVec, gauVecInv_gauVec]
    exact C.add_mem hx h

/-- Complement shift identity for the vector Generalized Gau Map `gauVecOfMatrix` induced by any
matrix `M` satisfying `IsGauMatrixFor lam M`. -/
theorem compWord_gauVecOfMatrix {θ : ZMod 4 × ZMod 4} {lam : ZMod 4 × ZMod 4}
    {M : Fin 4 → Fin 4 → ZMod 4 × ZMod 4} (hM : IsGauMatrixFor lam M) {n : ℕ}
    (x : Fin n → RingTheta θ) :
    compWord (gauVecOfMatrix θ M hM.1 x) =
      gauVecOfMatrix θ M hM.1 (x + constVec (mkR θ lam.1 lam.2)) := by
  ext k
  simp only [compWord_apply, gauVecOfMatrix, Pi.add_apply, constVec,
    gauPairOfMatrix_add_lam hM, compDnaPair]
  split_ifs <;> rfl

/-- For any valid Generalized Gau Matrix `M` satisfying `IsGauMatrixFor lam M`, the DNA image
`gauVecOfMatrix θ M hM.1 '' C` of a linear code `C` is complement if and only if
`constVec (mkR θ lam.1 lam.2) ∈ C`. -/
theorem isComplementDnaCode_gauVecOfMatrix_iff {n : ℕ} {θ : ZMod 4 × ZMod 4}
    {lam : ZMod 4 × ZMod 4} (M : Fin 4 → Fin 4 → ZMod 4 × ZMod 4)
    (hM : IsGauMatrixFor lam M) (C : LinearCode (RingTheta θ) (Fin n)) :
    IsComplementDnaCode (gauVecOfMatrix θ M hM.1 '' (C : Set (Fin n → RingTheta θ))) ↔
      constVec (mkR θ lam.1 lam.2) ∈ C := by
  have hbij := gauVecOfMatrix_bijective θ M hM.1 n
  constructor
  · intro h
    obtain ⟨y, hyC, hy⟩ := h (gauVecOfMatrix θ M hM.1 0) ⟨0, C.zero_mem, rfl⟩
    rw [compWord_gauVecOfMatrix hM 0, zero_add] at hy
    exact (hbij.1 hy) ▸ hyC
  · intro h y hy
    rcases hy with ⟨x, hx, rfl⟩
    exact ⟨x + constVec (mkR θ lam.1 lam.2), C.add_mem hx h,
      (compWord_gauVecOfMatrix hM x).symm⟩

/-- If $G$ is a generator matrix over `RingTheta θ` whose rows satisfy the reverse condition and
whose row span contains $\mathbf{2+2w}$, then $\phi(\langle G \rangle)$ has length $2n$,
cardinality $|C|$, identical minimum Hamming distance to the minimum Generalized Gau distance of
$\langle G \rangle$, and is reversible, complement, and reversible-complement. -/
theorem dnaCode_properties_of_rowSpanCode {θ : ZMod 4 × ZMod 4} {ρ : Type*} [Fintype ρ]
    {n : ℕ} (G : Matrix ρ (Fin n) (RingTheta θ))
    (hrev : ∀ r : ρ, gauVecInv θ (revWord (gauVec θ (G.row r))) ∈ rowSpanCode G)
    (hcomp : constVec (2 + 2 * wElem θ) ∈ rowSpanCode G) :
    Nat.card (gauVec θ '' (rowSpanCode G : Set (Fin n → RingTheta θ))) =
        Nat.card (rowSpanCode G) ∧
      IsReversibleDnaCode (gauVec θ '' (rowSpanCode G : Set (Fin n → RingTheta θ))) ∧
      IsComplementDnaCode (gauVec θ '' (rowSpanCode G : Set (Fin n → RingTheta θ))) ∧
      IsReversibleComplementDnaCode
        (gauVec θ '' (rowSpanCode G : Set (Fin n → RingTheta θ))) ∧
      ∀ x ∈ rowSpanCode G, ∀ y ∈ rowSpanCode G,
        hammingDist (gauVec θ x) (gauVec θ y) = gauVecDist θ x y := by
  have hr : IsReversibleDnaCode (gauVec θ '' (rowSpanCode G : Set (Fin n → RingTheta θ))) :=
    (isReversibleDnaCode_rowSpanCode_iff G).mpr hrev
  have hc : IsComplementDnaCode (gauVec θ '' (rowSpanCode G : Set (Fin n → RingTheta θ))) :=
    (isComplementDnaCode_linearCode_iff (rowSpanCode G)).mpr hcomp
  refine ⟨Nat.card_image_of_injective (gauVec_injective θ n) _,
    hr, hc, isReversibleComplementDnaCode_of_reversible_of_complement hr hc,
    fun x _ y _ ↦ hammingDist_gauVec θ x y⟩

end Papers.arxiv_2110_09089

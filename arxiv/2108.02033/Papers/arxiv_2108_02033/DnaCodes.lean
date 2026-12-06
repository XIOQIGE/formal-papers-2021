module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrian Korban, Serap Sahinkaya, Deniz
   Ustun, "Reversible $G^k$-Codes with Applications to DNA Codes", arXiv:2108.02033 (v1),
   https://arxiv.org/abs/2108.02033. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Fin.Rev
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.InformationTheory.Hamming
import Mathlib.Tactic.Linter.Style
import TauCeti.InformationTheory.Hamming

/-!
# Linear Codes, DNA Codes, and Weight Enumerators

This module formalizes Section 2.1 of Korban, Sahinkaya, and Ustun
(`arXiv:2108.02033v1`). It defines the four-nucleotide DNA alphabet $S_{D_4} = \{A, T, C, G\}$,
the Watson--Crick complement, word reversal and reverse-complement operations, GC-weight, the
four DNA code design constraints (Hamming distance, reverse, reverse-complement, and fixed
GC-content), the canonical bijection $\eta : \mathbb{F}_4 \simeq S_{D_4}$, complete and
GC-weight enumerators, and the identity $A_4^{RC}(n, d) = A_4^{R}(n, d)$ for even length $n$.

## Main declarations

* `Papers.arxiv_2108_02033.DnaBase`, `DnaBase.complement`: the DNA alphabet $\{A, T, C, G\}$
  and its involutive Watson--Crick complement.
* `Papers.arxiv_2108_02033.reverseWord`, `Papers.arxiv_2108_02033.dnaComplement`,
  `Papers.arxiv_2108_02033.dnaRevComp`, `Papers.arxiv_2108_02033.gcWeight`: word-level
  reversal, complement, reverse-complement, and GC-content weight.
* `Papers.arxiv_2108_02033.SatisfiesHammingConstraint`,
  `Papers.arxiv_2108_02033.SatisfiesReverseConstraint`,
  `Papers.arxiv_2108_02033.SatisfiesRevCompConstraint`,
  `Papers.arxiv_2108_02033.SatisfiesFixedGCConstraint`: the four DNA code constraints.
* `Papers.arxiv_2108_02033.f4Omega`, `Papers.arxiv_2108_02033.eta`,
  `Papers.arxiv_2108_02033.etaWord`: the canonical bijection $\mathbb{F}_4 \simeq S_{D_4}$
  intertwining $+ 1$ with Watson--Crick complementation.
* `Papers.arxiv_2108_02033.completeWeightEnumerator`,
  `Papers.arxiv_2108_02033.gcWeightEnumerator`,
  `Papers.arxiv_2108_02033.gcWeightEnumerator_eq_sum_gcWeight`: complete and GC-weight
  enumerators over $\mathbb{F}_4$.
* `Papers.arxiv_2108_02033.maxDnaCardR`, `Papers.arxiv_2108_02033.maxDnaCardRC`,
  `Papers.arxiv_2108_02033.maxDnaCardGC`, `Papers.arxiv_2108_02033.maxDnaCardRCGC`,
  `Papers.arxiv_2108_02033.maxDnaCardRC_eq_maxDnaCardR_of_even`: maximum DNA code sizes and
  equality $A_4^{RC}(n, d) = A_4^{R}(n, d)$ for even $n$.

## Source correspondence

* `main.tex`:
  * Section 2.1 (lines 58--93): `DnaBase`, `DnaBase.complement`,
    `reverseWord`, `dnaComplement`, `dnaRevComp`, `gcWeight`, `SatisfiesHammingConstraint`,
    `SatisfiesReverseConstraint`, `SatisfiesRevCompConstraint`, `SatisfiesFixedGCConstraint`,
    `eta`, `etaWord`, `completeWeightEnumerator`, `gcWeightEnumerator`.
  * Eq. (2.1) (lines 90--92): `maxDnaCardRC_eq_maxDnaCardR_of_even`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2108_02033

open Finset MvPolynomial TauCeti

/-! ### DNA Alphabet and Word Operations -/

/-- The four-nucleotide DNA alphabet $S_{D_4} = \{A, T, C, G\}$. -/
inductive DnaBase : Type
  | A : DnaBase
  | T : DnaBase
  | C : DnaBase
  | G : DnaBase
  deriving DecidableEq, Repr

namespace DnaBase

/-- Enumeration of all four DNA bases. -/
@[nolint defsWithUnderscore]
def all : List DnaBase := [DnaBase.A, DnaBase.T, DnaBase.C, DnaBase.G]

@[nolint defsWithUnderscore]
instance : Fintype DnaBase where
  elems := ⟨[DnaBase.A, DnaBase.T, DnaBase.C, DnaBase.G], by decide⟩
  complete x := by cases x <;> decide

@[simp]
theorem card_eq_four : Fintype.card DnaBase = 4 := rfl

/-- The Watson--Crick complement on DNA bases: $\hat{A}=T, \hat{T}=A, \hat{C}=G, \hat{G}=C$. -/
@[expose, nolint defsWithUnderscore]
def complement : DnaBase → DnaBase
  | .A => .T
  | .T => .A
  | .C => .G
  | .G => .C

@[simp] theorem complement_A : complement .A = .T := rfl
@[simp] theorem complement_T : complement .T = .A := rfl
@[simp] theorem complement_C : complement .C = .G := rfl
@[simp] theorem complement_G : complement .G = .C := rfl

/-- Watson--Crick complementation is an involution. -/
@[simp]
theorem complement_complement (b : DnaBase) : b.complement.complement = b := by
  cases b <;> rfl

/-- Watson--Crick complementation is injective. -/
theorem complement_injective : Function.Injective complement :=
  Function.Involutive.injective complement_complement

/-- Watson--Crick complementation is an equivalence on `DnaBase`. -/
@[nolint defsWithUnderscore]
def complementEquiv : DnaBase ≃ DnaBase where
  toFun := complement
  invFun := complement
  left_inv := complement_complement
  right_inv := complement_complement

@[simp]
theorem complementEquiv_apply (b : DnaBase) : complementEquiv b = b.complement := by
  unfold complementEquiv
  rfl

end DnaBase

/-- Reversal of a finite word $\mathbf{x} = (x_0, \dots, x_{n-1}) \mapsto (x_{n-1}, \dots, x_0)$. -/
@[expose, nolint defsWithUnderscore]
def reverseWord {α : Type*} {n : ℕ} (x : Fin n → α) : Fin n → α :=
  fun i => x (Fin.rev i)

@[simp]
theorem reverseWord_apply {α : Type*} {n : ℕ} (x : Fin n → α) (i : Fin n) :
    reverseWord x i = x (Fin.rev i) := rfl

/-- Word reversal is an involution. -/
@[simp]
theorem reverseWord_reverseWord {α : Type*} {n : ℕ} (x : Fin n → α) :
    reverseWord (reverseWord x) = x := by
  ext i
  simp

/-- Word reversal preserves Hamming distance. -/
@[simp]
theorem hammingDist_reverseWord {α : Type*} [DecidableEq α] {n : ℕ} (x y : Fin n → α) :
    hammingDist (reverseWord x) (reverseWord y) = hammingDist x y :=
  Equiv.hammingDist_comp Fin.revPerm x y

/-- Coordinatewise Watson--Crick complement $\mathbf{x}^c$ of a DNA word. -/
@[expose, nolint defsWithUnderscore]
def dnaComplement {n : ℕ} (x : Fin n → DnaBase) : Fin n → DnaBase :=
  fun i => (x i).complement

@[simp]
theorem dnaComplement_apply {n : ℕ} (x : Fin n → DnaBase) (i : Fin n) :
    dnaComplement x i = (x i).complement := rfl

/-- DNA word complementation is an involution. -/
@[simp]
theorem dnaComplement_dnaComplement {n : ℕ} (x : Fin n → DnaBase) :
    dnaComplement (dnaComplement x) = x := by
  ext i
  simp

/-- DNA word complementation preserves Hamming distance. -/
@[simp]
theorem hammingDist_dnaComplement {n : ℕ} (x y : Fin n → DnaBase) :
    hammingDist (dnaComplement x) (dnaComplement y) = hammingDist x y :=
  hammingDist_comp (fun _ => DnaBase.complement) (fun _ => DnaBase.complement_injective)

/-- Reverse-complement $\mathbf{x}^{rc} = (\mathbf{x}^r)^c$ of a DNA word. -/
@[expose, nolint defsWithUnderscore]
def dnaRevComp {n : ℕ} (x : Fin n → DnaBase) : Fin n → DnaBase :=
  dnaComplement (reverseWord x)

@[simp]
theorem dnaRevComp_apply {n : ℕ} (x : Fin n → DnaBase) (i : Fin n) :
    dnaRevComp x i = (x (Fin.rev i)).complement := rfl

/-- Reverse-complement equals complement-then-reverse. -/
theorem dnaRevComp_eq_reverseWord_dnaComplement {n : ℕ} (x : Fin n → DnaBase) :
    dnaRevComp x = reverseWord (dnaComplement x) := rfl

/-- DNA reverse-complement is an involution. -/
@[simp]
theorem dnaRevComp_dnaRevComp {n : ℕ} (x : Fin n → DnaBase) :
    dnaRevComp (dnaRevComp x) = x := by
  ext i
  simp

/-- DNA reverse-complement preserves Hamming distance. -/
@[simp]
theorem hammingDist_dnaRevComp {n : ℕ} (x y : Fin n → DnaBase) :
    hammingDist (dnaRevComp x) (dnaRevComp y) = hammingDist x y := by
  simp [dnaRevComp]

/-- The GC-weight $w_{\mathbf{x}_{DNA}}$ of a DNA word: the number of coordinates equal to $C$ or
$G$. -/
@[nolint defsWithUnderscore]
noncomputable def gcWeight {n : ℕ} (x : Fin n → DnaBase) : ℕ :=
  {i : Fin n | x i = DnaBase.C ∨ x i = DnaBase.G}.ncard

theorem gcWeight_def {n : ℕ} (x : Fin n → DnaBase) :
    gcWeight x = {i : Fin n | x i = DnaBase.C ∨ x i = DnaBase.G}.ncard := by
  unfold gcWeight
  rfl

@[simp]
theorem gcWeight_reverseWord {n : ℕ} (x : Fin n → DnaBase) :
    gcWeight (reverseWord x) = gcWeight x := by
  unfold gcWeight
  have heq : {i : Fin n | reverseWord x i = DnaBase.C ∨ reverseWord x i = DnaBase.G} =
      Fin.rev ⁻¹' {i : Fin n | x i = DnaBase.C ∨ x i = DnaBase.G} := rfl
  rw [heq]
  exact Set.ncard_preimage_of_injective_subset_range Fin.rev_bijective.injective
    (by simp [Fin.rev_bijective.surjective.range_eq])

@[simp]
theorem gcWeight_dnaComplement {n : ℕ} (x : Fin n → DnaBase) :
    gcWeight (dnaComplement x) = gcWeight x := by
  unfold gcWeight
  congr 1
  ext i
  simp only [Set.mem_ofPred_eq, dnaComplement_apply]
  cases x i <;> simp

@[simp]
theorem gcWeight_dnaRevComp {n : ℕ} (x : Fin n → DnaBase) :
    gcWeight (dnaRevComp x) = gcWeight x := by
  simp [dnaRevComp]

/-! ### DNA Code Constraints -/

/-- A DNA code `D` satisfies the Hamming distance constraint (HD) with parameter `d` if any two
distinct codewords have Hamming distance at least `d`. -/
@[expose, nolint defsWithUnderscore]
def SatisfiesHammingConstraint {n : ℕ} (D : Set (Fin n → DnaBase)) (d : ℕ) : Prop :=
  ∀ x ∈ D, ∀ y ∈ D, x ≠ y → d ≤ hammingDist x y

/-- A DNA code `D` satisfies the reverse constraint (RV) with parameter `d` if `d(x^r, y) ≥ d`
for all codewords `x, y ∈ D` (including `x = y`). -/
@[expose, nolint defsWithUnderscore]
def SatisfiesReverseConstraint {n : ℕ} (D : Set (Fin n → DnaBase)) (d : ℕ) : Prop :=
  ∀ x ∈ D, ∀ y ∈ D, d ≤ hammingDist (reverseWord x) y

/-- A DNA code `D` satisfies the reverse-complement constraint (RC) with parameter `d` if
`d(x^{rc}, y) ≥ d` for all codewords `x, y ∈ D` (including `x = y`). -/
@[expose, nolint defsWithUnderscore]
def SatisfiesRevCompConstraint {n : ℕ} (D : Set (Fin n → DnaBase)) (d : ℕ) : Prop :=
  ∀ x ∈ D, ∀ y ∈ D, d ≤ hammingDist (dnaRevComp x) y

/-- A DNA code `D` satisfies the fixed GC-content constraint (GC) with weight `w` if every
codeword has GC-weight `w`. -/
@[expose, nolint defsWithUnderscore]
def SatisfiesFixedGCConstraint {n : ℕ} (D : Set (Fin n → DnaBase)) (w : ℕ) : Prop :=
  ∀ x ∈ D, gcWeight x = w

/-! ### Canonical Correspondence $\eta : \mathbb{F}_4 \simeq S_{D_4}$ -/

/-- The four-element finite field $\mathbb{F}_4 = \mathrm{GaloisField}\ 2\ 2$. -/
@[nolint defsWithUnderscore]
abbrev F4 := GaloisField 2 2

private theorem natCard_f4 : Nat.card F4 = 4 :=
  GaloisField.card 2 2 (by decide)

theorem exists_f4Omega : ∃ ω : F4, ω ≠ 0 ∧ ω ≠ 1 := by
  classical
  let _ : Fintype F4 := Fintype.ofFinite F4
  have hcard : Fintype.card F4 = 4 := by
    rw [← Nat.card_eq_fintype_card, natCard_f4]
  have hex : ∃ y : F4, y ∉ ({0, 1} : Finset F4) := by
    by_contra! hall
    have hle : Fintype.card F4 ≤ Fintype.card ({0, 1} : Finset F4) :=
      Fintype.card_le_of_injective (fun a => (⟨a, hall a⟩ : ({0, 1} : Finset F4)))
        (fun a b h => Subtype.ext_iff.mp h)
    rw [Fintype.card_coe] at hle
    have h2 : ({0, 1} : Finset F4).card ≤ 2 := Finset.card_le_two
    omega
  obtain ⟨ω, hω⟩ := hex
  simp only [mem_insert, mem_singleton, not_or] at hω
  exact ⟨ω, hω.1, hω.2⟩

/-- A primitive element $\omega \in \mathbb{F}_4 \setminus \{0, 1\}$ satisfying
$\omega^2 + \omega + 1 = 0$. -/
@[nolint defsWithUnderscore]
noncomputable def f4Omega : F4 :=
  Classical.choose exists_f4Omega

theorem f4Omega_ne_zero : f4Omega ≠ 0 :=
  (Classical.choose_spec exists_f4Omega).1

theorem f4Omega_ne_one : f4Omega ≠ 1 :=
  (Classical.choose_spec exists_f4Omega).2

private theorem two_eq_zero_f4 : (2 : F4) = 0 :=
  CharTwo.two_eq_zero

private theorem add_self_f4 (x : F4) : x + x = 0 :=
  CharTwo.add_self_eq_zero x

private theorem eq_one_of_add_one_eq_zero {x : F4} (h : x + 1 = 0) : x = 1 := by
  calc x = x + 0 := (add_zero x).symm
    _ = x + (x + 1) := by rw [h]
    _ = (x + x) + 1 := (add_assoc x x 1).symm
    _ = 0 + 1 := by rw [add_self_f4]
    _ = 1 := zero_add 1

theorem f4Omega_sq_ne_zero : f4Omega ^ 2 ≠ 0 :=
  pow_ne_zero 2 f4Omega_ne_zero

theorem f4Omega_sq_ne_one : f4Omega ^ 2 ≠ 1 := by
  intro h
  have hsq : (f4Omega + 1) ^ 2 = 0 := by
    calc (f4Omega + 1) ^ 2 = f4Omega ^ 2 + 2 * f4Omega + 1 := by ring
      _ = 1 + 0 * f4Omega + 1 := by rw [h, two_eq_zero_f4]
      _ = 1 + 1 := by ring
      _ = 0 := add_self_f4 1
  exact f4Omega_ne_one (eq_one_of_add_one_eq_zero (eq_zero_of_pow_eq_zero hsq))

theorem f4Omega_sq_ne_f4Omega : f4Omega ^ 2 ≠ f4Omega := by
  intro h
  have hmul : f4Omega * (f4Omega + 1) = 0 := by
    calc f4Omega * (f4Omega + 1) = f4Omega ^ 2 + f4Omega := by ring
      _ = f4Omega + f4Omega := by rw [h]
      _ = 0 := add_self_f4 f4Omega
  rcases mul_eq_zero.mp hmul with h0 | h1
  · exact f4Omega_ne_zero h0
  · exact f4Omega_ne_one (eq_one_of_add_one_eq_zero h1)

theorem f4Omega_sq_add_f4Omega_add_one : f4Omega ^ 2 + f4Omega + 1 = 0 := by
  classical
  let _ : Fintype F4 := Fintype.ofFinite F4
  have hcard : Fintype.card F4 = 4 := by
    rw [← Nat.card_eq_fintype_card, natCard_f4]
  have hunits : Fintype.card F4ˣ = 3 := by
    rw [Fintype.card_units, hcard]
  let u : F4ˣ := Units.mk0 f4Omega f4Omega_ne_zero
  have hu3 : u ^ 3 = 1 := by
    rw [← hunits]
    exact pow_card_eq_one
  have hpow : f4Omega ^ 3 = 1 := Units.ext_iff.mp hu3
  have hfac : (f4Omega + 1) * (f4Omega ^ 2 + f4Omega + 1) = 0 := by
    calc (f4Omega + 1) * (f4Omega ^ 2 + f4Omega + 1)
        = f4Omega ^ 3 + 2 * f4Omega ^ 2 + 2 * f4Omega + 1 := by ring
      _ = 1 + 0 * f4Omega ^ 2 + 0 * f4Omega + 1 := by rw [hpow, two_eq_zero_f4]
      _ = 1 + 1 := by ring
      _ = 0 := add_self_f4 1
  rcases mul_eq_zero.mp hfac with h1 | h2
  · exact absurd (eq_one_of_add_one_eq_zero h1) f4Omega_ne_one
  · exact h2

@[simp]
theorem f4Omega_add_one : f4Omega + 1 = f4Omega ^ 2 := by
  have h := f4Omega_sq_add_f4Omega_add_one
  calc f4Omega + 1 = f4Omega + 1 + (f4Omega ^ 2 + f4Omega + 1) := by rw [h, add_zero]
    _ = f4Omega ^ 2 + (f4Omega + f4Omega) + (1 + 1) := by ring
    _ = f4Omega ^ 2 := by rw [add_self_f4 f4Omega, add_self_f4 1, add_zero, add_zero]

@[simp]
theorem f4Omega_sq_add_one : f4Omega ^ 2 + 1 = f4Omega := by
  have h := f4Omega_sq_add_f4Omega_add_one
  calc f4Omega ^ 2 + 1 = f4Omega ^ 2 + 1 + (f4Omega ^ 2 + f4Omega + 1) := by rw [h, add_zero]
    _ = f4Omega + (f4Omega ^ 2 + f4Omega ^ 2) + (1 + 1) := by ring
    _ = f4Omega := by rw [add_self_f4 (f4Omega ^ 2), add_self_f4 1, add_zero, add_zero]

/-- Encoding of DNA nucleotides into $\mathbb{F}_4$. -/
@[nolint defsWithUnderscore]
noncomputable def f4FromBase : DnaBase → F4
  | .A => 0
  | .T => 1
  | .C => f4Omega
  | .G => f4Omega ^ 2

theorem f4FromBase_injective : Function.Injective f4FromBase := by
  intro a b h
  cases a <;> cases b <;> simp only [f4FromBase] at h ⊢
  · exact absurd h zero_ne_one
  · exact absurd h f4Omega_ne_zero.symm
  · exact absurd h f4Omega_sq_ne_zero.symm
  · exact absurd h one_ne_zero
  · exact absurd h f4Omega_ne_one.symm
  · exact absurd h f4Omega_sq_ne_one.symm
  · exact absurd h f4Omega_ne_zero
  · exact absurd h f4Omega_ne_one
  · exact absurd h f4Omega_sq_ne_f4Omega.symm
  · exact absurd h f4Omega_sq_ne_zero
  · exact absurd h f4Omega_sq_ne_one
  · exact absurd h f4Omega_sq_ne_f4Omega

theorem f4FromBase_surjective : Function.Surjective f4FromBase := by
  classical
  let _ : Fintype F4 := Fintype.ofFinite F4
  have hcard : Fintype.card F4 = 4 := by
    rw [← Nat.card_eq_fintype_card, natCard_f4]
  have hbij : Function.Bijective f4FromBase :=
    (Fintype.bijective_iff_injective_and_card f4FromBase).mpr
      ⟨f4FromBase_injective, by simp [hcard]⟩
  exact hbij.2

/-- The canonical bijection $\eta : \mathbb{F}_4 \simeq S_{D_4}$ mapping
$0 \mapsto A$, $1 \mapsto T$, $\omega \mapsto C$, $\omega^2 \mapsto G$. -/
@[nolint defsWithUnderscore]
noncomputable def eta : F4 ≃ DnaBase :=
  (Equiv.ofBijective f4FromBase ⟨f4FromBase_injective, f4FromBase_surjective⟩).symm

@[simp] theorem eta_zero : eta 0 = DnaBase.A :=
  Equiv.symm_apply_apply (Equiv.ofBijective f4FromBase _) DnaBase.A

@[simp] theorem eta_one : eta 1 = DnaBase.T :=
  Equiv.symm_apply_apply (Equiv.ofBijective f4FromBase _) DnaBase.T

@[simp] theorem eta_f4Omega : eta f4Omega = DnaBase.C :=
  Equiv.symm_apply_apply (Equiv.ofBijective f4FromBase _) DnaBase.C

@[simp] theorem eta_f4Omega_sq : eta (f4Omega ^ 2) = DnaBase.G :=
  Equiv.symm_apply_apply (Equiv.ofBijective f4FromBase _) DnaBase.G

@[simp] theorem eta_symm_A : eta.symm DnaBase.A = 0 :=
  eta.symm_apply_eq.mpr eta_zero.symm

@[simp] theorem eta_symm_T : eta.symm DnaBase.T = 1 :=
  eta.symm_apply_eq.mpr eta_one.symm

@[simp] theorem eta_symm_C : eta.symm DnaBase.C = f4Omega :=
  eta.symm_apply_eq.mpr eta_f4Omega.symm

@[simp] theorem eta_symm_G : eta.symm DnaBase.G = f4Omega ^ 2 :=
  eta.symm_apply_eq.mpr eta_f4Omega_sq.symm

/-- Adding $1$ in $\mathbb{F}_4$ corresponds under $\eta$ to Watson--Crick complementation. -/
@[simp]
theorem eta_add_one (x : F4) : eta (x + 1) = (eta x).complement := by
  obtain ⟨b, rfl⟩ := eta.symm.surjective x
  cases b <;> simp [add_self_f4]

/-- Coordinatewise extension of $\eta$ identifying $\mathbb{F}_4^n$ with DNA words $S_{D_4}^n$. -/
@[nolint defsWithUnderscore]
noncomputable def etaWord (n : ℕ) : (Fin n → F4) ≃ (Fin n → DnaBase) :=
  Equiv.piCongrRight fun _ => eta

@[simp]
theorem etaWord_apply {n : ℕ} (x : Fin n → F4) (i : Fin n) :
    etaWord n x i = eta (x i) := by
  unfold etaWord
  rfl

@[simp]
theorem etaWord_reverseWord {n : ℕ} (x : Fin n → F4) :
    etaWord n (reverseWord x) = reverseWord (etaWord n x) := by
  ext i
  simp

@[simp]
theorem etaWord_add_one {n : ℕ} (x : Fin n → F4) :
    etaWord n (x + fun _ => 1) = dnaComplement (etaWord n x) := by
  ext i
  simp

theorem etaWord_reverseWord_add_one {n : ℕ} (x : Fin n → F4) :
    etaWord n (reverseWord x + fun _ => 1) = dnaRevComp (etaWord n x) := by
  ext i
  simp

/-- Scoped `DecidableEq` instance on $\mathbb{F}_4$ transported from `DnaBase` via $\eta$. -/
@[nolint defsWithUnderscore]
noncomputable scoped instance instDecidableEqF4 : DecidableEq F4 :=
  Equiv.decidableEq eta

@[simp]
theorem hammingDist_etaWord {n : ℕ} (x y : Fin n → F4) :
    hammingDist (etaWord n x) (etaWord n y) = hammingDist x y :=
  hammingDist_comp (fun _ => eta) (fun _ => eta.injective)

/-- The GC-weight of an $\mathbb{F}_4$-word: number of coordinates equal to $\omega$ or
$\omega^2$. -/
@[nolint defsWithUnderscore]
noncomputable def f4GcWeight {n : ℕ} (x : Fin n → F4) : ℕ :=
  gcWeight (etaWord n x)

theorem f4GcWeight_def {n : ℕ} (x : Fin n → F4) :
    f4GcWeight x = gcWeight (etaWord n x) := by
  unfold f4GcWeight
  rfl

theorem f4GcWeight_eq_ncard {n : ℕ} (x : Fin n → F4) :
    f4GcWeight x = {i : Fin n | x i = f4Omega ∨ x i = f4Omega ^ 2}.ncard := by
  unfold f4GcWeight gcWeight
  congr 1
  ext i
  simp only [Set.mem_ofPred_eq, etaWord_apply]
  constructor
  · intro h
    rcases h with hC | hG
    · left; exact eta.injective (hC.trans eta_f4Omega.symm)
    · right; exact eta.injective (hG.trans eta_f4Omega_sq.symm)
  · intro h
    rcases h with h1 | h2
    · left; simp [h1]
    · right; simp [h2]

/-! ### Complete Weight Enumerator and GC-Weight Enumerator -/

/-- Number of occurrences of symbol `s` in a finite word `x`. -/
@[nolint defsWithUnderscore]
noncomputable def symbolCount {α : Type*} {n : ℕ} (s : α) (x : Fin n → α) : ℕ :=
  {i : Fin n | x i = s}.ncard

/-- The complete weight enumerator $CWE_C(a, b, c, d)$ of a code $C \subseteq \mathbb{F}_4^n$. -/
@[nolint defsWithUnderscore]
noncomputable def completeWeightEnumerator {n : ℕ} (C : Set (Fin n → F4)) :
    MvPolynomial (Fin 4) ℤ := by
  classical
  let _ : Fintype F4 := Fintype.ofFinite F4
  exact ∑ x ∈ Finset.univ.filter (· ∈ C),
    X 0 ^ symbolCount 0 x * X 1 ^ symbolCount 1 x *
      X 2 ^ symbolCount f4Omega x * X 3 ^ symbolCount (f4Omega ^ 2) x

/-- The GC-weight enumerator $GCW_C(a, b) = CWE_C(a, a, b, b)$ of a code
$C \subseteq \mathbb{F}_4^n$. -/
@[nolint defsWithUnderscore]
noncomputable def gcWeightEnumerator {n : ℕ} (C : Set (Fin n → F4)) :
    MvPolynomial (Fin 2) ℤ :=
  MvPolynomial.aeval
    (fun i : Fin 4 => if i.val < 2 then (X 0 : MvPolynomial (Fin 2) ℤ) else X 1)
    (completeWeightEnumerator C)

private theorem symbolCount_gc_eq_f4GcWeight {n : ℕ} (x : Fin n → F4) :
    symbolCount f4Omega x + symbolCount (f4Omega ^ 2) x = f4GcWeight x := by
  rw [f4GcWeight_eq_ncard, symbolCount, symbolCount, ← Set.ncard_union_eq]
  · congr 1
  · rw [Set.disjoint_left]
    intro i h1 h2
    simp only [Set.mem_ofPred_eq] at h1 h2
    exact f4Omega_sq_ne_f4Omega (h2.symm.trans h1)

private theorem symbolCount_zero_add_one_add_gc {n : ℕ} (x : Fin n → F4) :
    symbolCount 0 x + symbolCount 1 x + f4GcWeight x = n := by
  rw [f4GcWeight_eq_ncard, symbolCount, symbolCount]
  have hd12 : Disjoint {i : Fin n | x i = 0} {i : Fin n | x i = 1} := by
    rw [Set.disjoint_left]
    intro i h0 h1
    simp only [Set.mem_ofPred_eq] at h0 h1
    exact zero_ne_one (h0.symm.trans h1)
  have hd123 : Disjoint ({i : Fin n | x i = 0} ∪ {i : Fin n | x i = 1})
      {i : Fin n | x i = f4Omega ∨ x i = f4Omega ^ 2} := by
    rw [Set.disjoint_left]
    intro i hi12 hi3
    simp only [Set.mem_union, Set.mem_ofPred_eq] at hi12 hi3
    rcases hi12 with h0 | h1 <;> rcases hi3 with hω | hω2
    · exact f4Omega_ne_zero (hω.symm.trans h0)
    · exact f4Omega_sq_ne_zero (hω2.symm.trans h0)
    · exact f4Omega_ne_one (hω.symm.trans h1)
    · exact f4Omega_sq_ne_one (hω2.symm.trans h1)
  rw [← Set.ncard_union_eq hd12, ← Set.ncard_union_eq hd123]
  have huniv : ({i : Fin n | x i = 0} ∪ {i : Fin n | x i = 1}) ∪
      {i : Fin n | x i = f4Omega ∨ x i = f4Omega ^ 2} = Set.univ := by
    ext i
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    obtain ⟨b, hb⟩ := eta.symm.surjective (x i)
    cases b <;> simp only [eta_symm_A, eta_symm_T, eta_symm_C, eta_symm_G] at hb <;> simp [← hb]
  rw [huniv, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- The GC-weight enumerator sums $a^{n - w(x)} b^{w(x)}$ over all codewords $x \in C$. -/
theorem gcWeightEnumerator_eq_sum_gcWeight {n : ℕ} (C : Set (Fin n → F4)) :
    let _ : Fintype F4 := Fintype.ofFinite F4
    let _ : DecidablePred (· ∈ C) := Classical.decPred (· ∈ C)
    gcWeightEnumerator C =
      ∑ x ∈ Finset.univ.filter (· ∈ C),
        (X 0 : MvPolynomial (Fin 2) ℤ) ^ (n - f4GcWeight x) * (X 1) ^ f4GcWeight x := by
  classical
  unfold gcWeightEnumerator completeWeightEnumerator
  rw [map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [map_mul, map_pow, aeval_X]
  have h0 : (if (0 : Fin 4).val < 2 then (X 0 : MvPolynomial (Fin 2) ℤ) else X 1) = X 0 := rfl
  have h1 : (if (1 : Fin 4).val < 2 then (X 0 : MvPolynomial (Fin 2) ℤ) else X 1) = X 0 := rfl
  have h2 : (if (2 : Fin 4).val < 2 then (X 0 : MvPolynomial (Fin 2) ℤ) else X 1) = X 1 := rfl
  have h3 : (if (3 : Fin 4).val < 2 then (X 0 : MvPolynomial (Fin 2) ℤ) else X 1) = X 1 := rfl
  rw [h0, h1, h2, h3]
  have hsum := symbolCount_zero_add_one_add_gc x
  have hgc := symbolCount_gc_eq_f4GcWeight x
  have hsub : n - f4GcWeight x = symbolCount 0 x + symbolCount 1 x := by omega
  rw [hsub, pow_add, mul_assoc, ← pow_add (X 1), hgc]

/-! ### Maximum DNA Code Sizes and Equivalence for Even Lengths -/

/-- $A_4^R(n, d)$: maximum cardinality of a DNA code of length $n$ satisfying the HD and RV
constraints with minimum distance $d$. -/
@[nolint defsWithUnderscore]
noncomputable def maxDnaCardR (n d : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ D : Set (Fin n → DnaBase),
    SatisfiesHammingConstraint D d ∧ SatisfiesReverseConstraint D d ∧ D.ncard = m}

/-- $A_4^{RC}(n, d)$: maximum cardinality of a DNA code of length $n$ satisfying the HD and RC
constraints with minimum distance $d$. -/
@[nolint defsWithUnderscore]
noncomputable def maxDnaCardRC (n d : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ D : Set (Fin n → DnaBase),
    SatisfiesHammingConstraint D d ∧ SatisfiesRevCompConstraint D d ∧ D.ncard = m}

/-- $A_4^{GC}(n, d, w)$: maximum cardinality of a DNA code of length $n$ satisfying the HD
constraint with distance $d$ and fixed GC-weight $w$. -/
@[nolint defsWithUnderscore]
noncomputable def maxDnaCardGC (n d w : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ D : Set (Fin n → DnaBase),
    SatisfiesHammingConstraint D d ∧ SatisfiesFixedGCConstraint D w ∧ D.ncard = m}

/-- $A_4^{RC,GC}(n, d, w)$: maximum cardinality of a DNA code of length $n$ satisfying the HD
and RC constraints with distance $d$ and fixed GC-weight $w$. -/
@[nolint defsWithUnderscore]
noncomputable def maxDnaCardRCGC (n d w : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ D : Set (Fin n → DnaBase),
    SatisfiesHammingConstraint D d ∧ SatisfiesRevCompConstraint D d ∧
      SatisfiesFixedGCConstraint D w ∧ D.ncard = m}

private def halfComplement (m : ℕ) (x : Fin (2 * m) → DnaBase) : Fin (2 * m) → DnaBase :=
  fun i => if i.val < m then (x i).complement else x i

private theorem halfComplement_involutive (m : ℕ) : Function.Involutive (halfComplement m) := by
  intro x
  ext i
  simp only [halfComplement]
  split_ifs <;> simp

private def halfComplementEquiv (m : ℕ) :
    (Fin (2 * m) → DnaBase) ≃ (Fin (2 * m) → DnaBase) where
  toFun := halfComplement m
  invFun := halfComplement m
  left_inv := halfComplement_involutive m
  right_inv := halfComplement_involutive m

private theorem hammingDist_halfComplement (m : ℕ) (x y : Fin (2 * m) → DnaBase) :
    hammingDist (halfComplement m x) (halfComplement m y) = hammingDist x y := by
  refine hammingDist_comp (fun (i : Fin (2 * m)) (b : DnaBase) =>
    if i.val < m then b.complement else b) (fun i a b h => ?_)
  dsimp only at h
  split_ifs at h with hi
  · exact DnaBase.complement_injective h
  · exact h

private theorem halfComplement_reverseWord (m : ℕ) (x : Fin (2 * m) → DnaBase) :
    halfComplement m (reverseWord x) = dnaRevComp (halfComplement m x) := by
  ext i
  simp only [halfComplement, reverseWord_apply, dnaRevComp_apply, Fin.val_rev]
  by_cases hi : i.val < m
  · have hrev : ¬ (2 * m - (i.val + 1) < m) := by omega
    simp [hi, hrev]
  · have hrev : 2 * m - (i.val + 1) < m := by omega
    simp [hi, hrev]

/-- Equation (2.1): for even length $n = 2m$, the maximum cardinality of a DNA
code satisfying the HD and RC constraints equals that for the HD and RV constraints:
$A_4^{RC}(n, d) = A_4^R(n, d)$. -/
theorem maxDnaCardRC_eq_maxDnaCardR_of_even {n : ℕ} (hn : Even n) (d : ℕ) :
    maxDnaCardRC n d = maxDnaCardR n d := by
  obtain ⟨m, rfl⟩ := hn
  rw [← two_mul]
  unfold maxDnaCardRC maxDnaCardR
  congr 1
  ext k
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨D, hHD, hRC, hcard⟩
    refine ⟨(halfComplementEquiv m) '' D, ?_, ?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
      have hxy : x ≠ y := fun h => hne (congrArg (halfComplementEquiv m) h)
      change d ≤ hammingDist (halfComplement m x) (halfComplement m y)
      rw [hammingDist_halfComplement]
      exact hHD x hx y hy hxy
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      change d ≤ hammingDist (reverseWord (halfComplement m x)) (halfComplement m y)
      have h1 : reverseWord (halfComplement m x) = halfComplement m (dnaRevComp x) := by
        calc reverseWord (halfComplement m x)
            = halfComplement m (halfComplement m (reverseWord (halfComplement m x))) :=
              (halfComplement_involutive m _).symm
          _ = halfComplement m (dnaRevComp (halfComplement m (halfComplement m x))) := by
              rw [halfComplement_reverseWord]
          _ = halfComplement m (dnaRevComp x) := by
              rw [halfComplement_involutive m]
      rw [h1, hammingDist_halfComplement]
      exact hRC x hx y hy
    · rw [Set.ncard_image_of_injective D (halfComplementEquiv m).injective, hcard]
  · rintro ⟨D, hHD, hRV, hcard⟩
    refine ⟨(halfComplementEquiv m) '' D, ?_, ?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
      have hxy : x ≠ y := fun h => hne (congrArg (halfComplementEquiv m) h)
      change d ≤ hammingDist (halfComplement m x) (halfComplement m y)
      rw [hammingDist_halfComplement]
      exact hHD x hx y hy hxy
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      change d ≤ hammingDist (dnaRevComp (halfComplement m x)) (halfComplement m y)
      rw [← halfComplement_reverseWord, hammingDist_halfComplement]
      exact hRV x hx y hy
    · rw [Set.ncard_image_of_injective D (halfComplementEquiv m).injective, hcard]

end Papers.arxiv_2108_02033

attribute [nolint defsWithUnderscore]
  Papers.arxiv_2108_02033.instDecidableEqDnaBase
  Papers.arxiv_2108_02033.instReprDnaBase
  Papers.arxiv_2108_02033.instReprDnaBase.repr

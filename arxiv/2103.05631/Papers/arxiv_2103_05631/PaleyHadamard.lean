module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bohdan Kivva, "Improved upper bounds for
   the rigidity of Kronecker products", arXiv:2103.05631, https://arxiv.org/abs/2103.05631, DOI:
   https://doi.org/10.4230/LIPIcs.MFCS.2021.68. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import PaperLib.LinearAlgebra.Matrix.Hadamard.Paley

/-!
# Paley–Hadamard Matrices and Kronecker Product Closure

This module recalls the finite-field Paley Type I ($q \equiv 3 \pmod{4}$, order $q + 1$) and
Paley Type II ($q \equiv 1 \pmod{4}$, order $2(q + 1)$) Hadamard matrix constructions from
`PaperLib.LinearAlgebra.Matrix.Hadamard.Paley`, equips them with `Fin`-indexed realizations and
Kronecker-product closure, and constructs the full Paley–Hadamard family used in Section 1.4 and
Section 6 of Bohdan Kivva, *"Improved upper bounds for the rigidity of Kronecker products"*
(`arXiv:2103.05631`), under standard Lean axioms.

## Main definitions

* `paleyHadamardTypeI`: `Fin (p + 1)`-indexed Paley Type I Hadamard matrix for a prime `p`.
* `paleyHadamardAllFamily`: the complete family of `Fin d`-reindexed Paley Type I ($|F| \equiv 3
  \pmod{4}$) and Paley Type II ($|F| \equiv 1 \pmod{4}$) Hadamard matrices over all finite fields.
* `iteratedKroneckerDim`, `iteratedKronecker`: iterated Kronecker products of finite lists of
  square matrices.

## Main results

* `isHadamard_map_intCast`, `paleyHadamardTypeI_eq_reindex`, `isHadamard_paleyHadamardTypeI`,
  `isHadamard_paleyHadamardTypeI_map`: equivalence with `PaperLib.Matrix.paleyTypeIBorderMatrix`
  and `Matrix.IsHadamard` over `ℤ` and any `*`-ring `R`.
* `isHadamard_paleyHadamardTypeI_three`: concrete $4 \times 4$ Paley–Hadamard witness at $p = 3$.
* `isHadamard_of_mem_paleyHadamardAllFamily`, `isHadamard_iteratedKronecker`: every member of
  `paleyHadamardAllFamily` and every finite Kronecker product of Hadamard matrices is Hadamard.
-/

public section

namespace Papers.arxiv_2103_05631

open PaperLib
open scoped BigOperators Kronecker Matrix

/-! ### 1. Finite-field Paley Type I and Type II Hadamard constructions -/

section PaleyConstructions

/-- Casting any integer Hadamard matrix into a `*`-ring `R` preserves `Matrix.IsHadamard`. -/
theorem isHadamard_map_intCast {n R : Type*} [Fintype n] [DecidableEq n]
    [Ring R] [StarRing R] {H : Matrix n n ℤ} (hH : H.IsHadamard) :
    (H.map (Int.castRingHom R)).IsHadamard :=
  PaperLib.Matrix.isHadamard_map_intCast hH

/-- Equivalence `Option (ZMod p) ≃ Fin (p + 1)` sending `none ↦ 0` and `some x ↦ (val x).succ`. -/
def optionZModEquivFin (p : ℕ) [NeZero p] : Option (ZMod p) ≃ Fin (p + 1) where
  toFun
    | none => 0
    | some x => ⟨ZMod.val x + 1, Nat.succ_lt_succ (ZMod.val_lt x)⟩
  invFun i := Fin.cases none (fun j : Fin p ↦ some (j : ZMod p)) i
  left_inv
    | none => rfl
    | some x => by
      change Fin.cases none (fun j : Fin p ↦ some (j : ZMod p))
        (Fin.succ ⟨ZMod.val x, ZMod.val_lt x⟩) = some x
      simp
  right_inv i := by
    refine Fin.cases rfl (fun j : Fin p ↦ ?_) i
    ext
    simp [ZMod.val_natCast, Nat.mod_eq_of_lt j.isLt]

/-- **Prime-order Paley Type I matrix** of order `p + 1`: index `0` is the all-`1` border, the
interior diagonal is `-1`, and off-diagonal interior entries are Legendre symbols
$\left(\frac{i - j}{p}\right)$. -/
def paleyHadamardTypeI (p : ℕ) [Fact p.Prime] : Matrix (Fin (p + 1)) (Fin (p + 1)) ℤ :=
  _root_.Matrix.of fun i j ↦
    if i = 0 ∨ j = 0 then (1 : ℤ)
    else if i = j then -1
    else legendreSym p ((i : ℤ) - (j : ℤ))

/-- Entrywise formula for `paleyHadamardTypeI`. -/
@[simp, grind =]
theorem paleyHadamardTypeI_apply (p : ℕ) [Fact p.Prime] (i j : Fin (p + 1)) :
    paleyHadamardTypeI p i j =
      if i = 0 ∨ j = 0 then (1 : ℤ)
      else if i = j then -1
      else legendreSym p ((i : ℤ) - (j : ℤ)) := by
  unfold paleyHadamardTypeI; rfl

/-- `paleyHadamardTypeI p` is obtained by reindexing
`PaperLib.Matrix.paleyTypeIBorderMatrix (ZMod p)` along `optionZModEquivFin p`. -/
theorem paleyHadamardTypeI_eq_reindex (p : ℕ) [Fact p.Prime] :
    paleyHadamardTypeI p =
      _root_.Matrix.reindex (optionZModEquivFin p) (optionZModEquivFin p)
        (PaperLib.Matrix.paleyTypeIBorderMatrix (ZMod p)) := by
  ext i j
  refine Fin.cases ?_ (fun i₀ : Fin p ↦ ?_) i
  · simp [optionZModEquivFin]
  · refine Fin.cases ?_ (fun j₀ : Fin p ↦ ?_) j
    · simp [optionZModEquivFin]
    · simp only [paleyHadamardTypeI_apply, Fin.succ_ne_zero, or_self, ite_false, Fin.succ_inj,
        _root_.Matrix.reindex_apply, _root_.Matrix.submatrix_apply]
      have hi : (optionZModEquivFin p).symm i₀.succ = some (i₀ : ZMod p) := rfl
      have hj : (optionZModEquivFin p).symm j₀.succ = some (j₀ : ZMod p) := rfl
      rw [hi, hj, PaperLib.Matrix.paleyTypeIBorderMatrix_some_some]
      by_cases hij : i₀ = j₀
      · subst hij; simp
      · have hne : (i₀ : ZMod p) ≠ (j₀ : ZMod p) := fun h ↦ by
          have hv := congrArg ZMod.val h
          rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt i₀.isLt,
            Nat.mod_eq_of_lt j₀.isLt] at hv
          exact hij (Fin.ext hv)
        rw [ite_eq_right hij, ite_eq_right hne, legendreSym]
        congr 1
        simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one, Int.cast_sub, Int.cast_add,
          Int.cast_natCast, Int.cast_one]
        ring

/-- Every entry of `paleyHadamardTypeI p` is `1` or `-1`. -/
theorem paleyHadamardTypeI_entry_eq_one_or_neg_one (p : ℕ) [Fact p.Prime] (i j : Fin (p + 1)) :
    paleyHadamardTypeI p i j = 1 ∨ paleyHadamardTypeI p i j = -1 := by
  rw [paleyHadamardTypeI_eq_reindex]
  exact PaperLib.Matrix.paleyTypeIBorderMatrix_entry_eq_one_or_neg_one (ZMod p) _ _

/-- **Paley Type I Hadamard Theorem**: for every prime $p \equiv 3 \pmod{4}$,
`paleyHadamardTypeI p` is an integer Hadamard matrix. -/
theorem isHadamard_paleyHadamardTypeI (p : ℕ) [Fact p.Prime] (hp3 : p % 4 = 3) :
    (paleyHadamardTypeI p).IsHadamard := by
  rw [paleyHadamardTypeI_eq_reindex]
  exact (PaperLib.Matrix.isHadamard_paleyTypeIBorderMatrix (ZMod p)
    (by rwa [ZMod.card p])).reindex _ _

/-- For every prime $p \equiv 3 \pmod{4}$, the image of `paleyHadamardTypeI p` in any `*`-ring `R`
is a Hadamard matrix. -/
theorem isHadamard_paleyHadamardTypeI_map {R : Type*} [Ring R] [StarRing R]
    (p : ℕ) [Fact p.Prime] (hp3 : p % 4 = 3) :
    ((paleyHadamardTypeI p).map (Int.castRingHom R)).IsHadamard :=
  isHadamard_map_intCast (isHadamard_paleyHadamardTypeI p hp3)

/-- The $4 \times 4$ Paley–Hadamard matrix `paleyHadamardTypeI 3` is an integer Hadamard matrix. -/
theorem isHadamard_paleyHadamardTypeI_three : (paleyHadamardTypeI 3).IsHadamard :=
  isHadamard_paleyHadamardTypeI 3 (by decide)

end PaleyConstructions

/-! ### 2. Full Paley–Hadamard family and Kronecker product closure (Section 1.4 & Section 6) -/

section KroneckerClosure

/-- Reindexing the binary Kronecker product of two `Fin`-indexed Hadamard matrices by
`finProdFinEquiv` yields a `Fin (d₁ * d₂)`-indexed Hadamard matrix. -/
theorem isHadamard_kronecker_reindex {R : Type*} [Semiring R] [StarRing R] {d₁ d₂ : ℕ}
    {H₁ : Matrix (Fin d₁) (Fin d₁) R} {H₂ : Matrix (Fin d₂) (Fin d₂) R}
    (h₁ : H₁.IsHadamard) (h₂ : H₂.IsHadamard) :
    (_root_.Matrix.reindex finProdFinEquiv finProdFinEquiv (H₁ ⊗ₖ H₂)).IsHadamard :=
  (h₁.kronecker h₂).reindex finProdFinEquiv finProdFinEquiv

/-- Total order $\prod_{i=1}^k d_i$ of a finite list of square matrices of sizes $d_i$. -/
@[expose]
def iteratedKroneckerDim {R : Type*} (ms : List (Σ d : ℕ, Matrix (Fin d) (Fin d) R)) : ℕ :=
  (ms.map Sigma.fst).prod

@[simp]
theorem iteratedKroneckerDim_nil {R : Type*} :
    iteratedKroneckerDim ([] : List (Σ d : ℕ, Matrix (Fin d) (Fin d) R)) = 1 :=
  rfl

@[simp]
theorem iteratedKroneckerDim_cons {R : Type*} (d : ℕ) (M : Matrix (Fin d) (Fin d) R)
    (rest : List (Σ d : ℕ, Matrix (Fin d) (Fin d) R)) :
    iteratedKroneckerDim (⟨d, M⟩ :: rest) = d * iteratedKroneckerDim rest :=
  rfl

/-- Iterated Kronecker product $\bigotimes_{i=1}^k M_i$ of a finite list of `Fin`-indexed square
matrices, reindexed onto `Fin (iteratedKroneckerDim ms)` via `finProdFinEquiv`. -/
def iteratedKronecker {R : Type*} [Semiring R] :
    (ms : List (Σ d : ℕ, Matrix (Fin d) (Fin d) R)) →
      Matrix (Fin (iteratedKroneckerDim ms)) (Fin (iteratedKroneckerDim ms)) R
  | [] => (1 : Matrix (Fin 1) (Fin 1) R)
  | ⟨_, M⟩ :: rest =>
      _root_.Matrix.reindex finProdFinEquiv finProdFinEquiv (M ⊗ₖ iteratedKronecker rest)

@[simp]
theorem iteratedKronecker_nil {R : Type*} [Semiring R] :
    iteratedKronecker ([] : List (Σ d : ℕ, Matrix (Fin d) (Fin d) R)) =
      (1 : Matrix (Fin 1) (Fin 1) R) := by
  unfold iteratedKronecker; rfl

@[simp]
theorem iteratedKronecker_cons {R : Type*} [Semiring R] (d : ℕ)
    (M : Matrix (Fin d) (Fin d) R) (rest : List (Σ d : ℕ, Matrix (Fin d) (Fin d) R)) :
    iteratedKronecker (⟨d, M⟩ :: rest) =
      _root_.Matrix.reindex finProdFinEquiv finProdFinEquiv (M ⊗ₖ iteratedKronecker rest) := by
  cases rest <;> rfl

/-- Every finite Kronecker product of Hadamard matrices is a Hadamard matrix (Section 1.4). -/
theorem isHadamard_iteratedKronecker {R : Type*} [Semiring R] [StarRing R]
    (ms : List (Σ d : ℕ, Matrix (Fin d) (Fin d) R))
    (hms : ∀ m ∈ ms, m.2.IsHadamard) :
    (iteratedKronecker ms).IsHadamard := by
  induction ms with
  | nil =>
      change (1 : Matrix (Fin 1) (Fin 1) R).IsHadamard
      exact ⟨fun i j ↦ by fin_cases i; fin_cases j; simp, by simp, by simp⟩
  | cons hd rest ih =>
      rcases hd with ⟨d, M⟩
      exact isHadamard_kronecker_reindex (hms ⟨d, M⟩ (List.mem_cons_self ..))
        (ih fun m hm ↦ hms m (List.mem_cons_of_mem _ hm))

/-- The complete family of integer **Paley–Hadamard matrices** (both Paley Type I of order
$|F| + 1$ for finite fields with $|F| \equiv 3 \pmod{4}$ and Paley Type II of order $2(|F| + 1)$
for finite fields with $|F| \equiv 1 \pmod{4}$, under arbitrary row/column labelings by `Fin d`). -/
@[expose]
def paleyHadamardAllFamily : Set (Σ d : ℕ, Matrix (Fin d) (Fin d) ℤ) :=
  { p | (∃ (F : Type) (_ : Field F) (_ : Fintype F) (em en : Option F ≃ Fin p.1),
          Fintype.card F % 4 = 3 ∧
            p.2 = _root_.Matrix.reindex em en (PaperLib.Matrix.paleyTypeIBorderMatrix F)) ∨
        (∃ (F : Type) (_ : Field F) (_ : Fintype F) (em en : Option F × Fin 2 ≃ Fin p.1),
          Fintype.card F % 4 = 1 ∧
            p.2 = _root_.Matrix.reindex em en (PaperLib.Matrix.paleyTypeIIBorderMatrix F)) }

/-- Every prime-order `paleyHadamardTypeI p` (`p % 4 = 3`) belongs to `paleyHadamardAllFamily`. -/
theorem paleyHadamardTypeI_mem_paleyHadamardAllFamily {p : ℕ} (hp : p.Prime) (hp3 : p % 4 = 3) :
    ⟨p + 1, @paleyHadamardTypeI p ⟨hp⟩⟩ ∈ paleyHadamardAllFamily := by
  have : Fact p.Prime := ⟨hp⟩
  exact Or.inl ⟨ZMod p, inferInstance, inferInstance, optionZModEquivFin p, optionZModEquivFin p,
    by rwa [ZMod.card p], paleyHadamardTypeI_eq_reindex p⟩

/-- Every matrix in `paleyHadamardAllFamily` is an integer Hadamard matrix of order at least `4`. -/
theorem isHadamard_of_mem_paleyHadamardAllFamily
    {p : Σ d : ℕ, Matrix (Fin d) (Fin d) ℤ} (hp : p ∈ paleyHadamardAllFamily) :
    4 ≤ p.1 ∧ p.2.IsHadamard := by
  classical
  rcases hp with ⟨F, hField, hFin, em, en, hmod, hmat⟩ | ⟨F, hField, hFin, em, en, hmod, hmat⟩
  · have hd : p.1 = Fintype.card F + 1 := by
      simpa [Fintype.card_option] using (Fintype.card_congr em).symm
    refine ⟨by omega, ?_⟩
    rw [hmat]
    exact (PaperLib.Matrix.isHadamard_paleyTypeIBorderMatrix F hmod).reindex em en
  · have h2 : 2 ≤ Fintype.card F := @Fintype.one_lt_card F hFin _
    have hd : p.1 = 2 * (Fintype.card F + 1) := by
      simpa [Fintype.card_option, Nat.mul_comm] using (Fintype.card_congr em).symm
    refine ⟨by omega, ?_⟩
    rw [hmat]
    exact (PaperLib.Matrix.isHadamard_paleyTypeIIBorderMatrix F hmod).reindex em en

/-- Every finite Kronecker product of matrices drawn from any set of Hadamard matrices is a
Hadamard matrix (Section 1.4). -/
theorem isHadamard_iteratedKronecker_of_subset_hadamard {R : Type*} [Semiring R] [StarRing R]
    {𝓕₀ : Set (Σ n : ℕ, Matrix (Fin n) (Fin n) R)}
    (h𝓕₀ : ∀ M ∈ 𝓕₀, M.2.IsHadamard)
    (ms : List (Σ d : ℕ, Matrix (Fin d) (Fin d) R))
    (hms : ∀ m ∈ ms, m ∈ 𝓕₀) :
    (iteratedKronecker ms).IsHadamard :=
  isHadamard_iteratedKronecker ms fun m hm ↦ h𝓕₀ m (hms m hm)

end KroneckerClosure

end Papers.arxiv_2103_05631

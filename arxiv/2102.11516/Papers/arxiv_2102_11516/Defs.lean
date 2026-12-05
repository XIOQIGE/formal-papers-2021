module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ralf Fröberg, "Hilbert series of generic
   ideals in products of projective spaces", arXiv:2102.11516, https://arxiv.org/abs/2102.11516,
   DOI: https://doi.org/10.1080/10586458.2021.1925999. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.ProjectiveSpace.BihomogeneousForm
public import PaperLib.RingTheory.GradedAlgebra.GenericHilbertSeries
public import Mathlib.Data.Fin.VecNotation

import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Setup, Canonical Multigraded Spaces, and Unimodular Rank Certificates

This module establishes the shared setup and fast algebraic verification tools for the
formalization of Ralf Fröberg, *Hilbert series of generic ideals in products of projective spaces*
(`arXiv:2102.11516`):

1. **Canonical coordinate rings and multidegree constructors**: `p1p1Weights`, `p1PowWeights`,
   `p2p2Weights`, `prodProjWeights`, multidegree constructors `bideg`, `trideg`, `diagMultideg`,
   and canonical generic/Fröberg Hilbert series abbreviations and conjectures on
   `GradedAlgebra.genericHilbertSeries` and `GradedAlgebra.frobergSeries`.
2. **Generator-permutation invariance**: `hilbertSeriesOfTuple_comp_equiv`,
   `frobergSeries_comp_equiv`, and `genericHilbertSeries_eq_frobergSeries_comp_equiv`, enabling
   mixed-degree families to be placed in canonical sorted order.
3. **Explicit exponent enumeration and quotient-dimension bounds**: complete exponent lists for
   `P^1 × P^1` and `(P^1)^3`, monomial-elimination lemmas, `finrank_quotientPiece_le_of_span`,
   and decidable integer (`ℤ`) and univariate-polynomial (`PolyZ`) left-inverse certificates.

## Main declarations

* `Papers.arxiv_2102_11516.p1p1Weights`, `Papers.arxiv_2102_11516.p1PowWeights`,
  `Papers.arxiv_2102_11516.p2p2Weights`, `Papers.arxiv_2102_11516.prodProjWeights`,
  `Papers.arxiv_2102_11516.bideg`, `Papers.arxiv_2102_11516.trideg`: canonical multigrading
  weights and multidegrees.
* `Papers.arxiv_2102_11516.P1P1FrobergConjecture`,
  `Papers.arxiv_2102_11516.P1PowFrobergFormula`,
  `Papers.arxiv_2102_11516.P1PowGenericSeriesCharacterization`,
  `Papers.arxiv_2102_11516.ProdProjGenericSeriesCharacterization`,
  `Papers.arxiv_2102_11516.powerLinearFormTuple`: main conjectures and open questions.
* `Papers.arxiv_2102_11516.genericHilbertSeries_eq_frobergSeries_comp_equiv`: permutation
  invariance of Fröberg equality.
* `Papers.arxiv_2102_11516.PolyZ`, `Papers.arxiv_2102_11516.checkIntLeftInv`,
  `Papers.arxiv_2102_11516.checkPolyZLeftInv`,
  `Papers.arxiv_2102_11516.finrank_quotientPiece_le_of_intCert`: sound quotient-dimension
  upper bounds from decidable integer/polynomial matrix certificates.

## Source correspondence

* `main.tex` (`arXiv:2102.11516`): Sections 1–2 (`lines 52–186`).

## Formalization notes

See `Papers/arxiv_2102_11516/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2102_11516

open AlgebraicGeometry GradedAlgebra MvPolynomial MvPowerSeries TauCeti.GradedAlgebra

/-! ### 1. Multidegree constructors and canonical projective-product weights -/

section WeightsAndDegrees

/-- Canonical bidegree `(a, b) : Fin 2 →₀ ℕ` in the bigraded coordinate ring of
$\mathbb{P}^1 \times \mathbb{P}^1$ or $\mathbb{P}^2 \times \mathbb{P}^2$. -/
noncomputable def bideg (a b : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 b

/-- Unfolding identity for `bideg`. -/
theorem bideg_def (a b : ℕ) :
    bideg a b = Finsupp.single 0 a + Finsupp.single 1 b := (rfl)

@[simp]
theorem bideg_apply_zero (a b : ℕ) : bideg a b 0 = a := by
  simp [bideg_def]

@[simp]
theorem bideg_apply_one (a b : ℕ) : bideg a b 1 = b := by
  simp [bideg_def]

@[simp]
theorem bideg_le_iff (a₁ b₁ a₂ b₂ : ℕ) :
    bideg a₁ b₁ ≤ bideg a₂ b₂ ↔ a₁ ≤ a₂ ∧ b₁ ≤ b₂ := by
  constructor
  · intro h
    exact ⟨by simpa using h 0, by simpa using h 1⟩
  · rintro ⟨ha, hb⟩ i
    fin_cases i <;> simpa using ‹_›

@[simp]
theorem bideg_eq_iff (a₁ b₁ a₂ b₂ : ℕ) :
    bideg a₁ b₁ = bideg a₂ b₂ ↔ a₁ = a₂ ∧ b₁ = b₂ := by
  constructor
  · intro h
    exact ⟨by simpa using congrFun (congrArg DFunLike.coe h) 0,
      by simpa using congrFun (congrArg DFunLike.coe h) 1⟩
  · rintro ⟨rfl, rfl⟩; rfl

@[simp]
theorem bideg_zero_zero : bideg 0 0 = 0 := by
  ext i; fin_cases i <;> simp

@[simp]
theorem bideg_add (a₁ b₁ a₂ b₂ : ℕ) :
    bideg a₁ b₁ + bideg a₂ b₂ = bideg (a₁ + a₂) (b₁ + b₂) := by
  ext i; fin_cases i <;> simp

@[simp]
theorem bideg_sub (a₁ b₁ a₂ b₂ : ℕ) :
    bideg a₁ b₁ - bideg a₂ b₂ = bideg (a₁ - a₂) (b₁ - b₂) := by
  ext i; fin_cases i <;> simp

/-- Decompose any `α : Fin 2 →₀ ℕ` into `bideg (α 0) (α 1)`. -/
theorem eq_bideg (α : Fin 2 →₀ ℕ) : α = bideg (α 0) (α 1) := by
  ext i; fin_cases i <;> simp

/-- Canonical tridegree `(a, b, c) : Fin 3 →₀ ℕ` in the trigraded coordinate ring of
$(\mathbb{P}^1)^3$. -/
noncomputable def trideg (a b c : ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 c

/-- Unfolding identity for `trideg`. -/
theorem trideg_def (a b c : ℕ) :
    trideg a b c = Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 c := (rfl)

@[simp]
theorem trideg_apply_zero (a b c : ℕ) : trideg a b c 0 = a := by
  simp [trideg_def]

@[simp]
theorem trideg_apply_one (a b c : ℕ) : trideg a b c 1 = b := by
  simp [trideg_def]

@[simp]
theorem trideg_apply_two (a b c : ℕ) : trideg a b c 2 = c := by
  simp [trideg_def]

@[simp]
theorem trideg_le_iff (a₁ b₁ c₁ a₂ b₂ c₂ : ℕ) :
    trideg a₁ b₁ c₁ ≤ trideg a₂ b₂ c₂ ↔ a₁ ≤ a₂ ∧ b₁ ≤ b₂ ∧ c₁ ≤ c₂ := by
  constructor
  · intro h
    exact ⟨by simpa using h 0, by simpa using h 1, by simpa using h 2⟩
  · rintro ⟨ha, hb, hc⟩ i
    fin_cases i <;> simpa using ‹_›

@[simp]
theorem trideg_eq_iff (a₁ b₁ c₁ a₂ b₂ c₂ : ℕ) :
    trideg a₁ b₁ c₁ = trideg a₂ b₂ c₂ ↔ a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ := by
  constructor
  · intro h
    exact ⟨by simpa using congrFun (congrArg DFunLike.coe h) 0,
      by simpa using congrFun (congrArg DFunLike.coe h) 1,
      by simpa using congrFun (congrArg DFunLike.coe h) 2⟩
  · rintro ⟨rfl, rfl, rfl⟩; rfl

@[simp]
theorem trideg_zero : trideg 0 0 0 = 0 := by
  ext i; fin_cases i <;> simp

@[simp]
theorem trideg_add (a₁ b₁ c₁ a₂ b₂ c₂ : ℕ) :
    trideg a₁ b₁ c₁ + trideg a₂ b₂ c₂ = trideg (a₁ + a₂) (b₁ + b₂) (c₁ + c₂) := by
  ext i; fin_cases i <;> simp

@[simp]
theorem trideg_sub (a₁ b₁ c₁ a₂ b₂ c₂ : ℕ) :
    trideg a₁ b₁ c₁ - trideg a₂ b₂ c₂ = trideg (a₁ - a₂) (b₁ - b₂) (c₁ - c₂) := by
  ext i; fin_cases i <;> simp

/-- Decompose any `α : Fin 3 →₀ ℕ` into `trideg (α 0) (α 1) (α 2)`. -/
theorem eq_trideg (α : Fin 3 →₀ ℕ) : α = trideg (α 0) (α 1) (α 2) := by
  ext i; fin_cases i <;> simp

/-- Diagonal multidegree `(d, …, d) : Fin m →₀ ℕ`. -/
noncomputable def diagMultideg (m d : ℕ) : Fin m →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun _ ↦ d)

/-- Unfolding identity for `diagMultideg`. -/
theorem diagMultideg_def (m d : ℕ) :
    diagMultideg m d = Finsupp.equivFunOnFinite.symm (fun _ ↦ d) := (rfl)

@[simp]
theorem diagMultideg_apply (m d : ℕ) (i : Fin m) : diagMultideg m d i = d := by
  simp [diagMultideg_def]

@[simp]
theorem diagMultideg_bideg (d : ℕ) : diagMultideg 2 d = bideg d d := by
  ext i; fin_cases i <;> simp

@[simp]
theorem diagMultideg_trideg (d : ℕ) : diagMultideg 3 d = trideg d d d := by
  ext i; fin_cases i <;> simp

/-- Coordinate weights on `k[x₀, x₁, y₀, y₁]`, the bigraded coordinate ring of
$\mathbb{P}^1 \times \mathbb{P}^1$: `Sum.inl i` (`xᵢ`) has bidegree `(1, 0)` and `Sum.inr j`
(`yⱼ`) has bidegree `(0, 1)`. -/
noncomputable def p1p1Weights : (Fin 2 ⊕ Fin 2) → (Fin 2 →₀ ℕ)
  | Sum.inl _ => Finsupp.single 0 1
  | Sum.inr _ => Finsupp.single 1 1

/-- Unfolding identity for `p1p1Weights`. -/
theorem p1p1Weights_def (v : Fin 2 ⊕ Fin 2) :
    p1p1Weights v = Sum.elim (fun _ ↦ Finsupp.single 0 1) (fun _ ↦ Finsupp.single 1 1) v := by
  cases v <;> rfl

@[simp]
theorem p1p1Weights_inl (i : Fin 2) : p1p1Weights (Sum.inl i) = Finsupp.single 0 1 := by
  simp [p1p1Weights_def]

@[simp]
theorem p1p1Weights_inr (j : Fin 2) : p1p1Weights (Sum.inr j) = Finsupp.single 1 1 := by
  simp [p1p1Weights_def]

theorem p1p1Weights_single (v : Fin 2 ⊕ Fin 2) :
    ∃ i : Fin 2, p1p1Weights v = Finsupp.single i 1 := by
  cases v with
  | inl _ => exact ⟨0, p1p1Weights_inl _⟩
  | inr _ => exact ⟨1, p1p1Weights_inr _⟩

theorem p1p1Weights_ne_zero (v : Fin 2 ⊕ Fin 2) : p1p1Weights v ≠ 0 := by
  obtain ⟨i, hi⟩ := p1p1Weights_single v
  rw [hi]
  exact Finsupp.single_ne_zero.2 Nat.one_ne_zero

/-- Multidegree weights on the multigraded coordinate ring of $(\mathbb{P}^1)^m$: variable
`(i, j) : Fin m × Fin 2` has multidegree `Finsupp.single i 1`. -/
noncomputable def p1PowWeights (m : ℕ) (v : Fin m × Fin 2) : Fin m →₀ ℕ :=
  Finsupp.single v.1 1

/-- Unfolding identity for `p1PowWeights`. -/
theorem p1PowWeights_def (m : ℕ) (v : Fin m × Fin 2) :
    p1PowWeights m v = Finsupp.single v.1 1 := (rfl)

@[simp]
theorem p1PowWeights_apply (m : ℕ) (v : Fin m × Fin 2) :
    p1PowWeights m v = Finsupp.single v.1 1 := (rfl)

theorem p1PowWeights_single (m : ℕ) (v : Fin m × Fin 2) :
    ∃ i : Fin m, p1PowWeights m v = Finsupp.single i 1 :=
  ⟨v.1, rfl⟩

theorem p1PowWeights_ne_zero (m : ℕ) (v : Fin m × Fin 2) : p1PowWeights m v ≠ 0 :=
  Finsupp.single_ne_zero.2 Nat.one_ne_zero

/-- Coordinate weights on `AlgebraicGeometry.BihomPoly k = MvPolynomial (Fin 3 ⊕ Fin 3) k`, the
bigraded coordinate ring of $\mathbb{P}^2 \times \mathbb{P}^2$. -/
noncomputable def p2p2Weights : (Fin 3 ⊕ Fin 3) → (Fin 2 →₀ ℕ)
  | Sum.inl _ => Finsupp.single 0 1
  | Sum.inr _ => Finsupp.single 1 1

/-- Unfolding identity for `p2p2Weights`. -/
theorem p2p2Weights_def (v : Fin 3 ⊕ Fin 3) :
    p2p2Weights v = Sum.elim (fun _ ↦ Finsupp.single 0 1) (fun _ ↦ Finsupp.single 1 1) v := by
  cases v <;> rfl

@[simp]
theorem p2p2Weights_inl (i : Fin 3) : p2p2Weights (Sum.inl i) = Finsupp.single 0 1 := by
  simp [p2p2Weights_def]

@[simp]
theorem p2p2Weights_inr (j : Fin 3) : p2p2Weights (Sum.inr j) = Finsupp.single 1 1 := by
  simp [p2p2Weights_def]

theorem p2p2Weights_single (v : Fin 3 ⊕ Fin 3) :
    ∃ i : Fin 2, p2p2Weights v = Finsupp.single i 1 := by
  cases v with
  | inl _ => exact ⟨0, p2p2Weights_inl _⟩
  | inr _ => exact ⟨1, p2p2Weights_inr _⟩

theorem p2p2Weights_ne_zero (v : Fin 3 ⊕ Fin 3) : p2p2Weights v ≠ 0 := by
  obtain ⟨i, hi⟩ := p2p2Weights_single v
  rw [hi]
  exact Finsupp.single_ne_zero.2 Nat.one_ne_zero

/-- Coordinate weights on the multigraded coordinate ring of
$\mathbb{P}^{n_0} \times \cdots \times \mathbb{P}^{n_{m-1}}$. -/
noncomputable def prodProjWeights {m : ℕ} (n : Fin m → ℕ) (v : Σ i : Fin m, Fin (n i + 1)) :
    Fin m →₀ ℕ :=
  Finsupp.single v.1 1

/-- Unfolding identity for `prodProjWeights`. -/
theorem prodProjWeights_def {m : ℕ} (n : Fin m → ℕ) (v : Σ i : Fin m, Fin (n i + 1)) :
    prodProjWeights n v = Finsupp.single v.1 1 := (rfl)

theorem prodProjWeights_single {m : ℕ} (n : Fin m → ℕ) (v : Σ i : Fin m, Fin (n i + 1)) :
    ∃ i : Fin m, prodProjWeights n v = Finsupp.single i 1 :=
  ⟨v.1, rfl⟩

theorem prodProjWeights_ne_zero {m : ℕ} (n : Fin m → ℕ) (v : Σ i : Fin m, Fin (n i + 1)) :
    prodProjWeights n v ≠ 0 :=
  Finsupp.single_ne_zero.2 Nat.one_ne_zero

end WeightsAndDegrees

/-! ### 2. Canonical series, conjectures, and paper questions -/

section ConjecturesAndQuestions

/-- The generic bigraded Hilbert series of `r` forms of bidegrees `d` on
$\mathbb{P}^1 \times \mathbb{P}^1$ over an infinite field `k`. -/
noncomputable abbrev p1p1GenericHilbertSeries (k : Type*) [Field k] [Infinite k]
    {r : ℕ} (d : Fin r → (Fin 2 →₀ ℕ)) : MvPowerSeries (Fin 2) ℤ :=
  genericHilbertSeries k p1p1Weights d p1p1Weights_ne_zero

/-- The expected Fröberg series `[(1 - u)^{-2} (1 - v)^{-2} ∏_{l} (1 - u^{d_l} v^{e_l})]_+`
for $\mathbb{P}^1 \times \mathbb{P}^1$. -/
noncomputable abbrev p1p1FrobergSeries (k : Type*) [Field k]
    {r : ℕ} (d : Fin r → (Fin 2 →₀ ℕ)) : MvPowerSeries (Fin 2) ℤ :=
  frobergSeries k p1p1Weights d

/-- **Conjecture 6 (`main.tex:138-141`)**: for generic bihomogeneous forms `f₀, …, f_{r-1}` of
bidegrees `d₀, …, d_{r-1}` in $S = k[x_0, x_1, y_0, y_1]$ over an infinite field `k`, the Hilbert
series of `S ⧸ (f₀, …, f_{r-1})` equals
`[∏_{l=0}^{r-1} (1 - u^{d_l} v^{e_l}) / ((1 - u)^2 (1 - v)^2)]_+`. -/
def P1P1FrobergConjecture.{u} : Prop :=
  ∀ (k : Type u) [Field k] [Infinite k] (r : ℕ) (d : Fin r → (Fin 2 →₀ ℕ)),
    p1p1GenericHilbertSeries k d = p1p1FrobergSeries k d

/-- Unfolding identity for `P1P1FrobergConjecture`. -/
theorem p1p1FrobergConjecture_def.{u} :
    P1P1FrobergConjecture.{u} ↔
      ∀ (k : Type u) [Field k] [Infinite k] (r : ℕ) (d : Fin r → (Fin 2 →₀ ℕ)),
        p1p1GenericHilbertSeries k d = p1p1FrobergSeries k d := (Iff.rfl)

/-- Naive extension of the Fröberg formula to $(\mathbb{P}^1)^m$ (`main.tex:163-164, 175-176`):
holds for some regimes (e.g. `m = 3`, `d = (1, 1, 1)`, `r ≠ 3`) and fails in general (already at
`m = 3`, `d = (1, 1, 1)`, `r = 3`). -/
def P1PowFrobergFormula.{u} (m : ℕ) : Prop :=
  ∀ (k : Type u) [Field k] [Infinite k] (r : ℕ) (d : Fin r → (Fin m →₀ ℕ)),
    genericHilbertSeries k (p1PowWeights m) d (p1PowWeights_ne_zero m) =
      frobergSeries k (p1PowWeights m) d

/-- The first open question of Fröberg (`main.tex:175-176`): explicit determination of the generic
multigraded Hilbert series `genericHilbertSeries k (p1PowWeights m) d` for `m > 2`. -/
def P1PowGenericSeriesCharacterization.{u} : Type (u + 1) :=
  ∀ (k : Type u) [Field k] [Infinite k] (m : ℕ), 2 < m →
    ∀ (r : ℕ) (d : Fin r → (Fin m →₀ ℕ)),
      {H : MvPowerSeries (Fin m) ℤ //
        H = genericHilbertSeries k (p1PowWeights m) d (p1PowWeights_ne_zero m)}

/-- The second open question of Fröberg (`main.tex:179-180`): explicit determination of the
generic bigraded Hilbert series on products of projective spaces
$\mathbb{P}^{n_0} \times \cdots \times \mathbb{P}^{n_{m-1}}$. -/
def ProdProjGenericSeriesCharacterization.{u} : Type (u + 1) :=
  ∀ (k : Type u) [Field k] [Infinite k] (m : ℕ) (n : Fin m → ℕ)
    (r : ℕ) (d : Fin r → (Fin m →₀ ℕ)),
      {H : MvPowerSeries (Fin m) ℤ //
        H = genericHilbertSeries k (prodProjWeights n) d (prodProjWeights_ne_zero n)}

/-- Product-of-powers tuple `(f_0^{d_0} g_0^{e_0}, …, f_{r-1}^{d_{r-1}} g_{r-1}^{e_{r-1}})`
appearing in the third open question of Fröberg (`main.tex:183-185`). -/
noncomputable def powerLinearFormTuple {k : Type*} [Field k] {r : ℕ}
    (d e : Fin r → ℕ)
    (fg : WeightedFormTuple k p1p1Weights (fun (_ : Fin r) ↦ bideg 1 0) ×
      WeightedFormTuple k p1p1Weights (fun (_ : Fin r) ↦ bideg 0 1)) :
    WeightedFormTuple k p1p1Weights (fun l ↦ bideg (d l) (e l)) := fun l ↦
  ⟨(fg.1 l : MvPolynomial (Fin 2 ⊕ Fin 2) k) ^ d l *
      (fg.2 l : MvPolynomial (Fin 2 ⊕ Fin 2) k) ^ e l, by
    have h1 : IsWeightedHomogeneous p1p1Weights
        ((fg.1 l : MvPolynomial (Fin 2 ⊕ Fin 2) k) ^ d l) (d l • bideg 1 0) :=
      (fg.1 l).2.pow (d l)
    have h2 : IsWeightedHomogeneous p1p1Weights
        ((fg.2 l : MvPolynomial (Fin 2 ⊕ Fin 2) k) ^ e l) (e l • bideg 0 1) :=
      (fg.2 l).2.pow (e l)
    have hmul := h1.mul h2
    have hdeg : d l • bideg 1 0 + e l • bideg 0 1 = bideg (d l) (e l) := by
      ext i; fin_cases i <;> simp
    rwa [hdeg] at hmul⟩

end ConjecturesAndQuestions

/-! ### 3. Generator-permutation invariance and basic degree-zero/monomial lemmas -/

section PermutationsAndMonomials

variable {ι σ k : Type*} [Field k] {w : σ → (ι →₀ ℕ)}

/-- Permuting the generators of a `WeightedFormTuple` by an equivalence `e : Fin r ≃ Fin r`
preserves the generated ideal. -/
theorem idealOfTuple_comp_equiv {r : ℕ} {d : Fin r → (ι →₀ ℕ)} (e : Fin r ≃ Fin r)
    (f : WeightedFormTuple k w d) :
    idealOfTuple (w := w) (d := d ∘ e) (fun l ↦ f (e l)) = idealOfTuple f := by
  rw [idealOfTuple_def, idealOfTuple_def]
  congr 1
  ext p
  simp only [Set.mem_range]
  constructor
  · rintro ⟨l, rfl⟩; exact ⟨e l, rfl⟩
  · rintro ⟨l, rfl⟩
    refine ⟨e.symm l, ?_⟩
    exact congrArg (fun x ↦ (f x : MvPolynomial σ k)) (e.apply_symm_apply l)

/-- Permuting the generators of a `WeightedFormTuple` preserves its multigraded Hilbert series. -/
theorem hilbertSeriesOfTuple_comp_equiv {r : ℕ} {d : Fin r → (ι →₀ ℕ)} (e : Fin r ≃ Fin r)
    (f : WeightedFormTuple k w d) :
    hilbertSeriesOfTuple k w (d ∘ e) (fun l ↦ f (e l)) = hilbertSeriesOfTuple k w d f := by
  rw [hilbertSeriesOfTuple_def, hilbertSeriesOfTuple_def, idealOfTuple_comp_equiv]

/-- Permuting the generators preserves `GradedAlgebra.frobergSeries`. -/
theorem frobergSeries_comp_equiv {r : ℕ} (d : Fin r → (ι →₀ ℕ)) (e : Fin r ≃ Fin r) :
    frobergSeries k w (d ∘ e) = frobergSeries k w d := by
  rw [frobergSeries_def, frobergSeries_def]
  congr 2
  exact Equiv.prod_comp e fun l ↦
    (1 - MvPowerSeries.monomial (d l) (1 : ℤ) : MvPowerSeries ι ℤ)

/-- If the generic Hilbert series equals the Fröberg series after permuting `d` by `e`, then it
equals the Fröberg series for `d` itself. -/
theorem genericHilbertSeries_eq_frobergSeries_comp_equiv [Finite σ] [Infinite k]
    (hw : ∀ x, w x ≠ 0) {r : ℕ} {d : Fin r → (ι →₀ ℕ)} (e : Fin r ≃ Fin r)
    (h : genericHilbertSeries k w (d ∘ e) hw = frobergSeries k w (d ∘ e)) :
    genericHilbertSeries k w d hw = frobergSeries k w d := by
  rw [frobergSeries_comp_equiv] at h
  obtain ⟨f₀, hf₀⟩ := nonempty_genericHilbertLocus (k := k) (d := d ∘ e) hw
  rw [mem_genericHilbertLocus_iff, h] at hf₀
  let f₀' : WeightedFormTuple k w d := fun l ↦
    ⟨(f₀ (e.symm l) : MvPolynomial σ k), by simpa using (f₀ (e.symm l)).2⟩
  refine genericHilbertSeries_eq_frobergSeries_of_exists_termwiseLE hw f₀' ?_
  have hideal : idealOfTuple f₀' = idealOfTuple f₀ := by
    have hcomp := idealOfTuple_comp_equiv (w := w) e f₀'
    have hfun : (fun l ↦ f₀' (e l)) = f₀ := by
      ext1 l
      exact Subtype.ext (congrArg (fun x ↦ (f₀ x : MvPolynomial σ k)) (e.symm_apply_apply l))
    rw [hfun] at hcomp
    exact hcomp.symm
  have hser : hilbertSeriesOfTuple k w d f₀' = hilbertSeriesOfTuple k w (d ∘ e) f₀ := by
    rw [hilbertSeriesOfTuple_def, hilbertSeriesOfTuple_def, hideal]
  rw [hser, hf₀]
  exact TermwiseLE.refl _

/-- If `f` is a tuple of homogeneous forms and `∀ l, ¬ d l ≤ α`, then
`(S ⧸ idealOfTuple f)_α` has full dimension `dim_k S_α`. -/
theorem coeff_hilbertSeriesOfTuple_of_forall_not_le
    {r : ℕ} {d : Fin r → (ι →₀ ℕ)} (f : WeightedFormTuple k w d) {α : ι →₀ ℕ}
    (hnot : ∀ l : Fin r, ¬ d l ≤ α) :
    MvPowerSeries.coeff α (hilbertSeriesOfTuple k w d f) =
      MvPowerSeries.coeff α (multiHilbertSeries k (weightedHomogeneousSubmodule k w)) := by
  classical
  rw [coeff_hilbertSeriesOfTuple, coeff_multiHilbertSeries, quotientPiece_def]
  have hbij : Function.Bijective
      ((Ideal.Quotient.mkₐ k (idealOfTuple f)).toLinearMap.submoduleMap
        (weightedHomogeneousSubmodule k w α)) := by
    refine ⟨?_, LinearMap.submoduleMap_surjective _ _⟩
    intro x y hxy
    have hsub : (x : MvPolynomial σ k) - (y : MvPolynomial σ k) ∈ idealOfTuple f :=
      Ideal.Quotient.eq.1 (congrArg Subtype.val hxy)
    rw [idealOfTuple_def, Ideal.mem_span_range_iff_exists_fun] at hsub
    obtain ⟨g, hg⟩ := hsub
    have hcomp := congrArg (weightedHomogeneousComponent w α) hg
    have hxy_hom : IsWeightedHomogeneous w
        ((x : MvPolynomial σ k) - (y : MvPolynomial σ k)) α :=
      (weightedHomogeneousSubmodule k w α).sub_mem x.2 y.2
    rw [weightedHomogeneousComponent_eq_self hxy_hom, map_sum] at hcomp
    have hzero : (x : MvPolynomial σ k) - (y : MvPolynomial σ k) = 0 := by
      rw [← hcomp]
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      ext m
      rw [MvPolynomial.coeff_weightedHomogeneousComponent]
      split_ifs with hm
      · by_contra hc
        rw [MvPolynomial.coeff_mul] at hc
        obtain ⟨ab, hab, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
        have hb : (f l : MvPolynomial σ k).coeff ab.2 ≠ 0 := right_ne_zero_of_mul hne
        have hwa : Finsupp.weight w ab.2 = d l := (f l).2 hb
        have hm_eq := Finset.mem_antidiagonal.1 hab
        have hwm : Finsupp.weight w m = Finsupp.weight w ab.1 + Finsupp.weight w ab.2 := by
          rw [← hm_eq, map_add]
        rw [hm, hwa] at hwm
        exact hnot l (hwm ▸ le_add_self)
      · rfl
    exact Subtype.ext (sub_eq_zero.1 hzero)
  exact congrArg (Nat.cast : ℕ → ℤ) (LinearEquiv.ofBijective _ hbij).finrank_eq.symm

/-- If a monomial `monomial e₀ 1` lies in an ideal `I`, then every multiple `monomial e 1` with
`e₀ ≤ e` also lies in `I`. -/
theorem monomial_mem_of_le {I : Ideal (MvPolynomial σ k)} {e₀ e : σ →₀ ℕ}
    (he₀ : MvPolynomial.monomial e₀ (1 : k) ∈ I) (hle : e₀ ≤ e) :
    MvPolynomial.monomial e (1 : k) ∈ I := by
  have hmul : MvPolynomial.monomial e (1 : k) =
      MvPolynomial.monomial (e - e₀) 1 * MvPolynomial.monomial e₀ 1 := by
    rw [MvPolynomial.monomial_mul_monomial, mul_one, tsub_add_cancel_of_le hle]
  rw [hmul]
  exact I.mul_mem_left _ he₀

/-- When every exponent vector of weight `α` gives a zero image in the quotient piece, the
quotient piece vanishes (`= ⊥`). -/
theorem quotientPiece_eq_bot_of_forall_mem {I : Ideal (MvPolynomial σ k)} {α : ι →₀ ℕ}
    (hall : ∀ e : σ →₀ ℕ, Finsupp.weight w e = α → MvPolynomial.monomial e (1 : k) ∈ I) :
    quotientPiece (weightedHomogeneousSubmodule k w) I α = ⊥ := by
  rw [Submodule.eq_bot_iff]
  rintro x hx
  obtain ⟨p, hp, rfl⟩ := (mem_quotientPiece_iff _ _).1 hx
  rw [p.as_sum, map_sum]
  refine Finset.sum_eq_zero fun e he ↦ ?_
  have hwe : Finsupp.weight w e = α := hp (MvPolynomial.mem_support_iff.1 he)
  have hmono : MvPolynomial.monomial e (p.coeff e) =
      MvPolynomial.C (p.coeff e) * MvPolynomial.monomial e 1 := by
    rw [MvPolynomial.C_mul_monomial, mul_one]
  rw [hmono, map_mul, Ideal.Quotient.eq_zero_iff_mem.2 (hall e hwe), mul_zero]

/-- If `basisExps` is a list of exponents of weight `α` whose quotient images span all quotient
images of weight-`α` monomials, then `finrank k (quotientPiece ... I α) ≤ basisExps.length`. -/
theorem finrank_quotientPiece_le_of_span {I : Ideal (MvPolynomial σ k)} {α : ι →₀ ℕ}
    (basisExps : List (σ →₀ ℕ))
    (hbasis : ∀ e ∈ basisExps, Finsupp.weight w e = α)
    (hspan : ∀ e : σ →₀ ℕ, Finsupp.weight w e = α →
      Ideal.Quotient.mk I (MvPolynomial.monomial e (1 : k)) ∈
        Submodule.span k (Set.range fun j : Fin basisExps.length ↦
          Ideal.Quotient.mk I (MvPolynomial.monomial (basisExps[j]) (1 : k)))) :
    Module.finrank k (quotientPiece (weightedHomogeneousSubmodule k w) I α) ≤
      basisExps.length := by
  classical
  let qmk : MvPolynomial σ k →ₐ[k] MvPolynomial σ k ⧸ I := Ideal.Quotient.mkₐ k I
  let V := quotientPiece (weightedHomogeneousSubmodule k w) I α
  let vecs : Fin basisExps.length → V :=
    fun j ↦ ⟨qmk (MvPolynomial.monomial (basisExps[j]) 1),
      mk_mem_quotientPiece _ I
        (isWeightedHomogeneous_monomial w _ 1 (hbasis _ (List.getElem_mem _)))⟩
  have htop : Submodule.span k (Set.range vecs) = ⊤ := by
    rw [eq_top_iff]
    rintro x _
    obtain ⟨p, hp, hpx⟩ := (mem_quotientPiece_iff _ _).1 x.2
    have hq_mem : ∀ (e) (he : e ∈ p.support),
        (⟨qmk (MvPolynomial.monomial e 1),
          mk_mem_quotientPiece _ I (isWeightedHomogeneous_monomial w e 1
            (hp (MvPolynomial.mem_support_iff.1 he)))⟩ : V) ∈
          Submodule.span k (Set.range vecs) := by
      intro e he
      have hsp := hspan e (hp (MvPolynomial.mem_support_iff.1 he))
      rw [Finsupp.mem_span_range_iff_exists_finsupp] at hsp ⊢
      obtain ⟨c, hc⟩ := hsp
      refine ⟨c, Subtype.ext ?_⟩
      change (c.sum fun i a ↦ a • vecs i : V).1 = qmk (MvPolynomial.monomial e 1)
      rw [Finsupp.sum, Submodule.coe_sum]
      change ∑ i ∈ c.support, c i • qmk (MvPolynomial.monomial (basisExps[i]) 1) =
        qmk (MvPolynomial.monomial e 1)
      exact hc
    have hx_eq : x = ∑ e ∈ p.support.attach, p.coeff e.1 •
        (⟨qmk (MvPolynomial.monomial e.1 1),
          mk_mem_quotientPiece _ I (isWeightedHomogeneous_monomial w e.1 1
            (hp (MvPolynomial.mem_support_iff.1 e.2)))⟩ : V) := by
      apply Subtype.ext
      rw [← hpx]
      change Ideal.Quotient.mk I p = _
      conv_lhs => rw [p.as_sum, map_sum, ← Finset.sum_attach]
      rw [Submodule.coe_sum]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      change qmk (MvPolynomial.monomial e.1 (p.coeff e.1)) =
        p.coeff e.1 • qmk (MvPolynomial.monomial e.1 1)
      conv_lhs => rw [← mul_one (p.coeff e.1), ← smul_eq_mul, ← MvPolynomial.smul_monomial]
      rw [map_smul]
    rw [hx_eq]
    exact Submodule.sum_mem _ fun e _ ↦ Submodule.smul_mem _ _ (hq_mem e.1 e.2)
  have hle : Module.finrank k V ≤ (Set.range vecs).toFinset.card := by
    have hsp := finrank_span_le_card (R := k) (Set.range vecs)
    rwa [htop, finrank_top] at hsp
  have hcard : (Set.range vecs).toFinset.card ≤ basisExps.length := by
    rw [Set.toFinset_range]
    exact Finset.card_image_le.trans (by simp)
  exact hle.trans hcard

end PermutationsAndMonomials

/-! ### 4. Explicit exponent lists and decidable left-inverse rank certificates -/

section ExponentEnumeration

/-- Explicit exponent `Fin 2 ⊕ Fin 2 →₀ ℕ` representing `x₀^i x₁^(a-i) y₀^j y₁^(b-j)`. -/
noncomputable def p1p1Exp (i₁ i₂ j₁ j₂ : ℕ) : (Fin 2 ⊕ Fin 2) →₀ ℕ :=
  Finsupp.single (Sum.inl 0) i₁ + Finsupp.single (Sum.inl 1) i₂ +
    Finsupp.single (Sum.inr 0) j₁ + Finsupp.single (Sum.inr 1) j₂

theorem p1p1Exp_def (i₁ i₂ j₁ j₂ : ℕ) :
    p1p1Exp i₁ i₂ j₁ j₂ =
      Finsupp.single (Sum.inl 0) i₁ + Finsupp.single (Sum.inl 1) i₂ +
        Finsupp.single (Sum.inr 0) j₁ + Finsupp.single (Sum.inr 1) j₂ := (rfl)

@[simp]
theorem p1p1Exp_weight (i₁ i₂ j₁ j₂ : ℕ) :
    Finsupp.weight p1p1Weights (p1p1Exp i₁ i₂ j₁ j₂) = bideg (i₁ + i₂) (j₁ + j₂) := by
  simp only [p1p1Exp, map_add, Finsupp.weight_apply]
  ext v; fin_cases v <;> simp [p1p1Weights_def]

theorem p1p1Exp_add (a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : ℕ) :
    p1p1Exp a₁ b₁ c₁ d₁ + p1p1Exp a₂ b₂ c₂ d₂ =
      p1p1Exp (a₁ + a₂) (b₁ + b₂) (c₁ + c₂) (d₁ + d₂) := by
  simp only [p1p1Exp, Finsupp.single_add]
  abel

/-- Every exponent `e : (Fin 2 ⊕ Fin 2) →₀ ℕ` of `p1p1Weights`-weight `bideg a b` equals
`p1p1Exp i (a - i) j (b - j)` for `i = e (Sum.inl 0) ≤ a` and `j = e (Sum.inr 0) ≤ b`. -/
theorem eq_p1p1Exp_of_weight {e : (Fin 2 ⊕ Fin 2) →₀ ℕ} {a b : ℕ}
    (he : Finsupp.weight p1p1Weights e = bideg a b) :
    ∃ i ≤ a, ∃ j ≤ b, e = p1p1Exp i (a - i) j (b - j) := by
  have hx : e (Sum.inl 0) + e (Sum.inl 1) = a := by
    have h0 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) he
    simp only [Finsupp.weight_apply, p1p1Weights_def, Fin.isValue, zero_nsmul, implies_true,
      Finsupp.sum_fintype, Fintype.sum_sum_type, Sum.elim_inl, Finsupp.smul_single, smul_eq_mul,
      mul_one, Fin.sum_univ_two, Sum.elim_inr, Finsupp.coe_add, Pi.add_apply,
      Finsupp.single_eq_same, ne_eq, zero_ne_one, not_false_eq_true, Finsupp.single_eq_of_ne,
      add_zero, bideg_apply_zero] at h0
    exact h0
  have hy : e (Sum.inr 0) + e (Sum.inr 1) = b := by
    have h1 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) he
    simp only [Finsupp.weight_apply, p1p1Weights_def, Fin.isValue, zero_nsmul, implies_true,
      Finsupp.sum_fintype, Fintype.sum_sum_type, Sum.elim_inl, Finsupp.smul_single, smul_eq_mul,
      mul_one, Fin.sum_univ_two, Sum.elim_inr, Finsupp.coe_add, Pi.add_apply, ne_eq, one_ne_zero,
      not_false_eq_true, Finsupp.single_eq_of_ne, add_zero, Finsupp.single_eq_same, zero_add,
      bideg_apply_one] at h1
    exact h1
  refine ⟨e (Sum.inl 0), by omega, e (Sum.inr 0), by omega, ?_⟩
  ext v
  rcases v with i | j
  · fin_cases i <;> simp [p1p1Exp, show e (Sum.inl 1) = a - e (Sum.inl 0) by omega]
  · fin_cases j <;> simp [p1p1Exp, show e (Sum.inr 1) = b - e (Sum.inr 0) by omega]

/-- List of all integer-tuple exponent encodings `(i, a - i, j, b - j)` for bidegree `(a, b)` on
$\mathbb{P}^1 \times \mathbb{P}^1$. -/
def p1p1ExpsList (a b : ℕ) : List (ℕ × ℕ × ℕ × ℕ) :=
  (List.range (a + 1)).flatMap fun i ↦
    (List.range (b + 1)).map fun j ↦ (i, a - i, j, b - j)

theorem p1p1ExpsList_def (a b : ℕ) :
    p1p1ExpsList a b =
      (List.range (a + 1)).flatMap fun i ↦
        (List.range (b + 1)).map fun j ↦ (i, a - i, j, b - j) := (rfl)

/-- Explicit exponent `(Fin 3 × Fin 2) →₀ ℕ` representing
`x₀^i₀ x₁^i₁ y₀^j₀ y₁^j₁ z₀^k₀ z₁^k₁`. -/
noncomputable def p1CubeExp (i₀ i₁ j₀ j₁ k₀ k₁ : ℕ) : (Fin 3 × Fin 2) →₀ ℕ :=
  Finsupp.single (0, 0) i₀ + Finsupp.single (0, 1) i₁ +
    Finsupp.single (1, 0) j₀ + Finsupp.single (1, 1) j₁ +
    Finsupp.single (2, 0) k₀ + Finsupp.single (2, 1) k₁

theorem p1CubeExp_def (i₀ i₁ j₀ j₁ k₀ k₁ : ℕ) :
    p1CubeExp i₀ i₁ j₀ j₁ k₀ k₁ =
      Finsupp.single (0, 0) i₀ + Finsupp.single (0, 1) i₁ +
        Finsupp.single (1, 0) j₀ + Finsupp.single (1, 1) j₁ +
        Finsupp.single (2, 0) k₀ + Finsupp.single (2, 1) k₁ := (rfl)

@[simp]
theorem p1CubeExp_weight (i₀ i₁ j₀ j₁ k₀ k₁ : ℕ) :
    Finsupp.weight (p1PowWeights 3) (p1CubeExp i₀ i₁ j₀ j₁ k₀ k₁) =
      trideg (i₀ + i₁) (j₀ + j₁) (k₀ + k₁) := by
  simp only [p1CubeExp, map_add, Finsupp.weight_apply, p1PowWeights_apply]
  ext v; fin_cases v <;> simp

theorem p1CubeExp_add (i₀ i₁ j₀ j₁ k₀ k₁ i₀' i₁' j₀' j₁' k₀' k₁' : ℕ) :
    p1CubeExp i₀ i₁ j₀ j₁ k₀ k₁ + p1CubeExp i₀' i₁' j₀' j₁' k₀' k₁' =
      p1CubeExp (i₀ + i₀') (i₁ + i₁') (j₀ + j₀') (j₁ + j₁') (k₀ + k₀') (k₁ + k₁') := by
  simp only [p1CubeExp, Finsupp.single_add]
  abel

/-- Every exponent `e : (Fin 3 × Fin 2) →₀ ℕ` of `p1PowWeights 3`-weight `trideg a b c` equals
`p1CubeExp i (a - i) j (b - j) m (c - m)` with `i ≤ a`, `j ≤ b`, `m ≤ c`. -/
theorem eq_p1CubeExp_of_weight {e : (Fin 3 × Fin 2) →₀ ℕ} {a b c : ℕ}
    (he : Finsupp.weight (p1PowWeights 3) e = trideg a b c) :
    ∃ i ≤ a, ∃ j ≤ b, ∃ m ≤ c, e = p1CubeExp i (a - i) j (b - j) m (c - m) := by
  have hsum (u : Fin 3) : (Finsupp.weight (p1PowWeights 3) e) u = e (u, 0) + e (u, 1) := by
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    simp only [p1PowWeights_apply, Finsupp.smul_single, smul_eq_mul, mul_one, Fintype.sum_prod_type,
      Fin.sum_univ_two, Fin.isValue, Fin.sum_univ_three, Finsupp.coe_add, Pi.add_apply,
      Finsupp.single_apply]
    fin_cases u <;> simp
  have hx : e (0, 0) + e (0, 1) = a := by
    simpa [hsum 0] using congrArg (fun f : Fin 3 →₀ ℕ ↦ f 0) he
  have hy : e (1, 0) + e (1, 1) = b := by
    simpa [hsum 1] using congrArg (fun f : Fin 3 →₀ ℕ ↦ f 1) he
  have hz : e (2, 0) + e (2, 1) = c := by
    simpa [hsum 2] using congrArg (fun f : Fin 3 →₀ ℕ ↦ f 2) he
  refine ⟨e (0, 0), by omega, e (1, 0), by omega, e (2, 0), by omega, ?_⟩
  ext ⟨u, v⟩
  fin_cases u <;> fin_cases v <;>
    simp [p1CubeExp, show e (0, 1) = a - e (0, 0) by omega,
      show e (1, 1) = b - e (1, 0) by omega, show e (2, 1) = c - e (2, 0) by omega]

/-- List of all integer-tuple exponent encodings `(i, j, m)` for tridegree `(a, b, c)` on
$(\mathbb{P}^1)^3$. -/
def p1CubeExpsList (a b c : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range (a + 1)).flatMap fun i ↦
    (List.range (b + 1)).flatMap fun j ↦
      (List.range (c + 1)).map fun m ↦ (i, j, m)

theorem p1CubeExpsList_def (a b c : ℕ) :
    p1CubeExpsList a b c =
      (List.range (a + 1)).flatMap fun i ↦
        (List.range (b + 1)).flatMap fun j ↦
          (List.range (c + 1)).map fun m ↦ (i, j, m) := (rfl)

end ExponentEnumeration

section Certificates

/-- Univariate integer polynomial encoded as a coefficient list `[c₀, c₁, …]` (`∑ c_i t^i`). -/
abbrev PolyZ : Type := List ℤ

/-- Evaluate a `PolyZ` at an element `t : R` of any commutative ring. -/
@[expose] def evalPolyZ {R : Type*} [Ring R] (t : R) : PolyZ → R
  | [] => 0
  | c :: cs => (c : R) + t * evalPolyZ t cs

/-- Addition of `PolyZ`. -/
@[expose] def addPolyZ : PolyZ → PolyZ → PolyZ
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: addPolyZ p q

/-- Negation of `PolyZ`. -/
@[expose] def negPolyZ : PolyZ → PolyZ := List.map Neg.neg

/-- Scalar multiplication of `PolyZ`. -/
@[expose] def smulPolyZ (c : ℤ) : PolyZ → PolyZ :=
  if c = 0 then fun _ ↦ [] else List.map (c * ·)

/-- Multiplication of `PolyZ`. -/
@[expose] def mulPolyZ : PolyZ → PolyZ → PolyZ
  | [], _ => []
  | a :: p, q => addPolyZ (smulPolyZ a q) (0 :: mulPolyZ p q)

/-- Canonical trimmed equality on `PolyZ` (checks equality of evaluated polynomials at `ℤ[X]` via
list trimming). -/
@[expose] def trimPolyZ : PolyZ → PolyZ
  | [] => []
  | a :: p =>
    match trimPolyZ p with
    | [] => if a = 0 then [] else [a]
    | p' => a :: p'

/-- Equality test for `PolyZ` after trimming trailing zeros. -/
@[expose] def eqPolyZ (p q : PolyZ) : Bool := trimPolyZ p == trimPolyZ q

@[simp]
theorem evalPolyZ_nil {R : Type*} [Ring R] (t : R) : evalPolyZ t [] = 0 := rfl

@[simp]
theorem evalPolyZ_cons {R : Type*} [Ring R] (t : R) (c : ℤ) (cs : PolyZ) :
    evalPolyZ t (c :: cs) = (c : R) + t * evalPolyZ t cs := rfl

theorem evalPolyZ_addPolyZ {R : Type*} [Ring R] (t : R) (p q : PolyZ) :
    evalPolyZ t (addPolyZ p q) = evalPolyZ t p + evalPolyZ t q := by
  induction p generalizing q with
  | nil => cases q <;> simp [addPolyZ]
  | cons a p ih =>
    cases q with
    | nil => simp [addPolyZ]
    | cons b q =>
      simp only [addPolyZ, evalPolyZ_cons, Int.cast_add, ih q, mul_add]
      abel

theorem evalPolyZ_negPolyZ {R : Type*} [Ring R] (t : R) (p : PolyZ) :
    evalPolyZ t (negPolyZ p) = -evalPolyZ t p := by
  induction p with
  | nil => simp [negPolyZ]
  | cons a p ih =>
    simp only [negPolyZ, List.map_cons, evalPolyZ_cons, Int.cast_neg]
    change -(a : R) + t * evalPolyZ t (negPolyZ p) = -((a : R) + t * evalPolyZ t p)
    rw [ih, mul_neg, neg_add]

theorem evalPolyZ_smulPolyZ {R : Type*} [CommRing R] (t : R) (c : ℤ) (p : PolyZ) :
    evalPolyZ t (smulPolyZ c p) = (c : R) * evalPolyZ t p := by
  unfold smulPolyZ
  split_ifs with hc
  · subst hc; simp
  · induction p with
    | nil => simp
    | cons a p ih =>
      simp only [List.map_cons, evalPolyZ_cons, Int.cast_mul]
      rw [ih]
      ring

theorem evalPolyZ_mulPolyZ {R : Type*} [CommRing R] (t : R) (p q : PolyZ) :
    evalPolyZ t (mulPolyZ p q) = evalPolyZ t p * evalPolyZ t q := by
  induction p with
  | nil => simp [mulPolyZ]
  | cons a p ih =>
    simp only [mulPolyZ, evalPolyZ_addPolyZ, evalPolyZ_smulPolyZ, evalPolyZ_cons,
      Int.cast_zero, zero_add, ih]
    ring

theorem evalPolyZ_trimPolyZ {R : Type*} [Ring R] (t : R) (p : PolyZ) :
    evalPolyZ t (trimPolyZ p) = evalPolyZ t p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    simp only [trimPolyZ]
    cases h : trimPolyZ p with
    | nil =>
      split_ifs with ha
      · subst ha
        simp only [evalPolyZ_nil, evalPolyZ_cons, Int.cast_zero, zero_add]
        rw [← ih, h, evalPolyZ_nil, mul_zero]
      · simp only [evalPolyZ_cons, evalPolyZ_nil, mul_zero, add_zero]
        rw [← ih, h, evalPolyZ_nil, mul_zero, add_zero]
    | cons b q =>
      simp only [evalPolyZ_cons]
      change (a : R) + t * evalPolyZ t (b :: q) = _
      rw [← h, ih]

theorem evalPolyZ_eq_of_eqPolyZ {R : Type*} [Ring R] (t : R) {p q : PolyZ}
    (h : eqPolyZ p q = true) : evalPolyZ t p = evalPolyZ t q := by
  have heq : trimPolyZ p = trimPolyZ q := beq_iff_eq.1 h
  rw [← evalPolyZ_trimPolyZ t p, ← evalPolyZ_trimPolyZ t q, heq]

/-- Inner product of two integer lists (missing entries treated as zero). -/
@[expose] def dotInt : List ℤ → List ℤ → ℤ
  | a :: as, b :: bs => a * b + dotInt as bs
  | _, _ => 0

/-- Check `B * M = d • I` over `ℤ`, where `Mcols[j]` is column `j` of `M`:
`B[i] · M_cols[j] = (if i == j then d else 0)`. -/
@[expose] def checkIntLeftInv (B Mcols : List (List ℤ)) (d : ℤ) : Bool :=
  B.length == Mcols.length &&
  (List.range B.length).all fun i ↦
    (List.range Mcols.length).all fun j ↦
      dotInt (B.getD i []) (Mcols.getD j []) == (if i == j then d else 0)

theorem checkIntLeftInv_def (B Mcols : List (List ℤ)) (d : ℤ) :
    checkIntLeftInv B Mcols d =
      (B.length == Mcols.length &&
      (List.range B.length).all fun i ↦
        (List.range Mcols.length).all fun j ↦
          dotInt (B.getD i []) (Mcols.getD j []) == (if i == j then d else 0)) := (rfl)

/-- Inner product of two `PolyZ` lists. -/
@[expose] def dotPolyZ : List PolyZ → List PolyZ → PolyZ
  | a :: as, b :: bs => addPolyZ (mulPolyZ a b) (dotPolyZ as bs)
  | _, _ => []

/-- Check `B * M = d • I` over `ℤ[t]`, where `Mcols[j]` is column `j` of `M`. -/
@[expose] def checkPolyZLeftInv (B Mcols : List (List PolyZ)) (d : PolyZ) : Bool :=
  B.length == Mcols.length &&
  (List.range B.length).all fun i ↦
    (List.range Mcols.length).all fun j ↦
      eqPolyZ (dotPolyZ (B.getD i []) (Mcols.getD j [])) (if i == j then d else [])

theorem checkPolyZLeftInv_def (B Mcols : List (List PolyZ)) (d : PolyZ) :
    checkPolyZLeftInv B Mcols d =
      (B.length == Mcols.length &&
      (List.range B.length).all fun i ↦
        (List.range Mcols.length).all fun j ↦
          eqPolyZ (dotPolyZ (B.getD i []) (Mcols.getD j [])) (if i == j then d else [])) := (rfl)

/-- Soundness of `dotInt` relative to `Finset.sum` over `Fin n`. -/
theorem sum_eq_dotInt {k : Type*} [Ring k] (a b : List ℤ) {n : ℕ}
    (ha : a.length ≤ n) (hb : b.length ≤ n) :
    (∑ r : Fin n, (a.getD r.1 0 : k) * (b.getD r.1 0 : k)) = (dotInt a b : k) := by
  induction a generalizing b n with
  | nil => simp [dotInt]
  | cons x xs ih =>
    cases b with
    | nil => simp [dotInt]
    | cons y ys =>
      cases n with
      | zero => simp at ha
      | succ n =>
        rw [Fin.sum_univ_succ]
        simp only [dotInt, Int.cast_add, Int.cast_mul]
        congr 1
        exact ih ys (Nat.le_of_succ_le_succ ha) (Nat.le_of_succ_le_succ hb)

/-- Soundness of `dotPolyZ` evaluated at `t : k`. -/
theorem sum_eq_evalPolyZ_dotPolyZ {k : Type*} [CommRing k] (t : k) (a b : List PolyZ) {n : ℕ}
    (ha : a.length ≤ n) (hb : b.length ≤ n) :
    (∑ r : Fin n, evalPolyZ t (a.getD r.1 []) * evalPolyZ t (b.getD r.1 [])) =
      evalPolyZ t (dotPolyZ a b) := by
  induction a generalizing b n with
  | nil => simp [dotPolyZ]
  | cons x xs ih =>
    cases b with
    | nil => simp [dotPolyZ]
    | cons y ys =>
      cases n with
      | zero => simp at ha
      | succ n =>
        rw [Fin.sum_univ_succ]
        simp only [dotPolyZ, evalPolyZ_addPolyZ, evalPolyZ_mulPolyZ]
        congr 1
        exact ih ys (Nat.le_of_succ_le_succ ha) (Nat.le_of_succ_le_succ hb)

/-- Core quotient-dimension upper bound from an integer left-inverse certificate over any field
`k` (valid whenever `(d : k) ≠ 0`, in particular for every field when `d = ±1`).
Given:
- `surv : List (σ →₀ ℕ)` (surviving exponents of weight `α`),
- `freeIdxs : List ℕ` and `pivIdxs : List ℕ` (indices `< surv.length` whose union with killed
  exponents spans `S_α / I`),
- `rels : List (List ℤ)` of length `m` where each `rels[r]` represents a linear relation
  `∑ j, (rels[r][j] : k) • mk(monomial surv[j] 1) = 0` in `S / I`,
- `B : List (List ℤ)` of size `pivIdxs.length × m`,
- `d : ℤ` with `(d : k) ≠ 0`,
if `B * M_piv = d • I` where `M_piv` consists of the columns `pivIdxs` of `rels`, then
`finrank k (quotientPiece ... I α) ≤ freeIdxs.length`. -/
theorem finrank_quotientPiece_le_of_intCert {ι σ k : Type*} [Field k] {w : σ → (ι →₀ ℕ)}
    {I : Ideal (MvPolynomial σ k)} {α : ι →₀ ℕ}
    (surv : List (σ →₀ ℕ)) (hsurv : ∀ e ∈ surv, Finsupp.weight w e = α)
    (freeIdxs pivIdxs : List ℕ)
    (hfree_lt : ∀ i ∈ freeIdxs, i < surv.length)
    (hpiv_lt : ∀ i ∈ pivIdxs, i < surv.length)
    (hcov : ∀ i < surv.length, i ∈ freeIdxs ∨ i ∈ pivIdxs)
    (hgen_cov : ∀ e : σ →₀ ℕ, Finsupp.weight w e = α →
      MvPolynomial.monomial e (1 : k) ∈ I ∨ e ∈ surv)
    (rels : List (List ℤ))
    (hrels : ∀ r : Fin rels.length,
      (∑ j : Fin surv.length,
        (rels[r].getD j.1 0 : k) •
          Ideal.Quotient.mk I (MvPolynomial.monomial (surv[j]) (1 : k))) = 0)
    (B : List (List ℤ)) (hB_len : ∀ b ∈ B, b.length ≤ rels.length)
    {d : ℤ} (hd : (d : k) ≠ 0)
    (hcert : checkIntLeftInv B
      (pivIdxs.map fun c ↦ rels.map fun row ↦ row.getD c 0) d = true) :
    Module.finrank k (quotientPiece (weightedHomogeneousSubmodule k w) I α) ≤
      freeIdxs.length := by
  classical
  let freeExps : List (σ →₀ ℕ) :=
    freeIdxs.attach.map fun i ↦ surv[i.1]' (hfree_lt i.1 i.2)
  have hfreeExps_len : freeExps.length = freeIdxs.length := by simp [freeExps]
  rw [← hfreeExps_len]
  refine finrank_quotientPiece_le_of_span (w := w) freeExps ?_ ?_
  · intro e he
    simp only [freeExps, List.mem_map, List.mem_attach, true_and, Subtype.exists] at he
    obtain ⟨i, hi, rfl⟩ := he
    exact hsurv _ (List.getElem_mem _)
  · let S := Submodule.span k (Set.range fun j : Fin freeExps.length ↦
        Ideal.Quotient.mk I (MvPolynomial.monomial (freeExps[j]) (1 : k)))
    have hidx_mem_free : ∀ i (hi : i < surv.length), i ∈ freeIdxs →
        Ideal.Quotient.mk I (MvPolynomial.monomial (surv[i]) (1 : k)) ∈ S := by
      intro i hi hmem
      obtain ⟨j, hj_lt, hj_eq⟩ := List.getElem_of_mem hmem
      have hidx : freeExps[j]'(by simp [freeExps, hj_lt]) = surv[i] := by
        simp [freeExps, hj_eq]
      rw [← hidx]
      exact Submodule.subset_span (Set.mem_range.2 ⟨⟨j, by simp [freeExps, hj_lt]⟩, rfl⟩)
    let Mcols := pivIdxs.map fun c ↦ rels.map fun row ↦ row.getD c 0
    have hcert_and : (B.length == Mcols.length) = true ∧
        ((List.range B.length).all fun i ↦ (List.range Mcols.length).all fun j ↦
          dotInt (B.getD i []) (Mcols.getD j []) == (if i == j then d else 0)) = true := by
      have hc := hcert
      rw [checkIntLeftInv, Bool.and_eq_true] at hc
      exact hc
    have hlen_eq : B.length = pivIdxs.length := by
      have := beq_iff_eq.1 hcert_and.1
      simpa [Mcols] using this
    have hmat_eq : ∀ (i) (_ : i < B.length) (j) (hj : j < pivIdxs.length),
        dotInt (B.getD i []) (rels.map fun row ↦ row.getD (pivIdxs[j]'hj) 0) =
          if i = j then d else 0 := by
      intro i hi j hj
      have hall := List.all_eq_true.1 hcert_and.2 i (List.mem_range.2 hi)
      have hj' : j ∈ List.range Mcols.length := List.mem_range.2 (by simpa [Mcols] using hj)
      have hij := List.all_eq_true.1 hall j hj'
      have heq := beq_iff_eq.1 hij
      have hcol : Mcols.getD j [] = rels.map fun row ↦ row.getD (pivIdxs[j]) 0 := by
        simp [Mcols, List.getD_eq_getElem?_getD, hj]
      rw [← hcol]
      simpa using heq
    have hpiv_mem : ∀ p (hp : p < pivIdxs.length),
        Ideal.Quotient.mk I
          (MvPolynomial.monomial (surv[pivIdxs[p]]'(hpiv_lt _ (List.getElem_mem hp))) 1) ∈ S := by
      intro p hp
      let coeffPiv : Fin rels.length → k := fun r ↦ ((B.getD p []).getD r.1 0 : k)
      have hcomb0 :
          (∑ r : Fin rels.length, coeffPiv r •
            ∑ j : Fin surv.length,
              (rels[r].getD j.1 0 : k) •
                Ideal.Quotient.mk I (MvPolynomial.monomial (surv[j]) (1 : k))) = 0 := by
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        rw [hrels r, smul_zero]
      have hswap :
          (∑ j : Fin surv.length,
            (∑ r : Fin rels.length, coeffPiv r * (rels[r].getD j.1 0 : k)) •
              Ideal.Quotient.mk I (MvPolynomial.monomial (surv[j]) (1 : k))) = 0 := by
        rw [← hcomb0]
        simp_rw [Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_smul]
      let c_of : Fin surv.length → k := fun j ↦
        ∑ r : Fin rels.length, coeffPiv r * (rels[r].getD j.1 0 : k)
      let x_of : Fin surv.length → (MvPolynomial σ k ⧸ I) := fun j ↦
        Ideal.Quotient.mk I (MvPolynomial.monomial (surv[j]) (1 : k))
      have hpiv_inj : ∀ a b : Fin pivIdxs.length, pivIdxs[a.1] = pivIdxs[b.1] → a = b := by
        intro a b hab
        have hlt_a : a.1 < B.length := by rw [hlen_eq]; exact a.2
        have hdiag_a :
            dotInt (B.getD a.1 []) (rels.map fun row ↦ row.getD (pivIdxs[a.1]) 0) = d := by
          simpa using hmat_eq a.1 hlt_a a.1 a.2
        have hdiag_b :
            dotInt (B.getD a.1 []) (rels.map fun row ↦ row.getD (pivIdxs[b.1]) 0) =
              if a.1 = b.1 then d else 0 :=
          hmat_eq a.1 hlt_a b.1 b.2
        rw [← hab, hdiag_a] at hdiag_b
        by_contra hne
        have hne_nat : a.1 ≠ b.1 := fun h ↦ hne (Fin.ext h)
        rw [ite_eq_right hne_nat] at hdiag_b
        exact hd (by simpa using congrArg (Int.cast : ℤ → k) hdiag_b)
      have hsplit :
          (∑ j : Fin surv.length, c_of j • x_of j) =
            (∑ q : Fin pivIdxs.length,
              c_of ⟨pivIdxs[q.1], hpiv_lt _ (List.getElem_mem q.2)⟩ •
                x_of ⟨pivIdxs[q.1], hpiv_lt _ (List.getElem_mem q.2)⟩) +
            (∑ j ∈ Finset.univ.filter fun j : Fin surv.length ↦ j.1 ∉ pivIdxs,
              c_of j • x_of j) := by
        have hpiv_map :
            (Finset.univ.filter fun j : Fin surv.length ↦ j.1 ∈ pivIdxs) =
              Finset.univ.image (fun q : Fin pivIdxs.length ↦
                (⟨pivIdxs[q.1], hpiv_lt _ (List.getElem_mem q.2)⟩ : Fin surv.length)) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · intro hj
            obtain ⟨q, hq, hqj⟩ := List.getElem_of_mem hj
            exact ⟨⟨q, hq⟩, Fin.ext hqj⟩
          · rintro ⟨q, rfl⟩
            exact List.getElem_mem q.2
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun j : Fin surv.length ↦ j.1 ∈ pivIdxs),
          hpiv_map, Finset.sum_image]
        intro a _ b _ hab
        exact hpiv_inj a b (congrArg Fin.val hab)
      have hterm_piv : ∀ q : Fin pivIdxs.length,
          c_of ⟨pivIdxs[q.1], hpiv_lt _ (List.getElem_mem q.2)⟩ =
            if p = q.1 then (d : k) else 0 := by
        intro q
        dsimp only [c_of, coeffPiv]
        have hcol_len : (rels.map fun row ↦ row.getD (pivIdxs[q.1]) 0).length ≤ rels.length := by
          simp
        have hsum_rel :
            (∑ r : Fin rels.length,
              ((B.getD p []).getD r.1 0 : k) * (rels[r].getD (pivIdxs[q.1]) 0 : k)) =
            (∑ r : Fin rels.length,
              ((B.getD p []).getD r.1 0 : k) *
                (((rels.map fun row ↦ row.getD (pivIdxs[q.1]) 0).getD r.1 0 : ℤ) : k)) := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          simp [List.getD_eq_getElem?_getD, r.2]
        have hpB : p < B.length := by rw [hlen_eq]; exact hp
        have hBmem : B.getD p [] ∈ B := by
          simp [List.getD_eq_getElem?_getD, hpB]
        rw [hsum_rel, sum_eq_dotInt _ _ (hB_len _ hBmem) hcol_len,
          hmat_eq p hpB q.1 q.2]
        split_ifs <;> simp
      have hsum_piv :
          (∑ q : Fin pivIdxs.length,
            c_of ⟨pivIdxs[q.1], hpiv_lt _ (List.getElem_mem q.2)⟩ •
              x_of ⟨pivIdxs[q.1], hpiv_lt _ (List.getElem_mem q.2)⟩) =
            (d : k) • x_of ⟨pivIdxs[p], hpiv_lt _ (List.getElem_mem hp)⟩ := by
        rw [Finset.sum_eq_single ⟨p, hp⟩]
        · rw [hterm_piv ⟨p, hp⟩, ite_eq_left rfl]
        · intro q _ hqp
          rw [hterm_piv q, ite_eq_right (fun heq ↦ hqp (Fin.ext heq.symm)), zero_smul]
        · intro h; exact (h (Finset.mem_univ _)).elim
      have hrem_mem :
          (∑ j ∈ Finset.univ.filter fun j : Fin surv.length ↦ j.1 ∉ pivIdxs,
            c_of j • x_of j) ∈ S := by
        refine Submodule.sum_mem _ fun j hj ↦ Submodule.smul_mem _ _ ?_
        have hnot : j.1 ∉ pivIdxs := (Finset.mem_filter.1 hj).2
        have hfree : j.1 ∈ freeIdxs := (hcov j.1 j.2).resolve_right hnot
        exact hidx_mem_free j.1 j.2 hfree
      rw [hsplit, hsum_piv] at hswap
      have hd_smul : (d : k) • x_of ⟨pivIdxs[p], hpiv_lt _ (List.getElem_mem hp)⟩ ∈ S := by
        have heq_neg :
            (d : k) • x_of ⟨pivIdxs[p], hpiv_lt _ (List.getElem_mem hp)⟩ =
              -(∑ j ∈ Finset.univ.filter fun j : Fin surv.length ↦ j.1 ∉ pivIdxs,
                c_of j • x_of j) := eq_neg_of_add_eq_zero_left hswap
        rw [heq_neg]
        exact S.neg_mem hrem_mem
      have hinv := S.smul_mem ((d : k)⁻¹) hd_smul
      rwa [smul_smul, inv_mul_cancel₀ hd, one_smul] at hinv
    intro e hew
    rcases hgen_cov e hew with heI | heSurv
    · rw [Ideal.Quotient.eq_zero_iff_mem.2 heI]
      exact S.zero_mem
    · obtain ⟨i, hi, hisurv⟩ := List.getElem_of_mem heSurv
      rw [← hisurv]
      rcases hcov i hi with hfi | hpi
      · exact hidx_mem_free i hi hfi
      · obtain ⟨p, hp, hpi_eq⟩ := List.getElem_of_mem hpi
        subst hpi_eq
        exact hpiv_mem p hp

end Certificates

end Papers.arxiv_2102_11516

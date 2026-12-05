module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge Guccione, Juan José Guccione,
   Christian Valqui, "Cocommutative q-cycle coalgebra structures on the dual of the truncated
   polynomial algebra", arXiv:2107.08340 (v1), https://arxiv.org/abs/2107.08340. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.RingTheory.PowerSeries.Derivative
public import TauCeti.RingTheory.MvPowerSeries.Equiv
public import TauCeti.RingTheory.MvPowerSeries.Substitution

/-!
# Polynomial Braid Sums and Bivariate Formal Power Series Bridge

Following Section 3 and Subsection 3.1 (lines 596–610, 708–715, and 809–816) of Guccione,
Guccione, and Valqui (`arXiv:2107.08340v1`), this module establishes the cubic braid sum
`R(i, j, k)`, the polynomial braid equation predicate, the canonical `K`-algebra bridge
`MvPowerSeries (Fin 2) K ≃ₐ[K] PowerSeries (PowerSeries K)` (`X 0 = x`, `X 1 = y`), `x`-wise and
`y`-wise linear operator extensions `bivarMapX` and `bivarMapY` with commutativity under
`IsCoeffLocallyFinite`, specialization at `x = 0`, and `y`-slot series substitution `bivarSubstY`.

## Main declarations

* `Papers.arxiv_2107_08340.braidSumR`, `Papers.arxiv_2107_08340.SatisfiesBraidPolyEq`: cubic
  braid sum `R(i, j, k)` and polynomial braid equation predicate (`\label{E_{ijk}}`).
* `Papers.arxiv_2107_08340.bivarToIterAlgEquiv`, `Papers.arxiv_2107_08340.bivarYCoeff`,
  `Papers.arxiv_2107_08340.bivarCoeff`, `Papers.arxiv_2107_08340.bivarMkY`,
  `Papers.arxiv_2107_08340.bivarOfX`, `Papers.arxiv_2107_08340.bivarOfY`,
  `Papers.arxiv_2107_08340.bivarSwap`: canonical `K`-algebra bridge between
  `MvPowerSeries (Fin 2) K` and `(PowerSeries K)⟦X⟧`.
* `Papers.arxiv_2107_08340.bivarMapX`, `Papers.arxiv_2107_08340.bivarMapY`,
  `Papers.arxiv_2107_08340.IsCoeffLocallyFinite`,
  `Papers.arxiv_2107_08340.bivarMapX_comm_bivarMapY`: `x`-wise and `y`-wise extensions of
  `K`-linear operators from `K⟦x⟧` to `K⟦x, y⟧` and their commutativity.
* `Papers.arxiv_2107_08340.bivarEvalZeroLeft`, `Papers.arxiv_2107_08340.bivarSubstY`,
  `Papers.arxiv_2107_08340.bivarYCoeff_bivarSubstY`: specialization `P(0, y)` and `y`-slot
  substitution `P(x, s(y))`.

## Source correspondence

* `main.tex` (`arXiv:2107.08340v1`, Section 3, lines 596–610,
  708–715, and 809–816):
  * `\label{E_{ijk}}`: `Papers.arxiv_2107_08340.braidSumR`,
    `Papers.arxiv_2107_08340.SatisfiesBraidPolyEq`
  * ``: `Papers.arxiv_2107_08340.bivarMapX`,
    `Papers.arxiv_2107_08340.bivarMapY`, `Papers.arxiv_2107_08340.bivarMapX_comm_bivarMapY`

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2107_08340

/-! ### 1. Polynomial Braid Sums and Symmetry Predicate -/

section BraidPoly

variable {K : Type*} [CommSemiring K]

/-- The cubic braid sum
`R(i, j, k) = ∑_{a + b = j} ∑_{h = 0}^i ∑_{l = 0}^k p_{ia}^h p_{kb}^l p_{hl}^1`
associated with a family `p : ℕ → ℕ → ℕ → K` of structure constants. -/
def braidSumR (p : ℕ → ℕ → ℕ → K) (i j k : ℕ) : K :=
  ∑ ab ∈ Finset.antidiagonal j, ∑ h ∈ Finset.range (i + 1), ∑ l ∈ Finset.range (k + 1),
    p i ab.1 h * p k ab.2 l * p h l 1

theorem braidSumR_def (p : ℕ → ℕ → ℕ → K) (i j k : ℕ) :
    braidSumR p i j k =
      ∑ ab ∈ Finset.antidiagonal j, ∑ h ∈ Finset.range (i + 1), ∑ l ∈ Finset.range (k + 1),
        p i ab.1 h * p k ab.2 l * p h l 1 := by rfl

/-- A family `p : ℕ → ℕ → ℕ → K` satisfies the cycle-coalgebra braid equations if
`braidSumR p i j k = braidSumR p i k j` for all `i, j, k ∈ ℕ`. -/
def SatisfiesBraidPolyEq (p : ℕ → ℕ → ℕ → K) : Prop :=
  ∀ i j k : ℕ, braidSumR p i j k = braidSumR p i k j

@[simp, grind =] theorem satisfiesBraidPolyEq_iff {p : ℕ → ℕ → ℕ → K} :
    SatisfiesBraidPolyEq p ↔ ∀ i j k : ℕ, braidSumR p i j k = braidSumR p i k j := by rfl

end BraidPoly

/-! ### 2. Bivariate Formal Power Series Bridge (`MvPowerSeries (Fin 2) K ≃ₐ[K] (K⟦X⟧)⟦X⟧`) -/

section BivariateBridge

/-- Index bijection sending `0 : Fin 2` (`x`) to `Sum.inr ()` and `1 : Fin 2` (`y`) to
`Sum.inl ()`. -/
def finTwoEquivSumUnit : Fin 2 ≃ Unit ⊕ Unit where
  toFun i := if i = 0 then Sum.inr () else Sum.inl ()
  invFun s := Sum.elim (fun _ ↦ 1) (fun _ ↦ 0) s
  left_inv i := by fin_cases i <;> rfl
  right_inv s := by cases s <;> rfl

/-- Monomial exponent `x^u y^v` in `Fin 2 →₀ ℕ`. -/
def bivarExp (u v : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 u + Finsupp.single 1 v

theorem bivarExp_def (u v : ℕ) : bivarExp u v = Finsupp.single 0 u + Finsupp.single 1 v := by rfl

@[simp, grind =] theorem bivarExp_zero_apply (u v : ℕ) : bivarExp u v 0 = u := by
  simp [bivarExp_def]
@[simp, grind =] theorem bivarExp_one_apply (u v : ℕ) : bivarExp u v 1 = v := by
  simp [bivarExp_def]
@[simp] theorem bivarExp_zero_zero : bivarExp 0 0 = 0 := by simp [bivarExp_def]
@[simp] theorem bivarExp_add (u₁ v₁ u₂ v₂ : ℕ) :
    bivarExp (u₁ + u₂) (v₁ + v₂) = bivarExp u₁ v₁ + bivarExp u₂ v₂ := by
  ext i; fin_cases i <;> simp [bivarExp_def, add_assoc, add_left_comm, add_comm]

/-- Decomposition of any bivariate multi-index `d : Fin 2 →₀ ℕ` as `bivarExp (d 0) (d 1)`. -/
theorem bivarExp_eta (d : Fin 2 →₀ ℕ) : bivarExp (d 0) (d 1) = d := by
  ext i; fin_cases i <;> simp

private lemma embDomain_finTwoEquivSumUnit (u v : ℕ) :
    Finsupp.embDomain finTwoEquivSumUnit.toEmbedding (bivarExp u v) =
      (Finsupp.single () v).sumElim (Finsupp.single () u) := by
  ext s; cases s with
  | inl a =>
    cases a
    have h1 : finTwoEquivSumUnit.toEmbedding 1 = Sum.inl () := rfl
    rw [← h1, Finsupp.embDomain_apply_self]; simp [finTwoEquivSumUnit]
  | inr a =>
    cases a
    have h0 : finTwoEquivSumUnit.toEmbedding 0 = Sum.inr () := rfl
    rw [← h0, Finsupp.embDomain_apply_self]; simp [finTwoEquivSumUnit]

private lemma embDomain_swap_bivarExp (u v : ℕ) :
    Finsupp.embDomain (Equiv.swap (0 : Fin 2) 1).toEmbedding (bivarExp v u) = bivarExp u v := by
  ext i; fin_cases i
  · simpa using Finsupp.embDomain_apply_self (Equiv.swap (0 : Fin 2) 1).toEmbedding (bivarExp v u) 1
  · simpa using Finsupp.embDomain_apply_self (Equiv.swap (0 : Fin 2) 1).toEmbedding (bivarExp v u) 0

section SemiringBridge

variable (K : Type*) [CommSemiring K]

/-- Canonical `K`-algebra isomorphism identifying `MvPowerSeries (Fin 2) K` (`X 0 = x`, `X 1 = y`)
with `(PowerSeries K)⟦X⟧`, i.e., formal power series in `y` with coefficients in `K⟦x⟧`. -/
def bivarToIterAlgEquiv : MvPowerSeries (Fin 2) K ≃ₐ[K] PowerSeries (PowerSeries K) :=
  (MvPowerSeries.renameEquiv K finTwoEquivSumUnit).trans (MvPowerSeries.sumAlgEquiv K Unit Unit)

theorem bivarToIterAlgEquiv_def :
    bivarToIterAlgEquiv K =
      (MvPowerSeries.renameEquiv K finTwoEquivSumUnit).trans
        (MvPowerSeries.sumAlgEquiv K Unit Unit) := by rfl

variable {K}

/-- Coefficient of `x^u y^v` in `P : MvPowerSeries (Fin 2) K`. -/
def bivarCoeff (u v : ℕ) : MvPowerSeries (Fin 2) K →ₗ[K] K := MvPowerSeries.coeff (bivarExp u v)

theorem bivarCoeff_def (u v : ℕ) (P : MvPowerSeries (Fin 2) K) :
    bivarCoeff u v P = MvPowerSeries.coeff (bivarExp u v) P := by rfl

/-- The `v`-th `y`-coefficient `P_v(x) ∈ K⟦X⟧` of `P(x, y) ∈ MvPowerSeries (Fin 2) K`. -/
def bivarYCoeff (v : ℕ) : MvPowerSeries (Fin 2) K →ₗ[K] PowerSeries K where
  toFun P := PowerSeries.coeff v (bivarToIterAlgEquiv K P)
  map_add' P Q := by simp [map_add]
  map_smul' c P := by ext u; simp [Algebra.smul_def, PowerSeries.algebraMap_apply]

theorem bivarYCoeff_def (v : ℕ) (P : MvPowerSeries (Fin 2) K) :
    bivarYCoeff v P = PowerSeries.coeff v (bivarToIterAlgEquiv K P) := by rfl

@[simp, grind =] theorem coeff_bivarYCoeff (u v : ℕ) (P : MvPowerSeries (Fin 2) K) :
    PowerSeries.coeff u (bivarYCoeff v P) = bivarCoeff u v P := by
  have hr : MvPowerSeries.renameEquiv K finTwoEquivSumUnit P =
      MvPowerSeries.rename finTwoEquivSumUnit.toEmbedding P := rfl
  rw [bivarYCoeff_def, bivarToIterAlgEquiv_def, AlgEquiv.trans_apply, hr,
    PowerSeries.coeff, PowerSeries.coeff, MvPowerSeries.coeff_coeff_sumAlgEquiv,
    ← embDomain_finTwoEquivSumUnit, MvPowerSeries.coeff_embDomain_rename, bivarCoeff_def]

@[simp, grind =] theorem coeff_coeff_bivarToIterAlgEquiv (u v : ℕ) (P : MvPowerSeries (Fin 2) K) :
    PowerSeries.coeff u (PowerSeries.coeff v (bivarToIterAlgEquiv K P)) = bivarCoeff u v P := by
  rw [← bivarYCoeff_def, coeff_bivarYCoeff]

@[simp] theorem bivarYCoeff_symm_bivarToIterAlgEquiv (v : ℕ) (Q : PowerSeries (PowerSeries K)) :
    bivarYCoeff v ((bivarToIterAlgEquiv K).symm Q) = PowerSeries.coeff v Q := by
  ext u; rw [coeff_bivarYCoeff, ← coeff_coeff_bivarToIterAlgEquiv, AlgEquiv.apply_symm_apply]

/-- Extensionality of bivariate power series via `(u, v)`-coefficients. -/
theorem bivar_ext {P Q : MvPowerSeries (Fin 2) K}
    (h : ∀ u v : ℕ, bivarCoeff u v P = bivarCoeff u v Q) : P = Q := by
  ext d; rw [← bivarExp_eta d]; exact h (d 0) (d 1)

/-- Extensionality of bivariate power series via `y`-coefficients `P_v(x)`. -/
theorem bivar_ext_yCoeff {P Q : MvPowerSeries (Fin 2) K}
    (h : ∀ v : ℕ, bivarYCoeff v P = bivarYCoeff v Q) : P = Q :=
  bivar_ext fun u v ↦ by simpa using congrArg (PowerSeries.coeff u) (h v)

/-- Assemble `∑_{v ≥ 0} g_v(x) y^v ∈ MvPowerSeries (Fin 2) K` from `g : ℕ → PowerSeries K`. -/
def bivarMkY (g : ℕ → PowerSeries K) : MvPowerSeries (Fin 2) K :=
  (bivarToIterAlgEquiv K).symm (PowerSeries.mk g)

theorem bivarMkY_def (g : ℕ → PowerSeries K) :
    bivarMkY g = (bivarToIterAlgEquiv K).symm (PowerSeries.mk g) := by rfl

@[simp, grind =] theorem bivarYCoeff_bivarMkY (g : ℕ → PowerSeries K) (v : ℕ) :
    bivarYCoeff v (bivarMkY g) = g v := by simp [bivarMkY_def]
@[simp, grind =] theorem bivarCoeff_bivarMkY (g : ℕ → PowerSeries K) (u v : ℕ) :
    bivarCoeff u v (bivarMkY g) = PowerSeries.coeff u (g v) := by
  rw [← coeff_bivarYCoeff, bivarYCoeff_bivarMkY]

@[simp] theorem bivarToIterAlgEquiv_X_zero :
    bivarToIterAlgEquiv K (MvPowerSeries.X 0) = PowerSeries.C PowerSeries.X := by
  have hr : MvPowerSeries.renameEquiv K finTwoEquivSumUnit (MvPowerSeries.X 0) =
      MvPowerSeries.rename finTwoEquivSumUnit (MvPowerSeries.X 0) := rfl
  rw [bivarToIterAlgEquiv_def, AlgEquiv.trans_apply, hr, MvPowerSeries.rename_X]
  change MvPowerSeries.sumAlgEquiv K Unit Unit (MvPowerSeries.X (Sum.inr ())) =
    PowerSeries.C PowerSeries.X
  rw [MvPowerSeries.sumAlgEquiv_X_inr]; rfl

@[simp] theorem bivarToIterAlgEquiv_X_one :
    bivarToIterAlgEquiv K (MvPowerSeries.X 1) = PowerSeries.X := by
  have hr : MvPowerSeries.renameEquiv K finTwoEquivSumUnit (MvPowerSeries.X 1) =
      MvPowerSeries.rename finTwoEquivSumUnit (MvPowerSeries.X 1) := rfl
  rw [bivarToIterAlgEquiv_def, AlgEquiv.trans_apply, hr, MvPowerSeries.rename_X]
  change MvPowerSeries.sumAlgEquiv K Unit Unit (MvPowerSeries.X (Sum.inl ())) = PowerSeries.X
  rw [MvPowerSeries.sumAlgEquiv_X_inl]; rfl

/-- Embed `h(x) ∈ K⟦X⟧` into `MvPowerSeries (Fin 2) K` along `X 0 = x`. -/
def bivarOfX : PowerSeries K →ₐ[K] MvPowerSeries (Fin 2) K := PowerSeries.toMvPowerSeries 0

/-- Embed `h(y) ∈ K⟦X⟧` into `MvPowerSeries (Fin 2) K` along `X 1 = y`. -/
def bivarOfY : PowerSeries K →ₐ[K] MvPowerSeries (Fin 2) K := PowerSeries.toMvPowerSeries 1

theorem bivarOfX_def (h : PowerSeries K) : bivarOfX h = h.toMvPowerSeries 0 := by rfl
theorem bivarOfY_def (h : PowerSeries K) : bivarOfY h = h.toMvPowerSeries 1 := by rfl

@[simp] theorem bivarOfX_X : bivarOfX (PowerSeries.X : PowerSeries K) = MvPowerSeries.X 0 := by
  simp [bivarOfX_def]
@[simp] theorem bivarOfY_X : bivarOfY (PowerSeries.X : PowerSeries K) = MvPowerSeries.X 1 := by
  simp [bivarOfY_def]
@[simp] theorem bivarOfX_C (c : K) : bivarOfX (PowerSeries.C c) = MvPowerSeries.C c := by
  simp [bivarOfX_def]
@[simp] theorem bivarOfY_C (c : K) : bivarOfY (PowerSeries.C c) = MvPowerSeries.C c := by
  simp [bivarOfY_def]

@[simp, grind =] theorem bivarCoeff_bivarOfX (h : PowerSeries K) (u v : ℕ) :
    bivarCoeff u v (bivarOfX h) = if v = 0 then PowerSeries.coeff u h else 0 := by
  rw [bivarCoeff_def, bivarOfX_def, PowerSeries.coeff_toMvPowerSeries]
  by_cases hv : v = 0
  · subst hv
    have heq : bivarExp u 0 = Finsupp.single 0 (bivarExp u 0 0) := by ext i; fin_cases i <;> simp
    rw [ite_eq_left heq, ite_eq_left rfl, bivarExp_zero_apply]
  · have hne : bivarExp u v ≠ Finsupp.single 0 (bivarExp u v 0) := fun H ↦ hv <| by
      simpa using DFunLike.congr_fun H 1
    rw [ite_eq_right hne, ite_eq_right hv]

@[simp, grind =] theorem bivarCoeff_bivarOfY (h : PowerSeries K) (u v : ℕ) :
    bivarCoeff u v (bivarOfY h) = if u = 0 then PowerSeries.coeff v h else 0 := by
  rw [bivarCoeff_def, bivarOfY_def, PowerSeries.coeff_toMvPowerSeries]
  by_cases hu : u = 0
  · subst hu
    have heq : bivarExp 0 v = Finsupp.single 1 (bivarExp 0 v 1) := by ext i; fin_cases i <;> simp
    rw [ite_eq_left heq, ite_eq_left rfl, bivarExp_one_apply]
  · have hne : bivarExp u v ≠ Finsupp.single 1 (bivarExp u v 1) := fun H ↦ hu <| by
      simpa using DFunLike.congr_fun H 0
    rw [ite_eq_right hne, ite_eq_right hu]

@[simp, grind =] theorem bivarYCoeff_bivarOfX (h : PowerSeries K) (v : ℕ) :
    bivarYCoeff v (bivarOfX h) = if v = 0 then h else 0 := by
  ext u; rw [coeff_bivarYCoeff, bivarCoeff_bivarOfX]; split_ifs <;> simp
@[simp, grind =] theorem bivarYCoeff_bivarOfY (h : PowerSeries K) (v : ℕ) :
    bivarYCoeff v (bivarOfY h) = PowerSeries.C (PowerSeries.coeff v h) := by
  ext u; rw [coeff_bivarYCoeff, bivarCoeff_bivarOfY, PowerSeries.coeff_C]
@[simp] theorem bivarToIterAlgEquiv_bivarOfX (h : PowerSeries K) :
    bivarToIterAlgEquiv K (bivarOfX h) = PowerSeries.C h := by
  ext v u; rw [coeff_coeff_bivarToIterAlgEquiv, PowerSeries.coeff_C, bivarCoeff_bivarOfX]
  split_ifs <;> simp
@[simp] theorem bivarToIterAlgEquiv_bivarOfY (h : PowerSeries K) :
    bivarToIterAlgEquiv K (bivarOfY h) = PowerSeries.map PowerSeries.C h := by
  ext v u
  rw [coeff_coeff_bivarToIterAlgEquiv, PowerSeries.coeff_map, PowerSeries.coeff_C,
    bivarCoeff_bivarOfY]
/-- Constant coefficient of a bivariate power series as its `(0, 0)`-coefficient. -/
theorem constantCoeff_bivar (P : MvPowerSeries (Fin 2) K) :
    MvPowerSeries.constantCoeff P = bivarCoeff 0 0 P := by
  rw [bivarCoeff_def, bivarExp_zero_zero, MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
@[simp] theorem constantCoeff_bivarOfX (h : PowerSeries K) :
    MvPowerSeries.constantCoeff (bivarOfX h) = PowerSeries.constantCoeff h := by
  rw [constantCoeff_bivar, bivarCoeff_bivarOfX, ite_eq_left rfl,
    PowerSeries.coeff_zero_eq_constantCoeff_apply]
@[simp] theorem constantCoeff_bivarOfY (h : PowerSeries K) :
    MvPowerSeries.constantCoeff (bivarOfY h) = PowerSeries.constantCoeff h := by
  rw [constantCoeff_bivar, bivarCoeff_bivarOfY, ite_eq_left rfl,
    PowerSeries.coeff_zero_eq_constantCoeff_apply]

/-- Cauchy product formula for `y`-coefficients of a product in `MvPowerSeries (Fin 2) K`. -/
theorem bivarYCoeff_mul (P Q : MvPowerSeries (Fin 2) K) (v : ℕ) :
    bivarYCoeff v (P * Q) =
      ∑ ab ∈ Finset.antidiagonal v, bivarYCoeff ab.1 P * bivarYCoeff ab.2 Q := by
  simp only [bivarYCoeff_def, map_mul, PowerSeries.coeff_mul]
@[simp] theorem bivarYCoeff_bivarOfX_mul (h : PowerSeries K) (P : MvPowerSeries (Fin 2) K) (v : ℕ) :
    bivarYCoeff v (bivarOfX h * P) = h * bivarYCoeff v P := by
  rw [bivarYCoeff_def, map_mul, bivarToIterAlgEquiv_bivarOfX, PowerSeries.coeff_C_mul,
    ← bivarYCoeff_def]
@[simp] theorem bivarYCoeff_mul_bivarOfX (P : MvPowerSeries (Fin 2) K) (h : PowerSeries K) (v : ℕ) :
    bivarYCoeff v (P * bivarOfX h) = bivarYCoeff v P * h := by
  rw [mul_comm, bivarYCoeff_bivarOfX_mul, mul_comm]
@[simp] theorem bivarYCoeff_X_one_mul (P : MvPowerSeries (Fin 2) K) (v : ℕ) :
    bivarYCoeff (v + 1) (MvPowerSeries.X 1 * P) = bivarYCoeff v P := by
  rw [bivarYCoeff_def, map_mul, bivarToIterAlgEquiv_X_one, PowerSeries.coeff_succ_X_mul,
    ← bivarYCoeff_def]
@[simp] theorem bivarYCoeff_zero_X_one_mul (P : MvPowerSeries (Fin 2) K) :
    bivarYCoeff 0 (MvPowerSeries.X 1 * P) = 0 := by
  rw [bivarYCoeff_def, map_mul, bivarToIterAlgEquiv_X_one, PowerSeries.coeff_zero_X_mul]

/-- Monomial coefficient of the partial derivative `∂P/∂x` (`MvPowerSeries.pderiv 0 P`). -/
theorem bivarCoeff_pderiv_zero (P : MvPowerSeries (Fin 2) K) (u v : ℕ) :
    bivarCoeff u v (MvPowerSeries.pderiv 0 P) = bivarCoeff (u + 1) v P * (u + 1) := by
  rw [bivarCoeff_def, MvPowerSeries.coeff_pderiv]
  have h : bivarExp u v + Finsupp.single 0 1 = bivarExp (u + 1) v := by
    ext i; fin_cases i <;> simp [bivarExp_def, add_assoc]
  rw [h, bivarExp_zero_apply, bivarCoeff_def]

/-- Monomial coefficient of the partial derivative `∂P/∂y` (`MvPowerSeries.pderiv 1 P`). -/
theorem bivarCoeff_pderiv_one (P : MvPowerSeries (Fin 2) K) (u v : ℕ) :
    bivarCoeff u v (MvPowerSeries.pderiv 1 P) = bivarCoeff u (v + 1) P * (v + 1) := by
  rw [bivarCoeff_def, MvPowerSeries.coeff_pderiv]
  have h : bivarExp u v + Finsupp.single 1 1 = bivarExp u (v + 1) := by
    ext i; fin_cases i <;> simp [bivarExp_def, add_assoc, add_left_comm]
  rw [h, bivarExp_one_apply, bivarCoeff_def]

@[simp] theorem bivarYCoeff_pderiv_zero (P : MvPowerSeries (Fin 2) K) (v : ℕ) :
    bivarYCoeff v (MvPowerSeries.pderiv 0 P) = PowerSeries.derivative (bivarYCoeff v P) := by
  ext u
  rw [coeff_bivarYCoeff, bivarCoeff_pderiv_zero, PowerSeries.coeff_derivative, coeff_bivarYCoeff]
@[simp] theorem bivarYCoeff_pderiv_one (P : MvPowerSeries (Fin 2) K) (v : ℕ) :
    bivarYCoeff v (MvPowerSeries.pderiv 1 P) = (v + 1 : K) • bivarYCoeff (v + 1) P := by
  ext u
  rw [coeff_bivarYCoeff, bivarCoeff_pderiv_one, PowerSeries.coeff_smul, coeff_bivarYCoeff,
    smul_eq_mul, mul_comm]
@[simp] theorem pderiv_zero_bivarOfX (h : PowerSeries K) :
    MvPowerSeries.pderiv 0 (bivarOfX h) = bivarOfX (PowerSeries.derivative h) :=
  bivar_ext_yCoeff fun v ↦ by
    rw [bivarYCoeff_pderiv_zero, bivarYCoeff_bivarOfX, bivarYCoeff_bivarOfX]; split_ifs <;> simp
@[simp] theorem pderiv_one_bivarOfX (h : PowerSeries K) :
    MvPowerSeries.pderiv 1 (bivarOfX h) = 0 :=
  bivar_ext_yCoeff fun v ↦ by
    rw [bivarYCoeff_pderiv_one, bivarYCoeff_bivarOfX, ite_eq_right (Nat.succ_ne_zero v),
      smul_zero, map_zero]
@[simp] theorem pderiv_zero_bivarOfY (h : PowerSeries K) :
    MvPowerSeries.pderiv 0 (bivarOfY h) = 0 :=
  bivar_ext_yCoeff fun v ↦ by
    rw [bivarYCoeff_pderiv_zero, bivarYCoeff_bivarOfY, PowerSeries.derivative_C, map_zero]
@[simp] theorem pderiv_one_bivarOfY (h : PowerSeries K) :
    MvPowerSeries.pderiv 1 (bivarOfY h) = bivarOfY (PowerSeries.derivative h) :=
  bivar_ext fun u v ↦ by
    rw [bivarCoeff_pderiv_one, bivarCoeff_bivarOfY, bivarCoeff_bivarOfY,
      PowerSeries.coeff_derivative]
    split_ifs <;> simp

/-- Swap the two variables `x` and `y` in `MvPowerSeries (Fin 2) K`. -/
def bivarSwap : MvPowerSeries (Fin 2) K ≃ₐ[K] MvPowerSeries (Fin 2) K :=
  MvPowerSeries.renameEquiv K (Equiv.swap 0 1)

theorem bivarSwap_def :
    bivarSwap (K := K) = MvPowerSeries.renameEquiv K (Equiv.swap 0 1) := by rfl

@[simp] theorem bivarSwap_symm : (bivarSwap (K := K)).symm = bivarSwap := by
  ext P d; simp [bivarSwap_def, MvPowerSeries.renameEquiv]
@[simp] theorem bivarSwap_bivarSwap (P : MvPowerSeries (Fin 2) K) : bivarSwap (bivarSwap P) = P :=
  by simpa using AlgEquiv.apply_symm_apply (bivarSwap (K := K)) P
@[simp] theorem bivarSwap_X_zero :
    bivarSwap (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) K) = MvPowerSeries.X 1 := by
  simp [bivarSwap_def]
@[simp] theorem bivarSwap_X_one :
    bivarSwap (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) K) = MvPowerSeries.X 0 := by
  simp [bivarSwap_def]
@[simp] theorem bivarSwap_bivarOfX (h : PowerSeries K) : bivarSwap (bivarOfX h) = bivarOfY h := by
  simp [bivarSwap_def, bivarOfX_def, bivarOfY_def, MvPowerSeries.renameEquiv_apply]
@[simp] theorem bivarSwap_bivarOfY (h : PowerSeries K) : bivarSwap (bivarOfY h) = bivarOfX h := by
  simp [bivarSwap_def, bivarOfX_def, bivarOfY_def, MvPowerSeries.renameEquiv_apply]

@[simp, grind =] theorem bivarCoeff_bivarSwap (P : MvPowerSeries (Fin 2) K) (u v : ℕ) :
    bivarCoeff u v (bivarSwap P) = bivarCoeff v u P := by
  have hr : bivarSwap P = MvPowerSeries.rename (Equiv.swap (0 : Fin 2) 1).toEmbedding P := by
    rw [bivarSwap_def]; rfl
  rw [bivarCoeff_def, hr, ← embDomain_swap_bivarExp, MvPowerSeries.coeff_embDomain_rename,
    bivarCoeff_def]

/-- Intertwining of `∂/∂x` and `∂/∂y` under `bivarSwap`. -/
theorem pderiv_zero_bivarSwap (P : MvPowerSeries (Fin 2) K) :
    MvPowerSeries.pderiv 0 (bivarSwap P) = bivarSwap (MvPowerSeries.pderiv 1 P) :=
  bivar_ext fun u v ↦ by
    rw [bivarCoeff_pderiv_zero, bivarCoeff_bivarSwap, bivarCoeff_bivarSwap, bivarCoeff_pderiv_one]

/-- Intertwining of `∂/∂y` and `∂/∂x` under `bivarSwap`. -/
theorem pderiv_one_bivarSwap (P : MvPowerSeries (Fin 2) K) :
    MvPowerSeries.pderiv 1 (bivarSwap P) = bivarSwap (MvPowerSeries.pderiv 0 P) :=
  bivar_ext fun u v ↦ by
    rw [bivarCoeff_pderiv_one, bivarCoeff_bivarSwap, bivarCoeff_bivarSwap, bivarCoeff_pderiv_zero]

/-! ### 3. Coefficientwise Linear Operator Extensions `bivarMapX` and `bivarMapY` -/

/-- Extend a `K`-linear operator `L` on `K⟦x⟧` coefficientwise in `y` to `MvPowerSeries (Fin 2) K`
via `P(x, y) = ∑_v P_v(x) y^v ↦ ∑_v (L P_v)(x) y^v`. -/
def bivarMapX (L : PowerSeries K →ₗ[K] PowerSeries K) :
    MvPowerSeries (Fin 2) K →ₗ[K] MvPowerSeries (Fin 2) K where
  toFun P := bivarMkY fun v ↦ L (bivarYCoeff v P)
  map_add' P Q := bivar_ext_yCoeff fun v ↦ by simp
  map_smul' c P := bivar_ext_yCoeff fun v ↦ by simp

theorem bivarMapX_def (L : PowerSeries K →ₗ[K] PowerSeries K) (P : MvPowerSeries (Fin 2) K) :
    bivarMapX L P = bivarMkY fun v ↦ L (bivarYCoeff v P) := by rfl

@[simp, grind =] theorem bivarYCoeff_bivarMapX (L : PowerSeries K →ₗ[K] PowerSeries K)
    (P : MvPowerSeries (Fin 2) K) (v : ℕ) :
    bivarYCoeff v (bivarMapX L P) = L (bivarYCoeff v P) := by simp [bivarMapX_def]
@[simp, grind =] theorem bivarCoeff_bivarMapX (L : PowerSeries K →ₗ[K] PowerSeries K)
    (P : MvPowerSeries (Fin 2) K) (u v : ℕ) :
    bivarCoeff u v (bivarMapX L P) = PowerSeries.coeff u (L (bivarYCoeff v P)) := by
  rw [← coeff_bivarYCoeff, bivarYCoeff_bivarMapX]
@[simp] theorem bivarMapX_bivarOfX (L : PowerSeries K →ₗ[K] PowerSeries K) (h : PowerSeries K) :
    bivarMapX L (bivarOfX h) = bivarOfX (L h) :=
  bivar_ext_yCoeff fun v ↦ by
    rw [bivarYCoeff_bivarMapX, bivarYCoeff_bivarOfX, bivarYCoeff_bivarOfX]; split_ifs <;> simp
@[simp] theorem bivarMapX_bivarOfY (L : PowerSeries K →ₗ[K] PowerSeries K) (h : PowerSeries K) :
    bivarMapX L (bivarOfY h) = bivarOfX (L 1) * bivarOfY h :=
  bivar_ext_yCoeff fun v ↦ by
    have hc : PowerSeries.C (PowerSeries.coeff v h) =
        (PowerSeries.coeff v h) • (1 : PowerSeries K) := by
      rw [PowerSeries.smul_eq_C_mul, mul_one]
    rw [bivarYCoeff_bivarMapX, bivarYCoeff_bivarOfY, hc, map_smul, bivarYCoeff_bivarOfX_mul,
      bivarYCoeff_bivarOfY, mul_comm, ← PowerSeries.smul_eq_C_mul]
@[simp] theorem bivarMapX_id :
    bivarMapX (LinearMap.id : PowerSeries K →ₗ[K] PowerSeries K) = LinearMap.id :=
  LinearMap.ext fun P ↦ bivar_ext_yCoeff fun v ↦ by simp
@[simp] theorem bivarMapX_comp (L₁ L₂ : PowerSeries K →ₗ[K] PowerSeries K) :
    bivarMapX (L₁.comp L₂) = (bivarMapX L₁).comp (bivarMapX L₂) :=
  LinearMap.ext fun P ↦ bivar_ext_yCoeff fun v ↦ by simp
@[simp] theorem bivarMapX_mul_bivarOfY (L : PowerSeries K →ₗ[K] PowerSeries K)
    (P : MvPowerSeries (Fin 2) K) (h : PowerSeries K) :
    bivarMapX L (P * bivarOfY h) = bivarMapX L P * bivarOfY h :=
  bivar_ext_yCoeff fun v ↦ by
    rw [bivarYCoeff_bivarMapX, bivarYCoeff_mul, bivarYCoeff_mul]
    have hterm (ab : ℕ × ℕ) :
        bivarYCoeff ab.1 P * bivarYCoeff ab.2 (bivarOfY h) =
          (PowerSeries.coeff ab.2 h) • bivarYCoeff ab.1 P := by
      rw [bivarYCoeff_bivarOfY, mul_comm, PowerSeries.smul_eq_C_mul]
    simp_rw [hterm, map_sum, map_smul, bivarYCoeff_bivarMapX, bivarYCoeff_bivarOfY,
      PowerSeries.smul_eq_C_mul, mul_comm]
@[simp] theorem bivarOfY_mul_bivarMapX (L : PowerSeries K →ₗ[K] PowerSeries K)
    (h : PowerSeries K) (P : MvPowerSeries (Fin 2) K) :
    bivarMapX L (bivarOfY h * P) = bivarOfY h * bivarMapX L P := by
  rw [mul_comm (bivarOfY h) P, bivarMapX_mul_bivarOfY, mul_comm]
@[simp] theorem bivarMapX_mulLeft (a : PowerSeries K) (P : MvPowerSeries (Fin 2) K) :
    bivarMapX (LinearMap.mulLeft K a) P = bivarOfX a * P :=
  bivar_ext_yCoeff fun v ↦ by rw [bivarYCoeff_bivarMapX, bivarYCoeff_bivarOfX_mul]; rfl
@[simp] theorem bivarMapX_derivative (P : MvPowerSeries (Fin 2) K) :
    bivarMapX PowerSeries.derivative.toLinearMap P = MvPowerSeries.pderiv 0 P :=
  bivar_ext_yCoeff fun v ↦ by simp

/-- Extend a `K`-linear operator `L` on `K⟦y⟧` along the second variable `y` of
`MvPowerSeries (Fin 2) K` by conjugating `bivarMapX L` with `bivarSwap`. -/
def bivarMapY (L : PowerSeries K →ₗ[K] PowerSeries K) :
    MvPowerSeries (Fin 2) K →ₗ[K] MvPowerSeries (Fin 2) K :=
  (bivarSwap.toLinearMap.comp (bivarMapX L)).comp bivarSwap.toLinearMap

theorem bivarMapY_def (L : PowerSeries K →ₗ[K] PowerSeries K) (P : MvPowerSeries (Fin 2) K) :
    bivarMapY L P = bivarSwap (bivarMapX L (bivarSwap P)) := by rfl

@[simp] theorem bivarMapY_bivarSwap (L : PowerSeries K →ₗ[K] PowerSeries K)
    (P : MvPowerSeries (Fin 2) K) :
    bivarMapY L (bivarSwap P) = bivarSwap (bivarMapX L P) := by simp [bivarMapY_def]
@[simp] theorem bivarSwap_bivarMapY (L : PowerSeries K →ₗ[K] PowerSeries K)
    (P : MvPowerSeries (Fin 2) K) :
    bivarSwap (bivarMapY L P) = bivarMapX L (bivarSwap P) := by simp [bivarMapY_def]
@[simp] theorem bivarMapY_bivarOfY (L : PowerSeries K →ₗ[K] PowerSeries K) (h : PowerSeries K) :
    bivarMapY L (bivarOfY h) = bivarOfY (L h) := by simp [bivarMapY_def]
@[simp] theorem bivarMapY_bivarOfX (L : PowerSeries K →ₗ[K] PowerSeries K) (h : PowerSeries K) :
    bivarMapY L (bivarOfX h) = bivarOfY (L 1) * bivarOfX h := by simp [bivarMapY_def]
@[simp] theorem bivarMapY_id :
    bivarMapY (LinearMap.id : PowerSeries K →ₗ[K] PowerSeries K) = LinearMap.id :=
  LinearMap.ext fun P ↦ by simp [bivarMapY_def]
@[simp] theorem bivarMapY_comp (L₁ L₂ : PowerSeries K →ₗ[K] PowerSeries K) :
    bivarMapY (L₁.comp L₂) = (bivarMapY L₁).comp (bivarMapY L₂) :=
  LinearMap.ext fun P ↦ by simp [bivarMapY_def]
@[simp] theorem bivarMapY_mul_bivarOfX (L : PowerSeries K →ₗ[K] PowerSeries K)
    (P : MvPowerSeries (Fin 2) K) (h : PowerSeries K) :
    bivarMapY L (P * bivarOfX h) = bivarMapY L P * bivarOfX h := by simp [bivarMapY_def]
@[simp] theorem bivarOfX_mul_bivarMapY (L : PowerSeries K →ₗ[K] PowerSeries K)
    (h : PowerSeries K) (P : MvPowerSeries (Fin 2) K) :
    bivarMapY L (bivarOfX h * P) = bivarOfX h * bivarMapY L P := by simp [bivarMapY_def]
@[simp] theorem bivarMapY_mulLeft (a : PowerSeries K) (P : MvPowerSeries (Fin 2) K) :
    bivarMapY (LinearMap.mulLeft K a) P = bivarOfY a * P := by simp [bivarMapY_def]
@[simp] theorem bivarMapY_derivative (P : MvPowerSeries (Fin 2) K) :
    bivarMapY PowerSeries.derivative.toLinearMap P = MvPowerSeries.pderiv 1 P := by
  rw [bivarMapY_def, bivarMapX_derivative, pderiv_zero_bivarSwap, bivarSwap_bivarSwap]

/-- A `K`-linear operator `L` on `K⟦X⟧` has locally finite coefficients (`(X)`-adic continuity) if
each output coefficient `(L h)_u` vanishes whenever `h` vanishes below some degree `N`. -/
def IsCoeffLocallyFinite (L : PowerSeries K →ₗ[K] PowerSeries K) : Prop :=
  ∀ u : ℕ, ∃ N : ℕ, ∀ h : PowerSeries K,
    (∀ m < N, PowerSeries.coeff m h = 0) → PowerSeries.coeff u (L h) = 0

@[simp, grind =] theorem isCoeffLocallyFinite_iff {L : PowerSeries K →ₗ[K] PowerSeries K} :
    IsCoeffLocallyFinite L ↔
      ∀ u : ℕ, ∃ N : ℕ, ∀ h : PowerSeries K,
        (∀ m < N, PowerSeries.coeff m h = 0) → PowerSeries.coeff u (L h) = 0 := by rfl

/-- Identity operator on `K⟦X⟧` has locally finite coefficients. -/
theorem IsCoeffLocallyFinite.id :
    IsCoeffLocallyFinite (LinearMap.id : PowerSeries K →ₗ[K] PowerSeries K) :=
  fun u ↦ ⟨u + 1, fun _ hh ↦ hh u (Nat.lt_succ_self u)⟩
/-- Zero operator on `K⟦X⟧` has locally finite coefficients. -/
theorem IsCoeffLocallyFinite.zero :
    IsCoeffLocallyFinite (0 : PowerSeries K →ₗ[K] PowerSeries K) :=
  fun _ ↦ ⟨0, fun _ _ ↦ by simp⟩
/-- Sum of two coefficientwise locally finite operators on `K⟦X⟧`. -/
theorem IsCoeffLocallyFinite.add {L₁ L₂ : PowerSeries K →ₗ[K] PowerSeries K}
    (h₁ : IsCoeffLocallyFinite L₁) (h₂ : IsCoeffLocallyFinite L₂) :
    IsCoeffLocallyFinite (L₁ + L₂) := fun u ↦ by
  obtain ⟨N₁, hN₁⟩ := h₁ u; obtain ⟨N₂, hN₂⟩ := h₂ u
  exact ⟨max N₁ N₂, fun h hh ↦ by
    simp [hN₁ h (fun m hm ↦ hh m (lt_of_lt_of_le hm (le_max_left _ _))),
      hN₂ h (fun m hm ↦ hh m (lt_of_lt_of_le hm (le_max_right _ _)))]⟩
/-- Scalar multiple of a coefficientwise locally finite operator on `K⟦X⟧`. -/
theorem IsCoeffLocallyFinite.smul {L : PowerSeries K →ₗ[K] PowerSeries K}
    (c : K) (hL : IsCoeffLocallyFinite L) : IsCoeffLocallyFinite (c • L) := fun u ↦ by
  obtain ⟨N, hN⟩ := hL u; exact ⟨N, fun h hh ↦ by simp [hN h hh]⟩
/-- Finite sum of coefficientwise locally finite operators on `K⟦X⟧`. -/
theorem IsCoeffLocallyFinite.sum {ι : Type*} (s : Finset ι)
    (L : ι → PowerSeries K →ₗ[K] PowerSeries K) (hL : ∀ i ∈ s, IsCoeffLocallyFinite (L i)) :
    IsCoeffLocallyFinite (∑ i ∈ s, L i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact IsCoeffLocallyFinite.zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hL a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hL i (Finset.mem_insert_of_mem hi))
/-- Composition of two coefficientwise locally finite operators on `K⟦X⟧`. -/
theorem IsCoeffLocallyFinite.comp {L₁ L₂ : PowerSeries K →ₗ[K] PowerSeries K}
    (h₁ : IsCoeffLocallyFinite L₁) (h₂ : IsCoeffLocallyFinite L₂) :
    IsCoeffLocallyFinite (L₁.comp L₂) := fun u ↦ by
  obtain ⟨N₁, hN₁⟩ := h₁ u; choose M hM using h₂
  refine ⟨(Finset.range N₁).sup M, fun h hh ↦ hN₁ (L₂ h) fun m hm ↦ hM m h fun k hk ↦ hh k ?_⟩
  exact lt_of_lt_of_le hk (Finset.le_sup (f := M) (Finset.mem_range.mpr hm))
/-- Left multiplication by `a ∈ K⟦X⟧` has locally finite coefficients. -/
theorem IsCoeffLocallyFinite.mulLeft (a : PowerSeries K) :
    IsCoeffLocallyFinite (LinearMap.mulLeft K a) := fun u ↦
  ⟨u + 1, fun h hh ↦ by
    simp only [LinearMap.mulLeft_apply, PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun ab hab ↦ ?_
    rw [Finset.mem_antidiagonal] at hab; rw [hh ab.2 (by omega), mul_zero]⟩
/-- Formal differentiation on `K⟦X⟧` has locally finite coefficients. -/
theorem IsCoeffLocallyFinite.derivative :
    IsCoeffLocallyFinite (PowerSeries.derivative.toLinearMap : PowerSeries K →ₗ[K] PowerSeries K) :=
  fun u ↦ ⟨u + 2, fun h hh ↦ by
    change PowerSeries.coeff u (PowerSeries.derivative h) = 0
    rw [PowerSeries.coeff_derivative, hh (u + 1) (by omega), zero_mul]⟩

end SemiringBridge

section RingBridge

variable {K : Type*} [CommRing K]

private lemma coeff_apply_eq_sum_range_of_vanish {L : PowerSeries K →ₗ[K] PowerSeries K} {u N : ℕ}
    (hN : ∀ h : PowerSeries K, (∀ m < N, PowerSeries.coeff m h = 0) → PowerSeries.coeff u (L h) = 0)
    (h : PowerSeries K) :
    PowerSeries.coeff u (L h) =
      ∑ m ∈ Finset.range N,
        PowerSeries.coeff m h * PowerSeries.coeff u (L (PowerSeries.X ^ m)) := by
  let trunc : PowerSeries K := ∑ m ∈ Finset.range N, (PowerSeries.coeff m h) • PowerSeries.X ^ m
  have hvanish : ∀ m < N, PowerSeries.coeff m (h - trunc) = 0 := fun m hm ↦ by
    simp only [trunc, map_sub, map_sum, PowerSeries.coeff_smul, PowerSeries.coeff_X_pow,
      smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single m (fun k _ hkm ↦ ite_eq_right (Ne.symm hkm))
      (fun hm' ↦ absurd (Finset.mem_range.mpr hm) hm'), ite_eq_left rfl, sub_self]
  have heq : PowerSeries.coeff u (L h) = PowerSeries.coeff u (L trunc) := by
    simpa [map_sub, sub_eq_zero] using hN (h - trunc) hvanish
  rw [heq]; simp [trunc, map_sum, map_smul, smul_eq_mul]

/-- Commutativity `bivarMapX L₁ (bivarMapY L₂ P) = bivarMapY L₂ (bivarMapX L₁ P)` when `L₁` has
locally finite coefficients (`IsCoeffLocallyFinite L₁`). -/
theorem bivarMapX_comm_bivarMapY {L₁ L₂ : PowerSeries K →ₗ[K] PowerSeries K}
    (hL₁ : IsCoeffLocallyFinite L₁) (P : MvPowerSeries (Fin 2) K) :
    bivarMapX L₁ (bivarMapY L₂ P) = bivarMapY L₂ (bivarMapX L₁ P) :=
  bivar_ext fun u v ↦ by
    obtain ⟨N, hN⟩ := hL₁ u
    have hinner : bivarYCoeff u (bivarSwap (bivarMapX L₁ P)) =
        ∑ m ∈ Finset.range N,
          (PowerSeries.coeff u (L₁ (PowerSeries.X ^ m))) • bivarYCoeff m (bivarSwap P) := by
      ext w
      rw [map_sum, coeff_bivarYCoeff, bivarCoeff_bivarSwap, bivarCoeff_bivarMapX,
        coeff_apply_eq_sum_range_of_vanish hN]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [PowerSeries.coeff_smul, coeff_bivarYCoeff, coeff_bivarYCoeff, bivarCoeff_bivarSwap,
        smul_eq_mul, mul_comm]
    rw [bivarCoeff_bivarMapX, coeff_apply_eq_sum_range_of_vanish hN,
      bivarMapY_def L₂ (bivarMapX L₁ P), bivarCoeff_bivarSwap, bivarCoeff_bivarMapX, hinner,
      map_sum, map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [coeff_bivarYCoeff, bivarMapY_def, bivarCoeff_bivarSwap, bivarCoeff_bivarMapX, map_smul,
      PowerSeries.coeff_smul, smul_eq_mul, mul_comm]

/-! ### 4. Specialization at `x = 0` and `y`-Slot Formal Power Series Substitution -/

/-- Specialize `x = 0` in `P(x, y) ∈ MvPowerSeries (Fin 2) K`, returning `P(0, y) ∈ K⟦X⟧`. -/
def bivarEvalZeroLeft : MvPowerSeries (Fin 2) K →ₐ[K] PowerSeries K :=
  MvPowerSeries.substAlgHom
    (MvPowerSeries.hasSubst_finTwo PowerSeries.HasSubst.zero' (PowerSeries.HasSubst.X' (R := K)))

theorem bivarEvalZeroLeft_def (P : MvPowerSeries (Fin 2) K) :
    bivarEvalZeroLeft P = MvPowerSeries.subst ![0, (PowerSeries.X : PowerSeries K)] P := by
  rw [bivarEvalZeroLeft, MvPowerSeries.coe_substAlgHom]
@[simp, grind =] theorem coeff_bivarEvalZeroLeft (P : MvPowerSeries (Fin 2) K) (v : ℕ) :
    PowerSeries.coeff v (bivarEvalZeroLeft P) = bivarCoeff 0 v P := by
  rw [bivarEvalZeroLeft_def, MvPowerSeries.coeff_subst_zero_X, bivarCoeff_def, bivarExp_def,
    Finsupp.single_zero, zero_add]
@[simp] theorem bivarEvalZeroLeft_bivarOfX (h : PowerSeries K) :
    bivarEvalZeroLeft (bivarOfX h) = PowerSeries.C (PowerSeries.constantCoeff h) := by
  ext v; rw [coeff_bivarEvalZeroLeft, bivarCoeff_bivarOfX, PowerSeries.coeff_C,
    PowerSeries.coeff_zero_eq_constantCoeff_apply]
@[simp] theorem bivarEvalZeroLeft_bivarOfY (h : PowerSeries K) :
    bivarEvalZeroLeft (bivarOfY h) = h := by
  ext v; rw [coeff_bivarEvalZeroLeft, bivarCoeff_bivarOfY, ite_eq_left rfl]

/-- Differentiation of `P(0, y)` agrees with specializing `∂P/∂y` at `x = 0`. -/
theorem derivative_bivarEvalZeroLeft (P : MvPowerSeries (Fin 2) K) :
    PowerSeries.derivative (bivarEvalZeroLeft P) =
      bivarEvalZeroLeft (MvPowerSeries.pderiv 1 P) := by
  ext v; rw [PowerSeries.coeff_derivative, coeff_bivarEvalZeroLeft, coeff_bivarEvalZeroLeft,
    bivarCoeff_pderiv_one]

/-- Coefficient extraction in `y` after substituting `s(y)` (with `s(0) = 0`) into the `y`-slot of
`R(x, y)`: `(R(x, s(y)))_v = ∑ᶠ k, (s^k)_v • R_k(x)`. -/
theorem bivarYCoeff_subst_y {s : PowerSeries K} (hs : PowerSeries.constantCoeff s = 0)
    (R : MvPowerSeries (Fin 2) K) (v : ℕ) :
    bivarYCoeff v (MvPowerSeries.subst ![MvPowerSeries.X 0, bivarOfY s] R) =
      ∑ᶠ k : ℕ, (PowerSeries.coeff v (s ^ k)) • bivarYCoeff k R := by
  have hpair : MvPowerSeries.HasSubst ![MvPowerSeries.X 0, bivarOfY s] :=
    MvPowerSeries.hasSubst_finTwo (PowerSeries.HasSubst.X 0)
      (PowerSeries.HasSubst.of_constantCoeff_zero ((constantCoeff_bivarOfY s).trans hs))
  have hsub_s := PowerSeries.HasSubst.of_constantCoeff_zero' hs
  obtain ⟨N, hN⟩ := (hsub_s.eventually_coeff_pow_eq_zero v).exists_forall_of_atTop
  ext u; rw [coeff_bivarYCoeff, bivarCoeff_def, MvPowerSeries.coeff_subst hpair]
  have hprod (d : Fin 2 →₀ ℕ) :
      bivarCoeff u v ((d.prod fun i e ↦ (![MvPowerSeries.X 0, bivarOfY s] i) ^ e)) =
        if d 0 = u then PowerSeries.coeff v (s ^ d 1) else 0 := by
    have hfp : (d.prod fun i e ↦ (![MvPowerSeries.X 0, bivarOfY s] i) ^ e) =
        MvPowerSeries.X 0 ^ d 0 * bivarOfY (s ^ d 1) := by
      rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two]; simp [map_pow]
    rw [hfp, ← bivarOfX_X, ← map_pow, ← coeff_bivarYCoeff, bivarYCoeff_bivarOfX_mul,
      bivarYCoeff_bivarOfY, mul_comm, ← PowerSeries.smul_eq_C_mul, PowerSeries.coeff_smul,
      PowerSeries.coeff_X_pow, smul_eq_mul]
    by_cases hdu : d 0 = u
    · subst hdu; simp
    · have hne : u ≠ d 0 := Ne.symm hdu; simp [hdu, hne]
  let emb : ℕ ↪ (Fin 2 →₀ ℕ) := ⟨fun k ↦ bivarExp u k, fun a b hab ↦ by
    simpa only [bivarExp_one_apply] using DFunLike.congr_fun hab 1⟩
  have hsupp_lhs : (Function.support fun d : Fin 2 →₀ ℕ ↦ MvPowerSeries.coeff d R •
        MvPowerSeries.coeff (bivarExp u v)
          (d.prod fun i e ↦ (![MvPowerSeries.X 0, bivarOfY s] i) ^ e)) ⊆
      ((Finset.range N).map emb : Finset (Fin 2 →₀ ℕ)) := by
    intro d hd; rw [Function.mem_support] at hd
    change MvPowerSeries.coeff d R • bivarCoeff u v _ ≠ 0 at hd; rw [hprod d] at hd
    split_ifs at hd with hdu
    · rw [Finset.mem_coe, Finset.mem_map]; refine ⟨d 1, ?_, by simp [emb, ← hdu, bivarExp_eta]⟩
      rw [Finset.mem_range]; by_contra! hge; exact hd (by rw [hN (d 1) hge v le_rfl, smul_zero])
    · exact absurd (smul_zero _) hd
  have hsupp_rhs : (Function.support fun k : ℕ ↦
      PowerSeries.coeff v (s ^ k) • bivarYCoeff k R) ⊆ ↑(Finset.range N) := by
    intro k hk; rw [Function.mem_support] at hk; rw [Finset.mem_coe, Finset.mem_range]
    by_contra! hge; exact hk (by rw [hN k hge v le_rfl, zero_smul])
  rw [finsum_eq_sum_of_support_subset _ hsupp_lhs,
    finsum_eq_sum_of_support_subset _ hsupp_rhs, map_sum, Finset.sum_map]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hemb : emb k = bivarExp u k := rfl; rw [hemb]
  change MvPowerSeries.coeff (bivarExp u k) R • bivarCoeff u v _ =
    PowerSeries.coeff u (PowerSeries.coeff v (s ^ k) • bivarYCoeff k R)
  rw [hprod (bivarExp u k), bivarExp_zero_apply, bivarExp_one_apply, ite_eq_left rfl,
    PowerSeries.coeff_smul, coeff_bivarYCoeff, bivarCoeff_def, smul_eq_mul, smul_eq_mul, mul_comm]

/-- Substitute `s(y)` (with `s(0) = 0`) into the `y`-slot of `P(x, y) ∈ MvPowerSeries (Fin 2) K`
as a `K`-algebra endomorphism `P(x, y) ↦ P(x, s(y))`. -/
def bivarSubstY {s : PowerSeries K} (hs : PowerSeries.constantCoeff s = 0) :
    MvPowerSeries (Fin 2) K →ₐ[K] MvPowerSeries (Fin 2) K :=
  MvPowerSeries.substAlgHom
    (MvPowerSeries.hasSubst_finTwo (PowerSeries.HasSubst.X 0)
      (PowerSeries.HasSubst.of_constantCoeff_zero ((constantCoeff_bivarOfY s).trans hs)))

theorem bivarSubstY_def {s : PowerSeries K} (hs : PowerSeries.constantCoeff s = 0)
    (P : MvPowerSeries (Fin 2) K) :
    bivarSubstY hs P = MvPowerSeries.subst ![MvPowerSeries.X 0, bivarOfY s] P := by
  rw [bivarSubstY, MvPowerSeries.coe_substAlgHom]

/-- Coefficient extraction in `y` after applying `bivarSubstY hs`. -/
theorem bivarYCoeff_bivarSubstY {s : PowerSeries K} (hs : PowerSeries.constantCoeff s = 0)
    (R : MvPowerSeries (Fin 2) K) (v : ℕ) :
    bivarYCoeff v (bivarSubstY hs R) =
      ∑ᶠ k : ℕ, (PowerSeries.coeff v (s ^ k)) • bivarYCoeff k R := by
  rw [bivarSubstY_def, bivarYCoeff_subst_y hs]

@[simp] theorem bivarSubstY_X_zero {s : PowerSeries K} (hs : PowerSeries.constantCoeff s = 0) :
    bivarSubstY hs (MvPowerSeries.X 0) = MvPowerSeries.X 0 := by
  rw [bivarSubstY_def, MvPowerSeries.subst_X]; · simp
  · exact MvPowerSeries.hasSubst_finTwo (PowerSeries.HasSubst.X 0)
      (PowerSeries.HasSubst.of_constantCoeff_zero ((constantCoeff_bivarOfY s).trans hs))
@[simp] theorem bivarSubstY_X_one {s : PowerSeries K} (hs : PowerSeries.constantCoeff s = 0) :
    bivarSubstY hs (MvPowerSeries.X 1) = bivarOfY s := by
  rw [bivarSubstY_def, MvPowerSeries.subst_X]; · simp
  · exact MvPowerSeries.hasSubst_finTwo (PowerSeries.HasSubst.X 0)
      (PowerSeries.HasSubst.of_constantCoeff_zero ((constantCoeff_bivarOfY s).trans hs))
@[simp] theorem bivarSubstY_bivarOfX {s : PowerSeries K} (hs : PowerSeries.constantCoeff s = 0)
    (h : PowerSeries K) : bivarSubstY hs (bivarOfX h) = bivarOfX h := by
  refine bivar_ext_yCoeff fun v ↦ ?_
  rw [bivarYCoeff_bivarSubstY hs, bivarYCoeff_bivarOfX]
  have hsupp : (Function.support fun k : ℕ ↦
      (PowerSeries.coeff v (s ^ k)) • bivarYCoeff k (bivarOfX h)) ⊆ ({0} : Finset ℕ) := by
    intro k hk; rw [Function.mem_support] at hk; rw [Finset.mem_coe, Finset.mem_singleton]
    by_contra hk0; exact hk (by rw [bivarYCoeff_bivarOfX, ite_eq_right hk0, smul_zero])
  rw [finsum_eq_sum_of_support_subset _ hsupp, Finset.sum_singleton, bivarYCoeff_bivarOfX,
    ite_eq_left rfl, pow_zero, PowerSeries.coeff_one]; split_ifs <;> simp
@[simp] theorem bivarSubstY_bivarOfY {s : PowerSeries K} (hs : PowerSeries.constantCoeff s = 0)
    (h : PowerSeries K) : bivarSubstY hs (bivarOfY h) = bivarOfY (PowerSeries.subst s h) := by
  have hs0 : MvPowerSeries.constantCoeff (bivarOfY s) = 0 := (constantCoeff_bivarOfY s).trans hs
  have hpair : MvPowerSeries.HasSubst ![MvPowerSeries.X 0, bivarOfY s] :=
    MvPowerSeries.hasSubst_finTwo (PowerSeries.HasSubst.X 0)
      (PowerSeries.HasSubst.of_constantCoeff_zero hs0)
  rw [bivarSubstY_def, bivarOfY_def h, PowerSeries.subst_toMvPowerSeries hpair]
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; refine bivar_ext fun u v ↦ ?_
  rw [bivarCoeff_def, PowerSeries.coeff_subst (PowerSeries.HasSubst.of_constantCoeff_zero hs0),
    bivarCoeff_bivarOfY, PowerSeries.coeff_subst' (PowerSeries.HasSubst.of_constantCoeff_zero' hs)]
  by_cases hu : u = 0
  · subst hu; rw [ite_eq_left rfl]; refine finsum_congr fun k ↦ ?_
    rw [← map_pow, ← bivarCoeff_def, bivarCoeff_bivarOfY, ite_eq_left rfl]
  · rw [ite_eq_right hu]; exact finsum_eq_zero_of_forall_eq_zero fun k ↦ by
      rw [← map_pow, ← bivarCoeff_def, bivarCoeff_bivarOfY, ite_eq_right hu, smul_zero]

end RingBridge

end BivariateBridge

end Papers.arxiv_2107_08340

end

end

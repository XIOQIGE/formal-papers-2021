module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Budroni, Igor Semaev, "New
   Public-Key Crypto-System EHT", arXiv:2103.01147, https://arxiv.org/abs/2103.01147. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Algebra.Module.ZLattice.Covolume
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2103_01147.Defs

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cryptanalysis, Lattice Covolumes, and Lemma 1 (`arXiv:2103.01147`)

This module formalizes Section 5 (Cryptanalysis) of Alessandro Budroni and Igor Semaev,
*New Public-Key Crypto-System EHT* (`arXiv:2103.01147`):

* **Section 5.1 (`pl_text_recover`)**: Primal attack elimination `A' (e, 1) ≡ 0 (mod q)`,
  `m`-row submatrix `B` of size `m × (m + n + 1)` with exact lattice covolume `q^m`, expected
  squared norm `σ²(m + n) + 1`, and a compiling counterexample to the literal unparenthesized
  intermediate formula `x = A₁⁻¹ e₁ + y₁` (`main.tex:262`).
* **Section 5.2 (`multiple_encryptions`)**: Exact Gaussian law `N(A_j x, σ² / s)` for the sample
  mean of `s` independent encryptions (`main.tex:278-282`).
* **Sections 5.3.1–5.3.2 (`variation_1`)**: Equivalent-key equation `C̄_i Ā ≡ 0 (mod q)`
  (eq. `(6)`), norm bound `‖C̄_i‖ ≤ μ√k`, lattice covolume `q^{(k-1)n}`, pairwise eq. `(7)`,
  support-restricted lattice reduction, and weak-key collinearity (`main.tex:289-338`).
* **Section 5.3.4 (`variation_2`)**: Factorization `Ā = Ī R̄`, decomposition into `kn` copies
  of `L(t₂, ..., t_k)` (eq. `(8)`) of covolume `q^{k-1}`, **Lemma 1** (``,
  `main.tex:413-423`), and its collinearity corollary (`main.tex:424-427`).
-/

public section

namespace Papers.arxiv_2103_01147

open scoped BigOperators Matrix Kronecker NNReal
open Matrix MeasureTheory ProbabilityTheory

/-! ### General `q`-ary Kernel Lattice Covolume Theorem -/

/-- Canonical embedding `ℤ^ι → ℝ^ι` as a `ℤ`-linear map. -/
def intCastLin (ι : Type*) : (ι → ℤ) →ₗ[ℤ] (ι → ℝ) where
  toFun z i := (z i : ℝ)
  map_add' x y := by ext i; simp
  map_smul' c x := by ext i; simp

theorem intCastLin_injective (ι : Type*) : Function.Injective (intCastLin ι) := by
  intro x y h
  ext i
  exact Int.cast_injective (congrFun h i)

/-- Range of `intCastLin ι` equals the `ℤ`-span of the standard basis `Pi.basisFun ℝ ι`. -/
theorem range_intCastLin_eq_zspan (ι : Type*) [Finite ι] :
    LinearMap.range (intCastLin ι) = Submodule.span ℤ (Set.range (Pi.basisFun ℝ ι)) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    have hsum : intCastLin ι z = ∑ i : ι, z i • Pi.basisFun ℝ ι i := by
      ext j
      simp [intCastLin, Pi.basisFun_apply, Pi.single_apply]
    rw [hsum]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · intro hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨i, rfl⟩
      refine ⟨Pi.single i (1 : ℤ), ?_⟩
      ext j
      by_cases hij : j = i
      · subst hij; simp [intCastLin, Pi.basisFun_apply]
      · simp [intCastLin, Pi.basisFun_apply, Pi.single_eq_of_ne hij]
    · exact ⟨0, map_zero _⟩
    · rintro _ _ _ _ ⟨z₁, rfl⟩ ⟨z₂, rfl⟩
      exact ⟨z₁ + z₂, map_add _ _ _⟩
    · rintro c _ _ ⟨z, rfl⟩
      exact ⟨c • z, map_smul _ _ _⟩

/-- The `q`-ary integer lattice `{x ∈ ℝ^ι | ∃ z ∈ ℤ^ι, x = z ∧ Φ z = 0}` associated with a
`ℤ`-linear map `Φ : (ι → ℤ) →ₗ[ℤ] (κ → ZMod q)`. -/
def qaryLattice {ι κ : Type*} {q : ℕ} (Φ : (ι → ℤ) →ₗ[ℤ] (κ → ZMod q)) :
    Submodule ℤ (ι → ℝ) :=
  Submodule.map (intCastLin ι) (LinearMap.ker Φ)

/-- `qaryLattice Φ` is contained in the standard integer lattice `ℤ^ι ⊆ ℝ^ι`. -/
theorem qaryLattice_le_zspan {ι κ : Type*} [Finite ι] {q : ℕ}
    (Φ : (ι → ℤ) →ₗ[ℤ] (κ → ZMod q)) :
    qaryLattice Φ ≤ Submodule.span ℤ (Set.range (Pi.basisFun ℝ ι)) := by
  rw [← range_intCastLin_eq_zspan]
  rintro _ ⟨z, _, rfl⟩
  exact ⟨z, rfl⟩

/-- `qaryLattice Φ` has the discrete topology as a submodule of `ι → ℝ`. -/
theorem qaryLattice_discreteTopology {ι κ : Type*} [Finite ι] {q : ℕ}
    (Φ : (ι → ℤ) →ₗ[ℤ] (κ → ZMod q)) :
    DiscreteTopology (qaryLattice Φ) := by
  have hle := qaryLattice_le_zspan Φ
  let _ : DiscreteTopology (Submodule.span ℤ (Set.range (Pi.basisFun ℝ ι))) :=
    ZSpan.discreteTopology_pi_basisFun
  let f : qaryLattice Φ → Submodule.span ℤ (Set.range (Pi.basisFun ℝ ι)) :=
    Submodule.inclusion hle
  have hcont : Continuous f := continuous_subtype_val.subtype_mk _
  have hinj : Function.Injective f := Submodule.inclusion_injective hle
  exact DiscreteTopology.of_continuous_injective hcont hinj

/-- For `q ≠ 0`, `qaryLattice Φ` is a full-rank `ℤ`-lattice in `ι → ℝ`. -/
theorem qaryLattice_isZLattice {ι κ : Type*} [Fintype ι] {q : ℕ} [NeZero q]
    (Φ : (ι → ℤ) →ₗ[ℤ] (κ → ZMod q)) :
    @IsZLattice ℝ _ (ι → ℝ) _ _ (qaryLattice Φ) (qaryLattice_discreteTopology Φ) := by
  classical
  let _ : DiscreteTopology (qaryLattice Φ) := qaryLattice_discreteTopology Φ
  refine ⟨?_⟩
  rw [eq_top_iff]
  have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hspan_top : Submodule.span ℝ (Set.range (Pi.basisFun ℝ ι)) = ⊤ :=
    (Pi.basisFun ℝ ι).span_eq
  rw [← hspan_top, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  have hqmem : (q : ℝ) • Pi.basisFun ℝ ι i ∈ (qaryLattice Φ : Set (ι → ℝ)) := by
    refine ⟨(q : ℤ) • Pi.single i (1 : ℤ), ?_, ?_⟩
    · change (q : ℤ) • Pi.single i (1 : ℤ) ∈ LinearMap.ker Φ
      rw [LinearMap.mem_ker, map_zsmul]
      ext j
      simp
    · ext j
      by_cases hij : j = i
      · subst hij; simp [intCastLin, Pi.basisFun_apply]
      · simp [intCastLin, Pi.basisFun_apply, Pi.single_eq_of_ne hij]
  have hsmul : (q : ℝ)⁻¹ • ((q : ℝ) • Pi.basisFun ℝ ι i) ∈
      Submodule.span ℝ (qaryLattice Φ : Set (ι → ℝ)) :=
    Submodule.smul_mem _ _ (Submodule.subset_span hqmem)
  rwa [inv_smul_smul₀ hqR] at hsmul

/-- Exact covolume of a surjective `q`-ary kernel lattice: if `Φ : (ι → ℤ) →ₗ[ℤ] (κ → ZMod q)`
is surjective, then `ZLattice.covolume (qaryLattice Φ) = q ^ |κ|`. -/
theorem qaryLattice_covolume {ι κ : Type*} [Fintype ι] [Fintype κ]
    {q : ℕ} [NeZero q] (Φ : (ι → ℤ) →ₗ[ℤ] (κ → ZMod q)) (hsurj : Function.Surjective Φ) :
    let _ : DiscreteTopology (qaryLattice Φ) := qaryLattice_discreteTopology Φ
    let _ : IsZLattice ℝ (qaryLattice Φ) := qaryLattice_isZLattice Φ
    ZLattice.covolume (qaryLattice Φ) = (q : ℝ) ^ Fintype.card κ := by
  classical
  let _ : DiscreteTopology (qaryLattice Φ) := qaryLattice_discreteTopology Φ
  let _ : IsZLattice ℝ (qaryLattice Φ) := qaryLattice_isZLattice Φ
  let Z : Submodule ℤ (ι → ℝ) := Submodule.span ℤ (Set.range (Pi.basisFun ℝ ι))
  have hZcov : ZLattice.covolume Z = 1 := by
    rw [ZLattice.covolume_eq_measure_fundamentalDomain Z _ (ZSpan.isAddFundamentalDomain _ _),
      ZSpan.volume_real_fundamentalDomain]
    have hmat : Matrix.of (Pi.basisFun ℝ ι) = (1 : Matrix ι ι ℝ) := by
      ext i j
      by_cases h : i = j
      · subst h; simp [Pi.basisFun_apply]
      · simp [Pi.basisFun_apply, Pi.single_eq_of_ne (Ne.symm h), Matrix.one_apply_ne h]
    rw [hmat, Matrix.det_one, abs_one]
  have hrel := ZLattice.covolume_div_covolume_eq_relIndex (qaryLattice Φ) Z
    (qaryLattice_le_zspan Φ)
  rw [hZcov, div_one] at hrel
  rw [hrel]
  -- Identify the relative index `[Z : qaryLattice Φ]` with `|κ → ZMod q| = q ^ |κ|`
  let f : (ι → ℤ) →+ (ι → ℝ) := (intCastLin ι).toAddMonoidHom
  have hf_inj : Function.Injective f := intCastLin_injective ι
  have hL_eq : (qaryLattice Φ).toAddSubgroup = (Φ.toAddMonoidHom.ker).map f := rfl
  have hZ_eq : Z.toAddSubgroup = (⊤ : AddSubgroup (ι → ℤ)).map f := by
    have hrange := range_intCastLin_eq_zspan ι
    rw [show Z = LinearMap.range (intCastLin ι) from hrange.symm]
    ext x
    simp [f, AddSubgroup.mem_map]
  have hindex : (qaryLattice Φ).toAddSubgroup.relIndex Z.toAddSubgroup =
      (Φ.toAddMonoidHom.ker).index := by
    rw [hL_eq, hZ_eq, AddSubgroup.relIndex_map_map_of_injective _ _ hf_inj,
      AddSubgroup.relIndex_top_right]
  rw [hindex]
  have hcard : (Φ.toAddMonoidHom.ker).index = Nat.card (κ → ZMod q) := by
    rw [AddSubgroup.index_eq_card]
    exact Nat.card_congr
      (QuotientAddGroup.quotientKerEquivOfSurjective Φ.toAddMonoidHom hsurj).toEquiv
  rw [hcard, Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card]
  push_cast
  rfl

/-! ### Section 5.1: Primal Attack (`pl_text_recover`) -/

/-- Exact plaintext recovery from the first `n` rows (`main.tex:262`):
if `A₁ x - e₁ = y₁` with `A₁` invertible mod `q`, then `x = A₁⁻¹ (e₁ + y₁)`. -/
theorem primal_recover_x {n q : ℕ}
    (A₁ : Matrix (Fin n) (Fin n) (ZMod q)) (hA₁ : IsUnit A₁.det)
    (x e₁ y₁ : Fin n → ZMod q) (h₁ : A₁ *ᵥ x - e₁ = y₁) :
    x = A₁⁻¹ *ᵥ (e₁ + y₁) := by
  have heq : A₁ *ᵥ x = e₁ + y₁ := by
    rw [← h₁]
    abel
  rw [← heq, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A₁ hA₁, Matrix.one_mulVec]

/-- Elimination of `x` (`main.tex:262`):
from `A₁ x - e₁ = y₁` and `A₂ x - e₂ = y₂` with `A₁` invertible mod `q`,
`A₂ A₁⁻¹ e₁ - e₂ - y₂ + A₂ A₁⁻¹ y₁ = 0`. -/
theorem primal_elim_eq {n r q : ℕ}
    (A₁ : Matrix (Fin n) (Fin n) (ZMod q)) (hA₁ : IsUnit A₁.det)
    (A₂ : Matrix (Fin r) (Fin n) (ZMod q))
    (x e₁ y₁ : Fin n → ZMod q) (e₂ y₂ : Fin r → ZMod q)
    (h₁ : A₁ *ᵥ x - e₁ = y₁) (h₂ : A₂ *ᵥ x - e₂ = y₂) :
    (A₂ * A₁⁻¹) *ᵥ e₁ - e₂ - y₂ + (A₂ * A₁⁻¹) *ᵥ y₁ = 0 := by
  have hx := primal_recover_x A₁ hA₁ x e₁ y₁ h₁
  have h₂' : A₂ *ᵥ (A₁⁻¹ *ᵥ (e₁ + y₁)) = e₂ + y₂ := by
    rw [← hx, ← h₂]
    abel
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_add] at h₂'
  calc
    (A₂ * A₁⁻¹) *ᵥ e₁ - e₂ - y₂ + (A₂ * A₁⁻¹) *ᵥ y₁
        = ((A₂ * A₁⁻¹) *ᵥ e₁ + (A₂ * A₁⁻¹) *ᵥ y₁) - (e₂ + y₂) := by abel
    _ = (e₂ + y₂) - (e₂ + y₂) := by rw [h₂']
    _ = 0 := sub_self _

/-- Counterexample to the literal unparenthesized intermediate equation `x = A₁⁻¹ e₁ + y₁` on
`main.tex:262` (missing parentheses around `e₁ + y₁`; the paper immediately uses the parenthesized
formula on the same line to obtain `A₂ A₁⁻¹ e₁ - e₂ - y₂ + A₂ A₁⁻¹ y₁ = 0`). -/
theorem primal_unparenthesized_eq_false :
    ∃ (A₁ : Matrix (Fin 1) (Fin 1) (ZMod 5)) (x e₁ y₁ : Fin 1 → ZMod 5),
      Nat.Prime 5 ∧ IsUnit A₁.det ∧ A₁ *ᵥ x - e₁ = y₁ ∧ x ≠ A₁⁻¹ *ᵥ e₁ + y₁ := by
  let A₁ : Matrix (Fin 1) (Fin 1) (ZMod 5) := Matrix.of fun _ _ ↦ 2
  let x : Fin 1 → ZMod 5 := fun _ ↦ 3
  let e₁ : Fin 1 → ZMod 5 := 0
  let y₁ : Fin 1 → ZMod 5 := fun _ ↦ 1
  have hdet : IsUnit A₁.det := by
    have h2 : A₁.det = (2 : ZMod 5) := by simp [A₁]
    rw [h2]
    exact isUnit_iff_exists_inv.mpr ⟨3, by decide⟩
  refine ⟨A₁, x, e₁, y₁, by decide, hdet, ?_, ?_⟩
  · ext i
    fin_cases i
    simp only [Fin.zero_eta, Fin.isValue, Pi.sub_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_one, A₁, x, e₁, y₁, Matrix.of_apply, Pi.zero_apply]
    decide
  · intro h
    have h0 := congrFun h 0
    simp only [x, e₁, y₁, Matrix.mulVec_zero, Pi.zero_apply, Pi.add_apply, zero_add] at h0
    revert h0
    decide

/-- Horizontal concatenation `A' = [A₂ A₁⁻¹ | -I_r | -y₂ + A₂ A₁⁻¹ y₁]` of size `r × (n + r + 1)`
from Section 5.1 (`main.tex:262-263`). -/
noncomputable def primalMatrixA' {n r q : ℕ}
    (A₁ : Matrix (Fin n) (Fin n) (ZMod q))
    (A₂ : Matrix (Fin r) (Fin n) (ZMod q))
    (y₁ : Fin n → ZMod q) (y₂ : Fin r → ZMod q) :
    Matrix (Fin r) (Fin n ⊕ Fin r ⊕ Unit) (ZMod q) :=
  Matrix.of fun i j ↦
    match j with
    | Sum.inl c => (A₂ * A₁⁻¹) i c
    | Sum.inr (Sum.inl c) => -(1 : Matrix (Fin r) (Fin r) (ZMod q)) i c
    | Sum.inr (Sum.inr ()) => (-y₂ + (A₂ * A₁⁻¹) *ᵥ y₁) i

/-- `w = (e₁, e₂, 1)` satisfies `A' w ≡ 0 (mod q)` (`main.tex:262-263`). -/
theorem primalMatrixA'_mulVec_eq_zero {n r q : ℕ}
    (A₁ : Matrix (Fin n) (Fin n) (ZMod q)) (hA₁ : IsUnit A₁.det)
    (A₂ : Matrix (Fin r) (Fin n) (ZMod q))
    (x e₁ y₁ : Fin n → ZMod q) (e₂ y₂ : Fin r → ZMod q)
    (h₁ : A₁ *ᵥ x - e₁ = y₁) (h₂ : A₂ *ᵥ x - e₂ = y₂) :
    primalMatrixA' A₁ A₂ y₁ y₂ *ᵥ Sum.elim e₁ (Sum.elim e₂ (fun _ ↦ 1)) = 0 := by
  have helim := primal_elim_eq A₁ hA₁ A₂ x e₁ y₁ e₂ y₂ h₁ h₂
  ext i
  have hi := congrFun helim i
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, primalMatrixA', Matrix.of_apply,
    Sum.elim_inl, Sum.elim_inr, Fintype.sum_unique, neg_mul,
    Finset.sum_neg_distrib, mul_one, Pi.add_apply, Pi.neg_apply, Pi.zero_apply]
  have hI : ∑ c : Fin r, (1 : Matrix (Fin r) (Fin r) (ZMod q)) i c * e₂ c = e₂ i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro c _ hc; simp [Matrix.one_apply_ne (Ne.symm hc)]
    · intro h; exact absurd (Finset.mem_univ i) h
  rw [hI]
  simp only [Pi.sub_apply, Pi.add_apply, Pi.zero_apply, Matrix.mulVec, dotProduct] at hi
  linear_combination hi

/-- `m`-row submatrix `B` of `A'` (with `m ≤ r`, selecting rows via `sel : Fin m ↪ Fin r` and
dropping the `r - m` zero columns of `-I_r`), of size `m × (n + m + 1)` (`main.tex:265-268`). -/
noncomputable def primalSubmatrixB {n r m q : ℕ}
    (A₁ : Matrix (Fin n) (Fin n) (ZMod q))
    (A₂ : Matrix (Fin r) (Fin n) (ZMod q))
    (y₁ : Fin n → ZMod q) (y₂ : Fin r → ZMod q)
    (sel : Fin m ↪ Fin r) :
    Matrix (Fin m) (Fin n ⊕ Fin m ⊕ Unit) (ZMod q) :=
  primalMatrixA' A₁ (A₂.submatrix sel id) y₁ (y₂ ∘ sel)

/-- `v = (e₁, e₂ ∘ sel, 1)` satisfies `B v ≡ 0 (mod q)` (`main.tex:267`). -/
theorem primalSubmatrixB_mulVec_eq_zero {n r m q : ℕ}
    (A₁ : Matrix (Fin n) (Fin n) (ZMod q)) (hA₁ : IsUnit A₁.det)
    (A₂ : Matrix (Fin r) (Fin n) (ZMod q))
    (x e₁ y₁ : Fin n → ZMod q) (e₂ y₂ : Fin r → ZMod q)
    (h₁ : A₁ *ᵥ x - e₁ = y₁) (h₂ : A₂ *ᵥ x - e₂ = y₂)
    (sel : Fin m ↪ Fin r) :
    primalSubmatrixB A₁ A₂ y₁ y₂ sel *ᵥ Sum.elim e₁ (Sum.elim (e₂ ∘ sel) (fun _ ↦ 1)) = 0 := by
  have h₂' : A₂.submatrix sel id *ᵥ x - e₂ ∘ sel = y₂ ∘ sel := by
    ext i
    have := congrFun h₂ (sel i)
    simpa [Matrix.mulVec, dotProduct, Matrix.submatrix_apply] using this
  exact primalMatrixA'_mulVec_eq_zero A₁ hA₁ (A₂.submatrix sel id) x e₁ y₁ (e₂ ∘ sel)
    (y₂ ∘ sel) h₁ h₂'

/-- The linear map `z ↦ B *ᵥ (z mod q)` for the primal attack submatrix `B` is surjective onto
`Fin m → ZMod q`, so the primal attack lattice has dimension `n + m + 1` and exact covolume `q^m`
(`main.tex:268`). -/
theorem primalSubmatrixB_lattice_covolume {n r m q : ℕ} [NeZero q]
    (A₁ : Matrix (Fin n) (Fin n) (ZMod q))
    (A₂ : Matrix (Fin r) (Fin n) (ZMod q))
    (y₁ : Fin n → ZMod q) (y₂ : Fin r → ZMod q)
    (sel : Fin m ↪ Fin r) :
    let B := primalSubmatrixB A₁ A₂ y₁ y₂ sel
    let Φ : ((Fin n ⊕ Fin m ⊕ Unit) → ℤ) →ₗ[ℤ] (Fin m → ZMod q) :=
      { toFun := fun z ↦ B *ᵥ (fun j ↦ (z j : ZMod q))
        map_add' := fun z₁ z₂ ↦ by
          have : (fun j ↦ ((z₁ + z₂) j : ZMod q)) =
              (fun j ↦ (z₁ j : ZMod q)) + (fun j ↦ (z₂ j : ZMod q)) := by ext j; simp
          rw [this, Matrix.mulVec_add]
        map_smul' := fun c z ↦ by
          have : (fun j ↦ ((c • z) j : ZMod q)) = (c : ZMod q) • (fun j ↦ (z j : ZMod q)) := by
            ext j; simp
          rw [this, Matrix.mulVec_smul]
          ext i; simp }
    Fintype.card (Fin n ⊕ Fin m ⊕ Unit) = m + n + 1 ∧
      let _ : DiscreteTopology (qaryLattice Φ) := qaryLattice_discreteTopology Φ
      let _ : IsZLattice ℝ (qaryLattice Φ) := qaryLattice_isZLattice Φ
      ZLattice.covolume (qaryLattice Φ) = (q : ℝ) ^ m := by
  intro B Φ
  refine ⟨by simp; omega, ?_⟩
  have hsurj : Function.Surjective Φ := by
    intro u
    refine ⟨Sum.elim (fun _ ↦ 0) (Sum.elim (fun j ↦ -((u j).val : ℤ)) (fun _ ↦ 0)), ?_⟩
    ext i
    simp only [Φ, B, primalSubmatrixB, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, primalMatrixA', Matrix.of_apply, Sum.elim_inl, Sum.elim_inr,
      Int.cast_zero, mul_zero, Finset.sum_const_zero, zero_add, add_zero,
      Int.cast_neg, Int.cast_natCast, ZMod.natCast_zmod_val, neg_mul, mul_neg,
      neg_neg]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [Matrix.one_apply_ne (Ne.symm hj)]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hcov := qaryLattice_covolume Φ hsurj
  simpa using hcov

/-- Expected squared Euclidean norm of `v = (f, 1)` (`main.tex:270`): if `f : Fin d → Ω → ℝ`
has centered Gaussian marginals `N(0, σ²)`, then `𝔼[∑ i, f_i² + 1] = σ² d + 1`. -/
theorem primal_expected_sqNorm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} (σ : ℝ)
    {f : Fin d → Ω → ℝ}
    (hlaw : ∀ i, HasLaw (f i) (gaussianReal 0 (σ ^ 2).toNNReal) P) :
    ∫ ω, (∑ i : Fin d, (f i ω) ^ 2 + 1) ∂P = σ ^ 2 * (d : ℝ) + 1 := by
  have hint_sq : ∀ i : Fin d, Integrable (fun ω ↦ (f i ω) ^ 2) P := by
    intro i
    have hmem : MemLp (f i) 2 P := (hlaw i).memLp (memLp_id_gaussianReal 2)
    exact hmem.integrable_sq
  have hval_sq : ∀ i : Fin d, ∫ ω, (f i ω) ^ 2 ∂P = σ ^ 2 := by
    intro i
    have hvar : Var[f i; P] = σ ^ 2 := by
      rw [(hlaw i).variance_eq, variance_id_gaussianReal, Real.coe_toNNReal _ (sq_nonneg σ)]
    have hmean : ∫ ω, f i ω ∂P = 0 := by
      rw [(hlaw i).integral_eq, integral_id_gaussianReal]
    have hmem : MemLp (f i) 2 P := (hlaw i).memLp (memLp_id_gaussianReal 2)
    rw [variance_eq_sub hmem, hmean, zero_pow two_ne_zero, sub_zero] at hvar
    simpa [Pi.pow_apply] using hvar
  have hint_and_eq :
      Integrable (fun ω ↦ ∑ i : Fin d, (f i ω) ^ 2) P ∧
        ∫ ω, (∑ i : Fin d, (f i ω) ^ 2) ∂P = ∑ i : Fin d, ∫ ω, (f i ω) ^ 2 ∂P := by
    classical
    refine Finset.induction_on (Finset.univ : Finset (Fin d)) ?_ ?_
    · exact ⟨by simp, by simp⟩
    · intro a s has ⟨hs_int, hs_eq⟩
      have heq : (fun ω ↦ ∑ i ∈ insert a s, (f i ω) ^ 2) =
          fun ω ↦ (f a ω) ^ 2 + ∑ i ∈ s, (f i ω) ^ 2 := by
        ext ω; exact Finset.sum_insert has
      rw [heq]
      refine ⟨(hint_sq a).add hs_int, ?_⟩
      rw [integral_add (hint_sq a) hs_int, hs_eq, Finset.sum_insert has]
  rw [integral_add hint_and_eq.1 (integrable_const 1), hint_and_eq.2, integral_const,
    probReal_univ, one_smul]
  simp_rw [hval_sq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]

/-! ### Section 5.2: Multiple Encryptions (`multiple_encryptions`) -/

private theorem hasLaw_sum_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {s : ℕ} {v : ℝ≥0} {e : Fin s → Ω → ℝ}
    (hindep : iIndepFun e P) (hlaw : ∀ i, HasLaw (e i) (gaussianReal 0 v) P) :
    HasLaw (fun ω ↦ ∑ i : Fin s, e i ω) (gaussianReal 0 ((s : ℝ≥0) * v)) P := by
  induction s with
  | zero =>
    refine ⟨aemeasurable_const, ?_⟩
    simp [Measure.map_const, gaussianReal_zero_var]
  | succ s ih =>
    have hind_init : iIndepFun (fun i : Fin s ↦ e i.castSucc) P :=
      hindep.precomp (Fin.castSucc_injective s)
    have hlaw_init : HasLaw (fun ω ↦ ∑ i : Fin s, e i.castSucc ω)
        (gaussianReal 0 ((s : ℝ≥0) * v)) P :=
      ih hind_init (fun i ↦ hlaw i.castSucc)
    have hnotmem : Fin.last s ∉ Finset.image Fin.castSucc (Finset.univ : Finset (Fin s)) := by
      rw [Finset.mem_image]
      rintro ⟨i, _, hi⟩
      exact Fin.castSucc_ne_last i hi
    have hind_pair : IndepFun (fun ω ↦ ∑ i : Fin s, e i.castSucc ω) (e (Fin.last s)) P := by
      have h0 := ProbabilityTheory.iIndepFun.indepFun_finsetSum_of_notMem₀ hindep
        (fun i ↦ (hlaw i).aemeasurable) hnotmem
      refine h0.congr (Filter.Eventually.of_forall fun ω ↦ ?_) Filter.EventuallyEq.rfl
      simp only [Finset.sum_apply]
      exact Finset.sum_image (fun _ _ _ _ h ↦ Fin.castSucc_injective s h)
    have hsum_eq : (fun ω ↦ ∑ i : Fin (s + 1), e i ω) =
        (fun ω ↦ ∑ i : Fin s, e i.castSucc ω) + e (Fin.last s) := by
      ext ω
      exact Fin.sum_univ_castSucc (fun i ↦ e i ω)
    have hmap := gaussianReal_add_gaussianReal_of_indepFun hind_pair hlaw_init (hlaw (Fin.last s))
    rw [zero_add, ← add_one_mul] at hmap
    refine ⟨(hlaw_init.aemeasurable.add (hlaw (Fin.last s)).aemeasurable).congr
      (Filter.Eventually.of_forall fun ω ↦ (congrFun hsum_eq ω).symm), ?_⟩
    rw [hsum_eq, hmap]
    simp

/-- Multiple encryptions of the same plaintext (`main.tex:278-280`):
if `s ≥ 1` ciphertexts `y(i)_j = μ - e(i)_j` have i.i.d. Gaussian errors `e(i)_j ~ N(0, σ²)`,
then the sample mean `(1/s) ∑_{i=1}^s y(i)_j` is distributed as `N(μ, σ² / s)`. -/
theorem multipleEncryptions_sampleMean_law {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {s : ℕ} (hs : 0 < s) (μ : ℝ) (v : ℝ≥0)
    {e : Fin s → Ω → ℝ}
    (hindep : iIndepFun e P) (hlaw : ∀ i, HasLaw (e i) (gaussianReal 0 v) P) :
    HasLaw (fun ω ↦ (∑ i : Fin s, (μ - e i ω)) / (s : ℝ))
      (gaussianReal μ (v / (s : ℝ≥0))) P := by
  have hsR : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.ne'
  have hsum := hasLaw_sum_gaussianReal hindep hlaw
  have hdiv : HasLaw (fun ω ↦ (∑ i : Fin s, e i ω) / (s : ℝ))
      (gaussianReal (0 / (s : ℝ)) (((s : ℝ≥0) * v) / ⟨(s : ℝ) ^ 2, sq_nonneg _⟩)) P :=
    gaussianReal_div_const hsum (s : ℝ)
  have hsub := gaussianReal_const_sub hdiv μ
  have hmean : μ - 0 / (s : ℝ) = μ := by simp
  have hvar : ((s : ℝ≥0) * v) / ⟨(s : ℝ) ^ 2, sq_nonneg _⟩ = v / (s : ℝ≥0) := by
    ext
    simp only [NNReal.coe_div, NNReal.coe_natCast]
    change ((s : ℝ) * (v : ℝ)) / (s : ℝ) ^ 2 = (v : ℝ) / (s : ℝ)
    field_simp
  rw [hmean, hvar] at hsub
  have heq : (fun ω ↦ (∑ i : Fin s, (μ - e i ω)) / (s : ℝ)) =
      (fun ω ↦ μ - (∑ i : Fin s, e i ω) / (s : ℝ)) := by
    ext ω
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, sub_div, mul_div_cancel_left₀ _ hsR]
  rw [heq]
  exact hsub

/-! ### Sections 5.3.1–5.3.2: Equivalent & Private Key Recovery -/

/-- The `k²n × (k - 1)n` (generalized to `((k' + 1) × ι) × (Fin k' × Fin n)`) block matrix `Ā`
from eq. `(6)` (`main.tex:298-307`), for multipliers `t : Fin k' → ZMod q` (representing
`t_{2i}, ..., t_{ki}`). -/
def eqKeyBarA {ι : Type*} {n k' q : ℕ}
    (A : Matrix ι (Fin n) (ZMod q)) (t : Fin k' → ZMod q) :
    Matrix (Fin (k' + 1) × ι) (Fin k' × Fin n) (ZMod q) :=
  Matrix.of fun row col ↦
    Fin.cases (t col.1 * A row.2 col.2)
      (fun r ↦ if r = col.1 then -A row.2 col.2 else 0) row.1

/-- Equation `(6)` (`main.tex:298`): if `C_0 A = B_i` and `C_{j+1} A = t_j B_i` for `j : Fin k'`,
then the concatenated vector `C̄ = (C_0, ..., C_{k'})` satisfies `C̄ Ā ≡ 0 (mod q)`. -/
theorem eqKey_barC_mul_barA {ι : Type*} [Fintype ι] {n k' q : ℕ}
    (A : Matrix ι (Fin n) (ZMod q)) (t : Fin k' → ZMod q)
    (B_i : Fin n → ZMod q) (C_rows : Fin (k' + 1) → ι → ZMod q)
    (h0 : C_rows 0 ᵥ* A = B_i)
    (hsucc : ∀ j : Fin k', C_rows j.succ ᵥ* A = t j • B_i) :
    Function.uncurry C_rows ᵥ* eqKeyBarA A t = 0 := by
  ext ⟨j, c⟩
  simp only [Matrix.vecMul, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_succ,
    Function.uncurry_apply_pair, eqKeyBarA, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ,
    Pi.zero_apply]
  have hblock : ∑ r : Fin k', ∑ u : ι, C_rows r.succ u * (if r = j then -A u c else 0) =
      -(∑ u : ι, C_rows j.succ u * A u c) := by
    rw [Finset.sum_eq_single j]
    · simp [Finset.sum_neg_distrib]
    · intro r _ hr; simp [hr]
    · intro h; exact absurd (Finset.mem_univ j) h
  rw [hblock]
  have h1 : ∑ u : ι, C_rows 0 u * (t j * A u c) = t j * (C_rows 0 ᵥ* A) c := by
    simp only [Matrix.vecMul, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ by ring
  have h2 : ∑ u : ι, C_rows j.succ u * A u c = (C_rows j.succ ᵥ* A) c := rfl
  rw [h1, h2, h0, hsucc j, Pi.smul_apply, smul_eq_mul, add_neg_cancel]

/-- Norm bound for `C̄_i` (`main.tex:309`): if each of the `k = k' + 1` rows has squared Euclidean
norm at most `μ²`, then `‖C̄_i‖² ≤ k μ²` (i.e., `‖C̄_i‖ ≤ μ√k`). -/
theorem eqKey_barC_sqNorm_le {ι : Type*} [Fintype ι] {k' : ℕ} {μ : ℝ}
    (C_rows : Fin (k' + 1) → ι → ℤ)
    (hnorm : ∀ r : Fin (k' + 1), ((C_rows r ⬝ᵥ C_rows r : ℤ) : ℝ) ≤ μ ^ 2) :
    ((Function.uncurry C_rows ⬝ᵥ Function.uncurry C_rows : ℤ) : ℝ) ≤ (k' + 1 : ℝ) * μ ^ 2 := by
  have hsum : ((Function.uncurry C_rows ⬝ᵥ Function.uncurry C_rows : ℤ) : ℝ) =
      ∑ r : Fin (k' + 1), ((C_rows r ⬝ᵥ C_rows r : ℤ) : ℝ) := by
    simp [dotProduct, Fintype.sum_prod_type]
  rw [hsum]
  calc
    ∑ r : Fin (k' + 1), ((C_rows r ⬝ᵥ C_rows r : ℤ) : ℝ)
        ≤ ∑ _r : Fin (k' + 1), μ ^ 2 := Finset.sum_le_sum fun r _ ↦ hnorm r
    _ = (k' + 1 : ℝ) * μ ^ 2 := by simp

/-- Lattice covolume of `{C̄ ∈ ℤ^{k × ι} | C̄ Ā ≡ 0 (mod q)}` (`main.tex:308`): when `A` has full
rank `n` mod `q` (i.e. `v ↦ v ᵥ* A` is surjective onto `Fin n → ZMod q`), the covolume is
`q^{(k - 1) n}` (`q^{k' n}`). -/
theorem eqKey_lattice_covolume {ι : Type*} [Fintype ι] {n k' q : ℕ} [NeZero q]
    (A : Matrix ι (Fin n) (ZMod q)) (t : Fin k' → ZMod q)
    (hA_surj : Function.Surjective (fun v : ι → ZMod q ↦ v ᵥ* A)) :
    let Φ : ((Fin (k' + 1) × ι) → ℤ) →ₗ[ℤ] (Fin k' × Fin n → ZMod q) :=
      { toFun := fun z ↦ (fun p ↦ (z p : ZMod q)) ᵥ* eqKeyBarA A t
        map_add' := fun z₁ z₂ ↦ by
          have : (fun p ↦ ((z₁ + z₂) p : ZMod q)) =
              (fun p ↦ (z₁ p : ZMod q)) + (fun p ↦ (z₂ p : ZMod q)) := by ext p; simp
          rw [this, Matrix.add_vecMul]
        map_smul' := fun c z ↦ by
          have : (fun p ↦ ((c • z) p : ZMod q)) = (c : ZMod q) • (fun p ↦ (z p : ZMod q)) := by
            ext p; simp
          rw [this, Matrix.smul_vecMul]
          ext p; simp }
    let _ : DiscreteTopology (qaryLattice Φ) := qaryLattice_discreteTopology Φ
    let _ : IsZLattice ℝ (qaryLattice Φ) := qaryLattice_isZLattice Φ
    ZLattice.covolume (qaryLattice Φ) = (q : ℝ) ^ (k' * n) := by
  intro Φ
  have hsurj : Function.Surjective Φ := by
    intro u
    have hpre : ∀ j : Fin k', ∃ v : ι → ZMod q, v ᵥ* A = fun c ↦ -u (j, c) :=
      fun j ↦ hA_surj (fun c ↦ -u (j, c))
    choose v hv using hpre
    let z : Fin (k' + 1) × ι → ℤ := fun p ↦
      Fin.cases 0 (fun r ↦ ((v r p.2).val : ℤ)) p.1
    refine ⟨z, ?_⟩
    ext ⟨j, c⟩
    simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, Matrix.vecMul, dotProduct,
      Fintype.sum_prod_type, Fin.sum_univ_succ, z, Fin.cases_zero, Fin.cases_succ,
      Int.cast_zero, zero_mul, Finset.sum_const_zero, zero_add, eqKeyBarA, Matrix.of_apply,
      Int.cast_natCast, ZMod.natCast_zmod_val]
    rw [Finset.sum_eq_single j]
    · simp only [ite_true, mul_neg, Finset.sum_neg_distrib]
      have hj := congrFun (hv j) c
      simp only [Matrix.vecMul, dotProduct] at hj
      rw [hj, neg_neg]
    · intro r _ hr; simp [hr]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hcov := qaryLattice_covolume Φ hsurj
  simpa [Fintype.card_prod, Fintype.card_fin] using hcov

/-- Pairwise key-recovery identity (`main.tex:313-320`, eq. `(7)`):
for any `EHTPrivateKey`, chunk `i : Fin n`, and pair of slots `j₁ j₂ : Fin k`, rows
`C₁ = C_{(i, j₁)}` and `C₂ = C_{(i, j₂)}` satisfy
`t_{j₂, i} (C₁ A) - t_{j₁, i} (C₂ A) ≡ 0 (mod q)` (and in particular, when `t_{j₁, i} = 1`,
`(C₁, C₂) [t_{j₂, i} A; -A] ≡ 0 (mod q)`). -/
theorem privateKey_pair_eq {n k q : ℕ} [NeZero q] (sk : EHTPrivateKey n k q)
    (i : Fin n) (j₁ j₂ : Fin k) :
    (sk.t i j₂ : ZMod q) • (sk.CMod (i, j₁) ᵥ* sk.publicKey) -
        (sk.t i j₁ : ZMod q) • (sk.CMod (i, j₂) ᵥ* sk.publicKey) = 0 := by
  have hrow : ∀ j : Fin k,
      sk.CMod (i, j) ᵥ* sk.publicKey = (sk.t i j : ZMod q) • sk.BMod i := by
    intro j
    ext c
    have h := congrFun (congrFun sk.CMod_mul_publicKey (i, j)) c
    simp only [Matrix.mul_apply, Matrix.vecMul, dotProduct, Pi.smul_apply, smul_eq_mul] at h ⊢
    rw [h, sk.TMod_eq_blockDiagT]
    simpa [Matrix.mul_apply] using blockDiagT_mul (fun a b ↦ (sk.t a b : ZMod q)) sk.BMod i j c
  rw [hrow j₁, hrow j₂, smul_smul, smul_smul, mul_comm, sub_self]

/-- Support-restricted lattice equation (`main.tex:330`): if the nonzero entries of `C₁, C₂`
are contained in subsets `S₁, S₂ : Finset ι`, then restricting `C₁, C₂` and the rows of `A` to
`S₁, S₂` preserves `t (C₁ A) - C₂ A = 0` and the squared Euclidean norm `‖C₁‖² + ‖C₂‖²`. -/
theorem support_restricted_pair_eq {ι : Type*} [Fintype ι] {n q : ℕ}
    (A : Matrix ι (Fin n) (ZMod q)) (C₁ C₂ : ι → ℤ) (t : ZMod q)
    (S₁ S₂ : Finset ι)
    (hS₁ : ∀ u, C₁ u ≠ 0 → u ∈ S₁) (hS₂ : ∀ u, C₂ u ≠ 0 → u ∈ S₂)
    (heq : t • ((fun u ↦ (C₁ u : ZMod q)) ᵥ* A) - (fun u ↦ (C₂ u : ZMod q)) ᵥ* A = 0) :
    t • ((fun u : S₁ ↦ (C₁ u.1 : ZMod q)) ᵥ* A.submatrix Subtype.val id) -
        (fun u : S₂ ↦ (C₂ u.1 : ZMod q)) ᵥ* A.submatrix Subtype.val id = 0 ∧
      (∑ u : S₁, C₁ u.1 ^ 2) + (∑ u : S₂, C₂ u.1 ^ 2) = (C₁ ⬝ᵥ C₁) + (C₂ ⬝ᵥ C₂) := by
  have hvec : ∀ (C : ι → ℤ) (S : Finset ι) (_hS : ∀ u, C u ≠ 0 → u ∈ S),
      (fun u : S ↦ (C u.1 : ZMod q)) ᵥ* A.submatrix Subtype.val id =
        (fun u ↦ (C u : ZMod q)) ᵥ* A := by
    intro C S hS
    ext c
    simp only [Matrix.vecMul, dotProduct, Matrix.submatrix_apply, id_eq]
    rw [Finset.sum_coe_sort S (fun u ↦ (C u : ZMod q) * A u c)]
    refine Finset.sum_subset (Finset.subset_univ S) fun u _ hu ↦ ?_
    have h0 : C u = 0 := by_contra fun hne ↦ hu (hS u hne)
    simp [h0]
  have hsq : ∀ (C : ι → ℤ) (S : Finset ι) (_hS : ∀ u, C u ≠ 0 → u ∈ S),
      ∑ u : S, C u.1 ^ 2 = C ⬝ᵥ C := by
    intro C S hS
    rw [Finset.sum_coe_sort S (fun u ↦ C u ^ 2)]
    simp only [dotProduct, ← sq]
    refine Finset.sum_subset (Finset.subset_univ S) fun u _ hu ↦ ?_
    have h0 : C u = 0 := by_contra fun hne ↦ hu (hS u hne)
    simp [h0]
  exact ⟨by rw [hvec C₁ S₁ hS₁, hvec C₂ S₂ hS₂, heq], by rw [hsq C₁ S₁ hS₁, hsq C₂ S₂ hS₂]⟩

/-- Weak-key collinearity (`main.tex:336`): over a prime modulus `q`, if `C₁ A = t₁ B_i` with
`t₁ ≠ 0` and `C_j A = t_j B_i`, then `C_j A ∈ span {B_i} = span {C₁ A}`. -/
theorem weakKey_collinear_span {ι : Type*} [Fintype ι] {n q : ℕ} [Fact (Nat.Prime q)]
    (A : Matrix ι (Fin n) (ZMod q)) (B_i : Fin n → ZMod q)
    (C₁ C_j : ι → ZMod q) {t₁ t_j : ZMod q} (ht₁ : t₁ ≠ 0)
    (h1 : C₁ ᵥ* A = t₁ • B_i) (hj : C_j ᵥ* A = t_j • B_i) :
    Submodule.span (ZMod q) {B_i} = Submodule.span (ZMod q) {C₁ ᵥ* A} ∧
      C_j ᵥ* A ∈ Submodule.span (ZMod q) {C₁ ᵥ* A} := by
  have hspan : Submodule.span (ZMod q) {B_i} = Submodule.span (ZMod q) {C₁ ᵥ* A} := by
    rw [h1, Submodule.span_singleton_smul_eq (IsUnit.mk0 t₁ ht₁)]
  refine ⟨hspan, ?_⟩
  rw [← hspan, hj]
  exact Submodule.smul_mem _ t_j (Submodule.subset_span rfl)

/-! ### Section 5.3.4: Very Short Vectors, Lattice `L(t₂, ..., t_k)`, and Lemma 1 -/

/-- Block matrix `Ī` of size `(k × ι) × ((k - 1) × ι)` (`main.tex:376-385`). -/
def eqKeyBarI {ι : Type*} [DecidableEq ι] {k' q : ℕ} (t : Fin k' → ZMod q) :
    Matrix (Fin (k' + 1) × ι) (Fin k' × ι) (ZMod q) :=
  Matrix.of fun row col ↦
    Fin.cases (t col.1 * (1 : Matrix ι ι (ZMod q)) row.2 col.2)
      (fun r ↦ if r = col.1 then -(1 : Matrix ι ι (ZMod q)) row.2 col.2 else 0) row.1

/-- Block-diagonal matrix `R̄ = diag(A, ..., A) = I_{k - 1} ⊗ A` (`main.tex:386-393`). -/
def eqKeyBarR {ι : Type*} {k' n q : ℕ} (A : Matrix ι (Fin n) (ZMod q)) :
    Matrix (Fin k' × ι) (Fin k' × Fin n) (ZMod q) :=
  (1 : Matrix (Fin k') (Fin k') (ZMod q)) ⊗ₖ A

/-- Exact factorization `Ā = Ī R̄` (`main.tex:394`). -/
theorem eqKeyBarA_eq_barI_mul_barR {ι : Type*} [Fintype ι] [DecidableEq ι] {k' n q : ℕ}
    (A : Matrix ι (Fin n) (ZMod q)) (t : Fin k' → ZMod q) :
    eqKeyBarA A t = eqKeyBarI t * eqKeyBarR A := by
  ext ⟨r, u⟩ ⟨j, c⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, eqKeyBarI, eqKeyBarR,
    Matrix.kroneckerMap_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single j]
  · simp only [Matrix.one_apply_eq, one_mul]
    rw [Finset.sum_eq_single u]
    · cases r using Fin.cases with
      | zero => simp [eqKeyBarA]
      | succ r' =>
        by_cases hr : r' = j <;> simp [eqKeyBarA, hr]
    · intro v _ hv
      cases r using Fin.cases with
      | zero => simp [Matrix.one_apply_ne (Ne.symm hv)]
      | succ r' =>
        by_cases hr : r' = j <;> simp [hr, Matrix.one_apply_ne (Ne.symm hv)]
    · intro h; exact absurd (Finset.mem_univ u) h
  · intro l _ hl
    simp [Matrix.one_apply_ne hl]
  · intro h; exact absurd (Finset.mem_univ j) h

/-- Kernel inclusion (`main.tex:396`): `C̄ Ī ≡ 0 (mod q)` implies `C̄ Ā ≡ 0 (mod q)`. -/
theorem barC_mul_barA_of_mul_barI {ι : Type*} [Fintype ι] [DecidableEq ι] {k' n q : ℕ}
    (A : Matrix ι (Fin n) (ZMod q)) (t : Fin k' → ZMod q)
    (c : Fin (k' + 1) × ι → ZMod q) (hc : c ᵥ* eqKeyBarI t = 0) :
    c ᵥ* eqKeyBarA A t = 0 := by
  rw [eqKeyBarA_eq_barI_mul_barR, ← Matrix.vecMul_vecMul, hc, Matrix.zero_vecMul]

/-- Defining `k × (k - 1)` parity-check matrix of the lattice `L(t₂, ..., t_k)`
(`main.tex:401-407`, eq. `(8)`). -/
def latticeLMatrix {k' q : ℕ} (t : Fin k' → ZMod q) :
    Matrix (Fin (k' + 1)) (Fin k') (ZMod q) :=
  Matrix.of fun r j ↦ Fin.cases (t j) (fun r' ↦ if r' = j then -1 else 0) r

/-- Membership predicate for the `k`-dimensional lattice `L(t₂, ..., t_k) ⊆ ℤ^k`
defined by eq. `(8)` (`main.tex:397-412`). -/
def MemLatticeL {k' q : ℕ} (t : Fin k' → ZMod q) (v : Fin (k' + 1) → ℤ) : Prop :=
  (fun r ↦ (v r : ZMod q)) ᵥ* latticeLMatrix t = 0

/-- Coordinate characterization of `L(t₂, ..., t_k)`: `v ∈ L(t)` iff `v_{j+1} ≡ t_j v_0 (mod q)`
for every `j : Fin k'`. -/
theorem memLatticeL_iff {k' q : ℕ} (t : Fin k' → ZMod q) (v : Fin (k' + 1) → ℤ) :
    MemLatticeL t v ↔ ∀ j : Fin k', (v j.succ : ZMod q) = t j * (v 0 : ZMod q) := by
  unfold MemLatticeL
  constructor
  · intro h j
    have hj := congrFun h j
    simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_succ, latticeLMatrix, Matrix.of_apply,
      Fin.cases_zero, Fin.cases_succ, Pi.zero_apply] at hj
    rw [Finset.sum_eq_single j] at hj
    · simp only [ite_true, mul_neg, mul_one] at hj
      linear_combination -hj
    · intro r _ hr; simp [hr]
    · intro habs; exact absurd (Finset.mem_univ j) habs
  · intro h
    ext j
    simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_succ, latticeLMatrix, Matrix.of_apply,
      Fin.cases_zero, Fin.cases_succ, Pi.zero_apply]
    rw [Finset.sum_eq_single j]
    · simp only [ite_true, mul_neg, mul_one, h j]
      ring
    · intro r _ hr; simp [hr]
    · intro habs; exact absurd (Finset.mem_univ j) habs

/-- Equivalence (`main.tex:397-411`, eq. `(8)`): `C̄ Ī ≡ 0 (mod q)` if and only if every slice
`V_i = (c_i, c_{i + kn}, ..., c_{i + (k-1)kn})` belongs to `L(t₂, ..., t_k)`. -/
theorem barC_mul_barI_iff_memLatticeL {ι : Type*} [Fintype ι] [DecidableEq ι] {k' q : ℕ}
    (t : Fin k' → ZMod q) (c : Fin (k' + 1) × ι → ℤ) :
    (fun p ↦ (c p : ZMod q)) ᵥ* eqKeyBarI t = 0 ↔
      ∀ i : ι, MemLatticeL t (fun r ↦ c (r, i)) := by
  simp_rw [memLatticeL_iff]
  constructor
  · intro h i j
    have hij := congrFun h (j, i)
    simp only [Matrix.vecMul, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_succ,
      eqKeyBarI, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, Pi.zero_apply] at hij
    have h0 : ∑ u : ι, (c (0, u) : ZMod q) * (t j * (1 : Matrix ι ι (ZMod q)) u i) =
        (c (0, i) : ZMod q) * t j := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro u _ hu; simp [Matrix.one_apply_ne hu]
      · intro habs; exact absurd (Finset.mem_univ i) habs
    have h1 : ∑ r : Fin k', ∑ u : ι,
        (c (r.succ, u) : ZMod q) *
          (if r = j then -(1 : Matrix ι ι (ZMod q)) u i else 0) =
        -(c (j.succ, i) : ZMod q) := by
      rw [Finset.sum_eq_single j]
      · simp only [ite_true, mul_neg, Finset.sum_neg_distrib]
        rw [Finset.sum_eq_single i]
        · simp
        · intro u _ hu; simp [Matrix.one_apply_ne hu]
        · intro habs; exact absurd (Finset.mem_univ i) habs
      · intro r _ hr; simp [hr]
      · intro habs; exact absurd (Finset.mem_univ j) habs
    rw [h0, h1] at hij
    linear_combination -hij
  · intro h
    ext ⟨j, i⟩
    simp only [Matrix.vecMul, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_succ,
      eqKeyBarI, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, Pi.zero_apply]
    have h0 : ∑ u : ι, (c (0, u) : ZMod q) * (t j * (1 : Matrix ι ι (ZMod q)) u i) =
        (c (0, i) : ZMod q) * t j := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro u _ hu; simp [Matrix.one_apply_ne hu]
      · intro habs; exact absurd (Finset.mem_univ i) habs
    have h1 : ∑ r : Fin k', ∑ u : ι,
        (c (r.succ, u) : ZMod q) *
          (if r = j then -(1 : Matrix ι ι (ZMod q)) u i else 0) =
        -(c (j.succ, i) : ZMod q) := by
      rw [Finset.sum_eq_single j]
      · simp only [ite_true, mul_neg, Finset.sum_neg_distrib]
        rw [Finset.sum_eq_single i]
        · simp
        · intro u _ hu; simp [Matrix.one_apply_ne hu]
        · intro habs; exact absurd (Finset.mem_univ i) habs
      · intro r _ hr; simp [hr]
      · intro habs; exact absurd (Finset.mem_univ j) habs
    rw [h0, h1, h i j]
    ring

/-- The lattice `L(t₂, ..., t_k)` has dimension `k = k' + 1` and exact covolume `q^{k - 1}`
(`main.tex:412`). -/
theorem latticeL_covolume {k' q : ℕ} [NeZero q] (t : Fin k' → ZMod q) :
    let Φ : (Fin (k' + 1) → ℤ) →ₗ[ℤ] (Fin k' → ZMod q) :=
      { toFun := fun v ↦ (fun r ↦ (v r : ZMod q)) ᵥ* latticeLMatrix t
        map_add' := fun v₁ v₂ ↦ by
          have : (fun r ↦ ((v₁ + v₂) r : ZMod q)) =
              (fun r ↦ (v₁ r : ZMod q)) + (fun r ↦ (v₂ r : ZMod q)) := by ext r; simp
          rw [this, Matrix.add_vecMul]
        map_smul' := fun c v ↦ by
          have : (fun r ↦ ((c • v) r : ZMod q)) = (c : ZMod q) • (fun r ↦ (v r : ZMod q)) := by
            ext r; simp
          rw [this, Matrix.smul_vecMul]
          ext j; simp }
    let _ : DiscreteTopology (qaryLattice Φ) := qaryLattice_discreteTopology Φ
    let _ : IsZLattice ℝ (qaryLattice Φ) := qaryLattice_isZLattice Φ
    ZLattice.covolume (qaryLattice Φ) = (q : ℝ) ^ k' := by
  intro Φ
  have hsurj : Function.Surjective Φ := by
    intro u
    refine ⟨Fin.cases 0 (fun j ↦ -((u j).val : ℤ)), ?_⟩
    ext j
    simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, Matrix.vecMul, dotProduct, Fin.sum_univ_succ,
      Fin.cases_zero, Fin.cases_succ, Int.cast_zero, zero_mul, zero_add, latticeLMatrix,
      Matrix.of_apply, Int.cast_neg, Int.cast_natCast, ZMod.natCast_zmod_val]
    rw [Finset.sum_eq_single j]
    · simp
    · intro r _ hr; simp [hr]
    · intro habs; exact absurd (Finset.mem_univ j) habs
  have hcov := qaryLattice_covolume Φ hsurj
  simpa [Fintype.card_fin] using hcov

/-- The lattice `L(t₂, ..., t_k)` contains `(1, t₂, ..., t_k)` for any integer lifts of `t_j`;
when each lift satisfies `|t_j| = 1` (e.g., `t_j = ±1`), its squared Euclidean norm is `k`
(`main.tex:412`). -/
theorem basicVector_memLatticeL {k' q : ℕ} (t : Fin k' → ℤ) :
    let v : Fin (k' + 1) → ℤ := Fin.cases 1 t
    MemLatticeL (fun j ↦ (t j : ZMod q)) v ∧
      ((∀ j, |t j| = 1) → v ⬝ᵥ v = (k' + 1 : ℤ)) := by
  intro v
  constructor
  · rw [memLatticeL_iff]
    intro j
    simp [v]
  · intro hpm
    simp only [dotProduct, Fin.sum_univ_succ, v, Fin.cases_zero, Fin.cases_succ, one_mul]
    have hsq : ∀ j : Fin k', t j * t j = 1 := by
      intro j
      have : t j ^ 2 = 1 := by rw [← sq_abs, hpm j, one_pow]
      nlinarith
    simp [hsq]
    ring

/-- **Lemma 1** (``, `main.tex:413-423`):
Let `v = (v₁, ..., v_k)` be a nonzero vector in `L(t₂, ..., t_k)` with `gcd(v₁, ..., v_k) = 1`
and `|v_i| < √(q/2)` for all `i`, and let `w = (w₁, ..., w_k) ∈ L(t₂, ..., t_k)` satisfy
`|w_i| < √(q/2)` for all `i`. Then `w = a · v` for an integer `a ∈ ℤ`. -/
theorem lemma_lattice_1 {k' q : ℕ} (hq : 0 < q) (t : Fin k' → ZMod q)
    {v w : Fin (k' + 1) → ℤ}
    (hv_mem : MemLatticeL t v) (hw_mem : MemLatticeL t w)
    (hv_ne : v ≠ 0)
    (hv_gcd : Finset.univ.gcd (fun i : Fin (k' + 1) ↦ (v i).natAbs) = 1)
    (hv_bound : ∀ i, (|v i| : ℝ) < Real.sqrt ((q : ℝ) / 2))
    (hw_bound : ∀ i, (|w i| : ℝ) < Real.sqrt ((q : ℝ) / 2)) :
    ∃ a : ℤ, w = a • v := by
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hq2_nonneg : (0 : ℝ) ≤ (q : ℝ) / 2 := by positivity
  -- Helper: any integer divisible by `q` with `|z| < q` is `0`.
  have int_eq_zero_of_dvd_of_abs_lt : ∀ z : ℤ, ((z : ZMod q) = 0) → |(z : ℝ)| < q → z = 0 := by
    intro z hzmod hzlt
    have hdvd : (q : ℤ) ∣ z := (ZMod.intCast_zmod_eq_zero_iff_dvd z q).mp hzmod
    obtain ⟨m, rfl⟩ := hdvd
    by_contra hne
    have hm : m ≠ 0 := fun hm0 ↦ hne (by simp [hm0])
    have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by
      have : (1 : ℤ) ≤ |m| := Int.one_le_abs hm
      exact_mod_cast this
    have hmul : (q : ℝ) ≤ |(((q : ℤ) * m : ℤ) : ℝ)| := by
      push_cast
      rw [abs_mul, abs_of_pos hqR]
      nlinarith
    linarith
  -- Step 1: `v 0 ≠ 0` (otherwise `|v_i| < √(q/2) < q` forces all `v_i = 0`, contradicting `v ≠ 0`).
  have hv0_ne : v 0 ≠ 0 := by
    intro hv0
    apply hv_ne
    ext i
    cases i using Fin.cases with
    | zero => exact hv0
    | succ j =>
      have hmod : (v j.succ : ZMod q) = 0 := by
        rw [(memLatticeL_iff t v).mp hv_mem j, hv0, Int.cast_zero, mul_zero]
      have habs_lt : |(v j.succ : ℝ)| < q := by
        have hlt : |(v j.succ : ℝ)| < Real.sqrt ((q : ℝ) / 2) := by
          simpa [Int.cast_abs] using hv_bound j.succ
        have hsqrt_le : Real.sqrt ((q : ℝ) / 2) ≤ (q : ℝ) := by
          rw [Real.sqrt_le_left hqR.le]
          have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
          nlinarith
        linarith
      exact int_eq_zero_of_dvd_of_abs_lt (v j.succ) hmod habs_lt
  -- Step 2: `v 0 * w i = v i * w 0` for all `i : Fin (k' + 1)`.
  have hcross : ∀ i : Fin (k' + 1), v 0 * w i = v i * w 0 := by
    intro i
    cases i using Fin.cases with
    | zero => ring
    | succ j =>
      have hmod : ((v 0 * w j.succ - v j.succ * w 0 : ℤ) : ZMod q) = 0 := by
        push_cast
        rw [(memLatticeL_iff t v).mp hv_mem j, (memLatticeL_iff t w).mp hw_mem j]
        ring
      have habs_lt : |((v 0 * w j.succ - v j.succ * w 0 : ℤ) : ℝ)| < q := by
        have h1 : |(v 0 : ℝ)| < Real.sqrt ((q : ℝ) / 2) := by
          simpa [Int.cast_abs] using hv_bound 0
        have h2 : |(w j.succ : ℝ)| < Real.sqrt ((q : ℝ) / 2) := by
          simpa [Int.cast_abs] using hw_bound j.succ
        have h3 : |(v j.succ : ℝ)| < Real.sqrt ((q : ℝ) / 2) := by
          simpa [Int.cast_abs] using hv_bound j.succ
        have h4 : |(w 0 : ℝ)| < Real.sqrt ((q : ℝ) / 2) := by
          simpa [Int.cast_abs] using hw_bound 0
        have hprod1 : |(v 0 : ℝ)| * |(w j.succ : ℝ)| < (q : ℝ) / 2 := by
          have := mul_lt_mul'' h1 h2 (by positivity) (by positivity)
          rwa [Real.mul_self_sqrt hq2_nonneg] at this
        have hprod2 : |(v j.succ : ℝ)| * |(w 0 : ℝ)| < (q : ℝ) / 2 := by
          have := mul_lt_mul'' h3 h4 (by positivity) (by positivity)
          rwa [Real.mul_self_sqrt hq2_nonneg] at this
        have htri : |((v 0 * w j.succ - v j.succ * w 0 : ℤ) : ℝ)| ≤
            |(v 0 : ℝ)| * |(w j.succ : ℝ)| + |(v j.succ : ℝ)| * |(w 0 : ℝ)| := by
          push_cast
          calc
            |(v 0 : ℝ) * (w j.succ : ℝ) - (v j.succ : ℝ) * (w 0 : ℝ)|
                ≤ |(v 0 : ℝ) * (w j.succ : ℝ)| + |(v j.succ : ℝ) * (w 0 : ℝ)| := abs_sub _ _
            _ = |(v 0 : ℝ)| * |(w j.succ : ℝ)| + |(v j.succ : ℝ)| * |(w 0 : ℝ)| := by
              rw [abs_mul, abs_mul]
        linarith
      exact sub_eq_zero.mp (int_eq_zero_of_dvd_of_abs_lt _ hmod habs_lt)
  -- Step 3: Since `gcd(v_0, ..., v_{k'}) = 1` and `v_0 ∣ v_i * w_0` for all `i`, `v_0 ∣ w_0`.
  have hv0_dvd : v 0 ∣ w 0 := by
    have hdvd_nat : (v 0).natAbs ∣ (w 0).natAbs := by
      have hdvd_all : ∀ i ∈ (Finset.univ : Finset (Fin (k' + 1))),
          (v 0).natAbs ∣ (v i).natAbs * (w 0).natAbs := by
        intro i _
        have hdi : v 0 ∣ v i * w 0 := ⟨w i, (hcross i).symm⟩
        simpa [Int.natAbs_mul] using Int.natAbs_dvd_natAbs.mpr hdi
      have hdvd_gcd : (v 0).natAbs ∣
          Finset.univ.gcd (fun i : Fin (k' + 1) ↦ (v i).natAbs * (w 0).natAbs) :=
        Finset.dvd_gcd hdvd_all
      rw [Finset.gcd_mul_right, hv_gcd, one_mul, normalize_eq] at hdvd_gcd
      exact hdvd_gcd
    exact Int.natAbs_dvd_natAbs.mp hdvd_nat
  -- Step 4: Set `a = w 0 / v 0`; cancelling `v 0 ≠ 0` gives `w = a • v`.
  obtain ⟨a, ha⟩ := hv0_dvd
  refine ⟨a, ?_⟩
  ext i
  have hmul : v 0 * w i = v 0 * (a * v i) := by
    calc
      v 0 * w i = v i * w 0 := hcross i
      _ = v i * (v 0 * a) := by rw [ha]
      _ = v 0 * (a * v i) := by ring
  simpa [Pi.smul_apply, smul_eq_mul] using mul_left_cancel₀ hv0_ne hmul

/-- Corollary of Lemma 1 (`main.tex:424-427`): if `C̄ = (C₁, ..., C_k)` satisfies
`C̄ Ī ≡ 0 (mod q)` with every entry `< √(q/2)` in absolute value, and `v ∈ L(t₂, ..., t_k)` is a
primitive short vector, then there exists a single vector `a : ι → ℤ` such that `C_r = v_r • a`
for every `r = 1, ..., k` (so all blocks `C₁, ..., C_k` are collinear). Moreover, if `|v_r| = 1`
and `|a_i| = 1` for all `r, i`, then `‖C̄‖² = k · |ι|` (which equals `k² n` when `|ι| = kn`). -/
theorem short_barC_collinear {ι : Type*} [Fintype ι] [DecidableEq ι] {k' q : ℕ} (hq : 0 < q)
    (t : Fin k' → ZMod q)
    {v : Fin (k' + 1) → ℤ}
    (hv_mem : MemLatticeL t v) (hv_ne : v ≠ 0)
    (hv_gcd : Finset.univ.gcd (fun r : Fin (k' + 1) ↦ (v r).natAbs) = 1)
    (hv_bound : ∀ r, (|v r| : ℝ) < Real.sqrt ((q : ℝ) / 2))
    {c : Fin (k' + 1) × ι → ℤ}
    (hc_ker : (fun p ↦ (c p : ZMod q)) ᵥ* eqKeyBarI t = 0)
    (hc_bound : ∀ p, (|c p| : ℝ) < Real.sqrt ((q : ℝ) / 2)) :
    ∃ a : ι → ℤ,
      (∀ r i, c (r, i) = v r * a i) ∧
      ((∀ r, |v r| = 1) → (∀ i, |a i| = 1) → c ⬝ᵥ c = ((k' + 1) * Fintype.card ι : ℤ)) := by
  have hmem := (barC_mul_barI_iff_memLatticeL t c).mp hc_ker
  have hex : ∀ i : ι, ∃ a_i : ℤ, (fun r ↦ c (r, i)) = a_i • v := fun i ↦
    lemma_lattice_1 hq t hv_mem (hmem i) hv_ne hv_gcd hv_bound (fun r ↦ hc_bound (r, i))
  choose a ha using hex
  refine ⟨a, ?_, ?_⟩
  · intro r i
    have hri := congrFun (ha i) r
    simpa [Pi.smul_apply, smul_eq_mul, mul_comm] using hri
  · intro hv1 ha1
    have hsq : ∀ p : Fin (k' + 1) × ι, c p * c p = 1 := by
      rintro ⟨r, i⟩
      have hri : c (r, i) = v r * a i := by
        have := congrFun (ha i) r
        simpa [Pi.smul_apply, smul_eq_mul, mul_comm] using this
      rw [hri]
      have hvr : v r ^ 2 = 1 := by rw [← sq_abs, hv1 r, one_pow]
      have hai : a i ^ 2 = 1 := by rw [← sq_abs, ha1 i, one_pow]
      nlinarith
    simp only [dotProduct, hsq, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    push_cast
    rfl

/-- Concrete non-vacuity witness for Lemma 1 (``): with `q = 17`, `k = 3`,
`t = (1, -1)`, `v = (1, 1, -1)` and `w = (2, 2, -2)` satisfy all hypotheses simultaneously
(`|v_i| ≤ 1 < √(17/2)`, `|w_i| ≤ 2 < √(17/2)`, `gcd(v) = 1`), and `w = 2 • v`. -/
theorem lemma_lattice_1_nonvacuous :
    let t : Fin 2 → ZMod 17 := ![1, -1]
    let v : Fin 3 → ℤ := ![1, 1, -1]
    let w : Fin 3 → ℤ := ![2, 2, -2]
    MemLatticeL t v ∧ MemLatticeL t w ∧ v ≠ 0 ∧
      Finset.univ.gcd (fun i : Fin 3 ↦ (v i).natAbs) = 1 ∧
      (∀ i, (|v i| : ℝ) < Real.sqrt ((17 : ℝ) / 2)) ∧
      (∀ i, (|w i| : ℝ) < Real.sqrt ((17 : ℝ) / 2)) ∧
      w = (2 : ℤ) • v := by
  intro t v w
  have hv_mem : MemLatticeL t v := by
    rw [memLatticeL_iff]
    intro j
    fin_cases j <;> simp [t, v]
  have hw_mem : MemLatticeL t w := by
    rw [memLatticeL_iff]
    intro j
    fin_cases j <;> simp [t, w]
  have hv_ne : v ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    simp [v] at h0
  have hv_gcd : Finset.univ.gcd (fun i : Fin 3 ↦ (v i).natAbs) = 1 := by decide
  have h2lt : (2 : ℝ) < Real.sqrt ((17 : ℝ) / 2) := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have h2lt' : (2 : ℝ) < Real.sqrt 17 / Real.sqrt 2 := by
    rwa [Real.sqrt_div (by norm_num)] at h2lt
  have hv_bound : ∀ i : Fin 3, (|v i| : ℝ) < Real.sqrt ((17 : ℝ) / 2) := by
    intro i
    fin_cases i <;> simp [v] <;> linarith
  have hw_bound : ∀ i : Fin 3, (|w i| : ℝ) < Real.sqrt ((17 : ℝ) / 2) := by
    intro i
    fin_cases i <;> simp [w] <;> linarith
  have hw_eq : w = (2 : ℤ) • v := by
    ext i
    fin_cases i <;> simp [v, w]
  exact ⟨hv_mem, hw_mem, hv_ne, hv_gcd, hv_bound, hw_bound, hw_eq⟩

end Papers.arxiv_2103_01147

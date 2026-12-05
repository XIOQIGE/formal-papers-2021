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

public import Mathlib.Data.Fintype.Pi
public import Mathlib.LinearAlgebra.Dual.Basis
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Coalgebra.GroupLike
public import TauCeti.Algebra.HopfAlgebra.FiniteDual.Basic
public import Papers.arxiv_2107_08340.QCycleCoalgebra
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Data.Nat.Choose.Basic

/-!
# Morphisms of the Dual of the Truncated Polynomial Algebra

Formalizes the dual coalgebra $C = (K[y]/\langle y^n\rangle)^*$ on the canonical carriers
`AdjoinRoot ((Polynomial.X : Polynomial K) ^ n)` and `TauCeti.ConvolutionDual`, its dual basis
$\{x_0, \dots, x_{n-1}\}$, structure constants $\mathfrak{p}_{ij}^k$, coalgebra-morphism criteria,
group-like elements, filtration bounds, regularity characterization, and diagonal formulas
(`arXiv:2107.08340v1`, Subsection 1.1, lines 310–465).

## Source correspondence

* `main.tex` (`arXiv:2107.08340v1`, Subsection 1.1, lines 310–465):
  * ``: `isCoalgHom_iff_structCoeff`, `coalgHomOfStructCoeff`
  * ``: `isGroupLikeElem_dual_iff`, `isGroupLikeElem_tensor_iff`,
    `structCoeff_zero_zero`
  * ``: `structCoeff_eq_zero_of_add_lt`
  * ``, ``, ``,
    ``: `structCoeff_comul_filtered`, `structCoeff_eq_sum_prod`,
    `structCoeff_add_diag`
  * ``: `structCoeff_one_zero_or_zero_one_eq_zero`
  * ``, ``:
    `bijective_galoisMapP_iff_structCoeff_ne_zero`, `isRegularQMagmaCoalgebra_iff_structCoeff`,
    `structCoeff_zero_one_one_eq_zero`, `structCoeff_diag_zero`,
    `structCoeff_add_eq_zero_of_pos`
  * ``: `structCoeff_eq_zero_of_lt`
  * ``: `structCoeff_one_diag`
  * ``: `regularQMagma_summary`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2107_08340

open scoped TensorProduct Coalgebra

/-! ### 1. Truncated Polynomial Algebra, Dual Coalgebra, and Dual Basis -/

section TruncPolyCarrier

/-- The truncated polynomial algebra $K[y]/\langle y^n\rangle$ realized as `AdjoinRoot (X ^ n)`. -/
abbrev TruncPolyAlg (K : Type*) [Field K] (n : ℕ) : Type _ :=
  AdjoinRoot ((Polynomial.X : Polynomial K) ^ n)

/-- Finiteness of `TruncPolyAlg K n` as a $K$-vector space, scoped to this paper's namespace. -/
scoped instance instFiniteTruncPolyAlg (K : Type*) [Field K] (n : ℕ) :
    Module.Finite K (TruncPolyAlg K n) :=
  (Polynomial.monic_X_pow (R := K) n).finite_adjoinRoot

/-- The dual coalgebra $(K[y]/\langle y^n\rangle)^*$ realized via `TauCeti.ConvolutionDual`. -/
abbrev TruncPolyDual (K : Type*) [Field K] (n : ℕ) : Type _ :=
  TauCeti.ConvolutionDual K (TruncPolyAlg K n)

/-- Power basis $\{1, y, \dots, y^{n-1}\}$ of `TruncPolyAlg K n`. -/
noncomputable def truncPolyAlgBasis (K : Type*) [Field K] (n : ℕ) :
    Module.Basis (Fin n) K (TruncPolyAlg K n) :=
  (AdjoinRoot.powerBasis' (Polynomial.monic_X_pow (R := K) n)).basis.reindex
    (finCongr (Polynomial.natDegree_X_pow n))

theorem truncPolyAlgBasis_apply {K : Type*} [Field K] {n : ℕ} (i : Fin n) :
    truncPolyAlgBasis K n i =
      (AdjoinRoot.root ((Polynomial.X : Polynomial K) ^ n)) ^ (i : ℕ) := by
  simp only [truncPolyAlgBasis, Module.Basis.coe_reindex, Function.comp_apply,
    PowerBasis.coe_basis, AdjoinRoot.powerBasis'_gen]
  rfl

private lemma root_pow_eq_zero (K : Type*) [Field K] (n : ℕ) :
    (AdjoinRoot.root ((Polynomial.X : Polynomial K) ^ n)) ^ n = 0 := by
  rw [← AdjoinRoot.mk_X, ← map_pow, AdjoinRoot.mk_self]

theorem truncPolyAlgBasis_mul_of_lt {K : Type*} [Field K] {n : ℕ} (i j : Fin n)
    (h : i.1 + j.1 < n) :
    truncPolyAlgBasis K n i * truncPolyAlgBasis K n j = truncPolyAlgBasis K n ⟨i.1 + j.1, h⟩ := by
  simp [truncPolyAlgBasis_apply, ← pow_add]

theorem truncPolyAlgBasis_mul_of_ge {K : Type*} [Field K] {n : ℕ} (i j : Fin n)
    (h : n ≤ i.1 + j.1) : truncPolyAlgBasis K n i * truncPolyAlgBasis K n j = 0 := by
  rw [truncPolyAlgBasis_apply, truncPolyAlgBasis_apply, ← pow_add,
    show i.1 + j.1 = n + (i.1 + j.1 - n) by omega, pow_add, root_pow_eq_zero, zero_mul]

/-- Dual basis $\{x_0, \dots, x_{n-1}\}$ of `TruncPolyDual K n`. -/
noncomputable def truncPolyDualBasis (K : Type*) [Field K] (n : ℕ) :
    Module.Basis (Fin n) K (TruncPolyDual K n) :=
  (truncPolyAlgBasis K n).dualBasis.map
    (WithConv.linearEquiv K (Module.Dual K (TruncPolyAlg K n))).symm

theorem truncPolyDualBasis_ofConv_apply {K : Type*} [Field K] {n : ℕ} (i j : Fin n) :
    (truncPolyDualBasis K n i).ofConv (truncPolyAlgBasis K n j) = if j = i then 1 else 0 := by
  simp [truncPolyDualBasis, Finsupp.single_apply]

theorem truncPolyDualBasis_repr {K : Type*} [Field K] {n : ℕ} (φ : TruncPolyDual K n) (i : Fin n) :
    (truncPolyDualBasis K n).repr φ i = φ.ofConv (truncPolyAlgBasis K n i) := by
  simp [truncPolyDualBasis, Module.Basis.dualBasis_repr]

/-- The $i$-th dual basis vector $x_i \in C$ for $i < n$, extended by $0$ for $i \ge n$. -/
noncomputable def dualElem {K : Type*} [Field K] (n i : ℕ) : TruncPolyDual K n :=
  if hi : i < n then truncPolyDualBasis K n ⟨i, hi⟩ else 0

theorem dualElem_def {K : Type*} [Field K] (n i : ℕ) :
    dualElem (K := K) n i = if hi : i < n then truncPolyDualBasis K n ⟨i, hi⟩ else 0 := by rfl

@[simp, grind =] theorem dualElem_of_lt {K : Type*} [Field K] {n i : ℕ} (hi : i < n) :
    dualElem (K := K) n i = truncPolyDualBasis K n ⟨i, hi⟩ := by simp [dualElem_def, hi]

@[simp, grind =] theorem dualElem_of_ge {K : Type*} [Field K] {n i : ℕ} (hi : n ≤ i) :
    dualElem (K := K) n i = 0 := by simp [dualElem_def, Nat.not_lt.mpr hi]

theorem dualElem_ofConv_basis {K : Type*} [Field K] {n : ℕ} (i : ℕ) (j : Fin n) :
    (dualElem (K := K) n i).ofConv (truncPolyAlgBasis K n j) = if j.1 = i then 1 else 0 := by
  by_cases hi : i < n
  · rw [dualElem_of_lt hi, truncPolyDualBasis_ofConv_apply]
    split_ifs with h1 h2 h2 <;>
      first | rfl | exact absurd (Fin.ext h2) h1 | exact absurd (congrArg Fin.val h1) h2
  · rw [dualElem_of_ge (Nat.le_of_not_lt hi), WithConv.ofConv_zero, LinearMap.zero_apply]
    exact (ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ j.2) hi).symm

theorem repr_dualElem {K : Type*} [Field K] {n : ℕ} (i : ℕ) (j : Fin n) :
    (truncPolyDualBasis K n).repr (dualElem (K := K) n i) j = if j.1 = i then 1 else 0 := by
  rw [truncPolyDualBasis_repr, dualElem_ofConv_basis]

theorem counit_dualElem {K : Type*} [Field K] {n i : ℕ} (hi : i < n) :
    Coalgebra.counit (R := K) (dualElem (K := K) n i) = if i = 0 then 1 else 0 := by
  rw [TauCeti.ConvolutionDual.counit_apply,
    show (1 : TruncPolyAlg K n) = truncPolyAlgBasis K n ⟨0, Nat.zero_lt_of_lt hi⟩ by
      simp [truncPolyAlgBasis_apply],
    dualElem_ofConv_basis]
  simp only [eq_comm]

theorem counit_dualElem_zero {K : Type*} [Field K] {n : ℕ} (hn : 1 ≤ n) :
    Coalgebra.counit (R := K) (dualElem (K := K) n 0) = 1 := by
  simpa using counit_dualElem (K := K) (n := n) (i := 0) hn

theorem counit_dualElem_of_ne_zero {K : Type*} [Field K] {n i : ℕ} (hi : i ≠ 0) :
    Coalgebra.counit (R := K) (dualElem (K := K) n i) = 0 := by
  by_cases hlt : i < n
  · simp [counit_dualElem hlt, hi]
  · simp [dualElem_of_ge (Nat.le_of_not_lt hlt)]

private lemma repr_sum_apply {K ι α M : Type*} [Semiring K] [AddCommMonoid M] [Module K M]
    (b : Module.Basis ι K M) (s : Finset α) (f : α → M) (i : ι) :
    b.repr (∑ x ∈ s, f x) i = ∑ x ∈ s, b.repr (f x) i :=
  map_sum (b.coord i) f s

private lemma sum_antidiagonal_delta {K : Type*} [Semiring K] (i r s : ℕ) :
    (∑ ab ∈ Finset.antidiagonal i, (if r = ab.1 then (1 : K) else 0) *
      (if s = ab.2 then (1 : K) else 0)) = if r + s = i then 1 else 0 := by
  by_cases hrs : r + s = i
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hrs h, Finset.sum_eq_single (r, s)]
    · simp
    · intro ab _ hne; split_ifs with h1 h2 <;> simp_all [Prod.ext_iff]
    · intro hm; exact absurd (Finset.mem_antidiagonal.mpr hrs) hm
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hrs, Finset.sum_eq_zero]
    intro ab hab; split_ifs with h1 h2
    · exact absurd (by rw [h1, h2]; exact Finset.mem_antidiagonal.mp hab) hrs
    · simp
    · simp
    · simp

theorem comul_dualElem {K : Type*} [Field K] {n i : ℕ} (hi : i < n) :
    Coalgebra.comul (R := K) (dualElem (K := K) n i) =
      ∑ ab ∈ Finset.antidiagonal i, dualElem (K := K) n ab.1 ⊗ₜ[K] dualElem n ab.2 := by
  apply (TauCeti.ConvolutionDual.dualDistribEquiv K (TruncPolyAlg K n)).injective
  apply ((truncPolyAlgBasis K n).tensorProduct (truncPolyAlgBasis K n)).ext
  rintro ⟨r, s⟩
  simp only [Module.Basis.tensorProduct_apply, TauCeti.ConvolutionDual.dualDistribEquiv_comul_apply,
    map_sum, LinearMap.sum_apply, TauCeti.ConvolutionDual.dualDistribEquiv_tmul_apply,
    dualElem_ofConv_basis, sum_antidiagonal_delta]
  by_cases hrs : r.1 + s.1 < n
  · rw [truncPolyAlgBasis_mul_of_lt r s hrs, dualElem_ofConv_basis]
  · rw [truncPolyAlgBasis_mul_of_ge r s (Nat.le_of_not_lt hrs), map_zero]
    exact (ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ hi) hrs).symm

/-- Explicit Sweedler representation of $\Delta(x_i) = \sum_{a+b=i} x_a \otimes x_b$. -/
noncomputable def dualElemRepr {K : Type*} [Field K] {n i : ℕ} (hi : i < n) :
    Coalgebra.Repr K (dualElem (K := K) n i) (ℕ × ℕ) where
  index := Finset.antidiagonal i
  left ab := dualElem n ab.1
  right ab := dualElem n ab.2
  eq := (comul_dualElem hi).symm

@[simp] theorem dualElemRepr_index {K : Type*} [Field K] {n i : ℕ} (hi : i < n) :
    (dualElemRepr (K := K) hi).index = Finset.antidiagonal i := by rfl

@[simp] theorem dualElemRepr_left {K : Type*} [Field K] {n i : ℕ} (hi : i < n) (ab : ℕ × ℕ) :
    (dualElemRepr (K := K) hi).left ab = dualElem n ab.1 := by rfl

@[simp] theorem dualElemRepr_right {K : Type*} [Field K] {n i : ℕ} (hi : i < n) (ab : ℕ × ℕ) :
    (dualElemRepr (K := K) hi).right ab = dualElem n ab.2 := by rfl

private lemma repr_comul_apply {K : Type*} [Field K] {n : ℕ} (a : TruncPolyDual K n) (l h : Fin n) :
    ((truncPolyDualBasis K n).tensorProduct (truncPolyDualBasis K n)).repr
        (Coalgebra.comul (R := K) a) (l, h) =
      if hlh : l.1 + h.1 < n then (truncPolyDualBasis K n).repr a ⟨l.1 + h.1, hlh⟩ else 0 := by
  let b := truncPolyDualBasis K n; let b₂ := b.tensorProduct b
  conv_lhs => rw [← b.sum_repr a]
  rw [map_sum, repr_sum_apply]
  have hterm : ∀ k : Fin n, b₂.repr (Coalgebra.comul (R := K) (b.repr a k • b k)) (l, h) =
      if l.1 + h.1 = k.1 then b.repr a k else 0 := fun k ↦ by
    rw [map_smul, ← dualElem_of_lt k.2, comul_dualElem k.2, map_smul, Finsupp.smul_apply,
      repr_sum_apply]
    simp only [b₂, b, Module.Basis.tensorProduct_repr_tmul_apply, repr_dualElem, smul_eq_mul,
      mul_comm (if h.1 = _ then (1 : K) else 0), sum_antidiagonal_delta]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl fun k _ ↦ hterm k]
  by_cases hlt : l.1 + h.1 < n
  · simp only [hlt, ↓reduceDIte]
    rw [Finset.sum_eq_single ⟨l.1 + h.1, hlt⟩]
    · simp [b]
    · intro k _ hk; exact ite_eq_right_iff.mpr fun heq ↦ absurd (Fin.ext heq.symm) hk
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · simp only [hlt, ↓reduceDIte]
    exact Finset.sum_eq_zero fun k _ ↦ ite_eq_right_iff.mpr fun heq ↦ absurd (heq ▸ k.2) hlt

private lemma counit_eq_repr_zero {K : Type*} [Field K] {n : ℕ} (hn : 1 ≤ n)
    (a : TruncPolyDual K n) :
    Coalgebra.counit (R := K) a = (truncPolyDualBasis K n).repr a ⟨0, hn⟩ := by
  let b := truncPolyDualBasis K n
  conv_lhs => rw [← b.sum_repr a]
  rw [map_sum, Finset.sum_eq_single ⟨0, hn⟩]
  · rw [map_smul, ← dualElem_of_lt hn, counit_dualElem_zero hn, smul_eq_mul, mul_one]
  · intro k _ hk
    rw [map_smul, ← dualElem_of_lt k.2, counit_dualElem_of_ne_zero (fun h ↦ hk (Fin.ext h)),
      smul_zero]
  · intro hm; exact absurd (Finset.mem_univ _) hm

end TruncPolyCarrier

/-! ### 2. Structure Constants and Coalgebra Morphism Criterion -/

section StructureConstants

variable {K : Type*} [Field K] {n : ℕ}

/-- Structure constant $m_{ij}^k$ of a linear map $m : C \otimes_K C \to C$ in the dual basis,
extended by $0$ whenever $i \ge n$, $j \ge n$, or $k \ge n$. -/
noncomputable def structCoeff
    (m : TruncPolyDual K n ⊗[K] TruncPolyDual K n →ₗ[K] TruncPolyDual K n) (i j k : ℕ) : K :=
  if hk : k < n then
    (truncPolyDualBasis K n).repr (m (dualElem n i ⊗ₜ[K] dualElem n j)) ⟨k, hk⟩
  else 0

theorem structCoeff_def
    (m : TruncPolyDual K n ⊗[K] TruncPolyDual K n →ₗ[K] TruncPolyDual K n) (i j k : ℕ) :
    structCoeff m i j k =
      if hk : k < n then
        (truncPolyDualBasis K n).repr (m (dualElem n i ⊗ₜ[K] dualElem n j)) ⟨k, hk⟩
      else 0 := by rfl

theorem structCoeff_eq_repr
    (m : TruncPolyDual K n ⊗[K] TruncPolyDual K n →ₗ[K] TruncPolyDual K n)
    {i j k : ℕ} (hk : k < n) :
    structCoeff m i j k =
      (truncPolyDualBasis K n).repr (m (dualElem n i ⊗ₜ[K] dualElem n j)) ⟨k, hk⟩ := by
  simp [structCoeff_def, hk]

@[simp, grind =] theorem structCoeff_of_ge
    (m : TruncPolyDual K n ⊗[K] TruncPolyDual K n →ₗ[K] TruncPolyDual K n)
    {i j k : ℕ} (hk : n ≤ k) : structCoeff m i j k = 0 := by
  simp [structCoeff_def, Nat.not_lt.mpr hk]

theorem structCoeff_of_left_ge
    (m : TruncPolyDual K n ⊗[K] TruncPolyDual K n →ₗ[K] TruncPolyDual K n)
    {i j k : ℕ} (hi : n ≤ i) : structCoeff m i j k = 0 := by
  by_cases hk : k < n <;> simp [structCoeff_def, hk, dualElem_of_ge hi]

theorem structCoeff_of_right_ge
    (m : TruncPolyDual K n ⊗[K] TruncPolyDual K n →ₗ[K] TruncPolyDual K n)
    {i j k : ℕ} (hj : n ≤ j) : structCoeff m i j k = 0 := by
  by_cases hk : k < n <;> simp [structCoeff_def, hk, dualElem_of_ge hj]

theorem apply_dualElem_tmul
    (m : TruncPolyDual K n ⊗[K] TruncPolyDual K n →ₗ[K] TruncPolyDual K n) (i j : ℕ) :
    m (dualElem n i ⊗ₜ[K] dualElem n j) =
      ∑ k ∈ Finset.range n, structCoeff m i j k • dualElem n k := by
  conv_lhs => rw [← (truncPolyDualBasis K n).sum_repr (m (dualElem n i ⊗ₜ[K] dualElem n j))]
  rw [← Fin.sum_univ_eq_sum_range (fun k ↦ structCoeff m i j k • dualElem n k)]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [structCoeff_eq_repr m k.2, dualElem_of_lt k.2]

theorem linearMap_ext_structCoeff
    {m₁ m₂ : TruncPolyDual K n ⊗[K] TruncPolyDual K n →ₗ[K] TruncPolyDual K n}
    (h : ∀ i < n, ∀ j < n, ∀ k < n, structCoeff m₁ i j k = structCoeff m₂ i j k) : m₁ = m₂ := by
  apply ((truncPolyDualBasis K n).tensorProduct (truncPolyDualBasis K n)).ext; rintro ⟨i, j⟩
  simp only [Module.Basis.tensorProduct_apply, ← dualElem_of_lt i.2, ← dualElem_of_lt j.2,
    apply_dualElem_tmul]
  exact Finset.sum_congr rfl fun k hk ↦ by rw [h i.1 i.2 j.1 j.2 k (Finset.mem_range.mp hk)]

theorem coalgHom_ext_structCoeff
    {p₁ p₂ : TruncPolyDual K n ⊗[K] TruncPolyDual K n →ₗc[K] TruncPolyDual K n}
    (h : ∀ i < n, ∀ j < n, ∀ k < n,
      structCoeff p₁.toLinearMap i j k = structCoeff p₂.toLinearMap i j k) : p₁ = p₂ :=
  CoalgHom.linearMapOfClass_injective (linearMap_ext_structCoeff h)

/-- Construct the linear map $C \otimes_K C \to C$ with prescribed structure constants on $< n$. -/
noncomputable def linearMapOfStructCoeff (n : ℕ) (c : ℕ → ℕ → ℕ → K) :
    TruncPolyDual K n ⊗[K] TruncPolyDual K n →ₗ[K] TruncPolyDual K n :=
  ((truncPolyDualBasis K n).tensorProduct (truncPolyDualBasis K n)).constr K fun ij ↦
    ∑ k ∈ Finset.range n, c ij.1.1 ij.2.1 k • dualElem n k

theorem linearMapOfStructCoeff_dualElem (c : ℕ → ℕ → ℕ → K) {i j : ℕ} (hi : i < n) (hj : j < n) :
    linearMapOfStructCoeff n c (dualElem n i ⊗ₜ[K] dualElem n j) =
      ∑ k ∈ Finset.range n, c i j k • dualElem n k := by
  rw [dualElem_of_lt hi, dualElem_of_lt hj, ← Module.Basis.tensorProduct_apply]
  exact ((truncPolyDualBasis K n).tensorProduct (truncPolyDualBasis K n)).constr_basis K _ _

@[simp, grind =] theorem structCoeff_linearMapOfStructCoeff (c : ℕ → ℕ → ℕ → K)
    {i j k : ℕ} (hi : i < n) (hj : j < n) (hk : k < n) :
    structCoeff (linearMapOfStructCoeff n c) i j k = c i j k := by
  rw [structCoeff_eq_repr _ hk, linearMapOfStructCoeff_dualElem c hi hj, repr_sum_apply,
    Finset.sum_eq_single k]
  · simp [repr_dualElem]
  · intro r _ hr; simp [repr_dualElem, hr.symm]
  · intro hm; exact absurd (Finset.mem_range.mpr hk) hm

private lemma tensorBasis_repr_map_comul_apply
    (m : TruncPolyDual K n ⊗[K] TruncPolyDual K n →ₗ[K] TruncPolyDual K n)
    {i j : ℕ} (hi : i < n) (hj : j < n) (l h : Fin n) :
    ((truncPolyDualBasis K n).tensorProduct (truncPolyDualBasis K n)).repr
        (TensorProduct.map m m (Coalgebra.comul (R := K) (dualElem n i ⊗ₜ[K] dualElem n j)))
        (l, h) =
      ∑ ab ∈ Finset.antidiagonal i, ∑ cd ∈ Finset.antidiagonal j,
        structCoeff m ab.1 cd.1 l.1 * structCoeff m ab.2 cd.2 h.1 := by
  rw [TensorProduct.comul_tmul, comul_dualElem hi, comul_dualElem hj]
  change ((truncPolyDualBasis K n).tensorProduct (truncPolyDualBasis K n)).coord (l, h) _ = _
  simp only [TensorProduct.sum_tmul, TensorProduct.tmul_sum, map_sum,
    TensorProduct.AlgebraTensorModule.tensorTensorTensorComm_tmul, TensorProduct.map_tmul,
    Module.Basis.coord_apply, Module.Basis.tensorProduct_repr_tmul_apply, smul_eq_mul,
    ← structCoeff_eq_repr m l.2, ← structCoeff_eq_repr m h.2]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun ab _ ↦ Finset.sum_congr rfl fun cd _ ↦ mul_comm _ _

private lemma counit_comp_iff_structCoeff
    (m : TruncPolyDual K n ⊗[K] TruncPolyDual K n →ₗ[K] TruncPolyDual K n) :
    Coalgebra.counit (R := K) ∘ₗ m = Coalgebra.counit (R := K) ↔
      ∀ i < n, ∀ j < n, structCoeff m i j 0 = if i + j = 0 then 1 else 0 := by
  let b₂ := (truncPolyDualBasis K n).tensorProduct (truncPolyDualBasis K n)
  have hpt : ∀ i (hi : i < n) j (hj : j < n),
      Coalgebra.counit (R := K) (m (dualElem n i ⊗ₜ[K] dualElem n j)) =
        Coalgebra.counit (R := K) (dualElem (K := K) n i ⊗ₜ[K] dualElem (K := K) n j) ↔
      structCoeff m i j 0 = if i + j = 0 then 1 else 0 := fun i hi j hj ↦ by
    rw [counit_eq_repr_zero (Nat.zero_lt_of_lt hi) (m _),
      ← structCoeff_eq_repr m (Nat.zero_lt_of_lt hi), TensorProduct.counit_tmul,
      counit_dualElem hi, counit_dualElem hj]
    rw [smul_eq_mul]
    have hmul : (if j = 0 then (1 : K) else 0) * (if i = 0 then 1 else 0) =
        if i + j = 0 then 1 else 0 := by
      split_ifs <;> first | omega | simp
    rw [hmul]
  constructor
  · intro h i hi j hj
    exact (hpt i hi j hj).mp (LinearMap.congr_fun h (dualElem n i ⊗ₜ[K] dualElem n j))
  · intro h; apply b₂.ext; rintro ⟨i, j⟩
    simp only [b₂, Module.Basis.tensorProduct_apply, ← dualElem_of_lt i.2, ← dualElem_of_lt j.2,
      LinearMap.comp_apply]
    exact (hpt i.1 i.2 j.1 j.2).mpr (h i.1 i.2 j.1 j.2)

private lemma map_comp_comul_iff_structCoeff
    (m : TruncPolyDual K n ⊗[K] TruncPolyDual K n →ₗ[K] TruncPolyDual K n) :
    TensorProduct.map m m ∘ₗ Coalgebra.comul (R := K) = Coalgebra.comul (R := K) ∘ₗ m ↔
      ∀ i < n, ∀ j < n, ∀ l < n, ∀ h < n,
        structCoeff m i j (l + h) =
          ∑ ab ∈ Finset.antidiagonal i, ∑ cd ∈ Finset.antidiagonal j,
            structCoeff m ab.1 cd.1 l * structCoeff m ab.2 cd.2 h := by
  let b₂ := (truncPolyDualBasis K n).tensorProduct (truncPolyDualBasis K n)
  constructor
  · intro h i hi j hj l hl h' hh
    have heq := congrArg (fun v ↦ b₂.repr v (⟨l, hl⟩, ⟨h', hh⟩))
      (LinearMap.congr_fun h (dualElem n i ⊗ₜ[K] dualElem n j))
    simp only [LinearMap.comp_apply] at heq
    rw [tensorBasis_repr_map_comul_apply m hi hj ⟨l, hl⟩ ⟨h', hh⟩,
      repr_comul_apply, ← structCoeff_def] at heq
    exact heq.symm
  · intro h; apply b₂.ext; rintro ⟨i, j⟩; apply b₂.repr.injective; ext ⟨l, h'⟩
    simp only [b₂, Module.Basis.tensorProduct_apply, ← dualElem_of_lt i.2, ← dualElem_of_lt j.2,
      LinearMap.comp_apply]
    rw [tensorBasis_repr_map_comul_apply m i.2 j.2 l h', repr_comul_apply, ← structCoeff_def]
    exact (h i.1 i.2 j.1 j.2 l.1 l.2 h'.1 h'.2).symm

/-- A linear map $m : C \otimes_K C \to C$ is a coalgebra morphism iff its structure constants
satisfy the counit and comultiplication identities. -/
theorem isCoalgHom_iff_structCoeff
    (m : TruncPolyDual K n ⊗[K] TruncPolyDual K n →ₗ[K] TruncPolyDual K n) :
    (∃ p : TruncPolyDual K n ⊗[K] TruncPolyDual K n →ₗc[K] TruncPolyDual K n,
        p.toLinearMap = m) ↔
      (∀ i < n, ∀ j < n, structCoeff m i j 0 = if i + j = 0 then 1 else 0) ∧
      (∀ i < n, ∀ j < n, ∀ l < n, ∀ h < n,
        structCoeff m i j (l + h) =
          ∑ ab ∈ Finset.antidiagonal i, ∑ cd ∈ Finset.antidiagonal j,
            structCoeff m ab.1 cd.1 l * structCoeff m ab.2 cd.2 h) := by
  rw [← counit_comp_iff_structCoeff, ← map_comp_comul_iff_structCoeff]
  exact ⟨fun ⟨p, hp⟩ ↦ hp ▸ ⟨p.counit_comp, p.map_comp_comul⟩,
    fun ⟨h0, h1⟩ ↦ ⟨{ m with counit_comp := h0, map_comp_comul := h1 }, rfl⟩⟩

/-- Construct a coalgebra morphism $C \otimes_K C \to C$ from structure constants satisfying
the counit and comultiplication identities on indices $< n$. -/
noncomputable def coalgHomOfStructCoeff (n : ℕ) (c : ℕ → ℕ → ℕ → K)
    (h0 : ∀ i < n, ∀ j < n, c i j 0 = if i + j = 0 then 1 else 0)
    (hcomul : ∀ i < n, ∀ j < n, ∀ l < n, ∀ h < n,
      (if l + h < n then c i j (l + h) else 0) =
        ∑ ab ∈ Finset.antidiagonal i, ∑ cd ∈ Finset.antidiagonal j,
          c ab.1 cd.1 l * c ab.2 cd.2 h) :
    TruncPolyDual K n ⊗[K] TruncPolyDual K n →ₗc[K] TruncPolyDual K n :=
  { linearMapOfStructCoeff n c with
    counit_comp := (counit_comp_iff_structCoeff _).mpr fun i hi j hj ↦ by
      rw [structCoeff_linearMapOfStructCoeff c hi hj (Nat.zero_lt_of_lt hi), h0 i hi j hj]
    map_comp_comul := (map_comp_comul_iff_structCoeff _).mpr fun i hi j hj l hl h hh ↦ by
      have hLHS : structCoeff (linearMapOfStructCoeff n c) i j (l + h) =
          if l + h < n then c i j (l + h) else 0 := by
        by_cases hlt : l + h < n
        · simp [hlt, structCoeff_linearMapOfStructCoeff c hi hj hlt]
        · simp [hlt, structCoeff_of_ge _ (Nat.le_of_not_lt hlt)]
      rw [hLHS, hcomul i hi j hj l hl h hh]
      refine Finset.sum_congr rfl fun ab hab ↦ Finset.sum_congr rfl fun cd hcd ↦ ?_
      have hab' := Finset.mem_antidiagonal.mp hab; have hcd' := Finset.mem_antidiagonal.mp hcd
      rw [structCoeff_linearMapOfStructCoeff c (by omega) (by omega) hl,
        structCoeff_linearMapOfStructCoeff c (by omega) (by omega) hh] }

theorem coalgHomOfStructCoeff_toLinearMap (n : ℕ) (c : ℕ → ℕ → ℕ → K)
    (h0 : ∀ i < n, ∀ j < n, c i j 0 = if i + j = 0 then 1 else 0)
    (hcomul : ∀ i < n, ∀ j < n, ∀ l < n, ∀ h < n,
      (if l + h < n then c i j (l + h) else 0) =
        ∑ ab ∈ Finset.antidiagonal i, ∑ cd ∈ Finset.antidiagonal j,
          c ab.1 cd.1 l * c ab.2 cd.2 h) :
    (coalgHomOfStructCoeff n c h0 hcomul).toLinearMap = linearMapOfStructCoeff n c := by rfl

@[grind =] theorem structCoeff_coalgHomOfStructCoeff (n : ℕ) (c : ℕ → ℕ → ℕ → K)
    (h0 : ∀ i < n, ∀ j < n, c i j 0 = if i + j = 0 then 1 else 0)
    (hcomul : ∀ i < n, ∀ j < n, ∀ l < n, ∀ h < n,
      (if l + h < n then c i j (l + h) else 0) =
        ∑ ab ∈ Finset.antidiagonal i, ∑ cd ∈ Finset.antidiagonal j,
          c ab.1 cd.1 l * c ab.2 cd.2 h)
    {i j k : ℕ} (hi : i < n) (hj : j < n) (hk : k < n) :
    structCoeff (coalgHomOfStructCoeff n c h0 hcomul).toLinearMap i j k = c i j k := by
  rw [coalgHomOfStructCoeff_toLinearMap, structCoeff_linearMapOfStructCoeff c hi hj hk]

theorem structCoeff_zero_eq
    (p : TruncPolyDual K n ⊗[K] TruncPolyDual K n →ₗc[K] TruncPolyDual K n)
    {i j : ℕ} (hi : i < n) (hj : j < n) :
    structCoeff p.toLinearMap i j 0 = if i + j = 0 then 1 else 0 :=
  ((isCoalgHom_iff_structCoeff p.toLinearMap).mp ⟨p, rfl⟩).1 i hi j hj

theorem structCoeff_zero_eq_of_pos
    (p : TruncPolyDual K n ⊗[K] TruncPolyDual K n →ₗc[K] TruncPolyDual K n)
    (hn : 1 ≤ n) (i j : ℕ) :
    structCoeff p.toLinearMap i j 0 = if i + j = 0 then 1 else 0 := by
  by_cases hi : i < n
  · by_cases hj : j < n
    · exact structCoeff_zero_eq p hi hj
    · rw [structCoeff_of_right_ge _ (Nat.le_of_not_lt hj)]
      exact (ite_eq_right_iff.mpr fun h ↦ absurd (by omega) hj).symm
  · rw [structCoeff_of_left_ge _ (Nat.le_of_not_lt hi)]
    exact (ite_eq_right_iff.mpr fun h ↦ absurd (by omega) hi).symm

theorem structCoeff_add_eq
    (p : TruncPolyDual K n ⊗[K] TruncPolyDual K n →ₗc[K] TruncPolyDual K n)
    {i j : ℕ} (hi : i < n) (hj : j < n) (l h : ℕ) :
    structCoeff p.toLinearMap i j (l + h) =
      ∑ ab ∈ Finset.antidiagonal i, ∑ cd ∈ Finset.antidiagonal j,
        structCoeff p.toLinearMap ab.1 cd.1 l * structCoeff p.toLinearMap ab.2 cd.2 h := by
  by_cases hl : l < n
  · by_cases hh : h < n
    · exact ((isCoalgHom_iff_structCoeff p.toLinearMap).mp ⟨p, rfl⟩).2 i hi j hj l hl h hh
    · rw [structCoeff_of_ge _ (by omega)]; simp [structCoeff_of_ge _ (Nat.le_of_not_lt hh)]
  · rw [structCoeff_of_ge _ (by omega)]; simp [structCoeff_of_ge _ (Nat.le_of_not_lt hl)]

end StructureConstants

/-! ### 3. Group-Like Elements and Filtration Properties -/

section GroupLikeAndFiltration

variable {K : Type*} [Field K] {n : ℕ}

/-- The element $x_0$ is the unique group-like element of `TruncPolyDual K n` (for $n \ge 1$). -/
theorem isGroupLikeElem_dual_iff (hn : 1 ≤ n) (a : TruncPolyDual K n) :
    IsGroupLikeElem K a ↔ a = dualElem n 0 := by
  constructor
  · intro ha
    let b := truncPolyDualBasis K n
    let c : ℕ → K := fun k ↦ if hk : k < n then b.repr a ⟨k, hk⟩ else 0
    have hc0 : c 0 = 1 := by
      have hε : b.repr a ⟨0, hn⟩ = 1 := by simpa [counit_eq_repr_zero hn] using ha.counit_eq_one
      have h0 : 0 < n := hn
      simp [c, h0, hε]
    have hmul : ∀ l < n, ∀ h < n, c (l + h) = c l * c h := by
      intro l hl h hh
      have hΔ := congrArg (fun v ↦ (b.tensorProduct b).repr v (⟨l, hl⟩, ⟨h, hh⟩))
        ha.comul_eq_tmul_self
      rw [repr_comul_apply] at hΔ
      simpa [c, hl, hh, Module.Basis.tensorProduct_repr_tmul_apply, smul_eq_mul, mul_comm] using hΔ
    have hpow : ∀ k < n, c k = c 1 ^ k := by
      intro k; induction k with
      | zero => intro _; simp [hc0]
      | succ k ih => intro hk; rw [hmul k (by omega) 1 (by omega), ih (by omega), pow_succ]
    have hc_pos : ∀ k < n, k ≠ 0 → c k = 0 := by
      intro k hk hkne
      have h0 : c n = c 1 ^ n := by
        have hstep := hmul (n - 1) (by omega) 1 (by omega)
        rw [show n - 1 + 1 = n by omega, hpow (n - 1) (by omega), ← pow_succ,
          show n - 1 + 1 = n by omega] at hstep
        exact hstep
      rw [hpow k hk, eq_zero_of_pow_eq_zero (h0.symm.trans (by simp [c])), zero_pow hkne]
    apply b.repr.injective; ext k; rw [repr_dualElem]
    by_cases hk0 : k.1 = 0
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hk0 h, show k = ⟨0, hn⟩ from Fin.ext hk0]
      have h0 : 0 < n := hn; simpa [c, h0] using hc0
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk0]; simpa [c, k.2] using hc_pos k.1 k.2 hk0
  · rintro rfl
    exact ⟨counit_dualElem_zero hn, by simpa using comul_dualElem (K := K) (n := n) (i := 0) hn⟩

/-- The element $x_0 \otimes x_0$ is the unique group-like element of $C \otimes_K C$
($n \ge 1$). -/
theorem isGroupLikeElem_tensor_iff (hn : 1 ≤ n)
    (z : TruncPolyDual K n ⊗[K] TruncPolyDual K n) :
    IsGroupLikeElem K z ↔ z = dualElem n 0 ⊗ₜ[K] dualElem n 0 := by
  constructor
  · intro hz
    have hfst : fstCoalgHom z = dualElem n 0 :=
      (isGroupLikeElem_dual_iff hn _).mp (hz.map fstCoalgHom)
    have hsnd : sndCoalgHom z = dualElem n 0 :=
      (isGroupLikeElem_dual_iff hn _).mp (hz.map sndCoalgHom)
    have hid := CoalgHom.congr_fun
      (prodCoalgHom_fstCoalgHom_sndCoalgHom (K := K) (C₁ := TruncPolyDual K n)
        (C₂ := TruncPolyDual K n)) z
    rw [CoalgHom.id_apply, prodCoalgHom_apply, hz.comul_eq_tmul_self,
      Coalgebra.TensorProduct.map_tmul, hfst, hsnd] at hid
    exact hid.symm
  · rintro rfl
    exact ⟨by simp [TensorProduct.counit_tmul, counit_dualElem_zero hn],
      by simp [TensorProduct.comul_tmul, comul_dualElem (K := K) (n := n) (i := 0) hn]⟩

theorem structCoeff_zero_zero
    (p : TruncPolyDual K n ⊗[K] TruncPolyDual K n →ₗc[K] TruncPolyDual K n) (hn : 1 ≤ n) (j : ℕ) :
    structCoeff p.toLinearMap 0 0 j = if j = 0 then 1 else 0 := by
  have hp00 : p (dualElem n 0 ⊗ₜ[K] dualElem n 0) = dualElem n 0 :=
    (isGroupLikeElem_dual_iff hn _).mp (((isGroupLikeElem_tensor_iff hn _).mpr rfl).map p)
  by_cases hj : j < n
  · rw [structCoeff_eq_repr _ hj]
    change (truncPolyDualBasis K n).repr (p (dualElem n 0 ⊗ₜ[K] dualElem n 0)) ⟨j, hj⟩ = _
    rw [hp00, repr_dualElem]
  · rw [structCoeff_of_ge _ (Nat.le_of_not_lt hj)]
    exact (ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ hn) hj).symm

/-- For every coalgebra morphism $p : C \otimes_K C \to C$, $p_{ij}^k = 0$ whenever $k > i + j$. -/
theorem structCoeff_eq_zero_of_add_lt
    (p : TruncPolyDual K n ⊗[K] TruncPolyDual K n →ₗc[K] TruncPolyDual K n) :
    ∀ {i j k : ℕ}, i + j < k → structCoeff p.toLinearMap i j k = 0 := by
  suffices h : ∀ r i j k, i + j = r → i + j < k → structCoeff p.toLinearMap i j k = 0 from
    fun {i j k} hlt ↦ h (i + j) i j k rfl hlt
  intro r; induction r using Nat.strongRecOn with
  | ind r ih =>
    intro i j k hr hlt
    by_cases hi : i < n
    · by_cases hj : j < n
      · cases r with
        | zero =>
          have hi0 : i = 0 := by omega
          have hj0 : j = 0 := by omega
          subst hi0; subst hj0
          rw [structCoeff_zero_zero p (Nat.zero_lt_of_lt hi) k]
          exact ite_eq_right_iff.mpr fun hk0 ↦ by omega
        | succ r₀ =>
          rw [show k = 1 + (k - 1) by omega, structCoeff_add_eq p hi hj 1 (k - 1)]
          refine Finset.sum_eq_zero fun ab hab ↦ Finset.sum_eq_zero fun cd hcd ↦ ?_
          have hab' := Finset.mem_antidiagonal.mp hab; have hcd' := Finset.mem_antidiagonal.mp hcd
          by_cases h1 : ab.1 + cd.1 = 0
          · rw [show ab.1 = 0 by omega, show cd.1 = 0 by omega,
              structCoeff_zero_zero p (Nat.zero_lt_of_lt hi) 1]; simp
          · rw [ih (ab.2 + cd.2) (by omega) ab.2 cd.2 (k - 1) rfl (by omega), mul_zero]
      · exact structCoeff_of_right_ge _ (Nat.le_of_not_lt hj)
    · exact structCoeff_of_left_ge _ (Nat.le_of_not_lt hi)

/-- Filtered form of the comultiplicative identity restricting to $a + c \ge l$ and
$b + d \ge h$. -/
theorem structCoeff_comul_filtered
    (p : TruncPolyDual K n ⊗[K] TruncPolyDual K n →ₗc[K] TruncPolyDual K n)
    {i j : ℕ} (hi : i < n) (hj : j < n) (l h : ℕ) :
    structCoeff p.toLinearMap i j (l + h) =
      ∑ x ∈ (Finset.antidiagonal i ×ˢ Finset.antidiagonal j).filter
          (fun x ↦ l ≤ x.1.1 + x.2.1 ∧ h ≤ x.1.2 + x.2.2),
        structCoeff p.toLinearMap x.1.1 x.2.1 l * structCoeff p.toLinearMap x.1.2 x.2.2 h := by
  rw [structCoeff_add_eq p hi hj l h, ← Finset.sum_product']; symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun x hx hnot ↦ ?_
  simp only [Finset.mem_filter, hx, true_and, not_and, not_le] at hnot
  by_cases h1 : l ≤ x.1.1 + x.2.1
  · rw [structCoeff_eq_zero_of_add_lt p (hnot h1), mul_zero]
  · rw [structCoeff_eq_zero_of_add_lt p (Nat.lt_of_not_ge h1), zero_mul]

/-- The finset of $k$-tuples summing to $(i, j)$ with each $i_s + j_s \ge 1$. -/
def posBidegTuples (i j k : ℕ) : Finset ((Fin k → ℕ) × (Fin k → ℕ)) :=
  ((Fintype.piFinset fun _ : Fin k ↦ Finset.range (i + 1)) ×ˢ
   (Fintype.piFinset fun _ : Fin k ↦ Finset.range (j + 1))).filter fun uv ↦
    (∑ s : Fin k, uv.1 s = i) ∧ (∑ s : Fin k, uv.2 s = j) ∧
    (∀ s : Fin k, 1 ≤ uv.1 s + uv.2 s)

@[simp] theorem mem_posBidegTuples {i j k : ℕ} {uv : (Fin k → ℕ) × (Fin k → ℕ)} :
    uv ∈ posBidegTuples i j k ↔
      (∑ s : Fin k, uv.1 s = i) ∧ (∑ s : Fin k, uv.2 s = j) ∧
      (∀ s : Fin k, 1 ≤ uv.1 s + uv.2 s) := by
  simp only [posBidegTuples, Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset,
    Finset.mem_range, and_iff_right_iff_imp]
  rintro ⟨h1, h2, _⟩
  exact ⟨fun s ↦ Nat.lt_succ_of_le (h1 ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
    (Finset.mem_univ s)), fun s ↦ Nat.lt_succ_of_le
      (h2 ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ s))⟩

/-- Expansion of $p_{ij}^k$ into products of degree-$1$ structure constants $p_{i_s, j_s}^1$. -/
theorem structCoeff_eq_sum_prod
    (p : TruncPolyDual K n ⊗[K] TruncPolyDual K n →ₗc[K] TruncPolyDual K n) :
    ∀ k {i j : ℕ}, i < n → j < n →
      structCoeff p.toLinearMap i j k =
        ∑ uv ∈ posBidegTuples i j k, ∏ s : Fin k, structCoeff p.toLinearMap (uv.1 s) (uv.2 s) 1
  | 0, i, j, hi, hj => by
    rw [structCoeff_zero_eq p hi hj]
    by_cases h0 : i + j = 0
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd h0 h, Finset.sum_eq_single (Fin.elim0, Fin.elim0)]
      · simp
      · intro uv _ hne
        exact absurd (Prod.ext (funext fun s ↦ s.elim0) (funext fun s ↦ s.elim0)) hne
      · intro hm
        exact absurd (mem_posBidegTuples.mpr ⟨by simp; omega, by simp; omega, fun s ↦ s.elim0⟩) hm
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h0, Finset.sum_eq_zero]
      intro uv huv; rcases mem_posBidegTuples.mp huv with ⟨h1, h2, _⟩
      simp only [Finset.univ_eq_empty, Finset.sum_empty] at h1 h2; omega
  | k + 1, i, j, hi, hj => by
    rw [structCoeff_add_eq p hi hj k 1]
    have hstep : ∀ ab ∈ Finset.antidiagonal i, ∀ cd ∈ Finset.antidiagonal j,
        structCoeff p.toLinearMap ab.1 cd.1 k * structCoeff p.toLinearMap ab.2 cd.2 1 =
          ∑ uv ∈ posBidegTuples ab.1 cd.1 k,
            (∏ s : Fin k, structCoeff p.toLinearMap (uv.1 s) (uv.2 s) 1) *
              structCoeff p.toLinearMap ab.2 cd.2 1 := fun ab hab cd hcd ↦ by
      have hab' := Finset.mem_antidiagonal.mp hab; have hcd' := Finset.mem_antidiagonal.mp hcd
      rw [structCoeff_eq_sum_prod p k (by omega) (by omega), Finset.sum_mul]
    rw [Finset.sum_congr rfl fun ab hab ↦ Finset.sum_congr rfl fun cd hcd ↦ hstep ab hab cd hcd,
      ← Finset.sum_product']
    have hfilt : ∑ x ∈ Finset.antidiagonal i ×ˢ Finset.antidiagonal j,
          ∑ uv ∈ posBidegTuples x.1.1 x.2.1 k,
            (∏ s : Fin k, structCoeff p.toLinearMap (uv.1 s) (uv.2 s) 1) *
              structCoeff p.toLinearMap x.1.2 x.2.2 1 =
        ∑ x ∈ (Finset.antidiagonal i ×ˢ Finset.antidiagonal j).filter
            (fun x ↦ 1 ≤ x.1.2 + x.2.2),
          ∑ uv ∈ posBidegTuples x.1.1 x.2.1 k,
            (∏ s : Fin k, structCoeff p.toLinearMap (uv.1 s) (uv.2 s) 1) *
              structCoeff p.toLinearMap x.1.2 x.2.2 1 := by
      symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun x hx hnot ↦ ?_
      simp only [Finset.mem_filter, hx, true_and, not_le] at hnot
      exact Finset.sum_eq_zero fun uv _ ↦ by rw [structCoeff_eq_zero_of_add_lt p hnot, mul_zero]
    rw [hfilt, Finset.sum_sigma']
    refine Finset.sum_bij (fun z _ ↦ (Fin.snoc z.2.1 z.1.1.2, Fin.snoc z.2.2 z.1.2.2)) ?_ ?_ ?_ ?_
    · intro z hz
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_product, Finset.mem_antidiagonal,
        mem_posBidegTuples] at hz ⊢
      rcases hz with ⟨⟨⟨hab, hcd⟩, hpos⟩, hu, hv, h1⟩
      exact ⟨by rw [Fin.sum_univ_castSucc]; simp [Fin.snoc_castSucc, Fin.snoc_last, hu, hab],
        by rw [Fin.sum_univ_castSucc]; simp [Fin.snoc_castSucc, Fin.snoc_last, hv, hcd],
        fun s ↦ Fin.lastCases (by simpa [Fin.snoc_last] using hpos)
          (fun t ↦ by simpa [Fin.snoc_castSucc] using h1 t) s⟩
    · intro z₁ hz₁ z₂ hz₂ heq
      simp only [Prod.mk.injEq] at heq
      have h1l : z₁.1.1.2 = z₂.1.1.2 := by simpa [Fin.snoc_last] using congrFun heq.1 (Fin.last k)
      have h2l : z₁.1.2.2 = z₂.1.2.2 := by simpa [Fin.snoc_last] using congrFun heq.2 (Fin.last k)
      have h1i : z₁.2.1 = z₂.2.1 := funext fun t ↦ by
        simpa [Fin.snoc_castSucc] using congrFun heq.1 t.castSucc
      have h2i : z₁.2.2 = z₂.2.2 := funext fun t ↦ by
        simpa [Fin.snoc_castSucc] using congrFun heq.2 t.castSucc
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_product,
        Finset.mem_antidiagonal] at hz₁ hz₂
      exact Sigma.ext (Prod.ext (Prod.ext (by omega) h1l) (Prod.ext (by omega) h2l))
        (heq_of_eq (Prod.ext h1i h2i))
    · intro uv huv; rcases mem_posBidegTuples.mp huv with ⟨hu, hv, h1⟩
      let u0 : Fin k → ℕ := fun t ↦ uv.1 t.castSucc
      let v0 : Fin k → ℕ := fun t ↦ uv.2 t.castSucc
      refine ⟨⟨((∑ t, u0 t, uv.1 (Fin.last k)), (∑ t, v0 t, uv.2 (Fin.last k))), (u0, v0)⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_product, Finset.mem_antidiagonal,
          mem_posBidegTuples]
        exact ⟨⟨⟨by rw [← Fin.sum_univ_castSucc]; exact hu,
            by rw [← Fin.sum_univ_castSucc]; exact hv⟩, h1 (Fin.last k)⟩,
          ⟨trivial, trivial, fun t ↦ h1 t.castSucc⟩⟩
      · exact Prod.ext (funext fun s ↦ Fin.lastCases (by simp) (fun t ↦ by simp [u0]) s)
          (funext fun s ↦ Fin.lastCases (by simp) (fun t ↦ by simp [v0]) s)
    · intro z _; rw [Fin.prod_univ_castSucc]; simp [Fin.snoc_castSucc, Fin.snoc_last]

/-- Closed formula $p_{ij}^{i+j} = \binom{i+j}{i} (p_{10}^1)^i (p_{01}^1)^j$ for $i, j < n$ and
$i + j \le n$ (including the overflow case $i + j = n$ where the left-hand side vanishes). -/
theorem structCoeff_add_diag
    (p : TruncPolyDual K n ⊗[K] TruncPolyDual K n →ₗc[K] TruncPolyDual K n) :
    ∀ {i j : ℕ}, i < n → j < n → i + j ≤ n →
      structCoeff p.toLinearMap i j (i + j) =
        ((i + j).choose i : K) * structCoeff p.toLinearMap 1 0 1 ^ i *
          structCoeff p.toLinearMap 0 1 1 ^ j := by
  suffices h : ∀ r i j, i + j = r → i < n → j < n → i + j ≤ n →
      structCoeff p.toLinearMap i j (i + j) =
        ((i + j).choose i : K) * structCoeff p.toLinearMap 1 0 1 ^ i *
          structCoeff p.toLinearMap 0 1 1 ^ j from fun {i j} hi hj hij ↦ h (i + j) i j rfl hi hj hij
  intro r; induction r with
  | zero =>
    intro i j hr hi hj _
    have ⟨hi0, hj0⟩ : i = 0 ∧ j = 0 := by omega
    subst hi0; subst hj0; rw [zero_add, structCoeff_zero_eq p hi hj]; simp
  | succ r ih =>
    intro i j hr hi hj hij
    rw [show i + j = r + 1 from hr, structCoeff_add_eq p hi hj r 1]
    have hzero : ∀ a b c d, a + b = i → c + d = j → b + d ≠ 1 →
        structCoeff p.toLinearMap a c r * structCoeff p.toLinearMap b d 1 = 0 := by
      intro a b c d hab hcd hne
      by_cases hlt : b + d < 1
      · rw [structCoeff_eq_zero_of_add_lt p hlt, mul_zero]
      · rw [structCoeff_eq_zero_of_add_lt p (by omega : a + c < r), zero_mul]
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j' =>
        rw [Finset.Nat.antidiagonal_zero, Finset.sum_singleton, Finset.sum_eq_single (j', 1)]
        · have hrec := ih 0 j' (by omega) hi (by omega) (by omega)
          rw [show 0 + j' = r by omega] at hrec
          rw [hrec, show j' = r by omega]; simp [pow_succ]
        · intro cd hcd hne; exact hzero 0 0 cd.1 cd.2 rfl (Finset.mem_antidiagonal.mp hcd)
            fun _ ↦ hne (Prod.ext (by have := Finset.mem_antidiagonal.mp hcd; omega) (by omega))
        · intro hm; exact absurd (Finset.mem_antidiagonal.mpr (by omega)) hm
    | succ i' =>
      cases j with
      | zero =>
        rw [Finset.sum_eq_single (i', 1)]
        · rw [Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
          have hrec := ih i' 0 (by omega) (by omega) hj (by omega)
          rw [show i' + 0 = r by omega] at hrec
          rw [hrec, show r = i' by omega]; simp [pow_succ]
        · intro ab hab hne; rw [Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
          exact hzero ab.1 ab.2 0 0 (Finset.mem_antidiagonal.mp hab) rfl
            fun _ ↦ hne (Prod.ext (by have := Finset.mem_antidiagonal.mp hab; omega) (by omega))
        · intro hm; exact absurd (Finset.mem_antidiagonal.mpr (by omega)) hm
      | succ j' =>
        rw [Finset.sum_eq_add (i', 1) (i' + 1, 0) (by simp)]
        · rw [Finset.sum_eq_single (j' + 1, 0), Finset.sum_eq_single (j', 1)]
          · have h1 := ih i' (j' + 1) (by omega) (by omega) hj (by omega)
            have h2 := ih (i' + 1) j' (by omega) hi (by omega) (by omega)
            rw [show i' + (j' + 1) = r by omega] at h1; rw [show i' + 1 + j' = r by omega] at h2
            rw [h1, h2, Nat.choose_succ_succ r i', Nat.cast_add]; ring
          · intro cd hcd hne; exact hzero (i' + 1) 0 cd.1 cd.2 (by omega)
              (Finset.mem_antidiagonal.mp hcd)
              fun _ ↦ hne (Prod.ext (by have := Finset.mem_antidiagonal.mp hcd; omega) (by omega))
          · intro hm; exact absurd (Finset.mem_antidiagonal.mpr (by omega)) hm
          · intro cd hcd hne; exact hzero i' 1 cd.1 cd.2 (by omega) (Finset.mem_antidiagonal.mp hcd)
              fun _ ↦ hne (Prod.ext (by have := Finset.mem_antidiagonal.mp hcd; omega) (by omega))
          · intro hm; exact absurd (Finset.mem_antidiagonal.mpr (by omega)) hm
        · rintro ab hab ⟨hne1, hne2⟩
          refine Finset.sum_eq_zero fun cd hcd ↦ hzero ab.1 ab.2 cd.1 cd.2
            (Finset.mem_antidiagonal.mp hab) (Finset.mem_antidiagonal.mp hcd) fun h1 ↦ ?_
          have hab' := Finset.mem_antidiagonal.mp hab
          by_cases hb : ab.2 = 1
          · exact hne1 (Prod.ext (by omega) hb)
          · exact hne2 (Prod.ext (by omega) (by omega))
        · intro hm; exact absurd (Finset.mem_antidiagonal.mpr (by omega)) hm
        · intro hm; exact absurd (Finset.mem_antidiagonal.mpr (by omega)) hm

theorem structCoeff_add_diag_overflow
    (p : TruncPolyDual K n ⊗[K] TruncPolyDual K n →ₗc[K] TruncPolyDual K n)
    {i : ℕ} (hi0 : 0 < i) (hin : i < n) :
    ((n.choose i : K) * structCoeff p.toLinearMap 1 0 1 ^ i *
      structCoeff p.toLinearMap 0 1 1 ^ (n - i)) = 0 := by
  have h := structCoeff_add_diag p hin (by omega : n - i < n) (by omega : i + (n - i) ≤ n)
  rw [show i + (n - i) = n by omega, structCoeff_of_ge _ le_rfl] at h; exact h.symm

/-- In characteristic zero with $n \ge 2$, every coalgebra morphism satisfies
$p_{10}^1 = 0$ or $p_{01}^1 = 0$. -/
theorem structCoeff_one_zero_or_zero_one_eq_zero [CharZero K]
    (p : TruncPolyDual K n ⊗[K] TruncPolyDual K n →ₗc[K] TruncPolyDual K n) (hn : 2 ≤ n) :
    structCoeff p.toLinearMap 1 0 1 = 0 ∨ structCoeff p.toLinearMap 0 1 1 = 0 := by
  have h := structCoeff_add_diag_overflow p (i := n - 1) (by omega) (by omega)
  rw [show n - (n - 1) = 1 by omega, pow_one, show n.choose (n - 1) = n by
      rw [← Nat.choose_symm (by omega : n - 1 ≤ n), show n - (n - 1) = 1 by omega,
        Nat.choose_one_right]] at h
  rcases mul_eq_zero.mp h with h1 | h2
  · rcases mul_eq_zero.mp h1 with h3 | h4
    · exact absurd h3 (Nat.cast_ne_zero.mpr (by omega))
    · exact Or.inl (eq_zero_of_pow_eq_zero h4)
  · exact Or.inr h2

end GroupLikeAndFiltration

/-! ### 4. Regularity Criterion, Right Vanishing, and Diagonal Formulas -/

section RegularityAndVanishing

variable {K : Type*} [Field K] {n : ℕ}

private def degKey (n : ℕ) (ij : Fin n × Fin n) : ℕ := n * (ij.1.1 + ij.2.1) + ij.2.1

private lemma degKey_injective : Function.Injective (degKey n) := by
  rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h; simp only [degKey] at h
  have hn : 0 < n := Nat.zero_lt_of_lt i₁.2
  have hdiv : i₁.1 + j₁.1 = i₂.1 + j₂.1 := by
    have := congrArg (· / n) h
    rw [Nat.mul_add_div hn, Nat.mul_add_div hn, Nat.div_eq_of_lt j₁.2, Nat.div_eq_of_lt j₂.2,
      add_zero, add_zero] at this
    exact this
  have hmul : n * (i₁.1 + j₁.1) = n * (i₂.1 + j₂.1) := congrArg (n * ·) hdiv
  have hi : i₁.1 = i₂.1 := by omega
  have hj : j₁.1 = j₂.1 := by omega
  exact Prod.ext (Fin.ext hi) (Fin.ext hj)

private lemma galoisMapP_dualElem_repr
    (p : TruncPolyDual K n ⊗[K] TruncPolyDual K n →ₗc[K] TruncPolyDual K n) (i j k b : Fin n) :
    ((truncPolyDualBasis K n).tensorProduct (truncPolyDualBasis K n)).repr
        (galoisMapP p.toLinearMap (dualElem n i.1 ⊗ₜ[K] dualElem n j.1)) (k, b) =
      if b.1 ≤ j.1 then structCoeff p.toLinearMap i.1 (j.1 - b.1) k.1 else 0 := by
  rw [galoisMapP_tmul_repr p.toLinearMap _ (dualElemRepr j.2), repr_sum_apply]
  simp only [dualElemRepr_index, dualElemRepr_left, dualElemRepr_right,
    Module.Basis.tensorProduct_repr_tmul_apply, repr_dualElem,
    ← structCoeff_eq_repr p.toLinearMap k.2, smul_eq_mul]
  by_cases hbj : b.1 ≤ j.1
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hbj h, Finset.sum_eq_single (j.1 - b.1, b.1)]
    · simp
    · intro ab hab hne; have hab' := Finset.mem_antidiagonal.mp hab
      simp [show b.1 ≠ ab.2 from fun h ↦ hne (Prod.ext (by omega) h.symm)]
    · intro hm; exact absurd (Finset.mem_antidiagonal.mpr (Nat.sub_add_cancel hbj)) hm
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hbj, Finset.sum_eq_zero]
    intro ab hab; have hab' := Finset.mem_antidiagonal.mp hab; simp [show b.1 ≠ ab.2 by omega]

/-- For every coalgebra morphism $p$, $G_p$ is bijective iff every diagonal coefficient
$p_{i0}^i$ ($i < n$) is nonzero. -/
theorem bijective_galoisMapP_iff_forall_diag_ne_zero
    (p : TruncPolyDual K n ⊗[K] TruncPolyDual K n →ₗc[K] TruncPolyDual K n) :
    Function.Bijective (galoisMapP p.toLinearMap) ↔
      ∀ i < n, structCoeff p.toLinearMap i 0 i ≠ 0 := by
  let b₂ := (truncPolyDualBasis K n).tensorProduct (truncPolyDualBasis K n)
  have : FiniteDimensional K (TruncPolyDual K n ⊗[K] TruncPolyDual K n) := Module.Finite.of_basis b₂
  rw [Function.Bijective, ← LinearMap.injective_iff_surjective (f := galoisMapP p.toLinearMap),
    and_self]
  constructor
  · intro hinj i hi hzero
    let φ : (Fin (i + 1) → K) →ₗ[K] (Fin i → K) :=
      { toFun := fun c r ↦ ∑ k : Fin (i + 1), c k * structCoeff p.toLinearMap k.1 0 r.1
        map_add' := fun _ _ ↦ funext fun _ ↦ by simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun _ _ ↦ funext fun _ ↦ by simp [mul_assoc, Finset.mul_sum] }
    have hnotinj : ¬ Function.Injective φ := fun h ↦
      not_le_of_gt (by simp : Module.finrank K (Fin i → K) < Module.finrank K (Fin (i + 1) → K))
        (LinearMap.finrank_le_finrank_of_injective h)
    rw [injective_iff_map_eq_zero] at hnotinj; push Not at hnotinj
    rcases hnotinj with ⟨c, hφc, hcne⟩
    let emb : Fin (i + 1) → Fin n × Fin n := fun k ↦ (⟨k.1, by omega⟩, ⟨0, by omega⟩)
    let v : TruncPolyDual K n ⊗[K] TruncPolyDual K n := ∑ k : Fin (i + 1), c k • b₂ (emb k)
    have hvne : v ≠ 0 := by
      intro hv0; apply hcne; funext k
      have hcoord := congrArg (fun w ↦ b₂.repr w (emb k)) hv0
      rw [map_zero, Finsupp.zero_apply, repr_sum_apply, Finset.sum_eq_single k] at hcoord
      · simpa [Module.Basis.repr_self, Finsupp.single_apply] using hcoord
      · intro k' _ hne
        have hemb : emb k' ≠ emb k := fun h ↦ hne (Fin.ext (congrArg (fun z ↦ z.1.1) h))
        simp [Module.Basis.repr_self, hemb]
      · intro hm; exact absurd (Finset.mem_univ k) hm
    have hGv0 : galoisMapP p.toLinearMap v = 0 := by
      apply b₂.repr.injective; ext ⟨r, b⟩
      rw [map_zero, Finsupp.zero_apply, map_sum, repr_sum_apply]
      have hterm : ∀ k : Fin (i + 1), b₂.repr (galoisMapP p.toLinearMap (c k • b₂ (emb k))) (r, b) =
          c k * if b.1 = 0 then structCoeff p.toLinearMap k.1 0 r.1 else 0 := fun k ↦ by
        rw [map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul]
        have h1 : b₂ (emb k) = dualElem n k.1 ⊗ₜ[K] dualElem n 0 := by
          rw [dualElem_of_lt (by omega : k.1 < n), dualElem_of_lt (by omega : 0 < n)]
          exact Module.Basis.tensorProduct_apply _ _ _ _
        rw [h1, galoisMapP_dualElem_repr p ⟨k.1, by omega⟩ ⟨0, by omega⟩ r b]
        simp only [Nat.le_zero, Nat.zero_sub]
      simp_rw [hterm]
      by_cases hb0 : b.1 = 0
      · simp only [hb0, ↓reduceIte]
        by_cases hr : r.1 < i
        · simpa [φ] using congrFun hφc ⟨r.1, hr⟩
        · refine Finset.sum_eq_zero fun k _ ↦ ?_
          by_cases hkr : k.1 < r.1
          · rw [structCoeff_eq_zero_of_add_lt p (by omega : k.1 + 0 < r.1), mul_zero]
          · rw [show k.1 = i by omega, show r.1 = i by omega, hzero, mul_zero]
      · exact Finset.sum_eq_zero fun k _ ↦ by simp [hb0]
    exact hvne (hinj (by rw [hGv0, map_zero]))
  · intro hdiag; rw [injective_iff_map_eq_zero]; intro v hGv; by_contra hv0
    have hsupp : (b₂.repr v).support.Nonempty := Finsupp.support_nonempty_iff.mpr
      fun h ↦ hv0 (b₂.repr.injective (by simpa using h))
    obtain ⟨ij₀, hij₀, hmax⟩ := Finset.exists_max_image (b₂.repr v).support (degKey n) hsupp
    have hcoord := congrArg (fun w ↦ b₂.repr w ij₀) hGv
    conv_lhs at hcoord => rw [← b₂.sum_repr v]
    rw [map_zero, Finsupp.zero_apply, map_sum, repr_sum_apply] at hcoord
    have hb₂ : ∀ ij : Fin n × Fin n,
        b₂.repr (galoisMapP p.toLinearMap (b₂.repr v ij • b₂ ij)) ij₀ =
          b₂.repr v ij * if ij₀.2.1 ≤ ij.2.1 then
            structCoeff p.toLinearMap ij.1.1 (ij.2.1 - ij₀.2.1) ij₀.1.1 else 0 := fun ij ↦ by
      rw [map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul]
      have h1 : b₂ ij = dualElem n ij.1.1 ⊗ₜ[K] dualElem n ij.2.1 := by
        rw [dualElem_of_lt ij.1.2, dualElem_of_lt ij.2.2]
        exact Module.Basis.tensorProduct_apply' _ _ _
      rw [h1]; exact congrArg (b₂.repr v ij * ·) (galoisMapP_dualElem_repr p ij.1 ij.2 ij₀.1 ij₀.2)
    simp_rw [hb₂] at hcoord
    rw [Finset.sum_eq_single ij₀] at hcoord
    · simp only [le_refl, ↓reduceIte, Nat.sub_self] at hcoord
      rcases mul_eq_zero.mp hcoord with hc0 | hd0
      · exact (Finsupp.mem_support_iff.mp hij₀) hc0
      · exact hdiag ij₀.1.1 ij₀.1.2 hd0
    · intro ij _ hne
      by_cases hmem : ij ∈ (b₂.repr v).support
      · by_cases hbj : ij₀.2.1 ≤ ij.2.1
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hbj h]
          have hlt : degKey n ij < degKey n ij₀ :=
            lt_of_le_of_ne (hmax ij hmem) fun heq ↦ hne (degKey_injective heq)
          have hadd : ij.1.1 + (ij.2.1 - ij₀.2.1) < ij₀.1.1 := by
            simp only [degKey] at hlt
            by_cases hsum : ij.1.1 + ij.2.1 < ij₀.1.1 + ij₀.2.1
            · omega
            · have heq : ij.1.1 + ij.2.1 = ij₀.1.1 + ij₀.2.1 := by
                have := ij.2.2; have := ij₀.2.2; nlinarith
              have : ij.2.1 < ij₀.2.1 := by nlinarith
              omega
          rw [structCoeff_eq_zero_of_add_lt p hadd, mul_zero]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hbj, mul_zero]
      · rw [Finsupp.notMem_support_iff.mp hmem, zero_mul]
    · intro hm; exact absurd (Finset.mem_univ ij₀) hm

/-- Diagonal formula $p_{i0}^i = (p_{10}^1)^i$ for every coalgebra morphism $p$ and $i < n$. -/
theorem structCoeff_diag_zero
    (p : TruncPolyDual K n ⊗[K] TruncPolyDual K n →ₗc[K] TruncPolyDual K n) {i : ℕ} (hi : i < n) :
    structCoeff p.toLinearMap i 0 i = structCoeff p.toLinearMap 1 0 1 ^ i := by
  simpa using structCoeff_add_diag p hi (Nat.zero_lt_of_lt hi) (by omega : i + 0 ≤ n)

/-- For $n \ge 2$, $G_p$ is bijective iff $p_{10}^1 \ne 0$. -/
theorem bijective_galoisMapP_iff_structCoeff_ne_zero
    (p : TruncPolyDual K n ⊗[K] TruncPolyDual K n →ₗc[K] TruncPolyDual K n) (hn : 2 ≤ n) :
    Function.Bijective (galoisMapP p.toLinearMap) ↔ structCoeff p.toLinearMap 1 0 1 ≠ 0 := by
  rw [bijective_galoisMapP_iff_forall_diag_ne_zero]
  exact ⟨fun h ↦ h 1 (by omega), fun h1 i hi ↦ by
    rw [structCoeff_diag_zero p hi]; exact pow_ne_zero i h1⟩

/-- Regularity characterization for $q$-magma coalgebras on `TruncPolyDual K n` ($n \ge 2$). -/
theorem isRegularQMagmaCoalgebra_iff_structCoeff
    (p d : TruncPolyDual K n ⊗[K] TruncPolyDual K n →ₗc[K] TruncPolyDual K n) (hn : 2 ≤ n) :
    IsRegularQMagmaCoalgebra p d ↔
      structCoeff p.toLinearMap 1 0 1 ≠ 0 ∧ structCoeff d.toLinearMap 1 0 1 ≠ 0 := by
  rw [isRegularQMagmaCoalgebra_iff_bijective, galoisMapD_eq_galoisMapP,
    bijective_galoisMapP_iff_structCoeff_ne_zero p hn,
    bijective_galoisMapP_iff_structCoeff_ne_zero d hn]

theorem structCoeff_zero_one_one_eq_zero [CharZero K]
    (p : TruncPolyDual K n ⊗[K] TruncPolyDual K n →ₗc[K] TruncPolyDual K n)
    (hn : 2 ≤ n) (hp : structCoeff p.toLinearMap 1 0 1 ≠ 0) :
    structCoeff p.toLinearMap 0 1 1 = 0 :=
  (structCoeff_one_zero_or_zero_one_eq_zero p hn).resolve_left hp

theorem structCoeff_add_eq_zero_of_pos [CharZero K]
    (p : TruncPolyDual K n ⊗[K] TruncPolyDual K n →ₗc[K] TruncPolyDual K n)
    (hn : 2 ≤ n) (hp : structCoeff p.toLinearMap 1 0 1 ≠ 0) {i j : ℕ} (hj : 0 < j) :
    structCoeff p.toLinearMap i j (i + j) = 0 := by
  by_cases hij : i + j < n
  · rw [structCoeff_add_diag p (by omega) (by omega) (by omega),
      structCoeff_zero_one_one_eq_zero p hn hp, zero_pow (by omega), mul_zero]
  · exact structCoeff_of_ge _ (Nat.le_of_not_lt hij)

/-- In characteristic zero with $n \ge 2$, if $p_{10}^1 \ne 0$, then $p_{ij}^k = 0$ for all
$k > i$. -/
theorem structCoeff_eq_zero_of_lt [CharZero K]
    (p : TruncPolyDual K n ⊗[K] TruncPolyDual K n →ₗc[K] TruncPolyDual K n)
    (hn : 2 ≤ n) (hp : structCoeff p.toLinearMap 1 0 1 ≠ 0) :
    ∀ {i j k : ℕ}, i < k → structCoeff p.toLinearMap i j k = 0 := by
  suffices hmain : ∀ j, j < n → ∀ i k, i < k → structCoeff p.toLinearMap i j k = 0 by
    intro i j k hik; by_cases hj : j < n
    · exact hmain j hj i k hik
    · exact structCoeff_of_right_ge _ (Nat.le_of_not_lt hj)
  intro j; induction j using Nat.strongRecOn with
  | ind j ihj =>
    intro hjn
    rcases j with _ | _ | j₂
    · intro i k hik; exact structCoeff_eq_zero_of_add_lt p (by omega)
    · intro i k hik
      by_cases h1 : k = i + 1
      · rw [h1]; exact structCoeff_add_eq_zero_of_pos p hn hp Nat.zero_lt_one
      · exact structCoeff_eq_zero_of_add_lt p (by omega)
    · let j := j₂ + 2
      have hstep : ∀ t h, h + t = j → 1 ≤ h → ∀ i, structCoeff p.toLinearMap i j (i + h) = 0 := by
        intro t; induction t using Nat.strongRecOn with
        | ind t iht =>
          intro h ht hh1
          by_cases hhj : h = j
          · intro i; rw [hhj]; exact structCoeff_add_eq_zero_of_pos p hn hp (by omega)
          · have hrec : ∀ i < n,
                structCoeff p.toLinearMap i j (i + h) =
                  (if h = 1 then
                    structCoeff p.toLinearMap 0 j 1 * structCoeff p.toLinearMap i 0 i else 0) +
                  (if 1 ≤ i then
                    structCoeff p.toLinearMap 1 0 1 *
                      structCoeff p.toLinearMap (i - 1) j (i + h - 1) else 0) := by
              intro i hin
              rw [show i + h = 1 + (i + h - 1) by omega, structCoeff_add_eq p hin hjn 1 (i + h - 1)]
              have hz : ∀ a b c d, a + b = i → c + d = j →
                  ¬ (a = 0 ∧ c = j) → ¬ (a = 1 ∧ c = 0) →
                  structCoeff p.toLinearMap a c 1 *
                    structCoeff p.toLinearMap b d (i + h - 1) = 0 := by
                intro a b c d hab hcd hne1 hne2
                by_cases ha0 : a = 0
                · rw [ha0, ihj c (by omega) (by omega) 0 1 Nat.zero_lt_one, zero_mul]
                · by_cases hd : d < j
                  · rw [ihj d hd (by omega) b (i + h - 1) (by omega), mul_zero]
                  · have hc0 : c = 0 := by omega
                    have hd_eq : d = j := by omega
                    have ha2 : 2 ≤ a := by omega
                    rw [hd_eq, show i + h - 1 = b + (h + a - 1) by omega]
                    by_cases hgt : j < h + a - 1
                    · rw [structCoeff_eq_zero_of_add_lt p (by omega : b + j < b + (h + a - 1)),
                        mul_zero]
                    · rw [iht (j - (h + a - 1)) (by omega) (h + a - 1) (by omega) (by omega) b,
                        mul_zero]
              have h0_term : structCoeff p.toLinearMap 0 j 1 *
                    structCoeff p.toLinearMap i 0 (i + h - 1) =
                  if h = 1 then structCoeff p.toLinearMap 0 j 1 * structCoeff p.toLinearMap i 0 i
                  else 0 := by
                by_cases hh : h = 1
                · subst hh; simp
                · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hh,
                    structCoeff_eq_zero_of_add_lt p (by omega : i + 0 < i + h - 1), mul_zero]
              cases i with
              | zero =>
                rw [Finset.Nat.antidiagonal_zero, Finset.sum_singleton, Finset.sum_eq_single (j, 0)]
                · simpa using h0_term
                · intro cd hcd hne; exact hz 0 0 cd.1 cd.2 rfl (Finset.mem_antidiagonal.mp hcd)
                    (fun h1 ↦ hne (Prod.ext h1.2
                      (by have := Finset.mem_antidiagonal.mp hcd; omega)))
                    (by omega)
                · intro hm; exact absurd (Finset.mem_antidiagonal.mpr (by omega)) hm
              | succ i' =>
                rw [Finset.sum_eq_add (0, i' + 1) (1, i') (by simp)]
                · rw [Finset.sum_eq_single (j, 0), Finset.sum_eq_single (0, j)]
                  · rw [h0_term]; simp
                  · intro cd hcd hne; exact hz 1 i' cd.1 cd.2 (by omega)
                      (Finset.mem_antidiagonal.mp hcd) (by omega)
                      (fun h2 ↦ hne (Prod.ext h2.2
                        (by have := Finset.mem_antidiagonal.mp hcd; omega)))
                  · intro hm; exact absurd (Finset.mem_antidiagonal.mpr (by omega)) hm
                  · intro cd hcd hne; exact hz 0 (i' + 1) cd.1 cd.2 (by omega)
                      (Finset.mem_antidiagonal.mp hcd)
                      (fun h1 ↦ hne (Prod.ext h1.2
                        (by have := Finset.mem_antidiagonal.mp hcd; omega))) (by omega)
                  · intro hm; exact absurd (Finset.mem_antidiagonal.mpr (by omega)) hm
                · rintro ab hab ⟨hne1, hne2⟩
                  refine Finset.sum_eq_zero fun cd hcd ↦ hz ab.1 ab.2 cd.1 cd.2
                    (Finset.mem_antidiagonal.mp hab) (Finset.mem_antidiagonal.mp hcd)
                    (fun h1 ↦ hne1 (Prod.ext h1.1
                      (by have := Finset.mem_antidiagonal.mp hab; omega)))
                    (fun h2 ↦ hne2 (Prod.ext h2.1
                      (by have := Finset.mem_antidiagonal.mp hab; omega)))
                · intro hm; exact absurd (Finset.mem_antidiagonal.mpr (by omega)) hm
                · intro hm; exact absurd (Finset.mem_antidiagonal.mpr (by omega)) hm
            by_cases hh : h = 1
            · subst hh
              have hlin : ∀ i < n, structCoeff p.toLinearMap i j (i + 1) =
                  ((i + 1 : ℕ) : K) * structCoeff p.toLinearMap 0 j 1 *
                    structCoeff p.toLinearMap 1 0 1 ^ i := by
                intro i; induction i with
                | zero => intro _; simp
                | succ i' ihi =>
                  intro hi'; have h1 := hrec (i' + 1) hi'; have hi1 : 1 ≤ i' + 1 := Nat.succ_pos _
                  simp only [↓reduceIte, hi1, Nat.add_sub_cancel,
                    structCoeff_diag_zero p hi', ihi (by omega)] at h1
                  rw [h1]; push_cast; ring
              have h0 := hlin (n - 1) (by omega)
              rw [show n - 1 + 1 = n by omega, structCoeff_of_ge _ le_rfl] at h0
              have h0j : structCoeff p.toLinearMap 0 j 1 = 0 := by
                rcases mul_eq_zero.mp h0.symm with h1 | h2
                · exact (mul_eq_zero.mp h1).resolve_left (Nat.cast_ne_zero.mpr (by omega))
                · exact absurd h2 (pow_ne_zero _ hp)
              intro i; by_cases hin : i < n
              · rw [hlin i hin, h0j, mul_zero, zero_mul]
              · exact structCoeff_of_left_ge _ (Nat.le_of_not_lt hin)
            · intro i; induction i with
              | zero => simpa [hh] using hrec 0 (by omega)
              | succ i' ihi =>
                by_cases hin : i' + 1 < n
                · have h1 := hrec (i' + 1) hin; have hi1 : 1 ≤ i' + 1 := Nat.succ_pos _
                  simp only [hh, ↓reduceIte, zero_add, hi1, Nat.add_sub_cancel] at h1
                  rw [h1, show i' + 1 + h - 1 = i' + h by omega, ihi, mul_zero]
                · exact structCoeff_of_left_ge _ (Nat.le_of_not_lt hin)
      intro i k hik; by_cases hle : k - i ≤ j
      · rw [show k = i + (k - i) by omega]
        exact hstep (j - (k - i)) (k - i) (by omega) (by omega) i
      · exact structCoeff_eq_zero_of_add_lt p (by omega)

theorem structCoeff_eq_zero_of_lt_left [CharZero K]
    {p d : TruncPolyDual K n ⊗[K] TruncPolyDual K n →ₗc[K] TruncPolyDual K n}
    (hn : 2 ≤ n) (hreg : IsRegularQMagmaCoalgebra p d) {i j k : ℕ} (hik : i < k) :
    structCoeff p.toLinearMap i j k = 0 :=
  structCoeff_eq_zero_of_lt p hn ((isRegularQMagmaCoalgebra_iff_structCoeff p d hn).mp hreg).1 hik

theorem structCoeff_eq_zero_of_lt_right [CharZero K]
    {p d : TruncPolyDual K n ⊗[K] TruncPolyDual K n →ₗc[K] TruncPolyDual K n}
    (hn : 2 ≤ n) (hreg : IsRegularQMagmaCoalgebra p d) {i j k : ℕ} (hik : i < k) :
    structCoeff d.toLinearMap i j k = 0 :=
  structCoeff_eq_zero_of_lt d hn ((isRegularQMagmaCoalgebra_iff_structCoeff p d hn).mp hreg).2 hik

/-- Diagonal formula $p_{i1}^i = i \, p_{11}^1 (p_{10}^1)^{i-1}$ for $1 \le i < n$. -/
theorem structCoeff_one_diag [CharZero K]
    (p : TruncPolyDual K n ⊗[K] TruncPolyDual K n →ₗc[K] TruncPolyDual K n)
    (hn : 2 ≤ n) (hp : structCoeff p.toLinearMap 1 0 1 ≠ 0) :
    ∀ {i : ℕ}, 1 ≤ i → i < n →
      structCoeff p.toLinearMap i 1 i =
        (i : K) * structCoeff p.toLinearMap 1 1 1 * structCoeff p.toLinearMap 1 0 1 ^ (i - 1) := by
  intro i; induction i with
  | zero => intro h; omega
  | succ i' ih =>
    intro _ hin; cases i' with
    | zero => simp
    | succ i'' =>
      have hi1 : 1 ≤ i'' + 1 := Nat.succ_pos _
      have hadd := structCoeff_add_eq p hin (by omega : 1 < n) 1 (i'' + 1)
      rw [show 1 + (i'' + 1) = i'' + 1 + 1 by omega] at hadd
      rw [hadd, Finset.sum_eq_single (1, i'' + 1)]
      · rw [Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
        simp only [ih hi1 (by omega), structCoeff_diag_zero p (by omega : i'' + 1 < n),
          Nat.add_sub_cancel]
        have hpow : structCoeff p.toLinearMap 1 0 1 * structCoeff p.toLinearMap 1 0 1 ^ i'' =
            structCoeff p.toLinearMap 1 0 1 ^ (i'' + 1) := by rw [pow_succ']
        push_cast
        linear_combination (i'' + 1 : K) * structCoeff p.toLinearMap 1 1 1 * hpow
      · intro ab hab hne
        have hab' := Finset.mem_antidiagonal.mp hab
        have hne1 : ab.1 ≠ 1 := fun h1 ↦ hne (Prod.ext h1 (by omega))
        refine Finset.sum_eq_zero fun cd _ ↦ ?_
        by_cases ha0 : ab.1 = 0
        · rw [ha0, structCoeff_eq_zero_of_lt p hn hp Nat.zero_lt_one, zero_mul]
        · rw [structCoeff_eq_zero_of_lt p hn hp (by omega : ab.2 < i'' + 1), mul_zero]
      · intro hm; exact absurd (Finset.mem_antidiagonal.mpr (by omega)) hm

/-- Summary of the structure-constant identities satisfied by every regular $q$-magma coalgebra
on `TruncPolyDual K n` over a characteristic-zero field ($n \ge 2$). -/
theorem regularQMagma_summary [CharZero K]
    {p d : TruncPolyDual K n ⊗[K] TruncPolyDual K n →ₗc[K] TruncPolyDual K n}
    (hn : 2 ≤ n) (hreg : IsRegularQMagmaCoalgebra p d) :
    (∀ i j, structCoeff p.toLinearMap i j 0 = if i + j = 0 then 1 else 0) ∧
    (∀ i j, structCoeff d.toLinearMap i j 0 = if i + j = 0 then 1 else 0) ∧
    structCoeff p.toLinearMap 1 0 1 ≠ 0 ∧ structCoeff d.toLinearMap 1 0 1 ≠ 0 ∧
    (∀ i < n, structCoeff p.toLinearMap i 0 i = structCoeff p.toLinearMap 1 0 1 ^ i) ∧
    (∀ i < n, structCoeff d.toLinearMap i 0 i = structCoeff d.toLinearMap 1 0 1 ^ i) ∧
    (∀ i j k, i < k → structCoeff p.toLinearMap i j k = 0) ∧
    (∀ i j k, i < k → structCoeff d.toLinearMap i j k = 0) := by
  obtain ⟨hp, hd⟩ := (isRegularQMagmaCoalgebra_iff_structCoeff p d hn).mp hreg
  exact ⟨structCoeff_zero_eq_of_pos p (by omega), structCoeff_zero_eq_of_pos d (by omega),
    hp, hd, fun _ hi ↦ structCoeff_diag_zero p hi, fun _ hi ↦ structCoeff_diag_zero d hi,
    fun _ _ _ hik ↦ structCoeff_eq_zero_of_lt p hn hp hik,
    fun _ _ _ hik ↦ structCoeff_eq_zero_of_lt d hn hd hik⟩

end RegularityAndVanishing

end Papers.arxiv_2107_08340

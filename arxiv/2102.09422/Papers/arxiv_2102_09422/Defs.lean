module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steven R. Lippold, Mihai D. Staic, Alin
   Stancu, "Edge partitions of the complete graph and a determinant like function",
   arXiv:2102.09422v1, https://arxiv.org/abs/2102.09422, DOI:
   https://doi.org/10.1007/s00605-022-01721-1. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_09422.EdgePartitions
public import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.Tactic.FinCases

/-!
# Exterior-Like Graded Spaces $\Lambda^{S^2}_V$, Group Actions, and Determinant-Like Maps

Foundational definitions and algebraic API for upper-triangular index pairs, the tensor space
$\mathcal{T}^{S^2}_V(n + 1)$, the triangle-vanishing subspace $\mathcal{E}^{S^2}_V(n + 1)$, the
quotient space $\Lambda^{S^2}_V(n + 1)$, functoriality, vertex and general-linear actions,
edge-partition generators, and dual monomial and determinant-like multilinear and linear forms,
proved under standard Lean axioms.

## Main declarations
- `sym2LT`, `edgeEquivSym2LT`, `TensorS2`, `simpleTensorMatrix`, `distinguishedMatrix`,
  `distinguishedTensor`, `IdealS2`, `LambdaS2`, `LambdaS2.mkQ`, `LambdaS2.liftQ`,
  `LambdaS2.distinguished`, `TensorS2.mapLinear`, `LambdaS2.mapLinear`.
- `sym2LTPerm`, `permVertex`, `actGL`, `permBasis`, `LambdaS2.permVertex`, `LambdaS2.actGL`,
  `LambdaS2.actGL_comm_permVertex`.
- `partitionTensor`, `LambdaS2.partitionGen`, `partitionTensorBasis`, `partitionTensorEquiv`,
  `span_range_partitionTensor`, `LambdaS2.span_range_partitionGen`, `fin4SimpleTensorMatrix`,
  `partitionTensor_exampleK4Part1`, `partitionTensor_exampleK4Part2`,
  `partitionTensor_exampleK4Part3`.
- `monomialMultilinearMap`, `monomialLinearMap`, `detS2MultilinearOfSign`, `detS2OfSign`,
  `fin4CoordProdMultilinear`, `fin4CoordProd`, `detS2FinTwoMultilinear`, `detS2FinTwo`.

## Source correspondence
Anchored to `main.tex` (`arXiv:2102.09422v1`): Definition 1.1 (`defla`), Remark 1.4 (`rem14`),
Section 2 (Remark 2.3), Section 3.1 (Example 3.1), and Sections 5.1–5.2.
-/

public section

namespace Papers.arxiv_2102_09422

open SimpleGraph Finset
open scoped TensorProduct

section TensorAndQuotient

/-- Strictly upper-triangular index pairs `{(i, j) : Fin n × Fin n // i < j}` indexing $K_n$. -/
abbrev sym2LT (n : ℕ) : Type := { p : Fin n × Fin n // p.1 < p.2 }

/-- Canonical equivalence between the edges of $K_n$ and upper-triangular pairs `sym2LT n`. -/
def edgeEquivSym2LT (n : ℕ) : (⊤ : SimpleGraph (Fin n)).edgeSet ≃ sym2LT n where
  toFun e := ⟨Sym2.lift ⟨fun a b ↦ (min a b, max a b),
    fun a b ↦ Prod.ext (min_comm a b) (max_comm a b)⟩ e.1, by
      rcases e with ⟨e, he⟩; induction e using Sym2.inductionOn; exact min_lt_max.mpr he⟩
  invFun p := ⟨s(p.1.1, p.1.2), ne_of_lt p.2⟩
  left_inv e := by
    obtain ⟨e, he⟩ := e; induction e using Sym2.inductionOn with | hf a b =>
    apply Subtype.ext; rcases le_total a b with h | h
    · simp [min_eq_left h, max_eq_right h]
    · simp [min_eq_right h, max_eq_left h, Sym2.eq_swap]
  right_inv := fun ⟨⟨_, _⟩, hab⟩ ↦ Subtype.ext (by simp [min_eq_left hab.le, max_eq_right hab.le])
@[simp] theorem edgeEquivSym2LT_apply_mk {n : ℕ} {a b : Fin n} (hab : a ≠ b) :
    edgeEquivSym2LT n ⟨s(a, b), hab⟩ = ⟨(min a b, max a b), min_lt_max.mpr hab⟩ := by rfl
@[simp] theorem edgeEquivSym2LT_symm_apply {n : ℕ} (p : sym2LT n) :
    (edgeEquivSym2LT n).symm p = ⟨s(p.1.1, p.1.2), ne_of_lt p.2⟩ := by rfl
theorem edgeEquivSym2LT_apply_mk_of_lt {n : ℕ} {a b : Fin n} (hab : a < b) :
    edgeEquivSym2LT n ⟨s(a, b), ne_of_lt hab⟩ = ⟨(a, b), hab⟩ := by
  exact Subtype.ext (by simp [min_eq_left hab.le, max_eq_right hab.le])
theorem card_sym2LT (n : ℕ) : Fintype.card (sym2LT n) = n.choose 2 := by
  rw [← Fintype.card_congr (edgeEquivSym2LT n), card_edgeSet,
    card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]

/-- The tensor component $\mathcal{T}^{S^2}_V(n + 1) = V^{\otimes \binom{n}{2}}$, indexed by
`sym2LT n`. -/
abbrev TensorS2 (k V : Type*) [CommSemiring k] [AddCommMonoid V] [Module k V] (n : ℕ) : Type _ :=
  ⨂[k] _ : sym2LT n, V

section SimpleTensorAndFunctoriality
variable {k U V W : Type*} [CommSemiring k] [AddCommMonoid U] [AddCommMonoid V]
  [AddCommMonoid W] [Module k U] [Module k V] [Module k W]

/-- The simple tensor in `TensorS2 k V n` determined by `M : ∀ i j : Fin n, i < j → V`. -/
def simpleTensorMatrix {n : ℕ} (M : ∀ i j : Fin n, i < j → V) : TensorS2 k V n :=
  ⨂ₜ[k] p : sym2LT n, M p.1.1 p.1.2 p.2
theorem simpleTensorMatrix_def {n : ℕ} (M : ∀ i j : Fin n, i < j → V) :
    simpleTensorMatrix (k := k) M = ⨂ₜ[k] p : sym2LT n, M p.1.1 p.1.2 p.2 := by rfl

/-- Entries of the distinguished element $E_d \in \mathcal{T}^{S^2}_{V_d}(2d + 1)$ in basis `b`. -/
noncomputable def distinguishedMatrix {d : ℕ} (b : Module.Basis (Fin d) k V) :
    ∀ i j : Fin (2 * d), i < j → V :=
  fun i j _ ↦ b ⟨if i.val % 2 = j.val % 2 then j.val / 2 else i.val / 2, by split_ifs <;> omega⟩
theorem distinguishedMatrix_def {d : ℕ} (b : Module.Basis (Fin d) k V)
    (i j : Fin (2 * d)) (hij : i < j) : distinguishedMatrix b i j hij =
      b ⟨if i.val % 2 = j.val % 2 then j.val / 2 else i.val / 2, by split_ifs <;> omega⟩ := by rfl
@[simp] theorem distinguishedMatrix_apply_eq_mod {d : ℕ} (b : Module.Basis (Fin d) k V)
    {i j : Fin (2 * d)} (hij : i < j) (hmod : i.val % 2 = j.val % 2) :
    distinguishedMatrix b i j hij = b ⟨j.val / 2, by omega⟩ := by simp [distinguishedMatrix, hmod]
@[simp] theorem distinguishedMatrix_apply_ne_mod {d : ℕ} (b : Module.Basis (Fin d) k V)
    {i j : Fin (2 * d)} (hij : i < j) (hmod : i.val % 2 ≠ j.val % 2) :
    distinguishedMatrix b i j hij = b ⟨i.val / 2, by omega⟩ := by simp [distinguishedMatrix, hmod]

/-- The distinguished element $E_d \in \mathcal{T}^{S^2}_{V_d}(2d + 1)$ with respect to `b`. -/
noncomputable def distinguishedTensor {d : ℕ} (b : Module.Basis (Fin d) k V) :
    TensorS2 k V (2 * d) := simpleTensorMatrix (distinguishedMatrix b)
theorem distinguishedTensor_def {d : ℕ} (b : Module.Basis (Fin d) k V) :
    distinguishedTensor b = simpleTensorMatrix (distinguishedMatrix b) := by rfl

/-- Functoriality of `TensorS2` along any `k`-linear map. -/
def TensorS2.mapLinear {n : ℕ} (L : V →ₗ[k] W) : TensorS2 k V n →ₗ[k] TensorS2 k W n :=
  PiTensorProduct.map (fun _ : sym2LT n ↦ L)
theorem TensorS2.mapLinear_def {n : ℕ} (L : V →ₗ[k] W) :
    TensorS2.mapLinear (n := n) L = PiTensorProduct.map (fun _ : sym2LT n ↦ L) := by rfl
@[simp] theorem TensorS2.mapLinear_tprod {n : ℕ} (L : V →ₗ[k] W) (f : sym2LT n → V) :
    TensorS2.mapLinear L (⨂ₜ[k] p, f p) = ⨂ₜ[k] p, L (f p) := by exact PiTensorProduct.map_tprod _ f
@[simp] theorem TensorS2.mapLinear_simpleTensorMatrix {n : ℕ} (L : V →ₗ[k] W)
    (M : ∀ i j : Fin n, i < j → V) : TensorS2.mapLinear L (simpleTensorMatrix (k := k) M) =
      simpleTensorMatrix (fun i j hij ↦ L (M i j hij)) := by exact PiTensorProduct.map_tprod _ _
@[simp] theorem TensorS2.mapLinear_id {n : ℕ} : TensorS2.mapLinear (LinearMap.id : V →ₗ[k] V) =
    (LinearMap.id : TensorS2 k V n →ₗ[k] TensorS2 k V n) := by exact PiTensorProduct.map_one
theorem TensorS2.mapLinear_comp {n : ℕ} (L₂ : V →ₗ[k] W) (L₁ : U →ₗ[k] V) :
    TensorS2.mapLinear (n := n) (L₂.comp L₁) =
      (TensorS2.mapLinear (n := n) L₂).comp (TensorS2.mapLinear (n := n) L₁) := by
  exact PiTensorProduct.map_comp _ _
end SimpleTensorAndFunctoriality

/-- The subspace $\mathcal{E}^{S^2}_V(n + 1) \subseteq \mathcal{T}^{S^2}_V(n + 1)$ generated by
simple tensors having three equal entries on some triangle $(i, j, l)$ with $i < j < l$. -/
def IdealS2 (k V : Type*) [CommRing k] [AddCommGroup V] [Module k V] (n : ℕ) :
    Submodule k (TensorS2 k V n) :=
  Submodule.span k { t | ∃ (M : ∀ i j : Fin n, i < j → V), t = simpleTensorMatrix M ∧
    ∃ (i j l : Fin n) (hij : i < j) (hjl : j < l),
      M i j hij = M i l (hij.trans hjl) ∧ M i l (hij.trans hjl) = M j l hjl }
theorem IdealS2_def (k V : Type*) [CommRing k] [AddCommGroup V] [Module k V] (n : ℕ) :
    IdealS2 k V n = Submodule.span k { t | ∃ (M : ∀ i j : Fin n, i < j → V),
      t = simpleTensorMatrix M ∧ ∃ (i j l : Fin n) (hij : i < j) (hjl : j < l),
        M i j hij = M i l (hij.trans hjl) ∧ M i l (hij.trans hjl) = M j l hjl } := by rfl
theorem simpleTensorMatrix_mem_idealS2 {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    {n : ℕ} {M : ∀ i j : Fin n, i < j → V} {i j l : Fin n} (hij : i < j) (hjl : j < l)
    (h₁ : M i j hij = M i l (hij.trans hjl)) (h₂ : M i l (hij.trans hjl) = M j l hjl) :
    simpleTensorMatrix (k := k) M ∈ IdealS2 k V n := by
  exact Submodule.subset_span ⟨M, rfl, i, j, l, hij, hjl, h₁, h₂⟩
theorem tprod_mem_idealS2 {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V] {n : ℕ}
    {f : sym2LT n → V} {i j l : Fin n} (hij : i < j) (hjl : j < l)
    (h₁ : f ⟨(i, j), hij⟩ = f ⟨(i, l), hij.trans hjl⟩)
    (h₂ : f ⟨(i, l), hij.trans hjl⟩ = f ⟨(j, l), hjl⟩) :
    (⨂ₜ[k] p : sym2LT n, f p) ∈ IdealS2 k V n := by
  exact simpleTensorMatrix_mem_idealS2 (M := fun a b hab ↦ f ⟨(a, b), hab⟩) hij hjl h₁ h₂
theorem IdealS2_map_le {k V W : Type*} [CommRing k] [AddCommGroup V] [AddCommGroup W]
    [Module k V] [Module k W] {n : ℕ} (L : V →ₗ[k] W) :
    (IdealS2 k V n).map (TensorS2.mapLinear L) ≤ IdealS2 k W n := by
  rw [IdealS2_def, Submodule.map_span_le]; rintro _ ⟨M, rfl, i, j, l, hij, hjl, h₁, h₂⟩
  rw [TensorS2.mapLinear_simpleTensorMatrix]
  exact simpleTensorMatrix_mem_idealS2 hij hjl (congrArg L h₁) (congrArg L h₂)

/-- The quotient graded component
$\Lambda^{S^2}_V(n + 1) = \mathcal{T}^{S^2}_V(n + 1) / \mathcal{E}^{S^2}_V(n + 1)$. -/
abbrev LambdaS2 (k V : Type*) [CommRing k] [AddCommGroup V] [Module k V] (n : ℕ) : Type _ :=
  TensorS2 k V n ⧸ IdealS2 k V n

namespace LambdaS2
/-- The canonical quotient linear map `TensorS2 k V n →ₗ[k] LambdaS2 k V n`. -/
def mkQ (k V : Type*) [CommRing k] [AddCommGroup V] [Module k V] (n : ℕ) :
    TensorS2 k V n →ₗ[k] LambdaS2 k V n := (IdealS2 k V n).mkQ
theorem mkQ_def (k V : Type*) [CommRing k] [AddCommGroup V] [Module k V] (n : ℕ) :
    mkQ k V n = (IdealS2 k V n).mkQ := by rfl

section QuotientAPI
variable {k U V W : Type*} [CommRing k] [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
  [Module k U] [Module k V] [Module k W]
@[simp] theorem mkQ_eq_zero_iff {n : ℕ} (x : TensorS2 k V n) :
    mkQ k V n x = 0 ↔ x ∈ IdealS2 k V n := by exact Submodule.Quotient.mk_eq_zero _
theorem mkQ_eq_iff {n : ℕ} (x y : TensorS2 k V n) :
    mkQ k V n x = mkQ k V n y ↔ x - y ∈ IdealS2 k V n := by
  rw [← sub_eq_zero, ← map_sub, mkQ_eq_zero_iff]
theorem mkQ_surjective (n : ℕ) : Function.Surjective (mkQ k V n) := by
  exact Submodule.Quotient.mk_surjective _

/-- Descend a linear map on `TensorS2 k V n` vanishing on `IdealS2 k V n` to `LambdaS2 k V n`. -/
def liftQ {n : ℕ} (f : TensorS2 k V n →ₗ[k] W) (hf : IdealS2 k V n ≤ LinearMap.ker f) :
    LambdaS2 k V n →ₗ[k] W := (IdealS2 k V n).liftQ f hf
theorem liftQ_def {n : ℕ} (f : TensorS2 k V n →ₗ[k] W) (hf : IdealS2 k V n ≤ LinearMap.ker f) :
    liftQ f hf = (IdealS2 k V n).liftQ f hf := by rfl
@[simp] theorem liftQ_mkQ {n : ℕ} (f : TensorS2 k V n →ₗ[k] W)
    (hf : IdealS2 k V n ≤ LinearMap.ker f) (x : TensorS2 k V n) :
    liftQ f hf (mkQ k V n x) = f x := by exact Submodule.liftQ_apply _ _ _

/-- The image of the distinguished element $E_d$ in $\Lambda^{S^2}_V(2d + 1)$. -/
noncomputable def distinguished {d : ℕ} (b : Module.Basis (Fin d) k V) : LambdaS2 k V (2 * d) :=
  mkQ k V (2 * d) (distinguishedTensor b)
theorem distinguished_def {d : ℕ} (b : Module.Basis (Fin d) k V) :
    distinguished b = mkQ k V (2 * d) (distinguishedTensor b) := by rfl

/-- Functorial linear map on `LambdaS2` induced by `L : V →ₗ[k] W`. -/
def mapLinear {n : ℕ} (L : V →ₗ[k] W) : LambdaS2 k V n →ₗ[k] LambdaS2 k W n :=
  Submodule.mapQ (IdealS2 k V n) (IdealS2 k W n) (TensorS2.mapLinear L)
    (Submodule.map_le_iff_le_comap.mp (IdealS2_map_le L))
theorem mapLinear_def {n : ℕ} (L : V →ₗ[k] W) :
    mapLinear (n := n) L = Submodule.mapQ (IdealS2 k V n) (IdealS2 k W n) (TensorS2.mapLinear L)
      (Submodule.map_le_iff_le_comap.mp (IdealS2_map_le L)) := by rfl
@[simp] theorem mapLinear_mkQ {n : ℕ} (L : V →ₗ[k] W) (x : TensorS2 k V n) :
    mapLinear L (mkQ k V n x) = mkQ k W n (TensorS2.mapLinear L x) := by rfl
@[simp] theorem mapLinear_id {n : ℕ} : mapLinear (LinearMap.id : V →ₗ[k] V) =
    (LinearMap.id : LambdaS2 k V n →ₗ[k] LambdaS2 k V n) := by
  apply LinearMap.ext; intro x; obtain ⟨x, rfl⟩ := mkQ_surjective (k := k) (V := V) n x; simp
theorem mapLinear_comp {n : ℕ} (L₂ : V →ₗ[k] W) (L₁ : U →ₗ[k] V) :
    mapLinear (n := n) (L₂.comp L₁) = (mapLinear (n := n) L₂).comp (mapLinear (n := n) L₁) := by
  apply LinearMap.ext; intro x
  obtain ⟨x, rfl⟩ := mkQ_surjective (k := k) (V := U) n x; simp [TensorS2.mapLinear_comp]
end QuotientAPI
end LambdaS2
end TensorAndQuotient

section GroupActions
variable {k V : Type*} [CommSemiring k] [AddCommMonoid V] [Module k V]

/-- Induced permutation of upper-triangular pairs `sym2LT n` from `σ : Equiv.Perm (Fin n)`. -/
def sym2LTPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) : Equiv.Perm (sym2LT n) :=
  (edgeEquivSym2LT n).symm.trans ((Iso.completeGraph σ).mapEdgeSet.trans (edgeEquivSym2LT n))
theorem sym2LTPerm_def {n : ℕ} (σ : Equiv.Perm (Fin n)) : sym2LTPerm σ =
    (edgeEquivSym2LT n).symm.trans ((Iso.completeGraph σ).mapEdgeSet.trans (edgeEquivSym2LT n)) :=
  by rfl
@[simp] theorem sym2LTPerm_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (p : sym2LT n) :
    sym2LTPerm σ p = ⟨(min (σ p.1.1) (σ p.1.2), max (σ p.1.1) (σ p.1.2)),
      min_lt_max.mpr (σ.injective.ne (ne_of_lt p.2))⟩ := by rfl
@[simp] theorem sym2LTPerm_symm_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (p : sym2LT n) :
    (sym2LTPerm σ).symm p = ⟨(min (σ⁻¹ p.1.1) (σ⁻¹ p.1.2), max (σ⁻¹ p.1.1) (σ⁻¹ p.1.2)),
      min_lt_max.mpr (σ⁻¹.injective.ne (ne_of_lt p.2))⟩ := by rfl
private lemma completeGraph_mapEdgeSet_symm_coe {n : ℕ} (σ : Equiv.Perm (Fin n))
    (e : (⊤ : SimpleGraph (Fin n)).edgeSet) :
    ((Iso.completeGraph σ).mapEdgeSet.symm e).1 = e.1.map σ.symm := rfl
theorem sym2LTPerm_one (n : ℕ) : sym2LTPerm (1 : Equiv.Perm (Fin n)) = 1 := by
  apply Equiv.ext; rintro ⟨⟨a, b⟩, hab⟩
  rw [sym2LTPerm_apply]; apply Subtype.ext; simp [min_eq_left hab.le, max_eq_right hab.le]
theorem sym2LTPerm_mul {n : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin n)) :
    sym2LTPerm (σ₁ * σ₂) = (sym2LTPerm σ₂).trans (sym2LTPerm σ₁) := by
  apply Equiv.ext; rintro ⟨⟨a, b⟩, hab⟩
  simp only [Equiv.trans_apply, sym2LTPerm_apply, Equiv.Perm.coe_mul, Function.comp_apply]
  apply Subtype.ext; rcases le_total (σ₂ a) (σ₂ b) with h | h
  · simp [min_eq_left h, max_eq_right h]
  · simp [min_eq_right h, max_eq_left h, min_comm, max_comm]
theorem sym2LTPerm_symm_eq {n : ℕ} (σ : Equiv.Perm (Fin n)) (p : sym2LT n) :
    (edgeEquivSym2LT n).symm ((sym2LTPerm σ).symm p) =
      (Iso.completeGraph σ).mapEdgeSet.symm ((edgeEquivSym2LT n).symm p) := by
  simp only [sym2LTPerm_def, Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.symm_apply_apply]

/-- The vertex-permutation linear equivalence `σ ⇀ ·` on `TensorS2 k V n`. -/
def permVertex {n : ℕ} (σ : Equiv.Perm (Fin n)) : TensorS2 k V n ≃ₗ[k] TensorS2 k V n :=
  PiTensorProduct.reindex k (fun _ : sym2LT n ↦ V) (sym2LTPerm σ)
theorem permVertex_def {n : ℕ} (σ : Equiv.Perm (Fin n)) : permVertex (k := k) (V := V) σ =
    PiTensorProduct.reindex k (fun _ : sym2LT n ↦ V) (sym2LTPerm σ) := by rfl
@[simp] theorem permVertex_one {n : ℕ} :
    permVertex (k := k) (V := V) (1 : Equiv.Perm (Fin n)) = LinearEquiv.refl k _ := by
  rw [permVertex_def, sym2LTPerm_one]; exact PiTensorProduct.reindex_refl
@[simp] theorem permVertex_mul {n : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin n)) :
    permVertex (k := k) (V := V) (σ₁ * σ₂) = (permVertex σ₂).trans (permVertex σ₁) := by
  rw [permVertex_def, sym2LTPerm_mul]; exact (PiTensorProduct.reindex_trans _ _).symm
@[simp] theorem permVertex_tprod {n : ℕ} (σ : Equiv.Perm (Fin n)) (f : sym2LT n → V) :
    permVertex (k := k) σ (⨂ₜ[k] p, f p) = ⨂ₜ[k] p, f ((sym2LTPerm σ).symm p) := by
  exact PiTensorProduct.reindex_tprod (sym2LTPerm σ) f
@[simp] theorem permVertex_simpleTensorMatrix {n : ℕ} (σ : Equiv.Perm (Fin n))
    (M : ∀ i j : Fin n, i < j → V) : permVertex (k := k) σ (simpleTensorMatrix M) =
      simpleTensorMatrix (fun i j hij ↦ M (min (σ⁻¹ i) (σ⁻¹ j)) (max (σ⁻¹ i) (σ⁻¹ j))
        (min_lt_max.mpr (σ⁻¹.injective.ne (ne_of_lt hij)))) := by simp [simpleTensorMatrix]
@[simp] theorem permVertex_symm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (permVertex (k := k) (V := V) σ).symm = permVertex σ⁻¹ := by
  ext x; apply (permVertex (k := k) σ).injective; rw [LinearEquiv.apply_symm_apply]
  have h := LinearEquiv.congr_fun (permVertex_mul (k := k) (V := V) σ σ⁻¹) x
  rw [mul_inv_cancel, permVertex_one] at h; simpa using h
/-- Vertex-permutation `DistribMulAction` of `Equiv.Perm (Fin n)` on `TensorS2 k V n`. -/
@[instance_reducible]
def permVertexDistribMulAction {n : ℕ} :
    DistribMulAction (Equiv.Perm (Fin n)) (TensorS2 k V n) :=
  { smul := fun σ x ↦ permVertex σ x, one_smul := LinearEquiv.congr_fun permVertex_one,
    mul_smul := fun σ₁ σ₂ ↦ LinearEquiv.congr_fun (permVertex_mul σ₁ σ₂),
    smul_zero := fun _ ↦ map_zero _, smul_add := fun _ ↦ map_add _ }
scoped[Papers.arxiv_2102_09422.TensorActions] attribute [instance]
  Papers.arxiv_2102_09422.permVertexDistribMulAction
section TensorVertexSmul
open scoped Papers.arxiv_2102_09422.TensorActions
/-- Scalar compatibility of `k` and `Equiv.Perm (Fin n)` on `TensorS2 k V n`. -/
theorem permVertexSMulCommClass {n : ℕ} :
    SMulCommClass k (Equiv.Perm (Fin n)) (TensorS2 k V n) :=
  ⟨fun r σ x ↦ ((permVertex σ).map_smul r x).symm⟩
/-- Definition of `•` for the scoped vertex-permutation action on `TensorS2 k V n`. -/
theorem permVertex_smul_def {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : TensorS2 k V n) :
    σ • x = permVertex σ x := by rfl
end TensorVertexSmul
scoped[Papers.arxiv_2102_09422.TensorActions] attribute [instance]
  Papers.arxiv_2102_09422.permVertexSMulCommClass
scoped[Papers.arxiv_2102_09422.TensorActions]
  attribute [simp] Papers.arxiv_2102_09422.permVertex_smul_def

/-- The diagonal action of `End_k(V)` on `TensorS2 k V n`. -/
def actGL {n : ℕ} (T : V →ₗ[k] V) : TensorS2 k V n →ₗ[k] TensorS2 k V n := TensorS2.mapLinear T
theorem actGL_def {n : ℕ} (T : V →ₗ[k] V) :
    actGL (k := k) (n := n) T = TensorS2.mapLinear T := by rfl
@[simp] theorem actGL_tprod {n : ℕ} (T : V →ₗ[k] V) (f : sym2LT n → V) :
    actGL (k := k) T (⨂ₜ[k] p, f p) = ⨂ₜ[k] p, T (f p) := by exact TensorS2.mapLinear_tprod T f
@[simp] theorem actGL_simpleTensorMatrix {n : ℕ} (T : V →ₗ[k] V) (M : ∀ i j : Fin n, i < j → V) :
    actGL (k := k) T (simpleTensorMatrix M) =
      simpleTensorMatrix (fun i j hij ↦ T (M i j hij)) := by
  exact TensorS2.mapLinear_simpleTensorMatrix T M
@[simp] theorem actGL_one {n : ℕ} : actGL (1 : V →ₗ[k] V) =
    (1 : TensorS2 k V n →ₗ[k] TensorS2 k V n) := by exact TensorS2.mapLinear_id
theorem actGL_mul {n : ℕ} (T₁ T₂ : V →ₗ[k] V) :
    actGL (T₁ * T₂) = (actGL (n := n) T₁) * (actGL (n := n) T₂) := by
  exact TensorS2.mapLinear_comp T₁ T₂
/-- Diagonal `End_k(V)` `DistribMulAction` on `TensorS2 k V n`. -/
@[instance_reducible]
def actGLDistribMulAction {n : ℕ} : DistribMulAction (V →ₗ[k] V) (TensorS2 k V n) :=
  { smul := fun T x ↦ actGL T x, one_smul := LinearMap.congr_fun actGL_one,
    mul_smul := fun T₁ T₂ ↦ LinearMap.congr_fun (actGL_mul T₁ T₂),
    smul_zero := fun _ ↦ map_zero _, smul_add := fun _ ↦ map_add _ }
scoped[Papers.arxiv_2102_09422.TensorActions] attribute [instance]
  Papers.arxiv_2102_09422.actGLDistribMulAction
section TensorGLSmul
open scoped Papers.arxiv_2102_09422.TensorActions
/-- Scalar compatibility of `k` and `End_k(V)` on `TensorS2 k V n`. -/
theorem actGLSMulCommClass {n : ℕ} : SMulCommClass k (V →ₗ[k] V) (TensorS2 k V n) :=
  ⟨fun r T x ↦ ((actGL T).map_smul r x).symm⟩
/-- Definition of `•` for the scoped `End_k(V)` action on `TensorS2 k V n`. -/
theorem actGL_smul_def {n : ℕ} (T : V →ₗ[k] V) (x : TensorS2 k V n) :
    T • x = actGL T x := by rfl
end TensorGLSmul
scoped[Papers.arxiv_2102_09422.TensorActions] attribute [instance]
  Papers.arxiv_2102_09422.actGLSMulCommClass
scoped[Papers.arxiv_2102_09422.TensorActions]
  attribute [simp] Papers.arxiv_2102_09422.actGL_smul_def
theorem actGL_comm_permVertex {n : ℕ} (T : V →ₗ[k] V) (σ : Equiv.Perm (Fin n))
    (x : TensorS2 k V n) : actGL T (permVertex σ x) = permVertex σ (actGL T x) := by
  exact PiTensorProduct.map_reindex (fun _ ↦ T) (sym2LTPerm σ) x

/-- The basis-permutation endomorphism `b i ↦ b (τ i)` for `τ : Equiv.Perm (Fin d)`. -/
noncomputable def permBasis {d : ℕ} (b : Module.Basis (Fin d) k V) (τ : Equiv.Perm (Fin d)) :
    V →ₗ[k] V := b.constr k fun i ↦ b (τ i)
theorem permBasis_def {d : ℕ} (b : Module.Basis (Fin d) k V) (τ : Equiv.Perm (Fin d)) :
    permBasis b τ = b.constr k (fun i ↦ b (τ i)) := by rfl
@[simp] theorem permBasis_apply {d : ℕ} (b : Module.Basis (Fin d) k V) (τ : Equiv.Perm (Fin d))
    (i : Fin d) : permBasis b τ (b i) = b (τ i) := by exact b.constr_basis k _ i
@[simp] theorem permBasis_one {d : ℕ} (b : Module.Basis (Fin d) k V) : permBasis b 1 = 1 := by
  exact b.ext fun i ↦ by simp
theorem permBasis_mul {d : ℕ} (b : Module.Basis (Fin d) k V) (τ₁ τ₂ : Equiv.Perm (Fin d)) :
    permBasis b (τ₁ * τ₂) = permBasis b τ₁ * permBasis b τ₂ := by
  exact b.ext fun i ↦ by simp [mul_apply_eq_comp, Equiv.Perm.coe_mul]
end GroupActions

section QuotientActions
variable {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]

private lemma exists_sorted_triple {α : Type*} [LinearOrder α] {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : ∃ x y z : α, x < y ∧ y < z ∧
      x ∈ ({a, b, c} : Set α) ∧ y ∈ ({a, b, c} : Set α) ∧ z ∈ ({a, b, c} : Set α) := by
  rcases hab.lt_or_gt with h1 | h1 <;> rcases hbc.lt_or_gt with h2 | h2 <;>
    rcases hac.lt_or_gt with h3 | h3
  · exact ⟨a, b, c, h1, h2, by simp⟩
  · exact (lt_asymm (h1.trans h2) h3).elim
  · exact ⟨a, c, b, h3, h2, by simp⟩
  · exact ⟨c, a, b, h3, h1, by simp⟩
  · exact ⟨b, a, c, h1, h3, by simp⟩
  · exact ⟨b, c, a, h2, h3, by simp⟩
  · exact (lt_asymm (h2.trans h1) h3).elim
  · exact ⟨c, b, a, h2, h1, by simp⟩
theorem IdealS2_map_permVertex_le {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (IdealS2 k V n).map (permVertex (k := k) (V := V) σ).toLinearMap ≤ IdealS2 k V n := by
  rw [IdealS2_def, Submodule.map_span_le]; rintro _ ⟨M, rfl, i, j, l, hij, hjl, h₁, h₂⟩
  rw [LinearEquiv.coe_toLinearMap, permVertex_simpleTensorMatrix]
  have hil : i < l := hij.trans hjl
  let M' : ∀ a b : Fin n, a < b → V := fun a b hab ↦ M (min (σ⁻¹ a) (σ⁻¹ b)) (max (σ⁻¹ a) (σ⁻¹ b))
    (min_lt_max.mpr (σ⁻¹.injective.ne (ne_of_lt hab)))
  have hval : ∀ {u v : Fin n} (huv : u < v), u ∈ ({σ i, σ j, σ l} : Set (Fin n)) →
      v ∈ ({σ i, σ j, σ l} : Set (Fin n)) → M' u v huv = M i j hij := by
    intro u v huv hu hv; have hne : u ≠ v := ne_of_lt huv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
    all_goals first | exact absurd rfl hne | simp [M', hij.le, hil.le, hjl.le, h₁, h₂]
  obtain ⟨x, y, z, hxy, hyz, hx, hy, hz⟩ := exists_sorted_triple
    (σ.injective.ne (ne_of_lt hij)) (σ.injective.ne (ne_of_lt hil)) (σ.injective.ne (ne_of_lt hjl))
  exact simpleTensorMatrix_mem_idealS2 hxy hyz
    ((hval hxy hx hy).trans (hval (hxy.trans hyz) hx hz).symm)
    ((hval (hxy.trans hyz) hx hz).trans (hval hyz hy hz).symm)
theorem IdealS2_map_permVertex {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Submodule.map (permVertex (k := k) (V := V) σ : TensorS2 k V n →ₗ[k] TensorS2 k V n)
      (IdealS2 k V n) = IdealS2 k V n := by
  refine le_antisymm (IdealS2_map_permVertex_le σ) fun x hx ↦
    ⟨permVertex σ⁻¹ x, IdealS2_map_permVertex_le (k := k) (V := V) σ⁻¹ ⟨x, hx, rfl⟩, ?_⟩
  have h := LinearEquiv.congr_fun (permVertex_mul (k := k) (V := V) σ σ⁻¹) x
  rw [mul_inv_cancel, permVertex_one] at h; simpa using h.symm

namespace LambdaS2

/-- Vertex-permutation linear equivalence `σ ⇀ ·` descended to `LambdaS2 k V n`. -/
def permVertex {n : ℕ} (σ : Equiv.Perm (Fin n)) : LambdaS2 k V n ≃ₗ[k] LambdaS2 k V n :=
  Submodule.Quotient.equiv (IdealS2 k V n) (IdealS2 k V n)
    (Papers.arxiv_2102_09422.permVertex σ) (IdealS2_map_permVertex σ)
@[simp] theorem permVertex_mkQ {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : TensorS2 k V n) :
    permVertex (k := k) (V := V) σ (mkQ k V n x) =
      mkQ k V n (Papers.arxiv_2102_09422.permVertex σ x) := by simp [permVertex, mkQ]
@[simp] theorem permVertex_one {n : ℕ} :
    permVertex (k := k) (V := V) (1 : Equiv.Perm (Fin n)) = LinearEquiv.refl k _ := by
  ext x; obtain ⟨x, rfl⟩ := mkQ_surjective (k := k) (V := V) n x; simp
@[simp] theorem permVertex_mul {n : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin n)) :
    permVertex (k := k) (V := V) (σ₁ * σ₂) = (permVertex σ₂).trans (permVertex σ₁) := by
  ext x; obtain ⟨x, rfl⟩ := mkQ_surjective (k := k) (V := V) n x
  simp [Papers.arxiv_2102_09422.permVertex_mul]
@[simp] theorem permVertex_symm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (permVertex (k := k) (V := V) σ).symm = permVertex σ⁻¹ := by
  ext x; apply (permVertex (k := k) (V := V) σ).injective; rw [LinearEquiv.apply_symm_apply]
  have h := LinearEquiv.congr_fun (permVertex_mul (k := k) (V := V) σ σ⁻¹) x
  rw [mul_inv_cancel, permVertex_one] at h; simpa using h
/-- Vertex-permutation `DistribMulAction` of `Equiv.Perm (Fin n)` on `LambdaS2 k V n`. -/
@[instance_reducible]
def permVertexDistribMulAction {n : ℕ} :
    DistribMulAction (Equiv.Perm (Fin n)) (LambdaS2 k V n) :=
  { smul := fun σ x ↦ permVertex (k := k) (V := V) σ x,
    one_smul := LinearEquiv.congr_fun permVertex_one,
    mul_smul := fun σ₁ σ₂ ↦ LinearEquiv.congr_fun (permVertex_mul σ₁ σ₂),
    smul_zero := fun _ ↦ map_zero _, smul_add := fun _ ↦ map_add _ }
scoped[Papers.arxiv_2102_09422.TensorActions] attribute [instance]
  Papers.arxiv_2102_09422.LambdaS2.permVertexDistribMulAction
section LambdaVertexSmul
open scoped Papers.arxiv_2102_09422.TensorActions
/-- Scalar compatibility of `k` and `Equiv.Perm (Fin n)` on `LambdaS2 k V n`. -/
theorem permVertexSMulCommClass {n : ℕ} :
    SMulCommClass k (Equiv.Perm (Fin n)) (LambdaS2 k V n) :=
  ⟨fun r σ x ↦ ((permVertex (k := k) (V := V) σ).map_smul r x).symm⟩
/-- Definition of `•` for the scoped vertex-permutation action on `LambdaS2 k V n`. -/
theorem permVertex_smul_def {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : LambdaS2 k V n) :
    σ • x = permVertex (k := k) (V := V) σ x := by rfl
end LambdaVertexSmul
scoped[Papers.arxiv_2102_09422.TensorActions] attribute [instance]
  Papers.arxiv_2102_09422.LambdaS2.permVertexSMulCommClass
scoped[Papers.arxiv_2102_09422.TensorActions]
  attribute [simp] Papers.arxiv_2102_09422.LambdaS2.permVertex_smul_def

/-- Diagonal `End_k(V)` action descended to `LambdaS2 k V n`. -/
def actGL {n : ℕ} (T : V →ₗ[k] V) : LambdaS2 k V n →ₗ[k] LambdaS2 k V n := mapLinear T
theorem actGL_def {n : ℕ} (T : V →ₗ[k] V) : actGL (k := k) (n := n) T = mapLinear T := by rfl
@[simp] theorem actGL_mkQ {n : ℕ} (T : V →ₗ[k] V) (x : TensorS2 k V n) :
    actGL T (mkQ k V n x) = mkQ k V n (Papers.arxiv_2102_09422.actGL T x) := by
  simp [actGL, Papers.arxiv_2102_09422.actGL_def]
@[simp] theorem actGL_one {n : ℕ} :
    actGL (1 : V →ₗ[k] V) = (1 : LambdaS2 k V n →ₗ[k] LambdaS2 k V n) := by exact mapLinear_id
theorem actGL_mul {n : ℕ} (T₁ T₂ : V →ₗ[k] V) :
    actGL (T₁ * T₂) = (actGL (n := n) T₁) * (actGL (n := n) T₂) := by exact mapLinear_comp T₁ T₂
/-- Diagonal `End_k(V)` `DistribMulAction` on `LambdaS2 k V n`. -/
@[instance_reducible]
def actGLDistribMulAction {n : ℕ} : DistribMulAction (V →ₗ[k] V) (LambdaS2 k V n) :=
  { smul := fun T x ↦ actGL T x, one_smul := LinearMap.congr_fun actGL_one,
    mul_smul := fun T₁ T₂ ↦ LinearMap.congr_fun (actGL_mul T₁ T₂),
    smul_zero := fun _ ↦ map_zero _, smul_add := fun _ ↦ map_add _ }
scoped[Papers.arxiv_2102_09422.TensorActions] attribute [instance]
  Papers.arxiv_2102_09422.LambdaS2.actGLDistribMulAction
section LambdaGLSmul
open scoped Papers.arxiv_2102_09422.TensorActions
/-- Scalar compatibility of `k` and `End_k(V)` on `LambdaS2 k V n`. -/
theorem actGLSMulCommClass {n : ℕ} : SMulCommClass k (V →ₗ[k] V) (LambdaS2 k V n) :=
  ⟨fun r T x ↦ ((actGL T).map_smul r x).symm⟩
/-- Definition of `•` for the scoped `End_k(V)` action on `LambdaS2 k V n`. -/
theorem actGL_smul_def {n : ℕ} (T : V →ₗ[k] V) (x : LambdaS2 k V n) :
    T • x = actGL T x := by rfl
end LambdaGLSmul
scoped[Papers.arxiv_2102_09422.TensorActions] attribute [instance]
  Papers.arxiv_2102_09422.LambdaS2.actGLSMulCommClass
scoped[Papers.arxiv_2102_09422.TensorActions]
  attribute [simp] Papers.arxiv_2102_09422.LambdaS2.actGL_smul_def
theorem actGL_comm_permVertex {n : ℕ} (T : V →ₗ[k] V) (σ : Equiv.Perm (Fin n))
    (x : LambdaS2 k V n) :
    actGL T (permVertex (k := k) (V := V) σ x) = permVertex (k := k) (V := V) σ (actGL T x) := by
  obtain ⟨x, rfl⟩ := mkQ_surjective (k := k) (V := V) n x
  simp [Papers.arxiv_2102_09422.actGL_comm_permVertex]
theorem permBasis_comm_permVertex {d n : ℕ} (b : Module.Basis (Fin d) k V)
    (τ : Equiv.Perm (Fin d)) (σ : Equiv.Perm (Fin n)) (x : LambdaS2 k V n) :
    actGL (permBasis b τ) (permVertex (k := k) (V := V) σ x) =
      permVertex (k := k) (V := V) σ (actGL (permBasis b τ) x) :=
  actGL_comm_permVertex (permBasis b τ) σ x
end LambdaS2
end QuotientActions

section PartitionGenerators
section SemiringGenerators
variable {k V : Type*} [CommSemiring k] [AddCommMonoid V] [Module k V]

/-- The generator $f_{(\Gamma_1, \dots, \Gamma_d)} \in \mathcal{T}^{S^2}_{V_d}(n + 1)$
associated to a `d`-edge partition `P` of $K_n$ with respect to `b`. -/
noncomputable def partitionTensor {d n : ℕ} (b : Module.Basis (Fin d) k V)
    (P : EdgePartition (⊤ : SimpleGraph (Fin n)) d) : TensorS2 k V n :=
  ⨂ₜ[k] p : sym2LT n, b (P.toEdgeLabeling ((edgeEquivSym2LT n).symm p))
theorem partitionTensor_def {d n : ℕ} (b : Module.Basis (Fin d) k V)
    (P : EdgePartition (⊤ : SimpleGraph (Fin n)) d) : partitionTensor b P =
      ⨂ₜ[k] p : sym2LT n, b (P.toEdgeLabeling ((edgeEquivSym2LT n).symm p)) := by rfl
theorem partitionTensor_eq_basis {d n : ℕ} (b : Module.Basis (Fin d) k V)
    (P : EdgePartition (⊤ : SimpleGraph (Fin n)) d) : partitionTensor b P =
      Basis.piTensorProduct (fun _ : sym2LT n ↦ b)
        (fun p ↦ P.toEdgeLabeling ((edgeEquivSym2LT n).symm p)) := by simp [partitionTensor]
theorem partitionTensor_eq_simpleTensorMatrix {d n : ℕ} (b : Module.Basis (Fin d) k V)
    (P : EdgePartition (⊤ : SimpleGraph (Fin n)) d) : partitionTensor b P =
      simpleTensorMatrix (fun i j hij ↦ b (P.toEdgeLabeling ⟨s(i, j), ne_of_lt hij⟩)) := by rfl
theorem distinguishedTensor_eq_partitionTensor {d : ℕ} (b : Module.Basis (Fin d) k V) :
    distinguishedTensor b = partitionTensor b (distinguishedPartition d).1 := by
  rw [distinguishedTensor_def, partitionTensor_eq_simpleTensorMatrix]; congr 1; funext i j hij
  rw [distinguishedPartition_toEdgeLabeling (ne_of_lt hij), distinguishedColor_def,
    distinguishedMatrix_def]
  apply congrArg b; ext; split_ifs
  · simp [max_eq_right (Nat.div_le_div_right hij.le)]
  · simp [min_eq_left (Nat.div_le_div_right hij.le)]
@[simp] theorem permVertex_partitionTensor {d n : ℕ} (b : Module.Basis (Fin d) k V)
    (σ : Equiv.Perm (Fin n)) (P : EdgePartition (⊤ : SimpleGraph (Fin n)) d) :
    permVertex (k := k) σ (partitionTensor b P) = partitionTensor b (P.permVertexTop σ) := by
  simp only [partitionTensor, permVertex_tprod]
  congr 1; funext p; rw [sym2LTPerm_symm_eq, EdgePartition.permVertexTop_toEdgeLabeling]
@[simp] theorem permBasis_partitionTensor {d n : ℕ} (b : Module.Basis (Fin d) k V)
    (τ : Equiv.Perm (Fin d)) (P : EdgePartition (⊤ : SimpleGraph (Fin n)) d) :
    actGL (permBasis b τ) (partitionTensor b P) = partitionTensor b (P.permColor τ) := by
  simp [partitionTensor]

/-- Equivalence between `d`-edge partitions of $K_n$ and `Fin d`-assignments on `sym2LT n`. -/
noncomputable def edgePartitionEquivSym2LTFun (d n : ℕ) :
    EdgePartition (⊤ : SimpleGraph (Fin n)) d ≃ (sym2LT n → Fin d) :=
  edgePartitionEquivEdgeLabeling.trans (Equiv.arrowCongr (edgeEquivSym2LT n) (Equiv.refl (Fin d)))
@[simp] theorem edgePartitionEquivSym2LTFun_apply {d n : ℕ}
    (P : EdgePartition (⊤ : SimpleGraph (Fin n)) d) (p : sym2LT n) :
    edgePartitionEquivSym2LTFun d n P p = P.toEdgeLabeling ((edgeEquivSym2LT n).symm p) := by
  change ((edgeEquivSym2LT n).arrowCongr (Equiv.refl (Fin d))) (edgePartitionEquivEdgeLabeling P) p
    = _
  rw [edgePartitionEquivEdgeLabeling_apply]; rfl

/-- Basis of `TensorS2 k V n` indexed by `d`-edge partitions of $K_n$. -/
noncomputable def partitionTensorBasis {d : ℕ} (b : Module.Basis (Fin d) k V) (n : ℕ) :
    Module.Basis (EdgePartition (⊤ : SimpleGraph (Fin n)) d) k (TensorS2 k V n) :=
  (Basis.piTensorProduct (fun _ : sym2LT n ↦ b)).reindex (edgePartitionEquivSym2LTFun d n).symm
@[simp] theorem partitionTensorBasis_apply {d : ℕ} (b : Module.Basis (Fin d) k V) (n : ℕ)
    (P : EdgePartition (⊤ : SimpleGraph (Fin n)) d) :
    partitionTensorBasis b n P = partitionTensor b P := by
  simp [partitionTensorBasis, partitionTensor_eq_basis]
theorem partitionTensor_injective {d : ℕ} (b : Module.Basis (Fin d) k V) (n : ℕ) [Nontrivial k] :
    Function.Injective (partitionTensor b (n := n)) := by
  have heq : partitionTensor b (n := n) = ⇑(partitionTensorBasis b n) :=
    funext fun P ↦ (partitionTensorBasis_apply b n P).symm
  rw [heq]; exact (partitionTensorBasis b n).injective

/-- Bijection between `d`-edge partitions of $K_n$ and `Set.range (partitionTensor b (n := n))`
when `k` is nontrivial. -/
noncomputable def partitionTensorEquiv {d : ℕ} (b : Module.Basis (Fin d) k V) (n : ℕ)
    [Nontrivial k] :
    EdgePartition (⊤ : SimpleGraph (Fin n)) d ≃ Set.range (partitionTensor b (n := n)) :=
  Equiv.ofInjective (partitionTensor b (n := n)) (partitionTensor_injective b n)
@[simp] theorem partitionTensorEquiv_apply_coe {d : ℕ} (b : Module.Basis (Fin d) k V) (n : ℕ)
    [Nontrivial k] (P : EdgePartition (⊤ : SimpleGraph (Fin n)) d) :
    (partitionTensorEquiv b n P : TensorS2 k V n) = partitionTensor b P := by
  simp [partitionTensorEquiv]
theorem span_range_partitionTensor {d : ℕ} (b : Module.Basis (Fin d) k V) (n : ℕ) :
    Submodule.span k (Set.range (partitionTensor b (n := n))) = ⊤ := by
  have heq : Set.range (partitionTensor b (n := n)) = Set.range (partitionTensorBasis b n) := by
    ext x; simp
  rw [heq]; exact (partitionTensorBasis b n).span_eq

/-- Upper-triangular $4 \times 4$ simple tensor specified by its six vector entries. -/
def fin4SimpleTensorMatrix (v01 v02 v03 v12 v13 v23 : V) : TensorS2 k V 4 :=
  simpleTensorMatrix fun i j _ ↦ match i.val, j.val with
    | 0, 1 => v01 | 0, 2 => v02 | 0, 3 => v03 | 1, 2 => v12 | 1, 3 => v13 | _, _ => v23
theorem fin4SimpleTensorMatrix_def (v01 v02 v03 v12 v13 v23 : V) :
    fin4SimpleTensorMatrix (k := k) v01 v02 v03 v12 v13 v23 = simpleTensorMatrix fun i j _ ↦
    match i.val, j.val with
    | 0, 1 => v01 | 0, 2 => v02 | 0, 3 => v03 | 1, 2 => v12 | 1, 3 => v13 | _, _ => v23 := by rfl
@[simp] theorem partitionTensor_mkFin4EdgePartition (b : Module.Basis (Fin 2) k V)
    (c01 c02 c03 c12 c13 c23 : Fin 2) :
    partitionTensor b (mkFin4EdgePartition c01 c02 c03 c12 c13 c23) =
      fin4SimpleTensorMatrix (k := k) (b c01) (b c02) (b c03) (b c12) (b c13) (b c23) := by
  rw [partitionTensor_eq_simpleTensorMatrix, fin4SimpleTensorMatrix_def]
  congr 1; funext i j hij; rw [mkFin4EdgePartition_toEdgeLabeling, fin4EdgeColor_def]
  fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | rfl
theorem partitionTensor_exampleK4Part1 (b : Module.Basis (Fin 2) k V) :
    partitionTensor b exampleK4Part1 =
      fin4SimpleTensorMatrix (k := k) (b 0) (b 1) (b 0) (b 0) (b 1) (b 1) := by
  rw [exampleK4Part1_def, partitionTensor_mkFin4EdgePartition]
theorem partitionTensor_exampleK4Part2 (b : Module.Basis (Fin 2) k V) :
    partitionTensor b exampleK4Part2 =
      fin4SimpleTensorMatrix (k := k) (b 0) (b 0) (b 0) (b 1) (b 1) (b 1) := by
  rw [exampleK4Part2_def, partitionTensor_mkFin4EdgePartition]
theorem partitionTensor_exampleK4Part3 (b : Module.Basis (Fin 2) k V) :
    partitionTensor b exampleK4Part3 =
      fin4SimpleTensorMatrix (k := k) (b 0) (b 0) (b 1) (b 1) (b 1) (b 1) := by
  rw [exampleK4Part3_def, partitionTensor_mkFin4EdgePartition]
end SemiringGenerators

namespace LambdaS2
variable {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
/-- The quotient generator $\hat{f}_{(\Gamma_1, \dots, \Gamma_d)} \in \Lambda^{S^2}_{V_d}(n + 1)$
associated to a `d`-edge partition `P` of $K_n$. -/
noncomputable def partitionGen {d n : ℕ} (b : Module.Basis (Fin d) k V)
    (P : EdgePartition (⊤ : SimpleGraph (Fin n)) d) : LambdaS2 k V n :=
  mkQ k V n (partitionTensor b P)
theorem partitionGen_def {d n : ℕ} (b : Module.Basis (Fin d) k V)
    (P : EdgePartition (⊤ : SimpleGraph (Fin n)) d) :
    partitionGen b P = mkQ k V n (partitionTensor b P) := by rfl
theorem distinguished_eq_partitionGen {d : ℕ} (b : Module.Basis (Fin d) k V) :
    distinguished b = partitionGen b (distinguishedPartition d).1 := by
  rw [distinguished_def, partitionGen_def, distinguishedTensor_eq_partitionTensor]
@[simp] theorem permVertex_partitionGen {d n : ℕ} (b : Module.Basis (Fin d) k V)
    (σ : Equiv.Perm (Fin n)) (P : EdgePartition (⊤ : SimpleGraph (Fin n)) d) :
    permVertex (k := k) (V := V) σ (partitionGen b P) = partitionGen b (P.permVertexTop σ) := by
  rw [partitionGen_def, permVertex_mkQ, permVertex_partitionTensor, partitionGen_def]
@[simp] theorem permBasis_partitionGen {d n : ℕ} (b : Module.Basis (Fin d) k V)
    (τ : Equiv.Perm (Fin d)) (P : EdgePartition (⊤ : SimpleGraph (Fin n)) d) :
    actGL (permBasis b τ) (partitionGen b P) = partitionGen b (P.permColor τ) := by
  rw [partitionGen_def, actGL_mkQ, permBasis_partitionTensor, partitionGen_def]
theorem span_range_partitionGen {d : ℕ} (b : Module.Basis (Fin d) k V) (n : ℕ) :
    Submodule.span k (Set.range (partitionGen b (n := n))) = ⊤ := by
  have hrng : Set.range (partitionGen b (n := n)) =
      mkQ k V n '' Set.range (partitionTensor b (n := n)) := by ext x; simp [partitionGen_def]
  rw [hrng, ← Submodule.map_span, span_range_partitionTensor, Submodule.map_top,
    LinearMap.range_eq_top]; exact mkQ_surjective n
end LambdaS2
end PartitionGenerators

section Monomials
variable {k V : Type*} [CommSemiring k] [AddCommMonoid V] [Module k V]
/-- Dual monomial multilinear form $M_{(\Gamma_1, \dots, \Gamma_d)}$ on `sym2LT n → V` associated
to `P` and `b`. -/
noncomputable def monomialMultilinearMap {d n : ℕ} (b : Module.Basis (Fin d) k V)
    (P : EdgePartition (⊤ : SimpleGraph (Fin n)) d) :
    MultilinearMap (RingHom.id k) (fun _ : sym2LT n ↦ V) k :=
  (MultilinearMap.mkPiRing k (sym2LT n) (1 : k)).compLinearMap fun p ↦
    b.coord (P.toEdgeLabeling ((edgeEquivSym2LT n).symm p))
theorem monomialMultilinearMap_def {d n : ℕ} (b : Module.Basis (Fin d) k V)
    (P : EdgePartition (⊤ : SimpleGraph (Fin n)) d) : monomialMultilinearMap b P =
      (MultilinearMap.mkPiRing k (sym2LT n) (1 : k)).compLinearMap fun p ↦
        b.coord (P.toEdgeLabeling ((edgeEquivSym2LT n).symm p)) := by rfl
@[simp] theorem monomialMultilinearMap_apply {d n : ℕ} (b : Module.Basis (Fin d) k V)
    (P : EdgePartition (⊤ : SimpleGraph (Fin n)) d) (v : sym2LT n → V) :
    monomialMultilinearMap b P v =
      ∏ p : sym2LT n, b.coord (P.toEdgeLabeling ((edgeEquivSym2LT n).symm p)) (v p) := by
  simp [monomialMultilinearMap]
/-- Dual monomial linear functional $M_{(\Gamma_1, \dots, \Gamma_d)} :
\mathcal{T}^{S^2}_{V_d}(n + 1) \to k$ associated to `P` and `b`. -/
noncomputable def monomialLinearMap {d n : ℕ} (b : Module.Basis (Fin d) k V)
    (P : EdgePartition (⊤ : SimpleGraph (Fin n)) d) : TensorS2 k V n →ₗ[k] k :=
  PiTensorProduct.lift (monomialMultilinearMap b P)
theorem monomialLinearMap_def {d n : ℕ} (b : Module.Basis (Fin d) k V)
    (P : EdgePartition (⊤ : SimpleGraph (Fin n)) d) :
    monomialLinearMap b P = PiTensorProduct.lift (monomialMultilinearMap b P) := by rfl
@[simp] theorem monomialLinearMap_tprod {d n : ℕ} (b : Module.Basis (Fin d) k V)
    (P : EdgePartition (⊤ : SimpleGraph (Fin n)) d) (v : sym2LT n → V) :
    monomialLinearMap b P (⨂ₜ[k] p, v p) =
      ∏ p : sym2LT n, b.coord (P.toEdgeLabeling ((edgeEquivSym2LT n).symm p)) (v p) := by
  simp [monomialLinearMap]
theorem monomialLinearMap_tprod_edgeSet {d n : ℕ} (b : Module.Basis (Fin d) k V)
    (P : EdgePartition (⊤ : SimpleGraph (Fin n)) d) (v : sym2LT n → V) :
    monomialLinearMap b P (⨂ₜ[k] p, v p) = ∏ e : (⊤ : SimpleGraph (Fin n)).edgeSet,
      b.coord (P.toEdgeLabeling e) (v (edgeEquivSym2LT n e)) := by
  rw [monomialLinearMap_tprod]
  exact Fintype.prod_equiv (edgeEquivSym2LT n).symm _ _ fun p ↦ by rw [Equiv.apply_symm_apply]
@[simp] theorem monomialLinearMap_simpleTensorMatrix {d n : ℕ} (b : Module.Basis (Fin d) k V)
    (P : EdgePartition (⊤ : SimpleGraph (Fin n)) d) (M : ∀ i j : Fin n, i < j → V) :
    monomialLinearMap b P (simpleTensorMatrix (k := k) M) = ∏ p : sym2LT n,
      b.coord (P.toEdgeLabeling ((edgeEquivSym2LT n).symm p)) (M p.1.1 p.1.2 p.2) := by
  exact monomialLinearMap_tprod b P _
@[simp] theorem monomialLinearMap_partitionTensor {d n : ℕ} (b : Module.Basis (Fin d) k V)
    (P Q : EdgePartition (⊤ : SimpleGraph (Fin n)) d) :
    monomialLinearMap b P (partitionTensor b Q) = if P = Q then 1 else 0 := by
  rw [partitionTensor_def, monomialLinearMap_tprod]; split_ifs with hPQ
  · subst hPQ; exact Finset.prod_eq_one fun p _ ↦ by simp [Module.Basis.coord_apply]
  · have hne : P.toEdgeLabeling ≠ Q.toEdgeLabeling :=
      fun h ↦ hPQ (edgePartitionEquivEdgeLabeling.injective (by simpa using h))
    obtain ⟨e, he⟩ := Function.ne_iff.mp hne
    exact Finset.prod_eq_zero (Finset.mem_univ (edgeEquivSym2LT n e))
      (by simp [Module.Basis.coord_apply, Ne.symm he])
theorem monomialLinearMap_permVertex {d n : ℕ} (b : Module.Basis (Fin d) k V)
    (P : EdgePartition (⊤ : SimpleGraph (Fin n)) d) (σ : Equiv.Perm (Fin n))
    (x : TensorS2 k V n) : monomialLinearMap b P (permVertex (k := k) σ x) =
      monomialLinearMap b (P.permVertexTop σ⁻¹) x := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod r f =>
    simp only [map_smul, permVertex_tprod, monomialLinearMap_tprod]
    congr 1; refine Fintype.prod_equiv (sym2LTPerm σ).symm _ _ fun p ↦ ?_; congr 1
    have hperm : (P.permVertexTop σ⁻¹).toEdgeLabeling
          ((edgeEquivSym2LT n).symm ((sym2LTPerm σ).symm p)) =
        P.toEdgeLabeling ((edgeEquivSym2LT n).symm p) := by
      rw [EdgePartition.permVertexTop_toEdgeLabeling, sym2LTPerm_symm_eq]; congr 1
      apply Subtype.ext; rw [completeGraph_mapEdgeSet_symm_coe, completeGraph_mapEdgeSet_symm_coe]
      simp [Sym2.map_map, Equiv.Perm.inv_def]
    rw [hperm]
  | add x y hx hy => simp [hx, hy]
theorem monomialLinearMap_permColor {d n : ℕ} (b : Module.Basis (Fin d) k V)
    (P : EdgePartition (⊤ : SimpleGraph (Fin n)) d) (τ : Equiv.Perm (Fin d))
    (x : TensorS2 k V n) :
    monomialLinearMap b P (actGL (permBasis b τ) x) = monomialLinearMap b (P.permColor τ⁻¹) x := by
  have hcoord : ∀ (i : Fin d) (y : V), b.coord i (permBasis b τ y) = b.coord (τ⁻¹ i) y := by
    intro i y
    have hlin : (b.coord i).comp (permBasis b τ) = b.coord (τ⁻¹ i) := b.ext fun j ↦ by
      simp only [LinearMap.comp_apply, permBasis_apply, Module.Basis.coord_apply,
        Module.Basis.repr_self, Equiv.Perm.inv_def]
      by_cases hij : τ j = i
      · rw [← hij, Equiv.symm_apply_apply, Finsupp.single_eq_same, Finsupp.single_eq_same]
      · have hji : j ≠ τ.symm i := fun h ↦ hij ((Equiv.eq_symm_apply τ).mp h)
        rw [Finsupp.single_eq_of_ne (Ne.symm hij), Finsupp.single_eq_of_ne (Ne.symm hji)]
    exact LinearMap.congr_fun hlin y
  induction x using PiTensorProduct.induction_on with
  | smul_tprod r f => simp [hcoord]
  | add x y hx hy => simp [hx, hy]
end Monomials

section DeterminantMaps
variable {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
/-- Determinant-like multilinear form $Det^{S^2}$ on `sym2LT (2 * d) → V` associated to `sgn`. -/
noncomputable def detS2MultilinearOfSign {d : ℕ} (b : Module.Basis (Fin d) k V)
    (sgn : HomCycleFreePartition (⊤ : SimpleGraph (Fin (2 * d))) d → ℤ) :
    MultilinearMap (RingHom.id k) (fun _ : sym2LT (2 * d) ↦ V) k :=
  ∑ P, (sgn P : k) • monomialMultilinearMap b P.1
theorem detS2MultilinearOfSign_def {d : ℕ} (b : Module.Basis (Fin d) k V)
    (sgn : HomCycleFreePartition (⊤ : SimpleGraph (Fin (2 * d))) d → ℤ) :
    detS2MultilinearOfSign b sgn = ∑ P, (sgn P : k) • monomialMultilinearMap b P.1 := by rfl
@[simp] theorem detS2MultilinearOfSign_apply {d : ℕ} (b : Module.Basis (Fin d) k V)
    (sgn : HomCycleFreePartition (⊤ : SimpleGraph (Fin (2 * d))) d → ℤ)
    (v : sym2LT (2 * d) → V) : detS2MultilinearOfSign b sgn v =
      ∑ P, (sgn P : k) * monomialMultilinearMap b P.1 v := by simp [detS2MultilinearOfSign]
/-- Determinant-like linear form $Det^{S^2} : \mathcal{T}^{S^2}_{V_d}(2d + 1) \to k$ associated
to `sgn`. -/
noncomputable def detS2OfSign {d : ℕ} (b : Module.Basis (Fin d) k V)
    (sgn : HomCycleFreePartition (⊤ : SimpleGraph (Fin (2 * d))) d → ℤ) :
    TensorS2 k V (2 * d) →ₗ[k] k := ∑ P, (sgn P : k) • monomialLinearMap b P.1
theorem detS2OfSign_def {d : ℕ} (b : Module.Basis (Fin d) k V)
    (sgn : HomCycleFreePartition (⊤ : SimpleGraph (Fin (2 * d))) d → ℤ) :
    detS2OfSign b sgn = ∑ P, (sgn P : k) • monomialLinearMap b P.1 := by rfl
@[simp] theorem lift_detS2MultilinearOfSign {d : ℕ} (b : Module.Basis (Fin d) k V)
    (sgn : HomCycleFreePartition (⊤ : SimpleGraph (Fin (2 * d))) d → ℤ) :
    PiTensorProduct.lift (detS2MultilinearOfSign b sgn) = detS2OfSign b sgn := by
  simp [detS2MultilinearOfSign_def, detS2OfSign_def, monomialLinearMap_def, map_sum, map_smul]
theorem detS2OfSign_apply {d : ℕ} (b : Module.Basis (Fin d) k V)
    (sgn : HomCycleFreePartition (⊤ : SimpleGraph (Fin (2 * d))) d → ℤ)
    (x : TensorS2 k V (2 * d)) :
    detS2OfSign b sgn x = ∑ P, (sgn P : k) * monomialLinearMap b P.1 x := by simp [detS2OfSign]
@[simp] theorem detS2OfSign_partitionTensor {d : ℕ} (b : Module.Basis (Fin d) k V)
    (sgn : HomCycleFreePartition (⊤ : SimpleGraph (Fin (2 * d))) d → ℤ)
    (Q : HomCycleFreePartition (⊤ : SimpleGraph (Fin (2 * d))) d) :
    detS2OfSign b sgn (partitionTensor b Q.1) = (sgn Q : k) := by
  rw [detS2OfSign_apply]
  refine (Finset.sum_eq_single Q (fun P _ hPQ ↦ ?_) (fun hQ ↦ (hQ (Finset.mem_univ Q)).elim)).trans
    (by simp)
  simp [monomialLinearMap_partitionTensor, Subtype.coe_ne_coe.mpr hPQ]
theorem detS2OfSign_partitionTensor_of_not {d : ℕ} (b : Module.Basis (Fin d) k V)
    (sgn : HomCycleFreePartition (⊤ : SimpleGraph (Fin (2 * d))) d → ℤ)
    {Q : EdgePartition (⊤ : SimpleGraph (Fin (2 * d))) d}
    (hQ : ¬ (Q.IsHomogeneous ∧ Q.IsCycleFree)) : detS2OfSign b sgn (partitionTensor b Q) = 0 := by
  rw [detS2OfSign_apply]
  exact Finset.sum_eq_zero fun P _ ↦ by simp [show P.1 ≠ Q from fun h ↦ hQ (h ▸ P.2)]
/-- Monomial multilinear form on `sym2LT 4 → V` selecting coordinates
`(c01, c02, c03, c12, c13, c23)` in basis `b : Module.Basis (Fin 2) k V`. -/
noncomputable def fin4CoordProdMultilinear (b : Module.Basis (Fin 2) k V)
    (c01 c02 c03 c12 c13 c23 : Fin 2) : MultilinearMap (RingHom.id k) (fun _ : sym2LT 4 ↦ V) k :=
  (MultilinearMap.mkPiRing k (sym2LT 4) (1 : k)).compLinearMap fun p ↦
    b.coord <| match p.1.1.val, p.1.2.val with
      | 0, 1 => c01 | 0, 2 => c02 | 0, 3 => c03 | 1, 2 => c12 | 1, 3 => c13 | _, _ => c23
theorem fin4CoordProdMultilinear_def (b : Module.Basis (Fin 2) k V)
    (c01 c02 c03 c12 c13 c23 : Fin 2) : fin4CoordProdMultilinear b c01 c02 c03 c12 c13 c23 =
    (MultilinearMap.mkPiRing k (sym2LT 4) (1 : k)).compLinearMap fun p ↦ b.coord <|
    match p.1.1.val, p.1.2.val with
    | 0, 1 => c01 | 0, 2 => c02 | 0, 3 => c03 | 1, 2 => c12 | 1, 3 => c13 | _, _ => c23 := by rfl
private lemma prod_sym2LT_four {M : Type*} [CommMonoid M] (f : sym2LT 4 → M) :
    ∏ p : sym2LT 4, f p = f ⟨(0, 1), by decide⟩ * f ⟨(0, 2), by decide⟩ * f ⟨(0, 3), by decide⟩ *
      f ⟨(1, 2), by decide⟩ * f ⟨(1, 3), by decide⟩ * f ⟨(2, 3), by decide⟩ := by
  let e : Fin 6 ≃ sym2LT 4 :=
    { toFun := fun
        | 0 => ⟨(0, 1), by decide⟩ | 1 => ⟨(0, 2), by decide⟩ | 2 => ⟨(0, 3), by decide⟩
        | 3 => ⟨(1, 2), by decide⟩ | 4 => ⟨(1, 3), by decide⟩ | 5 => ⟨(2, 3), by decide⟩
      invFun := fun p ↦ match p.1.1.val, p.1.2.val with
        | 0, 1 => 0 | 0, 2 => 1 | 0, 3 => 2 | 1, 2 => 3 | 1, 3 => 4 | _, _ => 5
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun ⟨⟨a, b⟩, hab⟩ ↦ by
        fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | rfl }
  rw [← Fintype.prod_equiv e (f ∘ e) f fun _ ↦ rfl]; simp [Fin.prod_univ_six, e, mul_assoc]
@[simp] theorem fin4CoordProdMultilinear_apply (b : Module.Basis (Fin 2) k V)
    (c01 c02 c03 c12 c13 c23 : Fin 2) (v : sym2LT 4 → V) :
    fin4CoordProdMultilinear b c01 c02 c03 c12 c13 c23 v =
      b.coord c01 (v ⟨(0, 1), by decide⟩) * b.coord c02 (v ⟨(0, 2), by decide⟩) *
        b.coord c03 (v ⟨(0, 3), by decide⟩) * b.coord c12 (v ⟨(1, 2), by decide⟩) *
        b.coord c13 (v ⟨(1, 3), by decide⟩) * b.coord c23 (v ⟨(2, 3), by decide⟩) := by
  simp [fin4CoordProdMultilinear, prod_sym2LT_four, mul_assoc]

/-- Monomial linear functional on `TensorS2 k V 4` selecting coordinates
`(c01, c02, c03, c12, c13, c23)` in basis `b : Module.Basis (Fin 2) k V`. -/
noncomputable def fin4CoordProd (b : Module.Basis (Fin 2) k V)
    (c01 c02 c03 c12 c13 c23 : Fin 2) : TensorS2 k V 4 →ₗ[k] k :=
  PiTensorProduct.lift (fin4CoordProdMultilinear b c01 c02 c03 c12 c13 c23)
theorem fin4CoordProd_def (b : Module.Basis (Fin 2) k V) (c01 c02 c03 c12 c13 c23 : Fin 2) :
    fin4CoordProd b c01 c02 c03 c12 c13 c23 =
      PiTensorProduct.lift (fin4CoordProdMultilinear b c01 c02 c03 c12 c13 c23) := by rfl
theorem fin4CoordProd_simpleTensorMatrix (b : Module.Basis (Fin 2) k V)
    (c01 c02 c03 c12 c13 c23 : Fin 2) (M : ∀ i j : Fin 4, i < j → V) :
    fin4CoordProd b c01 c02 c03 c12 c13 c23 (simpleTensorMatrix (k := k) M) =
      b.coord c01 (M 0 1 (by decide)) * b.coord c02 (M 0 2 (by decide)) *
        b.coord c03 (M 0 3 (by decide)) * b.coord c12 (M 1 2 (by decide)) *
        b.coord c13 (M 1 3 (by decide)) * b.coord c23 (M 2 3 (by decide)) := by
  simp [fin4CoordProd, simpleTensorMatrix]

/-- Explicit 12-term determinant-like multilinear form $det^{S^2}$ on `sym2LT 4 → V`. -/
noncomputable def detS2FinTwoMultilinear (b : Module.Basis (Fin 2) k V) :
    MultilinearMap (RingHom.id k) (fun _ : sym2LT 4 ↦ V) k :=
  fin4CoordProdMultilinear b 0 1 1 0 1 0 + fin4CoordProdMultilinear b 0 1 0 1 1 0 +
    fin4CoordProdMultilinear b 0 0 1 1 0 1 + fin4CoordProdMultilinear b 1 0 1 1 0 0 +
    fin4CoordProdMultilinear b 1 1 0 0 0 1 + fin4CoordProdMultilinear b 1 0 0 0 1 1 -
    fin4CoordProdMultilinear b 1 0 0 1 0 1 - fin4CoordProdMultilinear b 1 0 1 0 0 1 -
    fin4CoordProdMultilinear b 1 1 0 0 1 0 - fin4CoordProdMultilinear b 0 1 0 0 1 1 -
    fin4CoordProdMultilinear b 0 0 1 1 1 0 - fin4CoordProdMultilinear b 0 1 1 1 0 0
theorem detS2FinTwoMultilinear_def (b : Module.Basis (Fin 2) k V) : detS2FinTwoMultilinear b =
    fin4CoordProdMultilinear b 0 1 1 0 1 0 + fin4CoordProdMultilinear b 0 1 0 1 1 0 +
      fin4CoordProdMultilinear b 0 0 1 1 0 1 + fin4CoordProdMultilinear b 1 0 1 1 0 0 +
      fin4CoordProdMultilinear b 1 1 0 0 0 1 + fin4CoordProdMultilinear b 1 0 0 0 1 1 -
      fin4CoordProdMultilinear b 1 0 0 1 0 1 - fin4CoordProdMultilinear b 1 0 1 0 0 1 -
      fin4CoordProdMultilinear b 1 1 0 0 1 0 - fin4CoordProdMultilinear b 0 1 0 0 1 1 -
      fin4CoordProdMultilinear b 0 0 1 1 1 0 - fin4CoordProdMultilinear b 0 1 1 1 0 0 := by rfl

/-- Explicit 12-term determinant-like linear form $det^{S^2} : \mathcal{T}^{S^2}_{V_2}(5) \to k$
lifted from `detS2FinTwoMultilinear b`. -/
noncomputable def detS2FinTwo (b : Module.Basis (Fin 2) k V) : TensorS2 k V 4 →ₗ[k] k :=
  PiTensorProduct.lift (detS2FinTwoMultilinear b)
theorem detS2FinTwo_def (b : Module.Basis (Fin 2) k V) :
    detS2FinTwo b = PiTensorProduct.lift (detS2FinTwoMultilinear b) := by rfl
theorem detS2FinTwo_eq_sum_fin4CoordProd (b : Module.Basis (Fin 2) k V) : detS2FinTwo b =
    fin4CoordProd b 0 1 1 0 1 0 + fin4CoordProd b 0 1 0 1 1 0 + fin4CoordProd b 0 0 1 1 0 1 +
      fin4CoordProd b 1 0 1 1 0 0 + fin4CoordProd b 1 1 0 0 0 1 + fin4CoordProd b 1 0 0 0 1 1 -
      fin4CoordProd b 1 0 0 1 0 1 - fin4CoordProd b 1 0 1 0 0 1 - fin4CoordProd b 1 1 0 0 1 0 -
      fin4CoordProd b 0 1 0 0 1 1 - fin4CoordProd b 0 0 1 1 1 0 - fin4CoordProd b 0 1 1 1 0 0 := by
  simp [detS2FinTwo_def, detS2FinTwoMultilinear_def, fin4CoordProd_def, map_add, map_sub]
theorem detS2FinTwo_simpleTensorMatrix (b : Module.Basis (Fin 2) k V)
    (M : ∀ i j : Fin 4, i < j → V) : detS2FinTwo b (simpleTensorMatrix (k := k) M) =
      let α (i j : Fin 4) (h : i < j := by decide) := b.coord 0 (M i j h)
      let β (i j : Fin 4) (h : i < j := by decide) := b.coord 1 (M i j h)
      α 0 1 * α 1 2 * α 2 3 * β 0 2 * β 1 3 * β 0 3 +
        α 0 1 * β 1 2 * α 2 3 * β 0 2 * β 1 3 * α 0 3 +
        α 0 1 * β 1 2 * β 2 3 * α 0 2 * α 1 3 * β 0 3 +
        β 0 1 * β 1 2 * α 2 3 * α 0 2 * α 1 3 * β 0 3 +
        β 0 1 * α 1 2 * β 2 3 * β 0 2 * α 1 3 * α 0 3 +
        β 0 1 * α 1 2 * β 2 3 * α 0 2 * β 1 3 * α 0 3 -
        β 0 1 * β 1 2 * β 2 3 * α 0 2 * α 1 3 * α 0 3 -
        β 0 1 * α 1 2 * β 2 3 * α 0 2 * α 1 3 * β 0 3 -
        β 0 1 * α 1 2 * α 2 3 * β 0 2 * β 1 3 * α 0 3 -
        α 0 1 * α 1 2 * β 2 3 * β 0 2 * β 1 3 * α 0 3 -
        α 0 1 * β 1 2 * α 2 3 * α 0 2 * β 1 3 * β 0 3 -
        α 0 1 * β 1 2 * α 2 3 * β 0 2 * α 1 3 * β 0 3 := by
  rw [detS2FinTwo_eq_sum_fin4CoordProd]
  simp only [LinearMap.sub_apply, LinearMap.add_apply, fin4CoordProd_simpleTensorMatrix]; ring
@[simp] theorem detS2FinTwo_distinguishedTensor (b : Module.Basis (Fin 2) k V) :
    detS2FinTwo b (distinguishedTensor b) = -1 := by
  rw [distinguishedTensor_def, detS2FinTwo_simpleTensorMatrix]
  simp [distinguishedMatrix, Module.Basis.coord_apply]
end DeterminantMaps
end Papers.arxiv_2102_09422

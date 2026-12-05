module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steven R. Lippold, Mihai D. Staic, Alin
   Stancu, "Edge partitions of the complete graph and a determinant like function",
   arXiv:2102.09422, https://arxiv.org/abs/2102.09422, DOI:
   https://doi.org/10.1007/s00605-022-01721-1. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_09422.GroupActions
import Mathlib.Tactic.FinCases

/-!
# Block-Border Embedding and Border Reduction in $\Lambda^{S^2}_V$

Block-border tensor splicing `blockBorderTensor` and quotient descent `LambdaS2.blockBorderLambda`
for adding two border columns and a bottom-right corner to $\mathcal{T}^{S^2}_V(m + 1)$ and
$\Lambda^{S^2}_V(m + 1)$, together with the border-reduction lemma proving that any border
extension of the top-left distinguished element $E_{d-1}$ with corner $e_d$ lies in the linear
span of $E_d$ (and equals $0$ or $\pm E_d$ on pure basis borders), proved under standard Lean
axioms.

## Main declarations

- `sym2LTBorderEquiv`, `borderEntry`, `BorderTensor`, `blockBorderTensor`,
  `LambdaS2.blockBorderLambda`.
- `distinguishedTensor_eq_tprod_color`, `topLeftDistinguishedTensor`, `topLeftDistinguished`,
  `mapLinear_distinguished_eq_topLeftDistinguished`.
- `distinguishedBorder`, `blockBorderLambda_topLeftDistinguished_distinguishedBorder`,
  `blockBorderLambda_topLeftDistinguished_swapCol`,
  `blockBorderLambda_topLeftDistinguished_swapCrossRow`,
  `blockBorderLambda_topLeftDistinguished_tprod_eq`,
  `blockBorderLambda_topLeftDistinguished_mem_span`,
  `blockBorderLambda_mapLinear_distinguished_mem_span`,
  `blockBorderLambda_topLeftDistinguished_mem_span_of_one_le`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2102.09422v1`): Section 4, Equation `gam` and Lemma 4.3
(`lemmagam`, `main.tex` lines 1542–1649).
-/

public section

namespace Papers.arxiv_2102_09422

open SimpleGraph Finset
open scoped TensorProduct

section BorderEmbedding

/-- Canonical equivalence splitting `sym2LT (m + 2)` into the top-left block `sym2LT m`, the
two border columns `Fin m × Fin 2`, and the bottom-right corner `Unit`. -/
def sym2LTBorderEquiv (m : ℕ) : sym2LT m ⊕ (Fin m × Fin 2) ⊕ Unit ≃ sym2LT (m + 2) where
  toFun
    | .inl p => ⟨(p.1.1.castAdd 2, p.1.2.castAdd 2), Fin.lt_def.mpr p.2⟩
    | .inr (.inl q) =>
      ⟨(q.1.castAdd 2, ⟨m + q.2.val, by omega⟩), Fin.lt_def.mpr (by dsimp; omega)⟩
    | .inr (.inr ()) =>
      ⟨(⟨m, by omega⟩, ⟨m + 1, by omega⟩), Fin.lt_def.mpr (by dsimp; omega)⟩
  invFun r :=
    if hj : r.1.2.val < m then
      .inl ⟨(⟨r.1.1.val, by have := Fin.lt_def.mp r.2; omega⟩, ⟨r.1.2.val, hj⟩), r.2⟩
    else if hi : r.1.1.val < m then
      .inr (.inl (⟨r.1.1.val, hi⟩, ⟨r.1.2.val - m, by have := Fin.lt_def.mp r.2; omega⟩))
    else
      .inr (.inr ())
  left_inv x := by
    rcases x with ⟨⟨i, j⟩, hij⟩ | ⟨⟨i, c⟩ | ⟨⟩⟩
    · simp
    · have hc : ¬ m + c.val < m := by omega
      simp [hc]
    · simp
  right_inv r := by
    rcases r with ⟨⟨i, j⟩, hij⟩
    have hij' : i.val < j.val := hij
    by_cases hj : j.val < m
    · simp only [hj, ↓reduceDIte]
      exact Subtype.ext (Prod.ext (Fin.ext rfl) (Fin.ext rfl))
    · by_cases hi : i.val < m
      · simp only [hj, ↓reduceDIte, hi]
        exact Subtype.ext (Prod.ext (Fin.ext rfl) (Fin.ext (by dsimp; omega)))
      · simp only [hj, ↓reduceDIte, hi]
        exact Subtype.ext (Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega)))

theorem sym2LTBorderEquiv_inl {m : ℕ} (p : sym2LT m) :
    sym2LTBorderEquiv m (.inl p) =
      ⟨(p.1.1.castAdd 2, p.1.2.castAdd 2), Fin.lt_def.mpr p.2⟩ := by rfl

theorem sym2LTBorderEquiv_inr_inl {m : ℕ} (i : Fin m) (c : Fin 2) :
    sym2LTBorderEquiv m (.inr (.inl (i, c))) =
      ⟨(i.castAdd 2, ⟨m + c.val, by omega⟩), Fin.lt_def.mpr (by dsimp; omega)⟩ := by rfl

theorem sym2LTBorderEquiv_inr_inr {m : ℕ} :
    sym2LTBorderEquiv m (.inr (.inr ())) =
      ⟨(⟨m, by omega⟩, ⟨m + 1, by omega⟩), Fin.lt_def.mpr (by dsimp; omega)⟩ := by rfl

@[simp] theorem sym2LTBorderEquiv_symm_inl {m : ℕ} {i j : Fin m} (hij : i < j) :
    (sym2LTBorderEquiv m).symm
        ⟨(i.castAdd 2, j.castAdd 2), Fin.lt_def.mpr hij⟩ =
      .inl ⟨(i, j), hij⟩ := by
  rw [← sym2LTBorderEquiv_inl ⟨(i, j), hij⟩, Equiv.symm_apply_apply]

@[simp] theorem sym2LTBorderEquiv_symm_col {m : ℕ} (i : Fin m) (c : Fin 2) :
    (sym2LTBorderEquiv m).symm
        ⟨(i.castAdd 2, ⟨m + c.val, by omega⟩), Fin.lt_def.mpr (by dsimp; omega)⟩ =
      .inr (.inl (i, c)) := by
  rw [← sym2LTBorderEquiv_inr_inl i c, Equiv.symm_apply_apply]

@[simp] theorem sym2LTBorderEquiv_symm_corner {m : ℕ} :
    (sym2LTBorderEquiv m).symm
        ⟨(⟨m, by omega⟩, ⟨m + 1, by omega⟩), Fin.lt_def.mpr (by dsimp; omega)⟩ =
      .inr (.inr ()) := by
  rw [← sym2LTBorderEquiv_inr_inr, Equiv.symm_apply_apply]

/-- Entry function on `sym2LT (m + 2)` spliced from top-left `M`, border `B`, and `corner`. -/
def borderEntry {V : Type*} {m : ℕ} (M : sym2LT m → V) (B : Fin m × Fin 2 → V)
    (corner : V) (r : sym2LT (m + 2)) : V :=
  Sum.elim M (Sum.elim B fun _ ↦ corner) ((sym2LTBorderEquiv m).symm r)

theorem borderEntry_def {V : Type*} {m : ℕ} (M : sym2LT m → V) (B : Fin m × Fin 2 → V)
    (corner : V) (r : sym2LT (m + 2)) :
    borderEntry M B corner r =
      Sum.elim M (Sum.elim B fun _ ↦ corner) ((sym2LTBorderEquiv m).symm r) := by rfl

@[simp] theorem borderEntry_inl {V : Type*} {m : ℕ} (M : sym2LT m → V) (B : Fin m × Fin 2 → V)
    (corner : V) (p : sym2LT m) :
    borderEntry M B corner (sym2LTBorderEquiv m (.inl p)) = M p := by
  rw [borderEntry_def, Equiv.symm_apply_apply]; rfl

@[simp] theorem borderEntry_col_equiv {V : Type*} {m : ℕ} (M : sym2LT m → V)
    (B : Fin m × Fin 2 → V) (corner : V) (q : Fin m × Fin 2) :
    borderEntry M B corner (sym2LTBorderEquiv m (.inr (.inl q))) = B q := by
  rw [borderEntry_def, Equiv.symm_apply_apply]; rfl

@[simp] theorem borderEntry_corner_equiv {V : Type*} {m : ℕ} (M : sym2LT m → V)
    (B : Fin m × Fin 2 → V) (corner : V) :
    borderEntry M B corner (sym2LTBorderEquiv m (.inr (.inr ()))) = corner := by
  rw [borderEntry_def, Equiv.symm_apply_apply]; rfl

@[simp] theorem borderEntry_castAdd {V : Type*} {m : ℕ} (M : sym2LT m → V)
    (B : Fin m × Fin 2 → V) (corner : V) {i j : Fin m} (hij : i < j) :
    borderEntry M B corner ⟨(i.castAdd 2, j.castAdd 2), Fin.lt_def.mpr hij⟩ =
      M ⟨(i, j), hij⟩ := by
  rw [← sym2LTBorderEquiv_inl ⟨(i, j), hij⟩, borderEntry_inl]

@[simp] theorem borderEntry_col {V : Type*} {m : ℕ} (M : sym2LT m → V)
    (B : Fin m × Fin 2 → V) (corner : V) (i : Fin m) (c : Fin 2) :
    borderEntry M B corner
        ⟨(i.castAdd 2, ⟨m + c.val, by omega⟩), Fin.lt_def.mpr (by dsimp; omega)⟩ =
      B (i, c) := by
  rw [← sym2LTBorderEquiv_inr_inl i c, borderEntry_col_equiv]

@[simp] theorem borderEntry_corner {V : Type*} {m : ℕ} (M : sym2LT m → V)
    (B : Fin m × Fin 2 → V) (corner : V) :
    borderEntry M B corner
        ⟨(⟨m, by omega⟩, ⟨m + 1, by omega⟩), Fin.lt_def.mpr (by dsimp; omega)⟩ =
      corner := by
  rw [← sym2LTBorderEquiv_inr_inr, borderEntry_corner_equiv]

theorem borderEntry_of_lt {V : Type*} {m : ℕ} (M : sym2LT m → V) (B : Fin m × Fin 2 → V)
    (corner : V) {r : sym2LT (m + 2)} (hr : r.1.2.val < m) :
    borderEntry M B corner r =
      M ⟨(⟨r.1.1.val, by have := Fin.lt_def.mp r.2; omega⟩, ⟨r.1.2.val, hr⟩), r.2⟩ := by
  have heq : r = sym2LTBorderEquiv m
      (.inl ⟨(⟨r.1.1.val, by have := Fin.lt_def.mp r.2; omega⟩, ⟨r.1.2.val, hr⟩), r.2⟩) := by
    rw [sym2LTBorderEquiv_inl]; exact Subtype.ext (Prod.ext (Fin.ext rfl) (Fin.ext rfl))
  conv_lhs => rw [heq]
  exact borderEntry_inl M B corner _

theorem borderEntry_of_col {V : Type*} {m : ℕ} (M : sym2LT m → V) (B : Fin m × Fin 2 → V)
    (corner : V) {r : sym2LT (m + 2)} (hr1 : r.1.1.val < m) (hr2 : m ≤ r.1.2.val) :
    borderEntry M B corner r = B (⟨r.1.1.val, hr1⟩, ⟨r.1.2.val - m, by omega⟩) := by
  have heq : r = sym2LTBorderEquiv m
      (.inr (.inl (⟨r.1.1.val, hr1⟩, ⟨r.1.2.val - m, by omega⟩))) := by
    rw [sym2LTBorderEquiv_inr_inl]
    exact Subtype.ext (Prod.ext (Fin.ext rfl) (Fin.ext (by dsimp; omega)))
  conv_lhs => rw [heq]
  exact borderEntry_col_equiv M B corner _

theorem borderEntry_of_corner {V : Type*} {m : ℕ} (M : sym2LT m → V) (B : Fin m × Fin 2 → V)
    (corner : V) {r : sym2LT (m + 2)} (hr : m ≤ r.1.1.val) :
    borderEntry M B corner r = corner := by
  have heq : r = sym2LTBorderEquiv m (.inr (.inr ())) := by
    have hlt : r.1.1.val < r.1.2.val := r.2
    rw [sym2LTBorderEquiv_inr_inr]
    exact Subtype.ext (Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega)))
  conv_lhs => rw [heq]
  exact borderEntry_corner_equiv M B corner

/-- The border tensor space $V^{\otimes 2m}$, indexed by `Fin m × Fin 2`. -/
abbrev BorderTensor (k V : Type*) [CommSemiring k] [AddCommMonoid V] [Module k V] (m : ℕ) :
    Type _ :=
  ⨂[k] _ : Fin m × Fin 2, V

section BlockBorderLinear

private def blockBorderTensorAux {k V : Type*} [CommSemiring k] [AddCommMonoid V] [Module k V]
    {m : ℕ} (x : TensorS2 k V m) (B : BorderTensor k V m) (corner : V) :
    TensorS2 k V (m + 2) :=
  PiTensorProduct.reindex k (fun _ ↦ V) (sym2LTBorderEquiv m)
    ((PiTensorProduct.tmulEquiv k V)
      (x ⊗ₜ[k] ((PiTensorProduct.tmulEquiv k V)
        (B ⊗ₜ[k] (PiTensorProduct.subsingletonEquiv (R := k) (s := fun _ : Unit ↦ V) ()).symm
          corner))))

/-- Splicing trilinear map sending a top-left `TensorS2 k V m`, a border `BorderTensor k V m`,
and a bottom-right corner entry `V` into `TensorS2 k V (m + 2)`. -/
def blockBorderTensor {k V : Type*} [CommSemiring k] [AddCommMonoid V] [Module k V] {m : ℕ} :
    TensorS2 k V m →ₗ[k] BorderTensor k V m →ₗ[k] V →ₗ[k] TensorS2 k V (m + 2) where
  toFun x :=
    { toFun := fun B ↦
        { toFun := fun corner ↦ blockBorderTensorAux x B corner
          map_add' := fun c₁ c₂ ↦ by
            simp only [blockBorderTensorAux, map_add, TensorProduct.tmul_add]
          map_smul' := fun r c ↦ by
            simp only [blockBorderTensorAux, map_smul, TensorProduct.tmul_smul]; rfl }
      map_add' := fun B₁ B₂ ↦ LinearMap.ext fun c ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, blockBorderTensorAux,
          TensorProduct.add_tmul, TensorProduct.tmul_add, map_add]
      map_smul' := fun r B ↦ LinearMap.ext fun c ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
          blockBorderTensorAux, TensorProduct.smul_tmul, TensorProduct.tmul_smul, map_smul] }
  map_add' x₁ x₂ := LinearMap.ext fun B ↦ LinearMap.ext fun c ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, blockBorderTensorAux,
      TensorProduct.add_tmul, map_add]
  map_smul' r x := LinearMap.ext fun B ↦ LinearMap.ext fun c ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
      blockBorderTensorAux, TensorProduct.smul_tmul, TensorProduct.tmul_smul, map_smul]

theorem blockBorderTensor_def {k V : Type*} [CommSemiring k] [AddCommMonoid V] [Module k V]
    {m : ℕ} (x : TensorS2 k V m) (B : BorderTensor k V m) (corner : V) :
    blockBorderTensor x B corner =
      PiTensorProduct.reindex k (fun _ ↦ V) (sym2LTBorderEquiv m)
        ((PiTensorProduct.tmulEquiv k V)
          (x ⊗ₜ[k] ((PiTensorProduct.tmulEquiv k V)
            (B ⊗ₜ[k] (PiTensorProduct.subsingletonEquiv (R := k) (s := fun _ : Unit ↦ V) ()).symm
              corner)))) := by rfl

@[simp] theorem blockBorderTensor_tprod {k V : Type*} [CommSemiring k] [AddCommMonoid V]
    [Module k V] {m : ℕ} (M : sym2LT m → V) (B : Fin m × Fin 2 → V) (corner : V) :
    blockBorderTensor (k := k) (⨂ₜ[k] p, M p) (⨂ₜ[k] q, B q) corner =
      ⨂ₜ[k] r, borderEntry M B corner r := by
  rw [blockBorderTensor_def, PiTensorProduct.subsingletonEquiv_symm_apply',
    PiTensorProduct.tmulEquiv_apply, PiTensorProduct.tmulEquiv_apply,
    PiTensorProduct.reindex_tprod]
  rfl

theorem blockBorderTensor_simpleTensorMatrix {k V : Type*} [CommSemiring k] [AddCommMonoid V]
    [Module k V] {m : ℕ} (M : ∀ i j : Fin m, i < j → V) (B : Fin m × Fin 2 → V)
    (corner : V) :
    blockBorderTensor (k := k) (simpleTensorMatrix M) (⨂ₜ[k] q, B q) corner =
      ⨂ₜ[k] r, borderEntry (fun p ↦ M p.1.1 p.1.2 p.2) B corner r := by
  rw [simpleTensorMatrix_def, blockBorderTensor_tprod]

end BlockBorderLinear

section BlockBorderQuotient

theorem blockBorderTensor_mem_idealS2 {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    {m : ℕ} {x : TensorS2 k V m} (hx : x ∈ IdealS2 k V m) (B : BorderTensor k V m)
    (corner : V) :
    blockBorderTensor x B corner ∈ IdealS2 k V (m + 2) := by
  induction B using PiTensorProduct.induction_on with
  | smul_tprod r B₀ =>
    rw [map_smul, LinearMap.smul_apply]
    refine Submodule.smul_mem _ r ?_
    let φ : TensorS2 k V m →ₗ[k] TensorS2 k V (m + 2) :=
      { toFun := fun y ↦ blockBorderTensor y (⨂ₜ[k] q, B₀ q) corner
        map_add' := fun y₁ y₂ ↦ by simp
        map_smul' := fun s y ↦ by simp }
    change φ x ∈ IdealS2 k V (m + 2)
    refine (Submodule.map_le_iff_le_comap.mp ?_) hx
    rw [IdealS2_def, Submodule.map_span_le]
    rintro _ ⟨M, rfl, i, j, l, hij, hjl, h₁, h₂⟩
    change blockBorderTensor (simpleTensorMatrix M) (⨂ₜ[k] q, B₀ q) corner ∈ IdealS2 k V (m + 2)
    rw [blockBorderTensor_simpleTensorMatrix]
    refine tprod_mem_idealS2 (i := i.castAdd 2) (j := j.castAdd 2) (l := l.castAdd 2)
      (Fin.lt_def.mpr hij) (Fin.lt_def.mpr hjl) ?_ ?_
    · rw [borderEntry_castAdd (fun p ↦ M p.1.1 p.1.2 p.2) B₀ corner hij,
        borderEntry_castAdd (fun p ↦ M p.1.1 p.1.2 p.2) B₀ corner (hij.trans hjl)]
      exact h₁
    · rw [borderEntry_castAdd (fun p ↦ M p.1.1 p.1.2 p.2) B₀ corner (hij.trans hjl),
        borderEntry_castAdd (fun p ↦ M p.1.1 p.1.2 p.2) B₀ corner hjl]
      exact h₂
  | add B₁ B₂ hB₁ hB₂ =>
    rw [map_add, LinearMap.add_apply]
    exact Submodule.add_mem _ hB₁ hB₂

namespace LambdaS2

private def blockBorderLift {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V] {m : ℕ} :
    TensorS2 k V m →ₗ[k] BorderTensor k V m →ₗ[k] V →ₗ[k] LambdaS2 k V (m + 2) where
  toFun x :=
    { toFun := fun B ↦
        { toFun := fun corner ↦ mkQ k V (m + 2) (blockBorderTensor x B corner)
          map_add' := fun c₁ c₂ ↦ by simp
          map_smul' := fun r c ↦ by simp }
      map_add' := fun B₁ B₂ ↦ LinearMap.ext fun c ↦ by simp
      map_smul' := fun r B ↦ LinearMap.ext fun c ↦ by simp }
  map_add' x₁ x₂ := LinearMap.ext fun B ↦ LinearMap.ext fun c ↦ by simp
  map_smul' r x := LinearMap.ext fun B ↦ LinearMap.ext fun c ↦ by simp

/-- Descent of `blockBorderTensor` to the quotient space `LambdaS2`. -/
def blockBorderLambda {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V] {m : ℕ} :
    LambdaS2 k V m →ₗ[k] BorderTensor k V m →ₗ[k] V →ₗ[k] LambdaS2 k V (m + 2) :=
  liftQ blockBorderLift
    (fun x hx ↦ LinearMap.mem_ker.mpr <| LinearMap.ext fun B ↦ LinearMap.ext fun corner ↦ by
      change mkQ k V (m + 2) (blockBorderTensor x B corner) = 0
      rw [mkQ_eq_zero_iff]
      exact blockBorderTensor_mem_idealS2 hx B corner)

@[simp] theorem blockBorderLambda_mkQ {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    {m : ℕ} (x : TensorS2 k V m) (B : BorderTensor k V m) (corner : V) :
    blockBorderLambda (k := k) (V := V) (mkQ k V m x) B corner =
      mkQ k V (m + 2) (blockBorderTensor x B corner) := by
  dsimp only [blockBorderLambda]
  rw [liftQ_mkQ]; rfl

end LambdaS2

end BlockBorderQuotient

end BorderEmbedding

section TopLeftDistinguished

/-- Formula for `distinguishedTensor b` directly in terms of `distinguishedColor`. -/
theorem distinguishedTensor_eq_tprod_color {k V : Type*} [CommSemiring k] [AddCommMonoid V]
    [Module k V] {d : ℕ} (b : Module.Basis (Fin d) k V) :
    distinguishedTensor b =
      ⨂ₜ[k] p : sym2LT (2 * d), b (distinguishedColor p.1.1 p.1.2) := by
  rw [distinguishedTensor_eq_partitionTensor, partitionTensor_def]
  congr 1; ext ⟨⟨i, j⟩, hij⟩
  rw [edgeEquivSym2LT_symm_apply, distinguishedPartition_toEdgeLabeling (ne_of_lt hij)]

/-- The top-left `2 * d × 2 * d` distinguished tensor $E_d$ embedded into a `(d + 1)`-dimensional
space with basis `b : Module.Basis (Fin (d + 1)) k V`. -/
noncomputable def topLeftDistinguishedTensor {k V : Type*} [CommSemiring k] [AddCommMonoid V]
    [Module k V] {d : ℕ} (b : Module.Basis (Fin (d + 1)) k V) : TensorS2 k V (2 * d) :=
  ⨂ₜ[k] p : sym2LT (2 * d), b (distinguishedColor p.1.1 p.1.2).castSucc

theorem topLeftDistinguishedTensor_def {k V : Type*} [CommSemiring k] [AddCommMonoid V]
    [Module k V] {d : ℕ} (b : Module.Basis (Fin (d + 1)) k V) :
    topLeftDistinguishedTensor b =
      ⨂ₜ[k] p : sym2LT (2 * d), b (distinguishedColor p.1.1 p.1.2).castSucc := by rfl

/-- The image of `topLeftDistinguishedTensor b` in `LambdaS2 k V (2 * d)`. -/
noncomputable def topLeftDistinguished {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    {d : ℕ} (b : Module.Basis (Fin (d + 1)) k V) : LambdaS2 k V (2 * d) :=
  LambdaS2.mkQ k V (2 * d) (topLeftDistinguishedTensor b)

theorem topLeftDistinguished_def {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    {d : ℕ} (b : Module.Basis (Fin (d + 1)) k V) :
    topLeftDistinguished b = LambdaS2.mkQ k V (2 * d) (topLeftDistinguishedTensor b) := by rfl

/-- Pushing forward `LambdaS2.distinguished bSub` along any linear map `L` sending `bSub i` to
`b i.castSucc` yields `topLeftDistinguished b`. -/
theorem mapLinear_distinguished_eq_topLeftDistinguished {k V W : Type*} [CommRing k]
    [AddCommGroup V] [AddCommGroup W] [Module k V] [Module k W] {d : ℕ}
    (bSub : Module.Basis (Fin d) k W) (b : Module.Basis (Fin (d + 1)) k V)
    (L : W →ₗ[k] V) (hL : ∀ i : Fin d, L (bSub i) = b i.castSucc) :
    LambdaS2.mapLinear (n := 2 * d) L (LambdaS2.distinguished bSub) = topLeftDistinguished b := by
  rw [LambdaS2.distinguished_def, LambdaS2.mapLinear_mkQ, distinguishedTensor_eq_tprod_color,
    TensorS2.mapLinear_tprod, topLeftDistinguished_def, topLeftDistinguishedTensor_def]
  simp_rw [hL]

end TopLeftDistinguished

section Lemma43BorderReduction

/-- The canonical border entries `A_{d+1}` completing `E_d` to `E_{d+1}`. -/
def distinguishedBorder (d : ℕ) (q : Fin (2 * d) × Fin 2) : Fin (d + 1) :=
  if q.1.val % 2 = q.2.val then Fin.last d else ⟨q.1.val / 2, by omega⟩

theorem distinguishedBorder_def (d : ℕ) (q : Fin (2 * d) × Fin 2) :
    distinguishedBorder d q =
      if q.1.val % 2 = q.2.val then Fin.last d else ⟨q.1.val / 2, by omega⟩ := by rfl

@[simp] theorem distinguishedBorder_even_zero {d : ℕ} (k : Fin d) :
    distinguishedBorder d (⟨2 * k.val, by omega⟩, 0) = Fin.last d := by
  simp [distinguishedBorder]

@[simp] theorem distinguishedBorder_even_one {d : ℕ} (k : Fin d) :
    distinguishedBorder d (⟨2 * k.val, by omega⟩, 1) = k.castSucc := by
  ext; simp [distinguishedBorder]

@[simp] theorem distinguishedBorder_odd_zero {d : ℕ} (k : Fin d) :
    distinguishedBorder d (⟨2 * k.val + 1, by omega⟩, 0) = k.castSucc := by
  ext; simp [distinguishedBorder]; omega

@[simp] theorem distinguishedBorder_odd_one {d : ℕ} (k : Fin d) :
    distinguishedBorder d (⟨2 * k.val + 1, by omega⟩, 1) = Fin.last d := by
  simp [distinguishedBorder]

/-- Splicing `topLeftDistinguished b`, `distinguishedBorder d`, and `b (Fin.last d)` produces
`LambdaS2.distinguished b`. -/
theorem blockBorderLambda_topLeftDistinguished_distinguishedBorder {k V : Type*} [CommRing k]
    [AddCommGroup V] [Module k V] {d : ℕ} (b : Module.Basis (Fin (d + 1)) k V) :
    LambdaS2.blockBorderLambda (k := k) (V := V) (topLeftDistinguished b)
        (⨂ₜ[k] q, b (distinguishedBorder d q)) (b (Fin.last d)) =
      LambdaS2.distinguished b := by
  rw [topLeftDistinguished_def, topLeftDistinguishedTensor_def,
    LambdaS2.blockBorderLambda_mkQ, blockBorderTensor_tprod, LambdaS2.distinguished_def,
    distinguishedTensor_eq_tprod_color]
  congr 1; congr 1; ext ⟨⟨i, j⟩, hij⟩
  have hij' : i.val < j.val := hij
  by_cases hj : j.val < 2 * d
  · rw [borderEntry_of_lt _ _ _ hj]
    apply congrArg b; ext
    simp only [distinguishedColor_def, Fin.val_castSucc]
  · by_cases hi : i.val < 2 * d
    · rw [borderEntry_of_col _ _ _ (show i.val < 2 * d from hi) (show 2 * d ≤ j.val by omega)]
      apply congrArg b; ext
      simp only [distinguishedBorder_def, distinguishedColor_def]
      have hjmod : j.val % 2 = j.val - 2 * d := by omega
      have hjdiv : j.val / 2 = d := by omega
      have hdiv : i.val / 2 ≤ j.val / 2 := Nat.div_le_div_right hij'.le
      rw [hjmod]
      split_ifs with hmod
      · simp [hjdiv]; omega
      · simp [min_eq_left hdiv]
    · rw [borderEntry_of_corner _ _ _ (show 2 * d ≤ i.val by omega)]
      apply congrArg b; ext
      have hi_eq : i.val = 2 * d := by omega
      have hj_eq : j.val = 2 * d + 1 := by omega
      simp only [distinguishedColor_def, Fin.val_last, hi_eq, hj_eq]
      have hm0 : 2 * d % 2 = 0 := by omega
      have hm1 : (2 * d + 1) % 2 = 1 := by omega
      have hd0 : 2 * d / 2 = d := by omega
      have hd1 : (2 * d + 1) / 2 = d := by omega
      simp [hm0, hm1, hd0, hd1]

private lemma exists_topLeft_rep {K V : Type*} [Field K] (hchar2 : ringChar K ≠ 2)
    [AddCommGroup V] [Module K V] {d : ℕ} (b : Module.Basis (Fin (d + 1)) K V)
    (p : sym2LT (2 * d)) (s : Fin d) :
    ∃ c : sym2LT (2 * d) → Fin d,
      c p = s ∧
      (∀ t : Fin d, {q : sym2LT (2 * d) | c q = t}.ncard = 2 * d - 1) ∧
      LambdaS2.mkQ K V (2 * d) (⨂ₜ[K] q, b (c q).castSucc) = topLeftDistinguished b := by
  let eSub := Pi.basisFun K (Fin d)
  obtain ⟨P, hcol, hgen⟩ :=
    exists_homCycleFree_partitionGen_eq_distinguished_of_ringChar_ne_two hchar2 eSub p s
  let c : sym2LT (2 * d) → Fin d := fun q ↦ P.1.toEdgeLabeling ((edgeEquivSym2LT (2 * d)).symm q)
  refine ⟨c, hcol, ?_, ?_⟩
  · intro t
    let emb : sym2LT (2 * d) → Sym2 (Fin (2 * d)) :=
      fun q ↦ ((edgeEquivSym2LT (2 * d)).symm q).1
    have hemb : Function.Injective emb :=
      Subtype.val_injective.comp (edgeEquivSym2LT (2 * d)).symm.injective
    have himg : emb '' {q : sym2LT (2 * d) | c q = t} = (P.1.comp t).edgeSet := by
      ext e
      refine ⟨fun ⟨q, hq, h⟩ ↦ h ▸ ((P.1.toEdgeLabeling_eq_iff _ t).mp hq), fun he ↦ ?_⟩
      have heT := edgeSet_mono (P.1.comp_le t) he
      refine ⟨edgeEquivSym2LT (2 * d) ⟨e, heT⟩, ?_, ?_⟩
      · dsimp only [c, Set.mem_ofPred_eq]
        rw [Equiv.symm_apply_apply, P.1.toEdgeLabeling_eq_iff]
        exact he
      · exact congrArg Subtype.val (Equiv.symm_apply_apply (edgeEquivSym2LT (2 * d)) ⟨e, heT⟩)
    rw [← P.comp_ncard_edgeSet t, ← himg]
    exact (Set.ncard_image_of_injective _ hemb).symm
  · let L : (Fin d → K) →ₗ[K] V := eSub.constr K fun i ↦ b i.castSucc
    have hL : ∀ i : Fin d, L (eSub i) = b i.castSucc := fun i ↦ eSub.constr_basis K _ i
    have hmap := congrArg (LambdaS2.mapLinear (n := 2 * d) L) hgen
    rw [mapLinear_distinguished_eq_topLeftDistinguished eSub b L hL] at hmap
    rw [LambdaS2.partitionGen_def, partitionTensor_def, LambdaS2.mapLinear_mkQ,
      TensorS2.mapLinear_tprod] at hmap
    simpa [c, hL] using hmap

private lemma borderEntry_update_topLeft {V : Type*} {m : ℕ} (M : sym2LT m → V)
    (B : Fin m × Fin 2 → V) (corner : V) (p₀ : sym2LT m) (v : V) :
    borderEntry (Function.update M p₀ v) B corner =
      Function.update (borderEntry M B corner) (sym2LTBorderEquiv m (.inl p₀)) v := by
  ext r; obtain ⟨x, rfl⟩ := (sym2LTBorderEquiv m).surjective r
  rcases x with p | q | u
  · simp [Function.update_apply, (sym2LTBorderEquiv m).injective.eq_iff]
  · simp [(sym2LTBorderEquiv m).injective.eq_iff]
  · cases u; simp [(sym2LTBorderEquiv m).injective.eq_iff]

private lemma borderEntry_update_col {V : Type*} {m : ℕ} (M : sym2LT m → V)
    (B : Fin m × Fin 2 → V) (corner : V) (q₀ : Fin m × Fin 2) (v : V) :
    borderEntry M (Function.update B q₀ v) corner =
      Function.update (borderEntry M B corner) (sym2LTBorderEquiv m (.inr (.inl q₀))) v := by
  ext r; obtain ⟨x, rfl⟩ := (sym2LTBorderEquiv m).surjective r
  rcases x with p | q | u
  · simp [(sym2LTBorderEquiv m).injective.eq_iff]
  · simp [Function.update_apply, (sym2LTBorderEquiv m).injective.eq_iff]
  · cases u; simp [(sym2LTBorderEquiv m).injective.eq_iff]

private def swapCol {n : ℕ} {α : Type*} (f : Fin n × Fin 2 → α) (col : Fin 2)
    (i j : Fin n) : Fin n × Fin 2 → α :=
  fun q ↦ if q.2 = col then f (Equiv.swap i j q.1, q.2) else f q

private lemma swapCol_eq_update {n : ℕ} {α : Type*} (f : Fin n × Fin 2 → α) (col : Fin 2)
    (i j : Fin n) :
    swapCol f col i j =
      Function.update (Function.update f (i, col) (f (j, col))) (j, col) (f (i, col)) := by
  ext ⟨r, c⟩; by_cases hc : c = col
  · subst hc; by_cases hrj : r = j
    · subst hrj; simp [swapCol]
    · by_cases hri : r = i
      · subst hri; simp [swapCol, hrj]
      · simp [swapCol, hri, hrj, Equiv.swap_apply_of_ne_of_ne hri hrj]
  · simp [swapCol, hc]

private def swapRows {n : ℕ} {α : Type*} (f : Fin n × Fin 2 → α) (i j : Fin n) :
    Fin n × Fin 2 → α :=
  fun q ↦ f (Equiv.swap i j q.1, q.2)

private lemma swapRows_symm {n : ℕ} {α : Type*} (f : Fin n × Fin 2 → α) (i j : Fin n) :
    swapRows (swapRows f i j) i j = f := by
  ext ⟨r, c⟩; simp [swapRows]

private lemma fin2_cases (c : Fin 2) : c = 0 ∨ c = 1 := by fin_cases c <;> simp

private lemma card_prod_filter_rows {n : ℕ} (P : Fin n × Fin 2 → Prop) [DecidablePred P] :
    #{q : Fin n × Fin 2 | P q} = ∑ i : Fin n, #{c : Fin 2 | P (i, c)} := by
  simp only [Finset.card_filter, Fintype.sum_prod_type]

private lemma card_prod_filter_cols {n : ℕ} (P : Fin n × Fin 2 → Prop) [DecidablePred P] :
    #{q : Fin n × Fin 2 | P q} = #{i : Fin n | P (i, 0)} + #{i : Fin n | P (i, 1)} := by
  simp only [Finset.card_filter, Fintype.sum_prod_type_right, Fin.sum_univ_two]

private lemma eq_zero_of_ncard_last_ge {K V : Type*} [Field K] (hchar2 : ringChar K ≠ 2)
    [AddCommGroup V] [Module K V] {d : ℕ}
    (b : Module.Basis (Fin (d + 1)) K V) (f : Fin (2 * d) × Fin 2 → Fin (d + 1))
    (hcard : 2 * d + 1 ≤ #{q : Fin (2 * d) × Fin 2 | f q = Fin.last d}) :
    LambdaS2.blockBorderLambda (k := K) (V := V) (topLeftDistinguished b) (⨂ₜ[K] q, b (f q))
        (b (Fin.last d)) = 0 := by
  rw [topLeftDistinguished_def, topLeftDistinguishedTensor_def,
    LambdaS2.blockBorderLambda_mkQ, blockBorderTensor_tprod]
  let v : sym2LT (2 * d + 2) → V :=
    borderEntry (fun p ↦ b (distinguishedColor p.1.1 p.1.2).castSucc)
      (fun q ↦ b (f q)) (b (Fin.last d))
  have hle : #{q : Fin (2 * d) × Fin 2 | f q = Fin.last d} ≤ 2 * d * 2 :=
    (Finset.card_filter_le Finset.univ _).trans_eq (by simp)
  refine LambdaS2.mkQ_tprod_eq_zero_of_ncard_eq_ge hchar2 (by omega : 3 ≤ 2 * d + 2)
    (b (Fin.last d)) v ?_
  classical
  let emb : Fin (2 * d) × Fin 2 ↪ sym2LT (2 * d + 2) :=
    ⟨fun q ↦ sym2LTBorderEquiv (2 * d) (.inr (.inl q)),
      (sym2LTBorderEquiv (2 * d)).injective.comp (Sum.inr_injective.comp Sum.inl_injective)⟩
  let c₀ : sym2LT (2 * d + 2) := sym2LTBorderEquiv (2 * d) (.inr (.inr ()))
  let F₀ : Finset (sym2LT (2 * d + 2)) :=
    insert c₀ (({q : Fin (2 * d) × Fin 2 | f q = Fin.last d} : Finset _).map emb)
  have hc₀_not : c₀ ∉ ({q : Fin (2 * d) × Fin 2 | f q = Fin.last d} : Finset _).map emb := by
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, emb, c₀]
    rintro ⟨q, _, hq⟩
    have := (sym2LTBorderEquiv (2 * d)).injective hq
    simp at this
  have hsub : (F₀ : Set (sym2LT (2 * d + 2))) ⊆
      {r : sym2LT (2 * d + 2) | v r = b (Fin.last d)} := by
    intro r hr
    dsimp only [F₀] at hr
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_map, Finset.mem_filter,
      Finset.mem_univ, true_and, emb] at hr
    rcases hr with rfl | ⟨q, hq, rfl⟩
    · simp [v, c₀]
    · simp [v, hq]
  have hcardF : 2 * d + 2 ≤ F₀.card := by
    rw [Finset.card_insert_of_notMem hc₀_not, Finset.card_map]; omega
  rw [← Set.ncard_coe_finset F₀] at hcardF
  exact hcardF.trans (Set.ncard_le_ncard hsub)

private lemma ncard_distinguishedColor_eq {d : ℕ} (s : Fin d) :
    {p : sym2LT (2 * d) | distinguishedColor p.1.1 p.1.2 = s}.ncard = 2 * d - 1 := by
  let emb : sym2LT (2 * d) → Sym2 (Fin (2 * d)) := fun p ↦ ((edgeEquivSym2LT (2 * d)).symm p).1
  have hemb : Function.Injective emb :=
    Subtype.val_injective.comp (edgeEquivSym2LT (2 * d)).symm.injective
  have himg : emb '' {p : sym2LT (2 * d) | distinguishedColor p.1.1 p.1.2 = s} =
      ((distinguishedPartition d).1.comp s).edgeSet := by
    ext e
    refine ⟨fun ⟨p, hp, h⟩ ↦ ?_, fun he ↦ ?_⟩
    · subst h; dsimp only [emb]
      rw [← (distinguishedPartition d).1.toEdgeLabeling_eq_iff, edgeEquivSym2LT_symm_apply,
        distinguishedPartition_toEdgeLabeling (ne_of_lt p.2)]
      exact hp
    · have heT := edgeSet_mono ((distinguishedPartition d).1.comp_le s) he
      let p := edgeEquivSym2LT (2 * d) ⟨e, heT⟩
      have hp : (edgeEquivSym2LT (2 * d)).symm p = ⟨e, heT⟩ := Equiv.symm_apply_apply _ _
      refine ⟨p, ?_, congrArg Subtype.val hp⟩
      rw [← (distinguishedPartition d).1.toEdgeLabeling_eq_iff ⟨e, heT⟩ s] at he
      dsimp only [Set.mem_ofPred_eq]
      rw [← he, ← hp, edgeEquivSym2LT_symm_apply,
        distinguishedPartition_toEdgeLabeling (ne_of_lt p.2)]
  rw [← (distinguishedPartition d).comp_ncard_edgeSet s, ← himg]
  exact (Set.ncard_image_of_injective _ hemb).symm

private lemma eq_zero_of_ncard_castSucc_ge {K V : Type*} [Field K] (hchar2 : ringChar K ≠ 2)
    [AddCommGroup V] [Module K V] {d : ℕ}
    (b : Module.Basis (Fin (d + 1)) K V) (f : Fin (2 * d) × Fin 2 → Fin (d + 1)) (s : Fin d)
    (hcard : 3 ≤ #{q : Fin (2 * d) × Fin 2 | f q = s.castSucc}) :
    LambdaS2.blockBorderLambda (k := K) (V := V) (topLeftDistinguished b) (⨂ₜ[K] q, b (f q))
        (b (Fin.last d)) = 0 := by
  rw [topLeftDistinguished_def, topLeftDistinguishedTensor_def,
    LambdaS2.blockBorderLambda_mkQ, blockBorderTensor_tprod]
  let v : sym2LT (2 * d + 2) → V :=
    borderEntry (fun p ↦ b (distinguishedColor p.1.1 p.1.2).castSucc)
      (fun q ↦ b (f q)) (b (Fin.last d))
  refine LambdaS2.mkQ_tprod_eq_zero_of_ncard_eq_ge hchar2
    (by have := s.isLt; omega : 3 ≤ 2 * d + 2) (b s.castSucc) v ?_
  classical
  let eL : sym2LT (2 * d) ↪ sym2LT (2 * d + 2) :=
    ⟨fun p ↦ sym2LTBorderEquiv (2 * d) (.inl p),
      (sym2LTBorderEquiv (2 * d)).injective.comp Sum.inl_injective⟩
  let eR : Fin (2 * d) × Fin 2 ↪ sym2LT (2 * d + 2) :=
    ⟨fun q ↦ sym2LTBorderEquiv (2 * d) (.inr (.inl q)),
      (sym2LTBorderEquiv (2 * d)).injective.comp (Sum.inr_injective.comp Sum.inl_injective)⟩
  let FA : Finset (sym2LT (2 * d + 2)) :=
    ({p : sym2LT (2 * d) | distinguishedColor p.1.1 p.1.2 = s} : Finset _).map eL
  let FB : Finset (sym2LT (2 * d + 2)) :=
    ({q : Fin (2 * d) × Fin 2 | f q = s.castSucc} : Finset _).map eR
  have hdisj : Disjoint FA FB := by
    rw [Finset.disjoint_left]
    simp only [FA, FB, Finset.mem_map, eL, eR, Function.Embedding.coeFn_mk]
    rintro _ ⟨p, _, rfl⟩ ⟨q, _, hq⟩
    have := (sym2LTBorderEquiv (2 * d)).injective hq
    simp at this
  have hsub : ((FA ∪ FB : Finset _) : Set (sym2LT (2 * d + 2))) ⊆
      {r : sym2LT (2 * d + 2) | v r = b s.castSucc} := by
    intro r hr
    simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, FA, FB, Finset.mem_map,
      Finset.mem_filter, Finset.mem_univ, true_and, eL, eR, Function.Embedding.coeFn_mk] at hr
    rcases hr with ⟨p, hp, rfl⟩ | ⟨q, hq, rfl⟩
    · simp [v, hp]
    · simp [v, hq]
  have hFA : FA.card = 2 * d - 1 := by
    rw [Finset.card_map, ← Set.ncard_coe_finset]
    simpa [Set.coe_toFinset] using ncard_distinguishedColor_eq s
  have hFB : 3 ≤ FB.card := by rw [Finset.card_map]; exact hcard
  have hcardU : 2 * d + 2 ≤ (FA ∪ FB).card := by
    rw [Finset.card_union_of_disjoint hdisj, hFA]; omega
  rw [← Set.ncard_coe_finset (FA ∪ FB)] at hcardU
  exact hcardU.trans (Set.ncard_le_ncard hsub)

private lemma eq_zero_of_same_row_last {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {d : ℕ} (b : Module.Basis (Fin (d + 1)) K V) (f : Fin (2 * d) × Fin 2 → Fin (d + 1))
    (i : Fin (2 * d)) (h0 : f (i, 0) = Fin.last d) (h1 : f (i, 1) = Fin.last d) :
    LambdaS2.blockBorderLambda (k := K) (V := V) (topLeftDistinguished b) (⨂ₜ[K] q, b (f q))
        (b (Fin.last d)) = 0 := by
  rw [topLeftDistinguished_def, topLeftDistinguishedTensor_def,
    LambdaS2.blockBorderLambda_mkQ, blockBorderTensor_tprod, LambdaS2.mkQ_eq_zero_iff]
  have hxy : i.castAdd 2 < (⟨2 * d + (0 : Fin 2).val, by omega⟩ : Fin (2 * d + 2)) :=
    Fin.lt_def.mpr (by dsimp; omega)
  have hyz : (⟨2 * d + (0 : Fin 2).val, by omega⟩ : Fin (2 * d + 2)) <
      ⟨2 * d + (1 : Fin 2).val, by omega⟩ := Fin.lt_def.mpr (by dsimp; omega)
  let M₀ : sym2LT (2 * d) → V := fun p ↦ b (distinguishedColor p.1.1 p.1.2).castSucc
  refine tprod_mem_idealS2 hxy hyz ?_ ?_
  · rw [borderEntry_col M₀ (fun q ↦ b (f q)) (b (Fin.last d)) i 0,
      borderEntry_col M₀ (fun q ↦ b (f q)) (b (Fin.last d)) i 1, h0, h1]
  · rw [borderEntry_col M₀ (fun q ↦ b (f q)) (b (Fin.last d)) i 1]
    exact (congrArg b h1).trans (borderEntry_corner M₀ (fun q ↦ b (f q)) (b (Fin.last d))).symm

private lemma eq_zero_of_same_col_castSucc {K V : Type*} [Field K] (hchar2 : ringChar K ≠ 2)
    [AddCommGroup V] [Module K V] {d : ℕ} (b : Module.Basis (Fin (d + 1)) K V)
    (f : Fin (2 * d) × Fin 2 → Fin (d + 1)) (col : Fin 2) {i j : Fin (2 * d)} (hij : i < j)
    (s : Fin d) (hi : f (i, col) = s.castSucc) (hj : f (j, col) = s.castSucc) :
    LambdaS2.blockBorderLambda (k := K) (V := V) (topLeftDistinguished b) (⨂ₜ[K] q, b (f q))
        (b (Fin.last d)) = 0 := by
  obtain ⟨c, hc_ij, _, hc_eq⟩ := exists_topLeft_rep hchar2 b ⟨(i, j), hij⟩ s
  rw [← hc_eq, LambdaS2.blockBorderLambda_mkQ, blockBorderTensor_tprod, LambdaS2.mkQ_eq_zero_iff]
  have hxy : i.castAdd 2 < j.castAdd 2 := Fin.lt_def.mpr hij
  have hyz : j.castAdd 2 < (⟨2 * d + col.val, by omega⟩ : Fin (2 * d + 2)) :=
    Fin.lt_def.mpr (by dsimp; omega)
  let M₀ : sym2LT (2 * d) → V := fun p ↦ b (c p).castSucc
  refine tprod_mem_idealS2 hxy hyz ?_ ?_
  · rw [borderEntry_castAdd M₀ (fun q ↦ b (f q)) (b (Fin.last d)) hij,
      borderEntry_col M₀ (fun q ↦ b (f q)) (b (Fin.last d)) i col]
    dsimp only [M₀]; rw [hc_ij, hi]
  · rw [borderEntry_col M₀ (fun q ↦ b (f q)) (b (Fin.last d)) i col,
      borderEntry_col M₀ (fun q ↦ b (f q)) (b (Fin.last d)) j col, hi, hj]

private def IsValidBorder {d : ℕ} (f : Fin (2 * d) × Fin 2 → Fin (d + 1)) : Prop :=
  (∀ i : Fin (2 * d), f (i, 0) = Fin.last d ↔ f (i, 1) ≠ Fin.last d) ∧
    (∀ (col : Fin 2) (s : Fin d), ∃! i : Fin (2 * d), f (i, col) = s.castSucc)

private lemma isValidBorder_of_ne_zero {K V : Type*} [Field K] (hchar2 : ringChar K ≠ 2)
    [AddCommGroup V] [Module K V] {d : ℕ}
    (b : Module.Basis (Fin (d + 1)) K V) (f : Fin (2 * d) × Fin 2 → Fin (d + 1))
    (hne : LambdaS2.blockBorderLambda (k := K) (V := V) (topLeftDistinguished b)
      (⨂ₜ[K] q, b (f q)) (b (Fin.last d)) ≠ 0) :
    IsValidBorder f := by
  classical
  have hlast_le : #{q : Fin (2 * d) × Fin 2 | f q = Fin.last d} ≤ 2 * d := by
    by_contra hgt; exact hne (eq_zero_of_ncard_last_ge hchar2 b f (by omega))
  have hs_le (s : Fin d) : #{q : Fin (2 * d) × Fin 2 | f q = s.castSucc} ≤ 2 := by
    by_contra hgt; exact hne (eq_zero_of_ncard_castSucc_ge hchar2 b f s (by omega))
  have htot :
      #{q : Fin (2 * d) × Fin 2 | f q = Fin.last d} +
        ∑ s : Fin d, #{q : Fin (2 * d) × Fin 2 | f q = s.castSucc} = 4 * d := by
    have hpart : ∑ c : Fin (d + 1), #{q : Fin (2 * d) × Fin 2 | f q = c} = 4 * d := by
      rw [← Finset.card_eq_sum_card_fiberwise (f := f) (fun _ _ ↦ Finset.mem_univ _),
        Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      omega
    rwa [Fin.sum_univ_castSucc, add_comm] at hpart
  have hsum_le : ∑ s : Fin d, #{q : Fin (2 * d) × Fin 2 | f q = s.castSucc} ≤ 2 * d := by
    calc ∑ s : Fin d, #{q : Fin (2 * d) × Fin 2 | f q = s.castSucc}
        ≤ ∑ _s : Fin d, 2 := Finset.sum_le_sum fun s _ ↦ hs_le s
      _ = 2 * d := by simp [mul_comm]
  have hlast_eq : #{q : Fin (2 * d) × Fin 2 | f q = Fin.last d} = 2 * d := by omega
  have hsum_eq : ∑ s : Fin d, #{q : Fin (2 * d) × Fin 2 | f q = s.castSucc} = ∑ _s : Fin d, 2 := by
    rw [show ∑ _s : Fin d, 2 = 2 * d by simp [mul_comm]]; omega
  have hs_eq (s : Fin d) : #{q : Fin (2 * d) × Fin 2 | f q = s.castSucc} = 2 :=
    (Finset.sum_eq_sum_iff_of_le (fun s' _ ↦ hs_le s')).mp hsum_eq s (Finset.mem_univ s)
  have hrow_le (i : Fin (2 * d)) : #{c : Fin 2 | f (i, c) = Fin.last d} ≤ 1 := by
    by_contra hgt
    have hall : #{c : Fin 2 | f (i, c) = Fin.last d} = 2 := by
      have := (Finset.card_filter_le (Finset.univ : Finset (Fin 2)) (fun c ↦ f (i, c) = Fin.last d))
      simp only [Finset.card_univ, Fintype.card_fin] at this; omega
    have hsub := (Finset.eq_univ_of_card ({c : Fin 2 | f (i, c) = Fin.last d} : Finset _)
      (by simpa [Fintype.card_fin] using hall)).symm.subset
    exact hne (eq_zero_of_same_row_last b f i
      (by simpa using hsub (Finset.mem_univ 0)) (by simpa using hsub (Finset.mem_univ 1)))
  have hrow_sum : ∑ i : Fin (2 * d), #{c : Fin 2 | f (i, c) = Fin.last d} = 2 * d := by
    rw [← card_prod_filter_rows (fun q ↦ f q = Fin.last d), hlast_eq]
  have hrow_eq (i : Fin (2 * d)) : #{c : Fin 2 | f (i, c) = Fin.last d} = 1 :=
    (Finset.sum_eq_sum_iff_of_le (fun i' _ ↦ hrow_le i')).mp
      (hrow_sum.trans (by simp)) i (Finset.mem_univ i)
  refine ⟨fun i ↦ ?_, fun col s ↦ ?_⟩
  · obtain ⟨c, hc⟩ := Finset.card_eq_one.mp (hrow_eq i)
    have hm0 : (0 : Fin 2) ∈ ({c} : Finset (Fin 2)) ↔ f (i, 0) = Fin.last d := by rw [← hc]; simp
    have hm1 : (1 : Fin 2) ∈ ({c} : Finset (Fin 2)) ↔ f (i, 1) = Fin.last d := by rw [← hc]; simp
    rcases fin2_cases c with rfl | rfl <;> simp_all
  · have hcol_le (col' : Fin 2) : #{i : Fin (2 * d) | f (i, col') = s.castSucc} ≤ 1 := by
      by_contra hgt
      have hgt' : 1 < #{i : Fin (2 * d) | f (i, col') = s.castSucc} := by omega
      obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp hgt'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      rcases lt_or_gt_of_ne hij with hlt | hlt
      · exact hne (eq_zero_of_same_col_castSucc hchar2 b f col' hlt s hi hj)
      · exact hne (eq_zero_of_same_col_castSucc hchar2 b f col' hlt s hj hi)
    have hcol_sum : #{i : Fin (2 * d) | f (i, 0) = s.castSucc} +
        #{i : Fin (2 * d) | f (i, 1) = s.castSucc} = 2 := by
      rw [← card_prod_filter_cols (fun q ↦ f q = s.castSucc), hs_eq s]
    have hcol_eq : #{i : Fin (2 * d) | f (i, col) = s.castSucc} = 1 := by
      have h0 := hcol_le 0; have h1 := hcol_le 1
      rcases fin2_cases col with rfl | rfl <;> omega
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hcol_eq
    refine ⟨i, ?_, fun j hj ↦ Finset.mem_singleton.mp (by rw [← hi]; simpa using hj)⟩
    have : i ∈ ({i} : Finset (Fin (2 * d))) := Finset.mem_singleton_self i
    rw [← hi] at this; simpa using this

/-- Claim 1 of Lemma 4.3 (`main.tex:1586-1601`): swapping two distinct `Fin d` basis entries in
the same border column negates `blockBorderLambda (topLeftDistinguished b) (⨂ₜ q, b (f q))`. -/
theorem blockBorderLambda_topLeftDistinguished_swapCol {K V : Type*} [Field K]
    (hchar2 : ringChar K ≠ 2) [AddCommGroup V] [Module K V] {d : ℕ}
    (b : Module.Basis (Fin (d + 1)) K V) (f : Fin (2 * d) × Fin 2 → Fin (d + 1))
    (col : Fin 2) {i j : Fin (2 * d)} (hij : i ≠ j) {s t : Fin d} (hst : s ≠ t)
    (hi : f (i, col) = s.castSucc) (hj : f (j, col) = t.castSucc) :
    LambdaS2.blockBorderLambda (k := K) (V := V) (topLeftDistinguished b)
        (⨂ₜ[K] q, b (if q.2 = col then f (Equiv.swap i j q.1, q.2) else f q))
        (b (Fin.last d)) =
      -LambdaS2.blockBorderLambda (k := K) (V := V) (topLeftDistinguished b)
        (⨂ₜ[K] q, b (f q)) (b (Fin.last d)) := by
  have swap_lt {i' j' : Fin (2 * d)} (hij' : i' < j') {s' t' : Fin d} (hst' : s' ≠ t')
      (f₀ : Fin (2 * d) × Fin 2 → Fin (d + 1))
      (hi' : f₀ (i', col) = s'.castSucc) (hj' : f₀ (j', col) = t'.castSucc) :
      LambdaS2.blockBorderLambda (k := K) (V := V) (topLeftDistinguished b)
          (⨂ₜ[K] q, b (swapCol f₀ col i' j' q)) (b (Fin.last d)) =
        -LambdaS2.blockBorderLambda (k := K) (V := V) (topLeftDistinguished b)
          (⨂ₜ[K] q, b (f₀ q)) (b (Fin.last d)) := by
    have hd2 : 2 ≤ d := by
      have := s'.isLt; have := t'.isLt; have := Fin.val_ne_of_ne hst'; omega
    obtain ⟨c, hc_ij, hc_ncard, hc_eq⟩ := exists_topLeft_rep hchar2 b ⟨(i', j'), hij'⟩ s'
    let M₀ : sym2LT (2 * d) → V := fun p ↦ b (c p).castSucc
    let v₀ : sym2LT (2 * d + 2) → V := borderEntry M₀ (fun q ↦ b (f₀ q)) (b (Fin.last d))
    let x : Fin (2 * d + 2) := i'.castAdd 2
    let y : Fin (2 * d + 2) := j'.castAdd 2
    let z : Fin (2 * d + 2) := ⟨2 * d + col.val, by omega⟩
    have hxy : x < y := Fin.lt_def.mpr hij'
    have hyz : y < z := Fin.lt_def.mpr (by dsimp [y, z]; omega)
    have hthree := LambdaS2.mkQ_triangle_three_sum_eq_zero (isUnit_two_of_ringChar_ne hchar2)
      v₀ hxy hyz (b s'.castSucc) (b t'.castSucc)
    have hv₀_xy : v₀ ⟨(x, y), hxy⟩ = b s'.castSucc := by
      dsimp only [v₀, M₀]; rw [borderEntry_castAdd _ _ _ hij', hc_ij]
    have hv₀_xz : v₀ ⟨(x, z), hxy.trans hyz⟩ = b s'.castSucc := by
      dsimp only [v₀]; rw [borderEntry_col _ _ _ i' col, hi']
    have hv₀_yz : v₀ ⟨(y, z), hyz⟩ = b t'.castSucc := by
      dsimp only [v₀]; rw [borderEntry_col _ _ _ j' col, hj']
    have ht1 : triangleUpdate v₀ hxy hyz (b s'.castSucc) (b s'.castSucc) (b t'.castSucc) = v₀ := by
      simpa [hv₀_xy, hv₀_xz, hv₀_yz] using triangleUpdate_self v₀ hxy hyz
    have h_ex : sym2LTBorderEquiv (2 * d) (.inl ⟨(i', j'), hij'⟩) = ⟨(x, y), hxy⟩ := by
      rw [sym2LTBorderEquiv_inl]
    have h_ez1 : sym2LTBorderEquiv (2 * d) (.inr (.inl (i', col))) =
        ⟨(x, z), hxy.trans hyz⟩ := by
      rw [sym2LTBorderEquiv_inr_inl]
    have h_ez2 : sym2LTBorderEquiv (2 * d) (.inr (.inl (j', col))) = ⟨(y, z), hyz⟩ := by
      rw [sym2LTBorderEquiv_inr_inl]
    have hne_xy_xz : (⟨(x, y), hxy⟩ : sym2LT _) ≠ ⟨(x, z), hxy.trans hyz⟩ :=
      fun h ↦ hyz.ne (congrArg (·.1.2) h)
    have hne_xy_yz : (⟨(x, y), hxy⟩ : sym2LT _) ≠ ⟨(y, z), hyz⟩ :=
      fun h ↦ hxy.ne (congrArg (·.1.1) h)
    have hne_xz_yz : (⟨(x, z), hxy.trans hyz⟩ : sym2LT _) ≠ ⟨(y, z), hyz⟩ :=
      fun h ↦ hxy.ne (congrArg (·.1.1) h)
    have hupd_col (c₁ c₂ : Fin (d + 1)) :
        (fun q ↦ b (Function.update (Function.update f₀ (i', col) c₁) (j', col) c₂ q)) =
          Function.update (Function.update (fun q ↦ b (f₀ q)) (i', col) (b c₁))
            (j', col) (b c₂) := by
      ext q; by_cases hq2 : q = (j', col)
      · subst hq2; simp
      · by_cases hq1 : q = (i', col)
        · subst hq1; simp [hq2]
        · simp [hq1, hq2]
    have ht2 : triangleUpdate v₀ hxy hyz (b s'.castSucc) (b t'.castSucc) (b s'.castSucc) =
        borderEntry M₀ (fun q ↦ b (swapCol f₀ col i' j' q)) (b (Fin.last d)) := by
      rw [swapCol_eq_update, hi', hj', hupd_col, borderEntry_update_col, borderEntry_update_col,
        h_ez1, h_ez2, triangleUpdate_def]
      conv_lhs => arg 1; arg 1; arg 3; rw [← hv₀_xy]
      rw [Function.update_eq_self]
    let f'' := Function.update (Function.update f₀ (i', col) s'.castSucc) (j', col) s'.castSucc
    have ht3 : triangleUpdate v₀ hxy hyz (b t'.castSucc) (b s'.castSucc) (b s'.castSucc) =
        borderEntry (fun p ↦ b (Function.update c ⟨(i', j'), hij'⟩ t' p).castSucc)
          (fun q ↦ b (f'' q)) (b (Fin.last d)) := by
      have hc' : (fun p ↦ b (Function.update c ⟨(i', j'), hij'⟩ t' p).castSucc) =
          Function.update M₀ ⟨(i', j'), hij'⟩ (b t'.castSucc) := by
        ext p; by_cases hp : p = ⟨(i', j'), hij'⟩ <;> simp [M₀, hp]
      rw [hc', borderEntry_update_topLeft, hupd_col, borderEntry_update_col,
        borderEntry_update_col, h_ex, h_ez1, h_ez2, triangleUpdate_def,
        Function.update_comm hne_xy_xz, Function.update_comm hne_xy_yz,
        Function.update_comm hne_xz_yz]
    have hzero3 :
        LambdaS2.mkQ K V (2 * d) (⨂ₜ[K] p, b (Function.update c ⟨(i', j'), hij'⟩ t' p).castSucc) =
          0 := by
      refine LambdaS2.mkQ_tprod_eq_zero_of_ncard_eq_ge hchar2 (by omega : 3 ≤ 2 * d)
        (b t'.castSucc) _ ?_
      let St : Set (sym2LT (2 * d)) := {p | c p = t'}
      have hp_not : ⟨(i', j'), hij'⟩ ∉ St := fun h ↦ hst' (hc_ij.symm.trans h)
      have hsub : insert ⟨(i', j'), hij'⟩ St ⊆
          {p | b (Function.update c ⟨(i', j'), hij'⟩ t' p).castSucc = b t'.castSucc} := by
        rintro p (rfl | hpSt)
        · simp
        · have hp_ne : p ≠ ⟨(i', j'), hij'⟩ := fun h ↦ hp_not (h ▸ hpSt)
          simp [hp_ne, show c p = t' from hpSt]
      have hnc : 2 * d ≤ (insert ⟨(i', j'), hij'⟩ St).ncard := by
        rw [Set.ncard_insert_of_notMem hp_not, hc_ncard t']; omega
      exact hnc.trans (Set.ncard_le_ncard hsub)
    have ht3_zero :
        LambdaS2.mkQ K V (2 * d + 2) (⨂ₜ[K] p, triangleUpdate v₀ hxy hyz
          (b t'.castSucc) (b s'.castSucc) (b s'.castSucc) p) = 0 := by
      rw [ht3, ← blockBorderTensor_tprod, ← LambdaS2.blockBorderLambda_mkQ (k := K) (V := V),
        hzero3, map_zero, LinearMap.zero_apply, LinearMap.zero_apply]
    simp only [triangleTprod_def] at hthree
    rw [ht1, ht2, ht3_zero, add_zero] at hthree
    rw [← hc_eq, LambdaS2.blockBorderLambda_mkQ, LambdaS2.blockBorderLambda_mkQ,
      blockBorderTensor_tprod, blockBorderTensor_tprod]
    exact eq_neg_of_add_eq_zero_right hthree
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact swap_lt hlt hst f hi hj
  · change LambdaS2.blockBorderLambda (k := K) (V := V) (topLeftDistinguished b)
        (⨂ₜ[K] q, b (swapCol f col i j q)) (b (Fin.last d)) = _
    rw [show swapCol f col i j = swapCol f col j i from by
      ext q; simp [swapCol, Equiv.swap_comm]]
    exact swap_lt hgt hst.symm f hj hi

/-- Claim 2 of Lemma 4.3 (`main.tex:1603-1647`): swapping two rows `i ≠ j` of the form
`(e_d, e_s)` and `(e_s, e_d)` negates `blockBorderLambda (topLeftDistinguished b) (⨂ₜ q, b (f q))`.
-/
theorem blockBorderLambda_topLeftDistinguished_swapCrossRow {K V : Type*} [Field K]
    (hchar2 : ringChar K ≠ 2) [AddCommGroup V] [Module K V] {d : ℕ}
    (b : Module.Basis (Fin (d + 1)) K V) (f : Fin (2 * d) × Fin 2 → Fin (d + 1))
    {i j : Fin (2 * d)} (hij : i ≠ j) (s : Fin d)
    (hi0 : f (i, 0) = Fin.last d) (hi1 : f (i, 1) = s.castSucc)
    (hj0 : f (j, 0) = s.castSucc) (hj1 : f (j, 1) = Fin.last d) :
    LambdaS2.blockBorderLambda (k := K) (V := V) (topLeftDistinguished b)
        (⨂ₜ[K] q, b (f (Equiv.swap i j q.1, q.2))) (b (Fin.last d)) =
      -LambdaS2.blockBorderLambda (k := K) (V := V) (topLeftDistinguished b)
        (⨂ₜ[K] q, b (f q)) (b (Fin.last d)) := by
  have swap_lt {i' j' : Fin (2 * d)} (hij' : i' < j') (f₀ : Fin (2 * d) × Fin 2 → Fin (d + 1))
      (hi0' : f₀ (i', 0) = Fin.last d) (hi1' : f₀ (i', 1) = s.castSucc)
      (hj0' : f₀ (j', 0) = s.castSucc) (hj1' : f₀ (j', 1) = Fin.last d) :
      LambdaS2.blockBorderLambda (k := K) (V := V) (topLeftDistinguished b)
          (⨂ₜ[K] q, b (swapRows f₀ i' j' q)) (b (Fin.last d)) =
        -LambdaS2.blockBorderLambda (k := K) (V := V) (topLeftDistinguished b)
          (⨂ₜ[K] q, b (f₀ q)) (b (Fin.last d)) := by
    obtain ⟨c, hc_ij, _, hc_eq⟩ := exists_topLeft_rep hchar2 b ⟨(i', j'), hij'⟩ s
    rw [← hc_eq, LambdaS2.blockBorderLambda_mkQ, LambdaS2.blockBorderLambda_mkQ,
      blockBorderTensor_tprod, blockBorderTensor_tprod]
    let u₁ : Fin (2 * d + 2) := i'.castAdd 2
    let u₂ : Fin (2 * d + 2) := j'.castAdd 2
    let v₁ : Fin (2 * d + 2) := ⟨2 * d, by omega⟩
    let v₂ : Fin (2 * d + 2) := ⟨2 * d + 1, by omega⟩
    have hu : u₁ < u₂ := Fin.lt_def.mpr hij'
    have huv : u₂ < v₁ := Fin.lt_def.mpr (by dsimp [u₂, v₁]; omega)
    have hv : v₁ < v₂ := Fin.lt_def.mpr (by dsimp [v₁, v₂]; omega)
    refine LambdaS2.fourVertexBlockSwap_of_ringChar_ne_two hchar2 hu huv hv
      (b s.castSucc) (b (Fin.last d)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro r hr1 hr2 hr3 hr4
      obtain ⟨x, rfl⟩ := (sym2LTBorderEquiv (2 * d)).surjective r
      rcases x with p | (⟨r₀, col⟩ | ⟨⟩)
      · rw [borderEntry_inl, borderEntry_inl]
      · have hne1 : r₀ ≠ i' := by
          intro h; subst h; rcases fin2_cases col with rfl | rfl
          · exact hr1 (sym2LTBorderEquiv_inr_inl r₀ 0)
          · exact hr2 (sym2LTBorderEquiv_inr_inl r₀ 1)
        have hne2 : r₀ ≠ j' := by
          intro h; subst h; rcases fin2_cases col with rfl | rfl
          · exact hr3 (sym2LTBorderEquiv_inr_inl r₀ 0)
          · exact hr4 (sym2LTBorderEquiv_inr_inl r₀ 1)
        rw [borderEntry_col_equiv, borderEntry_col_equiv]
        simp [swapRows, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
      · rw [borderEntry_corner_equiv, borderEntry_corner_equiv]
    · rw [borderEntry_castAdd _ _ _ hij', hc_ij]
    · exact borderEntry_corner _ _ _
    · change borderEntry _ _ _ ⟨(i'.castAdd 2, ⟨2 * d + (0 : Fin 2).val, _⟩), _⟩ = _
      rw [borderEntry_col, hi0']
    · change borderEntry _ _ _ ⟨(i'.castAdd 2, ⟨2 * d + (1 : Fin 2).val, _⟩), _⟩ = _
      rw [borderEntry_col, hi1']
    · change borderEntry _ _ _ ⟨(j'.castAdd 2, ⟨2 * d + (0 : Fin 2).val, _⟩), _⟩ = _
      rw [borderEntry_col, hj0']
    · change borderEntry _ _ _ ⟨(j'.castAdd 2, ⟨2 * d + (1 : Fin 2).val, _⟩), _⟩ = _
      rw [borderEntry_col, hj1']
    · change borderEntry _ _ _ ⟨(i'.castAdd 2, ⟨2 * d + (0 : Fin 2).val, _⟩), _⟩ = _
      rw [borderEntry_col]; simp [swapRows, hj0']
    · change borderEntry _ _ _ ⟨(i'.castAdd 2, ⟨2 * d + (1 : Fin 2).val, _⟩), _⟩ = _
      rw [borderEntry_col]; simp [swapRows, hj1']
    · change borderEntry _ _ _ ⟨(j'.castAdd 2, ⟨2 * d + (0 : Fin 2).val, _⟩), _⟩ = _
      rw [borderEntry_col]; simp [swapRows, hi0']
    · change borderEntry _ _ _ ⟨(j'.castAdd 2, ⟨2 * d + (1 : Fin 2).val, _⟩), _⟩ = _
      rw [borderEntry_col]; simp [swapRows, hi1']
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact swap_lt hlt f hi0 hi1 hj0 hj1
  · have hswap := swap_lt hgt (swapRows f j i) (by simpa [swapRows] using hi0)
      (by simpa [swapRows] using hi1) (by simpa [swapRows] using hj0)
      (by simpa [swapRows] using hj1)
    rw [swapRows_symm] at hswap
    change LambdaS2.blockBorderLambda (k := K) (V := V) (topLeftDistinguished b)
        (⨂ₜ[K] q, b (swapRows f i j q)) (b (Fin.last d)) = _
    rw [show swapRows f i j = swapRows f j i from by ext ⟨r, c⟩; simp [swapRows, Equiv.swap_comm]]
    exact neg_inj.mp (by rw [hswap, neg_neg])

private lemma isValidBorder_swapCol {d : ℕ} {f : Fin (2 * d) × Fin 2 → Fin (d + 1)}
    (hf : IsValidBorder f) (col : Fin 2) {i j : Fin (2 * d)} {s t : Fin d}
    (hi : f (i, col) = s.castSucc) (hj : f (j, col) = t.castSucc) :
    IsValidBorder (swapCol f col i j) := by
  have hother (x : Fin (2 * d)) (hx : f (x, col) ≠ Fin.last d) :
      f (x, 1 - col) = Fin.last d := by
    rcases fin2_cases col with rfl | rfl
    · exact not_not.mp fun h ↦ hx ((hf.1 x).mpr h)
    · rw [show (1 - 1 : Fin 2) = 0 by decide]; exact (hf.1 x).mpr hx
  refine ⟨fun r ↦ ?_, fun col' u ↦ ?_⟩
  · have hbal : swapCol f col i j (r, col) = Fin.last d ↔
        swapCol f col i j (r, 1 - col) ≠ Fin.last d := by
      have hne_col : (1 - col : Fin 2) ≠ col := by
        rcases fin2_cases col with rfl | rfl <;> decide
      simp only [swapCol, ↓reduceIte, hne_col]
      by_cases hri : r = i
      · subst hri
        rw [Equiv.swap_apply_left, hj,
          hother r (by rw [hi]; exact Fin.castSucc_ne_last s)]
        simp [Fin.castSucc_ne_last t]
      · by_cases hrj : r = j
        · subst hrj
          rw [Equiv.swap_apply_right, hi,
            hother r (by rw [hj]; exact Fin.castSucc_ne_last t)]
          simp [Fin.castSucc_ne_last s]
        · rw [Equiv.swap_apply_of_ne_of_ne hri hrj]
          rcases fin2_cases col with rfl | rfl
          · exact hf.1 r
          · rw [show (1 - 1 : Fin 2) = 0 by decide]; exact iff_not_comm.mp (hf.1 r)
    rcases fin2_cases col with rfl | rfl
    · simpa using hbal
    · have hbal' : swapCol f 1 i j (r, 1) = Fin.last d ↔
          swapCol f 1 i j (r, 0) ≠ Fin.last d := by simpa using hbal
      exact iff_not_comm.mp hbal'
  · by_cases hc : col' = col
    · subst hc
      obtain ⟨r₀, hr₀, huniq⟩ := hf.2 col' u
      refine ⟨Equiv.swap i j r₀, by simp [swapCol, hr₀], fun r hr ↦ ?_⟩
      simp only [swapCol, ↓reduceIte] at hr
      exact (Equiv.swap i j).injective (by simpa using huniq _ hr)
    · simpa [swapCol, hc] using hf.2 col' u

private lemma isValidBorder_swapRows {d : ℕ} {f : Fin (2 * d) × Fin 2 → Fin (d + 1)}
    (hf : IsValidBorder f) (i j : Fin (2 * d)) :
    IsValidBorder (swapRows f i j) := by
  refine ⟨fun r ↦ hf.1 (Equiv.swap i j r), fun col u ↦ ?_⟩
  obtain ⟨r₀, hr₀, huniq⟩ := hf.2 col u
  refine ⟨Equiv.swap i j r₀, by simp [swapRows, hr₀], fun r hr ↦ ?_⟩
  exact (Equiv.swap i j).injective (by simpa using huniq _ hr)

private lemma exists_castSucc_of_ne_last {d : ℕ} {c : Fin (d + 1)} (hc : c ≠ Fin.last d) :
    ∃ s : Fin d, c = s.castSucc :=
  ⟨⟨c.val, by have := c.isLt; have : c.val ≠ d := Fin.ext_iff.not.mp hc; omega⟩, Fin.ext rfl⟩

private lemma isValidBorder_card_last {d : ℕ} {f : Fin (2 * d) × Fin 2 → Fin (d + 1)}
    (hf : IsValidBorder f) (col : Fin 2) :
    #{i : Fin (2 * d) | f (i, col) = Fin.last d} = d := by
  classical
  let g : Fin d → Fin (2 * d) := fun s ↦ Classical.choose (hf.2 col s).exists
  have hg_spec (s : Fin d) : f (g s, col) = s.castSucc :=
    Classical.choose_spec (hf.2 col s).exists
  have hg_inj : Function.Injective g := fun s₁ s₂ h ↦
    Fin.castSucc_inj.mp ((hg_spec s₁).symm.trans (by rw [h, hg_spec s₂]))
  have himg : Finset.univ.image g =
      ({i : Fin (2 * d) | f (i, col) ≠ Fin.last d} : Finset (Fin (2 * d))) := by
    ext i
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    refine ⟨fun ⟨s, hs⟩ ↦ hs ▸ (by rw [hg_spec s]; exact Fin.castSucc_ne_last s), fun hi ↦ ?_⟩
    obtain ⟨s, hs⟩ := exists_castSucc_of_ne_last hi
    exact ⟨s, (hf.2 col s).unique (hg_spec s) hs⟩
  have hnon : #({i : Fin (2 * d) | f (i, col) ≠ Fin.last d} : Finset (Fin (2 * d))) = d := by
    rw [← himg, Finset.card_image_of_injective _ hg_inj, Finset.card_univ, Fintype.card_fin]
  have hsum := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin (2 * d)))) (fun i ↦ f (i, col) = Fin.last d)
  rw [Finset.card_univ, Fintype.card_fin] at hsum
  simpa [ne_eq] using Nat.eq_sub_of_add_eq hsum |>.trans (by rw [hnon]; omega)

private lemma card_even_rows (d : ℕ) : #{i : Fin (2 * d) | i.val % 2 = 0} = d := by
  classical
  let g : Fin d → Fin (2 * d) := fun k ↦ ⟨2 * k.val, by omega⟩
  have hg_inj : Function.Injective g := fun k₁ k₂ h ↦ Fin.ext (by
    have := congrArg Fin.val h; dsimp [g] at this; omega)
  have himg : Finset.univ.image g =
      ({i : Fin (2 * d) | i.val % 2 = 0} : Finset (Fin (2 * d))) := by
    ext i
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    refine ⟨fun ⟨k, hk⟩ ↦ hk ▸ (by dsimp [g]; omega), fun hi ↦ ?_⟩
    exact ⟨⟨i.val / 2, by omega⟩, Fin.ext (by dsimp [g]; omega)⟩
  rw [← himg, Finset.card_image_of_injective _ hg_inj, Finset.card_univ, Fintype.card_fin]

private lemma neg_or_self_trans {α : Type*} [InvolutiveNeg α] {x y z : α}
    (h1 : y = -x) (h2 : y = z ∨ y = -z) : x = z ∨ x = -z := by
  rcases h2 with rfl | rfl
  · exact Or.inr (by rw [h1, neg_neg])
  · exact Or.inl (neg_inj.mp h1.symm)

private lemma sort_last_positions {K V : Type*} [Field K] (hchar2 : ringChar K ≠ 2)
    [AddCommGroup V] [Module K V] {d : ℕ} (b : Module.Basis (Fin (d + 1)) K V) :
    ∀ (n : ℕ) (f : Fin (2 * d) × Fin 2 → Fin (d + 1)),
      IsValidBorder f →
      #{i : Fin (2 * d) | i.val % 2 = 0 ∧ f (i, 0) ≠ Fin.last d} = n →
      ∃ f₁ : Fin (2 * d) × Fin 2 → Fin (d + 1),
        IsValidBorder f₁ ∧
        (∀ i : Fin (2 * d), f₁ (i, ⟨i.val % 2, Nat.mod_lt _ (by decide)⟩) = Fin.last d) ∧
        (LambdaS2.blockBorderLambda (k := K) (V := V) (topLeftDistinguished b)
            (⨂ₜ[K] q, b (f q)) (b (Fin.last d)) =
          LambdaS2.blockBorderLambda (k := K) (V := V) (topLeftDistinguished b)
            (⨂ₜ[K] q, b (f₁ q)) (b (Fin.last d)) ∨
        LambdaS2.blockBorderLambda (k := K) (V := V) (topLeftDistinguished b)
            (⨂ₜ[K] q, b (f q)) (b (Fin.last d)) =
          -LambdaS2.blockBorderLambda (k := K) (V := V) (topLeftDistinguished b)
            (⨂ₜ[K] q, b (f₁ q)) (b (Fin.last d))) := by
  classical
  intro n; induction n using Nat.strong_induction_on with | ind n ih =>
  intro f hf hn
  let badEven (g : Fin (2 * d) × Fin 2 → Fin (d + 1)) : Finset (Fin (2 * d)) :=
    {i | i.val % 2 = 0 ∧ g (i, 0) ≠ Fin.last d}
  let badOdd (g : Fin (2 * d) × Fin 2 → Fin (d + 1)) : Finset (Fin (2 * d)) :=
    {i | i.val % 2 = 1 ∧ g (i, 1) ≠ Fin.last d}
  have hbad_eq (g : Fin (2 * d) × Fin 2 → Fin (d + 1)) (hg : IsValidBorder g) :
      #(badEven g) = #(badOdd g) := by
    let goodEven : Finset (Fin (2 * d)) := {i | i.val % 2 = 0 ∧ g (i, 0) = Fin.last d}
    have h1 : #{i : Fin (2 * d) | i.val % 2 = 0} = #(badEven g) + #goodEven := by
      have hu : ({i : Fin (2 * d) | i.val % 2 = 0} : Finset _) = badEven g ∪ goodEven := by
        ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          badEven, goodEven]; tauto
      rw [hu, Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun i hA hB ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, badEven, goodEven] at hA hB
        exact hA.2 hB.2)]
    have h2 : #{i : Fin (2 * d) | g (i, 0) = Fin.last d} = #goodEven + #(badOdd g) := by
      have hu : ({i : Fin (2 * d) | g (i, 0) = Fin.last d} : Finset _) =
          goodEven ∪ badOdd g := by
        ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          goodEven, badOdd]
        rcases (by omega : i.val % 2 = 0 ∨ i.val % 2 = 1) with hm | hm
        · simp [hm, hg.1 i]
        · simp [hm, hg.1 i, show (1 : ℕ) ≠ 0 by decide]
      rw [hu, Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun i hA hB ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, goodEven, badOdd] at hA hB
        omega)]
    rw [card_even_rows d] at h1; rw [isValidBorder_card_last hg 0] at h2; omega
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · refine ⟨f, hf, fun i ↦ ?_, Or.inl rfl⟩
    have hbe0 : badEven f = ∅ := Finset.card_eq_zero.mp hn
    have hbo0 : badOdd f = ∅ := Finset.card_eq_zero.mp ((hbad_eq f hf).symm.trans hn)
    rcases (by omega : i.val % 2 = 0 ∨ i.val % 2 = 1) with hm | hm
    · have hnot : i ∉ badEven f := by rw [hbe0]; simp
      simp only [badEven, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_not] at hnot
      rw [show (⟨i.val % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) = 0 from Fin.ext hm]; exact hnot hm
    · have hnot : i ∉ badOdd f := by rw [hbo0]; simp
      simp only [badOdd, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_not] at hnot
      rw [show (⟨i.val % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) = 1 from Fin.ext hm]; exact hnot hm
  · obtain ⟨i, hi_mem⟩ := Finset.card_pos.mp (hn.symm ▸ hn_pos : 0 < #(badEven f))
    obtain ⟨j, hj_mem⟩ := Finset.card_pos.mp
      ((hbad_eq f hf).symm ▸ (hn.symm ▸ hn_pos) : 0 < #(badOdd f))
    dsimp only [badOdd] at hj_mem
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi_mem hj_mem
    have hi1 : f (i, 1) = Fin.last d := not_not.mp fun h ↦ hi_mem.2 ((hf.1 i).mpr h)
    have hj0 : f (j, 0) = Fin.last d := (hf.1 j).mpr hj_mem.2
    obtain ⟨t, ht⟩ := exists_castSucc_of_ne_last hi_mem.2
    obtain ⟨s, hs⟩ := exists_castSucc_of_ne_last hj_mem.2
    have hij : i ≠ j := fun h ↦ by subst h; omega
    by_cases hst : s = t
    · subst hst
      let f' := swapRows f j i
      have hγ' : LambdaS2.blockBorderLambda (k := K) (V := V) (topLeftDistinguished b)
          (⨂ₜ[K] q, b (f' q)) (b (Fin.last d)) =
          -LambdaS2.blockBorderLambda (k := K) (V := V) (topLeftDistinguished b)
            (⨂ₜ[K] q, b (f q)) (b (Fin.last d)) :=
        blockBorderLambda_topLeftDistinguished_swapCrossRow hchar2 b f hij.symm s hj0 hs ht hi1
      have hbe' : badEven f' = (badEven f).erase i := by
        ext r
        simp only [badEven, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
        dsimp only [f', swapRows]
        by_cases hri : r = i
        · subst hri; simp [Equiv.swap_apply_right, hj0]
        · by_cases hrj : r = j
          · subst hrj; simp [Equiv.swap_apply_left, hj_mem.1]
          · simp [Equiv.swap_apply_of_ne_of_ne hrj hri, hri]
      have hcard' : #(badEven f') < n := by
        rw [hbe', Finset.card_erase_of_mem (by simpa [badEven] using hi_mem), hn]; omega
      obtain ⟨f₁, hf₁, hlast₁, hγ₁⟩ :=
        ih #(badEven f') hcard' f' (isValidBorder_swapRows hf j i) rfl
      exact ⟨f₁, hf₁, hlast₁, neg_or_self_trans hγ' hγ₁⟩
    · obtain ⟨r, hr1⟩ := (hf.2 1 t).exists
      have hri : r ≠ i := fun h ↦ by subst h; rw [hi1] at hr1; exact Fin.castSucc_ne_last t hr1.symm
      have hrj : r ≠ j := fun h ↦ by
        subst h; rw [hs] at hr1; exact hst (Fin.castSucc_inj.mp hr1)
      let f₁ := swapCol f 1 j r
      have hγ₁ : LambdaS2.blockBorderLambda (k := K) (V := V) (topLeftDistinguished b)
          (⨂ₜ[K] q, b (f₁ q)) (b (Fin.last d)) =
          -LambdaS2.blockBorderLambda (k := K) (V := V) (topLeftDistinguished b)
            (⨂ₜ[K] q, b (f q)) (b (Fin.last d)) :=
        blockBorderLambda_topLeftDistinguished_swapCol hchar2 b f 1 hrj.symm hst hs hr1
      have hj0₁ : f₁ (j, 0) = Fin.last d := by simp [f₁, swapCol, hj0]
      have hj1₁ : f₁ (j, 1) = t.castSucc := by simp [f₁, swapCol, hr1]
      have hi0₁ : f₁ (i, 0) = t.castSucc := by simp [f₁, swapCol, ht]
      have hi1₁ : f₁ (i, 1) = Fin.last d := by
        simpa [f₁, swapCol, Equiv.swap_apply_of_ne_of_ne hij hri.symm] using hi1
      let f₂ := swapRows f₁ j i
      have hγ₂ : LambdaS2.blockBorderLambda (k := K) (V := V) (topLeftDistinguished b)
          (⨂ₜ[K] q, b (f₂ q)) (b (Fin.last d)) =
          -LambdaS2.blockBorderLambda (k := K) (V := V) (topLeftDistinguished b)
            (⨂ₜ[K] q, b (f₁ q)) (b (Fin.last d)) :=
        blockBorderLambda_topLeftDistinguished_swapCrossRow hchar2 b f₁ hij.symm t
          hj0₁ hj1₁ hi0₁ hi1₁
      have hbe' : badEven f₂ = (badEven f).erase i := by
        ext w
        simp only [badEven, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
        dsimp only [f₂, swapRows, f₁, swapCol]
        simp only [show (0 : Fin 2) ≠ 1 by decide, ↓reduceIte]
        by_cases hwi : w = i
        · subst hwi; simp [Equiv.swap_apply_right, hj0]
        · by_cases hwj : w = j
          · subst hwj; simp [Equiv.swap_apply_left, hj_mem.1]
          · simp [Equiv.swap_apply_of_ne_of_ne hwj hwi, hwi]
      have hcard' : #(badEven f₂) < n := by
        rw [hbe', Finset.card_erase_of_mem (by simpa [badEven] using hi_mem), hn]; omega
      obtain ⟨f₃, hf₃, hlast₃, hγ₃⟩ := ih #(badEven f₂) hcard' f₂
        (isValidBorder_swapRows (isValidBorder_swapCol hf 1 hs hr1) j i) rfl
      have hsame : LambdaS2.blockBorderLambda (k := K) (V := V) (topLeftDistinguished b)
          (⨂ₜ[K] q, b (f₂ q)) (b (Fin.last d)) =
          LambdaS2.blockBorderLambda (k := K) (V := V) (topLeftDistinguished b)
          (⨂ₜ[K] q, b (f q)) (b (Fin.last d)) := by
        rw [hγ₂, hγ₁, neg_neg]
      exact ⟨f₃, hf₃, hlast₃, hγ₃.imp (hsame.symm.trans ·) (hsame.symm.trans ·)⟩

private lemma sort_col_entries {K V : Type*} [Field K] (hchar2 : ringChar K ≠ 2)
    [AddCommGroup V] [Module K V] {d : ℕ} (b : Module.Basis (Fin (d + 1)) K V)
    (col : Fin 2) (rowFn : Fin d ↪ Fin (2 * d)) :
    ∀ (n : ℕ) (f : Fin (2 * d) × Fin 2 → Fin (d + 1)),
      IsValidBorder f →
      (∀ r : Fin (2 * d), f (r, 1 - col) = Fin.last d ↔ ∃ k : Fin d, rowFn k = r) →
      #{k : Fin d | f (rowFn k, col) ≠ k.castSucc} = n →
      ∃ f₁ : Fin (2 * d) × Fin 2 → Fin (d + 1),
        IsValidBorder f₁ ∧
        (∀ r : Fin (2 * d), f₁ (r, 1 - col) = f (r, 1 - col)) ∧
        (∀ k : Fin d, f₁ (rowFn k, col) = k.castSucc) ∧
        (LambdaS2.blockBorderLambda (k := K) (V := V) (topLeftDistinguished b)
            (⨂ₜ[K] q, b (f q)) (b (Fin.last d)) =
          LambdaS2.blockBorderLambda (k := K) (V := V) (topLeftDistinguished b)
            (⨂ₜ[K] q, b (f₁ q)) (b (Fin.last d)) ∨
        LambdaS2.blockBorderLambda (k := K) (V := V) (topLeftDistinguished b)
            (⨂ₜ[K] q, b (f q)) (b (Fin.last d)) =
          -LambdaS2.blockBorderLambda (k := K) (V := V) (topLeftDistinguished b)
            (⨂ₜ[K] q, b (f₁ q)) (b (Fin.last d))) := by
  classical
  intro n; induction n using Nat.strong_induction_on with | ind n ih =>
  intro f hf hother hn
  let mis (g : Fin (2 * d) × Fin 2 → Fin (d + 1)) : Finset (Fin d) :=
    {k | g (rowFn k, col) ≠ k.castSucc}
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · refine ⟨f, hf, fun _ ↦ rfl, fun k ↦ ?_, Or.inl rfl⟩
    have hm0 : mis f = ∅ := Finset.card_eq_zero.mp hn
    have hnot : k ∉ mis f := by rw [hm0]; simp
    simpa [mis] using hnot
  · obtain ⟨k, hk_mem⟩ := Finset.card_pos.mp (hn.symm ▸ hn_pos : 0 < #(mis f))
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk_mem
    have hrow_ne : f (rowFn k, col) ≠ Fin.last d := by
      have hlast : f (rowFn k, 1 - col) = Fin.last d := (hother (rowFn k)).mpr ⟨k, rfl⟩
      rcases fin2_cases col with rfl | rfl
      · rw [show (1 - 0 : Fin 2) = 1 by decide] at hlast
        exact fun h0 ↦ (hf.1 (rowFn k)).mp h0 hlast
      · rw [show (1 - 1 : Fin 2) = 0 by decide] at hlast
        exact (hf.1 (rowFn k)).mp hlast
    obtain ⟨s, hs⟩ := exists_castSucc_of_ne_last hrow_ne
    have hsk : s ≠ k := fun h ↦ hk_mem (h ▸ hs)
    obtain ⟨r, hr⟩ := (hf.2 col k).exists
    have hr_last : f (r, 1 - col) = Fin.last d := by
      have hne : f (r, col) ≠ Fin.last d := by rw [hr]; exact Fin.castSucc_ne_last k
      rcases fin2_cases col with rfl | rfl
      · rw [show (1 - 0 : Fin 2) = 1 by decide]
        exact not_not.mp fun h ↦ hne ((hf.1 r).mpr h)
      · rw [show (1 - 1 : Fin 2) = 0 by decide]
        exact (hf.1 r).mpr hne
    obtain ⟨k', hk'⟩ := (hother r).mp hr_last
    have hkk' : k ≠ k' := fun h ↦ by
      have heqr : rowFn k = r := h ▸ hk'
      rw [heqr, hr] at hs
      exact hsk (Fin.castSucc_inj.mp hs.symm)
    have hrne : rowFn k ≠ r := fun h ↦ hkk' (rowFn.injective (h.trans hk'.symm))
    let f' := swapCol f col (rowFn k) r
    have hcol_other (m : Fin (2 * d)) : f' (m, 1 - col) = f (m, 1 - col) := by
      rcases fin2_cases col with rfl | rfl <;> simp [f', swapCol]
    have hother' (m : Fin (2 * d)) :
        f' (m, 1 - col) = Fin.last d ↔ ∃ j : Fin d, rowFn j = m := by
      rw [hcol_other m]; exact hother m
    have hγ' := blockBorderLambda_topLeftDistinguished_swapCol hchar2 b f col hrne hsk hs hr
    have hsub : mis f' ⊆ (mis f).erase k := by
      intro m hm
      simp only [mis, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
      have hmk : m ≠ k := by
        intro h; subst h; apply hm
        simp [f', swapCol, hr]
      refine ⟨hmk, ?_⟩
      by_cases hmk' : m = k'
      · subst hmk'; rw [hk', hr]; exact Fin.castSucc_inj.ne.mpr hkk'
      · have hne1 : rowFn m ≠ rowFn k := fun h ↦ hmk (rowFn.injective h)
        have hne2 : rowFn m ≠ r := fun h ↦ hmk' (rowFn.injective (h.trans hk'.symm))
        simpa [f', swapCol, Equiv.swap_apply_of_ne_of_ne hne1 hne2] using hm
    have hcard' : #(mis f') < n := by
      have hle := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (by simpa [mis] using hk_mem), hn] at hle
      omega
    obtain ⟨f₁, hf₁, hother₁, hcol₁, hγ₁⟩ := ih #(mis f') hcard' f'
      (isValidBorder_swapCol hf col hs hr) hother' rfl
    exact ⟨f₁, hf₁, fun m ↦ (hother₁ m).trans (hcol_other m), hcol₁, neg_or_self_trans hγ' hγ₁⟩

/-- Pure-tensor basis-border specialization of Lemma 4.3 (`lemmagam`, `main.tex:1542-1649`): for
any basis-entry border `f : Fin (2 * d) × Fin 2 → Fin (d + 1)`, the spliced quotient element
`blockBorderLambda (topLeftDistinguished b) (⨂ₜ q, b (f q)) (b (Fin.last d))` equals `0`,
`LambdaS2.distinguished b`, or `-LambdaS2.distinguished b`. -/
theorem blockBorderLambda_topLeftDistinguished_tprod_eq {K V : Type*} [Field K]
    (hchar2 : ringChar K ≠ 2) [AddCommGroup V] [Module K V] {d : ℕ}
    (b : Module.Basis (Fin (d + 1)) K V) (f : Fin (2 * d) × Fin 2 → Fin (d + 1)) :
    let γ := LambdaS2.blockBorderLambda (k := K) (V := V) (topLeftDistinguished b)
      (⨂ₜ[K] q, b (f q)) (b (Fin.last d))
    γ = 0 ∨ γ = LambdaS2.distinguished b ∨ γ = -LambdaS2.distinguished b := by
  intro γ
  rcases Nat.eq_zero_or_pos d with rfl | _
  · refine Or.inr (Or.inl ?_)
    have hf : f = distinguishedBorder 0 := funext fun q ↦ Fin.elim0 q.1
    rw [show γ = LambdaS2.blockBorderLambda (k := K) (V := V) (topLeftDistinguished b)
      (⨂ₜ[K] q, b (f q)) (b (Fin.last 0)) from rfl, hf]
    exact blockBorderLambda_topLeftDistinguished_distinguishedBorder b
  · by_cases h0 : γ = 0
    · exact Or.inl h0
    · have hf : IsValidBorder f := isValidBorder_of_ne_zero hchar2 b f h0
      obtain ⟨f₁, hf₁, hlast₁, hγ₁⟩ := sort_last_positions hchar2 b _ f hf rfl
      let evenEmb : Fin d ↪ Fin (2 * d) :=
        ⟨fun k ↦ ⟨2 * k.val, by omega⟩, fun k₁ k₂ h ↦ Fin.ext (by
          have := congrArg Fin.val h; dsimp at this; omega)⟩
      let oddEmb : Fin d ↪ Fin (2 * d) :=
        ⟨fun k ↦ ⟨2 * k.val + 1, by omega⟩, fun k₁ k₂ h ↦ Fin.ext (by
          have := congrArg Fin.val h; dsimp at this; omega)⟩
      have heven_eq (k : Fin d) : evenEmb k = ⟨2 * k.val, by omega⟩ := rfl
      have hodd_eq (k : Fin d) : oddEmb k = ⟨2 * k.val + 1, by omega⟩ := rfl
      have heven_val (k : Fin d) : (evenEmb k).val = 2 * k.val := rfl
      have hodd_val (k : Fin d) : (oddEmb k).val = 2 * k.val + 1 := rfl
      have heven₁ (r : Fin (2 * d)) :
          f₁ (r, 1 - 1) = Fin.last d ↔ ∃ k : Fin d, evenEmb k = r := by
        rw [show (1 - 1 : Fin 2) = 0 by decide]
        refine ⟨fun hr0 ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
        · have hmod : r.val % 2 = 0 := by
            by_contra hne
            have hr1 := hlast₁ r
            rw [show (⟨r.val % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) = 1 from
              Fin.ext (by dsimp; omega)] at hr1
            exact (hf₁.1 r).mp hr0 hr1
          exact ⟨⟨r.val / 2, by omega⟩, Fin.ext (by rw [heven_val]; dsimp; omega)⟩
        · subst hk
          have h0' : (⟨(evenEmb k).val % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) = 0 :=
            Fin.ext (by rw [heven_val]; dsimp; omega)
          simpa [h0'] using hlast₁ (evenEmb k)
      obtain ⟨f₂, hf₂, hcol0₂, hcol1₂, hγ₂⟩ :=
        sort_col_entries hchar2 b 1 evenEmb _ f₁ hf₁ heven₁ rfl
      have hcol0₂' (r : Fin (2 * d)) : f₂ (r, 0) = f₁ (r, 0) := by simpa using hcol0₂ r
      have hodd₂ (r : Fin (2 * d)) :
          f₂ (r, 1 - 0) = Fin.last d ↔ ∃ k : Fin d, oddEmb k = r := by
        rw [show (1 - 0 : Fin 2) = 1 by decide]
        refine ⟨fun hr1 ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
        · have hmod : r.val % 2 = 1 := by
            by_contra hne
            have hr0 := hlast₁ r
            rw [show (⟨r.val % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) = 0 from
              Fin.ext (by dsimp; omega), ← hcol0₂' r] at hr0
            exact (hf₂.1 r).mp hr0 hr1
          exact ⟨⟨r.val / 2, by omega⟩, Fin.ext (by rw [hodd_val]; dsimp; omega)⟩
        · subst hk
          have hr1 := hlast₁ (oddEmb k)
          rw [show (⟨(oddEmb k).val % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) = 1 from
            Fin.ext (by rw [hodd_val]; dsimp; omega)] at hr1
          by_contra hne
          have hr0 : f₂ (oddEmb k, 0) = Fin.last d := (hf₂.1 (oddEmb k)).mpr hne
          rw [hcol0₂' (oddEmb k)] at hr0
          exact (hf₁.1 (oddEmb k)).mp hr0 hr1
      obtain ⟨f₃, hf₃, hcol1₃, hcol0₃, hγ₃⟩ :=
        sort_col_entries hchar2 b 0 oddEmb _ f₂ hf₂ hodd₂ rfl
      have hcol1₃' (r : Fin (2 * d)) : f₃ (r, 1) = f₂ (r, 1) := by simpa using hcol1₃ r
      have hf₃' : f₃ = distinguishedBorder d := by
        ext ⟨i, c⟩
        let k : Fin d := ⟨i.val / 2, by omega⟩
        rcases (by omega : i.val % 2 = 0 ∨ i.val % 2 = 1) with hm | hm <;>
          rcases fin2_cases c with rfl | rfl
        · have hi : i = evenEmb k := Fin.ext (by rw [heven_val]; dsimp [k]; omega)
          have h1 : f₃ (evenEmb k, 1) = k.castSucc := (hcol1₃' (evenEmb k)).trans (hcol1₂ k)
          rw [hi, (hf₃.1 (evenEmb k)).mpr (by rw [h1]; exact Fin.castSucc_ne_last k), heven_eq]
          simp
        · have hi : i = evenEmb k := Fin.ext (by rw [heven_val]; dsimp [k]; omega)
          rw [hi, hcol1₃' (evenEmb k), hcol1₂ k, heven_eq]; simp
        · have hi : i = oddEmb k := Fin.ext (by rw [hodd_val]; dsimp [k]; omega)
          rw [hi, hcol0₃ k, hodd_eq]; simp
        · have hi : i = oddEmb k := Fin.ext (by rw [hodd_val]; dsimp [k]; omega)
          have h1' : f₃ (oddEmb k, 1) = Fin.last d := not_not.mp fun h ↦
            Fin.castSucc_ne_last k ((hcol0₃ k).symm.trans ((hf₃.1 (oddEmb k)).mpr h))
          rw [hi, h1', hodd_eq]; simp
      have hdist :
          LambdaS2.blockBorderLambda (k := K) (V := V) (topLeftDistinguished b)
              (⨂ₜ[K] q, b (f₃ q)) (b (Fin.last d)) =
            LambdaS2.distinguished b := by
        rw [hf₃']; exact blockBorderLambda_topLeftDistinguished_distinguishedBorder b
      have hpm : ∀ {x y : LambdaS2 K V (2 * d + 2)},
          (x = y ∨ x = -y) → (y = LambdaS2.distinguished b ∨ y = -LambdaS2.distinguished b) →
          x = LambdaS2.distinguished b ∨ x = -LambdaS2.distinguished b := by
        rintro x y (rfl | rfl) (rfl | rfl)
        exacts [Or.inl rfl, Or.inr rfl, Or.inr rfl, Or.inl (neg_neg _)]
      exact Or.inr (hpm hγ₁ (hpm hγ₂ (by rwa [hdist] at hγ₃)))

/-- Lemma 4.3 (`lemmagam`, `main.tex:1542-1649`): for every border tensor
`B : BorderTensor K V (2 * d)`, the spliced quotient element
`LambdaS2.blockBorderLambda (topLeftDistinguished b) B (b (Fin.last d))` lies in the `K`-span of
`LambdaS2.distinguished b`. -/
theorem blockBorderLambda_topLeftDistinguished_mem_span {K V : Type*} [Field K]
    (hchar2 : ringChar K ≠ 2) [AddCommGroup V] [Module K V] {d : ℕ}
    (b : Module.Basis (Fin (d + 1)) K V) (B : BorderTensor K V (2 * d)) :
    LambdaS2.blockBorderLambda (k := K) (V := V) (topLeftDistinguished b) B (b (Fin.last d)) ∈
      Submodule.span K {LambdaS2.distinguished b} := by
  let BB := Basis.piTensorProduct (fun _ : Fin (2 * d) × Fin 2 ↦ b)
  rw [← BB.sum_repr B, map_sum]
  simp only [LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun f _ ↦ ?_
  rw [map_smul, LinearMap.smul_apply, Basis.piTensorProduct_apply]
  refine Submodule.smul_mem _ _ ?_
  rcases blockBorderLambda_topLeftDistinguished_tprod_eq hchar2 b f with h0 | h1 | hm1
  · rw [h0]; exact Submodule.zero_mem _
  · rw [h1]; exact Submodule.subset_span rfl
  · rw [hm1]; exact Submodule.neg_mem _ (Submodule.subset_span rfl)

/-- Subspace-inclusion corollary of Lemma 4.3 (`lemmagam`): pushing forward
`LambdaS2.distinguished bSub` along `L : W →ₗ[K] V` sending `bSub i ↦ b i.castSucc` and splicing
with any border `B` and corner `b (Fin.last d)` lands in
`Submodule.span K {LambdaS2.distinguished b}`. -/
theorem blockBorderLambda_mapLinear_distinguished_mem_span {K V W : Type*} [Field K]
    (hchar2 : ringChar K ≠ 2) [AddCommGroup V] [AddCommGroup W] [Module K V] [Module K W] {d : ℕ}
    (bSub : Module.Basis (Fin d) K W) (b : Module.Basis (Fin (d + 1)) K V)
    (L : W →ₗ[K] V) (hL : ∀ i : Fin d, L (bSub i) = b i.castSucc)
    (B : BorderTensor K V (2 * d)) :
    LambdaS2.blockBorderLambda (k := K) (V := V)
        (LambdaS2.mapLinear (n := 2 * d) L (LambdaS2.distinguished bSub)) B (b (Fin.last d)) ∈
      Submodule.span K {LambdaS2.distinguished b} := by
  rw [mapLinear_distinguished_eq_topLeftDistinguished bSub b L hL]
  exact blockBorderLambda_topLeftDistinguished_mem_span hchar2 b B

/-- Positive-dimension (`1 ≤ m`) indexing corollary of Lemma 4.3 (`lemmagam`). -/
theorem blockBorderLambda_topLeftDistinguished_mem_span_of_one_le {K V : Type*} [Field K]
    (hchar2 : ringChar K ≠ 2) [AddCommGroup V] [Module K V] {m : ℕ} (hm : 1 ≤ m)
    (b : Module.Basis (Fin m) K V) (B : BorderTensor K V (2 * (m - 1))) :
    let b' := b.reindex (finCongr (Nat.sub_add_cancel hm).symm)
    LambdaS2.blockBorderLambda (k := K) (V := V) (topLeftDistinguished b') B
        (b' (Fin.last (m - 1))) ∈
      Submodule.span K {LambdaS2.distinguished b'} :=
  blockBorderLambda_topLeftDistinguished_mem_span hchar2
    (b.reindex (finCongr (Nat.sub_add_cancel hm).symm)) B

end Lemma43BorderReduction

end Papers.arxiv_2102_09422

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Ryba,
   "Kronecker Comultiplication of Stable Characters and Restriction From S_{mn} to S_m x S_n",
   arXiv:2112.01456, https://arxiv.org/abs/2112.01456. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SymmetricFunction.BiAlphabet
public import PaperLib.Combinatorics.SymmetricFunction.Plethysm
public import PaperLib.RepresentationTheory.Symmetric.PlethysmHeisenberg
public import Papers.arxiv_2112_01456.RowPrependRimHook

import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.MurnaghanNakayama

/-!
# Hall Adjoints, Differential Operators, Antipode Identities, and Power-Sum Coproduct

This module develops the symmetric-function operators and lemmas from Section 2 of Christopher
Ryba, *Kronecker Comultiplication of Stable Characters and Restriction From $S_{mn}$ to
$S_m \times S_n$* (`arXiv:2112.01456`):

1. **Hall adjoint operators $f^\perp$ and power-sum differential operators**: `symmAdjOp`
   ($f^\perp$), identification $p_k^\perp = k \frac{\partial}{\partial p_k}$
   (`symmAdjOp_of_stablePsum`), multi-part operators `psumPartMulOp` ($p_\alpha \cdot -$),
   `psumPartAdjOp` ($p_\beta^\perp$), `psumPartDerivOp` ($\frac{\partial}{\partial p_\beta}$),
   and basis differential operators `diffOpTerm` ($p_\alpha \frac{\partial}{\partial p_\beta}$).
2. **Stable Murnaghan–Nakayama rules, antipode-adjoint Lemma 2.2, and power-sum coproduct
   Lemma 2.3**: rim-hook multiplication and removal on `stableSchur`,
   $(-1)^{|\lambda|} S(p_\mu s_{\lambda'}) = (-1)^{\ell(\mu)} p_\mu s_\lambda$ and
   $(-1)^{|\lambda|} S(p_\mu^\perp s_{\lambda'}) = (-1)^{\ell(\mu)} p_\mu^\perp s_\lambda$, and
   $\Delta(f) = \sum_\mu p_\mu^\perp f \otimes \frac{p_\mu}{z_\mu}$.

## Main declarations

- `Papers.arxiv_2112_01456.symmAdjOp`, `Papers.arxiv_2112_01456.psumPartMulOp`,
  `Papers.arxiv_2112_01456.psumPartAdjOp`, `Papers.arxiv_2112_01456.psumDerivOp`,
  `Papers.arxiv_2112_01456.psumPartDerivOp`, `Papers.arxiv_2112_01456.diffOpTerm`: Hall
  multiplication adjoints $f^\perp$ and power-sum differential operators.
- `Papers.arxiv_2112_01456.stablePsum_mul_stableSchur`,
  `Papers.arxiv_2112_01456.symmAdjOp_stablePsum_stableSchur`,
  `Papers.arxiv_2112_01456.antipodeAlgEquiv_stablePsumPart_mul_stableSchur_conjugate`,
  `Papers.arxiv_2112_01456.antipodeAlgEquiv_symmAdjOp_stablePsumPart_stableSchur_conjugate`,
  `Papers.arxiv_2112_01456.comul_eq_sum_range_symmAdjOp_stablePsumPart`: Murnaghan–Nakayama
  rules, antipode-adjoint identities, and rational power-sum coproduct expansion.

## Source correspondence

- Section 2 Hall adjoints, differential operators, and rim-hook rules (`kron_comult.tex`,
  lines 129–180): `symmAdjOp`, `symmAdjOp_of_stablePsum`, `psumPartMulOp`, `psumPartAdjOp`,
  `psumPartDerivOp`, `diffOpTerm`, `stablePsum_mul_stableSchur`,
  `symmAdjOp_stablePsum_stableSchur`.
- Lemma 2.2 (`kron_comult.tex`, lines 213–225, 404):
  `hallInner_antipodeAlgEquiv`,
  `antipodeAlgEquiv_stablePsumPart_mul_stableSchur_conjugate`,
  `antipodeAlgEquiv_symmAdjOp_stablePsumPart_stableSchur_conjugate`,
  `antipodeAlgEquiv_psumPartAdjOp_stableSchur_conjugate`.
- Section 2 Hopf pairing & Lemma 2.3 (`kron_comult.tex`, lines 228–241): uses
  `TauCeti.SymmetricFunction.biHallInner`,
  `separatingLeft_biHallInner`, and `biHallInner_comul_tmul` from
  `PaperLib.Combinatorics.SymmetricFunction.Plethysm`;
  `comul_eq_sum_range_symmAdjOp_stablePsumPart`,
  `comul_eq_sum_diagramsOfCardLE_psumPartAdjOp`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_01456

open DirectSum Finset MvPolynomial TauCeti TauCeti.SymmetricFunction TensorProduct
open YoungDiagram (ofPartition card_ofPartition)

private theorem hallInner_ext_left {R : Type*} [CommRing R] {x y : SymmetricFunction R}
    (h : ∀ z, hallInner R x z = hallInner R y z) : x = y := by
  rw [← sub_eq_zero]
  refine (nondegenerate_hallInner (R := R)).1 (x - y) fun z ↦ ?_
  rw [map_sub, LinearMap.sub_apply, h z, sub_self]

private theorem biHallInner_ext_left {R : Type*} [CommRing R] {x y : BiSym R}
    (h : ∀ z, biHallInner R x z = biHallInner R y z) : x = y := by
  rw [← sub_eq_zero]
  refine separatingLeft_biHallInner R (x - y) fun z ↦ ?_
  rw [map_sub, LinearMap.sub_apply, h z, sub_self]

/-! ### 1. Hall multiplication adjoints $f^\perp$ and power-sum differential operators -/

section SymmAdjAndDiffOps

/-- **Adjoint operator $f^\perp$** to multiplication by $f \in \Lambda_R$ with respect to the Hall
inner product, defined by contracting the left tensor factor of $\Delta(g)$ against
$\langle f, \cdot \rangle$. -/
noncomputable def symmAdjOp {R : Type*} [CommRing R] (f : SymmetricFunction R) :
    Module.End R (SymmetricFunction R) :=
  (TensorProduct.lid R (SymmetricFunction R)).toLinearMap ∘ₗ
    (hallInner R f).rTensor (SymmetricFunction R) ∘ₗ Coalgebra.comul

/-- Definitional expansion of `symmAdjOp`. -/
theorem symmAdjOp_def {R : Type*} [CommRing R] (f : SymmetricFunction R) :
    symmAdjOp f = (TensorProduct.lid R (SymmetricFunction R)).toLinearMap ∘ₗ
      (hallInner R f).rTensor (SymmetricFunction R) ∘ₗ Coalgebra.comul := by rfl

section CommRing

variable {R : Type*} [CommRing R]

private theorem hallInner_lid_rTensor (f : SymmetricFunction R) (t : BiSym R)
    (h : SymmetricFunction R) :
    hallInner R ((TensorProduct.lid R (SymmetricFunction R))
        ((hallInner R f).rTensor (SymmetricFunction R) t)) h =
      biHallInner R t (f ⊗ₜ[R] h) := by
  induction t using TensorProduct.inductionOn with
  | tmul a b =>
    simp only [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, map_smul, LinearMap.smul_apply,
      smul_eq_mul, biHallInner_tmul, SymmetricFunction.hallInner_comm f a]
  | add t₁ t₂ ht₁ ht₂ => simp only [map_add, LinearMap.add_apply, ht₁, ht₂]

/-- **Defining Hall adjointness of $f^\perp$**:
$\langle f^\perp g, h \rangle = \langle g, f h \rangle$ for all $f, g, h \in \Lambda_R$. -/
@[simp, grind =] theorem hallInner_symmAdjOp_left (f g h : SymmetricFunction R) :
    hallInner R (symmAdjOp f g) h = hallInner R g (f * h) := by
  rw [symmAdjOp_def, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    hallInner_lid_rTensor, biHallInner_comul_tmul]

/-- Right-hand Hall adjointness $\langle g, f^\perp h \rangle = \langle f g, h \rangle$. -/
theorem hallInner_symmAdjOp_right (f g h : SymmetricFunction R) :
    hallInner R g (symmAdjOp f h) = hallInner R (f * g) h := by
  rw [SymmetricFunction.hallInner_comm, hallInner_symmAdjOp_left, SymmetricFunction.hallInner_comm,
    mul_comm]

/-- Schur-coordinate expansion of the degree-$k$ homogeneous piece of $f^\perp g$. -/
theorem symmAdjOp_apply_degree (f g : SymmetricFunction R) (k : ℕ) :
    (symmAdjOp f g) k =
      ∑ μ : k.Partition,
        hallInner R g (f * DirectSum.of _ k (stableSchur R μ)) • stableSchur R μ := by
  conv_lhs => rw [← (stableSchurBasis R k).sum_repr ((symmAdjOp f g) k)]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [stableSchurBasis_apply, ← stableHallInner_stableSchur_right, ← hallInner_of_right,
    hallInner_symmAdjOp_left]

@[simp, grind =] theorem symmAdjOp_zero : symmAdjOp (0 : SymmetricFunction R) = 0 :=
  LinearMap.ext fun _ ↦ hallInner_ext_left fun _ ↦ by simp

@[simp, grind =] theorem symmAdjOp_one : symmAdjOp (1 : SymmetricFunction R) = 1 :=
  LinearMap.ext fun _ ↦ hallInner_ext_left fun _ ↦ by simp

@[simp, grind =] theorem symmAdjOp_add (f₁ f₂ : SymmetricFunction R) :
    symmAdjOp (f₁ + f₂) = symmAdjOp f₁ + symmAdjOp f₂ :=
  LinearMap.ext fun _ ↦ hallInner_ext_left fun _ ↦ by simp [add_mul]

@[simp, grind =] theorem symmAdjOp_smul (c : R) (f : SymmetricFunction R) :
    symmAdjOp (c • f) = c • symmAdjOp f :=
  LinearMap.ext fun _ ↦ hallInner_ext_left fun _ ↦ by simp

/-- Multiplicativity of $f \mapsto f^\perp$: $(f_1 f_2)^\perp = f_2^\perp \circ f_1^\perp$. -/
theorem symmAdjOp_mul (f₁ f₂ : SymmetricFunction R) :
    symmAdjOp (f₁ * f₂) = symmAdjOp f₂ * symmAdjOp f₁ :=
  LinearMap.ext fun _ ↦ hallInner_ext_left fun _ ↦ by simp [mul_apply_eq_comp, mul_assoc]

/-- Any two adjoint operators $f_1^\perp$ and $f_2^\perp$ commute, so
$(f_1 f_2)^\perp = f_1^\perp \circ f_2^\perp$. -/
theorem symmAdjOp_mul_comm (f₁ f₂ : SymmetricFunction R) :
    symmAdjOp f₁ * symmAdjOp f₂ = symmAdjOp f₂ * symmAdjOp f₁ := by
  rw [← symmAdjOp_mul, mul_comm f₂ f₁, symmAdjOp_mul]

variable (R) in
/-- Bundled $R$-algebra homomorphism $f \mapsto f^\perp$ from $\Lambda_R$ to
$\mathrm{End}_R(\Lambda_R)$. -/
noncomputable def symmAdjAlgHom :
    SymmetricFunction R →ₐ[R] Module.End R (SymmetricFunction R) where
  toFun := symmAdjOp
  map_one' := symmAdjOp_one
  map_mul' f₁ f₂ := (symmAdjOp_mul f₁ f₂).trans (symmAdjOp_mul_comm f₂ f₁)
  map_zero' := symmAdjOp_zero
  map_add' := symmAdjOp_add
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, symmAdjOp_smul, symmAdjOp_one,
      Algebra.algebraMap_eq_smul_one]

@[simp, grind =] theorem symmAdjAlgHom_apply (f : SymmetricFunction R) :
    symmAdjAlgHom R f = symmAdjOp f := by rfl

/-- If $f$ is homogeneous of degree $m$ and $g$ is homogeneous of degree $n$ with $n < m$, then
$f^\perp g = 0$. -/
theorem symmAdjOp_of_eq_zero_of_lt {m n : ℕ} (hlt : n < m) (u : stableSymmetricSubmodule R m)
    (v : stableSymmetricSubmodule R n) :
    symmAdjOp (DirectSum.of _ m u) (DirectSum.of _ n v) = 0 :=
  hallInner_ext_left fun h ↦ by
    rw [hallInner_symmAdjOp_left, map_zero, LinearMap.zero_apply]
    induction h using DirectSum.induction_on with
    | zero => simp
    | add h₁ h₂ hh₁ hh₂ => simp only [mul_add, map_add, hh₁, hh₂, add_zero]
    | of k w => rw [DirectSum.of_mul_of]; exact hallInner_of_ne (by omega) _ _

/-- Homogeneous degree-lowering of `symmAdjOp`: for $m \le n$, `symmAdjOp` of a degree-$m$ element
applied to a degree-$n$ element is homogeneous of degree $n - m$. -/
theorem symmAdjOp_of_eq_of {m n : ℕ} (hle : m ≤ n) (u : stableSymmetricSubmodule R m)
    (v : stableSymmetricSubmodule R n) :
    symmAdjOp (DirectSum.of _ m u) (DirectSum.of _ n v) =
      DirectSum.of _ (n - m) ((symmAdjOp (DirectSum.of _ m u) (DirectSum.of _ n v)) (n - m)) := by
  refine DirectSum.ext fun k ↦ ?_
  obtain rfl | hne := eq_or_ne k (n - m)
  · rw [DirectSum.of_eq_same]
  · rw [DirectSum.of_eq_of_ne _ _ _ hne]
    refine (nondegenerate_stableHallInner (R := R) (n := k)).1 _ fun w ↦ ?_
    rw [← hallInner_of_right, hallInner_symmAdjOp_left, DirectSum.of_mul_of,
      hallInner_of_ne (by omega)]

/-- Coproduct equivariance of `symmAdjOp`: $\Delta(f^\perp g) = (\mathrm{id} \otimes f^\perp)
\Delta(g)$. -/
theorem comul_symmAdjOp (f g : SymmetricFunction R) :
    Coalgebra.comul (R := R) (symmAdjOp f g) =
      (symmAdjOp f).lTensor (SymmetricFunction R) (Coalgebra.comul (R := R) g) := by
  refine biHallInner_ext_left fun z ↦ ?_
  induction z using TensorProduct.inductionOn with
  | add z₁ z₂ hz₁ hz₂ => simp only [map_add, hz₁, hz₂]
  | tmul a b =>
    rw [biHallInner_comul_tmul, hallInner_symmAdjOp_left, ← mul_assoc, mul_comm f a, mul_assoc,
      ← biHallInner_comul_tmul]
    generalize Coalgebra.comul (R := R) g = t
    induction t using TensorProduct.inductionOn with
    | add t₁ t₂ ht₁ ht₂ => simp only [map_add, LinearMap.add_apply, ht₁, ht₂]
    | tmul x y =>
      rw [LinearMap.lTensor_tmul, biHallInner_tmul, biHallInner_tmul, hallInner_symmAdjOp_left]

end CommRing

section QAlgebra

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- **Identification $p_k^\perp = k \frac{\partial}{\partial p_k}$**: over any commutative
$\mathbb{Q}$-algebra $R$, `symmAdjOp` of the $k$-th power sum equals `psumAdjOp R k`. -/
@[simp, grind =] theorem symmAdjOp_of_stablePsum (k : ℕ+) :
    symmAdjOp (DirectSum.of _ (k : ℕ) (stablePsum R k.ne_zero)) = psumAdjOp R k :=
  LinearMap.ext fun g ↦ hallInner_ext_left fun _ ↦ by
    rw [hallInner_symmAdjOp_left, SymmetricFunction.hallInner_comm g, ← psumMulOp_apply,
      hallInner_psumMulOp, SymmetricFunction.hallInner_comm]

end QAlgebra

section PartitionOperators

/-- Multiplication operator $g \mapsto p_\alpha g$ on $\Lambda_R$ indexed by a Young diagram
$\alpha$. -/
noncomputable def psumPartMulOp (R : Type*) [CommRing R] (α : YoungDiagram) :
    Module.End R (SymmetricFunction R) :=
  LinearMap.mulLeft R (DirectSum.of _ α.card (stablePsumPartBases R (shapePartition α)))

/-- Definitional expansion of `psumPartMulOp`. -/
theorem psumPartMulOp_def (R : Type*) [CommRing R] (α : YoungDiagram) :
    psumPartMulOp R α =
      LinearMap.mulLeft R (DirectSum.of _ α.card (stablePsumPartBases R (shapePartition α))) := by
  rfl

@[simp, grind =] theorem psumPartMulOp_apply {R : Type*} [CommRing R] (α : YoungDiagram)
    (g : SymmetricFunction R) :
    psumPartMulOp R α g = DirectSum.of _ α.card (stablePsumPartBases R (shapePartition α)) * g := by
  rfl

/-- Adjoint operator $p_\beta^\perp$ on $\Lambda_R$ indexed by a Young diagram $\beta$. -/
noncomputable def psumPartAdjOp (R : Type*) [CommRing R] (β : YoungDiagram) :
    Module.End R (SymmetricFunction R) :=
  symmAdjOp (DirectSum.of _ β.card (stablePsumPartBases R (shapePartition β)))

/-- Definitional expansion of `psumPartAdjOp`. -/
theorem psumPartAdjOp_def (R : Type*) [CommRing R] (β : YoungDiagram) :
    psumPartAdjOp R β =
      symmAdjOp (DirectSum.of _ β.card (stablePsumPartBases R (shapePartition β))) := by rfl

@[simp, grind =] theorem psumPartAdjOp_apply {R : Type*} [CommRing R] (β : YoungDiagram)
    (g : SymmetricFunction R) :
    psumPartAdjOp R β g =
      symmAdjOp (DirectSum.of _ β.card (stablePsumPartBases R (shapePartition β))) g := by rfl

/-- Compatibility of `DirectSum.of _ (ofPartition μ).card (stablePsumPartBases R (shapePartition
...))`
with `DirectSum.of _ n (stablePsumPartBases R μ)`. -/
theorem of_stablePsumPart_shapePartition_ofPartition {R : Type*} [CommRing R] {n : ℕ}
    (μ : n.Partition) :
    DirectSum.of (fun k ↦ stableSymmetricSubmodule R k) (ofPartition μ).card
        (stablePsumPartBases R (shapePartition (ofPartition μ))) =
      DirectSum.of _ n (stablePsumPartBases R μ) :=
  ext_specialization fun d ↦ by
    rw [specialization_of, specialization_of, coe_stableSymmetricProj_stablePsumPart_bases,
      coe_stableSymmetricProj_stablePsumPart_bases]
    simp only [psumPart, shapePartition_parts, YoungDiagram.rowLens_ofPartition_eq_sort_parts,
      Multiset.sort_eq]

@[simp, grind =] theorem psumPartAdjOp_ofPartition {R : Type*} [CommRing R] {n : ℕ}
    (μ : n.Partition) :
    psumPartAdjOp R (ofPartition μ) = symmAdjOp (DirectSum.of _ n (stablePsumPartBases R μ)) := by
  rw [psumPartAdjOp_def, of_stablePsumPart_shapePartition_ofPartition]

/-- Single-variable power-sum partial derivative
$\frac{\partial}{\partial p_k} = \frac{1}{k} p_k^\perp$ on $\Lambda_{\mathbb{Q}}$. -/
noncomputable def psumDerivOp (k : ℕ+) : Module.End ℚ (SymmetricFunction ℚ) :=
  (k : ℚ)⁻¹ • psumAdjOp ℚ k

/-- Definitional expansion of `psumDerivOp`. -/
theorem psumDerivOp_def (k : ℕ+) : psumDerivOp k = (k : ℚ)⁻¹ • psumAdjOp ℚ k := by rfl

/-- `psumDerivOp k` agrees with `MvPolynomial.pderiv k` conjugated across `psumAlgEquiv ℚ`. -/
theorem psumDerivOp_eq_conj_pderiv (k : ℕ+) :
    psumDerivOp k = (psumAlgEquiv ℚ).toLinearEquiv.conj (MvPolynomial.pderiv k).toLinearMap := by
  have hk : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr k.ne_zero
  ext f; simp [psumDerivOp_def, hk]

/-- Multi-part power-sum differential operator
$\frac{\partial}{\partial p_\beta} = \prod_{j} \frac{\partial}{\partial p_{\beta_j}}$ on
$\Lambda_{\mathbb{Q}}$. -/
noncomputable def psumPartDerivOp (β : YoungDiagram) : Module.End ℚ (SymmetricFunction ℚ) :=
  (β.rowLens.pmap (fun k hk ↦ psumDerivOp ⟨k, hk⟩) (fun k hk ↦ β.pos_of_mem_rowLens k hk)).prod

/-- Definitional expansion of `psumPartDerivOp`. -/
theorem psumPartDerivOp_def (β : YoungDiagram) :
    psumPartDerivOp β =
      (β.rowLens.pmap (fun k hk ↦ psumDerivOp ⟨k, hk⟩)
        (fun k hk ↦ β.pos_of_mem_rowLens k hk)).prod := by rfl

@[simp, grind =] theorem psumPartDerivOp_bot : psumPartDerivOp ⊥ = 1 := by
  simp [psumPartDerivOp_def, YoungDiagram.rowLens]

private theorem list_prod_pmap_psumAdjOp (w : List ℕ) (hw : ∀ k ∈ w, 0 < k) :
    (w.pmap (fun k hk ↦ psumAdjOp ℚ (⟨k, hk⟩ : ℕ+)) hw).prod =
      (w.prod : ℚ) • (w.pmap (fun k hk ↦ psumDerivOp (⟨k, hk⟩ : ℕ+)) hw).prod := by
  induction w with
  | nil => simp
  | cons a t ih =>
    have ha : 0 < a := hw a List.mem_cons_self
    have ha0 : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
    let ak : ℕ+ := ⟨a, ha⟩
    have h1 : psumAdjOp ℚ ak = (a : ℚ) • psumDerivOp ak := by
      rw [psumDerivOp_def, smul_smul, PNat.mk_coe, mul_inv_cancel₀ ha0, one_smul]
    simp only [List.pmap, List.prod_cons, ih (fun k hk ↦ hw k (List.mem_cons_of_mem a hk))]
    change psumAdjOp ℚ ak * _ = _
    rw [h1, smul_mul_assoc, mul_smul_comm, smul_smul, Nat.cast_mul]

/-- Scaling relation $p_\beta^\perp = (\prod_{j \in \beta} j) \frac{\partial}{\partial p_\beta}$ on
$\Lambda_{\mathbb{Q}}$. -/
theorem psumPartAdjOp_eq_prod_smul_psumPartDerivOp (β : YoungDiagram) :
    psumPartAdjOp ℚ β = (β.rowLens.prod : ℚ) • psumPartDerivOp β := by
  have hprod : (DirectSum.of _ β.card (stablePsumPartBases ℚ (shapePartition β)) :
      SymmetricFunction ℚ) =
      (β.rowLens.pmap (fun k hk ↦ DirectSum.of _ k (stablePsum ℚ (Nat.pos_iff_ne_zero.mp hk)))
        (fun k hk ↦ β.pos_of_mem_rowLens k hk)).prod := by
    rw [of_stablePsumPart_bases]; simp only [shapePartition_parts]; rfl
  rw [psumPartAdjOp_def, ← symmAdjAlgHom_apply, hprod, map_list_prod, List.map_pmap]
  have hp : (List.pmap
      (fun k hk ↦ (symmAdjAlgHom ℚ) (DirectSum.of _ k (stablePsum ℚ (Nat.pos_iff_ne_zero.mp hk))))
      β.rowLens (fun k hk ↦ β.pos_of_mem_rowLens k hk)).prod =
      (β.rowLens.pmap (fun k hk ↦ psumAdjOp ℚ (⟨k, hk⟩ : ℕ+))
        (fun k hk ↦ β.pos_of_mem_rowLens k hk)).prod :=
    congrArg List.prod <| List.pmap_congr_left _ fun k _ hk _ ↦ by
      rw [symmAdjAlgHom_apply]
      exact symmAdjOp_of_stablePsum (R := ℚ) (⟨k, hk⟩ : ℕ+)
  rw [hp, list_prod_pmap_psumAdjOp, psumPartDerivOp_def]

/-- Inverse scaling relation
$\frac{\partial}{\partial p_\beta} = (\prod_{j \in \beta} j)^{-1} p_\beta^\perp$ on
$\Lambda_{\mathbb{Q}}$. -/
theorem psumPartDerivOp_eq_inv_prod_smul_psumPartAdjOp (β : YoungDiagram) :
    psumPartDerivOp β = (β.rowLens.prod : ℚ)⁻¹ • psumPartAdjOp ℚ β := by
  have hpos : 0 < β.rowLens.prod := List.prod_pos fun k hk ↦ β.pos_of_mem_rowLens k hk
  have hne : (β.rowLens.prod : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  rw [psumPartAdjOp_eq_prod_smul_psumPartDerivOp, smul_smul, inv_mul_cancel₀ hne, one_smul]

/-- **Basis differential operator** $p_\alpha \frac{\partial}{\partial p_\beta}$ on
$\Lambda_{\mathbb{Q}}$ of homogeneous degree $|\alpha| - |\beta|$. -/
noncomputable def diffOpTerm (α β : YoungDiagram) : Module.End ℚ (SymmetricFunction ℚ) :=
  psumPartMulOp ℚ α * psumPartDerivOp β

/-- Definitional expansion of `diffOpTerm`. -/
theorem diffOpTerm_def (α β : YoungDiagram) :
    diffOpTerm α β = psumPartMulOp ℚ α * psumPartDerivOp β := by rfl

@[simp, grind =] theorem diffOpTerm_bot_bot : diffOpTerm ⊥ ⊥ = 1 := by
  have h1 : (DirectSum.of (fun k ↦ stableSymmetricSubmodule ℚ k) (⊥ : YoungDiagram).card
      (stablePsumPartBases ℚ (shapePartition ⊥)) : SymmetricFunction ℚ) = 1 := by
    rw [← of_stableSymmetricOne]
    refine ext_specialization fun d ↦ ?_
    rw [specialization_of, specialization_of, coe_stableSymmetricProj_stablePsumPart_bases]
    simp [psumPart, shapePartition_parts, YoungDiagram.rowLens]
  refine LinearMap.ext fun f ↦ ?_
  rw [diffOpTerm_def, mul_apply_eq_comp, psumPartDerivOp_bot, psumPartMulOp_apply, h1, one_mul]

/-- `diffOpTerm α β` annihilates any homogeneous symmetric function of degree $n < |\beta|$. -/
theorem diffOpTerm_of_eq_zero_of_lt {α β : YoungDiagram} {n : ℕ} (hlt : n < β.card)
    (v : stableSymmetricSubmodule ℚ n) : diffOpTerm α β (DirectSum.of _ n v) = 0 := by
  rw [diffOpTerm_def, mul_apply_eq_comp, psumPartDerivOp_eq_inv_prod_smul_psumPartAdjOp,
    LinearMap.smul_apply, psumPartAdjOp_apply, symmAdjOp_of_eq_zero_of_lt hlt, smul_zero, map_zero]

/-- On a degree-$n$ homogeneous element with $|\beta| \le n$, `diffOpTerm α β` produces a
homogeneous element of degree $|\alpha| + (n - |\beta|)$. -/
theorem diffOpTerm_of_eq_of {α β : YoungDiagram} {n : ℕ} (hle : β.card ≤ n)
    (v : stableSymmetricSubmodule ℚ n) :
    diffOpTerm α β (DirectSum.of _ n v) =
      DirectSum.of _ (α.card + (n - β.card))
        ((diffOpTerm α β (DirectSum.of _ n v)) (α.card + (n - β.card))) := by
  rw [diffOpTerm_def, mul_apply_eq_comp, psumPartDerivOp_eq_inv_prod_smul_psumPartAdjOp,
    LinearMap.smul_apply, psumPartAdjOp_apply, symmAdjOp_of_eq_of hle, ← DirectSum.of_smul,
    psumPartMulOp_apply, DirectSum.of_mul_of, DirectSum.of_eq_same]

/-- Degree vanishing outside $|\alpha| + (n - |\beta|)$ for `diffOpTerm α β` on degree
$n \ge |\beta|$. -/
theorem diffOpTerm_of_apply_ne_zero {α β : YoungDiagram} {n k : ℕ} (hle : β.card ≤ n)
    (v : stableSymmetricSubmodule ℚ n) (hk : k ≠ α.card + (n - β.card)) :
    (diffOpTerm α β (DirectSum.of _ n v)) k = 0 := by
  conv_lhs => rw [diffOpTerm_of_eq_of hle v]
  exact DirectSum.of_eq_of_ne _ _ _ hk

end PartitionOperators

end SymmAdjAndDiffOps

/-! ### 3. Stable Murnaghan–Nakayama rules, antipode Lemma 2.2, and coproduct Lemma 2.3 -/

section RimHookSchurFormulas

variable {R : Type*} [CommRing R]

/-- **Stable Murnaghan–Nakayama multiplication rule**: for $r > 0$ and $\lambda \vdash n$,
$p_r s_\lambda = \sum_{\mu} (-1)^{\mathrm{ht}(\mu / \lambda)} s_\mu$ over all $\mu \vdash n + r$
such that $\mu / \lambda$ is a rim hook. -/
theorem stablePsum_mul_stableSchur {n r : ℕ} (hr : 0 < r) (lam : n.Partition) :
    (DirectSum.of _ r (stablePsum R hr.ne') : SymmetricFunction R) *
        DirectSum.of _ n (stableSchur R lam) =
      ∑ μ ∈ @Finset.filter (n + r).Partition
          (fun μ ↦ (ofPartition μ).IsRimHook (ofPartition lam)) (Classical.decPred _) Finset.univ,
        (-1 : R) ^ (ofPartition μ).rimHookHeight (ofPartition lam) •
          DirectSum.of _ (n + r) (stableSchur R μ) := by
  classical
  refine ext_specialization fun d ↦ ?_
  rw [map_mul, specialization_of, specialization_of, coe_stableSymmetricProj_stablePsum,
    coe_stableSymmetricProj_stableSchur]
  convert psum_mul_schurPoly (σ := Fin d) (R := R) lam hr using 1
  simp only [map_sum]
  refine Finset.sum_congr (by ext; simp) fun μ _ ↦ ?_
  rw [map_smul, specialization_of, coe_stableSymmetricProj_stableSchur, Algebra.smul_def,
    map_pow, map_neg, map_one]

/-- **Stable Murnaghan–Nakayama adjoint rim-hook removal rule**: for $0 < r \le n$ and
$\mu \vdash n$, $p_r^\perp s_\mu = \sum_{\lambda} (-1)^{\mathrm{ht}(\mu / \lambda)} s_\lambda$
over all $\lambda \vdash n - r$ obtained from $\mu$ by removing a rim hook of size $r$. -/
theorem symmAdjOp_stablePsum_stableSchur {n r : ℕ} (hr : 0 < r) (hrn : r ≤ n)
    (μ : n.Partition) :
    symmAdjOp (DirectSum.of _ r (stablePsum R hr.ne'))
        (DirectSum.of _ n (stableSchur R μ)) =
      ∑ lam ∈ @Finset.filter (n - r).Partition
          (fun lam ↦ (ofPartition μ).IsRimHook (ofPartition lam)) (Classical.decPred _) Finset.univ,
        (-1 : R) ^ (ofPartition μ).rimHookHeight (ofPartition lam) •
          DirectSum.of _ (n - r) (stableSchur R lam) := by
  classical
  refine hallInner_ext_left fun h ↦ ?_
  induction h using DirectSum.induction_on with
  | zero => simp
  | add h₁ h₂ hh₁ hh₂ => simp only [map_add, hh₁, hh₂]
  | of k w =>
    rw [← (stableSchurBasis R k).sum_repr w, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun κ _ ↦ ?_
    rw [stableSchurBasis_apply, DirectSum.of_smul, map_smul, map_smul]; congr 1
    rw [hallInner_symmAdjOp_left, stablePsum_mul_stableSchur hr κ, map_sum, map_sum]
    simp only [LinearMap.sum_apply]
    obtain hnk | rfl := ne_or_eq k (n - r)
    · have hkr : n ≠ k + r := by omega
      rw [Finset.sum_eq_zero fun ν _ ↦ by rw [map_smul, hallInner_of_ne hkr, smul_zero],
        Finset.sum_eq_zero fun lam _ ↦ by
          rw [map_smul, LinearMap.smul_apply, hallInner_of_ne hnk.symm, smul_zero]]
    · have hsub : n - r + r = n := Nat.sub_add_cancel hrn
      have hlhs : (∑ ν ∈ @Finset.filter (n - r + r).Partition
            (fun ν ↦ (ofPartition ν).IsRimHook (ofPartition κ))
            (Classical.decPred _) Finset.univ,
          hallInner R (DirectSum.of _ n (stableSchur R μ))
            ((-1 : R) ^ (ofPartition ν).rimHookHeight (ofPartition κ) •
              DirectSum.of _ (n - r + r) (stableSchur R ν))) =
          if (ofPartition μ).IsRimHook (ofPartition κ) then
            (-1 : R) ^ (ofPartition μ).rimHookHeight (ofPartition κ) else 0 := by
        rw [hsub]
        simp only [map_smul, hallInner_of_same, stableHallInner_stableSchur, smul_eq_mul, mul_ite,
          mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_filter, Finset.mem_univ, true_and]
      have hrhs : (∑ lam ∈ @Finset.filter (n - r).Partition
            (fun lam ↦ (ofPartition μ).IsRimHook (ofPartition lam))
            (Classical.decPred _) Finset.univ,
          hallInner R ((-1 : R) ^ (ofPartition μ).rimHookHeight (ofPartition lam) •
              DirectSum.of _ (n - r) (stableSchur R lam))
            (DirectSum.of _ (n - r) (stableSchur R κ))) =
          if (ofPartition μ).IsRimHook (ofPartition κ) then
            (-1 : R) ^ (ofPartition μ).rimHookHeight (ofPartition κ) else 0 := by
        simp only [map_smul, LinearMap.smul_apply, hallInner_of_same, stableHallInner_stableSchur,
          smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_filter,
          Finset.mem_univ, true_and]
      exact hlhs.trans hrhs.symm

/-- Over a commutative $\mathbb{Q}$-algebra $R$, `psumAdjOp R k` removes rim hooks of size $k$ from
`stableSchur R μ`. -/
theorem psumAdjOp_of_stableSchur [Algebra ℚ R] {n : ℕ} (k : ℕ+) (hkn : (k : ℕ) ≤ n)
    (μ : n.Partition) :
    psumAdjOp R k (DirectSum.of _ n (stableSchur R μ)) =
      ∑ lam ∈ @Finset.filter (n - (k : ℕ)).Partition
          (fun lam ↦ (ofPartition μ).IsRimHook (ofPartition lam)) (Classical.decPred _) Finset.univ,
        (-1 : R) ^ (ofPartition μ).rimHookHeight (ofPartition lam) •
          DirectSum.of _ (n - (k : ℕ)) (stableSchur R lam) := by
  rw [← symmAdjOp_of_stablePsum, symmAdjOp_stablePsum_stableSchur k.pos hkn μ]

end RimHookSchurFormulas

section AntipodeLemmas

variable {R : Type*} [CommRing R]

/-- **Isometry of the Hopf antipode**: $\langle S(x), S(y) \rangle = \langle x, y \rangle$ for all
$x, y \in \Lambda_R$. -/
@[simp, grind =] theorem hallInner_antipodeAlgEquiv (x y : SymmetricFunction R) :
    hallInner R (antipodeAlgEquiv R x) (antipodeAlgEquiv R y) = hallInner R x y := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | add x₁ x₂ hx₁ hx₂ => simp only [map_add, LinearMap.add_apply, hx₁, hx₂]
  | of m u =>
    induction y using DirectSum.induction_on with
    | zero => simp
    | add y₁ y₂ hy₁ hy₂ => simp only [map_add, hy₁, hy₂]
    | of n v =>
      rw [antipodeAlgEquiv_of, antipodeAlgEquiv_of, map_smul, map_smul, LinearMap.smul_apply]
      obtain hmn | rfl := ne_or_eq m n
      · rw [hallInner_of_ne hmn, hallInner_of_ne hmn, smul_zero, smul_zero]
      · rw [hallInner_of_same, hallInner_of_same, stableHallInner_stableOmega, smul_smul,
          ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul]

/-- Self-adjointness of `antipodeAlgEquiv R` with respect to `hallInner R`. -/
theorem hallInner_antipodeAlgEquiv_left (x y : SymmetricFunction R) :
    hallInner R (antipodeAlgEquiv R x) y = hallInner R x (antipodeAlgEquiv R y) := by
  conv_lhs => rw [← antipodeAlgEquiv_antipodeAlgEquiv y]
  exact hallInner_antipodeAlgEquiv x (antipodeAlgEquiv R y)

/-- **Lemma 2.2 (multiplication form)**:
$(-1)^{|\lambda|} S(p_\mu s_{\lambda'}) = (-1)^{\ell(\mu)} p_\mu s_\lambda$ for any
$\mu \vdash m$ and $\lambda \vdash n$. -/
theorem antipodeAlgEquiv_stablePsumPart_mul_stableSchur_conjugate {m n : ℕ} (μ : m.Partition)
    (lam : n.Partition) :
    (-1 : R) ^ n •
        antipodeAlgEquiv R
          (DirectSum.of _ m (stablePsumPartBases R μ) *
            DirectSum.of _ n (stableSchur R lam.conjugate)) =
      (-1 : R) ^ μ.parts.card •
        (DirectSum.of _ m (stablePsumPartBases R μ) * DirectSum.of _ n (stableSchur R lam)) := by
  rw [map_mul, ← antipode_eq_antipodeAlgEquiv, ← antipode_eq_antipodeAlgEquiv,
    antipode_of_stablePsumPart, antipode_of_stableSchur, _root_.Nat.Partition.conjugate_conjugate,
    smul_mul_smul_comm, smul_smul, ← mul_assoc, mul_comm ((-1 : R) ^ n) ((-1 : R) ^ μ.parts.card),
    mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, mul_one]

/-- **Lemma 2.2 (adjoint form)**:
$(-1)^{|\lambda|} S(p_\mu^\perp s_{\lambda'}) = (-1)^{\ell(\mu)} p_\mu^\perp s_\lambda$ for any
$\mu \vdash m$ and $\lambda \vdash n$. -/
theorem antipodeAlgEquiv_symmAdjOp_stablePsumPart_stableSchur_conjugate {m n : ℕ}
    (μ : m.Partition) (lam : n.Partition) :
    (-1 : R) ^ n •
        antipodeAlgEquiv R
          (symmAdjOp (DirectSum.of _ m (stablePsumPartBases R μ))
            (DirectSum.of _ n (stableSchur R lam.conjugate))) =
      (-1 : R) ^ μ.parts.card •
        symmAdjOp (DirectSum.of _ m (stablePsumPartBases R μ))
          (DirectSum.of _ n (stableSchur R lam)) := by
  refine hallInner_ext_left fun f ↦ ?_
  rw [map_smul, LinearMap.smul_apply, hallInner_antipodeAlgEquiv_left, hallInner_symmAdjOp_left,
    ← hallInner_antipodeAlgEquiv (DirectSum.of _ n (stableSchur R lam.conjugate)), map_mul,
    antipodeAlgEquiv_antipodeAlgEquiv, ← antipode_eq_antipodeAlgEquiv,
    ← antipode_eq_antipodeAlgEquiv, antipode_of_stableSchur, antipode_of_stablePsumPart,
    _root_.Nat.Partition.conjugate_conjugate, map_smul, LinearMap.smul_apply, smul_smul,
    ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul, smul_mul_assoc, map_smul,
    ← hallInner_symmAdjOp_left, map_smul, LinearMap.smul_apply]

/-- Young-diagram-indexed form of the antipode-adjoint Schur conjugation identity:
$(-1)^n S(p_\beta^\perp s_{\lambda'}) = (-1)^{\ell(\beta)} p_\beta^\perp s_\lambda$. -/
theorem antipodeAlgEquiv_psumPartAdjOp_stableSchur_conjugate {n : ℕ} (β : YoungDiagram)
    (lam : n.Partition) :
    (-1 : R) ^ n •
        antipodeAlgEquiv R
          (psumPartAdjOp R β (DirectSum.of _ n (stableSchur R lam.conjugate))) =
      (-1 : R) ^ β.colLen 0 •
        psumPartAdjOp R β (DirectSum.of _ n (stableSchur R lam)) := by
  have hlen : (shapePartition β).parts.card = β.colLen 0 := by
    rw [shapePartition_parts, Multiset.coe_card, YoungDiagram.length_rowLens]
  rw [psumPartAdjOp_apply, psumPartAdjOp_apply, ← hlen]
  exact antipodeAlgEquiv_symmAdjOp_stablePsumPart_stableSchur_conjugate (shapePartition β) lam

end AntipodeLemmas

section StandardCoproductFormula

private theorem eq_sum_zPart_inv_smul_stablePsumPart {m : ℕ} (h : stableSymmetricSubmodule ℚ m) :
    h = ∑ μ : m.Partition,
      ((zPart μ : ℚ)⁻¹ * stableHallInner ℚ m (stablePsumPartBases ℚ μ) h) •
        stablePsumPartBases ℚ μ := by
  conv_lhs => rw [← (stablePsumBasis ℚ m).sum_repr h]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [stablePsumBasis_apply]; congr 1
  have hpair : stableHallInner ℚ m (stablePsumPartBases ℚ μ) h =
      (stablePsumBasis ℚ m).repr h μ * (zPart μ : ℚ) := by
    conv_lhs => rw [← (stablePsumBasis ℚ m).sum_repr h]
    simp only [map_sum, map_smul, stablePsumBasis_apply, stableHallInner_stablePsumPart,
      smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hz : (zPart μ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (zPart_pos μ).ne'
  rw [hpair, mul_comm _ (zPart μ : ℚ), inv_mul_cancel_left₀ hz]

/-- **Lemma 2.3 (power-sum coproduct formula)**: for every $f \in \Lambda_{\mathbb{Q}}$ vanishing
in degrees strictly above $D$,
$\Delta(f) = \sum_{m = 0}^{D} \sum_{\mu \vdash m} p_\mu^\perp f \otimes \frac{p_\mu}{z_\mu}$. -/
theorem comul_eq_sum_range_symmAdjOp_stablePsumPart {D : ℕ} (f : SymmetricFunction ℚ)
    (hf : ∀ k, D < k → f k = 0) :
    Coalgebra.comul f =
      ∑ m ∈ Finset.range (D + 1), ∑ μ : m.Partition,
        symmAdjOp (DirectSum.of _ m (stablePsumPartBases ℚ μ)) f ⊗ₜ[ℚ]
          ((zPart μ : ℚ)⁻¹ • DirectSum.of _ m (stablePsumPartBases ℚ μ)) := by
  refine biHallInner_ext_left fun z ↦ ?_
  induction z using TensorProduct.inductionOn with
  | add z₁ z₂ hz₁ hz₂ => simp only [map_add, hz₁, hz₂]
  | tmul g y =>
    induction y using DirectSum.induction_on with
    | zero => simp
    | add y₁ y₂ hy₁ hy₂ => simp only [tmul_add, map_add, hy₁, hy₂]
    | of k h =>
      rw [biHallInner_comul_tmul, map_sum, LinearMap.sum_apply]
      by_cases hk : k ≤ D
      · rw [Finset.sum_eq_single k]
        · rw [map_sum, LinearMap.sum_apply]
          have hexp : DirectSum.of (fun n ↦ stableSymmetricSubmodule ℚ n) k h =
              ∑ μ : k.Partition,
                ((zPart μ : ℚ)⁻¹ * stableHallInner ℚ k (stablePsumPartBases ℚ μ) h) •
                  DirectSum.of _ k (stablePsumPartBases ℚ μ) := by
            conv_lhs => rw [eq_sum_zPart_inv_smul_stablePsumPart h]
            rw [map_sum]; exact Finset.sum_congr rfl fun _ _ ↦ DirectSum.of_smul _ _ _ _
          conv_lhs => rw [hexp, Finset.mul_sum, map_sum]
          refine Finset.sum_congr rfl fun μ _ ↦ ?_
          rw [mul_smul_comm, map_smul, biHallInner_tmul, hallInner_symmAdjOp_left,
            mul_comm (DirectSum.of _ k (stablePsumPartBases ℚ μ)) g, map_smul, LinearMap.smul_apply,
            hallInner_of_same, smul_eq_mul, smul_eq_mul, mul_comm]
        · intro m _ hmk; rw [map_sum, LinearMap.sum_apply]
          exact Finset.sum_eq_zero fun μ _ ↦ by
            rw [biHallInner_tmul, map_smul, LinearMap.smul_apply, hallInner_of_ne hmk,
              smul_zero, mul_zero]
        · exact fun hmem ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) hmem
      · have hgt : D < k := Nat.lt_of_not_le hk
        have hlhs : hallInner ℚ f (g * DirectSum.of _ k h) = 0 := by
          induction g using DirectSum.induction_on with
          | zero => simp
          | add g₁ g₂ hg₁ hg₂ => simp only [add_mul, map_add, hg₁, hg₂, add_zero]
          | of a u =>
            rw [DirectSum.of_mul_of, hallInner_of_right, hf (a + k) (by omega), map_zero,
              LinearMap.zero_apply]
        rw [hlhs, eq_comm]
        refine Finset.sum_eq_zero fun m hm ↦ ?_
        have hmk : m ≠ k := by have := Finset.mem_range.mp hm; omega
        rw [map_sum, LinearMap.sum_apply]
        exact Finset.sum_eq_zero fun μ _ ↦ by
          rw [biHallInner_tmul, map_smul, LinearMap.smul_apply, hallInner_of_ne hmk,
            smul_zero, mul_zero]

/-- `diagramsOfCardLE` form of the rational power-sum coproduct formula:
$\Delta(f) = \sum_{|\mu| \le D} p_\mu^\perp f \otimes \frac{p_\mu}{z_\mu}$ whenever $f$ vanishes
above degree $D$. -/
theorem comul_eq_sum_diagramsOfCardLE_psumPartAdjOp {D : ℕ} (f : SymmetricFunction ℚ)
    (hf : ∀ k, D < k → f k = 0) :
    Coalgebra.comul f =
      ∑ μ ∈ diagramsOfCardLE D,
        psumPartAdjOp ℚ μ f ⊗ₜ[ℚ]
          ((zPart (shapePartition μ) : ℚ)⁻¹ •
            DirectSum.of _ μ.card (stablePsumPartBases ℚ (shapePartition μ))) := by
  rw [sum_diagramsOfCardLE, comul_eq_sum_range_symmAdjOp_stablePsumPart f hf]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun μ _ ↦ ?_
  have hz : zPart (shapePartition (ofPartition μ)) = zPart μ := zPart_congr (by
    rw [shapePartition_parts, YoungDiagram.rowLens_ofPartition_eq_sort_parts,
      Multiset.sort_eq])
  rw [psumPartAdjOp_ofPartition, hz, of_stablePsumPart_shapePartition_ofPartition]

end StandardCoproductFormula

end Papers.arxiv_2112_01456

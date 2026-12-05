module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hoang-An Nguyen, "The
   $\mathfrak{gl}_2$-Skein Module of Lens Spaces via the Torus and Solid Torus",
   arXiv:2110.14618, https://arxiv.org/abs/2110.14618. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_14618.Defs
public import PaperLib.LinearAlgebra.TensorProduct.BalancedQuotient
public import TauCeti.LowDimTopology.DehnSurgery.LensSpace
public import TauCeti.LowDimTopology.Heegaard.LensSpace.Splitting

/-!
# Heegaard Tensor-Product Structure and Lens-Space Reduction Lemmas

This module formalizes the Heegaard splitting tensor-product framework and lens-space reduction
lemmas for the $\mathfrak{gl}_2$-skein module of lens spaces from Hoang-An Nguyen,
*The $\mathfrak{gl}_2$-Skein Module of Lens Spaces via the Torus and Solid Torus*
(`arXiv:2110.14618`, Sections 4.3, 4.4, and 5.2), proved under standard Lean axioms:

1. **Bourbaki quotient-tensor lemma and McLendon's Heegaard presentation theorem**:
   the canonical quotient-tensor isomorphism for balanced tensor products over any algebra `A`
   (and specialized over $\mathbb{C}(t) = \mathrm{RatFunc}\,\mathbb{C}$), together with the
   algebraic Heegaard splitting isomorphism $G_t(W) \otimes_{G_t(\Sigma)} G_t(V) \simeq G_t(M)$
   derived from handle-slide ideal presentations.
2. **Topological lens-space gluing bridge**:
   identification of the orientation-reversing gluing matrix `gluingMatrix a p b q` with the
   genus-one Heegaard splitting `TauCeti.LensSpace.heegaardSplitting` and Dehn filling
   `TauCeti.unknotLensSpaceDehnFilling` of the lens space $L(p, q)$.
3. **Pulling formulas, balancing identities, and infinite spanning set**:
   the torus-to-solid-torus pulling relations for $x_{m,n} * y_{r,s}$, the balancing laws across
   $G_t(S^1 \times \mathbb{D}) \otimes_{G_t(\mathbb{T})} G_t(S^1 \times \mathbb{D})$, and the
   infinite spanning set $\{(n_1) * \wedge^{(n_2)} \otimes 1 \mid n_1, n_2 \in \mathbb{Z}\}$.
4. **Lens-space reduction lemmas and adjusted Frohman–Gelca formula**:
   subscript reduction for $(a + kp, b + kq)_T$ and $\wedge^{(a + kp, b + kq)}$, the absolute
   remainder bound $|ra + ps_0| \le \lfloor p/2 \rfloor$, reduction of the $y$-factor in the
   lens-space skein module, and the alternate Frohman–Gelca product formula.

## Main declarations

- `Papers.arxiv_2110_14618.bourbaki_quotient_tensor`,
  `Papers.arxiv_2110_14618.bourbaki_quotient_tensor_ratFunc`
- `Papers.arxiv_2110_14618.mclendon_heegaard_tensor_presentation`,
  `Papers.arxiv_2110_14618.mclendon_heegaard_tensor_gl2TorusSkein`
- `Papers.arxiv_2110_14618.gluingMatrix_bezout`,
  `Papers.arxiv_2110_14618.lensSpace_dehnFilling_of_gluingMatrix`
- `Papers.arxiv_2110_14618.pull_x`, `Papers.arxiv_2110_14618.pull_y`
- `Papers.arxiv_2110_14618.balance_curve`, `Papers.arxiv_2110_14618.balance_wedge`,
  `Papers.arxiv_2110_14618.balance_one_projX`, `Papers.arxiv_2110_14618.balance_one_projY`,
  `Papers.arxiv_2110_14618.balance_one_projX_mul_projY_left`,
  `Papers.arxiv_2110_14618.balance_one_projX_mul_projY_right`
- `Papers.arxiv_2110_14618.span_core_wedge_tmul_one_eq_top`
- `Papers.arxiv_2110_14618.reducing_ab_curve`, `Papers.arxiv_2110_14618.reducing_ab_wedge`
- `Papers.arxiv_2110_14618.razvan_numbers_exists`, `Papers.arxiv_2110_14618.razvan_numbers`
- `Papers.arxiv_2110_14618.reduce_projY_in_lens`,
  `Papers.arxiv_2110_14618.reduce_projY_only_in_lens`
- `Papers.arxiv_2110_14618.frohman_gelca_adj`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2110.14618`):
- Equations ``, `` (`main.tex:1342-1350`):
  `right_action_eq_antiMap_smul`, `right_action_mul`.
- Lemma `` (`main.tex:1355-1364`):
  `bourbaki_quotient_tensor`, `bourbaki_quotient_tensor_ratFunc`.
- Theorem [Mcl04] (`main.tex:1367-1385`):
  `mclendon_heegaard_tensor_presentation`, `mclendon_heegaard_tensor_gl2TorusSkein`.
- Section 4.4 (`main.tex:1389-1472`):
  `lensSpace_dehnFilling_of_gluingMatrix`, `pull_x`, `pull_y`, `balance_curve`, `balance_wedge`,
  `balance_one_projX`, `balance_one_projY`, `balance_one_projX_mul_projY_left`,
  `balance_one_projX_mul_projY_right`, `span_core_wedge_tmul_one_eq_top`.
- Lemmas ``, ``, ``, ``
  (`main.tex:1512-1620`):
  `reducing_ab_curve`, `reducing_ab_wedge`, `razvan_numbers_exists`, `razvan_numbers`,
  `reduce_projY_in_lens`, `reduce_projY_only_in_lens`, `frohman_gelca_adj`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2110_14618

open KnotTheory

/-! ### 1. Bourbaki Quotient-Tensor Lemma and McLendon's Heegaard Theorem -/

section RightAction

variable (R : Type*) [CommRing R] (t : Rˣ)
variable (γ : Matrix (Fin 2) (Fin 2) ℤ) (hdet : γ.det = -1)

/-- Right action of the torus skein algebra on the twisted solid-torus module expressed through
the induced anti-homomorphism and the canonical left action. -/
theorem right_action_eq_antiMap_smul (A : GL2TorusSkein R t) (w : GL2SolidTorusRight R t γ hdet) :
    (MulOpposite.op A • w).toSkein = GL2TorusSkein.antiMap R t γ hdet A • w.toSkein :=
  GL2SolidTorusRight.toSkein_op_smul R t γ hdet A w

/-- Multiplicative anti-homomorphism law for the right action of the torus skein algebra on the
twisted solid-torus module: $(A * B) \cdot' w = (f(B) * f(A)) \cdot w$. -/
theorem right_action_mul (A B : GL2TorusSkein R t) (w : GL2SolidTorusRight R t γ hdet) :
    (MulOpposite.op (A * B) • w).toSkein =
      (GL2TorusSkein.antiMap R t γ hdet B * GL2TorusSkein.antiMap R t γ hdet A) • w.toSkein := by
  rw [GL2SolidTorusRight.toSkein_op_smul, GL2TorusSkein.antiMap_mul]

end RightAction

section Bourbaki

variable (k A : Type*) [CommRing k] [Ring A] [Algebra k A]
variable {E F : Type*}
  [AddCommGroup E] [Module k E] [Module Aᵐᵒᵖ E] [IsScalarTower k Aᵐᵒᵖ E]
  [AddCommGroup F] [Module k F] [Module A F] [IsScalarTower k A F]

/-- Bourbaki's quotient-tensor isomorphism for balanced tensor products over any `k`-algebra `A`:
`(E ⧸ E') ⊗_A (F ⧸ F') ≃ₗ[k] (E ⊗_A F) ⧸ (range (E' ⊗_A F) ⊔ range (E ⊗_A F'))`. -/
noncomputable def bourbaki_quotient_tensor
    (E' : Submodule Aᵐᵒᵖ E) (F' : Submodule A F) :
    TauCeti.BalancedTensorProduct k A (E ⧸ E') (F ⧸ F') ≃ₗ[k]
      (TauCeti.BalancedTensorProduct k A E F) ⧸
        TauCeti.BalancedTensorProduct.quotientTensorQuotientSubmodule k A E' F' :=
  TauCeti.BalancedTensorProduct.quotientTensorQuotientEquiv k A E' F'

/-- Definitional formula for `bourbaki_quotient_tensor`. -/
theorem bourbaki_quotient_tensor_def (E' : Submodule Aᵐᵒᵖ E) (F' : Submodule A F) :
    bourbaki_quotient_tensor k A E' F' =
      TauCeti.BalancedTensorProduct.quotientTensorQuotientEquiv k A E' F' := by
  rfl

/-- Evaluation of `bourbaki_quotient_tensor` on a pure tensor of cosets:
`(x + E') ⊗ (y + F') ↦ [x ⊗ y]`. -/
@[simp]
theorem bourbaki_quotient_tensor_tmul
    (E' : Submodule Aᵐᵒᵖ E) (F' : Submodule A F) (x : E) (y : F) :
    bourbaki_quotient_tensor k A E' F'
        (TauCeti.BalancedTensorProduct.tmul k A
          (Submodule.Quotient.mk x) (Submodule.Quotient.mk y)) =
      Submodule.Quotient.mk (TauCeti.BalancedTensorProduct.tmul k A x y) := by
  rw [bourbaki_quotient_tensor_def]
  exact TauCeti.BalancedTensorProduct.quotientTensorQuotientEquiv_tmul k A E' F' x y

/-- Evaluation of the inverse of `bourbaki_quotient_tensor` on the class of a pure tensor `x ⊗ y`.
-/
@[simp]
theorem bourbaki_quotient_tensor_symm_mk_tmul
    (E' : Submodule Aᵐᵒᵖ E) (F' : Submodule A F) (x : E) (y : F) :
    (bourbaki_quotient_tensor k A E' F').symm
        (Submodule.Quotient.mk (TauCeti.BalancedTensorProduct.tmul k A x y)) =
      TauCeti.BalancedTensorProduct.tmul k A
        (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) := by
  rw [bourbaki_quotient_tensor_def]
  exact TauCeti.BalancedTensorProduct.quotientTensorQuotientEquiv_symm_mk_tmul k A E' F' x y

end Bourbaki

section BourbakiRatFunc

variable (A : Type*) [Ring A] [Algebra (RatFunc ℂ) A]
variable {E F : Type*}
  [AddCommGroup E] [Module (RatFunc ℂ) E] [Module Aᵐᵒᵖ E] [IsScalarTower (RatFunc ℂ) Aᵐᵒᵖ E]
  [AddCommGroup F] [Module (RatFunc ℂ) F] [Module A F] [IsScalarTower (RatFunc ℂ) A F]

/-- Specialization of Bourbaki's quotient-tensor isomorphism over the rational function field
$\mathbb{C}(t) = \mathrm{RatFunc}\,\mathbb{C}$. -/
noncomputable def bourbaki_quotient_tensor_ratFunc
    (E' : Submodule Aᵐᵒᵖ E) (F' : Submodule A F) :
    TauCeti.BalancedTensorProduct (RatFunc ℂ) A (E ⧸ E') (F ⧸ F') ≃ₗ[RatFunc ℂ]
      (TauCeti.BalancedTensorProduct (RatFunc ℂ) A E F) ⧸
        TauCeti.BalancedTensorProduct.quotientTensorQuotientSubmodule (RatFunc ℂ) A E' F' :=
  bourbaki_quotient_tensor (RatFunc ℂ) A E' F'

/-- Definitional formula for `bourbaki_quotient_tensor_ratFunc`. -/
theorem bourbaki_quotient_tensor_ratFunc_def
    (E' : Submodule Aᵐᵒᵖ E) (F' : Submodule A F) :
    bourbaki_quotient_tensor_ratFunc A E' F' =
      bourbaki_quotient_tensor (RatFunc ℂ) A E' F' := by
  rfl

/-- Evaluation of `bourbaki_quotient_tensor_ratFunc` on a pure tensor of cosets. -/
@[simp]
theorem bourbaki_quotient_tensor_ratFunc_tmul
    (E' : Submodule Aᵐᵒᵖ E) (F' : Submodule A F) (x : E) (y : F) :
    bourbaki_quotient_tensor_ratFunc A E' F'
        (TauCeti.BalancedTensorProduct.tmul (RatFunc ℂ) A
          (Submodule.Quotient.mk x) (Submodule.Quotient.mk y)) =
      Submodule.Quotient.mk (TauCeti.BalancedTensorProduct.tmul (RatFunc ℂ) A x y) :=
  bourbaki_quotient_tensor_tmul (RatFunc ℂ) A E' F' x y

end BourbakiRatFunc

section McLendon

variable (k A : Type*) [CommRing k] [Ring A] [Algebra k A]
variable {W V M : Type*}
  [AddCommGroup W] [Module k W] [Module Aᵐᵒᵖ W]
  [AddCommGroup V] [Module k V] [Module A V]
  [AddCommGroup M] [Module k M]
variable {S_W : Submodule Aᵐᵒᵖ A} {S_V : Submodule A A}
variable (eW : W ≃ₗ[k] A ⧸ S_W) (eV : V ≃ₗ[k] A ⧸ S_V)
  (eM : M ≃ₗ[k] A ⧸ (S_W.restrictScalars k ⊔ S_V.restrictScalars k))
  (heW : ∀ (a : A) (w : W), eW (MulOpposite.op a • w) = MulOpposite.op a • eW w)
  (heV : ∀ (a : A) (v : V), eV (a • v) = a • eV v)

/-- McLendon's Heegaard tensor-product isomorphism derived from handle-slide presentations:
given equivariant quotient presentations $W \simeq A / S_W$, $V \simeq A / S_V$, and
$M \simeq A / (S_W + S_V)$ for a right ideal $S_W$ and left ideal $S_V$ of a $k$-algebra $A$,
there is a canonical $k$-linear isomorphism $W \otimes_A V \simeq_k M$. -/
noncomputable def mclendon_heegaard_tensor_presentation :
    TauCeti.BalancedTensorProduct k A W V ≃ₗ[k] M :=
  (TauCeti.BalancedTensorProduct.quotientTensorEquivOfPresentation k A eW eV heW heV).trans
    eM.symm

/-- Definitional characterization of `mclendon_heegaard_tensor_presentation`. -/
theorem mclendon_heegaard_tensor_presentation_def :
    mclendon_heegaard_tensor_presentation k A eW eV eM heW heV =
      (TauCeti.BalancedTensorProduct.quotientTensorEquivOfPresentation k A eW eV heW heV).trans
        eM.symm := by
  rfl

/-- Evaluation of `mclendon_heegaard_tensor_presentation` on a pure tensor whose factors have
given representatives in the surface algebra `A`. -/
theorem mclendon_heegaard_tensor_presentation_tmul_of_eq
    {w : W} {v : V} {a b : A}
    (hw : eW w = Submodule.Quotient.mk a) (hv : eV v = Submodule.Quotient.mk b) :
    mclendon_heegaard_tensor_presentation k A eW eV eM heW heV
        (TauCeti.BalancedTensorProduct.tmul k A w v) =
      eM.symm (Submodule.Quotient.mk (a * b)) := by
  rw [mclendon_heegaard_tensor_presentation_def, LinearEquiv.trans_apply,
    TauCeti.BalancedTensorProduct.quotientTensorEquivOfPresentation_tmul_of_eq
      k A eW eV heW heV hw hv]

/-- Evaluation of the inverse of `mclendon_heegaard_tensor_presentation` on a class in `M` with
given representative in the surface algebra `A`. -/
theorem mclendon_heegaard_tensor_presentation_symm_of_eq
    {x : M} {a : A} (hx : eM x = Submodule.Quotient.mk a) :
    (mclendon_heegaard_tensor_presentation k A eW eV eM heW heV).symm x =
      TauCeti.BalancedTensorProduct.tmul k A
        (eW.symm (Submodule.Quotient.mk a)) (eV.symm (Submodule.Quotient.mk 1)) := by
  rw [mclendon_heegaard_tensor_presentation_def, LinearEquiv.symm_trans_apply,
    LinearEquiv.symm_symm, hx,
    TauCeti.BalancedTensorProduct.quotientTensorEquivOfPresentation_symm_mk]

end McLendon

section McLendonTorus

variable (R : Type*) [CommRing R] (t : Rˣ)
variable {W V M : Type*}
  [AddCommGroup W] [Module R W] [Module (GL2TorusSkein R t)ᵐᵒᵖ W]
  [AddCommGroup V] [Module R V] [Module (GL2TorusSkein R t) V]
  [AddCommGroup M] [Module R M]
variable {S_W : Submodule (GL2TorusSkein R t)ᵐᵒᵖ (GL2TorusSkein R t)}
  {S_V : Submodule (GL2TorusSkein R t) (GL2TorusSkein R t)}
variable (eW : W ≃ₗ[R] GL2TorusSkein R t ⧸ S_W)
  (eV : V ≃ₗ[R] GL2TorusSkein R t ⧸ S_V)
  (eM : M ≃ₗ[R] GL2TorusSkein R t ⧸ (S_W.restrictScalars R ⊔ S_V.restrictScalars R))
  (heW : ∀ (a : GL2TorusSkein R t) (w : W),
    eW (MulOpposite.op a • w) = MulOpposite.op a • eW w)
  (heV : ∀ (a : GL2TorusSkein R t) (v : V), eV (a • v) = a • eV v)

/-- Specialization of McLendon's Heegaard tensor-product presentation isomorphism to the
$\mathfrak{gl}_2$-skein algebra of the torus $A = G_t(\mathbb{T})$. -/
noncomputable def mclendon_heegaard_tensor_gl2TorusSkein :
    TauCeti.BalancedTensorProduct R (GL2TorusSkein R t) W V ≃ₗ[R] M :=
  mclendon_heegaard_tensor_presentation R (GL2TorusSkein R t) eW eV eM heW heV

/-- Definitional characterization of `mclendon_heegaard_tensor_gl2TorusSkein`. -/
theorem mclendon_heegaard_tensor_gl2TorusSkein_def :
    mclendon_heegaard_tensor_gl2TorusSkein R t eW eV eM heW heV =
      mclendon_heegaard_tensor_presentation R (GL2TorusSkein R t) eW eV eM heW heV := by
  rfl

end McLendonTorus

/-! ### 2. Topological Lens-Space Gluing Bridge -/

section TopologicalBridge

/-- The determinant condition $\det \begin{pmatrix} a & p \\ b & q \end{pmatrix} = -1$ yields the
Bézout identity $b p + (-a) q = 1$ matching `TauCeti.unknotLensSpaceDehnFilling`. -/
theorem gluingMatrix_bezout (p : ℕ) (a b q : ℤ)
    (hdet : (gluingMatrix a (p : ℤ) b q).det = -1) :
    b * (p : ℤ) + (-a) * q = 1 := by
  rw [gluingMatrix_det] at hdet
  linarith

/-- Topological bridge between `gluingMatrix a p b q` and the genus-one Heegaard splitting of
`TauCeti.LensSpace p ℓ` realized by `TauCeti.unknotLensSpaceDehnFilling`: the boundary torus
gluing map sends `(x₁, x₂)` (in meridian-longitude coordinates) to
`(x₁ ^ p * x₂ ^ a, x₁ ^ q * x₂ ^ b)`, and the two solid-torus images coincide with the left and
right handlebodies of `TauCeti.LensSpace.heegaardSplitting p ℓ`. -/
theorem lensSpace_dehnFilling_of_gluingMatrix
    (p : ℕ) [NeZero p] (a b q : ℤ)
    (hdet : (gluingMatrix a (p : ℤ) b q).det = -1)
    (ℓ : Fin 2 → (ZMod p)ˣ) (hℓ : (ℓ 1 : ZMod p) = -(q : ZMod p) * ℓ 0) :
    ∃ hst : b * (p : ℤ) + (-a) * q = 1,
      (∀ x₁ x₂ : Circle,
        (TauCeti.unknotLensSpaceDehnFilling p ℓ hst hℓ).gluing (x₁, x₂) =
          (x₁ ^ (p : ℤ) * x₂ ^ a, x₁ ^ q * x₂ ^ b)) ∧
      Set.range (TauCeti.unknotLensSpaceDehnFilling p ℓ hst hℓ).solidTorusEmbedding =
        (TauCeti.LensSpace.heegaardSplitting p ℓ).left ∧
      Set.range (TauCeti.unknotLensSpaceDehnFilling p ℓ hst hℓ).exteriorEmbedding =
        (TauCeti.LensSpace.heegaardSplitting p ℓ).right ∧
      (TauCeti.LensSpace.heegaardSplitting p ℓ).genus = 1 := by
  refine ⟨gluingMatrix_bezout p a b q hdet, ?_, ?_, ?_, ?_⟩
  · intro x₁ x₂
    rw [TauCeti.unknotLensSpaceDehnFilling_gluing_apply, neg_neg]
  · exact TauCeti.range_unknotLensSpaceDehnFilling_solidTorusEmbedding _ hℓ
  · exact TauCeti.range_unknotLensSpaceDehnFilling_exteriorEmbedding _ hℓ
  · exact TauCeti.LensSpace.heegaardSplitting_genus p ℓ

end TopologicalBridge

/-! ### 3. Pulling Formulas, Balancing Identities, and Infinite Spanning Set -/

section PullingAndBalancing

variable (R : Type*) [CommRing R] (t : Rˣ)

private theorem units_smul_torus_smul (u : Rˣ) (A : GL2TorusSkein R t)
    (v : GL2SolidTorusSkein R) :
    A • (u • v) = u • (A • v) := by
  rw [Units.smul_def, Units.smul_def, smul_comm]

private theorem units_smul_smul_torus (u : Rˣ) (A : GL2TorusSkein R t)
    (v : GL2SolidTorusSkein R) :
    (u • A) • v = u • (A • v) := by
  rw [Units.smul_def, Units.smul_def, smul_assoc]

/-- Pulling formula for $x_{m,n} * y_{r,s}$ in terms of the left action of $(m,n)_T$:
$x_{m,n} * y_{r,s} = t^{2rn} \, (m,n)_T \cdot y_{r,s}$. -/
theorem pull_x (m n r s : ℤ) :
    projX R t m n * projY R t r s =
      (t ^ (2 * r * n) : Rˣ) • (GL2TorusSkein.curve R t m n • projY R t r s) := by
  have hy : projY R t r s = (t ^ (-2 * r * s) : Rˣ) • GL2SolidTorusSkein.wedge R r := by
    rw [projY_def, GL2SolidTorusSkein.proj_wedge]
  have hw : GL2SolidTorusSkein.wedge R r =
      GL2TorusSkein.wedge R t r 0 • (1 : GL2SolidTorusSkein R) := by
    rw [GL2SolidTorusSkein.wedge_zero_smul, mul_one]
  have hact : GL2TorusSkein.curve R t m n • projY R t r s =
      (t ^ (-2 * r * n) : Rˣ) • (projX R t m n * projY R t r s) := by
    calc
      GL2TorusSkein.curve R t m n • projY R t r s
          = GL2TorusSkein.curve R t m n •
              ((t ^ (-2 * r * s) : Rˣ) •
                (GL2TorusSkein.wedge R t r 0 • (1 : GL2SolidTorusSkein R))) := by
            rw [hy, hw]
      _ = (t ^ (-2 * r * s) : Rˣ) •
            ((GL2TorusSkein.curve R t m n * GL2TorusSkein.wedge R t r 0) •
              (1 : GL2SolidTorusSkein R)) := by
            rw [units_smul_torus_smul, mul_smul]
      _ = (t ^ (-2 * r * s) : Rˣ) •
            (((t ^ (2 * (m * 0 - n * r)) : Rˣ) •
              (GL2TorusSkein.wedge R t r 0 * GL2TorusSkein.curve R t m n)) •
              (1 : GL2SolidTorusSkein R)) := by
            rw [GL2TorusSkein.curve_mul_wedge]
      _ = (t ^ (-2 * r * s) : Rˣ) •
            ((t ^ (-2 * r * n) : Rˣ) •
              (GL2TorusSkein.wedge R t r 0 •
                (GL2TorusSkein.curve R t m n • (1 : GL2SolidTorusSkein R)))) := by
            rw [units_smul_smul_torus, mul_smul]
            have hexp : 2 * (m * 0 - n * r) = -2 * r * n := by ring
            rw [hexp]
      _ = (t ^ (-2 * r * s) : Rˣ) •
            ((t ^ (-2 * r * n) : Rˣ) •
              (GL2SolidTorusSkein.wedge R r * projX R t m n)) := by
            rw [GL2SolidTorusSkein.wedge_zero_smul, ← GL2SolidTorusSkein.proj_apply, ← projX_def]
      _ = (t ^ (-2 * r * n) : Rˣ) •
            (projX R t m n * ((t ^ (-2 * r * s) : Rˣ) • GL2SolidTorusSkein.wedge R r)) := by
            rw [smul_comm (t ^ (-2 * r * s) : Rˣ), mul_comm (GL2SolidTorusSkein.wedge R r)]
            congr 1
            rw [Units.smul_def, Units.smul_def, mul_smul_comm]
      _ = (t ^ (-2 * r * n) : Rˣ) • (projX R t m n * projY R t r s) := by
            rw [← hy]
  rw [hact, smul_smul, ← zpow_add]
  have hzero : 2 * r * n + -2 * r * n = 0 := by ring
  rw [hzero, zpow_zero, one_smul]

/-- Pulling formula for $x_{m,n} * y_{r,s}$ in terms of the left action of $\wedge^{(r,s)}$:
$x_{m,n} * y_{r,s} = t^{2ms} \, \wedge^{(r,s)} \cdot x_{m,n}$. -/
theorem pull_y (m n r s : ℤ) :
    projX R t m n * projY R t r s =
      (t ^ (2 * m * s) : Rˣ) • (GL2TorusSkein.wedge R t r s • projX R t m n) := by
  have hstep : GL2TorusSkein.wedge R t r s • projX R t m n =
      (t ^ (2 * (n * r - m * s)) : Rˣ) • (GL2TorusSkein.curve R t m n • projY R t r s) := by
    calc
      GL2TorusSkein.wedge R t r s • projX R t m n
          = GL2SolidTorusSkein.proj R t
              (GL2TorusSkein.wedge R t r s * GL2TorusSkein.curve R t m n) := by
            rw [projX_def, ← GL2SolidTorusSkein.proj_mul]
      _ = GL2SolidTorusSkein.proj R t
            ((t ^ (2 * (n * r - m * s)) : Rˣ) •
              (GL2TorusSkein.curve R t m n * GL2TorusSkein.wedge R t r s)) := by
            rw [GL2TorusSkein.wedge_mul_curve]
      _ = (t ^ (2 * (n * r - m * s)) : Rˣ) •
            GL2SolidTorusSkein.proj R t
              (GL2TorusSkein.curve R t m n * GL2TorusSkein.wedge R t r s) := by
            rw [Units.smul_def, Units.smul_def, map_smul]
      _ = (t ^ (2 * (n * r - m * s)) : Rˣ) •
            (GL2TorusSkein.curve R t m n • projY R t r s) := by
            rw [GL2SolidTorusSkein.proj_mul, ← projY_def]
  rw [hstep, smul_smul, ← zpow_add, pull_x]
  have hexp : 2 * m * s + 2 * (n * r - m * s) = 2 * r * n := by ring
  rw [hexp]

variable (γ : Matrix (Fin 2) (Fin 2) ℤ) (hdet : γ.det = -1)

/-- Balancing identity for the action of $(m,n)_T$ across the lens-space tensor product. -/
theorem balance_curve (m n : ℤ) (u v : GL2SolidTorusSkein R) :
    lensTmul R t γ hdet u (GL2TorusSkein.curve R t m n • v) =
      lensTmul R t γ hdet
        (GL2TorusSkein.curve R t (γ 0 0 * m + γ 0 1 * n) (γ 1 0 * m + γ 1 1 * n) • u) v := by
  rw [← lensTmul_balance, GL2TorusSkein.antiMap_curve]

/-- Balancing identity for the action of $\wedge^{(r,s)}$ across the lens-space tensor product. -/
theorem balance_wedge (r s : ℤ) (u v : GL2SolidTorusSkein R) :
    lensTmul R t γ hdet u (GL2TorusSkein.wedge R t r s • v) =
      lensTmul R t γ hdet
        (GL2TorusSkein.wedge R t (γ 0 0 * r + γ 0 1 * s) (γ 1 0 * r + γ 1 1 * s) • u) v := by
  rw [← lensTmul_balance, GL2TorusSkein.antiMap_wedge]

/-- Balancing identity moving $x_{m,n}$ from the right factor to the left factor:
$1 \otimes x_{m,n} = x_{am + pn, bm + qn} \otimes 1$. -/
theorem balance_one_projX (m n : ℤ) :
    lensTmul R t γ hdet 1 (projX R t m n) =
      lensTmul R t γ hdet
        (projX R t (γ 0 0 * m + γ 0 1 * n) (γ 1 0 * m + γ 1 1 * n)) 1 := by
  rw [projX_def, projX_def, GL2SolidTorusSkein.proj_apply, GL2SolidTorusSkein.proj_apply,
    balance_curve]

/-- Balancing identity moving $y_{m,n}$ from the right factor to the left factor:
$1 \otimes y_{m,n} = y_{am + pn, bm + qn} \otimes 1$. -/
theorem balance_one_projY (m n : ℤ) :
    lensTmul R t γ hdet 1 (projY R t m n) =
      lensTmul R t γ hdet
        (projY R t (γ 0 0 * m + γ 0 1 * n) (γ 1 0 * m + γ 1 1 * n)) 1 := by
  rw [projY_def, projY_def, GL2SolidTorusSkein.proj_apply, GL2SolidTorusSkein.proj_apply,
    balance_wedge]

/-- Balancing identity pulling $x_{m,n}$ out of $1 \otimes x_{m,n} * y_{r,s}$ to the left factor:
$1 \otimes x_{m,n} * y_{r,s} = t^{2rn} \, x_{am + pn, bm + qn} \otimes y_{r,s}$. -/
theorem balance_one_projX_mul_projY_left (m n r s : ℤ) :
    lensTmul R t γ hdet 1 (projX R t m n * projY R t r s) =
      (t ^ (2 * r * n) : Rˣ) •
        lensTmul R t γ hdet
          (projX R t (γ 0 0 * m + γ 0 1 * n) (γ 1 0 * m + γ 1 1 * n)) (projY R t r s) := by
  rw [pull_x, Units.smul_def, Units.smul_def, lensTmul_smul_right, balance_curve,
    ← GL2SolidTorusSkein.proj_apply, ← projX_def]

/-- Balancing identity pulling $y_{r,s}$ out of $1 \otimes x_{m,n} * y_{r,s}$ to the left factor:
$1 \otimes x_{m,n} * y_{r,s} = t^{2ms} \, y_{ar + ps, br + qs} \otimes x_{m,n}$. -/
theorem balance_one_projX_mul_projY_right (m n r s : ℤ) :
    lensTmul R t γ hdet 1 (projX R t m n * projY R t r s) =
      (t ^ (2 * m * s) : Rˣ) •
        lensTmul R t γ hdet
          (projY R t (γ 0 0 * r + γ 0 1 * s) (γ 1 0 * r + γ 1 1 * s)) (projX R t m n) := by
  rw [pull_y, Units.smul_def, Units.smul_def, lensTmul_smul_right, balance_wedge,
    ← GL2SolidTorusSkein.proj_apply, ← projY_def]

private theorem monomial_eq_torus_smul_one (d : ℕ) (l : ℤ) :
    GL2SolidTorusSkein.monomial R d l =
      (GL2TorusSkein.curve R t 1 0 ^ d * GL2TorusSkein.wedge R t l 0) •
        (1 : GL2SolidTorusSkein R) := by
  induction d with
  | zero =>
    rw [pow_zero, one_mul, GL2SolidTorusSkein.wedge_zero_smul, mul_one,
      GL2SolidTorusSkein.wedge_def]
  | succ d ih =>
    rw [pow_succ', mul_assoc, mul_smul, ← ih, GL2SolidTorusSkein.curve_zero_smul,
      GL2SolidTorusSkein.chebCore_one, GL2SolidTorusSkein.core_one,
      GL2SolidTorusSkein.monomial_mul_monomial, add_comm 1 d, zero_add]

private theorem lensTmul_one_mem_span_core_wedge (u : GL2SolidTorusSkein R) :
    lensTmul R t γ hdet u 1 ∈
      Submodule.span R
        {z | ∃ n₁ n₂ : ℤ,
          z = lensTmul R t γ hdet
            (GL2SolidTorusSkein.core R n₁ * GL2SolidTorusSkein.wedge R n₂) 1} := by
  let S := Submodule.span R
    {z | ∃ n₁ n₂ : ℤ,
      z = lensTmul R t γ hdet
        (GL2SolidTorusSkein.core R n₁ * GL2SolidTorusSkein.wedge R n₂) 1}
  let φ : GL2SolidTorusSkein R →ₗ[R] GL2LensSkein R t γ hdet :=
    { toFun := fun x ↦ lensTmul R t γ hdet x 1
      map_add' := fun x₁ x₂ ↦ lensTmul_add_left R t γ hdet x₁ x₂ 1
      map_smul' := fun c x ↦ lensTmul_smul_left R t γ hdet c x 1 }
  have hle : (⊤ : Submodule R (GL2SolidTorusSkein R)) ≤ S.comap φ := by
    rw [← (GL2SolidTorusSkein.basis R).span_eq, Submodule.span_le]
    rintro _ ⟨⟨d, l⟩, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, GL2SolidTorusSkein.basis_apply,
      GL2SolidTorusSkein.monomial_eq_core_mul_wedge]
    exact Submodule.subset_span ⟨(d : ℤ), l, rfl⟩
  exact hle Submodule.mem_top

private theorem lensTmul_mem_span_core_wedge (u v : GL2SolidTorusSkein R) :
    lensTmul R t γ hdet u v ∈
      Submodule.span R
        {z | ∃ n₁ n₂ : ℤ,
          z = lensTmul R t γ hdet
            (GL2SolidTorusSkein.core R n₁ * GL2SolidTorusSkein.wedge R n₂) 1} := by
  let S := Submodule.span R
    {z | ∃ n₁ n₂ : ℤ,
      z = lensTmul R t γ hdet
        (GL2SolidTorusSkein.core R n₁ * GL2SolidTorusSkein.wedge R n₂) 1}
  let ψ : GL2SolidTorusSkein R →ₗ[R] GL2LensSkein R t γ hdet :=
    { toFun := fun y ↦ lensTmul R t γ hdet u y
      map_add' := fun y₁ y₂ ↦ lensTmul_add_right R t γ hdet u y₁ y₂
      map_smul' := fun c y ↦ lensTmul_smul_right R t γ hdet c u y }
  have hle : (⊤ : Submodule R (GL2SolidTorusSkein R)) ≤ S.comap ψ := by
    rw [← (GL2SolidTorusSkein.basis R).span_eq, Submodule.span_le]
    rintro _ ⟨⟨d, l⟩, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap]
    change lensTmul R t γ hdet u (GL2SolidTorusSkein.basis R (d, l)) ∈ S
    rw [GL2SolidTorusSkein.basis_apply, monomial_eq_torus_smul_one R t d l, ← lensTmul_balance]
    exact lensTmul_one_mem_span_core_wedge R t γ hdet _
  exact hle Submodule.mem_top

/-- Infinite spanning set for the lens-space skein module: the elements
$(n_1) * \wedge^{(n_2)} \otimes 1$ ($n_1, n_2 \in \mathbb{Z}$) span `GL2LensSkein R t γ hdet`
over `R`. -/
theorem span_core_wedge_tmul_one_eq_top :
    Submodule.span R
        {z | ∃ n₁ n₂ : ℤ,
          z = lensTmul R t γ hdet
            (GL2SolidTorusSkein.core R n₁ * GL2SolidTorusSkein.wedge R n₂) 1} = ⊤ := by
  refine Submodule.eq_top_iff'.mpr fun z ↦ ?_
  induction z using TauCeti.BalancedTensorProduct.induction_on with
  | ht u v =>
    have hu : u = GL2SolidTorusRight.ofSkein R t γ hdet u.toSkein := by
      rw [GL2SolidTorusRight.ofSkein_def]
    rw [hu, ← lensTmul_def]
    exact lensTmul_mem_span_core_wedge R t γ hdet u.toSkein v
  | ha x y hx hy =>
    exact Submodule.add_mem _ hx hy

end PullingAndBalancing

/-! ### 4. Lens-Space Reduction Lemmas and Adjusted Frohman–Gelca Formula -/

section ReductionLemmas

variable (R : Type*) [CommRing R] (t : Rˣ)

/-- Subscript reduction for 1-labeled torus curves under the lens-space gluing matrix
$\begin{pmatrix} a & p \\ b & q \end{pmatrix}$:
$(a + kp, b + kq)_T \cdot u \otimes 1 = t^k ((a, b)_T \cdot u \otimes 1)$. -/
theorem reducing_ab_curve (a p b q : ℤ) (hdet : (gluingMatrix a p b q).det = -1)
    (k : ℤ) (u : GL2SolidTorusSkein R) :
    lensTmul R t (gluingMatrix a p b q) hdet
        (GL2TorusSkein.curve R t (a + k * p) (b + k * q) • u) 1 =
      (t ^ k : Rˣ) •
        lensTmul R t (gluingMatrix a p b q) hdet
          (GL2TorusSkein.curve R t a b • u) 1 := by
  have h1 : gluingMatrix a p b q 0 0 * 1 + gluingMatrix a p b q 0 1 * k = a + k * p := by
    simp [mul_comm]
  have h2 : gluingMatrix a p b q 1 0 * 1 + gluingMatrix a p b q 1 1 * k = b + k * q := by
    simp [mul_comm]
  have h3 : gluingMatrix a p b q 0 0 * 1 + gluingMatrix a p b q 0 1 * 0 = a := by simp
  have h4 : gluingMatrix a p b q 1 0 * 1 + gluingMatrix a p b q 1 1 * 0 = b := by simp
  calc
    lensTmul R t (gluingMatrix a p b q) hdet
        (GL2TorusSkein.curve R t (a + k * p) (b + k * q) • u) 1
        = lensTmul R t (gluingMatrix a p b q) hdet u
            (GL2TorusSkein.curve R t 1 k • (1 : GL2SolidTorusSkein R)) := by
          rw [← h1, ← h2, ← balance_curve]
    _ = lensTmul R t (gluingMatrix a p b q) hdet u
          ((t ^ k : Rˣ) • GL2SolidTorusSkein.core R 1) := by
          rw [← GL2SolidTorusSkein.proj_apply, GL2SolidTorusSkein.proj_curve_one]
    _ = (t ^ k : Rˣ) •
          lensTmul R t (gluingMatrix a p b q) hdet u (GL2SolidTorusSkein.core R 1) := by
          rw [Units.smul_def, Units.smul_def, lensTmul_smul_right]
    _ = (t ^ k : Rˣ) •
          lensTmul R t (gluingMatrix a p b q) hdet u
            (GL2TorusSkein.curve R t 1 0 • (1 : GL2SolidTorusSkein R)) := by
          rw [← GL2SolidTorusSkein.proj_apply, GL2SolidTorusSkein.proj_curve_one,
            zpow_zero, one_smul]
    _ = (t ^ k : Rˣ) •
          lensTmul R t (gluingMatrix a p b q) hdet
            (GL2TorusSkein.curve R t a b • u) 1 := by
          rw [balance_curve, h3, h4]

/-- Subscript reduction for 2-labeled torus curves under the lens-space gluing matrix
$\begin{pmatrix} a & p \\ b & q \end{pmatrix}$:
$\wedge^{(a + kp, b + kq)} \cdot u \otimes 1 = t^{-2k} (\wedge^{(a, b)} \cdot u \otimes 1)$. -/
theorem reducing_ab_wedge (a p b q : ℤ) (hdet : (gluingMatrix a p b q).det = -1)
    (k : ℤ) (u : GL2SolidTorusSkein R) :
    lensTmul R t (gluingMatrix a p b q) hdet
        (GL2TorusSkein.wedge R t (a + k * p) (b + k * q) • u) 1 =
      (t ^ (-2 * k) : Rˣ) •
        lensTmul R t (gluingMatrix a p b q) hdet
          (GL2TorusSkein.wedge R t a b • u) 1 := by
  have h1 : gluingMatrix a p b q 0 0 * 1 + gluingMatrix a p b q 0 1 * k = a + k * p := by
    simp [mul_comm]
  have h2 : gluingMatrix a p b q 1 0 * 1 + gluingMatrix a p b q 1 1 * k = b + k * q := by
    simp [mul_comm]
  have h3 : gluingMatrix a p b q 0 0 * 1 + gluingMatrix a p b q 0 1 * 0 = a := by simp
  have h4 : gluingMatrix a p b q 1 0 * 1 + gluingMatrix a p b q 1 1 * 0 = b := by simp
  have hmul : (-2 : ℤ) * 1 * k = -2 * k := by ring
  calc
    lensTmul R t (gluingMatrix a p b q) hdet
        (GL2TorusSkein.wedge R t (a + k * p) (b + k * q) • u) 1
        = lensTmul R t (gluingMatrix a p b q) hdet u
            (GL2TorusSkein.wedge R t 1 k • (1 : GL2SolidTorusSkein R)) := by
          rw [← h1, ← h2, ← balance_wedge]
    _ = lensTmul R t (gluingMatrix a p b q) hdet u
          ((t ^ (-2 * k) : Rˣ) • GL2SolidTorusSkein.wedge R 1) := by
          rw [← GL2SolidTorusSkein.proj_apply, GL2SolidTorusSkein.proj_wedge, hmul]
    _ = (t ^ (-2 * k) : Rˣ) •
          lensTmul R t (gluingMatrix a p b q) hdet u (GL2SolidTorusSkein.wedge R 1) := by
          rw [Units.smul_def, Units.smul_def, lensTmul_smul_right]
    _ = (t ^ (-2 * k) : Rˣ) •
          lensTmul R t (gluingMatrix a p b q) hdet u
            (GL2TorusSkein.wedge R t 1 0 • (1 : GL2SolidTorusSkein R)) := by
          rw [← GL2SolidTorusSkein.proj_apply, GL2SolidTorusSkein.proj_wedge]
          simp
    _ = (t ^ (-2 * k) : Rˣ) •
          lensTmul R t (gluingMatrix a p b q) hdet
            (GL2TorusSkein.wedge R t a b • u) 1 := by
          rw [balance_wedge, h3, h4]

/-- Existence form of the absolute remainder lemma: for any positive `p : ℕ` and integers `a, r`,
there exists `s₀ : ℤ` such that $|r a + p s_0| \le \lfloor p / 2 \rfloor$. -/
theorem razvan_numbers_exists {p : ℕ} (hp : 0 < p) (a r : ℤ) :
    ∃ s₀ : ℤ, |r * a + (p : ℤ) * s₀| ≤ ((p / 2 : ℕ) : ℤ) := by
  have hp0 : (0 : ℤ) < (p : ℤ) := by omega
  have hpne : (p : ℤ) ≠ 0 := by omega
  set q := (r * a) / (p : ℤ)
  set w := (r * a) % (p : ℤ)
  have hdiv : (p : ℤ) * q + w = r * a := Int.mul_ediv_add_emod (r * a) (p : ℤ)
  have hw0 : 0 ≤ w := Int.emod_nonneg (r * a) hpne
  have hwp : w < (p : ℤ) := Int.emod_lt_of_pos (r * a) hp0
  have hhalf : 2 * (p / 2 : ℕ) + p % 2 = p := Nat.div_add_mod p 2
  have hmod2 : p % 2 < 2 := Nat.mod_lt p (by omega)
  by_cases hle : w ≤ ((p / 2 : ℕ) : ℤ)
  · refine ⟨-q, ?_⟩
    have heq : r * a + (p : ℤ) * (-q) = w := by linarith
    rw [heq, abs_of_nonneg hw0]
    exact hle
  · refine ⟨-(q + 1), ?_⟩
    have heq : r * a + (p : ℤ) * (-(q + 1)) = w - (p : ℤ) := by linarith
    rw [heq, abs_of_neg (by omega)]
    omega

/-- Minimizer form of the absolute remainder lemma: if $s_0 \in \mathbb{Z}$ minimizes
$|r a + p s|$ over all $s \in \mathbb{Z}$, then $|r a + p s_0| \le \lfloor p / 2 \rfloor$. -/
theorem razvan_numbers {p : ℕ} (hp : 0 < p) (a r s₀ : ℤ)
    (hmin : ∀ s : ℤ, |r * a + (p : ℤ) * s₀| ≤ |r * a + (p : ℤ) * s|) :
    |r * a + (p : ℤ) * s₀| ≤ ((p / 2 : ℕ) : ℤ) := by
  obtain ⟨s, hs⟩ := razvan_numbers_exists hp a r
  exact (hmin s).trans hs

private theorem reduce_wedge_smul_in_lens
    (a p b q : ℤ) (hdet : (gluingMatrix a p b q).det = -1)
    (r s s₀ : ℤ) (u : GL2SolidTorusSkein R) :
    ∃ η : ℤ,
      lensTmul R t (gluingMatrix a p b q) hdet
          (GL2TorusSkein.wedge R t (a * r + p * s) (b * r + q * s) • u) 1 =
        (t ^ η : Rˣ) •
          lensTmul R t (gluingMatrix a p b q) hdet
            (GL2TorusSkein.wedge R t (a * r + p * s₀) (b * r + q * s₀) • u) 1 := by
  set k := s - s₀
  set x₁ := a + k * p
  set y₁ := b + k * q
  set x₂ := a * (r - 1) + p * s₀
  set y₂ := b * (r - 1) + q * s₀
  set e₁ := -(2 * (x₁ * y₂ - y₁ * x₂))
  set e₂ := 2 * (a * y₂ - b * x₂)
  have hsplit : GL2TorusSkein.wedge R t (a * r + p * s) (b * r + q * s) =
      (t ^ e₁ : Rˣ) • (GL2TorusSkein.wedge R t x₁ y₁ * GL2TorusSkein.wedge R t x₂ y₂) := by
    have hmul := GL2TorusSkein.wedge_mul_wedge R t x₁ y₁ x₂ y₂
    have hx : x₁ + x₂ = a * r + p * s := by dsimp only [x₁, x₂, k]; ring
    have hy : y₁ + y₂ = b * r + q * s := by dsimp only [y₁, y₂, k]; ring
    rw [hx, hy] at hmul
    rw [hmul, smul_smul, ← zpow_add]
    have hzero : e₁ + 2 * (x₁ * y₂ - y₁ * x₂) = 0 := by dsimp only [e₁]; ring
    rw [hzero, zpow_zero, one_smul]
  have hcomb : GL2TorusSkein.wedge R t a b * GL2TorusSkein.wedge R t x₂ y₂ =
      (t ^ e₂ : Rˣ) • GL2TorusSkein.wedge R t (a * r + p * s₀) (b * r + q * s₀) := by
    have hmul := GL2TorusSkein.wedge_mul_wedge R t a b x₂ y₂
    have hx : a + x₂ = a * r + p * s₀ := by dsimp only [x₂]; ring
    have hy : b + y₂ = b * r + q * s₀ := by dsimp only [y₂]; ring
    rw [hx, hy] at hmul
    exact hmul
  refine ⟨e₁ + (-2 * k) + e₂, ?_⟩
  calc
    lensTmul R t (gluingMatrix a p b q) hdet
        (GL2TorusSkein.wedge R t (a * r + p * s) (b * r + q * s) • u) 1
        = lensTmul R t (gluingMatrix a p b q) hdet
            (((t ^ e₁ : Rˣ) •
              (GL2TorusSkein.wedge R t x₁ y₁ * GL2TorusSkein.wedge R t x₂ y₂)) • u) 1 := by
          rw [hsplit]
    _ = (t ^ e₁ : Rˣ) •
          lensTmul R t (gluingMatrix a p b q) hdet
            (GL2TorusSkein.wedge R t (a + k * p) (b + k * q) •
              (GL2TorusSkein.wedge R t x₂ y₂ • u)) 1 := by
          rw [units_smul_smul_torus, Units.smul_def, Units.smul_def, lensTmul_smul_left, mul_smul]
    _ = (t ^ e₁ : Rˣ) • ((t ^ (-2 * k) : Rˣ) •
          lensTmul R t (gluingMatrix a p b q) hdet
            (GL2TorusSkein.wedge R t a b • (GL2TorusSkein.wedge R t x₂ y₂ • u)) 1) := by
          rw [reducing_ab_wedge]
    _ = (t ^ e₁ : Rˣ) • ((t ^ (-2 * k) : Rˣ) •
          lensTmul R t (gluingMatrix a p b q) hdet
            (((t ^ e₂ : Rˣ) •
              GL2TorusSkein.wedge R t (a * r + p * s₀) (b * r + q * s₀)) • u) 1) := by
          rw [← mul_smul (GL2TorusSkein.wedge R t a b), hcomb]
    _ = (t ^ (e₁ + (-2 * k) + e₂) : Rˣ) •
          lensTmul R t (gluingMatrix a p b q) hdet
            (GL2TorusSkein.wedge R t (a * r + p * s₀) (b * r + q * s₀) • u) 1 := by
          rw [units_smul_smul_torus, Units.smul_def (t ^ e₂ : Rˣ),
            lensTmul_smul_left, ← Units.smul_def (t ^ e₂ : Rˣ),
            smul_smul, smul_smul, ← zpow_add, ← zpow_add]

/-- Reduction of the $y$-factor inside $x_{m,n} * y_{ar + ps, br + qs} \otimes 1$: replacing $s$
by any $s_0 \in \mathbb{Z}$ rescales the tensor by an integer power of $t$. -/
theorem reduce_projY_in_lens (a p b q : ℤ) (hdet : (gluingMatrix a p b q).det = -1)
    (m n r s s₀ : ℤ) :
    ∃ η : ℤ,
      lensTmul R t (gluingMatrix a p b q) hdet
          (projX R t m n * projY R t (a * r + p * s) (b * r + q * s)) 1 =
        (t ^ η : Rˣ) •
          lensTmul R t (gluingMatrix a p b q) hdet
            (projX R t m n * projY R t (a * r + p * s₀) (b * r + q * s₀)) 1 := by
  obtain ⟨η₀, hη₀⟩ := reduce_wedge_smul_in_lens R t a p b q hdet r s s₀ (projX R t m n)
  refine ⟨2 * m * (b * r + q * s) + η₀ - 2 * m * (b * r + q * s₀), ?_⟩
  rw [pull_y R t m n (a * r + p * s) (b * r + q * s),
    pull_y R t m n (a * r + p * s₀) (b * r + q * s₀),
    Units.smul_def, lensTmul_smul_left, ← Units.smul_def,
    Units.smul_def (t ^ (2 * m * (b * r + q * s₀)) : Rˣ), lensTmul_smul_left,
    ← Units.smul_def (t ^ (2 * m * (b * r + q * s₀)) : Rˣ),
    hη₀, smul_smul, smul_smul, ← zpow_add, ← zpow_add]
  congr 2
  ring

/-- Standalone reduction of $y_{ar + ps, br + qs} \otimes 1$ in the lens-space skein module:
replacing $s$ by any $s_0 \in \mathbb{Z}$ rescales the tensor by an integer power of $t$. -/
theorem reduce_projY_only_in_lens (a p b q : ℤ) (hdet : (gluingMatrix a p b q).det = -1)
    (r s s₀ : ℤ) :
    ∃ η : ℤ,
      lensTmul R t (gluingMatrix a p b q) hdet
          (projY R t (a * r + p * s) (b * r + q * s)) 1 =
        (t ^ η : Rˣ) •
          lensTmul R t (gluingMatrix a p b q) hdet
            (projY R t (a * r + p * s₀) (b * r + q * s₀)) 1 := by
  simpa only [projY_def, GL2SolidTorusSkein.proj_apply] using
    reduce_wedge_smul_in_lens R t a p b q hdet r s s₀ 1

/-- Alternate form of the Frohman–Gelca product formula in the $\mathfrak{gl}_2$-skein algebra of
the torus:
$(m, n)_T * (r, s)_T = (m + r, n + s)_T + \wedge^{(m, n)} * (r - m, s - n)_T$. -/
theorem frohman_gelca_adj (m n r s : ℤ) :
    GL2TorusSkein.curve R t m n * GL2TorusSkein.curve R t r s =
      GL2TorusSkein.curve R t (m + r) (n + s) +
        GL2TorusSkein.wedge R t m n * GL2TorusSkein.curve R t (r - m) (s - n) := by
  rw [GL2TorusSkein.curve_mul_curve]
  congr 1
  have hrev : GL2TorusSkein.wedge R t (r - m) (s - n) *
      GL2TorusSkein.curve R t (m - r) (n - s) =
      GL2TorusSkein.curve R t (r - m) (s - n) := by
    have hneg1 : r - m = -(m - r) := by ring
    have hneg2 : s - n = -(n - s) := by ring
    rw [hneg1, hneg2, GL2TorusSkein.wedge_mul_curve, GL2TorusSkein.curve_mul_wedge_neg]
    have hzero : 2 * ((n - s) * -(m - r) - (m - r) * -(n - s)) = 0 := by ring
    rw [hzero, zpow_zero, one_smul]
  have hwedge : (t ^ (2 * ((m - r) * s - (n - s) * r)) : Rˣ) • GL2TorusSkein.wedge R t r s =
      GL2TorusSkein.wedge R t m n * GL2TorusSkein.wedge R t (r - m) (s - n) := by
    rw [GL2TorusSkein.wedge_mul_wedge]
    have h1 : m + (r - m) = r := by ring
    have h2 : n + (s - n) = s := by ring
    have hexp : 2 * (m * (s - n) - n * (r - m)) = 2 * ((m - r) * s - (n - s) * r) := by ring
    rw [h1, h2, hexp]
  calc
    GL2TorusSkein.curve R t (m - r) (n - s) * GL2TorusSkein.wedge R t r s
        = (t ^ (2 * ((m - r) * s - (n - s) * r)) : Rˣ) •
            (GL2TorusSkein.wedge R t r s * GL2TorusSkein.curve R t (m - r) (n - s)) := by
          rw [GL2TorusSkein.curve_mul_wedge]
    _ = ((t ^ (2 * ((m - r) * s - (n - s) * r)) : Rˣ) • GL2TorusSkein.wedge R t r s) *
          GL2TorusSkein.curve R t (m - r) (n - s) := by
          rw [Units.smul_def, Units.smul_def, smul_mul_assoc]
    _ = (GL2TorusSkein.wedge R t m n * GL2TorusSkein.wedge R t (r - m) (s - n)) *
          GL2TorusSkein.curve R t (m - r) (n - s) := by
          rw [hwedge]
    _ = GL2TorusSkein.wedge R t m n *
          (GL2TorusSkein.wedge R t (r - m) (s - n) *
            GL2TorusSkein.curve R t (m - r) (n - s)) := by
          rw [mul_assoc]
    _ = GL2TorusSkein.wedge R t m n * GL2TorusSkein.curve R t (r - m) (s - n) := by
          rw [hrev]

end ReductionLemmas

end Papers.arxiv_2110_14618

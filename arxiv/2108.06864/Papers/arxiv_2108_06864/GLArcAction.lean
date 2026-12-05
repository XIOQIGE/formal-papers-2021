module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew R. Linshaw, Bailin Song, "Standard
   monomials and invariant theory for arc spaces I: general linear group", arXiv:2108.06864v4,
   https://arxiv.org/abs/2108.06864, DOI: https://doi.org/10.1142/S021919972350013X. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic
public import Papers.arxiv_2108_06864.ArcSpacePresentation
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Coordinate.HopfAlgebra
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.FunctorOfPoints

/-!
# General Linear Group and Arc Group Actions, Localized Slice Trivialization, and Retractions

Comodule-algebra and abstract-group actions of $\mathrm{GL}_h(K)$ and $J_\infty(\mathrm{GL}_h(K))$
on the coordinate rings $B^K = K[V]$ and $\mathfrak{B}^K = K[J_\infty(V)]$ for
$V = W^{\oplus p} \oplus (W^*)^{\oplus q}$, Zariski-density comparison between fixed points and
Hopf coinvariants, localized slice trivialization on $V_\Delta$ and $J_\infty(V)_\Delta$, and
equivariant coordinate retractions from $(p + h, q + h)$ to general $(p, q)$ under standard Lean
axioms.
-/

public section

namespace Papers.arxiv_2108_06864

open scoped TensorProduct Matrix
open WithConv

/-! ### 1. Classical space $V$, symmetric algebra, and $B^K$ / $\mathfrak{B}^K$ -/

section ClassicalAndArcCoordRings

/-- Standard $\mathrm{GL}_h$-module $W = K^{\oplus h}$. -/
abbrev StdRepMod (K : Type*) (h : ℕ) : Type _ := Fin h → K

/-- Direct-sum representation space $V = W^{\oplus p} \oplus (W^*)^{\oplus q}$. -/
abbrev BilRepSpace (K : Type*) [CommRing K] (p q h : ℕ) : Type _ :=
  (Fin p → StdRepMod K h) × (Fin q → Module.Dual K (StdRepMod K h))

/-- Variable index $(i, l) \sqcup (j, l)$ for $B^K = K[a^{(0)}_{il}, b^{(0)}_{jl}]$. -/
abbrev BaseBVar (p q h : ℕ) : Type := (Fin p × Fin h) ⊕ (Fin q × Fin h)

/-- Classical polynomial coordinate ring $B^K = K[a^{(0)}_{il}, b^{(0)}_{jl}]$. -/
abbrev BaseBPoly (K : Type*) [CommRing K] (p q h : ℕ) : Type _ :=
  MvPolynomial (BaseBVar p q h) K

/-- Left coordinate generator $a^{(0)}_{il} \in B^K$. -/
noncomputable def baseA {K : Type*} [CommRing K] {p q h : ℕ} (i : Fin p) (l : Fin h) :
    BaseBPoly K p q h := MvPolynomial.X (Sum.inl (i, l))

/-- Right coordinate generator $b^{(0)}_{jl} \in B^K$. -/
noncomputable def baseB {K : Type*} [CommRing K] {p q h : ℕ} (j : Fin q) (l : Fin h) :
    BaseBPoly K p q h := MvPolynomial.X (Sum.inr (j, l))

theorem baseA_def {K : Type*} [CommRing K] {p q h : ℕ} (i : Fin p) (l : Fin h) :
    baseA (K := K) (q := q) i l = MvPolynomial.X (Sum.inl (i, l)) := by rfl

theorem baseB_def {K : Type*} [CommRing K] {p q h : ℕ} (j : Fin q) (l : Fin h) :
    baseB (K := K) (p := p) j l = MvPolynomial.X (Sum.inr (j, l)) := by rfl

@[simp, grind =] theorem aeval_baseA {K S : Type*} [CommRing K] [CommSemiring S] [Algebra K S]
    {p q h : ℕ} (g : BaseBVar p q h → S) (i : Fin p) (l : Fin h) :
    MvPolynomial.aeval g (baseA (K := K) (q := q) i l) = g (Sum.inl (i, l)) :=
  MvPolynomial.aeval_X g (Sum.inl (i, l))

@[simp, grind =] theorem aeval_baseB {K S : Type*} [CommRing K] [CommSemiring S] [Algebra K S]
    {p q h : ℕ} (g : BaseBVar p q h → S) (j : Fin q) (l : Fin h) :
    MvPolynomial.aeval g (baseB (K := K) (p := p) j l) = g (Sum.inr (j, l)) :=
  MvPolynomial.aeval_X g (Sum.inr (j, l))

/-- Classical bilinear contraction $X^{(0)}_{ij} = \sum_{l < h} a^{(0)}_{il} b^{(0)}_{jl}$. -/
noncomputable def baseX {K : Type*} [CommRing K] {p q : ℕ} (h : ℕ) (i : Fin p) (j : Fin q) :
    BaseBPoly K p q h := ∑ l : Fin h, baseA i l * baseB j l

theorem baseX_def {K : Type*} [CommRing K] {p q : ℕ} (h : ℕ) (i : Fin p) (j : Fin q) :
    baseX (K := K) h i j = ∑ l : Fin h, baseA i l * baseB j l := by rfl

/-- Classical $K$-algebra homomorphism $R^K = K[x^{(0)}_{ij}] \to B^K$. -/
noncomputable def baseQHom (K : Type*) [CommRing K] (p q h : ℕ) :
    BaseMatPoly K p q →ₐ[K] BaseBPoly K p q h :=
  MvPolynomial.aeval fun ij : Fin p × Fin q ↦ baseX h ij.1 ij.2

theorem baseQHom_def (K : Type*) [CommRing K] (p q h : ℕ) :
    baseQHom K p q h = MvPolynomial.aeval fun ij : Fin p × Fin q ↦ baseX h ij.1 ij.2 := by rfl

@[simp, grind =] theorem baseQHom_X (K : Type*) [CommRing K] {p q : ℕ} (h : ℕ)
    (i : Fin p) (j : Fin q) :
    baseQHom K p q h (MvPolynomial.X (i, j)) = baseX h i j := MvPolynomial.aeval_X _ (i, j)

/-- Image subalgebra $C^K = K[X^{(0)}_{ij}] \subseteq B^K$ of `baseQHom`. -/
noncomputable def baseCSubalgebra (K : Type*) [CommRing K] (p q h : ℕ) :
    Subalgebra K (BaseBPoly K p q h) := (baseQHom K p q h).range

theorem baseCSubalgebra_def (K : Type*) [CommRing K] (p q h : ℕ) :
    baseCSubalgebra K p q h = (baseQHom K p q h).range := by rfl

theorem baseX_mem_baseCSubalgebra (K : Type*) [CommRing K] {p q : ℕ} (h : ℕ)
    (i : Fin p) (j : Fin q) : baseX h i j ∈ baseCSubalgebra K p q h :=
  ⟨MvPolynomial.X (i, j), baseQHom_X K h i j⟩

/-- Dual coordinate functional $v \mapsto v_{1, i, l}$ on $V = W^{\oplus p} \oplus
(W^*)^{\oplus q}$. -/
def coordFunctionalA {K : Type*} [CommRing K] {p q h : ℕ} (i : Fin p) (l : Fin h) :
    Module.Dual K (BilRepSpace K p q h) :=
  { toFun v := v.1 i l, map_add' _ _ := rfl, map_smul' _ _ := rfl }

/-- Dual coordinate functional $v \mapsto v_{2, j}(e_l)$ on $V = W^{\oplus p} \oplus
(W^*)^{\oplus q}$. -/
def coordFunctionalB {K : Type*} [CommRing K] {p q h : ℕ} (j : Fin q) (l : Fin h) :
    Module.Dual K (BilRepSpace K p q h) :=
  { toFun v := v.2 j (Pi.single l 1), map_add' _ _ := rfl, map_smul' _ _ := rfl }

@[simp, grind =] theorem coordFunctionalA_apply {K : Type*} [CommRing K] {p q h : ℕ}
    (i : Fin p) (l : Fin h) (v : BilRepSpace K p q h) :
    coordFunctionalA i l v = v.1 i l := by rfl

@[simp, grind =] theorem coordFunctionalB_apply {K : Type*} [CommRing K] {p q h : ℕ}
    (j : Fin q) (l : Fin h) (v : BilRepSpace K p q h) :
    coordFunctionalB j l v = v.2 j (Pi.single l 1) := by rfl

private def bilBasisVec {K : Type*} [CommRing K] {p q h : ℕ} (i : Fin p) (l : Fin h) :
    BilRepSpace K p q h := (Pi.single i (Pi.single l 1), 0)

private def bilBasisCovec {K : Type*} [CommRing K] {p q h : ℕ} (j : Fin q) (l : Fin h) :
    BilRepSpace K p q h := (0, Pi.single j (LinearMap.proj l))

private lemma bilRepSpace_eq_sum_basis (K : Type*) [CommRing K] {p q h : ℕ}
    (v : BilRepSpace K p q h) :
    v = (∑ i : Fin p, ∑ l : Fin h, v.1 i l • bilBasisVec (K := K) i l) +
        (∑ j : Fin q, ∑ l : Fin h, v.2 j (Pi.single l 1) • bilBasisCovec (K := K) j l) := by
  let rhs := (∑ i : Fin p, ∑ l : Fin h, v.1 i l • bilBasisVec (K := K) (q := q) i l) +
    (∑ j : Fin q, ∑ l : Fin h, v.2 j (Pi.single l 1) • bilBasisCovec (K := K) (p := p) j l)
  have hA : ∀ i' l', coordFunctionalA i' l' rhs = v.1 i' l' := fun i' l' ↦ by
    simp only [rhs, map_add, map_sum, map_smul, coordFunctionalA_apply, bilBasisVec,
      bilBasisCovec, Pi.zero_apply, smul_zero, Finset.sum_const_zero, add_zero]
    rw [Fintype.sum_eq_single i' (fun i hi ↦ by simp [Pi.single_eq_of_ne hi.symm]),
      Fintype.sum_eq_single l' (fun l hl ↦ by simp [Pi.single_eq_of_ne hl.symm])]; simp
  have hB : ∀ j' l', coordFunctionalB j' l' rhs = v.2 j' (Pi.single l' 1) := fun j' l' ↦ by
    simp only [rhs, map_add, map_sum, map_smul, coordFunctionalB_apply, bilBasisVec,
      bilBasisCovec, Pi.zero_apply, LinearMap.zero_apply, smul_zero, Finset.sum_const_zero,
      zero_add]
    rw [Fintype.sum_eq_single j' (fun j hj ↦ by simp [Pi.single_eq_of_ne hj.symm]),
      Fintype.sum_eq_single l' (fun l hl ↦ by simp [LinearMap.proj_apply, Pi.single_eq_of_ne hl])]
    simp
  refine Prod.ext (funext fun i' ↦ funext fun l' ↦ (hA i' l').symm)
    (funext fun j' ↦ LinearMap.ext fun w ↦ ?_)
  have hw : w = ∑ l : Fin h, w l • Pi.single l (1 : K) := by
    ext m; simp [Finset.sum_apply, Pi.single_apply]
  rw [hw, map_sum, map_sum]
  exact Finset.sum_congr rfl fun l _ ↦ by rw [map_smul, map_smul, ← hB j' l]; rfl

private lemma dual_bilRepSpace_eq_sum (K : Type*) [CommRing K] {p q h : ℕ}
    (f : Module.Dual K (BilRepSpace K p q h)) :
    f = (∑ i : Fin p, ∑ l : Fin h, f (bilBasisVec i l) • coordFunctionalA i l) +
        (∑ j : Fin q, ∑ l : Fin h, f (bilBasisCovec j l) • coordFunctionalB j l) := by
  apply LinearMap.ext; intro v; nth_rw 1 [bilRepSpace_eq_sum_basis K v]
  simp [map_add, map_sum, LinearMap.sum_apply, mul_comm]

private lemma sum_coordFunctionalA_bilBasis {K : Type*} [CommRing K] {p q h : ℕ}
    (i : Fin p) (l : Fin h) :
    (∑ x : Fin p, ∑ m : Fin h, coordFunctionalA (q := q) i l (bilBasisVec (K := K) x m) •
        baseA (K := K) (q := q) x m) +
      (∑ y : Fin q, ∑ m : Fin h, coordFunctionalA (q := q) i l (bilBasisCovec (K := K) y m) •
        baseB (K := K) (p := p) y m) = baseA i l := by
  simp only [coordFunctionalA_apply, bilBasisVec, bilBasisCovec, Pi.zero_apply, zero_smul,
    Finset.sum_const_zero, add_zero]
  rw [Fintype.sum_eq_single i (fun x hx ↦ by simp [Pi.single_eq_of_ne (Ne.symm hx)]),
    Fintype.sum_eq_single l (fun m hm ↦ by simp [Pi.single_eq_of_ne (Ne.symm hm)])]; simp

private lemma sum_coordFunctionalB_bilBasis {K : Type*} [CommRing K] {p q h : ℕ}
    (j : Fin q) (l : Fin h) :
    (∑ x : Fin p, ∑ m : Fin h, coordFunctionalB (p := p) j l (bilBasisVec (K := K) x m) •
        baseA (K := K) (q := q) x m) +
      (∑ y : Fin q, ∑ m : Fin h, coordFunctionalB (p := p) j l (bilBasisCovec (K := K) y m) •
        baseB (K := K) (p := p) y m) = baseB j l := by
  simp only [coordFunctionalB_apply, bilBasisVec, bilBasisCovec, Pi.zero_apply,
    LinearMap.zero_apply, zero_smul, Finset.sum_const_zero, zero_add]
  rw [Fintype.sum_eq_single j (fun y hy ↦ by simp [Pi.single_eq_of_ne (Ne.symm hy)]),
    Fintype.sum_eq_single l (fun m hm ↦ by simp [LinearMap.proj_apply, Pi.single_eq_of_ne hm])]
  simp

/-- Canonical $K$-algebra isomorphism $\mathrm{Sym}_K(V^*) \simeq_K B^K$. -/
noncomputable def symmetricAlgebraDualEquivBaseBPoly (K : Type*) [CommRing K] (p q h : ℕ) :
    SymmetricAlgebra K (Module.Dual K (BilRepSpace K p q h)) ≃ₐ[K] BaseBPoly K p q h := by
  let φLin : Module.Dual K (BilRepSpace K p q h) →ₗ[K] BaseBPoly K p q h :=
    { toFun f := (∑ i : Fin p, ∑ l : Fin h, f (bilBasisVec i l) • baseA i l) +
        (∑ j : Fin q, ∑ l : Fin h, f (bilBasisCovec j l) • baseB j l)
      map_add' f g := by simp only [LinearMap.add_apply, add_smul, Finset.sum_add_distrib]; abel
      map_smul' c f := by
        simp only [LinearMap.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, smul_add,
          RingHom.id_apply] }
  let fwd := SymmetricAlgebra.lift φLin
  let inv : BaseBPoly K p q h →ₐ[K] SymmetricAlgebra K (Module.Dual K (BilRepSpace K p q h)) :=
    MvPolynomial.aeval (Sum.elim
      (fun il : Fin p × Fin h ↦ SymmetricAlgebra.ι K _ (coordFunctionalA il.1 il.2))
      (fun jl : Fin q × Fin h ↦ SymmetricAlgebra.ι K _ (coordFunctionalB jl.1 jl.2)))
  refine AlgEquiv.ofAlgHom fwd inv ?_ ?_
  · apply MvPolynomial.algHom_ext; rintro (⟨i, l⟩ | ⟨j, l⟩) <;>
      simp only [AlgHom.comp_apply, AlgHom.id_apply, fwd, inv, MvPolynomial.aeval_X, Sum.elim_inl,
        Sum.elim_inr, SymmetricAlgebra.lift_ι_apply, φLin, LinearMap.coe_mk, AddHom.coe_mk]
    · exact (sum_coordFunctionalA_bilBasis i l).trans (baseA_def i l)
    · exact (sum_coordFunctionalB_bilBasis j l).trans (baseB_def j l)
  · apply SymmetricAlgebra.algHom_ext; apply LinearMap.ext; intro f
    change inv (fwd (SymmetricAlgebra.ι K _ f)) = SymmetricAlgebra.ι K _ f
    rw [show fwd (SymmetricAlgebra.ι K _ f) = φLin f from SymmetricAlgebra.lift_ι_apply φLin f]
    dsimp only [φLin]; simp only [LinearMap.coe_mk, AddHom.coe_mk, map_add, map_sum, map_smul]
    conv_rhs => rw [dual_bilRepSpace_eq_sum K f]
    simp [inv, baseA_def, baseB_def]

@[simp, grind =] theorem symmetricAlgebraDualEquivBaseBPoly_ι_coordFunctionalA (K : Type*)
    [CommRing K] {p q h : ℕ} (i : Fin p) (l : Fin h) :
    symmetricAlgebraDualEquivBaseBPoly K p q h
        (SymmetricAlgebra.ι K _ (coordFunctionalA i l)) = baseA i l := by
  simpa [symmetricAlgebraDualEquivBaseBPoly] using sum_coordFunctionalA_bilBasis i l

@[simp, grind =] theorem symmetricAlgebraDualEquivBaseBPoly_ι_coordFunctionalB (K : Type*)
    [CommRing K] {p q h : ℕ} (j : Fin q) (l : Fin h) :
    symmetricAlgebraDualEquivBaseBPoly K p q h
        (SymmetricAlgebra.ι K _ (coordFunctionalB j l)) = baseB j l := by
  simpa [symmetricAlgebraDualEquivBaseBPoly] using sum_coordFunctionalB_bilBasis j l

/-- Equivalence identifying `BaseBVar p q h × ℕ` with `ArcBVar p q h`. -/
def baseBVarProdNatEquivArcBVar (p q h : ℕ) : BaseBVar p q h × ℕ ≃ ArcBVar p q h where
  toFun | (Sum.inl (i, l), k) => .a i l k | (Sum.inr (j, l), k) => .b j l k
  invFun | .a i l k => (Sum.inl (i, l), k) | .b j l k => (Sum.inr (j, l), k)
  left_inv | (Sum.inl (_, _), _) => rfl | (Sum.inr (_, _), _) => rfl
  right_inv | .a _ _ _ => rfl | .b _ _ _ => rfl

/-- Canonical $K$-algebra isomorphism $\mathrm{ArcAlgebra}\,K\,B^K \simeq_K \mathfrak{B}^K$. -/
noncomputable def arcAlgebraBaseBPolyEquiv (K : Type*) [CommRing K] (p q h : ℕ) :
    Algebra.ArcAlgebra K (BaseBPoly K p q h) ≃ₐ[K] ArcBPoly K p q h :=
  (Algebra.ArcAlgebra.mvPolynomialEquiv K (BaseBVar p q h)).trans
    (MvPolynomial.renameEquiv K (baseBVarProdNatEquivArcBVar p q h))

theorem arcAlgebraBaseBPolyEquiv_def (K : Type*) [CommRing K] (p q h : ℕ) :
    arcAlgebraBaseBPolyEquiv K p q h =
      (Algebra.ArcAlgebra.mvPolynomialEquiv K (BaseBVar p q h)).trans
        (MvPolynomial.renameEquiv K (baseBVarProdNatEquivArcBVar p q h)) := by rfl

@[simp, grind =] theorem arcAlgebraBaseBPolyEquiv_arcGen_baseA (K : Type*) [CommRing K]
    {p q h : ℕ} (k : ℕ) (i : Fin p) (l : Fin h) :
    arcAlgebraBaseBPolyEquiv K p q h
        (Algebra.ArcAlgebra.arcGen K (BaseBPoly K p q h) k (baseA i l)) = arcA i l k := by
  simp [arcAlgebraBaseBPolyEquiv_def, baseA_def, arcA_def, baseBVarProdNatEquivArcBVar]

@[simp, grind =] theorem arcAlgebraBaseBPolyEquiv_arcGen_baseB (K : Type*) [CommRing K]
    {p q h : ℕ} (k : ℕ) (j : Fin q) (l : Fin h) :
    arcAlgebraBaseBPolyEquiv K p q h
        (Algebra.ArcAlgebra.arcGen K (BaseBPoly K p q h) k (baseB j l)) = arcB j l k := by
  simp [arcAlgebraBaseBPolyEquiv_def, baseB_def, arcB_def, baseBVarProdNatEquivArcBVar]

@[simp, grind =] theorem arcAlgebraBaseBPolyEquiv_symm_arcA (K : Type*) [CommRing K] {p q h : ℕ}
    (i : Fin p) (l : Fin h) (k : ℕ) :
    (arcAlgebraBaseBPolyEquiv K p q h).symm (arcA i l k) =
      Algebra.ArcAlgebra.arcGen K (BaseBPoly K p q h) k (baseA i l) :=
  (arcAlgebraBaseBPolyEquiv K p q h).injective (by simp)

@[simp, grind =] theorem arcAlgebraBaseBPolyEquiv_symm_arcB (K : Type*) [CommRing K] {p q h : ℕ}
    (j : Fin q) (l : Fin h) (k : ℕ) :
    (arcAlgebraBaseBPolyEquiv K p q h).symm (arcB j l k) =
      Algebra.ArcAlgebra.arcGen K (BaseBPoly K p q h) k (baseB j l) :=
  (arcAlgebraBaseBPolyEquiv K p q h).injective (by simp)

private lemma renameBVar_arcHigherDerivation {K : Type*} [CommRing K] {p q h : ℕ} (d : ℕ)
    (F : MvPolynomial (BaseBVar p q h × ℕ) K) :
    MvPolynomial.renameEquiv K (baseBVarProdNatEquivArcBVar p q h)
        (MvPolynomial.arcHigherDerivation K (BaseBVar p q h) d F) =
      arcBPolyBPartial K p q h d
        (MvPolynomial.renameEquiv K (baseBVarProdNatEquivArcBVar p q h) F) := by
  induction F using MvPolynomial.induction_on generalizing d with
  | C c =>
    rw [← MvPolynomial.algebraMap_eq,
      (MvPolynomial.arcHigherDerivation K (BaseBVar p q h)).apply_algebraMap,
      AlgEquiv.commutes, (arcBPolyBPartial K p q h).apply_algebraMap]; split_ifs <;> simp
  | add F₁ F₂ ih₁ ih₂ => rw [map_add, map_add, ih₁ d, ih₂ d, ← map_add, ← map_add]
  | mul_X F₁ vk ih =>
    rcases vk with ⟨⟨i, l⟩ | ⟨j, l⟩, k⟩ <;>
    · rw [(MvPolynomial.arcHigherDerivation K (BaseBVar p q h)).apply_mul, map_sum, map_mul,
        (arcBPolyBPartial K p q h).apply_mul]
      refine Finset.sum_congr rfl fun uv _ ↦ ?_
      rw [map_mul, ih uv.1, MvPolynomial.arcHigherDerivation_X, map_nsmul]; congr 1
      simp only [MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X]
      first | exact (arcBPolyBPartial_arcA K uv.2 i l k).symm
            | exact (arcBPolyBPartial_arcB K uv.2 j l k).symm

/-- `arcAlgebraBaseBPolyEquiv` intertwines `canonicalHigherDerivation` with `arcBPolyBPartial`. -/
theorem arcAlgebraBaseBPolyEquiv_canonicalHigherDerivation (K : Type*) [CommRing K] {p q h : ℕ}
    (d : ℕ) (x : Algebra.ArcAlgebra K (BaseBPoly K p q h)) :
    arcAlgebraBaseBPolyEquiv K p q h
        (Algebra.ArcAlgebra.canonicalHigherDerivation K (BaseBPoly K p q h) d x) =
      arcBPolyBPartial K p q h d (arcAlgebraBaseBPolyEquiv K p q h x) := by
  rw [arcAlgebraBaseBPolyEquiv_def, AlgEquiv.trans_apply, AlgEquiv.trans_apply,
    Algebra.ArcAlgebra.mvPolynomialEquiv_canonicalHigherDerivation, renameBVar_arcHigherDerivation]

/-- `arcAlgebraBaseBPolyEquiv` maps `arcGen 0 (baseX h i j)` to
$\sum_{l < h} a^{(0)}_{il} b^{(0)}_{jl}$. -/
theorem arcAlgebraBaseBPolyEquiv_arcGen_zero_baseX (K : Type*) [CommRing K] {p q h : ℕ}
    (i : Fin p) (j : Fin q) :
    arcAlgebraBaseBPolyEquiv K p q h
        (Algebra.ArcAlgebra.arcGen K (BaseBPoly K p q h) 0 (baseX h i j)) =
      ∑ l : Fin h, arcA i l 0 * arcB j l 0 := by
  change arcAlgebraBaseBPolyEquiv K p q h
      (Algebra.ArcAlgebra.ofBaseAlgHom K (BaseBPoly K p q h) (baseX h i j)) = _
  simp [baseX_def, map_sum, map_mul]

/-- `arcAlgebraBaseBPolyEquiv` and `arcAlgebraBaseMatPolyEquiv` intertwine
`Algebra.ArcAlgebra.map (baseQHom K p q h)` with `tildeQHom K p q h`. -/
theorem arcAlgebraBaseBPolyEquiv_comp_map_baseQHom (K : Type*) [CommRing K] (p q h : ℕ) :
    (arcAlgebraBaseBPolyEquiv K p q h).toAlgHom.comp
        (Algebra.ArcAlgebra.map (baseQHom K p q h)) =
      (tildeQHom K p q h).comp (arcAlgebraBaseMatPolyEquiv K p q).toAlgHom := by
  suffices hcomp : ((arcAlgebraBaseBPolyEquiv K p q h).toAlgHom.comp
        (Algebra.ArcAlgebra.map (baseQHom K p q h))).comp
        (arcAlgebraBaseMatPolyEquiv K p q).symm.toAlgHom =
      ((tildeQHom K p q h).comp (arcAlgebraBaseMatPolyEquiv K p q).toAlgHom).comp
        (arcAlgebraBaseMatPolyEquiv K p q).symm.toAlgHom from
    (AlgHom.cancel_right (arcAlgebraBaseMatPolyEquiv K p q).symm.surjective).mp hcomp
  apply MvPolynomial.algHom_ext; rintro ⟨i, j, k⟩
  change arcAlgebraBaseBPolyEquiv K p q h (Algebra.ArcAlgebra.map (baseQHom K p q h)
    ((arcAlgebraBaseMatPolyEquiv K p q).symm (MvPolynomial.X (i, j, k)))) =
    tildeQHom K p q h ((arcAlgebraBaseMatPolyEquiv K p q)
      ((arcAlgebraBaseMatPolyEquiv K p q).symm (MvPolynomial.X (i, j, k))))
  rw [AlgEquiv.apply_symm_apply, ← arcX_def, arcAlgebraBaseMatPolyEquiv_symm_arcX,
    Algebra.ArcAlgebra.map_arcGen, baseQHom_X,
    ← Algebra.ArcAlgebra.canonicalHigherDerivation_ofBaseAlgHom,
    arcAlgebraBaseBPolyEquiv_canonicalHigherDerivation, Algebra.ArcAlgebra.ofBaseAlgHom_apply,
    arcAlgebraBaseBPolyEquiv_arcGen_zero_baseX K i j, ← tildeQHom_arcX K h i j k]

end ClassicalAndArcCoordRings

/-! ### 2. $\mathrm{GL}_h(K)$ and $J_\infty(\mathrm{GL}_h(K))$ comodule and group actions -/

section GLAndArcGLActions

/-- Coordinate Hopf algebra $K[J_\infty(\mathrm{GL}_h)]$ of $J_\infty(\mathrm{GL}_h)$. -/
abbrev ArcGLHopf (K : Type*) [CommRing K] (h : ℕ) : Type _ :=
  Algebra.ArcAlgebra K (TauCeti.GeneralLinear.coordinateHopfAlgebra K h)

/-- Construct a right $H$-comodule from a coassociative, counital $K$-algebra homomorphism. -/
@[instance_reducible]
noncomputable def comoduleOfAlgHom {K H B : Type*} [CommRing K] [CommRing H]
    [Bialgebra K H] [CommRing B] [Algebra K B] (ρ : B →ₐ[K] B ⊗[K] H)
    (hassoc : (Algebra.TensorProduct.assoc K K K B H H).toAlgHom.comp
        ((Algebra.TensorProduct.map ρ (.id K H)).comp ρ) =
      (Algebra.TensorProduct.map (.id K B) (Bialgebra.comulAlgHom K H)).comp ρ)
    (hcounit : (Algebra.TensorProduct.map (.id K B) (Bialgebra.counitAlgHom K H)).comp ρ =
      (Algebra.TensorProduct.rid K K B).symm.toAlgHom) : TauCeti.Comodule K H B where
  coact := ρ.toLinearMap; coassoc := congr($(hassoc).toLinearMap)
  lTensor_counit_comp_coact := congr($(hcounit).toLinearMap)

/-- Construct a right $H$-comodule algebra from a coassociative, counital $K$-algebra map. -/
@[instance_reducible]
noncomputable def comoduleAlgebraOfAlgHom {K H B : Type*} [CommRing K] [CommRing H]
    [Bialgebra K H] [CommRing B] [Algebra K B] (ρ : B →ₐ[K] B ⊗[K] H)
    (hassoc : (Algebra.TensorProduct.assoc K K K B H H).toAlgHom.comp
        ((Algebra.TensorProduct.map ρ (.id K H)).comp ρ) =
      (Algebra.TensorProduct.map (.id K B) (Bialgebra.comulAlgHom K H)).comp ρ)
    (hcounit : (Algebra.TensorProduct.map (.id K B) (Bialgebra.counitAlgHom K H)).comp ρ =
      (Algebra.TensorProduct.rid K K B).symm.toAlgHom) : TauCeti.ComoduleAlgebra K H B :=
  { comoduleOfAlgHom ρ hassoc hcounit with coact_one := map_one ρ, coact_mul := map_mul ρ }

private lemma comul_genericMatrix_inv (K : Type*) [CommRing K] (h : ℕ) (l s : Fin h) :
    Bialgebra.comulAlgHom K (TauCeti.GeneralLinear.coordinateHopfAlgebra K h)
        ((TauCeti.GeneralLinear.genericMatrix K h)⁻¹ l s) =
      ∑ m : Fin h, (TauCeti.GeneralLinear.genericMatrix K h)⁻¹ m s ⊗ₜ[K]
        (TauCeti.GeneralLinear.genericMatrix K h)⁻¹ l m := by
  let H₀ := TauCeti.GeneralLinear.coordinateHopfAlgebra K h
  let U := TauCeti.GeneralLinear.genericMatrix K h; let Δ := Bialgebra.comulAlgHom K H₀
  have hdet := TauCeti.GeneralLinear.isUnit_det_genericMatrix K h
  let ιL : H₀ →ₐ[K] H₀ ⊗[K] H₀ := Algebra.TensorProduct.includeLeft
  let ιR : H₀ →ₐ[K] H₀ ⊗[K] H₀ := Algebra.TensorProduct.includeRight
  let V₁ := (U⁻¹).map ιL; let V₂ := (U⁻¹).map ιR
  have hV₁U₁ : V₁ * U.map ιL = 1 := by
    change ιL.toRingHom.mapMatrix U⁻¹ * ιL.toRingHom.mapMatrix U = 1
    rw [← map_mul, Matrix.nonsing_inv_mul U hdet, map_one]
  have hV₂U₂ : V₂ * U.map ιR = 1 := by
    change ιR.toRingHom.mapMatrix U⁻¹ * ιR.toRingHom.mapMatrix U = 1
    rw [← map_mul, Matrix.nonsing_inv_mul U hdet, map_one]
  have hΔUU : U.map Δ * (U⁻¹).map Δ = 1 := by
    change Δ.toRingHom.mapMatrix U * Δ.toRingHom.mapMatrix U⁻¹ = 1
    rw [← map_mul, Matrix.mul_nonsing_inv U hdet, map_one]
  have hinvΔ : (U⁻¹).map Δ = V₂ * V₁ := calc
    (U⁻¹).map Δ = ((V₂ * V₁) * (U.map ιL * U.map ιR)) * (U⁻¹).map Δ := by
        rw [Matrix.mul_assoc V₂ V₁, ← Matrix.mul_assoc V₁, hV₁U₁, Matrix.one_mul, hV₂U₂,
          Matrix.one_mul]
    _ = (V₂ * V₁) * (U.map Δ * (U⁻¹).map Δ) := by
        rw [← TauCeti.GeneralLinear.map_comul_genericMatrix K h, Matrix.mul_assoc]
    _ = V₂ * V₁ := by rw [hΔUU, Matrix.mul_one]
  simpa only [Matrix.map_apply, Matrix.mul_apply, V₂, V₁, ιL, ιR,
    Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one] using congr_fun (congr_fun hinvΔ l) s

/-- Right $\mathrm{GL}_h$-coaction $K$-algebra homomorphism on $B^K$. -/
noncomputable def baseBPolyCoactHom (K : Type*) [CommRing K] (p q h : ℕ) :
    BaseBPoly K p q h →ₐ[K]
      BaseBPoly K p q h ⊗[K] TauCeti.GeneralLinear.coordinateHopfAlgebra K h :=
  MvPolynomial.aeval (Sum.elim
    (fun il : Fin p × Fin h ↦
      ∑ m : Fin h, baseA il.1 m ⊗ₜ[K] TauCeti.GeneralLinear.genericMatrix K h m il.2)
    (fun jl : Fin q × Fin h ↦
      ∑ m : Fin h, baseB jl.1 m ⊗ₜ[K] (TauCeti.GeneralLinear.genericMatrix K h)⁻¹ jl.2 m))

lemma baseBPolyCoactHom_coassoc (K : Type*) [CommRing K] (p q h : ℕ) :
    (Algebra.TensorProduct.assoc K K K (BaseBPoly K p q h)
        (TauCeti.GeneralLinear.coordinateHopfAlgebra K h)
        (TauCeti.GeneralLinear.coordinateHopfAlgebra K h)).toAlgHom.comp
      ((Algebra.TensorProduct.map (baseBPolyCoactHom K p q h) (.id K _)).comp
        (baseBPolyCoactHom K p q h)) =
    (Algebra.TensorProduct.map (.id K (BaseBPoly K p q h))
        (Bialgebra.comulAlgHom K (TauCeti.GeneralLinear.coordinateHopfAlgebra K h))).comp
      (baseBPolyCoactHom K p q h) := by
  apply MvPolynomial.algHom_ext; rintro (⟨i, l⟩ | ⟨j, l⟩)
  · simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, baseBPolyCoactHom, MvPolynomial.aeval_X,
      Sum.elim_inl, map_sum, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, baseA_def,
      TensorProduct.sum_tmul, Algebra.TensorProduct.assoc_tmul]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hcomul := congr_fun (congr_fun (TauCeti.GeneralLinear.map_comul_genericMatrix K h) r) l
    simp only [Matrix.map_apply, Matrix.mul_apply, Algebra.TensorProduct.includeLeft_apply,
      Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
      mul_one] at hcomul
    rw [hcomul, TensorProduct.tmul_sum]
  · simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, baseBPolyCoactHom, MvPolynomial.aeval_X,
      Sum.elim_inr, map_sum, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, baseB_def,
      TensorProduct.sum_tmul, Algebra.TensorProduct.assoc_tmul]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [comul_genericMatrix_inv K h l r, TensorProduct.tmul_sum]

lemma baseBPolyCoactHom_counit (K : Type*) [CommRing K] (p q h : ℕ) :
    (Algebra.TensorProduct.map (.id K (BaseBPoly K p q h))
        (Bialgebra.counitAlgHom K (TauCeti.GeneralLinear.coordinateHopfAlgebra K h))).comp
      (baseBPolyCoactHom K p q h) =
    (Algebra.TensorProduct.rid K K (BaseBPoly K p q h)).symm.toAlgHom := by
  have hcU := TauCeti.GeneralLinear.map_counit_genericMatrix K h
  have hcV : ((TauCeti.GeneralLinear.genericMatrix K h)⁻¹).map
      (Bialgebra.counitAlgHom K (TauCeti.GeneralLinear.coordinateHopfAlgebra K h)) = 1 := by
    rw [TauCeti.GeneralLinear.map_inv_genericMatrix, hcU, inv_one]
  apply MvPolynomial.algHom_ext; rintro (⟨i, l⟩ | ⟨j, l⟩) <;>
    simp only [AlgHom.comp_apply, baseBPolyCoactHom, MvPolynomial.aeval_X, Sum.elim_inl,
      Sum.elim_inr, map_sum, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      AlgEquiv.coe_toAlgHom, Algebra.TensorProduct.rid_symm_apply]
  · rw [Fintype.sum_eq_single l fun m hm ↦ by
        have hml := congr_fun (congr_fun hcU m) l
        simp only [Matrix.map_apply, Matrix.one_apply, hm, ↓reduceIte] at hml
        rw [hml, TensorProduct.tmul_zero]]
    have hll := congr_fun (congr_fun hcU l) l
    simp only [Matrix.map_apply, Matrix.one_apply, ↓reduceIte] at hll
    rw [hll, baseA_def]
  · rw [Fintype.sum_eq_single l fun m hm ↦ by
        have hlm := congr_fun (congr_fun hcV l) m
        simp only [Matrix.map_apply, Matrix.one_apply, Ne.symm hm, ↓reduceIte] at hlm
        rw [hlm, TensorProduct.tmul_zero]]
    have hll := congr_fun (congr_fun hcV l) l
    simp only [Matrix.map_apply, Matrix.one_apply, ↓reduceIte] at hll
    rw [hll, baseB_def]

/-- Right `coordinateHopfAlgebra K h`-comodule algebra structure on `BaseBPoly K p q h`. -/
noncomputable scoped instance instComoduleAlgebraBaseBPoly (K : Type*) [CommRing K] (p q h : ℕ) :
    TauCeti.ComoduleAlgebra K (TauCeti.GeneralLinear.coordinateHopfAlgebra K h)
      (BaseBPoly K p q h) :=
  comoduleAlgebraOfAlgHom (baseBPolyCoactHom K p q h) (baseBPolyCoactHom_coassoc K p q h)
    (baseBPolyCoactHom_counit K p q h)

/-- Right `coordinateHopfAlgebra K h`-comodule structure on `BaseBPoly K p q h`. -/
noncomputable scoped instance instComoduleBaseBPoly (K : Type*) [CommRing K] (p q h : ℕ) :
    TauCeti.Comodule K (TauCeti.GeneralLinear.coordinateHopfAlgebra K h) (BaseBPoly K p q h) :=
  (instComoduleAlgebraBaseBPoly K p q h).toComodule

open scoped Papers.arxiv_2108_06864

theorem coactAlgHom_baseBPoly_eq (K : Type*) [CommRing K] (p q h : ℕ) :
    TauCeti.ComoduleAlgebra.coactAlgHom K (TauCeti.GeneralLinear.coordinateHopfAlgebra K h)
        (BaseBPoly K p q h) = baseBPolyCoactHom K p q h :=
  AlgHom.ext fun _ ↦ TauCeti.ComoduleAlgebra.coactAlgHom_apply _

@[simp, grind =] theorem baseBPolyCoactHom_baseA (K : Type*) [CommRing K] {p q h : ℕ}
    (i : Fin p) (l : Fin h) : baseBPolyCoactHom K p q h (baseA (K := K) (q := q) i l) =
      ∑ m : Fin h, baseA i m ⊗ₜ[K] TauCeti.GeneralLinear.genericMatrix K h m l := by
  simp [baseBPolyCoactHom, baseA_def]

@[simp, grind =] theorem baseBPolyCoactHom_baseB (K : Type*) [CommRing K] {p q h : ℕ}
    (j : Fin q) (l : Fin h) : baseBPolyCoactHom K p q h (baseB (K := K) (p := p) j l) =
      ∑ m : Fin h, baseB j m ⊗ₜ[K] (TauCeti.GeneralLinear.genericMatrix K h)⁻¹ l m := by
  simp [baseBPolyCoactHom, baseB_def]

@[simp, grind =] theorem coact_baseA (K : Type*) [CommRing K] {p q h : ℕ} (i : Fin p)
    (l : Fin h) : TauCeti.Comodule.coact (R := K)
        (C := TauCeti.GeneralLinear.coordinateHopfAlgebra K h) (baseA (K := K) (q := q) i l) =
      ∑ m : Fin h, baseA i m ⊗ₜ[K] TauCeti.GeneralLinear.genericMatrix K h m l := by
  rw [← TauCeti.ComoduleAlgebra.coactAlgHom_apply, coactAlgHom_baseBPoly_eq]; simp

@[simp, grind =] theorem coact_baseB (K : Type*) [CommRing K] {p q h : ℕ} (j : Fin q)
    (l : Fin h) : TauCeti.Comodule.coact (R := K)
        (C := TauCeti.GeneralLinear.coordinateHopfAlgebra K h) (baseB (K := K) (p := p) j l) =
      ∑ m : Fin h, baseB j m ⊗ₜ[K] (TauCeti.GeneralLinear.genericMatrix K h)⁻¹ l m := by
  rw [← TauCeti.ComoduleAlgebra.coactAlgHom_apply, coactAlgHom_baseBPoly_eq]; simp

/-- Every bilinear contraction $X^{(0)}_{ij}$ is coinvariant under $\mathrm{GL}_h$. -/
theorem baseX_mem_coinvariants (K : Type*) [CommRing K] {p q : ℕ} (h : ℕ)
    (i : Fin p) (j : Fin q) :
    baseX h i j ∈ TauCeti.ComoduleAlgebra.coinvariants K
      (TauCeti.GeneralLinear.coordinateHopfAlgebra K h) (BaseBPoly K p q h) := by
  rw [TauCeti.ComoduleAlgebra.mem_coinvariants, ← TauCeti.ComoduleAlgebra.coactAlgHom_apply,
    baseX_def, map_sum]
  let U := TauCeti.GeneralLinear.genericMatrix K h
  have hUU := Matrix.mul_nonsing_inv U (TauCeti.GeneralLinear.isUnit_det_genericMatrix K h)
  have hexp : ∀ l : Fin h, TauCeti.ComoduleAlgebra.coactAlgHom K _ (BaseBPoly K p q h)
        (baseA i l * baseB j l) =
      ∑ m : Fin h, ∑ r : Fin h, (baseA i m * baseB j r) ⊗ₜ[K] (U m l * (U⁻¹) l r) := fun l ↦ by
    rw [map_mul, TauCeti.ComoduleAlgebra.coactAlgHom_apply,
      TauCeti.ComoduleAlgebra.coactAlgHom_apply, coact_baseA, coact_baseB, Finset.sum_mul]
    exact Finset.sum_congr rfl fun m _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦
        Algebra.TensorProduct.tmul_mul_tmul _ _ _ _
  simp_rw [hexp]; rw [Finset.sum_comm]; conv_lhs => arg 2; ext m; rw [Finset.sum_comm]
  have hsum : ∀ m r : Fin h, (∑ l : Fin h, U m l * (U⁻¹) l r) = if m = r then 1 else 0 :=
    fun m r ↦ by simpa [Matrix.mul_apply, Matrix.one_apply] using congr_fun (congr_fun hUU m) r
  simp_rw [← TensorProduct.tmul_sum, hsum]; rw [TensorProduct.sum_tmul]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Fintype.sum_eq_single m (fun r hr ↦ by simp [Ne.symm hr])]; simp

/-- The image subalgebra $C^K = K[X^{(0)}_{ij}]$ lies inside the $\mathrm{GL}_h$-coinvariants. -/
theorem baseCSubalgebra_le_coinvariants (K : Type*) [CommRing K] (p q h : ℕ) :
    baseCSubalgebra K p q h ≤ TauCeti.ComoduleAlgebra.coinvariants K
      (TauCeti.GeneralLinear.coordinateHopfAlgebra K h) (BaseBPoly K p q h) := by
  rw [baseCSubalgebra_def, TauCeti.ComoduleAlgebra.range_le_coinvariants_iff]
  apply MvPolynomial.algHom_ext; rintro ⟨i, j⟩
  simp only [AlgHom.comp_apply, baseQHom_X, Algebra.TensorProduct.includeLeft_apply,
    TauCeti.ComoduleAlgebra.coactAlgHom_apply]
  exact (TauCeti.ComoduleAlgebra.mem_coinvariants).mp (baseX_mem_coinvariants K h i j)

/-- Transport a right $H$-comodule algebra coaction across a $K$-algebra isomorphism. -/
noncomputable def coactAlgHomOfAlgEquiv {K H A B : Type*} [CommRing K] [CommRing H]
    [Bialgebra K H] [CommRing A] [Algebra K A] [TauCeti.ComoduleAlgebra K H A]
    [CommRing B] [Algebra K B] (e : A ≃ₐ[K] B) : B →ₐ[K] B ⊗[K] H :=
  (Algebra.TensorProduct.map e.toAlgHom (.id K H)).comp
    ((TauCeti.ComoduleAlgebra.coactAlgHom K H A).comp e.symm.toAlgHom)

lemma coactAlgHomOfAlgEquiv_coassoc {K H A B : Type*} [CommRing K] [CommRing H]
    [Bialgebra K H] [CommRing A] [Algebra K A] [TauCeti.ComoduleAlgebra K H A]
    [CommRing B] [Algebra K B] (e : A ≃ₐ[K] B) :
    (Algebra.TensorProduct.assoc K K K B H H).toAlgHom.comp
      ((Algebra.TensorProduct.map (coactAlgHomOfAlgEquiv (H := H) e) (.id K H)).comp
        (coactAlgHomOfAlgEquiv (H := H) e)) =
    (Algebra.TensorProduct.map (.id K B) (Bialgebra.comulAlgHom K H)).comp
      (coactAlgHomOfAlgEquiv (H := H) e) := by
  let M₁ := Algebra.TensorProduct.map e.toAlgHom (.id K H)
  let M₂ := Algebra.TensorProduct.map e.toAlgHom (.id K (H ⊗[K] H))
  have hassoc : (Algebra.TensorProduct.assoc K K K B H H).toAlgHom.comp
      (Algebra.TensorProduct.map M₁ (.id K H)) =
      M₂.comp (Algebra.TensorProduct.assoc K K K A H H).toAlgHom := by
    apply Algebra.TensorProduct.ext
    · apply Algebra.TensorProduct.ext <;> apply AlgHom.ext <;> intro x <;> simp [M₁, M₂]
    · apply AlgHom.ext; intro x; simp [M₁, M₂, Algebra.TensorProduct.one_def]
  have hcomul : M₂.comp (Algebra.TensorProduct.map (.id K A) (Bialgebra.comulAlgHom K H)) =
      (Algebra.TensorProduct.map (.id K B) (Bialgebra.comulAlgHom K H)).comp M₁ := by
    apply Algebra.TensorProduct.ext <;> apply AlgHom.ext <;> intro x <;> simp [M₁, M₂]
  have hmap : (Algebra.TensorProduct.map (coactAlgHomOfAlgEquiv (H := H) e) (.id K H)).comp M₁ =
      (Algebra.TensorProduct.map M₁ (.id K H)).comp
        (Algebra.TensorProduct.map (TauCeti.ComoduleAlgebra.coactAlgHom K H A) (.id K H)) := by
    apply Algebra.TensorProduct.ext <;> apply AlgHom.ext <;> intro x <;>
      simp [coactAlgHomOfAlgEquiv, M₁]
  apply AlgHom.ext; intro b
  calc (Algebra.TensorProduct.assoc K K K B H H)
        ((Algebra.TensorProduct.map (coactAlgHomOfAlgEquiv (H := H) e) (.id K H))
          (coactAlgHomOfAlgEquiv (H := H) e b))
      = (Algebra.TensorProduct.assoc K K K B H H) ((Algebra.TensorProduct.map M₁ (.id K H))
          ((Algebra.TensorProduct.map (TauCeti.ComoduleAlgebra.coactAlgHom K H A) (.id K H))
            (TauCeti.ComoduleAlgebra.coactAlgHom K H A (e.symm b)))) := by
          congr 1; exact DFunLike.congr_fun hmap _
    _ = M₂ ((Algebra.TensorProduct.assoc K K K A H H)
          ((Algebra.TensorProduct.map (TauCeti.ComoduleAlgebra.coactAlgHom K H A) (.id K H))
            (TauCeti.ComoduleAlgebra.coactAlgHom K H A (e.symm b)))) :=
          DFunLike.congr_fun hassoc _
    _ = M₂ ((Algebra.TensorProduct.map (.id K A) (Bialgebra.comulAlgHom K H))
          (TauCeti.ComoduleAlgebra.coactAlgHom K H A (e.symm b))) := by
          congr 1; exact DFunLike.congr_fun
            (Algebra.ArcAlgebra.comoduleAlgebra_coactAlgHom_coassoc K H A) (e.symm b)
    _ = _ := DFunLike.congr_fun hcomul _

lemma coactAlgHomOfAlgEquiv_counit {K H A B : Type*} [CommRing K] [CommRing H]
    [Bialgebra K H] [CommRing A] [Algebra K A] [TauCeti.ComoduleAlgebra K H A]
    [CommRing B] [Algebra K B] (e : A ≃ₐ[K] B) :
    (Algebra.TensorProduct.map (.id K B) (Bialgebra.counitAlgHom K H)).comp
      (coactAlgHomOfAlgEquiv (H := H) e) =
    (Algebra.TensorProduct.rid K K B).symm.toAlgHom := by
  have hcomm : (Algebra.TensorProduct.map (.id K B) (Bialgebra.counitAlgHom K H)).comp
      (Algebra.TensorProduct.map e.toAlgHom (.id K H)) =
      (Algebra.TensorProduct.map e.toAlgHom (.id K K)).comp
        (Algebra.TensorProduct.map (.id K A) (Bialgebra.counitAlgHom K H)) := by
    apply Algebra.TensorProduct.ext <;> apply AlgHom.ext <;> intro x <;> simp
  apply AlgHom.ext; intro b
  rw [AlgHom.comp_apply, coactAlgHomOfAlgEquiv, AlgHom.comp_apply, AlgHom.comp_apply,
    ← AlgHom.comp_apply (Algebra.TensorProduct.map (.id K B) _), hcomm, AlgHom.comp_apply,
    ← AlgHom.comp_apply (Algebra.TensorProduct.map (.id K A) _),
    Algebra.ArcAlgebra.comoduleAlgebra_lTensor_counit_coactAlgHom K H A]; simp

/-- Transport a right $H$-comodule algebra structure across a $K$-algebra isomorphism. -/
@[instance_reducible]
noncomputable def comoduleAlgebraOfAlgEquiv {K H A B : Type*} [CommRing K] [CommRing H]
    [Bialgebra K H] [CommRing A] [Algebra K A] [TauCeti.ComoduleAlgebra K H A]
    [CommRing B] [Algebra K B] (e : A ≃ₐ[K] B) : TauCeti.ComoduleAlgebra K H B :=
  comoduleAlgebraOfAlgHom (coactAlgHomOfAlgEquiv e) (coactAlgHomOfAlgEquiv_coassoc e)
    (coactAlgHomOfAlgEquiv_counit e)

/-- Right `ArcGLHopf K h`-comodule algebra structure on `ArcBPoly K p q h`. -/
noncomputable scoped instance instComoduleAlgebraArcBPoly (K : Type*) [CommRing K] (p q h : ℕ) :
    TauCeti.ComoduleAlgebra K (ArcGLHopf K h) (ArcBPoly K p q h) :=
  comoduleAlgebraOfAlgEquiv (arcAlgebraBaseBPolyEquiv K p q h)

/-- Right `ArcGLHopf K h`-comodule structure on `ArcBPoly K p q h`. -/
noncomputable scoped instance instComoduleArcBPoly (K : Type*) [CommRing K] (p q h : ℕ) :
    TauCeti.Comodule K (ArcGLHopf K h) (ArcBPoly K p q h) :=
  (instComoduleAlgebraArcBPoly K p q h).toComodule

theorem coactAlgHom_arcBPoly_eq (K : Type*) [CommRing K] (p q h : ℕ) :
    TauCeti.ComoduleAlgebra.coactAlgHom K (ArcGLHopf K h) (ArcBPoly K p q h) =
      (Algebra.TensorProduct.map (arcAlgebraBaseBPolyEquiv K p q h).toAlgHom
          (.id K (ArcGLHopf K h))).comp
        ((Algebra.ArcAlgebra.coactAlgHom K
            (TauCeti.GeneralLinear.coordinateHopfAlgebra K h) (BaseBPoly K p q h)).comp
          (arcAlgebraBaseBPolyEquiv K p q h).symm.toAlgHom) := by
  have h1 : TauCeti.ComoduleAlgebra.coactAlgHom K (ArcGLHopf K h) (ArcBPoly K p q h) =
      coactAlgHomOfAlgEquiv (arcAlgebraBaseBPolyEquiv K p q h) :=
    AlgHom.ext fun _ ↦ TauCeti.ComoduleAlgebra.coactAlgHom_apply _
  rw [h1, coactAlgHomOfAlgEquiv, Algebra.ArcAlgebra.comoduleAlgebra_coactAlgHom_eq]

private lemma arcGen_sum_fin {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]
    (k : ℕ) {h : ℕ} (s : Finset (Fin h)) (F : Fin h → A) :
    Algebra.ArcAlgebra.arcGen K A k (∑ m ∈ s, F m) =
      ∑ m ∈ s, Algebra.ArcAlgebra.arcGen K A k (F m) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih => rw [Finset.sum_cons, Algebra.ArcAlgebra.arcGen_add, ih, Finset.sum_cons]

@[simp, grind =] theorem coact_arcA (K : Type*) [CommRing K] {p q h : ℕ}
    (i : Fin p) (l : Fin h) (k : ℕ) :
    TauCeti.Comodule.coact (R := K) (C := ArcGLHopf K h) (arcA (R := K) (q := q) i l k) =
      ∑ m : Fin h, ∑ uv ∈ Finset.antidiagonal k, arcA i m uv.1 ⊗ₜ[K]
        Algebra.ArcAlgebra.arcGen K (TauCeti.GeneralLinear.coordinateHopfAlgebra K h) uv.2
          (TauCeti.GeneralLinear.genericMatrix K h m l) := by
  rw [← TauCeti.ComoduleAlgebra.coactAlgHom_apply, coactAlgHom_arcBPoly_eq]
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, arcAlgebraBaseBPolyEquiv_symm_arcA,
    Algebra.ArcAlgebra.coactAlgHom_def, Algebra.ArcAlgebra.map_arcGen,
    TauCeti.ComoduleAlgebra.coactAlgHom_apply, coact_baseA, arcGen_sum_fin, map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Algebra.ArcAlgebra.tensorProductEquiv_arcGen_tmul, map_sum]
  exact Finset.sum_congr rfl fun uv _ ↦ by simp

@[simp, grind =] theorem coact_arcB (K : Type*) [CommRing K] {p q h : ℕ}
    (j : Fin q) (l : Fin h) (k : ℕ) :
    TauCeti.Comodule.coact (R := K) (C := ArcGLHopf K h) (arcB (R := K) (p := p) j l k) =
      ∑ m : Fin h, ∑ uv ∈ Finset.antidiagonal k, arcB j m uv.1 ⊗ₜ[K]
        Algebra.ArcAlgebra.arcGen K (TauCeti.GeneralLinear.coordinateHopfAlgebra K h) uv.2
          ((TauCeti.GeneralLinear.genericMatrix K h)⁻¹ l m) := by
  rw [← TauCeti.ComoduleAlgebra.coactAlgHom_apply, coactAlgHom_arcBPoly_eq]
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, arcAlgebraBaseBPolyEquiv_symm_arcB,
    Algebra.ArcAlgebra.coactAlgHom_def, Algebra.ArcAlgebra.map_arcGen,
    TauCeti.ComoduleAlgebra.coactAlgHom_apply, coact_baseB, arcGen_sum_fin, map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Algebra.ArcAlgebra.tensorProductEquiv_arcGen_tmul, map_sum]
  exact Finset.sum_congr rfl fun uv _ ↦ by simp

theorem mem_coinvariants_of_algEquiv {K H A B : Type*} [CommRing K] [CommRing H] [Bialgebra K H]
    [CommRing A] [Algebra K A] [TauCeti.ComoduleAlgebra K H A]
    [CommRing B] [Algebra K B] (e : A ≃ₐ[K] B) (b : B) :
    let : TauCeti.ComoduleAlgebra K H B := comoduleAlgebraOfAlgEquiv e
    b ∈ TauCeti.ComoduleAlgebra.coinvariants K H B ↔
      e.symm b ∈ TauCeti.ComoduleAlgebra.coinvariants K H A := by
  dsimp only; let _ : TauCeti.ComoduleAlgebra K H B := comoduleAlgebraOfAlgEquiv e
  rw [TauCeti.ComoduleAlgebra.mem_coinvariants, TauCeti.ComoduleAlgebra.mem_coinvariants,
    ← TauCeti.ComoduleAlgebra.coactAlgHom_apply, ← TauCeti.ComoduleAlgebra.coactAlgHom_apply]
  have h1 : TauCeti.ComoduleAlgebra.coactAlgHom K H B = coactAlgHomOfAlgEquiv e :=
    AlgHom.ext fun _ ↦ TauCeti.ComoduleAlgebra.coactAlgHom_apply _
  rw [h1, coactAlgHomOfAlgEquiv]
  let eT : A ⊗[K] H ≃ₐ[K] B ⊗[K] H := Algebra.TensorProduct.congr e AlgEquiv.refl
  have hmap : ∀ z, Algebra.TensorProduct.map e.toAlgHom (.id K H) z = eT z := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul a c => rfl | add u v hu hv => simp [map_add, hu, hv]
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, hmap]
  rw [show b ⊗ₜ[K] (1 : H) = eT (e.symm b ⊗ₜ[K] 1) by simp [eT], eT.injective.eq_iff]

theorem mem_coinvariants_arcBPoly_iff (K : Type*) [CommRing K] {p q h : ℕ}
    (f : ArcBPoly K p q h) :
    f ∈ TauCeti.ComoduleAlgebra.coinvariants K (ArcGLHopf K h) (ArcBPoly K p q h) ↔
      (arcAlgebraBaseBPolyEquiv K p q h).symm f ∈
        TauCeti.ComoduleAlgebra.coinvariants K (ArcGLHopf K h)
          (Algebra.ArcAlgebra K (BaseBPoly K p q h)) :=
  mem_coinvariants_of_algEquiv (arcAlgebraBaseBPolyEquiv K p q h) f

/-- $\mathfrak{C}^K = Q_h^K(\mathfrak{R}_h^K)$ lies in $J_\infty(\mathrm{GL}_h)$-coinvariants. -/
theorem arcCSubalgebra_le_coinvariants (K : Type*) [CommRing K] (p q h : ℕ) :
    arcCSubalgebra K p q h ≤
      TauCeti.ComoduleAlgebra.coinvariants K (ArcGLHopf K h) (ArcBPoly K p q h) := by
  rintro _ ⟨x, rfl⟩; obtain ⟨F, rfl⟩ := Ideal.Quotient.mk_surjective x
  change qHom K p q h (Ideal.Quotient.mk _ F) ∈ _; rw [qHom_mk, mem_coinvariants_arcBPoly_iff]
  have hcomm := DFunLike.congr_fun (arcAlgebraBaseBPolyEquiv_comp_map_baseQHom K p q h)
    ((arcAlgebraBaseMatPolyEquiv K p q).symm F)
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.apply_symm_apply] at hcomm
  rw [← hcomm, AlgEquiv.symm_apply_apply]
  let p₀ : BaseMatPoly K p q →ₐ[K]
      TauCeti.ComoduleAlgebra.coinvariants K
        (TauCeti.GeneralLinear.coordinateHopfAlgebra K h) (BaseBPoly K p q h) :=
    (baseQHom K p q h).codRestrict _ fun P ↦ baseCSubalgebra_le_coinvariants K p q h ⟨P, rfl⟩
  have hfac : baseQHom K p q h =
      (TauCeti.ComoduleAlgebra.coinvariants K _ (BaseBPoly K p q h)).val.comp p₀ := rfl
  rw [hfac, Algebra.ArcAlgebra.map_comp]
  exact Algebra.ArcAlgebra.map_coinvariants_val_range_le K _ _ ⟨Algebra.ArcAlgebra.map p₀ _, rfl⟩

/-! #### Concrete abstract-group actions and Zariski-density comparison -/

/-- Endomorphism of a right $H$-comodule algebra $A$ induced by a $K$-point
$\varphi \in \mathrm{Hom}_{\mathrm{Alg}_K}(H, K)$. -/
noncomputable def comodulePointEnd {K H A : Type*} [CommRing K] [CommRing H]
    [Bialgebra K H] [CommRing A] [Algebra K A] [TauCeti.ComoduleAlgebra K H A]
    (φ : WithConv (H →ₐ[K] K)) : A →ₐ[K] A :=
  (Algebra.TensorProduct.lift (.id K A) ((Algebra.ofId K A).comp φ.ofConv)
    (fun _ _ ↦ Commute.all _ _)).comp (TauCeti.ComoduleAlgebra.coactAlgHom K H A)

/-- The counit $1 \in \mathrm{WithConv}(H \to_K K)$ acts as the identity on $A$. -/
theorem comodulePointEnd_one {K H A : Type*} [CommRing K] [CommRing H] [Bialgebra K H]
    [CommRing A] [Algebra K A] [TauCeti.ComoduleAlgebra K H A] :
    comodulePointEnd (1 : WithConv (H →ₐ[K] K)) = AlgHom.id K A := by
  have hlift : Algebra.TensorProduct.lift (.id K A)
      ((Algebra.ofId K A).comp (Bialgebra.counitAlgHom K H)) (fun _ _ ↦ Commute.all _ _) =
      (Algebra.TensorProduct.rid K K A).toAlgHom.comp
        (Algebra.TensorProduct.map (.id K A) (Bialgebra.counitAlgHom K H)) := by
    apply Algebra.TensorProduct.ext <;> apply AlgHom.ext <;> intro x <;>
      simp [Algebra.algebraMap_eq_smul_one]
  change (Algebra.TensorProduct.lift (.id K A)
      ((Algebra.ofId K A).comp (Bialgebra.counitAlgHom K H)) _).comp _ = AlgHom.id K A
  rw [hlift, AlgHom.comp_assoc, Algebra.ArcAlgebra.comoduleAlgebra_lTensor_counit_coactAlgHom]
  ext a; simp

/-- Convolution multiplication of $K$-points corresponds to composition of `comodulePointEnd`. -/
theorem comodulePointEnd_mul {K H A : Type*} [CommRing K] [CommRing H] [Bialgebra K H]
    [CommRing A] [Algebra K A] [TauCeti.ComoduleAlgebra K H A]
    (φ₁ φ₂ : WithConv (H →ₐ[K] K)) :
    comodulePointEnd (A := A) (φ₁ * φ₂) = (comodulePointEnd φ₁).comp (comodulePointEnd φ₂) := by
  have hmul : (φ₁ * φ₂).ofConv =
      (Algebra.TensorProduct.lift φ₁.ofConv φ₂.ofConv (fun _ _ ↦ Commute.all _ _)).comp
        (Bialgebra.comulAlgHom K H) := AlgHom.ext fun h ↦ AlgHom.convMul_apply φ₁ φ₂ h
  let L₁₂ : A ⊗[K] (H ⊗[K] H) →ₐ[K] A := Algebra.TensorProduct.lift (.id K A)
    ((Algebra.ofId K A).comp (Algebra.TensorProduct.lift φ₁.ofConv φ₂.ofConv
      (fun _ _ ↦ Commute.all _ _))) (fun _ _ ↦ Commute.all _ _)
  have hL : Algebra.TensorProduct.lift (.id K A) ((Algebra.ofId K A).comp (φ₁ * φ₂).ofConv)
      (fun _ _ ↦ Commute.all _ _) =
      L₁₂.comp (Algebra.TensorProduct.map (.id K A) (Bialgebra.comulAlgHom K H)) := by
    apply Algebra.TensorProduct.ext <;> apply AlgHom.ext <;> intro x <;> simp [L₁₂, hmul]
  have hstep : (comodulePointEnd φ₁).comp
      (Algebra.TensorProduct.lift (.id K A) ((Algebra.ofId K A).comp φ₂.ofConv)
        (fun _ _ ↦ Commute.all _ _)) =
      L₁₂.comp ((Algebra.TensorProduct.assoc K K K A H H).toAlgHom.comp
        (Algebra.TensorProduct.map (TauCeti.ComoduleAlgebra.coactAlgHom K H A) (.id K H))) := by
    apply Algebra.TensorProduct.ext
    · apply AlgHom.ext; intro a
      simp only [AlgHom.comp_apply, Algebra.TensorProduct.includeLeft_apply,
        Algebra.TensorProduct.lift_tmul, AlgHom.id_apply, map_one, mul_one,
        Algebra.TensorProduct.map_tmul, AlgEquiv.coe_toAlgHom, comodulePointEnd, L₁₂]
      generalize TauCeti.ComoduleAlgebra.coactAlgHom K H A a = z
      induction z using TensorProduct.inductionOn with
      | tmul a₀ h₀ => simp | add u v hu hv => simp [map_add, TensorProduct.add_tmul, hu, hv]
    · apply AlgHom.ext; intro h
      simp [comodulePointEnd, L₁₂, Algebra.TensorProduct.one_def, Algebra.algebraMap_eq_smul_one]
  calc comodulePointEnd (A := A) (φ₁ * φ₂)
      = L₁₂.comp ((Algebra.TensorProduct.map (.id K A) (Bialgebra.comulAlgHom K H)).comp
          (TauCeti.ComoduleAlgebra.coactAlgHom K H A)) := by
          rw [comodulePointEnd, hL, AlgHom.comp_assoc]
    _ = L₁₂.comp ((Algebra.TensorProduct.assoc K K K A H H).toAlgHom.comp
          ((Algebra.TensorProduct.map (TauCeti.ComoduleAlgebra.coactAlgHom K H A) (.id K H)).comp
            (TauCeti.ComoduleAlgebra.coactAlgHom K H A))) := by
          rw [← Algebra.ArcAlgebra.comoduleAlgebra_coactAlgHom_coassoc]
    _ = (comodulePointEnd φ₁).comp (comodulePointEnd φ₂) := by
          rw [← AlgHom.comp_assoc _ _ (TauCeti.ComoduleAlgebra.coactAlgHom K H A),
            ← AlgHom.comp_assoc L₁₂, ← hstep]; rfl

/-- Group homomorphism $G \to \mathrm{Aut}_{K\text{-Alg}}(A)$ induced by $G \to^*
\mathrm{WithConv}(H \to_K K)$. -/
noncomputable def comoduleGroupActHom {K H A G : Type*} [CommRing K] [CommRing H]
    [Bialgebra K H] [CommRing A] [Algebra K A] [TauCeti.ComoduleAlgebra K H A] [Group G]
    (γ : G →* WithConv (H →ₐ[K] K)) : G →* (A ≃ₐ[K] A) where
  toFun g := AlgEquiv.ofAlgHom (comodulePointEnd (γ g)) (comodulePointEnd (γ g⁻¹))
    (by rw [← comodulePointEnd_mul, ← map_mul, mul_inv_cancel, map_one, comodulePointEnd_one])
    (by rw [← comodulePointEnd_mul, ← map_mul, inv_mul_cancel, map_one, comodulePointEnd_one])
  map_one' := by ext a; simp [map_one, comodulePointEnd_one]
  map_mul' g₁ g₂ := by ext a; simp [map_mul, comodulePointEnd_mul]

/-- Group homomorphism $\mathrm{GL}_h(K) \to \mathrm{Aut}_{K\text{-Alg}}(B^K)$. -/
noncomputable def glBaseActHom (K : Type*) [CommRing K] (p q h : ℕ) :
    Matrix.GeneralLinearGroup (Fin h) K →* (BaseBPoly K p q h ≃ₐ[K] BaseBPoly K p q h) :=
  comoduleGroupActHom
    (TauCeti.GeneralLinear.pointsMulEquiv (R := K) (A := K) h).symm.toMonoidHom

/-- Concrete $K$-algebra automorphism of $B^K$ induced by $g \in \mathrm{GL}_h(K)$. -/
noncomputable def glBaseAct {K : Type*} [CommRing K] {p q h : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin h) K) : BaseBPoly K p q h ≃ₐ[K] BaseBPoly K p q h :=
  glBaseActHom K p q h g

theorem glBaseAct_def {K : Type*} [CommRing K] {p q h : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin h) K) :
    glBaseAct (p := p) (q := q) g = glBaseActHom K p q h g := by rfl

/-- Evaluation of `glBaseAct` coincides with `comodulePointEnd`. -/
theorem glBaseAct_apply_eq_comodulePointEnd {K : Type*} [CommRing K] {p q h : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin h) K) (f : BaseBPoly K p q h) :
    glBaseAct g f =
      comodulePointEnd ((TauCeti.GeneralLinear.pointsMulEquiv (R := K) (A := K) h).symm g) f := by
  change comodulePointEnd _ f = _; rfl

/-- `MulAction` of $\mathrm{GL}_h(K)$ on $B^K$ via `glBaseAct`. -/
noncomputable scoped instance instMulActionGLBaseBPoly (K : Type*) [CommRing K] (p q h : ℕ) :
    MulAction (Matrix.GeneralLinearGroup (Fin h) K) (BaseBPoly K p q h) where
  smul g f := glBaseAct g f
  one_smul f := by change glBaseActHom K p q h 1 f = f; rw [map_one]; rfl
  mul_smul g₁ g₂ f := by
    change glBaseActHom K p q h (g₁ * g₂) f = glBaseActHom K p q h g₁ (glBaseActHom K p q h g₂ f)
    rw [map_mul]; rfl

@[simp, grind =] theorem glBaseAct_baseA {K : Type*} [CommRing K] {p q h : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin h) K) (i : Fin p) (l : Fin h) :
    glBaseAct g (baseA (K := K) (q := q) i l) = ∑ m : Fin h, g.1 m l • baseA i m := by
  change comodulePointEnd ((TauCeti.GeneralLinear.pointsMulEquiv (R := K) (A := K) h).symm g)
    (baseA i l) = _
  rw [comodulePointEnd, AlgHom.comp_apply, TauCeti.ComoduleAlgebra.coactAlgHom_apply,
    coact_baseA, map_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Algebra.TensorProduct.lift_tmul, AlgHom.id_apply, AlgHom.comp_apply, Algebra.ofId_apply,
    TauCeti.GeneralLinear.pointsMulEquiv_symm_apply, TauCeti.GeneralLinear.genericMatrix_apply,
    TauCeti.GeneralLinear.generalLinearToPoint_apply, Algebra.smul_def, mul_comm]

@[simp, grind =] theorem glBaseAct_baseB {K : Type*} [CommRing K] {p q h : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin h) K) (j : Fin q) (l : Fin h) :
    glBaseAct g (baseB (K := K) (p := p) j l) = ∑ m : Fin h, (g⁻¹).1 l m • baseB j m := by
  change comodulePointEnd ((TauCeti.GeneralLinear.pointsMulEquiv (R := K) (A := K) h).symm g)
    (baseB j l) = _
  rw [comodulePointEnd, AlgHom.comp_apply, TauCeti.ComoduleAlgebra.coactAlgHom_apply,
    coact_baseB, map_sum]
  let φ := ((TauCeti.GeneralLinear.pointsMulEquiv (R := K) (A := K) h).symm g).ofConv
  have hInv : ((TauCeti.GeneralLinear.genericMatrix K h)⁻¹).map φ = (g⁻¹).1 := by
    rw [TauCeti.GeneralLinear.map_inv_genericMatrix K h φ, show (TauCeti.GeneralLinear.genericMatrix
      K h).map φ = g.1 from by ext r s; simp [φ, TauCeti.GeneralLinear.pointsMulEquiv_symm_apply,
      TauCeti.GeneralLinear.genericMatrix_apply], Matrix.GeneralLinearGroup.coe_inv]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hlm := congr_fun (congr_fun hInv l) m; simp only [Matrix.map_apply] at hlm
  rw [Algebra.TensorProduct.lift_tmul, AlgHom.id_apply, AlgHom.comp_apply, Algebra.ofId_apply]
  change baseB j m * algebraMap K _ (φ ((TauCeti.GeneralLinear.genericMatrix K h)⁻¹ l m)) = _
  rw [hlm, Algebra.smul_def, mul_comm]

/-- Canonical group isomorphism `WithConv (ArcGLHopf K h →ₐ[K] A) ≃* GL_h(A⟦t⟧)`. -/
noncomputable def arcGLPointsMulEquiv (K : Type*) [CommRing K] (h : ℕ) (A : Type*) [CommRing A]
    [Algebra K A] :
    WithConv (ArcGLHopf K h →ₐ[K] A) ≃* Matrix.GeneralLinearGroup (Fin h) (PowerSeries A) :=
  (Algebra.ArcAlgebra.pointsMulEquiv K
    (TauCeti.GeneralLinear.coordinateHopfAlgebra K h) A).trans
    (TauCeti.GeneralLinear.pointsMulEquiv (R := K) (A := PowerSeries A) h)

/-- Group homomorphism $\mathrm{GL}_h(K\llbracket t \rrbracket) \to
\mathrm{Aut}_{K\text{-Alg}}(\mathfrak{B}^K)$. -/
noncomputable def glArcActHom (K : Type*) [CommRing K] (p q h : ℕ) :
    Matrix.GeneralLinearGroup (Fin h) (PowerSeries K) →*
      (ArcBPoly K p q h ≃ₐ[K] ArcBPoly K p q h) :=
  comoduleGroupActHom (arcGLPointsMulEquiv K h K).symm.toMonoidHom

/-- Concrete $K$-algebra automorphism of $\mathfrak{B}^K$ induced by
$g \in \mathrm{GL}_h(K\llbracket t \rrbracket)$. -/
noncomputable def glArcAct {K : Type*} [CommRing K] {p q h : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin h) (PowerSeries K)) :
    ArcBPoly K p q h ≃ₐ[K] ArcBPoly K p q h := glArcActHom K p q h g

theorem glArcAct_def {K : Type*} [CommRing K] {p q h : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin h) (PowerSeries K)) :
    glArcAct (p := p) (q := q) g = glArcActHom K p q h g := by rfl

/-- Evaluation of `glArcAct` coincides with `comodulePointEnd`. -/
theorem glArcAct_apply_eq_comodulePointEnd {K : Type*} [CommRing K] {p q h : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin h) (PowerSeries K)) (f : ArcBPoly K p q h) :
    glArcAct g f = comodulePointEnd ((arcGLPointsMulEquiv K h K).symm g) f := by
  change comodulePointEnd _ f = _; rfl

/-- `MulAction` of $\mathrm{GL}_h(K\llbracket t \rrbracket)$ on $\mathfrak{B}^K$ via `glArcAct`. -/
noncomputable scoped instance instMulActionGLArcBPoly (K : Type*) [CommRing K] (p q h : ℕ) :
    MulAction (Matrix.GeneralLinearGroup (Fin h) (PowerSeries K)) (ArcBPoly K p q h) where
  smul g f := glArcAct g f
  one_smul f := by change glArcActHom K p q h 1 f = f; rw [map_one]; rfl
  mul_smul g₁ g₂ f := by
    change glArcActHom K p q h (g₁ * g₂) f = glArcActHom K p q h g₁ (glArcActHom K p q h g₂ f)
    rw [map_mul]; rfl

@[simp, grind =] theorem glArcAct_arcA {K : Type*} [CommRing K] {p q h : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin h) (PowerSeries K)) (i : Fin p) (l : Fin h) (k : ℕ) :
    glArcAct g (arcA (R := K) (q := q) i l k) =
      ∑ m : Fin h, ∑ uv ∈ Finset.antidiagonal k,
        PowerSeries.coeff uv.2 (g.1 m l) • arcA i m uv.1 := by
  change comodulePointEnd ((arcGLPointsMulEquiv K h K).symm g) (arcA i l k) = _
  rw [comodulePointEnd, AlgHom.comp_apply, TauCeti.ComoduleAlgebra.coactAlgHom_apply,
    coact_arcA, map_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_; rw [map_sum]
  refine Finset.sum_congr rfl fun uv _ ↦ ?_
  rw [Algebra.TensorProduct.lift_tmul, AlgHom.id_apply, AlgHom.comp_apply, Algebra.ofId_apply,
    arcGLPointsMulEquiv, MulEquiv.symm_trans_apply,
    TauCeti.GeneralLinear.pointsMulEquiv_symm_apply, Algebra.ArcAlgebra.pointsMulEquiv_symm_ofConv,
    Algebra.ArcAlgebra.algHomEquivPowerSeries_symm_arcGen,
    TauCeti.GeneralLinear.genericMatrix_apply, TauCeti.GeneralLinear.generalLinearToPoint_apply,
    Algebra.smul_def, mul_comm]

@[simp, grind =] theorem glArcAct_arcB {K : Type*} [CommRing K] {p q h : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin h) (PowerSeries K)) (j : Fin q) (l : Fin h) (k : ℕ) :
    glArcAct g (arcB (R := K) (p := p) j l k) =
      ∑ m : Fin h, ∑ uv ∈ Finset.antidiagonal k,
        PowerSeries.coeff uv.2 ((g⁻¹).1 l m) • arcB j m uv.1 := by
  change comodulePointEnd ((arcGLPointsMulEquiv K h K).symm g) (arcB j l k) = _
  rw [comodulePointEnd, AlgHom.comp_apply, TauCeti.ComoduleAlgebra.coactAlgHom_apply,
    coact_arcB, map_sum]
  let ψ := (TauCeti.GeneralLinear.generalLinearToPoint (R := K) (A := PowerSeries K) h g).ofConv
  have hInv : ((TauCeti.GeneralLinear.genericMatrix K h)⁻¹).map ψ = (g⁻¹).1 := by
    rw [TauCeti.GeneralLinear.map_inv_genericMatrix K h ψ, show (TauCeti.GeneralLinear.genericMatrix
      K h).map ψ = g.1 from by ext r s; simp [ψ, TauCeti.GeneralLinear.genericMatrix_apply],
      Matrix.GeneralLinearGroup.coe_inv]
  refine Finset.sum_congr rfl fun m _ ↦ ?_; rw [map_sum]
  refine Finset.sum_congr rfl fun uv _ ↦ ?_
  have hlm := congr_fun (congr_fun hInv l) m; simp only [Matrix.map_apply] at hlm
  rw [Algebra.TensorProduct.lift_tmul, AlgHom.id_apply, AlgHom.comp_apply, Algebra.ofId_apply,
    arcGLPointsMulEquiv, MulEquiv.symm_trans_apply,
    TauCeti.GeneralLinear.pointsMulEquiv_symm_apply, Algebra.ArcAlgebra.pointsMulEquiv_symm_ofConv,
    Algebra.ArcAlgebra.algHomEquivPowerSeries_symm_arcGen, hlm, Algebra.smul_def, mul_comm]

/-- Fixed-point subalgebra $(B^K)^{\mathrm{GL}_h(K)}$. -/
noncomputable def glBaseFixedSubalgebra (K : Type*) [CommRing K] (p q h : ℕ) :
    Subalgebra K (BaseBPoly K p q h) where
  carrier := {f | ∀ g : Matrix.GeneralLinearGroup (Fin h) K, glBaseAct g f = f}
  mul_mem' hf₁ hf₂ g := by rw [map_mul, hf₁ g, hf₂ g]
  one_mem' g := map_one (glBaseAct g)
  add_mem' hf₁ hf₂ g := by rw [map_add, hf₁ g, hf₂ g]
  zero_mem' g := map_zero (glBaseAct g)
  algebraMap_mem' c g := (glBaseAct g).commutes c

@[simp, grind =] theorem mem_glBaseFixedSubalgebra {K : Type*} [CommRing K] {p q h : ℕ}
    {f : BaseBPoly K p q h} :
    f ∈ glBaseFixedSubalgebra K p q h ↔
      ∀ g : Matrix.GeneralLinearGroup (Fin h) K, glBaseAct g f = f := Iff.rfl

/-- Fixed-point subalgebra $(\mathfrak{B}^K)^{\mathrm{GL}_h(K\llbracket t \rrbracket)}$. -/
noncomputable def glArcFixedSubalgebra (K : Type*) [CommRing K] (p q h : ℕ) :
    Subalgebra K (ArcBPoly K p q h) where
  carrier := {f | ∀ g : Matrix.GeneralLinearGroup (Fin h) (PowerSeries K), glArcAct g f = f}
  mul_mem' hf₁ hf₂ g := by rw [map_mul, hf₁ g, hf₂ g]
  one_mem' g := map_one (glArcAct g)
  add_mem' hf₁ hf₂ g := by rw [map_add, hf₁ g, hf₂ g]
  zero_mem' g := map_zero (glArcAct g)
  algebraMap_mem' c g := (glArcAct g).commutes c

@[simp, grind =] theorem mem_glArcFixedSubalgebra {K : Type*} [CommRing K] {p q h : ℕ}
    {f : ArcBPoly K p q h} :
    f ∈ glArcFixedSubalgebra K p q h ↔
      ∀ g : Matrix.GeneralLinearGroup (Fin h) (PowerSeries K), glArcAct g f = f := Iff.rfl

/-- Any coinvariant element of a comodule algebra $A$ is fixed by `comodulePointEnd φ`. -/
theorem comodulePointEnd_apply_of_mem_coinvariants {K H A : Type*} [CommRing K]
    [CommRing H] [Bialgebra K H] [CommRing A] [Algebra K A] [TauCeti.ComoduleAlgebra K H A]
    (φ : WithConv (H →ₐ[K] K)) {a : A}
    (ha : a ∈ TauCeti.ComoduleAlgebra.coinvariants K H A) : comodulePointEnd φ a = a := by
  rw [comodulePointEnd, AlgHom.comp_apply, TauCeti.ComoduleAlgebra.coactAlgHom_apply,
    TauCeti.ComoduleAlgebra.mem_coinvariants.mp ha]; simp

/-- Over any commutative ring $K$, $\mathrm{GL}_h$-coinvariants in $B^K$ are fixed by
$\mathrm{GL}_h(K)$. -/
theorem coinvariants_le_glBaseFixedSubalgebra (K : Type*) [CommRing K] (p q h : ℕ) :
    TauCeti.ComoduleAlgebra.coinvariants K
      (TauCeti.GeneralLinear.coordinateHopfAlgebra K h) (BaseBPoly K p q h) ≤
      glBaseFixedSubalgebra K p q h :=
  fun _ hf _ ↦ comodulePointEnd_apply_of_mem_coinvariants _ hf

/-- Over any commutative ring $K$, $J_\infty(\mathrm{GL}_h)$-coinvariants in $\mathfrak{B}^K$
are fixed by $\mathrm{GL}_h(K\llbracket t \rrbracket)$. -/
theorem coinvariants_le_glArcFixedSubalgebra (K : Type*) [CommRing K] (p q h : ℕ) :
    TauCeti.ComoduleAlgebra.coinvariants K (ArcGLHopf K h) (ArcBPoly K p q h) ≤
      glArcFixedSubalgebra K p q h :=
  fun _ hf _ ↦ comodulePointEnd_apply_of_mem_coinvariants _ hf

/-- A tensor in $A \otimes_K K[\sigma]_d$ ($d \ne 0$) over an infinite field $K$ vanishes if every
point evaluation $x \in \mathrm{Spec}(K[\sigma]_d)(K)$ kills it. -/
theorem eq_zero_of_forall_away_eval_eq_zero {K A σ : Type*} [Field K] [Infinite K]
    [CommRing A] [Algebra K A] {d : MvPolynomial σ K} (hd : d ≠ 0)
    (w : A ⊗[K] Localization.Away d)
    (heval : ∀ (x : σ → K) (hx : IsUnit (MvPolynomial.aeval x d)),
      Algebra.TensorProduct.lift (.id K A)
        ((Algebra.ofId K A).comp (Algebra.liftAwayAlgHom d (MvPolynomial.aeval x) hx))
        (fun _ _ ↦ Commute.all _ _) w = 0) : w = 0 := by
  classical
  let b := Module.Basis.ofVectorSpace K A
  let φ : A ⊗[K] Localization.Away d ≃ₗ[K]
      (Module.Basis.ofVectorSpaceIndex K A →₀ K ⊗[K] Localization.Away d) :=
    (LinearEquiv.rTensor (Localization.Away d) b.repr).trans
      (TensorProduct.finsuppLeft K K K (Localization.Away d) _)
  apply φ.injective; rw [map_zero]; ext i
  simp only [Finsupp.coe_zero, Pi.zero_apply]
  apply (TensorProduct.lid K (Localization.Away d)).injective; rw [map_zero]
  let π : A ⊗[K] Localization.Away d →ₗ[K] Localization.Away d :=
    (TensorProduct.lid K (Localization.Away d)).toLinearMap ∘ₗ
      (b.coord i).rTensor (Localization.Away d)
  have hπ : ∀ z : A ⊗[K] Localization.Away d,
      (TensorProduct.lid K (Localization.Away d)) (φ z i) = π z := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul a u =>
      simp only [φ, LinearEquiv.trans_apply, LinearEquiv.rTensor_tmul, LinearEquiv.coe_coe,
        TensorProduct.finsuppLeft_apply_tmul_apply, TensorProduct.lid_tmul, π,
        LinearMap.comp_apply, LinearMap.rTensor_tmul, b.coord_apply]
    | add x y hx hy => simp only [map_add, Finsupp.coe_add, Pi.add_apply] at hx hy ⊢; rw [hx, hy]
  rw [hπ w]
  obtain ⟨⟨p, s⟩, hyn⟩ := IsLocalization.surj (Submonoid.powers d) (π w)
  obtain ⟨N, hN⟩ := s.2; dsimp only at hyn; rw [← hN] at hyn
  have hdp : d * p = 0 := by
    rw [MvPolynomial.funext_iff]; intro x; rw [map_mul, map_zero]
    by_cases hx : MvPolynomial.eval x d = 0
    · rw [hx, zero_mul]
    · have hxu : IsUnit (MvPolynomial.aeval x d) := by
        rw [MvPolynomial.aeval_eq_eval]; exact IsUnit.mk0 _ hx
      let evx : Localization.Away d →ₐ[K] K := Algebra.liftAwayAlgHom d (MvPolynomial.aeval x) hxu
      have hevx : evx (π w) = 0 := by
        have hlift : ∀ z : A ⊗[K] Localization.Away d, evx (π z) =
            (b.coord i) (Algebra.TensorProduct.lift (.id K A) ((Algebra.ofId K A).comp evx)
              (fun _ _ ↦ Commute.all _ _) z) := fun z ↦ by
          induction z using TensorProduct.inductionOn with
          | tmul a u =>
            simp only [π, LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearEquiv.coe_coe,
              TensorProduct.lid_tmul, map_smul, smul_eq_mul, Algebra.TensorProduct.lift_tmul,
              AlgHom.id_apply, AlgHom.comp_apply, Algebra.ofId_apply,
              Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, mul_comm]
          | add x y hx hy => simp only [map_add] at hx hy ⊢; rw [hx, hy]
        rw [hlift w, heval x hxu, map_zero]
      have hp0 : MvPolynomial.eval x p = 0 := by
        have h := congr_arg evx hyn; rw [map_mul, hevx, zero_mul] at h
        dsimp only [evx] at h
        rw [Algebra.liftAwayAlgHom_algebraMap, MvPolynomial.aeval_eq_eval] at h; exact h.symm
      rw [hp0, mul_zero]
  rw [(mul_eq_zero.mp hdp).resolve_left hd, map_zero] at hyn
  have hunit : algebraMap (MvPolynomial σ K) (Localization.Away d) (d ^ N) *
      (IsLocalization.Away.invSelf d) ^ N = 1 := by
    rw [map_pow, ← mul_pow, IsLocalization.Away.mul_invSelf, one_pow]
  rw [← mul_one (π w), ← hunit, ← mul_assoc, hyn, zero_mul]

/-- Zariski-density criterion for coinvariance in an arbitrary $K$-algebra $A$ comodule over
$H \simeq_K K[\sigma]_d$. -/
theorem mem_coinvariants_of_away {K H A σ : Type*} [Field K] [Infinite K]
    [CommRing H] [Bialgebra K H] [CommRing A] [Algebra K A] [TauCeti.ComoduleAlgebra K H A]
    {d : MvPolynomial σ K} (hd : d ≠ 0) (eH : H ≃ₐ[K] Localization.Away d) {f : A}
    (hpt : ∀ (x : σ → K) (hx : IsUnit (MvPolynomial.aeval x d)),
      ∃ φ : WithConv (H →ₐ[K] K),
        (Algebra.liftAwayAlgHom d (MvPolynomial.aeval x) hx).comp eH.toAlgHom = φ.ofConv ∧
          comodulePointEnd φ f = f) :
    f ∈ TauCeti.ComoduleAlgebra.coinvariants K H A := by
  rw [TauCeti.ComoduleAlgebra.mem_coinvariants]
  let eT : A ⊗[K] H ≃ₐ[K] A ⊗[K] Localization.Away d := Algebra.TensorProduct.congr AlgEquiv.refl eH
  apply eT.injective; rw [← sub_eq_zero, ← map_sub]
  refine eq_zero_of_forall_away_eval_eq_zero hd _ fun x hx ↦ ?_
  obtain ⟨φ, hev, hfix⟩ := hpt x hx
  have hcomp :
      (Algebra.TensorProduct.lift (.id K A)
        ((Algebra.ofId K A).comp (Algebra.liftAwayAlgHom d (MvPolynomial.aeval x) hx))
        (fun _ _ ↦ Commute.all _ _)).comp eT.toAlgHom =
      Algebra.TensorProduct.lift (.id K A)
        ((Algebra.ofId K A).comp φ.ofConv) (fun _ _ ↦ Commute.all _ _) := by
    apply Algebra.TensorProduct.ext
    · apply AlgHom.ext; intro a; simp [eT]
    · apply AlgHom.ext; intro u
      simpa [eT] using congr_arg (algebraMap K A) (DFunLike.congr_fun hev u)
  have hsub := DFunLike.congr_fun hcomp (TauCeti.Comodule.coact f - f ⊗ₜ[K] 1)
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom] at hsub; rw [hsub, map_sub]
  have hact : Algebra.TensorProduct.lift (.id K _)
      ((Algebra.ofId K _).comp φ.ofConv) (fun _ _ ↦ Commute.all _ _)
      (TauCeti.Comodule.coact f) = comodulePointEnd φ f := by
    rw [← TauCeti.ComoduleAlgebra.coactAlgHom_apply]; rfl
  rw [hact, hfix, Algebra.TensorProduct.lift_tmul, AlgHom.id_apply, map_one, mul_one, sub_self]

private lemma det_mvPolynomialX_ne_zero (K : Type*) [Field K] (h : ℕ) :
    (Matrix.mvPolynomialX (Fin h) (Fin h) K).det ≠ 0 := by
  intro hd0
  have hm : (MvPolynomial.eval
      fun ij : Fin h × Fin h ↦ if ij.1 = ij.2 then (1 : K) else 0).mapMatrix
      (Matrix.mvPolynomialX (Fin h) (Fin h) K) = 1 := by
    ext i j; simp [Matrix.mvPolynomialX, Matrix.one_apply]
  have h1 : MvPolynomial.eval (fun ij : Fin h × Fin h ↦ if ij.1 = ij.2 then (1 : K) else 0)
      (Matrix.mvPolynomialX (Fin h) (Fin h) K).det = 1 := by
    rw [RingHom.map_det, hm, Matrix.det_one]
  rw [hd0, map_zero] at h1; exact zero_ne_one h1

/-- Over an infinite field $K$, fixing every $\mathrm{GL}_h(K)$-point implies coinvariance for
any `coordinateHopfAlgebra K h`-comodule algebra $A$. -/
theorem mem_coinvariants_of_forall_glBase_point {K A : Type*} {h : ℕ} [Field K] [Infinite K]
    [CommRing A] [Algebra K A]
    [TauCeti.ComoduleAlgebra K (TauCeti.GeneralLinear.coordinateHopfAlgebra K h) A] {f : A}
    (hf : ∀ g : Matrix.GeneralLinearGroup (Fin h) K,
      comodulePointEnd ((TauCeti.GeneralLinear.pointsMulEquiv (R := K) (A := K) h).symm g) f =
        f) :
    f ∈ TauCeti.ComoduleAlgebra.coinvariants K
      (TauCeti.GeneralLinear.coordinateHopfAlgebra K h) A := by
  let d := (Matrix.mvPolynomialX (Fin h) (Fin h) K).det
  let eH := (TauCeti.GeneralLinear.coordinateHopfAlgebraAlgEquiv K h).symm
  refine mem_coinvariants_of_away (det_mvPolynomialX_ne_zero K h) eH fun x hx ↦ ?_
  let Mx : Matrix (Fin h) (Fin h) K := Matrix.of fun i j ↦ x (i, j)
  have hMx : Mx.det = MvPolynomial.aeval x d := by
    rw [MvPolynomial.aeval_eq_eval, RingHom.map_det]; congr 1; ext i j
    simp [Mx, Matrix.mvPolynomialX]
  let gx := Matrix.GeneralLinearGroup.mk'' Mx (hMx ▸ hx)
  refine ⟨(TauCeti.GeneralLinear.pointsMulEquiv (R := K) (A := K) h).symm gx, ?_, hf gx⟩
  apply TauCeti.GeneralLinear.coordinateHopfAlgebra_algHom_ext K h; intro i j
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, eH, AlgEquiv.symm_apply_apply,
    TauCeti.GeneralLinear.pointsMulEquiv_symm_apply,
    TauCeti.GeneralLinear.generalLinearToPoint_apply]
  rw [TauCeti.GeneralLinear.coordinateRingMap_apply, Algebra.liftAwayAlgHom_algebraMap]
  simp [gx, Mx]

/-- Over any infinite field $K$, $(B^K)^{\mathrm{GL}_h(K)}$ equals $\mathrm{GL}_h$-coinvariants. -/
theorem glBaseFixedSubalgebra_eq_coinvariants (K : Type*) [Field K] [Infinite K] (p q h : ℕ) :
    glBaseFixedSubalgebra K p q h = TauCeti.ComoduleAlgebra.coinvariants K
      (TauCeti.GeneralLinear.coordinateHopfAlgebra K h) (BaseBPoly K p q h) :=
  le_antisymm (fun _ hf ↦ mem_coinvariants_of_forall_glBase_point hf)
    (coinvariants_le_glBaseFixedSubalgebra K p q h)

private noncomputable def arcGLDetPoly (K : Type*) [CommRing K] (h : ℕ) :
    MvPolynomial ((Fin h × Fin h) × ℕ) K :=
  MvPolynomial.rename (fun ij : Fin h × Fin h ↦ (ij, 0))
    (Matrix.mvPolynomialX (Fin h) (Fin h) K).det

/-- Functorial $K$-algebra equivalence `ArcAlgebra K A ≃ₐ[K] ArcAlgebra K B` induced by
`e : A ≃ₐ[K] B`. -/
noncomputable def algEquivArcMap {K A B : Type*} [CommRing K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] (e : A ≃ₐ[K] B) :
    Algebra.ArcAlgebra K A ≃ₐ[K] Algebra.ArcAlgebra K B :=
  AlgEquiv.ofAlgHom (Algebra.ArcAlgebra.map e.toAlgHom) (Algebra.ArcAlgebra.map e.symm.toAlgHom)
    (by rw [← Algebra.ArcAlgebra.map_comp, (by ext x; simp :
      e.toAlgHom.comp e.symm.toAlgHom = .id K _), Algebra.ArcAlgebra.map_id])
    (by rw [← Algebra.ArcAlgebra.map_comp, (by ext x; simp :
      e.symm.toAlgHom.comp e.toAlgHom = .id K _), Algebra.ArcAlgebra.map_id])

/-- Localization equivalence `Localization.Away r ≃ₐ[K] Localization.Away (e r)` induced by
`e : A ≃ₐ[K] B`. -/
noncomputable def awayEquivOfAlgEquiv {K A B : Type*} [CommRing K] [CommRing A]
    [Algebra K A] [CommRing B] [Algebra K B] (e : A ≃ₐ[K] B) (r : A) :
    Localization.Away r ≃ₐ[K] Localization.Away (e r) :=
  AlgEquiv.ofAlgHom
    (Algebra.liftAwayAlgHom r ((IsScalarTower.toAlgHom K B _).comp e.toAlgHom)
      (by simpa using IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (e r)) (e r)))
    (Algebra.liftAwayAlgHom (e r) ((IsScalarTower.toAlgHom K A _).comp e.symm.toAlgHom)
      (by simpa using IsLocalization.Away.algebraMap_isUnit (S := Localization.Away r) r))
    (AlgHom.toRingHom_injective <| IsLocalization.ringHom_ext (Submonoid.powers (e r)) <|
      RingHom.ext fun p ↦ by simp)
    (AlgHom.toRingHom_injective <| IsLocalization.ringHom_ext (Submonoid.powers r) <|
      RingHom.ext fun p ↦ by simp)

/-- Localization equivalence `Localization.Away r ≃ₐ[K] Localization.Away s` from `r = s`. -/
noncomputable def awayEquivOfEq {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]
    {r s : A} (h : r = s) : Localization.Away r ≃ₐ[K] Localization.Away s :=
  AlgEquiv.ofAlgHom
    (Algebra.liftAwayAlgHom r (IsScalarTower.toAlgHom K A (Localization.Away s))
      (by rw [h]; exact IsLocalization.Away.algebraMap_isUnit (S := Localization.Away s) s))
    (Algebra.liftAwayAlgHom s (IsScalarTower.toAlgHom K A (Localization.Away r))
      (by rw [← h]; exact IsLocalization.Away.algebraMap_isUnit (S := Localization.Away r) r))
    (AlgHom.toRingHom_injective <| IsLocalization.ringHom_ext (Submonoid.powers s) <|
      RingHom.ext fun p ↦ by simp)
    (AlgHom.toRingHom_injective <| IsLocalization.ringHom_ext (Submonoid.powers r) <|
      RingHom.ext fun p ↦ by simp)

private noncomputable def arcGLHopfEquivAway (K : Type*) [CommRing K] (h : ℕ) :
    ArcGLHopf K h ≃ₐ[K] Localization.Away (arcGLDetPoly K h) :=
  let d₀ := (Matrix.mvPolynomialX (Fin h) (Fin h) K).det
  (algEquivArcMap (TauCeti.GeneralLinear.coordinateHopfAlgebraAlgEquiv K h).symm).trans
    ((arcAlgebraLocalizationAwayEquiv K _ d₀).trans
      ((awayEquivOfAlgEquiv (Algebra.ArcAlgebra.mvPolynomialEquiv K (Fin h × Fin h))
          (Algebra.ArcAlgebra.arcGen K _ 0 d₀)).trans
        (awayEquivOfEq (Algebra.ArcAlgebra.mvPolynomialEquiv_ofBaseAlgHom (Fin h × Fin h) d₀))))

private lemma arcGLHopfEquivAway_arcGen_entry (K : Type*) [CommRing K] (h : ℕ)
    (i j : Fin h) (k : ℕ) :
    arcGLHopfEquivAway K h
        (Algebra.ArcAlgebra.arcGen K (TauCeti.GeneralLinear.coordinateHopfAlgebra K h) k
          (TauCeti.GeneralLinear.coordinateHopfAlgebraAlgEquiv K h
            (TauCeti.GeneralLinear.coordinateRingMap K h (MvPolynomial.X (i, j))))) =
      algebraMap (MvPolynomial ((Fin h × Fin h) × ℕ) K) (Localization.Away (arcGLDetPoly K h))
        (MvPolynomial.X ((i, j), k)) := by
  simp only [arcGLHopfEquivAway, algEquivArcMap, awayEquivOfAlgEquiv, awayEquivOfEq,
    AlgEquiv.trans_apply, AlgEquiv.ofAlgHom_apply, Algebra.ArcAlgebra.map_arcGen,
    AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply]
  rw [TauCeti.GeneralLinear.coordinateRingMap_apply,
    arcAlgebraLocalizationAwayEquiv_arcGen_algebraMap, Algebra.liftAwayAlgHom_algebraMap,
    AlgHom.comp_apply, IsScalarTower.toAlgHom_apply, Algebra.liftAwayAlgHom_algebraMap]
  simp

/-- Over an infinite field $K$, fixing every $\mathrm{GL}_h(K\llbracket t \rrbracket)$-point
implies coinvariance for any `ArcGLHopf K h`-comodule algebra $A$. -/
theorem mem_coinvariants_of_forall_arcGL_point {K A : Type*} {h : ℕ} [Field K] [Infinite K]
    [CommRing A] [Algebra K A] [TauCeti.ComoduleAlgebra K (ArcGLHopf K h) A] {f : A}
    (hf : ∀ g : Matrix.GeneralLinearGroup (Fin h) (PowerSeries K),
      comodulePointEnd ((arcGLPointsMulEquiv K h K).symm g) f = f) :
    f ∈ TauCeti.ComoduleAlgebra.coinvariants K (ArcGLHopf K h) A := by
  have hd : arcGLDetPoly K h ≠ 0 := fun hd0 ↦ det_mvPolynomialX_ne_zero K h <|
    (MvPolynomial.rename_injective (f := fun ij : Fin h × Fin h ↦ (ij, 0))
      (fun _ _ h ↦ (Prod.ext_iff.mp h).1)) (by rw [← arcGLDetPoly, hd0, map_zero])
  refine mem_coinvariants_of_away hd (arcGLHopfEquivAway K h) fun x hx ↦ ?_
  let Mx : Matrix (Fin h) (Fin h) (PowerSeries K) :=
    Matrix.of fun i j ↦ PowerSeries.mk fun k ↦ x ((i, j), k)
  have hMx : PowerSeries.constantCoeff Mx.det = MvPolynomial.aeval x (arcGLDetPoly K h) := by
    rw [MvPolynomial.aeval_eq_eval, RingHom.map_det,
      show MvPolynomial.eval x (arcGLDetPoly K h) = MvPolynomial.eval
        (fun ij : Fin h × Fin h ↦ x (ij, 0)) (Matrix.mvPolynomialX (Fin h) (Fin h) K).det by
        simp [arcGLDetPoly, MvPolynomial.eval_rename, Function.comp_def], RingHom.map_det]
    congr 1; ext i j; simp [Mx, Matrix.mvPolynomialX]
  let gx := Matrix.GeneralLinearGroup.mk'' Mx
    ((PowerSeries.isUnit_iff_constantCoeff).mpr (hMx.symm ▸ hx))
  refine ⟨(arcGLPointsMulEquiv K h K).symm gx, ?_, hf gx⟩
  apply (Algebra.ArcAlgebra.algHomEquivPowerSeries K _ K).injective
  apply TauCeti.GeneralLinear.coordinateHopfAlgebra_algHom_ext K h; intro i j; ext k
  rw [Algebra.ArcAlgebra.coeff_algHomEquivPowerSeries, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    arcGLHopfEquivAway_arcGen_entry, Algebra.liftAwayAlgHom_algebraMap, arcGLPointsMulEquiv,
    MulEquiv.symm_trans_apply, TauCeti.GeneralLinear.pointsMulEquiv_symm_apply,
    ← Algebra.ArcAlgebra.pointsMulEquiv_ofConv, MulEquiv.apply_symm_apply,
    TauCeti.GeneralLinear.generalLinearToPoint_apply]
  simp [gx, Mx]

/-- Over any infinite field $K$, $(\mathfrak{B}^K)^{\mathrm{GL}_h(K\llbracket t \rrbracket)}$
equals the $J_\infty(\mathrm{GL}_h)$-coinvariants. -/
theorem glArcFixedSubalgebra_eq_coinvariants (K : Type*) [Field K] [Infinite K] (p q h : ℕ) :
    glArcFixedSubalgebra K p q h =
      TauCeti.ComoduleAlgebra.coinvariants K (ArcGLHopf K h) (ArcBPoly K p q h) :=
  le_antisymm (fun _ hf ↦ mem_coinvariants_of_forall_arcGL_point hf)
    (coinvariants_le_glArcFixedSubalgebra K p q h)

end GLAndArcGLActions

/-! ### 3. Localized slice trivialization (Lemma 4.4) -/

section LocalizedSliceInvariant

section GeneralAwayComodule

/-- Right $H$-coaction on `Localization.Away s` for a coinvariant $s \in A^{\mathrm{co}\,H}$. -/
noncomputable def localizationAwayCoactHom {K H A : Type*} [CommRing K] [CommRing H]
    [Bialgebra K H] [CommRing A] [Algebra K A] [TauCeti.ComoduleAlgebra K H A]
    {s : A} (hs : s ∈ TauCeti.ComoduleAlgebra.coinvariants K H A) :
    Localization.Away s →ₐ[K] Localization.Away s ⊗[K] H :=
  Algebra.liftAwayAlgHom s
    ((Algebra.TensorProduct.map (IsScalarTower.toAlgHom K A (Localization.Away s)) (.id K H)).comp
      (TauCeti.ComoduleAlgebra.coactAlgHom K H A))
    (by rw [AlgHom.comp_apply, TauCeti.ComoduleAlgebra.coactAlgHom_apply,
          TauCeti.ComoduleAlgebra.mem_coinvariants.mp hs, Algebra.TensorProduct.map_tmul,
          IsScalarTower.toAlgHom_apply, AlgHom.id_apply]
        exact (Algebra.TensorProduct.includeLeft :
          Localization.Away s →ₐ[K] Localization.Away s ⊗[K] H).toRingHom.isUnit_map
          (IsLocalization.Away.algebraMap_isUnit s))

/-- Evaluation of `localizationAwayCoactHom` on the image of $a \in A$. -/
theorem localizationAwayCoactHom_algebraMap {K H A : Type*} [CommRing K] [CommRing H]
    [Bialgebra K H] [CommRing A] [Algebra K A] [TauCeti.ComoduleAlgebra K H A]
    {s : A} (hs : s ∈ TauCeti.ComoduleAlgebra.coinvariants K H A) (a : A) :
    localizationAwayCoactHom hs (algebraMap A (Localization.Away s) a) =
      Algebra.TensorProduct.map (IsScalarTower.toAlgHom K A (Localization.Away s)) (.id K H)
        (TauCeti.ComoduleAlgebra.coactAlgHom K H A a) :=
  Algebra.liftAwayAlgHom_algebraMap s _ _ a

private lemma localizationAwayCoactHom_coassoc {K H A : Type*} [CommRing K] [CommRing H]
    [Bialgebra K H] [CommRing A] [Algebra K A] [TauCeti.ComoduleAlgebra K H A]
    {s : A} (hs : s ∈ TauCeti.ComoduleAlgebra.coinvariants K H A) :
    (Algebra.TensorProduct.assoc K K K (Localization.Away s) H H).toAlgHom.comp
      ((Algebra.TensorProduct.map (localizationAwayCoactHom hs) (.id K H)).comp
        (localizationAwayCoactHom hs)) =
    (Algebra.TensorProduct.map (.id K (Localization.Away s)) (Bialgebra.comulAlgHom K H)).comp
      (localizationAwayCoactHom hs) := by
  let ι : A →ₐ[K] Localization.Away s := IsScalarTower.toAlgHom K A (Localization.Away s)
  apply AlgHom.toRingHom_injective
  refine IsLocalization.ringHom_ext (Submonoid.powers s) (RingHom.ext fun a ↦ ?_)
  have h1 : (Algebra.TensorProduct.map (localizationAwayCoactHom hs) (.id K H)).comp
      (Algebra.TensorProduct.map ι (.id K H)) =
      (Algebra.TensorProduct.map (Algebra.TensorProduct.map ι (.id K H)) (.id K H)).comp
        (Algebra.TensorProduct.map (TauCeti.ComoduleAlgebra.coactAlgHom K H A) (.id K H)) := by
    apply Algebra.TensorProduct.ext <;> apply AlgHom.ext <;> intro x <;>
      simp [ι, localizationAwayCoactHom_algebraMap]
  have h2 : (Algebra.TensorProduct.assoc K K K (Localization.Away s) H H).toAlgHom.comp
      (Algebra.TensorProduct.map (Algebra.TensorProduct.map ι (.id K H)) (.id K H)) =
      (Algebra.TensorProduct.map ι (.id K (H ⊗[K] H))).comp
        (Algebra.TensorProduct.assoc K K K A H H).toAlgHom := by
    apply Algebra.TensorProduct.ext
    · apply Algebra.TensorProduct.ext <;> apply AlgHom.ext <;> intro x <;> simp
    · apply AlgHom.ext; intro x; simp [Algebra.TensorProduct.one_def]
  have h3 : (Algebra.TensorProduct.map ι (.id K (H ⊗[K] H))).comp
      (Algebra.TensorProduct.map (.id K A) (Bialgebra.comulAlgHom K H)) =
      (Algebra.TensorProduct.map (.id K (Localization.Away s)) (Bialgebra.comulAlgHom K H)).comp
        (Algebra.TensorProduct.map ι (.id K H)) := by
    apply Algebra.TensorProduct.ext <;> apply AlgHom.ext <;> intro x <;> simp
  change (Algebra.TensorProduct.assoc K K K _ H H).toAlgHom
      ((Algebra.TensorProduct.map (localizationAwayCoactHom hs) (.id K H))
        (localizationAwayCoactHom hs (algebraMap A _ a))) =
    (Algebra.TensorProduct.map (.id K _) (Bialgebra.comulAlgHom K H))
      (localizationAwayCoactHom hs (algebraMap A _ a))
  rw [localizationAwayCoactHom_algebraMap]
  rw [← AlgHom.comp_apply (Algebra.TensorProduct.map (localizationAwayCoactHom hs) (.id K H)), h1,
    AlgHom.comp_apply,
    ← AlgHom.comp_apply (Algebra.TensorProduct.assoc K K K _ H H).toAlgHom, h2, AlgHom.comp_apply,
    ← AlgHom.comp_apply (Algebra.TensorProduct.map (TauCeti.ComoduleAlgebra.coactAlgHom K H A) _),
    ← AlgHom.comp_apply (Algebra.TensorProduct.assoc K K K A H H).toAlgHom,
    Algebra.ArcAlgebra.comoduleAlgebra_coactAlgHom_coassoc, AlgHom.comp_apply,
    ← AlgHom.comp_apply (Algebra.TensorProduct.map ι _), h3, AlgHom.comp_apply]

private lemma localizationAwayCoactHom_counit {K H A : Type*} [CommRing K] [CommRing H]
    [Bialgebra K H] [CommRing A] [Algebra K A] [TauCeti.ComoduleAlgebra K H A]
    {s : A} (hs : s ∈ TauCeti.ComoduleAlgebra.coinvariants K H A) :
    (Algebra.TensorProduct.map (.id K (Localization.Away s)) (Bialgebra.counitAlgHom K H)).comp
      (localizationAwayCoactHom hs) =
    (Algebra.TensorProduct.rid K K (Localization.Away s)).symm.toAlgHom := by
  let ι : A →ₐ[K] Localization.Away s := IsScalarTower.toAlgHom K A (Localization.Away s)
  apply AlgHom.toRingHom_injective
  refine IsLocalization.ringHom_ext (Submonoid.powers s) (RingHom.ext fun a ↦ ?_)
  have hcomm : (Algebra.TensorProduct.map (.id K (Localization.Away s))
      (Bialgebra.counitAlgHom K H)).comp (Algebra.TensorProduct.map ι (.id K H)) =
      (Algebra.TensorProduct.map ι (.id K K)).comp
        (Algebra.TensorProduct.map (.id K A) (Bialgebra.counitAlgHom K H)) := by
    apply Algebra.TensorProduct.ext <;> apply AlgHom.ext <;> intro x <;> simp
  change (Algebra.TensorProduct.map (.id K _) (Bialgebra.counitAlgHom K H))
      (localizationAwayCoactHom hs (algebraMap A _ a)) = algebraMap A _ a ⊗ₜ[K] 1
  rw [localizationAwayCoactHom_algebraMap, ← AlgHom.comp_apply, hcomm, AlgHom.comp_apply,
    ← AlgHom.comp_apply (Algebra.TensorProduct.map (.id K A) _),
    Algebra.ArcAlgebra.comoduleAlgebra_lTensor_counit_coactAlgHom K H A]; simp [ι]

/-- Induced right $H$-comodule structure on `Localization.Away s` for $s \in A^{\mathrm{co}\,H}$. -/
@[instance_reducible]
noncomputable def localizationAwayComodule {K H A : Type*} [CommRing K] [CommRing H]
    [Bialgebra K H] [CommRing A] [Algebra K A] [TauCeti.ComoduleAlgebra K H A]
    {s : A} (hs : s ∈ TauCeti.ComoduleAlgebra.coinvariants K H A) :
    TauCeti.Comodule K H (Localization.Away s) :=
  comoduleOfAlgHom (localizationAwayCoactHom hs)
    (localizationAwayCoactHom_coassoc hs) (localizationAwayCoactHom_counit hs)

/-- Induced right $H$-comodule algebra structure on `Localization.Away s` for
$s \in A^{\mathrm{co}\,H}$. -/
@[instance_reducible]
noncomputable def localizationAwayComoduleAlgebra {K H A : Type*} [CommRing K] [CommRing H]
    [Bialgebra K H] [CommRing A] [Algebra K A] [TauCeti.ComoduleAlgebra K H A]
    {s : A} (hs : s ∈ TauCeti.ComoduleAlgebra.coinvariants K H A) :
    TauCeti.ComoduleAlgebra K H (Localization.Away s) :=
  comoduleAlgebraOfAlgHom (localizationAwayCoactHom hs)
    (localizationAwayCoactHom_coassoc hs) (localizationAwayCoactHom_counit hs)

/-- Coaction homomorphism on `Localization.Away s` equals `localizationAwayCoactHom hs`. -/
theorem coactAlgHom_localizationAway_eq {K H A : Type*} [CommRing K] [CommRing H]
    [Bialgebra K H] [CommRing A] [Algebra K A] [TauCeti.ComoduleAlgebra K H A]
    {s : A} (hs : s ∈ TauCeti.ComoduleAlgebra.coinvariants K H A) :
    let : TauCeti.ComoduleAlgebra K H (Localization.Away s) := localizationAwayComoduleAlgebra hs
    TauCeti.ComoduleAlgebra.coactAlgHom K H (Localization.Away s) =
      localizationAwayCoactHom hs := by
  dsimp only
  let _ : TauCeti.ComoduleAlgebra K H (Localization.Away s) := localizationAwayComoduleAlgebra hs
  exact AlgHom.ext fun _ ↦ TauCeti.ComoduleAlgebra.coactAlgHom_apply _

/-- `comodulePointEnd φ` on `Localization.Away s` restricts to `comodulePointEnd φ` on $A$. -/
theorem comodulePointEnd_localizationAway_algebraMap {K H A : Type*} [CommRing K] [CommRing H]
    [Bialgebra K H] [CommRing A] [Algebra K A] [TauCeti.ComoduleAlgebra K H A]
    {s : A} (hs : s ∈ TauCeti.ComoduleAlgebra.coinvariants K H A)
    (φ : WithConv (H →ₐ[K] K)) (a : A) :
    let : TauCeti.ComoduleAlgebra K H (Localization.Away s) := localizationAwayComoduleAlgebra hs
    comodulePointEnd φ (algebraMap A (Localization.Away s) a) =
      algebraMap A (Localization.Away s) (comodulePointEnd φ a) := by
  dsimp only
  let _ : TauCeti.ComoduleAlgebra K H (Localization.Away s) := localizationAwayComoduleAlgebra hs
  change comodulePointEnd φ (algebraMap A (Localization.Away s) a) =
    algebraMap A (Localization.Away s) (comodulePointEnd φ a)
  rw [comodulePointEnd, AlgHom.comp_apply, coactAlgHom_localizationAway_eq hs,
    localizationAwayCoactHom_algebraMap]
  dsimp only [comodulePointEnd]; rw [AlgHom.comp_apply]
  generalize TauCeti.ComoduleAlgebra.coactAlgHom K H A a = z
  induction z using TensorProduct.inductionOn with
  | tmul x y => simp [IsScalarTower.algebraMap_apply K A (Localization.Away s)]
  | add u v hu hv => simp only [map_add] at hu hv ⊢; rw [hu, hv]

/-- Canonical localization morphism `Localization.Away (⟨s, hs⟩ : C) →ₐ[K] Localization.Away s`. -/
noncomputable def awaySubalgebraMap {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]
    (C : Subalgebra K A) {s : A} (hs : s ∈ C) :
    Localization.Away (⟨s, hs⟩ : C) →ₐ[K] Localization.Away s :=
  Algebra.liftAwayAlgHom (⟨s, hs⟩ : C) ((IsScalarTower.toAlgHom K A (Localization.Away s)).comp
    C.val) (by simpa using IsLocalization.Away.algebraMap_isUnit (S := Localization.Away s) s)

@[simp, grind =] theorem awaySubalgebraMap_algebraMap {K A : Type*} [CommRing K] [CommRing A]
    [Algebra K A] (C : Subalgebra K A) {s : A} (hs : s ∈ C) (c : C) :
    awaySubalgebraMap C hs (algebraMap C (Localization.Away (⟨s, hs⟩ : C)) c) =
      algebraMap A (Localization.Away s) c.1 :=
  Algebra.liftAwayAlgHom_algebraMap _ _ _ c

/-- For any coinvariant subalgebra $C \subseteq A^{\mathrm{co}\,H}$ containing $s$, $C_s$ embeds
into $(A_s)^{\mathrm{co}\,H}$. -/
theorem awaySubalgebraMap_range_le_coinvariants {K H A : Type*} [CommRing K] [CommRing H]
    [Bialgebra K H] [CommRing A] [Algebra K A] [TauCeti.ComoduleAlgebra K H A]
    {C : Subalgebra K A} (hC : C ≤ TauCeti.ComoduleAlgebra.coinvariants K H A)
    {s : A} (hs : s ∈ C) :
    let : TauCeti.ComoduleAlgebra K H (Localization.Away s) :=
      localizationAwayComoduleAlgebra (hC hs)
    (awaySubalgebraMap C hs).range ≤
      TauCeti.ComoduleAlgebra.coinvariants K H (Localization.Away s) := by
  dsimp only; let _ : TauCeti.ComoduleAlgebra K H (Localization.Away s) :=
    localizationAwayComoduleAlgebra (hC hs)
  rw [TauCeti.ComoduleAlgebra.range_le_coinvariants_iff]
  apply AlgHom.toRingHom_injective
  refine IsLocalization.ringHom_ext (Submonoid.powers (⟨s, hs⟩ : C)) (RingHom.ext fun c ↦ ?_)
  change TauCeti.ComoduleAlgebra.coactAlgHom K H (Localization.Away s)
      (awaySubalgebraMap C hs (algebraMap _ _ c)) =
    (Algebra.TensorProduct.includeLeft :
        Localization.Away s →ₐ[K] Localization.Away s ⊗[K] H)
      (awaySubalgebraMap C hs (algebraMap _ _ c))
  rw [awaySubalgebraMap_algebraMap, coactAlgHom_localizationAway_eq,
    localizationAwayCoactHom_algebraMap]
  have hc : TauCeti.ComoduleAlgebra.coactAlgHom K H A c.1 = c.1 ⊗ₜ[K] 1 := by
    rw [TauCeti.ComoduleAlgebra.coactAlgHom_apply]
    exact TauCeti.ComoduleAlgebra.mem_coinvariants.mp (hC c.2)
  rw [hc, Algebra.TensorProduct.map_tmul]
  simp only [IsScalarTower.toAlgHom_apply, AlgHom.id_apply, Algebra.TensorProduct.includeLeft_apply]

/-- For any right $H$-comodule algebra $A$ equivariantly isomorphic to $R \otimes_K H$, the
coinvariant subalgebra $A^{\mathrm{co}\,H}$ equals the image of $R$. -/
theorem coinvariants_eq_range_of_tensor_coaction {K H A R : Type*} [CommRing K] [CommRing H]
    [Bialgebra K H] [CommRing A] [Algebra K A] [TauCeti.ComoduleAlgebra K H A]
    [CommRing R] [Algebra K R] (e : A ≃ₐ[K] R ⊗[K] H)
    (he : (Algebra.TensorProduct.map e.toAlgHom (.id K H)).comp
        (TauCeti.ComoduleAlgebra.coactAlgHom K H A) =
      ((Algebra.TensorProduct.assoc K K K R H H).symm.toAlgHom.comp
        (Algebra.TensorProduct.map (.id K R) (Bialgebra.comulAlgHom K H))).comp e.toAlgHom) :
    TauCeti.ComoduleAlgebra.coinvariants K H A =
      (e.symm.toAlgHom.comp Algebra.TensorProduct.includeLeft).range := by
  apply le_antisymm
  · intro a ha
    have hco : TauCeti.ComoduleAlgebra.coactAlgHom K H A a = a ⊗ₜ[K] 1 := by
      rw [TauCeti.ComoduleAlgebra.coactAlgHom_apply]
      exact TauCeti.ComoduleAlgebra.mem_coinvariants.mp ha
    let r₀ : R := (Algebra.TensorProduct.rid K K R)
      (Algebra.TensorProduct.map (.id K R) (Bialgebra.counitAlgHom K H) (e a))
    refine ⟨r₀, ?_⟩; apply e.injective
    change e (e.symm (r₀ ⊗ₜ[K] 1)) = e a; rw [AlgEquiv.apply_symm_apply]
    let π : (R ⊗[K] H) ⊗[K] H →ₗ[K] R ⊗[K] H :=
      (LinearMap.lTensor R (TensorProduct.lid K H).toLinearMap) ∘ₗ
        (LinearMap.lTensor R ((CoalgebraStruct.counit (R := K) (A := H)).rTensor H)) ∘ₗ
          (TensorProduct.assoc K R H H).toLinearMap
    have hkill : ∀ u : R ⊗[K] H, π (u ⊗ₜ[K] (1 : H)) = ((Algebra.TensorProduct.rid K K R)
        (Algebra.TensorProduct.map (.id K R) (Bialgebra.counitAlgHom K H) u)) ⊗ₜ[K] 1 := fun u ↦ by
      induction u using TensorProduct.inductionOn with
      | tmul r h =>
        dsimp only [π, LinearMap.comp_apply, LinearEquiv.coe_coe]
        rw [TensorProduct.assoc_tmul, LinearMap.lTensor_tmul, LinearMap.rTensor_tmul,
          LinearMap.lTensor_tmul, LinearEquiv.coe_coe, TensorProduct.lid_tmul,
          Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Bialgebra.counitAlgHom_apply,
          Algebra.TensorProduct.rid_tmul, TensorProduct.smul_tmul]
      | add x y hx hy => simp only [TensorProduct.add_tmul, map_add] at hx hy ⊢; rw [hx, hy]
    have hkeep : ∀ u : R ⊗[K] H, π ((Algebra.TensorProduct.assoc K K K R H H).symm
        (Algebra.TensorProduct.map (.id K R) (Bialgebra.comulAlgHom K H) u)) = u := fun u ↦ by
      induction u using TensorProduct.inductionOn with
      | tmul r h =>
        rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Bialgebra.comulAlgHom_apply]
        have hassoc : ∀ z : H ⊗[K] H, (TensorProduct.assoc K R H H)
            ((Algebra.TensorProduct.assoc K K K R H H).symm (r ⊗ₜ[K] z)) = r ⊗ₜ[K] z :=
          fun z ↦ by
            induction z using TensorProduct.inductionOn with
            | tmul x y => simp [Algebra.TensorProduct.assoc_symm_tmul]
            | add u v hu hv => simp only [TensorProduct.tmul_add, map_add] at hu hv ⊢; rw [hu, hv]
        dsimp only [π, LinearMap.comp_apply, LinearEquiv.coe_coe]
        rw [hassoc, LinearMap.lTensor_tmul, Coalgebra.rTensor_counit_comul,
          LinearMap.lTensor_tmul, LinearEquiv.coe_coe, TensorProduct.lid_tmul, one_smul]
      | add x y hx hy => simp only [map_add] at hx hy ⊢; rw [hx, hy]
    have heq : e a ⊗ₜ[K] (1 : H) = (Algebra.TensorProduct.assoc K K K R H H).symm
        (Algebra.TensorProduct.map (.id K R) (Bialgebra.comulAlgHom K H) (e a)) := by
      simpa [hco] using DFunLike.congr_fun he a
    exact (hkill (e a)).symm.trans ((congr_arg π heq).trans (hkeep (e a)))
  · rw [TauCeti.ComoduleAlgebra.range_le_coinvariants_iff]
    apply AlgHom.ext; intro r
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, Algebra.TensorProduct.includeLeft_apply]
    let eT : A ⊗[K] H ≃ₐ[K] (R ⊗[K] H) ⊗[K] H := Algebra.TensorProduct.congr e AlgEquiv.refl
    apply eT.injective
    have hmap (z : A ⊗[K] H) : eT z = Algebra.TensorProduct.map e.toAlgHom (.id K H) z := by
      induction z using TensorProduct.inductionOn with
      | tmul x y => rfl | add u v hu hv => simp [map_add, hu, hv]
    rw [hmap, ← AlgHom.comp_apply, he, AlgHom.comp_apply, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]
    have hlhs : (Algebra.TensorProduct.assoc K K K R H H).symm ((Algebra.TensorProduct.map
        (.id K R) (Bialgebra.comulAlgHom K H)) (e (e.symm (r ⊗ₜ[K] 1)))) =
        (r ⊗ₜ[K] (1 : H)) ⊗ₜ[K] (1 : H) := by
      rw [AlgEquiv.apply_symm_apply, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_one,
        Algebra.TensorProduct.one_def, Algebra.TensorProduct.assoc_symm_tmul]
    simpa [eT] using hlhs

end GeneralAwayComodule
end LocalizedSliceInvariant
end Papers.arxiv_2108_06864
end

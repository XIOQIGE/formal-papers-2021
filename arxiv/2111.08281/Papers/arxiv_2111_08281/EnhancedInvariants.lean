module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Bin Liu,
"Invariants and dualities of a certain parabolic group",
arXiv:2111.08281 (v1), https://arxiv.org/abs/2111.08281.
Original paper copyright (c) 2021 Bin Liu, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized
in Lean 4; no endorsement by the original author is implied.
See README.md.
-/

public import Mathlib.LinearAlgebra.PiTensorProduct.Dual
public import Mathlib.RepresentationTheory.Invariants
public import Papers.arxiv_2111_08281.MainTheorem
public import TauCeti.RepresentationTheory.LinHom.Basic
public import TauCeti.RepresentationTheory.Tensor.Pi.Basic

import Mathlib.LinearAlgebra.Contraction
import TauCeti.RepresentationTheory.AsAlgebraHom

/-!
# Enhanced Tensor Invariants (`arXiv:2111.08281v1`, §3)

This module formalizes Section 3 of Bin Liu, *Invariants and dualities of a certain parabolic
group* (`arXiv:2111.08281v1`, `main.tex`, lines 485–503):

1. **Mixed tensor representation and natural isomorphism $T$**:
   given the natural parabolic action $\rho_P$ of $P := \underline{\mathrm{GL}(V)} \rtimes
   \mathbf{G}_m$ (`parabolicSubgroup k V`) on $\underline{V}$, its tensor-power representation
   $\Phi|_P$ on $\underline{V}^{\otimes r}$ and dual tensor-power representation
   $(\Phi|_P)^*$ on $\underline{V}^{*\otimes r}$ combine into the mixed tensor representation
   `mixedTensorRep k V r` on $\underline{V}^{\otimes r} \otimes_k \underline{V}^{*\otimes r}$.
   Via `PiTensorProduct.dualDistribEquiv`, `TensorProduct.comm`, and
   `Representation.Equiv.dualTensorHomOfProjective`, we construct the natural $P$-module
   isomorphism
   $$T : \underline{V}^{\otimes r} \otimes_k \underline{V}^{*\otimes r} \xrightarrow{\sim}
   \mathrm{End}_k(\underline{V}^{\otimes r})$$
   (`mixedTensorEquivEnd`), identifying the $P$-invariant subspace
   $(\underline{V}^{\otimes r} \otimes_k \underline{V}^{*\otimes r})^P$ with
   $\mathrm{End}_P(\underline{V}^{\otimes r})$.
2. **Mixed basis tensors $C_\sigma$ (eq. `(3.1)`)**:
   given a basis $b = \{\eta_1, \dots, \eta_n\}$ of $V$ and its extension
   $\{\eta_1, \dots, \eta_n, \eta\}$ to $\underline{V}$, we define for $\sigma \in \mathfrak{S}_r$
   the mixed tensor
   $$C_\sigma := \sum_{\mathbf{i} \in (\mathrm{Fin}\,(n+1))^r}
   \eta_{\sigma \cdot \mathbf{i}} \otimes \eta_{\mathbf{i}}^* \in
   \underline{V}^{\otimes r} \otimes_k \underline{V}^{*\otimes r}$$
   (`mixedPermTensor b r σ`) where $(\sigma \cdot \mathbf{i})(j) = \mathbf{i}(\sigma^{-1}(j))$,
   and prove $T(C_\sigma) = \Psi(\sigma)$ (`mixedTensorEquivEnd_mixedPermTensor`).
3. **Propositions 3.1 and 3.2**:
   - **Proposition 3.1 (`\label{A inv}`, `[BYY, Proposition 5.5]`)**: when
     $D(n,r)^V = k[\Psi(\mathfrak{S}_r)]$ (under parabolic Schur–Weyl duality), the space of
     $P$-invariants in $\underline{V}^{\otimes r} \otimes_k \underline{V}^{*\otimes r}$ is
     spanned by $\{C_\sigma \mid \sigma \in \mathfrak{S}_r\}$
     (`invariants_mixedTensorRep_eq_span_of_parabolicInvariantsDDHA_eq`).
   - **Proposition 3.2**: when $r \le n = \dim_k V$ (over an infinite field with $(r!) \neq 0$,
     and in particular in characteristic zero / over $\mathbb{C}$), the space of $P$-invariants
     in $\underline{V}^{\otimes r} \otimes_k \underline{V}^{*\otimes r}$ is spanned by
     $\{C_\sigma \mid \sigma \in \mathfrak{S}_r\}$
     (`invariants_mixedTensorRep_eq_span`, `invariants_mixedTensorRep_eq_span_of_charZero`).
   - We also show that $C_\sigma$ is independent of the choice of basis $b$, and that
     $\{C_\sigma \mid \sigma \in \mathfrak{S}_r\}$ is linearly independent when $r \le n + 1$
     (hence a basis of the $P$-invariants when $r \le n$).

## Main declarations

- `Papers.arxiv_2111_08281.parabolicEnhancedRep`,
  `Papers.arxiv_2111_08281.parabolicTensorRep`,
  `Papers.arxiv_2111_08281.parabolicDualTensorRep`,
  `Papers.arxiv_2111_08281.mixedTensorRep`: representations of `parabolicSubgroup k V` on
  $\underline{V}$, $\underline{V}^{\otimes r}$, $\underline{V}^{*\otimes r}$, and
  $\underline{V}^{\otimes r} \otimes_k \underline{V}^{*\otimes r}$.
- `Papers.arxiv_2111_08281.mixedTensorEquivEnd`: the natural $P$-module equivalence
  $T : \underline{V}^{\otimes r} \otimes_k \underline{V}^{*\otimes r} \simeq_P
  \mathrm{End}_k(\underline{V}^{\otimes r})$.
- `Papers.arxiv_2111_08281.mixedPermTensor`: the mixed tensor
  $C_\sigma = \sum_{\mathbf{i}} \eta_{\sigma \cdot \mathbf{i}} \otimes \eta_{\mathbf{i}}^*$
  (eq. `(3.1)`).
- `Papers.arxiv_2111_08281.mixedTensorEquivEnd_mixedPermTensor`: $T(C_\sigma) = \Psi(\sigma)$.
- `Papers.arxiv_2111_08281.invariants_mixedTensorRep_eq_span_of_parabolicInvariantsDDHA_eq`:
  Proposition 3.1 (`\label{A inv}`, `[BYY, Proposition 5.5]`).
- `Papers.arxiv_2111_08281.invariants_mixedTensorRep_eq_span`,
  `Papers.arxiv_2111_08281.invariants_mixedTensorRep_eq_span_of_charZero`: Proposition 3.2.
- `Papers.arxiv_2111_08281.linearIndependent_mixedPermTensor`: linear independence of
  $\{C_\sigma\}$ when $r \le n + 1$.

## Source correspondence

- `main.tex` (`arXiv:2111.08281v1`, Section 3 lines 485–503):
  - Line 486 (isomorphism $T$): `mixedTensorRep`, `mixedTensorEquivEnd`.
  - Eq. `(3.1)` (`\label{C}`, lines 490–493): `mixedPermTensor`,
    `mixedTensorEquivEnd_mixedPermTensor`.
  - Proposition 3.1 (`\label{A inv}`, `[BYY, Proposition 5.5]`, lines 495–497):
    `invariants_mixedTensorRep_eq_span_of_parabolicInvariantsDDHA_eq`.
  - Proposition 3.2 (lines 501–503): `invariants_mixedTensorRep_eq_span`,
    `invariants_mixedTensorRep_eq_span_of_charZero`.
-/

@[expose] public section

open scoped _root_.TensorProduct Nat

namespace Papers.arxiv_2111_08281

/-! ### 1. Mixed Tensor Representation and Natural $P$-Equivalence $T$ -/

section MixedTensorRep

variable (k V : Type*) [CommRing k] [AddCommGroup V] [Module k V] (r : ℕ)

/-- The natural representation of `parabolicSubgroup k V` on $\underline{V}$. -/
def parabolicEnhancedRep :
    Representation k (parabolicSubgroup k V) (EnhancedSpace k V) :=
  (naturalGLRep k (EnhancedSpace k V)).comp (parabolicSubgroup k V).subtype

lemma parabolicEnhancedRep_def :
    parabolicEnhancedRep k V =
      (naturalGLRep k (EnhancedSpace k V)).comp (parabolicSubgroup k V).subtype := rfl

@[simp]
lemma parabolicEnhancedRep_apply (g : parabolicSubgroup k V) (x : EnhancedSpace k V) :
    parabolicEnhancedRep k V g x =
      ((g : LinearMap.GeneralLinearGroup k (EnhancedSpace k V)) :
        EnhancedSpace k V →ₗ[k] EnhancedSpace k V) x := rfl

/-- The diagonal tensor-power representation $\Phi|_P$ of `parabolicSubgroup k V` on
$\underline{V}^{\otimes r}$. -/
noncomputable def parabolicTensorRep :
    Representation k (parabolicSubgroup k V) (⨂[k] _ : Fin r, EnhancedSpace k V) :=
  (phiRep k V r).comp (parabolicSubgroup k V).subtype

lemma parabolicTensorRep_def :
    parabolicTensorRep k V r = (phiRep k V r).comp (parabolicSubgroup k V).subtype := rfl

@[simp]
lemma parabolicTensorRep_apply (g : parabolicSubgroup k V) :
    parabolicTensorRep k V r g = phiRep k V r g.1 := rfl

/-- The dual tensor-power representation of `parabolicSubgroup k V` on
$\underline{V}^{*\otimes r} = \bigotimes_{i=1}^r \underline{V}^*$. -/
noncomputable def parabolicDualTensorRep :
    Representation k (parabolicSubgroup k V)
      (⨂[k] _ : Fin r, Module.Dual k (EnhancedSpace k V)) :=
  Representation.piTensorProduct (fun _ : Fin r ↦ (parabolicEnhancedRep k V).dual)

lemma parabolicDualTensorRep_def :
    parabolicDualTensorRep k V r =
      Representation.piTensorProduct (fun _ : Fin r ↦ (parabolicEnhancedRep k V).dual) := rfl

@[simp]
lemma parabolicDualTensorRep_apply_tprod (g : parabolicSubgroup k V)
    (f : Fin r → Module.Dual k (EnhancedSpace k V)) :
    parabolicDualTensorRep k V r g (PiTensorProduct.tprod k f) =
      PiTensorProduct.tprod k (fun i ↦ (parabolicEnhancedRep k V).dual g (f i)) := by
  rw [parabolicDualTensorRep_def, Representation.piTensorProduct_apply,
    PiTensorProduct.map_tprod]

/-- The mixed tensor representation of `parabolicSubgroup k V` on
$\underline{V}^{\otimes r} \otimes_k \underline{V}^{*\otimes r}$. -/
noncomputable def mixedTensorRep :
    Representation k (parabolicSubgroup k V)
      ((⨂[k] _ : Fin r, EnhancedSpace k V) ⊗[k]
        (⨂[k] _ : Fin r, Module.Dual k (EnhancedSpace k V))) :=
  (parabolicTensorRep k V r).tprod (parabolicDualTensorRep k V r)

lemma mixedTensorRep_def :
    mixedTensorRep k V r =
      (parabolicTensorRep k V r).tprod (parabolicDualTensorRep k V r) := rfl

@[simp]
lemma mixedTensorRep_apply_tmul (g : parabolicSubgroup k V)
    (x : ⨂[k] _ : Fin r, EnhancedSpace k V)
    (y : ⨂[k] _ : Fin r, Module.Dual k (EnhancedSpace k V)) :
    mixedTensorRep k V r g (x ⊗ₜ[k] y) =
      parabolicTensorRep k V r g x ⊗ₜ[k] parabolicDualTensorRep k V r g y := rfl

/-- The canonical identification `PiTensorProduct.dualDistribEquiv` intertwines
`parabolicDualTensorRep k V r` with `(parabolicTensorRep k V r).dual`. -/
noncomputable def parabolicDualTensorEquiv [Module.Finite k V] [Module.Free k V] :
    (parabolicDualTensorRep k V r).Equiv (parabolicTensorRep k V r).dual :=
  Representation.Equiv.mk (PiTensorProduct.dualDistribEquiv (R := k)
    (M := fun _ : Fin r ↦ EnhancedSpace k V)) fun g ↦ by
    apply LinearMap.ext; intro y
    induction y using PiTensorProduct.induction_on with
    | smul_tprod c f =>
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, map_smul]
      congr 1
      apply LinearMap.ext; intro x
      induction x using PiTensorProduct.induction_on with
      | smul_tprod d v =>
        simp only [map_smul, parabolicDualTensorRep_apply_tprod, Representation.dual_apply,
          Module.Dual.transpose_apply, parabolicTensorRep_apply, glTensorPowerRep_apply]
        congr 1
        change PiTensorProduct.dualDistrib
            (PiTensorProduct.tprod k fun i ↦ (parabolicEnhancedRep k V g⁻¹).dualMap (f i))
            (PiTensorProduct.tprod k v) =
          PiTensorProduct.dualDistrib (PiTensorProduct.tprod k f)
            (PiTensorProduct.map (fun _ : Fin r ↦ (↑g.1⁻¹ : _ →ₗ[k] _))
              (PiTensorProduct.tprod k v))
        rw [PiTensorProduct.map_tprod, PiTensorProduct.dualDistrib_apply,
          PiTensorProduct.dualDistrib_apply]
        rfl
      | add x₁ x₂ hx₁ hx₂ =>
        simp only [map_add] at hx₁ hx₂ ⊢
        rw [hx₁, hx₂]
    | add y₁ y₂ hy₁ hy₂ =>
      simp only [LinearMap.comp_apply, map_add] at hy₁ hy₂ ⊢
      rw [hy₁, hy₂]

@[simp]
theorem parabolicDualTensorEquiv_apply [Module.Finite k V] [Module.Free k V]
    (y : ⨂[k] _ : Fin r, Module.Dual k (EnhancedSpace k V)) :
    parabolicDualTensorEquiv k V r y = PiTensorProduct.dualDistrib y := rfl

/-- The natural `parabolicSubgroup k V`-module isomorphism
$T : \underline{V}^{\otimes r} \otimes_k \underline{V}^{*\otimes r} \xrightarrow{\sim}
\mathrm{End}_k(\underline{V}^{\otimes r})$. -/
noncomputable def mixedTensorEquivEnd [Module.Finite k V] [Module.Free k V] :
    (mixedTensorRep k V r).Equiv
      (Representation.linHom (parabolicTensorRep k V r) (parabolicTensorRep k V r)) := by
  have _ : Module.Free k (⨂[k] _ : Fin r, EnhancedSpace k V) :=
    Module.Free.of_basis (_root_.Basis.piTensorProduct
      fun _ : Fin r ↦ Module.Free.chooseBasis k (EnhancedSpace k V))
  have _ : Module.Finite k (⨂[k] _ : Fin r, EnhancedSpace k V) :=
    Module.Finite.of_basis (_root_.Basis.piTensorProduct
      fun _ : Fin r ↦ Module.Free.chooseBasis k (EnhancedSpace k V))
  let e1 : (mixedTensorRep k V r).Equiv
      ((parabolicTensorRep k V r).tprod (parabolicTensorRep k V r).dual) :=
    Representation.Equiv.mk
      (TensorProduct.congr (LinearEquiv.refl k _) (parabolicDualTensorEquiv k V r).toLinearEquiv)
      fun g ↦ by
        refine TensorProduct.ext' fun x y ↦ ?_
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.congr_tmul,
          LinearEquiv.refl_apply, mixedTensorRep_apply_tmul, Representation.tprod_apply,
          TensorProduct.map_tmul]
        congr 1
        exact LinearMap.congr_fun ((parabolicDualTensorEquiv k V r).isIntertwining' g) y
  let e2 : ((parabolicTensorRep k V r).tprod (parabolicTensorRep k V r).dual).Equiv
      ((parabolicTensorRep k V r).dual.tprod (parabolicTensorRep k V r)) :=
    Representation.Equiv.mk (TensorProduct.comm k _ _) fun g ↦ by
      refine TensorProduct.ext' fun x y ↦ ?_
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.comm_tmul,
        Representation.tprod_apply, TensorProduct.map_tmul]
  exact (e1.trans e2).trans
    (Representation.Equiv.dualTensorHomOfProjective
      (parabolicTensorRep k V r) (parabolicTensorRep k V r))

/-- Explicit action of `mixedTensorEquivEnd` on pure tensors:
$T(x \otimes \alpha)(z) = (\mathrm{dualDistrib}\,\alpha)(z) \cdot x$. -/
@[simp]
theorem mixedTensorEquivEnd_apply_tmul [Module.Finite k V] [Module.Free k V]
    (x : ⨂[k] _ : Fin r, EnhancedSpace k V)
    (α : ⨂[k] _ : Fin r, Module.Dual k (EnhancedSpace k V))
    (z : ⨂[k] _ : Fin r, EnhancedSpace k V) :
    mixedTensorEquivEnd k V r (x ⊗ₜ[k] α) z = PiTensorProduct.dualDistrib α z • x := by
  simp only [mixedTensorEquivEnd, Representation.Equiv.trans_apply, Representation.Equiv.mk_apply,
    TensorProduct.congr_tmul, LinearEquiv.refl_apply, TensorProduct.comm_tmul,
    Representation.Equiv.dualTensorHomOfProjective_apply, dualTensorHom_apply]
  rfl

/-- A linear endomorphism belongs to the invariants of
`linHom parabolicTensorRep parabolicTensorRep` if and only if it belongs to the centralizer of
`parabolicSubgroup k V`. -/
theorem mem_invariants_linHom_parabolicTensorRep_iff
    {f : Module.End k (⨂[k] _ : Fin r, EnhancedSpace k V)} :
    f ∈ (Representation.linHom (parabolicTensorRep k V r)
        (parabolicTensorRep k V r)).invariants ↔
      f ∈ Subalgebra.centralizer k (phiRep k V r '' (parabolicSubgroup k V : Set _)) := by
  rw [Representation.mem_invariants, Subalgebra.mem_centralizer_iff]
  refine ⟨fun hf _ ⟨g, hg, hgf⟩ ↦ ?_, fun hf g ↦ ?_⟩
  · subst hgf
    have h1 : phiRep k V r g * f * phiRep k V r g⁻¹ = f := hf ⟨g, hg⟩
    calc phiRep k V r g * f
        = (phiRep k V r g * f) * (phiRep k V r g⁻¹ * phiRep k V r g) := by
          rw [← map_mul, inv_mul_cancel, map_one, mul_one]
      _ = (phiRep k V r g * f * phiRep k V r g⁻¹) * phiRep k V r g := by
          rw [← mul_assoc]
      _ = f * phiRep k V r g := by rw [h1]
  · have hcomm : phiRep k V r g.1 * f = f * phiRep k V r g.1 := hf _ ⟨g.1, g.2, rfl⟩
    change phiRep k V r g.1 * f * phiRep k V r g.1⁻¹ = f
    rw [hcomm, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]

/-- Under `mixedTensorEquivEnd`, the $P$-invariant subspace of
$\underline{V}^{\otimes r} \otimes_k \underline{V}^{*\otimes r}$ corresponds to the centralizer
of $P$ in $\mathrm{End}_k(\underline{V}^{\otimes r})$. -/
theorem map_invariants_mixedTensorEquivEnd [Module.Finite k V] [Module.Free k V] :
    Submodule.map (mixedTensorEquivEnd k V r).toLinearMap (mixedTensorRep k V r).invariants =
      (Subalgebra.centralizer k (phiRep k V r '' (parabolicSubgroup k V : Set _))).toSubmodule := by
  ext f
  rw [Submodule.mem_map]
  refine ⟨?_, ?_⟩
  · rintro ⟨t, ht, rfl⟩
    change mixedTensorEquivEnd k V r t ∈ Subalgebra.centralizer k _
    rw [← mem_invariants_linHom_parabolicTensorRep_iff, Representation.mem_invariants]
    intro g
    have hint : mixedTensorEquivEnd k V r (mixedTensorRep k V r g t) =
        (Representation.linHom (parabolicTensorRep k V r) (parabolicTensorRep k V r)) g
          (mixedTensorEquivEnd k V r t) :=
      LinearMap.congr_fun ((mixedTensorEquivEnd k V r).isIntertwining' g) t
    rw [← hint, (Representation.mem_invariants _ _).mp ht g]
  · intro hf
    refine ⟨(mixedTensorEquivEnd k V r).symm f, ?_,
      (mixedTensorEquivEnd k V r).apply_symm_apply f⟩
    rw [Representation.mem_invariants]
    intro g
    apply (mixedTensorEquivEnd k V r).injective
    have hint : mixedTensorEquivEnd k V r
          (mixedTensorRep k V r g ((mixedTensorEquivEnd k V r).symm f)) =
        (Representation.linHom (parabolicTensorRep k V r) (parabolicTensorRep k V r)) g
          (mixedTensorEquivEnd k V r ((mixedTensorEquivEnd k V r).symm f)) :=
      LinearMap.congr_fun ((mixedTensorEquivEnd k V r).isIntertwining' g)
        ((mixedTensorEquivEnd k V r).symm f)
    change mixedTensorEquivEnd k V r
        (mixedTensorRep k V r g ((mixedTensorEquivEnd k V r).symm f)) =
      mixedTensorEquivEnd k V r ((mixedTensorEquivEnd k V r).symm f)
    rw [hint, (mixedTensorEquivEnd k V r).apply_symm_apply]
    exact (Representation.mem_invariants _ _).mp
      ((mem_invariants_linHom_parabolicTensorRep_iff k V r).mpr hf) g

end MixedTensorRep

/-! ### 2. Mixed Permutation Tensors $C_\sigma$ (eq. `(3.1)`) and Propositions 3.1–3.2 -/

section MixedPermTensors

variable {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V] {n : ℕ}

/-- The mixed tensor $C_\sigma := \sum_{\mathbf{i} \in (\mathrm{Fin}\,(n+1))^r}
\eta_{\sigma \cdot \mathbf{i}} \otimes \eta_{\mathbf{i}}^* \in
\underline{V}^{\otimes r} \otimes_k \underline{V}^{*\otimes r}$ associated to a basis $b$ of $V$
and a permutation $\sigma \in \mathfrak{S}_r$, where
$(\sigma \cdot \mathbf{i})(j) = \mathbf{i}(\sigma^{-1}(j))$. -/
noncomputable def mixedPermTensor (b : Module.Basis (Fin n) k V) (r : ℕ)
    (σ : Equiv.Perm (Fin r)) :
    (⨂[k] _ : Fin r, EnhancedSpace k V) ⊗[k]
      (⨂[k] _ : Fin r, Module.Dual k (EnhancedSpace k V)) :=
  ∑ idx : Fin r → Fin (n + 1),
    (PiTensorProduct.tprod k fun j : Fin r ↦ EnhancedSpace.finBasis b (idx (σ⁻¹ j))) ⊗ₜ[k]
      (PiTensorProduct.tprod k fun j : Fin r ↦ (EnhancedSpace.finBasis b).dualBasis (idx j))

lemma mixedPermTensor_def (b : Module.Basis (Fin n) k V) (r : ℕ) (σ : Equiv.Perm (Fin r)) :
    mixedPermTensor b r σ =
      ∑ idx : Fin r → Fin (n + 1),
        (PiTensorProduct.tprod k fun j : Fin r ↦ EnhancedSpace.finBasis b (idx (σ⁻¹ j))) ⊗ₜ[k]
          (PiTensorProduct.tprod k fun j : Fin r ↦
            (EnhancedSpace.finBasis b).dualBasis (idx j)) := by rfl

/-- The isomorphism $T$ sends $C_\sigma$ to the permutation operator $\Psi(\sigma)$. -/
theorem mixedTensorEquivEnd_mixedPermTensor (b : Module.Basis (Fin n) k V) (r : ℕ)
    (σ : Equiv.Perm (Fin r)) :
    let _ : Module.Finite k V := Module.Finite.of_basis b
    let _ : Module.Free k V := Module.Free.of_basis b
    mixedTensorEquivEnd k V r (mixedPermTensor b r σ) = psiRep k V r σ := by
  classical
  have _ : Module.Finite k V := Module.Finite.of_basis b
  have _ : Module.Free k V := Module.Free.of_basis b
  let B := _root_.Basis.piTensorProduct (fun _ : Fin r ↦ EnhancedSpace.finBasis b)
  apply B.ext; intro idx₀
  rw [mixedPermTensor_def, map_sum, LinearMap.sum_apply]
  have hterm : ∀ idx : Fin r → Fin (n + 1),
      mixedTensorEquivEnd k V r
        ((PiTensorProduct.tprod k fun j ↦ EnhancedSpace.finBasis b (idx (σ⁻¹ j))) ⊗ₜ[k]
          (PiTensorProduct.tprod k fun j ↦ (EnhancedSpace.finBasis b).dualBasis (idx j)))
        (B idx₀) =
      if idx = idx₀ then
        PiTensorProduct.tprod k fun j : Fin r ↦ EnhancedSpace.finBasis b (idx₀ (σ⁻¹ j))
      else 0 := fun idx ↦ by
    rw [mixedTensorEquivEnd_apply_tmul]
    change PiTensorProduct.dualDistrib
        (PiTensorProduct.tprod k fun j ↦ (EnhancedSpace.finBasis b).dualBasis (idx j))
        (_root_.Basis.piTensorProduct (fun _ : Fin r ↦ EnhancedSpace.finBasis b) idx₀) •
      (PiTensorProduct.tprod k fun j ↦ EnhancedSpace.finBasis b (idx (σ⁻¹ j))) = _
    rw [_root_.Basis.piTensorProduct_apply, PiTensorProduct.dualDistrib_apply]
    have hprod : (∏ j : Fin r,
        (EnhancedSpace.finBasis b).dualBasis (idx j) (EnhancedSpace.finBasis b (idx₀ j))) =
        if idx = idx₀ then (1 : k) else 0 := by
      have hcoord : ∀ j : Fin r,
          (EnhancedSpace.finBasis b).dualBasis (idx j) (EnhancedSpace.finBasis b (idx₀ j)) =
            if idx j = idx₀ j then (1 : k) else 0 := fun j ↦ by
        rw [Module.Basis.dualBasis_apply_self]
        by_cases h : idx j = idx₀ j
        · simp [h]
        · simp [h, Ne.symm h]
      rw [Finset.prod_congr rfl (fun j _ ↦ hcoord j)]
      by_cases hEq : idx = idx₀
      · subst hEq
        simp
      · rw [ite_eq_right hEq]
        have hex : ∃ j : Fin r, idx j ≠ idx₀ j := by
          by_contra h
          push Not at h
          exact hEq (funext h)
        obtain ⟨j, hj⟩ := hex
        exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)
    rw [hprod]
    by_cases hEq : idx = idx₀
    · subst hEq; simp
    · simp [hEq]
  rw [Finset.sum_congr rfl (fun idx _ ↦ hterm idx), Finset.sum_ite_eq',
    ite_eq_left (Finset.mem_univ idx₀)]
  change PiTensorProduct.tprod k (fun j : Fin r ↦ EnhancedSpace.finBasis b (idx₀ (σ⁻¹ j))) =
    psiRep k V r σ (_root_.Basis.piTensorProduct (fun _ : Fin r ↦ EnhancedSpace.finBasis b) idx₀)
  rw [_root_.Basis.piTensorProduct_apply, permTensorRep_apply, LinearEquiv.coe_toLinearMap,
    PiTensorProduct.reindex_tprod]
  rfl

/-- $C_\sigma$ is basis-independent: any two bases $b_1, b_2$ of $V$ yield the same tensor
$C_\sigma$. -/
theorem mixedPermTensor_eq_of_basis {n₁ n₂ : ℕ}
    (b₁ : Module.Basis (Fin n₁) k V) (b₂ : Module.Basis (Fin n₂) k V) (r : ℕ)
    (σ : Equiv.Perm (Fin r)) :
    mixedPermTensor b₁ r σ = mixedPermTensor b₂ r σ := by
  have _ : Module.Finite k V := Module.Finite.of_basis b₁
  have _ : Module.Free k V := Module.Free.of_basis b₁
  apply (mixedTensorEquivEnd k V r).injective
  change mixedTensorEquivEnd k V r (mixedPermTensor b₁ r σ) =
    mixedTensorEquivEnd k V r (mixedPermTensor b₂ r σ)
  rw [mixedTensorEquivEnd_mixedPermTensor b₁ r σ, mixedTensorEquivEnd_mixedPermTensor b₂ r σ]

/-- Every $C_\sigma$ is invariant under `parabolicSubgroup k V`. -/
theorem mixedPermTensor_mem_invariants (b : Module.Basis (Fin n) k V) (r : ℕ)
    (σ : Equiv.Perm (Fin r)) :
    mixedPermTensor b r σ ∈ (mixedTensorRep k V r).invariants := by
  have _ : Module.Finite k V := Module.Finite.of_basis b
  have _ : Module.Free k V := Module.Free.of_basis b
  have hmem : psiRep k V r σ ∈
      (Subalgebra.centralizer k (phiRep k V r '' (parabolicSubgroup k V : Set _))).toSubmodule := by
    change psiRep k V r σ ∈ Subalgebra.centralizer k _
    rw [Subalgebra.mem_centralizer_iff]
    rintro _ ⟨g, _, rfl⟩
    exact (commute_permTensorRep_glTensorPowerRep k (EnhancedSpace k V) r σ g).symm.eq
  rw [← map_invariants_mixedTensorEquivEnd] at hmem
  obtain ⟨t, ht, hEq⟩ := Submodule.mem_map.mp hmem
  have htEq : t = mixedPermTensor b r σ := by
    apply (mixedTensorEquivEnd k V r).injective
    change mixedTensorEquivEnd k V r t = mixedTensorEquivEnd k V r (mixedPermTensor b r σ)
    rw [mixedTensorEquivEnd_mixedPermTensor]
    exact hEq
  exact htEq ▸ ht

/-- Over any commutative ring $k$, if $V$ has a finite basis $b$ of size $n$,
$\mathrm{End}_P(\underline{V}^{\otimes r}) = D(n,r)^V$, and
$D(n,r)^V = k[\Psi(\mathfrak{S}_r)]$, then the space of $P$-invariants in
$\underline{V}^{\otimes r} \otimes_k \underline{V}^{*\otimes r}$ is spanned by
$\{C_\sigma \mid \sigma \in \mathfrak{S}_r\}$. -/
theorem invariants_mixedTensorRep_eq_span_of_parabolicInvariantsDDHA_eq
    (b : Module.Basis (Fin n) k V) (r : ℕ)
    (hpar : Subalgebra.centralizer k (phiRep k V r '' (parabolicSubgroup k V : Set _)) =
      parabolicInvariantsDDHA k V r)
    (hconj : parabolicInvariantsDDHA k V r = (psiRep k V r).asAlgebraHom.range) :
    (mixedTensorRep k V r).invariants =
      Submodule.span k (Set.range (mixedPermTensor b r)) := by
  have _ : Module.Finite k V := Module.Finite.of_basis b
  have _ : Module.Free k V := Module.Free.of_basis b
  have hmap_span :
      Submodule.map (mixedTensorEquivEnd k V r).toLinearMap
        (Submodule.span k (Set.range (mixedPermTensor b r))) =
      (psiRep k V r).asAlgebraHom.range.toSubmodule := by
    rw [Submodule.map_span, ← Set.range_comp]
    have hcomp : (mixedTensorEquivEnd k V r).toLinearMap ∘ mixedPermTensor b r = psiRep k V r := by
      funext σ
      exact mixedTensorEquivEnd_mixedPermTensor b r σ
    rw [hcomp, Representation.toSubmodule_range_asAlgebraHom]
  have hmap_eq :
      Submodule.map (mixedTensorEquivEnd k V r).toLinearMap (mixedTensorRep k V r).invariants =
      Submodule.map (mixedTensorEquivEnd k V r).toLinearMap
        (Submodule.span k (Set.range (mixedPermTensor b r))) := by
    rw [map_invariants_mixedTensorEquivEnd, hpar, hconj, hmap_span]
  ext t
  constructor
  · intro ht
    have h1 : mixedTensorEquivEnd k V r t ∈
        Submodule.map (mixedTensorEquivEnd k V r).toLinearMap
          (Submodule.span k (Set.range (mixedPermTensor b r))) := by
      rw [← hmap_eq]
      exact Submodule.mem_map_of_mem ht
    obtain ⟨u, hu, huEq⟩ := Submodule.mem_map.mp h1
    have htu : u = t := (mixedTensorEquivEnd k V r).injective huEq
    exact htu ▸ hu
  · intro ht
    have h1 : mixedTensorEquivEnd k V r t ∈
        Submodule.map (mixedTensorEquivEnd k V r).toLinearMap
          (mixedTensorRep k V r).invariants := by
      rw [hmap_eq]
      exact Submodule.mem_map_of_mem ht
    obtain ⟨u, hu, huEq⟩ := Submodule.mem_map.mp h1
    have htu : u = t := (mixedTensorEquivEnd k V r).injective huEq
    exact htu ▸ hu

end MixedPermTensors

section MixedPermTensorsField

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] {n r : ℕ}

/-- Over an infinite field $k$ with $(r!) \neq 0$, if $V$ has a finite basis $b$ of size $n$ and
$D(n,r)^V = k[\Psi(\mathfrak{S}_r)]$, then the space of $P$-invariants in
$\underline{V}^{\otimes r} \otimes_k \underline{V}^{*\otimes r}$ is spanned by
$\{C_\sigma \mid \sigma \in \mathfrak{S}_r\}$. -/
theorem invariants_mixedTensorRep_eq_span_of_ddha_eq
    [Infinite k] [NeZero (r ! : k)]
    (b : Module.Basis (Fin n) k V)
    (hconj : parabolicInvariantsDDHA k V r = (psiRep k V r).asAlgebraHom.range) :
    (mixedTensorRep k V r).invariants =
      Submodule.span k (Set.range (mixedPermTensor b r)) := by
  have _ : FiniteDimensional k V := Module.Finite.of_basis b
  exact invariants_mixedTensorRep_eq_span_of_parabolicInvariantsDDHA_eq b r
    centralizer_parabolicSubgroup_eq_parabolicInvariantsDDHA hconj

/-- Over an infinite field $k$ with $(r!) \neq 0$, if $V$ has a finite basis $b$ of size
$n \ge r$, then the space of $P$-invariants in
$\underline{V}^{\otimes r} \otimes_k \underline{V}^{*\otimes r}$ is spanned by
$\{C_\sigma \mid \sigma \in \mathfrak{S}_r\}$. -/
theorem invariants_mixedTensorRep_eq_span
    [Infinite k] [NeZero (r ! : k)]
    (b : Module.Basis (Fin n) k V) (hr : r ≤ n) :
    (mixedTensorRep k V r).invariants =
      Submodule.span k (Set.range (mixedPermTensor b r)) :=
  invariants_mixedTensorRep_eq_span_of_ddha_eq b (parabolicInvariantsDDHA_eq_psiRep_range b hr)

/-- Over a characteristic-zero field $k$, if $V$ has a finite basis $b$ of size $n \ge r$, then the
space of $(\underline{\mathrm{GL}(V)} \rtimes \mathbf{G}_m)$-invariants in
$\underline{V}^{\otimes r} \otimes_k \underline{V}^{*\otimes r}$ is spanned by
$\{C_\sigma \mid \sigma \in \mathfrak{S}_r\}$. -/
theorem invariants_mixedTensorRep_eq_span_of_charZero
    [CharZero k] (b : Module.Basis (Fin n) k V) (hr : r ≤ n) :
    (mixedTensorRep k V r).invariants =
      Submodule.span k (Set.range (mixedPermTensor b r)) := by
  have _ : Infinite k := Infinite.of_injective (Nat.cast : ℕ → k) Nat.cast_injective
  have _ : NeZero (r ! : k) := ⟨Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)⟩
  exact invariants_mixedTensorRep_eq_span b hr

/-- Linear independence of $\{C_\sigma \mid \sigma \in \mathfrak{S}_r\}$ when $r \le n + 1$
(in particular when $r \le n$), so $\{C_\sigma\}$ forms a basis of the $P$-invariant subspace. -/
theorem linearIndependent_mixedPermTensor
    (b : Module.Basis (Fin n) k V) (hr : r ≤ n + 1) :
    LinearIndependent k (mixedPermTensor b r) := by
  classical
  have _ : FiniteDimensional k V := Module.Finite.of_basis b
  have hfin : Module.finrank k (EnhancedSpace k V) = n + 1 := by
    rw [finrank_enhancedSpace, Module.finrank_eq_card_basis b, Fintype.card_fin]
  have hinj : Function.Injective (psiRep k V r).asAlgebraHom :=
    permTensorRep_asAlgebraHom_injective_of_le (hfin ▸ hr)
  rw [Fintype.linearIndependent_iff]
  intro c hc σ
  have hmap := congrArg (mixedTensorEquivEnd k V r) hc
  rw [map_zero, map_sum] at hmap
  have hsum : ∑ τ : Equiv.Perm (Fin r), c τ • psiRep k V r τ = 0 := by
    simpa only [map_smul, mixedTensorEquivEnd_mixedPermTensor] using hmap
  let a : MonoidAlgebra k (Equiv.Perm (Fin r)) :=
    ∑ τ : Equiv.Perm (Fin r), MonoidAlgebra.single τ (c τ)
  have ha0 : (psiRep k V r).asAlgebraHom a = 0 := by
    simp only [a, map_sum, Representation.asAlgebraHom_single]
    exact hsum
  have ha : a = 0 := hinj (ha0.trans (map_zero _).symm)
  have hcoeff : a.coeff σ = 0 := by rw [ha]; rfl
  dsimp only [a] at hcoeff
  rw [MonoidAlgebra.coeff_sum, Finset.sum_apply'] at hcoeff
  simpa only [MonoidAlgebra.coeff_single, Finsupp.single_apply, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true] using hcoeff

end MixedPermTensorsField

end Papers.arxiv_2111_08281

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniyar Kozybaev, Ualbai Umirbaev, Viktor
   Zhelyabin, "Some examples of nonassociative coalgebras and supercoalgebras",
   arXiv:2111.13765, https://arxiv.org/abs/2111.13765, DOI:
   https://doi.org/10.1016/j.laa.2022.02.031. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Lie.Coalgebra
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.Ring.Associator
public import Mathlib.Data.Int.Interval
public import Mathlib.LinearAlgebra.Contraction
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.PiTensorProduct.Dual

import TauCeti.LinearAlgebra.Dual.Lemmas

/-!
# Coalgebras, Coderivations, Dual Algebras, and Graded Duals

This module formalizes Section 2 ("Coalgebras and coderivations") of Kozybaev, Umirbaev, and
Zhelyabin (`arXiv:2111.13765`) under standard Lean axioms:

1. **Tensor-power evaluation and dual separation**: `tensorPowerEval`, `tensorPowerEval_injective`
   over any field, `rho2`, `rho2_injective`, `rho3`, `tensorFlip`, and pure-functional separation.
2. **Nonassociative coalgebras and dual algebras**: `dualMul`, `DualAlgebra Δ`, `coassociator`,
   `IsCoassociative`, `IsCocommutative`, and `IsLieCoalgebra` with `_root_.LieCoalgebra` bridge.
3. **Subcoalgebras, `C*`-bimodule hits, simple and locally finite coalgebras**: `IsSubcoalgebra`,
   `IsProperSubcoalgebra`, `IsSimpleCoalgebra`, `leftHit`, `rightHit`, `lemma2_right_mem`,
   `lemma2_left_mem`, `isSubcoalgebra_iff_hit_mem`, `subcoalgebraGenerated`, and `IsLocallyFinite`.
4. **Coderivations and differential coalgebras**: `IsCoderivation`, `dualDeriv`,
   `lemma1_dualDeriv_mul`, `cor1_dualAlgebra_diffAlgebra`, `IsDiffSubcoalgebra`,
   `diffSubcoalgebraGenerated`, `IsSimpleDiffCoalgebra`, and `IsLocallyFiniteDiff`.
5. **Graded duals**: `GradedDualSpace`, `gradedDualEval`, `gradedDualComul`, and `gradedDualCoderiv`
   for bounded-below degreewise finite-dimensional `ℤ`-graded algebras.

## Main declarations

- `Papers.arxiv_2111_13765.tensorPowerEval`,
  `Papers.arxiv_2111_13765.tensorPowerEval_injective`,
  `Papers.arxiv_2111_13765.rho2`, `Papers.arxiv_2111_13765.rho3`.
- `Papers.arxiv_2111_13765.dualMul`, `Papers.arxiv_2111_13765.DualAlgebra`,
  `Papers.arxiv_2111_13765.coassociator`, `Papers.arxiv_2111_13765.IsCoassociative`,
  `Papers.arxiv_2111_13765.IsCocommutative`, `Papers.arxiv_2111_13765.IsLieCoalgebra`.
- `Papers.arxiv_2111_13765.IsSubcoalgebra`, `Papers.arxiv_2111_13765.IsSimpleCoalgebra`,
  `Papers.arxiv_2111_13765.leftHit`, `Papers.arxiv_2111_13765.rightHit`,
  `Papers.arxiv_2111_13765.lemma2_right_mem`, `Papers.arxiv_2111_13765.subcoalgebraGenerated`,
  `Papers.arxiv_2111_13765.IsLocallyFinite`.
- `Papers.arxiv_2111_13765.IsCoderivation`, `Papers.arxiv_2111_13765.dualDeriv`,
  `Papers.arxiv_2111_13765.lemma1_dualDeriv_mul`,
  `Papers.arxiv_2111_13765.cor1_dualAlgebra_diffAlgebra`,
  `Papers.arxiv_2111_13765.IsDiffSubcoalgebra`, `Papers.arxiv_2111_13765.IsSimpleDiffCoalgebra`,
  `Papers.arxiv_2111_13765.IsLocallyFiniteDiff`.
- `Papers.arxiv_2111_13765.GradedDualSpace`, `Papers.arxiv_2111_13765.gradedDualComul`,
  `Papers.arxiv_2111_13765.gradedDualCoderiv`.

## Source correspondence

- `main.tex` (`arXiv:2111.13765`), Section 2:
  - Lines 142–200: `tensorPowerEval`, `tensorPowerEval_injective`, `rho2`, `rho3`, `dualMul`,
    `DualAlgebra`, `coassociator`, `IsCoassociative`, `tensorFlip`, `IsCocommutative`,
    `IsLieCoalgebra`.
  - Lines 203–226: `IsSubcoalgebra`, `IsProperSubcoalgebra`, `IsSimpleCoalgebra`, `leftHit`,
    `rightHit`, `isSubcoalgebra_iff_hit_mem`, `subcoalgebraGenerated`, `IsLocallyFinite`.
  - `` (lines 240–248): `lemma1_dualDeriv_mul`.
  - `` (lines 250–252): `cor1_dualAlgebra_diffAlgebra`.
  - Lines 256–278: `GradedDualSpace`, `gradedDualComul`, `gradedDualCoderiv`.
  - `` (lines 283–290): `lemma2_right_mem`, `lemma2_left_mem`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2111_13765

open TensorProduct DirectSum

private lemma linearMap_sum_apply {R M N ι : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] (s : Finset ι) (f : ι → M →ₗ[R] N) (x : M) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma dualDistrib_map_apply {S M₁ M₂ N₁ N₂ : Type*} [CommSemiring S]
    [AddCommMonoid M₁] [Module S M₁] [AddCommMonoid M₂] [Module S M₂]
    [AddCommMonoid N₁] [Module S N₁] [AddCommMonoid N₂] [Module S N₂]
    (f : Module.Dual S M₂) (g : Module.Dual S N₂) (φ : M₁ →ₗ[S] M₂) (ψ : N₁ →ₗ[S] N₂)
    (t : M₁ ⊗[S] N₁) :
    TensorProduct.dualDistrib S M₂ N₂ (f ⊗ₜ[S] g) (TensorProduct.map φ ψ t) =
      TensorProduct.dualDistrib S M₁ N₁ (φ.dualMap f ⊗ₜ[S] ψ.dualMap g) t := by
  induction t using TensorProduct.inductionOn with
  | tmul _ _ => rfl
  | add _ _ h₁ h₂ => simp [h₁, h₂]

private lemma dualDistrib_eval_tmul {R M N : Type*} [CommSemiring R]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
    (x : M) (y : N) (w : Module.Dual R M ⊗[R] Module.Dual R N) :
    TensorProduct.dualDistrib R (Module.Dual R M) (Module.Dual R N)
      (Module.Dual.eval R M x ⊗ₜ[R] Module.Dual.eval R N y) w =
      TensorProduct.dualDistrib R M N w (x ⊗ₜ[R] y) := by
  induction w using TensorProduct.inductionOn with
  | tmul _ _ => rfl
  | add _ _ h₁ h₂ => simp [h₁, h₂]

/-! ### 1. Dual spaces, tensor powers, and evaluation maps -/

section TensorEvalDefs

variable (R V : Type*) [CommSemiring R] [AddCommMonoid V] [Module R V]

/-- Canonical `R`-linear evaluation map `(V*)^{\otimes n} → (V^{\otimes n})*`. -/
noncomputable def tensorPowerEval (n : ℕ) :
    (⨂[R] (_ : Fin n), Module.Dual R V) →ₗ[R] Module.Dual R (⨂[R] (_ : Fin n), V) :=
  PiTensorProduct.dualDistrib

theorem tensorPowerEval_def (n : ℕ) : tensorPowerEval R V n = PiTensorProduct.dualDistrib := by rfl

/-- Binary tensor evaluation map `V* ⊗ V* → (V ⊗ V)*` sending `f ⊗ g` to `x ⊗ y ↦ f(x) g(y)`. -/
def rho2 : Module.Dual R V ⊗[R] Module.Dual R V →ₗ[R] Module.Dual R (V ⊗[R] V) :=
  TensorProduct.dualDistrib R V V

theorem rho2_def : rho2 R V = TensorProduct.dualDistrib R V V := by rfl

/-- Ternary left-associated tensor evaluation map `((V* ⊗ V*) ⊗ V*) → ((V ⊗ V) ⊗ V)*`. -/
def rho3 : (Module.Dual R V ⊗[R] Module.Dual R V) ⊗[R] Module.Dual R V →ₗ[R]
    Module.Dual R ((V ⊗[R] V) ⊗[R] V) :=
  TensorProduct.dualDistrib R (V ⊗[R] V) V ∘ₗ
    (TensorProduct.dualDistrib R V V).rTensor (Module.Dual R V)

theorem rho3_def : rho3 R V = TensorProduct.dualDistrib R (V ⊗[R] V) V ∘ₗ
    (TensorProduct.dualDistrib R V V).rTensor (Module.Dual R V) := by rfl

/-- Ordinary flip `τ : V ⊗[R] V ≃ₗ[R] V ⊗[R] V` with `τ(x ⊗ y) = y ⊗ x`. -/
def tensorFlip : V ⊗[R] V ≃ₗ[R] V ⊗[R] V := TensorProduct.comm R V V

theorem tensorFlip_def : tensorFlip R V = TensorProduct.comm R V V := by rfl

end TensorEvalDefs

section TensorEvalLemmas

variable {R V : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V]

@[simp, grind =] theorem tensorPowerEval_tprod {n : ℕ} (f : Fin n → Module.Dual R V)
    (v : Fin n → V) : tensorPowerEval R V n (⨂ₜ[R] i, f i) (⨂ₜ[R] i, v i) = ∏ i, f i (v i) :=
  PiTensorProduct.dualDistrib_apply f v

@[simp, grind =] theorem rho2_tmul (f g : Module.Dual R V) (x y : V) :
    rho2 R V (f ⊗ₜ[R] g) (x ⊗ₜ[R] y) = f x * g y := by rfl

@[simp, grind =] theorem rho2_comm (w : Module.Dual R V ⊗[R] Module.Dual R V) (z : V ⊗[R] V) :
    rho2 R V w (TensorProduct.comm R V V z) =
      rho2 R V (TensorProduct.comm R (Module.Dual R V) (Module.Dual R V) w) z :=
  TensorProduct.dualDistrib_apply_comm w z

@[simp, grind =] theorem rho3_tmul (f g h : Module.Dual R V) (x y z : V) :
    rho3 R V ((f ⊗ₜ[R] g) ⊗ₜ[R] h) ((x ⊗ₜ[R] y) ⊗ₜ[R] z) = f x * g y * h z := by rfl

@[simp, grind =] theorem rho3_rTensor_comm (f g h : Module.Dual R V) (t : (V ⊗[R] V) ⊗[R] V) :
    rho3 R V ((f ⊗ₜ[R] g) ⊗ₜ[R] h) ((TensorProduct.comm R V V).toLinearMap.rTensor V t) =
      rho3 R V ((g ⊗ₜ[R] f) ⊗ₜ[R] h) t := by
  have heq : (rho3 R V ((f ⊗ₜ[R] g) ⊗ₜ[R] h)) ∘ₗ
      (TensorProduct.comm R V V).toLinearMap.rTensor V = rho3 R V ((g ⊗ₜ[R] f) ⊗ₜ[R] h) :=
    TensorProduct.ext_threefold fun x y z ↦ by simp [mul_comm (f y) (g x)]
  exact congr($heq t)

@[simp, grind =] theorem rho3_cyclicPerm (f g h : Module.Dual R V) (t : (V ⊗[R] V) ⊗[R] V) :
    rho3 R V ((f ⊗ₜ[R] g) ⊗ₜ[R] h) (TensorProduct.cyclicPerm R V t) =
      rho3 R V ((g ⊗ₜ[R] h) ⊗ₜ[R] f) t := by
  have heq : (rho3 R V ((f ⊗ₜ[R] g) ⊗ₜ[R] h)) ∘ₗ (TensorProduct.cyclicPerm R V).toLinearMap =
      rho3 R V ((g ⊗ₜ[R] h) ⊗ₜ[R] f) :=
    TensorProduct.ext_threefold fun x y z ↦ by simp [mul_comm, mul_left_comm]
  exact congr($heq t)

@[simp, grind =] theorem tensorFlip_tmul (x y : V) :
    tensorFlip R V (x ⊗ₜ[R] y) = y ⊗ₜ[R] x := by rfl

@[simp, grind =] theorem tensorFlip_tensorFlip (t : V ⊗[R] V) :
    tensorFlip R V (tensorFlip R V t) = t := TensorProduct.comm_comm R V V t

end TensorEvalLemmas

section TensorEvalFieldHelpers

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

private lemma basis_repr_sum_support {ι M : Type*} [AddCommGroup M] [Module F M]
    (B : Module.Basis ι F M) (t : M) : t = ∑ p ∈ (B.repr t).support, B.repr t p • B p := by
  simpa [Finsupp.linearCombination_apply, Finsupp.sum] using (B.linearCombination_repr t).symm

private lemma exists_forall_apply_eq_ite_of_dual_finite {ι : Type*} [Finite ι] [DecidableEq ι]
    {f : ι → Module.Dual F V} (hf : LinearIndependent F f) :
    ∃ v : ι → V, ∀ i j : ι, f i (v j) = if i = j then 1 else 0 := by
  cases nonempty_fintype ι
  have hex : ∀ j : ι, ∃ w : V, f j w = 1 ∧ ∀ i : ι, i ≠ j → f i w = 0 := fun j ↦ by
    by_contra! h
    have hker : (⨅ i : {i : ι // i ≠ j}, LinearMap.ker (f i.1)) ≤ LinearMap.ker (f j) := by
      intro w hw; rw [Submodule.mem_iInf] at hw; rw [LinearMap.mem_ker]; by_contra hfj
      obtain ⟨i, hij, hfi⟩ := h ((f j w)⁻¹ • w) (by simp [hfj])
      exact hfi (by simp [LinearMap.mem_ker.mp (hw ⟨i, hij⟩)])
    refine hf.notMem_span_image (s := {i : ι | i ≠ j}) (x := j) (by simp) ?_
    convert mem_span_of_iInf_ker_le_ker hker using 2; ext; simp
  choose v hv1 hv0 using hex
  exact ⟨v, fun i j ↦ by split_ifs with hij; exacts [hij ▸ hv1 j, hv0 j i hij]⟩

/-- Pure tensor functionals `α ⊗ₜ β` separate points of `V ⊗[F] V` over a field `F`. -/
theorem eq_zero_of_forall_dual_tmul_eq_zero {t : V ⊗[F] V}
    (h : ∀ α β : Module.Dual F V, rho2 F V (α ⊗ₜ[F] β) t = 0) : t = 0 := by
  let b := Module.Basis.ofVectorSpace F V
  apply (b.tensorProduct b).repr.injective; rw [map_zero]; ext ⟨i, j⟩
  have heq : (Finsupp.lapply (R := F) (i, j)) ∘ₗ (b.tensorProduct b).repr.toLinearMap =
      rho2 F V (b.coord i ⊗ₜ[F] b.coord j) :=
    TensorProduct.ext' fun _ _ ↦ by simp [Module.Basis.coord_apply, mul_comm]
  simpa using congr($heq t).trans (h (b.coord i) (b.coord j))

/-- Pure tensor functionals `α ⊗ₜ β` separate elements of `V ⊗[F] V` over a field `F`. -/
theorem eq_of_forall_dual_tmul_eq {s t : V ⊗[F] V}
    (h : ∀ α β : Module.Dual F V, rho2 F V (α ⊗ₜ[F] β) s = rho2 F V (α ⊗ₜ[F] β) t) : s = t :=
  sub_eq_zero.mp <| eq_zero_of_forall_dual_tmul_eq_zero fun α β ↦ by rw [map_sub, h, sub_self]

/-- Pure tensor functionals `(α ⊗ₜ β) ⊗ₜ γ` separate points of `(V ⊗[F] V) ⊗[F] V` over a field. -/
theorem eq_zero_of_forall_dual_tmul3_eq_zero {t : (V ⊗[F] V) ⊗[F] V}
    (h : ∀ α β γ : Module.Dual F V, rho3 F V ((α ⊗ₜ[F] β) ⊗ₜ[F] γ) t = 0) : t = 0 := by
  let b := Module.Basis.ofVectorSpace F V
  let B := (b.tensorProduct b).tensorProduct b
  apply B.repr.injective; rw [map_zero]; ext ⟨⟨i, j⟩, k⟩
  have heq : (Finsupp.lapply (R := F) ((i, j), k)) ∘ₗ B.repr.toLinearMap =
      rho3 F V ((b.coord i ⊗ₜ[F] b.coord j) ⊗ₜ[F] b.coord k) :=
    TensorProduct.ext_threefold fun _ _ _ ↦ by
      simp [B, Module.Basis.coord_apply, mul_comm, mul_left_comm]
  simpa using congr($heq t).trans (h (b.coord i) (b.coord j) (b.coord k))

/-- Pure tensor functionals `(α ⊗ₜ β) ⊗ₜ γ` separate elements of `(V ⊗[F] V) ⊗[F] V` over `F`. -/
theorem eq_of_forall_dual_tmul3_eq {s t : (V ⊗[F] V) ⊗[F] V}
    (h : ∀ α β γ : Module.Dual F V,
      rho3 F V ((α ⊗ₜ[F] β) ⊗ₜ[F] γ) s = rho3 F V ((α ⊗ₜ[F] β) ⊗ₜ[F] γ) t) : s = t :=
  sub_eq_zero.mp <| eq_zero_of_forall_dual_tmul3_eq_zero fun α β γ ↦ by rw [map_sub, h, sub_self]

end TensorEvalFieldHelpers

section TensorEvalInjective

variable (F V : Type*) [Field F] [AddCommGroup V] [Module F V]

/-- Over any field `F`, `tensorPowerEval F V n` is injective for every `V` and `n : ℕ`. -/
theorem tensorPowerEval_injective (n : ℕ) : Function.Injective (tensorPowerEval F V n) := by
  classical
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro t ht; rw [LinearMap.mem_ker] at ht
  let b := Module.Basis.ofVectorSpace F (Module.Dual F V)
  let B := Basis.piTensorProduct (fun _ : Fin n ↦ b); let c := B.repr t
  let S := c.support.biUnion (fun p ↦ Finset.univ.image p)
  obtain ⟨v, hv⟩ := exists_forall_apply_eq_ite_of_dual_finite
    (b.linearIndependent.comp (Subtype.val : S → _) Subtype.val_injective)
  suffices hc : c = 0 from B.repr.injective (by simpa [c] using hc)
  ext q; by_contra hq
  have hq_mem : q ∈ c.support := Finsupp.mem_support_iff.mpr hq
  have hqS : ∀ k, q k ∈ S := fun k ↦
    Finset.mem_biUnion.mpr ⟨q, hq_mem, Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩
  let u : Fin n → V := fun k ↦ v ⟨q k, hqS k⟩
  have ev : tensorPowerEval F V n t (⨂ₜ[F] k, u k) = 0 := by simp [ht]
  rw [basis_repr_sum_support B t, map_sum, linearMap_sum_apply] at ev
  have hterm : ∀ p ∈ c.support,
      tensorPowerEval F V n (c p • B p) (⨂ₜ[F] k, u k) = if p = q then c q else 0 := fun p hp ↦ by
    have hpS : ∀ k, p k ∈ S := fun k ↦
      Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩
    rw [Basis.piTensorProduct_apply, map_smul, LinearMap.smul_apply, tensorPowerEval_tprod,
      smul_eq_mul]
    split_ifs with hpq
    · subst hpq
      have h1 : ∀ k, b (p k) (u k) = 1 := fun k ↦ by simpa [u] using hv ⟨p k, hpS k⟩ ⟨p k, hqS k⟩
      simp [h1]
    · obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp hpq
      have h0 : b (p k₀) (u k₀) = 0 := by
        have hne : (⟨p k₀, hpS k₀⟩ : S) ≠ ⟨q k₀, hqS k₀⟩ := fun h ↦ hk₀ (congrArg Subtype.val h)
        simpa [u, hne] using hv ⟨p k₀, hpS k₀⟩ ⟨q k₀, hqS k₀⟩
      rw [Finset.prod_eq_zero (Finset.mem_univ k₀) h0, mul_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' c.support q] at ev
  simp only [hq_mem, ↓reduceIte] at ev; exact hq ev

/-- Over any field `F`, the binary evaluation map `rho2 F V : V* ⊗ V* → (V ⊗ V)*` is injective. -/
theorem rho2_injective : Function.Injective (rho2 F V) := by
  classical
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro t ht; rw [LinearMap.mem_ker] at ht
  let b := Module.Basis.ofVectorSpace F (Module.Dual F V)
  let B := b.tensorProduct b; let c := B.repr t
  let S := c.support.image Prod.fst ∪ c.support.image Prod.snd
  obtain ⟨v, hv⟩ := exists_forall_apply_eq_ite_of_dual_finite
    (b.linearIndependent.comp (Subtype.val : S → _) Subtype.val_injective)
  suffices hc : c = 0 from B.repr.injective (by simpa [c] using hc)
  ext ⟨i, j⟩; by_contra hij
  have hmem : (i, j) ∈ c.support := Finsupp.mem_support_iff.mpr hij
  have hiS : i ∈ S := Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst hmem)
  have hjS : j ∈ S := Finset.mem_union_right _ (Finset.mem_image_of_mem Prod.snd hmem)
  have ev : rho2 F V t (v ⟨i, hiS⟩ ⊗ₜ[F] v ⟨j, hjS⟩) = 0 := by simp [ht]
  rw [basis_repr_sum_support B t, map_sum, linearMap_sum_apply] at ev
  have hterm : ∀ p ∈ c.support, rho2 F V (c p • B p) (v ⟨i, hiS⟩ ⊗ₜ[F] v ⟨j, hjS⟩) =
      if p = (i, j) then c (i, j) else 0 := fun ⟨p₁, p₂⟩ hp ↦ by
    have hp1 : p₁ ∈ S := Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst hp)
    have hp2 : p₂ ∈ S := Finset.mem_union_right _ (Finset.mem_image_of_mem Prod.snd hp)
    have h1 := hv ⟨p₁, hp1⟩ ⟨i, hiS⟩; have h2 := hv ⟨p₂, hp2⟩ ⟨j, hjS⟩
    simp only [B, Module.Basis.tensorProduct_apply, map_smul, LinearMap.smul_apply, rho2_tmul,
      smul_eq_mul, Function.comp_apply, Subtype.mk.injEq] at h1 h2 ⊢
    rw [h1, h2]; by_cases hpi : p₁ = i <;> by_cases hpj : p₂ = j <;> simp [hpi, hpj]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' c.support (i, j)] at ev
  simp only [hmem, ↓reduceIte] at ev; exact hij ev

end TensorEvalInjective

/-! ### 2. Nonassociative coalgebras, dual algebras, coassociativity, and cocommutativity -/

section DualAlgebra

variable {R C : Type*} [CommRing R] [AddCommGroup C] [Module R C]

/-- Convolution multiplication `m_Δ : C* →ₗ[R] C* →ₗ[R] C*` sending `(f, g)` to `(f ⊗ g) ∘ Δ`. -/
def dualMul (Δ : C →ₗ[R] C ⊗[R] C) : Module.Dual R C →ₗ[R] Module.Dual R C →ₗ[R] Module.Dual R C :=
  TensorProduct.curry (Δ.dualMap ∘ₗ TensorProduct.dualDistrib R C C)

theorem dualMul_def (Δ : C →ₗ[R] C ⊗[R] C) :
    dualMul Δ = TensorProduct.curry (Δ.dualMap ∘ₗ TensorProduct.dualDistrib R C C) := by rfl

@[simp, grind =] theorem dualMul_apply (Δ : C →ₗ[R] C ⊗[R] C) (f g : Module.Dual R C) (a : C) :
    dualMul Δ f g a = TensorProduct.dualDistrib R C C (f ⊗ₜ[R] g) (Δ a) := by rfl

theorem dualMul_apply_of_eq_tmul {Δ : C →ₗ[R] C ⊗[R] C} (f g : Module.Dual R C) {a x y : C}
    (h : Δ a = x ⊗ₜ[R] y) : dualMul Δ f g a = f x * g y := by
  rw [dualMul_apply, h, TensorProduct.dualDistrib_apply]

/-- The dual algebra `(C*, m_Δ)` of a nonassociative coalgebra `(C, Δ)`. -/
structure DualAlgebra (Δ : C →ₗ[R] C ⊗[R] C) where
  /-- The underlying linear functional in `Module.Dual R C`. -/
  toDual : Module.Dual R C

namespace DualAlgebra

variable {Δ : C →ₗ[R] C ⊗[R] C}

/-- Evaluation of elements of `DualAlgebra Δ` as linear functionals `C → R`. -/
instance instFunLike : FunLike (DualAlgebra Δ) C R where
  coe f := f.toDual
  coe_injective f g h := by cases f; cases g; congr; exact DFunLike.coe_injective h

@[ext] theorem ext {f g : DualAlgebra Δ} (h : ∀ a : C, f a = g a) : f = g := DFunLike.ext f g h

/-- `R`-linearity of elements of `DualAlgebra Δ`. -/
instance instLinearMapClass : LinearMapClass (DualAlgebra Δ) R C R where
  map_add f := f.toDual.map_add
  map_smulₛₗ f := f.toDual.map_smul

@[simp, grind =] theorem toDual_apply (f : DualAlgebra Δ) (a : C) : f.toDual a = f a := by rfl
@[simp, grind =] theorem coe_mk (f : Module.Dual R C) (a : C) : (⟨f⟩ : DualAlgebra Δ) a = f a := by
  rfl

/-- Zero functional in `DualAlgebra Δ`. -/
instance instZero : Zero (DualAlgebra Δ) := ⟨⟨0⟩⟩
/-- Pointwise addition in `DualAlgebra Δ`. -/
instance instAdd : Add (DualAlgebra Δ) := ⟨fun f g ↦ ⟨f.toDual + g.toDual⟩⟩
/-- Pointwise negation in `DualAlgebra Δ`. -/
instance instNeg : Neg (DualAlgebra Δ) := ⟨fun f ↦ ⟨-f.toDual⟩⟩
/-- Pointwise subtraction in `DualAlgebra Δ`. -/
instance instSub : Sub (DualAlgebra Δ) := ⟨fun f g ↦ ⟨f.toDual - g.toDual⟩⟩
/-- Natural-number scalar action on `DualAlgebra Δ`. -/
instance instSMulNat : SMul ℕ (DualAlgebra Δ) := ⟨fun n f ↦ ⟨n • f.toDual⟩⟩
/-- Integer scalar action on `DualAlgebra Δ`. -/
instance instSMulInt : SMul ℤ (DualAlgebra Δ) := ⟨fun z f ↦ ⟨z • f.toDual⟩⟩
/-- Base-ring scalar action on `DualAlgebra Δ`. -/
instance instSMul : SMul R (DualAlgebra Δ) := ⟨fun r f ↦ ⟨r • f.toDual⟩⟩
/-- Inhabitation of `DualAlgebra Δ` by `0`. -/
instance instInhabited : Inhabited (DualAlgebra Δ) := ⟨0⟩
/-- Convolution multiplication `m_Δ` on `DualAlgebra Δ`. -/
instance instMul : Mul (DualAlgebra Δ) := ⟨fun f g ↦ ⟨dualMul Δ f.toDual g.toDual⟩⟩

/-- Additive commutative group structure on `DualAlgebra Δ`. -/
instance instAddCommGroup : AddCommGroup (DualAlgebra Δ) :=
  Function.Injective.addCommGroup toDual (fun f g h ↦ by cases f; cases g; cases h; rfl) rfl
    (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- `R`-module structure on `DualAlgebra Δ`. -/
instance instModule : Module R (DualAlgebra Δ) :=
  Function.Injective.module R ⟨⟨toDual, rfl⟩, fun _ _ ↦ rfl⟩
    (fun f g h ↦ by cases f; cases g; cases h; rfl) fun _ _ ↦ rfl

@[simp, grind =] theorem toDual_zero : (0 : DualAlgebra Δ).toDual = 0 := by rfl
@[simp, grind =] theorem toDual_add (f g : DualAlgebra Δ) :
    (f + g).toDual = f.toDual + g.toDual := by rfl
@[simp, grind =] theorem toDual_neg (f : DualAlgebra Δ) : (-f).toDual = -f.toDual := by rfl
@[simp, grind =] theorem toDual_sub (f g : DualAlgebra Δ) :
    (f - g).toDual = f.toDual - g.toDual := by rfl
@[simp, grind =] theorem toDual_smul (r : R) (f : DualAlgebra Δ) :
    (r • f).toDual = r • f.toDual := by rfl
@[simp, grind =] theorem toDual_mul (f g : DualAlgebra Δ) :
    (f * g).toDual = dualMul Δ f.toDual g.toDual := by rfl
@[simp, grind =] theorem zero_apply (a : C) : (0 : DualAlgebra Δ) a = 0 := by rfl
@[simp, grind =] theorem add_apply (f g : DualAlgebra Δ) (a : C) : (f + g) a = f a + g a := by rfl
@[simp, grind =] theorem neg_apply (f : DualAlgebra Δ) (a : C) : (-f) a = -f a := by rfl
@[simp, grind =] theorem sub_apply (f g : DualAlgebra Δ) (a : C) : (f - g) a = f a - g a := by rfl
@[simp, grind =] theorem smul_apply (r : R) (f : DualAlgebra Δ) (a : C) :
    (r • f) a = r * f a := by rfl
@[simp, grind =] theorem mul_apply (f g : DualAlgebra Δ) (a : C) :
    (f * g) a = TensorProduct.dualDistrib R C C (f.toDual ⊗ₜ[R] g.toDual) (Δ a) := by rfl

/-- Evaluation of convolution product `(f * g) a` when `Δ a = x ⊗ₜ y`. -/
theorem mul_apply_of_eq_tmul (f g : DualAlgebra Δ) {a x y : C} (h : Δ a = x ⊗ₜ[R] y) :
    (f * g) a = f x * g y := dualMul_apply_of_eq_tmul f.toDual g.toDual h

variable (Δ) in
/-- Canonical `R`-linear equivalence `Module.Dual R C ≃ₗ[R] DualAlgebra Δ`. -/
def ofDual : Module.Dual R C ≃ₗ[R] DualAlgebra Δ :=
  { toFun := fun f ↦ ⟨f⟩, invFun := toDual, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

variable (Δ) in
/-- Canonical `R`-linear equivalence `DualAlgebra Δ ≃ₗ[R] Module.Dual R C`. -/
def toDualEquiv : DualAlgebra Δ ≃ₗ[R] Module.Dual R C := (ofDual Δ).symm

@[simp, grind =] theorem toDual_ofDual (f : Module.Dual R C) : (ofDual Δ f).toDual = f := by rfl
@[simp, grind =] theorem ofDual_toDual (f : DualAlgebra Δ) : ofDual Δ f.toDual = f := by rfl
@[simp, grind =] theorem ofDual_apply (f : Module.Dual R C) (a : C) : ofDual Δ f a = f a := by rfl
@[simp, grind =] theorem toDualEquiv_apply (f : DualAlgebra Δ) : toDualEquiv Δ f = f.toDual := by
  rfl
@[simp, grind =] theorem toDualEquiv_symm_apply (f : Module.Dual R C) :
    (toDualEquiv Δ).symm f = ofDual Δ f := by rfl

/-- Non-unital nonassociative ring structure on `DualAlgebra Δ`. -/
instance instNonUnitalNonAssocRing : NonUnitalNonAssocRing (DualAlgebra Δ) where
  left_distrib _ _ _ := ext fun _ ↦ by simp [tmul_add]
  right_distrib _ _ _ := ext fun _ ↦ by simp [add_tmul]
  zero_mul _ := ext fun _ ↦ by simp
  mul_zero _ := ext fun _ ↦ by simp

/-- Left scalar-tower compatibility `(r • f) * g = r • (f * g)` on `DualAlgebra Δ`. -/
instance instIsScalarTower : IsScalarTower R (DualAlgebra Δ) (DualAlgebra Δ) where
  smul_assoc _ _ _ := ext fun _ ↦ by simp [← TensorProduct.smul_tmul']

/-- Right scalar commutativity `r • (f * g) = f * (r • g)` on `DualAlgebra Δ`. -/
instance instSMulCommClass : SMulCommClass R (DualAlgebra Δ) (DualAlgebra Δ) where
  smul_comm _ _ _ := ext fun _ ↦ by simp [tmul_smul]

end DualAlgebra

@[simp, grind =] theorem rho3_rTensor_comul (Δ : C →ₗ[R] C ⊗[R] C) (α β γ : Module.Dual R C)
    (t : C ⊗[R] C) : rho3 R C ((α ⊗ₜ[R] β) ⊗ₜ[R] γ) (Δ.rTensor C t) =
      TensorProduct.dualDistrib R C C (dualMul Δ α β ⊗ₜ[R] γ) t := by
  have heq : (rho3 R C ((α ⊗ₜ[R] β) ⊗ₜ[R] γ)) ∘ₗ Δ.rTensor C =
      TensorProduct.dualDistrib R C C (dualMul Δ α β ⊗ₜ[R] γ) :=
    TensorProduct.ext' fun x y ↦ by
      have hx : ∀ u : C ⊗[R] C, rho3 R C ((α ⊗ₜ[R] β) ⊗ₜ[R] γ) (u ⊗ₜ[R] y) =
          TensorProduct.dualDistrib R C C (α ⊗ₜ[R] β) u * γ y := fun u ↦ by
        induction u using TensorProduct.inductionOn with
        | tmul _ _ => rfl
        | add _ _ h₁ h₂ => rw [add_tmul, map_add, map_add, h₁, h₂, add_mul]
      exact hx (Δ x)
  exact congr($heq t)

@[simp, grind =] theorem rho3_assoc_symm_lTensor_comul (Δ : C →ₗ[R] C ⊗[R] C)
    (α β γ : Module.Dual R C) (t : C ⊗[R] C) :
    rho3 R C ((α ⊗ₜ[R] β) ⊗ₜ[R] γ) ((TensorProduct.assoc R C C C).symm (Δ.lTensor C t)) =
      TensorProduct.dualDistrib R C C (α ⊗ₜ[R] dualMul Δ β γ) t := by
  have heq : (rho3 R C ((α ⊗ₜ[R] β) ⊗ₜ[R] γ)) ∘ₗ
        (TensorProduct.assoc R C C C).symm.toLinearMap ∘ₗ Δ.lTensor C =
      TensorProduct.dualDistrib R C C (α ⊗ₜ[R] dualMul Δ β γ) :=
    TensorProduct.ext' fun x y ↦ by
      have hy : ∀ u : C ⊗[R] C,
          rho3 R C ((α ⊗ₜ[R] β) ⊗ₜ[R] γ) ((TensorProduct.assoc R C C C).symm (x ⊗ₜ[R] u)) =
            α x * TensorProduct.dualDistrib R C C (β ⊗ₜ[R] γ) u := fun u ↦ by
        induction u using TensorProduct.inductionOn with
        | tmul _ _ => simp [mul_assoc]
        | add _ _ h₁ h₂ => rw [tmul_add, map_add, map_add, map_add, h₁, h₂, mul_add]
      exact hy (Δ y)
  exact congr($heq t)

/-- The coassociator `(Δ ⊗ id - id ⊗ Δ) ∘ Δ : C →ₗ[R] (C ⊗[R] C) ⊗[R] C` valued in `(C ⊗ C) ⊗ C`. -/
def coassociator (Δ : C →ₗ[R] C ⊗[R] C) : C →ₗ[R] (C ⊗[R] C) ⊗[R] C :=
  Δ.rTensor C ∘ₗ Δ - (TensorProduct.assoc R C C C).symm.toLinearMap ∘ₗ Δ.lTensor C ∘ₗ Δ

theorem coassociator_def (Δ : C →ₗ[R] C ⊗[R] C) : coassociator Δ =
    Δ.rTensor C ∘ₗ Δ - (TensorProduct.assoc R C C C).symm.toLinearMap ∘ₗ Δ.lTensor C ∘ₗ Δ := by rfl

theorem coassociator_apply (Δ : C →ₗ[R] C ⊗[R] C) (c : C) : coassociator Δ c =
    Δ.rTensor C (Δ c) - (TensorProduct.assoc R C C C).symm (Δ.lTensor C (Δ c)) := by rfl

@[simp, grind =] theorem rho3_coassociator (Δ : C →ₗ[R] C ⊗[R] C) (f g h : DualAlgebra Δ) (c : C) :
    (_root_.associator f g h) c =
      rho3 R C ((f.toDual ⊗ₜ[R] g.toDual) ⊗ₜ[R] h.toDual) (coassociator Δ c) := by
  rw [_root_.associator_apply, coassociator_apply, map_sub, rho3_rTensor_comul,
    rho3_assoc_symm_lTensor_comul]; rfl

/-- A coalgebra `(C, Δ)` is *coassociative* if its coassociator `(Δ ⊗ id - id ⊗ Δ) ∘ Δ` vanishes. -/
def IsCoassociative (Δ : C →ₗ[R] C ⊗[R] C) : Prop := coassociator Δ = 0

theorem isCoassociative_def (Δ : C →ₗ[R] C ⊗[R] C) :
    IsCoassociative Δ = (coassociator Δ = 0) := by rfl

@[simp, grind =] theorem isCoassociative_iff (Δ : C →ₗ[R] C ⊗[R] C) : IsCoassociative Δ ↔
    ∀ c : C, Δ.rTensor C (Δ c) = (TensorProduct.assoc R C C C).symm (Δ.lTensor C (Δ c)) := by
  simp [IsCoassociative, LinearMap.ext_iff, coassociator_apply, sub_eq_zero]

/-- Characterization of `IsCoassociative Δ` via forward `TensorProduct.assoc R C C C`. -/
theorem isCoassociative_iff_assoc (Δ : C →ₗ[R] C ⊗[R] C) : IsCoassociative Δ ↔
    ∀ c : C, TensorProduct.assoc R C C C (Δ.rTensor C (Δ c)) = Δ.lTensor C (Δ c) := by
  rw [isCoassociative_iff]
  exact ⟨fun h c ↦ by rw [h c, LinearEquiv.apply_symm_apply],
    fun h c ↦ by rw [← h c, LinearEquiv.symm_apply_apply]⟩

/-- Coassociativity of `Δ` implies associativity of multiplication in `DualAlgebra Δ`. -/
theorem IsCoassociative.mul_assoc {Δ : C →ₗ[R] C ⊗[R] C} (h : IsCoassociative Δ)
    (f g k : DualAlgebra Δ) : f * g * k = f * (g * k) := DualAlgebra.ext fun c ↦ by
  have ha := rho3_coassociator Δ f g k c
  rwa [show coassociator Δ c = 0 by rw [h, LinearMap.zero_apply], map_zero,
    _root_.associator_apply, DualAlgebra.sub_apply, sub_eq_zero] at ha

/-- Non-unital associative ring structure on `DualAlgebra Δ` when `Δ` is coassociative. -/
@[instance_reducible] def IsCoassociative.nonUnitalRing {Δ : C →ₗ[R] C ⊗[R] C}
    (h : IsCoassociative Δ) : NonUnitalRing (DualAlgebra Δ) :=
  { DualAlgebra.instNonUnitalNonAssocRing with mul_assoc := h.mul_assoc }

/-- A coalgebra `(C, Δ)` is *cocommutative* if `τ ∘ Δ = Δ`. -/
def IsCocommutative (Δ : C →ₗ[R] C ⊗[R] C) : Prop :=
  (TensorProduct.comm R C C).toLinearMap ∘ₗ Δ = Δ

theorem isCocommutative_def (Δ : C →ₗ[R] C ⊗[R] C) :
    IsCocommutative Δ = ((TensorProduct.comm R C C).toLinearMap ∘ₗ Δ = Δ) := by rfl

@[simp, grind =] theorem isCocommutative_iff (Δ : C →ₗ[R] C ⊗[R] C) :
    IsCocommutative Δ ↔ ∀ c : C, TensorProduct.comm R C C (Δ c) = Δ c := LinearMap.ext_iff

/-- Cocommutativity of `Δ` implies commutativity of multiplication in `DualAlgebra Δ`. -/
theorem IsCocommutative.mul_comm {Δ : C →ₗ[R] C ⊗[R] C} (hc : IsCocommutative Δ)
    (f g : DualAlgebra Δ) : f * g = g * f := DualAlgebra.ext fun c ↦ by
  rw [DualAlgebra.mul_apply, ← (isCocommutative_iff Δ).mp hc c,
    TensorProduct.dualDistrib_apply_comm]; rfl

/-- Non-unital commutative associative ring structure on `DualAlgebra Δ` when `Δ` is coassociative
and cocommutative. -/
@[instance_reducible] def IsCocommutative.nonUnitalCommRing {Δ : C →ₗ[R] C ⊗[R] C}
    (ha : IsCoassociative Δ) (hc : IsCocommutative Δ) : NonUnitalCommRing (DualAlgebra Δ) :=
  { ha.nonUnitalRing with mul_comm := hc.mul_comm }

/-- Varietal Lie coalgebra predicate: `DualAlgebra Δ` satisfies `f * f = 0` and Jacobi. -/
def IsLieCoalgebra (Δ : C →ₗ[R] C ⊗[R] C) : Prop :=
  (∀ f : DualAlgebra Δ, f * f = 0) ∧
    ∀ f g h : DualAlgebra Δ, f * (g * h) + g * (h * f) + h * (f * g) = 0

theorem isLieCoalgebra_def (Δ : C →ₗ[R] C ⊗[R] C) :
    IsLieCoalgebra Δ = ((∀ f : DualAlgebra Δ, f * f = 0) ∧
      ∀ f g h : DualAlgebra Δ, f * (g * h) + g * (h * f) + h * (f * g) = 0) := by rfl

@[simp, grind =] theorem isLieCoalgebra_iff (Δ : C →ₗ[R] C ⊗[R] C) :
    IsLieCoalgebra Δ ↔ (∀ f : DualAlgebra Δ, f * f = 0) ∧
      ∀ f g h : DualAlgebra Δ, f * (g * h) + g * (h * f) + h * (f * g) = 0 := Iff.rfl

/-- Antisymmetry `f * g = -(g * f)` in the dual algebra of a Lie coalgebra. -/
theorem IsLieCoalgebra.mul_swap {Δ : C →ₗ[R] C ⊗[R] C} (h : IsLieCoalgebra Δ)
    (f g : DualAlgebra Δ) : f * g = -(g * f) := by
  have hfg : (f + g) * (f + g) = 0 := h.1 (f + g)
  rw [mul_add, add_mul, add_mul, h.1 f, h.1 g, zero_add, add_zero] at hfg
  exact eq_neg_of_add_eq_zero_right hfg

/-- `LieRing` structure on `DualAlgebra Δ` with `⁅f, g⁆ = f * g` when `IsLieCoalgebra Δ` holds. -/
@[instance_reducible] def IsLieCoalgebra.lieRing {Δ : C →ₗ[R] C ⊗[R] C} (h : IsLieCoalgebra Δ) :
    LieRing (DualAlgebra Δ) where
  bracket f g := f * g
  add_lie := add_mul
  lie_add := mul_add
  lie_self := h.1
  leibniz_lie f g k := by
    have hj := h.2 f g k
    rw [h.mul_swap k f, mul_neg, h.mul_swap k (f * g)] at hj
    exact eq_of_sub_eq_zero ((by abel :
      f * (g * k) - (f * g * k + g * (f * k)) =
        f * (g * k) + -(g * (f * k)) + -(f * g * k)).trans hj)

/-- `LieAlgebra R` structure on `DualAlgebra Δ` induced by `IsLieCoalgebra Δ`. -/
@[instance_reducible] def IsLieCoalgebra.lieAlgebra {Δ : C →ₗ[R] C ⊗[R] C}
    (h : IsLieCoalgebra Δ) : @LieAlgebra R (DualAlgebra Δ) _ h.lieRing :=
  @LieAlgebra.mk R (DualAlgebra Δ) _ h.lieRing DualAlgebra.instModule fun r f g ↦
    (smul_comm r f g).symm

/-- Coskewness, alternating diagonal pairing, and co-Jacobi imply `IsLieCoalgebra Δ`. -/
theorem isLieCoalgebra_of_coskew_cojacobi {Δ : C →ₗ[R] C ⊗[R] C}
    (hskew : ∀ c : C, TensorProduct.comm R C C (Δ c) = -Δ c)
    (halt : ∀ (f : Module.Dual R C) (c : C),
      TensorProduct.dualDistrib R C C (f ⊗ₜ[R] f) (Δ c) = 0)
    (hjac : TensorProduct.cyclicSum R C ∘ₗ Δ.rTensor C ∘ₗ Δ = 0) : IsLieCoalgebra Δ := by
  have hswap : ∀ f g : DualAlgebra Δ, f * g = -(g * f) := fun f g ↦ DualAlgebra.ext fun c ↦ by
    have hc : Δ c = -TensorProduct.comm R C C (Δ c) := by rw [hskew c, neg_neg]
    rw [DualAlgebra.neg_apply, DualAlgebra.mul_apply, DualAlgebra.mul_apply]
    conv_lhs => rw [hc]
    rw [map_neg, TensorProduct.dualDistrib_apply_comm, TensorProduct.comm_tmul]
  refine ⟨fun f ↦ DualAlgebra.ext fun c ↦ halt f.toDual c, fun f g k ↦ DualAlgebra.ext fun c ↦ ?_⟩
  have hev := congrArg (rho3 R C ((f.toDual ⊗ₜ[R] g.toDual) ⊗ₜ[R] k.toDual)) congr($hjac c)
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, TensorProduct.cyclicSum_apply, map_add,
    map_zero, rho3_cyclicPerm, rho3_rTensor_comul] at hev
  change (f * g * k) c + (g * k * f) c + (k * f * g) c = 0 at hev
  rw [hswap (f * g) k, hswap (g * k) f, hswap (k * f) g] at hev
  simp only [DualAlgebra.add_apply, DualAlgebra.neg_apply, DualAlgebra.zero_apply] at hev ⊢
  linear_combination -hev

end DualAlgebra

section DualAlgebraField

variable {F C : Type*} [Field F] [AddCommGroup C] [Module F C]

/-- Over a field `F`, `(C, Δ)` is coassociative iff `DualAlgebra Δ` is associative. -/
theorem isCoassociative_iff_mul_assoc (Δ : C →ₗ[F] C ⊗[F] C) :
    IsCoassociative Δ ↔ ∀ f g h : DualAlgebra Δ, f * g * h = f * (g * h) := by
  refine ⟨fun h ↦ h.mul_assoc, fun h ↦ ?_⟩
  rw [IsCoassociative]; ext c; apply eq_zero_of_forall_dual_tmul3_eq_zero; intro α β γ
  simpa [_root_.associator_apply, h] using
    (rho3_coassociator Δ (.ofDual Δ α) (.ofDual Δ β) (.ofDual Δ γ) c).symm

/-- Over a field `F`, `(C, Δ)` is cocommutative iff `DualAlgebra Δ` is commutative. -/
theorem isCocommutative_iff_mul_comm (Δ : C →ₗ[F] C ⊗[F] C) :
    IsCocommutative Δ ↔ ∀ f g : DualAlgebra Δ, f * g = g * f := by
  refine ⟨fun hc ↦ hc.mul_comm, fun h ↦ (isCocommutative_iff Δ).mpr fun c ↦ ?_⟩
  apply eq_of_forall_dual_tmul_eq; intro α β; rw [rho2_comm]
  simpa [DualAlgebra.mul_apply, rho2_def] using
    DFunLike.congr_fun (h (.ofDual Δ β) (.ofDual Δ α)) c

/-- Over a field `F`, `IsLieCoalgebra Δ` is equivalent to coskewness, alternating diagonal pairing,
and the co-Jacobi identity. -/
theorem isLieCoalgebra_iff_coskew_cojacobi (Δ : C →ₗ[F] C ⊗[F] C) :
    IsLieCoalgebra Δ ↔ (∀ c : C, TensorProduct.comm F C C (Δ c) = -Δ c) ∧
      (∀ (f : Module.Dual F C) (c : C), TensorProduct.dualDistrib F C C (f ⊗ₜ[F] f) (Δ c) = 0) ∧
      TensorProduct.cyclicSum F C ∘ₗ Δ.rTensor C ∘ₗ Δ = 0 := by
  refine ⟨fun h ↦ ⟨fun c ↦ ?_, fun f c ↦ DFunLike.congr_fun (h.1 (.ofDual Δ f)) c, ?_⟩,
    fun ⟨hs, ha, hj⟩ ↦ isLieCoalgebra_of_coskew_cojacobi hs ha hj⟩
  · apply eq_of_forall_dual_tmul_eq; intro α β; rw [rho2_comm, map_neg]
    simpa [DualAlgebra.mul_apply, rho2_def] using
      DFunLike.congr_fun (h.mul_swap (.ofDual Δ β) (.ofDual Δ α)) c
  · ext c; apply eq_zero_of_forall_dual_tmul3_eq_zero; intro α β γ
    simp only [LinearMap.comp_apply, TensorProduct.cyclicSum_apply, map_add, rho3_cyclicPerm,
      rho3_rTensor_comul]
    let f := DualAlgebra.ofDual Δ α; let g := DualAlgebra.ofDual Δ β
    let k := DualAlgebra.ofDual Δ γ
    change (f * g * k) c + (g * k * f) c + (k * f * g) c = 0
    rw [h.mul_swap (f * g) k, h.mul_swap (g * k) f, h.mul_swap (k * f) g]
    have hj := DFunLike.congr_fun (h.2 k f g) c
    simp only [DualAlgebra.add_apply, DualAlgebra.neg_apply, DualAlgebra.zero_apply] at hj ⊢
    linear_combination -hj

/-- Bridge from `IsLieCoalgebra Δ` over a field `F` to `_root_.LieCoalgebra F C`. -/
@[instance_reducible] def IsLieCoalgebra.toLieCoalgebra {Δ : C →ₗ[F] C ⊗[F] C}
    (h : IsLieCoalgebra Δ) : _root_.LieCoalgebra F C where
  cobracket := Δ
  coskew := ((isLieCoalgebra_iff_coskew_cojacobi Δ).mp h).1
  cojacobi c := congr($(((isLieCoalgebra_iff_coskew_cojacobi Δ).mp h).2.2) c)

end DualAlgebraField

/-! ### 3. Subcoalgebras, `C*`-bimodule hits, simple coalgebras, and local finiteness -/

section Subcoalgebras

variable {R C : Type*} [CommRing R] [AddCommGroup C] [Module R C]

/-- A submodule `B ≤ C` is a *subcoalgebra* of `(C, Δ)` if `Δ(B) ⊆ range(B.subtype ⊗ B.subtype)`. -/
def IsSubcoalgebra (Δ : C →ₗ[R] C ⊗[R] C) (B : Submodule R C) : Prop :=
  ∀ b ∈ B, Δ b ∈ LinearMap.range (TensorProduct.map B.subtype B.subtype)

theorem isSubcoalgebra_def (Δ : C →ₗ[R] C ⊗[R] C) (B : Submodule R C) : IsSubcoalgebra Δ B =
    (∀ b ∈ B, Δ b ∈ LinearMap.range (TensorProduct.map B.subtype B.subtype)) := by rfl

@[simp, grind =] theorem isSubcoalgebra_iff (Δ : C →ₗ[R] C ⊗[R] C) (B : Submodule R C) :
    IsSubcoalgebra Δ B ↔
      ∀ b ∈ B, Δ b ∈ LinearMap.range (TensorProduct.map B.subtype B.subtype) := Iff.rfl

/-- The trivial submodule `⊥` is always a subcoalgebra. -/
theorem isSubcoalgebra_bot (Δ : C →ₗ[R] C ⊗[R] C) : IsSubcoalgebra Δ ⊥ := by
  intro b hb; subst hb; exact ⟨0, by simp⟩

/-- The full module `⊤` is always a subcoalgebra. -/
theorem isSubcoalgebra_top (Δ : C →ₗ[R] C ⊗[R] C) : IsSubcoalgebra Δ ⊤ := fun b _ ↦ by
  refine ⟨TensorProduct.map Submodule.topEquiv.symm.toLinearMap
    Submodule.topEquiv.symm.toLinearMap (Δ b), ?_⟩
  rw [← LinearMap.comp_apply, ← TensorProduct.map_comp,
    show (⊤ : Submodule R C).subtype ∘ₗ Submodule.topEquiv.symm.toLinearMap = .id from
      LinearMap.ext fun _ ↦ rfl, TensorProduct.map_id, LinearMap.id_apply]

/-- A subcoalgebra `B` of `(C, Δ)` is *proper* if `B ≠ ⊥` and `B ≠ ⊤`. -/
def IsProperSubcoalgebra (Δ : C →ₗ[R] C ⊗[R] C) (B : Submodule R C) : Prop :=
  IsSubcoalgebra Δ B ∧ B ≠ ⊥ ∧ B ≠ ⊤

theorem isProperSubcoalgebra_def (Δ : C →ₗ[R] C ⊗[R] C) (B : Submodule R C) :
    IsProperSubcoalgebra Δ B = (IsSubcoalgebra Δ B ∧ B ≠ ⊥ ∧ B ≠ ⊤) := by rfl

@[simp, grind =] theorem isProperSubcoalgebra_iff (Δ : C →ₗ[R] C ⊗[R] C) (B : Submodule R C) :
    IsProperSubcoalgebra Δ B ↔ IsSubcoalgebra Δ B ∧ B ≠ ⊥ ∧ B ≠ ⊤ := Iff.rfl

/-- A nonzero coalgebra `(C, Δ)` is *simple* if it has no proper subcoalgebras. -/
def IsSimpleCoalgebra (Δ : C →ₗ[R] C ⊗[R] C) : Prop :=
  Nontrivial C ∧ ∀ B : Submodule R C, IsSubcoalgebra Δ B → B = ⊥ ∨ B = ⊤

theorem isSimpleCoalgebra_def (Δ : C →ₗ[R] C ⊗[R] C) : IsSimpleCoalgebra Δ =
    (Nontrivial C ∧ ∀ B : Submodule R C, IsSubcoalgebra Δ B → B = ⊥ ∨ B = ⊤) := by rfl

@[simp, grind =] theorem isSimpleCoalgebra_iff (Δ : C →ₗ[R] C ⊗[R] C) : IsSimpleCoalgebra Δ ↔
    Nontrivial C ∧ ∀ B : Submodule R C, IsSubcoalgebra Δ B → B = ⊥ ∨ B = ⊤ := Iff.rfl

/-- Equivalence between `IsSimpleCoalgebra Δ` and nonexistence of proper subcoalgebras. -/
theorem isSimpleCoalgebra_iff_not_exists_proper (Δ : C →ₗ[R] C ⊗[R] C) :
    IsSimpleCoalgebra Δ ↔ Nontrivial C ∧ ¬ ∃ B : Submodule R C, IsProperSubcoalgebra Δ B := by
  simp only [IsSimpleCoalgebra, IsProperSubcoalgebra, not_exists, not_and, Classical.not_not]
  exact and_congr_right' <| forall_congr' fun _ ↦ imp_congr_right fun _ ↦ or_iff_not_imp_left

/-- Left `C*`-hit action `α · a = ∑ a_{(1)} α(a_{(2)})` of `Module.Dual R C` on `C`. -/
def leftHit (Δ : C →ₗ[R] C ⊗[R] C) (α : Module.Dual R C) (a : C) : C :=
  TensorProduct.rid R C (α.lTensor C (Δ a))

theorem leftHit_def (Δ : C →ₗ[R] C ⊗[R] C) (α : Module.Dual R C) (a : C) :
    leftHit Δ α a = TensorProduct.rid R C (α.lTensor C (Δ a)) := by rfl

/-- Evaluation of `leftHit Δ α a` when `Δ a = u ⊗ₜ v`. -/
theorem leftHit_of_eq_tmul {Δ : C →ₗ[R] C ⊗[R] C} (α : Module.Dual R C) {a u v : C}
    (h : Δ a = u ⊗ₜ[R] v) : leftHit Δ α a = α v • u := by rw [leftHit_def, h]; simp

/-- Right `C*`-hit action `a · α = ∑ α(a_{(1)}) a_{(2)}` of `Module.Dual R C` on `C`. -/
def rightHit (Δ : C →ₗ[R] C ⊗[R] C) (a : C) (α : Module.Dual R C) : C :=
  TensorProduct.lid R C (α.rTensor C (Δ a))

theorem rightHit_def (Δ : C →ₗ[R] C ⊗[R] C) (a : C) (α : Module.Dual R C) :
    rightHit Δ a α = TensorProduct.lid R C (α.rTensor C (Δ a)) := by rfl

/-- Evaluation of `rightHit Δ a α` when `Δ a = u ⊗ₜ v`. -/
theorem rightHit_of_eq_tmul {Δ : C →ₗ[R] C ⊗[R] C} {a u v : C} (α : Module.Dual R C)
    (h : Δ a = u ⊗ₜ[R] v) : rightHit Δ a α = α u • v := by rw [rightHit_def, h]; simp

/-- When `(C, Δ)` is coassociative, `leftHit` satisfies `(f * g) · a = f · (g · a)`. -/
theorem IsCoassociative.leftHit_mul {Δ : C →ₗ[R] C ⊗[R] C} (h : IsCoassociative Δ)
    (f g : DualAlgebra Δ) (a : C) :
    leftHit Δ (f * g).toDual a = leftHit Δ f.toDual (leftHit Δ g.toDual a) := by
  let Φ : (C ⊗[R] C) ⊗[R] C →ₗ[R] C :=
    (TensorProduct.rid R C).toLinearMap ∘ₗ f.toDual.lTensor C ∘ₗ
      (TensorProduct.rid R (C ⊗[R] C)).toLinearMap ∘ₗ g.toDual.lTensor (C ⊗[R] C)
  have hL : ((TensorProduct.rid R C).toLinearMap ∘ₗ f.toDual.lTensor C ∘ₗ Δ ∘ₗ
        (TensorProduct.rid R C).toLinearMap ∘ₗ g.toDual.lTensor C) = Φ ∘ₗ Δ.rTensor C :=
    TensorProduct.ext' fun u v ↦ by simp [Φ]
  have hR : Φ ∘ₗ (TensorProduct.assoc R C C C).symm.toLinearMap ∘ₗ Δ.lTensor C =
      (TensorProduct.rid R C).toLinearMap ∘ₗ (dualMul Δ f.toDual g.toDual).lTensor C :=
    TensorProduct.ext' fun u v ↦ by
      have hv : Φ ∘ₗ (TensorProduct.assoc R C C C).symm.toLinearMap ∘ₗ
          TensorProduct.mk R C (C ⊗[R] C) u = ((TensorProduct.rid R C).toLinearMap ∘ₗ
            TensorProduct.mk R C R u) ∘ₗ TensorProduct.dualDistrib R C C (f.toDual ⊗ₜ g.toDual) :=
        TensorProduct.ext' fun x y ↦ by
          simpa [Φ, mul_smul] using smul_comm (g.toDual y) (f.toDual x) u
      exact congr($hv (Δ v))
  have h1 := congr($hR (Δ a)); have h2 := congr($hL (Δ a))
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, ← (isCoassociative_iff Δ).mp h a] at h1 h2
  simpa [leftHit_def] using h1.symm.trans h2.symm

/-- When `(C, Δ)` is coassociative, `rightHit` satisfies `a · (f * g) = (a · f) · g`. -/
theorem IsCoassociative.rightHit_mul {Δ : C →ₗ[R] C ⊗[R] C} (h : IsCoassociative Δ)
    (a : C) (f g : DualAlgebra Δ) :
    rightHit Δ a (f * g).toDual = rightHit Δ (rightHit Δ a f.toDual) g.toDual := by
  let Φ : (C ⊗[R] C) ⊗[R] C →ₗ[R] C :=
    (TensorProduct.lid R C).toLinearMap ∘ₗ g.toDual.rTensor C ∘ₗ
      (TensorProduct.lid R (C ⊗[R] C)).toLinearMap ∘ₗ
      f.toDual.rTensor (C ⊗[R] C) ∘ₗ (TensorProduct.assoc R C C C).toLinearMap
  have hR : ((TensorProduct.lid R C).toLinearMap ∘ₗ g.toDual.rTensor C ∘ₗ Δ ∘ₗ
        (TensorProduct.lid R C).toLinearMap ∘ₗ f.toDual.rTensor C) =
      Φ ∘ₗ (TensorProduct.assoc R C C C).symm.toLinearMap ∘ₗ Δ.lTensor C :=
    TensorProduct.ext' fun u v ↦ by simp [Φ]
  have hL : Φ ∘ₗ Δ.rTensor C =
      (TensorProduct.lid R C).toLinearMap ∘ₗ (dualMul Δ f.toDual g.toDual).rTensor C :=
    TensorProduct.ext' fun u v ↦ by
      have hu : Φ ∘ₗ LinearMap.flip (TensorProduct.mk R (C ⊗[R] C) C) v =
          ((TensorProduct.lid R C).toLinearMap ∘ₗ LinearMap.flip (TensorProduct.mk R R C) v) ∘ₗ
            TensorProduct.dualDistrib R C C (f.toDual ⊗ₜ g.toDual) :=
        TensorProduct.ext' fun x y ↦ by simp [Φ, mul_smul]
      exact congr($hu (Δ u))
  have h1 := congr($hL (Δ a)); have h2 := congr($hR (Δ a))
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, (isCoassociative_iff Δ).mp h a] at h1 h2
  simpa [rightHit_def] using h1.symm.trans h2.symm

/-- For coassociative `Δ`, `leftHit` and `rightHit` commute: `(f · a) · g = f · (a · g)`. -/
theorem IsCoassociative.rightHit_leftHit {Δ : C →ₗ[R] C ⊗[R] C} (h : IsCoassociative Δ)
    (f g : DualAlgebra Δ) (a : C) :
    rightHit Δ (leftHit Δ f.toDual a) g.toDual = leftHit Δ f.toDual (rightHit Δ a g.toDual) := by
  let Φ : (C ⊗[R] C) ⊗[R] C →ₗ[R] C :=
    (TensorProduct.lid R C).toLinearMap ∘ₗ g.toDual.rTensor C ∘ₗ
      (TensorProduct.rid R (C ⊗[R] C)).toLinearMap ∘ₗ f.toDual.lTensor (C ⊗[R] C)
  have hL : ((TensorProduct.lid R C).toLinearMap ∘ₗ g.toDual.rTensor C ∘ₗ Δ ∘ₗ
        (TensorProduct.rid R C).toLinearMap ∘ₗ f.toDual.lTensor C) = Φ ∘ₗ Δ.rTensor C :=
    TensorProduct.ext' fun u v ↦ by simp [Φ]
  have hR : Φ ∘ₗ (TensorProduct.assoc R C C C).symm.toLinearMap ∘ₗ Δ.lTensor C =
      (TensorProduct.rid R C).toLinearMap ∘ₗ f.toDual.lTensor C ∘ₗ Δ ∘ₗ
        (TensorProduct.lid R C).toLinearMap ∘ₗ g.toDual.rTensor C :=
    TensorProduct.ext' fun u v ↦ by
      have hv : Φ ∘ₗ (TensorProduct.assoc R C C C).symm.toLinearMap ∘ₗ
          TensorProduct.mk R C (C ⊗[R] C) u =
          g.toDual u • ((TensorProduct.rid R C).toLinearMap ∘ₗ f.toDual.lTensor C) :=
        TensorProduct.ext' fun x y ↦ by simpa [Φ] using smul_comm (f.toDual y) (g.toDual u) x
      simpa using congr($hv (Δ v))
  have h1 := congr($hL (Δ a)); have h2 := congr($hR (Δ a))
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, (isCoassociative_iff Δ).mp h a] at h1 h2
  simpa [leftHit_def, rightHit_def] using h1.trans h2

end Subcoalgebras

section Lemma2

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- If `∑ i, a i ⊗ₜ b i` lies in `W ⊗ W` inside `V ⊗ V` over a field `F` and the vectors `a i`
are linearly independent, then every right factor `b i` belongs to `W`. -/
theorem lemma2_right_mem {ι : Type*} [Fintype ι] {W : Submodule F V} {a b : ι → V}
    (ha : LinearIndependent F a)
    (hmem : ∑ i, a i ⊗ₜ[F] b i ∈ LinearMap.range (TensorProduct.map W.subtype W.subtype)) :
    ∀ i : ι, b i ∈ W := by
  classical
  obtain ⟨α, hα⟩ := ha.exists_dual_forall_apply_eq_ite; intro j
  let φ : V ⊗[F] V →ₗ[F] V := (TensorProduct.lid F V).toLinearMap ∘ₗ (α j).rTensor V
  have hφW : ∀ t ∈ LinearMap.range (TensorProduct.map W.subtype W.subtype), φ t ∈ W := by
    rintro _ ⟨u, rfl⟩; induction u using TensorProduct.inductionOn with
    | tmul x y => simpa [φ] using W.smul_mem (α j x.1) y.2
    | add _ _ h₁ h₂ => simpa [map_add] using W.add_mem h₁ h₂
  have hφa : φ (∑ i, a i ⊗ₜ[F] b i) = b j := by
    rw [map_sum]
    have hterm : ∀ i : ι, φ (a i ⊗ₜ[F] b i) = if j = i then b i else 0 := fun i ↦ by
      simp [φ, hα j i]
    simp [hterm]
  exact hφa ▸ hφW _ hmem

/-- Symmetric form: if `∑ i, a i ⊗ₜ b i` lies in `W ⊗ W` over `F` and `b i` are linearly
independent, then every left factor `a i` belongs to `W`. -/
theorem lemma2_left_mem {ι : Type*} [Fintype ι] {W : Submodule F V} {a b : ι → V}
    (hb : LinearIndependent F b)
    (hmem : ∑ i, a i ⊗ₜ[F] b i ∈ LinearMap.range (TensorProduct.map W.subtype W.subtype)) :
    ∀ i : ι, a i ∈ W := by
  obtain ⟨u, hu⟩ := hmem
  have heq : TensorProduct.map W.subtype W.subtype ∘ₗ (TensorProduct.comm F W W).toLinearMap =
      (TensorProduct.comm F V V).toLinearMap ∘ₗ TensorProduct.map W.subtype W.subtype :=
    TensorProduct.ext' fun _ _ ↦ rfl
  exact lemma2_right_mem hb ⟨TensorProduct.comm F W W u,
    by simpa [map_sum] using congr($heq u).trans (congrArg (TensorProduct.comm F V V) hu)⟩

/-- For a nonzero pure tensor `x ⊗ₜ y ∈ W ⊗ W` over a field `F`, both `x ∈ W` and `y ∈ W`. -/
theorem tmul_mem_range_subtype_imp {W : Submodule F V} {x y : V} (hx : x ≠ 0) (hy : y ≠ 0)
    (hmem : x ⊗ₜ[F] y ∈ LinearMap.range (TensorProduct.map W.subtype W.subtype)) :
    x ∈ W ∧ y ∈ W := by
  have hsum : (∑ _ : Unit, x ⊗ₜ[F] y) ∈ LinearMap.range (TensorProduct.map W.subtype W.subtype) :=
    by simpa using hmem
  have hlix : LinearIndependent F (fun _ : Unit ↦ x) :=
    Fintype.linearIndependent_iff.mpr fun g hg _ ↦ by simpa [hx] using hg
  have hliy : LinearIndependent F (fun _ : Unit ↦ y) :=
    Fintype.linearIndependent_iff.mpr fun g hg _ ↦ by simpa [hy] using hg
  exact ⟨lemma2_left_mem hliy hsum (), lemma2_right_mem hlix hsum ()⟩

end Lemma2

section SubcoalgebrasField

variable {F C : Type*} [Field F] [AddCommGroup C] [Module F C]

/-- Over a field `F`, `B ≤ C` is a subcoalgebra of `(C, Δ)` iff `B` is closed under `leftHit` and
`rightHit` by all linear forms in `Module.Dual F C`. -/
theorem isSubcoalgebra_iff_hit_mem (Δ : C →ₗ[F] C ⊗[F] C) (B : Submodule F C) :
    IsSubcoalgebra Δ B ↔
      ∀ b ∈ B, ∀ α : Module.Dual F C, leftHit Δ α b ∈ B ∧ rightHit Δ b α ∈ B := by
  classical
  refine ⟨fun hB b hb α ↦ ?_, fun h b hb ↦ ?_⟩
  · obtain ⟨u, hu⟩ := hB b hb; rw [leftHit_def, rightHit_def, ← hu]; clear hu
    induction u using TensorProduct.inductionOn with
    | tmul x y =>
      exact ⟨by simpa using B.smul_mem (α y.1) x.2, by simpa using B.smul_mem (α x.1) y.2⟩
    | add _ _ h₁ h₂ => simp only [map_add]; exact ⟨B.add_mem h₁.1 h₂.1, B.add_mem h₁.2 h₂.2⟩
  · let e := Module.Basis.ofVectorSpace F C; let c := (e.tensorProduct e).repr (Δ b)
    let S₁ := c.support.image Prod.fst; let S₂ := c.support.image Prod.snd
    have hsub : c.support ⊆ S₁ ×ˢ S₂ := fun p hp ↦
      Finset.mem_product.mpr ⟨Finset.mem_image_of_mem Prod.fst hp,
        Finset.mem_image_of_mem Prod.snd hp⟩
    have hΔ1 : Δ b = ∑ i ∈ S₁, e i ⊗ₜ[F] (∑ j ∈ S₂, c (i, j) • e j) := by
      rw [basis_repr_sum_support (e.tensorProduct e) (Δ b),
        Finset.sum_subset hsub (fun p _ hp ↦ by rw [Finsupp.notMem_support_iff.mp hp, zero_smul]),
        Finset.sum_product]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [c, tmul_sum, TensorProduct.tmul_smul]
    let v : _ → C := fun i ↦ ∑ j ∈ S₂, c (i, j) • e j
    have hvB : ∀ i ∈ S₁, v i ∈ B := fun i hi ↦ by
      have hrh : rightHit Δ b (e.coord i) = v i := by
        rw [rightHit_def, hΔ1, map_sum, map_sum]
        have hterm : ∀ i' ∈ S₁, TensorProduct.lid F C ((e.coord i).rTensor C (e i' ⊗ₜ[F] v i')) =
            if i' = i then v i else 0 := fun i' _ ↦ by
          by_cases h' : i' = i; · subst h'; simp
          · simp [Module.Basis.coord_apply, h']
        rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' S₁ i]; simp only [hi, ↓reduceIte]
      exact hrh ▸ (h b hb (e.coord i)).2
    let f := Module.Basis.ofVectorSpace F B; let w : ∀ i, i ∈ S₁ → B := fun i hi ↦ ⟨v i, hvB i hi⟩
    let T := S₁.attach.biUnion (fun i ↦ (f.repr (w i.1 i.2)).support)
    have hvi : ∀ i : {x // x ∈ S₁}, v i.1 = ∑ k ∈ T, (f.repr (w i.1 i.2) k) • (f k : C) :=
      fun i ↦ by
        have hsubT : (f.repr (w i.1 i.2)).support ⊆ T := fun k hk ↦
          Finset.mem_biUnion.mpr ⟨i, Finset.mem_attach _ _, hk⟩
        have hval := congrArg Subtype.val (basis_repr_sum_support f (w i.1 i.2)); push_cast at hval
        rwa [Finset.sum_subset hsubT (fun k _ hk ↦ by
          rw [Finsupp.notMem_support_iff.mp hk, zero_smul])] at hval
    let u : _ → C := fun k ↦ ∑ i ∈ S₁.attach, (f.repr (w i.1 i.2) k) • e i.1
    have hΔ2 : Δ b = ∑ k ∈ T, u k ⊗ₜ[F] (f k : C) := by
      rw [hΔ1, ← Finset.sum_attach S₁ (fun i ↦ e i ⊗ₜ[F] v i)]
      simp_rw [hvi, tmul_sum]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [sum_tmul]
      exact Finset.sum_congr rfl fun i _ ↦ (smul_tmul (f.repr (w i.1 i.2) k) (e i.1) (f k : C)).symm
    have huB : ∀ k ∈ T, u k ∈ B := fun k hk ↦ by
      let α := Subspace.dualLift B (f.coord k)
      have hlh : leftHit Δ α b = u k := by
        rw [leftHit_def, hΔ2, map_sum, map_sum]
        have hterm : ∀ k' ∈ T, TensorProduct.rid F C (α.lTensor C (u k' ⊗ₜ[F] (f k' : C))) =
            if k' = k then u k else 0 := fun k' _ ↦ by
          have hα : α (f k' : C) = f.coord k (f k') := Subspace.dualLift_of_subtype (f k')
          by_cases h' : k' = k; · subst h'; simp [hα]
          · simp [hα, Module.Basis.coord_apply, h']
        rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' T k]; simp only [hk, ↓reduceIte]
      exact hlh ▸ (h b hb α).1
    refine ⟨∑ k ∈ T.attach, (⟨u k.1, huB k.1 k.2⟩ : B) ⊗ₜ[F] f k.1, ?_⟩
    rw [map_sum, hΔ2, ← Finset.sum_attach T (fun k ↦ u k ⊗ₜ[F] (f k : C))]; rfl

/-- Arbitrary intersection of subcoalgebras over a field `F`. -/
theorem isSubcoalgebra_sInf (Δ : C →ₗ[F] C ⊗[F] C) {𝒜 : Set (Submodule F C)}
    (h𝒜 : ∀ B ∈ 𝒜, IsSubcoalgebra Δ B) : IsSubcoalgebra Δ (sInf 𝒜) := by
  rw [isSubcoalgebra_iff_hit_mem]; intro b hb α
  exact ⟨Submodule.mem_sInf.mpr fun B hB ↦
      ((isSubcoalgebra_iff_hit_mem Δ B).mp (h𝒜 B hB) b (Submodule.mem_sInf.mp hb B hB) α).1,
    Submodule.mem_sInf.mpr fun B hB ↦
      ((isSubcoalgebra_iff_hit_mem Δ B).mp (h𝒜 B hB) b (Submodule.mem_sInf.mp hb B hB) α).2⟩

/-- Indexed intersection of subcoalgebras over a field `F`. -/
theorem isSubcoalgebra_iInf {ι : Type*} (Δ : C →ₗ[F] C ⊗[F] C) {B : ι → Submodule F C}
    (hB : ∀ i, IsSubcoalgebra Δ (B i)) : IsSubcoalgebra Δ (⨅ i, B i) :=
  isSubcoalgebra_sInf Δ <| Set.forall_mem_range.mpr hB

/-- Smallest subcoalgebra `Coalg(S)` of `(C, Δ)` containing `S ⊆ C`. -/
def subcoalgebraGenerated (Δ : C →ₗ[F] C ⊗[F] C) (S : Set C) : Submodule F C :=
  sInf {B : Submodule F C | IsSubcoalgebra Δ B ∧ S ⊆ (B : Set C)}

theorem subcoalgebraGenerated_def (Δ : C →ₗ[F] C ⊗[F] C) (S : Set C) :
    subcoalgebraGenerated Δ S =
      sInf {B : Submodule F C | IsSubcoalgebra Δ B ∧ S ⊆ (B : Set C)} := by rfl

/-- The generated subcoalgebra `subcoalgebraGenerated Δ S` is indeed a subcoalgebra. -/
theorem isSubcoalgebra_subcoalgebraGenerated (Δ : C →ₗ[F] C ⊗[F] C) (S : Set C) :
    IsSubcoalgebra Δ (subcoalgebraGenerated Δ S) := isSubcoalgebra_sInf Δ fun _ h ↦ h.1

/-- A set `S` is contained in the subcoalgebra `subcoalgebraGenerated Δ S` it generates. -/
theorem subset_subcoalgebraGenerated (Δ : C →ₗ[F] C ⊗[F] C) (S : Set C) :
    S ⊆ (subcoalgebraGenerated Δ S : Set C) :=
  fun _ hx ↦ Submodule.mem_sInf.mpr fun _ hB ↦ hB.2 hx

/-- Minimality of `subcoalgebraGenerated Δ S`: any subcoalgebra containing `S` contains it. -/
theorem subcoalgebraGenerated_le {Δ : C →ₗ[F] C ⊗[F] C} {S : Set C} {B : Submodule F C}
    (hB : IsSubcoalgebra Δ B) (hS : S ⊆ (B : Set C)) : subcoalgebraGenerated Δ S ≤ B :=
  sInf_le ⟨hB, hS⟩

/-- A coalgebra `(C, Δ)` over `F` is *locally finite* if every finitely generated `Coalg(S)` is
finite-dimensional. -/
def IsLocallyFinite (Δ : C →ₗ[F] C ⊗[F] C) : Prop :=
  ∀ S : Set C, S.Finite → Module.Finite F (subcoalgebraGenerated Δ S)

theorem isLocallyFinite_def (Δ : C →ₗ[F] C ⊗[F] C) : IsLocallyFinite Δ =
    (∀ S : Set C, S.Finite → Module.Finite F (subcoalgebraGenerated Δ S)) := by rfl

@[simp, grind =] theorem isLocallyFinite_iff (Δ : C →ₗ[F] C ⊗[F] C) : IsLocallyFinite Δ ↔
    ∀ S : Set C, S.Finite → Module.Finite F (subcoalgebraGenerated Δ S) := Iff.rfl

end SubcoalgebrasField

/-! ### 4. Coderivations and differential coalgebras -/

section Coderivations

variable {R C : Type*} [CommRing R] [AddCommGroup C] [Module R C]

/-- `d : C →ₗ[R] C` is a *coderivation* of `(C, Δ)` if `Δ ∘ d = (d ⊗ id + id ⊗ d) ∘ Δ`. -/
def IsCoderivation (Δ : C →ₗ[R] C ⊗[R] C) (d : C →ₗ[R] C) : Prop :=
  Δ ∘ₗ d = (TensorProduct.map d LinearMap.id + TensorProduct.map LinearMap.id d) ∘ₗ Δ

theorem isCoderivation_def (Δ : C →ₗ[R] C ⊗[R] C) (d : C →ₗ[R] C) : IsCoderivation Δ d =
    (Δ ∘ₗ d = (TensorProduct.map d LinearMap.id + TensorProduct.map LinearMap.id d) ∘ₗ Δ) := by rfl

@[simp, grind =] theorem isCoderivation_iff (Δ : C →ₗ[R] C ⊗[R] C) (d : C →ₗ[R] C) :
    IsCoderivation Δ d ↔ ∀ a : C, Δ (d a) = TensorProduct.map d LinearMap.id (Δ a) +
      TensorProduct.map LinearMap.id d (Δ a) := LinearMap.ext_iff

/-- The transpose linear endomorphism `d*` transported to `DualAlgebra Δ`. -/
def dualDeriv (Δ : C →ₗ[R] C ⊗[R] C) (d : C →ₗ[R] C) : DualAlgebra Δ →ₗ[R] DualAlgebra Δ :=
  (DualAlgebra.ofDual Δ).toLinearMap ∘ₗ d.dualMap ∘ₗ (DualAlgebra.toDualEquiv Δ).toLinearMap

theorem dualDeriv_def (Δ : C →ₗ[R] C ⊗[R] C) (d : C →ₗ[R] C) : dualDeriv Δ d =
    (DualAlgebra.ofDual Δ).toLinearMap ∘ₗ d.dualMap ∘ₗ
      (DualAlgebra.toDualEquiv Δ).toLinearMap := by rfl

@[simp, grind =] theorem dualDeriv_toDual (Δ : C →ₗ[R] C ⊗[R] C) (d : C →ₗ[R] C)
    (f : DualAlgebra Δ) : (dualDeriv Δ d f).toDual = d.dualMap f.toDual := by rfl

@[simp, grind =] theorem dualDeriv_apply (Δ : C →ₗ[R] C ⊗[R] C) (d : C →ₗ[R] C) (f : DualAlgebra Δ)
    (a : C) : dualDeriv Δ d f a = f (d a) := by rfl

/-- For a coderivation `d` of `(C, Δ)`, `dualDeriv Δ d` is a derivation of `DualAlgebra Δ`. -/
theorem lemma1_dualDeriv_mul {Δ : C →ₗ[R] C ⊗[R] C} {d : C →ₗ[R] C} (hd : IsCoderivation Δ d)
    (f g : DualAlgebra Δ) :
    dualDeriv Δ d (f * g) = dualDeriv Δ d f * g + f * dualDeriv Δ d g :=
  DualAlgebra.ext fun a ↦ by
    rw [dualDeriv_apply, DualAlgebra.mul_apply, (isCoderivation_iff Δ d).mp hd a, map_add,
      dualDistrib_map_apply, dualDistrib_map_apply]; rfl

/-- If `(C, Δ, d)` is a coassociative, cocommutative differential coalgebra, then `DualAlgebra Δ`
is an associative, commutative differential algebra under `dualDeriv Δ d`. -/
theorem cor1_dualAlgebra_diffAlgebra {Δ : C →ₗ[R] C ⊗[R] C} {d : C →ₗ[R] C}
    (ha : IsCoassociative Δ) (hc : IsCocommutative Δ) (hd : IsCoderivation Δ d) :
    (∀ f g h : DualAlgebra Δ, f * g * h = f * (g * h)) ∧
      (∀ f g : DualAlgebra Δ, f * g = g * f) ∧
      ∀ f g : DualAlgebra Δ, dualDeriv Δ d (f * g) = dualDeriv Δ d f * g + f * dualDeriv Δ d g :=
  ⟨ha.mul_assoc, hc.mul_comm, lemma1_dualDeriv_mul hd⟩

/-- A submodule `B ≤ C` is a *differential subcoalgebra* if `B` is a subcoalgebra and `d(B) ⊆ B`. -/
def IsDiffSubcoalgebra (Δ : C →ₗ[R] C ⊗[R] C) (d : C →ₗ[R] C) (B : Submodule R C) : Prop :=
  IsSubcoalgebra Δ B ∧ ∀ b ∈ B, d b ∈ B

theorem isDiffSubcoalgebra_def (Δ : C →ₗ[R] C ⊗[R] C) (d : C →ₗ[R] C) (B : Submodule R C) :
    IsDiffSubcoalgebra Δ d B = (IsSubcoalgebra Δ B ∧ ∀ b ∈ B, d b ∈ B) := by rfl

@[simp, grind =] theorem isDiffSubcoalgebra_iff (Δ : C →ₗ[R] C ⊗[R] C) (d : C →ₗ[R] C)
    (B : Submodule R C) : IsDiffSubcoalgebra Δ d B ↔ IsSubcoalgebra Δ B ∧ ∀ b ∈ B, d b ∈ B :=
  Iff.rfl

/-- A nonzero differential coalgebra `(C, Δ, d)` is *simple* if every differential subcoalgebra is
`⊥` or `⊤`. -/
def IsSimpleDiffCoalgebra (Δ : C →ₗ[R] C ⊗[R] C) (d : C →ₗ[R] C) : Prop :=
  Nontrivial C ∧ ∀ B : Submodule R C, IsDiffSubcoalgebra Δ d B → B = ⊥ ∨ B = ⊤

theorem isSimpleDiffCoalgebra_def (Δ : C →ₗ[R] C ⊗[R] C) (d : C →ₗ[R] C) :
    IsSimpleDiffCoalgebra Δ d =
      (Nontrivial C ∧ ∀ B : Submodule R C, IsDiffSubcoalgebra Δ d B → B = ⊥ ∨ B = ⊤) := by rfl

@[simp, grind =] theorem isSimpleDiffCoalgebra_iff (Δ : C →ₗ[R] C ⊗[R] C) (d : C →ₗ[R] C) :
    IsSimpleDiffCoalgebra Δ d ↔
      Nontrivial C ∧ ∀ B : Submodule R C, IsDiffSubcoalgebra Δ d B → B = ⊥ ∨ B = ⊤ := Iff.rfl

end Coderivations

section CoderivationsField

variable {F C : Type*} [Field F] [AddCommGroup C] [Module F C]

/-- Arbitrary intersection of differential subcoalgebras over a field `F`. -/
theorem isDiffSubcoalgebra_sInf (Δ : C →ₗ[F] C ⊗[F] C) (d : C →ₗ[F] C) {𝒜 : Set (Submodule F C)}
    (h𝒜 : ∀ B ∈ 𝒜, IsDiffSubcoalgebra Δ d B) : IsDiffSubcoalgebra Δ d (sInf 𝒜) :=
  ⟨isSubcoalgebra_sInf Δ fun B hB ↦ (h𝒜 B hB).1,
    fun b hb ↦ Submodule.mem_sInf.mpr fun B hB ↦ (h𝒜 B hB).2 b (Submodule.mem_sInf.mp hb B hB)⟩

/-- Smallest differential subcoalgebra of `(C, Δ, d)` containing `S ⊆ C`. -/
def diffSubcoalgebraGenerated (Δ : C →ₗ[F] C ⊗[F] C) (d : C →ₗ[F] C) (S : Set C) : Submodule F C :=
  sInf {B : Submodule F C | IsDiffSubcoalgebra Δ d B ∧ S ⊆ (B : Set C)}

theorem diffSubcoalgebraGenerated_def (Δ : C →ₗ[F] C ⊗[F] C) (d : C →ₗ[F] C) (S : Set C) :
    diffSubcoalgebraGenerated Δ d S =
      sInf {B : Submodule F C | IsDiffSubcoalgebra Δ d B ∧ S ⊆ (B : Set C)} := by rfl

/-- The generated differential subcoalgebra `diffSubcoalgebraGenerated Δ d S` is closed. -/
theorem isDiffSubcoalgebra_diffSubcoalgebraGenerated (Δ : C →ₗ[F] C ⊗[F] C) (d : C →ₗ[F] C)
    (S : Set C) : IsDiffSubcoalgebra Δ d (diffSubcoalgebraGenerated Δ d S) :=
  isDiffSubcoalgebra_sInf Δ d fun _ h ↦ h.1

/-- A set `S` lies inside the differential subcoalgebra `diffSubcoalgebraGenerated Δ d S`. -/
theorem subset_diffSubcoalgebraGenerated (Δ : C →ₗ[F] C ⊗[F] C) (d : C →ₗ[F] C) (S : Set C) :
    S ⊆ (diffSubcoalgebraGenerated Δ d S : Set C) :=
  fun _ hx ↦ Submodule.mem_sInf.mpr fun _ hB ↦ hB.2 hx

/-- Any differential subcoalgebra containing `S` contains `diffSubcoalgebraGenerated Δ d S`. -/
theorem diffSubcoalgebraGenerated_le {Δ : C →ₗ[F] C ⊗[F] C} {d : C →ₗ[F] C} {S : Set C}
    {B : Submodule F C} (hB : IsDiffSubcoalgebra Δ d B) (hS : S ⊆ (B : Set C)) :
    diffSubcoalgebraGenerated Δ d S ≤ B := sInf_le ⟨hB, hS⟩

/-- A differential coalgebra `(C, Δ, d)` over `F` is *locally finite* if every finitely generated
differential subcoalgebra is finite-dimensional. -/
def IsLocallyFiniteDiff (Δ : C →ₗ[F] C ⊗[F] C) (d : C →ₗ[F] C) : Prop :=
  ∀ S : Set C, S.Finite → Module.Finite F (diffSubcoalgebraGenerated Δ d S)

theorem isLocallyFiniteDiff_def (Δ : C →ₗ[F] C ⊗[F] C) (d : C →ₗ[F] C) : IsLocallyFiniteDiff Δ d =
    (∀ S : Set C, S.Finite → Module.Finite F (diffSubcoalgebraGenerated Δ d S)) := by rfl

@[simp, grind =] theorem isLocallyFiniteDiff_iff (Δ : C →ₗ[F] C ⊗[F] C) (d : C →ₗ[F] C) :
    IsLocallyFiniteDiff Δ d ↔
      ∀ S : Set C, S.Finite → Module.Finite F (diffSubcoalgebraGenerated Δ d S) := Iff.rfl

end CoderivationsField

/-! ### 5. Graded dual of a bounded-below degreewise finite-dimensional `ℤ`-graded algebra -/

section GradedDualDefs

variable (R : Type*) [CommSemiring R] (A : ℤ → Type*)
  [∀ i, AddCommMonoid (A i)] [∀ i, Module R (A i)]

/-- The graded dual space `⨁ i : ℤ, A_i*` of a `ℤ`-graded family of `R`-modules `A`. -/
abbrev GradedDualSpace : Type _ := ⨁ i : ℤ, Module.Dual R (A i)

/-- Homogeneous evaluation functional on `GradedDualSpace R A` at degree `i` and `x : A i`. -/
def gradedDualEval (i : ℤ) (x : A i) : Module.Dual R (GradedDualSpace R A) :=
  (Module.Dual.eval R (A i) x) ∘ₗ DirectSum.component R ℤ (fun k ↦ Module.Dual R (A k)) i

end GradedDualDefs

section GradedShift

variable (R : Type*) [CommSemiring R] {A : ℤ → Type*}
  [∀ i, AddCommMonoid (A i)] [∀ i, Module R (A i)]

/-- Linear identification `A i →ₗ[R] A k` along a degree equality `i = k`. -/
def gradedShiftMap {i k : ℤ} (h : i = k) : A i →ₗ[R] A k where
  toFun x := cast (congrArg A h) x
  map_add' _ _ := by subst h; rfl
  map_smul' _ _ := by subst h; rfl

@[simp, grind =] theorem gradedShiftMap_rfl {i : ℤ} (x : A i) :
    gradedShiftMap R (rfl : i = i) x = x := by rfl

end GradedShift

section GradedDualRing

variable {R : Type*} [CommSemiring R] {A : ℤ → Type*}
  [∀ i, AddCommMonoid (A i)] [∀ i, Module R (A i)]

@[simp, grind =] theorem gradedDualEval_lof_same (i : ℤ) (x : A i) (φ : Module.Dual R (A i)) :
    gradedDualEval R A i x (DirectSum.lof R ℤ (fun k ↦ Module.Dual R (A k)) i φ) = φ x := by
  simp [gradedDualEval]

@[simp, grind =] theorem gradedDualEval_lof_ne {i k : ℤ} (hik : k ≠ i) (x : A i)
    (φ : Module.Dual R (A k)) :
    gradedDualEval R A i x (DirectSum.lof R ℤ (fun k ↦ Module.Dual R (A k)) k φ) = 0 := by
  simp [gradedDualEval, DirectSum.component.of, hik]

private lemma rho2_eval_map_lof (i j n p : ℤ) (x : A i) (y : A j)
    (w : Module.Dual R (A n) ⊗[R] Module.Dual R (A p)) :
    rho2 R (GradedDualSpace R A) (gradedDualEval R A i x ⊗ₜ[R] gradedDualEval R A j y)
      (TensorProduct.map (DirectSum.lof R ℤ (fun d ↦ Module.Dual R (A d)) n)
        (DirectSum.lof R ℤ (fun d ↦ Module.Dual R (A d)) p) w) =
      if h : n = i ∧ p = j then
        TensorProduct.dualDistrib R (A n) (A p) w ((h.1.symm ▸ x) ⊗ₜ[R] (h.2.symm ▸ y))
      else 0 := by
  rw [rho2_def, dualDistrib_map_apply]
  by_cases h : n = i ∧ p = j
  · rcases h with ⟨rfl, rfl⟩
    have h1 : (DirectSum.lof R ℤ (fun d ↦ Module.Dual R (A d)) n).dualMap
        (gradedDualEval R A n x) = Module.Dual.eval R (A n) x := LinearMap.ext fun _ ↦ by simp
    have h2 : (DirectSum.lof R ℤ (fun d ↦ Module.Dual R (A d)) p).dualMap
        (gradedDualEval R A p y) = Module.Dual.eval R (A p) y := LinearMap.ext fun _ ↦ by simp
    simp only [and_self, ↓reduceDIte, h1, h2, dualDistrib_eval_tmul]
  · simp only [h, ↓reduceDIte]
    by_cases hni : n = i
    · have h2 : (DirectSum.lof R ℤ (fun d ↦ Module.Dual R (A d)) p).dualMap
          (gradedDualEval R A j y) = 0 :=
        LinearMap.ext fun _ ↦ gradedDualEval_lof_ne (fun hp ↦ h ⟨hni, hp⟩) y _
      simp [h2]
    · have h1 : (DirectSum.lof R ℤ (fun d ↦ Module.Dual R (A d)) n).dualMap
          (gradedDualEval R A i x) = 0 := LinearMap.ext fun _ ↦ gradedDualEval_lof_ne hni x _
      simp [h1]

/-- Graded-dual linear endomorphism `∂*` on `GradedDualSpace R A` induced by a degree-`r`
homogeneous family `∂ : ∀ i : ℤ, A i →ₗ[R] A (i + r)`. -/
def gradedDualCoderiv {r : ℤ} (d : ∀ i : ℤ, A i →ₗ[R] A (i + r)) :
    GradedDualSpace R A →ₗ[R] GradedDualSpace R A :=
  DirectSum.toModule R ℤ _ fun k ↦
    DirectSum.lof R ℤ (fun n ↦ Module.Dual R (A n)) (k - r) ∘ₗ
      (gradedShiftMap R (sub_add_cancel k r) ∘ₗ d (k - r)).dualMap

/-- Action of `gradedDualCoderiv d` on a homogeneous functional `DirectSum.lof _ _ _ k φ`. -/
theorem gradedDualCoderiv_lof {r : ℤ} (d : ∀ i : ℤ, A i →ₗ[R] A (i + r)) (k : ℤ)
    (φ : Module.Dual R (A k)) :
    gradedDualCoderiv d (DirectSum.lof R ℤ (fun n ↦ Module.Dual R (A n)) k φ) =
      DirectSum.lof R ℤ (fun n ↦ Module.Dual R (A n)) (k - r)
        (φ ∘ₗ gradedShiftMap R (sub_add_cancel k r) ∘ₗ d (k - r)) := by
  simp [gradedDualCoderiv]; rfl

@[simp, grind =] theorem gradedDualEval_gradedDualCoderiv_lof_add {r : ℤ}
    (d : ∀ i : ℤ, A i →ₗ[R] A (i + r)) (i : ℤ) (x : A i) (φ : Module.Dual R (A (i + r))) :
    gradedDualEval R A i x
      (gradedDualCoderiv d (DirectSum.lof R ℤ (fun n ↦ Module.Dual R (A n)) (i + r) φ)) =
        φ (d i x) := by
  have hgen : ∀ (k : ℤ) (hk : i + r = k) (ψ : Module.Dual R (A k)),
      gradedDualEval R A i x
        (gradedDualCoderiv d (DirectSum.lof R ℤ (fun n ↦ Module.Dual R (A n)) k ψ)) =
          ψ (gradedShiftMap R hk (d i x)) := fun k hk ψ ↦ by
    rw [gradedDualCoderiv, DirectSum.toModule_lof, LinearMap.comp_apply]
    have hsub : k - r = i := by omega
    subst hsub
    have h0 : sub_add_cancel k r = hk := Subsingleton.elim _ _
    rw [h0, gradedDualEval_lof_same]; rfl
  simpa using hgen (i + r) rfl φ

@[simp, grind =] theorem gradedDualEval_gradedDualCoderiv_lof_of_ne {r i k : ℤ}
    (d : ∀ i : ℤ, A i →ₗ[R] A (i + r)) (h : i + r ≠ k) (x : A i) (φ : Module.Dual R (A k)) :
    gradedDualEval R A i x
      (gradedDualCoderiv d (DirectSum.lof R ℤ (fun n ↦ Module.Dual R (A n)) k φ)) = 0 := by
  rw [gradedDualCoderiv, DirectSum.toModule_lof, LinearMap.comp_apply]
  exact gradedDualEval_lof_ne (fun hkr ↦ h (by omega)) x _

end GradedDualRing

section GradedDualField

variable {F : Type*} [Field F] {A : ℤ → Type*} [∀ i, AddCommGroup (A i)] [∀ i, Module F (A i)]

/-- Every homogeneous component `A i` is finite-dimensional when `A` is bounded below and finite
above `m`. -/
theorem moduleFinite_of_boundedBelow (m : ℤ) (hlow : ∀ i < m, Subsingleton (A i))
    (hfin : ∀ i ≥ m, Module.Finite F (A i)) (i : ℤ) : Module.Finite F (A i) := by
  by_cases hi : m ≤ i; · exact hfin i hi
  · have := hlow i (lt_of_not_ge hi)
    exact ⟨⟨∅, top_unique fun x _ ↦ by rw [Subsingleton.elim x 0]; exact Submodule.zero_mem _⟩⟩

/-- Graded-dual comultiplication `Δ = ρ⁻¹ ∘ m*` on `GradedDualSpace F A = ⨁ k : ℤ, A_k*` for a
`ℤ`-graded `F`-algebra bounded below at `m` and degreewise finite-dimensional. -/
noncomputable def gradedDualComul (hmul : ∀ i j : ℤ, A i →ₗ[F] A j →ₗ[F] A (i + j)) (m : ℤ)
    (hlow : ∀ i < m, Subsingleton (A i)) (hfin : ∀ i ≥ m, Module.Finite F (A i)) :
    GradedDualSpace F A →ₗ[F] GradedDualSpace F A ⊗[F] GradedDualSpace F A :=
  DirectSum.toModule F ℤ _ fun k ↦
    ∑ i ∈ Finset.Icc m (k - m),
      let _ := moduleFinite_of_boundedBelow m hlow hfin i
      let _ := moduleFinite_of_boundedBelow m hlow hfin (k - i)
      TensorProduct.map (DirectSum.lof F ℤ (fun n ↦ Module.Dual F (A n)) i)
        (DirectSum.lof F ℤ (fun n ↦ Module.Dual F (A n)) (k - i)) ∘ₗ
      (TensorProduct.dualDistribEquiv F (A i) (A (k - i))).symm.toLinearMap ∘ₗ
      (gradedShiftMap F (add_sub_cancel i k) ∘ₗ TensorProduct.lift (hmul i (k - i))).dualMap

/-- Action of `gradedDualComul` on a homogeneous functional `DirectSum.lof _ _ _ k φ`. -/
theorem gradedDualComul_lof (hmul : ∀ i j : ℤ, A i →ₗ[F] A j →ₗ[F] A (i + j)) (m : ℤ)
    (hlow : ∀ i < m, Subsingleton (A i)) (hfin : ∀ i ≥ m, Module.Finite F (A i))
    (k : ℤ) (φ : Module.Dual F (A k)) :
    gradedDualComul hmul m hlow hfin (DirectSum.lof F ℤ (fun n ↦ Module.Dual F (A n)) k φ) =
      ∑ i ∈ Finset.Icc m (k - m),
        let _ := moduleFinite_of_boundedBelow m hlow hfin i
        let _ := moduleFinite_of_boundedBelow m hlow hfin (k - i)
        TensorProduct.map (DirectSum.lof F ℤ (fun n ↦ Module.Dual F (A n)) i)
          (DirectSum.lof F ℤ (fun n ↦ Module.Dual F (A n)) (k - i))
          ((TensorProduct.dualDistribEquiv F (A i) (A (k - i))).symm
            ((gradedShiftMap F (add_sub_cancel i k) ∘ₗ
              TensorProduct.lift (hmul i (k - i))).dualMap φ)) := by
  rw [gradedDualComul, DirectSum.toModule_lof, linearMap_sum_apply]; rfl

/-- Characterizing homogeneous pairing identity for `gradedDualComul` at degree `i + j`. -/
@[simp, grind =] theorem rho2_gradedDualComul_lof_add
    (hmul : ∀ i j : ℤ, A i →ₗ[F] A j →ₗ[F] A (i + j)) (m : ℤ)
    (hlow : ∀ i < m, Subsingleton (A i)) (hfin : ∀ i ≥ m, Module.Finite F (A i))
    (i j : ℤ) (φ : Module.Dual F (A (i + j))) (x : A i) (y : A j) :
    rho2 F (GradedDualSpace F A) (gradedDualEval F A i x ⊗ₜ[F] gradedDualEval F A j y)
      (gradedDualComul hmul m hlow hfin
        (DirectSum.lof F ℤ (fun n ↦ Module.Dual F (A n)) (i + j) φ)) = φ (hmul i j x y) := by
  by_cases hi : i < m; · have := hlow i hi; rw [Subsingleton.elim x 0]; simp [gradedDualEval]
  by_cases hj : j < m; · have := hlow j hj; rw [Subsingleton.elim y 0]; simp [gradedDualEval]
  have hiIcc : i ∈ Finset.Icc m (i + j - m) := Finset.mem_Icc.mpr ⟨le_of_not_gt hi, by omega⟩
  rw [gradedDualComul, DirectSum.toModule_lof, linearMap_sum_apply, map_sum]
  have hterm : ∀ n ∈ Finset.Icc m (i + j - m),
      rho2 F (GradedDualSpace F A) (gradedDualEval F A i x ⊗ₜ[F] gradedDualEval F A j y)
        ((let _ := moduleFinite_of_boundedBelow m hlow hfin n
          let _ := moduleFinite_of_boundedBelow m hlow hfin (i + j - n)
          TensorProduct.map (DirectSum.lof F ℤ _ n) (DirectSum.lof F ℤ _ (i + j - n)) ∘ₗ
          (TensorProduct.dualDistribEquiv F (A n) (A (i + j - n))).symm.toLinearMap ∘ₗ
          (gradedShiftMap F (add_sub_cancel n (i + j)) ∘ₗ
            TensorProduct.lift (hmul n (i + j - n))).dualMap) φ) =
        if n = i then φ (hmul i j x y) else 0 := fun n _ ↦ by
    let _ := moduleFinite_of_boundedBelow m hlow hfin n
    let _ := moduleFinite_of_boundedBelow m hlow hfin (i + j - n)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, rho2_eval_map_lof]
    by_cases hni : n = i
    · subst hni; have hsub : n + j - n = j := add_sub_cancel_left n j
      simp only [true_and, hsub, ↓reduceDIte, ↓reduceIte,
        ← TensorProduct.toLinearMap_dualDistribEquiv]
      change (TensorProduct.dualDistribEquiv F (A n) (A (n + j - n))
        ((TensorProduct.dualDistribEquiv F (A n) (A (n + j - n))).symm _)) _ = _
      rw [LinearEquiv.apply_symm_apply]
      have hgen : ∀ (p : ℤ) (hp : p = j) (hadd : n + p = n + j),
          ((gradedShiftMap F hadd ∘ₗ TensorProduct.lift (hmul n p)).dualMap φ)
            (x ⊗ₜ[F] (hp.symm ▸ y)) = φ (hmul n j x y) := by
        rintro _ rfl hadd; rw [Subsingleton.elim hadd rfl]; rfl
      exact hgen (n + j - n) hsub (add_sub_cancel n (n + j))
    · simp [hni]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' _ i]; simp only [hiIcc, ↓reduceIte]

/-- Homogeneous pairing formula for `gradedDualComul` when `i + j = k`. -/
theorem rho2_gradedDualComul_lof_of_add_eq (hmul : ∀ i j : ℤ, A i →ₗ[F] A j →ₗ[F] A (i + j))
    (m : ℤ) (hlow : ∀ i < m, Subsingleton (A i)) (hfin : ∀ i ≥ m, Module.Finite F (A i))
    {i j k : ℤ} (h : i + j = k) (φ : Module.Dual F (A k)) (x : A i) (y : A j) :
    rho2 F (GradedDualSpace F A) (gradedDualEval F A i x ⊗ₜ[F] gradedDualEval F A j y)
      (gradedDualComul hmul m hlow hfin
        (DirectSum.lof F ℤ (fun n ↦ Module.Dual F (A n)) k φ)) = φ (h ▸ hmul i j x y) := by
  subst h; exact rho2_gradedDualComul_lof_add hmul m hlow hfin i j φ x y

/-- Off-diagonal homogeneous pairing of `gradedDualComul` vanishes when `i + j ≠ k`. -/
@[simp, grind =] theorem rho2_gradedDualComul_lof_of_add_ne
    (hmul : ∀ i j : ℤ, A i →ₗ[F] A j →ₗ[F] A (i + j)) (m : ℤ)
    (hlow : ∀ i < m, Subsingleton (A i)) (hfin : ∀ i ≥ m, Module.Finite F (A i))
    {i j k : ℤ} (h : i + j ≠ k) (φ : Module.Dual F (A k)) (x : A i) (y : A j) :
    rho2 F (GradedDualSpace F A) (gradedDualEval F A i x ⊗ₜ[F] gradedDualEval F A j y)
      (gradedDualComul hmul m hlow hfin
        (DirectSum.lof F ℤ (fun n ↦ Module.Dual F (A n)) k φ)) = 0 := by
  rw [gradedDualComul, DirectSum.toModule_lof, linearMap_sum_apply, map_sum]
  refine Finset.sum_eq_zero fun n _ ↦ ?_
  let _ := moduleFinite_of_boundedBelow m hlow hfin n
  let _ := moduleFinite_of_boundedBelow m hlow hfin (k - n)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, rho2_eval_map_lof]
  have hne : ¬ (n = i ∧ k - n = j) := fun ⟨h1, h2⟩ ↦ h (by omega)
  simp only [hne, ↓reduceDIte]

/-- Homogeneous evaluation functionals separate points of
`GradedDualSpace F A ⊗[F] GradedDualSpace F A`. -/
theorem gradedDual_tensor2_eq_of_forall_eval (m : ℤ)
    (hlow : ∀ i < m, Subsingleton (A i)) (hfin : ∀ i ≥ m, Module.Finite F (A i))
    {s t : GradedDualSpace F A ⊗[F] GradedDualSpace F A}
    (h : ∀ (i j : ℤ) (x : A i) (y : A j),
      rho2 F (GradedDualSpace F A) (gradedDualEval F A i x ⊗ₜ[F] gradedDualEval F A j y) s =
        rho2 F (GradedDualSpace F A) (gradedDualEval F A i x ⊗ₜ[F] gradedDualEval F A j y) t) :
    s = t := by
  classical
  suffices h0 : ∀ w : GradedDualSpace F A ⊗[F] GradedDualSpace F A,
      (∀ (i j : ℤ) (x : A i) (y : A j),
        rho2 F (GradedDualSpace F A) (gradedDualEval F A i x ⊗ₜ[F] gradedDualEval F A j y) w = 0) →
        w = 0 from sub_eq_zero.mp <| h0 (s - t) fun i j x y ↦ by rw [map_sub, h, sub_self]
  intro w hw
  let U : Finset ℤ → Submodule F (GradedDualSpace F A) := fun S ↦
    Submodule.span F (⋃ i ∈ S, Set.range (DirectSum.lof F ℤ (fun n ↦ Module.Dual F (A n)) i))
  have hS : ∀ z : GradedDualSpace F A ⊗[F] GradedDualSpace F A,
      ∃ S : Finset ℤ, z ∈ LinearMap.range (TensorProduct.map (U S).subtype (U S).subtype) := by
    intro z; induction z using TensorProduct.inductionOn with
    | tmul u v =>
      let S := u.support ∪ v.support
      have hm : ∀ g : GradedDualSpace F A, g.support ⊆ S → g ∈ U S := fun g hg ↦ by
        have hsum : g = ∑ i ∈ g.support, DirectSum.lof F ℤ _ i (g i) :=
          DirectSum.ext_component F fun k ↦ by
            rw [map_sum]
            by_cases hk : k ∈ g.support
            · rw [Finset.sum_eq_single k (fun b _ hb ↦ by simp [DirectSum.component.of, hb])
                (fun hk' ↦ (hk' hk).elim)]; simp [← DirectSum.apply_eq_component]
            · rw [Finset.sum_eq_zero fun b hb ↦ by
                have hbk : b ≠ k := fun hbk ↦ hk (hbk ▸ hb); simp [DirectSum.component.of, hbk]]
              simpa [← DirectSum.apply_eq_component] using DFinsupp.notMem_support_iff.mp hk
        rw [hsum]; exact Submodule.sum_mem _ fun i hi ↦
          Submodule.subset_span (Set.mem_biUnion (hg hi) ⟨_, rfl⟩)
      exact ⟨S, ⟨u, hm u Finset.subset_union_left⟩ ⊗ₜ[F] ⟨v, hm v Finset.subset_union_right⟩, rfl⟩
    | add _ _ hz₁ hz₂ =>
      obtain ⟨S₁, u₁, rfl⟩ := hz₁; obtain ⟨S₂, u₂, rfl⟩ := hz₂
      have hle₁ : U S₁ ≤ U (S₁ ∪ S₂) :=
        Submodule.span_mono <| Set.biUnion_mono Finset.subset_union_left fun _ _ ↦ le_rfl
      have hle₂ : U S₂ ≤ U (S₁ ∪ S₂) :=
        Submodule.span_mono <| Set.biUnion_mono Finset.subset_union_right fun _ _ ↦ le_rfl
      refine ⟨S₁ ∪ S₂, TensorProduct.map (Submodule.inclusion hle₁) (Submodule.inclusion hle₁) u₁ +
        TensorProduct.map (Submodule.inclusion hle₂) (Submodule.inclusion hle₂) u₂, ?_⟩
      simp only [map_add, ← LinearMap.comp_apply, ← TensorProduct.map_comp,
        Submodule.subtype_comp_inclusion]
  obtain ⟨S, u, rfl⟩ := hS w; apply eq_zero_of_forall_dual_tmul_eq_zero; intro α β
  have hex : ∀ γ : Module.Dual F (GradedDualSpace F A), ∃ x : ∀ i : ℤ, A i,
      (U S).subtype.dualMap (∑ n ∈ S, gradedDualEval F A n (x n)) =
        (U S).subtype.dualMap γ := fun γ ↦ by
    have hsurj : ∀ i : ℤ, ∃ xi : A i, Module.Dual.eval F (A i) xi =
        γ ∘ₗ DirectSum.lof F ℤ (fun d ↦ Module.Dual F (A d)) i := fun i ↦ by
      let _ := moduleFinite_of_boundedBelow m hlow hfin i
      exact (Module.bijective_dual_eval (R := F) (M := A i)).surjective _
    choose x hx using hsurj; refine ⟨x, LinearMap.ext fun ⟨z, hz⟩ ↦ ?_⟩
    refine Submodule.span_induction (p := fun z _ ↦
        (∑ n ∈ S, gradedDualEval F A n (x n)) z = γ z) ?_ (by simp)
        (fun a b _ _ ha hb ↦ by rw [map_add, map_add, ha, hb])
        (fun r a _ ha ↦ by rw [map_smul, map_smul, ha]) hz
    rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨hi, rfl⟩, φ, rfl⟩; rw [linearMap_sum_apply]
    have ht : ∀ n ∈ S, gradedDualEval F A n (x n) (DirectSum.lof F ℤ _ i φ) =
        if n = i then γ (DirectSum.lof F ℤ _ i φ) else 0 := fun n _ ↦ by
      by_cases hni : n = i; · subst hni; simpa using DFunLike.congr_fun (hx n) φ
      · simp [gradedDualEval_lof_ne (Ne.symm hni), hni]
    rw [Finset.sum_congr rfl ht, Finset.sum_ite_eq' S i]; simp only [hi, ↓reduceIte]
  obtain ⟨x, hx⟩ := hex α; obtain ⟨y, hy⟩ := hex β
  rw [rho2_def, dualDistrib_map_apply, ← hx, ← hy, ← dualDistrib_map_apply, ← rho2_def]
  simp only [sum_tmul, tmul_sum, map_sum, linearMap_sum_apply, hw, Finset.sum_const_zero]

end GradedDualField

end Papers.arxiv_2111_13765

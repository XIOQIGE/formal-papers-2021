module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiquan Ren, "Simplicial-like Identities
   for The Paths and The Regular Paths on Discrete Sets", arXiv:2107.09868,
   https://arxiv.org/abs/2107.09868. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_09868.Defs
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.DirectSum.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.Data.Fin.Basic

/-!
# Weighted Boundary and Co-Boundary Operators on Path Spaces

Subsection 2.3 of Shiquan Ren, *"Simplicial-like Identities for The Paths and The Regular Paths on
Discrete Sets"*, `arXiv:2107.09868v1`, formalized under standard Lean axioms.

## Main declarations

- Basis & vector formulas: `weightedBoundaryVec_apply`, `weightedCoboundaryVec_apply`,
  `partialOpSucc_elemPath`, `diffOp_elemPath`.
- Anti-commutativity, adjointness & Newton--Leibniz rules: `partialOp_comp_partialOp`,
  `diffOp_comp_diffOp`, `sum_partialCoord_comp_partialCoord`, `sum_diffCoord_comp_diffCoord`,
  `weightedBoundary_comp_weightedBoundary`, `weightedCoboundary_comp_weightedCoboundary`,
  `pathInner_partialOpSucc`, `pathInner_weightedBoundarySucc`,
  `weightedBoundarySucc_pathJoin_general`, `weightedCoboundary_pathJoin`.
- Exterior algebra lifts: `boundaryExteriorAlgHom`, `coboundaryExteriorAlgHom`.

## Source correspondence

- `main.tex` (`arXiv:2107.09868v1`): Definitions 2.8–2.12, eqs. (2.12)–(2.14), Lemma 2.7,
  Corollary 2.8, Proposition 2.9, Lemma 2.10, Proposition 2.11, Proposition 2.12, eqs.
  (2.19)–(2.20),
  and exterior algebras $T_*(V), T^*(V)$.

## Formalization notes

- Corollary 2.8 truncates both double-sum bounds at $n$ (`counterexample_cor_2_5_y_diffCoord`);
  repaired in `sum_partialCoord_comp_partialCoord` and `sum_diffCoord_comp_diffCoord`.
- Proposition 2.12 eq. (2.20) counts the join-seam slot twice
  (`counterexample_prop_2_5_0_coboundary`); repaired in `weightedCoboundary_pathJoin`.
-/

@[expose] public section

namespace Papers.arxiv_2107_09868

open PathComplex

variable {V : Type*}

/-! ### Coordinate vectors, indicator specializations, and basis formulas -/

/-- Coordinate evaluation $\vec{\partial}^f(\xi)_i = \partial_i^f(\xi)$. -/
@[simp, grind =] theorem weightedBoundaryVec_apply [Fintype V] (f : V → ℝ) (n : ℕ)
    (ξ : PathSpace V n) (i : Fin (n + 1)) : weightedBoundaryVec f n ξ i = weightedFace f n i ξ := by
  simp [weightedBoundaryVec_def, weightedFace_def]

/-- Product-coordinate form $\vec{\partial}^f = (\partial_0^f, \ldots, \partial_n^f)$. -/
theorem weightedBoundaryVec_eq_pi [Fintype V] (f : V → ℝ) (n : ℕ) :
    weightedBoundaryVec f n = LinearMap.pi fun i ↦ weightedFace f n i := by ext ξ i; simp

/-- Coordinate evaluation $\vec{d}^f(\xi)_j = d_j^f(\xi)$. -/
@[simp, grind =] theorem weightedCoboundaryVec_apply [Fintype V] (f : V → ℝ) (n : ℕ)
    (ξ : PathSpace V n) (j : Fin (n + 2)) :
    weightedCoboundaryVec f n ξ j = weightedCoface f n j ξ := by
  simp [weightedCoboundaryVec_def, weightedCoface_def]

/-- Product-coordinate form $\vec{d}^f = (d_0^f, \ldots, d_{n+1}^f)$. -/
theorem weightedCoboundaryVec_eq_pi [Fintype V] (f : V → ℝ) (n : ℕ) :
    weightedCoboundaryVec f n = LinearMap.pi fun j ↦ weightedCoface f n j := by ext ξ j; simp

/-- Coordinate sum $\frac{\partial}{\partial v} = \sum_{i=0}^n \frac{\partial_i}{\partial v}$. -/
theorem partialOp_eq_sum_partialCoord [Fintype V] (v : V) (n : ℕ) :
    partialOp v n = ∑ i : Fin (n + 1), partialCoord v n i := by
  ext ξ; simp [partialOp_def, weightedBoundary_def, weightedFace_def, kroneckerDelta_comm v]

/-- Positive-degree sum $\frac{\partial}{\partial v} = \sum_{i=0}^{m+1} \partial_i/\partial v$. -/
theorem partialOpSucc_eq_sum_partialCoordSucc [Fintype V] (v : V) (m : ℕ) :
    partialOpSucc v m = ∑ i : Fin (m + 2), partialCoordSucc v m i := by
  ext ξ
  simp [partialOpSucc_def, weightedBoundarySucc_def, weightedFaceSucc_def, kroneckerDelta_comm v]

/-- Coordinate sum $dv = \sum_{j=0}^{n+1} d_j v$ on $\Lambda_n(V)$. -/
theorem diffOp_eq_sum_diffCoord [Fintype V] (v : V) (n : ℕ) :
    diffOp v n = ∑ j : Fin (n + 2), diffCoord v n j := by
  ext ξ; simp [diffOp_def, weightedCoboundary_def, weightedCoface_def, kroneckerDelta_comm v]

/-- Basis formula $\frac{\partial}{\partial v}(e_p) = \delta(v, p_0) e_\emptyset$ in degree $0$. -/
theorem partialOp_zero_elemPath [Fintype V] (v : V) (p : Fin 1 → V) :
    partialOp v 0 (elemPath p) = kroneckerDelta v (p 0) • emptyPath V := by
  rw [partialOp_eq_sum_partialCoord, LinearMap.sum_apply, Fin.sum_univ_one,
    partialCoord_zero_elemPath]

/-- Basis formula for $\frac{\partial}{\partial v}(e_p)$ in `PathSpace V m`. -/
theorem partialOpSucc_elemPath [Fintype V] (v : V) (m : ℕ) (p : Fin (m + 2) → V) :
    partialOpSucc v m (elemPath p) = ∑ i : Fin (m + 2),
      ((-1 : ℝ) ^ (i : ℕ) * kroneckerDelta v (p i)) • elemPath (p ∘ i.succAbove) := by
  simp [partialOpSucc_eq_sum_partialCoordSucc]

/-- Basis formula for `partialOp` on elementary $(m + 1)$-paths into `PathSpaceAt`. -/
theorem partialOp_succ_elemPath [Fintype V] (v : V) (m : ℕ) (p : Fin (m + 2) → V) :
    partialOp v (m + 1) (elemPath p) = ∑ i : Fin (m + 2),
      ((-1 : ℝ) ^ (i : ℕ) * kroneckerDelta v (p i)) •
        pathSpaceAtSuccSubOne V m (elemPath (p ∘ i.succAbove)) := by
  rw [partialOp_eq_sum_partialCoord, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun i _ ↦ partialCoord_succ_elemPath v m i p

/-- Basis formula $dv(e_p) = \sum_{j=0}^{n+1} (-1)^j e_{\mathrm{insertNth}_j(v, p)}$. -/
theorem diffOp_elemPath [Fintype V] (v : V) (n : ℕ) (p : Fin (n + 1) → V) :
    diffOp v n (elemPath p) = ∑ j : Fin (n + 2), (-1 : ℝ) ^ (j : ℕ) • elemPath (j.insertNth v p) :=
  by simp [diffOp_eq_sum_diffCoord]

private theorem weightedFace_zero_elemPath [Fintype V] (f : V → ℝ) (i : Fin 1) (p : Fin 1 → V) :
    weightedFace f 0 i (elemPath p) = f (p 0) • emptyPath V := by
  let e : PathSpaceAt V (((0 : ℕ) : ℤ) - 1) := emptyPath V
  have hp : ∀ v, partialCoord v 0 i (elemPath p) = kroneckerDelta v (p 0) • e :=
    fun v ↦ partialCoord_zero_elemPath v i p
  change weightedFace f 0 i (elemPath p) = f (p 0) • e; rw [weightedFace_def, LinearMap.sum_apply]
  simp_rw [LinearMap.smul_apply, hp, smul_smul, ← Finset.sum_smul, sum_mul_kroneckerDelta]

private theorem weightedFaceSucc_elemPath [Fintype V] (f : V → ℝ) (m : ℕ) (i : Fin (m + 2))
    (p : Fin (m + 2) → V) : weightedFaceSucc f m i (elemPath p) =
      ((-1 : ℝ) ^ (i : ℕ) * f (p i)) • elemPath (p ∘ i.succAbove) := by
  rw [weightedFaceSucc_def, LinearMap.sum_apply]
  simp_rw [LinearMap.smul_apply, partialCoordSucc_elemPath, smul_smul, ← Finset.sum_smul]
  congr 1; simp_rw [← mul_assoc, mul_comm (f _), mul_assoc, ← Finset.mul_sum,
    sum_mul_kroneckerDelta]

private theorem pathSpace_apply₂_eq {n m : ℕ} {M : Type*} [AddCommMonoid M] [Module ℝ M]
    (Φ Ψ : PathSpace V n →ₗ[ℝ] PathSpace V m →ₗ[ℝ] M)
    (h : ∀ p q, Φ (elemPath p) (elemPath q) = Ψ (elemPath p) (elemPath q))
    (ξ : PathSpace V n) (η : PathSpace V m) : Φ ξ η = Ψ ξ η :=
  DFunLike.congr_fun (DFunLike.congr_fun
    (pathSpace_linearMap_ext fun p ↦ pathSpace_linearMap_ext fun q ↦ h p q) ξ) η

/-! ### Coordinate double sums and vertex anti-commutativity -/

private def swapPairEquiv (n : ℕ) : Fin (n + 2) × Fin (n + 1) ≃ Fin (n + 2) × Fin (n + 1) where
  toFun ij := (ij.1.succAbove ij.2, ij.2.predAbove ij.1)
  invFun ij := (ij.1.succAbove ij.2, ij.2.predAbove ij.1)
  left_inv _ := Prod.ext (Fin.succAbove_succAbove_predAbove ..)
    (Fin.predAbove_predAbove_succAbove ..)
  right_inv _ := Prod.ext (Fin.succAbove_succAbove_predAbove ..)
    (Fin.predAbove_predAbove_succAbove ..)

private theorem sign_succAbove_predAbove {n : ℕ} (i : Fin (n + 2)) (j : Fin (n + 1)) :
    (-1 : ℝ) ^ (i : ℕ) * (-1 : ℝ) ^ (j : ℕ) =
      -((-1 : ℝ) ^ (i.succAbove j : ℕ) * (-1 : ℝ) ^ (j.predAbove i : ℕ)) := by
  have hp : (j.predAbove i : ℕ) = if j.val < i.val then i.val - 1 else i.val := by
    simp only [Fin.predAbove, Fin.lt_def, Fin.val_castSucc]; split_ifs <;> simp
  rw [← pow_add, ← pow_add]
  have hval : (i.succAbove j : ℕ) + (j.predAbove i : ℕ) = (i : ℕ) + (j : ℕ) + 1 ∨
      (i : ℕ) + (j : ℕ) = (i.succAbove j : ℕ) + (j.predAbove i : ℕ) + 1 := by
    simp only [Fin.val_succAbove, hp]; split_ifs <;> omega
  rcases hval with h | h <;> rw [h, pow_succ] <;> ring

/-- Coordinate double-sum anti-commutativity for $\partial_i/\partial v \circ
\partial_j/\partial u$ in degrees $\ge 2$. -/
theorem sum_partialCoordSucc_comp_partialCoordSucc (u v : V) (k : ℕ) :
    (∑ i : Fin (k + 2), ∑ j : Fin (k + 3),
        (partialCoordSucc v k i).comp (partialCoordSucc u (k + 1) j)) =
      - ∑ i : Fin (k + 2), ∑ j : Fin (k + 3),
          (partialCoordSucc u k i).comp (partialCoordSucc v (k + 1) j) := by
  refine pathSpace_linearMap_ext fun p ↦ ?_
  simp only [LinearMap.sum_apply, LinearMap.neg_apply, LinearMap.comp_apply,
    ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm, ← Fintype.sum_prod_type', Finset.sum_comm, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (swapPairEquiv (k + 1)) _ _ fun ⟨j, i⟩ ↦ ?_
  simp only [swapPairEquiv, Equiv.coe_fn_mk, partialCoordSucc_elemPath, map_smul, smul_smul,
    ← neg_smul, Function.comp_apply, Fin.succAbove_succAbove_predAbove]
  rw [show (p ∘ j.succAbove) ∘ i.succAbove = (p ∘ (j.succAbove i).succAbove) ∘
      (i.predAbove j).succAbove from funext fun t ↦
      congrArg p (Fin.succAbove_succAbove_succAbove_predAbove j i t).symm]
  congr 1; calc _ = ((-1 : ℝ) ^ (j : ℕ) * (-1 : ℝ) ^ (i : ℕ)) *
      (kroneckerDelta u (p j) * kroneckerDelta v (p (j.succAbove i))) := by ring
    _ = _ := by rw [sign_succAbove_predAbove j i]; ring

/-- Coordinate double-sum anti-commutativity for $\partial_i/\partial v \circ
\partial_j/\partial u$ in degrees $n = m + 1 \ge 1$. -/
theorem sum_partialCoord_comp_partialCoord (u v : V) (m : ℕ) :
    (∑ i : Fin (m + 1), ∑ j : Fin (m + 2),
        (partialCoord v m i).comp (partialCoordSucc u m j)) =
      - ∑ i : Fin (m + 1), ∑ j : Fin (m + 2),
          (partialCoord u m i).comp (partialCoordSucc v m j) := by
  rcases m with _ | k
  · refine pathSpace_linearMap_ext fun p ↦ ?_
    let e : PathSpaceAt V (((0 : ℕ) : ℤ) - 1) := emptyPath V
    have hpz : ∀ w q, partialCoord w 0 0 (elemPath q) = kroneckerDelta w (q 0) • e :=
      fun w q ↦ partialCoord_zero_elemPath w 0 q
    rw [LinearMap.neg_apply, LinearMap.sum_apply, LinearMap.sum_apply, Fin.sum_univ_one,
      Fin.sum_univ_one, LinearMap.sum_apply, LinearMap.sum_apply, Fin.sum_univ_two,
      Fin.sum_univ_two]
    simp only [LinearMap.comp_apply, partialCoordSucc_elemPath, map_smul, hpz, smul_smul,
      Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one, neg_one_mul,
      show (p ∘ (0 : Fin 2).succAbove) 0 = p 1 from rfl,
      show (p ∘ (1 : Fin 2).succAbove) 0 = p 0 from rfl, ← add_smul, ← neg_smul]; congr 1; ring
  · refine LinearMap.ext fun ξ ↦ ?_
    simpa [partialCoord_succ_def, map_sum, map_neg] using congrArg (pathSpaceAtSuccSubOne V k)
      (DFunLike.congr_fun (sum_partialCoordSucc_comp_partialCoordSucc u v k) ξ)

/-- Coordinate double-sum anti-commutativity for $d_i v \circ d_j u$ over `Fin (n + 3) ×
Fin (n + 2)`. -/
theorem sum_diffCoord_comp_diffCoord (u v : V) (n : ℕ) :
    (∑ i : Fin (n + 3), ∑ j : Fin (n + 2), (diffCoord v (n + 1) i).comp (diffCoord u n j)) =
      - ∑ i : Fin (n + 3), ∑ j : Fin (n + 2), (diffCoord u (n + 1) i).comp (diffCoord v n j) := by
  refine pathSpace_linearMap_ext fun p ↦ ?_
  simp only [LinearMap.sum_apply, LinearMap.neg_apply, LinearMap.comp_apply,
    ← Finset.sum_neg_distrib]
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (swapPairEquiv (n + 1)) _ _ fun ⟨i, j⟩ ↦ ?_
  simp only [swapPairEquiv, Equiv.coe_fn_mk, diffCoord_elemPath, map_smul, smul_smul, ← neg_smul]
  rw [Fin.insertNth_insertNth i j v u p]; congr 1; linarith [sign_succAbove_predAbove i j]

/-- Counterexample on `Fin 3` ($n = 1$) showing that truncating the double sum of $d_i v \circ
d_j u$ at index $n$ breaks anti-commutativity. -/
theorem counterexample_cor_2_5_y_diffCoord :
    (∑ i : Fin 2, ∑ j : Fin 2,
        (diffCoord (1 : Fin 3) 2 i.castSucc.castSucc).comp (diffCoord (0 : Fin 3) 1 j.castSucc))
      (elemPath ![2, 2]) ≠
    - (∑ i : Fin 2, ∑ j : Fin 2,
        (diffCoord (0 : Fin 3) 2 j.castSucc.castSucc).comp (diffCoord (1 : Fin 3) 1 i.castSucc))
      (elemPath ![2, 2]) := by
  intro h; have heval := DFunLike.congr_fun h ![1, 2, 0, 2]
  have ep : ∀ (v u : Fin 3) (i : Fin 4) (j : Fin 3),
      ((diffCoord v 2 i).comp (diffCoord u 1 j)) (elemPath ![2, 2]) ![1, 2, 0, 2] =
        (-1 : ℝ) ^ (i : ℕ) * ((-1 : ℝ) ^ (j : ℕ) *
          elemPath (i.insertNth v (j.insertNth u ![2, 2])) ![1, 2, 0, 2]) := fun v u i j ↦ by
    simp only [LinearMap.comp_apply, diffCoord_elemPath, map_smul, Finsupp.coe_smul, Pi.smul_apply,
      smul_eq_mul]; ring
  simp only [Fin.sum_univ_two, LinearMap.add_apply, Finsupp.coe_add, Finsupp.coe_neg, Pi.add_apply,
    Pi.neg_apply, ep, Fin.castSucc_zero, Fin.castSucc_one] at heval
  rw [elemPath_apply_of_ne (by decide), show (0 : Fin 4).insertNth (1 : Fin 3)
      ((1 : Fin 3).insertNth 0 ![2, 2]) = ![1, 2, 0, 2] by decide, elemPath_apply_self,
    elemPath_apply_of_ne (by decide), elemPath_apply_of_ne (by decide),
    elemPath_apply_of_ne (by decide), elemPath_apply_of_ne (by decide),
    elemPath_apply_of_ne (by decide), elemPath_apply_of_ne (by decide)] at heval
  norm_num at heval

/-- Anti-commutativity $\frac{\partial}{\partial u} \circ \frac{\partial}{\partial v} =
-\frac{\partial}{\partial v} \circ \frac{\partial}{\partial u}$. -/
theorem partialOp_comp_partialOp [Fintype V] (u v : V) (m : ℕ) :
    (partialOp u m).comp (partialOpSucc v m) = - (partialOp v m).comp (partialOpSucc u m) :=
  LinearMap.ext fun ξ ↦ by
    simpa [partialOp_eq_sum_partialCoord, partialOpSucc_eq_sum_partialCoordSucc, map_sum]
      using DFunLike.congr_fun (sum_partialCoord_comp_partialCoord v u m) ξ

/-- Positive-degree anti-commutativity $\frac{\partial}{\partial u} \circ
\frac{\partial}{\partial v} = -\frac{\partial}{\partial v} \circ \frac{\partial}{\partial u}$. -/
theorem partialOpSucc_comp_partialOpSucc [Fintype V] (u v : V) (m : ℕ) :
    (partialOpSucc u m).comp (partialOpSucc v (m + 1)) =
      - (partialOpSucc v m).comp (partialOpSucc u (m + 1)) :=
  LinearMap.ext fun ξ ↦ by
    simpa [partialOpSucc_eq_sum_partialCoordSucc, map_sum]
      using DFunLike.congr_fun (sum_partialCoordSucc_comp_partialCoordSucc v u m) ξ

/-- Anti-commutativity $du \circ dv = -dv \circ du$ for all $n \ge 0$. -/
theorem diffOp_comp_diffOp [Fintype V] (u v : V) (n : ℕ) :
    (diffOp u (n + 1)).comp (diffOp v n) = - (diffOp v (n + 1)).comp (diffOp u n) :=
  LinearMap.ext fun ξ ↦ by
    simpa [diffOp_eq_sum_diffCoord, map_sum]
      using DFunLike.congr_fun (sum_diffCoord_comp_diffCoord v u n) ξ

/-! ### Anti-commutativity and square-zero properties of weighted (co-)boundary operators -/

private theorem bilinear_anticomm {A B C : Type*} [Fintype V] [AddCommGroup A] [Module ℝ A]
    [AddCommGroup B] [Module ℝ B] [AddCommGroup C] [Module ℝ C] (L : V → B →ₗ[ℝ] C)
    (R : V → A →ₗ[ℝ] B) (h : ∀ u v, (L u).comp (R v) = -(L v).comp (R u)) (f g : V → ℝ) :
    (∑ v, f v • L v).comp (∑ u, g u • R u) = -((∑ v, g v • L v).comp (∑ u, f u • R u)) :=
  LinearMap.ext fun ξ ↦ by
    simp only [LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      map_sum, map_smul, Finset.smul_sum, smul_smul, ← Finset.sum_neg_distrib]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    have h' := DFunLike.congr_fun (h v u) ξ
    simp only [LinearMap.comp_apply, LinearMap.neg_apply] at h'
    rw [h', smul_neg, neg_neg, mul_comm]

private theorem eq_zero_of_eq_neg {M : Type*} [AddCommGroup M] [Module ℝ M] {x : M}
    (h : x = -x) : x = 0 :=
  (smul_eq_zero.mp ((two_smul ℝ x).trans (add_eq_zero_iff_eq_neg.mpr h))).resolve_left two_ne_zero

/-- Anti-commutativity $\partial^f \circ \partial^g = -\partial^g \circ \partial^f$. -/
theorem weightedBoundary_comp_weightedBoundary [Fintype V] (f g : V → ℝ) (m : ℕ) :
    (weightedBoundary f m).comp (weightedBoundarySucc g m) =
      - (weightedBoundary g m).comp (weightedBoundarySucc f m) := by
  have hb : ∀ h : V → ℝ, weightedBoundary h m = ∑ v : V, h v • partialOp v m := fun h ↦ by
    simpa [weightedBoundary_def, weightedFace_def, partialOp_eq_sum_partialCoord, Finset.smul_sum]
      using (Finset.sum_comm : ∑ i : Fin (m + 1), ∑ v : V, _ = _)
  have hs : ∀ h : V → ℝ, weightedBoundarySucc h m = ∑ v : V, h v • partialOpSucc v m := fun h ↦ by
    simpa [weightedBoundarySucc_def, weightedFaceSucc_def, partialOpSucc_eq_sum_partialCoordSucc,
      Finset.smul_sum] using (Finset.sum_comm : ∑ i : Fin (m + 2), ∑ v : V, _ = _)
  rw [hb f, hb g, hs f, hs g]
  exact bilinear_anticomm (partialOp · m) (partialOpSucc · m) (partialOp_comp_partialOp · · m) f g

/-- Positive-degree anti-commutativity $\partial^f \circ \partial^g = -\partial^g \circ
\partial^f$. -/
theorem weightedBoundarySucc_comp_weightedBoundarySucc [Fintype V] (f g : V → ℝ) (m : ℕ) :
    (weightedBoundarySucc f m).comp (weightedBoundarySucc g (m + 1)) =
      - (weightedBoundarySucc g m).comp (weightedBoundarySucc f (m + 1)) := by
  have hs : ∀ k (h : V → ℝ), weightedBoundarySucc h k = ∑ v : V, h v • partialOpSucc v k :=
    fun k h ↦ by simpa [weightedBoundarySucc_def, weightedFaceSucc_def,
      partialOpSucc_eq_sum_partialCoordSucc, Finset.smul_sum] using
        (Finset.sum_comm : ∑ i : Fin (k + 2), ∑ v : V, _ = _)
  rw [hs m f, hs m g, hs (m + 1) f, hs (m + 1) g]
  exact bilinear_anticomm (partialOpSucc · m) (partialOpSucc · (m + 1))
    (partialOpSucc_comp_partialOpSucc · · m) f g

/-- Boundary nilpotency $\partial^f \circ \partial^f = 0$ into `PathSpaceAt`. -/
@[simp, grind =] theorem weightedBoundary_sq_eq_zero [Fintype V] (f : V → ℝ) (m : ℕ) :
    (weightedBoundary f m).comp (weightedBoundarySucc f m) = 0 :=
  eq_zero_of_eq_neg (weightedBoundary_comp_weightedBoundary f f m)

/-- Positive-degree boundary nilpotency $\partial^f \circ \partial^f = 0$. -/
@[simp, grind =] theorem weightedBoundarySucc_sq_eq_zero [Fintype V] (f : V → ℝ) (m : ℕ) :
    (weightedBoundarySucc f m).comp (weightedBoundarySucc f (m + 1)) = 0 :=
  eq_zero_of_eq_neg (weightedBoundarySucc_comp_weightedBoundarySucc f f m)

/-- Anti-commutativity $d^f \circ d^g = -d^g \circ d^f$ for all $n \ge 0$. -/
theorem weightedCoboundary_comp_weightedCoboundary [Fintype V] (f g : V → ℝ) (n : ℕ) :
    (weightedCoboundary f (n + 1)).comp (weightedCoboundary g n) =
      - (weightedCoboundary g (n + 1)).comp (weightedCoboundary f n) := by
  have hc : ∀ k (h : V → ℝ), weightedCoboundary h k = ∑ v : V, h v • diffOp v k := fun k h ↦ by
    simpa [weightedCoboundary_def, weightedCoface_def, diffOp_eq_sum_diffCoord, Finset.smul_sum]
      using (Finset.sum_comm : ∑ j : Fin (k + 2), ∑ v : V, _ = _)
  rw [hc (n + 1) f, hc (n + 1) g, hc n f, hc n g]
  exact bilinear_anticomm (diffOp · (n + 1)) (diffOp · n) (diffOp_comp_diffOp · · n) f g

/-- Co-boundary nilpotency $d^f \circ d^f = 0$ on $\Lambda_n(V)$. -/
@[simp, grind =] theorem weightedCoboundary_sq_eq_zero [Fintype V] (f : V → ℝ) (n : ℕ) :
    (weightedCoboundary f (n + 1)).comp (weightedCoboundary f n) = 0 :=
  eq_zero_of_eq_neg (weightedCoboundary_comp_weightedCoboundary f f n)

/-! ### Adjointness under the canonical Euclidean path inner product -/

/-- Coordinate adjointness $\langle \partial_i/\partial v(\eta), \xi \rangle =
\langle \eta, d_i v(\xi) \rangle$. -/
theorem pathInner_partialCoordSucc_eq_diffCoord (v : V) (m : ℕ) (i : Fin (m + 2))
    (η : PathSpace V (m + 1)) (ξ : PathSpace V m) :
    pathInner V m (partialCoordSucc v m i η) ξ = pathInner V (m + 1) η (diffCoord v m i ξ) := by
  refine pathSpace_apply₂_eq ((pathInner V m).comp (partialCoordSucc v m i))
    (LinearMap.compl₂ (pathInner V (m + 1)) (diffCoord v m i)) (fun p q ↦ ?_) η ξ
  classical
  simp only [LinearMap.comp_apply, LinearMap.compl₂_apply, partialCoordSucc_elemPath,
    diffCoord_elemPath, map_smul, LinearMap.smul_apply, smul_eq_mul, kroneckerDelta_apply,
    pathInner_elemPath]
  have hiff : p = Fin.insertNth (α := fun _ ↦ V) i v q ↔ v = p i ∧ p ∘ i.succAbove = q := by
    rw [eq_comm, Fin.insertNth_eq_iff, eq_comm (a := q)]; rfl
  rw [ite_congr (propext hiff) (fun _ ↦ rfl) (fun _ ↦ rfl)]
  by_cases hv : v = p i <;> by_cases hq : p ∘ i.succAbove = q <;> simp [hv, hq]

/-- Adjointness $\langle \frac{\partial}{\partial v}(\eta), \xi \rangle = \langle \eta, dv(\xi)
\rangle$. -/
theorem pathInner_partialOpSucc [Fintype V] (v : V) (m : ℕ) (η : PathSpace V (m + 1))
    (ξ : PathSpace V m) :
    pathInner V m (partialOpSucc v m η) ξ = pathInner V (m + 1) η (diffOp v m ξ) := by
  simp only [partialOpSucc_eq_sum_partialCoordSucc, diffOp_eq_sum_diffCoord, LinearMap.sum_apply,
    map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ pathInner_partialCoordSucc_eq_diffCoord v m i η ξ

/-- Adjointness $\langle \partial^f(\eta), \xi \rangle = \langle \eta, d^f(\xi) \rangle$. -/
theorem pathInner_weightedBoundarySucc [Fintype V] (f : V → ℝ) (m : ℕ) (η : PathSpace V (m + 1))
    (ξ : PathSpace V m) :
    pathInner V m (weightedBoundarySucc f m η) ξ =
      pathInner V (m + 1) η (weightedCoboundary f m ξ) := by
  simp only [weightedBoundarySucc_def, weightedFaceSucc_def, weightedCoboundary_def,
    weightedCoface_def, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun v _ ↦
    congrArg (f v * ·) (pathInner_partialCoordSucc_eq_diffCoord v m i η ξ)

/-! ### Newton--Leibniz-type derivation laws and seam-corrected co-boundary rule -/

private theorem pathSpaceAtOfNat_cast {a b : ℕ} (h : a = b) (x : PathSpace V a) :
    pathSpaceAtOfNat V b (pathSpaceCast h x) =
      pathSpaceAtCast (congrArg Int.ofNat h) (pathSpaceAtOfNat V a x) := by
  subst h; rw [pathSpaceCast_rfl, pathSpaceAtCast_rfl]

private theorem pathJoinAt_cast_left {i₁ i₂ j : ℤ} (h : i₁ = i₂) (x : PathSpaceAt V i₁)
    (y : PathSpaceAt V j) : pathJoinAt V i₂ j (pathSpaceAtCast h x) y =
      pathSpaceAtCast (by omega) (pathJoinAt V i₁ j x y) := by
  subst h; rw [pathSpaceAtCast_rfl, pathSpaceAtCast_rfl]

private theorem pathJoinAt_cast_right {i j₁ j₂ : ℤ} (h : j₁ = j₂) (x : PathSpaceAt V i)
    (y : PathSpaceAt V j₁) : pathJoinAt V i j₂ x (pathSpaceAtCast h y) =
      pathSpaceAtCast (by omega) (pathJoinAt V i j₁ x y) := by
  subst h; rw [pathSpaceAtCast_rfl, pathSpaceAtCast_rfl]

private theorem pathJoinAt_ofNat {a b : ℕ} (x : PathSpace V a) (y : PathSpace V b) :
    pathJoinAt V (Int.ofNat a) (Int.ofNat b) (pathSpaceAtOfNat V a x) (pathSpaceAtOfNat V b y) =
      pathSpaceAtOfNat V (a + b + 1) (pathJoin x y) := rfl

private theorem insertNth_cast {a b : ℕ} (he : a = b) (idx : Fin (a + 1)) (w : V) (f : Fin a → V)
    (x : Fin (a + 1)) : Fin.insertNth (α := fun _ ↦ V) idx w f x =
      Fin.insertNth (α := fun _ ↦ V) (idx.cast (by omega)) w (f ∘ Fin.cast he.symm)
        (x.cast (by omega)) := by subst he; rfl

/-- Complete Newton--Leibniz rule for $\partial^f(\xi * \eta)$ at all degrees $n, m \ge 0$ via
`pathJoinAt`. -/
theorem weightedBoundarySucc_pathJoin_general [Fintype V] (f : V → ℝ) (n m : ℕ)
    (ξ : PathSpace V n) (η : PathSpace V m) :
    pathSpaceAtOfNat V (n + m) (weightedBoundarySucc f (n + m) (pathJoin ξ η)) =
      pathSpaceAtCast (by rw [Int.ofNat_eq_natCast]; omega :
          ((n : ℤ) - 1) + (m : ℤ) + 1 = Int.ofNat (n + m))
        (pathJoinAt V ((n : ℤ) - 1) (m : ℤ) (weightedBoundary f n ξ) η) +
      (-1 : ℝ) ^ (n + 1) •
        pathSpaceAtCast (by rw [Int.ofNat_eq_natCast]; omega :
            (n : ℤ) + ((m : ℤ) - 1) + 1 = Int.ofNat (n + m))
          (pathJoinAt V (n : ℤ) ((m : ℤ) - 1) ξ (weightedBoundary f m η)) := by
  let toAt (k : ℕ) : PathSpace V k →ₗ[ℝ] PathSpaceAt V (k : ℤ) :=
    (pathSpaceAtCast (Int.ofNat_eq_natCast k)).toLinearMap.comp (pathSpaceAtOfNat V k).toLinearMap
  exact pathSpace_apply₂_eq (LinearMap.compr₂ pathJoin
      ((pathSpaceAtOfNat V (n + m)).toLinearMap.comp (weightedBoundarySucc f (n + m))))
    (LinearMap.compr₂ (LinearMap.compl₁₂ (pathJoinAt V ((n : ℤ) - 1) (m : ℤ))
        (weightedBoundary f n) (toAt m))
        (pathSpaceAtCast (by rw [Int.ofNat_eq_natCast]; omega)).toLinearMap +
      (-1 : ℝ) ^ (n + 1) • LinearMap.compr₂
        (LinearMap.compl₁₂ (pathJoinAt V (n : ℤ) ((m : ℤ) - 1)) (toAt n) (weightedBoundary f m))
        (pathSpaceAtCast (by rw [Int.ofNat_eq_natCast]; omega)).toLinearMap)
    (fun p q ↦ by
      simp only [LinearMap.compr₂_apply, LinearMap.add_apply, LinearMap.smul_apply,
        LinearMap.comp_apply, LinearMap.compl₁₂_apply, LinearEquiv.coe_coe, pathJoin_elemPath, toAt]
      rw [weightedBoundarySucc_def, LinearMap.sum_apply,
        ← Fin.sum_congr' _ (by omega : (n + 1) + (m + 1) = n + m + 2), Fin.sum_univ_add, map_add]
      congr 1
      · rcases n with _ | n'
        · let e : PathSpaceAt V (((0 : ℕ) : ℤ) - 1) := emptyPath V
          have hwf : weightedFace f 0 0 (elemPath p) = f (p 0) • e := weightedFace_zero_elemPath ..
          have h0 : appendPath p q ∘ ((0 : Fin 1).castAdd (m + 1) |>.cast (by omega)).succAbove =
              elemPathCast (by omega : m = 0 + m) q := funext fun t ↦ by
            simp only [Function.comp_apply, elemPathCast_apply]
            rw [appendPath_apply_ge p q _ (by simp [Fin.val_succAbove])]; congr 1
          have he : ∀ y : PathSpaceAt V (m : ℤ), pathJoinAt V (((0 : ℕ) : ℤ) - 1) (m : ℤ) e y =
              pathSpaceAtCast (by omega) y := fun y ↦ by
            simpa using congrArg (pathSpaceAtCast (by omega : (-1 : ℤ) + (m : ℤ) + 1 = m)).symm
              (pathJoinAt_emptyPath_left V (m : ℤ) y)
          rw [Fin.sum_univ_one, weightedFaceSucc_elemPath, appendPath_castAdd, h0, Fin.val_cast,
            Fin.val_castAdd, Fin.val_zero, pow_zero, one_mul, weightedBoundary_def,
            LinearMap.sum_apply, Fin.sum_univ_one, hwf, map_smul, map_smul, LinearMap.smul_apply,
            map_smul, ← pathSpaceCast_elemPath, pathSpaceAtOfNat_cast, he, pathSpaceAtCast_trans,
            pathSpaceAtCast_trans]
        · rw [weightedBoundary_succ_eq, LinearMap.comp_apply, LinearEquiv.coe_coe,
            pathSpaceAtSuccSubOne_def, pathJoinAt_cast_left, pathJoinAt_cast_right,
            pathSpaceAtCast_trans, pathSpaceAtCast_trans, pathJoinAt_ofNat,
            weightedBoundarySucc_def, LinearMap.sum_apply, map_sum, map_sum, LinearMap.sum_apply,
            map_sum, map_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [weightedFaceSucc_elemPath, weightedFaceSucc_elemPath, appendPath_castAdd, map_smul,
            map_smul, LinearMap.smul_apply, map_smul, map_smul, pathJoin_elemPath,
            ← pathSpaceAtOfNat_cast (by omega : n' + m + 1 = (n' + 1) + m), pathSpaceCast_elemPath,
            Fin.val_cast, Fin.val_castAdd]
          congr 3; ext t; simp only [Function.comp_apply, elemPathCast_apply]
          by_cases ht : t.val < n' + 1
          · rw [appendPath_apply_lt (p ∘ i.succAbove) q _ (by simp; omega), appendPath_apply_lt p q
              _ (by simp only [Fin.val_succAbove, Fin.val_cast, Fin.val_castAdd]; split_ifs <;>
                omega)]
            exact congrArg p (Fin.ext (by simp [Fin.val_succAbove]))
          · rw [appendPath_apply_ge p q _ (by
                simp only [Fin.val_succAbove, Fin.val_cast, Fin.val_castAdd]
                split_ifs <;> (have := i.isLt; omega)),
              appendPath_apply_ge (p ∘ i.succAbove) q _ (by simp; omega)]
            exact congrArg q (Fin.ext (by
              simp only [Fin.val_succAbove, Fin.val_cast, Fin.val_castAdd]
              split_ifs <;> (have := i.isLt; omega)))
      · have hRsum : (∑ j : Fin (m + 1), weightedFaceSucc f (n + m)
            ((Fin.natAdd (n + 1) j).cast (by omega)) (elemPath (appendPath p q))) =
            (-1 : ℝ) ^ (n + 1) • ∑ j : Fin (m + 1), ((-1 : ℝ) ^ (j : ℕ) * f (q j)) •
              elemPath (appendPath p q ∘ ((Fin.natAdd (n + 1) j).cast (by omega)).succAbove) := by
          rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [weightedFaceSucc_elemPath, appendPath_natAdd, smul_smul]; congr 1
          rw [show (((Fin.natAdd (n + 1) j).cast (by omega : (n + 1) + (m + 1) = n + m + 2)) : ℕ)
            = (n + 1) + (j : ℕ) from rfl, pow_add]; ring
        rw [hRsum, map_smul]; congr 1; rcases m with _ | m'
        · let e : PathSpaceAt V (((0 : ℕ) : ℤ) - 1) := emptyPath V
          have hwf : weightedFace f 0 0 (elemPath q) = f (q 0) • e := weightedFace_zero_elemPath ..
          have h0 : appendPath p q ∘ (Fin.natAdd (n + 1) (0 : Fin 1) |>.cast (by omega)).succAbove =
              p := funext fun t ↦ by
            rw [Function.comp_apply, appendPath_apply_lt p q _ (by
              simp only [Fin.val_succAbove, Fin.val_cast, Fin.val_natAdd, Fin.val_zero]
              split_ifs <;> (have := t.isLt; omega))]
            exact congrArg p (Fin.ext (by
              simp only [Fin.val_succAbove, Fin.val_cast, Fin.val_natAdd, Fin.val_zero]
              split_ifs <;> (have := t.isLt; omega)))
          have he : ∀ x : PathSpaceAt V (n : ℤ), pathJoinAt V (n : ℤ) (((0 : ℕ) : ℤ) - 1) x e =
              pathSpaceAtCast (by omega) x := fun x ↦ by
            simpa using congrArg (pathSpaceAtCast (by omega : (n : ℤ) + (-1 : ℤ) + 1 = n)).symm
              (pathJoinAt_emptyPath_right V (n : ℤ) x)
          rw [Fin.sum_univ_one, Fin.val_zero, pow_zero, one_mul, h0, weightedBoundary_def,
            LinearMap.sum_apply, Fin.sum_univ_one, hwf, map_smul, map_smul, map_smul, he,
            pathSpaceAtCast_trans, pathSpaceAtCast_trans, pathSpaceAtCast_rfl]; rfl
        · rw [weightedBoundary_succ_eq, LinearMap.comp_apply, LinearEquiv.coe_coe,
            pathSpaceAtSuccSubOne_def, pathJoinAt_cast_left, pathJoinAt_cast_right,
            pathSpaceAtCast_trans, pathSpaceAtCast_trans, pathSpaceAtCast_rfl, pathJoinAt_ofNat,
            weightedBoundarySucc_def, LinearMap.sum_apply, map_sum, map_sum, map_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [weightedFaceSucc_elemPath, map_smul, map_smul, map_smul, pathJoin_elemPath]
          congr 3; ext t; simp only [Function.comp_apply]; by_cases ht : t.val < n + 1
          · rw [appendPath_apply_lt p (q ∘ j.succAbove) _ ht, appendPath_apply_lt p q _
              (by simp only [Fin.val_succAbove, Fin.val_cast, Fin.val_natAdd]; split_ifs <;> omega)]
            exact congrArg p (Fin.ext (by
              simp only [Fin.val_succAbove, Fin.val_cast, Fin.val_natAdd]; split_ifs <;> omega))
          · rw [appendPath_apply_ge p (q ∘ j.succAbove) _ (by omega), appendPath_apply_ge p q _
              (by simp only [Fin.val_succAbove, Fin.val_cast, Fin.val_natAdd]; split_ifs <;> omega)]
            exact congrArg q (Fin.ext (by
              simp only [Fin.val_succAbove, Fin.val_cast, Fin.val_natAdd]; split_ifs <;> omega)))
    ξ η

/-- Positive-degree Newton--Leibniz rule $\partial^f(\xi * \eta) = \partial^f(\xi) * \eta +
(-1)^{n+1} \xi * \partial^f(\eta)$ directly in `PathSpace`. -/
theorem weightedBoundarySucc_pathJoin [Fintype V] (f : V → ℝ) (n' m' : ℕ)
    (ξ : PathSpace V (n' + 1)) (η : PathSpace V (m' + 1)) :
    weightedBoundarySucc f ((n' + 1) + (m' + 1)) (pathJoin ξ η) =
      pathSpaceCast (by omega : n' + (m' + 1) + 1 = (n' + 1) + (m' + 1))
        (pathJoin (weightedBoundarySucc f n' ξ) η) +
      (-1 : ℝ) ^ ((n' + 1) + 1) • pathJoin ξ (weightedBoundarySucc f m' η) := by
  have h := weightedBoundarySucc_pathJoin_general f (n' + 1) (m' + 1) ξ η
  have hL : pathJoinAt V (((n' + 1 : ℕ) : ℤ) - 1) ((m' + 1 : ℕ) : ℤ)
      (weightedBoundary f (n' + 1) ξ)
      (pathSpaceAtCast (Int.ofNat_eq_natCast (m' + 1)) (pathSpaceAtOfNat V (m' + 1) η)) =
      pathSpaceAtCast (by rw [Int.ofNat_eq_natCast]; omega)
        (pathSpaceAtOfNat V (n' + (m' + 1) + 1) (pathJoin (weightedBoundarySucc f n' ξ) η)) := by
    rw [weightedBoundary_succ_eq, LinearMap.comp_apply, LinearEquiv.coe_coe,
      pathSpaceAtSuccSubOne_def, pathJoinAt_cast_left, pathJoinAt_cast_right,
      pathSpaceAtCast_trans, pathJoinAt_ofNat]
  have hR : pathJoinAt V ((n' + 1 : ℕ) : ℤ) (((m' + 1 : ℕ) : ℤ) - 1)
      (pathSpaceAtCast (Int.ofNat_eq_natCast (n' + 1)) (pathSpaceAtOfNat V (n' + 1) ξ))
      (weightedBoundary f (m' + 1) η) =
      pathSpaceAtCast (by rw [Int.ofNat_eq_natCast]; omega)
        (pathSpaceAtOfNat V ((n' + 1) + (m' + 1)) (pathJoin ξ (weightedBoundarySucc f m' η))) := by
    rw [weightedBoundary_succ_eq, LinearMap.comp_apply, LinearEquiv.coe_coe,
      pathSpaceAtSuccSubOne_def, pathJoinAt_cast_left, pathJoinAt_cast_right,
      pathSpaceAtCast_trans, pathJoinAt_ofNat]; rfl
  change _ = pathSpaceAtCast _ (pathJoinAt V _ _ _
      (pathSpaceAtCast (Int.ofNat_eq_natCast (m' + 1)) (pathSpaceAtOfNat V (m' + 1) η))) +
    (-1 : ℝ) ^ ((n' + 1) + 1) • pathSpaceAtCast _ (pathJoinAt V _ _
      (pathSpaceAtCast (Int.ofNat_eq_natCast (n' + 1)) (pathSpaceAtOfNat V (n' + 1) ξ)) _) at h
  rw [hL, hR, pathSpaceAtCast_trans, pathSpaceAtCast_trans, pathSpaceAtCast_rfl,
    ← pathSpaceAtOfNat_cast (by omega : n' + (m' + 1) + 1 = (n' + 1) + (m' + 1))] at h
  exact (pathSpaceAtOfNat V _).injective (by simpa [map_add, map_smul] using h)

/-- Non-overlapping coordinate form of the co-boundary join rule on $\xi * \eta$. -/
theorem weightedCoboundary_pathJoin_eq_sum_init [Fintype V] (f : V → ℝ) (n m : ℕ)
    (ξ : PathSpace V n) (η : PathSpace V m) :
    weightedCoboundary f (n + m + 1) (pathJoin ξ η) =
      (∑ i : Fin (n + 1),
        pathSpaceCast (by omega : (n + 1) + m + 1 = (n + m + 1) + 1)
          (pathJoin (weightedCoface f n i.castSucc ξ) η)) +
      (-1 : ℝ) ^ (n + 1) • pathJoin ξ (weightedCoboundary f m η) := by
  have h := pathSpace_apply₂_eq (LinearMap.compr₂ pathJoin (weightedCoboundary f (n + m + 1)))
    ((∑ i : Fin (n + 1), LinearMap.compr₂ (pathJoin.comp (weightedCoface f n i.castSucc))
        (pathSpaceCast (by omega : (n + 1) + m + 1 = (n + m + 1) + 1)).toLinearMap) +
      (-1 : ℝ) ^ (n + 1) • LinearMap.compl₂ pathJoin (weightedCoboundary f m))
    (fun p q ↦ by
      simp only [LinearMap.compr₂_apply, LinearMap.add_apply, LinearMap.sum_apply,
        LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.compl₂_apply, LinearEquiv.coe_coe,
        pathJoin_elemPath]
      rw [weightedCoboundary_def, LinearMap.sum_apply,
        ← Fin.sum_congr' _ (by omega : (n + 1) + (m + 2) = n + m + 1 + 2), Fin.sum_univ_add]
      congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [weightedCoface_def, LinearMap.sum_apply, LinearMap.smul_apply,
          diffCoord_elemPath, map_sum, map_smul, pathJoin_elemPath, pathSpaceCast_elemPath,
          Fin.val_cast, Fin.val_castAdd, Fin.val_castSucc]
        refine Finset.sum_congr rfl fun w _ ↦ congrArg (f w • (-1 : ℝ) ^ (i : ℕ) • elemPath ·)
          (funext fun t ↦ ?_)
        rw [insertNth_cast (by omega : n + m + 1 + 1 = (n + 1) + (m + 1)), show Fin.cast
          (by omega : n + m + 1 + 2 = (n + 1) + (m + 1) + 1) ((i.castAdd (m + 2)).cast (by omega))
          = Fin.cast (by omega) (i.castSucc.castAdd (m + 1)) from Fin.ext (by simp)]
        exact congrFun (Fin.insertNth_append_castAdd (n := n + 1) (m := m + 1) i.castSucc w p q)
          (t.cast (by omega : n + m + 1 + 2 = (n + 1) + (m + 1) + 1))
      · rw [weightedCoboundary_def, LinearMap.sum_apply, map_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [weightedCoface_def, LinearMap.sum_apply, LinearMap.smul_apply,
          diffCoord_elemPath, map_sum, map_smul, pathJoin_elemPath, Finset.smul_sum, smul_smul,
          Fin.val_cast, Fin.val_natAdd, pow_add]
        refine Finset.sum_congr rfl fun w _ ↦ congrArg₂ (· • elemPath ·) (by ring) (funext
          fun t ↦ ?_)
        rw [insertNth_cast (by omega : n + m + 1 + 1 = (n + 1) + (m + 1)), show Fin.cast
          (by omega : n + m + 1 + 2 = (n + 1) + (m + 1) + 1) ((Fin.natAdd (n + 1) j).cast
            (by omega)) = Fin.natAdd (n + 1) j from Fin.ext (by simp)]
        exact congrFun (Fin.insertNth_append_natAdd (n := n + 1) (m := m + 1) j w p q)
          (t.cast (by omega : n + m + 1 + 2 = (n + 1) + (m + 1) + 1)))
    ξ η
  simpa only [LinearMap.compr₂_apply, LinearMap.add_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.compl₂_apply, LinearEquiv.coe_coe]
    using h

/-- Seam-corrected Newton--Leibniz rule for $d^f(\xi * \eta)$ subtracting the duplicated middle
insertion slot. -/
theorem weightedCoboundary_pathJoin [Fintype V] (f : V → ℝ) (n m : ℕ) (ξ : PathSpace V n)
    (η : PathSpace V m) :
    weightedCoboundary f (n + m + 1) (pathJoin ξ η) =
      pathSpaceCast (by omega : (n + 1) + m + 1 = (n + m + 1) + 1)
        (pathJoin (weightedCoboundary f n ξ) η) +
      (-1 : ℝ) ^ (n + 1) • pathJoin ξ (weightedCoboundary f m η) -
      (-1 : ℝ) ^ (n + 1) •
        pathSpaceCast (by omega : (n + 1) + m + 1 = (n + m + 1) + 1)
          (pathJoin (pathJoin ξ (∑ w : V, f w • elemPath (fun _ : Fin 1 ↦ w))) η) := by
  have hlast : weightedCoface f n (Fin.last (n + 1)) ξ =
      (-1 : ℝ) ^ (n + 1) • pathJoin ξ (∑ w : V, f w • elemPath (fun _ : Fin 1 ↦ w)) := by
    refine DFunLike.congr_fun (pathSpace_linearMap_ext (φ := weightedCoface f n (Fin.last (n + 1)))
        (ψ := (-1 : ℝ) ^ (n + 1) • pathJoin.flip (∑ w : V, f w • elemPath (fun _ : Fin 1 ↦ w)))
        fun p ↦ ?_) ξ
    simp only [weightedCoface_def, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.flip_apply,
      diffCoord_elemPath, Fin.val_last, map_sum, map_smul, pathJoin_elemPath, Finset.smul_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_; rw [smul_comm (f w) ((-1 : ℝ) ^ (n + 1))]
    refine congrArg ((-1 : ℝ) ^ (n + 1) • f w • elemPath ·) ?_; symm; rw [Fin.eq_insertNth_iff]
    exact ⟨by rw [appendPath_apply_ge p _ _ (by simp)], funext fun t ↦ by
      simpa [Fin.removeNth] using appendPath_apply_lt p (fun _ : Fin 1 ↦ w) t.castSucc t.isLt⟩
  have hsplit : weightedCoboundary f n ξ = (∑ i : Fin (n + 1), weightedCoface f n i.castSucc ξ) +
      weightedCoface f n (Fin.last (n + 1)) ξ := by
    rw [weightedCoboundary_def, LinearMap.sum_apply, Fin.sum_univ_castSucc]
  rw [weightedCoboundary_pathJoin_eq_sum_init, hsplit, map_add, LinearMap.add_apply, map_add, hlast]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply]; abel

/-- Counterexample on `Fin 3` ($n = m = 0$) showing that $d^f(\xi * \eta)$ differs from the
uncorrected graded Leibniz expression $d^f(\xi) * \eta + (-1)^{n+1} \xi * d^f(\eta)$. -/
theorem counterexample_prop_2_5_0_coboundary :
    let f := vertexIndicator (0 : Fin 3)
    let ξ : PathSpace (Fin 3) 0 := elemPath ![1]
    let η : PathSpace (Fin 3) 0 := elemPath ![2]
    weightedCoboundary f 1 (pathJoin ξ η) ≠
      pathSpaceCast (by omega : (0 + 1) + 0 + 1 = (0 + 0 + 1) + 1)
        (pathJoin (weightedCoboundary f 0 ξ) η) +
      (-1 : ℝ) ^ (0 + 1) • pathJoin ξ (weightedCoboundary f 0 η) := by
  dsimp only; intro h; rw [weightedCoboundary_pathJoin (vertexIndicator 0) 0 0] at h
  have h1 := (pathSpaceCast _).map_eq_zero_iff.mp
    ((smul_eq_zero.mp (sub_eq_self.mp h)).resolve_left (by norm_num))
  have hsum : (∑ w : Fin 3, vertexIndicator (0 : Fin 3) w • elemPath (fun _ : Fin 1 ↦ w)) =
      elemPath ![0] := by
    rw [Fin.sum_univ_three]
    simp [vertexIndicator_apply, kroneckerDelta_apply,
      show (fun _ : Fin 1 ↦ (0 : Fin 3)) = ![0] from funext fun i ↦ by fin_cases i; rfl]
  rw [hsum, pathJoin_elemPath, pathJoin_elemPath] at h1; exact elemPath_ne_zero _ h1

/-! ### Exterior algebra representations $T_*(V)$ and $T^*(V)$ -/

/-- The $\mathbb{Z}$-graded augmented path module $\bigoplus_{d \in \mathbb{Z}} \Lambda_d(V)$. -/
abbrev AugmentedPathSpace (V : Type*) := DirectSum ℤ (PathSpaceAt V)

/-- Degree-$-1$ endomorphism on `AugmentedPathSpace V` induced by $\partial^f$. -/
noncomputable def gradedWeightedBoundaryEnd [Fintype V] (f : V → ℝ) :
    Module.End ℝ (AugmentedPathSpace V) :=
  DirectSum.toModule ℝ ℤ (AugmentedPathSpace V) fun
    | Int.ofNat n => (DirectSum.lof ℝ ℤ (PathSpaceAt V) ((n : ℤ) - 1)).comp
        ((weightedBoundary f n).comp (pathSpaceAtOfNat V n).symm.toLinearMap)
    | Int.negSucc _ => 0

@[grind =] theorem gradedWeightedBoundaryEnd_lof_ofNat [Fintype V] (f : V → ℝ) (n : ℕ)
    (x : PathSpaceAt V (Int.ofNat n)) :
    gradedWeightedBoundaryEnd f (DirectSum.lof ℝ ℤ (PathSpaceAt V) (Int.ofNat n) x) =
      DirectSum.lof ℝ ℤ (PathSpaceAt V) ((n : ℤ) - 1)
        (weightedBoundary f n ((pathSpaceAtOfNat V n).symm x)) := DirectSum.toModule_lof ℝ _ x

@[simp, grind =] theorem gradedWeightedBoundaryEnd_lof_negSucc [Fintype V] (f : V → ℝ) (k : ℕ)
    (x : PathSpaceAt V (Int.negSucc k)) :
    gradedWeightedBoundaryEnd f (DirectSum.lof ℝ ℤ (PathSpaceAt V) (Int.negSucc k) x) = 0 :=
  DirectSum.toModule_lof ℝ _ x

/-- Evaluation of `gradedWeightedBoundaryEnd f` on positive degree $m + 1$. -/
theorem gradedWeightedBoundaryEnd_lof_succ [Fintype V] (f : V → ℝ) (m : ℕ)
    (ξ : PathSpace V (m + 1)) :
    gradedWeightedBoundaryEnd f
        (DirectSum.lof ℝ ℤ (PathSpaceAt V) (Int.ofNat (m + 1)) (pathSpaceAtOfNat V (m + 1) ξ)) =
      DirectSum.lof ℝ ℤ (PathSpaceAt V) (Int.ofNat m)
        (pathSpaceAtOfNat V m (weightedBoundarySucc f m ξ)) := by
  have hl : ∀ {i j : ℤ} (h : i = j) (x : PathSpaceAt V i), DirectSum.lof ℝ ℤ (PathSpaceAt V) j
      (pathSpaceAtCast h x) = DirectSum.lof ℝ ℤ (PathSpaceAt V) i x := by
    rintro _ _ rfl _; rw [pathSpaceAtCast_rfl]
  rw [gradedWeightedBoundaryEnd_lof_ofNat, LinearEquiv.symm_apply_apply, weightedBoundary_succ_eq,
    LinearMap.comp_apply, LinearEquiv.coe_coe, pathSpaceAtSuccSubOne_def, hl]

/-- Square-zero law $(\partial^f)^2 = 0$ in `Module.End ℝ (AugmentedPathSpace V)`. -/
@[simp, grind =] theorem gradedWeightedBoundaryEnd_mul_self [Fintype V] (f : V → ℝ) :
    gradedWeightedBoundaryEnd f * gradedWeightedBoundaryEnd f = 0 := by
  refine DirectSum.linearMap_ext ℝ fun d ↦ LinearMap.ext fun x ↦ ?_
  change gradedWeightedBoundaryEnd f
      (gradedWeightedBoundaryEnd f (DirectSum.lof ℝ ℤ (PathSpaceAt V) d x)) = 0
  rcases d with (_ | m) | k
  · rw [gradedWeightedBoundaryEnd_lof_ofNat]; exact gradedWeightedBoundaryEnd_lof_negSucc f 0 _
  · obtain ⟨ξ, rfl⟩ := (pathSpaceAtOfNat V (m + 1)).surjective x
    rw [gradedWeightedBoundaryEnd_lof_succ, gradedWeightedBoundaryEnd_lof_ofNat,
      LinearEquiv.symm_apply_apply,
      show weightedBoundary f m (weightedBoundarySucc f m ξ) = 0 from
        DFunLike.congr_fun (weightedBoundary_sq_eq_zero f m) ξ, map_zero]
  · rw [gradedWeightedBoundaryEnd_lof_negSucc, map_zero]

/-- Canonical exterior representation $T_*(V) = \bigwedge^*(V \to \mathbb{R}) \to
\mathrm{End}_{\mathbb{R}}(\bigoplus_{d \in \mathbb{Z}} \Lambda_d(V))$ via $f \mapsto \partial^f$. -/
noncomputable def boundaryExteriorAlgHom (V : Type*) [Fintype V] :
    ExteriorAlgebra ℝ (V → ℝ) →ₐ[ℝ] Module.End ℝ (AugmentedPathSpace V) :=
  ExteriorAlgebra.lift ℝ ⟨{
    toFun := gradedWeightedBoundaryEnd
    map_add' f g := DirectSum.linearMap_ext ℝ fun d ↦ LinearMap.ext fun x ↦ by
      simp only [LinearMap.comp_apply, LinearMap.add_apply]; rcases d with n | _
      · rw [gradedWeightedBoundaryEnd_lof_ofNat, gradedWeightedBoundaryEnd_lof_ofNat,
          gradedWeightedBoundaryEnd_lof_ofNat, ← map_add]
        congr 1; simp [weightedBoundary_def, weightedFace_def, add_smul, Finset.sum_add_distrib]
      · simp
    map_smul' c f := DirectSum.linearMap_ext ℝ fun d ↦ LinearMap.ext fun x ↦ by
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, RingHom.id_apply]; rcases d with n | _
      · rw [gradedWeightedBoundaryEnd_lof_ofNat, gradedWeightedBoundaryEnd_lof_ofNat, ← map_smul]
        congr 1; simp [weightedBoundary_def, weightedFace_def, mul_smul, Finset.smul_sum]
      · simp }, gradedWeightedBoundaryEnd_mul_self⟩

@[simp, grind =] theorem boundaryExteriorAlgHom_ι [Fintype V] (f : V → ℝ) :
    boundaryExteriorAlgHom V (ExteriorAlgebra.ι ℝ f) = gradedWeightedBoundaryEnd f :=
  ExteriorAlgebra.lift_ι_apply ℝ _ _ f

/-- Multiplicativity of `boundaryExteriorAlgHom` into `Module.End ℝ (AugmentedPathSpace V)`. -/
theorem boundaryExteriorAlgHom_mul [Fintype V] (α β : ExteriorAlgebra ℝ (V → ℝ)) :
    boundaryExteriorAlgHom V (α * β) =
      (boundaryExteriorAlgHom V α).comp (boundaryExteriorAlgHom V β) :=
  map_mul (boundaryExteriorAlgHom V) α β

/-- Degree-$+1$ endomorphism on `GradedPathSpace V` induced by $d^f$. -/
noncomputable def gradedWeightedCoboundaryEnd [Fintype V] (f : V → ℝ) :
    Module.End ℝ (GradedPathSpace V) :=
  gradedPathToModule fun n ↦ (gradedPathOf V (n + 1)).comp (weightedCoboundary f n)

@[simp, grind =] theorem gradedWeightedCoboundaryEnd_lof [Fintype V] (f : V → ℝ) (n : ℕ)
    (ξ : PathSpace V n) :
    gradedWeightedCoboundaryEnd f (gradedPathOf V n ξ) =
      gradedPathOf V (n + 1) (weightedCoboundary f n ξ) :=
  gradedPathToModule_of _ n ξ

/-- Square-zero law $(d^f)^2 = 0$ in `Module.End ℝ (GradedPathSpace V)`. -/
@[simp, grind =] theorem gradedWeightedCoboundaryEnd_mul_self [Fintype V] (f : V → ℝ) :
    gradedWeightedCoboundaryEnd f * gradedWeightedCoboundaryEnd f = 0 := by
  refine gradedPathSpace_linearMap_ext fun n ↦ LinearMap.ext fun ξ ↦ ?_
  change gradedWeightedCoboundaryEnd f
      (gradedWeightedCoboundaryEnd f (gradedPathOf V n ξ)) = 0
  rw [gradedWeightedCoboundaryEnd_lof, gradedWeightedCoboundaryEnd_lof,
    show weightedCoboundary f (n + 1) (weightedCoboundary f n ξ) = 0 from
      DFunLike.congr_fun (weightedCoboundary_sq_eq_zero f n) ξ, map_zero]

/-- Canonical exterior representation $T^*(V) = \bigwedge^*(V \to \mathbb{R}) \to
\mathrm{End}_{\mathbb{R}}(\Lambda_*(V))$ via $f \mapsto d^f$. -/
noncomputable def coboundaryExteriorAlgHom (V : Type*) [Fintype V] :
    ExteriorAlgebra ℝ (V → ℝ) →ₐ[ℝ] Module.End ℝ (GradedPathSpace V) :=
  ExteriorAlgebra.lift ℝ ⟨{
    toFun := gradedWeightedCoboundaryEnd
    map_add' f g := gradedPathSpace_linearMap_ext fun n ↦ LinearMap.ext fun ξ ↦ by
      simp [weightedCoboundary_def, weightedCoface_def, add_smul, Finset.sum_add_distrib]
    map_smul' c f := gradedPathSpace_linearMap_ext fun n ↦ LinearMap.ext fun ξ ↦ by
      simp [weightedCoboundary_def, weightedCoface_def, mul_smul, Finset.smul_sum] },
    gradedWeightedCoboundaryEnd_mul_self⟩

@[simp, grind =] theorem coboundaryExteriorAlgHom_ι [Fintype V] (f : V → ℝ) :
    coboundaryExteriorAlgHom V (ExteriorAlgebra.ι ℝ f) = gradedWeightedCoboundaryEnd f :=
  ExteriorAlgebra.lift_ι_apply ℝ _ _ f

/-- Multiplicativity of `coboundaryExteriorAlgHom` into `Module.End ℝ (GradedPathSpace V)`. -/
theorem coboundaryExteriorAlgHom_mul [Fintype V] (ω₁ ω₂ : ExteriorAlgebra ℝ (V → ℝ)) :
    coboundaryExteriorAlgHom V (ω₁ * ω₂) =
      (coboundaryExteriorAlgHom V ω₁).comp (coboundaryExteriorAlgHom V ω₂) :=
  map_mul (coboundaryExteriorAlgHom V) ω₁ ω₂

/-- Non-vacuity witness on `Fin 3`: $\iota(\chi_0) \wedge \iota(\chi_1)$ acts non-trivially. -/
theorem boundaryExteriorAlgHom_wedge_fin_three_ne_zero :
    boundaryExteriorAlgHom (Fin 3)
      (ExteriorAlgebra.ι ℝ (vertexIndicator 0) * ExteriorAlgebra.ι ℝ (vertexIndicator 1)) ≠ 0 := by
  intro h0
  have heval := DFunLike.congr_fun h0 (DirectSum.lof ℝ ℤ (PathSpaceAt (Fin 3)) (Int.ofNat 2)
    (pathSpaceAtOfNat (Fin 3) 2 (elemPath ![0, 1, 2])))
  rw [boundaryExteriorAlgHom_mul, LinearMap.comp_apply, boundaryExteriorAlgHom_ι,
    boundaryExteriorAlgHom_ι, LinearMap.zero_apply, gradedWeightedBoundaryEnd_lof_succ,
    gradedWeightedBoundaryEnd_lof_succ] at heval
  have hcomp := congrArg ((pathSpaceAtOfNat (Fin 3) 0).symm.toLinearMap.comp
    (DirectSum.component ℝ ℤ (PathSpaceAt (Fin 3)) (Int.ofNat 0))) heval
  simp only [LinearMap.comp_apply, DirectSum.component.lof_self, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply, map_zero] at hcomp
  have hp := DFunLike.congr_fun (show partialOpSucc (0 : Fin 3) 0
    (partialOpSucc (1 : Fin 3) 1 (elemPath ![0, 1, 2])) = 0 from hcomp) ![2]
  rw [partialOpSucc_elemPath, Fin.sum_univ_three] at hp
  simp only [map_add, map_smul, partialOpSucc_elemPath, Finsupp.coe_add, Finsupp.coe_smul,
    Finsupp.coe_zero, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
    kroneckerDelta_apply] at hp
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two] at hp
  norm_num [Fin.succAbove, elemPath_apply,
    show (![0, 1, 2] ∘ (1 : Fin 3).succAbove) ∘ Fin.succ = (![2] : Fin 1 → Fin 3) by decide] at hp

end Papers.arxiv_2107_09868

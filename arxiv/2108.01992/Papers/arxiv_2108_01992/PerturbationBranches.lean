module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hajime Tanaka, Mohamed Sabri, Renato
   Portugal, "Spatial Search on Johnson Graphs by Continuous-Time Quantum Walk",
   arXiv:2108.01992, https://arxiv.org/abs/2108.01992, DOI:
   https://doi.org/10.1007/s11128-022-03417-9. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
public import Papers.arxiv_2108_01992.PerturbationWeights

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Analytic.Inverse

/-!
# Perturbation System, Jacobian Nonsingularity, and Analytic Branches

This module formalizes under standard Lean axioms the $(k + 3)$ holomorphic perturbation
system `perturbSystem`, its Jacobian `perturbJacobianMatrix`, nonsingularity at the unperturbed
base point, and the resulting complex and real analytic implicit branches (`etaBranch`,
`xiBranch`, `lambdaBranch`, `etaRealBranch`, `xiRealBranch`, `lambdaRealBranch`) from Section 2.2
of Hajime Tanaka, Mohamed Sabri, and Renato Portugal, *Spatial Search on Johnson Graphs by
Continuous-Time Quantum Walk* (`arXiv:2108.01992v1`).

## Main declarations

* `Papers.arxiv_2108_01992.perturbBaseVec`, `Papers.arxiv_2108_01992.perturbBaseVecReal`:
  unperturbed eigenvector $(a, 0, \dots, 0, 1)^{\mathsf{T}}$ at $(\epsilon, \eta) = (0, k)$.
* `Papers.arxiv_2108_01992.perturbSystem`, `Papers.arxiv_2108_01992.perturbJacobianMatrix`:
  the $(k + 3)$ holomorphic equations $(f_0, \dots, f_{k+2})$ and their $(k + 3) \times (k + 3)$
  Jacobian.
* `Papers.arxiv_2108_01992.det_perturbJacobianMatrix_base_ne_zero`,
  `Papers.arxiv_2108_01992.isInvertible_partialFDeriv_perturbSystem`: nonsingularity of the
  Jacobian at $(\epsilon, \eta, \xi, \lambda) = (0, k, (a, 0, \dots, 0, 1)^{\mathsf{T}}, k)$ for
  $a \ne 0$.
* `Papers.arxiv_2108_01992.etaBranch`, `Papers.arxiv_2108_01992.xiBranch`,
  `Papers.arxiv_2108_01992.lambdaBranch`: complex analytic implicit branches near $\epsilon = 0$
  solving the perturbation system.
* `Papers.arxiv_2108_01992.etaRealBranch`, `Papers.arxiv_2108_01992.xiRealBranch`,
  `Papers.arxiv_2108_01992.lambdaRealBranch`: real analytic implicit branches for
  $a \in \mathbb{R} \setminus \{0\}$ and real eigenvector equation on
  `negEtaRedHamiltonianReal`.

## Source correspondence

* Section 2.2 (system, Jacobian, branches):
  `Papers.arxiv_2108_01992.perturbSystem_zero_iff_eigenvector`,
  `Papers.arxiv_2108_01992.perturbSystem_base_eq_zero`,
  `Papers.arxiv_2108_01992.fderiv_perturbSystem`,
  `Papers.arxiv_2108_01992.perturbJacobianMatrix_base`,
  `Papers.arxiv_2108_01992.det_perturbJacobianMatrix_base_ne_zero`,
  `Papers.arxiv_2108_01992.isInvertible_partialFDeriv_perturbSystem`,
  `Papers.arxiv_2108_01992.eventually_perturbSystem_eq_zero_iff`.
* ``, ``:
  `Papers.arxiv_2108_01992.eventually_xiBranch_zero`,
  `Papers.arxiv_2108_01992.eventually_lambdaBranch_mul_xiBranch`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped Matrix Asymptotics Topology

namespace Papers.arxiv_2108_01992

/-! ### Unperturbed eigenvector and holomorphic perturbation system -/

/-- Unperturbed eigenvector $(a, 0, \dots, 0, 1)^{\mathsf{T}}$ at $(\epsilon, \eta) = (0, k)$. -/
def perturbBaseVec (k : ℕ) (a : ℂ) : Fin (k + 1) → ℂ :=
  fun ℓ ↦ if (ℓ : ℕ) = 0 then a else if (ℓ : ℕ) = k then 1 else 0

theorem perturbBaseVec_def (k : ℕ) (a : ℂ) :
    perturbBaseVec k a =
      fun ℓ : Fin (k + 1) ↦ if (ℓ : ℕ) = 0 then a else if (ℓ : ℕ) = k then 1 else 0 := rfl

@[simp, grind =]
theorem perturbBaseVec_apply (k : ℕ) (a : ℂ) (ℓ : Fin (k + 1)) :
    perturbBaseVec k a ℓ = if (ℓ : ℕ) = 0 then a else if (ℓ : ℕ) = k then 1 else 0 := rfl

theorem perturbBaseVec_zero (k : ℕ) (a : ℂ) : perturbBaseVec k a 0 = a := by simp [perturbBaseVec]

theorem perturbBaseVec_last {k : ℕ} (hk : 1 ≤ k) (a : ℂ) :
    perturbBaseVec k a (Fin.last k) = 1 := by
  have hk0 : k ≠ 0 := by omega
  simp [perturbBaseVec, hk0]

/-- Real unperturbed eigenvector $(a, 0, \dots, 0, 1)^{\mathsf{T}}$. -/
def perturbBaseVecReal (k : ℕ) (a : ℝ) : Fin (k + 1) → ℝ :=
  fun ℓ ↦ if (ℓ : ℕ) = 0 then a else if (ℓ : ℕ) = k then 1 else 0

theorem perturbBaseVecReal_def (k : ℕ) (a : ℝ) :
    perturbBaseVecReal k a =
      fun ℓ : Fin (k + 1) ↦ if (ℓ : ℕ) = 0 then a else if (ℓ : ℕ) = k then 1 else 0 := rfl

@[simp, norm_cast]
theorem ofReal_perturbBaseVecReal (k : ℕ) (a : ℝ) (ℓ : Fin (k + 1)) :
    ((perturbBaseVecReal k a ℓ : ℝ) : ℂ) = perturbBaseVec k (a : ℂ) ℓ := by
  simp only [perturbBaseVecReal, perturbBaseVec_apply]; split_ifs <;> simp

/-- System of $(k + 3)$ holomorphic equations $(f_0, \dots, f_{k+2})$ in
$(\epsilon, (\eta, \xi, \lambda))$. -/
noncomputable def perturbSystem (k : ℕ) (a : ℂ) (ε : ℂ)
    (v : ℂ × (Fin (k + 1) → ℂ) × ℂ) : Fin (k + 3) → ℂ :=
  fun j ↦
    if hj : (j : ℕ) < k + 1 then
      rescaledEig k j.1 ε * v.2.1 ⟨j.1, hj⟩ +
        v.1 * projWeight k j.1 ε * (∑ ℓ : Fin (k + 1), projWeight k ℓ.1 ε * v.2.1 ℓ) -
        v.2.2 * v.2.1 ⟨j.1, hj⟩
    else if (j : ℕ) = k + 1 then
      v.2.1 0 - a
    else
      (∑ ℓ : Fin (k + 1), projWeight k ℓ.1 ε * v.2.1 ℓ) - 1

theorem perturbSystem_def (k : ℕ) (a : ℂ) (ε : ℂ) (v : ℂ × (Fin (k + 1) → ℂ) × ℂ) :
    perturbSystem k a ε v = fun j : Fin (k + 3) ↦
      if hj : (j : ℕ) < k + 1 then
        rescaledEig k j.1 ε * v.2.1 ⟨j.1, hj⟩ +
          v.1 * projWeight k j.1 ε * (∑ ℓ : Fin (k + 1), projWeight k ℓ.1 ε * v.2.1 ℓ) -
          v.2.2 * v.2.1 ⟨j.1, hj⟩
      else if (j : ℕ) = k + 1 then
        v.2.1 0 - a
      else
        (∑ ℓ : Fin (k + 1), projWeight k ℓ.1 ε * v.2.1 ℓ) - 1 := rfl

@[simp, grind =]
theorem perturbSystem_apply_of_lt (k : ℕ) (a ε : ℂ) (v : ℂ × (Fin (k + 1) → ℂ) × ℂ)
    {j : Fin (k + 3)} (hj : (j : ℕ) < k + 1) :
    perturbSystem k a ε v j =
      rescaledEig k j.1 ε * v.2.1 ⟨j.1, hj⟩ +
        v.1 * projWeight k j.1 ε * (∑ ℓ : Fin (k + 1), projWeight k ℓ.1 ε * v.2.1 ℓ) -
        v.2.2 * v.2.1 ⟨j.1, hj⟩ := by
  simp [perturbSystem, hj]

@[simp, grind =]
theorem perturbSystem_apply_add_one (k : ℕ) (a ε : ℂ) (v : ℂ × (Fin (k + 1) → ℂ) × ℂ) :
    perturbSystem k a ε v ⟨k + 1, by omega⟩ = v.2.1 0 - a := by
  simp [perturbSystem]

@[simp, grind =]
theorem perturbSystem_apply_add_two (k : ℕ) (a ε : ℂ) (v : ℂ × (Fin (k + 1) → ℂ) × ℂ) :
    perturbSystem k a ε v ⟨k + 2, by omega⟩ =
      (∑ ℓ : Fin (k + 1), projWeight k ℓ.1 ε * v.2.1 ℓ) - 1 := by
  have hlt : ¬ k + 2 < k + 1 := by omega
  simp [perturbSystem, hlt]

/-- Vanishing of $f_0, \dots, f_k$ is equivalent to $(-\eta H)\xi = \lambda \xi$. -/
theorem perturbSystem_zero_iff_eigenvector (k : ℕ) (a ε η : ℂ) (ξ : Fin (k + 1) → ℂ) (lam : ℂ) :
    (∀ j : Fin (k + 1), perturbSystem k a ε (η, ξ, lam) ⟨j.1, by omega⟩ = 0) ↔
      negEtaRedHamiltonian k ε η *ᵥ ξ = lam • ξ := by
  rw [funext_iff]
  refine forall_congr' fun j ↦ ?_
  rw [perturbSystem_apply_of_lt _ _ _ _ j.2]
  simp only [Matrix.mulVec, dotProduct, negEtaRedHamiltonian_apply, Pi.smul_apply, smul_eq_mul]
  have hfin : (⟨j.1, j.2⟩ : Fin (k + 1)) = j := Fin.ext rfl
  have hsum : (∑ x : Fin (k + 1),
      ((if j = x then rescaledEig k j.1 ε else 0) +
        η * (projWeight k j.1 ε * projWeight k x.1 ε)) * ξ x) =
      rescaledEig k j.1 ε * ξ j +
        η * projWeight k j.1 ε * ∑ x : Fin (k + 1), projWeight k x.1 ε * ξ x := by
    simp_rw [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ by ring
  rw [hfin, hsum, sub_eq_zero]

private lemma sum_projWeight_zero_mul_baseVec {k : ℕ} (hk : 1 ≤ k) (a : ℂ) :
    (∑ ℓ : Fin (k + 1), projWeight k ℓ.1 0 * perturbBaseVec k a ℓ) = 1 := by
  rw [Fintype.sum_eq_single (Fin.last k)]
  · rw [Fin.val_last, projWeight_self_zero, one_mul, perturbBaseVec_last hk]
  · intro ℓ hℓ
    have hlt : ℓ.1 < k := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ ℓ.2) fun h ↦ hℓ (Fin.ext h)
    rw [projWeight_zero_of_lt hlt, zero_mul]

/-- At $(0, (k, (a, 0, \dots, 0, 1)^{\mathsf{T}}, k))$ ($1 \le k$), all $(k + 3)$ perturbation
equations vanish. -/
theorem perturbSystem_base_eq_zero {k : ℕ} (hk : 1 ≤ k) (a : ℂ) :
    perturbSystem k a 0 (k, perturbBaseVec k a, k) = 0 := by
  ext j
  by_cases hj : j.1 < k + 1
  · rw [perturbSystem_apply_of_lt _ _ _ _ hj, Pi.zero_apply, sum_projWeight_zero_mul_baseVec hk,
      mul_one, rescaledEig_zero]
    by_cases hj0 : j.1 = 0
    · have hfin0 : (⟨j.1, hj⟩ : Fin (k + 1)) = 0 := Fin.ext hj0
      rw [hfin0]
      change ((k - j.1 : ℕ) : ℂ) * perturbBaseVec k a 0 +
          (k : ℂ) * projWeight k j.1 0 - (k : ℂ) * perturbBaseVec k a 0 = 0
      rw [perturbBaseVec_zero, hj0, projWeight_zero_of_lt (show 0 < k by omega)]
      simp
    · by_cases hjk : j.1 = k
      · have hfink : (⟨j.1, hj⟩ : Fin (k + 1)) = Fin.last k := Fin.ext hjk
        rw [hfink]
        change ((k - j.1 : ℕ) : ℂ) * perturbBaseVec k a (Fin.last k) +
            (k : ℂ) * projWeight k j.1 0 - (k : ℂ) * perturbBaseVec k a (Fin.last k) = 0
        rw [perturbBaseVec_last hk, hjk, projWeight_self_zero]
        simp
      · have hlt : j.1 < k := by omega
        change ((k - j.1 : ℕ) : ℂ) * perturbBaseVec k a ⟨j.1, hj⟩ +
            (k : ℂ) * projWeight k j.1 0 - (k : ℂ) * perturbBaseVec k a ⟨j.1, hj⟩ = 0
        rw [projWeight_zero_of_lt hlt, mul_zero, add_zero, perturbBaseVec_apply]
        simp [hj0, hjk]
  · by_cases hj1 : j.1 = k + 1
    · have hjeq : j = ⟨k + 1, by omega⟩ := Fin.ext hj1
      rw [hjeq, perturbSystem_apply_add_one, Pi.zero_apply]; simp
    · have hj2 : j.1 = k + 2 := by omega
      have hjeq : j = ⟨k + 2, by omega⟩ := Fin.ext hj2
      rw [hjeq, perturbSystem_apply_add_two, Pi.zero_apply,
        sum_projWeight_zero_mul_baseVec hk, sub_self]

/-! ### Variable packing equivalence and Jacobian matrix -/

/-- Continuous linear equivalence packing $(\eta, \xi_0, \dots, \xi_k, \lambda)$ into
$\mathrm{Fin}(k + 3) \to \mathbb{C}$. -/
def perturbVarEquiv (k : ℕ) :
    (ℂ × (Fin (k + 1) → ℂ) × ℂ) ≃L[ℂ] (Fin (k + 3) → ℂ) where
  toFun v col :=
    if (col : ℕ) = 0 then v.1
    else if hcol : (col : ℕ) < k + 2 then v.2.1 ⟨col.1 - 1, by omega⟩
    else v.2.2
  map_add' x y := by ext col; dsimp only [Pi.add_apply]; split_ifs <;> rfl
  map_smul' c x := by ext col; dsimp only [Pi.smul_apply, RingHom.id_apply]; split_ifs <;> rfl
  invFun w := (w 0, (fun ℓ ↦ w ⟨ℓ.1 + 1, by omega⟩), w ⟨k + 2, by omega⟩)
  left_inv v := by
    rcases v with ⟨η, ξ, lam⟩
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · ext ℓ
      have hne : ℓ.1 + 1 ≠ 0 := by omega
      have hlt : ℓ.1 + 1 < k + 2 := by omega
      simp only [hne, ↓reduceIte, hlt, ↓reduceDIte]
      have hidx : (⟨ℓ.1 + 1 - 1, by omega⟩ : Fin (k + 1)) = ℓ := by ext; simp
      rw [hidx]
    · simp
  right_inv w := by
    ext col
    by_cases hc0 : col.1 = 0
    · have h : col = 0 := Fin.ext hc0
      rw [h]; simp
    · by_cases hclt : col.1 < k + 2
      · simp only [hc0, ↓reduceIte, hclt, ↓reduceDIte]
        have hidx : (⟨col.1 - 1 + 1, by omega⟩ : Fin (k + 3)) = col := by
          ext; dsimp only; omega
        rw [hidx]
      · have hc2 : col.1 = k + 2 := by omega
        have h : col = ⟨k + 2, by omega⟩ := Fin.ext hc2
        rw [h]; simp
  continuous_toFun := by
    refine continuous_pi fun col ↦ ?_
    by_cases hc0 : (col : ℕ) = 0
    · simp only [hc0, ↓reduceIte]; exact continuous_fst
    · by_cases hclt : (col : ℕ) < k + 2
      · simp only [hc0, ↓reduceIte, hclt, ↓reduceDIte]
        exact (continuous_apply _).comp (continuous_fst.comp continuous_snd)
      · simp only [hc0, ↓reduceIte, hclt, ↓reduceDIte]
        exact continuous_snd.comp continuous_snd
  continuous_invFun :=
    (continuous_apply (0 : Fin (k + 3))).prodMk
      ((continuous_pi fun ℓ : Fin (k + 1) ↦
          continuous_apply (⟨ℓ.1 + 1, by omega⟩ : Fin (k + 3))).prodMk
        (continuous_apply (⟨k + 2, by omega⟩ : Fin (k + 3))))

@[simp]
theorem perturbVarEquiv_apply_zero (k : ℕ) (v : ℂ × (Fin (k + 1) → ℂ) × ℂ) :
    perturbVarEquiv k v 0 = v.1 := by
  change (if ((0 : Fin (k + 3)) : ℕ) = 0 then v.1 else
    if hcol : ((0 : Fin (k + 3)) : ℕ) < k + 2 then v.2.1 ⟨(0 : ℕ) - 1, by omega⟩ else v.2.2) = v.1
  rfl

@[simp]
theorem perturbVarEquiv_apply_succ (k : ℕ) (v : ℂ × (Fin (k + 1) → ℂ) × ℂ) (ℓ : Fin (k + 1)) :
    perturbVarEquiv k v ⟨ℓ.1 + 1, by omega⟩ = v.2.1 ℓ := by
  have hne : ℓ.1 + 1 ≠ 0 := by omega
  have hlt : ℓ.1 + 1 < k + 2 := by omega
  change (if ℓ.1 + 1 = 0 then v.1 else if hcol : ℓ.1 + 1 < k + 2 then
    v.2.1 ⟨ℓ.1 + 1 - 1, by omega⟩ else v.2.2) = v.2.1 ℓ
  simp only [hne, ↓reduceIte, hlt, ↓reduceDIte]
  have hidx : (⟨ℓ.1 + 1 - 1, by omega⟩ : Fin (k + 1)) = ℓ := by ext; simp
  rw [hidx]

@[simp]
theorem perturbVarEquiv_apply_last (k : ℕ) (v : ℂ × (Fin (k + 1) → ℂ) × ℂ) :
    perturbVarEquiv k v ⟨k + 2, by omega⟩ = v.2.2 := by
  simp [perturbVarEquiv]

@[simp]
theorem perturbVarEquiv_symm_apply (k : ℕ) (w : Fin (k + 3) → ℂ) :
    (perturbVarEquiv k).symm w =
      (w 0, (fun ℓ ↦ w ⟨ℓ.1 + 1, by omega⟩), w ⟨k + 2, by omega⟩) := rfl

/-- Explicit $(k + 3) \times (k + 3)$ Jacobian matrix of $(f_0, \dots, f_{k+2})$ with respect to
$(\eta, \xi_0, \dots, \xi_k, \lambda)$. -/
noncomputable def perturbJacobianMatrix (k : ℕ) (ε : ℂ) (v : ℂ × (Fin (k + 1) → ℂ) × ℂ) :
    Matrix (Fin (k + 3)) (Fin (k + 3)) ℂ :=
  Matrix.of fun row col ↦
    if hrow : (row : ℕ) < k + 1 then
      if (col : ℕ) = 0 then
        projWeight k row.1 ε * ∑ ℓ : Fin (k + 1), projWeight k ℓ.1 ε * v.2.1 ℓ
      else if hcol : (col : ℕ) < k + 2 then
        (negEtaRedHamiltonian k ε v.1 -
          v.2.2 • (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ))
          ⟨row.1, hrow⟩ ⟨col.1 - 1, by omega⟩
      else
        -v.2.1 ⟨row.1, hrow⟩
    else if (row : ℕ) = k + 1 then
      if (col : ℕ) = 1 then 1 else 0
    else
      if 0 < (col : ℕ) ∧ (col : ℕ) < k + 2 then projWeight k (col.1 - 1) ε else 0

theorem perturbJacobianMatrix_def (k : ℕ) (ε : ℂ) (v : ℂ × (Fin (k + 1) → ℂ) × ℂ) :
    perturbJacobianMatrix k ε v = Matrix.of fun row col : Fin (k + 3) ↦
      if hrow : (row : ℕ) < k + 1 then
        if (col : ℕ) = 0 then
          projWeight k row.1 ε * ∑ ℓ : Fin (k + 1), projWeight k ℓ.1 ε * v.2.1 ℓ
        else if hcol : (col : ℕ) < k + 2 then
          (negEtaRedHamiltonian k ε v.1 -
            v.2.2 • (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ))
            ⟨row.1, hrow⟩ ⟨col.1 - 1, by omega⟩
        else
          -v.2.1 ⟨row.1, hrow⟩
      else if (row : ℕ) = k + 1 then
        if (col : ℕ) = 1 then 1 else 0
      else
        if 0 < (col : ℕ) ∧ (col : ℕ) < k + 2 then projWeight k (col.1 - 1) ε else 0 := rfl

private lemma fin_sum_k_add_three {M : Type*} [AddCommMonoid M] (k : ℕ) (g : Fin (k + 3) → M) :
    (∑ col : Fin (k + 3), g col) =
      g 0 + (∑ ℓ : Fin (k + 1), g ⟨ℓ.1 + 1, by omega⟩) + g ⟨k + 2, by omega⟩ := by
  have step1 : (∑ col : Fin (k + 3), g col) =
      (∑ col : Fin (k + 2), g col.castSucc) + g (Fin.last (k + 2)) :=
    Fin.sum_univ_castSucc g
  have step2 : (∑ col : Fin (k + 2), g col.castSucc) =
      g 0 + ∑ ℓ : Fin (k + 1), g ℓ.succ.castSucc :=
    Fin.sum_univ_succ fun col : Fin (k + 2) ↦ g col.castSucc
  rw [step1, step2]; rfl

private noncomputable def perturbJacobianCLM (k : ℕ) (ε : ℂ) (v : ℂ × (Fin (k + 1) → ℂ) × ℂ) :
    (ℂ × (Fin (k + 1) → ℂ) × ℂ) →L[ℂ] (Fin (k + 3) → ℂ) :=
  (LinearMap.toContinuousLinearMap (Matrix.toLin' (perturbJacobianMatrix k ε v))) ∘L
    (perturbVarEquiv k : (ℂ × (Fin (k + 1) → ℂ) × ℂ) →L[ℂ] (Fin (k + 3) → ℂ))

private lemma perturbJacobianCLM_apply (k : ℕ) (ε : ℂ) (v dv : ℂ × (Fin (k + 1) → ℂ) × ℂ)
    (j : Fin (k + 3)) :
    perturbJacobianCLM k ε v dv j =
      if hj : (j : ℕ) < k + 1 then
        rescaledEig k j.1 ε * dv.2.1 ⟨j.1, hj⟩ +
          (dv.1 * projWeight k j.1 ε * (∑ ℓ : Fin (k + 1), projWeight k ℓ.1 ε * v.2.1 ℓ) +
            v.1 * projWeight k j.1 ε * (∑ ℓ : Fin (k + 1), projWeight k ℓ.1 ε * dv.2.1 ℓ)) -
          (dv.2.2 * v.2.1 ⟨j.1, hj⟩ + v.2.2 * dv.2.1 ⟨j.1, hj⟩)
      else if (j : ℕ) = k + 1 then
        dv.2.1 0
      else
        ∑ ℓ : Fin (k + 1), projWeight k ℓ.1 ε * dv.2.1 ℓ := by
  simp only [perturbJacobianCLM, ContinuousLinearMap.comp_apply,
    LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
    ContinuousLinearEquiv.coe_coe]
  rw [fin_sum_k_add_three]
  simp only [perturbVarEquiv_apply_zero, perturbVarEquiv_apply_succ, perturbVarEquiv_apply_last]
  by_cases hj : (j : ℕ) < k + 1
  · have h0 : perturbJacobianMatrix k ε v j 0 =
        projWeight k j.1 ε * ∑ ℓ : Fin (k + 1), projWeight k ℓ.1 ε * v.2.1 ℓ := by
      rw [perturbJacobianMatrix_def, Matrix.of_apply]; simp [hj]
    have hlast : perturbJacobianMatrix k ε v j ⟨k + 2, by omega⟩ = -v.2.1 ⟨j.1, hj⟩ := by
      rw [perturbJacobianMatrix_def, Matrix.of_apply]; simp [hj]
    have hmid : (∑ ℓ : Fin (k + 1),
        perturbJacobianMatrix k ε v j ⟨ℓ.1 + 1, by omega⟩ * dv.2.1 ℓ) =
        (rescaledEig k j.1 ε - v.2.2) * dv.2.1 ⟨j.1, hj⟩ +
          v.1 * projWeight k j.1 ε * ∑ ℓ : Fin (k + 1), projWeight k ℓ.1 ε * dv.2.1 ℓ := by
      have hcongr : ∀ ℓ : Fin (k + 1),
          perturbJacobianMatrix k ε v j ⟨ℓ.1 + 1, by omega⟩ * dv.2.1 ℓ =
          ((if (⟨j.1, hj⟩ : Fin (k + 1)) = ℓ then rescaledEig k j.1 ε - v.2.2 else 0) +
            v.1 * (projWeight k j.1 ε * projWeight k ℓ.1 ε)) * dv.2.1 ℓ := by
        intro ℓ
        have hne : ℓ.1 + 1 ≠ 0 := by omega
        have hlt : ℓ.1 + 1 < k + 2 := by omega
        have hidx : (⟨ℓ.1 + 1 - 1, by omega⟩ : Fin (k + 1)) = ℓ := by ext; simp
        rw [perturbJacobianMatrix_def, Matrix.of_apply]
        simp only [hj, ↓reduceDIte, hne, ↓reduceIte, hlt, hidx, Matrix.sub_apply,
          negEtaRedHamiltonian_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        by_cases heq : (⟨j.1, hj⟩ : Fin (k + 1)) = ℓ
        · simp only [heq, ↓reduceIte]; ring
        · simp only [heq, ↓reduceIte]; ring
      simp_rw [hcongr, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true]
      congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ℓ _ ↦ by ring
    simp only [hj, ↓reduceDIte, h0, hlast, hmid]; ring
  · by_cases hj1 : (j : ℕ) = k + 1
    · have hk2 : k + 2 ≠ 1 := by omega
      have h0 : perturbJacobianMatrix k ε v j 0 = 0 := by
        rw [perturbJacobianMatrix_def, Matrix.of_apply]; simp [hj1]
      have hlast : perturbJacobianMatrix k ε v j ⟨k + 2, by omega⟩ = 0 := by
        rw [perturbJacobianMatrix_def, Matrix.of_apply]; simp [hj1, hk2]
      have hmid : (∑ ℓ : Fin (k + 1),
          perturbJacobianMatrix k ε v j ⟨ℓ.1 + 1, by omega⟩ * dv.2.1 ℓ) = dv.2.1 0 := by
        rw [Fintype.sum_eq_single (0 : Fin (k + 1))]
        · rw [perturbJacobianMatrix_def, Matrix.of_apply]; simp [hj1]
        · intro ℓ hℓ
          have hne : ℓ.1 + 1 ≠ 1 := by
            intro h
            apply hℓ
            exact Fin.ext (by change ℓ.1 = 0; omega)
          rw [perturbJacobianMatrix_def, Matrix.of_apply]
          rw [dite_eq_right (fun h ↦ absurd h hj)]
          simp only [hj1, ↓reduceIte, hne, zero_mul]
      simp [hj1, h0, hmid, hlast]
    · have hnotlast : ¬ (0 < k + 2 ∧ k + 2 < k + 2) := by omega
      have h0 : perturbJacobianMatrix k ε v j 0 = 0 := by
        rw [perturbJacobianMatrix_def, Matrix.of_apply]; simp [hj, hj1]
      have hlast : perturbJacobianMatrix k ε v j ⟨k + 2, by omega⟩ = 0 := by
        rw [perturbJacobianMatrix_def, Matrix.of_apply]; simp [hj, hj1]
      have hmid : (∑ ℓ : Fin (k + 1),
          perturbJacobianMatrix k ε v j ⟨ℓ.1 + 1, by omega⟩ * dv.2.1 ℓ) =
          ∑ ℓ : Fin (k + 1), projWeight k ℓ.1 ε * dv.2.1 ℓ := by
        refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
        have hcond : 0 < ℓ.1 + 1 ∧ ℓ.1 + 1 < k + 2 := by omega
        have hl1 : ℓ.1 + 1 - 1 = ℓ.1 := by omega
        rw [perturbJacobianMatrix_def, Matrix.of_apply]; simp [hj, hj1, hcond, hl1]
      simp [hj, hj1, h0, hmid, hlast]

/-- `perturbJacobianMatrix` represents the Fréchet derivative of `perturbSystem k a ε` at every
point $v = (\eta, \xi, \lambda)$. -/
theorem hasFDerivAt_perturbSystem (k : ℕ) (a ε : ℂ) (v : ℂ × (Fin (k + 1) → ℂ) × ℂ) :
    HasFDerivAt (perturbSystem k a ε)
      ((LinearMap.toContinuousLinearMap (Matrix.toLin' (perturbJacobianMatrix k ε v))) ∘L
        (perturbVarEquiv k : (ℂ × (Fin (k + 1) → ℂ) × ℂ) →L[ℂ] (Fin (k + 3) → ℂ))) v := by
  let E₂ := ℂ × (Fin (k + 1) → ℂ) × ℂ
  let lEta : E₂ →L[ℂ] ℂ := ContinuousLinearMap.fst ℂ ℂ ((Fin (k + 1) → ℂ) × ℂ)
  let lXi : Fin (k + 1) → E₂ →L[ℂ] ℂ := fun ℓ ↦
    (ContinuousLinearMap.proj (R := ℂ) ℓ).comp
      ((ContinuousLinearMap.fst ℂ (Fin (k + 1) → ℂ) ℂ).comp
        (ContinuousLinearMap.snd ℂ ℂ ((Fin (k + 1) → ℂ) × ℂ)))
  let lLam : E₂ →L[ℂ] ℂ :=
    (ContinuousLinearMap.snd ℂ (Fin (k + 1) → ℂ) ℂ).comp
      (ContinuousLinearMap.snd ℂ ℂ ((Fin (k + 1) → ℂ) × ℂ))
  have hsum_raw : HasFDerivAt
      (∑ ℓ ∈ (Finset.univ : Finset (Fin (k + 1))),
        fun w : E₂ ↦ projWeight k ℓ.1 ε * lXi ℓ w)
      (∑ ℓ ∈ (Finset.univ : Finset (Fin (k + 1))), projWeight k ℓ.1 ε • lXi ℓ) v :=
    HasFDerivAt.sum fun ℓ _ ↦ (lXi ℓ).hasFDerivAt.const_mul (projWeight k ℓ.1 ε)
  have hsum_eq : (∑ ℓ ∈ (Finset.univ : Finset (Fin (k + 1))),
      fun w : E₂ ↦ projWeight k ℓ.1 ε * lXi ℓ w) =
      fun w : E₂ ↦ ∑ ℓ : Fin (k + 1), projWeight k ℓ.1 ε * w.2.1 ℓ := by
    ext w
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun ℓ _ ↦ rfl
  have hsum : HasFDerivAt (fun w : E₂ ↦ ∑ ℓ : Fin (k + 1), projWeight k ℓ.1 ε * w.2.1 ℓ)
      (∑ ℓ : Fin (k + 1), projWeight k ℓ.1 ε • lXi ℓ) v := hsum_eq ▸ hsum_raw
  have hpi : HasFDerivAt (fun w : E₂ ↦ fun j : Fin (k + 3) ↦ perturbSystem k a ε w j)
      (ContinuousLinearMap.pi fun j : Fin (k + 3) ↦
        (ContinuousLinearMap.proj (R := ℂ) j).comp (perturbJacobianCLM k ε v)) v := by
    rw [hasFDerivAt_pi]
    intro j
    by_cases hj : (j : ℕ) < k + 1
    · have h1 := ((lXi ⟨j.1, hj⟩).hasFDerivAt (x := v)).const_mul (rescaledEig k j.1 ε)
      have h2 := ((lEta.hasFDerivAt (x := v)).mul_const (projWeight k j.1 ε)).mul hsum
      have h3 := (lLam.hasFDerivAt (x := v)).mul ((lXi ⟨j.1, hj⟩).hasFDerivAt (x := v))
      have hcongr : (fun w : E₂ ↦ perturbSystem k a ε w j) =ᶠ[𝓝 v]
          fun w : E₂ ↦ rescaledEig k j.1 ε * lXi ⟨j.1, hj⟩ w +
            (lEta w * projWeight k j.1 ε) *
              (∑ ℓ : Fin (k + 1), projWeight k ℓ.1 ε * w.2.1 ℓ) -
            lLam w * lXi ⟨j.1, hj⟩ w :=
        Eventually.of_forall fun w ↦ by
          change perturbSystem k a ε w j = rescaledEig k j.1 ε * w.2.1 ⟨j.1, hj⟩ +
            w.1 * projWeight k j.1 ε * (∑ ℓ : Fin (k + 1), projWeight k ℓ.1 ε * w.2.1 ℓ) -
            w.2.2 * w.2.1 ⟨j.1, hj⟩
          rw [perturbSystem_apply_of_lt _ _ _ _ hj]
      refine ((h1.add h2).sub h3).congr_of_eventuallyEq hcongr |>.congr_fderiv ?_
      refine ContinuousLinearMap.ext fun dv ↦ ?_
      change ((rescaledEig k j.1 ε • lXi ⟨j.1, hj⟩ +
          ((lEta v * projWeight k j.1 ε) • ∑ ℓ : Fin (k + 1), projWeight k ℓ.1 ε • lXi ℓ +
            (∑ ℓ : Fin (k + 1), projWeight k ℓ.1 ε * v.2.1 ℓ) •
              (projWeight k j.1 ε • lEta)) -
          (lLam v • lXi ⟨j.1, hj⟩ + lXi ⟨j.1, hj⟩ v • lLam)) dv) =
        perturbJacobianCLM k ε v dv j
      rw [perturbJacobianCLM_apply]
      simp only [hj, ↓reduceDIte, FunLike.coe_sub, FunLike.coe_add,
        FunLike.coe_smul, FunLike.coe_sum, Pi.sub_apply, Pi.add_apply,
        Pi.smul_apply, Finset.sum_apply, lEta, lXi, lLam, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearMap.proj_apply,
        smul_eq_mul]
      change rescaledEig k j.1 ε * dv.2.1 ⟨j.1, hj⟩ +
          (lEta v * projWeight k j.1 ε * ∑ x, projWeight k x.1 ε * dv.2.1 x +
            (∑ x, projWeight k x.1 ε * v.2.1 x) * (projWeight k j.1 ε * dv.1)) -
          (v.2.2 * dv.2.1 ⟨j.1, hj⟩ + v.2.1 ⟨j.1, hj⟩ * dv.2.2) =
        rescaledEig k j.1 ε * dv.2.1 ⟨j.1, hj⟩ +
          (dv.1 * projWeight k j.1 ε * ∑ ℓ, projWeight k ℓ.1 ε * v.2.1 ℓ +
            v.1 * projWeight k j.1 ε * ∑ ℓ, projWeight k ℓ.1 ε * dv.2.1 ℓ) -
          (dv.2.2 * v.2.1 ⟨j.1, hj⟩ + v.2.2 * dv.2.1 ⟨j.1, hj⟩)
      have hEtaV : lEta v = v.1 := rfl
      rw [hEtaV]; ring
    · by_cases hj1 : (j : ℕ) = k + 1
      · have hjeq : j = ⟨k + 1, by omega⟩ := Fin.ext hj1
        rw [hjeq]
        have hcongr : (fun w : E₂ ↦ perturbSystem k a ε w ⟨k + 1, by omega⟩) =ᶠ[𝓝 v]
            fun w : E₂ ↦ lXi 0 w - a :=
          Eventually.of_forall fun w ↦ by
            change perturbSystem k a ε w ⟨k + 1, by omega⟩ = w.2.1 0 - a
            rw [perturbSystem_apply_add_one]
        refine (((lXi 0).hasFDerivAt (x := v)).sub_const a).congr_of_eventuallyEq
          hcongr |>.congr_fderiv ?_
        refine ContinuousLinearMap.ext fun dv ↦ ?_
        change lXi 0 dv = perturbJacobianCLM k ε v dv ⟨k + 1, by omega⟩
        rw [perturbJacobianCLM_apply]
        simp
        rfl
      · have hj2 : (j : ℕ) = k + 2 := by omega
        have hjeq : j = ⟨k + 2, by omega⟩ := Fin.ext hj2
        rw [hjeq]
        refine (hsum.sub_const 1).congr_of_eventuallyEq
          (Eventually.of_forall fun w ↦ by simp) |>.congr_fderiv ?_
        refine ContinuousLinearMap.ext fun dv ↦ ?_
        change (∑ ℓ : Fin (k + 1), projWeight k ℓ.1 ε • lXi ℓ) dv =
          perturbJacobianCLM k ε v dv ⟨k + 2, by omega⟩
        rw [perturbJacobianCLM_apply]
        have hnotlt : ¬ k + 2 < k + 1 := by omega
        simp [lXi]
        rfl
  refine hpi.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl) |>.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun dv ↦ funext fun j ↦ ?_
  rfl

/-- Explicit matrix formula for `fderiv ℂ (perturbSystem k a ε) v`. -/
theorem fderiv_perturbSystem (k : ℕ) (a ε : ℂ) (v : ℂ × (Fin (k + 1) → ℂ) × ℂ) :
    fderiv ℂ (perturbSystem k a ε) v =
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (perturbJacobianMatrix k ε v))) ∘L
        (perturbVarEquiv k : (ℂ × (Fin (k + 1) → ℂ) × ℂ) →L[ℂ] (Fin (k + 3) → ℂ)) :=
  (hasFDerivAt_perturbSystem k a ε v).fderiv

/-- Evaluation of the $(k + 3) \times (k + 3)$ Jacobian matrix at $(0, (k, (a, 0, \dots, 0,
1)^{\mathsf{T}}, k))$ for $1 \le k$. -/
theorem perturbJacobianMatrix_base {k : ℕ} (hk : 1 ≤ k) (a : ℂ) :
    perturbJacobianMatrix k 0 (k, perturbBaseVec k a, k) =
      Matrix.of fun row col : Fin (k + 3) ↦
        if (row : ℕ) = 0 then
          if (col : ℕ) = k + 2 then -a else 0
        else if (row : ℕ) < k then
          if (col : ℕ) = (row : ℕ) + 1 then -((row : ℕ) : ℂ) else 0
        else if (row : ℕ) = k then
          if (col : ℕ) = 0 then 1 else if (col : ℕ) = k + 2 then -1 else 0
        else if (row : ℕ) = k + 1 then
          if (col : ℕ) = 1 then 1 else 0
        else
          if (col : ℕ) = k + 1 then 1 else 0 := by
  ext row col
  rw [perturbJacobianMatrix_def, Matrix.of_apply, Matrix.of_apply]
  by_cases hr0 : row.1 = 0
  · have hrow : row.1 < k + 1 := by omega
    simp only [hr0, ↓reduceIte, sum_projWeight_zero_mul_baseVec hk, mul_one,
      projWeight_zero_of_lt (show 0 < k by omega)]
    by_cases hc0 : col.1 = 0
    · simp [hc0]
    · by_cases hclt : col.1 < k + 2
      · have hc2 : col.1 ≠ k + 2 := by omega
        simp only [hc0, ↓reduceIte, hclt, ↓reduceDIte, hc2, Matrix.sub_apply,
          negEtaRedHamiltonian_zero, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        by_cases hdiag : (0 : Fin (k + 1)) = ⟨col.1 - 1, by omega⟩
        · have hk0 : (0 : ℕ) ≠ k := by omega
          simp [← hdiag, hk0]
        · simp [hdiag]
      · have hc2 : col.1 = k + 2 := by omega
        simp [hc2]
  · by_cases hrlt : row.1 < k
    · have hrow : row.1 < k + 1 := by omega
      simp only [hr0, ↓reduceIte, hrlt, ↓reduceDIte, hrow, sum_projWeight_zero_mul_baseVec hk,
        mul_one, projWeight_zero_of_lt hrlt]
      by_cases hc0 : col.1 = 0
      · simp [hc0]
      · by_cases hclt : col.1 < k + 2
        · simp only [hc0, ↓reduceIte, hclt, ↓reduceDIte, Matrix.sub_apply,
            negEtaRedHamiltonian_zero, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
          by_cases hdiag : (⟨row.1, hrow⟩ : Fin (k + 1)) = ⟨col.1 - 1, by omega⟩
          · have hce : col.1 = row.1 + 1 := by
              have hv := congrArg Fin.val hdiag; dsimp only at hv; omega
            have hrk : row.1 ≠ k := by omega
            rw [← hdiag]
            simp only [Matrix.diagonal_apply_eq, ↓reduceIte, mul_one, hce, hrk,
              Nat.cast_sub hrlt.le]
            ring
          · have hcne : col.1 ≠ row.1 + 1 := fun h ↦ hdiag (Fin.ext (by dsimp only; omega))
            simp [hdiag, hcne]
        · have hcne : col.1 ≠ row.1 + 1 := by omega
          have hrk : row.1 ≠ k := by omega
          simp [hc0, hclt, hcne, perturbBaseVec_apply, hr0, hrk]
    · by_cases hrk : row.1 = k
      · have hrow : row.1 < k + 1 := by omega
        have hk0 : k ≠ 0 := by omega
        have hrow_fin : (⟨row.1, hrow⟩ : Fin (k + 1)) = Fin.last k := Fin.ext hrk
        split_ifs
        · rw [sum_projWeight_zero_mul_baseVec hk, hrk, projWeight_self_zero, mul_one]
        · omega
        · rw [Matrix.sub_apply, negEtaRedHamiltonian_zero, Matrix.smul_apply, Matrix.one_apply,
            smul_eq_mul, hrow_fin]
          by_cases hdiag : Fin.last k = (⟨col.1 - 1, by omega⟩ : Fin (k + 1))
          · rw [← hdiag, Matrix.diagonal_apply_eq]; simp
          · rw [Matrix.diagonal_apply_ne _ hdiag]; simp [hdiag]
        · change -perturbBaseVec k a ⟨row.1, hrow⟩ = -1
          rw [hrow_fin, perturbBaseVec_last hk]
        · omega
      · have hrow : ¬ row.1 < k + 1 := by omega
        by_cases hr1 : row.1 = k + 1
        · simp [hr1]
        · have hrow_gt : row.1 = k + 2 := by omega
          have hne0 : row.1 ≠ 0 := by omega
          have hnotlt : ¬ row.1 < k := by omega
          simp only [hrow, ↓reduceDIte, hne0, ↓reduceIte, hnotlt, hrk, hr1]
          by_cases hc1 : col.1 = k + 1
          · have hcond : 0 < k + 1 ∧ k + 1 < k + 2 := by omega
            simp [hc1, hcond]
          · by_cases hcond : 0 < col.1 ∧ col.1 < k + 2
            · have hlt : col.1 - 1 < k := by omega
              simp [hc1, hcond, projWeight_zero_of_lt hlt]
            · rw [ite_eq_right (fun h ↦ absurd h hcond), ite_eq_right (fun h ↦ absurd h hc1)]

private noncomputable def perturbJacobianBaseInvCLM (k : ℕ) (a : ℂ) :
    (Fin (k + 3) → ℂ) →L[ℂ] (ℂ × (Fin (k + 1) → ℂ) × ℂ) where
  toFun y :=
    (y ⟨k, by omega⟩ - y 0 / a,
      (fun ℓ : Fin (k + 1) ↦
        if (ℓ : ℕ) = 0 then y ⟨k + 1, by omega⟩
        else if (ℓ : ℕ) = k then y ⟨k + 2, by omega⟩
        else -y ⟨ℓ.1, by omega⟩ / (ℓ.1 : ℂ)),
      -y 0 / a)
  map_add' x y := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change x ⟨k, _⟩ + y ⟨k, _⟩ - (x 0 + y 0) / a =
        (x ⟨k, _⟩ - x 0 / a) + (y ⟨k, _⟩ - y 0 / a); ring
    · ext ℓ
      change (if (ℓ : ℕ) = 0 then x ⟨k + 1, _⟩ + y ⟨k + 1, _⟩
        else if (ℓ : ℕ) = k then x ⟨k + 2, _⟩ + y ⟨k + 2, _⟩
        else -(x ⟨ℓ.1, _⟩ + y ⟨ℓ.1, _⟩) / (ℓ.1 : ℂ)) =
        (if (ℓ : ℕ) = 0 then x ⟨k + 1, _⟩
          else if (ℓ : ℕ) = k then x ⟨k + 2, _⟩
          else -x ⟨ℓ.1, _⟩ / (ℓ.1 : ℂ)) +
        (if (ℓ : ℕ) = 0 then y ⟨k + 1, _⟩
          else if (ℓ : ℕ) = k then y ⟨k + 2, _⟩
          else -y ⟨ℓ.1, _⟩ / (ℓ.1 : ℂ))
      split_ifs <;> ring
    · change -(x 0 + y 0) / a = -x 0 / a + -y 0 / a; ring
  map_smul' c x := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change c * x ⟨k, _⟩ - (c * x 0) / a = c * (x ⟨k, _⟩ - x 0 / a); ring
    · ext ℓ
      change (if (ℓ : ℕ) = 0 then c * x ⟨k + 1, _⟩
        else if (ℓ : ℕ) = k then c * x ⟨k + 2, _⟩
        else -(c * x ⟨ℓ.1, _⟩) / (ℓ.1 : ℂ)) =
        c * (if (ℓ : ℕ) = 0 then x ⟨k + 1, _⟩
          else if (ℓ : ℕ) = k then x ⟨k + 2, _⟩
          else -x ⟨ℓ.1, _⟩ / (ℓ.1 : ℂ))
      split_ifs <;> ring
    · change -(c * x 0) / a = c * (-x 0 / a); ring
  cont := by
    have hk_cont : Continuous (fun y : Fin (k + 3) → ℂ ↦ y ⟨k, by omega⟩) :=
      continuous_apply _
    have h0_cont : Continuous (fun y : Fin (k + 3) → ℂ ↦ y 0) :=
      continuous_apply _
    refine (hk_cont.sub (h0_cont.div_const a)).prodMk ?_
    refine (continuous_pi fun ℓ : Fin (k + 1) ↦ ?_).prodMk (h0_cont.neg.div_const a)
    by_cases h0 : (ℓ : ℕ) = 0
    · have hfn : (fun y : Fin (k + 3) → ℂ ↦
          if (ℓ : ℕ) = 0 then y ⟨k + 1, by omega⟩
          else if (ℓ : ℕ) = k then y ⟨k + 2, by omega⟩
          else -y ⟨ℓ.1, by omega⟩ / (ℓ.1 : ℂ)) =
          fun y : Fin (k + 3) → ℂ ↦ y ⟨k + 1, by omega⟩ := by
        ext y; simp [h0]
      rw [hfn]; exact continuous_apply _
    · by_cases hk : (ℓ : ℕ) = k
      · have hfn : (fun y : Fin (k + 3) → ℂ ↦
            if (ℓ : ℕ) = 0 then y ⟨k + 1, by omega⟩
            else if (ℓ : ℕ) = k then y ⟨k + 2, by omega⟩
            else -y ⟨ℓ.1, by omega⟩ / (ℓ.1 : ℂ)) =
            fun y : Fin (k + 3) → ℂ ↦ y ⟨k + 2, by omega⟩ := by
          ext y
          split_ifs
          rfl
        rw [hfn]; exact continuous_apply _
      · have hfn : (fun y : Fin (k + 3) → ℂ ↦
            if (ℓ : ℕ) = 0 then y ⟨k + 1, by omega⟩
            else if (ℓ : ℕ) = k then y ⟨k + 2, by omega⟩
            else -y ⟨ℓ.1, by omega⟩ / (ℓ.1 : ℂ)) =
            fun y : Fin (k + 3) → ℂ ↦ -y ⟨ℓ.1, by omega⟩ / (ℓ.1 : ℂ) := by
          ext y; simp [h0, hk]
        rw [hfn]
        have hℓ_cont : Continuous (fun y : Fin (k + 3) → ℂ ↦ y ⟨ℓ.1, by omega⟩) :=
          continuous_apply _
        exact hℓ_cont.neg.div_const (ℓ.1 : ℂ)

private lemma perturbJacobianBaseInvCLM_apply (k : ℕ) (a : ℂ) (y : Fin (k + 3) → ℂ) :
    perturbJacobianBaseInvCLM k a y =
      (y ⟨k, by omega⟩ - y 0 / a,
        (fun ℓ : Fin (k + 1) ↦
          if (ℓ : ℕ) = 0 then y ⟨k + 1, by omega⟩
          else if (ℓ : ℕ) = k then y ⟨k + 2, by omega⟩
          else -y ⟨ℓ.1, by omega⟩ / (ℓ.1 : ℂ)),
        -y 0 / a) := rfl

private lemma perturbJacobianCLM_base_apply {k : ℕ} (hk : 1 ≤ k) (a : ℂ)
    (dv : ℂ × (Fin (k + 1) → ℂ) × ℂ) (j : Fin (k + 3)) :
    perturbJacobianCLM k 0 (k, perturbBaseVec k a, k) dv j =
      if (j : ℕ) = 0 then -a * dv.2.2
      else if hlt : (j : ℕ) < k then -((j : ℕ) : ℂ) * dv.2.1 ⟨j.1, by omega⟩
      else if (j : ℕ) = k then dv.1 - dv.2.2
      else if (j : ℕ) = k + 1 then dv.2.1 0
      else dv.2.1 (Fin.last k) := by
  rw [perturbJacobianCLM_apply]
  have hsum_dv : (∑ ℓ : Fin (k + 1), projWeight k ℓ.1 0 * dv.2.1 ℓ) = dv.2.1 (Fin.last k) := by
    rw [Fintype.sum_eq_single (Fin.last k)]
    · simp
    · intro ℓ hℓ
      have hlt : ℓ.1 < k := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ ℓ.2) fun h ↦ hℓ (Fin.ext h)
      rw [projWeight_zero_of_lt hlt, zero_mul]
  by_cases hj : (j : ℕ) < k + 1
  · simp only [hj, ↓reduceDIte, sum_projWeight_zero_mul_baseVec hk, mul_one, hsum_dv,
      rescaledEig_zero]
    by_cases hj0 : (j : ℕ) = 0
    · have h0k : 0 < k := by omega
      have hfin0 : (⟨j.1, hj⟩ : Fin (k + 1)) = 0 := Fin.ext hj0
      rw [hfin0]
      simp [hj0, projWeight_zero_of_lt h0k]; ring
    · by_cases hjlt : (j : ℕ) < k
      · simp only [hj0, ↓reduceIte, hjlt, ↓reduceDIte, projWeight_zero_of_lt hjlt, mul_zero,
          zero_mul, add_zero, perturbBaseVec_apply, show j.1 ≠ k by omega, Nat.cast_sub hjlt.le]
        ring
      · have hjk : (j : ℕ) = k := by omega
        have hk0 : k ≠ 0 := by omega
        have hfink : (⟨j.1, hj⟩ : Fin (k + 1)) = Fin.last k := Fin.ext hjk
        rw [hfink]
        simp [hjk, hk0]
  · by_cases hj1 : (j : ℕ) = k + 1
    · simp [hj1]
    · have hj2 : (j : ℕ) = k + 2 := by omega
      have hne0 : (j : ℕ) ≠ 0 := by omega
      have hnotlt : ¬ (j : ℕ) < k := by omega
      have hnek : (j : ℕ) ≠ k := by omega
      simp [hj, hj1, hne0, hnotlt, hnek, hsum_dv]

private lemma isInvertible_perturbJacobianCLM_base {k : ℕ} {a : ℂ} (hk : 1 ≤ k) (ha : a ≠ 0) :
    (perturbJacobianCLM k 0 (k, perturbBaseVec k a, k)).IsInvertible := by
  refine ContinuousLinearMap.IsInvertible.of_inverse (g := perturbJacobianBaseInvCLM k a) ?_ ?_
  · ext y j
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      perturbJacobianCLM_base_apply hk, perturbJacobianBaseInvCLM_apply]
    by_cases hj0 : (j : ℕ) = 0
    · have hfin : j = 0 := Fin.ext hj0
      rw [hfin]; simp only [Fin.val_zero, ↓reduceIte]; field_simp [ha]
    · by_cases hjlt : (j : ℕ) < k
      · have hjk : j.1 ≠ k := by omega
        have hj_ne : (j.1 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hj0
        simp only [hj0, ↓reduceIte, hjlt, ↓reduceDIte, hjk]
        have hfin : (⟨j.1, by omega⟩ : Fin (k + 3)) = j := Fin.ext rfl
        rw [hfin]; field_simp [hj_ne]
      · by_cases hjk : (j : ℕ) = k
        · have hk0 : k ≠ 0 := by omega
          have hfin : j = ⟨k, by omega⟩ := Fin.ext hjk
          rw [hfin]; simp only [hk0, ↓reduceIte, lt_self_iff_false, ↓reduceDIte]
          ring
        · by_cases hj1 : (j : ℕ) = k + 1
          · have hfin : j = ⟨k + 1, by omega⟩ := Fin.ext hj1
            rw [hfin]; simp
          · have hj2 : (j : ℕ) = k + 2 := by omega
            have hfin : j = ⟨k + 2, by omega⟩ := Fin.ext hj2
            have hk0 : k ≠ 0 := by omega
            rw [hfin]; simp [hk0]
  · refine ContinuousLinearMap.ext fun dv ↦ Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
        perturbJacobianBaseInvCLM_apply, perturbJacobianCLM_base_apply hk]
      have hk0 : k ≠ 0 := by omega
      have hklt : ¬ k < k := by omega
      simp only [hk0, ↓reduceIte, hklt, ↓reduceDIte, Fin.val_zero]
      field_simp [ha]; ring
    · ext ℓ
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
        perturbJacobianBaseInvCLM_apply]
      by_cases h0 : (ℓ : ℕ) = 0
      · have hfin : ℓ = 0 := Fin.ext h0
        rw [hfin]; simp only [Fin.val_zero, ↓reduceIte, perturbJacobianCLM_base_apply hk]
        have h2 : ¬ k + 1 < k := by omega
        simp [h2]
      · by_cases hlk : (ℓ : ℕ) = k
        · have hk0 : k ≠ 0 := by omega
          have hfin : ℓ = Fin.last k := Fin.ext hlk
          rw [hfin]; simp only [Fin.val_last, hk0, ↓reduceIte, perturbJacobianCLM_base_apply hk]
          have h2 : ¬ k + 2 < k := by omega
          simp [h2]
        · have hlt : ℓ.1 < k := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ ℓ.2) hlk
          have hne : (ℓ.1 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr h0
          simp only [h0, ↓reduceIte, hlk, perturbJacobianCLM_base_apply hk, hlt, ↓reduceDIte]
          have hfin : (⟨ℓ.1, by omega⟩ : Fin (k + 1)) = ℓ := Fin.ext rfl
          rw [hfin]; field_simp [hne]
    · simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
        perturbJacobianBaseInvCLM_apply, perturbJacobianCLM_base_apply hk, Fin.val_zero, ↓reduceIte]
      field_simp [ha]

/-- For $1 \le k$ and $a \ne 0$, the Jacobian matrix at the base point is nonsingular
($\det \ne 0$). -/
theorem det_perturbJacobianMatrix_base_ne_zero {k : ℕ} {a : ℂ} (hk : 1 ≤ k) (ha : a ≠ 0) :
    (perturbJacobianMatrix k 0 (k, perturbBaseVec k a, k)).det ≠ 0 := by
  obtain ⟨e, he⟩ := isInvertible_perturbJacobianCLM_base hk ha
  let fLin := Matrix.toLin' (perturbJacobianMatrix k 0 (k, perturbBaseVec k a, k))
  let gLin := (perturbVarEquiv k).toLinearMap.comp e.symm.toLinearMap
  have hcomp : fLin.comp gLin = LinearMap.id := by
    ext j' i'
    have hy : perturbJacobianCLM k 0 (k, perturbBaseVec k a, k)
        (e.symm (Pi.single j' 1)) = Pi.single j' 1 := by
      rw [← he]; exact e.apply_symm_apply _
    exact congrFun hy i'
  have hmat : perturbJacobianMatrix k 0 (k, perturbBaseVec k a, k) * LinearMap.toMatrix' gLin =
      1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_one]
    exact hcomp
  have hdet := congrArg Matrix.det hmat
  rw [Matrix.det_mul, Matrix.det_one] at hdet
  exact left_ne_zero_of_mul_eq_one hdet

/-! ### Joint analyticity, analytic implicit branches, and real-valuedness -/

/-- Joint complex analyticity of `perturbSystem` at any $(\epsilon, v)$ with $1 \le k$ and
$\|\epsilon\|^2 < (2k - 1)^{-1}$. -/
theorem analyticAt_perturbSystem {k : ℕ} (hk : 1 ≤ k) (a : ℂ)
    {u : ℂ × (ℂ × (Fin (k + 1) → ℂ) × ℂ)} (hu : ‖u.1‖ ^ 2 < ((2 * k - 1 : ℕ) : ℝ)⁻¹) :
    AnalyticAt ℂ (fun p : ℂ × (ℂ × (Fin (k + 1) → ℂ) × ℂ) ↦ perturbSystem k a p.1 p.2) u := by
  let P := ℂ × (ℂ × (Fin (k + 1) → ℂ) × ℂ)
  have hEps : AnalyticAt ℂ (fun p : P ↦ p.1) u := analyticAt_fst
  have hEta : AnalyticAt ℂ (fun p : P ↦ p.2.1) u := analyticAt_fst.comp analyticAt_snd
  have hLam : AnalyticAt ℂ (fun p : P ↦ p.2.2.2) u :=
    analyticAt_snd.comp (analyticAt_snd.comp analyticAt_snd)
  have hXiVec : AnalyticAt ℂ (fun p : P ↦ p.2.2.1) u :=
    analyticAt_fst.comp (analyticAt_snd.comp analyticAt_snd)
  have hXi : ∀ ℓ : Fin (k + 1), AnalyticAt ℂ (fun p : P ↦ p.2.2.1 ℓ) u := fun ℓ ↦
    ((ContinuousLinearMap.proj (R := ℂ) ℓ).analyticAt (u.2.2.1)).comp
      (f := fun p : P ↦ p.2.2.1) (g := fun v : Fin (k + 1) → ℂ ↦ v ℓ) hXiVec
  have hP : ∀ ℓ : Fin (k + 1), AnalyticAt ℂ (fun p : P ↦ projWeight k ℓ.1 p.1) u := fun ℓ ↦
    (analyticAt_projWeight hk (Nat.le_of_lt_succ ℓ.2) hu).comp hEps
  have hSum : AnalyticAt ℂ
      (fun p : P ↦ ∑ ℓ : Fin (k + 1), projWeight k ℓ.1 p.1 * p.2.2.1 ℓ) u := by
    have hfinset : ∀ s : Finset (Fin (k + 1)),
        AnalyticAt ℂ (fun p : P ↦ ∑ ℓ ∈ s, projWeight k ℓ.1 p.1 * p.2.2.1 ℓ) u := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simpa using analyticAt_const
      | cons b t hb ih =>
        have hstep : (fun p : P ↦ ∑ ℓ ∈ Finset.cons b t hb, projWeight k ℓ.1 p.1 * p.2.2.1 ℓ) =
            fun p : P ↦ projWeight k b.1 p.1 * p.2.2.1 b +
              ∑ ℓ ∈ t, projWeight k ℓ.1 p.1 * p.2.2.1 ℓ := by
          ext p; exact Finset.sum_cons hb
        rw [hstep]
        exact ((hP b).mul (hXi b)).add ih
    exact hfinset Finset.univ
  refine AnalyticAt.pi fun j ↦ ?_
  by_cases hj : (j : ℕ) < k + 1
  · have hfn : (fun p : P ↦ perturbSystem k a p.1 p.2 j) =
        fun p : P ↦ rescaledEig k j.1 p.1 * p.2.2.1 ⟨j.1, hj⟩ +
          p.2.1 * projWeight k j.1 p.1 * (∑ ℓ : Fin (k + 1), projWeight k ℓ.1 p.1 * p.2.2.1 ℓ) -
          p.2.2.2 * p.2.2.1 ⟨j.1, hj⟩ := by
      ext p; simp [hj]
    rw [hfn]
    exact (((analyticAt_rescaledEig k j.1 u.1).comp hEps).mul (hXi ⟨j.1, hj⟩)).add
      ((hEta.mul (hP ⟨j.1, hj⟩)).mul hSum) |>.sub (hLam.mul (hXi ⟨j.1, hj⟩))
  · by_cases hj1 : (j : ℕ) = k + 1
    · have hjeq : j = ⟨k + 1, by omega⟩ := Fin.ext hj1
      rw [hjeq]
      have hfn : (fun p : P ↦ perturbSystem k a p.1 p.2 ⟨k + 1, by omega⟩) =
          fun p : P ↦ p.2.2.1 0 - a := by ext p; simp
      rw [hfn]; exact (hXi 0).sub analyticAt_const
    · have hj2 : (j : ℕ) = k + 2 := by omega
      have hjeq : j = ⟨k + 2, by omega⟩ := Fin.ext hj2
      rw [hjeq]
      have hfn : (fun p : P ↦ perturbSystem k a p.1 p.2 ⟨k + 2, by omega⟩) =
          fun p : P ↦ (∑ ℓ : Fin (k + 1), projWeight k ℓ.1 p.1 * p.2.2.1 ℓ) - 1 := by
        ext p; simp
      rw [hfn]; exact hSum.sub analyticAt_const

/-- For $1 \le k$, `perturbSystem` is complex analytic at the unperturbed base point. -/
theorem analyticAt_perturbSystem_base {k : ℕ} (hk : 1 ≤ k) (a : ℂ) :
    AnalyticAt ℂ (fun p : ℂ × (ℂ × (Fin (k + 1) → ℂ) × ℂ) ↦ perturbSystem k a p.1 p.2)
      ((0 : ℂ), ((k : ℂ), perturbBaseVec k a, (k : ℂ))) := by
  refine analyticAt_perturbSystem hk a ?_
  have hk' : (0 : ℝ) < ((2 * k - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < 2 * k - 1 by omega)
  simpa using inv_pos.mpr hk'

/-- For $1 \le k$ and $a \ne 0$, the partial Fréchet derivative of `perturbSystem` with respect to
$(\eta, \xi, \lambda)$ at $(0, (k, (a, 0, \dots, 0, 1)^{\mathsf{T}}, k))$ is invertible. -/
theorem isInvertible_partialFDeriv_perturbSystem {k : ℕ} {a : ℂ} (hk : 1 ≤ k) (ha : a ≠ 0) :
    (fderiv ℂ (fun p : ℂ × (ℂ × (Fin (k + 1) → ℂ) × ℂ) ↦ perturbSystem k a p.1 p.2)
      ((0 : ℂ), ((k : ℂ), perturbBaseVec k a, (k : ℂ))) ∘L
        .inr ℂ ℂ (ℂ × (Fin (k + 1) → ℂ) × ℂ)).IsInvertible := by
  let v₀ : ℂ × (Fin (k + 1) → ℂ) × ℂ := ((k : ℂ), perturbBaseVec k a, (k : ℂ))
  have hd : HasFDerivAt (perturbSystem k a 0)
      (fderiv ℂ (fun p : ℂ × (ℂ × (Fin (k + 1) → ℂ) × ℂ) ↦ perturbSystem k a p.1 p.2) (0, v₀) ∘L
        .inr ℂ ℂ (ℂ × (Fin (k + 1) → ℂ) × ℂ)) v₀ :=
    (analyticAt_perturbSystem_base hk a).differentiableAt.hasFDerivAt.comp v₀
      (hasFDerivAt_prodMk_right (0 : ℂ) v₀)
  have heq : (fderiv ℂ (fun p : ℂ × (ℂ × (Fin (k + 1) → ℂ) × ℂ) ↦ perturbSystem k a p.1 p.2)
      (0, v₀) ∘L .inr ℂ ℂ (ℂ × (Fin (k + 1) → ℂ) × ℂ)) =
      perturbJacobianCLM k 0 v₀ :=
    hd.unique (hasFDerivAt_perturbSystem k a 0 v₀)
  rw [heq]; exact isInvertible_perturbJacobianCLM_base hk ha

/-- Combined analytic implicit solution $(\eta(\epsilon), \xi(\epsilon), \lambda(\epsilon))$
near $\epsilon = 0$. -/
noncomputable def perturbBranch (k : ℕ) (a : ℂ) (ε : ℂ) :
    ℂ × (Fin (k + 1) → ℂ) × ℂ :=
  if hk : 1 ≤ k then
    if ha : a ≠ 0 then
      HasStrictFDerivAt.implicitFunctionOfProdDomain
        (f := fun p : ℂ × (ℂ × (Fin (k + 1) → ℂ) × ℂ) ↦ perturbSystem k a p.1 p.2)
        (analyticAt_perturbSystem_base hk a).hasStrictFDerivAt
        (isInvertible_partialFDeriv_perturbSystem hk ha) ε
    else ((k : ℂ), perturbBaseVec k a, (k : ℂ))
  else ((k : ℂ), perturbBaseVec k a, (k : ℂ))

theorem perturbBranch_def (k : ℕ) (a : ℂ) (ε : ℂ) :
    perturbBranch k a ε =
      if hk : 1 ≤ k then
        if ha : a ≠ 0 then
          HasStrictFDerivAt.implicitFunctionOfProdDomain
            (f := fun p : ℂ × (ℂ × (Fin (k + 1) → ℂ) × ℂ) ↦ perturbSystem k a p.1 p.2)
            (analyticAt_perturbSystem_base hk a).hasStrictFDerivAt
            (isInvertible_partialFDeriv_perturbSystem hk ha) ε
        else ((k : ℂ), perturbBaseVec k a, (k : ℂ))
      else ((k : ℂ), perturbBaseVec k a, (k : ℂ)) := rfl

/-- Analytic implicit coupling branch $\eta(\epsilon)$ near $\epsilon = 0$. -/
noncomputable def etaBranch (k : ℕ) (a : ℂ) (ε : ℂ) : ℂ := (perturbBranch k a ε).1

theorem etaBranch_def (k : ℕ) (a : ℂ) (ε : ℂ) : etaBranch k a ε = (perturbBranch k a ε).1 := rfl

/-- Analytic implicit eigenvector branch $\xi(\epsilon)$ near $\epsilon = 0$. -/
noncomputable def xiBranch (k : ℕ) (a : ℂ) (ε : ℂ) : Fin (k + 1) → ℂ := (perturbBranch k a ε).2.1

theorem xiBranch_def (k : ℕ) (a : ℂ) (ε : ℂ) : xiBranch k a ε = (perturbBranch k a ε).2.1 := rfl

/-- Analytic implicit eigenvalue branch $\lambda(\epsilon)$ near $\epsilon = 0$. -/
noncomputable def lambdaBranch (k : ℕ) (a : ℂ) (ε : ℂ) : ℂ := (perturbBranch k a ε).2.2

theorem lambdaBranch_def (k : ℕ) (a : ℂ) (ε : ℂ) :
    lambdaBranch k a ε = (perturbBranch k a ε).2.2 := rfl

/-- For $1 \le k$ and $a \ne 0$, the combined implicit branch `perturbBranch` is analytic at $0$. -/
theorem analyticAt_perturbBranch {k : ℕ} {a : ℂ} (hk : 1 ≤ k) (ha : a ≠ 0) :
    AnalyticAt ℂ (perturbBranch k a) 0 := by
  have hfn : perturbBranch k a =
      HasStrictFDerivAt.implicitFunctionOfProdDomain
        (f := fun p : ℂ × (ℂ × (Fin (k + 1) → ℂ) × ℂ) ↦ perturbSystem k a p.1 p.2)
        (analyticAt_perturbSystem_base hk a).hasStrictFDerivAt
        (isInvertible_partialFDeriv_perturbSystem hk ha) := by
    funext ε; simp [perturbBranch, hk, ha]
  rw [hfn]
  exact HasStrictFDerivAt.analyticAt_implicitFunctionOfProdDomain
    (analyticAt_perturbSystem_base hk a).hasStrictFDerivAt
    (isInvertible_partialFDeriv_perturbSystem hk ha) (analyticAt_perturbSystem_base hk a)

/-- For $1 \le k$ and $a \ne 0$, the implicit branch $\eta(\epsilon)$ is analytic at $0$. -/
theorem analyticAt_etaBranch {k : ℕ} {a : ℂ} (hk : 1 ≤ k) (ha : a ≠ 0) :
    AnalyticAt ℂ (etaBranch k a) 0 :=
  analyticAt_fst.comp (analyticAt_perturbBranch hk ha)

/-- For $1 \le k$, $a \ne 0$, and every $\ell$, $\xi_\ell(\epsilon)$ is analytic at $0$. -/
theorem analyticAt_xiBranch {k : ℕ} {a : ℂ} (hk : 1 ≤ k) (ha : a ≠ 0) (ℓ : Fin (k + 1)) :
    AnalyticAt ℂ (fun ε ↦ xiBranch k a ε ℓ) 0 := by
  have hvec : AnalyticAt ℂ (xiBranch k a) 0 :=
    analyticAt_fst.comp (analyticAt_snd.comp (analyticAt_perturbBranch hk ha))
  exact ((ContinuousLinearMap.proj (R := ℂ) ℓ).analyticAt (xiBranch k a 0)).comp
    (f := xiBranch k a) (g := fun v : Fin (k + 1) → ℂ ↦ v ℓ) hvec

/-- For $1 \le k$ and $a \ne 0$, $\lambda(\epsilon)$ is analytic at $0$. -/
theorem analyticAt_lambdaBranch {k : ℕ} {a : ℂ} (hk : 1 ≤ k) (ha : a ≠ 0) :
    AnalyticAt ℂ (lambdaBranch k a) 0 :=
  analyticAt_snd.comp (analyticAt_snd.comp (analyticAt_perturbBranch hk ha))

@[simp]
theorem perturbBranch_zero (k : ℕ) (a : ℂ) :
    perturbBranch k a 0 = ((k : ℂ), perturbBaseVec k a, (k : ℂ)) := by
  by_cases hk : 1 ≤ k
  · by_cases ha : a ≠ 0
    · have htend := HasStrictFDerivAt.tendsto_implicitFunctionOfProdDomain
        (f := fun p : ℂ × (ℂ × (Fin (k + 1) → ℂ) × ℂ) ↦ perturbSystem k a p.1 p.2)
        (analyticAt_perturbSystem_base hk a).hasStrictFDerivAt
        (isInvertible_partialFDeriv_perturbSystem hk ha)
      have h := eq_of_tendsto_nhds htend
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · simpa [perturbBranch, hk, ha] using congrArg Prod.fst h
      · simpa [perturbBranch, hk, ha] using congrArg (fun p ↦ p.2.1) h
      · simpa [perturbBranch, hk, ha] using congrArg (fun p ↦ p.2.2) h
    · simp [perturbBranch, hk, ha]
  · simp [perturbBranch, hk]

@[simp]
theorem etaBranch_zero (k : ℕ) (a : ℂ) : etaBranch k a 0 = (k : ℂ) := by simp [etaBranch]

@[simp]
theorem xiBranch_zero (k : ℕ) (a : ℂ) : xiBranch k a 0 = perturbBaseVec k a := by simp [xiBranch]

@[simp]
theorem lambdaBranch_zero (k : ℕ) (a : ℂ) : lambdaBranch k a 0 = (k : ℂ) := by
  simp [lambdaBranch]

/-- Local zero-set equivalence from the analytic implicit function theorem. -/
theorem eventually_perturbSystem_eq_zero_iff {k : ℕ} {a : ℂ} (hk : 1 ≤ k) (ha : a ≠ 0) :
    ∀ᶠ p : ℂ × (ℂ × (Fin (k + 1) → ℂ) × ℂ) in
      𝓝 ((0 : ℂ), ((k : ℂ), perturbBaseVec k a, (k : ℂ))),
      perturbSystem k a p.1 p.2 = 0 ↔
        p.2 = (etaBranch k a p.1, xiBranch k a p.1, lambdaBranch k a p.1) := by
  have hiff :=
    (AnalyticAt.hasStrictFDerivAt
      (analyticAt_perturbSystem_base hk a)).eventually_apply_eq_iff_implicitFunctionOfProdDomain
      (isInvertible_partialFDeriv_perturbSystem hk ha)
  filter_upwards [hiff] with p hp
  rw [perturbSystem_base_eq_zero hk a] at hp
  have hbr : (etaBranch k a p.1, xiBranch k a p.1, lambdaBranch k a p.1) =
      (AnalyticAt.hasStrictFDerivAt
        (analyticAt_perturbSystem_base hk a)).implicitFunctionOfProdDomain
        (isInvertible_partialFDeriv_perturbSystem hk ha) p.1 := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
      simp [etaBranch, xiBranch, lambdaBranch, perturbBranch, hk, ha]
  rw [hbr]
  exact hp.trans eq_comm

/-- Near $\epsilon = 0$, the implicit branches solve `perturbSystem k a ε (...) = 0`. -/
theorem eventually_perturbSystem_branch_eq_zero {k : ℕ} {a : ℂ} (hk : 1 ≤ k) (ha : a ≠ 0) :
    ∀ᶠ ε : ℂ in 𝓝 0,
      perturbSystem k a ε (etaBranch k a ε, xiBranch k a ε, lambdaBranch k a ε) = 0 := by
  have hev :=
    (AnalyticAt.hasStrictFDerivAt
      (analyticAt_perturbSystem_base hk a)).eventually_apply_implicitFunctionOfProdDomain
      (isInvertible_partialFDeriv_perturbSystem hk ha)
  filter_upwards [hev] with ε hε
  rw [perturbSystem_base_eq_zero hk a] at hε
  have hbr : (etaBranch k a ε, xiBranch k a ε, lambdaBranch k a ε) =
      (AnalyticAt.hasStrictFDerivAt
        (analyticAt_perturbSystem_base hk a)).implicitFunctionOfProdDomain
        (isInvertible_partialFDeriv_perturbSystem hk ha) ε := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
      simp [etaBranch, xiBranch, lambdaBranch, perturbBranch, hk, ha]
  rwa [hbr]

/-- First coordinate normalization $\xi_0(\epsilon) = a$ near $\epsilon = 0$. -/
theorem eventually_xiBranch_zero {k : ℕ} {a : ℂ} (hk : 1 ≤ k) (ha : a ≠ 0) :
    ∀ᶠ ε : ℂ in 𝓝 0, xiBranch k a ε 0 = a := by
  filter_upwards [eventually_perturbSystem_branch_eq_zero hk ha] with ε hε
  have h1 := congrFun hε ⟨k + 1, by omega⟩
  simpa [sub_eq_zero] using h1

/-- Projection normalization $\sum_{\ell=0}^k p_\ell(\epsilon)\xi_\ell(\epsilon) = 1$ and
eigenvector identity $(-\eta(\epsilon) H)\xi(\epsilon) = \lambda(\epsilon)\xi(\epsilon)$. -/
theorem eventually_sum_projWeight_mul_xiBranch_and_eigenvector {k : ℕ} {a : ℂ}
    (hk : 1 ≤ k) (ha : a ≠ 0) :
    ∀ᶠ ε : ℂ in 𝓝 0,
      (∑ ℓ : Fin (k + 1), projWeight k ℓ.1 ε * xiBranch k a ε ℓ = 1) ∧
        negEtaRedHamiltonian k ε (etaBranch k a ε) *ᵥ xiBranch k a ε =
          lambdaBranch k a ε • xiBranch k a ε := by
  filter_upwards [eventually_perturbSystem_branch_eq_zero hk ha] with ε hε
  refine ⟨?_, ?_⟩
  · have h2 := congrFun hε ⟨k + 2, by omega⟩
    simpa [sub_eq_zero] using h2
  · exact (perturbSystem_zero_iff_eigenvector k a ε (etaBranch k a ε) (xiBranch k a ε)
      (lambdaBranch k a ε)).mp fun j ↦ congrFun hε ⟨j.1, by omega⟩

/-- Componentwise eigenvalue system
$\lambda(\epsilon)\xi_\ell(\epsilon) = r_\ell(\epsilon)\xi_\ell(\epsilon) +
\eta(\epsilon)p_\ell(\epsilon)$ near $\epsilon = 0$. -/
theorem eventually_lambdaBranch_mul_xiBranch {k : ℕ} {a : ℂ} (hk : 1 ≤ k) (ha : a ≠ 0) :
    ∀ᶠ ε : ℂ in 𝓝 0, ∀ ℓ : Fin (k + 1),
      lambdaBranch k a ε * xiBranch k a ε ℓ =
        rescaledEig k ℓ.1 ε * xiBranch k a ε ℓ + etaBranch k a ε * projWeight k ℓ.1 ε := by
  filter_upwards [eventually_perturbSystem_branch_eq_zero hk ha,
    eventually_sum_projWeight_mul_xiBranch_and_eigenvector hk ha] with ε hε hnorm ℓ
  have hrow := congrFun hε ⟨ℓ.1, by omega⟩
  rw [perturbSystem_apply_of_lt _ _ _ _ ℓ.2, Pi.zero_apply, hnorm.1, mul_one, sub_eq_zero] at hrow
  exact hrow.symm

/-! ### Real-valuedness for real $a \ne 0$ and real implicit branches -/

private def conjPerturbVar {k : ℕ} (v : ℂ × (Fin (k + 1) → ℂ) × ℂ) :
    ℂ × (Fin (k + 1) → ℂ) × ℂ :=
  (starRingEnd ℂ v.1, (fun ℓ ↦ starRingEnd ℂ (v.2.1 ℓ)), starRingEnd ℂ v.2.2)

private lemma continuous_conjPerturbVar (k : ℕ) :
    Continuous (conjPerturbVar (k := k)) :=
  (Complex.continuous_conj.comp continuous_fst).prodMk
    ((continuous_pi fun ℓ ↦ Complex.continuous_conj.comp
      ((continuous_apply ℓ).comp (continuous_fst.comp continuous_snd))).prodMk
      (Complex.continuous_conj.comp (continuous_snd.comp continuous_snd)))

private lemma perturbSystem_conj {k : ℕ} (hk : 1 ≤ k) (a : ℂ) {ε : ℂ}
    (hε : ‖ε‖ ^ 2 < ((2 * k - 1 : ℕ) : ℝ)⁻¹) (v : ℂ × (Fin (k + 1) → ℂ) × ℂ) (j : Fin (k + 3)) :
    perturbSystem k (starRingEnd ℂ a) (starRingEnd ℂ ε) (conjPerturbVar v) j =
      starRingEnd ℂ (perturbSystem k a ε v j) := by
  by_cases hj : (j : ℕ) < k + 1
  · simp only [hj, perturbSystem_apply_of_lt, conjPerturbVar, map_sub, map_add, map_mul, map_sum,
      rescaledEig_conj]
    rw [projWeight_conj hk (Nat.le_of_lt_succ hj) hε]
    congr 2; congr 1
    exact Finset.sum_congr rfl fun ℓ _ ↦ by rw [projWeight_conj hk (Nat.le_of_lt_succ ℓ.2) hε]
  · by_cases hj1 : (j : ℕ) = k + 1
    · have hjeq : j = ⟨k + 1, by omega⟩ := Fin.ext hj1
      rw [hjeq]; simp [conjPerturbVar]
    · have hj2 : (j : ℕ) = k + 2 := by omega
      have hjeq : j = ⟨k + 2, by omega⟩ := Fin.ext hj2
      rw [hjeq]
      simp only [perturbSystem_apply_add_two, conjPerturbVar, map_sub, map_one, map_sum, map_mul]
      congr 1
      exact Finset.sum_congr rfl fun ℓ _ ↦ by rw [projWeight_conj hk (Nat.le_of_lt_succ ℓ.2) hε]

/-- When $a \in \mathbb{R} \setminus \{0\}$ and $1 \le k$, the complex branches are real-valued
for real $\epsilon$ near $0$. -/
theorem eventually_im_branches_eq_zero {k : ℕ} {a : ℝ} (hk : 1 ≤ k) (ha : a ≠ 0) :
    ∀ᶠ ε : ℝ in 𝓝 0,
      (etaBranch k (a : ℂ) (ε : ℂ)).im = 0 ∧
        (∀ ℓ : Fin (k + 1), (xiBranch k (a : ℂ) (ε : ℂ) ℓ).im = 0) ∧
        (lambdaBranch k (a : ℂ) (ε : ℂ)).im = 0 := by
  have hac : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  let u₀ : ℂ × (ℂ × (Fin (k + 1) → ℂ) × ℂ) :=
    ((0 : ℂ), ((k : ℂ), perturbBaseVec k (a : ℂ), (k : ℂ)))
  let φ : ℝ → ℂ × (ℂ × (Fin (k + 1) → ℂ) × ℂ) :=
    fun ε ↦ ((ε : ℂ), conjPerturbVar (perturbBranch k (a : ℂ) (ε : ℂ)))
  have hofR : ContinuousAt (Complex.ofReal : ℝ → ℂ) 0 :=
    Complex.continuous_ofReal.continuousAt
  have hofRTend : Tendsto (Complex.ofReal : ℝ → ℂ) (𝓝 (0 : ℝ)) (𝓝 (0 : ℂ)) := by
    simpa only [Complex.ofReal_zero] using hofR.tendsto
  have hφ_cont : ContinuousAt φ 0 := by
    refine hofR.prodMk ?_
    have hcomp : ContinuousAt (fun ε : ℝ ↦ perturbBranch k (a : ℂ) (ε : ℂ)) 0 :=
      (analyticAt_perturbBranch hk hac).continuousAt.comp_of_eq hofRTend rfl
    exact (continuous_conjPerturbVar k).continuousAt.comp hcomp
  have hφ0 : φ 0 = u₀ := by
    refine Prod.ext (by simp [φ, u₀]) (Prod.ext (by simp [φ, u₀, conjPerturbVar]) (Prod.ext ?_ ?_))
    · ext ℓ
      simp only [φ, u₀, Complex.ofReal_zero, perturbBranch_zero, conjPerturbVar,
        perturbBaseVec_apply]
      split_ifs <;> simp
    · simp [φ, u₀, conjPerturbVar]
  have hdisk : ∀ᶠ ε : ℝ in 𝓝 0, ‖(ε : ℂ)‖ ^ 2 < ((2 * k - 1 : ℕ) : ℝ)⁻¹ := by
    have hk' : (0 : ℝ) < ((2 * k - 1 : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < 2 * k - 1 by omega)
    have hcont : Continuous (fun ε : ℝ ↦ ‖(ε : ℂ)‖ ^ 2) := by fun_prop
    exact hcont.continuousAt.eventually (gt_mem_nhds (by simpa using inv_pos.mpr hk'))
  have hev0 : ∀ᶠ ε : ℝ in 𝓝 0,
      perturbSystem k (a : ℂ) (ε : ℂ)
        (etaBranch k (a : ℂ) (ε : ℂ), xiBranch k (a : ℂ) (ε : ℂ),
          lambdaBranch k (a : ℂ) (ε : ℂ)) = 0 :=
    hofRTend.eventually (eventually_perturbSystem_branch_eq_zero hk hac)
  have huniq : ∀ᶠ ε : ℝ in 𝓝 0,
      perturbSystem k (a : ℂ) (φ ε).1 (φ ε).2 = 0 ↔
        (φ ε).2 = (etaBranch k (a : ℂ) (φ ε).1, xiBranch k (a : ℂ) (φ ε).1,
          lambdaBranch k (a : ℂ) (φ ε).1) :=
    (hφ0 ▸ hφ_cont.tendsto).eventually (eventually_perturbSystem_eq_zero_iff hk hac)
  filter_upwards [hdisk, hev0, huniq] with ε hε_disk hε_zero hε_uniq
  have hconj_zero : perturbSystem k (a : ℂ) (ε : ℂ)
      (conjPerturbVar (perturbBranch k (a : ℂ) (ε : ℂ))) = 0 := by
    ext j
    have hbr : perturbBranch k (a : ℂ) (ε : ℂ) =
        (etaBranch k (a : ℂ) (ε : ℂ), xiBranch k (a : ℂ) (ε : ℂ),
          lambdaBranch k (a : ℂ) (ε : ℂ)) := rfl
    have h1 := perturbSystem_conj hk (a : ℂ) hε_disk (perturbBranch k (a : ℂ) (ε : ℂ)) j
    simp only [Complex.conj_ofReal] at h1
    rw [h1, hbr, congrFun hε_zero j, Pi.zero_apply, map_zero]
  have heq := hε_uniq.mp hconj_zero
  simp only [φ, conjPerturbVar, etaBranch, xiBranch, lambdaBranch, Prod.mk.injEq] at heq
  exact ⟨Complex.conj_eq_iff_im.mp heq.1,
    fun ℓ ↦ Complex.conj_eq_iff_im.mp (congrFun heq.2.1 ℓ),
    Complex.conj_eq_iff_im.mp heq.2.2⟩

/-- Real implicit coupling branch $\eta(\epsilon) \in \mathbb{R}$. -/
noncomputable def etaRealBranch (k : ℕ) (a : ℝ) (ε : ℝ) : ℝ :=
  (etaBranch k (a : ℂ) (ε : ℂ)).re

theorem etaRealBranch_def (k : ℕ) (a : ℝ) (ε : ℝ) :
    etaRealBranch k a ε = (etaBranch k (a : ℂ) (ε : ℂ)).re := rfl

/-- Real implicit eigenvector branch $\xi_\ell(\epsilon) \in \mathbb{R}$. -/
noncomputable def xiRealBranch (k : ℕ) (a : ℝ) (ε : ℝ) (ℓ : Fin (k + 1)) : ℝ :=
  (xiBranch k (a : ℂ) (ε : ℂ) ℓ).re

theorem xiRealBranch_def (k : ℕ) (a : ℝ) (ε : ℝ) (ℓ : Fin (k + 1)) :
    xiRealBranch k a ε ℓ = (xiBranch k (a : ℂ) (ε : ℂ) ℓ).re := rfl

/-- Real implicit eigenvalue branch $\lambda(\epsilon) \in \mathbb{R}$. -/
noncomputable def lambdaRealBranch (k : ℕ) (a : ℝ) (ε : ℝ) : ℝ :=
  (lambdaBranch k (a : ℂ) (ε : ℂ)).re

theorem lambdaRealBranch_def (k : ℕ) (a : ℝ) (ε : ℝ) :
    lambdaRealBranch k a ε = (lambdaBranch k (a : ℂ) (ε : ℂ)).re := rfl

@[simp]
theorem etaRealBranch_zero (k : ℕ) (a : ℝ) : etaRealBranch k a 0 = (k : ℝ) := by
  simp [etaRealBranch]

@[simp]
theorem xiRealBranch_zero (k : ℕ) (a : ℝ) : xiRealBranch k a 0 = perturbBaseVecReal k a := by
  ext ℓ
  simp only [xiRealBranch, Complex.ofReal_zero, xiBranch_zero, perturbBaseVec_apply,
    perturbBaseVecReal]
  split_ifs <;> simp

@[simp]
theorem lambdaRealBranch_zero (k : ℕ) (a : ℝ) : lambdaRealBranch k a 0 = (k : ℝ) := by
  simp [lambdaRealBranch]

/-- Real analyticity of `etaRealBranch` at $0$ for $1 \le k$ and $a \ne 0$. -/
theorem analyticAt_etaRealBranch {k : ℕ} {a : ℝ} (hk : 1 ≤ k) (ha : a ≠ 0) :
    AnalyticAt ℝ (etaRealBranch k a) 0 := by
  have h1 : AnalyticAt ℝ (fun ε : ℝ ↦ etaBranch k (a : ℂ) (Complex.ofRealCLM ε)) 0 :=
    ((analyticAt_etaBranch hk (Complex.ofReal_ne_zero.mpr ha)).restrictScalars
      (𝕜 := ℝ)).comp_of_eq (Complex.ofRealCLM.analyticAt 0) (by simp)
  exact (Complex.reCLM.analyticAt _).comp h1

/-- Real analyticity of `xiRealBranch` at $0$ for $1 \le k$ and $a \ne 0$. -/
theorem analyticAt_xiRealBranch {k : ℕ} {a : ℝ} (hk : 1 ≤ k) (ha : a ≠ 0) (ℓ : Fin (k + 1)) :
    AnalyticAt ℝ (fun ε ↦ xiRealBranch k a ε ℓ) 0 := by
  have h1 : AnalyticAt ℝ (fun ε : ℝ ↦ xiBranch k (a : ℂ) (Complex.ofRealCLM ε) ℓ) 0 :=
    (((analyticAt_xiBranch hk (Complex.ofReal_ne_zero.mpr ha) ℓ).restrictScalars
      (𝕜 := ℝ)).comp_of_eq (Complex.ofRealCLM.analyticAt 0) (by simp))
  exact (Complex.reCLM.analyticAt _).comp h1

/-- Real analyticity of `lambdaRealBranch` at $0$ for $1 \le k$ and $a \ne 0$. -/
theorem analyticAt_lambdaRealBranch {k : ℕ} {a : ℝ} (hk : 1 ≤ k) (ha : a ≠ 0) :
    AnalyticAt ℝ (lambdaRealBranch k a) 0 := by
  have h1 : AnalyticAt ℝ (fun ε : ℝ ↦ lambdaBranch k (a : ℂ) (Complex.ofRealCLM ε)) 0 :=
    ((analyticAt_lambdaBranch hk (Complex.ofReal_ne_zero.mpr ha)).restrictScalars
      (𝕜 := ℝ)).comp_of_eq (Complex.ofRealCLM.analyticAt 0) (by simp)
  exact (Complex.reCLM.analyticAt _).comp h1

/-- Near $0 \in \mathbb{R}$, `etaRealBranch` casts to `etaBranch`. -/
theorem eventually_ofReal_etaRealBranch {k : ℕ} {a : ℝ} (hk : 1 ≤ k) (ha : a ≠ 0) :
    ∀ᶠ ε : ℝ in 𝓝 0, ((etaRealBranch k a ε : ℝ) : ℂ) = etaBranch k (a : ℂ) (ε : ℂ) := by
  filter_upwards [eventually_im_branches_eq_zero hk ha] with ε hε
  simpa [etaRealBranch, hε.1] using Complex.re_add_im (etaBranch k (a : ℂ) (ε : ℂ))

/-- Near $0 \in \mathbb{R}$, `xiRealBranch` casts componentwise to `xiBranch`. -/
theorem eventually_ofReal_xiRealBranch {k : ℕ} {a : ℝ} (hk : 1 ≤ k) (ha : a ≠ 0) :
    ∀ᶠ ε : ℝ in 𝓝 0, ∀ ℓ : Fin (k + 1),
      ((xiRealBranch k a ε ℓ : ℝ) : ℂ) = xiBranch k (a : ℂ) (ε : ℂ) ℓ := by
  filter_upwards [eventually_im_branches_eq_zero hk ha] with ε hε ℓ
  simpa [xiRealBranch, hε.2.1 ℓ] using Complex.re_add_im (xiBranch k (a : ℂ) (ε : ℂ) ℓ)

/-- Near $0 \in \mathbb{R}$, `lambdaRealBranch` casts to `lambdaBranch`. -/
theorem eventually_ofReal_lambdaRealBranch {k : ℕ} {a : ℝ} (hk : 1 ≤ k) (ha : a ≠ 0) :
    ∀ᶠ ε : ℝ in 𝓝 0, ((lambdaRealBranch k a ε : ℝ) : ℂ) = lambdaBranch k (a : ℂ) (ε : ℂ) := by
  filter_upwards [eventually_im_branches_eq_zero hk ha] with ε hε
  simpa [lambdaRealBranch, hε.2.2] using Complex.re_add_im (lambdaBranch k (a : ℂ) (ε : ℂ))

/-- Real eigenvector identity $(-\eta(\epsilon) H)\xi(\epsilon) = \lambda(\epsilon)\xi(\epsilon)$
for real $\epsilon$ near $0$. -/
theorem eventually_negEtaRedHamiltonianReal_mulVec_xiRealBranch {k : ℕ} {a : ℝ}
    (hk : 1 ≤ k) (ha : a ≠ 0) :
    ∀ᶠ ε : ℝ in 𝓝 0,
      negEtaRedHamiltonianReal k ε (etaRealBranch k a ε) *ᵥ xiRealBranch k a ε =
        lambdaRealBranch k a ε • xiRealBranch k a ε := by
  have hac : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  have hdisk : ∀ᶠ ε : ℝ in 𝓝 0, ε ^ 2 < ((2 * k - 1 : ℕ) : ℝ)⁻¹ := by
    have hk' : (0 : ℝ) < ((2 * k - 1 : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < 2 * k - 1 by omega)
    have hcont : Continuous (fun ε : ℝ ↦ ε ^ 2) := by fun_prop
    exact hcont.continuousAt.eventually (gt_mem_nhds (by simpa using inv_pos.mpr hk'))
  have hofRTend : Tendsto (Complex.ofReal : ℝ → ℂ) (𝓝 (0 : ℝ)) (𝓝 (0 : ℂ)) := by
    have h := Complex.continuous_ofReal.continuousAt (x := (0 : ℝ))
    simpa only [Complex.ofReal_zero] using h.tendsto
  have heig := hofRTend.eventually (eventually_sum_projWeight_mul_xiBranch_and_eigenvector hk hac)
  filter_upwards [hdisk, heig, eventually_ofReal_etaRealBranch hk ha,
    eventually_ofReal_xiRealBranch hk ha, eventually_ofReal_lambdaRealBranch hk ha] with
    ε hε_disk hε_eig h_eta h_xi h_lam
  ext j; refine Complex.ofReal_inj.mp ?_
  have hj := congrFun hε_eig.2 j
  have hmat := map_ofReal_negEtaRedHamiltonianReal hk hε_disk (etaRealBranch k a ε)
  rw [h_eta] at hmat
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Complex.ofReal_sum,
    Complex.ofReal_mul] at hj ⊢
  rw [← h_lam, ← h_xi j] at hj; rw [← hj]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  have hij : ((negEtaRedHamiltonianReal k ε (etaRealBranch k a ε) j ℓ : ℝ) : ℂ) =
      negEtaRedHamiltonian k (ε : ℂ) (etaBranch k (a : ℂ) (ε : ℂ)) j ℓ := by
    rw [← hmat, Matrix.map_apply]
  rw [hij, h_xi ℓ]

end Papers.arxiv_2108_01992

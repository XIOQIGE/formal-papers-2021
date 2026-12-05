module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alireza Javani, Marwen Zorgui, Zhiying
   Wang, "Age of Information for Multiple-Source Multiple-Server Networks", arXiv:2106.07247
   (v1), https://arxiv.org/abs/2106.07247. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import «Papers».arxiv_2106_07247.HeterogeneousAlgorithms
public import «Papers».arxiv_2106_07247.HeterogeneousThreeServers
import Mathlib.Tactic

/-!
# Three-Server Submatrix, Elimination, and Trajectory Bridges

This module connects the explicit `n = 3` heterogeneous server linear systems, forward-elimination
matrices (`T_0, T_1'', T_1, R_1, T_2'', T_2, R_2`), grouped variables, and closed-form solution of
`Papers.arxiv_2106_07247.HeterogeneousThreeServers` to the general `n`-server permutation, matrix
reduction, recursive solver, and Stochastic Hybrid System (SHS) framework of Alireza Javani, Marwen
Zorgui, and Zhiying Wang, *Age of Information for Multiple-Source Multiple-Server Networks*
(`arXiv:2106.07247v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2106_07247.heteroThreePerm1`..`heteroThreePerm6`, `heteroThreePermEquiv`,
  `heteroThreeOddPerm`, `heteroThreeEvenPerm`, and `heteroStationaryDist_three`.
* `Papers.arxiv_2106_07247.toThreeServerState`, `fromThreeServerState`,
  `shsAverageAoI_eq_threeServer_sum`, `isHeteroGeneralEqSolution_three_iff`, and
  `isHeteroThreeServerSHSSolution_iff_mulVec_heteroMatrixT`.
* `Papers.arxiv_2106_07247.heteroThreeServerMatrixRank3_13_eq_submatrix_heteroLevelMatrix`,
  `heteroThreeServerMatrixT0_eq_submatrix`, `heteroThreeServerMatrixT1_eq_submatrix`,
  `heteroThreeServerMatrixR1_eq_submatrix`, `heteroThreeServerMatrixT1pp_eq_submatrix`,
  `heteroThreeServerScalarT2_eq_heteroMatrixTj`, `heteroThreeServerMatrixT2pp_eq_submatrix`,
  `heteroThreeServerMatrixR2_eq_submatrix`, `heteroStageVec_three_one`, and
  `heteroStageVec_three_two`.
* `Papers.arxiv_2106_07247.heteroGeneral_three_servers_unique`, `heteroAlg2Solution_three_eq`,
  `exists_isYatesSolution_heteroSHS_three`, `heteroSHS_three_servers_aoi_eq`, and
  `heteroThreeServer_trajectory_average_aoi_eq`.

## Source correspondence

* Section IV-C (`\label{alg:heter_overall}`, Theorem 4 `\label{thm:heter_AoI}`,
  lines 1379-1561 of `main.tex`) and Section IV-D, Example 3, Equations (51)-(62)
  (`\label{e_2_again}`, lines 1709-1960 of `main.tex`).

## Formalization Notes

None.
-/

public section

open scoped BigOperators
open Filter Topology

namespace Papers.arxiv_2106_07247

private theorem vec3_eval {α : Type*} (a₀ a₁ a₂ : α) :
    (![a₀, a₁, a₂] : Fin 3 → α) 0 = a₀ ∧ (![a₀, a₁, a₂] : Fin 3 → α) 1 = a₁ ∧
    (![a₀, a₁, a₂] : Fin 3 → α) 2 = a₂ := ⟨rfl, rfl, rfl⟩

private theorem vec6_eval {α : Type*} (a₀ a₁ a₂ a₃ a₄ a₅ : α) :
    (![a₀, a₁, a₂, a₃, a₄, a₅] : Fin 6 → α) 0 = a₀ ∧
    (![a₀, a₁, a₂, a₃, a₄, a₅] : Fin 6 → α) 1 = a₁ ∧
    (![a₀, a₁, a₂, a₃, a₄, a₅] : Fin 6 → α) 2 = a₂ ∧
    (![a₀, a₁, a₂, a₃, a₄, a₅] : Fin 6 → α) 3 = a₃ ∧
    (![a₀, a₁, a₂, a₃, a₄, a₅] : Fin 6 → α) 4 = a₄ ∧
    (![a₀, a₁, a₂, a₃, a₄, a₅] : Fin 6 → α) 5 = a₅ := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### Permutation Enumeration and Stationary Distribution Bridge (`n = 3`) -/

/-- Permutation state `1 = (1, 2, 3)` in `PermState 3`. -/
def heteroThreePerm1 : PermState 3 := Equiv.refl (Fin 3)
/-- Permutation state `2 = (1, 3, 2)` in `PermState 3`. -/
def heteroThreePerm2 : PermState 3 := Equiv.swap 1 2
/-- Permutation state `3 = (2, 1, 3)` in `PermState 3`. -/
def heteroThreePerm3 : PermState 3 := Equiv.swap 0 1
/-- Permutation state `4 = (2, 3, 1)` in `PermState 3`. -/
def heteroThreePerm4 : PermState 3 := (Equiv.swap 0 1).trans (Equiv.swap 0 2)
/-- Permutation state `5 = (3, 1, 2)` in `PermState 3`. -/
def heteroThreePerm5 : PermState 3 := (Equiv.swap 0 2).trans (Equiv.swap 0 1)
/-- Permutation state `6 = (3, 2, 1)` in `PermState 3`. -/
def heteroThreePerm6 : PermState 3 := Equiv.swap 0 2

/-- Bijection indexing `PermState 3` in the lexicographic order `(1,2,3)` through `(3,2,1)`. -/
def heteroThreePermEquiv : Fin 6 ≃ PermState 3 where
  toFun := ![heteroThreePerm1, heteroThreePerm2, heteroThreePerm3,
    heteroThreePerm4, heteroThreePerm5, heteroThreePerm6]
  invFun q := if q 0 = 0 then (if q 1 = 1 then 0 else 1)
    else if q 0 = 1 then (if q 1 = 0 then 2 else 3) else (if q 1 = 0 then 4 else 5)
  left_inv := by
    intro k; fin_cases k <;> dsimp [heteroThreePerm1, heteroThreePerm2, heteroThreePerm3,
      heteroThreePerm4, heteroThreePerm5, heteroThreePerm6] <;> decide
  right_inv := by change ∀ q : Equiv.Perm (Fin 3), _ = q; decide

/-- Enumeration of the three odd (`2`-increasing) permutations `(1,2,3), (2,1,3), (3,1,2)`. -/
def heteroThreeOddPerm : Fin 3 → PermState 3 :=
  ![heteroThreePerm1, heteroThreePerm3, heteroThreePerm5]

/-- Enumeration of the three even permutations `(1,3,2), (2,3,1), (3,2,1)`. -/
def heteroThreeEvenPerm : Fin 3 → PermState 3 :=
  ![heteroThreePerm2, heteroThreePerm4, heteroThreePerm6]

private theorem heteroThreePerm_eval :
    heteroThreePerm1 0 = 0 ∧ heteroThreePerm1 1 = 1 ∧ heteroThreePerm1 2 = 2 ∧
    heteroThreePerm2 0 = 0 ∧ heteroThreePerm2 1 = 2 ∧ heteroThreePerm2 2 = 1 ∧
    heteroThreePerm3 0 = 1 ∧ heteroThreePerm3 1 = 0 ∧ heteroThreePerm3 2 = 2 ∧
    heteroThreePerm4 0 = 1 ∧ heteroThreePerm4 1 = 2 ∧ heteroThreePerm4 2 = 0 ∧
    heteroThreePerm5 0 = 2 ∧ heteroThreePerm5 1 = 0 ∧ heteroThreePerm5 2 = 1 ∧
    heteroThreePerm6 0 = 2 ∧ heteroThreePerm6 1 = 1 ∧ heteroThreePerm6 2 = 0 := by decide

/-- Identification of `heteroStationaryDist` on `PermState 3` with `\pi_1, \dots, \pi_6`. -/
theorem heteroStationaryDist_three {lam₁ lam₂ lam₃ : ℝ}
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hlam₃ : 0 < lam₃) :
    let lam := ![lam₁, lam₂, lam₃]
    heteroStationaryDist lam heteroThreePerm1 = heteroThreeServerPi1 lam₁ lam₂ lam₃ ∧
    heteroStationaryDist lam heteroThreePerm2 = heteroThreeServerPi2 lam₁ lam₂ lam₃ ∧
    heteroStationaryDist lam heteroThreePerm3 = heteroThreeServerPi3 lam₁ lam₂ lam₃ ∧
    heteroStationaryDist lam heteroThreePerm4 = heteroThreeServerPi4 lam₁ lam₂ lam₃ ∧
    heteroStationaryDist lam heteroThreePerm5 = heteroThreeServerPi5 lam₁ lam₂ lam₃ ∧
    heteroStationaryDist lam heteroThreePerm6 = heteroThreeServerPi6 lam₁ lam₂ lam₃ := by
  have hi : Finset.Ici (0 : Fin 3) = Finset.univ ∧ Finset.Ici (1 : Fin 3) = {1, 2} ∧
      Finset.Ici (2 : Fin 3) = {2} := by decide
  rcases hi with ⟨hi0, hi1, hi2⟩
  have hne1 := ne_of_gt hlam₁; have hne2 := ne_of_gt hlam₂; have hne3 := ne_of_gt hlam₃
  have hpair : ∀ g : Fin 3 → ℝ, ∑ j ∈ ({1, 2} : Finset (Fin 3)), g j = g 1 + g 2 :=
    fun _ ↦ Finset.sum_pair (by decide)
  have hc2 : ∀ a b c : ℝ, (![a, b, c] : Fin 3 → ℝ) 2 = c := fun _ _ _ ↦ rfl
  rcases heteroThreePerm_eval with ⟨hq10, hq11, hq12, hq20, hq21, hq22,
    hq30, hq31, hq32, hq40, hq41, hq42, hq50, hq51, hq52, hq60, hq61, hq62⟩
  dsimp only; simp only [heteroStationaryDist_def, Fin.prod_univ_three, hi0, hi1, hi2,
    Fin.sum_univ_three, hpair, Finset.sum_singleton, hq10, hq11, hq12, hq20, hq21, hq22,
    hq30, hq31, hq32, hq40, hq41, hq42, hq50, hq51, hq52, hq60, hq61, hq62, Matrix.cons_val_zero,
    Matrix.cons_val_one, hc2, heteroThreeServerPi1_def, heteroThreeServerPi2_def,
    heteroThreeServerPi3_def, heteroThreeServerPi4_def, heteroThreeServerPi5_def,
    heteroThreeServerPi6_def]
  exact ⟨by rw [div_self hne3, mul_one], by rw [div_self hne2, mul_one]; ring,
    by rw [div_self hne3, mul_one]; ring, by rw [div_self hne1, mul_one]; ring,
    by rw [div_self hne2, mul_one]; ring, by rw [div_self hne1, mul_one]; ring⟩

/-- Reindex `v : PermState 3 → Fin 4 → ℝ` along `heteroThreePermEquiv` into `Fin 6 → Fin 4 → ℝ`. -/
def toThreeServerState (v : PermState 3 → Fin 4 → ℝ) : Fin 6 → Fin 4 → ℝ :=
  fun k i ↦ v (heteroThreePermEquiv k) i

/-- Reindex `s : Fin 6 → Fin 4 → ℝ` along `heteroThreePermEquiv.symm` into
`PermState 3 → Fin 4 → ℝ`. -/
def fromThreeServerState (s : Fin 6 → Fin 4 → ℝ) : PermState 3 → Fin 4 → ℝ :=
  fun q i ↦ s (heteroThreePermEquiv.symm q) i

@[simp] theorem toThreeServerState_fromThreeServerState (s : Fin 6 → Fin 4 → ℝ) :
    toThreeServerState (fromThreeServerState s) = s := by
  ext k i; simp [toThreeServerState, fromThreeServerState]

@[simp] theorem fromThreeServerState_toThreeServerState (v : PermState 3 → Fin 4 → ℝ) :
    fromThreeServerState (toThreeServerState v) = v := by
  ext q i; simp [toThreeServerState, fromThreeServerState]

/-- For `n = 3` servers, `shsAverageAoI v` equals `\sum_{k=0}^5 (toThreeServerState v) k 0`. -/
theorem shsAverageAoI_eq_threeServer_sum (v : PermState 3 → Fin 4 → ℝ) :
    shsAverageAoI v = ∑ k : Fin 6, toThreeServerState v k 0 := by
  rw [shsAverageAoI_def, ← heteroThreePermEquiv.sum_comp]; rfl

/-! ### Equivalence with `IsHeteroGeneralEqSolution 3` and Submatrix Identifications -/

private theorem generalEq_three_at_perm (lam mu : Fin 3 → ℝ) (v : PermState 3 → Fin 4 → ℝ)
    (q : PermState 3) :
    (∀ i : Fin 4,
      v q i * ((∑ j : Fin 3, lam (q j)) + ∑ j : Fin 3, mu (q j)) = heteroStationaryDist lam q +
        Fin.cases (heteroFirstRate lam q * (∑ p ∈ incomingPermSet q, v p 0) +
            ∑ l : Fin 3, mu (q l) * v q (Fin.succ l))
          (fun a ↦ (if a.val = 0 then 0 else heteroFirstRate lam q *
              ∑ p ∈ incomingPermSet q, v p (Fin.succ (p.symm (q a)))) +
            ∑ l : Fin 3, mu (q l) * v q (Fin.succ (if a < l then a else l))) i) ↔
    (let S := (lam 0 + lam 1 + lam 2) + (mu 0 + mu 1 + mu 2); let π := heteroStationaryDist lam q
     v q 0 * S = π + (lam (q 0) * (v q 0 + v (permHInv 1 q) 0 + v (permHInv 2 q) 0) +
       (mu (q 0) * v q 1 + mu (q 1) * v q 2 + mu (q 2) * v q 3)) ∧
     v q 1 * S = π + (mu (q 0) * v q 1 + mu (q 1) * v q 1 + mu (q 2) * v q 1) ∧
     v q 2 * S = π + (lam (q 0) * (v q 2 + v (permHInv 1 q) 1 + v (permHInv 2 q) 1) +
       (mu (q 0) * v q 1 + mu (q 1) * v q 2 + mu (q 2) * v q 2)) ∧
     v q 3 * S = π + (lam (q 0) * (v q 3 + v (permHInv 1 q) 3 + v (permHInv 2 q) 2) +
       (mu (q 0) * v q 1 + mu (q 1) * v q 2 + mu (q 2) * v q 3))) := by
  have hsum_lam : ∑ j : Fin 3, lam (q j) = lam 0 + lam 1 + lam 2 := by
    rw [Equiv.sum_comp q lam, Fin.sum_univ_three]
  have hsum_mu : ∑ j : Fin 3, mu (q j) = mu 0 + mu 1 + mu 2 := by
    rw [Equiv.sum_comp q mu, Fin.sum_univ_three]
  have hf2 : Fin.succ (1 : Fin 2) = (2 : Fin 3) := rfl
  have hf3 : Fin.succ (2 : Fin 3) = (3 : Fin 4) := rfl
  simp only [hsum_lam, hsum_mu, Fin.forall_fin_succ, IsEmpty.forall_iff, and_true,
    Fin.cases_zero, Fin.cases_succ, heteroFirstRate_eq, sum_incomingPermSet, Fin.sum_univ_three,
    permHInv_zero, Equiv.symm_apply_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, hf2, hf3]
  have hsh : Fin.succ (heteroShiftIndex (1 : Fin 3) 1) = 1 ∧
      Fin.succ (heteroShiftIndex (1 : Fin 3) 2) = 1 ∧
      Fin.succ (heteroShiftIndex (2 : Fin 3) 1) = 3 ∧
      Fin.succ (heteroShiftIndex (2 : Fin 3) 2) = 2 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ext <;> simp
  rcases hsh with ⟨hsh11, hsh12, hsh21, hsh22⟩
  rw [permHInv_symm_apply q 1 1 (by decide), permHInv_symm_apply q 1 2 (by decide),
    permHInv_symm_apply q 2 1 (by decide), permHInv_symm_apply q 2 2 (by decide),
    hsh11, hsh12, hsh21, hsh22]
  have hm : ∀ (a l : Fin 3), (if a < l then a else l) = min a l := fun a l ↦ by
    fin_cases a <;> fin_cases l <;> decide
  have hmin : min (0 : Fin 3) 0 = 0 ∧ min (0 : Fin 3) 1 = 0 ∧ min (0 : Fin 3) 2 = 0 ∧
      min (1 : Fin 3) 0 = 0 ∧ min (1 : Fin 3) 1 = 1 ∧ min (1 : Fin 3) 2 = 1 ∧
      min (2 : Fin 3) 0 = 0 ∧ min (2 : Fin 3) 1 = 1 ∧ min (2 : Fin 3) 2 = 2 := by decide
  rcases hmin with ⟨m00, m01, m02, m10, m11, m12, m20, m21, m22⟩
  simp only [Fin.val_zero, ↓reduceIte, zero_add, show (1 : Fin 3).val ≠ 0 by decide,
    show (2 : Fin 3).val ≠ 0 by decide, hm, m00, m01, m02, m10, m11, m12, m20, m21, m22,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two, hf3]

private theorem forall_permState_three {P : PermState 3 → Prop} :
    (∀ q, P q) ↔ P heteroThreePerm1 ∧ P heteroThreePerm2 ∧ P heteroThreePerm3 ∧
      P heteroThreePerm4 ∧ P heteroThreePerm5 ∧ P heteroThreePerm6 := by
  rw [heteroThreePermEquiv.symm.forall_congr_left, Equiv.symm_symm]
  simp only [Fin.forall_fin_succ, IsEmpty.forall_iff, and_true]; rfl

private theorem permHInv_three_eq {i : Fin 3} {q p : PermState 3} (hi : i = 1 ∨ i = 2)
    (h : ∀ m : Fin 3, q ((if i = 1 then ![1, 0, 2] else ![1, 2, 0]) m) = p m) :
    permHInv i q = p := by
  ext m; rw [permHInv_def]; rcases hi with rfl | rfl
  · have hm : (cycleFrontPerm 3 1).symm m = (![1, 0, 2] : Fin 3 → Fin 3) m := by
      fin_cases m <;> ext <;> simp
    simpa [hm] using congr_arg Fin.val (h m)
  · have hm : (cycleFrontPerm 3 2).symm m = (![1, 2, 0] : Fin 3 → Fin 3) m := by
      fin_cases m <;> ext <;> simp
    simpa [hm, show ¬ ((2 : Fin 3) = 1) by decide] using congr_arg Fin.val (h m)

/-- Equivalence between `IsHeteroGeneralEqSolution 3` and `IsHeteroThreeServerSHSSolution`. -/
theorem isHeteroGeneralEqSolution_three_iff {lam₁ lam₂ lam₃ μ₁ μ₂ μ₃ : ℝ}
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hlam₃ : 0 < lam₃) (v : PermState 3 → Fin 4 → ℝ) :
    IsHeteroGeneralEqSolution 3 ![lam₁, lam₂, lam₃] ![μ₁, μ₂, μ₃] v ↔
      IsHeteroThreeServerSHSSolution lam₁ lam₂ lam₃ μ₁ μ₂ μ₃ (toThreeServerState v) := by
  rw [isHeteroGeneralEqSolution_def, isHeteroThreeServerSHSSolution_def,
    forall_congr' fun q ↦ generalEq_three_at_perm ![lam₁, lam₂, lam₃] ![μ₁, μ₂, μ₃] v q,
    forall_permState_three]; dsimp only
  rcases heteroStationaryDist_three hlam₁ hlam₂ hlam₃ with ⟨hp1, hp2, hp3, hp4, hp5, hp6⟩
  let d1 : (1 : Fin 3) = 1 ∨ (1 : Fin 3) = 2 := Or.inl rfl
  let d2 : (2 : Fin 3) = 1 ∨ (2 : Fin 3) = 2 := Or.inr rfl
  have ph := @permHInv_three_eq
  rw [hp1, hp2, hp3, hp4, hp5, hp6,
    ph d1 (q := heteroThreePerm1) (p := heteroThreePerm3) (by decide),
    ph d2 (q := heteroThreePerm1) (p := heteroThreePerm4) (by decide),
    ph d1 (q := heteroThreePerm2) (p := heteroThreePerm5) (by decide),
    ph d2 (q := heteroThreePerm2) (p := heteroThreePerm6) (by decide),
    ph d1 (q := heteroThreePerm3) (p := heteroThreePerm1) (by decide),
    ph d2 (q := heteroThreePerm3) (p := heteroThreePerm2) (by decide),
    ph d1 (q := heteroThreePerm4) (p := heteroThreePerm6) (by decide),
    ph d2 (q := heteroThreePerm4) (p := heteroThreePerm5) (by decide),
    ph d1 (q := heteroThreePerm5) (p := heteroThreePerm2) (by decide),
    ph d2 (q := heteroThreePerm5) (p := heteroThreePerm1) (by decide),
    ph d1 (q := heteroThreePerm6) (p := heteroThreePerm4) (by decide),
    ph d2 (q := heteroThreePerm6) (p := heteroThreePerm3) (by decide)]
  rcases heteroThreePerm_eval with ⟨hq10, hq11, hq12, hq20, hq21, hq22, hq30, hq31, hq32,
    hq40, hq41, hq42, hq50, hq51, hq52, hq60, hq61, hq62⟩
  rw [hq10, hq11, hq12, hq20, hq21, hq22, hq30, hq31, hq32, hq40, hq41, hq42,
    hq50, hq51, hq52, hq60, hq61, hq62]
  have hc2 : ∀ a b c : ℝ, (![a, b, c] : Fin 3 → ℝ) 2 = c := fun _ _ _ ↦ rfl
  rcases vec6_eval heteroThreePerm1 heteroThreePerm2 heteroThreePerm3
    heteroThreePerm4 heteroThreePerm5 heteroThreePerm6 with ⟨he0, he1, he2, he3, he4, he5⟩
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hc2, toThreeServerState,
    heteroThreePermEquiv, Equiv.coe_fn_mk, he0, he1, he2, he3, he4, he5]
  repeat' rw [and_assoc]
  repeat' refine and_congr ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩ ?_
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Equivalence between `IsHeteroThreeServerSHSSolution` and the `24 \times 24` matrix equation
`heteroMatrixT 3 ![\lambda_1, \lambda_2, \lambda_3] ![\mu_1, \mu_2, \mu_3] \mathbf{v} =
\boldsymbol{\pi}` under `fromThreeServerState`. -/
theorem isHeteroThreeServerSHSSolution_iff_mulVec_heteroMatrixT {lam₁ lam₂ lam₃ μ₁ μ₂ μ₃ : ℝ}
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hlam₃ : 0 < lam₃) (s : Fin 6 → Fin 4 → ℝ) :
    IsHeteroThreeServerSHSSolution lam₁ lam₂ lam₃ μ₁ μ₂ μ₃ s ↔
      Matrix.mulVec (heteroMatrixT 3 ![lam₁, lam₂, lam₃] ![μ₁, μ₂, μ₃])
        (fun idx ↦ fromThreeServerState s idx.1 idx.2) = heteroPiVec 3 ![lam₁, lam₂, lam₃] := by
  rw [← isHeteroGeneralEqSolution_iff_mulVec_heteroMatrixT,
    isHeteroGeneralEqSolution_three_iff hlam₁ hlam₂ hlam₃, toThreeServerState_fromThreeServerState]

/-- Identification of `heteroThreeServerMatrixRank3_13` with the `(1,2,3), (2,1,3)` submatrix of
`heteroLevelMatrix 3 ![\lambda_1, \lambda_2, \lambda_3] ![\mu_1, \mu_2, \mu_3] 2`. -/
theorem heteroThreeServerMatrixRank3_13_eq_submatrix_heteroLevelMatrix
    (lam₁ lam₂ lam₃ μ₁ μ₂ μ₃ : ℝ) :
    heteroThreeServerMatrixRank3_13 lam₁ lam₂ lam₃ μ₁ μ₂ =
      (heteroLevelMatrix 3 ![lam₁, lam₂, lam₃] ![μ₁, μ₂, μ₃] 2).submatrix
        ![heteroThreePerm1, heteroThreePerm3] ![heteroThreePerm1, heteroThreePerm3] := by
  let a2 : Fin 3 := ⟨2, by decide⟩
  have ha2 : a2 = (2 : Fin 3) := rfl
  let σ0 : PermState a2.val := Equiv.refl (Fin 2)
  let σ1 : PermState a2.val := Equiv.swap (0 : Fin 2) 1
  have hext0 : extendPrefix a2 σ0 heteroThreePerm1 = heteroThreePerm1 :=
    extendPrefix_refl a2 heteroThreePerm1
  have hext1 : extendPrefix a2 σ1 heteroThreePerm1 = heteroThreePerm3 := by
    refine Equiv.ext fun m ↦ ?_; fin_cases m
    · exact (extendPrefix_apply_of_lt a2 σ1 heteroThreePerm1 (m := 0) (by decide)).trans (by decide)
    · exact (extendPrefix_apply_of_lt a2 σ1 heteroThreePerm1 (m := 1) (by decide)).trans (by decide)
    · exact (extendPrefix_apply_of_le a2 σ1 heteroThreePerm1
        (by decide : a2 ≤ (2 : Fin 3))).trans (by decide)
  have hf_ge : Finset.univ.filter (fun l : Fin 3 ↦ a2 ≤ l) = {2} := by decide
  have hf_lt : Finset.univ.filter (fun l : Fin 3 ↦ l < a2) = {0, 1} := by decide
  have hf1 : Finset.univ.filter (fun j : Fin 2 ↦ 1 ≤ j.val) = {1} := by decide
  have hc_10 : cycleFrontPerm 2 1 0 = 1 := by ext; simp
  have hc_11 : cycleFrontPerm 2 1 1 = 0 := by ext; simp
  have h1s : permH (1 : Fin 2) σ1 = σ0 := by
    refine Equiv.ext fun x ↦ Fin.ext ?_
    rcases (by decide : ∀ k : Fin 2, k = 0 ∨ k = 1) x with rfl | rfl <;>
      simp [permH_def, hc_10, hc_11, σ0, σ1]
  have hs1 : permH (1 : Fin 2) σ0 = σ1 := by
    refine Equiv.ext fun x ↦ Fin.ext ?_
    rcases (by decide : ∀ k : Fin 2, k = 0 ∨ k = 1) x with rfl | rfl <;>
      simp [permH_def, hc_10, hc_11, σ0, σ1]
  have hne01 : σ0 ≠ σ1 := by decide
  have hpair : ∀ g : Fin 3 → ℝ, ∑ j ∈ ({0, 1} : Finset (Fin 3)), g j = g 0 + g 1 :=
    fun _ ↦ Finset.sum_pair (by decide)
  have hc2 : ∀ a b c : ℝ, (![a, b, c] : Fin 3 → ℝ) 2 = c := fun _ _ _ ↦ rfl
  let v2 : Fin 2 → PermState 3 :=
    ![extendPrefix a2 σ0 heteroThreePerm1, extendPrefix a2 σ1 heteroThreePerm1]
  have hv2 : (![heteroThreePerm1, heteroThreePerm3] : Fin 2 → PermState 3) = v2 := by
    simp only [v2, hext0, hext1]
  have h2 : ∀ k : Fin 2, k = 0 ∨ k = 1 := by decide
  have hfin2_0 : (⟨(σ0 1).val, lt_trans (σ0 1).isLt a2.isLt⟩ : Fin 3) = 1 := rfl
  have hfin2_1 : (⟨(σ1 1).val, lt_trans (σ1 1).isLt a2.isLt⟩ : Fin 3) = 0 := rfl
  rw [heteroThreeServerMatrixRank3_13_def, ← ha2, hv2]
  ext r c; simp only [Matrix.submatrix_apply]
  rcases h2 r with rfl | rfl <;> rcases h2 c with rfl | rfl
  · dsimp only [v2]; simp only [Matrix.cons_val_zero, Matrix.of_apply]
    rw [heteroLevelMatrix_extendPrefix 3 ![lam₁, lam₂, lam₃] ![μ₁, μ₂, μ₃] a2 heteroThreePerm1,
      heteroMatrixT0_def]
    rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, hf1, hf_ge, hf_lt, Finset.sum_singleton, hpair,
      hfin2_0]
    simp [heteroThreePerm1, hc2]; ring
  · dsimp only [v2]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Matrix.of_apply]
    rw [heteroLevelMatrix_extendPrefix 3 ![lam₁, lam₂, lam₃] ![μ₁, μ₂, μ₃] a2 heteroThreePerm1,
      heteroMatrixT0_def]
    rw [ite_eq_right_iff.mpr fun h ↦ (hne01 h).elim, Finset.sum_filter, Fin.sum_univ_two]
    have h1 : (1 : ℕ) ≤ 1 ∧ σ0 = permH (1 : Fin 2) σ1 := ⟨le_rfl, h1s.symm⟩
    simp only [Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.zero_mod, nonpos_iff_eq_zero, one_ne_zero,
      permH_zero, false_and, ↓reduceIte, zero_add, h1,
      heteroThreePerm1, Equiv.refl_apply, hfin2_1, Matrix.cons_val_zero]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd h (by decide)]
  · dsimp only [v2]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Matrix.of_apply]
    rw [heteroLevelMatrix_extendPrefix 3 ![lam₁, lam₂, lam₃] ![μ₁, μ₂, μ₃] a2 heteroThreePerm1,
      heteroMatrixT0_def]
    rw [ite_eq_right_iff.mpr fun h ↦ (hne01.symm h).elim, Finset.sum_filter, Fin.sum_univ_two]
    have h1 : (1 : ℕ) ≤ 1 ∧ σ1 = permH (1 : Fin 2) σ0 := ⟨le_rfl, hs1.symm⟩
    simp only [Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.zero_mod, nonpos_iff_eq_zero, one_ne_zero,
      permH_zero, false_and, ↓reduceIte, zero_add, h1,
      heteroThreePerm1, Equiv.refl_apply, hfin2_0, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd h (by decide)]
  · dsimp only [v2]; simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.of_apply]
    rw [heteroLevelMatrix_extendPrefix 3 ![lam₁, lam₂, lam₃] ![μ₁, μ₂, μ₃] a2 heteroThreePerm1,
      heteroMatrixT0_def]
    rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, hf1, hf_ge, hf_lt, Finset.sum_singleton, hpair,
      hfin2_1]
    simp [heteroThreePerm1, hc2]; ring

private theorem permState_three_eq_iff (q p : PermState 3) :
    (q = p) ↔ (q 0 = p 0 ∧ q 1 = p 1 ∧ q 2 = p 2) :=
  ⟨fun h ↦ by subst h; exact ⟨rfl, rfl, rfl⟩,
   fun ⟨h0, h1, h2⟩ ↦ Equiv.ext fun x ↦ by fin_cases x <;> assumption⟩

/-- Identification of `heteroThreeServerMatrixT0` with `(heteroMatrixT0 3 ...).submatrix` along
`heteroThreePermEquiv`. -/
theorem heteroThreeServerMatrixT0_eq_submatrix (lam₁ lam₂ lam₃ μ₁ μ₂ μ₃ : ℝ) :
    heteroThreeServerMatrixT0 lam₁ lam₂ lam₃ μ₁ μ₂ μ₃ =
      (heteroMatrixT0 3 ![lam₁, lam₂, lam₃] (μ₁ + μ₂ + μ₃)).submatrix
        heteroThreePermEquiv heteroThreePermEquiv := by
  rw [heteroThreeServerMatrixT0_def]
  have hf : Finset.univ.filter (fun j : Fin 3 ↦ 1 ≤ j.val) = {1, 2} := by decide
  have hpair : ∀ g : Fin 3 → ℝ, ∑ j ∈ ({1, 2} : Finset (Fin 3)), g j = g 1 + g 2 :=
    fun _ ↦ Finset.sum_pair (by decide)
  have hc2 : ∀ a b c : ℝ, (![a, b, c] : Fin 3 → ℝ) 2 = c := fun _ _ _ ↦ rfl
  rcases heteroThreePerm_eval with ⟨hq10, hq11, hq12, hq20, hq21, hq22,
    hq30, hq31, hq32, hq40, hq41, hq42, hq50, hq51, hq52, hq60, hq61, hq62⟩
  have hcf : cycleFrontPerm 3 1 0 = 1 ∧ cycleFrontPerm 3 1 1 = 0 ∧ cycleFrontPerm 3 1 2 = 2 ∧
      cycleFrontPerm 3 2 0 = 2 ∧ cycleFrontPerm 3 2 1 = 0 ∧ cycleFrontPerm 3 2 2 = 1 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ext <;> simp
  rcases hcf with ⟨c10, c11, c12, c20, c21, c22⟩
  have h6 : ∀ k : Fin 6, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by decide
  ext r c; simp only [Matrix.submatrix_apply, heteroMatrixT0_def, Equiv.apply_eq_iff_eq, hf]
  by_cases hrc : r = c
  · subst hrc; rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, hpair]
    rcases h6 r with rfl | rfl | rfl | rfl | rfl | rfl <;>
      dsimp only [heteroThreePermEquiv, Equiv.coe_fn_mk] <;>
      simp [Matrix.of_apply, hq11, hq12, hq21, hq22, hq31, hq32, hq41, hq42, hq51, hq52, hq61, hq62,
        hc2] <;>
      ring
  · rw [ite_eq_right_iff.mpr fun h ↦ (hrc h).elim, Finset.sum_filter, Fin.sum_univ_three]
    simp only [Fin.val_zero, show ¬ (1 ≤ 0) by decide, false_and, ↓reduceIte, zero_add,
      Fin.val_one, le_rfl, show 1 ≤ (2 : Fin 3).val by decide, true_and, permState_three_eq_iff,
      permH_def, Equiv.trans_apply, c10, c11, c12, c20, c21, c22]
    rcases h6 r with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases h6 c with rfl | rfl | rfl | rfl | rfl | rfl <;>
      try exact (hrc rfl).elim
    all_goals
      dsimp only [heteroThreePermEquiv, Equiv.coe_fn_mk]
      simp only [Matrix.of_apply, (vec6_eval _ _ _ _ _ _).1, (vec6_eval _ _ _ _ _ _).2.1,
        (vec6_eval _ _ _ _ _ _).2.2.1, (vec6_eval _ _ _ _ _ _).2.2.2.1,
        (vec6_eval _ _ _ _ _ _).2.2.2.2.1, (vec6_eval _ _ _ _ _ _).2.2.2.2.2,
        hq10, hq11, hq12, hq20, hq21, hq22, hq30, hq31, hq32, hq40, hq41, hq42,
        hq50, hq51, hq52, hq60, hq61, hq62, Matrix.cons_val_zero, Matrix.cons_val_one, hc2]
      norm_num

private theorem isJIncreasing_three_odd :
    IsJIncreasing 3 2 heteroThreePerm1 ∧ ¬ IsJIncreasing 3 2 heteroThreePerm2 ∧
    IsJIncreasing 3 2 heteroThreePerm3 ∧ ¬ IsJIncreasing 3 2 heteroThreePerm4 ∧
    IsJIncreasing 3 2 heteroThreePerm5 ∧ ¬ IsJIncreasing 3 2 heteroThreePerm6 ∧
    IsJIncreasing 3 3 heteroThreePerm1 ∧ ¬ IsJIncreasing 3 3 heteroThreePerm3 ∧
    ¬ IsJIncreasing 3 3 heteroThreePerm5 := by
  simp only [isJIncreasing_def]; decide

/-- Identification of `heteroThreeServerMatrixT1` with `(heteroMatrixTj 3 1 ...).submatrix` on the
three odd (`2`-increasing) permutations `heteroThreeOddPerm`. -/
theorem heteroThreeServerMatrixT1_eq_submatrix (lam₁ lam₂ lam₃ μ₁ μ₂ μ₃ : ℝ) :
    heteroThreeServerMatrixT1 lam₁ lam₂ lam₃ μ₁ μ₂ μ₃ =
      (heteroMatrixTj 3 1 ![lam₁, lam₂, lam₃] ![μ₁, μ₂, μ₃]).submatrix
        heteroThreeOddPerm heteroThreeOddPerm := by
  rw [heteroThreeServerMatrixT1_def]
  rcases isJIncreasing_three_odd with ⟨ho1, _, ho3, _, ho5, _, _⟩
  have hodd : ∀ r : Fin 3, IsJIncreasing 3 2 (heteroThreeOddPerm r) := fun r ↦ by
    fin_cases r <;> assumption
  have hex : ∀ r c : Fin 3, r ≠ c → ∃ i : Fin 3, 1 ≤ i.val ∧
      heteroThreeOddPerm r = permIncr 3 2 (permH i (heteroThreeOddPerm c)) := by
    intro r c hne
    let q := heteroThreeOddPerm r; let p := heteroThreeOddPerm c; let i := p.symm (q 0)
    have hi1 : 1 ≤ i.val := by
      by_contra h0; have hi0 : i = 0 := Fin.ext (by omega)
      have hq0 : q 0 = p 0 := by
        have := p.apply_symm_apply (q 0); rwa [← show i = p.symm (q 0) from rfl, hi0, eq_comm]
          at this
      apply hne; fin_cases r <;> fin_cases c <;>
        first | rfl | (exfalso; revert hq0; dsimp [q, p, heteroThreeOddPerm]; decide)
    refine ⟨i, hi1, eq_of_isJIncreasing_of_prefix_eq (hodd r) (isJIncreasing_permIncr 3 2 _)
      fun a ha ↦ ?_⟩
    obtain rfl : a = 0 := Fin.ext (by omega)
    rw [permIncr_apply_of_lt _ (by decide), permH_apply_zero]; exact (p.apply_symm_apply (q 0)).symm
  have hc2 : ∀ a b c : ℝ, (![a, b, c] : Fin 3 → ℝ) 2 = c := fun _ _ _ ↦ rfl
  rcases heteroThreePerm_eval with ⟨hq10, _, _, _, _, _, hq30, _, _, _, _, _, hq50, _⟩
  ext r c; simp only [Matrix.submatrix_apply]
  by_cases hrc : r = c
  · subst hrc; rw [heteroMatrixTj_apply_self_of_lt (by decide), Fin.sum_univ_three]
    fin_cases r <;> simp [heteroThreeOddPerm, hq10, hq30, hq50, hc2] <;> ring
  · have hneq : heteroThreeOddPerm r ≠ heteroThreeOddPerm c := fun h ↦ hrc <| by
      fin_cases r <;> fin_cases c <;>
        first | rfl | (exfalso; revert h; dsimp [heteroThreeOddPerm]; decide)
    rw [heteroMatrixTj_apply_of_ne (by decide) _ _ hneq,
      ite_eq_left_iff.mpr fun h ↦ (h (hex r c hrc)).elim]
    fin_cases r <;> fin_cases c <;> try exact (hrc rfl).elim
    all_goals simp [heteroThreeOddPerm, hq10, hq30, hq50, hc2]

/-- Identification of `heteroThreeServerMatrixR1` with `(heteroMatrixRj 3 1 ...).submatrix` on the
three even permutations `heteroThreeEvenPerm`. -/
theorem heteroThreeServerMatrixR1_eq_submatrix (lam₁ lam₂ lam₃ μ₁ μ₂ μ₃ : ℝ) :
    heteroThreeServerMatrixR1 lam₁ lam₂ lam₃ μ₁ μ₂ μ₃ =
      (heteroMatrixRj 3 1 ![lam₁, lam₂, lam₃] ![μ₁, μ₂, μ₃]).submatrix
        heteroThreeEvenPerm heteroThreeEvenPerm := by
  rw [heteroThreeServerMatrixR1_def]
  have hf1 : Finset.univ.filter (fun i : Fin 3 ↦ 1 ≤ i.val) = {1, 2} := by decide
  have hpair : ∀ g : Fin 3 → ℝ, ∑ j ∈ ({1, 2} : Finset (Fin 3)), g j = g 1 + g 2 :=
    fun _ ↦ Finset.sum_pair (by decide)
  have hc2 : ∀ a b c : ℝ, (![a, b, c] : Fin 3 → ℝ) 2 = c := fun _ _ _ ↦ rfl
  rcases heteroThreePerm_eval with ⟨_, _, _, hq20, hq21, hq22, _, _, _, hq40, hq41, hq42,
    _, _, _, hq60, hq61, hq62⟩
  ext r c; simp only [Matrix.submatrix_apply, heteroMatrixRj_def, hf1]
  by_cases hrc : r = c
  · subst hrc; rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, hpair, Fin.sum_univ_three]
    fin_cases r <;> simp [heteroThreeEvenPerm,
      hq20, hq21, hq22, hq40, hq41, hq42, hq60, hq61, hq62, hc2] <;> ring
  · have hneq : heteroThreeEvenPerm r ≠ heteroThreeEvenPerm c := fun h ↦ hrc <| by
      fin_cases r <;> fin_cases c <;>
        first | rfl | (exfalso; revert h; dsimp [heteroThreeEvenPerm]; decide)
    rw [ite_eq_right_iff.mpr fun h ↦ (hneq h).elim,
      Finset.sum_eq_zero fun i hi ↦ by have := (Finset.mem_filter.mp hi).2; omega]
    fin_cases r <;> fin_cases c <;> try exact (hrc rfl).elim
    all_goals simp [hc2]

/-- Identification of `heteroThreeServerMatrixT1pp` with
`(heteroMatrixTjDoublePrime 3 1 ...).submatrix` along `heteroThreePermEquiv`. -/
theorem heteroThreeServerMatrixT1pp_eq_submatrix (lam₁ lam₂ lam₃ μ₁ μ₂ μ₃ : ℝ) :
    heteroThreeServerMatrixT1pp lam₁ lam₂ lam₃ μ₁ μ₂ μ₃ =
      (heteroMatrixTjDoublePrime 3 1 ![lam₁, lam₂, lam₃] ![μ₁, μ₂, μ₃]).submatrix
        heteroThreePermEquiv heteroThreePermEquiv := by
  rcases isJIncreasing_three_odd with ⟨ho1, he2, ho3, he4, ho5, he6, _⟩
  have h1 : ∀ q : PermState 3, IsJIncreasing 3 1 q := isJIncreasing_one 3
  have ht1 := heteroThreeServerMatrixT1_eq_submatrix lam₁ lam₂ lam₃ μ₁ μ₂ μ₃
  have hr1 := heteroThreeServerMatrixR1_eq_submatrix lam₁ lam₂ lam₃ μ₁ μ₂ μ₃
  have ht0 := heteroThreeServerMatrixT0_eq_submatrix lam₁ lam₂ lam₃ μ₁ μ₂ μ₃
  rw [heteroThreeServerMatrixT1pp_def]; rw [heteroThreeServerMatrixT1_def] at ht1
  rw [heteroThreeServerMatrixR1_def] at hr1; rw [heteroThreeServerMatrixT0_def] at ht0
  have hsum_mu : (∑ i : Fin 3, (![μ₁, μ₂, μ₃] : Fin 3 → ℝ) i) = μ₁ + μ₂ + μ₃ :=
    Fin.sum_univ_three _
  have heq_p : ∀ r : Fin 6, heteroThreePermEquiv r =
      (![heteroThreePerm1, heteroThreePerm2, heteroThreePerm3,
         heteroThreePerm4, heteroThreePerm5, heteroThreePerm6] : Fin 6 → PermState 3) r :=
    fun _ ↦ rfl
  have h6 : ∀ k : Fin 6, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by decide
  ext r c; simp only [Matrix.submatrix_apply, heq_p]
  rcases h6 r with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases h6 c with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [(vec6_eval _ _ _ _ _ _).1, (vec6_eval _ _ _ _ _ _).2.1,
      (vec6_eval _ _ _ _ _ _).2.2.1, (vec6_eval _ _ _ _ _ _).2.2.2.1,
      (vec6_eval _ _ _ _ _ _).2.2.2.2.1, (vec6_eval _ _ _ _ _ _).2.2.2.2.2,
      Matrix.of_apply]
  -- Row 0 (`heteroThreePerm1`)
  · rw [heteroMatrixTjDoublePrime_eq_heteroMatrixTj (by decide) (by decide) _ _ ho1 ho1]
    exact congr_fun (congr_fun ht1 0) 0
  · rw [heteroMatrixTjDoublePrime_eq_zero_of_not_isJIncreasing (by decide) (by decide) _ _ ho1
      (h1 _) he2]
  · rw [heteroMatrixTjDoublePrime_eq_heteroMatrixTj (by decide) (by decide) _ _ ho1 ho3]
    exact congr_fun (congr_fun ht1 0) 1
  · rw [heteroMatrixTjDoublePrime_eq_zero_of_not_isJIncreasing (by decide) (by decide) _ _ ho1
      (h1 _) he4]
  · rw [heteroMatrixTjDoublePrime_eq_heteroMatrixTj (by decide) (by decide) _ _ ho1 ho5]
    exact congr_fun (congr_fun ht1 0) 2
  · rw [heteroMatrixTjDoublePrime_eq_zero_of_not_isJIncreasing (by decide) (by decide) _ _ ho1
      (h1 _) he6]
  -- Row 1 (`heteroThreePerm2`)
  · rw [heteroMatrixTjDoublePrime_of_not_of_isJIncreasing 3 1 _ _ he2 ho1,
      heteroMatrixTj_zero_eq_heteroMatrixT0, hsum_mu]; exact congr_fun (congr_fun ht0 1) 0
  · rw [heteroMatrixTjDoublePrime_eq_heteroMatrixRj (by decide) (by decide) _ _ he2 (h1 _) he2]
    exact congr_fun (congr_fun hr1 0) 0
  · rw [heteroMatrixTjDoublePrime_of_not_of_isJIncreasing 3 1 _ _ he2 ho3,
      heteroMatrixTj_zero_eq_heteroMatrixT0, hsum_mu]; exact congr_fun (congr_fun ht0 1) 2
  · rw [heteroMatrixTjDoublePrime_eq_heteroMatrixRj (by decide) (by decide) _ _ he2 (h1 _) he4]
    exact congr_fun (congr_fun hr1 0) 1
  · rw [heteroMatrixTjDoublePrime_of_not_of_isJIncreasing 3 1 _ _ he2 ho5,
      heteroMatrixTj_zero_eq_heteroMatrixT0, hsum_mu]; exact congr_fun (congr_fun ht0 1) 4
  · rw [heteroMatrixTjDoublePrime_eq_heteroMatrixRj (by decide) (by decide) _ _ he2 (h1 _) he6]
    exact congr_fun (congr_fun hr1 0) 2
  -- Row 2 (`heteroThreePerm3`)
  · rw [heteroMatrixTjDoublePrime_eq_heteroMatrixTj (by decide) (by decide) _ _ ho3 ho1]
    exact congr_fun (congr_fun ht1 1) 0
  · rw [heteroMatrixTjDoublePrime_eq_zero_of_not_isJIncreasing (by decide) (by decide) _ _ ho3
      (h1 _) he2]
  · rw [heteroMatrixTjDoublePrime_eq_heteroMatrixTj (by decide) (by decide) _ _ ho3 ho3]
    exact congr_fun (congr_fun ht1 1) 1
  · rw [heteroMatrixTjDoublePrime_eq_zero_of_not_isJIncreasing (by decide) (by decide) _ _ ho3
      (h1 _) he4]
  · rw [heteroMatrixTjDoublePrime_eq_heteroMatrixTj (by decide) (by decide) _ _ ho3 ho5]
    exact congr_fun (congr_fun ht1 1) 2
  · rw [heteroMatrixTjDoublePrime_eq_zero_of_not_isJIncreasing (by decide) (by decide) _ _ ho3
      (h1 _) he6]
  -- Row 3 (`heteroThreePerm4`)
  · rw [heteroMatrixTjDoublePrime_of_not_of_isJIncreasing 3 1 _ _ he4 ho1,
      heteroMatrixTj_zero_eq_heteroMatrixT0, hsum_mu]; exact congr_fun (congr_fun ht0 3) 0
  · rw [heteroMatrixTjDoublePrime_eq_heteroMatrixRj (by decide) (by decide) _ _ he4 (h1 _) he2]
    exact congr_fun (congr_fun hr1 1) 0
  · rw [heteroMatrixTjDoublePrime_of_not_of_isJIncreasing 3 1 _ _ he4 ho3,
      heteroMatrixTj_zero_eq_heteroMatrixT0, hsum_mu]; exact congr_fun (congr_fun ht0 3) 2
  · rw [heteroMatrixTjDoublePrime_eq_heteroMatrixRj (by decide) (by decide) _ _ he4 (h1 _) he4]
    exact congr_fun (congr_fun hr1 1) 1
  · rw [heteroMatrixTjDoublePrime_of_not_of_isJIncreasing 3 1 _ _ he4 ho5,
      heteroMatrixTj_zero_eq_heteroMatrixT0, hsum_mu]; exact congr_fun (congr_fun ht0 3) 4
  · rw [heteroMatrixTjDoublePrime_eq_heteroMatrixRj (by decide) (by decide) _ _ he4 (h1 _) he6]
    exact congr_fun (congr_fun hr1 1) 2
  -- Row 4 (`heteroThreePerm5`)
  · rw [heteroMatrixTjDoublePrime_eq_heteroMatrixTj (by decide) (by decide) _ _ ho5 ho1]
    exact congr_fun (congr_fun ht1 2) 0
  · rw [heteroMatrixTjDoublePrime_eq_zero_of_not_isJIncreasing (by decide) (by decide) _ _ ho5
      (h1 _) he2]
  · rw [heteroMatrixTjDoublePrime_eq_heteroMatrixTj (by decide) (by decide) _ _ ho5 ho3]
    exact congr_fun (congr_fun ht1 2) 1
  · rw [heteroMatrixTjDoublePrime_eq_zero_of_not_isJIncreasing (by decide) (by decide) _ _ ho5
      (h1 _) he4]
  · rw [heteroMatrixTjDoublePrime_eq_heteroMatrixTj (by decide) (by decide) _ _ ho5 ho5]
    exact congr_fun (congr_fun ht1 2) 2
  · rw [heteroMatrixTjDoublePrime_eq_zero_of_not_isJIncreasing (by decide) (by decide) _ _ ho5
      (h1 _) he6]
  -- Row 5 (`heteroThreePerm6`)
  · rw [heteroMatrixTjDoublePrime_of_not_of_isJIncreasing 3 1 _ _ he6 ho1,
      heteroMatrixTj_zero_eq_heteroMatrixT0, hsum_mu]; exact congr_fun (congr_fun ht0 5) 0
  · rw [heteroMatrixTjDoublePrime_eq_heteroMatrixRj (by decide) (by decide) _ _ he6 (h1 _) he2]
    exact congr_fun (congr_fun hr1 2) 0
  · rw [heteroMatrixTjDoublePrime_of_not_of_isJIncreasing 3 1 _ _ he6 ho3,
      heteroMatrixTj_zero_eq_heteroMatrixT0, hsum_mu]; exact congr_fun (congr_fun ht0 5) 2
  · rw [heteroMatrixTjDoublePrime_eq_heteroMatrixRj (by decide) (by decide) _ _ he6 (h1 _) he4]
    exact congr_fun (congr_fun hr1 2) 1
  · rw [heteroMatrixTjDoublePrime_of_not_of_isJIncreasing 3 1 _ _ he6 ho5,
      heteroMatrixTj_zero_eq_heteroMatrixT0, hsum_mu]; exact congr_fun (congr_fun ht0 5) 4
  · rw [heteroMatrixTjDoublePrime_eq_heteroMatrixRj (by decide) (by decide) _ _ he6 (h1 _) he6]
    exact congr_fun (congr_fun hr1 2) 2

/-- Identification of `heteroThreeServerScalarT2` with `heteroMatrixTj 3 2` at `(1, 2, 3)`. -/
theorem heteroThreeServerScalarT2_eq_heteroMatrixTj (lam₁ lam₂ lam₃ μ₁ μ₂ μ₃ : ℝ) :
    heteroThreeServerScalarT2 μ₁ μ₂ μ₃ =
      heteroMatrixTj 3 2 ![lam₁, lam₂, lam₃] ![μ₁, μ₂, μ₃] heteroThreePerm1 heteroThreePerm1 := by
  rw [heteroThreeServerScalarT2_def, heteroThreePerm1,
    heteroMatrixTj_pred_apply_refl (by decide : 1 ≤ 3), Fin.sum_univ_three]; rfl

/-- Identification of `heteroThreeServerMatrixT2pp` with
`(heteroMatrixTjDoublePrime 3 2 ...).submatrix` on `heteroThreeOddPerm`. -/
theorem heteroThreeServerMatrixT2pp_eq_submatrix (lam₁ lam₂ lam₃ μ₁ μ₂ μ₃ : ℝ) :
    heteroThreeServerMatrixT2pp lam₁ lam₂ lam₃ μ₁ μ₂ μ₃ =
      (heteroMatrixTjDoublePrime 3 2 ![lam₁, lam₂, lam₃] ![μ₁, μ₂, μ₃]).submatrix
        heteroThreeOddPerm heteroThreeOddPerm := by
  rcases isJIncreasing_three_odd with ⟨_, _, ho3, _, ho5, _, hi1, hn3, hn5⟩
  have ht1 := heteroThreeServerMatrixT1_eq_submatrix lam₁ lam₂ lam₃ μ₁ μ₂ μ₃
  rw [heteroThreeServerMatrixT2pp_def]; rw [heteroThreeServerMatrixT1_def] at ht1
  have hne35 : heteroThreePerm3 ≠ heteroThreePerm5 := by decide
  have hc2R : ∀ a b c : ℝ, (![a, b, c] : Fin 3 → ℝ) 2 = c := fun _ _ _ ↦ rfl
  have hc2P : ∀ a b c : PermState 3, (![a, b, c] : Fin 3 → PermState 3) 2 = c := fun _ _ _ ↦ rfl
  have hc2V : ∀ a b c : Fin 3 → ℝ, (![a, b, c] : Fin 3 → Fin 3 → ℝ) 2 = c := fun _ _ _ ↦ rfl
  have h3 : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide
  ext r c; simp only [Matrix.submatrix_apply, heteroThreeOddPerm]
  rcases h3 r with rfl | rfl | rfl <;> rcases h3 c with rfl | rfl | rfl <;>
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hc2R, hc2P, hc2V, Matrix.of_apply]
  · rw [heteroMatrixTjDoublePrime_eq_heteroMatrixTj (by decide) (by decide) _ _ hi1 hi1,
      ← heteroThreeServerScalarT2_eq_heteroMatrixTj, heteroThreeServerScalarT2_def]
  · rw [heteroMatrixTjDoublePrime_eq_zero_of_not_isJIncreasing (by decide) (by decide) _ _ hi1 ho3
      hn3]
  · rw [heteroMatrixTjDoublePrime_eq_zero_of_not_isJIncreasing (by decide) (by decide) _ _ hi1 ho5
      hn5]
  · rw [heteroMatrixTjDoublePrime_of_not_of_isJIncreasing 3 2 _ _ hn3 hi1]
    exact congr_fun (congr_fun ht1 1) 0
  · rw [heteroMatrixTjDoublePrime_pred_eq_diag (by decide : 2 ≤ 3) _ _ hn3 ho3 hn3,
      ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, Fin.sum_univ_three, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, hc2R]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hc2R]
  · rw [heteroMatrixTjDoublePrime_pred_eq_diag (by decide : 2 ≤ 3) _ _ hn3 ho5 hn5,
      ite_eq_right_iff.mpr fun h ↦ (hne35 h).elim]
  · rw [heteroMatrixTjDoublePrime_of_not_of_isJIncreasing 3 2 _ _ hn5 hi1]
    exact congr_fun (congr_fun ht1 2) 0
  · rw [heteroMatrixTjDoublePrime_pred_eq_diag (by decide : 2 ≤ 3) _ _ hn5 ho3 hn3,
      ite_eq_right_iff.mpr fun h ↦ (hne35 h.symm).elim]
  · rw [heteroMatrixTjDoublePrime_pred_eq_diag (by decide : 2 ≤ 3) _ _ hn5 ho5 hn5,
      ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, Fin.sum_univ_three, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, hc2R]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hc2R]

/-- Identification of `heteroThreeServerMatrixR2` with the `((2,1,3), (3,1,2))` block of
`heteroMatrixTjDoublePrime 3 2`. -/
theorem heteroThreeServerMatrixR2_eq_submatrix (lam₁ lam₂ lam₃ μ₁ μ₂ μ₃ : ℝ) :
    heteroThreeServerMatrixR2 lam₁ lam₂ lam₃ μ₁ μ₂ μ₃ =
      (heteroMatrixTjDoublePrime 3 2 ![lam₁, lam₂, lam₃] ![μ₁, μ₂, μ₃]).submatrix
        ![heteroThreePerm3, heteroThreePerm5] ![heteroThreePerm3, heteroThreePerm5] := by
  have ht2 := heteroThreeServerMatrixT2pp_eq_submatrix lam₁ lam₂ lam₃ μ₁ μ₂ μ₃
  rw [heteroThreeServerMatrixR2_def]; rw [heteroThreeServerMatrixT2pp_def] at ht2
  ext r c; fin_cases r <;> fin_cases c
  · exact congr_fun (congr_fun ht2 1) 1
  · exact congr_fun (congr_fun ht2 1) 2
  · exact congr_fun (congr_fun ht2 2) 1
  · exact congr_fun (congr_fun ht2 2) 2

/-- Identification of the stage-1 grouped variables `heteroThreeServerV1New` and
`heteroThreeServerV1Old` with `heteroStageVec 3 _ 1` and `heteroColVar 3 1`. -/
theorem heteroStageVec_three_one (v0 : Fin 6 → ℝ) :
    let v := fun q ↦ v0 (heteroThreePermEquiv.symm q)
    (fun r : Fin 3 ↦ heteroStageVec 3 v 1 (heteroThreeOddPerm r)) = heteroThreeServerV1New v0 ∧
    (fun r : Fin 3 ↦ heteroColVar 3 1 v (heteroThreeEvenPerm r)) = heteroThreeServerV1Old v0 := by
  intro v; rcases isJIncreasing_three_odd with ⟨ho1, he2, ho3, he4, ho5, he6, _⟩
  rcases heteroThreePerm_eval with ⟨hq10, _, _, hq20, _, _, hq30, _, _, hq40, _, _, hq50, _, _,
    hq60, _⟩
  have hlt1 : ∀ q p : PermState 3, (∀ a : Fin 3, a.val < 1 → q a = p a) ↔ q 0 = p 0 :=
    fun q p ↦ ⟨fun h ↦ h 0 (by decide),
      fun h a ha ↦ by obtain rfl : a = 0 := Fin.ext (by omega); exact h⟩
  have hv1 : v heteroThreePerm1 = v0 0 := congr_arg v0 (heteroThreePermEquiv.symm_apply_apply 0)
  have hv2 : v heteroThreePerm2 = v0 1 := congr_arg v0 (heteroThreePermEquiv.symm_apply_apply 1)
  have hv3 : v heteroThreePerm3 = v0 2 := congr_arg v0 (heteroThreePermEquiv.symm_apply_apply 2)
  have hv4 : v heteroThreePerm4 = v0 3 := congr_arg v0 (heteroThreePermEquiv.symm_apply_apply 3)
  have hv5 : v heteroThreePerm5 = v0 4 := congr_arg v0 (heteroThreePermEquiv.symm_apply_apply 4)
  have hv6 : v heteroThreePerm6 = v0 5 := congr_arg v0 (heteroThreePermEquiv.symm_apply_apply 5)
  have h3 : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide
  rw [heteroThreeServerV1New_def, heteroThreeServerV1Old_def]
  refine ⟨?_, ?_⟩
  · ext r; rcases h3 r with rfl | rfl | rfl <;> dsimp only [heteroThreeOddPerm]
    · rw [Matrix.cons_val_zero, Matrix.cons_val_zero,
        heteroStageVec_eq_sum_prefix (by decide) v ho1, Finset.sum_filter,
        ← heteroThreePermEquiv.sum_comp, Fin.sum_univ_six]
      simp only [hlt1, heteroThreePermEquiv, Equiv.coe_fn_mk,
        (vec6_eval _ _ _ _ _ _).1, (vec6_eval _ _ _ _ _ _).2.1,
        (vec6_eval _ _ _ _ _ _).2.2.1, (vec6_eval _ _ _ _ _ _).2.2.2.1,
        (vec6_eval _ _ _ _ _ _).2.2.2.2.1, (vec6_eval _ _ _ _ _ _).2.2.2.2.2,
        hq10, hq20, hq30, hq40, hq50, hq60]
      norm_num [hv1, hv2]
    · rw [Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero,
        heteroStageVec_eq_sum_prefix (by decide) v ho3, Finset.sum_filter,
        ← heteroThreePermEquiv.sum_comp, Fin.sum_univ_six]
      simp only [hlt1, heteroThreePermEquiv, Equiv.coe_fn_mk,
        (vec6_eval _ _ _ _ _ _).1, (vec6_eval _ _ _ _ _ _).2.1,
        (vec6_eval _ _ _ _ _ _).2.2.1, (vec6_eval _ _ _ _ _ _).2.2.2.1,
        (vec6_eval _ _ _ _ _ _).2.2.2.2.1, (vec6_eval _ _ _ _ _ _).2.2.2.2.2,
        hq10, hq20, hq30, hq40, hq50, hq60]
      norm_num [hv3, hv4]
    · rw [show (![heteroThreePerm1, heteroThreePerm3, heteroThreePerm5] : Fin 3 → PermState 3) 2 =
          heteroThreePerm5 from rfl,
        show (![v0 0 + v0 1, v0 2 + v0 3, v0 4 + v0 5] : Fin 3 → ℝ) 2 = v0 4 + v0 5 from rfl,
        heteroStageVec_eq_sum_prefix (by decide) v ho5, Finset.sum_filter,
        ← heteroThreePermEquiv.sum_comp, Fin.sum_univ_six]
      simp only [hlt1, heteroThreePermEquiv, Equiv.coe_fn_mk,
        (vec6_eval _ _ _ _ _ _).1, (vec6_eval _ _ _ _ _ _).2.1,
        (vec6_eval _ _ _ _ _ _).2.2.1, (vec6_eval _ _ _ _ _ _).2.2.2.1,
        (vec6_eval _ _ _ _ _ _).2.2.2.2.1, (vec6_eval _ _ _ _ _ _).2.2.2.2.2,
        hq10, hq20, hq30, hq40, hq50, hq60]
      norm_num [hv5, hv6]
  · ext r; rcases h3 r with rfl | rfl | rfl <;> dsimp only [heteroThreeEvenPerm]
    · rw [heteroColVar_def, Matrix.cons_val_zero, Matrix.cons_val_zero,
        ite_eq_right_iff.mpr fun h ↦ (he2 h).elim]; exact hv2
    · rw [heteroColVar_def, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_zero, ite_eq_right_iff.mpr fun h ↦ (he4 h).elim]; exact hv4
    · rw [heteroColVar_def,
        show (![heteroThreePerm2, heteroThreePerm4, heteroThreePerm6] : Fin 3 → PermState 3) 2 =
          heteroThreePerm6 from rfl,
        show (![v0 1, v0 3, v0 5] : Fin 3 → ℝ) 2 = v0 5 from rfl,
        ite_eq_right_iff.mpr fun h ↦ (he6 h).elim]; exact hv6

/-- Identification of the stage-2 grouped variables `heteroThreeServerV2New` and
`heteroThreeServerV2Old` with `heteroStageVec 3 _ 2` and `heteroColVar 3 2`. -/
theorem heteroStageVec_three_two (v0 : Fin 6 → ℝ) :
    let v := fun q ↦ v0 (heteroThreePermEquiv.symm q)
    heteroStageVec 3 v 2 heteroThreePerm1 = heteroThreeServerV2New v0 ∧
    (fun r : Fin 2 ↦ heteroColVar 3 2 (heteroStageVec 3 v 1)
      (![heteroThreePerm3, heteroThreePerm5] r)) = heteroThreeServerV2Old v0 := by
  intro v; rcases isJIncreasing_three_odd with ⟨_, _, _, _, _, _, _, hn3, hn5⟩
  have hv1 := (heteroStageVec_three_one v0).1
  rw [heteroThreeServerV1New_def] at hv1
  rw [heteroThreeServerV2New_def, heteroThreeServerV2Old_def]
  have h2 : ∀ k : Fin 2, k = 0 ∨ k = 1 := by decide
  refine ⟨?_, ?_⟩
  · rw [heteroThreePerm1, heteroStageVec_pred_refl (by decide : 1 ≤ 3) v,
      ← heteroThreePermEquiv.sum_comp, Fin.sum_univ_six]
    simp only [v, Equiv.symm_apply_apply]
  · ext r; rcases h2 r with rfl | rfl
    · rw [heteroColVar_def, Matrix.cons_val_zero, Matrix.cons_val_zero,
        ite_eq_right_iff.mpr fun h ↦ (hn3 h).elim]
      exact (congr_fun hv1 1).trans rfl
    · rw [heteroColVar_def, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Matrix.cons_val_one, Matrix.cons_val_fin_one,
        ite_eq_right_iff.mpr fun h ↦ (hn5 h).elim]
      exact (congr_fun hv1 2).trans rfl

/-! ### Uniqueness, Recursive Algorithm Agreement, and Forward Trajectory AoI (`n = 3`) -/

/-- Uniqueness of `IsHeteroGeneralEqSolution 3` for `n = 3` heterogeneous servers. -/
theorem heteroGeneral_three_servers_unique {lam₁ lam₂ lam₃ μ₁ μ₂ μ₃ : ℝ}
    {v : PermState 3 → Fin 4 → ℝ} (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hlam₃ : 0 < lam₃)
    (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hμ₃ : 0 < μ₃)
    (hsol : IsHeteroGeneralEqSolution 3 ![lam₁, lam₂, lam₃] ![μ₁, μ₂, μ₃] v) :
    v = fromThreeServerState (heteroThreeServerExplicitState lam₁ lam₂ lam₃ μ₁ μ₂ μ₃) := by
  rw [← isHeteroThreeServerSHSSolution_unique hlam₁ hlam₂ hlam₃ hμ₁ hμ₂ hμ₃
    ((isHeteroGeneralEqSolution_three_iff hlam₁ hlam₂ hlam₃ v).mp hsol),
    fromThreeServerState_toThreeServerState]

/-- Agreement between the general recursive `heteroAlg2Solution 3` / `heteroAlg2AoI 3` and the
closed-form `n = 3` solution `heteroThreeServerExplicitState`. -/
theorem heteroAlg2Solution_three_eq {lam₁ lam₂ lam₃ μ₁ μ₂ μ₃ : ℝ}
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hlam₃ : 0 < lam₃)
    (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hμ₃ : 0 < μ₃) :
    heteroAlg2Solution 3 ![lam₁, lam₂, lam₃] ![μ₁, μ₂, μ₃] =
      fromThreeServerState (heteroThreeServerExplicitState lam₁ lam₂ lam₃ μ₁ μ₂ μ₃) ∧
    heteroAlg2AoI 3 ![lam₁, lam₂, lam₃] ![μ₁, μ₂, μ₃] =
      ∑ k : Fin 6, heteroThreeServerExplicitState lam₁ lam₂ lam₃ μ₁ μ₂ μ₃ k 0 := by
  have hlam : ∀ i : Fin 3, 0 < (![lam₁, lam₂, lam₃] : Fin 3 → ℝ) i := fun i ↦ by
    fin_cases i <;> assumption
  have hμ : ∀ i : Fin 3, 0 < (![μ₁, μ₂, μ₃] : Fin 3 → ℝ) i := fun i ↦ by
    fin_cases i <;> assumption
  have hsol := heteroGeneral_three_servers_unique hlam₁ hlam₂ hlam₃ hμ₁ hμ₂ hμ₃
    (isHeteroGeneralEqSolution_heteroAlg2Solution hlam hμ)
  refine ⟨hsol, ?_⟩
  rw [← (heteroGeneral_aoi_eq hlam hμ (isHeteroGeneralEqSolution_heteroAlg2Solution hlam hμ)).1,
    hsol, shsAverageAoI_eq_threeServer_sum, toThreeServerState_fromThreeServerState]

/-- Existence of a non-negative Yates SHS solution on `heteroSHS 3` for positive rates. -/
theorem exists_isYatesSolution_heteroSHS_three {lam₁ lam₂ lam₃ μ₁ μ₂ μ₃ : ℝ}
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hlam₃ : 0 < lam₃)
    (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hμ₃ : 0 < μ₃) :
    ∃ v : PermState 3 → Fin 4 → ℝ, (heteroSHS 3 ![lam₁, lam₂, lam₃] ![μ₁, μ₂, μ₃]).IsYatesSolution
      (heteroStationaryDist ![lam₁, lam₂, lam₃]) v := by
  let e := fromThreeServerState (heteroThreeServerExplicitState lam₁ lam₂ lam₃ μ₁ μ₂ μ₃)
  refine ⟨heteroUnreorder e, ?_⟩
  rw [isYatesSolution_heteroSHS_iff, heteroReorder_heteroUnreorder]; refine ⟨fun q i ↦ ?_, ?_⟩
  · exact le_of_lt (heteroThreeServerExplicitState_pos hlam₁ hlam₂ hlam₃ hμ₁ hμ₂ hμ₃ _ _)
  · rw [isHeteroGeneralEqSolution_three_iff hlam₁ hlam₂ hlam₃,
      toThreeServerState_fromThreeServerState]
    exact isHeteroThreeServerSHSSolution_explicit hlam₁ hlam₂ hlam₃ hμ₁ hμ₂ hμ₃

/-- For `n = 3` servers with positive rates, every Yates SHS solution `v` of `heteroSHS 3` has
`shsAverageAoI v` equal to `\sum_{k=0}^5 heteroThreeServerExplicitState ... k 0`. -/
theorem heteroSHS_three_servers_aoi_eq {lam₁ lam₂ lam₃ μ₁ μ₂ μ₃ : ℝ} {v : PermState 3 → Fin 4 → ℝ}
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hlam₃ : 0 < lam₃)
    (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hμ₃ : 0 < μ₃)
    (hsol : (heteroSHS 3 ![lam₁, lam₂, lam₃] ![μ₁, μ₂, μ₃]).IsYatesSolution
      (heteroStationaryDist ![lam₁, lam₂, lam₃]) v) :
    shsAverageAoI v = ∑ k : Fin 6, heteroThreeServerExplicitState lam₁ lam₂ lam₃ μ₁ μ₂ μ₃ k 0 := by
  rw [← shsAverageAoI_heteroReorder, heteroGeneral_three_servers_unique hlam₁ hlam₂ hlam₃ hμ₁ hμ₂
    hμ₃ ((isYatesSolution_heteroSHS_iff 3 ![lam₁, lam₂, lam₃] ![μ₁, μ₂, μ₃] v).mp hsol).2,
    shsAverageAoI_eq_threeServer_sum, toThreeServerState_fromThreeServerState]

/-- Forward moment-trajectory average Age of Information for `n = 3` heterogeneous servers: for
any moment trajectory `(\pi, v_{\mathrm{traj}})` of
`heteroSHS 3 ![\lambda_1, \lambda_2, \lambda_3] ![\mu_1, \mu_2, \mu_3]` whose discrete-state
probabilities converge to `heteroStationaryDist ![\lambda_1, \lambda_2, \lambda_3]`, the expected
monitor age `t \mapsto \sum_q v_{\mathrm{traj}}(t, q, 0)` has both ensemble-average and
time-average Age of Information equal to `\sum_{k=0}^5 heteroThreeServerExplicitState ... k 0`. -/
theorem heteroThreeServer_trajectory_average_aoi_eq {lam₁ lam₂ lam₃ μ₁ μ₂ μ₃ : ℝ}
    {π : ℝ → PermState 3 → ℝ} {v_traj : ℝ → PermState 3 → Fin 4 → ℝ}
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hlam₃ : 0 < lam₃)
    (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hμ₃ : 0 < μ₃)
    (hODE : (heteroSHS 3 ![lam₁, lam₂, lam₃] ![μ₁, μ₂, μ₃]).IsSHSMomentODE π v_traj)
    (hπ_lim : ∀ q, Tendsto (fun t ↦ π t q) atTop
      (nhds (heteroStationaryDist ![lam₁, lam₂, lam₃] q))) :
    HasEnsembleAverageAoI (fun t ↦ ∑ q : PermState 3, v_traj t q 0)
      (∑ k : Fin 6, heteroThreeServerExplicitState lam₁ lam₂ lam₃ μ₁ μ₂ μ₃ k 0) ∧
    HasTimeAverageAoI (fun t ↦ ∑ q : PermState 3, v_traj t q 0)
      (∑ k : Fin 6, heteroThreeServerExplicitState lam₁ lam₂ lam₃ μ₁ μ₂ μ₃ k 0) := by
  have hlam : ∀ i : Fin 3, 0 < (![lam₁, lam₂, lam₃] : Fin 3 → ℝ) i := fun i ↦ by
    fin_cases i <;> assumption
  have hμ : ∀ i : Fin 3, 0 ≤ (![μ₁, μ₂, μ₃] : Fin 3 → ℝ) i := fun i ↦ by
    fin_cases i <;> [exact hμ₁.le; exact hμ₂.le; exact hμ₃.le]
  obtain ⟨v, hv_sol⟩ := exists_isYatesSolution_heteroSHS_three hlam₁ hlam₂ hlam₃ hμ₁ hμ₂ hμ₃
  obtain ⟨_, _, _, hens, htime⟩ :=
    (heteroSHS 3 ![lam₁, lam₂, lam₃] ![μ₁, μ₂, μ₃]).yates_shs_average_aoi
      (heteroSHS_rate_nonneg (fun i ↦ (hlam i).le) hμ)
      (heteroSHS_A_nonneg 3 ![lam₁, lam₂, lam₃] ![μ₁, μ₂, μ₃])
      (fun q i ↦ by rw [heteroSHS_b_apply, one_mul]; exact heteroStationaryDist_pos hlam q)
      (isStationaryDist_heteroSHS hlam) hv_sol hODE hπ_lim
  rw [heteroSHS_three_servers_aoi_eq hlam₁ hlam₂ hlam₃ hμ₁ hμ₂ hμ₃ hv_sol] at hens htime
  exact ⟨hens, htime⟩

end Papers.arxiv_2106_07247
end

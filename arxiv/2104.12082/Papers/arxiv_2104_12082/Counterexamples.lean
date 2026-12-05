module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jahfar TK, Chithra AV, "Orderenergetic,
   hypoenergetic and equienergetic graphs resulting from some graph operations",
   arXiv:2104.12082, https://arxiv.org/abs/2104.12082. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_12082.Superpaths
public import Mathlib.Combinatorics.SimpleGraph.Paths

import PaperLib.Combinatorics.SpectralGraph.CanonicalGraphSpectra
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Counterexamples to Section 3 Observation 1 and Observation 2

Concrete counterexamples and formal disproofs (under standard Lean axioms) of the two false
observations stated in Section 3 (immediately after Corollary 3.6) of Jahfar T K and
Chithra A V (`arXiv:2104.12082`):

- **Observation 1 (disproved)**: `C_4 ⊕g K_2` is orderenergetic of order `6 = 2^2 + 2` with
  maximum degree `2 < 3 = Δ(SP(2, 1, 1, 2))`, refuting the claim that `symmSuperpathGraph m`
  achieves the minimum maximum degree among all orderenergetic graphs on `m^2 + m` vertices.
- **Observation 2 (disproved)**: `(P_4 × P_4) ⊕g \overline{K_4}` is orderenergetic of order `20`
  yet has the non-integer eigenvalue `(3 + √5) / 2 ∈ (2, 3)`, refuting the claim that every
  orderenergetic graph is integral.

## Main declarations

- `isOrderenergetic_cycleGraph_four_sum_top_two`, `maxDegree_cycleGraph_four_sum_top_two`,
  `not_symmSuperpathGraph_min_maxDegree_of_orderenergetic`, `observation1_hypotheses_nonvacuous`.
- `charpoly_adjMatrix_pathGraph_four`, `energy_pathGraph_four`,
  `isOrderenergetic_pathFour_tensorProd_sum_bot_four`,
  `not_isIntegral_pathFour_tensorProd_sum_bot_four`,
  `not_forall_orderenergetic_isIntegral`, `observation2_hypotheses_nonvacuous`.

## Source correspondence

Corresponds to `order_and_hypo_modified.tex`, Section 3,
lines 402–403 (Observation 1 and Observation 2).

## Formalization Notes

See `README.md#formalization-notes` for full documentation of Observation 1 and
Observation 2.
-/

public section

namespace Papers.arxiv_2104_12082

open scoped Matrix Polynomial Kronecker

section Counterexamples

private lemma degree_sum_inl {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (v : V₁) [Fintype (G₁.neighborSet v)] [Fintype ((G₁ ⊕g G₂).neighborSet (.inl v))] :
    (G₁ ⊕g G₂).degree (.inl v) = G₁.degree v := by
  rw [← SimpleGraph.card_neighborSet_eq_degree, ← SimpleGraph.card_neighborSet_eq_degree]
  refine Fintype.card_congr
    { toFun := fun ⟨x, hx⟩ ↦
        ⟨match x with | .inl w => w | .inr _ => absurd hx (by simp),
         by rcases x with w | w; · exact hx
            · simp at hx⟩
      invFun := fun ⟨w, hw⟩ ↦ ⟨.inl w, hw⟩
      left_inv := fun ⟨x, hx⟩ ↦ by rcases x with w | w; · rfl
                                   · simp at hx
      right_inv := fun ⟨_, _⟩ ↦ rfl }

private lemma degree_sum_inr {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (w : V₂) [Fintype (G₂.neighborSet w)] [Fintype ((G₁ ⊕g G₂).neighborSet (.inr w))] :
    (G₁ ⊕g G₂).degree (.inr w) = G₂.degree w := by
  rw [← SimpleGraph.card_neighborSet_eq_degree, ← SimpleGraph.card_neighborSet_eq_degree]
  refine Fintype.card_congr
    { toFun := fun ⟨x, hx⟩ ↦
        ⟨match x with | .inl _ => absurd hx (by simp) | .inr u => u,
         by rcases x with u | u; · simp at hx
            · exact hx⟩
      invFun := fun ⟨u, hu⟩ ↦ ⟨.inr u, hu⟩
      left_inv := fun ⟨x, hx⟩ ↦ by rcases x with u | u; · simp at hx
                                   · rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }

private lemma maxDegree_eq_of_iso {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (e : G₁ ≃g G₂) :
    G₁.maxDegree = G₂.maxDegree := by
  classical
  refine le_antisymm ?_ ?_
  · refine SimpleGraph.maxDegree_le_of_forall_degree_le _ _ fun v ↦ ?_
    rw [← e.degree_eq v]
    exact SimpleGraph.degree_le_maxDegree G₂ (e v)
  · refine SimpleGraph.maxDegree_le_of_forall_degree_le _ _ fun w ↦ ?_
    rw [← e.symm.degree_eq w]
    exact SimpleGraph.degree_le_maxDegree G₁ (e.symm w)

private def uliftGraph.{u, v} {V : Type v} (G : SimpleGraph V) : SimpleGraph (ULift.{u, v} V) :=
  G.comap ULift.down

private instance instDecidableRelUliftGraphAdj.{u, v} {V : Type v} (G : SimpleGraph V)
    [DecidableRel G.Adj] : DecidableRel (uliftGraph.{u, v} G).Adj :=
  fun a b ↦ inferInstanceAs (Decidable (G.Adj a.down b.down))

private def uliftGraphIso.{u, v} {V : Type v} (G : SimpleGraph V) :
    uliftGraph.{u, v} G ≃g G where
  toEquiv := Equiv.ulift
  map_rel_iff' := Iff.rfl

/-- The disconnected `6`-vertex graph `C_4 ⊕g K_2` is orderenergetic (`ε = 6 = |V|`). -/
theorem isOrderenergetic_cycleGraph_four_sum_top_two :
    IsOrderenergetic ((SimpleGraph.cycleGraph 4) ⊕g (⊤ : SimpleGraph (Fin 2))) := by
  refine isOrderenergetic_cycleGraph_four.sum ?_
  rw [isOrderenergetic_def, SimpleGraph.energy_top_fin_two, Fintype.card_fin]
  norm_num

/-- `C_4 ⊕g K_2` has maximum degree `2`, strictly less than `Δ(SP(2, 1, 1, 2)) = 3`. -/
theorem maxDegree_cycleGraph_four_sum_top_two :
    ((SimpleGraph.cycleGraph 4) ⊕g (⊤ : SimpleGraph (Fin 2))).maxDegree = 2 := by
  have hmax : ((SimpleGraph.cycleGraph 4) ⊕g (⊤ : SimpleGraph (Fin 2))).maxDegree ≤ 2 := by
    refine SimpleGraph.maxDegree_le_of_forall_degree_le _ _ ?_
    rintro (v | w)
    · rw [degree_sum_inl, (SimpleGraph.isRegularOfDegree_cycleGraph (by decide : 3 ≤ 4)) v]
    · rw [degree_sum_inr]
      simp
  have hge : 2 ≤ ((SimpleGraph.cycleGraph 4) ⊕g (⊤ : SimpleGraph (Fin 2))).maxDegree := by
    have hv := SimpleGraph.degree_le_maxDegree
      ((SimpleGraph.cycleGraph 4) ⊕g (⊤ : SimpleGraph (Fin 2))) (.inl (0 : Fin 4))
    rw [degree_sum_inl, (SimpleGraph.isRegularOfDegree_cycleGraph (by decide : 3 ≤ 4)) 0] at hv
    exact hv
  exact le_antisymm hmax hge

/-- It is false that `SP(m, 1, m - 1, 2, ..., 2, m - 1, 1, m)` has minimum maximum degree among
all orderenergetic graphs on `m ^ 2 + m` vertices (`C_4 ⊕g K_2` has `6 = 2 ^ 2 + 2` vertices, is
orderenergetic, and has `Δ = 2 < 3 = Δ(SP(2, 1, 1, 2))`). -/
theorem not_symmSuperpathGraph_min_maxDegree_of_orderenergetic.{u} :
    ¬ (∀ (m : ℕ) (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
        [DecidableRel G.Adj],
        1 ≤ m → IsOrderenergetic G → Fintype.card V = m ^ 2 + m →
          (symmSuperpathGraph m).maxDegree ≤ G.maxDegree) := by
  intro hall
  let G₀ := (SimpleGraph.cycleGraph 4) ⊕g (⊤ : SimpleGraph (Fin 2))
  let G : SimpleGraph (ULift.{u} (Fin 4 ⊕ Fin 2)) := uliftGraph G₀
  let e : G ≃g G₀ := uliftGraphIso G₀
  have hord : IsOrderenergetic G :=
    (isOrderenergetic_iff_of_iso e).mpr isOrderenergetic_cycleGraph_four_sum_top_two
  have hbound := hall 2 (ULift.{u} (Fin 4 ⊕ Fin 2)) G (by decide) hord (by simp)
  rw [maxDegree_symmSuperpathGraph (by decide), maxDegree_eq_of_iso e,
    maxDegree_cycleGraph_four_sum_top_two] at hbound
  omega

/-- Non-vacuity witness for the minimum-maximum-degree hypotheses at `m = 2`: both
`SP(2, 1, 1, 2)` and `C_4 ⊕g K_2` satisfy `1 ≤ 2`, `IsOrderenergetic`, and
`Fintype.card V = 2 ^ 2 + 2`. -/
theorem observation1_hypotheses_nonvacuous :
    IsOrderenergetic (symmSuperpathGraph 2) ∧
      Fintype.card (Σ i : Fin (2 * 2), Fin (symmSuperpathSizes 2 i)) = 2 ^ 2 + 2 ∧
      IsOrderenergetic ((SimpleGraph.cycleGraph 4) ⊕g (⊤ : SimpleGraph (Fin 2))) ∧
      Fintype.card (Fin 4 ⊕ Fin 2) = 2 ^ 2 + 2 :=
  ⟨isOrderenergetic_symmSuperpathGraph 2,
    by rw [card_symmSuperpath_vertex]; norm_num,
    isOrderenergetic_cycleGraph_four_sum_top_two,
    by simp⟩

/-- Characteristic polynomial of the path graph `P_4`: `X ^ 4 - 3 * X ^ 2 + 1`. -/
theorem charpoly_adjMatrix_pathGraph_four (R : Type*) [CommRing R] :
    ((SimpleGraph.pathGraph 4).adjMatrix R).charpoly =
      Polynomial.X ^ 4 - 3 * Polynomial.X ^ 2 + 1 := by
  have h2 := SimpleGraph.charpoly_adjMatrix_pathGraph_add_two R 0
  have h3 := SimpleGraph.charpoly_adjMatrix_pathGraph_add_two R 1
  have h4 := SimpleGraph.charpoly_adjMatrix_pathGraph_add_two R 2
  simp only [Nat.reduceAdd, SimpleGraph.charpoly_adjMatrix_pathGraph_zero,
    SimpleGraph.charpoly_adjMatrix_pathGraph_one] at h2 h3 h4
  rw [h4, h3, h2]
  ring

/-- The path graph `P_4` has energy `2 * √5`. -/
theorem energy_pathGraph_four :
    (SimpleGraph.pathGraph 4).energy = 2 * Real.sqrt 5 := by
  let φ : ℝ := (1 + Real.sqrt 5) / 2
  let ψ : ℝ := (1 - Real.sqrt 5) / 2
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hfac :
      Polynomial.X ^ 4 - 3 * Polynomial.X ^ 2 + 1 =
        (Polynomial.X - Polynomial.C φ) * (Polynomial.X - Polynomial.C (-φ)) *
          ((Polynomial.X - Polynomial.C ψ) * (Polynomial.X - Polynomial.C (-ψ))) := by
    have hp : (Polynomial.X - Polynomial.C φ) * (Polynomial.X - Polynomial.C (-φ)) =
        Polynomial.X ^ 2 - Polynomial.C (φ ^ 2) := by
      rw [map_neg, map_pow]
      ring
    have hq : (Polynomial.X - Polynomial.C ψ) * (Polynomial.X - Polynomial.C (-ψ)) =
        Polynomial.X ^ 2 - Polynomial.C (ψ ^ 2) := by
      rw [map_neg, map_pow]
      ring
    have hsum : φ ^ 2 + ψ ^ 2 = 3 := by dsimp [φ, ψ]; linarith [h5]
    have hprod : φ ^ 2 * ψ ^ 2 = 1 := by
      dsimp [φ, ψ]
      nlinarith [h5]
    rw [hp, hq]
    calc
      Polynomial.X ^ 4 - 3 * Polynomial.X ^ 2 + 1
          = Polynomial.X ^ 4 - Polynomial.C (φ ^ 2 + ψ ^ 2) * Polynomial.X ^ 2 +
              Polynomial.C (φ ^ 2 * ψ ^ 2) := by
        rw [hsum, hprod, map_one, map_ofNat]
      _ = (Polynomial.X ^ 2 - Polynomial.C (φ ^ 2)) *
            (Polynomial.X ^ 2 - Polynomial.C (ψ ^ 2)) := by
        rw [map_add, map_mul]
        ring
  rw [SimpleGraph.energy_eq_charpolyEnergy, Matrix.charpolyEnergy_def,
    charpoly_adjMatrix_pathGraph_four, hfac]
  have hne1 : (Polynomial.X - Polynomial.C φ) * (Polynomial.X - Polynomial.C (-φ)) ≠ 0 :=
    mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)
  have hne2 : (Polynomial.X - Polynomial.C ψ) * (Polynomial.X - Polynomial.C (-ψ)) ≠ 0 :=
    mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)
  rw [Polynomial.roots_mul (mul_ne_zero hne1 hne2), Polynomial.roots_mul hne1,
    Polynomial.roots_mul hne2, Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C,
    Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
  simp only [Multiset.map_add, Multiset.map_singleton, Multiset.sum_add, Multiset.sum_singleton,
    abs_neg]
  have hsqrt5_gt : 1 < Real.sqrt 5 := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ < Real.sqrt 5 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hφ_pos : 0 < φ := by dsimp [φ]; linarith
  have hψ_neg : ψ < 0 := by dsimp [ψ]; linarith
  rw [abs_of_pos hφ_pos, abs_of_neg hψ_neg]
  dsimp [φ, ψ]
  ring

/-- The `20`-vertex graph `(P_4 × P_4) ⊕g \overline{K_4}` is orderenergetic. -/
theorem isOrderenergetic_pathFour_tensorProd_sum_bot_four :
    IsOrderenergetic
      (((SimpleGraph.pathGraph 4).tensorProd (SimpleGraph.pathGraph 4)) ⊕g
        (⊥ : SimpleGraph (Fin 4))) := by
  rw [isOrderenergetic_def, energy_sum, energy_tensorProd, energy_pathGraph_four,
    SimpleGraph.energy_bot, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  push_cast
  nlinarith [h5]

/-- `(P_4 × P_4) ⊕g \overline{K_4}` has the non-integer eigenvalue `(3 + √5) / 2 ∈ (2, 3)`,
hence is not integral. -/
theorem not_isIntegral_pathFour_tensorProd_sum_bot_four :
    ¬ (((SimpleGraph.pathGraph 4).tensorProd (SimpleGraph.pathGraph 4)) ⊕g
        (⊥ : SimpleGraph (Fin 4))).IsIntegral := by
  rw [SimpleGraph.isIntegral_iff]
  intro hall
  let φ : ℝ := (1 + Real.sqrt 5) / 2
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hφ_root : φ ∈ ((SimpleGraph.pathGraph 4).adjMatrix ℝ).charpoly.roots := by
    rw [Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero, Polynomial.IsRoot,
      charpoly_adjMatrix_pathGraph_four]
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_one]
    dsimp [φ]
    nlinarith [h5]
  have hprod_root :
      φ * φ ∈ (((SimpleGraph.pathGraph 4).tensorProd
        (SimpleGraph.pathGraph 4)).adjMatrix ℝ).charpoly.roots := by
    rw [SimpleGraph.adjMatrix_tensorProd,
      roots_charpoly_kronecker_of_isHermitian
        (SimpleGraph.pathGraph 4).isHermitian_adjMatrix_real
        (SimpleGraph.pathGraph 4).isHermitian_adjMatrix_real,
      Multiset.mem_map]
    exact ⟨(φ, φ), Multiset.mem_product.mpr ⟨hφ_root, hφ_root⟩, rfl⟩
  have hadj :
      (((SimpleGraph.pathGraph 4).tensorProd (SimpleGraph.pathGraph 4)) ⊕g
          (⊥ : SimpleGraph (Fin 4))).adjMatrix ℝ =
        Matrix.fromBlocks
          (((SimpleGraph.pathGraph 4).tensorProd (SimpleGraph.pathGraph 4)).adjMatrix ℝ)
          0 0 ((⊥ : SimpleGraph (Fin 4)).adjMatrix ℝ) := by
    ext (u | u) (v | v) <;> simp [SimpleGraph.adjMatrix_apply]
  have hsum_root : φ * φ ∈
      ((((SimpleGraph.pathGraph 4).tensorProd (SimpleGraph.pathGraph 4)) ⊕g
        (⊥ : SimpleGraph (Fin 4))).adjMatrix ℝ).charpoly.roots := by
    rw [hadj, Matrix.charpoly_fromBlocks_zero₁₂,
      Polynomial.roots_mul (mul_ne_zero (Matrix.charpoly_monic _).ne_zero
        (Matrix.charpoly_monic _).ne_zero),
      Multiset.mem_add]
    exact Or.inl hprod_root
  obtain ⟨k, hk⟩ := hall (φ * φ) hsum_root
  have hval : φ * φ = (3 + Real.sqrt 5) / 2 := by
    dsimp [φ]
    nlinarith [h5]
  have hgt2 : (2 : ℝ) < Real.sqrt 5 := by
    calc (2 : ℝ) = Real.sqrt (2 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ < Real.sqrt 5 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hlt3 : Real.sqrt 5 < (3 : ℝ) := by
    calc Real.sqrt 5 < Real.sqrt (3 ^ 2) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      _ = 3 := Real.sqrt_sq (by norm_num)
  have hk_gt : (2 : ℝ) < (k : ℝ) := by linarith
  have hk_lt : (k : ℝ) < (3 : ℝ) := by linarith
  have hk_gt_int : (2 : ℤ) < k := by exact_mod_cast hk_gt
  have hk_lt_int : k < (3 : ℤ) := by exact_mod_cast hk_lt
  omega

/-- Not every orderenergetic graph is integral (`(P_4 × P_4) ⊕g \overline{K_4}` is orderenergetic
of order `20` yet has non-integer eigenvalue `(3 + √5) / 2`). -/
theorem not_forall_orderenergetic_isIntegral.{u} :
    ¬ (∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        IsOrderenergetic G → G.IsIntegral) := by
  intro hall
  let G₀ := ((SimpleGraph.pathGraph 4).tensorProd (SimpleGraph.pathGraph 4)) ⊕g
    (⊥ : SimpleGraph (Fin 4))
  let G : SimpleGraph (ULift.{u} ((Fin 4 × Fin 4) ⊕ Fin 4)) := uliftGraph G₀
  let e : G ≃g G₀ := uliftGraphIso G₀
  have hord : IsOrderenergetic G :=
    (isOrderenergetic_iff_of_iso e).mpr isOrderenergetic_pathFour_tensorProd_sum_bot_four
  have hint : G.IsIntegral := hall (ULift.{u} ((Fin 4 × Fin 4) ⊕ Fin 4)) G hord
  exact not_isIntegral_pathFour_tensorProd_sum_bot_four (e.isIntegral_iff.mp hint)

/-- Non-vacuity witness for the orderenergetic-integrality claims: there exist both integral
(`SP(2, 1, 1, 2)`) and non-integral (`(P_4 × P_4) ⊕g \overline{K_4}`) orderenergetic graphs. -/
theorem observation2_hypotheses_nonvacuous :
    (IsOrderenergetic (symmSuperpathGraph 2) ∧ (symmSuperpathGraph 2).IsIntegral) ∧
      (IsOrderenergetic
          (((SimpleGraph.pathGraph 4).tensorProd (SimpleGraph.pathGraph 4)) ⊕g
            (⊥ : SimpleGraph (Fin 4))) ∧
        ¬ (((SimpleGraph.pathGraph 4).tensorProd (SimpleGraph.pathGraph 4)) ⊕g
            (⊥ : SimpleGraph (Fin 4))).IsIntegral) :=
  ⟨⟨isOrderenergetic_symmSuperpathGraph 2, isIntegral_symmSuperpathGraph 2⟩,
    ⟨isOrderenergetic_pathFour_tensorProd_sum_bot_four,
      not_isIntegral_pathFour_tensorProd_sum_bot_four⟩⟩

end Counterexamples

end Papers.arxiv_2104_12082

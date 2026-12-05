module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olga Kostyukova, Tatiana Tchemisova, "Face
   reduction and the immobile indices approaches to regularization of linear Copositive
   Programming problems", arXiv:2109.00080 (v1), https://arxiv.org/abs/2109.00080. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_00080.ImmobileAndReformulation
public import Papers.arxiv_2109_00080.SIPDuality

import Mathlib.Analysis.Convex.Cone.InnerDual
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algorithm `REG-LCoP`, Procedure `DAM`, Face Interpretation, and Compressed Modification

This module formalizes Section 4.2 of the paper under standard Lean axioms:

- **Section 4.2.1**: Algorithm `REG-LCoP` (`LinearCoP.sip0Feasible`,
  `LinearCoP.regLCoP_iter0_step`, `RegLCoPState`, `RegLCoPState.sipFeasible`, `dam_single_reduce`
  for procedure `DAM`, `RegLCoPState.step_of_not_neg_mu`, `RegLCoPTrace`, finite termination
  `LinearCoP.regLCoP_terminates` in at most $2^p - 1$ iterations, and Remark 2
  `LinearCoP.feasibleSet_eq_empty_iff_sip0`).
- **Section 4.2.2**: Face-reduction interpretation via `regFaceCone`, `regPStar`, dual cone
  formula `innerDual_regFaceCone`, and properties (I)–(III) together with the explicit face
  descriptions.
- **Section 4.2.3**: Compressed modification (`LinearCoP.compressed_modification`,
  `RegLCoPTrace.compressed`, `LinearCoP.regLCoP_terminates_compressed`) squeezing non-core
  iterations, preserving the cones $\mathcal{F}_m$ on compressed steps, satisfying (I)–(IV) on
  core iterations, and bounding the number of core iterations by $\dim(\mathrm{Ker}\, \mathcal{A})$.
-/

public section

namespace Papers.arxiv_2109_00080

open Matrix ProperCone Set
open scoped BigOperators RealInnerProductSpace

variable {n p : ℕ}

/-! ### Rank-Two Symmetric Outer Product and Exposed Face Step -/

/-- Symmetric rank-two outer product $u v^\top + v u^\top \in \mathcal{S}(p)$. -/
noncomputable def regRankTwo (u v : Fin p → ℝ) : SymmFrobenius (Fin p) :=
  SymmFrobenius.ofIsSymm (vecMulVec u v + vecMulVec v u)
    (by ext i j; simp [vecMulVec_apply, add_comm, mul_comm])

/-- Definitional formula for `regRankTwo`. -/
lemma regRankTwo_def (u v : Fin p → ℝ) :
    regRankTwo u v = SymmFrobenius.ofIsSymm (vecMulVec u v + vecMulVec v u)
      (by ext i j; simp [vecMulVec_apply, add_comm, mul_comm]) := by rfl

@[simp] lemma toMatrix_regRankTwo_apply (u v : Fin p → ℝ) (i j : Fin p) :
    (regRankTwo u v).toMatrix i j = u i * v j + v i * u j := by
  rw [regRankTwo_def, SymmFrobenius.toMatrix_ofIsSymm]; simp [vecMulVec_apply]

lemma regRankTwo_comm (u v : Fin p → ℝ) : regRankTwo u v = regRankTwo v u :=
  SymmFrobenius.ext fun _ _ ↦ by simp [add_comm]

lemma regRankTwo_zero_right (u : Fin p → ℝ) : regRankTwo u 0 = 0 :=
  SymmFrobenius.ext fun _ _ ↦ by simp

lemma regRankTwo_add_right (u v₁ v₂ : Fin p → ℝ) :
    regRankTwo u (v₁ + v₂) = regRankTwo u v₁ + regRankTwo u v₂ :=
  SymmFrobenius.ext fun _ _ ↦ by
    simp only [toMatrix_regRankTwo_apply, map_add, Matrix.add_apply, Pi.add_apply]; ring

lemma regRankTwo_smul_right (u : Fin p → ℝ) (r : ℝ) (v : Fin p → ℝ) :
    regRankTwo u (r • v) = r • regRankTwo u v :=
  SymmFrobenius.ext fun _ _ ↦ by
    simp only [toMatrix_regRankTwo_apply, map_smul, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
    ring

/-- Frobenius inner product with `regRankTwo`: $D \bullet (u v^\top + v u^\top) = 2 u^\top D v$. -/
theorem inner_regRankTwo (D : SymmFrobenius (Fin p)) (u v : Fin p → ℝ) :
    inner ℝ D (regRankTwo u v) = 2 * dotProduct u (D.toMatrix.mulVec v) := by
  rw [SymmFrobenius.inner_eq_sum]
  have h1 : ∑ i : Fin p, ∑ j : Fin p, D.toMatrix i j * (u i * v j) =
      dotProduct u (D.toMatrix.mulVec v) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have h2 : ∑ i : Fin p, ∑ j : Fin p, D.toMatrix i j * (v i * u j) =
      dotProduct u (D.toMatrix.mulVec v) := by
    rw [Finset.sum_comm]; simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [D.toMatrix_apply_comm j i]; ring
  have hexp : ∑ i : Fin p, ∑ j : Fin p, D.toMatrix i j * (regRankTwo u v).toMatrix i j =
      (∑ i : Fin p, ∑ j : Fin p, D.toMatrix i j * (u i * v j)) +
      (∑ i : Fin p, ∑ j : Fin p, D.toMatrix i j * (v i * u j)) := by
    simp only [toMatrix_regRankTwo_apply, mul_add, Finset.sum_add_distrib]
  rw [hexp, h1, h2]; ring

private noncomputable def faceInterPerp (F : PointedCone.Face (copositivePointedCone p))
    (Y : SymmFrobenius (Fin p)) (hY : Y ∈ ProperCone.innerDual (F : Set (SymmFrobenius (Fin p)))) :
    PointedCone.Face (copositivePointedCone p) where
  carrier := {D ∈ (F : Set (SymmFrobenius (Fin p))) | inner ℝ D Y = 0}
  add_mem' {D₁ D₂} h₁ h₂ :=
    ⟨F.toPointedCone.add_mem h₁.1 h₂.1, by rw [inner_add_left, h₁.2, h₂.2, add_zero]⟩
  zero_mem' := ⟨F.toPointedCone.zero_mem, inner_zero_left Y⟩
  smul_mem' c {D} hD := ⟨F.toPointedCone.smul_mem c.2 hD.1, by
    change inner ℝ ((c : ℝ) • D) Y = 0; rw [real_inner_smul_left, hD.2, mul_zero]⟩
  isFaceOf :=
    { le := fun _ hD ↦ F.toPointedCone_le hD.1
      mem_of_smul_add_mem := fun {D₁ D₂ a} h₁ h₂ ha hsum ↦ by
        have h1F : D₁ ∈ F := F.isFaceOf.mem_of_smul_add_mem h₁ h₂ ha hsum.1
        have h2F : D₂ ∈ F :=
          F.isFaceOf.mem_of_add_mem_right ((copositivePointedCone p).smul_mem ha.le h₁) h₂ hsum.1
        have hlin : a * inner ℝ D₁ Y + inner ℝ D₂ Y = 0 := by
          have := hsum.2; rwa [inner_add_left, real_inner_smul_left] at this
        exact ⟨h1F, by nlinarith [(ProperCone.mem_innerDual.mp hY) h1F,
          (ProperCone.mem_innerDual.mp hY) h2F]⟩ }

private lemma coe_faceInterPerp (F : PointedCone.Face (copositivePointedCone p))
    (Y : SymmFrobenius (Fin p)) (hY : Y ∈ ProperCone.innerDual (F : Set (SymmFrobenius (Fin p)))) :
    (faceInterPerp F Y hY : Set (SymmFrobenius (Fin p))) =
      {D ∈ (F : Set (SymmFrobenius (Fin p))) | inner ℝ D Y = 0} := by rfl

private lemma quadForm_eval_eq (P : LinearCoP n p) (x : Fin n → ℝ) (t : Fin p → ℝ) :
    quadForm (P.eval x) t = quadForm P.A₀ t + dotProduct (fun j ↦ quadForm (P.A j) t) x := by
  rw [LinearCoP.eval_def, quadForm_add_matrix, add_comm]; congr 1
  simp only [quadForm_eq_inner_outerSelf, sum_inner, real_inner_smul_left, dotProduct]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma mulVec_eval_apply (P : LinearCoP n p) (x : Fin n → ℝ) (τ : Fin p → ℝ) (k : Fin p) :
    ((P.eval x).toMatrix.mulVec τ) k =
      (P.A₀.toMatrix.mulVec τ) k + dotProduct (fun j ↦ ((P.A j).toMatrix.mulVec τ) k) x := by
  rw [LinearCoP.eval_def, map_add, map_sum, Matrix.add_mulVec, Pi.add_apply, add_comm]; congr 1
  simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, map_smul, Matrix.smul_apply, smul_eq_mul,
    Finset.sum_mul]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-! ### Section 4.2.1: Iteration 0 (`SIP_0`) and Remark 2 -/

/-- Feasible set of the Iteration 0 semi-infinite program $SIP_0$:
$\{(x, \mu) \in \mathbb{R}^n \times \mathbb{R} : t^\top \mathcal{A}(x) t + \mu \ge 0 \ \forall
t \in T\}$. -/
def LinearCoP.sip0Feasible (P : LinearCoP n p) : Set ((Fin n → ℝ) × ℝ) :=
  {q | ∀ t ∈ simplexSet p, 0 ≤ quadForm (P.eval q.1) t + q.2}

/-- Definitional equality for `LinearCoP.sip0Feasible`. -/
lemma LinearCoP.sip0Feasible_def (P : LinearCoP n p) :
    P.sip0Feasible = {q | ∀ t ∈ simplexSet p, 0 ≤ quadForm (P.eval q.1) t + q.2} := by rfl

@[simp]
lemma LinearCoP.mem_sip0Feasible_iff (P : LinearCoP n p) {q : (Fin n → ℝ) × ℝ} :
    q ∈ P.sip0Feasible ↔ ∀ t ∈ simplexSet p, 0 ≤ quadForm (P.eval q.1) t + q.2 := by rfl

/-- Regularity (Slater condition) of $SIP_0$ when $A_0 \in \mathcal{COP}^p$: $(0, 1)$ strictly
satisfies all constraints. -/
theorem LinearCoP.sip0_regular (P : LinearCoP n p) (hA0 : P.A₀ ∈ copositiveCone (Fin p)) :
    ((0 : Fin n → ℝ), (1 : ℝ)) ∈ P.sip0Feasible ∧
    ∀ t ∈ simplexSet p, 0 < quadForm (P.eval 0) t + 1 := by
  have hpos : ∀ t ∈ simplexSet p, 0 < quadForm (P.eval 0) t + 1 := fun t ht ↦ by
    rw [P.eval_zero]; linarith [mem_copositiveCone_iff_forall_simplexSet.mp hA0 t ht]
  exact ⟨fun t ht ↦ (hpos t ht).le, hpos⟩

/-- Branch 1 of Iteration 0: $SIP_0$ admits a feasible solution $(\bar{x}, \bar{\mu})$ with
$\bar{\mu} < 0$ if and only if the linear copositive program satisfies the Slater condition. -/
theorem LinearCoP.hasSlater_iff_exists_sip0Feasible_neg (P : LinearCoP n p) :
    (∃ q ∈ P.sip0Feasible, q.2 < 0) ↔ P.HasSlater := by
  rw [P.hasSlater_iff]
  constructor
  · rintro ⟨⟨x, μ⟩, hq, hμ⟩; exact ⟨x, fun t ht ↦ by linarith [hq t ht]⟩
  · rintro ⟨x, hx⟩
    by_cases hp : p = 0
    · subst hp; refine ⟨(x, -1), fun t ht ↦ ?_, by norm_num⟩
      have hsum := (mem_simplexSet_iff.mp ht).2; simp at hsum
    · have hTne : (simplexSet p).Nonempty := nonempty_simplexSet (Nat.pos_of_ne_zero hp)
      rcases (isCompact_simplexSet p).exists_isMinOn hTne
          (continuous_quadForm (P.eval x)).continuousOn with ⟨t₀, ht₀, hmin⟩
      refine ⟨(x, -quadForm (P.eval x) t₀), fun t ht ↦ ?_, neg_lt_zero.mpr (hx t₀ ht₀)⟩
      have hle : quadForm (P.eval x) t₀ ≤ quadForm (P.eval x) t := hmin ht
      dsimp only; linarith

/-- Equivalence between feasibility in the linear copositive program and $(x, 0)$ being feasible
for $SIP_0$. -/
theorem LinearCoP.mem_feasibleSet_iff_zero_mem_sip0Feasible (P : LinearCoP n p) {x : Fin n → ℝ} :
    x ∈ P.feasibleSet ↔ (x, (0 : ℝ)) ∈ P.sip0Feasible := by
  rw [P.mem_feasibleSet_iff_forall_simplexSet, P.mem_sip0Feasible_iff]; simp

/-- Infeasibility of the linear copositive program is characterized by strict positivity of
$\mu$ on all feasible points of $SIP_0$. -/
theorem LinearCoP.feasibleSet_eq_empty_iff_sip0 (P : LinearCoP n p) :
    P.feasibleSet = ∅ ↔ ∀ q ∈ P.sip0Feasible, 0 < q.2 := by
  constructor
  · intro hemp ⟨x, μ⟩ hq; by_contra hle; push Not at hle
    have hx : x ∈ P.feasibleSet :=
      P.mem_feasibleSet_iff_forall_simplexSet.mpr fun t ht ↦ by linarith [hq t ht]
    rw [hemp] at hx; exact hx
  · intro hpos; rw [Set.eq_empty_iff_forall_notMem]
    exact fun x hx ↦ absurd (hpos (x, 0) ((P.mem_feasibleSet_iff_zero_mem_sip0Feasible).mp hx))
      (lt_irrefl 0)

/-- Branch 2 of Iteration 0: when $A_0 \in \mathcal{COP}^p$ and $(0, 0)$ is optimal for $SIP_0$,
Carathéodory optimality yields $1 \le k \le n + 1$ immobile indices $\tau(i) \in T_{im}$ with
positive weights summing to $1$ and first-order zero equations on $P_+(\tau(i))$. -/
theorem LinearCoP.regLCoP_iter0_step (P : LinearCoP n p) (hA0 : P.A₀ ∈ copositiveCone (Fin p))
    (hopt : ∀ q ∈ P.sip0Feasible, 0 ≤ q.2) :
    ∃ (k : ℕ) (τ : Fin k → Fin p → ℝ) (γ : Fin k → ℝ),
      1 ≤ k ∧ k ≤ n + 1 ∧
      (∀ i, τ i ∈ simplexSet p) ∧
      (∀ i, 0 < γ i) ∧ ∑ i : Fin k, γ i = 1 ∧
      (∑ i : Fin k, γ i * quadForm P.A₀ (τ i) = 0) ∧
      (∀ j : Fin n, ∑ i : Fin k, γ i * quadForm (P.A j) (τ i) = 0) ∧
      (∀ i, τ i ∈ P.immobileIndices) ∧
      (∀ i, ∀ l ∈ posSupport (τ i), ∀ x ∈ P.feasibleSet,
        ((P.eval x).toMatrix.mulVec (τ i)) l = 0) := by
  let a : (Fin p → ℝ) → Fin n → ℝ := fun t j ↦ quadForm (P.A j) t
  rcases sip_optimality_caratheodory (ι := Fin 0) (b := Fin.elim0) (b₀ := Fin.elim0)
      (isCompact_simplexSet p)
      ((continuous_pi fun j ↦ continuous_quadForm (P.A j)).continuousOn)
      (continuous_quadForm P.A₀).continuousOn
      (fun t ht ↦ mem_copositiveCone_iff_forall_simplexSet.mp hA0 t ht) (fun i ↦ i.elim0)
      (fun x μ hfeas _ ↦ hopt (x, μ) fun t ht ↦ by
        have h := hfeas t ht; rwa [quadForm_eval_eq]) with
    ⟨k, τ, γ, _, hk1, hkn, hτT, hγ, hγsum, _, _, hsum0, hsumA⟩
  simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] at hsum0 hsumA
  have hsumAj : ∀ j : Fin n, ∑ i : Fin k, γ i * quadForm (P.A j) (τ i) = 0 :=
    fun j ↦ by simpa [a] using congrFun hsumA j
  have htim : ∀ i : Fin k, τ i ∈ P.immobileIndices := fun i ↦ by
    refine P.mem_immobileIndices_iff.mpr ⟨hτT i, fun x hx ↦ ?_⟩
    have htot : ∑ r : Fin k, γ r * quadForm (P.eval x) (τ r) = 0 := by
      have hexp : ∑ r : Fin k, γ r * quadForm (P.eval x) (τ r) =
          (∑ r : Fin k, γ r * quadForm P.A₀ (τ r)) +
          ∑ j : Fin n, x j * (∑ r : Fin k, γ r * quadForm (P.A j) (τ r)) := by
        simp only [quadForm_eval_eq, dotProduct, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring
      rw [hexp, hsum0, zero_add]
      exact Finset.sum_eq_zero fun j _ ↦ by rw [hsumAj j, mul_zero]
    have hnn : ∀ r : Fin k, 0 ≤ γ r * quadForm (P.eval x) (τ r) := fun r ↦
      mul_nonneg (hγ r).le ((P.mem_feasibleSet_iff_forall_simplexSet.mp hx) (τ r) (hτT r))
    exact (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦ hnn r).mp htot i
      (Finset.mem_univ i))).resolve_left (hγ i).ne'
  refine ⟨k, τ, γ, hk1, hkn, hτT, hγ, hγsum, hsum0, hsumAj, htim, fun i l hl x hx ↦ ?_⟩
  exact (mulVec_nonneg_and_eq_zero_of_quadForm_eq_zero (P.mem_feasibleSet_iff.mp hx)
    (mem_simplexSet_iff.mp (hτT i)).1 ((P.mem_immobileIndices_iff.mp (htim i)).2 x hx)).2 l hl

/-! ### Iteration $m$ State, `SIP_m`, and Face Cones $\mathcal{F}_m$, $\mathcal{P}_m^*$ -/

/-- State maintained at the start of Iteration $m \ge 1$ of `REG-LCoP`. -/
structure RegLCoPState (P : LinearCoP n p) where
  /-- Number of accumulated immobile indices $|I_m|$. -/
  size : ℕ
  /-- Positivity of $|I_m|$. -/
  size_pos : 0 < size
  /-- Accumulated immobile indices $\tau(i)$, $i \in I_m$. -/
  τ : Fin size → Fin p → ℝ
  /-- Active equality coordinate sets $L_m(i) \subseteq P$. -/
  L : Fin size → Finset (Fin p)
  /-- Each $\tau(i)$ lies in $T_{im}$. -/
  τ_mem_immobile : ∀ i, τ i ∈ P.immobileIndices
  /-- Inclusion $P_+(\tau(i)) \subseteq L_m(i)$. -/
  posSupport_subset : ∀ i, posSupport (τ i) ⊆ L i
  /-- Vanishing of $(A(x)\tau(i))_k$ for all $k \in L_m(i)$ and all feasible $x \in X$. -/
  mulVec_eq_zero : ∀ i, ∀ k ∈ L i, ∀ x ∈ P.feasibleSet,
    ((P.eval x).toMatrix.mulVec (τ i)) k = 0

/-- Finite subset $W_m := \{\tau(i) : i \in I_m\} \subseteq T_{im}$. -/
noncomputable def RegLCoPState.W {P : LinearCoP n p} (S : RegLCoPState P) : Finset (Fin p → ℝ) :=
  by classical exact Finset.univ.image S.τ

/-- Definitional expansion of `RegLCoPState.W`. -/
lemma RegLCoPState.W_def {P : LinearCoP n p} (S : RegLCoPState P) :
    S.W = by classical exact Finset.univ.image S.τ := by rfl

@[simp] lemma RegLCoPState.mem_W_iff {P : LinearCoP n p} (S : RegLCoPState P) {t : Fin p → ℝ} :
    t ∈ S.W ↔ ∃ i : Fin S.size, S.τ i = t := by classical simp [RegLCoPState.W_def]

lemma RegLCoPState.W_nonempty {P : LinearCoP n p} (S : RegLCoPState P) : S.W.Nonempty :=
  ⟨S.τ ⟨0, S.size_pos⟩, S.mem_W_iff.mpr ⟨⟨0, S.size_pos⟩, rfl⟩⟩

lemma RegLCoPState.W_subset_immobileIndices {P : LinearCoP n p} (S : RegLCoPState P) :
    ∀ t ∈ S.W, t ∈ P.immobileIndices := fun _ ht ↦ by
  rcases S.mem_W_iff.mp ht with ⟨i, rfl⟩; exact S.τ_mem_immobile i

lemma RegLCoPState.W_subset_simplexSet {P : LinearCoP n p} (S : RegLCoPState P) :
    ∀ t ∈ S.W, t ∈ simplexSet p :=
  fun t ht ↦ (P.mem_immobileIndices_iff.mp (S.W_subset_immobileIndices t ht)).1

lemma RegLCoPState.calX_W_eq_feasibleSet {P : LinearCoP n p} (S : RegLCoPState P) :
    P.calX S.W = P.feasibleSet :=
  P.theorem1_calX_eq_feasibleSet S.W_nonempty S.W_subset_immobileIndices

/-- Feasible set of the Iteration $m$ semi-infinite program $SIP_m$. -/
def RegLCoPState.sipFeasible {P : LinearCoP n p} (S : RegLCoPState P) : Set ((Fin n → ℝ) × ℝ) :=
  {q | (∀ i, ∀ k ∈ S.L i, ((P.eval q.1).toMatrix.mulVec (S.τ i)) k = 0) ∧
       (∀ i, ∀ k, k ∉ S.L i → 0 ≤ ((P.eval q.1).toMatrix.mulVec (S.τ i)) k) ∧
       (∀ t ∈ omegaSet S.W, 0 ≤ quadForm (P.eval q.1) t + q.2)}

/-- Definitional equality for `RegLCoPState.sipFeasible`. -/
lemma RegLCoPState.sipFeasible_def {P : LinearCoP n p} (S : RegLCoPState P) :
    S.sipFeasible =
      {q | (∀ i, ∀ k ∈ S.L i, ((P.eval q.1).toMatrix.mulVec (S.τ i)) k = 0) ∧
           (∀ i, ∀ k, k ∉ S.L i → 0 ≤ ((P.eval q.1).toMatrix.mulVec (S.τ i)) k) ∧
           (∀ t ∈ omegaSet S.W, 0 ≤ quadForm (P.eval q.1) t + q.2)} := by rfl

@[simp] lemma RegLCoPState.mem_sipFeasible_iff {P : LinearCoP n p} (S : RegLCoPState P)
    {q : (Fin n → ℝ) × ℝ} :
    q ∈ S.sipFeasible ↔
      (∀ i, ∀ k ∈ S.L i, ((P.eval q.1).toMatrix.mulVec (S.τ i)) k = 0) ∧
      (∀ i, ∀ k, k ∉ S.L i → 0 ≤ ((P.eval q.1).toMatrix.mulVec (S.τ i)) k) ∧
      (∀ t ∈ omegaSet S.W, 0 ≤ quadForm (P.eval q.1) t + q.2) := by rfl

/-- Final-step feasibility equivalence: $x \in X$ if and only if $(x, 0)$ is feasible for $SIP_m$.
-/
theorem RegLCoPState.mem_feasibleSet_iff_zero_mem_sipFeasible {P : LinearCoP n p}
    (S : RegLCoPState P) {x : Fin n → ℝ} : x ∈ P.feasibleSet ↔ (x, (0 : ℝ)) ∈ S.sipFeasible := by
  constructor
  · intro hx
    refine ⟨fun i k hk ↦ S.mulVec_eq_zero i k hk x hx, fun i k _ ↦ ?_, fun t ht ↦ ?_⟩
    · rcases P.mem_immobileIndices_iff.mp (S.τ_mem_immobile i) with ⟨hτT, hτ0⟩
      exact (mulVec_nonneg_and_eq_zero_of_quadForm_eq_zero (P.mem_feasibleSet_iff.mp hx)
        (mem_simplexSet_iff.mp hτT).1 (hτ0 x hx)).1 k
    · rw [add_zero]
      exact (P.mem_feasibleSet_iff_forall_simplexSet.mp hx) t (mem_omegaSet_iff.mp ht).1
  · intro hfeas; rw [← S.calX_W_eq_feasibleSet, P.mem_calX_iff]
    refine ⟨fun τ hτ k ↦ ?_, fun t ht ↦ by simpa using hfeas.2.2 t ht⟩
    rcases S.mem_W_iff.mp hτ with ⟨i, rfl⟩
    by_cases hk : k ∈ S.L i
    · rw [hfeas.1 i k hk]
    · exact hfeas.2.1 i k hk

/-- Regularity (Slater-type condition) of $SIP_m$ when $A_0 \in \mathcal{COP}^p$: $(0, 1)$ is
feasible and strictly satisfies the semi-infinite constraints on $\Omega(W_m)$. -/
theorem RegLCoPState.sip_regular {P : LinearCoP n p} (S : RegLCoPState P)
    (hA0 : P.A₀ ∈ copositiveCone (Fin p)) :
    ((0 : Fin n → ℝ), (1 : ℝ)) ∈ S.sipFeasible ∧
    ∀ t ∈ omegaSet S.W, 0 < quadForm (P.eval 0) t + 1 := by
  have h0 : ((0 : Fin n → ℝ), (0 : ℝ)) ∈ S.sipFeasible :=
    S.mem_feasibleSet_iff_zero_mem_sipFeasible.mp
      (by simpa [LinearCoP.mem_feasibleSet_iff] using hA0)
  have hpos : ∀ t ∈ omegaSet S.W, 0 < quadForm (P.eval 0) t + 1 :=
    fun t ht ↦ by linarith [h0.2.2 t ht]
  exact ⟨⟨h0.1, h0.2.1, fun t ht ↦ (hpos t ht).le⟩, hpos⟩

/-- Termination witness: any feasible point $(\bar{x}, \bar{\mu})$ of $SIP_m$ with
$\bar{\mu} < 0$ yields $\bar{x} \in X$ strictly positive on $\Omega(W_m)$. -/
theorem RegLCoPState.slater_of_neg_mu {P : LinearCoP n p} (S : RegLCoPState P)
    {xBar : Fin n → ℝ} {μBar : ℝ} (hfeas : (xBar, μBar) ∈ S.sipFeasible) (hμ : μBar < 0) :
    xBar ∈ P.feasibleSet ∧ ∀ t ∈ omegaSet S.W, 0 < quadForm (P.eval xBar) t := by
  have hpos : ∀ t ∈ omegaSet S.W, 0 < quadForm (P.eval xBar) t :=
    fun t ht ↦ by linarith [hfeas.2.2 t ht]
  exact ⟨S.mem_feasibleSet_iff_zero_mem_sipFeasible.mpr
    ⟨hfeas.1, hfeas.2.1, fun t ht ↦ by rw [add_zero]; exact (hpos t ht).le⟩, hpos⟩

/-- Explicit face cone $\mathcal{F}_m$ associated with state $S$. -/
noncomputable def regFaceCone {P : LinearCoP n p} (S : RegLCoPState P) :
    PointedCone ℝ (SymmFrobenius (Fin p)) where
  carrier := {D | D ∈ copositiveCone (Fin p) ∧
    (∀ i, ∀ k ∈ S.L i, (D.toMatrix.mulVec (S.τ i)) k = 0) ∧
    (∀ i, ∀ k, k ∉ S.L i → 0 ≤ (D.toMatrix.mulVec (S.τ i)) k)}
  add_mem' {D₁ D₂} h₁ h₂ := ⟨(copositiveCone (Fin p)).add_mem h₁.1 h₂.1,
    fun i k hk ↦ by
      rw [map_add, Matrix.add_mulVec, Pi.add_apply, h₁.2.1 i k hk, h₂.2.1 i k hk, add_zero],
    fun i k hk ↦ by
      rw [map_add, Matrix.add_mulVec, Pi.add_apply]
      exact add_nonneg (h₁.2.2 i k hk) (h₂.2.2 i k hk)⟩
  zero_mem' := ⟨(copositiveCone (Fin p)).zero_mem, fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp⟩
  smul_mem' c {D} hD := ⟨(copositiveCone (Fin p)).toPointedCone.smul_mem c.2 hD.1,
    fun i k hk ↦ by
      change (((c : ℝ) • D).toMatrix.mulVec (S.τ i)) k = 0
      rw [map_smul, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, hD.2.1 i k hk, mul_zero],
    fun i k hk ↦ by
      change 0 ≤ (((c : ℝ) • D).toMatrix.mulVec (S.τ i)) k
      rw [map_smul, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
      exact mul_nonneg c.2 (hD.2.2 i k hk)⟩

/-- Definitional carrier equality for `regFaceCone`. -/
lemma regFaceCone_def {P : LinearCoP n p} (S : RegLCoPState P) :
    (regFaceCone S : Set (SymmFrobenius (Fin p))) = {D | D ∈ copositiveCone (Fin p) ∧
      (∀ i, ∀ k ∈ S.L i, (D.toMatrix.mulVec (S.τ i)) k = 0) ∧
      (∀ i, ∀ k, k ∉ S.L i → 0 ≤ (D.toMatrix.mulVec (S.τ i)) k)} := by rfl

@[simp] lemma mem_regFaceCone_iff {P : LinearCoP n p} {S : RegLCoPState P}
    {D : SymmFrobenius (Fin p)} : D ∈ regFaceCone S ↔ D ∈ copositiveCone (Fin p) ∧
      (∀ i, ∀ k ∈ S.L i, (D.toMatrix.mulVec (S.τ i)) k = 0) ∧
      (∀ i, ∀ k, k ∉ S.L i → 0 ≤ (D.toMatrix.mulVec (S.τ i)) k) := by rfl

/-- Polyhedral dual summand $\mathcal{P}_m^*$. -/
noncomputable def regPStar {P : LinearCoP n p} (S : RegLCoPState P) :
    PointedCone ℝ (SymmFrobenius (Fin p)) where
  carrier := {M | ∃ lam : Fin S.size → Fin p → ℝ,
    (∀ i, ∀ k, k ∉ S.L i → 0 ≤ lam i k) ∧ M = ∑ i : Fin S.size, regRankTwo (S.τ i) (lam i)}
  add_mem' {M₁ M₂} h₁ h₂ := by
    rcases h₁ with ⟨lam₁, hlam₁, rfl⟩; rcases h₂ with ⟨lam₂, hlam₂, rfl⟩
    refine ⟨fun i ↦ lam₁ i + lam₂ i, fun i k hk ↦ add_nonneg (hlam₁ i k hk) (hlam₂ i k hk), ?_⟩
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ (regRankTwo_add_right (S.τ i) (lam₁ i) (lam₂ i)).symm
  zero_mem' := ⟨0, fun _ _ _ ↦ le_rfl, by simp [regRankTwo_zero_right]⟩
  smul_mem' c {M} hM := by
    rcases hM with ⟨lam, hlam, rfl⟩
    refine ⟨fun i ↦ (c : ℝ) • lam i, fun i k hk ↦ mul_nonneg c.2 (hlam i k hk), ?_⟩
    change (c : ℝ) • ∑ i : Fin S.size, regRankTwo (S.τ i) (lam i) = _
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (regRankTwo_smul_right (S.τ i) (c : ℝ) (lam i)).symm

/-- Definitional carrier equality for `regPStar`. -/
lemma regPStar_def {P : LinearCoP n p} (S : RegLCoPState P) :
    (regPStar S : Set (SymmFrobenius (Fin p))) = {M | ∃ lam : Fin S.size → Fin p → ℝ,
      (∀ i, ∀ k, k ∉ S.L i → 0 ≤ lam i k) ∧ M = ∑ i : Fin S.size, regRankTwo (S.τ i) (lam i)} := by
  rfl

@[simp] lemma mem_regPStar_iff {P : LinearCoP n p} {S : RegLCoPState P}
    {M : SymmFrobenius (Fin p)} : M ∈ regPStar S ↔ ∃ lam : Fin S.size → Fin p → ℝ,
      (∀ i, ∀ k, k ∉ S.L i → 0 ≤ lam i k) ∧ M = ∑ i : Fin S.size, regRankTwo (S.τ i) (lam i) := by
  rfl

/-- Dual cone formula: $\mathcal{F}_m^* = \mathrm{cl}(\mathcal{CP}^p + \mathcal{P}_m^*)$. -/
theorem innerDual_regFaceCone {P : LinearCoP n p} (S : RegLCoPState P) :
    (ProperCone.innerDual (regFaceCone S : Set (SymmFrobenius (Fin p))) :
      Set (SymmFrobenius (Fin p))) =
    closure (((completelyPositiveCone (Fin p)).toPointedCone ⊔ regPStar S :
      PointedCone ℝ (SymmFrobenius (Fin p))) : Set (SymmFrobenius (Fin p))) := by
  classical
  let C : PointedCone ℝ (SymmFrobenius (Fin p)) :=
    (completelyPositiveCone (Fin p)).toPointedCone ⊔ regPStar S
  have hsingle : ∀ (D : SymmFrobenius (Fin p)) (i₀ : Fin S.size) (k₀ : Fin p) (c : ℝ),
      ∑ i : Fin S.size, inner ℝ D (regRankTwo (S.τ i) (fun k ↦ if i = i₀ ∧ k = k₀ then c else 0)) =
      2 * (c * (D.toMatrix.mulVec (S.τ i₀)) k₀) := fun D i₀ k₀ c ↦ by
    simp only [regRankTwo_comm (S.τ _), inner_regRankTwo, ← Finset.mul_sum, dotProduct]; congr 1
    rw [Finset.sum_eq_single i₀]
    · rw [Finset.sum_eq_single k₀]
      · simp
      · intro k _ hk; simp [hk]
      · intro h; exact (h (Finset.mem_univ k₀)).elim
    · intro i _ hi; exact Finset.sum_eq_zero fun k _ ↦ by simp [hi]
    · intro h; exact (h (Finset.mem_univ i₀)).elim
  have hdualC : (ProperCone.innerDual (C : Set (SymmFrobenius (Fin p))) :
      Set (SymmFrobenius (Fin p))) = (regFaceCone S : Set _) := by
    ext D; change D ∈ ProperCone.innerDual (C : Set _) ↔ D ∈ regFaceCone S
    rw [ProperCone.mem_innerDual, mem_regFaceCone_iff]; constructor
    · intro hD
      have hcop : D ∈ copositiveCone (Fin p) := by
        rw [← ProperCone.innerDual_completelyPositiveCone, ProperCone.mem_innerDual]
        exact fun M hM ↦ hD (Submodule.mem_sup_left hM)
      have hge : ∀ i : Fin S.size, ∀ k : Fin p, 0 ≤ (D.toMatrix.mulVec (S.τ i)) k := fun i₀ k₀ ↦ by
        have hM : ∑ i : Fin S.size, regRankTwo (S.τ i)
            (fun k ↦ if i = i₀ ∧ k = k₀ then (1 : ℝ) else 0) ∈ regPStar S :=
          ⟨fun i k ↦ if i = i₀ ∧ k = k₀ then 1 else 0,
            fun i k _ ↦ by dsimp only; split_ifs <;> norm_num, rfl⟩
        have hin := hD (Submodule.mem_sup_right hM)
        rw [real_inner_comm, inner_sum, hsingle D i₀ k₀ 1, one_mul] at hin; linarith
      refine ⟨hcop, fun i₀ k₀ hk₀ ↦ ?_, fun i k _ ↦ hge i k⟩
      have hM : ∑ i : Fin S.size, regRankTwo (S.τ i)
          (fun k ↦ if i = i₀ ∧ k = k₀ then (-1 : ℝ) else 0) ∈ regPStar S :=
        ⟨fun i k ↦ if i = i₀ ∧ k = k₀ then -1 else 0, fun i k hk ↦ by
          dsimp only; split_ifs with h
          · exact (hk (h.1 ▸ h.2 ▸ hk₀)).elim
          · exact le_rfl, rfl⟩
      have hin := hD (Submodule.mem_sup_right hM)
      rw [real_inner_comm, inner_sum, hsingle D i₀ k₀ (-1)] at hin; linarith [hge i₀ k₀]
    · rintro ⟨hcop, heq, hge⟩ M hM
      rcases Submodule.mem_sup.mp hM with ⟨M₁, hM₁, M₂, hM₂, rfl⟩; rw [inner_add_left]
      have h1 : 0 ≤ inner ℝ M₁ D := by
        rw [← ProperCone.innerDual_completelyPositiveCone, ProperCone.mem_innerDual] at hcop
        exact hcop hM₁
      rcases hM₂ with ⟨lam, hlam, rfl⟩
      have h2 : 0 ≤ inner ℝ (∑ i : Fin S.size, regRankTwo (S.τ i) (lam i)) D := by
        rw [real_inner_comm, inner_sum]; refine Finset.sum_nonneg fun i _ ↦ ?_
        rw [regRankTwo_comm, inner_regRankTwo]
        refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun k _ ↦ ?_)
        by_cases hk : k ∈ S.L i
        · rw [heq i k hk, mul_zero]
        · exact mul_nonneg (hlam i k hk) (hge i k hk)
      exact add_nonneg h1 h2
  rw [← hdualC, innerDual_innerDual_eq_closure_pointedCone C]

/-! ### Procedure `DAM` (Support Reduction) -/

/-- Procedure `DAM`: any index $\tau_0 \in \Omega(W)$ can be reduced to $\tau' \in \Omega(W)$
satisfying $P_0(\tau') \cap P_+(w) \neq \emptyset$ for every $w \in W$, while expressing
$t^\top D t$ at $\tau_0$ as a positive multiple of $(\tau')^\top D \tau'$ plus a nonnegative
linear combination of $2 \delta(w)^\top D w$. -/
theorem dam_single_reduce {W : Finset (Fin p → ℝ)} (hWne : W.Nonempty)
    (hW : ∀ w ∈ W, w ∈ simplexSet p) {τ₀ : Fin p → ℝ} (hτ₀ : τ₀ ∈ omegaSet W) :
    ∃ (τ' : Fin p → ℝ) (α : ℝ) (δ : (Fin p → ℝ) → (Fin p → ℝ)),
      τ' ∈ omegaSet W ∧ 0 < α ∧ (∀ w ∈ W, ∀ k, 0 ≤ δ w k) ∧
      (∀ w ∈ W, (zeroSupport τ' ∩ posSupport w).Nonempty) ∧
      (∀ D : SymmFrobenius (Fin p),
        quadForm D τ₀ = α * quadForm D τ' +
          2 * ∑ w ∈ W, dotProduct (δ w) (D.toMatrix.mulVec w)) := by
  classical
  have hmain : ∀ N : ℕ, ∀ τ : Fin p → ℝ, (posSupport τ).card = N → τ ∈ simplexSet p →
      τ₀ ∈ convexHull ℝ (insert τ (W : Set (Fin p → ℝ))) →
      ∃ (τ' : Fin p → ℝ) (α : ℝ) (δ : (Fin p → ℝ) → (Fin p → ℝ)),
        τ' ∈ omegaSet W ∧ 0 < α ∧ (∀ w ∈ W, ∀ k, 0 ≤ δ w k) ∧
        (∀ w ∈ W, (zeroSupport τ' ∩ posSupport w).Nonempty) ∧
        (∀ D : SymmFrobenius (Fin p),
          quadForm D τ = α * quadForm D τ' +
            2 * ∑ w ∈ W, dotProduct (δ w) (D.toMatrix.mulVec w)) := by
    intro N; induction N using Nat.strong_induction_on with
    | _ N ih =>
      intro τ hN hτ hconv; rcases mem_simplexSet_iff.mp hτ with ⟨hτ_nn, hτ_sum⟩
      by_cases hsep : ∀ w ∈ W, (zeroSupport τ ∩ posSupport w).Nonempty
      · exact ⟨τ, 1, fun _ _ ↦ 0, mem_omegaSet_of_forall_not_posSupport_subset hWne hW hτ
          fun w hw ↦ by
            rcases hsep w hw with ⟨k, hk⟩; rw [Finset.mem_inter] at hk
            exact ⟨k, hk.2, eq_zero_of_mem_zeroSupport hτ_nn hk.1⟩,
          zero_lt_one, fun _ _ _ ↦ le_rfl, hsep, fun D ↦ by simp⟩
      · push Not at hsep; rcases hsep with ⟨w₀, hw₀, hemp⟩
        have hw₀T : w₀ ∈ simplexSet p := hW w₀ hw₀
        rcases mem_simplexSet_iff.mp hw₀T with ⟨hw₀_nn, hw₀_sum⟩
        have hsupp_sub : posSupport w₀ ⊆ posSupport τ := fun k hk ↦ by
          by_contra hnot
          have hmem : k ∈ zeroSupport τ ∩ posSupport w₀ := Finset.mem_inter.mpr
            ⟨mem_zeroSupport_iff.mpr (not_lt.mp (by simpa using hnot)), hk⟩
          rw [hemp] at hmem; exact Finset.notMem_empty k hmem
        have hSw : (posSupport w₀).Nonempty := posSupport_nonempty_of_mem_simplexSet hw₀T
        set θ : ℝ := (posSupport w₀).inf' hSw (fun k ↦ τ k / w₀ k)
        rcases Finset.exists_mem_eq_inf' hSw (fun k ↦ τ k / w₀ k) with ⟨k₀, hk₀, hθ_eq⟩
        have hθ_pos : 0 < θ := by
          rw [show θ = τ k₀ / w₀ k₀ from hθ_eq]
          exact div_pos (mem_posSupport_iff.mp (hsupp_sub hk₀)) (mem_posSupport_iff.mp hk₀)
        have hθ_le : ∀ k : Fin p, θ * w₀ k ≤ τ k := fun k ↦ by
          by_cases hk : k ∈ posSupport w₀
          · exact (le_div_iff₀ (mem_posSupport_iff.mp hk)).mp
              (Finset.inf'_le (fun j ↦ τ j / w₀ j) hk)
          · have hw0 : w₀ k = 0 := le_antisymm (not_lt.mp (by simpa using hk)) (hw₀_nn k)
            rw [hw0, mul_zero]; exact hτ_nn k
        have hθ_le_one : θ ≤ 1 := calc
          θ = θ * ∑ k : Fin p, w₀ k := by rw [hw₀_sum, mul_one]
          _ = ∑ k : Fin p, θ * w₀ k := Finset.mul_sum _ _ _
          _ ≤ ∑ k : Fin p, τ k := Finset.sum_le_sum fun k _ ↦ hθ_le k
          _ = 1 := hτ_sum
        have hθ_lt_one : θ < 1 := lt_of_le_of_ne hθ_le_one fun hθ1 ↦ by
          have hdiff_nn : ∀ k : Fin p, 0 ≤ τ k - w₀ k := fun k ↦ by
            have := hθ_le k; rw [hθ1, one_mul] at this; linarith
          have hτeq : τ = w₀ := funext fun k ↦ by
            have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hdiff_nn j).mp
              (by rw [Finset.sum_sub_distrib, hτ_sum, hw₀_sum, sub_self]) k (Finset.mem_univ k)
            linarith
          have hins : insert τ (W : Set (Fin p → ℝ)) = (W : Set (Fin p → ℝ)) := by
            rw [hτeq, Set.insert_eq_of_mem (Finset.mem_coe.mpr hw₀)]
          rw [hins] at hconv
          exact Set.disjoint_left.mp (omegaSet_disjoint_convexHull hWne hW) hτ₀ hconv
        have h1m_pos : 0 < 1 - θ := sub_pos.mpr hθ_lt_one
        let τ₁ : Fin p → ℝ := (1 - θ)⁻¹ • (τ - θ • w₀)
        have hτ₁_nn : ∀ k : Fin p, 0 ≤ τ₁ k := fun k ↦ by
          simp only [τ₁, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
          exact mul_nonneg (inv_nonneg.mpr h1m_pos.le) (sub_nonneg.mpr (hθ_le k))
        have hτ₁T : τ₁ ∈ simplexSet p := mem_simplexSet_iff.mpr ⟨hτ₁_nn, by
          simp only [τ₁, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, ← Finset.mul_sum,
            Finset.sum_sub_distrib, hτ_sum, hw₀_sum, mul_one]
          exact inv_mul_cancel₀ h1m_pos.ne'⟩
        have hτ_decomp : τ = θ • w₀ + (1 - θ) • τ₁ := by
          ext k; simp only [τ₁, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
          have hne : 1 - θ ≠ 0 := h1m_pos.ne'; field_simp [hne]; ring
        have hssub : posSupport τ₁ ⊂ posSupport τ :=
          Finset.ssubset_iff_subset_ne.mpr ⟨fun k hk ↦ by
            rw [mem_posSupport_iff] at hk ⊢
            have h1 : 0 < τ k - θ * w₀ k := pos_of_mul_pos_right
              (show 0 < (1 - θ)⁻¹ * (τ k - θ * w₀ k) from hk) (inv_nonneg.mpr h1m_pos.le)
            linarith [mul_nonneg hθ_pos.le (hw₀_nn k)], fun heq ↦ by
            have hk₀_pos : 0 < τ₁ k₀ := mem_posSupport_iff.mp (heq.symm ▸ hsupp_sub hk₀)
            have hk₀_zero : τ₁ k₀ = 0 := by
              simp only [τ₁, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
              have hθk : θ * w₀ k₀ = τ k₀ := by
                rw [show θ = τ k₀ / w₀ k₀ from hθ_eq,
                  div_mul_cancel₀ _ (mem_posSupport_iff.mp hk₀).ne']
              rw [hθk, sub_self, mul_zero]
            linarith⟩
        have hconv₁ : τ₀ ∈ convexHull ℝ (insert τ₁ (W : Set (Fin p → ℝ))) :=
          convexHull_min (by
            rintro x (rfl | hx)
            · rw [hτ_decomp]
              exact (convex_convexHull ℝ _)
                (subset_convexHull ℝ _ (Set.mem_insert_of_mem τ₁ (Finset.mem_coe.mpr hw₀)))
                (subset_convexHull ℝ _ (Set.mem_insert τ₁ _)) hθ_pos.le h1m_pos.le (by ring)
            · exact subset_convexHull ℝ _ (Set.mem_insert_of_mem τ₁ hx))
            (convex_convexHull ℝ _) hconv
        rcases ih (posSupport τ₁).card (hN ▸ Finset.card_lt_card hssub) τ₁ rfl hτ₁T hconv₁ with
          ⟨τ', α₁, δ₁, hτ'_om, hα₁, hδ₁_nn, hτ'_sep, hquad₁⟩
        let extra : Fin p → ℝ := (θ ^ 2 / 2) • w₀ + (θ * (1 - θ)) • τ₁
        let δ : (Fin p → ℝ) → (Fin p → ℝ) :=
          fun w ↦ (1 - θ) ^ 2 • δ₁ w + if w = w₀ then extra else 0
        refine ⟨τ', (1 - θ) ^ 2 * α₁, δ, hτ'_om, mul_pos (sq_pos_of_pos h1m_pos) hα₁,
          fun w hw k ↦ ?_, hτ'_sep, fun D ↦ ?_⟩
        · dsimp [δ, extra]
          have hbase : 0 ≤ (1 - θ) ^ 2 * δ₁ w k := mul_nonneg (sq_nonneg _) (hδ₁_nn w hw k)
          split_ifs
          · have hex : 0 ≤ θ ^ 2 / 2 * w₀ k + θ * (1 - θ) * τ₁ k :=
              add_nonneg (mul_nonneg (by positivity) (hw₀_nn k))
                (mul_nonneg (mul_nonneg hθ_pos.le h1m_pos.le) (hτ₁_nn k))
            simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using add_nonneg hbase hex
          · simpa only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, add_zero]
              using hbase
        · have hexpand : quadForm D τ =
              (1 - θ) ^ 2 * quadForm D τ₁ + 2 * dotProduct extra (D.toMatrix.mulVec w₀) := by
            conv_lhs => rw [hτ_decomp]
            rw [quadForm_add_vec, quadForm_smul_vec, quadForm_smul_vec, Matrix.mulVec_smul,
              smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
            simp only [extra, add_dotProduct, smul_dotProduct, smul_eq_mul, quadForm_def]; ring
          have hsum_δ : ∑ w ∈ W, dotProduct (δ w) (D.toMatrix.mulVec w) =
              (1 - θ) ^ 2 * (∑ w ∈ W, dotProduct (δ₁ w) (D.toMatrix.mulVec w)) +
              dotProduct extra (D.toMatrix.mulVec w₀) := by
            have h1 : ∀ w ∈ W, dotProduct (δ w) (D.toMatrix.mulVec w) =
                (1 - θ) ^ 2 * dotProduct (δ₁ w) (D.toMatrix.mulVec w) +
                if w = w₀ then dotProduct extra (D.toMatrix.mulVec w) else 0 := fun w _ ↦ by
              dsimp [δ]; rw [add_dotProduct, smul_dotProduct, smul_eq_mul]; split_ifs <;> simp
            rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.mul_sum,
              Finset.sum_ite_eq' W w₀ (fun w ↦ dotProduct extra (D.toMatrix.mulVec w)),
              ite_eq_left_iff.mpr (fun h ↦ (h hw₀).elim)]
          rw [hexpand, hquad₁ D, hsum_δ]; ring
  exact hmain (posSupport τ₀).card τ₀ rfl (mem_omegaSet_iff.mp hτ₀).1
    (subset_convexHull ℝ _ (Set.mem_insert τ₀ _))

/-! ### Iteration $m$ Step and Finite Termination of `REG-LCoP` -/

/-- Iteration $m$ step: when $A_0 \in \mathcal{COP}^p$ and $(0, 0)$ is optimal for $SIP_m$,
Carathéodory KKT optimality combined with procedure `DAM` produces new immobile indices, a
multiplier matrix $Y_{m+1} \in \mathcal{F}_m^* \cap \mathrm{Ker}\,\mathcal{A}$, and the next state
$S'$ with $\mathcal{F}_{m+1} = \mathcal{F}_m \cap \{Y_{m+1}\}^\perp$ and strictly more distinct
positive supports. -/
theorem RegLCoPState.step_of_not_neg_mu {P : LinearCoP n p} (S : RegLCoPState P)
    (hA0 : P.A₀ ∈ copositiveCone (Fin p)) (hopt : ∀ q ∈ S.sipFeasible, 0 ≤ q.2) :
    ∃ (Δsize : ℕ) (τNew : Fin Δsize → Fin p → ℝ) (γ : Fin Δsize → ℝ)
      (lam : Fin S.size → Fin p → ℝ) (S' : RegLCoPState P) (Y : SymmFrobenius (Fin p)),
      1 ≤ Δsize ∧ Δsize ≤ n + 1 ∧
      (∀ i, τNew i ∈ omegaSet S.W) ∧
      (∀ i j, (zeroSupport (τNew i) ∩ posSupport (S.τ j)).Nonempty) ∧
      (∀ i, 0 < γ i) ∧ (∀ j, ∀ k, k ∉ S.L j → 0 ≤ lam j k) ∧
      (∑ i : Fin Δsize, γ i * quadForm P.A₀ (τNew i) +
        2 * ∑ j : Fin S.size, dotProduct (lam j) (P.A₀.toMatrix.mulVec (S.τ j)) = 0) ∧
      (∀ r : Fin n,
        ∑ i : Fin Δsize, γ i * quadForm (P.A r) (τNew i) +
          2 * ∑ j : Fin S.size, dotProduct (lam j) ((P.A r).toMatrix.mulVec (S.τ j)) = 0) ∧
      Y = ∑ i : Fin Δsize, γ i • SymmFrobenius.outerSelf (WithLp.toLp 2 (τNew i)) +
          ∑ j : Fin S.size, regRankTwo (S.τ j) (lam j) ∧
      Y ∈ ProperCone.innerDual (regFaceCone S : Set (SymmFrobenius (Fin p))) ∧
      Y ∈ P.ker ∧
      (regFaceCone S' : Set (SymmFrobenius (Fin p))) =
        {D ∈ (regFaceCone S : Set (SymmFrobenius (Fin p))) | inner ℝ D Y = 0} ∧
      S'.size = S.size + Δsize ∧
      (Finset.univ.image (fun j : Fin S.size ↦ posSupport (S.τ j))).card <
        (Finset.univ.image (fun j : Fin S'.size ↦ posSupport (S'.τ j))).card := by
  classical
  let ι := Fin S.size × Fin p × Bool
  let a : (Fin p → ℝ) → Fin n → ℝ := fun t r ↦ quadForm (P.A r) t
  let b : ι → Fin n → ℝ := fun idx r ↦ match idx.2.2 with
    | false => ((P.A r).toMatrix.mulVec (S.τ idx.1)) idx.2.1
    | true => if idx.2.1 ∈ S.L idx.1 then -((P.A r).toMatrix.mulVec (S.τ idx.1)) idx.2.1 else 0
  let b₀ : ι → ℝ := fun idx ↦ match idx.2.2 with
    | false => (P.A₀.toMatrix.mulVec (S.τ idx.1)) idx.2.1
    | true => if idx.2.1 ∈ S.L idx.1 then -(P.A₀.toMatrix.mulVec (S.τ idx.1)) idx.2.1 else 0
  have h0feas : ((0 : Fin n → ℝ), (0 : ℝ)) ∈ S.sipFeasible :=
    S.mem_feasibleSet_iff_zero_mem_sipFeasible.mp
      (by simpa [LinearCoP.mem_feasibleSet_iff] using hA0)
  have hb₀_nn : ∀ idx : ι, 0 ≤ b₀ idx := by
    rintro ⟨j, k, flg⟩; cases flg
    · change 0 ≤ (P.A₀.toMatrix.mulVec (S.τ j)) k
      by_cases hk : k ∈ S.L j
      · have := h0feas.1 j k hk; rw [P.eval_zero] at this; rw [this]
      · have := h0feas.2.1 j k hk; rwa [P.eval_zero] at this
    · dsimp [b₀]; split_ifs with hk
      · have := h0feas.1 j k hk; rw [P.eval_zero] at this; rw [this, neg_zero]
      · exact le_rfl
  have hlin_equiv : ∀ x : Fin n → ℝ, (∀ idx : ι, 0 ≤ b₀ idx + dotProduct (b idx) x) ↔
      (∀ j, ∀ k ∈ S.L j, ((P.eval x).toMatrix.mulVec (S.τ j)) k = 0) ∧
      (∀ j, ∀ k, k ∉ S.L j → 0 ≤ ((P.eval x).toMatrix.mulVec (S.τ j)) k) := by
    intro x
    have hvalF : ∀ j k, b₀ (j, k, false) + dotProduct (b (j, k, false)) x =
        ((P.eval x).toMatrix.mulVec (S.τ j)) k := fun j k ↦ (mulVec_eval_apply P x (S.τ j) k).symm
    have hvalT : ∀ j k, b₀ (j, k, true) + dotProduct (b (j, k, true)) x =
        if k ∈ S.L j then -((P.eval x).toMatrix.mulVec (S.τ j)) k else 0 := fun j k ↦ by
      dsimp [b₀, b]; split_ifs with hk
      · rw [mulVec_eval_apply P x (S.τ j) k]; simp [dotProduct, Finset.sum_neg_distrib]; ring
      · simp [dotProduct]
    constructor
    · intro h
      refine ⟨fun j k hk ↦ ?_, fun j k _ ↦ by simpa [hvalF] using h (j, k, false)⟩
      have h1 := h (j, k, false); rw [hvalF] at h1
      have h2 := h (j, k, true); rw [hvalT, ite_eq_left_iff.mpr fun hc ↦ (hc hk).elim] at h2
      linarith
    · rintro ⟨heq, hge⟩ ⟨j, k, flg⟩; cases flg
      · rw [hvalF]; by_cases hk : k ∈ S.L j
        · rw [heq j k hk]
        · exact hge j k hk
      · rw [hvalT]; split_ifs with hk
        · rw [heq j k hk, neg_zero]
        · exact le_rfl
  rcases sip_optimality_caratheodory (isCompact_omegaSet S.W_nonempty)
      ((continuous_pi fun r ↦ continuous_quadForm (P.A r)).continuousOn)
      (continuous_quadForm P.A₀).continuousOn
      (fun t ht ↦ mem_copositiveCone_iff_forall_simplexSet.mp hA0 t (mem_omegaSet_iff.mp ht).1)
      hb₀_nn
      (fun x μ hsip hlin ↦ hopt (x, μ) ⟨((hlin_equiv x).mp hlin).1, ((hlin_equiv x).mp hlin).2,
        fun t ht ↦ by have := hsip t ht; rwa [quadForm_eval_eq]⟩) with
    ⟨Δsize, τRaw, γRaw, η, hΔ1, hΔn, hτRaw, hγRaw, _, hη, _, hsum0_raw, hsumA_raw⟩
  let lamRaw : Fin S.size → Fin p → ℝ :=
    fun j k ↦ (η (j, k, false) - if k ∈ S.L j then η (j, k, true) else 0) / 2
  have hlamRaw_nn : ∀ j k, k ∉ S.L j → 0 ≤ lamRaw j k := fun j k hk ↦ by
    dsimp [lamRaw]; rw [ite_eq_right_iff.mpr fun h ↦ (hk h).elim, sub_zero]
    exact div_nonneg (hη (j, k, false)) (by norm_num)
  have hsum_lin_eq : ∀ (D : SymmFrobenius (Fin p)) (f : ι → ℝ),
      (∀ j k, f (j, k, false) = (D.toMatrix.mulVec (S.τ j)) k) →
      (∀ j k, f (j, k, true) = if k ∈ S.L j then -(D.toMatrix.mulVec (S.τ j)) k else 0) →
      ∑ idx : ι, η idx * f idx =
        2 * ∑ j : Fin S.size, dotProduct (lamRaw j) (D.toMatrix.mulVec (S.τ j)) := by
    intro D f hfF hfT
    rw [Fintype.sum_prod_type, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Fintype.sum_prod_type, dotProduct, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Fintype.sum_bool, hfF, hfT]; dsimp [lamRaw]; split_ifs <;> ring
  have hdam := fun i : Fin Δsize ↦ dam_single_reduce S.W_nonempty S.W_subset_simplexSet (hτRaw i)
  choose τNew α δ hτNew_om hα_pos hδ_nn hτNew_sep hquad_dam using hdam
  let rep : (Fin p → ℝ) → Fin S.size :=
    fun w ↦ if hw : w ∈ S.W then (S.mem_W_iff.mp hw).choose else ⟨0, S.size_pos⟩
  have hrep : ∀ w ∈ S.W, S.τ (rep w) = w := fun w hw ↦ by
    simp only [rep, hw, ↓reduceDIte]; exact (S.mem_W_iff.mp hw).choose_spec
  let γ : Fin Δsize → ℝ := fun i ↦ γRaw i * α i
  let lamAdd : Fin S.size → Fin p → ℝ :=
    fun j k ↦ ∑ i : Fin Δsize, γRaw i * ∑ w ∈ S.W, if rep w = j then δ i w k else 0
  let lam : Fin S.size → Fin p → ℝ := fun j k ↦ lamRaw j k + lamAdd j k
  have hγ_pos : ∀ i, 0 < γ i := fun i ↦ mul_pos (hγRaw i) (hα_pos i)
  have hlamAdd_nn : ∀ j k, 0 ≤ lamAdd j k := fun j k ↦
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hγRaw i).le <|
      Finset.sum_nonneg fun w hw ↦ by split_ifs <;> [exact hδ_nn i w hw k; exact le_rfl]
  have hlam_nn : ∀ j k, k ∉ S.L j → 0 ≤ lam j k :=
    fun j k hk ↦ add_nonneg (hlamRaw_nn j k hk) (hlamAdd_nn j k)
  have hsum_add : ∀ D : SymmFrobenius (Fin p),
      ∑ j : Fin S.size, dotProduct (lamAdd j) (D.toMatrix.mulVec (S.τ j)) =
      ∑ i : Fin Δsize, γRaw i * ∑ w ∈ S.W, dotProduct (δ i w) (D.toMatrix.mulVec w) := fun D ↦ by
    have hinner_j : ∀ j : Fin S.size, dotProduct (lamAdd j) (D.toMatrix.mulVec (S.τ j)) =
        ∑ i : Fin Δsize, ∑ w ∈ S.W,
          if rep w = j then γRaw i * dotProduct (δ i w) (D.toMatrix.mulVec (S.τ j)) else 0 :=
      fun j ↦ by
        simp only [dotProduct, lamAdd, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        split_ifs
        · exact Finset.sum_congr rfl fun k _ ↦ by ring
        · simp
    simp only [hinner_j]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun w hw ↦ ?_
    rw [Finset.sum_eq_single (rep w)]
    · simp [hrep w hw]
    · intro j _ hj; simp [Ne.symm hj]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hcombine : ∀ D : SymmFrobenius (Fin p),
      ∑ i : Fin Δsize, γ i * quadForm D (τNew i) +
        2 * ∑ j : Fin S.size, dotProduct (lam j) (D.toMatrix.mulVec (S.τ j)) =
      ∑ i : Fin Δsize, γRaw i * quadForm D (τRaw i) +
        2 * ∑ j : Fin S.size, dotProduct (lamRaw j) (D.toMatrix.mulVec (S.τ j)) := fun D ↦ by
    have hlam_split : ∑ j : Fin S.size, dotProduct (lam j) (D.toMatrix.mulVec (S.τ j)) =
        (∑ j : Fin S.size, dotProduct (lamRaw j) (D.toMatrix.mulVec (S.τ j))) +
        ∑ j : Fin S.size, dotProduct (lamAdd j) (D.toMatrix.mulVec (S.τ j)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by
        simp only [dotProduct, lam, add_mul, Finset.sum_add_distrib]
    rw [hlam_split, hsum_add]
    have hraw : ∑ i : Fin Δsize, γRaw i * quadForm D (τRaw i) =
        (∑ i : Fin Δsize, γ i * quadForm D (τNew i)) +
        2 * ∑ i : Fin Δsize, γRaw i * ∑ w ∈ S.W, dotProduct (δ i w) (D.toMatrix.mulVec w) := by
      simp only [hquad_dam, γ, mul_add, Finset.sum_add_distrib]; congr 1
      · exact Finset.sum_congr rfl fun i _ ↦ by ring
      · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    linarith
  have hEq0 : ∑ i : Fin Δsize, γ i * quadForm P.A₀ (τNew i) +
      2 * ∑ j : Fin S.size, dotProduct (lam j) (P.A₀.toMatrix.mulVec (S.τ j)) = 0 := by
    rw [hcombine, ← hsum_lin_eq P.A₀ b₀ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)]; exact hsum0_raw
  have hEqA : ∀ r : Fin n, ∑ i : Fin Δsize, γ i * quadForm (P.A r) (τNew i) +
      2 * ∑ j : Fin S.size, dotProduct (lam j) ((P.A r).toMatrix.mulVec (S.τ j)) = 0 := fun r ↦ by
    rw [hcombine, ← hsum_lin_eq (P.A r) (fun idx ↦ b idx r) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)]
    simpa [a] using congrFun hsumA_raw r
  let Y : SymmFrobenius (Fin p) :=
    ∑ i : Fin Δsize, γ i • SymmFrobenius.outerSelf (WithLp.toLp 2 (τNew i)) +
    ∑ j : Fin S.size, regRankTwo (S.τ j) (lam j)
  have hinner_Y : ∀ D : SymmFrobenius (Fin p),
      inner ℝ D Y = ∑ i : Fin Δsize, γ i * quadForm D (τNew i) +
        2 * ∑ j : Fin S.size, dotProduct (lam j) (D.toMatrix.mulVec (S.τ j)) := fun D ↦ by
    dsimp [Y]; rw [inner_add_right, inner_sum, inner_sum, Finset.mul_sum]; congr 1
    · exact Finset.sum_congr rfl fun i _ ↦ by
        rw [real_inner_smul_right, ← quadForm_eq_inner_outerSelf]
    · exact Finset.sum_congr rfl fun j _ ↦ by rw [regRankTwo_comm, inner_regRankTwo]
  have hY_ker : Y ∈ P.ker := P.mem_ker_iff.mpr
    ⟨by rw [hinner_Y]; exact hEq0, fun r ↦ by rw [hinner_Y]; exact hEqA r⟩
  have hY_dual : Y ∈ ProperCone.innerDual (regFaceCone S : Set (SymmFrobenius (Fin p))) := by
    rw [ProperCone.mem_innerDual]; intro D hD
    have hD' := mem_regFaceCone_iff.mp (SetLike.mem_coe.mp hD); rw [hinner_Y]
    refine add_nonneg (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hγ_pos i).le
        (mem_copositiveCone_iff_forall_simplexSet.mp hD'.1 _ (mem_omegaSet_iff.mp (hτNew_om i)).1))
      (mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun k _ ↦ ?_))
    by_cases hk : k ∈ S.L j
    · rw [hD'.2.1 j k hk, mul_zero]
    · exact mul_nonneg (hlam_nn j k hk) (hD'.2.2 j k hk)
  have hperp_iff : ∀ D ∈ regFaceCone S, inner ℝ D Y = 0 ↔
      (∀ i : Fin Δsize, quadForm D (τNew i) = 0) ∧
      (∀ j : Fin S.size, ∀ k : Fin p, k ∉ S.L j → 0 < lam j k →
        (D.toMatrix.mulVec (S.τ j)) k = 0) := by
    intro D hD; rw [mem_regFaceCone_iff] at hD; rw [hinner_Y]
    have hq_nn : ∀ i : Fin Δsize, 0 ≤ γ i * quadForm D (τNew i) := fun i ↦ mul_nonneg (hγ_pos i).le
      (mem_copositiveCone_iff_forall_simplexSet.mp hD.1 _ (mem_omegaSet_iff.mp (hτNew_om i)).1)
    have ht_nn : ∀ j : Fin S.size, ∀ k : Fin p, 0 ≤ lam j k * (D.toMatrix.mulVec (S.τ j)) k :=
      fun j k ↦ by
        by_cases hk : k ∈ S.L j
        · rw [hD.2.1 j k hk, mul_zero]
        · exact mul_nonneg (hlam_nn j k hk) (hD.2.2 j k hk)
    constructor
    · intro h0
      have hs1_nn : 0 ≤ ∑ i : Fin Δsize, γ i * quadForm D (τNew i) :=
        Finset.sum_nonneg fun i _ ↦ hq_nn i
      have hs2_nn : 0 ≤ ∑ j : Fin S.size, dotProduct (lam j) (D.toMatrix.mulVec (S.τ j)) :=
        Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun k _ ↦ ht_nn j k
      have hs1 : ∑ i : Fin Δsize, γ i * quadForm D (τNew i) = 0 := by linarith
      have hs2 : ∑ j : Fin S.size, dotProduct (lam j) (D.toMatrix.mulVec (S.τ j)) = 0 := by linarith
      refine ⟨fun i ↦ (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦ hq_nn r).mp
          hs1 i (Finset.mem_univ i))).resolve_left (hγ_pos i).ne', fun j k _ hlampos ↦ ?_⟩
      have hj := (Finset.sum_eq_zero_iff_of_nonneg
        fun r _ ↦ Finset.sum_nonneg fun l _ ↦ ht_nn r l).mp hs2 j (Finset.mem_univ j)
      exact (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun l _ ↦ ht_nn j l).mp
        hj k (Finset.mem_univ k))).resolve_left hlampos.ne'
    · rintro ⟨hq0, hmul0⟩
      rw [Finset.sum_eq_zero fun i _ ↦ by rw [hq0 i, mul_zero], zero_add, mul_eq_zero]
      right; refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hk : k ∈ S.L j
      · rw [hD.2.1 j k hk, mul_zero]
      · rcases eq_or_lt_of_le (hlam_nn j k hk) with hlam0 | hlampos
        · rw [← hlam0, zero_mul]
        · rw [hmul0 j k hk hlampos, mul_zero]
  have heval_mem : ∀ x ∈ P.feasibleSet, P.eval x ∈ regFaceCone S ∧ inner ℝ (P.eval x) Y = 0 :=
    fun x hx ↦ ⟨⟨P.mem_feasibleSet_iff.mp hx, fun j k hk ↦ S.mulVec_eq_zero j k hk x hx,
      fun j k _ ↦ by
        rcases P.mem_immobileIndices_iff.mp (S.τ_mem_immobile j) with ⟨hτT, hτ0⟩
        exact (mulVec_nonneg_and_eq_zero_of_quadForm_eq_zero (P.mem_feasibleSet_iff.mp hx)
          (mem_simplexSet_iff.mp hτT).1 (hτ0 x hx)).1 k⟩, P.inner_eval_eq_zero_of_mem_ker hY_ker x⟩
  let Lold : Fin S.size → Finset (Fin p) :=
    fun j ↦ S.L j ∪ (Finset.univ.filter fun k ↦ k ∉ S.L j ∧ 0 < lam j k)
  let S' : RegLCoPState P :=
    ⟨S.size + Δsize, Nat.add_pos_left S.size_pos Δsize, Fin.append S.τ τNew,
      Fin.append Lold (fun i ↦ posSupport (τNew i)),
      Fin.addCases (fun j ↦ by simpa using S.τ_mem_immobile j) fun i ↦ by
        simpa using P.mem_immobileIndices_iff.mpr ⟨(mem_omegaSet_iff.mp (hτNew_om i)).1,
          fun x hx ↦ ((hperp_iff (P.eval x) (heval_mem x hx).1).mp (heval_mem x hx).2).1 i⟩,
      Fin.addCases
        (fun j ↦ by simpa [Lold] using (S.posSupport_subset j).trans Finset.subset_union_left)
        (fun i ↦ by simp),
      Fin.addCases (fun j ↦ by
        simp only [Fin.append_left]; intro k hk x hx
        rcases Finset.mem_union.mp hk with hkL | hkΔ
        · exact S.mulVec_eq_zero j k hkL x hx
        · rcases (Finset.mem_filter.mp hkΔ).2 with ⟨hknot, hlampos⟩
          exact ((hperp_iff (P.eval x) (heval_mem x hx).1).mp (heval_mem x hx).2).2
            j k hknot hlampos)
        (fun i ↦ by
          simp only [Fin.append_right]; intro k hk x hx
          exact (mulVec_nonneg_and_eq_zero_of_quadForm_eq_zero (P.mem_feasibleSet_iff.mp hx)
            (mem_simplexSet_iff.mp (mem_omegaSet_iff.mp (hτNew_om i)).1).1
            (((hperp_iff (P.eval x) (heval_mem x hx).1).mp (heval_mem x hx).2).1 i)).2 k hk)⟩
  have hface_eq : (regFaceCone S' : Set (SymmFrobenius (Fin p))) =
      {D ∈ (regFaceCone S : Set (SymmFrobenius (Fin p))) | inner ℝ D Y = 0} := by
    ext D; change D ∈ regFaceCone S' ↔ D ∈ regFaceCone S ∧ inner ℝ D Y = 0; constructor
    · intro hD'; rw [mem_regFaceCone_iff] at hD'
      have hDS : D ∈ regFaceCone S := mem_regFaceCone_iff.mpr ⟨hD'.1,
        fun j k hk ↦ by
          simpa [S'] using hD'.2.1 (Fin.castAdd Δsize j) k (by simpa [S', Lold] using Or.inl hk),
        fun j k hk ↦ by
          by_cases hkL' : k ∈ Lold j
          · have h := hD'.2.1 (Fin.castAdd Δsize j) k (by simpa [S'] using hkL')
            simp only [S', Fin.append_left] at h; rw [h]
          · simpa [S'] using hD'.2.2 (Fin.castAdd Δsize j) k (by simpa [S'] using hkL')⟩
      refine ⟨hDS, (hperp_iff D hDS).mpr ⟨fun i ↦ ?_, fun j k hk hlampos ↦ ?_⟩⟩
      · rw [quadForm_def]; refine Finset.sum_eq_zero fun k _ ↦ ?_
        by_cases hk : k ∈ posSupport (τNew i)
        · have h := hD'.2.1 (Fin.natAdd S.size i) k (by simpa [S'] using hk)
          simp only [S', Fin.append_right] at h; rw [h, mul_zero]
        · have h0 : τNew i k = 0 := le_antisymm (not_lt.mp (by simpa using hk))
            ((mem_simplexSet_iff.mp (mem_omegaSet_iff.mp (hτNew_om i)).1).1 k)
          rw [h0, zero_mul]
      · have hkL' : k ∈ Lold j :=
          Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk, hlampos⟩)
        simpa [S'] using hD'.2.1 (Fin.castAdd Δsize j) k (by simpa [S'] using hkL')
    · rintro ⟨hDS, hDY⟩; rcases (hperp_iff D hDS).mp hDY with ⟨hq0, hmul0⟩
      rw [mem_regFaceCone_iff] at hDS ⊢
      refine ⟨hDS.1, Fin.addCases (fun j ↦ ?_) (fun i ↦ ?_),
        Fin.addCases (fun j ↦ ?_) (fun i ↦ ?_)⟩
      · simp only [S', Fin.append_left]; intro k hk
        rcases Finset.mem_union.mp hk with hkL | hkΔ
        · exact hDS.2.1 j k hkL
        · exact hmul0 j k (Finset.mem_filter.mp hkΔ).2.1 (Finset.mem_filter.mp hkΔ).2.2
      · simp only [S', Fin.append_right]; intro k hk
        exact (mulVec_nonneg_and_eq_zero_of_quadForm_eq_zero hDS.1
          (mem_simplexSet_iff.mp (mem_omegaSet_iff.mp (hτNew_om i)).1).1 (hq0 i)).2 k hk
      · simp only [S', Fin.append_left]; intro k hk
        exact hDS.2.2 j k fun hL ↦ hk (Finset.mem_union_left _ hL)
      · simp only [S', Fin.append_right]; intro k _
        exact (mulVec_nonneg_and_eq_zero_of_quadForm_eq_zero hDS.1
          (mem_simplexSet_iff.mp (mem_omegaSet_iff.mp (hτNew_om i)).1).1 (hq0 i)).1 k
  have hcard_lt : (Finset.univ.image (fun j : Fin S.size ↦ posSupport (S.τ j))).card <
      (Finset.univ.image (fun j : Fin S'.size ↦ posSupport (S'.τ j))).card := by
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun A hA ↦ ?_, fun heq ↦ ?_⟩)
    · rcases Finset.mem_image.mp hA with ⟨j, _, rfl⟩
      exact Finset.mem_image.mpr ⟨Fin.castAdd Δsize j, Finset.mem_univ _, by simp [S']⟩
    · let i₀ : Fin Δsize := ⟨0, hΔ1⟩
      have hmem : posSupport (τNew i₀) ∈
          Finset.univ.image (fun j : Fin S.size ↦ posSupport (S.τ j)) := by
        rw [heq]; exact Finset.mem_image.mpr ⟨Fin.natAdd S.size i₀, Finset.mem_univ _, by simp [S']⟩
      rcases Finset.mem_image.mp hmem with ⟨j, _, hj⟩
      rcases hτNew_sep i₀ (S.τ j) (S.mem_W_iff.mpr ⟨j, rfl⟩) with ⟨k, hk⟩
      rw [Finset.mem_inter, hj] at hk
      linarith [mem_posSupport_iff.mp hk.2, mem_zeroSupport_iff.mp hk.1]
  exact ⟨Δsize, τNew, γ, lam, S', Y, hΔ1, hΔn, hτNew_om,
    fun i j ↦ hτNew_sep i (S.τ j) (S.mem_W_iff.mpr ⟨j, rfl⟩), hγ_pos, hlam_nn, hEq0, hEqA,
    rfl, hY_dual, hY_ker, hface_eq, rfl, hcard_lt⟩

/-- Complete trace of a non-Slater run ($m_* > 0$) of Algorithm `REG-LCoP` together with its
face-reduction interpretation. -/
structure RegLCoPTrace (P : LinearCoP n p) where
  /-- Termination iteration index $m_*$. -/
  mStar : ℕ
  /-- Positivity $m_* > 0$. -/
  mStar_pos : 0 < mStar
  /-- Finite-termination bound $m_* \le 2^p - 1$. -/
  mStar_le : mStar ≤ 2 ^ p - 1
  /-- Algorithm state at Iteration $m + 1$ ($0 \le m < m_*$). -/
  state : Fin mStar → RegLCoPState P
  /-- Dual certificate matrices $Y_0, Y_1, \dots, Y_{m_*}$. -/
  Y : Fin (mStar + 1) → SymmFrobenius (Fin p)
  /-- Decreasing sequence of faces $\mathcal{F}_0, \dots, \mathcal{F}_{m_*}$ of
  $\mathcal{COP}^p$. -/
  F : Fin (mStar + 1) → PointedCone.Face (copositivePointedCone p)
  /-- Initialization $Y_0 = 0$. -/
  Y_zero : Y 0 = 0
  /-- Nonvanishing $Y_1 \neq 0$. -/
  Y_one_ne_zero : Y ⟨1, Nat.succ_lt_succ mStar_pos⟩ ≠ 0
  /-- Initialization $\mathcal{F}_0 = \mathcal{COP}^p$. -/
  F_zero : F 0 = ⊤
  /-- Property (I): $Y_m \in \mathcal{F}_{m-1}^*$ for $m = 1, \dots, m_*$. -/
  Y_mem_innerDual : ∀ m : Fin mStar,
    Y m.succ ∈ ProperCone.innerDual (F m.castSucc : Set (SymmFrobenius (Fin p)))
  /-- Property (II): $Y_m \in \mathrm{Ker}\, \mathcal{A}$ for $m = 1, \dots, m_*$. -/
  Y_mem_ker : ∀ m : Fin mStar, Y m.succ ∈ P.ker
  /-- Property (III): $\mathcal{F}_m = \mathcal{F}_{m-1} \cap \{Y_m\}^\perp$. -/
  F_succ_eq : ∀ m : Fin mStar, (F m.succ : Set (SymmFrobenius (Fin p))) =
    {D ∈ (F m.castSucc : Set (SymmFrobenius (Fin p))) | inner ℝ D (Y m.succ) = 0}
  /-- Explicit face description: $\mathcal{F}_m = \mathrm{regFaceCone}(S_m)$. -/
  F_succ_eq_regFaceCone : ∀ m : Fin mStar, (F m.succ : Set (SymmFrobenius (Fin p))) =
    (regFaceCone (state m) : Set (SymmFrobenius (Fin p)))
  /-- Final-step Slater-type witness. -/
  final_slater : ∃ xBar ∈ P.feasibleSet,
    ∀ t ∈ omegaSet (state ⟨mStar - 1, Nat.sub_lt mStar_pos zero_lt_one⟩).W,
      0 < quadForm (P.eval xBar) t

private lemma card_posSupport_image_le {P : LinearCoP n p} (S : RegLCoPState P) :
    (Finset.univ.image (fun j : Fin S.size ↦ posSupport (S.τ j))).card ≤ 2 ^ p - 1 := by
  classical
  have hsub : Finset.univ.image (fun j : Fin S.size ↦ posSupport (S.τ j)) ⊆
      (Finset.univ : Finset (Finset (Fin p))).erase ∅ := fun A hA ↦ by
    rcases Finset.mem_image.mp hA with ⟨j, _, rfl⟩
    exact Finset.mem_erase.mpr ⟨(posSupport_nonempty_of_mem_simplexSet
      (P.mem_immobileIndices_iff.mp (S.τ_mem_immobile j)).1).ne_empty, Finset.mem_univ _⟩
  calc (Finset.univ.image (fun j : Fin S.size ↦ posSupport (S.τ j))).card
      ≤ ((Finset.univ : Finset (Finset (Fin p))).erase ∅).card := Finset.card_le_card hsub
    _ = 2 ^ p - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ ∅), Finset.card_univ, Fintype.card_finset,
          Fintype.card_fin]

private lemma card_posSupport_image_pos {P : LinearCoP n p} (S : RegLCoPState P) :
    1 ≤ (Finset.univ.image (fun j : Fin S.size ↦ posSupport (S.τ j))).card := by
  classical
  exact Finset.one_le_card.mpr ⟨posSupport (S.τ ⟨0, S.size_pos⟩),
    Finset.mem_image.mpr ⟨⟨0, S.size_pos⟩, Finset.mem_univ _, rfl⟩⟩

private theorem regLCoP_extend_trace (P : LinearCoP n p) (hA0 : P.A₀ ∈ copositiveCone (Fin p)) :
    ∀ (rem m : ℕ) (hm : 0 < m) (S : Fin m → RegLCoPState P)
      (Y : Fin (m + 1) → SymmFrobenius (Fin p))
      (F : Fin (m + 1) → PointedCone.Face (copositivePointedCone p)),
      m ≤ (Finset.univ.image
        (fun j ↦ posSupport ((S ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩).τ j))).card →
      2 ^ p - 1 - (Finset.univ.image
        (fun j ↦ posSupport ((S ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩).τ j))).card ≤ rem →
      Y 0 = 0 → Y ⟨1, Nat.succ_lt_succ hm⟩ ≠ 0 → F 0 = ⊤ →
      (∀ i : Fin m, Y i.succ ∈ ProperCone.innerDual (F i.castSucc : Set _)) →
      (∀ i : Fin m, Y i.succ ∈ P.ker) →
      (∀ i : Fin m, (F i.succ : Set (SymmFrobenius (Fin p))) =
        {D ∈ (F i.castSucc : Set _) | inner ℝ D (Y i.succ) = 0}) →
      (∀ i : Fin m, (F i.succ : Set (SymmFrobenius (Fin p))) =
        (regFaceCone (S i) : Set (SymmFrobenius (Fin p)))) →
      Nonempty (RegLCoPTrace P) := by
  classical
  intro rem; induction rem using Nat.strong_induction_on with
  | _ rem ih =>
    intro m hm S Y F hm_le hrem hY0 hY1 hF0 hI hII hIII hFreg
    let last : Fin m := ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩
    let c := (Finset.univ.image (fun j ↦ posSupport ((S last).τ j))).card
    have hcm : m ≤ c := hm_le; have hcrem : 2 ^ p - 1 - c ≤ rem := hrem
    have hcard_le : c ≤ 2 ^ p - 1 := card_posSupport_image_le (S last)
    by_cases hneg : ∃ q ∈ (S last).sipFeasible, q.2 < 0
    · rcases hneg with ⟨⟨xBar, μBar⟩, hfeas, hμ⟩
      exact ⟨⟨m, hm, hcm.trans hcard_le, S, Y, F, hY0, hY1, hF0, hI, hII, hIII, hFreg,
        ⟨xBar, (S last).slater_of_neg_mu hfeas hμ⟩⟩⟩
    · push Not at hneg
      rcases (S last).step_of_not_neg_mu hA0 hneg with
        ⟨_, _, _, _, S', Y', _, _, _, _, _, _, _, _, _, hY'dual, hY'ker, hface', _, hcard_lt⟩
      change c < _ at hcard_lt; have hcard_le' := card_posSupport_image_le S'
      have hFlast_eq : (F (Fin.last m) : Set (SymmFrobenius (Fin p))) =
          (regFaceCone (S last) : Set _) := by
        rw [← (Fin.ext (by change m - 1 + 1 = m; omega) : last.succ = Fin.last m)]; exact hFreg last
      have hY'dualF : Y' ∈ ProperCone.innerDual (F (Fin.last m) : Set _) := by rwa [hFlast_eq]
      let F' := faceInterPerp (F (Fin.last m)) Y' hY'dualF
      let Snext : Fin (m + 1) → RegLCoPState P := Fin.snoc S S'
      let Ynext : Fin (m + 2) → SymmFrobenius (Fin p) := Fin.snoc Y Y'
      let Fnext : Fin (m + 2) → PointedCone.Face (copositivePointedCone p) := Fin.snoc F F'
      have hSnext_last : Snext (Fin.last m) = S' := by simp [Snext]
      refine ih (2 ^ p - 1 - (Finset.univ.image (fun j ↦ posSupport (S'.τ j))).card) (by omega)
        (m + 1) (Nat.succ_pos m) Snext Ynext Fnext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · rw [show (⟨m + 1 - 1, _⟩ : Fin (m + 1)) = Fin.last m from rfl, hSnext_last]; omega
      · rw [show (⟨m + 1 - 1, _⟩ : Fin (m + 1)) = Fin.last m from rfl, hSnext_last]
      · dsimp [Ynext]; rw [show (0 : Fin (m + 2)) = (0 : Fin (m + 1)).castSucc from rfl,
          Fin.snoc_castSucc]; exact hY0
      · dsimp only [Ynext]; rw [show (⟨1, Nat.succ_lt_succ (Nat.succ_pos m)⟩ : Fin (m + 2)) =
          (⟨1, Nat.succ_lt_succ hm⟩ : Fin (m + 1)).castSucc from rfl, Fin.snoc_castSucc]; exact hY1
      · dsimp [Fnext]; rw [show (0 : Fin (m + 2)) = (0 : Fin (m + 1)).castSucc from rfl,
          Fin.snoc_castSucc]; exact hF0
      · refine Fin.lastCases
          (by dsimp [Ynext, Fnext]; rw [Fin.snoc_last, Fin.snoc_castSucc]; exact hY'dualF)
          fun i ↦ by dsimp [Ynext, Fnext]; rw [show i.castSucc.succ = i.succ.castSucc from rfl,
            Fin.snoc_castSucc, Fin.snoc_castSucc]; exact hI i
      · refine Fin.lastCases (by dsimp [Ynext]; rw [Fin.snoc_last]; exact hY'ker)
          fun i ↦ by dsimp [Ynext]; rw [show i.castSucc.succ = i.succ.castSucc from rfl,
            Fin.snoc_castSucc]; exact hII i
      · refine Fin.lastCases
          (by dsimp [Fnext, Ynext]; rw [Fin.snoc_last, Fin.snoc_last, Fin.snoc_castSucc]
              exact coe_faceInterPerp (F (Fin.last m)) Y' hY'dualF)
          fun i ↦ by dsimp [Fnext, Ynext]; rw [show i.castSucc.succ = i.succ.castSucc from rfl,
            Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]; exact hIII i
      · refine Fin.lastCases
          (by dsimp [Fnext, Snext]
              rw [Fin.snoc_last, Fin.snoc_last, coe_faceInterPerp, hFlast_eq, hface'])
          fun i ↦ by dsimp [Fnext, Snext]; rw [show i.castSucc.succ = i.succ.castSucc from rfl,
            Fin.snoc_castSucc, Fin.snoc_castSucc]; exact hFreg i

/-- Finite termination and face-reduction justification of Algorithm `REG-LCoP`: under the
standing assumption $A_0 \in \mathcal{COP}^p$, either the problem already satisfies the Slater
condition ($m_* = 0$) or `REG-LCoP` terminates in $1 \le m_* \le 2^p - 1$ iterations producing a
complete `RegLCoPTrace`. -/
theorem LinearCoP.regLCoP_terminates (P : LinearCoP n p) (hA0 : P.A₀ ∈ copositiveCone (Fin p)) :
    P.HasSlater ∨ Nonempty (RegLCoPTrace P) := by
  classical
  by_cases hS : P.HasSlater
  · exact Or.inl hS
  · right
    have hopt : ∀ q ∈ P.sip0Feasible, 0 ≤ q.2 := fun q hq ↦ by
      by_contra hlt; push Not at hlt
      exact hS ((P.hasSlater_iff_exists_sip0Feasible_neg).mp ⟨q, hq, hlt⟩)
    rcases P.regLCoP_iter0_step hA0 hopt with
      ⟨k, τ, γ, hk1, _, hτT, hγ, _, hsum0, hsumA, htim, hmul0⟩
    let S₁ : RegLCoPState P := ⟨k, hk1, τ, fun i ↦ posSupport (τ i), htim, fun _ ↦ le_rfl, hmul0⟩
    let Y₁ := ∑ i : Fin k, γ i • SymmFrobenius.outerSelf (WithLp.toLp 2 (τ i))
    have hinner_Y₁ : ∀ D : SymmFrobenius (Fin p),
        inner ℝ D Y₁ = ∑ i : Fin k, γ i * quadForm D (τ i) := fun D ↦ by
      dsimp [Y₁]; rw [inner_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [real_inner_smul_right, ← quadForm_eq_inner_outerSelf]
    have hY₁_ne : Y₁ ≠ 0 := fun h0 ↦ by
      let i₀ : Fin k := ⟨0, hk1⟩
      rcases posSupport_nonempty_of_mem_simplexSet (hτT i₀) with ⟨l₀, hl₀⟩
      have hpos : 0 < Y₁.toMatrix l₀ l₀ := by
        have hentry : Y₁.toMatrix l₀ l₀ = ∑ i : Fin k, γ i * (τ i l₀ * τ i l₀) := by
          dsimp [Y₁]; rw [map_sum, Matrix.sum_apply]
          exact Finset.sum_congr rfl fun i _ ↦ by
            rw [map_smul, Matrix.smul_apply, smul_eq_mul, SymmFrobenius.toMatrix_outerSelf_apply]
        rw [hentry]
        exact Finset.sum_pos' (fun i _ ↦ mul_nonneg (hγ i).le (mul_self_nonneg _)) ⟨i₀,
          Finset.mem_univ _, mul_pos (hγ i₀) (mul_pos (mem_posSupport_iff.mp hl₀)
            (mem_posSupport_iff.mp hl₀))⟩
      rw [h0, map_zero, Matrix.zero_apply] at hpos; linarith
    have hY₁_dual : Y₁ ∈ ProperCone.innerDual ((⊤ : PointedCone.Face (copositivePointedCone p)) :
        Set (SymmFrobenius (Fin p))) := by
      rw [ProperCone.mem_innerDual]; intro D hD; rw [hinner_Y₁]
      exact Finset.sum_nonneg fun i _ ↦
        mul_nonneg (hγ i).le (mem_copositiveCone_iff_forall_simplexSet.mp hD (τ i) (hτT i))
    have hY₁_ker : Y₁ ∈ P.ker := P.mem_ker_iff.mpr
      ⟨by rw [hinner_Y₁]; exact hsum0, fun j ↦ by rw [hinner_Y₁]; exact hsumA j⟩
    let F₁ := faceInterPerp (⊤ : PointedCone.Face (copositivePointedCone p)) Y₁ hY₁_dual
    have hF₁_eq : (F₁ : Set (SymmFrobenius (Fin p))) = (regFaceCone S₁ : Set _) := by
      ext D; change (D ∈ copositiveCone (Fin p) ∧ inner ℝ D Y₁ = 0) ↔ D ∈ regFaceCone S₁
      rw [hinner_Y₁, mem_regFaceCone_iff]; constructor
      · rintro ⟨hcop, hsum⟩
        have hq0 : ∀ i : Fin k, quadForm D (τ i) = 0 := fun i ↦ (mul_eq_zero.mp
          ((Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦ mul_nonneg (hγ r).le
            (mem_copositiveCone_iff_forall_simplexSet.mp hcop (τ r) (hτT r))).mp hsum i
              (Finset.mem_univ i))).resolve_left (hγ i).ne'
        exact ⟨hcop,
          fun i l hl ↦ (mulVec_nonneg_and_eq_zero_of_quadForm_eq_zero hcop
            (mem_simplexSet_iff.mp (hτT i)).1 (hq0 i)).2 l hl,
          fun i l _ ↦ (mulVec_nonneg_and_eq_zero_of_quadForm_eq_zero hcop
            (mem_simplexSet_iff.mp (hτT i)).1 (hq0 i)).1 l⟩
      · rintro ⟨hcop, heq, _⟩
        refine ⟨hcop, Finset.sum_eq_zero fun i _ ↦ ?_⟩
        rw [show quadForm D (τ i) = 0 from by
          rw [quadForm_def]; refine Finset.sum_eq_zero fun l _ ↦ ?_
          by_cases hl : l ∈ posSupport (τ i)
          · rw [heq i l hl, mul_zero]
          · rw [le_antisymm (not_lt.mp (by simpa using hl)) ((mem_simplexSet_iff.mp (hτT i)).1 l),
              zero_mul], mul_zero]
    exact regLCoP_extend_trace P hA0 (2 ^ p - 1) 1 zero_lt_one (fun _ ↦ S₁)
      (Fin.cons 0 fun _ ↦ Y₁) (Fin.cons ⊤ fun _ ↦ F₁)
      (card_posSupport_image_pos S₁) (Nat.sub_le _ _) rfl hY₁_ne rfl
      (fun i ↦ by fin_cases i; exact hY₁_dual) (fun i ↦ by fin_cases i; exact hY₁_ker)
      (fun i ↦ by fin_cases i; exact coe_faceInterPerp ⊤ Y₁ hY₁_dual)
      (fun i ↦ by fin_cases i; exact hF₁_eq)

/-! ### Section 4.2.3: Compressed Modification of `REG-LCoP` -/

/-- Compressed modification of `REG-LCoP`: given any sequence of matrices
$Y_0, \dots, Y_{m_*}$ and faces $\mathcal{F}_0, \dots, \mathcal{F}_{m_*}$ ($m_* > 0$, $Y_0 = 0$,
$Y_1 \neq 0$) satisfying properties (I)–(III), squeezing out linearly dependent iterations yields
core iteration indices $0 = m_0 < m_1 < \dots < m_{s_*}$ ($m_{s_*} + 1 = m_*$) preserving the
cones $\mathcal{F}_r = \mathcal{F}_{m_s + 1}$ on compressed steps, satisfying (I)–(IV) on core
iterations, and bounding $s_* \le \dim(\mathrm{Ker}\, \mathcal{A})$. -/
theorem LinearCoP.compressed_modification (P : LinearCoP n p) {mStar : ℕ} (hmStar : 0 < mStar)
    (Y : Fin (mStar + 1) → SymmFrobenius (Fin p))
    (F : Fin (mStar + 1) → PointedCone.Face (copositivePointedCone p))
    (hY0 : Y 0 = 0) (hY1 : Y ⟨1, Nat.succ_lt_succ hmStar⟩ ≠ 0)
    (hI : ∀ m : Fin mStar,
      Y m.succ ∈ ProperCone.innerDual (F m.castSucc : Set (SymmFrobenius (Fin p))))
    (hII : ∀ m : Fin mStar, Y m.succ ∈ P.ker)
    (hIII : ∀ m : Fin mStar, (F m.succ : Set (SymmFrobenius (Fin p))) =
      {D ∈ (F m.castSucc : Set (SymmFrobenius (Fin p))) | inner ℝ D (Y m.succ) = 0}) :
    ∃ (sStar : ℕ) (mSeq : Fin (sStar + 1) → Fin mStar)
      (YBar : Fin (sStar + 2) → SymmFrobenius (Fin p))
      (FBar : Fin (sStar + 2) → PointedCone.Face (copositivePointedCone p)),
      mSeq 0 = ⟨0, hmStar⟩ ∧ StrictMono mSeq ∧ (mSeq (Fin.last sStar)).val + 1 = mStar ∧
      YBar 0 = Y 0 ∧ FBar 0 = F 0 ∧
      (∀ s : Fin (sStar + 1), YBar s.succ = Y (mSeq s).succ ∧ FBar s.succ = F (mSeq s).succ) ∧
      (∀ s : Fin sStar, Y (mSeq s.castSucc).succ ∉
        Submodule.span ℝ {Z | ∃ j : Fin (mStar + 1), j ≤ (mSeq s.castSucc).castSucc ∧ Z = Y j}) ∧
      (∀ s : Fin sStar, ∀ r : Fin (mStar + 1),
        (mSeq s.castSucc).succ < r → r ≤ (mSeq s.succ).castSucc →
          Y r ∈ Submodule.span ℝ {Z | ∃ j : Fin (mStar + 1), j < r ∧ Z = Y j}) ∧
      (∀ s : Fin sStar, ∀ r : Fin (mStar + 1),
        (mSeq s.castSucc).succ ≤ r → r ≤ (mSeq s.succ).castSucc →
          F r = F (mSeq s.castSucc).succ) ∧
      (∀ s : Fin (sStar + 1),
        YBar s.succ ∈ ProperCone.innerDual (FBar s.castSucc : Set (SymmFrobenius (Fin p))) ∧
        YBar s.succ ∈ P.ker ∧ (FBar s.succ : Set (SymmFrobenius (Fin p))) =
          {D ∈ (FBar s.castSucc : Set (SymmFrobenius (Fin p))) |
            inner ℝ D (YBar s.succ) = 0}) ∧
      (∀ s : Fin sStar, YBar s.castSucc.succ ∉
        Submodule.span ℝ {Z | ∃ j : Fin (sStar + 2), j ≤ s.castSucc.castSucc ∧ Z = YBar j}) ∧
      sStar ≤ Module.finrank ℝ P.ker := by
  classical
  let Sind : Finset (Fin mStar) := Finset.univ.filter fun k : Fin mStar ↦
    k.val + 1 < mStar ∧
    Y k.succ ∉ Submodule.span ℝ {Z | ∃ j : Fin (mStar + 1), j ≤ k.castSucc ∧ Z = Y j}
  let sStar : ℕ := Sind.card
  let zeroIdx : Fin mStar := ⟨0, hmStar⟩
  let lastIdx : Fin mStar := ⟨mStar - 1, Nat.sub_lt hmStar zero_lt_one⟩
  have hlast_not : lastIdx ∉ Sind := by
    simp only [Sind, Finset.mem_filter, Finset.mem_univ, true_and, lastIdx]; intro h; omega
  let Tind : Finset (Fin mStar) := insert lastIdx Sind
  have hTcard : Tind.card = sStar + 1 := Finset.card_insert_of_notMem hlast_not
  let emb : Fin (sStar + 1) ↪o Fin mStar := Tind.orderEmbOfFin hTcard
  let mSeq : Fin (sStar + 1) → Fin mStar := fun s ↦ emb s
  have hmono : StrictMono mSeq := emb.strictMono
  have hmemT : ∀ s : Fin (sStar + 1), mSeq s ∈ Tind := Finset.orderEmbOfFin_mem Tind hTcard
  have hrangeT : Set.range mSeq = (Tind : Set (Fin mStar)) := Finset.range_orderEmbOfFin Tind hTcard
  have h0_memT : zeroIdx ∈ Tind := by
    by_cases hm1 : mStar = 1
    · rw [show zeroIdx = lastIdx from Fin.ext (by simp [zeroIdx, lastIdx, hm1])]
      exact Finset.mem_insert_self _ _
    · refine Finset.mem_insert_of_mem
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change 0 + 1 < mStar; omega, ?_⟩)
      intro hspan
      have hsub : {Z | ∃ j : Fin (mStar + 1), j ≤ zeroIdx.castSucc ∧ Z = Y j} ⊆
          {(0 : SymmFrobenius (Fin p))} := by
        rintro Z ⟨j, hj, rfl⟩
        have hj0 : j = 0 := Fin.ext (by change j.val = 0; have : j.val ≤ 0 := hj; omega)
        simp [hj0, hY0]
      have hY1_zero : Y zeroIdx.succ = 0 := by
        simpa [Submodule.span_singleton_eq_bot] using Submodule.span_mono hsub hspan
      exact hY1 ((Fin.ext rfl : (⟨1, Nat.succ_lt_succ hmStar⟩ : Fin (mStar + 1)) =
        zeroIdx.succ) ▸ hY1_zero)
  have hm0 : mSeq 0 = zeroIdx := by
    rcases (hrangeT.symm ▸ h0_memT : zeroIdx ∈ Set.range mSeq) with ⟨s, hs⟩
    have hle : (mSeq 0).val ≤ 0 := by
      have := hmono.monotone (Fin.zero_le s); rw [hs] at this; exact this
    exact Fin.ext (Nat.eq_zero_of_le_zero hle)
  have hmlast : mSeq (Fin.last sStar) = lastIdx := by
    rcases (hrangeT.symm ▸ Finset.mem_insert_self _ _ : lastIdx ∈ Set.range mSeq) with ⟨s, hs⟩
    refine le_antisymm ?_ (hs ▸ hmono.monotone (Fin.le_last s))
    change (mSeq (Fin.last sStar)).val ≤ mStar - 1; omega
  have hmlast_val : (mSeq (Fin.last sStar)).val + 1 = mStar := by
    rw [hmlast]; dsimp [lastIdx]; omega
  have hcore_ind : ∀ s : Fin sStar, Y (mSeq s.castSucc).succ ∉
      Submodule.span ℝ {Z | ∃ j : Fin (mStar + 1), j ≤ (mSeq s.castSucc).castSucc ∧ Z = Y j} :=
    fun s ↦ (Finset.mem_filter.mp ((Finset.mem_insert.mp (hmemT s.castSucc)).resolve_left
      (hmlast ▸ hmono (Fin.castSucc_lt_last s)).ne)).2.2
  have hmid_dep : ∀ s : Fin sStar, ∀ r : Fin (mStar + 1),
      (mSeq s.castSucc).succ < r → r ≤ (mSeq s.succ).castSucc →
        Y r ∈ Submodule.span ℝ {Z | ∃ j : Fin (mStar + 1), j < r ∧ Z = Y j} := by
    intro s r hlo hhi
    have hr_lt : r.val < mStar := Nat.lt_of_le_of_lt hhi (mSeq s.succ).isLt
    let k : Fin mStar := ⟨r.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) hr_lt⟩
    have hr_eq : r = k.succ := Fin.ext (by
      have : (mSeq s.castSucc).val + 1 < r.val := hlo; change r.val = r.val - 1 + 1; omega)
    have hk_not_T : k ∉ Tind := fun hkT ↦ by
      rcases (hrangeT.symm ▸ hkT : k ∈ Set.range mSeq) with ⟨t, ht⟩
      have h1 : mSeq s.castSucc < mSeq t := by
        rw [ht]; change (mSeq s.castSucc).val < r.val - 1
        have : (mSeq s.castSucc).val + 1 < r.val := hlo; omega
      have h2 : mSeq t < mSeq s.succ := by
        rw [ht]; change r.val - 1 < (mSeq s.succ).val
        have : r.val ≤ (mSeq s.succ).val := hhi; omega
      have ht1 : s.val < t.val := hmono.lt_iff_lt.mp h1
      have ht2 : t.val < s.val + 1 := hmono.lt_iff_lt.mp h2; omega
    have hk_not_S : k ∉ Sind := fun h ↦ hk_not_T (Finset.mem_insert_of_mem h)
    simp only [Sind, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_not] at hk_not_S
    have hset : {Z | ∃ j : Fin (mStar + 1), j ≤ k.castSucc ∧ Z = Y j} =
        {Z | ∃ j : Fin (mStar + 1), j < r ∧ Z = Y j} := by
      ext Z; simp only [Set.mem_ofPred_eq, hr_eq]
      exact exists_congr fun j ↦ and_congr_left'
        (by change j.val ≤ k.val ↔ j.val < k.val + 1; omega)
    rw [← hset, hr_eq]; exact hk_not_S (by change r.val - 1 + 1 < mStar; omega)
  have hF_anti : ∀ {a b : Fin (mStar + 1)}, a ≤ b → F b ≤ F a := by
    intro a b hab; obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hab
    induction d generalizing b with
    | zero => exact (Fin.ext (by omega) : a = b) ▸ le_rfl
    | succ d ih =>
      let b' : Fin (mStar + 1) := ⟨a.val + d, by omega⟩
      have hb'_le : F b' ≤ F a := ih (by change a.val ≤ a.val + d; omega) rfl
      let m : Fin mStar := ⟨b'.val, by change a.val + d < mStar; omega⟩
      have hm_succ : m.succ = b := Fin.ext (by change a.val + d + 1 = b.val; omega)
      have hstep : F b ≤ F b' := fun D hD ↦ by
        have hmem : D ∈ (F m.succ : Set _) := hm_succ.symm ▸ hD
        rw [hIII m] at hmem; exact hmem.1
      exact hstep.trans hb'_le
  have hF_orth : ∀ (r : Fin (mStar + 1)) (D : SymmFrobenius (Fin p)), D ∈ F r →
      ∀ j : Fin (mStar + 1), j ≤ r → inner ℝ D (Y j) = 0 := by
    intro r D hDr j hj
    by_cases hj0 : j = 0
    · rw [hj0, hY0, inner_zero_right]
    · have hj_pos : 0 < j.val := Nat.pos_of_ne_zero fun h ↦ hj0 (Fin.ext h)
      let m : Fin mStar := ⟨j.val - 1, by omega⟩
      have hm_succ : m.succ = j := Fin.ext (by change j.val - 1 + 1 = j.val; omega)
      have hDj : D ∈ (F m.succ : Set _) := hm_succ.symm ▸ (hF_anti hj hDr)
      rw [hIII m] at hDj; exact hm_succ ▸ hDj.2
  have hF_const : ∀ s : Fin sStar, ∀ r : Fin (mStar + 1),
      (mSeq s.castSucc).succ ≤ r → r ≤ (mSeq s.succ).castSucc →
        F r = F (mSeq s.castSucc).succ := by
    intro s r hlo hhi; obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hlo
    induction d generalizing r with
    | zero => rw [(Fin.ext (by omega) : r = (mSeq s.castSucc).succ)]
    | succ d ih =>
      let r' : Fin (mStar + 1) := ⟨(mSeq s.castSucc).succ.val + d, by omega⟩
      have hr'_eq : F r' = F (mSeq s.castSucc).succ :=
        ih r' (by change (mSeq s.castSucc).succ.val ≤ (mSeq s.castSucc).succ.val + d; omega)
          (by change (mSeq s.castSucc).succ.val + d ≤ (mSeq s.succ).castSucc.val
              have : r.val ≤ _ := hhi; omega) rfl
      let m : Fin mStar := ⟨r'.val, by
        change (mSeq s.castSucc).succ.val + d < mStar; have : r.val ≤ (mSeq s.succ).val := hhi
        omega⟩
      have hm_succ : m.succ = r :=
        Fin.ext (by change (mSeq s.castSucc).succ.val + d + 1 = r.val; omega)
      have hdep := hmid_dep s r (by change (mSeq s.castSucc).succ.val < r.val; omega) hhi
      have hstep : F r = F r' := by
        apply PointedCone.Face.ext; intro D; change D ∈ (F r : Set _) ↔ D ∈ (F r' : Set _)
        rw [← hm_succ, hIII m]; refine ⟨fun h ↦ h.1, fun hD ↦ ⟨hD, ?_⟩⟩
        let K : Submodule ℝ (SymmFrobenius (Fin p)) := LinearMap.ker (innerSL ℝ D).toLinearMap
        have hker : {Z | ∃ j : Fin (mStar + 1), j < r ∧ Z = Y j} ⊆ (K : Set _) := by
          rintro Z ⟨j, hj, rfl⟩; change inner ℝ D (Y j) = 0
          exact hF_orth r' D hD j
            (by change j.val ≤ (mSeq s.castSucc).succ.val + d; have : j.val < r.val := hj; omega)
        exact hm_succ ▸ (Submodule.span_le.mpr hker) hdep
      rw [hstep, hr'_eq]
  let YBar : Fin (sStar + 2) → SymmFrobenius (Fin p) :=
    Fin.cons (Y 0) (fun s : Fin (sStar + 1) ↦ Y (mSeq s).succ)
  let FBar : Fin (sStar + 2) → PointedCone.Face (copositivePointedCone p) :=
    Fin.cons (F 0) (fun s : Fin (sStar + 1) ↦ F (mSeq s).succ)
  have hFBar_cast : ∀ s : Fin (sStar + 1), FBar s.castSucc = F (mSeq s).castSucc :=
    Fin.cases (by change FBar 0 = F (mSeq 0).castSucc; simp only [FBar, Fin.cons_zero, hm0]; rfl)
      fun t ↦ by
        change FBar t.castSucc.succ = F (mSeq t.succ).castSucc; simp only [FBar, Fin.cons_succ]
        exact (hF_const t (mSeq t.succ).castSucc (by
          change (mSeq t.castSucc).val + 1 ≤ (mSeq t.succ).val
          exact Nat.succ_le_of_lt (hmono Fin.castSucc_lt_succ)) le_rfl).symm
  have hBar_I_III : ∀ s : Fin (sStar + 1),
      YBar s.succ ∈ ProperCone.innerDual (FBar s.castSucc : Set (SymmFrobenius (Fin p))) ∧
      YBar s.succ ∈ P.ker ∧ (FBar s.succ : Set (SymmFrobenius (Fin p))) =
        {D ∈ (FBar s.castSucc : Set (SymmFrobenius (Fin p))) | inner ℝ D (YBar s.succ) = 0} :=
    fun s ↦ by
      rw [hFBar_cast s]; simp only [YBar, FBar, Fin.cons_succ]
      exact ⟨hI (mSeq s), hII (mSeq s), hIII (mSeq s)⟩
  have hBar_IV : ∀ s : Fin sStar, YBar s.castSucc.succ ∉
      Submodule.span ℝ {Z | ∃ j : Fin (sStar + 2), j ≤ s.castSucc.castSucc ∧ Z = YBar j} := by
    intro s hmem
    have hsub : {Z | ∃ j : Fin (sStar + 2), j ≤ s.castSucc.castSucc ∧ Z = YBar j} ⊆
        {Z | ∃ j : Fin (mStar + 1), j ≤ (mSeq s.castSucc).castSucc ∧ Z = Y j} := by
      rintro Z ⟨j, hj, rfl⟩
      refine Fin.cases (fun _ ↦ ⟨0, Fin.zero_le _, by simp [YBar]⟩) (fun t ht ↦ ?_) j hj
      have hlt : t < s.castSucc := by change t.val + 1 ≤ s.val at ht; change t.val < s.val; omega
      exact ⟨(mSeq t).succ, by
        change (mSeq t).val + 1 ≤ (mSeq s.castSucc).val
        exact Nat.succ_le_of_lt (hmono hlt), by simp [YBar]⟩
    exact hcore_ind s (Submodule.span_mono hsub hmem)
  have hsStar_le : sStar ≤ Module.finrank ℝ P.ker := by
    let v : Fin sStar → P.ker := fun s ↦ ⟨YBar s.castSucc.succ, (hBar_I_III s.castSucc).2.1⟩
    have hli : LinearIndependent ℝ v := by
      rw [Fintype.linearIndependent_iff]; intro c hsum; by_contra hne
      let supp : Finset (Fin sStar) := Finset.univ.filter fun s : Fin sStar ↦ c s ≠ 0
      have hsupp_ne : supp.Nonempty := by
        by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
        apply hne; intro s; by_contra hcs
        exact Finset.notMem_empty s (hemp ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ s, hcs⟩)
      let s₀ : Fin sStar := supp.max' hsupp_ne
      have hcs₀ : c s₀ ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem supp hsupp_ne)).2
      have hmax : ∀ s : Fin sStar, s₀ < s → c s = 0 := fun s hs ↦ by
        by_contra hcs
        exact not_lt_of_ge
          (Finset.le_max' supp s (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hcs⟩)) hs
      have hval : ∑ s : Fin sStar, c s • YBar s.castSucc.succ = 0 := by
        simpa [v] using congrArg Subtype.val hsum
      have hsplit : c s₀ • YBar s₀.castSucc.succ +
          ∑ s ∈ Finset.univ.filter (fun s : Fin sStar ↦ s < s₀),
            c s • YBar s.castSucc.succ = 0 := by
        rw [← hval]; symm
        calc ∑ s : Fin sStar, c s • YBar s.castSucc.succ
            = ∑ s ∈ insert s₀ (Finset.univ.filter fun s : Fin sStar ↦ s < s₀),
                c s • YBar s.castSucc.succ :=
              (Finset.sum_subset (Finset.subset_univ _) fun s _ hs ↦ by
                simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
                  not_or, not_lt] at hs
                rw [hmax s (lt_of_le_of_ne hs.2 (Ne.symm hs.1)), zero_smul]).symm
          _ = _ := Finset.sum_insert (by simp)
      have hcomb : YBar s₀.castSucc.succ =
          ∑ s ∈ Finset.univ.filter (fun s : Fin sStar ↦ s < s₀),
            (-(c s₀)⁻¹ * c s) • YBar s.castSucc.succ := by
        have h2 := congrArg ((c s₀)⁻¹ • ·) (eq_neg_of_add_eq_zero_left hsplit)
        rw [inv_smul_smul₀ hcs₀, smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib] at h2
        rw [h2]; exact Finset.sum_congr rfl fun s _ ↦ by rw [smul_smul, ← neg_smul, neg_mul]
      apply hBar_IV s₀; rw [hcomb]
      refine Submodule.sum_mem _ fun s hs ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      exact ⟨s.castSucc.succ,
        Nat.succ_le_of_lt ((Finset.mem_filter.mp hs).2 : s.val < s₀.val), rfl⟩
    simpa using hli.fintype_card_le_finrank
  exact ⟨sStar, mSeq, YBar, FBar, hm0, hmono, hmlast_val, rfl, rfl, fun _ ↦ ⟨rfl, rfl⟩,
    hcore_ind, hmid_dep, hF_const, hBar_I_III, hBar_IV, hsStar_le⟩

/-- End-to-end compressed modification applied to any `REG-LCoP` trace: produces
$s_* \le \dim(\mathrm{Ker}\, \mathcal{A})$ core iterations satisfying (I)–(IV) with the same final
cone $\bar{\mathcal{F}}_{s_* + 1} = \mathcal{F}_{m_*}$. -/
theorem RegLCoPTrace.compressed {P : LinearCoP n p} (T : RegLCoPTrace P) :
    ∃ (sStar : ℕ) (mSeq : Fin (sStar + 1) → Fin T.mStar)
      (YBar : Fin (sStar + 2) → SymmFrobenius (Fin p))
      (FBar : Fin (sStar + 2) → PointedCone.Face (copositivePointedCone p)),
      mSeq 0 = ⟨0, T.mStar_pos⟩ ∧ StrictMono mSeq ∧ (mSeq (Fin.last sStar)).val + 1 = T.mStar ∧
      YBar 0 = 0 ∧ FBar 0 = ⊤ ∧
      (∀ s : Fin (sStar + 1), YBar s.succ = T.Y (mSeq s).succ ∧ FBar s.succ = T.F (mSeq s).succ) ∧
      FBar (Fin.last (sStar + 1)) = T.F (Fin.last T.mStar) ∧
      (∀ s : Fin (sStar + 1),
        YBar s.succ ∈ ProperCone.innerDual (FBar s.castSucc : Set (SymmFrobenius (Fin p))) ∧
        YBar s.succ ∈ P.ker ∧ (FBar s.succ : Set (SymmFrobenius (Fin p))) =
          {D ∈ (FBar s.castSucc : Set (SymmFrobenius (Fin p))) |
            inner ℝ D (YBar s.succ) = 0}) ∧
      (∀ s : Fin sStar, YBar s.castSucc.succ ∉
        Submodule.span ℝ {Z | ∃ j : Fin (sStar + 2), j ≤ s.castSucc.castSucc ∧ Z = YBar j}) ∧
      sStar ≤ Module.finrank ℝ P.ker := by
  rcases P.compressed_modification T.mStar_pos T.Y T.F T.Y_zero T.Y_one_ne_zero
      T.Y_mem_innerDual T.Y_mem_ker T.F_succ_eq with
    ⟨sStar, mSeq, YBar, FBar, hm0, hmono, hmlast, hY0, hF0, hBar_eq, _, _, _, hI_III, hIV, hle⟩
  refine ⟨sStar, mSeq, YBar, FBar, hm0, hmono, hmlast, hY0.trans T.Y_zero, hF0.trans T.F_zero,
    hBar_eq, ?_, hI_III, hIV, hle⟩
  rw [show Fin.last (sStar + 1) = (Fin.last sStar).succ from rfl, (hBar_eq (Fin.last sStar)).2,
    (Fin.ext hmlast : (mSeq (Fin.last sStar)).succ = Fin.last T.mStar)]

/-- End-to-end compressed `REG-LCoP` termination theorem: under $A_0 \in \mathcal{COP}^p$, either
the Slater condition holds or `REG-LCoP` terminates with a compressed trace having at most
$\dim(\mathrm{Ker}\, \mathcal{A})$ core iterations satisfying (I)–(IV). -/
theorem LinearCoP.regLCoP_terminates_compressed (P : LinearCoP n p)
    (hA0 : P.A₀ ∈ copositiveCone (Fin p)) :
    P.HasSlater ∨
    ∃ (T : RegLCoPTrace P) (sStar : ℕ) (mSeq : Fin (sStar + 1) → Fin T.mStar)
      (YBar : Fin (sStar + 2) → SymmFrobenius (Fin p))
      (FBar : Fin (sStar + 2) → PointedCone.Face (copositivePointedCone p)),
      mSeq 0 = ⟨0, T.mStar_pos⟩ ∧ StrictMono mSeq ∧ (mSeq (Fin.last sStar)).val + 1 = T.mStar ∧
      YBar 0 = 0 ∧ FBar 0 = ⊤ ∧
      (∀ s : Fin (sStar + 1), YBar s.succ = T.Y (mSeq s).succ ∧ FBar s.succ = T.F (mSeq s).succ) ∧
      FBar (Fin.last (sStar + 1)) = T.F (Fin.last T.mStar) ∧
      (∀ s : Fin (sStar + 1),
        YBar s.succ ∈ ProperCone.innerDual (FBar s.castSucc : Set (SymmFrobenius (Fin p))) ∧
        YBar s.succ ∈ P.ker ∧ (FBar s.succ : Set (SymmFrobenius (Fin p))) =
          {D ∈ (FBar s.castSucc : Set (SymmFrobenius (Fin p))) |
            inner ℝ D (YBar s.succ) = 0}) ∧
      (∀ s : Fin sStar, YBar s.castSucc.succ ∉
        Submodule.span ℝ {Z | ∃ j : Fin (sStar + 2), j ≤ s.castSucc.castSucc ∧ Z = YBar j}) ∧
      sStar ≤ Module.finrank ℝ P.ker := by
  rcases P.regLCoP_terminates hA0 with hS | hT
  · exact Or.inl hS
  · rcases hT with ⟨T⟩
    rcases T.compressed with
      ⟨sStar, mSeq, YBar, FBar, hm0, hmono, hmlast, hY0, hF0, hBar_eq, hFlast, hI_III, hIV, hle⟩
    exact Or.inr
      ⟨T, sStar, mSeq, YBar, FBar, hm0, hmono, hmlast, hY0, hF0, hBar_eq, hFlast,
        hI_III, hIV, hle⟩

end Papers.arxiv_2109_00080

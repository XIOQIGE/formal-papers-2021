module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ioannis Kordonis, Athanasios-Rafail Lagos,
   George P. Papavassilopoulos, "Dynamic Games of Social Distancing during an Epidemic: Analysis
   of Asymmetric Solutions", arXiv:2105.12431 (v1), https://arxiv.org/abs/2105.12431. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2105_12431.Model

import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Card
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Strategy Distributions and Coupled Type-Strategy Epidemic Dynamics

This module formalizes the strategy-distribution simplex and the coupled $2 M \cdot 2^N + 1$
type-strategy epidemic ODE system from Section 4.1 and Appendix A.4 (Lemma 2) of Kordonis,
Lagos, and Papavassilopoulos (`arXiv:2105.12431v1`) under standard Lean axioms:

1. **Strategy distributions over extreme actions**: binary enumeration `extremeVec` of the $2^N$
   bang-bang strategies in $\tilde{U} = \{u_m, u_M\}^N$ with bijection `bijective_extremeVec` onto
   `ExtremeActionSpace P`, and the product simplex `DistSet P` ($\Pi = \Delta_1 \times \dots \times
   \Delta_M$) in `EuclideanSpace ℝ (Fin P.M × Fin (2 ^ P.N))` together with nonemptiness,
   convexity, closedness, and compactness.
2. **Coupled type-strategy epidemic ODE and continuity (Lemma 2)**: construction of the
   piecewise-smooth trajectory `(stateS P π τ j l, stateI P π τ j l, stateZ P π τ)` on $[0, T]$
   solving the coupled $2 M \cdot 2^N + 1$ differential equations on each decision interval
   $[t_k, t_{k+1}]$, proof of $[0, 1]^2$ compartment invariance (`stateS_nonneg`, `stateI_nonneg`,
   `stateS_add_stateI_le_one`), positivity of `IfStepDist` and `ubarStepDist`, and Grönwall
   continuous dependence (`continuousOn_IfStepDist`, `continuousOn_ubarStepDist`,
   `continuousOn_costVec`).

## Main declarations

- `Papers.arxiv_2105_12431.extremeVec`, `Papers.arxiv_2105_12431.bijective_extremeVec`,
  `Papers.arxiv_2105_12431.DistSet`, `Papers.arxiv_2105_12431.nonempty_distSet`,
  `Papers.arxiv_2105_12431.convex_distSet`, `Papers.arxiv_2105_12431.isClosed_distSet`,
  `Papers.arxiv_2105_12431.isCompact_distSet`.
- `Papers.arxiv_2105_12431.stateS`, `Papers.arxiv_2105_12431.stateI`,
  `Papers.arxiv_2105_12431.stateZ`, `Papers.arxiv_2105_12431.stateS_nonneg`,
  `Papers.arxiv_2105_12431.stateI_nonneg`, `Papers.arxiv_2105_12431.stateS_add_stateI_le_one`,
  `Papers.arxiv_2105_12431.IfStepDist`, `Papers.arxiv_2105_12431.ubarStepDist`,
  `Papers.arxiv_2105_12431.costVec`, `Papers.arxiv_2105_12431.continuousOn_IfStepDist`,
  `Papers.arxiv_2105_12431.continuousOn_ubarStepDist`,
  `Papers.arxiv_2105_12431.continuousOn_costVec`.

## Source correspondence

- Section 4.1 (`dynamicGame_.tex:320-346`): `extremeVec`,
  `bijective_extremeVec`, `DistSet`, `IfStepDist`, `ubarStepDist`, `costVec`.
- Appendix A.4, Lemma 2 (`dynamicGame_.tex:748-778`): `stateS`, `stateI`, `stateZ`,
  `stateS_nonneg`, `stateI_nonneg`, `stateS_add_stateI_le_one`, `continuousOn_IfStepDist`,
  `continuousOn_ubarStepDist`, `continuousOn_costVec`.
-/

open MeasureTheory Metric Set
open scoped BigOperators NNReal Topology

namespace Papers.arxiv_2105_12431

private lemma continuous_sum_finset {X ι : Type*} [TopologicalSpace X] {s : Finset ι}
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuousOn_sum_finset {X ι : Type*} [TopologicalSpace X] {A : Set X} {s : Finset ι}
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, ContinuousOn (f i) A) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma t_castSucc_le_succ (P : GameParams) (k : Fin P.N) :
    P.t k.castSucc ≤ P.t k.succ :=
  (P.ht_strictMono Fin.castSucc_lt_succ).le

public section

/-! ### Strategy Distribution Simplex $\Pi = \Delta_1 \times \dots \times \Delta_M$ -/

/-- Binary enumeration $v^l \in \tilde{U} = \{u_m, u_M\}^N$ of the $2^N$ extreme actions indexed by
`l : Fin (2 ^ P.N)`. -/
def extremeVec (P : GameParams) (l : Fin (2 ^ P.N)) : Fin P.N → ℝ :=
  decodeExtremeAction P (fun k ↦ l.val.testBit k.val)

/-- Definitional expansion of `extremeVec`. -/
lemma extremeVec_def (P : GameParams) (l : Fin (2 ^ P.N)) :
    extremeVec P l = decodeExtremeAction P (fun k ↦ l.val.testBit k.val) := by
  rfl

/-- Every indexed vector `extremeVec P l` belongs to `ExtremeActionSpace P`. -/
lemma extremeVec_mem_extremeActionSpace (P : GameParams) (l : Fin (2 ^ P.N)) :
    extremeVec P l ∈ ExtremeActionSpace P :=
  decodeExtremeAction_mem P _

/-- Every indexed vector `extremeVec P l` belongs to the feasible box `ActionSpace P`. -/
lemma extremeVec_mem_actionSpace (P : GameParams) (l : Fin (2 ^ P.N)) :
    extremeVec P l ∈ ActionSpace P :=
  extremeActionSpace_subset_actionSpace P (extremeVec_mem_extremeActionSpace P l)

/-- Lower bound $u_m \le v^l_k$ for every extreme action coordinate. -/
lemma u_m_le_extremeVec (P : GameParams) (l : Fin (2 ^ P.N)) (k : Fin P.N) :
    P.u_m ≤ extremeVec P l k :=
  (extremeVec_mem_actionSpace P l k).1

/-- Upper bound $v^l_k \le u_M$ for every extreme action coordinate. -/
lemma extremeVec_le_u_M (P : GameParams) (l : Fin (2 ^ P.N)) (k : Fin P.N) :
    extremeVec P l k ≤ P.u_M :=
  (extremeVec_mem_actionSpace P l k).2

/-- Strict positivity $0 < v^l_k$ of every extreme action coordinate. -/
lemma extremeVec_pos (P : GameParams) (l : Fin (2 ^ P.N)) (k : Fin P.N) :
    0 < extremeVec P l k :=
  lt_of_lt_of_le P.hum (u_m_le_extremeVec P l k)

/-- Unit upper bound $v^l_k \le 1$ of every extreme action coordinate. -/
lemma extremeVec_le_one (P : GameParams) (l : Fin (2 ^ P.N)) (k : Fin P.N) :
    extremeVec P l k ≤ 1 :=
  le_trans (extremeVec_le_u_M P l k) P.huM

private lemma injective_bitVec (N : ℕ) :
    Function.Injective (fun (l : Fin (2 ^ N)) (k : Fin N) ↦ l.val.testBit k.val) := by
  intro l₁ l₂ h
  refine Fin.ext (Nat.eq_of_testBit_eq fun m ↦ ?_)
  by_cases hm : m < N
  · exact congr_fun h ⟨m, hm⟩
  · have hpow : 2 ^ N ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hm)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le l₁.isLt hpow),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le l₂.isLt hpow)]

private lemma bijective_bitVec (N : ℕ) :
    Function.Bijective (fun (l : Fin (2 ^ N)) (k : Fin N) ↦ l.val.testBit k.val) := by
  rw [Fintype.bijective_iff_injective_and_card]
  exact ⟨injective_bitVec N, by simp⟩

/-- Injectivity of the extreme-action enumeration `extremeVec P`. -/
theorem injective_extremeVec (P : GameParams) : Function.Injective (extremeVec P) :=
  (injective_decodeExtremeAction P).comp (injective_bitVec P.N)

/-- The range of `extremeVec P` is `ExtremeActionSpace P`. -/
theorem range_extremeVec (P : GameParams) :
    Set.range (extremeVec P) = ExtremeActionSpace P := by
  ext u
  simp only [Set.mem_range, extremeVec_def, ← range_decodeExtremeAction]
  refine ⟨fun ⟨l, h⟩ ↦ ⟨_, h⟩, fun ⟨b, hb⟩ ↦ ?_⟩
  obtain ⟨l, hl⟩ := (bijective_bitVec P.N).2 b
  exact ⟨l, (congrArg (decodeExtremeAction P) hl).trans hb⟩

/-- Bijection between `Fin (2 ^ P.N)` and `ExtremeActionSpace P` induced by `extremeVec P`. -/
theorem bijective_extremeVec (P : GameParams) :
    Function.Bijective (fun l : Fin (2 ^ P.N) ↦
      (⟨extremeVec P l, extremeVec_mem_extremeActionSpace P l⟩ : ExtremeActionSpace P)) := by
  refine ⟨fun l₁ l₂ h ↦ injective_extremeVec P (congrArg Subtype.val h), fun ⟨u, hu⟩ ↦ ?_⟩
  rw [← range_extremeVec] at hu
  obtain ⟨l, rfl⟩ := hu
  exact ⟨l, rfl⟩

/-- Product simplex $\Pi = \Delta_1 \times \dots \times \Delta_M$ of joint strategy distributions
across player types and extreme actions. -/
def DistSet (P : GameParams) : Set (EuclideanSpace ℝ (Fin P.M × Fin (2 ^ P.N))) :=
  {π | (∀ j l, 0 ≤ π (j, l)) ∧ ∀ j, ∑ l : Fin (2 ^ P.N), π (j, l) = P.typeMass j}

/-- Definitional expansion of `DistSet`. -/
lemma distSet_def (P : GameParams) :
    DistSet P =
      {π | (∀ j l, 0 ≤ π (j, l)) ∧ ∀ j, ∑ l : Fin (2 ^ P.N), π (j, l) = P.typeMass j} := by
  rfl

@[simp]
lemma mem_distSet_iff {P : GameParams} {π : EuclideanSpace ℝ (Fin P.M × Fin (2 ^ P.N))} :
    π ∈ DistSet P ↔
      (∀ j l, 0 ≤ π (j, l)) ∧ ∀ j, ∑ l : Fin (2 ^ P.N), π (j, l) = P.typeMass j := by
  rfl

/-- Total mass conservation $\sum_{j, l} \pi_{j, l} = 1$ for every $\pi \in \Pi$. -/
lemma sum_eq_one_of_mem_distSet {P : GameParams}
    {π : EuclideanSpace ℝ (Fin P.M × Fin (2 ^ P.N))} (hπ : π ∈ DistSet P) :
    ∑ p : Fin P.M × Fin (2 ^ P.N), π p = 1 := by
  rw [Fintype.sum_prod_type]
  simp_rw [hπ.2, P.sum_typeMass]

/-- Every coordinate of $\pi \in \Pi$ lies in $[0, 1]$. -/
lemma apply_le_one_of_mem_distSet {P : GameParams}
    {π : EuclideanSpace ℝ (Fin P.M × Fin (2 ^ P.N))} (hπ : π ∈ DistSet P)
    (j : Fin P.M) (l : Fin (2 ^ P.N)) :
    π (j, l) ≤ 1 := by
  rw [← sum_eq_one_of_mem_distSet hπ]
  exact Finset.single_le_sum (fun p _ ↦ hπ.1 p.1 p.2) (Finset.mem_univ (j, l))

/-- Nonemptiness of `DistSet P`, witnessed by concentrating each type mass $m_j$ on index `0`. -/
theorem nonempty_distSet (P : GameParams) : (DistSet P).Nonempty := by
  let l₀ : Fin (2 ^ P.N) := ⟨0, Nat.two_pow_pos P.N⟩
  refine ⟨WithLp.toLp 2 (fun p : Fin P.M × Fin (2 ^ P.N) ↦
    if p.2 = l₀ then P.typeMass p.1 else 0), ?_⟩
  rw [mem_distSet_iff]
  refine ⟨fun j l ↦ ?_, fun j ↦ by simp⟩
  dsimp only [WithLp.ofLp_toLp]
  split_ifs
  · exact (P.typeMass_pos j).le
  · exact le_rfl

/-- Convexity of the strategy distribution set `DistSet P`. -/
theorem convex_distSet (P : GameParams) : Convex ℝ (DistSet P) := by
  intro π₁ hπ₁ π₂ hπ₂ a b ha hb hab
  rw [mem_distSet_iff]
  refine ⟨fun j l ↦ ?_, fun j ↦ ?_⟩
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hπ₁.1 j l)) (mul_nonneg hb (hπ₂.1 j l))
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hπ₁.2 j, hπ₂.2 j]
    linear_combination P.typeMass j * hab

/-- Closedness of the strategy distribution set `DistSet P`. -/
theorem isClosed_distSet (P : GameParams) : IsClosed (DistSet P) := by
  have hEq : DistSet P =
      (⋂ p : Fin P.M × Fin (2 ^ P.N), {π | 0 ≤ π p}) ∩
        ⋂ j : Fin P.M, {π | ∑ l : Fin (2 ^ P.N), π (j, l) = P.typeMass j} := by
    ext π; simp [DistSet, Prod.forall]
  rw [hEq]
  refine IsClosed.inter (isClosed_iInter fun p ↦ isClosed_le continuous_const
    (PiLp.continuous_apply 2 _ p)) (isClosed_iInter fun j ↦ ?_)
  exact isClosed_eq (continuous_sum_finset fun l _ ↦ PiLp.continuous_apply 2 _ (j, l))
    continuous_const

/-- Compactness of the strategy distribution set `DistSet P`. -/
theorem isCompact_distSet (P : GameParams) : IsCompact (DistSet P) := by
  refine IsCompact.of_isClosed_subset (isCompact_closedBall 0 1) (isClosed_distSet P) fun π hπ ↦ ?_
  rw [mem_closedBall_zero_iff]
  refine le_of_sq_le_sq ?_ zero_le_one
  rw [EuclideanSpace.real_norm_sq_eq, one_pow, ← sum_eq_one_of_mem_distSet hπ]
  exact Finset.sum_le_sum fun p _ ↦ by
    nlinarith [hπ.1 p.1 p.2, apply_le_one_of_mem_distSet hπ p.1 p.2]

/-! ### Coupled Type-Strategy Epidemic ODE and Continuous Dependence -/

private abbrev Idx (P : GameParams) : Type := Fin P.M × Fin (2 ^ P.N)
private abbrev StateSpace (P : GameParams) : Type := (Idx P → ℝ) × (Idx P → ℝ) × ℝ

private lemma stateSpace_norm_le {P : GameParams} {x : StateSpace P} {C : ℝ} (hC : 0 ≤ C)
    (h1 : ∀ p, |x.1 p| ≤ C) (h2 : ∀ p, |x.2.1 p| ≤ C) (h3 : |x.2.2| ≤ C) : ‖x‖ ≤ C := by
  change max ‖x.1‖ (max ‖x.2.1‖ ‖x.2.2‖) ≤ C
  refine max_le ((pi_norm_le_iff_of_nonneg hC).mpr fun p ↦ ?_)
    (max_le ((pi_norm_le_iff_of_nonneg hC).mpr fun p ↦ ?_) ?_)
  · simpa [Real.norm_eq_abs] using h1 p
  · simpa [Real.norm_eq_abs] using h2 p
  · simpa [Real.norm_eq_abs] using h3

private lemma abs_fst_le_norm {P : GameParams} (x : StateSpace P) (p : Idx P) :
    |x.1 p| ≤ ‖x‖ := by
  have h1 : |x.1 p| ≤ ‖x.1‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm x.1 p
  exact h1.trans (le_max_left ‖x.1‖ ‖x.2‖)

private lemma abs_snd_fst_le_norm {P : GameParams} (x : StateSpace P) (p : Idx P) :
    |x.2.1 p| ≤ ‖x‖ := by
  have h1 : |x.2.1 p| ≤ ‖x.2.1‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm x.2.1 p
  exact h1.trans ((le_max_left ‖x.2.1‖ ‖x.2.2‖).trans (le_max_right ‖x.1‖ ‖x.2‖))

private def proj01 (x : ℝ) : ℝ := max 0 (min 1 x)

private lemma proj01_nonneg (x : ℝ) : 0 ≤ proj01 x := le_max_left 0 _
private lemma proj01_le_one (x : ℝ) : proj01 x ≤ 1 := max_le zero_le_one (min_le_left 1 x)

private lemma proj01_of_nonpos {x : ℝ} (hx : x ≤ 0) : proj01 x = 0 := by
  unfold proj01; rw [min_eq_right (le_trans hx zero_le_one), max_eq_left hx]

private lemma proj01_eq_self {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : proj01 x = x := by
  unfold proj01; rw [min_eq_right hx1, max_eq_right hx0]

private lemma abs_proj01_sub_le (x y : ℝ) : |proj01 x - proj01 y| ≤ |x - y| := by
  unfold proj01; rw [max_def, max_def, min_def, min_def]
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith [le_abs_self (x - y), neg_le_abs (x - y)]

private lemma abs_apply_le_norm {ι : Type*} [Fintype ι] (w : EuclideanSpace ℝ ι) (p : ι) :
    |w p| ≤ ‖w‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg w)
  rw [sq_abs, EuclideanSpace.real_norm_sq_eq]
  exact Finset.single_le_sum (fun q _ ↦ sq_nonneg (w q)) (Finset.mem_univ p)

private noncomputable def clampedIf (P : GameParams)
    (π : EuclideanSpace ℝ (Idx P)) (k : Fin P.N) (I : Idx P → ℝ) : ℝ :=
  ∑ p : Idx P, proj01 (π p) * proj01 (I p) * extremeVec P p.2 k

private def cardIdx (P : GameParams) : ℝ := (Fintype.card (Idx P) : ℝ)
private lemma cardIdx_nonneg (P : GameParams) : 0 ≤ cardIdx P := Nat.cast_nonneg _

private lemma clampedIf_nonneg (P : GameParams) (π : EuclideanSpace ℝ (Idx P))
    (k : Fin P.N) (I : Idx P → ℝ) : 0 ≤ clampedIf P π k I :=
  Finset.sum_nonneg fun p _ ↦
    mul_nonneg (mul_nonneg (proj01_nonneg _) (proj01_nonneg _)) (extremeVec_pos P p.2 k).le

private lemma clampedIf_le_cardIdx (P : GameParams) (π : EuclideanSpace ℝ (Idx P))
    (k : Fin P.N) (I : Idx P → ℝ) : clampedIf P π k I ≤ cardIdx P := by
  calc clampedIf P π k I
      ≤ ∑ _p : Idx P, (1 : ℝ) := Finset.sum_le_sum fun p _ ↦ by
        have h1 : proj01 (π p) * proj01 (I p) ≤ 1 := by
          nlinarith [proj01_nonneg (π p), proj01_le_one (π p),
            proj01_nonneg (I p), proj01_le_one (I p)]
        nlinarith [proj01_nonneg (π p), proj01_nonneg (I p),
          extremeVec_pos P p.2 k, extremeVec_le_one P p.2 k]
    _ = cardIdx P := by simp [cardIdx]

private lemma abs_clampedIf_sub_state_le (P : GameParams) (π : EuclideanSpace ℝ (Idx P))
    (k : Fin P.N) (x y : StateSpace P) :
    |clampedIf P π k x.2.1 - clampedIf P π k y.2.1| ≤ cardIdx P * ‖x - y‖ := by
  unfold clampedIf; rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ p : Idx P, |proj01 (π p) * proj01 (x.2.1 p) * extremeVec P p.2 k -
          proj01 (π p) * proj01 (y.2.1 p) * extremeVec P p.2 k|
      ≤ ∑ _p : Idx P, ‖x - y‖ := Finset.sum_le_sum fun p _ ↦ by
        have hrew : proj01 (π p) * proj01 (x.2.1 p) * extremeVec P p.2 k -
            proj01 (π p) * proj01 (y.2.1 p) * extremeVec P p.2 k =
            (proj01 (π p) * extremeVec P p.2 k) * (proj01 (x.2.1 p) - proj01 (y.2.1 p)) := by ring
        have hc0 : 0 ≤ proj01 (π p) * extremeVec P p.2 k :=
          mul_nonneg (proj01_nonneg _) (extremeVec_pos P p.2 k).le
        have hc1 : proj01 (π p) * extremeVec P p.2 k ≤ 1 := by
          nlinarith [proj01_nonneg (π p), proj01_le_one (π p),
            extremeVec_pos P p.2 k, extremeVec_le_one P p.2 k]
        have hd : |proj01 (x.2.1 p) - proj01 (y.2.1 p)| ≤ ‖x - y‖ :=
          (abs_proj01_sub_le _ _).trans (abs_snd_fst_le_norm (x - y) p)
        rw [hrew, abs_mul, abs_of_nonneg hc0]
        nlinarith [abs_nonneg (proj01 (x.2.1 p) - proj01 (y.2.1 p))]
    _ = cardIdx P * ‖x - y‖ := by simp [cardIdx]

private lemma abs_clampedIf_sub_param_le (P : GameParams)
    (π₁ π₂ : EuclideanSpace ℝ (Idx P)) (k : Fin P.N) (I : Idx P → ℝ) :
    |clampedIf P π₁ k I - clampedIf P π₂ k I| ≤ cardIdx P * ‖π₁ - π₂‖ := by
  unfold clampedIf; rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ p : Idx P, |proj01 (π₁ p) * proj01 (I p) * extremeVec P p.2 k -
          proj01 (π₂ p) * proj01 (I p) * extremeVec P p.2 k|
      ≤ ∑ _p : Idx P, ‖π₁ - π₂‖ := Finset.sum_le_sum fun p _ ↦ by
        have hrew : proj01 (π₁ p) * proj01 (I p) * extremeVec P p.2 k -
            proj01 (π₂ p) * proj01 (I p) * extremeVec P p.2 k =
            (proj01 (I p) * extremeVec P p.2 k) * (proj01 (π₁ p) - proj01 (π₂ p)) := by ring
        have hc0 : 0 ≤ proj01 (I p) * extremeVec P p.2 k :=
          mul_nonneg (proj01_nonneg _) (extremeVec_pos P p.2 k).le
        have hc1 : proj01 (I p) * extremeVec P p.2 k ≤ 1 := by
          nlinarith [proj01_nonneg (I p), proj01_le_one (I p),
            extremeVec_pos P p.2 k, extremeVec_le_one P p.2 k]
        have hd : |proj01 (π₁ p) - proj01 (π₂ p)| ≤ ‖π₁ - π₂‖ := by
          refine (abs_proj01_sub_le _ _).trans ?_
          simpa [PiLp.sub_apply] using abs_apply_le_norm (π₁ - π₂) p
        rw [hrew, abs_mul, abs_of_nonneg hc0]
        nlinarith [abs_nonneg (proj01 (π₁ p) - proj01 (π₂ p))]
    _ = cardIdx P * ‖π₁ - π₂‖ := by simp [cardIdx]

private noncomputable def clampedField (P : GameParams)
    (π : EuclideanSpace ℝ (Idx P)) (k : Fin P.N) (x : StateSpace P) : StateSpace P :=
  let IfVal := clampedIf P π k x.2.1
  (fun p ↦ -P.r * extremeVec P p.2 k * proj01 (x.1 p) * IfVal,
   fun p ↦ P.r * extremeVec P p.2 k * proj01 (x.1 p) * IfVal - P.α p.1 * proj01 (x.2.1 p),
   IfVal)

private noncomputable def αMax (P : GameParams) : ℝ :=
  have : Nonempty (Fin P.M) := ⟨⟨0, P.hM⟩⟩
  Finset.univ.sup' Finset.univ_nonempty P.α

private lemma α_le_αMax (P : GameParams) (j : Fin P.M) : P.α j ≤ αMax P := by
  have : Nonempty (Fin P.M) := ⟨⟨0, P.hM⟩⟩
  exact Finset.le_sup' P.α (Finset.mem_univ j)

private lemma αMax_pos (P : GameParams) : 0 < αMax P :=
  lt_of_lt_of_le (P.hα_pos ⟨0, P.hM⟩) (α_le_αMax P ⟨0, P.hM⟩)

private noncomputable def fieldBound (P : GameParams) : ℝ≥0 :=
  ⟨P.r * cardIdx P + αMax P + cardIdx P + 1, by
    linarith [mul_nonneg P.hr.le (cardIdx_nonneg P), αMax_pos P, cardIdx_nonneg P]⟩

private noncomputable def fieldLip (P : GameParams) : ℝ≥0 :=
  ⟨2 * P.r * cardIdx P + αMax P + cardIdx P + 1, by
    nlinarith [P.hr, cardIdx_nonneg P, αMax_pos P]⟩

private lemma fieldLip_pos (P : GameParams) : 0 < (fieldLip P : ℝ) := by
  change 0 < 2 * P.r * cardIdx P + αMax P + cardIdx P + 1
  nlinarith [P.hr, cardIdx_nonneg P, αMax_pos P]

private lemma norm_clampedField_le (P : GameParams) (π : EuclideanSpace ℝ (Idx P))
    (k : Fin P.N) (x : StateSpace P) : ‖clampedField P π k x‖ ≤ fieldBound P := by
  have hterm : ∀ p : Idx P,
      0 ≤ P.r * (extremeVec P p.2 k * proj01 (x.1 p) * clampedIf P π k x.2.1) ∧
        P.r * (extremeVec P p.2 k * proj01 (x.1 p) * clampedIf P π k x.2.1) ≤ P.r * cardIdx P :=
    fun p ↦ by
      have h0 : 0 ≤ extremeVec P p.2 k * proj01 (x.1 p) * clampedIf P π k x.2.1 :=
        mul_nonneg (mul_nonneg (extremeVec_pos P p.2 k).le (proj01_nonneg _))
          (clampedIf_nonneg P π k x.2.1)
      have h1 : extremeVec P p.2 k * proj01 (x.1 p) ≤ 1 := by
        nlinarith [extremeVec_pos P p.2 k, extremeVec_le_one P p.2 k,
          proj01_nonneg (x.1 p), proj01_le_one (x.1 p)]
      have h2 : extremeVec P p.2 k * proj01 (x.1 p) * clampedIf P π k x.2.1 ≤ cardIdx P := by
        nlinarith [clampedIf_nonneg P π k x.2.1, clampedIf_le_cardIdx P π k x.2.1]
      exact ⟨mul_nonneg P.hr.le h0, mul_le_mul_of_nonneg_left h2 P.hr.le⟩
  refine stateSpace_norm_le (fieldBound P).coe_nonneg (fun p ↦ ?_) (fun p ↦ ?_) ?_
  · change |-P.r * extremeVec P p.2 k * proj01 (x.1 p) * clampedIf P π k x.2.1| ≤
      P.r * cardIdx P + αMax P + cardIdx P + 1
    have hrew : -P.r * extremeVec P p.2 k * proj01 (x.1 p) * clampedIf P π k x.2.1 =
        -(P.r * (extremeVec P p.2 k * proj01 (x.1 p) * clampedIf P π k x.2.1)) := by ring
    rw [hrew, abs_neg, abs_of_nonneg (hterm p).1]
    linarith [(hterm p).2, αMax_pos P, cardIdx_nonneg P]
  · change |P.r * extremeVec P p.2 k * proj01 (x.1 p) * clampedIf P π k x.2.1 -
        P.α p.1 * proj01 (x.2.1 p)| ≤ P.r * cardIdx P + αMax P + cardIdx P + 1
    have hrew : P.r * extremeVec P p.2 k * proj01 (x.1 p) * clampedIf P π k x.2.1 =
        P.r * (extremeVec P p.2 k * proj01 (x.1 p) * clampedIf P π k x.2.1) := by ring
    have hα0 : 0 ≤ P.α p.1 * proj01 (x.2.1 p) := mul_nonneg (P.hα_pos p.1).le (proj01_nonneg _)
    have hα1 : P.α p.1 * proj01 (x.2.1 p) ≤ αMax P := by
      nlinarith [P.hα_pos p.1, α_le_αMax P p.1, proj01_nonneg (x.2.1 p), proj01_le_one (x.2.1 p)]
    rw [hrew, abs_le]
    constructor <;> linarith [(hterm p).1, (hterm p).2, αMax_pos P, cardIdx_nonneg P]
  · change |clampedIf P π k x.2.1| ≤ P.r * cardIdx P + αMax P + cardIdx P + 1
    rw [abs_of_nonneg (clampedIf_nonneg P π k x.2.1)]
    linarith [clampedIf_le_cardIdx P π k x.2.1, mul_nonneg P.hr.le (cardIdx_nonneg P), αMax_pos P]

private lemma lipschitzWith_clampedField (P : GameParams) (π : EuclideanSpace ℝ (Idx P))
    (k : Fin P.N) : LipschitzWith (fieldLip P) (clampedField P π k) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  simp only [dist_eq_norm]
  have hIf_diff := abs_clampedIf_sub_state_le P π k x y
  have hbilin : ∀ p : Idx P,
      |P.r * extremeVec P p.2 k *
        (proj01 (x.1 p) * clampedIf P π k x.2.1 - proj01 (y.1 p) * clampedIf P π k y.2.1)| ≤
        2 * P.r * cardIdx P * ‖x - y‖ := fun p ↦ by
    have hsplit : proj01 (x.1 p) * clampedIf P π k x.2.1 -
        proj01 (y.1 p) * clampedIf P π k y.2.1 =
        (proj01 (x.1 p) - proj01 (y.1 p)) * clampedIf P π k x.2.1 +
          proj01 (y.1 p) * (clampedIf P π k x.2.1 - clampedIf P π k y.2.1) := by ring
    have hS : |proj01 (x.1 p) - proj01 (y.1 p)| ≤ ‖x - y‖ :=
      (abs_proj01_sub_le _ _).trans (abs_fst_le_norm (x - y) p)
    have ht1 : |(proj01 (x.1 p) - proj01 (y.1 p)) * clampedIf P π k x.2.1| ≤
        cardIdx P * ‖x - y‖ := by
      rw [abs_mul, abs_of_nonneg (clampedIf_nonneg P π k x.2.1)]
      nlinarith [clampedIf_le_cardIdx P π k x.2.1, abs_nonneg (proj01 (x.1 p) - proj01 (y.1 p)),
        norm_nonneg (x - y), clampedIf_nonneg P π k x.2.1]
    have ht2 : |proj01 (y.1 p) * (clampedIf P π k x.2.1 - clampedIf P π k y.2.1)| ≤
        cardIdx P * ‖x - y‖ := by
      rw [abs_mul, abs_of_nonneg (proj01_nonneg _)]
      nlinarith [proj01_le_one (y.1 p), abs_nonneg (clampedIf P π k x.2.1 - clampedIf P π k y.2.1)]
    have hsum : |proj01 (x.1 p) * clampedIf P π k x.2.1 -
        proj01 (y.1 p) * clampedIf P π k y.2.1| ≤ 2 * cardIdx P * ‖x - y‖ := by
      rw [hsplit]
      linarith [abs_add_le ((proj01 (x.1 p) - proj01 (y.1 p)) * clampedIf P π k x.2.1)
        (proj01 (y.1 p) * (clampedIf P π k x.2.1 - clampedIf P π k y.2.1))]
    have hrv : P.r * extremeVec P p.2 k ≤ P.r :=
      mul_le_of_le_one_right P.hr.le (extremeVec_le_one P p.2 k)
    rw [abs_mul, abs_of_nonneg (mul_nonneg P.hr.le (extremeVec_pos P p.2 k).le)]
    calc P.r * extremeVec P p.2 k *
          |proj01 (x.1 p) * clampedIf P π k x.2.1 - proj01 (y.1 p) * clampedIf P π k y.2.1|
        ≤ P.r * (2 * cardIdx P * ‖x - y‖) := mul_le_mul hrv hsum (abs_nonneg _) P.hr.le
      _ = 2 * P.r * cardIdx P * ‖x - y‖ := by ring
  have hpad1 : 0 ≤ αMax P * ‖x - y‖ := mul_nonneg (αMax_pos P).le (norm_nonneg _)
  have hpad2 : 0 ≤ cardIdx P * ‖x - y‖ := mul_nonneg (cardIdx_nonneg P) (norm_nonneg _)
  have hpad3 : 0 ≤ 2 * P.r * cardIdx P * ‖x - y‖ :=
    mul_nonneg (mul_nonneg (mul_nonneg zero_le_two P.hr.le) (cardIdx_nonneg P)) (norm_nonneg _)
  refine stateSpace_norm_le (mul_nonneg (fieldLip P).coe_nonneg (norm_nonneg _))
    (fun p ↦ ?_) (fun p ↦ ?_) ?_
  · change |-P.r * extremeVec P p.2 k * proj01 (x.1 p) * clampedIf P π k x.2.1 -
        -P.r * extremeVec P p.2 k * proj01 (y.1 p) * clampedIf P π k y.2.1| ≤
      (2 * P.r * cardIdx P + αMax P + cardIdx P + 1) * ‖x - y‖
    have hrew : -P.r * extremeVec P p.2 k * proj01 (x.1 p) * clampedIf P π k x.2.1 -
        -P.r * extremeVec P p.2 k * proj01 (y.1 p) * clampedIf P π k y.2.1 =
        -(P.r * extremeVec P p.2 k *
          (proj01 (x.1 p) * clampedIf P π k x.2.1 - proj01 (y.1 p) * clampedIf P π k y.2.1)) := by
      ring
    rw [hrew, abs_neg]
    linarith [hbilin p, norm_nonneg (x - y)]
  · change |(P.r * extremeVec P p.2 k * proj01 (x.1 p) * clampedIf P π k x.2.1 -
          P.α p.1 * proj01 (x.2.1 p)) -
        (P.r * extremeVec P p.2 k * proj01 (y.1 p) * clampedIf P π k y.2.1 -
          P.α p.1 * proj01 (y.2.1 p))| ≤
      (2 * P.r * cardIdx P + αMax P + cardIdx P + 1) * ‖x - y‖
    have hrew : (P.r * extremeVec P p.2 k * proj01 (x.1 p) * clampedIf P π k x.2.1 -
          P.α p.1 * proj01 (x.2.1 p)) -
        (P.r * extremeVec P p.2 k * proj01 (y.1 p) * clampedIf P π k y.2.1 -
          P.α p.1 * proj01 (y.2.1 p)) =
        (P.r * extremeVec P p.2 k *
          (proj01 (x.1 p) * clampedIf P π k x.2.1 - proj01 (y.1 p) * clampedIf P π k y.2.1)) -
        P.α p.1 * (proj01 (x.2.1 p) - proj01 (y.2.1 p)) := by ring
    have hI : |proj01 (x.2.1 p) - proj01 (y.2.1 p)| ≤ ‖x - y‖ :=
      (abs_proj01_sub_le _ _).trans (abs_snd_fst_le_norm (x - y) p)
    have ht2 : |P.α p.1 * (proj01 (x.2.1 p) - proj01 (y.2.1 p))| ≤ αMax P * ‖x - y‖ := by
      rw [abs_mul, abs_of_nonneg (P.hα_pos p.1).le]
      exact mul_le_mul (α_le_αMax P p.1) hI (abs_nonneg _) (αMax_pos P).le
    have htri := abs_sub (P.r * extremeVec P p.2 k *
        (proj01 (x.1 p) * clampedIf P π k x.2.1 - proj01 (y.1 p) * clampedIf P π k y.2.1))
      (P.α p.1 * (proj01 (x.2.1 p) - proj01 (y.2.1 p)))
    rw [hrew]
    linarith [hbilin p, norm_nonneg (x - y)]
  · change |clampedIf P π k x.2.1 - clampedIf P π k y.2.1| ≤
      (2 * P.r * cardIdx P + αMax P + cardIdx P + 1) * ‖x - y‖
    linarith [norm_nonneg (x - y)]

private noncomputable def paramLip (P : GameParams) : ℝ := (P.r + 1) * cardIdx P

private lemma paramLip_nonneg (P : GameParams) : 0 ≤ paramLip P :=
  mul_nonneg (by linarith [P.hr]) (cardIdx_nonneg P)

private lemma dist_clampedField_param_le (P : GameParams)
    (π₁ π₂ : EuclideanSpace ℝ (Idx P)) (k : Fin P.N) (x : StateSpace P) :
    dist (clampedField P π₁ k x) (clampedField P π₂ k x) ≤ paramLip P * dist π₁ π₂ := by
  simp only [dist_eq_norm]
  have hIf := abs_clampedIf_sub_param_le P π₁ π₂ k x.2.1
  have hpad : 0 ≤ P.r * cardIdx P * ‖π₁ - π₂‖ :=
    mul_nonneg (mul_nonneg P.hr.le (cardIdx_nonneg P)) (norm_nonneg _)
  have hterm : ∀ p : Idx P,
      |(P.r * extremeVec P p.2 k * proj01 (x.1 p)) *
        (clampedIf P π₁ k x.2.1 - clampedIf P π₂ k x.2.1)| ≤
        (P.r + 1) * cardIdx P * ‖π₁ - π₂‖ := fun p ↦ by
    have hc0 : 0 ≤ P.r * extremeVec P p.2 k * proj01 (x.1 p) :=
      mul_nonneg (mul_nonneg P.hr.le (extremeVec_pos P p.2 k).le) (proj01_nonneg _)
    have hc1 : P.r * extremeVec P p.2 k * proj01 (x.1 p) ≤ P.r := by
      have h1 : extremeVec P p.2 k * proj01 (x.1 p) ≤ 1 := by
        nlinarith [extremeVec_pos P p.2 k, extremeVec_le_one P p.2 k,
          proj01_nonneg (x.1 p), proj01_le_one (x.1 p)]
      calc P.r * extremeVec P p.2 k * proj01 (x.1 p)
          = P.r * (extremeVec P p.2 k * proj01 (x.1 p)) := mul_assoc _ _ _
        _ ≤ P.r := mul_le_of_le_one_right P.hr.le h1
    rw [abs_mul, abs_of_nonneg hc0]
    have hm := mul_le_mul hc1 hIf (abs_nonneg _) P.hr.le
    have hnn : 0 ≤ cardIdx P * ‖π₁ - π₂‖ := mul_nonneg (cardIdx_nonneg P) (norm_nonneg _)
    linarith [show P.r * (cardIdx P * ‖π₁ - π₂‖) = P.r * cardIdx P * ‖π₁ - π₂‖ by ring,
      show (P.r + 1) * cardIdx P * ‖π₁ - π₂‖ =
        P.r * cardIdx P * ‖π₁ - π₂‖ + cardIdx P * ‖π₁ - π₂‖ by ring]
  refine stateSpace_norm_le (mul_nonneg (paramLip_nonneg P) (norm_nonneg _))
    (fun p ↦ ?_) (fun p ↦ ?_) ?_
  · change |-P.r * extremeVec P p.2 k * proj01 (x.1 p) * clampedIf P π₁ k x.2.1 -
        -P.r * extremeVec P p.2 k * proj01 (x.1 p) * clampedIf P π₂ k x.2.1| ≤
      (P.r + 1) * cardIdx P * ‖π₁ - π₂‖
    have hrew : -P.r * extremeVec P p.2 k * proj01 (x.1 p) * clampedIf P π₁ k x.2.1 -
        -P.r * extremeVec P p.2 k * proj01 (x.1 p) * clampedIf P π₂ k x.2.1 =
        -((P.r * extremeVec P p.2 k * proj01 (x.1 p)) *
          (clampedIf P π₁ k x.2.1 - clampedIf P π₂ k x.2.1)) := by ring
    rw [hrew, abs_neg]; exact hterm p
  · change |(P.r * extremeVec P p.2 k * proj01 (x.1 p) * clampedIf P π₁ k x.2.1 -
          P.α p.1 * proj01 (x.2.1 p)) -
        (P.r * extremeVec P p.2 k * proj01 (x.1 p) * clampedIf P π₂ k x.2.1 -
          P.α p.1 * proj01 (x.2.1 p))| ≤
      (P.r + 1) * cardIdx P * ‖π₁ - π₂‖
    have hrew : (P.r * extremeVec P p.2 k * proj01 (x.1 p) * clampedIf P π₁ k x.2.1 -
          P.α p.1 * proj01 (x.2.1 p)) -
        (P.r * extremeVec P p.2 k * proj01 (x.1 p) * clampedIf P π₂ k x.2.1 -
          P.α p.1 * proj01 (x.2.1 p)) =
        (P.r * extremeVec P p.2 k * proj01 (x.1 p)) *
          (clampedIf P π₁ k x.2.1 - clampedIf P π₂ k x.2.1) := by ring
    rw [hrew]; exact hterm p
  · change |clampedIf P π₁ k x.2.1 - clampedIf P π₂ k x.2.1| ≤
      (P.r + 1) * cardIdx P * ‖π₁ - π₂‖
    linarith [show (P.r + 1) * cardIdx P * ‖π₁ - π₂‖ =
      P.r * cardIdx P * ‖π₁ - π₂‖ + cardIdx P * ‖π₁ - π₂‖ by ring]

private lemma isPicardLindelof_clampedField (P : GameParams)
    (π : EuclideanSpace ℝ (Idx P)) (k : Fin P.N) (x₀ : StateSpace P) :
    IsPicardLindelof (fun _ ↦ clampedField P π k)
      (⟨P.t k.castSucc, le_rfl, t_castSucc_le_succ P k⟩ : Icc (P.t k.castSucc) (P.t k.succ))
      x₀ (fieldBound P * ⟨P.dt k, (P.dt_pos k).le⟩) 0 (fieldBound P) (fieldLip P) := by
  refine IsPicardLindelof.of_time_independent
    (fun x _ ↦ norm_clampedField_le P π k x)
    (lipschitzWith_clampedField P π k).lipschitzOnWith ?_
  change (fieldBound P : ℝ) *
      max (P.t k.succ - P.t k.castSucc) (P.t k.castSucc - P.t k.castSucc) ≤
    (fieldBound P : ℝ) * P.dt k - 0
  rw [sub_zero, sub_self, ← P.dt_def, max_eq_left (P.dt_pos k).le]

private noncomputable def solveStep (P : GameParams) (π : EuclideanSpace ℝ (Idx P))
    (k : Fin P.N) (x₀ : StateSpace P) : ℝ → StateSpace P :=
  let hPL := isPicardLindelof_clampedField P π k x₀
  let hx : x₀ ∈ closedBall x₀ 0 := mem_closedBall_self le_rfl
  (ODE.FunSpace.exists_isFixedPt_next hPL hx).choose.compProj

private lemma continuous_solveStep (P : GameParams) (π : EuclideanSpace ℝ (Idx P))
    (k : Fin P.N) (x₀ : StateSpace P) : Continuous (solveStep P π k x₀) :=
  ODE.FunSpace.continuous_compProj _

private lemma solveStep_eq_picard (P : GameParams) (π : EuclideanSpace ℝ (Idx P))
    (k : Fin P.N) (x₀ : StateSpace P) {τ : ℝ}
    (hτ : τ ∈ Icc (P.t k.castSucc) (P.t k.succ)) :
    solveStep P π k x₀ τ =
      ODE.picard (fun _ ↦ clampedField P π k) (P.t k.castSucc) x₀ (solveStep P π k x₀) τ := by
  let hPL := isPicardLindelof_clampedField P π k x₀
  let hx : x₀ ∈ closedBall x₀ 0 := mem_closedBall_self le_rfl
  have hspec := (ODE.FunSpace.exists_isFixedPt_next hPL hx).choose_spec
  have hfix := (ODE.FunSpace.isFixedPt_next_iff hPL hx).mp hspec ⟨τ, hτ⟩
  unfold solveStep
  dsimp only
  rwa [ODE.FunSpace.compProj_of_mem hτ]

private lemma solveStep_init (P : GameParams) (π : EuclideanSpace ℝ (Idx P))
    (k : Fin P.N) (x₀ : StateSpace P) :
    solveStep P π k x₀ (P.t k.castSucc) = x₀ := by
  rw [solveStep_eq_picard P π k x₀ ⟨le_rfl, t_castSucc_le_succ P k⟩, ODE.picard_apply₀]

private lemma hasDerivWithinAt_solveStep_Icc (P : GameParams) (π : EuclideanSpace ℝ (Idx P))
    (k : Fin P.N) (x₀ : StateSpace P) {τ : ℝ}
    (hτ : τ ∈ Icc (P.t k.castSucc) (P.t k.succ)) :
    HasDerivWithinAt (solveStep P π k x₀) (clampedField P π k (solveStep P π k x₀ τ))
      (Icc (P.t k.castSucc) (P.t k.succ)) τ := by
  have hf_cont : ContinuousOn (Function.uncurry fun _ : ℝ ↦ clampedField P π k)
      (Icc (P.t k.castSucc) (P.t k.succ) ×ˢ (univ : Set (StateSpace P))) :=
    ((lipschitzWith_clampedField P π k).continuous.comp continuous_snd).continuousOn
  have hpic := ODE.hasDerivWithinAt_picard_Icc
    (⟨le_rfl, t_castSucc_le_succ P k⟩ : P.t k.castSucc ∈ Icc (P.t k.castSucc) (P.t k.succ))
    hf_cont (continuous_solveStep P π k x₀).continuousOn (fun _ _ ↦ trivial) x₀ hτ
  exact hpic.congr (fun s hs ↦ solveStep_eq_picard P π k x₀ hs)
    (solveStep_eq_picard P π k x₀ hτ)

private lemma hasDerivWithinAt_solveStep_Ici (P : GameParams) (π : EuclideanSpace ℝ (Idx P))
    (k : Fin P.N) (x₀ : StateSpace P) {τ : ℝ}
    (hτ : τ ∈ Ico (P.t k.castSucc) (P.t k.succ)) :
    HasDerivWithinAt (solveStep P π k x₀) (clampedField P π k (solveStep P π k x₀ τ))
      (Ici τ) τ := by
  refine (hasDerivWithinAt_solveStep_Icc P π k x₀ ⟨hτ.1, hτ.2.le⟩).mono_of_mem_nhdsWithin ?_
  rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
  exact ⟨Iio (P.t k.succ), Iio_mem_nhds hτ.2, fun s hs ↦ ⟨le_trans hτ.1 hs.2, hs.1.le⟩⟩

private noncomputable def initState (P : GameParams) : StateSpace P :=
  (fun p ↦ P.S0 p.1, fun p ↦ P.I0 p.1, 0)

private noncomputable def gridStateAux (P : GameParams) (π : EuclideanSpace ℝ (Idx P)) :
    (n : ℕ) → n ≤ P.N → StateSpace P
  | 0, _ => initState P
  | n + 1, hn =>
      let k : Fin P.N := ⟨n, hn⟩
      solveStep P π k (gridStateAux P π n (Nat.le_of_succ_le hn)) (P.t k.succ)

private noncomputable def gridState (P : GameParams) (π : EuclideanSpace ℝ (Idx P))
    (m : Fin (P.N + 1)) : StateSpace P :=
  gridStateAux P π m.val (Nat.le_of_lt_succ m.isLt)

private lemma gridState_zero (P : GameParams) (π : EuclideanSpace ℝ (Idx P)) :
    gridState P π 0 = initState P := rfl

private lemma gridState_succ (P : GameParams) (π : EuclideanSpace ℝ (Idx P)) (k : Fin P.N) :
    gridState P π k.succ = solveStep P π k (gridState P π k.castSucc) (P.t k.succ) := rfl

private noncomputable def stateTraj (P : GameParams) (π : EuclideanSpace ℝ (Idx P))
    (τ : ℝ) : StateSpace P :=
  if τ < 0 then initState P
  else if τ < P.T then
    let k := P.stepOfTime τ
    solveStep P π k (gridState P π k.castSucc) τ
  else
    gridState P π (Fin.last P.N)

private lemma stateTraj_eq_solveStep (P : GameParams) (π : EuclideanSpace ℝ (Idx P))
    (k : Fin P.N) {τ : ℝ} (hτ : τ ∈ Icc (P.t k.castSucc) (P.t k.succ)) :
    stateTraj P π τ = solveStep P π k (gridState P π k.castSucc) τ := by
  have h0_le : 0 ≤ P.t k.castSucc := by
    rw [← P.ht0]; exact P.ht_strictMono.monotone (Fin.zero_le _)
  have hnot_neg : ¬ τ < 0 := not_lt.mpr (le_trans h0_le hτ.1)
  unfold stateTraj
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot_neg]
  rcases eq_or_lt_of_le hτ.2 with rfl | hlt
  · rw [← gridState_succ]
    by_cases hk : k.val + 1 < P.N
    · let k' : Fin P.N := ⟨k.val + 1, hk⟩
      have hk'_cast : k'.castSucc = k.succ := Fin.ext rfl
      have hlt_T : P.t k.succ < P.T := by
        rw [← P.htN, ← hk'_cast]
        exact P.ht_strictMono (lt_of_lt_of_le Fin.castSucc_lt_succ (Fin.le_last k'.succ))
      have hmem' : P.t k.succ ∈ Ico (P.t k'.castSucc) (P.t k'.succ) := by
        rw [hk'_cast]
        exact ⟨le_rfl, P.ht_strictMono (by rw [← hk'_cast]; exact Fin.castSucc_lt_succ)⟩
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt_T h]
      dsimp only
      rw [P.stepOfTime_eq_of_mem_Ico k' hmem', ← hk'_cast, solveStep_init, hk'_cast]
    · have hlast : k.succ = Fin.last P.N := by
        apply Fin.ext; have := k.isLt; simp only [Fin.val_succ, Fin.val_last]; omega
      have heq_T : P.t k.succ = P.T := by rw [hlast, P.htN]
      rw [ite_eq_right_iff.mpr fun h ↦ by linarith, hlast]
  · have hlt_T : τ < P.T :=
      lt_of_lt_of_le hlt (by rw [← P.htN]; exact P.ht_strictMono.monotone (Fin.le_last _))
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt_T h]
    dsimp only
    rw [P.stepOfTime_eq_of_mem_Ico k ⟨hτ.1, hlt⟩]

private lemma stateTraj_zero (P : GameParams) (π : EuclideanSpace ℝ (Idx P)) :
    stateTraj P π 0 = initState P := by
  let k₀ : Fin P.N := ⟨0, P.hN⟩
  have hk₀_cast : k₀.castSucc = 0 := Fin.ext rfl
  have ht0 : (0 : ℝ) = P.t k₀.castSucc := by rw [hk₀_cast, P.ht0]
  have hmem : (0 : ℝ) ∈ Icc (P.t k₀.castSucc) (P.t k₀.succ) := by
    rw [← ht0]; exact ⟨le_rfl, by rw [ht0]; exact t_castSucc_le_succ P k₀⟩
  rw [stateTraj_eq_solveStep P π k₀ hmem, ht0, solveStep_init, hk₀_cast, gridState_zero]

private lemma Icc_zero_T_eq_iUnion (P : GameParams) :
    Icc (0 : ℝ) P.T = ⋃ k : Fin P.N, Icc (P.t k.castSucc) (P.t k.succ) := by
  ext τ
  simp only [mem_Icc, mem_iUnion]
  constructor
  · rintro ⟨h0, hT⟩
    rcases eq_or_lt_of_le hT with rfl | hlt
    · let kL : Fin P.N := ⟨P.N - 1, Nat.sub_lt P.hN Nat.one_pos⟩
      have hkL_succ : kL.succ = Fin.last P.N := by ext; simp [kL, Nat.sub_add_cancel P.hN]
      refine ⟨kL, ?_, by rw [hkL_succ, P.htN]⟩
      rw [← P.htN, ← hkL_succ]
      exact t_castSucc_le_succ P kL
    · obtain ⟨k, hk1, hk2⟩ := P.exists_mem_Ico_t ⟨h0, hlt⟩
      exact ⟨k, hk1, hk2.le⟩
  · rintro ⟨k, hk1, hk2⟩
    refine ⟨le_trans ?_ hk1, le_trans hk2 ?_⟩
    · rw [← P.ht0]; exact P.ht_strictMono.monotone (Fin.zero_le _)
    · rw [← P.htN]; exact P.ht_strictMono.monotone (Fin.le_last _)

private lemma continuousOn_stateTraj (P : GameParams) (π : EuclideanSpace ℝ (Idx P)) :
    ContinuousOn (stateTraj P π) (Icc 0 P.T) := by
  rw [continuousOn_iff_isClosed]
  intro U hU
  refine ⟨Icc 0 P.T ∩ stateTraj P π ⁻¹' U, ?_, by ext x; simp [and_comm]⟩
  rw [Icc_zero_T_eq_iUnion P, iUnion_inter]
  refine isClosed_iUnion_of_finite fun k ↦ ?_
  have hk_cont : ContinuousOn (stateTraj P π) (Icc (P.t k.castSucc) (P.t k.succ)) :=
    (continuous_solveStep P π k (gridState P π k.castSucc)).continuousOn.congr
      fun τ hτ ↦ stateTraj_eq_solveStep P π k hτ
  exact hk_cont.preimage_isClosed_of_isClosed isClosed_Icc hU

/-- Susceptible probability trajectory $S^{j, l}(\tau)$ at time $\tau$ for players of type $j$
following extreme action $v^l$ under strategy distribution $\pi$. -/
noncomputable def stateS (P : GameParams)
    (π : EuclideanSpace ℝ (Fin P.M × Fin (2 ^ P.N)))
    (τ : ℝ) (j : Fin P.M) (l : Fin (2 ^ P.N)) : ℝ :=
  (stateTraj P π τ).1 (j, l)

/-- Infected probability trajectory $I^{j, l}(\tau)$ at time $\tau$ for players of type $j$
following extreme action $v^l$ under strategy distribution $\pi$. -/
noncomputable def stateI (P : GameParams)
    (π : EuclideanSpace ℝ (Fin P.M × Fin (2 ^ P.N)))
    (τ : ℝ) (j : Fin P.M) (l : Fin (2 ^ P.N)) : ℝ :=
  (stateTraj P π τ).2.1 (j, l)

/-- Cumulative public-infection state $z(\tau) = \int_0^\tau I^f(s)\,ds$ at time $\tau$ under
strategy distribution $\pi$. -/
noncomputable def stateZ (P : GameParams)
    (π : EuclideanSpace ℝ (Fin P.M × Fin (2 ^ P.N))) (τ : ℝ) : ℝ :=
  (stateTraj P π τ).2.2

/-- Instantaneous public infection density $I^f(\tau) = \sum_{j, l} \pi_{j, l} I^{j, l}(\tau) v^l_k$
on the $k$-th decision interval. -/
noncomputable def instIfDist (P : GameParams)
    (π : EuclideanSpace ℝ (Fin P.M × Fin (2 ^ P.N))) (k : Fin P.N) (τ : ℝ) : ℝ :=
  ∑ j : Fin P.M, ∑ l : Fin (2 ^ P.N), π (j, l) * stateI P π τ j l * extremeVec P l k

/-- Definitional expansion of `instIfDist`. -/
lemma instIfDist_def (P : GameParams)
    (π : EuclideanSpace ℝ (Fin P.M × Fin (2 ^ P.N))) (k : Fin P.N) (τ : ℝ) :
    instIfDist P π k τ =
      ∑ j : Fin P.M, ∑ l : Fin (2 ^ P.N), π (j, l) * stateI P π τ j l * extremeVec P l k := by
  rfl

/-- Initial condition $S^{j, l}(0) = S^j(0)$ for every type $j$ and extreme action $l$. -/
@[simp]
lemma stateS_zero (P : GameParams) (π : EuclideanSpace ℝ (Fin P.M × Fin (2 ^ P.N)))
    (j : Fin P.M) (l : Fin (2 ^ P.N)) :
    stateS P π 0 j l = P.S0 j := by
  simp [stateS, stateTraj_zero, initState]

/-- Initial condition $I^{j, l}(0) = I^j(0)$ for every type $j$ and extreme action $l$. -/
@[simp]
lemma stateI_zero (P : GameParams) (π : EuclideanSpace ℝ (Fin P.M × Fin (2 ^ P.N)))
    (j : Fin P.M) (l : Fin (2 ^ P.N)) :
    stateI P π 0 j l = P.I0 j := by
  simp [stateI, stateTraj_zero, initState]

/-- Initial condition $z(0) = 0$ for the cumulative public infection state. -/
@[simp]
lemma stateZ_zero (P : GameParams) (π : EuclideanSpace ℝ (Fin P.M × Fin (2 ^ P.N))) :
    stateZ P π 0 = 0 := by
  simp [stateZ, stateTraj_zero, initState]

/-- Continuity of $\tau \mapsto S^{j, l}(\tau)$ on $[0, T]$. -/
lemma continuousOn_stateS (P : GameParams)
    (π : EuclideanSpace ℝ (Fin P.M × Fin (2 ^ P.N))) (j : Fin P.M) (l : Fin (2 ^ P.N)) :
    ContinuousOn (fun τ ↦ stateS P π τ j l) (Icc 0 P.T) :=
  ((continuous_apply (j, l)).comp continuous_fst).comp_continuousOn (continuousOn_stateTraj P π)

/-- Continuity of $\tau \mapsto I^{j, l}(\tau)$ on $[0, T]$. -/
lemma continuousOn_stateI (P : GameParams)
    (π : EuclideanSpace ℝ (Fin P.M × Fin (2 ^ P.N))) (j : Fin P.M) (l : Fin (2 ^ P.N)) :
    ContinuousOn (fun τ ↦ stateI P π τ j l) (Icc 0 P.T) :=
  ((continuous_apply (j, l)).comp (continuous_fst.comp continuous_snd)).comp_continuousOn
    (continuousOn_stateTraj P π)

/-- Continuity of $\tau \mapsto z(\tau)$ on $[0, T]$. -/
lemma continuousOn_stateZ (P : GameParams)
    (π : EuclideanSpace ℝ (Fin P.M × Fin (2 ^ P.N))) :
    ContinuousOn (stateZ P π) (Icc 0 P.T) :=
  (continuous_snd.comp continuous_snd).comp_continuousOn (continuousOn_stateTraj P π)

private lemma nonneg_of_right_deriv_nonneg_on_nonpos {a b : ℝ} {g g' : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Icc a b)) (hga : 0 ≤ g a)
    (hg' : ∀ τ ∈ Ico a b, HasDerivWithinAt g (g' τ) (Ici τ) τ)
    (hsign : ∀ τ ∈ Ico a b, g τ ≤ 0 → 0 ≤ g' τ) :
    ∀ τ ∈ Icc a b, 0 ≤ g τ := by
  intro t₁ ht₁
  by_contra hlt
  push Not at hlt
  let A : Set ℝ := Icc a t₁ ∩ g ⁻¹' Ici 0
  have ha_mem : a ∈ A := ⟨⟨le_rfl, ht₁.1⟩, hga⟩
  have hA_bdd : BddAbove A := ⟨t₁, fun s hs ↦ hs.1.2⟩
  have hA_closed : IsClosed A :=
    (hg_cont.mono (Icc_subset_Icc_right ht₁.2)).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Ici
  let tStar := sSup A
  have htStar_mem : tStar ∈ A := hA_closed.csSup_mem ⟨a, ha_mem⟩ hA_bdd
  have htStar_lt : tStar < t₁ := by
    rcases eq_or_lt_of_le htStar_mem.1.2 with heq | hstrict
    · exfalso; have : 0 ≤ g t₁ := heq ▸ htStar_mem.2; linarith
    · exact hstrict
  have hneg_Ioo : ∀ s ∈ Ioo tStar t₁, g s ≤ 0 := fun s hs ↦ by
    have hnot : s ∉ A := notMem_of_csSup_lt hs.1 hA_bdd
    by_contra hpos; push Not at hpos
    exact hnot ⟨⟨le_trans htStar_mem.1.1 hs.1.le, hs.2.le⟩, hpos.le⟩
  have hg_sub' : ContinuousOn g (Icc tStar t₁) :=
    hg_cont.mono (Icc_subset_Icc htStar_mem.1.1 ht₁.2)
  have hS_closed : IsClosed (Icc tStar t₁ ∩ g ⁻¹' Iic 0) :=
    hg_sub'.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hclos : Icc tStar t₁ ⊆ Icc tStar t₁ ∩ g ⁻¹' Iic 0 := by
    calc Icc tStar t₁
        = closure (Ioo tStar t₁) := (closure_Ioo htStar_lt.ne).symm
      _ ⊆ Icc tStar t₁ ∩ g ⁻¹' Iic 0 :=
          hS_closed.closure_subset_iff.mpr fun s (hs : s ∈ Ioo tStar t₁) ↦
            ⟨⟨hs.1.le, hs.2.le⟩, hneg_Ioo s hs⟩
  have hg_tStar_le : g tStar ≤ 0 := (hclos ⟨le_rfl, htStar_lt.le⟩).2
  have hgron := le_gronwallBound_of_liminf_deriv_right_le
    (f := fun s ↦ -g s) (f' := fun s ↦ -g' s) (δ := 0) (K := 0) (ε := 0)
    (a := tStar) (b := t₁) hg_sub'.neg
    (fun s hs _r hr ↦ ((hg' s ⟨le_trans htStar_mem.1.1 hs.1,
      lt_of_lt_of_le hs.2 ht₁.2⟩).neg).liminf_right_slope_le hr)
    (by have : 0 ≤ g tStar := htStar_mem.2; linarith)
    (fun s hs ↦ by
      have := hsign s ⟨le_trans htStar_mem.1.1 hs.1, lt_of_lt_of_le hs.2 ht₁.2⟩
        (hclos ⟨hs.1, hs.2.le⟩).2
      linarith)
    t₁ ⟨htStar_lt.le, le_rfl⟩
  simp only [gronwallBound_K0, zero_mul, add_zero] at hgron
  linarith

private def InBoxState {P : GameParams} (x : StateSpace P) : Prop :=
  ∀ p : Idx P, 0 ≤ x.1 p ∧ 0 ≤ x.2.1 p ∧ x.1 p + x.2.1 p ≤ 1

private lemma inBoxState_initState (P : GameParams) : InBoxState (initState P) :=
  fun p ↦ ⟨(P.hS0_pos p.1).le, P.hI0_nonneg p.1, P.hSI0_le p.1⟩

private def projS_clm (P : GameParams) (p : Idx P) : StateSpace P →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj p).comp (ContinuousLinearMap.fst ℝ (Idx P → ℝ) ((Idx P → ℝ) × ℝ))

private def projI_clm (P : GameParams) (p : Idx P) : StateSpace P →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj p).comp
    ((ContinuousLinearMap.fst ℝ (Idx P → ℝ) ℝ).comp
      (ContinuousLinearMap.snd ℝ (Idx P → ℝ) ((Idx P → ℝ) × ℝ)))

private def projZ_clm (P : GameParams) : StateSpace P →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ (Idx P → ℝ) ℝ).comp
    (ContinuousLinearMap.snd ℝ (Idx P → ℝ) ((Idx P → ℝ) × ℝ))

private lemma inBoxState_solveStep (P : GameParams) (π : EuclideanSpace ℝ (Idx P))
    (k : Fin P.N) {x₀ : StateSpace P} (hx₀ : InBoxState x₀) {τ : ℝ}
    (hτ : τ ∈ Icc (P.t k.castSucc) (P.t k.succ)) :
    InBoxState (solveStep P π k x₀ τ) := by
  intro p
  let α := solveStep P π k x₀
  have hα_cont : Continuous α := continuous_solveStep P π k x₀
  have hS_deriv : ∀ s ∈ Ico (P.t k.castSucc) (P.t k.succ),
      HasDerivWithinAt (fun t ↦ (α t).1 p)
        (-P.r * extremeVec P p.2 k * proj01 ((α s).1 p) * clampedIf P π k (α s).2.1)
        (Ici s) s := fun s hs ↦
    (projS_clm P p).hasFDerivAt.comp_hasDerivWithinAt s
      (hasDerivWithinAt_solveStep_Ici P π k x₀ hs)
  have hI_deriv : ∀ s ∈ Ico (P.t k.castSucc) (P.t k.succ),
      HasDerivWithinAt (fun t ↦ (α t).2.1 p)
        (P.r * extremeVec P p.2 k * proj01 ((α s).1 p) * clampedIf P π k (α s).2.1 -
          P.α p.1 * proj01 ((α s).2.1 p))
        (Ici s) s := fun s hs ↦
    (projI_clm P p).hasFDerivAt.comp_hasDerivWithinAt s
      (hasDerivWithinAt_solveStep_Ici P π k x₀ hs)
  have hinit : α (P.t k.castSucc) = x₀ := solveStep_init P π k x₀
  have hS_cont : Continuous (fun t ↦ (α t).1 p) := (projS_clm P p).continuous.comp hα_cont
  have hI_cont : Continuous (fun t ↦ (α t).2.1 p) := (projI_clm P p).continuous.comp hα_cont
  refine ⟨?_, ?_, ?_⟩
  · refine nonneg_of_right_deriv_nonneg_on_nonpos hS_cont.continuousOn
      (by rw [hinit]; exact (hx₀ p).1) hS_deriv (fun s _ hle ↦ ?_) τ hτ
    rw [proj01_of_nonpos hle]; simp
  · refine nonneg_of_right_deriv_nonneg_on_nonpos hI_cont.continuousOn
      (by rw [hinit]; exact (hx₀ p).2.1) hI_deriv (fun s _ hle ↦ ?_) τ hτ
    rw [proj01_of_nonpos hle, mul_zero, sub_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg P.hr.le (extremeVec_pos P p.2 k).le)
      (proj01_nonneg _)) (clampedIf_nonneg P π k _)
  · have hgron := le_gronwallBound_of_liminf_deriv_right_le
      (f := fun t ↦ (α t).1 p + (α t).2.1 p)
      (f' := fun t ↦ -P.α p.1 * proj01 ((α t).2.1 p))
      (δ := 1) (K := 0) (ε := 0) (a := P.t k.castSucc) (b := P.t k.succ)
      (hS_cont.add hI_cont).continuousOn
      (fun s hs _r hr ↦ by
        have hd := (hS_deriv s hs).add (hI_deriv s hs)
        have hrew : -P.r * extremeVec P p.2 k * proj01 ((α s).1 p) *
              clampedIf P π k (α s).2.1 +
            (P.r * extremeVec P p.2 k * proj01 ((α s).1 p) * clampedIf P π k (α s).2.1 -
              P.α p.1 * proj01 ((α s).2.1 p)) =
            -P.α p.1 * proj01 ((α s).2.1 p) := by ring
        rw [hrew] at hd; exact hd.liminf_right_slope_le hr)
      (by rw [hinit]; exact (hx₀ p).2.2)
      (fun s _ ↦ by nlinarith [P.hα_pos p.1, proj01_nonneg ((α s).2.1 p)]) τ hτ
    simpa [gronwallBound_K0] using hgron

private lemma inBoxState_gridState (P : GameParams) (π : EuclideanSpace ℝ (Idx P)) :
    ∀ m : Fin (P.N + 1), InBoxState (gridState P π m) := by
  have haux : ∀ (n : ℕ) (hn : n ≤ P.N), InBoxState (gridStateAux P π n hn) := by
    intro n; induction n with
    | zero => intro _; exact inBoxState_initState P
    | succ n ih =>
        intro hn
        exact inBoxState_solveStep P π ⟨n, hn⟩ (ih (Nat.le_of_succ_le hn))
          ⟨t_castSucc_le_succ P ⟨n, hn⟩, le_rfl⟩
  exact fun m ↦ haux m.val (Nat.le_of_lt_succ m.isLt)

private lemma inBoxState_stateTraj (P : GameParams) (π : EuclideanSpace ℝ (Idx P))
    {τ : ℝ} (hτ : τ ∈ Icc 0 P.T) : InBoxState (stateTraj P π τ) := by
  rw [Icc_zero_T_eq_iUnion P, mem_iUnion] at hτ
  obtain ⟨k, hk⟩ := hτ
  rw [stateTraj_eq_solveStep P π k hk]
  exact inBoxState_solveStep P π k (inBoxState_gridState P π k.castSucc) hk

/-- Non-negativity $0 \le S^{j, l}(\tau)$ for all $\tau \in [0, T]$ and $\pi \in \Pi$. -/
theorem stateS_nonneg (P : GameParams) {π : EuclideanSpace ℝ (Fin P.M × Fin (2 ^ P.N))}
    (_hπ : π ∈ DistSet P) {τ : ℝ} (hτ : τ ∈ Icc 0 P.T)
    (j : Fin P.M) (l : Fin (2 ^ P.N)) :
    0 ≤ stateS P π τ j l :=
  (inBoxState_stateTraj P π hτ (j, l)).1

/-- Non-negativity $0 \le I^{j, l}(\tau)$ for all $\tau \in [0, T]$ and $\pi \in \Pi$. -/
theorem stateI_nonneg (P : GameParams) {π : EuclideanSpace ℝ (Fin P.M × Fin (2 ^ P.N))}
    (_hπ : π ∈ DistSet P) {τ : ℝ} (hτ : τ ∈ Icc 0 P.T)
    (j : Fin P.M) (l : Fin (2 ^ P.N)) :
    0 ≤ stateI P π τ j l :=
  (inBoxState_stateTraj P π hτ (j, l)).2.1

/-- Compartment sum invariance $S^{j, l}(\tau) + I^{j, l}(\tau) \le 1$ for all $\tau \in [0, T]$
and $\pi \in \Pi$. -/
theorem stateS_add_stateI_le_one (P : GameParams)
    {π : EuclideanSpace ℝ (Fin P.M × Fin (2 ^ P.N))} (_hπ : π ∈ DistSet P)
    {τ : ℝ} (hτ : τ ∈ Icc 0 P.T) (j : Fin P.M) (l : Fin (2 ^ P.N)) :
    stateS P π τ j l + stateI P π τ j l ≤ 1 :=
  (inBoxState_stateTraj P π hτ (j, l)).2.2

/-- Upper bound $S^{j, l}(\tau) \le 1$ for all $\tau \in [0, T]$ and $\pi \in \Pi$. -/
lemma stateS_le_one (P : GameParams) {π : EuclideanSpace ℝ (Fin P.M × Fin (2 ^ P.N))}
    (hπ : π ∈ DistSet P) {τ : ℝ} (hτ : τ ∈ Icc 0 P.T)
    (j : Fin P.M) (l : Fin (2 ^ P.N)) :
    stateS P π τ j l ≤ 1 :=
  by linarith [stateI_nonneg P hπ hτ j l, stateS_add_stateI_le_one P hπ hτ j l]

/-- Upper bound $I^{j, l}(\tau) \le 1$ for all $\tau \in [0, T]$ and $\pi \in \Pi$. -/
lemma stateI_le_one (P : GameParams) {π : EuclideanSpace ℝ (Fin P.M × Fin (2 ^ P.N))}
    (hπ : π ∈ DistSet P) {τ : ℝ} (hτ : τ ∈ Icc 0 P.T)
    (j : Fin P.M) (l : Fin (2 ^ P.N)) :
    stateI P π τ j l ≤ 1 :=
  by linarith [stateS_nonneg P hπ hτ j l, stateS_add_stateI_le_one P hπ hτ j l]

private lemma mem_Icc_zero_T_of_step (P : GameParams) (k : Fin P.N) {τ : ℝ}
    (hτ : τ ∈ Icc (P.t k.castSucc) (P.t k.succ)) : τ ∈ Icc 0 P.T := by
  rw [Icc_zero_T_eq_iUnion P, mem_iUnion]; exact ⟨k, hτ⟩

private lemma clampedIf_eq_instIfDist (P : GameParams)
    {π : EuclideanSpace ℝ (Fin P.M × Fin (2 ^ P.N))} (hπ : π ∈ DistSet P)
    (k : Fin P.N) {τ : ℝ} (hτ : τ ∈ Icc (P.t k.castSucc) (P.t k.succ)) :
    clampedIf P π k (stateTraj P π τ).2.1 = instIfDist P π k τ := by
  have hτ0T := mem_Icc_zero_T_of_step P k hτ
  unfold clampedIf instIfDist
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  change proj01 (π (j, l)) * proj01 (stateI P π τ j l) * extremeVec P l k = _
  rw [proj01_eq_self (hπ.1 j l) (apply_le_one_of_mem_distSet hπ j l),
    proj01_eq_self (stateI_nonneg P hπ hτ0T j l) (stateI_le_one P hπ hτ0T j l)]

private lemma clampedField_eq_exact_of_mem_distSet (P : GameParams)
    {π : EuclideanSpace ℝ (Fin P.M × Fin (2 ^ P.N))} (hπ : π ∈ DistSet P)
    (k : Fin P.N) {τ : ℝ} (hτ : τ ∈ Icc (P.t k.castSucc) (P.t k.succ)) :
    clampedField P π k (stateTraj P π τ) =
      (fun p ↦ -P.r * extremeVec P p.2 k * stateS P π τ p.1 p.2 * instIfDist P π k τ,
       fun p ↦ P.r * extremeVec P p.2 k * stateS P π τ p.1 p.2 * instIfDist P π k τ -
         P.α p.1 * stateI P π τ p.1 p.2,
       instIfDist P π k τ) := by
  have hτ0T := mem_Icc_zero_T_of_step P k hτ
  have hS : ∀ p : Idx P, proj01 ((stateTraj P π τ).1 p) = stateS P π τ p.1 p.2 := fun p ↦
    proj01_eq_self (stateS_nonneg P hπ hτ0T p.1 p.2) (stateS_le_one P hπ hτ0T p.1 p.2)
  have hI : ∀ p : Idx P, proj01 ((stateTraj P π τ).2.1 p) = stateI P π τ p.1 p.2 := fun p ↦
    proj01_eq_self (stateI_nonneg P hπ hτ0T p.1 p.2) (stateI_le_one P hπ hτ0T p.1 p.2)
  ext p <;> simp only [clampedField, clampedIf_eq_instIfDist P hπ k hτ, hS, hI]

private lemma hasDerivWithinAt_proj_stateTraj (P : GameParams)
    (π : EuclideanSpace ℝ (Fin P.M × Fin (2 ^ P.N))) (k : Fin P.N)
    (L : StateSpace P →L[ℝ] ℝ) {τ : ℝ} (hτ : τ ∈ Icc (P.t k.castSucc) (P.t k.succ)) :
    HasDerivWithinAt (fun s ↦ L (stateTraj P π s))
      (L (clampedField P π k (stateTraj P π τ)))
      (Icc (P.t k.castSucc) (P.t k.succ)) τ := by
  have hd := (L.hasFDerivAt.comp_hasDerivWithinAt τ
    (hasDerivWithinAt_solveStep_Icc P π k (gridState P π k.castSucc) hτ)).congr
    (fun s hs ↦ congrArg L (stateTraj_eq_solveStep P π k hs))
    (congrArg L (stateTraj_eq_solveStep P π k hτ))
  rwa [← stateTraj_eq_solveStep P π k hτ] at hd

/-- Exact differential equation $\dot{S}^{j, l}(\tau) = -r v^l_k S^{j, l}(\tau) I^f(\tau)$ on
$[t_k, t_{k+1}]$ for every $\pi \in \Pi$. -/
theorem hasDerivWithinAt_stateS (P : GameParams)
    {π : EuclideanSpace ℝ (Fin P.M × Fin (2 ^ P.N))} (hπ : π ∈ DistSet P)
    (k : Fin P.N) (j : Fin P.M) (l : Fin (2 ^ P.N)) {τ : ℝ}
    (hτ : τ ∈ Icc (P.t k.castSucc) (P.t k.succ)) :
    HasDerivWithinAt (fun s ↦ stateS P π s j l)
      (-P.r * extremeVec P l k * stateS P π τ j l * instIfDist P π k τ)
      (Icc (P.t k.castSucc) (P.t k.succ)) τ := by
  have hd := hasDerivWithinAt_proj_stateTraj P π k (projS_clm P (j, l)) hτ
  rwa [clampedField_eq_exact_of_mem_distSet P hπ k hτ] at hd

/-- Exact differential equation $\dot{I}^{j, l}(\tau) = r v^l_k S^{j, l}(\tau) I^f(\tau) -
\alpha_j I^{j, l}(\tau)$ on $[t_k, t_{k+1}]$ for every $\pi \in \Pi$. -/
theorem hasDerivWithinAt_stateI (P : GameParams)
    {π : EuclideanSpace ℝ (Fin P.M × Fin (2 ^ P.N))} (hπ : π ∈ DistSet P)
    (k : Fin P.N) (j : Fin P.M) (l : Fin (2 ^ P.N)) {τ : ℝ}
    (hτ : τ ∈ Icc (P.t k.castSucc) (P.t k.succ)) :
    HasDerivWithinAt (fun s ↦ stateI P π s j l)
      (P.r * extremeVec P l k * stateS P π τ j l * instIfDist P π k τ -
        P.α j * stateI P π τ j l)
      (Icc (P.t k.castSucc) (P.t k.succ)) τ := by
  have hd := hasDerivWithinAt_proj_stateTraj P π k (projI_clm P (j, l)) hτ
  rwa [clampedField_eq_exact_of_mem_distSet P hπ k hτ] at hd

/-- Exact differential equation $\dot{z}(\tau) = I^f(\tau)$ on $[t_k, t_{k+1}]$ for every
$\pi \in \Pi$. -/
theorem hasDerivWithinAt_stateZ (P : GameParams)
    {π : EuclideanSpace ℝ (Fin P.M × Fin (2 ^ P.N))} (hπ : π ∈ DistSet P)
    (k : Fin P.N) {τ : ℝ} (hτ : τ ∈ Icc (P.t k.castSucc) (P.t k.succ)) :
    HasDerivWithinAt (stateZ P π) (instIfDist P π k τ)
      (Icc (P.t k.castSucc) (P.t k.succ)) τ := by
  have hd := hasDerivWithinAt_proj_stateTraj P π k (projZ_clm P) hτ
  rwa [clampedField_eq_exact_of_mem_distSet P hπ k hτ] at hd

/-- Stepwise integrated public infection density $I^f_k(\pi) = z(t_{k+1}) - z(t_k)$ under
distribution $\pi$. -/
noncomputable def IfStepDist (P : GameParams)
    (π : EuclideanSpace ℝ (Fin P.M × Fin (2 ^ P.N))) (k : Fin P.N) : ℝ :=
  stateZ P π (P.t k.succ) - stateZ P π (P.t k.castSucc)

/-- Definitional expansion of `IfStepDist`. -/
lemma IfStepDist_def (P : GameParams)
    (π : EuclideanSpace ℝ (Fin P.M × Fin (2 ^ P.N))) (k : Fin P.N) :
    IfStepDist P π k = stateZ P π (P.t k.succ) - stateZ P π (P.t k.castSucc) := by
  rfl

/-- Integral representation $I^f_k(\pi) = \int_{t_k}^{t_{k+1}} I^f(\tau)\,d\tau$ for every
$\pi \in \Pi$. -/
theorem IfStepDist_eq_integral (P : GameParams)
    {π : EuclideanSpace ℝ (Fin P.M × Fin (2 ^ P.N))} (hπ : π ∈ DistSet P) (k : Fin P.N) :
    IfStepDist P π k = ∫ τ in P.t k.castSucc..P.t k.succ, instIfDist P π k τ := by
  have hleft : P.t k.castSucc ∈ Icc (P.t k.castSucc) (P.t k.succ) :=
    ⟨le_rfl, t_castSucc_le_succ P k⟩
  have hright : P.t k.succ ∈ Icc (P.t k.castSucc) (P.t k.succ) :=
    ⟨t_castSucc_le_succ P k, le_rfl⟩
  have hz_left : stateZ P π (P.t k.castSucc) = projZ_clm P (gridState P π k.castSucc) := by
    change projZ_clm P (stateTraj P π (P.t k.castSucc)) = _
    rw [stateTraj_eq_solveStep P π k hleft, solveStep_init]
  have hz_right : stateZ P π (P.t k.succ) =
      projZ_clm P (gridState P π k.castSucc) +
        ∫ τ in P.t k.castSucc..P.t k.succ,
          projZ_clm P (clampedField P π k
            (solveStep P π k (gridState P π k.castSucc) τ)) := by
    change projZ_clm P (stateTraj P π (P.t k.succ)) = _
    rw [stateTraj_eq_solveStep P π k hright, solveStep_eq_picard P π k _ hright,
      ODE.picard_apply, map_add]
    congr 1
    have hcont : Continuous (fun τ ↦
        clampedField P π k (solveStep P π k (gridState P π k.castSucc) τ)) :=
      (lipschitzWith_clampedField P π k).continuous.comp (continuous_solveStep P π k _)
    exact ((projZ_clm P).intervalIntegral_comp_comm (hcont.intervalIntegrable _ _)).symm
  rw [IfStepDist_def, hz_right, hz_left, add_sub_cancel_left]
  refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
  rw [Set.uIcc_of_le (t_castSucc_le_succ P k)] at hτ
  rw [← stateTraj_eq_solveStep P π k hτ, clampedField_eq_exact_of_mem_distSet P hπ k hτ]; rfl

private lemma continuousOn_instIfDist (P : GameParams)
    (π : EuclideanSpace ℝ (Fin P.M × Fin (2 ^ P.N))) (k : Fin P.N) :
    ContinuousOn (instIfDist P π k) (Icc (P.t k.castSucc) (P.t k.succ)) :=
  continuousOn_sum_finset fun j _ ↦ continuousOn_sum_finset fun l _ ↦
    (continuousOn_const.mul ((continuousOn_stateI P π j l).mono
      fun _ h ↦ mem_Icc_zero_T_of_step P k h)).mul continuousOn_const

private lemma instIfDist_nonneg (P : GameParams)
    {π : EuclideanSpace ℝ (Fin P.M × Fin (2 ^ P.N))} (hπ : π ∈ DistSet P)
    (k : Fin P.N) {τ : ℝ} (hτ : τ ∈ Icc (P.t k.castSucc) (P.t k.succ)) :
    0 ≤ instIfDist P π k τ :=
  Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun l _ ↦
    mul_nonneg (mul_nonneg (hπ.1 j l)
      (stateI_nonneg P hπ (mem_Icc_zero_T_of_step P k hτ) j l)) (extremeVec_pos P l k).le

/-- Non-negativity $I^f_k(\pi) \ge 0$ for every $\pi \in \Pi$ and interval $k$. -/
theorem IfStepDist_nonneg (P : GameParams)
    {π : EuclideanSpace ℝ (Fin P.M × Fin (2 ^ P.N))} (hπ : π ∈ DistSet P) (k : Fin P.N) :
    0 ≤ IfStepDist P π k := by
  rw [IfStepDist_eq_integral P hπ k]
  exact intervalIntegral.integral_nonneg (t_castSucc_le_succ P k) fun _ hτ ↦
    instIfDist_nonneg P hπ k hτ

private lemma exp_mul_stateI_step_ge (P : GameParams)
    {π : EuclideanSpace ℝ (Fin P.M × Fin (2 ^ P.N))} (hπ : π ∈ DistSet P)
    (k : Fin P.N) (j : Fin P.M) (l : Fin (2 ^ P.N)) {τ : ℝ}
    (hτ : τ ∈ Icc (P.t k.castSucc) (P.t k.succ)) :
    Real.exp (-P.α j * (τ - P.t k.castSucc)) * stateI P π (P.t k.castSucc) j l ≤
      stateI P π τ j l := by
  let φ : ℝ → ℝ := fun s ↦ Real.exp (P.α j * (s - P.t k.castSucc)) * stateI P π s j l
  let φ' : ℝ → ℝ := fun s ↦
    Real.exp (P.α j * (s - P.t k.castSucc)) *
      (P.r * extremeVec P l k * stateS P π s j l * instIfDist P π k s)
  have hφ_cont : ContinuousOn φ (Icc (P.t k.castSucc) (P.t k.succ)) :=
    (Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const)))
      |>.continuousOn.mul ((continuousOn_stateI P π j l).mono
        fun _ h ↦ mem_Icc_zero_T_of_step P k h)
  have hφ_deriv : ∀ s ∈ Ico (P.t k.castSucc) (P.t k.succ),
      HasDerivWithinAt φ (φ' s) (Ici s) s := fun s hs ↦ by
    have hexp : HasDerivWithinAt (fun u ↦ Real.exp (P.α j * (u - P.t k.castSucc)))
        (Real.exp (P.α j * (s - P.t k.castSucc)) * P.α j) (Ici s) s :=
      (((hasDerivAt_id s).sub_const (P.t k.castSucc)).const_mul (P.α j) |>.congr_deriv
        (mul_one _)).exp.hasDerivWithinAt
    have hI_Ici : HasDerivWithinAt (fun u ↦ stateI P π u j l)
        (P.r * extremeVec P l k * stateS P π s j l * instIfDist P π k s -
          P.α j * stateI P π s j l) (Ici s) s := by
      refine (hasDerivWithinAt_stateI P hπ k j l ⟨hs.1, hs.2.le⟩).mono_of_mem_nhdsWithin ?_
      rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
      exact ⟨Iio (P.t k.succ), Iio_mem_nhds hs.2, fun u hu ↦ ⟨le_trans hs.1 hu.2, hu.1.le⟩⟩
    convert hexp.mul hI_Ici using 1
    dsimp only [φ']; ring
  have hgron := le_gronwallBound_of_liminf_deriv_right_le
    (f := fun s ↦ -φ s) (f' := fun s ↦ -φ' s) (δ := -φ (P.t k.castSucc))
    (K := 0) (ε := 0) (a := P.t k.castSucc) (b := P.t k.succ) hφ_cont.neg
    (fun s hs _r hr ↦ ((hφ_deriv s hs).neg).liminf_right_slope_le hr) le_rfl
    (fun s hs ↦ by
      have hs0T := mem_Icc_zero_T_of_step P k ⟨hs.1, hs.2.le⟩
      have hnn : 0 ≤ φ' s := mul_nonneg (Real.exp_pos _).le
        (mul_nonneg (mul_nonneg (mul_nonneg P.hr.le (extremeVec_pos P l k).le)
          (stateS_nonneg P hπ hs0T j l)) (instIfDist_nonneg P hπ k ⟨hs.1, hs.2.le⟩))
      linarith)
    τ hτ
  have hφ_ge : stateI P π (P.t k.castSucc) j l ≤
      Real.exp (P.α j * (τ - P.t k.castSucc)) * stateI P π τ j l := by
    simp only [gronwallBound_K0, zero_mul, add_zero, φ, sub_self, mul_zero,
      Real.exp_zero, one_mul] at hgron
    linarith
  calc Real.exp (-P.α j * (τ - P.t k.castSucc)) * stateI P π (P.t k.castSucc) j l
      ≤ Real.exp (-P.α j * (τ - P.t k.castSucc)) *
          (Real.exp (P.α j * (τ - P.t k.castSucc)) * stateI P π τ j l) :=
        mul_le_mul_of_nonneg_left hφ_ge (Real.exp_pos _).le
    _ = stateI P π τ j l := by
        rw [← mul_assoc, ← Real.exp_add]
        have hadd : -P.α j * (τ - P.t k.castSucc) + P.α j * (τ - P.t k.castSucc) = 0 := by ring
        rw [hadd, Real.exp_zero, one_mul]

private lemma stateI_ge_exp_mul_I0 (P : GameParams)
    {π : EuclideanSpace ℝ (Fin P.M × Fin (2 ^ P.N))} (hπ : π ∈ DistSet P)
    (j : Fin P.M) (l : Fin (2 ^ P.N)) {τ : ℝ} (hτ : τ ∈ Icc 0 P.T) :
    Real.exp (-P.α j * τ) * P.I0 j ≤ stateI P π τ j l := by
  have hgrid : ∀ (n : ℕ) (hn : n ≤ P.N),
      Real.exp (-P.α j * P.t ⟨n, Nat.lt_succ_of_le hn⟩) * P.I0 j ≤
        stateI P π (P.t ⟨n, Nat.lt_succ_of_le hn⟩) j l := by
    intro n; induction n with
    | zero =>
        intro _
        have ht0 : P.t ⟨0, Nat.lt_succ_of_le (Nat.zero_le P.N)⟩ = 0 := P.ht0
        rw [ht0, mul_zero, Real.exp_zero, one_mul, stateI_zero]
    | succ n ih =>
        intro hn
        let k : Fin P.N := ⟨n, hn⟩
        have hstep := exp_mul_stateI_step_ge P hπ k j l ⟨t_castSucc_le_succ P k, le_rfl⟩
        have hprev : Real.exp (-P.α j * P.t k.castSucc) * P.I0 j ≤
            stateI P π (P.t k.castSucc) j l := ih (Nat.le_of_succ_le hn)
        calc Real.exp (-P.α j * P.t k.succ) * P.I0 j
            = Real.exp (-P.α j * (P.t k.succ - P.t k.castSucc)) *
                (Real.exp (-P.α j * P.t k.castSucc) * P.I0 j) := by
              rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
          _ ≤ Real.exp (-P.α j * (P.t k.succ - P.t k.castSucc)) *
                stateI P π (P.t k.castSucc) j l :=
              mul_le_mul_of_nonneg_left hprev (Real.exp_pos _).le
          _ ≤ stateI P π (P.t k.succ) j l := hstep
  rw [Icc_zero_T_eq_iUnion P, mem_iUnion] at hτ
  obtain ⟨k, hk⟩ := hτ
  have hprev : Real.exp (-P.α j * P.t k.castSucc) * P.I0 j ≤
      stateI P π (P.t k.castSucc) j l := hgrid k.val (le_of_lt k.isLt)
  calc Real.exp (-P.α j * τ) * P.I0 j
      = Real.exp (-P.α j * (τ - P.t k.castSucc)) *
          (Real.exp (-P.α j * P.t k.castSucc) * P.I0 j) := by
        rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
    _ ≤ Real.exp (-P.α j * (τ - P.t k.castSucc)) * stateI P π (P.t k.castSucc) j l :=
        mul_le_mul_of_nonneg_left hprev (Real.exp_pos _).le
    _ ≤ stateI P π τ j l := exp_mul_stateI_step_ge P hπ k j l hk

/-- Strict positivity $I^f_k(\pi) > 0$ whenever $\pi \in \Pi$ and at least one player type has
strictly positive initial infection $I^{j_0}(0) > 0$. -/
theorem IfStepDist_pos (P : GameParams)
    {π : EuclideanSpace ℝ (Fin P.M × Fin (2 ^ P.N))} (hπ : π ∈ DistSet P)
    (hI0 : ∃ j, 0 < P.I0 j) (k : Fin P.N) :
    0 < IfStepDist P π k := by
  obtain ⟨j₀, hj₀⟩ := hI0
  let c : ℝ := P.typeMass j₀ * (Real.exp (-P.α j₀ * P.T) * P.I0 j₀) * P.u_m
  have hc_pos : 0 < c :=
    mul_pos (mul_pos (P.typeMass_pos j₀) (mul_pos (Real.exp_pos _) hj₀)) P.hum
  have hlow : ∀ τ ∈ Icc (P.t k.castSucc) (P.t k.succ), c ≤ instIfDist P π k τ := fun τ hτ ↦ by
    have hτ0T := mem_Icc_zero_T_of_step P k hτ
    have hexp_le : Real.exp (-P.α j₀ * P.T) ≤ Real.exp (-P.α j₀ * τ) :=
      Real.exp_le_exp.mpr (by nlinarith [P.hα_pos j₀, hτ0T.2])
    unfold instIfDist
    calc c
        = ∑ l : Fin (2 ^ P.N),
            π (j₀, l) * (Real.exp (-P.α j₀ * P.T) * P.I0 j₀) * P.u_m := by
          dsimp only [c]; rw [← Finset.sum_mul, ← Finset.sum_mul, hπ.2 j₀]
      _ ≤ ∑ l : Fin (2 ^ P.N), π (j₀, l) * stateI P π τ j₀ l * extremeVec P l k :=
          Finset.sum_le_sum fun l _ ↦ by
            have hI_low : Real.exp (-P.α j₀ * P.T) * P.I0 j₀ ≤ stateI P π τ j₀ l :=
              (mul_le_mul_of_nonneg_right hexp_le hj₀.le).trans
                (stateI_ge_exp_mul_I0 P hπ j₀ l hτ0T)
            exact mul_le_mul (mul_le_mul_of_nonneg_left hI_low (hπ.1 j₀ l))
              (u_m_le_extremeVec P l k) P.hum.le
              (mul_nonneg (hπ.1 j₀ l) (stateI_nonneg P hπ hτ0T j₀ l))
      _ ≤ ∑ j : Fin P.M, ∑ l : Fin (2 ^ P.N), π (j, l) * stateI P π τ j l * extremeVec P l k :=
          Finset.single_le_sum (fun j _ ↦ Finset.sum_nonneg fun l _ ↦
            mul_nonneg (mul_nonneg (hπ.1 j l) (stateI_nonneg P hπ hτ0T j l))
              (extremeVec_pos P l k).le) (Finset.mem_univ j₀)
  rw [IfStepDist_eq_integral P hπ k]
  have hint_le := intervalIntegral.integral_mono_on (μ := volume) (t_castSucc_le_succ P k)
    intervalIntegrable_const
    ((continuousOn_instIfDist P π k).intervalIntegrable_of_Icc (t_castSucc_le_succ P k)) hlow
  rw [intervalIntegral.integral_const, smul_eq_mul, ← P.dt_def] at hint_le
  exact lt_of_lt_of_le (mul_pos (P.dt_pos k) hc_pos) hint_le

/-- Stepwise integrated shifted mean action $\bar{u}_k(\pi) = \Delta t_k \left(\kappa +
\sum_{j, l} \pi_{j, l} v^l_k\right)$ under distribution $\pi$. -/
noncomputable def ubarStepDist (P : GameParams)
    (π : EuclideanSpace ℝ (Fin P.M × Fin (2 ^ P.N))) (k : Fin P.N) : ℝ :=
  P.dt k * (P.κ + ∑ j : Fin P.M, ∑ l : Fin (2 ^ P.N), π (j, l) * extremeVec P l k)

/-- Definitional expansion of `ubarStepDist`. -/
lemma ubarStepDist_def (P : GameParams)
    (π : EuclideanSpace ℝ (Fin P.M × Fin (2 ^ P.N))) (k : Fin P.N) :
    ubarStepDist P π k =
      P.dt k * (P.κ + ∑ j : Fin P.M, ∑ l : Fin (2 ^ P.N), π (j, l) * extremeVec P l k) := by
  rfl

/-- Strict positivity $\bar{u}_k(\pi) > 0$ for every $\pi \in \Pi$ and interval $k$. -/
theorem ubarStepDist_pos (P : GameParams)
    {π : EuclideanSpace ℝ (Fin P.M × Fin (2 ^ P.N))} (hπ : π ∈ DistSet P) (k : Fin P.N) :
    0 < ubarStepDist P π k := by
  have hsum_nn : 0 ≤ ∑ j : Fin P.M, ∑ l : Fin (2 ^ P.N), π (j, l) * extremeVec P l k :=
    Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun l _ ↦
      mul_nonneg (hπ.1 j l) (extremeVec_pos P l k).le
  exact mul_pos (P.dt_pos k) (by linarith [P.hκ])

/-- Vector $F(\pi) \in \mathbb{R}^{M \times 2^N}$ of auxiliary player costs across all types $j$
and extreme actions $v^l$. -/
noncomputable def costVec (P : GameParams)
    (π : EuclideanSpace ℝ (Fin P.M × Fin (2 ^ P.N))) :
    EuclideanSpace ℝ (Fin P.M × Fin (2 ^ P.N)) :=
  WithLp.toLp 2 fun p ↦
    auxCost P.r (P.bParam p.1) (ubarStepDist P π) (IfStepDist P π) (extremeVec P p.2)

/-- Definitional expansion of `costVec`. -/
lemma costVec_def (P : GameParams) (π : EuclideanSpace ℝ (Fin P.M × Fin (2 ^ P.N))) :
    costVec P π = WithLp.toLp 2 fun p ↦
      auxCost P.r (P.bParam p.1) (ubarStepDist P π) (IfStepDist P π) (extremeVec P p.2) := by
  rfl

@[simp]
lemma costVec_apply (P : GameParams) (π : EuclideanSpace ℝ (Fin P.M × Fin (2 ^ P.N)))
    (j : Fin P.M) (l : Fin (2 ^ P.N)) :
    costVec P π (j, l) =
      auxCost P.r (P.bParam j) (ubarStepDist P π) (IfStepDist P π) (extremeVec P l) := by
  rfl

private noncomputable def stepGain (P : GameParams) (k : Fin P.N) (Mprev : ℝ) : ℝ :=
  Mprev * Real.exp ((fieldLip P : ℝ) * P.dt k) +
    paramLip P / (fieldLip P : ℝ) * (Real.exp ((fieldLip P : ℝ) * P.dt k) - 1)

private lemma stepGain_nonneg (P : GameParams) (k : Fin P.N) {Mprev : ℝ} (hM : 0 ≤ Mprev) :
    0 ≤ stepGain P k Mprev := by
  unfold stepGain
  have hK : 0 < (fieldLip P : ℝ) := fieldLip_pos P
  exact add_nonneg (mul_nonneg hM (Real.exp_pos _).le)
    (mul_nonneg (div_nonneg (paramLip_nonneg P) hK.le)
      (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hK.le (P.dt_pos k).le))))

private lemma dist_solveStep_le (P : GameParams) (π₁ π₂ : EuclideanSpace ℝ (Idx P))
    (k : Fin P.N) {x₁ x₂ : StateSpace P} {Mprev : ℝ} (hM : 0 ≤ Mprev)
    (hx : dist x₁ x₂ ≤ Mprev * dist π₁ π₂) {τ : ℝ}
    (hτ : τ ∈ Icc (P.t k.castSucc) (P.t k.succ)) :
    dist (solveStep P π₁ k x₁ τ) (solveStep P π₂ k x₂ τ) ≤
      stepGain P k Mprev * dist π₁ π₂ := by
  have hK_pos : 0 < (fieldLip P : ℝ) := fieldLip_pos P
  have hgron := dist_le_of_approx_trajectories_ODE
    (v := fun _ ↦ clampedField P π₁ k) (K := fieldLip P)
    (f := solveStep P π₁ k x₁)
    (f' := fun t ↦ clampedField P π₁ k (solveStep P π₁ k x₁ t))
    (g := solveStep P π₂ k x₂)
    (g' := fun t ↦ clampedField P π₂ k (solveStep P π₂ k x₂ t))
    (a := P.t k.castSucc) (b := P.t k.succ)
    (εf := 0) (εg := paramLip P * dist π₁ π₂) (δ := Mprev * dist π₁ π₂)
    (fun _ ↦ lipschitzWith_clampedField P π₁ k)
    (continuous_solveStep P π₁ k x₁).continuousOn
    (fun _ ht ↦ hasDerivWithinAt_solveStep_Ici P π₁ k x₁ ht)
    (fun _ _ ↦ by rw [dist_self])
    (continuous_solveStep P π₂ k x₂).continuousOn
    (fun _ ht ↦ hasDerivWithinAt_solveStep_Ici P π₂ k x₂ ht)
    (fun t _ ↦ by rw [dist_comm]; exact dist_clampedField_param_le P π₁ π₂ k _)
    (by simpa [solveStep_init] using hx) τ hτ
  rw [zero_add, gronwallBound_of_K_ne_0 hK_pos.ne'] at hgron
  dsimp only at hgron
  have hexp_le : Real.exp ((fieldLip P : ℝ) * (τ - P.t k.castSucc)) ≤
      Real.exp ((fieldLip P : ℝ) * P.dt k) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by rw [P.dt_def]; linarith [hτ.2]) hK_pos.le)
  have hd_nn : 0 ≤ dist π₁ π₂ := dist_nonneg
  have h1 : (Mprev * dist π₁ π₂) * Real.exp ((fieldLip P : ℝ) * (τ - P.t k.castSucc)) ≤
      (Mprev * Real.exp ((fieldLip P : ℝ) * P.dt k)) * dist π₁ π₂ := by
    calc (Mprev * dist π₁ π₂) * Real.exp ((fieldLip P : ℝ) * (τ - P.t k.castSucc))
        = dist π₁ π₂ * (Mprev * Real.exp ((fieldLip P : ℝ) * (τ - P.t k.castSucc))) := by ring
      _ ≤ dist π₁ π₂ * (Mprev * Real.exp ((fieldLip P : ℝ) * P.dt k)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_le hM) hd_nn
      _ = (Mprev * Real.exp ((fieldLip P : ℝ) * P.dt k)) * dist π₁ π₂ := by ring
  have hc_nn : 0 ≤ paramLip P / (fieldLip P : ℝ) := div_nonneg (paramLip_nonneg P) hK_pos.le
  have h2 : (paramLip P * dist π₁ π₂) / (fieldLip P : ℝ) *
        (Real.exp ((fieldLip P : ℝ) * (τ - P.t k.castSucc)) - 1) ≤
      (paramLip P / (fieldLip P : ℝ) *
        (Real.exp ((fieldLip P : ℝ) * P.dt k) - 1)) * dist π₁ π₂ := by
    calc (paramLip P * dist π₁ π₂) / (fieldLip P : ℝ) *
            (Real.exp ((fieldLip P : ℝ) * (τ - P.t k.castSucc)) - 1)
        = (dist π₁ π₂ * (paramLip P / (fieldLip P : ℝ))) *
            (Real.exp ((fieldLip P : ℝ) * (τ - P.t k.castSucc)) - 1) := by ring
      _ ≤ (dist π₁ π₂ * (paramLip P / (fieldLip P : ℝ))) *
            (Real.exp ((fieldLip P : ℝ) * P.dt k) - 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hd_nn hc_nn)
      _ = (paramLip P / (fieldLip P : ℝ) *
            (Real.exp ((fieldLip P : ℝ) * P.dt k) - 1)) * dist π₁ π₂ := by ring
  dsimp only [stepGain]; linarith

private noncomputable def gridGainAux (P : GameParams) : (n : ℕ) → n ≤ P.N → ℝ
  | 0, _ => 0
  | n + 1, hn => stepGain P ⟨n, hn⟩ (gridGainAux P n (Nat.le_of_succ_le hn))

private lemma gridGainAux_nonneg (P : GameParams) :
    ∀ (n : ℕ) (hn : n ≤ P.N), 0 ≤ gridGainAux P n hn
  | 0, _ => le_rfl
  | n + 1, hn => stepGain_nonneg P ⟨n, hn⟩ (gridGainAux_nonneg P n (Nat.le_of_succ_le hn))

private lemma dist_gridState_le (P : GameParams) (π₁ π₂ : EuclideanSpace ℝ (Idx P)) :
    ∀ m : Fin (P.N + 1),
      dist (gridState P π₁ m) (gridState P π₂ m) ≤
        gridGainAux P m.val (Nat.le_of_lt_succ m.isLt) * dist π₁ π₂ := by
  have haux : ∀ (n : ℕ) (hn : n ≤ P.N),
      dist (gridStateAux P π₁ n hn) (gridStateAux P π₂ n hn) ≤
        gridGainAux P n hn * dist π₁ π₂ := by
    intro n; induction n with
    | zero => intro _; simp [gridStateAux, gridGainAux]
    | succ n ih =>
        intro hn
        exact dist_solveStep_le P π₁ π₂ ⟨n, hn⟩
          (gridGainAux_nonneg P n (Nat.le_of_succ_le hn))
          (ih (Nat.le_of_succ_le hn)) ⟨t_castSucc_le_succ P ⟨n, hn⟩, le_rfl⟩
  exact fun m ↦ haux m.val (Nat.le_of_lt_succ m.isLt)

private lemma continuous_stateTraj_param (P : GameParams) (τ : ℝ) :
    Continuous (fun π : EuclideanSpace ℝ (Idx P) ↦ stateTraj P π τ) := by
  by_cases hneg : τ < 0
  · have hEq : (fun π ↦ stateTraj P π τ) = fun _ ↦ initState P := by
      funext π; simp [stateTraj, hneg]
    rw [hEq]; exact continuous_const
  · by_cases hlt : τ < P.T
    · have hmem := P.mem_Ico_t_stepOfTime ⟨not_lt.mp hneg, hlt⟩
      let k := P.stepOfTime τ
      let M := stepGain P k (gridGainAux P k.val (le_of_lt k.isLt))
      have hM_nn : 0 ≤ M := stepGain_nonneg P k (gridGainAux_nonneg P k.val (le_of_lt k.isLt))
      refine (LipschitzWith.of_dist_le_mul (K := ⟨M, hM_nn⟩) fun π₁ π₂ ↦ ?_).continuous
      rw [stateTraj_eq_solveStep P π₁ k ⟨hmem.1, hmem.2.le⟩,
        stateTraj_eq_solveStep P π₂ k ⟨hmem.1, hmem.2.le⟩]
      exact dist_solveStep_le P π₁ π₂ k (gridGainAux_nonneg P k.val (le_of_lt k.isLt))
        (dist_gridState_le P π₁ π₂ k.castSucc) ⟨hmem.1, hmem.2.le⟩
    · have hEq : (fun π ↦ stateTraj P π τ) = fun π ↦ gridState P π (Fin.last P.N) := by
        funext π; simp [stateTraj, hneg, hlt]
      rw [hEq]
      refine (LipschitzWith.of_dist_le_mul
        (K := ⟨gridGainAux P P.N le_rfl, gridGainAux_nonneg P P.N le_rfl⟩)
        fun π₁ π₂ ↦ dist_gridState_le P π₁ π₂ (Fin.last P.N)).continuous

/-- Continuous dependence of $S^{j, l}(\tau)$ on the strategy distribution $\pi$. -/
theorem continuous_stateS_dist (P : GameParams) (τ : ℝ) (j : Fin P.M) (l : Fin (2 ^ P.N)) :
    Continuous (fun π ↦ stateS P π τ j l) :=
  ((continuous_apply (j, l)).comp continuous_fst).comp (continuous_stateTraj_param P τ)

/-- Continuous dependence of $I^{j, l}(\tau)$ on the strategy distribution $\pi$. -/
theorem continuous_stateI_dist (P : GameParams) (τ : ℝ) (j : Fin P.M) (l : Fin (2 ^ P.N)) :
    Continuous (fun π ↦ stateI P π τ j l) :=
  ((continuous_apply (j, l)).comp (continuous_fst.comp continuous_snd)).comp
    (continuous_stateTraj_param P τ)

/-- Continuous dependence of $z(\tau)$ on the strategy distribution $\pi$. -/
theorem continuous_stateZ_dist (P : GameParams) (τ : ℝ) :
    Continuous (fun π ↦ stateZ P π τ) :=
  (continuous_snd.comp continuous_snd).comp (continuous_stateTraj_param P τ)

/-- Continuity of the stepwise public infection integral $\pi \mapsto I^f_k(\pi)$ on `DistSet P`. -/
theorem continuousOn_IfStepDist (P : GameParams) (k : Fin P.N) :
    ContinuousOn (fun π ↦ IfStepDist P π k) (DistSet P) :=
  ((continuous_stateZ_dist P (P.t k.succ)).sub
    (continuous_stateZ_dist P (P.t k.castSucc))).continuousOn

/-- Continuity of the stepwise shifted mean action $\pi \mapsto \bar{u}_k(\pi)$ on `DistSet P`. -/
theorem continuousOn_ubarStepDist (P : GameParams) (k : Fin P.N) :
    ContinuousOn (fun π ↦ ubarStepDist P π k) (DistSet P) :=
  (continuous_const.mul (continuous_const.add
    (continuous_sum_finset fun j _ ↦ continuous_sum_finset fun l _ ↦
      (PiLp.continuous_apply 2 _ (j, l)).mul continuous_const))).continuousOn

/-- Continuity of the auxiliary cost vector operator `costVec P` on `DistSet P`. -/
theorem continuousOn_costVec (P : GameParams) :
    ContinuousOn (costVec P) (DistSet P) := by
  refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.mpr fun p ↦ ?_)
  have hexp : ContinuousOn (fun π ↦
      Real.exp (-P.r * ∑ k : Fin P.N, extremeVec P p.2 k * IfStepDist P π k)) (DistSet P) :=
    Real.continuous_exp.comp_continuousOn (continuousOn_const.mul
      (continuousOn_sum_finset fun k _ ↦ continuousOn_const.mul (continuousOn_IfStepDist P k)))
  have hlin : ContinuousOn (fun π ↦
      ∑ k : Fin P.N, extremeVec P p.2 k * ubarStepDist P π k) (DistSet P) :=
    continuousOn_sum_finset fun k _ ↦ continuousOn_const.mul (continuousOn_ubarStepDist P k)
  exact (continuousOn_const.mul hexp).sub hlin

end

end Papers.arxiv_2105_12431

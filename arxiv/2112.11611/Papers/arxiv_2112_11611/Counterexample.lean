module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sunbochen Tang, Nan Li, Robert A. E. Zidek,
   Ilya Kolmanovsky, "Continuous Optimization-Based Drift Counteraction Optimal Control: A
   Spacecraft Attitude Control Case Study", arXiv:2112.11611, https://arxiv.org/abs/2112.11611.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_11611.TheoreticalResults

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-!
# Case-1 Counterexample for Literal Lemmas 2, 3, and Theorem 1

Constructs a smooth ($C^\infty$) finite-dimensional DCOC system in `Papers.arxiv_2112_11611` on
canonical `EuclideanSpace` and `Optimization.NonlinearProgram` carriers under standard Lean
axioms:
- horizon $N = 3$, state dimension $n_x = 3$, control dimension $n_u = 1$, $M = 1$, $x_0 = 0$;
- compact convex control set $U = [-1, 3]$ and linear shift dynamics
  $f_d((a, b, c), u) = (u, a, b)$;
- polynomial state constraints $H_0 \equiv 0, h_0 = 1$, $H_1(a, b, c) = a^2(2 - a), h_1 = 0$,
  $H_2 \equiv 0, h_2 = 1$, and $H_3(a, b, c) = (c - 1)^2 + 1 + (b + 1) + (a + 1), h_3 = 0$;
- maximum time before exit $\kappa^*(x_0) = 2 < 3$;
- satisfies all standing hypotheses of Section 3 together with `AssumptionSSC` and
  `AssumptionSens` ($L = 1$) at the global minimizer $z_0$ of Problem (7) at $\eta = \mathbf{0}$;
- yet for **every** $\theta > 1$:
  1. Problem (8) has a global (and local) minimizer $z_8^*$ that is not feasible for — hence
     neither a local nor a global minimizer of — Problem (7) at $\eta = \mathbf{0}$ (refuting
     literal Lemma 2, , `main_v2.tex:236-241`), and is not feasible for —
     hence not a global minimizer of — Problem (6) (refuting literal Lemma 3,
     , `main_v2.tex:257-267`);
  2. Problem (6) has a global minimizer $z_6^*$ whose control sequence is not a global optimizer
     of the DCOC problem (5) (refuting literal Theorem 1, ,
     `main_v2.tex:271-276`).

The sharp repaired versions of Lemma 2, Lemma 3, and Theorem 1 under directional ray feasibility
(e.g., convexity) are proved in `Papers.arxiv_2112_11611.TheoreticalResults`; see
`README.md#formalization-notes`.

## Main declarations

- `Papers.arxiv_2112_11611.counterexample_literal_lemmas_and_thm_main`
-/

public section

open Set Filter Optimization
open scoped Topology BigOperators

namespace Papers.arxiv_2112_11611

noncomputable section

private def ceVec1 (r : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ : Fin 1 ↦ r)

private lemma ceVec1_apply (r : ℝ) (i : Fin 1) : (ceVec1 r).ofLp i = r := rfl

private def ceVec3 (a b c : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![a, b, c]

private def ceUCoord (k : Fin 3) : StrongDual ℝ (NLPDecision 1 3) :=
  (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)).comp
    ((EuclideanSpace.equiv (Fin 1) ℝ).toContinuousLinearMap.comp
      ((ContinuousLinearMap.proj (R := ℝ) k).comp
        (ContinuousLinearMap.fst ℝ (Fin 3 → EuclideanSpace ℝ (Fin 1)) (Fin 4 → ℝ))))

private lemma ceUCoord_apply (k : Fin 3) (z : NLPDecision 1 3) :
    ceUCoord k z = (z.1 k).ofLp 0 := rfl

private def ceEpsCoord (k : Fin 4) : StrongDual ℝ (NLPDecision 1 3) :=
  (ContinuousLinearMap.proj (R := ℝ) k).comp
    (ContinuousLinearMap.snd ℝ (Fin 3 → EuclideanSpace ℝ (Fin 1)) (Fin 4 → ℝ))

private lemma ceEpsCoord_apply (k : Fin 4) (z : NLPDecision 1 3) :
    ceEpsCoord k z = z.2 k := rfl

private def ceToVec1CLM : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  (EuclideanSpace.equiv (Fin 1) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun _ : Fin 1 ↦ ContinuousLinearMap.id ℝ ℝ)

private lemma sum_fin11 {M : Type*} [AddCommMonoid M] (f : Fin 11 → M) :
    ∑ i : Fin 11, f i =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 + (f 9 + f 10))))))))) = _
  abel

private def ceFd (x : EuclideanSpace ℝ (Fin 3)) (u : EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace ℝ (Fin 3) :=
  ceVec3 (u.ofLp 0) (x.ofLp 0) (x.ofLp 1)

private def ceU : Set (EuclideanSpace ℝ (Fin 1)) :=
  {u | -1 ≤ u.ofLp 0 ∧ u.ofLp 0 ≤ 3}

private def cePoly (t : ℝ) : ℝ := t ^ 2 * (2 - t)

private def ceH (k : ℕ) (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 1) :=
  if k = 1 then ceVec1 (cePoly (x.ofLp 0))
  else if k = 3 then
    ceVec1 ((x.ofLp 2 - 1) ^ 2 + 1 + (x.ofLp 1 + 1) + (x.ofLp 0 + 1))
  else ceVec1 0

private def ceHBound (k : ℕ) : EuclideanSpace ℝ (Fin 1) :=
  if k = 0 ∨ k = 2 then ceVec1 1 else ceVec1 0

private def ceX0 : EuclideanSpace ℝ (Fin 3) := ceVec3 0 0 0

private lemma ceH_state_zero (u : Fin 3 → EuclideanSpace ℝ (Fin 1)) :
    (ceH 0 (stateTrajectory ceFd ceX0 u 0)).ofLp 0 = 0 ∧
      (ceHBound 0).ofLp 0 = 1 := by
  simp [ceH, ceHBound, ceVec1]

private lemma ceH_state_one (u : Fin 3 → EuclideanSpace ℝ (Fin 1)) :
    (ceH 1 (stateTrajectory ceFd ceX0 u 1)).ofLp 0 = cePoly ((u 0).ofLp 0) ∧
      (ceHBound 1).ofLp 0 = 0 := by
  simp [ceH, ceHBound, ceFd, ceX0, ceVec1, ceVec3]

private lemma ceH_state_two (u : Fin 3 → EuclideanSpace ℝ (Fin 1)) :
    (ceH 2 (stateTrajectory ceFd ceX0 u 2)).ofLp 0 = 0 ∧
      (ceHBound 2).ofLp 0 = 1 := by
  simp [ceH, ceHBound, ceVec1]

private lemma ceH_state_three (u : Fin 3 → EuclideanSpace ℝ (Fin 1)) :
    (ceH 3 (stateTrajectory ceFd ceX0 u 3)).ofLp 0 =
        ((u 0).ofLp 0 - 1) ^ 2 + 1 + ((u 1).ofLp 0 + 1) + ((u 2).ofLp 0 + 1) ∧
      (ceHBound 3).ofLp 0 = 0 := by
  simp [ceH, ceHBound, ceFd, ceX0, ceVec1, ceVec3]

private lemma cePoly_le_zero_iff (t : ℝ) : cePoly t ≤ 0 ↔ t = 0 ∨ 2 ≤ t := by
  unfold cePoly
  constructor
  · intro h
    by_cases ht : t = 0
    · exact Or.inl ht
    · right
      have hsq : 0 < t ^ 2 := sq_pos_of_ne_zero ht
      have h2t : 2 - t ≤ 0 := nonpos_of_mul_nonpos_right h hsq
      linarith
  · rintro (rfl | h)
    · norm_num
    · exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg t) (by linarith)

private lemma ce_maxTimeBeforeExit :
    maxTimeBeforeExit 3 ceFd ceU ceH ceHBound ceX0 = 2 := by
  let u0 : Fin 3 → EuclideanSpace ℝ (Fin 1) := ![ceVec1 2, ceVec1 (-1), ceVec1 (-1)]
  have hu0_adm : IsAdmissibleControl ceU u0 := by
    rw [isAdmissibleControl_iff]
    intro k; fin_cases k <;> simp [u0, ceU, ceVec1] <;> norm_num
  have hx0_init : ceX0 ∈ stateConstraintSet ceH ceHBound 0 := by
    rw [mem_stateConstraintSet_iff]
    intro j; fin_cases j
    change (ceH 0 ceX0).ofLp 0 ≤ (ceHBound 0).ofLp 0
    simp [ceH, ceHBound, ceVec1]
  have hx0 : stateTrajectory ceFd ceX0 u0 0 ∈ stateConstraintSet ceH ceHBound 0 := by
    simpa [stateTrajectory_zero] using hx0_init
  have hx1 : stateTrajectory ceFd ceX0 u0 1 ∈ stateConstraintSet ceH ceHBound 1 := by
    rw [mem_stateConstraintSet_iff]
    intro j; fin_cases j
    change (ceH 1 (stateTrajectory ceFd ceX0 u0 1)).ofLp 0 ≤ (ceHBound 1).ofLp 0
    rw [(ceH_state_one u0).1, (ceH_state_one u0).2]
    simp [u0, cePoly, ceVec1]
  have hx2 : stateTrajectory ceFd ceX0 u0 2 ∈ stateConstraintSet ceH ceHBound 2 := by
    rw [mem_stateConstraintSet_iff]
    intro j; fin_cases j
    change (ceH 2 (stateTrajectory ceFd ceX0 u0 2)).ofLp 0 ≤ (ceHBound 2).ofLp 0
    rw [(ceH_state_two u0).1, (ceH_state_two u0).2]; norm_num
  have hx3 : stateTrajectory ceFd ceX0 u0 3 ∉ stateConstraintSet ceH ceHBound 3 := by
    rw [mem_stateConstraintSet_iff]
    intro hmem
    have hle : (ceH 3 (stateTrajectory ceFd ceX0 u0 3)).ofLp 0 ≤ (ceHBound 3).ofLp 0 := hmem 0
    rw [(ceH_state_three u0).1, (ceH_state_three u0).2] at hle
    simp [u0, ceVec1] at hle
    linarith
  have hkappa_u0 : timeBeforeExit ceFd ceH ceHBound ceX0 u0 = 2 := by
    apply le_antisymm
    · by_contra hgt
      have h3 : 3 ≤ timeBeforeExit ceFd ceH ceHBound ceX0 u0 := by omega
      exact hx3 (mem_stateConstraintSet_of_le_timeBeforeExit ceFd ceH ceHBound hx0_init u0 h3)
    · refine le_timeBeforeExit_of_forall_mem ceFd ceH ceHBound ceX0 u0 (by omega) ?_
      intro i hi
      interval_cases i
      · exact hx0
      · exact hx1
      · exact hx2
  have hle_all : ∀ u : Fin 3 → EuclideanSpace ℝ (Fin 1),
      IsAdmissibleControl ceU u → timeBeforeExit ceFd ceH ceHBound ceX0 u ≤ 2 := by
    intro u hu
    rw [isAdmissibleControl_iff] at hu
    by_contra hgt
    have h3 : 3 ≤ timeBeforeExit ceFd ceH ceHBound ceX0 u := by omega
    have h3' : (ceH 3 (stateTrajectory ceFd ceX0 u 3)).ofLp 0 ≤ (ceHBound 3).ofLp 0 :=
      (mem_stateConstraintSet_iff ceH ceHBound 3 _).1
        (mem_stateConstraintSet_of_le_timeBeforeExit ceFd ceH ceHBound hx0_init u h3) 0
    rw [(ceH_state_three u).1, (ceH_state_three u).2] at h3'
    have hu1 : -1 ≤ (u 1).ofLp 0 := (hu 1).1
    have hu2 : -1 ≤ (u 2).ofLp 0 := (hu 2).1
    have hsq : 0 ≤ ((u 0).ofLp 0 - 1) ^ 2 := sq_nonneg _
    linarith
  apply le_antisymm
  · rw [maxTimeBeforeExit_def]
    exact csSup_le' fun _ ⟨u, hu, heq⟩ ↦ heq ▸ hle_all u hu
  · calc
      (2 : ℕ) = timeBeforeExit ceFd ceH ceHBound ceX0 u0 := hkappa_u0.symm
      _ ≤ maxTimeBeforeExit 3 ceFd ceU ceH ceHBound ceX0 :=
        timeBeforeExit_le_maxTimeBeforeExit ceFd ceU ceH ceHBound ceX0 hu0_adm

private lemma cePoly_hasStrictDerivAt : HasStrictDerivAt cePoly (-4) 2 := by
  have h1 : HasStrictDerivAt (fun t : ℝ ↦ t ^ 2) (2 * (2 : ℝ) ^ (2 - 1)) 2 :=
    hasStrictDerivAt_pow 2 (2 : ℝ)
  have h2 : HasStrictDerivAt (fun t : ℝ ↦ 2 - t) (-1) 2 := (hasStrictDerivAt_id (2 : ℝ)).const_sub 2
  have hmul : HasStrictDerivAt (fun t : ℝ ↦ t ^ 2 * (2 - t))
      (2 * (2 : ℝ) ^ (2 - 1) * (2 - 2) + 2 ^ 2 * (-1)) 2 := h1.mul h2
  unfold cePoly
  convert hmul using 1
  norm_num

private def ceU0Branch : ℝ → ℝ :=
  cePoly_hasStrictDerivAt.localInverse cePoly (-4) 2 (by norm_num)

private lemma ceU0Branch_zero : ceU0Branch 0 = 2 := by
  have hval : cePoly 2 = 0 := by norm_num [cePoly]
  rw [← hval]
  exact (cePoly_hasStrictDerivAt.eventually_left_inverse (by norm_num)).self_of_nhds

private lemma ceU0Branch_hasStrictDerivAt : HasStrictDerivAt ceU0Branch (-1 / 4) 0 := by
  have hval : cePoly 2 = 0 := by norm_num [cePoly]
  have hinv := cePoly_hasStrictDerivAt.to_localInverse (by norm_num)
  rw [hval] at hinv
  unfold ceU0Branch
  convert hinv using 1
  norm_num

private lemma ceU0Branch_eventually_right_inverse :
    ∀ᶠ s in 𝓝 (0 : ℝ), cePoly (ceU0Branch s) = s := by
  have hval : cePoly 2 = 0 := by norm_num [cePoly]
  have hev := cePoly_hasStrictDerivAt.eventually_right_inverse (by norm_num)
  rwa [hval] at hev

private def ceIneq (j : Fin 11) (z : NLPDecision 1 3) : ℝ :=
  match (j : ℕ) with
  | 0 => 3 - ceUCoord 0 z
  | 1 => ceUCoord 0 z + 1
  | 2 => 3 - ceUCoord 1 z
  | 3 => ceUCoord 1 z + 1
  | 4 => 3 - ceUCoord 2 z
  | 5 => ceUCoord 2 z + 1
  | 6 => 1 + ceEpsCoord 0 z
  | 7 => ceEpsCoord 1 z - cePoly (ceUCoord 0 z)
  | 8 => 1 + ceEpsCoord 2 z
  | 9 => ceEpsCoord 3 z -
      ((ceUCoord 0 z - 1) ^ 2 + 1 + (ceUCoord 1 z + 1) + (ceUCoord 2 z + 1))
  | _ => ceEpsCoord 3 z - ceEpsCoord 2 z

private def ceP (θ : ℝ) : NonlinearProgram (NLPDecision 1 3) Empty (Fin 11) where
  obj := eqconsCost 2 θ
  eqCon := Empty.elim
  ineqCon := ceIneq

private def ceZParam (_θ : ℝ) (η : Fin 3 → ℝ) : NLPDecision 1 3 :=
  (![ceVec1 (ceU0Branch (η 1)), ceVec1 (-1), ceVec1 (-1)],
    ![η 0, η 1, η 2, (ceU0Branch (η 1) - 1) ^ 2 + 1])

private def ceMu (_θ : ℝ) : Empty ⊕ Fin 3 → ℝ
  | Sum.inl e => Empty.elim e
  | Sum.inr k => if (k : ℕ) = 1 then -1 / 2 else 0

private def ceLam (_θ : ℝ) : Fin 11 ⊕ Empty → ℝ
  | Sum.inr e => Empty.elim e
  | Sum.inl j =>
      if (j : ℕ) = 3 ∨ (j : ℕ) = 5 ∨ (j : ℕ) = 9 then 1
      else if (j : ℕ) = 7 then 1 / 2 else 0

private lemma ceP_eqconsCost (θ : ℝ) (z : NLPDecision 1 3) :
    eqconsCost 2 θ z = ceEpsCoord 3 z := by
  rw [eqconsCost_apply, phiCost_apply]
  have hfilt : Finset.univ.filter (fun i : Fin 4 ↦ 2 < (i : ℕ)) = {(3 : Fin 4)} := by
    decide
  rw [hfilt, Finset.sum_singleton]
  simp [ceEpsCoord_apply]

private lemma ceP_feasibleSet (θ : ℝ) :
    (ceP θ).feasibleSet = exactOcpFeasibleSet 3 ceFd ceU ceH ceHBound 1 ceX0 2 := by
  ext z
  rw [NonlinearProgram.mem_feasibleSet_iff, NonlinearProgram.isFeasible_iff,
    mem_exactOcpFeasibleSet_iff, isExactOcpFeasible_iff, isAdmissibleControl_iff]
  constructor
  · rintro ⟨_, hineq⟩
    have h0 : 0 ≤ 3 - (z.1 0).ofLp 0 := hineq 0
    have h1 : 0 ≤ (z.1 0).ofLp 0 + 1 := hineq 1
    have h2 : 0 ≤ 3 - (z.1 1).ofLp 0 := hineq 2
    have h3 : 0 ≤ (z.1 1).ofLp 0 + 1 := hineq 3
    have h4 : 0 ≤ 3 - (z.1 2).ofLp 0 := hineq 4
    have h5 : 0 ≤ (z.1 2).ofLp 0 + 1 := hineq 5
    have h6 : 0 ≤ 1 + z.2 0 := hineq 6
    have h7 : 0 ≤ z.2 1 - cePoly ((z.1 0).ofLp 0) := hineq 7
    have h8 : 0 ≤ 1 + z.2 2 := hineq 8
    have h9 : 0 ≤ z.2 3 -
        (((z.1 0).ofLp 0 - 1) ^ 2 + 1 + ((z.1 1).ofLp 0 + 1) + ((z.1 2).ofLp 0 + 1)) := hineq 9
    have h10 : 0 ≤ z.2 3 - z.2 2 := hineq 10
    refine ⟨?_, ?_, ?_⟩
    · intro k; fin_cases k <;> simp [ceU] <;> constructor <;> linarith
    · intro k₁ k₂ hk₁ hk₁₂
      fin_cases k₁ <;> fin_cases k₂ <;> simp at hk₁ hk₁₂ ⊢; linarith
    · intro k j; fin_cases j; fin_cases k <;> dsimp only
      · change (ceH 0 (stateTrajectory ceFd ceX0 z.1 0)).ofLp 0 ≤
          (ceHBound 0).ofLp 0 + 1 * z.2 0
        rw [(ceH_state_zero z.1).1, (ceH_state_zero z.1).2]; linarith
      · change (ceH 1 (stateTrajectory ceFd ceX0 z.1 1)).ofLp 0 ≤
          (ceHBound 1).ofLp 0 + 1 * z.2 1
        rw [(ceH_state_one z.1).1, (ceH_state_one z.1).2]; linarith
      · change (ceH 2 (stateTrajectory ceFd ceX0 z.1 2)).ofLp 0 ≤
          (ceHBound 2).ofLp 0 + 1 * z.2 2
        rw [(ceH_state_two z.1).1, (ceH_state_two z.1).2]; linarith
      · change (ceH 3 (stateTrajectory ceFd ceX0 z.1 3)).ofLp 0 ≤
          (ceHBound 3).ofLp 0 + 1 * z.2 3
        rw [(ceH_state_three z.1).1, (ceH_state_three z.1).2]; linarith
  · rintro ⟨hu, hmono, hst⟩
    refine ⟨fun e ↦ Empty.elim e, fun j ↦ ?_⟩
    have hu0 := hu 0; have hu1 := hu 1; have hu2 := hu 2
    have hm23 : z.2 2 ≤ z.2 3 := hmono 2 3 (by decide) (by decide)
    have hs0 : (ceH 0 (stateTrajectory ceFd ceX0 z.1 0)).ofLp 0 ≤
        (ceHBound 0).ofLp 0 + 1 * z.2 0 := hst 0 0
    have hs1 : (ceH 1 (stateTrajectory ceFd ceX0 z.1 1)).ofLp 0 ≤
        (ceHBound 1).ofLp 0 + 1 * z.2 1 := hst 1 0
    have hs2 : (ceH 2 (stateTrajectory ceFd ceX0 z.1 2)).ofLp 0 ≤
        (ceHBound 2).ofLp 0 + 1 * z.2 2 := hst 2 0
    have hs3 : (ceH 3 (stateTrajectory ceFd ceX0 z.1 3)).ofLp 0 ≤
        (ceHBound 3).ofLp 0 + 1 * z.2 3 := hst 3 0
    simp only [ceU, Set.mem_ofPred_eq] at hu0 hu1 hu2
    rw [(ceH_state_zero z.1).1, (ceH_state_zero z.1).2] at hs0
    rw [(ceH_state_one z.1).1, (ceH_state_one z.1).2] at hs1
    rw [(ceH_state_two z.1).1, (ceH_state_two z.1).2] at hs2
    rw [(ceH_state_three z.1).1, (ceH_state_three z.1).2] at hs3
    fin_cases j <;> simp [ceP, ceIneq, ceUCoord_apply, ceEpsCoord_apply] <;> linarith

private lemma ce_contDiff_ineq (j : Fin 11) : ContDiff ℝ 2 (ceIneq j) := by
  fin_cases j
  · exact contDiff_const.sub (ceUCoord 0).contDiff
  · exact (ceUCoord 0).contDiff.add contDiff_const
  · exact contDiff_const.sub (ceUCoord 1).contDiff
  · exact (ceUCoord 1).contDiff.add contDiff_const
  · exact contDiff_const.sub (ceUCoord 2).contDiff
  · exact (ceUCoord 2).contDiff.add contDiff_const
  · exact contDiff_const.add (ceEpsCoord 0).contDiff
  · exact (ceEpsCoord 1).contDiff.sub
      (((ceUCoord 0).contDiff.pow 2).mul (contDiff_const.sub (ceUCoord 0).contDiff))
  · exact contDiff_const.add (ceEpsCoord 2).contDiff
  · exact (ceEpsCoord 3).contDiff.sub
      (((((ceUCoord 0).contDiff.sub contDiff_const).pow 2).add contDiff_const).add
        ((ceUCoord 1).contDiff.add contDiff_const) |>.add
        ((ceUCoord 2).contDiff.add contDiff_const))
  · exact (ceEpsCoord 3).contDiff.sub (ceEpsCoord 2).contDiff

private lemma ce_fderiv_ineq_at_z0 (j : Fin 11) {z₀ : NLPDecision 1 3}
    (hu0 : ceUCoord 0 z₀ = 2) :
    fderiv ℝ (ceIneq j) z₀ = match (j : ℕ) with
      | 0 => -(ceUCoord 0)
      | 1 => ceUCoord 0
      | 2 => -(ceUCoord 1)
      | 3 => ceUCoord 1
      | 4 => -(ceUCoord 2)
      | 5 => ceUCoord 2
      | 6 => ceEpsCoord 0
      | 7 => ceEpsCoord 1 + (4 : ℝ) • ceUCoord 0
      | 8 => ceEpsCoord 2
      | 9 => ceEpsCoord 3 - (2 : ℝ) • ceUCoord 0 - ceUCoord 1 - ceUCoord 2
      | _ => ceEpsCoord 3 - ceEpsCoord 2 := by
  fin_cases j
  · exact ((hasFDerivAt_const (3 : ℝ) z₀).sub (ceUCoord 0).hasFDerivAt).fderiv.trans
      (ContinuousLinearMap.ext fun d ↦ by simp)
  · exact ((ceUCoord 0).hasFDerivAt.add (hasFDerivAt_const (1 : ℝ) z₀)).fderiv.trans
      (ContinuousLinearMap.ext fun d ↦ by simp)
  · exact ((hasFDerivAt_const (3 : ℝ) z₀).sub (ceUCoord 1).hasFDerivAt).fderiv.trans
      (ContinuousLinearMap.ext fun d ↦ by simp)
  · exact ((ceUCoord 1).hasFDerivAt.add (hasFDerivAt_const (1 : ℝ) z₀)).fderiv.trans
      (ContinuousLinearMap.ext fun d ↦ by simp)
  · exact ((hasFDerivAt_const (3 : ℝ) z₀).sub (ceUCoord 2).hasFDerivAt).fderiv.trans
      (ContinuousLinearMap.ext fun d ↦ by simp)
  · exact ((ceUCoord 2).hasFDerivAt.add (hasFDerivAt_const (1 : ℝ) z₀)).fderiv.trans
      (ContinuousLinearMap.ext fun d ↦ by simp)
  · exact ((hasFDerivAt_const (1 : ℝ) z₀).add (ceEpsCoord 0).hasFDerivAt).fderiv.trans
      (ContinuousLinearMap.ext fun d ↦ by simp)
  · have hpoly : HasFDerivAt (fun z ↦ cePoly (ceUCoord 0 z)) ((-4 : ℝ) • ceUCoord 0) z₀ := by
      have houter : HasFDerivAt cePoly (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (-4 : ℝ))
          (ceUCoord 0 z₀) := by
        rw [hu0]; exact cePoly_hasStrictDerivAt.hasDerivAt.hasFDerivAt
      have hcomp := houter.comp z₀ (ceUCoord 0).hasFDerivAt
      have heq : (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (-4 : ℝ)).comp (ceUCoord 0) =
          (-4 : ℝ) • ceUCoord 0 :=
        ContinuousLinearMap.ext fun d ↦ by simp [smul_eq_mul, mul_comm]
      rwa [heq] at hcomp
    have hdiff : HasFDerivAt (fun z ↦ ceEpsCoord 1 z - cePoly (ceUCoord 0 z))
        (ceEpsCoord 1 - (-4 : ℝ) • ceUCoord 0) z₀ := (ceEpsCoord 1).hasFDerivAt.sub hpoly
    change fderiv ℝ (fun z ↦ ceEpsCoord 1 z - cePoly (ceUCoord 0 z)) z₀ = _
    rw [hdiff.fderiv]
    refine ContinuousLinearMap.ext fun d ↦ ?_
    simp
  · exact ((hasFDerivAt_const (1 : ℝ) z₀).add (ceEpsCoord 2).hasFDerivAt).fderiv.trans
      (ContinuousLinearMap.ext fun d ↦ by simp)
  · have hsq : HasFDerivAt (fun z ↦ (ceUCoord 0 z - 1) ^ 2) ((2 : ℝ) • ceUCoord 0) z₀ := by
      have hinner : HasFDerivAt (fun z ↦ ceUCoord 0 z - 1) (ceUCoord 0) z₀ :=
        (ceUCoord 0).hasFDerivAt.sub_const (1 : ℝ)
      have hpow := hinner.pow 2
      have heq : ((2 : ℕ) • (ceUCoord 0 z₀ - 1) ^ (2 - 1)) • ceUCoord 0 =
          (2 : ℝ) • ceUCoord 0 := by
        rw [hu0]; norm_num
      rwa [heq] at hpow
    have hsum : HasFDerivAt (fun z ↦ (ceUCoord 0 z - 1) ^ 2 + 1 + (ceUCoord 1 z + 1) +
          (ceUCoord 2 z + 1))
        ((2 : ℝ) • ceUCoord 0 + 0 + (ceUCoord 1 + 0) + (ceUCoord 2 + 0)) z₀ :=
      ((hsq.add (hasFDerivAt_const (1 : ℝ) z₀)).add
        ((ceUCoord 1).hasFDerivAt.add (hasFDerivAt_const (1 : ℝ) z₀))).add
        ((ceUCoord 2).hasFDerivAt.add (hasFDerivAt_const (1 : ℝ) z₀))
    have hdiff : HasFDerivAt (fun z ↦ ceEpsCoord 3 z -
          ((ceUCoord 0 z - 1) ^ 2 + 1 + (ceUCoord 1 z + 1) + (ceUCoord 2 z + 1)))
        (ceEpsCoord 3 - ((2 : ℝ) • ceUCoord 0 + 0 + (ceUCoord 1 + 0) + (ceUCoord 2 + 0))) z₀ :=
      (ceEpsCoord 3).hasFDerivAt.sub hsum
    change fderiv ℝ (fun z ↦ ceEpsCoord 3 z -
      ((ceUCoord 0 z - 1) ^ 2 + 1 + (ceUCoord 1 z + 1) + (ceUCoord 2 z + 1))) z₀ = _
    rw [hdiff.fderiv]
    refine ContinuousLinearMap.ext fun d ↦ ?_
    simp; ring
  · exact ((ceEpsCoord 3).hasFDerivAt.sub (ceEpsCoord 2).hasFDerivAt).fderiv.trans
      (ContinuousLinearMap.ext fun d ↦ by simp)

private lemma ce_eqcons_cost_ge_two (θ : ℝ) {z : NLPDecision 1 3}
    (hz : IsEqconsFeasible ceFd ceU ceH ceHBound 1 ceX0 2 0 z) :
    2 ≤ eqconsCost 2 θ z := by
  rw [isEqconsFeasible_iff, isAdmissibleControl_iff] at hz
  have hu1 : -1 ≤ (z.1 1).ofLp 0 := (hz.1 1).1
  have hu2 : -1 ≤ (z.1 2).ofLp 0 := (hz.1 2).1
  have he1 : z.2 1 = 0 := hz.2.2.2 1 (by decide)
  have hs1 : (ceH 1 (stateTrajectory ceFd ceX0 z.1 1)).ofLp 0 ≤
      (ceHBound 1).ofLp 0 + 1 * z.2 1 := hz.2.2.1 1 0
  have hs3 : (ceH 3 (stateTrajectory ceFd ceX0 z.1 3)).ofLp 0 ≤
      (ceHBound 3).ofLp 0 + 1 * z.2 3 := hz.2.2.1 3 0
  rw [(ceH_state_one z.1).1, (ceH_state_one z.1).2] at hs1
  rw [(ceH_state_three z.1).1, (ceH_state_three z.1).2] at hs3
  have hp : cePoly ((z.1 0).ofLp 0) ≤ 0 := by linarith
  have hsq : 1 ≤ ((z.1 0).ofLp 0 - 1) ^ 2 := by
    rcases (cePoly_le_zero_iff _).1 hp with h0 | h2
    · rw [h0]; norm_num
    · nlinarith
  rw [ceP_eqconsCost, ceEpsCoord_apply]
  linarith

private lemma ce_assumptionSSC :
    AssumptionSSC 3 (show (2 : ℕ) ≤ 3 by omega)
      ceFd ceU ceH ceHBound 1 ceX0 ceP ceZParam ceMu ceLam := by
  rw [assumptionSSC_def]
  dsimp only
  intro θ _hθ
  let hPen : Fin 3 → NLPDecision 1 3 → ℝ :=
    fun k w ↦ w.2 ⟨(k : ℕ), Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt_succ k.2) (by omega))⟩
  let Q := (ceP θ).combine hPen Empty.elim
  let z₀ := ceZParam θ 0
  have hQobj : Q.obj = ceEpsCoord 3 := funext (ceP_eqconsCost θ)
  have hQeq_fderiv : ∀ k : Fin 3, fderiv ℝ (Q.eqCon (Sum.inr k)) z₀ =
      ceEpsCoord ⟨(k : ℕ), by omega⟩ := fun k ↦ by
    have hfun : Q.eqCon (Sum.inr k) = ceEpsCoord ⟨(k : ℕ), by omega⟩ := rfl
    rw [hfun]
    exact (ceEpsCoord _).hasFDerivAt.fderiv
  have hQineq_fderiv : ∀ j : Fin 11, fderiv ℝ (Q.ineqCon (Sum.inl j)) z₀ =
      fderiv ℝ (ceIneq j) z₀ := fun j ↦ rfl
  have hz₀_val : ceUCoord 0 z₀ = 2 ∧ ceUCoord 1 z₀ = -1 ∧ ceUCoord 2 z₀ = -1 ∧
      ceEpsCoord 0 z₀ = 0 ∧ ceEpsCoord 1 z₀ = 0 ∧ ceEpsCoord 2 z₀ = 0 ∧
      ceEpsCoord 3 z₀ = 2 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [z₀, ceZParam, ceUCoord_apply, ceVec1, ceU0Branch_zero]
    · simp [z₀, ceZParam, ceUCoord_apply, ceVec1]
    · simp [z₀, ceZParam, ceUCoord_apply, ceVec1]
    · simp [z₀, ceZParam, ceEpsCoord_apply]
    · simp [z₀, ceZParam, ceEpsCoord_apply]
    · simp [z₀, ceZParam, ceEpsCoord_apply]
    · simp [z₀, ceZParam, ceEpsCoord_apply, ceU0Branch_zero]; norm_num
  have hfeasQ : Q.IsFeasible z₀ := by
    rw [NonlinearProgram.isFeasible_iff]
    refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · cases i with
      | inl e => exact Empty.elim e
      | inr k => fin_cases k <;> simp [Q, hPen, z₀, ceZParam]
    · cases j with
      | inr e => exact Empty.elim e
      | inl j => fin_cases j <;> simp [Q, ceP, ceIneq, cePoly, hz₀_val] <;> norm_num
  have hkkt : Q.IsKKTPoint z₀ (ceMu θ) (ceLam θ) := by
    rw [NonlinearProgram.isKKTPoint_iff]
    refine ⟨hfeasQ, ?_, ?_, ?_⟩
    · intro j; cases j with
      | inr e => exact Empty.elim e
      | inl j => fin_cases j <;> simp [ceLam]
    · intro j; cases j with
      | inr e => exact Empty.elim e
      | inl j => fin_cases j <;> simp [Q, ceP, ceIneq, cePoly, ceLam, hz₀_val]; norm_num
    · refine ContinuousLinearMap.ext fun d ↦ ?_
      simp [Fintype.sum_sum_type, Fin.sum_univ_three, sum_fin11, hQobj,
        (ceEpsCoord 3).hasFDerivAt.fderiv, hQeq_fderiv, hQineq_fderiv,
        ce_fderiv_ineq_at_z0 _ hz₀_val.1, ceMu, ceLam]
      ring
  have hstrict : Q.HasStrictComplementarity z₀ (ceLam θ) := by
    rw [NonlinearProgram.hasStrictComplementarity_iff_ineqCon]
    intro j hj
    cases j with
    | inr e => exact Empty.elim e
    | inl j =>
        fin_cases j <;> simp [Q, ceP, ceIneq, cePoly, ceLam, hz₀_val] at hj ⊢ <;> linarith
  have hlicq : Q.HasLICQ z₀ := by
    rw [NonlinearProgram.hasLICQ_iff_forall_sum_eq_zero]
    intro μ lam hinact hsum
    have h0 : lam (Sum.inl 0) = 0 := hinact (Sum.inl 0) (by
      simp [Q, NonlinearProgram.mem_activeSet_iff, ceP, ceIneq, hz₀_val]; norm_num)
    have h1 : lam (Sum.inl 1) = 0 := hinact (Sum.inl 1) (by
      simp [Q, NonlinearProgram.mem_activeSet_iff, ceP, ceIneq, hz₀_val]; norm_num)
    have h2 : lam (Sum.inl 2) = 0 := hinact (Sum.inl 2) (by
      simp [Q, NonlinearProgram.mem_activeSet_iff, ceP, ceIneq, hz₀_val]; norm_num)
    have h4 : lam (Sum.inl 4) = 0 := hinact (Sum.inl 4) (by
      simp [Q, NonlinearProgram.mem_activeSet_iff, ceP, ceIneq, hz₀_val]; norm_num)
    have h6 : lam (Sum.inl 6) = 0 := hinact (Sum.inl 6) (by
      simp [Q, NonlinearProgram.mem_activeSet_iff, ceP, ceIneq, hz₀_val])
    have h8 : lam (Sum.inl 8) = 0 := hinact (Sum.inl 8) (by
      simp [Q, NonlinearProgram.mem_activeSet_iff, ceP, ceIneq, hz₀_val])
    have h10 : lam (Sum.inl 10) = 0 := hinact (Sum.inl 10) (by
      simp [Q, NonlinearProgram.mem_activeSet_iff, ceP, ceIneq, hz₀_val])
    have heval : ∀ d : NLPDecision 1 3,
        μ (Sum.inr 0) * ceEpsCoord 0 d + μ (Sum.inr 1) * ceEpsCoord 1 d +
          μ (Sum.inr 2) * ceEpsCoord 2 d +
          lam (Sum.inl 3) * ceUCoord 1 d + lam (Sum.inl 5) * ceUCoord 2 d +
          lam (Sum.inl 7) * (ceEpsCoord 1 d + 4 * ceUCoord 0 d) +
          lam (Sum.inl 9) * (ceEpsCoord 3 d - 2 * ceUCoord 0 d - ceUCoord 1 d - ceUCoord 2 d) =
          0 := by
      intro d
      have hd := congr_arg (fun L : StrongDual ℝ (NLPDecision 1 3) ↦ L d) hsum
      simp [Fintype.sum_sum_type, Fin.sum_univ_three, sum_fin11, hQeq_fderiv, hQineq_fderiv,
        ce_fderiv_ineq_at_z0 _ hz₀_val.1, h0, h1, h2, h4, h6, h8, h10] at hd
      linarith
    have he3 := heval ((![ceVec1 0, ceVec1 0, ceVec1 0], ![0, 0, 0, 1]))
    have hu0 := heval ((![ceVec1 1, ceVec1 0, ceVec1 0], ![0, 0, 0, 0]))
    have hu1 := heval ((![ceVec1 0, ceVec1 1, ceVec1 0], ![0, 0, 0, 0]))
    have hu2 := heval ((![ceVec1 0, ceVec1 0, ceVec1 1], ![0, 0, 0, 0]))
    have he0 := heval ((![ceVec1 0, ceVec1 0, ceVec1 0], ![1, 0, 0, 0]))
    have he1 := heval ((![ceVec1 0, ceVec1 0, ceVec1 0], ![0, 1, 0, 0]))
    have he2 := heval ((![ceVec1 0, ceVec1 0, ceVec1 0], ![0, 0, 1, 0]))
    simp [ceUCoord_apply, ceEpsCoord_apply, ceVec1] at he3 hu0 hu1 hu2 he0 he1 he2
    refine ⟨?_, ?_⟩
    · ext i; cases i with
      | inl e => exact Empty.elim e
      | inr k => fin_cases k <;> simp <;> linarith
    · ext j; cases j with
      | inr e => exact Empty.elim e
      | inl j => fin_cases j <;> simp [h0, h1, h2, h4, h6, h8, h10] <;> linarith
  have hssosc : Q.HasSSOSC z₀ (ceMu θ) (ceLam θ) := by
    rw [NonlinearProgram.hasSSOSC_iff]
    intro p hp hne
    rw [NonlinearProgram.mem_activeKernel_iff] at hp
    have he0 : ceEpsCoord 0 p = 0 := by simpa [hQeq_fderiv] using hp.1 (Sum.inr 0)
    have he1 : ceEpsCoord 1 p = 0 := by simpa [hQeq_fderiv] using hp.1 (Sum.inr 1)
    have he2 : ceEpsCoord 2 p = 0 := by simpa [hQeq_fderiv] using hp.1 (Sum.inr 2)
    have ha3 : ceUCoord 1 p = 0 := by
      simpa [hQineq_fderiv, ce_fderiv_ineq_at_z0 _ hz₀_val.1] using hp.2 (Sum.inl 3) (by
        simp [Q, NonlinearProgram.mem_activeSet_iff, ceP, ceIneq, hz₀_val])
    have ha5 : ceUCoord 2 p = 0 := by
      simpa [hQineq_fderiv, ce_fderiv_ineq_at_z0 _ hz₀_val.1] using hp.2 (Sum.inl 5) (by
        simp [Q, NonlinearProgram.mem_activeSet_iff, ceP, ceIneq, hz₀_val])
    have ha7 : ceEpsCoord 1 p + 4 * ceUCoord 0 p = 0 := by
      simpa [hQineq_fderiv, ce_fderiv_ineq_at_z0 _ hz₀_val.1] using hp.2 (Sum.inl 7) (by
        simp [Q, NonlinearProgram.mem_activeSet_iff, ceP, ceIneq, cePoly, hz₀_val])
    have ha9 : ceEpsCoord 3 p - 2 * ceUCoord 0 p - ceUCoord 1 p - ceUCoord 2 p = 0 := by
      simpa [hQineq_fderiv, ce_fderiv_ineq_at_z0 _ hz₀_val.1] using hp.2 (Sum.inl 9) (by
        simp [Q, NonlinearProgram.mem_activeSet_iff, ceP, ceIneq, hz₀_val]; norm_num)
    exfalso
    apply hne
    refine Prod.ext ?_ ?_
    · ext k j; fin_cases j; fin_cases k
      · change ceUCoord 0 p = 0; linarith
      · change ceUCoord 1 p = 0; linarith
      · change ceUCoord 2 p = 0; linarith
    · ext k; fin_cases k
      · change ceEpsCoord 0 p = 0; linarith
      · change ceEpsCoord 1 p = 0; linarith
      · change ceEpsCoord 2 p = 0; linarith
      · change ceEpsCoord 3 p = 0; linarith
  have hcont_pi1 : ContinuousAt (fun η : Fin 3 → ℝ ↦ η 1) 0 :=
    (continuous_apply (1 : Fin 3)).continuousAt
  have hcont_u0 : ContinuousAt (fun η : Fin 3 → ℝ ↦ ceU0Branch (η 1)) 0 :=
    ContinuousAt.comp (f := fun η : Fin 3 → ℝ ↦ η 1) (g := ceU0Branch)
      (by simpa using ceU0Branch_hasStrictDerivAt.hasDerivAt.continuousAt) hcont_pi1
  have hcont : ContinuousAt (ceZParam θ) 0 := by
    refine ContinuousAt.prodMk (continuousAt_pi.2 fun k ↦ ?_) (continuousAt_pi.2 fun k ↦ ?_)
    · fin_cases k
      · exact ceToVec1CLM.continuous.continuousAt.comp hcont_u0
      · exact continuousAt_const
      · exact continuousAt_const
    · fin_cases k
      · exact (continuous_apply (0 : Fin 3)).continuousAt
      · exact (continuous_apply (1 : Fin 3)).continuousAt
      · exact (continuous_apply (2 : Fin 3)).continuousAt
      · exact ((hcont_u0.sub continuousAt_const).pow 2).add continuousAt_const
  have hloc : ∀ᶠ η in 𝓝 (0 : Fin 3 → ℝ),
      IsEqconsLocalMinimizer ceFd ceU ceH ceHBound 1 θ ceX0 2 η (ceZParam θ η) := by
    have hinv_ev : ∀ᶠ η in 𝓝 (0 : Fin 3 → ℝ), cePoly (ceU0Branch (η 1)) = η 1 :=
      hcont_pi1.eventually ceU0Branch_eventually_right_inverse
    have hrange_ev : ∀ᶠ η in 𝓝 (0 : Fin 3 → ℝ),
        3 / 2 < ceU0Branch (η 1) ∧ ceU0Branch (η 1) < 5 / 2 := by
      have hopen : IsOpen (Set.Ioo (3 / 2 : ℝ) (5 / 2)) := isOpen_Ioo
      exact hcont_u0.eventually (hopen.mem_nhds (by
        change ceU0Branch 0 ∈ Set.Ioo (3 / 2 : ℝ) (5 / 2)
        rw [ceU0Branch_zero]; constructor <;> norm_num))
    have hη02_ev : ∀ᶠ η in 𝓝 (0 : Fin 3 → ℝ), -1 < η 0 ∧ -1 < η 2 ∧ η 2 < 1 := by
      have hopen : IsOpen {η : Fin 3 → ℝ | -1 < η 0 ∧ -1 < η 2 ∧ η 2 < 1} :=
        (isOpen_lt continuous_const (continuous_apply 0)).inter
          ((isOpen_lt continuous_const (continuous_apply 2)).inter
            (isOpen_lt (continuous_apply 2) continuous_const))
      exact hopen.mem_nhds (by norm_num)
    filter_upwards [hinv_ev, hrange_ev, hη02_ev] with η hinv hrange hη02
    rw [isEqconsLocalMinimizer_iff]
    refine ⟨?_, ?_⟩
    · rw [mem_eqconsFeasibleSet_iff, isEqconsFeasible_iff, isAdmissibleControl_iff]
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro k; fin_cases k
        · change -1 ≤ ceU0Branch (η 1) ∧ ceU0Branch (η 1) ≤ 3
          constructor <;> linarith
        · change -1 ≤ (-1 : ℝ) ∧ (-1 : ℝ) ≤ 3; norm_num
        · change -1 ≤ (-1 : ℝ) ∧ (-1 : ℝ) ≤ 3; norm_num
      · intro k₁ k₂ hk₁ hk₁₂
        fin_cases k₁ <;> fin_cases k₂ <;> simp [ceZParam] at hk₁ hk₁₂ ⊢
        nlinarith [sq_nonneg (ceU0Branch (η 1) - 1)]
      · intro k j; fin_cases j; fin_cases k <;> dsimp only
        · change (ceH 0 (stateTrajectory ceFd ceX0 (ceZParam θ η).1 0)).ofLp 0 ≤
            (ceHBound 0).ofLp 0 + 1 * (ceZParam θ η).2 0
          rw [(ceH_state_zero (ceZParam θ η).1).1, (ceH_state_zero (ceZParam θ η).1).2]
          simp [ceZParam]; linarith
        · change (ceH 1 (stateTrajectory ceFd ceX0 (ceZParam θ η).1 1)).ofLp 0 ≤
            (ceHBound 1).ofLp 0 + 1 * (ceZParam θ η).2 1
          rw [(ceH_state_one (ceZParam θ η).1).1, (ceH_state_one (ceZParam θ η).1).2]
          simp [ceZParam, ceVec1, hinv]
        · change (ceH 2 (stateTrajectory ceFd ceX0 (ceZParam θ η).1 2)).ofLp 0 ≤
            (ceHBound 2).ofLp 0 + 1 * (ceZParam θ η).2 2
          rw [(ceH_state_two (ceZParam θ η).1).1, (ceH_state_two (ceZParam θ η).1).2]
          simp [ceZParam]; linarith
        · change (ceH 3 (stateTrajectory ceFd ceX0 (ceZParam θ η).1 3)).ofLp 0 ≤
            (ceHBound 3).ofLp 0 + 1 * (ceZParam θ η).2 3
          rw [(ceH_state_three (ceZParam θ η).1).1, (ceH_state_three (ceZParam θ η).1).2]
          simp [ceZParam, ceVec1]
      · intro k hk; fin_cases k <;> simp [ceZParam] at hk ⊢
    · rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff]
      have hnbhd : {w : NLPDecision 1 3 | 3 / 2 < ceUCoord 0 w} ∈ 𝓝 (ceZParam θ η) :=
        (isOpen_lt continuous_const (ceUCoord 0).continuous).mem_nhds
          (by simpa [ceZParam, ceUCoord_apply, ceVec1] using hrange.1)
      filter_upwards [hnbhd] with w hw_nbhd hw_feas
      rw [mem_eqconsFeasibleSet_iff, isEqconsFeasible_iff, isAdmissibleControl_iff] at hw_feas
      have hu1 : -1 ≤ (w.1 1).ofLp 0 := (hw_feas.1 1).1
      have hu2 : -1 ≤ (w.1 2).ofLp 0 := (hw_feas.1 2).1
      have he1 : w.2 1 = η 1 := hw_feas.2.2.2 1 (by decide)
      have hs1 : (ceH 1 (stateTrajectory ceFd ceX0 w.1 1)).ofLp 0 ≤
          (ceHBound 1).ofLp 0 + 1 * w.2 1 := hw_feas.2.2.1 1 0
      have hs3 : (ceH 3 (stateTrajectory ceFd ceX0 w.1 3)).ofLp 0 ≤
          (ceHBound 3).ofLp 0 + 1 * w.2 3 := hw_feas.2.2.1 3 0
      rw [(ceH_state_one w.1).1, (ceH_state_one w.1).2] at hs1
      rw [(ceH_state_three w.1).1, (ceH_state_three w.1).2] at hs3
      have ha : 3 / 2 < ceU0Branch (η 1) := hrange.1
      have hb : 3 / 2 < (w.1 0).ofLp 0 := hw_nbhd
      have hp_le : cePoly ((w.1 0).ofLp 0) ≤ cePoly (ceU0Branch (η 1)) := by linarith
      have hfac : cePoly ((w.1 0).ofLp 0) - cePoly (ceU0Branch (η 1)) =
          (ceU0Branch (η 1) - (w.1 0).ofLp 0) *
            ((ceU0Branch (η 1)) ^ 2 + ceU0Branch (η 1) * (w.1 0).ofLp 0 +
              ((w.1 0).ofLp 0) ^ 2 - 2 * (ceU0Branch (η 1) + (w.1 0).ofLp 0)) := by
        unfold cePoly; ring
      have hpos : 0 < (ceU0Branch (η 1)) ^ 2 + ceU0Branch (η 1) * (w.1 0).ofLp 0 +
          ((w.1 0).ofLp 0) ^ 2 - 2 * (ceU0Branch (η 1) + (w.1 0).ofLp 0) := by
        nlinarith [sq_nonneg (ceU0Branch (η 1) - 3 / 2),
          sq_nonneg ((w.1 0).ofLp 0 - 3 / 2)]
      have hu0_ge : ceU0Branch (η 1) ≤ (w.1 0).ofLp 0 := by nlinarith
      change eqconsCost 2 θ (ceZParam θ η) ≤ eqconsCost 2 θ w
      rw [ceP_eqconsCost, ceP_eqconsCost]
      simp only [ceEpsCoord_apply, ceZParam, Matrix.cons_val_three, Matrix.tail_cons,
        Matrix.head_cons]
      nlinarith
  refine ⟨rfl, ceP_feasibleSet θ, ?_, ?_, ?_, hkkt, hstrict, hlicq, hssosc, hcont, hloc⟩
  · rw [hQobj]; exact (ceEpsCoord 3).contDiff.contDiffAt
  · intro i; cases i with
    | inl e => exact Empty.elim e
    | inr k => exact (ceEpsCoord ⟨(k : ℕ), by omega⟩).contDiff.contDiffAt
  · intro j; cases j with
    | inr e => exact Empty.elim e
    | inl j => exact (ce_contDiff_ineq j).contDiffAt

private lemma ce_assumptionSens : AssumptionSens 3 2 ceZParam 1 := by
  rw [assumptionSens_def]
  refine ⟨zero_lt_one, fun θ _hθ i hi k ↦ ?_⟩
  have hi3 : i = 3 := by
    fin_cases i
    · simp at hi
    · simp at hi
    · simp at hi
    · rfl
  subst hi3
  fin_cases k
  · refine ⟨0, ?_, by norm_num⟩
    have hfun : (fun s : ℝ ↦ (ceZParam θ (etaCoord ⟨0, by decide⟩ s)).2 3) = fun _ ↦ 2 := by
      ext s; simp [ceZParam, etaCoord_apply, ceU0Branch_zero]; norm_num
    change HasDerivWithinAt (fun s : ℝ ↦ (ceZParam θ (etaCoord ⟨0, by decide⟩ s)).2 3) _ _ _
    rw [hfun]
    exact hasDerivWithinAt_const 0 (Set.Ioi 0) (2 : ℝ)
  · refine ⟨-1 / 2, ?_, by norm_num⟩
    have hfun : (fun s : ℝ ↦ (ceZParam θ (etaCoord ⟨1, by decide⟩ s)).2 3) =
        fun s ↦ (ceU0Branch s - 1) ^ 2 + 1 := by
      ext s; simp [ceZParam, etaCoord_apply]
    change HasDerivWithinAt (fun s : ℝ ↦ (ceZParam θ (etaCoord ⟨1, by decide⟩ s)).2 3) _ _ _
    rw [hfun]
    have hsub : HasDerivAt (fun s : ℝ ↦ ceU0Branch s - 1) (-1 / 4) 0 :=
      ceU0Branch_hasStrictDerivAt.hasDerivAt.sub_const 1
    have hsq := (hsub.pow 2).add_const (1 : ℝ)
    have hderiv : HasDerivAt (fun s : ℝ ↦ (ceU0Branch s - 1) ^ 2 + 1) (-1 / 2) 0 := by
      convert hsq using 1
      rw [ceU0Branch_zero]
      norm_num
    exact hderiv.hasDerivWithinAt
  · refine ⟨0, ?_, by norm_num⟩
    have hfun : (fun s : ℝ ↦ (ceZParam θ (etaCoord ⟨2, by decide⟩ s)).2 3) = fun _ ↦ 2 := by
      ext s; simp [ceZParam, etaCoord_apply, ceU0Branch_zero]; norm_num
    change HasDerivWithinAt (fun s : ℝ ↦ (ceZParam θ (etaCoord ⟨2, by decide⟩ s)).2 3) _ _ _
    rw [hfun]
    exact hasDerivWithinAt_const 0 (Set.Ioi 0) (2 : ℝ)

private lemma ce_exists_low_cost_nlp_feasible {θ : ℝ} (hθ : 1 < θ) :
    ∃ z : NLPDecision 1 3,
      IsNLPFeasible ceFd ceU ceH ceHBound 1 ceX0 z ∧ nlpCost θ z < 2 := by
  let δ : ℝ := 1 / (5 * θ ^ 2)
  have hθ2 : 1 < θ ^ 2 := by nlinarith
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt1 : δ < 1 := by
    rw [div_lt_one (by positivity)]
    nlinarith
  let e1 : ℝ := cePoly δ
  let e3 : ℝ := (δ - 1) ^ 2 + 1
  let z : NLPDecision 1 3 := (![ceVec1 δ, ceVec1 (-1), ceVec1 (-1)], ![0, e1, e1, e3])
  have he1_pos : 0 < e1 := by
    unfold e1 cePoly
    have hsq : 0 < δ ^ 2 := sq_pos_of_pos hδ_pos
    nlinarith
  have he1_le_e3 : e1 ≤ e3 := by
    unfold e1 e3 cePoly
    have hfac : ((δ - 1) ^ 2 + 1) - δ ^ 2 * (2 - δ) = (1 - δ) * (2 - δ ^ 2) := by ring
    have hpos : 0 ≤ (1 - δ) * (2 - δ ^ 2) := by nlinarith
    linarith
  have hfeas : IsNLPFeasible ceFd ceU ceH ceHBound 1 ceX0 z := by
    rw [isNLPFeasible_iff, isAdmissibleControl_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro k
      fin_cases k
      · change -1 ≤ δ ∧ δ ≤ 3; constructor <;> linarith
      · change -1 ≤ (-1 : ℝ) ∧ (-1 : ℝ) ≤ 3; norm_num
      · change -1 ≤ (-1 : ℝ) ∧ (-1 : ℝ) ≤ 3; norm_num
    · intro k; fin_cases k <;> simp [z] <;> linarith
    · intro k₁ k₂ hk₁₂
      fin_cases k₁ <;> fin_cases k₂ <;> simp [z] at hk₁₂ ⊢ <;> linarith
    · intro k j; fin_cases j; fin_cases k <;> dsimp only
      · change (ceH 0 (stateTrajectory ceFd ceX0 z.1 0)).ofLp 0 ≤ (ceHBound 0).ofLp 0 + 1 * z.2 0
        rw [(ceH_state_zero z.1).1, (ceH_state_zero z.1).2]; simp [z]
      · change (ceH 1 (stateTrajectory ceFd ceX0 z.1 1)).ofLp 0 ≤ (ceHBound 1).ofLp 0 + 1 * z.2 1
        rw [(ceH_state_one z.1).1, (ceH_state_one z.1).2]; simp [z, ceVec1, e1]
      · change (ceH 2 (stateTrajectory ceFd ceX0 z.1 2)).ofLp 0 ≤ (ceHBound 2).ofLp 0 + 1 * z.2 2
        rw [(ceH_state_two z.1).1, (ceH_state_two z.1).2]; simp [z]; linarith
      · change (ceH 3 (stateTrajectory ceFd ceX0 z.1 3)).ofLp 0 ≤ (ceHBound 3).ofLp 0 + 1 * z.2 3
        rw [(ceH_state_three z.1).1, (ceH_state_three z.1).2]; simp [z, ceVec1, e3]
  have hcost : nlpCost θ z < 2 := by
    rw [nlpCost_apply, Fin.sum_univ_four]
    simp only [z, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, mul_zero, zero_add]
    have hpow0 : θ ^ (3 - (3 : Fin 4).val) = 1 := by norm_num
    have hpow1 : θ ^ (3 - (2 : Fin 4).val) = θ := by norm_num
    have hpow2 : θ ^ (3 - (1 : Fin 4).val) = θ ^ 2 := by norm_num
    rw [hpow0, hpow1, hpow2, one_mul]
    have he1_le : e1 ≤ 2 * δ ^ 2 := by
      unfold e1 cePoly
      have h3 : 0 < δ ^ 3 := pow_pos hδ_pos 3
      linarith
    have hterm : θ ^ 2 * e1 + θ * e1 + δ ^ 2 ≤ (2 * θ ^ 2 + 2 * θ + 1) * δ ^ 2 := by
      nlinarith
    have hcoef : 2 * θ ^ 2 + 2 * θ + 1 < 5 * θ ^ 2 := by nlinarith
    have hprod : (5 * θ ^ 2) * δ ^ 2 = δ := by
      unfold δ
      field_simp
    have hsmall : θ ^ 2 * e1 + θ * e1 + δ ^ 2 < δ := by
      have hlt : (2 * θ ^ 2 + 2 * θ + 1) * δ ^ 2 < (5 * θ ^ 2) * δ ^ 2 :=
        mul_lt_mul_of_pos_right hcoef (sq_pos_of_pos hδ_pos)
      linarith
    have he3_eq : e3 = 2 - 2 * δ + δ ^ 2 := by unfold e3; ring
    linarith
  exact ⟨z, hfeas, hcost⟩

private lemma counterexample_literal_lemmas_and_thm_main_aux {κ : ℕ} (hκ : κ = 2) (hle : κ ≤ 3) :
    ∃ (zParam : ℝ → (Fin (κ + 1) → ℝ) → NLPDecision 1 3)
      (μParam : ℝ → Empty ⊕ Fin (κ + 1) → ℝ)
      (lamIneqParam : ℝ → Fin 11 ⊕ Empty → ℝ)
      (L : ℝ),
      AssumptionSSC 3 hle ceFd ceU ceH ceHBound 1 ceX0 ceP zParam μParam lamIneqParam ∧
      AssumptionSens 3 κ zParam L ∧
      (∀ θ > 1, IsEqconsGlobalMinimizer ceFd ceU ceH ceHBound 1 θ ceX0 κ 0 (zParam θ 0)) ∧
      (∀ θ > 1,
        (∃ z₈ : NLPDecision 1 3,
          IsExactOcpGlobalMinimizer ceFd ceU ceH ceHBound 1 θ ceX0 κ z₈ ∧
          IsExactOcpLocalMinimizer ceFd ceU ceH ceHBound 1 θ ceX0 κ z₈ ∧
          ¬ IsEqconsGlobalMinimizer ceFd ceU ceH ceHBound 1 θ ceX0 κ 0 z₈ ∧
          ¬ IsEqconsLocalMinimizer ceFd ceU ceH ceHBound 1 θ ceX0 κ 0 z₈ ∧
          ¬ IsNLPGlobalMinimizer ceFd ceU ceH ceHBound 1 θ ceX0 z₈) ∧
        (∃ z₆ : NLPDecision 1 3,
          IsNLPGlobalMinimizer ceFd ceU ceH ceHBound 1 θ ceX0 z₆ ∧
          ¬ IsDCOCGlobalOptimizer ceFd ceU ceH ceHBound ceX0 z₆.1)) := by
  subst hκ
  have hU_compact : IsCompact ceU := by
    have hset : ceU = ceToVec1CLM '' Set.Icc (-1 : ℝ) 3 := by
      ext u
      constructor
      · intro hu
        refine ⟨u.ofLp 0, hu, ?_⟩
        ext i; fin_cases i; rfl
      · rintro ⟨r, hr, rfl⟩; exact hr
    rw [hset]
    exact isCompact_Icc.image ceToVec1CLM.continuous
  let K : Set (Fin 3 → EuclideanSpace ℝ (Fin 1)) := Set.pi Set.univ fun _ ↦ ceU
  have hK_compact : IsCompact K := isCompact_univ_pi fun _ ↦ hU_compact
  have hK_nonempty : K.Nonempty := ⟨fun _ ↦ ceVec1 0, fun _ _ ↦ by simp [ceU, ceVec1]⟩
  refine ⟨ceZParam, ceMu, ceLam, 1, ce_assumptionSSC, ce_assumptionSens, ?_, ?_⟩
  · intro θ hθ
    rw [isEqconsGlobalMinimizer_iff]
    have hz7 := isEqconsFeasible_zero_of_assumptionSSC (show (2 : ℕ) ≤ 3 by omega)
      ce_assumptionSSC hθ
    refine ⟨(mem_eqconsFeasibleSet_iff ceFd ceU ceH ceHBound 1 ceX0 2 0 _).2 hz7,
      fun w hw ↦ ?_⟩
    rw [mem_eqconsFeasibleSet_iff] at hw
    have hge := ce_eqcons_cost_ge_two θ hw
    have hval : eqconsCost 2 θ (ceZParam θ 0) = 2 := by
      rw [ceP_eqconsCost, ceEpsCoord_apply]
      simp [ceZParam, ceU0Branch_zero]; norm_num
    change eqconsCost 2 θ (ceZParam θ 0) ≤ eqconsCost 2 θ w
    linarith
  · intro θ hθ
    obtain ⟨zLow, hzLow_feas, hzLow_cost⟩ := ce_exists_low_cost_nlp_feasible hθ
    have hθ_pos : 0 < θ := by linarith
    -- Part 1: Compactness produces a global minimizer `z₈` of Problem (8) with cost `< 2`
    let eps8 : (Fin 3 → EuclideanSpace ℝ (Fin 1)) → (Fin 4 → ℝ) := fun u ↦
      ![0, max 0 (cePoly ((u 0).ofLp 0)), 0,
        ((u 0).ofLp 0 - 1) ^ 2 + 1 + ((u 1).ofLp 0 + 1) + ((u 2).ofLp 0 + 1)]
    let J8 : (Fin 3 → EuclideanSpace ℝ (Fin 1)) → ℝ := fun u ↦
      exactOcpCost 2 θ (u, eps8 u)
    have hcoord : ∀ k : Fin 3, Continuous (fun u : Fin 3 → EuclideanSpace ℝ (Fin 1) ↦
        (u k).ofLp 0) := fun k ↦
      (continuous_apply (0 : Fin 1)).comp
        ((EuclideanSpace.equiv (Fin 1) ℝ).continuous.comp (continuous_apply k))
    have hJ8_cont : Continuous J8 := by
      have heps8_cont : Continuous eps8 := by
        refine continuous_pi fun k ↦ ?_
        fin_cases k
        · exact continuous_const
        · exact continuous_const.max
            (((hcoord 0).pow 2).mul (continuous_const.sub (hcoord 0)))
        · exact continuous_const
        · exact (((((hcoord 0).sub continuous_const).pow 2).add continuous_const).add
            ((hcoord 1).add continuous_const)).add ((hcoord 2).add continuous_const)
      have hcost_cont : Continuous (exactOcpCost (n_u := 1) (N := 3) 2 θ) := by
        have heq : exactOcpCost (n_u := 1) (N := 3) 2 θ = fun z ↦
            (θ ^ 3 * |z.2 0| + θ ^ 2 * |z.2 1| + θ ^ 1 * |z.2 2|) + θ ^ 0 * z.2 3 := by
          ext z
          rw [exactOcpCost_apply, phiCost_apply]
          have h1 : Finset.univ.filter (fun i : Fin 4 ↦ (i : ℕ) ≤ 2) = {(0 : Fin 4), 1, 2} := by
            decide
          have h2 : Finset.univ.filter (fun i : Fin 4 ↦ 2 < (i : ℕ)) = {(3 : Fin 4)} := by
            decide
          rw [h1, h2]
          simp [Finset.sum_insert, add_assoc]
        rw [heq]
        refine (((continuous_const.mul (continuous_abs.comp
            ((continuous_apply (0 : Fin 4)).comp continuous_snd))).add
          (continuous_const.mul (continuous_abs.comp
            ((continuous_apply (1 : Fin 4)).comp continuous_snd)))).add
          (continuous_const.mul (continuous_abs.comp
            ((continuous_apply (2 : Fin 4)).comp continuous_snd)))).add
          (continuous_const.mul ((continuous_apply (3 : Fin 4)).comp continuous_snd))
      exact hcost_cont.comp (continuous_id.prodMk heps8_cont)
    obtain ⟨u8, hu8_K, hu8_min⟩ := hK_compact.exists_isMinOn hK_nonempty hJ8_cont.continuousOn
    let z8 : NLPDecision 1 3 := (u8, eps8 u8)
    have hz8_feas_fn : ∀ u ∈ K, IsExactOcpFeasible ceFd ceU ceH ceHBound 1 ceX0 2 (u, eps8 u) := by
      intro u hu
      rw [isExactOcpFeasible_iff, isAdmissibleControl_iff]
      refine ⟨fun k ↦ hu k (Set.mem_univ k), ?_, ?_⟩
      · intro k₁ k₂ hk₁ hk₁₂
        have hu1 : -1 ≤ (u 1).ofLp 0 := (hu 1 (Set.mem_univ 1)).1
        have hu2 : -1 ≤ (u 2).ofLp 0 := (hu 2 (Set.mem_univ 2)).1
        fin_cases k₁ <;> fin_cases k₂ <;> simp [eps8] at hk₁ hk₁₂ ⊢
        nlinarith [sq_nonneg ((u 0).ofLp 0 - 1)]
      · intro k j; fin_cases j; fin_cases k <;> dsimp only
        · change (ceH 0 (stateTrajectory ceFd ceX0 u 0)).ofLp 0 ≤
            (ceHBound 0).ofLp 0 + 1 * eps8 u 0
          rw [(ceH_state_zero u).1, (ceH_state_zero u).2]; simp [eps8]
        · change (ceH 1 (stateTrajectory ceFd ceX0 u 1)).ofLp 0 ≤
            (ceHBound 1).ofLp 0 + 1 * eps8 u 1
          rw [(ceH_state_one u).1, (ceH_state_one u).2]; simp [eps8]
        · change (ceH 2 (stateTrajectory ceFd ceX0 u 2)).ofLp 0 ≤
            (ceHBound 2).ofLp 0 + 1 * eps8 u 2
          rw [(ceH_state_two u).1, (ceH_state_two u).2]; simp [eps8]
        · change (ceH 3 (stateTrajectory ceFd ceX0 u 3)).ofLp 0 ≤
            (ceHBound 3).ofLp 0 + 1 * eps8 u 3
          rw [(ceH_state_three u).1, (ceH_state_three u).2]; simp [eps8]
    have hz8_glob : IsExactOcpGlobalMinimizer ceFd ceU ceH ceHBound 1 θ ceX0 2 z8 := by
      rw [isExactOcpGlobalMinimizer_iff]
      refine ⟨(mem_exactOcpFeasibleSet_iff ceFd ceU ceH ceHBound 1 ceX0 2 z8).2
        (hz8_feas_fn u8 hu8_K), fun w hw ↦ ?_⟩
      rw [mem_exactOcpFeasibleSet_iff, isExactOcpFeasible_iff, isAdmissibleControl_iff] at hw
      have hwK : w.1 ∈ K := fun k _ ↦ hw.1 k
      have h1 : J8 u8 ≤ J8 w.1 := hu8_min hwK
      have h2 : exactOcpCost 2 θ (w.1, eps8 w.1) ≤ exactOcpCost 2 θ w := by
        rw [exactOcpCost_apply, exactOcpCost_apply, phiCost_apply, phiCost_apply]
        have hfilt1 : Finset.univ.filter (fun i : Fin 4 ↦ 2 < (i : ℕ)) = {(3 : Fin 4)} := by
          decide
        have hfilt2 : Finset.univ.filter (fun i : Fin 4 ↦ (i : ℕ) ≤ 2) =
            {(0 : Fin 4), 1, 2} := by decide
        rw [hfilt1, hfilt2, Finset.sum_singleton, Finset.sum_singleton]
        simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
          Fin.reduceEq, or_self, not_false_eq_true, Finset.sum_singleton, eps8,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
          Matrix.head_cons, Matrix.tail_cons, abs_zero, mul_zero, zero_add]
        have hs1 : (ceH 1 (stateTrajectory ceFd ceX0 w.1 1)).ofLp 0 ≤
            (ceHBound 1).ofLp 0 + 1 * w.2 1 := hw.2.2 1 0
        have hs3 : (ceH 3 (stateTrajectory ceFd ceX0 w.1 3)).ofLp 0 ≤
            (ceHBound 3).ofLp 0 + 1 * w.2 3 := hw.2.2 3 0
        rw [(ceH_state_one w.1).1, (ceH_state_one w.1).2] at hs1
        rw [(ceH_state_three w.1).1, (ceH_state_three w.1).2] at hs3
        have habs1 : |max 0 (cePoly ((w.1 0).ofLp 0))| ≤ |w.2 1| := by
          rw [abs_of_nonneg (le_max_left _ _)]
          exact max_le (abs_nonneg _) (le_trans (by linarith) (le_abs_self _))
        have ht0 : 0 ≤ θ ^ (3 - (0 : Fin 4).val) * |w.2 0| :=
          mul_nonneg (pow_nonneg hθ_pos.le _) (abs_nonneg _)
        have ht2 : 0 ≤ θ ^ (3 - (2 : Fin 4).val) * |w.2 2| :=
          mul_nonneg (pow_nonneg hθ_pos.le _) (abs_nonneg _)
        have ht1 : θ ^ (3 - (1 : Fin 4).val) * |max 0 (cePoly ((w.1 0).ofLp 0))| ≤
            θ ^ (3 - (1 : Fin 4).val) * |w.2 1| :=
          mul_le_mul_of_nonneg_left habs1 (pow_nonneg hθ_pos.le _)
        have hpow3 : θ ^ (3 - (3 : Fin 4).val) = 1 := by norm_num
        rw [hpow3, one_mul, one_mul]
        linarith
      exact le_trans h1 h2
    have hz8_loc : IsExactOcpLocalMinimizer ceFd ceU ceH ceHBound 1 θ ceX0 2 z8 := by
      have hg := (isExactOcpGlobalMinimizer_iff ceFd ceU ceH ceHBound 1 θ ceX0 2 z8).1 hz8_glob
      exact (isExactOcpLocalMinimizer_iff ceFd ceU ceH ceHBound 1 θ ceX0 2 z8).2
        ⟨hg.1, hg.2.isLocalMinOn⟩
    have hz8_cost_lt2 : exactOcpCost 2 θ z8 < 2 := by
      have hzLow8 : zLow ∈ exactOcpFeasibleSet 3 ceFd ceU ceH ceHBound 1 ceX0 2 :=
        nlpFeasibleSet_subset_exactOcpFeasibleSet 3 ceFd ceU ceH ceHBound 1 ceX0 2
          ((mem_nlpFeasibleSet_iff ceFd ceU ceH ceHBound 1 ceX0 zLow).2 hzLow_feas)
      have hle : exactOcpCost 2 θ z8 ≤ exactOcpCost 2 θ zLow :=
        ((isExactOcpGlobalMinimizer_iff ceFd ceU ceH ceHBound 1 θ ceX0 2 z8).1 hz8_glob).2 hzLow8
      rw [← nlpCost_eq_exactOcpCost_of_isNLPFeasible hzLow_feas 2 θ] at hle
      linarith
    have hz8_not_feas7 : ¬ IsEqconsFeasible ceFd ceU ceH ceHBound 1 ceX0 2 0 z8 := by
      intro hf7
      have hge := ce_eqcons_cost_ge_two θ hf7
      rw [exactOcpCost_eq_eqconsCost_of_isEqconsFeasible_zero hf7 θ] at hz8_cost_lt2
      linarith
    have hz8_not_glob7 : ¬ IsEqconsGlobalMinimizer ceFd ceU ceH ceHBound 1 θ ceX0 2 0 z8 := by
      intro h7
      exact hz8_not_feas7 ((mem_eqconsFeasibleSet_iff ceFd ceU ceH ceHBound 1 ceX0 2 0 z8).1
        ((isEqconsGlobalMinimizer_iff ceFd ceU ceH ceHBound 1 θ ceX0 2 0 z8).1 h7).1)
    have hz8_not_loc7 : ¬ IsEqconsLocalMinimizer ceFd ceU ceH ceHBound 1 θ ceX0 2 0 z8 := by
      intro h7
      exact hz8_not_feas7 ((mem_eqconsFeasibleSet_iff ceFd ceU ceH ceHBound 1 ceX0 2 0 z8).1
        ((isEqconsLocalMinimizer_iff ceFd ceU ceH ceHBound 1 θ ceX0 2 0 z8).1 h7).1)
    have hz8_not_glob6 : ¬ IsNLPGlobalMinimizer ceFd ceU ceH ceHBound 1 θ ceX0 z8 := by
      intro h6
      have hfeas6 : IsNLPFeasible ceFd ceU ceH ceHBound 1 ceX0 z8 :=
        (mem_nlpFeasibleSet_iff ceFd ceU ceH ceHBound 1 ceX0 z8).1
          ((isNLPGlobalMinimizer_iff ceFd ceU ceH ceHBound 1 θ ceX0 z8).1 h6).1
      rw [isNLPFeasible_iff] at hfeas6
      have hmono : z8.2 1 ≤ z8.2 2 := hfeas6.2.2.1 1 2 (by decide)
      have he2 : z8.2 2 = 0 := rfl
      have he1_nonneg : 0 ≤ z8.2 1 := le_max_left _ _
      have he1_zero : z8.2 1 = 0 := le_antisymm (by linarith) he1_nonneg
      apply hz8_not_feas7
      rw [isEqconsFeasible_iff]
      have hz8_ex := hz8_feas_fn u8 hu8_K
      rw [isExactOcpFeasible_iff] at hz8_ex
      refine ⟨hz8_ex.1, hz8_ex.2.1, hz8_ex.2.2, ?_⟩
      intro k hk; fin_cases k <;> dsimp only at hk ⊢
      · rfl
      · exact he1_zero
      · rfl
      · omega
    -- Part 2: Compactness produces a global minimizer `z₆` of Problem (6) not solving DCOC (5)
    let eps6 : (Fin 3 → EuclideanSpace ℝ (Fin 1)) → (Fin 4 → ℝ) := fun u ↦
      ![0, max 0 (cePoly ((u 0).ofLp 0)), max 0 (cePoly ((u 0).ofLp 0)),
        max (max 0 (cePoly ((u 0).ofLp 0)))
          (((u 0).ofLp 0 - 1) ^ 2 + 1 + ((u 1).ofLp 0 + 1) + ((u 2).ofLp 0 + 1))]
    let J6 : (Fin 3 → EuclideanSpace ℝ (Fin 1)) → ℝ := fun u ↦ nlpCost θ (u, eps6 u)
    have hJ6_cont : Continuous J6 := by
      have hp_cont : Continuous (fun u : Fin 3 → EuclideanSpace ℝ (Fin 1) ↦
          max 0 (cePoly ((u 0).ofLp 0))) :=
        continuous_const.max (((hcoord 0).pow 2).mul (continuous_const.sub (hcoord 0)))
      have hh3_cont : Continuous (fun u : Fin 3 → EuclideanSpace ℝ (Fin 1) ↦
          ((u 0).ofLp 0 - 1) ^ 2 + 1 + ((u 1).ofLp 0 + 1) + ((u 2).ofLp 0 + 1)) :=
        (((((hcoord 0).sub continuous_const).pow 2).add continuous_const).add
          ((hcoord 1).add continuous_const)).add ((hcoord 2).add continuous_const)
      have heps6_cont : Continuous eps6 := by
        refine continuous_pi fun k ↦ ?_
        fin_cases k
        · exact continuous_const
        · exact hp_cont
        · exact hp_cont
        · exact hp_cont.max hh3_cont
      have hcost_cont : Continuous (nlpCost (n_u := 1) (N := 3) θ) := by
        have heq : nlpCost (n_u := 1) (N := 3) θ = fun z ↦
            θ ^ 3 * z.2 0 + θ ^ 2 * z.2 1 + θ ^ 1 * z.2 2 + θ ^ 0 * z.2 3 := by
          ext z
          rw [nlpCost_apply, Fin.sum_univ_four]
          simp [add_assoc]
        rw [heq]
        refine (((continuous_const.mul ((continuous_apply (0 : Fin 4)).comp continuous_snd)).add
          (continuous_const.mul ((continuous_apply (1 : Fin 4)).comp continuous_snd))).add
          (continuous_const.mul ((continuous_apply (2 : Fin 4)).comp continuous_snd))).add
          (continuous_const.mul ((continuous_apply (3 : Fin 4)).comp continuous_snd))
      exact hcost_cont.comp (continuous_id.prodMk heps6_cont)
    obtain ⟨u6, hu6_K, hu6_min⟩ := hK_compact.exists_isMinOn hK_nonempty hJ6_cont.continuousOn
    let z6 : NLPDecision 1 3 := (u6, eps6 u6)
    have hz6_feas_fn : ∀ u ∈ K, IsNLPFeasible ceFd ceU ceH ceHBound 1 ceX0 (u, eps6 u) := by
      intro u hu
      rw [isNLPFeasible_iff, isAdmissibleControl_iff]
      refine ⟨fun k ↦ hu k (Set.mem_univ k), ?_, ?_, ?_⟩
      · intro k; fin_cases k
        · simp [eps6]
        · exact le_max_left _ _
        · exact le_max_left _ _
        · exact le_trans (le_max_left _ _) (le_max_left _ _)
      · intro k₁ k₂ hk₁₂
        fin_cases k₁ <;> fin_cases k₂ <;> simp at hk₁₂ <;> simp [eps6]
      · intro k j; fin_cases j; fin_cases k <;> dsimp only
        · change (ceH 0 (stateTrajectory ceFd ceX0 u 0)).ofLp 0 ≤
            (ceHBound 0).ofLp 0 + 1 * eps6 u 0
          rw [(ceH_state_zero u).1, (ceH_state_zero u).2]; simp [eps6]
        · change (ceH 1 (stateTrajectory ceFd ceX0 u 1)).ofLp 0 ≤
            (ceHBound 1).ofLp 0 + 1 * eps6 u 1
          rw [(ceH_state_one u).1, (ceH_state_one u).2]; simp [eps6]
        · change (ceH 2 (stateTrajectory ceFd ceX0 u 2)).ofLp 0 ≤
            (ceHBound 2).ofLp 0 + 1 * eps6 u 2
          rw [(ceH_state_two u).1, (ceH_state_two u).2]; simp [eps6]
          linarith [le_max_left (0 : ℝ) (cePoly ((u 0).ofLp 0))]
        · change (ceH 3 (stateTrajectory ceFd ceX0 u 3)).ofLp 0 ≤
            (ceHBound 3).ofLp 0 + 1 * eps6 u 3
          rw [(ceH_state_three u).1, (ceH_state_three u).2]; simp [eps6]
    have hz6_glob : IsNLPGlobalMinimizer ceFd ceU ceH ceHBound 1 θ ceX0 z6 := by
      rw [isNLPGlobalMinimizer_iff]
      refine ⟨(mem_nlpFeasibleSet_iff ceFd ceU ceH ceHBound 1 ceX0 z6).2
        (hz6_feas_fn u6 hu6_K), fun w hw ↦ ?_⟩
      rw [mem_nlpFeasibleSet_iff, isNLPFeasible_iff, isAdmissibleControl_iff] at hw
      have hwK : w.1 ∈ K := fun k _ ↦ hw.1 k
      have h1 : J6 u6 ≤ J6 w.1 := hu6_min hwK
      have h2 : nlpCost θ (w.1, eps6 w.1) ≤ nlpCost θ w := by
        rw [nlpCost_apply, nlpCost_apply]
        refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ?_ (pow_nonneg hθ_pos.le _)
        have hs1 : (ceH 1 (stateTrajectory ceFd ceX0 w.1 1)).ofLp 0 ≤
            (ceHBound 1).ofLp 0 + 1 * w.2 1 := hw.2.2.2 1 0
        have hs3 : (ceH 3 (stateTrajectory ceFd ceX0 w.1 3)).ofLp 0 ≤
            (ceHBound 3).ofLp 0 + 1 * w.2 3 := hw.2.2.2 3 0
        rw [(ceH_state_one w.1).1, (ceH_state_one w.1).2] at hs1
        rw [(ceH_state_three w.1).1, (ceH_state_three w.1).2] at hs3
        have h0 : 0 ≤ w.2 0 := hw.2.1 0
        have h1' : max 0 (cePoly ((w.1 0).ofLp 0)) ≤ w.2 1 :=
          max_le (hw.2.1 1) (by linarith)
        have h2' : max 0 (cePoly ((w.1 0).ofLp 0)) ≤ w.2 2 :=
          le_trans h1' (hw.2.2.1 1 2 (by decide))
        have h3' : max (max 0 (cePoly ((w.1 0).ofLp 0)))
            (((w.1 0).ofLp 0 - 1) ^ 2 + 1 + ((w.1 1).ofLp 0 + 1) + ((w.1 2).ofLp 0 + 1)) ≤
            w.2 3 :=
          max_le (le_trans h2' (hw.2.2.1 2 3 (by decide))) (by linarith)
        fin_cases k
        · exact h0
        · exact h1'
        · exact h2'
        · exact h3'
      exact le_trans h1 h2
    have hz6_cost_lt2 : nlpCost θ z6 < 2 := by
      have hzLow_mem : zLow ∈ nlpFeasibleSet 3 ceFd ceU ceH ceHBound 1 ceX0 :=
        (mem_nlpFeasibleSet_iff ceFd ceU ceH ceHBound 1 ceX0 zLow).2 hzLow_feas
      have hle : nlpCost θ z6 ≤ nlpCost θ zLow :=
        ((isNLPGlobalMinimizer_iff ceFd ceU ceH ceHBound 1 θ ceX0 z6).1 hz6_glob).2 hzLow_mem
      linarith
    have hz6_not_dcoc : ¬ IsDCOCGlobalOptimizer ceFd ceU ceH ceHBound ceX0 z6.1 := by
      intro hdcoc
      have hkappa : timeBeforeExit ceFd ceH ceHBound ceX0 z6.1 = 2 := by
        rw [((isDCOCGlobalOptimizer_iff_eq_maxTimeBeforeExit ceFd ceU ceH ceHBound ceX0 z6.1).1
          hdcoc).2, ce_maxTimeBeforeExit]
      have hx0_init : ceX0 ∈ stateConstraintSet ceH ceHBound 0 := by
        rw [mem_stateConstraintSet_iff]
        intro j; fin_cases j
        change (ceH 0 ceX0).ofLp 0 ≤ (ceHBound 0).ofLp 0
        simp [ceH, ceHBound, ceVec1]
      have hx1 : stateTrajectory ceFd ceX0 z6.1 1 ∈ stateConstraintSet ceH ceHBound 1 :=
        mem_stateConstraintSet_of_le_timeBeforeExit ceFd ceH ceHBound hx0_init z6.1 (by omega)
      have hp : cePoly ((u6 0).ofLp 0) ≤ 0 := by
        have hle : (ceH 1 (stateTrajectory ceFd ceX0 z6.1 1)).ofLp 0 ≤ (ceHBound 1).ofLp 0 :=
          (mem_stateConstraintSet_iff ceH ceHBound 1 _).1 hx1 0
        rw [(ceH_state_one z6.1).1, (ceH_state_one z6.1).2] at hle
        exact hle
      have hsq : 1 ≤ ((u6 0).ofLp 0 - 1) ^ 2 := by
        rcases (cePoly_le_zero_iff _).1 hp with h0 | h2
        · rw [h0]; norm_num
        · nlinarith
      have hu1 : -1 ≤ (u6 1).ofLp 0 := (hu6_K 1 (Set.mem_univ 1)).1
      have hu2 : -1 ≤ (u6 2).ofLp 0 := (hu6_K 2 (Set.mem_univ 2)).1
      have he3_ge2 : 2 ≤ z6.2 3 := by
        change 2 ≤ max _ _
        exact le_trans (by linarith) (le_max_right _ _)
      have hcost_ge2 : 2 ≤ nlpCost θ z6 := by
        rw [nlpCost_apply, Fin.sum_univ_four]
        have hz6f := hz6_feas_fn u6 hu6_K
        rw [isNLPFeasible_iff] at hz6f
        have ht0 : 0 ≤ θ ^ (3 - (0 : Fin 4).val) * z6.2 0 :=
          mul_nonneg (pow_nonneg hθ_pos.le _) (hz6f.2.1 0)
        have ht1 : 0 ≤ θ ^ (3 - (1 : Fin 4).val) * z6.2 1 :=
          mul_nonneg (pow_nonneg hθ_pos.le _) (hz6f.2.1 1)
        have ht2 : 0 ≤ θ ^ (3 - (2 : Fin 4).val) * z6.2 2 :=
          mul_nonneg (pow_nonneg hθ_pos.le _) (hz6f.2.1 2)
        have hpow3 : θ ^ (3 - (3 : Fin 4).val) = 1 := by norm_num
        rw [hpow3, one_mul]
        linarith
      linarith
    exact ⟨⟨z8, hz8_glob, hz8_loc, hz8_not_glob7, hz8_not_loc7, hz8_not_glob6⟩,
      ⟨z6, hz6_glob, hz6_not_dcoc⟩⟩

/-- **Case-1 Counterexample (`README.md#formalization-notes`)**: There exists a smooth
($C^\infty \subset C^2$)
finite-dimensional DCOC system ($N = 3$, $n_x = 3$, $n_u = 1$, $M = 1$, compact convex
$U = [-1, 3]$, $x_0 = 0 \in X(0)$) with $\kappa^*(x_0) = 2 < 3$ satisfying all standing
hypotheses of Sections 2–3 (`main_v2.tex:120-142, 272`), `AssumptionSSC`, and `AssumptionSens`
($L = 1$), with $z(\theta, \mathbf{0})$ a global minimizer of Problem (7) at $\eta = \mathbf{0}$,
such that for **every** $\theta > 1$:
1. There exists a global (and local) minimizer $z_8^*$ of Problem (8)
   that is neither a local nor a global minimizer of Problem (7) at $\eta = \mathbf{0}$ (refuting
   literal Lemma 2, , `main_v2.tex:236-241`) and is not feasible for — hence
   not a global minimizer of — Problem (6) (refuting literal Lemma 3, ,
   `main_v2.tex:257-267`);
2. There exists a global minimizer $z_6^*$ of Problem (6) whose control
   sequence is not a global optimizer of the DCOC problem (5) (`main_v2.tex:143`, refuting
   literal Theorem 1, , `main_v2.tex:271-276`). -/
theorem counterexample_literal_lemmas_and_thm_main :
    ∃ (f_d : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 3))
      (U : Set (EuclideanSpace ℝ (Fin 1)))
      (H : ℕ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 1))
      (h : ℕ → EuclideanSpace ℝ (Fin 1))
      (M : ℝ) (x₀ : EuclideanSpace ℝ (Fin 3))
      (P : ℝ → NonlinearProgram (NLPDecision 1 3) Empty (Fin 11))
      (zParam : ℝ → (Fin (maxTimeBeforeExit 3 f_d U H h x₀ + 1) → ℝ) → NLPDecision 1 3)
      (μParam : ℝ → Empty ⊕ Fin (maxTimeBeforeExit 3 f_d U H h x₀ + 1) → ℝ)
      (lamIneqParam : ℝ → Fin 11 ⊕ Empty → ℝ)
      (L : ℝ),
      ContDiff ℝ ⊤ (Function.uncurry f_d) ∧
      (∀ k, ContDiff ℝ ⊤ (H k)) ∧
      x₀ ∈ stateConstraintSet H h 0 ∧
      0 < M ∧ U.Nonempty ∧ IsCompact U ∧ Convex ℝ U ∧
      maxTimeBeforeExit 3 f_d U H h x₀ = 2 ∧
      AssumptionSSC 3 (maxTimeBeforeExit_le_horizon 3 f_d U H h x₀)
        f_d U H h M x₀ P zParam μParam lamIneqParam ∧
      AssumptionSens 3 (maxTimeBeforeExit 3 f_d U H h x₀) zParam L ∧
      (∀ θ > 1, IsEqconsGlobalMinimizer f_d U H h M θ x₀
        (maxTimeBeforeExit 3 f_d U H h x₀) 0 (zParam θ 0)) ∧
      (∀ θ > 1,
        (∃ z₈ : NLPDecision 1 3,
          IsExactOcpGlobalMinimizer f_d U H h M θ x₀ (maxTimeBeforeExit 3 f_d U H h x₀) z₈ ∧
          IsExactOcpLocalMinimizer f_d U H h M θ x₀ (maxTimeBeforeExit 3 f_d U H h x₀) z₈ ∧
          ¬ IsEqconsGlobalMinimizer f_d U H h M θ x₀ (maxTimeBeforeExit 3 f_d U H h x₀) 0 z₈ ∧
          ¬ IsEqconsLocalMinimizer f_d U H h M θ x₀ (maxTimeBeforeExit 3 f_d U H h x₀) 0 z₈ ∧
          ¬ IsNLPGlobalMinimizer f_d U H h M θ x₀ z₈) ∧
        (∃ z₆ : NLPDecision 1 3,
          IsNLPGlobalMinimizer f_d U H h M θ x₀ z₆ ∧
          ¬ IsDCOCGlobalOptimizer f_d U H h x₀ z₆.1)) := by
  have hFd_smooth : ContDiff ℝ ⊤ (Function.uncurry ceFd) := by
    let px : Fin 3 → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := fun i ↦
      (ContinuousLinearMap.proj (R := ℝ) i).comp
        (EuclideanSpace.equiv (Fin 3) ℝ).toContinuousLinearMap
    let pu0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)).comp
        (EuclideanSpace.equiv (Fin 1) ℝ).toContinuousLinearMap
    have hfun : Function.uncurry ceFd =
        fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 1) ↦
          (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap
            ![pu0 p.2, px 0 p.1, px 1 p.1] := by
      ext ⟨x, u⟩ i; fin_cases i <;> rfl
    rw [hfun]
    refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.contDiff.comp
      (contDiff_pi.2 fun i ↦ ?_)
    fin_cases i
    · exact pu0.contDiff.comp contDiff_snd
    · exact (px 0).contDiff.comp contDiff_fst
    · exact (px 1).contDiff.comp contDiff_fst
  have hH_smooth : ∀ k, ContDiff ℝ ⊤ (ceH k) := by
    let px : Fin 3 → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := fun i ↦
      (ContinuousLinearMap.proj (R := ℝ) i).comp
        (EuclideanSpace.equiv (Fin 3) ℝ).toContinuousLinearMap
    intro k
    by_cases hk1 : k = 1
    · have hfun : ceH k = fun x ↦ ceToVec1CLM ((px 0 x) ^ 2 * (2 - px 0 x)) := by
        ext x i; simp [ceH, hk1, cePoly, ceToVec1CLM, ceVec1, px]
      rw [hfun]
      exact ceToVec1CLM.contDiff.comp
        (((px 0).contDiff.pow 2).mul (contDiff_const.sub (px 0).contDiff))
    · by_cases hk3 : k = 3
      · have hfun : ceH k = fun x ↦
            ceToVec1CLM ((px 2 x - 1) ^ 2 + 1 + (px 1 x + 1) + (px 0 x + 1)) := by
          ext x i; simp [ceH, hk3, ceToVec1CLM, ceVec1, px]
        rw [hfun]
        exact ceToVec1CLM.contDiff.comp
          ((((((px 2).contDiff.sub contDiff_const).pow 2).add contDiff_const).add
            ((px 1).contDiff.add contDiff_const)).add ((px 0).contDiff.add contDiff_const))
      · have hfun : ceH k = fun _ ↦ ceVec1 0 := by
          ext x i; simp [ceH, hk1, hk3]
        rw [hfun]
        exact contDiff_const
  have hx0_mem : ceX0 ∈ stateConstraintSet ceH ceHBound 0 := by
    rw [mem_stateConstraintSet_iff]
    intro j; fin_cases j
    change (ceH 0 ceX0).ofLp 0 ≤ (ceHBound 0).ofLp 0
    simp [ceH, ceHBound, ceVec1]
  have hU_nonempty : ceU.Nonempty := ⟨ceVec1 0, by simp [ceU, ceVec1]⟩
  have hU_compact : IsCompact ceU := by
    have hset : ceU = ceToVec1CLM '' Set.Icc (-1 : ℝ) 3 := by
      ext u
      constructor
      · intro hu
        refine ⟨u.ofLp 0, hu, ?_⟩
        ext i; fin_cases i; rfl
      · rintro ⟨r, hr, rfl⟩; exact hr
    rw [hset]
    exact isCompact_Icc.image ceToVec1CLM.continuous
  have hU_convex : Convex ℝ ceU := by
    intro u₁ hu₁ u₂ hu₂ a b ha hb hab
    simp only [ceU, Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hu₁ hu₂ ⊢
    constructor <;> nlinarith
  obtain ⟨zParam, μParam, lamIneqParam, L, h1, h2, h3, h4⟩ :=
    counterexample_literal_lemmas_and_thm_main_aux ce_maxTimeBeforeExit
      (maxTimeBeforeExit_le_horizon 3 ceFd ceU ceH ceHBound ceX0)
  exact ⟨ceFd, ceU, ceH, ceHBound, 1, ceX0, ceP, zParam, μParam, lamIneqParam, L,
    hFd_smooth, hH_smooth, hx0_mem, zero_lt_one, hU_nonempty, hU_compact, hU_convex,
    ce_maxTimeBeforeExit, h1, h2, h3, h4⟩

end

end Papers.arxiv_2112_11611

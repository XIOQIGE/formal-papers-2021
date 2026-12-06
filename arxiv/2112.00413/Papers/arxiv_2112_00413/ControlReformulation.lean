module

/- Source paper attribution (adapted work):
   Title: A derivative-free approach to optimal control problems with a piecewise constant
          Mayer cost function
   Authors: Pierre-Yves Bouchet, Charles Audet, Loïc Bourdin
   Source: arXiv:2112.00413 (v1, 2021-12-01), https://arxiv.org/abs/2112.00413
   Copyright © 2021 GERAD, Bouchet, Audet, Bourdin
   License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
            legalcode: https://creativecommons.org/licenses/by/4.0/legalcode)
   Disclaimer: Provided without warranties per Section 5 of CC BY 4.0.
   Modification notice: This Lean 4 module is an AI-generated formalization adapted from the
     source preprint; no endorsement by the original authors or GERAD is implied. -/
public import Papers.arxiv_2112_00413.ControlPartition

/-!
# Control Variable-Partition Equivalence and Section 3.1 Specializations

Formalization of the Section 3.1 subproblem-product correspondence for `(R^\Lambda)`, full
bidirectional `FWD` / optimality equivalence theorems between primal discrete control `(P)` and
`(R^\Lambda)`, the three Section 3.1 partition specializations `R^{\ll 1, N \rr}`, `R^{\{N\}}`,
and `R^{\{N/2, N\}}`, and an explicit joint intended-domain non-vacuity witness.

## Main declarations

- **Subproblem-product correspondence**: `toSingularNLP_mem_reformFeasibleSet_iff`,
  `toSingularNLP_subproblemVal_eq_lambdaReformObj`, `toSingularNLP_isReformF_iff`,
  `toSingularNLP_isReformFD_iff`, `toSingularNLP_isReformOpt_iff`,
  `toSingularNLP_isReformFWD_iff`, `toSingularNLP_subproblem_isOpt_iff`,
  `toSingularNLP_subproblem_isFWD_iff`.
- **Generic `(R^\Lambda)` equivalence theorems**: `lambdaReform_fwd_of_primal`,
  `primal_fwd_of_lambdaReform`.
- **Section 3.1 specializations**: `allVarLambda`, `allVarLambda_hΩ`, `allVar_fwd_of_primal`,
  `primal_fwd_of_allVar`, `finalStateLambda`, `finalStateLambda_hΩ`, `finalState_fwd_of_primal`,
  `primal_fwd_of_finalState`, `midFinalLambda`, `midFinalLambda_hΩ`, `midFinal_fwd_of_primal`,
  `primal_fwd_of_midFinal`.
- **Joint non-vacuity witness**: `nonvacuousPiecewiseConstDiscreteControl`,
  `nonvacuous_discreteControl_joint_witness`.

## Source correspondence

Anchored to `manuscript.tex` (`arXiv:2112.00413v1`):
- Section 3.1 (): `toSingularNLP_mem_reformFeasibleSet_iff`,
  `toSingularNLP_subproblemVal_eq_lambdaReformObj`, `toSingularNLP_isReformF_iff`–
  `toSingularNLP_subproblem_isFWD_iff`, `lambdaReform_fwd_of_primal`,
  `primal_fwd_of_lambdaReform`.
- Specializations (,
  ): `allVarLambda`, `allVar_fwd_of_primal`,
  `primal_fwd_of_allVar`, `finalStateLambda`, `finalState_fwd_of_primal`,
  `primal_fwd_of_finalState`, `midFinalLambda`, `midFinal_fwd_of_primal`,
  `primal_fwd_of_midFinal`, `nonvacuous_discreteControl_joint_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_00413

open Set
open scoped BigOperators ENNReal

/-! ### 1. Subproblem-Product Correspondence for `P.toSingularNLP` -/

section SubproblemCorrespondence

variable {n m N : ℕ} {Ω : Finset ℕ} {d : ℕ → ℕ} {dN : ℕ}
  (P : DiscreteControlProblem n m N Ω d dN)
  {r : ℕ} (hr : 0 < r) (hrN : r ≤ N) (lam : Fin r → ℕ)
  (hlam_mono : StrictMono lam) (hlam_pos : ∀ i, 1 ≤ lam i)
  (hlam_last : lam ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩ = N)

private lemma blockStateAt_eq_stateAt_of_yz (y : EuclideanSpace ℝ (Fin (r * n)))
    (z : EuclideanSpace ℝ (Fin ((N - r) * n + N * m))) (i : Fin r) {s : ℕ}
    (hs : s ≤ lam0 r lam (i.1 + 1) - lam0 r lam i.1) :
    let xLambda := (finFunEuclideanCLE r n).symm y
    let xVec := ((partitionControlCLE N n m r hr hrN lam hlam_mono hlam_pos hlam_last).symm
      (y, z)).1
    let blocks := zToBlocksEquiv hr hrN lam hlam_mono hlam_pos hlam_last z
    blockStateAt (P.xLambdaOrInit xLambda i.1) (P.xLambdaOrInit xLambda (i.1 + 1)) (blocks i).1 s =
      P.stateAt xVec (lam0 r lam i.1 + s) := by
  dsimp only
  set xLambda := (finFunEuclideanCLE r n).symm y
  set xVec := ((partitionControlCLE N n m r hr hrN lam hlam_mono hlam_pos hlam_last).symm
    (y, z)).1
  rcases eq_or_ne s 0 with rfl | hs0
  · rw [blockStateAt_zero, Nat.add_zero]
    cases hi : i.1 with
    | zero => rw [lam0_zero, P.xLambdaOrInit_zero, P.stateAt_zero]
    | succ j =>
      have hj : j < r := by omega
      rw [lam0_succ_of_lt lam hj, P.xLambdaOrInit_succ_of_lt _ hj,
        P.stateAt_of_pos_le _ (hlam_pos ⟨j, hj⟩) (lam_le_horizon hr hlam_mono hlam_last ⟨j, hj⟩)]
      exact (partitionControlCLE_symm_fst_at_lam hr hrN lam hlam_mono hlam_pos hlam_last
        y z ⟨j, hj⟩).symm
  · rcases lt_or_eq_of_le hs with hlt | heq
    · rw [blockStateAt_mid _ _ _ (Nat.pos_of_ne_zero hs0) hlt]
      have hpos : 1 ≤ lam0 r lam i.1 + s := by omega
      have hle : lam0 r lam i.1 + s ≤ N := by
        have := lam0_le_horizon hr hlam_mono hlam_pos hlam_last (by omega : i.1 + 1 ≤ r); omega
      rw [P.stateAt_of_pos_le _ hpos hle]
      let t : Fin (lam0 r lam (i.1 + 1) - lam0 r lam i.1 - 1) := ⟨s - 1, by omega⟩
      have hidx : (⟨lam0 r lam i.1 + s - 1, by omega⟩ : Fin N) =
          stateIndexEquiv r N hr hrN lam hlam_mono hlam_pos hlam_last
            (.inr (midStateBlockEquiv hr hrN lam hlam_mono hlam_pos hlam_last ⟨i, t⟩)) := by
        ext; rw [stateIndexEquiv_midStateBlockEquiv_val]; simp only [t]; omega
      change (finFunEuclideanCLE (N - r) n).symm
          (splitEuclideanCLE ((N - r) * n) (N * m) z).1
          (midStateBlockEquiv hr hrN lam hlam_mono hlam_pos hlam_last ⟨i, t⟩) =
        xVec ⟨lam0 r lam i.1 + s - 1, by omega⟩
      rw [hidx]; symm
      change (match (stateIndexEquiv r N hr hrN lam hlam_mono hlam_pos hlam_last).symm
          (stateIndexEquiv r N hr hrN lam hlam_mono hlam_pos hlam_last (.inr _)) with
        | .inl i' => (finFunEuclideanCLE r n).symm y i'
        | .inr j' => (finFunEuclideanCLE (N - r) n).symm
            (splitEuclideanCLE ((N - r) * n) (N * m) z).1 j') = _
      rw [Equiv.symm_apply_apply]
    · subst heq
      have hij := lam0_lt_succ hlam_mono hlam_pos i
      rw [blockStateAt_last _ _ hij, Nat.add_sub_cancel' hij.le,
        lam0_succ_of_lt lam i.2, P.xLambdaOrInit_succ_of_lt _ i.2,
        P.stateAt_of_pos_le _ (hlam_pos i) (lam_le_horizon hr hlam_mono hlam_last i)]
      exact (partitionControlCLE_symm_fst_at_lam hr hrN lam hlam_mono hlam_pos hlam_last
        y z i).symm

private lemma subproblem_feasibleSet_iff_blocks (y : EuclideanSpace ℝ (Fin (r * n)))
    (z : EuclideanSpace ℝ (Fin ((N - r) * n + N * m))) :
    z ∈ ((P.toSingularNLP r hr hrN lam hlam_mono hlam_pos hlam_last).subproblem y).feasibleSetEps 0
      ↔
      (∀ i : Fin r, P.IsSubproblemFeasible (lam0 r lam i.1) (lam0 r lam (i.1 + 1))
        (P.xLambdaOrInit ((finFunEuclideanCLE r n).symm y) i.1)
        (P.xLambdaOrInit ((finFunEuclideanCLE r n).symm y) (i.1 + 1))
        (zToBlocksEquiv hr hrN lam hlam_mono hlam_pos hlam_last z i).1
        (zToBlocksEquiv hr hrN lam hlam_mono hlam_pos hlam_last z i).2) ∧
      (∀ q : Fin dN,
        P.termCon (((finFunEuclideanCLE r n).symm y)
          ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩) q ≤ 0) := by
  set xLambda := (finFunEuclideanCLE r n).symm y
  set blocks := zToBlocksEquiv (n := n) (m := m) hr hrN lam hlam_mono hlam_pos hlam_last z
  rw [SingularNLP.mem_subproblem_feasibleSetEps_iff, SingularNLP.mem_feasibleSetEps_zero_iff,
    P.toSingularNLP_con_le_iff, DiscreteControlProblem.toNLPEquiv_symm_apply]
  dsimp only
  rw [ContinuousLinearEquiv.apply_symm_apply]
  set xu := (partitionControlCLE N n m r hr hrN lam hlam_mono hlam_pos hlam_last).symm (y, z)
  have hterm_eq : P.termCon (P.stateAt xu.1 N) =
      P.termCon (xLambda ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩) := by
    have hN : 0 < N := by have := hlam_pos ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩; omega
    rw [P.stateAt_last _ hN]
    have hidx : (⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ : Fin N) =
        ⟨lam ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩ - 1, by
          have := hlam_pos ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩
          have := lam_le_horizon hr hlam_mono hlam_last ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩
          omega⟩ := by ext; simp [hlam_last]
    congr 1; rw [hidx]
    exact partitionControlCLE_symm_fst_at_lam hr hrN lam hlam_mono hlam_pos hlam_last y z _
  rw [P.isFeasible_iff, hterm_eq]
  have heq_step (i : Fin r) (t : Fin (lam0 r lam (i.1 + 1) - lam0 r lam i.1)) :
      let k := ctrlBlockEquiv hr lam hlam_mono hlam_pos hlam_last ⟨i, t⟩
      P.stateAt xu.1 (k.1 + 1) = blockStateAt (P.xLambdaOrInit xLambda i.1)
        (P.xLambdaOrInit xLambda (i.1 + 1)) (blocks i).1 (t.1 + 1) ∧
      P.stateAt xu.1 k.1 = blockStateAt (P.xLambdaOrInit xLambda i.1)
        (P.xLambdaOrInit xLambda (i.1 + 1)) (blocks i).1 t.1 ∧
      xu.2 k = (blocks i).2 t := by
    intro k
    have hk_val : k.1 = lam0 r lam i.1 + t.1 :=
      ctrlBlockEquiv_apply_val hr lam hlam_mono hlam_pos hlam_last ⟨i, t⟩
    refine ⟨?_, ?_, rfl⟩
    · have hk1 : k.1 + 1 = lam0 r lam i.1 + (t.1 + 1) := by omega
      rw [hk1]
      exact (blockStateAt_eq_stateAt_of_yz P hr hrN lam hlam_mono hlam_pos hlam_last y z i
        t.2).symm
    · rw [hk_val]
      exact (blockStateAt_eq_stateAt_of_yz P hr hrN lam hlam_mono hlam_pos hlam_last y z i
        t.2.le).symm
  constructor
  · rintro ⟨hdyn, hpath, hterm⟩
    refine ⟨fun i ↦ (P.isSubproblemFeasible_iff _ _ _ _ _ _).mpr fun t ↦ ?_, hterm⟩
    obtain ⟨h1, h0, hu⟩ := heq_step i t
    set k := ctrlBlockEquiv hr lam hlam_mono hlam_pos hlam_last ⟨i, t⟩
    exact ⟨by rw [← h1, ← h0, ← hu]; exact hdyn k, fun q ↦ by rw [← h0, ← hu]; exact hpath k q⟩
  · rintro ⟨hblocks, hterm⟩; refine ⟨fun k ↦ ?_, fun k q ↦ ?_, hterm⟩
    · obtain ⟨⟨i, t⟩, rfl⟩ := (ctrlBlockEquiv hr lam hlam_mono hlam_pos hlam_last).surjective k
      obtain ⟨h1, h0, hu⟩ := heq_step i t
      rw [h1, h0, hu]; exact ((P.isSubproblemFeasible_iff _ _ _ _ _ _).mp (hblocks i) t).1
    · obtain ⟨⟨i, t⟩, rfl⟩ := (ctrlBlockEquiv hr lam hlam_mono hlam_pos hlam_last).surjective k
      obtain ⟨_, h0, hu⟩ := heq_step i t
      rw [h0, hu]; exact ((P.isSubproblemFeasible_iff _ _ _ _ _ _).mp (hblocks i) t).2 q

private lemma subproblem_obj_eq_blocks (hΩ : ∀ k ∈ Ω, ∃ i : Fin r, lam i = k)
    (y : EuclideanSpace ℝ (Fin (r * n))) (z : EuclideanSpace ℝ (Fin ((N - r) * n + N * m))) :
    ((P.toSingularNLP r hr hrN lam hlam_mono hlam_pos hlam_last).subproblem y).obj z =
      P.mayerAtLambda lam hΩ ((finFunEuclideanCLE r n).symm y) + ∑ i : Fin r,
        P.subproblemObj (lam0 r lam i.1) (lam0 r lam (i.1 + 1))
          (P.xLambdaOrInit ((finFunEuclideanCLE r n).symm y) i.1)
          (P.xLambdaOrInit ((finFunEuclideanCLE r n).symm y) (i.1 + 1))
          (zToBlocksEquiv hr hrN lam hlam_mono hlam_pos hlam_last z i).1
          (zToBlocksEquiv hr hrN lam hlam_mono hlam_pos hlam_last z i).2 := by
  set xLambda := (finFunEuclideanCLE r n).symm y
  set blocks := zToBlocksEquiv (n := n) (m := m) hr hrN lam hlam_mono hlam_pos hlam_last z
  rw [SingularNLP.subproblem_obj, SingularNLP.partitionObj_apply, P.toSingularNLP_obj,
    DiscreteControlProblem.toNLPEquiv_symm_apply]
  dsimp only
  rw [ContinuousLinearEquiv.apply_symm_apply]
  set xu := (partitionControlCLE N n m r hr hrN lam hlam_mono hlam_pos hlam_last).symm (y, z)
  rw [P.obj_apply]
  have hmayer : P.mayer (fun k ↦ P.stateAt xu.1 k.1) = P.mayerAtLambda lam hΩ xLambda := by
    refine (P.mayerAtLambda_eq_mayer_stateAt hΩ fun i ↦ ?_).symm
    rw [P.stateAt_of_pos_le _ (hlam_pos i) (lam_le_horizon hr hlam_mono hlam_last i)]
    exact partitionControlCLE_symm_fst_at_lam hr hrN lam hlam_mono hlam_pos hlam_last y z i
  have he := Fintype.sum_equiv (ctrlBlockEquiv hr lam hlam_mono hlam_pos hlam_last)
    (fun p ↦ P.lagrange (lam0 r lam p.1.1 + p.2.1)
      (blockStateAt (P.xLambdaOrInit xLambda p.1.1)
        (P.xLambdaOrInit xLambda (p.1.1 + 1)) (blocks p.1).1 p.2.1) ((blocks p.1).2 p.2))
    (fun k ↦ P.lagrange k.1 (P.stateAt xu.1 k.1) (xu.2 k)) (fun p ↦ by
      rcases p with ⟨i, t⟩
      dsimp only
      have hk : (ctrlBlockEquiv hr lam hlam_mono hlam_pos hlam_last ⟨i, t⟩).1 =
          lam0 r lam i.1 + t.1 := rfl
      rw [blockStateAt_eq_stateAt_of_yz P hr hrN lam hlam_mono hlam_pos hlam_last y z i t.2.le,
        hk]
      rfl)
  rw [hmayer, ← he, Fintype.sum_sigma]
  dsimp only
  exact congrArg (P.mayerAtLambda lam hΩ xLambda + ·) (Finset.sum_congr rfl fun i _ ↦
    (P.subproblemObj_apply _ _ _ _ _ _).symm)

private lemma sInf_sum_product_eq_top {r : ℕ} {B : Fin r → Type*}
    (S : ∀ i : Fin r, Set (B i)) (f : ∀ i : Fin r, B i → ℝ) (c : ℝ)
    (hne : ¬ ∀ i, (S i).Nonempty) :
    sInf ((fun b : ∀ i, B i ↦ ((c + ∑ i : Fin r, f i (b i) : ℝ) : EReal)) ''
        {b : ∀ i, B i | ∀ i, b i ∈ S i}) = ⊤ := by
  have hempty : {b : ∀ i, B i | ∀ i, b i ∈ S i} = ∅ := by
    ext b; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    exact fun hb ↦ hne fun i ↦ ⟨b i, hb i⟩
  rw [hempty, Set.image_empty, sInf_empty]

private lemma sInf_sum_product_eq_bot {r : ℕ} {B : Fin r → Type*}
    (S : ∀ i : Fin r, Set (B i)) (f : ∀ i : Fin r, B i → ℝ) (c : ℝ)
    (hne : ∀ i, (S i).Nonempty)
    (hbot : ∃ i, sInf ((fun x ↦ (f i x : EReal)) '' S i) = ⊥) :
    sInf ((fun b : ∀ i, B i ↦ ((c + ∑ i : Fin r, f i (b i) : ℝ) : EReal)) ''
        {b : ∀ i, B i | ∀ i, b i ∈ S i}) = ⊥ := by
  classical
  choose b₀ hb₀ using hne
  obtain ⟨i₀, hi₀⟩ := hbot
  rw [eq_bot_iff, ← not_lt]; intro hlt
  obtain ⟨M, -, hM_lt⟩ := EReal.exists_between_coe_real hlt
  have hM' : sInf ((fun x ↦ (f i₀ x : EReal)) '' S i₀) <
      ((M - c - ∑ j ∈ Finset.univ.erase i₀, f j (b₀ j) : ℝ) : EReal) := by
    rw [hi₀]; exact EReal.bot_lt_coe _
  obtain ⟨_, ⟨xi, hxi, rfl⟩, hxi_lt⟩ := sInf_lt_iff.mp hM'
  rw [EReal.coe_lt_coe_iff] at hxi_lt
  let b : ∀ i, B i := Function.update b₀ i₀ xi
  have hb : b ∈ {b : ∀ i, B i | ∀ i, b i ∈ S i} := fun i ↦ by
    by_cases hi : i = i₀
    · subst hi; simp [b, hxi]
    · simp [b, hi, hb₀ i]
  have hsum_b : ∑ i : Fin r, f i (b i) =
      f i₀ xi + ∑ j ∈ Finset.univ.erase i₀, f j (b₀ j) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    exact congrArg₂ (· + ·) (by simp [b]) (Finset.sum_congr rfl fun j hj ↦ by
      simp [b, (Finset.mem_erase.mp hj).1])
  have hle_sInf : sInf ((fun b : ∀ i, B i ↦ ((c + ∑ i : Fin r, f i (b i) : ℝ) : EReal)) ''
      {b : ∀ i, B i | ∀ i, b i ∈ S i}) ≤ ((c + ∑ i : Fin r, f i (b i) : ℝ) : EReal) :=
    sInf_le ⟨b, hb, rfl⟩
  have hcost_lt : ((c + ∑ i : Fin r, f i (b i) : ℝ) : EReal) < (M : EReal) := by
    rw [hsum_b, EReal.coe_lt_coe_iff]; linarith
  exact absurd ((hle_sInf.trans_lt hcost_lt).trans hM_lt) (lt_irrefl _)

private lemma sInf_sum_product_eq_coe {r : ℕ} (hr : 0 < r) {B : Fin r → Type*}
    (S : ∀ i : Fin r, Set (B i)) (f : ∀ i : Fin r, B i → ℝ) (c : ℝ)
    (hne : ∀ i, (S i).Nonempty)
    (hnbot : ∀ i, sInf ((fun x ↦ (f i x : EReal)) '' S i) ≠ ⊥) :
    let L : Fin r → EReal := fun i ↦ sInf ((fun x ↦ (f i x : EReal)) '' S i)
    sInf ((fun b : ∀ i, B i ↦ ((c + ∑ i : Fin r, f i (b i) : ℝ) : EReal)) ''
        {b : ∀ i, B i | ∀ i, b i ∈ S i}) =
      ((c + ∑ i : Fin r, (L i).toReal : ℝ) : EReal) := by
  choose b₀ hb₀ using hne
  intro L
  have hfin (i : Fin r) : L i = ((L i).toReal : EReal) := by
    have htop : L i ≠ ⊤ :=
      ((sInf_le (s := (fun x ↦ (f i x : EReal)) '' S i) ⟨b₀ i, hb₀ i, rfl⟩).trans_lt
        (EReal.coe_lt_top (f i (b₀ i)))).ne
    exact (EReal.coe_toReal htop (hnbot i)).symm
  refine le_antisymm ?_ (le_sInf_iff.mpr fun _ ⟨b, hb, heq⟩ ↦ heq ▸ EReal.coe_le_coe_iff.mpr
    (add_le_add_right (Finset.sum_le_sum fun i _ ↦ by
      rw [← EReal.coe_le_coe_iff, ← hfin i]; exact sInf_le ⟨b i, hb i, rfl⟩) c))
  rw [← not_lt]; intro hgt
  obtain ⟨M, hM_gt, hM_lt⟩ := EReal.exists_between_coe_real hgt
  rw [EReal.coe_lt_coe_iff] at hM_gt
  let ε : ℝ := M - (c + ∑ i : Fin r, (L i).toReal)
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hex (i : Fin r) : ∃ x ∈ S i, f i x < (L i).toReal + ε / r := by
    have hlt_i : L i < (((L i).toReal + ε / r : ℝ) : EReal) := by
      rw [hfin i]
      exact EReal.coe_lt_coe_iff.mpr (lt_add_of_pos_right _ (div_pos (sub_pos.mpr hM_gt) hr_pos))
    obtain ⟨_, ⟨x, hx, rfl⟩, hx_lt⟩ := sInf_lt_iff.mp hlt_i
    exact ⟨x, hx, EReal.coe_lt_coe_iff.mp hx_lt⟩
  choose b hbS hb_lt using hex
  have h1 : ∑ i : Fin r, f i (b i) < ∑ i : Fin r, ((L i).toReal + ε / r) :=
    Finset.sum_lt_sum (fun i _ ↦ (hb_lt i).le) ⟨⟨0, hr⟩, Finset.mem_univ _, hb_lt _⟩
  have h2 : ∑ i : Fin r, ((L i).toReal + ε / r) = (∑ i : Fin r, (L i).toReal) + ε := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_div_cancel₀ _ hr_pos.ne']
  have hsum_lt : c + ∑ i : Fin r, f i (b i) < M := by simp only [ε] at h1 h2; linarith
  have hle_sInf : sInf ((fun b : ∀ i, B i ↦ ((c + ∑ i : Fin r, f i (b i) : ℝ) : EReal)) ''
      {b : ∀ i, B i | ∀ i, b i ∈ S i}) ≤ ((c + ∑ i : Fin r, f i (b i) : ℝ) : EReal) :=
    sInf_le ⟨b, hbS, rfl⟩
  exact absurd ((hle_sInf.trans_lt (EReal.coe_lt_coe_iff.mpr hsum_lt)).trans hM_lt) (lt_irrefl _)

/-- Outer feasible set of `P.toSingularNLP` corresponds to `P.IsLambdaReformFeasible`. -/
theorem toSingularNLP_mem_reformFeasibleSet_iff (y : EuclideanSpace ℝ (Fin (r * n))) :
    y ∈ (P.toSingularNLP r hr hrN lam hlam_mono hlam_pos hlam_last).reformFeasibleSet ↔
      P.IsLambdaReformFeasible hr lam ((finFunEuclideanCLE r n).symm y) := by
  rw [SingularNLP.mem_reformFeasibleSet_iff, SingularNLP.isF_iff_exists,
    P.isLambdaReformFeasible_iff, P.isLambdaBlockFeasible_iff]
  constructor
  · rintro ⟨z, hz⟩
    have hz' := (SingularNLP.mem_feasibleSetEps_zero_iff _).mpr hz
    rw [subproblem_feasibleSet_iff_blocks P hr hrN lam hlam_mono hlam_pos hlam_last] at hz'
    exact ⟨fun i ↦ ⟨_, _, hz'.1 i⟩, hz'.2⟩
  · rintro ⟨hblocks, hterm⟩
    choose xMid uBlock hfeas using hblocks
    refine ⟨(zToBlocksEquiv hr hrN lam hlam_mono hlam_pos hlam_last).symm
      (fun i ↦ (xMid i, uBlock i)), ?_⟩
    rw [← SingularNLP.mem_feasibleSetEps_zero_iff,
      subproblem_feasibleSet_iff_blocks P hr hrN lam hlam_mono hlam_pos hlam_last,
      Equiv.apply_symm_apply]
    exact ⟨hfeas, hterm⟩

/-- Whenever `c_N(x_N) ≤ 0` holds at `y`, `(P.toSingularNLP ...).subproblemVal y` equals
`P.lambdaReformObj`. -/
theorem toSingularNLP_subproblemVal_eq_lambdaReformObj
    (hΩ : ∀ k ∈ Ω, ∃ i : Fin r, lam i = k) (y : EuclideanSpace ℝ (Fin (r * n)))
    (hterm : ∀ q : Fin dN,
      P.termCon (((finFunEuclideanCLE r n).symm y) ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩) q ≤ 0) :
    (P.toSingularNLP r hr hrN lam hlam_mono hlam_pos hlam_last).subproblemVal y =
      P.lambdaReformObj lam hΩ ((finFunEuclideanCLE r n).symm y) := by
  classical
  set xLambda := (finFunEuclideanCLE r n).symm y
  set ez := zToBlocksEquiv (n := n) (m := m) hr hrN lam hlam_mono hlam_pos hlam_last
  let S : ∀ i : Fin r, Set ((Fin (lam0 r lam (i.1 + 1) - lam0 r lam i.1 - 1) →
      EuclideanSpace ℝ (Fin n)) ×
      (Fin (lam0 r lam (i.1 + 1) - lam0 r lam i.1) → EuclideanSpace ℝ (Fin m))) :=
    fun i ↦ {p | P.IsSubproblemFeasible (lam0 r lam i.1) (lam0 r lam (i.1 + 1))
      (P.xLambdaOrInit xLambda i.1) (P.xLambdaOrInit xLambda (i.1 + 1)) p.1 p.2}
  let f : ∀ i : Fin r, ((Fin (lam0 r lam (i.1 + 1) - lam0 r lam i.1 - 1) →
      EuclideanSpace ℝ (Fin n)) ×
      (Fin (lam0 r lam (i.1 + 1) - lam0 r lam i.1) → EuclideanSpace ℝ (Fin m))) → ℝ :=
    fun i p ↦ P.subproblemObj (lam0 r lam i.1) (lam0 r lam (i.1 + 1))
      (P.xLambdaOrInit xLambda i.1) (P.xLambdaOrInit xLambda (i.1 + 1)) p.1 p.2
  have himg : ((P.toSingularNLP r hr hrN lam hlam_mono hlam_pos hlam_last).subproblem y).objEReal ''
      ((P.toSingularNLP r hr hrN lam hlam_mono hlam_pos hlam_last).subproblem y).feasibleSetEps 0 =
      (fun b : ∀ i : Fin r, _ ↦
        ((P.mayerAtLambda lam hΩ xLambda + ∑ i : Fin r, f i (b i) : ℝ) : EReal)) ''
          {b | ∀ i, b i ∈ S i} := by
    ext v; constructor
    · rintro ⟨z, hz, rfl⟩
      rw [subproblem_feasibleSet_iff_blocks P hr hrN lam hlam_mono hlam_pos hlam_last] at hz
      exact ⟨ez z, hz.1, by rw [SingularNLP.objEReal_apply,
        subproblem_obj_eq_blocks P hr hrN lam hlam_mono hlam_pos hlam_last hΩ y z]⟩
    · rintro ⟨b, hb, rfl⟩
      refine ⟨ez.symm b, ?_, ?_⟩
      · rw [subproblem_feasibleSet_iff_blocks P hr hrN lam hlam_mono hlam_pos hlam_last,
          Equiv.apply_symm_apply]; exact ⟨hb, hterm⟩
      · rw [SingularNLP.objEReal_apply,
          subproblem_obj_eq_blocks P hr hrN lam hlam_mono hlam_pos hlam_last hΩ y (ez.symm b),
          Equiv.apply_symm_apply]
  have hS_ne : (∀ i, (S i).Nonempty) ↔ P.IsLambdaBlockFeasible r lam xLambda := by
    simp only [S, P.isLambdaBlockFeasible_iff]; exact forall_congr' fun _ ↦ Prod.exists
  have hL_eq (i : Fin r) : sInf ((fun p ↦ (f i p : EReal)) '' S i) =
      P.subproblemLowerBound (lam0 r lam i.1) (lam0 r lam (i.1 + 1))
        (P.xLambdaOrInit xLambda i.1) (P.xLambdaOrInit xLambda (i.1 + 1)) :=
    (P.subproblemLowerBound_def _ _ _ _).symm
  rw [SingularNLP.subproblemVal_eq_sInf, himg]
  by_cases hfeas : P.IsLambdaBlockFeasible r lam xLambda
  · have hne : ∀ i, (S i).Nonempty := hS_ne.mpr hfeas
    by_cases hbot : ∃ i : Fin r,
        P.subproblemLowerBound (lam0 r lam i.1) (lam0 r lam (i.1 + 1))
          (P.xLambdaOrInit xLambda i.1) (P.xLambdaOrInit xLambda (i.1 + 1)) = ⊥
    · have hbot' : ∃ i, sInf ((fun p ↦ (f i p : EReal)) '' S i) = ⊥ :=
        let ⟨i, hi⟩ := hbot; ⟨i, (hL_eq i).trans hi⟩
      rw [sInf_sum_product_eq_bot S f _ hne hbot',
        P.lambdaReformObj_eq_bot_of_exists_bot hΩ hfeas hbot]
    · push Not at hbot
      have hnbot : ∀ i, sInf ((fun p ↦ (f i p : EReal)) '' S i) ≠ ⊥ :=
        fun i h ↦ hbot i ((hL_eq i).symm.trans h)
      rw [sInf_sum_product_eq_coe hr S f _ hne hnbot,
        P.lambdaReformObj_eq_coe_of_finite hΩ hfeas hbot]
      exact congrArg (fun s : ℝ ↦ ((P.mayerAtLambda lam hΩ xLambda + s : ℝ) : EReal))
        (Finset.sum_congr rfl fun i _ ↦ congrArg EReal.toReal (hL_eq i))
  · rw [sInf_sum_product_eq_top S f _ (fun h ↦ hfeas (hS_ne.mp h)),
      P.lambdaReformObj_eq_top_of_not_blockFeasible hΩ hfeas]

/-- Feasibility (`F`) equivalence between `P.toSingularNLP` reformulation and `(R^\Lambda)`. -/
theorem toSingularNLP_isReformF_iff :
    (P.toSingularNLP r hr hrN lam hlam_mono hlam_pos hlam_last).IsReformF ↔
      P.IsLambdaReformF hr lam := by
  rw [SingularNLP.isReformF_iff, Optimization.isPartitionReformFeasible_iff,
    ← SingularNLP.reformFeasibleSet_def, P.isLambdaReformF_iff]
  constructor
  · rintro ⟨y, hy⟩; rw [toSingularNLP_mem_reformFeasibleSet_iff] at hy; exact ⟨_, hy⟩
  · rintro ⟨xLambda, hx⟩; refine ⟨finFunEuclideanCLE r n xLambda, ?_⟩
    rw [toSingularNLP_mem_reformFeasibleSet_iff, ContinuousLinearEquiv.symm_apply_apply]; exact hx

/-- Feasible-definedness (`FD`) equivalence between `P.toSingularNLP` reformulation and
`(R^\Lambda)`. -/
theorem toSingularNLP_isReformFD_iff (hΩ : ∀ k ∈ Ω, ∃ i : Fin r, lam i = k) :
    (P.toSingularNLP r hr hrN lam hlam_mono hlam_pos hlam_last).IsReformFD ↔
      P.IsLambdaReformFD hr lam hΩ := by
  rw [SingularNLP.isReformFD_iff, Optimization.isPartitionReformFeasibleDefined_iff,
    ← SingularNLP.isReformF_iff, P.isLambdaReformFD_iff,
    toSingularNLP_isReformF_iff P hr hrN lam hlam_mono hlam_pos hlam_last]
  refine and_congr_right fun _ ↦ ?_
  have himg : Optimization.partitionSubValue
      (fun yz ↦ ((P.toSingularNLP r hr hrN lam hlam_mono hlam_pos hlam_last).partitionObj yz :
        EReal))
      (P.toSingularNLP r hr hrN lam hlam_mono hlam_pos hlam_last).partitionCon ''
        (P.toSingularNLP r hr hrN lam hlam_mono hlam_pos hlam_last).reformFeasibleSet =
      P.lambdaReformObj lam hΩ '' {xLambda | P.IsLambdaReformFeasible hr lam xLambda} := by
    ext v; constructor
    · rintro ⟨y, hy, rfl⟩
      have hy' := (toSingularNLP_mem_reformFeasibleSet_iff P hr hrN lam hlam_mono hlam_pos
        hlam_last y).mp hy
      exact ⟨(finFunEuclideanCLE r n).symm y, hy',
        (toSingularNLP_subproblemVal_eq_lambdaReformObj P hr hrN lam hlam_mono hlam_pos hlam_last
          hΩ y hy'.2).symm⟩
    · rintro ⟨xLambda, hx, rfl⟩
      refine ⟨finFunEuclideanCLE r n xLambda, ?_, ?_⟩
      · rw [toSingularNLP_mem_reformFeasibleSet_iff, ContinuousLinearEquiv.symm_apply_apply]
        exact hx
      · change (P.toSingularNLP r hr hrN lam hlam_mono hlam_pos hlam_last).subproblemVal
            (finFunEuclideanCLE r n xLambda) = _
        rw [toSingularNLP_subproblemVal_eq_lambdaReformObj P hr hrN lam hlam_mono hlam_pos
          hlam_last hΩ _ (by simpa using hx.2), ContinuousLinearEquiv.symm_apply_apply]
  rw [← SingularNLP.reformFeasibleSet_def, himg]

/-- Optimal solution equivalence between `P.toSingularNLP` reformulation and `(R^\Lambda)`. -/
theorem toSingularNLP_isReformOpt_iff (hΩ : ∀ k ∈ Ω, ∃ i : Fin r, lam i = k)
    (y : EuclideanSpace ℝ (Fin (r * n))) :
    (P.toSingularNLP r hr hrN lam hlam_mono hlam_pos hlam_last).IsReformOpt y ↔
      P.IsLambdaReformOpt hr lam hΩ ((finFunEuclideanCLE r n).symm y) := by
  rw [SingularNLP.isReformOpt_iff_mem_and_le, P.isLambdaReformOpt_iff,
    toSingularNLP_mem_reformFeasibleSet_iff]
  refine and_congr_right fun hy ↦ ?_
  rw [toSingularNLP_subproblemVal_eq_lambdaReformObj P hr hrN lam hlam_mono hlam_pos hlam_last
    hΩ y hy.2]
  refine and_congr_right fun _ ↦ ⟨fun h xLambda' hx' ↦ ?_, fun h y' hy' ↦ ?_⟩
  · have hy' : finFunEuclideanCLE r n xLambda' ∈
        (P.toSingularNLP r hr hrN lam hlam_mono hlam_pos hlam_last).reformFeasibleSet := by
      rw [toSingularNLP_mem_reformFeasibleSet_iff, ContinuousLinearEquiv.symm_apply_apply]
      exact hx'
    have hle := h _ hy'
    rwa [toSingularNLP_subproblemVal_eq_lambdaReformObj P hr hrN lam hlam_mono hlam_pos
      hlam_last hΩ _ (by simpa using hx'.2), ContinuousLinearEquiv.symm_apply_apply] at hle
  · have hy'' := (toSingularNLP_mem_reformFeasibleSet_iff P hr hrN lam hlam_mono hlam_pos
      hlam_last y').mp hy'
    rw [toSingularNLP_subproblemVal_eq_lambdaReformObj P hr hrN lam hlam_mono hlam_pos
      hlam_last hΩ y' hy''.2]
    exact h _ hy''

/-- Feasible-well-definedness (`FWD`) equivalence between `P.toSingularNLP` reformulation and
`(R^\Lambda)`. -/
theorem toSingularNLP_isReformFWD_iff (hΩ : ∀ k ∈ Ω, ∃ i : Fin r, lam i = k) :
    (P.toSingularNLP r hr hrN lam hlam_mono hlam_pos hlam_last).IsReformFWD ↔
      P.IsLambdaReformFWD hr lam hΩ := by
  rw [SingularNLP.isReformFWD_iff_exists_isReformOpt,
    P.isLambdaReformFWD_iff_exists_isLambdaReformOpt]
  constructor
  · rintro ⟨y, hy⟩
    rw [toSingularNLP_isReformOpt_iff P hr hrN lam hlam_mono hlam_pos hlam_last hΩ] at hy
    exact ⟨_, hy⟩
  · rintro ⟨xLambda, hx⟩; refine ⟨finFunEuclideanCLE r n xLambda, ?_⟩
    rw [toSingularNLP_isReformOpt_iff, ContinuousLinearEquiv.symm_apply_apply]; exact hx

private lemma zToBlocksEquiv_extract (y : EuclideanSpace ℝ (Fin (r * n)))
    (z : EuclideanSpace ℝ (Fin ((N - r) * n + N * m))) (i : Fin r) :
    let xu := (partitionControlCLE N n m r hr hrN lam hlam_mono hlam_pos hlam_last).symm (y, z)
    zToBlocksEquiv hr hrN lam hlam_mono hlam_pos hlam_last z i =
      (extractBlockMid hr lam hlam_mono hlam_pos hlam_last xu.1 i,
        extractBlockCtrl hr lam hlam_mono hlam_pos hlam_last xu.2 i) := by
  intro xu
  apply Prod.ext <;> funext t <;> ext j
  · change ((finFunEuclideanCLE (N - r) n).symm (splitEuclideanCLE ((N - r) * n) (N * m) z).1
        (midStateBlockEquiv hr hrN lam hlam_mono hlam_pos hlam_last ⟨i, t⟩)) j = _
    have hidx : (⟨lam0 r lam i.1 + t.1, by
        have := t.2
        have := lam0_le_horizon hr hlam_mono hlam_pos hlam_last (by omega : i.1 + 1 ≤ r)
        omega⟩ : Fin N) =
        stateIndexEquiv r N hr hrN lam hlam_mono hlam_pos hlam_last
          (.inr (midStateBlockEquiv hr hrN lam hlam_mono hlam_pos hlam_last ⟨i, t⟩)) := by
      ext; rw [stateIndexEquiv_midStateBlockEquiv_val]
    change _ = (xu.1 ⟨lam0 r lam i.1 + t.1, _⟩) j
    rw [hidx]; symm
    change (match (stateIndexEquiv r N hr hrN lam hlam_mono hlam_pos hlam_last).symm
        (stateIndexEquiv r N hr hrN lam hlam_mono hlam_pos hlam_last (.inr _)) with
      | .inl i' => (finFunEuclideanCLE r n).symm y i'
      | .inr j' => (finFunEuclideanCLE (N - r) n).symm
          (splitEuclideanCLE ((N - r) * n) (N * m) z).1 j') j = _
    rw [Equiv.symm_apply_apply]
  · rfl

private lemma extractBlockMid_eq_zToBlocksEquiv (y : EuclideanSpace ℝ (Fin (r * n)))
    (z : EuclideanSpace ℝ (Fin ((N - r) * n + N * m))) (i : Fin r) :
    extractBlockMid hr lam hlam_mono hlam_pos hlam_last
      ((partitionControlCLE N n m r hr hrN lam hlam_mono hlam_pos hlam_last).symm (y, z)).1 i =
      (zToBlocksEquiv (n := n) (m := m) hr hrN lam hlam_mono hlam_pos hlam_last z i).1 :=
  (congrArg Prod.fst (zToBlocksEquiv_extract hr hrN lam hlam_mono hlam_pos hlam_last y z i)).symm

private lemma extractBlockCtrl_eq_zToBlocksEquiv (y : EuclideanSpace ℝ (Fin (r * n)))
    (z : EuclideanSpace ℝ (Fin ((N - r) * n + N * m))) (i : Fin r) :
    extractBlockCtrl hr lam hlam_mono hlam_pos hlam_last
      ((partitionControlCLE N n m r hr hrN lam hlam_mono hlam_pos hlam_last).symm (y, z)).2 i =
      (zToBlocksEquiv (n := n) (m := m) hr hrN lam hlam_mono hlam_pos hlam_last z i).2 :=
  (congrArg Prod.snd (zToBlocksEquiv_extract hr hrN lam hlam_mono hlam_pos hlam_last y z i)).symm

/-- Optimality of `z` in `(P.toSingularNLP ...).subproblem y` is equivalent to terminal feasibility
and blockwise optimality of `(extractBlockMid ..., extractBlockCtrl ...)`. -/
theorem toSingularNLP_subproblem_isOpt_iff (hΩ : ∀ k ∈ Ω, ∃ i : Fin r, lam i = k)
    (y : EuclideanSpace ℝ (Fin (r * n))) (z : EuclideanSpace ℝ (Fin ((N - r) * n + N * m))) :
    ((P.toSingularNLP r hr hrN lam hlam_mono hlam_pos hlam_last).subproblem y).IsOpt z ↔
      (∀ q : Fin dN,
        P.termCon (((finFunEuclideanCLE r n).symm y) ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩) q ≤ 0) ∧
      ∀ i : Fin r, P.IsSubproblemOpt (lam0 r lam i.1) (lam0 r lam (i.1 + 1))
        (P.xLambdaOrInit ((finFunEuclideanCLE r n).symm y) i.1)
        (P.xLambdaOrInit ((finFunEuclideanCLE r n).symm y) (i.1 + 1))
        (extractBlockMid hr lam hlam_mono hlam_pos hlam_last
          ((partitionControlCLE N n m r hr hrN lam hlam_mono hlam_pos hlam_last).symm (y, z)).1 i)
        (extractBlockCtrl hr lam hlam_mono hlam_pos hlam_last
          ((partitionControlCLE N n m r hr hrN lam hlam_mono hlam_pos hlam_last).symm
            (y, z)).2 i) := by
  classical
  set xLambda := (finFunEuclideanCLE r n).symm y
  set ez := zToBlocksEquiv (n := n) (m := m) hr hrN lam hlam_mono hlam_pos hlam_last
  rw [SingularNLP.isOpt_iff_isMinOn, isMinOn_iff,
    subproblem_feasibleSet_iff_blocks P hr hrN lam hlam_mono hlam_pos hlam_last]
  constructor
  · rintro ⟨⟨hfeas, hterm⟩, hmin⟩; refine ⟨hterm, fun i ↦ ?_⟩
    rw [extractBlockMid_eq_zToBlocksEquiv, extractBlockCtrl_eq_zToBlocksEquiv,
      P.isSubproblemOpt_iff]
    refine ⟨hfeas i, fun xMid' uBlock' hfeas' ↦ ?_⟩
    let b' := Function.update (ez z) i (xMid', uBlock'); let z' := ez.symm b'
    have hz'_mem : z' ∈ ((P.toSingularNLP r hr hrN lam hlam_mono hlam_pos hlam_last).subproblem
        y).feasibleSetEps 0 := by
      rw [subproblem_feasibleSet_iff_blocks P hr hrN lam hlam_mono hlam_pos hlam_last,
        Equiv.apply_symm_apply]
      refine ⟨fun j ↦ ?_, hterm⟩
      by_cases hj : j = i
      · subst hj; dsimp only [b']; rw [Function.update_self]; exact hfeas'
      · dsimp only [b']; rw [Function.update_of_ne hj]; exact hfeas j
    have hle := hmin z' hz'_mem
    rw [subproblem_obj_eq_blocks P hr hrN lam hlam_mono hlam_pos hlam_last hΩ y z,
      subproblem_obj_eq_blocks P hr hrN lam hlam_mono hlam_pos hlam_last hΩ y z',
      Equiv.apply_symm_apply, add_le_add_iff_left,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hle
    have hrest : ∑ j ∈ Finset.univ.erase i,
        P.subproblemObj (lam0 r lam j.1) (lam0 r lam (j.1 + 1))
          (P.xLambdaOrInit xLambda j.1) (P.xLambdaOrInit xLambda (j.1 + 1))
          (b' j).1 (b' j).2 =
        ∑ j ∈ Finset.univ.erase i,
          P.subproblemObj (lam0 r lam j.1) (lam0 r lam (j.1 + 1))
            (P.xLambdaOrInit xLambda j.1) (P.xLambdaOrInit xLambda (j.1 + 1))
            (ez z j).1 (ez z j).2 :=
      Finset.sum_congr rfl fun j hj ↦ by simp [b', (Finset.mem_erase.mp hj).1]
    rw [hrest, add_le_add_iff_right] at hle
    dsimp only [b'] at hle
    rwa [Function.update_self] at hle
  · rintro ⟨hterm, hopt⟩
    have hopt' : ∀ i, P.IsSubproblemOpt (lam0 r lam i.1) (lam0 r lam (i.1 + 1))
        (P.xLambdaOrInit xLambda i.1) (P.xLambdaOrInit xLambda (i.1 + 1))
        (ez z i).1 (ez z i).2 := fun i ↦ by
      rw [← extractBlockMid_eq_zToBlocksEquiv hr hrN lam hlam_mono hlam_pos hlam_last y z i,
        ← extractBlockCtrl_eq_zToBlocksEquiv hr hrN lam hlam_mono hlam_pos hlam_last y z i]
      exact hopt i
    refine ⟨⟨fun i ↦ (hopt' i).1, hterm⟩, fun z' hz' ↦ ?_⟩
    rw [subproblem_feasibleSet_iff_blocks P hr hrN lam hlam_mono hlam_pos hlam_last] at hz'
    rw [subproblem_obj_eq_blocks P hr hrN lam hlam_mono hlam_pos hlam_last hΩ y z,
      subproblem_obj_eq_blocks P hr hrN lam hlam_mono hlam_pos hlam_last hΩ y z',
      add_le_add_iff_left]
    exact Finset.sum_le_sum fun i _ ↦ (hopt' i).2 _ _ (hz'.1 i)

/-- `FWD` equivalence between `(P.toSingularNLP ...).subproblem y` and the `r` independent block
subproblems plus terminal constraint `c_N(x_N) ≤ 0`. -/
theorem toSingularNLP_subproblem_isFWD_iff (hΩ : ∀ k ∈ Ω, ∃ i : Fin r, lam i = k)
    (y : EuclideanSpace ℝ (Fin (r * n))) :
    ((P.toSingularNLP r hr hrN lam hlam_mono hlam_pos hlam_last).subproblem y).IsFWD ↔
      (∀ q : Fin dN,
        P.termCon (((finFunEuclideanCLE r n).symm y) ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩) q ≤ 0) ∧
      ∀ i : Fin r, P.IsSubproblemFWD (lam0 r lam i.1) (lam0 r lam (i.1 + 1))
        (P.xLambdaOrInit ((finFunEuclideanCLE r n).symm y) i.1)
        (P.xLambdaOrInit ((finFunEuclideanCLE r n).symm y) (i.1 + 1)) := by
  rw [SingularNLP.isFWD_iff_exists_isOpt]; constructor
  · rintro ⟨z, hz⟩
    rw [toSingularNLP_subproblem_isOpt_iff P hr hrN lam hlam_mono hlam_pos hlam_last hΩ] at hz
    exact ⟨hz.1, fun i ↦ (P.isSubproblemFWD_iff_exists_isSubproblemOpt _ _ _ _).mpr ⟨_, _, hz.2 i⟩⟩
  · rintro ⟨hterm, hfwd⟩
    have hex (i : Fin r) : ∃ xMid uBlock, P.IsSubproblemOpt (lam0 r lam i.1)
        (lam0 r lam (i.1 + 1)) (P.xLambdaOrInit ((finFunEuclideanCLE r n).symm y) i.1)
        (P.xLambdaOrInit ((finFunEuclideanCLE r n).symm y) (i.1 + 1)) xMid uBlock :=
      (P.isSubproblemFWD_iff_exists_isSubproblemOpt _ _ _ _).mp (hfwd i)
    choose xMid uBlock hopt using hex
    let z := (zToBlocksEquiv (n := n) (m := m) hr hrN lam hlam_mono hlam_pos hlam_last).symm
      (fun i ↦ (xMid i, uBlock i))
    refine ⟨z, ?_⟩
    rw [toSingularNLP_subproblem_isOpt_iff P hr hrN lam hlam_mono hlam_pos hlam_last hΩ]
    refine ⟨hterm, fun i ↦ ?_⟩
    rw [extractBlockMid_eq_zToBlocksEquiv, extractBlockCtrl_eq_zToBlocksEquiv,
      Equiv.apply_symm_apply]
    exact hopt i

private lemma assemble_eq_partitionControl_symm
    (xLambda : Fin r → EuclideanSpace ℝ (Fin n))
    (xMid : ∀ i : Fin r, Fin (lam0 r lam (i.1 + 1) - lam0 r lam i.1 - 1) →
      EuclideanSpace ℝ (Fin n))
    (uBlock : ∀ i : Fin r, Fin (lam0 r lam (i.1 + 1) - lam0 r lam i.1) →
      EuclideanSpace ℝ (Fin m)) :
    let y := finFunEuclideanCLE r n xLambda
    let z := (zToBlocksEquiv hr hrN lam hlam_mono hlam_pos hlam_last).symm
      (fun i ↦ (xMid i, uBlock i))
    (partitionControlCLE N n m r hr hrN lam hlam_mono hlam_pos hlam_last).symm (y, z) =
      (assembleStateFromBlocks hr lam hlam_mono hlam_pos hlam_last xLambda xMid,
       assembleCtrlFromBlocks hr lam hlam_mono hlam_pos hlam_last uBlock) := by
  dsimp only
  set y := finFunEuclideanCLE r n xLambda
  set z := (zToBlocksEquiv hr hrN lam hlam_mono hlam_pos hlam_last).symm
    (fun i ↦ (xMid i, uBlock i))
  set xu := (partitionControlCLE N n m r hr hrN lam hlam_mono hlam_pos hlam_last).symm (y, z)
  have hblocks : zToBlocksEquiv hr hrN lam hlam_mono hlam_pos hlam_last z =
      fun i ↦ (xMid i, uBlock i) := Equiv.apply_symm_apply _ _
  apply Prod.ext <;> funext k <;> ext j
  · obtain ⟨⟨i, t⟩, rfl⟩ := (ctrlBlockEquiv hr lam hlam_mono hlam_pos hlam_last).surjective k
    dsimp only; rw [assembleStateFromBlocks_apply]; dsimp only; rw [Equiv.symm_apply_apply]
    by_cases hlt : t.1 < lam0 r lam (i.1 + 1) - lam0 r lam i.1 - 1
    · rw [dite_eq_left hlt]
      have hidx : ctrlBlockEquiv hr lam hlam_mono hlam_pos hlam_last ⟨i, t⟩ =
          stateIndexEquiv r N hr hrN lam hlam_mono hlam_pos hlam_last
            (.inr (midStateBlockEquiv hr hrN lam hlam_mono hlam_pos hlam_last ⟨i, ⟨t.1, hlt⟩⟩)) :=
        Fin.ext (by rw [stateIndexEquiv_midStateBlockEquiv_val]; rfl)
      rw [hidx]
      have heq_x := congrArg (fun b ↦ ((b i).1 ⟨t.1, hlt⟩) j) hblocks
      rw [← heq_x]
      change (match (stateIndexEquiv r N hr hrN lam hlam_mono hlam_pos hlam_last).symm
          (stateIndexEquiv r N hr hrN lam hlam_mono hlam_pos hlam_last (.inr _)) with
        | .inl i' => (finFunEuclideanCLE r n).symm y i'
        | .inr j' => (finFunEuclideanCLE (N - r) n).symm
            (splitEuclideanCLE ((N - r) * n) (N * m) z).1 j') j = _
      rw [Equiv.symm_apply_apply]; rfl
    · rw [dite_eq_right hlt]
      have hlast_t : t.1 = lam0 r lam (i.1 + 1) - lam0 r lam i.1 - 1 := by have := t.2; omega
      have hfin : ctrlBlockEquiv hr lam hlam_mono hlam_pos hlam_last ⟨i, t⟩ =
          ⟨lam i - 1, by
            have := hlam_pos i; have := lam_le_horizon hr hlam_mono hlam_last i; omega⟩ := by
        ext; change lam0 r lam i.1 + t.1 = lam i - 1
        have hlt_s := lam0_lt_succ hlam_mono hlam_pos i
        have hl : lam0 r lam (i.1 + 1) = lam i := by rw [lam0_succ_of_lt lam i.2, Fin.eta]
        omega
      rw [hfin]; change (xu.1 ⟨lam i - 1, _⟩) j = xLambda i j
      rw [partitionControlCLE_symm_fst_at_lam hr hrN lam hlam_mono hlam_pos hlam_last y z i,
        ContinuousLinearEquiv.symm_apply_apply]
  · change (xu.2 k) j = _
    obtain ⟨⟨i, t⟩, rfl⟩ := (ctrlBlockEquiv hr lam hlam_mono hlam_pos hlam_last).surjective k
    dsimp only; rw [assembleCtrlFromBlocks_apply]; dsimp only; rw [Equiv.symm_apply_apply]
    exact congrArg (fun v ↦ v j) (congrArg (fun b ↦ (b i).2 t) hblocks)

end SubproblemCorrespondence

/-! ### 2. Generic Control Equivalence Theorems for `(R^\Lambda)` -/

section EquivalenceTheorems

/-- Forward equivalence for `(R^\Lambda)`: if `(P)` is `FWD` with optimal pair `(xVec, uVec)`, then
`(R^\Lambda)` is `FWD` with optimal boundary states `xLambda i = P.stateAt xVec (lam i)`, and each
block subproblem is `FWD` with optimal extracted pair. -/
theorem lambdaReform_fwd_of_primal {n m N : ℕ} {Ω : Finset ℕ} {d : ℕ → ℕ} {dN : ℕ}
    (P : DiscreteControlProblem n m N Ω d dN) {r : ℕ} (hr : 0 < r) (lam : Fin r → ℕ)
    (hlam_mono : StrictMono lam) (hlam_pos : ∀ i, 1 ≤ lam i)
    (hlam_last : lam ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩ = N)
    (hΩ : ∀ k ∈ Ω, ∃ i : Fin r, lam i = k)
    {xVec : Fin N → EuclideanSpace ℝ (Fin n)} {uVec : Fin N → EuclideanSpace ℝ (Fin m)}
    (hFWD : P.IsFWD) (hOpt : P.IsOptimal xVec uVec) :
    let xLambda : Fin r → EuclideanSpace ℝ (Fin n) := fun i ↦ P.stateAt xVec (lam i)
    P.IsLambdaReformFWD hr lam hΩ ∧ P.IsLambdaReformOpt hr lam hΩ xLambda ∧
      ∀ i : Fin r, P.IsSubproblemFWD (lam0 r lam i.1) (lam0 r lam (i.1 + 1))
          (P.xLambdaOrInit xLambda i.1) (P.xLambdaOrInit xLambda (i.1 + 1)) ∧
        P.IsSubproblemOpt (lam0 r lam i.1) (lam0 r lam (i.1 + 1))
          (P.xLambdaOrInit xLambda i.1) (P.xLambdaOrInit xLambda (i.1 + 1))
          (extractBlockMid hr lam hlam_mono hlam_pos hlam_last xVec i)
          (extractBlockCtrl hr lam hlam_mono hlam_pos hlam_last uVec i) := by
  dsimp only
  have hrN : r ≤ N := lam_card_le_horizon hr lam hlam_mono hlam_pos hlam_last
  let Nlp := P.toSingularNLP r hr hrN lam hlam_mono hlam_pos hlam_last
  let wStar := DiscreteControlProblem.toNLPEquiv r hr hrN lam hlam_mono hlam_pos hlam_last
    (xVec, uVec)
  have hNlp_FWD : Nlp.IsFWD :=
    (toSingularNLP_isFWD_iff P hr hrN lam hlam_mono hlam_pos hlam_last).mpr hFWD
  have hNlp_Opt : Nlp.IsOpt wStar := by
    rw [toSingularNLP_isOpt_iff, Equiv.symm_apply_apply]; exact hOpt
  obtain ⟨hR_FWD, hR_Opt, _, hS_Opt⟩ := prop2_4_equivalence_fwd Nlp hNlp_FWD hNlp_Opt
  set yz := splitEuclideanCLE (r * n) ((N - r) * n + N * m) wStar
  have hyz_eq : yz = partitionControlCLE N n m r hr hrN lam hlam_mono hlam_pos hlam_last
      (xVec, uVec) :=
    ContinuousLinearEquiv.apply_symm_apply _ _
  have hy_eq : (finFunEuclideanCLE r n).symm yz.1 = fun i ↦ P.stateAt xVec (lam i) := by
    funext i
    rw [hyz_eq, P.stateAt_of_pos_le _ (hlam_pos i) (lam_le_horizon hr hlam_mono hlam_last i)]
    exact partitionControlCLE_apply_fst_symm hr hrN lam hlam_mono hlam_pos hlam_last xVec uVec i
  have hxu_eq : (partitionControlCLE N n m r hr hrN lam hlam_mono hlam_pos hlam_last).symm
      yz = (xVec, uVec) := by
    change (partitionControlCLE N n m r hr hrN lam hlam_mono hlam_pos hlam_last).symm
      (splitEuclideanCLE (r * n) ((N - r) * n + N * m)
        ((splitEuclideanCLE (r * n) ((N - r) * n + N * m)).symm
          (partitionControlCLE N n m r hr hrN lam hlam_mono hlam_pos hlam_last
            (xVec, uVec)))) = (xVec, uVec)
    rw [ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.symm_apply_apply]
  rw [toSingularNLP_isReformFWD_iff P hr hrN lam hlam_mono hlam_pos hlam_last hΩ] at hR_FWD
  rw [toSingularNLP_isReformOpt_iff P hr hrN lam hlam_mono hlam_pos hlam_last hΩ, hy_eq] at hR_Opt
  rw [toSingularNLP_subproblem_isOpt_iff P hr hrN lam hlam_mono hlam_pos hlam_last hΩ] at hS_Opt
  have hS_Opt' : ∀ i : Fin r,
      P.IsSubproblemOpt (lam0 r lam i.1) (lam0 r lam (i.1 + 1))
        (P.xLambdaOrInit (fun i ↦ P.stateAt xVec (lam i)) i.1)
        (P.xLambdaOrInit (fun i ↦ P.stateAt xVec (lam i)) (i.1 + 1))
        (extractBlockMid hr lam hlam_mono hlam_pos hlam_last xVec i)
        (extractBlockCtrl hr lam hlam_mono hlam_pos hlam_last uVec i) := by
    have h1 := hS_Opt.2
    rw [hy_eq] at h1
    change ∀ i, P.IsSubproblemOpt _ _ _ _
      (extractBlockMid hr lam hlam_mono hlam_pos hlam_last
        ((partitionControlCLE N n m r hr hrN lam hlam_mono hlam_pos hlam_last).symm yz).1 i)
      (extractBlockCtrl hr lam hlam_mono hlam_pos hlam_last
        ((partitionControlCLE N n m r hr hrN lam hlam_mono hlam_pos hlam_last).symm yz).2 i) at h1
    rwa [hxu_eq] at h1
  exact ⟨hR_FWD, hR_Opt, fun i ↦
    ⟨(P.isSubproblemFWD_iff_exists_isSubproblemOpt _ _ _ _).mpr ⟨_, _, hS_Opt' i⟩, hS_Opt' i⟩⟩

/-- Backward equivalence for `(R^\Lambda)`: if `(R^\Lambda)` is `FWD` with optimal boundary states
`xLambda` and each block subproblem admits an optimal pair `(xMid i, uBlock i)`, then `(P)` is
`FWD` with optimal assembled pair, and each block subproblem is `FWD`. -/
theorem primal_fwd_of_lambdaReform {n m N : ℕ} {Ω : Finset ℕ} {d : ℕ → ℕ} {dN : ℕ}
    (P : DiscreteControlProblem n m N Ω d dN) {r : ℕ} (hr : 0 < r) (lam : Fin r → ℕ)
    (hlam_mono : StrictMono lam) (hlam_pos : ∀ i, 1 ≤ lam i)
    (hlam_last : lam ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩ = N)
    (hΩ : ∀ k ∈ Ω, ∃ i : Fin r, lam i = k)
    {xLambda : Fin r → EuclideanSpace ℝ (Fin n)}
    {xMid : ∀ i : Fin r, Fin (lam0 r lam (i.1 + 1) - lam0 r lam i.1 - 1) →
      EuclideanSpace ℝ (Fin n)}
    {uBlock : ∀ i : Fin r, Fin (lam0 r lam (i.1 + 1) - lam0 r lam i.1) →
      EuclideanSpace ℝ (Fin m)}
    (hR_FWD : P.IsLambdaReformFWD hr lam hΩ) (hx_Opt : P.IsLambdaReformOpt hr lam hΩ xLambda)
    (hsub_Opt : ∀ i : Fin r,
      P.IsSubproblemOpt (lam0 r lam i.1) (lam0 r lam (i.1 + 1))
        (P.xLambdaOrInit xLambda i.1) (P.xLambdaOrInit xLambda (i.1 + 1)) (xMid i) (uBlock i)) :
    P.IsFWD ∧ P.IsOptimal
      (assembleStateFromBlocks hr lam hlam_mono hlam_pos hlam_last xLambda xMid)
      (assembleCtrlFromBlocks hr lam hlam_mono hlam_pos hlam_last uBlock) ∧
      ∀ i : Fin r, P.IsSubproblemFWD (lam0 r lam i.1) (lam0 r lam (i.1 + 1))
        (P.xLambdaOrInit xLambda i.1) (P.xLambdaOrInit xLambda (i.1 + 1)) := by
  have hrN : r ≤ N := lam_card_le_horizon hr lam hlam_mono hlam_pos hlam_last
  let Nlp := P.toSingularNLP r hr hrN lam hlam_mono hlam_pos hlam_last
  let yStar := finFunEuclideanCLE r n xLambda
  let zStar := (zToBlocksEquiv (n := n) (m := m) hr hrN lam hlam_mono hlam_pos hlam_last).symm
    (fun i ↦ (xMid i, uBlock i))
  have hR_NLP : Nlp.IsReformFWD :=
    (toSingularNLP_isReformFWD_iff P hr hrN lam hlam_mono hlam_pos hlam_last hΩ).mpr hR_FWD
  have hy_NLP : Nlp.IsReformOpt yStar := by
    rw [toSingularNLP_isReformOpt_iff P hr hrN lam hlam_mono hlam_pos hlam_last hΩ,
      ContinuousLinearEquiv.symm_apply_apply]; exact hx_Opt
  have hxu : (partitionControlCLE N n m r hr hrN lam hlam_mono hlam_pos hlam_last).symm
      (yStar, zStar) =
      (assembleStateFromBlocks hr lam hlam_mono hlam_pos hlam_last xLambda xMid,
       assembleCtrlFromBlocks hr lam hlam_mono hlam_pos hlam_last uBlock) :=
    assemble_eq_partitionControl_symm hr hrN lam hlam_mono hlam_pos hlam_last xLambda xMid uBlock
  have hz_NLP : (Nlp.subproblem yStar).IsOpt zStar := by
    rw [toSingularNLP_subproblem_isOpt_iff P hr hrN lam hlam_mono hlam_pos hlam_last hΩ,
      ContinuousLinearEquiv.symm_apply_apply]
    refine ⟨hx_Opt.1.2, fun i ↦ ?_⟩
    rw [extractBlockMid_eq_zToBlocksEquiv, extractBlockCtrl_eq_zToBlocksEquiv,
      Equiv.apply_symm_apply]
    exact hsub_Opt i
  obtain ⟨hP_NLP_FWD, hP_NLP_Opt, _⟩ := prop2_4_equivalence_bwd Nlp hR_NLP hy_NLP hz_NLP
  have hP_FWD : P.IsFWD :=
    (toSingularNLP_isFWD_iff P hr hrN lam hlam_mono hlam_pos hlam_last).mp hP_NLP_FWD
  rw [toSingularNLP_isOpt_iff, DiscreteControlProblem.toNLPEquiv_symm_apply,
    ContinuousLinearEquiv.apply_symm_apply, hxu] at hP_NLP_Opt
  exact ⟨hP_FWD, hP_NLP_Opt, fun i ↦
    (P.isSubproblemFWD_iff_exists_isSubproblemOpt _ _ _ _).mpr ⟨_, _, hsub_Opt i⟩⟩

end EquivalenceTheorems

/-! ### 3. Section 3.1 Specializations and Non-Vacuous Discrete Control Witness -/

section Specializations

/-- Full-trajectory partition `Λ = ⟦1, N⟧` (`i ↦ i.1 + 1`) for `R^{\ll 1, N \rr}`. -/
@[expose] def allVarLambda (N : ℕ) : Fin N → ℕ := fun i ↦ i.1 + 1

theorem allVarLambda_def (N : ℕ) : allVarLambda N = fun i ↦ i.1 + 1 := rfl

@[simp, grind =] theorem allVarLambda_apply (N : ℕ) (i : Fin N) :
    allVarLambda N i = i.1 + 1 := rfl

theorem allVarLambda_strictMono (N : ℕ) : StrictMono (allVarLambda N) := fun i j hij ↦ by
  simp only [allVarLambda_apply, Fin.lt_def] at *; omega

theorem allVarLambda_pos (N : ℕ) (i : Fin N) : 1 ≤ allVarLambda N i := by simp

theorem allVarLambda_last {N : ℕ} (hN : 0 < N) :
    allVarLambda N ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ = N := by simp; omega

/-- Index membership certificate `∀ k ∈ Ω, ∃ i, allVarLambda N i = k` from `Ω ⊆ ⟦1, N⟧`. -/
lemma allVarLambda_hΩ {N : ℕ} {Ω : Finset ℕ} (hΩ : ∀ k ∈ Ω, 1 ≤ k ∧ k ≤ N) :
    ∀ k ∈ Ω, ∃ i : Fin N, allVarLambda N i = k := fun k hk ↦ by
  obtain ⟨h1, h2⟩ := hΩ k hk; exact ⟨⟨k - 1, by omega⟩, by simp; omega⟩

/-- Forward equivalence specialized to the full-trajectory partition `R^{\ll 1, N \rr}`. -/
theorem allVar_fwd_of_primal {n m N : ℕ} {Ω : Finset ℕ} {d : ℕ → ℕ} {dN : ℕ}
    (P : DiscreteControlProblem n m N Ω d dN) (hN : 0 < N) (hΩ : ∀ k ∈ Ω, 1 ≤ k ∧ k ≤ N)
    {xVec : Fin N → EuclideanSpace ℝ (Fin n)} {uVec : Fin N → EuclideanSpace ℝ (Fin m)}
    (hFWD : P.IsFWD) (hOpt : P.IsOptimal xVec uVec) :
    let hΩ' := allVarLambda_hΩ hΩ
    let xLambda : Fin N → EuclideanSpace ℝ (Fin n) := fun i ↦ P.stateAt xVec (allVarLambda N i)
    P.IsLambdaReformFWD hN (allVarLambda N) hΩ' ∧
      P.IsLambdaReformOpt hN (allVarLambda N) hΩ' xLambda ∧
      ∀ k : Fin N,
        P.IsSubproblemFWD k.1 (k.1 + 1) (P.stateAt xVec k.1)
          (P.stateAt xVec (k.1 + 1)) := by
  have h := lambdaReform_fwd_of_primal P hN (allVarLambda N) (allVarLambda_strictMono N)
    (allVarLambda_pos N) (allVarLambda_last hN) (allVarLambda_hΩ hΩ) hFWD hOpt
  refine ⟨h.1, h.2.1, fun k ↦ ?_⟩
  have ha : lam0 N (allVarLambda N) k.1 = k.1 := by
    cases hk : k.1 with
    | zero => rfl
    | succ j => rw [lam0_succ_of_lt _ (by omega)]; simp
  have hb : lam0 N (allVarLambda N) (k.1 + 1) = k.1 + 1 := by
    rw [lam0_succ_of_lt _ k.2]; simp
  have hc : P.xLambdaOrInit (fun i ↦ P.stateAt xVec (allVarLambda N i)) k.1 =
      P.stateAt xVec k.1 := by
    cases hk : k.1 with
    | zero => rfl
    | succ j => rw [P.xLambdaOrInit_succ_of_lt _ (by omega)]; simp
  have hd : P.xLambdaOrInit (fun i ↦ P.stateAt xVec (allVarLambda N i)) (k.1 + 1) =
      P.stateAt xVec (k.1 + 1) := by
    rw [P.xLambdaOrInit_succ_of_lt _ k.2]; simp
  simpa only [ha, hb, hc, hd] using (h.2.2 k).1

/-- Backward equivalence specialized to the full-trajectory partition `R^{\ll 1, N \rr}`. -/
theorem primal_fwd_of_allVar {n m N : ℕ} {Ω : Finset ℕ} {d : ℕ → ℕ} {dN : ℕ}
    (P : DiscreteControlProblem n m N Ω d dN) (hN : 0 < N) (hΩ : ∀ k ∈ Ω, 1 ≤ k ∧ k ≤ N)
    {xLambda : Fin N → EuclideanSpace ℝ (Fin n)}
    {xMid : ∀ i : Fin N, Fin (lam0 N (allVarLambda N) (i.1 + 1) -
      lam0 N (allVarLambda N) i.1 - 1) → EuclideanSpace ℝ (Fin n)}
    {uBlock : ∀ i : Fin N, Fin (lam0 N (allVarLambda N) (i.1 + 1) -
      lam0 N (allVarLambda N) i.1) → EuclideanSpace ℝ (Fin m)}
    (hR_FWD : P.IsLambdaReformFWD hN (allVarLambda N) (allVarLambda_hΩ hΩ))
    (hx_Opt : P.IsLambdaReformOpt hN (allVarLambda N) (allVarLambda_hΩ hΩ) xLambda)
    (hsub_Opt : ∀ i : Fin N,
      P.IsSubproblemOpt (lam0 N (allVarLambda N) i.1) (lam0 N (allVarLambda N) (i.1 + 1))
        (P.xLambdaOrInit xLambda i.1) (P.xLambdaOrInit xLambda (i.1 + 1)) (xMid i) (uBlock i)) :
    P.IsFWD ∧ P.IsOptimal
      (assembleStateFromBlocks hN (allVarLambda N) (allVarLambda_strictMono N)
        (allVarLambda_pos N) (allVarLambda_last hN) xLambda xMid)
      (assembleCtrlFromBlocks hN (allVarLambda N) (allVarLambda_strictMono N)
        (allVarLambda_pos N) (allVarLambda_last hN) uBlock) :=
  let h := primal_fwd_of_lambdaReform P hN (allVarLambda N) (allVarLambda_strictMono N)
    (allVarLambda_pos N) (allVarLambda_last hN) (allVarLambda_hΩ hΩ) hR_FWD hx_Opt hsub_Opt
  ⟨h.1, h.2.1⟩

/-- Final-state singleton partition `Λ = {N}` for `R^{\{N\}}`. -/
@[expose] def finalStateLambda (N : ℕ) : Fin 1 → ℕ := fun _ ↦ N

theorem finalStateLambda_def (N : ℕ) : finalStateLambda N = fun _ ↦ N := rfl

@[simp, grind =] theorem finalStateLambda_apply (N : ℕ) (i : Fin 1) :
    finalStateLambda N i = N := rfl

theorem finalStateLambda_strictMono (N : ℕ) : StrictMono (finalStateLambda N) :=
  fun i j hij ↦ by fin_cases i; fin_cases j; exact absurd hij (lt_irrefl _)

theorem finalStateLambda_pos {N : ℕ} (hN : 0 < N) (i : Fin 1) : 1 ≤ finalStateLambda N i := hN

theorem finalStateLambda_last (N : ℕ) :
    finalStateLambda N ⟨1 - 1, Nat.sub_lt zero_lt_one zero_lt_one⟩ = N := rfl

/-- Index membership certificate `∀ k ∈ Ω, ∃ i, finalStateLambda N i = k` from `Ω ⊆ {N}`. -/
lemma finalStateLambda_hΩ {N : ℕ} {Ω : Finset ℕ} (hΩ : ∀ k ∈ Ω, k = N) :
    ∀ k ∈ Ω, ∃ i : Fin 1, finalStateLambda N i = k := fun k hk ↦ ⟨0, (hΩ k hk).symm⟩

/-- Forward equivalence specialized to the final-state partition `R^{\{N\}}`. -/
theorem finalState_fwd_of_primal {n m N : ℕ} {Ω : Finset ℕ} {d : ℕ → ℕ} {dN : ℕ}
    (P : DiscreteControlProblem n m N Ω d dN) (hN : 0 < N) (hΩ : ∀ k ∈ Ω, k = N)
    {xVec : Fin N → EuclideanSpace ℝ (Fin n)} {uVec : Fin N → EuclideanSpace ℝ (Fin m)}
    (hFWD : P.IsFWD) (hOpt : P.IsOptimal xVec uVec) :
    let hΩ' := finalStateLambda_hΩ hΩ
    let xLambda : Fin 1 → EuclideanSpace ℝ (Fin n) := fun _ ↦ P.stateAt xVec N
    P.IsLambdaReformFWD zero_lt_one (finalStateLambda N) hΩ' ∧
      P.IsLambdaReformOpt zero_lt_one (finalStateLambda N) hΩ' xLambda ∧
      P.IsSubproblemFWD 0 N P.x₀ (P.stateAt xVec N) ∧
      P.IsSubproblemOpt 0 N P.x₀ (P.stateAt xVec N)
        (extractBlockMid zero_lt_one (finalStateLambda N) (finalStateLambda_strictMono N)
          (finalStateLambda_pos hN) (finalStateLambda_last N) xVec 0)
        (extractBlockCtrl zero_lt_one (finalStateLambda N) (finalStateLambda_strictMono N)
          (finalStateLambda_pos hN) (finalStateLambda_last N) uVec 0) := by
  have h := lambdaReform_fwd_of_primal P zero_lt_one (finalStateLambda N)
    (finalStateLambda_strictMono N) (finalStateLambda_pos hN) (finalStateLambda_last N)
    (finalStateLambda_hΩ hΩ) hFWD hOpt
  exact ⟨h.1, h.2.1, (h.2.2 0).1, (h.2.2 0).2⟩

/-- Backward equivalence specialized to the final-state partition `R^{\{N\}}`. -/
theorem primal_fwd_of_finalState {n m N : ℕ} {Ω : Finset ℕ} {d : ℕ → ℕ} {dN : ℕ}
    (P : DiscreteControlProblem n m N Ω d dN) (hN : 0 < N) (hΩ : ∀ k ∈ Ω, k = N)
    {xLambda : Fin 1 → EuclideanSpace ℝ (Fin n)}
    {xMid : Fin (N - 1) → EuclideanSpace ℝ (Fin n)} {uBlock : Fin N → EuclideanSpace ℝ (Fin m)}
    (hR_FWD : P.IsLambdaReformFWD zero_lt_one (finalStateLambda N) (finalStateLambda_hΩ hΩ))
    (hx_Opt : P.IsLambdaReformOpt zero_lt_one (finalStateLambda N) (finalStateLambda_hΩ hΩ)
      xLambda)
    (hsub_Opt : P.IsSubproblemOpt 0 N P.x₀ (xLambda 0) xMid uBlock) :
    let xMid' : ∀ i : Fin 1,
        Fin (lam0 1 (finalStateLambda N) (i.1 + 1) - lam0 1 (finalStateLambda N) i.1 - 1) →
          EuclideanSpace ℝ (Fin n) :=
      fun i t ↦ xMid ⟨t.1, by fin_cases i; simpa [finalStateLambda_apply] using t.2⟩
    let uBlock' : ∀ i : Fin 1,
        Fin (lam0 1 (finalStateLambda N) (i.1 + 1) - lam0 1 (finalStateLambda N) i.1) →
          EuclideanSpace ℝ (Fin m) :=
      fun i t ↦ uBlock ⟨t.1, by fin_cases i; simpa [finalStateLambda_apply] using t.2⟩
    P.IsFWD ∧ P.IsOptimal
      (assembleStateFromBlocks zero_lt_one (finalStateLambda N) (finalStateLambda_strictMono N)
        (finalStateLambda_pos hN) (finalStateLambda_last N) xLambda xMid')
      (assembleCtrlFromBlocks zero_lt_one (finalStateLambda N) (finalStateLambda_strictMono N)
        (finalStateLambda_pos hN) (finalStateLambda_last N) uBlock') := by
  dsimp only
  let xMid' : ∀ i : Fin 1,
      Fin (lam0 1 (finalStateLambda N) (i.1 + 1) - lam0 1 (finalStateLambda N) i.1 - 1) →
        EuclideanSpace ℝ (Fin n) :=
    fun i t ↦ xMid ⟨t.1, by fin_cases i; simpa [finalStateLambda_apply] using t.2⟩
  let uBlock' : ∀ i : Fin 1,
      Fin (lam0 1 (finalStateLambda N) (i.1 + 1) - lam0 1 (finalStateLambda N) i.1) →
        EuclideanSpace ℝ (Fin m) :=
    fun i t ↦ uBlock ⟨t.1, by fin_cases i; simpa [finalStateLambda_apply] using t.2⟩
  have hsub' : ∀ i : Fin 1,
      P.IsSubproblemOpt (lam0 1 (finalStateLambda N) i.1) (lam0 1 (finalStateLambda N) (i.1 + 1))
        (P.xLambdaOrInit xLambda i.1) (P.xLambdaOrInit xLambda (i.1 + 1))
        (xMid' i) (uBlock' i) := by
    intro i; fin_cases i
    change P.IsSubproblemOpt 0 N P.x₀ (xLambda 0) (fun t ↦ xMid ⟨t.1, t.2⟩)
      (fun t ↦ uBlock ⟨t.1, t.2⟩)
    exact hsub_Opt
  have h := primal_fwd_of_lambdaReform P zero_lt_one (finalStateLambda N)
    (finalStateLambda_strictMono N) (finalStateLambda_pos hN) (finalStateLambda_last N)
    (finalStateLambda_hΩ hΩ) hR_FWD hx_Opt hsub'
  exact ⟨h.1, h.2.1⟩

/-- Midtime-and-final partition `Λ = {M, 2 * M}` (`N = 2 * M`) for `R^{\{N/2, N\}}`. -/
@[expose] def midFinalLambda (M : ℕ) : Fin 2 → ℕ := ![M, 2 * M]

theorem midFinalLambda_def (M : ℕ) : midFinalLambda M = ![M, 2 * M] := rfl

@[simp, grind =] theorem midFinalLambda_zero (M : ℕ) : midFinalLambda M 0 = M := rfl

@[simp, grind =] theorem midFinalLambda_one (M : ℕ) : midFinalLambda M 1 = 2 * M := rfl

theorem midFinalLambda_strictMono {M : ℕ} (hM : 0 < M) : StrictMono (midFinalLambda M) :=
  fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢; omega

theorem midFinalLambda_pos {M : ℕ} (hM : 0 < M) (i : Fin 2) : 1 ≤ midFinalLambda M i := by
  fin_cases i <;> simp <;> omega

theorem midFinalLambda_last (M : ℕ) :
    midFinalLambda M ⟨2 - 1, Nat.sub_lt (by norm_num) zero_lt_one⟩ = 2 * M := rfl

/-- Index membership certificate `∀ k ∈ Ω, ∃ i, midFinalLambda M i = k` from `Ω ⊆ {M, 2 * M}`. -/
lemma midFinalLambda_hΩ {M : ℕ} {Ω : Finset ℕ} (hΩ : ∀ k ∈ Ω, k = M ∨ k = 2 * M) :
    ∀ k ∈ Ω, ∃ i : Fin 2, midFinalLambda M i = k := fun k hk ↦ by
  rcases hΩ k hk with rfl | rfl
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩

/-- Forward equivalence specialized to the midtime-and-final partition `R^{\{N/2, N\}}` with
`N = 2 * M`. -/
theorem midFinal_fwd_of_primal {n m M : ℕ} {Ω : Finset ℕ} {d : ℕ → ℕ} {dN : ℕ}
    (P : DiscreteControlProblem n m (2 * M) Ω d dN) (hM : 0 < M)
    (hΩ : ∀ k ∈ Ω, k = M ∨ k = 2 * M)
    {xVec : Fin (2 * M) → EuclideanSpace ℝ (Fin n)}
    {uVec : Fin (2 * M) → EuclideanSpace ℝ (Fin m)}
    (hFWD : P.IsFWD) (hOpt : P.IsOptimal xVec uVec) :
    let hΩ' := midFinalLambda_hΩ hΩ
    let xLambda : Fin 2 → EuclideanSpace ℝ (Fin n) := fun i ↦ P.stateAt xVec (midFinalLambda M i)
    P.IsLambdaReformFWD (by norm_num : 0 < 2) (midFinalLambda M) hΩ' ∧
      P.IsLambdaReformOpt (by norm_num : 0 < 2) (midFinalLambda M) hΩ' xLambda ∧
      P.IsSubproblemFWD 0 M P.x₀ (P.stateAt xVec M) ∧
      P.IsSubproblemFWD M (2 * M) (P.stateAt xVec M) (P.stateAt xVec (2 * M)) := by
  have h := lambdaReform_fwd_of_primal P (by norm_num : 0 < 2) (midFinalLambda M)
    (midFinalLambda_strictMono hM) (midFinalLambda_pos hM) (midFinalLambda_last M)
    (midFinalLambda_hΩ hΩ) hFWD hOpt
  refine ⟨h.1, h.2.1, ?_, ?_⟩
  · simpa using (h.2.2 0).1
  · simpa using (h.2.2 1).1

/-- Backward equivalence specialized to the midtime-and-final partition `R^{\{N/2, N\}}` with
`N = 2 * M`. -/
theorem primal_fwd_of_midFinal {n m M : ℕ} {Ω : Finset ℕ} {d : ℕ → ℕ} {dN : ℕ}
    (P : DiscreteControlProblem n m (2 * M) Ω d dN) (hM : 0 < M)
    (hΩ : ∀ k ∈ Ω, k = M ∨ k = 2 * M)
    {xLambda : Fin 2 → EuclideanSpace ℝ (Fin n)}
    {xMid : ∀ i : Fin 2, Fin (lam0 2 (midFinalLambda M) (i.1 + 1) -
      lam0 2 (midFinalLambda M) i.1 - 1) → EuclideanSpace ℝ (Fin n)}
    {uBlock : ∀ i : Fin 2, Fin (lam0 2 (midFinalLambda M) (i.1 + 1) -
      lam0 2 (midFinalLambda M) i.1) → EuclideanSpace ℝ (Fin m)}
    (hR_FWD : P.IsLambdaReformFWD (by norm_num : 0 < 2) (midFinalLambda M)
      (midFinalLambda_hΩ hΩ))
    (hx_Opt : P.IsLambdaReformOpt (by norm_num : 0 < 2) (midFinalLambda M)
      (midFinalLambda_hΩ hΩ) xLambda)
    (hsub_Opt : ∀ i : Fin 2,
      P.IsSubproblemOpt (lam0 2 (midFinalLambda M) i.1) (lam0 2 (midFinalLambda M) (i.1 + 1))
        (P.xLambdaOrInit xLambda i.1) (P.xLambdaOrInit xLambda (i.1 + 1)) (xMid i) (uBlock i)) :
    P.IsFWD ∧ P.IsOptimal
      (assembleStateFromBlocks (by norm_num : 0 < 2) (midFinalLambda M)
        (midFinalLambda_strictMono hM) (midFinalLambda_pos hM) (midFinalLambda_last M)
        xLambda xMid)
      (assembleCtrlFromBlocks (by norm_num : 0 < 2) (midFinalLambda M)
        (midFinalLambda_strictMono hM) (midFinalLambda_pos hM) (midFinalLambda_last M)
        uBlock) :=
  let h := primal_fwd_of_lambdaReform P (by norm_num : 0 < 2) (midFinalLambda M)
    (midFinalLambda_strictMono hM) (midFinalLambda_pos hM) (midFinalLambda_last M)
    (midFinalLambda_hΩ hΩ) hR_FWD hx_Opt hsub_Opt
  ⟨h.1, h.2.1⟩

/-- Concrete non-vacuous piecewise-constant `DiscreteControlProblem 1 1 2 {1, 2}` with
`x_{k+1} = x_k + u_k`, Mayer cost `⌊|x₁|⌋ + ⌊|x₂|⌋`, Lagrange cost `(u_k - 1 / 4) ^ 2`, control
nonnegativity `-u_k ≤ 0`, and terminal constraint `1 - x₂ ≤ 0`. -/
@[expose] noncomputable def nonvacuousPiecewiseConstDiscreteControl :
    DiscreteControlProblem 1 1 2 ({1, 2} : Finset ℕ) (fun _ ↦ 1) 1 where
  x₀ := 0
  mayer xAt := (Int.floor |xAt ⟨1, by simp⟩ 0| : ℝ) + (Int.floor |xAt ⟨2, by simp⟩ 0| : ℝ)
  lagrange _ _ u := (u 0 - 1 / 4) ^ 2
  dynamics _ x u := x + u
  pathCon _ _ u := WithLp.toLp 2 ![-u 0]
  termCon x := WithLp.toLp 2 ![1 - x 0]

@[simp, grind =] theorem nonvacuousPiecewiseConstDiscreteControl_x₀ :
    nonvacuousPiecewiseConstDiscreteControl.x₀ = 0 := rfl

@[simp, grind =] theorem nonvacuousPiecewiseConstDiscreteControl_lagrange (k : ℕ)
    (x u : EuclideanSpace ℝ (Fin 1)) :
    nonvacuousPiecewiseConstDiscreteControl.lagrange k x u = (u 0 - 1 / 4) ^ 2 := rfl

@[simp, grind =] theorem nonvacuousPiecewiseConstDiscreteControl_dynamics (k : ℕ)
    (x u : EuclideanSpace ℝ (Fin 1)) :
    nonvacuousPiecewiseConstDiscreteControl.dynamics k x u = x + u := rfl

@[simp, grind =] theorem nonvacuousPiecewiseConstDiscreteControl_pathCon (k : ℕ)
    (x u : EuclideanSpace ℝ (Fin 1)) :
    nonvacuousPiecewiseConstDiscreteControl.pathCon k x u = WithLp.toLp 2 ![-u 0] := rfl

@[simp, grind =] theorem nonvacuousPiecewiseConstDiscreteControl_termCon
    (x : EuclideanSpace ℝ (Fin 1)) :
    nonvacuousPiecewiseConstDiscreteControl.termCon x = WithLp.toLp 2 ![1 - x 0] := rfl

/-- Joint non-vacuity witness for `nonvacuousPiecewiseConstDiscreteControl`:
`(x*, u*) = (![1/2, 1], ![1/2, 1/2])` jointly witnesses primal `IsFWD`/`IsOptimal`, reformulated
`IsLambdaReformFWD`/`IsLambdaReformOpt`, and blockwise `IsSubproblemFWD`/`IsSubproblemOpt`. -/
theorem nonvacuous_discreteControl_joint_witness :
    let P := nonvacuousPiecewiseConstDiscreteControl
    let lam : Fin 2 → ℕ := midFinalLambda 1
    let hΩ : ∀ k ∈ ({1, 2} : Finset ℕ), ∃ i : Fin 2, lam i = k :=
      midFinalLambda_hΩ (by intro k hk; simpa using hk)
    let xStar : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
      fun k ↦ WithLp.toLp 2 ![if k = 0 then (1 / 2 : ℝ) else 1]
    let uStar : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 ![1 / 2]
    let xLambdaStar : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun i ↦ P.stateAt xStar (lam i)
    P.IsFWD ∧ P.IsOptimal xStar uStar ∧
      P.IsLambdaReformFWD (by norm_num : 0 < 2) lam hΩ ∧
      P.IsLambdaReformOpt (by norm_num : 0 < 2) lam hΩ xLambdaStar ∧
      ∀ i : Fin 2,
        P.IsSubproblemFWD (lam0 2 lam i.1) (lam0 2 lam (i.1 + 1))
          (P.xLambdaOrInit xLambdaStar i.1) (P.xLambdaOrInit xLambdaStar (i.1 + 1)) ∧
        P.IsSubproblemOpt (lam0 2 lam i.1) (lam0 2 lam (i.1 + 1))
          (P.xLambdaOrInit xLambdaStar i.1) (P.xLambdaOrInit xLambdaStar (i.1 + 1))
          (extractBlockMid (by norm_num : 0 < 2) lam (midFinalLambda_strictMono zero_lt_one)
            (midFinalLambda_pos zero_lt_one) (midFinalLambda_last 1) xStar i)
          (extractBlockCtrl (by norm_num : 0 < 2) lam (midFinalLambda_strictMono zero_lt_one)
            (midFinalLambda_pos zero_lt_one) (midFinalLambda_last 1) uStar i) := by
  dsimp only
  let P := nonvacuousPiecewiseConstDiscreteControl
  let lam : Fin 2 → ℕ := midFinalLambda 1
  let hΩ : ∀ k ∈ ({1, 2} : Finset ℕ), ∃ i : Fin 2, lam i = k :=
    midFinalLambda_hΩ (by intro k hk; simpa using hk)
  let xStar : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
    fun k ↦ WithLp.toLp 2 ![if k = 0 then (1 / 2 : ℝ) else 1]
  let uStar : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 ![1 / 2]
  have hfeas : P.IsFeasible xStar uStar := by
    rw [P.isFeasible_iff]
    refine ⟨fun k ↦ ?_, fun k q ↦ ?_, fun q ↦ ?_⟩
    · fin_cases k
      · rw [P.stateAt_zero, nonvacuousPiecewiseConstDiscreteControl_x₀,
          P.stateAt_succ_of_lt _ (by norm_num),
          nonvacuousPiecewiseConstDiscreteControl_dynamics, zero_add]
        ext i; fin_cases i; simp [xStar, uStar]
      · rw [P.stateAt_succ_of_lt _ (by norm_num), P.stateAt_succ_of_lt _ (by norm_num),
          nonvacuousPiecewiseConstDiscreteControl_dynamics]
        ext i; fin_cases i; simp [xStar, uStar]; norm_num
    · fin_cases k <;> fin_cases q <;>
        rw [nonvacuousPiecewiseConstDiscreteControl_pathCon] <;> simp [uStar]
    · fin_cases q
      rw [nonvacuousPiecewiseConstDiscreteControl_termCon, P.stateAt_last _ zero_lt_two]
      simp [xStar]
  have hobj_star : P.obj xStar uStar = 9 / 8 := by
    rw [P.obj_apply, Fin.sum_univ_two]
    have hx1 : P.stateAt xStar 1 0 = 1 / 2 := by
      rw [P.stateAt_of_pos_le _ (by norm_num) (by norm_num)]; simp [xStar]
    have hx2 : P.stateAt xStar 2 0 = 1 := by
      rw [P.stateAt_of_pos_le _ (by norm_num) (by norm_num)]; simp [xStar]
    have hf1 : Int.floor |(1 / 2 : ℝ)| = 0 := Int.floor_eq_iff.mpr (by norm_num)
    have hf2 : Int.floor |(1 : ℝ)| = 1 := Int.floor_eq_iff.mpr (by norm_num)
    change ((Int.floor |P.stateAt xStar 1 0| : ℤ) : ℝ) +
      ((Int.floor |P.stateAt xStar 2 0| : ℤ) : ℝ) +
      ((uStar 0 0 - 1 / 4) ^ 2 + (uStar 1 0 - 1 / 4) ^ 2) = 9 / 8
    rw [hx1, hx2, hf1, hf2]; simp [uStar]; norm_num
  have hopt : P.IsOptimal xStar uStar := by
    rw [P.isOptimal_iff]
    refine ⟨hfeas, fun x' u' hfeas' ↦ ?_⟩
    rw [P.isFeasible_iff] at hfeas'
    rcases hfeas' with ⟨hdyn, _, hterm⟩
    have hx'1 : P.stateAt x' 1 0 = u' 0 0 := by
      have h := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) (hdyn 0)
      simpa [P] using h
    have hx'2 : P.stateAt x' 2 0 = u' 0 0 + u' 1 0 := by
      have h := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) (hdyn 1)
      have h1 : P.stateAt x' 2 0 = P.stateAt x' 1 0 + u' 1 0 := by simpa [P] using h
      linarith
    have hge1 : 1 ≤ u' 0 0 + u' 1 0 := by
      have ht := hterm 0; rw [nonvacuousPiecewiseConstDiscreteControl_termCon] at ht
      simp only [Matrix.cons_val_fin_one] at ht; linarith
    have hfl2 : (1 : ℝ) ≤ (Int.floor |P.stateAt x' 2 0| : ℝ) := by
      exact_mod_cast Int.le_floor.mpr (by exact_mod_cast le_trans (by linarith) (le_abs_self _))
    have hfl1 : (0 : ℝ) ≤ (Int.floor |P.stateAt x' 1 0| : ℝ) := by
      exact_mod_cast Int.floor_nonneg.mpr (abs_nonneg _)
    rw [hobj_star, P.obj_apply, Fin.sum_univ_two]
    change 9 / 8 ≤ ((Int.floor |P.stateAt x' 1 0| : ℤ) : ℝ) +
      ((Int.floor |P.stateAt x' 2 0| : ℤ) : ℝ) + ((u' 0 0 - 1 / 4) ^ 2 + (u' 1 0 - 1 / 4) ^ 2)
    have hid : (u' 0 0 - 1 / 4) ^ 2 + (u' 1 0 - 1 / 4) ^ 2 =
        1 / 2 * (u' 0 0 + u' 1 0 - 1 / 2) ^ 2 + 1 / 2 * (u' 0 0 - u' 1 0) ^ 2 := by ring
    nlinarith [sq_nonneg (u' 0 0 + u' 1 0 - 1 / 2), sq_nonneg (u' 0 0 - u' 1 0)]
  have hFWD : P.IsFWD := (P.isFWD_iff_exists_isOptimal).mpr ⟨xStar, uStar, hopt⟩
  exact ⟨hFWD, hopt, lambdaReform_fwd_of_primal P (by norm_num : 0 < 2) lam
    (midFinalLambda_strictMono zero_lt_one) (midFinalLambda_pos zero_lt_one)
    (midFinalLambda_last 1) hΩ hFWD hopt⟩

end Specializations

end Papers.arxiv_2112_00413

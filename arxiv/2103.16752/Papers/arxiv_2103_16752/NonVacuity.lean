module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianchao Bai, Yuxue Ma, Hao Sun, Miao
   Zhang, "Iteration complexity analysis of a partial LQP-based alternating direction method of
   multipliers", arXiv:2103.16752, https://arxiv.org/abs/2103.16752. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_16752.Counterexamples

/-!
# Multi-Block (`p = 2`) Non-Stationary Joint Non-Vacuity Witnesses (`arXiv:2103.16752`)

Provides concrete multi-block (`p = 2`) non-stationary joint non-vacuity witnesses for both
`ADMM-LQP` and `eADMM-LQP`, verifying that all standing hypotheses of the global convergence and
ergodic/nonergodic iteration-complexity theorems are jointly satisfiable with active off-diagonal
block coupling `A_0^\top A_1 \ne 0` and larger dual stepsize `\tau = 3/2 > 1`.

## Main declarations

- `twoBlockAdmmIter`, `twoBlock_admm_joint_nonvacuity`: concrete `p = 2` non-stationary
  `ADMM-LQP` trajectory with active off-diagonal block coupling and `\tau = 3/2 > 1`.
- `twoBlockEAdmmIter`, `twoBlock_eadmm_joint_nonvacuity`: concrete `p = 2` non-stationary
  `eADMM-LQP` trajectory with smooth-plus-nonsmooth composite objective and `\tau = 3/2 > 1`.
-/

namespace Papers.arxiv_2103_16752

open scoped InnerProductSpace Matrix

public section

private noncomputable def twoBlockStepX
    (w : VarW 2 1 1 (fun _ ↦ 1)) (i : Fin 2) (hxi : w.1 i ∈ posOrthant 1) :
    { z : EuclideanSpace ℝ (Fin 1) // z ∈ posOrthant 1 ∧
      ∀ x ∈ nonnegOrthant 1,
        0 ≤ (x 0 - 1) ^ 2 - (z 0 - 1) ^ 2 +
          inner ℝ (x - z)
            (-(Matrix.toEuclideanLin (1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ w.2.2) +
              (1 : ℝ) • Matrix.toEuclideanLin (1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ
                (Matrix.toEuclideanLin (1 : Matrix (Fin 1) (Fin 1) ℝ) z +
                  (∑ j : Fin 2, if j = i then (0 : EuclideanSpace ℝ (Fin 1))
                    else Matrix.toEuclideanLin (1 : Matrix (Fin 1) (Fin 1) ℝ) (w.1 j)) +
                  Matrix.toEuclideanLin (1 : Matrix (Fin 1) (Fin 1) ℝ) w.2.1 -
                  (2 : ℝ) • ceUnitVec) +
              (3 : ℝ) • lqpGrad (1 / 2 : ℝ) (w.1 i) z) } := by
  let rest : EuclideanSpace ℝ (Fin 1) :=
    (∑ j : Fin 2, if j = i then (0 : EuclideanSpace ℝ (Fin 1))
      else Matrix.toEuclideanLin (1 : Matrix (Fin 1) (Fin 1) ℝ) (w.1 j)) +
    Matrix.toEuclideanLin (1 : Matrix (Fin 1) (Fin 1) ℝ) w.2.1 - (2 : ℝ) • ceUnitVec
  let q : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun z ↦
    -(Matrix.toEuclideanLin (1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ w.2.2) +
      (1 : ℝ) • Matrix.toEuclideanLin (1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ
        (Matrix.toEuclideanLin (1 : Matrix (Fin 1) (Fin 1) ℝ) z + rest)
  have hq_eq : ∀ z : EuclideanSpace ℝ (Fin 1), q z = z + (rest - w.2.2) := by
    intro z
    ext j
    have hj : j = 0 := Subsingleton.elim j 0
    subst hj
    simp only [q, Matrix.transpose_one, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
      PiLp.neg_apply, smul_eq_mul, mat1_toEuclideanLin_apply, Matrix.one_apply_eq]
    ring
  have hq_mono : GameTheory.IsMonotoneOperatorOn (nonnegOrthant 1) q := by
    intro u _ v _
    rw [hq_eq u, hq_eq v, add_sub_add_right_eq_sub, real_inner_self_eq_norm_sq]
    exact sq_nonneg _
  have hq_cont : ContinuousOn q (nonnegOrthant 1) := by
    have hc : Continuous (fun z : EuclideanSpace ℝ (Fin 1) ↦ z + (rest - w.2.2)) :=
      continuous_id.add continuous_const
    exact (hc.congr fun z ↦ (hq_eq z).symm).continuousOn
  have hθ_conv : ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin 1) ↦ (x 0 - 1) ^ 2) := by
    refine ⟨convex_univ, fun u _ v _ a b₀ ha hb₀ hab ↦ ?_⟩
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hcomb : a * u 0 + b₀ * v 0 - 1 = a * (u 0 - 1) + b₀ * (v 0 - 1) := by
      calc
        a * u 0 + b₀ * v 0 - 1 = a * u 0 + b₀ * v 0 - (a + b₀) * 1 := by rw [hab, mul_one]
        _ = a * (u 0 - 1) + b₀ * (v 0 - 1) := by ring
    rw [hcomb]
    have hdiff : a * (u 0 - 1) ^ 2 + b₀ * (v 0 - 1) ^ 2 -
        (a * (u 0 - 1) + b₀ * (v 0 - 1)) ^ 2 = a * b₀ * (u 0 - v 0) ^ 2 := by
      calc
        a * (u 0 - 1) ^ 2 + b₀ * (v 0 - 1) ^ 2 - (a * (u 0 - 1) + b₀ * (v 0 - 1)) ^ 2
          = (a + b₀) * (a * (u 0 - 1) ^ 2 + b₀ * (v 0 - 1) ^ 2) -
              (a * (u 0 - 1) + b₀ * (v 0 - 1)) ^ 2 := by rw [hab, one_mul]
        _ = a * b₀ * (u 0 - v 0) ^ 2 := by ring
    have hnn : 0 ≤ a * b₀ * (u 0 - v 0) ^ 2 := by positivity
    linarith
  have hex := existsUnique_posOrthant_lqp_vi
    (p := fun _ : Fin 1 ↦ (3 : ℝ)) (fun _ ↦ by norm_num)
    (μ := (1 / 2 : ℝ)) (by norm_num)
    hq_mono hq_cont hθ_conv hxi
  let z := Classical.choose hex.exists
  have hz := Classical.choose_spec hex.exists
  refine ⟨z, hz.1, fun x hx_nn ↦ ?_⟩
  have hv := hz.2 x hx_nn
  have hdiag :
      Matrix.toEuclideanLin (Matrix.diagonal (fun _ : Fin 1 ↦ (3 : ℝ)))
        (lqpGrad (1 / 2 : ℝ) (w.1 i) z) =
      (3 : ℝ) • lqpGrad (1 / 2 : ℝ) (w.1 i) z := by
    ext j
    have hj : j = 0 := Subsingleton.elim j 0
    subst hj
    change (Matrix.diagonal (fun _ : Fin 1 ↦ (3 : ℝ)) *ᵥ
      (lqpGrad (1 / 2 : ℝ) (w.1 i) z).ofLp) 0 = _
    simp
  have hrest : Matrix.toEuclideanLin (1 : Matrix (Fin 1) (Fin 1) ℝ) z + rest =
      Matrix.toEuclideanLin (1 : Matrix (Fin 1) (Fin 1) ℝ) z +
        (∑ j : Fin 2, if j = i then (0 : EuclideanSpace ℝ (Fin 1))
          else Matrix.toEuclideanLin (1 : Matrix (Fin 1) (Fin 1) ℝ) (w.1 j)) +
        Matrix.toEuclideanLin (1 : Matrix (Fin 1) (Fin 1) ℝ) w.2.1 - (2 : ℝ) • ceUnitVec := by
    dsimp only [rest]
    abel
  rw [← hrest]
  rwa [hdiag] at hv

private noncomputable def twoBlockAdmmRec :
    ∀ _k : ℕ, { p : VarW 2 1 1 (fun _ ↦ 1) × EuclideanSpace ℝ (Fin 1) //
      ∀ i : Fin 2, p.1.1 i ∈ posOrthant 1 }
  | 0 => ⟨((fun _ ↦ (2 : ℝ) • ceUnitVec, ceUnitVec, 0), 0),
      fun _ j ↦ by fin_cases j; simp [ceUnitVec_apply]⟩
  | k + 1 =>
      let prev := twoBlockAdmmRec k
      let xNext : PrimalX 2 (fun _ ↦ 1) := fun i ↦ (twoBlockStepX prev.1.1 i (prev.2 i)).1
      let lamH : EuclideanSpace ℝ (Fin 1) :=
        prev.1.1.2.2 - ((0 : ℝ) * 1) •
          (blockMul (fun _ : Fin 2 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) xNext +
            Matrix.toEuclideanLin (1 : Matrix (Fin 1) (Fin 1) ℝ) prev.1.1.2.1 -
            (2 : ℝ) • ceUnitVec)
      let yNext : EuclideanSpace ℝ (Fin 1) :=
        ((1 / 2 : ℝ) * (lamH 0 - (xNext 0 0 + xNext 1 0 - 2))) • ceUnitVec
      let lamNext : EuclideanSpace ℝ (Fin 1) :=
        lamH - ((3 / 2 : ℝ) * 1) •
          (blockMul (fun _ : Fin 2 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) xNext +
            Matrix.toEuclideanLin (1 : Matrix (Fin 1) (Fin 1) ℝ) yNext -
            (2 : ℝ) • ceUnitVec)
      ⟨((xNext, yNext, lamNext), lamH),
        fun i ↦ (twoBlockStepX prev.1.1 i (prev.2 i)).2.1⟩

/-- Concrete two-block (`p = 2`) non-stationary `AdmmLqpIterates` trajectory with active
off-diagonal coupling `A_0^\top A_1 = [1] \ne 0` and larger dual stepsize `\tau = 3/2 > 1`. -/
noncomputable def twoBlockAdmmIter :
    AdmmLqpIterates
      (fun _ : Fin 2 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
      (1 : Matrix (Fin 1) (Fin 1) ℝ)
      ((2 : ℝ) • ceUnitVec)
      (fun _ : Fin 2 ↦ fun x : EuclideanSpace ℝ (Fin 1) ↦ (x 0 - 1) ^ 2)
      (fun y : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * (y 0) ^ 2)
      (Set.univ : Set (EuclideanSpace ℝ (Fin 1)))
      (fun _ : Fin 2 ↦ (3 : ℝ))
      (1 / 2 : ℝ) (1 : ℝ) (0 : ℝ) (3 / 2 : ℝ) where
  w k := (twoBlockAdmmRec k).1.1
  lamHalf k := (twoBlockAdmmRec (k + 1)).1.2
  x0_pos i := (twoBlockAdmmRec 0).2 i
  x_succ_pos k i := (twoBlockAdmmRec (k + 1)).2 i
  x_succ_vi k i x hx_nn :=
    (twoBlockStepX (twoBlockAdmmRec k).1.1 i ((twoBlockAdmmRec k).2 i)).2.2 x hx_nn
  lamHalf_eq _ := by rfl
  y_succ_mem _ := Set.mem_univ _
  y_succ_vi k y _ := by
    rw [inner_euc1]
    dsimp only [twoBlockAdmmRec]
    rw [blockMul_def, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul,
      ceUnitVec_apply, Matrix.transpose_one, mat1_toEuclideanLin_apply, Matrix.one_apply_eq,
      one_mul, mul_one, zero_smul, sub_zero]
    set sX : ℝ :=
      (twoBlockStepX (twoBlockAdmmRec k).1.1 0 ((twoBlockAdmmRec k).2 0)).1 0 +
      (twoBlockStepX (twoBlockAdmmRec k).1.1 1 ((twoBlockAdmmRec k).2 1)).1 0
    set lH : ℝ := (twoBlockAdmmRec k).1.1.2.2 0
    refine le_trans (by positivity :
        (0 : ℝ) ≤ (1 / 2 : ℝ) * (y 0 - (1 / 2 : ℝ) * (lH - (sX - 2))) ^ 2)
      (le_of_eq ?_)
    ring
  lam_succ_eq _ := by rfl

/-- Joint non-vacuity of all `ADMM-LQP` convergence and rate hypotheses on a non-stationary
two-block (`p = 2`) trajectory with `(A_0^\top A_1) \ne 0` and `\tau = 3/2 > 1`, yielding
global convergence to a saddle point `w^\infty \in \mathcal{W}^*`. -/
theorem twoBlock_admm_joint_nonvacuity :
    twoBlockAdmmIter.w 0 ≠ (fun _ ↦ ceUnitVec, 0, 0) ∧
    ((fun _ : Fin 2 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0)ᵀ *
      (fun _ : Fin 2 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) 1 ≠ 0 ∧
    IsVISol
      (fun _ : Fin 2 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
      (1 : Matrix (Fin 1) (Fin 1) ℝ)
      ((2 : ℝ) • ceUnitVec)
      (fun _ : Fin 2 ↦ fun x : EuclideanSpace ℝ (Fin 1) ↦ (x 0 - 1) ^ 2)
      (fun y : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * (y 0) ^ 2)
      Set.univ
      (fun _ ↦ ceUnitVec, 0, 0) ∧
    (∃ wInf : VarW 2 1 1 (fun _ ↦ 1),
      IsVISol
        (fun _ : Fin 2 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
        (1 : Matrix (Fin 1) (Fin 1) ℝ)
        ((2 : ℝ) • ceUnitVec)
        (fun _ : Fin 2 ↦ fun x : EuclideanSpace ℝ (Fin 1) ↦ (x 0 - 1) ^ 2)
        (fun y : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * (y 0) ^ 2)
        Set.univ wInf ∧
      Filter.Tendsto twoBlockAdmmIter.w Filter.atTop (nhds wInf)) := by
  have hwStar : IsVISol
      (fun _ : Fin 2 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
      (1 : Matrix (Fin 1) (Fin 1) ℝ)
      ((2 : ℝ) • ceUnitVec)
      (fun _ : Fin 2 ↦ fun x : EuclideanSpace ℝ (Fin 1) ↦ (x 0 - 1) ^ 2)
      (fun y : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * (y 0) ^ 2)
      Set.univ
      (fun _ ↦ ceUnitVec, 0, 0) := by
    rw [isVISol_iff]
    refine ⟨⟨fun _ j ↦ by fin_cases j; simp [ceUnitVec_apply], Set.mem_univ _⟩, fun w _ ↦ ?_⟩
    simp only [thetaObj_apply, innerW_def, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, viOp_fst,
      viOp_snd_fst, viOp_snd_snd, blockMul_def, Fin.sum_univ_two, ceUnitVec_apply,
      PiLp.zero_apply, Matrix.transpose_one, map_zero, neg_zero, inner_zero_right]
    have hfeas2 : Matrix.toEuclideanLin (1 : Matrix (Fin 1) (Fin 1) ℝ) ceUnitVec +
        Matrix.toEuclideanLin (1 : Matrix (Fin 1) (Fin 1) ℝ) ceUnitVec + 0 -
        (2 : ℝ) • ceUnitVec = 0 := by
      ext j; fin_cases j
      simp [ceUnitVec_apply]
      ring
    rw [hfeas2, inner_zero_right]
    norm_num
    positivity
  refine ⟨?_, ?_, hwStar, ?_⟩
  · intro heq
    have h21 := congrArg (fun z : VarW 2 1 1 (fun _ ↦ 1) ↦ z.2.1 0) heq
    simp [twoBlockAdmmIter, twoBlockAdmmRec, ceUnitVec_apply] at h21
  · intro h0
    have h00 := congrFun (congrFun h0 0) 0
    simp at h00
  · have hA_inj : ∀ i : Fin 2, Function.Injective
        (Matrix.toEuclideanLin ((fun _ : Fin 2 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) i)) := by
      intro _ u v huv; ext j; fin_cases j
      simpa [mat1_toEuclideanLin_apply] using congrFun (congrArg WithLp.ofLp huv) 0
    have hB_inj : Function.Injective
        (Matrix.toEuclideanLin (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
      intro u v huv; ext j; fin_cases j
      simpa [mat1_toEuclideanLin_apply] using congrFun (congrArg WithLp.ofLp huv) 0
    have hf_lsc : ∀ i : Fin 2, LowerSemicontinuousOn
        (fun x : EuclideanSpace ℝ (Fin 1) ↦ (x 0 - 1) ^ 2) (nonnegOrthant 1) := fun _ ↦
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.sub
        continuous_const).pow 2).lowerSemicontinuous.lowerSemicontinuousOn _
    have hg_lsc : LowerSemicontinuousOn
        (fun y : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * (y 0) ^ 2) Set.univ :=
      (continuous_const.mul
        (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous).pow
          2)).lowerSemicontinuous.lowerSemicontinuousOn _
    have hr_bound : ∀ i : Fin 2,
        (3 : ℝ) * 1 *
          ‖Matrix.toEuclideanCLM (𝕜 := ℝ)
            (((fun _ : Fin 2 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) i)ᵀ *
              (fun _ : Fin 2 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) i)‖ ≤ 3 := by
      intro _
      simp only [Matrix.transpose_one, mul_one]
      linarith [opNorm_one_mat1_le]
    have hK : ((0 : ℝ), (3 / 2 : ℝ)) ∈ stepsizeRegionK := by
      simp only [mem_stepsizeRegionK_iff]; norm_num
    exact (global_convergence hA_inj hB_inj isClosed_univ hf_lsc hg_lsc
      (fun _ ↦ by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hr_bound hK ⟨_, hwStar⟩ twoBlockAdmmIter).2.2

private noncomputable def twoBlockEAdmmRec :
    ∀ _k : ℕ, { p : VarW 2 1 1 (fun _ ↦ 1) × EuclideanSpace ℝ (Fin 1) //
      ∀ i : Fin 2, p.1.1 i ∈ posOrthant 1 }
  | 0 => ⟨((fun _ ↦ (2 : ℝ) • ceUnitVec, ceUnitVec, 0), 0),
      fun _ j ↦ by fin_cases j; simp [ceUnitVec_apply]⟩
  | k + 1 =>
      let prev := twoBlockEAdmmRec k
      let xNext : PrimalX 2 (fun _ ↦ 1) := fun i ↦ (twoBlockStepX prev.1.1 i (prev.2 i)).1
      let lamH : EuclideanSpace ℝ (Fin 1) :=
        prev.1.1.2.2 - ((0 : ℝ) * 1) •
          (blockMul (fun _ : Fin 2 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) xNext +
            Matrix.toEuclideanLin (1 : Matrix (Fin 1) (Fin 1) ℝ) prev.1.1.2.1 -
            (2 : ℝ) • ceUnitVec)
      let c4 : ℝ := 2 * prev.1.1.2.1 0 + lamH 0 - (xNext 0 0 + xNext 1 0 - 2)
      let yNext : EuclideanSpace ℝ (Fin 1) := ((1 / 4 : ℝ) * ceShrink c4) • ceUnitVec
      let lamNext : EuclideanSpace ℝ (Fin 1) :=
        lamH - ((3 / 2 : ℝ) * 1) •
          (blockMul (fun _ : Fin 2 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) xNext +
            Matrix.toEuclideanLin (1 : Matrix (Fin 1) (Fin 1) ℝ) yNext -
            (2 : ℝ) • ceUnitVec)
      ⟨((xNext, yNext, lamNext), lamH),
        fun i ↦ (twoBlockStepX prev.1.1 i (prev.2 i)).2.1⟩

/-- Concrete two-block (`p = 2`) non-stationary `EAdmmLqpIterates` trajectory for
`g(y) = \frac{1}{2}y_0^2` (`L_g = 1`) plus nonsmooth `h(y) = |y_0|` and `\tau = 3/2 > 1`. -/
noncomputable def twoBlockEAdmmIter :
    EAdmmLqpIterates
      (fun _ : Fin 2 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
      (1 : Matrix (Fin 1) (Fin 1) ℝ)
      ((2 : ℝ) • ceUnitVec)
      (fun _ : Fin 2 ↦ fun x : EuclideanSpace ℝ (Fin 1) ↦ (x 0 - 1) ^ 2)
      (fun y : EuclideanSpace ℝ (Fin 1) ↦ y)
      (fun y : EuclideanSpace ℝ (Fin 1) ↦ |y 0|)
      ((4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) -
        (1 : ℝ) • ((1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ * (1 : Matrix (Fin 1) (Fin 1) ℝ)))
      (fun _ : Fin 2 ↦ (3 : ℝ))
      (1 / 2 : ℝ) (1 : ℝ) (0 : ℝ) (3 / 2 : ℝ) where
  w k := (twoBlockEAdmmRec k).1.1
  lamHalf k := (twoBlockEAdmmRec (k + 1)).1.2
  x0_pos i := (twoBlockEAdmmRec 0).2 i
  x_succ_pos k i := (twoBlockEAdmmRec (k + 1)).2 i
  x_succ_vi k i x hx_nn :=
    (twoBlockStepX (twoBlockEAdmmRec k).1.1 i ((twoBlockEAdmmRec k).2 i)).2.2 x hx_nn
  lamHalf_eq _ := by rfl
  y_succ_vi k y := by
    have hD_lin :
        Matrix.toEuclideanLin
          ((4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) -
            (1 : ℝ) • ((1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ * (1 : Matrix (Fin 1) (Fin 1) ℝ))) =
        (3 : ℝ) • LinearMap.id := by
      ext u j
      have hj : j = 0 := Subsingleton.elim j 0
      subst hj
      change (((4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) -
        (1 : ℝ) • ((1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ * (1 : Matrix (Fin 1) (Fin 1) ℝ))) *ᵥ
          u.ofLp) 0 = ((3 : ℝ) • u) 0
      simp [Matrix.sub_mulVec, Matrix.smul_mulVec]
      ring
    rw [hD_lin, inner_euc1]
    dsimp only [twoBlockEAdmmRec]
    rw [blockMul_def, Fin.sum_univ_two]
    simp only [LinearMap.smul_apply, LinearMap.id_apply, PiLp.sub_apply, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, ceUnitVec_apply, Matrix.transpose_one,
      mat1_toEuclideanLin_apply, Matrix.one_apply_eq, one_mul, mul_one, zero_smul,
      sub_zero]
    set sX : ℝ :=
      (twoBlockStepX (twoBlockEAdmmRec k).1.1 0 ((twoBlockEAdmmRec k).2 0)).1 0 +
      (twoBlockStepX (twoBlockEAdmmRec k).1.1 1 ((twoBlockEAdmmRec k).2 1)).1 0
    set yk : ℝ := (twoBlockEAdmmRec k).1.1.2.1 0
    set lH : ℝ := (twoBlockEAdmmRec k).1.1.2.2 0
    set c4 : ℝ := 2 * yk + lH - (sX - 2)
    have hsh := ceShrink_vi c4 (4 * y 0)
    have ha1 : |4 * y 0| = 4 * |y 0| := by rw [abs_mul, abs_of_pos (by norm_num)]
    have ha2 : |(1 / 4 : ℝ) * ceShrink c4| = (1 / 4 : ℝ) * |ceShrink c4| := by
      rw [abs_mul, abs_of_pos (by norm_num)]
    rw [ha1] at hsh
    rw [ha2]
    have hid :
        (y 0 - (1 / 4 : ℝ) * ceShrink c4) *
          (yk - lH + (sX + (1 / 4 : ℝ) * ceShrink c4 - 2) +
            3 * ((1 / 4 : ℝ) * ceShrink c4 - yk)) =
        (1 / 4 : ℝ) * ((4 * y 0 - ceShrink c4) * (ceShrink c4 - c4)) := by
      dsimp [c4]
      ring
    rw [hid]
    linarith
  lam_succ_eq _ := by rfl

/-- Joint non-vacuity of all `eADMM-LQP` convergence and rate hypotheses on a non-stationary
two-block (`p = 2`) composite trajectory, yielding global convergence to a saddle point
`w^\infty \in \mathcal{W}^*`. -/
theorem twoBlock_eadmm_joint_nonvacuity :
    twoBlockEAdmmIter.w 0 ≠ (fun _ ↦ ceUnitVec, 0, 0) ∧
    IsVISol
      (fun _ : Fin 2 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
      (1 : Matrix (Fin 1) (Fin 1) ℝ)
      ((2 : ℝ) • ceUnitVec)
      (fun _ : Fin 2 ↦ fun x : EuclideanSpace ℝ (Fin 1) ↦ (x 0 - 1) ^ 2)
      (fun y : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * (y 0) ^ 2 + |y 0|)
      Set.univ
      (fun _ ↦ ceUnitVec, 0, 0) ∧
    (∃ wInf : VarW 2 1 1 (fun _ ↦ 1),
      IsVISol
        (fun _ : Fin 2 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
        (1 : Matrix (Fin 1) (Fin 1) ℝ)
        ((2 : ℝ) • ceUnitVec)
        (fun _ : Fin 2 ↦ fun x : EuclideanSpace ℝ (Fin 1) ↦ (x 0 - 1) ^ 2)
        (fun y : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * (y 0) ^ 2 + |y 0|)
        Set.univ wInf ∧
      Filter.Tendsto twoBlockEAdmmIter.w Filter.atTop (nhds wInf)) := by
  have hwStar : IsVISol
      (fun _ : Fin 2 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
      (1 : Matrix (Fin 1) (Fin 1) ℝ)
      ((2 : ℝ) • ceUnitVec)
      (fun _ : Fin 2 ↦ fun x : EuclideanSpace ℝ (Fin 1) ↦ (x 0 - 1) ^ 2)
      (fun y : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * (y 0) ^ 2 + |y 0|)
      Set.univ
      (fun _ ↦ ceUnitVec, 0, 0) := by
    rw [isVISol_iff]
    refine ⟨⟨fun _ j ↦ by fin_cases j; simp [ceUnitVec_apply], Set.mem_univ _⟩, fun w _ ↦ ?_⟩
    simp only [thetaObj_apply, innerW_def, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, viOp_fst,
      viOp_snd_fst, viOp_snd_snd, blockMul_def, Fin.sum_univ_two, ceUnitVec_apply,
      PiLp.zero_apply, map_zero, neg_zero, inner_zero_right, abs_zero]
    have hfeas2 : Matrix.toEuclideanLin (1 : Matrix (Fin 1) (Fin 1) ℝ) ceUnitVec +
        Matrix.toEuclideanLin (1 : Matrix (Fin 1) (Fin 1) ℝ) ceUnitVec + 0 -
        (2 : ℝ) • ceUnitVec = 0 := by
      ext j; fin_cases j
      simp [ceUnitVec_apply]
      ring
    rw [hfeas2, inner_zero_right]
    norm_num
    positivity
  refine ⟨?_, hwStar, ?_⟩
  · intro heq
    have h21 := congrArg (fun z : VarW 2 1 1 (fun _ ↦ 1) ↦ z.2.1 0) heq
    simp [twoBlockEAdmmIter, twoBlockEAdmmRec, ceUnitVec_apply] at h21
  · have hA_inj : ∀ i : Fin 2, Function.Injective
        (Matrix.toEuclideanLin ((fun _ : Fin 2 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) i)) := by
      intro _ u v huv; ext j; fin_cases j
      simpa [mat1_toEuclideanLin_apply] using congrFun (congrArg WithLp.ofLp huv) 0
    have hB_inj : Function.Injective
        (Matrix.toEuclideanLin (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
      intro u v huv; ext j; fin_cases j
      simpa [mat1_toEuclideanLin_apply] using congrFun (congrArg WithLp.ofLp huv) 0
    have hf_lsc : ∀ i : Fin 2, LowerSemicontinuousOn
        (fun x : EuclideanSpace ℝ (Fin 1) ↦ (x 0 - 1) ^ 2) (nonnegOrthant 1) := fun _ ↦
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.sub
        continuous_const).pow 2).lowerSemicontinuous.lowerSemicontinuousOn _
    have hg_conv : ConvexOn ℝ Set.univ
        (fun y : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * (y 0) ^ 2) := by
      refine ⟨convex_univ, fun u _ v _ a b₀ ha hb₀ hab ↦ ?_⟩
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have hdiff : a * (u 0) ^ 2 + b₀ * (v 0) ^ 2 - (a * u 0 + b₀ * v 0) ^ 2 =
          a * b₀ * (u 0 - v 0) ^ 2 := by
        calc
          a * (u 0) ^ 2 + b₀ * (v 0) ^ 2 - (a * u 0 + b₀ * v 0) ^ 2
            = (a + b₀) * (a * (u 0) ^ 2 + b₀ * (v 0) ^ 2) - (a * u 0 + b₀ * v 0) ^ 2 := by
                rw [hab, one_mul]
          _ = a * b₀ * (u 0 - v 0) ^ 2 := by ring
      have hnn : 0 ≤ a * b₀ * (u 0 - v 0) ^ 2 := by positivity
      linarith
    have hh_lsc : LowerSemicontinuousOn
        (fun y : EuclideanSpace ℝ (Fin 1) ↦ |y 0|) Set.univ := by
      have hc : Continuous (fun y : EuclideanSpace ℝ (Fin 1) ↦ |y 0|) :=
        continuous_abs.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous
      exact hc.lowerSemicontinuous.lowerSemicontinuousOn _
    have hgrad : ∀ y : EuclideanSpace ℝ (Fin 1),
        HasGradientAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * (z 0) ^ 2) y y := by
      intro y
      rw [hasGradientAt_iff_tendsto]
      have hlim : Filter.Tendsto (fun z : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * ‖z - y‖)
          (nhds y) (nhds 0) := by
        have hc : Continuous (fun z : EuclideanSpace ℝ (Fin 1) ↦ ‖z - y‖) :=
          (continuous_id.sub continuous_const).norm
        simpa using tendsto_const_nhds.mul (hc.tendsto y)
      refine squeeze_zero (fun _ ↦ by positivity) (fun z ↦ ?_) hlim
      have hrem : ‖(1 / 2 : ℝ) * (z 0) ^ 2 - (1 / 2 : ℝ) * (y 0) ^ 2 - inner ℝ y (z - y)‖ =
          (1 / 2 : ℝ) * ‖z - y‖ ^ 2 := by
        rw [inner_euc1, PiLp.sub_apply, norm_sq_euc1, PiLp.sub_apply, Real.norm_eq_abs]
        have hid : (1 / 2 : ℝ) * (z 0) ^ 2 - (1 / 2 : ℝ) * (y 0) ^ 2 - y 0 * (z 0 - y 0) =
            (1 / 2 : ℝ) * (z 0 - y 0) ^ 2 := by ring
        rw [hid, abs_of_nonneg (by positivity)]
      rw [hrem]
      by_cases hzy : ‖z - y‖ = 0
      · rw [hzy, inv_zero, zero_mul, mul_zero]
      · have hzy_pos : 0 < ‖z - y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzy)
        exact le_of_eq (by field_simp [ne_of_gt hzy_pos])
    have hr_bound : ∀ i : Fin 2,
        (3 : ℝ) * 1 *
          ‖Matrix.toEuclideanCLM (𝕜 := ℝ)
            (((fun _ : Fin 2 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) i)ᵀ *
              (fun _ : Fin 2 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) i)‖ ≤ 3 := by
      intro _
      simp only [Matrix.transpose_one, mul_one]
      linarith [opNorm_one_mat1_le]
    have hK : ((0 : ℝ), (3 / 2 : ℝ)) ∈ stepsizeRegionK := by
      simp only [mem_stepsizeRegionK_iff]; norm_num
    have hσ : (1 : ℝ) * ‖Matrix.toEuclideanCLM (𝕜 := ℝ)
        ((1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ * (1 : Matrix (Fin 1) (Fin 1) ℝ))‖ +
        ((3 - (0 : ℝ)) / (1 + (0 : ℝ))) * 1 ≤ 4 := by
      simp only [Matrix.transpose_one, mul_one]
      linarith [opNorm_one_mat1_le]
    exact (eadmm_global_convergence hA_inj hB_inj hf_lsc hg_conv hh_lsc hgrad
      zero_le_one (fun _ _ ↦ by simp) (fun _ ↦ by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hr_bound hK hσ ⟨_, hwStar⟩ twoBlockEAdmmIter).2.2

end

end Papers.arxiv_2103_16752

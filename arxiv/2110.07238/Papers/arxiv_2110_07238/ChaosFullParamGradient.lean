module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonas M. Mikhaeil, Zahra Monfared, Daniel
   Durstewitz, "On the difficulty of learning chaotic dynamics with RNNs", arXiv:2110.07238
   (v1), https://arxiv.org/abs/2110.07238. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_07238.ChaosAndGeneralCriteria

import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Full-Parameter and Coordinate-Pigeonhole Theorem 2(ii) Extensions

This module provides the full-parameter surjective and coordinate-pigeonhole forms of Theorem 2(ii)
(Section 3.3, Appendix A.2.2, lines 513--521 and 1772--1839 of `neurips_2022.tex`) for
`StandardRNN`:

- `StandardRNN.tendsto_fderiv_paramOrbit_bias_and_stepLoss_atTop`: derives BPTT and step-loss
  `fderiv` divergence with respect to the full bias vector `b ∈ ℝ^M` directly from
  `HasTopLyapunovExp` (`0 < lam`), non-vanishing activation derivatives `f'(preact_r i) ≠ 0`,
  `hnc`, and `hDL`, with no directional coupling assumption (`hdir`).
- `StandardRNN.exists_weightEntry_forcing_unbounded_of_hasTopLyapunovExp`: proves by coordinate
  pigeonhole that whenever `HasTopLyapunovExp` holds with `0 < lam`, `z_r ≠ 0`, and
  `∀ i, f'(preact_r i) ≠ 0`, at least one weight entry `(m, k)` has exponentially unbounded
  propagated single-step forcing `clmSubProd Dz (r + 1) T dθ_{m,k}` along a subsequence.
- `witnessSaddleRNN_full_bias_diverge`: unconditional `M = 2` joint witness on
  `witnessSaddleRNN`.
-/

public section

namespace Papers.arxiv_2110_07238

open Filter Matrix Topology
open scoped Matrix.Norms.L2Operator

section FullParamTheorem2

/-- **Theorem 2(ii) for full bias vector on `StandardRNN` (no `hdir` assumption)**:
whenever `HasTopLyapunovExp` holds with `lam > 0` and every coordinate of `f'(preact_r)` is
nonzero, `Dθ r` is surjective, so `fderiv` of both the state orbit and step-loss with respect to
the full bias vector `b` diverge under `hnc` and `hDL`. -/
theorem StandardRNN.tendsto_fderiv_paramOrbit_bias_and_stepLoss_atTop {N M : ℕ}
    (rnn : StandardRNN N M) (s : ℕ → Fin N → ℝ) (z₀ : EuclideanSpace ℝ (Fin M)) (f' : ℝ → ℝ)
    (L : ℕ → EuclideanSpace ℝ (Fin M) → ℝ) (DL : ℕ → EuclideanSpace ℝ (Fin M) →L[ℝ] ℝ)
    (r : ℕ) {lam δ : ℝ} (hlam : 0 < lam) (hδ : 0 < δ)
    (hf : ∀ t (i : Fin M),
      let zt := seqOrbit (fun u ↦ rnn.step (s u)) z₀ t
      HasDerivAt rnn.act (f' (rnn.preact (s t) zt i)) (rnn.preact (s t) zt i))
    (hf'_ne : ∀ i : Fin M,
      let zt := seqOrbit (fun u ↦ rnn.step (s u)) z₀ r
      f' (rnn.preact (s r) zt i) ≠ 0)
    (hL : ∀ T, HasFDerivAt (L T) (DL T) (seqOrbit (fun u ↦ rnn.step (s u)) z₀ T))
    (hlyap : HasTopLyapunovExp
      (fun t ↦ rnn.jacobianMatrix f' (s t) (seqOrbit (fun u ↦ rnn.step (s u)) z₀ t)) lam)
    (hnc :
      let b₀ : EuclideanSpace ℝ (Fin M) := (EuclideanSpace.equiv (Fin M) ℝ).symm rnn.bias
      let F : ℕ → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M) →
          EuclideanSpace ℝ (Fin M) :=
        fun t b z ↦ (rnn.withBias b).step (s t) z
      let zt := fun t ↦ paramOrbit F z₀ b₀ t
      let Dθ : ℕ → EuclideanSpace ℝ (Fin M) →L[ℝ] EuclideanSpace ℝ (Fin M) := fun t ↦
        Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal fun i ↦ f' (rnn.preact (s t) (zt t) i))
      let Dz : ℕ → EuclideanSpace ℝ (Fin M) →L[ℝ] EuclideanSpace ℝ (Fin M) := fun t ↦
        Matrix.toEuclideanCLM (𝕜 := ℝ) (rnn.jacobianMatrix f' (s t) (zt t))
      ∃ c > 0, ∀ᶠ T : ℕ in atTop,
        c * ‖(clmSubProd Dz (r + 1) T).comp (Dθ r)‖ ≤ ‖bpttTangent Dθ Dz T‖)
    (hDL :
      let b₀ : EuclideanSpace ℝ (Fin M) := (EuclideanSpace.equiv (Fin M) ℝ).symm rnn.bias
      let F : ℕ → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M) →
          EuclideanSpace ℝ (Fin M) :=
        fun t b z ↦ (rnn.withBias b).step (s t) z
      let zt := fun t ↦ paramOrbit F z₀ b₀ t
      let Dθ : ℕ → EuclideanSpace ℝ (Fin M) →L[ℝ] EuclideanSpace ℝ (Fin M) := fun t ↦
        Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal fun i ↦ f' (rnn.preact (s t) (zt t) i))
      let Dz : ℕ → EuclideanSpace ℝ (Fin M) →L[ℝ] EuclideanSpace ℝ (Fin M) := fun t ↦
        Matrix.toEuclideanCLM (𝕜 := ℝ) (rnn.jacobianMatrix f' (s t) (zt t))
      ∀ᶠ T : ℕ in atTop,
        δ * ‖bpttTangent Dθ Dz T‖ ≤ ‖(DL T).comp (bpttTangent Dθ Dz T)‖) :
    let b₀ : EuclideanSpace ℝ (Fin M) := (EuclideanSpace.equiv (Fin M) ℝ).symm rnn.bias
    let F : ℕ → EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M) →
        EuclideanSpace ℝ (Fin M) :=
      fun t b z ↦ (rnn.withBias b).step (s t) z
    let zt := fun t ↦ paramOrbit F z₀ b₀ t
    let Dθ : ℕ → EuclideanSpace ℝ (Fin M) →L[ℝ] EuclideanSpace ℝ (Fin M) := fun t ↦
      Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal fun i ↦ f' (rnn.preact (s t) (zt t) i))
    let Dz : ℕ → EuclideanSpace ℝ (Fin M) →L[ℝ] EuclideanSpace ℝ (Fin M) := fun t ↦
      Matrix.toEuclideanCLM (𝕜 := ℝ) (rnn.jacobianMatrix f' (s t) (zt t))
    (∀ T, HasFDerivAt (fun b ↦ paramOrbit F z₀ b T) (bpttTangent Dθ Dz T) b₀) ∧
    (∀ T, HasFDerivAt (fun b ↦ totalLoss L F z₀ b T)
      (∑ t ∈ Finset.range T, (DL t).comp (bpttTangent Dθ Dz t)) b₀) ∧
    Tendsto (fun T ↦ ‖fderiv ℝ (fun b ↦ paramOrbit F z₀ b T) b₀‖) atTop atTop ∧
    Tendsto (fun T ↦ ‖fderiv ℝ (fun b ↦ L T (paramOrbit F z₀ b T)) b₀‖) atTop atTop := by
  intro b₀ F zt Dθ Dz
  have hzt_eq : ∀ t, paramOrbit F z₀ b₀ t = seqOrbit (fun u ↦ rnn.step (s u)) z₀ t := fun t ↦ by
    induction t with
    | zero => rfl
    | succ n ih =>
      simp only [paramOrbit_succ, seqOrbit_succ, F, ih]
      dsimp only [b₀]
      rw [StandardRNN.withBias_self]
  have hstep_fderiv : ∀ T, HasFDerivAt (fun b ↦ paramOrbit F z₀ b T)
      (bpttTangent Dθ Dz T) b₀ := fun T ↦ by
    refine hasFDerivAt_paramOrbit F z₀ b₀ Dθ Dz T fun t _ ↦ ?_
    exact rnn.hasFDerivAt_withBias (s t) (zt t) (by simpa only [zt, hzt_eq t] using hf t)
  have hloss_fderiv : ∀ T, HasFDerivAt (fun b ↦ totalLoss L F z₀ b T)
      (∑ t ∈ Finset.range T, (DL t).comp (bpttTangent Dθ Dz t)) b₀ := fun T ↦
    hasFDerivAt_totalLoss L F z₀ b₀ T Dθ Dz DL
      (fun t _ ↦ rnn.hasFDerivAt_withBias (s t) (zt t) (by
        simpa only [zt, hzt_eq t] using hf t))
      (fun t _ ↦ (hzt_eq t).symm ▸ hL t)
  have hsurj : Function.Surjective (Dθ r) := fun v ↦ by
    refine ⟨(EuclideanSpace.equiv (Fin M) ℝ).symm
      (fun i ↦ v i / f' (rnn.preact (s r) (zt r) i)), ?_⟩
    ext i
    dsimp only [Dθ]
    rw [toEuclideanCLM_eq_symm_mulVec]
    change (Matrix.diagonal (fun j ↦ f' (rnn.preact (s r) (zt r) j)) *ᵥ
      fun j ↦ v j / f' (rnn.preact (s r) (zt r) j)) i = v i
    rw [Matrix.mulVec_diagonal]
    exact mul_div_cancel₀ _ (by simpa only [zt, hzt_eq r] using hf'_ne i)
  have hlyap_clm : HasTopLyapunovExpCLM Dz lam := by
    have hclm := hasTopLyapunovExp_iff_clm.mp hlyap
    have hDz_eq : Dz = fun t ↦ Matrix.toEuclideanCLM (𝕜 := ℝ)
        (rnn.jacobianMatrix f' (s t) (seqOrbit (fun u ↦ rnn.step (s u)) z₀ t)) :=
      funext fun t ↦ by simp only [Dz, zt, hzt_eq t]
    rwa [hDz_eq]
  have hdiv_all := tendsto_norm_bpttTangent_and_loss_atTop_of_noncancellation
    Dθ Dz DL r hlam hlyap_clm hsurj hδ hnc hDL
  refine ⟨hstep_fderiv, hloss_fderiv, ?_, ?_⟩
  · refine hdiv_all.1.congr fun T ↦ ?_
    rw [(hstep_fderiv T).fderiv]
  · refine hdiv_all.2.congr fun T ↦ ?_
    have hLT : HasFDerivAt (fun b ↦ L T (paramOrbit F z₀ b T))
        ((DL T).comp (bpttTangent Dθ Dz T)) b₀ :=
      ((hzt_eq T).symm ▸ hL T).comp b₀ (hstep_fderiv T)
    rw [hLT.fderiv]

/-- **Theorem 2(ii) coordinate-wise pigeonhole divergence for `StandardRNN` weights**:
if `HasTopLyapunovExp` holds with `lam > 0`, `zt r ≠ 0`, and `∀ i, f' (preact_r i) ≠ 0`, then
there exists a weight coordinate `(m, k)` whose propagated immediate forcing vector
`clmSubProd Dz (r + 1) T (dθ_{m,k} r)` is exponentially unbounded along a subsequence. -/
theorem StandardRNN.exists_weightEntry_forcing_unbounded_of_hasTopLyapunovExp {N M : ℕ}
    (rnn : StandardRNN N M) (s : ℕ → Fin N → ℝ) (z₀ : EuclideanSpace ℝ (Fin M)) (f' : ℝ → ℝ)
    (r : ℕ) {lam : ℝ} (hlam : 0 < lam)
    (hz_ne : seqOrbit (fun u ↦ rnn.step (s u)) z₀ r ≠ 0)
    (hf'_ne : ∀ i : Fin M,
      f' (rnn.preact (s r) (seqOrbit (fun u ↦ rnn.step (s u)) z₀ r) i) ≠ 0)
    (hlyap : HasTopLyapunovExp
      (fun t ↦ rnn.jacobianMatrix f' (s t) (seqOrbit (fun u ↦ rnn.step (s u)) z₀ t)) lam) :
    let zt := fun t ↦ seqOrbit (fun u ↦ rnn.step (s u)) z₀ t
    let Dz : ℕ → EuclideanSpace ℝ (Fin M) →L[ℝ] EuclideanSpace ℝ (Fin M) := fun t ↦
      Matrix.toEuclideanCLM (𝕜 := ℝ) (rnn.jacobianMatrix f' (s t) (zt t))
    ∃ m k : Fin M,
      let dθ_mk : EuclideanSpace ℝ (Fin M) :=
        (zt r k * f' (rnn.preact (s r) (zt r) m)) • EuclideanSpace.single m (1 : ℝ)
      ∃ c > 0, ∃ C > 0, ∀ N₀ : ℕ, ∃ T ≥ N₀,
        C * Real.exp (c * (T : ℝ)) ≤ ‖clmSubProd Dz (r + 1) T dθ_mk‖ := by
  intro zt Dz
  have hk_ex : ∃ k : Fin M, zt r k ≠ 0 := by
    by_contra hno
    push Not at hno
    exact hz_ne (PiLp.ext hno)
  obtain ⟨k, hk⟩ := hk_ex
  have : Nonempty (Fin M) := ⟨k⟩
  have hm_pos : 0 < M := Fin.pos k
  have hlyap_clm : HasTopLyapunovExpCLM Dz lam := hasTopLyapunovExp_iff_clm.mp hlyap
  obtain ⟨c, hc, C, hC, T₀, hsub⟩ := hlyap_clm.exists_exp_le_norm_clmSubProd hlam (r + 1)
  have hbasis_bound : ∀ L : EuclideanSpace ℝ (Fin M) →L[ℝ] EuclideanSpace ℝ (Fin M),
      ‖L‖ ≤ ∑ m : Fin M, ‖L (EuclideanSpace.single m (1 : ℝ))‖ := by
    intro L
    refine ContinuousLinearMap.opNorm_le_bound _
      (Finset.sum_nonneg fun m _ ↦ norm_nonneg _) fun x ↦ ?_
    have hx : x = ∑ m : Fin M, x m • EuclideanSpace.single m (1 : ℝ) := by
      ext i
      simp [EuclideanSpace.single, Pi.single_apply]
    have hLx : L x = ∑ m : Fin M, x m • L (EuclideanSpace.single m (1 : ℝ)) := by
      conv_lhs => rw [hx]
      simp [map_sum, map_smul]
    calc
      ‖L x‖ = ‖∑ m : Fin M, x m • L (EuclideanSpace.single m (1 : ℝ))‖ := by rw [hLx]
      _ ≤ ∑ m : Fin M, ‖x m • L (EuclideanSpace.single m (1 : ℝ))‖ := norm_sum_le _ _
      _ = ∑ m : Fin M, |x m| * ‖L (EuclideanSpace.single m (1 : ℝ))‖ := by
        refine Finset.sum_congr rfl fun m _ ↦ by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ∑ m : Fin M, ‖x‖ * ‖L (EuclideanSpace.single m (1 : ℝ))‖ := by
        refine Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x m
      _ = (∑ m : Fin M, ‖L (EuclideanSpace.single m (1 : ℝ))‖) * ‖x‖ := by
        rw [← Finset.mul_sum, mul_comm]
  have hfreq : ∃ m : Fin M, ∀ N₀ : ℕ, ∃ T ≥ N₀,
      ((1 : ℝ) / (M : ℝ)) * (C * Real.exp (c * (T : ℝ))) ≤
        ‖clmSubProd Dz (r + 1) T (EuclideanSpace.single m (1 : ℝ))‖ := by
    by_contra hnone
    push Not at hnone
    choose N_m hN_m using hnone
    let Nmax := Finset.univ.sup N_m
    let T := max T₀ Nmax
    have hT_ge : T ≥ T₀ := le_max_left _ _
    have hsum_lt : ∑ m : Fin M, ‖clmSubProd Dz (r + 1) T (EuclideanSpace.single m (1 : ℝ))‖ <
        C * Real.exp (c * (T : ℝ)) := by
      have hlt_m : ∀ m : Fin M,
          ‖clmSubProd Dz (r + 1) T (EuclideanSpace.single m (1 : ℝ))‖ <
            ((1 : ℝ) / (M : ℝ)) * (C * Real.exp (c * (T : ℝ))) := fun m ↦
        hN_m m T (le_trans (Finset.le_sup (Finset.mem_univ m)) (le_max_right _ _))
      calc
        ∑ m : Fin M, ‖clmSubProd Dz (r + 1) T (EuclideanSpace.single m (1 : ℝ))‖
            < ∑ _m : Fin M, ((1 : ℝ) / (M : ℝ)) * (C * Real.exp (c * (T : ℝ))) :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun m _ ↦ hlt_m m
        _ = C * Real.exp (c * (T : ℝ)) := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
          field_simp
    have hcontra := (hsub T hT_ge).trans (hbasis_bound (clmSubProd Dz (r + 1) T))
    linarith
  obtain ⟨m, hm_freq⟩ := hfreq
  let α : ℝ := |zt r k * f' (rnn.preact (s r) (zt r) m)|
  have hα : 0 < α := abs_pos.mpr (mul_ne_zero hk (hf'_ne m))
  refine ⟨m, k, c, hc, α * ((1 / (M : ℝ)) * C), by positivity, fun N₀ ↦ ?_⟩
  obtain ⟨T, hTN₀, hT⟩ := hm_freq N₀
  refine ⟨T, hTN₀, ?_⟩
  rw [map_smul, norm_smul, Real.norm_eq_abs]
  calc
    α * ((1 / (M : ℝ)) * C) * Real.exp (c * (T : ℝ)) =
        α * (((1 : ℝ) / (M : ℝ)) * (C * Real.exp (c * (T : ℝ)))) := by ring
    _ ≤ α * ‖clmSubProd Dz (r + 1) T (EuclideanSpace.single m (1 : ℝ))‖ :=
        mul_le_mul_of_nonneg_left hT hα.le

/-- Concrete `M = 2` unconditional joint witness for
`StandardRNN.tendsto_fderiv_paramOrbit_bias_and_stepLoss_atTop` on `witnessSaddleRNN`, deriving
full-bias BPTT and loss-gradient divergence directly from `HasTopLyapunovExp` (`log 2 > 0`) with
zero `hdiv` or `hdir` hypotheses. -/
theorem witnessSaddleRNN_full_bias_diverge :
    let b₀ : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm witnessSaddleRNN.bias
    let z₀ : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 1]
    let L : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ z ↦ (z 0) ^ 2
    let F : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →
        EuclideanSpace ℝ (Fin 2) :=
      fun _ b z ↦ (witnessSaddleRNN.withBias b).step 0 z
    Tendsto (fun T ↦ ‖fderiv ℝ (fun b ↦ paramOrbit F z₀ b T) b₀‖) atTop atTop ∧
    Tendsto (fun T ↦ ‖fderiv ℝ (fun b ↦ L T (paramOrbit F z₀ b T)) b₀‖) atTop atTop := by
  intro b₀ z₀ L F
  let s : ℕ → Fin 1 → ℝ := fun _ ↦ 0
  let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1 / 2]
  have hjac : ∀ z, witnessSaddleRNN.jacobianMatrix (fun _ ↦ 1) 0 z = D := fun z ↦ by
    rw [StandardRNN.jacobianMatrix_def, witnessSaddleRNN_weight]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [D]
  have horb0 : ∀ t, (seqOrbit (fun _ ↦ witnessSaddleRNN.step 0) z₀ t) 0 = (2 : ℝ) ^ t := by
    intro t
    induction t with
    | zero => simp [z₀]
    | succ k ih =>
      simp only [seqOrbit_succ, StandardRNN.step_apply, StandardRNN.preact_apply]
      simp only [witnessSaddleRNN_weight, Matrix.mulVec_diagonal,
        witnessSaddleRNN_inputWeight, Matrix.zero_mulVec, Pi.zero_apply,
        witnessSaddleRNN_bias, add_zero, witnessSaddleRNN_act, id_eq]
      simp [ih, pow_succ']
  have hpowD : ∀ n : ℕ, D ^ n = Matrix.diagonal ![(2 : ℝ) ^ n, (1 / 2 : ℝ) ^ n] := fun n ↦ by
    induction n with
    | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
    | succ k ih =>
      rw [pow_succ', ih, Matrix.diagonal_mul_diagonal]
      ext i j; fin_cases i <;> fin_cases j <;> simp [pow_succ']
  have hnorm_diag : ∀ k : ℕ,
      ‖Matrix.diagonal ![(2 : ℝ) ^ k, (1 / 2 : ℝ) ^ k]‖ = (2 : ℝ) ^ k := fun k ↦ by
    rw [Matrix.l2_opNorm_diagonal]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_) ?_
    · fin_cases i
      · change |(2 : ℝ) ^ k| ≤ (2 : ℝ) ^ k; rw [abs_of_pos (by positivity)]
      · change |(1 / 2 : ℝ) ^ k| ≤ (2 : ℝ) ^ k
        rw [abs_of_pos (by positivity)]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) k
    · simpa [abs_of_pos (pow_pos (by norm_num : (0 : ℝ) < 2) k)] using
        (norm_le_pi_norm ![(2 : ℝ) ^ k, (1 / 2 : ℝ) ^ k] 0)
  have hnorm_mat : ∀ n : ℕ, ‖matProd (fun t ↦ witnessSaddleRNN.jacobianMatrix (fun _ ↦ 1) 0
      (seqOrbit (fun _ ↦ witnessSaddleRNN.step 0) z₀ t)) n‖ = (2 : ℝ) ^ n := fun n ↦ by
    have hfun : (fun t ↦ witnessSaddleRNN.jacobianMatrix (fun _ ↦ 1) 0
        (seqOrbit (fun _ ↦ witnessSaddleRNN.step 0) z₀ t)) = fun _ ↦ D := funext fun _ ↦ hjac _
    rw [hfun, matProd_const, hpowD n, hnorm_diag n]
  have hlyap : HasTopLyapunovExp (fun t ↦ witnessSaddleRNN.jacobianMatrix (fun _ ↦ 1) 0
      (seqOrbit (fun _ ↦ witnessSaddleRNN.step 0) z₀ t)) (Real.log 2) := by
    refine ⟨Eventually.of_forall fun n ↦ by rw [hnorm_mat n]; positivity,
      tendsto_const_nhds.congr' (eventually_ge_atTop 1 |>.mono fun n hn ↦ ?_)⟩
    dsimp only
    rw [hnorm_mat n, Real.log_pow, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (by omega))]
  let DL : ℕ → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := fun t ↦
    ((2 : ℝ) * (2 : ℝ) ^ t) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  have hL : ∀ t : ℕ, HasFDerivAt (L t) (DL t)
      (seqOrbit (fun _ ↦ witnessSaddleRNN.step 0) z₀ t) := fun t ↦ by
    have hp := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
      (x := seqOrbit (fun _ ↦ witnessSaddleRNN.step 0) z₀ t)
    have heq : L t = fun z ↦ (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) z) *
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) z) := funext fun z ↦ sq (z 0)
    rw [heq]
    refine (hp.fun_mul hp).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    have h0 := horb0 t
    change (seqOrbit (fun _ ↦ witnessSaddleRNN.step 0) z₀ t 0) * v 0 +
        (seqOrbit (fun _ ↦ witnessSaddleRNN.step 0) z₀ t 0) * v 0 =
      ((2 : ℝ) * (2 : ℝ) ^ t) * v 0
    rw [h0]; ring
  let Dθ : ℕ → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := fun _ ↦
    Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal fun _ ↦ (1 : ℝ))
  let Dz : ℕ → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := fun _ ↦
    Matrix.toEuclideanCLM (𝕜 := ℝ) D
  have hDθ_id : ∀ t, Dθ t = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := fun _ ↦ by
    ext v i; dsimp only [Dθ]; rw [toEuclideanCLM_eq_symm_mulVec]; simp
  have hsub_norm : ∀ T ≥ 1,
      ‖(clmSubProd Dz 1 T).comp (Dθ 0)‖ = (2 : ℝ) ^ (T - 1) := fun T _ ↦ by
    rw [hDθ_id 0, ContinuousLinearMap.comp_id]
    have hDz_sub : clmSubProd Dz 1 T =
        Matrix.toEuclideanCLM (𝕜 := ℝ) (matSubProd (fun _ ↦ D) 1 T) := by
      rw [show Dz = fun _ ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) D from rfl, ← toEuclideanCLM_matSubProd]
    rw [hDz_sub, Matrix.l2_opNorm_toEuclideanCLM, matSubProd_def, matProd_const, hpowD,
      hnorm_diag (T - 1)]
  have htan_eq : ∀ T : ℕ, bpttTangent Dθ Dz T =
      Matrix.toEuclideanCLM (𝕜 := ℝ)
        (Matrix.diagonal ![∑ k ∈ Finset.range T, (2 : ℝ) ^ k,
          ∑ k ∈ Finset.range T, (1 / 2 : ℝ) ^ k]) := by
    intro T
    induction T with
    | zero =>
      ext v i
      rw [bpttTangent_zero, toEuclideanCLM_eq_symm_mulVec]
      fin_cases i <;> simp [Matrix.mulVec_diagonal]
    | succ m ih =>
      rw [bpttTangent_succ, ih, hDθ_id m]
      have hgeom : ∀ r : ℝ,
          ∑ k ∈ Finset.range (m + 1), r ^ k = 1 + r * ∑ k ∈ Finset.range m, r ^ k := fun r ↦ by
        rw [Finset.sum_range_succ', pow_zero, Finset.mul_sum]
        simp_rw [← pow_succ']
        ring
      ext v i
      simp only [add_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply]
      dsimp only [Dz]
      rw [toEuclideanCLM_eq_symm_mulVec, toEuclideanCLM_eq_symm_mulVec,
        toEuclideanCLM_eq_symm_mulVec]
      fin_cases i
      · simp [D, Matrix.mulVec_diagonal, hgeom]; ring
      · simp [D, Matrix.mulVec_diagonal]; simp only [← inv_pow, hgeom]; ring
  have htan_e0 : ∀ T ≥ 1, (2 : ℝ) ^ (T - 1) ≤ ‖bpttTangent Dθ Dz T‖ := fun T hT ↦ by
    have hev := (bpttTangent Dθ Dz T).le_opNorm (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
    have hunit : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1 :=
      (EuclideanSpace.orthonormal_single (𝕜 := ℝ)).1 0
    rw [hunit, mul_one] at hev
    have hcoord : (∑ k ∈ Finset.range T, (2 : ℝ) ^ k) ≤
        ‖bpttTangent Dθ Dz T (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))‖ := by
      have h0 := PiLp.norm_apply_le
        (bpttTangent Dθ Dz T (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) 0
      rw [htan_eq T, toEuclideanCLM_eq_symm_mulVec] at h0 ⊢
      have hval : ((EuclideanSpace.equiv (Fin 2) ℝ).symm
          (Matrix.diagonal ![∑ k ∈ Finset.range T, (2 : ℝ) ^ k,
            ∑ k ∈ Finset.range T, (1 / 2 : ℝ) ^ k] *ᵥ
            (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)).ofLp)) 0 =
          ∑ k ∈ Finset.range T, (2 : ℝ) ^ k := by
        simp [EuclideanSpace.single]
      rw [hval, Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun k _ ↦ by positivity)] at h0
      exact h0
    have hmem : (2 : ℝ) ^ (T - 1) ≤ ∑ k ∈ Finset.range T, (2 : ℝ) ^ k :=
      Finset.single_le_sum (f := fun k ↦ (2 : ℝ) ^ k) (fun k _ ↦ by positivity)
        (Finset.mem_range.mpr (by omega))
    exact (hmem.trans hcoord).trans hev
  have htan_norm : ∀ T ≥ 1,
      ‖bpttTangent Dθ Dz T‖ = ∑ k ∈ Finset.range T, (2 : ℝ) ^ k := fun T _ ↦ by
    rw [htan_eq T, Matrix.l2_opNorm_toEuclideanCLM, Matrix.l2_opNorm_diagonal]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg
        (Finset.sum_nonneg fun k _ ↦ by positivity)).mpr fun i ↦ ?_) ?_
    · fin_cases i
      · change |∑ k ∈ Finset.range T, (2 : ℝ) ^ k| ≤ ∑ k ∈ Finset.range T, (2 : ℝ) ^ k
        rw [abs_of_nonneg (Finset.sum_nonneg fun k _ ↦ by positivity)]
      · change |∑ k ∈ Finset.range T, (1 / 2 : ℝ) ^ k| ≤ ∑ k ∈ Finset.range T, (2 : ℝ) ^ k
        rw [abs_of_nonneg (Finset.sum_nonneg fun k _ ↦ by positivity)]
        exact Finset.sum_le_sum fun k _ ↦ pow_le_pow_left₀ (by norm_num) (by norm_num) k
    · have h0 := norm_le_pi_norm ![∑ k ∈ Finset.range T, (2 : ℝ) ^ k,
        ∑ k ∈ Finset.range T, (1 / 2 : ℝ) ^ k] 0
      change |∑ k ∈ Finset.range T, (2 : ℝ) ^ k| ≤ _ at h0
      rw [abs_of_nonneg (Finset.sum_nonneg fun k _ ↦ by positivity)] at h0
      exact h0
  have hspec := witnessSaddleRNN.tendsto_fderiv_paramOrbit_bias_and_stepLoss_atTop s z₀
    (fun _ ↦ 1) L DL 0 (Real.log_pos one_lt_two) one_pos
    (fun _ _ ↦ by rw [witnessSaddleRNN_act]; exact hasDerivAt_id _)
    (fun _ ↦ one_ne_zero) hL hlyap ?_ ?_
  · exact ⟨hspec.2.2.1, hspec.2.2.2⟩
  · refine ⟨1, one_pos, eventually_ge_atTop 1 |>.mono fun T hT ↦ ?_⟩
    dsimp only
    rw [show (fun t ↦ Matrix.toEuclideanCLM (𝕜 := ℝ)
        (witnessSaddleRNN.jacobianMatrix (fun _ ↦ 1) (s t)
          (paramOrbit (fun t b z ↦ (witnessSaddleRNN.withBias b).step (s t) z) z₀ b₀ t))) =
      Dz from funext fun _ ↦ by rw [hjac]]
    rw [show (fun t ↦ Matrix.toEuclideanCLM (𝕜 := ℝ)
        (Matrix.diagonal fun _ : Fin 2 ↦ (1 : ℝ))) = Dθ from rfl]
    rw [one_mul, show (0 + 1 : ℕ) = 1 from rfl, hsub_norm T hT]
    exact htan_e0 T hT
  · refine eventually_ge_atTop 1 |>.mono fun T hT ↦ ?_
    dsimp only
    rw [show (fun t ↦ Matrix.toEuclideanCLM (𝕜 := ℝ)
        (witnessSaddleRNN.jacobianMatrix (fun _ ↦ 1) (s t)
          (paramOrbit (fun t b z ↦ (witnessSaddleRNN.withBias b).step (s t) z) z₀ b₀ t))) =
      Dz from funext fun _ ↦ by rw [hjac]]
    rw [show (fun t ↦ Matrix.toEuclideanCLM (𝕜 := ℝ)
        (Matrix.diagonal fun _ : Fin 2 ↦ (1 : ℝ))) = Dθ from rfl]
    rw [one_mul, htan_norm T hT]
    have hle := ((DL T).comp (bpttTangent Dθ Dz T)).le_opNorm (EuclideanSpace.single (0 : Fin 2) 1)
    rw [(EuclideanSpace.orthonormal_single (𝕜 := ℝ)).1 0, mul_one] at hle
    have hval : ‖((DL T).comp (bpttTangent Dθ Dz T)) (EuclideanSpace.single (0 : Fin 2) 1)‖ =
        (2 * (2 : ℝ) ^ T) * ∑ k ∈ Finset.range T, (2 : ℝ) ^ k := by
      rw [ContinuousLinearMap.comp_apply, htan_eq T, toEuclideanCLM_eq_symm_mulVec]
      dsimp only [DL]
      have hcoord0 : EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
          ((EuclideanSpace.equiv (Fin 2) ℝ).symm
            (Matrix.diagonal ![∑ k ∈ Finset.range T, (2 : ℝ) ^ k,
              ∑ k ∈ Finset.range T, (1 / 2 : ℝ) ^ k] *ᵥ
              (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)).ofLp)) =
            ∑ k ∈ Finset.range T, (2 : ℝ) ^ k := by
        simp [EuclideanSpace.single]
      simp only [smul_apply, smul_eq_mul]
      rw [hcoord0, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    rw [hval] at hle
    have h2 : (1 : ℝ) ≤ 2 * (2 : ℝ) ^ T := by
      have : (1 : ℝ) ≤ 2 ^ T := one_le_pow₀ one_le_two
      linarith
    exact (le_mul_of_one_le_left (Finset.sum_nonneg fun k _ ↦ by positivity) h2).trans hle

end FullParamTheorem2

end Papers.arxiv_2110_07238

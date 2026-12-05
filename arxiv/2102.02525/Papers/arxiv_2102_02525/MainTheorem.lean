module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kai Liang, Youlong Wu, "Improved
   Communication Efficiency for Distributed Mean Estimation with Side Information",
   arXiv:2102.02525 (v1), https://arxiv.org/abs/2102.02525. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Papers.arxiv_2102_02525.ChainMRBounds

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Sound Corollary 1 for `chainMR`, Minimax Theorem 2, and Remark 1 Contraction Factor

Formalization of the sound `chainMR` Corollary 1 recursion (`chainMR_corollary_bound`,
`chainMREstimator_worstCase_bound`), the minimax upper bound of Theorem 2 for
optimal $r$-bit protocols $\pi^*$ (achieved via the baseline Wyner-Ziv slack rather than
$Q_{\textnormal{Pro}}$), and the exact Remark 1 contraction factor on
`improvedRegion` from Liang and Wu (`arXiv:2102.02525v1`, Section IV-B and Appendix A).
-/

public section

namespace Papers.arxiv_2102_02525

open MeasureTheory ProbabilityTheory Real Finset
open scoped BigOperators ENNReal

/-! ### Nonnegativity of `chainDistSq`, Corollary 1 for `chainMR`, Theorem 2, and Remark 1 -/

private theorem chainDistSqRev_nonneg (n : ℕ) (Δs : Fin n → ℝ) (Δc : Fin n → Fin n → ℝ) :
    ∀ rev : List (Fin n), 0 ≤ chainDistSqRev n Δs Δc rev
  | [] => by rw [chainDistSqRev_nil]
  | [i₁] => by rw [chainDistSqRev_singleton]; exact sq_nonneg _
  | i_t :: i_prev :: rest => by
      have ih := chainDistSqRev_nonneg n Δs Δc (i_prev :: rest)
      rw [chainDistSqRev_cons_cons]
      have hA : 0 ≤ (Δs (((i_t :: i_prev :: rest).reverse).head (by simp))) ^ 2 +
          edgeWeightSum (fun a b ↦ (Δc a b) ^ 2) (i_t :: i_prev :: rest).reverse := by
        have h := revChainWeight_nonneg (n := n)
          (Δs' := fun a ↦ (Δs a) ^ 2) (Δc' := fun a b ↦ (Δc a b) ^ 2)
          (fun _ ↦ sq_nonneg _) (fun _ _ ↦ sq_nonneg _) (i_t :: i_prev :: rest)
        rwa [revChainWeight_eq_forward _ _ _ (List.cons_ne_nil _ _)] at h
      dsimp only
      exact add_nonneg (le_max_of_le_left (mul_nonneg (Nat.cast_nonneg _) hA))
        (mul_nonneg (by norm_num) ih)

/-- Nonnegativity of `chainDistSq n Δs Δc L` for every client chain `L`. -/
theorem chainDistSq_nonneg {n : ℕ} (Δs : Fin n → ℝ) (Δc : Fin n → Fin n → ℝ)
    {target : Fin n} (L : ClientChain n target) : 0 ≤ chainDistSq n Δs Δc L := by
  rw [chainDistSq_def]; exact chainDistSqRev_nonneg n Δs Δc L.nodes.reverse

private theorem chainMRRev_corollary_aux {n d' : ℕ} (hn : 2 ≤ n) (hd' : 1 ≤ d')
    {W : Matrix (Fin d') (Fin d') ℝ} (hW : W.IsHadamard)
    {x y : Fin n → EuclideanSpace ℝ (Fin d')} {Δs : Fin n → ℝ} {Δc : Fin n → Fin n → ℝ}
    (hxy : ValidDistances x y Δs Δc) :
    ∀ (revNodes : List (Fin n)) (hrev : revNodes ≠ []),
      let k := wynerZivK n
      let Δs' := fun a ↦ chainSideParam n d' (Δs a)
      let Δc' := fun a b ↦ chainEdgeParam n d' (Δc a b)
      let D := chainDistSqRev n Δs Δc revNodes
      let P := (rademacherSignMeasure d').prod unitIntervalMeasure
      ∫ p : (Fin d' → ℝ) × ℝ,
          ‖chainMRRev k W Δs' Δc' x y p.1 p.2 revNodes - x (revNodes.head hrev)‖ ^ 2 ∂P ≤
        24 * D * Real.log (Real.sqrt n) / ((k : ℝ) - 2) ^ 2 + 154 * D / (n : ℝ) ∧
      ‖(∫ p : (Fin d' → ℝ) × ℝ,
          chainMRRev k W Δs' Δc' x y p.1 p.2 revNodes ∂P) - x (revNodes.head hrev)‖ ^ 2 ≤
        154 * D / (n : ℝ)
  | [], hrev => False.elim (hrev rfl)
  | [i₁], _ => by
      have hk := le_trans (by norm_num : 4 ≤ 8) (eight_le_wynerZivK hn)
      simpa only [List.head_cons, chainDistSqRev_singleton] using
        chainMR_alpha_beta_base (k := wynerZivK n) (by omega) hd' hk hW hxy i₁
  | i_t :: i_prev :: rest, _ => by
      intro k Δs' Δc' D P
      have hn_pos : (0 : ℝ) < n := by positivity
      have hk : 4 ≤ k := le_trans (by norm_num) (eight_le_wynerZivK hn)
      have hlog_nn : 0 ≤ Real.log (Real.sqrt n) := Real.log_nonneg (by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ n)))
      have ih := chainMRRev_corollary_aux hn hd' hW hxy (i_prev :: rest)
        (List.cons_ne_nil i_prev rest)
      dsimp only [List.head_cons] at ih
      have hstep := chainMR_alpha_beta_step (k := k) (by omega) hd' hk hW hxy i_t i_prev rest
      dsimp only at hstep
      set l : ℕ := (i_t :: i_prev :: rest).length
      set D_prev : ℝ := chainDistSqRev n Δs Δc (i_prev :: rest)
      have hD_prev : 0 ≤ D_prev := chainDistSqRev_nonneg n Δs Δc (i_prev :: rest)
      set A : ℝ := revChainWeight (fun a ↦ (Δs a) ^ 2) (fun a b ↦ (Δc a b) ^ 2)
        (i_t :: i_prev :: rest)
      have hA_eq : A = (Δs ((i_t :: i_prev :: rest).reverse.head (by simp))) ^ 2 +
          edgeWeightSum (fun a b ↦ (Δc a b) ^ 2) (i_t :: i_prev :: rest).reverse :=
        revChainWeight_eq_forward _ _ _ (List.cons_ne_nil _ _)
      have hD_eq : D = max ((l : ℝ) * A) (chainCoeffC l n / 154 * (A + (Δc i_prev i_t) ^ 2) +
          3 * (n : ℝ) * D_prev / 154) + 3 * D_prev := by
        dsimp [D]; rw [chainDistSqRev_cons_cons]; dsimp only
        rw [← hA_eq, List.length_reverse]
      set r : ℝ := 24 * Real.log (Real.sqrt n) / ((k : ℝ) - 2) ^ 2
      have hr_nn : 0 ≤ r := by positivity
      have hr_le : r ≤ 1 := by
        simpa [r, k, wynerZivK_def, wynerZivBits_def] using twentyfour_log_sqrt_div_sq_le_one_of hn
          (Nat.le_ceil (Real.logb 2 (2 + Real.sqrt (12 * Real.log n))))
      have hleft_D : (l : ℝ) * A + 3 * D_prev ≤ D := by
        rw [hD_eq]; exact add_le_add (le_max_left _ _) le_rfl
      have hright_D : chainCoeffC l n / 154 * (A + (Δc i_prev i_t) ^ 2) + 3 * D_prev ≤ D := by
        rw [hD_eq]
        have h3n : 0 ≤ 3 * (n : ℝ) * D_prev / 154 := by positivity
        linarith [le_max_right ((l : ℝ) * A)
          (chainCoeffC l n / 154 * (A + (Δc i_prev i_t) ^ 2) + 3 * (n : ℝ) * D_prev / 154)]
      have hih1 : ∫ p, ‖chainMRRev k W Δs' Δc' x y p.1 p.2 (i_prev :: rest) - x i_prev‖ ^ 2
            ∂P ≤ 24 * D_prev * Real.log (Real.sqrt n) / ((k : ℝ) - 2) ^ 2 +
              154 * D_prev / (n : ℝ) :=
        ih.1
      have hmse : ∫ p, ‖chainMRRev k W Δs' Δc' x y p.1 p.2 (i_t :: i_prev :: rest) - x i_t‖ ^ 2
            ∂P ≤ 24 * D * Real.log (Real.sqrt n) / ((k : ℝ) - 2) ^ 2 + 154 * D / (n : ℝ) := by
        have h1 : 24 * (l : ℝ) * A * Real.log (Real.sqrt n) / ((k : ℝ) - 2) ^ 2 +
            3 * (24 * D_prev * Real.log (Real.sqrt n) / ((k : ℝ) - 2) ^ 2) =
            r * ((l : ℝ) * A + 3 * D_prev) := by dsimp [r]; ring
        have h2 : chainCoeffC l n * (A + (Δc i_prev i_t) ^ 2) / (n : ℝ) +
            3 * (154 * D_prev / (n : ℝ)) =
            154 * (chainCoeffC l n / 154 * (A + (Δc i_prev i_t) ^ 2) + 3 * D_prev) / (n : ℝ) := by
          ring
        calc ∫ p, ‖chainMRRev k W Δs' Δc' x y p.1 p.2 (i_t :: i_prev :: rest) - x i_t‖ ^ 2 ∂P
            ≤ 24 * (l : ℝ) * A * Real.log (Real.sqrt n) / ((k : ℝ) - 2) ^ 2 +
                chainCoeffC l n * (A + (Δc i_prev i_t) ^ 2) / (n : ℝ) +
                3 * (24 * D_prev * Real.log (Real.sqrt n) / ((k : ℝ) - 2) ^ 2 +
                  154 * D_prev / (n : ℝ)) := by linarith [hstep.1, hih1]
          _ = r * ((l : ℝ) * A + 3 * D_prev) + 154 *
                (chainCoeffC l n / 154 * (A + (Δc i_prev i_t) ^ 2) + 3 * D_prev) / (n : ℝ) := by
              linarith [h1, h2]
          _ ≤ r * D + 154 * D / (n : ℝ) := by gcongr
          _ = 24 * D * Real.log (Real.sqrt n) / ((k : ℝ) - 2) ^ 2 + 154 * D / (n : ℝ) := by
              dsimp [r]; ring
      have hbias : ‖(∫ p, chainMRRev k W Δs' Δc' x y p.1 p.2 (i_t :: i_prev :: rest) ∂P) -
            x i_t‖ ^ 2 ≤ 154 * D / (n : ℝ) := by
        have h2 : 3 * (24 * D_prev * Real.log (Real.sqrt n) / ((k : ℝ) - 2) ^ 2) ≤ 3 * D_prev := by
          have h1 : 3 * (24 * D_prev * Real.log (Real.sqrt n) / ((k : ℝ) - 2) ^ 2) =
              (3 * D_prev) * r := by dsimp [r]; ring
          rw [h1]; nlinarith
        have h3 : chainCoeffC l n * (A + (Δc i_prev i_t) ^ 2) / (n : ℝ) +
            3 * (154 * D_prev / (n : ℝ)) + 3 * D_prev =
            154 * (chainCoeffC l n / 154 * (A + (Δc i_prev i_t) ^ 2) +
              3 * (n : ℝ) * D_prev / 154 + 3 * D_prev) / (n : ℝ) := by
          field_simp [hn_pos.ne']; ring
        have h4 : chainCoeffC l n / 154 * (A + (Δc i_prev i_t) ^ 2) +
            3 * (n : ℝ) * D_prev / 154 + 3 * D_prev ≤ D := by
          rw [hD_eq]; exact add_le_add (le_max_right _ _) le_rfl
        calc ‖(∫ p, chainMRRev k W Δs' Δc' x y p.1 p.2 (i_t :: i_prev :: rest) ∂P) - x i_t‖ ^ 2
            ≤ chainCoeffC l n * (A + (Δc i_prev i_t) ^ 2) / (n : ℝ) +
                3 * (154 * D_prev / (n : ℝ)) + 3 * D_prev := by linarith [hstep.2, hih1, h2]
          _ ≤ 154 * D / (n : ℝ) := h3 ▸ div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left h4 (by norm_num)) hn_pos.le
      dsimp only [List.head_cons]; exact ⟨hmse, hbias⟩

/-- Appendix A Corollary 1 for `chainMRVec` with `k = wynerZivK n` and
`2 ≤ n`. -/
theorem chainMR_corollary_bound {n d' : ℕ} (hn : 2 ≤ n) (hd' : 1 ≤ d')
    {W : Matrix (Fin d') (Fin d') ℝ} (hW : W.IsHadamard)
    {x y : Fin n → EuclideanSpace ℝ (Fin d')} {Δs : Fin n → ℝ} {Δc : Fin n → Fin n → ℝ}
    (hxy : ValidDistances x y Δs Δc) {target : Fin n} (L : ClientChain n target) :
    let k := wynerZivK n
    let Δs' := fun a ↦ chainSideParam n d' (Δs a)
    let Δc' := fun a b ↦ chainEdgeParam n d' (Δc a b)
    let D := chainDistSq n Δs Δc L
    let P := (rademacherSignMeasure d').prod unitIntervalMeasure
    ∫ p : (Fin d' → ℝ) × ℝ, ‖chainMRVec k W Δs' Δc' x y p.1 p.2 L - x target‖ ^ 2 ∂P ≤
        24 * D * Real.log (Real.sqrt n) / ((k : ℝ) - 2) ^ 2 + 154 * D / (n : ℝ) ∧
      ‖(∫ p : (Fin d' → ℝ) × ℝ, chainMRVec k W Δs' Δc' x y p.1 p.2 L ∂P) - x target‖ ^ 2 ≤
        154 * D / (n : ℝ) := by
  have hrev_ne : L.nodes.reverse ≠ [] := by simp [L.nonempty]
  have hhead : L.nodes.reverse.head hrev_ne = target := by rw [List.head_reverse]; exact L.last_eq
  simpa only [chainMRVec_def, chainDistSq_def, hhead] using
    chainMRRev_corollary_aux hn hd' hW hxy L.nodes.reverse hrev_ne

/-- Worst-case MSE and squared-bias bounds (`worstCaseMSE` and `worstCaseSqBias`) for
`chainMREstimator` over all `ValidDistances` inputs in `ℝ^d` (`2 ≤ n`, `1 ≤ d ≤ d'`). -/
theorem chainMREstimator_worstCase_bound {n d d' : ℕ} (hn : 2 ≤ n) (hd1 : 1 ≤ d) (hd : d ≤ d')
    {W : Matrix (Fin d') (Fin d') ℝ} (hW : W.IsHadamard)
    {Δs : Fin n → ℝ} {Δc : Fin n → Fin n → ℝ}
    (L : ∀ i : Fin n, ClientChain n i) (i : Fin n) :
    let k := wynerZivK n
    let D := chainDistSq n Δs Δc (L i)
    let P := (rademacherSignMeasure d').prod unitIntervalMeasure
    let Q := chainMREstimator n d d' k hd Δs Δc W L
    worstCaseMSE P Δs Δc Q i ≤
        ENNReal.ofReal (24 * D * Real.log (Real.sqrt n) / ((k : ℝ) - 2) ^ 2 +
          154 * D / (n : ℝ)) ∧
      worstCaseSqBias P Δs Δc Q i ≤ ENNReal.ofReal (154 * D / (n : ℝ)) := by
  intro k D P Q
  have hd' : 1 ≤ d' := le_trans hd1 hd
  have : IsProbabilityMeasure P := by dsimp [P]; infer_instance
  have hpad_sub : ∀ a b : EuclideanSpace ℝ (Fin d),
      zeroPadVec hd a - zeroPadVec hd b = zeroPadVec hd (a - b) := fun a b ↦ by
    ext j; simp only [PiLp.sub_apply, zeroPadVec_apply]; split_ifs <;> simp
  have hvalid_pad : ∀ x y : Fin n → EuclideanSpace ℝ (Fin d), ValidDistances x y Δs Δc →
      ValidDistances (fun a ↦ zeroPadVec hd (x a)) (fun a ↦ zeroPadVec hd (y a)) Δs Δc :=
    fun x y hxy ↦ (validDistances_def _ _ _ _).mpr ⟨hxy.nonneg_side, hxy.nonneg_pair,
      hxy.symm_pair,
      fun a ↦ by rw [hpad_sub, norm_zeroPadVec]; exact hxy.side_le a,
      fun a b ↦ by rw [hpad_sub, norm_zeroPadVec]; exact hxy.pair_le a b⟩
  have hest_eq_rev : ∀ x y : Fin n → EuclideanSpace ℝ (Fin d),
      (fun p : (Fin d' → ℝ) × ℝ ↦ Q.estimate i x y p) =
        fun p ↦ (unpadCLM d d') (chainMRRev k W (fun a ↦ chainSideParam n d' (Δs a))
          (fun a b ↦ chainEdgeParam n d' (Δc a b)) (fun a ↦ zeroPadVec hd (x a))
          (fun a ↦ zeroPadVec hd (y a)) p.1 p.2 (L i).nodes.reverse) := fun x y ↦ funext fun p ↦ by
    dsimp [Q]; rw [chainMREstimator_apply, chainMRVec_def, unpadCLM_apply]
  have hm_est : ∀ x y : Fin n → EuclideanSpace ℝ (Fin d),
      Measurable (fun p : (Fin d' → ℝ) × ℝ ↦ Q.estimate i x y p) := fun x y ↦ by
    rw [hest_eq_rev x y]
    exact (unpadCLM d d').continuous.measurable.comp
      (measurable_chainMRRev (k := k) W _ _ _ _ (L i).nodes.reverse)
  have hpt : ∀ (x y : Fin n → EuclideanSpace ℝ (Fin d)) (p : (Fin d' → ℝ) × ℝ),
      ‖Q.estimate i x y p - x i‖ ^ 2 ≤
        ‖chainMRRev k W (fun a ↦ chainSideParam n d' (Δs a))
          (fun a b ↦ chainEdgeParam n d' (Δc a b)) (fun a ↦ zeroPadVec hd (x a))
          (fun a ↦ zeroPadVec hd (y a)) p.1 p.2 (L i).nodes.reverse -
          zeroPadVec hd (x i)‖ ^ 2 := fun x y p ↦ by
    have hunpad : Q.estimate i x y p - x i = unpadVec (chainMRVec k W
        (fun a ↦ chainSideParam n d' (Δs a)) (fun a b ↦ chainEdgeParam n d' (Δc a b))
        (fun a ↦ zeroPadVec hd (x a)) (fun a ↦ zeroPadVec hd (y a)) p.1 p.2 (L i) -
        zeroPadVec hd (x i)) := by
      dsimp [Q]; rw [chainMREstimator_apply]; ext j; simp [lt_of_lt_of_le j.isLt hd]
    rw [hunpad, ← chainMRVec_def]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_unpadVec_le _) 2
  have hsub_int : ∀ x y : Fin n → EuclideanSpace ℝ (Fin d),
      Integrable (fun p : (Fin d' → ℝ) × ℝ ↦ ‖Q.estimate i x y p - x i‖ ^ 2) P := fun x y ↦
    (integrable_chainMRRev_err (k := k) hW (fun a ↦ chainSideParam n d' (Δs a))
      (fun a b ↦ chainEdgeParam n d' (Δc a b)) (fun a ↦ zeroPadVec hd (x a))
      (fun a ↦ zeroPadVec hd (y a)) (L i).nodes.reverse i).2.1.mono
      (((hm_est x y).sub measurable_const).norm.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun p ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]; exact hpt x y p)
  have hvec_int : ∀ x y : Fin n → EuclideanSpace ℝ (Fin d),
      Integrable (fun p : (Fin d' → ℝ) × ℝ ↦ chainMRVec k W
        (fun a ↦ chainSideParam n d' (Δs a)) (fun a b ↦ chainEdgeParam n d' (Δc a b))
        (fun a ↦ zeroPadVec hd (x a)) (fun a ↦ zeroPadVec hd (y a)) p.1 p.2 (L i)) P :=
    fun x y ↦ by
      simpa only [chainMRVec_def] using (integrable_chainMRRev_err (k := k) hW
        (fun a ↦ chainSideParam n d' (Δs a)) (fun a b ↦ chainEdgeParam n d' (Δc a b))
        (fun a ↦ zeroPadVec hd (x a)) (fun a ↦ zeroPadVec hd (y a)) (L i).nodes.reverse i).2.2
  have hQ_int : ∀ x y : Fin n → EuclideanSpace ℝ (Fin d), Integrable (Q.estimate i x y) P :=
    fun x y ↦ by
      have heq : Q.estimate i x y = fun p ↦ (unpadCLM d d') (chainMRVec k W
          (fun a ↦ chainSideParam n d' (Δs a)) (fun a b ↦ chainEdgeParam n d' (Δc a b))
          (fun a ↦ zeroPadVec hd (x a)) (fun a ↦ zeroPadVec hd (y a)) p.1 p.2 (L i)) :=
        funext fun p ↦ by dsimp [Q]; rw [chainMREstimator_apply, unpadCLM_apply]
      rw [heq]
      exact (unpadCLM d d').integrable_comp (hvec_int x y)
  refine ⟨worstCaseMSE_le (fun x y _ ↦ (hm_est x y).aestronglyMeasurable)
      (fun x y _ ↦ hsub_int x y) (fun x y hxy ↦ ?_),
    worstCaseSqBias_le (fun x y _ ↦ hQ_int x y) (fun x y hxy ↦ ?_)⟩
  · have hcor := chainMR_corollary_bound hn hd' hW (hvalid_pad x y hxy) (L i)
    have hsq_int := (integrable_chainMRRev_err (k := k) hW (fun a ↦ chainSideParam n d' (Δs a))
      (fun a b ↦ chainEdgeParam n d' (Δc a b)) (fun a ↦ zeroPadVec hd (x a))
      (fun a ↦ zeroPadVec hd (y a)) (L i).nodes.reverse i).2.1
    exact (integral_mono (hsub_int x y) hsq_int (hpt x y)).trans
      (by simpa only [chainMRVec_def] using hcor.1)
  · have hcor := chainMR_corollary_bound hn hd' hW (hvalid_pad x y hxy) (L i)
    have hcomm : (∫ p : (Fin d' → ℝ) × ℝ, Q.estimate i x y p ∂P) - x i =
        unpadVec ((∫ p : (Fin d' → ℝ) × ℝ, chainMRVec k W (fun a ↦ chainSideParam n d' (Δs a))
          (fun a b ↦ chainEdgeParam n d' (Δc a b)) (fun a ↦ zeroPadVec hd (x a))
          (fun a ↦ zeroPadVec hd (y a)) p.1 p.2 (L i) ∂P) - zeroPadVec hd (x i)) := by
      have hest_eq : (fun p : (Fin d' → ℝ) × ℝ ↦ Q.estimate i x y p) =
          fun p ↦ (unpadCLM d d') (chainMRVec k W (fun a ↦ chainSideParam n d' (Δs a))
            (fun a b ↦ chainEdgeParam n d' (Δc a b)) (fun a ↦ zeroPadVec hd (x a))
            (fun a ↦ zeroPadVec hd (y a)) p.1 p.2 (L i)) := funext fun p ↦ by
        dsimp [Q]; rw [chainMREstimator_apply, unpadCLM_apply]
      rw [hest_eq, (unpadCLM d d').integral_comp_comm (hvec_int x y), ← unpadCLM_apply d d']
      conv_lhs => rhs; rw [← unpadVec_zeroPadVec hd (x i), ← unpadCLM_apply d d']
      rw [← map_sub (unpadCLM d d')]
    rw [hcomm]; exact (pow_le_pow_left₀ (norm_nonneg _) (norm_unpadVec_le _) 2).trans hcor.2

/-- Piecewise coefficient `B` in Theorem 2: equals `79 * b + 26` when
`∑ (D^i - Δ_i^2) ≥ 0` and `b / 8` otherwise, where `b = wynerZivBits n`. -/
noncomputable def theoremTwoCoeffB (n : ℕ) (L : ∀ i : Fin n, ClientChain n i)
    (Δs : Fin n → ℝ) (Δc : Fin n → Fin n → ℝ) : ℝ :=
  if 0 ≤ ∑ i : Fin n, (chainDistSq n Δs Δc (L i) - (Δs i) ^ 2) then
    79 * (wynerZivBits n : ℝ) + 26
  else (wynerZivBits n : ℝ) / 8

/-- Unfolding lemma for `theoremTwoCoeffB`. -/
theorem theoremTwoCoeffB_def (n : ℕ) (L : ∀ i : Fin n, ClientChain n i)
    (Δs : Fin n → ℝ) (Δc : Fin n → Fin n → ℝ) :
    theoremTwoCoeffB n L Δs Δc =
      if 0 ≤ ∑ i : Fin n, (chainDistSq n Δs Δc (L i) - (Δs i) ^ 2) then
        79 * (wynerZivBits n : ℝ) + 26
      else (wynerZivBits n : ℝ) / 8 := by rfl

/-- Theorem 2 (`\label{final}`, `\eqref{OurBound}`): for `1 ≤ n` and `2 * wynerZivBits n ≤ r ≤ d`,
there exists an $r$-bit SMP protocol achieving the minimax bound of Theorem 2 in `ℝ≥0∞` for all
valid inputs and all chain families `L`. Because `protocolMSE` returns `⊤` for non-measurable or
non-square-integrable estimators, the finite `ENNReal.ofReal` upper bound automatically enforces
`AEStronglyMeasurable` and square-integrability of `proto.estimate x y`. -/
theorem theorem_final_minimax {n d r : ℕ} (hn : 1 ≤ n) (hbr : 2 * wynerZivBits n ≤ r)
    (hrd : r ≤ d) (Δs : Fin n → ℝ) (Δc : Fin n → Fin n → ℝ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (proto : SMPProtocol n d r Ω), ∀ x y, ValidDistances x y Δs Δc →
        ∀ L : ∀ i : Fin n, ClientChain n i, protocolMSE P proto x y ≤
          ENNReal.ofReal
            ((79 * (wynerZivBits n : ℝ) + 26) *
                ∑ i : Fin n, (d : ℝ) * (Δs i) ^ 2 / ((n : ℝ) ^ 2 * (r : ℝ)) +
              theoremTwoCoeffB n L Δs Δc *
                ∑ i : Fin n, (d : ℝ) * (chainDistSq n Δs Δc (L i) - (Δs i) ^ 2) /
                  ((n : ℝ) ^ 2 * (r : ℝ))) := by
  have hb_pos : 1 ≤ wynerZivBits n := one_le_wynerZivBits n
  have hbr1 : wynerZivBits n ≤ r := le_trans (by omega) hbr
  have hd : 1 ≤ d := le_trans (le_trans hb_pos hbr1) hrd
  have hr1 : 1 ≤ r := le_trans hb_pos hbr1
  have hb_r_nn : (0 : ℝ) ≤ wynerZivBits n := Nat.cast_nonneg _
  have hS_nn : 0 ≤ ∑ i : Fin n, (d : ℝ) * (Δs i) ^ 2 / ((n : ℝ) ^ 2 * (r : ℝ)) :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  have hrhs_ge : ∀ (L : ∀ i : Fin n, ClientChain n i),
      (79 * (wynerZivBits n : ℝ) + 26 - (wynerZivBits n : ℝ) / 8) *
          ∑ i : Fin n, (Δs i) ^ 2 * (d : ℝ) / ((n : ℝ) ^ 2 * (r : ℝ)) ≤
        (79 * (wynerZivBits n : ℝ) + 26) *
            ∑ i : Fin n, (d : ℝ) * (Δs i) ^ 2 / ((n : ℝ) ^ 2 * (r : ℝ)) +
          theoremTwoCoeffB n L Δs Δc *
            ∑ i : Fin n, (d : ℝ) * (chainDistSq n Δs Δc (L i) - (Δs i) ^ 2) /
              ((n : ℝ) ^ 2 * (r : ℝ)) := by
    intro L
    have hsum_eq : ∑ i : Fin n, (Δs i) ^ 2 * (d : ℝ) / ((n : ℝ) ^ 2 * (r : ℝ)) =
        ∑ i : Fin n, (d : ℝ) * (Δs i) ^ 2 / ((n : ℝ) ^ 2 * (r : ℝ)) :=
      Finset.sum_congr rfl fun _ _ ↦ by ring
    have hdiff_eq : ∑ i : Fin n, (d : ℝ) * (chainDistSq n Δs Δc (L i) - (Δs i) ^ 2) /
          ((n : ℝ) ^ 2 * (r : ℝ)) =
        ((d : ℝ) / ((n : ℝ) ^ 2 * (r : ℝ))) *
          ∑ i : Fin n, (chainDistSq n Δs Δc (L i) - (Δs i) ^ 2) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsum_eq]
    by_cases hnonneg : 0 ≤ ∑ i : Fin n, (chainDistSq n Δs Δc (L i) - (Δs i) ^ 2)
    · rw [theoremTwoCoeffB_def, ite_eq_left_iff.mpr fun h ↦ absurd hnonneg h]
      have hterm2_nn : 0 ≤ (79 * (wynerZivBits n : ℝ) + 26) *
          ∑ i : Fin n, (d : ℝ) * (chainDistSq n Δs Δc (L i) - (Δs i) ^ 2) /
            ((n : ℝ) ^ 2 * (r : ℝ)) :=
        mul_nonneg (by linarith) (hdiff_eq ▸ mul_nonneg (by positivity) hnonneg)
      have hle1 : (79 * (wynerZivBits n : ℝ) + 26 - (wynerZivBits n : ℝ) / 8) *
          ∑ i : Fin n, (d : ℝ) * (Δs i) ^ 2 / ((n : ℝ) ^ 2 * (r : ℝ)) ≤
          (79 * (wynerZivBits n : ℝ) + 26) *
            ∑ i : Fin n, (d : ℝ) * (Δs i) ^ 2 / ((n : ℝ) ^ 2 * (r : ℝ)) :=
        mul_le_mul_of_nonneg_right (by linarith) hS_nn
      linarith
    · rw [theoremTwoCoeffB_def, ite_eq_right_iff.mpr fun h ↦ absurd h hnonneg]
      have hsplit : ∑ i : Fin n, (d : ℝ) * (chainDistSq n Δs Δc (L i) - (Δs i) ^ 2) /
            ((n : ℝ) ^ 2 * (r : ℝ)) =
          (∑ i : Fin n, (d : ℝ) * chainDistSq n Δs Δc (L i) / ((n : ℝ) ^ 2 * (r : ℝ))) -
            ∑ i : Fin n, (d : ℝ) * (Δs i) ^ 2 / ((n : ℝ) ^ 2 * (r : ℝ)) := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have hD_L : 0 ≤ ∑ i : Fin n, (d : ℝ) * chainDistSq n Δs Δc (L i) /
          ((n : ℝ) ^ 2 * (r : ℝ)) := Finset.sum_nonneg fun i _ ↦
        div_nonneg (mul_nonneg (Nat.cast_nonneg _) (chainDistSq_nonneg Δs Δc (L i))) (by positivity)
      rw [hsplit]; nlinarith
  by_cases hn4 : 4 ≤ n
  · exact ⟨Fin n → ClientRand (nextPowTwo d), inferInstance,
      wynerZivRandMeasure n (nextPowTwo d) (r / wynerZivBits n),
      isProbabilityMeasure_wynerZivRandMeasure n (le_trans (le_trans (Nat.div_le_self r _) hrd)
        (le_nextPowTwo d)),
      wynerZivProtocol n d r Δs,
      fun _ _ hxy L ↦ (wynerZivProtocol_mse_le hn4 hd hbr1 hrd hxy).trans
        (ENNReal.ofReal_le_ofReal (hrhs_ge L))⟩
  · exact ⟨Unit, inferInstance, Measure.dirac (), inferInstance, zeroCommProtocol n d r,
      fun _ _ hxy L ↦ (zeroCommProtocol_mse_le hn (by omega) hr1 hrd hxy).trans
        (ENNReal.ofReal_le_ofReal (hrhs_ge L))⟩

/-- Remark 1: on `improvedRegion L Δs Δc`, the Theorem 2 upper bound strictly
improves the Theorem 1 baseline bound by the exact contraction factor
`1 - b / (8 * (79 * b + 26)) * (1 - (∑ D_i) / (∑ Δ_i^2))`. -/
theorem theorem_final_strictly_improves_baseline_on_improvedRegion {n d r : ℕ}
    (hn : 1 ≤ n) (hd : 1 ≤ d) (hr : 1 ≤ r) (L : ∀ i : Fin n, ClientChain n i)
    (Δs : Fin n → ℝ) (Δc : Fin n → Fin n → ℝ) (hR : improvedRegion L Δs Δc) :
    let b : ℝ := wynerZivBits n
    let base := (79 * b + 26) * ∑ i : Fin n, (d : ℝ) * (Δs i) ^ 2 / ((n : ℝ) ^ 2 * (r : ℝ))
    let newBound := base + theoremTwoCoeffB n L Δs Δc *
      ∑ i : Fin n, (d : ℝ) * (chainDistSq n Δs Δc (L i) - (Δs i) ^ 2) /
        ((n : ℝ) ^ 2 * (r : ℝ))
    newBound = (1 - b / (8 * (79 * b + 26)) *
      (1 - (∑ i : Fin n, chainDistSq n Δs Δc (L i)) / (∑ i : Fin n, (Δs i) ^ 2))) * base ∧
      newBound < base := by
  intro b base newBound
  rw [improvedRegion_def] at hR
  have hc_pos : (0 : ℝ) < (d : ℝ) / ((n : ℝ) ^ 2 * (r : ℝ)) := by positivity
  have hS_pos : 0 < ∑ i : Fin n, (Δs i) ^ 2 := lt_of_le_of_lt
    (Finset.sum_nonneg fun i _ ↦ chainDistSq_nonneg Δs Δc (L i)) hR
  have hnot : ¬ 0 ≤ ∑ i : Fin n, (chainDistSq n Δs Δc (L i) - (Δs i) ^ 2) := by
    rw [Finset.sum_sub_distrib]; linarith
  have hb_pos : 0 < b := by
    have : (1 : ℝ) ≤ (wynerZivBits n : ℝ) := by exact_mod_cast one_le_wynerZivBits n
    dsimp [b]; linarith
  set c : ℝ := (d : ℝ) / ((n : ℝ) ^ 2 * (r : ℝ))
  set A : ℝ := ∑ i : Fin n, (d : ℝ) * (Δs i) ^ 2 / ((n : ℝ) ^ 2 * (r : ℝ))
  set D : ℝ := ∑ i : Fin n, (d : ℝ) * chainDistSq n Δs Δc (L i) / ((n : ℝ) ^ 2 * (r : ℝ))
  have hA_eq : A = c * ∑ i : Fin n, (Δs i) ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by dsimp [c]; ring
  have hD_eq : D = c * ∑ i : Fin n, chainDistSq n Δs Δc (L i) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by dsimp [c]; ring
  have hdiff_eq : ∑ i : Fin n, (d : ℝ) * (chainDistSq n Δs Δc (L i) - (Δs i) ^ 2) /
      ((n : ℝ) ^ 2 * (r : ℝ)) = D - A := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hnew_eq : newBound = (79 * b + 26) * A + (b / 8) * (D - A) := by
    dsimp [newBound, base]
    rw [theoremTwoCoeffB_def, ite_eq_right_iff.mpr fun h ↦ absurd h hnot, hdiff_eq]
  have hratio : D / A = (∑ i : Fin n, chainDistSq n Δs Δc (L i)) / (∑ i : Fin n, (Δs i) ^ 2) := by
    rw [hD_eq, hA_eq, mul_div_mul_left _ _ hc_pos.ne']
  have hfac := remark1_improved_factor (hA_eq ▸ mul_pos hc_pos hS_pos) hb_pos (D := D)
    (by rw [hD_eq, hA_eq]; exact mul_lt_mul_of_pos_left hR hc_pos)
  rw [← hnew_eq, hratio] at hfac; exact hfac

/-! ### Unconditional Non-Degenerate Joint-Hypothesis Witnesses -/

private theorem wynerZivBits_four : wynerZivBits 4 = 3 := by
  have hge : 3 ≤ wynerZivBits 4 := three_le_wynerZivBits (by omega)
  have hle : wynerZivBits 4 ≤ 3 := by
    rw [wynerZivBits_def]
    refine Nat.ceil_le.mpr ?_
    have harg : 0 < 2 + Real.sqrt (12 * Real.log (4 : ℕ)) := by positivity
    rw [Real.logb_le_iff_le_rpow one_lt_two harg]
    have hlog4 : Real.log (4 : ℕ) < 2 := by
      rw [show ((4 : ℕ) : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
      norm_num
      linarith [Real.log_two_lt_d9]
    have hsqrt : Real.sqrt (12 * Real.log (4 : ℕ)) ≤ 6 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 6)]
      exact Real.sqrt_le_sqrt (by linarith)
    have h23 : (2 : ℝ) ^ ((3 : ℕ) : ℝ) = 8 := by norm_num
    rw [h23]
    linarith
  omega

private theorem unpad_wynerZivVec_mse_and_bias_le' {n d d' s : ℕ} (hn : 2 ≤ n)
    (hs_pos : 1 ≤ s) (hsd' : s ≤ d') (hd : d ≤ d') {W : Matrix (Fin d') (Fin d') ℝ}
    (hW : W.IsHadamard) (xi yi : EuclideanSpace ℝ (Fin d)) {Δi : ℝ}
    (hΔi : 0 ≤ Δi) (hxi : ‖xi - yi‖ ≤ Δi) :
    let k : ℕ := wynerZivK n
    let Δ' : ℝ := Real.sqrt (6 * (Δi ^ 2 / (d' : ℝ)) * Real.log (Real.sqrt n))
    let ε : ℝ := 2 * Δ' / ((k : ℝ) - 2)
    let f : ClientRand d' → EuclideanSpace ℝ (Fin d) :=
      fun ωi ↦ unpadVec (wynerZivVec s k ε W ωi (zeroPadVec hd xi) (zeroPadVec hd yi))
    MemLp f 2 (clientRandMeasure d' s) ∧
    (∫ ωi, ‖f ωi - xi‖ ^ 2 ∂clientRandMeasure d' s ≤ ((d' : ℝ) / (s : ℝ)) *
      (6 * Real.log (Real.sqrt n) / ((k : ℝ) - 2) ^ 2 + wynerZivTailCoeff n + 1 +
        2 * Real.sqrt (wynerZivTailCoeff n)) * Δi ^ 2) ∧
    (‖(∫ ωi, f ωi ∂clientRandMeasure d' s) - xi‖ ^ 2 ≤ wynerZivTailCoeff n * Δi ^ 2) := by
  intro k Δ' ε f
  have : IsProbabilityMeasure (clientRandMeasure d' s) :=
    isProbabilityMeasure_clientRandMeasure hsd'
  have hpad_norm : ‖zeroPadVec hd xi - zeroPadVec hd yi‖ ≤ Δi := by
    rwa [show zeroPadVec hd xi - zeroPadVec hd yi = zeroPadVec hd (xi - yi) by
      ext j; simp only [PiLp.sub_apply, zeroPadVec_apply]; split_ifs <;> simp, norm_zeroPadVec]
  rcases wynerZivVec_mse_and_bias_le hn hs_pos hsd' hW hΔi hpad_norm with
    ⟨hmem_i, hmse_i, hbias_i⟩
  have hf_eq : f = fun ωi ↦ (unpadCLM d d')
      (wynerZivVec s k ε W ωi (zeroPadVec hd xi) (zeroPadVec hd yi)) :=
    funext fun ωi ↦ (unpadCLM_apply d d' _).symm
  have hmem_f : MemLp f 2 (clientRandMeasure d' s) :=
    hf_eq ▸ (unpadCLM d d').comp_memLp' hmem_i
  refine ⟨hmem_f, ?_, ?_⟩
  · refine (integral_mono ((hmem_f.sub (memLp_const xi)).integrable_norm_pow (by norm_num))
      ((hmem_i.sub (memLp_const (zeroPadVec hd xi))).integrable_norm_pow (by norm_num))
      fun ωi ↦ ?_).trans hmse_i
    have hunpad_sub : f ωi - xi = unpadVec (wynerZivVec s k ε W ωi (zeroPadVec hd xi)
        (zeroPadVec hd yi) - zeroPadVec hd xi) := by
      ext j; have hj : (j : ℕ) < d' := lt_of_lt_of_le j.isLt hd
      simp only [f, PiLp.sub_apply, unpadVec_apply, zeroPadVec_apply, hj, j.isLt, dite_true]
    dsimp only [Pi.sub_apply]; rw [hunpad_sub]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_unpadVec_le _) 2
  · have hcomm_int : (unpadCLM d d') (∫ ωi, wynerZivVec s k ε W ωi (zeroPadVec hd xi)
        (zeroPadVec hd yi) ∂clientRandMeasure d' s) = ∫ ωi, f ωi ∂clientRandMeasure d' s := by
      have h1 := (unpadCLM d d').integral_comp_comm
        (show Integrable (fun ωi ↦ wynerZivVec s k ε W ωi (zeroPadVec hd xi)
          (zeroPadVec hd yi)) (clientRandMeasure d' s) from hmem_i.integrable one_le_two)
      have h2 : (∫ ωi, (unpadCLM d d') (wynerZivVec s k ε W ωi (zeroPadVec hd xi)
          (zeroPadVec hd yi)) ∂clientRandMeasure d' s) = ∫ ωi, f ωi ∂clientRandMeasure d' s :=
        integral_congr_ae (ae_of_all _ fun ωi ↦ unpadCLM_apply d d' _)
      exact h1.symm.trans h2
    have hcomm : (∫ ωi, f ωi ∂clientRandMeasure d' s) - xi = unpadVec ((∫ ωi,
        wynerZivVec s k ε W ωi (zeroPadVec hd xi) (zeroPadVec hd yi) ∂clientRandMeasure d' s) -
          zeroPadVec hd xi) := by
      rw [← hcomm_int]
      conv_lhs => rhs; rw [← unpadVec_zeroPadVec hd xi, ← unpadCLM_apply d d']
      rw [← map_sub (unpadCLM d d'), unpadCLM_apply]
    rw [hcomm]; exact (pow_le_pow_left₀ (norm_nonneg _) (norm_unpadVec_le _) 2).trans hbias_i

/-- Unconditional non-degenerate joint-hypothesis witness for Lemma 2
(`protocolMSE_le_worstCase_of_iIndepFun`): at `n = 4`, `d = 4`, `r = 4`, `Δs = 1`, `Δc = 0`,
and distinct inputs `x ≠ y`, the Wyner-Ziv protocol and its per-client estimator `Q` satisfy
every hypothesis and the MSE decomposition bound. -/
theorem lemma2_nonvacuity_witness :
    let n : ℕ := 4
    let d : ℕ := 4
    let r : ℕ := 4
    let d' : ℕ := nextPowTwo d
    let s : ℕ := r / wynerZivBits n
    let W : Matrix (Fin d') (Fin d') ℝ :=
      Matrix.reindex (finCongr (nextPowTwo_def d).symm)
        (finCongr (nextPowTwo_def d).symm) (sylvesterHadamard (Nat.clog 2 d))
    let Δs : Fin n → ℝ := fun _ ↦ 1
    let Δc : Fin n → Fin n → ℝ := fun _ _ ↦ 0
    let P : Measure (Fin n → ClientRand d') := wynerZivRandMeasure n d' s
    let proto : SMPProtocol n d r (Fin n → ClientRand d') :=
      wynerZivProtocolOfW n d d' r s (le_nextPowTwo d)
        (Nat.div_mul_le_self r (wynerZivBits n)) Δs W
    let x : Fin n → EuclideanSpace ℝ (Fin d) := fun _ ↦ EuclideanSpace.single 0 1
    let y : Fin n → EuclideanSpace ℝ (Fin d) := 0
    ∃ Q : ClientEstimator n d (Fin n → ClientRand d'),
      IsProbabilityMeasure P ∧
      1 ≤ n ∧
      ValidDistances x y Δs Δc ∧
      x ≠ y ∧
      (∀ i, 0 < Δs i) ∧
      (∀ ω, proto.estimate x y ω = (n : ℝ)⁻¹ • ∑ i : Fin n, Q.estimate i x y ω) ∧
      iIndepFun (fun i ω ↦ Q.estimate i x y ω) P ∧
      (∀ i, MemLp (fun ω ↦ Q.estimate i x y ω) 2 P) ∧
      (∀ i, worstCaseMSE P Δs Δc Q i < ⊤) ∧
      (∀ i, worstCaseSqBias P Δs Δc Q i < ⊤) ∧
      protocolMSE P proto x y ≤
        ∑ i : Fin n, worstCaseMSE P Δs Δc Q i / ENNReal.ofReal ((n : ℝ) ^ 2) +
          ∑ i : Fin n, worstCaseSqBias P Δs Δc Q i / ENNReal.ofReal (n : ℝ) := by
  intro n d r d' s W Δs Δc P proto x y
  have hbits : wynerZivBits n = 3 := wynerZivBits_four
  have hs_pos : 1 ≤ s := by dsimp [s, r]; rw [hbits]
  have hsd' : s ≤ d' := le_trans (Nat.div_le_self r (wynerZivBits n)) (le_nextPowTwo d)
  have hW : W.IsHadamard := (isHadamard_sylvesterHadamard (Nat.clog 2 d)).reindex _ _
  have hprob_single : IsProbabilityMeasure (clientRandMeasure d' s) :=
    isProbabilityMeasure_clientRandMeasure hsd'
  have hprobP : IsProbabilityMeasure P := isProbabilityMeasure_wynerZivRandMeasure n hsd'
  have hvalid : ValidDistances x y Δs Δc := by
    rw [validDistances_iff]
    refine ⟨fun _ ↦ zero_le_one, fun _ _ ↦ le_rfl, fun _ _ ↦ rfl, fun i ↦ ?_, fun i j ↦ ?_⟩
    · simp [x, y, Δs, PiLp.norm_single]
    · simp [x, Δc]
  have hxne : x ≠ y := by
    intro h
    have h0 := congrArg (‖·‖) (congrFun h 0)
    simp [x, y, PiLp.norm_single] at h0
  let X_single : Fin n → (Fin n → EuclideanSpace ℝ (Fin d)) →
      (Fin n → EuclideanSpace ℝ (Fin d)) → ClientRand d' → EuclideanSpace ℝ (Fin d) :=
    fun i x' y' ωi ↦
      let k := wynerZivK n
      let Δ' := Real.sqrt (6 * ((Δs i) ^ 2 / (d' : ℝ)) * Real.log (Real.sqrt n))
      let ε := 2 * Δ' / ((k : ℝ) - 2)
      unpadVec (wynerZivVec s k ε W ωi (zeroPadVec (le_nextPowTwo d) (x' i))
        (zeroPadVec (le_nextPowTwo d) (y' i)))
  let Q : ClientEstimator n d (Fin n → ClientRand d') :=
    { estimate := fun i x' y' ω ↦
        if ∀ j, (ω j).2.2.card = s then X_single i x' y' (ω i)
        else if i = 0 then (n : ℝ) • proto.estimate x' y' ω else 0 }
  have hP_pi : P = Measure.pi fun _ : Fin n ↦ clientRandMeasure d' s :=
    wynerZivRandMeasure_def n d' s
  have hae_S : ∀ᵐ S ∂uniformSubsetMeasure d' s, S.card = s := by
    rw [ae_iff, uniformSubsetMeasure_def, Measure.uniformOfFinset_apply]
    simp only [Set.mem_ofPred_eq]
    rw [show Finset.filter (fun S : Finset (Fin d') ↦ ¬ S.card = s)
        (subsetCardFinset d' s) = ∅ by ext S; simp [mem_subsetCardFinset]]; simp
  have hae_client : ∀ᵐ ωi ∂clientRandMeasure d' s, ωi.2.2.card = s := by
    rw [clientRandMeasure_def]
    exact Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae hae_S)
  have hpi_ae : ∀ᵐ ω ∂P, ∀ j : Fin n, (ω j).2.2.card = s := by
    rw [hP_pi]
    exact ae_all_iff.mpr fun j ↦
      (measurePreserving_eval (fun _ : Fin n ↦ clientRandMeasure d' s) j).quasiMeasurePreserving.ae
        hae_client
  have hQ_ae : ∀ x' y' (i : Fin n),
      (fun ω ↦ Q.estimate i x' y' ω) =ᵐ[P] fun ω ↦ X_single i x' y' (ω i) := fun x' y' i ↦ by
    filter_upwards [hpi_ae] with ω hω
    dsimp [Q]; split_ifs; rfl
  have hsingle := fun (x' y' : Fin n → EuclideanSpace ℝ (Fin d))
      (hxy' : ValidDistances x' y' Δs Δc) (i : Fin n) ↦
    unpad_wynerZivVec_mse_and_bias_le' (by omega : 2 ≤ n) hs_pos hsd' (le_nextPowTwo d) hW
      (x' i) (y' i) (hxy'.nonneg_side i) (hxy'.side_le i)
  have hest : ∀ ω, proto.estimate x y ω = (n : ℝ)⁻¹ • ∑ i : Fin n, Q.estimate i x y ω := by
    intro ω
    by_cases hω : ∀ j : Fin n, (ω j).2.2.card = s
    · rw [wynerZivProtocolOfW_estimate_eq_on (le_nextPowTwo d)
        (Nat.div_mul_le_self r (wynerZivBits n)) Δs W x y ω hω]
      refine congrArg ((n : ℝ)⁻¹ • ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
      dsimp [Q]; split_ifs; rfl
    · have hsum : ∑ i : Fin n, Q.estimate i x y ω = (n : ℝ) • proto.estimate x y ω := by
        have hpt : ∀ i : Fin n, Q.estimate i x y ω =
            if i = 0 then (n : ℝ) • proto.estimate x y ω else 0 := fun i ↦ by
          dsimp [Q]; split_ifs <;> rfl
        simp_rw [hpt, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [hsum, smul_smul, inv_mul_cancel₀ (by norm_num : (n : ℝ) ≠ 0), one_smul]
  have hind_Q : iIndepFun (fun i ω ↦ Q.estimate i x y ω) P :=
    (hP_pi ▸ iIndepFun_pi fun i ↦ (hsingle x y hvalid i).1.aestronglyMeasurable.aemeasurable).congr
      fun i ↦ (hQ_ae x y i).symm
  have hmem_Q_all : ∀ x' y', ValidDistances x' y' Δs Δc →
      ∀ i, MemLp (fun ω ↦ Q.estimate i x' y' ω) 2 P := fun x' y' hxy' i ↦
    ((hP_pi ▸ (hsingle x' y' hxy' i).1.comp_measurePreserving
      (measurePreserving_eval (fun _ : Fin n ↦ clientRandMeasure d' s) i))).ae_eq
      (hQ_ae x' y' i).symm
  have hmem_Q : ∀ i, MemLp (fun ω ↦ Q.estimate i x y ω) 2 P := hmem_Q_all x y hvalid
  have hmap_eval : ∀ (i : Fin n) {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
      (g : ClientRand d' → G), AEStronglyMeasurable g (clientRandMeasure d' s) →
      ∫ ω, g (ω i) ∂(Measure.pi fun _ : Fin n ↦ clientRandMeasure d' s) =
        ∫ ωi, g ωi ∂clientRandMeasure d' s := fun i {G} _ _ g hg ↦ by
    have hmap := (measurePreserving_eval (fun _ : Fin n ↦ clientRandMeasure d' s) i).map_eq
    rw [← hmap] at hg; conv_rhs => rw [← hmap]
    exact (integral_map (φ := Function.eval i) (measurable_pi_apply i).aemeasurable hg).symm
  have hα_lt : ∀ i, worstCaseMSE P Δs Δc Q i < ⊤ := fun i ↦ by
    refine lt_of_le_of_lt (worstCaseMSE_le
      (B := ((d' : ℝ) / (s : ℝ)) *
        (6 * Real.log (Real.sqrt n) / ((wynerZivK n : ℝ) - 2) ^ 2 + wynerZivTailCoeff n + 1 +
          2 * Real.sqrt (wynerZivTailCoeff n)) * (Δs i) ^ 2)
      (fun x' y' hxy' ↦ (hmem_Q_all x' y' hxy' i).aestronglyMeasurable)
      (fun x' y' hxy' ↦
        ((hmem_Q_all x' y' hxy' i).sub (memLp_const (x' i))).integrable_norm_pow (by norm_num))
      fun x' y' hxy' ↦ ?_) ENNReal.ofReal_lt_top
    rw [integral_congr_ae (by filter_upwards [hQ_ae x' y' i] with ω hω; rw [hω]), hP_pi,
      hmap_eval i (fun ωi ↦ ‖X_single i x' y' ωi - x' i‖ ^ 2)
        (((hsingle x' y' hxy' i).1.aestronglyMeasurable.sub aestronglyMeasurable_const).norm.pow 2)]
    exact (hsingle x' y' hxy' i).2.1
  have hβ_lt : ∀ i, worstCaseSqBias P Δs Δc Q i < ⊤ := fun i ↦ by
    refine lt_of_le_of_lt (worstCaseSqBias_le (B := wynerZivTailCoeff n * (Δs i) ^ 2)
      (fun x' y' hxy' ↦ (hmem_Q_all x' y' hxy' i).integrable one_le_two)
      fun x' y' hxy' ↦ ?_) ENNReal.ofReal_lt_top
    rw [integral_congr_ae (hQ_ae x' y' i), hP_pi,
      hmap_eval i (fun ωi ↦ X_single i x' y' ωi) (hsingle x' y' hxy' i).1.aestronglyMeasurable]
    exact (hsingle x' y' hxy' i).2.2
  exact ⟨Q, hprobP, by omega, hvalid, hxne, fun _ ↦ zero_lt_one, hest, hind_Q, hmem_Q, hα_lt,
    hβ_lt, protocolMSE_le_worstCase_of_iIndepFun (by omega) hest hvalid hind_Q hmem_Q⟩

/-- Unconditional non-degenerate joint-hypothesis witness for Lemma 5 (`chainMR_lemma5_bound`):
at `n = 16`, `d' = 8`, `k = wynerZivK 16`, `W = sylvesterHadamard 3`, `x ≠ y`, and strictly
positive distance bounds `Δs, Δc`, the sign assignment `rSign = fun _ ↦ 1` lies outside
`revChainBadEvent` across every coordinate `j : Fin 8` and satisfies the Lemma 5 bound. -/
theorem chainMR_lemma5_good_event_nonvacuity :
    let n : ℕ := 16
    let d' : ℕ := 8
    let k : ℕ := wynerZivK n
    let W : Matrix (Fin d') (Fin d') ℝ := sylvesterHadamard 3
    ∃ (x y : Fin n → EuclideanSpace ℝ (Fin d')) (Δs : Fin n → ℝ)
      (Δc : Fin n → Fin n → ℝ) (L : ∀ i : Fin n, ClientChain n i)
      (rSign : Fin d' → ℝ),
      ValidDistances x y Δs Δc ∧
      x ≠ y ∧
      (∀ i, 0 < Δs i) ∧
      (∀ i j, i ≠ j → 0 < Δc i j) ∧
      (∀ m, rSign m = 1 ∨ rSign m = -1) ∧
      (∀ j : Fin d', rSign ∉ revChainBadEvent W (fun a ↦ chainSideParam n d' (Δs a))
        (fun a b ↦ chainEdgeParam n d' (Δc a b)) x y j (L 1).nodes.reverse) ∧
      (∀ u ∈ Set.Ico (0 : ℝ) 1, ∀ j : Fin d',
        |hadamardRotate W rSign (x 1) j - hadamardRotate W rSign
          (chainMRVec k W (fun a ↦ chainSideParam n d' (Δs a))
            (fun a b ↦ chainEdgeParam n d' (Δc a b)) x y rSign u (L 1)) j| ≤
          chainEpsParam k (revChainWeight (fun a ↦ chainSideParam n d' (Δs a))
            (fun a b ↦ chainEdgeParam n d' (Δc a b)) (L 1).nodes.reverse)) := by
  intro n d' k W
  have : NeZero n := ⟨by decide⟩
  have : NeZero d' := ⟨by decide⟩
  let e0 : EuclideanSpace ℝ (Fin d') := EuclideanSpace.single 0 (1 / 2 : ℝ)
  let x : Fin n → EuclideanSpace ℝ (Fin d') := fun i ↦ if i.val = 0 then e0 else 0
  let y : Fin n → EuclideanSpace ℝ (Fin d') := 0
  let Δs : Fin n → ℝ := fun i ↦ if i.val = 0 then 1 else 20
  let Δc : Fin n → Fin n → ℝ := fun i j ↦ if i = j then 0 else 1
  let L : ∀ i : Fin n, ClientChain n i := fun i ↦
    if h : (0 : Fin n) = i then
      ⟨[0], List.cons_ne_nil 0 [], h, List.nodup_singleton 0⟩
    else ClientChain.pair h
  let rSign : Fin d' → ℝ := fun _ ↦ 1
  have he0_norm : ‖e0‖ = 1 / 2 := by
    simp [e0, PiLp.norm_single]
  have hvalid : ValidDistances x y Δs Δc := by
    rw [validDistances_iff]
    refine ⟨fun i ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_, fun i ↦ ?_, fun i j ↦ ?_⟩
    · dsimp [Δs]; split_ifs <;> norm_num
    · dsimp [Δc]; split_ifs <;> norm_num
    · by_cases h : i = j <;> simp [Δc, h, eq_comm]
    · dsimp [x, y, Δs]; split_ifs
      · simp [he0_norm]; norm_num
      · simp
    · by_cases hij : i = j
      · subst hij; simp [Δc]
      · simp only [Δc, hij, ↓reduceIte]
        by_cases hi : i = 0 <;> by_cases hj : j = 0
        · exfalso; exact hij (hi.trans hj.symm)
        · simp [x, hi, hj, he0_norm]; norm_num
        · simp [x, hi, hj, he0_norm]; norm_num
        · simp [x, hi, hj]
  have hxne : x ≠ y := by
    intro h
    have h0 := congrArg (‖·‖) (congrFun h 0)
    have hx0 : x 0 = e0 := by simp [x]
    have hy0 : y 0 = 0 := rfl
    rw [hx0, hy0, he0_norm] at h0
    norm_num at h0
  have hΔs_pos : ∀ i, 0 < Δs i := fun i ↦ by dsimp [Δs]; split_ifs <;> norm_num
  have hΔc_pos : ∀ i j, i ≠ j → 0 < Δc i j := fun i j hij ↦ by
    simp [Δc, hij]
  have hs_sign : ∀ m, rSign m = 1 ∨ rSign m = -1 := fun _ ↦ Or.inl rfl
  have hW : W.IsHadamard := isHadamard_sylvesterHadamard 3
  have hrot_le : ∀ j : Fin d', |hadamardRotate W rSign e0 j| ≤ 1 := by
    intro j
    rw [hadamardRotate_apply]
    have hsum : ∑ m : Fin d', W j m * (rSign m * e0 m) = W j 0 * (1 / 2 : ℝ) := by
      rw [Finset.sum_eq_single (0 : Fin d')]
      · simp [rSign, e0]
      · intro m _ hm
        have hem : e0 m = 0 := by simp [e0, hm]
        simp [hem]
      · intro hm0; exact False.elim (hm0 (Finset.mem_univ (0 : Fin d')))
    have hWsq : W j 0 * W j 0 = 1 := by
      simpa [star_trivial] using (Unitary.mem_iff.mp (hW.apply_mem j 0)).1
    have hWabs : |W j 0| = 1 := by
      rcases mul_self_eq_one_iff.mp hWsq with h1 | h1 <;> rw [h1] <;> norm_num
    have hsqrt_ge : (1 : ℝ) ≤ Real.sqrt (d' : ℝ) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by norm_num)
    have hinv_le : (Real.sqrt (d' : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hsqrt_ge
    rw [hsum, abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), hWabs,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    nlinarith
  have hone_lt_param : 1 < chainSideParam n d' 1 := by
    have hsq : 1 ^ 2 < chainSideParam n d' 1 ^ 2 := by
      rw [chainSideParam_sq (by omega : 1 ≤ n) d' 1]
      have hsqrt16 : Real.sqrt (n : ℝ) = 4 := by
        rw [show (n : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have hlog4 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
        norm_num
      rw [hsqrt16, hlog4]
      linarith [Real.log_two_gt_d9]
    nlinarith [chainSideParam_nonneg n d' 1]
  have h01 : (0 : Fin n) ≠ 1 := fun h ↦ by have hv := congrArg Fin.val h; simp at hv; omega
  have hL1 : L 1 = ClientChain.pair h01 := rfl
  have hL1_rev : (L 1).nodes.reverse = [1, 0] := by
    rw [hL1, ClientChain.pair_nodes]; simp
  have hgood : ∀ j : Fin d', rSign ∉ revChainBadEvent W (fun a ↦ chainSideParam n d' (Δs a))
      (fun a b ↦ chainEdgeParam n d' (Δc a b)) x y j (L 1).nodes.reverse := by
    intro j
    rw [hL1_rev, revChainBadEvent_cons_cons, revChainBadEvent_singleton]
    rintro (h1 | h2)
    · change chainSideParam n d' (Δs 0) < |hadamardRotate W rSign (x 0 - y 0) j| at h1
      have hx0 : x 0 - y 0 = e0 := by simp [x, y]
      have hΔ0 : chainSideParam n d' (Δs 0) = chainSideParam n d' 1 := by simp [Δs]
      rw [hx0, hΔ0] at h1
      linarith [hrot_le j]
    · change chainEdgeParam n d' (Δc 0 1) < |hadamardRotate W rSign (x 1 - x 0) j| at h2
      have hx1 : x 1 - x 0 = -e0 := by simp [x]
      have hneg : hadamardRotate W rSign (-e0) j = -hadamardRotate W rSign e0 j := by
        have hsm := hadamardRotate_smul W rSign (-1 : ℝ) e0
        have hj := congrArg (fun v ↦ v j) hsm
        simp at hj ⊢
      have hΔ01 : chainEdgeParam n d' (Δc 0 1) = chainSideParam n d' 1 := by
        simp [Δc, chainEdgeParam_def, chainSideParam_def]
      rw [hx1, hneg, abs_neg, hΔ01] at h2
      linarith [hrot_le j]
  have hlem5 : ∀ u ∈ Set.Ico (0 : ℝ) 1, ∀ j : Fin d',
      |hadamardRotate W rSign (x 1) j - hadamardRotate W rSign
        (chainMRVec k W (fun a ↦ chainSideParam n d' (Δs a))
          (fun a b ↦ chainEdgeParam n d' (Δc a b)) x y rSign u (L 1)) j| ≤
        chainEpsParam k (revChainWeight (fun a ↦ chainSideParam n d' (Δs a))
          (fun a b ↦ chainEdgeParam n d' (Δc a b)) (L 1).nodes.reverse) := by
    intro u hu j
    have hk4 : 4 ≤ k := le_trans (by norm_num) (eight_le_wynerZivK (by omega : 2 ≤ n))
    have hne : (L 1).nodes.reverse ≠ [] := by rw [hL1_rev]; exact List.cons_ne_nil 1 [0]
    have hhead : (L 1).nodes.reverse.head hne = 1 := by simp [hL1_rev]
    have hb := (chainMR_lemma5_bound (n := n) (d' := d') (k := k) hk4 hW
      (fun a ↦ chainSideParam_nonneg n d' (Δs a))
      (fun a b ↦ chainEdgeParam_nonneg n d' (Δc a b)) x y hs_sign hu j
      (L 1).nodes.reverse hne (hgood j)).2.1
    simpa only [hhead, ← chainMRVec_def] using hb
  exact ⟨x, y, Δs, Δc, L, rSign, hvalid, hxne, hΔs_pos, hΔc_pos, hs_sign, hgood, hlem5⟩

/-- Unconditional non-degenerate joint-hypothesis witness for Theorem 2 (`theorem_final_minimax`)
and Remark 1 (`theorem_final_strictly_improves_baseline_on_improvedRegion`): at `n = 4`, `d = 8`,
`r = 6`, there exist valid non-degenerate inputs `x ≠ y`, strictly positive distance bounds
`Δs, Δc`, a chain family `L ∈ improvedRegion L Δs Δc`, and an `r`-bit SMP protocol achieving the
Theorem 2 minimax bound and strictly improving over the Theorem 1 baseline bound. -/
theorem theorem_final_minimax_nonvacuity :
    let n : ℕ := 4
    let d : ℕ := 8
    let r : ℕ := 6
    1 ≤ n ∧ 2 * wynerZivBits n ≤ r ∧ r ≤ d ∧
    ∃ (x y : Fin n → EuclideanSpace ℝ (Fin d)) (Δs : Fin n → ℝ)
      (Δc : Fin n → Fin n → ℝ) (L : ∀ i : Fin n, ClientChain n i)
      (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (proto : SMPProtocol n d r Ω),
      ValidDistances x y Δs Δc ∧
      x ≠ y ∧
      (∀ i, 0 < Δs i) ∧
      (∀ i j, 0 < Δc i j) ∧
      improvedRegion L Δs Δc ∧
      (∀ x' y', ValidDistances x' y' Δs Δc → ∀ L' : ∀ i : Fin n, ClientChain n i,
        protocolMSE P proto x' y' ≤
          ENNReal.ofReal
            ((79 * (wynerZivBits n : ℝ) + 26) *
                ∑ i : Fin n, (d : ℝ) * (Δs i) ^ 2 / ((n : ℝ) ^ 2 * (r : ℝ)) +
              theoremTwoCoeffB n L' Δs Δc *
                ∑ i : Fin n, (d : ℝ) * (chainDistSq n Δs Δc (L' i) - (Δs i) ^ 2) /
                  ((n : ℝ) ^ 2 * (r : ℝ)))) ∧
      protocolMSE P proto x y <
        ENNReal.ofReal
          ((79 * (wynerZivBits n : ℝ) + 26) *
            ∑ i : Fin n, (d : ℝ) * (Δs i) ^ 2 / ((n : ℝ) ^ 2 * (r : ℝ))) := by
  intro n d r
  have hbits4 : wynerZivBits n = 3 := wynerZivBits_four
  have hbr : 2 * wynerZivBits n ≤ r := by dsimp [r]; rw [hbits4]
  obtain ⟨_, _, Δs, Δc, L, hvalid0, hΔs_pos, hΔc_pos, _, _, himp⟩ :=
    validDistances_chain_nonvacuity (n := n) (d := d) (by omega) (by omega)
  let δ : ℝ := Finset.univ.inf' Finset.univ_nonempty Δs
  have hδ_pos : 0 < δ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hΔs_pos i
  have hδ_le : ∀ i : Fin n, δ ≤ Δs i := fun i ↦ Finset.inf'_le Δs (Finset.mem_univ i)
  let v : EuclideanSpace ℝ (Fin d) := δ • EuclideanSpace.single 0 1
  let x : Fin n → EuclideanSpace ℝ (Fin d) := fun _ ↦ v
  let y : Fin n → EuclideanSpace ℝ (Fin d) := 0
  have hv_norm : ‖v‖ = δ := by
    simp [v, norm_smul, Real.norm_of_nonneg hδ_pos.le, PiLp.norm_single]
  have hvalid : ValidDistances x y Δs Δc := by
    rw [validDistances_iff]
    refine ⟨fun i ↦ (hΔs_pos i).le, hvalid0.nonneg_pair, hvalid0.symm_pair,
      fun i ↦ ?_, fun i j ↦ ?_⟩
    · simp only [x, y, Pi.zero_apply, sub_zero, hv_norm]
      exact hδ_le i
    · simp only [x, sub_self, norm_zero]
      exact hvalid0.nonneg_pair i j
  have hxne : x ≠ y := by
    intro h
    have h0 := congrArg (‖·‖) (congrFun h 0)
    simp only [x, y, Pi.zero_apply, hv_norm, norm_zero] at h0
    linarith
  obtain ⟨Ω, instM, P, instP, proto, hminimax⟩ :=
    theorem_final_minimax (by omega : 1 ≤ n) hbr (by omega : r ≤ d) Δs Δc
  have hrem := theorem_final_strictly_improves_baseline_on_improvedRegion
    (by omega : 1 ≤ n) (by omega : 1 ≤ d) (by omega : 1 ≤ r) L Δs Δc himp
  have hbase_pos : 0 < (79 * (wynerZivBits n : ℝ) + 26) *
      ∑ i : Fin n, (d : ℝ) * (Δs i) ^ 2 / ((n : ℝ) ^ 2 * (r : ℝ)) := by
    have hn_pos : (0 : ℝ) < n := by dsimp [n]; norm_num
    have hd_pos : (0 : ℝ) < d := by dsimp [d]; norm_num
    have hr_pos : (0 : ℝ) < r := by dsimp [r]; norm_num
    have hsum_pos : 0 < ∑ i : Fin n, (d : ℝ) * (Δs i) ^ 2 / ((n : ℝ) ^ 2 * (r : ℝ)) :=
      Finset.sum_pos (fun i _ ↦ by have := hΔs_pos i; positivity) Finset.univ_nonempty
    have hcoef_pos : (0 : ℝ) < 79 * (wynerZivBits n : ℝ) + 26 := by positivity
    exact mul_pos hcoef_pos hsum_pos
  exact ⟨by omega, hbr, by omega, x, y, Δs, Δc, L, Ω, instM, P, instP, proto,
    hvalid, hxne, hΔs_pos, hΔc_pos, himp, hminimax,
    lt_of_le_of_lt (hminimax x y hvalid L)
      ((ENNReal.ofReal_lt_ofReal_iff hbase_pos).mpr hrem.2)⟩

end Papers.arxiv_2102_02525

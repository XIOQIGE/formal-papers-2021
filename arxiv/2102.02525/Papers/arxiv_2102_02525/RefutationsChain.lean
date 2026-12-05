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

public import Papers.arxiv_2102_02525.RefutationsCore
public import Papers.arxiv_2102_02525.ChainMRBounds

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Formal Disproofs of Lemma 3, Lemma 1, and Corollary 1 for $Q_{\mathrm{Pro}}$

This module establishes direct, standard-Lean-axioms formal disproofs on the actual recursive
subsampled chain estimator $Q_{\mathrm{Pro}}$ (`chainProSharedEstimator` and
`chainProIndepEstimator`, under both rescaled $c = \mu^{-1}$ from Appendix A `final.tex:639` and
unscaled $c = 1$ from Eq. (9) `final.tex:331-332`) for Liang and Wu (`arXiv:2102.02525v1`):

- `lemma3_refutation_chainPro_rescaled`: Refutes Lemma 3 (`\label{lossyq}`, `final.tex:626-633`)
  under rescaled $c = \mu^{-1}$ for both shared and independent randomness at $n = 16$, $d = 256$,
  $s = 1$, $\mu = 1 / 256$, $\Delta_i = 1 > 0$, $\Delta_{ij} = 0$.
- `lemma1_refutation_chainPro_rescaled`: Refutes Lemma 1 (`\label{main1}`, `final.tex:458-480`)
  at step $t = 2$ under rescaled $c = \mu^{-1}$ at $n = 16$, $d = 256$, $s = 1$.
- `lemma1_refutation_chainPro_unscaled`: Refutes Lemma 1 (`\label{main1}`, `final.tex:477`) at
  step $t = 1$ under unscaled $c = 1$ for both shared and independent randomness at $n = 200$,
  $d = 256$, $s = 1$.
- `corollary1_refutation_chainPro_rescaled`: Refutes Corollary 1 (`\label{simple}`,
  `final.tex:491-503`) under rescaled $c = \mu^{-1}$ for both shared and independent randomness
  at $n = 16$, $d = 256$, $s = 1$.
- `corollary1_refutation_chainPro_unscaled`: Refutes Corollary 1 (`\label{simple}`,
  `final.tex:497`) under unscaled $c = 1$ for both shared and independent randomness at $n = 2$,
  $d = 8$, $s = 2$ with strictly positive bounds $\Delta_s = (1/1000, 1)$ and $\Delta_c = 1/1000$.
-/

public section

namespace Papers.arxiv_2102_02525

open MeasureTheory ProbabilityTheory Real Finset
open scoped BigOperators ENNReal

/-! ### Measurability, Boundedness, and Integration Helpers -/

private theorem zeroPadVec_rfl {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    zeroPadVec (le_refl d) v = v := by
  ext j; simp [zeroPadVec_apply]

private theorem unpadVec_rfl {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    (unpadVec v : EuclideanSpace ℝ (Fin d)) = v := by
  ext j; simp [unpadVec_apply]

private theorem norm_subsampleRotatedVec_sub_le {d : ℕ} {W : Matrix (Fin d) (Fin d) ℝ}
    {rSign : Fin d → ℝ} (hW : W.IsHadamard) (hs : ∀ k, rSign k = 1 ∨ rSign k = -1)
    (c : ℝ) (S : Finset (Fin d)) (zHat y : EuclideanSpace ℝ (Fin d)) :
    ‖subsampleRotatedVec W rSign c S zHat y - y‖ ≤
      |c| * ‖zHat - hadamardRotate W rSign y‖ := by
  rw [← norm_hadamardRotate hW hs, hadamardRotate_sub, EuclideanSpace.norm_eq]
  have hsq : ∑ j : Fin d, ‖(hadamardRotate W rSign (subsampleRotatedVec W rSign c S zHat y) -
      hadamardRotate W rSign y) j‖ ^ 2 ≤ (|c| * ‖zHat - hadamardRotate W rSign y‖) ^ 2 := by
    calc ∑ j : Fin d, ‖(hadamardRotate W rSign (subsampleRotatedVec W rSign c S zHat y) -
            hadamardRotate W rSign y) j‖ ^ 2
        ≤ ∑ j : Fin d, |c| ^ 2 * (zHat j - hadamardRotate W rSign y j) ^ 2 := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [PiLp.sub_apply, hadamardRotate_subsampleRotatedVec hW hs, Real.norm_eq_abs, sq_abs]
          by_cases hj : j ∈ S
          · simp only [hj, ↓reduceIte, add_sub_cancel_left, mul_pow, sq_abs]; exact le_rfl
          · simp only [hj, ↓reduceIte, add_zero, sub_self, zero_pow (by decide : 2 ≠ 0)]
            positivity
      _ = (|c| * ‖zHat - hadamardRotate W rSign y‖) ^ 2 := by
          rw [← Finset.mul_sum, mul_pow, EuclideanSpace.real_norm_sq_eq]; rfl
  simpa [Real.norm_eq_abs, sq_abs] using Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩

private theorem exists_chainProRev_bound {n d' : ℕ} (k : ℕ) [NeZero k]
    {W : Matrix (Fin d') (Fin d') ℝ} (hW : W.IsHadamard) (c : ℝ)
    (Δs : Fin n → ℝ) (Δc : Fin n → Fin n → ℝ) :
    ∀ rev : List (Fin n), ∃ M : ℝ, 0 ≤ M ∧
      ∀ (x y : Fin n → EuclideanSpace ℝ (Fin d')) (ω : Fin n → ClientRand d'),
        ValidDistances x y Δs Δc →
        (∀ i j, (ω i).1 j = 1 ∨ (ω i).1 j = -1) →
        ‖chainProRev k W c (fun a ↦ chainSideParam n d' (Δs a))
          (fun a b ↦ chainEdgeParam n d' (Δc a b)) x y ω rev -
          match rev with | [] => 0 | i :: _ => y i‖ ≤ M
  | [] => ⟨0, le_rfl, fun _ _ _ _ _ ↦ by simp⟩
  | [i₁] => by
      let Δs' : Fin n → ℝ := fun a ↦ chainSideParam n d' (Δs a)
      let ε₁ : ℝ := chainEpsParam k (Δs' i₁)
      refine ⟨|c| * (Real.sqrt d' * ((k : ℝ) * |ε₁| / 2)), by positivity,
        fun x y ω _ hsign ↦ ?_⟩
      rw [chainProRev_singleton]
      exact (norm_subsampleRotatedVec_sub_le hW (hsign i₁) c (ω i₁).2.2 _ (y i₁)).trans
        (mul_le_mul_of_nonneg_left (norm_moduloQuantizeVec_sub_le k ε₁ (ω i₁).2.1
          (hadamardRotate W (ω i₁).1 (y i₁)) (hadamardRotate W (ω i₁).1 (x i₁))) (abs_nonneg c))
  | i_t :: i_prev :: rest => by
      obtain ⟨M_prev, _, ih⟩ := exists_chainProRev_bound k hW c Δs Δc (i_prev :: rest)
      let Δs' : Fin n → ℝ := fun a ↦ chainSideParam n d' (Δs a)
      let Δc' : Fin n → Fin n → ℝ := fun a b ↦ chainEdgeParam n d' (Δc a b)
      let εt : ℝ := chainEpsParam k (revChainWeight Δs' Δc' (i_t :: i_prev :: rest))
      let M_raw : ℝ := |c| * (Real.sqrt d' * ((k : ℝ) * |εt| / 2) +
        (M_prev + (Δs i_prev + Δc i_prev i_t + Δs i_t)))
      refine ⟨max 0 M_raw, le_max_left 0 M_raw, fun x y ω hxy hsign ↦ ?_⟩
      refine le_trans ?_ (le_max_right 0 M_raw)
      rw [chainProRev_cons_cons]
      refine (norm_subsampleRotatedVec_sub_le hW (hsign i_t) c (ω i_t).2.2 _ (y i_t)).trans
        (mul_le_mul_of_nonneg_left ?_ (abs_nonneg c))
      let prev := chainProRev k W c Δs' Δc' x y ω (i_prev :: rest)
      have htri := norm_sub_le_norm_sub_add_norm_sub
        (WithLp.toLp 2 fun j ↦ moduloQuantize k εt (hadamardRotate W (ω i_t).1 prev j)
          (hadamardRotate W (ω i_t).1 (x i_t) j) (ω i_t).2.1)
        (hadamardRotate W (ω i_t).1 prev) (hadamardRotate W (ω i_t).1 (y i_t))
      have hz_bound := norm_moduloQuantizeVec_sub_le k εt (ω i_t).2.1
        (hadamardRotate W (ω i_t).1 prev) (hadamardRotate W (ω i_t).1 (x i_t))
      have hprev_y : ‖hadamardRotate W (ω i_t).1 prev - hadamardRotate W (ω i_t).1 (y i_t)‖ ≤
          M_prev + (Δs i_prev + Δc i_prev i_t + Δs i_t) := by
        rw [← hadamardRotate_sub, norm_hadamardRotate hW (hsign i_t)]
        have h2 : ‖y i_prev - y i_t‖ ≤ Δs i_prev + Δc i_prev i_t + Δs i_t := by
          calc ‖y i_prev - y i_t‖ ≤ ‖y i_prev - x i_prev‖ + ‖x i_prev - y i_t‖ :=
                norm_sub_le_norm_sub_add_norm_sub _ _ _
            _ ≤ ‖x i_prev - y i_prev‖ + (‖x i_prev - x i_t‖ + ‖x i_t - y i_t‖) := by
                rw [norm_sub_rev (y i_prev) (x i_prev)]
                exact add_le_add le_rfl (norm_sub_le_norm_sub_add_norm_sub _ _ _)
            _ ≤ Δs i_prev + (Δc i_prev i_t + Δs i_t) :=
                add_le_add (hxy.side_le i_prev)
                  (add_le_add (hxy.pair_le i_prev i_t) (hxy.side_le i_t))
            _ = Δs i_prev + Δc i_prev i_t + Δs i_t := by ring
        linarith [norm_sub_le_norm_sub_add_norm_sub prev (y i_prev) (y i_t), ih x y ω hxy hsign]
      linarith

private theorem measurable_chainProRev {n d' : ℕ} (k : ℕ) [NeZero k]
    (W : Matrix (Fin d') (Fin d') ℝ) (c : ℝ) (Δs' : Fin n → ℝ) (Δc' : Fin n → Fin n → ℝ)
    (x y : Fin n → EuclideanSpace ℝ (Fin d')) :
    ∀ rev : List (Fin n),
      Measurable (fun ω : Fin n → ClientRand d' ↦ chainProRev k W c Δs' Δc' x y ω rev)
  | [] => by simp only [chainProRev_nil]; exact measurable_const
  | [i₁] => by
      simp only [chainProRev_singleton, subsampleRotatedVec_def]
      have hr : Measurable (fun ω : Fin n → ClientRand d' ↦ (ω i₁).1) :=
        measurable_fst.comp (measurable_pi_apply i₁)
      refine measurable_hadamardInvRotate_comp W hr fun j ↦ ?_
      have hRy := measurable_hadamardRotate_coord_of W hr (y i₁) j
      have hq := measurable_moduloQuantize_comp k (chainEpsParam k (Δs' i₁)) hRy
        (measurable_hadamardRotate_coord_of W hr (x i₁) j)
        (measurable_fst.comp (measurable_snd.comp (measurable_pi_apply i₁)))
      exact hRy.add (Measurable.ite ((measurableSet_mem_finset j).preimage
        (measurable_snd.comp (measurable_snd.comp (measurable_pi_apply i₁))))
        (measurable_const.mul (hq.sub hRy)) measurable_const)
  | i_t :: i_prev :: rest => by
      have ih := measurable_chainProRev k W c Δs' Δc' x y (i_prev :: rest)
      simp only [chainProRev_cons_cons, subsampleRotatedVec_def]
      have hr : Measurable (fun ω : Fin n → ClientRand d' ↦ (ω i_t).1) :=
        measurable_fst.comp (measurable_pi_apply i_t)
      refine measurable_hadamardInvRotate_comp W hr fun j ↦ ?_
      have hRy := measurable_hadamardRotate_coord_of W hr (y i_t) j
      have hRprev : Measurable (fun ω : Fin n → ClientRand d' ↦
          hadamardRotate W (ω i_t).1 (chainProRev k W c Δs' Δc' x y ω (i_prev :: rest)) j) := by
        simp only [hadamardRotate_apply]
        exact measurable_const.mul (Finset.measurable_sum _ fun l _ ↦
          measurable_const.mul (((measurable_pi_apply l).comp hr).mul
            ((PiLp.continuous_apply 2 (fun _ : Fin d' ↦ ℝ) l).measurable.comp ih)))
      have hq := measurable_moduloQuantize_comp k
        (chainEpsParam k (revChainWeight Δs' Δc' (i_t :: i_prev :: rest))) hRprev
        (measurable_hadamardRotate_coord_of W hr (x i_t) j)
        (measurable_fst.comp (measurable_snd.comp (measurable_pi_apply i_t)))
      exact hRy.add (Measurable.ite ((measurableSet_mem_finset j).preimage
        (measurable_snd.comp (measurable_snd.comp (measurable_pi_apply i_t))))
        (measurable_const.mul (hq.sub hRy)) measurable_const)

private theorem measurable_unpad_chainProVec {n d d' k : ℕ} [NeZero k] (hd : d ≤ d')
    (W : Matrix (Fin d') (Fin d') ℝ) (c : ℝ) (Δs : Fin n → ℝ) (Δc : Fin n → Fin n → ℝ)
    (x y : Fin n → EuclideanSpace ℝ (Fin d)) {i : Fin n} (L : ClientChain n i) :
    Measurable (fun ω : Fin n → ClientRand d' ↦
      (unpadVec (chainProVec k W c (fun a ↦ chainSideParam n d' (Δs a))
        (fun a b ↦ chainEdgeParam n d' (Δc a b))
        (fun a ↦ zeroPadVec hd (x a)) (fun a ↦ zeroPadVec hd (y a)) ω L) :
        EuclideanSpace ℝ (Fin d))) := by
  have hbase := measurable_chainProRev k W c
    (fun a ↦ chainSideParam n d' (Δs a)) (fun a b ↦ chainEdgeParam n d' (Δc a b))
    (fun a ↦ zeroPadVec hd (x a)) (fun a ↦ zeroPadVec hd (y a)) L.nodes.reverse
  refine (WithLp.measurable_toLp 2 (Fin d → ℝ)).comp (measurable_pi_iff.mpr fun j ↦ ?_)
  simp only [chainProVec_def, unpadVec_apply]
  split_ifs with hj
  · exact (PiLp.continuous_apply 2 (fun _ : Fin d' ↦ ℝ) ⟨j, hj⟩).measurable.comp hbase
  · exact measurable_const

private theorem chainPro_diff_ae_le {n d d' k : ℕ} [NeZero k] (hd : d ≤ d')
    (W : Matrix (Fin d') (Fin d') ℝ) (c : ℝ) (Δs : Fin n → ℝ) (Δc : Fin n → Fin n → ℝ)
    {i : Fin n} (L : ClientChain n i) {x y : Fin n → EuclideanSpace ℝ (Fin d)}
    (hxy : ValidDistances x y Δs Δc) {M : ℝ}
    (hM : ∀ (x' y' : Fin n → EuclideanSpace ℝ (Fin d')) (ω : Fin n → ClientRand d'),
      ValidDistances x' y' Δs Δc → (∀ a j, (ω a).1 j = 1 ∨ (ω a).1 j = -1) →
      ‖chainProRev k W c (fun a ↦ chainSideParam n d' (Δs a))
        (fun a b ↦ chainEdgeParam n d' (Δc a b)) x' y' ω L.nodes.reverse -
        match L.nodes.reverse with | [] => 0 | a :: _ => y' a‖ ≤ M)
    {ω : Fin n → ClientRand d'} (hω : ∀ a j, (ω a).1 j = 1 ∨ (ω a).1 j = -1) :
    ‖unpadVec (chainProVec k W c (fun a ↦ chainSideParam n d' (Δs a))
      (fun a b ↦ chainEdgeParam n d' (Δc a b))
      (fun a ↦ zeroPadVec hd (x a)) (fun a ↦ zeroPadVec hd (y a)) ω L) - x i‖ ≤
      M + Δs i := by
  have hpad_sub : ∀ a b : EuclideanSpace ℝ (Fin d),
      zeroPadVec hd a - zeroPadVec hd b = zeroPadVec hd (a - b) := fun a b ↦ by
    ext j; simp only [PiLp.sub_apply, zeroPadVec_apply]; split_ifs <;> simp
  have hxy_pad : ValidDistances (fun a ↦ zeroPadVec hd (x a)) (fun a ↦ zeroPadVec hd (y a))
      Δs Δc := by
    rw [validDistances_iff]
    exact ⟨hxy.nonneg_side, hxy.nonneg_pair, hxy.symm_pair,
      fun a ↦ by rw [hpad_sub, norm_zeroPadVec]; exact hxy.side_le a,
      fun a b ↦ by rw [hpad_sub, norm_zeroPadVec]; exact hxy.pair_le a b⟩
  have hunpad_sub : ∀ u v : EuclideanSpace ℝ (Fin d'),
      (unpadVec (u - v) : EuclideanSpace ℝ (Fin d)) = unpadVec u - unpadVec v := fun u v ↦ by
    ext j; by_cases hj : (j : ℕ) < d' <;> simp [unpadVec_apply, hj]
  rw [← unpadVec_zeroPadVec hd (x i), ← hunpad_sub]
  refine (norm_unpadVec_le _).trans ?_
  have hbnd := hM (fun a ↦ zeroPadVec hd (x a)) (fun a ↦ zeroPadVec hd (y a)) ω hxy_pad hω
  cases hrev : L.nodes.reverse with
  | nil => exact absurd (List.reverse_eq_nil_iff.mp hrev) L.nonempty
  | cons a _ =>
      have hhd := List.head_reverse (by simp [hrev] : L.nodes.reverse ≠ [])
      simp only [hrev, List.head_cons] at hhd
      have ha_eq : a = i := hhd.trans L.last_eq
      subst a
      rw [hrev] at hbnd
      rw [chainProVec_def, hrev]
      calc ‖chainProRev k W c (fun a ↦ chainSideParam n d' (Δs a))
            (fun a b ↦ chainEdgeParam n d' (Δc a b))
            (fun a ↦ zeroPadVec hd (x a)) (fun a ↦ zeroPadVec hd (y a)) ω (i :: _) -
            zeroPadVec hd (x i)‖
          ≤ ‖chainProRev k W c (fun a ↦ chainSideParam n d' (Δs a))
              (fun a b ↦ chainEdgeParam n d' (Δc a b))
              (fun a ↦ zeroPadVec hd (x a)) (fun a ↦ zeroPadVec hd (y a)) ω (i :: _) -
              zeroPadVec hd (y i)‖ +
              ‖zeroPadVec hd (y i) - zeroPadVec hd (x i)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ M + Δs i := by
            refine add_le_add hbnd ?_
            rw [norm_sub_rev, hpad_sub, norm_zeroPadVec]
            exact hxy.side_le i

private theorem ae_sign_wynerZivRandMeasure (n d' s : ℕ) (hsd' : s ≤ d') :
    ∀ᵐ ω : Fin n → ClientRand d' ∂(wynerZivRandMeasure n d' s),
      ∀ a j, (ω a).1 j = 1 ∨ (ω a).1 j = -1 := by
  have : IsProbabilityMeasure (clientRandMeasure d' s) :=
    isProbabilityMeasure_clientRandMeasure hsd'
  have hsignC : ∀ᵐ ω : ClientRand d' ∂(clientRandMeasure d' s), ∀ j, ω.1 j = 1 ∨ ω.1 j = -1 := by
    rw [clientRandMeasure_def]
    exact Measure.quasiMeasurePreserving_fst.ae (ae_sign_rademacherSignMeasure d')
  rw [wynerZivRandMeasure_def]
  exact ae_all_iff.mpr fun a ↦
    (measurePreserving_eval (fun _ : Fin n ↦ clientRandMeasure d' s) a).quasiMeasurePreserving.ae
      hsignC

/-- Integrability of the squared estimation error of `chainProIndepEstimator` under
`wynerZivRandMeasure n d' s` for valid inputs `(x, y)`. -/
theorem integrable_chainProIndep_sub_sq {n d d' s k : ℕ} [NeZero k] (hd : d ≤ d')
    (hsd' : s ≤ d') {W : Matrix (Fin d') (Fin d') ℝ} (hW : W.IsHadamard) (c : ℝ)
    (Δs : Fin n → ℝ) (Δc : Fin n → Fin n → ℝ) (L : ∀ i : Fin n, ClientChain n i)
    {x y : Fin n → EuclideanSpace ℝ (Fin d)} (hxy : ValidDistances x y Δs Δc) (i : Fin n) :
    Integrable (fun ω : Fin n → ClientRand d' ↦
      ‖(chainProIndepEstimator n d d' k hd c Δs Δc W L).estimate i x y ω - x i‖ ^ 2)
      (wynerZivRandMeasure n d' s) := by
  have : IsProbabilityMeasure (wynerZivRandMeasure n d' s) :=
    isProbabilityMeasure_wynerZivRandMeasure n hsd'
  obtain ⟨M, _, hM⟩ := exists_chainProRev_bound k hW c Δs Δc (L i).nodes.reverse
  have hm : Measurable (fun ω : Fin n → ClientRand d' ↦
      ‖(chainProIndepEstimator n d d' k hd c Δs Δc W L).estimate i x y ω - x i‖ ^ 2) := by
    simp_rw [chainProIndepEstimator_apply]
    exact ((measurable_unpad_chainProVec hd W c Δs Δc x y (L i)).sub
      measurable_const).norm.pow_const 2
  refine Integrable.of_bound hm.aestronglyMeasurable ((M + Δs i) ^ 2) ?_
  filter_upwards [ae_sign_wynerZivRandMeasure n d' s hsd'] with ω hω
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), chainProIndepEstimator_apply]
  exact pow_le_pow_left₀ (norm_nonneg _) (chainPro_diff_ae_le hd W c Δs Δc (L i) hxy hM hω) 2

/-- Upper-boundedness of the worst-case MSE set for `chainProIndepEstimator`. -/
theorem worstCaseMSE_chainProIndep_bddAbove {n d d' s k : ℕ} [NeZero k] (hd : d ≤ d')
    (hsd' : s ≤ d') {W : Matrix (Fin d') (Fin d') ℝ} (hW : W.IsHadamard) (c : ℝ)
    (Δs : Fin n → ℝ) (Δc : Fin n → Fin n → ℝ) (L : ∀ i : Fin n, ClientChain n i) (i : Fin n) :
    BddAbove {v : ℝ | ∃ x y, ValidDistances x y Δs Δc ∧
      v = ∫ ω, ‖(chainProIndepEstimator n d d' k hd c Δs Δc W L).estimate i x y ω - x i‖ ^ 2
        ∂(wynerZivRandMeasure n d' s)} := by
  have : IsProbabilityMeasure (wynerZivRandMeasure n d' s) :=
    isProbabilityMeasure_wynerZivRandMeasure n hsd'
  obtain ⟨M, _, hM⟩ := exists_chainProRev_bound k hW c Δs Δc (L i).nodes.reverse
  refine ⟨(M + Δs i) ^ 2, ?_⟩
  rintro _ ⟨x, y, hxy, rfl⟩
  have hae : ∀ᵐ ω : Fin n → ClientRand d' ∂(wynerZivRandMeasure n d' s),
      ‖(chainProIndepEstimator n d d' k hd c Δs Δc W L).estimate i x y ω - x i‖ ^ 2 ≤
        (M + Δs i) ^ 2 := by
    filter_upwards [ae_sign_wynerZivRandMeasure n d' s hsd'] with ω hω
    rw [chainProIndepEstimator_apply]
    exact pow_le_pow_left₀ (norm_nonneg _) (chainPro_diff_ae_le hd W c Δs Δc (L i) hxy hM hω) 2
  calc ∫ ω, ‖(chainProIndepEstimator n d d' k hd c Δs Δc W L).estimate i x y ω - x i‖ ^ 2
        ∂(wynerZivRandMeasure n d' s)
      ≤ ∫ _ : Fin n → ClientRand d', (M + Δs i) ^ 2 ∂(wynerZivRandMeasure n d' s) :=
        integral_mono_ae (integrable_chainProIndep_sub_sq (k := k) hd hsd' hW c Δs Δc L hxy i)
          (integrable_const _) hae
    _ = (M + Δs i) ^ 2 := by rw [integral_const, probReal_univ, one_smul]

private theorem measurable_chainProIndep {n d d' k : ℕ} [NeZero k] (hd : d ≤ d')
    (W : Matrix (Fin d') (Fin d') ℝ) (c : ℝ)
    (Δs : Fin n → ℝ) (Δc : Fin n → Fin n → ℝ) (L : ∀ i : Fin n, ClientChain n i)
    (x y : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    Measurable (fun ω : Fin n → ClientRand d' ↦
      (chainProIndepEstimator n d d' k hd c Δs Δc W L).estimate i x y ω) := by
  have hest_eq : ∀ ω : Fin n → ClientRand d',
      (chainProIndepEstimator n d d' k hd c Δs Δc W L).estimate i x y ω =
      (unpadVec (chainProVec k W c (fun a ↦ chainSideParam n d' (Δs a))
        (fun a b ↦ chainEdgeParam n d' (Δc a b))
        (fun a ↦ zeroPadVec hd (x a)) (fun a ↦ zeroPadVec hd (y a)) ω (L i)) :
        EuclideanSpace ℝ (Fin d)) := fun ω ↦ chainProIndepEstimator_apply ..
  simp_rw [hest_eq]
  exact measurable_unpad_chainProVec hd W c Δs Δc x y (L i)

private theorem integral_uniformSubsetMeasure_one {d : ℕ} (g : Finset (Fin d) → ℝ) :
    ∫ S, g S ∂uniformSubsetMeasure d 1 = (d : ℝ)⁻¹ * ∑ j : Fin d, g {j} := by
  rw [integral_uniformSubsetMeasure, card_subsetCardFinset, Nat.choose_one_right, smul_eq_mul,
    subsetCardFinset_def, Finset.powersetCard_one, Finset.sum_map]
  rfl

private theorem integral_pi_zero_one {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {g : Ω × Ω → ℝ}
    (hg : Integrable g (μ.prod μ)) :
    ∫ ω : Fin (n + 2) → Ω, g (ω 0, ω 1) ∂(Measure.pi fun _ ↦ μ) =
      ∫ ω₀, ∫ ω₁, g (ω₀, ω₁) ∂μ ∂μ := by
  let f : (Fin (n + 2) → Ω) → Ω × Ω :=
    Prod.map id (Function.eval 0) ∘ MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 2) ↦ Ω) 0
  have mp : MeasurePreserving f (Measure.pi fun _ ↦ μ) (μ.prod μ) :=
    ((MeasurePreserving.id μ).prod
      (measurePreserving_eval (fun _ : Fin (n + 1) ↦ μ) 0)).comp
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 2) ↦ μ) 0)
  have hmap := mp.map_eq
  have heq : (fun ω : Fin (n + 2) → Ω ↦ g (ω 0, ω 1)) = fun ω ↦ g (f ω) := by
    ext ω; change g (ω 0, ω 1) = g (ω 0, ω (Fin.succ 0)); rfl
  rw [heq, ← integral_map mp.measurable.aemeasurable (hmap ▸ hg.aestronglyMeasurable), hmap]
  exact integral_prod g hg

/-! ### Analytic Bounds at `n = 16, d = 256` and Two-Step `Q_Pro` Lower Bounds -/

private theorem log_sqrt_16_eq : Real.log (Real.sqrt (16 : ℝ)) = 2 * Real.log 2 := by
  rw [show (16 : ℝ) = (4 : ℝ) ^ (2 : ℕ) by norm_num, Real.sqrt_sq (by norm_num),
    show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
  simp

/-- At `n = 16`, the Wyner-Ziv bit parameter equals `3`. -/
theorem wynerZivBits_16 : wynerZivBits 16 = 3 := by
  rw [wynerZivBits_def, Nat.ceil_eq_iff (by norm_num : 3 ≠ 0)]
  have hlog16 : Real.log (16 : ℝ) = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]; simp
  have hlo : 4 < 12 * Real.log (16 : ℝ) := by linarith [Real.log_two_gt_d9]
  have hhi : 12 * Real.log (16 : ℝ) < 36 := by linarith [Real.log_two_lt_d9]
  have hsqrt_lo : (2 : ℝ) < Real.sqrt (12 * Real.log 16) := by
    have h := Real.sqrt_lt_sqrt (by norm_num) (by linarith : (2 : ℝ) ^ 2 < 12 * Real.log 16)
    rwa [Real.sqrt_sq (by norm_num)] at h
  have hsqrt_hi : Real.sqrt (12 * Real.log 16) < 6 := by
    have h := Real.sqrt_lt_sqrt (by linarith) (by linarith : 12 * Real.log 16 < (6 : ℝ) ^ 2)
    rwa [Real.sqrt_sq (by norm_num)] at h
  have harg : 0 < 2 + Real.sqrt (12 * Real.log 16) := by linarith
  refine ⟨?_, le_of_lt ?_⟩
  · change (2 : ℝ) < Real.logb 2 (2 + Real.sqrt (12 * Real.log 16))
    rw [Real.lt_logb_iff_rpow_lt one_lt_two harg, show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num]
    linarith
  · change Real.logb 2 (2 + Real.sqrt (12 * Real.log 16)) < 3
    rw [Real.logb_lt_iff_lt_rpow one_lt_two harg, show (2 : ℝ) ^ (3 : ℝ) = 8 by norm_num]
    linarith

/-- At `n = 16`, the Wyner-Ziv resolution parameter `wynerZivK 16` equals `8`. -/
theorem wynerZivK_16 : wynerZivK 16 = 8 := by
  rw [wynerZivK_def, wynerZivBits_16]; norm_num

private theorem chainSideParam_16_256_bounds :
    (1 : ℝ) / 16 < chainSideParam 16 256 1 ∧ chainSideParam 16 256 1 < 3 / 16 := by
  rw [chainSideParam_def]
  have hlo : ((1 : ℝ) / 16) ^ 2 < 6 * ((1 : ℝ) ^ 2 / 256) * Real.log (Real.sqrt 16) := by
    rw [log_sqrt_16_eq]; linarith [Real.log_two_gt_d9]
  have hhi : 6 * ((1 : ℝ) ^ 2 / 256) * Real.log (Real.sqrt 16) < (3 / 16 : ℝ) ^ 2 := by
    rw [log_sqrt_16_eq]; linarith [Real.log_two_lt_d9]
  refine ⟨?_, ?_⟩
  · have h := Real.sqrt_lt_sqrt (by positivity) hlo
    rwa [Real.sqrt_sq (by positivity)] at h
  · have h := Real.sqrt_lt_sqrt (by positivity) hhi
    rwa [Real.sqrt_sq (by positivity)] at h

private theorem chainCoeffC_two_16_lt : chainCoeffC 2 16 < 848 := by
  rw [chainCoeffC_def]
  have he1 : (2.718 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have he23 : (1 : ℝ) ≤ Real.exp ((2 : ℝ) / 3) := Real.one_le_exp (by positivity)
  have hleft : 576 * ((2 : ℝ) ^ 2) / Real.exp 1 < 848 := by
    rw [div_lt_iff₀ (Real.exp_pos 1)]; linarith
  have hright : 3 * (16 : ℝ) + 36 / Real.exp ((2 : ℝ) / 3) < 848 := by
    have hdiv : 36 / Real.exp ((2 : ℝ) / 3) ≤ 36 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    linarith
  exact max_lt hleft hright

private theorem chainDistSq_16_pair_lt :
    chainDistSq 16 (fun _ ↦ 1) (fun _ _ ↦ 0)
      (pairChains 16 (Fin.ne_of_val_ne (by norm_num)) 1) < 9 := by
  rw [pairChains_one (Fin.ne_of_val_ne (by norm_num)) (by norm_num), chainDistSq_pair]
  have hc := chainCoeffC_two_16_lt
  linarith [max_lt (by norm_num : 2 * ((1 : ℝ) ^ 2 + 0 ^ 2) < 6)
    (by linarith : chainCoeffC 2 16 / 154 * ((1 : ℝ) ^ 2 + 2 * 0 ^ 2) +
      3 * (16 : ℝ) * 1 ^ 2 / 154 < 6)]

private theorem wynerZivTailCoeff_16_lt : wynerZivTailCoeff 16 < (13 / 10 : ℝ) ^ 2 := by
  rw [wynerZivTailCoeff_def, wynerZivK_16]
  have hrpow : ((16 : ℕ) : ℝ) ^ (-(3 : ℝ) / 2) = 1 / 64 := by
    rw [Nat.cast_ofNat, show (16 : ℝ) = (4 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num)]
    norm_num
  have hlog4 : Real.log (Real.sqrt ((16 : ℕ) : ℝ)) = 2 * Real.log 2 := by
    rw [Nat.cast_ofNat, log_sqrt_16_eq]
  rw [hrpow, hlog4]
  norm_num
  linarith [Real.log_two_lt_d9]

private theorem abs_hadamardRotate_single_zero {d : ℕ} {W : Matrix (Fin d) (Fin d) ℝ}
    {rSign : Fin d → ℝ} (hW : W.IsHadamard) (hs : ∀ k, rSign k = 1 ∨ rSign k = -1)
    {Δ : ℝ} (hΔ : 0 ≤ Δ) (hd0 : 0 < d) (j : Fin d) :
    |hadamardRotate W rSign (Δ • EuclideanSpace.single ⟨0, hd0⟩ 1) j| = Δ / Real.sqrt d := by
  rw [hadamardRotate_apply, Finset.sum_eq_single ⟨0, hd0⟩]
  · simp only [PiLp.smul_apply, PiLp.single_apply, ↓reduceIte, smul_eq_mul, mul_one]
    have hWj_sq : W j ⟨0, hd0⟩ ^ 2 = 1 := by
      simpa [star_trivial, sq] using (Unitary.mem_iff.mp (hW.apply_mem j ⟨0, hd0⟩)).1
    have hWj : |W j ⟨0, hd0⟩| = 1 := by
      rcases sq_eq_one_iff.mp hWj_sq with h | h <;> simp [h]
    have hs0 : |rSign ⟨0, hd0⟩| = 1 := by rcases hs ⟨0, hd0⟩ with h | h <;> simp [h]
    rw [abs_mul, abs_mul, abs_mul, abs_inv, abs_of_nonneg (Real.sqrt_nonneg _),
      hWj, hs0, abs_of_nonneg hΔ, one_mul, one_mul, div_eq_inv_mul]
  · intro k _ hk; simp [hk]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

private theorem div_sqrt_le_chainSideParam {n d : ℕ} (hn : 2 ≤ n) (hd0 : 0 < d)
    {Δ : ℝ} (hΔ : 0 ≤ Δ) : Δ / Real.sqrt d ≤ chainSideParam n d Δ := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd0
  have hlog2 : 0.6931471803 < Real.log (n : ℝ) :=
    Real.log_two_gt_d9.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast hn))
  have hlog_ge : (1 : ℝ) ≤ 6 * Real.log (Real.sqrt n) := by
    rw [show 6 * Real.log (Real.sqrt n) = 3 * Real.log n by
      rw [Real.log_sqrt (by positivity)]; ring]; linarith
  have hsq_le : (Δ / Real.sqrt d) ^ 2 ≤ 6 * (Δ ^ 2 / (d : ℝ)) * Real.log (Real.sqrt n) := by
    rw [div_pow, Real.sq_sqrt hd_pos.le]; nlinarith [div_nonneg (sq_nonneg Δ) hd_pos.le]
  rw [chainSideParam_def, ← Real.sqrt_sq (div_nonneg hΔ (Real.sqrt_nonneg _))]
  exact Real.sqrt_le_sqrt hsq_le

private theorem chainProRev_singleton_e0_eq {n d : ℕ} (hn : 2 ≤ n) (hd0 : 0 < d) (k : ℕ)
    (hk : 4 ≤ k) {W : Matrix (Fin d) (Fin d) ℝ} (hW : W.IsHadamard) (c : ℝ)
    (Δs' : Fin n → ℝ) (Δc' : Fin n → Fin n → ℝ) {i : Fin n}
    (hΔ' : Δs' i = chainSideParam n d 1) (x y : Fin n → EuclideanSpace ℝ (Fin d))
    (hx : x i = 0) (hy : y i = EuclideanSpace.single ⟨0, hd0⟩ 1)
    (ω : Fin n → ClientRand d) (hs : ∀ j, (ω i).1 j = 1 ∨ (ω i).1 j = -1)
    (hu : (ω i).2.1 ∈ Set.Ico (0 : ℝ) 1) (hk_nz : NeZero k := ⟨by omega⟩) :
    chainProRev k W c Δs' Δc' x y ω [i] =
      subsampleRotatedVec W (ω i).1 c (ω i).2.2 0 (EuclideanSpace.single ⟨0, hd0⟩ 1) := by
  rw [chainProRev_singleton, hx, hy]
  have hΔ'_pos : 0 < Δs' i :=
    lt_of_lt_of_le (div_pos one_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd0)))
      (hΔ' ▸ div_sqrt_le_chainSideParam hn hd0 zero_le_one)
  have hε_pos : 0 < chainEpsParam k (Δs' i) := by
    rw [chainEpsParam_def]; have : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    exact div_pos (by positivity) (by linarith)
  have hcond : 2 * (chainEpsParam k (Δs' i) + Δs' i) ≤ (k : ℝ) * chainEpsParam k (Δs' i) :=
    (two_mul_add_chainEpsParam_eq (by omega) (Δs' i)).le
  have h0 : ∀ j : Fin d, moduloQuantize k (chainEpsParam k (Δs' i))
      (hadamardRotate W (ω i).1 (EuclideanSpace.single ⟨0, hd0⟩ 1) j)
      (hadamardRotate W (ω i).1 (0 : EuclideanSpace ℝ (Fin d)) j) (ω i).2.1 = 0 := fun j ↦ by
    have hxh : |hadamardRotate W (ω i).1 (0 : EuclideanSpace ℝ (Fin d)) j -
        hadamardRotate W (ω i).1 (EuclideanSpace.single ⟨0, hd0⟩ 1) j| ≤ Δs' i := by
      simp only [hadamardRotate_zero, PiLp.zero_apply, zero_sub, abs_neg]
      simpa using (abs_hadamardRotate_single_zero hW hs zero_le_one hd0 j).le.trans
        (hΔ' ▸ div_sqrt_le_chainSideParam hn hd0 zero_le_one)
    rw [moduloQuantize_eq_grid hε_pos hcond hxh hu, moduloGridInt_def, moduloFrac_def]
    simp only [hadamardRotate_zero, PiLp.zero_apply, zero_div, Int.floor_zero, Int.cast_zero,
      sub_zero, not_lt.mpr hu.1, ↓reduceIte, zero_mul]
  simp_rw [h0]; rfl

private theorem sq_ge_four_fifths_sub_four_sq {z h δ : ℝ} (hzh : |z - h| ≤ δ) :
    (4 / 5 : ℝ) * h ^ 2 - 4 * δ ^ 2 ≤ z ^ 2 := by
  have hsq : (z - h) ^ 2 ≤ δ ^ 2 := by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hzh 2
  nlinarith [sq_nonneg (5 * z - 4 * h)]

private theorem ae_card_uniformSubsetMeasure_one (d s : ℕ) :
    ∀ᵐ S ∂uniformSubsetMeasure d s, S.card = s := by
  rw [ae_iff, uniformSubsetMeasure_def, Measure.uniformOfFinset_apply]
  simp only [Set.mem_ofPred_eq]
  rw [show Finset.filter (fun S : Finset (Fin d) ↦ ¬ S.card = s) (subsetCardFinset d s) = ∅ by
    ext S; simp [mem_subsetCardFinset]]; simp

private theorem chainPro_rescaled_16_256_lower {d : ℕ} (hd : d = 256)
    (W : Matrix (Fin d) (Fin d) ℝ) (hW : W.IsHadamard) :
    let n : ℕ := 16
    let s : ℕ := 1
    let k : ℕ := wynerZivK n
    let Δs : Fin n → ℝ := fun _ ↦ 1
    let Δc : Fin n → Fin n → ℝ := fun _ _ ↦ 0
    let L : ∀ i : Fin n, ClientChain n i := pairChains n (Fin.ne_of_val_ne (by norm_num))
    ENNReal.ofReal 14745600 ≤ worstCaseMSE (clientRandMeasure d s) Δs Δc
        (chainProSharedEstimator n d d k le_rfl 256 Δs Δc W L) 1 ∧
      ENNReal.ofReal 35840 ≤ worstCaseMSE (wynerZivRandMeasure n d s) Δs Δc
        (chainProIndepEstimator n d d k le_rfl 256 Δs Δc W L) 1 := by
  intro n s k Δs Δc L
  subst hd
  have hk_eq : k = 8 := wynerZivK_16
  have hsd : s ≤ 256 := by norm_num
  have hprobS : IsProbabilityMeasure (uniformSubsetMeasure 256 s) :=
    isProbabilityMeasure_uniformSubsetMeasure hsd
  have hprobC : IsProbabilityMeasure (clientRandMeasure 256 s) :=
    isProbabilityMeasure_clientRandMeasure hsd
  have hprobW : IsProbabilityMeasure (wynerZivRandMeasure n 256 s) :=
    isProbabilityMeasure_wynerZivRandMeasure n hsd
  let e0 : EuclideanSpace ℝ (Fin 256) := EuclideanSpace.single ⟨0, by norm_num⟩ 1
  let x₀ : Fin n → EuclideanSpace ℝ (Fin 256) := 0
  let y₀ : Fin n → EuclideanSpace ℝ (Fin 256) := fun i ↦ if i.val = 0 then e0 else 0
  have hvalid₀ : ValidDistances x₀ y₀ Δs Δc := by
    rw [validDistances_iff]
    refine ⟨fun _ ↦ zero_le_one, fun _ _ ↦ le_rfl, fun _ _ ↦ rfl, fun i ↦ ?_, fun _ _ ↦ ?_⟩
    · dsimp [x₀, y₀, Δs]; split_ifs <;> simp [e0]
    · simp [x₀, Δc]
  let Δs' : Fin n → ℝ := fun a ↦ chainSideParam n 256 (Δs a)
  let Δc' : Fin n → Fin n → ℝ := fun a b ↦ chainEdgeParam n 256 (Δc a b)
  let ε : ℝ := chainEpsParam k (Δs' 0)
  have hΔ'0 : Δs' 0 = chainSideParam 16 256 1 := rfl
  obtain ⟨hΔ'0_lo, hΔ'0_hi⟩ := chainSideParam_16_256_bounds
  have hk_r : (k : ℝ) = 8 := by exact_mod_cast hk_eq
  have hε_pos : 0 < ε := by
    rw [show ε = chainEpsParam k (Δs' 0) from rfl, chainEpsParam_def, hk_r, hΔ'0]; linarith
  have h4ε_le : (k : ℝ) * ε / 2 ≤ 1 / 4 := by
    rw [show ε = chainEpsParam k (Δs' 0) from rfl, chainEpsParam_def, hk_r, hΔ'0]; linarith
  have hL1 : (L 1).nodes.reverse = [1, 0] := by
    dsimp only [L]
    rw [pairChains_one (Fin.ne_of_val_ne (by norm_num)) (by norm_num), ClientChain.pair_nodes]
    rfl
  have hrev_wt : revChainWeight Δs' Δc' [1, 0] = Δs' 0 := by
    simp [revChainWeight_cons_cons, revChainWeight_singleton, Δc', Δc, chainEdgeParam_def]
  let prev : ClientRand 256 → EuclideanSpace ℝ (Fin 256) :=
    fun ω₀ ↦ subsampleRotatedVec W ω₀.1 256 ω₀.2.2 0 e0
  let out : ClientRand 256 → ClientRand 256 → EuclideanSpace ℝ (Fin 256) :=
    fun ω₀ ω₁ ↦ subsampleRotatedVec W ω₁.1 256 ω₁.2.2
      (WithLp.toLp 2 fun j ↦
        moduloQuantize k ε (hadamardRotate W ω₁.1 (prev ω₀) j) 0 ω₁.2.1) 0
  have hstep1 : ∀ (ω : Fin n → ClientRand 256),
      (∀ j, (ω 0).1 j = 1 ∨ (ω 0).1 j = -1) → (ω 0).2.1 ∈ Set.Ico (0 : ℝ) 1 →
      unpadVec (chainProVec k W 256 Δs' Δc'
        (fun a ↦ zeroPadVec le_rfl (x₀ a)) (fun a ↦ zeroPadVec le_rfl (y₀ a)) ω (L 1)) =
      out (ω 0) (ω 1) := by
    intro ω hr0 hu0
    simp_rw [zeroPadVec_rfl, unpadVec_rfl]
    rw [chainProVec_def, hL1, chainProRev_cons_cons]
    have hp0 : chainProRev k W 256 Δs' Δc' x₀ y₀ ω [0] = prev (ω 0) :=
      chainProRev_singleton_e0_eq (by norm_num) (by norm_num : 0 < 256) k (by omega) hW 256
        Δs' Δc' rfl x₀ y₀ rfl (by simp only [y₀, Fin.val_zero, ↓reduceIte, e0]) ω hr0 hu0
    rw [hp0, hrev_wt, show x₀ 1 = 0 from rfl, show y₀ 1 = 0 by simp [y₀]]
    dsimp [out, ε]
    rw [hadamardRotate_zero]
    simp only [PiLp.zero_apply]
  have hprev_rot : ∀ (ω₀ : ClientRand 256) (j₀ : Fin 256),
      (∀ j, ω₀.1 j = 1 ∨ ω₀.1 j = -1) → ω₀.2.2 = {j₀} →
      ∀ j : Fin 256, hadamardRotate W ω₀.1 (prev ω₀) j =
        if j = j₀ then -255 * hadamardRotate W ω₀.1 e0 j₀
        else hadamardRotate W ω₀.1 e0 j := by
    intro ω₀ j₀ hr0 hj₀ j
    dsimp [prev]
    rw [hj₀, hadamardRotate_subsampleRotatedVec hW hr0 256 {j₀} 0 e0 j]
    by_cases hj : j = j₀
    · subst hj; simp only [Finset.mem_singleton, ↓reduceIte, PiLp.zero_apply]; ring
    · simp only [Finset.mem_singleton, hj, ↓reduceIte, add_zero]
  have hprev_norm_sq : ∀ (ω₀ : ClientRand 256),
      (∀ j, ω₀.1 j = 1 ∨ ω₀.1 j = -1) → ω₀.2.2.card = 1 →
      ‖prev ω₀‖ ^ 2 = 255 := by
    intro ω₀ hr0 hS0
    obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.mp hS0
    rw [← norm_hadamardRotate hW hr0, EuclideanSpace.real_norm_sq_eq]
    have he0_sq : ∀ j : Fin 256, (hadamardRotate W ω₀.1 e0 j) ^ 2 = 1 / 256 := fun j ↦ by
      have habs := abs_hadamardRotate_single_zero hW hr0 zero_le_one (by norm_num : 0 < 256) j
      have hd_sqrt : Real.sqrt (256 : ℝ) = 16 := by
        rw [show (256 : ℝ) = 16 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      change |hadamardRotate W ω₀.1 ((1 : ℝ) • e0) j| = 1 / Real.sqrt (256 : ℝ) at habs
      rw [one_smul, hd_sqrt] at habs
      have hsq : |hadamardRotate W ω₀.1 e0 j| ^ 2 = (1 / 16 : ℝ) ^ 2 := congrArg (· ^ 2) habs
      rw [sq_abs] at hsq
      exact hsq.trans (by norm_num)
    have hpt : ∀ j : Fin 256, (hadamardRotate W ω₀.1 (prev ω₀) j) ^ 2 =
        (1 / 256 : ℝ) + if j = j₀ then 254 else 0 := fun j ↦ by
      rw [hprev_rot ω₀ j₀ hr0 hj₀ j]
      by_cases hj : j = j₀
      · subst hj; simp only [↓reduceIte, mul_pow, he0_sq j]; norm_num
      · simp only [hj, ↓reduceIte, he0_sq j, add_zero]
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    rw [Finset.sum_ite_eq' Finset.univ j₀ (fun _ ↦ (254 : ℝ))]
    simp only [Finset.mem_univ, ↓reduceIte]
    norm_num
  have hout_norm_sq : ∀ (ω₀ : ClientRand 256) (rSign₁ : Fin 256 → ℝ) (u₁ : ℝ) (j₁ : Fin 256),
      (∀ j, rSign₁ j = 1 ∨ rSign₁ j = -1) →
      ‖out ω₀ (rSign₁, u₁, {j₁})‖ ^ 2 =
        65536 * (moduloQuantize k ε (hadamardRotate W rSign₁ (prev ω₀) j₁) 0 u₁) ^ 2 := by
    intro ω₀ rSign₁ u₁ j₁ hr1
    rw [← norm_hadamardRotate hW hr1, EuclideanSpace.real_norm_sq_eq]
    have hpt : ∀ j : Fin 256, (hadamardRotate W rSign₁ (out ω₀ (rSign₁, u₁, {j₁})) j) ^ 2 =
        if j = j₁ then
          65536 * (moduloQuantize k ε (hadamardRotate W rSign₁ (prev ω₀) j₁) 0 u₁) ^ 2
        else 0 := fun j ↦ by
      dsimp [out]
      rw [hadamardRotate_subsampleRotatedVec hW hr1 256 {j₁} _ 0 j, hadamardRotate_zero,
        PiLp.zero_apply, zero_add, sub_zero]
      by_cases hj : j = j₁
      · subst hj; simp only [Finset.mem_singleton, ↓reduceIte]; ring
      · simp only [Finset.mem_singleton, hj, ↓reduceIte]; norm_num
    simp_rw [hpt]
    rw [Finset.sum_ite_eq' Finset.univ j₁]
    simp only [Finset.mem_univ, ↓reduceIte]
  have hsignC : ∀ᵐ ω : ClientRand 256 ∂(clientRandMeasure 256 s), ∀ j, ω.1 j = 1 ∨ ω.1 j = -1 := by
    rw [clientRandMeasure_def]
    exact Measure.quasiMeasurePreserving_fst.ae (ae_sign_rademacherSignMeasure 256)
  have huC : ∀ᵐ ω : ClientRand 256 ∂(clientRandMeasure 256 s), ω.2.1 ∈ Set.Ico (0 : ℝ) 1 := by
    rw [clientRandMeasure_def]
    exact Measure.quasiMeasurePreserving_snd.ae
      (Measure.quasiMeasurePreserving_fst.ae ae_unitIntervalMeasure_mem)
  have hSC : ∀ᵐ ω : ClientRand 256 ∂(clientRandMeasure 256 s), ω.2.2.card = 1 := by
    rw [clientRandMeasure_def]
    exact Measure.quasiMeasurePreserving_snd.ae
      (Measure.quasiMeasurePreserving_snd.ae (ae_card_uniformSubsetMeasure_one 256 s))
  have hshared_ge : ENNReal.ofReal 14745600 ≤ worstCaseMSE (clientRandMeasure 256 s) Δs Δc
      (chainProSharedEstimator n 256 256 k le_rfl 256 Δs Δc W L) 1 := by
    have hint := integrable_chainProShared_sub_sq (k := k) le_rfl hsd hW 256 Δs Δc L hvalid₀ 1
    refine le_trans (ENNReal.ofReal_le_ofReal ?_)
      (integral_norm_sq_le_worstCaseMSE hvalid₀
        (measurable_chainProShared (k := k) le_rfl W 256 Δs Δc L x₀ y₀ 1).aestronglyMeasurable
        hint)
    have hae_le : ∀ᵐ ω : ClientRand 256 ∂(clientRandMeasure 256 s),
        (14745600 : ℝ) ≤
          ‖(chainProSharedEstimator n 256 256 k le_rfl 256 Δs Δc W L).estimate 1 x₀ y₀ ω -
            x₀ 1‖ ^ 2 := by
      filter_upwards [hsignC, huC, hSC] with ω hr hu hS
      obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.mp hS
      rw [chainProSharedEstimator_apply, hstep1 (fun _ ↦ ω) hr hu, show x₀ 1 = 0 from rfl,
        sub_zero]
      have hω_eq : ω = (ω.1, ω.2.1, {j₀}) := by ext <;> simp [hj₀]
      conv_rhs => rw [hω_eq]
      rw [hout_norm_sq (ω.1, ω.2.1, {j₀}) ω.1 ω.2.1 j₀ hr]
      have hrot_j0 : |hadamardRotate W ω.1 (prev (ω.1, ω.2.1, {j₀})) j₀| = 255 / 16 := by
        rw [← hω_eq, hprev_rot ω j₀ hr hj₀ j₀]
        simp only [↓reduceIte, abs_mul, show |(-255 : ℝ)| = 255 by norm_num]
        have habs := abs_hadamardRotate_single_zero hW hr zero_le_one (by norm_num : 0 < 256) j₀
        have hd_sqrt : Real.sqrt (256 : ℝ) = 16 := by
          rw [show (256 : ℝ) = 16 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        change |hadamardRotate W ω.1 ((1 : ℝ) • e0) j₀| = 1 / Real.sqrt (256 : ℝ) at habs
        rw [one_smul, hd_sqrt] at habs
        rw [habs]
        norm_num
      have hq_diff :
          |moduloQuantize k ε (hadamardRotate W ω.1 (prev (ω.1, ω.2.1, {j₀})) j₀) 0 ω.2.1 -
            hadamardRotate W ω.1 (prev (ω.1, ω.2.1, {j₀})) j₀| ≤ 1 / 4 :=
        (abs_moduloQuantize_sub_h_le k hε_pos.le _ 0 ω.2.1).trans h4ε_le
      have hq_abs :
          (15 : ℝ) ≤ |moduloQuantize k ε
            (hadamardRotate W ω.1 (prev (ω.1, ω.2.1, {j₀})) j₀) 0 ω.2.1| := by
        have htri := abs_sub_abs_le_abs_sub
          (hadamardRotate W ω.1 (prev (ω.1, ω.2.1, {j₀})) j₀)
          (moduloQuantize k ε (hadamardRotate W ω.1 (prev (ω.1, ω.2.1, {j₀})) j₀) 0 ω.2.1)
        rw [abs_sub_comm] at htri; linarith
      have hq_sq : (225 : ℝ) ≤
          (moduloQuantize k ε
            (hadamardRotate W ω.1 (prev (ω.1, ω.2.1, {j₀})) j₀) 0 ω.2.1) ^ 2 := by
        rw [← sq_abs]; nlinarith
      linarith
    have hconst : ∫ _ : ClientRand 256, (14745600 : ℝ) ∂(clientRandMeasure 256 s) = 14745600 := by
      simp
    rw [← hconst]
    exact integral_mono_ae (integrable_const _) hint hae_le
  have hindep_ge : ENNReal.ofReal 35840 ≤ worstCaseMSE (wynerZivRandMeasure n 256 s) Δs Δc
      (chainProIndepEstimator n 256 256 k le_rfl 256 Δs Δc W L) 1 := by
    have hint := integrable_chainProIndep_sub_sq (k := k) le_rfl hsd hW 256 Δs Δc L hvalid₀ 1
    refine le_trans (ENNReal.ofReal_le_ofReal ?_)
      (integral_norm_sq_le_worstCaseMSE hvalid₀
        (measurable_chainProIndep (k := k) le_rfl W 256 Δs Δc L x₀ y₀ 1).aestronglyMeasurable
        hint)
    have hmeas_prev : Measurable prev := by
      simp only [prev, subsampleRotatedVec_def]
      have hr0 : Measurable (fun ω : ClientRand 256 ↦ ω.1) := measurable_fst
      have hS0 : Measurable (fun ω : ClientRand 256 ↦ ω.2.2) :=
        measurable_snd.comp measurable_snd
      refine measurable_hadamardInvRotate_comp W hr0 fun j ↦ ?_
      have hRy := measurable_hadamardRotate_coord_of W hr0 e0 j
      exact hRy.add (Measurable.ite
        ((measurableSet_mem_finset j).preimage hS0)
        (measurable_const.mul (measurable_const.sub hRy)) measurable_const)
    have hmeas_out : Measurable (fun p : ClientRand 256 × ClientRand 256 ↦ out p.1 p.2) := by
      simp only [out, subsampleRotatedVec_def, hadamardRotate_zero, PiLp.zero_apply]
      have hr1 : Measurable (fun p : ClientRand 256 × ClientRand 256 ↦ p.2.1) :=
        measurable_fst.comp measurable_snd
      have hu1 : Measurable (fun p : ClientRand 256 × ClientRand 256 ↦ p.2.2.1) :=
        measurable_fst.comp (measurable_snd.comp measurable_snd)
      have hS1 : Measurable (fun p : ClientRand 256 × ClientRand 256 ↦ p.2.2.2) :=
        measurable_snd.comp (measurable_snd.comp measurable_snd)
      refine measurable_hadamardInvRotate_comp W hr1 fun j ↦ ?_
      have hRprev : Measurable (fun p : ClientRand 256 × ClientRand 256 ↦
          hadamardRotate W p.2.1 (prev p.1) j) := by
        simp only [hadamardRotate_apply]
        exact measurable_const.mul (Finset.measurable_sum _ fun l _ ↦
          measurable_const.mul (((measurable_pi_apply l).comp hr1).mul
            (((PiLp.continuous_apply 2 (fun _ : Fin 256 ↦ ℝ) l).measurable.comp hmeas_prev).comp
              measurable_fst)))
      have hq := measurable_moduloQuantize_comp k ε hRprev
        (measurable_const : Measurable (fun _ : ClientRand 256 × ClientRand 256 ↦ (0 : ℝ))) hu1
      exact measurable_const.add (Measurable.ite
        ((measurableSet_mem_finset j).preimage hS1)
        (measurable_const.mul (hq.sub measurable_const)) measurable_const)
    let g : ClientRand 256 × ClientRand 256 → ℝ := fun p ↦ ‖out p.1 p.2‖ ^ 2
    have hg_meas : Measurable g := hmeas_out.norm.pow_const 2
    let M : ℝ := 256 * (Real.sqrt 256 * ((k : ℝ) * ε / 2) + 257)
    have hg_le : ∀ ω₀ ω₁ : ClientRand 256,
        (∀ j, ω₀.1 j = 1 ∨ ω₀.1 j = -1) → (∀ j, ω₁.1 j = 1 ∨ ω₁.1 j = -1) →
        g (ω₀, ω₁) ≤ M ^ 2 := by
      intro ω₀ ω₁ hr0 hr1
      have hprev_le : ‖prev ω₀‖ ≤ 257 := by
        have h1 := norm_subsampleRotatedVec_sub_le hW hr0 256 ω₀.2.2
          (0 : EuclideanSpace ℝ (Fin 256)) e0
        rw [zero_sub, norm_neg, norm_hadamardRotate hW hr0, show |(256 : ℝ)| = 256 by norm_num,
          show ‖e0‖ = 1 by simp [e0]] at h1
        have h2 : ‖prev ω₀‖ ≤ ‖prev ω₀ - e0‖ + ‖e0‖ := by
          simpa using norm_sub_le_norm_sub_add_norm_sub (prev ω₀) e0 0
        rw [show ‖e0‖ = 1 by simp [e0]] at h2
        linarith
      have hout_le : ‖out ω₀ ω₁‖ ≤ M := by
        have h1 := norm_subsampleRotatedVec_sub_le hW hr1 256 ω₁.2.2
          (WithLp.toLp 2 fun j ↦
            moduloQuantize k ε (hadamardRotate W ω₁.1 (prev ω₀) j) 0 ω₁.2.1) 0
        rw [sub_zero, hadamardRotate_zero, sub_zero, show |(256 : ℝ)| = 256 by norm_num] at h1
        have h2 := norm_moduloQuantizeVec_sub_le k ε ω₁.2.1 (hadamardRotate W ω₁.1 (prev ω₀)) 0
        simp only [PiLp.zero_apply] at h2
        rw [abs_of_pos hε_pos] at h2
        have h3 : ‖WithLp.toLp 2 (fun j ↦
            moduloQuantize k ε (hadamardRotate W ω₁.1 (prev ω₀) j) 0 ω₁.2.1)‖ ≤
            Real.sqrt 256 * ((k : ℝ) * ε / 2) + 257 := by
          have htri := norm_sub_le_norm_sub_add_norm_sub
            (WithLp.toLp 2 fun j ↦
              moduloQuantize k ε (hadamardRotate W ω₁.1 (prev ω₀) j) 0 ω₁.2.1)
            (hadamardRotate W ω₁.1 (prev ω₀)) 0
          rw [sub_zero, sub_zero, norm_hadamardRotate hW hr1] at htri
          have h2' : ‖(WithLp.toLp 2 fun j ↦
              moduloQuantize k ε (hadamardRotate W ω₁.1 (prev ω₀) j) 0 ω₁.2.1) -
              hadamardRotate W ω₁.1 (prev ω₀)‖ ≤ Real.sqrt 256 * ((k : ℝ) * ε / 2) := h2
          linarith
        exact h1.trans (mul_le_mul_of_nonneg_left h3 (by norm_num))
      exact pow_le_pow_left₀ (norm_nonneg _) hout_le 2
    have hg_int : Integrable g ((clientRandMeasure 256 s).prod (clientRandMeasure 256 s)) := by
      refine Integrable.of_bound hg_meas.aestronglyMeasurable (M ^ 2) ?_
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hsignC,
        Measure.quasiMeasurePreserving_snd.ae hsignC] with p hr0 hr1
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hg_le p.1 p.2 hr0 hr1
    have hae_indep :
        (fun ω : Fin n → ClientRand 256 ↦
          ‖(chainProIndepEstimator n 256 256 k le_rfl 256 Δs Δc W L).estimate 1 x₀ y₀ ω -
            x₀ 1‖ ^ 2) =ᵐ[wynerZivRandMeasure n 256 s]
        fun ω ↦ g (ω 0, ω 1) := by
      have hpi0 : ∀ᵐ ω ∂(wynerZivRandMeasure n 256 s),
          (∀ j, (ω 0).1 j = 1 ∨ (ω 0).1 j = -1) ∧ (ω 0).2.1 ∈ Set.Ico (0 : ℝ) 1 := by
        rw [wynerZivRandMeasure_def]
        exact (measurePreserving_eval (fun _ : Fin n ↦ clientRandMeasure 256 s)
          0).quasiMeasurePreserving.ae (hsignC.and huC)
      filter_upwards [hpi0] with ω ⟨hr0, hu0⟩
      dsimp [g]
      rw [chainProIndepEstimator_apply, hstep1 ω hr0 hu0, show x₀ 1 = 0 from rfl, sub_zero]
    have hpi_int :
        ∫ ω : Fin n → ClientRand 256, g (ω 0, ω 1) ∂(Measure.pi fun _ ↦ clientRandMeasure 256 s) =
        ∫ ω₀, ∫ ω₁, g (ω₀, ω₁) ∂(clientRandMeasure 256 s) ∂(clientRandMeasure 256 s) :=
      integral_pi_zero_one (n := 14) hg_int
    rw [integral_congr_ae hae_indep, wynerZivRandMeasure_def, hpi_int]
    have hae_ω₀ : ∀ᵐ ω₀ : ClientRand 256 ∂(clientRandMeasure 256 s),
        (35840 : ℝ) ≤ ∫ ω₁ : ClientRand 256, g (ω₀, ω₁) ∂(clientRandMeasure 256 s) := by
      filter_upwards [hsignC, hSC] with ω₀ hr0 hS0
      have hnorm_prev := hprev_norm_sq ω₀ hr0 hS0
      have hint_ω₁ : Integrable (fun ω₁ ↦ g (ω₀, ω₁)) (clientRandMeasure 256 s) := by
        refine Integrable.of_bound
          (hg_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable (M ^ 2) ?_
        filter_upwards [hsignC] with ω₁ hr1
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact hg_le ω₀ ω₁ hr0 hr1
      rw [clientRandMeasure_def] at hint_ω₁ ⊢
      rw [integral_prod _ hint_ω₁]
      have hae_r1 : ∀ᵐ rSign₁ : Fin 256 → ℝ ∂(rademacherSignMeasure 256),
          (35840 : ℝ) ≤ ∫ p : ℝ × Finset (Fin 256), g (ω₀, (rSign₁, p))
            ∂(unitIntervalMeasure.prod (uniformSubsetMeasure 256 s)) := by
        filter_upwards [ae_sign_rademacherSignMeasure 256] with rSign₁ hr1
        have hint_p : Integrable (fun p : ℝ × Finset (Fin 256) ↦ g (ω₀, (rSign₁, p)))
            (unitIntervalMeasure.prod (uniformSubsetMeasure 256 s)) := by
          refine Integrable.of_bound
            ((hg_meas.comp (measurable_const.prodMk
              (measurable_const.prodMk measurable_id))).aestronglyMeasurable) (M ^ 2)
            (ae_of_all _ fun p ↦ ?_)
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact hg_le ω₀ (rSign₁, p) hr0 hr1
        rw [integral_prod _ hint_p]
        have hpt_u1 : ∀ u₁ : ℝ, (35840 : ℝ) ≤
            ∫ S₁ : Finset (Fin 256), g (ω₀, (rSign₁, u₁, S₁))
              ∂(uniformSubsetMeasure 256 s) := by
          intro u₁
          rw [show s = 1 from rfl, integral_uniformSubsetMeasure_one]
          have hsum_ge : (35840 : ℝ) ≤ (256 : ℝ)⁻¹ * ∑ j₁ : Fin 256,
              65536 * ((4 / 5 : ℝ) * (hadamardRotate W rSign₁ (prev ω₀) j₁) ^ 2 -
                4 * (1 / 4 : ℝ) ^ 2) := by
            rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum,
              ← EuclideanSpace.real_norm_sq_eq, norm_hadamardRotate hW hr1, hnorm_prev]
            norm_num
          refine hsum_ge.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j₁ _ ↦ ?_)
            (by positivity))
          dsimp [g]
          rw [hout_norm_sq ω₀ rSign₁ u₁ j₁ hr1]
          refine mul_le_mul_of_nonneg_left (sq_ge_four_fifths_sub_four_sq ?_) (by norm_num)
          exact (abs_moduloQuantize_sub_h_le k hε_pos.le _ 0 u₁).trans h4ε_le
        have hconst1 : ∫ _ : ℝ, (35840 : ℝ) ∂unitIntervalMeasure = 35840 := by simp
        rw [← hconst1]
        exact integral_mono (integrable_const _) hint_p.integral_prod_left hpt_u1
      have hconst2 : ∫ _ : Fin 256 → ℝ, (35840 : ℝ) ∂(rademacherSignMeasure 256) = 35840 := by simp
      rw [← hconst2]
      exact integral_mono_ae (integrable_const _) hint_ω₁.integral_prod_left hae_r1
    have hconst3 : ∫ _ : ClientRand 256, (35840 : ℝ) ∂(clientRandMeasure 256 s) = 35840 := by simp
    rw [← hconst3]
    exact integral_mono_ae (integrable_const _) hg_int.integral_prod_left hae_ω₀
  exact ⟨hshared_ge, hindep_ge⟩

private theorem chainProShared_rescaled_16_256_zero_le (W : Matrix (Fin (2 ^ 8)) (Fin (2 ^ 8)) ℝ)
    (hW : W.IsHadamard) :
    let n : ℕ := 16
    let m : ℕ := 8
    let d : ℕ := 2 ^ m
    let s : ℕ := 1
    let k : ℕ := wynerZivK n
    let Δs : Fin n → ℝ := fun _ ↦ 1
    let Δc : Fin n → Fin n → ℝ := fun _ _ ↦ 0
    let L : ∀ i : Fin n, ClientChain n i := pairChains n (Fin.ne_of_val_ne (by norm_num))
    worstCaseMSE (clientRandMeasure d s) Δs Δc
      (chainProSharedEstimator n d d k le_rfl 256 Δs Δc W L) 0 ≤ ENNReal.ofReal 1536 := by
  intro n m d s k Δs Δc L
  refine worstCaseMSE_le
    (fun x y _ ↦ (measurable_chainProShared (k :=
      k) le_rfl W 256 Δs Δc L x y 0).aestronglyMeasurable)
    (fun x y hxy ↦ integrable_chainProShared_sub_sq (k := k) le_rfl (by norm_num : s ≤ d) hW 256
      Δs Δc L hxy 0)
    fun x y hxy ↦ ?_
  have hL0 : L 0 = ClientChain.singleton 0 := pairChains_zero (Fin.ne_of_val_ne (by norm_num))
  have hest_eq : ∀ ω : ClientRand d,
      (chainProSharedEstimator n d d k le_rfl 256 Δs Δc W L).estimate 0 x y ω =
        wynerZivVec s k (chainEpsParam k (chainSideParam n d (Δs 0))) W ω (x 0) (y 0) := by
    intro ω
    rw [chainProSharedEstimator_apply, hL0,
      show (256 : ℝ) = ((s : ℝ) / (d : ℝ))⁻¹ by norm_num [s, d],
      chainProVec_singleton]
    simp_rw [zeroPadVec_rfl, unpadVec_rfl]
  simp_rw [hest_eq]
  have hbound := (wynerZivVec_mse_and_bias_le (by norm_num : 2 ≤ n) (by norm_num : 1 ≤ s)
    (by norm_num : s ≤ d) hW zero_le_one (hxy.side_le 0)).2.1
  have hk_r : (k : ℝ) = 8 := by exact_mod_cast wynerZivK_16
  have htail_lt : wynerZivTailCoeff n < (13 / 10 : ℝ) ^ 2 := wynerZivTailCoeff_16_lt
  have hsqrt_lt : Real.sqrt (wynerZivTailCoeff n) < 13 / 10 := by
    have h := Real.sqrt_lt_sqrt (wynerZivTailCoeff_nonneg (by norm_num)) htail_lt
    rwa [Real.sqrt_sq (by norm_num)] at h
  have hlog_lt : 6 * Real.log (Real.sqrt n) / ((k : ℝ) - 2) ^ 2 < 1 / 4 := by
    change 6 * Real.log (Real.sqrt 16) / ((k : ℝ) - 2) ^ 2 < 1 / 4
    rw [log_sqrt_16_eq, hk_r]
    linarith [Real.log_two_lt_d9]
  have hcoeff : ((d : ℝ) / (s : ℝ)) * (6 * Real.log (Real.sqrt n) / ((k : ℝ) - 2) ^ 2 +
      wynerZivTailCoeff n + 1 + 2 * Real.sqrt (wynerZivTailCoeff n)) * (Δs 0) ^ 2 ≤ 1536 := by
    have hd_real : (d : ℝ) = 256 := by norm_num [d]
    have hs_real : (s : ℝ) = 1 := by norm_num [s]
    have hΔ0 : Δs 0 = 1 := rfl
    rw [hd_real, hs_real, hΔ0]
    linarith
  rw [chainEpsParam_def, chainSideParam_def, show Δs 0 = 1 from rfl]
  exact hbound.trans hcoeff

/-! ### Unscaled (`c = 1`) Single-Step Bias Lower Bound -/

private theorem integral_subsampleRotatedVec_one_zero {d s : ℕ} {W : Matrix (Fin d) (Fin d) ℝ}
    {rSign : Fin d → ℝ} (hs_pos : 1 ≤ s) (hsd : s ≤ d) (hW : W.IsHadamard)
    (hs : ∀ k, rSign k = 1 ∨ rSign k = -1) (y : EuclideanSpace ℝ (Fin d)) :
    ∫ S, subsampleRotatedVec W rSign 1 S 0 y ∂uniformSubsetMeasure d s =
      (1 - (s : ℝ) / (d : ℝ)) • y := by
  have hprobS : IsProbabilityMeasure (uniformSubsetMeasure d s) :=
    isProbabilityMeasure_uniformSubsetMeasure hsd
  have hd_pos : 0 < d := lt_of_lt_of_le hs_pos hsd
  set μ : ℝ := (s : ℝ) / (d : ℝ)
  have hμ_ne : μ ≠ 0 := by positivity
  have hpt : ∀ S : Finset (Fin d),
      subsampleRotatedVec W rSign 1 S 0 y =
        (1 - μ) • y + μ • subsampleRotatedVec W rSign μ⁻¹ S 0 y := by
    intro S
    rw [← hadamardInvRotate_hadamardRotate hW hs (subsampleRotatedVec W rSign 1 S 0 y),
      ← hadamardInvRotate_hadamardRotate hW hs ((1 - μ) • y +
        μ • subsampleRotatedVec W rSign μ⁻¹ S 0 y)]
    congr 1
    rw [hadamardRotate_add, hadamardRotate_smul, hadamardRotate_smul]
    ext j
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      hadamardRotate_subsampleRotatedVec hW hs]
    by_cases hj : j ∈ S
    · simp only [hj, ↓reduceIte]; field_simp [hμ_ne]; ring
    · simp only [hj, ↓reduceIte, add_zero]; ring
  simp_rw [hpt]
  have hint : Integrable (fun S ↦ μ • subsampleRotatedVec W rSign μ⁻¹ S 0 y)
      (uniformSubsetMeasure d s) := Integrable.of_finite
  have hinv0 : hadamardInvRotate W rSign 0 = 0 := by
    simpa using hadamardInvRotate_hadamardRotate hW hs 0
  rw [integral_add (integrable_const _) hint, integral_const, integral_smul,
    integral_subsampleRotatedVec hs_pos hsd hW hs 0 y, hinv0,
    smul_zero, add_zero, probReal_univ, one_smul]

private theorem unscaled_chainPro_bias_zero_ge {n d s : ℕ} (hn : 2 ≤ n) (hs_pos : 1 ≤ s)
    (hsd : s ≤ d) {W : Matrix (Fin d) (Fin d) ℝ} (hW : W.IsHadamard) (hd_pos : 0 < d)
    (L : ∀ i : Fin n, ClientChain n i)
    (hL0 : L ⟨0, by omega⟩ = ClientChain.singleton ⟨0, by omega⟩) :
    let k : ℕ := wynerZivK n
    let Δs : Fin n → ℝ := fun _ ↦ 1
    let Δc : Fin n → Fin n → ℝ := fun _ _ ↦ 0
    ENNReal.ofReal ((1 - (s : ℝ) / (d : ℝ)) ^ 2) ≤
      worstCaseSqBias (clientRandMeasure d s) Δs Δc
        (chainProSharedEstimator n d d k le_rfl 1 Δs Δc W L) ⟨0, by omega⟩ ∧
    ENNReal.ofReal ((1 - (s : ℝ) / (d : ℝ)) ^ 2) ≤
      worstCaseSqBias (wynerZivRandMeasure n d s) Δs Δc
        (chainProIndepEstimator n d d k le_rfl 1 Δs Δc W L) ⟨0, by omega⟩ := by
  intro k Δs Δc
  have hprobS : IsProbabilityMeasure (uniformSubsetMeasure d s) :=
    isProbabilityMeasure_uniformSubsetMeasure hsd
  have hprobC : IsProbabilityMeasure (clientRandMeasure d s) :=
    isProbabilityMeasure_clientRandMeasure hsd
  have hprobW : IsProbabilityMeasure (wynerZivRandMeasure n d s) :=
    isProbabilityMeasure_wynerZivRandMeasure n hsd
  let i0 : Fin n := ⟨0, by omega⟩
  let e0 : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd_pos⟩ 1
  let x₀ : Fin n → EuclideanSpace ℝ (Fin d) := 0
  let y₀ : Fin n → EuclideanSpace ℝ (Fin d) := fun _ ↦ e0
  have hvalid₀ : ValidDistances x₀ y₀ Δs Δc := by
    rw [validDistances_iff]
    refine ⟨fun _ ↦ zero_le_one, fun _ _ ↦ le_rfl, fun _ _ ↦ rfl, fun i ↦ ?_, fun _ _ ↦ ?_⟩
    · simp [x₀, y₀, e0, Δs]
    · simp [x₀, Δc]
  have hpt : ∀ (ω : Fin n → ClientRand d),
      (∀ j, (ω i0).1 j = 1 ∨ (ω i0).1 j = -1) →
      (ω i0).2.1 ∈ Set.Ico (0 : ℝ) 1 →
      unpadVec (chainProVec k W 1 (fun a ↦ chainSideParam n d (Δs a))
        (fun a b ↦ chainEdgeParam n d (Δc a b))
        (fun a ↦ zeroPadVec le_rfl (x₀ a)) (fun a ↦ zeroPadVec le_rfl (y₀ a)) ω (L i0)) =
      subsampleRotatedVec W (ω i0).1 1 (ω i0).2.2 0 e0 := by
    intro ω hr0 hu0
    simp_rw [zeroPadVec_rfl, unpadVec_rfl]
    rw [chainProVec_def, hL0, ClientChain.singleton_nodes, List.reverse_singleton]
    have hk4 : 4 ≤ k := le_trans (by norm_num) (eight_le_wynerZivK hn)
    exact chainProRev_singleton_e0_eq hn hd_pos k hk4 hW 1
      (fun a ↦ chainSideParam n d (Δs a)) (fun a b ↦ chainEdgeParam n d (Δc a b))
      rfl x₀ y₀ rfl rfl ω hr0 hu0
  have hmeas_sub : Measurable (fun ω : ClientRand d ↦ subsampleRotatedVec W ω.1 1 ω.2.2 0 e0) := by
    simp only [subsampleRotatedVec_def]
    have hfst : Measurable (Prod.fst : ClientRand d → Fin d → ℝ) := measurable_fst
    have hsnd : Measurable (Prod.snd : ClientRand d → ℝ × Finset (Fin d)) := measurable_snd
    refine measurable_hadamardInvRotate_comp W hfst fun j ↦ ?_
    have hRy := measurable_hadamardRotate_coord_of W hfst e0 j
    exact hRy.add (Measurable.ite
      ((measurableSet_mem_finset j).preimage (measurable_snd.comp hsnd))
      (measurable_const.mul (measurable_const.sub hRy)) measurable_const)
  have hsub_le : ∀ (rSign : Fin d → ℝ) (S : Finset (Fin d)),
      (∀ j, rSign j = 1 ∨ rSign j = -1) →
      ‖subsampleRotatedVec W rSign 1 S 0 e0‖ ≤ 2 := fun rSign S hr ↦ by
    calc ‖subsampleRotatedVec W rSign 1 S 0 e0‖
        ≤ ‖subsampleRotatedVec W rSign 1 S 0 e0 - e0‖ + ‖e0‖ := by
            simpa using norm_sub_le_norm_sub_add_norm_sub _ e0 0
      _ ≤ |1| * ‖(0 : EuclideanSpace ℝ (Fin d)) - hadamardRotate W rSign e0‖ + ‖e0‖ :=
            add_le_add (norm_subsampleRotatedVec_sub_le hW hr 1 S 0 e0) le_rfl
      _ = 2 := by
            rw [zero_sub, norm_neg, norm_hadamardRotate hW hr, abs_one]; simp [e0]; norm_num
  have hint_sub : Integrable (fun ω : ClientRand d ↦ subsampleRotatedVec W ω.1 1 ω.2.2 0 e0)
      (clientRandMeasure d s) := by
    refine Integrable.of_bound hmeas_sub.aestronglyMeasurable 2 ?_
    rw [clientRandMeasure_def]
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_sign_rademacherSignMeasure d)]
      with ω hω
    exact hsub_le ω.1 ω.2.2 hω
  have hsub_int : (∫ ω : ClientRand d, subsampleRotatedVec W ω.1 1 ω.2.2 0 e0
      ∂(clientRandMeasure d s)) = (1 - (s : ℝ) / (d : ℝ)) • e0 := by
    rw [clientRandMeasure_def] at hint_sub ⊢
    rw [integral_prod _ hint_sub]
    have hae_r : ∀ᵐ rSign : Fin d → ℝ ∂rademacherSignMeasure d,
        (∫ p : ℝ × Finset (Fin d), subsampleRotatedVec W rSign 1 p.2 0 e0
          ∂(unitIntervalMeasure.prod (uniformSubsetMeasure d s))) =
        (1 - (s : ℝ) / (d : ℝ)) • e0 := by
      filter_upwards [ae_sign_rademacherSignMeasure d] with rSign hrSign
      have hmeas_r : Measurable (fun p : ℝ × Finset (Fin d) ↦
          subsampleRotatedVec W rSign 1 p.2 0 e0) :=
        Measurable.comp
          (measurable_of_countable fun S : Finset (Fin d) ↦
            subsampleRotatedVec W rSign 1 S 0 e0)
          (measurable_snd : Measurable (Prod.snd : ℝ × Finset (Fin d) → Finset (Fin d)))
      have hint_r : Integrable (fun p : ℝ × Finset (Fin d) ↦
          subsampleRotatedVec W rSign 1 p.2 0 e0)
          (unitIntervalMeasure.prod (uniformSubsetMeasure d s)) :=
        Integrable.of_bound hmeas_r.aestronglyMeasurable 2
          (Filter.Eventually.of_forall fun p ↦ hsub_le rSign p.2 hrSign)
      rw [integral_prod _ hint_r]; dsimp only
      rw [integral_const, probReal_univ, one_smul]
      exact integral_subsampleRotatedVec_one_zero hs_pos hsd hW hrSign e0
    rw [integral_congr_ae hae_r, integral_const, probReal_univ, one_smul]
  have hsignC : ∀ᵐ ω : ClientRand d ∂(clientRandMeasure d s), ∀ j, ω.1 j = 1 ∨ ω.1 j = -1 := by
    rw [clientRandMeasure_def]
    exact Measure.quasiMeasurePreserving_fst.ae (ae_sign_rademacherSignMeasure d)
  have huC : ∀ᵐ ω : ClientRand d ∂(clientRandMeasure d s), ω.2.1 ∈ Set.Ico (0 : ℝ) 1 := by
    rw [clientRandMeasure_def]
    exact Measure.quasiMeasurePreserving_snd.ae
      (Measure.quasiMeasurePreserving_fst.ae ae_unitIntervalMeasure_mem)
  refine ⟨?_, ?_⟩
  · have hae : (fun ω : ClientRand d ↦
        (chainProSharedEstimator n d d k le_rfl 1 Δs Δc W L).estimate i0 x₀ y₀ ω) =ᵐ[
        clientRandMeasure d s]
        fun ω : ClientRand d ↦ subsampleRotatedVec W ω.1 1 ω.2.2 0 e0 := by
      filter_upwards [hsignC, huC] with ω hω hu
      rw [chainProSharedEstimator_apply]; exact hpt (fun _ ↦ ω) hω hu
    have hint_est : Integrable
        ((chainProSharedEstimator n d d k le_rfl 1 Δs Δc W L).estimate i0 x₀ y₀)
        (clientRandMeasure d s) := hint_sub.congr hae.symm
    have hle := norm_sq_bias_le_worstCaseSqBias hvalid₀ hint_est
    rw [integral_congr_ae hae, hsub_int] at hle
    simpa [x₀, e0, norm_smul, Real.norm_eq_abs, sq_abs] using hle
  · have hpi : ∀ᵐ ω : Fin n → ClientRand d ∂(wynerZivRandMeasure n d s),
        (∀ j, (ω i0).1 j = 1 ∨ (ω i0).1 j = -1) ∧ (ω i0).2.1 ∈ Set.Ico (0 : ℝ) 1 := by
      rw [wynerZivRandMeasure_def]
      exact (measurePreserving_eval (fun _ : Fin n ↦ clientRandMeasure d s)
        i0).quasiMeasurePreserving.ae (hsignC.and huC)
    have hae : (fun ω : Fin n → ClientRand d ↦
        (chainProIndepEstimator n d d k le_rfl 1 Δs Δc W L).estimate i0 x₀ y₀ ω) =ᵐ[
        wynerZivRandMeasure n d s]
        fun ω : Fin n → ClientRand d ↦ subsampleRotatedVec W (ω i0).1 1 (ω i0).2.2 0 e0 := by
      filter_upwards [hpi] with ω ⟨hω, hu⟩
      rw [chainProIndepEstimator_apply]; exact hpt ω hω hu
    have hmp := measurePreserving_eval (fun _ : Fin n ↦ clientRandMeasure d s) i0
    have hint_subW : Integrable
        (fun ω : Fin n → ClientRand d ↦ subsampleRotatedVec W (ω i0).1 1 (ω i0).2.2 0 e0)
        (wynerZivRandMeasure n d s) := by
      rw [wynerZivRandMeasure_def]
      exact hmp.integrable_comp_of_integrable hint_sub
    have hint_est : Integrable
        ((chainProIndepEstimator n d d k le_rfl 1 Δs Δc W L).estimate i0 x₀ y₀)
        (wynerZivRandMeasure n d s) := hint_subW.congr hae.symm
    have hmap := hmp.map_eq
    have heval_int :
        (∫ ω : Fin n → ClientRand d, subsampleRotatedVec W (ω i0).1 1 (ω i0).2.2 0 e0
          ∂(Measure.pi fun _ : Fin n ↦ clientRandMeasure d s)) =
        ∫ ω₀ : ClientRand d, subsampleRotatedVec W ω₀.1 1 ω₀.2.2 0 e0
          ∂(clientRandMeasure d s) := by
      conv_rhs => rw [← hmap]
      rw [integral_map (measurable_pi_apply i0).aemeasurable
        (by rw [hmap]; exact hmeas_sub.aestronglyMeasurable)]
    have hint_eq : (∫ ω : Fin n → ClientRand d,
        (chainProIndepEstimator n d d k le_rfl 1 Δs Δc W L).estimate i0 x₀ y₀ ω
          ∂wynerZivRandMeasure n d s) = ((1 : ℝ) - (s : ℝ) / (d : ℝ)) • e0 := by
      rw [integral_congr_ae hae, wynerZivRandMeasure_def, heval_int, hsub_int]
    have hle := norm_sq_bias_le_worstCaseSqBias hvalid₀ hint_est
    rw [hint_eq] at hle
    simpa [x₀, e0, norm_smul, Real.norm_eq_abs, sq_abs] using hle

/-! ### Main Refutations of Lemma 3, Lemma 1, and Corollary 1 -/

private theorem chainMR_rescaled_16_256_le {d : ℕ} (hd : d = 256)
    (W : Matrix (Fin d) (Fin d) ℝ) (hW : W.IsHadamard) :
    let n : ℕ := 16
    let k : ℕ := wynerZivK n
    let Δs : Fin n → ℝ := fun _ ↦ 1
    let Δc : Fin n → Fin n → ℝ := fun _ _ ↦ 0
    let L : ∀ i : Fin n, ClientChain n i := pairChains n (Fin.ne_of_val_ne (by norm_num))
    let P_MR : Measure ((Fin d → ℝ) × ℝ) := (rademacherSignMeasure d).prod unitIntervalMeasure
    worstCaseMSE P_MR Δs Δc (chainMREstimator n d d k le_rfl Δs Δc W L) 1 ≤ ENNReal.ofReal 100 := by
  intro n k Δs Δc L P_MR
  subst hd
  have hL1 : (L 1).nodes.reverse = [1, 0] := by
    dsimp only [L]
    rw [pairChains_one (Fin.ne_of_val_ne (by norm_num)) (by norm_num), ClientChain.pair_nodes]
    rfl
  have hest : ∀ (x y : Fin n → EuclideanSpace ℝ (Fin 256)),
      (chainMREstimator n 256 256 k le_rfl Δs Δc W L).estimate 1 x y =
        fun p : (Fin 256 → ℝ) × ℝ ↦
          chainMRRev k W (fun a ↦ chainSideParam n 256 (Δs a))
            (fun a b ↦ chainEdgeParam n 256 (Δc a b)) x y p.1 p.2 [1, 0] := fun x y ↦ by
    funext p
    rw [chainMREstimator_apply, chainMRVec_def, hL1]
    simp_rw [zeroPadVec_rfl, unpadVec_rfl]
  refine worstCaseMSE_le
    (fun x y _ ↦ by
      rw [hest x y]
      exact (measurable_chainMRRev (k := k) W (fun a ↦ chainSideParam n 256 (Δs a))
        (fun a b ↦ chainEdgeParam n 256 (Δc a b)) x y [1, 0]).aestronglyMeasurable)
    (fun x y _ ↦ by
      rw [hest x y]
      exact (integrable_chainMRRev_err (k := k) hW (fun a ↦ chainSideParam n 256 (Δs a))
        (fun a b ↦ chainEdgeParam n 256 (Δc a b)) x y [1, 0] 1).2.1)
    fun x y hxy ↦ ?_
  have hk_eq : k = 8 := wynerZivK_16
  have hk4 : 4 ≤ k := by omega
  have hbase := (chainMR_alpha_beta_base (k := k) (by norm_num : 1 ≤ n)
    (by norm_num : 1 ≤ 256) hk4 hW hxy (0 : Fin n)).1
  have hstep := (chainMR_alpha_beta_step (k := k) (by norm_num : 1 ≤ n)
    (by norm_num : 1 ≤ 256) hk4 hW hxy (1 : Fin n) (0 : Fin n) []).1
  rw [hest x y]
  have hk_r : (k : ℝ) = 8 := by exact_mod_cast hk_eq
  have hlog_lt : Real.log (Real.sqrt n) < 2 * (0.694 : ℝ) := by
    change Real.log (Real.sqrt 16) < 2 * (0.694 : ℝ)
    rw [log_sqrt_16_eq]; linarith [Real.log_two_lt_d9]
  have hA : revChainWeight (fun a ↦ (Δs a) ^ 2) (fun a b ↦ (Δc a b) ^ 2) [1, 0] = 1 := by
    simp [revChainWeight_cons_cons, revChainWeight_singleton, Δs, Δc]
  have hc : chainCoeffC ([1, 0] : List (Fin n)).length n < 848 := chainCoeffC_two_16_lt
  have hbase_lt : 24 * (Δs 0) ^ 2 * Real.log (Real.sqrt n) / ((k : ℝ) - 2) ^ 2 +
      154 * (Δs 0) ^ 2 / (n : ℝ) ≤ 11 := by
    have hΔ0 : Δs 0 = 1 := rfl
    have hn_r : (n : ℝ) = 16 := by norm_num [n]
    rw [hΔ0, hk_r, hn_r]
    linarith
  have hstep_lt : 24 * (([1, 0] : List (Fin n)).length : ℝ) *
      revChainWeight (fun a ↦ (Δs a) ^ 2) (fun a b ↦ (Δc a b) ^ 2) [1, 0] *
        Real.log (Real.sqrt n) / ((k : ℝ) - 2) ^ 2 +
      chainCoeffC ([1, 0] : List (Fin n)).length n *
        (revChainWeight (fun a ↦ (Δs a) ^ 2) (fun a b ↦ (Δc a b) ^ 2) [1, 0] +
          (Δc 0 1) ^ 2) / (n : ℝ) ≤ 60 := by
    have hlen_nat : ([1, 0] : List (Fin n)).length = 2 := rfl
    have hΔ01 : Δc 0 1 = 0 := rfl
    have hn_r : (n : ℝ) = 16 := by norm_num [n]
    rw [hlen_nat] at hc ⊢
    rw [hA, hΔ01, hk_r, hn_r]
    norm_num at *
    linarith
  dsimp only [P_MR]
  linarith

/-- Refutation of Lemma 3 (`\label{lossyq}`, `final.tex:626-633`) under rescaled `c = μ⁻¹`
(`final.tex:639`): at `n = 16`, `d = 256`, `s = 1`, `μ = 1 / 256`, `k = wynerZivK 16 = 8`,
`Δs = 1`, `Δc = 0`, `L = pairChains 16 _`, we have `α_1(Q_{M,R})/μ + Δ_1^2/μ ≤ 25856`, whereas
`α_1(Q_Pro) ≥ 14745600` for shared randomness and `α_1(Q_Pro) ≥ 35840` for independent
randomness. -/
theorem lemma3_refutation_chainPro_rescaled :
    let n : ℕ := 16
    let d : ℕ := 2 ^ 8
    let s : ℕ := 1
    let μ : ℝ := (s : ℝ) / (d : ℝ)
    let W : Matrix (Fin d) (Fin d) ℝ := sylvesterHadamard 8
    let Δs : Fin n → ℝ := fun _ ↦ 1
    let Δc : Fin n → Fin n → ℝ := fun _ _ ↦ 0
    let L : ∀ i : Fin n, ClientChain n i := pairChains n (Fin.ne_of_val_ne (by norm_num))
    let P_MR : Measure ((Fin d → ℝ) × ℝ) := (rademacherSignMeasure d).prod unitIntervalMeasure
    (∀ i, 0 < Δs i) ∧ (1 ≤ s ∧ s ≤ d) ∧
      worstCaseMSE P_MR Δs Δc (chainMREstimator n d d (wynerZivK n) le_rfl Δs Δc W L) 1 /
          ENNReal.ofReal μ + ENNReal.ofReal ((Δs 1) ^ 2 / μ) <
        worstCaseMSE (clientRandMeasure d s) Δs Δc
          (chainProSharedEstimator n d d (wynerZivK n) le_rfl μ⁻¹ Δs Δc W L) 1 ∧
      worstCaseMSE P_MR Δs Δc (chainMREstimator n d d (wynerZivK n) le_rfl Δs Δc W L) 1 /
          ENNReal.ofReal μ + ENNReal.ofReal ((Δs 1) ^ 2 / μ) <
        worstCaseMSE (wynerZivRandMeasure n d s) Δs Δc
          (chainProIndepEstimator n d d (wynerZivK n) le_rfl μ⁻¹ Δs Δc W L) 1 := by
  intro n d s μ W Δs Δc L P_MR
  have hW : W.IsHadamard := isHadamard_sylvesterHadamard 8
  have hMR_lt :
      worstCaseMSE P_MR Δs Δc (chainMREstimator n d d (wynerZivK n) le_rfl Δs Δc W L) 1 ≤
        ENNReal.ofReal 100 :=
    chainMR_rescaled_16_256_le rfl W hW
  have hμ_eq : μ = 1 / 256 := by norm_num [μ, s, d]
  have hμ_inv : μ⁻¹ = 256 := by rw [hμ_eq]; norm_num
  have hlow := chainPro_rescaled_16_256_lower rfl W hW
  have hlow1 : ENNReal.ofReal 14745600 ≤ worstCaseMSE (clientRandMeasure d s) Δs Δc
      (chainProSharedEstimator n d d (wynerZivK n) le_rfl 256 Δs Δc W L) 1 := hlow.1
  have hlow2 : ENNReal.ofReal 35840 ≤ worstCaseMSE (wynerZivRandMeasure n d s) Δs Δc
      (chainProIndepEstimator n d d (wynerZivK n) le_rfl 256 Δs Δc W L) 1 := hlow.2
  rw [hμ_inv]
  have hupper :
      worstCaseMSE P_MR Δs Δc (chainMREstimator n d d (wynerZivK n) le_rfl Δs Δc W L) 1 /
        ENNReal.ofReal μ + ENNReal.ofReal ((Δs 1) ^ 2 / μ) ≤ ENNReal.ofReal 25856 := by
    calc _ ≤ ENNReal.ofReal 100 / ENNReal.ofReal (1 / 256) +
            ENNReal.ofReal ((1 : ℝ) ^ 2 / (1 / 256)) := by
          rw [hμ_eq, show (Δs 1 : ℝ) = 1 from rfl]
          exact add_le_add (ENNReal.div_le_div_right hMR_lt _) le_rfl
      _ = ENNReal.ofReal 25856 := by
          rw [← ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 1 / 256),
            ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
          congr 1; norm_num
  exact ⟨fun _ ↦ zero_lt_one, ⟨le_rfl, by norm_num⟩,
    lt_of_le_of_lt hupper (lt_of_lt_of_le
      ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)) hlow1),
    lt_of_le_of_lt hupper (lt_of_lt_of_le
      ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)) hlow2)⟩

/-- Refutation of Lemma 1 (`\label{main1}`, `final.tex:458-480`) at `t = 2` under rescaled
`c = μ⁻¹` at `n = 16`, `d = 256`, `s = 1`, `Δs = 1`, `Δc = 0`, `L = pairChains 16 _`: the claimed
recursive upper bound is `< 1200000`, whereas `α_1(Q_Pro) ≥ 14745600`. -/
theorem lemma1_refutation_chainPro_rescaled :
    let n : ℕ := 16
    let m : ℕ := 8
    let d : ℕ := 2 ^ m
    let s : ℕ := 1
    let μ : ℝ := (s : ℝ) / (d : ℝ)
    let k : ℕ := wynerZivK n
    let W : Matrix (Fin d) (Fin d) ℝ := sylvesterHadamard m
    let Δs : Fin n → ℝ := fun _ ↦ 1
    let Δc : Fin n → Fin n → ℝ := fun _ _ ↦ 0
    let L : ∀ i : Fin n, ClientChain n i := pairChains n (Fin.ne_of_val_ne (by norm_num))
    let A₂ : ℝ := (Δs 0) ^ 2 + (Δc 0 1) ^ 2
    (∀ i, 0 < Δs i) ∧ (1 ≤ s ∧ s ≤ d) ∧
      ENNReal.ofReal (24 * 2 * A₂ * Real.log (Real.sqrt n) / (μ * ((k : ℝ) - 2) ^ 2) +
          chainCoeffC 2 n * (A₂ + (Δc 0 1) ^ 2) / (μ * n)) +
          (3 * worstCaseMSE (clientRandMeasure d s) Δs Δc
            (chainProSharedEstimator n d d k le_rfl μ⁻¹ Δs Δc W L) 0 +
            ENNReal.ofReal ((Δs 1) ^ 2)) / ENNReal.ofReal μ <
        worstCaseMSE (clientRandMeasure d s) Δs Δc
          (chainProSharedEstimator n d d k le_rfl μ⁻¹ Δs Δc W L) 1 := by
  intro n m d s μ k W Δs Δc L A₂
  have hW : W.IsHadamard := isHadamard_sylvesterHadamard m
  have hk_r : (k : ℝ) = 8 := by exact_mod_cast wynerZivK_16
  have hμ_eq : μ = 1 / 256 := by norm_num [μ, s, d]
  have hμ_inv : μ⁻¹ = 256 := by rw [hμ_eq]; norm_num
  have hlow := (chainPro_rescaled_16_256_lower rfl W hW).1
  have hlow1 : ENNReal.ofReal 14745600 ≤ worstCaseMSE (clientRandMeasure d s) Δs Δc
      (chainProSharedEstimator n d d k le_rfl 256 Δs Δc W L) 1 := hlow
  have hzero : worstCaseMSE (clientRandMeasure d s) Δs Δc
      (chainProSharedEstimator n d d k le_rfl 256 Δs Δc W L) 0 ≤ ENNReal.ofReal 1536 :=
    chainProShared_rescaled_16_256_zero_le W hW
  rw [hμ_inv]
  have hterm1 : 24 * 2 * A₂ * Real.log (Real.sqrt n) / (μ * ((k : ℝ) - 2) ^ 2) ≤ 500 := by
    have hA : A₂ = 1 := by norm_num [A₂, Δs, Δc]
    have hlog' : Real.log (Real.sqrt n) = 2 * Real.log 2 := log_sqrt_16_eq
    rw [hA, hμ_eq, hk_r, hlog',
      show 24 * 2 * 1 * (2 * Real.log 2) / (1 / 256 * ((8 : ℝ) - 2) ^ 2) =
        (2048 / 3 : ℝ) * Real.log 2 by ring]
    linarith [Real.log_two_lt_d9]
  have hterm2 : chainCoeffC 2 n * (A₂ + (Δc 0 1) ^ 2) / (μ * n) ≤ 16 * 848 := by
    have hA : A₂ + (Δc 0 1) ^ 2 = 1 := by norm_num [A₂, Δs, Δc]
    have hn_r : (n : ℝ) = 16 := by norm_num [n]
    rw [hA, hμ_eq, hn_r,
      show chainCoeffC 2 n * 1 / (1 / 256 * 16) = 16 * chainCoeffC 2 n by ring]
    linarith [chainCoeffC_two_16_lt]
  have hterm12 : ENNReal.ofReal
      (24 * 2 * A₂ * Real.log (Real.sqrt n) / (μ * ((k : ℝ) - 2) ^ 2) +
        chainCoeffC 2 n * (A₂ + (Δc 0 1) ^ 2) / (μ * n)) ≤ ENNReal.ofReal 14100 :=
    ENNReal.ofReal_le_ofReal (by linarith)
  have hterm3 : (3 * worstCaseMSE (clientRandMeasure d s) Δs Δc
      (chainProSharedEstimator n d d k le_rfl 256 Δs Δc W L) 0 +
        ENNReal.ofReal ((Δs 1) ^ 2)) / ENNReal.ofReal μ ≤
      ENNReal.ofReal (256 * (3 * 1536 + 1)) := by
    calc _ ≤ (3 * ENNReal.ofReal 1536 + ENNReal.ofReal ((1 : ℝ) ^ 2)) /
            ENNReal.ofReal (1 / 256) := by
          rw [hμ_eq, show (Δs 1 : ℝ) = 1 from rfl]
          exact ENNReal.div_le_div_right (add_le_add (by gcongr) le_rfl) _
      _ = ENNReal.ofReal (256 * (3 * 1536 + 1)) := by
          rw [show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num,
            ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by norm_num),
            ← ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 1 / 256)]
          congr 1; norm_num
  have hupper : ENNReal.ofReal
      (24 * 2 * A₂ * Real.log (Real.sqrt n) / (μ * ((k : ℝ) - 2) ^ 2) +
        chainCoeffC 2 n * (A₂ + (Δc 0 1) ^ 2) / (μ * n)) +
      (3 * worstCaseMSE (clientRandMeasure d s) Δs Δc
        (chainProSharedEstimator n d d k le_rfl 256 Δs Δc W L) 0 +
        ENNReal.ofReal ((Δs 1) ^ 2)) / ENNReal.ofReal μ ≤
      ENNReal.ofReal 1200000 := by
    calc _ ≤ ENNReal.ofReal 14100 + ENNReal.ofReal (256 * (3 * 1536 + 1)) :=
          add_le_add hterm12 hterm3
      _ = ENNReal.ofReal (14100 + 256 * (3 * 1536 + 1)) :=
          (ENNReal.ofReal_add (by norm_num) (by norm_num)).symm
      _ ≤ ENNReal.ofReal 1200000 := ENNReal.ofReal_le_ofReal (by norm_num)
  exact ⟨fun _ ↦ zero_lt_one, ⟨le_rfl, by norm_num⟩,
    lt_of_le_of_lt hupper (lt_of_lt_of_le
      ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)) hlow1)⟩

/-- Refutation of Lemma 1 (`\label{main1}`, `final.tex:477`) at `t = 1` under unscaled `c = 1`
at `n = 200`, `d = 256`, `s = 1`, `Δs = 1`, `Δc = 0`: `154 * Δ_0^2 / n = 154 / 200 = 0.77`,
whereas `β_0(Q_Pro) ≥ (1 - 1 / 256)^2 = 65025 / 65536 > 0.99` for both shared and independent
randomness. -/
theorem lemma1_refutation_chainPro_unscaled :
    let n : ℕ := 200
    let d : ℕ := 256
    let s : ℕ := 1
    let W : Matrix (Fin d) (Fin d) ℝ := sylvesterHadamard 8
    let Δs : Fin n → ℝ := fun _ ↦ 1
    let Δc : Fin n → Fin n → ℝ := fun _ _ ↦ 0
    let L : ∀ i : Fin n, ClientChain n i := pairChains n (Fin.ne_of_val_ne (by norm_num))
    (∀ i, 0 < Δs i) ∧ (1 ≤ s ∧ s ≤ d) ∧
      ENNReal.ofReal (154 * (Δs 0) ^ 2 / (n : ℝ)) <
        worstCaseSqBias (clientRandMeasure d s) Δs Δc
          (chainProSharedEstimator n d d (wynerZivK n) le_rfl 1 Δs Δc W L) 0 ∧
      ENNReal.ofReal (154 * (Δs 0) ^ 2 / (n : ℝ)) <
        worstCaseSqBias (wynerZivRandMeasure n d s) Δs Δc
          (chainProIndepEstimator n d d (wynerZivK n) le_rfl 1 Δs Δc W L) 0 := by
  intro n d s W Δs Δc L
  have hW : W.IsHadamard := isHadamard_sylvesterHadamard 8
  have hbias := unscaled_chainPro_bias_zero_ge (by norm_num : 2 ≤ n) (by norm_num : 1 ≤ s)
    (by norm_num : s ≤ d) hW (by norm_num : 0 < d) L
    (pairChains_zero (Fin.ne_of_val_ne (by norm_num)))
  dsimp only at hbias
  have hlt : ENNReal.ofReal (154 * (Δs 0) ^ 2 / (n : ℝ)) <
      ENNReal.ofReal ((1 - (s : ℝ) / (d : ℝ)) ^ 2) :=
    (ENNReal.ofReal_lt_ofReal_iff (by norm_num [d, s])).mpr (by norm_num [n, d, s, Δs])
  refine ⟨fun _ ↦ zero_lt_one, ⟨le_rfl, by norm_num⟩, lt_of_lt_of_le hlt hbias.1,
    lt_of_lt_of_le hlt hbias.2⟩

/-- Refutation of Corollary 1 (`\label{simple}`, `final.tex:491-503`) under rescaled `c = μ⁻¹`
at `n = 16`, `d = 256`, `s = 1`, `Δs = 1`, `Δc = 0`, `L = pairChains 16 _`: the claimed MSE upper
bound is `≤ 25000`, whereas `α_1(Q_Pro) ≥ 14745600` for shared randomness and `α_1(Q_Pro) ≥ 35840`
for independent randomness. -/
theorem corollary1_refutation_chainPro_rescaled :
    let d : ℕ := 256
    let μ : ℝ := 1 / 256
    let W : Matrix (Fin d) (Fin d) ℝ := sylvesterHadamard 8
    let Δs : Fin 16 → ℝ := fun _ ↦ 1
    let Δc : Fin 16 → Fin 16 → ℝ := fun _ _ ↦ 0
    let L : ∀ i : Fin 16, ClientChain 16 i := pairChains 16 (Fin.ne_of_val_ne (by norm_num))
    let D : ℝ := chainDistSq 16 Δs Δc (L 1)
    (∀ i, 0 < Δs i) ∧ (1 ≤ 1 ∧ 1 ≤ d) ∧
      ENNReal.ofReal (24 * D * Real.log (Real.sqrt 16) / (μ * ((wynerZivK 16 : ℝ) - 2) ^ 2) +
          154 * D / (μ * 16) + (Δs 1) ^ 2 / μ) <
        worstCaseMSE (clientRandMeasure d 1) Δs Δc
          (chainProSharedEstimator 16 d d (wynerZivK 16) le_rfl μ⁻¹ Δs Δc W L) 1 ∧
      ENNReal.ofReal (24 * D * Real.log (Real.sqrt 16) / (μ * ((wynerZivK 16 : ℝ) - 2) ^ 2) +
          154 * D / (μ * 16) + (Δs 1) ^ 2 / μ) <
        worstCaseMSE (wynerZivRandMeasure 16 d 1) Δs Δc
          (chainProIndepEstimator 16 d d (wynerZivK 16) le_rfl μ⁻¹ Δs Δc W L) 1 := by
  intro d μ W Δs Δc L D
  have hW : W.IsHadamard := isHadamard_sylvesterHadamard 8
  have hk_r : (wynerZivK 16 : ℝ) = 8 := by exact_mod_cast wynerZivK_16
  have hμ_inv : μ⁻¹ = 256 := by norm_num [μ]
  have hD_lt : D < 9 := chainDistSq_16_pair_lt
  have hD_nn : 0 ≤ D := by
    dsimp [D, L]
    rw [pairChains_one (Fin.ne_of_val_ne (by norm_num)) (by norm_num), chainDistSq_pair]
    exact add_nonneg (le_max_of_le_left (by norm_num)) (by norm_num)
  have hlog_lt : Real.log (Real.sqrt 16) < 2 * (0.694 : ℝ) := by
    rw [log_sqrt_16_eq]; linarith [Real.log_two_lt_d9]
  have hlog_nn : 0 ≤ Real.log (Real.sqrt 16) := Real.log_nonneg (by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num))
  have hlow := chainPro_rescaled_16_256_lower rfl W hW
  have hlow1 : ENNReal.ofReal 14745600 ≤ worstCaseMSE (clientRandMeasure d 1) Δs Δc
      (chainProSharedEstimator 16 d d (wynerZivK 16) le_rfl 256 Δs Δc W L) 1 := hlow.1
  have hlow2 : ENNReal.ofReal 35840 ≤ worstCaseMSE (wynerZivRandMeasure 16 d 1) Δs Δc
      (chainProIndepEstimator 16 d d (wynerZivK 16) le_rfl 256 Δs Δc W L) 1 := hlow.2
  rw [hμ_inv]
  have hrhs : 24 * D * Real.log (Real.sqrt 16) / (μ * ((wynerZivK 16 : ℝ) - 2) ^ 2) +
      154 * D / (μ * 16) + (Δs 1) ^ 2 / μ ≤ 25000 := by
    have h1 : 24 * D * Real.log (Real.sqrt 16) ≤ 24 * 9 * (2 * 0.694) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hD_lt.le (by norm_num)) hlog_lt.le hlog_nn
        (by positivity)
    rw [show μ = 1 / 256 from rfl, hk_r, show (Δs 1 : ℝ) = 1 from rfl,
      show 24 * D * Real.log (Real.sqrt 16) / (1 / 256 * ((8 : ℝ) - 2) ^ 2) +
        154 * D / (1 / 256 * 16) + 1 ^ 2 / (1 / 256) =
        (64 / 9 : ℝ) * (24 * D * Real.log (Real.sqrt 16)) + 2464 * D + 256 by ring]
    linarith
  have hrhs_enn : ENNReal.ofReal
      (24 * D * Real.log (Real.sqrt 16) / (μ * ((wynerZivK 16 : ℝ) - 2) ^ 2) +
        154 * D / (μ * 16) + (Δs 1) ^ 2 / μ) ≤ ENNReal.ofReal 25000 :=
    ENNReal.ofReal_le_ofReal hrhs
  exact ⟨fun _ ↦ zero_lt_one, ⟨le_rfl, by norm_num⟩,
    lt_of_le_of_lt hrhs_enn (lt_of_lt_of_le
      ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)) hlow1),
    lt_of_le_of_lt hrhs_enn (lt_of_lt_of_le
      ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)) hlow2)⟩

/-- Refutation of Corollary 1 (`\label{simple}`, `final.tex:497`) under unscaled `c = 1` at
`n = 2`, `d = 8`, `s = 2`, with strictly positive bounds `Δs = ![1/1000, 1]` and
`Δc = fun _ _ ↦ 1/1000` (so every quantizer step `ε > 0`), `L = pairChains 2 _`:
`154 * D / n < 9 / 16`, whereas `β_1(Q_Pro) ≥ 9 / 16` for both shared and independent
randomness. -/
theorem corollary1_refutation_chainPro_unscaled :
    let n : ℕ := 2
    let d : ℕ := 8
    let k : ℕ := wynerZivK n
    let s : ℕ := 2
    let W : Matrix (Fin d) (Fin d) ℝ := sylvesterHadamard 3
    let δ : ℝ := (1 : ℝ) / 1000
    let Δs : Fin n → ℝ := ![δ, 1]
    let Δc : Fin n → Fin n → ℝ := fun _ _ ↦ δ
    let L : ∀ i : Fin n, ClientChain n i := pairChains n (by decide)
    let D : ℝ := chainDistSq n Δs Δc (L 1)
    (∀ i, 0 < Δs i) ∧ (∀ i j, 0 < Δc i j) ∧ (1 ≤ s ∧ s ≤ d) ∧
      ENNReal.ofReal (154 * D / (n : ℝ)) <
        worstCaseSqBias (clientRandMeasure d s) Δs Δc
          (chainProSharedEstimator n d d k le_rfl 1 Δs Δc W L) 1 ∧
      ENNReal.ofReal (154 * D / (n : ℝ)) <
        worstCaseSqBias (wynerZivRandMeasure n d s) Δs Δc
          (chainProIndepEstimator n d d k le_rfl 1 Δs Δc W L) 1 := by
  intro n d k s W δ Δs Δc L D
  have hW : W.IsHadamard := isHadamard_sylvesterHadamard 3
  have hδ : (0 : ℝ) < δ := by norm_num [δ]
  have hC_lt : chainCoeffC 2 2 < 848 := by
    rw [chainCoeffC_def]
    have he1 : (2.718 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have he23 : (1 : ℝ) ≤ Real.exp ((2 : ℝ) / 3) := Real.one_le_exp (by positivity)
    have hleft : 576 * ((2 : ℝ) ^ 2) / Real.exp 1 < 848 := by
      rw [div_lt_iff₀ (Real.exp_pos 1)]; linarith
    have hright : 3 * (2 : ℝ) + 36 / Real.exp ((2 : ℝ) / 3) < 848 := by
      have hdiv : 36 / Real.exp ((2 : ℝ) / 3) ≤ 36 :=
        (div_le_iff₀ (by positivity)).mpr (by linarith)
      linarith
    exact max_lt hleft hright
  have hD_lt : D < 20 * δ ^ 2 := by
    dsimp only [D, L]
    rw [pairChains_one (by decide) le_rfl, chainDistSq_pair]
    have hΔ0 : Δs 0 = δ := by simp [Δs]
    have hΔ01 : Δc 0 1 = δ := rfl
    rw [hΔ0, hΔ01]
    have hmax1 : 2 * (δ ^ 2 + δ ^ 2) < 17 * δ ^ 2 := by nlinarith [sq_pos_of_pos hδ]
    have hmax2 : chainCoeffC 2 2 / 154 * (δ ^ 2 + 2 * δ ^ 2) +
        3 * (2 : ℝ) * δ ^ 2 / 154 < 17 * δ ^ 2 := by
      nlinarith [hC_lt, sq_pos_of_pos hδ]
    have hmax : max (2 * (δ ^ 2 + δ ^ 2))
        (chainCoeffC 2 2 / 154 * (δ ^ 2 + 2 * δ ^ 2) + 3 * (2 : ℝ) * δ ^ 2 / 154) <
        17 * δ ^ 2 := max_lt hmax1 hmax2
    linarith
  have hreal_lt : 154 * D / (n : ℝ) < (9 : ℝ) / 16 := by
    have hn2 : (n : ℝ) = 2 := by norm_num [n]
    have hD_num : D < 20 / 1000000 := hD_lt.trans_eq (by norm_num [δ])
    rw [hn2]
    linarith
  have hbias := unscaled_chainPro_bias_ge (by decide : 1 ≤ s) (by decide : s ≤ d) hW
    (by decide : 0 < d) hδ
  dsimp only at hbias
  have h916 : (1 - (s : ℝ) / (d : ℝ)) ^ 2 = 9 / 16 := by norm_num [s, d]
  rw [h916] at hbias
  have hlt : ENNReal.ofReal (154 * D / (n : ℝ)) < ENNReal.ofReal ((9 : ℝ) / 16) :=
    (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr hreal_lt
  exact ⟨fun i ↦ by fin_cases i <;> norm_num [Δs, δ], fun _ _ ↦ hδ, ⟨by norm_num, by norm_num⟩,
    lt_of_lt_of_le hlt hbias.1, lt_of_lt_of_le hlt hbias.2⟩

end Papers.arxiv_2102_02525

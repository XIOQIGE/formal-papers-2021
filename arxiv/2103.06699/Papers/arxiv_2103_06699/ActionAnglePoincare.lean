module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Boscaggin, Walter Dambrosio, Duccio
   Papini, "Unbounded solutions to a system of coupled asymmetric oscillators at resonance",
   arXiv:2103.06699 (v1), https://arxiv.org/abs/2103.06699, DOI:
   https://doi.org/10.1007/s10884-022-10200-y. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_06699.ActionAngleFlow

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Asymptotic Decay of the Poincaré Map Remainders

This module proves in Lean under standard Lean axioms the uniform asymptotic decay estimates
`(2.23)–(2.24)` for `poincareRemainderG` and `poincareRemainderF` in Subsection 2.2
(`\label{subsec-poincare}`) of A. Boscaggin, W. Dambrosio, and D. Papini, *Unbounded solutions
to a system of coupled asymmetric oscillators at resonance* (`arXiv:2103.06699v1`).

## Main declarations

- `tendsto_poincareRemainderG`: uniform decay
  `lim_{min (r₀ 0) (r₀ 1) → +∞} ‖poincareRemainderG n a b φ φ_inf p R_aa θ₀ r₀‖ = 0`
  (`\label{proof5}`, `\label{stime-resti}`).
- `tendsto_poincareRemainderF`: uniform decay
  `lim_{min (r₀ 0) (r₀ 1) → +∞} ‖poincareRemainderF n a b φ φ_inf p R_aa θ₀ r₀‖ = 0`
  (`\label{proof3}`, `\label{stime-resti}`).

## Source correspondence

- Equations (2.19), (2.21), (2.24) (`\label{proof3}`, `\label{proof5}`, `\label{stime-resti}`):
  `tendsto_poincareRemainderG`, `tendsto_poincareRemainderF`.
-/

public section

namespace Papers.arxiv_2103_06699

private lemma abs_limit_le_of_bdd {f : ℝ → ℝ} {L M : ℝ}
    (hf : ∀ x, |f x| ≤ M) (htend : Filter.Tendsto f Filter.atTop (nhds L)) :
    |L| ≤ M :=
  le_of_tendsto htend.abs (Filter.Eventually.of_forall hf)

private lemma continuousOn_Icc_of_hasDerivAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f f' : ℝ → E} (hf : ∀ t ∈ Set.Icc 0 (2 * Real.pi), HasDerivAt f (f' t) t) :
    ContinuousOn f (Set.Icc 0 (2 * Real.pi)) := fun t ht ↦
  (hf t ht).continuousAt.continuousWithinAt

private lemma norm_toLp_lt_of_coords_lt_half {v : Fin 2 → ℝ} {ε : ℝ}
    (hv0 : |v 0| < ε / 2) (hv1 : |v 1| < ε / 2) :
    ‖WithLp.toLp 2 v‖ < ε := by
  have hε : 0 < ε := by linarith [abs_nonneg (v 0)]
  rw [PiLp.norm_eq_of_L2, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs]
  refine Real.sqrt_lt' hε |>.mpr ?_
  have h0 : |v 0| ^ 2 < (ε / 2) ^ 2 := by nlinarith [abs_nonneg (v 0)]
  have h1 : |v 1| ^ 2 < (ε / 2) ^ 2 := by nlinarith [abs_nonneg (v 1)]
  nlinarith [sq_pos_of_pos hε]

private lemma asymmetricCosine_traj_ref_diff_le
    {n : ℕ} {a_k b_k : ℝ} (hk : IsResonantPair n a_k b_k)
    {θ_k_traj r_k_0 θ_k_0 K_θ B_S K_C1 t : ℝ}
    (hS_le : Real.sqrt a_k ≤ B_S)
    (hθ_est : |θ_k_traj - (θ_k_0 + (n : ℝ) * t)| ≤ K_θ / r_k_0)
    (hKC1_eq : K_C1 = B_S * K_θ / (n : ℝ)) :
    |asymmetricCosine n a_k b_k (θ_k_traj / (n : ℝ)) -
        asymmetricCosine n a_k b_k (θ_k_0 / (n : ℝ) + t)| ≤ K_C1 / r_k_0 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hk.n_pos
  have hdl := (lipschitzWith_asymmetricCosine hk).dist_le_mul
    (θ_k_traj / (n : ℝ)) (θ_k_0 / (n : ℝ) + t)
  simp only [Real.dist_eq] at hdl
  have harg_eq : θ_k_traj / (n : ℝ) - (θ_k_0 / (n : ℝ) + t) =
      (θ_k_traj - (θ_k_0 + (n : ℝ) * t)) / (n : ℝ) := by
    field_simp [hn_pos.ne']
  rw [harg_eq, abs_div, show |(n : ℝ)| = (n : ℝ) from abs_of_pos hn_pos] at hdl
  have hdiv := div_le_div_of_nonneg_right hθ_est hn_pos.le
  have hKθ_nn : 0 ≤ (K_θ / r_k_0) / (n : ℝ) :=
    div_nonneg ((abs_nonneg _).trans hθ_est) hn_pos.le
  calc
    |asymmetricCosine n a_k b_k (θ_k_traj / (n : ℝ)) -
        asymmetricCosine n a_k b_k (θ_k_0 / (n : ℝ) + t)|
        ≤ Real.sqrt a_k * ((K_θ / r_k_0) / (n : ℝ)) :=
      hdl.trans (mul_le_mul_of_nonneg_left hdiv (Real.sqrt_nonneg _))
    _ ≤ B_S * ((K_θ / r_k_0) / (n : ℝ)) := mul_le_mul_of_nonneg_right hS_le hKθ_nn
    _ = K_C1 / r_k_0 := by rw [hKC1_eq]; ring

private lemma norm_setIntegral_sub_const_lt
    {n : ℕ} {a_next b_next : ℝ} (h_next : IsResonantPair n a_next b_next)
    {φ : ℝ → ℝ} (hφ_cont : Continuous φ) {φ_inf M_φ : ℝ} (hM_φ : 0 ≤ M_φ)
    (hφ_bdd : ∀ u, |φ u| ≤ M_φ)
    (hφ_lim : Filter.Tendsto φ Filter.atTop (nhds φ_inf) ∧
      Filter.Tendsto φ Filter.atBot (nhds (-φ_inf)))
    {C_meas : ℝ} (hC_meas : 0 < C_meas)
    (hsub : ∀ δ > 0, ∀ s : ℝ,
      MeasureTheory.volume {t ∈ Set.Icc (0 : ℝ) (2 * Real.pi) |
        |asymmetricCosine n a_next b_next (s + t)| ≤ δ} ≤ ENNReal.ofReal (C_meas * δ))
    (γ_next K_C1 B_g : ℝ) (hγ_pos : 0 < γ_next) (_hKC1 : 0 ≤ K_C1) (hBg : 0 ≤ B_g)
    {ε' : ℝ} (hε' : 0 < ε') :
    ∃ R_cp > 0, ∀ (g : ℝ → ℝ) (θ_next r_next : ℝ) (θ_traj r_traj : ℝ → ℝ),
      R_cp ≤ r_next →
      ContinuousOn g (Set.Icc 0 (2 * Real.pi)) →
      (∀ t ∈ Set.Icc 0 (2 * Real.pi), |g t| ≤ B_g) →
      ContinuousOn θ_traj (Set.Icc 0 (2 * Real.pi)) →
      ContinuousOn r_traj (Set.Icc 0 (2 * Real.pi)) →
      (∀ t ∈ Set.Icc 0 (2 * Real.pi), r_next / 2 ≤ r_traj t) →
      (∀ t ∈ Set.Icc 0 (2 * Real.pi),
        |asymmetricCosine n a_next b_next (θ_traj t / (n : ℝ)) -
          asymmetricCosine n a_next b_next (θ_next / (n : ℝ) + t)| ≤ K_C1 / r_next) →
      |(∫ t in (0 : ℝ)..(2 * Real.pi),
          g t * φ (γ_next * r_traj t * asymmetricCosine n a_next b_next (θ_traj t / (n : ℝ)))) -
        (φ_inf * (∫ t in asymmetricPosSet n a_next b_next θ_next, g t) +
          (-φ_inf) * (∫ t in asymmetricNegSet n a_next b_next θ_next, g t))| < ε' := by
  have hφ_inf_le : |φ_inf| ≤ M_φ := abs_limit_le_of_bdd hφ_bdd hφ_lim.1
  let B_int : ℝ := (B_g + 1) * (2 * M_φ + 1)
  have hBint_pos : 0 < B_int := by positivity
  let η' : ℝ := ε' / (8 * (2 * Real.pi) * (B_g + 1))
  have hη'_pos : 0 < η' := by positivity
  obtain ⟨U_pos, hU_pos⟩ := Filter.eventually_atTop.mp
    (Metric.tendsto_nhds.mp hφ_lim.1 η' hη'_pos)
  obtain ⟨U_neg, hU_neg⟩ := Filter.eventually_atBot.mp
    (Metric.tendsto_nhds.mp hφ_lim.2 η' hη'_pos)
  let U : ℝ := max 1 (max U_pos (-U_neg))
  have hU_pos_ge : U_pos ≤ U := (le_max_left _ _).trans (le_max_right 1 _)
  have hU_neg_le : -U ≤ U_neg := by
    have : -U_neg ≤ U := (le_max_right _ _).trans (le_max_right 1 _)
    linarith
  let δ : ℝ := ε' / (16 * C_meas * B_int)
  have hδ_pos : 0 < δ := by positivity
  let R_cp : ℝ := max 1 (max (K_C1 / δ) (2 * U / (γ_next * δ)))
  have hRcp_pos : 0 < R_cp := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨R_cp, hRcp_pos, fun g θ_next r_next θ_traj r_traj hr_ge hg_cont hg_bdd
      hθ_cont hr_cont hr_half hC_lip ↦ ?_⟩
  have hr_pos : 0 < r_next := hRcp_pos.trans_le hr_ge
  have hKC1_le : K_C1 / r_next ≤ δ := by
    have h1 : K_C1 / δ ≤ r_next :=
      ((le_max_left _ _).trans (le_max_right 1 _)).trans hr_ge
    exact (div_le_iff₀ hr_pos).mpr ((div_le_iff₀ hδ_pos).mp h1 |>.trans_eq (mul_comm _ _))
  have hU_le_rad : U ≤ γ_next * (r_next / 2) * δ := by
    have h1 : 2 * U / (γ_next * δ) ≤ r_next :=
      ((le_max_right _ _).trans (le_max_right 1 _)).trans hr_ge
    have h2 := (div_le_iff₀ (mul_pos hγ_pos hδ_pos)).mp h1
    linarith
  let I : Set ℝ := Set.Icc (0 : ℝ) (2 * Real.pi)
  let P : Set ℝ := asymmetricPosSet n a_next b_next θ_next
  let N : Set ℝ := asymmetricNegSet n a_next b_next θ_next
  let arg : ℝ → ℝ := fun t ↦
    γ_next * r_traj t * asymmetricCosine n a_next b_next (θ_traj t / (n : ℝ))
  let H : ℝ → ℝ := fun t ↦ g t * φ (arg t)
  have harg_cont : ContinuousOn arg I :=
    (continuousOn_const.mul hr_cont).mul
      ((continuous_asymmetricCosine h_next).continuousOn.comp
        (hθ_cont.div_const _) (fun _ _ ↦ Set.mem_univ _))
  have hH_cont : ContinuousOn H I :=
    hg_cont.mul (hφ_cont.continuousOn.comp harg_cont (fun _ _ ↦ Set.mem_univ _))
  have hH_int : MeasureTheory.IntegrableOn H I := hH_cont.integrableOn_Icc
  have hg_int : MeasureTheory.IntegrableOn g I := hg_cont.integrableOn_Icc
  have hP_meas : MeasurableSet P := measurableSet_asymmetricPosSet n a_next b_next θ_next
  have hN_meas : MeasurableSet N := measurableSet_asymmetricNegSet n a_next b_next θ_next
  have hP_sub : P ⊆ I := fun _ ht ↦ (mem_asymmetricPosSet_iff.mp ht).1
  have hN_sub : N ⊆ I := fun _ ht ↦ (mem_asymmetricNegSet_iff.mp ht).1
  have hHP_int : MeasureTheory.IntegrableOn H P := hH_int.mono_set hP_sub
  have hHN_int : MeasureTheory.IntegrableOn H N := hH_int.mono_set hN_sub
  have hgP_int : MeasureTheory.IntegrableOn g P := hg_int.mono_set hP_sub
  have hgN_int : MeasureTheory.IntegrableOn g N := hg_int.mono_set hN_sub
  have hsplit :
      (∫ t in (0 : ℝ)..(2 * Real.pi), H t) -
          (φ_inf * (∫ t in P, g t) + (-φ_inf) * (∫ t in N, g t)) =
        (∫ t in P, (H t - φ_inf * g t)) + ∫ t in N, (H t - (-φ_inf) * g t) := by
    have hP_cmul : φ_inf * (∫ t in P, g t) = ∫ t in P, φ_inf * g t :=
      (MeasureTheory.integral_const_mul φ_inf g).symm
    have hN_cmul : (-φ_inf) * (∫ t in N, g t) = ∫ t in N, (-φ_inf) * g t :=
      (MeasureTheory.integral_const_mul (-φ_inf) g).symm
    have hsplit_H : ∫ t in (0 : ℝ)..(2 * Real.pi), H t = (∫ t in P, H t) + ∫ t in N, H t :=
      (setIntegral_posSet_add_negSet h_next θ_next hH_int).symm
    rw [hsplit_H, hP_cmul, hN_cmul]
    calc
      ((∫ t in P, H t) + ∫ t in N, H t) - ((∫ t in P, φ_inf * g t) + ∫ t in N, (-φ_inf) * g t)
          = ((∫ t in P, H t) - ∫ t in P, φ_inf * g t) +
              ((∫ t in N, H t) - ∫ t in N, (-φ_inf) * g t) := by ring
      _ = (∫ t in P, (H t - φ_inf * g t)) + ∫ t in N, (H t - (-φ_inf) * g t) := by
        rw [MeasureTheory.integral_sub hHP_int (hgP_int.const_mul φ_inf),
          MeasureTheory.integral_sub hHN_int (hgN_int.const_mul (-φ_inf))]
  have hvol_I_real : MeasureTheory.volume.real I = 2 * Real.pi := by
    rw [MeasureTheory.measureReal_def, Real.volume_Icc, sub_zero,
      ENNReal.toReal_ofReal Real.two_pi_pos.le]
  have hvol_I_lt : MeasureTheory.volume I < ⊤ := by
    rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
  have hbound_piece :
      ∀ (S B : Set ℝ) (c : ℝ),
        S ⊆ I → MeasurableSet S → MeasurableSet B →
        MeasureTheory.IntegrableOn H S → MeasureTheory.IntegrableOn g S →
        (∀ t ∈ S ∩ B, |φ (arg t) - c| < η') →
        (∀ t ∈ S \ B, |asymmetricCosine n a_next b_next (θ_next / (n : ℝ) + t)| ≤ 2 * δ) →
        |c| ≤ M_φ →
        |∫ t in S, (H t - c * g t)| < ε' / 2 := by
    intro S B c hS_sub hS_meas hB_meas hHS hSg hbig hsmall hc_le
    let S_big : Set ℝ := S ∩ B
    let S_sm : Set ℝ := S \ B
    have hS_eq : S = S_big ∪ S_sm := by
      ext t; constructor
      · intro ht; by_cases hB : t ∈ B <;> [exact Or.inl ⟨ht, hB⟩; exact Or.inr ⟨ht, hB⟩]
      · rintro (⟨ht, _⟩ | ⟨ht, _⟩) <;> exact ht
    have hdisj : Disjoint S_big S_sm := Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2
    have hSsm_meas : MeasurableSet S_sm := hS_meas.diff hB_meas
    have hSbig_sub : S_big ⊆ S := Set.inter_subset_left
    have hSsm_sub : S_sm ⊆ S := Set.sdiff_subset
    have hbig_int : MeasureTheory.IntegrableOn (fun t ↦ H t - c * g t) S_big :=
      (hHS.sub (hSg.const_mul c)).mono_set hSbig_sub
    have hsm_int : MeasureTheory.IntegrableOn (fun t ↦ H t - c * g t) S_sm :=
      (hHS.sub (hSg.const_mul c)).mono_set hSsm_sub
    rw [hS_eq, MeasureTheory.setIntegral_union hdisj hSsm_meas hbig_int hsm_int]
    have hbig_vol_lt : MeasureTheory.volume S_big < ⊤ :=
      (MeasureTheory.measure_mono (hSbig_sub.trans hS_sub)).trans_lt hvol_I_lt
    have hbig_vol_real : MeasureTheory.volume.real S_big ≤ 2 * Real.pi := by
      rw [← hvol_I_real]
      exact MeasureTheory.measureReal_mono (hSbig_sub.trans hS_sub) (ne_of_lt hvol_I_lt)
    have hbig_bd : ‖∫ t in S_big, (H t - c * g t)‖ ≤ ((B_g + 1) * η') * (2 * Real.pi) := by
      have hb : ‖∫ t in S_big, (H t - c * g t)‖ ≤
          ((B_g + 1) * η') * MeasureTheory.volume.real S_big :=
        MeasureTheory.norm_setIntegral_le_of_norm_le_const hbig_vol_lt (fun t ht ↦ by
          rw [Real.norm_eq_abs]
          have hgt : |g t| ≤ B_g := hg_bdd t (hS_sub (hSbig_sub ht))
          have hdiff : H t - c * g t = g t * (φ (arg t) - c) := by dsimp [H]; ring
          rw [hdiff, abs_mul]
          exact (mul_le_mul hgt (hbig t ht).le (abs_nonneg _) hBg).trans
            (mul_le_mul_of_nonneg_right (by linarith) hη'_pos.le))
      exact hb.trans (mul_le_mul_of_nonneg_left hbig_vol_real (by positivity))
    have hsm_sub_meas :
        S_sm ⊆ {t ∈ I | |asymmetricCosine n a_next b_next (θ_next / (n : ℝ) + t)| ≤ 2 * δ} :=
      fun t ht ↦ ⟨hS_sub (hSsm_sub ht), hsmall t ht⟩
    have hsm_vol_le : MeasureTheory.volume S_sm ≤ ENNReal.ofReal (C_meas * (2 * δ)) :=
      (MeasureTheory.measure_mono hsm_sub_meas).trans
        (hsub (2 * δ) (by positivity) (θ_next / (n : ℝ)))
    have hsm_vol_lt : MeasureTheory.volume S_sm < ⊤ :=
      hsm_vol_le.trans_lt ENNReal.ofReal_lt_top
    have hsm_vol_real : MeasureTheory.volume.real S_sm ≤ C_meas * (2 * δ) := by
      rw [MeasureTheory.measureReal_def]
      exact ENNReal.toReal_le_of_le_ofReal (by positivity) hsm_vol_le
    have hsm_bd : ‖∫ t in S_sm, (H t - c * g t)‖ ≤ B_int * (C_meas * (2 * δ)) := by
      have hb : ‖∫ t in S_sm, (H t - c * g t)‖ ≤ B_int * MeasureTheory.volume.real S_sm :=
        MeasureTheory.norm_setIntegral_le_of_norm_le_const hsm_vol_lt (fun t ht ↦ by
          rw [Real.norm_eq_abs]
          have hgt : |g t| ≤ B_g := hg_bdd t (hS_sub (hSsm_sub ht))
          have hdiff : H t - c * g t = g t * (φ (arg t) - c) := by dsimp [H]; ring
          rw [hdiff, abs_mul]
          have hφc : |φ (arg t) - c| ≤ 2 * M_φ + 1 := by
            have := (abs_sub _ _).trans (add_le_add (hφ_bdd (arg t)) hc_le)
            linarith
          exact (mul_le_mul hgt hφc (abs_nonneg _) hBg).trans
            (mul_le_mul_of_nonneg_right (by linarith) (by positivity)))
      exact hb.trans (mul_le_mul_of_nonneg_left hsm_vol_real hBint_pos.le)
    have h1 : ((B_g + 1) * η') * (2 * Real.pi) = ε' / 8 := by
      dsimp [η']
      have hBg1 : (B_g + 1) ≠ 0 := by positivity
      field_simp [Real.two_pi_pos.ne', hBg1]
    have h2 : B_int * (C_meas * (2 * δ)) = ε' / 8 := by
      dsimp [δ]
      field_simp [hC_meas.ne', hBint_pos.ne']
      ring
    rw [Real.norm_eq_abs] at hbig_bd hsm_bd
    calc
      |(∫ t in S_big, (H t - c * g t)) + ∫ t in S_sm, (H t - c * g t)|
          ≤ |∫ t in S_big, (H t - c * g t)| + |∫ t in S_sm, (H t - c * g t)| := abs_add_le _ _
      _ ≤ ε' / 8 + ε' / 8 := add_le_add (hbig_bd.trans_eq h1) (hsm_bd.trans_eq h2)
      _ < ε' / 2 := by linarith
  let B_pos : Set ℝ := {t : ℝ | 2 * δ < asymmetricCosine n a_next b_next (θ_next / (n : ℝ) + t)}
  let B_neg : Set ℝ :=
    {t : ℝ | asymmetricCosine n a_next b_next (θ_next / (n : ℝ) + t) < -(2 * δ)}
  have hBpos_meas : MeasurableSet B_pos :=
    (isOpen_lt continuous_const ((continuous_asymmetricCosine h_next).comp
      (continuous_const.add continuous_id))).measurableSet
  have hBneg_meas : MeasurableSet B_neg :=
    (isOpen_lt ((continuous_asymmetricCosine h_next).comp (continuous_const.add continuous_id))
      continuous_const).measurableSet
  have hP_lt : |∫ t in P, (H t - φ_inf * g t)| < ε' / 2 := by
    refine hbound_piece P B_pos φ_inf hP_sub hP_meas hBpos_meas hHP_int hgP_int
      (fun t ⟨htP, htB⟩ ↦ ?_) (fun t ⟨htP, htB⟩ ↦ ?_) hφ_inf_le
    · have htI : t ∈ I := hP_sub htP
      have hC_ge : δ ≤ asymmetricCosine n a_next b_next (θ_traj t / (n : ℝ)) := by
        have hdiff := hC_lip t htI
        have h1 := (abs_le.mp hdiff).1
        have h2 : 2 * δ < asymmetricCosine n a_next b_next (θ_next / (n : ℝ) + t) := htB
        linarith
      have harg_ge : U_pos ≤ arg t := by
        have hr_ge_half : r_next / 2 ≤ r_traj t := hr_half t htI
        have hmul1 : γ_next * (r_next / 2) ≤ γ_next * r_traj t :=
          mul_le_mul_of_nonneg_left hr_ge_half hγ_pos.le
        have hmul2 : (γ_next * (r_next / 2)) * δ ≤ (γ_next * r_traj t) *
            asymmetricCosine n a_next b_next (θ_traj t / (n : ℝ)) :=
          mul_le_mul hmul1 hC_ge hδ_pos.le (mul_nonneg hγ_pos.le (by linarith))
        exact hU_pos_ge.trans (hU_le_rad.trans hmul2)
      simpa [Real.dist_eq] using hU_pos (arg t) harg_ge
    · have h1 : 0 < asymmetricCosine n a_next b_next (θ_next / (n : ℝ) + t) :=
        (mem_asymmetricPosSet_iff.mp htP).2
      have h2 : asymmetricCosine n a_next b_next (θ_next / (n : ℝ) + t) ≤ 2 * δ :=
        not_lt.mp htB
      exact abs_le.mpr ⟨by linarith, h2⟩
  have hN_lt : |∫ t in N, (H t - (-φ_inf) * g t)| < ε' / 2 := by
    refine hbound_piece N B_neg (-φ_inf) hN_sub hN_meas hBneg_meas hHN_int hgN_int
      (fun t ⟨htN, htB⟩ ↦ ?_) (fun t ⟨htN, htB⟩ ↦ ?_) (by simpa [abs_neg] using hφ_inf_le)
    · have htI : t ∈ I := hN_sub htN
      have hC_le : asymmetricCosine n a_next b_next (θ_traj t / (n : ℝ)) ≤ -δ := by
        have hdiff := hC_lip t htI
        have h1 := (abs_le.mp hdiff).2
        have h2 : asymmetricCosine n a_next b_next (θ_next / (n : ℝ) + t) < -(2 * δ) := htB
        linarith
      have harg_le : arg t ≤ U_neg := by
        have hr_ge_half : r_next / 2 ≤ r_traj t := hr_half t htI
        have hmul1 : γ_next * (r_next / 2) ≤ γ_next * r_traj t :=
          mul_le_mul_of_nonneg_left hr_ge_half hγ_pos.le
        have hpos_C : δ ≤ -asymmetricCosine n a_next b_next (θ_traj t / (n : ℝ)) := by linarith
        have hmul2 : (γ_next * (r_next / 2)) * δ ≤ (γ_next * r_traj t) *
            (-asymmetricCosine n a_next b_next (θ_traj t / (n : ℝ))) :=
          mul_le_mul hmul1 hpos_C hδ_pos.le (mul_nonneg hγ_pos.le (by linarith))
        have hneg_le : arg t ≤ -(γ_next * (r_next / 2) * δ) := by
          dsimp [arg]; linarith
        exact hneg_le.trans (by linarith [hU_le_rad, hU_neg_le])
      simpa [Real.dist_eq] using hU_neg (arg t) harg_le
    · have h1 : asymmetricCosine n a_next b_next (θ_next / (n : ℝ) + t) < 0 :=
        (mem_asymmetricNegSet_iff.mp htN).2
      have h2 : -(2 * δ) ≤ asymmetricCosine n a_next b_next (θ_next / (n : ℝ) + t) :=
        not_lt.mp htB
      exact abs_le.mpr ⟨h2, by linarith⟩
  rw [hsplit]
  exact ((abs_add_le _ _).trans_lt (add_lt_add hP_lt hN_lt)).trans_eq (by ring)

/-- Uniform asymptotic decay `lim_{min (r₀ 0) (r₀ 1) → +∞} ‖poincareRemainderG θ₀ r₀‖ = 0`
(`\label{proof5}`, `\label{stime-resti}`). -/
theorem tendsto_poincareRemainderG
    {n : ℕ} {a b : Fin 2 → ℝ} (h : ∀ i, IsResonantPair n (a i) (b i))
    {φ : Fin 2 → ℝ → ℝ} {φ_inf : Fin 2 → ℝ} {p : Fin 2 → ℝ → ℝ}
    (hφ_lip : ∀ i, LocallyLipschitz (φ i))
    (hφ_bdd : ∀ i, ∃ M, ∀ u, |φ i u| ≤ M)
    (hp_cont : ∀ i, Continuous (p i))
    (hp_per : ∀ i, Function.Periodic (p i) (2 * Real.pi))
    (hφ_lim : ∀ i, Filter.Tendsto (φ i) Filter.atTop (nhds (φ_inf i)) ∧
      Filter.Tendsto (φ i) Filter.atBot (nhds (-φ_inf i)))
    (R_aa : ℝ) :
    ∀ ε > 0, ∃ R : ℝ, ∀ θ₀ r₀ : EuclideanSpace ℝ (Fin 2),
      R ≤ r₀ 0 → R ≤ r₀ 1 →
      ‖poincareRemainderG n a b φ φ_inf p R_aa θ₀ r₀‖ < ε := by
  obtain ⟨M_φ, M_p, C_r, K_θ, hM_φ, hM_p, hCr, hKθ, hφ_all, hp_all, R_ex, hR_ex, htraj⟩ :=
    exists_actionAngleFlow2Pi_uniform_bounds h hφ_lip hφ_bdd hp_cont hp_per
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (h 0).n_pos
  let Γ : ℝ := max (asymmetricGamma n (a 0)) (asymmetricGamma n (a 1))
  let B_C : ℝ := max (max 1 (Real.sqrt (a 0 / b 0))) (max 1 (Real.sqrt (a 1 / b 1)))
  let B_S : ℝ := max (Real.sqrt (a 0)) (Real.sqrt (a 1))
  have hΓ : 0 ≤ Γ := le_trans (asymmetricGamma_pos (h 0).n_pos (h 0).a_pos).le (le_max_left _ _)
  have hBC : 0 ≤ B_C :=
    le_trans zero_le_one (le_trans (le_max_left 1 _) (le_max_left _ _))
  have hBS : 0 ≤ B_S := le_trans (Real.sqrt_nonneg _) (le_max_left _ _)
  let K_C1 : ℝ := B_S * K_θ / (n : ℝ)
  have hKC1 : 0 ≤ K_C1 := by positivity
  let K_G1 : ℝ := 2 * Real.pi * (Γ / 2) * (2 * C_r) * B_C * (M_p + M_φ)
  let K_G2 : ℝ := 2 * Real.pi * (Γ / 2) * K_C1 * (M_p + M_φ)
  have hKG1 : 0 ≤ K_G1 := by positivity
  have hKG2 : 0 ≤ K_G2 := by positivity
  intro ε hε
  let ε' : ℝ := ε / (6 * (Γ / 2 + 1))
  have hε' : 0 < ε' := by positivity
  have hcp_ex : ∀ i : Fin 2, ∃ R_cp > 0, ∀ (g : ℝ → ℝ) (θ_next r_next : ℝ)
      (θ_traj r_traj : ℝ → ℝ),
      R_cp ≤ r_next →
      ContinuousOn g (Set.Icc 0 (2 * Real.pi)) →
      (∀ t ∈ Set.Icc 0 (2 * Real.pi), |g t| ≤ B_C) →
      ContinuousOn θ_traj (Set.Icc 0 (2 * Real.pi)) →
      ContinuousOn r_traj (Set.Icc 0 (2 * Real.pi)) →
      (∀ t ∈ Set.Icc 0 (2 * Real.pi), r_next / 2 ≤ r_traj t) →
      (∀ t ∈ Set.Icc 0 (2 * Real.pi),
        |asymmetricCosine n (a (i + 1)) (b (i + 1)) (θ_traj t / (n : ℝ)) -
          asymmetricCosine n (a (i + 1)) (b (i + 1)) (θ_next / (n : ℝ) + t)| ≤
          K_C1 / r_next) →
      |(∫ t in (0 : ℝ)..(2 * Real.pi),
          g t * φ i (asymmetricGamma n (a (i + 1)) * r_traj t *
            asymmetricCosine n (a (i + 1)) (b (i + 1)) (θ_traj t / (n : ℝ)))) -
        (φ_inf i * (∫ t in asymmetricPosSet n (a (i + 1)) (b (i + 1)) θ_next, g t) +
          (-φ_inf i) * (∫ t in asymmetricNegSet n (a (i + 1)) (b (i + 1)) θ_next, g t))| <
        ε' := fun i ↦ by
    obtain ⟨C_meas, hC_meas, hsub⟩ := exists_measure_sublevel_asymmetricCosine_le (h (i + 1))
    exact norm_setIntegral_sub_const_lt (h (i + 1)) (hφ_lip i).continuous hM_φ (hφ_all i)
      (hφ_lim i) hC_meas hsub (asymmetricGamma n (a (i + 1))) K_C1 B_C
      (asymmetricGamma_pos (h (i + 1)).n_pos (h (i + 1)).a_pos) hKC1 hBC hε'
  obtain ⟨R_cp0, _, hcp0⟩ := hcp_ex 0
  obtain ⟨R_cp1, _, hcp1⟩ := hcp_ex 1
  let R : ℝ :=
    max (max R_aa R_ex)
      (max (4 * C_r + 1) (max (max R_cp0 R_cp1) (max (6 * K_G1 / ε + 1) (6 * K_G2 / ε + 1))))
  refine ⟨R, fun θ₀ r₀ hr0 hr1 ↦ ?_⟩
  have hRaa0 : R_aa ≤ r₀ 0 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hr0
  have hRaa1 : R_aa ≤ r₀ 1 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hr1
  have hRex0 : R_ex ≤ r₀ 0 := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hr0
  have hRex1 : R_ex ≤ r₀ 1 := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hr1
  have hCr0 : 4 * C_r ≤ r₀ 0 :=
    le_trans (by linarith [le_max_left (4 * C_r + 1) (max (max R_cp0 R_cp1)
      (max (6 * K_G1 / ε + 1) (6 * K_G2 / ε + 1)))])
      ((le_max_right _ _).trans hr0)
  have hCr1 : 4 * C_r ≤ r₀ 1 :=
    le_trans (by linarith [le_max_left (4 * C_r + 1) (max (max R_cp0 R_cp1)
      (max (6 * K_G1 / ε + 1) (6 * K_G2 / ε + 1)))])
      ((le_max_right _ _).trans hr1)
  have hcp_ge : ∀ i : Fin 2, (if i = 0 then R_cp0 else R_cp1) ≤ r₀ (i + 1) := fun i ↦ by
    have hmax : max R_cp0 R_cp1 ≤ R :=
      (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    fin_cases i <;> dsimp only <;> [exact (le_max_left _ _).trans (hmax.trans hr1);
      exact (le_max_right _ _).trans (hmax.trans hr0)]
  have hKG_lt : ∀ i : Fin 2, K_G1 / r₀ i < ε / 6 ∧ K_G2 / r₀ i < ε / 6 := fun i ↦ by
    have hr_i : R ≤ r₀ i := by fin_cases i <;> [exact hr0; exact hr1]
    have hmax1 : 6 * K_G1 / ε + 1 ≤ R :=
      ((le_max_left _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _))))
    have hmax2 : 6 * K_G2 / ε + 1 ≤ R :=
      ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _))))
    have h61 : 6 * K_G1 / ε < r₀ i := by linarith
    have h62 : 6 * K_G2 / ε < r₀ i := by linarith
    have hr_pos : 0 < r₀ i := by
      have : 0 ≤ 6 * K_G1 / ε := by positivity
      linarith
    refine ⟨?_, ?_⟩
    · rw [div_lt_iff₀ hr_pos]
      have := (div_lt_iff₀ hε).mp h61
      linarith
    · rw [div_lt_iff₀ hr_pos]
      have := (div_lt_iff₀ hε).mp h62
      linarith
  obtain ⟨hq0, hq_ode, hq_est⟩ := htraj θ₀ r₀ hRex0 hRex1 hCr0 hCr1
  let q := actionAngleFlow2Pi n a b φ p (θ₀, r₀)
  have hq_cont : ContinuousOn q (Set.Icc 0 (2 * Real.pi)) :=
    continuousOn_Icc_of_hasDerivAt hq_ode
  rw [poincareRemainderG_def]
  split_ifs with hcond
  swap
  · exact (hcond ⟨hRaa0, hRaa1⟩).elim
  have hcoord : ∀ i : Fin 2,
      |r₀ i * ((q (2 * Real.pi)).1 i - θ₀ i - 2 * Real.pi * (n : ℝ)) -
          resonanceFun n a b φ_inf p θ₀ i| < ε / 2 := fun i ↦ by
    have hr0i_pos : 0 < r₀ i := by
      fin_cases i
      · exact lt_of_lt_of_le (by linarith) hRex0
      · exact lt_of_lt_of_le (by linarith) hRex1
    let I : Set ℝ := Set.Icc (0 : ℝ) (2 * Real.pi)
    have hq1_cont : ∀ j : Fin 2, ContinuousOn (fun t ↦ (q t).1 j) I := fun j ↦
      (PiLp.continuous_apply 2 _ j).comp_continuousOn (continuous_fst.comp_continuousOn hq_cont)
    have hq2_cont : ∀ j : Fin 2, ContinuousOn (fun t ↦ (q t).2 j) I := fun j ↦
      (PiLp.continuous_apply 2 _ j).comp_continuousOn (continuous_snd.comp_continuousOn hq_cont)
    let pf : ℝ → ℝ := fun t ↦
      p i t - φ i (asymmetricGamma n (a (i + 1)) * (q t).2 (i + 1) *
        asymmetricCosine n (a (i + 1)) (b (i + 1)) ((q t).1 (i + 1) / (n : ℝ)))
    let C_traj : ℝ → ℝ := fun t ↦ asymmetricCosine n (a i) (b i) ((q t).1 i / (n : ℝ))
    let C_ref : ℝ → ℝ := fun t ↦ asymmetricCosine n (a i) (b i) (θ₀ i / (n : ℝ) + t)
    have hpf_cont : ContinuousOn pf I :=
      (hp_cont i).continuousOn.sub <| (hφ_lip i).continuous.continuousOn.comp
        ((continuousOn_const.mul (hq2_cont (i + 1))).mul
          ((continuous_asymmetricCosine (h (i + 1))).continuousOn.comp
            ((hq1_cont (i + 1)).div_const _) (fun _ _ ↦ Set.mem_univ _)))
        (fun _ _ ↦ Set.mem_univ _)
    have hCtraj_cont : ContinuousOn C_traj I :=
      (continuous_asymmetricCosine (h i)).continuousOn.comp
        ((hq1_cont i).div_const _) (fun _ _ ↦ Set.mem_univ _)
    have hCref_cont : ContinuousOn C_ref I :=
      ((continuous_asymmetricCosine (h i)).comp
        (continuous_const.add continuous_id)).continuousOn
    have hrat_cont : ContinuousOn (fun t ↦ r₀ i / (q t).2 i) I :=
      continuousOn_const.div (hq2_cont i) fun t ht ↦
        (lt_of_lt_of_le (half_pos hr0i_pos) (hq_est t ht i).1).ne'
    let γ := asymmetricGamma n (a i)
    have hγ_nn : 0 ≤ γ := (asymmetricGamma_pos (h i).n_pos (h i).a_pos).le
    have hγ_le : γ ≤ Γ := by fin_cases i <;> [exact le_max_left _ _; exact le_max_right _ _]
    let g₀ : ℝ → ℝ := fun t ↦ -(γ / 2) * (r₀ i / (q t).2 i) * C_traj t * pf t
    let g₁ : ℝ → ℝ := fun t ↦ -(γ / 2) * C_traj t * pf t
    let g₂ : ℝ → ℝ := fun t ↦ -(γ / 2) * C_ref t * pf t
    have hg₀_int : IntervalIntegrable g₀ MeasureTheory.volume 0 (2 * Real.pi) :=
      (((continuousOn_const.mul hrat_cont).mul hCtraj_cont).mul hpf_cont).intervalIntegrable_of_Icc
        Real.two_pi_pos.le
    have hg₁_int : IntervalIntegrable g₁ MeasureTheory.volume 0 (2 * Real.pi) :=
      ((continuousOn_const.mul hCtraj_cont).mul hpf_cont).intervalIntegrable_of_Icc
        Real.two_pi_pos.le
    have hg₂_int : IntervalIntegrable g₂ MeasureTheory.volume 0 (2 * Real.pi) :=
      ((continuousOn_const.mul hCref_cont).mul hpf_cont).intervalIntegrable_of_Icc
        Real.two_pi_pos.le
    have hftc :
        (q (2 * Real.pi)).1 i - θ₀ i - 2 * Real.pi * (n : ℝ) =
          ∫ t in (0 : ℝ)..(2 * Real.pi), -(γ / (2 * (q t).2 i)) * C_traj t * pf t := by
      let proj1 := (EuclideanSpace.proj (𝕜 := ℝ) i).comp
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)))
      let f₁ : ℝ → ℝ := fun t ↦ (q t).1 i - (θ₀ i + (n : ℝ) * t)
      have hf₁_deriv : ∀ t ∈ Set.uIcc 0 (2 * Real.pi),
          HasDerivAt f₁ (-(γ / (2 * (q t).2 i)) * C_traj t * pf t) t := fun t ht ↦ by
        rw [Set.uIcc_of_le Real.two_pi_pos.le] at ht
        have hd1 : HasDerivAt (fun s ↦ (q s).1 i) ((actionAngleRHS n a b φ p t (q t)).1 i) t := by
          simpa [proj1, Function.comp_def] using proj1.hasFDerivAt.comp_hasDerivAt t (hq_ode t ht)
        have hd2 : HasDerivAt (fun s ↦ θ₀ i + (n : ℝ) * s) (n : ℝ) t := by
          simpa using ((hasDerivAt_id t).const_mul (n : ℝ)).const_add (θ₀ i)
        refine (hd1.sub hd2).congr_deriv ?_
        rw [actionAngleRHS_fst_apply]
        dsimp [γ, C_traj, pf]
        ring
      have hint_eq : IntervalIntegrable (fun t ↦ -(γ / (2 * (q t).2 i)) * C_traj t * pf t)
          MeasureTheory.volume 0 (2 * Real.pi) := by
        have hc : ContinuousOn (fun t ↦ -(γ / (2 * (q t).2 i)) * C_traj t * pf t) I :=
          ((continuousOn_const.div (continuousOn_const.mul (hq2_cont i)) fun t ht ↦
            mul_ne_zero two_ne_zero
              (lt_of_lt_of_le (half_pos hr0i_pos) (hq_est t ht i).1).ne').neg.mul
            hCtraj_cont).mul hpf_cont
        exact hc.intervalIntegrable_of_Icc Real.two_pi_pos.le
      have hres := intervalIntegral.integral_eq_sub_of_hasDerivAt hf₁_deriv hint_eq
      rw [hres]
      have hq0_i : (q 0).1 i = θ₀ i := congrArg (fun x ↦ x.1 i) hq0
      dsimp [f₁]
      rw [hq0_i]
      ring
    have hmul_int :
        r₀ i * ((q (2 * Real.pi)).1 i - θ₀ i - 2 * Real.pi * (n : ℝ)) =
          ∫ t in (0 : ℝ)..(2 * Real.pi), g₀ t := by
      rw [hftc, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le Real.two_pi_pos.le] at ht
      have hqt_ne : (q t).2 i ≠ 0 := (lt_of_lt_of_le (half_pos hr0i_pos) (hq_est t ht i).1).ne'
      dsimp [g₀]
      field_simp [hqt_ne]
    have hCp_int : IntervalIntegrable (fun t ↦ C_ref t * p i t)
        MeasureTheory.volume 0 (2 * Real.pi) :=
      (hCref_cont.mul (hp_cont i).continuousOn).intervalIntegrable_of_Icc Real.two_pi_pos.le
    have hCφ_int : IntervalIntegrable
        (fun t ↦ C_ref t * φ i (asymmetricGamma n (a (i + 1)) * (q t).2 (i + 1) *
          asymmetricCosine n (a (i + 1)) (b (i + 1)) ((q t).1 (i + 1) / (n : ℝ))))
        MeasureTheory.volume 0 (2 * Real.pi) :=
      (hCref_cont.mul ((hφ_lip i).continuous.continuousOn.comp
        ((continuousOn_const.mul (hq2_cont (i + 1))).mul
          ((continuous_asymmetricCosine (h (i + 1))).continuousOn.comp
            ((hq1_cont (i + 1)).div_const _) (fun _ _ ↦ Set.mem_univ _)))
        (fun _ _ ↦ Set.mem_univ _))).intervalIntegrable_of_Icc Real.two_pi_pos.le
    have hg₂_split :
        (∫ t in (0 : ℝ)..(2 * Real.pi), g₂ t) =
          -(γ / 2) * (∫ t in (0 : ℝ)..(2 * Real.pi), C_ref t * p i t) +
            (γ / 2) * (∫ t in (0 : ℝ)..(2 * Real.pi),
              C_ref t * φ i (asymmetricGamma n (a (i + 1)) * (q t).2 (i + 1) *
                asymmetricCosine n (a (i + 1)) (b (i + 1)) ((q t).1 (i + 1) / (n : ℝ)))) := by
      have hid : (fun t ↦ g₂ t) = fun t ↦
          (-(γ / 2)) * (C_ref t * p i t) +
            (γ / 2) * (C_ref t * φ i (asymmetricGamma n (a (i + 1)) * (q t).2 (i + 1) *
              asymmetricCosine n (a (i + 1)) (b (i + 1)) ((q t).1 (i + 1) / (n : ℝ)))) := by
        ext t; dsimp [g₂, pf]; ring
      rw [hid, intervalIntegral.integral_add (hCp_int.const_mul _) (hCφ_int.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have hdecomp :
        r₀ i * ((q (2 * Real.pi)).1 i - θ₀ i - 2 * Real.pi * (n : ℝ)) -
            resonanceFun n a b φ_inf p θ₀ i =
          (∫ t in (0 : ℝ)..(2 * Real.pi), (g₀ t - g₁ t)) +
            (∫ t in (0 : ℝ)..(2 * Real.pi), (g₁ t - g₂ t)) +
            (γ / 2) * ((∫ t in (0 : ℝ)..(2 * Real.pi),
                C_ref t * φ i (asymmetricGamma n (a (i + 1)) * (q t).2 (i + 1) *
                  asymmetricCosine n (a (i + 1)) (b (i + 1)) ((q t).1 (i + 1) / (n : ℝ)))) -
              (φ_inf i * (∫ t in asymmetricPosSet n (a (i + 1)) (b (i + 1)) (θ₀ (i + 1)),
                  C_ref t) +
                (-φ_inf i) * (∫ t in asymmetricNegSet n (a (i + 1)) (b (i + 1)) (θ₀ (i + 1)),
                  C_ref t))) := by
      rw [hmul_int, intervalIntegral.integral_sub hg₀_int hg₁_int,
        intervalIntegral.integral_sub hg₁_int hg₂_int, hg₂_split,
        resonanceFun_apply_eq_setIntegral h φ_inf p θ₀ i]
      dsimp [γ, C_ref]
      ring
    have hI1_lt : |∫ t in (0 : ℝ)..(2 * Real.pi), (g₀ t - g₁ t)| < ε / 6 := by
      have hbd : ∀ t ∈ Set.uIoc (0 : ℝ) (2 * Real.pi), ‖g₀ t - g₁ t‖ ≤
          (Γ / 2) * (2 * C_r / r₀ i) * B_C * (M_p + M_φ) := fun t ht ↦ by
        rw [Set.uIoc_of_le Real.two_pi_pos.le] at ht
        replace ht := Set.Ioc_subset_Icc_self ht
        rw [Real.norm_eq_abs]
        have hdiff : g₀ t - g₁ t = -(γ / 2) * (r₀ i / (q t).2 i - 1) * C_traj t * pf t := by
          dsimp [g₀, g₁]; ring
        have hqt_half := (hq_est t ht i).1
        have hqt_pos : 0 < (q t).2 i := lt_of_lt_of_le (half_pos hr0i_pos) hqt_half
        have hrat : |r₀ i / (q t).2 i - 1| ≤ 2 * C_r / r₀ i := by
          rw [show r₀ i / (q t).2 i - 1 = (r₀ i - (q t).2 i) / (q t).2 i by
              field_simp [hqt_pos.ne'], abs_div, abs_of_pos hqt_pos, abs_sub_comm]
          exact (div_le_div₀ hCr (hq_est t ht i).2.1 (half_pos hr0i_pos) hqt_half).trans_eq
            (by field_simp [hr0i_pos.ne'])
        have hC_le : |C_traj t| ≤ B_C := by
          have hi := abs_asymmetricCosine_le (h i) ((q t).1 i / (n : ℝ))
          fin_cases i <;> [exact hi.trans (le_max_left _ _); exact hi.trans (le_max_right _ _)]
        have hpf_le : |pf t| ≤ M_p + M_φ :=
          (abs_sub _ _).trans (add_le_add (hp_all i t) (hφ_all i _))
        rw [hdiff, abs_mul, abs_mul, abs_mul, abs_neg, abs_of_nonneg (div_nonneg hγ_nn zero_le_two)]
        gcongr
      have hnrm := intervalIntegral.norm_integral_le_of_norm_le_const hbd
      rw [Real.norm_eq_abs, sub_zero, abs_of_pos Real.two_pi_pos] at hnrm
      have hmul_eq : (Γ / 2) * (2 * C_r / r₀ i) * B_C * (M_p + M_φ) * (2 * Real.pi) =
          K_G1 / r₀ i := by dsimp [K_G1]; ring
      exact (hnrm.trans_eq hmul_eq).trans_lt (hKG_lt i).1
    have hI2_lt : |∫ t in (0 : ℝ)..(2 * Real.pi), (g₁ t - g₂ t)| < ε / 6 := by
      have hbd : ∀ t ∈ Set.uIoc (0 : ℝ) (2 * Real.pi), ‖g₁ t - g₂ t‖ ≤
          (Γ / 2) * (K_C1 / r₀ i) * (M_p + M_φ) := fun t ht ↦ by
        rw [Set.uIoc_of_le Real.two_pi_pos.le] at ht
        replace ht := Set.Ioc_subset_Icc_self ht
        rw [Real.norm_eq_abs]
        have hdiff : g₁ t - g₂ t = -(γ / 2) * (C_traj t - C_ref t) * pf t := by
          dsimp [g₁, g₂]; ring
        have hS_le : Real.sqrt (a i) ≤ B_S := by
          fin_cases i <;> [exact le_max_left _ _; exact le_max_right _ _]
        have hC_lip := asymmetricCosine_traj_ref_diff_le (h i) hS_le (hq_est t ht i).2.2 rfl
        have hpf_le : |pf t| ≤ M_p + M_φ :=
          (abs_sub _ _).trans (add_le_add (hp_all i t) (hφ_all i _))
        rw [hdiff, abs_mul, abs_mul, abs_neg, abs_of_nonneg (div_nonneg hγ_nn zero_le_two)]
        gcongr
      have hnrm := intervalIntegral.norm_integral_le_of_norm_le_const hbd
      rw [Real.norm_eq_abs, sub_zero, abs_of_pos Real.two_pi_pos] at hnrm
      have hmul_eq : (Γ / 2) * (K_C1 / r₀ i) * (M_p + M_φ) * (2 * Real.pi) =
          K_G2 / r₀ i := by dsimp [K_G2]; ring
      exact (hnrm.trans_eq hmul_eq).trans_lt (hKG_lt i).2
    have hCref_bdd : ∀ t ∈ Set.Icc (0 : ℝ) (2 * Real.pi), |C_ref t| ≤ B_C := fun t _ ↦ by
      have hi := abs_asymmetricCosine_le (h i) (θ₀ i / (n : ℝ) + t)
      fin_cases i <;> [exact hi.trans (le_max_left _ _); exact hi.trans (le_max_right _ _)]
    have hCnext_lip : ∀ t ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
        |asymmetricCosine n (a (i + 1)) (b (i + 1)) ((q t).1 (i + 1) / (n : ℝ)) -
          asymmetricCosine n (a (i + 1)) (b (i + 1)) (θ₀ (i + 1) / (n : ℝ) + t)| ≤
          K_C1 / r₀ (i + 1) := fun t ht ↦ by
      have hS_le : Real.sqrt (a (i + 1)) ≤ B_S := by
        fin_cases i <;> [exact le_max_right _ _; exact le_max_left _ _]
      exact asymmetricCosine_traj_ref_diff_le (h (i + 1)) hS_le (hq_est t ht (i + 1)).2.2 rfl
    have hcp_lt :
        |(∫ t in (0 : ℝ)..(2 * Real.pi),
            C_ref t * φ i (asymmetricGamma n (a (i + 1)) * (q t).2 (i + 1) *
              asymmetricCosine n (a (i + 1)) (b (i + 1)) ((q t).1 (i + 1) / (n : ℝ)))) -
          (φ_inf i * (∫ t in asymmetricPosSet n (a (i + 1)) (b (i + 1)) (θ₀ (i + 1)), C_ref t) +
            (-φ_inf i) *
              (∫ t in asymmetricNegSet n (a (i + 1)) (b (i + 1)) (θ₀ (i + 1)), C_ref t))| <
          ε' := by
      fin_cases i
      · exact hcp0 C_ref (θ₀ 1) (r₀ 1) (fun t ↦ (q t).1 1) (fun t ↦ (q t).2 1) (hcp_ge 0)
          hCref_cont hCref_bdd (hq1_cont 1) (hq2_cont 1) (fun t ht ↦ (hq_est t ht 1).1) hCnext_lip
      · exact hcp1 C_ref (θ₀ 0) (r₀ 0) (fun t ↦ (q t).1 0) (fun t ↦ (q t).2 0) (hcp_ge 1)
          hCref_cont hCref_bdd (hq1_cont 0) (hq2_cont 0) (fun t ht ↦ (hq_est t ht 0).1) hCnext_lip
    have hI3_lt :
        |(γ / 2) * ((∫ t in (0 : ℝ)..(2 * Real.pi),
            C_ref t * φ i (asymmetricGamma n (a (i + 1)) * (q t).2 (i + 1) *
              asymmetricCosine n (a (i + 1)) (b (i + 1)) ((q t).1 (i + 1) / (n : ℝ)))) -
          (φ_inf i * (∫ t in asymmetricPosSet n (a (i + 1)) (b (i + 1)) (θ₀ (i + 1)), C_ref t) +
            (-φ_inf i) *
              (∫ t in asymmetricNegSet n (a (i + 1)) (b (i + 1)) (θ₀ (i + 1)), C_ref t)))| <
          ε / 6 := by
      rw [abs_mul, abs_of_nonneg (div_nonneg hγ_nn zero_le_two)]
      have hγ_lt : γ / 2 < Γ / 2 + 1 := by linarith
      have hmul :
          (γ / 2) * |(∫ t in (0 : ℝ)..(2 * Real.pi),
              C_ref t * φ i (asymmetricGamma n (a (i + 1)) * (q t).2 (i + 1) *
                asymmetricCosine n (a (i + 1)) (b (i + 1)) ((q t).1 (i + 1) / (n : ℝ)))) -
            (φ_inf i *
                (∫ t in asymmetricPosSet n (a (i + 1)) (b (i + 1)) (θ₀ (i + 1)), C_ref t) +
              (-φ_inf i) *
                (∫ t in asymmetricNegSet n (a (i + 1)) (b (i + 1)) (θ₀ (i + 1)), C_ref t))| <
            (Γ / 2 + 1) * ε' := by
        rcases eq_or_lt_of_le (div_nonneg hγ_nn zero_le_two) with h0 | hpos
        · rw [← h0, zero_mul]; positivity
        · exact (mul_lt_mul_of_pos_left hcp_lt hpos).trans
            (mul_lt_mul_of_pos_right hγ_lt hε')
      refine hmul.trans_eq ?_
      dsimp [ε']
      have hΓ1 : Γ / 2 + 1 ≠ 0 := by positivity
      field_simp [hΓ1]
    rw [hdecomp]
    have h12 :
        |(∫ t in (0 : ℝ)..(2 * Real.pi), (g₀ t - g₁ t)) +
            ∫ t in (0 : ℝ)..(2 * Real.pi), (g₁ t - g₂ t)| < ε / 6 + ε / 6 :=
      (abs_add_le _ _).trans_lt (add_lt_add hI1_lt hI2_lt)
    exact ((abs_add_le _ _).trans_lt (add_lt_add h12 hI3_lt)).trans_eq (by ring)
  exact norm_toLp_lt_of_coords_lt_half (hcoord 0) (hcoord 1)

/-- Uniform asymptotic decay `lim_{min (r₀ 0) (r₀ 1) → +∞} ‖poincareRemainderF θ₀ r₀‖ = 0`
(`\label{proof3}`, `\label{stime-resti}`). -/
theorem tendsto_poincareRemainderF
    {n : ℕ} {a b : Fin 2 → ℝ} (h : ∀ i, IsResonantPair n (a i) (b i))
    {φ : Fin 2 → ℝ → ℝ} {φ_inf : Fin 2 → ℝ} {p : Fin 2 → ℝ → ℝ}
    (hφ_lip : ∀ i, LocallyLipschitz (φ i))
    (hφ_bdd : ∀ i, ∃ M, ∀ u, |φ i u| ≤ M)
    (hp_cont : ∀ i, Continuous (p i))
    (hp_per : ∀ i, Function.Periodic (p i) (2 * Real.pi))
    (hφ_lim : ∀ i, Filter.Tendsto (φ i) Filter.atTop (nhds (φ_inf i)) ∧
      Filter.Tendsto (φ i) Filter.atBot (nhds (-φ_inf i)))
    (R_aa : ℝ) :
    ∀ ε > 0, ∃ R : ℝ, ∀ θ₀ r₀ : EuclideanSpace ℝ (Fin 2),
      R ≤ r₀ 0 → R ≤ r₀ 1 →
      ‖poincareRemainderF n a b φ φ_inf p R_aa θ₀ r₀‖ < ε := by
  obtain ⟨M_φ, M_p, C_r, K_θ, hM_φ, hM_p, hCr, hKθ, hφ_all, hp_all, R_ex, hR_ex, htraj⟩ :=
    exists_actionAngleFlow2Pi_uniform_bounds h hφ_lip hφ_bdd hp_cont hp_per
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (h 0).n_pos
  let Γ : ℝ := max (asymmetricGamma n (a 0)) (asymmetricGamma n (a 1))
  let B_S : ℝ := max (Real.sqrt (a 0)) (Real.sqrt (a 1))
  let L_S : ℝ := max (max (a 0) (Real.sqrt (a 0 * b 0))) (max (a 1) (Real.sqrt (a 1 * b 1)))
  have hΓ : 0 ≤ Γ := le_trans (asymmetricGamma_pos (h 0).n_pos (h 0).a_pos).le (le_max_left _ _)
  have hBS : 0 ≤ B_S := le_trans (Real.sqrt_nonneg _) (le_max_left _ _)
  have hLS : 0 ≤ L_S :=
    le_trans (le_max_of_le_left (h 0).a_pos.le) (le_max_left _ _)
  let K_C1 : ℝ := B_S * K_θ / (n : ℝ)
  let K_S1 : ℝ := L_S * K_θ / (n : ℝ)
  have hKC1 : 0 ≤ K_C1 := by positivity
  have hKS1 : 0 ≤ K_S1 := by positivity
  let K_F1 : ℝ := 2 * Real.pi * (Γ / (2 * (n : ℝ))) * K_S1 * (M_p + M_φ)
  have hKF1 : 0 ≤ K_F1 := by positivity
  intro ε hε
  let ε' : ℝ := ε / (4 * (Γ / (2 * (n : ℝ)) + 1))
  have hε' : 0 < ε' := by positivity
  have hcp_ex : ∀ i : Fin 2, ∃ R_cp > 0, ∀ (g : ℝ → ℝ) (θ_next r_next : ℝ)
      (θ_traj r_traj : ℝ → ℝ),
      R_cp ≤ r_next →
      ContinuousOn g (Set.Icc 0 (2 * Real.pi)) →
      (∀ t ∈ Set.Icc 0 (2 * Real.pi), |g t| ≤ B_S) →
      ContinuousOn θ_traj (Set.Icc 0 (2 * Real.pi)) →
      ContinuousOn r_traj (Set.Icc 0 (2 * Real.pi)) →
      (∀ t ∈ Set.Icc 0 (2 * Real.pi), r_next / 2 ≤ r_traj t) →
      (∀ t ∈ Set.Icc 0 (2 * Real.pi),
        |asymmetricCosine n (a (i + 1)) (b (i + 1)) (θ_traj t / (n : ℝ)) -
          asymmetricCosine n (a (i + 1)) (b (i + 1)) (θ_next / (n : ℝ) + t)| ≤
          K_C1 / r_next) →
      |(∫ t in (0 : ℝ)..(2 * Real.pi),
          g t * φ i (asymmetricGamma n (a (i + 1)) * r_traj t *
            asymmetricCosine n (a (i + 1)) (b (i + 1)) (θ_traj t / (n : ℝ)))) -
        (φ_inf i * (∫ t in asymmetricPosSet n (a (i + 1)) (b (i + 1)) θ_next, g t) +
          (-φ_inf i) * (∫ t in asymmetricNegSet n (a (i + 1)) (b (i + 1)) θ_next, g t))| <
        ε' := fun i ↦ by
    obtain ⟨C_meas, hC_meas, hsub⟩ := exists_measure_sublevel_asymmetricCosine_le (h (i + 1))
    exact norm_setIntegral_sub_const_lt (h (i + 1)) (hφ_lip i).continuous hM_φ (hφ_all i)
      (hφ_lim i) hC_meas hsub (asymmetricGamma n (a (i + 1))) K_C1 B_S
      (asymmetricGamma_pos (h (i + 1)).n_pos (h (i + 1)).a_pos) hKC1 hBS hε'
  obtain ⟨R_cp0, _, hcp0⟩ := hcp_ex 0
  obtain ⟨R_cp1, _, hcp1⟩ := hcp_ex 1
  let R : ℝ :=
    max (max R_aa R_ex) (max (4 * C_r + 1) (max (max R_cp0 R_cp1) (4 * K_F1 / ε + 1)))
  refine ⟨R, fun θ₀ r₀ hr0 hr1 ↦ ?_⟩
  have hRaa0 : R_aa ≤ r₀ 0 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hr0
  have hRaa1 : R_aa ≤ r₀ 1 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hr1
  have hRex0 : R_ex ≤ r₀ 0 := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hr0
  have hRex1 : R_ex ≤ r₀ 1 := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hr1
  have hCr0 : 4 * C_r ≤ r₀ 0 :=
    le_trans (by linarith [le_max_left (4 * C_r + 1) (max (max R_cp0 R_cp1) (4 * K_F1 / ε + 1))])
      ((le_max_right _ _).trans hr0)
  have hCr1 : 4 * C_r ≤ r₀ 1 :=
    le_trans (by linarith [le_max_left (4 * C_r + 1) (max (max R_cp0 R_cp1) (4 * K_F1 / ε + 1))])
      ((le_max_right _ _).trans hr1)
  have hcp_ge : ∀ i : Fin 2, (if i = 0 then R_cp0 else R_cp1) ≤ r₀ (i + 1) := fun i ↦ by
    have hmax : max R_cp0 R_cp1 ≤ R :=
      (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    fin_cases i <;> dsimp only <;> [exact (le_max_left _ _).trans (hmax.trans hr1);
      exact (le_max_right _ _).trans (hmax.trans hr0)]
  have hKF_lt : ∀ i : Fin 2, K_F1 / r₀ i < ε / 4 := fun i ↦ by
    have hr_i : R ≤ r₀ i := by fin_cases i <;> [exact hr0; exact hr1]
    have hmax : 4 * K_F1 / ε + 1 ≤ R :=
      (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have h41 : 4 * K_F1 / ε < r₀ i := by linarith
    have hr_pos : 0 < r₀ i := by
      have : 0 ≤ 4 * K_F1 / ε := by positivity
      linarith
    rw [div_lt_iff₀ hr_pos]
    have := (div_lt_iff₀ hε).mp h41
    linarith
  obtain ⟨hq0, hq_ode, hq_est⟩ := htraj θ₀ r₀ hRex0 hRex1 hCr0 hCr1
  let q := actionAngleFlow2Pi n a b φ p (θ₀, r₀)
  have hq_cont : ContinuousOn q (Set.Icc 0 (2 * Real.pi)) :=
    continuousOn_Icc_of_hasDerivAt hq_ode
  rw [poincareRemainderF_def]
  split_ifs with hcond
  swap
  · exact (hcond ⟨hRaa0, hRaa1⟩).elim
  have hcoord : ∀ i : Fin 2,
      |(q (2 * Real.pi)).2 i - r₀ i + planarJacobian (resonanceFun n a b φ_inf p) θ₀ i i| <
        ε / 2 := fun i ↦ by
    let I : Set ℝ := Set.Icc (0 : ℝ) (2 * Real.pi)
    have hq1_cont : ∀ j : Fin 2, ContinuousOn (fun t ↦ (q t).1 j) I := fun j ↦
      (PiLp.continuous_apply 2 _ j).comp_continuousOn (continuous_fst.comp_continuousOn hq_cont)
    have hq2_cont : ∀ j : Fin 2, ContinuousOn (fun t ↦ (q t).2 j) I := fun j ↦
      (PiLp.continuous_apply 2 _ j).comp_continuousOn (continuous_snd.comp_continuousOn hq_cont)
    let pf : ℝ → ℝ := fun t ↦
      p i t - φ i (asymmetricGamma n (a (i + 1)) * (q t).2 (i + 1) *
        asymmetricCosine n (a (i + 1)) (b (i + 1)) ((q t).1 (i + 1) / (n : ℝ)))
    let S_traj : ℝ → ℝ := fun t ↦ asymmetricSine n (a i) (b i) ((q t).1 i / (n : ℝ))
    let S_ref : ℝ → ℝ := fun t ↦ asymmetricSine n (a i) (b i) (θ₀ i / (n : ℝ) + t)
    have hpf_cont : ContinuousOn pf I :=
      (hp_cont i).continuousOn.sub <| (hφ_lip i).continuous.continuousOn.comp
        ((continuousOn_const.mul (hq2_cont (i + 1))).mul
          ((continuous_asymmetricCosine (h (i + 1))).continuousOn.comp
            ((hq1_cont (i + 1)).div_const _) (fun _ _ ↦ Set.mem_univ _)))
        (fun _ _ ↦ Set.mem_univ _)
    have hStraj_cont : ContinuousOn S_traj I :=
      (continuous_asymmetricSine (h i)).continuousOn.comp
        ((hq1_cont i).div_const _) (fun _ _ ↦ Set.mem_univ _)
    have hSref_cont : ContinuousOn S_ref I :=
      ((continuous_asymmetricSine (h i)).comp
        (continuous_const.add continuous_id)).continuousOn
    let γ := asymmetricGamma n (a i)
    have hγ_nn : 0 ≤ γ := (asymmetricGamma_pos (h i).n_pos (h i).a_pos).le
    have hγ_le : γ ≤ Γ := by fin_cases i <;> [exact le_max_left _ _; exact le_max_right _ _]
    let g₁ : ℝ → ℝ := fun t ↦ (γ / (2 * (n : ℝ))) * S_traj t * pf t
    let g₂ : ℝ → ℝ := fun t ↦ (γ / (2 * (n : ℝ))) * S_ref t * pf t
    have hg₁_int : IntervalIntegrable g₁ MeasureTheory.volume 0 (2 * Real.pi) :=
      ((continuousOn_const.mul hStraj_cont).mul hpf_cont).intervalIntegrable_of_Icc
        Real.two_pi_pos.le
    have hg₂_int : IntervalIntegrable g₂ MeasureTheory.volume 0 (2 * Real.pi) :=
      ((continuousOn_const.mul hSref_cont).mul hpf_cont).intervalIntegrable_of_Icc
        Real.two_pi_pos.le
    have hftc : (q (2 * Real.pi)).2 i - r₀ i = ∫ t in (0 : ℝ)..(2 * Real.pi), g₁ t := by
      let proj2 := (EuclideanSpace.proj (𝕜 := ℝ) i).comp
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)))
      have hf_deriv : ∀ t ∈ Set.uIcc 0 (2 * Real.pi),
          HasDerivAt (fun s ↦ (q s).2 i) (g₁ t) t := fun t ht ↦ by
        rw [Set.uIcc_of_le Real.two_pi_pos.le] at ht
        have hd : HasDerivAt (fun s ↦ (q s).2 i) ((actionAngleRHS n a b φ p t (q t)).2 i) t := by
          simpa [proj2, Function.comp_def] using proj2.hasFDerivAt.comp_hasDerivAt t (hq_ode t ht)
        refine hd.congr_deriv ?_
        rw [actionAngleRHS_snd_apply]
      have hres := intervalIntegral.integral_eq_sub_of_hasDerivAt hf_deriv hg₁_int
      have hq0_i : (q 0).2 i = r₀ i := congrArg (fun x ↦ x.2 i) hq0
      rw [hres, hq0_i]
    have hSp_int : IntervalIntegrable (fun t ↦ S_ref t * p i t)
        MeasureTheory.volume 0 (2 * Real.pi) :=
      (hSref_cont.mul (hp_cont i).continuousOn).intervalIntegrable_of_Icc Real.two_pi_pos.le
    have hSφ_int : IntervalIntegrable
        (fun t ↦ S_ref t * φ i (asymmetricGamma n (a (i + 1)) * (q t).2 (i + 1) *
          asymmetricCosine n (a (i + 1)) (b (i + 1)) ((q t).1 (i + 1) / (n : ℝ))))
        MeasureTheory.volume 0 (2 * Real.pi) :=
      (hSref_cont.mul ((hφ_lip i).continuous.continuousOn.comp
        ((continuousOn_const.mul (hq2_cont (i + 1))).mul
          ((continuous_asymmetricCosine (h (i + 1))).continuousOn.comp
            ((hq1_cont (i + 1)).div_const _) (fun _ _ ↦ Set.mem_univ _)))
        (fun _ _ ↦ Set.mem_univ _))).intervalIntegrable_of_Icc Real.two_pi_pos.le
    have hg₂_split :
        (∫ t in (0 : ℝ)..(2 * Real.pi), g₂ t) =
          (γ / (2 * (n : ℝ))) * (∫ t in (0 : ℝ)..(2 * Real.pi), S_ref t * p i t) -
            (γ / (2 * (n : ℝ))) * (∫ t in (0 : ℝ)..(2 * Real.pi),
              S_ref t * φ i (asymmetricGamma n (a (i + 1)) * (q t).2 (i + 1) *
                asymmetricCosine n (a (i + 1)) (b (i + 1)) ((q t).1 (i + 1) / (n : ℝ)))) := by
      have hid : (fun t ↦ g₂ t) = fun t ↦
          (γ / (2 * (n : ℝ))) * (S_ref t * p i t) -
            (γ / (2 * (n : ℝ))) * (S_ref t * φ i (asymmetricGamma n (a (i + 1)) *
              (q t).2 (i + 1) *
              asymmetricCosine n (a (i + 1)) (b (i + 1)) ((q t).1 (i + 1) / (n : ℝ)))) := by
        ext t; dsimp [g₂, pf]; ring
      rw [hid, intervalIntegral.integral_sub (hSp_int.const_mul _) (hSφ_int.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have hdecomp :
        (q (2 * Real.pi)).2 i - r₀ i + planarJacobian (resonanceFun n a b φ_inf p) θ₀ i i =
          (∫ t in (0 : ℝ)..(2 * Real.pi), (g₁ t - g₂ t)) -
            (γ / (2 * (n : ℝ))) * ((∫ t in (0 : ℝ)..(2 * Real.pi),
                S_ref t * φ i (asymmetricGamma n (a (i + 1)) * (q t).2 (i + 1) *
                  asymmetricCosine n (a (i + 1)) (b (i + 1)) ((q t).1 (i + 1) / (n : ℝ)))) -
              (φ_inf i * (∫ t in asymmetricPosSet n (a (i + 1)) (b (i + 1)) (θ₀ (i + 1)),
                  S_ref t) +
                (-φ_inf i) * (∫ t in asymmetricNegSet n (a (i + 1)) (b (i + 1)) (θ₀ (i + 1)),
                  S_ref t))) := by
      have hsub_eq : (q (2 * Real.pi)).2 i - r₀ i +
          planarJacobian (resonanceFun n a b φ_inf p) θ₀ i i =
          ((q (2 * Real.pi)).2 i - r₀ i) - (-planarJacobian (resonanceFun n a b φ_inf p) θ₀ i i) :=
        by ring
      rw [hsub_eq, hftc, intervalIntegral.integral_sub hg₁_int hg₂_int, hg₂_split,
        neg_planarJacobian_resonanceFun_diag_eq_setIntegral h φ_inf hp_cont θ₀ i]
      dsimp [γ, S_ref]
      ring
    have hJ1_lt : |∫ t in (0 : ℝ)..(2 * Real.pi), (g₁ t - g₂ t)| < ε / 4 := by
      have hr0i_pos : 0 < r₀ i := by
        fin_cases i
        · exact lt_of_lt_of_le (by linarith) hRex0
        · exact lt_of_lt_of_le (by linarith) hRex1
      have hbd : ∀ t ∈ Set.uIoc (0 : ℝ) (2 * Real.pi), ‖g₁ t - g₂ t‖ ≤
          (Γ / (2 * (n : ℝ))) * (K_S1 / r₀ i) * (M_p + M_φ) := fun t ht ↦ by
        rw [Set.uIoc_of_le Real.two_pi_pos.le] at ht
        replace ht := Set.Ioc_subset_Icc_self ht
        rw [Real.norm_eq_abs]
        have hdiff : g₁ t - g₂ t = (γ / (2 * (n : ℝ))) * (S_traj t - S_ref t) * pf t := by
          dsimp [g₁, g₂]; ring
        have hS_lip : |S_traj t - S_ref t| ≤ K_S1 / r₀ i := by
          have hdl := (lipschitzWith_asymmetricSine (h i)).dist_le_mul
            ((q t).1 i / (n : ℝ)) (θ₀ i / (n : ℝ) + t)
          simp only [Real.dist_eq] at hdl
          have harg_eq : (q t).1 i / (n : ℝ) - (θ₀ i / (n : ℝ) + t) =
              ((q t).1 i - (θ₀ i + (n : ℝ) * t)) / (n : ℝ) := by
            field_simp [hn_pos.ne']
          rw [harg_eq, abs_div, show |(n : ℝ)| = (n : ℝ) from abs_of_pos hn_pos] at hdl
          have hL_le : max (a i) (Real.sqrt (a i * b i)) ≤ L_S := by
            fin_cases i <;> [exact le_max_left _ _; exact le_max_right _ _]
          have hL_nn : 0 ≤ max (a i) (Real.sqrt (a i * b i)) :=
            le_max_of_le_left (h i).a_pos.le
          have hdiv := div_le_div_of_nonneg_right (hq_est t ht i).2.2 hn_pos.le
          have hdiv_nn : 0 ≤ (K_θ / r₀ i) / (n : ℝ) :=
            div_nonneg (div_nonneg hKθ hr0i_pos.le) hn_pos.le
          calc
            |S_traj t - S_ref t| ≤
                max (a i) (Real.sqrt (a i * b i)) * ((K_θ / r₀ i) / (n : ℝ)) :=
              hdl.trans (mul_le_mul_of_nonneg_left hdiv hL_nn)
            _ ≤ L_S * ((K_θ / r₀ i) / (n : ℝ)) := mul_le_mul_of_nonneg_right hL_le hdiv_nn
            _ = K_S1 / r₀ i := by dsimp [K_S1]; ring
        have hpf_le : |pf t| ≤ M_p + M_φ :=
          (abs_sub _ _).trans (add_le_add (hp_all i t) (hφ_all i _))
        rw [hdiff, abs_mul, abs_mul, abs_of_nonneg (div_nonneg hγ_nn (by positivity))]
        have hΓ_nn : 0 ≤ (Γ / (2 * (n : ℝ))) * (K_S1 / r₀ i) :=
          mul_nonneg (div_nonneg hΓ (by positivity)) (div_nonneg hKS1 hr0i_pos.le)
        exact mul_le_mul
          (mul_le_mul (div_le_div_of_nonneg_right hγ_le (by positivity))
            hS_lip (abs_nonneg _) (div_nonneg hΓ (by positivity)))
          hpf_le (abs_nonneg _) hΓ_nn
      have hnrm := intervalIntegral.norm_integral_le_of_norm_le_const hbd
      rw [Real.norm_eq_abs, sub_zero, abs_of_pos Real.two_pi_pos] at hnrm
      have hmul_eq : (Γ / (2 * (n : ℝ))) * (K_S1 / r₀ i) * (M_p + M_φ) * (2 * Real.pi) =
          K_F1 / r₀ i := by dsimp [K_F1]; ring
      exact (hnrm.trans_eq hmul_eq).trans_lt (hKF_lt i)
    have hSref_bdd : ∀ t ∈ Set.Icc (0 : ℝ) (2 * Real.pi), |S_ref t| ≤ B_S := fun t _ ↦ by
      have hi := abs_asymmetricSine_le (h i) (θ₀ i / (n : ℝ) + t)
      fin_cases i <;> [exact hi.trans (le_max_left _ _); exact hi.trans (le_max_right _ _)]
    have hCnext_lip : ∀ t ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
        |asymmetricCosine n (a (i + 1)) (b (i + 1)) ((q t).1 (i + 1) / (n : ℝ)) -
          asymmetricCosine n (a (i + 1)) (b (i + 1)) (θ₀ (i + 1) / (n : ℝ) + t)| ≤
          K_C1 / r₀ (i + 1) := fun t ht ↦ by
      have hS_le : Real.sqrt (a (i + 1)) ≤ B_S := by
        fin_cases i <;> [exact le_max_right _ _; exact le_max_left _ _]
      exact asymmetricCosine_traj_ref_diff_le (h (i + 1)) hS_le (hq_est t ht (i + 1)).2.2 rfl
    have hcp_lt :
        |(∫ t in (0 : ℝ)..(2 * Real.pi),
            S_ref t * φ i (asymmetricGamma n (a (i + 1)) * (q t).2 (i + 1) *
              asymmetricCosine n (a (i + 1)) (b (i + 1)) ((q t).1 (i + 1) / (n : ℝ)))) -
          (φ_inf i * (∫ t in asymmetricPosSet n (a (i + 1)) (b (i + 1)) (θ₀ (i + 1)), S_ref t) +
            (-φ_inf i) *
              (∫ t in asymmetricNegSet n (a (i + 1)) (b (i + 1)) (θ₀ (i + 1)), S_ref t))| <
          ε' := by
      fin_cases i
      · exact hcp0 S_ref (θ₀ 1) (r₀ 1) (fun t ↦ (q t).1 1) (fun t ↦ (q t).2 1) (hcp_ge 0)
          hSref_cont hSref_bdd (hq1_cont 1) (hq2_cont 1) (fun t ht ↦ (hq_est t ht 1).1) hCnext_lip
      · exact hcp1 S_ref (θ₀ 0) (r₀ 0) (fun t ↦ (q t).1 0) (fun t ↦ (q t).2 0) (hcp_ge 1)
          hSref_cont hSref_bdd (hq1_cont 0) (hq2_cont 0) (fun t ht ↦ (hq_est t ht 0).1) hCnext_lip
    have hJ2_lt :
        |(γ / (2 * (n : ℝ))) * ((∫ t in (0 : ℝ)..(2 * Real.pi),
            S_ref t * φ i (asymmetricGamma n (a (i + 1)) * (q t).2 (i + 1) *
              asymmetricCosine n (a (i + 1)) (b (i + 1)) ((q t).1 (i + 1) / (n : ℝ)))) -
          (φ_inf i * (∫ t in asymmetricPosSet n (a (i + 1)) (b (i + 1)) (θ₀ (i + 1)), S_ref t) +
            (-φ_inf i) *
              (∫ t in asymmetricNegSet n (a (i + 1)) (b (i + 1)) (θ₀ (i + 1)), S_ref t)))| <
          ε / 4 := by
      rw [abs_mul, abs_of_nonneg (div_nonneg hγ_nn (by positivity))]
      have hγ_lt : γ / (2 * (n : ℝ)) < Γ / (2 * (n : ℝ)) + 1 := by
        have : γ / (2 * (n : ℝ)) ≤ Γ / (2 * (n : ℝ)) :=
          div_le_div_of_nonneg_right hγ_le (by positivity)
        linarith
      have hmul :
          (γ / (2 * (n : ℝ))) * |(∫ t in (0 : ℝ)..(2 * Real.pi),
              S_ref t * φ i (asymmetricGamma n (a (i + 1)) * (q t).2 (i + 1) *
                asymmetricCosine n (a (i + 1)) (b (i + 1)) ((q t).1 (i + 1) / (n : ℝ)))) -
            (φ_inf i *
                (∫ t in asymmetricPosSet n (a (i + 1)) (b (i + 1)) (θ₀ (i + 1)), S_ref t) +
              (-φ_inf i) *
                (∫ t in asymmetricNegSet n (a (i + 1)) (b (i + 1)) (θ₀ (i + 1)), S_ref t))| <
            (Γ / (2 * (n : ℝ)) + 1) * ε' := by
        rcases eq_or_lt_of_le (div_nonneg hγ_nn (show (0 : ℝ) ≤ 2 * (n : ℝ) by positivity)) with
            h0 | hpos
        · rw [← h0, zero_mul]; positivity
        · exact (mul_lt_mul_of_pos_left hcp_lt hpos).trans
            (mul_lt_mul_of_pos_right hγ_lt hε')
      refine hmul.trans_eq ?_
      dsimp [ε']
      have hΓ1 : Γ / (2 * (n : ℝ)) + 1 ≠ 0 := by positivity
      field_simp [hΓ1]
    rw [hdecomp]
    exact ((abs_sub _ _).trans_lt (add_lt_add hJ1_lt hJ2_lt)).trans_eq (by ring)
  exact norm_toLp_lt_of_coords_lt_half (hcoord 0) (hcoord 1)

end Papers.arxiv_2103_06699

end

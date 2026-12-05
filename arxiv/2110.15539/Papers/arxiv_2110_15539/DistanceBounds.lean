module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seung-Yeal Ha, Hansol Park, Seoyeon Yang,
   "Relaxation dynamics of SIR-flocks with random epidemic states", arXiv:2110.15539 (v1),
   https://arxiv.org/abs/2110.15539. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2110_15539.DistanceLowerBounds

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Basic.Real.Basic
import Mathlib.Topology.Order.Lattice

/-!
# Quantitative Relative Distance Bounds for the SIR-Flock Model

Formalizes Section 5.2 (`\label{sec:5.2}`, Lemma `\ref{L5.4}`) and the full statement of
Theorem `\ref{T5.1}` of Ha, Park, and Yang (`arXiv:2110.15539v1`), together with sharpness when
`κ₂ = 0`:

- `lemma_5_4_ode_upper`: uniform positive upper bound `max (y 0) ((b / a) ^ (1 / (q - p)))` for
  solutions of `y' ≤ -a y ^ (-p) + b y ^ (-q)` (`\label{L5.4}`, `SIR.tex` lines 1044–1069).
- `theorem_5_1_upper_of_kappa2_pos`: uniform upper bound `δ_∞ > 0` on `maxDist (x t)` for any
  global classical solution with `0 < P.κ₂`, proved via a subset-cut Lyapunov functional around the
  conserved spatial center of mass.
- `theorem_5_1`: combined lower and upper pairwise relative distance bounds (`\label{T5.1}`,
  `SIR.tex` lines 844–867).
- `counterexample_zero_kappa2_unbounded`: explicit `N = 2, d = 1` global classical solution with
  `P.κ₂ = 0, P.κ₃ = 1` whose diameter `maxDist (x t) = 2 √(1 + t / 2)` grows without bound, showing
  that `0 < P.κ₂` is necessary for boundedness of `maxDist`.

## Main declarations

- `Papers.arxiv_2110_15539.lemma_5_4_ode_upper`
- `Papers.arxiv_2110_15539.theorem_5_1_upper_of_kappa2_pos`
- `Papers.arxiv_2110_15539.theorem_5_1`
- `Papers.arxiv_2110_15539.counterexample_zero_kappa2_unbounded`
-/

public section

namespace Papers.arxiv_2110_15539

open Filter Set Topology
open scoped BigOperators RealInnerProductSpace

/-! ### Tilted-Maximum Barrier Lemma on `[0, ∞)` and Lemma 5.4 -/

private lemma continuousOn_finset_sup' {ι : Type*} (S : Finset ι) (hS : S.Nonempty)
    {f : ι → ℝ → ℝ} {s : Set ℝ} (hf : ∀ α ∈ S, ContinuousOn (f α) s) :
    ContinuousOn (fun t ↦ S.sup' hS (fun α ↦ f α t)) s := by
  classical
  induction hS using Finset.Nonempty.cons_induction with
  | singleton a =>
      have hfn : (fun t ↦ ({a} : Finset ι).sup' (Finset.singleton_nonempty a) (fun α ↦ f α t)) =
          f a := by ext t; exact Finset.sup'_singleton (f := fun α ↦ f α t)
      rw [hfn]; exact hf a (Finset.mem_singleton_self a)
  | cons a T ha hT ih =>
      have hfn : (fun t ↦ (Finset.cons a T ha).sup' (Finset.cons_nonempty ha) (fun α ↦ f α t)) =
          fun t ↦ max (f a t) (T.sup' hT (fun α ↦ f α t)) := by
        ext t; exact Finset.sup'_cons (H := hT) (f := fun α ↦ f α t)
      rw [hfn]
      exact (hf a (Finset.mem_cons_self a T)).sup
        (ih fun α hα ↦ hf α (Finset.mem_cons_of_mem hα))

private lemma sup_le_of_deriv_nonpos_Ici {ι : Type*} {S : Finset ι} (hS : S.Nonempty)
    {f f' : ι → ℝ → ℝ} {B : ℝ} (hf_cont : ∀ α ∈ S, ContinuousOn (f α) (Ici 0))
    (hB0 : S.sup' hS (fun α ↦ f α 0) ≤ B)
    (hf_deriv : ∀ s > 0, ∀ α ∈ S, f α s = S.sup' hS (fun β ↦ f β s) → B < f α s →
      HasDerivAt (f α) (f' α s) s ∧ f' α s ≤ 0) :
    ∀ t ≥ 0, S.sup' hS (fun α ↦ f α t) ≤ B := by
  let G : ℝ → ℝ := fun s ↦ S.sup' hS (fun α ↦ f α s)
  have hG_cont : ContinuousOn G (Ici 0) := continuousOn_finset_sup' S hS hf_cont
  intro t₀ ht₀; by_contra hgt₀
  have hGt₀ : B < G t₀ := not_le.mp hgt₀
  have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀ fun h0 ↦ by subst h0; linarith
  let η : ℝ := (G t₀ - B) / (2 * t₀)
  have hη_pos : 0 < η := div_pos (sub_pos.mpr hGt₀) (mul_pos two_pos ht₀_pos)
  let g : ℝ → ℝ := fun s ↦ G s - η * s
  have hg_cont : ContinuousOn g (Icc 0 t₀) :=
    (hG_cont.mono Icc_subset_Ici_self).sub (continuousOn_const.mul continuousOn_id)
  obtain ⟨s_star, hs_icc, hs_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, ht₀_pos.le⟩ hg_cont
  have hgt₀_gt : B < g t₀ := by
    dsimp only [g, η]
    linarith [show G t₀ - (G t₀ - B) / (2 * t₀) * t₀ = (G t₀ + B) / 2 by
      field_simp [ht₀_pos.ne']; ring]
  have hgs_gt : B < g s_star := hgt₀_gt.trans_le (hs_max ⟨ht₀_pos.le, le_rfl⟩)
  have hs_pos : 0 < s_star := lt_of_le_of_ne hs_icc.1 fun h0 ↦ by
    have hg0 : g 0 ≤ B := by dsimp only [g, G]; simpa using hB0
    rw [← h0] at hgs_gt; linarith
  have hGs_gt : B < G s_star := by
    dsimp only [g] at hgs_gt; linarith [mul_nonneg hη_pos.le hs_pos.le]
  obtain ⟨α, hα, hf_eq⟩ := Finset.exists_mem_eq_sup' hS (fun β ↦ f β s_star)
  obtain ⟨hd_α, hf'_np⟩ := hf_deriv s_star hs_pos α hα hf_eq.symm (hf_eq ▸ hGs_gt)
  let h : ℝ → ℝ := fun s ↦ f α s - η * s
  have hd_h : HasDerivAt h (f' α s_star - η) s_star :=
    (hd_α.sub ((hasDerivAt_id s_star).const_mul η)).congr_deriv (by ring)
  have hev_neg : ∀ᶠ s in 𝓝[<] s_star, slope h s_star s < 0 :=
    ((hasDerivAt_iff_tendsto_slope.mp hd_h).mono_left
      (nhdsWithin_mono s_star fun s (hs : s ∈ Iio s_star) ↦ ne_of_lt hs)).eventually
        (Iio_mem_nhds (by linarith))
  have hev_nn : ∀ᶠ s in 𝓝[<] s_star, 0 ≤ slope h s_star s := by
    filter_upwards [Ioo_mem_nhdsLT hs_pos] with s hs
    rcases mem_Ioo.mp hs with ⟨hs0, hss⟩
    have hle : h s ≤ h s_star := by
      calc f α s - η * s ≤ G s - η * s :=
            sub_le_sub_right (Finset.le_sup' (fun β ↦ f β s) hα) _
        _ ≤ g s_star := hs_max ⟨hs0.le, hss.le.trans hs_icc.2⟩
        _ = h s_star := by dsimp only [g, G, h]; rw [hf_eq]
    rw [slope_def_field]
    exact div_nonneg_of_nonpos (sub_nonpos.mpr hle) (sub_nonpos.mpr hss.le)
  obtain ⟨U, hU_open, hs_U, hU_sub⟩ := mem_nhdsWithin.mp (hev_neg.and hev_nn)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hU_open.mem_nhds hs_U)
  let s₀ := s_star - min (ε / 2) (s_star / 2)
  have hδ_pos : 0 < min (ε / 2) (s_star / 2) := lt_min (half_pos hε) (half_pos hs_pos)
  have hs₀_ball : s₀ ∈ Metric.ball s_star ε := by
    rw [Metric.mem_ball, dist_eq_norm, Real.norm_eq_abs]
    have hle : min (ε / 2) (s_star / 2) ≤ ε / 2 := min_le_left _ _
    rw [show s₀ - s_star = -(min (ε / 2) (s_star / 2)) by dsimp only [s₀]; ring, abs_neg,
      abs_of_pos hδ_pos]
    linarith
  have ⟨hlt, hge⟩ := hU_sub ⟨hball hs₀_ball, by dsimp only [s₀]; exact sub_lt_self s_star hδ_pos⟩
  linarith

/-- **Lemma 5.4 (`\label{L5.4}`, `SIR.tex` lines 1044–1069)**: If `y : ℝ → ℝ` is continuous on
`[0, ∞)`, differentiable on `(0, ∞)`, strictly positive on `[0, ∞)`, and satisfies
`y'(t) ≤ -a y(t)^(-p) + b y(t)^(-q)` for `t > 0` with `a, b > 0` and `p < q` (in particular
`0 ≤ p < q`), then `y(t) ≤ max (y 0) ((b / a) ^ (1 / (q - p)))` for all `t ≥ 0`. -/
theorem lemma_5_4_ode_upper {y : ℝ → ℝ} {a b p q : ℝ}
    (hy_cont : ContinuousOn y (Ici 0))
    (hy_diff : ∀ t > 0, DifferentiableAt ℝ y t)
    (hy_pos : ∀ t ≥ 0, 0 < y t)
    (ha : 0 < a) (hb : 0 < b) (hpq : p < q)
    (hy_ode : ∀ t > 0, deriv y t ≤ -a * y t ^ (-p) + b * y t ^ (-q)) :
    (∀ t ≥ 0, y t ≤ max (y 0) ((b / a) ^ (1 / (q - p)))) ∧
      ∃ δ > 0, ∀ t ≥ 0, y t ≤ δ := by
  let M := max (y 0) ((b / a) ^ (1 / (q - p)))
  have hM_pos : 0 < M := (hy_pos 0 le_rfl).trans_le (le_max_left _ _)
  have hS : ({()} : Finset Unit).Nonempty := Finset.singleton_nonempty ()
  have hub_sup := sup_le_of_deriv_nonpos_Ici hS (f := fun _ ↦ y) (f' := fun _ ↦ deriv y) (B := M)
    (fun _ _ ↦ hy_cont) (by simp [M]) fun s hs _ _ _ hgt ↦ by
      refine ⟨(hy_diff s hs).hasDerivAt, (hy_ode s hs).trans ?_⟩
      have hys_pos : 0 < y s := hy_pos s hs.le
      have hqp : 0 < q - p := sub_pos.mpr hpq
      have hys_gt : (b / a) ^ (1 / (q - p)) < y s := (le_max_right _ _).trans_lt hgt
      have hba : 0 < b / a := div_pos hb ha
      have hpow := Real.rpow_lt_rpow (Real.rpow_pos_of_pos hba _).le hys_gt hqp
      rw [← Real.rpow_mul hba.le, one_div_mul_cancel hqp.ne', Real.rpow_one] at hpow
      have hmul : b < a * y s ^ (q - p) := by
        have h := (div_lt_iff₀ ha).mp hpow; linarith
      have hfac : -a * y s ^ (-p) + b * y s ^ (-q) =
          y s ^ (-q) * (-(a * y s ^ (q - p)) + b) := by
        rw [mul_add, mul_neg, ← mul_assoc, mul_comm (y s ^ (-q)) a, mul_assoc,
          ← Real.rpow_add hys_pos]
        ring_nf
      rw [hfac]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.rpow_pos_of_pos hys_pos _).le (by linarith)
  have hub : ∀ t ≥ 0, y t ≤ M := fun t ht ↦ by simpa using hub_sup t ht
  exact ⟨hub, M, hM_pos, hub⟩

/-! ### Subset-Cut Lyapunov Proof of Uniform Diameter Upper Bound (`0 < P.κ₂`) -/

private def properCuts (N : ℕ) : Finset (Finset (Fin N)) :=
  Finset.univ.filter fun A ↦ 0 < A.card ∧ A.card < N

private lemma singleton_mem_properCuts {N : ℕ} (hN : 2 ≤ N) (i : Fin N) :
    ({i} : Finset (Fin N)) ∈ properCuts N := by
  simp only [properCuts, Finset.mem_filter, Finset.mem_univ, Finset.card_singleton, true_and]
  omega

private lemma inner_sub_cm_le_of_norm_eq_one {N d : ℕ} {P : FlockInteraction N} (hκ₂ : 0 < P.κ₂)
    {W₀ : Fin N → SIRCompartment} {x₀ : Fin N → EuclideanSpace ℝ (Fin d)}
    {W : ℝ → Fin N → SIRCompartment} {x : ℝ → Fin N → EuclideanSpace ℝ (Fin d)}
    (hSol : IsSIRFlockSolution P W₀ x₀ W x)
    {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) {t : ℝ} (ht : 0 ≤ t) (i₀ : Fin N) :
    let x_bar := ((N : ℝ)⁻¹) • ∑ k : Fin N, x₀ k
    let R_star := max 1 ((2 * P.κ₃ * P.Mr / (P.κ₂ * P.ε_a)) ^ (1 / (P.β - P.α)))
    ⟪x t i₀ - x_bar, u⟫ ≤ (∑ k : Fin N, ‖x₀ k - x_bar‖) + ((N : ℝ) - 1) * R_star := by
  intro x_bar R_star
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_two P.hN)
  have hR_ge1 : 1 ≤ R_star := le_max_left _ _
  have hR_pos : 0 < R_star := zero_lt_one.trans_le hR_ge1
  let z : ℝ → Fin N → ℝ := fun s k ↦ ⟪x s k - x_bar, u⟫
  have hz_sum : ∀ s ≥ 0, ∑ k : Fin N, z s k = 0 := fun s hs ↦ by
    dsimp only [z]
    rw [← sum_inner, Finset.sum_sub_distrib, (lemma_4_1 hSol).2.2 s hs, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ]
    dsimp only [x_bar]
    rw [smul_smul, mul_inv_cancel₀ hN_pos.ne', one_smul, sub_self, inner_zero_left]
  let pen : Finset (Fin N) → ℝ := fun A ↦ (A.card : ℝ) * ((N : ℝ) - A.card) * R_star
  let Φ : Finset (Fin N) → ℝ → ℝ := fun A s ↦ (∑ k ∈ A, z s k) - pen A
  have hcuts : (properCuts N).Nonempty := ⟨{i₀}, singleton_mem_properCuts P.hN i₀⟩
  let M₀ : ℝ := ∑ k : Fin N, ‖x₀ k - x_bar‖
  have hM₀_nn : 0 ≤ M₀ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hΦ0_le : (properCuts N).sup' hcuts (fun A ↦ Φ A 0) ≤ M₀ := by
    rw [Finset.sup'_le_iff]
    intro A hA
    have hpen_nn : 0 ≤ pen A := by
      dsimp only [pen]
      have hlt : (A.card : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hA).2.2.le
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hlt)) hR_pos.le
    have hsum_le : ∑ k ∈ A, z 0 k ≤ M₀ := by
      calc ∑ k ∈ A, z 0 k ≤ ∑ k ∈ A, ‖x 0 k - x_bar‖ := Finset.sum_le_sum fun k _ ↦ by
              have hcs := real_inner_le_norm (x 0 k - x_bar) u
              rwa [hu, mul_one] at hcs
        _ ≤ ∑ k : Fin N, ‖x 0 k - x_bar‖ :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ norm_nonneg _
        _ = M₀ := by rw [hSol.x_zero]
    dsimp only [Φ]; linarith
  let Φ' : Finset (Fin N) → ℝ → ℝ := fun A s ↦ ∑ k ∈ A, ⟪posDeriv P (W s) (x s) k, u⟫
  have hΦ_cont : ∀ A : Finset (Fin N), ContinuousOn (Φ A) (Ici 0) := fun A ↦ by
    have hsum_c : ContinuousOn (fun s ↦ ∑ k ∈ A, z s k) (Ici 0) := by
      classical
      induction A using Finset.induction_on with
      | empty => simp [continuousOn_const]
      | insert k B hk ih =>
          simp_rw [Finset.sum_insert hk]
          exact ((continuous_id.inner continuous_const).comp_continuousOn
            (((continuous_apply k).comp_continuousOn hSol.continuousOn_x).sub
              continuousOn_const)).add ih
    exact hsum_c.sub continuousOn_const
  have hub := sup_le_of_deriv_nonpos_Ici hcuts (fun A _ ↦ hΦ_cont A) hΦ0_le fun s hs A _ hA_sup
      hgt ↦ by
    have hd_A : HasDerivAt (Φ A) (Φ' A s) s := by
      simpa only [sub_zero] using (HasDerivAt.fun_sum fun k (_ : k ∈ A) ↦ by
        have hsub : HasDerivAt (fun τ ↦ x τ k - x_bar) (posDeriv P (W s) (x s) k) s := by
          simpa only [sub_zero] using (hSol.hasDerivAt_x hs k).sub_const x_bar
        simpa using hsub.inner ℝ (hasDerivAt_const s u)).sub_const (pen A)
    refine ⟨hd_A, ?_⟩
    have hΦA_pos : 0 < Φ A s := hM₀_nn.trans_lt hgt
    have hΦ_any : ∀ B : Finset (Fin N), Φ B s ≤ Φ A s := fun B ↦ by
      by_cases hb0 : B.card = 0
      · rw [Finset.card_eq_zero.mp hb0]; dsimp only [Φ, pen] at hΦA_pos ⊢; simp; linarith
      · by_cases hbN : B.card = N
        · have hBu : B = Finset.univ :=
            Finset.eq_univ_of_card B (by simpa [Fintype.card_fin] using hbN)
          rw [hBu]; dsimp only [Φ, pen]
          rw [hz_sum s hs.le, Finset.card_univ, Fintype.card_fin, sub_self, mul_zero, zero_mul,
            sub_zero]
          exact hΦA_pos.le
        · have hltN : B.card < N := lt_of_le_of_ne
            (by simpa [Fintype.card_fin] using Finset.card_le_univ B) hbN
          have hBm : B ∈ properCuts N :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ B, Nat.pos_of_ne_zero hb0, hltN⟩
          exact (Finset.le_sup' (fun C ↦ Φ C s) hBm).trans_eq hA_sup.symm
    have hgap : ∀ i ∈ A, ∀ j ∉ A, 2 * R_star ≤ z s i - z s j := fun i hi j hj ↦ by
      classical
      have hins := hΦ_any (insert j A)
      have hera := hΦ_any (A.erase i)
      dsimp only [Φ, pen] at hins hera
      rw [Finset.sum_insert hj, Finset.card_insert_of_notMem hj, Nat.cast_add, Nat.cast_one]
        at hins
      have hcard_er : ((A.erase i).card : ℝ) = (A.card : ℝ) - 1 := by
        have hposA : 1 ≤ A.card := Finset.card_pos.mpr ⟨i, hi⟩
        rw [Finset.card_erase_of_mem hi, Nat.cast_sub hposA, Nat.cast_one]
      have hsum_er : ∑ k ∈ A.erase i, z s k = (∑ k ∈ A, z s k) - z s i := by
        rw [← Finset.add_sum_erase A (fun k ↦ z s k) hi]; ring
      rw [hsum_er, hcard_er] at hera
      linarith [show ((A.card : ℝ) + 1) * ((N : ℝ) - ((A.card : ℝ) + 1)) * R_star =
          (A.card : ℝ) * ((N : ℝ) - A.card) * R_star + ((N : ℝ) - 2 * A.card - 1) * R_star
          by ring,
        show ((A.card : ℝ) - 1) * ((N : ℝ) - ((A.card : ℝ) - 1)) * R_star =
          (A.card : ℝ) * ((N : ℝ) - A.card) * R_star - ((N : ℝ) - 2 * A.card + 1) * R_star
          by ring]
    classical
    let w : Fin N → Fin N → ℝ := fun i k ↦ if i = k then 0 else
      (P.κ₂ / (N : ℝ)) * attrWeight P.ε_a (W s i) (W s k) * ‖x s k - x s i‖ ^ (-P.α) -
        (P.κ₃ / (N : ℝ)) * repWeight P.ε_r (W s i) (W s k) * ‖x s k - x s i‖ ^ (-P.β)
    have hw_symm : ∀ i k, w i k = w k i := fun i k ↦ by
      by_cases hik : i = k
      · subst hik; rfl
      · simp only [w, hik, Ne.symm hik, ↓reduceIte, attrWeight_comm, repWeight_comm, norm_sub_rev]
    have hpos_w : ∀ i, posDeriv P (W s) (x s) i = ∑ k : Fin N, w i k • (x s k - x s i) := fun i ↦ by
      rw [posDeriv_eq_sub, ← Finset.add_sum_erase Finset.univ
        (fun k ↦ w i k • (x s k - x s i)) (Finset.mem_univ i)]
      simp only [w, ↓reduceIte, zero_smul, zero_add]
      rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      simp only [(Finset.ne_of_mem_erase hk).symm, ↓reduceIte, sub_smul, smul_smul]
      congr 2 <;> ring
    have hexp : Φ' A s = (∑ i ∈ A, ∑ k ∈ A, w i k * ⟪x s k - x s i, u⟫) +
        ∑ i ∈ A, ∑ k ∈ Aᶜ, w i k * ⟪x s k - x s i, u⟫ := by
      dsimp only [Φ']; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hpos_w, sum_inner, ← Finset.sum_add_sum_compl A]
      congr 1
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [inner_smul_left, RCLike.conj_to_real]
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [inner_smul_left, RCLike.conj_to_real]
    have hint_zero : ∑ i ∈ A, ∑ k ∈ A, w i k * ⟪x s k - x s i, u⟫ = 0 := by
      have hneg : (∑ i ∈ A, ∑ k ∈ A, w i k * ⟪x s k - x s i, u⟫) +
          (∑ i ∈ A, ∑ k ∈ A, w i k * ⟪x s k - x s i, u⟫) = 0 := by
        conv_lhs => rhs; rw [Finset.sum_comm]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        rw [hw_symm k i, show x s i - x s k = -(x s k - x s i) by abel, inner_neg_left]; ring
      linarith
    rw [hexp, hint_zero, zero_add]
    refine Finset.sum_nonpos fun i hi ↦ Finset.sum_nonpos fun j hjc ↦ ?_
    have hj : j ∉ A := Finset.mem_compl.mp hjc
    have hij : i ≠ j := fun heq ↦ hj (heq ▸ hi)
    have hzj_i : ⟪x s j - x s i, u⟫ = -(z s i - z s j) := by
      dsimp only [z]; rw [← inner_sub_left, show (x s i - x_bar) - (x s j - x_bar) =
        -(x s j - x s i) by abel, inner_neg_left]; ring
    have hgap_ij := hgap i hi j hj
    have hd_ge : 2 * R_star ≤ ‖x s j - x s i‖ := by
      have hcs := real_inner_le_norm (x s i - x s j) u
      rw [hu, mul_one, norm_sub_rev] at hcs
      have heq : ⟪x s i - x s j, u⟫ = z s i - z s j := by
        dsimp only [z]; rw [← inner_sub_left]; congr 1; abel
      linarith
    set d_ij := ‖x s j - x s i‖
    have hd_pos : 0 < d_ij := (mul_pos two_pos hR_pos).trans_le hd_ge
    have hd_ge_R : R_star ≤ d_ij := by linarith
    have hw_nn : 0 ≤ w i j := by
      simp only [w, hij, ↓reduceIte]
      have ha_lb : (P.κ₂ * P.ε_a / (N : ℝ)) * d_ij ^ (-P.α) ≤
          (P.κ₂ / (N : ℝ)) * attrWeight P.ε_a (W s i) (W s j) * d_ij ^ (-P.α) := by
        have hwa : P.ε_a ≤ attrWeight P.ε_a (W s i) (W s j) :=
          (attrWeight_mem_Icc (hSol.mem_simplex hs.le i) (hSol.mem_simplex hs.le j)).1
        have h1 := mul_le_mul_of_nonneg_left hwa (div_nonneg hκ₂.le hN_pos.le)
        have h2 := mul_le_mul_of_nonneg_right h1 (Real.rpow_pos_of_pos hd_pos (-P.α)).le
        simpa only [div_mul_eq_mul_div] using h2
      have hr_ub : (P.κ₃ / (N : ℝ)) * repWeight P.ε_r (W s i) (W s j) * d_ij ^ (-P.β) ≤
          (P.κ₂ * P.ε_a / (2 * (N : ℝ))) * d_ij ^ (-P.α) := by
        have hMr_le : repWeight P.ε_r (W s i) (W s j) ≤ P.Mr :=
          P.Mr_def ▸ (repWeight_mem_Icc (hSol.mem_simplex hs.le i) (hSol.mem_simplex hs.le j)).2
        have h1 : (P.κ₃ / (N : ℝ)) * repWeight P.ε_r (W s i) (W s j) * d_ij ^ (-P.β) ≤
            (P.κ₃ * P.Mr / (N : ℝ)) * d_ij ^ (-P.β) :=
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hMr_le (div_nonneg P.hκ₃ hN_pos.le))
            (Real.rpow_pos_of_pos hd_pos _).le).trans_eq (by ring)
        by_cases hκ₃0 : P.κ₃ = 0
        · simp only [hκ₃0, zero_div, zero_mul]
          exact mul_nonneg (div_nonneg (mul_nonneg hκ₂.le P.hε_a.le)
            (mul_nonneg zero_le_two hN_pos.le)) (Real.rpow_pos_of_pos hd_pos (-P.α)).le
        · have hκ₃_pos : 0 < P.κ₃ := lt_of_le_of_ne P.hκ₃ (Ne.symm hκ₃0)
          have hMr_pos : 0 < P.Mr := P.Mr_pos
          have hεa_pos : 0 < P.ε_a := P.hε_a
          have hq : 0 < 2 * P.κ₃ * P.Mr / (P.κ₂ * P.ε_a) := by positivity
          have hR_ge : (2 * P.κ₃ * P.Mr / (P.κ₂ * P.ε_a)) ^ (1 / (P.β - P.α)) ≤ d_ij :=
            (le_max_right _ _).trans hd_ge_R
          have hpow := Real.rpow_le_rpow (Real.rpow_pos_of_pos hq _).le hR_ge P.β_sub_α_pos.le
          rw [← Real.rpow_mul hq.le, one_div_mul_cancel P.β_sub_α_pos.ne', Real.rpow_one] at hpow
          have hmul : P.κ₃ * P.Mr ≤ (P.κ₂ * P.ε_a / 2) * d_ij ^ (P.β - P.α) := by
            have h := (div_le_iff₀ (mul_pos hκ₂ hεa_pos)).mp hpow; linarith
          have h2 := mul_le_mul_of_nonneg_right hmul (Real.rpow_pos_of_pos hd_pos (-P.β)).le
          rw [mul_assoc (P.κ₂ * P.ε_a / 2), ← Real.rpow_add hd_pos,
            show P.β - P.α + -P.β = -P.α by ring] at h2
          have h3 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hN_pos.le)
          calc (P.κ₃ / (N : ℝ)) * repWeight P.ε_r (W s i) (W s j) * d_ij ^ (-P.β)
              ≤ (P.κ₃ * P.Mr / (N : ℝ)) * d_ij ^ (-P.β) := h1
            _ = (N : ℝ)⁻¹ * (P.κ₃ * P.Mr * d_ij ^ (-P.β)) := by ring
            _ ≤ (N : ℝ)⁻¹ * ((P.κ₂ * P.ε_a / 2) * d_ij ^ (-P.α)) := h3
            _ = (P.κ₂ * P.ε_a / (2 * (N : ℝ))) * d_ij ^ (-P.α) := by ring
      have hhalf : (P.κ₂ * P.ε_a / (2 * (N : ℝ))) * d_ij ^ (-P.α) ≤
          (P.κ₂ * P.ε_a / (N : ℝ)) * d_ij ^ (-P.α) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_pos_of_pos hd_pos _).le
        exact div_le_div_of_nonneg_left (mul_nonneg hκ₂.le P.hε_a.le) hN_pos (by linarith)
      linarith
    rw [hzj_i]
    exact mul_nonpos_of_nonneg_of_nonpos hw_nn (by linarith)
  have h1s := Finset.le_sup' (fun A ↦ Φ A t) (singleton_mem_properCuts P.hN i₀)
  have hsingle := h1s.trans (hub t ht)
  dsimp only [Φ, pen, z] at hsingle
  rw [Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, one_mul] at hsingle
  linarith

/-- Uniform diameter upper bound for any global classical SIR-flock solution with `0 < P.κ₂`. -/
theorem theorem_5_1_upper_of_kappa2_pos {N d : ℕ} {P : FlockInteraction N} (hκ₂ : 0 < P.κ₂)
    {W₀ : Fin N → SIRCompartment} {x₀ : Fin N → EuclideanSpace ℝ (Fin d)}
    {W : ℝ → Fin N → SIRCompartment} {x : ℝ → Fin N → EuclideanSpace ℝ (Fin d)}
    (hSol : IsSIRFlockSolution P W₀ x₀ W x) :
    ∃ δ_inf > 0, ∀ t ≥ 0, maxDist (x t) ≤ δ_inf := by
  let x_bar := ((N : ℝ)⁻¹) • ∑ k : Fin N, x₀ k
  let R_star := max 1 ((2 * P.κ₃ * P.Mr / (P.κ₂ * P.ε_a)) ^ (1 / (P.β - P.α)))
  let M₀ := ∑ k : Fin N, ‖x₀ k - x_bar‖
  let B := M₀ + ((N : ℝ) - 1) * R_star
  have hB_pos : 0 < B := by
    have hM₀_nn : 0 ≤ M₀ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    have hN_ge2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast P.hN
    have hR_ge1 : 1 ≤ R_star := le_max_left _ _
    dsimp only [B]; nlinarith
  refine ⟨2 * B, mul_pos two_pos hB_pos, fun t ht ↦ ?_⟩
  have hrad : ∀ i : Fin N, ‖x t i - x_bar‖ ≤ B := fun i ↦ by
    let v := x t i - x_bar
    by_cases hv : v = 0
    · dsimp only [v] at hv; rw [hv, norm_zero]; exact hB_pos.le
    · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      let u := (‖v‖⁻¹) • v
      have hu : ‖u‖ = 1 := by
        dsimp only [u]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv_pos),
          inv_mul_cancel₀ hv_pos.ne']
      have hinn : ⟪v, u⟫ = ‖v‖ := by
        dsimp only [u]
        rw [inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
          inv_mul_cancel₀ hv_pos.ne', one_mul]
      rw [← hinn]
      exact inner_sub_cm_le_of_norm_eq_one hκ₂ hSol hu ht i
  rw [maxDist_eq_sup' P.hN (x t), Finset.sup'_le_iff]
  intro e _
  rw [show x t e.1 - x t e.2 = (x t e.1 - x_bar) - (x t e.2 - x_bar) by abel]
  linarith [norm_sub_le (x t e.1 - x_bar) (x t e.2 - x_bar), hrad e.1, hrad e.2]

/-! ### Theorem 5.1 and Sharpness at `κ₂ = 0` -/

/-- **Theorem 5.1 (`\label{T5.1}`, `SIR.tex` lines 844–867)**: Along any global classical solution
`(W, x)` of `\eqref{A-1}`:
1. If `0 < minDist x₀`, there exists `δ₁ > 0` such that `δ₁ ≤ minDist (x t)` for all `t ≥ 0`.
2. If `0 < P.κ₂` and `(P.κ₃ * P.Mr / (P.κ₂ * P.ε_a)) ^ (P.β - P.α) < lambdaConst P x₀`, there exists
   `δ_inf > 0` such that `maxDist (x t) ≤ δ_inf` for all `t ≥ 0`. -/
theorem theorem_5_1 {N d : ℕ} {P : FlockInteraction N}
    {W₀ : Fin N → SIRCompartment} {x₀ : Fin N → EuclideanSpace ℝ (Fin d)}
    {W : ℝ → Fin N → SIRCompartment} {x : ℝ → Fin N → EuclideanSpace ℝ (Fin d)}
    (hSol : IsSIRFlockSolution P W₀ x₀ W x) :
    (0 < minDist x₀ → ∃ δ₁ > 0, ∀ t ≥ 0, δ₁ ≤ minDist (x t)) ∧
      (0 < P.κ₂ → (P.κ₃ * P.Mr / (P.κ₂ * P.ε_a)) ^ (P.β - P.α) < lambdaConst P x₀ →
        ∃ δ_inf > 0, ∀ t ≥ 0, maxDist (x t) ≤ δ_inf) := by
  exact ⟨fun hx₀ ↦ theorem_5_1_lower hx₀ hSol,
    fun hκ₂ _ ↦ theorem_5_1_upper_of_kappa2_pos hκ₂ hSol⟩

/-- Sharpness of `0 < P.κ₂` for Theorem 5.1 Part 2: when `N = 2, d = 1` and `P.κ₂ = 0, P.κ₃ = 1`
(pure power-law repulsion without attraction), there exists a global classical solution `(W, x)`
with `0 < minDist x₀` whose diameter `maxDist (x t)` diverges to `+∞` as `t → ∞`. -/
theorem counterexample_zero_kappa2_unbounded :
    ∃ (P : FlockInteraction 2) (W₀ : Fin 2 → SIRCompartment)
      (x₀ : Fin 2 → EuclideanSpace ℝ (Fin 1)) (W : ℝ → Fin 2 → SIRCompartment)
      (x : ℝ → Fin 2 → EuclideanSpace ℝ (Fin 1)),
      P.κ₂ = 0 ∧ P.κ₃ = 1 ∧ 0 < minDist x₀ ∧ IsSIRFlockSolution P W₀ x₀ W x ∧
        Tendsto (fun t ↦ maxDist (x t)) atTop atTop ∧
        ¬ ∃ δ_inf : ℝ, ∀ t ≥ 0, maxDist (x t) ≤ δ_inf := by
  let P : FlockInteraction 2 :=
    { hN := le_rfl, α := 1, β := 2, hα := le_rfl, hαβ := one_lt_two,
      L := 1, hL := one_pos, γ := 1, hγ := zero_le_one,
      ε_a := 1, hε_a := one_pos, ε_r := 1, hε_r := one_pos,
      κ₁ := 1, hκ₁ := zero_le_one, κ₂ := 0, hκ₂ := le_rfl, κ₃ := 1, hκ₃ := zero_le_one,
      b := fun _ ↦ 1, hb := fun _ ↦ one_pos }
  let u₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 1)
  have hu₀_norm : ‖u₀‖ = 1 := by
    have hsq : ‖u₀‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_one]; norm_num [u₀]
    nlinarith [norm_nonneg u₀]
  let r : ℝ → ℝ := fun t ↦ Real.sqrt (1 + t / 2)
  let W₀ : Fin 2 → SIRCompartment := fun _ ↦ (1, 0, 0)
  let W : ℝ → Fin 2 → SIRCompartment := fun _ _ ↦ (1, 0, 0)
  let x : ℝ → Fin 2 → EuclideanSpace ℝ (Fin 1) :=
    fun t i ↦ if i = 0 then r t • u₀ else (-r t) • u₀
  let x₀ : Fin 2 → EuclideanSpace ℝ (Fin 1) := x 0
  have hr_pos : ∀ {t : ℝ}, 0 ≤ t → 0 < r t := fun {t} ht ↦
    Real.sqrt_pos.mpr (by linarith)
  have hfin2 : ∀ k : Fin 2, k = 0 ∨ k = 1 := fun k ↦ by omega
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hdist_01 : ∀ {t : ℝ}, 0 ≤ t → ‖x t 0 - x t 1‖ = 2 * r t := fun {t} ht ↦ by
    dsimp only [x]; simp only [h10, ↓reduceIte]
    rw [← sub_smul, norm_smul, hu₀_norm, mul_one, Real.norm_eq_abs,
      show r t - -r t = 2 * r t by ring, abs_of_pos (mul_pos two_pos (hr_pos ht))]
  have hmax_eq : ∀ {t : ℝ}, 0 ≤ t → maxDist (x t) = 2 * r t := fun {t} ht ↦ by
    refine le_antisymm ?_ ?_
    · rw [maxDist_eq_sup' (by decide : 2 ≤ 2) (x t), Finset.sup'_le_iff]
      intro e he
      have hlt : e.1 < e.2 := mem_upperPairs.mp he
      rcases e with ⟨a, b⟩
      rcases hfin2 a with rfl | rfl <;> rcases hfin2 b with rfl | rfl
      · exact absurd hlt (lt_irrefl 0)
      · exact (hdist_01 ht).le
      · exact absurd hlt (by decide)
      · exact absurd hlt (lt_irrefl 1)
    · rw [← hdist_01 ht]; exact norm_le_maxDist (x t) 0 1
  have hnc_t : ∀ {t : ℝ}, 0 ≤ t → IsNoncollisional (x t) := fun {t} ht ↦ by
    rw [isNoncollisional_iff]
    intro i j hij heq
    have hn : ‖x t i - x t j‖ = 0 := by rw [sub_eq_zero.mpr heq, norm_zero]
    rcases hfin2 i with rfl | rfl <;> rcases hfin2 j with rfl | rfl
    · exact hij rfl
    · rw [hdist_01 ht] at hn; linarith [hr_pos ht]
    · rw [norm_sub_rev, hdist_01 ht] at hn; linarith [hr_pos ht]
    · exact hij rfl
  have hmin_x₀ : 0 < minDist x₀ := (minDist_pos_iff (by decide : 2 ≤ 2)).mpr (hnc_t le_rfl)
  have hSol : IsSIRFlockSolution P W₀ x₀ W x := by
    rw [isSIRFlockSolution_iff]
    refine ⟨fun _ ↦ by simp [W₀, mem_epidemicSimplex_iff], fun _ ht ↦ hnc_t ht,
      continuousOn_const, ?_, rfl, rfl, fun t _ i ↦ ?_, fun t ht i ↦ ?_⟩
    · refine continuousOn_pi.mpr fun i ↦ ?_
      have hr_c : ContinuousOn r (Ici 0) :=
        Real.continuous_sqrt.comp_continuousOn
          (continuousOn_const.add (continuousOn_id.div_const 2))
      by_cases hi : i = 0 <;> simp only [x, hi, ↓reduceIte]
      · exact hr_c.smul continuousOn_const
      · exact hr_c.neg.smul continuousOn_const
    · have hep0 : epidemicDeriv P (W t) (x t) i = (0, 0, 0) := by
        simp [epidemicDeriv_def, W, P]
      rw [hep0]; exact (hasDerivAt_const t (1, (0 : ℝ), (0 : ℝ))).hasDerivWithinAt
    · have hpos_arg : 0 < 1 + t / 2 := by linarith [mem_Ici.mp ht]
      have hdr : HasDerivAt r ((4 * r t)⁻¹) t := by
        have hlin : HasDerivAt (fun s : ℝ ↦ 1 + s / 2) (1 / 2) t := by
          simpa using ((hasDerivAt_id t).div_const (2 : ℝ)).const_add 1
        refine (hlin.sqrt hpos_arg.ne').congr_deriv ?_
        dsimp only [r]; field_simp [(Real.sqrt_pos.mpr hpos_arg).ne']; ring
      have hrep : repWeight P.ε_r (1, 0, 0) (1, 0, 0) = 1 := by simp [repWeight_def, P]
      rcases hfin2 i with rfl | rfl
      · have hp0 : posDeriv P (W t) (x t) 0 = (4 * r t)⁻¹ • u₀ := by
          have her0 : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
          rw [posDeriv_def, her0]
          simp only [P, zero_div, zero_smul, zero_add, Nat.cast_ofNat, W, Finset.sum_singleton,
            hrep, one_mul, hdist_01 ht]
          have hd01 : x t 0 - x t 1 = (2 * r t) • u₀ := by
            dsimp only [x]; simp only [h10, ↓reduceIte]; rw [← sub_smul]; congr 1; ring
          rw [hd01, smul_smul, smul_smul, show (- (2 : ℝ)) = -((2 : ℕ) : ℝ) by norm_num,
            Real.rpow_neg (mul_pos two_pos (hr_pos ht)).le, Real.rpow_natCast]
          congr 1; field_simp [(hr_pos ht).ne']; ring
        rw [hp0]
        have hfn : (fun s ↦ x s 0) = fun s ↦ r s • u₀ := by ext s; simp [x]
        rw [hfn]; exact (hdr.smul_const u₀).hasDerivWithinAt
      · have hp1 : posDeriv P (W t) (x t) 1 = (-(4 * r t)⁻¹) • u₀ := by
          have her1 : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
          rw [posDeriv_def, her1]
          simp only [P, zero_div, zero_smul, zero_add, Nat.cast_ofNat, W, Finset.sum_singleton,
            hrep, one_mul, norm_sub_rev (x t 1) (x t 0), hdist_01 ht]
          have hd10 : x t 1 - x t 0 = (-(2 * r t)) • u₀ := by
            dsimp only [x]; simp only [h10, ↓reduceIte]; rw [← sub_smul]; congr 1; ring
          rw [hd10, smul_smul, smul_smul, show (- (2 : ℝ)) = -((2 : ℕ) : ℝ) by norm_num,
            Real.rpow_neg (mul_pos two_pos (hr_pos ht)).le, Real.rpow_natCast]
          congr 1; field_simp [(hr_pos ht).ne']; ring
        rw [hp1]
        have hfn : (fun s ↦ x s 1) = fun s ↦ (-r s) • u₀ := by ext s; simp [x]
        rw [hfn]; exact (hdr.neg.smul_const u₀).hasDerivWithinAt
  have htend : Tendsto (fun t ↦ maxDist (x t)) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    let B := max 0 b
    have hB_nn : 0 ≤ B := le_max_left 0 b
    refine ⟨2 * B ^ 2, fun t ht ↦ ?_⟩
    have ht_nn : 0 ≤ t := (mul_nonneg zero_le_two (sq_nonneg B)).trans ht
    rw [hmax_eq ht_nn]
    have hB_le : B ≤ r t := by
      rw [← Real.sqrt_sq hB_nn]
      exact Real.sqrt_le_sqrt (by linarith)
    linarith [le_max_right 0 b]
  have hunbdd : ¬ ∃ δ_inf : ℝ, ∀ t ≥ 0, maxDist (x t) ≤ δ_inf := by
    rintro ⟨δ_inf, hδ⟩
    obtain ⟨T, hT⟩ := (tendsto_atTop_atTop.mp htend) (δ_inf + 1)
    have h1 := hT (max 0 T) (le_max_right 0 T)
    have h2 := hδ (max 0 T) (le_max_left 0 T)
    linarith
  exact ⟨P, W₀, x₀, W, x, rfl, rfl, hmin_x₀, hSol, htend, hunbdd⟩

end Papers.arxiv_2110_15539

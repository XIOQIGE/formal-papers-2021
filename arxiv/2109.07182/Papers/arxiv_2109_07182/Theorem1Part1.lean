module

public import Papers.arxiv_2109_07182.Defs
import Papers.arxiv_2109_07182.Perturbation
import Papers.arxiv_2109_07182.Z2Action
import Papers.arxiv_2109_07182.Theorem1Part1A
import Papers.arxiv_2109_07182.Theorem1Part1B
import Mathlib.Algebra.Polynomial.RuleOfSigns
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Order.IntermediateValue
import PaperLib.Analysis.Polynomial.RootLocation
import TauCeti.Analysis.Complex.Conformal.Rouche

/-!
# Theorem 1(1), Parts C–E: Disconnectedness of $A(\sigma_\bullet, (2, d - 4))$ for $d \ge 6$

This module completes the proof of Theorem 1(1) (`\label{tmbasic}` (1)) of Kostov
(`arXiv:2109.07182`) in Section 3, Parts C–E:

- **Part C (`local_stability_R3`, `exists_rescaled_eval_one_neg_one_of_joinedIn`)**: Proves
  openness of $R_{3,d}$ and $A(\sigma, (pos, neg))$, local constancy of real root counts and
  continuity of extreme roots in $R_{3,d}$, and shows that any path in $R_{3,d}$ joining $Q^1$
  and $Q^2$ from Part B yields a rescaled polynomial with sign pattern $\sigma_\bullet$, roots
  at $\pm 1$, and at least $d - 4$ negative roots in $[-1, 0)$.
- **Part D (`not_joinedIn_of_even`)**: Rules out such a polynomial when $d$ is even by summing
  evaluations at $1$ and $-1$.
- **Part E (`not_joinedIn_of_odd`)**: Rules out such a polynomial when $d \ge 7$ is odd by
  dividing by $(x + \delta)$ for a negative root $-\delta \in [-1, 0)$ and applying Descartes'
  rule of signs to reduce to Part D in even degree $d - 1$.
- **Main theorem (`exists_distinct_components_sigmaBullet`, `theorem1_part1`,
  `theorem1_part1_not_isConnected`)**: Concludes that for $d \ge 6$,
  $A(\sigma_\bullet, (2, d - 4))$ is non-empty, intersects more than one connected component of
  $R_{3,d}$, and is not connected.

## Source correspondence

- `disconnect.tex` (`arXiv:2109.07182`, CC0 1.0):
  Theorem 1(1) (`\label{tmbasic}`, lines 233–236) and Section 3 Parts C–E
  (`\label{secprtmbasic}`, lines 609–698).
-/

namespace Papers.arxiv_2109_07182

open Polynomial Metric Set

public section

/-! ### Part C: Local stability and root continuation along paths in $R_{3,d}$ -/

private noncomputable def negRootMin (P : ℝ[X]) : ℝ :=
  sInf (P.roots.toFinset.filter (· < 0) : Set ℝ)

private noncomputable def posRootMax (P : ℝ[X]) : ℝ :=
  sSup (P.roots.toFinset.filter (0 < ·) : Set ℝ)

private lemma analyticOnNhd_eval_poly (p : ℂ[X]) (s : Set ℂ) :
    AnalyticOnNhd ℂ (fun z ↦ p.eval z) s := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    have hadd : (fun z ↦ (p₁ + p₂).eval z) = (fun z ↦ p₁.eval z) + (fun z ↦ p₂.eval z) := by
      ext z; simp [eval_add]
    rw [hadd]
    exact ih₁.add ih₂
  | monomial n c =>
    simpa [eval_monomial] using
      (analyticOnNhd_const (v := c)).mul ((analyticOnNhd_id (𝕜 := ℂ)).pow n)

private lemma sum_filter_ball_card_le (m : Multiset ℂ) (W : Finset ℂ) (r : ℂ → ℝ)
    (hdisj : ∀ w₁ ∈ W, ∀ w₂ ∈ W, w₁ ≠ w₂ → ∀ z, ¬ (dist z w₁ < r w₁ ∧ dist z w₂ < r w₂)) :
    (∑ w ∈ W, (m.filter fun z ↦ dist z w < r w).card) ≤
      (m.filter fun z ↦ ∃ w ∈ W, dist z w < r w).card := by
  induction m using Multiset.induction_on with
  | empty => simp
  | @cons z m ih =>
    simp only [Multiset.filter_cons]
    have hsplit : (∑ w ∈ W, ((if dist z w < r w then ({z} : Multiset ℂ) else 0) +
        m.filter fun x ↦ dist x w < r w).card) =
        (∑ w ∈ W, (m.filter fun x ↦ dist x w < r w).card) +
          (W.filter fun w ↦ dist z w < r w).card := by
      rw [Finset.card_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      split_ifs <;> simp [add_comm]
    rw [hsplit]
    split_ifs with hz
    · have hle1 : (W.filter fun w ↦ dist z w < r w).card ≤ 1 := by
        refine Finset.card_le_one.mpr fun w₁ hw₁ w₂ hw₂ ↦ ?_
        by_contra hne
        exact hdisj w₁ (Finset.mem_filter.mp hw₁).1 w₂ (Finset.mem_filter.mp hw₂).1 hne z
          ⟨(Finset.mem_filter.mp hw₁).2, (Finset.mem_filter.mp hw₂).2⟩
      simp only [Multiset.card_add, Multiset.card_singleton]
      omega
    · have h0 : (W.filter fun w ↦ dist z w < r w).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro w hw hdist
        exact hz ⟨w, hw, hdist⟩
      rw [h0, add_zero, zero_add]
      exact ih

private lemma local_stability_R3 {d : ℕ} {a₀ : Fin d → ℝ} (ha₀ : a₀ ∈ R3 d) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ a ∈ Metric.ball a₀ δ,
      a ∈ R3 d ∧
      posRoots (polyOf a) = posRoots (polyOf a₀) ∧
      negRoots (polyOf a) = negRoots (polyOf a₀) ∧
      (0 < negRoots (polyOf a₀) → |negRootMin (polyOf a) - negRootMin (polyOf a₀)| < η) ∧
      (0 < posRoots (polyOf a₀) → |posRootMax (polyOf a) - posRootMax (polyOf a₀)| < η) := by
  classical
  let P₀ : ℝ[X] := polyOf a₀
  have hP₀_ne : P₀ ≠ 0 := polyOf_ne_zero a₀
  have hP₀_deg : P₀.natDegree = d := natDegree_polyOf a₀
  obtain ⟨hsimple₀, hcoeff_ne₀⟩ := mem_R3_iff.mp ha₀
  have hP₀_eval0 : P₀.eval 0 ≠ 0 := by
    rcases eq_or_ne d 0 with rfl | hd_pos
    · dsimp [P₀]; rw [polyOf_def]; simp
    · dsimp [P₀]; rw [eval_polyOf]
      let i0 : Fin d := ⟨0, Nat.pos_of_ne_zero hd_pos⟩
      rw [← Finset.add_sum_erase Finset.univ (fun j : Fin d ↦ a₀ j * (0 : ℝ) ^ (j : ℕ))
        (Finset.mem_univ i0)]
      have hrest : ∑ j ∈ Finset.univ.erase i0, a₀ j * (0 : ℝ) ^ (j : ℕ) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          have hj0 : j.val ≠ 0 := fun hv ↦ (Finset.mem_erase.mp hj).1 (Fin.ext hv)
          simp [zero_pow hj0]
      rw [hrest, add_zero, zero_pow hd_pos, zero_add]
      simpa [i0] using hcoeff_ne₀ i0
  have hnodup₀ : P₀.roots.Nodup := Multiset.nodup_iff_count_le_one.mpr fun r ↦ by
    rw [count_roots]; exact hsimple₀ r
  let Spos₀ : Finset ℝ := P₀.roots.toFinset.filter (0 < ·)
  let Sneg₀ : Finset ℝ := P₀.roots.toFinset.filter (· < 0)
  have hSpos₀_card : Spos₀.card = posRoots P₀ := by
    rw [posRoots_def, Multiset.countP_eq_card_filter,
      ← Multiset.toFinset_card_of_nodup (hnodup₀.filter _), Multiset.toFinset_filter]
  have hSneg₀_card : Sneg₀.card = negRoots P₀ := by
    rw [negRoots_def, Multiset.countP_eq_card_filter,
      ← Multiset.toFinset_card_of_nodup (hnodup₀.filter _), Multiset.toFinset_filter]
  have hroots_card₀ : P₀.roots.card = posRoots P₀ + negRoots P₀ :=
    roots_card_eq_posRoots_add_negRoots hP₀_ne hP₀_eval0
  have hnr₀ : ((P₀.map (algebraMap ℝ ℂ)).roots.filter fun z : ℂ ↦ z.im ≠ 0).card =
      d - (posRoots P₀ + negRoots P₀) := by
    have := nonreal_card_eq_sub_roots_card hP₀_ne hP₀_deg; omega
  have hroot_ivl : ∀ r ∈ P₀.roots.toFinset, ∃ ε > 0,
      ε < η ∧ ε < |r| / 2 ∧
      (∀ s ∈ P₀.roots.toFinset, s ≠ r → ε < |s - r| / 2) ∧
      P₀.eval (r - ε) * P₀.eval (r + ε) < 0 := by
    intro r hr
    have hr_root : P₀.eval r = 0 := (mem_roots hP₀_ne).mp (Multiset.mem_toFinset.mp hr)
    have hr_ne0 : r ≠ 0 := fun hrz ↦ hP₀_eval0 (hrz ▸ hr_root)
    let S_oth := P₀.roots.toFinset.erase r
    let d_oth : ℝ := if hS : S_oth.Nonempty then S_oth.inf' hS fun s ↦ |s - r| / 2 else 1
    have hd_oth_pos : 0 < d_oth := by
      dsimp [d_oth]; split_ifs with hS
      · exact (Finset.lt_inf'_iff hS).mpr fun s hs ↦
          half_pos (abs_pos.mpr (sub_ne_zero.mpr (Finset.mem_erase.mp hs).1))
      · exact zero_lt_one
    let ε_max := min (min η (|r| / 2)) d_oth
    have hε_max_pos : 0 < ε_max :=
      lt_min (lt_min hη (half_pos (abs_pos.mpr hr_ne0))) hd_oth_pos
    obtain ⟨ε, hε_pos, hε_lt, hmul⟩ :=
      simple_root_sign_change hP₀_ne hr_root (hsimple₀ r) hε_max_pos
    refine ⟨ε, hε_pos,
      lt_of_lt_of_le hε_lt (le_trans (min_le_left _ _) (min_le_left _ _)),
      lt_of_lt_of_le hε_lt (le_trans (min_le_left _ _) (min_le_right _ _)),
      fun s hs hsr ↦ ?_, hmul⟩
    have hle1 : ε_max ≤ d_oth := min_le_right _ _
    have hS : S_oth.Nonempty := ⟨s, Finset.mem_erase.mpr ⟨hsr, hs⟩⟩
    have hle2 : d_oth ≤ |s - r| / 2 := by
      dsimp [d_oth]; split_ifs
      exact Finset.inf'_le (fun u ↦ |u - r| / 2) (Finset.mem_erase.mpr ⟨hsr, hs⟩)
    linarith
  choose ε_r hε_r_pos hε_r_η hε_r_zero hε_r_sep hε_r_mul using hroot_ivl
  have hball_ivl : ∀ r (hr : r ∈ P₀.roots.toFinset), ∃ δ > 0, ∀ a ∈ Metric.ball a₀ δ,
      (polyOf a).eval (r - ε_r r hr) * (polyOf a).eval (r + ε_r r hr) < 0 := by
    intro r hr
    let f : (Fin d → ℝ) → ℝ := fun a ↦
      (polyOf a).eval (r - ε_r r hr) * (polyOf a).eval (r + ε_r r hr)
    have hf_cont : Continuous f :=
      (continuous_eval_polyOf (r - ε_r r hr)).mul (continuous_eval_polyOf (r + ε_r r hr))
    obtain ⟨δ, hδ_pos, hδ_lt⟩ := Metric.continuousAt_iff.mp hf_cont.continuousAt
      (-f a₀ / 2) (half_pos (neg_pos.mpr (hε_r_mul r hr)))
    refine ⟨δ, hδ_pos, fun a ha ↦ ?_⟩
    have h1 := hδ_lt ha; rw [Real.dist_eq, abs_lt] at h1; linarith
  choose δ_r hδ_r_pos hδ_r_ball using hball_ivl
  let p₀ : ℂ[X] := P₀.map (algebraMap ℝ ℂ)
  have hp₀_ne : p₀ ≠ 0 := Polynomial.map_ne_zero hP₀_ne
  let W : Finset ℂ := (p₀.roots.filter fun z : ℂ ↦ z.im ≠ 0).toFinset
  have hw_ball : ∀ w ∈ W, ∃ r_w > 0, 2 * r_w < |w.im| ∧
      (∀ u ∈ p₀.roots, u ≠ w → 2 * r_w ≤ dist u w) ∧
      ∃ δ > 0, ∀ a ∈ Metric.ball a₀ δ,
        p₀.rootMultiplicity w ≤
          (((polyOf a).map (algebraMap ℝ ℂ)).roots.filter fun z ↦ dist z w < r_w).card := by
    intro w hw
    have hw_im : w.im ≠ 0 := (Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hw)).2
    let S_u := p₀.roots.toFinset.erase w
    let d_u : ℝ := if hS : S_u.Nonempty then S_u.inf' hS fun u ↦ dist u w else 1
    have hd_u_pos : 0 < d_u := by
      dsimp [d_u]; split_ifs with hS
      · exact (Finset.lt_inf'_iff hS).mpr fun u hu ↦ dist_pos.mpr (Finset.mem_erase.mp hu).1
      · exact zero_lt_one
    let r_w := min (|w.im| / 3) (d_u / 2)
    have hr_w_pos : 0 < r_w := lt_min (by positivity [abs_pos.mpr hw_im]) (half_pos hd_u_pos)
    have hr_w_im : 2 * r_w < |w.im| := by
      have : r_w ≤ |w.im| / 3 := min_le_left _ _; linarith [abs_pos.mpr hw_im]
    have hr_w_sep : ∀ u ∈ p₀.roots, u ≠ w → 2 * r_w ≤ dist u w := by
      intro u hu huw
      have hu_mem : u ∈ S_u := Finset.mem_erase.mpr ⟨huw, Multiset.mem_toFinset.mpr hu⟩
      have hS : S_u.Nonempty := ⟨u, hu_mem⟩
      have hle1 : r_w ≤ d_u / 2 := min_le_right _ _
      have hle2 : d_u ≤ dist u w := by
        dsimp [d_u]; split_ifs
        exact Finset.inf'_le (fun z ↦ dist z w) hu_mem
      linarith
    have hsph_ne : ∀ z ∈ sphere w r_w, p₀.eval z ≠ 0 := by
      intro z hz hev
      have hz_mem : z ∈ p₀.roots := (mem_roots hp₀_ne).mpr hev
      have hzw : z ≠ w := fun h ↦ by subst h; rw [mem_sphere, dist_self] at hz; linarith
      have hdist := mem_sphere.mp hz
      have := hr_w_sep z hz_mem hzw; linarith
    obtain ⟨z₀, hz₀_mem, hz₀_min⟩ := (isCompact_sphere w r_w).exists_isMinOn
      (NormedSpace.sphere_nonempty.mpr hr_w_pos.le)
      (continuous_norm.comp p₀.continuous).continuousOn
    have hm_pos : 0 < ‖p₀.eval z₀‖ := norm_pos_iff.mpr (hsph_ne z₀ hz₀_mem)
    let boundFn : ℂ → ℝ := fun z ↦ ∑ j : Fin d, ‖z‖ ^ (j : ℕ)
    have hbound_cont : Continuous boundFn :=
      continuous_finsetSum _ fun j _ ↦ (continuous_norm.pow (j : ℕ))
    obtain ⟨z₁, _, hz₁_max⟩ := (isCompact_sphere w r_w).exists_isMaxOn
      (NormedSpace.sphere_nonempty.mpr hr_w_pos.le) hbound_cont.continuousOn
    let M_b : ℝ := max (boundFn z₁) 1
    have hM_b_pos : 0 < M_b := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    refine ⟨r_w, hr_w_pos, hr_w_im, hr_w_sep, ‖p₀.eval z₀‖ / M_b, div_pos hm_pos hM_b_pos, ?_⟩
    intro a ha
    let pa : ℂ[X] := (polyOf a).map (algebraMap ℝ ℂ)
    let diff_p : ℂ[X] := pa - p₀
    have heval_c : ∀ (b : Fin d → ℝ) (z : ℂ),
        ((polyOf b).map (algebraMap ℝ ℂ)).eval z =
          z ^ d + ∑ j : Fin d, algebraMap ℝ ℂ (b j) * z ^ (j : ℕ) := by
      intro b z
      rw [polyOf_def, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.map_sum, eval_add, eval_pow, eval_X, Polynomial.eval_finsetSum]
      congr 1; exact Finset.sum_congr rfl fun j _ ↦ by simp
    have hdom : ∀ z ∈ sphere w r_w, ‖diff_p.eval z‖ < ‖p₀.eval z‖ := by
      intro z hz
      have hdiff_eval : diff_p.eval z =
          ∑ j : Fin d, algebraMap ℝ ℂ (a j - a₀ j) * z ^ (j : ℕ) := by
        dsimp [diff_p, pa, p₀, P₀]
        rw [eval_sub, heval_c a z, heval_c a₀ z, add_sub_add_left_eq_sub,
          ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [Complex.coe_algebraMap, Complex.ofReal_sub]
        ring
      have hnorm_le : ‖diff_p.eval z‖ ≤ dist a a₀ * boundFn z := by
        rw [hdiff_eval, Finset.mul_sum]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
        simp only [norm_mul, norm_pow, Complex.coe_algebraMap, Complex.norm_real,
          Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (dist_le_pi_dist a a₀ j) (pow_nonneg (norm_nonneg z) _)
      have hbz_le : boundFn z ≤ M_b := le_trans (hz₁_max hz) (le_max_left _ _)
      have ha_lt : dist a a₀ < ‖p₀.eval z₀‖ / M_b := Metric.mem_ball.mp ha
      have h1 : dist a a₀ * M_b < ‖p₀.eval z₀‖ := (lt_div_iff₀ hM_b_pos).mp ha_lt
      have h2 : dist a a₀ * boundFn z ≤ dist a a₀ * M_b :=
        mul_le_mul_of_nonneg_left hbz_le dist_nonneg
      have h3 : ‖p₀.eval z₀‖ ≤ ‖p₀.eval z‖ := hz₀_min hz
      linarith
    have hpa_ne : pa ≠ 0 := Polynomial.map_ne_zero (polyOf_ne_zero a)
    have hrouche := TauCeti.rouche_add
      (analyticOnNhd_eval_poly p₀ (closedBall w r_w))
      (analyticOnNhd_eval_poly diff_p (closedBall w r_w))
      hdom
    have hev_fn : (fun z ↦ p₀.eval z + diff_p.eval z) = fun z ↦ pa.eval z := by
      ext z; dsimp [diff_p]; rw [eval_sub]; ring
    rw [hev_fn, Polynomial.finsum_analyticOrderNatAt_eval_ball hp₀_ne w r_w,
      Polynomial.finsum_analyticOrderNatAt_eval_ball hpa_ne w r_w] at hrouche
    rw [← hrouche, ← count_roots]
    have hcnt : p₀.roots.count w = (p₀.roots.filter fun z ↦ dist z w < r_w).count w :=
      (Multiset.count_filter_of_pos (by simpa [dist_self] using hr_w_pos)).symm
    rw [hcnt]
    exact Multiset.count_le_card w _
  choose r_w hr_w_pos hr_w_im hr_w_sep δ_w hδ_w_pos hδ_w_ball using hw_ball
  let δ_coeff : ℝ := if hd0 : 0 < d then
    (Finset.univ : Finset (Fin d)).inf' ⟨⟨0, hd0⟩, Finset.mem_univ _⟩ fun j ↦ |a₀ j| else 1
  have hδ_coeff_pos : 0 < δ_coeff := by
    dsimp [δ_coeff]; split_ifs with hd0
    · exact (Finset.lt_inf'_iff _).mpr fun j _ ↦ abs_pos.mpr (hcoeff_ne₀ j)
    · exact zero_lt_one
  let δ_roots : ℝ := if hR : P₀.roots.toFinset.Nonempty then
    P₀.roots.toFinset.attach.inf' (hR.attach) fun r ↦ δ_r r.1 r.2 else 1
  have hδ_roots_pos : 0 < δ_roots := by
    dsimp [δ_roots]; split_ifs with hR
    · exact (Finset.lt_inf'_iff _).mpr fun r _ ↦ hδ_r_pos r.1 r.2
    · exact zero_lt_one
  let δ_nonreal : ℝ := if hW : W.Nonempty then
    W.attach.inf' (hW.attach) fun w ↦ δ_w w.1 w.2 else 1
  have hδ_nonreal_pos : 0 < δ_nonreal := by
    dsimp [δ_nonreal]; split_ifs with hW
    · exact (Finset.lt_inf'_iff _).mpr fun w _ ↦ hδ_w_pos w.1 w.2
    · exact zero_lt_one
  let δ := min δ_coeff (min δ_roots δ_nonreal)
  have hδ_pos : 0 < δ := lt_min hδ_coeff_pos (lt_min hδ_roots_pos hδ_nonreal_pos)
  refine ⟨δ, hδ_pos, fun a ha ↦ ?_⟩
  have ha_coeff_ne : ∀ j : Fin d, a j ≠ 0 := by
    intro j hj0
    have hd0 : 0 < d := Fin.pos j
    have h1 : dist a a₀ < δ_coeff := lt_of_lt_of_le (Metric.mem_ball.mp ha) (min_le_left _ _)
    have h2 : δ_coeff ≤ |a₀ j| := by
      dsimp [δ_coeff]; split_ifs; exact Finset.inf'_le (fun i ↦ |a₀ i|) (Finset.mem_univ j)
    have h3 : |a j - a₀ j| ≤ dist a a₀ := dist_le_pi_dist a a₀ j
    rw [hj0, zero_sub, abs_neg] at h3; linarith
  have ha_eval0 : (polyOf a).eval 0 ≠ 0 := by
    rcases eq_or_ne d 0 with rfl | hd_pos
    · rw [polyOf_def]; simp
    · rw [eval_polyOf]
      let i0 : Fin d := ⟨0, Nat.pos_of_ne_zero hd_pos⟩
      rw [← Finset.add_sum_erase Finset.univ (fun j : Fin d ↦ a j * (0 : ℝ) ^ (j : ℕ))
        (Finset.mem_univ i0)]
      have hrest : ∑ j ∈ Finset.univ.erase i0, a j * (0 : ℝ) ^ (j : ℕ) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          have hj0 : j.val ≠ 0 := fun hv ↦ (Finset.mem_erase.mp hj).1 (Fin.ext hv)
          simp [zero_pow hj0]
      rw [hrest, add_zero, zero_pow hd_pos, zero_add]
      simpa [i0] using ha_coeff_ne i0
  have hex_root_a : ∀ r (hr : r ∈ P₀.roots.toFinset),
      ∃ x ∈ Ioo (r - ε_r r hr) (r + ε_r r hr), (polyOf a).eval x = 0 := by
    intro r hr
    have hR : P₀.roots.toFinset.Nonempty := ⟨r, hr⟩
    have h1 : dist a a₀ < δ_roots :=
      lt_of_lt_of_le (Metric.mem_ball.mp ha) (le_trans (min_le_right _ _) (min_le_left _ _))
    have h2 : δ_roots ≤ δ_r r hr := by
      dsimp [δ_roots]; split_ifs
      exact Finset.inf'_le (fun u : P₀.roots.toFinset ↦ δ_r u.1 u.2) (Finset.mem_attach _ ⟨r, hr⟩)
    exact exists_root_Ioo_of_mul_neg (polyOf a) (by linarith [hε_r_pos r hr])
      (hδ_r_ball r hr a (Metric.mem_ball.mpr (h1.trans_le h2)))
  choose x_a hx_a_mem hx_a_ev using hex_root_a
  have hx_a_inj : ∀ r₁ (hr₁ : r₁ ∈ P₀.roots.toFinset) r₂ (hr₂ : r₂ ∈ P₀.roots.toFinset),
      x_a r₁ hr₁ = x_a r₂ hr₂ → r₁ = r₂ := by
    intro r₁ hr₁ r₂ hr₂ heq
    by_contra hne
    have h1 := hx_a_mem r₁ hr₁; have h2 := hx_a_mem r₂ hr₂
    have hs1 := hε_r_sep r₁ hr₁ r₂ hr₂ (Ne.symm hne)
    have hs2 := hε_r_sep r₂ hr₂ r₁ hr₁ hne
    rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
    · rw [abs_of_pos (sub_pos.mpr hlt)] at hs1
      rw [abs_of_neg (sub_neg.mpr hlt), neg_sub] at hs2
      linarith [h1.2, h2.1]
    · exact hne rfl
    · rw [abs_of_neg (sub_neg.mpr hgt), neg_sub] at hs1
      rw [abs_of_pos (sub_pos.mpr hgt)] at hs2
      linarith [h1.1, h2.2]
  have hnr_a_ge : d - (posRoots P₀ + negRoots P₀) ≤
      (((polyOf a).map (algebraMap ℝ ℂ)).roots.filter fun z : ℂ ↦ z.im ≠ 0).card := by
    rw [← hnr₀]
    let pa : ℂ[X] := (polyOf a).map (algebraMap ℝ ℂ)
    let r_fn : ℂ → ℝ := fun w ↦ if hw : w ∈ W then r_w w hw else 0
    have hr_fn_eq : ∀ w (hw : w ∈ W), r_fn w = r_w w hw := fun w hw ↦ by
      dsimp [r_fn]; split_ifs; rfl
    have hdisj : ∀ w₁ ∈ W, ∀ w₂ ∈ W, w₁ ≠ w₂ →
        ∀ z, ¬ (dist z w₁ < r_fn w₁ ∧ dist z w₂ < r_fn w₂) := by
      intro w₁ hw₁ w₂ hw₂ hne z ⟨hz₁, hz₂⟩
      rw [hr_fn_eq w₁ hw₁] at hz₁
      rw [hr_fn_eq w₂ hw₂] at hz₂
      have hw₁_p : w₁ ∈ p₀.roots := (Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hw₁)).1
      have hw₂_p : w₂ ∈ p₀.roots := (Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hw₂)).1
      have hd1 : 2 * r_w w₁ hw₁ ≤ dist w₁ w₂ := by
        rw [dist_comm]; exact hr_w_sep w₁ hw₁ w₂ hw₂_p hne.symm
      have hd2 : 2 * r_w w₂ hw₂ ≤ dist w₁ w₂ := hr_w_sep w₂ hw₂ w₁ hw₁_p hne
      have htri : dist w₁ w₂ ≤ dist z w₁ + dist z w₂ := by
        rw [← dist_comm w₁ z]; exact dist_triangle w₁ z w₂
      linarith
    have hsub_nr : (pa.roots.filter fun z ↦ ∃ w ∈ W, dist z w < r_fn w) ≤
        pa.roots.filter fun z ↦ z.im ≠ 0 := by
      rw [Multiset.le_iff_count]; intro z
      by_cases hz : ∃ w ∈ W, dist z w < r_fn w
      · rcases hz with ⟨w, hw, hzw⟩
        have hzw' : dist z w < r_w w hw := by rwa [hr_fn_eq w hw] at hzw
        have hzim : z.im ≠ 0 := by
          intro h0
          have habs : |w.im| ≤ dist z w := by
            have : |w.im| = |z.im - w.im| := by simp [h0]
            rw [this]; simpa [Complex.dist_eq] using Complex.abs_im_le_norm (z - w)
          linarith [hr_w_im w hw, hr_w_pos w hw]
        rw [Multiset.count_filter_of_pos ⟨w, hw, hzw⟩,
          Multiset.count_filter_of_pos (p := fun z : ℂ ↦ z.im ≠ 0) hzim]
      · rw [Multiset.count_filter_of_neg (p := fun z ↦ ∃ w ∈ W, dist z w < r_fn w) hz]
        exact Nat.zero_le _
    have hcard_p₀ : ((P₀.map (algebraMap ℝ ℂ)).roots.filter fun z : ℂ ↦ z.im ≠ 0).card =
        ∑ w ∈ W, p₀.rootMultiplicity w := by
      change (p₀.roots.filter fun z : ℂ ↦ z.im ≠ 0).card = ∑ w ∈ W, p₀.rootMultiplicity w
      rw [← Multiset.toFinset_sum_count_eq (p₀.roots.filter fun z : ℂ ↦ z.im ≠ 0)]
      refine Finset.sum_congr rfl fun w hw ↦ ?_
      have hw_im : w.im ≠ 0 := (Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hw)).2
      rw [Multiset.count_filter_of_pos (p := fun z : ℂ ↦ z.im ≠ 0) hw_im, count_roots]
    rw [hcard_p₀]
    have hsum_le := sum_filter_ball_card_le pa.roots W r_fn hdisj
    refine (Finset.sum_le_sum fun w hw ↦ ?_).trans (hsum_le.trans (Multiset.card_le_card hsub_nr))
    have hW : W.Nonempty := ⟨w, hw⟩
    have h1 : dist a a₀ < δ_nonreal :=
      lt_of_lt_of_le (Metric.mem_ball.mp ha) (le_trans (min_le_right _ _) (min_le_right _ _))
    have h2 : δ_nonreal ≤ δ_w w hw := by
      dsimp [δ_nonreal]; split_ifs
      exact Finset.inf'_le (fun u : W ↦ δ_w u.1 u.2) (Finset.mem_attach _ ⟨w, hw⟩)
    have hball := hδ_w_ball w hw a (Metric.mem_ball.mpr (h1.trans_le h2))
    simp_rw [hr_fn_eq w hw]
    exact hball
  have hcard_a : (polyOf a).roots.card ≤ posRoots P₀ + negRoots P₀ :=
    roots_card_le_of_nonreal_ge (polyOf_ne_zero a) (natDegree_polyOf a)
      (by rw [← hroots_card₀, ← hP₀_deg]; exact Polynomial.card_roots' P₀) hnr_a_ge
  let Spos_a : Finset ℝ := Spos₀.attach.image fun r ↦ x_a r.1 (Finset.mem_filter.mp r.2).1
  let Sneg_a : Finset ℝ := Sneg₀.attach.image fun r ↦ x_a r.1 (Finset.mem_filter.mp r.2).1
  have hSpos_a_card : Spos_a.card = posRoots P₀ := by
    rw [Finset.card_image_of_injective _ (fun r₁ r₂ h ↦ Subtype.ext (hx_a_inj _ _ _ _ h)),
      Finset.card_attach, hSpos₀_card]
  have hSneg_a_card : Sneg_a.card = negRoots P₀ := by
    rw [Finset.card_image_of_injective _ (fun r₁ r₂ h ↦ Subtype.ext (hx_a_inj _ _ _ _ h)),
      Finset.card_attach, hSneg₀_card]
  have hSpos_a_spec : ∀ x ∈ Spos_a, 0 < x ∧ (polyOf a).IsRoot x := by
    intro x hx; rcases Finset.mem_image.mp hx with ⟨r, _, rfl⟩
    have hr_pos : 0 < r.1 := (Finset.mem_filter.mp r.2).2
    have hmem := hx_a_mem r.1 (Finset.mem_filter.mp r.2).1
    have hzero := hε_r_zero r.1 (Finset.mem_filter.mp r.2).1
    rw [abs_of_pos hr_pos] at hzero
    exact ⟨by linarith [hmem.1], hx_a_ev r.1 (Finset.mem_filter.mp r.2).1⟩
  have hSneg_a_spec : ∀ x ∈ Sneg_a, x < 0 ∧ (polyOf a).IsRoot x := by
    intro x hx; rcases Finset.mem_image.mp hx with ⟨r, _, rfl⟩
    have hr_neg : r.1 < 0 := (Finset.mem_filter.mp r.2).2
    have hmem := hx_a_mem r.1 (Finset.mem_filter.mp r.2).1
    have hzero := hε_r_zero r.1 (Finset.mem_filter.mp r.2).1
    rw [abs_of_neg hr_neg] at hzero
    exact ⟨by linarith [hmem.2], hx_a_ev r.1 (Finset.mem_filter.mp r.2).1⟩
  obtain ⟨hsimple_a, hpos_a, hneg_a⟩ := simple_and_counts_of_bounds (polyOf_ne_zero a) ha_eval0
    hcard_a Spos_a hSpos_a_card hSpos_a_spec Sneg_a hSneg_a_card hSneg_a_spec
  refine ⟨mem_R3_iff.mpr ⟨hsimple_a, ha_coeff_ne⟩, hpos_a, hneg_a, ?_, ?_⟩
  · intro hneg_pos
    have hSneg₀_ne : Sneg₀.Nonempty :=
      Finset.card_pos.mp (by rw [hSneg₀_card]; exact hneg_pos)
    let r_min := Sneg₀.min' hSneg₀_ne
    have hr_min_mem : r_min ∈ Sneg₀ := Finset.min'_mem Sneg₀ hSneg₀_ne
    have hmin₀_eq : negRootMin P₀ = r_min := le_antisymm
      (csInf_le ⟨r_min, fun x hx ↦ Finset.min'_le Sneg₀ x hx⟩ hr_min_mem)
      (le_csInf hSneg₀_ne fun x hx ↦ Finset.min'_le Sneg₀ x hx)
    have hSneg_a_eq : (polyOf a).roots.toFinset.filter (· < 0) = Sneg_a := by
      refine (Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_).symm
      · rcases Finset.mem_image.mp hx with ⟨r, _, rfl⟩
        have hsp := hSneg_a_spec _ hx
        exact Finset.mem_filter.mpr
          ⟨Multiset.mem_toFinset.mpr ((mem_roots (polyOf_ne_zero a)).mpr hsp.2), hsp.1⟩
      · have hnodup_a : (polyOf a).roots.Nodup := Multiset.nodup_iff_count_le_one.mpr fun x ↦ by
          rw [count_roots]; exact hsimple_a x
        rw [← Multiset.toFinset_filter, Multiset.toFinset_card_of_nodup (hnodup_a.filter _),
          ← Multiset.countP_eq_card_filter, ← negRoots_def, hneg_a, hSneg_a_card]
    let x_min := x_a r_min (Finset.mem_filter.mp hr_min_mem).1
    have hx_min_mem : x_min ∈ Sneg_a :=
      Finset.mem_image.mpr ⟨⟨r_min, hr_min_mem⟩, Finset.mem_attach _ _, rfl⟩
    have hx_min_le : ∀ x ∈ Sneg_a, x_min ≤ x := by
      intro x hx; rcases Finset.mem_image.mp hx with ⟨r, _, rfl⟩
      rcases eq_or_ne r.1 r_min with heq | hne
      · simp [x_min, heq]
      · have hlt : r_min < r.1 := lt_of_le_of_ne (Finset.min'_le Sneg₀ r.1 r.2) (Ne.symm hne)
        have hsep := hε_r_sep r_min (Finset.mem_filter.mp hr_min_mem).1 r.1
          (Finset.mem_filter.mp r.2).1 hne
        have hsep2 := hε_r_sep r.1 (Finset.mem_filter.mp r.2).1 r_min
          (Finset.mem_filter.mp hr_min_mem).1 hne.symm
        rw [abs_of_pos (sub_pos.mpr hlt)] at hsep
        rw [abs_of_neg (sub_neg.mpr hlt), neg_sub] at hsep2
        have hm1 := hx_a_mem r_min (Finset.mem_filter.mp hr_min_mem).1
        have hm2 := hx_a_mem r.1 (Finset.mem_filter.mp r.2).1
        linarith [hm1.2, hm2.1]
    have hmin_a_eq : negRootMin (polyOf a) = x_min := by
      dsimp [negRootMin]; rw [hSneg_a_eq]
      exact le_antisymm (csInf_le ⟨x_min, hx_min_le⟩ hx_min_mem)
        (le_csInf ⟨x_min, hx_min_mem⟩ hx_min_le)
    rw [hmin_a_eq, hmin₀_eq]
    have hm := hx_a_mem r_min (Finset.mem_filter.mp hr_min_mem).1
    have hη' := hε_r_η r_min (Finset.mem_filter.mp hr_min_mem).1
    rw [abs_lt]; exact ⟨by linarith [hm.1], by linarith [hm.2]⟩
  · intro hpos_pos
    have hSpos₀_ne : Spos₀.Nonempty :=
      Finset.card_pos.mp (by rw [hSpos₀_card]; exact hpos_pos)
    let r_max := Spos₀.max' hSpos₀_ne
    have hr_max_mem : r_max ∈ Spos₀ := Finset.max'_mem Spos₀ hSpos₀_ne
    have hmax₀_eq : posRootMax P₀ = r_max := le_antisymm
      (csSup_le hSpos₀_ne fun x hx ↦ Finset.le_max' Spos₀ x hx)
      (le_csSup ⟨r_max, fun x hx ↦ Finset.le_max' Spos₀ x hx⟩ hr_max_mem)
    have hSpos_a_eq : (polyOf a).roots.toFinset.filter (0 < ·) = Spos_a := by
      refine (Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_).symm
      · rcases Finset.mem_image.mp hx with ⟨r, _, rfl⟩
        have hsp := hSpos_a_spec _ hx
        exact Finset.mem_filter.mpr
          ⟨Multiset.mem_toFinset.mpr ((mem_roots (polyOf_ne_zero a)).mpr hsp.2), hsp.1⟩
      · have hnodup_a : (polyOf a).roots.Nodup := Multiset.nodup_iff_count_le_one.mpr fun x ↦ by
          rw [count_roots]; exact hsimple_a x
        rw [← Multiset.toFinset_filter, Multiset.toFinset_card_of_nodup (hnodup_a.filter _),
          ← Multiset.countP_eq_card_filter, ← posRoots_def, hpos_a, hSpos_a_card]
    let x_max := x_a r_max (Finset.mem_filter.mp hr_max_mem).1
    have hx_max_mem : x_max ∈ Spos_a :=
      Finset.mem_image.mpr ⟨⟨r_max, hr_max_mem⟩, Finset.mem_attach _ _, rfl⟩
    have hx_max_ge : ∀ x ∈ Spos_a, x ≤ x_max := by
      intro x hx; rcases Finset.mem_image.mp hx with ⟨r, _, rfl⟩
      rcases eq_or_ne r.1 r_max with heq | hne
      · simp [x_max, heq]
      · have hlt : r.1 < r_max := lt_of_le_of_ne (Finset.le_max' Spos₀ r.1 r.2) hne
        have hsep := hε_r_sep r_max (Finset.mem_filter.mp hr_max_mem).1 r.1
          (Finset.mem_filter.mp r.2).1 hne
        have hsep2 := hε_r_sep r.1 (Finset.mem_filter.mp r.2).1 r_max
          (Finset.mem_filter.mp hr_max_mem).1 hne.symm
        rw [abs_of_neg (sub_neg.mpr hlt), neg_sub] at hsep
        rw [abs_of_pos (sub_pos.mpr hlt)] at hsep2
        have hm1 := hx_a_mem r_max (Finset.mem_filter.mp hr_max_mem).1
        have hm2 := hx_a_mem r.1 (Finset.mem_filter.mp r.2).1
        linarith [hm1.1, hm2.2]
    have hmax_a_eq : posRootMax (polyOf a) = x_max := by
      dsimp [posRootMax]; rw [hSpos_a_eq]
      exact le_antisymm (csSup_le ⟨x_max, hx_max_mem⟩ hx_max_ge)
        (le_csSup ⟨x_max, hx_max_ge⟩ hx_max_mem)
    rw [hmax_a_eq, hmax₀_eq]
    have hm := hx_a_mem r_max (Finset.mem_filter.mp hr_max_mem).1
    have hη' := hε_r_η r_max (Finset.mem_filter.mp hr_max_mem).1
    rw [abs_lt]; exact ⟨by linarith [hm.1], by linarith [hm.2]⟩

/-- The regular locus $R_{3,d} \subseteq \mathbb{R}^d$ is open. -/
theorem isOpen_R3 (d : ℕ) : IsOpen (R3 d) :=
  Metric.isOpen_iff.mpr fun _ ha₀ ↦
    let ⟨δ, hδ, hstab⟩ := local_stability_R3 ha₀ zero_lt_one
    ⟨δ, hδ, fun a ha ↦ (hstab a ha).1⟩

/-- Every realization set $A(\sigma, (pos, neg)) \subseteq \mathbb{R}^d$ is open. -/
theorem isOpen_realizationSet {d : ℕ} (σ : SignPattern d) (pos neg : ℕ) :
    IsOpen (realizationSet σ pos neg) := by
  classical
  rw [Metric.isOpen_iff]
  intro a₀ ha₀
  have ha₀_real := realizes_iff.mp (mem_realizationSet_iff.mp ha₀)
  obtain ⟨δ₁, hδ₁_pos, hstab⟩ := local_stability_R3 ha₀_real.1 zero_lt_one
  let δ₂ : ℝ := if hd0 : 0 < d then
    (Finset.univ : Finset (Fin d)).inf' ⟨⟨0, hd0⟩, Finset.mem_univ _⟩ fun j ↦ |a₀ j| else 1
  have hδ₂_pos : 0 < δ₂ := by
    dsimp [δ₂]; split_ifs with hd0
    · exact (Finset.lt_inf'_iff _).mpr fun j _ ↦
        abs_pos.mpr (hasSignPattern_iff.mp ha₀_real.2.1 j).1
    · exact zero_lt_one
  refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun a ha ↦ ?_⟩
  have ha₁ : a ∈ Metric.ball a₀ δ₁ :=
    Metric.mem_ball.mpr (lt_of_lt_of_le (Metric.mem_ball.mp ha) (min_le_left _ _))
  obtain ⟨ha_R3, hpos_eq, hneg_eq, _, _⟩ := hstab a ha₁
  have ha_sign : HasSignPattern a σ := by
    rw [hasSignPattern_iff]; intro j
    have hd0 : 0 < d := Fin.pos j
    have hlt : |a j - a₀ j| < |a₀ j| := by
      have h1 : dist a a₀ < δ₂ :=
        lt_of_lt_of_le (Metric.mem_ball.mp ha) (min_le_right _ _)
      have h2 : δ₂ ≤ |a₀ j| := by
        dsimp [δ₂]; split_ifs; exact Finset.inf'_le (fun i ↦ |a₀ i|) (Finset.mem_univ j)
      exact lt_of_le_of_lt (dist_le_pi_dist a a₀ j) (lt_of_lt_of_le h1 h2)
    have hj0 := hasSignPattern_iff.mp ha₀_real.2.1 j
    rcases lt_or_gt_of_ne hj0.1 with hn | hp
    · rw [abs_of_neg hn] at hlt
      have han : a j < 0 := by linarith [(le_abs_self (a j - a₀ j)).trans_lt hlt]
      refine ⟨han.ne, ?_⟩
      rw [← hj0.2]; simp [not_lt.mpr han.le, not_lt.mpr hn.le]
    · rw [abs_of_pos hp] at hlt
      have hap : 0 < a j := by linarith [(neg_le_abs (a j - a₀ j)).trans_lt hlt]
      refine ⟨hap.ne', ?_⟩
      rw [← hj0.2]; simp [hap, hp]
  exact mem_realizationSet_iff.mpr (realizes_iff.mpr
    ⟨ha_R3, ha_sign, hpos_eq.trans ha₀_real.2.2.1, hneg_eq.trans ha₀_real.2.2.2⟩)

private lemma extreme_roots_eq {d : ℕ} (hd : 6 ≤ d) {Q : Fin d → ℝ}
    (hQ_mem : Q ∈ realizationSet (sigmaBullet d (by omega)) 2 (d - 4))
    {γ : Fin 2 → ℝ} (hγ_mono : StrictMono γ) (hγ0 : 0 < γ 0)
    (hroot_γ : ∀ i : Fin 2, (polyOf Q).IsRoot (γ i))
    {β : Fin (d - 4) → ℝ} (hβ_mono : StrictMono β) (hβ0 : 0 < β ⟨0, by omega⟩)
    (hroot_β : ∀ j : Fin (d - 4), (polyOf Q).IsRoot (-β j)) :
    posRootMax (polyOf Q) = γ 1 ∧ negRootMin (polyOf Q) = -β ⟨d - 5, by omega⟩ := by
  classical
  have hQ_real := realizes_iff.mp (mem_realizationSet_iff.mp hQ_mem)
  have hnodup : (polyOf Q).roots.Nodup := Multiset.nodup_iff_count_le_one.mpr fun r ↦ by
    rw [count_roots]; exact (mem_R3_iff.mp hQ_real.1).1 r
  let Spos : Finset ℝ := (polyOf Q).roots.toFinset.filter (0 < ·)
  let Sneg : Finset ℝ := (polyOf Q).roots.toFinset.filter (· < 0)
  have hSpos_card : Spos.card = 2 := by
    dsimp [Spos]
    rw [← Multiset.toFinset_filter, Multiset.toFinset_card_of_nodup (hnodup.filter _),
      ← Multiset.countP_eq_card_filter, ← posRoots_def, hQ_real.2.2.1]
  have hSneg_card : Sneg.card = d - 4 := by
    dsimp [Sneg]
    rw [← Multiset.toFinset_filter, Multiset.toFinset_card_of_nodup (hnodup.filter _),
      ← Multiset.countP_eq_card_filter, ← negRoots_def, hQ_real.2.2.2]
  have hγ01 : γ 0 < γ 1 := hγ_mono (by decide)
  have hSpos_eq : ({γ 0, γ 1} : Finset ℝ) = Spos := by
    refine Finset.eq_of_subset_of_card_le (fun r hr ↦ ?_) ?_
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl
      · exact Finset.mem_filter.mpr
          ⟨Multiset.mem_toFinset.mpr ((mem_roots (polyOf_ne_zero Q)).mpr (hroot_γ 0)), hγ0⟩
      · exact Finset.mem_filter.mpr
          ⟨Multiset.mem_toFinset.mpr ((mem_roots (polyOf_ne_zero Q)).mpr (hroot_γ 1)),
            hγ0.trans hγ01⟩
    · rw [hSpos_card, Finset.card_pair hγ01.ne]
  have hTneg_eq : Finset.univ.image (fun j : Fin (d - 4) ↦ -β j) = Sneg := by
    refine Finset.eq_of_subset_of_card_le (fun r hr ↦ ?_) ?_
    · rcases Finset.mem_image.mp hr with ⟨j, _, rfl⟩
      have hj_pos : 0 < β j := lt_of_lt_of_le hβ0
        (hβ_mono.monotone (show (⟨0, by omega⟩ : Fin (d - 4)) ≤ j from Nat.zero_le _))
      exact Finset.mem_filter.mpr
        ⟨Multiset.mem_toFinset.mpr ((mem_roots (polyOf_ne_zero Q)).mpr (hroot_β j)),
          neg_lt_zero.mpr hj_pos⟩
    · rw [hSneg_card,
        Finset.card_image_of_injective _ (fun _ _ h ↦ hβ_mono.injective (neg_injective h)),
        Finset.card_fin]
  constructor
  · dsimp [posRootMax]; dsimp only [Spos] at hSpos_eq; rw [← hSpos_eq]
    refine le_antisymm (csSup_le ⟨γ 1, by simp⟩ fun r hr ↦ ?_) (le_csSup ⟨γ 1, ?_⟩ (by simp))
    · simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl <;> linarith
    · intro r hr
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl <;> linarith
  · dsimp [negRootMin]; dsimp only [Sneg] at hTneg_eq; rw [← hTneg_eq]
    refine le_antisymm
      (csInf_le ⟨-β ⟨d - 5, by omega⟩, fun r hr ↦ ?_⟩ ?_)
      (le_csInf ⟨-β ⟨d - 5, by omega⟩, ?_⟩ fun r hr ↦ ?_)
    · rcases Finset.mem_image.mp hr with ⟨j, _, rfl⟩
      exact neg_le_neg (hβ_mono.monotone
        (show j ≤ ⟨d - 5, by omega⟩ by exact Nat.le_pred_of_lt j.2))
    · exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    · exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    · rcases Finset.mem_image.mp hr with ⟨j, _, rfl⟩
      exact neg_le_neg (hβ_mono.monotone
        (show j ≤ ⟨d - 5, by omega⟩ by exact Nat.le_pred_of_lt j.2))

/-- **Part C**: If $Q^1, Q^2 \in A(\sigma_\bullet, (2, d - 4))$ with opposite root-modulus
orderings $\beta^{(1)}_{d-5} < \gamma^{(1)}_0$ and $\gamma^{(2)}_1 < \beta^{(2)}_0$ are joined by
a continuous path in $R_{3,d}$, then rescaling at the IVT crossing time $s_0 \in (0, 1)$ yields a
coefficient tuple $a \in \mathbb{R}^d$ with sign pattern $\sigma_\bullet$, roots at $\pm 1$, and
at least $d - 4$ negative roots in $[-1, 0)$. -/
theorem exists_rescaled_eval_one_neg_one_of_joinedIn {d : ℕ} (hd : 6 ≤ d)
    {Q1 Q2 : Fin d → ℝ} {β1 β2 : Fin (d - 4) → ℝ} {γ1 γ2 : Fin 2 → ℝ}
    (hQ1_mem : Q1 ∈ realizationSet (sigmaBullet d (by omega)) 2 (d - 4))
    (hQ2_mem : Q2 ∈ realizationSet (sigmaBullet d (by omega)) 2 (d - 4))
    (hβ1_mono : StrictMono β1) (hβ2_mono : StrictMono β2)
    (hγ1_mono : StrictMono γ1) (hγ2_mono : StrictMono γ2)
    (hβ1_0_pos : 0 < β1 ⟨0, by omega⟩) (hβ2_0_pos : 0 < β2 ⟨0, by omega⟩)
    (hγ1_0_pos : 0 < γ1 0) (hγ2_0_pos : 0 < γ2 0)
    (hβ1_lt_γ1 : β1 ⟨d - 5, by omega⟩ < γ1 0)
    (hγ2_lt_β2 : γ2 1 < β2 ⟨0, by omega⟩)
    (hroot1_β : ∀ j : Fin (d - 4), (polyOf Q1).IsRoot (-β1 j))
    (hroot1_γ : ∀ i : Fin 2, (polyOf Q1).IsRoot (γ1 i))
    (hroot2_β : ∀ j : Fin (d - 4), (polyOf Q2).IsRoot (-β2 j))
    (hroot2_γ : ∀ i : Fin 2, (polyOf Q2).IsRoot (γ2 i))
    (hjoin : JoinedIn (R3 d) Q1 Q2) :
    ∃ a : Fin d → ℝ,
      HasSignPattern a (sigmaBullet d (by omega)) ∧
      (polyOf a).eval 1 = 0 ∧
      (polyOf a).eval (-1) = 0 ∧
      d - 4 ≤ ((polyOf a).roots.filter fun r : ℝ ↦ r < 0 ∧ -1 ≤ r).card := by
  classical
  obtain ⟨path, hpath_mem⟩ := hjoin
  let c : ℝ → (Fin d → ℝ) := fun s ↦ path (Set.projIcc 0 1 zero_le_one s)
  have hc_cont : Continuous c := path.continuous.comp continuous_projIcc
  have hc_R3 : ∀ s : ℝ, c s ∈ R3 d := fun s ↦ hpath_mem _
  have hc0 : c 0 = Q1 := by dsimp [c]; simp
  have hc1 : c 1 = Q2 := by dsimp [c]; simp
  let S_cnt : Set (Icc (0 : ℝ) 1) :=
    {s | posRoots (polyOf (c s)) = 2 ∧ negRoots (polyOf (c s)) = d - 4}
  have hS_cnt_open : IsOpen S_cnt := by
    rw [Metric.isOpen_iff]; intro s hs
    obtain ⟨δ_a, hδ_a_pos, hstab⟩ := local_stability_R3 (hc_R3 s) zero_lt_one
    obtain ⟨δ_s, hδ_s_pos, hcont_s⟩ :=
      Metric.continuousAt_iff.mp hc_cont.continuousAt δ_a hδ_a_pos
    refine ⟨δ_s, hδ_s_pos, fun t ht ↦ ?_⟩
    obtain ⟨_, hpos_eq, hneg_eq, _, _⟩ := hstab (c t) (hcont_s ht)
    exact ⟨hpos_eq.trans hs.1, hneg_eq.trans hs.2⟩
  have hS_cnt_closed : IsClosed S_cnt := by
    rw [← isOpen_compl_iff, Metric.isOpen_iff]; intro s hs
    obtain ⟨δ_a, hδ_a_pos, hstab⟩ := local_stability_R3 (hc_R3 s) zero_lt_one
    obtain ⟨δ_s, hδ_s_pos, hcont_s⟩ :=
      Metric.continuousAt_iff.mp hc_cont.continuousAt δ_a hδ_a_pos
    refine ⟨δ_s, hδ_s_pos, fun t ht ht_in ↦ hs ?_⟩
    obtain ⟨_, hpos_eq, hneg_eq, _, _⟩ := hstab (c t) (hcont_s ht)
    exact ⟨hpos_eq.symm.trans ht_in.1, hneg_eq.symm.trans ht_in.2⟩
  have hQ1_real := realizes_iff.mp (mem_realizationSet_iff.mp hQ1_mem)
  have h0_in_S : (⟨0, left_mem_Icc.mpr zero_le_one⟩ : Icc (0 : ℝ) 1) ∈ S_cnt := by
    dsimp [S_cnt]; rw [hc0]; exact ⟨hQ1_real.2.2.1, hQ1_real.2.2.2⟩
  have hS_univ : S_cnt = Set.univ := IsClopen.eq_univ ⟨hS_cnt_closed, hS_cnt_open⟩ ⟨_, h0_in_S⟩
  have hcounts_all : ∀ s ∈ Icc (0 : ℝ) 1,
      posRoots (polyOf (c s)) = 2 ∧ negRoots (polyOf (c s)) = d - 4 := fun s hs ↦ by
    have : (⟨s, hs⟩ : Icc (0 : ℝ) 1) ∈ S_cnt := by rw [hS_univ]; trivial
    exact this
  have hsign_all : ∀ s ∈ Icc (0 : ℝ) 1, HasSignPattern (c s) (sigmaBullet d (by omega)) := by
    intro s hs; rw [hasSignPattern_iff]; intro j
    have hj_ne : c s j ≠ 0 := (mem_R3_iff.mp (hc_R3 s)).2 j
    refine ⟨hj_ne, ?_⟩
    have hj0 := (hasSignPattern_iff.mp hQ1_real.2.1 j).2
    rw [← hc0] at hj0; rw [← hj0, decide_eq_decide]
    have hcont_j : Continuous fun t : ℝ ↦ c t j := (continuous_apply j).comp hc_cont
    by_contra hiff_neg
    have h0_ne : c 0 j ≠ 0 := (mem_R3_iff.mp (hc_R3 0)).2 j
    have ht0 : ∃ t₀ ∈ Icc 0 s, c t₀ j = 0 := by
      rcases lt_or_gt_of_ne h0_ne with h0n | h0p <;> rcases lt_or_gt_of_ne hj_ne with hsn | hsp
      · simp [not_lt.mpr h0n.le, not_lt.mpr hsn.le] at hiff_neg
      · exact intermediate_value_Icc hs.1 hcont_j.continuousOn ⟨h0n.le, hsp.le⟩
      · exact intermediate_value_Icc' hs.1 hcont_j.continuousOn ⟨hsn.le, h0p.le⟩
      · simp [h0p, hsp] at hiff_neg
    obtain ⟨t₀, _, ht₀_zero⟩ := ht0
    exact (mem_R3_iff.mp (hc_R3 t₀)).2 j ht₀_zero
  let f : ℝ → ℝ := fun s ↦ posRootMax (polyOf (c s)) + negRootMin (polyOf (c s))
  have hf_cont : ContinuousOn f (Icc 0 1) := by
    rw [Metric.continuousOn_iff]; intro s hs ε hε
    obtain ⟨δ_a, hδ_a_pos, hstab⟩ := local_stability_R3 (hc_R3 s) (half_pos hε)
    obtain ⟨δ_s, hδ_s_pos, hcont_s⟩ :=
      Metric.continuousAt_iff.mp hc_cont.continuousAt δ_a hδ_a_pos
    refine ⟨δ_s, hδ_s_pos, fun t _ hts ↦ ?_⟩
    obtain ⟨_, _, _, hmin_lt, hmax_lt⟩ := hstab (c t) (hcont_s hts)
    have hcnts := hcounts_all s hs
    have h1 := hmax_lt (by omega)
    have h2 := hmin_lt (by omega)
    rw [Real.dist_eq]
    calc |f t - f s| = |(posRootMax (polyOf (c t)) - posRootMax (polyOf (c s))) +
            (negRootMin (polyOf (c t)) - negRootMin (polyOf (c s)))| := by dsimp [f]; ring_nf
      _ ≤ |posRootMax (polyOf (c t)) - posRootMax (polyOf (c s))| +
            |negRootMin (polyOf (c t)) - negRootMin (polyOf (c s))| := abs_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add h1 h2
      _ = ε := add_halves ε
  obtain ⟨hmax1, hmin1⟩ := extreme_roots_eq hd hQ1_mem hγ1_mono hγ1_0_pos hroot1_γ hβ1_mono
    hβ1_0_pos hroot1_β
  obtain ⟨hmax2, hmin2⟩ := extreme_roots_eq hd hQ2_mem hγ2_mono hγ2_0_pos hroot2_γ hβ2_mono
    hβ2_0_pos hroot2_β
  have hf0_pos : 0 < f 0 := by
    dsimp [f]; rw [hc0, hmax1, hmin1]; linarith [hγ1_mono (by decide : (0 : Fin 2) < 1)]
  have hf1_neg : f 1 < 0 := by
    dsimp [f]; rw [hc1, hmax2, hmin2]
    have hle := hβ2_mono.monotone (show (⟨0, by omega⟩ : Fin (d - 4)) ≤ ⟨d - 5, by omega⟩ from
      Nat.zero_le _)
    linarith
  obtain ⟨s₀, hs₀_mem, hs₀_eq⟩ :=
    intermediate_value_Icc' zero_le_one hf_cont ⟨hf1_neg.le, hf0_pos.le⟩
  let P₀ : ℝ[X] := polyOf (c s₀)
  have hP₀_R3 := mem_R3_iff.mp (hc_R3 s₀)
  have hP₀_nodup : P₀.roots.Nodup := Multiset.nodup_iff_count_le_one.mpr fun r ↦ by
    rw [count_roots]; exact hP₀_R3.1 r
  have hcnt₀ := hcounts_all s₀ hs₀_mem
  let Spos₀ : Finset ℝ := P₀.roots.toFinset.filter (0 < ·)
  let Sneg₀ : Finset ℝ := P₀.roots.toFinset.filter (· < 0)
  have hSpos₀_card : Spos₀.card = 2 := by
    dsimp [Spos₀]
    rw [← Multiset.toFinset_filter, Multiset.toFinset_card_of_nodup (hP₀_nodup.filter _),
      ← Multiset.countP_eq_card_filter, ← posRoots_def, hcnt₀.1]
  have hSneg₀_card : Sneg₀.card = d - 4 := by
    dsimp [Sneg₀]
    rw [← Multiset.toFinset_filter, Multiset.toFinset_card_of_nodup (hP₀_nodup.filter _),
      ← Multiset.countP_eq_card_filter, ← negRoots_def, hcnt₀.2]
  have hSpos₀_ne : Spos₀.Nonempty := Finset.card_pos.mp (by omega)
  have hSneg₀_ne : Sneg₀.Nonempty := Finset.card_pos.mp (by omega)
  let h : ℝ := posRootMax P₀
  have hh_mem : h ∈ Spos₀ := by
    have hmax_mem : Spos₀.max' hSpos₀_ne ∈ Spos₀ := Finset.max'_mem Spos₀ hSpos₀_ne
    have hmax_eq : h = Spos₀.max' hSpos₀_ne := le_antisymm
      (csSup_le hSpos₀_ne fun x hx ↦ Finset.le_max' Spos₀ x hx)
      (le_csSup ⟨Spos₀.max' hSpos₀_ne, fun x hx ↦ Finset.le_max' Spos₀ x hx⟩ hmax_mem)
    rwa [hmax_eq]
  have hh_pos : 0 < h := (Finset.mem_filter.mp hh_mem).2
  have hP₀_h : P₀.eval h = 0 :=
    (mem_roots (polyOf_ne_zero (c s₀))).mp
      (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hh_mem).1)
  let r_min := Sneg₀.min' hSneg₀_ne
  have hr_min_mem : r_min ∈ Sneg₀ := Finset.min'_mem Sneg₀ hSneg₀_ne
  have hmin_eq : negRootMin P₀ = r_min := le_antisymm
    (csInf_le ⟨r_min, fun x hx ↦ Finset.min'_le Sneg₀ x hx⟩ hr_min_mem)
    (le_csInf hSneg₀_ne fun x hx ↦ Finset.min'_le Sneg₀ x hx)
  have hr_min_val : r_min = -h := by
    have hf0 : f s₀ = 0 := hs₀_eq
    dsimp [f] at hf0
    change h + negRootMin P₀ = 0 at hf0
    linarith
  have hP₀_negh : P₀.eval (-h) = 0 := by
    rw [← hr_min_val]
    exact (mem_roots (polyOf_ne_zero (c s₀))).mp
      (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hr_min_mem).1)
  let a : Fin d → ℝ := coeffsOf d (scalePoly d h P₀)
  have ha_poly : polyOf a = scalePoly d h P₀ := polyOf_coeffsOf
    (monic_scalePoly hh_pos.ne' (monic_polyOf _) (natDegree_polyOf _))
    (natDegree_scalePoly hh_pos.ne' (monic_polyOf _) (natDegree_polyOf _))
  refine ⟨a, hasSignPattern_scalePoly hh_pos (hsign_all s₀ hs₀_mem), ?_, ?_, ?_⟩
  · rw [ha_poly, eval_scalePoly, mul_one, hP₀_h, mul_zero]
  · rw [ha_poly, eval_scalePoly, mul_neg_one, hP₀_negh, mul_zero]
  · let Sscaled : Finset ℝ := Sneg₀.image fun r ↦ r / h
    have hSscaled_card : Sscaled.card = d - 4 := by
      have hinj : Function.Injective fun r : ℝ ↦ r / h := fun r₁ r₂ h_eq ↦ by
        have hmul := congrArg (· * h) h_eq
        rwa [div_mul_cancel₀ _ hh_pos.ne', div_mul_cancel₀ _ hh_pos.ne'] at hmul
      rw [Finset.card_image_of_injective _ hinj, hSneg₀_card]
    have hSscaled_sub : Sscaled.val ≤ (polyOf a).roots.filter (fun r : ℝ ↦ r < 0 ∧ -1 ≤ r) := by
      rw [Multiset.le_iff_count]; intro x
      by_cases hx : x ∈ Sscaled
      · rw [Multiset.count_eq_one_of_mem (Finset.nodup _) hx]
        rcases Finset.mem_image.mp hx with ⟨r, hr, rfl⟩
        have hr_neg : r < 0 := (Finset.mem_filter.mp hr).2
        have hr_ge : -h ≤ r := by
          rw [← hr_min_val]; exact Finset.min'_le Sneg₀ r hr
        have hdiv_neg : r / h < 0 := div_neg_of_neg_of_pos hr_neg hh_pos
        have hdiv_ge : -1 ≤ r / h := (le_div_iff₀ hh_pos).mpr (by linarith)
        have hr_ev : P₀.eval r = 0 :=
          (mem_roots (polyOf_ne_zero (c s₀))).mp
            (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hr).1)
        have ha_ev : (polyOf a).eval (r / h) = 0 := by
          rw [ha_poly, eval_scalePoly, mul_div_cancel₀ r hh_pos.ne', hr_ev, mul_zero]
        rw [Multiset.count_filter_of_pos ⟨hdiv_neg, hdiv_ge⟩]
        exact Multiset.one_le_count_iff_mem.mpr ((mem_roots (polyOf_ne_zero a)).mpr ha_ev)
      · rw [Multiset.count_eq_zero_of_notMem hx]; exact Nat.zero_le _
    have hle := Multiset.card_le_card hSscaled_sub
    rw [Finset.card_val, hSscaled_card] at hle
    exact hle

/-! ### Part D: Parity obstruction for even $d$ -/

private lemma not_eval_one_neg_one_of_even {d : ℕ} (hd : 4 ≤ d) (hEven : Even d) {a : Fin d → ℝ}
    (ha : HasSignPattern a (sigmaBullet d hd))
    (h1 : (polyOf a).eval 1 = 0) (hm1 : (polyOf a).eval (-1) = 0) : False := by
  have hsum : (polyOf a).eval 1 + (polyOf a).eval (-1) = 0 := by rw [h1, hm1, add_zero]
  rw [eval_polyOf, eval_polyOf, one_pow, hEven.neg_one_pow] at hsum
  have hterm : ∀ j : Fin d, 0 ≤ a j * 1 ^ j.val + a j * (-1) ^ j.val := by
    intro j
    rcases Nat.even_or_odd j.val with hj_ev | hj_odd
    · rw [one_pow, hj_ev.neg_one_pow, mul_one]
      have hne1 : j.val ≠ 1 := by intro h1eq; rw [h1eq] at hj_ev; exact absurd hj_ev (by decide)
      have hne_pred : j.val ≠ d - 1 := by
        intro hpeq
        have hodd_pred : Odd (d - 1) := by rcases hEven with ⟨k, rfl⟩; exact ⟨k - 1, by omega⟩
        rw [← hpeq] at hodd_pred
        exact (Nat.not_even_iff_odd.mpr hodd_pred) hj_ev
      have hsig : (sigmaBullet d hd).signs j.castSucc = true := by
        rw [sigmaBullet_signs]; simp [j.isLt.ne, hne_pred, hne1]
      have ha_pos : 0 < a j := by
        have hdec := (hasSignPattern_iff.mp ha j).2
        rw [hsig] at hdec; exact of_decide_eq_true hdec
      linarith
    · rw [one_pow, hj_odd.neg_one_pow]; linarith
  have hsum_nn : 0 ≤ ∑ j : Fin d, (a j * 1 ^ j.val + a j * (-1) ^ j.val) :=
    Finset.sum_nonneg fun j _ ↦ hterm j
  have hsum_eq : (1 : ℝ) + ∑ j : Fin d, a j * 1 ^ j.val +
      (1 + ∑ j : Fin d, a j * (-1) ^ j.val) =
      2 + ∑ j : Fin d, (a j * 1 ^ j.val + a j * (-1) ^ j.val) := by
    rw [Finset.sum_add_distrib]; ring
  linarith

/-- **Part D**: When $d \ge 6$ is even, $Q^1$ and $Q^2$ from Part B cannot be joined by a
continuous path in $R_{3,d}$. -/
theorem not_joinedIn_of_even {d : ℕ} (hd : 6 ≤ d) (hEven : Even d)
    {Q1 Q2 : Fin d → ℝ} {β1 β2 : Fin (d - 4) → ℝ} {γ1 γ2 : Fin 2 → ℝ}
    (hQ1_mem : Q1 ∈ realizationSet (sigmaBullet d (by omega)) 2 (d - 4))
    (hQ2_mem : Q2 ∈ realizationSet (sigmaBullet d (by omega)) 2 (d - 4))
    (hβ1_mono : StrictMono β1) (hβ2_mono : StrictMono β2)
    (hγ1_mono : StrictMono γ1) (hγ2_mono : StrictMono γ2)
    (hβ1_0_pos : 0 < β1 ⟨0, by omega⟩) (hβ2_0_pos : 0 < β2 ⟨0, by omega⟩)
    (hγ1_0_pos : 0 < γ1 0) (hγ2_0_pos : 0 < γ2 0)
    (hβ1_lt_γ1 : β1 ⟨d - 5, by omega⟩ < γ1 0)
    (hγ2_lt_β2 : γ2 1 < β2 ⟨0, by omega⟩)
    (hroot1_β : ∀ j : Fin (d - 4), (polyOf Q1).IsRoot (-β1 j))
    (hroot1_γ : ∀ i : Fin 2, (polyOf Q1).IsRoot (γ1 i))
    (hroot2_β : ∀ j : Fin (d - 4), (polyOf Q2).IsRoot (-β2 j))
    (hroot2_γ : ∀ i : Fin 2, (polyOf Q2).IsRoot (γ2 i)) :
    ¬ JoinedIn (R3 d) Q1 Q2 := by
  intro hjoin
  obtain ⟨a, ha_sign, ha1, ham1, _⟩ := exists_rescaled_eval_one_neg_one_of_joinedIn hd hQ1_mem
    hQ2_mem hβ1_mono hβ2_mono hγ1_mono hγ2_mono hβ1_0_pos hβ2_0_pos hγ1_0_pos hγ2_0_pos
    hβ1_lt_γ1 hγ2_lt_β2 hroot1_β hroot1_γ hroot2_β hroot2_γ hjoin
  exact not_eval_one_neg_one_of_even (by omega) hEven ha_sign ha1 ham1

/-! ### Part E: Inductive reduction for odd $d \ge 7$ via Descartes' rule of signs -/

private lemma coeff_comp_neg_X_eq (P : ℝ[X]) (k : ℕ) :
    (P.comp (-X)).coeff k = (-1 : ℝ) ^ k * P.coeff k := by
  rw [Polynomial.comp_eq_sum_left, Polynomial.sum, Polynomial.finsetSum_coeff]
  have hterm : ∀ b : ℕ, (C (P.coeff b) * (-X) ^ b).coeff k =
      if b = k then (-1 : ℝ) ^ b * P.coeff b else 0 := by
    intro b
    have hmul : C (P.coeff b) * (-X : ℝ[X]) ^ b = C (P.coeff b * (-1 : ℝ) ^ b) * X ^ b := by
      have hneg1 : (-X : ℝ[X]) = C (-1 : ℝ) * X := by simp
      rw [hneg1, mul_pow, ← C_pow, ← mul_assoc, ← C_mul]
    rw [hmul, coeff_C_mul, coeff_X_pow]
    split_ifs with hkb hbk
    · subst hbk; ring
    · omega
    · omega
    · simp
  simp_rw [hterm]
  by_cases hk : k ∈ P.support
  · rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hbk; simp [hbk]
    · intro hmem; exact False.elim (hmem hk)
  · rw [Finset.sum_eq_zero]
    · simp only [mem_support_iff, not_not] at hk; simp [hk]
    · intro b hb; have hbk : b ≠ k := fun h ↦ hk (h ▸ hb); simp [hbk]

private lemma signVariations_le_natDegree_sub_two :
    ∀ (n : ℕ) (P : ℝ[X]), 2 ≤ n → P.natDegree = n →
      0 < P.coeff 0 → 0 < P.coeff 1 → 0 < P.coeff 2 →
      P.signVariations ≤ n - 2 ∧
        (P.signVariations = n - 2 → ∀ k, 2 ≤ k → k ≤ n → 0 < (-1 : ℝ) ^ k * P.coeff k) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro P hn hdeg h0 h1 h2
    have hP_ne : P ≠ 0 := by intro h0P; rw [h0P, coeff_zero] at h0; linarith
    rcases eq_or_lt_of_le hn with rfl | hn3
    · have hlc : P.leadingCoeff = P.coeff 2 := by rw [leadingCoeff, hdeg]
      have hnc : P.nextCoeff = P.coeff 1 := by
        rw [Polynomial.nextCoeff_of_natDegree_pos (by omega), hdeg]
      have he1_ne : P.eraseLead ≠ 0 := mt Polynomial.nextCoeff_eq_zero_of_eraseLead_eq_zero
        (by rw [hnc]; exact h1.ne')
      have he1_deg : P.eraseLead.natDegree = 1 := by
        have h := Polynomial.natDegree_eraseLead_add_one (by rw [hnc]; exact h1.ne')
        omega
      have he1_lc : P.eraseLead.leadingCoeff = P.coeff 1 := by
        rw [Polynomial.leadingCoeff_eraseLead_eq_nextCoeff (by rw [hnc]; exact h1.ne'), hnc]
      have he1_nc : P.eraseLead.nextCoeff = P.coeff 0 := by
        rw [Polynomial.nextCoeff_of_natDegree_pos (by omega), he1_deg,
          Polynomial.eraseLead_coeff, hdeg]
        simp
      have hs1 : P.signVariations = P.eraseLead.signVariations := by
        rw [Polynomial.signVariations_eraseLead]
        rw [hlc, hnc, sign_pos h2, sign_pos h1]
      have hs2 : P.eraseLead.signVariations = P.eraseLead.eraseLead.signVariations := by
        symm
        apply Polynomial.signVariations_eraseLead
        rw [he1_lc, he1_nc, sign_pos h1, sign_pos h0]
      have he2_deg : P.eraseLead.eraseLead.natDegree = 0 := by
        refine Nat.eq_zero_of_le_zero
          (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_)
        rw [Polynomial.eraseLead_coeff, he1_deg]
        split_ifs with hk1
        · rfl
        · exact coeff_eq_zero_of_natDegree_lt (by omega)
      have hs3 : P.eraseLead.eraseLead.signVariations = 0 := by
        rw [Polynomial.eq_C_of_natDegree_eq_zero he2_deg, ← monomial_zero_left,
          Polynomial.signVariations_monomial]
      have hsv : P.signVariations = 0 := by omega
      refine ⟨by omega, fun _ k hk1 hk2 ↦ ?_⟩
      have hk : k = 2 := by omega
      subst hk; simpa using h2
    · let Q := P.eraseLead
      have hQ_coeff : ∀ j < n, Q.coeff j = P.coeff j := fun j hj ↦ by
        dsimp [Q]; rw [Polynomial.eraseLead_coeff, hdeg]; simp [hj.ne]
      have hQ0 : 0 < Q.coeff 0 := by rw [hQ_coeff 0 (by omega)]; exact h0
      have hQ1 : 0 < Q.coeff 1 := by rw [hQ_coeff 1 (by omega)]; exact h1
      have hQ2 : 0 < Q.coeff 2 := by rw [hQ_coeff 2 (by omega)]; exact h2
      have hQ_deg_ge : 2 ≤ Q.natDegree := Polynomial.le_natDegree_of_ne_zero hQ2.ne'
      have hQ_deg_le : Q.natDegree ≤ n - 1 := Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
        fun k hk ↦ by
          dsimp [Q]; rw [Polynomial.eraseLead_coeff, hdeg]
          split_ifs with hkn
          · rfl
          · exact coeff_eq_zero_of_natDegree_lt (by omega)
      have hQ_ne : Q ≠ 0 := by intro hQ0'; rw [hQ0', coeff_zero] at hQ0; linarith
      obtain ⟨hQ_le, hQ_eq⟩ := ih Q.natDegree (by omega) Q hQ_deg_ge rfl hQ0 hQ1 hQ2
      have hstep := Polynomial.signVariations_eq_eraseLead_add_ite hP_ne
      change P.signVariations = Q.signVariations +
        if SignType.sign P.leadingCoeff = -SignType.sign Q.leadingCoeff then 1 else 0 at hstep
      have hle_step : P.signVariations ≤ Q.signVariations + 1 := by
        rw [hstep]; split_ifs <;> omega
      refine ⟨by omega, fun hP_eq k hk1 hk2 ↦ ?_⟩
      have hQ_deg_eq : Q.natDegree = n - 1 := by omega
      have hQ_sv_eq : Q.signVariations = Q.natDegree - 2 := by omega
      have hsign_opp : SignType.sign P.leadingCoeff = -SignType.sign Q.leadingCoeff := by
        by_contra hne
        rw [hstep, ite_eq_right_iff.mpr (fun h ↦ absurd h hne), add_zero] at hP_eq
        omega
      rcases lt_or_eq_of_le hk2 with hkn | hkn_eq
      · have hres := hQ_eq hQ_sv_eq k hk1 (by omega)
        rwa [hQ_coeff k hkn] at hres
      · rw [hkn_eq]
        have hprev := hQ_eq hQ_sv_eq (n - 1) (by omega) hQ_deg_eq.ge
        have hQ_lc : Q.coeff (n - 1) = Q.leadingCoeff := by rw [leadingCoeff, hQ_deg_eq]
        rw [hQ_lc] at hprev
        have hP_lc_ne : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP_ne
        have hQ_lc_ne : Q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ_ne
        have hmul_neg : P.leadingCoeff * Q.leadingCoeff < 0 := by
          rcases lt_or_gt_of_ne hP_lc_ne with hp | hp <;>
            rcases lt_or_gt_of_ne hQ_lc_ne with hq | hq
          · simp [sign_neg hp, sign_neg hq] at hsign_opp
          · exact mul_neg_of_neg_of_pos hp hq
          · exact mul_neg_of_pos_of_neg hp hq
          · simp [sign_pos hp, sign_pos hq] at hsign_opp
        have hpow_eq : (-1 : ℝ) ^ n * ((-1 : ℝ) ^ (n - 1)) = -1 := by
          obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
          rw [hm, Nat.add_sub_cancel, pow_succ', mul_assoc, ← mul_pow]
          norm_num
        have hprod_pos : 0 < ((-1 : ℝ) ^ n * P.leadingCoeff) *
            ((-1 : ℝ) ^ (n - 1) * Q.leadingCoeff) := by
          calc ((-1 : ℝ) ^ n * P.leadingCoeff) * ((-1 : ℝ) ^ (n - 1) * Q.leadingCoeff)
              = ((-1 : ℝ) ^ n * (-1 : ℝ) ^ (n - 1)) * (P.leadingCoeff * Q.leadingCoeff) := by ring
            _ = -(P.leadingCoeff * Q.leadingCoeff) := by rw [hpow_eq]; ring
            _ > 0 := neg_pos.mpr hmul_neg
        have hP_lc : P.coeff n = P.leadingCoeff := by rw [leadingCoeff, hdeg]
        rw [hP_lc]
        exact (mul_pos_iff_of_pos_right hprev).mp hprod_pos

private lemma not_eval_one_neg_one_of_odd {d : ℕ} (hd : 7 ≤ d) (hOdd : Odd d) {a : Fin d → ℝ}
    (ha : HasSignPattern a (sigmaBullet d (by omega)))
    (h1 : (polyOf a).eval 1 = 0) (hm1 : (polyOf a).eval (-1) = 0)
    (hneg_cnt : d - 4 ≤ ((polyOf a).roots.filter fun r : ℝ ↦ r < 0 ∧ -1 ≤ r).card) :
    False := by
  let P := polyOf a
  have hP_ne : P ≠ 0 := polyOf_ne_zero a
  have hP_mon : P.Monic := monic_polyOf a
  have hP_deg : P.natDegree = d := natDegree_polyOf a
  have hm1_mem : (-1 : ℝ) ∈ P.roots := (mem_roots hP_ne).mpr hm1
  let S_rem := (P.roots.erase (-1)).filter fun r : ℝ ↦ r < 0 ∧ -1 ≤ r
  have hP_roots_cons : P.roots = (-1 : ℝ) ::ₘ (P.roots.erase (-1)) :=
    (Multiset.cons_erase hm1_mem).symm
  have hfilt_cons : P.roots.filter (fun r : ℝ ↦ r < 0 ∧ -1 ≤ r) = (-1 : ℝ) ::ₘ S_rem := by
    conv_lhs => rw [hP_roots_cons, Multiset.filter_cons_of_pos _ (by norm_num)]
  have hS_rem_pos : 0 < S_rem.card := by
    have hcard := congrArg Multiset.card hfilt_cons
    dsimp [P] at hcard
    rw [Multiset.card_cons] at hcard
    omega
  obtain ⟨r₀, hr₀_mem⟩ := Multiset.card_pos_iff_exists_mem.mp hS_rem_pos
  have hr₀_filt := Multiset.mem_filter.mp hr₀_mem
  have hr₀_erase : r₀ ∈ P.roots.erase (-1) := hr₀_filt.1
  have hr₀_neg : r₀ < 0 := hr₀_filt.2.1
  have hr₀_memP : r₀ ∈ P.roots := Multiset.mem_of_mem_erase hr₀_erase
  let δ := -r₀
  have hδ_pos : 0 < δ := neg_pos.mpr hr₀_neg
  have hP_r₀ : P.IsRoot r₀ := (mem_roots hP_ne).mp hr₀_memP
  obtain ⟨U, hPU⟩ := Polynomial.dvd_iff_isRoot.mpr hP_r₀
  have hXU : P = (X + C δ) * U := by
    rwa [show X + C δ = X - C r₀ by dsimp [δ]; rw [map_neg, sub_eq_add_neg]]
  have hU_ne : U ≠ 0 := right_ne_zero_of_mul (hXU ▸ hP_ne)
  have hU_mon : U.Monic := (monic_X_add_C δ).of_mul_monic_left (hXU ▸ hP_mon)
  have hU_deg : U.natDegree = d - 1 := by
    have h := congrArg Polynomial.natDegree hXU
    rw [hP_deg, Polynomial.natDegree_mul (X_add_C_ne_zero δ) hU_ne,
      Polynomial.natDegree_X_add_C] at h
    omega
  have hP_roots_eq : P.roots = r₀ ::ₘ U.roots := by
    rw [hXU, Polynomial.roots_mul (hXU ▸ hP_ne), Polynomial.roots_X_add_C]
    simp [δ]
  have hU_roots_eq : U.roots = P.roots.erase r₀ := by rw [hP_roots_eq, Multiset.erase_cons_head]
  have hU_eval1 : U.eval 1 = 0 := by
    have hev : P.eval 1 = (1 + δ) * U.eval 1 := by rw [hXU]; simp
    rw [h1] at hev
    exact (mul_eq_zero.mp hev.symm).resolve_left (by linarith)
  have hUm1 : U.eval (-1) = 0 := by
    have hm1_U : (-1 : ℝ) ∈ U.roots := by
      rw [hU_roots_eq]
      by_cases hreq : r₀ = -1
      · simpa [hreq] using hr₀_erase
      · exact Multiset.mem_erase_of_ne (Ne.symm hreq) |>.mpr hm1_mem
    exact (mem_roots hU_ne).mp hm1_U
  have hU_neg_cnt : d - 5 ≤ U.roots.countP (· < 0) := by
    classical
    have hle1 : P.roots.filter (fun r : ℝ ↦ r < 0 ∧ -1 ≤ r) ≤ P.roots.filter (· < 0) := by
      rw [Multiset.le_iff_count]; intro r
      by_cases hr : r < 0 ∧ -1 ≤ r
      · rw [Multiset.count_filter_of_pos (p := fun x : ℝ ↦ x < 0 ∧ -1 ≤ x) hr,
          Multiset.count_filter_of_pos (p := (· < 0)) hr.1]
      · rw [Multiset.count_filter_of_neg (p := fun x : ℝ ↦ x < 0 ∧ -1 ≤ x) hr]
        exact Nat.zero_le _
    have hcard_lt : (P.roots.filter (· < 0)).card = 1 + (U.roots.filter (· < 0)).card := by
      rw [hP_roots_eq, Multiset.filter_cons_of_pos (p := (· < 0)) _ hr₀_neg, Multiset.card_cons]
      omega
    have hcard_le := Multiset.card_le_card hle1
    dsimp [P] at hcard_le hcard_lt
    rw [Multiset.countP_eq_card_filter]; omega
  have ha_coeff : ∀ k : ℕ, P.coeff k = δ * U.coeff k + (if 1 ≤ k then U.coeff (k - 1) else 0) :=
    fun k ↦ by
      rw [hXU, add_mul, mul_comm (C δ) U, coeff_add, coeff_mul_C]
      rcases k with _ | k
      · simp [mul_comm]
      · simp [coeff_X_mul]; ring
  have hP_pos : ∀ k, (k = 0 ∨ (2 ≤ k ∧ k ≤ d - 2)) → 0 < P.coeff k := fun k hk ↦ by
    have hk_lt : k < d := by rcases hk with rfl | ⟨_, h2⟩ <;> omega
    dsimp [P]; rw [coeff_polyOf_of_lt a hk_lt]
    have hsig : (sigmaBullet d (by omega)).signs (⟨k, hk_lt⟩ : Fin d).castSucc = true := by
      rcases hk with rfl | ⟨h2a, h2b⟩
      · exact sigmaBullet_signs_zero d (by omega)
      · exact sigmaBullet_signs_mid d (by omega) h2a h2b
    have hdec := (hasSignPattern_iff.mp ha ⟨k, hk_lt⟩).2
    rw [hsig] at hdec; exact of_decide_eq_true hdec
  have hP_neg : ∀ k, (k = 1 ∨ k = d - 1) → P.coeff k < 0 := fun k hk ↦ by
    have hk_lt : k < d := by rcases hk with rfl | rfl <;> omega
    dsimp [P]; rw [coeff_polyOf_of_lt a hk_lt]
    have hsig : (sigmaBullet d (by omega)).signs (⟨k, hk_lt⟩ : Fin d).castSucc = false := by
      rcases hk with rfl | rfl
      · exact sigmaBullet_signs_one d (by omega)
      · exact sigmaBullet_signs_pred d (by omega)
    have hne := (hasSignPattern_iff.mp ha ⟨k, hk_lt⟩).1
    have hdec := (hasSignPattern_iff.mp ha ⟨k, hk_lt⟩).2
    rw [hsig] at hdec
    exact lt_of_le_of_ne (not_lt.mp (of_decide_eq_false hdec)) hne
  let m := d - 1
  have hm_even : Even m := by rcases hOdd with ⟨k, rfl⟩; exact ⟨k, by omega⟩
  have hU_m : U.coeff m = 1 := by
    dsimp [m]; rw [← hU_deg, ← leadingCoeff, hU_mon.leadingCoeff]
  have hU0 : 0 < U.coeff 0 := by
    have h := ha_coeff 0; simp at h; have := hP_pos 0 (Or.inl rfl); nlinarith
  have hU1 : U.coeff 1 < 0 := by
    have h := ha_coeff 1; simp at h; have := hP_neg 1 (Or.inl rfl); nlinarith
  have hU2 : 0 < U.coeff 2 := by
    have h := ha_coeff 2; simp at h; have := hP_pos 2 (Or.inr ⟨le_rfl, by omega⟩); nlinarith
  have hU_pred : U.coeff (m - 1) < 0 := by
    have h := ha_coeff d
    have h1d : 1 ≤ d := by omega
    simp only [h1d, ↓reduceIte] at h
    have hPd : P.coeff d = 1 := coeff_polyOf_self a
    have hUd : U.coeff d = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    have h_m1 : U.coeff (m - 1) < 0 := by
      have hm_eq := ha_coeff m
      have h1m : 1 ≤ m := by omega
      simp only [h1m, ↓reduceIte] at hm_eq
      have hPm := hP_neg m (Or.inr rfl)
      rw [hU_m, mul_one] at hm_eq
      linarith
    exact h_m1
  have hU_m2 : 0 < U.coeff (m - 2) := by
    have hm_eq := ha_coeff (m - 1)
    have h1m : 1 ≤ m - 1 := by omega
    simp only [h1m, ↓reduceIte] at hm_eq
    have hP_m1 := hP_pos (m - 1) (Or.inr ⟨by omega, by omega⟩)
    have hsub : m - 1 - 1 = m - 2 := by omega
    rw [hsub] at hm_eq
    nlinarith
  let W := U.comp (-X)
  have hW_coeff : ∀ k : ℕ, W.coeff k = (-1 : ℝ) ^ k * U.coeff k := coeff_comp_neg_X_eq U
  have hW_deg : W.natDegree = m := by
    refine le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_)
      (le_natDegree_of_ne_zero ?_)
    · rw [hW_coeff, coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
    · rw [hW_coeff, hm_even.neg_one_pow, one_mul, hU_m]; exact one_ne_zero
  have hW0 : 0 < W.coeff 0 := by rw [hW_coeff]; simp [hU0]
  have hW1 : 0 < W.coeff 1 := by rw [hW_coeff]; simp; linarith
  have hW2 : 0 < W.coeff 2 := by rw [hW_coeff]; simp [hU2]
  have hW_m : 0 < W.coeff m := by rw [hW_coeff, hm_even.neg_one_pow, one_mul, hU_m]; exact one_pos
  have hW_m1 : 0 < W.coeff (m - 1) := by
    have hodd_m1 : Odd (m - 1) := by rcases hm_even with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
    rw [hW_coeff, hodd_m1.neg_one_pow]; linarith
  have hW_m2 : 0 < W.coeff (m - 2) := by
    have hev_m2 : Even (m - 2) := by rcases hm_even with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
    rw [hW_coeff, hev_m2.neg_one_pow, one_mul]; exact hU_m2
  have hW_sv1 : W.signVariations = W.eraseLead.signVariations := by
    symm
    apply Polynomial.signVariations_eraseLead
    rw [leadingCoeff, hW_deg, Polynomial.nextCoeff_of_natDegree_pos (by omega), hW_deg,
      sign_pos hW_m, sign_pos hW_m1]
  have hW1_nc : W.nextCoeff = W.coeff (m - 1) := by
    rw [Polynomial.nextCoeff_of_natDegree_pos (by omega), hW_deg]
  have hW1_deg : W.eraseLead.natDegree = m - 1 := by
    have h := Polynomial.natDegree_eraseLead_add_one (by rw [hW1_nc]; exact hW_m1.ne')
    omega
  have hW_sv2 : W.eraseLead.signVariations = W.eraseLead.eraseLead.signVariations := by
    symm
    apply Polynomial.signVariations_eraseLead
    rw [Polynomial.leadingCoeff_eraseLead_eq_nextCoeff (by rw [hW1_nc]; exact hW_m1.ne'), hW1_nc,
      Polynomial.nextCoeff_of_natDegree_pos (by omega), hW1_deg, Polynomial.eraseLead_coeff,
      hW_deg]
    split_ifs with h
    · omega
    · rw [show m - 1 - 1 = m - 2 by omega, sign_pos hW_m1, sign_pos hW_m2]
  let W₂ := W.eraseLead.eraseLead
  have hW₂_nc : W.eraseLead.nextCoeff = W.coeff (m - 2) := by
    rw [Polynomial.nextCoeff_of_natDegree_pos (by omega), hW1_deg, Polynomial.eraseLead_coeff,
      hW_deg]
    split_ifs with h
    · omega
    · rw [show m - 1 - 1 = m - 2 by omega]
  have hW₂_deg : W₂.natDegree = m - 2 := by
    have h := Polynomial.natDegree_eraseLead_add_one (by rw [hW₂_nc]; exact hW_m2.ne')
    dsimp [W₂]; omega
  have hW₂_coeff : ∀ k ≤ m - 2, W₂.coeff k = W.coeff k := fun k hk ↦ by
    dsimp [W₂]
    rw [Polynomial.eraseLead_coeff, hW1_deg, ite_eq_right_iff.mpr (fun _ ↦ by omega),
      Polynomial.eraseLead_coeff, hW_deg, ite_eq_right_iff.mpr (fun _ ↦ by omega)]
  obtain ⟨hW₂_le, hW₂_eq⟩ := signVariations_le_natDegree_sub_two (m - 2) W₂ (by omega) hW₂_deg
    (by rw [hW₂_coeff 0 (by omega)]; exact hW0)
    (by rw [hW₂_coeff 1 (by omega)]; exact hW1)
    (by rw [hW₂_coeff 2 (by omega)]; exact hW2)
  have hdesc := (Polynomial.descartes_rule_of_signs_neg U).1
  have hW₂_sv_eq : W₂.signVariations = (m - 2) - 2 := by
    change U.roots.countP (· < 0) ≤ W.signVariations at hdesc
    rw [hW_sv1, hW_sv2] at hdesc
    change U.roots.countP (· < 0) ≤ W₂.signVariations at hdesc
    omega
  have hU_mid : ∀ k, 2 ≤ k → k ≤ m - 2 → 0 < U.coeff k := fun k hk1 hk2 ↦ by
    have h := hW₂_eq hW₂_sv_eq k hk1 hk2
    rw [hW₂_coeff k hk2, hW_coeff] at h
    have hsq : (-1 : ℝ) ^ k * ((-1 : ℝ) ^ k * U.coeff k) = U.coeff k := by
      rw [← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
    rwa [hsq] at h
  have hU_sign : HasSignPattern (coeffsOf m U) (sigmaBullet m (by omega)) := by
    rw [hasSignPattern_iff]; intro j
    rw [coeffsOf_apply, sigmaBullet_signs]
    have hj_ne_m : j.val ≠ m := j.isLt.ne
    simp only [Fin.val_castSucc, hj_ne_m, ↓reduceIte]
    split_ifs with hjm1 hj1
    · refine ⟨?_, ?_⟩
      · rw [hjm1]; exact hU_pred.ne
      · rw [hjm1]; simp [not_lt.mpr hU_pred.le]
    · exact ⟨by rw [hj1]; exact hU1.ne, by rw [hj1]; simp [not_lt.mpr hU1.le]⟩
    · have hpos : 0 < U.coeff j.val := by
        rcases eq_or_ne j.val 0 with hj0 | hj0
        · rw [hj0]; exact hU0
        · exact hU_mid j.val (by omega) (by omega)
      exact ⟨hpos.ne', decide_eq_true hpos⟩
  have hU_poly : polyOf (coeffsOf m U) = U := polyOf_coeffsOf hU_mon hU_deg
  exact not_eval_one_neg_one_of_even (by omega) hm_even hU_sign
    (by rw [hU_poly]; exact hU_eval1) (by rw [hU_poly]; exact hUm1)

/-- **Part E**: When $d \ge 7$ is odd, $Q^1$ and $Q^2$ from Part B cannot be joined by a
continuous path in $R_{3,d}$. -/
theorem not_joinedIn_of_odd {d : ℕ} (hd : 7 ≤ d) (hOdd : Odd d)
    {Q1 Q2 : Fin d → ℝ} {β1 β2 : Fin (d - 4) → ℝ} {γ1 γ2 : Fin 2 → ℝ}
    (hQ1_mem : Q1 ∈ realizationSet (sigmaBullet d (by omega)) 2 (d - 4))
    (hQ2_mem : Q2 ∈ realizationSet (sigmaBullet d (by omega)) 2 (d - 4))
    (hβ1_mono : StrictMono β1) (hβ2_mono : StrictMono β2)
    (hγ1_mono : StrictMono γ1) (hγ2_mono : StrictMono γ2)
    (hβ1_0_pos : 0 < β1 ⟨0, by omega⟩) (hβ2_0_pos : 0 < β2 ⟨0, by omega⟩)
    (hγ1_0_pos : 0 < γ1 0) (hγ2_0_pos : 0 < γ2 0)
    (hβ1_lt_γ1 : β1 ⟨d - 5, by omega⟩ < γ1 0)
    (hγ2_lt_β2 : γ2 1 < β2 ⟨0, by omega⟩)
    (hroot1_β : ∀ j : Fin (d - 4), (polyOf Q1).IsRoot (-β1 j))
    (hroot1_γ : ∀ i : Fin 2, (polyOf Q1).IsRoot (γ1 i))
    (hroot2_β : ∀ j : Fin (d - 4), (polyOf Q2).IsRoot (-β2 j))
    (hroot2_γ : ∀ i : Fin 2, (polyOf Q2).IsRoot (γ2 i)) :
    ¬ JoinedIn (R3 d) Q1 Q2 := by
  intro hjoin
  obtain ⟨a, ha_sign, ha1, ham1, hneg_cnt⟩ := exists_rescaled_eval_one_neg_one_of_joinedIn
    (by omega) hQ1_mem hQ2_mem hβ1_mono hβ2_mono hγ1_mono hγ2_mono hβ1_0_pos hβ2_0_pos hγ1_0_pos
    hγ2_0_pos hβ1_lt_γ1 hγ2_lt_β2 hroot1_β hroot1_γ hroot2_β hroot2_γ hjoin
  exact not_eval_one_neg_one_of_odd hd hOdd ha_sign ha1 ham1 hneg_cnt

/-! ### Theorem 1(1): Non-emptiness and disconnectedness of $A(\sigma_\bullet, (2, d - 4))$ -/

/-- For every $d \ge 6$, $Q^1, Q^2 \in A(\sigma_\bullet, (2, d - 4))$ from Part B are not joined
in $R_{3,d}$ and therefore lie in distinct connected components of $R_{3,d}$. -/
theorem exists_distinct_components_sigmaBullet {d : ℕ} (hd : 6 ≤ d) :
    ∃ Q1 ∈ realizationSet (sigmaBullet d (by omega)) 2 (d - 4),
      ∃ Q2 ∈ realizationSet (sigmaBullet d (by omega)) 2 (d - 4),
        ¬ JoinedIn (R3 d) Q1 Q2 ∧
          connectedComponentIn (R3 d) Q1 ≠ connectedComponentIn (R3 d) Q2 := by
  obtain ⟨Q1, Q2, β1, β2, γ1, γ2, hQ1_mem, hQ2_mem, hβ1_mono, hβ2_mono, hγ1_mono, hγ2_mono,
    hβ1_0, hβ2_0, hγ1_0, hγ2_0, hβ1_γ1, hγ2_β2, hr1β, hr1γ, hr2β, hr2γ⟩ :=
    exists_two_realizations_sigmaBullet hd
  have hnot_join : ¬ JoinedIn (R3 d) Q1 Q2 := by
    rcases Nat.even_or_odd d with hEven | hOdd
    · exact not_joinedIn_of_even hd hEven hQ1_mem hQ2_mem hβ1_mono hβ2_mono hγ1_mono hγ2_mono
        hβ1_0 hβ2_0 hγ1_0 hγ2_0 hβ1_γ1 hγ2_β2 hr1β hr1γ hr2β hr2γ
    · have hd7 : 7 ≤ d := by rcases hOdd with ⟨k, hk⟩; omega
      exact not_joinedIn_of_odd hd7 hOdd hQ1_mem hQ2_mem hβ1_mono hβ2_mono hγ1_mono
        hγ2_mono hβ1_0 hβ2_0 hγ1_0 hγ2_0 hβ1_γ1 hγ2_β2 hr1β hr1γ hr2β hr2γ
  refine ⟨Q1, hQ1_mem, Q2, hQ2_mem, hnot_join, fun hcomp ↦ hnot_join ?_⟩
  have hQ1_R3 : Q1 ∈ R3 d := (realizes_iff.mp (mem_realizationSet_iff.mp hQ1_mem)).1
  have hQ2_R3 : Q2 ∈ R3 d := (realizes_iff.mp (mem_realizationSet_iff.mp hQ2_mem)).1
  have hQ2_in : Q2 ∈ connectedComponentIn (R3 d) Q1 := by
    rw [hcomp]; exact mem_connectedComponentIn hQ2_R3
  have hopen_comp : IsOpen (connectedComponentIn (R3 d) Q1) := (isOpen_R3 d).connectedComponentIn
  have hpc : IsPathConnected (connectedComponentIn (R3 d) Q1) :=
    hopen_comp.isConnected_iff_isPathConnected.mp
      (isConnected_connectedComponentIn_iff.mpr hQ1_R3)
  exact (hpc.joinedIn Q1 (mem_connectedComponentIn hQ1_R3) Q2 hQ2_in).mono
    (connectedComponentIn_subset _ _)

/-- **Theorem 1(1)** (`\label{tmbasic}` (1)): For every $d \ge 6$, the realization set
$A(\sigma_\bullet, (2, d - 4))$ is non-empty, meets more than one connected component of
$R_{3,d}$, and is therefore not connected. -/
theorem theorem1_part1 {d : ℕ} (hd : 6 ≤ d) :
    (realizationSet (sigmaBullet d (by omega)) 2 (d - 4)).Nonempty ∧
      (∃ Q1 ∈ realizationSet (sigmaBullet d (by omega)) 2 (d - 4),
        ∃ Q2 ∈ realizationSet (sigmaBullet d (by omega)) 2 (d - 4),
          connectedComponentIn (R3 d) Q1 ≠ connectedComponentIn (R3 d) Q2) ∧
      ¬ IsConnected (realizationSet (sigmaBullet d (by omega)) 2 (d - 4)) := by
  obtain ⟨Q1, hQ1_mem, Q2, hQ2_mem, hnot_join, hcomp⟩ := exists_distinct_components_sigmaBullet hd
  refine ⟨⟨Q1, hQ1_mem⟩, ⟨Q1, hQ1_mem, Q2, hQ2_mem, hcomp⟩, fun hconn ↦ hnot_join ?_⟩
  have hpc : IsPathConnected (realizationSet (sigmaBullet d (by omega)) 2 (d - 4)) :=
    (isOpen_realizationSet (sigmaBullet d (by omega)) 2 (d - 4))
      |>.isConnected_iff_isPathConnected.mp hconn
  exact (hpc.joinedIn Q1 hQ1_mem Q2 hQ2_mem).mono
    (fun _ ha ↦ (realizes_iff.mp (mem_realizationSet_iff.mp ha)).1)

/-- **Theorem 1(1) (disconnectedness)**: For every $d \ge 6$, $A(\sigma_\bullet, (2, d - 4))$ is
not connected (`\label{tmbasic}` (1)). -/
theorem theorem1_part1_not_isConnected {d : ℕ} (hd : 6 ≤ d) :
    ¬ IsConnected (realizationSet (sigmaBullet d (by omega)) 2 (d - 4)) :=
  (theorem1_part1 hd).2.2

end

end Papers.arxiv_2109_07182

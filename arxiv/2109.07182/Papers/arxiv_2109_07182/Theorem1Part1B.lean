module

public import Papers.arxiv_2109_07182.Defs
import Papers.arxiv_2109_07182.Perturbation
import Papers.arxiv_2109_07182.Z2Action
import Papers.arxiv_2109_07182.Theorem1Part1A
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Theorem 1(1), Part B: Construction of $Q^1, Q^2 \in A(\sigma_\bullet, (2, d - 4))$

This module formalizes Part B of the proof of Theorem 1(1) (`\label{tmbasic}` (1)) of Kostov
(`arXiv:2109.07182`): starting from the canonical hyperbolic polynomial $Q^*$ of Part A, it
deforms along $\tilde{Q}_t = Q^* + t x^2 \prod_{j=1}^{d-4}(x + \beta_j)$ and uses the reciprocal
transformation $x^d Q(1/x)/Q(0)$ (or a linear perturbation at a simultaneous double root) to
construct $Q^1, Q^2 \in A(\sigma_\bullet, (2, d - 4))$ with opposite root-modulus orderings
$\beta^{(1)}_{d-5} < \gamma^{(1)}_0$ (`\label{eqQ1}`) and $\gamma^{(2)}_1 < \beta^{(2)}_0$
(`\label{eqQ2}`).

## Main declarations

- `exists_two_realizations_sigmaBullet`: Part B construction of $Q^1$ and $Q^2$ in
  $A(\sigma_\bullet, (2, d - 4))$ with opposite extreme-root orderings.

## Source correspondence

- `disconnect.tex` (`arXiv:2109.07182`, CC0 1.0):
  Section 3, Part B (`\label{secprtmbasic}`, lines 520–607, `\label{eqQ1}`, `\label{eqQ2}`).
-/

namespace Papers.arxiv_2109_07182

open Polynomial Metric Set

public section

private lemma exists_valley_crit (QStar R : ℝ[X]) {u v : ℝ} (huv : u < v)
    (hu0 : QStar.eval u = 0) (hv0 : QStar.eval v = 0)
    (hQ_neg : ∀ x ∈ Ioo u v, QStar.eval x < 0)
    (hR_pos : ∀ x ∈ Icc u v, 0 < R.eval x) :
    ∃ t_crit > 0,
      (∀ t : ℝ, 0 < t → t < t_crit →
        ∃ x₁ ∈ Ioo u v, ∃ x₂ ∈ Ioo u v, x₁ < x₂ ∧
          (QStar + C t * R).eval x₁ = 0 ∧ (QStar + C t * R).eval x₂ = 0) ∧
      (∃ x₀ ∈ Ioo u v, (QStar + C t_crit * R).eval x₀ = 0 ∧
        ∀ x ∈ Icc u v, 0 ≤ (QStar + C t_crit * R).eval x) ∧
      (∀ t : ℝ, t_crit < t → ∀ x ∈ Icc u v, 0 < (QStar + C t * R).eval x) := by
  have hIcc_ne : (Icc u v).Nonempty := ⟨u, left_mem_Icc.mpr huv.le⟩
  let minVal : ℝ → ℝ := fun t ↦ sInf ((fun x ↦ (QStar + C t * R).eval x) '' Icc u v)
  have hmin_att : ∀ t : ℝ, ∃ x ∈ Icc u v, (QStar + C t * R).eval x = minVal t := fun t ↦ by
    obtain ⟨x, hx, hx_eq⟩ :=
      (isCompact_Icc.image (QStar + C t * R).continuous).sInf_mem (hIcc_ne.image _)
    exact ⟨x, hx, hx_eq⟩
  have hmin_le : ∀ (t x : ℝ), x ∈ Icc u v → minVal t ≤ (QStar + C t * R).eval x := fun t x hx ↦
    csInf_le (isCompact_Icc.image (QStar + C t * R).continuous).bddBelow ⟨x, hx, rfl⟩
  let Rmin : ℝ := sInf ((fun x ↦ R.eval x) '' Icc u v)
  have hRmin_pos : 0 < Rmin := by
    obtain ⟨x, hx, hx_eq⟩ :=
      (isCompact_Icc.image R.continuous).sInf_mem (hIcc_ne.image _)
    dsimp [Rmin]; rw [← hx_eq]; exact hR_pos x hx
  have hRmin_le : ∀ x ∈ Icc u v, Rmin ≤ R.eval x := fun x hx ↦
    csInf_le (isCompact_Icc.image R.continuous).bddBelow ⟨x, hx, rfl⟩
  let Rmax : ℝ := sSup ((fun x ↦ |R.eval x|) '' Icc u v)
  have hRmax_ge : ∀ x ∈ Icc u v, |R.eval x| ≤ Rmax := fun x hx ↦
    le_csSup (isCompact_Icc.image (continuous_abs.comp R.continuous)).bddAbove ⟨x, hx, rfl⟩
  have hmin_cont : Continuous minVal := by
    rw [Metric.continuous_iff]; intro t ε hε
    refine ⟨ε / (Rmax + 1), div_pos hε (by
      have hnn : 0 ≤ Rmax := (abs_nonneg _).trans (hRmax_ge u (left_mem_Icc.mpr huv.le))
      linarith), fun s hs ↦ ?_⟩
    obtain ⟨xs, hxs, hxs_eq⟩ := hmin_att s; obtain ⟨xt, hxt, hxt_eq⟩ := hmin_att t
    have h1 : minVal t ≤ minVal s + |s - t| * Rmax := by
      have hle := hmin_le t xs hxs
      have hdiff : (QStar + C t * R).eval xs =
          (QStar + C s * R).eval xs + (t - s) * R.eval xs := by
        simp only [eval_add, eval_mul, eval_C]; ring
      have hbound : (t - s) * R.eval xs ≤ |s - t| * Rmax :=
        (le_abs_self _).trans (by
          rw [abs_mul, abs_sub_comm]
          exact mul_le_mul_of_nonneg_left (hRmax_ge xs hxs) (abs_nonneg _))
      linarith
    have h2 : minVal s ≤ minVal t + |s - t| * Rmax := by
      have hle := hmin_le s xt hxt
      have hdiff : (QStar + C s * R).eval xt =
          (QStar + C t * R).eval xt + (s - t) * R.eval xt := by
        simp only [eval_add, eval_mul, eval_C]; ring
      have hbound : (s - t) * R.eval xt ≤ |s - t| * Rmax :=
        (le_abs_self _).trans (by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hRmax_ge xt hxt) (abs_nonneg _))
      linarith
    have hmul_lt : |s - t| * Rmax < ε := by
      rw [Real.dist_eq] at hs
      have hnn : 0 ≤ Rmax := (abs_nonneg _).trans (hRmax_ge u (left_mem_Icc.mpr huv.le))
      have h1 : |s - t| * (Rmax + 1) < ε := (lt_div_iff₀ (by linarith)).mp hs
      nlinarith [abs_nonneg (s - t)]
    rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩
  have hmin0_neg : minVal 0 < 0 := by
    let m := (u + v) / 2
    have hm_Ioo : m ∈ Ioo u v := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
    have hle := hmin_le 0 m (Ioo_subset_Icc_self hm_Ioo)
    have hQ0 : (QStar + C (0 : ℝ) * R).eval m = QStar.eval m := by simp
    linarith [hQ_neg m hm_Ioo]
  have hmin_mono : ∀ {s t : ℝ}, s < t → minVal s + (t - s) * Rmin ≤ minVal t := by
    intro s t hst; obtain ⟨xt, hxt, hxt_eq⟩ := hmin_att t
    have hle := hmin_le s xt hxt
    have heq : (QStar + C t * R).eval xt = (QStar + C s * R).eval xt + (t - s) * R.eval xt := by
      simp only [eval_add, eval_mul, eval_C]; ring
    have hR : (t - s) * Rmin ≤ (t - s) * R.eval xt :=
      mul_le_mul_of_nonneg_left (hRmin_le xt hxt) (by linarith)
    linarith
  let T : ℝ := (-minVal 0) / Rmin + 1
  have hT_pos : 0 < T := by
    have : 0 < (-minVal 0) / Rmin := div_pos (neg_pos.mpr hmin0_neg) hRmin_pos; linarith
  have hminT_pos : 0 < minVal T := by
    have h1 := hmin_mono hT_pos
    have h2 : T * Rmin = -minVal 0 + Rmin := by dsimp [T]; field_simp [hRmin_pos.ne']
    linarith
  obtain ⟨t_crit, ht_mem, ht_eq⟩ :=
    intermediate_value_Icc hT_pos.le hmin_cont.continuousOn ⟨hmin0_neg.le, hminT_pos.le⟩
  have ht_pos : 0 < t_crit := by
    rcases eq_or_lt_of_le ht_mem.1 with h0 | hpos
    · rw [← h0] at ht_eq; linarith
    · exact hpos
  refine ⟨t_crit, ht_pos, ?_, ?_, ?_⟩
  · intro t ht0 htt
    have hmin_t_neg : minVal t < 0 := by
      have h1 := hmin_mono htt
      have h2 : 0 < (t_crit - t) * Rmin := mul_pos (by linarith) hRmin_pos
      linarith
    obtain ⟨xm, hxm_Icc, hxm_eq⟩ := hmin_att t
    have hu_pos : 0 < (QStar + C t * R).eval u := by
      simp only [eval_add, eval_mul, eval_C, hu0, zero_add]
      exact mul_pos ht0 (hR_pos u (left_mem_Icc.mpr huv.le))
    have hv_pos : 0 < (QStar + C t * R).eval v := by
      simp only [eval_add, eval_mul, eval_C, hv0, zero_add]
      exact mul_pos ht0 (hR_pos v (right_mem_Icc.mpr huv.le))
    have hxm_Ioo : xm ∈ Ioo u v :=
      ⟨lt_of_le_of_ne hxm_Icc.1 (fun h ↦ by rw [h, hxm_eq] at hu_pos; linarith),
       lt_of_le_of_ne hxm_Icc.2 (fun h ↦ by rw [← h, hxm_eq] at hv_pos; linarith)⟩
    obtain ⟨x₁, hx₁, hx₁_ev⟩ := exists_root_Ioo_of_mul_neg (QStar + C t * R) hxm_Ioo.1
      (mul_neg_of_pos_of_neg hu_pos (by linarith))
    obtain ⟨x₂, hx₂, hx₂_ev⟩ := exists_root_Ioo_of_mul_neg (QStar + C t * R) hxm_Ioo.2
      (mul_neg_of_neg_of_pos (by linarith) hv_pos)
    exact ⟨x₁, ⟨hx₁.1, hx₁.2.trans hxm_Ioo.2⟩, x₂, ⟨hxm_Ioo.1.trans hx₂.1, hx₂.2⟩,
      hx₁.2.trans hx₂.1, hx₁_ev, hx₂_ev⟩
  · obtain ⟨x₀, hx₀_Icc, hx₀_eq⟩ := hmin_att t_crit
    have hu_pos : 0 < (QStar + C t_crit * R).eval u := by
      simp only [eval_add, eval_mul, eval_C, hu0, zero_add]
      exact mul_pos ht_pos (hR_pos u (left_mem_Icc.mpr huv.le))
    have hv_pos : 0 < (QStar + C t_crit * R).eval v := by
      simp only [eval_add, eval_mul, eval_C, hv0, zero_add]
      exact mul_pos ht_pos (hR_pos v (right_mem_Icc.mpr huv.le))
    refine ⟨x₀,
      ⟨lt_of_le_of_ne hx₀_Icc.1 (fun h ↦ by rw [h, hx₀_eq, ht_eq] at hu_pos; linarith),
       lt_of_le_of_ne hx₀_Icc.2 (fun h ↦ by rw [← h, hx₀_eq, ht_eq] at hv_pos; linarith)⟩,
      hx₀_eq.trans ht_eq, fun x hx ↦ by linarith [hmin_le t_crit x hx]⟩
  · intro t htt x hx
    have h1 := hmin_mono htt
    have h2 : 0 < (t - t_crit) * Rmin := mul_pos (by linarith) hRmin_pos
    linarith [hmin_le t x hx]

private lemma partB_recip_core {d : ℕ} (hd : 6 ≤ d)
    (Q : Fin d → ℝ) (β : Fin (d - 4) → ℝ) (γ : Fin 2 → ℝ)
    (hQ_mem : Q ∈ realizationSet (sigmaBullet d (by omega)) 2 (d - 4))
    (hβ_mono : StrictMono β) (hγ_mono : StrictMono γ)
    (hβ_0_pos : 0 < β ⟨0, by omega⟩) (hγ_0_pos : 0 < γ 0)
    (hroot_β : ∀ j : Fin (d - 4), (polyOf Q).IsRoot (-β j))
    (hroot_γ : ∀ i : Fin 2, (polyOf Q).IsRoot (γ i)) :
    let n := d - 4
    let Q' : Fin d → ℝ := coeffsOf d (recipPoly d (polyOf Q))
    let β' : Fin n → ℝ := fun j ↦ (β ⟨n - 1 - j.val, by omega⟩)⁻¹
    let γ' : Fin 2 → ℝ := ![(γ 1)⁻¹, (γ 0)⁻¹]
    Q' ∈ realizationSet (sigmaBullet d (by omega)) 2 n ∧
      StrictMono β' ∧ StrictMono γ' ∧
      0 < β' ⟨0, by omega⟩ ∧ 0 < γ' 0 ∧
      (∀ j : Fin n, (polyOf Q').IsRoot (-β' j)) ∧
      (∀ i : Fin 2, (polyOf Q').IsRoot (γ' i)) := by
  let n := d - 4
  have hQ_real := realizes_iff.mp (mem_realizationSet_iff.mp hQ_mem)
  have hQ_sign : HasSignPattern Q (sigmaBullet d (by omega)) := hQ_real.2.1
  have hQ_0 : (polyOf Q).coeff 0 ≠ 0 := by
    rw [coeff_polyOf_of_lt Q (by omega)]; exact (hasSignPattern_iff.mp hQ_sign ⟨0, by omega⟩).1
  have hQ_eval0 : (polyOf Q).eval 0 ≠ 0 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero]; exact hQ_0
  have hQ_card : (polyOf Q).roots.card ≤ d - 2 := by
    have htot := roots_card_eq_posRoots_add_negRoots (polyOf_ne_zero Q) hQ_eval0
    have hp := hQ_real.2.2.1; have hq := hQ_real.2.2.2; omega
  have hnr : 2 ≤ (((polyOf Q).map (algebraMap ℝ ℂ)).roots.filter fun z : ℂ ↦
      z.im ≠ 0).card := by
    have hsum := nonreal_card_eq_sub_roots_card (polyOf_ne_zero Q) (natDegree_polyOf Q); omega
  let P' : ℝ[X] := recipPoly d (polyOf Q)
  let Q' : Fin d → ℝ := coeffsOf d P'
  have hQ'_poly : polyOf Q' = P' :=
    polyOf_coeffsOf (monic_recipPoly hQ_0) (natDegree_recipPoly hQ_0)
  let β' : Fin n → ℝ := fun j ↦ (β ⟨n - 1 - j.val, by omega⟩)⁻¹
  let γ' : Fin 2 → ℝ := ![(γ 1)⁻¹, (γ 0)⁻¹]
  have hβ_all_pos : ∀ j : Fin n, 0 < β j := fun j ↦
    lt_of_lt_of_le hβ_0_pos
      (hβ_mono.monotone (show (⟨0, by omega⟩ : Fin n) ≤ j from Nat.zero_le _))
  have hβ'_mono : StrictMono β' := fun i j hij ↦ inv_strictAnti₀ (hβ_all_pos _)
    (hβ_mono (show (⟨n - 1 - j.val, by omega⟩ : Fin n) < ⟨n - 1 - i.val, by omega⟩ by
      simp only [Fin.lt_def]; omega))
  have hγ_01 : γ 0 < γ 1 := hγ_mono (by decide)
  have hγ'_mono : StrictMono γ' := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [γ', inv_strictAnti₀ hγ_0_pos hγ_01]
  have hβ'_0_pos : 0 < β' ⟨0, by omega⟩ := inv_pos.mpr (hβ_all_pos _)
  have hγ'_0_pos : 0 < γ' 0 := inv_pos.mpr (hγ_0_pos.trans hγ_01)
  have hroot'_β : ∀ j : Fin n, (polyOf Q').IsRoot (-β' j) := fun j ↦ by
    rw [hQ'_poly, Polynomial.IsRoot.def, eval_recipPoly d (polyOf Q) (natDegree_polyOf Q)
      (neg_ne_zero.mpr (inv_ne_zero (hβ_all_pos _).ne')), inv_neg, inv_inv,
      hroot_β _, mul_zero, mul_zero]
  have hroot'_γ : ∀ i : Fin 2, (polyOf Q').IsRoot (γ' i) := fun i ↦ by
    rw [hQ'_poly, Polynomial.IsRoot.def]; fin_cases i
    · dsimp [γ']; rw [eval_recipPoly d (polyOf Q) (natDegree_polyOf Q)
        (inv_ne_zero (hγ_0_pos.trans hγ_01).ne'), inv_inv, hroot_γ 1, mul_zero, mul_zero]
    · dsimp [γ']; rw [eval_recipPoly d (polyOf Q) (natDegree_polyOf Q)
        (inv_ne_zero hγ_0_pos.ne'), inv_inv, hroot_γ 0, mul_zero, mul_zero]
  have hnr' := two_nonreal_recipPoly (polyOf_ne_zero Q) (natDegree_polyOf Q) hQ_0 hnr
  have hQ'_real := realizes_sigmaBullet_two_of_two_nonreal hd
    (hasSignPattern_recipPoly_sigmaBullet (by omega) hQ_sign) (by rw [hQ'_poly]; exact hnr')
    γ' hγ'_mono hγ'_0_pos hroot'_γ β' hβ'_mono hβ'_0_pos hroot'_β
  exact ⟨mem_realizationSet_iff.mpr hQ'_real, hβ'_mono, hγ'_mono, hβ'_0_pos, hγ'_0_pos,
    hroot'_β, hroot'_γ⟩

private lemma partB_recip_from_Q1 {d : ℕ} (hd : 6 ≤ d)
    (Q1 : Fin d → ℝ) (β1 : Fin (d - 4) → ℝ) (γ1 : Fin 2 → ℝ)
    (hQ1_mem : Q1 ∈ realizationSet (sigmaBullet d (by omega)) 2 (d - 4))
    (hβ1_mono : StrictMono β1) (hγ1_mono : StrictMono γ1)
    (hβ1_0_pos : 0 < β1 ⟨0, by omega⟩) (hγ1_0_pos : 0 < γ1 0)
    (hβ1_lt_γ1 : β1 ⟨d - 5, by omega⟩ < γ1 0)
    (hroot1_β : ∀ j : Fin (d - 4), (polyOf Q1).IsRoot (-β1 j))
    (hroot1_γ : ∀ i : Fin 2, (polyOf Q1).IsRoot (γ1 i)) :
    ∃ (Q2 : Fin d → ℝ) (β2 : Fin (d - 4) → ℝ) (γ2 : Fin 2 → ℝ),
      Q2 ∈ realizationSet (sigmaBullet d (by omega)) 2 (d - 4) ∧
      StrictMono β2 ∧ StrictMono γ2 ∧
      0 < β2 ⟨0, by omega⟩ ∧ 0 < γ2 0 ∧
      γ2 1 < β2 ⟨0, by omega⟩ ∧
      (∀ j : Fin (d - 4), (polyOf Q2).IsRoot (-β2 j)) ∧
      (∀ i : Fin 2, (polyOf Q2).IsRoot (γ2 i)) := by
  obtain ⟨hQ2_mem, hβ2_mono, hγ2_mono, hβ2_0_pos, hγ2_0_pos, hroot2_β, hroot2_γ⟩ :=
    partB_recip_core hd Q1 β1 γ1 hQ1_mem hβ1_mono hγ1_mono hβ1_0_pos hγ1_0_pos hroot1_β hroot1_γ
  have hβ1_all_pos : 0 < β1 ⟨d - 5, by omega⟩ :=
    lt_of_lt_of_le hβ1_0_pos (hβ1_mono.monotone (show (⟨0, by omega⟩ : Fin (d - 4)) ≤
      ⟨d - 5, by omega⟩ from Nat.zero_le _))
  have hidx : (⟨d - 4 - 1 - 0, by omega⟩ : Fin (d - 4)) = ⟨d - 5, by omega⟩ := by
    ext; simp; omega
  have hγ2_lt_β2 : (![(γ1 1)⁻¹, (γ1 0)⁻¹] : Fin 2 → ℝ) 1 <
      (β1 ⟨d - 4 - 1 - 0, by omega⟩)⁻¹ := by
    change (γ1 0)⁻¹ < (β1 ⟨d - 4 - 1 - 0, by omega⟩)⁻¹
    rw [hidx]
    exact inv_strictAnti₀ hβ1_all_pos hβ1_lt_γ1
  exact ⟨_, _, _, hQ2_mem, hβ2_mono, hγ2_mono, hβ2_0_pos, hγ2_0_pos, hγ2_lt_β2,
    hroot2_β, hroot2_γ⟩

private lemma partB_recip_from_Q2 {d : ℕ} (hd : 6 ≤ d)
    (Q2 : Fin d → ℝ) (β2 : Fin (d - 4) → ℝ) (γ2 : Fin 2 → ℝ)
    (hQ2_mem : Q2 ∈ realizationSet (sigmaBullet d (by omega)) 2 (d - 4))
    (hβ2_mono : StrictMono β2) (hγ2_mono : StrictMono γ2)
    (hβ2_0_pos : 0 < β2 ⟨0, by omega⟩) (hγ2_0_pos : 0 < γ2 0)
    (hγ2_lt_β2 : γ2 1 < β2 ⟨0, by omega⟩)
    (hroot2_β : ∀ j : Fin (d - 4), (polyOf Q2).IsRoot (-β2 j))
    (hroot2_γ : ∀ i : Fin 2, (polyOf Q2).IsRoot (γ2 i)) :
    ∃ (Q1 : Fin d → ℝ) (β1 : Fin (d - 4) → ℝ) (γ1 : Fin 2 → ℝ),
      Q1 ∈ realizationSet (sigmaBullet d (by omega)) 2 (d - 4) ∧
      StrictMono β1 ∧ StrictMono γ1 ∧
      0 < β1 ⟨0, by omega⟩ ∧ 0 < γ1 0 ∧
      β1 ⟨d - 5, by omega⟩ < γ1 0 ∧
      (∀ j : Fin (d - 4), (polyOf Q1).IsRoot (-β1 j)) ∧
      (∀ i : Fin 2, (polyOf Q1).IsRoot (γ1 i)) := by
  obtain ⟨hQ1_mem, hβ1_mono, hγ1_mono, hβ1_0_pos, hγ1_0_pos, hroot1_β, hroot1_γ⟩ :=
    partB_recip_core hd Q2 β2 γ2 hQ2_mem hβ2_mono hγ2_mono hβ2_0_pos hγ2_0_pos hroot2_β hroot2_γ
  have hidx : (⟨d - 4 - 1 - (d - 5), by omega⟩ : Fin (d - 4)) = ⟨0, by omega⟩ := by
    ext; simp; omega
  have hβ1_lt_γ1 : (β2 ⟨d - 4 - 1 - (d - 5), by omega⟩)⁻¹ <
      (![(γ2 1)⁻¹, (γ2 0)⁻¹] : Fin 2 → ℝ) 0 := by
    change (β2 ⟨d - 4 - 1 - (d - 5), by omega⟩)⁻¹ < (γ2 1)⁻¹
    rw [hidx]
    exact inv_strictAnti₀ (hγ2_0_pos.trans (hγ2_mono (by decide))) hγ2_lt_β2
  exact ⟨_, _, _, hQ1_mem, hβ1_mono, hγ1_mono, hβ1_0_pos, hγ1_0_pos, hβ1_lt_γ1,
    hroot1_β, hroot1_γ⟩

private lemma partB_perturb_one_double {d : ℕ} (hd : 6 ≤ d) {Qt M_dir : ℝ[X]}
    (hQt_mon : Qt.Monic) (hQt_deg : Qt.natDegree = d)
    (hQt_sign : HasSignPattern (coeffsOf d Qt) (sigmaBullet d (by omega)))
    (hM_deg : M_dir.natDegree = 1)
    {β : Fin (d - 4) → ℝ} (hβ_mono : StrictMono β)
    {r_neg : Fin (d - 4) → ℝ} (hr_neg_pos : ∀ j, 0 < r_neg j)
    (hr_neg_sep : ∀ i j, i ≠ j → r_neg i < |β j - β i| / 2)
    (hr_neg_mul : ∀ j, Qt.eval (-β j - r_neg j) * Qt.eval (-β j + r_neg j) < 0)
    {u v x₀ : ℝ} (hux : u < x₀) (hxv : x₀ < v) (hu_pos : 0 < u)
    (hQu : 0 < Qt.eval u) (hQx₀ : Qt.eval x₀ = 0) (hQv : 0 < Qt.eval v) (hMx₀ : M_dir.eval x₀ < 0)
    (y₀ r_y : ℝ) (hry : 0 < r_y) (_hmult_y : 2 ≤ Qt.rootMultiplicity y₀)
    (hnonneg_y : ∀ x ∈ Icc (y₀ - r_y) (y₀ + r_y), 0 ≤ Qt.eval x) (hMy₀ : 0 < M_dir.eval y₀)
    (hβ0_lb : ∀ j : Fin (d - 4), 0 < β j - r_neg j) :
    ∃ (Q_out : Fin d → ℝ) (β_out : Fin (d - 4) → ℝ) (γ_out : Fin 2 → ℝ),
      Q_out ∈ realizationSet (sigmaBullet d (by omega)) 2 (d - 4) ∧
      StrictMono β_out ∧ StrictMono γ_out ∧
      0 < β_out ⟨0, by omega⟩ ∧ 0 < γ_out 0 ∧
      u < γ_out 0 ∧ γ_out 1 < v ∧
      (∀ j : Fin (d - 4), β j - r_neg j < β_out j ∧ β_out j < β j + r_neg j) ∧
      (∀ j : Fin (d - 4), (polyOf Q_out).IsRoot (-β_out j)) ∧
      (∀ i : Fin 2, (polyOf Q_out).IsRoot (γ_out i)) := by
  let n := d - 4
  obtain ⟨δ_s, hδ_s_pos, hs⟩ :=
    exists_small_perturbation_hasSignPattern hQt_sign (coeffsOf d M_dir)
  obtain ⟨δ_p, hδ_p_pos, hp⟩ :=
    exists_small_perturbation_two_roots_of_lt Qt M_dir hux hxv hQu hQx₀ hQv hMx₀
  obtain ⟨δ_nr, hδ_nr_pos, hnr⟩ :=
    exists_small_perturbation_nonreal_ge_of_double_barrier (-Qt) (-M_dir)
      (neg_ne_zero.mpr hQt_mon.ne_zero) y₀ hry
      (fun x hx ↦ by simp [hnonneg_y x hx]) (by simp [hMy₀])
  have hneg_ex : ∀ j : Fin n, ∃ δ > 0, ∀ t : ℝ, |t| < δ →
      ∃ x ∈ Ioo (-β j - r_neg j) (-β j + r_neg j), (Qt + C t * M_dir).eval x = 0 :=
    fun j ↦ exists_small_perturbation_root_Ioo Qt M_dir
      (by linarith [hr_neg_pos j]) (hr_neg_mul j)
  choose δ_n hδ_n_pos hn using hneg_ex
  have huniv_ne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let δ_n_min := Finset.univ.inf' huniv_ne δ_n
  have hδ_n_min_pos : 0 < δ_n_min := (Finset.lt_inf'_iff huniv_ne).mpr fun j _ ↦ hδ_n_pos j
  let ε := min (min δ_s δ_p) (min δ_nr δ_n_min) / 2
  have hε_pos : 0 < ε := by positivity
  have hε_lt_all : ε < min (min δ_s δ_p) (min δ_nr δ_n_min) := half_lt_self (by positivity)
  let P_out : ℝ[X] := Qt + C ε * M_dir
  have hM_cmul_deg : (C ε * M_dir).natDegree < d := by
    calc (C ε * M_dir).natDegree ≤ M_dir.natDegree := Polynomial.natDegree_C_mul_le _ _
      _ = 1 := hM_deg
      _ < d := by omega
  have hP_mon : P_out.Monic := monic_add_of_natDegree_lt hQt_mon hQt_deg hM_cmul_deg
  have hP_deg : P_out.natDegree = d := by
    dsimp [P_out]
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (hM_cmul_deg.trans_eq hQt_deg.symm),
      hQt_deg]
  let Q_out : Fin d → ℝ := coeffsOf d P_out
  have hQ_poly : polyOf Q_out = P_out := polyOf_coeffsOf hP_mon hP_deg
  have hQ_sign : HasSignPattern Q_out (sigmaBullet d (by omega)) := by
    have heq_fn : Q_out = fun j ↦ coeffsOf d Qt j + ε * coeffsOf d M_dir j := by
      ext j
      simp only [Q_out, P_out, coeffsOf_apply, coeff_add, coeff_C_mul]
    rw [heq_fn]; apply hs ε; rw [abs_of_pos hε_pos]
    exact lt_of_lt_of_le hε_lt_all (le_trans (min_le_left _ _) (min_le_left _ _))
  obtain ⟨γ_0, hγ_0_mem, γ_1, hγ_1_mem, hγ_0_ev, hγ_1_ev⟩ := hp ε hε_pos
    (lt_of_lt_of_le hε_lt_all (le_trans (min_le_left _ _) (min_le_right _ _)))
  obtain ⟨_, hnr_P⟩ := hnr ε hε_pos
    (lt_of_lt_of_le hε_lt_all (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hnr_out : 2 ≤ ((P_out.map (algebraMap ℝ ℂ)).roots.filter fun z : ℂ ↦ z.im ≠ 0).card := by
    have hneg_eq : -P_out = -Qt + C ε * -M_dir := by dsimp [P_out]; ring
    have hmap_neg : (-P_out).map (algebraMap ℝ ℂ) = -(P_out.map (algebraMap ℝ ℂ)) :=
      Polynomial.map_neg _
    have hroots_neg : (-(P_out.map (algebraMap ℝ ℂ))).roots =
        (P_out.map (algebraMap ℝ ℂ)).roots := Polynomial.roots_neg _
    rw [← hroots_neg, ← hmap_neg, hneg_eq]
    rw [Polynomial.rootMultiplicity_neg] at hnr_P; omega
  have hneg_roots : ∀ j : Fin n, ∃ x ∈ Ioo (-β j - r_neg j) (-β j + r_neg j), P_out.eval x = 0 :=
    fun j ↦ hn j ε (by
      rw [abs_of_pos hε_pos]
      have h2 : min (min δ_s δ_p) (min δ_nr δ_n_min) ≤ δ_n_min :=
        le_trans (min_le_right _ _) (min_le_right _ _)
      have h3 : δ_n_min ≤ δ_n j := Finset.inf'_le δ_n (Finset.mem_univ j)
      linarith)
  choose xneg hxneg_mem hxneg_ev using hneg_roots
  let β_out : Fin n → ℝ := fun j ↦ -xneg j
  let γ_out : Fin 2 → ℝ := ![γ_0, γ_1]
  have hβ_out_mono : StrictMono β_out := by
    intro i j hij; dsimp [β_out]
    have hβ_ij : β i < β j := hβ_mono hij
    have hsep_i := hr_neg_sep i j hij.ne; have hsep_j := hr_neg_sep j i hij.ne'
    rw [abs_of_pos (sub_pos.mpr hβ_ij)] at hsep_i
    rw [abs_of_neg (sub_neg.mpr hβ_ij), neg_sub] at hsep_j
    linarith [(hxneg_mem i).1, (hxneg_mem j).2]
  have hγ_out_mono : StrictMono γ_out := fun i j hij ↦ by
    match i, j with
    | 0, 1 => dsimp [γ_out]; linarith [hγ_0_mem.2, hγ_1_mem.1]
    | 0, 0 | 1, 0 | 1, 1 => exact absurd hij (by decide)
  have hβ_bounds : ∀ j : Fin n, β j - r_neg j < β_out j ∧ β_out j < β j + r_neg j := fun j ↦ by
    dsimp [β_out]
    exact ⟨by linarith [(hxneg_mem j).2], by linarith [(hxneg_mem j).1]⟩
  have hβ_out_0_pos : 0 < β_out ⟨0, by omega⟩ :=
    (hβ0_lb ⟨0, by omega⟩).trans (hβ_bounds ⟨0, by omega⟩).1
  have hγ_out_0_pos : 0 < γ_out 0 := hu_pos.trans hγ_0_mem.1
  have hQ_real := realizes_sigmaBullet_two_of_two_nonreal hd hQ_sign
    (by rw [hQ_poly]; exact hnr_out) γ_out hγ_out_mono hγ_out_0_pos
    (fun i ↦ by
      rw [hQ_poly, Polynomial.IsRoot.def]
      match i with | 0 => exact hγ_0_ev | 1 => exact hγ_1_ev)
    β_out hβ_out_mono hβ_out_0_pos
    (fun j ↦ by rw [hQ_poly]; simpa [β_out] using hxneg_ev j)
  exact ⟨Q_out, β_out, γ_out, mem_realizationSet_iff.mpr hQ_real, hβ_out_mono, hγ_out_mono,
    hβ_out_0_pos, hγ_out_0_pos, hγ_0_mem.1, hγ_1_mem.2, hβ_bounds,
    fun j ↦ by rw [hQ_poly]; simpa [β_out] using hxneg_ev j,
    fun i ↦ by
      rw [hQ_poly, Polynomial.IsRoot.def]
      match i with | 0 => exact hγ_0_ev | 1 => exact hγ_1_ev⟩

private lemma partB_valley_step (QStar R : ℝ[X])
    {u₁ v₁ u₂ v₂ t_crit t_other : ℝ} (hu₁ : 0 < u₁) (hlt : t_crit < t_other) (ht_pos : 0 < t_crit)
    (hQt_mon : ∀ t : ℝ, (QStar + C t * R).Monic)
    (hR_pos : ∀ {x : ℝ}, 0 < x → 0 < R.eval x)
    (ht_eq : ∃ c ∈ Ioo u₁ v₁, (QStar + C t_crit * R).eval c = 0 ∧
      ∀ x ∈ Icc u₁ v₁, 0 ≤ (QStar + C t_crit * R).eval x)
    (ht_other_lt : ∀ t : ℝ, 0 < t → t < t_other →
      ∃ x₁ ∈ Ioo u₂ v₂, ∃ x₂ ∈ Ioo u₂ v₂, x₁ < x₂ ∧
        (QStar + C t * R).eval x₁ = 0 ∧ (QStar + C t * R).eval x₂ = 0) :
    ∃ t₁ : ℝ, 0 < t₁ ∧
      2 ≤ (((QStar + C t₁ * R).map (algebraMap ℝ ℂ)).roots.filter fun z : ℂ ↦
        z.im ≠ 0).card ∧
      ∃ x₁ ∈ Ioo u₂ v₂, ∃ x₂ ∈ Ioo u₂ v₂, x₁ < x₂ ∧
        (QStar + C t₁ * R).eval x₁ = 0 ∧ (QStar + C t₁ * R).eval x₂ = 0 := by
  obtain ⟨c, hc_Ioo, hc_root, hc_nonneg⟩ := ht_eq
  let r₀ := min (c - u₁) (v₁ - c) / 2
  have hr₀_pos : 0 < r₀ := by
    have := sub_pos.mpr hc_Ioo.1; have := sub_pos.mpr hc_Ioo.2; positivity
  have hIcc_sub : Icc (c - r₀) (c + r₀) ⊆ Icc u₁ v₁ := fun x hx ↦ by
    dsimp [r₀] at hx
    have hle1 : min (c - u₁) (v₁ - c) / 2 ≤ (c - u₁) / 2 :=
      div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two
    have hle2 : min (c - u₁) (v₁ - c) / 2 ≤ (v₁ - c) / 2 :=
      div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two
    exact ⟨by linarith [hx.1, hle1, hc_Ioo.1], by linarith [hx.2, hle2, hc_Ioo.2]⟩
  have hmult_c : 2 ≤ (QStar + C t_crit * R).rootMultiplicity c :=
    two_le_rootMultiplicity_of_nonneg (hQt_mon t_crit).ne_zero hr₀_pos hc_root
      fun x hx ↦ hc_nonneg x (hIcc_sub (Ioo_subset_Icc_self hx))
  obtain ⟨δ_nr, hδ_nr_pos, hpert_nr⟩ :=
    exists_small_perturbation_nonreal_ge_of_double_barrier (-(QStar + C t_crit * R)) (-R)
      (neg_ne_zero.mpr (hQt_mon t_crit).ne_zero) c hr₀_pos
      (fun x hx ↦ by simp only [eval_neg, neg_nonpos]; exact hc_nonneg x (hIcc_sub hx))
      (by simp [hR_pos (hu₁.trans hc_Ioo.1)])
  let τ := min (δ_nr / 2) ((t_other - t_crit) / 2)
  have hτ_pos : 0 < τ := lt_min (half_pos hδ_nr_pos) (half_pos (sub_pos.mpr hlt))
  let t₁ := t_crit + τ
  have ht₁_pos : 0 < t₁ := by linarith
  obtain ⟨_, hnr_ge⟩ :=
    hpert_nr τ hτ_pos (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_nr_pos))
  have hnr_t₁ : 2 ≤ (((QStar + C t₁ * R).map (algebraMap ℝ ℂ)).roots.filter fun z : ℂ ↦
      z.im ≠ 0).card := by
    have hneg_eq : -(QStar + C t₁ * R) = -(QStar + C t_crit * R) + C τ * -R := by
      dsimp [t₁]; simp only [C_add]; ring
    have hmap_neg : (-(QStar + C t₁ * R)).map (algebraMap ℝ ℂ) =
        -((QStar + C t₁ * R).map (algebraMap ℝ ℂ)) := Polynomial.map_neg _
    have hroots_neg : (-((QStar + C t₁ * R).map (algebraMap ℝ ℂ))).roots =
        ((QStar + C t₁ * R).map (algebraMap ℝ ℂ)).roots := Polynomial.roots_neg _
    rw [← hroots_neg, ← hmap_neg, hneg_eq]
    rw [Polynomial.rootMultiplicity_neg] at hnr_ge; omega
  obtain ⟨x₁, hx₁, x₂, hx₂, hx₁₂, hx₁_r, hx₂_r⟩ :=
    ht_other_lt t₁ ht₁_pos (by linarith [min_le_right (δ_nr / 2) ((t_other - t_crit) / 2)])
  exact ⟨t₁, ht₁_pos, hnr_t₁, x₁, hx₁, x₂, hx₂, hx₁₂, hx₁_r, hx₂_r⟩

/-- **Part B**: For every $d \ge 6$, there exist $Q^1, Q^2 \in A(\sigma_\bullet, (2, d - 4))$
whose negative roots $-\beta^{(k)}_{d-5} < \dots < -\beta^{(k)}_0 < 0$ and positive roots
$0 < \gamma^{(k)}_0 < \gamma^{(k)}_1$ satisfy $\beta^{(1)}_{d-5} < \gamma^{(1)}_0$
(`\label{eqQ1}`) and $\gamma^{(2)}_1 < \beta^{(2)}_0$ (`\label{eqQ2}`). -/
theorem exists_two_realizations_sigmaBullet {d : ℕ} (hd : 6 ≤ d) :
    ∃ (Q1 Q2 : Fin d → ℝ) (β1 β2 : Fin (d - 4) → ℝ) (γ1 γ2 : Fin 2 → ℝ),
      Q1 ∈ realizationSet (sigmaBullet d (by omega)) 2 (d - 4) ∧
      Q2 ∈ realizationSet (sigmaBullet d (by omega)) 2 (d - 4) ∧
      StrictMono β1 ∧
      StrictMono β2 ∧
      StrictMono γ1 ∧
      StrictMono γ2 ∧
      0 < β1 ⟨0, by omega⟩ ∧
      0 < β2 ⟨0, by omega⟩ ∧
      0 < γ1 0 ∧
      0 < γ2 0 ∧
      β1 ⟨d - 5, by omega⟩ < γ1 0 ∧
      γ2 1 < β2 ⟨0, by omega⟩ ∧
      (∀ j : Fin (d - 4), (polyOf Q1).IsRoot (-β1 j)) ∧
      (∀ i : Fin 2, (polyOf Q1).IsRoot (γ1 i)) ∧
      (∀ j : Fin (d - 4), (polyOf Q2).IsRoot (-β2 j)) ∧
      (∀ i : Fin 2, (polyOf Q2).IsRoot (γ2 i)) := by
  obtain ⟨aStar, α, β, haStar_mem, hα_mono, hβ_mono, hα0_pos, hβ0_pos, hα1_lt_β0,
    hβlast_lt_α2, hroot_α, hroot_β⟩ := exists_hyperbolic_sigmaBullet_canonical hd
  have haStar_real := realizes_iff.mp ((mem_hyperbolicSetSigmaBullet_iff d (by omega) aStar).mp
    haStar_mem)
  have haStar_sign : HasSignPattern aStar (sigmaBullet d (by omega)) := haStar_real.2.1
  let n : ℕ := d - 4
  let QStar : ℝ[X] := polyOf aStar
  have hQStar_mon : QStar.Monic := monic_polyOf aStar
  have hQStar_deg : QStar.natDegree = d := natDegree_polyOf aStar
  let B : ℝ[X] := ∏ j : Fin n, (X + C (β j))
  have hB_mon : B.Monic := prod_X_add_C_monic β
  have hB_deg : B.natDegree = n := prod_X_add_C_natDegree β
  have hβ_all_pos : ∀ j : Fin n, 0 < β j := fun j ↦
    lt_of_lt_of_le hβ0_pos
      (hβ_mono.monotone (show (⟨0, by omega⟩ : Fin n) ≤ j from Nat.zero_le _))
  have hB_coeff_pos : ∀ k ≤ n, 0 < B.coeff k := prod_X_add_C_coeff_pos hβ_all_pos
  have hB_eval_pos : ∀ {x : ℝ}, 0 < x → 0 < B.eval x := fun hx ↦ by
    dsimp [B]; rw [eval_prod]; exact Finset.prod_pos fun j _ ↦ by simp; linarith [hβ_all_pos j]
  have hQStar_fac : QStar = (∏ i : Fin 4, (X - C (α i))) * B := by
    let S : Finset ℝ := (Finset.univ.image α) ∪ (Finset.univ.image fun j : Fin n ↦ -β j)
    have hdisj : Disjoint (Finset.univ.image α) (Finset.univ.image fun j : Fin n ↦ -β j) := by
      rw [Finset.disjoint_left]; intro r hr1 hr2
      rcases Finset.mem_image.mp hr1 with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp hr2 with ⟨j, _, heq⟩
      have := lt_of_lt_of_le hα0_pos (hα_mono.monotone (Fin.zero_le i))
      have := hβ_all_pos j; linarith
    have hprod_S : (∏ r ∈ S, (X - C r)) = (∏ i : Fin 4, (X - C (α i))) * B := by
      rw [Finset.prod_union hdisj, Finset.prod_image (fun _ _ _ _ h ↦ hα_mono.injective h),
        Finset.prod_image (fun _ _ _ _ h ↦ hβ_mono.injective (neg_injective h))]
      congr 1; dsimp [B]; exact Finset.prod_congr rfl fun j _ ↦ by simp [sub_eq_add_neg]
    have hdvd : (∏ r ∈ S, (X - C r)) ∣ QStar := by
      refine prod_X_sub_C_dvd_of_isRoot S fun r hr ↦ ?_
      rcases Finset.mem_union.mp hr with hr1 | hr2
      · rcases Finset.mem_image.mp hr1 with ⟨i, _, rfl⟩; exact hroot_α i
      · rcases Finset.mem_image.mp hr2 with ⟨j, _, rfl⟩; exact hroot_β j
    rw [hprod_S] at hdvd
    have hrhs_mon : ((∏ i : Fin 4, (X - C (α i))) * B).Monic :=
      (monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _).mul hB_mon
    have hrhs_deg : ((∏ i : Fin 4, (X - C (α i))) * B).natDegree = d := by
      rw [Polynomial.natDegree_mul
        (monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _).ne_zero hB_mon.ne_zero,
        natDegree_prod _ _ fun _ _ ↦ X_sub_C_ne_zero _, hB_deg]
      rw [Finset.sum_congr rfl fun _ _ ↦ Polynomial.natDegree_X_sub_C _]; simp; omega
    exact Polynomial.eq_of_monic_of_dvd_of_natDegree_le hrhs_mon hQStar_mon hdvd (by omega)
  have hQStar_eval : ∀ x : ℝ,
      QStar.eval x = (x - α 0) * (x - α 1) * (x - α 2) * (x - α 3) * B.eval x := fun x ↦ by
    rw [hQStar_fac, eval_mul, eval_prod, Fin.prod_univ_four]; simp [mul_assoc]
  have hα01 : α 0 < α 1 := hα_mono (by decide)
  have hα12 : α 1 < α 2 := hα_mono (by decide)
  have hα23 : α 2 < α 3 := hα_mono (by decide)
  let R : ℝ[X] := X ^ 2 * B
  have hR_deg : R.natDegree = d - 2 := by
    rw [Polynomial.natDegree_mul (pow_ne_zero 2 X_ne_zero) hB_mon.ne_zero,
      Polynomial.natDegree_X_pow, hB_deg]; omega
  have hR_pos : ∀ {x : ℝ}, 0 < x → 0 < R.eval x := fun hx ↦ by
    dsimp [R]; rw [eval_mul, eval_pow, eval_X]; exact mul_pos (sq_pos_of_pos hx) (hB_eval_pos hx)
  let Qtilde : ℝ → ℝ[X] := fun t ↦ QStar + C t * R
  have hQt_mon : ∀ t : ℝ, (Qtilde t).Monic := fun t ↦
    monic_add_of_natDegree_lt hQStar_mon hQStar_deg
      ((Polynomial.natDegree_C_mul_le t R).trans_lt (by omega))
  have hQt_deg : ∀ t : ℝ, (Qtilde t).natDegree = d := fun t ↦ by
    dsimp [Qtilde]
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt
      ((Polynomial.natDegree_C_mul_le t R).trans_lt (by omega)), hQStar_deg]
  have hQt_sign : ∀ {t : ℝ}, 0 ≤ t →
      HasSignPattern (coeffsOf d (Qtilde t)) (sigmaBullet d (by omega)) := by
    intro t ht; rw [hasSignPattern_iff]; intro j
    have ha_j := hasSignPattern_iff.mp haStar_sign j
    have hQStar_c : QStar.coeff j.val = aStar j := coeff_polyOf_of_lt aStar j.2
    have hR_coeff : R.coeff j.val = if 2 ≤ j.val then B.coeff (j.val - 2) else 0 := by
      dsimp [R]; rw [coeff_X_pow_mul']
    simp only [Qtilde, coeffsOf_apply, coeff_add, coeff_C_mul, hQStar_c, hR_coeff]
    rcases eq_or_ne j.val 0 with hj0 | hj0
    · simp [hj0, ha_j.1, ha_j.2]
    · rcases eq_or_ne j.val 1 with hj1 | hj1
      · simp [hj1, ha_j.1, ha_j.2]
      · rcases eq_or_ne j.val (d - 1) with hjd | hjd
        · have h2le : 2 ≤ j.val := by omega
          have hBz : B.coeff (j.val - 2) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
          simp [h2le, hBz, ha_j.1, ha_j.2]
        · have h2le : 2 ≤ j.val := by omega
          have hsig : (sigmaBullet d (by omega)).signs j.castSucc = true :=
            sigmaBullet_signs_mid d (by omega) (by omega) (by omega)
          have ha_pos : 0 < aStar j := by
            have hdec := ha_j.2; rw [hsig] at hdec; exact of_decide_eq_true hdec
          have hB_pos_j : 0 < B.coeff (j.val - 2) := hB_coeff_pos (j.val - 2) (by omega)
          simp only [h2le, ↓reduceIte]
          have htot : 0 < aStar j + t * B.coeff (j.val - 2) := by nlinarith
          rw [hsig]; exact ⟨htot.ne', decide_eq_true htot⟩
  have hQt_root_β : ∀ (t : ℝ) (j : Fin n), (Qtilde t).IsRoot (-β j) := fun t j ↦ by
    rw [Polynomial.IsRoot.def]; dsimp [Qtilde, R]
    have hBj : B.eval (-β j) = 0 := by
      dsimp [B]; rw [eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
    rw [eval_add, eval_mul, eval_mul, hBj, mul_zero, mul_zero, add_zero]; exact hroot_β j
  have hQt_pos_outside : ∀ {t x : ℝ}, 0 < t → 0 < x →
      x ∉ Ioo (α 0) (α 1) → x ∉ Ioo (α 2) (α 3) → 0 < (Qtilde t).eval x := by
    intro t x ht hx hnot1 hnot2
    dsimp [Qtilde]; rw [eval_add, eval_mul, eval_C, hQStar_eval]
    have hB_pos_x := hB_eval_pos hx; have hR_pos_x := mul_pos ht (hR_pos hx)
    have h4_nonneg : 0 ≤ (x - α 0) * (x - α 1) * (x - α 2) * (x - α 3) := by
      simp only [mem_Ioo, not_and_or, not_lt] at hnot1 hnot2
      rcases hnot1 with hx0 | hx1 <;> rcases hnot2 with hx2 | hx3
      · nlinarith [mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hx0)
            (sub_nonpos.mpr (hx0.trans hα01.le)),
          mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hx2)
            (sub_nonpos.mpr (hx2.trans hα23.le))]
      · linarith
      · nlinarith [mul_nonneg (sub_nonneg.mpr (hα01.le.trans hx1)) (sub_nonneg.mpr hx1),
          mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hx2)
            (sub_nonpos.mpr (hx2.trans hα23.le))]
      · nlinarith [mul_nonneg (sub_nonneg.mpr (hα01.le.trans (hα12.le.trans (hα23.le.trans hx3))))
            (sub_nonneg.mpr (hα12.le.trans (hα23.le.trans hx3))),
          mul_nonneg (sub_nonneg.mpr (hα23.le.trans hx3)) (sub_nonneg.mpr hx3)]
    nlinarith
  obtain ⟨t1_crit, ht1_pos, ht1_lt, ht1_eq, ht1_gt⟩ :=
    exists_valley_crit QStar R hα01 (hroot_α 0) (hroot_α 1)
      (fun x hx ↦ by
        rw [hQStar_eval]; have hB := hB_eval_pos (hα0_pos.trans hx.1)
        have h12 : (x - α 0) * (x - α 1) < 0 :=
          mul_neg_of_pos_of_neg (sub_pos.mpr hx.1) (sub_neg.mpr hx.2)
        have h34 : 0 < (x - α 2) * (x - α 3) :=
          mul_pos_of_neg_of_neg (sub_neg.mpr (hx.2.trans hα12))
            (sub_neg.mpr (hx.2.trans (hα12.trans hα23)))
        simpa [mul_assoc] using mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos h12 h34) hB)
      (fun x hx ↦ hR_pos (hα0_pos.trans_le hx.1))
  obtain ⟨t2_crit, ht2_pos, ht2_lt, ht2_eq, ht2_gt⟩ :=
    exists_valley_crit QStar R hα23 (hroot_α 2) (hroot_α 3)
      (fun x hx ↦ by
        rw [hQStar_eval]
        have hB := hB_eval_pos (hα0_pos.trans (hα01.trans (hα12.trans hx.1)))
        have h12 : 0 < (x - α 0) * (x - α 1) :=
          mul_pos (sub_pos.mpr (hα01.trans (hα12.trans hx.1))) (sub_pos.mpr (hα12.trans hx.1))
        have h34 : (x - α 2) * (x - α 3) < 0 :=
          mul_neg_of_pos_of_neg (sub_pos.mpr hx.1) (sub_neg.mpr hx.2)
        simpa [mul_assoc] using mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg h12 h34) hB)
      (fun x hx ↦ hR_pos (hα0_pos.trans (hα01.trans (hα12.trans_le hx.1))))
  rcases lt_trichotomy t1_crit t2_crit with hlt12 | heq12 | hgt12
  · obtain ⟨t₁, ht₁_pos, hnr_t₁, x₁, hx₁_Ioo, x₂, hx₂_Ioo, hx₁₂, hx₁_root, hx₂_root⟩ :=
      partB_valley_step QStar R hα0_pos hlt12 ht1_pos hQt_mon hR_pos ht1_eq ht2_lt
    let Q1 : Fin d → ℝ := coeffsOf d (Qtilde t₁)
    let γ1 : Fin 2 → ℝ := ![x₁, x₂]
    have hQ1_poly : polyOf Q1 = Qtilde t₁ := polyOf_coeffsOf (hQt_mon t₁) (hQt_deg t₁)
    have hγ1_mono : StrictMono γ1 := fun i j hij ↦ by
      match i, j with
      | 0, 1 => exact hx₁₂
      | 0, 0 | 1, 0 | 1, 1 => exact absurd hij (by decide)
    have hγ1_0_pos : 0 < γ1 0 := hα0_pos.trans (hα01.trans (hα12.trans hx₁_Ioo.1))
    have hβ_lt_γ1 : β ⟨d - 5, by omega⟩ < γ1 0 := hβlast_lt_α2.trans hx₁_Ioo.1
    have hroot1_γ : ∀ i : Fin 2, (polyOf Q1).IsRoot (γ1 i) := fun i ↦ by
      rw [hQ1_poly, Polynomial.IsRoot.def]
      match i with | 0 => exact hx₁_root | 1 => exact hx₂_root
    have hQ1_mem : Q1 ∈ realizationSet (sigmaBullet d (by omega)) 2 (d - 4) :=
      mem_realizationSet_iff.mpr (realizes_sigmaBullet_two_of_two_nonreal hd (hQt_sign ht₁_pos.le)
        (by rw [hQ1_poly]; exact hnr_t₁) γ1 hγ1_mono hγ1_0_pos hroot1_γ β hβ_mono hβ0_pos
        (fun j ↦ by rw [hQ1_poly]; exact hQt_root_β t₁ j))
    obtain ⟨Q2, β2, γ2, hQ2_real, hβ2_mono, hγ2_mono, hβ2_0_pos, hγ2_0_pos, hγ2_lt_β2,
      hroot2_β, hroot2_γ⟩ := partB_recip_from_Q1 hd Q1 β γ1 hQ1_mem hβ_mono hγ1_mono hβ0_pos
      hγ1_0_pos hβ_lt_γ1 (fun j ↦ by rw [hQ1_poly]; exact hQt_root_β t₁ j) hroot1_γ
    exact ⟨Q1, Q2, β, β2, γ1, γ2, hQ1_mem, hQ2_real, hβ_mono, hβ2_mono, hγ1_mono, hγ2_mono,
      hβ0_pos, hβ2_0_pos, hγ1_0_pos, hγ2_0_pos, hβ_lt_γ1, hγ2_lt_β2,
      fun j ↦ by rw [hQ1_poly]; exact hQt_root_β t₁ j, hroot1_γ, hroot2_β, hroot2_γ⟩
  · let t₀ := t1_crit
    obtain ⟨a, ha_Ioo, ha_root, ha_nonneg⟩ := ht1_eq
    have ht2_eq' : ∃ b ∈ Ioo (α 2) (α 3), (Qtilde t₀).eval b = 0 ∧
        ∀ x ∈ Icc (α 2) (α 3), 0 ≤ (Qtilde t₀).eval x := by
      dsimp [Qtilde, t₀]; rw [heq12]; exact ht2_eq
    obtain ⟨b, hb_Ioo, hb_root, hb_nonneg⟩ := ht2_eq'
    have hab : a < b := ha_Ioo.2.trans (hα12.trans hb_Ioo.1)
    let r_a := min (a - α 0) (α 1 - a) / 2
    have hr_a_pos : 0 < r_a := by
      have := sub_pos.mpr ha_Ioo.1; have := sub_pos.mpr ha_Ioo.2; positivity
    have hIcc_a : Icc (a - r_a) (a + r_a) ⊆ Icc (α 0) (α 1) := fun x hx ↦ by
      dsimp [r_a] at hx
      have hle1 : min (a - α 0) (α 1 - a) / 2 ≤ (a - α 0) / 2 :=
        div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two
      have hle2 : min (a - α 0) (α 1 - a) / 2 ≤ (α 1 - a) / 2 :=
        div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two
      exact ⟨by linarith [hx.1, hle1, ha_Ioo.1], by linarith [hx.2, hle2, ha_Ioo.2]⟩
    let r_b := min (b - α 2) (α 3 - b) / 2
    have hr_b_pos : 0 < r_b := by
      have := sub_pos.mpr hb_Ioo.1; have := sub_pos.mpr hb_Ioo.2; positivity
    have hIcc_b : Icc (b - r_b) (b + r_b) ⊆ Icc (α 2) (α 3) := fun x hx ↦ by
      dsimp [r_b] at hx
      have hle1 : min (b - α 2) (α 3 - b) / 2 ≤ (b - α 2) / 2 :=
        div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two
      have hle2 : min (b - α 2) (α 3 - b) / 2 ≤ (α 3 - b) / 2 :=
        div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two
      exact ⟨by linarith [hx.1, hle1, hb_Ioo.1], by linarith [hx.2, hle2, hb_Ioo.2]⟩
    have hmult_a : 2 ≤ (Qtilde t₀).rootMultiplicity a :=
      two_le_rootMultiplicity_of_nonneg (hQt_mon t₀).ne_zero hr_a_pos ha_root
        fun x hx ↦ ha_nonneg x (hIcc_a (Ioo_subset_Icc_self hx))
    have hmult_b : 2 ≤ (Qtilde t₀).rootMultiplicity b :=
      two_le_rootMultiplicity_of_nonneg (hQt_mon t₀).ne_zero hr_b_pos hb_root
        fun x hx ↦ hb_nonneg x (hIcc_b (Ioo_subset_Icc_self hx))
    have hneg_simple : ∀ j : Fin n, (Qtilde t₀).rootMultiplicity (-β j) = 1 := by
      intro j; by_contra hne1
      have hge1 : 1 ≤ (Qtilde t₀).rootMultiplicity (-β j) :=
        (Polynomial.rootMultiplicity_pos (hQt_mon t₀).ne_zero).mpr (hQt_root_β t₀ j)
      have hge2 : 2 ≤ (Qtilde t₀).rootMultiplicity (-β j) := by omega
      let S_oth : Finset ℝ := (Finset.univ.erase j).image fun k : Fin n ↦ -β k
      let M_sub : Multiset ℝ :=
        Multiset.replicate 2 b + (Multiset.replicate 2 a +
          (Multiset.replicate 2 (-β j) + S_oth.val))
      have hbj : b ≠ -β j := by
        linarith [hα0_pos.trans (hα01.trans (hα12.trans hb_Ioo.1)), hβ_all_pos j]
      have haj : a ≠ -β j := by linarith [hα0_pos.trans ha_Ioo.1, hβ_all_pos j]
      have hle_roots : M_sub ≤ (Qtilde t₀).roots := by
        rw [Multiset.le_iff_count]; intro r
        simp only [M_sub, Multiset.count_add, Multiset.count_replicate, count_roots]
        by_cases hrb : r = b
        · have h3 : b ∉ S_oth := by
            simp only [S_oth, Finset.mem_image, Finset.mem_erase]
            rintro ⟨k, _, hk⟩
            linarith [hα0_pos.trans (hα01.trans (hα12.trans hb_Ioo.1)), hβ_all_pos k]
          rw [hrb, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hab.ne),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hbj.symm),
            Multiset.count_eq_zero_of_notMem h3]
          simp only [add_zero]; exact hmult_b
        · by_cases hra : r = a
          · have h3 : a ∉ S_oth := by
              simp only [S_oth, Finset.mem_image, Finset.mem_erase]
              rintro ⟨k, _, hk⟩; linarith [hα0_pos.trans ha_Ioo.1, hβ_all_pos k]
            rw [hra, ite_eq_right_iff.mpr (fun h ↦ absurd h hab.ne'),
              ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
              ite_eq_right_iff.mpr (fun h ↦ absurd h haj.symm),
              Multiset.count_eq_zero_of_notMem h3]
            simp only [add_zero, zero_add]; exact hmult_a
          · by_cases hrj : r = -β j
            · have hm : -β j ∉ S_oth := by
                simp only [S_oth, Finset.mem_image, Finset.mem_erase]
                rintro ⟨k, ⟨hkj, _⟩, hk⟩; exact hkj (hβ_mono.injective (neg_injective hk))
              rw [hrj, ite_eq_right_iff.mpr (fun h ↦ absurd h hbj),
                ite_eq_right_iff.mpr (fun h ↦ absurd h haj),
                ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
                Multiset.count_eq_zero_of_notMem hm]
              simp only [add_zero, zero_add]; exact hge2
            · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hrb),
                ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hra),
                ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hrj)]
              simp only [zero_add]
              by_cases hrs : r ∈ S_oth
              · rw [Multiset.count_eq_one_of_mem (Finset.nodup _) hrs]
                simp only [S_oth, Finset.mem_image, Finset.mem_erase] at hrs
                rcases hrs with ⟨k, _, rfl⟩
                exact (Polynomial.rootMultiplicity_pos (hQt_mon t₀).ne_zero).mpr (hQt_root_β t₀ k)
              · rw [Multiset.count_eq_zero_of_notMem hrs]; exact Nat.zero_le _
      have hS_oth_card : S_oth.card = n - 1 := by
        dsimp [S_oth]
        rw [Finset.card_image_of_injective _ (fun _ _ h ↦ hβ_mono.injective (neg_injective h)),
          Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
      have hcard_sub : M_sub.card = d + 1 := by
        simp only [M_sub, Multiset.card_add, Multiset.card_replicate, Finset.card_val,
          hS_oth_card]
        omega
      have hle_d : (Qtilde t₀).roots.card ≤ d :=
        (Polynomial.card_roots' _).trans (le_of_eq (hQt_deg t₀))
      have := Multiset.card_le_card hle_roots; omega
    have hneg_ivl : ∀ j : Fin n, ∃ r > 0,
        r < (β ⟨0, by omega⟩ - α 1) / 2 ∧
        r < (α 2 - β ⟨d - 5, by omega⟩) / 2 ∧
        (∀ k : Fin n, k ≠ j → r < |β k - β j| / 2) ∧
        (Qtilde t₀).eval (-β j - r) * (Qtilde t₀).eval (-β j + r) < 0 := by
      intro j
      let S_oth : Finset (Fin n) := Finset.univ.erase j
      have hS_oth_ne : S_oth.Nonempty := by
        have h1 : 1 ≤ S_oth.card := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
          omega
        exact Finset.card_pos.mp (by omega)
      let d_oth : ℝ := S_oth.inf' hS_oth_ne fun k ↦ |β k - β j| / 2
      have hd_oth_pos : 0 < d_oth := (Finset.lt_inf'_iff hS_oth_ne).mpr fun k hk ↦
        half_pos (abs_pos.mpr (sub_ne_zero.mpr (hβ_mono.injective.ne (Finset.mem_erase.mp hk).1)))
      let r_max := min (min ((β ⟨0, by omega⟩ - α 1) / 2) ((α 2 - β ⟨d - 5, by omega⟩) / 2))
        d_oth
      have hr_max_pos : 0 < r_max := lt_min (lt_min (half_pos (sub_pos.mpr hα1_lt_β0))
        (half_pos (sub_pos.mpr hβlast_lt_α2))) hd_oth_pos
      obtain ⟨r, hr_pos, hr_lt, hmul⟩ :=
        simple_root_sign_change (hQt_mon t₀).ne_zero (hQt_root_β t₀ j) (by rw [hneg_simple j])
          hr_max_pos
      exact ⟨r, hr_pos,
        lt_of_lt_of_le hr_lt (le_trans (min_le_left _ _) (min_le_left _ _)),
        lt_of_lt_of_le hr_lt (le_trans (min_le_left _ _) (min_le_right _ _)),
        fun k hkj ↦ lt_of_lt_of_le hr_lt (le_trans (min_le_right _ _) (Finset.inf'_le
          (fun m ↦ |β m - β j| / 2) (Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ k⟩))),
        hmul⟩
    choose r_neg hr_neg_pos hr_neg_1 hr_neg_2 hr_neg_sep hr_neg_mul using hneg_ivl
    have hβ0_lb : ∀ j : Fin n, 0 < β j - r_neg j := fun j ↦ by
      have h1 := hr_neg_1 j
      have h2 := hβ_mono.monotone (show (⟨0, by omega⟩ : Fin n) ≤ j from Nat.zero_le _)
      linarith [hα0_pos.trans hα01]
    let L : ℝ[X] := X - C ((a + b) / 2)
    have hL_deg : L.natDegree = 1 := Polynomial.natDegree_X_sub_C _
    have hLa_neg : L.eval a < 0 := by simp [L]; linarith
    have hLb_pos : 0 < L.eval b := by simp [L]; linarith
    have hQt_α0_pos : 0 < (Qtilde t₀).eval (α 0) :=
      hQt_pos_outside ht1_pos hα0_pos (by simp) (by simp [not_lt_of_gt (hα01.trans hα12)])
    have hQt_α1_pos : 0 < (Qtilde t₀).eval (α 1) :=
      hQt_pos_outside ht1_pos (hα0_pos.trans hα01) (by simp) (by simp [not_lt_of_gt hα12])
    have hQt_α2_pos : 0 < (Qtilde t₀).eval (α 2) :=
      hQt_pos_outside ht1_pos (hα0_pos.trans (hα01.trans hα12))
        (by simp [not_lt_of_gt hα12]) (by simp)
    have hQt_α3_pos : 0 < (Qtilde t₀).eval (α 3) :=
      hQt_pos_outside ht1_pos (hα0_pos.trans (hα01.trans (hα12.trans hα23)))
        (by simp [not_lt_of_gt (hα12.trans hα23)]) (by simp)
    obtain ⟨Q2, β2, γ2, hQ2_real, hβ2_mono, hγ2_mono, hβ2_0_pos, hγ2_0_pos, _, hγ2_lt_α1,
      hβ2_bds, hroot2_β, hroot2_γ⟩ :=
      partB_perturb_one_double hd (hQt_mon t₀) (hQt_deg t₀) (hQt_sign ht1_pos.le) hL_deg
        hβ_mono hr_neg_pos (fun i j hij ↦ hr_neg_sep i j hij.symm) hr_neg_mul
        ha_Ioo.1 ha_Ioo.2 hα0_pos hQt_α0_pos ha_root hQt_α1_pos hLa_neg b r_b hr_b_pos hmult_b
        (fun x hx ↦ hb_nonneg x (hIcc_b hx)) hLb_pos hβ0_lb
    obtain ⟨Q1, β1, γ1, hQ1_real, hβ1_mono, hγ1_mono, hβ1_0_pos, hγ1_0_pos, hα2_lt_γ1, _,
      hβ1_bds, hroot1_β, hroot1_γ⟩ :=
      partB_perturb_one_double hd (hQt_mon t₀) (hQt_deg t₀) (hQt_sign ht1_pos.le)
        (by rw [Polynomial.natDegree_neg]; exact hL_deg)
        hβ_mono hr_neg_pos (fun i j hij ↦ hr_neg_sep i j hij.symm) hr_neg_mul
        hb_Ioo.1 hb_Ioo.2 (hα0_pos.trans (hα01.trans hα12))
        hQt_α2_pos hb_root hQt_α3_pos (by simp [hLb_pos]) a r_a hr_a_pos hmult_a
        (fun x hx ↦ ha_nonneg x (hIcc_a hx)) (by simp [hLa_neg]) hβ0_lb
    have hβ1_lt_γ1 : β1 ⟨d - 5, by omega⟩ < γ1 0 := by
      linarith [(hβ1_bds ⟨d - 5, by omega⟩).2, hr_neg_2 ⟨d - 5, by omega⟩, hα2_lt_γ1]
    have hγ2_lt_β2 : γ2 1 < β2 ⟨0, by omega⟩ := by
      linarith [hγ2_lt_α1, (hβ2_bds ⟨0, by omega⟩).1, hr_neg_1 ⟨0, by omega⟩]
    exact ⟨Q1, Q2, β1, β2, γ1, γ2, hQ1_real, hQ2_real, hβ1_mono, hβ2_mono, hγ1_mono, hγ2_mono,
      hβ1_0_pos, hβ2_0_pos, hγ1_0_pos, hγ2_0_pos, hβ1_lt_γ1, hγ2_lt_β2,
      hroot1_β, hroot1_γ, hroot2_β, hroot2_γ⟩
  · obtain ⟨t₁, ht₁_pos, hnr_t₁, x₁, hx₁_Ioo, x₂, hx₂_Ioo, hx₁₂, hx₁_root, hx₂_root⟩ :=
      partB_valley_step QStar R (hα0_pos.trans (hα01.trans hα12)) hgt12 ht2_pos hQt_mon hR_pos
        ht2_eq ht1_lt
    let Q2 : Fin d → ℝ := coeffsOf d (Qtilde t₁)
    let γ2 : Fin 2 → ℝ := ![x₁, x₂]
    have hQ2_poly : polyOf Q2 = Qtilde t₁ := polyOf_coeffsOf (hQt_mon t₁) (hQt_deg t₁)
    have hγ2_mono : StrictMono γ2 := fun i j hij ↦ by
      match i, j with
      | 0, 1 => exact hx₁₂
      | 0, 0 | 1, 0 | 1, 1 => exact absurd hij (by decide)
    have hγ2_0_pos : 0 < γ2 0 := hα0_pos.trans hx₁_Ioo.1
    have hγ2_lt_β : γ2 1 < β ⟨0, by omega⟩ := hx₂_Ioo.2.trans hα1_lt_β0
    have hroot2_γ : ∀ i : Fin 2, (polyOf Q2).IsRoot (γ2 i) := fun i ↦ by
      rw [hQ2_poly, Polynomial.IsRoot.def]
      match i with | 0 => exact hx₁_root | 1 => exact hx₂_root
    have hQ2_mem : Q2 ∈ realizationSet (sigmaBullet d (by omega)) 2 (d - 4) :=
      mem_realizationSet_iff.mpr (realizes_sigmaBullet_two_of_two_nonreal hd (hQt_sign ht₁_pos.le)
        (by rw [hQ2_poly]; exact hnr_t₁) γ2 hγ2_mono hγ2_0_pos hroot2_γ β hβ_mono hβ0_pos
        (fun j ↦ by rw [hQ2_poly]; exact hQt_root_β t₁ j))
    obtain ⟨Q1, β1, γ1, hQ1_real, hβ1_mono, hγ1_mono, hβ1_0_pos, hγ1_0_pos, hβ1_lt_γ1,
      hroot1_β, hroot1_γ⟩ := partB_recip_from_Q2 hd Q2 β γ2 hQ2_mem hβ_mono hγ2_mono hβ0_pos
      hγ2_0_pos hγ2_lt_β (fun j ↦ by rw [hQ2_poly]; exact hQt_root_β t₁ j) hroot2_γ
    exact ⟨Q1, Q2, β1, β, γ1, γ2, hQ1_real, hQ2_mem, hβ1_mono, hβ_mono, hγ1_mono, hγ2_mono,
      hβ1_0_pos, hβ0_pos, hγ1_0_pos, hγ2_0_pos, hβ1_lt_γ1, hγ2_lt_β,
      hroot1_β, hroot1_γ, fun j ↦ by rw [hQ2_poly]; exact hQt_root_β t₁ j, hroot2_γ⟩

end

end Papers.arxiv_2109_07182

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shamshad Husain, Uqba Rafat, "Inertial
   Modified S-Iteration Process for Split Monotone Inclusion and Fixed Point Problem In Real
   Hilbert Space", arXiv:2110.03910, https://arxiv.org/abs/2110.03910. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_03910.Preliminaries
public import Papers.arxiv_2110_03910.Algorithm

/-!
# Asymptotic Regularity and Weak Convergence for Inertial Modified S-Iteration

Norm-limit, asymptotic regularity, and weak convergence theorems for the inertial modified
S-iteration process in real inner product and Hilbert spaces (`arXiv:2110.03910`, Husain and
Rafat, 2021).

## Main declarations

- `Papers.arxiv_2110_03910.theorem_3_1_general`, `Papers.arxiv_2110_03910.theorem_3_1`,
  `Papers.arxiv_2110_03910.theorem_3_1_of_cocoercive`: existence of $\lim \|x_n - x^*\|$ and
  asymptotic regularity $\|x_n - \mathcal{S}(x_n)\| \to 0$, $\|x_n - \mathfrak{J}'(x_n)\| \to 0$.
- `Papers.arxiv_2110_03910.theorem_3_2_general`, `Papers.arxiv_2110_03910.theorem_3_2`,
  `Papers.arxiv_2110_03910.theorem_3_2_of_cocoercive`: weak convergence to a unique common
  fixed point of $\mathcal{S}$ and $\mathfrak{J}'$.

## Source correspondence

- `ASVAO-Template.tex` (`arXiv:2110.03910`), Section 3:
  - Theorem 3.1 (lines 245–269): `theorem_3_1_general`, `theorem_3_1`,
    `theorem_3_1_of_cocoercive` (with `(D3)`–`(D4)` proved in `inertialModS_d3_d4_hold`).
  - Theorem 3.2 (lines 425–427): `theorem_3_2_general`, `theorem_3_2`,
    `theorem_3_2_of_cocoercive`.

## Formalization Notes

- None for theorem statements covered in this file. Conditions `(D3)`–`(D4)` in Theorem 3.1 are
  proved automatically from `(D1)`–`(D2)` (`inertialModS_d3_d4_hold`), and Theorem 3.2 is proved
  without asserting $\mathrm{Fix}(\mathfrak{J}') = \Omega$ in the intermediate proof step
  (`ASVAO-Template.tex:430`).
-/

public section

open Bornology Filter Set Topology
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2110_03910

section SectionThreeWeak

private lemma lipschitzWith_one_norm_sub_le {H : Type*} [NormedAddCommGroup H]
    {T : H → H} (hT : LipschitzWith 1 T) (u v : H) :
    ‖T u - T v‖ ≤ ‖u - v‖ := by
  simpa [dist_eq_norm] using hT.dist_le_mul u v

/-- General convergence of norms and asymptotic regularity for the inertial modified
S-iteration of two nonexpansive maps $S, J' : H \to H$ with a common fixed point $x^*$. -/
theorem theorem_3_1_general {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {S J' : H → H} (hS : LipschitzWith 1 S) (hJ' : LipschitzWith 1 J')
    {θ α β : ℕ → ℝ} {θBar δ : ℝ} (x₀ x₁ : H)
    (hθ_sum : Summable (fun n ↦ θ (n + 1)))
    (hθ_bnd : ∀ n ≥ 1, θ n ∈ Set.Icc 0 θBar)
    (hθBar : θBar ∈ Set.Ico 0 1)
    (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hα : ∀ n ≥ 1, α n ∈ Set.Icc δ (1 - δ))
    (hβ : ∀ n ≥ 1, β n ∈ Set.Icc δ (1 - δ))
    {xStar : H} (hxStar : xStar ∈ Function.fixedPoints S ∩ Function.fixedPoints J') :
    (∃ l : ℝ, Tendsto (fun n ↦ ‖inertialModSSeq S J' θ α β x₀ x₁ n - xStar‖) atTop (𝓝 l)) ∧
      Tendsto (fun n ↦ ‖inertialModSSeq S J' θ α β x₀ x₁ n -
        S (inertialModSSeq S J' θ α β x₀ x₁ n)‖) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ‖inertialModSSeq S J' θ α β x₀ x₁ n -
        J' (inertialModSSeq S J' θ α β x₀ x₁ n)‖) atTop (𝓝 0) := by
  let x := inertialModSSeq S J' θ α β x₀ x₁
  let w := inertialModSW S J' θ α β x₀ x₁
  let y := inertialModSY S J' θ α β x₀ x₁
  have hpS : S xStar = xStar := hxStar.1
  have hpJ' : J' xStar = xStar := hxStar.2
  have hIcc : Set.Icc δ (1 - δ) ⊆ Set.Icc (0 : ℝ) 1 := fun z hz ↦
    ⟨hδ.1.le.trans hz.1, hz.2.trans (by linarith [hδ.1])⟩
  obtain ⟨K, _, hK⟩ := inertialModS_bounded_sub hS hJ' x₀ x₁ hθ_sum
    (fun n hn ↦ (hθ_bnd n hn).1) (fun n hn ↦ hIcc (hα n hn)) (fun n hn ↦ hIcc (hβ n hn))
    hpS hpJ'
  have hdiff_bdd : ∀ n, ‖x (n + 1) - x n‖ ≤ 2 * K := fun n ↦ by
    calc ‖x (n + 1) - x n‖
        = ‖(x (n + 1) - xStar) - (x n - xStar)‖ := by congr 1; abel
      _ ≤ ‖x (n + 1) - xStar‖ + ‖x n - xStar‖ := norm_sub_le _ _
      _ ≤ K + K := add_le_add (hK (n + 1)) (hK n)
      _ = 2 * K := by ring
  let ψ : ℕ → ℝ := fun n ↦ ‖x n - xStar‖ ^ 2
  let d : ℕ → ℝ := fun n ↦
    if n = 0 then 0 else θ n * (1 + θ n) * ‖x n - x (n - 1)‖ ^ 2
  have hd_nn : ∀ n, 0 ≤ d n := fun n ↦ by
    cases n with
    | zero => simp [d]
    | succ m =>
      simp only [d, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      have hθm := (hθ_bnd (m + 1) (by omega)).1
      positivity
  have hd_sum : Summable d :=
    inertialModS_delta_summable x₀ x₁ hθ_sum hθ_bnd hθBar.1 hdiff_bdd
  let θ' : ℕ → ℝ := fun n ↦ if n = 0 then 0 else θ n
  have hθ'_bnd : ∀ n ≥ 1, 0 ≤ θ' n ∧ θ' n ≤ θBar := fun n hn ↦ by
    have hne : n ≠ 0 := by omega
    simpa [θ', hne] using hθ_bnd n hn
  have hψ_rec : ∀ n ≥ 1, ψ (n + 1) ≤ ψ n + θ' n * (ψ n - ψ (n - 1)) + d n := fun n hn ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have hne : m + 1 ≠ 0 := Nat.succ_ne_zero m
    simp only [ψ, θ', d, hne, ↓reduceIte, Nat.add_sub_cancel]
    have hsq := norm_inertialModSSeq_sq_step hS hJ' θ α β x₀ x₁ hpS hpJ' m
      (hIcc (hα (m + 1) (by omega))) (hIcc (hβ (m + 1) (by omega)))
    change ‖x (m + 2) - xStar‖ ^ 2 ≤ _ at hsq
    rw [show m + 1 + 1 = m + 2 from rfl]
    linarith
  obtain ⟨_, l₂, hl₂_nn, hl₂⟩ := lemma_2_3 (ψ := ψ) (fun _ ↦ sq_nonneg _) hd_nn hd_sum
    hθBar.2 hθ'_bnd hψ_rec
  let c : ℝ := Real.sqrt l₂
  have hc_nn : 0 ≤ c := Real.sqrt_nonneg l₂
  have hlim_norm : Tendsto (fun n ↦ ‖x n - xStar‖) atTop (𝓝 c) := by
    have hsqrt : Tendsto (fun n ↦ Real.sqrt (ψ n)) atTop (𝓝 c) :=
      (Continuous.tendsto Real.continuous_sqrt l₂).comp hl₂
    simpa [ψ, Real.sqrt_sq (norm_nonneg _)] using hsqrt
  have hθ_zero : Tendsto (fun m ↦ θ (m + 1)) atTop (𝓝 0) := hθ_sum.tendsto_atTop_zero
  have hw_lim : Tendsto (fun m ↦ ‖w (m + 1) - xStar‖) atTop (𝓝 c) := by
    have hlim_sq : Tendsto (fun n ↦ ‖x n - xStar‖ ^ 2) atTop (𝓝 (c ^ 2)) := by
      simpa [ψ, c, Real.sq_sqrt hl₂_nn] using hl₂
    have h1 : Tendsto (fun m ↦ (1 + θ (m + 1)) * ‖x (m + 1) - xStar‖ ^ 2) atTop
        (𝓝 ((1 + 0) * c ^ 2)) :=
      (tendsto_const_nhds.add hθ_zero).mul ((tendsto_add_atTop_iff_nat 1).mpr hlim_sq)
    have h2 : Tendsto (fun m ↦ θ (m + 1) * ‖x m - xStar‖ ^ 2) atTop (𝓝 (0 * c ^ 2)) :=
      hθ_zero.mul hlim_sq
    have h3 : Tendsto (fun m ↦ θ (m + 1) * (1 + θ (m + 1)) * ‖x (m + 1) - x m‖ ^ 2) atTop
        (𝓝 0) := by
      refine squeeze_zero (fun m ↦ ?_) (fun m ↦ ?_)
        (by simpa using hθ_zero.mul_const ((1 + θBar) * (2 * K) ^ 2))
      · have := (hθ_bnd (m + 1) (by omega)).1; positivity
      · have hθm := hθ_bnd (m + 1) (by omega)
        have h1' : 1 + θ (m + 1) ≤ 1 + θBar := by linarith [hθm.2]
        have h2' : ‖x (m + 1) - x m‖ ^ 2 ≤ (2 * K) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hdiff_bdd m) 2
        calc θ (m + 1) * (1 + θ (m + 1)) * ‖x (m + 1) - x m‖ ^ 2
            ≤ θ (m + 1) * ((1 + θBar) * (2 * K) ^ 2) := by
              rw [mul_assoc]
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul h1' h2' (sq_nonneg _) (by linarith [hθBar.1])) hθm.1
          _ = _ := by ring
    have hw_sq_eq : (fun m ↦ ‖w (m + 1) - xStar‖ ^ 2) = fun m ↦
        (1 + θ (m + 1)) * ‖x (m + 1) - xStar‖ ^ 2 - θ (m + 1) * ‖x m - xStar‖ ^ 2 +
          θ (m + 1) * (1 + θ (m + 1)) * ‖x (m + 1) - x m‖ ^ 2 := by
      ext m
      have hw_eq : w (m + 1) - xStar =
          (1 + θ (m + 1)) • (x (m + 1) - xStar) +
            (1 - (1 + θ (m + 1))) • (x m - xStar) := by
        simp only [w, inertialModSW_succ, sub_add_cancel_left, add_smul, one_smul, neg_smul,
          smul_sub]
        abel
      have hid := identity_2_1 (1 + θ (m + 1)) (x (m + 1) - xStar) (x m - xStar)
      rw [← hw_eq] at hid
      have hsub : (x (m + 1) - xStar) - (x m - xStar) = x (m + 1) - x m := by abel
      rw [hsub] at hid
      linarith
    have hw_sq_lim : Tendsto (fun m ↦ ‖w (m + 1) - xStar‖ ^ 2) atTop (𝓝 (c ^ 2)) := by
      rw [hw_sq_eq]
      have hcomb := (h1.sub h2).add h3
      simpa using hcomb
    have hsqrt := (Continuous.tendsto Real.continuous_sqrt (c ^ 2)).comp hw_sq_lim
    simp only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hc_nn] at hsqrt
    exact hsqrt
  have hy_lim : Tendsto (fun m ↦ ‖y (m + 1) - xStar‖) atTop (𝓝 c) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      ((tendsto_add_atTop_iff_nat 2).mpr hlim_norm) hw_lim (fun m ↦ ?_) (fun m ↦ ?_)
    · exact (norm_inertialModSSeq_succ_sub_le hS hJ' θ α β x₀ x₁ hpS hpJ' m
        (hIcc (hα (m + 1) (by omega))) (hIcc (hβ (m + 1) (by omega)))).1
    · exact (norm_inertialModSSeq_succ_sub_le hS hJ' θ α β x₀ x₁ hpS hpJ' m
        (hIcc (hα (m + 1) (by omega))) (hIcc (hβ (m + 1) (by omega)))).2
  have hδ01 : δ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hδ.1, by linarith [hδ.2]⟩
  have hw_bdd : IsBoundedUnder (· ≤ ·) atTop (fun m ↦ ‖w (m + 1) - xStar‖) :=
    hw_lim.bddAbove_range.isBoundedUnder_of_range
  have hy_bdd : IsBoundedUnder (· ≤ ·) atTop (fun m ↦ ‖y (m + 1) - xStar‖) :=
    hy_lim.bddAbove_range.isBoundedUnder_of_range
  have hSw_res : Tendsto (fun m ↦ ‖w (m + 1) - S (w (m + 1))‖) atTop (𝓝 0) := by
    have hSw_bdd : IsBoundedUnder (· ≤ ·) atTop (fun m ↦ ‖S (w (m + 1)) - xStar‖) := by
      obtain ⟨B, hB⟩ := hw_bdd
      rw [Filter.eventually_map] at hB
      refine ⟨B, Filter.eventually_map.mpr ?_⟩
      filter_upwards [hB] with m hm
      have h1 : ‖S (w (m + 1)) - xStar‖ ≤ ‖w (m + 1) - xStar‖ := by
        simpa [hpS] using lipschitzWith_one_norm_sub_le hS (w (m + 1)) xStar
      exact h1.trans hm
    have hSw_sup : limsup (fun m ↦ ‖S (w (m + 1)) - xStar‖) atTop ≤ c := by
      have hle : limsup (fun m ↦ ‖S (w (m + 1)) - xStar‖) atTop ≤
          limsup (fun m ↦ ‖w (m + 1) - xStar‖) atTop :=
        limsup_le_limsup (Eventually.of_forall fun m ↦ by
          simpa [hpS] using lipschitzWith_one_norm_sub_le hS (w (m + 1)) xStar)
          (isCoboundedUnder_le_of_le atTop fun _ ↦ norm_nonneg _) hw_bdd
      simpa [hw_lim.limsup_eq] using hle
    have hcomb_eq : (fun m ↦ ‖(1 - β (m + 1)) • (w (m + 1) - xStar) +
        (1 - (1 - β (m + 1))) • (S (w (m + 1)) - xStar)‖) =
        fun m ↦ ‖y (m + 1) - xStar‖ := by
      ext m
      congr 1
      simp only [y, inertialModSY_apply, sub_sub_cancel, smul_sub, sub_smul, one_smul]
      abel
    have hres := lemma_2_1_repaired (α := fun m ↦ 1 - β (m + 1)) hδ01
      (fun m ↦ by
        have hm := hβ (m + 1) (by omega)
        exact ⟨by linarith [hm.2], by linarith [hm.1]⟩)
      hc_nn hw_bdd hSw_bdd (le_of_eq hw_lim.limsup_eq) hSw_sup
      (by rw [hcomb_eq]; exact hy_lim.liminf_eq)
    simpa only [sub_sub_sub_cancel_right] using hres
  have hSJ_res : Tendsto (fun m ↦ ‖S (y (m + 1)) - J' (y (m + 1))‖) atTop (𝓝 0) := by
    have hSy_bdd : IsBoundedUnder (· ≤ ·) atTop (fun m ↦ ‖S (y (m + 1)) - xStar‖) := by
      obtain ⟨B, hB⟩ := hy_bdd
      rw [Filter.eventually_map] at hB
      refine ⟨B, Filter.eventually_map.mpr ?_⟩
      filter_upwards [hB] with m hm
      have h1 : ‖S (y (m + 1)) - xStar‖ ≤ ‖y (m + 1) - xStar‖ := by
        simpa [hpS] using lipschitzWith_one_norm_sub_le hS (y (m + 1)) xStar
      exact h1.trans hm
    have hJy_bdd : IsBoundedUnder (· ≤ ·) atTop (fun m ↦ ‖J' (y (m + 1)) - xStar‖) := by
      obtain ⟨B, hB⟩ := hy_bdd
      rw [Filter.eventually_map] at hB
      refine ⟨B, Filter.eventually_map.mpr ?_⟩
      filter_upwards [hB] with m hm
      have h1 : ‖J' (y (m + 1)) - xStar‖ ≤ ‖y (m + 1) - xStar‖ := by
        simpa [hpJ'] using lipschitzWith_one_norm_sub_le hJ' (y (m + 1)) xStar
      exact h1.trans hm
    have hSy_sup : limsup (fun m ↦ ‖S (y (m + 1)) - xStar‖) atTop ≤ c := by
      have hle : limsup (fun m ↦ ‖S (y (m + 1)) - xStar‖) atTop ≤
          limsup (fun m ↦ ‖y (m + 1) - xStar‖) atTop :=
        limsup_le_limsup (Eventually.of_forall fun m ↦ by
          simpa [hpS] using lipschitzWith_one_norm_sub_le hS (y (m + 1)) xStar)
          (isCoboundedUnder_le_of_le atTop fun _ ↦ norm_nonneg _) hy_bdd
      simpa [hy_lim.limsup_eq] using hle
    have hJy_sup : limsup (fun m ↦ ‖J' (y (m + 1)) - xStar‖) atTop ≤ c := by
      have hle : limsup (fun m ↦ ‖J' (y (m + 1)) - xStar‖) atTop ≤
          limsup (fun m ↦ ‖y (m + 1) - xStar‖) atTop :=
        limsup_le_limsup (Eventually.of_forall fun m ↦ by
          simpa [hpJ'] using lipschitzWith_one_norm_sub_le hJ' (y (m + 1)) xStar)
          (isCoboundedUnder_le_of_le atTop fun _ ↦ norm_nonneg _) hy_bdd
      simpa [hy_lim.limsup_eq] using hle
    have hx2_lim : Tendsto (fun m ↦ ‖x (m + 2) - xStar‖) atTop (𝓝 c) :=
      (tendsto_add_atTop_iff_nat 2).mpr hlim_norm
    have hcomb_eq : (fun m ↦ ‖(1 - α (m + 1)) • (S (y (m + 1)) - xStar) +
        (1 - (1 - α (m + 1))) • (J' (y (m + 1)) - xStar)‖) =
        fun m ↦ ‖x (m + 2) - xStar‖ := by
      ext m
      congr 1
      simp only [x, inertialModSSeq_add_two, sub_sub_cancel, smul_sub, sub_smul, one_smul]
      abel
    have hres := lemma_2_1_repaired (α := fun m ↦ 1 - α (m + 1)) hδ01
      (fun m ↦ by
        have hm := hα (m + 1) (by omega)
        exact ⟨by linarith [hm.2], by linarith [hm.1]⟩)
      hc_nn hSy_bdd hJy_bdd hSy_sup hJy_sup
      (by rw [hcomb_eq]; exact hx2_lim.liminf_eq)
    simpa only [sub_sub_sub_cancel_right] using hres
  have hyw_res : Tendsto (fun m ↦ ‖y (m + 1) - w (m + 1)‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hSw_res
    have hdiff : y (m + 1) - w (m + 1) = β (m + 1) • (S (w (m + 1)) - w (m + 1)) := by
      simp only [y, inertialModSY_apply, sub_smul, one_smul, smul_sub]
      abel
    have hβ_bnd := hIcc (hβ (m + 1) (by omega))
    calc ‖y (m + 1) - w (m + 1)‖
        = β (m + 1) * ‖S (w (m + 1)) - w (m + 1)‖ := by
          rw [hdiff, norm_smul, Real.norm_of_nonneg hβ_bnd.1]
      _ ≤ 1 * ‖S (w (m + 1)) - w (m + 1)‖ :=
          mul_le_mul_of_nonneg_right hβ_bnd.2 (norm_nonneg _)
      _ = ‖w (m + 1) - S (w (m + 1))‖ := by rw [one_mul, norm_sub_rev]
  have hwx_res : Tendsto (fun m ↦ ‖w (m + 1) - x (m + 1)‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
      (by simpa using hθ_zero.mul_const (2 * K))
    have hdiff : w (m + 1) - x (m + 1) = θ (m + 1) • (x (m + 1) - x m) := by
      simp only [w, inertialModSW_succ]; abel
    have hθm := (hθ_bnd (m + 1) (by omega)).1
    calc ‖w (m + 1) - x (m + 1)‖
        = θ (m + 1) * ‖x (m + 1) - x m‖ := by
          rw [hdiff, norm_smul, Real.norm_of_nonneg hθm]
      _ ≤ θ (m + 1) * (2 * K) := mul_le_mul_of_nonneg_left (hdiff_bdd m) hθm
  have hxS_shift : Tendsto (fun m ↦ ‖x (m + 1) - S (x (m + 1))‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
      (by simpa using (hwx_res.const_mul 2).add hSw_res)
    have hS_lip := lipschitzWith_one_norm_sub_le hS (w (m + 1)) (x (m + 1))
    calc ‖x (m + 1) - S (x (m + 1))‖
        = ‖(x (m + 1) - w (m + 1)) + (w (m + 1) - S (w (m + 1))) +
            (S (w (m + 1)) - S (x (m + 1)))‖ := by congr 1; abel
      _ ≤ ‖(x (m + 1) - w (m + 1)) + (w (m + 1) - S (w (m + 1)))‖ +
            ‖S (w (m + 1)) - S (x (m + 1))‖ := norm_add_le _ _
      _ ≤ (‖x (m + 1) - w (m + 1)‖ + ‖w (m + 1) - S (w (m + 1))‖) +
            ‖w (m + 1) - x (m + 1)‖ := add_le_add (norm_add_le _ _) hS_lip
      _ = 2 * ‖w (m + 1) - x (m + 1)‖ + ‖w (m + 1) - S (w (m + 1))‖ := by
          rw [norm_sub_rev (x (m + 1)) (w (m + 1))]; ring
  have hyx_res : Tendsto (fun m ↦ ‖y (m + 1) - x (m + 1)‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
      (by simpa using hyw_res.add hwx_res)
    calc ‖y (m + 1) - x (m + 1)‖
        = ‖(y (m + 1) - w (m + 1)) + (w (m + 1) - x (m + 1))‖ := by congr 1; abel
      _ ≤ ‖y (m + 1) - w (m + 1)‖ + ‖w (m + 1) - x (m + 1)‖ := norm_add_le _ _
  have hxJ_shift : Tendsto (fun m ↦ ‖x (m + 1) - J' (x (m + 1))‖) atTop (𝓝 0) := by
    have hsum_zero : Tendsto (fun m ↦ 2 * ‖y (m + 1) - x (m + 1)‖ + 2 * ‖y (m + 1) - w (m + 1)‖ +
        ‖w (m + 1) - S (w (m + 1))‖ + ‖S (y (m + 1)) - J' (y (m + 1))‖) atTop (𝓝 0) := by
      simpa using (((hyx_res.const_mul 2).add (hyw_res.const_mul 2)).add hSw_res).add hSJ_res
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hsum_zero
    have hS_lip := lipschitzWith_one_norm_sub_le hS (w (m + 1)) (y (m + 1))
    have hJ_lip := lipschitzWith_one_norm_sub_le hJ' (y (m + 1)) (x (m + 1))
    calc ‖x (m + 1) - J' (x (m + 1))‖
        = ‖(x (m + 1) - y (m + 1)) + (y (m + 1) - w (m + 1)) + (w (m + 1) - S (w (m + 1))) +
            (S (w (m + 1)) - S (y (m + 1))) + (S (y (m + 1)) - J' (y (m + 1))) +
            (J' (y (m + 1)) - J' (x (m + 1)))‖ := by congr 1; abel
      _ ≤ ‖(x (m + 1) - y (m + 1)) + (y (m + 1) - w (m + 1)) + (w (m + 1) - S (w (m + 1))) +
            (S (w (m + 1)) - S (y (m + 1))) + (S (y (m + 1)) - J' (y (m + 1)))‖ +
            ‖J' (y (m + 1)) - J' (x (m + 1))‖ := norm_add_le _ _
      _ ≤ ‖(x (m + 1) - y (m + 1)) + (y (m + 1) - w (m + 1)) + (w (m + 1) - S (w (m + 1))) +
            (S (w (m + 1)) - S (y (m + 1)))‖ + ‖S (y (m + 1)) - J' (y (m + 1))‖ +
            ‖y (m + 1) - x (m + 1)‖ := by gcongr; exact norm_add_le _ _
      _ ≤ (‖(x (m + 1) - y (m + 1)) + (y (m + 1) - w (m + 1)) +
            (w (m + 1) - S (w (m + 1)))‖ + ‖S (w (m + 1)) - S (y (m + 1))‖) +
            ‖S (y (m + 1)) - J' (y (m + 1))‖ + ‖y (m + 1) - x (m + 1)‖ := by
          gcongr; exact norm_add_le _ _
      _ ≤ ((‖(x (m + 1) - y (m + 1)) + (y (m + 1) - w (m + 1))‖ +
            ‖w (m + 1) - S (w (m + 1))‖) + ‖w (m + 1) - y (m + 1)‖) +
            ‖S (y (m + 1)) - J' (y (m + 1))‖ + ‖y (m + 1) - x (m + 1)‖ := by
          gcongr; exact norm_add_le _ _
      _ ≤ (((‖x (m + 1) - y (m + 1)‖ + ‖y (m + 1) - w (m + 1)‖) +
            ‖w (m + 1) - S (w (m + 1))‖) + ‖w (m + 1) - y (m + 1)‖) +
            ‖S (y (m + 1)) - J' (y (m + 1))‖ + ‖y (m + 1) - x (m + 1)‖ := by
          gcongr; exact norm_add_le _ _
      _ = 2 * ‖y (m + 1) - x (m + 1)‖ + 2 * ‖y (m + 1) - w (m + 1)‖ +
            ‖w (m + 1) - S (w (m + 1))‖ + ‖S (y (m + 1)) - J' (y (m + 1))‖ := by
          rw [norm_sub_rev (x (m + 1)) (y (m + 1)), norm_sub_rev (w (m + 1)) (y (m + 1))]; ring
  exact ⟨⟨c, hlim_norm⟩,
    (tendsto_add_atTop_iff_nat 1).mp hxS_shift,
    (tendsto_add_atTop_iff_nat 1).mp hxJ_shift⟩

/-- Convergence of norms and asymptotic regularity for the inertial modified S-iteration
applied to $S$ and the Byrne–Moudafi split resolvent operator
$\mathfrak{J}' = \mathrm{splitResolventOp}\;g_1\;B_1\;g_2\;B_2\;A\;\lambda\;\gamma$. -/
theorem theorem_3_1 {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    {g₁ : H₁ → H₁} {B₁ : H₁ → Set H₁} {g₂ : H₂ → H₂} {B₂ : H₂ → Set H₂}
    (hB₁ : MonotoneOperator.IsMaximalMonotone B₁)
    (hB₂ : MonotoneOperator.IsMaximalMonotone B₂)
    (A : H₁ →L[ℝ] H₂) {lam γ : ℝ} (hlam : 0 < lam)
    {S : H₁ → H₁} (hS : LipschitzWith 1 S)
    (hJ' : LipschitzWith 1 (splitResolventOp g₁ B₁ g₂ B₂ A lam γ))
    {θ α β : ℕ → ℝ} {θBar δ : ℝ} (x₀ x₁ : H₁)
    (hθ_sum : Summable (fun n ↦ θ (n + 1)))
    (hθ_bnd : ∀ n ≥ 1, θ n ∈ Set.Icc 0 θBar)
    (hθBar : θBar ∈ Set.Ico 0 1)
    (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hα : ∀ n ≥ 1, α n ∈ Set.Icc δ (1 - δ))
    (hβ : ∀ n ≥ 1, β n ∈ Set.Icc δ (1 - δ))
    {xStar : H₁}
    (hxStar : xStar ∈ Function.fixedPoints S ∩ smipSolSet g₁ B₁ g₂ B₂ A) :
    (∃ l : ℝ, Tendsto (fun n ↦ ‖inertialModSSeq S (splitResolventOp g₁ B₁ g₂ B₂ A lam γ)
        θ α β x₀ x₁ n - xStar‖) atTop (𝓝 l)) ∧
      Tendsto (fun n ↦ ‖inertialModSSeq S (splitResolventOp g₁ B₁ g₂ B₂ A lam γ)
        θ α β x₀ x₁ n - S (inertialModSSeq S (splitResolventOp g₁ B₁ g₂ B₂ A lam γ)
          θ α β x₀ x₁ n)‖) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ‖inertialModSSeq S (splitResolventOp g₁ B₁ g₂ B₂ A lam γ)
        θ α β x₀ x₁ n - splitResolventOp g₁ B₁ g₂ B₂ A lam γ
          (inertialModSSeq S (splitResolventOp g₁ B₁ g₂ B₂ A lam γ)
            θ α β x₀ x₁ n)‖) atTop (𝓝 0) :=
  theorem_3_1_general hS hJ' x₀ x₁ hθ_sum hθ_bnd hθBar hδ hα hβ
    ⟨hxStar.1, smipSolSet_subset_fixedPoints_splitResolventOp hB₁ hB₂ A hlam γ hxStar.2⟩

/-- Specialization of `theorem_3_1` deriving nonexpansiveness of $\mathfrak{J}'$ from
$\mu$- and $\nu$-cocoercivity of $g_1$ and $g_2$ and the step-size bounds
$0 < \lambda \le 2\min(\mu, \nu)$ and $0 \le \gamma \|A\|^2 \le 2 - \lambda/(2\nu)$. -/
theorem theorem_3_1_of_cocoercive {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    {g₁ : H₁ → H₁} {B₁ : H₁ → Set H₁} {g₂ : H₂ → H₂} {B₂ : H₂ → Set H₂}
    {μ ν lam γ : ℝ} (hμ : 0 < μ) (hν : 0 < ν)
    (hg₁ : IsCocoercive μ g₁) (hg₂ : IsCocoercive ν g₂)
    (hB₁ : MonotoneOperator.IsMaximalMonotone B₁)
    (hB₂ : MonotoneOperator.IsMaximalMonotone B₂)
    (A : H₁ →L[ℝ] H₂) (hlam0 : 0 < lam) (hlam1 : lam ≤ 2 * μ) (hlam2 : lam ≤ 2 * ν)
    (hγ0 : 0 ≤ γ) (hγ_le : γ * ‖A‖ ^ 2 ≤ 2 - lam / (2 * ν))
    {S : H₁ → H₁} (hS : LipschitzWith 1 S)
    {θ α β : ℕ → ℝ} {θBar δ : ℝ} (x₀ x₁ : H₁)
    (hθ_sum : Summable (fun n ↦ θ (n + 1)))
    (hθ_bnd : ∀ n ≥ 1, θ n ∈ Set.Icc 0 θBar)
    (hθBar : θBar ∈ Set.Ico 0 1)
    (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hα : ∀ n ≥ 1, α n ∈ Set.Icc δ (1 - δ))
    (hβ : ∀ n ≥ 1, β n ∈ Set.Icc δ (1 - δ))
    {xStar : H₁}
    (hxStar : xStar ∈ Function.fixedPoints S ∩ smipSolSet g₁ B₁ g₂ B₂ A) :
    (∃ l : ℝ, Tendsto (fun n ↦ ‖inertialModSSeq S (splitResolventOp g₁ B₁ g₂ B₂ A lam γ)
        θ α β x₀ x₁ n - xStar‖) atTop (𝓝 l)) ∧
      Tendsto (fun n ↦ ‖inertialModSSeq S (splitResolventOp g₁ B₁ g₂ B₂ A lam γ)
        θ α β x₀ x₁ n - S (inertialModSSeq S (splitResolventOp g₁ B₁ g₂ B₂ A lam γ)
          θ α β x₀ x₁ n)‖) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ‖inertialModSSeq S (splitResolventOp g₁ B₁ g₂ B₂ A lam γ)
        θ α β x₀ x₁ n - splitResolventOp g₁ B₁ g₂ B₂ A lam γ
          (inertialModSSeq S (splitResolventOp g₁ B₁ g₂ B₂ A lam γ)
            θ α β x₀ x₁ n)‖) atTop (𝓝 0) :=
  theorem_3_1 hB₁ hB₂ A hlam0 hS
    (lipschitzWith_one_splitResolventOp hμ hν hg₁ hg₂ hB₁ hB₂ A hlam0 hlam1 hlam2 hγ0 hγ_le)
    x₀ x₁ hθ_sum hθ_bnd hθBar hδ hα hβ hxStar

/-- General weak convergence of the inertial modified S-iteration of two nonexpansive maps
$S, J' : H \to H$ to a unique common fixed point of $S$ and $J'$. -/
theorem theorem_3_2_general {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {S J' : H → H} (hS : LipschitzWith 1 S) (hJ' : LipschitzWith 1 J')
    {θ α β : ℕ → ℝ} {θBar δ : ℝ} (x₀ x₁ : H)
    (hθ_sum : Summable (fun n ↦ θ (n + 1)))
    (hθ_bnd : ∀ n ≥ 1, θ n ∈ Set.Icc 0 θBar)
    (hθBar : θBar ∈ Set.Ico 0 1)
    (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hα : ∀ n ≥ 1, α n ∈ Set.Icc δ (1 - δ))
    (hβ : ∀ n ≥ 1, β n ∈ Set.Icc δ (1 - δ))
    (hne : (Function.fixedPoints S ∩ Function.fixedPoints J').Nonempty) :
    ∃! q : H, q ∈ Function.fixedPoints S ∩ Function.fixedPoints J' ∧
      Tendsto (fun n ↦ toWeakSpace ℝ H (inertialModSSeq S J' θ α β x₀ x₁ n))
        atTop (𝓝 (toWeakSpace ℝ H q)) := by
  let x := inertialModSSeq S J' θ α β x₀ x₁
  obtain ⟨xStar, hxStar⟩ := hne
  have hmain := theorem_3_1_general hS hJ' x₀ x₁ hθ_sum hθ_bnd hθBar hδ hα hβ hxStar
  have hS_res : Tendsto (fun n ↦ x n - S (x n)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hmain.2.1
  have hJ_res : Tendsto (fun n ↦ x n - J' (x n)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hmain.2.2
  refine lemma_2_4 ⟨xStar, hxStar⟩ ?_ ?_
  · intro z hz
    exact (theorem_3_1_general hS hJ' x₀ x₁ hθ_sum hθ_bnd hθBar hδ hα hβ hz).1
  · rintro q ⟨φ, hφ, hq_weak⟩
    have hS_sub : Tendsto (fun k ↦ S (x (φ k)) - x (φ k)) atTop (𝓝 0) := by
      have heq : (fun k ↦ S (x (φ k)) - x (φ k)) = fun k ↦ -(x (φ k) - S (x (φ k))) := by
        ext k; abel
      rw [heq]
      simpa using (hS_res.comp hφ.tendsto_atTop).neg
    have hJ_sub : Tendsto (fun k ↦ J' (x (φ k)) - x (φ k)) atTop (𝓝 0) := by
      have heq : (fun k ↦ J' (x (φ k)) - x (φ k)) = fun k ↦ -(x (φ k) - J' (x (φ k))) := by
        ext k; abel
      rw [heq]
      simpa using (hJ_res.comp hφ.tendsto_atTop).neg
    have hS_sub_lip : LipschitzWith 1 (S ∘ Subtype.val : ↥(Set.univ : Set H) → H) := by
      simpa only [mul_one] using hS.comp (LipschitzWith.subtype_val Set.univ)
    have hJ_sub_lip : LipschitzWith 1 (J' ∘ Subtype.val : ↥(Set.univ : Set H) → H) := by
      simpa only [mul_one] using hJ'.comp (LipschitzWith.subtype_val Set.univ)
    have hfixS : S q = q := by
      obtain ⟨_, hqS⟩ := lemma_2_5 Set.univ_nonempty isClosed_univ convex_univ hS_sub_lip
        (x := fun k ↦ ⟨x (φ k), Set.mem_univ _⟩) hq_weak hS_sub
      exact hqS
    have hfixJ' : J' q = q := by
      obtain ⟨_, hqJ⟩ := lemma_2_5 Set.univ_nonempty isClosed_univ convex_univ hJ_sub_lip
        (x := fun k ↦ ⟨x (φ k), Set.mem_univ _⟩) hq_weak hJ_sub
      exact hqJ
    exact ⟨hfixS, hfixJ'⟩

/-- Weak convergence of the inertial modified S-iteration to a unique common fixed point of
$\mathcal{S}$ and
$\mathfrak{J}' = \mathrm{splitResolventOp}\;g_1\;B_1\;g_2\;B_2\;A\;\lambda\;\gamma$
when $\mathcal{F}(\mathcal{S}) \cap \Omega \ne \emptyset$. -/
theorem theorem_3_2 {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    {g₁ : H₁ → H₁} {B₁ : H₁ → Set H₁} {g₂ : H₂ → H₂} {B₂ : H₂ → Set H₂}
    (hB₁ : MonotoneOperator.IsMaximalMonotone B₁)
    (hB₂ : MonotoneOperator.IsMaximalMonotone B₂)
    (A : H₁ →L[ℝ] H₂) {lam γ : ℝ} (hlam : 0 < lam)
    {S : H₁ → H₁} (hS : LipschitzWith 1 S)
    (hJ' : LipschitzWith 1 (splitResolventOp g₁ B₁ g₂ B₂ A lam γ))
    {θ α β : ℕ → ℝ} {θBar δ : ℝ} (x₀ x₁ : H₁)
    (hθ_sum : Summable (fun n ↦ θ (n + 1)))
    (hθ_bnd : ∀ n ≥ 1, θ n ∈ Set.Icc 0 θBar)
    (hθBar : θBar ∈ Set.Ico 0 1)
    (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hα : ∀ n ≥ 1, α n ∈ Set.Icc δ (1 - δ))
    (hβ : ∀ n ≥ 1, β n ∈ Set.Icc δ (1 - δ))
    (hne : (Function.fixedPoints S ∩ smipSolSet g₁ B₁ g₂ B₂ A).Nonempty) :
    ∃! q : H₁, q ∈ Function.fixedPoints S ∩
        Function.fixedPoints (splitResolventOp g₁ B₁ g₂ B₂ A lam γ) ∧
      Tendsto (fun n ↦ toWeakSpace ℝ H₁
        (inertialModSSeq S (splitResolventOp g₁ B₁ g₂ B₂ A lam γ) θ α β x₀ x₁ n))
        atTop (𝓝 (toWeakSpace ℝ H₁ q)) :=
  let ⟨xStar, hxStar⟩ := hne
  theorem_3_2_general hS hJ' x₀ x₁ hθ_sum hθ_bnd hθBar hδ hα hβ
    ⟨xStar, hxStar.1, smipSolSet_subset_fixedPoints_splitResolventOp hB₁ hB₂ A hlam γ hxStar.2⟩

/-- Specialization of `theorem_3_2` under $\mu$- and $\nu$-cocoercivity and step-size
bounds. -/
theorem theorem_3_2_of_cocoercive {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    {g₁ : H₁ → H₁} {B₁ : H₁ → Set H₁} {g₂ : H₂ → H₂} {B₂ : H₂ → Set H₂}
    {μ ν lam γ : ℝ} (hμ : 0 < μ) (hν : 0 < ν)
    (hg₁ : IsCocoercive μ g₁) (hg₂ : IsCocoercive ν g₂)
    (hB₁ : MonotoneOperator.IsMaximalMonotone B₁)
    (hB₂ : MonotoneOperator.IsMaximalMonotone B₂)
    (A : H₁ →L[ℝ] H₂) (hlam0 : 0 < lam) (hlam1 : lam ≤ 2 * μ) (hlam2 : lam ≤ 2 * ν)
    (hγ0 : 0 ≤ γ) (hγ_le : γ * ‖A‖ ^ 2 ≤ 2 - lam / (2 * ν))
    {S : H₁ → H₁} (hS : LipschitzWith 1 S)
    {θ α β : ℕ → ℝ} {θBar δ : ℝ} (x₀ x₁ : H₁)
    (hθ_sum : Summable (fun n ↦ θ (n + 1)))
    (hθ_bnd : ∀ n ≥ 1, θ n ∈ Set.Icc 0 θBar)
    (hθBar : θBar ∈ Set.Ico 0 1)
    (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hα : ∀ n ≥ 1, α n ∈ Set.Icc δ (1 - δ))
    (hβ : ∀ n ≥ 1, β n ∈ Set.Icc δ (1 - δ))
    (hne : (Function.fixedPoints S ∩ smipSolSet g₁ B₁ g₂ B₂ A).Nonempty) :
    ∃! q : H₁, q ∈ Function.fixedPoints S ∩
        Function.fixedPoints (splitResolventOp g₁ B₁ g₂ B₂ A lam γ) ∧
      Tendsto (fun n ↦ toWeakSpace ℝ H₁
        (inertialModSSeq S (splitResolventOp g₁ B₁ g₂ B₂ A lam γ) θ α β x₀ x₁ n))
        atTop (𝓝 (toWeakSpace ℝ H₁ q)) :=
  theorem_3_2 hB₁ hB₂ A hlam0 hS
    (lipschitzWith_one_splitResolventOp hμ hν hg₁ hg₂ hB₁ hB₂ A hlam0 hlam1 hlam2 hγ0 hγ_le)
    x₀ x₁ hθ_sum hθ_bnd hθBar hδ hα hβ hne

end SectionThreeWeak

end Papers.arxiv_2110_03910

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Constantinos Poulias, "Diophantine
   inequalities of fractional degree", arXiv:2107.14536 (v1), https://arxiv.org/abs/2107.14536,
   DOI: https://doi.org/10.1112/mtk.12112. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_14536.DefiniteMajorArc
public import Papers.arxiv_2107_14536.MinorArcIntegrals
public import Papers.arxiv_2107_14536.TrivialArcs

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Positive-Definite Diophantine Representation Asymptotics (Theorem 1.3)

Formalization of **Theorem 1.3** (`\label{thm2.1.3}`) for Constantinos Poulias, *Diophantine
Inequalities of Fractional Degree*, *Mathematika* (2021), `arXiv:2107.14536v1`, under standard
Lean axioms. Combining the height cutoff `definiteRepCount_eq_inhomogBoxCount`, the exact
tent-trapezoid sandwich `inhomogBoxCount_trapezoid_sandwich`, the major-arc singular asymptotic
`tendsto_definiteMajorIntegral_div_rpow` (Lemma 8.1), and the minor- and trivial-arc Fejér
bounds `norm_setIntegral_minorArcs_fejer_le` and `norm_setIntegral_trivialArcs_fejer_le`
(`\label{eq2.8.5}`), we establish:

1. **Weighted Fejér integral asymptotic**: `tendsto_definiteWeightedIntegral_div_rpow` for any
   fixed $\eta > 0$, together with cutoff-shift invariance
   `definiteWeightedIntegral_cutoff_shift_eq` and the shifted-center limit
   `tendsto_definiteWeightedIntegral_shift_div_rpow` at $\nu \pm \tau$.
2. **Positive-definite representation asymptotic (`Theorem 1.3`)**:
   `tendsto_definiteRepCount_div_rpow` (for all $\tau > 0$), `definiteRepCount_asymptotic`
   (for $\tau \in (0, 1]$), the eventual lower bound `exists_definiteRepCount_ge_mul_rpow`, and
   the eventual solubility theorem `exists_definite_fracPoly_abs_lt`.

Note: fixing $\Delta \in (0, \tau / 2]$ independently of $\nu$ in the trapezoid sandwich before
taking $\nu \to \infty$ (and then sending $\Delta \downarrow 0$) avoids the $P^{-1/100}$
$\nu$-dependent $\Delta$ choice in the displayed error term of `main.tex:1442`.

## Main declarations

- `Papers.arxiv_2107_14536.definiteWeightedIntegral_cutoff_shift_eq`
- `Papers.arxiv_2107_14536.tendsto_definiteWeightedIntegral_div_rpow`
- `Papers.arxiv_2107_14536.tendsto_definiteWeightedIntegral_shift_div_rpow`
- `Papers.arxiv_2107_14536.tendsto_definiteRepCount_div_rpow`
- `Papers.arxiv_2107_14536.definiteRepCount_asymptotic`
- `Papers.arxiv_2107_14536.exists_definiteRepCount_ge_mul_rpow`
- `Papers.arxiv_2107_14536.exists_definite_fracPoly_abs_lt`

## Source correspondence

- `main.tex` (`\label{thm2.1.3}`, `\label{eq2.8.5}`, Section 8
  proof of Theorem 1.3).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2107_14536

open MeasureTheory Set Filter
open scoped BigOperators Topology

/-! ### Private helpers -/

private lemma two_mul_lt_of_supercritical_succ {θ : ℝ} {s : ℕ}
    (hs : (⌊2 * θ⌋₊ + 1) * (⌊2 * θ⌋₊ + 2) + 1 ≤ s) : 2 * θ < (s : ℝ) := by
  have h1 : ⌊2 * θ⌋₊ + 1 ≤ s := by
    have hmul : ⌊2 * θ⌋₊ + 1 ≤ (⌊2 * θ⌋₊ + 1) * (⌊2 * θ⌋₊ + 2) :=
      Nat.le_mul_of_pos_right _ (by omega)
    omega
  have h2 : (⌊2 * θ⌋₊ + 1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast h1
  linarith [Nat.lt_floor_add_one (2 * θ)]

private lemma two_le_cutoffConst {s : ℕ} (θ : ℝ) {lam : Fin s → ℝ} (hlam : ∀ i, 0 < lam i) :
    2 ≤ 2 * ((∑ i : Fin s, (lam i) ^ (-(1 / θ))) + 1) := by
  have hsum : 0 ≤ ∑ i : Fin s, (lam i) ^ (-(1 / θ)) :=
    Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (hlam i).le _
  linarith

private lemma tendsto_definiteCutoffP_atTop {s : ℕ} {θ : ℝ} (hθ : 0 < θ) {lam : Fin s → ℝ}
    (hlam : ∀ i, 0 < lam i) :
    Tendsto (fun ν : ℝ ↦ definiteCutoffP θ lam ν) atTop atTop := by
  rw [Filter.tendsto_atTop]
  intro b
  set B : ℝ := max b 1
  have hB1 : 1 ≤ B := le_max_right b 1
  have hB0 : 0 < B := zero_lt_one.trans_le hB1
  have h2le : 2 ≤ 2 * ((∑ i : Fin s, (lam i) ^ (-(1 / θ))) + 1) := two_le_cutoffConst θ hlam
  refine Filter.eventually_atTop.mpr ⟨B ^ θ, fun ν hν ↦ ?_⟩
  have hBθ1 : 1 ≤ B ^ θ := Real.one_le_rpow hB1 hθ.le
  have hν_pos : 0 < ν := zero_lt_one.trans_le (hBθ1.trans hν)
  have hB_le : B ≤ ν ^ (1 / θ) := by
    have hr := Real.rpow_le_rpow (by positivity) hν (one_div_nonneg.mpr hθ.le)
    rwa [← Real.rpow_mul hB0.le, mul_one_div_cancel hθ.ne', Real.rpow_one] at hr
  rw [definiteCutoffP_def]
  calc b ≤ B := le_max_left b 1
    _ = 1 * B := (one_mul B).symm
    _ ≤ (2 * ((∑ i : Fin s, (lam i) ^ (-(1 / θ))) + 1)) * ν ^ (1 / θ) :=
        mul_le_mul (by linarith) hB_le hB0.le (by positivity)

private lemma mem_box_of_fracPoly_le {s : ℕ} {θ : ℝ} (hθ : 1 ≤ θ) {lam : Fin s → ℝ}
    (hlam : ∀ i, 0 < lam i) {M : ℝ} (hM : 0 < M) {x : Fin s → ℕ}
    (hx1 : ∀ i, 1 ≤ x i) (hsum : fracPoly θ lam x ≤ 2 * M) :
    x ∈ Fintype.piFinset (fun _ : Fin s ↦ Finset.Icc 1 ⌊definiteCutoffP θ lam M⌋₊) := by
  have hθ_pos : 0 < θ := zero_lt_one.trans_le hθ
  rw [Fintype.mem_piFinset]
  intro i
  rw [Finset.mem_Icc]
  refine ⟨hx1 i, ?_⟩
  have h1_le : (1 : ℝ) ≤ (x i : ℝ) := by exact_mod_cast hx1 i
  have hterm_le : lam i * (x i : ℝ) ^ θ ≤ fracPoly θ lam x := by
    rw [fracPoly_def]
    exact Finset.single_le_sum
      (fun j _ ↦ mul_nonneg (hlam j).le (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      (Finset.mem_univ i)
  have hpow_le : (x i : ℝ) ^ θ ≤ 2 * M / lam i :=
    (le_div_iff₀' (hlam i)).mpr (hterm_le.trans hsum)
  have hx_le : (x i : ℝ) ≤ (2 * M / lam i) ^ (1 / θ) := by
    have h1 : ((x i : ℝ) ^ θ) ^ (1 / θ) ≤ (2 * M / lam i) ^ (1 / θ) :=
      Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _) hpow_le (by positivity)
    rwa [← Real.rpow_mul (Nat.cast_nonneg _), mul_one_div_cancel hθ_pos.ne', Real.rpow_one] at h1
  have hli : 0 ≤ (lam i)⁻¹ := inv_nonneg.mpr (hlam i).le
  have hsplit : (2 * M / lam i) ^ (1 / θ) =
      (2 : ℝ) ^ (1 / θ) * (lam i) ^ (-(1 / θ)) * M ^ (1 / θ) := by
    rw [div_eq_mul_inv, mul_assoc, Real.mul_rpow (by norm_num) (mul_nonneg hM.le hli),
      Real.mul_rpow hM.le hli, Real.inv_rpow (hlam i).le, ← Real.rpow_neg (hlam i).le]
    ring
  have h2_le : (2 : ℝ) ^ (1 / θ) ≤ 2 := by
    calc (2 : ℝ) ^ (1 / θ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) ((div_le_one hθ_pos).mpr hθ)
      _ = 2 := Real.rpow_one 2
  have hlam_nn : 0 ≤ (lam i) ^ (-(1 / θ)) := Real.rpow_nonneg (hlam i).le _
  have hlam_le : (lam i) ^ (-(1 / θ)) ≤ (∑ j : Fin s, (lam j) ^ (-(1 / θ))) + 1 :=
    (Finset.single_le_sum (fun j _ ↦ Real.rpow_nonneg (hlam j).le _)
      (Finset.mem_univ i)).trans (le_add_of_nonneg_right zero_le_one)
  have hxP : (x i : ℝ) ≤ definiteCutoffP θ lam M := by
    calc (x i : ℝ) ≤ (2 : ℝ) ^ (1 / θ) * (lam i) ^ (-(1 / θ)) * M ^ (1 / θ) :=
          hx_le.trans_eq hsplit
      _ ≤ 2 * ((∑ j : Fin s, (lam j) ^ (-(1 / θ))) + 1) * M ^ (1 / θ) := by gcongr
      _ = definiteCutoffP θ lam M := (definiteCutoffP_def θ lam M).symm
  exact (Finset.mem_Icc.mp (mem_Icc_one_floor_iff.mpr ⟨h1_le, hxP⟩)).2

private lemma sum_eq_of_support_subset {α : Type*} (B₁ B₂ : Finset α)
    (g : α → ℝ) (h1 : ∀ x ∈ B₁, g x ≠ 0 → x ∈ B₂) (h2 : ∀ x ∈ B₂, g x ≠ 0 → x ∈ B₁) :
    ∑ x ∈ B₁, g x = ∑ x ∈ B₂, g x := by
  classical
  have heq1 : ∑ x ∈ B₁, g x = ∑ x ∈ B₁ ∩ B₂, g x := by
    rw [← Finset.sum_subset Finset.inter_subset_left]
    intro x hx hnot
    by_contra hg
    exact hnot (Finset.mem_inter.mpr ⟨hx, h1 x hx hg⟩)
  have heq2 : ∑ x ∈ B₂, g x = ∑ x ∈ B₁ ∩ B₂, g x := by
    rw [← Finset.sum_subset Finset.inter_subset_right]
    intro x hx hnot
    by_contra hg
    exact hnot (Finset.mem_inter.mpr ⟨h2 x hx hg, hx⟩)
  exact heq1.trans heq2.symm

private lemma tendsto_rpow_add_div_rpow_one (c r : ℝ) :
    Tendsto (fun ν : ℝ ↦ (ν + c) ^ r / ν ^ r) atTop (𝓝 1) := by
  have h1 : Tendsto (fun ν : ℝ ↦ 1 + c * ν⁻¹) atTop (𝓝 1) := by
    simpa only [mul_zero, add_zero] using
      tendsto_const_nhds.add (tendsto_inv_atTop_zero.const_mul c)
  have hcont : ContinuousAt (fun x : ℝ ↦ x ^ r) 1 :=
    Real.continuousAt_rpow_const 1 r (Or.inl one_ne_zero)
  have hpow : Tendsto (fun ν : ℝ ↦ (1 + c * ν⁻¹) ^ r) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Real.one_rpow] using hcont.tendsto.comp h1
  refine hpow.congr' ?_
  filter_upwards [eventually_ge_atTop (max (|c| + 1) 1)] with ν hν
  have hν1 : 1 ≤ ν := (le_max_right _ _).trans hν
  have hν_pos : 0 < ν := zero_lt_one.trans_le hν1
  have hc_le : |c| + 1 ≤ ν := (le_max_left _ _).trans hν
  have hνc_nn : 0 ≤ ν + c := by linarith [neg_abs_le c]
  rw [← Real.div_rpow hνc_nn hν_pos.le, add_div, div_self hν_pos.ne', div_eq_mul_inv]

/-! ### Cutoff-shift invariance and weighted Fejér integral asymptotics -/

/-- Invariance of `definiteWeightedIntegral` under replacing the cutoff `definiteCutoffP θ lam ν`
by `definiteCutoffP θ lam ν'` whenever $\nu' + \Delta \le 2 \min(\nu, \nu')$. -/
theorem definiteWeightedIntegral_cutoff_shift_eq {s : ℕ} {θ : ℝ} (hθ : 1 ≤ θ)
    {lam : Fin s → ℝ} (hlam : ∀ i, 0 < lam i) {Δ ν ν' : ℝ} (hΔ : 0 < Δ)
    (hν : 0 < ν) (hν' : 0 < ν') (h1 : ν' + Δ ≤ 2 * ν) (h2 : ν' + Δ ≤ 2 * ν') :
    definiteWeightedIntegral θ lam (definiteCutoffP θ lam ν) Δ ν' =
      definiteWeightedIntegral θ lam (definiteCutoffP θ lam ν') Δ ν' := by
  rw [definiteWeightedIntegral_eq_sum θ lam _ hΔ ν',
    definiteWeightedIntegral_eq_sum θ lam _ hΔ ν']
  have hmem : ∀ {M : ℝ}, 0 < M → ν' + Δ ≤ 2 * M →
      ∀ x ∈ Fintype.piFinset (fun _ : Fin s ↦ Finset.Icc 1 ⌊definiteCutoffP θ lam ν⌋₊) ∪
        Fintype.piFinset (fun _ : Fin s ↦ Finset.Icc 1 ⌊definiteCutoffP θ lam ν'⌋₊),
      tentKernel ((fracPoly θ lam x - ν') / Δ) ≠ 0 →
      x ∈ Fintype.piFinset (fun _ : Fin s ↦ Finset.Icc 1 ⌊definiteCutoffP θ lam M⌋₊) := by
    intro M hM hM_bd x hx hne
    have hx1 : ∀ i, 1 ≤ x i := by
      rcases Finset.mem_union.mp hx with hx | hx <;>
        exact fun i ↦ (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hx i)).1
    have habs_lt : |(fracPoly θ lam x - ν') / Δ| < 1 := by
      by_contra hge
      exact hne (tentKernel_eq_zero_of_one_le_abs (not_lt.mp hge))
    have hlt_one : (fracPoly θ lam x - ν') / Δ < 1 := (abs_lt.mp habs_lt).2
    have hsub_lt : fracPoly θ lam x - ν' < Δ := (div_lt_one hΔ).mp hlt_one
    exact mem_box_of_fracPoly_le hθ hlam hM hx1 (by linarith)
  exact sum_eq_of_support_subset _ _ _
    (fun x hx hne ↦ hmem hν' h2 x (Finset.mem_union_left _ hx) hne)
    (fun x hx hne ↦ hmem hν h1 x (Finset.mem_union_right _ hx) hne)

/-- Fixed-$\eta$ asymptotic limit of the weighted Fejér integral $\rho_s^\star(\eta, \nu)$ as
$\nu \to \infty$: for non-integral $\theta > 2$,
$s \ge (\lfloor 2\theta \rfloor + 1)(\lfloor 2\theta \rfloor + 2) + 1$, $\lambda_i > 0$, and
$\eta > 0$,
$\rho_s^\star(\eta, \nu) / \nu^{s/\theta - 1} \to
(\lambda_1 \cdots \lambda_s)^{-1/\theta} \frac{\Gamma(1 + 1/\theta)^s}{\Gamma(s/\theta)} \eta$. -/
theorem tendsto_definiteWeightedIntegral_div_rpow {s : ℕ} {θ : ℝ} (hθ : 2 < θ)
    (hθ_nint : ∀ n : ℤ, θ ≠ (n : ℝ)) (hs : (⌊2 * θ⌋₊ + 1) * (⌊2 * θ⌋₊ + 2) + 1 ≤ s)
    {lam : Fin s → ℝ} (hlam : ∀ i, 0 < lam i) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun ν : ℝ ↦
        definiteWeightedIntegral θ lam (definiteCutoffP θ lam ν) η ν /
          ν ^ ((s : ℝ) / θ - 1))
      atTop
      (𝓝 ((∏ i : Fin s, lam i) ^ (-(1 / θ)) *
        (Real.Gamma (1 + 1 / θ) ^ s / Real.Gamma ((s : ℝ) / θ)) * η)) := by
  have hθ0 : 0 < θ := zero_lt_two.trans hθ
  have hθ1 : 1 ≤ θ := by linarith
  have hs_gt : 2 * θ < (s : ℝ) := two_mul_lt_of_supercritical_succ hs
  have hs_triv : (⌊2 * θ⌋₊ + 1) * (⌊2 * θ⌋₊ + 2) ≤ s := Nat.le_of_succ_le hs
  have hlam_ne : ∀ i, lam i ≠ 0 := fun i ↦ (hlam i).ne'
  set K_lam : ℝ := 2 * ((∑ i : Fin s, (lam i) ^ (-(1 / θ))) + 1)
  have hK_lam_pos : 0 < K_lam := lt_of_lt_of_le zero_lt_two (two_le_cutoffConst θ hlam)
  set M : ℝ := (∏ i : Fin s, lam i) ^ (-(1 / θ)) *
    (Real.Gamma (1 + 1 / θ) ^ s / Real.Gamma ((s : ℝ) / θ)) * η
  have hP_tend : Tendsto (fun ν : ℝ ↦ definiteCutoffP θ lam ν) atTop atTop :=
    tendsto_definiteCutoffP_atTop hθ0 hlam
  have hpow_rel : ∀ {ν δ : ℝ}, 0 < ν →
      (definiteCutoffP θ lam ν) ^ ((s : ℝ) - θ - δ) / ν ^ ((s : ℝ) / θ - 1) =
        K_lam ^ ((s : ℝ) - θ - δ) * ν ^ (-(δ / θ)) := by
    intro ν δ hν
    rw [definiteCutoffP_def, Real.mul_rpow hK_lam_pos.le (Real.rpow_nonneg hν.le _),
      ← Real.rpow_mul hν.le, mul_div_assoc, ← Real.rpow_sub hν]
    congr 2
    field_simp [hθ0.ne']
    ring
  have h_maj : Tendsto (fun ν : ℝ ↦
      (∫ α in majorArc θ (definiteCutoffP θ lam ν),
        (∏ i : Fin s, fracExpSum θ (definiteCutoffP θ lam ν) (lam i * α)) *
          CircleMethod.stdExp (-α * ν) * (scaledFejerKernel η α : ℂ)).re /
        ν ^ ((s : ℝ) / θ - 1)) atTop (𝓝 M) := by
    have hmaj_c := (Complex.continuous_re.continuousAt.tendsto.comp
      (tendsto_definiteMajorIntegral_div_rpow hθ hs_gt hlam hη))
    simp only [Function.comp_def, Complex.ofReal_re] at hmaj_c
    refine hmaj_c.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with ν hν
    have hdiv_re : ∀ (z : ℂ) (r : ℝ), (z / (r : ℂ)).re = z.re / r := fun z r ↦ by
      rw [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im]
      ring
    exact hdiv_re _ _
  obtain ⟨δ_m, C_m, hδ_m, _, hbd_m⟩ :=
    norm_setIntegral_minorArcs_fejer_le hθ hθ_nint hs hlam_ne hη
  have h_min : Tendsto (fun ν : ℝ ↦
      (∫ α in minorArcs θ (definiteCutoffP θ lam ν),
        (∏ i : Fin s, fracExpSum θ (definiteCutoffP θ lam ν) (lam i * α)) *
          CircleMethod.stdExp (-α * ν) * (scaledFejerKernel η α : ℂ)).re /
        ν ^ ((s : ℝ) / θ - 1)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    have hlim_m : Tendsto (fun ν : ℝ ↦
        (C_m * K_lam ^ ((s : ℝ) - θ - δ_m)) * ν ^ (-(δ_m / θ))) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop (div_pos hδ_m hθ0)).const_mul
        (C_m * K_lam ^ ((s : ℝ) - θ - δ_m))
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_ hlim_m
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      hP_tend.eventually (eventually_ge_atTop (1 : ℝ))] with ν hν hP1
    have hpow_pos : 0 < ν ^ ((s : ℝ) / θ - 1) := Real.rpow_pos_of_pos hν _
    let F : ℝ → ℂ := fun α ↦ (∏ i : Fin s, fracExpSum θ (definiteCutoffP θ lam ν) (lam i * α)) *
      CircleMethod.stdExp (-α * ν) * (scaledFejerKernel η α : ℂ)
    simp only [Function.comp_apply]
    rw [abs_div, abs_of_pos hpow_pos]
    calc |(∫ α in minorArcs θ (definiteCutoffP θ lam ν), F α).re| / ν ^ ((s : ℝ) / θ - 1)
        ≤ ‖∫ α in minorArcs θ (definiteCutoffP θ lam ν), F α‖ / ν ^ ((s : ℝ) / θ - 1) :=
          div_le_div_of_nonneg_right (Complex.abs_re_le_norm _) hpow_pos.le
      _ ≤ (∫ α in minorArcs θ (definiteCutoffP θ lam ν), ‖F α‖) / ν ^ ((s : ℝ) / θ - 1) :=
          div_le_div_of_nonneg_right (norm_integral_le_integral_norm _) hpow_pos.le
      _ ≤ (C_m * (definiteCutoffP θ lam ν) ^ ((s : ℝ) - θ - δ_m)) / ν ^ ((s : ℝ) / θ - 1) :=
          div_le_div_of_nonneg_right (hbd_m ν hP1) hpow_pos.le
      _ = (C_m * K_lam ^ ((s : ℝ) - θ - δ_m)) * ν ^ (-(δ_m / θ)) := by
          rw [mul_div_assoc, hpow_rel hν, mul_assoc]
  obtain ⟨δ_t, C_t, P₀, hδ_t, _, hP₀, hbd_t⟩ :=
    norm_setIntegral_trivialArcs_fejer_le hθ hθ_nint hs_triv hlam_ne hη
  have h_triv : Tendsto (fun ν : ℝ ↦
      (∫ α in trivialArcs θ (definiteCutoffP θ lam ν),
        (∏ i : Fin s, fracExpSum θ (definiteCutoffP θ lam ν) (lam i * α)) *
          CircleMethod.stdExp (-α * ν) * (scaledFejerKernel η α : ℂ)).re /
        ν ^ ((s : ℝ) / θ - 1)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    have hlim_t : Tendsto (fun ν : ℝ ↦
        (C_t * K_lam ^ ((s : ℝ) - θ - δ_t)) * ν ^ (-(δ_t / θ))) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop (div_pos hδ_t hθ0)).const_mul
        (C_t * K_lam ^ ((s : ℝ) - θ - δ_t))
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_ hlim_t
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      hP_tend.eventually (eventually_ge_atTop P₀)] with ν hν hPP₀
    have hpow_pos : 0 < ν ^ ((s : ℝ) / θ - 1) := Real.rpow_pos_of_pos hν _
    let F : ℝ → ℂ := fun α ↦ (∏ i : Fin s, fracExpSum θ (definiteCutoffP θ lam ν) (lam i * α)) *
      CircleMethod.stdExp (-α * ν) * (scaledFejerKernel η α : ℂ)
    simp only [Function.comp_apply]
    rw [abs_div, abs_of_pos hpow_pos]
    calc |(∫ α in trivialArcs θ (definiteCutoffP θ lam ν), F α).re| / ν ^ ((s : ℝ) / θ - 1)
        ≤ ‖∫ α in trivialArcs θ (definiteCutoffP θ lam ν), F α‖ / ν ^ ((s : ℝ) / θ - 1) :=
          div_le_div_of_nonneg_right (Complex.abs_re_le_norm _) hpow_pos.le
      _ ≤ (∫ α in trivialArcs θ (definiteCutoffP θ lam ν), ‖F α‖) / ν ^ ((s : ℝ) / θ - 1) :=
          div_le_div_of_nonneg_right (norm_integral_le_integral_norm _) hpow_pos.le
      _ ≤ (C_t * (definiteCutoffP θ lam ν) ^ ((s : ℝ) - θ - δ_t)) / ν ^ ((s : ℝ) / θ - 1) :=
          div_le_div_of_nonneg_right (hbd_t ν hPP₀) hpow_pos.le
      _ = (C_t * K_lam ^ ((s : ℝ) - θ - δ_t)) * ν ^ (-(δ_t / θ)) := by
          rw [mul_div_assoc, hpow_rel hν, mul_assoc]
  have hsum_tend : Tendsto (fun ν : ℝ ↦
      (∫ α in majorArc θ (definiteCutoffP θ lam ν),
        (∏ i : Fin s, fracExpSum θ (definiteCutoffP θ lam ν) (lam i * α)) *
          CircleMethod.stdExp (-α * ν) * (scaledFejerKernel η α : ℂ)).re /
        ν ^ ((s : ℝ) / θ - 1) +
      (∫ α in minorArcs θ (definiteCutoffP θ lam ν),
        (∏ i : Fin s, fracExpSum θ (definiteCutoffP θ lam ν) (lam i * α)) *
          CircleMethod.stdExp (-α * ν) * (scaledFejerKernel η α : ℂ)).re /
        ν ^ ((s : ℝ) / θ - 1) +
      (∫ α in trivialArcs θ (definiteCutoffP θ lam ν),
        (∏ i : Fin s, fracExpSum θ (definiteCutoffP θ lam ν) (lam i * α)) *
          CircleMethod.stdExp (-α * ν) * (scaledFejerKernel η α : ℂ)).re /
        ν ^ ((s : ℝ) / θ - 1)) atTop (𝓝 M) := by
    simpa only [add_zero] using (h_maj.add h_min).add h_triv
  refine hsum_tend.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    hP_tend.eventually (eventually_ge_atTop (1 : ℝ))] with ν hν hP1
  have hP0 : 0 ≤ definiteCutoffP θ lam ν := zero_le_one.trans hP1
  have hint := integrable_prod_fracExpSum_mul_scaledFejerKernel θ lam ν hη hP0
  rw [definiteWeightedIntegral_def,
    integral_eq_add_majorArc_minorArcs_trivialArcs hθ1 hP1 hint,
    Complex.add_re, Complex.add_re, add_div, add_div]

/-- Shifted-center weighted Fejér integral asymptotic: for $|c| \le \tau$ and
$0 < \Delta \le \tau$, $\rho_s^\star(\Delta, \nu + c) / \nu^{s/\theta - 1} \to
(\lambda_1 \cdots \lambda_s)^{-1/\theta} \frac{\Gamma(1 + 1/\theta)^s}{\Gamma(s/\theta)} \Delta$
as $\nu \to \infty$ (where $\rho_s^\star$ uses the unshifted cutoff $P(\nu)$). -/
theorem tendsto_definiteWeightedIntegral_shift_div_rpow {s : ℕ} {θ : ℝ} (hθ : 2 < θ)
    (hθ_nint : ∀ n : ℤ, θ ≠ (n : ℝ)) (hs : (⌊2 * θ⌋₊ + 1) * (⌊2 * θ⌋₊ + 2) + 1 ≤ s)
    {lam : Fin s → ℝ} (hlam : ∀ i, 0 < lam i) {τ Δ c : ℝ} (hτ : 0 < τ) (hΔ : 0 < Δ)
    (hΔτ : Δ ≤ τ) (hc : |c| ≤ τ) :
    Tendsto (fun ν : ℝ ↦
        definiteWeightedIntegral θ lam (definiteCutoffP θ lam ν) Δ (ν + c) /
          ν ^ ((s : ℝ) / θ - 1))
      atTop
      (𝓝 ((∏ i : Fin s, lam i) ^ (-(1 / θ)) *
        (Real.Gamma (1 + 1 / θ) ^ s / Real.Gamma ((s : ℝ) / θ)) * Δ)) := by
  have hθ1 : 1 ≤ θ := by linarith
  set r : ℝ := (s : ℝ) / θ - 1
  set L : ℝ := (∏ i : Fin s, lam i) ^ (-(1 / θ)) *
    (Real.Gamma (1 + 1 / θ) ^ s / Real.Gamma ((s : ℝ) / θ)) * Δ
  have hbase := tendsto_definiteWeightedIntegral_div_rpow hθ hθ_nint hs hlam hΔ
  have hcomp : Tendsto (fun ν : ℝ ↦
      definiteWeightedIntegral θ lam (definiteCutoffP θ lam (ν + c)) Δ (ν + c) /
        (ν + c) ^ r) atTop (𝓝 L) :=
    hbase.comp (tendsto_atTop_add_const_right atTop c tendsto_id)
  have hratio := tendsto_rpow_add_div_rpow_one c r
  have hmul : Tendsto (fun ν : ℝ ↦
      (definiteWeightedIntegral θ lam (definiteCutoffP θ lam (ν + c)) Δ (ν + c) /
        (ν + c) ^ r) * ((ν + c) ^ r / ν ^ r)) atTop (𝓝 L) := by
    simpa only [mul_one] using hcomp.mul hratio
  refine hmul.congr' ?_
  filter_upwards [eventually_ge_atTop (3 * τ)] with ν hν
  have hν_pos : 0 < ν := by linarith
  have hc_bounds : -τ ≤ c ∧ c ≤ τ := abs_le.mp hc
  have hνc_pos : 0 < ν + c := by linarith
  have h1 : (ν + c) + Δ ≤ 2 * ν := by linarith
  have h2 : (ν + c) + Δ ≤ 2 * (ν + c) := by linarith
  have hshift := definiteWeightedIntegral_cutoff_shift_eq hθ1 hlam hΔ hν_pos hνc_pos h1 h2
  have hpow_ne : (ν + c) ^ r ≠ 0 := (Real.rpow_pos_of_pos hνc_pos r).ne'
  rw [hshift, div_mul_div_cancel₀ hpow_ne]

/-! ### Positive-definite representation asymptotic (Theorem 1.3) -/

/-- Unconditional asymptotic limit for the positive-definite representation count
$\rho_s(\tau, \nu; \boldsymbol{\lambda})$ for any fixed $\tau > 0$:
$\rho_s(\tau, \nu; \boldsymbol{\lambda}) / \nu^{s/\theta - 1} \to
2 (\lambda_1 \cdots \lambda_s)^{-1/\theta} \frac{\Gamma(1 + 1/\theta)^s}{\Gamma(s/\theta)} \tau$
as $\nu \to \infty$. -/
theorem tendsto_definiteRepCount_div_rpow {s : ℕ} {θ : ℝ} (hθ : 2 < θ)
    (hθ_nint : ∀ n : ℤ, θ ≠ (n : ℝ)) (hs : (⌊2 * θ⌋₊ + 1) * (⌊2 * θ⌋₊ + 2) + 1 ≤ s)
    {lam : Fin s → ℝ} (hlam : ∀ i, 0 < lam i) {τ : ℝ} (hτ : 0 < τ) :
    Tendsto (fun ν : ℝ ↦ (definiteRepCount θ lam τ ν : ℝ) / ν ^ ((s : ℝ) / θ - 1))
      atTop
      (𝓝 (2 * (∏ i : Fin s, lam i) ^ (-(1 / θ)) *
        (Real.Gamma (1 + 1 / θ) ^ s / Real.Gamma ((s : ℝ) / θ)) * τ)) := by
  have hθ0 : 0 < θ := zero_lt_two.trans hθ
  have hθ1 : 1 ≤ θ := by linarith
  have hs_gt : 2 * θ < (s : ℝ) := two_mul_lt_of_supercritical_succ hs
  set r : ℝ := (s : ℝ) / θ - 1
  set K₀ : ℝ := (∏ i : Fin s, lam i) ^ (-(1 / θ)) *
    (Real.Gamma (1 + 1 / θ) ^ s / Real.Gamma ((s : ℝ) / θ))
  have hK₀_pos : 0 < K₀ := by
    have hprod : 0 < ∏ i : Fin s, lam i := Finset.prod_pos fun i _ ↦ hlam i
    have hsθ : 0 < (s : ℝ) / θ := div_pos (by linarith) hθ0
    exact mul_pos (Real.rpow_pos_of_pos hprod _)
      (div_pos (pow_pos (Real.Gamma_pos_of_pos (by positivity)) s) (Real.Gamma_pos_of_pos hsθ))
  have hlim_eq : 2 * (∏ i : Fin s, lam i) ^ (-(1 / θ)) *
      (Real.Gamma (1 + 1 / θ) ^ s / Real.Gamma ((s : ℝ) / θ)) * τ = 2 * K₀ * τ := by
    dsimp [K₀]; ring
  rw [hlim_eq, Metric.tendsto_atTop]
  intro ε hε
  set Δ : ℝ := min (τ / 2) (ε / (8 * K₀))
  have hΔ_pos : 0 < Δ := lt_min (half_pos hτ) (div_pos hε (by positivity))
  have hΔ_le_τ : Δ ≤ τ := (min_le_left _ _).trans (half_le_self hτ.le)
  have hKΔ : K₀ * Δ ≤ ε / 8 := by
    calc K₀ * Δ ≤ K₀ * (ε / (8 * K₀)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hK₀_pos.le
      _ = ε / 8 := by field_simp [hK₀_pos.ne']
  have hf1 : Tendsto (fun ν : ℝ ↦
      definiteWeightedIntegral θ lam (definiteCutoffP θ lam ν) (τ + Δ) ν / ν ^ r)
      atTop (𝓝 (K₀ * (τ + Δ))) :=
    tendsto_definiteWeightedIntegral_div_rpow hθ hθ_nint hs hlam (add_pos hτ hΔ_pos)
  have hf2 : Tendsto (fun ν : ℝ ↦
      definiteWeightedIntegral θ lam (definiteCutoffP θ lam ν) τ ν / ν ^ r)
      atTop (𝓝 (K₀ * τ)) :=
    tendsto_definiteWeightedIntegral_div_rpow hθ hθ_nint hs hlam hτ
  have hf3 : Tendsto (fun ν : ℝ ↦
      definiteWeightedIntegral θ lam (definiteCutoffP θ lam ν) Δ (ν + τ) / ν ^ r)
      atTop (𝓝 (K₀ * Δ)) :=
    tendsto_definiteWeightedIntegral_shift_div_rpow hθ hθ_nint hs hlam hτ hΔ_pos
      hΔ_le_τ (c := τ) (by rw [abs_of_pos hτ])
  have hf4_raw : Tendsto (fun ν : ℝ ↦
      definiteWeightedIntegral θ lam (definiteCutoffP θ lam ν) Δ (ν + (-τ)) / ν ^ r)
      atTop (𝓝 (K₀ * Δ)) :=
    tendsto_definiteWeightedIntegral_shift_div_rpow hθ hθ_nint hs hlam hτ hΔ_pos
      hΔ_le_τ (c := -τ) (by rw [abs_neg, abs_of_pos hτ])
  have hf4 : Tendsto (fun ν : ℝ ↦
      definiteWeightedIntegral θ lam (definiteCutoffP θ lam ν) Δ (ν - τ) / ν ^ r)
      atTop (𝓝 (K₀ * Δ)) :=
    hf4_raw.congr (fun ν ↦ by rw [sub_eq_add_neg])
  let U : ℝ → ℝ := fun ν ↦
    (1 + τ / Δ) * (definiteWeightedIntegral θ lam (definiteCutoffP θ lam ν) (τ + Δ) ν / ν ^ r) -
      (τ / Δ) * (definiteWeightedIntegral θ lam (definiteCutoffP θ lam ν) τ ν / ν ^ r)
  let V : ℝ → ℝ := fun ν ↦
    U ν - (definiteWeightedIntegral θ lam (definiteCutoffP θ lam ν) Δ (ν + τ) / ν ^ r +
      definiteWeightedIntegral θ lam (definiteCutoffP θ lam ν) Δ (ν - τ) / ν ^ r)
  have hU_lim : (1 + τ / Δ) * (K₀ * (τ + Δ)) - (τ / Δ) * (K₀ * τ) = 2 * K₀ * τ + K₀ * Δ := by
    have hmul : (τ / Δ) * Δ = τ := div_mul_cancel₀ τ hΔ_pos.ne'
    calc (1 + τ / Δ) * (K₀ * (τ + Δ)) - (τ / Δ) * (K₀ * τ)
        = K₀ * (τ + Δ + (τ / Δ) * τ + (τ / Δ) * Δ - (τ / Δ) * τ) := by ring
      _ = K₀ * (τ + Δ + (τ / Δ) * τ + τ - (τ / Δ) * τ) := by rw [hmul]
      _ = 2 * K₀ * τ + K₀ * Δ := by ring
  have hV_lim : (2 * K₀ * τ + K₀ * Δ) - (K₀ * Δ + K₀ * Δ) = 2 * K₀ * τ - K₀ * Δ := by ring
  have hU_tend : Tendsto U atTop (𝓝 (2 * K₀ * τ + K₀ * Δ)) := by
    rw [← hU_lim]
    exact (hf1.const_mul (1 + τ / Δ)).sub (hf2.const_mul (τ / Δ))
  have hV_tend : Tendsto V atTop (𝓝 (2 * K₀ * τ - K₀ * Δ)) := by
    rw [← hV_lim]
    exact hU_tend.sub (hf3.add hf4)
  obtain ⟨N_U, hN_U⟩ := Metric.tendsto_atTop.mp hU_tend (ε / 2) (half_pos hε)
  obtain ⟨N_V, hN_V⟩ := Metric.tendsto_atTop.mp hV_tend (ε / 2) (half_pos hε)
  refine ⟨max (max τ 1) (max N_U N_V), fun ν hν ↦ ?_⟩
  have hτν : τ ≤ ν := (le_max_left τ 1).trans ((le_max_left _ _).trans hν)
  have hν_pos : 0 < ν := hτ.trans_le hτν
  have hνr_pos : 0 < ν ^ r := Real.rpow_pos_of_pos hν_pos r
  have hsand := inhomogBoxCount_trapezoid_sandwich θ lam (definiteCutoffP θ lam ν) ν hτ hΔ_pos
  have hrep : (definiteRepCount θ lam τ ν : ℝ) =
      (inhomogBoxCount θ lam ν τ (definiteCutoffP θ lam ν) : ℝ) := by
    exact_mod_cast definiteRepCount_eq_inhomogBoxCount hθ1 hlam hτ hτν
  have h_lo : V ν ≤ (definiteRepCount θ lam τ ν : ℝ) / ν ^ r := by
    rw [hrep]
    calc V ν = (((1 + τ / Δ) *
            definiteWeightedIntegral θ lam (definiteCutoffP θ lam ν) (τ + Δ) ν -
            (τ / Δ) * definiteWeightedIntegral θ lam (definiteCutoffP θ lam ν) τ ν) -
            (definiteWeightedIntegral θ lam (definiteCutoffP θ lam ν) Δ (ν + τ) +
              definiteWeightedIntegral θ lam (definiteCutoffP θ lam ν) Δ (ν - τ))) / ν ^ r := by
          dsimp [V, U]
          rw [sub_div, sub_div, add_div, mul_div_assoc, mul_div_assoc]
      _ ≤ (inhomogBoxCount θ lam ν τ (definiteCutoffP θ lam ν) : ℝ) / ν ^ r :=
          div_le_div_of_nonneg_right hsand.1 hνr_pos.le
  have h_hi : (definiteRepCount θ lam τ ν : ℝ) / ν ^ r ≤ U ν := by
    rw [hrep]
    calc (inhomogBoxCount θ lam ν τ (definiteCutoffP θ lam ν) : ℝ) / ν ^ r
        ≤ ((1 + τ / Δ) *
            definiteWeightedIntegral θ lam (definiteCutoffP θ lam ν) (τ + Δ) ν -
            (τ / Δ) * definiteWeightedIntegral θ lam (definiteCutoffP θ lam ν) τ ν) / ν ^ r :=
          div_le_div_of_nonneg_right hsand.2 hνr_pos.le
      _ = U ν := by
          dsimp [U]
          rw [sub_div, mul_div_assoc, mul_div_assoc]
  have hdU : |U ν - (2 * K₀ * τ + K₀ * Δ)| < ε / 2 := by
    simpa only [Real.dist_eq] using hN_U ν ((le_max_left _ _).trans ((le_max_right _ _).trans hν))
  have hdV : |V ν - (2 * K₀ * τ - K₀ * Δ)| < ε / 2 := by
    simpa only [Real.dist_eq] using
      hN_V ν ((le_max_right _ _).trans ((le_max_right _ _).trans hν))
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [(abs_lt.mp hdV).1], by linarith [(abs_lt.mp hdU).2]⟩

/-- **Theorem 1.3** (`\label{thm2.1.3}`): asymptotic formula for the positive-definite
representation count $\rho_s(\tau, \nu; \boldsymbol{\lambda})$ when $\theta > 2$ is
non-integral, $s \ge (\lfloor 2\theta \rfloor + 1)(\lfloor 2\theta \rfloor + 2) + 1$,
$\lambda_i > 0$, and $\tau \in (0, 1]$. -/
theorem definiteRepCount_asymptotic {s : ℕ} {θ : ℝ} (hθ : 2 < θ)
    (hθ_nint : ∀ n : ℤ, θ ≠ (n : ℝ)) (hs : (⌊2 * θ⌋₊ + 1) * (⌊2 * θ⌋₊ + 2) + 1 ≤ s)
    {lam : Fin s → ℝ} (hlam : ∀ i, 0 < lam i) {τ : ℝ} (hτ : τ ∈ Set.Ioc 0 1) :
    0 < 2 * (∏ i : Fin s, lam i) ^ (-(1 / θ)) *
        (Real.Gamma (1 + 1 / θ) ^ s / Real.Gamma ((s : ℝ) / θ)) * τ ∧
      Tendsto (fun ν : ℝ ↦ (definiteRepCount θ lam τ ν : ℝ) / ν ^ ((s : ℝ) / θ - 1))
        atTop
        (𝓝 (2 * (∏ i : Fin s, lam i) ^ (-(1 / θ)) *
          (Real.Gamma (1 + 1 / θ) ^ s / Real.Gamma ((s : ℝ) / θ)) * τ)) := by
  have hθ0 : 0 < θ := zero_lt_two.trans hθ
  have hs_gt : 2 * θ < (s : ℝ) := two_mul_lt_of_supercritical_succ hs
  have hprod : 0 < ∏ i : Fin s, lam i := Finset.prod_pos fun i _ ↦ hlam i
  have hsθ : 0 < (s : ℝ) / θ := div_pos (by linarith) hθ0
  have hpos : 0 < 2 * (∏ i : Fin s, lam i) ^ (-(1 / θ)) *
      (Real.Gamma (1 + 1 / θ) ^ s / Real.Gamma ((s : ℝ) / θ)) * τ :=
    mul_pos (mul_pos (mul_pos two_pos (Real.rpow_pos_of_pos hprod _))
      (div_pos (pow_pos (Real.Gamma_pos_of_pos (by positivity)) s) (Real.Gamma_pos_of_pos hsθ)))
      hτ.1
  exact ⟨hpos, tendsto_definiteRepCount_div_rpow hθ hθ_nint hs hlam hτ.1⟩

/-- Eventual lower bound $\rho_s(\tau, \nu; \boldsymbol{\lambda}) \ge
(\lambda_1 \cdots \lambda_s)^{-1/\theta} \frac{\Gamma(1 + 1/\theta)^s}{\Gamma(s/\theta)}
\tau \nu^{s/\theta - 1}$ for all sufficiently large $\nu$ under the hypotheses of
**Theorem 1.3** (`\label{thm2.1.3}`). -/
theorem exists_definiteRepCount_ge_mul_rpow {s : ℕ} {θ : ℝ} (hθ : 2 < θ)
    (hθ_nint : ∀ n : ℤ, θ ≠ (n : ℝ)) (hs : (⌊2 * θ⌋₊ + 1) * (⌊2 * θ⌋₊ + 2) + 1 ≤ s)
    {lam : Fin s → ℝ} (hlam : ∀ i, 0 < lam i) {τ : ℝ} (hτ : 0 < τ) :
    ∃ ν₀ : ℝ, 1 ≤ ν₀ ∧ ∀ {ν : ℝ}, ν₀ ≤ ν →
      (∏ i : Fin s, lam i) ^ (-(1 / θ)) *
        (Real.Gamma (1 + 1 / θ) ^ s / Real.Gamma ((s : ℝ) / θ)) * τ *
        ν ^ ((s : ℝ) / θ - 1) ≤ (definiteRepCount θ lam τ ν : ℝ) := by
  have hθ0 : 0 < θ := zero_lt_two.trans hθ
  have hs_gt : 2 * θ < (s : ℝ) := two_mul_lt_of_supercritical_succ hs
  set K₀ : ℝ := (∏ i : Fin s, lam i) ^ (-(1 / θ)) *
    (Real.Gamma (1 + 1 / θ) ^ s / Real.Gamma ((s : ℝ) / θ))
  have hK₀_pos : 0 < K₀ := by
    have hprod : 0 < ∏ i : Fin s, lam i := Finset.prod_pos fun i _ ↦ hlam i
    have hsθ : 0 < (s : ℝ) / θ := div_pos (by linarith) hθ0
    exact mul_pos (Real.rpow_pos_of_pos hprod _)
      (div_pos (pow_pos (Real.Gamma_pos_of_pos (by positivity)) s) (Real.Gamma_pos_of_pos hsθ))
  have htend := tendsto_definiteRepCount_div_rpow hθ hθ_nint hs hlam hτ
  have hlt : K₀ * τ < 2 * (∏ i : Fin s, lam i) ^ (-(1 / θ)) *
      (Real.Gamma (1 + 1 / θ) ^ s / Real.Gamma ((s : ℝ) / θ)) * τ := by
    have heq : 2 * (∏ i : Fin s, lam i) ^ (-(1 / θ)) *
        (Real.Gamma (1 + 1 / θ) ^ s / Real.Gamma ((s : ℝ) / θ)) * τ = 2 * K₀ * τ := by
      dsimp [K₀]; ring
    rw [heq]
    linarith [mul_pos hK₀_pos hτ]
  obtain ⟨ν₁, hν₁⟩ := Filter.eventually_atTop.mp (htend.eventually (Ioi_mem_nhds hlt))
  refine ⟨max 1 ν₁, le_max_left _ _, fun {ν} hν ↦ ?_⟩
  have hν_pos : 0 < ν := zero_lt_one.trans_le ((le_max_left 1 ν₁).trans hν)
  have hpow_pos : 0 < ν ^ ((s : ℝ) / θ - 1) := Real.rpow_pos_of_pos hν_pos _
  exact ((lt_div_iff₀ hpow_pos).mp (hν₁ ν ((le_max_right 1 ν₁).trans hν))).le

/-- Eventual positive-integer solubility of $|\mathcal{F}(\mathbf{x}) - \nu| < \tau$ for all
sufficiently large $\nu$ under the hypotheses of **Theorem 1.3** (`\label{thm2.1.3}`). -/
theorem exists_definite_fracPoly_abs_lt {s : ℕ} {θ : ℝ} (hθ : 2 < θ)
    (hθ_nint : ∀ n : ℤ, θ ≠ (n : ℝ)) (hs : (⌊2 * θ⌋₊ + 1) * (⌊2 * θ⌋₊ + 2) + 1 ≤ s)
    {lam : Fin s → ℝ} (hlam : ∀ i, 0 < lam i) {τ : ℝ} (hτ : 0 < τ) :
    ∃ ν₀ : ℝ, 1 ≤ ν₀ ∧ ∀ {ν : ℝ}, ν₀ ≤ ν →
      ∃ x : Fin s → ℕ, (∀ i, 1 ≤ x i) ∧ |fracPoly θ lam x - ν| < τ := by
  have hθ0 : 0 < θ := zero_lt_two.trans hθ
  have hθ1 : 1 ≤ θ := by linarith
  have hs_gt : 2 * θ < (s : ℝ) := two_mul_lt_of_supercritical_succ hs
  obtain ⟨ν₁, hν₁, hlow⟩ := exists_definiteRepCount_ge_mul_rpow hθ hθ_nint hs hlam hτ
  refine ⟨max ν₁ τ, (le_max_left _ _).trans' hν₁, fun {ν} hν ↦ ?_⟩
  have hτν : τ ≤ ν := (le_max_right ν₁ τ).trans hν
  have hν_pos : 0 < ν := hτ.trans_le hτν
  have hprod : 0 < ∏ i : Fin s, lam i := Finset.prod_pos fun i _ ↦ hlam i
  have hsθ : 0 < (s : ℝ) / θ := div_pos (by linarith) hθ0
  have hpos_low : 0 < (∏ i : Fin s, lam i) ^ (-(1 / θ)) *
      (Real.Gamma (1 + 1 / θ) ^ s / Real.Gamma ((s : ℝ) / θ)) * τ *
      ν ^ ((s : ℝ) / θ - 1) :=
    mul_pos (mul_pos (mul_pos (Real.rpow_pos_of_pos hprod _)
      (div_pos (pow_pos (Real.Gamma_pos_of_pos (by positivity)) s) (Real.Gamma_pos_of_pos hsθ)))
      hτ) (Real.rpow_pos_of_pos hν_pos _)
  have hcard_pos : 0 < inhomogBoxCount θ lam ν τ (definiteCutoffP θ lam ν) := by
    rw [← definiteRepCount_eq_inhomogBoxCount hθ1 hlam hτ hτν]
    exact Nat.cast_pos.mp (hpos_low.trans_le (hlow ((le_max_left ν₁ τ).trans hν)))
  rw [inhomogBoxCount_def] at hcard_pos
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hcard_pos
  rw [Finset.mem_filter, Fintype.mem_piFinset] at hx
  exact ⟨x, fun i ↦ (Finset.mem_Icc.mp (hx.1 i)).1, hx.2⟩

end Papers.arxiv_2107_14536

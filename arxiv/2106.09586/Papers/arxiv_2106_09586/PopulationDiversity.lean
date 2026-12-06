module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Banafsheh Behzad, Bhavana Bheem, Daniela
   Elizondo, Deyana Marsh, Susan Martonosi, "Prevalence and Propagation of Fake News",
   arXiv:2106.09586 (v1), https://arxiv.org/abs/2106.09586, DOI:
   https://doi.org/10.1080/2330443X.2023.2190368. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_09586.Model
public import Mathlib.Basic.Real.Sign

import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Population Diversity and Sharing Rate Attenuation

This module formalizes the analytical fixed-bias optimality statement of Section 3.2
(`FakeNews_arXiv.tex:173–222`) and Appendix D (`FakeNews_arXiv.tex:1233–1246`, "Proof that
Population Diversity Reduces Sharing Rates") of Behzad, Bheem, Elizondo, Marsh, and Martonosi
(`arXiv:2106.09586v1`), together with the counterexample and sharp repairs for the paper's
attenuation claim regarding low-truthfulness content.

## Main declarations

- `Papers.arxiv_2106_09586.popSharingProb_le_fixedBias_opt`,
  `Papers.arxiv_2106_09586.popSharingProb_eq_one_sub_abs_of_isMaxOn`: for any discrete
  distribution `μ`, optimal truthfulness at fixed bias `b` lies on the boundary `t = 1 - |b|`, and
  every constrained maximizer `(b, t) ∈ feasibleRegion` satisfies `t = 1 - |b|` (Section 3.2).
- `Papers.arxiv_2106_09586.unimodalPop`, `Papers.arxiv_2106_09586.partisanPop`: unimodal
  (`PMF.pure B₀`) and two-point partisan (`q` at `B₀`, `1 - q` at `-B₀`) reader belief
  distributions.
- `Papers.arxiv_2106_09586.sameSign_abs_sub_le`,
  `Papers.arxiv_2106_09586.popSharingProb_partisan_le_unimodal`,
  `Papers.arxiv_2106_09586.popSharingProb_partisan_lt_unimodal`: Appendix D proof that
  population diversity reduces sharing rates (`p^P(b, t) ≤ p^U(b, t)` when `b` and `B₀` share
  sign and `fₗ = fᵣ`, `kₗ = kᵣ`).
- `Papers.arxiv_2106_09586.errata_absDecrease_counterexample`: counterexample on feasible
  intended-domain parameters showing the absolute decrease `p^U - p^P` need not be greatest for
  low-truthfulness content (`t = 0` vs `t = 1 / 2` at `b = B₀ = 1 / 2`, `k = 4`, `q = 1 / 2`).
- `Papers.arxiv_2106_09586.relDecrease_eq_and_strictAnti`,
  `Papers.arxiv_2106_09586.oddsDeviation_eq_and_strictAnti`,
  `Papers.arxiv_2106_09586.absDecrease_strictMonoOn_le`,
  `Papers.arxiv_2106_09586.absDecrease_strictAntiOn_ge`: sharp mathematical repairs of the
  attenuation claim (strict antitonicity of the relative reduction across all `t`, exact
  `exp (-k * t)` odds-deviation scaling, and the threshold `t ≥ b ^ 2 + B₀ ^ 2` for absolute
  decrease monotonicity).
- `Papers.arxiv_2106_09586.populationDiversity_nonvacuity_witness`: non-vacuity witness on
  intended-domain parameters.

## Source correspondence

Formalizes Section 3.2 bullet 3 (`FakeNews_arXiv.tex:218–221`) and Appendix D
(`FakeNews_arXiv.tex:1233–1246`) of `FakeNews_arXiv.tex` (`arXiv:2106.09586v1`).

## Formalization Notes

Appendix D (`FakeNews_arXiv.tex:1245`) asserts that because the bias-belief deviation is multiplied
by `exp (-k * t)` in Equation (1) (`FakeNews_arXiv.tex:97–103`), the decrease in sharing
probability `p^U(b, t) - p^P(b, t)` between unimodal and partisan populations is greatest for
low-truth content. That absolute decrease is instead strictly increasing in `t` for
`t ≤ b ^ 2 + B₀ ^ 2` and strictly decreasing only for `t ≥ b ^ 2 + B₀ ^ 2` (disproved in
`errata_absDecrease_counterexample`). The relative decrease `(p^U - p^P) / p^U` and the odds-ratio
deviation are genuinely strictly decreasing in `t` everywhere (`relDecrease_eq_and_strictAnti`,
`oddsDeviation_eq_and_strictAnti`). Additionally, the Section 2 positivity conditions on `f, k`
left implicit in `FakeNews_arXiv.tex:89–103` are stated explicitly in the theorem hypotheses.
-/

public section

namespace Papers.arxiv_2106_09586

section DistributionFixedBias

/-- Fixed-bias truthfulness optimality over any discrete reader belief distribution `μ : PMF ℝ`:
for `(b, t) ∈ feasibleRegion`, population sharing rate is uniquely maximized at `t = 1 - |b|`
(Section 3.2). -/
theorem popSharingProb_le_fixedBias_opt {fₗ fᵣ kₗ kᵣ : ℝ}
    (hfₗ : 0 < fₗ) (hfᵣ : 0 < fᵣ) (hkₗ : 0 < kₗ) (hkᵣ : 0 < kᵣ)
    {b t : ℝ} (hmem : (b, t) ∈ feasibleRegion) (μ : PMF ℝ) :
    popSharingProb fₗ fᵣ kₗ kᵣ b t μ ≤ popSharingProb fₗ fᵣ kₗ kᵣ b (1 - |b|) μ ∧
      (popSharingProb fₗ fᵣ kₗ kᵣ b t μ = popSharingProb fₗ fᵣ kₗ kᵣ b (1 - |b|) μ ↔
        t = 1 - |b|) := by
  have hbt : t ≤ 1 - |b| := by linarith [(mem_feasibleRegion_iff_nonneg b t).mp hmem |>.1]
  have hmono := popSharingProb_strictMono_truth hfₗ hfᵣ hkₗ hkᵣ b μ
  exact ⟨hmono.monotone hbt, hmono.injective.eq_iff⟩

/-- Every global constrained maximizer `(b, t) ∈ feasibleRegion` of `popSharingProb` lies on the
upper boundary `|b| + t = 1` (`t = 1 - |b|`) (Section 3.2). -/
theorem popSharingProb_eq_one_sub_abs_of_isMaxOn {fₗ fᵣ kₗ kᵣ : ℝ}
    (hfₗ : 0 < fₗ) (hfᵣ : 0 < fᵣ) (hkₗ : 0 < kₗ) (hkᵣ : 0 < kᵣ)
    {b t : ℝ} (hmem : (b, t) ∈ feasibleRegion) (μ : PMF ℝ)
    (hmax : IsMaxOn (fun x : ℝ × ℝ ↦ popSharingProb fₗ fᵣ kₗ kᵣ x.1 x.2 μ)
      feasibleRegion (b, t)) :
    t = 1 - |b| := by
  have hbt := (mem_feasibleRegion_iff_nonneg b t).mp hmem
  have hmem_bd : (b, 1 - |b|) ∈ feasibleRegion := by
    rw [mem_feasibleRegion_iff_nonneg]
    exact ⟨by linarith, by linarith⟩
  have hle1 : popSharingProb fₗ fᵣ kₗ kᵣ b (1 - |b|) μ ≤ popSharingProb fₗ fᵣ kₗ kᵣ b t μ :=
    hmax hmem_bd
  obtain ⟨hle2, heq_iff⟩ := popSharingProb_le_fixedBias_opt hfₗ hfᵣ hkₗ hkᵣ hmem μ
  exact heq_iff.mp (le_antisymm hle2 hle1)

end DistributionFixedBias

section UnimodalAndPartisan

/-- Unimodal population `U` in which `100%` of readers share political belief `B₀`
(Appendix D). -/
noncomputable def unimodalPop (B₀ : ℝ) : PMF ℝ :=
  PMF.pure B₀

/-- Unfolding formula for `unimodalPop`. -/
lemma unimodalPop_def (B₀ : ℝ) : unimodalPop B₀ = PMF.pure B₀ := by
  unfold unimodalPop
  rfl

/-- Sharing rate in the unimodal population `unimodalPop B₀` equals the single-reader rate at
`B₀`. -/
@[simp]
theorem popSharingProb_unimodalPop (fₗ fᵣ kₗ kᵣ b t B₀ : ℝ) :
    popSharingProb fₗ fᵣ kₗ kᵣ b t (unimodalPop B₀) = sharingProb fₗ fᵣ kₗ kᵣ b t B₀ := by
  rw [unimodalPop_def, popSharingProb_pure]

/-- Partisan population `P` in which proportion `q ∈ [0, 1]` has political belief `B₀` and
proportion `1 - q` has opposing belief `-B₀` (Appendix D). -/
noncomputable def partisanPop (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (B₀ : ℝ) : PMF ℝ :=
  (PMF.ofFintype (fun c : Bool ↦ if c then ENNReal.ofReal q else ENNReal.ofReal (1 - q)) (by
    rw [Fintype.sum_bool]
    simp only [ite_true, ite_false, Bool.false_eq_true]
    rw [← ENNReal.ofReal_add hq0 (sub_nonneg.mpr hq1)]
    norm_num)).map (fun c ↦ if c then B₀ else -B₀)

/-- Evaluation of `partisanPop` at any real belief point `x : ℝ`. -/
@[simp]
lemma partisanPop_apply (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (B₀ x : ℝ) :
    partisanPop q hq0 hq1 B₀ x =
      (if x = B₀ then ENNReal.ofReal q else 0) +
        (if x = -B₀ then ENNReal.ofReal (1 - q) else 0) := by
  unfold partisanPop
  rw [PMF.map_apply, tsum_bool]
  simp only [PMF.ofFintype_apply, ite_true, ite_false, Bool.false_eq_true, add_comm]

/-- Exact evaluation of `popSharingProb` on `partisanPop q hq0 hq1 B₀` for any `B₀ : ℝ`
(including `B₀ = 0`). -/
@[simp]
theorem popSharingProb_partisanPop (fₗ fᵣ kₗ kᵣ b t : ℝ)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (B₀ : ℝ) :
    popSharingProb fₗ fᵣ kₗ kᵣ b t (partisanPop q hq0 hq1 B₀) =
      q * sharingProb fₗ fᵣ kₗ kᵣ b t B₀ + (1 - q) * sharingProb fₗ fᵣ kₗ kᵣ b t (-B₀) := by
  classical
  have hsupp : (partisanPop q hq0 hq1 B₀).support ⊆ ↑({B₀, -B₀} : Finset ℝ) := by
    intro x hx
    unfold partisanPop at hx
    rw [PMF.mem_support_map_iff] at hx
    rcases hx with ⟨c, _, rfl⟩
    cases c <;> simp
  rw [popSharingProb_eq_sum_finset fₗ fᵣ kₗ kᵣ b t (partisanPop q hq0 hq1 B₀) hsupp]
  have hmap_apply : ∀ x : ℝ, (partisanPop q hq0 hq1 B₀ x).toReal =
      (if x = B₀ then q else 0) + (if x = -B₀ then 1 - q else 0) := by
    intro x
    rw [partisanPop_apply]
    have hfin1 : (if x = B₀ then ENNReal.ofReal q else 0) ≠ ⊤ := by
      split_ifs <;> simp
    have hfin2 : (if x = -B₀ then ENNReal.ofReal (1 - q) else 0) ≠ ⊤ := by
      split_ifs <;> simp
    rw [ENNReal.toReal_add hfin1 hfin2]
    congr 1
    · split_ifs
      · exact ENNReal.toReal_ofReal hq0
      · simp
    · split_ifs
      · exact ENNReal.toReal_ofReal (sub_nonneg.mpr hq1)
      · simp
  by_cases hB0 : B₀ = 0
  · subst hB0
    simp only [neg_zero, Finset.mem_singleton, Finset.insert_eq_of_mem, Finset.sum_singleton,
      hmap_apply 0, ite_true]
    ring
  · have hne : B₀ ≠ -B₀ := fun h ↦ hB0 (by linarith)
    rw [Finset.sum_pair hne, hmap_apply B₀, hmap_apply (-B₀)]
    simp [hne, hne.symm]

/-- Same-sign triangle-inequality comparison from Appendix D: when `0 ≤ b * B₀`,
`|b - B₀| ≤ |b| + |-B₀| = |b - (-B₀)|`. -/
lemma sameSign_abs_sub_le {b B₀ : ℝ} (hsame : 0 ≤ b * B₀) :
    |b - B₀| ≤ |b| + |-B₀| ∧ |b| + |-B₀| = |b - (-B₀)| := by
  have h1 : |b - B₀| ≤ |b| + |-B₀| := by
    simpa [sub_eq_add_neg, abs_neg] using abs_add_le b (-B₀)
  have h2 : |b| + |-B₀| = |b - (-B₀)| := by
    rw [abs_neg, sub_neg_eq_add]
    rcases lt_trichotomy b 0 with hb | rfl | hb
    · have hB : B₀ ≤ 0 := by
        by_contra hlt
        have hgt0 : 0 < B₀ := not_le.mp hlt
        exact absurd (mul_neg_of_neg_of_pos hb hgt0) (not_lt.mpr hsame)
      rw [abs_of_neg hb, abs_of_nonpos hB, abs_of_nonpos (add_nonpos hb.le hB)]
      ring
    · simp
    · have hB : 0 ≤ B₀ := by
        by_contra hlt
        have hlt0 : B₀ < 0 := not_le.mp hlt
        exact absurd (mul_neg_of_pos_of_neg hb hlt0) (not_lt.mpr hsame)
      rw [abs_of_nonneg hb.le, abs_of_nonneg hB, abs_of_nonneg (add_nonneg hb.le hB)]
  exact ⟨h1, h2⟩

/-- Strict same-sign distance inequality: when `0 < b * B₀`, `|b - B₀| < |b - (-B₀)|`. -/
lemma sameSign_abs_sub_lt {b B₀ : ℝ} (hsame : 0 < b * B₀) :
    |b - B₀| < |b - (-B₀)| := by
  rw [sub_neg_eq_add, ← sq_lt_sq]
  have hdiff : (b + B₀) ^ 2 - (b - B₀) ^ 2 = 4 * (b * B₀) := by ring
  linarith

/-- Same-sign condition `Real.sign b = Real.sign B₀` implies `0 ≤ b * B₀`. -/
lemma mul_nonneg_of_sign_eq {b B₀ : ℝ} (hsign : Real.sign b = Real.sign B₀) :
    0 ≤ b * B₀ := by
  rcases lt_trichotomy b 0 with hb | rfl | hb
  · have hB : B₀ < 0 := by
      rcases lt_trichotomy B₀ 0 with hB | rfl | hB
      · exact hB
      · rw [Real.sign_of_neg hb, Real.sign_zero] at hsign
        norm_num at hsign
      · rw [Real.sign_of_neg hb, Real.sign_of_pos hB] at hsign
        norm_num at hsign
    exact mul_nonneg_of_nonpos_of_nonpos hb.le hB.le
  · simp
  · have hB : 0 < B₀ := by
      rcases lt_trichotomy B₀ 0 with hB | rfl | hB
      · rw [Real.sign_of_pos hb, Real.sign_of_neg hB] at hsign
        norm_num at hsign
      · rw [Real.sign_of_pos hb, Real.sign_zero] at hsign
        norm_num at hsign
      · exact hB
    exact mul_nonneg hb.le hB.le

/-- Pointwise belief comparison under symmetric parameters `fₗ = fᵣ = f` and `kₗ = kᵣ = k`:
when `0 ≤ b * B₀`, `p(b, t, -B₀) ≤ p(b, t, B₀)`. -/
theorem sharingProb_neg_belief_le {f k : ℝ} (hf : 0 ≤ f) (hk : 0 ≤ k)
    {b t B₀ : ℝ} (hsame : 0 ≤ b * B₀) :
    sharingProb f f k k b t (-B₀) ≤ sharingProb f f k k b t B₀ := by
  obtain ⟨h1, h2⟩ := sameSign_abs_sub_le hsame
  exact sharingProb_le_of_abs_sub_le_symm hf hk (h1.trans_eq h2)

/-- Appendix D main inequality: under symmetric parameters (`fₗ = fᵣ = f ≥ 0`, `kₗ = kᵣ = k ≥ 0`)
and aligned signs (`0 ≤ b * B₀`), sharing probability in the partisan population `P` is at most
that in the unimodal population `U`. -/
theorem popSharingProb_partisan_le_unimodal {f k : ℝ} (hf : 0 ≤ f) (hk : 0 ≤ k)
    {b t B₀ q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hsame : 0 ≤ b * B₀) :
    popSharingProb f f k k b t (partisanPop q hq0 hq1 B₀) ≤
      popSharingProb f f k k b t (unimodalPop B₀) := by
  rw [popSharingProb_partisanPop, popSharingProb_unimodalPop]
  have hpt : sharingProb f f k k b t (-B₀) ≤ sharingProb f f k k b t B₀ :=
    sharingProb_neg_belief_le hf hk hsame
  have h1q : 0 ≤ 1 - q := sub_nonneg.mpr hq1
  nlinarith

/-- Formulation of Appendix D using `Real.sign b = Real.sign B₀`. -/
theorem popSharingProb_partisan_le_unimodal_of_sign {f k : ℝ} (hf : 0 ≤ f) (hk : 0 ≤ k)
    {b t B₀ q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hsign : Real.sign b = Real.sign B₀) :
    popSharingProb f f k k b t (partisanPop q hq0 hq1 B₀) ≤
      popSharingProb f f k k b t (unimodalPop B₀) :=
  popSharingProb_partisan_le_unimodal hf hk hq0 hq1 (mul_nonneg_of_sign_eq hsign)

/-- Strict Appendix D inequality: when `f > 0`, `k > 0`, `0 < b * B₀`, and `q < 1`, diversity
strictly reduces sharing rates: `p^P(b, t) < p^U(b, t)`. -/
theorem popSharingProb_partisan_lt_unimodal {f k : ℝ} (hf : 0 < f) (hk : 0 < k)
    {b t B₀ q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hq_lt : q < 1) (hsame : 0 < b * B₀) :
    popSharingProb f f k k b t (partisanPop q hq0 hq1 B₀) <
      popSharingProb f f k k b t (unimodalPop B₀) := by
  rw [popSharingProb_partisanPop, popSharingProb_unimodalPop]
  have hpt : sharingProb f f k k b t (-B₀) < sharingProb f f k k b t B₀ :=
    sharingProb_lt_of_abs_sub_lt_symm hf hk (sameSign_abs_sub_lt hsame)
  have h1q : 0 < 1 - q := sub_pos.mpr hq_lt
  nlinarith

end UnimodalAndPartisan

section AttenuationCounterexampleAndRepairs

/-- The absolute sharing-rate reduction `p^U(b, t) - p^P(b, t)` between unimodal and partisan
populations. -/
noncomputable def absDiversityDecrease (f k b t B₀ q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : ℝ :=
  popSharingProb f f k k b t (unimodalPop B₀) -
    popSharingProb f f k k b t (partisanPop q hq0 hq1 B₀)

/-- Unfolding formula for `absDiversityDecrease`. -/
lemma absDiversityDecrease_def (f k b t B₀ q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    absDiversityDecrease f k b t B₀ q hq0 hq1 =
      popSharingProb f f k k b t (unimodalPop B₀) -
        popSharingProb f f k k b t (partisanPop q hq0 hq1 B₀) := by
  unfold absDiversityDecrease
  rfl

private lemma absDiversityDecrease_eq (f k b t B₀ q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    absDiversityDecrease f k b t B₀ q hq0 hq1 =
      (1 - q) * (sharingProb f f k k b t B₀ - sharingProb f f k k b t (-B₀)) := by
  unfold absDiversityDecrease
  rw [popSharingProb_unimodalPop, popSharingProb_partisanPop]
  ring

/-- Counterexample for Appendix D (`FakeNews_arXiv.tex:1245`): for feasible article parameters
`b = 1 / 2`, `B₀ = 1 / 2`, `k = 4` (inside the Table 2 sensitivity interval), `q = 1 / 2`, and
any `f > 0` (in particular any `0 < f ≤ 1`), the absolute reduction `p^U - p^P` is strictly
smaller at `t = 0` than at `t = 1 / 2`. Thus the absolute decrease is not maximized for
low-truth content in general. -/
theorem errata_absDecrease_counterexample {f : ℝ} (hf : 0 < f) :
    let hq0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
    let hq1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
    ((1 / 2 : ℝ), (0 : ℝ)) ∈ feasibleRegion ∧
    ((1 / 2 : ℝ), (1 / 2 : ℝ)) ∈ feasibleRegion ∧
    absDiversityDecrease f 4 (1 / 2) 0 (1 / 2) (1 / 2) hq0 hq1 <
      absDiversityDecrease f 4 (1 / 2) (1 / 2) (1 / 2) (1 / 2) hq0 hq1 := by
  intro hq0 hq1
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_feasibleRegion_iff_nonneg]
    norm_num
  · rw [mem_feasibleRegion_iff_nonneg]
    norm_num
  · rw [absDiversityDecrease_eq, absDiversityDecrease_eq]
    have h0_pos : sharingProb f f 4 4 (1 / 2) 0 (1 / 2) = f * (1 / 2) := by
      rw [sharingProb_of_nonneg (by norm_num)]
      norm_num [Real.sigmoid_zero, one_div]
    have h0_neg : sharingProb f f 4 4 (1 / 2) 0 (-(1 / 2)) = f * Real.sigmoid (-4) := by
      rw [sharingProb_of_neg (by norm_num)]
      norm_num
    have hhalf_pos : sharingProb f f 4 4 (1 / 2) (1 / 2) (1 / 2) = f * Real.sigmoid 2 := by
      rw [sharingProb_of_nonneg (by norm_num)]
      norm_num
    have hhalf_neg : sharingProb f f 4 4 (1 / 2) (1 / 2) (-(1 / 2)) = f * Real.sigmoid (-2) := by
      rw [sharingProb_of_neg (by norm_num)]
      norm_num
    rw [h0_pos, h0_neg, hhalf_pos, hhalf_neg]
    have hsig_neg4_pos : 0 < Real.sigmoid (-4) := Real.sigmoid_pos (-4)
    have hexp2 : (3 : ℝ) < Real.exp 2 := by
      have := Real.add_one_lt_exp (two_ne_zero : (2 : ℝ) ≠ 0)
      linarith
    have hexp_neg2 : Real.exp (-2) < 1 / 3 := by
      rw [Real.exp_neg]
      exact (inv_lt_iff_one_lt_mul₀ (Real.exp_pos 2)).mpr (by linarith)
    have hsig2 : (3 : ℝ) / 4 < Real.sigmoid 2 := by
      rw [Real.sigmoid_def, ← one_div, lt_div_iff₀ (by positivity)]
      linarith
    have hsig_symm : Real.sigmoid (-2) = 1 - Real.sigmoid 2 := Real.sigmoid_neg 2
    have hdiff0 : (1 / 2 : ℝ) - Real.sigmoid (-4) < 1 / 2 := by linarith
    have hdiff_half : (1 / 2 : ℝ) < Real.sigmoid 2 - Real.sigmoid (-2) := by
      rw [hsig_symm]
      linarith
    have h1q : (0 : ℝ) < 1 - 1 / 2 := by norm_num
    nlinarith

/-- Repair 1 of Appendix D's attenuation claim: for `f > 0`, `k > 0`, `0 < b * B₀`, and `q < 1`,
the *relative* sharing-rate decrease `(p^U(b, t) - p^P(b, t)) / p^U(b, t)` equals
`(1 - q) * (exp (k * (b + B₀) ^ 2) - exp (k * (b - B₀) ^ 2)) /`
`(exp (k * t) + exp (k * (b + B₀) ^ 2))` and is strictly decreasing in truthfulness `t` on all
of `ℝ` (hence uniquely maximized at `t = 0`). -/
theorem relDecrease_eq_and_strictAnti {f k b B₀ q : ℝ} (hf : 0 < f) (hk : 0 < k)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hq_lt : q < 1) (hsame : 0 < b * B₀) :
    (∀ t : ℝ,
      absDiversityDecrease f k b t B₀ q hq0 hq1 / popSharingProb f f k k b t (unimodalPop B₀) =
        (1 - q) * (Real.exp (k * (b + B₀) ^ 2) - Real.exp (k * (b - B₀) ^ 2)) /
          (Real.exp (k * t) + Real.exp (k * (b + B₀) ^ 2))) ∧
    StrictAnti (fun t : ℝ ↦
      absDiversityDecrease f k b t B₀ q hq0 hq1 / popSharingProb f f k k b t (unimodalPop B₀)) := by
  have heq_fn : ∀ t : ℝ,
      absDiversityDecrease f k b t B₀ q hq0 hq1 / popSharingProb f f k k b t (unimodalPop B₀) =
        (1 - q) * (Real.exp (k * (b + B₀) ^ 2) - Real.exp (k * (b - B₀) ^ 2)) /
          (Real.exp (k * t) + Real.exp (k * (b + B₀) ^ 2)) := by
    intro t
    rw [absDiversityDecrease_eq, popSharingProb_unimodalPop]
    have hp : sharingProb f f k k b t B₀ = f * Real.sigmoid (k * (t - (b - B₀) ^ 2)) := by
      by_cases h : B₀ < 0
      · simp [h]
      · simp [not_lt.mp h]
    have hn : sharingProb f f k k b t (-B₀) = f * Real.sigmoid (k * (t - (b + B₀) ^ 2)) := by
      have hsq : (b - -B₀) ^ 2 = (b + B₀) ^ 2 := by ring
      by_cases h : -B₀ < 0
      · simp only [sharingProb_of_neg h]
        rw [hsq]
      · simp only [sharingProb_of_nonneg (not_lt.mp h)]
        rw [hsq]
    rw [hp, hn]
    have hsig_pos : 0 < Real.sigmoid (k * (t - (b - B₀) ^ 2)) := Real.sigmoid_pos _
    have hexp_pos : 0 < Real.exp (k * t) := Real.exp_pos _
    have hA_pos : 0 < Real.exp (k * (b - B₀) ^ 2) := Real.exp_pos _
    have hC_pos : 0 < Real.exp (k * (b + B₀) ^ 2) := Real.exp_pos _
    have hrel : 1 - Real.sigmoid (k * (t - (b + B₀) ^ 2)) /
        Real.sigmoid (k * (t - (b - B₀) ^ 2)) =
        (Real.exp (k * (b + B₀) ^ 2) - Real.exp (k * (b - B₀) ^ 2)) /
          (Real.exp (k * t) + Real.exp (k * (b + B₀) ^ 2)) := by
      rw [Real.sigmoid_def, Real.sigmoid_def]
      have ha_eq : Real.exp (-(k * (t - (b - B₀) ^ 2))) =
          Real.exp (k * (b - B₀) ^ 2) / Real.exp (k * t) := by
        rw [← Real.exp_sub]
        congr 1
        ring
      have hc_eq : Real.exp (-(k * (t - (b + B₀) ^ 2))) =
          Real.exp (k * (b + B₀) ^ 2) / Real.exp (k * t) := by
        rw [← Real.exp_sub]
        congr 1
        ring
      rw [ha_eq, hc_eq]
      have hd1 : Real.exp (k * t) ≠ 0 := hexp_pos.ne'
      have hd2 : Real.exp (k * t) + Real.exp (k * (b + B₀) ^ 2) ≠ 0 := by positivity
      have hd3 : (1 + Real.exp (k * (b - B₀) ^ 2) / Real.exp (k * t))⁻¹ ≠ 0 := by positivity
      have hd4 : 1 + Real.exp (k * (b + B₀) ^ 2) / Real.exp (k * t) ≠ 0 := by positivity
      field_simp
      ring
    calc
      (1 - q) * (f * Real.sigmoid (k * (t - (b - B₀) ^ 2)) -
          f * Real.sigmoid (k * (t - (b + B₀) ^ 2))) /
          (f * Real.sigmoid (k * (t - (b - B₀) ^ 2)))
          = (1 - q) * (1 - Real.sigmoid (k * (t - (b + B₀) ^ 2)) /
              Real.sigmoid (k * (t - (b - B₀) ^ 2))) := by
            field_simp [hf.ne', hsig_pos.ne']
      _ = (1 - q) * (Real.exp (k * (b + B₀) ^ 2) - Real.exp (k * (b - B₀) ^ 2)) /
            (Real.exp (k * t) + Real.exp (k * (b + B₀) ^ 2)) := by
            rw [hrel]
            ring
  refine ⟨heq_fn, ?_⟩
  intro t₁ t₂ ht
  dsimp only
  rw [heq_fn t₁, heq_fn t₂]
  have hsq_lt : (b - B₀) ^ 2 < (b + B₀) ^ 2 := by
    have hdiff : (b + B₀) ^ 2 - (b - B₀) ^ 2 = 4 * (b * B₀) := by ring
    linarith
  have hnum_pos :
      0 < (1 - q) * (Real.exp (k * (b + B₀) ^ 2) - Real.exp (k * (b - B₀) ^ 2)) :=
    mul_pos (sub_pos.mpr hq_lt)
      (sub_pos.mpr (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hsq_lt hk)))
  have hden_lt : Real.exp (k * t₁) + Real.exp (k * (b + B₀) ^ 2) <
      Real.exp (k * t₂) + Real.exp (k * (b + B₀) ^ 2) := by
    gcongr
  have hden_pos : 0 < Real.exp (k * t₁) + Real.exp (k * (b + B₀) ^ 2) := by positivity
  exact div_lt_div_of_pos_left hnum_pos hden_pos hden_lt

/-- Repair 2 of Appendix D's attenuation claim: the difference of odds ratios
`(f / p(b, t, -B₀) - 1) - (f / p(b, t, B₀) - 1)` is multiplicatively attenuated by
`exp (-k * t)` and strictly decreasing in `t`. -/
theorem oddsDeviation_eq_and_strictAnti {f k b B₀ : ℝ} (hf : 0 < f) (hk : 0 < k)
    (hsame : 0 < b * B₀) :
    (∀ t : ℝ,
      (f / sharingProb f f k k b t (-B₀) - 1) - (f / sharingProb f f k k b t B₀ - 1) =
        Real.exp (-k * t) * (Real.exp (k * (b + B₀) ^ 2) - Real.exp (k * (b - B₀) ^ 2))) ∧
    StrictAnti (fun t : ℝ ↦
      (f / sharingProb f f k k b t (-B₀) - 1) - (f / sharingProb f f k k b t B₀ - 1)) := by
  have heq_fn : ∀ t : ℝ,
      (f / sharingProb f f k k b t (-B₀) - 1) - (f / sharingProb f f k k b t B₀ - 1) =
        Real.exp (-k * t) * (Real.exp (k * (b + B₀) ^ 2) - Real.exp (k * (b - B₀) ^ 2)) := by
    intro t
    have hp : sharingProb f f k k b t B₀ = f * Real.sigmoid (k * (t - (b - B₀) ^ 2)) := by
      by_cases h : B₀ < 0
      · simp [h]
      · simp [not_lt.mp h]
    have hn : sharingProb f f k k b t (-B₀) = f * Real.sigmoid (k * (t - (b + B₀) ^ 2)) := by
      have hsq : (b - -B₀) ^ 2 = (b + B₀) ^ 2 := by ring
      by_cases h : -B₀ < 0
      · simp only [sharingProb_of_neg h]
        rw [hsq]
      · simp only [sharingProb_of_nonneg (not_lt.mp h)]
        rw [hsq]
    rw [hp, hn, Real.sigmoid_def, Real.sigmoid_def]
    have hdiv1 : f / (f * (1 + Real.exp (-(k * (t - (b + B₀) ^ 2))))⁻¹) - 1 =
        Real.exp (-(k * (t - (b + B₀) ^ 2))) := by
      field_simp [hf.ne']
      ring
    have hdiv2 : f / (f * (1 + Real.exp (-(k * (t - (b - B₀) ^ 2))))⁻¹) - 1 =
        Real.exp (-(k * (t - (b - B₀) ^ 2))) := by
      field_simp [hf.ne']
      ring
    have h1 : Real.exp (-(k * (t - (b + B₀) ^ 2))) =
        Real.exp (-k * t) * Real.exp (k * (b + B₀) ^ 2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have h2 : Real.exp (-(k * (t - (b - B₀) ^ 2))) =
        Real.exp (-k * t) * Real.exp (k * (b - B₀) ^ 2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hdiv1, hdiv2, h1, h2]
    ring
  refine ⟨heq_fn, ?_⟩
  intro t₁ t₂ ht
  dsimp only
  rw [heq_fn t₁, heq_fn t₂]
  have hsq_lt : (b - B₀) ^ 2 < (b + B₀) ^ 2 := by
    have hdiff : (b + B₀) ^ 2 - (b - B₀) ^ 2 = 4 * (b * B₀) := by ring
    linarith
  have hpos : 0 < Real.exp (k * (b + B₀) ^ 2) - Real.exp (k * (b - B₀) ^ 2) :=
    sub_pos.mpr (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hsq_lt hk))
  have hexp_lt : Real.exp (-k * t₂) < Real.exp (-k * t₁) := by
    apply Real.exp_lt_exp.mpr
    linarith [mul_lt_mul_of_pos_left ht hk]
  exact mul_lt_mul_of_pos_right hexp_lt hpos

private lemma hasDerivAt_absDiversityDecrease {f k b B₀ q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ absDiversityDecrease f k b s B₀ q hq0 hq1)
      ((1 - q) * f * k *
        (Real.sigmoid (k * (t - (b - B₀) ^ 2)) * (1 - Real.sigmoid (k * (t - (b - B₀) ^ 2))) -
          Real.sigmoid (k * (t - (b + B₀) ^ 2)) *
            (1 - Real.sigmoid (k * (t - (b + B₀) ^ 2))))) t := by
  have heq : (fun s : ℝ ↦ absDiversityDecrease f k b s B₀ q hq0 hq1) =
      fun s : ℝ ↦ (1 - q) * (f * Real.sigmoid (k * (s - (b - B₀) ^ 2)) -
        f * Real.sigmoid (k * (s - (b + B₀) ^ 2))) := by
    ext s
    rw [absDiversityDecrease_eq]
    have hp : sharingProb f f k k b s B₀ = f * Real.sigmoid (k * (s - (b - B₀) ^ 2)) := by
      by_cases h : B₀ < 0
      · simp [h]
      · simp [not_lt.mp h]
    have hn : sharingProb f f k k b s (-B₀) = f * Real.sigmoid (k * (s - (b + B₀) ^ 2)) := by
      have hsq : (b - -B₀) ^ 2 = (b + B₀) ^ 2 := by ring
      by_cases h : -B₀ < 0
      · simp only [sharingProb_of_neg h]
        rw [hsq]
      · simp only [sharingProb_of_nonneg (not_lt.mp h)]
        rw [hsq]
    rw [hp, hn]
  rw [heq]
  have ha : HasDerivAt (fun s : ℝ ↦ f * Real.sigmoid (k * (s - (b - B₀) ^ 2)))
      (f * (Real.sigmoid (k * (t - (b - B₀) ^ 2)) *
        (1 - Real.sigmoid (k * (t - (b - B₀) ^ 2))) * k)) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ k * (s - (b - B₀) ^ 2)) k t := by
      simpa using (((hasDerivAt_id t).sub_const _).const_mul k)
    exact (HasDerivAt.comp (h₂ := Real.sigmoid) t (Real.hasDerivAt_sigmoid _) hlin).const_mul f
  have hc : HasDerivAt (fun s : ℝ ↦ f * Real.sigmoid (k * (s - (b + B₀) ^ 2)))
      (f * (Real.sigmoid (k * (t - (b + B₀) ^ 2)) *
        (1 - Real.sigmoid (k * (t - (b + B₀) ^ 2))) * k)) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ k * (s - (b + B₀) ^ 2)) k t := by
      simpa using (((hasDerivAt_id t).sub_const _).const_mul k)
    exact (HasDerivAt.comp (h₂ := Real.sigmoid) t (Real.hasDerivAt_sigmoid _) hlin).const_mul f
  convert (ha.sub hc).const_mul (1 - q) using 1
  ring

private lemma sigmoid_deriv_diff_eq (u v : ℝ) :
    Real.sigmoid u * (1 - Real.sigmoid u) - Real.sigmoid v * (1 - Real.sigmoid v) =
      ((Real.exp (-u) - Real.exp (-v)) * (1 - Real.exp (-(u + v)))) /
        ((1 + Real.exp (-u)) ^ 2 * (1 + Real.exp (-v)) ^ 2) := by
  rw [Real.sigmoid_def, Real.sigmoid_def]
  have h1 : 1 + Real.exp (-u) ≠ 0 := by positivity
  have h2 : 1 + Real.exp (-v) ≠ 0 := by positivity
  have hexp : Real.exp (-(u + v)) = Real.exp (-u) * Real.exp (-v) := by
    rw [neg_add, Real.exp_add]
  rw [hexp]
  field_simp
  ring

/-- Repair 3(a) of Appendix D's attenuation claim: for `t ≤ b ^ 2 + B₀ ^ 2`, the absolute
diversity decrease `p^U(b, t) - p^P(b, t)` is strictly increasing in truthfulness `t`. -/
theorem absDecrease_strictMonoOn_le {f k b B₀ q : ℝ} (hf : 0 < f) (hk : 0 < k)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hq_lt : q < 1) (hsame : 0 < b * B₀) :
    StrictMonoOn (fun t : ℝ ↦ absDiversityDecrease f k b t B₀ q hq0 hq1)
      (Set.Iic (b ^ 2 + B₀ ^ 2)) := by
  refine strictMonoOn_of_deriv_pos (convex_Iic _) ?_ ?_
  · refine Continuous.continuousOn ?_
    refine Continuous.sub ?_ ?_
    · rw [funext (fun t ↦ popSharingProb_unimodalPop f f k k b t B₀)]
      by_cases h : B₀ < 0
      · simp only [sharingProb_of_neg h]
        exact (continuous_sigmoid.comp (by fun_prop)).const_mul f
      · simp only [sharingProb_of_nonneg (not_lt.mp h)]
        exact (continuous_sigmoid.comp (by fun_prop)).const_mul f
    · simp only [popSharingProb_partisanPop]
      have hc1 : Continuous (fun t : ℝ ↦ q * sharingProb f f k k b t B₀) := by
        by_cases h : B₀ < 0
        · simp only [sharingProb_of_neg h]
          exact ((continuous_sigmoid.comp (by fun_prop)).const_mul f).const_mul q
        · simp only [sharingProb_of_nonneg (not_lt.mp h)]
          exact ((continuous_sigmoid.comp (by fun_prop)).const_mul f).const_mul q
      have hc2 : Continuous (fun t : ℝ ↦ (1 - q) * sharingProb f f k k b t (-B₀)) := by
        by_cases h : -B₀ < 0
        · simp only [sharingProb_of_neg h]
          exact ((continuous_sigmoid.comp (by fun_prop)).const_mul f).const_mul (1 - q)
        · simp only [sharingProb_of_nonneg (not_lt.mp h)]
          exact ((continuous_sigmoid.comp (by fun_prop)).const_mul f).const_mul (1 - q)
      exact hc1.add hc2
  · intro t ht
    rw [interior_Iic] at ht
    rw [(hasDerivAt_absDiversityDecrease hq0 hq1 t).deriv,
      sigmoid_deriv_diff_eq (k * (t - (b - B₀) ^ 2)) (k * (t - (b + B₀) ^ 2))]
    have hsq_lt : (b - B₀) ^ 2 < (b + B₀) ^ 2 := by
      have hdiff : (b + B₀) ^ 2 - (b - B₀) ^ 2 = 4 * (b * B₀) := by ring
      linarith
    have huv : k * (t - (b + B₀) ^ 2) < k * (t - (b - B₀) ^ 2) :=
      mul_lt_mul_of_pos_left (by linarith) hk
    have h1 : Real.exp (-(k * (t - (b - B₀) ^ 2))) - Real.exp (-(k * (t - (b + B₀) ^ 2))) < 0 :=
      sub_neg.mpr (Real.exp_lt_exp.mpr (by linarith))
    have hsum_neg : k * (t - (b - B₀) ^ 2) + k * (t - (b + B₀) ^ 2) < 0 := by
      have hid : k * (t - (b - B₀) ^ 2) + k * (t - (b + B₀) ^ 2) =
          2 * k * (t - (b ^ 2 + B₀ ^ 2)) := by ring
      rw [hid]
      exact mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr ht)
    have h2 : 1 - Real.exp (-(k * (t - (b - B₀) ^ 2) + k * (t - (b + B₀) ^ 2))) < 0 :=
      sub_neg.mpr (Real.one_lt_exp_iff.mpr (by linarith))
    have hnum : 0 < (Real.exp (-(k * (t - (b - B₀) ^ 2))) -
        Real.exp (-(k * (t - (b + B₀) ^ 2)))) *
        (1 - Real.exp (-(k * (t - (b - B₀) ^ 2) + k * (t - (b + B₀) ^ 2)))) :=
      mul_pos_of_neg_of_neg h1 h2
    have hden : 0 < (1 + Real.exp (-(k * (t - (b - B₀) ^ 2)))) ^ 2 *
        (1 + Real.exp (-(k * (t - (b + B₀) ^ 2)))) ^ 2 := by positivity
    have hpref : 0 < (1 - q) * f * k := mul_pos (mul_pos (sub_pos.mpr hq_lt) hf) hk
    exact mul_pos hpref (div_pos hnum hden)

/-- Repair 3(b) of Appendix D's attenuation claim: for `t ≥ b ^ 2 + B₀ ^ 2`, the absolute
diversity decrease `p^U(b, t) - p^P(b, t)` is strictly decreasing in truthfulness `t`. -/
theorem absDecrease_strictAntiOn_ge {f k b B₀ q : ℝ} (hf : 0 < f) (hk : 0 < k)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hq_lt : q < 1) (hsame : 0 < b * B₀) :
    StrictAntiOn (fun t : ℝ ↦ absDiversityDecrease f k b t B₀ q hq0 hq1)
      (Set.Ici (b ^ 2 + B₀ ^ 2)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici _) ?_ ?_
  · refine Continuous.continuousOn ?_
    refine Continuous.sub ?_ ?_
    · rw [funext (fun t ↦ popSharingProb_unimodalPop f f k k b t B₀)]
      by_cases h : B₀ < 0
      · simp only [sharingProb_of_neg h]
        exact (continuous_sigmoid.comp (by fun_prop)).const_mul f
      · simp only [sharingProb_of_nonneg (not_lt.mp h)]
        exact (continuous_sigmoid.comp (by fun_prop)).const_mul f
    · simp only [popSharingProb_partisanPop]
      have hc1 : Continuous (fun t : ℝ ↦ q * sharingProb f f k k b t B₀) := by
        by_cases h : B₀ < 0
        · simp only [sharingProb_of_neg h]
          exact ((continuous_sigmoid.comp (by fun_prop)).const_mul f).const_mul q
        · simp only [sharingProb_of_nonneg (not_lt.mp h)]
          exact ((continuous_sigmoid.comp (by fun_prop)).const_mul f).const_mul q
      have hc2 : Continuous (fun t : ℝ ↦ (1 - q) * sharingProb f f k k b t (-B₀)) := by
        by_cases h : -B₀ < 0
        · simp only [sharingProb_of_neg h]
          exact ((continuous_sigmoid.comp (by fun_prop)).const_mul f).const_mul (1 - q)
        · simp only [sharingProb_of_nonneg (not_lt.mp h)]
          exact ((continuous_sigmoid.comp (by fun_prop)).const_mul f).const_mul (1 - q)
      exact hc1.add hc2
  · intro t ht
    rw [interior_Ici] at ht
    rw [(hasDerivAt_absDiversityDecrease hq0 hq1 t).deriv,
      sigmoid_deriv_diff_eq (k * (t - (b - B₀) ^ 2)) (k * (t - (b + B₀) ^ 2))]
    have hsq_lt : (b - B₀) ^ 2 < (b + B₀) ^ 2 := by
      have hdiff : (b + B₀) ^ 2 - (b - B₀) ^ 2 = 4 * (b * B₀) := by ring
      linarith
    have huv : k * (t - (b + B₀) ^ 2) < k * (t - (b - B₀) ^ 2) :=
      mul_lt_mul_of_pos_left (by linarith) hk
    have h1 : Real.exp (-(k * (t - (b - B₀) ^ 2))) - Real.exp (-(k * (t - (b + B₀) ^ 2))) < 0 :=
      sub_neg.mpr (Real.exp_lt_exp.mpr (by linarith))
    have hsum_pos : 0 < k * (t - (b - B₀) ^ 2) + k * (t - (b + B₀) ^ 2) := by
      have hid : k * (t - (b - B₀) ^ 2) + k * (t - (b + B₀) ^ 2) =
          2 * k * (t - (b ^ 2 + B₀ ^ 2)) := by ring
      rw [hid]
      exact mul_pos (by positivity) (sub_pos.mpr ht)
    have h2 : 0 < 1 - Real.exp (-(k * (t - (b - B₀) ^ 2) + k * (t - (b + B₀) ^ 2))) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
    have hnum : (Real.exp (-(k * (t - (b - B₀) ^ 2))) -
        Real.exp (-(k * (t - (b + B₀) ^ 2)))) *
        (1 - Real.exp (-(k * (t - (b - B₀) ^ 2) + k * (t - (b + B₀) ^ 2)))) < 0 :=
      mul_neg_of_neg_of_pos h1 h2
    have hden : 0 < (1 + Real.exp (-(k * (t - (b - B₀) ^ 2)))) ^ 2 *
        (1 + Real.exp (-(k * (t - (b + B₀) ^ 2)))) ^ 2 := by positivity
    have hpref : 0 < (1 - q) * f * k := mul_pos (mul_pos (sub_pos.mpr hq_lt) hf) hk
    exact mul_neg_of_pos_of_neg hpref (div_neg_of_neg_of_pos hnum hden)

end AttenuationCounterexampleAndRepairs

section NonVacuity

/-- Intended-domain joint non-vacuity witness for Appendix D diversity and attenuation theorems
using Table 2 fitted parameters (`f = 7 / 1000`, `k = 5581 / 1000`), Table 3 belief
`B₀ = 571 / 1000`, `b = 2 / 5`, and `q = 1 / 2`. -/
theorem populationDiversity_nonvacuity_witness :
    let f : ℝ := 7 / 1000
    let k : ℝ := 5581 / 1000
    let b : ℝ := 2 / 5
    let B₀ : ℝ := 571 / 1000
    let q : ℝ := 1 / 2
    let hq0 : (0 : ℝ) ≤ q := by norm_num
    let hq1 : q ≤ 1 := by norm_num
    0 < f ∧ f ≤ 1 ∧ 0 < k ∧ 0 < b * B₀ ∧ q < 1 ∧
      (b, 1 - |b|) ∈ feasibleRegion ∧
      popSharingProb f f k k b (1 - |b|) (partisanPop q hq0 hq1 B₀) <
        popSharingProb f f k k b (1 - |b|) (unimodalPop B₀) := by
  intro f k b B₀ q hq0 hq1
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · rw [mem_feasibleRegion_iff_nonneg]
    norm_num
  · exact popSharingProb_partisan_lt_unimodal (by norm_num) (by norm_num) hq0 hq1
      (by norm_num) (by norm_num)

end NonVacuity

end Papers.arxiv_2106_09586

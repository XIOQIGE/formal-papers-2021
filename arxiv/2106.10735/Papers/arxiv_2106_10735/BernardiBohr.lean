module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasudevarao Allu, Nirupam Ghosh, "Bohr type
   inequality for {C}es\'{a}ro and {B}ernardi integral operator on simply connected domain",
   arXiv:2106.10735, https://arxiv.org/abs/2106.10735. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_10735.BernardiUnit

import Mathlib.Analysis.Complex.AbsMax

/-!
# Sharp Bernardi--Bohr Inequality on Shifted Discs

Formalization of the sharp Bernardi--Bohr theorem on shifted-disc domains $\Omega_{\gamma}$
(Section 2, second theorem, `main.tex`, lines 452--520) from
Vasudevarao Allu and Nirupam Ghosh, *Bohr type inequality for Cesáro and Bernardi integral operator
on simply connected domain* (`arXiv:2106.10735`), proved under standard Lean axioms.

For $\gamma \in [0, 1)$, $\beta > 0$, and $f \in \mathcal{B}(\Omega_{\gamma})$ with
$f(z) = \sum_{n=0}^{\infty} a_n z^n$ in $\mathbb{D}$, the Bernardi majorant series satisfies
$$\sum_{n=0}^{\infty} \frac{|a_n|}{n + \beta} r^n \le \frac{1}{\beta}
  \qquad (0 \le r \le R_{\gamma, \beta}),$$
where $R_{\gamma, \beta} \in (0, 1)$ is the unique positive root of
$\frac{1}{\beta} = \frac{2}{1 + \gamma}\sum_{n=1}^{\infty} \frac{r^n}{n + \beta}$, and
$R_{\gamma, \beta}$ is best possible along $f_{\gamma, a}(z) = \psi_a((1 - \gamma) z + \gamma)$ as
$a \to 1^-$.

## Main declarations (`Papers.arxiv_2106_10735`)

- `bernardiShiftedBohrFn`, `bernardiShiftedBohrFn_def`, `bernardiShiftedBohrFn_zero_left`,
  `existsUnique_bernardiShiftedBohrRadius`, `bernardiShiftedBohrRadius`,
  `bernardiShiftedBohrRadius_def`, `bernardiShiftedBohrRadius_mem_Ioo`,
  `bernardiShiftedBohrRadius_spec`, `bernardiShiftedBohrRadius_eq_iff`,
  `bernardiShiftedBohrFn_pos_of_mem_Ioo`, `bernardiShiftedBohrFn_neg_of_mem_Ioo`,
  `shiftedDiscBohrRadius_lt_bernardiShiftedBohrRadius`, `bernardiShiftedBohrRadius_zero`:
  shifted-disc Bernardi--Bohr governing equation, unique root $R_{\gamma, \beta} \in (0, 1)$,
  lower bound $(1 + \gamma) / (3 + \gamma) < R_{\gamma, \beta}$, and $\gamma = 0$ specialization.
- `bernardiMajorant_zero_le_of_shiftedDisc`, `bernardiMajorant_hasSum_le_of_shiftedDisc`,
  `bernardiMajorant_zero_eq_iff_const_unit_of_shiftedDisc`, `bernardiMajorant_shiftedDiscMoebius`,
  `tendsto_bernardiMajorant_shiftedDiscMoebius_sub_div`,
  `exists_isBoundedAnalyticOn_shiftedDisc_inv_lt_bernardiMajorant`,
  `sSup_bernardiMajorant_shiftedDisc_eq`, `exists_nonconst_witness_bernardiShifted`:
  sharp Bernardi--Bohr inequality on $\mathcal{B}(\Omega_{\gamma})$, equality characterization,
  extremal slope at $a \to 1^-$, sharpness of $R_{\gamma, \beta}$, and non-degenerate witness.
-/

public section

namespace Papers.arxiv_2106_10735

open Complex PaperLib.Complex Filter MeasureTheory Metric Set Topology

/-! ### Shifted-disc Bernardi--Bohr theorem (Section 2, second theorem) -/

/-- Governing function for the shifted-disc Bernardi--Bohr radius:
$\Psi_{\gamma, \beta}(x) =
  \frac{1}{\beta} - \frac{2}{1 + \gamma}\sum_{n=1}^{\infty} \frac{x^n}{n + \beta}$. -/
noncomputable def bernardiShiftedBohrFn (γ β x : ℝ) : ℝ :=
  1 / β - 2 / (1 + γ) * ∑' n : ℕ, x ^ (n + 1) / (((n + 1 : ℕ) : ℝ) + β)

/-- Definitional formula for `bernardiShiftedBohrFn`. -/
theorem bernardiShiftedBohrFn_def (γ β : ℝ) :
    bernardiShiftedBohrFn γ β = fun x ↦
      1 / β - 2 / (1 + γ) * ∑' n : ℕ, x ^ (n + 1) / (((n + 1 : ℕ) : ℝ) + β) := by
  rfl

/-- At `γ = 0`, `bernardiShiftedBohrFn 0 β x` coincides with `bernardiUnitBohrFn 0 β x`. -/
theorem bernardiShiftedBohrFn_zero_left (β x : ℝ) :
    bernardiShiftedBohrFn 0 β x = bernardiUnitBohrFn 0 β x := by
  rw [bernardiShiftedBohrFn_def, bernardiUnitBohrFn_def]
  simp only [add_zero, div_one, pow_zero, Nat.cast_zero, zero_add]

private lemma continuousOn_bernardiShiftedBohrFn {γ β : ℝ} (hβ : 0 < β) :
    ContinuousOn (bernardiShiftedBohrFn γ β) (Set.Ico 0 1) := by
  have h0 : 0 < ((0 : ℕ) : ℝ) + β := by simpa using hβ
  intro x hx
  have hrew : bernardiShiftedBohrFn γ β = fun y ↦
      1 / β - 2 / (1 + γ) * ∑' n : ℕ, y ^ (n + 1) / (((0 + n + 1 : ℕ) : ℝ) + β) := by
    ext y; dsimp only [bernardiShiftedBohrFn]; simp only [Nat.zero_add]
  rw [hrew]
  obtain ⟨ρ, hρx, hρ1⟩ := exists_between hx.2
  have hρ0 : 0 < ρ := hx.1.trans_lt hρx
  have hunif : TendstoUniformlyOn
      (fun N : ℕ ↦ fun y : ℝ ↦ ∑ k ∈ Finset.range N, y ^ (k + 1) / (((0 + k + 1 : ℕ) : ℝ) + β))
      (fun y : ℝ ↦ ∑' k : ℕ, y ^ (k + 1) / (((0 + k + 1 : ℕ) : ℝ) + β))
      atTop (Set.Icc 0 ρ) := by
    refine tendstoUniformlyOn_tsum_nat
      (u := fun k : ℕ ↦ (((0 : ℕ) : ℝ) + β)⁻¹ * ρ ^ k)
      ((summable_geometric_of_lt_one hρ0.le hρ1).mul_left _) fun k y hy ↦ ?_
    have hden : ((0 : ℕ) : ℝ) + β ≤ ((0 + k + 1 : ℕ) : ℝ) + β := by push_cast; linarith
    rw [Real.norm_of_nonneg (div_nonneg (pow_nonneg hy.1 _) (by linarith))]
    calc y ^ (k + 1) / (((0 + k + 1 : ℕ) : ℝ) + β)
        ≤ ρ ^ (k + 1) / (((0 : ℕ) : ℝ) + β) :=
          div_le_div₀ (pow_nonneg hρ0.le _) (pow_le_pow_left₀ hy.1 hy.2 (k + 1)) h0 hden
      _ ≤ ρ ^ k / (((0 : ℕ) : ℝ) + β) :=
          div_le_div_of_nonneg_right (pow_le_pow_of_le_one hρ0.le hρ1.le (Nat.le_succ k)) h0.le
      _ = (((0 : ℕ) : ℝ) + β)⁻¹ * ρ ^ k := by ring
  have hfin_cont : ∀ N : ℕ, ContinuousOn
      (fun y : ℝ ↦ ∑ k ∈ Finset.range N, y ^ (k + 1) / (((0 + k + 1 : ℕ) : ℝ) + β))
      (Set.Icc 0 ρ) := by
    intro N; induction N with
    | zero => simpa using continuousOn_const
    | succ N ih =>
      simp only [Finset.sum_range_succ]
      exact ih.add ((continuous_pow (N + 1)).div_const _).continuousOn
  have hcont_icc : ContinuousOn
      (fun y : ℝ ↦ ∑' k : ℕ, y ^ (k + 1) / (((0 + k + 1 : ℕ) : ℝ) + β)) (Set.Icc 0 ρ) :=
    hunif.continuousOn (Filter.Eventually.of_forall hfin_cont).frequently
  have hnhds : Set.Icc (0 : ℝ) ρ ∈ 𝓝[Set.Ico (0 : ℝ) 1] x :=
    mem_nhdsWithin.mpr ⟨Set.Iio ρ, isOpen_Iio, hρx, fun y hy ↦ ⟨hy.2.1, hy.1.le⟩⟩
  exact ((continuousOn_const.sub (continuousOn_const.mul hcont_icc)) x ⟨hx.1, hρx.le⟩).mono_left
    (le_inf inf_le_left (le_principal_iff.mpr hnhds))

private lemma strictAntiOn_bernardiShiftedBohrFn {γ β : ℝ} (hγ : γ ∈ Set.Ico (0 : ℝ) 1)
    (hβ : 0 < β) : StrictAntiOn (bernardiShiftedBohrFn γ β) (Set.Ico 0 1) := by
  have h0 : 0 < ((0 : ℕ) : ℝ) + β := by simpa using hβ
  have h1pγ : 0 < 1 + γ := by linarith [hγ.1]
  intro x hx y hy hxy; dsimp only [bernardiShiftedBohrFn]
  have hlt0 : ∑' k : ℕ, x ^ (k + 1) / (((0 + k + 1 : ℕ) : ℝ) + β) <
      ∑' k : ℕ, y ^ (k + 1) / (((0 + k + 1 : ℕ) : ℝ) + β) := by
    refine (summable_bernardiUnit_tail h0 hx).tsum_lt_tsum (i := 0) (fun k ↦ ?_) ?_
      (summable_bernardiUnit_tail h0 hy)
    · have hden : 0 < ((0 + k + 1 : ℕ) : ℝ) + β := by push_cast; linarith
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hx.1 hxy.le (k + 1)) hden.le
    · have hden : 0 < ((0 + 0 + 1 : ℕ) : ℝ) + β := by push_cast; linarith
      simp only [zero_add, pow_one]; exact div_lt_div_of_pos_right hxy hden
  have hlt : ∑' n : ℕ, x ^ (n + 1) / (((n + 1 : ℕ) : ℝ) + β) <
      ∑' n : ℕ, y ^ (n + 1) / (((n + 1 : ℕ) : ℝ) + β) := by
    simpa only [Nat.zero_add] using hlt0
  exact sub_lt_sub_left (mul_lt_mul_of_pos_left hlt (div_pos two_pos h1pγ)) _

private lemma exists_bernardiShiftedBohrFn_neg {γ β : ℝ} (hγ : γ ∈ Set.Ico (0 : ℝ) 1)
    (hβ : 0 < β) : ∃ x ∈ Set.Ioo (0 : ℝ) 1, bernardiShiftedBohrFn γ β x < 0 := by
  have h0 : 0 < ((0 : ℕ) : ℝ) + β := by simpa using hβ
  have h1pγ : 0 < 1 + γ := by linarith [hγ.1]
  obtain ⟨x, hx, hneg⟩ := exists_bernardiUnitPsi_neg_general h0 (div_pos two_pos h1pγ)
  refine ⟨x, hx, ?_⟩
  dsimp only [bernardiShiftedBohrFn]
  simpa only [Nat.cast_zero, zero_add] using hneg

/-- For every `γ ∈ [0, 1)` and `β > 0`, there exists a unique `x ∈ (0, 1)` solving
`1 / β = 2 / (1 + γ) * ∑' n : ℕ, x ^ (n + 1) / (n + 1 + β)`. -/
theorem existsUnique_bernardiShiftedBohrRadius {γ β : ℝ} (hγ : γ ∈ Set.Ico (0 : ℝ) 1)
    (hβ : 0 < β) :
    ∃! x ∈ Set.Ioo (0 : ℝ) 1,
      1 / β = 2 / (1 + γ) * ∑' n : ℕ, x ^ (n + 1) / (((n + 1 : ℕ) : ℝ) + β) := by
  obtain ⟨x₁, hx₁, hneg⟩ := exists_bernardiShiftedBohrFn_neg hγ hβ
  have h0 : bernardiShiftedBohrFn γ β 0 = 1 / β := by simp [bernardiShiftedBohrFn]
  have hcont : ContinuousOn (bernardiShiftedBohrFn γ β) (Set.Icc 0 x₁) :=
    (continuousOn_bernardiShiftedBohrFn hβ).mono fun y hy ↦ ⟨hy.1, hy.2.trans_lt hx₁.2⟩
  obtain ⟨r, hr_mem, hr_eq⟩ := intermediate_value_Icc' hx₁.1.le hcont
    ⟨hneg.le, h0 ▸ one_div_nonneg.mpr hβ.le⟩
  have hr0 : 0 < r := by
    by_contra! hr_le
    have hr_zero : r = 0 := le_antisymm hr_le hr_mem.1
    rw [hr_zero, h0] at hr_eq; linarith [one_div_pos.mpr hβ]
  have hr_Ioo : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨hr0, hr_mem.2.trans_lt hx₁.2⟩
  refine ⟨r, ⟨hr_Ioo, ?_⟩, fun y ⟨hy_Ioo, hy⟩ ↦ ?_⟩
  · dsimp only [bernardiShiftedBohrFn] at hr_eq; linarith
  · have hy0 : bernardiShiftedBohrFn γ β y = 0 := by dsimp only [bernardiShiftedBohrFn]; linarith
    exact (strictAntiOn_bernardiShiftedBohrFn hγ hβ).injOn ⟨hy_Ioo.1.le, hy_Ioo.2⟩
      ⟨hr_Ioo.1.le, hr_Ioo.2⟩ (hy0.trans hr_eq.symm)

/-- The shifted-disc Bernardi--Bohr radius $R_{\gamma, \beta}$, defined for $\gamma \in [0, 1)$
and $\beta > 0$ as the unique root in `(0, 1)` of
`1 / β = 2 / (1 + γ) * ∑' n : ℕ, x ^ (n + 1) / (n + 1 + β)`. -/
noncomputable def bernardiShiftedBohrRadius (γ β : ℝ) : ℝ :=
  sSup {x ∈ Set.Ioo (0 : ℝ) 1 |
    1 / β = 2 / (1 + γ) * ∑' n : ℕ, x ^ (n + 1) / (((n + 1 : ℕ) : ℝ) + β)}

/-- Definitional formula for `bernardiShiftedBohrRadius`. -/
theorem bernardiShiftedBohrRadius_def (γ β : ℝ) :
    bernardiShiftedBohrRadius γ β =
      sSup {x ∈ Set.Ioo (0 : ℝ) 1 |
        1 / β = 2 / (1 + γ) * ∑' n : ℕ, x ^ (n + 1) / (((n + 1 : ℕ) : ℝ) + β)} := by
  rfl

private lemma bernardiShiftedBohrRadius_eq_choose {γ β : ℝ} (hγ : γ ∈ Set.Ico (0 : ℝ) 1)
    (hβ : 0 < β) :
    bernardiShiftedBohrRadius γ β = (existsUnique_bernardiShiftedBohrRadius hγ hβ).choose := by
  have huniq := existsUnique_bernardiShiftedBohrRadius hγ hβ
  have hset : {x ∈ Set.Ioo (0 : ℝ) 1 |
      1 / β = 2 / (1 + γ) * ∑' n : ℕ, x ^ (n + 1) / (((n + 1 : ℕ) : ℝ) + β)} = {huniq.choose} :=
    Set.eq_singleton_iff_unique_mem.mpr ⟨huniq.choose_spec.1, fun y hy ↦ huniq.choose_spec.2 y hy⟩
  rw [bernardiShiftedBohrRadius, hset, csSup_singleton]

/-- For `γ ∈ [0, 1)` and `β > 0`, `bernardiShiftedBohrRadius γ β` lies in `(0, 1)`. -/
theorem bernardiShiftedBohrRadius_mem_Ioo {γ β : ℝ} (hγ : γ ∈ Set.Ico (0 : ℝ) 1) (hβ : 0 < β) :
    bernardiShiftedBohrRadius γ β ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [bernardiShiftedBohrRadius_eq_choose hγ hβ]
  exact (existsUnique_bernardiShiftedBohrRadius hγ hβ).choose_spec.1.1

/-- Defining transcendental equation for `bernardiShiftedBohrRadius γ β`. -/
theorem bernardiShiftedBohrRadius_spec {γ β : ℝ} (hγ : γ ∈ Set.Ico (0 : ℝ) 1) (hβ : 0 < β) :
    1 / β = 2 / (1 + γ) *
      ∑' n : ℕ, bernardiShiftedBohrRadius γ β ^ (n + 1) / (((n + 1 : ℕ) : ℝ) + β) := by
  rw [bernardiShiftedBohrRadius_eq_choose hγ hβ]
  exact (existsUnique_bernardiShiftedBohrRadius hγ hβ).choose_spec.1.2

private lemma bernardiShiftedBohrFn_bernardiShiftedBohrRadius {γ β : ℝ}
    (hγ : γ ∈ Set.Ico (0 : ℝ) 1) (hβ : 0 < β) :
    bernardiShiftedBohrFn γ β (bernardiShiftedBohrRadius γ β) = 0 := by
  dsimp only [bernardiShiftedBohrFn]; linarith [bernardiShiftedBohrRadius_spec hγ hβ]

/-- Characterization of `bernardiShiftedBohrRadius γ β` on `(0, 1)`. -/
theorem bernardiShiftedBohrRadius_eq_iff {γ β : ℝ} (hγ : γ ∈ Set.Ico (0 : ℝ) 1) (hβ : 0 < β)
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    x = bernardiShiftedBohrRadius γ β ↔
      1 / β = 2 / (1 + γ) * ∑' n : ℕ, x ^ (n + 1) / (((n + 1 : ℕ) : ℝ) + β) := by
  refine ⟨fun h ↦ h ▸ bernardiShiftedBohrRadius_spec hγ hβ, fun heq ↦ ?_⟩
  rw [bernardiShiftedBohrRadius_eq_choose hγ hβ]
  exact (existsUnique_bernardiShiftedBohrRadius hγ hβ).choose_spec.2 x ⟨hx, heq⟩

/-- On `[0, bernardiShiftedBohrRadius γ β)`, `bernardiShiftedBohrFn γ β` is strictly positive. -/
theorem bernardiShiftedBohrFn_pos_of_mem_Ioo {γ β : ℝ} (hγ : γ ∈ Set.Ico (0 : ℝ) 1) (hβ : 0 < β)
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) (bernardiShiftedBohrRadius γ β)) :
    0 < bernardiShiftedBohrFn γ β x := by
  have hR := bernardiShiftedBohrRadius_mem_Ioo hγ hβ
  rw [← bernardiShiftedBohrFn_bernardiShiftedBohrRadius hγ hβ]
  exact strictAntiOn_bernardiShiftedBohrFn hγ hβ ⟨hx.1.le, hx.2.trans hR.2⟩ ⟨hR.1.le, hR.2⟩ hx.2

/-- On `(bernardiShiftedBohrRadius γ β, 1)`, `bernardiShiftedBohrFn γ β` is strictly negative. -/
theorem bernardiShiftedBohrFn_neg_of_mem_Ioo {γ β : ℝ} (hγ : γ ∈ Set.Ico (0 : ℝ) 1) (hβ : 0 < β)
    {x : ℝ} (hx : x ∈ Set.Ioo (bernardiShiftedBohrRadius γ β) 1) :
    bernardiShiftedBohrFn γ β x < 0 := by
  have hR := bernardiShiftedBohrRadius_mem_Ioo hγ hβ
  rw [← bernardiShiftedBohrFn_bernardiShiftedBohrRadius hγ hβ]
  exact strictAntiOn_bernardiShiftedBohrFn hγ hβ ⟨hR.1.le, hR.2⟩ ⟨hR.1.le.trans hx.1.le, hx.2⟩
    hx.1

/-- Lower bound `(1 + γ) / (3 + γ) < bernardiShiftedBohrRadius γ β` comparing the Bernardi radius
against the Fournier--Ruscheweyh shifted-disc Bohr radius. -/
theorem shiftedDiscBohrRadius_lt_bernardiShiftedBohrRadius {γ β : ℝ}
    (hγ : γ ∈ Set.Ico (0 : ℝ) 1) (hβ : 0 < β) :
    (1 + γ) / (3 + γ) < bernardiShiftedBohrRadius γ β := by
  let x₀ : ℝ := (1 + γ) / (3 + γ)
  have hx₀0 : 0 < x₀ := div_pos (by linarith [hγ.1]) (by linarith [hγ.1])
  have hx₀1 : x₀ < 1 := (div_lt_one (by linarith [hγ.1])).mpr (by linarith [hγ.1])
  have h0 : 0 < ((0 : ℕ) : ℝ) + β := by simpa using hβ
  have hsum_lt : ∑' n : ℕ, x₀ ^ (n + 1) / (((n + 1 : ℕ) : ℝ) + β) <
      ∑' n : ℕ, x₀ ^ (n + 1) / β := by
    have hs1 : Summable (fun n : ℕ ↦ x₀ ^ (n + 1) / (((n + 1 : ℕ) : ℝ) + β)) := by
      simpa only [Nat.zero_add] using summable_bernardiUnit_tail h0 ⟨hx₀0.le, hx₀1⟩
    have hs2 : Summable (fun n : ℕ ↦ x₀ ^ (n + 1) / β) :=
      ((summable_geometric_of_lt_one hx₀0.le hx₀1).mul_left x₀).div_const β |>.congr fun n ↦ by
        rw [pow_succ']
    refine hs1.tsum_lt_tsum (i := 0) (fun n ↦ ?_) ?_ hs2
    · have hden : β ≤ ((n + 1 : ℕ) : ℝ) + β := by push_cast; linarith
      exact div_le_div_of_nonneg_left (pow_nonneg hx₀0.le _) hβ hden
    · have hden : β < ((0 + 1 : ℕ) : ℝ) + β := by push_cast; linarith
      exact div_lt_div_of_pos_left (pow_pos hx₀0 _) hβ hden
  have hgeom : ∑' n : ℕ, x₀ ^ (n + 1) / β = (1 + γ) / (2 * β) := by
    have hg := ((hasSum_geometric_of_lt_one hx₀0.le hx₀1).mul_left x₀).div_const β
    have htsum : ∑' n : ℕ, x₀ ^ (n + 1) / β = x₀ * (1 - x₀)⁻¹ / β := by
      rw [← hg.tsum_eq]; congr 1 with n; rw [pow_succ']
    rw [htsum]; dsimp only [x₀]; field_simp [hβ.ne', (show 3 + γ ≠ 0 by linarith [hγ.1])]; ring
  have hfn_pos : 0 < bernardiShiftedBohrFn γ β x₀ := by
    dsimp only [bernardiShiftedBohrFn]
    have h1pγ : 0 < 1 + γ := by linarith [hγ.1]
    have hmul : 2 / (1 + γ) * ∑' n : ℕ, x₀ ^ (n + 1) / (((n + 1 : ℕ) : ℝ) + β) < 1 / β := by
      calc 2 / (1 + γ) * ∑' n : ℕ, x₀ ^ (n + 1) / (((n + 1 : ℕ) : ℝ) + β)
          < 2 / (1 + γ) * ((1 + γ) / (2 * β)) :=
            mul_lt_mul_of_pos_left (hgeom ▸ hsum_lt) (div_pos two_pos h1pγ)
        _ = 1 / β := by field_simp [h1pγ.ne', hβ.ne']
    linarith
  have hR := bernardiShiftedBohrRadius_mem_Ioo hγ hβ
  rw [← bernardiShiftedBohrFn_bernardiShiftedBohrRadius hγ hβ] at hfn_pos
  exact (strictAntiOn_bernardiShiftedBohrFn hγ hβ).lt_iff_gt ⟨hR.1.le, hR.2⟩ ⟨hx₀0.le, hx₀1⟩ |>.mp
    hfn_pos

/-- At `γ = 0`, `bernardiShiftedBohrRadius 0 β` equals `bernardiUnitBohrRadius 0 β`. -/
@[simp]
theorem bernardiShiftedBohrRadius_zero {β : ℝ} (hβ : 0 < β) :
    bernardiShiftedBohrRadius 0 β = bernardiUnitBohrRadius 0 β := by
  have h0 : 0 < ((0 : ℕ) : ℝ) + β := by simpa using hβ
  have hR0 := bernardiUnitBohrRadius_mem_Ioo h0
  symm; rw [bernardiShiftedBohrRadius_eq_iff ⟨le_rfl, zero_lt_one⟩ hβ hR0]
  have hspec := bernardiUnitBohrRadius_spec h0
  rw [← bernardiShiftedBohrFn_zero_left] at hspec
  dsimp only [bernardiShiftedBohrFn] at hspec; linarith

/-- Sharp Bernardi--Bohr inequality on `shiftedDisc γ` (Section 2, second theorem): for
`γ ∈ [0, 1)`, `β > 0`, `f ∈ ℬ(shiftedDisc γ)`, and `r ∈ [0, bernardiShiftedBohrRadius γ β]`,
`bernardiMajorant 0 β f r ≤ 1 / β`. -/
theorem bernardiMajorant_zero_le_of_shiftedDisc {γ β : ℝ} (hγ : γ ∈ Set.Ico (0 : ℝ) 1)
    (hβ : 0 < β) {f : ℂ → ℂ} (hf : IsBoundedAnalyticOn (shiftedDisc γ) f)
    {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) (bernardiShiftedBohrRadius γ β)) :
    bernardiMajorant 0 β f r ≤ 1 / β := by
  rcases eq_or_lt_of_le hr.1 with rfl | hr₀
  · rw [bernardiMajorant_zero_zero]
    exact div_le_div_of_nonneg_right (hf.norm_le_one (zero_mem_shiftedDisc hγ)) hβ.le
  · have hR := bernardiShiftedBohrRadius_mem_Ioo hγ hβ
    have hr₁ : r < 1 := hr.2.trans_lt hR.2
    have h0 : 0 < ((0 : ℕ) : ℝ) + β := by simpa using hβ
    have hf_ball : IsBoundedAnalyticOn (Metric.ball 0 1) f := hf.mono (ball_subset_shiftedDisc hγ)
    have ha_le : ‖f 0‖ ≤ 1 := hf.norm_le_one (zero_mem_shiftedDisc hγ)
    set a : ℝ := ‖f 0‖
    have hsum := summable_bernardiMajorant h0 hf_ball.differentiableOn ⟨hr₀.le, hr₁⟩
    have hshift := (hasSum_nat_add_iff' 1).mpr hsum.hasSum
    rw [Finset.sum_range_one] at hshift
    simp only [zero_add, pow_zero, mul_one, Nat.cast_zero, taylorCoeffZero_zero] at hshift
    have h1pγ : 0 < 1 + γ := by linarith [hγ.1]
    have htail_bound : Summable (fun n : ℕ ↦
        (1 - a ^ 2) / (1 + γ) * (r ^ (n + 1) / (((n + 1 : ℕ) : ℝ) + β))) := by
      have h1 : Summable (fun n : ℕ ↦ r ^ (n + 1) / (((n + 1 : ℕ) : ℝ) + β)) := by
        simpa only [Nat.zero_add] using summable_bernardiUnit_tail h0 ⟨hr₀.le, hr₁⟩
      exact h1.mul_left ((1 - a ^ 2) / (1 + γ))
    have htail_le : ∑' n : ℕ, ‖taylorCoeffZero f (n + 1 + 0)‖ /
        (((n + 1 + 0 : ℕ) : ℝ) + β) * r ^ (n + 1 + 0) ≤
        ∑' n : ℕ, (1 - a ^ 2) / (1 + γ) * (r ^ (n + 1) / (((n + 1 : ℕ) : ℝ) + β)) := by
      refine hshift.summable.tsum_le_tsum (fun n ↦ ?_) htail_bound
      have hden : 0 < ((n + 1 : ℕ) : ℝ) + β := by push_cast; linarith
      simp only [Nat.add_zero]
      have hcn := hf.norm_taylorCoeffZero_le_div_one_add hγ (Nat.succ_pos n)
      calc ‖taylorCoeffZero f (n + 1)‖ / (((n + 1 : ℕ) : ℝ) + β) * r ^ (n + 1)
          ≤ ((1 - a ^ 2) / (1 + γ)) / (((n + 1 : ℕ) : ℝ) + β) * r ^ (n + 1) := by gcongr
        _ = (1 - a ^ 2) / (1 + γ) * (r ^ (n + 1) / (((n + 1 : ℕ) : ℝ) + β)) := by ring
    have hbern_eq : bernardiMajorant 0 β f r = a / β +
        ∑' n : ℕ, ‖taylorCoeffZero f (n + 1 + 0)‖ /
          (((n + 1 + 0 : ℕ) : ℝ) + β) * r ^ (n + 1 + 0) := by
      have h1 := hshift.tsum_eq
      have h0_sum : ∑' b : ℕ, ‖taylorCoeffZero f (b + 0)‖ / (((b + 0 : ℕ) : ℝ) + β) * r ^ (b + 0) =
          bernardiMajorant 0 β f r := by rw [bernardiMajorant_def]
      rw [h0_sum] at h1
      linarith [eq_sub_iff_add_eq.mp h1]
    have hfn_nonneg : 0 ≤ bernardiShiftedBohrFn γ β r := by
      rcases eq_or_lt_of_le hr.2 with rfl | hlt
      · exact (bernardiShiftedBohrFn_bernardiShiftedBohrRadius hγ hβ).ge
      · exact (bernardiShiftedBohrFn_pos_of_mem_Ioo hγ hβ ⟨hr₀, hlt⟩).le
    have htail_rhs : ∑' n : ℕ, (1 - a ^ 2) / (1 + γ) * (r ^ (n + 1) / (((n + 1 : ℕ) : ℝ) + β)) =
        (1 - a ^ 2) / (1 + γ) * ∑' n : ℕ, r ^ (n + 1) / (((n + 1 : ℕ) : ℝ) + β) := tsum_mul_left
    have ha_nonneg : 0 ≤ 1 - a := sub_nonneg.mpr ha_le
    have hsum_nonneg : 0 ≤ ∑' n : ℕ, r ^ (n + 1) / (((n + 1 : ℕ) : ℝ) + β) :=
      tsum_nonneg fun n ↦ div_nonneg (pow_nonneg hr₀.le _) (by push_cast; linarith)
    have h1pa : (1 + a) / (1 + γ) ≤ 2 / (1 + γ) :=
      div_le_div_of_nonneg_right (by linarith) h1pγ.le
    have hfactor : a / β +
        (1 - a ^ 2) / (1 + γ) * ∑' n : ℕ, r ^ (n + 1) / (((n + 1 : ℕ) : ℝ) + β) - 1 / β =
        -(1 - a) * (1 / β - (1 + a) / (1 + γ) *
          ∑' n : ℕ, r ^ (n + 1) / (((n + 1 : ℕ) : ℝ) + β)) := by ring
    have hbracket : bernardiShiftedBohrFn γ β r ≤
        1 / β - (1 + a) / (1 + γ) * ∑' n : ℕ, r ^ (n + 1) / (((n + 1 : ℕ) : ℝ) + β) := by
      dsimp only [bernardiShiftedBohrFn]; nlinarith
    rw [hbern_eq]; nlinarith [htail_le, htail_rhs, hfactor, hbracket, hfn_nonneg]

/-- Explicit power-series formulation of the shifted-disc Bernardi--Bohr inequality: if
`γ ∈ [0, 1)`, `β > 0`, `f ∈ ℬ(shiftedDisc γ)`, and `f z = ∑' n, a n * z ^ n` on
`Metric.ball (0 : ℂ) 1`, then `∑' n, ‖a n‖ / ((n : ℝ) + β) * r ^ n ≤ 1 / β` for every
`r ∈ [0, bernardiShiftedBohrRadius γ β]`. -/
theorem bernardiMajorant_hasSum_le_of_shiftedDisc {γ β : ℝ} (hγ : γ ∈ Set.Ico (0 : ℝ) 1)
    (hβ : 0 < β) {f : ℂ → ℂ} (hf : IsBoundedAnalyticOn (shiftedDisc γ) f)
    {a : ℕ → ℂ} (hsum : ∀ z ∈ Metric.ball 0 1, HasSum (fun n : ℕ ↦ a n * z ^ n) (f z))
    {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) (bernardiShiftedBohrRadius γ β)) :
    (∑' n : ℕ, ‖a n‖ / ((n : ℝ) + β) * r ^ n) ≤ 1 / β := by
  have hcoeff := taylorCoeffZero_eq_of_hasSum_on_ball hsum
  have heq : (∑' n : ℕ, ‖a n‖ / ((n : ℝ) + β) * r ^ n) = bernardiMajorant 0 β f r := by
    rw [bernardiMajorant_def]; congr 1 with n; simp [hcoeff n]
  rw [heq]; exact bernardiMajorant_zero_le_of_shiftedDisc hγ hβ hf hr

/-- Equality characterization in the shifted-disc Bernardi--Bohr inequality: for `γ ∈ [0, 1)`,
`β > 0`, `f ∈ ℬ(shiftedDisc γ)`, and `r ∈ (0, bernardiShiftedBohrRadius γ β]`,
`bernardiMajorant 0 β f r = 1 / β` holds if and only if `f` is a unimodular constant on
`shiftedDisc γ`. -/
theorem bernardiMajorant_zero_eq_iff_const_unit_of_shiftedDisc {γ β : ℝ}
    (hγ : γ ∈ Set.Ico (0 : ℝ) 1) (hβ : 0 < β) {f : ℂ → ℂ}
    (hf : IsBoundedAnalyticOn (shiftedDisc γ) f)
    {r : ℝ} (hr : r ∈ Set.Ioc (0 : ℝ) (bernardiShiftedBohrRadius γ β)) :
    bernardiMajorant 0 β f r = 1 / β ↔
      ∃ c : ℂ, ‖c‖ = 1 ∧ Set.EqOn f (Function.const ℂ c) (shiftedDisc γ) := by
  have hR := bernardiShiftedBohrRadius_mem_Ioo hγ hβ
  have hr₁ : r < 1 := hr.2.trans_lt hR.2
  have h0 : 0 < ((0 : ℕ) : ℝ) + β := by simpa using hβ
  have hf_ball : IsBoundedAnalyticOn (Metric.ball 0 1) f := hf.mono (ball_subset_shiftedDisc hγ)
  constructor
  · intro heq
    have ha_eq : ‖f 0‖ = 1 := by
      by_contra hne
      have ha_lt : ‖f 0‖ < 1 := lt_of_le_of_ne (hf.norm_le_one (zero_mem_shiftedDisc hγ)) hne
      set a : ℝ := ‖f 0‖
      have h1pγ : 0 < 1 + γ := by linarith [hγ.1]
      have hsum := summable_bernardiMajorant h0 hf_ball.differentiableOn ⟨hr.1.le, hr₁⟩
      have hshift := (hasSum_nat_add_iff' 1).mpr hsum.hasSum
      rw [Finset.sum_range_one] at hshift
      simp only [zero_add, pow_zero, mul_one, Nat.cast_zero, taylorCoeffZero_zero] at hshift
      have htail_bound : Summable (fun n : ℕ ↦
          (1 - a ^ 2) / (1 + γ) * (r ^ (n + 1) / (((n + 1 : ℕ) : ℝ) + β))) := by
        have h1 : Summable (fun n : ℕ ↦ r ^ (n + 1) / (((n + 1 : ℕ) : ℝ) + β)) := by
          simpa only [Nat.zero_add] using summable_bernardiUnit_tail h0 ⟨hr.1.le, hr₁⟩
        exact h1.mul_left ((1 - a ^ 2) / (1 + γ))
      have htail_le : ∑' n : ℕ, ‖taylorCoeffZero f (n + 1 + 0)‖ /
          (((n + 1 + 0 : ℕ) : ℝ) + β) * r ^ (n + 1 + 0) ≤
          (1 - a ^ 2) / (1 + γ) * ∑' n : ℕ, r ^ (n + 1) / (((n + 1 : ℕ) : ℝ) + β) := by
        rw [← tsum_mul_left]
        refine hshift.summable.tsum_le_tsum (fun n ↦ ?_) htail_bound
        have hden : 0 < ((n + 1 : ℕ) : ℝ) + β := by push_cast; linarith
        simp only [Nat.add_zero]
        have hcn := hf.norm_taylorCoeffZero_le_div_one_add hγ (Nat.succ_pos n)
        have hr1_nonneg : 0 ≤ r ^ (n + 1) := pow_nonneg hr.1.le _
        calc ‖taylorCoeffZero f (n + 1)‖ / (((n + 1 : ℕ) : ℝ) + β) * r ^ (n + 1)
            ≤ ((1 - a ^ 2) / (1 + γ)) / (((n + 1 : ℕ) : ℝ) + β) * r ^ (n + 1) := by gcongr
          _ = (1 - a ^ 2) / (1 + γ) * (r ^ (n + 1) / (((n + 1 : ℕ) : ℝ) + β)) := by ring
      have hbern_eq : bernardiMajorant 0 β f r = a / β +
          ∑' n : ℕ, ‖taylorCoeffZero f (n + 1 + 0)‖ /
            (((n + 1 + 0 : ℕ) : ℝ) + β) * r ^ (n + 1 + 0) := by
        have h1 := hshift.tsum_eq
        have h0_sum : ∑' b : ℕ, ‖taylorCoeffZero f (b + 0)‖ /
            (((b + 0 : ℕ) : ℝ) + β) * r ^ (b + 0) = bernardiMajorant 0 β f r := by
          rw [bernardiMajorant_def]
        rw [h0_sum] at h1
        linarith [eq_sub_iff_add_eq.mp h1]
      have hsum_pos : 0 < ∑' n : ℕ, r ^ (n + 1) / (((n + 1 : ℕ) : ℝ) + β) := by
        have hs1 : Summable (fun n : ℕ ↦ r ^ (n + 1) / (((n + 1 : ℕ) : ℝ) + β)) := by
          simpa only [Nat.zero_add] using summable_bernardiUnit_tail h0 ⟨hr.1.le, hr₁⟩
        exact lt_of_lt_of_le (div_pos (pow_pos hr.1 1) (by push_cast; linarith))
          (hs1.le_tsum 0 fun k _ ↦ div_nonneg (pow_nonneg hr.1.le _) (by push_cast; linarith))
      have hfn_nonneg : 0 ≤ bernardiShiftedBohrFn γ β r := by
        rcases eq_or_lt_of_le hr.2 with rfl | hlt
        · exact (bernardiShiftedBohrFn_bernardiShiftedBohrRadius hγ hβ).ge
        · exact (bernardiShiftedBohrFn_pos_of_mem_Ioo hγ hβ ⟨hr.1, hlt⟩).le
      have h1pa_lt : (1 + a) / (1 + γ) < 2 / (1 + γ) :=
        div_lt_div_of_pos_right (by linarith) h1pγ
      have hbracket_pos : 0 < 1 / β - (1 + a) / (1 + γ) *
          ∑' n : ℕ, r ^ (n + 1) / (((n + 1 : ℕ) : ℝ) + β) := by
        dsimp only [bernardiShiftedBohrFn] at hfn_nonneg; nlinarith
      have hfactor : a / β +
          (1 - a ^ 2) / (1 + γ) * ∑' n : ℕ, r ^ (n + 1) / (((n + 1 : ℕ) : ℝ) + β) - 1 / β =
          -(1 - a) * (1 / β - (1 + a) / (1 + γ) *
            ∑' n : ℕ, r ^ (n + 1) / (((n + 1 : ℕ) : ℝ) + β)) := by ring
      nlinarith [sub_pos.mpr ha_lt, hbracket_pos, hfactor, htail_le, hbern_eq, heq]
    have hmax : IsMaxOn (norm ∘ f) (shiftedDisc γ) 0 :=
      fun z hz ↦ (hf.norm_le_one hz).trans_eq ha_eq.symm
    exact ⟨f 0, ha_eq, Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
      (convex_shiftedDisc γ).isPreconnected (isOpen_shiftedDisc γ) hf.differentiableOn
      (zero_mem_shiftedDisc hγ) hmax⟩
  · rintro ⟨c, hc, hconst⟩
    have hcoeff : ∀ k : ℕ, taylorCoeffZero f k = if k = 0 then c else 0 := by
      intro k
      refine taylorCoeffZero_eq_of_hasSum_on_ball (a := fun n ↦ if n = 0 then c else 0)
        (fun w hw ↦ ?_) k
      rw [hconst (ball_subset_shiftedDisc hγ hw), Function.const_apply]
      simpa using hasSum_single (f := fun n : ℕ ↦ (if n = 0 then c else 0) * w ^ n) 0
        fun n hn ↦ by simp [hn]
    rw [bernardiMajorant_def]
    refine (tsum_eq_single 0 fun n hn ↦ by simp [hcoeff n, hn]).trans ?_
    simp [hcoeff 0, hc]

/-- Closed-form Bernardi majorant of `shiftedDiscMoebius γ a` for `γ ∈ [0, 1)`, `a ∈ (γ, 1)`,
`β > 0`, and `r ∈ [0, 1)`. -/
theorem bernardiMajorant_shiftedDiscMoebius {γ β a r : ℝ} (hγ : γ ∈ Set.Ico (0 : ℝ) 1)
    (hβ : 0 < β) (ha : a ∈ Set.Ioo γ 1) (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    bernardiMajorant 0 β (shiftedDiscMoebius γ a) r =
      (a - γ) / ((1 - a * γ) * β) +
        (1 - a ^ 2) / (a * (1 - a * γ)) *
          ∑' n : ℕ, ((a * (1 - γ) / (1 - a * γ)) * r) ^ (n + 1) / (((n + 1 : ℕ) : ℝ) + β) := by
  have ha0 : 0 < a := hγ.1.trans_lt ha.1
  have habs : |a| < 1 := by rw [abs_of_pos ha0]; exact ha.2
  have hden : 0 < 1 - a * γ := by nlinarith [hγ.1, hγ.2, ha0, ha.2]
  have h0 : 0 < ((0 : ℕ) : ℝ) + β := by simpa using hβ
  have hsum := summable_bernardiMajorant h0
    ((isBoundedAnalyticOn_shiftedDiscMoebius hγ habs).mono
      (ball_subset_shiftedDisc hγ)).differentiableOn
    hr
  have hshift := (hasSum_nat_add_iff' 1).mpr hsum.hasSum
  rw [Finset.sum_range_one] at hshift
  simp only [zero_add, pow_zero, mul_one, Nat.cast_zero] at hshift
  have h0_val : ‖taylorCoeffZero (shiftedDiscMoebius γ a) 0‖ / β =
      (a - γ) / ((1 - a * γ) * β) := by
    have h0_nonneg : 0 ≤ (a - γ) / (1 - a * γ) := div_nonneg (sub_pos.mpr ha.1).le hden.le
    rw [taylorCoeffZero_shiftedDiscMoebius_zero, norm_real, Real.norm_of_nonneg h0_nonneg,
      div_div]
  have htail_val : ∑' n : ℕ, ‖taylorCoeffZero (shiftedDiscMoebius γ a) (n + 1 + 0)‖ /
      (((n + 1 + 0 : ℕ) : ℝ) + β) * r ^ (n + 1 + 0) =
      (1 - a ^ 2) / (a * (1 - a * γ)) *
        ∑' n : ℕ, ((a * (1 - γ) / (1 - a * γ)) * r) ^ (n + 1) / (((n + 1 : ℕ) : ℝ) + β) := by
    rw [← tsum_mul_left]; congr 1 with n
    simp only [Nat.add_zero]
    have hd : ((n + 1 : ℕ) : ℝ) + β ≠ 0 := by push_cast; linarith
    rw [norm_taylorCoeffZero_shiftedDiscMoebius_succ hγ habs n, abs_of_pos ha0,
      pow_succ (a * (1 - γ) / (1 - a * γ) * r) n, mul_pow, pow_succ r n]
    generalize (a * (1 - γ) / (1 - a * γ)) ^ n = p
    generalize r ^ n = q
    generalize ((n + 1 : ℕ) : ℝ) + β = d at hd ⊢
    field_simp [ha0.ne', hden.ne', hd]
  have h1 := hshift.tsum_eq
  have h0_sum : ∑' b : ℕ, ‖taylorCoeffZero (shiftedDiscMoebius γ a) (b + 0)‖ /
      (((b + 0 : ℕ) : ℝ) + β) * r ^ (b + 0) =
      bernardiMajorant 0 β (shiftedDiscMoebius γ a) r := by rw [bernardiMajorant_def]
  rw [h0_sum, h0_val, htail_val] at h1
  linarith [eq_sub_iff_add_eq.mp h1]

/-- Boundary slope as `a → 1⁻` of the Bernardi majorant excess for `shiftedDiscMoebius γ a`:
$$\lim_{a \to 1^-} \frac{B_{f_{\gamma, a}, \beta}(r) - 1 / \beta}{1 - a} =
  -\frac{1 + \gamma}{1 - \gamma} \Psi_{\gamma, \beta}(r).$$ -/
theorem tendsto_bernardiMajorant_shiftedDiscMoebius_sub_div {γ β r : ℝ}
    (hγ : γ ∈ Set.Ico (0 : ℝ) 1) (hβ : 0 < β) (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    Tendsto
      (fun a : ℝ ↦ (bernardiMajorant 0 β (shiftedDiscMoebius γ a) r - 1 / β) / (1 - a))
      (𝓝[<] 1) (𝓝 (-(1 + γ) / (1 - γ) * bernardiShiftedBohrFn γ β r)) := by
  have h1mγ : 0 < 1 - γ := sub_pos.mpr hγ.2
  have h1pγ : 0 < 1 + γ := by linarith [hγ.1]
  have h0 : 0 < ((0 : ℕ) : ℝ) + β := by simpa using hβ
  let c : ℝ → ℝ := fun a ↦ a * (1 - γ) / (1 - a * γ)
  let S : ℝ → ℝ := fun a ↦ ∑' n : ℕ, (c a) ^ (n + 1) * (r ^ (n + 1) / (((n + 1 : ℕ) : ℝ) + β))
  have hc_bounds : ∀ a ∈ Set.Icc (0 : ℝ) 1, 0 ≤ c a ∧ c a ≤ 1 := by
    intro a ha
    have hden : 0 < 1 - a * γ := by nlinarith [hγ.1, hγ.2, ha.1, ha.2]
    dsimp only [c]
    exact ⟨div_nonneg (mul_nonneg ha.1 h1mγ.le) hden.le,
      (div_le_one hden).mpr (by nlinarith [hγ.1, ha.2])⟩
  have hS_cont : ContinuousOn S (Set.Icc 0 1) := by
    have hunif : TendstoUniformlyOn
        (fun N : ℕ ↦ fun a : ℝ ↦
          ∑ n ∈ Finset.range N, (c a) ^ (n + 1) * (r ^ (n + 1) / (((n + 1 : ℕ) : ℝ) + β)))
        S atTop (Set.Icc 0 1) := by
      have hmaj : Summable (fun n : ℕ ↦ r ^ (n + 1) / (((n + 1 : ℕ) : ℝ) + β)) := by
        simpa only [Nat.zero_add] using summable_bernardiUnit_tail h0 hr
      refine tendstoUniformlyOn_tsum_nat hmaj fun n a ha ↦ ?_
      have hden : 0 < ((n + 1 : ℕ) : ℝ) + β := by push_cast; linarith
      obtain ⟨hc0, hc1⟩ := hc_bounds a ha
      rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hc0 _)
        (div_nonneg (pow_nonneg hr.1 _) hden.le))]
      exact mul_le_of_le_one_left (div_nonneg (pow_nonneg hr.1 _) hden.le) (pow_le_one₀ hc0 hc1)
    have hc_cont : ContinuousOn c (Set.Icc 0 1) := by
      intro a ha
      have hden : 1 - a * γ ≠ 0 := by nlinarith [hγ.1, hγ.2, ha.1, ha.2]
      exact ((continuousAt_id.mul continuousAt_const).div
        (continuousAt_const.sub (continuousAt_id.mul continuousAt_const)) hden).continuousWithinAt
    have hfin_cont : ∀ N : ℕ, ContinuousOn
        (fun a : ℝ ↦
          ∑ n ∈ Finset.range N, (c a) ^ (n + 1) * (r ^ (n + 1) / (((n + 1 : ℕ) : ℝ) + β)))
        (Set.Icc 0 1) := by
      intro N; induction N with
      | zero => simpa using continuousOn_const
      | succ N ih =>
        simp only [Finset.sum_range_succ]
        exact ih.add ((hc_cont.pow (N + 1)).mul continuousOn_const)
    exact hunif.continuousOn (Filter.Eventually.of_forall hfin_cont).frequently
  have hc_one : c 1 = 1 := by dsimp only [c]; field_simp [h1mγ.ne']
  have hS_one : S 1 = ∑' n : ℕ, r ^ (n + 1) / (((n + 1 : ℕ) : ℝ) + β) := by
    dsimp only [S]; congr 1 with n; rw [hc_one]; simp
  let g : ℝ → ℝ := fun a ↦ -(1 + γ) / ((1 - a * γ) * β) + (1 + a) / (a * (1 - a * γ)) * S a
  have hg_lim : Tendsto g (𝓝[<] 1) (𝓝 (-(1 + γ) / (1 - γ) * bernardiShiftedBohrFn γ β r)) := by
    have hg_cont : ContinuousWithinAt g (Set.Icc 0 1) 1 := by
      have hden1 : (1 - (1 : ℝ) * γ) * β ≠ 0 := by
        simp only [one_mul]; exact (mul_pos h1mγ hβ).ne'
      have ht1 : ContinuousWithinAt (fun a : ℝ ↦ -(1 + γ) / ((1 - a * γ) * β))
          (Set.Icc 0 1) 1 :=
        (continuousAt_const.div
          ((continuousAt_const.sub (continuousAt_id.mul continuousAt_const)).mul
            continuousAt_const) hden1).continuousWithinAt
      have hden2 : (1 : ℝ) * (1 - (1 : ℝ) * γ) ≠ 0 := by
        simp only [one_mul]; exact h1mγ.ne'
      have ht2 : ContinuousWithinAt (fun a : ℝ ↦ (1 + a) / (a * (1 - a * γ))) (Set.Icc 0 1) 1 :=
        ((continuousAt_const.add continuousAt_id).div
          (continuousAt_id.mul (continuousAt_const.sub (continuousAt_id.mul continuousAt_const)))
          hden2).continuousWithinAt
      exact ht1.add (ht2.mul (hS_cont 1 ⟨zero_le_one, le_rfl⟩))
    have hnhds : Set.Icc (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) :=
      mem_nhdsWithin.mpr ⟨Set.Ioi 0, isOpen_Ioi, zero_lt_one,
        fun y hy ↦ ⟨le_of_lt hy.1, le_of_lt hy.2⟩⟩
    have ht := hg_cont.tendsto.mono_left (le_inf inf_le_left (le_principal_iff.mpr hnhds))
    have hg1 : g 1 = -(1 + γ) / (1 - γ) * bernardiShiftedBohrFn γ β r := by
      dsimp only [g, bernardiShiftedBohrFn]; rw [hS_one]
      set T : ℝ := ∑' n : ℕ, r ^ (n + 1) / (((n + 1 : ℕ) : ℝ) + β)
      simp only [one_mul, one_div]
      field_simp [h1mγ.ne', hβ.ne']; ring
    rwa [hg1] at ht
  refine hg_lim.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT hγ.2] with a ha
  have ha0 : 0 < a := hγ.1.trans_lt ha.1
  have h1ma : 1 - a ≠ 0 := (sub_pos.mpr ha.2).ne'
  have hden : 1 - a * γ ≠ 0 := by nlinarith [hγ.1, hγ.2, ha0, ha.2]
  have hden' : 1 - γ * a ≠ 0 := by intro h; apply hden; linarith [mul_comm γ a]
  rw [bernardiMajorant_shiftedDiscMoebius hγ hβ ha hr]
  have hS_eq : ∑' n : ℕ, (c a * r) ^ (n + 1) / (((n + 1 : ℕ) : ℝ) + β) = S a := by
    dsimp only [S]; congr 1 with n; rw [mul_pow]; ring
  rw [hS_eq]; dsimp only [g]
  field_simp [ha0.ne', h1ma, hden, hden', hβ.ne']; ring

/-- Sharpness of `bernardiShiftedBohrRadius γ β`: for every `γ ∈ [0, 1)`, `β > 0`, and
`r ∈ (bernardiShiftedBohrRadius γ β, 1)`, there exists `a ∈ (γ, 1)` such that
`shiftedDiscMoebius γ a ∈ ℬ(shiftedDisc γ)` and
`1 / β < bernardiMajorant 0 β (shiftedDiscMoebius γ a) r`. -/
theorem exists_isBoundedAnalyticOn_shiftedDisc_inv_lt_bernardiMajorant {γ β r : ℝ}
    (hγ : γ ∈ Set.Ico (0 : ℝ) 1) (hβ : 0 < β)
    (hr : r ∈ Set.Ioo (bernardiShiftedBohrRadius γ β) 1) :
    ∃ a ∈ Set.Ioo γ 1,
      IsBoundedAnalyticOn (shiftedDisc γ) (shiftedDiscMoebius γ a) ∧
        1 / β < bernardiMajorant 0 β (shiftedDiscMoebius γ a) r := by
  have hR := bernardiShiftedBohrRadius_mem_Ioo hγ hβ
  have hr₀ : 0 < r := hR.1.trans hr.1
  have hlim_pos : 0 < -(1 + γ) / (1 - γ) * bernardiShiftedBohrFn γ β r := by
    have hneg := bernardiShiftedBohrFn_neg_of_mem_Ioo hγ hβ hr
    have hpref : -(1 + γ) / (1 - γ) < 0 :=
      div_neg_of_neg_of_pos (neg_lt_zero.mpr (by linarith [hγ.1])) (sub_pos.mpr hγ.2)
    exact mul_pos_of_neg_of_neg hpref hneg
  have htend := tendsto_bernardiMajorant_shiftedDiscMoebius_sub_div hγ hβ ⟨hr₀.le, hr.2⟩
  have hev : ∀ᶠ a in 𝓝[<] (1 : ℝ), a ∈ Set.Ioo γ 1 ∧
      0 < (bernardiMajorant 0 β (shiftedDiscMoebius γ a) r - 1 / β) / (1 - a) := by
    filter_upwards [Ioo_mem_nhdsLT hγ.2, htend.eventually (Ioi_mem_nhds hlim_pos)] with
      a ha_mem hpos
    exact ⟨ha_mem, hpos⟩
  obtain ⟨a, ha_mem, hpos⟩ := hev.exists
  have hnum_pos : 0 < bernardiMajorant 0 β (shiftedDiscMoebius γ a) r - 1 / β :=
    (div_pos_iff_of_pos_right (sub_pos.mpr ha_mem.2)).mp hpos
  have habs : |a| < 1 := by rw [abs_of_pos (hγ.1.trans_lt ha_mem.1)]; exact ha_mem.2
  exact ⟨a, ha_mem, isBoundedAnalyticOn_shiftedDiscMoebius hγ habs, sub_pos.mp hnum_pos⟩

/-- Supremum characterization of `bernardiShiftedBohrRadius γ β`: for every `γ ∈ [0, 1)` and
`β > 0`, `bernardiShiftedBohrRadius γ β` is the supremum of radii `r ∈ (0, 1)` for which
`bernardiMajorant 0 β f r ≤ 1 / β` holds across all `f ∈ ℬ(shiftedDisc γ)`. -/
theorem sSup_bernardiMajorant_shiftedDisc_eq {γ β : ℝ} (hγ : γ ∈ Set.Ico (0 : ℝ) 1)
    (hβ : 0 < β) :
    sSup {r ∈ Set.Ioo (0 : ℝ) 1 |
      ∀ f, IsBoundedAnalyticOn (shiftedDisc γ) f →
        bernardiMajorant 0 β f r ≤ 1 / β} = bernardiShiftedBohrRadius γ β := by
  let R : ℝ := bernardiShiftedBohrRadius γ β
  have hR : R ∈ Set.Ioo (0 : ℝ) 1 := bernardiShiftedBohrRadius_mem_Ioo hγ hβ
  let S : Set ℝ := {r ∈ Set.Ioo (0 : ℝ) 1 |
    ∀ f, IsBoundedAnalyticOn (shiftedDisc γ) f → bernardiMajorant 0 β f r ≤ 1 / β}
  have hmem : R ∈ S :=
    ⟨hR, fun _ hf ↦ bernardiMajorant_zero_le_of_shiftedDisc hγ hβ hf ⟨hR.1.le, le_rfl⟩⟩
  have hle : ∀ r ∈ S, r ≤ R := fun r hr ↦ by
    by_contra! hgt
    obtain ⟨a, -, hf, hlt⟩ :=
      exists_isBoundedAnalyticOn_shiftedDisc_inv_lt_bernardiMajorant hγ hβ ⟨hgt, hr.1.2⟩
    linarith [hr.2 (shiftedDiscMoebius γ a) hf]
  exact le_antisymm (csSup_le ⟨R, hmem⟩ hle) (le_csSup ⟨R, hle⟩ hmem)

/-- Non-degenerate intended-domain witness for the shifted-disc Bernardi--Bohr theorem:
with `γ = 1 / 2`, `β = 1`, `r = (1 + 1 / 2) / (3 + 1 / 2)`, and
`f = shiftedDiscMoebius (1 / 2) (3 / 4)`, all standing hypotheses hold with `γ ≠ 0`, `0 < r`,
and non-constant `f` (`f 0 ≠ f (1 / 2)`). -/
theorem exists_nonconst_witness_bernardiShifted :
    ∃ (γ β r : ℝ) (f : ℂ → ℂ) (a : ℕ → ℂ),
      γ ∈ Set.Ico (0 : ℝ) 1 ∧ γ ≠ 0 ∧ 0 < β ∧ IsBoundedAnalyticOn (shiftedDisc γ) f ∧
      f 0 ≠ f (1 / 2 : ℂ) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ a n * z ^ n) (f z)) ∧
      r ∈ Set.Icc (0 : ℝ) (bernardiShiftedBohrRadius γ β) ∧ 0 < r ∧
      (∑' n : ℕ, ‖a n‖ / ((n : ℝ) + β) * r ^ n) ≤ 1 / β := by
  have hγ : (1 / 2 : ℝ) ∈ Set.Ico (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have ha : |(3 / 4 : ℝ)| < 1 := by norm_num
  have hf : IsBoundedAnalyticOn (shiftedDisc (1 / 2 : ℝ)) (shiftedDiscMoebius (1 / 2) (3 / 4)) :=
    isBoundedAnalyticOn_shiftedDiscMoebius hγ ha
  have hr_lt : (1 + (1 / 2 : ℝ)) / (3 + (1 / 2 : ℝ)) < bernardiShiftedBohrRadius (1 / 2) 1 :=
    shiftedDiscBohrRadius_lt_bernardiShiftedBohrRadius hγ zero_lt_one
  have hr_mem : (1 + (1 / 2 : ℝ)) / (3 + (1 / 2 : ℝ)) ∈
      Set.Icc (0 : ℝ) (bernardiShiftedBohrRadius (1 / 2) 1) :=
    ⟨by norm_num, hr_lt.le⟩
  have hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun n : ℕ ↦ taylorCoeffZero (shiftedDiscMoebius (1 / 2) (3 / 4)) n * z ^ n)
        (shiftedDiscMoebius (1 / 2) (3 / 4) z) := fun z hz ↦
    hasSum_taylorCoeffZero_mul_pow (hf.mono (ball_subset_shiftedDisc hγ)).differentiableOn hz
  refine ⟨1 / 2, 1, (1 + (1 / 2 : ℝ)) / (3 + (1 / 2 : ℝ)), shiftedDiscMoebius (1 / 2) (3 / 4),
    taylorCoeffZero (shiftedDiscMoebius (1 / 2) (3 / 4)), hγ, by norm_num, zero_lt_one, hf, ?_,
    hsum, hr_mem, by norm_num,
    bernardiMajorant_hasSum_le_of_shiftedDisc hγ zero_lt_one hf hsum hr_mem⟩
  rw [shiftedDiscMoebius_eq, shiftedDiscMoebius_eq]
  norm_num

end Papers.arxiv_2106_10735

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

public import Papers.arxiv_2106_10735.BernardiOp

import Mathlib.Analysis.PSeries

/-!
# Unit-Disc Bernardi--Bohr Theorem (Theorem C)

Formalization of the Kumar--Sahoo unit-disc Bernardi--Bohr theorem (Section 1, Theorem C,
``, `main.tex`, lines 317--327) from
Vasudevarao Allu and Nirupam Ghosh, *Bohr type inequality for Cesáro and Bernardi integral operator
on simply connected domain* (`arXiv:2106.10735`), proved under standard Lean axioms.

For $m \in \mathbb{N}$, $\beta > -m$, and $f(z) = \sum_{n=m}^{\infty} a_n z^n \in
\mathcal{B}(\mathbb{D})$,
$\sum_{n=m}^{\infty} \frac{|a_n|}{\beta + n} r^n \le \frac{r^m}{m + \beta}$ for
$0 \le r \le R_{m, \beta}$, where $R_{m, \beta} \in (0, 1)$ is the unique positive root of
$\frac{x^m}{m + \beta} - 2 \sum_{n=m+1}^{\infty} \frac{x^n}{n + \beta} = 0$, and $R_{m, \beta}$
cannot be improved.

## Main declarations (`Papers.arxiv_2106_10735`)

- `bernardiUnitBohrFn`, `bernardiUnitBohrFn_def`, `summable_bernardiUnit_tail`,
  `exists_bernardiUnitPsi_neg_general`: governing function and tail summability/divergence.
- `existsUnique_bernardiUnitBohrRadius`, `bernardiUnitBohrRadius`, `bernardiUnitBohrRadius_def`,
  `bernardiUnitBohrRadius_mem_Ioo`, `bernardiUnitBohrRadius_spec`, `bernardiUnitBohrRadius_eq_iff`:
  existence, uniqueness, and characterization of $R_{m, \beta} \in (0, 1)$.
- `bernardiMajorant_le_of_unitDisc`, `bernardiMajorant_hasSum_le_of_unitDisc`,
  `exists_isBoundedAnalyticOn_unitDisc_lt_bernardiMajorant`, `sSup_bernardiMajorant_unitDisc_eq`:
  unit-disc Bernardi--Bohr inequality, explicit power-series form, and sharpness of $R_{m, \beta}$.
-/

public section

namespace Papers.arxiv_2106_10735

open Complex PaperLib.Complex Filter MeasureTheory Metric Set Topology

/-! ### Unit-disc Bernardi--Bohr theorem (Theorem C) -/

/-- Governing function for the unit-disc Bernardi--Bohr radius:
$$\Phi_{m, \beta}(x) =
  \frac{x^m}{m + \beta} - 2 \sum_{k=0}^{\infty} \frac{x^{m + k + 1}}{m + k + 1 + \beta}.$$ -/
noncomputable def bernardiUnitBohrFn (m : ℕ) (β x : ℝ) : ℝ :=
  x ^ m / ((m : ℝ) + β) -
    2 * ∑' k : ℕ, x ^ (m + k + 1) / (((m + k + 1 : ℕ) : ℝ) + β)

/-- Definitional formula for `bernardiUnitBohrFn`. -/
theorem bernardiUnitBohrFn_def (m : ℕ) (β : ℝ) :
    bernardiUnitBohrFn m β = fun x ↦
      x ^ m / ((m : ℝ) + β) -
        2 * ∑' k : ℕ, x ^ (m + k + 1) / (((m + k + 1 : ℕ) : ℝ) + β) := by
  rfl

private noncomputable def bernardiUnitPsi (m : ℕ) (β x : ℝ) : ℝ :=
  1 / ((m : ℝ) + β) - 2 * ∑' k : ℕ, x ^ (k + 1) / (((m + k + 1 : ℕ) : ℝ) + β)

/-- Summability of the shifted Bernardi tail series `∑' k, x ^ (k + 1) / (m + k + 1 + β)` for
`0 < (m : ℝ) + β` and `x ∈ [0, 1)`. -/
theorem summable_bernardiUnit_tail {m : ℕ} {β : ℝ} (hβ : 0 < (m : ℝ) + β) {x : ℝ}
    (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    Summable (fun k : ℕ ↦ x ^ (k + 1) / (((m + k + 1 : ℕ) : ℝ) + β)) := by
  refine Summable.of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_)
    ((summable_geometric_of_lt_one hx.1 hx.2).mul_left (((m : ℝ) + β)⁻¹))
  · have hden : 0 < ((m + k + 1 : ℕ) : ℝ) + β := by push_cast; linarith
    exact div_nonneg (pow_nonneg hx.1 _) hden.le
  · have hden : (m : ℝ) + β ≤ ((m + k + 1 : ℕ) : ℝ) + β := by push_cast; linarith
    calc x ^ (k + 1) / (((m + k + 1 : ℕ) : ℝ) + β)
        ≤ x ^ (k + 1) / ((m : ℝ) + β) := div_le_div_of_nonneg_left (pow_nonneg hx.1 _) hβ hden
      _ ≤ x ^ k / ((m : ℝ) + β) :=
          div_le_div_of_nonneg_right (pow_le_pow_of_le_one hx.1 hx.2.le (Nat.le_succ k)) hβ.le
      _ = ((m : ℝ) + β)⁻¹ * x ^ k := by ring

private lemma bernardiUnitBohrFn_eq_pow_mul {m : ℕ} {β : ℝ} (hβ : 0 < (m : ℝ) + β) {x : ℝ}
    (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    bernardiUnitBohrFn m β x = x ^ m * bernardiUnitPsi m β x := by
  dsimp only [bernardiUnitBohrFn, bernardiUnitPsi]
  have hsum : ∑' k : ℕ, x ^ (m + k + 1) / (((m + k + 1 : ℕ) : ℝ) + β) =
      x ^ m * ∑' k : ℕ, x ^ (k + 1) / (((m + k + 1 : ℕ) : ℝ) + β) := by
    rw [← (summable_bernardiUnit_tail hβ hx).tsum_mul_left]
    congr 1 with k; rw [show m + k + 1 = m + (k + 1) by omega, pow_add]; ring
  rw [hsum]; ring

private lemma continuousOn_bernardiUnitPsi {m : ℕ} {β : ℝ} (hβ : 0 < (m : ℝ) + β) :
    ContinuousOn (bernardiUnitPsi m β) (Set.Ico 0 1) := by
  intro x hx
  obtain ⟨ρ, hρx, hρ1⟩ := exists_between hx.2
  have hρ0 : 0 < ρ := hx.1.trans_lt hρx
  have hunif : TendstoUniformlyOn
      (fun N : ℕ ↦ fun y : ℝ ↦ ∑ k ∈ Finset.range N, y ^ (k + 1) / (((m + k + 1 : ℕ) : ℝ) + β))
      (fun y : ℝ ↦ ∑' k : ℕ, y ^ (k + 1) / (((m + k + 1 : ℕ) : ℝ) + β))
      atTop (Set.Icc 0 ρ) := by
    refine tendstoUniformlyOn_tsum_nat
      ((summable_geometric_of_lt_one hρ0.le hρ1).mul_left (((m : ℝ) + β)⁻¹)) fun k y hy ↦ ?_
    have hden : (m : ℝ) + β ≤ ((m + k + 1 : ℕ) : ℝ) + β := by push_cast; linarith
    rw [Real.norm_of_nonneg (div_nonneg (pow_nonneg hy.1 _) (by linarith))]
    calc y ^ (k + 1) / (((m + k + 1 : ℕ) : ℝ) + β)
        ≤ ρ ^ (k + 1) / ((m : ℝ) + β) :=
          div_le_div₀ (pow_nonneg hρ0.le _) (pow_le_pow_left₀ hy.1 hy.2 (k + 1)) hβ hden
      _ ≤ ρ ^ k / ((m : ℝ) + β) :=
          div_le_div_of_nonneg_right (pow_le_pow_of_le_one hρ0.le hρ1.le (Nat.le_succ k)) hβ.le
      _ = ((m : ℝ) + β)⁻¹ * ρ ^ k := by ring
  have hfin_cont : ∀ N : ℕ, ContinuousOn
      (fun y : ℝ ↦ ∑ k ∈ Finset.range N, y ^ (k + 1) / (((m + k + 1 : ℕ) : ℝ) + β))
      (Set.Icc 0 ρ) := by
    intro N; induction N with
    | zero => simpa using continuousOn_const
    | succ N ih =>
      simp only [Finset.sum_range_succ]
      exact ih.add ((continuous_pow (N + 1)).div_const _).continuousOn
  have hcont_icc : ContinuousOn
      (fun y : ℝ ↦ ∑' k : ℕ, y ^ (k + 1) / (((m + k + 1 : ℕ) : ℝ) + β)) (Set.Icc 0 ρ) :=
    hunif.continuousOn (Filter.Eventually.of_forall hfin_cont).frequently
  have hcont_sub : ContinuousOn (bernardiUnitPsi m β) (Set.Icc 0 ρ) :=
    continuousOn_const.sub (continuousOn_const.mul hcont_icc)
  have hnhds : Set.Icc (0 : ℝ) ρ ∈ 𝓝[Set.Ico (0 : ℝ) 1] x :=
    mem_nhdsWithin.mpr ⟨Set.Iio ρ, isOpen_Iio, hρx, fun y hy ↦ ⟨hy.2.1, hy.1.le⟩⟩
  exact (hcont_sub x ⟨hx.1, hρx.le⟩).mono_left
    (le_inf inf_le_left (le_principal_iff.mpr hnhds))

private lemma strictAntiOn_bernardiUnitPsi {m : ℕ} {β : ℝ} (hβ : 0 < (m : ℝ) + β) :
    StrictAntiOn (bernardiUnitPsi m β) (Set.Ico 0 1) := by
  intro x hx y hy hxy; dsimp only [bernardiUnitPsi]
  have hlt : ∑' k : ℕ, x ^ (k + 1) / (((m + k + 1 : ℕ) : ℝ) + β) <
      ∑' k : ℕ, y ^ (k + 1) / (((m + k + 1 : ℕ) : ℝ) + β) := by
    refine (summable_bernardiUnit_tail hβ hx).tsum_lt_tsum (i := 0) (fun k ↦ ?_) ?_
      (summable_bernardiUnit_tail hβ hy)
    · have hden : 0 < ((m + k + 1 : ℕ) : ℝ) + β := by push_cast; linarith
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hx.1 hxy.le (k + 1)) hden.le
    · have hden : 0 < ((m + 0 + 1 : ℕ) : ℝ) + β := by push_cast; linarith
      simp only [zero_add, pow_one]
      exact div_lt_div_of_pos_right hxy hden
  linarith

/-- For every `m : ℕ`, `β : ℝ` with `0 < (m : ℝ) + β`, and `0 < c`, the weighted Bernardi
governing expression `1 / (m + β) - c * ∑' k, x ^ (k + 1) / (m + k + 1 + β)` attains a negative
value at some `x ∈ (0, 1)`. -/
theorem exists_bernardiUnitPsi_neg_general {m : ℕ} {β c : ℝ} (hβ : 0 < (m : ℝ) + β)
    (hc : 0 < c) :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1,
      1 / ((m : ℝ) + β) - c * ∑' k : ℕ, x ^ (k + 1) / (((m + k + 1 : ℕ) : ℝ) + β) < 0 := by
  have hnot : ¬ Summable (fun k : ℕ ↦ (((m + k + 1 : ℕ) : ℝ) + β)⁻¹) := by
    intro hsum
    obtain ⟨M, hM⟩ := exists_nat_ge ((m : ℝ) + 1 + |β|)
    have hcomp : Summable (fun k : ℕ ↦ ((M : ℝ) * ((k + 1 : ℕ) : ℝ))⁻¹) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) hsum
      have hden1 : 0 < ((m + k + 1 : ℕ) : ℝ) + β := by push_cast; linarith
      have hden2 : ((m + k + 1 : ℕ) : ℝ) + β ≤ (M : ℝ) * ((k + 1 : ℕ) : ℝ) := by
        have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
        have hM1 : (1 : ℝ) ≤ (M : ℝ) := by linarith [abs_nonneg β]
        push_cast; nlinarith [le_abs_self β]
      exact inv_anti₀ hden1 hden2
    have hharm : Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ)⁻¹) := by
      refine (hcomp.mul_left (M : ℝ)).congr fun k ↦ ?_
      have hM0 : (M : ℝ) ≠ 0 := by linarith [abs_nonneg β]
      field_simp [hM0]
    exact Real.not_summable_natCast_inv ((summable_nat_add_iff 1).mp hharm)
  have hunbdd : ∀ B : ℝ, ∃ N : ℕ, B < ∑ k ∈ Finset.range N, (((m + k + 1 : ℕ) : ℝ) + β)⁻¹ := by
    intro B; by_contra! hle
    exact hnot (summable_of_sum_range_le (fun k ↦ inv_nonneg.mpr (by push_cast; linarith)) hle)
  have hcont_fin : ∀ N : ℕ, ContinuousAt
      (fun x : ℝ ↦ ∑ k ∈ Finset.range N, x ^ (k + 1) / (((m + k + 1 : ℕ) : ℝ) + β)) 1 := by
    intro N; induction N with
    | zero => simpa using continuousAt_const
    | succ N ih =>
      simp only [Finset.sum_range_succ]
      exact ih.add ((continuous_pow (N + 1)).div_const _).continuousAt
  obtain ⟨N, hN⟩ := hunbdd (1 / (c * ((m : ℝ) + β)))
  have hval1 : ∑ k ∈ Finset.range N, (1 : ℝ) ^ (k + 1) / (((m + k + 1 : ℕ) : ℝ) + β) =
      ∑ k ∈ Finset.range N, (((m + k + 1 : ℕ) : ℝ) + β)⁻¹ :=
    Finset.sum_congr rfl fun k _ ↦ by simp [one_div]
  rw [← hval1] at hN
  have hcomb : ∀ᶠ x : ℝ in 𝓝[<] 1, x ∈ Set.Ioo (0 : ℝ) 1 ∧
      1 / (c * ((m : ℝ) + β)) <
        ∑ k ∈ Finset.range N, x ^ (k + 1) / (((m + k + 1 : ℕ) : ℝ) + β) := by
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1),
      ((hcont_fin N).tendsto.mono_left nhdsWithin_le_nhds).eventually (Ioi_mem_nhds hN)] with
      x hx1 hx2
    exact ⟨hx1, hx2⟩
  obtain ⟨x, hx_Ioo, hx2⟩ := hcomb.exists
  refine ⟨x, hx_Ioo, ?_⟩
  have hsum_ge : ∑ k ∈ Finset.range N, x ^ (k + 1) / (((m + k + 1 : ℕ) : ℝ) + β) ≤
      ∑' k : ℕ, x ^ (k + 1) / (((m + k + 1 : ℕ) : ℝ) + β) :=
    (summable_bernardiUnit_tail hβ ⟨hx_Ioo.1.le, hx_Ioo.2⟩).sum_le_tsum (Finset.range N)
      fun k _ ↦ div_nonneg (pow_nonneg hx_Ioo.1.le _) (by push_cast; linarith)
  have h2 : 1 / ((m : ℝ) + β) < c * ∑' k : ℕ, x ^ (k + 1) / (((m + k + 1 : ℕ) : ℝ) + β) := by
    have hgt : 1 / (c * ((m : ℝ) + β)) < ∑' k : ℕ, x ^ (k + 1) / (((m + k + 1 : ℕ) : ℝ) + β) :=
      hx2.trans_le hsum_ge
    rw [div_lt_iff₀ (mul_pos hc hβ)] at hgt; rw [div_lt_iff₀ hβ]; linarith
  linarith

private lemma exists_bernardiUnitPsi_neg {m : ℕ} {β : ℝ} (hβ : 0 < (m : ℝ) + β) :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, bernardiUnitPsi m β x < 0 :=
  exists_bernardiUnitPsi_neg_general hβ two_pos

/-- For every `m : ℕ` and `β : ℝ` with `0 < (m : ℝ) + β`, there exists a unique `x ∈ (0, 1)`
solving `bernardiUnitBohrFn m β x = 0`. -/
theorem existsUnique_bernardiUnitBohrRadius {m : ℕ} {β : ℝ} (hβ : 0 < (m : ℝ) + β) :
    ∃! x ∈ Set.Ioo (0 : ℝ) 1, bernardiUnitBohrFn m β x = 0 := by
  obtain ⟨x₁, hx₁, hneg⟩ := exists_bernardiUnitPsi_neg hβ
  have h0 : bernardiUnitPsi m β 0 = 1 / ((m : ℝ) + β) := by simp [bernardiUnitPsi]
  have hcont : ContinuousOn (bernardiUnitPsi m β) (Set.Icc 0 x₁) :=
    (continuousOn_bernardiUnitPsi hβ).mono fun y hy ↦ ⟨hy.1, hy.2.trans_lt hx₁.2⟩
  obtain ⟨r, hr_mem, hr_eq⟩ := intermediate_value_Icc' hx₁.1.le hcont
    ⟨hneg.le, h0 ▸ one_div_nonneg.mpr hβ.le⟩
  have hr0 : 0 < r := by
    by_contra! hr_le
    have hr_zero : r = 0 := le_antisymm hr_le hr_mem.1
    rw [hr_zero, h0] at hr_eq
    linarith [one_div_pos.mpr hβ]
  have hr_Ioo : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨hr0, hr_mem.2.trans_lt hx₁.2⟩
  refine ⟨r, ⟨hr_Ioo, ?_⟩, fun y ⟨hy_Ioo, hy⟩ ↦ ?_⟩
  · rw [bernardiUnitBohrFn_eq_pow_mul hβ ⟨hr_Ioo.1.le, hr_Ioo.2⟩, hr_eq, mul_zero]
  · rw [bernardiUnitBohrFn_eq_pow_mul hβ ⟨hy_Ioo.1.le, hy_Ioo.2⟩] at hy
    have hy_psi : bernardiUnitPsi m β y = 0 :=
      (mul_eq_zero.mp hy).resolve_left (pow_ne_zero m hy_Ioo.1.ne')
    exact (strictAntiOn_bernardiUnitPsi hβ).injOn ⟨hy_Ioo.1.le, hy_Ioo.2⟩ ⟨hr_Ioo.1.le, hr_Ioo.2⟩
      (hy_psi.trans hr_eq.symm)

/-- The unit-disc Bernardi--Bohr radius $R_{m, \beta}$, defined as the unique root in `(0, 1)` of
`bernardiUnitBohrFn m β x = 0`. -/
noncomputable def bernardiUnitBohrRadius (m : ℕ) (β : ℝ) : ℝ :=
  sSup {x ∈ Set.Ioo (0 : ℝ) 1 | bernardiUnitBohrFn m β x = 0}

/-- Definitional formula for `bernardiUnitBohrRadius`. -/
theorem bernardiUnitBohrRadius_def (m : ℕ) (β : ℝ) :
    bernardiUnitBohrRadius m β =
      sSup {x ∈ Set.Ioo (0 : ℝ) 1 | bernardiUnitBohrFn m β x = 0} := by
  rfl

private lemma bernardiUnitBohrRadius_eq_choose {m : ℕ} {β : ℝ} (hβ : 0 < (m : ℝ) + β) :
    bernardiUnitBohrRadius m β = (existsUnique_bernardiUnitBohrRadius hβ).choose := by
  have huniq := existsUnique_bernardiUnitBohrRadius hβ
  have hset : {x ∈ Set.Ioo (0 : ℝ) 1 | bernardiUnitBohrFn m β x = 0} = {huniq.choose} :=
    Set.eq_singleton_iff_unique_mem.mpr ⟨huniq.choose_spec.1, fun y hy ↦ huniq.choose_spec.2 y hy⟩
  rw [bernardiUnitBohrRadius, hset, csSup_singleton]

/-- For `0 < (m : ℝ) + β`, `bernardiUnitBohrRadius m β` lies in `(0, 1)`. -/
theorem bernardiUnitBohrRadius_mem_Ioo {m : ℕ} {β : ℝ} (hβ : 0 < (m : ℝ) + β) :
    bernardiUnitBohrRadius m β ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [bernardiUnitBohrRadius_eq_choose hβ]
  exact (existsUnique_bernardiUnitBohrRadius hβ).choose_spec.1.1

/-- Defining equation `bernardiUnitBohrFn m β (bernardiUnitBohrRadius m β) = 0`. -/
theorem bernardiUnitBohrRadius_spec {m : ℕ} {β : ℝ} (hβ : 0 < (m : ℝ) + β) :
    bernardiUnitBohrFn m β (bernardiUnitBohrRadius m β) = 0 := by
  rw [bernardiUnitBohrRadius_eq_choose hβ]
  exact (existsUnique_bernardiUnitBohrRadius hβ).choose_spec.1.2

private lemma bernardiUnitPsi_bernardiUnitBohrRadius {m : ℕ} {β : ℝ} (hβ : 0 < (m : ℝ) + β) :
    bernardiUnitPsi m β (bernardiUnitBohrRadius m β) = 0 := by
  have hR := bernardiUnitBohrRadius_mem_Ioo hβ
  have h := bernardiUnitBohrFn_eq_pow_mul hβ ⟨hR.1.le, hR.2⟩
  rw [bernardiUnitBohrRadius_spec hβ] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero m hR.1.ne')

/-- For `0 < (m : ℝ) + β` and `x ∈ (0, 1)`, `x = bernardiUnitBohrRadius m β` if and only if
`bernardiUnitBohrFn m β x = 0`. -/
theorem bernardiUnitBohrRadius_eq_iff {m : ℕ} {β : ℝ} (hβ : 0 < (m : ℝ) + β) {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    x = bernardiUnitBohrRadius m β ↔ bernardiUnitBohrFn m β x = 0 := by
  refine ⟨fun h ↦ h ▸ bernardiUnitBohrRadius_spec hβ, fun heq ↦ ?_⟩
  rw [bernardiUnitBohrRadius_eq_choose hβ]
  exact (existsUnique_bernardiUnitBohrRadius hβ).choose_spec.2 x ⟨hx, heq⟩

/-- Kumar--Sahoo unit-disc Bernardi--Bohr inequality (Theorem C, upper bound): if
`f ∈ ℬ(Metric.ball 0 1)` vanishes to order `m` at `0` and `0 < (m : ℝ) + β`, then
`bernardiMajorant m β f r ≤ r ^ m / (m + β)` for every `r ∈ [0, bernardiUnitBohrRadius m β]`. -/
theorem bernardiMajorant_le_of_unitDisc {m : ℕ} {β : ℝ} (hβ : 0 < (m : ℝ) + β) {f : ℂ → ℂ}
    (hf : IsBoundedAnalyticOn (Metric.ball 0 1) f)
    (hvan : ∀ k < m, taylorCoeffZero f k = 0)
    {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) (bernardiUnitBohrRadius m β)) :
    bernardiMajorant m β f r ≤ r ^ m / ((m : ℝ) + β) := by
  rcases eq_or_lt_of_le hr.1 with rfl | hr₀
  · cases m with
    | zero =>
      rw [bernardiMajorant_zero_zero]; simp only [pow_zero, Nat.cast_zero, zero_add]
      exact div_le_div_of_nonneg_right (hf.norm_le_one (mem_ball_self one_pos))
        (by simpa using hβ.le)
    | succ k =>
      rw [bernardiMajorant_zero_of_pos (Nat.succ_pos k)]; simp [zero_pow (Nat.succ_ne_zero k)]
  · have hR := bernardiUnitBohrRadius_mem_Ioo hβ
    have hr₁ : r < 1 := hr.2.trans_lt hR.2
    have hcoeff0 := (hf.norm_taylorCoeffZero_le_of_vanish_lt hvan).1
    have hcoeff_succ := (hf.norm_taylorCoeffZero_le_of_vanish_lt hvan).2
    set a : ℝ := ‖taylorCoeffZero f m‖
    have hsum := summable_bernardiMajorant hβ hf.differentiableOn ⟨hr₀.le, hr₁⟩
    have hshift := (hasSum_nat_add_iff' 1).mpr hsum.hasSum
    rw [Finset.sum_range_one] at hshift
    simp only [zero_add] at hshift
    have htail_bound : Summable (fun k : ℕ ↦
        (1 - a ^ 2) * (r ^ (m + k + 1) / (((m + k + 1 : ℕ) : ℝ) + β))) := by
      have h1 := (summable_bernardiUnit_tail hβ ⟨hr₀.le, hr₁⟩).mul_left (r ^ m)
      refine (h1.mul_left (1 - a ^ 2)).congr fun k ↦ ?_
      rw [show m + k + 1 = m + (k + 1) by omega, pow_add]; ring
    have htail_le : ∑' k : ℕ, ‖taylorCoeffZero f (k + 1 + m)‖ /
        (((k + 1 + m : ℕ) : ℝ) + β) * r ^ (k + 1 + m) ≤
        ∑' k : ℕ, (1 - a ^ 2) * (r ^ (m + k + 1) / (((m + k + 1 : ℕ) : ℝ) + β)) := by
      refine hshift.summable.tsum_le_tsum (fun k ↦ ?_) htail_bound
      have hden : 0 < ((m + k + 1 : ℕ) : ℝ) + β := by push_cast; linarith
      have hcast_eq : (((k + 1 + m : ℕ) : ℝ) + β) = (((m + k + 1 : ℕ) : ℝ) + β) := by
        push_cast; ring
      have hpow_eq : r ^ (k + 1 + m) = r ^ (m + k + 1) := by ring
      have hck := hcoeff_succ (n := k + 1 + m) (by omega)
      rw [hcast_eq, hpow_eq]
      calc ‖taylorCoeffZero f (k + 1 + m)‖ / (((m + k + 1 : ℕ) : ℝ) + β) * r ^ (m + k + 1)
          ≤ (1 - a ^ 2) / (((m + k + 1 : ℕ) : ℝ) + β) * r ^ (m + k + 1) := by gcongr
        _ = (1 - a ^ 2) * (r ^ (m + k + 1) / (((m + k + 1 : ℕ) : ℝ) + β)) := by ring
    have hbern_eq : bernardiMajorant m β f r = a / ((m : ℝ) + β) * r ^ m +
        ∑' k : ℕ, ‖taylorCoeffZero f (k + 1 + m)‖ /
          (((k + 1 + m : ℕ) : ℝ) + β) * r ^ (k + 1 + m) := by
      have h1 := hshift.tsum_eq
      have h0_sum : ∑' b : ℕ, ‖taylorCoeffZero f (b + m)‖ / (((b + m : ℕ) : ℝ) + β) * r ^ (b + m) =
          bernardiMajorant m β f r := by rw [bernardiMajorant_def]
      rw [h0_sum] at h1
      have hcast0 : (((m : ℕ) : ℝ) + β) = (m : ℝ) + β := rfl
      rw [hcast0] at h1
      linarith [eq_sub_iff_add_eq.mp h1]
    have hpsi_nonneg : 0 ≤ bernardiUnitPsi m β r := by
      rw [← bernardiUnitPsi_bernardiUnitBohrRadius hβ]
      exact (strictAntiOn_bernardiUnitPsi hβ).le_iff_ge ⟨hR.1.le, hR.2⟩ ⟨hr₀.le, hr₁⟩ |>.mpr hr.2
    have hfn_nonneg : 0 ≤ bernardiUnitBohrFn m β r := by
      rw [bernardiUnitBohrFn_eq_pow_mul hβ ⟨hr₀.le, hr₁⟩]
      exact mul_nonneg (pow_nonneg hr₀.le m) hpsi_nonneg
    have htail_rhs : ∑' k : ℕ, (1 - a ^ 2) * (r ^ (m + k + 1) / (((m + k + 1 : ℕ) : ℝ) + β)) =
        (1 - a ^ 2) * ∑' k : ℕ, r ^ (m + k + 1) / (((m + k + 1 : ℕ) : ℝ) + β) := tsum_mul_left
    rw [hbern_eq]
    have ha_nonneg : 0 ≤ 1 - a := sub_nonneg.mpr hcoeff0
    have hsum_nonneg : 0 ≤ ∑' k : ℕ, r ^ (m + k + 1) / (((m + k + 1 : ℕ) : ℝ) + β) :=
      tsum_nonneg fun k ↦ div_nonneg (pow_nonneg hr₀.le _) (by push_cast; linarith)
    have h1pa : 1 + a ≤ 2 := by linarith
    have hfactor : a / ((m : ℝ) + β) * r ^ m +
        (1 - a ^ 2) * ∑' k : ℕ, r ^ (m + k + 1) / (((m + k + 1 : ℕ) : ℝ) + β) -
        r ^ m / ((m : ℝ) + β) =
        -(1 - a) * (r ^ m / ((m : ℝ) + β) -
          (1 + a) * ∑' k : ℕ, r ^ (m + k + 1) / (((m + k + 1 : ℕ) : ℝ) + β)) := by ring
    have hbracket : bernardiUnitBohrFn m β r ≤ r ^ m / ((m : ℝ) + β) -
        (1 + a) * ∑' k : ℕ, r ^ (m + k + 1) / (((m + k + 1 : ℕ) : ℝ) + β) := by
      dsimp only [bernardiUnitBohrFn]; nlinarith
    nlinarith [htail_le, htail_rhs, hfactor, hbracket, hfn_nonneg]

/-- Explicit power-series formulation of the Kumar--Sahoo unit-disc Bernardi--Bohr inequality
(Theorem C): if `0 < (m : ℝ) + β`, `f ∈ ℬ(Metric.ball 0 1)`,
`f z = ∑' n, a (n + m) * z ^ (n + m)` on `Metric.ball (0 : ℂ) 1`, and
`r ∈ [0, bernardiUnitBohrRadius m β]`, then
`∑' n, ‖a (n + m)‖ / (((n + m : ℕ) : ℝ) + β) * r ^ (n + m) ≤ r ^ m / (m + β)`. -/
theorem bernardiMajorant_hasSum_le_of_unitDisc {m : ℕ} {β : ℝ} (hβ : 0 < (m : ℝ) + β)
    {f : ℂ → ℂ} (hf : IsBoundedAnalyticOn (Metric.ball 0 1) f) {a : ℕ → ℂ}
    (hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun n : ℕ ↦ a (n + m) * z ^ (n + m)) (f z))
    {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) (bernardiUnitBohrRadius m β)) :
    (∑' n : ℕ, ‖a (n + m)‖ / (((n + m : ℕ) : ℝ) + β) * r ^ (n + m)) ≤
      r ^ m / ((m : ℝ) + β) := by
  let b : ℕ → ℂ := fun k ↦ if k < m then 0 else a k
  have hcoeff : ∀ k : ℕ, taylorCoeffZero f k = b k := by
    intro k
    refine taylorCoeffZero_eq_of_hasSum_on_ball (a := b) (fun z hz ↦ ?_) k
    refine (hasSum_nat_add_iff' m).mp ?_
    have hzero : ∑ i ∈ Finset.range m, b i * z ^ i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by simp [b, Finset.mem_range.mp hi]
    rw [hzero, sub_zero]
    exact (hsum z hz).congr_fun fun n ↦ by simp [b, Nat.not_lt.mpr (Nat.le_add_left m n)]
  have hvan : ∀ k < m, taylorCoeffZero f k = 0 := fun k hk ↦ by simp [hcoeff k, b, hk]
  have hle := bernardiMajorant_le_of_unitDisc hβ hf hvan hr
  rw [bernardiMajorant_def] at hle
  refine le_trans (le_of_eq ?_) hle
  congr 1 with n
  simp [hcoeff (n + m), b, Nat.not_lt.mpr (Nat.le_add_left m n)]

/-- Sharpness of `bernardiUnitBohrRadius m β` (Theorem C): for every
`r ∈ (bernardiUnitBohrRadius m β, 1)`, there exists `a ∈ (0, 1)` such that
`f(z) = z ^ m * unitDiscMoebiusReal a z` belongs to `ℬ(Metric.ball 0 1)`, vanishes to order `m`
at `0`, and satisfies `r ^ m / (m + β) < bernardiMajorant m β f r`. -/
theorem exists_isBoundedAnalyticOn_unitDisc_lt_bernardiMajorant {m : ℕ} {β : ℝ}
    (hβ : 0 < (m : ℝ) + β) {r : ℝ} (hr : r ∈ Set.Ioo (bernardiUnitBohrRadius m β) 1) :
    ∃ a ∈ Set.Ioo (0 : ℝ) 1,
      let f : ℂ → ℂ := fun z ↦ z ^ m * unitDiscMoebiusReal a z
      IsBoundedAnalyticOn (Metric.ball 0 1) f ∧
        (∀ k < m, taylorCoeffZero f k = 0) ∧
        r ^ m / ((m : ℝ) + β) < bernardiMajorant m β f r := by
  have hR := bernardiUnitBohrRadius_mem_Ioo hβ
  have hr₀ : 0 < r := hR.1.trans hr.1
  let f : ℝ → ℂ → ℂ := fun a z ↦ z ^ m * unitDiscMoebiusReal a z
  have hf_coeff : ∀ {a : ℝ}, |a| < 1 → ∀ k : ℕ,
      taylorCoeffZero (f a) k =
        if k < m then 0 else taylorCoeffZero (unitDiscMoebiusReal a) (k - m) := by
    intro a ha k
    refine taylorCoeffZero_eq_of_hasSum_on_ball
      (a := fun n : ℕ ↦ if n < m then 0 else taylorCoeffZero (unitDiscMoebiusReal a) (n - m))
      (fun w hw ↦ ?_) k
    have hsum_m : HasSum
        (fun n : ℕ ↦ taylorCoeffZero (unitDiscMoebiusReal a) n * w ^ (n + m)) (f a w) := by
      refine ((hasSum_taylorCoeffZero_mul_pow
        (isBoundedAnalyticOn_unitDiscMoebiusReal ha).differentiableOn hw).mul_left
        (w ^ m)).congr_fun fun n ↦ ?_
      rw [pow_add]; ring
    have hshift := (hasSum_nat_add_iff' m).mp (by
      have hzero : ∑ i ∈ Finset.range m,
          (if i < m then (0 : ℂ) else taylorCoeffZero (unitDiscMoebiusReal a) (i - m)) *
            w ^ i = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by simp [Finset.mem_range.mp hi]
      rw [hzero, sub_zero]
      exact hsum_m.congr_fun fun n ↦ by
        simp only [Nat.not_lt.mpr (Nat.le_add_left m n), ↓reduceIte, Nat.add_sub_cancel])
    exact hshift
  let S : ℝ → ℝ := fun a ↦ ∑' k : ℕ, a ^ k * (r ^ (m + k + 1) / (((m + k + 1 : ℕ) : ℝ) + β))
  have hS_cont : ContinuousOn S (Set.Icc 0 1) := by
    have hunif : TendstoUniformlyOn
        (fun N : ℕ ↦ fun a : ℝ ↦
          ∑ k ∈ Finset.range N, a ^ k * (r ^ (m + k + 1) / (((m + k + 1 : ℕ) : ℝ) + β)))
        S atTop (Set.Icc 0 1) := by
      refine tendstoUniformlyOn_tsum_nat
        ((summable_bernardiUnit_tail hβ ⟨hr₀.le, hr.2⟩).mul_left (r ^ m)) fun k a ha ↦ ?_
      have hden : 0 < ((m + k + 1 : ℕ) : ℝ) + β := by push_cast; linarith
      rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg ha.1 k)
        (div_nonneg (pow_nonneg hr₀.le _) hden.le))]
      have hapow : a ^ k ≤ 1 := pow_le_one₀ ha.1 ha.2
      calc a ^ k * (r ^ (m + k + 1) / (((m + k + 1 : ℕ) : ℝ) + β))
          ≤ 1 * (r ^ (m + k + 1) / (((m + k + 1 : ℕ) : ℝ) + β)) :=
            mul_le_mul_of_nonneg_right hapow (div_nonneg (pow_nonneg hr₀.le _) hden.le)
        _ = r ^ m * (r ^ (k + 1) / (((m + k + 1 : ℕ) : ℝ) + β)) := by
            rw [one_mul, show m + k + 1 = m + (k + 1) by omega, pow_add]; ring
    have hfin_cont : ∀ N : ℕ, ContinuousOn
        (fun a : ℝ ↦
          ∑ k ∈ Finset.range N, a ^ k * (r ^ (m + k + 1) / (((m + k + 1 : ℕ) : ℝ) + β)))
        (Set.Icc 0 1) := by
      intro N; induction N with
      | zero => simpa using continuousOn_const
      | succ N ih =>
        simp only [Finset.sum_range_succ]
        exact ih.add ((continuous_pow N).mul_const _).continuousOn
    exact hunif.continuousOn (Filter.Eventually.of_forall hfin_cont).frequently
  have hS_one : S 1 = ∑' k : ℕ, r ^ (m + k + 1) / (((m + k + 1 : ℕ) : ℝ) + β) := by
    dsimp only [S]; congr 1 with k; simp
  have hpsi_neg : bernardiUnitPsi m β r < 0 := by
    rw [← bernardiUnitPsi_bernardiUnitBohrRadius hβ]
    exact strictAntiOn_bernardiUnitPsi hβ ⟨hR.1.le, hR.2⟩ ⟨hr₀.le, hr.2⟩ hr.1
  have hfn_neg : bernardiUnitBohrFn m β r < 0 := by
    rw [bernardiUnitBohrFn_eq_pow_mul hβ ⟨hr₀.le, hr.2⟩]
    exact mul_neg_of_pos_of_neg (pow_pos hr₀ m) hpsi_neg
  have hlim : Tendsto (fun a : ℝ ↦ (1 + a) * S a - r ^ m / ((m : ℝ) + β)) (𝓝[<] 1)
      (𝓝 (-bernardiUnitBohrFn m β r)) := by
    have hcont_at : ContinuousWithinAt (fun a : ℝ ↦ (1 + a) * S a - r ^ m / ((m : ℝ) + β))
        (Set.Icc 0 1) 1 :=
      ((continuousWithinAt_const.add continuousWithinAt_id).mul
        (hS_cont 1 ⟨zero_le_one, le_rfl⟩)).sub continuousWithinAt_const
    have hnhds : Set.Icc (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) :=
      mem_nhdsWithin.mpr ⟨Set.Ioi 0, isOpen_Ioi, zero_lt_one,
        fun y hy ↦ ⟨le_of_lt hy.1, le_of_lt hy.2⟩⟩
    have ht : Tendsto (fun a : ℝ ↦ (1 + a) * S a - r ^ m / ((m : ℝ) + β)) (𝓝[<] 1)
        (𝓝 ((1 + (1 : ℝ)) * S 1 - r ^ m / ((m : ℝ) + β))) :=
      hcont_at.tendsto.mono_left (le_inf inf_le_left (le_principal_iff.mpr hnhds))
    have hval : (1 + (1 : ℝ)) * S 1 - r ^ m / ((m : ℝ) + β) = -bernardiUnitBohrFn m β r := by
      rw [hS_one]; dsimp only [bernardiUnitBohrFn]; ring
    rwa [hval] at ht
  have hcomb : ∀ᶠ a : ℝ in 𝓝[<] 1, a ∈ Set.Ioo (0 : ℝ) 1 ∧
      0 < (1 + a) * S a - r ^ m / ((m : ℝ) + β) := by
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1),
      hlim.eventually (Ioi_mem_nhds (neg_pos.mpr hfn_neg))] with a ha hpos
    exact ⟨ha, hpos⟩
  obtain ⟨a, ha_Ioo, hpos⟩ := hcomb.exists
  have habs : |a| < 1 := by rw [abs_of_pos ha_Ioo.1]; exact ha_Ioo.2
  have hf_bdd : IsBoundedAnalyticOn (Metric.ball 0 1) (f a) := by
    rw [isBoundedAnalyticOn_iff]
    refine ⟨(differentiableOn_id.pow m).mul
      (isBoundedAnalyticOn_unitDiscMoebiusReal habs).differentiableOn, fun z hz ↦ ?_⟩
    rw [mem_closedBall_zero_iff]
    dsimp only [f]; rw [norm_mul, norm_pow]
    have hzm : ‖z‖ ^ m ≤ 1 := pow_le_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz).le
    calc ‖z‖ ^ m * ‖unitDiscMoebiusReal a z‖
        ≤ 1 * 1 := mul_le_mul hzm ((isBoundedAnalyticOn_unitDiscMoebiusReal habs).norm_le_one hz)
          (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hf_van : ∀ k < m, taylorCoeffZero (f a) k = 0 := fun k hk ↦ by
    simp [hf_coeff habs k, hk]
  have hbern_formula : bernardiMajorant m β (f a) r - r ^ m / ((m : ℝ) + β) =
      (1 - a) * ((1 + a) * S a - r ^ m / ((m : ℝ) + β)) := by
    have hsum := summable_bernardiMajorant hβ hf_bdd.differentiableOn ⟨hr₀.le, hr.2⟩
    have hshift := (hasSum_nat_add_iff' 1).mpr hsum.hasSum
    rw [Finset.sum_range_one] at hshift
    simp only [zero_add] at hshift
    have h0_eq : ‖taylorCoeffZero (f a) m‖ = a := by
      simp [hf_coeff habs m, Real.norm_of_nonneg ha_Ioo.1.le]
    have htail_eq : ∑' k : ℕ, ‖taylorCoeffZero (f a) (k + 1 + m)‖ /
        (((k + 1 + m : ℕ) : ℝ) + β) * r ^ (k + 1 + m) =
        (1 - a ^ 2) * S a := by
      dsimp only [S]; rw [← tsum_mul_left]; congr 1 with k
      have hk_idx : ¬ k + 1 + m < m := by omega
      have hsub_idx : k + 1 + m - m = k + 1 := by omega
      simp only [hf_coeff habs (k + 1 + m), hk_idx, hsub_idx, ↓reduceIte,
        norm_taylorCoeffZero_unitDiscMoebiusReal_succ habs k, abs_of_pos ha_Ioo.1]
      have hcast_eq : (((k + 1 + m : ℕ) : ℝ) + β) = (((m + k + 1 : ℕ) : ℝ) + β) := by
        push_cast; ring
      have hpow_eq : r ^ (k + 1 + m) = r ^ (m + k + 1) := by ring
      rw [hcast_eq, hpow_eq]; ring
    have h1 := hshift.tsum_eq
    have h0_sum : ∑' b : ℕ,
        ‖taylorCoeffZero (f a) (b + m)‖ / (((b + m : ℕ) : ℝ) + β) * r ^ (b + m) =
        bernardiMajorant m β (f a) r := by rw [bernardiMajorant_def]
    rw [h0_sum, h0_eq] at h1
    have hbern : bernardiMajorant m β (f a) r = a / ((m : ℝ) + β) * r ^ m + (1 - a ^ 2) * S a := by
      rw [← htail_eq]; linarith [eq_sub_iff_add_eq.mp h1]
    rw [hbern]; ring
  refine ⟨a, ha_Ioo, hf_bdd, hf_van, ?_⟩
  have hdiff_pos : 0 < bernardiMajorant m β (f a) r - r ^ m / ((m : ℝ) + β) := by
    rw [hbern_formula]; exact mul_pos (sub_pos.mpr ha_Ioo.2) hpos
  linarith

/-- Supremum characterization of `bernardiUnitBohrRadius m β` (Theorem C). -/
theorem sSup_bernardiMajorant_unitDisc_eq {m : ℕ} {β : ℝ} (hβ : 0 < (m : ℝ) + β) :
    sSup {r ∈ Set.Ioo (0 : ℝ) 1 |
      ∀ f, IsBoundedAnalyticOn (Metric.ball 0 1) f →
        (∀ k < m, taylorCoeffZero f k = 0) →
        bernardiMajorant m β f r ≤ r ^ m / ((m : ℝ) + β)} = bernardiUnitBohrRadius m β := by
  let R : ℝ := bernardiUnitBohrRadius m β
  have hR : R ∈ Set.Ioo (0 : ℝ) 1 := bernardiUnitBohrRadius_mem_Ioo hβ
  let S : Set ℝ := {r ∈ Set.Ioo (0 : ℝ) 1 |
    ∀ f, IsBoundedAnalyticOn (Metric.ball 0 1) f →
      (∀ k < m, taylorCoeffZero f k = 0) →
      bernardiMajorant m β f r ≤ r ^ m / ((m : ℝ) + β)}
  have hmem : R ∈ S :=
    ⟨hR, fun _ hf hvan ↦ bernardiMajorant_le_of_unitDisc hβ hf hvan ⟨hR.1.le, le_rfl⟩⟩
  have hle : ∀ r ∈ S, r ≤ R := fun r hr ↦ by
    by_contra! hgt
    obtain ⟨a, -, hf, hvan, hlt⟩ :=
      exists_isBoundedAnalyticOn_unitDisc_lt_bernardiMajorant hβ ⟨hgt, hr.1.2⟩
    linarith [hr.2 (fun z ↦ z ^ m * unitDiscMoebiusReal a z) hf hvan]
  exact le_antisymm (csSup_le ⟨R, hmem⟩ hle) (le_csSup ⟨R, hle⟩ hmem)

end Papers.arxiv_2106_10735

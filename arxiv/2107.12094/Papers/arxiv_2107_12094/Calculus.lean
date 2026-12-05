module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Herdegen, Johannes Muhle-Karbe,
   Florian Stebegg, "Liquidity Provision with Adverse Selection and Inventory Costs",
   arXiv:2107.12094 (v1), https://arxiv.org/abs/2107.12094. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.GDelta.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Auxiliary Calculus Results (`arXiv:2107.12094`, Appendix C)

Formalizes the real-analysis and integration-by-parts lemmas of Appendix C (`July26.tex`,
`\label{lem:increasing}`, `\label{lem:int by parts}`, `\label{lem:nowhere dense}`), together with
monotone layer-cake Fubini change-of-variables identities used for dealer payoff integrals:

- `strictMonoOn_of_local`: local strict monotonicity on an open interval implies global strict
  monotonicity (`\label{lem:increasing}`).
- `tendsto_integral_mul_survival_atTop`, `setIntegral_mul_survival_eq`,
  `setIntegral_mul_survival_eq_of_nonneg`, `tendsto_integral_mul_cdf_atBot`,
  `setIntegral_mul_cdf_eq`, `setIntegral_mul_cdf_eq_of_nonneg`: improper and Lebesgue half-line
  integration by parts (repaired `\label{lem:int by parts}`).
- `strictMonoOn_iff_nonneg_isNowhereDense_deriv_zero`,
  `strictMonoOn_add_smul_of_compact_subset`: characterization of strict monotonicity for `C¹`
  functions via nowhere-dense vanishing derivative and persistence under small compactly supported
  `C¹` perturbations (`\label{lem:nowhere dense}`).
- `setIntegral_fubini_pos_eq`, `setIntegral_fubini_neg_eq`: layer-cake Fubini identities turning
  dealer payoff integrals over client types into marginal-trade integrals without requiring absolute
  continuity of `y^P`.

## Formalization notes

See `Papers/arxiv-2107.12094/README.md` (`## Formalization Notes`) and `Counterexamples.lean`:
Lemma `\label{lem:int by parts}` prints the opposite sign (`- \int_0^\infty g \ol F` instead of
`+ \int_0^\infty g \ol F`) and does not yield Lebesgue integrability of `g \ol F` solely from
`|G| \le H`; the corrected positive-sign identity holds unconditionally as an improper integral and
as a Lebesgue integral when `0 \le g` or under total-variation domination
`\int_0^\infty (\int_0^x |g(t)| dt) f(x) dx < \infty`.
-/

public section

open Filter intervalIntegral MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace Papers.arxiv_2107_12094

section LocalToGlobalStrictMono

/-- **Lemma C.1 (`\label{lem:increasing}`, `July26.tex:1350-1365`)**: if `s ⊆ ℝ` is order-connected
and every `x ∈ s` admits a neighborhood on which `f y < f x` for `y < x` and `f x < f y` for
`x < y`, then `f` is strictly increasing on `s`. -/
theorem strictMonoOn_of_local {s : Set ℝ} (hs_ord : s.OrdConnected) {f : ℝ → ℝ}
    (hloc : ∀ x ∈ s, ∃ U ∈ 𝓝 x, (∀ y ∈ U, y < x → f y < f x) ∧ (∀ y ∈ U, x < y → f x < f y)) :
    StrictMonoOn f s := by
  intro x₁ hx₁ x₂ hx₂ hlt
  by_contra! hge
  have hIcc : Icc x₁ x₂ ⊆ s := hs_ord.out hx₁ hx₂
  have hx₀ : ∃ x₀ ∈ Ioo x₁ x₂, f x₂ < f x₀ := by
    obtain ⟨U₁, hU₁, _, hgtU₁⟩ := hloc x₁ hx₁
    obtain ⟨r₁, hr₁, hrU₁⟩ := Metric.mem_nhds_iff.mp hU₁
    let z := min ((x₁ + x₂) / 2) (x₁ + r₁ / 2)
    have hz1 : x₁ < z := lt_min (by linarith) (by linarith)
    have hz2 : z < x₂ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hzU₁ : z ∈ U₁ := hrU₁ (by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hz1)]
      have : z ≤ x₁ + r₁ / 2 := min_le_right _ _
      linarith)
    exact ⟨z, ⟨hz1, hz2⟩, hge.trans_lt (hgtU₁ z hzU₁ hz1)⟩
  obtain ⟨x₀, hx₀_mem, hx₀_gt⟩ := hx₀
  let S : Set ℝ := {x ∈ Icc x₁ x₂ | f x₂ < f x}
  have hS_ne : S.Nonempty := ⟨x₀, ⟨hx₀_mem.1.le, hx₀_mem.2.le⟩, hx₀_gt⟩
  have hS_bdd : BddAbove S := ⟨x₂, fun _ hx ↦ hx.1.2⟩
  let xs : ℝ := sSup S
  have hxs_ge : x₁ ≤ xs :=
    hx₀_mem.1.le.trans (le_csSup hS_bdd ⟨⟨hx₀_mem.1.le, hx₀_mem.2.le⟩, hx₀_gt⟩)
  have hxs_le : xs ≤ x₂ := csSup_le hS_ne fun _ hx ↦ hx.1.2
  have hxs_s : xs ∈ s := hIcc ⟨hxs_ge, hxs_le⟩
  obtain ⟨Us, hUs, hltUs, hgtUs⟩ := hloc xs hxs_s
  obtain ⟨rs, hrs, hrsUs⟩ := Metric.mem_nhds_iff.mp hUs
  have hxs_lt : xs < x₂ := by
    by_contra! heq
    have hxs_eq : xs = x₂ := le_antisymm hxs_le heq
    rw [hxs_eq] at hltUs hrsUs
    obtain ⟨y, hyS, hy_gt⟩ := exists_lt_of_lt_csSup hS_ne
      (by linarith [hxs_eq] : x₂ - rs / 2 < xs)
    rcases eq_or_lt_of_le hyS.1.2 with rfl | hy2
    · exact hyS.2.false
    · have hyUs : y ∈ Us := hrsUs (by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hy2)]
        linarith)
      linarith [hltUs y hyUs hy2, hyS.2]
  have hfx2_lt_fxs : f x₂ < f xs := by
    by_cases hxs_mem : xs ∈ S
    · exact hxs_mem.2
    · obtain ⟨y, hyS, hy_gt⟩ := exists_lt_of_lt_csSup hS_ne (by linarith : xs - rs < xs)
      have hy_lt : y < xs := lt_of_le_of_ne (le_csSup hS_bdd hyS) (fun h ↦ hxs_mem (h ▸ hyS))
      have hyUs : y ∈ Us := hrsUs (by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hy_lt)]
        linarith)
      exact hyS.2.trans (hltUs y hyUs hy_lt)
  let z := min ((xs + x₂) / 2) (xs + rs / 2)
  have hz1 : xs < z := lt_min (by linarith) (by linarith)
  have hz2 : z < x₂ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hzUs : z ∈ Us := hrsUs (by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hz1)]
    have : z ≤ xs + rs / 2 := min_le_right _ _
    linarith)
  have hzS : z ∈ S := ⟨⟨hxs_ge.trans hz1.le, hz2.le⟩, hfx2_lt_fxs.trans (hgtUs z hzUs hz1)⟩
  linarith [le_csSup hS_bdd hzS]

end LocalToGlobalStrictMono

section NowhereDenseAndPerturbation

/-- **Lemma C.3(a) (`\label{lem:nowhere dense}`, `July26.tex:1389-1401`)**: a `C¹` function `f`
on an open interval `s` (`IsOpen s`, `s.OrdConnected`) is strictly increasing on `s` iff
`0 ≤ deriv f x` for all `x ∈ s` and `{x ∈ s | deriv f x = 0}` is nowhere dense. -/
theorem strictMonoOn_iff_nonneg_isNowhereDense_deriv_zero {s : Set ℝ} (hs_open : IsOpen s)
    (hs_ord : s.OrdConnected) {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f s) :
    StrictMonoOn f s ↔
      (∀ x ∈ s, 0 ≤ deriv f x) ∧ IsNowhereDense {x ∈ s | deriv f x = 0} := by
  have hderiv : ∀ x ∈ s, HasDerivAt f (deriv f x) x := fun x hx ↦
    ((hf.differentiableOn one_ne_zero).differentiableAt (hs_open.mem_nhds hx)).hasDerivAt
  have hcont_d : ContinuousOn (deriv f) s :=
    (hf.continuousOn_derivWithin (hs_open.uniqueDiffOn) le_rfl).congr fun x hx ↦
      (derivWithin_of_isOpen hs_open hx).symm
  constructor
  · intro hsm
    have hmono : MonotoneOn f s := fun _ hx _ hy hxy ↦ hsm.monotoneOn hx hy hxy
    have hnn : ∀ x ∈ s, 0 ≤ deriv f x := fun x hx ↦ by
      rw [← derivWithin_of_isOpen hs_open hx]
      exact hmono.derivWithin_nonneg
    refine ⟨hnn, ?_⟩
    rw [IsNowhereDense]
    by_contra hne
    obtain ⟨u, hu⟩ := Set.nonempty_iff_ne_empty.mpr hne
    have hopen : IsOpen (interior (closure {x ∈ s | deriv f x = 0})) := isOpen_interior
    obtain ⟨r, hr, hr_sub⟩ := Metric.isOpen_iff.mp hopen u hu
    obtain ⟨x₀, hx₀_s, hx₀_dist⟩ := Metric.mem_closure_iff.mp (interior_subset hu) r hr
    have hint_s : (s ∩ Metric.ball u r).Nonempty :=
      ⟨x₀, hx₀_s.1, by rwa [Metric.mem_ball, dist_comm]⟩
    obtain ⟨c, hc⟩ := hint_s
    have hopen_c : IsOpen (s ∩ Metric.ball u r) := hs_open.inter Metric.isOpen_ball
    obtain ⟨δ, hδ, hδ_sub⟩ := Metric.isOpen_iff.mp hopen_c c hc
    have hIcc_ball : Icc c (c + δ / 2) ⊆ Metric.ball c δ := fun y hy ↦ by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith [hy.1])]
      linarith [hy.2]
    have hIcc_s : Icc c (c + δ / 2) ⊆ s := fun y hy ↦ (hδ_sub (hIcc_ball hy)).1
    have hIcc_closure : Icc c (c + δ / 2) ⊆ closure {x ∈ s | deriv f x = 0} := fun y hy ↦
      interior_subset (hr_sub (hδ_sub (hIcc_ball hy)).2)
    have hzero_Icc : ∀ y ∈ Icc c (c + δ / 2), deriv f y = 0 := fun y hy ↦ by
      have hclos : y ∈ closure {x ∈ s | deriv f x = 0} := hIcc_closure hy
      have hcont_at : ContinuousWithinAt (deriv f) s y := hcont_d y (hIcc_s hy)
      have hcl_nhd : ∀ ε > 0, ∃ z ∈ s, dist z y < ε ∧ deriv f z = 0 := fun ε hε ↦ by
        obtain ⟨z, hz1, hz2⟩ := Metric.mem_closure_iff.mp hclos ε hε
        exact ⟨z, hz1.1, dist_comm y z ▸ hz2, hz1.2⟩
      by_contra hne0
      obtain ⟨η, hη, hη_ball⟩ := Metric.continuousWithinAt_iff.mp hcont_at |deriv f y|
        (abs_pos.mpr hne0)
      obtain ⟨z, hzs, hzy, hdz⟩ := hcl_nhd η hη
      have hdiff := hη_ball hzs hzy
      rw [hdz, Real.dist_eq, zero_sub, abs_neg] at hdiff
      exact hdiff.false
    have hf_const : f (c + δ / 2) = f c := by
      have hdiff_on : ∀ y ∈ Icc c (c + δ / 2), HasDerivWithinAt f 0 (Icc c (c + δ / 2)) y :=
        fun y hy ↦ (hzero_Icc y hy ▸ hderiv y (hIcc_s hy)).hasDerivWithinAt
      exact Convex.is_const_of_fderivWithin_eq_zero (𝕜 := ℝ) (convex_Icc c (c + δ / 2))
        (fun y hy ↦ (hdiff_on y hy).differentiableWithinAt) (fun y hy ↦ by
          rw [HasFDerivWithinAt.fderivWithin ((hdiff_on y hy).hasFDerivWithinAt)
            (uniqueDiffOn_Icc (by linarith) y hy)]
          ext; simp)
        ⟨by linarith, le_rfl⟩ ⟨le_rfl, by linarith⟩
    have hlt : f c < f (c + δ / 2) :=
      hsm (hIcc_s ⟨le_rfl, by linarith⟩) (hIcc_s ⟨by linarith, le_rfl⟩) (by linarith)
    linarith
  · rintro ⟨hnn, hnd⟩
    have hmono : MonotoneOn f s :=
      monotoneOn_of_deriv_nonneg hs_ord.convex (hf.continuousOn)
        (fun x hx ↦ (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
        (fun x hx ↦ hnn x (interior_subset hx))
    intro x₁ hx₁ x₂ hx₂ hlt
    refine lt_of_le_of_ne (hmono hx₁ hx₂ hlt.le) fun heq ↦ ?_
    have hIcc : Icc x₁ x₂ ⊆ s := hs_ord.out hx₁ hx₂
    have hconst : ∀ y ∈ Icc x₁ x₂, f y = f x₁ := fun y hy ↦
      le_antisymm (heq ▸ hmono (hIcc hy) hx₂ hy.2) (hmono hx₁ (hIcc hy) hy.1)
    have hIoo_sub : Ioo x₁ x₂ ⊆ {x ∈ s | deriv f x = 0} := fun y hy ↦ by
      refine ⟨hIcc (Ioo_subset_Icc_self hy), ?_⟩
      have hcon : (fun z ↦ f z) =ᶠ[𝓝 y] (fun _ ↦ f x₁) :=
        Filter.eventually_of_mem (Ioo_mem_nhds hy.1 hy.2) fun z hz ↦
          hconst z (Ioo_subset_Icc_self hz)
      rw [hcon.deriv_eq, deriv_const]
    have hne_int : (interior (closure {x ∈ s | deriv f x = 0})).Nonempty :=
      ⟨(x₁ + x₂) / 2, interior_mono (hIoo_sub.trans subset_closure) (by
        rw [isOpen_Ioo.interior_eq]; exact ⟨by linarith, by linarith⟩)⟩
    rw [IsNowhereDense] at hnd
    exact (Set.nonempty_iff_ne_empty.mp hne_int) hnd

/-- **Lemma C.3(b) (`\label{lem:nowhere dense}`, `July26.tex:1392-1411`)**: for a strictly
increasing `C¹` function `f` on an open interval `s`, a compact `K ⊆ {x ∈ s | 0 < deriv f x}`, and
any `C¹` function `g` on `s` vanishing off `K`, there exists `ε' > 0` such that `f + ε • g` is
strictly increasing on `s` for all `|ε| ≤ ε'`. -/
theorem strictMonoOn_add_smul_of_compact_subset {s : Set ℝ} (hs_open : IsOpen s)
    (hs_ord : s.OrdConnected) {f g : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f s) (hf_mono : StrictMonoOn f s)
    (hg : ContDiffOn ℝ 1 g s) {K : Set ℝ} (hK_comp : IsCompact K)
    (hK_sub : K ⊆ {x ∈ s | 0 < deriv f x}) (hg_supp : ∀ x ∈ s \ K, g x = 0) :
    ∃ ε' > (0 : ℝ), ∀ ε ∈ Icc (-ε') ε', StrictMonoOn (fun x ↦ f x + ε * g x) s := by
  have hKs : K ⊆ s := fun x hx ↦ (hK_sub hx).1
  have hf_cont_d : ContinuousOn (deriv f) s :=
    (hf.continuousOn_derivWithin hs_open.uniqueDiffOn le_rfl).congr fun x hx ↦
      (derivWithin_of_isOpen hs_open hx).symm
  have hg_cont_d : ContinuousOn (deriv g) s :=
    (hg.continuousOn_derivWithin hs_open.uniqueDiffOn le_rfl).congr fun x hx ↦
      (derivWithin_of_isOpen hs_open hx).symm
  have hg_deriv_zero : ∀ x ∈ s \ K, deriv g x = 0 := fun x hx ↦ by
    have hU : s ∩ Kᶜ ∈ 𝓝 x := (hs_open.inter hK_comp.isClosed.isOpen_compl).mem_nhds hx
    have hcon : g =ᶠ[𝓝 x] 0 := Filter.eventually_of_mem hU fun y hy ↦ hg_supp y hy
    rw [hcon.deriv_eq]
    exact deriv_const x 0
  by_cases hK_ne : K.Nonempty
  · obtain ⟨x₁, hx₁, hx₁_min⟩ := hK_comp.exists_isMinOn hK_ne (hf_cont_d.mono hKs)
    obtain ⟨x₂, hx₂, hx₂_max⟩ := hK_comp.exists_isMaxOn hK_ne
      ((continuous_abs.comp_continuousOn hg_cont_d).mono hKs)
    set c₁ : ℝ := deriv f x₁
    set c₂ : ℝ := |deriv g x₂|
    have hc₁ : 0 < c₁ := (hK_sub hx₁).2
    have hc₂ : 0 ≤ c₂ := abs_nonneg _
    set ε' : ℝ := c₁ / (c₂ + 1)
    have hε' : 0 < ε' := div_pos hc₁ (by linarith)
    refine ⟨ε', hε', fun ε hε ↦ ?_⟩
    have hcomb_c1 : ContDiffOn ℝ 1 (fun x ↦ f x + ε * g x) s :=
      hf.add (contDiffOn_const.mul hg)
    have hderiv_eq : ∀ x ∈ s, deriv (fun t ↦ f t + ε * g t) x = deriv f x + ε * deriv g x :=
      fun x hx ↦ by
        have hdf := ((hf.differentiableOn one_ne_zero).differentiableAt (hs_open.mem_nhds hx))
        have hdg := ((hg.differentiableOn one_ne_zero).differentiableAt (hs_open.mem_nhds hx))
        exact (hdf.hasDerivAt.add (hdg.hasDerivAt.const_mul ε)).deriv
    have hnd_f := (strictMonoOn_iff_nonneg_isNowhereDense_deriv_zero hs_open hs_ord hf).mp hf_mono
    refine (strictMonoOn_iff_nonneg_isNowhereDense_deriv_zero hs_open hs_ord hcomb_c1).mpr ⟨?_, ?_⟩
    · intro x hx
      rw [hderiv_eq x hx]
      by_cases hxK : x ∈ K
      · have hfx : c₁ ≤ deriv f x := hx₁_min hxK
        have hgx : |deriv g x| ≤ c₂ := hx₂_max hxK
        have hε_abs : |ε| ≤ c₁ / (c₂ + 1) := abs_le.mpr hε
        have hbound : |ε * deriv g x| < c₁ := by
          rw [abs_mul]
          calc |ε| * |deriv g x| ≤ (c₁ / (c₂ + 1)) * c₂ :=
                mul_le_mul hε_abs hgx (abs_nonneg _) (by positivity)
            _ < c₁ := by
                rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
                nlinarith
        linarith [(abs_lt.mp hbound).1]
      · rw [hg_deriv_zero x ⟨hx, hxK⟩, mul_zero, add_zero]
        exact hnd_f.1 x hx
    · have hsub_eq : {x ∈ s | deriv (fun t ↦ f t + ε * g t) x = 0} =
          {x ∈ s | deriv f x = 0} := by
        ext x; simp only [mem_ofPred_eq]
        constructor
        · rintro ⟨hx, hdx⟩
          rw [hderiv_eq x hx] at hdx
          by_cases hxK : x ∈ K
          · exfalso
            have hfx : c₁ ≤ deriv f x := hx₁_min hxK
            have hgx : |deriv g x| ≤ c₂ := hx₂_max hxK
            have hε_abs : |ε| ≤ c₁ / (c₂ + 1) := abs_le.mpr hε
            have hbound : |ε * deriv g x| < c₁ := by
              rw [abs_mul]
              calc |ε| * |deriv g x| ≤ (c₁ / (c₂ + 1)) * c₂ :=
                    mul_le_mul hε_abs hgx (abs_nonneg _) (by positivity)
                _ < c₁ := by rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]; nlinarith
            linarith [(abs_lt.mp hbound).1]
          · rw [hg_deriv_zero x ⟨hx, hxK⟩, mul_zero, add_zero] at hdx
            exact ⟨hx, hdx⟩
        · rintro ⟨hx, hfx⟩
          refine ⟨hx, ?_⟩
          rw [hderiv_eq x hx, hfx, zero_add]
          have hxK : x ∉ K := fun hmem ↦ (hK_sub hmem).2.ne' hfx
          rw [hg_deriv_zero x ⟨hx, hxK⟩, mul_zero]
      rw [hsub_eq]
      exact hnd_f.2
  · rw [Set.not_nonempty_iff_eq_empty] at hK_ne
    refine ⟨1, zero_lt_one, fun ε _ ↦ ?_⟩
    have heq : EqOn (fun x ↦ f x + ε * g x) f s := fun x hx ↦ by
      dsimp only
      rw [hg_supp x ⟨hx, by simp [hK_ne]⟩, mul_zero, add_zero]
    exact fun x₁ hx₁ x₂ hx₂ hlt ↦ by rw [heq hx₁, heq hx₂]; exact hf_mono hx₁ hx₂ hlt

end NowhereDenseAndPerturbation

section IntegrationByParts

private lemma setIntegral_Ioc_mul_survival_eq_fubini {f g : ℝ → ℝ}
    (hf_int : IntegrableOn f (Ici 0)) (hg_loc : LocallyIntegrableOn g (Ici 0))
    {y : ℝ} (hy : 0 ≤ y) :
    (∫ x in (0 : ℝ)..y, g x * ∫ t in Ioi x, f t) =
      (∫ t in (0 : ℝ)..y, (∫ u in (0 : ℝ)..t, g u) * f t) +
        (∫ u in (0 : ℝ)..y, g u) * ∫ t in Ioi y, f t := by
  let G : ℝ → ℝ := fun t ↦ ∫ u in (0 : ℝ)..t, g u
  have hg_y : IntegrableOn g (Ioc 0 y) :=
    (hg_loc.integrableOn_compact_subset Icc_subset_Ici_self isCompact_Icc).mono_set
      Ioc_subset_Icc_self
  have hf_y : IntegrableOn f (Ioc 0 y) := hf_int.mono_set fun _ h ↦ h.1.le
  have hFy_int : IntegrableOn (fun x ↦ g x * ∫ t in Ioi y, f t) (Ioc 0 y) :=
    hg_y.mul_const _
  have hsplit_x : ∀ x ∈ Ioc (0 : ℝ) y,
      (∫ t in Ioi x, f t) = (∫ t in Ioc x y, f t) + ∫ t in Ioi y, f t := fun x hx ↦ by
    have hunion : Ioi x = Ioc x y ∪ Ioi y := by
      ext t; simp only [mem_Ioi, mem_union, mem_Ioc]
      exact ⟨fun ht ↦ (le_or_gt t y).imp (fun h ↦ ⟨ht, h⟩) id,
        fun h ↦ h.elim And.left (hx.2.trans_lt ·)⟩
    have hdisj : Disjoint (Ioc x y) (Ioi y) := Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.not_ge h1.2
    rw [hunion, setIntegral_union hdisj measurableSet_Ioi
      (hf_int.mono_set fun _ h ↦ hx.1.le.trans h.1.le) (hf_int.mono_set (Ioi_subset_Ici hy))]
  have hprod_int : Integrable (Function.uncurry fun x t : ℝ ↦
      if x < t then g x * f t else 0) ((volume.restrict (Ioc 0 y)).prod
        (volume.restrict (Ioc 0 y))) := by
    have hmul : Integrable (fun p : ℝ × ℝ ↦ g p.1 * f p.2)
        ((volume.restrict (Ioc 0 y)).prod (volume.restrict (Ioc 0 y))) :=
      hg_y.integrable.mul_prod hf_y.integrable
    exact hmul.indicator (measurableSet_lt measurable_fst measurable_snd) |>.congr
      (ae_of_all _ fun p ↦ by simp [Set.indicator, Function.uncurry])
  have htri_swap := integral_integral_swap hprod_int
  have hL : (∫ x in Ioc 0 y, ∫ t in Ioc 0 y, if x < t then g x * f t else 0) =
      ∫ x in Ioc 0 y, g x * ∫ t in Ioc x y, f t := by
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
    have heq : (fun t ↦ if x < t then g x * f t else 0) =
        (Ioi x).indicator (fun t ↦ g x * f t) := by
      ext t; by_cases h : x < t <;> simp [Set.indicator, h]
    rw [heq, setIntegral_indicator measurableSet_Ioi, Ioc_inter_Ioi, max_eq_right hx.1.le,
      MeasureTheory.integral_const_mul]
  have hR : (∫ t in Ioc 0 y, ∫ x in Ioc 0 y, if x < t then g x * f t else 0) =
      ∫ t in Ioc 0 y, G t * f t := by
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    have heq : (fun x ↦ if x < t then g x * f t else 0) =
        (Iio t).indicator (fun x ↦ g x * f t) := by
      ext x; by_cases h : x < t <;> simp [Set.indicator, h]
    have hinter : Ioc (0 : ℝ) y ∩ Iio t = Ioo 0 t := by
      ext x; simp only [mem_inter_iff, mem_Ioc, mem_Iio, mem_Ioo]
      exact ⟨fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.le.trans ht.2⟩, h2⟩⟩
    rw [heq, setIntegral_indicator measurableSet_Iio, hinter,
      MeasureTheory.integral_mul_const, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le ht.1.le]
  have htri_eq : (∫ x in Ioc 0 y, g x * ∫ t in Ioc x y, f t) = ∫ t in Ioc 0 y, G t * f t :=
    hL.symm.trans (htri_swap.trans hR)
  have htri_int' : IntegrableOn (fun x ↦ g x * ∫ t in Ioc x y, f t) (Ioc 0 y) := by
    have hbound : ∃ M : ℝ, ∀ x ∈ Ioc 0 y, ‖∫ t in Ioc x y, f t‖ ≤ M :=
      ⟨∫ t in Ioc 0 y, ‖f t‖, fun x hx ↦
        (MeasureTheory.norm_integral_le_integral_norm _).trans (setIntegral_mono_set hf_y.norm
          (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (Ioc_subset_Ioc_left hx.1.le).eventuallySubset)⟩
    obtain ⟨M, hM⟩ := hbound
    refine (hg_y.norm.const_mul M).mono' ?_ ?_
    · have hmeas_inner : AEStronglyMeasurable
          (fun x ↦ ∫ t in Ioc 0 y, if x < t then g x * f t else 0)
          (volume.restrict (Ioc 0 y)) := hprod_int.integral_prod_left.aestronglyMeasurable
      refine hmeas_inner.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      have heq : (fun t ↦ if x < t then g x * f t else 0) =
          (Ioi x).indicator (fun t ↦ g x * f t) := by
        ext t; by_cases h : x < t <;> simp [Set.indicator, h]
      rw [heq, setIntegral_indicator measurableSet_Ioi, Ioc_inter_Ioi, max_eq_right hx.1.le,
        MeasureTheory.integral_const_mul]
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      rw [norm_mul, mul_comm M]
      exact mul_le_mul_of_nonneg_left (hM x hx) (norm_nonneg _)
  rw [intervalIntegral.integral_of_le hy, intervalIntegral.integral_of_le hy,
    intervalIntegral.integral_of_le hy]
  calc ∫ x in Ioc 0 y, g x * ∫ t in Ioi x, f t
      = ∫ x in Ioc 0 y, ((g x * ∫ t in Ioc x y, f t) + g x * ∫ t in Ioi y, f t) := by
          refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
          rw [hsplit_x x hx, mul_add]
    _ = (∫ x in Ioc 0 y, g x * ∫ t in Ioc x y, f t) +
          ∫ x in Ioc 0 y, g x * ∫ t in Ioi y, f t :=
          MeasureTheory.integral_add htri_int' hFy_int
    _ = (∫ t in Ioc 0 y, G t * f t) + (∫ u in Ioc 0 y, g u) * ∫ t in Ioi y, f t := by
          rw [htri_eq, MeasureTheory.integral_mul_const]

/-- **Repaired Lemma C.2 (`\label{lem:int by parts}`, improper form on `[0, ∞)`)**: if `f ≥ 0`
is integrable on `[0, ∞)`, `g` is locally integrable on `[0, ∞)`, `G(x) = ∫_0^x g`,
`\ol F(x) = ∫_x^∞ f`, and `|G(x)| ≤ H(x)` for a nondecreasing `H` with `∫_0^∞ H f < ∞`, then
`G f ∈ L¹([0, ∞))`, `G(y) \ol F(y) → 0`, and `∫_0^y g \ol F → +∫_0^∞ G f` as `y → ∞`
(positive sign `+`, correcting the minus sign in `July26.tex:1371`). -/
theorem tendsto_integral_mul_survival_atTop
    {f g H : ℝ → ℝ} (hf_nn : ∀ x ≥ 0, 0 ≤ f x) (hf_int : IntegrableOn f (Ici 0))
    (hg_loc : LocallyIntegrableOn g (Ici 0))
    (hH_mono : MonotoneOn H (Ici 0))
    (hGH : ∀ x ≥ 0, |∫ t in (0 : ℝ)..x, g t| ≤ H x)
    (hHf_int : IntegrableOn (fun x ↦ H x * f x) (Ici 0)) :
    IntegrableOn (fun x ↦ (∫ t in (0 : ℝ)..x, g t) * f x) (Ici 0) ∧
      Tendsto (fun y ↦ (∫ t in (0 : ℝ)..y, g t) * ∫ t in Ioi y, f t) atTop (𝓝 0) ∧
      Tendsto (fun y ↦ ∫ x in (0 : ℝ)..y, g x * ∫ t in Ioi x, f t) atTop
        (𝓝 (∫ x in Ici 0, (∫ t in (0 : ℝ)..x, g t) * f x)) := by
  let G : ℝ → ℝ := fun x ↦ ∫ t in (0 : ℝ)..x, g t
  have hG_cont : ContinuousOn G (Ici 0) := fun x hx ↦ by
    have hx0 : (0 : ℝ) ≤ x := hx
    have hg_ivl : ContinuousOn (fun y ↦ ∫ t in (0 : ℝ)..y, g t) (Icc 0 (x + 1)) := by
      have hint : IntegrableOn g (uIcc 0 (x + 1)) := by
        rw [uIcc_of_le (by linarith [hx0])]
        exact hg_loc.integrableOn_compact_subset Icc_subset_Ici_self isCompact_Icc
      rw [← uIcc_of_le (by linarith [hx0])]
      exact intervalIntegral.continuousOn_primitive_interval hint
    have hnhd : Icc (0 : ℝ) (x + 1) ∈ 𝓝[Ici 0] x :=
      mem_nhdsWithin.mpr ⟨Iio (x + 1), isOpen_Iio, mem_Iio.mpr (lt_add_one x),
        fun z hz ↦ ⟨mem_Ici.mp hz.2, (mem_Iio.mp hz.1).le⟩⟩
    exact (hg_ivl x ⟨hx0, by linarith [hx0]⟩).mono_left (nhdsWithin_le_of_mem hnhd)
  have hGf_int : IntegrableOn (fun x ↦ G x * f x) (Ici 0) := by
    refine hHf_int.mono' ((hG_cont.aestronglyMeasurable measurableSet_Ici).mul
      hf_int.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
    simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf_nn x hx)]
    exact mul_le_mul_of_nonneg_right (hGH x hx) (hf_nn x hx)
  have hbd_zero : Tendsto (fun y ↦ G y * ∫ t in Ioi y, f t) atTop (𝓝 0) := by
    have htail : Tendsto (fun y ↦ ∫ x in Ioi y, H x * f x) atTop (𝓝 0) := by
      have h0 : ∫ x in ⋂ y : ℝ, Ioi y, H x * f x = 0 := by
        have hempty : (⋂ y : ℝ, Ioi y) = ∅ :=
          Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ((mem_iInter.mp hx) x).false
        rw [hempty, setIntegral_empty]
      rw [← h0]
      exact tendsto_setIntegral_of_antitone (fun _ ↦ measurableSet_Ioi)
        (fun _ _ h ↦ Ioi_subset_Ioi h) ⟨0, hHf_int.mono_set Ioi_subset_Ici_self⟩
    have hle : ∀ᶠ y in atTop, |G y * ∫ t in Ioi y, f t| ≤ ∫ x in Ioi y, H x * f x := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with y hy
      have hf_Ioi_nn : 0 ≤ ∫ t in Ioi y, f t :=
        setIntegral_nonneg measurableSet_Ioi fun t ht ↦ hf_nn t (hy.trans ht.le)
      have hf_Ioi_int : IntegrableOn f (Ioi y) := hf_int.mono_set (Ioi_subset_Ici hy)
      have hHf_Ioi_int : IntegrableOn (fun t ↦ H t * f t) (Ioi y) :=
        hHf_int.mono_set (Ioi_subset_Ici hy)
      rw [abs_mul, abs_of_nonneg hf_Ioi_nn]
      calc |G y| * ∫ t in Ioi y, f t ≤ H y * ∫ t in Ioi y, f t :=
            mul_le_mul_of_nonneg_right (hGH y hy) hf_Ioi_nn
        _ = ∫ t in Ioi y, H y * f t := (MeasureTheory.integral_const_mul (H y) _).symm
        _ ≤ ∫ t in Ioi y, H t * f t := by
            refine setIntegral_mono_on (hf_Ioi_int.const_mul (H y)) hHf_Ioi_int
              measurableSet_Ioi fun t ht ↦ ?_
            exact mul_le_mul_of_nonneg_right (hH_mono hy (hy.trans ht.le) ht.le)
              (hf_nn t (hy.trans ht.le))
    rw [tendsto_zero_iff_abs_tendsto_zero]
    exact squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) hle htail
  have hmain_int : Tendsto (fun y ↦ ∫ t in (0 : ℝ)..y, G t * f t) atTop
      (𝓝 (∫ x in Ici 0, G x * f x)) := by
    have heq : ∫ x in Ioi 0, G x * f x = ∫ x in Ici 0, G x * f x :=
      setIntegral_congr_set Ioi_ae_eq_Ici
    rw [← heq]
    exact intervalIntegral_tendsto_integral_Ioi 0 (hGf_int.mono_set Ioi_subset_Ici_self) tendsto_id
  refine ⟨hGf_int, hbd_zero, ?_⟩
  have heq_fub : (fun y ↦ ∫ x in (0 : ℝ)..y, g x * ∫ t in Ioi x, f t) =ᶠ[atTop]
      fun y ↦ (∫ t in (0 : ℝ)..y, G t * f t) + G y * ∫ t in Ioi y, f t := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with y hy
    exact setIntegral_Ioc_mul_survival_eq_fubini hf_int hg_loc hy
  refine Tendsto.congr' heq_fub.symm ?_
  simpa only [add_zero] using hmain_int.add hbd_zero

/-- **Repaired Lemma C.2 (`\label{lem:int by parts}`, Lebesgue form on `[0, ∞)`)**: if `f ≥ 0`
is integrable on `[0, ∞)`, `g` is locally integrable on `[0, ∞)`, and
`x ↦ (∫_0^x |g|) * f x` is integrable on `[0, ∞)`, then both `g * \ol F` and `G * f` are
integrable on `[0, ∞)` and satisfy `∫_0^∞ g \ol F = +∫_0^∞ G f`. -/
theorem setIntegral_mul_survival_eq
    {f g : ℝ → ℝ} (hf_nn : ∀ x ≥ 0, 0 ≤ f x) (hf_int : IntegrableOn f (Ici 0))
    (hg_loc : LocallyIntegrableOn g (Ici 0))
    (hgf_int : IntegrableOn (fun x ↦ (∫ t in (0 : ℝ)..x, |g t|) * f x) (Ici 0)) :
    IntegrableOn (fun x ↦ g x * ∫ t in Ioi x, f t) (Ici 0) ∧
      IntegrableOn (fun x ↦ (∫ t in (0 : ℝ)..x, g t) * f x) (Ici 0) ∧
      (∫ x in Ici 0, g x * ∫ t in Ioi x, f t) =
        ∫ x in Ici 0, (∫ t in (0 : ℝ)..x, g t) * f x := by
  let H : ℝ → ℝ := fun x ↦ ∫ t in (0 : ℝ)..x, |g t|
  have hH_mono : MonotoneOn H (Ici 0) := by
    intro a ha b hb hab
    dsimp [H]
    rw [intervalIntegral.integral_of_le ha, intervalIntegral.integral_of_le hb]
    have hb_int : IntegrableOn (fun t ↦ |g t|) (Ioc 0 b) :=
      ((hg_loc.integrableOn_compact_subset Icc_subset_Ici_self isCompact_Icc).mono_set
        Ioc_subset_Icc_self).norm
    exact setIntegral_mono_set hb_int (Eventually.of_forall fun _ ↦ abs_nonneg _)
      (Ioc_subset_Ioc_right hab).eventuallySubset
  have hGH : ∀ x ≥ 0, |∫ t in (0 : ℝ)..x, g t| ≤ H x := fun x hx ↦ by
    simpa only [H, Real.norm_eq_abs] using intervalIntegral.norm_integral_le_integral_norm
      (f := g) hx
  obtain ⟨hGf_int, _, htend_G⟩ := tendsto_integral_mul_survival_atTop hf_nn hf_int hg_loc
    hH_mono hGH hgf_int
  have hsurv_int : IntegrableOn (fun x ↦ g x * ∫ t in Ioi x, f t) (Ici 0) := by
    have hcont_surv : ContinuousOn (fun x ↦ ∫ t in Ioi x, f t) (Ici 0) := fun x hx ↦ by
      have hx0 : (0 : ℝ) ≤ x := hx
      have hf_ivl : IntegrableOn f (uIcc 0 (x + 1)) := by
        rw [uIcc_of_le (by linarith [hx0])]
        exact hf_int.mono_set Icc_subset_Ici_self
      have hc : ContinuousOn (fun y ↦ (∫ t in Ici 0, f t) - ∫ t in (0 : ℝ)..y, f t)
          (Icc 0 (x + 1)) := by
        refine continuousOn_const.sub ?_
        rw [← uIcc_of_le (by linarith [hx0])]
        exact intervalIntegral.continuousOn_primitive_interval hf_ivl
      have hnhd : Icc (0 : ℝ) (x + 1) ∈ 𝓝[Ici 0] x :=
        mem_nhdsWithin.mpr ⟨Iio (x + 1), isOpen_Iio, mem_Iio.mpr (lt_add_one x),
          fun z hz ↦ ⟨mem_Ici.mp hz.2, (mem_Iio.mp hz.1).le⟩⟩
      have hFx : ContinuousWithinAt (fun y ↦ (∫ t in Ici 0, f t) - ∫ t in (0 : ℝ)..y, f t)
          (Ici 0) x := (hc x ⟨hx0, by linarith [hx0]⟩).mono_left (nhdsWithin_le_of_mem hnhd)
      have hpart_eq : ∀ y ∈ Ici (0 : ℝ),
          (∫ t in Ioi y, f t) = (∫ t in Ici 0, f t) - ∫ t in (0 : ℝ)..y, f t := fun y hy ↦ by
        have hy0 : (0 : ℝ) ≤ y := hy
        have hpart : (∫ t in Ici 0, f t) = (∫ t in (0 : ℝ)..y, f t) + ∫ t in Ioi y, f t := by
          rw [intervalIntegral.integral_of_le hy0, ← setIntegral_congr_set Ioi_ae_eq_Ici]
          have hdisj : Disjoint (Ioc 0 y) (Ioi y) :=
            Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.not_ge h1.2
          have hu' : Ioi (0 : ℝ) = Ioc 0 y ∪ Ioi y := by
            ext t; simp only [mem_Ioi, mem_union, mem_Ioc]
            exact ⟨fun h ↦ (le_or_gt t y).imp (fun h1 ↦ ⟨h, h1⟩) id,
              fun h ↦ h.elim And.left fun ht ↦ hy0.trans_lt ht⟩
          rw [hu', setIntegral_union hdisj measurableSet_Ioi
            (hf_int.mono_set (fun _ h ↦ h.1.le)) (hf_int.mono_set (Ioi_subset_Ici hy0))]
        linarith
      exact hFx.congr hpart_eq (hpart_eq x hx)
    have hmeas_surv : AEStronglyMeasurable (fun x ↦ ∫ t in Ioi x, f t)
        (volume.restrict (Ici 0)) := hcont_surv.aestronglyMeasurable measurableSet_Ici
    have hg_aem : AEStronglyMeasurable g (volume.restrict (Ici 0)) := hg_loc.aestronglyMeasurable
    have hmeas : AEStronglyMeasurable (fun x ↦ g x * ∫ t in Ioi x, f t)
        (volume.restrict (Ici 0)) := hg_aem.mul hmeas_surv
    have hfin : HasFiniteIntegral (fun x ↦ g x * ∫ t in Ioi x, f t) (volume.restrict (Ici 0)) := by
      let μ : Measure ℝ := volume.restrict (Ici 0)
      have hμ_sf : SFinite μ := inferInstance
      let g₀ : ℝ → ℝ := hg_aem.mk g
      let f₀ : ℝ → ℝ := hf_int.aestronglyMeasurable.mk f
      have hg_meas : Measurable g₀ := hg_aem.stronglyMeasurable_mk.measurable
      have hf_meas : Measurable f₀ := hf_int.aestronglyMeasurable.stronglyMeasurable_mk.measurable
      have hg_ae : g =ᵐ[μ] g₀ := hg_aem.ae_eq_mk
      have hf_ae : f =ᵐ[μ] f₀ := hf_int.aestronglyMeasurable.ae_eq_mk
      let Φ : ℝ → ℝ → ℝ≥0∞ :=
        fun x t ↦ if x < t then ENNReal.ofReal |g₀ x| * ENNReal.ofReal (f₀ t) else 0
      have hΦ_meas : Measurable (Function.uncurry Φ) := by
        refine Measurable.ite (measurableSet_lt measurable_fst measurable_snd) ?_ measurable_const
        exact ((continuous_abs.measurable.comp hg_meas).ennreal_ofReal.comp measurable_fst).mul
          ((hf_meas.ennreal_ofReal).comp measurable_snd)
      have hswap := lintegral_lintegral_swap (μ := μ) (ν := μ) hΦ_meas.aemeasurable
      have hLHS : (∫⁻ x, ∫⁻ t, Φ x t ∂μ ∂μ) =
          ∫⁻ x, ‖g x * ∫ t in Ioi x, f t‖ₑ ∂μ := by
        refine lintegral_congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ici, hg_ae] with x hx hxg
        have hIoi_eq : (∫⁻ t, Φ x t ∂μ) =
            ENNReal.ofReal |g₀ x| * ∫⁻ t in Ioi x, ENNReal.ofReal (f t) := by
          have hset : (fun t ↦ Φ x t) =
              (Ioi x).indicator (fun t ↦ ENNReal.ofReal |g₀ x| * ENNReal.ofReal (f₀ t)) := by
            ext t; by_cases ht : x < t <;> simp [Φ, Set.indicator, ht]
          have hinter : Ioi x ∩ Ici 0 = Ioi x := by
            ext t; simp only [mem_inter_iff, mem_Ioi, mem_Ici]
            exact ⟨And.left, fun h ↦ ⟨h, (hx : (0 : ℝ) ≤ x).trans h.le⟩⟩
          rw [hset, setLIntegral_indicator measurableSet_Ioi, hinter,
            lintegral_const_mul _ hf_meas.ennreal_ofReal]
          congr 1
          refine lintegral_congr_ae ?_
          filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioi_subset_Ici hx) hf_ae] with t ht
          rw [← ht]
        have hf_Ioi_nn : ∀ t ∈ Ioi x, 0 ≤ f t := fun t ht ↦ hf_nn t (hx.trans ht.le)
        have h_ofReal_int : (∫⁻ t in Ioi x, ENNReal.ofReal (f t)) =
            ENNReal.ofReal (∫ t in Ioi x, f t) :=
          (ofReal_integral_eq_lintegral_ofReal (hf_int.mono_set (Ioi_subset_Ici hx))
            (ae_restrict_of_forall_mem measurableSet_Ioi hf_Ioi_nn)).symm
        have hf_int_nn : 0 ≤ ∫ t in Ioi x, f t :=
          setIntegral_nonneg measurableSet_Ioi hf_Ioi_nn
        calc ∫⁻ t, Φ x t ∂μ
            = ENNReal.ofReal |g x * ∫ t in Ioi x, f t| := by
                rw [hIoi_eq, h_ofReal_int, ← ENNReal.ofReal_mul (abs_nonneg _), ← hxg,
                  abs_mul, abs_of_nonneg hf_int_nn]
          _ = ‖g x * ∫ t in Ioi x, f t‖ₑ := (Real.eNorm_eq_ofReal_abs _).symm
      have hRHS : (∫⁻ t, ∫⁻ x, Φ x t ∂μ ∂μ) =
          ∫⁻ t, ‖(∫ u in (0 : ℝ)..t, |g u|) * f t‖ₑ ∂μ := by
        refine lintegral_congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ici, hf_ae] with t ht htf
        have hIic_eq : (∫⁻ x, Φ x t ∂μ) =
            (∫⁻ x in Ioc 0 t, ENNReal.ofReal |g x|) * ENNReal.ofReal (f₀ t) := by
          have hset : (fun x ↦ Φ x t) =
              (Iio t).indicator (fun x ↦ ENNReal.ofReal |g₀ x| * ENNReal.ofReal (f₀ t)) := by
            ext x; by_cases hx : x < t <;> simp [Φ, Set.indicator, hx]
          have hg_abs_meas : Measurable fun x ↦ ENNReal.ofReal |g₀ x| :=
            (continuous_abs.measurable.comp hg_meas).ennreal_ofReal
          rw [hset, setLIntegral_indicator measurableSet_Iio, Iio_inter_Ici,
            lintegral_mul_const _ hg_abs_meas]
          congr 1
          rw [Measure.restrict_congr_set (Ico_ae_eq_Ioc : (Ico 0 t : Set ℝ) =ᵐ[volume] Ioc 0 t)]
          refine lintegral_congr_ae ?_
          filter_upwards [ae_restrict_of_ae_restrict_of_subset (fun _ h ↦ h.1.le) hg_ae] with x hx
          rw [← hx]
        have hg_Ioc_int : IntegrableOn (fun x ↦ |g x|) (Ioc 0 t) :=
          ((hg_loc.integrableOn_compact_subset Icc_subset_Ici_self isCompact_Icc).mono_set
            Ioc_subset_Icc_self).norm
        have h_ofReal_g : (∫⁻ x in Ioc 0 t, ENNReal.ofReal |g x|) =
            ENNReal.ofReal (∫ x in (0 : ℝ)..t, |g x|) := by
          rw [intervalIntegral.integral_of_le ht]
          exact (ofReal_integral_eq_lintegral_ofReal hg_Ioc_int
            (Eventually.of_forall fun _ ↦ abs_nonneg _)).symm
        have hH_nn : 0 ≤ ∫ u in (0 : ℝ)..t, |g u| :=
          intervalIntegral.integral_nonneg ht fun _ _ ↦ abs_nonneg _
        calc ∫⁻ x, Φ x t ∂μ
            = ENNReal.ofReal |(∫ u in (0 : ℝ)..t, |g u|) * f t| := by
                rw [hIic_eq, h_ofReal_g, ← htf, ← ENNReal.ofReal_mul hH_nn,
                  abs_of_nonneg (mul_nonneg hH_nn (hf_nn t ht))]
          _ = ‖(∫ u in (0 : ℝ)..t, |g u|) * f t‖ₑ := (Real.eNorm_eq_ofReal_abs _).symm
      rw [HasFiniteIntegral, ← hLHS, hswap, hRHS]
      exact hgf_int.hasFiniteIntegral
    exact ⟨hmeas, hfin⟩
  refine ⟨hsurv_int, hGf_int, ?_⟩
  have htend_surv : Tendsto (fun y ↦ ∫ x in (0 : ℝ)..y, g x * ∫ t in Ioi x, f t) atTop
      (𝓝 (∫ x in Ici 0, g x * ∫ t in Ioi x, f t)) := by
    have heq : ∫ x in Ioi 0, g x * ∫ t in Ioi x, f t =
        ∫ x in Ici 0, g x * ∫ t in Ioi x, f t :=
      setIntegral_congr_set Ioi_ae_eq_Ici
    rw [← heq]
    exact intervalIntegral_tendsto_integral_Ioi 0 (hsurv_int.mono_set Ioi_subset_Ici_self)
      tendsto_id
  exact tendsto_nhds_unique htend_surv htend_G

/-- **Repaired Lemma C.2 (`\label{lem:int by parts}`, nonnegative Lebesgue form on `[0, ∞)`)**:
if `f ≥ 0` and `g ≥ 0` with `f ∈ L¹([0, ∞))`, `g ∈ L¹_loc([0, ∞))`, and `G f ∈ L¹([0, ∞))`, then
`g \ol F ∈ L¹([0, ∞))` and `∫_0^∞ g \ol F = +∫_0^∞ G f`. -/
theorem setIntegral_mul_survival_eq_of_nonneg
    {f g : ℝ → ℝ} (hf_nn : ∀ x ≥ 0, 0 ≤ f x) (hf_int : IntegrableOn f (Ici 0))
    (hg_nn : ∀ x ≥ 0, 0 ≤ g x) (hg_loc : LocallyIntegrableOn g (Ici 0))
    (hGf_int : IntegrableOn (fun x ↦ (∫ t in (0 : ℝ)..x, g t) * f x) (Ici 0)) :
    IntegrableOn (fun x ↦ g x * ∫ t in Ioi x, f t) (Ici 0) ∧
      (∫ x in Ici 0, g x * ∫ t in Ioi x, f t) =
        ∫ x in Ici 0, (∫ t in (0 : ℝ)..x, g t) * f x := by
  have hcon : IntegrableOn (fun x ↦ (∫ t in (0 : ℝ)..x, |g t|) * f x) (Ici 0) :=
    hGf_int.congr_fun (fun x hx ↦ by
      have heq : (∫ t in (0 : ℝ)..x, |g t|) = ∫ t in (0 : ℝ)..x, g t := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards with t ht
        rw [Set.uIoc_of_le hx] at ht
        exact abs_of_nonneg (hg_nn t ht.1.le)
      rw [heq]) measurableSet_Ici
  obtain ⟨h1, _, h3⟩ := setIntegral_mul_survival_eq hf_nn hf_int hg_loc hcon
  exact ⟨h1, h3⟩

/-- **Repaired Lemma C.2 (`\label{lem:int by parts}`, improper form on `(-∞, 0]`)**: if `f ≥ 0`
is integrable on `(-∞, 0]`, `g` is locally integrable on `(-∞, 0]`, `G⁻(x) = ∫_x^0 g`,
`F(x) = ∫_{-∞}^x f`, and `|G⁻(x)| ≤ H(x)` for a nonincreasing `H` on `(-∞, 0]` with
`∫_{-∞}^0 H f < ∞`, then `G⁻ f ∈ L¹((-∞, 0])`, `G⁻(y) F(y) → 0`, and
`∫_y^0 g F → +∫_{-∞}^0 G⁻ f` as `y → -∞`. -/
theorem tendsto_integral_mul_cdf_atBot
    {f g H : ℝ → ℝ} (hf_nn : ∀ x ≤ 0, 0 ≤ f x) (hf_int : IntegrableOn f (Iic 0))
    (hg_loc : LocallyIntegrableOn g (Iic 0))
    (hH_anti : AntitoneOn H (Iic 0))
    (hGH : ∀ x ≤ 0, |∫ t in x..0, g t| ≤ H x)
    (hHf_int : IntegrableOn (fun x ↦ H x * f x) (Iic 0)) :
    IntegrableOn (fun x ↦ (∫ t in x..0, g t) * f x) (Iic 0) ∧
      Tendsto (fun y ↦ (∫ t in y..0, g t) * ∫ t in Iic y, f t) atBot (𝓝 0) ∧
      Tendsto (fun y ↦ ∫ x in y..0, g x * ∫ t in Iic x, f t) atBot
        (𝓝 (∫ x in Iic 0, (∫ t in x..0, g t) * f x)) := by
  let fR : ℝ → ℝ := fun x ↦ f (-x)
  let gR : ℝ → ℝ := fun x ↦ g (-x)
  let HR : ℝ → ℝ := fun x ↦ H (-x)
  let mNeg : MeasurableEmbedding (fun x : ℝ ↦ -x) := (Homeomorph.neg ℝ).measurableEmbedding
  have hmap : Measure.map (fun x : ℝ ↦ -x) volume = volume := Measure.map_neg_eq_self volume
  have hfR_nn : ∀ x ≥ 0, 0 ≤ fR x := fun x hx ↦ hf_nn (-x) (neg_nonpos.mpr hx)
  have hfR_int : IntegrableOn fR (Ici 0) := by
    have him := mNeg.integrableOn_map_iff (μ := volume) (f := fR) (s := Ici 0)
    rw [hmap] at him
    have hcomp : (fR ∘ fun x : ℝ ↦ -x) = f := by ext x; simp [fR]
    have hpre : (fun x : ℝ ↦ -x) ⁻¹' Ici (0 : ℝ) = Iic 0 := by ext x; simp
    refine him.mpr ?_
    rw [hcomp, hpre]
    exact hf_int
  have hgR_loc : LocallyIntegrableOn gR (Ici 0) := by
    intro x _
    have h1 : IntegrableOn g (Icc (-x - 1) 0) :=
      hg_loc.integrableOn_compact_subset Icc_subset_Iic_self isCompact_Icc
    have him := mNeg.integrableOn_map_iff (μ := volume) (f := gR) (s := Icc 0 (x + 1))
    rw [hmap] at him
    have hcomp : (gR ∘ fun y : ℝ ↦ -y) = g := by ext y; simp [gR]
    have hpre : (fun y : ℝ ↦ -y) ⁻¹' Icc 0 (x + 1) ⊆ Icc (-x - 1) 0 := fun t ht ↦ by
      rw [Set.mem_preimage, mem_Icc] at ht
      exact ⟨by linarith, by linarith⟩
    have h2 : IntegrableOn gR (Icc 0 (x + 1)) := him.mpr (by rw [hcomp]; exact h1.mono_set hpre)
    exact ⟨Icc 0 (x + 1), mem_nhdsWithin.mpr ⟨Iio (x + 1), isOpen_Iio,
      mem_Iio.mpr (lt_add_one x), fun z hz ↦ ⟨mem_Ici.mp hz.2, (mem_Iio.mp hz.1).le⟩⟩, h2⟩
  have hHR_mono : MonotoneOn HR (Ici 0) := fun a ha b hb hab ↦
    hH_anti (neg_nonpos.mpr hb) (neg_nonpos.mpr ha) (neg_le_neg hab)
  have hGHR : ∀ x ≥ 0, |∫ t in (0 : ℝ)..x, gR t| ≤ HR x := fun x hx ↦ by
    have hcomp := intervalIntegral.integral_comp_neg (f := g) (a := 0) (b := x)
    simp only [neg_zero] at hcomp
    rw [hcomp]
    exact hGH (-x) (neg_nonpos.mpr hx)
  have hHRf_int : IntegrableOn (fun x ↦ HR x * fR x) (Ici 0) := by
    have him := mNeg.integrableOn_map_iff (μ := volume) (f := fun x ↦ HR x * fR x) (s := Ici 0)
    rw [hmap] at him
    have hcomp : ((fun x ↦ HR x * fR x) ∘ fun x : ℝ ↦ -x) = fun x ↦ H x * f x := by
      ext x; simp [HR, fR]
    have hpre : (fun x : ℝ ↦ -x) ⁻¹' Ici (0 : ℝ) = Iic 0 := by ext x; simp
    refine him.mpr ?_
    rw [hcomp, hpre]
    exact hHf_int
  obtain ⟨hGfR_int, hbdR, htendR⟩ := tendsto_integral_mul_survival_atTop hfR_nn hfR_int hgR_loc
    hHR_mono hGHR hHRf_int
  have hGf_int : IntegrableOn (fun x ↦ (∫ t in x..0, g t) * f x) (Iic 0) := by
    have him := mNeg.integrableOn_map_iff (μ := volume)
      (f := fun x ↦ (∫ t in x..0, g t) * f x) (s := Iic 0)
    have hpre : (fun x : ℝ ↦ -x) ⁻¹' Iic (0 : ℝ) = Ici 0 := by ext x; simp
    rw [hmap, hpre] at him
    refine him.mpr (hGfR_int.congr_fun (fun x _ ↦ ?_) measurableSet_Ici)
    have hcomp := intervalIntegral.integral_comp_neg (f := g) (a := 0) (b := x)
    simp only [Function.comp_apply, neg_zero] at hcomp ⊢
    rw [hcomp]
  have hbd : Tendsto (fun y ↦ (∫ t in y..0, g t) * ∫ t in Iic y, f t) atBot (𝓝 0) := by
    have hcomp_t : (fun y ↦ (∫ t in y..0, g t) * ∫ t in Iic y, f t) =
        fun y ↦ (∫ t in (0 : ℝ)..(-y), gR t) * ∫ t in Ioi (-y), fR t := by
      ext y
      have h1 := intervalIntegral.integral_comp_neg (f := g) (a := 0) (b := -y)
      simp only [neg_zero, neg_neg] at h1
      have h2 : (∫ t in Iic y, f t) = ∫ t in Ioi (-y), fR t := by simp [fR]
      rw [h1, h2]
    rw [hcomp_t]
    exact hbdR.comp tendsto_neg_atBot_atTop
  have htend : Tendsto (fun y ↦ ∫ x in y..0, g x * ∫ t in Iic x, f t) atBot
      (𝓝 (∫ x in Iic 0, (∫ t in x..0, g t) * f x)) := by
    have hL : (fun y ↦ ∫ x in y..0, g x * ∫ t in Iic x, f t) =
        fun y ↦ ∫ x in (0 : ℝ)..(-y), gR x * ∫ t in Ioi x, fR t := by
      ext y
      have hcomp := intervalIntegral.integral_comp_neg
        (f := fun x ↦ g x * ∫ t in Iic x, f t) (a := 0) (b := -y)
      simp only [neg_zero, neg_neg] at hcomp
      rw [← hcomp]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      have h2 : (∫ t in Iic (-x), f t) = ∫ t in Ioi x, fR t := by simp [fR]
      simp only [gR, h2]
    have hR : (∫ x in Iic 0, (∫ t in x..0, g t) * f x) =
        ∫ x in Ici 0, (∫ t in (0 : ℝ)..x, gR t) * fR x := by
      rw [integral_Ici_eq_integral_Ioi]
      have hcomp := integral_comp_neg_Iic (0 : ℝ) (fun x ↦ (∫ t in (-x)..0, g t) * f (-x))
      simp only [neg_zero] at hcomp
      have heq1 : (∫ x in Iic 0, (∫ t in x..0, g t) * f x) =
          ∫ x in Iic 0, (∫ t in (-(-x))..0, g t) * f (-(-x)) :=
        setIntegral_congr_fun measurableSet_Iic fun x _ ↦ by simp only [neg_neg]
      rw [heq1, hcomp]
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
      have h1 := intervalIntegral.integral_comp_neg (f := g) (a := 0) (b := x)
      simp only [neg_zero] at h1
      rw [h1]
    rw [hL, hR]
    exact htendR.comp tendsto_neg_atBot_atTop
  exact ⟨hGf_int, hbd, htend⟩

/-- **Repaired Lemma C.2 (`\label{lem:int by parts}`, Lebesgue form on `(-∞, 0]`)**: if `f ≥ 0`
is integrable on `(-∞, 0]`, `g` is locally integrable on `(-∞, 0]`, and
`x ↦ (∫_x^0 |g|) * f x` is integrable on `(-∞, 0]`, then both `g * F` and `(∫_·^0 g) * f` are
integrable on `(-∞, 0]` and satisfy `∫_{-∞}^0 g F = ∫_{-∞}^0 (∫_x^0 g) f(x) dx`. -/
theorem setIntegral_mul_cdf_eq
    {f g : ℝ → ℝ} (hf_nn : ∀ x ≤ 0, 0 ≤ f x) (hf_int : IntegrableOn f (Iic 0))
    (hg_loc : LocallyIntegrableOn g (Iic 0))
    (hgf_int : IntegrableOn (fun x ↦ (∫ t in x..0, |g t|) * f x) (Iic 0)) :
    IntegrableOn (fun x ↦ g x * ∫ t in Iic x, f t) (Iic 0) ∧
      IntegrableOn (fun x ↦ (∫ t in x..0, g t) * f x) (Iic 0) ∧
      (∫ x in Iic 0, g x * ∫ t in Iic x, f t) =
        ∫ x in Iic 0, (∫ t in x..0, g t) * f x := by
  let fR : ℝ → ℝ := fun x ↦ f (-x)
  let gR : ℝ → ℝ := fun x ↦ g (-x)
  let mNeg : MeasurableEmbedding (fun x : ℝ ↦ -x) := (Homeomorph.neg ℝ).measurableEmbedding
  have hmap : Measure.map (fun x : ℝ ↦ -x) volume = volume := Measure.map_neg_eq_self volume
  have hfR_nn : ∀ x ≥ 0, 0 ≤ fR x := fun x hx ↦ hf_nn (-x) (neg_nonpos.mpr hx)
  have hfR_int : IntegrableOn fR (Ici 0) := by
    have him := mNeg.integrableOn_map_iff (μ := volume) (f := fR) (s := Ici 0)
    rw [hmap] at him
    have hcomp : (fR ∘ fun x : ℝ ↦ -x) = f := by ext x; simp [fR]
    have hpre : (fun x : ℝ ↦ -x) ⁻¹' Ici (0 : ℝ) = Iic 0 := by ext x; simp
    refine him.mpr ?_
    rw [hcomp, hpre]
    exact hf_int
  have hgR_loc : LocallyIntegrableOn gR (Ici 0) := by
    intro x _
    have h1 : IntegrableOn g (Icc (-x - 1) 0) :=
      hg_loc.integrableOn_compact_subset Icc_subset_Iic_self isCompact_Icc
    have him := mNeg.integrableOn_map_iff (μ := volume) (f := gR) (s := Icc 0 (x + 1))
    rw [hmap] at him
    have hcomp : (gR ∘ fun y : ℝ ↦ -y) = g := by ext y; simp [gR]
    have hpre : (fun y : ℝ ↦ -y) ⁻¹' Icc 0 (x + 1) ⊆ Icc (-x - 1) 0 := fun t ht ↦ by
      rw [Set.mem_preimage, mem_Icc] at ht
      exact ⟨by linarith, by linarith⟩
    have h2 : IntegrableOn gR (Icc 0 (x + 1)) := him.mpr (by rw [hcomp]; exact h1.mono_set hpre)
    exact ⟨Icc 0 (x + 1), mem_nhdsWithin.mpr ⟨Iio (x + 1), isOpen_Iio,
      mem_Iio.mpr (lt_add_one x), fun z hz ↦ ⟨mem_Ici.mp hz.2, (mem_Iio.mp hz.1).le⟩⟩, h2⟩
  have hgfR_int : IntegrableOn (fun x ↦ (∫ t in (0 : ℝ)..x, |gR t|) * fR x) (Ici 0) := by
    have him := mNeg.integrableOn_map_iff (μ := volume)
      (f := fun x ↦ (∫ t in (0 : ℝ)..x, |gR t|) * fR x) (s := Ici 0)
    have hpre : (fun x : ℝ ↦ -x) ⁻¹' Ici (0 : ℝ) = Iic 0 := by ext x; simp
    rw [hmap, hpre] at him
    refine him.mpr (hgf_int.congr_fun (fun x _ ↦ ?_) measurableSet_Iic)
    have hcomp := intervalIntegral.integral_comp_neg (f := fun t ↦ |g t|) (a := 0) (b := -x)
    simp only [Function.comp_apply, gR, fR, neg_zero, neg_neg] at hcomp ⊢
    rw [hcomp]
  obtain ⟨hsurvR_int, hGfR_int, heqR⟩ :=
    setIntegral_mul_survival_eq hfR_nn hfR_int hgR_loc hgfR_int
  have hcdf_int : IntegrableOn (fun x ↦ g x * ∫ t in Iic x, f t) (Iic 0) := by
    have him := mNeg.integrableOn_map_iff (μ := volume)
      (f := fun x ↦ g x * ∫ t in Iic x, f t) (s := Iic 0)
    have hpre : (fun x : ℝ ↦ -x) ⁻¹' Iic (0 : ℝ) = Ici 0 := by ext x; simp
    rw [hmap, hpre] at him
    refine him.mpr (hsurvR_int.congr_fun (fun x _ ↦ ?_) measurableSet_Ici)
    have h2 : (∫ t in Iic (-x), f t) = ∫ t in Ioi x, fR t := by simp [fR]
    simp only [Function.comp_apply, gR, h2]
  have hGf_int : IntegrableOn (fun x ↦ (∫ t in x..0, g t) * f x) (Iic 0) := by
    have him := mNeg.integrableOn_map_iff (μ := volume)
      (f := fun x ↦ (∫ t in x..0, g t) * f x) (s := Iic 0)
    have hpre : (fun x : ℝ ↦ -x) ⁻¹' Iic (0 : ℝ) = Ici 0 := by ext x; simp
    rw [hmap, hpre] at him
    refine him.mpr (hGfR_int.congr_fun (fun x _ ↦ ?_) measurableSet_Ici)
    have h1 := intervalIntegral.integral_comp_neg (f := g) (a := 0) (b := x)
    simp only [Function.comp_apply, neg_zero] at h1 ⊢
    rw [h1]
  refine ⟨hcdf_int, hGf_int, ?_⟩
  have hL : (∫ x in Iic 0, g x * ∫ t in Iic x, f t) =
      ∫ x in Ici 0, gR x * ∫ t in Ioi x, fR t := by
    rw [integral_Ici_eq_integral_Ioi]
    have hcomp := integral_comp_neg_Iic (0 : ℝ) (fun x ↦ g (-x) * ∫ t in Iic (-x), f t)
    simp only [neg_zero] at hcomp
    have heq1 : (∫ x in Iic 0, g x * ∫ t in Iic x, f t) =
        ∫ x in Iic 0, g (-(-x)) * ∫ t in Iic (-(-x)), f t :=
      setIntegral_congr_fun measurableSet_Iic fun x _ ↦ by simp only [neg_neg]
    rw [heq1, hcomp]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    have h2 : (∫ t in Iic (-x), f t) = ∫ t in Ioi x, fR t := by simp [fR]
    simp only [gR, h2]
  have hR : (∫ x in Iic 0, (∫ t in x..0, g t) * f x) =
      ∫ x in Ici 0, (∫ t in (0 : ℝ)..x, gR t) * fR x := by
    rw [integral_Ici_eq_integral_Ioi]
    have hcomp := integral_comp_neg_Iic (0 : ℝ) (fun x ↦ (∫ t in (-x)..0, g t) * f (-x))
    simp only [neg_zero] at hcomp
    have heq1 : (∫ x in Iic 0, (∫ t in x..0, g t) * f x) =
        ∫ x in Iic 0, (∫ t in (-(-x))..0, g t) * f (-(-x)) :=
      setIntegral_congr_fun measurableSet_Iic fun x _ ↦ by simp only [neg_neg]
    rw [heq1, hcomp]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    have h1 := intervalIntegral.integral_comp_neg (f := g) (a := 0) (b := x)
    simp only [neg_zero] at h1
    rw [h1]
  rw [hL, hR, heqR]

/-- **Repaired Lemma C.2 (`\label{lem:int by parts}`, nonnegative Lebesgue form on `(-∞, 0]`)**:
if `f ≥ 0` and `g ≥ 0` on `(-∞, 0]` with `f ∈ L¹((-∞, 0])`, `g ∈ L¹_loc((-∞, 0])`, and
`(∫_·^0 g) * f ∈ L¹((-∞, 0])`, then `g F ∈ L¹((-∞, 0])` and
`∫_{-∞}^0 g F = ∫_{-∞}^0 (∫_x^0 g) f(x) dx`. -/
theorem setIntegral_mul_cdf_eq_of_nonneg
    {f g : ℝ → ℝ} (hf_nn : ∀ x ≤ 0, 0 ≤ f x) (hf_int : IntegrableOn f (Iic 0))
    (hg_nn : ∀ x ≤ 0, 0 ≤ g x) (hg_loc : LocallyIntegrableOn g (Iic 0))
    (hGf_int : IntegrableOn (fun x ↦ (∫ t in x..0, g t) * f x) (Iic 0)) :
    IntegrableOn (fun x ↦ g x * ∫ t in Iic x, f t) (Iic 0) ∧
      (∫ x in Iic 0, g x * ∫ t in Iic x, f t) =
        ∫ x in Iic 0, (∫ t in x..0, g t) * f x := by
  have hcon : IntegrableOn (fun x ↦ (∫ t in x..0, |g t|) * f x) (Iic 0) :=
    hGf_int.congr_fun (fun x hx ↦ by
      have heq : (∫ t in x..0, |g t|) = ∫ t in x..0, g t := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards with t ht
        rw [Set.uIoc_of_le hx] at ht
        exact abs_of_nonneg (hg_nn t ht.2)
      rw [heq]) measurableSet_Iic
  obtain ⟨h1, _, h3⟩ := setIntegral_mul_cdf_eq hf_nn hf_int hg_loc hcon
  exact ⟨h1, h3⟩

end IntegrationByParts

section LayerCakeFubini

/-- Layer-cake Fubini change of variables on the positive trade region `{y | 0 < nOfY y}`:
rewrites `∫_{nOfY y > 0} ((∫_0^{nOfY y} w) - g y * nOfY y) * f y dy` as
`∫_{x ∈ S} (w x * ∫_{yOfN x}^∞ f(y) dy - ∫_{yOfN x}^∞ g(y) f(y) dy) dx`, without
differentiating `yOfN`. -/
theorem setIntegral_fubini_pos_eq
    {f g w nOfY yOfN : ℝ → ℝ} {S : Set ℝ}
    (hF_int : Integrable
      (fun p : ℝ × ℝ ↦ if 0 < p.2 ∧ p.2 < nOfY p.1 then (w p.2 - g p.1) * f p.1 else 0)
      (volume.prod volume))
    (hn_meas : Measurable nOfY) (hS_meas : MeasurableSet S) (hS_pos : ∀ x ∈ S, 0 < x)
    (h_equiv : ∀ y x : ℝ, 0 < x → (x < nOfY y ↔ x ∈ S ∧ yOfN x < y))
    (hw_int : ∀ y : ℝ, 0 < nOfY y → IntegrableOn w (Ioc 0 (nOfY y)))
    (hf_int : Integrable f volume) (hgf_int : Integrable (fun y ↦ g y * f y) volume) :
    (∫ y in {y : ℝ | 0 < nOfY y}, ((∫ x in (0 : ℝ)..(nOfY y), w x) - g y * nOfY y) * f y) =
      ∫ x in S, ((w x * ∫ y in Ioi (yOfN x), f y) - ∫ y in Ioi (yOfN x), g y * f y) := by
  let F : ℝ × ℝ → ℝ :=
    fun p ↦ if 0 < p.2 ∧ p.2 < nOfY p.1 then (w p.2 - g p.1) * f p.1 else 0
  have hswap : (∫ y, ∫ x, F (y, x)) = ∫ x, ∫ y, F (y, x) :=
    integral_integral_swap (f := fun y x ↦ F (y, x)) hF_int
  have hmeas_y : MeasurableSet {y : ℝ | 0 < nOfY y} := measurableSet_lt measurable_const hn_meas
  have hLHS : (∫ y, ∫ x, F (y, x)) =
      ∫ y in {y : ℝ | 0 < nOfY y}, ((∫ x in (0 : ℝ)..(nOfY y), w x) - g y * nOfY y) * f y := by
    rw [← MeasureTheory.integral_indicator hmeas_y]
    congr 1
    ext y
    by_cases hy : 0 < nOfY y
    · rw [Set.indicator_of_mem hy]
      have hset : (fun x ↦ F (y, x)) = (Ioo 0 (nOfY y)).indicator (fun x ↦ (w x - g y) * f y) := by
        ext x; by_cases hx : 0 < x ∧ x < nOfY y <;> simp [F, Set.indicator, hx]
      rw [hset, MeasureTheory.integral_indicator measurableSet_Ioo,
        ← integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_mul_const,
        integral_sub (hw_int y hy) (integrableOn_const (hs := by
          rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)), setIntegral_const,
        Real.volume_real_Ioc_of_le hy.le, sub_zero, smul_eq_mul, mul_comm (nOfY y) (g y),
        ← intervalIntegral.integral_of_le hy.le]
    · rw [Set.indicator_of_notMem hy]
      have h0 : (fun x ↦ F (y, x)) = 0 := by
        ext x
        have hnot : ¬ (0 < x ∧ x < nOfY y) := fun h ↦ hy (h.1.trans h.2)
        simp [F, hnot]
      simp [h0]
  have hRHS : (∫ x, ∫ y, F (y, x)) =
      ∫ x in S, ((w x * ∫ y in Ioi (yOfN x), f y) - ∫ y in Ioi (yOfN x), g y * f y) := by
    rw [← MeasureTheory.integral_indicator hS_meas]
    congr 1
    ext x
    by_cases hxS : x ∈ S
    · have hx0 : 0 < x := hS_pos x hxS
      rw [Set.indicator_of_mem hxS]
      have hset : (fun y ↦ F (y, x)) =
          (Ioi (yOfN x)).indicator (fun y ↦ w x * f y - g y * f y) := by
        ext y
        by_cases hy : yOfN x < y
        · have hcond : 0 < x ∧ x < nOfY y := ⟨hx0, (h_equiv y x hx0).mpr ⟨hxS, hy⟩⟩
          simp only [F, hcond, and_self, ↓reduceIte, Set.indicator_of_mem (mem_Ioi.mpr hy),
            sub_mul]
        · have hcond : ¬ (0 < x ∧ x < nOfY y) := fun h ↦ hy ((h_equiv y x hx0).mp h.2).2
          simp only [F, hcond, ↓reduceIte, Set.indicator_of_notMem (mem_Ioi.not.mpr hy)]
      rw [hset, MeasureTheory.integral_indicator measurableSet_Ioi,
        integral_sub (hf_int.integrableOn.const_mul (w x)) hgf_int.integrableOn,
        MeasureTheory.integral_const_mul]
    · rw [Set.indicator_of_notMem hxS]
      have h0 : (fun y ↦ F (y, x)) = 0 := by
        ext y
        have hnot : ¬ (0 < x ∧ x < nOfY y) := fun h ↦ hxS ((h_equiv y x h.1).mp h.2).1
        simp [F, hnot]
      simp [h0]
  exact hLHS.symm.trans (hswap.trans hRHS)

/-- Layer-cake Fubini change of variables on the negative trade region `{y | nOfY y < 0}`:
rewrites `∫_{nOfY y < 0} (-(∫_{nOfY y}^0 w) - g y * nOfY y) * f y dy` as
`∫_{x ∈ S} (-(w x * ∫_{-∞}^{yOfN x} f(y) dy) + ∫_{-∞}^{yOfN x} g(y) f(y) dy) dx`, without
differentiating `yOfN`. -/
theorem setIntegral_fubini_neg_eq
    {f g w nOfY yOfN : ℝ → ℝ} {S : Set ℝ}
    (hF_int : Integrable
      (fun p : ℝ × ℝ ↦ if nOfY p.1 < p.2 ∧ p.2 < 0 then (g p.1 - w p.2) * f p.1 else 0)
      (volume.prod volume))
    (hn_meas : Measurable nOfY) (hS_meas : MeasurableSet S) (hS_neg : ∀ x ∈ S, x < 0)
    (h_equiv : ∀ y x : ℝ, x < 0 → (nOfY y < x ↔ x ∈ S ∧ y < yOfN x))
    (hw_int : ∀ y : ℝ, nOfY y < 0 → IntegrableOn w (Ioc (nOfY y) 0))
    (hf_int : Integrable f volume) (hgf_int : Integrable (fun y ↦ g y * f y) volume) :
    (∫ y in {y : ℝ | nOfY y < 0},
        (-(∫ x in (nOfY y)..0, w x) - g y * nOfY y) * f y) =
      ∫ x in S, (-(w x * ∫ y in Iic (yOfN x), f y) + ∫ y in Iic (yOfN x), g y * f y) := by
  let F : ℝ × ℝ → ℝ :=
    fun p ↦ if nOfY p.1 < p.2 ∧ p.2 < 0 then (g p.1 - w p.2) * f p.1 else 0
  have hswap : (∫ y, ∫ x, F (y, x)) = ∫ x, ∫ y, F (y, x) :=
    integral_integral_swap (f := fun y x ↦ F (y, x)) hF_int
  have hmeas_y : MeasurableSet {y : ℝ | nOfY y < 0} := measurableSet_lt hn_meas measurable_const
  have hLHS : (∫ y, ∫ x, F (y, x)) =
      ∫ y in {y : ℝ | nOfY y < 0}, (-(∫ x in (nOfY y)..0, w x) - g y * nOfY y) * f y := by
    rw [← MeasureTheory.integral_indicator hmeas_y]
    congr 1
    ext y
    by_cases hy : nOfY y < 0
    · rw [Set.indicator_of_mem hy]
      have hset : (fun x ↦ F (y, x)) = (Ioo (nOfY y) 0).indicator (fun x ↦ (g y - w x) * f y) := by
        ext x; by_cases hx : nOfY y < x ∧ x < 0 <;> simp [F, Set.indicator, hx]
      rw [hset, MeasureTheory.integral_indicator measurableSet_Ioo,
        ← integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_mul_const,
        integral_sub (integrableOn_const (hs := by
          rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)) (hw_int y hy), setIntegral_const,
        Real.volume_real_Ioc_of_le hy.le, zero_sub, smul_eq_mul,
        ← intervalIntegral.integral_of_le hy.le]
      congr 1
      ring
    · rw [Set.indicator_of_notMem hy]
      have h0 : (fun x ↦ F (y, x)) = 0 := by
        ext x
        have hnot : ¬ (nOfY y < x ∧ x < 0) := fun h ↦ hy (h.1.trans h.2)
        simp [F, hnot]
      simp [h0]
  have hRHS : (∫ x, ∫ y, F (y, x)) =
      ∫ x in S, (-(w x * ∫ y in Iic (yOfN x), f y) + ∫ y in Iic (yOfN x), g y * f y) := by
    rw [← MeasureTheory.integral_indicator hS_meas]
    congr 1
    ext x
    by_cases hxS : x ∈ S
    · have hx0 : x < 0 := hS_neg x hxS
      rw [Set.indicator_of_mem hxS]
      have hset : (fun y ↦ F (y, x)) =
          (Iio (yOfN x)).indicator (fun y ↦ g y * f y - w x * f y) := by
        ext y
        by_cases hy : y < yOfN x
        · have hcond : nOfY y < x ∧ x < 0 := ⟨(h_equiv y x hx0).mpr ⟨hxS, hy⟩, hx0⟩
          simp only [F, hcond, and_self, ↓reduceIte, Set.indicator_of_mem (mem_Iio.mpr hy),
            sub_mul]
        · have hcond : ¬ (nOfY y < x ∧ x < 0) := fun h ↦ hy ((h_equiv y x hx0).mp h.1).2
          simp only [F, hcond, ↓reduceIte, Set.indicator_of_notMem (mem_Iio.not.mpr hy)]
      rw [hset, MeasureTheory.integral_indicator measurableSet_Iio,
        setIntegral_congr_set Iio_ae_eq_Iic,
        integral_sub hgf_int.integrableOn (hf_int.integrableOn.const_mul (w x)),
        MeasureTheory.integral_const_mul]
      ring
    · rw [Set.indicator_of_notMem hxS]
      have h0 : (fun y ↦ F (y, x)) = 0 := by
        ext y
        have hnot : ¬ (nOfY y < x ∧ x < 0) := fun h ↦ hxS ((h_equiv y x h.2).mp h.1).1
        simp [F, hnot]
      simp [h0]
  exact hLHS.symm.trans (hswap.trans hRHS)

end LayerCakeFubini

end Papers.arxiv_2107_12094

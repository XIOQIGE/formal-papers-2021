module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitrii Rachinskii, Samiha Rouf, "Dynamics
   of SIR model with heterogeneous response to intervention policy", arXiv:2103.07989,
   https://arxiv.org/abs/2103.07989. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_07989.EnvelopeODE

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Early-Epidemic Reachability, Node-Overshoot Counterexample, and Linear-Barrier Invariance

Formalization of Appendix 6.4 (`\label{bb1}`, `\label{bb2}`, `\label{hh}`, lines 1227–1257) and
§3.5 (`\label{p3}`, lines 653, 673–678) of Dmitrii Rachinskii and Samiha Rouf (`arXiv:2103.07989v1`)
under standard Lean axioms: (1) universal early-epidemic reachability from
`initialNearInfectionFreeSet` (`preisach_reaches_level_before_susceptible_drop`), (2) the `I(0) = 0`
boundary counterexample for Proposition 4 (`exists_counterexample_prop4_zero_initial_infection`),
(3) the compiled-source counterexample `nodeOvershootDensity` (`Rnat = 3, Rint = 2, ρ = 1 / 20`) to
the node-regime remark on lines 673–678 (`isPreisachDensity_nodeOvershootDensity`,
`isEnvelopeNode_nodeOvershootDensity`, `exists_counterexample_node_peak_overshoot`), and (4) global
linear-barrier positive invariance (`preisach_linear_barrier_upper_bound`) instantiated on
`uniformPreisachDensity` at `Rnat = 5 / 4, Rint = 9 / 8, ρ = 9 / 10` (`uniform_node_barrier_bound`).
-/

public section

open Filter Matrix MeasureTheory Metric Set Topology

namespace Papers.arxiv_2103_07989

private lemma exists_first_zero_of_continuousOn (f : ℝ → ℝ) {T : ℝ} (hT : 0 ≤ T)
    (hf : ContinuousOn f (Icc 0 T)) (hf0 : f 0 < 0) (hfT : 0 ≤ f T) :
    ∃ tstar ∈ Ioc 0 T, f tstar = 0 ∧ ∀ s ∈ Ico 0 tstar, f s < 0 := by
  let Sset : Set ℝ := {s ∈ Icc 0 T | 0 ≤ f s}
  have hcl : IsClosed Sset := hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  let tstar := sInf Sset
  have hmem : tstar ∈ Sset := hcl.csInf_mem ⟨T, ⟨hT, le_rfl⟩, hfT⟩ ⟨0, fun _ hs ↦ hs.1.1⟩
  have hpos : 0 < tstar := lt_of_le_of_ne hmem.1.1 fun h ↦ by
    have h0 : 0 ≤ f 0 := by simpa [← h] using hmem.2
    linarith
  have hbefore : ∀ s ∈ Ico 0 tstar, f s < 0 := fun s hs ↦ by
    by_contra hge; exact not_le_of_gt hs.2
      (csInf_le ⟨0, fun _ h ↦ h.1.1⟩ ⟨⟨hs.1, hs.2.le.trans hmem.1.2⟩, not_lt.mp hge⟩)
  have hcont : ContinuousWithinAt f (Ico 0 tstar) tstar :=
    (hf tstar hmem.1).mono fun _ hs ↦ ⟨hs.1, hs.2.le.trans hmem.1.2⟩
  have : (𝓝[Ico 0 tstar] tstar).NeBot := by rw [nhdsWithin_Ico_eq_nhdsLT hpos]; infer_instance
  exact ⟨tstar, ⟨hpos, hmem.1.2⟩, le_antisymm
    (le_of_tendsto hcont (eventually_nhdsWithin_of_forall fun s hs ↦ (hbefore s hs).le)) hmem.2,
    hbefore⟩

private lemma hasDerivWithinAt_envelope_coords {Rnat Rint ρ : ℝ} {q : ℝ × ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {x₀ : ℝ × ℝ} {x : ℝ → ℝ × ℝ}
    (hx : ODE.IsGlobalForwardODESol (envelopeSIRField Rnat Rint ρ q) D x₀ x) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ (x s).1)
      (upperEnvelopeR0 Rnat Rint q (x t).1 * (x t).2 * (x t).1 - (x t).1) (Ici 0) t ∧
    HasDerivWithinAt (fun s ↦ (x s).2)
      (-upperEnvelopeR0 Rnat Rint q (x t).1 * (x t).2 * (x t).1 - ρ * (x t).2 + ρ) (Ici 0) t :=
  ⟨((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t
      (hx.hasDerivWithinAt ht)).congr_deriv
      (by simp only [ContinuousLinearMap.coe_fst', envelopeSIRField_fst]),
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t
      (hx.hasDerivWithinAt ht)).congr_deriv
      (by simp only [ContinuousLinearMap.coe_snd', envelopeSIRField_snd])⟩

/-! ### 1. Universal Early-Epidemic Reachability (`\label{bb1}`, `\label{bb2}`, `\label{hh}`) -/

/-- Punctured simplex neighborhood `U_ε = {(I, S) : 0 < I ≤ 1 - S < ε}` of `E_* = (0, 1)`
(Appendix 6.4, line 1227). -/
def initialNearInfectionFreeSet (ε : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 < p.1 ∧ p.1 ≤ 1 - p.2 ∧ 1 - p.2 < ε}

theorem initialNearInfectionFreeSet_def (ε : ℝ) :
    initialNearInfectionFreeSet ε = {p : ℝ × ℝ | 0 < p.1 ∧ p.1 ≤ 1 - p.2 ∧ 1 - p.2 < ε} := by rfl

@[simp, grind =]
theorem mem_initialNearInfectionFreeSet {ε : ℝ} {p : ℝ × ℝ} :
    p ∈ initialNearInfectionFreeSet ε ↔ 0 < p.1 ∧ p.1 ≤ 1 - p.2 ∧ 1 - p.2 < ε := by rfl

private lemma sir_exp_lower_and_susceptible_bound {Rint ρ s₀ T : ℝ}
    (hRint : 1 < Rint) (hρ : 0 < ρ) (hs₀ : 0 < s₀) (hbb1 : 1 / Rint < s₀)
    {I S R : ℝ → ℝ} (hIc : ContinuousOn I (Ici 0)) (hSc : ContinuousOn S (Ici 0))
    (hsimp : ∀ t ≥ 0, (I t, S t) ∈ sirSimplex) (hRge : ∀ t ≥ 0, Rint ≤ R t)
    (hd : ∀ t ≥ 0, HasDerivWithinAt I (R t * S t * I t - I t) (Ici 0) t ∧
      HasDerivWithinAt S (-R t * S t * I t - ρ * S t + ρ) (Ici 0) t)
    (hS_lo : ∀ s ∈ Ico 0 T, s₀ ≤ S s) {t : ℝ} (ht : t ∈ Icc 0 T) :
    I 0 * Real.exp ((Rint * s₀ - 1) * t) ≤ I t ∧
      S 0 - (1 + 1 / (Rint * s₀ - 1)) * (I t - I 0) ≤ S t := by
  have hRint_pos : 0 < Rint := by linarith
  have hRs_gt : 1 < Rint * s₀ := by linarith [(div_lt_iff₀ hRint_pos).mp hbb1]
  set γ := Rint * s₀ - 1; have hγ : 0 < γ := sub_pos.mpr hRs_gt; set k := 1 + 1 / γ
  have hRS_ge : ∀ s ∈ Ico 0 T, γ ≤ R s * S s - 1 := fun s hs ↦ by
    have := mul_le_mul (hRge s hs.1) (hS_lo s hs) hs₀.le (hRint_pos.le.trans (hRge s hs.1))
    dsimp [γ]; linarith
  have hexp := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc
    (V := fun s ↦ -I s) (V' := fun s ↦ -(R s * S s * I s - I s)) (a := 0) (b := T) (lam := -γ)
    (hIc.mono Icc_subset_Ici_self).neg
    (fun s hs ↦ ((hd s hs.1).1.mono (Ici_subset_Ici.mpr hs.1)).neg)
    (fun s hs ↦ by
      linarith [mul_le_mul_of_nonneg_right (hRS_ge s hs) (mem_sirSimplex_iff.mp (hsimp s hs.1)).1])
    ht
  have hlin := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (V := fun s ↦ -(S s + k * I s))
    (V' := fun s ↦ -((-R s * S s * I s - ρ * S s + ρ) + k * (R s * S s * I s - I s)))
    (a := 0) (b := T) (lam := 0)
    ((hSc.mono Icc_subset_Ici_self).add (continuousOn_const.mul (hIc.mono Icc_subset_Ici_self))).neg
    (fun s hs ↦ (((hd s hs.1).2.mono (Ici_subset_Ici.mpr hs.1)).add
      (((hd s hs.1).1.mono (Ici_subset_Ici.mpr hs.1)).const_mul k)).neg)
    (fun s hs ↦ by
      have hsp := mem_sirSimplex_iff.mp (hsimp s hs.1)
      have h1S : 0 ≤ (1 - S s) * ρ := mul_nonneg (by linarith [hsp.1, hsp.2.2]) hρ.le
      have hdiv : 1 ≤ (1 / γ) * (R s * S s - 1) := by
        rw [one_div_mul_eq_div, le_div_iff₀ hγ]; linarith [hRS_ge s hs]
      have hid : (-R s * S s * I s - ρ * S s + ρ) + k * (R s * S s * I s - I s) =
          (1 - S s) * ρ - I s + (1 / γ) * (R s * S s - 1) * I s := by dsimp [k]; ring
      rw [hid]; nlinarith [hsp.1]) ht
  simp only [sub_zero, neg_mul, neg_neg] at hexp
  simp only [zero_mul, neg_zero, Real.exp_zero, mul_one] at hlin
  exact ⟨by linarith, by linarith⟩

private lemma sir_reaches_level_of_reproduction_ge {Rint ρ s₀ i₀ ε₀ : ℝ}
    (hRint : 1 < Rint) (hρ : 0 < ρ) (hs₀ : 0 < s₀) (hi₀ : 0 < i₀) (_hε₀ : 0 < ε₀)
    (hbb1 : 1 / Rint < s₀) (hbb2 : i₀ < (1 - 1 / (Rint * s₀)) * (1 - s₀ - ε₀))
    {I S R : ℝ → ℝ} (hIc : ContinuousOn I (Ici 0)) (hSc : ContinuousOn S (Ici 0))
    (hsimp : ∀ t ≥ 0, (I t, S t) ∈ sirSimplex) (hRge : ∀ t ≥ 0, Rint ≤ R t)
    (hd : ∀ t ≥ 0, HasDerivWithinAt I (R t * S t * I t - I t) (Ici 0) t ∧
      HasDerivWithinAt S (-R t * S t * I t - ρ * S t + ρ) (Ici 0) t)
    (hI0_pos : 0 < I 0) (hI0_lt : I 0 < i₀) (hS0_init : 1 - S 0 < ε₀) :
    ∃! t' : ℝ, 0 < t' ∧ I t' = i₀ ∧ StrictMonoOn I (Icc 0 t') ∧ (∀ t ∈ Icc 0 t', s₀ < S t) ∧
      ∀ t ∈ Icc 0 t', S 0 - (1 + 1 / (Rint * s₀ - 1)) * (I t - I 0) ≤ S t ∧
        1 - ε₀ - (1 + 1 / (Rint * s₀ - 1)) * I t < S t := by
  have hRint_pos : 0 < Rint := by linarith
  have hRs_gt : 1 < Rint * s₀ := by linarith [(div_lt_iff₀ hRint_pos).mp hbb1]
  set γ := Rint * s₀ - 1; have hγ : 0 < γ := sub_pos.mpr hRs_gt; set k := 1 + 1 / γ
  have hk_pos : 0 < k := by dsimp [k]; positivity
  have hk_inv : k * (1 - 1 / (Rint * s₀)) = 1 := by
    dsimp [k, γ]; field_simp [hγ.ne', (zero_lt_one.trans hRs_gt).ne']; ring
  have hki₀ : s₀ < 1 - ε₀ - k * i₀ := by
    have hm := mul_lt_mul_of_pos_left hbb2 hk_pos; rw [← mul_assoc, hk_inv, one_mul] at hm; linarith
  have hS0_gt : s₀ < S 0 := by nlinarith [mul_pos hk_pos hi₀]
  have hS_no_drop : ∀ {T : ℝ}, 0 ≤ T → (∀ t ∈ Icc 0 T, I t ≤ i₀) → ∀ t ∈ Icc 0 T, s₀ < S t := by
    intro T _ hI_le; by_contra hnot; push Not at hnot; obtain ⟨u, huT, huS⟩ := hnot
    obtain ⟨tstar, htstar, hSt, hbefore⟩ := exists_first_zero_of_continuousOn (fun s ↦ s₀ - S s)
      huT.1 (continuousOn_const.sub (hSc.mono Icc_subset_Ici_self)) (by linarith) (by linarith)
    have hb := (sir_exp_lower_and_susceptible_bound hRint hρ hs₀ hbb1 hIc hSc hsimp hRge hd
      (fun s hs ↦ by linarith [hbefore s hs]) ⟨htstar.1.le, le_rfl⟩).2
    change S 0 - k * (I tstar - I 0) ≤ S tstar at hb
    nlinarith [hSt, mul_pos hk_pos hI0_pos,
      mul_le_mul_of_nonneg_left (hI_le tstar ⟨htstar.1.le, htstar.2.trans huT.2⟩) hk_pos.le]
  have hex_hit : ∃ T ≥ 0, i₀ ≤ I T := by
    by_contra hall; push Not at hall
    let T₁ : ℝ := i₀ / (I 0 * γ); have hT₁_pos : 0 < T₁ := div_pos hi₀ (mul_pos hI0_pos hγ)
    have hexp := (sir_exp_lower_and_susceptible_bound hRint hρ hs₀ hbb1 hIc hSc hsimp hRge hd
      (fun s hs ↦ (hS_no_drop hT₁_pos.le (fun t ht ↦ (hall t ht.1).le) s
        (Ico_subset_Icc_self hs)).le) ⟨hT₁_pos.le, le_rfl⟩).1
    have hmul : I 0 * (1 + γ * T₁) ≤ I 0 * Real.exp (γ * T₁) :=
      mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (γ * T₁)]) hI0_pos.le
    have hval : I 0 * (1 + γ * T₁) = I 0 + i₀ := by dsimp [T₁]; field_simp [hI0_pos.ne', hγ.ne']
    change I 0 * Real.exp (γ * T₁) ≤ I T₁ at hexp; linarith [hall T₁ hT₁_pos.le]
  obtain ⟨T, hT0, hIT⟩ := hex_hit
  obtain ⟨t', ht', hIt'_sub, hI_before⟩ := exists_first_zero_of_continuousOn (fun s ↦ I s - i₀)
    hT0 ((hIc.mono Icc_subset_Ici_self).sub continuousOn_const) (by linarith) (by linarith)
  have hIt'_eq : I t' = i₀ := by linarith
  have hS_gt_on : ∀ t ∈ Icc 0 t', s₀ < S t := hS_no_drop ht'.1.le fun t ht ↦
    ht.2.eq_or_lt.elim (fun h ↦ h ▸ hIt'_eq.le) fun hlt ↦ by linarith [hI_before t ⟨ht.1, hlt⟩]
  have hbounds_on : ∀ t ∈ Icc 0 t', I 0 * Real.exp (γ * t) ≤ I t ∧
      S 0 - k * (I t - I 0) ≤ S t ∧ 1 - ε₀ - k * I t < S t := fun t ht ↦ by
    have hb := sir_exp_lower_and_susceptible_bound hRint hρ hs₀ hbb1 hIc hSc hsimp hRge hd
      (fun s hs ↦ (hS_gt_on s (Ico_subset_Icc_self hs)).le) ht
    change I 0 * Real.exp (γ * t) ≤ I t ∧ S 0 - k * (I t - I 0) ≤ S t at hb
    exact ⟨hb.1, hb.2, by nlinarith [mul_pos hk_pos hI0_pos]⟩
  have hmono : StrictMonoOn I (Icc 0 t') :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 t') (hIc.mono Icc_subset_Ici_self)
      (fun t ht ↦ (hd t (interior_subset ht).1).1.mono (interior_subset.trans Icc_subset_Ici_self))
      (fun t ht ↦ by
        have ht_icc := interior_subset ht
        have hIt_pos := lt_of_lt_of_le (mul_pos hI0_pos (Real.exp_pos _)) (hbounds_on t ht_icc).1
        have hRS_gt := hRs_gt.trans_le (mul_le_mul (hRge t ht_icc.1)
          (hS_gt_on t ht_icc).le hs₀.le (hRint_pos.le.trans (hRge t ht_icc.1)))
        nlinarith)
  refine ⟨t', ⟨ht'.1, hIt'_eq, hmono, hS_gt_on, fun t ht ↦
    ⟨(hbounds_on t ht).2.1, (hbounds_on t ht).2.2⟩⟩, fun t₂ ht₂ ↦ ?_⟩
  rcases lt_trichotomy t₂ t' with hlt | rfl | hgt
  · exact False.elim (by linarith [hmono ⟨ht₂.1.le, hlt.le⟩ ⟨ht'.1.le, le_rfl⟩ hlt, ht₂.2.1])
  · rfl
  · exact False.elim (by linarith [ht₂.2.2.1 ⟨ht'.1.le, hgt.le⟩ ⟨ht₂.1.le, le_rfl⟩ hgt, ht₂.2.1])

/-- **Universal early-epidemic reachability for the coupled SIR–Preisach system**
(`\label{bb1}`, `\label{bb2}`, `\label{hh}`, Appendix 6.4, lines 1228–1257). -/
theorem preisach_reaches_level_before_susceptible_drop {Rnat Rint ρ : ℝ}
    (hRint : 1 < Rint) (hR : Rint ≤ Rnat) (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q) {s₀ i₀ ε₀ : ℝ}
    (hs₀ : 0 < s₀) (hi₀ : 0 < i₀) (hε₀ : 0 < ε₀)
    (hbb1 : 1 / Rint < s₀) (hbb2 : i₀ < (1 - 1 / (Rint * s₀)) * (1 - s₀ - ε₀))
    (u : PreisachPhasePoint) (hIpos : 0 < u.I₀) (hIlt : u.I₀ < i₀) (hSinit : 1 - u.S₀ < ε₀)
    {I S : ℝ → ℝ} (hI0 : I 0 = u.I₀) (hS0 : S 0 = u.S₀)
    (hsol : IsPreisachSIRSolution Rnat Rint ρ q u.r₀ I S) :
    ∃! t' : ℝ, 0 < t' ∧ I t' = i₀ ∧ StrictMonoOn I (Icc 0 t') ∧ (∀ t ∈ Icc 0 t', s₀ < S t) ∧
      ∀ t ∈ Icc 0 t', S 0 - (1 + 1 / (Rint * s₀ - 1)) * (I t - I 0) ≤ S t ∧
        1 - ε₀ - (1 + 1 / (Rint * s₀ - 1)) * I t < S t := by
  have hr₀ : IsCompatibleInit (I 0) u.r₀ := hI0.symm ▸ u.compat
  have hinv := sirSimplex_invariant hρ.le hρ₁ hq hsol hr₀
    (by rw [mem_sirSimplex_iff, hI0, hS0]; exact ⟨u.nonneg_I, u.nonneg_S, u.sum_le_one⟩)
  rw [isPreisachSIRSolution_def] at hsol
  exact sir_reaches_level_of_reproduction_ge hRint hρ hs₀ hi₀ hε₀ hbb1 hbb2
    hsol.1 hsol.2.1 (fun t ht ↦ (hinv t ht).1)
    (fun t ht ↦ (preisachOp_bounds hR hq ht (hsol.1.mono Icc_subset_Ici_self) hr₀).1)
    (fun t ht ↦ hsol.2.2 t ht) (hI0 ▸ hIpos) (hI0 ▸ hIlt) (hS0 ▸ hSinit)

/-! ### 2. Boundary Counterexample `I(0) = 0` for Proposition 4 (§3.5, line 653) -/

/-- **Boundary counterexample `I(0) = 0` for Proposition 4** (§3.5, line 653 vs line 1227): on the
infection-free boundary `u.I₀ = 0`, `u.S₀ = s ∈ [0, 1]`, `u.r₀ = 0`, every global solution has
`I t = 0` and `S t = 1 - (1 - s) * exp (-ρ * t)` for all `t ≥ 0`
(`⨆ t : {t : ℝ // 0 < t}, I t.1 = 0 < E₀.1`). -/
theorem exists_counterexample_prop4_zero_initial_infection {Rnat Rint ρ : ℝ}
    (hRint : 1 < Rint) (hR : Rint < Rnat) (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ∃ u : PreisachPhasePoint, u.I₀ = 0 ∧ u.S₀ = s ∧ u.r₀ = (fun _ ↦ 0) ∧ u.I₀ + u.S₀ ≤ 1 ∧
      ∀ I S : ℝ → ℝ, I 0 = u.I₀ → S 0 = u.S₀ → IsPreisachSIRSolution Rnat Rint ρ q u.r₀ I S →
        (∀ t ≥ 0, I t = 0 ∧ S t = 1 - (1 - s) * Real.exp (-ρ * t)) ∧ sSup (I '' Ioi 0) = 0 ∧
          (⨆ t : {t : ℝ // 0 < t}, I t.1) = 0 ∧
          (⨆ t : {t : ℝ // 0 < t}, I t.1) < (endemicContinuumEq hRint hR hρ hρ₁ hq 0).1 := by
  let u : PreisachPhasePoint :=
    ⟨0, s, fun _ ↦ 0, le_rfl, hs.1, by linarith [hs.2], infectionFreeEquilibrium.compat⟩
  refine ⟨u, rfl, rfl, rfl, by dsimp [u]; linarith [hs.2], fun I S hI0 hS0 hsol ↦ ?_⟩
  let I_z : ℝ → ℝ := fun _ ↦ 0; let S_z : ℝ → ℝ := fun t ↦ 1 - (1 - s) * Real.exp (-ρ * t)
  have hsol_z : IsPreisachSIRSolution Rnat Rint ρ q u.r₀ I_z S_z := by
    rw [isPreisachSIRSolution_def]; refine ⟨continuousOn_const, by fun_prop, fun t _ ↦ ⟨?_, ?_⟩⟩
    · simpa [I_z] using hasDerivWithinAt_const t (Ici 0) (0 : ℝ)
    · have hlin : HasDerivAt (fun τ : ℝ ↦ -ρ * τ) (-ρ) t := by
        simpa using (hasDerivAt_id' t).const_mul (-ρ)
      exact ((hasDerivAt_const t (1 : ℝ)).sub (((Real.hasDerivAt_exp (-ρ * t)).comp t
        hlin).const_mul (1 - s))).hasDerivWithinAt.congr_deriv (by dsimp [I_z, S_z]; ring)
  have huniq := (preisachTrajectory_spec (by linarith : 0 ≤ Rint) hR.le hρ.le hρ₁ hq u).2.2.2
  have heq1 := huniq I S hI0 hS0 hsol; have heq2 := huniq I_z S_z rfl (by simp [S_z, u]) hsol_z
  have hall : ∀ t ≥ 0, I t = 0 ∧ S t = 1 - (1 - s) * Real.exp (-ρ * t) := fun t ht ↦
    ⟨(heq1 t ht).1.trans (heq2 t ht).1.symm, (heq1 t ht).2.trans (heq2 t ht).2.symm⟩
  have himg : I '' Ioi 0 = {(0 : ℝ)} := Set.ext fun y ↦ ⟨fun ⟨t, ht, hy⟩ ↦
    mem_singleton_iff.mpr (hy ▸ (hall t ht.le).1), fun hy ↦
    ⟨1, zero_lt_one, (mem_singleton_iff.mp hy) ▸ (hall 1 zero_le_one).1⟩⟩
  have hiSup : (⨆ t : {t : ℝ // 0 < t}, I t.1) = 0 := by
    have : Nonempty {t : ℝ // 0 < t} := ⟨⟨1, zero_lt_one⟩⟩
    rw [show (fun t : {t : ℝ // 0 < t} ↦ I t.1) = fun _ ↦ (0 : ℝ) from
      funext fun t ↦ (hall t.1 t.2.le).1, ciSup_const]
  exact ⟨hall, by rw [himg, csSup_singleton], hiSup, by
    rw [hiSup]; exact (mem_openPosQuadrant_iff.mp
      (endemicContinuumEq_zero_mem_openPosQuadrant hRint hR hρ hρ₁ hq)).1⟩

/-! ### 3. Node-Overshoot Counterexample to §3.5 Lines 673–678 -/

/-- Explicit positive, bounded, continuous piecewise-linear profile `g : ℝ → ℝ` with peak
`g (3 / 100) = 8000` on `[29 / 1000, 31 / 1000]`, normalized so that
`∫ y in 0..(3 / 100), y * g y = 1 / 2` and `∫ y in (3 / 100)..1, y * g y = 1 / 2`. -/
noncomputable def nodeOvershootProfile (y : ℝ) : ℝ :=
  if y ≤ 29 / 1000 then 2288000 / 2611
  else if y ≤ 3 / 100 then 2288000 / 2611 + (8000 - 2288000 / 2611) * 1000 * (y - 29 / 1000)
  else if y ≤ 31 / 1000 then 8000 + (2272000 / 2997209 - 8000) * 1000 * (y - 3 / 100)
  else 2272000 / 2997209

theorem nodeOvershootProfile_def (y : ℝ) :
    nodeOvershootProfile y =
      if y ≤ 29 / 1000 then 2288000 / 2611
      else if y ≤ 3 / 100 then 2288000 / 2611 + (8000 - 2288000 / 2611) * 1000 * (y - 29 / 1000)
      else if y ≤ 31 / 1000 then 8000 + (2272000 / 2997209 - 8000) * 1000 * (y - 3 / 100)
      else 2272000 / 2997209 := by rfl

/-- Counterexample Preisach density `q(α₁, α₂) = nodeOvershootProfile α₂` for §3.5 lines 673–678. -/
noncomputable def nodeOvershootDensity (α : ℝ × ℝ) : ℝ := nodeOvershootProfile α.2

@[simp, grind =]
theorem nodeOvershootDensity_apply (α : ℝ × ℝ) :
    nodeOvershootDensity α = nodeOvershootProfile α.2 := by rfl

private lemma continuous_nodeOvershootProfile : Continuous nodeOvershootProfile := by
  have h3 : Continuous fun y : ℝ ↦
      if y ≤ 31 / 1000 then 8000 + (2272000 / 2997209 - 8000) * 1000 * (y - 3 / 100)
      else (2272000 / 2997209 : ℝ) :=
    Continuous.if_le (by fun_prop) continuous_const continuous_id continuous_const
      fun y hy ↦ by rw [hy]; norm_num
  have h2 : Continuous fun y : ℝ ↦
      if y ≤ 3 / 100 then 2288000 / 2611 + (8000 - 2288000 / 2611) * 1000 * (y - 29 / 1000)
      else if y ≤ 31 / 1000 then 8000 + (2272000 / 2997209 - 8000) * 1000 * (y - 3 / 100)
      else (2272000 / 2997209 : ℝ) :=
    Continuous.if_le (by fun_prop) h3 continuous_id continuous_const fun y hy ↦ by rw [hy]; norm_num
  exact Continuous.if_le continuous_const h2 continuous_id continuous_const
    fun y hy ↦ by rw [hy]; norm_num

private lemma nodeOvershootProfile_bounds (y : ℝ) :
    2272000 / 2997209 ≤ nodeOvershootProfile y ∧ nodeOvershootProfile y ≤ 8000 := by
  rw [nodeOvershootProfile_def]; split_ifs <;> constructor <;> linarith

private lemma integral_mul_affine (a b A B : ℝ) :
    ∫ y in a..b, y * (A + B * y) = A * (b ^ 2 - a ^ 2) / 2 + B * (b ^ 3 - a ^ 3) / 3 := by
  have hd : ∀ y : ℝ, HasDerivAt (fun u ↦ A * u ^ 2 / 2 + B * u ^ 3 / 3) (y * (A + B * y)) y :=
    fun y ↦ (((((hasDerivAt_id' y).pow 2).const_mul A).div_const 2).add
      ((((hasDerivAt_id' y).pow 3).const_mul B).div_const 3)).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hd y)
    ((by fun_prop : Continuous fun y ↦ y * (A + B * y)).intervalIntegrable (μ := volume) a b)]
  ring

private lemma nodeOvershootProfile_integrals :
    (∫ y in (0 : ℝ)..(3 / 100), y * nodeOvershootProfile y) = 1 / 2 ∧
      (∫ y in (3 / 100 : ℝ)..1, y * nodeOvershootProfile y) = 1 / 2 := by
  have hcont : Continuous fun y : ℝ ↦ y * nodeOvershootProfile y :=
    continuous_id.mul continuous_nodeOvershootProfile
  have hseg (a b A B : ℝ) (hab : a ≤ b)
      (h : ∀ y, a ≤ y → y ≤ b → nodeOvershootProfile y = A + B * y) :
      (∫ y in a..b, y * nodeOvershootProfile y) =
        A * (b ^ 2 - a ^ 2) / 2 + B * (b ^ 3 - a ^ 3) / 3 := by
    have hc : (∫ y in a..b, y * nodeOvershootProfile y) = ∫ y in a..b, y * (A + B * y) :=
      intervalIntegral.integral_congr fun y hy ↦ by
        rw [uIcc_of_le hab] at hy; exact congrArg (y * ·) (h y hy.1 hy.2)
    rw [hc, integral_mul_affine]
  have hs1 := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) 0 (29 / 1000))
    (hcont.intervalIntegrable (μ := volume) (29 / 1000) (3 / 100))
  have hs2 := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) (3 / 100) (31 / 1000))
    (hcont.intervalIntegrable (μ := volume) (31 / 1000) 1)
  rw [← hs1, hseg 0 (29 / 1000) (2288000 / 2611) 0 (by norm_num)
      (fun y _ _ ↦ by rw [nodeOvershootProfile_def]; split_ifs; linarith),
    hseg (29 / 1000) (3 / 100) (2288000 / 2611 - (8000 - 2288000 / 2611) * 29)
      ((8000 - 2288000 / 2611) * 1000) (by norm_num)
      (fun y _ _ ↦ by rw [nodeOvershootProfile_def]; split_ifs <;> linarith),
    ← hs2, hseg (3 / 100) (31 / 1000) (8000 - (2272000 / 2997209 - 8000) * 30)
      ((2272000 / 2997209 - 8000) * 1000) (by norm_num)
      (fun y _ _ ↦ by rw [nodeOvershootProfile_def]; split_ifs <;> linarith),
    hseg (31 / 1000) 1 (2272000 / 2997209) 0 (by norm_num)
      (fun y _ _ ↦ by rw [nodeOvershootProfile_def]; split_ifs <;> linarith)]
  norm_num

/-- `nodeOvershootDensity` is a valid positive bounded probability density on `Π`. -/
theorem isPreisachDensity_nodeOvershootDensity : IsPreisachDensity nodeOvershootDensity := by
  have hcont : Continuous nodeOvershootDensity :=
    continuous_nodeOvershootProfile.comp continuous_snd
  rw [isPreisachDensity_def]; refine ⟨hcont.measurable,
    fun α _ ↦ lt_of_lt_of_le (by norm_num) (nodeOvershootProfile_bounds α.2).1,
    ⟨8000, by norm_num, fun α _ ↦ (nodeOvershootProfile_bounds α.2).2⟩, ?_⟩
  have := isFiniteMeasure_restrict_preisachTriangle
  have hint_on : IntegrableOn nodeOvershootDensity preisachTriangle volume := by
    refine MeasureTheory.Integrable.of_bound hcont.measurable.aestronglyMeasurable 8000 ?_
    filter_upwards [ae_restrict_mem measurableSet_preisachTriangle] with α _
    rw [Real.norm_eq_abs, nodeOvershootDensity_apply,
      abs_of_pos (lt_of_lt_of_le (by norm_num) (nodeOvershootProfile_bounds α.2).1)]
    exact (nodeOvershootProfile_bounds α.2).2
  rw [← MeasureTheory.integral_indicator measurableSet_preisachTriangle, Measure.volume_eq_prod,
    MeasureTheory.integral_prod_symm _
      ((integrable_indicator_iff measurableSet_preisachTriangle).mpr hint_on)]
  have hslice : ∀ y : ℝ, (∫ x : ℝ, preisachTriangle.indicator nodeOvershootDensity (x, y)) =
      (Ioc (0 : ℝ) 1).indicator (fun y ↦ y * nodeOvershootProfile y) y := fun y ↦ by
    by_cases hy : y ∈ Ioc (0 : ℝ) 1
    · rw [Set.indicator_of_mem hy]
      have hx_ind : (fun x : ℝ ↦ preisachTriangle.indicator nodeOvershootDensity (x, y)) =
          (Ico (0 : ℝ) y).indicator (fun _ ↦ nodeOvershootProfile y) := funext fun x ↦ by
        by_cases hx : x ∈ Ico (0 : ℝ) y
        · rw [Set.indicator_of_mem (⟨hx.1, hx.2, hy.2⟩ : (x, y) ∈ preisachTriangle),
            Set.indicator_of_mem hx, nodeOvershootDensity_apply]
        · rw [Set.indicator_of_notMem (fun hm : (x, y) ∈ preisachTriangle ↦ hx ⟨hm.1, hm.2.1⟩),
            Set.indicator_of_notMem hx]
      rw [hx_ind, MeasureTheory.integral_indicator measurableSet_Ico,
        MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ico,
        sub_zero, ENNReal.toReal_ofReal hy.1.le]
    · rw [Set.indicator_of_notMem hy]
      have hz : ∀ x : ℝ, preisachTriangle.indicator nodeOvershootDensity (x, y) = 0 := fun x ↦
        Set.indicator_of_notMem
          (fun hm : (x, y) ∈ preisachTriangle ↦ hy ⟨lt_of_le_of_lt hm.1 hm.2.1, hm.2.2⟩) _
      simp only [hz, MeasureTheory.integral_zero]
  simp_rw [hslice]
  have hcont_yg : Continuous fun y : ℝ ↦ y * nodeOvershootProfile y :=
    continuous_id.mul continuous_nodeOvershootProfile
  rw [MeasureTheory.integral_indicator measurableSet_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_add_adjacent_intervals
      (hcont_yg.intervalIntegrable (μ := volume) 0 (3 / 100))
      (hcont_yg.intervalIntegrable (μ := volume) (3 / 100) 1),
    nodeOvershootProfile_integrals.1, nodeOvershootProfile_integrals.2]
  norm_num

private lemma nodeOvershoot_equilibrium_and_deriv :
    upperEnvelopeR0 3 2 nodeOvershootDensity (3 / 100) = 5 / 2 ∧
      endemicContinuumEq (by norm_num : (1 : ℝ) < 2) (by norm_num : (2 : ℝ) < 3)
        (by norm_num : (0 : ℝ) < 1 / 20) (by norm_num : (1 / 20 : ℝ) ≤ 1)
        isPreisachDensity_nodeOvershootDensity 0 = (3 / 100, 2 / 5) ∧
      HasDerivAt (upperEnvelopeR0 3 2 nodeOvershootDensity) (-240) (3 / 100) := by
  obtain ⟨hRint, hR, hρ, hρ₁⟩ :
      (1 : ℝ) < 2 ∧ (2 : ℝ) < 3 ∧ (0 : ℝ) < 1 / 20 ∧ (1 / 20 : ℝ) ≤ 1 := by norm_num
  have hq := isPreisachDensity_nodeOvershootDensity
  have hcongr : (∫ y in (0 : ℝ)..(3 / 100), ∫ x in (0 : ℝ)..y, nodeOvershootDensity (x, y)) =
      ∫ y in (0 : ℝ)..(3 / 100), y * nodeOvershootProfile y :=
    intervalIntegral.integral_congr fun y _ ↦ by
      simp only [nodeOvershootDensity_apply, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have hR_val : upperEnvelopeR0 3 2 nodeOvershootDensity (3 / 100) = 5 / 2 := by
    rw [upperEnvelopeR0_eq_iteratedIntegral 3 2 hq ⟨by norm_num, by norm_num⟩, hcongr,
      nodeOvershootProfile_integrals.1]; norm_num
  have hI_eq : endemicContinuumI hRint hR hρ hρ₁ hq 0 = 3 / 100 :=
    ((endemicContinuumI_eq_iff hRint hR hρ hρ₁ hq ⟨le_rfl, zero_le_one⟩
      ⟨by norm_num, by norm_num⟩).mpr
        (by rw [endemicBalanceFn_def, thetaEnvelopeR0_zero, hR_val]; norm_num)).symm
  have hE_eq : endemicContinuumEq hRint hR hρ hρ₁ hq 0 = (3 / 100, 2 / 5) := Prod.ext
    (by rw [endemicContinuumEq_fst hRint hR hρ hρ₁ hq ⟨le_rfl, zero_le_one⟩, hI_eq])
    (by rw [endemicContinuumEq_snd, endemicContinuumR0_def, thetaEnvelopeR0_zero, hI_eq, hR_val];
        norm_num)
  have hpk : nodeOvershootProfile (3 / 100) = 8000 := by rw [nodeOvershootProfile_def]; norm_num
  refine ⟨hR_val, hE_eq, (hasDerivAt_upperEnvelopeR0_of_continuousOn 3 2 hq
    (continuous_nodeOvershootProfile.comp continuous_snd).continuousOn
    ⟨by norm_num, by norm_num⟩).congr_deriv ?_⟩
  simp only [nodeOvershootDensity_apply, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    hpk]; norm_num

/-- For `Rnat = 3`, `Rint = 2`, `ρ = 1 / 20`, and `q = nodeOvershootDensity`, the equilibrium
`E₀ = (3 / 100, 2 / 5)` is a stable node (`IsEnvelopeNode`). -/
theorem isEnvelopeNode_nodeOvershootDensity :
    IsEnvelopeNode (Rnat := 3) (Rint := 2) (ρ := 1 / 20)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      isPreisachDensity_nodeOvershootDensity := by
  obtain ⟨hR_val, hE_eq, hd⟩ := nodeOvershoot_equilibrium_and_deriv
  rw [isEnvelopeNode_def]; refine ⟨by rw [hE_eq]; exact hd.differentiableAt, ?_⟩; rw [hE_eq]
  simp only [Matrix.det_fin_two, Matrix.trace_fin_two, envelopeSIRJacobian_00,
    envelopeSIRJacobian_01, envelopeSIRJacobian_10, envelopeSIRJacobian_11, hd.deriv, hR_val]
  norm_num

/-- **Counterexample to the node-regime remark in §3.5 (lines 673–678)**: at `Rnat = 3`,
`Rint = 2`, `ρ = 1 / 20`, and `q = nodeOvershootDensity`, `E₀ = (3 / 100, 2 / 5)` satisfies
`IsEnvelopeNode`, yet every Preisach trajectory starting in `initialNearInfectionFreeSet ε`
(`0 < ε ≤ 1 / 100`), every forward `envelopeSIRField` trajectory on `sirSimplex` starting in
`initialNearInfectionFreeSet (1 / 100)`, and every two-sided `envelopeSIRField` trajectory in
`sirSimplex` with `0 < I(t)` tending to `E_* = (0, 1)` at `-∞` reaches `I = 3 / 50 > E₀.1`. -/
theorem exists_counterexample_node_peak_overshoot :
    let hRint : (1 : ℝ) < 2 := by norm_num
    let hR : (2 : ℝ) < 3 := by norm_num
    let hρ : (0 : ℝ) < 1 / 20 := by norm_num
    let hρ₁ : (1 / 20 : ℝ) ≤ 1 := by norm_num
    let hq := isPreisachDensity_nodeOvershootDensity
    let E₀ := endemicContinuumEq hRint hR hρ hρ₁ hq 0
    IsPreisachDensity nodeOvershootDensity ∧
      upperEnvelopeR0 3 2 nodeOvershootDensity (3 / 100) = 5 / 2 ∧ E₀ = (3 / 100, 2 / 5) ∧
      HasDerivAt (upperEnvelopeR0 3 2 nodeOvershootDensity) (-240) (3 / 100) ∧
      IsEnvelopeNode hRint hR hρ hρ₁ hq ∧
      (∀ ε : ℝ, 0 < ε → ε ≤ 1 / 100 → ∀ u : PreisachPhasePoint,
        (u.I₀, u.S₀) ∈ initialNearInfectionFreeSet ε → ∀ I S : ℝ → ℝ, I 0 = u.I₀ → S 0 = u.S₀ →
          IsPreisachSIRSolution 3 2 (1 / 20) nodeOvershootDensity u.r₀ I S →
          (∃ t' > 0, I t' = 3 / 50) ∧ 3 / 50 ≤ sSup (I '' Ioi 0) ∧ E₀.1 < sSup (I '' Ioi 0)) ∧
      (∀ x₀ ∈ initialNearInfectionFreeSet (1 / 100), ∀ x : ℝ → ℝ × ℝ,
        ODE.IsGlobalForwardODESol (envelopeSIRField 3 2 (1 / 20) nodeOvershootDensity)
          sirSimplex x₀ x →
        (∃ t' > 0, (x t').1 = 3 / 50) ∧ E₀.1 < sSup ((fun t ↦ (x t).1) '' Ioi 0)) ∧
      (∀ γ : ℝ → ℝ × ℝ, (∀ t, γ t ∈ sirSimplex ∧ 0 < (γ t).1) →
        (∀ t, HasDerivAt γ (envelopeSIRField 3 2 (1 / 20) nodeOvershootDensity (γ t)) t) →
        Tendsto γ atBot (𝓝 infectionFreeEq) → ∃ t : ℝ, (γ t).1 = 3 / 50 ∧ E₀.1 < (γ t).1) := by
  intro hRint hR hρ hρ₁ hq E₀; obtain ⟨hR_val, hE_eq, hd⟩ := nodeOvershoot_equilibrium_and_deriv
  have hE₀_fst : E₀.1 = 3 / 100 := congrArg Prod.fst hE_eq
  have hfwd : ∀ x₀ ∈ initialNearInfectionFreeSet (1 / 100), ∀ x : ℝ → ℝ × ℝ,
      ODE.IsGlobalForwardODESol (envelopeSIRField 3 2 (1 / 20) nodeOvershootDensity)
        sirSimplex x₀ x →
      (∃ t' > 0, (x t').1 = 3 / 50) ∧ E₀.1 < sSup ((fun t ↦ (x t).1) '' Ioi 0) := by
    intro x₀ hx₀ x hx; have hx₀' := mem_initialNearInfectionFreeSet.mp hx₀
    obtain ⟨t', ⟨ht'_pos, hxt', _, _, _⟩, _⟩ := sir_reaches_level_of_reproduction_ge hRint hρ
      (s₀ := 3 / 5) (i₀ := 3 / 50) (ε₀ := 1 / 100) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (I := fun t ↦ (x t).1) (S := fun t ↦ (x t).2)
      (continuous_fst.comp_continuousOn hx.continuousOn)
      (continuous_snd.comp_continuousOn hx.continuousOn) (fun _ ht ↦ hx.mem_domain ht)
      (fun t _ ↦ (envelopeR0_bounds hR.le hq (x t).1).1.trans
        (envelopeR0_bounds hR.le hq (x t).1).2.1)
      (fun _ ht ↦ hasDerivWithinAt_envelope_coords hx ht)
      (hx.apply_zero.symm ▸ hx₀'.1) (hx.apply_zero.symm ▸ by linarith)
      (hx.apply_zero.symm ▸ hx₀'.2.2)
    have hbdd : BddAbove ((fun t ↦ (x t).1) '' Ioi 0) := ⟨1, fun y ⟨t, ht, hy⟩ ↦ by
      have hs := mem_sirSimplex_iff.mp (hx.mem_domain ht.le); linarith [hy, hs.2.1, hs.2.2]⟩
    have hsup : 3 / 50 ≤ sSup ((fun t ↦ (x t).1) '' Ioi 0) :=
      hxt' ▸ le_csSup hbdd ⟨t', ht'_pos, rfl⟩
    exact ⟨⟨t', ht'_pos, hxt'⟩, by linarith [hE₀_fst]⟩
  refine ⟨hq, hR_val, hE_eq, hd, isEnvelopeNode_nodeOvershootDensity, ?_, hfwd, ?_⟩
  · intro ε _ hε_le u hu I S hI0 hS0 hsol; rw [mem_initialNearInfectionFreeSet] at hu
    obtain ⟨t', ⟨ht'_pos, hIt', _, _, _⟩, _⟩ := preisach_reaches_level_before_susceptible_drop
      hRint hR.le hρ hρ₁ hq (s₀ := 3 / 5) (i₀ := 3 / 50) (ε₀ := 1 / 100) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) u hu.1 (by linarith) (by linarith) hI0 hS0 hsol
    have hinv := sirSimplex_invariant hρ.le hρ₁ hq hsol (hI0.symm ▸ u.compat)
      (by rw [mem_sirSimplex_iff, hI0, hS0]; exact ⟨u.nonneg_I, u.nonneg_S, u.sum_le_one⟩)
    have hbdd : BddAbove (I '' Ioi 0) := ⟨1, fun y ⟨t, ht, hy⟩ ↦ by
      have hs := mem_sirSimplex_iff.mp (hinv t ht.le).1; linarith [hy, hs.2.1, hs.2.2]⟩
    have hsup : 3 / 50 ≤ sSup (I '' Ioi 0) := hIt' ▸ le_csSup hbdd ⟨t', ht'_pos, rfl⟩
    exact ⟨⟨t', ht'_pos, hIt'⟩, hsup, by linarith [hE₀_fst]⟩
  · intro γ hγ_dom hγ_d hγ_bot
    have hS_lim : Tendsto (fun t ↦ (γ t).2) atBot (𝓝 1) := by
      simpa only [Function.comp_def, infectionFreeEq_snd] using
        continuous_snd.continuousAt.tendsto.comp hγ_bot
    obtain ⟨t₀, hd0⟩ := (Metric.tendsto_nhds.mp hS_lim (1 / 100) (by norm_num)).exists
    rw [Real.dist_eq] at hd0; have hs := mem_sirSimplex_iff.mp (hγ_dom t₀).1
    have hγ0_mem : γ t₀ ∈ initialNearInfectionFreeSet (1 / 100) :=
      mem_initialNearInfectionFreeSet.mpr ⟨(hγ_dom t₀).2, by linarith [hs.2.2],
        by linarith [(abs_lt.mp hd0).1]⟩
    have hx_sol : ODE.IsGlobalForwardODESol
        (envelopeSIRField 3 2 (1 / 20) nodeOvershootDensity) sirSimplex (γ t₀)
        (fun s ↦ γ (t₀ + s)) := by
      rw [ODE.isGlobalForwardODESol_iff]
      refine ⟨by simp only [add_zero], fun s _ ↦ (hγ_dom (t₀ + s)).1, fun s _ ↦ ?_⟩
      have hsh : HasDerivAt (fun u : ℝ ↦ t₀ + u) 1 s := by
        simpa using (hasDerivAt_id' s).const_add t₀
      exact ((hγ_d (t₀ + s)).scomp s hsh |>.congr_deriv (one_smul ℝ _)).hasDerivWithinAt
    obtain ⟨⟨t', _, hxt'⟩, _⟩ := hfwd (γ t₀) hγ0_mem (fun s ↦ γ (t₀ + s)) hx_sol
    exact ⟨t₀ + t', hxt', by linarith [hE₀_fst]⟩

/-! ### 4. Global Linear-Barrier Positive Invariance and Uniform Node Regime -/

private lemma deriv_nonneg_of_neg_before_zero {f : ℝ → ℝ} {t d : ℝ} (ht : 0 < t)
    (hf0 : f t = 0) (hneg : ∀ s ∈ Ico 0 t, f s < 0) (hd : HasDerivAt f d t) : 0 ≤ d := by
  have hlim : Tendsto (slope f t) (𝓝[Ioo 0 t] t) (𝓝 d) :=
    (hasDerivAt_iff_tendsto_slope.mp hd).mono_left (nhdsWithin_mono t fun _ hs ↦ ne_of_lt hs.2)
  have : (𝓝[Ioo 0 t] t).NeBot := by rw [nhdsWithin_Ioo_eq_nhdsLT ht]; infer_instance
  refine ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun s hs ↦ ?_)
  rw [slope_def_field, hf0, sub_zero]
  exact div_nonneg_of_nonpos (hneg s ⟨hs.1.le, hs.2⟩).le (sub_nonpos.mpr hs.2.le)

private lemma endemicEq_zero_identities {Rnat Rint ρ : ℝ} (hRint : 1 < Rint)
    (hR : Rint < Rnat) (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q) :
    let E₀ := endemicContinuumEq hRint hR hρ hρ₁ hq 0
    0 < E₀.1 ∧ E₀.1 < 1 ∧ 0 < E₀.2 ∧ E₀.2 = 1 / upperEnvelopeR0 Rnat Rint q E₀.1 ∧
      E₀.1 + ρ * E₀.2 = ρ ∧ upperEnvelopeR0 Rnat Rint q E₀.1 * E₀.2 = 1 := by
  intro E₀; have h0 : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have hfst := endemicContinuumEq_fst hRint hR hρ hρ₁ hq h0
  have hIoo := endemicContinuumI_mem_Ioo hRint hR hρ hρ₁ hq h0
  have hS0 : E₀.2 = 1 / upperEnvelopeR0 Rnat Rint q E₀.1 := by
    dsimp [E₀]; rw [endemicContinuumEq_snd, endemicContinuumR0_def, thetaEnvelopeR0_zero, ← hfst]
  have hSsub : E₀.2 = 1 - E₀.1 / ρ := by
    dsimp [E₀]; rw [endemicContinuumEq_snd_eq_sub_div hRint hR hρ hρ₁ hq h0, ← hfst]
  have hR0 : 0 < upperEnvelopeR0 Rnat Rint q E₀.1 := by linarith [envelopeR0_bounds hR.le hq E₀.1]
  exact ⟨hfst ▸ hIoo.1, hfst ▸ hIoo.2, hS0 ▸ div_pos zero_lt_one hR0, hS0,
    by rw [hSsub]; field_simp [hρ.ne']; ring, by rw [hS0]; exact mul_one_div_cancel hR0.ne'⟩

private def linearBarrierCond {Rnat Rint ρ : ℝ} (hRint : 1 < Rint) (hR : Rint < Rnat)
    (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q) (m : ℝ) : Prop :=
  let E₀ := endemicContinuumEq hRint hR hρ hρ₁ hq 0
  ∀ I ∈ Icc 0 E₀.1, I < E₀.1 →
    (envelopeSIRField Rnat Rint ρ q (I, E₀.2 + m * (E₀.1 - I))).2 +
      m * (envelopeSIRField Rnat Rint ρ q (I, E₀.2 + m * (E₀.1 - I))).1 < 0

private lemma shifted_barrier_field_neg {Rnat Rint ρ m : ℝ}
    (hRint : 1 < Rint) (hR : Rint < Rnat) (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q) (hm : 1 < m)
    (hbar : linearBarrierCond hRint hR hρ hρ₁ hq m) :
    let E₀ := endemicContinuumEq hRint hR hρ hρ₁ hq 0
    ∃ δ₀ > 0, δ₀ ≤ 1 - E₀.1 ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∀ x ∈ Icc 0 (E₀.1 + δ),
      (m - 1) * upperEnvelopeR0 Rnat Rint q x * (E₀.2 + m * (E₀.1 + δ - x)) * x -
        m * x - ρ * (E₀.2 + m * (E₀.1 + δ - x)) + ρ < 0 := by
  intro E₀; have hm1 : 0 < m - 1 := sub_pos.mpr hm
  have hRnat_pos : 0 < Rnat := by linarith
  have hid0 := endemicEq_zero_identities hRint hR hρ hρ₁ hq
  have hI_pos : 0 < E₀.1 := hid0.1; have hI_lt1 : E₀.1 < 1 := hid0.2.1
  have hS_pos : 0 < E₀.2 := hid0.2.2.1; have hρ_rel : E₀.1 + ρ * E₀.2 = ρ := hid0.2.2.2.2.1
  set R_star := upperEnvelopeR0 Rnat Rint q E₀.1; have hRS_one : R_star * E₀.2 = 1 := hid0.2.2.2.2.2
  have hR_pos : 0 < R_star := by linarith [envelopeR0_bounds hR.le hq E₀.1]
  let g : ℝ → ℝ := fun x ↦ (envelopeSIRField Rnat Rint ρ q (x, E₀.2 + m * (E₀.1 - x))).2 +
    m * (envelopeSIRField Rnat Rint ρ q (x, E₀.2 + m * (E₀.1 - x))).1
  have hg_zero : g E₀.1 = 0 := by
    dsimp [g]; rw [sub_self, mul_zero, add_zero, Prod.mk.eta,
      (envelopeSIRField_endemicContinuumEq_zero hRint hR hρ hρ₁ hq).1]
    simp only [Prod.fst_zero, Prod.snd_zero, mul_zero, add_zero]
  set qm := 1 / (4 * m); have hqm_pos : 0 < qm := by dsimp [qm]; positivity
  have hmqm : m * qm = 1 / 4 := by dsimp [qm]; field_simp [(by linarith : m ≠ 0)]
  have hslope_at : (m - 1) * upperEnvelopeR0 Rnat Rint q E₀.1 * E₀.1 - ρ < -2 * qm := by
    let w₀ : ℝ := min (E₀.1 / 2) (1 / (2 * m * (m - 1) * R_star))
    have hw₀_pos : 0 < w₀ := lt_min (half_pos hI_pos) (div_pos zero_lt_one (by positivity))
    have hw₀_lt : w₀ < E₀.1 := (min_le_left _ _).trans_lt (half_lt_self hI_pos)
    have hg_neg : g (E₀.1 - w₀) < 0 := hbar (E₀.1 - w₀) ⟨by linarith, by linarith⟩ (by linarith)
    have hR_ge := antitone_upperEnvelopeR0 hR.le hq (by linarith : E₀.1 - w₀ ≤ E₀.1)
    have hmR := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hR_ge (by positivity : 0 ≤ E₀.2 + m * w₀))
      (by linarith : 0 ≤ E₀.1 - w₀)
    have hid : (m - 1) * R_star * (E₀.2 + m * w₀) * (E₀.1 - w₀) - m * (E₀.1 - w₀) -
        ρ * (E₀.2 + m * w₀) + ρ = w₀ * (1 + m * ((m - 1) * R_star * (E₀.1 - w₀) - ρ)) := by
      linear_combination (m - 1) * (E₀.1 - w₀) * hRS_one - hρ_rel
    have hlow : w₀ * (1 + m * ((m - 1) * R_star * (E₀.1 - w₀) - ρ)) ≤ g (E₀.1 - w₀) := by
      dsimp [g]; rw [envelopeSIRField_fst, envelopeSIRField_snd,
        show E₀.1 - (E₀.1 - w₀) = w₀ by ring]; nlinarith
    have hw₀_bd : m * (m - 1) * R_star * w₀ ≤ 1 / 2 := by
      linarith [(le_div_iff₀ (by positivity : 0 < 2 * m * (m - 1) * R_star)).mp
        (min_le_right (E₀.1 / 2) (1 / (2 * m * (m - 1) * R_star)))]
    have hneg2 : m * ((m - 1) * R_star * E₀.1 - ρ) < -1 / 2 := by nlinarith
    change (m - 1) * R_star * E₀.1 - ρ < -2 * qm; nlinarith [hmqm]
  have hφ_cont : Continuous fun x : ℝ ↦ (m - 1) * upperEnvelopeR0 Rnat Rint q x * x - ρ :=
    ((continuous_const.mul (continuous_upperEnvelopeR0 Rnat Rint hq)).mul continuous_id).sub
      continuous_const
  obtain ⟨r, hr_pos, hr_nbd⟩ :=
    Metric.continuousAt_iff.mp (hφ_cont.continuousAt (x := E₀.1)) qm hqm_pos
  let r₁ : ℝ := min (r / 2) (E₀.1 / 2)
  have hr₁_pos : 0 < r₁ := lt_min (half_pos hr_pos) (half_pos hI_pos)
  have hg_cont : Continuous g := by
    have hf := (continuous_envelopeSIRField Rnat Rint ρ hq).comp
      (by fun_prop : Continuous fun x : ℝ ↦ (x, E₀.2 + m * (E₀.1 - x)))
    exact (continuous_snd.comp hf).add (continuous_const.mul (continuous_fst.comp hf))
  have hIcc_ne : (Icc 0 (E₀.1 - r₁)).Nonempty :=
    ⟨0, le_rfl, by dsimp [r₁]; linarith [min_le_right (r / 2) (E₀.1 / 2)]⟩
  obtain ⟨x_m, hx_m_mem, hx_m_max⟩ := isCompact_Icc.exists_isMaxOn hIcc_ne hg_cont.continuousOn
  have hx_m_lt : x_m < E₀.1 := by linarith [hx_m_mem.2, hr₁_pos]
  have hg_max_neg : g x_m < 0 := hbar x_m ⟨hx_m_mem.1, hx_m_lt.le⟩ hx_m_lt
  let C_up : ℝ := m * ((m - 1) * Rnat * E₀.1 + 1)
  have hC_up_pos : 0 < C_up := by dsimp [C_up]; positivity
  let δ₀ : ℝ := min (min (1 - E₀.1) (1 / (4 * m * (m - 1) * R_star))) (-g x_m / (2 * C_up))
  refine ⟨δ₀, lt_min (lt_min (sub_pos.mpr hI_lt1) (by positivity))
      (div_pos (by linarith) (by positivity)),
    (min_le_left _ _).trans (min_le_left _ _), fun δ hδ_pos hδ_le x hx_mem ↦ ?_⟩
  have hdecomp : (m - 1) * upperEnvelopeR0 Rnat Rint q x * (E₀.2 + m * (E₀.1 + δ - x)) * x -
      m * x - ρ * (E₀.2 + m * (E₀.1 + δ - x)) + ρ =
      g x + m * δ * ((m - 1) * upperEnvelopeR0 Rnat Rint q x * x - ρ) := by
    dsimp [g]; rw [envelopeSIRField_fst, envelopeSIRField_snd]; ring
  rcases le_or_gt x (E₀.1 - r₁) with hcase1 | hgt1
  · have hg_le : g x ≤ g x_m := hx_m_max ⟨hx_mem.1, hcase1⟩
    have h1 := mul_le_mul (envelopeR0_bounds hR.le hq x).2.2 (by linarith : x ≤ E₀.1)
      hx_mem.1 hRnat_pos.le
    have hterm_le : (m - 1) * upperEnvelopeR0 Rnat Rint q x * x - ρ ≤
        (m - 1) * Rnat * E₀.1 + 1 := by nlinarith
    have hδC : m * δ * ((m - 1) * upperEnvelopeR0 Rnat Rint q x * x - ρ) ≤ -g x_m / 2 :=
      calc m * δ * ((m - 1) * upperEnvelopeR0 Rnat Rint q x * x - ρ)
          ≤ δ * C_up := by
            dsimp [C_up]; linarith [mul_le_mul_of_nonneg_left hterm_le (by positivity : 0 ≤ m * δ)]
        _ ≤ (-g x_m / (2 * C_up)) * C_up :=
            mul_le_mul_of_nonneg_right (hδ_le.trans (min_le_right _ _)) hC_up_pos.le
        _ = -g x_m / 2 := by field_simp [hC_up_pos.ne']
    rw [hdecomp]; linarith
  · rcases le_or_gt x E₀.1 with hcase2 | hcase3
    · have hg_nonpos : g x ≤ 0 := hcase2.eq_or_lt.elim (fun h ↦ h ▸ hg_zero.le)
        fun hlt ↦ (hbar x ⟨hx_mem.1, hlt.le⟩ hlt).le
      have hnb := hr_nbd (by
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hcase2)]
        linarith [min_le_left (r / 2) (E₀.1 / 2)])
      rw [Real.dist_eq] at hnb
      have hφ_neg : (m - 1) * upperEnvelopeR0 Rnat Rint q x * x - ρ < -qm := by
        linarith [(abs_lt.mp hnb).2, hslope_at]
      have hmδ := mul_lt_mul_of_pos_left hφ_neg (by positivity : 0 < m * δ)
      have hmδ_eq : m * δ * (-qm) = -δ / 4 := by linear_combination -δ * hmqm
      rw [hdecomp]; linarith
    · set v := E₀.1 + δ - x; have hv_nn : 0 ≤ v := sub_nonneg.mpr hx_mem.2
      have hR_le_s := antitone_upperEnvelopeR0 hR.le hq hcase3.le
      have hstep1 : (m - 1) * upperEnvelopeR0 Rnat Rint q x * (E₀.2 + m * v) * x -
          m * x - ρ * (E₀.2 + m * v) + ρ ≤
          (m - 1) * R_star * (E₀.2 + m * v) * x - m * x - ρ * (E₀.2 + m * v) + ρ := by
        have := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hR_le_s (by positivity : 0 ≤ E₀.2 + m * v)) hx_mem.1
        nlinarith
      have hid : (m - 1) * R_star * (E₀.2 + m * v) * x - m * x - ρ * (E₀.2 + m * v) + ρ =
          -(x - E₀.1) + m * v * ((m - 1) * R_star * x - ρ) := by
        linear_combination (m - 1) * x * hRS_one - hρ_rel
      have hδ_s : δ ≤ 1 / (4 * m * (m - 1) * R_star) :=
        hδ_le.trans ((min_le_left _ _).trans (min_le_right _ _))
      have hdiff_I : (m - 1) * R_star * (x - E₀.1) ≤ qm :=
        calc (m - 1) * R_star * (x - E₀.1)
            ≤ (m - 1) * R_star * (1 / (4 * m * (m - 1) * R_star)) :=
              mul_le_mul_of_nonneg_left ((by linarith : x - E₀.1 ≤ δ).trans hδ_s) (by positivity)
          _ = qm := by
              dsimp [qm]; field_simp [(by positivity : (m - 1) * R_star ≠ 0), (by linarith : m ≠ 0)]
      have hφ_x : (m - 1) * R_star * x - ρ ≤ -qm := by
        change (m - 1) * R_star * E₀.1 - ρ < -2 * qm at hslope_at; linarith
      have hmv := mul_le_mul_of_nonneg_left hφ_x (by positivity : 0 ≤ m * v)
      have hmv_eq : m * v * (-qm) = -v / 4 := by linear_combination -v * hmqm
      have hv_sum : (x - E₀.1) + v = δ := by dsimp [v]; ring
      linarith

private lemma sir_linear_barrier_of_reproduction_le {Rnat Rint ρ m : ℝ}
    (hRint : 1 < Rint) (hR : Rint < Rnat) (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q) (hm : 1 < m)
    (hbar : linearBarrierCond hRint hR hρ hρ₁ hq m)
    {I S R : ℝ → ℝ} (hIc : ContinuousOn I (Ici 0)) (hSc : ContinuousOn S (Ici 0))
    (hnn : ∀ t ≥ 0, 0 ≤ I t ∧ 0 ≤ S t) (hRle : ∀ t ≥ 0, R t ≤ upperEnvelopeR0 Rnat Rint q (I t))
    (hd : ∀ t ≥ 0, HasDerivWithinAt I (R t * S t * I t - I t) (Ici 0) t ∧
      HasDerivWithinAt S (-R t * S t * I t - ρ * S t + ρ) (Ici 0) t)
    (hI0_le : I 0 ≤ (endemicContinuumEq hRint hR hρ hρ₁ hq 0).1)
    (hS0_le : S 0 ≤ (endemicContinuumEq hRint hR hρ hρ₁ hq 0).2 +
      m * ((endemicContinuumEq hRint hR hρ hρ₁ hq 0).1 - I 0)) :
    let E₀ := endemicContinuumEq hRint hR hρ hρ₁ hq 0
    ∀ t ≥ 0, I t ≤ E₀.1 ∧ S t ≤ E₀.2 + m * (E₀.1 - I t) := by
  intro E₀; have hid0 := endemicEq_zero_identities hRint hR hρ hρ₁ hq
  have hI_pos : 0 < E₀.1 := hid0.1; have hI_lt1 : E₀.1 < 1 := hid0.2.1
  have hS_pos : 0 < E₀.2 := hid0.2.2.1
  have hRS_one : upperEnvelopeR0 Rnat Rint q E₀.1 * E₀.2 = 1 := hid0.2.2.2.2.2
  obtain ⟨δ₀, hδ₀_pos, hδ₀_1, hfield_neg⟩ := shifted_barrier_field_neg hRint hR hρ hρ₁ hq hm hbar
  have hshift : ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∀ t ≥ 0,
      I t < E₀.1 + δ ∧ S t + m * I t < E₀.2 + m * (E₀.1 + δ) := by
    intro δ hδ_pos hδ_le t ht; let V₁ : ℝ → ℝ := fun s ↦ I s - (E₀.1 + δ)
    let V₂ : ℝ → ℝ := fun s ↦ S s + m * I s - (E₀.2 + m * (E₀.1 + δ))
    let V : ℝ → ℝ := fun s ↦ max (V₁ s) (V₂ s)
    have hV_cont : ContinuousOn V (Ici 0) :=
      continuous_max.comp_continuousOn ((hIc.sub continuousOn_const).prodMk
        ((hSc.add (continuousOn_const.mul hIc)).sub continuousOn_const))
    have hV0_neg : V 0 < 0 := max_lt (by dsimp [V₁]; linarith) (by dsimp [V₂]; nlinarith)
    suffices hVt : V t < 0 from ⟨by linarith [(le_max_left _ _).trans_lt hVt],
      by linarith [(le_max_right _ _).trans_lt hVt]⟩
    by_contra hge; push Not at hge
    obtain ⟨tstar, htstar, hV_zero, hneg_before⟩ := exists_first_zero_of_continuousOn V ht
      (hV_cont.mono Icc_subset_Ici_self) hV0_neg hge
    have ht_pos : 0 < tstar := htstar.1
    have hV1_le : V₁ tstar ≤ 0 := (le_max_left _ _).trans hV_zero.le
    have hV2_le : V₂ tstar ≤ 0 := (le_max_right _ _).trans hV_zero.le
    have hdI_at := (hd tstar ht_pos.le).1.hasDerivAt (Ici_mem_nhds ht_pos)
    have hdS_at := (hd tstar ht_pos.le).2.hasDerivAt (Ici_mem_nhds ht_pos)
    have hnn_star := hnn tstar ht_pos.le; have hR_star_le := hRle tstar ht_pos.le
    rcases max_cases (V₁ tstar) (V₂ tstar) with ⟨hmax1, _⟩ | ⟨hmax2, _⟩
    · have hV1_z : V₁ tstar = 0 := hmax1.symm.trans hV_zero
      have hI_eq : I tstar = E₀.1 + δ := by dsimp [V₁] at hV1_z; linarith
      have hS_le : S tstar ≤ E₀.2 := by dsimp [V₂] at hV2_le; rw [hI_eq] at hV2_le; linarith
      have hR_lt := strictAntiOn_upperEnvelopeR0 hR hq ⟨hI_pos.le, hI_lt1.le⟩
        ⟨by linarith, by linarith⟩ (by linarith : E₀.1 < E₀.1 + δ)
      have hRu_nn : 0 ≤ upperEnvelopeR0 Rnat Rint q (E₀.1 + δ) := by
        linarith [envelopeR0_bounds hR.le hq (E₀.1 + δ)]
      rw [hI_eq] at hR_star_le; have hRS_lt : R tstar * S tstar < 1 := by
        linarith [mul_le_mul hR_star_le hS_le hnn_star.2 hRu_nn,
          mul_lt_mul_of_pos_right hR_lt hS_pos, hRS_one]
      have hd1_nn := deriv_nonneg_of_neg_before_zero ht_pos hV1_z
        (fun s hs ↦ (le_max_left _ _).trans_lt (hneg_before s hs)) (hdI_at.sub_const (E₀.1 + δ))
      nlinarith [hI_eq]
    · have hV2_z : V₂ tstar = 0 := hmax2.symm.trans hV_zero
      have hS_eq : S tstar = E₀.2 + m * (E₀.1 + δ - I tstar) := by dsimp [V₂] at hV2_z; linarith
      have hI_hi : I tstar ≤ E₀.1 + δ := by dsimp [V₁] at hV1_le; linarith
      have hd2_nn := deriv_nonneg_of_neg_before_zero ht_pos hV2_z
        (fun s hs ↦ (le_max_right _ _).trans_lt (hneg_before s hs))
        (((hdS_at.add (hdI_at.const_mul m)).sub_const (E₀.2 + m * (E₀.1 + δ))).congr_deriv rfl)
      have hmR := mul_le_mul_of_nonneg_left hR_star_le
        (mul_nonneg (mul_nonneg (sub_nonneg.mpr hm.le) hnn_star.2) hnn_star.1)
      have hfn := hfield_neg δ hδ_pos hδ_le (I tstar) ⟨hnn_star.1, hI_hi⟩
      rw [← hS_eq] at hfn; linarith
  intro t ht; refine ⟨?_, ?_⟩
  · by_contra hgt; push Not at hgt; let δ := min δ₀ ((I t - E₀.1) / 2)
    have h := (hshift δ (lt_min hδ₀_pos (by linarith)) (min_le_left _ _) t ht).1
    linarith [min_le_right δ₀ ((I t - E₀.1) / 2)]
  · by_contra hgt; push Not at hgt
    let δ := min δ₀ ((S t + m * I t - (E₀.2 + m * E₀.1)) / (2 * m))
    have h := (hshift δ (lt_min hδ₀_pos (div_pos (by linarith) (by positivity)))
      (min_le_left _ _) t ht).2
    have h1 := mul_le_mul_of_nonneg_left
      (min_le_right δ₀ ((S t + m * I t - (E₀.2 + m * E₀.1)) / (2 * m))) (by linarith : 0 ≤ m)
    have h2 : m * ((S t + m * I t - (E₀.2 + m * E₀.1)) / (2 * m)) =
        (S t + m * I t - (E₀.2 + m * E₀.1)) / 2 := by field_simp [(by linarith : m ≠ 0)]
    linarith

/-- **Global linear-barrier positive invariance for coupled SIR–Preisach trajectories**. -/
theorem preisach_linear_barrier_upper_bound {Rnat Rint ρ m : ℝ}
    (hRint : 1 < Rint) (hR : Rint < Rnat) (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q) (hm : 1 < m)
    (hbar : let E₀ := endemicContinuumEq hRint hR hρ hρ₁ hq 0
      ∀ I ∈ Icc 0 E₀.1, I < E₀.1 →
        (envelopeSIRField Rnat Rint ρ q (I, E₀.2 + m * (E₀.1 - I))).2 +
          m * (envelopeSIRField Rnat Rint ρ q (I, E₀.2 + m * (E₀.1 - I))).1 < 0)
    (u : PreisachPhasePoint) (hI0_le : u.I₀ ≤ (endemicContinuumEq hRint hR hρ hρ₁ hq 0).1)
    (hS0_le : u.S₀ ≤ (endemicContinuumEq hRint hR hρ hρ₁ hq 0).2 +
      m * ((endemicContinuumEq hRint hR hρ hρ₁ hq 0).1 - u.I₀))
    {I S : ℝ → ℝ} (hI0 : I 0 = u.I₀) (hS0 : S 0 = u.S₀)
    (hsol : IsPreisachSIRSolution Rnat Rint ρ q u.r₀ I S) :
    let E₀ := endemicContinuumEq hRint hR hρ hρ₁ hq 0
    ∀ t ≥ 0, I t ≤ E₀.1 ∧ S t ≤ E₀.2 + m * (E₀.1 - I t) := by
  have hr₀ : IsCompatibleInit (I 0) u.r₀ := hI0.symm ▸ u.compat
  have hinv := sirSimplex_invariant hρ.le hρ₁ hq hsol hr₀
    (by rw [mem_sirSimplex_iff, hI0, hS0]; exact ⟨u.nonneg_I, u.nonneg_S, u.sum_le_one⟩)
  rw [isPreisachSIRSolution_def] at hsol
  exact sir_linear_barrier_of_reproduction_le hRint hR hρ hρ₁ hq hm hbar hsol.1 hsol.2.1
    (fun t ht ↦ let hs := mem_sirSimplex_iff.mp (hinv t ht).1; ⟨hs.1, hs.2.1⟩)
    (fun t ht ↦ (preisachOp_le_upperEnvelopeR0 hR.le hq ht
      (hsol.1.mono Icc_subset_Ici_self) hr₀).2)
    (fun t ht ↦ hsol.2.2 t ht) (hI0 ▸ hI0_le) (by rw [hI0, hS0]; exact hS0_le)

private lemma upperEnvelopeR0_uniform_eq (Rnat Rint : ℝ) {I : ℝ} (hI : I ∈ Icc (0 : ℝ) 1) :
    upperEnvelopeR0 Rnat Rint uniformPreisachDensity I = Rnat - (Rnat - Rint) * I ^ 2 := by
  have hinner : (∫ y in (0 : ℝ)..I, ∫ x in (0 : ℝ)..y, uniformPreisachDensity (x, y)) =
      ∫ y in (0 : ℝ)..I, y * ((2 : ℝ) + 0 * y) :=
    intervalIntegral.integral_congr fun y _ ↦ by
      simp only [uniformPreisachDensity_apply, intervalIntegral.integral_const, sub_zero,
        smul_eq_mul]; ring
  rw [upperEnvelopeR0_eq_iteratedIntegral Rnat Rint isPreisachDensity_uniform hI, hinner,
    integral_mul_affine]; ring

private lemma uniform_node_linear_barrier_cond :
    linearBarrierCond (Rnat := 5 / 4) (Rint := 9 / 8) (ρ := 9 / 10)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      isPreisachDensity_uniform (3 / 2) := by
  intro I hI_mem hI_lt
  obtain ⟨hRint, hR, hρ, hρ₁⟩ :
      (1 : ℝ) < 9 / 8 ∧ (9 / 8 : ℝ) < 5 / 4 ∧ (0 : ℝ) < 9 / 10 ∧ (9 / 10 : ℝ) ≤ 1 := by norm_num
  have hq := isPreisachDensity_uniform; set E₀ := endemicContinuumEq hRint hR hρ hρ₁ hq 0
  have hid0 := endemicEq_zero_identities hRint hR hρ hρ₁ hq
  have hE_pos : 0 < E₀.1 := hid0.1; have hE_lt1 : E₀.1 < 1 := hid0.2.1
  have hS_pos : 0 < E₀.2 := hid0.2.2.1
  have hρ_rel : E₀.1 + (9 / 10) * E₀.2 = 9 / 10 := hid0.2.2.2.2.1
  set R_star := upperEnvelopeR0 (5 / 4) (9 / 8) uniformPreisachDensity E₀.1
  have hS_inv : E₀.2 = 1 / R_star := hid0.2.2.2.1
  have hRS_one : R_star * E₀.2 = 1 := hid0.2.2.2.2.2
  have hfst := endemicContinuumEq_fst hRint hR hρ hρ₁ hq ⟨le_rfl, zero_le_one⟩
  have hsb := endemicContinuumI_strict_bounds hRint hR hρ hρ₁ hq ⟨le_rfl, zero_le_one⟩
  rw [← hfst, endemicEq_fst, endemicEq_fst] at hsb
  have hE_hi : E₀.1 < 9 / 50 := by linarith [hsb.2]
  have hRb := envelopeR0_bounds hR.le hq E₀.1; have hR_hi : R_star ≤ 5 / 4 := hRb.2.2
  have hR_nn : 0 ≤ R_star := by linarith [hRb.1, hRb.2.1]
  have hS_hi : E₀.2 ≤ 8 / 9 := by
    linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 9 / 8) (hRb.1.trans hRb.2.1),
      hS_inv]
  have hR_I : upperEnvelopeR0 (5 / 4) (9 / 8) uniformPreisachDensity I =
      R_star + (1 / 8) * (E₀.1 + I) * (E₀.1 - I) := by
    rw [upperEnvelopeR0_uniform_eq (5 / 4) (9 / 8) ⟨hI_mem.1, hI_mem.2.trans hE_lt1.le⟩,
      show R_star = 5 / 4 - (5 / 4 - 9 / 8) * E₀.1 ^ 2 from
        upperEnvelopeR0_uniform_eq (5 / 4) (9 / 8) ⟨hE_pos.le, hE_lt1.le⟩]; ring
  set w := E₀.1 - I; have hw_pos : 0 < w := sub_pos.mpr hI_lt
  have hw_hi : w < 9 / 50 := by dsimp [w]; linarith [hI_mem.1]
  have hsum_hi : E₀.1 + I < 9 / 25 := by linarith
  have hsum_nn : 0 ≤ E₀.1 + I := by linarith [hI_mem.1]
  have hid : (envelopeSIRField (5 / 4) (9 / 8) (9 / 10) uniformPreisachDensity
      (I, E₀.2 + (3 / 2) * (E₀.1 - I))).2 +
    (3 / 2) * (envelopeSIRField (5 / 4) (9 / 8) (9 / 10) uniformPreisachDensity
      (I, E₀.2 + (3 / 2) * (E₀.1 - I))).1 =
    w * (-7 / 20 + I * ((3 / 4) * R_star + (1 / 16) * (E₀.1 + I) * E₀.2 +
      (3 / 32) * (E₀.1 + I) * w)) := by
    rw [envelopeSIRField_fst, envelopeSIRField_snd, hR_I]; dsimp [w]
    linear_combination (1 / 2) * I * hRS_one - hρ_rel
  have hb2 : (1 / 16) * (E₀.1 + I) * E₀.2 ≤ 1 / 50 := by
    linarith [mul_le_mul hsum_hi.le hS_hi hS_pos.le (by norm_num)]
  have hb3 : (3 / 32) * (E₀.1 + I) * w ≤ 243 / 40000 := by
    linarith [mul_le_mul hsum_hi.le hw_hi.le hw_pos.le (by norm_num)]
  have hpos_in : 0 ≤ (3 / 4) * R_star + (1 / 16) * (E₀.1 + I) * E₀.2 +
      (3 / 32) * (E₀.1 + I) * w := by positivity
  have hbr_le := mul_le_mul (by linarith : I ≤ 9 / 50)
    (show (3 / 4) * R_star + (1 / 16) * (E₀.1 + I) * E₀.2 + (3 / 32) * (E₀.1 + I) * w ≤
      15 / 16 + 1 / 50 + 243 / 40000 by linarith) hpos_in (by norm_num)
  rw [hid]; nlinarith

/-- **Linear-barrier no-overshoot theorem in the uniform-density stable-node regime**: for
`uniformPreisachDensity` with `Rnat = 5 / 4`, `Rint = 9 / 8`, `ρ = 9 / 10` (`m = 3 / 2`), `E₀`
satisfies `IsEnvelopeNode`, and across `{u ∈ U | u.I₀ ≤ 1 / 20}` (including `1 - u.S₀ < 1 / 20`)
every Preisach and `envelopeSIRField` trajectory stays below `E₀.1` for all `t ≥ 0`. -/
theorem uniform_node_barrier_bound :
    let hRint : (1 : ℝ) < 9 / 8 := by norm_num
    let hR : (9 / 8 : ℝ) < 5 / 4 := by norm_num
    let hρ : (0 : ℝ) < 9 / 10 := by norm_num
    let hρ₁ : (9 / 10 : ℝ) ≤ 1 := by norm_num
    let hq := isPreisachDensity_uniform
    let E₀ := endemicContinuumEq hRint hR hρ hρ₁ hq 0
    IsEnvelopeNode hRint hR hρ hρ₁ hq ∧
      (∀ u : PreisachPhasePoint, u.I₀ ≤ 1 / 20 → ∀ I S : ℝ → ℝ, I 0 = u.I₀ → S 0 = u.S₀ →
        IsPreisachSIRSolution (5 / 4) (9 / 8) (9 / 10) uniformPreisachDensity u.r₀ I S →
        (∀ t ≥ 0, I t ≤ E₀.1 ∧ S t ≤ E₀.2 + (3 / 2) * (E₀.1 - I t)) ∧ sSup (I '' Ioi 0) ≤ E₀.1) ∧
      (∀ x₀ ∈ sirSimplex, x₀.1 ≤ 1 / 20 → ∀ x : ℝ → ℝ × ℝ,
        ODE.IsGlobalForwardODESol
          (envelopeSIRField (5 / 4) (9 / 8) (9 / 10) uniformPreisachDensity) sirSimplex x₀ x →
        (∀ t ≥ 0, (x t).1 ≤ E₀.1 ∧ (x t).2 ≤ E₀.2 + (3 / 2) * (E₀.1 - (x t).1)) ∧
          (x₀ ∈ openPosQuadrant → sSup ((fun t ↦ (x t).1) '' Ioi 0) = E₀.1)) := by
  intro hRint hR hρ hρ₁ hq E₀; have hid0 := endemicEq_zero_identities hRint hR hρ hρ₁ hq
  have hS_inv : E₀.2 = 1 / upperEnvelopeR0 (5 / 4) (9 / 8) uniformPreisachDensity E₀.1 :=
    hid0.2.2.2.1
  have hρ_rel : E₀.1 + (9 / 10) * E₀.2 = 9 / 10 := hid0.2.2.2.2.1
  have hfst := endemicContinuumEq_fst hRint hR hρ hρ₁ hq ⟨le_rfl, zero_le_one⟩
  have hsb := endemicContinuumI_strict_bounds hRint hR hρ hρ₁ hq ⟨le_rfl, zero_le_one⟩
  rw [← hfst, endemicEq_fst, endemicEq_fst] at hsb; have hRb := envelopeR0_bounds hR.le hq E₀.1
  have hS_hi : E₀.2 ≤ 8 / 9 := by
    linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 9 / 8) (hRb.1.trans hRb.2.1),
      hS_inv]
  have hbar_line : 187 / 180 ≤ E₀.2 + (3 / 2) * E₀.1 := by linarith [hρ_rel, hS_hi]
  have hinit_check : ∀ p : ℝ × ℝ, p ∈ sirSimplex → p.1 ≤ 1 / 20 →
      p.1 ≤ E₀.1 ∧ p.2 ≤ E₀.2 + (3 / 2) * (E₀.1 - p.1) := fun p hp hp1 ↦ by
    have hs := mem_sirSimplex_iff.mp hp; exact ⟨by linarith [hsb.1], by linarith [hs.2.2]⟩
  refine ⟨isEnvelopeNode_uniform_witness, ?_, ?_⟩
  · intro u hu1 I S hI0 hS0 hsol
    have hinit := hinit_check (u.I₀, u.S₀)
      (mem_sirSimplex_iff.mpr ⟨u.nonneg_I, u.nonneg_S, u.sum_le_one⟩) hu1
    have hall := preisach_linear_barrier_upper_bound hRint hR hρ hρ₁ hq (by norm_num)
      uniform_node_linear_barrier_cond u hinit.1 hinit.2 hI0 hS0 hsol
    exact ⟨hall, csSup_le ⟨I 1, 1, zero_lt_one, rfl⟩ fun y ⟨t, ht, hy⟩ ↦ hy ▸ (hall t ht.le).1⟩
  · intro x₀ hx₀ hx₀1 x hx; have hinit := hinit_check x₀ hx₀ hx₀1
    have hall := sir_linear_barrier_of_reproduction_le hRint hR hρ hρ₁ hq (by norm_num)
      uniform_node_linear_barrier_cond (I := fun t ↦ (x t).1) (S := fun t ↦ (x t).2)
      (continuous_fst.comp_continuousOn hx.continuousOn)
      (continuous_snd.comp_continuousOn hx.continuousOn)
      (fun _ ht ↦ mem_closedPosQuadrant_iff.mp (sirSimplex_subset_closedPosQuadrant
        (hx.mem_domain ht))) (fun _ _ ↦ le_rfl) (fun _ ht ↦ hasDerivWithinAt_envelope_coords hx ht)
      (hx.apply_zero.symm ▸ hinit.1) (by rw [hx.apply_zero]; exact hinit.2)
    refine ⟨hall, fun hx₀_pos ↦ le_antisymm
      (csSup_le ⟨(x 1).1, 1, zero_lt_one, rfl⟩ fun y ⟨t, ht, hy⟩ ↦ hy ▸ (hall t ht.le).1) ?_⟩
    have hlim : Tendsto (fun t ↦ (x t).1) atTop (𝓝 E₀.1) :=
      continuous_fst.continuousAt.tendsto.comp <|
        (endemicContinuumEq_zero_isGloballyAsymptoticallyStableIn_openPosQuadrant
          hRint hR hρ (by norm_num) hq).2.2 x
          (by simpa only [hx.apply_zero] using hx.mono_domain (subset_univ _))
          (hx.apply_zero.symm ▸ hx₀_pos)
    by_contra hlt; push Not at hlt
    let ε := (E₀.1 - sSup ((fun t ↦ (x t).1) '' Ioi 0)) / 2
    obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp hlim ε (by dsimp [ε]; linarith)
    have hd_t₁ := hT (max T 1) (le_max_left T 1); rw [Real.dist_eq] at hd_t₁
    have hbdd : BddAbove ((fun t ↦ (x t).1) '' Ioi 0) :=
      ⟨E₀.1, fun y ⟨t, ht, hy⟩ ↦ hy ▸ (hall t ht.le).1⟩
    have hle_sup := le_csSup hbdd ⟨max T 1, lt_of_lt_of_le zero_lt_one (le_max_right T 1), rfl⟩
    have h1 := (abs_lt.mp hd_t₁).1; dsimp [ε] at h1; linarith

end Papers.arxiv_2103_07989

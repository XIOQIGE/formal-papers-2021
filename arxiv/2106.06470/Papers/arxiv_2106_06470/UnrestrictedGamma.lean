module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Veronika Auer-Volkmann, Lisa Beck, Bernd
   Schmidt, "Eigendamage: an Eigendeformation model for the variational approximation of
   cohesive fracture -- a one-dimensional case study", arXiv:2106.06470 (arXiv:2106.06470v2),
   https://arxiv.org/abs/2106.06470, DOI: https://doi.org/10.1007/s10231-022-01196-9. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_06470.CompactnessKInfty
public import Papers.arxiv_2106_06470.GammaLiminf
public import Papers.arxiv_2106_06470.UnrestrictedLimsup

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Gluing

/-!
# Unrestricted (`K = ∞`) `Γ`-Liminf and Main `Γ`-Convergence Theorem (`arXiv:2106.06470v2`)

Establishes Corollary 5.7 (`main.tex:1199–1213`, sequential `Γ`-liminf inequality for unrestricted
displacements `K = ∞` in `L⁰((a, b); EReal) × 𝓜(a, b)` under `TendstoL0FlatLoc`) and combines it
with Corollary 6.5 (`UnrestrictedLimsup`) to prove Theorem 2.3 (`\label{mainresultKinfty}`,
`main.tex:485–487`), verified under standard Lean axioms.

Because `TendstoL0FlatLoc` tests flat convergence away from an arbitrary finite subset of `(a, b)`,
the exact global `Γ`-limit on all of `L⁰((a, b); EReal) × 𝓜(a, b)` is the finite-set-relaxed
functional `limitEnergyKInftyRelaxed`, which coincides with `limitEnergyKInfty` on every strictly
admissible pair `(u, γ)` (`IsLimitAdmissibleKInfty a b u γ`); see
`README.md#formalization-notes` and `tendsto_zero_dirac_counterexample`.

## Main declarations

- `Papers.«arxiv-2106.06470».seqGammaLiminfKInfty`: sequential `Γ`-lower limit on
  `L⁰((a, b); EReal) × 𝓜(a, b)` under `TendstoL0FlatLoc`.
- `Papers.«arxiv-2106.06470».limitEnergyKInftyRelaxed_le_liminf`,
  `Papers.«arxiv-2106.06470».limitEnergyKInfty_le_liminf_of_admissible`,
  `Papers.«arxiv-2106.06470».limitEnergyKInftyRelaxed_le_seqGammaLiminfKInfty`: Corollary 5.7
  (`main.tex:1199–1213`).
- `Papers.«arxiv-2106.06470».seqGammaLiminfKInfty_eq_limitEnergyKInftyRelaxed`,
  `Papers.«arxiv-2106.06470».seqGammaLimsupKInfty_eq_limitEnergyKInftyRelaxed`,
  `Papers.«arxiv-2106.06470».gammaConvergence_kInftyRelaxed`,
  `Papers.«arxiv-2106.06470».gammaConvergence_kInfty_of_admissible`: Theorem 2.3
  (`mainresultKinfty`, `main.tex:485–487`).

## Source correspondence

- `arXiv:2106.06470v2`: Section `sec:settingoned`, Theorem `mainresultKinfty` (`main.tex:485–487`);
  Section `sec: estimate from below 1d`, Corollary 5.7 (`main.tex:1199–1213`).

## Formalization notes

See `README.md#formalization-notes` regarding finite-atomic perturbations in `𝓕(u)` under
`TendstoL0FlatLoc` (`main.tex:484`, Theorem 2.3, Corollary 5.7).
-/

public section

open Filter Function MeasureTheory Set TauCeti TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2106_06470

/-! ### 1. Sequential `Γ`-lower limit for `K = ∞` and subsequence extraction -/

/-- Sequential `Γ`-lower limit `E'(u, γ)` on `L⁰((a, b); EReal) × 𝓜(a, b)` with respect to
`TendstoL0FlatLoc` along `ε_n → 0⁺`. -/
noncomputable def seqGammaLiminfKInfty (a b c₀ : ℝ) (ε : ℕ → ℝ) (u : L0ERealIoo a b)
    (γ : SignedMeasure (Ioo a b)) : EReal :=
  ⨅ (uSeq : ℕ → L0ERealIoo a b) (γSeq : ℕ → SignedMeasure (Ioo a b))
    (_ : TendstoL0FlatLoc a b uSeq γSeq u γ),
    liminf (fun n ↦ approxEnergyKInfty a b c₀ (ε n) (uSeq n) (γSeq n)) atTop

/-- Unfolding identity for `seqGammaLiminfKInfty`. -/
theorem seqGammaLiminfKInfty_def (a b c₀ : ℝ) (ε : ℕ → ℝ) (u : L0ERealIoo a b)
    (γ : SignedMeasure (Ioo a b)) :
    seqGammaLiminfKInfty a b c₀ ε u γ =
      ⨅ (uSeq : ℕ → L0ERealIoo a b) (γSeq : ℕ → SignedMeasure (Ioo a b))
        (_ : TendstoL0FlatLoc a b uSeq γSeq u γ),
        liminf (fun n ↦ approxEnergyKInfty a b c₀ (ε n) (uSeq n) (γSeq n)) atTop := by
  rw [seqGammaLiminfKInfty]

/-- Every nonnegative sequence `f : ℕ → EReal` with `liminf f atTop < ⊤` admits a finite real
value `r₀ ≥ 0` with `liminf f atTop = r₀` and a strictly increasing subsequence `ψ` along which
`f (ψ k) ≤ r₀ + 1` and `f (ψ k) → r₀`. -/
theorem exists_subseq_tendsto_liminf_ereal_nonneg {f : ℕ → EReal}
    (hnn : ∀ n, (0 : EReal) ≤ f n) (hlt_top : liminf f atTop < ⊤) :
    ∃ (r₀ : ℝ) (ψ : ℕ → ℕ),
      0 ≤ r₀ ∧
      liminf f atTop = (r₀ : EReal) ∧
      StrictMono ψ ∧
      (∀ k, f (ψ k) ≤ ((r₀ + 1 : ℝ) : EReal)) ∧
      Tendsto (fun k ↦ f (ψ k)) atTop (𝓝 (r₀ : EReal)) := by
  have h0_le : (0 : EReal) ≤ liminf f atTop :=
    Filter.le_liminf_of_le (by isBoundedDefault) (Eventually.of_forall hnn)
  have hne_bot : liminf f atTop ≠ ⊥ := (EReal.bot_lt_coe 0 |>.trans_le h0_le).ne'
  have hne_top : liminf f atTop ≠ ⊤ := hlt_top.ne
  let r₀ : ℝ := (liminf f atTop).toReal
  have hr₀_eq : (r₀ : EReal) = liminf f atTop := EReal.coe_toReal hne_top hne_bot
  have hr₀_nn : 0 ≤ r₀ := EReal.coe_le_coe_iff.mp (hr₀_eq.symm ▸ h0_le)
  have hex (m N : ℕ) : ∃ n ≥ N,
      ((r₀ - 1 / ((m : ℝ) + 1) : ℝ) : EReal) < f n ∧
        f n < ((r₀ + 1 / ((m : ℝ) + 1) : ℝ) : EReal) := by
    have hlow_ev : ∀ᶠ n in atTop, ((r₀ - 1 / ((m : ℝ) + 1) : ℝ) : EReal) < f n := by
      have hlt : ((r₀ - 1 / ((m : ℝ) + 1) : ℝ) : EReal) < liminf f atTop := by
        rw [← hr₀_eq, EReal.coe_lt_coe_iff]
        linarith [show (0 : ℝ) < 1 / ((m : ℝ) + 1) by positivity]
      rw [liminf_eq_iSup_iInf_of_nat, lt_iSup_iff] at hlt
      obtain ⟨N₁, hN₁⟩ := hlt
      exact eventually_atTop.mpr ⟨N₁, fun n hn ↦ hN₁.trans_le (iInf₂_le n hn)⟩
    have hhigh_freq : ∃ᶠ n in atTop, f n < ((r₀ + 1 / ((m : ℝ) + 1) : ℝ) : EReal) := by
      by_contra hnot
      rw [Filter.not_frequently] at hnot
      have hle : ((r₀ + 1 / ((m : ℝ) + 1) : ℝ) : EReal) ≤ liminf f atTop :=
        Filter.le_liminf_of_le (by isBoundedDefault) (hnot.mono fun _ h ↦ not_lt.mp h)
      rw [← hr₀_eq, EReal.coe_le_coe_iff] at hle
      linarith [show (0 : ℝ) < 1 / ((m : ℝ) + 1) by positivity]
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hlow_ev
    obtain ⟨n, hn_ge, hn_hi⟩ := Filter.frequently_atTop.mp hhigh_freq (max N N₁)
    exact ⟨n, (le_max_left N N₁).trans hn_ge,
      hN₁ n ((le_max_right N N₁).trans hn_ge), hn_hi⟩
  let ψ : ℕ → ℕ := Nat.rec (hex 0 0).choose fun m prev ↦ (hex (m + 1) (prev + 1)).choose
  have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun m ↦
    Nat.lt_of_succ_le (hex (m + 1) (ψ m + 1)).choose_spec.1
  have hψ_bounds (m : ℕ) :
      ((r₀ - 1 / ((m : ℝ) + 1) : ℝ) : EReal) < f (ψ m) ∧
        f (ψ m) < ((r₀ + 1 / ((m : ℝ) + 1) : ℝ) : EReal) := by
    cases m with
    | zero => exact (hex 0 0).choose_spec.2
    | succ k => exact (hex (k + 1) (ψ k + 1)).choose_spec.2
  have hψ_le_one (k : ℕ) : f (ψ k) ≤ ((r₀ + 1 : ℝ) : EReal) := by
    refine (hψ_bounds k).2.le.trans (EReal.coe_le_coe_iff.mpr ?_)
    have hle : 1 / ((k : ℝ) + 1) ≤ 1 :=
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
    linarith
  have hlim_lo : Tendsto (fun m : ℕ ↦ ((r₀ - 1 / ((m : ℝ) + 1) : ℝ) : EReal)) atTop
      (𝓝 (r₀ : EReal)) := by
    refine (continuous_coe_real_ereal.tendsto r₀).comp ?_
    have ht := (tendsto_const_nhds (x := r₀)).sub tendsto_one_div_add_atTop_nhds_zero_nat
    rwa [sub_zero] at ht
  have hlim_hi : Tendsto (fun m : ℕ ↦ ((r₀ + 1 / ((m : ℝ) + 1) : ℝ) : EReal)) atTop
      (𝓝 (r₀ : EReal)) := by
    refine (continuous_coe_real_ereal.tendsto r₀).comp ?_
    have ht := (tendsto_const_nhds (x := r₀)).add tendsto_one_div_add_atTop_nhds_zero_nat
    rwa [add_zero] at ht
  have hψ_tend : Tendsto (fun m ↦ f (ψ m)) atTop (𝓝 (r₀ : EReal)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hlim_lo hlim_hi
      (fun m ↦ (hψ_bounds m).1.le) (fun m ↦ (hψ_bounds m).2.le)
  exact ⟨r₀, ψ, hr₀_nn, hr₀_eq.symm, hψ_mono, hψ_le_one, hψ_tend⟩

/-! ### 2. Measure uniqueness, partition energy upper bound, and monotone exhaustion -/

private lemma restrict_eq_away_finite_of_tendstoL0FlatLoc {a b : ℝ}
    {u : L0ERealIoo a b} {γ γ' : SignedMeasure (Ioo a b)}
    {uSeq : ℕ → L0ERealIoo a b} {γSeq : ℕ → SignedMeasure (Ioo a b)}
    (h₁ : TendstoL0FlatLoc a b uSeq γSeq u γ)
    (h₂ : TendstoL0FlatLoc a b uSeq γSeq u γ') :
    ∃ S : Set ℝ, S.Finite ∧
      γ.restrict (((↑) : Ioo a b → ℝ) ⁻¹' (finiteLocus a b u \ S)) =
        γ'.restrict (((↑) : Ioo a b → ℝ) ⁻¹' (finiteLocus a b u \ S)) := by
  obtain ⟨-, P₁, hflat₁⟩ := h₁
  obtain ⟨-, P₂, hflat₂⟩ := h₂
  let S : Set ℝ := P₁.interiorPts ∪ P₂.interiorPts
  have hS_fin : S.Finite := P₁.finite_interiorPts.union P₂.finite_interiorPts
  let U : Set ℝ := finiteLocus a b u \ S
  have hU_open : IsOpen U := isOpen_finiteLocus.sdiff hS_fin.isClosed
  let U_sub : Set (Ioo a b) := ((↑) : Ioo a b → ℝ) ⁻¹' U
  have hU_meas : MeasurableSet U_sub := hU_open.measurableSet.preimage measurable_subtype_coe
  let ν : SignedMeasure (Ioo a b) := γ - γ'
  have hres_cd {c d : ℝ} (hcd : c < d) (hsub : Icc c d ⊆ U) :
      restrictSignedMeasureIoo a b c d ν = 0 := by
    have hcl : closure (Ioo c d) = Icc c d := closure_Ioo hcd.ne
    have hcd_ioo : Ioo c d ⊆ Ioo a b :=
      Ioo_subset_Icc_self.trans (hsub.trans (sdiff_subset.trans finiteLocus_subset_Ioo))
    have ht1 : Tendsto (fun k ↦ FlatMeasureIoo.ofSignedMeasure
        (restrictSignedMeasureIoo a b c d (γSeq k))) atTop
        (𝓝 (FlatMeasureIoo.ofSignedMeasure (restrictSignedMeasureIoo a b c d γ))) := by
      rw [tendsto_flatMeasureIoo_iff]
      have ht := hflat₁ (Ioo c d) isOpen_Ioo (hcl ▸ isCompact_Icc)
        (hcl ▸ fun x hx ↦ ⟨(hsub hx).1, fun hm ↦ (hsub hx).2 (Or.inl hm)⟩)
      refine ht.congr fun k ↦ ?_
      rw [flatNormOnOpen_Ioo_sub_eq hcd_ioo, restrictSignedMeasureIoo_sub]
    have ht2 : Tendsto (fun k ↦ FlatMeasureIoo.ofSignedMeasure
        (restrictSignedMeasureIoo a b c d (γSeq k))) atTop
        (𝓝 (FlatMeasureIoo.ofSignedMeasure (restrictSignedMeasureIoo a b c d γ'))) := by
      rw [tendsto_flatMeasureIoo_iff]
      have ht := hflat₂ (Ioo c d) isOpen_Ioo (hcl ▸ isCompact_Icc)
        (hcl ▸ fun x hx ↦ ⟨(hsub hx).1, fun hm ↦ (hsub hx).2 (Or.inr hm)⟩)
      refine ht.congr fun k ↦ ?_
      rw [flatNormOnOpen_Ioo_sub_eq hcd_ioo, restrictSignedMeasureIoo_sub]
    have heq : restrictSignedMeasureIoo a b c d γ = restrictSignedMeasureIoo a b c d γ' :=
      congrArg FlatMeasureIoo.toSignedMeasure (tendsto_nhds_unique ht1 ht2)
    rw [restrictSignedMeasureIoo_sub, heq, sub_self]
  let Q := {q : ℚ × ℚ // (q.1 : ℝ) < (q.2 : ℝ) ∧ Icc (q.1 : ℝ) (q.2 : ℝ) ⊆ U}
  have hU_cov : U_sub = ⋃ q : Q, (((↑) : Ioo a b → ℝ) ⁻¹' Ioo (q.1.1 : ℝ) (q.1.2 : ℝ)) := by
    ext x; simp only [U_sub, mem_preimage, mem_iUnion]
    refine ⟨fun hxU ↦ ?_, fun ⟨q, hq⟩ ↦ q.2.2 (Ioo_subset_Icc_self hq)⟩
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU_open x.1 hxU
    obtain ⟨q₁, hq₁_l, hq₁_r⟩ := exists_rat_btwn (sub_lt_self x.1 (half_pos hr))
    obtain ⟨q₂, hq₂_l, hq₂_r⟩ := exists_rat_btwn (lt_add_of_pos_right x.1 (half_pos hr))
    refine ⟨⟨(q₁, q₂), hq₁_r.trans hq₂_l, fun z hz ↦ hball ?_⟩, hq₁_r, hq₂_l⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hν_tv : ν.totalVariation U_sub = 0 := by
    rw [hU_cov]; refine measure_iUnion_null fun q ↦ ?_
    let c := (q.1.1 : ℝ); let d := (q.1.2 : ℝ)
    have htv_eq : (restrictSignedMeasureIoo a b c d ν).totalVariation univ =
        ν.totalVariation (((↑) : Ioo a b → ℝ) ⁻¹' Ioo c d) := by
      rw [SignedMeasure.totalVariation_eq_variation, SignedMeasure.totalVariation_eq_variation,
        restrictSignedMeasureIoo_def, variation_comapSignedMeasureIoo,
        variation_mapSignedMeasureIoo, (measurableEmbedding_coe_Ioo c d).comap_apply,
        image_univ, Subtype.range_coe_subtype, ofPred_mem_eq,
        Measure.map_apply measurable_subtype_coe measurableSet_Ioo]
    rw [← htv_eq, hres_cd q.2.1 q.2.2, SignedMeasure.totalVariation_zero]
    simp
  refine ⟨S, hS_fin, ?_⟩
  ext E hEm
  have htv_E : ν.totalVariation (E ∩ U_sub) = 0 := measure_mono_null inter_subset_right hν_tv
  rw [SignedMeasure.totalVariation, add_apply] at htv_E
  obtain ⟨hp0, hn0⟩ := add_eq_zero.mp htv_E
  have hν0 : ν (E ∩ U_sub) = 0 := by
    rw [ν.apply_eq_posPart_real_sub_negPart_real (hEm.inter hU_meas),
      measureReal_def, measureReal_def, hp0, hn0, ENNReal.toReal_zero, sub_self]
  rw [VectorMeasure.restrict_apply _ hU_meas hEm, VectorMeasure.restrict_apply _ hU_meas hEm]
  rw [sub_apply] at hν0
  linarith

private lemma restrictSignedMeasureIoo_bvCantorPart_sub {a b c d : ℝ}
    (hsub : Ioo c d ⊆ Ioo a b) {w : ℝ → ℝ} (hw : MemBV volume (iooOpens a b) w) :
    restrictSignedMeasureIoo a b c d (bvCantorPart a b w) = bvCantorPart c d w ∧
      (bvCantorPart a b w).totalVariation (((↑) : Ioo a b → ℝ) ⁻¹' Ioo c d) =
        (bvCantorPart c d w).totalVariation univ := by
  have hinc_eq (s : Set (Ioo c d)) :
      ((↑) : Ioo a b → ℝ) ⁻¹' (((↑) : Ioo c d → ℝ) '' s) = Set.inclusion hsub '' s := by
    ext x
    constructor
    · rintro ⟨y, hy, he⟩; exact ⟨y, hy, Subtype.ext he⟩
    · rintro ⟨y, hy, hyx⟩; exact ⟨y, hy, congrArg Subtype.val hyx⟩
  have hι : MeasurableEmbedding (Set.inclusion hsub) := by
    refine ⟨Set.inclusion_injective hsub, measurable_inclusion hsub, fun s hs ↦ ?_⟩
    rw [← hinc_eq s]
    exact ((measurableEmbedding_coe_Ioo c d).measurableSet_image.mpr hs).preimage
      measurable_subtype_coe
  have htv_apply (μ : SignedMeasure (Ioo a b)) {E : Set (Ioo c d)} (hE : MeasurableSet E) :
      (restrictSignedMeasureIoo a b c d μ).totalVariation E =
        μ.totalVariation (Set.inclusion hsub '' E) := by
    rw [SignedMeasure.totalVariation_eq_variation, SignedMeasure.totalVariation_eq_variation,
      restrictSignedMeasureIoo_def, variation_comapSignedMeasureIoo,
      variation_mapSignedMeasureIoo, (measurableEmbedding_coe_Ioo c d).comap_apply,
      Measure.map_apply measurable_subtype_coe
        ((measurableEmbedding_coe_Ioo c d).measurableSet_image.mpr hE), hinc_eq E]
  have hsum : restrictSignedMeasureIoo a b c d (bvJumpPart a b w) +
      restrictSignedMeasureIoo a b c d (bvCantorPart a b w) = bvSingularPart c d w := by
    rw [← restrictSignedMeasureIoo_add, ← bvSingularPart_eq_jump_add_cantor,
      (restrictSignedMeasureIoo_bvSingularPart hsub hw).1]
  have hatom :
      IsPurelyAtomicSignedMeasure (restrictSignedMeasureIoo a b c d (bvJumpPart a b w)) := by
    obtain ⟨S, hS_cnt, hS_tv⟩ :=
      SignedMeasure.isPurelyAtomicSignedMeasure_atomicPart (derivSignedMeasure a b w)
    rw [← bvJumpPart_def] at hS_tv
    refine ⟨Set.inclusion hsub ⁻¹' S, hS_cnt.preimage hι.injective, ?_⟩
    rw [htv_apply _ (hS_cnt.measurableSet.preimage hι.measurable).compl]
    exact measure_mono_null (fun x ⟨_, hy, hyx⟩ ↦ hyx ▸ hy) hS_tv
  have hdiff :
      IsDiffuseSignedMeasure (restrictSignedMeasureIoo a b c d (bvCantorPart a b w)) := fun x ↦ by
    rw [restrictSignedMeasureIoo_apply a b c d _ (measurableSet_singleton x), image_singleton,
      show ((↑) : Ioo a b → ℝ) ⁻¹' {x.1} = {⟨x.1, hsub x.2⟩} by ext z; simp [Subtype.ext_iff],
      bvCantorPart_def, SignedMeasure.singularContinuousPart_def]
    exact SignedMeasure.isDiffuseSignedMeasure_diffusePart _ _
  have hcantor : restrictSignedMeasureIoo a b c d (bvCantorPart a b w) = bvCantorPart c d w := by
    have heq := (SignedMeasure.eq_atomicPart_and_diffusePart hsum hatom hdiff).2
    rwa [bvCantorPart_def, SignedMeasure.singularContinuousPart_def, ← bvSingularPart_def]
  refine ⟨hcantor, ?_⟩
  rw [← hcantor, htv_apply _ MeasurableSet.univ, image_univ,
    show range (Set.inclusion hsub) = ((↑) : Ioo a b → ℝ) ⁻¹' Ioo c d by ext x; simp]

private lemma limitEnergyKInftyCoreENNReal_le_partition_sum {a b c₀ : ℝ} (hab : a < b)
    (hc₀ : 0 ≤ c₀) {u : L0ERealIoo a b} (rep₀ : BVInftyRep a b u)
    {γ' : SignedMeasure (Ioo a b)} {g' : ℝ → ℝ}
    (hg' : IntegrableOn g' (Ioo a b) volume)
    (hγ' : γ' = bvSingularPart a b rep₀.w + lebesgueDensityMeasure a b g') :
    let P₀ := rep₀.part
    let good₀ := Finset.univ.filter fun i : Fin P₀.m ↦ rep₀.α i = 0
    limitEnergyKInftyCoreENNReal a b c₀ u γ' ≤
      ENNReal.ofReal (2 * c₀ * ((P₀.m : ℝ) - 1)) +
        ∑ i ∈ good₀,
          ((∫⁻ x in P₀.subinterval i,
              ENNReal.ofReal ((bvACDeriv a b rep₀.w x - g' x) ^ 2)) +
            ENNReal.ofReal c₀ * (∫⁻ x in P₀.subinterval i, ENNReal.ofReal |g' x|) +
            2 * (∑' x : {x : ℝ // x ∈ approxJumpSet a b rep₀.w ∧ x ∈ P₀.subinterval i},
              ENNReal.ofReal (cohesiveF c₀ (|approxJump rep₀.w x.1| / 2))) +
            ENNReal.ofReal c₀ *
              (bvCantorPart a b rep₀.w).totalVariation
                (((↑) : Ioo a b → ℝ) ⁻¹' P₀.subinterval i)) := by
  classical
  let P₀ := rep₀.part
  let F := finiteLocus a b u
  let w := finitePartFun a b u
  let good₀ := Finset.univ.filter fun i : Fin P₀.m ↦ rep₀.α i = 0
  let U₀ : Set ℝ := ⋃ i ∈ good₀, P₀.subinterval i
  have hF_sdiff : F \ P₀.interiorPts = U₀ := by
    ext x; constructor
    · rintro ⟨hxF, hx_nint⟩
      have hx_un : x ∈ ⋃ i : Fin P₀.m, P₀.subinterval i :=
        P₀.sdiff_interiorPts_eq_iUnion ▸ ⟨finiteLocus_subset_Ioo hxF, hx_nint⟩
      obtain ⟨i, hxi⟩ := mem_iUnion.mp hx_un
      have hα0 : rep₀.α i = 0 := by_contra fun hne ↦
        Set.disjoint_iff.mp ((rep₀.subinterval_finiteLocus_dichotomy i).2 hne) ⟨hxi, hxF⟩
      exact mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hα0⟩) hxi
    · intro hxu
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hxu
      exact ⟨(rep₀.subinterval_finiteLocus_dichotomy i).1 (Finset.mem_filter.mp hi).2 hxi,
        (P₀.sdiff_interiorPts_eq_iUnion.symm.subset (mem_iUnion.mpr ⟨i, hxi⟩)).2⟩
  have hU₀_sub_F : U₀ ⊆ F := hF_sdiff ▸ sdiff_subset
  have hF_ae_U₀ : F =ᵐ[volume] U₀ := eventuallyEqSet_iff.mpr <| measure_mono_null
    (fun x hx ↦ by_contra fun hxP ↦ hx ⟨fun hxF ↦ hF_sdiff ▸ ⟨hxF, hxP⟩, fun hU ↦ hU₀_sub_F hU⟩)
    P₀.volume_interiorPts
  have hdisj : (good₀ : Set (Fin P₀.m)).PairwiseDisjoint P₀.subinterval :=
    fun _ _ _ _ hne ↦ P₀.pairwise_disjoint_subinterval hne
  have hg'_ae : measureACDensity a b γ' =ᵐ[volume.restrict F] g' :=
    ae_restrict_of_ae_restrict_of_subset finiteLocus_subset_Ioo
      (hγ' ▸ (bvSingularPart_add_lebesgueDensityMeasure_props rep₀.w hg').2.1)
  have hw'_ae : bvACDeriv a b w =ᵐ[volume.restrict F] bvACDeriv a b rep₀.w :=
    rep₀.bvSingularPart_and_bvACDeriv_on_finiteLocus.2.2
  have hterm1 : (∫⁻ x in F, ENNReal.ofReal ((bvACDeriv a b w x - measureACDensity a b γ' x) ^ 2)) =
      ∑ i ∈ good₀, ∫⁻ x in P₀.subinterval i,
        ENNReal.ofReal ((bvACDeriv a b rep₀.w x - g' x) ^ 2) := by
    have hcongr : (∫⁻ x in F,
          ENNReal.ofReal ((bvACDeriv a b w x - measureACDensity a b γ' x) ^ 2)) =
        ∫⁻ x in F, ENNReal.ofReal ((bvACDeriv a b rep₀.w x - g' x) ^ 2) :=
      lintegral_congr_ae ((hw'_ae.and hg'_ae).mono fun x ⟨h1, h2⟩ ↦ by dsimp only; rw [h1, h2])
    rw [hcongr, Measure.restrict_congr_set hF_ae_U₀,
      lintegral_biUnion_finset hdisj fun _ _ ↦ measurableSet_Ioo]
  have hterm2 : ENNReal.ofReal c₀ * (∫⁻ x in F, ENNReal.ofReal |measureACDensity a b γ' x|) =
      ∑ i ∈ good₀, ENNReal.ofReal c₀ * ∫⁻ x in P₀.subinterval i, ENNReal.ofReal |g' x| := by
    have hcongr : (∫⁻ x in F, ENNReal.ofReal |measureACDensity a b γ' x|) =
        ∫⁻ x in F, ENNReal.ofReal |g' x| :=
      lintegral_congr_ae (hg'_ae.mono fun x hx ↦ by dsimp only; rw [hx])
    rw [hcongr, Measure.restrict_congr_set hF_ae_U₀,
      lintegral_biUnion_finset hdisj fun _ _ ↦ measurableSet_Ioo, Finset.mul_sum]
  have hterm4 : ENNReal.ofReal c₀ * (bvCantorPart a b w).totalVariation
        (((↑) : Ioo a b → ℝ) ⁻¹' F) =
      ∑ i ∈ good₀, ENNReal.ofReal c₀ *
        (bvCantorPart a b rep₀.w).totalVariation (((↑) : Ioo a b → ℝ) ⁻¹' P₀.subinterval i) := by
    have : NullSingletonClass (bvCantorPart a b w).totalVariation := by
      rw [← isDiffuseSignedMeasure_iff_nullSingletonClass_totalVariation, bvCantorPart_def,
        SignedMeasure.singularContinuousPart_def]
      exact SignedMeasure.isDiffuseSignedMeasure_diffusePart _
    have hP_null : (bvCantorPart a b w).totalVariation
        (((↑) : Ioo a b → ℝ) ⁻¹' (F ∩ P₀.interiorPts)) = 0 :=
      ((P₀.finite_interiorPts.subset inter_subset_right).countable.preimage
        Subtype.val_injective).measure_zero _
    have hsplit_F : ((↑) : Ioo a b → ℝ) ⁻¹' F =
        (((↑) : Ioo a b → ℝ) ⁻¹' U₀) ∪ (((↑) : Ioo a b → ℝ) ⁻¹' (F ∩ P₀.interiorPts)) := by
      ext x
      simp only [mem_preimage, mem_union, mem_inter_iff, ← hF_sdiff, Set.mem_sdiff]
      exact ⟨fun hxF ↦ by by_cases hxP : x.1 ∈ P₀.interiorPts
          <;> [exact Or.inr ⟨hxF, hxP⟩; exact Or.inl ⟨hxF, hxP⟩],
        fun h ↦ h.elim And.left And.left⟩
    have hd_pre : Disjoint (((↑) : Ioo a b → ℝ) ⁻¹' U₀)
        (((↑) : Ioo a b → ℝ) ⁻¹' (F ∩ P₀.interiorPts)) := by
      rw [← hF_sdiff]
      exact (disjoint_sdiff_left.mono_right inter_subset_right).preimage _
    have hmeas_rem : MeasurableSet (((↑) : Ioo a b → ℝ) ⁻¹' (F ∩ P₀.interiorPts)) :=
      (isOpen_finiteLocus.measurableSet.inter P₀.finite_interiorPts.measurableSet).preimage
        measurable_subtype_coe
    have hdisj_pre : (good₀ : Set (Fin P₀.m)).PairwiseDisjoint
        (fun i ↦ ((↑) : Ioo a b → ℝ) ⁻¹' P₀.subinterval i) :=
      fun _ hi _ hj hne ↦ (hdisj hi hj hne).preimage ((↑) : Ioo a b → ℝ)
    rw [hsplit_F, measure_union hd_pre hmeas_rem, hP_null, add_zero,
      show ((↑) : Ioo a b → ℝ) ⁻¹' U₀ =
          ⋃ i ∈ good₀, (((↑) : Ioo a b → ℝ) ⁻¹' P₀.subinterval i) by
        dsimp [U₀]; rw [preimage_iUnion₂],
      measure_biUnion_finset hdisj_pre
        (fun _ _ ↦ measurableSet_Ioo.preimage measurable_subtype_coe), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    congr 1
    have hsub_ab := (P₀.subinterval_props i).2
    have hae_i : w =ᵐ[volume.restrict (P₀.subinterval i)] rep₀.w :=
      ae_restrict_of_ae_restrict_of_subset
        ((rep₀.subinterval_finiteLocus_dichotomy i).1 (Finset.mem_filter.mp hi).2)
        rep₀.finitePartFun_ae_eq_on_finiteLocus
    rw [P₀.subinterval_def,
      (restrictSignedMeasureIoo_bvCantorPart_sub hsub_ab rep₀.memBV_finitePartFun).2,
      bvCantorPart_congr_ae hae_i,
      ← (restrictSignedMeasureIoo_bvCantorPart_sub hsub_ab rep₀.memBV_w).2]
  have hterm3 : 2 * (∑' x : extJumpSet a b u, cohesiveFExt c₀ (extJumpAbs a b u x.1 / 2)) ≤
      ENNReal.ofReal (2 * c₀ * ((P₀.m : ℝ) - 1)) +
        ∑ i ∈ good₀, 2 * (∑' x : {x : ℝ // x ∈ approxJumpSet a b rep₀.w ∧ x ∈ P₀.subinterval i},
          ENNReal.ofReal (cohesiveF c₀ (|approxJump rep₀.w x.1| / 2))) := by
    let fJ : ℝ → ℝ≥0∞ := fun x ↦ cohesiveFExt c₀ (extJumpAbs a b u x / 2)
    let S_int : Finset ℝ := P₀.finite_interiorPts.toFinset
    have hS_card : (S_int.card : ℝ) = (P₀.m : ℝ) - 1 := by
      rw [show S_int.card = P₀.m - 1 by
        rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, P₀.ncard_interiorPts_eq hab],
        Nat.cast_sub (P₀.one_le_m hab), Nat.cast_one]
    have hpt_le (x : ℝ) : (extJumpSet a b u).indicator fJ x ≤
        (P₀.interiorPts).indicator (fun _ ↦ ENNReal.ofReal c₀) x +
          ∑ i ∈ good₀, (approxJumpSet a b rep₀.w ∩ P₀.subinterval i).indicator
            (fun y ↦ ENNReal.ofReal (cohesiveF c₀ (|approxJump rep₀.w y| / 2))) x := by
      by_cases hxJ : x ∈ extJumpSet a b u
      · rw [indicator_of_mem hxJ]
        by_cases hxP : x ∈ P₀.interiorPts
        · rw [indicator_of_mem hxP]
          exact (cohesiveFExt_le_ofReal c₀ _).trans le_self_add
        · have hxU₀ : x ∈ U₀ := by
            rw [← hF_sdiff]
            exact ⟨(rep₀.extJumpSet_subset hab hxJ).resolve_left hxP, hxP⟩
          obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hxU₀
          have hj_props := (rep₀.subinterval_extLim_and_jump hab i).1
            (Finset.mem_filter.mp hi).2 x hxi
          have hx_app : x ∈ approxJumpSet a b rep₀.w ∩ P₀.subinterval i :=
            ⟨hj_props.2.2.1.mp hxJ, hxi⟩
          have hfJ_eq : fJ x = ENNReal.ofReal (cohesiveF c₀ (|approxJump rep₀.w x| / 2)) := by
            dsimp only [fJ]
            rw [hj_props.2.2.2, ← ENNReal.ofReal_ofNat (n := 2),
              ← ENNReal.ofReal_div_of_pos zero_lt_two, cohesiveFExt_ofReal hc₀]
          rw [hfJ_eq, indicator_of_notMem hxP, zero_add]
          let gJ : ℝ → ℝ≥0∞ :=
            fun y ↦ ENNReal.ofReal (cohesiveF c₀ (|approxJump rep₀.w y| / 2))
          refine (le_of_eq (indicator_of_mem hx_app gJ).symm).trans ?_
          exact Finset.single_le_sum
            (f := fun j ↦ (approxJumpSet a b rep₀.w ∩ P₀.subinterval j).indicator gJ x)
            (fun _ _ ↦ bot_le) hi
      · rw [indicator_of_notMem hxJ]; exact bot_le
    have htsum_le : (∑' x : extJumpSet a b u, fJ x.1) ≤
        (∑' x : ℝ, (P₀.interiorPts).indicator (fun _ ↦ ENNReal.ofReal c₀) x) +
          ∑ i ∈ good₀, ∑' x : {x : ℝ // x ∈ approxJumpSet a b rep₀.w ∧ x ∈ P₀.subinterval i},
            ENNReal.ofReal (cohesiveF c₀ (|approxJump rep₀.w x.1| / 2)) := by
      rw [tsum_subtype (extJumpSet a b u) fJ]
      refine (Summable.tsum_le_tsum hpt_le CompleteLattice.summable
        CompleteLattice.summable).trans ?_
      rw [Summable.tsum_add CompleteLattice.summable CompleteLattice.summable,
        Summable.tsum_finsetSum (fun _ _ ↦ CompleteLattice.summable)]
      gcongr with i hi
      rw [← tsum_subtype (approxJumpSet a b rep₀.w ∩ P₀.subinterval i)
        (fun y ↦ ENNReal.ofReal (cohesiveF c₀ (|approxJump rep₀.w y| / 2)))]
      rfl
    have hint_sum : 2 * (∑' x : ℝ, (P₀.interiorPts).indicator (fun _ ↦ ENNReal.ofReal c₀) x) =
        ENNReal.ofReal (2 * c₀ * ((P₀.m : ℝ) - 1)) := by
      rw [← tsum_subtype P₀.interiorPts (fun _ ↦ ENNReal.ofReal c₀)]
      let e_int : P₀.interiorPts ≃ {x : ℝ // x ∈ S_int} :=
        ⟨fun x ↦ ⟨x.1, P₀.finite_interiorPts.mem_toFinset.mpr x.2⟩,
          fun x ↦ ⟨x.1, P₀.finite_interiorPts.mem_toFinset.mp x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
      rw [← e_int.symm.tsum_eq (fun _ : P₀.interiorPts ↦ ENNReal.ofReal c₀),
        tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
        show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul zero_le_two, hS_card]
      congr 1; ring
    calc 2 * (∑' x : extJumpSet a b u, fJ x.1)
        ≤ 2 * ((∑' x : ℝ, (P₀.interiorPts).indicator (fun _ ↦ ENNReal.ofReal c₀) x) +
            ∑ i ∈ good₀, ∑' x : {x : ℝ // x ∈ approxJumpSet a b rep₀.w ∧ x ∈ P₀.subinterval i},
              ENNReal.ofReal (cohesiveF c₀ (|approxJump rep₀.w x.1| / 2))) :=
          mul_le_mul_of_nonneg_left htsum_le bot_le
      _ = ENNReal.ofReal (2 * c₀ * ((P₀.m : ℝ) - 1)) +
            ∑ i ∈ good₀, 2 * ∑' x : {x : ℝ // x ∈ approxJumpSet a b rep₀.w ∧ x ∈ P₀.subinterval i},
              ENNReal.ofReal (cohesiveF c₀ (|approxJump rep₀.w x.1| / 2)) := by
          rw [mul_add, hint_sum, Finset.mul_sum]
  rw [limitEnergyKInftyCoreENNReal_def, show finiteLocus a b u = F from rfl,
    show finitePartFun a b u = w from rfl, hterm1, hterm2, hterm4]
  calc (∑ i ∈ good₀, ∫⁻ x in P₀.subinterval i,
          ENNReal.ofReal ((bvACDeriv a b rep₀.w x - g' x) ^ 2)) +
        (∑ i ∈ good₀, ENNReal.ofReal c₀ * ∫⁻ x in P₀.subinterval i, ENNReal.ofReal |g' x|) +
        2 * (∑' x : extJumpSet a b u, cohesiveFExt c₀ (extJumpAbs a b u x.1 / 2)) +
        (∑ i ∈ good₀, ENNReal.ofReal c₀ *
          (bvCantorPart a b rep₀.w).totalVariation (((↑) : Ioo a b → ℝ) ⁻¹' P₀.subinterval i))
      ≤ (∑ i ∈ good₀, ∫⁻ x in P₀.subinterval i,
          ENNReal.ofReal ((bvACDeriv a b rep₀.w x - g' x) ^ 2)) +
        (∑ i ∈ good₀, ENNReal.ofReal c₀ * ∫⁻ x in P₀.subinterval i, ENNReal.ofReal |g' x|) +
        (ENNReal.ofReal (2 * c₀ * ((P₀.m : ℝ) - 1)) +
          ∑ i ∈ good₀, 2 * ∑' x : {x : ℝ // x ∈ approxJumpSet a b rep₀.w ∧ x ∈ P₀.subinterval i},
            ENNReal.ofReal (cohesiveF c₀ (|approxJump rep₀.w x.1| / 2))) +
        (∑ i ∈ good₀, ENNReal.ofReal c₀ *
          (bvCantorPart a b rep₀.w).totalVariation (((↑) : Ioo a b → ℝ) ⁻¹' P₀.subinterval i)) := by
        gcongr
    _ = ENNReal.ofReal (2 * c₀ * ((P₀.m : ℝ) - 1)) +
        ∑ i ∈ good₀,
          ((∫⁻ x in P₀.subinterval i,
              ENNReal.ofReal ((bvACDeriv a b rep₀.w x - g' x) ^ 2)) +
            ENNReal.ofReal c₀ * (∫⁻ x in P₀.subinterval i, ENNReal.ofReal |g' x|) +
            2 * (∑' x : {x : ℝ // x ∈ approxJumpSet a b rep₀.w ∧ x ∈ P₀.subinterval i},
              ENNReal.ofReal (cohesiveF c₀ (|approxJump rep₀.w x.1| / 2))) +
            ENNReal.ofReal c₀ *
              (bvCantorPart a b rep₀.w).totalVariation
                (((↑) : Ioo a b → ℝ) ⁻¹' P₀.subinterval i)) := by
        simp only [Finset.sum_add_distrib]; abel

private lemma tsum_inter_subtype_eq (S T : Set ℝ) (f : ℝ → ℝ≥0∞) :
    (∑' x : {x : ℝ // x ∈ S ∧ x ∈ T}, f x.1) = ∑' x : ℝ, (S ∩ T).indicator f x :=
  tsum_subtype (S ∩ T) f

private lemma iSup_setLIntegral_eq_iUnion {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {S : ℕ → Set α} (hS_meas : ∀ l, MeasurableSet (S l)) (hS_mono : Monotone S)
    {φ : α → ℝ≥0∞} (hφ : Measurable φ) :
    (⨆ l, ∫⁻ x in S l, φ x ∂μ) = ∫⁻ x in (⋃ l, S l), φ x ∂μ := by
  have hfn_meas (l : ℕ) : Measurable ((S l).indicator φ) := hφ.indicator (hS_meas l)
  have hfn_mono : Monotone (fun l x ↦ (S l).indicator φ x) := fun l₁ l₂ hle x ↦
    Set.indicator_le_indicator_of_subset (hS_mono hle) (fun _ ↦ bot_le) x
  have hpt : (fun a ↦ ⨆ l, (S l).indicator φ a) = (⋃ l, S l).indicator φ := by
    ext a
    by_cases ha : a ∈ ⋃ l, S l
    · rw [indicator_of_mem ha]
      obtain ⟨l₀, hl₀⟩ := mem_iUnion.mp ha
      exact le_antisymm
        (iSup_le fun l ↦ by by_cases h : a ∈ S l <;> simp [h])
        (le_iSup_of_le l₀ (by rw [indicator_of_mem hl₀]))
    · rw [indicator_of_notMem ha]
      have h0 (l : ℕ) : (S l).indicator φ a = 0 :=
        indicator_of_notMem (fun hl ↦ ha (mem_iUnion.mpr ⟨l, hl⟩)) φ
      simp_rw [h0]
      simp
  simp_rw [← lintegral_indicator (hS_meas _)]
  rw [← MeasureTheory.lintegral_iSup hfn_meas hfn_mono, hpt,
    lintegral_indicator (MeasurableSet.iUnion hS_meas)]

private lemma ennreal_iSup_add_of_mono {f g : ℕ → ℝ≥0∞} (hf : Monotone f) (hg : Monotone g) :
    (⨆ l, f l + g l) = (⨆ l, f l) + (⨆ l, g l) := by
  refine le_antisymm (iSup_le fun l ↦ add_le_add (le_iSup f l) (le_iSup g l)) ?_
  rw [ENNReal.iSup_add]
  refine iSup_le fun l₁ ↦ ?_
  rw [ENNReal.add_iSup]
  exact iSup_le fun l₂ ↦ le_iSup_of_le (max l₁ l₂)
    (add_le_add (hf (le_max_left l₁ l₂)) (hg (le_max_right l₁ l₂)))

private lemma ennreal_finset_sum_liminf_le {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ≥0∞) :
    ∑ i ∈ s, liminf (f i) atTop ≤ liminf (fun k ↦ ∑ i ∈ s, f i k) atTop := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    have hadd (g₁ g₂ : ℕ → ℝ≥0∞) :
        liminf g₁ atTop + liminf g₂ atTop ≤ liminf (fun n ↦ g₁ n + g₂ n) atTop := by
      rw [liminf_eq_iSup_iInf_of_nat, liminf_eq_iSup_iInf_of_nat, liminf_eq_iSup_iInf_of_nat,
        ENNReal.iSup_add]
      refine iSup_le fun m₁ ↦ ?_; rw [ENNReal.add_iSup]; refine iSup_le fun m₂ ↦ ?_
      exact ((add_le_add (le_iInf₂ fun k hk ↦ iInf₂_le k ((le_max_left m₁ m₂).trans hk))
        (le_iInf₂ fun k hk ↦ iInf₂_le k ((le_max_right m₁ m₂).trans hk))).trans
          (le_iInf₂ fun k hk ↦ add_le_add (iInf₂_le k hk) (iInf₂_le k hk))).trans
            (le_iSup (fun n ↦ ⨅ k ≥ n, (g₁ k + g₂ k)) (max m₁ m₂))
    exact (add_le_add le_rfl ih).trans (hadd _ _)

private lemma ennreal_iSup_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ≥0∞}
    (hmono : ∀ i ∈ s, Monotone (f i)) :
    (⨆ l, ∑ i ∈ s, f i l) = ∑ i ∈ s, ⨆ l, f i l := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    have hm_s : Monotone (fun l ↦ ∑ i ∈ s, f i l) := fun l₁ l₂ hle ↦
      Finset.sum_le_sum fun i hi ↦ hmono i (Finset.mem_insert_of_mem hi) hle
    rw [ennreal_iSup_add_of_mono (hmono a (Finset.mem_insert_self a s)) hm_s,
      ih (fun i hi ↦ hmono i (Finset.mem_insert_of_mem hi))]

private lemma absolutelyContinuousOnInterval_subinterval {v : ℝ → ℝ} {a b c d : ℝ}
    (hv : AbsolutelyContinuousOnInterval v a b) (ha : a ≤ c) (hcd : c ≤ d) (hd : d ≤ b) :
    AbsolutelyContinuousOnInterval v c d := by
  have hab : a ≤ b := ha.trans (hcd.trans hd)
  have hcb : c ≤ b := hcd.trans hd
  have h1 := ((absolutelyContinuousOnInterval_iff_and (c := c)
    (by rw [uIcc_of_le hab]; exact ⟨ha, hcb⟩)).mp hv).2
  exact ((absolutelyContinuousOnInterval_iff_and (c := d)
    (by rw [uIcc_of_le hcb]; exact ⟨hcd, hd⟩)).mp h1).1

private lemma approxJump_sub_eq {a b c d : ℝ} (hab : a < b) (hsub : Ioo c d ⊆ Ioo a b)
    {v₁ v₂ : ℝ → ℝ} (hv₁ : MemBV volume (iooOpens a b) v₁) (hv₂ : MemBV volume (iooOpens c d) v₂)
    (hae : v₁ =ᵐ[volume.restrict (Ioo c d)] v₂) :
    (∀ x ∈ Ioo c d, approxJump v₁ x = approxJump v₂ x) ∧
      approxJumpSet a b v₁ ∩ Ioo c d = approxJumpSet c d v₂ := by
  obtain ⟨uR, huR_bv, -, -, -, -, huR_ae, -, -⟩ := exists_rightContinuous_univ_bv_rep_Ioo hab hv₁
  have h1 := (hasApproxRightLim_and_hasApproxLeftLim_Ioo_of_memBV hv₁ huR_bv huR_ae).2.2
  have h2 := (hasApproxRightLim_and_hasApproxLeftLim_Ioo_of_memBV hv₂ huR_bv
    (Filter.EventuallyEq.trans
      (ae_restrict_of_ae_restrict_of_subset hsub huR_ae) hae)).2.2
  have hj : ∀ x ∈ Ioo c d, approxJump v₁ x = approxJump v₂ x :=
    fun x hx ↦ (h1 x (hsub hx)).trans (h2 x hx).symm
  refine ⟨hj, ?_⟩
  ext x; simp only [mem_inter_iff, mem_approxJumpSet_iff]
  exact ⟨fun ⟨⟨_, hn⟩, hx⟩ ↦ ⟨hx, hj x hx ▸ hn⟩,
    fun ⟨hx, hn⟩ ↦ ⟨⟨hsub hx, (hj x hx).symm ▸ hn⟩, hx⟩⟩

/-! ### 3. Corollary 5.7: Sequential `Γ`-liminf inequality for `K = ∞` -/

/-- Corollary 5.7 (`main.tex:1199–1213`): for `a < b` and `0 < c₀`, along any positive sequence
`ε_n → 0`, if `(u_n, γ_n) → (u, γ)` in `TendstoL0FlatLoc a b`, then
`limitEnergyKInftyRelaxed a b c₀ u γ ≤ liminf_{n → ∞} approxEnergyKInfty a b c₀ (ε n) (u_n) (γ_n)`.
-/
theorem limitEnergyKInftyRelaxed_le_liminf {a b c₀ : ℝ} (hab : a < b) (hc₀ : 0 < c₀)
    {ε : ℕ → ℝ} (hε_pos : ∀ n, 0 < ε n) (hε_lim : Tendsto ε atTop (𝓝 0))
    {uSeq : ℕ → L0ERealIoo a b} {γSeq : ℕ → SignedMeasure (Ioo a b)}
    {u : L0ERealIoo a b} {γ : SignedMeasure (Ioo a b)}
    (hconv : TendstoL0FlatLoc a b uSeq γSeq u γ) :
    limitEnergyKInftyRelaxed a b c₀ u γ ≤
      liminf (fun n ↦ approxEnergyKInfty a b c₀ (ε n) (uSeq n) (γSeq n)) atTop := by
  classical
  let fSeq : ℕ → EReal := fun n ↦ approxEnergyKInfty a b c₀ (ε n) (uSeq n) (γSeq n)
  have hf_nn (n : ℕ) : (0 : EReal) ≤ fSeq n := by
    dsimp only [fSeq]; rw [approxEnergyKInfty_def]; exact EReal.coe_ennreal_nonneg _
  by_cases hlt_top : liminf fSeq atTop < ⊤
  · obtain ⟨r₀, ψ, hr₀_nn, hr₀_eq, hψ_mono, hψ_bd, hψ_tend⟩ :=
      exists_subseq_tendsto_liminf_ereal_nonneg hf_nn hlt_top
    change limitEnergyKInftyRelaxed a b c₀ u γ ≤ liminf fSeq atTop
    rw [hr₀_eq]
    obtain ⟨φ, u', rep₀, γ', g', sShift, K_bd, hφ_mono, hK_bd_pos,
      ⟨hg'_int, hγ'_eq, hl2'_ab⟩, hadm', hu'_ae, -, hconv_sub, hloc', hrmk,
      hshift_props, hsub_bd_lq⟩ :=
      exists_subseq_compactness_kInfty_full hab hc₀
        (fun m ↦ hε_pos (ψ m)) (hε_lim.comp hψ_mono.tendsto_atTop)
        (uSeq ∘ ψ) (γSeq ∘ ψ) hψ_bd
    let τ : ℕ → ℕ := ψ ∘ φ
    have hτ_mono : StrictMono τ := hψ_mono.comp hφ_mono
    have hu'_eq : u' = u := by
      refine AEEqFun.ext ?_
      filter_upwards [hu'_ae, hconv.1] with x hx1 hx2
      exact tendsto_nhds_unique hx1 (hx2.comp hτ_mono.tendsto_atTop)
    rw [← hu'_eq]
    have hconv' : TendstoL0FlatLoc a b uSeq γSeq u' γ := hu'_eq.symm ▸ hconv
    have hconv_τ : TendstoL0FlatLoc a b (uSeq ∘ τ) (γSeq ∘ τ) u' γ :=
      ⟨hconv'.1.mono fun _ hx ↦ hx.comp hτ_mono.tendsto_atTop,
        let ⟨P_c, hP_c⟩ := hconv'.2
        ⟨P_c, fun A hAo hAc hAs ↦ (hP_c A hAo hAc hAs).comp hτ_mono.tendsto_atTop⟩⟩
    obtain ⟨S_eq, hS_fin, hγ_res_eq⟩ := restrict_eq_away_finite_of_tendstoL0FlatLoc hconv_τ hloc'
    have hadm_rel : IsLimitAdmissibleKInftyRelaxed a b u' γ := by
      obtain ⟨hbv_u, g₁, hg₁, hγ'_F, hl2₁⟩ := hadm'
      let F := finiteLocus a b u'
      let U_sub : Set (Ioo a b) := ((↑) : Ioo a b → ℝ) ⁻¹' (F \ S_eq)
      let F_sub : Set (Ioo a b) := ((↑) : Ioo a b → ℝ) ⁻¹' F
      have hU_meas : MeasurableSet U_sub :=
        (isOpen_finiteLocus.sdiff hS_fin.isClosed).measurableSet.preimage measurable_subtype_coe
      have hF_meas : MeasurableSet F_sub :=
        isOpen_finiteLocus.measurableSet.preimage measurable_subtype_coe
      have hUF : U_sub ⊆ F_sub := fun _ hx ↦ hx.1
      refine ⟨hbv_u, S_eq, g₁, hS_fin, hg₁, ?_, hl2₁⟩
      rw [hγ_res_eq]
      ext E hEm
      have h1 := congrArg (fun m : SignedMeasure (Ioo a b) ↦ m (E ∩ U_sub)) hγ'_F
      change (γ'.restrict F_sub) (E ∩ U_sub) =
        ((bvSingularPart a b (finitePartFun a b u') +
          lebesgueDensityMeasure a b (F.indicator g₁)).restrict F_sub) (E ∩ U_sub) at h1
      rw [VectorMeasure.restrict_apply _ hF_meas (hEm.inter hU_meas),
        VectorMeasure.restrict_apply _ hF_meas (hEm.inter hU_meas),
        inter_assoc, inter_eq_left.mpr hUF] at h1
      change (γ'.restrict U_sub) E =
        ((bvSingularPart a b (finitePartFun a b u') +
          lebesgueDensityMeasure a b (F.indicator g₁)).restrict U_sub) E
      rwa [VectorMeasure.restrict_apply _ hU_meas hEm, VectorMeasure.restrict_apply _ hU_meas hEm]
    have hrel_eq : limitEnergyKInftyRelaxed a b c₀ u' γ = limitEnergyKInfty a b c₀ u' γ' := by
      let F := finiteLocus a b u'
      let U := F \ S_eq
      have hU_open : IsOpen U := isOpen_finiteLocus.sdiff hS_fin.isClosed
      have hF_ae_U : F =ᵐ[volume] U := eventuallyEqSet_iff.mpr <| measure_mono_null
        (fun x hx ↦ by_contra fun hxS ↦ hx ⟨fun hxF ↦ ⟨hxF, hxS⟩, fun hxU ↦ hxU.1⟩)
        (hS_fin.countable.measure_zero volume)
      have hdens_eq : measureACDensity a b γ =ᵐ[volume.restrict F] measureACDensity a b γ' := by
        rw [Measure.restrict_congr_set hF_ae_U]
        let U_sub : Set (Ioo a b) := ((↑) : Ioo a b → ℝ) ⁻¹' U
        have hUm : MeasurableSet U_sub := hU_open.measurableSet.preimage measurable_subtype_coe
        have hae_σ (σ : SignedMeasure (Ioo a b)) :
            measureACDensity a b (σ.restrict U_sub) =ᵐ[volume.restrict (Ioo a b)]
              U.indicator (measureACDensity a b σ) := by
          have hσ : σ = σ.singularPart (lebesgueIoo a b) +
              lebesgueDensityMeasure a b (measureACDensity a b σ) := by
            have hac : lebesgueDensityMeasure a b (measureACDensity a b σ) =
                σ.acPart (lebesgueIoo a b) :=
              WithDensityᵥEq.congr_ae (Eventually.of_forall fun x ↦ dite_eq_left x.2)
            rw [hac, add_comm, SignedMeasure.acPart_add_singularPart]
          have hld : (lebesgueDensityMeasure a b (measureACDensity a b σ)).restrict U_sub =
              lebesgueDensityMeasure a b (U.indicator (measureACDensity a b σ)) := by
            have hf := integrableOn_measureACDensity a b σ
            ext E hE
            rw [VectorMeasure.restrict_apply _ hUm hE, lebesgueDensityMeasure_def,
              lebesgueDensityMeasure_def,
              withDensityᵥ_apply ((integrable_lebesgueIoo_iff_integrableOn a b _).mpr hf)
                (hE.inter hUm),
              withDensityᵥ_apply ((integrable_lebesgueIoo_iff_integrableOn a b _).mpr
                (hf.indicator hU_open.measurableSet)) hE, ← setIntegral_indicator hUm]
            refine setIntegral_congr_fun hE fun x _ ↦ ?_
            by_cases hx : x.1 ∈ U <;> simp [U_sub, hx]
          have hms : (σ.singularPart (lebesgueIoo a b)).restrict U_sub ⟂ᵥ
              (lebesgueIoo a b).toENNRealVectorMeasure := by
            have hm0 := SignedMeasure.mutuallySingular_singularPart σ (lebesgueIoo a b)
            rw [SignedMeasure.mutuallySingular_ennreal_iff,
              VectorMeasure.ennrealToMeasure_toENNRealVectorMeasure] at hm0 ⊢
            obtain ⟨A, hAm, hAtv, hAleb⟩ := hm0
            refine ⟨A, hAm, ?_, hAleb⟩
            rw [SignedMeasure.totalVariation_eq_variation, VectorMeasure.variation_restrict hUm,
              Measure.restrict_apply hAm, ← SignedMeasure.totalVariation_eq_variation]
            exact measure_mono_null inter_subset_left hAtv
          have hdec : σ.restrict U_sub =
              (σ.singularPart (lebesgueIoo a b)).restrict U_sub +
                lebesgueDensityMeasure a b (U.indicator (measureACDensity a b σ)) := by
            conv_lhs => rw [hσ, VectorMeasure.restrict_add, hld]
          have hp := (singular_add_lebesgueDensityMeasure_props hms
            ((integrableOn_measureACDensity a b σ).indicator hU_open.measurableSet)).2.1
          rwa [← hdec] at hp
        have h1 := hae_σ γ; have h2 := hae_σ γ'; rw [hγ_res_eq] at h1
        filter_upwards [ae_restrict_mem hU_open.measurableSet,
          ae_restrict_of_ae_restrict_of_subset (sdiff_subset.trans finiteLocus_subset_Ioo)
            (h1.symm.trans h2)] with x hxU hxeq
        rwa [indicator_of_mem hxU, indicator_of_mem hxU] at hxeq
      rw [limitEnergyKInftyRelaxed_of_admissible hadm_rel, limitEnergyKInfty_of_admissible hadm']
      congr 1
      rw [limitEnergyKInftyCoreENNReal_def, limitEnergyKInftyCoreENNReal_def]
      have hl1 : (∫⁻ x in F, ENNReal.ofReal
            ((bvACDeriv a b (finitePartFun a b u') x - measureACDensity a b γ x) ^ 2)) =
          ∫⁻ x in F, ENNReal.ofReal
            ((bvACDeriv a b (finitePartFun a b u') x - measureACDensity a b γ' x) ^ 2) :=
        lintegral_congr_ae (hdens_eq.mono fun x hx ↦ by dsimp only; rw [hx])
      have hl2 : (∫⁻ x in F, ENNReal.ofReal |measureACDensity a b γ x|) =
          ∫⁻ x in F, ENNReal.ofReal |measureACDensity a b γ' x| :=
        lintegral_congr_ae (hdens_eq.mono fun x hx ↦ by dsimp only; rw [hx])
      rw [show finiteLocus a b u' = F from rfl, hl1, hl2]
    have hr₀_coe : (ENNReal.ofReal r₀ : EReal) = r₀ := by
      rw [EReal.coe_ennreal_ofReal, max_eq_left hr₀_nn]
    rw [hrel_eq, limitEnergyKInfty_of_admissible hadm', ← hr₀_coe,
      EReal.coe_ennreal_le_coe_ennreal_iff]
    let P₀ := rep₀.part
    let good₀ := Finset.univ.filter fun i : Fin P₀.m ↦ rep₀.α i = 0
    have hcore_le := limitEnergyKInftyCoreENNReal_le_partition_sum hab hc₀.le rep₀ hg'_int hγ'_eq
    let δ_sub : Fin P₀.m → ℝ := fun i ↦ (P₀.pts i.succ - P₀.pts i.castSucc) / 6
    have hδ_pos (i : Fin P₀.m) : 0 < δ_sub i :=
      div_pos (sub_pos.mpr (P₀.subinterval_props i).1) (by norm_num)
    let r_il : Fin P₀.m → ℕ → ℝ := fun i l ↦ δ_sub i / ((l : ℝ) + 1)
    have hr_pos (i : Fin P₀.m) (l : ℕ) : 0 < r_il i l := div_pos (hδ_pos i) (by positivity)
    have hr_le (i : Fin P₀.m) (l : ℕ) : r_il i l ≤ δ_sub i :=
      div_le_self (hδ_pos i).le (by linarith [Nat.cast_nonneg (α := ℝ) l])
    let c_il : Fin P₀.m → ℕ → ℝ := fun i l ↦ P₀.pts i.castSucc + r_il i l
    let d_il : Fin P₀.m → ℕ → ℝ := fun i l ↦ P₀.pts i.succ - r_il i l
    let c'_il : Fin P₀.m → ℕ → ℝ := fun i l ↦ P₀.pts i.castSucc + 2 * r_il i l
    let d'_il : Fin P₀.m → ℕ → ℝ := fun i l ↦ P₀.pts i.succ - 2 * r_il i l
    let U_il : Fin P₀.m → ℕ → Set ℝ := fun i l ↦ Ioo (c'_il i l) (d'_il i l)
    have h6 (i : Fin P₀.m) : 6 * δ_sub i = P₀.pts i.succ - P₀.pts i.castSucc := by
      dsimp [δ_sub]; ring
    have hord_il (i : Fin P₀.m) (l : ℕ) :
        P₀.pts i.castSucc < c_il i l ∧ c_il i l < c'_il i l ∧
        c'_il i l < d'_il i l ∧ d'_il i l < d_il i l ∧ d_il i l < P₀.pts i.succ := by
      dsimp only [c_il, d_il, c'_il, d'_il]
      exact ⟨by linarith [hr_pos i l], by linarith [hr_pos i l],
        by linarith [hr_le i l, hδ_pos i, h6 i], by linarith [hr_pos i l],
        by linarith [hr_pos i l]⟩
    have hU_mono (i : Fin P₀.m) : Monotone (U_il i) := fun l₁ l₂ hle x hx ↦ by
      have hr_anti : r_il i l₂ ≤ r_il i l₁ :=
        div_le_div_of_nonneg_left (hδ_pos i).le (by positivity)
          (by exact_mod_cast Nat.add_le_add_right hle 1)
      exact ⟨by dsimp [c'_il] at hx ⊢; linarith [hx.1],
        by dsimp [d'_il] at hx ⊢; linarith [hx.2]⟩
    have hU_iUnion (i : Fin P₀.m) : (⋃ l : ℕ, U_il i l) = P₀.subinterval i := by
      ext x; simp only [mem_iUnion, U_il, P₀.subinterval_def, mem_Ioo]
      refine ⟨fun ⟨l, hx⟩ ↦ ⟨(hord_il i l).1.trans ((hord_il i l).2.1.trans hx.1),
          hx.2.trans ((hord_il i l).2.2.2.1.trans (hord_il i l).2.2.2.2)⟩,
        fun hx ↦ ?_⟩
      let η := min (x - P₀.pts i.castSucc) (P₀.pts i.succ - x)
      have hη : 0 < η := lt_min (sub_pos.mpr hx.1) (sub_pos.mpr hx.2)
      obtain ⟨l, hl⟩ := exists_nat_gt (2 * δ_sub i / η)
      have h2r_lt : 2 * r_il i l < η := by
        dsimp only [r_il]
        rw [show 2 * (δ_sub i / ((l : ℝ) + 1)) = (2 * δ_sub i) / ((l : ℝ) + 1) by ring,
          div_lt_iff₀ (by positivity)]
        have hl' := (div_lt_iff₀ hη).mp hl
        linarith
      have hmin_l : η ≤ x - P₀.pts i.castSucc := min_le_left _ _
      have hmin_r : η ≤ P₀.pts i.succ - x := min_le_right _ _
      exact ⟨l, by dsimp [c'_il]; linarith, by dsimp [d'_il]; linarith⟩
    let E_il : Fin P₀.m → ℕ → ℝ≥0∞ := fun i l ↦
      (∫⁻ x in U_il i l, ENNReal.ofReal ((bvACDeriv a b rep₀.w x - g' x) ^ 2)) +
        ENNReal.ofReal c₀ * (∫⁻ x in U_il i l, ENNReal.ofReal |g' x|) +
        2 * (∑' x : {x : ℝ // x ∈ approxJumpSet a b rep₀.w ∧ x ∈ U_il i l},
          ENNReal.ofReal (cohesiveF c₀ (|approxJump rep₀.w x.1| / 2))) +
        ENNReal.ofReal c₀ *
          (bvCantorPart a b rep₀.w).totalVariation (((↑) : Ioo a b → ℝ) ⁻¹' U_il i l)
    have hstep_l (l : ℕ) :
        ENNReal.ofReal (2 * c₀ * ((P₀.m : ℝ) - 1)) + ∑ i ∈ good₀, E_il i l ≤
          ENNReal.ofReal r₀ := by
      let A_l : Set ℝ := ⋃ i ∈ good₀, U_il i l
      have hA_open : IsOpen A_l := isOpen_biUnion fun _ _ ↦ isOpen_Ioo
      have hcl_sub : closure A_l ⊆ ⋃ i ∈ good₀, Icc (c'_il i l) (d'_il i l) :=
        closure_minimal (iUnion₂_mono fun _ _ ↦ Ioo_subset_Icc_self)
          (good₀.finite_toSet.isClosed_biUnion fun _ _ ↦ isClosed_Icc)
      have hsub_P (i : Fin P₀.m) : Icc (c_il i l) (d_il i l) ⊆ P₀.subinterval i := fun x hx ↦
        ⟨(hord_il i l).1.trans_le hx.1, hx.2.trans_lt (hord_il i l).2.2.2.2⟩
      have hsub'_P (i : Fin P₀.m) : Icc (c'_il i l) (d'_il i l) ⊆ P₀.subinterval i :=
        (Icc_subset_Icc (hord_il i l).2.1.le (hord_il i l).2.2.2.1.le).trans (hsub_P i)
      have hA_comp : IsCompact (closure A_l) :=
        IsCompact.of_isClosed_subset isCompact_Icc isClosed_closure <|
          hcl_sub.trans (iUnion₂_subset fun i _ ↦
            (hsub'_P i).trans ((P₀.subinterval_props i).2.trans Ioo_subset_Icc_self))
      have hA_sdiff : closure A_l ⊆ Ioo a b \ P₀.interiorPts :=
        hcl_sub.trans (iUnion₂_subset fun i _ x hx ↦
          P₀.sdiff_interiorPts_eq_iUnion.symm.subset (mem_iUnion.mpr ⟨i, hsub'_P i hx⟩))
      have hrmk_l := hrmk A_l hA_open hA_comp hA_sdiff
      have hadm_τ (k : ℕ) : IsApproxAdmissibleKInfty a b (uSeq (τ k)) (γSeq (τ k)) :=
        by_contra fun hnot ↦ not_le_of_gt (EReal.coe_lt_top (r₀ + 1))
          (approxEnergyKInfty_of_not_admissible hnot ▸ hψ_bd (φ k))
      let u₀_τ : ℕ → L1Ioo a b := fun k ↦ (hadm_τ k).choose
      have hdite_adm (k : ℕ) (S : Set ℝ) :
          approxEnergyOnKInftyENNReal a b c₀ (ε (τ k)) (uSeq (τ k)) (γSeq (τ k)) S =
            (∫⁻ x in S ∩ Ioo a b,
                ENNReal.ofReal ((bvACDeriv a b (u₀_τ k) x -
                  measureACDensity a b (γSeq (τ k)) x) ^ 2)) +
              ENNReal.ofReal (ε (τ k))⁻¹ * ∫⁻ x in S ∩ Ioo a b,
                ENNReal.ofReal (cohesiveF c₀ (ε (τ k) *
                  nonlocalAvg a b (ε (τ k)) (measureACDensity a b (γSeq (τ k))) x)) := by
        change (if h : IsApproxAdmissibleKInfty a b (uSeq (τ k)) (γSeq (τ k)) then _ else ⊤) = _
        rw [dite_eq_left (hadm_τ k)]
      have hu₀_eq (k : ℕ) : uSeq (τ k) = L1Ioo.toL0EReal (u₀_τ k) := (hadm_τ k).choose_spec.1
      have hw_τ (k : ℕ) : MemW11Ioo a b (u₀_τ k) := (hadm_τ k).choose_spec.2.1
      have hg_τ_props (k : ℕ) :
          γSeq (τ k) = lebesgueDensityMeasure a b (measureACDensity a b (γSeq (τ k))) ∧
            MemLp (fun x ↦ bvACDeriv a b (u₀_τ k) x - measureACDensity a b (γSeq (τ k)) x) 2
              (volume.restrict (Ioo a b)) := by
        obtain ⟨g_r, hg_r, hγ_r, hl2_r⟩ := (hadm_τ k).choose_spec.2.2
        have hae_g : measureACDensity a b (γSeq (τ k)) =ᵐ[volume.restrict (Ioo a b)] g_r := by
          have hp := (singular_add_lebesgueDensityMeasure_props
            VectorMeasure.MutuallySingular.zero_left hg_r).2.1
          rwa [zero_add, ← hγ_r] at hp
        exact ⟨hγ_r.trans (lebesgueDensityMeasure_congr_ae hae_g.symm),
          hl2_r.ae_eq (hae_g.symm.mono fun _ hx ↦ by dsimp only; rw [hx])⟩
      have hsub_i (i : Fin P₀.m) (hi : i ∈ good₀) :
          E_il i l ≤ liminf (fun k ↦
            approxEnergyOnKInftyENNReal a b c₀ (ε (τ k)) (uSeq (τ k)) (γSeq (τ k))
              (U_il i l)) atTop := by
        have hα0 : rep₀.α i = 0 := (Finset.mem_filter.mp hi).2
        let c := c_il i l; let d := d_il i l; let U := U_il i l
        have hcd : c < d :=
          (hord_il i l).2.1.trans ((hord_il i l).2.2.1.trans (hord_il i l).2.2.2.1)
        have hcd_ab : Ioo c d ⊆ Ioo a b :=
          Ioo_subset_Icc_self.trans ((hsub_P i).trans (P₀.subinterval_props i).2)
        have hU_cd : U ⊆ Ioo c d :=
          Ioo_subset_Ioo (hord_il i l).2.1.le (hord_il i l).2.2.2.1.le
        have hw_cd : MemBV volume (iooOpens c d) rep₀.w :=
          (restrictSignedMeasureIoo_bvDeriv hcd_ab rep₀.memBV_w).1
        let wSub : L1Ioo c d := (memLp_one_iff_integrable.mpr hw_cd.integrableOn).toLp rep₀.w
        have hwSub_ae : (wSub : ℝ → ℝ) =ᵐ[volume.restrict (Ioo c d)] rep₀.w :=
          (memLp_one_iff_integrable.mpr hw_cd.integrableOn).coeFn_toLp
        have hwSub_bv : MemBV volume (iooOpens c d) wSub :=
          (memBV_congr_ae hwSub_ae.symm).mp hw_cd
        let K_top : ℝ :=
          max K_bd ((eLpNorm rep₀.w ⊤ (volume.restrict (Ioo c d))).toReal + 1)
        have hK_top_pos : 0 < K_top := lt_of_lt_of_le hK_bd_pos (le_max_left _ _)
        have hwSub_K : MemLinftyLe c d K_top wSub := by
          have htop := (memLp_top_Ioo_of_memBV hw_cd).1
          have hle_top : eLpNorm rep₀.w ⊤ (volume.restrict (Ioo c d)) ≤
              ENNReal.ofReal K_top := by
            rw [← ENNReal.ofReal_toReal htop.eLpNorm_lt_top.ne]
            exact ENNReal.ofReal_le_ofReal ((lt_add_one _).le.trans (le_max_right _ _))
          exact ((memLinftyLe_iff_eLpNorm_top_le hK_top_pos.le htop.aestronglyMeasurable).mpr
            hle_top).congr_ae hwSub_ae.symm
        let γSub : SignedMeasure (Ioo c d) := restrictSignedMeasureIoo a b c d γ'
        have hγSub_eq : γSub = bvSingularPart c d wSub + lebesgueDensityMeasure c d g' := by
          dsimp only [γSub]
          rw [hγ'_eq, restrictSignedMeasureIoo_add,
            (restrictSignedMeasureIoo_bvSingularPart hcd_ab rep₀.memBV_w).1,
            restrictSignedMeasureIoo_lebesgueDensityMeasure hcd_ab hg'_int,
            bvSingularPart_congr_ae hwSub_ae.symm]
        have hac_sub : bvACDeriv a b rep₀.w =ᵐ[volume.restrict (Ioo c d)] bvACDeriv c d wSub :=
          (bvACDeriv_restrict_Ioo_ae_eq hcd_ab rep₀.memBV_w).trans
            (Eventually.of_forall fun x ↦ congrFun (bvACDeriv_congr_ae hwSub_ae.symm) x)
        have hl2_sub : MemLp (fun x ↦ bvACDeriv c d wSub x - g' x) 2
            (volume.restrict (Ioo c d)) :=
          (hl2'_ab.mono_measure (Measure.restrict_mono hcd_ab le_rfl)).ae_eq
            (hac_sub.mono fun _ hx ↦ by dsimp only; rw [hx])
        obtain ⟨hev_bd_i, hul1_i⟩ := hsub_bd_lq i c d hcd (hsub_P i)
        have hev_ε_i : ∀ᶠ k in atTop, ε (τ k) < r_il i l :=
          (hε_lim.comp hτ_mono.tendsto_atTop).eventually (gt_mem_nhds (hr_pos i l))
        obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (hev_bd_i.and hev_ε_i)
        have hu₀_cd (k : ℕ) : IntegrableOn (u₀_τ k) (Ioo c d) volume :=
          (L1.integrable_coeFn (u₀_τ k)).mono_measure (Measure.restrict_mono hcd_ab le_rfl)
        let uRawSub (k : ℕ) : L1Ioo c d := (memLp_one_iff_integrable.mpr (hu₀_cd k)).toLp (u₀_τ k)
        have huRaw_ae (k : ℕ) : (uRawSub k : ℝ → ℝ) =ᵐ[volume.restrict (Ioo c d)] u₀_τ k :=
          (memLp_one_iff_integrable.mpr (hu₀_cd k)).coeFn_toLp
        have huRaw_fp_ae (k : ℕ) :
            (uRawSub k : ℝ → ℝ) =ᵐ[volume.restrict (Ioo c d)]
              finitePartFun a b (uSeq (τ k)) := by
          have hFk : finiteLocus a b (uSeq (τ k)) = Ioo a b :=
            hu₀_eq k ▸ finiteLocus_toL0EReal _
          filter_upwards [ae_restrict_mem measurableSet_Ioo, huRaw_ae k,
            ae_restrict_of_ae_restrict_of_subset hcd_ab (L1Ioo.coeFn_toL0EReal (u₀_τ k))]
            with x hx h1 h2
          have hxF : x ∈ finiteLocus a b (uSeq (τ k)) := hFk ▸ hcd_ab hx
          have h2' : (L1Ioo.toL0EReal (u₀_τ k) : ℝ → EReal) x =
              ((u₀_τ k : ℝ → ℝ) x : EReal) := h2
          rw [h1, finitePartFun_of_mem hxF, hu₀_eq k, h2', EReal.toReal_coe]
        let uMod : ℕ → L1Ioo c d := fun k ↦ if K₀ ≤ k then uRawSub k else wSub
        let γMod : ℕ → SignedMeasure (Ioo c d) := fun k ↦
          if K₀ ≤ k then restrictSignedMeasureIoo a b c d (γSeq (τ k)) else γSub
        have huMod_l1 : Tendsto uMod atTop (𝓝 wSub) := by
          have hraw_tend : Tendsto uRawSub atTop (𝓝 wSub) := by
            rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
            refine (hul1_i 1 le_rfl ENNReal.one_ne_top).congr fun k ↦ eLpNorm_congr_ae ?_
            filter_upwards [huRaw_fp_ae k, hwSub_ae] with x hx1 hx2
            rw [Pi.sub_apply, hx1, hx2, (hshift_props i).1 hα0 (φ k), sub_zero]
            rfl
          exact hraw_tend.congr' (eventually_atTop.mpr ⟨K₀, fun k hk ↦ (ite_eq_left hk).symm⟩)
        have hγMod_flat : Tendsto (fun k ↦ FlatMeasureIoo.ofSignedMeasure (γMod k)) atTop
            (𝓝 (FlatMeasureIoo.ofSignedMeasure γSub)) := by
          have hcd_sdiff : Icc c d ⊆ Ioo a b \ P₀.interiorPts := fun x hx ↦
            P₀.sdiff_interiorPts_eq_iUnion.symm.subset (mem_iUnion.mpr ⟨i, hsub_P i hx⟩)
          exact (hconv_sub c d hcd hcd_sdiff).2.1.congr'
            (eventually_atTop.mpr ⟨K₀, fun k hk ↦ by dsimp only [γMod]; rw [ite_eq_left hk]; rfl⟩)
        have hconv_mod : TendstoL1Flat c d uMod γMod wSub γSub := ⟨huMod_l1, hγMod_flat⟩
        have heq_on_U (k : ℕ) (hk : K₀ ≤ k) :
            approxEnergyOnENNReal c d c₀ K_top (ε (τ k)) (uMod k) (γMod k) U =
              approxEnergyOnKInftyENNReal a b c₀ (ε (τ k)) (uSeq (τ k)) (γSeq (τ k)) U := by
          obtain ⟨hbd_k, hε_lt_r⟩ := hK₀ k hk
          dsimp only [uMod, γMod]
          rw [ite_eq_left hk, ite_eq_left hk]
          obtain ⟨v_ac, hv_ac, hv_int, hv_ae⟩ :=
            (memW11Ioo_iff_exists_absolutelyContinuous hab).mp (hw_τ k)
          have hc_in_ab : c ∈ Ioo a b :=
            (P₀.subinterval_props i).2 (hsub_P i ⟨le_rfl, hcd.le⟩)
          have hd_in_ab : d ∈ Ioo a b :=
            (P₀.subinterval_props i).2 (hsub_P i ⟨hcd.le, le_rfl⟩)
          have hv_ac_cd : AbsolutelyContinuousOnInterval v_ac c d :=
            absolutelyContinuousOnInterval_subinterval hv_ac hc_in_ab.1.le hcd.le hd_in_ab.2.le
          have huRaw_w11 : MemW11Ioo c d (uRawSub k) :=
            (memW11Ioo_iff_exists_absolutelyContinuous hcd).mpr
              ⟨v_ac, hv_ac_cd, hv_int.mono_set hcd_ab,
                Filter.EventuallyEq.trans
                  (ae_restrict_of_ae_restrict_of_subset hcd_ab hv_ae) (huRaw_ae k).symm⟩
          have huRaw_K : MemLinftyLe c d K_top (uRawSub k) := by
            rw [memLinftyLe_iff] at hbd_k ⊢
            filter_upwards [hbd_k, huRaw_fp_ae k] with x hx_bd hfp
            rw [hfp]; rw [(hshift_props i).1 hα0 (φ k), sub_zero] at hx_bd
            exact hx_bd.trans (le_max_left _ _)
          let g_k := measureACDensity a b (γSeq (τ k))
          have hg_k_cd : IntegrableOn g_k (Ioo c d) volume :=
            (integrableOn_measureACDensity a b (γSeq (τ k))).mono_set hcd_ab
          have hγ_res_k : restrictSignedMeasureIoo a b c d (γSeq (τ k)) =
              lebesgueDensityMeasure c d g_k := by
            rw [(hg_τ_props k).1]
            exact restrictSignedMeasureIoo_lebesgueDensityMeasure hcd_ab
              (integrableOn_measureACDensity a b (γSeq (τ k)))
          have hac_u_k : bvACDeriv a b (u₀_τ k) =ᵐ[volume.restrict (Ioo c d)]
              bvACDeriv c d (uRawSub k) :=
            (bvACDeriv_restrict_Ioo_ae_eq hcd_ab (hw_τ k).memBV).trans
              (Eventually.of_forall fun x ↦ congrFun (bvACDeriv_congr_ae (huRaw_ae k).symm) x)
          have hl2_k_cd : MemLp (fun x ↦ bvACDeriv c d (uRawSub k) x - g_k x) 2
              (volume.restrict (Ioo c d)) :=
            ((hg_τ_props k).2.mono_measure (Measure.restrict_mono hcd_ab le_rfl)).ae_eq
              (hac_u_k.mono fun _ hx ↦ by dsimp only; rw [hx])
          have hadm_cd : IsApproxAdmissible c d K_top (uRawSub k)
              (restrictSignedMeasureIoo a b c d (γSeq (τ k))) :=
            ⟨huRaw_w11, huRaw_K, g_k, hg_k_cd, hγ_res_k, hl2_k_cd⟩
          have hdens_cd : measureACDensity c d (restrictSignedMeasureIoo a b c d (γSeq (τ k)))
              =ᵐ[volume.restrict (Ioo c d)] g_k := by
            rw [hγ_res_k]; exact measureACDensity_lebesgueDensityMeasure_ae hg_k_cd
          rw [approxEnergyOnENNReal_of_admissible hadm_cd U, hdite_adm k U,
            inter_eq_left.mpr hU_cd, inter_eq_left.mpr (hU_cd.trans hcd_ab)]
          have hel_eq :
              (∫⁻ x in U, ENNReal.ofReal ((bvACDeriv c d (uRawSub k) x -
                  measureACDensity c d (restrictSignedMeasureIoo a b c d (γSeq (τ k))) x) ^ 2)) =
                ∫⁻ x in U, ENNReal.ofReal ((bvACDeriv a b (u₀_τ k) x - g_k x) ^ 2) := by
            refine lintegral_congr_ae ?_
            filter_upwards [ae_restrict_of_ae_restrict_of_subset hU_cd hac_u_k,
              ae_restrict_of_ae_restrict_of_subset hU_cd hdens_cd] with x hx1 hx2
            rw [← hx1, hx2]
          have hnl_eq : ∀ x ∈ U,
              nonlocalAvg c d (ε (τ k))
                  (measureACDensity c d (restrictSignedMeasureIoo a b c d (γSeq (τ k)))) x =
                nonlocalAvg a b (ε (τ k)) g_k x := fun x hxU ↦ by
            have hwin_cd : Ioo (x - ε (τ k)) (x + ε (τ k)) ⊆ Ioo c d := fun z hz ↦
              ⟨by dsimp [c, U, c'_il, c_il] at hxU ⊢; linarith [hxU.1, hz.1, hε_lt_r],
                by dsimp [d, U, d'_il, d_il] at hxU ⊢; linarith [hxU.2, hz.2, hε_lt_r]⟩
            have h1 : nonlocalWindow c d (ε (τ k)) x = Ioo (x - ε (τ k)) (x + ε (τ k)) :=
              inter_eq_left.mpr hwin_cd
            have h2 : nonlocalWindow a b (ε (τ k)) x = Ioo (x - ε (τ k)) (x + ε (τ k)) :=
              inter_eq_left.mpr (hwin_cd.trans hcd_ab)
            rw [nonlocalAvg_def, nonlocalAvg_def, h1, h2]
            congr 1
            exact integral_congr_ae
              ((ae_restrict_of_ae_restrict_of_subset hwin_cd hdens_cd).mono fun _ ht ↦
                congrArg abs ht)
          rw [hel_eq]
          congr 2
          exact setLIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by rw [hnl_eq x hx]
        have hliminf_cd := limitEnergyOn_le_seqGammaLiminfOn hcd hc₀.le
          (fun k ↦ hε_pos (τ k)) (hε_lim.comp hτ_mono.tendsto_atTop)
          hwSub_bv hwSub_K (hg'_int.mono_set hcd_ab) hγSub_eq hl2_sub isOpen_Ioo hU_cd
        rw [limitEnergyOn_def, ← toEReal_seqGammaLiminfOnENNReal,
          EReal.coe_ennreal_le_coe_ennreal_iff] at hliminf_cd
        have hseq_le : seqGammaLiminfOnENNReal c d c₀ K_top (ε ∘ τ) wSub γSub U ≤
            liminf (fun k ↦ approxEnergyOnKInftyENNReal a b c₀ (ε (τ k))
              (uSeq (τ k)) (γSeq (τ k)) U) atTop := by
          rw [seqGammaLiminfOnENNReal_def]
          refine iInf_le_of_le uMod (iInf_le_of_le γMod (iInf_le_of_le hconv_mod ?_))
          exact le_of_eq <| liminf_congr <| eventually_atTop.mpr ⟨K₀, fun k hk ↦ heq_on_U k hk⟩
        have hE_eq : E_il i l = limitEnergyOnENNReal c d c₀ K_top wSub γSub U := by
          have hadm_lim_cd : IsLimitAdmissible c d K_top wSub γSub :=
            ⟨hwSub_bv, hwSub_K, g', hg'_int.mono_set hcd_ab, hγSub_eq, hl2_sub⟩
          have hg_dens_cd : measureACDensity c d γSub =ᵐ[volume.restrict (Ioo c d)] g' :=
            hγSub_eq ▸ (bvSingularPart_add_lebesgueDensityMeasure_props wSub
              (hg'_int.mono_set hcd_ab)).2.1
          change E_il i l = if IsLimitAdmissible c d K_top wSub γSub then _ else ⊤
          rw [ite_eq_left hadm_lim_cd, inter_eq_left.mpr hU_cd]
          have h1 : (∫⁻ x in U, ENNReal.ofReal ((bvACDeriv a b rep₀.w x - g' x) ^ 2)) =
              ∫⁻ x in U, ENNReal.ofReal
                ((bvACDeriv c d wSub x - measureACDensity c d γSub x) ^ 2) := by
            refine lintegral_congr_ae ?_
            filter_upwards [ae_restrict_of_ae_restrict_of_subset hU_cd hac_sub,
              ae_restrict_of_ae_restrict_of_subset hU_cd hg_dens_cd] with x hx1 hx2
            rw [hx1, hx2]
          have h2 : (∫⁻ x in U, ENNReal.ofReal |g' x|) =
              ∫⁻ x in U, ENNReal.ofReal |measureACDensity c d γSub x| :=
            lintegral_congr_ae
              ((ae_restrict_of_ae_restrict_of_subset hU_cd hg_dens_cd).mono fun _ hx ↦
                by dsimp only; rw [hx])
          have hj_cd := approxJump_sub_eq hab hcd_ab rep₀.memBV_w hwSub_bv hwSub_ae.symm
          let eJ : {x : ℝ // x ∈ approxJumpSet a b rep₀.w ∧ x ∈ U} ≃
              {x : ℝ // x ∈ approxJumpSet c d wSub ∧ x ∈ U} :=
            { toFun := fun x ↦
                ⟨x.1, (Set.ext_iff.mp hj_cd.2 x.1).mp ⟨x.2.1, hU_cd x.2.2⟩, x.2.2⟩
              invFun := fun x ↦ ⟨x.1, ((Set.ext_iff.mp hj_cd.2 x.1).mpr x.2.1).1, x.2.2⟩
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ rfl }
          have h3 : (∑' x : {x : ℝ // x ∈ approxJumpSet a b rep₀.w ∧ x ∈ U},
                ENNReal.ofReal (cohesiveF c₀ (|approxJump rep₀.w x.1| / 2))) =
              ∑' x : {x : ℝ // x ∈ approxJumpSet c d wSub ∧ x ∈ U},
                ENNReal.ofReal (cohesiveF c₀ (|approxJump wSub x.1| / 2)) := by
            rw [← eJ.tsum_eq]
            refine tsum_congr fun x ↦ ?_
            change ENNReal.ofReal (cohesiveF c₀ (|approxJump rep₀.w x.1| / 2)) =
              ENNReal.ofReal (cohesiveF c₀ (|approxJump wSub x.1| / 2))
            rw [hj_cd.1 x.1 (hU_cd x.2.2)]
          have h4 : (bvCantorPart a b rep₀.w).totalVariation (((↑) : Ioo a b → ℝ) ⁻¹' U) =
              (bvCantorPart c d wSub).totalVariation (((↑) : Ioo c d → ℝ) ⁻¹' U) := by
            dsimp only [U]
            rw [(restrictSignedMeasureIoo_bvCantorPart_sub (hU_cd.trans hcd_ab) rep₀.memBV_w).2,
              (restrictSignedMeasureIoo_bvCantorPart_sub hU_cd hwSub_bv).2,
              bvCantorPart_congr_ae (ae_restrict_of_ae_restrict_of_subset hU_cd hwSub_ae)]
          dsimp only [E_il]
          rw [show U_il i l = U from rfl, h1, h2, h3, h4]
        exact (hE_eq ▸ hliminf_cd).trans hseq_le
      have hdisj_U : (good₀ : Set (Fin P₀.m)).PairwiseDisjoint (fun i ↦ U_il i l) :=
        fun _ _ _ _ hne ↦ (P₀.pairwise_disjoint_subinterval hne).mono
          (Ioo_subset_Icc_self.trans (hsub'_P _)) (Ioo_subset_Icc_self.trans (hsub'_P _))
      have hsum_on_A (k : ℕ) :
          ∑ i ∈ good₀,
              approxEnergyOnKInftyENNReal a b c₀ (ε (τ k)) (uSeq (τ k)) (γSeq (τ k)) (U_il i l) ≤
            approxEnergyOnKInftyENNReal a b c₀ (ε (τ k)) (uSeq (τ k)) (γSeq (τ k)) A_l := by
        rw [Finset.sum_congr rfl fun i _ ↦ hdite_adm k (U_il i l), hdite_adm k A_l]
        have hinter_U (i : Fin P₀.m) : U_il i l ∩ Ioo a b = U_il i l :=
          inter_eq_left.mpr ((Ioo_subset_Icc_self.trans (hsub'_P i)).trans
            (P₀.subinterval_props i).2)
        have hinter_A : A_l ∩ Ioo a b = A_l :=
          inter_eq_left.mpr (iUnion₂_subset fun i _ ↦
            (Ioo_subset_Icc_self.trans (hsub'_P i)).trans (P₀.subinterval_props i).2)
        simp_rw [hinter_U, hinter_A]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum,
          lintegral_biUnion_finset hdisj_U (fun _ _ ↦ measurableSet_Ioo),
          lintegral_biUnion_finset hdisj_U (fun _ _ ↦ measurableSet_Ioo)]
      have hsum_liminf : ∑ i ∈ good₀, E_il i l ≤
          liminf (fun k ↦
            approxEnergyOnKInftyENNReal a b c₀ (ε (τ k)) (uSeq (τ k)) (γSeq (τ k)) A_l) atTop :=
        (Finset.sum_le_sum hsub_i).trans <|
          (ennreal_finset_sum_liminf_le good₀ _).trans
            (liminf_le_liminf (Eventually.of_forall hsum_on_A))
      have hτ_tend : Tendsto (fun k ↦ approxEnergyKInfty a b c₀ (ε (τ k))
          (uSeq (τ k)) (γSeq (τ k))) atTop (𝓝 (r₀ : EReal)) :=
        hψ_tend.comp hφ_mono.tendsto_atTop
      have hm1_nn : 0 ≤ 2 * c₀ * ((P₀.m : ℝ) - 1) := by
        have : (1 : ℝ) ≤ P₀.m := by exact_mod_cast P₀.one_le_m hab
        nlinarith [hc₀.le]
      have h_eps (m : ℕ) :
          ENNReal.ofReal (2 * c₀ * ((P₀.m : ℝ) - 1)) + ∑ i ∈ good₀, E_il i l ≤
            ENNReal.ofReal (r₀ + 1 / ((m : ℝ) + 1)) := by
        let η : ℝ := 1 / ((m : ℝ) + 1)
        have hη_pos : 0 < η := by positivity
        have hev_hi : ∀ᶠ k in atTop,
            approxEnergyKInfty a b c₀ (ε (τ k)) (uSeq (τ k)) (γSeq (τ k)) <
              ((r₀ + η : ℝ) : EReal) :=
          (tendsto_order.mp hτ_tend).2 _ (EReal.coe_lt_coe_iff.mpr (lt_add_of_pos_right r₀ hη_pos))
        have hev_enn : ∀ᶠ k in atTop,
            approxEnergyOnKInftyENNReal a b c₀ (ε (τ k)) (uSeq (τ k)) (γSeq (τ k)) A_l ≤
              ENNReal.ofReal (r₀ + η) - ENNReal.ofReal (2 * c₀ * ((P₀.m : ℝ) - 1)) := by
          filter_upwards [hrmk_l, hev_hi] with k hk_rmk hk_hi
          have hcomb := hk_rmk.trans hk_hi.le
          have hc1 : ((2 * c₀ * ((P₀.m : ℝ) - 1) : ℝ) : EReal) =
              (ENNReal.ofReal (2 * c₀ * ((P₀.m : ℝ) - 1)) : EReal) := by
            rw [EReal.coe_ennreal_ofReal, max_eq_left hm1_nn]
          have hc2 : ((r₀ + η : ℝ) : EReal) = (ENNReal.ofReal (r₀ + η) : EReal) := by
            rw [EReal.coe_ennreal_ofReal, max_eq_left (add_nonneg hr₀_nn hη_pos.le)]
          rw [hc1, hc2] at hcomb
          change (ENNReal.ofReal (2 * c₀ * ((P₀.m : ℝ) - 1)) : EReal) +
              (approxEnergyOnKInftyENNReal a b c₀ (ε (τ k)) (uSeq (τ k)) (γSeq (τ k)) A_l : EReal) ≤
            (ENNReal.ofReal (r₀ + η) : EReal) at hcomb
          rw [← EReal.coe_ennreal_add, EReal.coe_ennreal_le_coe_ennreal_iff] at hcomb
          exact (ENNReal.add_sub_cancel_left ENNReal.ofReal_ne_top).symm.trans_le
            (tsub_le_tsub_right hcomb _)
        have hlim_le : liminf (fun k ↦
              approxEnergyOnKInftyENNReal a b c₀ (ε (τ k)) (uSeq (τ k)) (γSeq (τ k)) A_l) atTop ≤
            ENNReal.ofReal (r₀ + η) - ENNReal.ofReal (2 * c₀ * ((P₀.m : ℝ) - 1)) :=
          Filter.liminf_le_of_frequently_le hev_enn.frequently
        have h2m_le : ENNReal.ofReal (2 * c₀ * ((P₀.m : ℝ) - 1)) ≤ ENNReal.ofReal (r₀ + η) := by
          obtain ⟨k, hk_rmk, hk_hi⟩ := (hrmk_l.and hev_hi).exists
          have hcomb := (le_add_of_nonneg_right (EReal.coe_ennreal_nonneg _)).trans
            (hk_rmk.trans hk_hi.le)
          exact ENNReal.ofReal_le_ofReal (EReal.coe_le_coe_iff.mp hcomb)
        calc ENNReal.ofReal (2 * c₀ * ((P₀.m : ℝ) - 1)) + ∑ i ∈ good₀, E_il i l
            ≤ ENNReal.ofReal (2 * c₀ * ((P₀.m : ℝ) - 1)) +
                (ENNReal.ofReal (r₀ + η) - ENNReal.ofReal (2 * c₀ * ((P₀.m : ℝ) - 1))) :=
              add_le_add le_rfl (hsum_liminf.trans hlim_le)
          _ = ENNReal.ofReal (r₀ + η) := add_tsub_cancel_of_le h2m_le
      have htend_rhs : Tendsto (fun m : ℕ ↦ ENNReal.ofReal (r₀ + 1 / ((m : ℝ) + 1))) atTop
          (𝓝 (ENNReal.ofReal r₀)) := by
        refine (ENNReal.continuous_ofReal.tendsto r₀).comp ?_
        have ht := (tendsto_const_nhds (x := r₀)).add tendsto_one_div_add_atTop_nhds_zero_nat
        rwa [add_zero] at ht
      exact ge_of_tendsto' htend_rhs h_eps
    have hE_mono (i : Fin P₀.m) : Monotone (E_il i) := fun l₁ l₂ hle ↦ by
      have hsub : U_il i l₁ ⊆ U_il i l₂ := hU_mono i hle
      have hj_le : (∑' x : {x : ℝ // x ∈ approxJumpSet a b rep₀.w ∧ x ∈ U_il i l₁},
            ENNReal.ofReal (cohesiveF c₀ (|approxJump rep₀.w x.1| / 2))) ≤
          ∑' x : {x : ℝ // x ∈ approxJumpSet a b rep₀.w ∧ x ∈ U_il i l₂},
            ENNReal.ofReal (cohesiveF c₀ (|approxJump rep₀.w x.1| / 2)) := by
        let ψJ : ℝ → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (cohesiveF c₀ (|approxJump rep₀.w y| / 2))
        rw [tsum_inter_subtype_eq _ _ ψJ, tsum_inter_subtype_eq _ _ ψJ]
        exact Summable.tsum_le_tsum
          (fun x ↦ Set.indicator_le_indicator_of_subset
            (inter_subset_inter_right _ hsub) (fun _ ↦ bot_le) x)
          CompleteLattice.summable CompleteLattice.summable
      exact add_le_add
        (add_le_add
          (add_le_add (lintegral_mono_set hsub) (mul_le_mul_right (lintegral_mono_set hsub) _))
          (mul_le_mul_of_nonneg_left hj_le bot_le))
        (mul_le_mul_right (measure_mono (preimage_mono hsub)) _)
    have hE_iSup (i : Fin P₀.m) :
        (⨆ l, E_il i l) =
          ((∫⁻ x in P₀.subinterval i,
              ENNReal.ofReal ((bvACDeriv a b rep₀.w x - g' x) ^ 2)) +
            ENNReal.ofReal c₀ * (∫⁻ x in P₀.subinterval i, ENNReal.ofReal |g' x|) +
            2 * (∑' x : {x : ℝ // x ∈ approxJumpSet a b rep₀.w ∧ x ∈ P₀.subinterval i},
              ENNReal.ofReal (cohesiveF c₀ (|approxJump rep₀.w x.1| / 2))) +
            ENNReal.ofReal c₀ *
              (bvCantorPart a b rep₀.w).totalVariation
                (((↑) : Ioo a b → ℝ) ⁻¹' P₀.subinterval i)) := by
      let sq_m : ℝ → ℝ := hl2'_ab.integrable_sq.aestronglyMeasurable.mk
        (fun x ↦ (bvACDeriv a b rep₀.w x - g' x) ^ 2)
      have hsq_meas : Measurable (fun x ↦ ENNReal.ofReal (sq_m x)) :=
        hl2'_ab.integrable_sq.aestronglyMeasurable.stronglyMeasurable_mk.measurable.ennreal_ofReal
      have hsq_ae : (fun x ↦ (bvACDeriv a b rep₀.w x - g' x) ^ 2)
          =ᵐ[volume.restrict (Ioo a b)] sq_m :=
        hl2'_ab.integrable_sq.aestronglyMeasurable.ae_eq_mk
      let abs_m : ℝ → ℝ := hg'_int.abs.aestronglyMeasurable.mk (fun x ↦ |g' x|)
      have habs_meas : Measurable (fun x ↦ ENNReal.ofReal (abs_m x)) :=
        hg'_int.abs.aestronglyMeasurable.stronglyMeasurable_mk.measurable.ennreal_ofReal
      have habs_ae : (fun x ↦ |g' x|) =ᵐ[volume.restrict (Ioo a b)] abs_m :=
        hg'_int.abs.aestronglyMeasurable.ae_eq_mk
      have hsub_ab_i : P₀.subinterval i ⊆ Ioo a b := (P₀.subinterval_props i).2
      have hU_ab (l : ℕ) : U_il i l ⊆ Ioo a b :=
        (hU_iUnion i ▸ subset_iUnion (U_il i) l).trans hsub_ab_i
      have h1_sup : (⨆ l, ∫⁻ x in U_il i l,
            ENNReal.ofReal ((bvACDeriv a b rep₀.w x - g' x) ^ 2)) =
          ∫⁻ x in P₀.subinterval i, ENNReal.ofReal ((bvACDeriv a b rep₀.w x - g' x) ^ 2) := by
        have hcongr (S : Set ℝ) (hS : S ⊆ Ioo a b) :
            (∫⁻ x in S, ENNReal.ofReal ((bvACDeriv a b rep₀.w x - g' x) ^ 2)) =
              ∫⁻ x in S, ENNReal.ofReal (sq_m x) :=
          lintegral_congr_ae
            ((ae_restrict_of_ae_restrict_of_subset hS hsq_ae).mono fun _ hx ↦
              congrArg ENNReal.ofReal hx)
        simp_rw [fun l ↦ hcongr (U_il i l) (hU_ab l), hcongr _ hsub_ab_i, ← hU_iUnion i]
        exact iSup_setLIntegral_eq_iUnion volume (fun _ ↦ measurableSet_Ioo) (hU_mono i) hsq_meas
      have h2_sup : (⨆ l, ENNReal.ofReal c₀ * ∫⁻ x in U_il i l, ENNReal.ofReal |g' x|) =
          ENNReal.ofReal c₀ * ∫⁻ x in P₀.subinterval i, ENNReal.ofReal |g' x| := by
        rw [← ENNReal.mul_iSup]
        congr 1
        have hcongr (S : Set ℝ) (hS : S ⊆ Ioo a b) :
            (∫⁻ x in S, ENNReal.ofReal |g' x|) = ∫⁻ x in S, ENNReal.ofReal (abs_m x) :=
          lintegral_congr_ae
            ((ae_restrict_of_ae_restrict_of_subset hS habs_ae).mono fun _ hx ↦
              congrArg ENNReal.ofReal hx)
        simp_rw [fun l ↦ hcongr (U_il i l) (hU_ab l), hcongr _ hsub_ab_i, ← hU_iUnion i]
        exact iSup_setLIntegral_eq_iUnion volume (fun _ ↦ measurableSet_Ioo) (hU_mono i) habs_meas
      have h3_sup : (⨆ l, 2 * ∑' x : {x : ℝ // x ∈ approxJumpSet a b rep₀.w ∧ x ∈ U_il i l},
            ENNReal.ofReal (cohesiveF c₀ (|approxJump rep₀.w x.1| / 2))) =
          2 * ∑' x : {x : ℝ // x ∈ approxJumpSet a b rep₀.w ∧ x ∈ P₀.subinterval i},
            ENNReal.ofReal (cohesiveF c₀ (|approxJump rep₀.w x.1| / 2)) := by
        rw [← ENNReal.mul_iSup]
        congr 1
        let ψJ : ℝ → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (cohesiveF c₀ (|approxJump rep₀.w y| / 2))
        refine le_antisymm ?_ ?_
        · refine iSup_le fun l ↦ ?_
          rw [tsum_inter_subtype_eq _ _ ψJ, tsum_inter_subtype_eq _ _ ψJ]
          exact Summable.tsum_le_tsum
            (fun y ↦ Set.indicator_le_indicator_of_subset
              (inter_subset_inter_right _ (hU_iUnion i ▸ subset_iUnion (U_il i) l))
              (fun _ ↦ bot_le) y)
            CompleteLattice.summable CompleteLattice.summable
        · rw [tsum_eq_iSup_sum]
          refine iSup_le fun F ↦ ?_
          have hex_l (z : {x : ℝ // x ∈ approxJumpSet a b rep₀.w ∧ x ∈ P₀.subinterval i}) :
              ∃ l : ℕ, z.1 ∈ U_il i l := mem_iUnion.mp ((hU_iUnion i).symm.subset z.2.2)
          let l_F : ℕ := F.sup fun z ↦ (hex_l z).choose
          have hz_in (z : {x : ℝ // x ∈ approxJumpSet a b rep₀.w ∧ x ∈ P₀.subinterval i})
              (hz : z ∈ F) : z.1 ∈ U_il i l_F :=
            hU_mono i (Finset.le_sup hz) (hex_l z).choose_spec
          refine le_iSup_of_le l_F ?_
          rw [tsum_inter_subtype_eq _ _ ψJ]
          calc ∑ z ∈ F, ψJ z.1
              ≤ ∑ y ∈ F.image Subtype.val,
                  (approxJumpSet a b rep₀.w ∩ U_il i l_F).indicator ψJ y := by
                rw [Finset.sum_image (fun _ _ _ _ h ↦ Subtype.ext h)]
                refine Finset.sum_le_sum fun z hz ↦ ?_
                have hmem : z.1 ∈ approxJumpSet a b rep₀.w ∩ U_il i l_F := ⟨z.2.1, hz_in z hz⟩
                exact le_of_eq (indicator_of_mem hmem ψJ).symm
            _ ≤ ∑' y : ℝ, (approxJumpSet a b rep₀.w ∩ U_il i l_F).indicator ψJ y :=
                sum_le_tsum _
      have h4_sup : (⨆ l, ENNReal.ofReal c₀ *
            (bvCantorPart a b rep₀.w).totalVariation (((↑) : Ioo a b → ℝ) ⁻¹' U_il i l)) =
          ENNReal.ofReal c₀ *
            (bvCantorPart a b rep₀.w).totalVariation
              (((↑) : Ioo a b → ℝ) ⁻¹' P₀.subinterval i) := by
        rw [← ENNReal.mul_iSup]
        congr 1
        rw [← hU_iUnion i, preimage_iUnion]
        simp_rw [← setLIntegral_one]
        exact iSup_setLIntegral_eq_iUnion (bvCantorPart a b rep₀.w).totalVariation
          (fun _ ↦ measurableSet_Ioo.preimage measurable_subtype_coe)
          (fun _ _ hle ↦ preimage_mono (hU_mono i hle)) measurable_const
      have hm1 : Monotone (fun l ↦ ∫⁻ x in U_il i l,
          ENNReal.ofReal ((bvACDeriv a b rep₀.w x - g' x) ^ 2)) :=
        fun _ _ hle ↦ lintegral_mono_set (hU_mono i hle)
      have hm2 : Monotone (fun l ↦ ENNReal.ofReal c₀ *
          ∫⁻ x in U_il i l, ENNReal.ofReal |g' x|) :=
        fun _ _ hle ↦ mul_le_mul_right (lintegral_mono_set (hU_mono i hle)) _
      have hm3 : Monotone (fun l ↦ 2 *
          ∑' x : {x : ℝ // x ∈ approxJumpSet a b rep₀.w ∧ x ∈ U_il i l},
            ENNReal.ofReal (cohesiveF c₀ (|approxJump rep₀.w x.1| / 2))) :=
        fun _ _ hle ↦ mul_le_mul_of_nonneg_left (by
          let ψJ : ℝ → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (cohesiveF c₀ (|approxJump rep₀.w y| / 2))
          rw [tsum_inter_subtype_eq _ _ ψJ, tsum_inter_subtype_eq _ _ ψJ]
          exact Summable.tsum_le_tsum
            (fun x ↦ Set.indicator_le_indicator_of_subset
              (inter_subset_inter_right _ (hU_mono i hle)) (fun _ ↦ bot_le) x)
            CompleteLattice.summable CompleteLattice.summable) bot_le
      have hm4 : Monotone (fun l ↦ ENNReal.ofReal c₀ *
          (bvCantorPart a b rep₀.w).totalVariation (((↑) : Ioo a b → ℝ) ⁻¹' U_il i l)) :=
        fun _ _ hle ↦ mul_le_mul_right (measure_mono (preimage_mono (hU_mono i hle))) _
      dsimp only [E_il]
      rw [ennreal_iSup_add_of_mono ((hm1.add hm2).add hm3) hm4,
        ennreal_iSup_add_of_mono (hm1.add hm2) hm3,
        ennreal_iSup_add_of_mono hm1 hm2,
        h1_sup, h2_sup, h3_sup, h4_sup]
    have hsup_all : ENNReal.ofReal (2 * c₀ * ((P₀.m : ℝ) - 1)) +
        (⨆ l, ∑ i ∈ good₀, E_il i l) ≤ ENNReal.ofReal r₀ := by
      rw [ENNReal.add_iSup]
      exact iSup_le hstep_l
    rw [ennreal_iSup_finset_sum good₀ (fun i _ ↦ hE_mono i)] at hsup_all
    simp_rw [hE_iSup] at hsup_all
    exact hcore_le.trans hsup_all
  · push Not at hlt_top
    change limitEnergyKInftyRelaxed a b c₀ u γ ≤ liminf fSeq atTop
    rw [top_le_iff.mp hlt_top]
    exact le_top

/-- Strict-functional Corollary 5.7 (`main.tex:1199–1204`) on `IsLimitAdmissibleKInfty` pairs:
if `(u, γ)` is strictly admissible (`γ ⌞ 𝓕(u) = (D^s u + g ℒ¹) ⌞ 𝓕(u)`) and `(u_n, γ_n) → (u, γ)`
in `TendstoL0FlatLoc a b`, then `limitEnergyKInfty a b c₀ u γ ≤ liminf_{n → ∞} E_{ε_n}(u_n, γ_n)`.
-/
theorem limitEnergyKInfty_le_liminf_of_admissible {a b c₀ : ℝ} (hab : a < b) (hc₀ : 0 < c₀)
    {ε : ℕ → ℝ} (hε_pos : ∀ n, 0 < ε n) (hε_lim : Tendsto ε atTop (𝓝 0))
    {uSeq : ℕ → L0ERealIoo a b} {γSeq : ℕ → SignedMeasure (Ioo a b)}
    {u : L0ERealIoo a b} {γ : SignedMeasure (Ioo a b)}
    (hadm : IsLimitAdmissibleKInfty a b u γ)
    (hconv : TendstoL0FlatLoc a b uSeq γSeq u γ) :
    limitEnergyKInfty a b c₀ u γ ≤
      liminf (fun n ↦ approxEnergyKInfty a b c₀ (ε n) (uSeq n) (γSeq n)) atTop := by
  rw [← limitEnergyKInftyRelaxed_eq_of_admissible hadm]
  exact limitEnergyKInftyRelaxed_le_liminf hab hc₀ hε_pos hε_lim hconv

/-- Sequential `Γ`-liminf bound `limitEnergyKInftyRelaxed ≤ seqGammaLiminfKInfty` everywhere on
`L⁰((a, b); EReal) × 𝓜(a, b)` along any positive sequence `ε_n → 0` (Corollary 5.7). -/
theorem limitEnergyKInftyRelaxed_le_seqGammaLiminfKInfty {a b c₀ : ℝ} (hab : a < b)
    (hc₀ : 0 < c₀) {ε : ℕ → ℝ} (hε_pos : ∀ n, 0 < ε n) (hε_lim : Tendsto ε atTop (𝓝 0))
    (u : L0ERealIoo a b) (γ : SignedMeasure (Ioo a b)) :
    limitEnergyKInftyRelaxed a b c₀ u γ ≤ seqGammaLiminfKInfty a b c₀ ε u γ :=
  le_iInf fun _ ↦ le_iInf fun _ ↦ le_iInf fun hconv ↦
    limitEnergyKInftyRelaxed_le_liminf hab hc₀ hε_pos hε_lim hconv

/-! ### 4. Theorem 2.3 (`mainresultKinfty`): `Γ`-convergence for `K = ∞` -/

/-- Exact sequential `Γ`-lower limit identity `seqGammaLiminfKInfty = limitEnergyKInftyRelaxed`
on `L⁰((a, b); EReal) × 𝓜(a, b)` for `a < b` and `0 < c₀`. -/
theorem seqGammaLiminfKInfty_eq_limitEnergyKInftyRelaxed {a b c₀ : ℝ} (hab : a < b)
    (hc₀ : 0 < c₀) {ε : ℕ → ℝ} (hε_pos : ∀ n, 0 < ε n) (hε_lim : Tendsto ε atTop (𝓝 0))
    (u : L0ERealIoo a b) (γ : SignedMeasure (Ioo a b)) :
    seqGammaLiminfKInfty a b c₀ ε u γ = limitEnergyKInftyRelaxed a b c₀ u γ := by
  have hinf_le_sup : seqGammaLiminfKInfty a b c₀ ε u γ ≤ seqGammaLimsupKInfty a b c₀ ε u γ := by
    rw [seqGammaLiminfKInfty_def, seqGammaLimsupKInfty_def]
    exact iInf_mono fun _ ↦ iInf_mono fun _ ↦ iInf_mono fun _ ↦ Filter.liminf_le_limsup
  exact le_antisymm
    (hinf_le_sup.trans
      (seqGammaLimsupKInfty_le_limitEnergyKInftyRelaxed hab hc₀.le hε_pos hε_lim u γ))
    (limitEnergyKInftyRelaxed_le_seqGammaLiminfKInfty hab hc₀ hε_pos hε_lim u γ)

/-- Exact sequential `Γ`-upper limit identity `seqGammaLimsupKInfty = limitEnergyKInftyRelaxed`
on `L⁰((a, b); EReal) × 𝓜(a, b)` for `a < b` and `0 < c₀`. -/
theorem seqGammaLimsupKInfty_eq_limitEnergyKInftyRelaxed {a b c₀ : ℝ} (hab : a < b)
    (hc₀ : 0 < c₀) {ε : ℕ → ℝ} (hε_pos : ∀ n, 0 < ε n) (hε_lim : Tendsto ε atTop (𝓝 0))
    (u : L0ERealIoo a b) (γ : SignedMeasure (Ioo a b)) :
    seqGammaLimsupKInfty a b c₀ ε u γ = limitEnergyKInftyRelaxed a b c₀ u γ := by
  have hinf_le_sup : seqGammaLiminfKInfty a b c₀ ε u γ ≤ seqGammaLimsupKInfty a b c₀ ε u γ := by
    rw [seqGammaLiminfKInfty_def, seqGammaLimsupKInfty_def]
    exact iInf_mono fun _ ↦ iInf_mono fun _ ↦ iInf_mono fun _ ↦ Filter.liminf_le_limsup
  exact le_antisymm
    (seqGammaLimsupKInfty_le_limitEnergyKInftyRelaxed hab hc₀.le hε_pos hε_lim u γ)
    ((limitEnergyKInftyRelaxed_le_seqGammaLiminfKInfty hab hc₀ hε_pos hε_lim u γ).trans
      hinf_le_sup)

/-- Theorem 2.3 (`\label{mainresultKinfty}`, `main.tex:485–487`) for `K = ∞`: along any positive
sequence `ε_n → 0`, the unrestricted eigendamage functionals `{approxEnergyKInfty a b c₀ (ε n)}`
`Γ`-converge on `L⁰((a, b); EReal) × 𝓜(a, b)` under `TendstoL0FlatLoc` to
`limitEnergyKInftyRelaxed` (combining Corollary 5.7 and Corollary 6.5). -/
theorem gammaConvergence_kInftyRelaxed {a b c₀ : ℝ} (hab : a < b) (hc₀ : 0 < c₀)
    {ε : ℕ → ℝ} (hε_pos : ∀ n, 0 < ε n) (hε_lim : Tendsto ε atTop (𝓝 0)) :
    (∀ ⦃u : L0ERealIoo a b⦄ ⦃γ : SignedMeasure (Ioo a b)⦄
      ⦃uSeq : ℕ → L0ERealIoo a b⦄ ⦃γSeq : ℕ → SignedMeasure (Ioo a b)⦄,
      TendstoL0FlatLoc a b uSeq γSeq u γ →
      limitEnergyKInftyRelaxed a b c₀ u γ ≤
        liminf (fun n ↦ approxEnergyKInfty a b c₀ (ε n) (uSeq n) (γSeq n)) atTop) ∧
    (∀ (u : L0ERealIoo a b) (γ : SignedMeasure (Ioo a b)),
      ∃ (uSeq : ℕ → L0ERealIoo a b) (γSeq : ℕ → SignedMeasure (Ioo a b)),
        TendstoL0FlatLoc a b uSeq γSeq u γ ∧
        limsup (fun n ↦ approxEnergyKInfty a b c₀ (ε n) (uSeq n) (γSeq n)) atTop ≤
          limitEnergyKInftyRelaxed a b c₀ u γ) ∧
    (∀ (u : L0ERealIoo a b) (γ : SignedMeasure (Ioo a b)),
      seqGammaLiminfKInfty a b c₀ ε u γ = limitEnergyKInftyRelaxed a b c₀ u γ ∧
      seqGammaLimsupKInfty a b c₀ ε u γ = limitEnergyKInftyRelaxed a b c₀ u γ) :=
  ⟨fun _ _ _ _ hconv ↦ limitEnergyKInftyRelaxed_le_liminf hab hc₀ hε_pos hε_lim hconv,
    fun u γ ↦ exists_recovery_seq_kInftyRelaxed hab hc₀.le hε_pos hε_lim u γ,
    fun u γ ↦ ⟨seqGammaLiminfKInfty_eq_limitEnergyKInftyRelaxed hab hc₀ hε_pos hε_lim u γ,
      seqGammaLimsupKInfty_eq_limitEnergyKInftyRelaxed hab hc₀ hε_pos hε_lim u γ⟩⟩

/-- Theorem 2.3 (`\label{mainresultKinfty}`, `main.tex:485–487`) evaluated on strictly admissible
pairs `IsLimitAdmissibleKInfty a b u γ`: both `Γ`-liminf and `Γ`-limsup hold with the unrelaxed
functional `limitEnergyKInfty a b c₀ u γ`. -/
theorem gammaConvergence_kInfty_of_admissible {a b c₀ : ℝ} (hab : a < b) (hc₀ : 0 < c₀)
    {ε : ℕ → ℝ} (hε_pos : ∀ n, 0 < ε n) (hε_lim : Tendsto ε atTop (𝓝 0))
    {u : L0ERealIoo a b} {γ : SignedMeasure (Ioo a b)}
    (hadm : IsLimitAdmissibleKInfty a b u γ) :
    (∀ ⦃uSeq : ℕ → L0ERealIoo a b⦄ ⦃γSeq : ℕ → SignedMeasure (Ioo a b)⦄,
      TendstoL0FlatLoc a b uSeq γSeq u γ →
      limitEnergyKInfty a b c₀ u γ ≤
        liminf (fun n ↦ approxEnergyKInfty a b c₀ (ε n) (uSeq n) (γSeq n)) atTop) ∧
    (∃ (uSeq : ℕ → L0ERealIoo a b) (γSeq : ℕ → SignedMeasure (Ioo a b)),
      TendstoL0FlatLoc a b uSeq γSeq u γ ∧
      limsup (fun n ↦ approxEnergyKInfty a b c₀ (ε n) (uSeq n) (γSeq n)) atTop ≤
        limitEnergyKInfty a b c₀ u γ) ∧
    seqGammaLiminfKInfty a b c₀ ε u γ = limitEnergyKInfty a b c₀ u γ ∧
    seqGammaLimsupKInfty a b c₀ ε u γ = limitEnergyKInfty a b c₀ u γ := by
  have heq := limitEnergyKInftyRelaxed_eq_of_admissible (c₀ := c₀) hadm
  exact ⟨fun _ _ hconv ↦ limitEnergyKInfty_le_liminf_of_admissible hab hc₀ hε_pos hε_lim hadm hconv,
    exists_recovery_seq_kInfty hab hc₀.le hε_pos hε_lim u γ,
    (seqGammaLiminfKInfty_eq_limitEnergyKInftyRelaxed hab hc₀ hε_pos hε_lim u γ).trans heq,
    (seqGammaLimsupKInfty_eq_limitEnergyKInftyRelaxed hab hc₀ hε_pos hε_lim u γ).trans heq⟩

end Papers.arxiv_2106_06470

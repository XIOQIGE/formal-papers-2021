module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan Guo, Mahir Hadžić, Juhi Jang, Matthew
   Schrecker, "Gravitational Collapse for Polytropic Gaseous Stars: Self-Similar Solutions",
   arXiv:2107.12056v1, https://arxiv.org/abs/2107.12056v1, DOI:
   https://doi.org/10.1007/s00205-022-01827-8. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_2107_12056.SonicContinuity
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Left Subsonic Invariants, Critical Time, and Openness of the Fundamental Set

Formalizes Section 4.2 (`\label{sec:invariants}`, `\label{lemma:leftinvariants}`, lines 1958–2020)
and Section 4.3 (lines 2021–2035) of `Arxiv_v1.tex`
(`arXiv:2107.12056v1`) under standard Lean axioms.
-/

@[expose] public section
noncomputable section
open Real Set Filter Topology
namespace Papers.arxiv_2107_12056

/-! ### 1. Critical Time $y_c(y_*)$ (`\label{sec:invariants}`) -/

private lemma nhdsWithin_Ioo_left_neBot {a b : ℝ} (hab : a < b) : (𝓝[Set.Ioo a b] a).NeBot :=
  mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo hab.ne]; exact ⟨le_rfl, hab.le⟩)
private lemma nhdsWithin_Ioo_right_neBot {a b : ℝ} (hab : a < b) : (𝓝[Set.Ioo a b] b).NeBot :=
  mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo hab.ne]; exact ⟨hab.le, le_rfl⟩)
private lemma le_of_continuousAt_of_le_on_Ioo {f : ℝ → ℝ} {a b c : ℝ} (hf : ContinuousAt f a)
    (hab : a < b) (h : ∀ z ∈ Set.Ioo a b, f z ≤ c) : f a ≤ c := by
  have := nhdsWithin_Ioo_left_neBot hab; exact isClosed_Iic.mem_of_tendsto hf.continuousWithinAt
    (eventually_nhdsWithin_iff.mpr (Filter.Eventually.of_forall h))
private lemma ge_of_continuousAt_of_ge_on_Ioo {f : ℝ → ℝ} {a b c : ℝ} (hf : ContinuousAt f a)
    (hab : a < b) (h : ∀ z ∈ Set.Ioo a b, c ≤ f z) : c ≤ f a := by
  have := nhdsWithin_Ioo_left_neBot hab; exact isClosed_Ici.mem_of_tendsto hf.continuousWithinAt
    (eventually_nhdsWithin_iff.mpr (Filter.Eventually.of_forall h))

/-- Thresholds $y \in (s(y_*), y_*)$ above which $\omega(\tilde y; y_*) > \frac{4 - 3\gamma}{3}$
holds on $(y, y_*)$ (`\label{sec:invariants}`). -/
def critTimeSet (γ y_star : ℝ) : Set ℝ := {y ∈ Set.Ioo (sonicTime γ y_star) y_star |
  ∀ y_tilde ∈ Set.Ioo y y_star, (4 - 3 * γ) / 3 < lphLeftOmega γ y_star y_tilde}
theorem critTimeSet_def (γ y_star : ℝ) : critTimeSet γ y_star =
    {y ∈ Set.Ioo (sonicTime γ y_star) y_star |
      ∀ y_tilde ∈ Set.Ioo y y_star, (4 - 3 * γ) / 3 < lphLeftOmega γ y_star y_tilde} := rfl
@[simp, grind =] theorem mem_critTimeSet_iff {γ y_star y : ℝ} : y ∈ critTimeSet γ y_star ↔
    y ∈ Set.Ioo (sonicTime γ y_star) y_star ∧
      ∀ y_tilde ∈ Set.Ioo y y_star, (4 - 3 * γ) / 3 < lphLeftOmega γ y_star y_tilde := Iff.rfl
/-- Critical time $y_c(y_*) = \inf \mathrm{critTimeSet}(\gamma, y_*)$ (`\label{sec:invariants}`). -/
def critTime (γ y_star : ℝ) : ℝ := sInf (critTimeSet γ y_star)
theorem critTime_def (γ y_star : ℝ) : critTime γ y_star = sInf (critTimeSet γ y_star) := rfl
/-- `critTimeSet γ y_star` is bounded below by `sonicTime γ y_star`. -/
theorem bddBelow_critTimeSet (γ y_star : ℝ) : BddBelow (critTimeSet γ y_star) :=
  ⟨sonicTime γ y_star, fun _ hy ↦ hy.1.1.le⟩
private lemma sonicOmega0_gt_friedman_of_lt {γ y_star : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy_star : y_star ∈ Set.Ico (farFieldSonicPoint γ) (friedmanSonicPoint γ)) :
    (4 - 3 * γ) / 3 < sonicOmega0 γ y_star := by
  rw [← friedmanOmega_def, ← sonicOmega0_friedman hγ1 hγ2]
  exact sonicOmega0_strictAntiOn hγ1 hγ2 ⟨hy_star.1, hy_star.2.le⟩
    ⟨(farFieldSonicPoint_lt_friedmanSonicPoint hγ1 hγ2).le, le_rfl⟩ hy_star.2
/-- Nonemptiness of `critTimeSet γ y_star` for $y_* \in [y_f(\gamma), y_F(\gamma))$. -/
theorem critTimeSet_nonempty {γ y_star : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy_star : y_star ∈ Set.Ico (farFieldSonicPoint γ) (friedmanSonicPoint γ)) :
    (critTimeSet γ y_star).Nonempty := by
  have hy_Icc : y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ) :=
    ⟨hy_star.1, hy_star.2.le⟩
  have hs_lt := sonicTime_lt_self hγ1 hγ2 hy_Icc
  have hω_gt : (4 - 3 * γ) / 3 < lphLeftOmega γ y_star y_star :=
    lphLeftOmega_self hγ1 hγ2 ▸ sonicOmega0_gt_friedman_of_lt hγ1 hγ2 hy_star
  have hc := ((continuousOn_lphLeftOmega_Ioc hγ1 hγ2 hy_Icc) y_star ⟨hs_lt, le_rfl⟩).mono_left
    (nhdsWithin_mono y_star fun z (hz : z ∈ Set.Ioo (sonicTime γ y_star) y_star) ↦ ⟨hz.1, hz.2.le⟩)
  have hev : ∀ᶠ z in 𝓝[<] y_star, (4 - 3 * γ) / 3 < lphLeftOmega γ y_star z := by
    filter_upwards [(eventually_nhdsWithin_iff.mp (hc.eventually (lt_mem_nhds hω_gt))).filter_mono
      nhdsWithin_le_nhds, Ioo_mem_nhdsLT hs_lt] with z hz hz_mem using hz hz_mem
  obtain ⟨u, hu_lt, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hev
  obtain ⟨a, ha1, ha2⟩ := exists_between (max_lt hs_lt hu_lt)
  exact ⟨a, ⟨(le_max_left _ _).trans_lt ha1, ha2⟩,
    fun z hz ↦ hsub ⟨((le_max_right _ _).trans_lt ha1).trans hz.1, hz.2⟩⟩
/-- Lower bound $s(y_*) \le y_c(y_*)$ for $y_* \in [y_f(\gamma), y_F(\gamma))$. -/
theorem sonicTime_le_critTime {γ y_star : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy_star : y_star ∈ Set.Ico (farFieldSonicPoint γ) (friedmanSonicPoint γ)) :
    sonicTime γ y_star ≤ critTime γ y_star :=
  le_csInf (critTimeSet_nonempty hγ1 hγ2 hy_star) fun _ hy ↦ hy.1.1.le
/-- Strict upper bound $y_c(y_*) < y_*$ for $y_* \in [y_f(\gamma), y_F(\gamma))$. -/
theorem critTime_lt_self {γ y_star : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy_star : y_star ∈ Set.Ico (farFieldSonicPoint γ) (friedmanSonicPoint γ)) :
    critTime γ y_star < y_star :=
  let ⟨_, ha⟩ := critTimeSet_nonempty hγ1 hγ2 hy_star
  (csInf_le (bddBelow_critTimeSet γ y_star) ha).trans_lt ha.1.2
/-- Strict lower bound $\omega(y; y_*) > \frac{4 - 3\gamma}{3}$ on $(y_c(y_*), y_*)$. -/
theorem lphLeftOmega_gt_friedman_of_gt_critTime {γ y_star y : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy_star : y_star ∈ Set.Ico (farFieldSonicPoint γ) (friedmanSonicPoint γ))
    (hy : y ∈ Set.Ioo (critTime γ y_star) y_star) :
    (4 - 3 * γ) / 3 < lphLeftOmega γ y_star y :=
  let ⟨_, ha_mem, ha_lt⟩ := exists_lt_of_csInf_lt (critTimeSet_nonempty hγ1 hγ2 hy_star) hy.1
  ha_mem.2 y ⟨ha_lt, hy.2⟩
/-- When $s(y_*) < y_c(y_*)$, $\omega(y_c(y_*); y_*) = \frac{4 - 3\gamma}{3}$. -/
theorem lphLeftOmega_critTime_eq {γ y_star : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy_star : y_star ∈ Set.Ico (farFieldSonicPoint γ) (friedmanSonicPoint γ))
    (hlt : sonicTime γ y_star < critTime γ y_star) :
    lphLeftOmega γ y_star (critTime γ y_star) = (4 - 3 * γ) / 3 := by
  let y_c := critTime γ y_star; have hyc_lt := critTime_lt_self hγ1 hγ2 hy_star
  have hcont := (continuousOn_lphLeftOmega_Ioc hγ1 hγ2 ⟨hy_star.1, hy_star.2.le⟩).continuousAt
    (Ioc_mem_nhds hlt hyc_lt)
  refine le_antisymm (not_lt.mp fun hgt ↦ ?_) (ge_of_continuousAt_of_ge_on_Ioo hcont hyc_lt
    fun z hz ↦ (lphLeftOmega_gt_friedman_of_gt_critTime hγ1 hγ2 hy_star hz).le)
  obtain ⟨u, hu_lt, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp
    ((hcont.eventually (lt_mem_nhds hgt)).filter_mono nhdsWithin_le_nhds)
  obtain ⟨a, ha1, ha2⟩ := exists_between (max_lt hlt hu_lt)
  have hmem : a ∈ critTimeSet γ y_star := ⟨⟨(le_max_left _ _).trans_lt ha1, ha2.trans hyc_lt⟩,
    fun z hz ↦ (lt_or_ge y_c z).elim
      (fun hzyc ↦ lphLeftOmega_gt_friedman_of_gt_critTime hγ1 hγ2 hy_star ⟨hzyc, hz.2⟩)
      fun hzyc ↦ (eq_or_lt_of_le hzyc).elim (fun h ↦ h ▸ hgt)
        fun h ↦ hsub ⟨((le_max_right _ _).trans_lt ha1).trans hz.1, h⟩⟩
  linarith [csInf_le (bddBelow_critTimeSet γ y_star) hmem, critTime_def γ y_star]
/-- Characterization $y_* \in \mathcal{Y} \iff y_* \in [y_f, y_F) \land s(y_*) < y_c(y_*)$. -/
theorem mem_sonicSetY_iff_sonicTime_lt_critTime {γ y_star : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) :
    y_star ∈ sonicSetY γ ↔ y_star ∈ Set.Ico (farFieldSonicPoint γ) (friedmanSonicPoint γ) ∧
      sonicTime γ y_star < critTime γ y_star := by
  rw [mem_sonicSetY_iff]
  refine ⟨fun ⟨hy, y₁, hy₁, hω₁⟩ ↦ ⟨hy, hy₁.1.trans_le
    (le_csInf (critTimeSet_nonempty hγ1 hγ2 hy) fun a ha ↦
      not_lt.mp fun hlt ↦ by linarith [ha.2 y₁ ⟨hlt, hy₁.2⟩])⟩,
    fun ⟨hy, hlt⟩ ↦ ⟨hy, critTime γ y_star, ⟨hlt, critTime_lt_self hγ1 hγ2 hy⟩,
      lphLeftOmega_critTime_eq hγ1 hγ2 hy hlt⟩⟩
/-- Equality $y_c(y_*) = s(y_*)$ for $y_* \in [y_f(\gamma), y_F(\gamma)) \setminus \mathcal{Y}$. -/
theorem critTime_eq_sonicTime_of_not_mem_sonicSetY {γ y_star : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy_star : y_star ∈ Set.Ico (farFieldSonicPoint γ) (friedmanSonicPoint γ))
    (hnot : y_star ∉ sonicSetY γ) : critTime γ y_star = sonicTime γ y_star :=
  le_antisymm (not_lt.mp fun hlt ↦
    hnot ((mem_sonicSetY_iff_sonicTime_lt_critTime hγ1 hγ2).mpr ⟨hy_star, hlt⟩))
    (sonicTime_le_critTime hγ1 hγ2 hy_star)
/-- Equality $y_c(y_*) = s(y_*)$ for every $y_* \in \mathcal{X} \cup \mathcal{Z}$. -/
theorem critTime_eq_sonicTime_of_mem_sonicSetX_or_Z {γ y_star : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hmem : y_star ∈ sonicSetX γ ∪ sonicSetZ γ) : critTime γ y_star = sonicTime γ y_star := by
  rcases sonicSet_partition hγ1 hγ2 with ⟨hdXY, _, hdYZ, _⟩; exact hmem.elim
    (fun hX ↦ critTime_eq_sonicTime_of_not_mem_sonicSetY hγ1 hγ2 hX.1
      (Set.disjoint_left.mp hdXY hX))
    fun hZ ↦ critTime_eq_sonicTime_of_not_mem_sonicSetY hγ1 hγ2 hZ.1
      fun hY ↦ Set.disjoint_left.mp hdYZ hY hZ
/-- Explicit vanishing $y_c(y_f(\gamma)) = 0$ at the far-field sonic point. -/
@[simp, grind =] theorem critTime_farField {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) :
    critTime γ (farFieldSonicPoint γ) = 0 := by
  rw [critTime_eq_sonicTime_of_mem_sonicSetX_or_Z hγ1 hγ2
    (Or.inl (farFieldSonicPoint_mem_sonicSetX hγ1 hγ2)), sonicTime_farField hγ1 hγ2]

/-! ### 2. Left Subsonic Invariant Structures (`\label{lemma:leftinvariants}`) -/

private lemma hasDerivAt_lphLeft_self {γ y_star : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy_star : y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ)) :
    HasDerivAt (lphLeftRho γ y_star) (lphRho1 γ y_star) y_star ∧
      HasDerivAt (lphLeftOmega γ y_star) (lphOmega1 γ y_star) y_star := by
  have hmem : y_star ∈ Set.Ioo (sonicTime γ y_star) (y_star + 2 * lphNu γ) :=
    ⟨sonicTime_lt_self hγ1 hγ2 hy_star, by linarith [lphNu_pos hγ1 hγ2]⟩
  have hdρ := ((analyticOnNhd_lphLeftRho hγ1 hγ2 hy_star) y_star hmem).differentiableAt.hasDerivAt
  have hdω := ((analyticOnNhd_lphLeftOmega hγ1 hγ2 hy_star) y_star hmem).differentiableAt.hasDerivAt
  rw [deriv_lphLeftRho_self hγ1 hγ2 hy_star] at hdρ
  rw [deriv_lphLeftOmega_self hγ1 hγ2 hy_star] at hdω; exact ⟨hdρ, hdω⟩
private lemma eventually_lt_nhdsLT_of_hasDerivAt_pos {f : ℝ → ℝ} {x d : ℝ}
    (hd : HasDerivAt f d x) (hpos : 0 < d) : ∀ᶠ y in 𝓝[<] x, f y < f x := by
  have hsub : Set.Iio x ⊆ {x}ᶜ := fun _ hy ↦ ne_of_lt hy
  filter_upwards [((hasDerivAt_iff_tendsto_slope.mp hd).mono_left
    (nhdsWithin_mono x hsub)).eventually (lt_mem_nhds hpos), self_mem_nhdsWithin] with y hq hy
  have hy_lt : y < x := hy; rw [slope_def_field] at hq; exact not_le.mp fun hge ↦
    not_le_of_gt hq (div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hge) (sub_nonpos.mpr hy_lt.le))
private lemma eventually_gt_nhdsGT_of_hasDerivAt_pos {f : ℝ → ℝ} {x d : ℝ}
    (hd : HasDerivAt f d x) (hpos : 0 < d) : ∀ᶠ y in 𝓝[>] x, f x < f y := by
  have hsub : Set.Ioi x ⊆ {x}ᶜ := fun _ hy ↦ ne_of_gt hy
  filter_upwards [((hasDerivAt_iff_tendsto_slope.mp hd).mono_left
    (nhdsWithin_mono x hsub)).eventually (lt_mem_nhds hpos), self_mem_nhdsWithin] with y hq hy
  have hy_gt : x < y := hy; rw [slope_def_field] at hq
  linarith [(div_pos_iff_of_pos_right (sub_pos.mpr hy_gt)).mp hq]
private lemma hasDerivAt_nonpos_of_lt_right {f : ℝ → ℝ} {x b d : ℝ} (hxb : x < b)
    (hd : HasDerivAt f d x) (h : ∀ y ∈ Set.Ioo x b, f y < f x) : d ≤ 0 := by
  refine not_lt.mp fun hpos ↦ ?_; have : (𝓝[>] x).NeBot := nhdsWithin_Ioi_neBot le_rfl
  obtain ⟨y, hgt, hy⟩ :=
    ((eventually_gt_nhdsGT_of_hasDerivAt_pos hd hpos).and (Ioo_mem_nhdsGT hxb)).exists
  linarith [h y hy]
private lemma forall_Ioo_of_near_right {P : ℝ → Prop} {s x₀ : ℝ} (hnear : ∀ᶠ y in 𝓝[<] x₀, P y)
    (hopen : ∀ y₁ ∈ Set.Ioo s x₀, P y₁ → ∀ᶠ y in 𝓝[<] y₁, P y)
    (hstep : ∀ y₁ ∈ Set.Ioo s x₀, (∀ y ∈ Set.Ioo y₁ x₀, P y) → P y₁) :
    ∀ y ∈ Set.Ioo s x₀, P y := by
  obtain ⟨u, hu_lt, hnear_u⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hnear; intro a ha; by_contra hna
  obtain ⟨b, hb1, hb2⟩ := exists_between (max_lt ha.2 hu_lt)
  have hab : a < b := (le_max_left _ _).trans_lt hb1
  have hb_near : ∀ y ∈ Set.Ico b x₀, P y :=
    fun y hy ↦ hnear_u ⟨((le_max_right _ _).trans_lt hb1).trans_le hy.1, hy.2⟩
  let Z := {y ∈ Set.Icc a b | ¬ P y}; have hZ_bdd : BddAbove Z := ⟨b, fun _ hy ↦ hy.1.2⟩
  have hZ_ne : Z.Nonempty := ⟨a, ⟨le_rfl, hab.le⟩, hna⟩
  have hy₁_ge : a ≤ sSup Z := le_csSup hZ_bdd ⟨⟨le_rfl, hab.le⟩, hna⟩
  have hy₁_Ioo : sSup Z ∈ Set.Ioo s x₀ :=
    ⟨ha.1.trans_le hy₁_ge, (csSup_le hZ_ne fun _ hy ↦ hy.1.2).trans_lt hb2⟩
  have hPy₁ : P (sSup Z) := hstep (sSup Z) hy₁_Ioo fun y hy ↦ (le_or_gt y b).elim
    (fun hyle ↦ Classical.byContradiction fun hny ↦
      not_le_of_gt hy.1 (le_csSup hZ_bdd ⟨⟨hy₁_ge.trans hy.1.le, hyle⟩, hny⟩))
    fun hygt ↦ hb_near y ⟨hygt.le, hy.2⟩
  obtain ⟨v, hv_lt, hv_sub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp (hopen (sSup Z) hy₁_Ioo hPy₁)
  obtain ⟨z, hz_mem, hz_gt⟩ := exists_lt_of_lt_csSup hZ_ne
    (max_lt (lt_of_le_of_ne hy₁_ge fun heq ↦ hna (heq ▸ hPy₁)) hv_lt)
  exact hz_mem.2 ((eq_or_lt_of_le (le_csSup hZ_bdd hz_mem)).elim (fun h ↦ h ▸ hPy₁)
    fun hlt ↦ hv_sub ⟨(le_max_right _ _).trans_lt hz_gt, hlt⟩)
private lemma lphOmega1_friedman_pos {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) :
    0 < lphOmega1 γ (friedmanSonicPoint γ) :=
  lphOmega1_def γ _ ▸ div_pos
    (lphW1_pos hγ1 hγ2 (farFieldSonicPoint_lt_friedmanSonicPoint hγ1 hγ2) le_rfl)
    (friedmanSonicPoint_pos hγ1 hγ2)
private lemma lt_friedmanSonicPoint_of_omega_gt_on_Ioo {γ y_star y₀ : ℝ}
    (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy_star : y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ)) (hy₀ : y₀ < y_star)
    (hω : ∀ y ∈ Set.Ioo y₀ y_star, (4 - 3 * γ) / 3 < lphLeftOmega γ y_star y) :
    y_star < friedmanSonicPoint γ := by
  refine lt_of_le_of_ne hy_star.2 fun heq ↦ ?_; subst heq
  have : (𝓝[<] (friedmanSonicPoint γ)).NeBot := nhdsWithin_Iio_neBot le_rfl
  obtain ⟨y, hlt, hy⟩ := ((eventually_lt_nhdsLT_of_hasDerivAt_pos
    (hasDerivAt_lphLeft_self hγ1 hγ2 hy_star).2 (lphOmega1_friedman_pos hγ1 hγ2)).and
    (Ioo_mem_nhdsLT hy₀)).exists
  rw [lphLeftOmega_self hγ1 hγ2, sonicOmega0_friedman hγ1 hγ2, friedmanOmega_def] at hlt
  linarith [hω y hy]
private lemma critTimeSet_friedman_eq_empty {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) :
    critTimeSet γ (friedmanSonicPoint γ) = ∅ := by
  ext y; simp only [mem_critTimeSet_iff, Set.mem_empty_iff_false, iff_false]
  exact fun ⟨hy, hω⟩ ↦ lt_irrefl _ (lt_friedmanSonicPoint_of_omega_gt_on_Ioo hγ1 hγ2
    ⟨(farFieldSonicPoint_lt_friedmanSonicPoint hγ1 hγ2).le, le_rfl⟩ hy.2 hω)
private lemma isEulerPoissonSolOn_friedman_subsonic {γ b : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hb : b ≤ friedmanSonicPoint γ) :
    IsEulerPoissonSolOn γ (Set.Ioo 0 b) (fun _ ↦ friedmanRho) (fun _ ↦ friedmanOmega γ) := by
  refine ((isClearedEulerPoissonSolOn_friedman (by linarith : γ ≠ 4 / 3)).mono
    (Set.subset_univ _)).to_nonSonic (fun _ hy ↦ hy.1.ne') fun y hy ↦ ?_
  have hsonic := isSonicPoint_iff.mp (isSonicPoint_friedman (by linarith) hγ2)
  rw [epG_def] at hsonic ⊢; have hy_lt : y < friedmanSonicPoint γ := hy.2.trans_le hb
  linarith [mul_lt_mul_of_pos_right (by nlinarith [hy.1, hy_lt] : y ^ 2 < friedmanSonicPoint γ ^ 2)
    (sq_pos_of_pos (friedmanOmega_pos hγ2))]
/-- At no $y_0 \in (s(y_*), y_*)$ can both $h(\rho(y_0), \omega(y_0)) = 0$ and
$\omega(y_0) = \frac{4 - 3\gamma}{3}$ occur (`\label{lemma:leftinvariants}`(i)). -/
theorem not_epH_zero_and_omega_friedman {γ y_star y₀ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy_star : y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ))
    (hy₀ : y₀ ∈ Set.Ioo (sonicTime γ y_star) y_star) :
    ¬ (epH γ (lphLeftRho γ y_star y₀) (lphLeftOmega γ y_star y₀) = 0 ∧
        lphLeftOmega γ y_star y₀ = (4 - 3 * γ) / 3) := by
  rintro ⟨hH0, hω0⟩
  have hωF : lphLeftOmega γ y_star y₀ = friedmanOmega γ := hω0.trans (friedmanOmega_def γ).symm
  have hρF : lphLeftRho γ y_star y₀ = friedmanRho := by
    rw [hωF] at hH0; exact ((epH_eq_zero_iff_eq_sonicDensityOfOmega (by linarith)
      (friedmanOmega_pos hγ2).ne').mp hH0).trans (sonicDensityOfOmega_friedman (by linarith))
  have hs_lt := sonicTime_lt_self hγ1 hγ2 hy_star
  have heq := eqOn_of_isEulerPoissonSolOn_isPreconnected isPreconnected_Ioo hy₀
    (isEulerPoissonSolOn_lphLeft hγ1 hγ2 hy_star)
    (isEulerPoissonSolOn_mono_sub (isEulerPoissonSolOn_friedman_subsonic hγ1 hγ2 hy_star.2)
      fun _ hy ↦ ⟨(sonicTime_nonneg hγ1 hγ2 hy_star).trans_lt hy.1, hy.2⟩) hρF hωF
  have := nhdsWithin_Ioo_right_neBot hs_lt
  have hc_ys : Tendsto (lphLeftOmega γ y_star) (𝓝[Set.Ioo (sonicTime γ y_star) y_star] y_star)
      (𝓝 (sonicOmega0 γ y_star)) := by
    rw [← lphLeftOmega_self hγ1 hγ2]
    exact ((continuousOn_lphLeftOmega_Ioc hγ1 hγ2 hy_star) y_star ⟨hs_lt, le_rfl⟩).mono
      fun _ hy ↦ ⟨hy.1, hy.2.le⟩
  have hω_ys : sonicOmega0 γ y_star = friedmanOmega γ := tendsto_nhds_unique hc_ys
    (tendsto_const_nhds.congr' (eventually_nhdsWithin_iff.mpr
      (Filter.Eventually.of_forall fun _ hy ↦ (heq.2 hy).symm)))
  have hys_eq : y_star = friedmanSonicPoint γ := by
    by_contra hne_ys
    have hgt := sonicOmega0_gt_friedman_of_lt hγ1 hγ2 ⟨hy_star.1, lt_of_le_of_ne hy_star.2 hne_ys⟩
    rw [← friedmanOmega_def] at hgt; linarith
  subst hys_eq; let y_F := friedmanSonicPoint γ
  have hIoc_eq : Set.EqOn (lphLeftOmega γ y_F) (fun _ ↦ friedmanOmega γ)
      (Set.Ioc (sonicTime γ y_F) y_F) := fun z hz ↦ (eq_or_lt_of_le hz.2).elim
    (fun h ↦ by rw [h]; exact (lphLeftOmega_self hγ1 hγ2).trans (sonicOmega0_friedman hγ1 hγ2))
    fun h ↦ heq.2 ⟨hz.1, h⟩
  have hd1 := (hasDerivAt_lphLeft_self hγ1 hγ2 hy_star).2.hasDerivWithinAt
    (s := Set.Ioc (sonicTime γ y_F) y_F)
  have hd2 := (hasDerivWithinAt_const y_F (Set.Ioc (sonicTime γ y_F) y_F) (friedmanOmega γ)).congr
    hIoc_eq (hIoc_eq ⟨hs_lt, le_rfl⟩)
  have hud := uniqueDiffOn_Ioc (sonicTime γ y_F) y_F y_F ⟨hs_lt, le_rfl⟩
  linarith [(hd1.derivWithin hud).symm.trans (hd2.derivWithin hud), lphOmega1_friedman_pos hγ1 hγ2]
private lemma epH_lphLeft_continuousOn {γ y_star : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy_star : y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ)) :
    ContinuousOn (fun y ↦ epH γ (lphLeftRho γ y_star y) (lphLeftOmega γ y_star y))
      (Set.Ioc (sonicTime γ y_star) y_star) := by
  have hρc := continuousOn_lphLeftRho_Ioc hγ1 hγ2 hy_star
  have hωc := continuousOn_lphLeftOmega_Ioc hγ1 hγ2 hy_star
  exact ((((continuousOn_const.mul (hωc.pow 2)).add (continuousOn_const.mul hωc)).add
    continuousOn_const).sub ((continuousOn_const.mul hρc).mul hωc)).congr fun y _ ↦ epH_def γ _ _
private lemma deriv_lphLeftRho_neg_iff {γ y_star y : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy_star : y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ))
    (hy : y ∈ Set.Ioo (sonicTime γ y_star) y_star) :
    deriv (lphLeftRho γ y_star) y < 0 ↔
      epH γ (lphLeftRho γ y_star y) (lphLeftOmega γ y_star y) < 0 := by
  rw [(hasDerivAt_of_isEulerPoissonSolOn_nhds (isEulerPoissonSolOn_lphLeft hγ1 hγ2 hy_star)
    (Ioo_mem_nhds hy.1 hy.2)).1.deriv, epRhoRHS_def]
  have hy_pos : 0 < y := (sonicTime_nonneg hγ1 hγ2 hy_star).trans_lt hy.1
  have hρ_pos := lphLeftRho_pos hγ1 hγ2 hy_star ⟨hy.1, hy.2.le⟩
  have hG_pos := isSubsonicOn_lphLeft hγ1 hγ2 hy_star y hy
  exact ⟨fun h ↦ not_le.mp fun hge ↦ not_le_of_gt h (by positivity),
    fun h ↦ div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos hy_pos hρ_pos) h) hG_pos⟩
/-- Invariant-region behavior to the left of $y_0$ when $h(\rho(y_0), \omega(y_0)) = 0$
(`\label{lemma:leftinvariants}`(ii)). -/
theorem lphLeftOmega_inf_gt_friedman_of_epH_zero {γ y_star y₀ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy_star : y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ))
    (hy₀ : y₀ ∈ Set.Ioo (sonicTime γ y_star) y_star)
    (hinv : ∀ y ∈ Set.Ioo y₀ y_star,
      epH γ (lphLeftRho γ y_star y) (lphLeftOmega γ y_star y) < 0 ∧
        (4 - 3 * γ) / 3 < lphLeftOmega γ y_star y)
    (hH0 : epH γ (lphLeftRho γ y_star y₀) (lphLeftOmega γ y_star y₀) = 0) :
    (4 - 3 * γ) / 3 < lphLeftOmega γ y_star y₀ ∧
      sonicDensityMinOmega γ < lphLeftOmega γ y_star y₀ ∧
      (∀ y ∈ Set.Ioo (sonicTime γ y_star) y₀,
        0 < epH γ (lphLeftRho γ y_star y) (lphLeftOmega γ y_star y) ∧
          lphLeftOmega γ y_star y₀ < lphLeftOmega γ y_star y) ∧
      BddBelow (lphLeftOmega γ y_star '' Set.Ioo (sonicTime γ y_star) y_star) ∧
      (4 - 3 * γ) / 3 < sInf (lphLeftOmega γ y_star '' Set.Ioo (sonicTime γ y_star) y_star) := by
  let ρ := lphLeftRho γ y_star; let ω := lphLeftOmega γ y_star; let H := fun y ↦ epH γ (ρ y) (ω y)
  have hsol := isEulerPoissonSolOn_lphLeft hγ1 hγ2 hy_star
  have hnhds₀ : Set.Ioo (sonicTime γ y_star) y_star ∈ 𝓝 y₀ := Ioo_mem_nhds hy₀.1 hy₀.2
  have hω_ge := ge_of_continuousAt_of_ge_on_Ioo
    ((continuousOn_lphLeftOmega_Ioc hγ1 hγ2 hy_star).continuousAt (Ioc_mem_nhds hy₀.1 hy₀.2))
    hy₀.2 fun z hz ↦ (hinv z hz).2.le
  have hω_gt_F : (4 - 3 * γ) / 3 < ω y₀ := lt_of_le_of_ne hω_ge fun heq ↦
    not_epH_zero_and_omega_friedman hγ1 hγ2 hy_star hy₀ ⟨hH0, heq.symm⟩
  have hω₀_pos : 0 < ω y₀ := (div_pos (by linarith) (by norm_num)).trans hω_gt_F
  have hy₀_pos : 0 < y₀ := (sonicTime_nonneg hγ1 hγ2 hy_star).trans_lt hy₀.1
  have hdH₀ := hasDerivAt_epH_expanded hsol hnhds₀ hω₀_pos.ne'
  have hdH₀_le := hasDerivAt_nonpos_of_lt_right hy₀.2 hdH₀
    fun y hy ↦ (hinv y hy).1.trans_eq hH0.symm
  have hfac_neg : (4 - 3 * γ - 3 * ω y₀) / (y₀ * ω y₀) < 0 :=
    div_neg_of_neg_of_pos (by linarith) (mul_pos hy₀_pos hω₀_pos)
  rw [hH0, add_zero, mul_zero, zero_mul, zero_div, sub_zero] at hdH₀_le
  have hsq_ge : 0 ≤ 2 * ω y₀ ^ 2 - (γ - 1) * (2 - γ) :=
    not_lt.mp fun hlt ↦ not_lt_of_ge hdH₀_le (mul_pos_of_neg_of_neg hlt hfac_neg)
  have hsq_ne : 2 * ω y₀ ^ 2 - (γ - 1) * (2 - γ) ≠ 0 := fun hsq0 ↦ by
    have hdH_zero : HasDerivAt H 0 y₀ := hdH₀.congr_deriv (by rw [hH0, hsq0]; ring)
    let A := fun z ↦ 2 * ω z ^ 2 - (γ - 1) * (2 - γ) + H z
    have hd_pt := hasDerivAt_of_isEulerPoissonSolOn_nhds hsol hnhds₀
    have hdω2 : HasDerivAt (fun z ↦ ω z ^ 2) (2 * ω y₀ * epOmegaRHS γ y₀ (ρ y₀) (ω y₀)) y₀ :=
      ((hd_pt.2.fun_mul hd_pt.2).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ sq _)).congr_deriv (by ring)
    have hdA : HasDerivAt A (4 * ω y₀ * epOmegaRHS γ y₀ (ρ y₀) (ω y₀)) y₀ :=
      (((hdω2.const_mul 2).sub_const ((γ - 1) * (2 - γ))).add hdH_zero).congr_deriv (by ring)
    have hω'_neg : epOmegaRHS γ y₀ (ρ y₀) (ω y₀) < 0 := by
      rw [epOmegaRHS_def, hH0, mul_zero, zero_div, sub_zero]
      exact div_neg_of_neg_of_pos (by linarith) hy₀_pos
    have hdA_neg : 4 * ω y₀ * epOmegaRHS γ y₀ (ρ y₀) (ω y₀) < 0 :=
      mul_neg_of_pos_of_neg (by positivity) hω'_neg
    have hAy₀ : A y₀ = 0 := by dsimp [A, H]; rw [hsq0, hH0, add_zero]
    obtain ⟨u, hu_gt, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
      ((eventually_gt_nhdsGT_of_hasDerivAt_pos hdA.neg (neg_pos.mpr hdA_neg)).and
        (Ioo_mem_nhdsGT hy₀.2))
    obtain ⟨y₁, hy₁_gt, hy₁_lt⟩ := exists_between hu_gt
    have hy₁_ys : y₁ < y_star := (hsub ⟨hy₁_gt, hy₁_lt⟩).2.2
    have hH_mono : StrictMonoOn H (Set.Icc y₀ y₁) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc y₀ y₁) ((epH_lphLeft_continuousOn hγ1 hγ2
        hy_star).mono fun _ (hz : _ ∈ Set.Icc y₀ y₁) ↦
          ⟨hy₀.1.trans_le hz.1, hz.2.trans hy₁_ys.le⟩) fun z hz ↦ ?_
      rw [interior_Icc] at hz; have hz_sub := hsub ⟨hz.1, hz.2.trans hy₁_lt⟩
      have hAz_neg : A z < 0 := by have h1 : -A y₀ < -A z := hz_sub.1; linarith
      have hz_Ioo : z ∈ Set.Ioo (sonicTime γ y_star) y_star := ⟨hy₀.1.trans hz.1, hz_sub.2.2⟩
      have hz_pos : 0 < z := hy₀_pos.trans hz.1; have hωz_F := (hinv z hz_sub.2).2
      have hωz_pos : 0 < ω z := (div_pos (by linarith) (by norm_num)).trans hωz_F
      have hHz_neg : H z < 0 := (hinv z hz_sub.2).1; have hγ_sub : 0 < γ - 1 := sub_pos.mpr hγ1
      have hGz_pos := isSubsonicOn_lphLeft hγ1 hγ2 hy_star z hz_Ioo
      rw [(hasDerivAt_epH_expanded hsol (Ioo_mem_nhds hz_Ioo.1 hz_Ioo.2) hωz_pos.ne').deriv]
      have ht1 : 0 < A z * ((4 - 3 * γ - 3 * ω z) / (z * ω z)) :=
        mul_pos_of_neg_of_neg hAz_neg (div_neg_of_neg_of_pos (by linarith) (mul_pos hz_pos hωz_pos))
      have ht2 : z * H z * (4 * ω z ^ 2 + (γ - 1) * ω z) / epG γ z (ρ z) (ω z) < 0 :=
        div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hz_pos hHz_neg)
          (by positivity)) hGz_pos
      dsimp [A, H] at ht1 ht2; linarith
    have hlt := hH_mono ⟨le_rfl, hy₁_gt.le⟩ ⟨hy₁_gt.le, le_rfl⟩ hy₁_gt
    dsimp [H] at hlt; linarith [(hinv y₁ ⟨hy₁_gt, hy₁_ys⟩).1, hH0]
  have hω_gt_min : sonicDensityMinOmega γ < ω y₀ := by
    rw [sonicDensityMinOmega_def, Real.sqrt_lt' hω₀_pos]
    linarith [lt_of_le_of_ne hsq_ge hsq_ne.symm]
  have hdH_zero_neg : ∀ z ∈ Set.Ioo (sonicTime γ y_star) y_star,
      H z = 0 → (4 - 3 * γ) / 3 < ω z → sonicDensityMinOmega γ < ω z →
      ∃ d < 0, HasDerivAt H d z := fun z hz hHz hF hM ↦ by
    have hωz_pos : 0 < ω z := (div_pos (by linarith) (by norm_num)).trans hF
    have hz_pos : 0 < z := (sonicTime_nonneg hγ1 hγ2 hy_star).trans_lt hz.1
    have hsq := (Real.sqrt_lt' hωz_pos).mp (sonicDensityMinOmega_def γ ▸ hM)
    refine ⟨_, ?_, hasDerivAt_epH_expanded hsol (Ioo_mem_nhds hz.1 hz.2) hωz_pos.ne'⟩
    dsimp [H] at hHz; rw [hHz, add_zero, mul_zero, zero_mul, zero_div, sub_zero]
    exact mul_neg_of_pos_of_neg (by linarith)
      (div_neg_of_neg_of_pos (by linarith) (mul_pos hz_pos hωz_pos))
  obtain ⟨d₀, hd₀_neg, hdH₀'⟩ := hdH_zero_neg y₀ hy₀ hH0 hω_gt_F hω_gt_min
  have hdω₀ := (hasDerivAt_of_isEulerPoissonSolOn_nhds hsol hnhds₀).2
  have hdω₀_neg : epOmegaRHS γ y₀ (ρ y₀) (ω y₀) < 0 := by
    rw [epOmegaRHS_def, hH0, mul_zero, zero_div, sub_zero]
    exact div_neg_of_neg_of_pos (by linarith) hy₀_pos
  have hnear : ∀ᶠ y in 𝓝[<] y₀, 0 < H y ∧ ω y₀ < ω y := by
    filter_upwards [eventually_lt_nhdsLT_of_hasDerivAt_pos hdH₀'.neg (neg_pos.mpr hd₀_neg),
      eventually_lt_nhdsLT_of_hasDerivAt_pos hdω₀.neg (neg_pos.mpr hdω₀_neg)] with y h1 h2
    exact ⟨by linarith [neg_lt_neg_iff.mp h1, hH0], neg_lt_neg_iff.mp h2⟩
  have hleft : ∀ y ∈ Set.Ioo (sonicTime γ y_star) y₀, 0 < H y ∧ ω y₀ < ω y := by
    refine forall_Ioo_of_near_right hnear (fun y₁ hy₁ ⟨h1, h2⟩ ↦ ?_) (fun y₁ hy₁ hgood ↦ ?_)
    · have hmem := Ioc_mem_nhds hy₁.1 (hy₁.2.trans hy₀.2)
      exact ((((epH_lphLeft_continuousOn hγ1 hγ2 hy_star).continuousAt hmem).eventually
        (lt_mem_nhds h1)).and (((continuousOn_lphLeftOmega_Ioc hγ1 hγ2 hy_star).continuousAt
          hmem).eventually (lt_mem_nhds h2))).filter_mono nhdsWithin_le_nhds
    · have hy₁_Ioo : y₁ ∈ Set.Ioo (sonicTime γ y_star) y_star := ⟨hy₁.1, hy₁.2.trans hy₀.2⟩
      have hω_anti : StrictAntiOn ω (Set.Icc y₁ y₀) := by
        refine strictAntiOn_of_deriv_neg (convex_Icc y₁ y₀) ((continuousOn_lphLeftOmega_Ioc hγ1 hγ2
          hy_star).mono fun _ (hz : _ ∈ Set.Icc y₁ y₀) ↦
            ⟨hy₁.1.trans_le hz.1, hz.2.trans hy₀.2.le⟩) fun z hz ↦ ?_
        rw [interior_Icc] at hz; obtain ⟨hHz, hωz⟩ := hgood z hz
        have hz_Ioo : z ∈ Set.Ioo (sonicTime γ y_star) y_star :=
          ⟨hy₁.1.trans hz.1, hz.2.trans hy₀.2⟩
        have hz_pos : 0 < z := (sonicTime_nonneg hγ1 hγ2 hy_star).trans_lt hz_Ioo.1
        have hωz_F := hω_gt_F.trans hωz; have hωz_pos := hω₀_pos.trans hωz
        have hGz_pos := isSubsonicOn_lphLeft hγ1 hγ2 hy_star z hz_Ioo
        rw [(hasDerivAt_of_isEulerPoissonSolOn_nhds hsol (Ioo_mem_nhds hz_Ioo.1 hz_Ioo.2)).2.deriv,
          epOmegaRHS_def]
        have ht1 : (4 - 3 * γ - 3 * ω z) / z < 0 := div_neg_of_neg_of_pos (by linarith) hz_pos
        have ht2 : 0 < z * ω z * H z / epG γ z (ρ z) (ω z) := by positivity
        dsimp [H] at ht2; linarith
      have hω_y₁_gt : ω y₀ < ω y₁ := hω_anti ⟨le_rfl, hy₁.2.le⟩ ⟨hy₁.2.le, le_rfl⟩ hy₁.2
      have hHy₁_ge : 0 ≤ H y₁ := ge_of_continuousAt_of_ge_on_Ioo (f := H)
        ((epH_lphLeft_continuousOn hγ1 hγ2 hy_star).continuousAt (Ioc_mem_nhds hy₁_Ioo.1 hy₁_Ioo.2))
        hy₁.2 fun z hz ↦ (hgood z hz).1.le
      refine ⟨lt_of_le_of_ne hHy₁_ge fun h0 ↦ ?_, hω_y₁_gt⟩
      obtain ⟨d₁, hd₁_neg, hdHy₁⟩ := hdH_zero_neg y₁ hy₁_Ioo h0.symm
        (hω_gt_F.trans hω_y₁_gt) (hω_gt_min.trans hω_y₁_gt)
      linarith [hasDerivAt_nonpos_of_lt_right hy₁.2 hdHy₁.neg
        fun y hy ↦ neg_lt_neg ((hgood y hy).1.trans_eq' h0)]
  have hys_lt := lt_friedmanSonicPoint_of_omega_gt_on_Ioo hγ1 hγ2 hy_star hy₀.2 fun y hy ↦
    (hinv y hy).2
  have hIcc_gt : ∀ y ∈ Set.Icc y₀ y_star, (4 - 3 * γ) / 3 < ω y := fun y hy ↦
    (eq_or_lt_of_le hy.1).elim (fun h ↦ h ▸ hω_gt_F) fun hgt ↦
      (eq_or_lt_of_le hy.2).elim (fun h ↦ by
        dsimp [ω]; rw [h, lphLeftOmega_self hγ1 hγ2]
        exact sonicOmega0_gt_friedman_of_lt hγ1 hγ2 ⟨hy_star.1, hys_lt⟩)
        fun hlt ↦ (hinv y ⟨hgt, hlt⟩).2
  obtain ⟨y_m, hy_m, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨y₀, le_rfl, hy₀.2.le⟩
    ((continuousOn_lphLeftOmega_Ioc hγ1 hγ2 hy_star).mono
      fun _ (hy : _ ∈ Set.Icc y₀ y_star) ↦ ⟨hy₀.1.trans_le hy.1, hy.2⟩)
  have hlb : ∀ x ∈ ω '' Set.Ioo (sonicTime γ y_star) y_star, ω y_m ≤ x := by
    rintro _ ⟨y, hy, rfl⟩; exact (lt_or_ge y y₀).elim
      (fun hlt ↦ (hmin ⟨le_rfl, hy₀.2.le⟩).trans (hleft y ⟨hy.1, hlt⟩).2.le)
      fun hge ↦ hmin ⟨hge, hy.2.le⟩
  exact ⟨hω_gt_F, hω_gt_min, hleft, ⟨ω y_m, hlb⟩,
    (hIcc_gt y_m hy_m).trans_le (le_csInf ⟨ω y₀, y₀, hy₀, rfl⟩ hlb)⟩
private lemma eventually_epH_neg_near_sonic {γ y_star : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy_star : y_star ∈ Set.Ico (farFieldSonicPoint γ) (friedmanSonicPoint γ)) :
    ∀ᶠ y in 𝓝[<] y_star, epH γ (lphLeftRho γ y_star y) (lphLeftOmega γ y_star y) < 0 := by
  have hy_Icc : y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ) :=
    ⟨hy_star.1, hy_star.2.le⟩
  have hν := lphNu_pos hγ1 hγ2; have hcont_dρ := ((analyticOnNhd_lphLocalRho hγ1 hγ2 hy_Icc) y_star
    ⟨by linarith, by linarith⟩).deriv.continuousAt
  have hdρ_neg := (deriv_lphLocalRho_self hγ1 hγ2 hy_Icc).trans_lt (lphRho1_neg hγ1 hγ2 hy_Icc)
  filter_upwards [(hcont_dρ.eventually (gt_mem_nhds hdρ_neg)).filter_mono nhdsWithin_le_nhds,
    Ioo_mem_nhdsLT (sonicTime_lt_self hγ1 hγ2 hy_Icc),
    Ioo_mem_nhdsLT (by linarith : y_star - 2 * lphNu γ < y_star)] with y hdρ hy_Ioo hy_loc
  refine (deriv_lphLeftRho_neg_iff hγ1 hγ2 hy_Icc hy_Ioo).mp ?_
  rwa [(Filter.eventuallyEq_of_mem (Ioo_mem_nhds hy_loc.1 (hy_loc.2.trans (by linarith)))
    (eqOn_lphLeft_lphLocal γ y_star).1).deriv_eq]
/-- For $y_* \in [y_f, y_F) \setminus \mathcal{X}$, $h(\rho, \omega) < 0$ on $(y_c(y_*), y_*)$. -/
theorem epH_lphLeft_neg_on_critTime_of_not_mem_sonicSetX {γ y_star : ℝ}
    (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy_star : y_star ∈ Set.Ico (farFieldSonicPoint γ) (friedmanSonicPoint γ))
    (hnotX : y_star ∉ sonicSetX γ) :
    ∀ y ∈ Set.Ioo (critTime γ y_star) y_star,
      epH γ (lphLeftRho γ y_star y) (lphLeftOmega γ y_star y) < 0 := by
  have hy_Icc : y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ) :=
    ⟨hy_star.1, hy_star.2.le⟩
  have hs_le := sonicTime_le_critTime hγ1 hγ2 hy_star
  refine forall_Ioo_of_near_right (eventually_epH_neg_near_sonic hγ1 hγ2 hy_star)
    (fun y₀ hy₀ hneg ↦ (((epH_lphLeft_continuousOn hγ1 hγ2 hy_Icc).continuousAt
      (Ioc_mem_nhds (hs_le.trans_lt hy₀.1) hy₀.2)).eventually
        (gt_mem_nhds hneg)).filter_mono nhdsWithin_le_nhds) fun y₀ hy₀ hneg ↦ ?_
  have hy₀_Ioo : y₀ ∈ Set.Ioo (sonicTime γ y_star) y_star := ⟨hs_le.trans_lt hy₀.1, hy₀.2⟩
  have hle := le_of_continuousAt_of_le_on_Ioo
    (f := fun y ↦ epH γ (lphLeftRho γ y_star y) (lphLeftOmega γ y_star y))
    ((epH_lphLeft_continuousOn hγ1 hγ2 hy_Icc).continuousAt (Ioc_mem_nhds hy₀_Ioo.1 hy₀_Ioo.2))
    hy₀.2 fun z hz ↦ (hneg z hz).le
  refine lt_of_le_of_ne hle fun h0 ↦ ?_
  obtain ⟨_, _, _, hbdd, hsInf⟩ := lphLeftOmega_inf_gt_friedman_of_epH_zero hγ1 hγ2 hy_Icc hy₀_Ioo
    (fun y hy ↦ ⟨hneg y hy, lphLeftOmega_gt_friedman_of_gt_critTime hγ1 hγ2 hy_star
      ⟨hy₀.1.trans hy.1, hy.2⟩⟩) h0
  exact hnotX ⟨hy_star, hbdd, hsInf⟩
/-- If $\inf_{(s(y_*), y_*)} \omega \le \frac{4 - 3\gamma}{3}$, then $h < 0$ on $(y_c, y_*)$. -/
theorem epH_lphLeft_neg_on_critTime_of_sInf_le {γ y_star : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy_star : y_star ∈ Set.Ico (farFieldSonicPoint γ) (friedmanSonicPoint γ))
    (hsInf : sInf (lphLeftOmega γ y_star '' Set.Ioo (sonicTime γ y_star) y_star) ≤
      (4 - 3 * γ) / 3) :
    ∀ y ∈ Set.Ioo (critTime γ y_star) y_star,
      epH γ (lphLeftRho γ y_star y) (lphLeftOmega γ y_star y) < 0 :=
  epH_lphLeft_neg_on_critTime_of_not_mem_sonicSetX hγ1 hγ2 hy_star fun hX ↦ by linarith [hX.2.2]
/-- For $y_* \in \mathcal{Y} \cup \mathcal{Z}$, $h(\rho, \omega) < 0$ on $(y_c(y_*), y_*)$. -/
theorem epH_lphLeft_neg_on_critTime_of_mem_sonicSetY_or_Z {γ y_star : ℝ}
    (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) (hmem : y_star ∈ sonicSetY γ ∪ sonicSetZ γ) :
    ∀ y ∈ Set.Ioo (critTime γ y_star) y_star,
      epH γ (lphLeftRho γ y_star y) (lphLeftOmega γ y_star y) < 0 := by
  rcases sonicSet_partition hγ1 hγ2 with ⟨hdXY, hdXZ, _, _⟩; exact hmem.elim
    (fun hY ↦ epH_lphLeft_neg_on_critTime_of_not_mem_sonicSetX hγ1 hγ2 hY.1
      fun hX ↦ Set.disjoint_left.mp hdXY hX hY)
    fun hZ ↦ epH_lphLeft_neg_on_critTime_of_not_mem_sonicSetX hγ1 hγ2 hZ.1
      fun hX ↦ Set.disjoint_left.mp hdXZ hX hZ
/-- Strict negativity $\rho'(y; y_*) < 0$ on $(y_c(y_*), y_*]$ outside $\mathcal{X}$. -/
theorem deriv_lphLeftRho_neg_on_critTime_Ioc {γ y_star : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy_star : y_star ∈ Set.Ico (farFieldSonicPoint γ) (friedmanSonicPoint γ))
    (hnotX : y_star ∉ sonicSetX γ) :
    ∀ y ∈ Set.Ioc (critTime γ y_star) y_star, deriv (lphLeftRho γ y_star) y < 0 := by
  have hy_Icc : y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ) :=
    ⟨hy_star.1, hy_star.2.le⟩
  exact fun y hy ↦ (eq_or_lt_of_le hy.2).elim
    (fun h ↦ h ▸ (deriv_lphLeftRho_self hγ1 hγ2 hy_Icc).trans_lt (lphRho1_neg hγ1 hγ2 hy_Icc))
    fun hlt ↦ (deriv_lphLeftRho_neg_iff hγ1 hγ2 hy_Icc
      ⟨(sonicTime_le_critTime hγ1 hγ2 hy_star).trans_lt hy.1, hlt⟩).mpr
      (epH_lphLeft_neg_on_critTime_of_not_mem_sonicSetX hγ1 hγ2 hy_star hnotX y ⟨hy.1, hlt⟩)
/-- For $y_* \in \mathcal{Y}$, $h(\rho, \omega) < 0$ holds on $[y_c(y_*), y_*)$. -/
theorem epH_lphLeft_neg_on_critTime_Ico_of_mem_sonicSetY {γ y_star : ℝ}
    (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) (hY : y_star ∈ sonicSetY γ) :
    ∀ y ∈ Set.Ico (critTime γ y_star) y_star,
      epH γ (lphLeftRho γ y_star y) (lphLeftOmega γ y_star y) < 0 := by
  obtain ⟨hy_star, hs_lt_yc⟩ := (mem_sonicSetY_iff_sonicTime_lt_critTime hγ1 hγ2).mp hY
  have hy_Icc : y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ) :=
    ⟨hy_star.1, hy_star.2.le⟩
  intro y hy; refine (eq_or_lt_of_le hy.1).elim (fun h ↦ h ▸ ?_) fun hgt ↦
    epH_lphLeft_neg_on_critTime_of_mem_sonicSetY_or_Z hγ1 hγ2 (Or.inl hY) y ⟨hgt, hy.2⟩
  have hyc_lt := critTime_lt_self hγ1 hγ2 hy_star
  have hle := le_of_continuousAt_of_le_on_Ioo
    (f := fun z ↦ epH γ (lphLeftRho γ y_star z) (lphLeftOmega γ y_star z))
    ((epH_lphLeft_continuousOn hγ1 hγ2 hy_Icc).continuousAt (Ioc_mem_nhds hs_lt_yc hyc_lt)) hyc_lt
    fun z hz ↦ (epH_lphLeft_neg_on_critTime_of_mem_sonicSetY_or_Z hγ1 hγ2 (Or.inl hY) z hz).le
  exact lt_of_le_of_ne hle fun h0 ↦ not_epH_zero_and_omega_friedman hγ1 hγ2 hy_Icc
    ⟨hs_lt_yc, hyc_lt⟩ ⟨h0, lphLeftOmega_critTime_eq hγ1 hγ2 hy_star hs_lt_yc⟩
/-- For $y_* \in \mathcal{Y}$, $\rho'(y; y_*) < 0$ holds throughout $[y_c(y_*), y_*]$. -/
theorem deriv_lphLeftRho_neg_on_critTime_Icc_of_mem_sonicSetY {γ y_star : ℝ}
    (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) (hY : y_star ∈ sonicSetY γ) :
    ∀ y ∈ Set.Icc (critTime γ y_star) y_star, deriv (lphLeftRho γ y_star) y < 0 := by
  obtain ⟨hy_star, hs_lt_yc⟩ := (mem_sonicSetY_iff_sonicTime_lt_critTime hγ1 hγ2).mp hY
  exact fun y hy ↦ (eq_or_lt_of_le hy.1).elim
    (fun h ↦ h ▸ (deriv_lphLeftRho_neg_iff hγ1 hγ2 ⟨hy_star.1, hy_star.2.le⟩
      ⟨hs_lt_yc, critTime_lt_self hγ1 hγ2 hy_star⟩).mpr
      (epH_lphLeft_neg_on_critTime_Ico_of_mem_sonicSetY hγ1 hγ2 hY _
        ⟨le_rfl, critTime_lt_self hγ1 hγ2 hy_star⟩))
    fun hgt ↦ deriv_lphLeftRho_neg_on_critTime_Ioc hγ1 hγ2 hy_star
      (fun hX ↦ Set.disjoint_left.mp (sonicSet_partition hγ1 hγ2).1 hX hY) y ⟨hgt, hy.2⟩
/-- For $y_* \in \mathcal{Y}$, $\omega'(y_c(y_*); y_*) > 0$. -/
theorem deriv_lphLeftOmega_critTime_pos {γ y_star : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hY : y_star ∈ sonicSetY γ) : 0 < deriv (lphLeftOmega γ y_star) (critTime γ y_star) := by
  obtain ⟨hy_star, hs_lt_yc⟩ := (mem_sonicSetY_iff_sonicTime_lt_critTime hγ1 hγ2).mp hY
  have hy_Icc : y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ) :=
    ⟨hy_star.1, hy_star.2.le⟩
  let y_c := critTime γ y_star; have hyc_Ioo : y_c ∈ Set.Ioo (sonicTime γ y_star) y_star :=
    ⟨hs_lt_yc, critTime_lt_self hγ1 hγ2 hy_star⟩
  rw [(hasDerivAt_of_isEulerPoissonSolOn_nhds (isEulerPoissonSolOn_lphLeft hγ1 hγ2 hy_Icc)
    (Ioo_mem_nhds hyc_Ioo.1 hyc_Ioo.2)).2.deriv, epOmegaRHS_def]
  have hω_eq := lphLeftOmega_critTime_eq hγ1 hγ2 hy_star hs_lt_yc
  have hy_pos : 0 < y_c := (sonicTime_nonneg hγ1 hγ2 hy_Icc).trans_lt hyc_Ioo.1
  have hω_pos : 0 < lphLeftOmega γ y_star y_c := by rw [hω_eq]; linarith
  have hfirst : (4 - 3 * γ - 3 * lphLeftOmega γ y_star y_c) / y_c = 0 := by rw [hω_eq]; ring
  linarith [div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos hy_pos hω_pos)
    (epH_lphLeft_neg_on_critTime_Ico_of_mem_sonicSetY hγ1 hγ2 hY y_c ⟨le_rfl, hyc_Ioo.2⟩))
    (isSubsonicOn_lphLeft hγ1 hγ2 hy_Icc y_c hyc_Ioo)]
/-- If $y_* \in [y_f, y_F] \setminus \mathcal{Y}$ and $y_c(y_*) = s(y_*) > 0$, then
$\limsup_{y \searrow s(y_*)} \omega(y; y_*) > \frac{4 - 3\gamma}{3}$. -/
theorem friedmanOmega_lt_limsup_lphLeftOmega_at_sonicTime {γ y_star : ℝ}
    (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy_star : y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ) \ sonicSetY γ)
    (hyc_eq : critTime γ y_star = sonicTime γ y_star) (hs_pos : 0 < sonicTime γ y_star) :
    (4 - 3 * γ) / 3 < Filter.limsup (lphLeftOmega γ y_star) (𝓝[>] (sonicTime γ y_star)) := by
  have hy_lt_F : y_star < friedmanSonicPoint γ := lt_of_le_of_ne hy_star.1.2 fun heq ↦ by
    subst heq; have h0 : critTime γ (friedmanSonicPoint γ) = 0 := by
      rw [critTime_def, critTimeSet_friedman_eq_empty hγ1 hγ2, Real.sInf_empty]
    linarith
  have hy_Ico : y_star ∈ Set.Ico (farFieldSonicPoint γ) (friedmanSonicPoint γ) :=
    ⟨hy_star.1.1, hy_lt_F⟩
  let s₀ := sonicTime γ y_star; have hs_lt := sonicTime_lt_self hγ1 hγ2 hy_star.1
  have : (𝓝[>] s₀).NeBot := nhdsWithin_Ioi_neBot le_rfl; let α : ℝ := (4 - 3 * γ) / (γ - 1) + 1
  obtain ⟨C_ap, hC_ap, hap⟩ :=
    exists_lphLeft_apriori_bounds hγ1 hγ2 (α := α) (by dsimp [α]; linarith)
  let M : ℝ := C_ap / s₀ ^ (3 + α) +
    Real.sqrt γ * C_ap ^ ((γ - 1) / 2) / s₀ ^ (1 + (3 + α) * (γ - 1) / 2) + 1
  have h3α : 0 ≤ 3 + α := by
    have : 0 ≤ (4 - 3 * γ) / (γ - 1) := div_nonneg (by linarith) (by linarith); dsimp [α]; linarith
  have hpow_exp : 0 ≤ 1 + (3 + α) * (γ - 1) / 2 :=
    add_nonneg zero_le_one (div_nonneg (mul_nonneg h3α (by linarith)) zero_le_two)
  have hbdd : Filter.IsBoundedUnder (· ≤ ·) (𝓝[>] s₀) (lphLeftOmega γ y_star) := by
    refine ⟨M, eventually_map.mpr ?_⟩; filter_upwards [Ioo_mem_nhdsGT hs_lt] with y hy
    have hd2 := div_le_div_of_nonneg_left (by positivity : 0 ≤ Real.sqrt γ * C_ap ^ ((γ - 1) / 2))
      (Real.rpow_pos_of_pos hs_pos _) (Real.rpow_le_rpow hs_pos.le hy.1.le hpow_exp)
    have : 0 ≤ C_ap / s₀ ^ (3 + α) := by positivity
    exact (le_abs_self _).trans ((hap y_star hy_star.1 y hy).2.trans
      (hd2.trans (by dsimp [M]; linarith)))
  by_contra hle_lim; push Not at hle_lim
  have hnotX : y_star ∉ sonicSetX γ := fun hX ↦ by
    have hlb_ev : ∀ᶠ y in 𝓝[>] s₀,
        sInf (lphLeftOmega γ y_star '' Set.Ioo s₀ y_star) ≤ lphLeftOmega γ y_star y := by
      filter_upwards [Ioo_mem_nhdsGT hs_lt] with y hy; exact csInf_le hX.2.1 ⟨y, hy, rfl⟩
    linarith [le_limsup_of_frequently_le hlb_ev.frequently hbdd, hX.2.2]
  have hdρ_neg := deriv_lphLeftRho_neg_on_critTime_Ioc hγ1 hγ2 hy_Ico hnotX; rw [hyc_eq] at hdρ_neg
  have hρ_anti : StrictAntiOn (lphLeftRho γ y_star) (Set.Ioc s₀ y_star) :=
    strictAntiOn_of_deriv_neg (convex_Ioc s₀ y_star) (continuousOn_lphLeftRho_Ioc hγ1 hγ2 hy_star.1)
      fun y hy ↦ by rw [interior_Ioc] at hy; exact hdρ_neg y ⟨hy.1, hy.2.le⟩
  have hω0_gt := sonicOmega0_gt_friedman_of_lt hγ1 hγ2 hy_Ico
  let ω_mid := (sonicOmega0 γ y_star + (4 - 3 * γ) / 3) / 2
  have hmid_gt : (4 - 3 * γ) / 3 < ω_mid := by dsimp [ω_mid]; linarith
  have hmid_lt : ω_mid < sonicOmega0 γ y_star := by dsimp [ω_mid]; linarith
  obtain ⟨u, hu_gt, hsub_u⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (eventually_lt_of_limsup_lt (hle_lim.trans_lt hmid_gt) hbdd)
  let b := min u (y_star - lphNu γ); have hb_le_nu : b ≤ y_star - lphNu γ := min_le_right _ _
  have hb_gt : s₀ < b := lt_min hu_gt (sonicTime_lt_sub_lphNu hγ1 hγ2 hy_star.1)
  have hys_pos : 0 < y_star := lt_of_lt_of_le (farFieldSonicPoint_pos hγ1 hγ2) hy_star.1.1
  have hω_mid_pos : 0 < ω_mid := (div_pos (by linarith) (by norm_num)).trans hmid_gt
  let η₁ := y_star ^ 2 * (sonicOmega0 γ y_star ^ 2 - ω_mid ^ 2)
  have hη₁_pos : 0 < η₁ :=
    mul_pos (sq_pos_of_pos hys_pos) (sub_pos.mpr (by nlinarith [hmid_lt, hω_mid_pos]))
  have hG_left : ∀ y ∈ Set.Ioc s₀ b,
      η₁ ≤ epG γ y (lphLeftRho γ y_star y) (lphLeftOmega γ y_star y) := fun y hy ↦ by
    have hy_ys : y < y_star := (hy.2.trans hb_le_nu).trans_lt (by linarith [lphNu_pos hγ1 hγ2])
    have hy_pos : 0 < y := hs_pos.trans hy.1
    have hρ_gt : sonicRho0 γ y_star < lphLeftRho γ y_star y :=
      lphLeftRho_self hγ1 hγ2 ▸ hρ_anti ⟨hy.1, hy_ys.le⟩ ⟨hs_lt, le_rfl⟩ hy_ys
    have hrpow_gt : γ * sonicRho0 γ y_star ^ (γ - 1) <
        γ * lphLeftRho γ y_star y ^ (γ - 1) :=
      mul_lt_mul_of_pos_left
        (Real.rpow_lt_rpow (sonicRho0_pos hγ1 hγ2 hy_star.1).le hρ_gt (by linarith))
        (by linarith)
    have hsonic := epG_sonicPair hγ1 hγ2 hy_star.1; rw [epG_def] at hsonic
    have hω_gt_F := lphLeftOmega_gt_friedman_of_gt_critTime hγ1 hγ2 hy_Ico
      (y := y) ⟨hyc_eq ▸ hy.1, hy_ys⟩
    have hω_lt_mid : lphLeftOmega γ y_star y < ω_mid := hsub_u ⟨hy.1, hy.2.trans (min_le_left _ _)⟩
    have hω_pos : 0 < lphLeftOmega γ y_star y := (div_pos (by linarith) (by norm_num)).trans hω_gt_F
    have h1 : y ^ 2 < y_star ^ 2 := by nlinarith [hy_pos, hy_ys]
    have h2 : lphLeftOmega γ y_star y ^ 2 < ω_mid ^ 2 := by nlinarith [hω_pos, hω_lt_mid]
    have hsq_lt : y ^ 2 * lphLeftOmega γ y_star y ^ 2 < y_star ^ 2 * ω_mid ^ 2 := by
      nlinarith [sq_pos_of_pos hy_pos, sq_pos_of_pos hω_pos]
    rw [epG_def]; dsimp [η₁]; linarith
  have hsub_cp : Set.Icc b (y_star - lphNu γ) ⊆ Set.Ioc s₀ y_star :=
    fun _ (hy : _ ∈ Set.Icc b (y_star - lphNu γ)) ↦
      ⟨hb_gt.trans_le hy.1, hy.2.trans (by linarith [lphNu_pos hγ1 hγ2])⟩
  obtain ⟨y_m, hy_m, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨b, le_rfl, hb_le_nu⟩
    (continuousOn_epG_of (γ := γ) ((continuousOn_lphLeftRho_Ioc hγ1 hγ2 hy_star.1).mono hsub_cp)
      ((continuousOn_lphLeftOmega_Ioc hγ1 hγ2 hy_star.1).mono hsub_cp)
      fun y hy ↦ lphLeftRho_pos hγ1 hγ2 hy_star.1 (hsub_cp hy))
  have hη₂_pos := isSubsonicOn_lphLeft hγ1 hγ2 hy_star.1 y_m
    ⟨hb_gt.trans_le hy_m.1, hy_m.2.trans_lt (by linarith [lphNu_pos hγ1 hγ2])⟩
  refine no_uniform_subsonic_at_pos_sonicTime hγ1 hγ2 hy_star.1 hs_pos (lt_min hη₁_pos hη₂_pos)
    fun y hy ↦ (le_or_gt y b).elim (fun h ↦ (min_le_left _ _).trans (hG_left y ⟨hy.1, h⟩))
      fun h ↦ (min_le_right _ _).trans (hmin ⟨h.le, hy.2⟩)
/-- If $y_1 \in [y_c(y_*), y_*]$ satisfies $y_1 > 0$ and $\lim_{y \searrow y_1} \omega = \omega_F$,
then $s(y_*) < y_1$ (`\label{lemma:leftinvariants}`(iii)). -/
theorem sonicTime_lt_of_tendsto_friedman {γ y_star y₀ y₁ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy_star : y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ))
    (hy₀ : y₀ ∈ Set.Ioo (sonicTime γ y_star) y_star)
    (hinv : ∀ y ∈ Set.Ioo y₀ y_star, epH γ (lphLeftRho γ y_star y) (lphLeftOmega γ y_star y) < 0 ∧
      (4 - 3 * γ) / 3 < lphLeftOmega γ y_star y)
    (hy₁ : y₁ ∈ Set.Icc (critTime γ y_star) y_star) (hy₁_pos : 0 < y₁)
    (htend : Tendsto (lphLeftOmega γ y_star) (𝓝[>] y₁) (𝓝 ((4 - 3 * γ) / 3))) :
    sonicTime γ y_star < y₁ := by
  have hy_Ico : y_star ∈ Set.Ico (farFieldSonicPoint γ) (friedmanSonicPoint γ) :=
    ⟨hy_star.1, lt_friedmanSonicPoint_of_omega_gt_on_Ioo hγ1 hγ2 hy_star hy₀.2
      fun y hy ↦ (hinv y hy).2⟩
  have hs_le_yc := sonicTime_le_critTime hγ1 hγ2 hy_Ico
  refine (lt_or_eq_of_le (hs_le_yc.trans hy₁.1)).resolve_right fun heq ↦ ?_
  have hyc_eq : critTime γ y_star = sonicTime γ y_star := le_antisymm (heq ▸ hy₁.1) hs_le_yc
  have hnotY : y_star ∉ sonicSetY γ := fun hY ↦ by
    linarith [((mem_sonicSetY_iff_sonicTime_lt_critTime hγ1 hγ2).mp hY).2]
  have hgt := friedmanOmega_lt_limsup_lphLeftOmega_at_sonicTime hγ1 hγ2 ⟨hy_star, hnotY⟩ hyc_eq
    (heq ▸ hy₁_pos)
  have : (𝓝[>] y₁).NeBot := nhdsWithin_Ioi_neBot le_rfl; rw [heq, htend.limsup_eq] at hgt
  exact lt_irrefl _ hgt

/-! ### 3. Openness of $\mathcal{Y}$ and Interval Structure of $Y = (\bar y_*, y_F)$ -/

private lemma mem_sonicSetY_of_omega_lt {γ y_star a : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy_star : y_star ∈ Set.Ico (farFieldSonicPoint γ) (friedmanSonicPoint γ))
    (ha : a ∈ Set.Ioo (sonicTime γ y_star) y_star)
    (hω_lt : lphLeftOmega γ y_star a < (4 - 3 * γ) / 3) : y_star ∈ sonicSetY γ := by
  have hω_self : (4 - 3 * γ) / 3 < lphLeftOmega γ y_star y_star :=
    lphLeftOmega_self hγ1 hγ2 ▸ sonicOmega0_gt_friedman_of_lt hγ1 hγ2 hy_star
  obtain ⟨y, hy_sub, hωy⟩ := intermediate_value_Icc ha.2.le
    ((continuousOn_lphLeftOmega_Ioc hγ1 hγ2 ⟨hy_star.1, hy_star.2.le⟩).mono
      fun _ hz ↦ ⟨ha.1.trans_le hz.1, hz.2⟩) ⟨hω_lt.le, hω_self.le⟩
  exact ⟨hy_star, y,
    ⟨ha.1.trans_le hy_sub.1, lt_of_le_of_ne hy_sub.2 fun heq ↦ by linarith [heq ▸ hωy]⟩, hωy⟩
/-- Strict inclusion $\mathcal{Y} \subseteq (y_f(\gamma), y_F(\gamma))$. -/
theorem sonicSetY_subset_Ioo {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) :
    sonicSetY γ ⊆ Set.Ioo (farFieldSonicPoint γ) (friedmanSonicPoint γ) := fun _ hY ↦
  ⟨lt_of_le_of_ne hY.1.1 fun heq ↦ Set.disjoint_left.mp (sonicSet_partition hγ1 hγ2).1
      (farFieldSonicPoint_mem_sonicSetX hγ1 hγ2) (heq ▸ hY), hY.1.2⟩
/-- The partition set $\mathcal{Y}(\gamma)$ is open in $\mathbb{R}$. -/
theorem isOpen_sonicSetY {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) : IsOpen (sonicSetY γ) := by
  rw [Metric.isOpen_iff]; intro y_star hY; have hy_Ioo := sonicSetY_subset_Ioo hγ1 hγ2 hY
  have hy_Icc : y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ) :=
    ⟨hy_Ioo.1.le, hy_Ioo.2.le⟩
  obtain ⟨hy_Ico, hs_lt_yc⟩ := (mem_sonicSetY_iff_sonicTime_lt_critTime hγ1 hγ2).mp hY
  let y_c := critTime γ y_star; have hyc_lt := critTime_lt_self hγ1 hγ2 hy_Ico
  have hd_yc := (((analyticOnNhd_lphLeftOmega hγ1 hγ2 hy_Icc) y_c
    ⟨hs_lt_yc, hyc_lt.trans (by linarith [lphNu_pos hγ1 hγ2])⟩).differentiableAt).hasDerivAt
  have : (𝓝[<] y_c).NeBot := nhdsWithin_Iio_neBot le_rfl
  obtain ⟨y₁, hω_y₁, hy₁⟩ := ((eventually_lt_nhdsLT_of_hasDerivAt_pos hd_yc
    (deriv_lphLeftOmega_critTime_pos hγ1 hγ2 hY)).and (Ioo_mem_nhdsLT hs_lt_yc)).exists
  rw [lphLeftOmega_critTime_eq hγ1 hγ2 hy_Ico hs_lt_yc] at hω_y₁
  obtain ⟨δ₁, hδ₁, hconv⟩ := exists_lphLeft_uniform_C1_convergence hγ1 hγ2 hy_Icc
    hy₁.1 le_rfl (hy₁.2.trans hyc_lt) (sub_pos.mpr hω_y₁)
  let δ := min δ₁ (min (y_star - farFieldSonicPoint γ) (friedmanSonicPoint γ - y_star))
  refine ⟨δ, lt_min hδ₁ (lt_min (sub_pos.mpr hy_Ioo.1) (sub_pos.mpr hy_Ioo.2)),
    fun y_tilde hball ↦ ?_⟩
  rw [Metric.mem_ball, Real.dist_eq] at hball
  have h1 : δ ≤ y_star - farFieldSonicPoint γ := (min_le_right _ _).trans (min_le_left _ _)
  have h2 : δ ≤ friedmanSonicPoint γ - y_star := (min_le_right _ _).trans (min_le_right _ _)
  have hyt_Ioo : y_tilde ∈ Set.Ioo (farFieldSonicPoint γ) (friedmanSonicPoint γ) :=
    ⟨by linarith [(abs_lt.mp hball).1], by linarith [(abs_lt.mp hball).2]⟩
  obtain ⟨hs_yt, hy₁_yt, hc_pt⟩ := hconv y_tilde ⟨hyt_Ioo.1.le, hyt_Ioo.2.le⟩
    (hball.trans_le (min_le_left _ _))
  exact mem_sonicSetY_of_omega_lt hγ1 hγ2 ⟨hyt_Ioo.1.le, hyt_Ioo.2⟩ ⟨hs_yt, hy₁_yt⟩
    (by linarith [(abs_lt.mp (hc_pt y₁ ⟨le_rfl, le_rfl⟩).2.1).2])
/-- Near $y_F(\gamma)$, $(y_F(\gamma) - \delta, y_F(\gamma)) \subseteq Y$ and
$\omega'(y; y_*) > 0$ on $[y_c(y_*), y_*]$. -/
theorem exists_Ioo_subset_fundamentalSetY_and_deriv_omega_pos {γ : ℝ}
    (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) :
    ∃ δ > 0, Set.Ioo (friedmanSonicPoint γ - δ) (friedmanSonicPoint γ) ⊆ fundamentalSetY γ ∧
      ∀ y_star ∈ Set.Ioo (friedmanSonicPoint γ - δ) (friedmanSonicPoint γ),
        ∀ y ∈ Set.Icc (critTime γ y_star) y_star, 0 < deriv (lphLeftOmega γ y_star) y := by
  let y_f := farFieldSonicPoint γ; let y_F := friedmanSonicPoint γ; have hν := lphNu_pos hγ1 hγ2
  have hyf_lt_yF := farFieldSonicPoint_lt_friedmanSonicPoint hγ1 hγ2
  have hyF_Icc : y_F ∈ Set.Icc y_f y_F := ⟨hyf_lt_yF.le, le_rfl⟩
  let c := lphOmega1 γ y_F / 2; have hc_pos : 0 < c := half_pos (lphOmega1_friedman_pos hγ1 hγ2)
  let K : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ∈ Set.Icc y_f y_F ∧ |p.2 - p.1| ≤ (3 / 2) * lphNu γ}
  have hp_F : (y_F, y_F) ∈ K := ⟨hyF_Icc, by simp only [sub_self, abs_zero]; positivity⟩
  obtain ⟨r₁, hr₁, hb_der⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp
    (((continuousOn_deriv_lphLocalOmega_uncurried hγ1 hγ2) (y_F, y_F) hp_F).eventually
      (lt_mem_nhds (by rw [deriv_lphLocalOmega_self hγ1 hγ2 hyF_Icc]; linarith [hc_pos,
        show 2 * c = lphOmega1 γ y_F by dsimp [c]; ring] : c < deriv (lphLocalOmega γ y_F) y_F))))
  let δ₁ := min (r₁ / 3) (min (y_F - y_f) (lphNu γ))
  have hδ₁ : 0 < δ₁ := lt_min (by positivity) (lt_min (sub_pos.mpr hyf_lt_yF) hν)
  have hδ₁_yf : δ₁ ≤ y_F - y_f := (min_le_right _ _).trans (min_le_left _ _)
  have hδ₁_nu : δ₁ ≤ lphNu γ := (min_le_right _ _).trans (min_le_right _ _)
  have hδ₁_r : δ₁ ≤ r₁ / 3 := min_le_left _ _
  have hder_c : ∀ y_star ∈ Set.Icc (y_F - δ₁) y_F, ∀ y ∈ Set.Icc (y_star - δ₁) y_star,
      c < deriv (lphLeftOmega γ y_star) y := fun y_star hys y hy ↦ by
    have hy_loc : y ∈ Set.Ioo (y_star - 2 * lphNu γ) (y_star + 2 * lphNu γ) :=
      ⟨by linarith [hy.1], by linarith [hy.2]⟩
    rw [(Filter.eventuallyEq_of_mem (Ioo_mem_nhds hy_loc.1 hy_loc.2)
      (eqOn_lphLeft_lphLocal γ y_star).2).deriv_eq]
    refine @hb_der (y_star, y) ?_ ⟨⟨by linarith [hys.1], hys.2⟩,
      abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff]
    exact ⟨abs_lt.mpr ⟨by linarith [hys.1], by linarith [hys.2]⟩,
      abs_lt.mpr ⟨by linarith [hy.1, hys.1], by linarith [hy.2, hys.2]⟩⟩
  obtain ⟨r₂, hr₂, hb_ω0⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp
    (((sonicOmega0_continuousOn hγ1 hγ2) y_F hyF_Icc).eventually (gt_mem_nhds
      (by rw [sonicOmega0_friedman hγ1 hγ2, friedmanOmega_def]; linarith [mul_pos hc_pos hδ₁] :
        sonicOmega0 γ y_F < (4 - 3 * γ) / 3 + c * δ₁))))
  let δ := min δ₁ r₂; have hδ : 0 < δ := lt_min hδ₁ hr₂
  have hpt : ∀ y_star ∈ Set.Ioo (y_F - δ) y_F, y_star ∈ sonicSetY γ ∧
      ∀ y ∈ Set.Icc (critTime γ y_star) y_star, 0 < deriv (lphLeftOmega γ y_star) y := by
    intro y_star hys; have hys_δ₁ : y_star ∈ Set.Icc (y_F - δ₁) y_F :=
      ⟨by linarith [hys.1, min_le_left δ₁ r₂], hys.2.le⟩
    have hys_Ico : y_star ∈ Set.Ico y_f y_F := ⟨by linarith [hys_δ₁.1], hys.2⟩
    have hys_Icc : y_star ∈ Set.Icc y_f y_F := ⟨hys_Ico.1, hys_Ico.2.le⟩
    have hs_lt_sub : sonicTime γ y_star < y_star - δ₁ :=
      (sonicTime_le_sub_two_mul_lphNu hγ1 hγ2 hys_Icc).trans_lt (by linarith)
    have hsub_lt : y_star - δ₁ < y_star := sub_lt_self y_star hδ₁
    obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope (lphLeftOmega γ y_star) hsub_lt
      ((continuousOn_lphLeftOmega_Ioc hγ1 hγ2 hys_Icc).mono
        fun _ hz ↦ ⟨hs_lt_sub.trans_le hz.1, hz.2⟩)
      fun z hz ↦ (((analyticOnNhd_lphLeftOmega hγ1 hγ2 hys_Icc) z
        ⟨hs_lt_sub.trans hz.1, hz.2.trans (by linarith)⟩).differentiableAt).differentiableWithinAt
    have hξ_der := hder_c y_star hys_δ₁ ξ ⟨hξ.1.le, hξ.2.le⟩
    rw [hslope, show y_star - (y_star - δ₁) = δ₁ by ring, lphLeftOmega_self hγ1 hγ2] at hξ_der
    have hdrop := (lt_div_iff₀ hδ₁).mp hξ_der
    have hdist_yF : dist y_star y_F < r₂ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hys.2)]; linarith [hys.1, min_le_right δ₁ r₂]
    have hω0_lt := @hb_ω0 y_star hdist_yF hys_Icc
    have hyc_ge : y_star - δ₁ ≤ critTime γ y_star :=
      le_csInf (critTimeSet_nonempty hγ1 hγ2 hys_Ico) fun a ha ↦
        not_lt.mp fun hlt ↦ by linarith [ha.2 (y_star - δ₁) ⟨hlt, hsub_lt⟩]
    exact ⟨mem_sonicSetY_of_omega_lt hγ1 hγ2 hys_Ico ⟨hs_lt_sub, hsub_lt⟩ (by linarith),
      fun y hy ↦ hc_pos.trans (hder_c y_star hys_δ₁ y ⟨hyc_ge.trans hy.1, hy.2⟩)⟩
  exact ⟨δ, hδ, fun y_star hys ↦ ⟨(hpt y_star hys).1.1, fun y_tilde hyt ↦
    (hpt y_tilde ⟨hys.1.trans_le hyt.1, hyt.2⟩).1⟩, fun y_star hys ↦ (hpt y_star hys).2⟩
/-- Near $y_F(\gamma)$, $(y_F(\gamma) - \delta, y_F(\gamma)) \subseteq \mathcal{Y}$. -/
theorem exists_Ioo_subset_sonicSetY_near_friedman {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) :
    ∃ δ > 0, Set.Ioo (friedmanSonicPoint γ - δ) (friedmanSonicPoint γ) ⊆ sonicSetY γ :=
  let ⟨δ, hδ, hsub, _⟩ := exists_Ioo_subset_fundamentalSetY_and_deriv_omega_pos hγ1 hγ2
  ⟨δ, hδ, hsub.trans (fundamentalSetY_subset_sonicSetY γ)⟩
/-- The fundamental set $Y(\gamma)$ is nonempty for $\gamma \in (1, 4/3)$. -/
theorem fundamentalSetY_nonempty {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) :
    (fundamentalSetY γ).Nonempty :=
  let ⟨δ, hδ, hsub, _⟩ := exists_Ioo_subset_fundamentalSetY_and_deriv_omega_pos hγ1 hγ2
  ⟨friedmanSonicPoint γ - δ / 2, hsub ⟨by linarith, by linarith⟩⟩
/-- Location $\bar y_* \in [y_f(\gamma), y_F(\gamma))$ of the critical sonic parameter. -/
theorem critSonicPoint_mem_Ico {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) :
    critSonicPoint γ ∈ Set.Ico (farFieldSonicPoint γ) (friedmanSonicPoint γ) := by
  obtain ⟨δ, hδ, hsub, _⟩ := exists_Ioo_subset_fundamentalSetY_and_deriv_omega_pos hγ1 hγ2
  let y₁ := friedmanSonicPoint γ - δ / 2
  have hy₁ : y₁ ∈ fundamentalSetY γ := hsub ⟨by dsimp [y₁]; linarith, by dsimp [y₁]; linarith⟩
  exact ⟨le_csInf ⟨y₁, hy₁⟩ fun _ hy ↦ hy.1.1,
    (csInf_le (bddBelow_fundamentalSetY γ) hy₁).trans_lt (by dsimp [y₁]; linarith)⟩
private lemma exists_lt_mem_fundamentalSetY_of_mem_sonicSetY {γ x : ℝ}
    (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) (hx : x ∈ sonicSetY γ)
    (hright : ∀ z ∈ Set.Ioo x (friedmanSonicPoint γ), z ∈ sonicSetY γ) :
    ∃ x' < x, x' ∈ fundamentalSetY γ := by
  have hx_Ioo := sonicSetY_subset_Ioo hγ1 hγ2 hx
  obtain ⟨u, hu_lt, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp
    (mem_nhdsWithin_of_mem_nhds ((isOpen_sonicSetY hγ1 hγ2).mem_nhds hx))
  obtain ⟨x', hx'1, hx'2⟩ := exists_between (max_lt hx_Ioo.1 hu_lt)
  refine ⟨x', hx'2, ⟨((le_max_left _ _).trans_lt hx'1).le, hx'2.trans hx_Ioo.2⟩, fun z hz ↦ ?_⟩
  exact (lt_trichotomy z x).elim
    (fun hlt ↦ hsub ⟨((le_max_right _ _).trans_lt hx'1).trans_le hz.1, hlt⟩)
    fun hge ↦ hge.elim (fun heq ↦ heq ▸ hx) fun hgt ↦ hright z ⟨hgt, hz.2⟩
/-- Open-interval representation $Y(\gamma) = (\bar y_*, y_F(\gamma))$. -/
theorem fundamentalSetY_eq_Ioo {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) :
    fundamentalSetY γ = Set.Ioo (critSonicPoint γ) (friedmanSonicPoint γ) := by
  ext y_star; refine ⟨fun hY ↦ ?_, fun hy ↦ ?_⟩
  · obtain ⟨x', hx'_lt, hx'_mem⟩ := exists_lt_mem_fundamentalSetY_of_mem_sonicSetY hγ1 hγ2
      (fundamentalSetY_subset_sonicSetY γ hY) fun z hz ↦ hY.2 z ⟨hz.1.le, hz.2⟩
    exact ⟨(csInf_le (bddBelow_fundamentalSetY γ) hx'_mem).trans_lt hx'_lt, hY.1.2⟩
  · obtain ⟨y₁, hy₁_mem, hy₁_lt⟩ := exists_lt_of_csInf_lt (fundamentalSetY_nonempty hγ1 hγ2) hy.1
    exact ⟨⟨hy₁_mem.1.1.trans hy₁_lt.le, hy.2⟩, fun z hz ↦ hy₁_mem.2 z ⟨hy₁_lt.le.trans hz.1, hz.2⟩⟩
/-- Openness of the fundamental set $Y(\gamma)$. -/
theorem isOpen_fundamentalSetY {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) :
    IsOpen (fundamentalSetY γ) := by rw [fundamentalSetY_eq_Ioo hγ1 hγ2]; exact isOpen_Ioo
/-- The critical sonic parameter $\bar y_*$ does not belong to $\mathcal{Y}(\gamma)$. -/
theorem critSonicPoint_not_mem_sonicSetY {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) :
    critSonicPoint γ ∉ sonicSetY γ := fun hmem ↦ by
  obtain ⟨x', hx'_lt, hx'_mem⟩ := exists_lt_mem_fundamentalSetY_of_mem_sonicSetY hγ1 hγ2 hmem
    fun z hz ↦ fundamentalSetY_subset_sonicSetY γ ((fundamentalSetY_eq_Ioo hγ1 hγ2).symm ▸ hz)
  linarith [csInf_le (bddBelow_fundamentalSetY γ) hx'_mem, critSonicPoint_def γ]
/-- Concrete non-vacuity witness at $\gamma = 7/6$. -/
theorem witness_leftInvariants :
    critTime (7 / 6) (farFieldSonicPoint (7 / 6)) = 0 ∧
      IsOpen (sonicSetY (7 / 6)) ∧ (fundamentalSetY (7 / 6)).Nonempty ∧
      critSonicPoint (7 / 6) ∈ Set.Ico (farFieldSonicPoint (7 / 6)) (friedmanSonicPoint (7 / 6)) ∧
      fundamentalSetY (7 / 6) = Set.Ioo (critSonicPoint (7 / 6)) (friedmanSonicPoint (7 / 6)) ∧
      critSonicPoint (7 / 6) ∉ sonicSetY (7 / 6) :=
  ⟨critTime_farField (by norm_num) (by norm_num), isOpen_sonicSetY (by norm_num) (by norm_num),
    fundamentalSetY_nonempty (by norm_num) (by norm_num),
    critSonicPoint_mem_Ico (by norm_num) (by norm_num),
    fundamentalSetY_eq_Ioo (by norm_num) (by norm_num),
    critSonicPoint_not_mem_sonicSetY (by norm_num) (by norm_num)⟩

end Papers.arxiv_2107_12056
end

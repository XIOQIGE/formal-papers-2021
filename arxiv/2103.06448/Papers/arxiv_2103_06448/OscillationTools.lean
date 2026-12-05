module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dong-Ho Tsai, "Prescribing Oscillation
   Behavior of Solutions to the Heat Equation on $\mathbb{R}^n$ via the Initial Data and its
   Average Integral", arXiv:2103.06448 (v1), https://arxiv.org/abs/2103.06448. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.LiminfLimsup

import PaperLib.Order.Filter.LiminfLimsup
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Order.IntermediateValue

/-!
# Oscillation Calculus, Phase Decoupling, Periodic Tents, and Power-Moment Limits

This module develops the real-analytic oscillation tools used in Dong-Ho Tsai, *Prescribing
Oscillation Behavior of Solutions to the Heat Equation on $\mathbb{R}^n$ via the Initial Data and
its Average Integral* (`arXiv:2103.06448v1`), all proved under standard Lean axioms:

1. **Guarded `Filter.liminf` / `Filter.limsup` calculus on `ℝ`**: boundedness and coboundedness
   from eventual absolute-value bounds (`isBoundedUnder_le_of_eventually_abs_le`,
   `isBoundedUnder_ge_of_eventually_abs_le`, `isCoboundedUnder_le_of_eventually_abs_le`,
   `isCoboundedUnder_ge_of_eventually_abs_le`), stability under vanishing perturbations
   (`liminf_eq_of_tendsto_abs_sub_zero`, `limsup_eq_of_tendsto_abs_sub_zero`), negation and
   affine scaling laws (`liminf_neg_eq_neg_limsup`, `limsup_neg_eq_neg_liminf`,
   `liminf_const_mul_add`, `limsup_const_mul_add`), and evaluation via eventual one-sided bounds
   paired with a cofinal convergent sequence (`liminf_eq_of_eventually_ge_of_tendsto`,
   `limsup_eq_of_eventually_le_of_tendsto`).
2. **Extrema along continuous unbounded phases**: evaluation of `Filter.liminf (g ∘ ω)` and
   `Filter.limsup (g ∘ ω)` at `Filter.atTop` (`liminf_comp_unbounded_periodic`,
   `limsup_comp_unbounded_periodic`) for continuous periodic profiles `g` on `[0, ∞)` and
   continuous unbounded phases `ω`, together with harmonic specializations
   (`liminf_sin_cos_unbounded`, `limsup_sin_cos_unbounded`) and logarithmic / iterated-logarithmic
   phase corollaries.
3. **Logarithmic-versus-$2\pi$-periodic phase decoupling** (Eqs. (60)–(61) and Remark 19, Eq. (64)):
   simultaneous asymptotic attainment of arbitrary values of
   `g₁(m log(τ + 1))` and `g₂(τ)` along sequences `τ_k → ∞` (`exists_seq_tendsto_log_periodic`,
   `exists_seq_tendsto_log_periodic_Ici`), yielding exact additivity of `Filter.liminf` and
   `Filter.limsup` (`liminf_log_periodic_add_periodic`, `limsup_log_periodic_add_periodic`).
4. **Continuous $2\pi$-periodic zero-mean tent function** (Eq. (56)): explicit piecewise
   linear construction `periodicZeroMeanTent a b` achieving prescribed minimum `-a < 0`, maximum
   `b > 0`, and zero mean over `[0, 2π]`.
5. **Periodic power-moment integral limit** (Lemma 17, Eq. (43)): convergence
   of `(n / τ^n) ∫_0^τ φ₀(r) r^{n-1} dr` as `τ → ∞` to the period average `T⁻¹ ∫_0^T φ₀(s) ds`
   (`tendsto_power_moment_periodic`, `tendsto_intervalIntegral_power_moment_periodic`).
-/

public section

noncomputable section

namespace Papers.arxiv_2103_06448

open Filter MeasureTheory Set Topology

/-! ### 1. Guarded `liminf` / `limsup` calculus -/

private lemma eventually_mem_Icc_of_eventually_abs_le {α : Type*} {l : Filter α} {f : α → ℝ}
    (hf : ∃ M, ∀ᶠ t in l, |f t| ≤ M) : ∃ M, ∀ᶠ t in l, f t ∈ Icc (-M) M :=
  let ⟨M, hM⟩ := hf; ⟨M, hM.mono fun _ ht ↦ abs_le.mp ht⟩

/-- Eventual absolute-value boundedness implies upper boundedness along a filter. -/
theorem isBoundedUnder_le_of_eventually_abs_le {α : Type*} {l : Filter α} {f : α → ℝ}
    (hf : ∃ M, ∀ᶠ t in l, |f t| ≤ M) : IsBoundedUnder (· ≤ ·) l f :=
  let ⟨_, hM⟩ := eventually_mem_Icc_of_eventually_abs_le hf
  Filter.isBoundedUnder_le_of_eventually_mem_Icc hM

/-- Eventual absolute-value boundedness implies lower boundedness along a filter. -/
theorem isBoundedUnder_ge_of_eventually_abs_le {α : Type*} {l : Filter α} {f : α → ℝ}
    (hf : ∃ M, ∀ᶠ t in l, |f t| ≤ M) : IsBoundedUnder (· ≥ ·) l f :=
  let ⟨_, hM⟩ := eventually_mem_Icc_of_eventually_abs_le hf
  Filter.isBoundedUnder_ge_of_eventually_mem_Icc hM

/-- Eventual absolute-value boundedness implies upper coboundedness along a non-bot filter. -/
theorem isCoboundedUnder_le_of_eventually_abs_le {α : Type*} {l : Filter α} [l.NeBot] {f : α → ℝ}
    (hf : ∃ M, ∀ᶠ t in l, |f t| ≤ M) : IsCoboundedUnder (· ≤ ·) l f :=
  (isBoundedUnder_ge_of_eventually_abs_le hf).isCoboundedUnder_le

/-- Eventual absolute-value boundedness implies lower coboundedness along a non-bot filter. -/
theorem isCoboundedUnder_ge_of_eventually_abs_le {α : Type*} {l : Filter α} [l.NeBot] {f : α → ℝ}
    (hf : ∃ M, ∀ᶠ t in l, |f t| ≤ M) : IsCoboundedUnder (· ≥ ·) l f :=
  (isBoundedUnder_le_of_eventually_abs_le hf).isCoboundedUnder_ge

/-- Negation duality `liminf (-f) = -limsup f` under eventual absolute-value boundedness. -/
theorem liminf_neg_eq_neg_limsup {α : Type*} {l : Filter α} [l.NeBot] {f : α → ℝ}
    (hf : ∃ M, ∀ᶠ t in l, |f t| ≤ M) : Filter.liminf (fun t ↦ -f t) l = -Filter.limsup f l :=
  Filter.liminf_neg_eq_neg_limsup (isBoundedUnder_le_of_eventually_abs_le hf)
    (isCoboundedUnder_le_of_eventually_abs_le hf)

/-- Negation duality `limsup (-f) = -liminf f` under eventual absolute-value boundedness. -/
theorem limsup_neg_eq_neg_liminf {α : Type*} {l : Filter α} [l.NeBot] {f : α → ℝ}
    (hf : ∃ M, ∀ᶠ t in l, |f t| ≤ M) : Filter.limsup (fun t ↦ -f t) l = -Filter.liminf f l :=
  Filter.limsup_neg_eq_neg_liminf (isBoundedUnder_ge_of_eventually_abs_le hf)
    (isCoboundedUnder_ge_of_eventually_abs_le hf)

private lemma eventually_abs_le_of_tendsto_sub_zero {α : Type*} {l : Filter α} {f g : α → ℝ}
    (hfg : Tendsto (fun t ↦ f t - g t) l (𝓝 0)) (hg : ∃ M, ∀ᶠ t in l, |g t| ≤ M) :
    ∃ M', ∀ᶠ t in l, |f t| ≤ M' := by
  obtain ⟨M, hM⟩ := hg
  have habs : Tendsto (fun t ↦ |f t - g t|) l (𝓝 0) := by
    simpa only [abs_zero, Function.comp_def] using (continuous_abs.tendsto (0 : ℝ)).comp hfg
  refine ⟨M + 1, ?_⟩
  filter_upwards [hM, habs.eventually (ge_mem_nhds zero_lt_one)] with t hgt hdt
  rw [show f t = (f t - g t) + g t by ring]
  exact (abs_add_le _ _).trans (by linarith)

/-- Stability of `Filter.liminf` under an additive perturbation tending to zero. -/
theorem liminf_eq_of_tendsto_sub_zero {α : Type*} {l : Filter α} [l.NeBot] {f g : α → ℝ}
    (hfg : Tendsto (fun t ↦ f t - g t) l (𝓝 0)) (hg : ∃ M, ∀ᶠ t in l, |g t| ≤ M) :
    Filter.liminf f l = Filter.liminf g l := by
  have hf := eventually_abs_le_of_tendsto_sub_zero hfg hg
  have hg_f : Tendsto (fun t ↦ g t - f t) l (𝓝 0) := by
    simpa only [neg_sub, neg_zero] using hfg.neg
  refine le_antisymm ?_ ?_
  · rw [show Filter.liminf g l = Filter.liminf ((fun t ↦ g t - f t) + f) l from
        congrArg (Filter.liminf · l) (funext fun _ ↦ by simp),
      ← zero_add (Filter.liminf f l), ← hg_f.liminf_eq]
    exact le_liminf_add hg_f.isBoundedUnder_ge hg_f.isBoundedUnder_le
      (isBoundedUnder_ge_of_eventually_abs_le hf) (isCoboundedUnder_ge_of_eventually_abs_le hf)
  · rw [show Filter.liminf f l = Filter.liminf ((fun t ↦ f t - g t) + g) l from
        congrArg (Filter.liminf · l) (funext fun _ ↦ by simp),
      ← zero_add (Filter.liminf g l), ← hfg.liminf_eq]
    exact le_liminf_add hfg.isBoundedUnder_ge hfg.isBoundedUnder_le
      (isBoundedUnder_ge_of_eventually_abs_le hg) (isCoboundedUnder_ge_of_eventually_abs_le hg)

/-- Stability of `Filter.limsup` under an additive perturbation tending to zero. -/
theorem limsup_eq_of_tendsto_sub_zero {α : Type*} {l : Filter α} [l.NeBot] {f g : α → ℝ}
    (hfg : Tendsto (fun t ↦ f t - g t) l (𝓝 0)) (hg : ∃ M, ∀ᶠ t in l, |g t| ≤ M) :
    Filter.limsup f l = Filter.limsup g l := by
  have hf := eventually_abs_le_of_tendsto_sub_zero hfg hg
  have hneg_fg : Tendsto (fun t ↦ -f t - -g t) l (𝓝 0) := by
    rw [show (fun t ↦ -f t - -g t) = fun t ↦ -(f t - g t) from funext fun _ ↦ by ring]
    simpa only [neg_zero] using hfg.neg
  have hneg_g : ∃ M, ∀ᶠ t in l, |-g t| ≤ M :=
    let ⟨M, hM⟩ := hg; ⟨M, by simpa only [abs_neg] using hM⟩
  have heq := liminf_eq_of_tendsto_sub_zero hneg_fg hneg_g
  rw [liminf_neg_eq_neg_limsup hf, liminf_neg_eq_neg_limsup hg] at heq
  linarith

/-- Stability of `Filter.liminf` when `|f t - g t| → 0` and `g` is eventually bounded. -/
theorem liminf_eq_of_tendsto_abs_sub_zero {α : Type*} {l : Filter α} [l.NeBot] {f g : α → ℝ}
    (hfg : Tendsto (fun t ↦ |f t - g t|) l (𝓝 0)) (hg : ∃ M, ∀ᶠ t in l, |g t| ≤ M) :
    Filter.liminf f l = Filter.liminf g l :=
  liminf_eq_of_tendsto_sub_zero (tendsto_zero_iff_norm_tendsto_zero.mpr hfg) hg

/-- Stability of `Filter.limsup` when `|f t - g t| → 0` and `g` is eventually bounded. -/
theorem limsup_eq_of_tendsto_abs_sub_zero {α : Type*} {l : Filter α} [l.NeBot] {f g : α → ℝ}
    (hfg : Tendsto (fun t ↦ |f t - g t|) l (𝓝 0)) (hg : ∃ M, ∀ᶠ t in l, |g t| ≤ M) :
    Filter.limsup f l = Filter.limsup g l :=
  limsup_eq_of_tendsto_sub_zero (tendsto_zero_iff_norm_tendsto_zero.mpr hfg) hg

/-- Nonnegative affine scaling law for `Filter.liminf` under eventual boundedness. -/
theorem liminf_const_mul_add {α : Type*} {l : Filter α} [l.NeBot] {f : α → ℝ} {a b : ℝ}
    (ha : 0 ≤ a) (hf : ∃ M, ∀ᶠ t in l, |f t| ≤ M) :
    Filter.liminf (fun t ↦ a * f t + b) l = a * Filter.liminf f l + b := by
  have hmul_bdd : ∃ M, ∀ᶠ t in l, |a * f t| ≤ M := by
    rcases hf with ⟨M, hM⟩
    refine ⟨a * max M 0, hM.mono fun t ht ↦ ?_⟩
    rw [abs_mul, abs_of_nonneg ha]
    exact mul_le_mul_of_nonneg_left (ht.trans (le_max_left _ _)) ha
  rw [show (fun t ↦ a * f t + b) = fun t ↦ b + a * f t from funext fun _ ↦ add_comm _ _,
    liminf_const_add l (fun t ↦ a * f t) b
      (isCoboundedUnder_ge_of_eventually_abs_le hmul_bdd)
      (isBoundedUnder_ge_of_eventually_abs_le hmul_bdd),
    Filter.liminf_const_mul_of_nonneg ha (isBoundedUnder_ge_of_eventually_abs_le hf)
      (isCoboundedUnder_ge_of_eventually_abs_le hf), add_comm]

/-- Nonnegative affine scaling law for `Filter.limsup` under eventual boundedness. -/
theorem limsup_const_mul_add {α : Type*} {l : Filter α} [l.NeBot] {f : α → ℝ} {a b : ℝ}
    (ha : 0 ≤ a) (hf : ∃ M, ∀ᶠ t in l, |f t| ≤ M) :
    Filter.limsup (fun t ↦ a * f t + b) l = a * Filter.limsup f l + b := by
  have hmul_bdd : ∃ M, ∀ᶠ t in l, |a * f t| ≤ M := by
    rcases hf with ⟨M, hM⟩
    refine ⟨a * max M 0, hM.mono fun t ht ↦ ?_⟩
    rw [abs_mul, abs_of_nonneg ha]
    exact mul_le_mul_of_nonneg_left (ht.trans (le_max_left _ _)) ha
  rw [show (fun t ↦ a * f t + b) = fun t ↦ b + a * f t from funext fun _ ↦ add_comm _ _,
    limsup_const_add l (fun t ↦ a * f t) b
      (isBoundedUnder_le_of_eventually_abs_le hmul_bdd)
      (isCoboundedUnder_le_of_eventually_abs_le hmul_bdd),
    Filter.limsup_const_mul_of_nonneg ha (isBoundedUnder_le_of_eventually_abs_le hf)
      (isCoboundedUnder_le_of_eventually_abs_le hf), add_comm]

/-- Nonpositive affine scaling law for `Filter.liminf` under eventual boundedness. -/
theorem liminf_const_mul_add_of_nonpos {α : Type*} {l : Filter α} [l.NeBot] {f : α → ℝ} {a b : ℝ}
    (ha : a ≤ 0) (hf : ∃ M, ∀ᶠ t in l, |f t| ≤ M) :
    Filter.liminf (fun t ↦ a * f t + b) l = a * Filter.limsup f l + b := by
  have hf_neg : ∃ M, ∀ᶠ t in l, |-f t| ≤ M :=
    let ⟨M, hM⟩ := hf; ⟨M, by simpa only [abs_neg] using hM⟩
  rw [show (fun t ↦ a * f t + b) = fun t ↦ (-a) * (-f t) + b from funext fun _ ↦ by ring,
    liminf_const_mul_add (neg_nonneg.mpr ha) hf_neg, liminf_neg_eq_neg_limsup hf]
  ring

/-- Nonpositive affine scaling law for `Filter.limsup` under eventual boundedness. -/
theorem limsup_const_mul_add_of_nonpos {α : Type*} {l : Filter α} [l.NeBot] {f : α → ℝ} {a b : ℝ}
    (ha : a ≤ 0) (hf : ∃ M, ∀ᶠ t in l, |f t| ≤ M) :
    Filter.limsup (fun t ↦ a * f t + b) l = a * Filter.liminf f l + b := by
  have hf_neg : ∃ M, ∀ᶠ t in l, |-f t| ≤ M :=
    let ⟨M, hM⟩ := hf; ⟨M, by simpa only [abs_neg] using hM⟩
  rw [show (fun t ↦ a * f t + b) = fun t ↦ (-a) * (-f t) + b from funext fun _ ↦ by ring,
    limsup_const_mul_add (neg_nonneg.mpr ha) hf_neg, limsup_neg_eq_neg_liminf hf]
  ring

/-- Evaluation of `Filter.liminf f atTop` from an eventual lower bound `m ≤ f t` and a cofinal
sequence `τ` along which `f ∘ τ` tends to `m`. -/
theorem liminf_eq_of_eventually_ge_of_tendsto {β : Type*} [Nonempty β] [SemilatticeSup β]
    {f : ℝ → ℝ} {τ : β → ℝ} {m : ℝ}
    (hge : ∀ᶠ t in atTop, m ≤ f t) (hτ : Tendsto τ atTop atTop)
    (hfτ : Tendsto (f ∘ τ) atTop (𝓝 m)) :
    Filter.liminf f atTop = m := by
  rw [Filter.liminf_eq]
  exact IsGreatest.csSup_eq ⟨hge, fun _ ha ↦ ge_of_tendsto hfτ (hτ.eventually ha)⟩

/-- Evaluation of `Filter.limsup f atTop` from an eventual upper bound `f t ≤ M` and a cofinal
sequence `τ` along which `f ∘ τ` tends to `M`. -/
theorem limsup_eq_of_eventually_le_of_tendsto {β : Type*} [Nonempty β] [SemilatticeSup β]
    {f : ℝ → ℝ} {τ : β → ℝ} {M : ℝ}
    (hle : ∀ᶠ t in atTop, f t ≤ M) (hτ : Tendsto τ atTop atTop)
    (hfτ : Tendsto (f ∘ τ) atTop (𝓝 M)) :
    Filter.limsup f atTop = M := by
  rw [Filter.limsup_eq]
  exact IsLeast.csInf_eq ⟨hle, fun _ ha ↦ le_of_tendsto hfτ (hτ.eventually ha)⟩

/-! ### 2. Extrema along continuous unbounded phases -/

private lemma periodic_Ici_nat_mul {g : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hper : ∀ x ≥ 0, g (x + T) = g x) {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    g (x + (k : ℝ) * T) = g x := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [show x + ((k + 1 : ℕ) : ℝ) * T = (x + (k : ℝ) * T) + T by push_cast; ring,
        hper _ (by positivity), ih]

private lemma mem_image_Icc_of_periodic_Ici {g : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hper : ∀ x ≥ 0, g (x + T) = g x) {x : ℝ} (hx : 0 ≤ x) :
    g x ∈ g '' Icc 0 T := by
  set m : ℕ := ⌊x / T⌋₊
  set r : ℝ := x - (m : ℝ) * T
  have hr0 : 0 ≤ r := sub_nonneg.mpr ((le_div_iff₀ hT).mp (Nat.floor_le (div_nonneg hx hT.le)))
  have hrT : r ≤ T := by linarith [(div_lt_iff₀ hT).mp (Nat.lt_floor_add_one (x / T))]
  refine ⟨r, ⟨hr0, hrT⟩, ?_⟩
  rw [show x = r + (m : ℝ) * T by dsimp only [r]; ring, periodic_Ici_nat_mul hT.le hper hr0 m]

private lemma sInf_le_of_periodic_Ici {g : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hg_cont : ContinuousOn g (Ici 0)) (hper : ∀ x ≥ 0, g (x + T) = g x) {x : ℝ} (hx : 0 ≤ x) :
    sInf (g '' Icc 0 T) ≤ g x :=
  csInf_le (isCompact_Icc.image_of_continuousOn (hg_cont.mono Icc_subset_Ici_self)).bddBelow
    (mem_image_Icc_of_periodic_Ici hT hper hx)

private lemma le_sSup_of_periodic_Ici {g : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hg_cont : ContinuousOn g (Ici 0)) (hper : ∀ x ≥ 0, g (x + T) = g x) {x : ℝ} (hx : 0 ≤ x) :
    g x ≤ sSup (g '' Icc 0 T) :=
  le_csSup (isCompact_Icc.image_of_continuousOn (hg_cont.mono Icc_subset_Ici_self)).bddAbove
    (mem_image_Icc_of_periodic_Ici hT hper hx)

private lemma exists_seq_comp_unbounded {ω : ℝ → ℝ} {T x₀ : ℝ} (hT : 0 < T)
    (hω_cont : ∃ t₀, ContinuousOn ω (Ici t₀)) (hω_top : Tendsto ω atTop atTop) :
    ∃ τ : ℕ → ℝ, Tendsto τ atTop atTop ∧ ∀ k, ∃ m : ℕ, ω (τ k) = x₀ + (m : ℝ) * T := by
  obtain ⟨t₀, hω₀⟩ := hω_cont
  have hex : ∀ k : ℕ, ∃ t : ℝ, (k : ℝ) ≤ t ∧ ∃ m : ℕ, ω t = x₀ + (m : ℝ) * T := fun k ↦ by
    set R : ℝ := max t₀ (k : ℝ)
    set m : ℕ := ⌊|ω R - x₀| / T⌋₊ + 1
    have hωR_le : ω R ≤ x₀ + (m : ℝ) * T := by
      have h1 : |ω R - x₀| / T < (m : ℝ) := by
        dsimp only [m]; exact_mod_cast Nat.lt_floor_add_one (|ω R - x₀| / T)
      linarith [le_abs_self (ω R - x₀), (div_lt_iff₀ hT).mp h1]
    obtain ⟨S, hRS, hωS⟩ := ((eventually_ge_atTop R).and
      (hω_top.eventually_ge_atTop (x₀ + (m : ℝ) * T))).exists
    rcases intermediate_value_Icc hRS
      (hω₀.mono fun u hu ↦ (le_max_left t₀ (k : ℝ)).trans hu.1) ⟨hωR_le, hωS⟩ with
      ⟨t, ⟨hRt, _⟩, hωt⟩
    exact ⟨t, (le_max_right t₀ (k : ℝ)).trans hRt, m, hωt⟩
  choose τ hτ_ge hτ_eq using hex
  exact ⟨τ, tendsto_atTop_mono hτ_ge tendsto_natCast_atTop_atTop, hτ_eq⟩

/-- For a continuous `T`-periodic function `g` on `[0, ∞)` and a continuous unbounded phase `ω`,
`Filter.liminf (fun t ↦ g (ω t)) atTop` equals `sInf (g '' Set.Icc 0 T)`. -/
theorem liminf_comp_unbounded_periodic {g ω : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hg_cont : ContinuousOn g (Ici 0)) (hg_per : ∀ x ≥ 0, g (x + T) = g x)
    (hω_cont : ∃ t₀, ContinuousOn ω (Ici t₀)) (hω_top : Tendsto ω atTop atTop) :
    Filter.liminf (fun t ↦ g (ω t)) atTop = sInf (g '' Icc 0 T) := by
  have hK : IsCompact (g '' Icc 0 T) :=
    isCompact_Icc.image_of_continuousOn (hg_cont.mono Icc_subset_Ici_self)
  rcases hK.sInf_mem ((nonempty_Icc.mpr hT.le).image g) with ⟨x₀, hx₀, hg_x₀⟩
  obtain ⟨τ, hτ_top, hτ_eq⟩ := exists_seq_comp_unbounded (x₀ := x₀) hT hω_cont hω_top
  refine liminf_eq_of_eventually_ge_of_tendsto
    ((hω_top.eventually_ge_atTop 0).mono fun _ ht ↦ sInf_le_of_periodic_Ici hT hg_cont hg_per ht)
    hτ_top ?_
  rw [show ((fun t ↦ g (ω t)) ∘ τ) = fun _ ↦ sInf (g '' Icc 0 T) from funext fun k ↦ by
    rcases hτ_eq k with ⟨m, hm⟩
    simp only [Function.comp_apply, hm, periodic_Ici_nat_mul hT.le hg_per hx₀.1 m, hg_x₀]]
  exact tendsto_const_nhds

/-- For a continuous `T`-periodic function `g` on `[0, ∞)` and a continuous unbounded phase `ω`,
`Filter.limsup (fun t ↦ g (ω t)) atTop` equals `sSup (g '' Set.Icc 0 T)`. -/
theorem limsup_comp_unbounded_periodic {g ω : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hg_cont : ContinuousOn g (Ici 0)) (hg_per : ∀ x ≥ 0, g (x + T) = g x)
    (hω_cont : ∃ t₀, ContinuousOn ω (Ici t₀)) (hω_top : Tendsto ω atTop atTop) :
    Filter.limsup (fun t ↦ g (ω t)) atTop = sSup (g '' Icc 0 T) := by
  have hK : IsCompact (g '' Icc 0 T) :=
    isCompact_Icc.image_of_continuousOn (hg_cont.mono Icc_subset_Ici_self)
  rcases hK.sSup_mem ((nonempty_Icc.mpr hT.le).image g) with ⟨x₀, hx₀, hg_x₀⟩
  obtain ⟨τ, hτ_top, hτ_eq⟩ := exists_seq_comp_unbounded (x₀ := x₀) hT hω_cont hω_top
  refine limsup_eq_of_eventually_le_of_tendsto
    ((hω_top.eventually_ge_atTop 0).mono fun _ ht ↦ le_sSup_of_periodic_Ici hT hg_cont hg_per ht)
    hτ_top ?_
  rw [show ((fun t ↦ g (ω t)) ∘ τ) = fun _ ↦ sSup (g '' Icc 0 T) from funext fun k ↦ by
    rcases hτ_eq k with ⟨m, hm⟩
    simp only [Function.comp_apply, hm, periodic_Ici_nat_mul hT.le hg_per hx₀.1 m, hg_x₀]]
  exact tendsto_const_nhds

/-- A continuous `T`-periodic function on `[0, ∞)` that is non-constant on `[0, ∞)` satisfies
`sInf (g '' Set.Icc 0 T) < sSup (g '' Set.Icc 0 T)`. -/
theorem sInf_lt_sSup_of_periodic_nonconstant {g : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hg_cont : ContinuousOn g (Ici 0)) (hg_per : ∀ x ≥ 0, g (x + T) = g x)
    (hnc : ∃ x₁ ≥ 0, ∃ x₂ ≥ 0, g x₁ ≠ g x₂) :
    sInf (g '' Icc 0 T) < sSup (g '' Icc 0 T) := by
  rcases hnc with ⟨x₁, hx₁, x₂, hx₂, hne⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (sInf_le_of_periodic_Ici hT hg_cont hg_per hx₁).trans_lt
      (hlt.trans_le (le_sSup_of_periodic_Ici hT hg_cont hg_per hx₂))
  · exact (sInf_le_of_periodic_Ici hT hg_cont hg_per hx₂).trans_lt
      (hgt.trans_le (le_sSup_of_periodic_Ici hT hg_cont hg_per hx₁))

private lemma abs_sin_cos_le_sqrt (a b x : ℝ) :
    |a * Real.sin x + b * Real.cos x| ≤ √(a ^ 2 + b ^ 2) := by
  have hsq : (a * Real.sin x + b * Real.cos x) ^ 2 ≤ √(a ^ 2 + b ^ 2) ^ 2 := by
    rw [Real.sq_sqrt (by positivity)]
    calc
      (a * Real.sin x + b * Real.cos x) ^ 2
          ≤ (a * Real.sin x + b * Real.cos x) ^ 2 + (a * Real.cos x - b * Real.sin x) ^ 2 :=
        le_add_of_nonneg_right (sq_nonneg _)
      _ = (a ^ 2 + b ^ 2) * (Real.sin x ^ 2 + Real.cos x ^ 2) := by ring
      _ = a ^ 2 + b ^ 2 := by rw [Real.sin_sq_add_cos_sq, mul_one]
  exact abs_le.mpr (abs_le_of_sq_le_sq' hsq (Real.sqrt_nonneg _))

private lemma exists_mem_Icc_sin_cos_eq_sqrt (a b : ℝ) :
    ∃ x ∈ Icc (0 : ℝ) (2 * Real.pi), a * Real.sin x + b * Real.cos x = √(a ^ 2 + b ^ 2) := by
  by_cases h0 : a ^ 2 + b ^ 2 = 0
  · refine ⟨0, ⟨le_rfl, by positivity⟩, ?_⟩
    have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    simp [ha, hb]
  · have hpos : 0 < a ^ 2 + b ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h0)
    set R : ℝ := √(a ^ 2 + b ^ 2)
    have hR : 0 < R := Real.sqrt_pos.mpr hpos
    set u : ℝ := b / R
    set v : ℝ := a / R
    have huv : u ^ 2 + v ^ 2 = 1 := by
      dsimp only [u, v]
      rw [div_pow, div_pow, ← add_div, add_comm (b ^ 2) (a ^ 2), Real.sq_sqrt hpos.le,
        div_self hpos.ne']
    have hu_bds := abs_le_of_sq_le_sq' (show u ^ 2 ≤ 1 ^ 2 by linarith [sq_nonneg v]) zero_le_one
    set θ : ℝ := Real.arccos u
    have hθ0 : 0 ≤ θ := Real.arccos_nonneg u
    have hθπ : θ ≤ Real.pi := Real.arccos_le_pi u
    have hcosθ : Real.cos θ = u := Real.cos_arccos hu_bds.1 hu_bds.2
    have hsinθ : Real.sin θ = |v| := by
      rw [Real.sin_arccos, show 1 - u ^ 2 = v ^ 2 by linarith, Real.sqrt_sq_eq_abs]
    have hcalc : a * v + b * u = R := by
      dsimp only [u, v]
      rw [show a * (a / R) + b * (b / R) = (a ^ 2 + b ^ 2) / R by ring,
        ← Real.sq_sqrt hpos.le, sq, mul_div_cancel_right₀ R hR.ne']
    by_cases hv : 0 ≤ v
    · exact ⟨θ, ⟨hθ0, hθπ.trans (by linarith [Real.pi_pos])⟩, by
        rw [hcosθ, hsinθ, abs_of_nonneg hv, hcalc]⟩
    · refine ⟨2 * Real.pi - θ, ⟨by linarith, by linarith⟩, ?_⟩
      rw [show 2 * Real.pi - θ = -θ + 2 * Real.pi by ring, Real.cos_add_two_pi, Real.cos_neg,
        Real.sin_add_two_pi, Real.sin_neg, hcosθ, hsinθ, abs_of_neg (not_le.mp hv), neg_neg,
        hcalc]

/-- Minimum of `a sin x + b cos x + c` over `[0, 2π]`. -/
theorem sInf_sin_cos_Icc (a b c : ℝ) :
    sInf ((fun x ↦ a * Real.sin x + b * Real.cos x + c) '' Icc 0 (2 * Real.pi)) =
      c - √(a ^ 2 + b ^ 2) := by
  obtain ⟨x₀, hx₀, heq⟩ := exists_mem_Icc_sin_cos_eq_sqrt (-a) (-b)
  have heq' : a * Real.sin x₀ + b * Real.cos x₀ + c = c - √(a ^ 2 + b ^ 2) := by
    have h1 : √((-a) ^ 2 + (-b) ^ 2) = √(a ^ 2 + b ^ 2) := by ring_nf
    linarith
  refine IsLeast.csInf_eq ⟨⟨x₀, hx₀, heq'⟩, ?_⟩
  rintro _ ⟨x, _, rfl⟩
  linarith [(abs_le.mp (abs_sin_cos_le_sqrt a b x)).1]

/-- Maximum of `a sin x + b cos x + c` over `[0, 2π]`. -/
theorem sSup_sin_cos_Icc (a b c : ℝ) :
    sSup ((fun x ↦ a * Real.sin x + b * Real.cos x + c) '' Icc 0 (2 * Real.pi)) =
      c + √(a ^ 2 + b ^ 2) := by
  obtain ⟨x₀, hx₀, heq⟩ := exists_mem_Icc_sin_cos_eq_sqrt a b
  refine IsGreatest.csSup_eq ⟨⟨x₀, hx₀, by linarith⟩, ?_⟩
  rintro _ ⟨x, _, rfl⟩
  linarith [(abs_le.mp (abs_sin_cos_le_sqrt a b x)).2]

/-- `Filter.liminf` of `a sin(ω t) + b cos(ω t) + c` along a continuous unbounded phase `ω`. -/
theorem liminf_sin_cos_unbounded {ω : ℝ → ℝ} (a b c : ℝ)
    (hω_cont : ∃ t₀, ContinuousOn ω (Ici t₀)) (hω_top : Tendsto ω atTop atTop) :
    Filter.liminf (fun t ↦ a * Real.sin (ω t) + b * Real.cos (ω t) + c) atTop =
      c - √(a ^ 2 + b ^ 2) := by
  have hg_cont : Continuous (fun x ↦ a * Real.sin x + b * Real.cos x + c) := by fun_prop
  rw [liminf_comp_unbounded_periodic (g := fun x ↦ a * Real.sin x + b * Real.cos x + c)
      Real.two_pi_pos hg_cont.continuousOn
      (fun x _ ↦ by rw [Real.sin_add_two_pi, Real.cos_add_two_pi]) hω_cont hω_top,
    sInf_sin_cos_Icc]

/-- `Filter.limsup` of `a sin(ω t) + b cos(ω t) + c` along a continuous unbounded phase `ω`. -/
theorem limsup_sin_cos_unbounded {ω : ℝ → ℝ} (a b c : ℝ)
    (hω_cont : ∃ t₀, ContinuousOn ω (Ici t₀)) (hω_top : Tendsto ω atTop atTop) :
    Filter.limsup (fun t ↦ a * Real.sin (ω t) + b * Real.cos (ω t) + c) atTop =
      c + √(a ^ 2 + b ^ 2) := by
  have hg_cont : Continuous (fun x ↦ a * Real.sin x + b * Real.cos x + c) := by fun_prop
  rw [limsup_comp_unbounded_periodic (g := fun x ↦ a * Real.sin x + b * Real.cos x + c)
      Real.two_pi_pos hg_cont.continuousOn
      (fun x _ ↦ by rw [Real.sin_add_two_pi, Real.cos_add_two_pi]) hω_cont hω_top,
    sSup_sin_cos_Icc]

private lemma phase_mul_log_add_one {m : ℝ} (hm : 0 < m) :
    (∃ t₀, ContinuousOn (fun t : ℝ ↦ m * Real.log (t + 1)) (Ici t₀)) ∧
      Tendsto (fun t : ℝ ↦ m * Real.log (t + 1)) atTop atTop :=
  ⟨⟨0, continuousOn_const.mul ((Real.continuousOn_log.comp
      (continuous_id.add continuous_const).continuousOn)
      fun t (ht : 0 ≤ t) ↦ (by linarith : (0 : ℝ) < t + 1).ne')⟩,
    Tendsto.const_mul_atTop hm
      (Real.tendsto_log_atTop.comp (tendsto_id.atTop_add tendsto_const_nhds))⟩

private lemma phase_mul_log_sqrt_four_mul {m : ℝ} (hm : 0 < m) :
    (∃ t₀, ContinuousOn (fun t : ℝ ↦ m * Real.log √(4 * t)) (Ici t₀)) ∧
      Tendsto (fun t : ℝ ↦ m * Real.log √(4 * t)) atTop atTop :=
  ⟨⟨1, continuousOn_const.mul (Real.continuousOn_log.comp
      (Real.continuous_sqrt.comp (continuous_const.mul continuous_id)).continuousOn
      fun t (ht : 1 ≤ t) ↦ (Real.sqrt_pos.mpr (by linarith)).ne')⟩,
    Tendsto.const_mul_atTop hm (Real.tendsto_log_atTop.comp
      (Real.tendsto_sqrt_atTop.comp (Tendsto.const_mul_atTop (by positivity) tendsto_id)))⟩

private lemma phase_log_log_add_two :
    (∃ t₀, ContinuousOn (fun t : ℝ ↦ Real.log (Real.log (t + 2))) (Ici t₀)) ∧
      Tendsto (fun t : ℝ ↦ Real.log (Real.log (t + 2))) atTop atTop :=
  ⟨⟨1, Real.continuousOn_log.comp (Real.continuousOn_log.comp
      (continuous_id.add continuous_const).continuousOn
      fun t (ht : 1 ≤ t) ↦ (by linarith : (0 : ℝ) < t + 2).ne')
      fun t (ht : 1 ≤ t) ↦ (Real.log_pos (by linarith)).ne'⟩,
    Real.tendsto_log_atTop.comp
      (Real.tendsto_log_atTop.comp (tendsto_id.atTop_add tendsto_const_nhds))⟩

private lemma phase_log_log_sqrt_four_mul :
    (∃ t₀, ContinuousOn (fun t : ℝ ↦ Real.log (Real.log √(4 * t))) (Ici t₀)) ∧
      Tendsto (fun t : ℝ ↦ Real.log (Real.log √(4 * t))) atTop atTop := by
  refine ⟨⟨1, Real.continuousOn_log.comp (Real.continuousOn_log.comp
      (Real.continuous_sqrt.comp (continuous_const.mul continuous_id)).continuousOn
      fun t (ht : 1 ≤ t) ↦ (Real.sqrt_pos.mpr (by linarith)).ne') fun t (ht : 1 ≤ t) ↦ ?_⟩,
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp
      (Real.tendsto_sqrt_atTop.comp (Tendsto.const_mul_atTop (by positivity) tendsto_id)))⟩
  exact (Real.log_pos (Real.sqrt_one ▸ Real.sqrt_lt_sqrt zero_le_one (by linarith))).ne'

private lemma phase_log :
    (∃ t₀, ContinuousOn Real.log (Ici t₀)) ∧ Tendsto Real.log atTop atTop :=
  ⟨⟨1, Real.continuousOn_log.mono fun t (ht : 1 ≤ t) ↦ (zero_lt_one.trans_le ht).ne'⟩,
    Real.tendsto_log_atTop⟩

/-- `Filter.liminf` of `a sin(m log(t + 1)) + b cos(m log(t + 1)) + c` for `m > 0`. -/
theorem liminf_sin_cos_mul_log_add_one {m : ℝ} (hm : 0 < m) (a b c : ℝ) :
    Filter.liminf (fun t ↦ a * Real.sin (m * Real.log (t + 1)) +
      b * Real.cos (m * Real.log (t + 1)) + c) atTop = c - √(a ^ 2 + b ^ 2) :=
  liminf_sin_cos_unbounded a b c (phase_mul_log_add_one hm).1 (phase_mul_log_add_one hm).2

/-- `Filter.limsup` of `a sin(m log(t + 1)) + b cos(m log(t + 1)) + c` for `m > 0`. -/
theorem limsup_sin_cos_mul_log_add_one {m : ℝ} (hm : 0 < m) (a b c : ℝ) :
    Filter.limsup (fun t ↦ a * Real.sin (m * Real.log (t + 1)) +
      b * Real.cos (m * Real.log (t + 1)) + c) atTop = c + √(a ^ 2 + b ^ 2) :=
  limsup_sin_cos_unbounded a b c (phase_mul_log_add_one hm).1 (phase_mul_log_add_one hm).2

/-- `Filter.liminf` of `a sin(m log √(4 t)) + b cos(m log √(4 t)) + c` for `m > 0`. -/
theorem liminf_sin_cos_mul_log_sqrt_four_mul {m : ℝ} (hm : 0 < m) (a b c : ℝ) :
    Filter.liminf (fun t ↦ a * Real.sin (m * Real.log √(4 * t)) +
      b * Real.cos (m * Real.log √(4 * t)) + c) atTop = c - √(a ^ 2 + b ^ 2) :=
  liminf_sin_cos_unbounded a b c (phase_mul_log_sqrt_four_mul hm).1
    (phase_mul_log_sqrt_four_mul hm).2

/-- `Filter.limsup` of `a sin(m log √(4 t)) + b cos(m log √(4 t)) + c` for `m > 0`. -/
theorem limsup_sin_cos_mul_log_sqrt_four_mul {m : ℝ} (hm : 0 < m) (a b c : ℝ) :
    Filter.limsup (fun t ↦ a * Real.sin (m * Real.log √(4 * t)) +
      b * Real.cos (m * Real.log √(4 * t)) + c) atTop = c + √(a ^ 2 + b ^ 2) :=
  limsup_sin_cos_unbounded a b c (phase_mul_log_sqrt_four_mul hm).1
    (phase_mul_log_sqrt_four_mul hm).2

/-- `Filter.liminf` of `a sin(log(log(t + 2))) + b cos(log(log(t + 2))) + c`. -/
theorem liminf_sin_cos_log_log_add_two (a b c : ℝ) :
    Filter.liminf (fun t ↦ a * Real.sin (Real.log (Real.log (t + 2))) +
      b * Real.cos (Real.log (Real.log (t + 2))) + c) atTop = c - √(a ^ 2 + b ^ 2) :=
  liminf_sin_cos_unbounded a b c phase_log_log_add_two.1 phase_log_log_add_two.2

/-- `Filter.limsup` of `a sin(log(log(t + 2))) + b cos(log(log(t + 2))) + c`. -/
theorem limsup_sin_cos_log_log_add_two (a b c : ℝ) :
    Filter.limsup (fun t ↦ a * Real.sin (Real.log (Real.log (t + 2))) +
      b * Real.cos (Real.log (Real.log (t + 2))) + c) atTop = c + √(a ^ 2 + b ^ 2) :=
  limsup_sin_cos_unbounded a b c phase_log_log_add_two.1 phase_log_log_add_two.2

/-- `Filter.liminf` of `a sin(log(log √(4 t))) + b cos(log(log √(4 t))) + c`. -/
theorem liminf_sin_cos_log_log_sqrt_four_mul (a b c : ℝ) :
    Filter.liminf (fun t ↦ a * Real.sin (Real.log (Real.log √(4 * t))) +
      b * Real.cos (Real.log (Real.log √(4 * t))) + c) atTop = c - √(a ^ 2 + b ^ 2) :=
  liminf_sin_cos_unbounded a b c phase_log_log_sqrt_four_mul.1 phase_log_log_sqrt_four_mul.2

/-- `Filter.limsup` of `a sin(log(log √(4 t))) + b cos(log(log √(4 t))) + c`. -/
theorem limsup_sin_cos_log_log_sqrt_four_mul (a b c : ℝ) :
    Filter.limsup (fun t ↦ a * Real.sin (Real.log (Real.log √(4 * t))) +
      b * Real.cos (Real.log (Real.log √(4 * t))) + c) atTop = c + √(a ^ 2 + b ^ 2) :=
  limsup_sin_cos_unbounded a b c phase_log_log_sqrt_four_mul.1 phase_log_log_sqrt_four_mul.2

/-- `Filter.liminf` of `a sin(log t) + b cos(log t) + c`. -/
theorem liminf_sin_cos_log (a b c : ℝ) :
    Filter.liminf (fun t ↦ a * Real.sin (Real.log t) + b * Real.cos (Real.log t) + c) atTop =
      c - √(a ^ 2 + b ^ 2) :=
  liminf_sin_cos_unbounded a b c phase_log.1 phase_log.2

/-- `Filter.limsup` of `a sin(log t) + b cos(log t) + c`. -/
theorem limsup_sin_cos_log (a b c : ℝ) :
    Filter.limsup (fun t ↦ a * Real.sin (Real.log t) + b * Real.cos (Real.log t) + c) atTop =
      c + √(a ^ 2 + b ^ 2) :=
  limsup_sin_cos_unbounded a b c phase_log.1 phase_log.2

/-! ### 3. Logarithmic-versus-$2\pi$-periodic phase decoupling -/

/-- For `m > 0`, a continuous `2π`-periodic function `g₁` on `[0, ∞)`, a `2π`-periodic function
`g₂` on `[0, ∞)`, and points `x₀ ≥ 0`, `y₀ ≥ 0`, there exists a sequence `τ_j ≥ 0` tending to
`+∞` along which `g₁(m log(τ_j + 1)) → g₁(x₀)` and `g₂(τ_j) = g₂(y₀)` for every `j`. -/
theorem exists_seq_tendsto_log_periodic_Ici {g₁ g₂ : ℝ → ℝ} {m x₀ y₀ : ℝ} (hm : 0 < m)
    (hg₁_cont : ContinuousOn g₁ (Ici 0)) (hg₁_per : ∀ x ≥ 0, g₁ (x + 2 * Real.pi) = g₁ x)
    (hg₂_per : ∀ y ≥ 0, g₂ (y + 2 * Real.pi) = g₂ y) (hx₀ : 0 ≤ x₀) (hy₀ : 0 ≤ y₀) :
    ∃ τ : ℕ → ℝ, (∀ j, 0 ≤ τ j) ∧ Tendsto τ atTop atTop ∧
      Tendsto (fun j ↦ g₁ (m * Real.log (τ j + 1))) atTop (𝓝 (g₁ x₀)) ∧
      ∀ j, g₂ (τ j) = g₂ y₀ := by
  set P : ℝ := 2 * Real.pi
  have hP : 0 < P := Real.two_pi_pos
  set x₁ : ℝ := x₀ + P
  have hx₁_pos : 0 < x₁ := by positivity
  have hcont_at : ContinuousAt g₁ x₁ := hg₁_cont.continuousAt (Ici_mem_nhds hx₁_pos)
  have hex : ∀ j : ℕ, ∃ t : ℝ, (j : ℝ) ≤ t ∧
      |g₁ (m * Real.log (t + 1)) - g₁ x₀| < 1 / ((j : ℝ) + 1) ∧ g₂ t = g₂ y₀ := fun j ↦ by
    obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ :=
      Metric.continuousAt_iff.mp hcont_at (1 / ((j : ℝ) + 1)) (by positivity)
    set δ : ℝ := min δ₀ (x₁ / 2)
    have hδ_pos : 0 < δ := lt_min hδ₀_pos (half_pos hx₁_pos)
    set a : ℕ → ℝ := fun k ↦ Real.exp ((x₁ + (k : ℝ) * P - δ) / m) - 1
    set b : ℕ → ℝ := fun k ↦ Real.exp ((x₁ + (k : ℝ) * P + δ) / m) - 1
    have hmulP : Tendsto (fun k : ℕ ↦ (k : ℝ) * P) atTop atTop :=
      Tendsto.atTop_mul_const hP tendsto_natCast_atTop_atTop
    have ha_top : Tendsto a atTop atTop :=
      (Real.tendsto_exp_atTop.comp
        (((tendsto_const_nhds.add_atTop hmulP).atTop_add
          tendsto_const_nhds).atTop_div_const hm)).atTop_add tendsto_const_nhds
    have hdiff_top : Tendsto (fun k : ℕ ↦ b k - a k) atTop atTop := by
      have hc : 0 < Real.exp (δ / m) - Real.exp (-δ / m) :=
        sub_pos.mpr (Real.exp_lt_exp.mpr (div_lt_div_of_pos_right (by linarith) hm))
      have hrew : (fun k : ℕ ↦ b k - a k) = fun k : ℕ ↦
          Real.exp ((x₁ + (k : ℝ) * P) / m) * (Real.exp (δ / m) - Real.exp (-δ / m)) := by
        ext k; dsimp only [a, b]
        rw [add_div, show (x₁ + (k : ℝ) * P - δ) / m = (x₁ + (k : ℝ) * P) / m + (-δ / m) by ring,
          Real.exp_add, Real.exp_add]; ring
      rw [hrew]
      exact Tendsto.atTop_mul_const hc
        (Real.tendsto_exp_atTop.comp ((tendsto_const_nhds.add_atTop hmulP).atTop_div_const hm))
    obtain ⟨k, hak, hlen⟩ := ((ha_top.eventually_ge_atTop (max (j : ℝ) y₀)).and
      (hdiff_top.eventually_gt_atTop P)).exists
    have hy₀_ak : y₀ ≤ a k := (le_max_right (j : ℝ) y₀).trans hak
    have hj_ak : (j : ℝ) ≤ a k := (le_max_left (j : ℝ) y₀).trans hak
    set q : ℕ := ⌊(a k - y₀) / P⌋₊ + 1
    set t : ℝ := y₀ + (q : ℝ) * P
    have hat : a k < t := by
      have h1 : (a k - y₀) / P < (q : ℝ) := by
        dsimp only [q]; exact_mod_cast Nat.lt_floor_add_one ((a k - y₀) / P)
      linarith [(div_lt_iff₀ hP).mp h1]
    have htb : t < b k := by
      have h1 := (le_div_iff₀ hP).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr hy₀_ak) hP.le))
      have h2 : (q : ℝ) * P = (⌊(a k - y₀) / P⌋₊ : ℝ) * P + P := by
        dsimp only [q]; push_cast; ring
      linarith
    have ht1_pos : 0 < t + 1 := by linarith [Nat.cast_nonneg (α := ℝ) j, hj_ak]
    have hlog_lo : x₁ + (k : ℝ) * P - δ < m * Real.log (t + 1) := by
      have hlog := (Real.log_lt_log_iff (Real.exp_pos _) ht1_pos).mpr
        (by dsimp only [a] at hat; linarith : Real.exp ((x₁ + (k : ℝ) * P - δ) / m) < t + 1)
      rw [Real.log_exp] at hlog; linarith [(div_lt_iff₀ hm).mp hlog]
    have hlog_hi : m * Real.log (t + 1) < x₁ + (k : ℝ) * P + δ := by
      have hlog := (Real.log_lt_log_iff ht1_pos (Real.exp_pos _)).mpr
        (by dsimp only [b] at htb; linarith : t + 1 < Real.exp ((x₁ + (k : ℝ) * P + δ) / m))
      rw [Real.log_exp] at hlog; linarith [(lt_div_iff₀ hm).mp hlog]
    set w₀ : ℝ := m * Real.log (t + 1) - (k : ℝ) * P
    have hw₀_dist : |w₀ - x₁| < δ := abs_lt.mpr ⟨by dsimp [w₀]; linarith, by dsimp [w₀]; linarith⟩
    have hw₀_nonneg : 0 ≤ w₀ := by linarith [min_le_right δ₀ (x₁ / 2), (abs_lt.mp hw₀_dist).1]
    refine ⟨t, hj_ak.trans hat.le, ?_, periodic_Ici_nat_mul hP.le hg₂_per hy₀ q⟩
    rw [show m * Real.log (t + 1) = w₀ + (k : ℝ) * P by dsimp [w₀]; ring,
      periodic_Ici_nat_mul hP.le hg₁_per hw₀_nonneg k, ← hg₁_per x₀ hx₀, ← Real.dist_eq]
    exact hδ₀ (by rw [Real.dist_eq]; exact hw₀_dist.trans_le (min_le_left _ _))
  choose τ hτ_ge hτ_g₁ hτ_g₂ using hex
  refine ⟨τ, fun j ↦ (Nat.cast_nonneg j).trans (hτ_ge j),
    tendsto_atTop_mono hτ_ge tendsto_natCast_atTop_atTop, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_,
    hτ_g₂⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine ⟨N, fun j hj ↦ ?_⟩
  rw [Real.dist_eq]
  have hNj : (1 : ℝ) / ε < (j : ℝ) + 1 := hN.trans_le (by exact_mod_cast Nat.le_succ_of_le hj)
  exact (hτ_g₁ j).trans
    ((div_lt_iff₀ (by positivity)).mpr (((div_lt_iff₀ hε).mp hNj).trans_eq (mul_comm _ _)))

/-- Global `Function.Periodic` version of `exists_seq_tendsto_log_periodic_Ici` for arbitrary
`x₀ y₀ : ℝ`. -/
theorem exists_seq_tendsto_log_periodic {g₁ g₂ : ℝ → ℝ} {m : ℝ} (hm : 0 < m)
    (hg₁_cont : Continuous g₁) (hg₁_per : Function.Periodic g₁ (2 * Real.pi))
    (hg₂_per : Function.Periodic g₂ (2 * Real.pi)) (x₀ y₀ : ℝ) :
    ∃ τ : ℕ → ℝ, (∀ j, 0 ≤ τ j) ∧ Tendsto τ atTop atTop ∧
      Tendsto (fun j ↦ g₁ (m * Real.log (τ j + 1))) atTop (𝓝 (g₁ x₀)) ∧
      ∀ j, g₂ (τ j) = g₂ y₀ := by
  set P : ℝ := 2 * Real.pi
  have hP : 0 < P := Real.two_pi_pos
  have hmod : ∀ {g : ℝ → ℝ}, Function.Periodic g P → ∀ z : ℝ, g (P * Int.fract (z / P)) = g z :=
    fun hg z ↦ by
      rw [Int.fract, mul_sub, mul_div_cancel₀ _ hP.ne', mul_comm (P) _, hg.sub_int_mul_eq]
  obtain ⟨τ, hτ0, hτ_top, hτ_g₁, hτ_g₂⟩ := exists_seq_tendsto_log_periodic_Ici hm
    hg₁_cont.continuousOn (fun x _ ↦ hg₁_per x) (fun y _ ↦ hg₂_per y)
    (mul_nonneg hP.le (Int.fract_nonneg (x₀ / P)))
    (mul_nonneg hP.le (Int.fract_nonneg (y₀ / P)))
  rw [hmod hg₁_per x₀] at hτ_g₁
  exact ⟨τ, hτ0, hτ_top, hτ_g₁, fun j ↦ (hτ_g₂ j).trans (hmod hg₂_per y₀)⟩

/-- Phase decoupling for `Filter.liminf` of `g₁(m log(τ + 1)) + g₂(τ)` (`2π`-periodic on
`[0, ∞)`). -/
theorem liminf_log_periodic_add_periodic_Ici {g₁ g₂ : ℝ → ℝ} {m : ℝ} (hm : 0 < m)
    (hg₁_cont : ContinuousOn g₁ (Ici 0)) (hg₁_per : ∀ x ≥ 0, g₁ (x + 2 * Real.pi) = g₁ x)
    (hg₂_cont : ContinuousOn g₂ (Ici 0)) (hg₂_per : ∀ y ≥ 0, g₂ (y + 2 * Real.pi) = g₂ y) :
    Filter.liminf (fun τ ↦ g₁ (m * Real.log (τ + 1)) + g₂ τ) atTop =
      sInf (g₁ '' Icc 0 (2 * Real.pi)) + sInf (g₂ '' Icc 0 (2 * Real.pi)) := by
  have hP : 0 < 2 * Real.pi := Real.two_pi_pos
  rcases (isCompact_Icc.image_of_continuousOn (hg₁_cont.mono Icc_subset_Ici_self)).sInf_mem
      ((nonempty_Icc.mpr hP.le).image g₁) with ⟨x₀, hx₀, hg₁_x₀⟩
  rcases (isCompact_Icc.image_of_continuousOn (hg₂_cont.mono Icc_subset_Ici_self)).sInf_mem
      ((nonempty_Icc.mpr hP.le).image g₂) with ⟨y₀, hy₀, hg₂_y₀⟩
  obtain ⟨τ, _, hτ_top, hτ_g₁, hτ_g₂⟩ :=
    exists_seq_tendsto_log_periodic_Ici hm hg₁_cont hg₁_per hg₂_per hx₀.1 hy₀.1
  refine liminf_eq_of_eventually_ge_of_tendsto
    ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ add_le_add
      (sInf_le_of_periodic_Ici hP hg₁_cont hg₁_per
        (mul_nonneg hm.le (Real.log_nonneg (by linarith))))
      (sInf_le_of_periodic_Ici hP hg₂_cont hg₂_per ht)) hτ_top ?_
  rw [← hg₁_x₀, ← hg₂_y₀]
  exact hτ_g₁.add (by simp_rw [hτ_g₂]; exact tendsto_const_nhds)

/-- Phase decoupling for `Filter.limsup` of `g₁(m log(τ + 1)) + g₂(τ)` (`2π`-periodic on
`[0, ∞)`). -/
theorem limsup_log_periodic_add_periodic_Ici {g₁ g₂ : ℝ → ℝ} {m : ℝ} (hm : 0 < m)
    (hg₁_cont : ContinuousOn g₁ (Ici 0)) (hg₁_per : ∀ x ≥ 0, g₁ (x + 2 * Real.pi) = g₁ x)
    (hg₂_cont : ContinuousOn g₂ (Ici 0)) (hg₂_per : ∀ y ≥ 0, g₂ (y + 2 * Real.pi) = g₂ y) :
    Filter.limsup (fun τ ↦ g₁ (m * Real.log (τ + 1)) + g₂ τ) atTop =
      sSup (g₁ '' Icc 0 (2 * Real.pi)) + sSup (g₂ '' Icc 0 (2 * Real.pi)) := by
  have hP : 0 < 2 * Real.pi := Real.two_pi_pos
  rcases (isCompact_Icc.image_of_continuousOn (hg₁_cont.mono Icc_subset_Ici_self)).sSup_mem
      ((nonempty_Icc.mpr hP.le).image g₁) with ⟨x₀, hx₀, hg₁_x₀⟩
  rcases (isCompact_Icc.image_of_continuousOn (hg₂_cont.mono Icc_subset_Ici_self)).sSup_mem
      ((nonempty_Icc.mpr hP.le).image g₂) with ⟨y₀, hy₀, hg₂_y₀⟩
  obtain ⟨τ, _, hτ_top, hτ_g₁, hτ_g₂⟩ :=
    exists_seq_tendsto_log_periodic_Ici hm hg₁_cont hg₁_per hg₂_per hx₀.1 hy₀.1
  refine limsup_eq_of_eventually_le_of_tendsto
    ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ add_le_add
      (le_sSup_of_periodic_Ici hP hg₁_cont hg₁_per
        (mul_nonneg hm.le (Real.log_nonneg (by linarith))))
      (le_sSup_of_periodic_Ici hP hg₂_cont hg₂_per ht)) hτ_top ?_
  rw [← hg₁_x₀, ← hg₂_y₀]
  exact hτ_g₁.add (by simp_rw [hτ_g₂]; exact tendsto_const_nhds)

/-- Phase decoupling for `Filter.liminf` of `g₁(m log(τ + 1)) + g₂(τ)` for continuous
`2π`-periodic functions on `ℝ`. -/
theorem liminf_log_periodic_add_periodic {g₁ g₂ : ℝ → ℝ} {m : ℝ} (hm : 0 < m)
    (hg₁_cont : Continuous g₁) (hg₁_per : Function.Periodic g₁ (2 * Real.pi))
    (hg₂_cont : Continuous g₂) (hg₂_per : Function.Periodic g₂ (2 * Real.pi)) :
    Filter.liminf (fun τ ↦ g₁ (m * Real.log (τ + 1)) + g₂ τ) atTop =
      sInf (g₁ '' Icc 0 (2 * Real.pi)) + sInf (g₂ '' Icc 0 (2 * Real.pi)) :=
  liminf_log_periodic_add_periodic_Ici hm hg₁_cont.continuousOn (fun x _ ↦ hg₁_per x)
    hg₂_cont.continuousOn (fun y _ ↦ hg₂_per y)

/-- Phase decoupling for `Filter.limsup` of `g₁(m log(τ + 1)) + g₂(τ)` for continuous
`2π`-periodic functions on `ℝ`. -/
theorem limsup_log_periodic_add_periodic {g₁ g₂ : ℝ → ℝ} {m : ℝ} (hm : 0 < m)
    (hg₁_cont : Continuous g₁) (hg₁_per : Function.Periodic g₁ (2 * Real.pi))
    (hg₂_cont : Continuous g₂) (hg₂_per : Function.Periodic g₂ (2 * Real.pi)) :
    Filter.limsup (fun τ ↦ g₁ (m * Real.log (τ + 1)) + g₂ τ) atTop =
      sSup (g₁ '' Icc 0 (2 * Real.pi)) + sSup (g₂ '' Icc 0 (2 * Real.pi)) :=
  limsup_log_periodic_add_periodic_Ici hm hg₁_cont.continuousOn (fun x _ ↦ hg₁_per x)
    hg₂_cont.continuousOn (fun y _ ↦ hg₂_per y)

/-- Phase decoupling specialization for `C₁ sin(m log(τ + 1)) + C₂ + g₂(τ)` (`Filter.liminf`,
`2π`-periodic on `[0, ∞)`). -/
theorem liminf_sin_log_add_periodic_Ici {g₂ : ℝ → ℝ} {m C₁ C₂ : ℝ} (hm : 0 < m) (hC₁ : 0 ≤ C₁)
    (hg₂_cont : ContinuousOn g₂ (Ici 0)) (hg₂_per : ∀ y ≥ 0, g₂ (y + 2 * Real.pi) = g₂ y) :
    Filter.liminf (fun τ ↦ C₁ * Real.sin (m * Real.log (τ + 1)) + C₂ + g₂ τ) atTop =
      -C₁ + C₂ + sInf (g₂ '' Icc 0 (2 * Real.pi)) := by
  have hg₁_cont : ContinuousOn (fun x ↦ C₁ * Real.sin x + C₂) (Ici 0) := by fun_prop
  rw [liminf_log_periodic_add_periodic_Ici (g₁ := fun x ↦ C₁ * Real.sin x + C₂)
      hm hg₁_cont (fun x _ ↦ by rw [Real.sin_add_two_pi]) hg₂_cont hg₂_per]
  have hsInf := sInf_sin_cos_Icc C₁ 0 C₂
  simp only [zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Real.sqrt_sq hC₁] at hsInf
  rw [hsInf]; ring

/-- Phase decoupling specialization for `C₁ sin(m log(τ + 1)) + C₂ + g₂(τ)` (`Filter.limsup`,
`2π`-periodic on `[0, ∞)`). -/
theorem limsup_sin_log_add_periodic_Ici {g₂ : ℝ → ℝ} {m C₁ C₂ : ℝ} (hm : 0 < m) (hC₁ : 0 ≤ C₁)
    (hg₂_cont : ContinuousOn g₂ (Ici 0)) (hg₂_per : ∀ y ≥ 0, g₂ (y + 2 * Real.pi) = g₂ y) :
    Filter.limsup (fun τ ↦ C₁ * Real.sin (m * Real.log (τ + 1)) + C₂ + g₂ τ) atTop =
      C₁ + C₂ + sSup (g₂ '' Icc 0 (2 * Real.pi)) := by
  have hg₁_cont : ContinuousOn (fun x ↦ C₁ * Real.sin x + C₂) (Ici 0) := by fun_prop
  rw [limsup_log_periodic_add_periodic_Ici (g₁ := fun x ↦ C₁ * Real.sin x + C₂)
      hm hg₁_cont (fun x _ ↦ by rw [Real.sin_add_two_pi]) hg₂_cont hg₂_per]
  have hsSup := sSup_sin_cos_Icc C₁ 0 C₂
  simp only [zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Real.sqrt_sq hC₁] at hsSup
  rw [hsSup]; ring

/-- Phase decoupling specialization for `C₁ sin(m log(τ + 1)) + C₂ + g₂(τ)` (`Filter.liminf`,
globally `2π`-periodic `g₂`). -/
theorem liminf_sin_log_add_periodic {g₂ : ℝ → ℝ} {m C₁ C₂ : ℝ} (hm : 0 < m) (hC₁ : 0 ≤ C₁)
    (hg₂_cont : Continuous g₂) (hg₂_per : Function.Periodic g₂ (2 * Real.pi)) :
    Filter.liminf (fun τ ↦ C₁ * Real.sin (m * Real.log (τ + 1)) + C₂ + g₂ τ) atTop =
      -C₁ + C₂ + sInf (g₂ '' Icc 0 (2 * Real.pi)) :=
  liminf_sin_log_add_periodic_Ici hm hC₁ hg₂_cont.continuousOn fun y _ ↦ hg₂_per y

/-- Phase decoupling specialization for `C₁ sin(m log(τ + 1)) + C₂ + g₂(τ)` (`Filter.limsup`,
globally `2π`-periodic `g₂`). -/
theorem limsup_sin_log_add_periodic {g₂ : ℝ → ℝ} {m C₁ C₂ : ℝ} (hm : 0 < m) (hC₁ : 0 ≤ C₁)
    (hg₂_cont : Continuous g₂) (hg₂_per : Function.Periodic g₂ (2 * Real.pi)) :
    Filter.limsup (fun τ ↦ C₁ * Real.sin (m * Real.log (τ + 1)) + C₂ + g₂ τ) atTop =
      C₁ + C₂ + sSup (g₂ '' Icc 0 (2 * Real.pi)) :=
  limsup_sin_log_add_periodic_Ici hm hC₁ hg₂_cont.continuousOn fun y _ ↦ hg₂_per y

/-! ### 4. Continuous $2\pi$-periodic zero-mean tent function -/

/-- Continuous `2π`-periodic two-lobe piecewise-linear tent function on `ℝ` with minimum `-a`,
maximum `b`, and zero average over `[0, 2π]` for `a > 0` and `b > 0`. -/
def periodicZeroMeanTent (a b τ : ℝ) : ℝ :=
  if Int.fract (τ / (2 * Real.pi)) ≤ a / (a + b) then
    b * (1 - |2 * Int.fract (τ / (2 * Real.pi)) / (a / (a + b)) - 1|)
  else
    -a * (1 - |2 * (Int.fract (τ / (2 * Real.pi)) - a / (a + b)) / (1 - a / (a + b)) - 1|)

/-- Unapplied function-level unfolding of `periodicZeroMeanTent`. -/
theorem periodicZeroMeanTent_def (a b : ℝ) :
    periodicZeroMeanTent a b = fun τ ↦
      if Int.fract (τ / (2 * Real.pi)) ≤ a / (a + b) then
        b * (1 - |2 * Int.fract (τ / (2 * Real.pi)) / (a / (a + b)) - 1|)
      else
        -a * (1 - |2 * (Int.fract (τ / (2 * Real.pi)) - a / (a + b)) /
          (1 - a / (a + b)) - 1|) := by
  rfl

/-- Pointwise evaluation of `periodicZeroMeanTent`. -/
@[simp, grind =]
theorem periodicZeroMeanTent_apply (a b τ : ℝ) :
    periodicZeroMeanTent a b τ =
      if Int.fract (τ / (2 * Real.pi)) ≤ a / (a + b) then
        b * (1 - |2 * Int.fract (τ / (2 * Real.pi)) / (a / (a + b)) - 1|)
      else
        -a * (1 - |2 * (Int.fract (τ / (2 * Real.pi)) - a / (a + b)) /
          (1 - a / (a + b)) - 1|) := by
  rfl

private def unitTent (a b u : ℝ) : ℝ :=
  if u ≤ a / (a + b) then b * (1 - |2 * u / (a / (a + b)) - 1|)
  else -a * (1 - |2 * (u - a / (a + b)) / (1 - a / (a + b)) - 1|)

private lemma periodicZeroMeanTent_eq_unitTent (a b τ : ℝ) :
    periodicZeroMeanTent a b τ = unitTent a b (Int.fract (τ / (2 * Real.pi))) :=
  rfl

private lemma tent_theta_bounds {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 < a / (a + b) ∧ a / (a + b) < 1 :=
  ⟨div_pos ha (add_pos ha hb), (div_lt_one (add_pos ha hb)).mpr (lt_add_of_pos_right a hb)⟩

private lemma unitTent_zero {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : unitTent a b 0 = 0 := by
  simp [unitTent, (tent_theta_bounds ha hb).1.le]

private lemma unitTent_one {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : unitTent a b 1 = 0 := by
  have hθ := (tent_theta_bounds ha hb).2
  rw [unitTent, ite_eq_right_iff.mpr fun h ↦ absurd (h.trans_lt hθ) (lt_irrefl 1),
    mul_div_cancel_right₀ 2 (sub_pos.mpr hθ).ne']
  norm_num

private lemma continuous_unitTent {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Continuous (unitTent a b) := by
  have hθ0 : 0 < a / (a + b) := (tent_theta_bounds ha hb).1
  refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const fun u hu ↦ ?_
  rw [hu, mul_div_cancel_right₀ 2 hθ0.ne']
  norm_num

private lemma continuous_comp_fract {F : ℝ → ℝ} (hF : Continuous F) (h01 : F 0 = F 1) :
    Continuous (fun x : ℝ ↦ F (Int.fract x)) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  set n : ℤ := ⌊x₀⌋
  by_cases hlt : (n : ℝ) < x₀
  · have hcongr : (fun x : ℝ ↦ F (Int.fract x)) =ᶠ[𝓝 x₀] fun x : ℝ ↦ F (x - (n : ℝ)) := by
      filter_upwards [Ioo_mem_nhds hlt (Int.lt_floor_add_one x₀)] with x hx
      rw [Int.fract, Int.floor_eq_iff.mpr ⟨hx.1.le, hx.2⟩]
    exact ((hF.comp (continuous_id.sub continuous_const)).continuousAt).congr hcongr.symm
  · rw [le_antisymm (not_lt.mp hlt) (Int.floor_le x₀), Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.continuousAt_iff.mp hF.continuousAt ε hε
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp (hF.continuousAt (x := 1)) ε hε
    set δ : ℝ := min (1 / 2) (min δ₀ δ₁)
    refine ⟨δ, lt_min (by positivity) (lt_min hδ₀_pos hδ₁_pos), fun x hx ↦ ?_⟩
    rw [Real.dist_eq] at hx
    rw [Int.fract_intCast]
    have hδ_half : δ ≤ 1 / 2 := min_le_left _ _
    have hδ_0 : δ ≤ δ₀ := (min_le_right _ _).trans (min_le_left _ _)
    have hδ_1 : δ ≤ δ₁ := (min_le_right _ _).trans (min_le_right _ _)
    by_cases hnx : (n : ℝ) ≤ x
    · have hfl : ⌊x⌋ = n := Int.floor_eq_iff.mpr ⟨hnx, by linarith [(abs_lt.mp hx).2]⟩
      rw [Int.fract, hfl]
      exact hδ₀ (by rw [Real.dist_eq, sub_zero]; exact hx.trans_le hδ_0)
    · push Not at hnx
      have hfl : ⌊x⌋ = n - 1 := Int.floor_eq_iff.mpr
        ⟨by push_cast; linarith [(abs_lt.mp hx).1], by push_cast; linarith⟩
      rw [h01, Int.fract, hfl, show x - ((n - 1 : ℤ) : ℝ) = 1 + (x - (n : ℝ)) by push_cast; ring]
      refine hδ₁ ?_
      rw [Real.dist_eq, show 1 + (x - (n : ℝ)) - 1 = x - (n : ℝ) by ring]
      exact hx.trans_le hδ_1

/-- `periodicZeroMeanTent a b` is continuous on `ℝ` for `a > 0` and `b > 0`. -/
theorem continuous_periodicZeroMeanTent {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Continuous (periodicZeroMeanTent a b) :=
  (continuous_comp_fract (continuous_unitTent ha hb)
    ((unitTent_zero ha hb).trans (unitTent_one ha hb).symm)).comp
    (continuous_id.div_const (2 * Real.pi))

/-- `periodicZeroMeanTent a b` is `2π`-periodic on `ℝ`. -/
theorem periodic_periodicZeroMeanTent (a b : ℝ) :
    Function.Periodic (periodicZeroMeanTent a b) (2 * Real.pi) := fun τ ↦ by
  simp only [periodicZeroMeanTent_eq_unitTent]
  rw [add_div, div_self Real.two_pi_pos.ne', Int.fract_add_one]

private lemma unitTent_mem_Icc {a b u : ℝ} (ha : 0 < a) (hb : 0 < b) (hu : u ∈ Icc (0 : ℝ) 1) :
    unitTent a b u ∈ Icc (-a) b := by
  let θ : ℝ := a / (a + b)
  have hθ0 : 0 < θ := (tent_theta_bounds ha hb).1
  have hθ1 : 0 < 1 - θ := sub_pos.mpr (tent_theta_bounds ha hb).2
  change (if u ≤ θ then b * (1 - |2 * u / θ - 1|)
    else -a * (1 - |2 * (u - θ) / (1 - θ) - 1|)) ∈ Icc (-a) b
  split_ifs with hle
  · have hq0 : 0 ≤ 2 * u / θ := div_nonneg (by linarith [hu.1]) hθ0.le
    have hq2 : 2 * u / θ ≤ 2 := (div_le_iff₀ hθ0).mpr (by linarith)
    have h1 : 0 ≤ 1 - |2 * u / θ - 1| := sub_nonneg.mpr (abs_le.mpr ⟨by linarith, by linarith⟩)
    have h2 : 1 - |2 * u / θ - 1| ≤ 1 := sub_le_self _ (abs_nonneg _)
    exact ⟨(by linarith : -a ≤ 0).trans (mul_nonneg hb.le h1), mul_le_of_le_one_right hb.le h2⟩
  · push Not at hle
    have hq0 : 0 ≤ 2 * (u - θ) / (1 - θ) := div_nonneg (by linarith) hθ1.le
    have hq2 : 2 * (u - θ) / (1 - θ) ≤ 2 := (div_le_iff₀ hθ1).mpr (by linarith [hu.2])
    have h1 : 0 ≤ 1 - |2 * (u - θ) / (1 - θ) - 1| :=
      sub_nonneg.mpr (abs_le.mpr ⟨by linarith, by linarith⟩)
    have h2 : 1 - |2 * (u - θ) / (1 - θ) - 1| ≤ 1 := sub_le_self _ (abs_nonneg _)
    refine ⟨?_, (mul_nonpos_of_nonpos_of_nonneg (by linarith) h1).trans hb.le⟩
    nlinarith

/-- Lower bound `-a ≤ periodicZeroMeanTent a b τ` for all `τ : ℝ`. -/
theorem neg_le_periodicZeroMeanTent {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (τ : ℝ) :
    -a ≤ periodicZeroMeanTent a b τ :=
  (unitTent_mem_Icc ha hb ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩).1

/-- Upper bound `periodicZeroMeanTent a b τ ≤ b` for all `τ : ℝ`. -/
theorem periodicZeroMeanTent_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (τ : ℝ) :
    periodicZeroMeanTent a b τ ≤ b :=
  (unitTent_mem_Icc ha hb ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩).2

/-- Attainment of the minimum `-a` of `periodicZeroMeanTent a b` on `[0, 2π]`. -/
theorem exists_mem_Icc_periodicZeroMeanTent_eq_neg {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ τ ∈ Icc (0 : ℝ) (2 * Real.pi), periodicZeroMeanTent a b τ = -a := by
  let θ : ℝ := a / (a + b)
  have hθ0 : 0 < θ := (tent_theta_bounds ha hb).1
  have hθ1 : θ < 1 := (tent_theta_bounds ha hb).2
  let u₀ : ℝ := (1 + θ) / 2
  have hu₀ : u₀ ∈ Ico (0 : ℝ) 1 := ⟨by dsimp [u₀]; linarith, by dsimp [u₀]; linarith⟩
  refine ⟨2 * Real.pi * u₀, ⟨mul_nonneg Real.two_pi_pos.le hu₀.1,
    mul_le_of_le_one_right Real.two_pi_pos.le hu₀.2.le⟩, ?_⟩
  rw [periodicZeroMeanTent_eq_unitTent, mul_div_cancel_left₀ u₀ Real.two_pi_pos.ne',
    Int.fract_eq_self.mpr hu₀, unitTent,
    ite_eq_right_iff.mpr fun (h : u₀ ≤ θ) ↦ absurd h (by dsimp [u₀]; linarith)]
  have hmid : 2 * (u₀ - θ) / (1 - θ) = 1 := by
    rw [show 2 * (u₀ - θ) = 1 - θ by dsimp [u₀]; ring, div_self (sub_pos.mpr hθ1).ne']
  rw [hmid]; norm_num

/-- Attainment of the maximum `b` of `periodicZeroMeanTent a b` on `[0, 2π]`. -/
theorem exists_mem_Icc_periodicZeroMeanTent_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ τ ∈ Icc (0 : ℝ) (2 * Real.pi), periodicZeroMeanTent a b τ = b := by
  let θ : ℝ := a / (a + b)
  have hθ0 : 0 < θ := (tent_theta_bounds ha hb).1
  have hθ1 : θ < 1 := (tent_theta_bounds ha hb).2
  let u₀ : ℝ := θ / 2
  have hu₀ : u₀ ∈ Ico (0 : ℝ) 1 := ⟨by dsimp [u₀]; linarith, by dsimp [u₀]; linarith⟩
  refine ⟨2 * Real.pi * u₀, ⟨mul_nonneg Real.two_pi_pos.le hu₀.1,
    mul_le_of_le_one_right Real.two_pi_pos.le hu₀.2.le⟩, ?_⟩
  rw [periodicZeroMeanTent_eq_unitTent, mul_div_cancel_left₀ u₀ Real.two_pi_pos.ne',
    Int.fract_eq_self.mpr hu₀, unitTent,
    ite_eq_left_iff.mpr fun (h : ¬ u₀ ≤ θ) ↦ absurd (by dsimp [u₀]; linarith) h]
  rw [show 2 * u₀ = θ by dsimp [u₀]; ring, div_self hθ0.ne']; norm_num

/-- `periodicZeroMeanTent a b` is nonzero at a point in `[0, 2π]`. -/
theorem periodicZeroMeanTent_ne_zero {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ τ ∈ Icc (0 : ℝ) (2 * Real.pi), periodicZeroMeanTent a b τ ≠ 0 :=
  let ⟨τ, hτ, heq⟩ := exists_mem_Icc_periodicZeroMeanTent_eq ha hb; ⟨τ, hτ, heq.symm ▸ hb.ne'⟩

/-- `periodicZeroMeanTent a b` is not identically zero. -/
theorem periodicZeroMeanTent_fun_ne_zero {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    periodicZeroMeanTent a b ≠ 0 :=
  let ⟨τ, _, hne⟩ := periodicZeroMeanTent_ne_zero ha hb; fun h ↦ hne (congrFun h τ)

/-- Infimum of `periodicZeroMeanTent a b` over `[0, 2π]` equals `-a`. -/
theorem sInf_periodicZeroMeanTent {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    sInf (periodicZeroMeanTent a b '' Icc 0 (2 * Real.pi)) = -a := by
  obtain ⟨τ₀, hτ₀, heq⟩ := exists_mem_Icc_periodicZeroMeanTent_eq_neg ha hb
  exact IsLeast.csInf_eq ⟨⟨τ₀, hτ₀, heq⟩, fun _ ⟨τ, _, hτ⟩ ↦
    hτ ▸ neg_le_periodicZeroMeanTent ha hb τ⟩

/-- Supremum of `periodicZeroMeanTent a b` over `[0, 2π]` equals `b`. -/
theorem sSup_periodicZeroMeanTent {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    sSup (periodicZeroMeanTent a b '' Icc 0 (2 * Real.pi)) = b := by
  obtain ⟨τ₀, hτ₀, heq⟩ := exists_mem_Icc_periodicZeroMeanTent_eq ha hb
  exact IsGreatest.csSup_eq ⟨⟨τ₀, hτ₀, heq⟩, fun _ ⟨τ, _, hτ⟩ ↦
    hτ ▸ periodicZeroMeanTent_le ha hb τ⟩

/-- `Filter.liminf` of `periodicZeroMeanTent a b` at `Filter.atTop` equals `-a`. -/
theorem liminf_periodicZeroMeanTent {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Filter.liminf (periodicZeroMeanTent a b) atTop = -a :=
  (liminf_comp_unbounded_periodic (ω := id) Real.two_pi_pos
    (continuous_periodicZeroMeanTent ha hb).continuousOn
    (fun x _ ↦ periodic_periodicZeroMeanTent a b x) ⟨0, continuousOn_id⟩ tendsto_id).trans
    (sInf_periodicZeroMeanTent ha hb)

/-- `Filter.limsup` of `periodicZeroMeanTent a b` at `Filter.atTop` equals `b`. -/
theorem limsup_periodicZeroMeanTent {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Filter.limsup (periodicZeroMeanTent a b) atTop = b :=
  (limsup_comp_unbounded_periodic (ω := id) Real.two_pi_pos
    (continuous_periodicZeroMeanTent ha hb).continuousOn
    (fun x _ ↦ periodic_periodicZeroMeanTent a b x) ⟨0, continuousOn_id⟩ tendsto_id).trans
    (sSup_periodicZeroMeanTent ha hb)

private lemma integral_tent_lobe {c L : ℝ} (hL : 0 < L) :
    ∫ v in (0 : ℝ)..L, c * (1 - |2 * v / L - 1|) = c * L / 2 := by
  set f : ℝ → ℝ := fun v ↦ c * (1 - |2 * v / L - 1|)
  have hf_cont : Continuous f := by dsimp only [f]; fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := L / 2)
    (hf_cont.intervalIntegrable 0 (L / 2)) (hf_cont.intervalIntegrable (L / 2) L)]
  have hd_sq : ∀ v : ℝ, HasDerivAt (fun x : ℝ ↦ (c / L) * x ^ 2) ((2 * c / L) * v) v := fun v ↦ by
    convert (hasDerivAt_pow 2 v).const_mul (c / L) using 1; ring
  have h1 : ∫ v in (0 : ℝ)..(L / 2), f v = c * L / 4 := by
    rw [intervalIntegral.integral_congr (g := fun v ↦ (2 * c / L) * v) (by
      rw [uIcc_of_le (half_pos hL).le]; intro v hv; dsimp only [f]
      have hdiv : 2 * v / L ≤ 1 := (div_le_one hL).mpr (by linarith [hv.2])
      rw [abs_of_nonpos (by linarith)]; ring),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ ↦ hd_sq v)
        ((continuous_const.mul continuous_id).intervalIntegrable _ _)]
    field_simp [hL.ne']; ring
  have h2 : ∫ v in (L / 2)..L, f v = c * L / 4 := by
    rw [intervalIntegral.integral_congr (g := fun v ↦ 2 * c - (2 * c / L) * v) (by
      rw [uIcc_of_le (half_le_self hL.le)]; intro v hv; dsimp only [f]
      have hdiv : 1 ≤ 2 * v / L := (one_le_div hL).mpr (by linarith [hv.1])
      rw [abs_of_nonneg (by linarith)]; ring)]
    have hd : ∀ v ∈ uIcc (L / 2) L,
        HasDerivAt (fun x : ℝ ↦ 2 * c * x - (c / L) * x ^ 2) (2 * c - (2 * c / L) * v) v :=
      fun v _ ↦ by
        have hd1 : HasDerivAt (fun x : ℝ ↦ 2 * c * x) (2 * c) v := by
          convert (hasDerivAt_id' v).const_mul (2 * c) using 1; ring
        exact hd1.sub (hd_sq v)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_const.sub (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
    field_simp [hL.ne']; ring
  rw [h1, h2]; ring

/-- Interval integral of `periodicZeroMeanTent a b` over `[0, 2π]` vanishes. -/
theorem intervalIntegral_periodicZeroMeanTent_eq_zero {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ τ in (0 : ℝ)..(2 * Real.pi), periodicZeroMeanTent a b τ = 0 := by
  have hcongr : EqOn (periodicZeroMeanTent a b)
      (fun τ ↦ unitTent a b (τ / (2 * Real.pi))) (uIcc 0 (2 * Real.pi)) := by
    rw [uIcc_of_le Real.two_pi_pos.le]
    intro τ hτ; dsimp only; rw [periodicZeroMeanTent_eq_unitTent]
    rcases lt_or_eq_of_le hτ.2 with hlt | rfl
    · rw [Int.fract_eq_self.mpr ⟨div_nonneg hτ.1 Real.two_pi_pos.le,
        (div_lt_one Real.two_pi_pos).mpr hlt⟩]
    · rw [div_self Real.two_pi_pos.ne', Int.fract_one, unitTent_zero ha hb, unitTent_one ha hb]
  rw [intervalIntegral.integral_congr hcongr]
  have hscale : ∫ τ in (0 : ℝ)..(2 * Real.pi), unitTent a b (τ / (2 * Real.pi)) =
      (2 * Real.pi) * ∫ u in (0 : ℝ)..1, unitTent a b u := by
    have hcomp := intervalIntegral.integral_comp_div (unitTent a b) Real.two_pi_pos.ne'
      (a := 0) (b := 2 * Real.pi)
    rw [zero_div, div_self Real.two_pi_pos.ne', smul_eq_mul] at hcomp
    linarith [mul_inv_cancel_left₀ Real.two_pi_pos.ne' (∫ u in (0 : ℝ)..1, unitTent a b u)]
  rw [hscale]
  let θ : ℝ := a / (a + b)
  have hθ0 : 0 < θ := (tent_theta_bounds ha hb).1
  have hθ1 : θ < 1 := (tent_theta_bounds ha hb).2
  have hu_cont : Continuous (unitTent a b) := continuous_unitTent ha hb
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := θ)
    (hu_cont.intervalIntegrable 0 θ) (hu_cont.intervalIntegrable θ 1)]
  have hleft : ∫ u in (0 : ℝ)..θ, unitTent a b u = b * θ / 2 := by
    rw [intervalIntegral.integral_congr (g := fun u ↦ b * (1 - |2 * u / θ - 1|)) (by
      rw [uIcc_of_le hθ0.le]; intro u hu; exact ite_eq_left_iff.mpr fun h ↦ absurd hu.2 h),
      integral_tent_lobe hθ0]
  have hright : ∫ u in θ..1, unitTent a b u = -a * (1 - θ) / 2 := by
    have heq : ∀ u ∈ uIoc θ 1, unitTent a b u = -a * (1 - |2 * (u - θ) / (1 - θ) - 1|) := by
      rw [uIoc_of_le hθ1.le]; intro u hu; exact ite_eq_right_iff.mpr fun h ↦ absurd h hu.1.not_ge
    rw [intervalIntegral.integral_congr_ae (ae_of_all _ heq),
      intervalIntegral.integral_comp_sub_right (fun v ↦ -a * (1 - |2 * v / (1 - θ) - 1|)) θ,
      sub_self, integral_tent_lobe (sub_pos.mpr hθ1)]
  rw [hleft, hright]
  have hab : a + b ≠ 0 := (add_pos ha hb).ne'
  dsimp only [θ]; field_simp [hab]; ring

/-- Mean of `periodicZeroMeanTent a b` over `[0, 2π]` vanishes. -/
theorem integral_periodicZeroMeanTent_eq_zero {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (2 * Real.pi)⁻¹ * ∫ τ in (0 : ℝ)..(2 * Real.pi), periodicZeroMeanTent a b τ = 0 := by
  rw [intervalIntegral_periodicZeroMeanTent_eq_zero ha hb, mul_zero]

/-! ### 5. Periodic power-moment integral limit -/

private lemma abs_riemann_power_kernel_sub_one_le {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    |((n : ℝ) / (m : ℝ) ^ n) * (∑ j ∈ Finset.range m, ((j : ℝ) + u) ^ (n - 1)) - 1| ≤
      (n : ℝ) / (m : ℝ) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  have hmn_pos : (0 : ℝ) < (m : ℝ) ^ n := pow_pos hm_pos n
  set L : ℝ := ∑ j ∈ Finset.range m, (j : ℝ) ^ (n - 1)
  set U : ℝ := ∑ j ∈ Finset.range m, ((j : ℝ) + 1) ^ (n - 1)
  set S : ℝ := ∑ j ∈ Finset.range m, ((j : ℝ) + u) ^ (n - 1)
  have hLS : L ≤ S := Finset.sum_le_sum fun j _ ↦
    pow_le_pow_left₀ (Nat.cast_nonneg j) (by linarith [hu.1]) (n - 1)
  have hSU : S ≤ U := Finset.sum_le_sum fun j _ ↦
    pow_le_pow_left₀ (add_nonneg (Nat.cast_nonneg j) hu.1) (by linarith [hu.2]) (n - 1)
  have hstep : ∀ j : ℕ,
      (n : ℝ) * (j : ℝ) ^ (n - 1) ≤ ((j : ℝ) + 1) ^ n - (j : ℝ) ^ n ∧
        ((j : ℝ) + 1) ^ n - (j : ℝ) ^ n ≤ (n : ℝ) * ((j : ℝ) + 1) ^ (n - 1) := fun j ↦ by
    have hftc : ∫ x in (j : ℝ)..((j : ℝ) + 1), (n : ℝ) * x ^ (n - 1) =
        ((j : ℝ) + 1) ^ n - (j : ℝ) ^ n :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hasDerivAt_pow n x)
        (((continuous_pow (n - 1)).const_mul (n : ℝ)).intervalIntegrable _ _)
    have hj_le : (j : ℝ) ≤ (j : ℝ) + 1 := by linarith
    have hlo := intervalIntegral.integral_mono_on hj_le
      (intervalIntegrable_const (μ := volume) (c := (n : ℝ) * (j : ℝ) ^ (n - 1)))
      (((continuous_pow (n - 1)).const_mul (n : ℝ)).intervalIntegrable _ _) fun x hx ↦
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg j) hx.1 (n - 1))
        (Nat.cast_nonneg n)
    have hhi := intervalIntegral.integral_mono_on hj_le
      (((continuous_pow (n - 1)).const_mul (n : ℝ)).intervalIntegrable _ _)
      (intervalIntegrable_const (μ := volume) (c := (n : ℝ) * ((j : ℝ) + 1) ^ (n - 1))) fun x hx ↦
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ((Nat.cast_nonneg j).trans hx.1) hx.2 (n - 1))
        (Nat.cast_nonneg n)
    simp only [intervalIntegral.integral_const, add_sub_cancel_left, one_smul, hftc] at hlo hhi
    exact ⟨hlo, hhi⟩
  have htel : ∑ j ∈ Finset.range m, (((j + 1 : ℕ) : ℝ) ^ n - (j : ℝ) ^ n) = (m : ℝ) ^ n := by
    rw [Finset.sum_range_sub (fun j : ℕ ↦ (j : ℝ) ^ n) m, Nat.cast_zero, zero_pow (by omega),
      sub_zero]
  have hL_mn : (n : ℝ) * L ≤ (m : ℝ) ^ n := by
    dsimp only [L]; rw [← htel, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ ↦ by simpa only [Nat.cast_add, Nat.cast_one] using (hstep j).1
  have hmn_U : (m : ℝ) ^ n ≤ (n : ℝ) * U := by
    dsimp only [U]; rw [← htel, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ ↦ by simpa only [Nat.cast_add, Nat.cast_one] using (hstep j).2
  have hUL : U - L ≤ (m : ℝ) ^ (n - 1) := by
    have hsub : U - L =
        ∑ j ∈ Finset.range m, (((j + 1 : ℕ) : ℝ) ^ (n - 1) - (j : ℝ) ^ (n - 1)) := by
      dsimp only [U, L]; rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by push_cast; rfl
    rw [hsub, Finset.sum_range_sub (fun j : ℕ ↦ (j : ℝ) ^ (n - 1)) m, Nat.cast_zero]
    linarith [pow_nonneg (le_rfl : (0 : ℝ) ≤ 0) (n - 1)]
  have hdiff_abs : |(n : ℝ) * S - (m : ℝ) ^ n| ≤ (n : ℝ) * (m : ℝ) ^ (n - 1) := by
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hS_lo := mul_le_mul_of_nonneg_left hLS hn0
    have hS_hi := mul_le_mul_of_nonneg_left hSU hn0
    have hgap : (n : ℝ) * U - (n : ℝ) * L ≤ (n : ℝ) * (m : ℝ) ^ (n - 1) := by
      rw [← mul_sub]; exact mul_le_mul_of_nonneg_left hUL hn0
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  rw [show ((n : ℝ) / (m : ℝ) ^ n) * S - 1 = ((n : ℝ) * S - (m : ℝ) ^ n) / (m : ℝ) ^ n by
    field_simp [hmn_pos.ne'], abs_div, abs_of_pos hmn_pos]
  refine (div_le_div_of_nonneg_right hdiff_abs hmn_pos.le).trans_eq ?_
  rw [show (m : ℝ) ^ n = (m : ℝ) ^ (n - 1) * (m : ℝ) by
    conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ]]
  field_simp [hm_pos.ne']

private lemma intervalIntegral_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j t hj ih =>
      simp_rw [Finset.sum_insert hj]
      have ht_int : IntervalIntegrable (fun x ↦ ∑ i ∈ t, f i x) volume a b := by
        rw [show (fun x ↦ ∑ i ∈ t, f i x) = ∑ i ∈ t, f i from
          funext fun x ↦ (Finset.sum_apply x t f).symm]
        exact IntervalIntegrable.sum t fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      rw [intervalIntegral.integral_add (hf j (Finset.mem_insert_self j t)) ht_int,
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Interval-integral form of the periodic power-moment limit: for `n ≥ 1`, `T > 0`, and a
continuous `T`-periodic function `φ₀` on `[0, ∞)`,
`(n / τ^n) ∫_0^τ φ₀(r) r^{n-1} dr → T⁻¹ ∫_0^T φ₀(s) ds` as `τ → ∞`. -/
theorem tendsto_intervalIntegral_power_moment_periodic {φ₀ : ℝ → ℝ} {n : ℕ} {T : ℝ}
    (hn : 1 ≤ n) (hT : 0 < T) (hφ₀ : ContinuousOn φ₀ (Ici 0))
    (hper : ∀ τ ≥ 0, φ₀ (τ + T) = φ₀ τ) :
    Tendsto (fun τ : ℝ ↦ ((n : ℝ) / τ ^ n) * ∫ r in (0 : ℝ)..τ, φ₀ r * r ^ (n - 1))
      atTop (𝓝 (T⁻¹ * ∫ s in (0 : ℝ)..T, φ₀ s)) := by
  have hK : IsCompact ((fun x ↦ |φ₀ x|) '' Icc 0 T) :=
    isCompact_Icc.image_of_continuousOn
      (continuous_abs.comp_continuousOn (hφ₀.mono Icc_subset_Ici_self))
  set M : ℝ := sSup ((fun x ↦ |φ₀ x|) '' Icc 0 T)
  have hM0 : 0 ≤ M := (abs_nonneg (φ₀ 0)).trans (le_csSup hK.bddAbove ⟨0, ⟨le_rfl, hT.le⟩, rfl⟩)
  have hφ₀_le : ∀ r ≥ 0, |φ₀ r| ≤ M := fun r hr ↦ by
    rcases mem_image_Icc_of_periodic_Ici hT hper hr with ⟨s, hs, hs_eq⟩
    exact hs_eq ▸ le_csSup hK.bddAbove ⟨s, hs, rfl⟩
  set g : ℝ → ℝ := fun r ↦ φ₀ r * r ^ (n - 1)
  have hg_cont : ContinuousOn g (Ici 0) := hφ₀.mul (continuous_pow (n - 1)).continuousOn
  have hg_int : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → IntervalIntegrable g volume a b := fun {a b} ha hab ↦
    (hg_cont.mono (by rw [uIcc_of_le hab]; exact fun _ hx ↦ ha.trans hx.1)).intervalIntegrable
  set K_kern : ℕ → ℝ → ℝ := fun m s ↦
    ((n : ℝ) / (m : ℝ) ^ n) * ∑ j ∈ Finset.range m, ((j : ℝ) + s / T) ^ (n - 1)
  have hperiod_sum : ∀ m : ℕ, 1 ≤ m →
      ((n : ℝ) / ((m : ℝ) * T) ^ n) * (∫ r in (0 : ℝ)..((m : ℝ) * T), g r) =
        T⁻¹ * ∫ s in (0 : ℝ)..T, φ₀ s * K_kern m s := fun m hm ↦ by
    have hadj : ∫ r in (0 : ℝ)..((m : ℝ) * T), g r =
        ∑ j ∈ Finset.range m, ∫ r in ((j : ℝ) * T)..(((j + 1 : ℕ) : ℝ) * T), g r := by
      simpa only [Nat.cast_zero, zero_mul] using (intervalIntegral.sum_integral_adjacent_intervals
        (a := fun j : ℕ ↦ (j : ℝ) * T) (μ := volume) (f := g) (n := m) fun j _ ↦
        hg_int (by positivity) (by gcongr; exact_mod_cast Nat.le_succ j)).symm
    have hshift : ∀ j : ℕ, ∫ r in ((j : ℝ) * T)..(((j + 1 : ℕ) : ℝ) * T), g r =
        ∫ s in (0 : ℝ)..T, φ₀ s * (s + (j : ℝ) * T) ^ (n - 1) := fun j ↦ by
      have hcomp := intervalIntegral.integral_comp_add_right g ((j : ℝ) * T) (a := 0) (b := T)
      rw [zero_add, show T + (j : ℝ) * T = ((j + 1 : ℕ) : ℝ) * T by push_cast; ring] at hcomp
      rw [← hcomp]
      refine intervalIntegral.integral_congr ?_
      rw [uIcc_of_le hT.le]; intro s hs; dsimp only [g]
      rw [periodic_Ici_nat_mul hT.le hper hs.1 j]
    rw [hadj]; simp_rw [hshift]
    rw [← intervalIntegral_sum (f := fun (j : ℕ) s ↦ φ₀ s * (s + (j : ℝ) * T) ^ (n - 1)) _
      fun j _ ↦ ((hφ₀.mono (by rw [uIcc_of_le hT.le]; exact Icc_subset_Ici_self)).mul
        ((continuous_id.add continuous_const).pow (n - 1)).continuousOn).intervalIntegrable,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    dsimp only [K_kern]
    have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (by omega)
    rw [mul_pow, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hTpow : T ^ n = T * T ^ (n - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
    have hsT : (s + (j : ℝ) * T) ^ (n - 1) = T ^ (n - 1) * ((j : ℝ) + s / T) ^ (n - 1) := by
      rw [← mul_pow]; congr 1; field_simp [hT.ne']; ring
    rw [hTpow, hsT]; field_simp [hm_ne, hT.ne']
  set A : ℝ := T⁻¹ * ∫ s in (0 : ℝ)..T, φ₀ s
  set m_of : ℝ → ℕ := fun τ ↦ ⌊τ / T⌋₊
  have hm_ge1 : ∀ {τ : ℝ}, T ≤ τ → 1 ≤ m_of τ := fun {τ} hτ ↦
    Nat.le_floor (by simpa using (one_le_div hT).mpr hτ)
  have hm_top : Tendsto (fun τ : ℝ ↦ (m_of τ : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_
      ((tendsto_id.atTop_div_const hT).atTop_add (tendsto_const_nhds (x := (-1 : ℝ))))
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with τ _
    dsimp only [id_eq, m_of]
    linarith [Nat.lt_floor_add_one (τ / T)]
  have hI_tend : Tendsto (fun τ : ℝ ↦
      T⁻¹ * ∫ s in (0 : ℝ)..T, φ₀ s * K_kern (m_of τ) s) atTop (𝓝 A) := by
    have hbound_zero : Tendsto (fun τ : ℝ ↦ M * ((n : ℝ) / (m_of τ : ℝ))) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_const_nhds.div_atTop hm_top).const_mul M
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hbound_zero
    filter_upwards [eventually_ge_atTop T] with τ hτ
    have hm1 : 1 ≤ m_of τ := hm_ge1 hτ
    have hφ_int : IntervalIntegrable φ₀ volume 0 T :=
      (hφ₀.mono (by rw [uIcc_of_le hT.le]; exact Icc_subset_Ici_self)).intervalIntegrable
    have hK_cont : Continuous (K_kern (m_of τ)) := by dsimp only [K_kern]; fun_prop
    have hsub_int : (T⁻¹ * ∫ s in (0 : ℝ)..T, φ₀ s * K_kern (m_of τ) s) - A =
        T⁻¹ * ∫ s in (0 : ℝ)..T, φ₀ s * (K_kern (m_of τ) s - 1) := by
      dsimp only [A]
      rw [← mul_sub, ← intervalIntegral.integral_sub
        (hφ_int.mul_continuousOn hK_cont.continuousOn) hφ_int]
      exact congrArg (T⁻¹ * ·) (intervalIntegral.integral_congr fun _ _ ↦ by ring)
    rw [Real.norm_eq_abs, hsub_int, abs_mul, abs_of_pos (inv_pos.mpr hT)]
    have hint_le : |∫ s in (0 : ℝ)..T, φ₀ s * (K_kern (m_of τ) s - 1)| ≤
        ∫ s in (0 : ℝ)..T, M * ((n : ℝ) / (m_of τ : ℝ)) := by
      rw [intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le]
      refine (Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans
        (setIntegral_mono_on
          (((hφ_int.mul_continuousOn (hK_cont.sub continuous_const).continuousOn).1).norm)
          (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc fun s hs ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hφ₀_le s hs.1.le)
        (abs_riemann_power_kernel_sub_one_le hn hm1
          ⟨div_nonneg hs.1.le hT.le, (div_le_one hT).mpr hs.2⟩)
        (abs_nonneg _) hM0
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint_le
    exact (mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hT.le)).trans_eq
      (inv_mul_cancel_left₀ hT.ne' _)
  have hratio_tend : Tendsto (fun τ : ℝ ↦ ((m_of τ : ℝ) * T / τ) ^ n) atTop (𝓝 1) := by
    have hlo_t : Tendsto (fun τ : ℝ ↦ 1 - T / τ) atTop (𝓝 1) := by
      simpa only [sub_zero, id_eq] using (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := T)).div_atTop tendsto_id)
    have hbase : Tendsto (fun τ : ℝ ↦ (m_of τ : ℝ) * T / τ) atTop (𝓝 1) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_t tendsto_const_nhds ?_ ?_
      · filter_upwards [eventually_ge_atTop T] with τ hτ
        have hτ_pos : 0 < τ := hT.trans_le hτ
        rw [show 1 - T / τ = (τ - T) / τ by field_simp [hτ_pos.ne']]
        exact (div_le_div_iff_of_pos_right hτ_pos).mpr
          (by linarith [(div_lt_iff₀ hT).mp (Nat.lt_floor_add_one (τ / T))])
      · filter_upwards [eventually_ge_atTop T] with τ hτ
        have hτ_pos : 0 < τ := hT.trans_le hτ
        exact (div_le_one hτ_pos).mpr
          ((le_div_iff₀ hT).mp (Nat.floor_le (div_nonneg hτ_pos.le hT.le)))
    simpa only [one_pow] using hbase.pow n
  have hII_tend : Tendsto (fun τ : ℝ ↦
      ((n : ℝ) / τ ^ n) * ∫ r in ((m_of τ : ℝ) * T)..τ, g r) atTop (𝓝 0) := by
    have hup : Tendsto (fun τ : ℝ ↦ ((n : ℝ) * T * M) / τ) atTop (𝓝 0) := by
      simpa only [id_eq] using
        (tendsto_const_nhds (x := (n : ℝ) * T * M)).div_atTop tendsto_id
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hup
    filter_upwards [eventually_ge_atTop T] with τ hτ
    have hτ_pos : 0 < τ := hT.trans_le hτ
    have hmT_le : (m_of τ : ℝ) * T ≤ τ :=
      (le_div_iff₀ hT).mp (Nat.floor_le (div_nonneg hτ_pos.le hT.le))
    have hrem_T : τ - (m_of τ : ℝ) * T ≤ T := by
      linarith [(div_lt_iff₀ hT).mp (Nat.lt_floor_add_one (τ / T))]
    rw [sub_zero, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
    have hint_le : |∫ r in ((m_of τ : ℝ) * T)..τ, g r| ≤ T * (M * τ ^ (n - 1)) := by
      rw [intervalIntegral.integral_of_le hmT_le]
      refine (Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans ?_
      refine (setIntegral_mono_on ((hg_int (by positivity) hmT_le).1.norm)
        (integrableOn_const (C := M * τ ^ (n - 1)) (hs := measure_Ioc_lt_top.ne))
        measurableSet_Ioc fun r hr ↦ ?_).trans ?_
      · have hr0 : 0 ≤ r := (mul_nonneg (Nat.cast_nonneg _) hT.le).trans hr.1.le
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hr0 _)]
        exact mul_le_mul (hφ₀_le r hr0) (pow_le_pow_left₀ hr0 hr.2 (n - 1)) (pow_nonneg hr0 _) hM0
      · rw [setIntegral_const, Measure.real, Real.volume_Ioc,
          ENNReal.toReal_ofReal (sub_nonneg.mpr hmT_le), smul_eq_mul]
        exact mul_le_mul_of_nonneg_right hrem_T (by positivity)
    refine (mul_le_mul_of_nonneg_left hint_le (by positivity)).trans_eq ?_
    rw [show τ ^ n = τ ^ (n - 1) * τ by conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ]]
    field_simp [hτ_pos.ne']
  have hmain_tend : Tendsto (fun τ : ℝ ↦
      ((m_of τ : ℝ) * T / τ) ^ n * (T⁻¹ * ∫ s in (0 : ℝ)..T, φ₀ s * K_kern (m_of τ) s) +
        ((n : ℝ) / τ ^ n) * ∫ r in ((m_of τ : ℝ) * T)..τ, g r) atTop (𝓝 A) := by
    simpa only [one_mul, add_zero] using (hratio_tend.mul hI_tend).add hII_tend
  refine hmain_tend.congr' ?_
  filter_upwards [eventually_ge_atTop T] with τ hτ
  have hτ_pos : 0 < τ := hT.trans_le hτ
  have hm1 : 1 ≤ m_of τ := hm_ge1 hτ
  have hm_pos : (0 : ℝ) < m_of τ := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  have hmT_le : (m_of τ : ℝ) * T ≤ τ :=
    (le_div_iff₀ hT).mp (Nat.floor_le (div_nonneg hτ_pos.le hT.le))
  rw [← hperiod_sum (m_of τ) hm1,
    ← intervalIntegral.integral_add_adjacent_intervals
      (hg_int le_rfl (by positivity)) (hg_int (by positivity) hmT_le), mul_add]
  congr 1
  rw [div_pow]
  have hmTn : ((m_of τ : ℝ) * T) ^ n ≠ 0 := pow_ne_zero n (mul_pos hm_pos hT).ne'
  have hτn : τ ^ n ≠ 0 := pow_ne_zero n hτ_pos.ne'
  field_simp [hmTn, hτn]

/-- Set-integral form of the periodic power-moment limit on `Set.Ioo 0 τ`: for `n ≥ 1`, `T > 0`,
and a continuous `T`-periodic function `φ₀` on `[0, ∞)`,
`(n / τ^n) ∫_{r ∈ (0, τ)} φ₀(r) r^{n-1} dr → T⁻¹ ∫_0^T φ₀(s) ds` as `τ → ∞`. -/
theorem tendsto_power_moment_periodic {φ₀ : ℝ → ℝ} {n : ℕ} {T : ℝ}
    (hn : 1 ≤ n) (hT : 0 < T) (hφ₀ : ContinuousOn φ₀ (Ici 0))
    (hper : ∀ τ ≥ 0, φ₀ (τ + T) = φ₀ τ) :
    Tendsto (fun τ : ℝ ↦ ((n : ℝ) / τ ^ n) * ∫ r in Ioo (0 : ℝ) τ, φ₀ r * r ^ (n - 1))
      atTop (𝓝 (T⁻¹ * ∫ s in (0 : ℝ)..T, φ₀ s)) := by
  refine (tendsto_intervalIntegral_power_moment_periodic hn hT hφ₀ hper).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with τ hτ
  rw [intervalIntegral.integral_of_le hτ, integral_Ioc_eq_integral_Ioo]

/-- `2π`-periodic specialization of `tendsto_power_moment_periodic` on `Set.Ioo 0 τ`. -/
theorem tendsto_power_moment_two_pi_periodic {φ₀ : ℝ → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hφ₀ : ContinuousOn φ₀ (Ici 0)) (hper : ∀ τ ≥ 0, φ₀ (τ + 2 * Real.pi) = φ₀ τ) :
    Tendsto (fun τ : ℝ ↦ ((n : ℝ) / τ ^ n) * ∫ r in Ioo (0 : ℝ) τ, φ₀ r * r ^ (n - 1))
      atTop (𝓝 ((2 * Real.pi)⁻¹ * ∫ s in (0 : ℝ)..(2 * Real.pi), φ₀ s)) :=
  tendsto_power_moment_periodic hn Real.two_pi_pos hφ₀ hper

/-- `2π`-periodic specialization of `tendsto_intervalIntegral_power_moment_periodic` on `0..τ`. -/
theorem tendsto_intervalIntegral_power_moment_two_pi_periodic {φ₀ : ℝ → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hφ₀ : ContinuousOn φ₀ (Ici 0)) (hper : ∀ τ ≥ 0, φ₀ (τ + 2 * Real.pi) = φ₀ τ) :
    Tendsto (fun τ : ℝ ↦ ((n : ℝ) / τ ^ n) * ∫ r in (0 : ℝ)..τ, φ₀ r * r ^ (n - 1))
      atTop (𝓝 ((2 * Real.pi)⁻¹ * ∫ s in (0 : ℝ)..(2 * Real.pi), φ₀ s)) :=
  tendsto_intervalIntegral_power_moment_periodic hn Real.two_pi_pos hφ₀ hper

end Papers.arxiv_2103_06448

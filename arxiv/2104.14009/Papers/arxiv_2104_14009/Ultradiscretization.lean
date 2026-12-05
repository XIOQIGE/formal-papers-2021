module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akiko Fukuda, Etsuo Segawa, Sennosuke
   Watanabe, "A variant of the discrete Burgers equation derived from the correlated random walk
   and its ultradiscretization", arXiv:2104.14009 (v2), https://arxiv.org/abs/2104.14009.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2104_14009.DiscreteCRW

import Mathlib.Algebra.Order.Monoid.WithTop
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Ultradiscretization of dc-Diffusion, Cole--Hopf Transform, and dc-Burgers Equations

This module formalizes Section 3 and the Rule-184 specialization in Sections 1 and 4 of Akiko
Fukuda, Etsuo Segawa, and Sennosuke Watanabe, *A variant of the discrete Burgers equation derived
from the correlated random walk and its ultradiscretization* (`arXiv:2104.14009v2`), working
over `ℝ` and general ordered commutative groups under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2104_14009.tendsto_ultradiscrete_max2`,
  `Papers.arxiv_2104_14009.tendsto_ultradiscrete_max3`,
  `Papers.arxiv_2104_14009.tendsto_ultradiscrete_max3_of_tendsto`: tropical log-sum-exp limit
  identities as `ε → 0⁺`.
* `Papers.arxiv_2104_14009.crwDiffParam`,
  `Papers.arxiv_2104_14009.crwDiffusion_ultradiscrete_step_iff`,
  `Papers.arxiv_2104_14009.tendsto_crwDiffusion_ultradiscrete`,
  `Papers.arxiv_2104_14009.IsCRWUltradiscreteDiffusion`,
  `Papers.arxiv_2104_14009.IsUltradiscreteDiffusion`,
  `Papers.arxiv_2104_14009.IsCRWUltradiscreteDiffusionWithBot`,
  `Papers.arxiv_2104_14009.isCRWUltradiscreteDiffusionWithBot_bot_iff`: ultradiscrete limit of
  the dc-diffusion equation (`\eqref{ud_gheat}`) and its `R = -∞` (`⊥`) specialization.
* `Papers.arxiv_2104_14009.crwUltradiscreteColeHopfU`,
  `Papers.arxiv_2104_14009.crwUltradiscreteColeHopfV`,
  `Papers.arxiv_2104_14009.IsCRWUltradiscreteBurgersWithR`,
  `Papers.arxiv_2104_14009.isCRWUltradiscreteBurgersWithR_of_coleHopf`: ultradiscrete
  Cole--Hopf transformation and derivation of the udc-Burgers equation (`\eqref{ud_gburgers}`).
* `Papers.arxiv_2104_14009.crwBurgersParam`,
  `Papers.arxiv_2104_14009.crwBurgers_ultradiscrete_step_eq`,
  `Papers.arxiv_2104_14009.tendsto_crwBurgers_ultradiscrete`: direct ultradiscrete limit from
  the dc-Burgers equation to the udc-Burgers equation.
* `Papers.arxiv_2104_14009.IsUltradiscreteBurgers`,
  `Papers.arxiv_2104_14009.eventually_ud_gburgers_eq_ud_burgers`,
  `Papers.arxiv_2104_14009.rule184Local`,
  `Papers.arxiv_2104_14009.rule184_eq_ultradiscreteBurgers`: reduction as `R → -∞` to the
  ultradiscrete Burgers equation and equivalence with Elementary Cellular Automaton Rule 184 at
  `L = 1` over `{0, 1}`.

## Source correspondence

* `main.tex`, Section 1 (lines 105--114): `\eqref{ud_heat}`,
  `\eqref{ud_burgers}`, and Rule 184.
* `main.tex`, Section 3 (lines 222--330): `\eqref{crw:ud_vt}`,
  `\eqref{ud_gheat}`, `\eqref{crw:ud_vt2}`, `\eqref{ud_gch}`, `\eqref{ud_gburgers}`, and the
  direct ultradiscretization of `\eqref{d_gburgers}`.
* `main.tex`, Section 4 (lines 335--344): `R = -∞` and Rule 184.

## Formalization notes

None (note that `main.tex:232` uses `(1 - 2p) / p^2 = exp(R / ε)` for the diffusion equation
scaling `f = p^n exp(F / ε)`, while `main.tex:302` uses `(1 - 2p) / p = exp(R / ε)` for the
direct Burgers scaling without an explicit `p` factor in `v`; both scalings are formalized as
stated).
-/

public section

namespace Papers.arxiv_2104_14009

open Filter Set

/-! ### Tropical log-sum-exp limits as `ε → 0⁺` -/

private lemma exp_add_exp_pos (x y : ℝ) : 0 < Real.exp x + Real.exp y :=
  add_pos (Real.exp_pos x) (Real.exp_pos y)

private lemma exp_add3_pos (x y z : ℝ) : 0 < Real.exp x + Real.exp y + Real.exp z :=
  add_pos (exp_add_exp_pos x y) (Real.exp_pos z)

private lemma ultradiscrete_max3_bounds {a b c ε : ℝ} (hε : 0 < ε) :
    max a (max b c) ≤
        ε * Real.log (Real.exp (a / ε) + Real.exp (b / ε) + Real.exp (c / ε)) ∧
      ε * Real.log (Real.exp (a / ε) + Real.exp (b / ε) + Real.exp (c / ε)) ≤
        max a (max b c) + ε * Real.log 3 := by
  set m := max a (max b c)
  have hsum_pos : 0 < Real.exp (a / ε) + Real.exp (b / ε) + Real.exp (c / ε) :=
    exp_add3_pos _ _ _
  have hlower_exp :
      Real.exp (m / ε) ≤ Real.exp (a / ε) + Real.exp (b / ε) + Real.exp (c / ε) := by
    have hm : m = a ∨ m = b ∨ m = c := by
      rcases max_choice a (max b c) with ha | hbc
      · exact Or.inl ha
      · rcases max_choice b c with hb | hc
        · exact Or.inr (Or.inl (hbc.trans hb))
        · exact Or.inr (Or.inr (hbc.trans hc))
    rcases hm with hm | hm | hm
    · rw [hm]; linarith [Real.exp_pos (b / ε), Real.exp_pos (c / ε)]
    · rw [hm]; linarith [Real.exp_pos (a / ε), Real.exp_pos (c / ε)]
    · rw [hm]; linarith [Real.exp_pos (a / ε), Real.exp_pos (b / ε)]
  have hlower_log :
      m / ε ≤ Real.log (Real.exp (a / ε) + Real.exp (b / ε) + Real.exp (c / ε)) := by
    rw [← Real.log_exp (m / ε)]
    exact Real.log_le_log (Real.exp_pos _) hlower_exp
  have hupper_exp :
      Real.exp (a / ε) + Real.exp (b / ε) + Real.exp (c / ε) ≤ 3 * Real.exp (m / ε) := by
    have ha : Real.exp (a / ε) ≤ Real.exp (m / ε) :=
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (le_max_left _ _) hε.le)
    have hb : Real.exp (b / ε) ≤ Real.exp (m / ε) :=
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
        ((le_max_left _ _).trans (le_max_right _ _)) hε.le)
    have hc : Real.exp (c / ε) ≤ Real.exp (m / ε) :=
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
        ((le_max_right _ _).trans (le_max_right _ _)) hε.le)
    linarith
  have hupper_log :
      Real.log (Real.exp (a / ε) + Real.exp (b / ε) + Real.exp (c / ε)) ≤
        Real.log 3 + m / ε := by
    have h1 := Real.log_le_log hsum_pos hupper_exp
    rwa [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at h1
  refine ⟨?_, ?_⟩
  · have hmul := mul_le_mul_of_nonneg_left hlower_log hε.le
    rwa [mul_div_cancel₀ _ hε.ne'] at hmul
  · have hmul := mul_le_mul_of_nonneg_left hupper_log hε.le
    calc
      ε * Real.log (Real.exp (a / ε) + Real.exp (b / ε) + Real.exp (c / ε))
          ≤ ε * (Real.log 3 + m / ε) := hmul
      _ = m + ε * Real.log 3 := by
        rw [mul_add, mul_div_cancel₀ _ hε.ne', add_comm]

/-- Ultradiscrete (tropical) three-term limit: as `ε → 0⁺`,
`ε * Real.log (Real.exp (a / ε) + Real.exp (b / ε) + Real.exp (c / ε))` converges to
`max a (max b c)`. -/
theorem tendsto_ultradiscrete_max3 (a b c : ℝ) :
    Tendsto
      (fun ε : ℝ ↦ ε * Real.log (Real.exp (a / ε) + Real.exp (b / ε) + Real.exp (c / ε)))
      (nhdsWithin 0 (Ioi 0)) (nhds (max a (max b c))) := by
  have hupper :
      Tendsto (fun ε : ℝ ↦ max a (max b c) + ε * Real.log 3)
        (nhdsWithin 0 (Ioi 0)) (nhds (max a (max b c))) := by
    have h0 : Tendsto (fun ε : ℝ ↦ ε * Real.log 3) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
      have hid : Tendsto (fun ε : ℝ ↦ ε) (nhdsWithin 0 (Ioi 0)) (nhds 0) :=
        continuousWithinAt_id
      simpa using hid.mul tendsto_const_nhds
    simpa only [add_zero] using tendsto_const_nhds.add h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (ultradiscrete_max3_bounds hε).1
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (ultradiscrete_max3_bounds hε).2

/-- Ultradiscrete (tropical) three-term limit with `ε`-dependent arguments converging to
`a₀, b₀, c₀` as `ε → 0⁺`. -/
theorem tendsto_ultradiscrete_max3_of_tendsto {a b c : ℝ → ℝ} {a₀ b₀ c₀ : ℝ}
    (ha : Tendsto a (nhdsWithin 0 (Ioi 0)) (nhds a₀))
    (hb : Tendsto b (nhdsWithin 0 (Ioi 0)) (nhds b₀))
    (hc : Tendsto c (nhdsWithin 0 (Ioi 0)) (nhds c₀)) :
    Tendsto
      (fun ε : ℝ ↦ ε * Real.log (Real.exp (a ε / ε) + Real.exp (b ε / ε) + Real.exp (c ε / ε)))
      (nhdsWithin 0 (Ioi 0)) (nhds (max a₀ (max b₀ c₀))) := by
  have hm :
      Tendsto (fun ε : ℝ ↦ max (a ε) (max (b ε) (c ε)))
        (nhdsWithin 0 (Ioi 0)) (nhds (max a₀ (max b₀ c₀))) :=
    ha.max (hb.max hc)
  have hupper :
      Tendsto (fun ε : ℝ ↦ max (a ε) (max (b ε) (c ε)) + ε * Real.log 3)
        (nhdsWithin 0 (Ioi 0)) (nhds (max a₀ (max b₀ c₀))) := by
    have h0 : Tendsto (fun ε : ℝ ↦ ε * Real.log 3) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
      have hid : Tendsto (fun ε : ℝ ↦ ε) (nhdsWithin 0 (Ioi 0)) (nhds 0) :=
        continuousWithinAt_id
      simpa using hid.mul tendsto_const_nhds
    simpa only [add_zero] using hm.add h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hm hupper ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (ultradiscrete_max3_bounds hε).1
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (ultradiscrete_max3_bounds hε).2

/-- Ultradiscrete (tropical) two-term limit: as `ε → 0⁺`,
`ε * Real.log (Real.exp (a / ε) + Real.exp (b / ε))` converges to `max a b`. -/
theorem tendsto_ultradiscrete_max2 (a b : ℝ) :
    Tendsto (fun ε : ℝ ↦ ε * Real.log (Real.exp (a / ε) + Real.exp (b / ε)))
      (nhdsWithin 0 (Ioi 0)) (nhds (max a b)) := by
  have hlower_2 : ∀ ε : ℝ, 0 < ε →
      max a b ≤ ε * Real.log (Real.exp (a / ε) + Real.exp (b / ε)) := by
    intro ε hε
    rcases max_choice a b with hmax_eq | hmax_eq
    · have hexp : Real.exp (max a b / ε) ≤ Real.exp (a / ε) + Real.exp (b / ε) := by
        rw [hmax_eq]
        linarith [Real.exp_pos (b / ε)]
      have hlog := Real.log_le_log (Real.exp_pos _) hexp
      rw [Real.log_exp] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hε.le
      rwa [mul_div_cancel₀ _ hε.ne'] at hmul
    · have hexp : Real.exp (max a b / ε) ≤ Real.exp (a / ε) + Real.exp (b / ε) := by
        rw [hmax_eq]
        linarith [Real.exp_pos (a / ε)]
      have hlog := Real.log_le_log (Real.exp_pos _) hexp
      rw [Real.log_exp] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hε.le
      rwa [mul_div_cancel₀ _ hε.ne'] at hmul
  have hupper_2 : ∀ ε : ℝ, 0 < ε →
      ε * Real.log (Real.exp (a / ε) + Real.exp (b / ε)) ≤ max a b + ε * Real.log 2 := by
    intro ε hε
    have hpos : 0 < Real.exp (a / ε) + Real.exp (b / ε) := exp_add_exp_pos _ _
    have hexp : Real.exp (a / ε) + Real.exp (b / ε) ≤ 2 * Real.exp (max a b / ε) := by
      have ha := Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (le_max_left a b) hε.le)
      have hb := Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (le_max_right a b) hε.le)
      linarith
    have hlog := Real.log_le_log hpos hexp
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hε.le
    calc ε * Real.log (Real.exp (a / ε) + Real.exp (b / ε))
        ≤ ε * (Real.log 2 + max a b / ε) := hmul
      _ = max a b + ε * Real.log 2 := by rw [mul_add, mul_div_cancel₀ _ hε.ne', add_comm]
  have htop : Tendsto (fun ε : ℝ ↦ max a b + ε * Real.log 2)
      (nhdsWithin 0 (Ioi 0)) (nhds (max a b)) := by
    have h0 : Tendsto (fun ε : ℝ ↦ ε * Real.log 2) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
      have hid' : Tendsto (fun ε : ℝ ↦ ε) (nhdsWithin 0 (Ioi 0)) (nhds 0) :=
        continuousWithinAt_id
      simpa using hid'.mul tendsto_const_nhds
    simpa only [add_zero] using tendsto_const_nhds.add h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact hlower_2 ε hε
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact hupper_2 ε hε

/-! ### Ultradiscretization of the CRW-type discrete diffusion equation -/

/-- Explicit positive parameter `p(R, ε) = 1 / (1 + sqrt(1 + exp(R / ε)))` solving
`(1 - 2 * p) / p ^ 2 = exp(R / ε)` in `(0, 1 / 2)` for the CRW diffusion scaling. -/
noncomputable def crwDiffParam (R ε : ℝ) : ℝ :=
  1 / (1 + Real.sqrt (1 + Real.exp (R / ε)))

/-- Definitional expansion of `crwDiffParam`. -/
theorem crwDiffParam_def (R ε : ℝ) :
    crwDiffParam R ε = 1 / (1 + Real.sqrt (1 + Real.exp (R / ε))) := by
  unfold crwDiffParam; rfl

/-- `crwDiffParam R ε` is strictly positive for all `R, ε : ℝ`. -/
theorem crwDiffParam_pos (R ε : ℝ) : 0 < crwDiffParam R ε := by
  rw [crwDiffParam_def]
  positivity

/-- `crwDiffParam R ε` lies strictly below `1 / 2` for all `R, ε : ℝ`. -/
theorem crwDiffParam_lt_half (R ε : ℝ) : crwDiffParam R ε < 1 / 2 := by
  rw [crwDiffParam_def]
  have h1s : Real.sqrt 1 < Real.sqrt (1 + Real.exp (R / ε)) :=
    Real.sqrt_lt_sqrt zero_le_one (lt_add_of_pos_right 1 (Real.exp_pos _))
  have h1 : (1 : ℝ) < Real.sqrt (1 + Real.exp (R / ε)) := by
    rwa [Real.sqrt_one] at h1s
  rw [one_div, one_div]
  exact inv_strictAnti₀ (by norm_num) (by linarith)

/-- `crwDiffParam R ε` satisfies the exponential relation `(1 - 2p) / p^2 = exp(R / ε)`. -/
theorem crwDiffParam_identity (R ε : ℝ) :
    (1 - 2 * crwDiffParam R ε) / (crwDiffParam R ε) ^ 2 = Real.exp (R / ε) := by
  rw [crwDiffParam_def]
  set s := Real.sqrt (1 + Real.exp (R / ε))
  have hs_nonneg : 0 ≤ 1 + Real.exp (R / ε) := by positivity
  have hs_sq : s ^ 2 = 1 + Real.exp (R / ε) := Real.sq_sqrt hs_nonneg
  have hden : 1 + s ≠ 0 := by positivity
  field_simp
  linarith [hs_sq]

/-- Under the ansatz `f n j = p^n * exp(F n j / ε)` with `p > 0` and `(1 - 2p) / p^2 = exp(R/ε)`,
the CRW-type discrete diffusion equation at `(n, j)` is equivalent to the exponential sum identity
`exp(F (n + 1) j / ε) = exp(F n (j - 1) / ε) + exp(F n (j + 1) / ε) + exp((R + F (n - 1) j)/ε)`.
-/
theorem crwDiffusion_ultradiscrete_step_iff {p R ε : ℝ} (hp : 0 < p)
    (hp_id : (1 - 2 * p) / p ^ 2 = Real.exp (R / ε)) (F : ℤ → ℤ → ℝ) (n j : ℤ) :
    let f : ℤ → ℤ → ℝ := fun m k ↦ p ^ m * Real.exp (F m k / ε)
    f (n + 1) j = p * (f n (j - 1) + f n (j + 1)) - (2 * p - 1) * f (n - 1) j ↔
      Real.exp (F (n + 1) j / ε) =
        Real.exp (F n (j - 1) / ε) + Real.exp (F n (j + 1) / ε) +
          Real.exp ((R + F (n - 1) j) / ε) := by
  intro f
  have hpn : p ^ n ≠ 0 := (zpow_pos hp n).ne'
  have hpn1 : p ^ (n + 1) = p ^ n * p := zpow_add_one₀ hp.ne' n
  have hpnm1 : p ^ (n - 1) = p ^ n / p := zpow_sub_one₀ hp.ne' n
  have hexp_add :
      Real.exp ((R + F (n - 1) j) / ε) = Real.exp (R / ε) * Real.exp (F (n - 1) j / ε) := by
    rw [add_div, Real.exp_add]
  have halg :
      p * (p ^ n * Real.exp (F n (j - 1) / ε) + p ^ n * Real.exp (F n (j + 1) / ε)) -
          (2 * p - 1) * (p ^ (n - 1) * Real.exp (F (n - 1) j / ε)) =
        p ^ (n + 1) *
          (Real.exp (F n (j - 1) / ε) + Real.exp (F n (j + 1) / ε) +
            Real.exp ((R + F (n - 1) j) / ε)) := by
    rw [hpn1, hpnm1, hexp_add, ← hp_id]
    field_simp
    ring
  change f (n + 1) j = _ ↔ _
  dsimp only [f]
  rw [halg]
  have hpn1_ne : p ^ (n + 1) ≠ 0 := (zpow_pos hp (n + 1)).ne'
  exact mul_right_inj' hpn1_ne

/-- The CRW-type ultradiscrete diffusion equation:
`F (n + 1) j = max (F n (j - 1)) (max (F n (j + 1)) (R + F (n - 1) j))`. -/
def IsCRWUltradiscreteDiffusion (R : ℝ) (F : ℤ → ℤ → ℝ) : Prop :=
  ∀ n j : ℤ, F (n + 1) j = max (F n (j - 1)) (max (F n (j + 1)) (R + F (n - 1) j))

/-- Definitional expansion of `IsCRWUltradiscreteDiffusion`. -/
theorem isCRWUltradiscreteDiffusion_def (R : ℝ) (F : ℤ → ℤ → ℝ) :
    IsCRWUltradiscreteDiffusion R F =
      (∀ n j : ℤ, F (n + 1) j = max (F n (j - 1)) (max (F n (j + 1)) (R + F (n - 1) j))) := by
  unfold IsCRWUltradiscreteDiffusion; rfl

/-- Characterization of `IsCRWUltradiscreteDiffusion`. -/
@[simp, grind =]
theorem isCRWUltradiscreteDiffusion_iff {R : ℝ} {F : ℤ → ℤ → ℝ} :
    IsCRWUltradiscreteDiffusion R F ↔
      ∀ n j : ℤ, F (n + 1) j = max (F n (j - 1)) (max (F n (j + 1)) (R + F (n - 1) j)) := by
  rw [isCRWUltradiscreteDiffusion_def]

/-- The standard ultradiscrete diffusion equation:
`F (n + 1) j = max (F n (j - 1)) (F n (j + 1))`. -/
def IsUltradiscreteDiffusion (F : ℤ → ℤ → ℝ) : Prop :=
  ∀ n j : ℤ, F (n + 1) j = max (F n (j - 1)) (F n (j + 1))

/-- Definitional expansion of `IsUltradiscreteDiffusion`. -/
theorem isUltradiscreteDiffusion_def (F : ℤ → ℤ → ℝ) :
    IsUltradiscreteDiffusion F =
      (∀ n j : ℤ, F (n + 1) j = max (F n (j - 1)) (F n (j + 1))) := by
  unfold IsUltradiscreteDiffusion; rfl

/-- Characterization of `IsUltradiscreteDiffusion`. -/
@[simp, grind =]
theorem isUltradiscreteDiffusion_iff {F : ℤ → ℤ → ℝ} :
    IsUltradiscreteDiffusion F ↔
      ∀ n j : ℤ, F (n + 1) j = max (F n (j - 1)) (F n (j + 1)) := by
  rw [isUltradiscreteDiffusion_def]

/-- Extended-real CRW-type ultradiscrete diffusion equation on `WithBot ℝ`, allowing `R = ⊥`
(`-∞`). -/
def IsCRWUltradiscreteDiffusionWithBot (R : WithBot ℝ) (F : ℤ → ℤ → WithBot ℝ) : Prop :=
  ∀ n j : ℤ, F (n + 1) j = max (F n (j - 1)) (max (F n (j + 1)) (R + F (n - 1) j))

/-- Definitional expansion of `IsCRWUltradiscreteDiffusionWithBot`. -/
theorem isCRWUltradiscreteDiffusionWithBot_def (R : WithBot ℝ) (F : ℤ → ℤ → WithBot ℝ) :
    IsCRWUltradiscreteDiffusionWithBot R F =
      (∀ n j : ℤ, F (n + 1) j = max (F n (j - 1)) (max (F n (j + 1)) (R + F (n - 1) j))) := by
  unfold IsCRWUltradiscreteDiffusionWithBot; rfl

/-- At `R = ⊥` (`-∞`), `IsCRWUltradiscreteDiffusionWithBot ⊥ F` reduces to the standard
ultradiscrete diffusion equation `F (n + 1) j = max (F n (j - 1)) (F n (j + 1))`. -/
theorem isCRWUltradiscreteDiffusionWithBot_bot_iff (F : ℤ → ℤ → WithBot ℝ) :
    IsCRWUltradiscreteDiffusionWithBot ⊥ F ↔
      ∀ n j : ℤ, F (n + 1) j = max (F n (j - 1)) (F n (j + 1)) := by
  rw [isCRWUltradiscreteDiffusionWithBot_def]
  simp only [WithBot.bot_add, max_bot_right]

/-- If `f_ε` solves the CRW-type discrete diffusion equation with parameter `crwDiffParam R ε`
and exponential ansatz `(crwDiffParam R ε) ^ n * exp(F_ε ε n j / ε)` where `F_ε ε → F`
pointwise as `ε → 0⁺`, then the limit `F` solves `IsCRWUltradiscreteDiffusion R F`. -/
theorem tendsto_crwDiffusion_ultradiscrete {R : ℝ} {F_ε : ℝ → ℤ → ℤ → ℝ} {F : ℤ → ℤ → ℝ}
    (hlim : ∀ n j : ℤ, Tendsto (fun ε ↦ F_ε ε n j) (nhdsWithin 0 (Ioi 0)) (nhds (F n j)))
    (hsol : ∀ ε : ℝ, 0 < ε →
      IsCRWDiscreteDiffusion (crwDiffParam R ε)
        (fun n j ↦ (crwDiffParam R ε) ^ n * Real.exp (F_ε ε n j / ε))) :
    IsCRWUltradiscreteDiffusion R F := by
  intro n j
  have hRHS :
      Tendsto
        (fun ε : ℝ ↦
          ε * Real.log (Real.exp (F_ε ε n (j - 1) / ε) + Real.exp (F_ε ε n (j + 1) / ε) +
            Real.exp ((R + F_ε ε (n - 1) j) / ε)))
        (nhdsWithin 0 (Ioi 0))
        (nhds (max (F n (j - 1)) (max (F n (j + 1)) (R + F (n - 1) j)))) :=
    tendsto_ultradiscrete_max3_of_tendsto (hlim n (j - 1)) (hlim n (j + 1))
      (tendsto_const_nhds.add (hlim (n - 1) j))
  have heq :
      ∀ᶠ ε in nhdsWithin (0 : ℝ) (Ioi 0),
        F_ε ε (n + 1) j =
          ε * Real.log (Real.exp (F_ε ε n (j - 1) / ε) + Real.exp (F_ε ε n (j + 1) / ε) +
            Real.exp ((R + F_ε ε (n - 1) j) / ε)) := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hstep := (crwDiffusion_ultradiscrete_step_iff (crwDiffParam_pos R ε)
      (crwDiffParam_identity R ε) (F_ε ε) n j).mp
      ((isCRWDiscreteDiffusion_iff.mp (hsol ε hε)) n j)
    rw [← hstep, Real.log_exp, mul_div_cancel₀ _ hε.ne']
  exact tendsto_nhds_unique (hlim (n + 1) j) (hRHS.congr' (heq.mono fun _ h ↦ h.symm))

/-! ### Ultradiscrete Cole--Hopf transform and CRW-type ultradiscrete Burgers equation -/

/-- Spatial component `U n j = F n (j + 1) - F n j + L / 2` of the CRW-type ultradiscrete
Cole--Hopf transform. -/
noncomputable def crwUltradiscreteColeHopfU (L : ℝ) (F : ℤ → ℤ → ℝ) (n j : ℤ) : ℝ :=
  F n (j + 1) - F n j + L / 2

/-- Function-level expansion of `crwUltradiscreteColeHopfU`. -/
theorem crwUltradiscreteColeHopfU_def (L : ℝ) (F : ℤ → ℤ → ℝ) :
    crwUltradiscreteColeHopfU L F = fun n j ↦ F n (j + 1) - F n j + L / 2 := by
  unfold crwUltradiscreteColeHopfU; rfl

/-- Pointwise evaluation of `crwUltradiscreteColeHopfU`. -/
@[simp, grind =]
theorem crwUltradiscreteColeHopfU_apply (L : ℝ) (F : ℤ → ℤ → ℝ) (n j : ℤ) :
    crwUltradiscreteColeHopfU L F n j = F n (j + 1) - F n j + L / 2 := by
  rw [crwUltradiscreteColeHopfU_def]

/-- Temporal component `V n j = F (n + 1) j - F n j + L / 2` of the CRW-type ultradiscrete
Cole--Hopf transform. -/
noncomputable def crwUltradiscreteColeHopfV (L : ℝ) (F : ℤ → ℤ → ℝ) (n j : ℤ) : ℝ :=
  F (n + 1) j - F n j + L / 2

/-- Function-level expansion of `crwUltradiscreteColeHopfV`. -/
theorem crwUltradiscreteColeHopfV_def (L : ℝ) (F : ℤ → ℤ → ℝ) :
    crwUltradiscreteColeHopfV L F = fun n j ↦ F (n + 1) j - F n j + L / 2 := by
  unfold crwUltradiscreteColeHopfV; rfl

/-- Pointwise evaluation of `crwUltradiscreteColeHopfV`. -/
@[simp, grind =]
theorem crwUltradiscreteColeHopfV_apply (L : ℝ) (F : ℤ → ℤ → ℝ) (n j : ℤ) :
    crwUltradiscreteColeHopfV L F n j = F (n + 1) j - F n j + L / 2 := by
  rw [crwUltradiscreteColeHopfV_def]

/-- The CRW-type ultradiscrete Burgers equation with parameter `R` over any ordered commutative
group `α`. -/
def IsCRWUltradiscreteBurgersWithR {α : Type*} [AddCommGroup α] [LinearOrder α]
    (L R : α) (U V : ℤ → ℤ → α) : Prop :=
  ∀ n j : ℤ,
    U (n + 1) j =
      U n j + min (U n (j - 1)) (min (L - U n j) (V (n - 1) j - R)) -
        min (U n j) (min (L - U n (j + 1)) (V (n - 1) (j + 1) - R)) ∧
    V (n + 1) j =
      V n j + min (U n (j - 1)) (min (L - U n j) (V (n - 1) j - R)) -
        min (U (n + 1) (j - 1)) (min (L - U (n + 1) j) (V n j - R))

/-- Definitional expansion of `IsCRWUltradiscreteBurgersWithR`. -/
theorem isCRWUltradiscreteBurgersWithR_def {α : Type*} [AddCommGroup α] [LinearOrder α]
    (L R : α) (U V : ℤ → ℤ → α) :
    IsCRWUltradiscreteBurgersWithR L R U V =
      (∀ n j : ℤ,
        U (n + 1) j =
          U n j + min (U n (j - 1)) (min (L - U n j) (V (n - 1) j - R)) -
            min (U n j) (min (L - U n (j + 1)) (V (n - 1) (j + 1) - R)) ∧
        V (n + 1) j =
          V n j + min (U n (j - 1)) (min (L - U n j) (V (n - 1) j - R)) -
            min (U (n + 1) (j - 1)) (min (L - U (n + 1) j) (V n j - R))) := by
  unfold IsCRWUltradiscreteBurgersWithR; rfl

/-- Characterization of `IsCRWUltradiscreteBurgersWithR`. -/
@[simp, grind =]
theorem isCRWUltradiscreteBurgersWithR_iff {α : Type*} [AddCommGroup α] [LinearOrder α]
    {L R : α} {U V : ℤ → ℤ → α} :
    IsCRWUltradiscreteBurgersWithR L R U V ↔
      ∀ n j : ℤ,
        U (n + 1) j =
          U n j + min (U n (j - 1)) (min (L - U n j) (V (n - 1) j - R)) -
            min (U n j) (min (L - U n (j + 1)) (V (n - 1) (j + 1) - R)) ∧
        V (n + 1) j =
          V n j + min (U n (j - 1)) (min (L - U n j) (V (n - 1) j - R)) -
            min (U (n + 1) (j - 1)) (min (L - U (n + 1) j) (V n j - R)) := by
  rw [isCRWUltradiscreteBurgersWithR_def]

private lemma max_sub_eq {α : Type*} [AddCommGroup α] [LinearOrder α] [IsOrderedAddMonoid α]
    (a b c d : α) :
    max a (max b c) - d = max (a - d) (max (b - d) (c - d)) := by
  refine le_antisymm ?_ ?_
  · rw [sub_le_iff_le_add]
    exact max_le
      (sub_le_iff_le_add.mp (le_max_left _ _))
      (max_le (sub_le_iff_le_add.mp ((le_max_left _ _).trans (le_max_right _ _)))
        (sub_le_iff_le_add.mp ((le_max_right _ _).trans (le_max_right _ _))))
  · exact max_le (sub_le_sub_right (le_max_left _ _) d)
      (max_le (sub_le_sub_right ((le_max_left _ _).trans (le_max_right _ _)) d)
        (sub_le_sub_right ((le_max_right _ _).trans (le_max_right _ _)) d))

private lemma max3_add_const_eq_sub_min {α : Type*} [AddCommGroup α] [LinearOrder α]
    [IsOrderedAddMonoid α] (a b c d : α) :
    max (a + d) (max (b + d) (c + d)) = d - min (-a) (min (-b) (-c)) := by
  rcases le_total a b with hab | hba
  · rcases le_total b c with hbc | hcb
    · have hac : a ≤ c := hab.trans hbc
      rw [max_eq_right (add_le_add_left hbc d), max_eq_right (add_le_add_left hac d),
        min_eq_right (neg_le_neg hbc), min_eq_right (neg_le_neg hac), sub_neg_eq_add, add_comm]
    · rw [max_eq_left (add_le_add_left hcb d), max_eq_right (add_le_add_left hab d),
        min_eq_left (neg_le_neg hcb), min_eq_right (neg_le_neg hab), sub_neg_eq_add, add_comm]
  · rcases le_total a c with hac | hca
    · have hbc : b ≤ c := hba.trans hac
      rw [max_eq_right (add_le_add_left hbc d), max_eq_right (add_le_add_left hac d),
        min_eq_right (neg_le_neg hbc), min_eq_right (neg_le_neg hac), sub_neg_eq_add, add_comm]
    · rcases le_total b c with hbc | hcb
      · rw [max_eq_right (add_le_add_left hbc d), max_eq_left (add_le_add_left hca d),
          min_eq_right (neg_le_neg hbc), min_eq_left (neg_le_neg hca), sub_neg_eq_add, add_comm]
      · rw [max_eq_left (add_le_add_left hcb d), max_eq_left (add_le_add_left hba d),
          min_eq_left (neg_le_neg hcb), min_eq_left (neg_le_neg hba), sub_neg_eq_add, add_comm]

private lemma coleHopf_step_diff (L R : ℝ) {F : ℤ → ℤ → ℝ}
    (hF : IsCRWUltradiscreteDiffusion R F) (n j : ℤ) :
    F (n + 1) j - F n j =
      L / 2 - min (crwUltradiscreteColeHopfU L F n (j - 1))
        (min (L - crwUltradiscreteColeHopfU L F n j)
          (crwUltradiscreteColeHopfV L F (n - 1) j - R)) := by
  have hn : n - 1 + 1 = n := by omega
  have hj : j - 1 + 1 = j := by omega
  have h1 := hF n j
  rw [h1, max_sub_eq]
  have hA : F n (j - 1) - F n j = -(crwUltradiscreteColeHopfU L F n (j - 1)) + L / 2 := by
    simp only [crwUltradiscreteColeHopfU_apply, hj]
    ring
  have hB : F n (j + 1) - F n j = -(L - crwUltradiscreteColeHopfU L F n j) + L / 2 := by
    simp only [crwUltradiscreteColeHopfU_apply]
    ring
  have hC : R + F (n - 1) j - F n j =
      -(crwUltradiscreteColeHopfV L F (n - 1) j - R) + L / 2 := by
    simp only [crwUltradiscreteColeHopfV_apply, hn]
    ring
  rw [hA, hB, hC, max3_add_const_eq_sub_min]
  simp only [neg_neg]

/-- Any solution `F` of the CRW-type ultradiscrete diffusion equation produces via the ultradiscrete
Cole--Hopf transform a solution of the CRW-type ultradiscrete Burgers equation. -/
theorem isCRWUltradiscreteBurgersWithR_of_coleHopf (L : ℝ) {R : ℝ} {F : ℤ → ℤ → ℝ}
    (hF : IsCRWUltradiscreteDiffusion R F) :
    IsCRWUltradiscreteBurgersWithR L R
      (crwUltradiscreteColeHopfU L F) (crwUltradiscreteColeHopfV L F) := by
  intro n j
  have hd0 := coleHopf_step_diff L R hF n j
  have hd1 := coleHopf_step_diff L R hF n (j + 1)
  have hd2 := coleHopf_step_diff L R hF (n + 1) j
  have hj_sub : j + 1 - 1 = j := by omega
  have hn1 : n + 1 - 1 = n := by omega
  rw [hj_sub] at hd1
  rw [hn1] at hd2
  refine ⟨?_, ?_⟩
  · have hU_lhs : crwUltradiscreteColeHopfU L F (n + 1) j =
        crwUltradiscreteColeHopfU L F n j + (F (n + 1) (j + 1) - F n (j + 1)) -
          (F (n + 1) j - F n j) := by
      simp only [crwUltradiscreteColeHopfU_apply]
      ring
    rw [hU_lhs, hd1, hd0]
    ring
  · have hV_lhs : crwUltradiscreteColeHopfV L F (n + 1) j =
        crwUltradiscreteColeHopfV L F n j + (F (n + 1 + 1) j - F (n + 1) j) -
          (F (n + 1) j - F n j) := by
      simp only [crwUltradiscreteColeHopfV_apply]
      ring
    rw [hV_lhs, hd2, hd0]
    ring

/-! ### Direct ultradiscretization of the CRW-type discrete Burgers equation -/

/-- Explicit parameter `p(R, ε) = 1 / (2 + exp(R / ε))` solving `(1 - 2p) / p = exp(R / ε)` in
`(0, 1 / 2)` for the direct CRW Burgers ultradiscrete scaling. -/
noncomputable def crwBurgersParam (R ε : ℝ) : ℝ :=
  1 / (2 + Real.exp (R / ε))

/-- Definitional expansion of `crwBurgersParam`. -/
theorem crwBurgersParam_def (R ε : ℝ) :
    crwBurgersParam R ε = 1 / (2 + Real.exp (R / ε)) := by
  unfold crwBurgersParam; rfl

/-- `crwBurgersParam R ε` is strictly positive for all `R, ε : ℝ`. -/
theorem crwBurgersParam_pos (R ε : ℝ) : 0 < crwBurgersParam R ε := by
  rw [crwBurgersParam_def]
  positivity

/-- `crwBurgersParam R ε` satisfies `(1 - 2p) / p = exp(R / ε)`. -/
theorem crwBurgersParam_identity (R ε : ℝ) :
    (1 - 2 * crwBurgersParam R ε) / crwBurgersParam R ε = Real.exp (R / ε) := by
  rw [crwBurgersParam_def]
  have hden : 2 + Real.exp (R / ε) ≠ 0 := by positivity
  field_simp
  ring

private lemma burgers_factor_eq {p R ε A B C L : ℝ} (hp : 0 < p)
    (hp_id : (1 - 2 * p) / p = Real.exp (R / ε)) :
    let uA := Real.exp ((A - L / 2) / ε)
    let uB := Real.exp ((B - L / 2) / ε)
    let vC := Real.exp ((C - L / 2) / ε)
    p * (uA + 1 / uB) - (2 * p - 1) * (1 / vC) =
      p * (Real.exp ((A - L / 2) / ε) + Real.exp ((-B + L / 2) / ε) +
        Real.exp ((R - C + L / 2) / ε)) := by
  intro uA uB vC
  have h1 : 1 / uB = Real.exp ((-B + L / 2) / ε) := by
    dsimp only [uB]
    rw [one_div, ← Real.exp_neg]
    congr 1
    ring
  have h2 : -(2 * p - 1) = p * Real.exp (R / ε) := by
    rw [← hp_id]
    field_simp
    ring
  have h3 : Real.exp (R / ε) * (1 / vC) = Real.exp ((R - C + L / 2) / ε) := by
    dsimp only [vC]
    rw [one_div, ← Real.exp_neg, ← Real.exp_add]
    congr 1
    ring
  rw [h1, sub_eq_add_neg, neg_mul_eq_neg_mul, h2, mul_assoc, h3]
  ring

/-- Direct exponential-limit identity for the first and second equations of the CRW-type discrete
Burgers system under `u = exp((U - L/2)/ε)`, `v = exp((V - L/2)/ε)`, and
`(1 - 2p) / p = exp(R / ε)`. -/
theorem crwBurgers_ultradiscrete_step_eq {p R ε L : ℝ} (hp : 0 < p) (hε : 0 < ε)
    (hp_id : (1 - 2 * p) / p = Real.exp (R / ε)) (U V : ℤ → ℤ → ℝ) (n j : ℤ) :
    let u : ℤ → ℤ → ℝ := fun m k ↦ Real.exp ((U m k - L / 2) / ε)
    let v : ℤ → ℤ → ℝ := fun m k ↦ Real.exp ((V m k - L / 2) / ε)
    (u (n + 1) j =
        u n j *
          ((p * (u n (j + 1) + 1 / u n j) - (2 * p - 1) * (1 / v (n - 1) (j + 1))) /
           (p * (u n j + 1 / u n (j - 1)) - (2 * p - 1) * (1 / v (n - 1) j))) →
      U (n + 1) j =
        U n j +
          ε * Real.log (Real.exp ((U n (j + 1) - L / 2) / ε) +
            Real.exp ((-U n j + L / 2) / ε) +
            Real.exp ((R - V (n - 1) (j + 1) + L / 2) / ε)) -
          ε * Real.log (Real.exp ((U n j - L / 2) / ε) +
            Real.exp ((-U n (j - 1) + L / 2) / ε) +
            Real.exp ((R - V (n - 1) j + L / 2) / ε))) ∧
    (v (n + 1) j =
        v n j *
          ((p * (u (n + 1) j + 1 / u (n + 1) (j - 1)) - (2 * p - 1) * (1 / v n j)) /
           (p * (u n j + 1 / u n (j - 1)) - (2 * p - 1) * (1 / v (n - 1) j))) →
      V (n + 1) j =
        V n j +
          ε * Real.log (Real.exp ((U (n + 1) j - L / 2) / ε) +
            Real.exp ((-U (n + 1) (j - 1) + L / 2) / ε) +
            Real.exp ((R - V n j + L / 2) / ε)) -
          ε * Real.log (Real.exp ((U n j - L / 2) / ε) +
            Real.exp ((-U n (j - 1) + L / 2) / ε) +
            Real.exp ((R - V (n - 1) j + L / 2) / ε))) := by
  intro u v
  have hnum_u := burgers_factor_eq hp hp_id (A := U n (j + 1)) (B := U n j)
    (C := V (n - 1) (j + 1)) (L := L)
  have hden := burgers_factor_eq hp hp_id (A := U n j) (B := U n (j - 1))
    (C := V (n - 1) j) (L := L)
  have hnum_v := burgers_factor_eq hp hp_id (A := U (n + 1) j) (B := U (n + 1) (j - 1))
    (C := V n j) (L := L)
  refine ⟨fun hu ↦ ?_, fun hv ↦ ?_⟩
  · change Real.exp ((U (n + 1) j - L / 2) / ε) =
        Real.exp ((U n j - L / 2) / ε) * _ at hu
    rw [hnum_u, hden, mul_div_mul_left _ _ hp.ne'] at hu
    have hlog := congrArg Real.log hu
    have hpos_nu : 0 < Real.exp ((U n (j + 1) - L / 2) / ε) +
        Real.exp ((-U n j + L / 2) / ε) + Real.exp ((R - V (n - 1) (j + 1) + L / 2) / ε) :=
      exp_add3_pos _ _ _
    have hpos_de : 0 < Real.exp ((U n j - L / 2) / ε) +
        Real.exp ((-U n (j - 1) + L / 2) / ε) + Real.exp ((R - V (n - 1) j + L / 2) / ε) :=
      exp_add3_pos _ _ _
    rw [Real.log_exp, Real.log_mul (Real.exp_pos _).ne' (div_pos hpos_nu hpos_de).ne',
      Real.log_exp, Real.log_div hpos_nu.ne' hpos_de.ne'] at hlog
    have hmul := congrArg (ε * ·) hlog
    rw [mul_div_cancel₀ _ hε.ne', mul_add, mul_div_cancel₀ _ hε.ne', mul_sub] at hmul
    linarith
  · change Real.exp ((V (n + 1) j - L / 2) / ε) =
        Real.exp ((V n j - L / 2) / ε) * _ at hv
    rw [hnum_v, hden, mul_div_mul_left _ _ hp.ne'] at hv
    have hlog := congrArg Real.log hv
    have hpos_nv : 0 < Real.exp ((U (n + 1) j - L / 2) / ε) +
        Real.exp ((-U (n + 1) (j - 1) + L / 2) / ε) + Real.exp ((R - V n j + L / 2) / ε) :=
      exp_add3_pos _ _ _
    have hpos_de : 0 < Real.exp ((U n j - L / 2) / ε) +
        Real.exp ((-U n (j - 1) + L / 2) / ε) + Real.exp ((R - V (n - 1) j + L / 2) / ε) :=
      exp_add3_pos _ _ _
    rw [Real.log_exp, Real.log_mul (Real.exp_pos _).ne' (div_pos hpos_nv hpos_de).ne',
      Real.log_exp, Real.log_div hpos_nv.ne' hpos_de.ne'] at hlog
    have hmul := congrArg (ε * ·) hlog
    rw [mul_div_cancel₀ _ hε.ne', mul_add, mul_div_cancel₀ _ hε.ne', mul_sub] at hmul
    linarith

private lemma max_sub_half_eq_sub_min (R a b c L : ℝ) :
    max (a - L / 2) (max (-b + L / 2) (R - c + L / 2)) =
      L / 2 - min b (min (L - a) (c - R)) := by
  have h1 : a - L / 2 = -(L - a) + L / 2 := by ring
  have h3 : R - c + L / 2 = -(c - R) + L / 2 := by ring
  rw [h1, h3, max3_add_const_eq_sub_min]
  simp only [neg_neg, min_left_comm]

/-- Direct ultradiscrete limit from the CRW-type discrete Burgers equation: if `(u_ε, v_ε)`
solves `IsCRWDiscreteBurgers (crwBurgersParam R ε)` via the exponential ansatz
`exp((U_ε - L/2)/ε), exp((V_ε - L/2)/ε)` with `U_ε → U` and `V_ε → V` pointwise as `ε → 0⁺`,
then `(U, V)` satisfies `IsCRWUltradiscreteBurgersWithR L R U V`. -/
theorem tendsto_crwBurgers_ultradiscrete {L R : ℝ} {U_ε V_ε : ℝ → ℤ → ℤ → ℝ}
    {U V : ℤ → ℤ → ℝ}
    (hU : ∀ n j : ℤ, Tendsto (fun ε ↦ U_ε ε n j) (nhdsWithin 0 (Ioi 0)) (nhds (U n j)))
    (hV : ∀ n j : ℤ, Tendsto (fun ε ↦ V_ε ε n j) (nhdsWithin 0 (Ioi 0)) (nhds (V n j)))
    (hsol : ∀ ε : ℝ, 0 < ε →
      IsCRWDiscreteBurgers (crwBurgersParam R ε)
        (fun n j ↦ Real.exp ((U_ε ε n j - L / 2) / ε))
        (fun n j ↦ Real.exp ((V_ε ε n j - L / 2) / ε))) :
    IsCRWUltradiscreteBurgersWithR L R U V := by
  intro n j
  have hden_lim :
      Tendsto
        (fun ε : ℝ ↦
          ε * Real.log (Real.exp ((U_ε ε n j - L / 2) / ε) +
            Real.exp ((-U_ε ε n (j - 1) + L / 2) / ε) +
            Real.exp ((R - V_ε ε (n - 1) j + L / 2) / ε)))
        (nhdsWithin 0 (Ioi 0))
        (nhds (L / 2 - min (U n (j - 1)) (min (L - U n j) (V (n - 1) j - R)))) := by
    rw [← max_sub_half_eq_sub_min R (U n j) (U n (j - 1)) (V (n - 1) j) L]
    exact tendsto_ultradiscrete_max3_of_tendsto ((hU n j).sub tendsto_const_nhds)
      ((hU n (j - 1)).neg.add tendsto_const_nhds)
      ((tendsto_const_nhds.sub (hV (n - 1) j)).add tendsto_const_nhds)
  have hnum_u_lim :
      Tendsto
        (fun ε : ℝ ↦
          ε * Real.log (Real.exp ((U_ε ε n (j + 1) - L / 2) / ε) +
            Real.exp ((-U_ε ε n j + L / 2) / ε) +
            Real.exp ((R - V_ε ε (n - 1) (j + 1) + L / 2) / ε)))
        (nhdsWithin 0 (Ioi 0))
        (nhds (L / 2 - min (U n j) (min (L - U n (j + 1)) (V (n - 1) (j + 1) - R)))) := by
    rw [← max_sub_half_eq_sub_min R (U n (j + 1)) (U n j) (V (n - 1) (j + 1)) L]
    exact tendsto_ultradiscrete_max3_of_tendsto ((hU n (j + 1)).sub tendsto_const_nhds)
      ((hU n j).neg.add tendsto_const_nhds)
      ((tendsto_const_nhds.sub (hV (n - 1) (j + 1))).add tendsto_const_nhds)
  have hnum_v_lim :
      Tendsto
        (fun ε : ℝ ↦
          ε * Real.log (Real.exp ((U_ε ε (n + 1) j - L / 2) / ε) +
            Real.exp ((-U_ε ε (n + 1) (j - 1) + L / 2) / ε) +
            Real.exp ((R - V_ε ε n j + L / 2) / ε)))
        (nhdsWithin 0 (Ioi 0))
        (nhds (L / 2 - min (U (n + 1) (j - 1)) (min (L - U (n + 1) j) (V n j - R)))) := by
    rw [← max_sub_half_eq_sub_min R (U (n + 1) j) (U (n + 1) (j - 1)) (V n j) L]
    exact tendsto_ultradiscrete_max3_of_tendsto ((hU (n + 1) j).sub tendsto_const_nhds)
      ((hU (n + 1) (j - 1)).neg.add tendsto_const_nhds)
      ((tendsto_const_nhds.sub (hV n j)).add tendsto_const_nhds)
  have heq_u :
      ∀ᶠ ε in nhdsWithin (0 : ℝ) (Ioi 0),
        U_ε ε (n + 1) j =
          U_ε ε n j +
            ε * Real.log (Real.exp ((U_ε ε n (j + 1) - L / 2) / ε) +
              Real.exp ((-U_ε ε n j + L / 2) / ε) +
              Real.exp ((R - V_ε ε (n - 1) (j + 1) + L / 2) / ε)) -
            ε * Real.log (Real.exp ((U_ε ε n j - L / 2) / ε) +
              Real.exp ((-U_ε ε n (j - 1) + L / 2) / ε) +
              Real.exp ((R - V_ε ε (n - 1) j + L / 2) / ε)) := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact (crwBurgers_ultradiscrete_step_eq (crwBurgersParam_pos R ε) hε
      (crwBurgersParam_identity R ε) (U_ε ε) (V_ε ε) n j).1
      ((isCRWDiscreteBurgers_iff.mp (hsol ε hε)) n j).1
  have heq_v :
      ∀ᶠ ε in nhdsWithin (0 : ℝ) (Ioi 0),
        V_ε ε (n + 1) j =
          V_ε ε n j +
            ε * Real.log (Real.exp ((U_ε ε (n + 1) j - L / 2) / ε) +
              Real.exp ((-U_ε ε (n + 1) (j - 1) + L / 2) / ε) +
              Real.exp ((R - V_ε ε n j + L / 2) / ε)) -
            ε * Real.log (Real.exp ((U_ε ε n j - L / 2) / ε) +
              Real.exp ((-U_ε ε n (j - 1) + L / 2) / ε) +
              Real.exp ((R - V_ε ε (n - 1) j + L / 2) / ε)) := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact (crwBurgers_ultradiscrete_step_eq (crwBurgersParam_pos R ε) hε
      (crwBurgersParam_identity R ε) (U_ε ε) (V_ε ε) n j).2
      ((isCRWDiscreteBurgers_iff.mp (hsol ε hε)) n j).2
  refine ⟨?_, ?_⟩
  · have hlim_rhs := (((hU n j).add hnum_u_lim).sub hden_lim).congr' (heq_u.mono fun _ h ↦ h.symm)
    have hres := tendsto_nhds_unique (hU (n + 1) j) hlim_rhs
    linarith
  · have hlim_rhs := (((hV n j).add hnum_v_lim).sub hden_lim).congr' (heq_v.mono fun _ h ↦ h.symm)
    have hres := tendsto_nhds_unique (hV (n + 1) j) hlim_rhs
    linarith

/-! ### Standard ultradiscrete Burgers equation (`R = -∞`) and Rule 184 -/

/-- The standard ultradiscrete Burgers equation with capacity `L` over any ordered commutative
group `α`: `U (n + 1) j = U n j + min (U n (j - 1)) (L - U n j) - min (U n j) (L - U n (j + 1))`.
-/
def IsUltradiscreteBurgers {α : Type*} [AddCommGroup α] [LinearOrder α]
    (L : α) (U : ℤ → ℤ → α) : Prop :=
  ∀ n j : ℤ,
    U (n + 1) j =
      U n j + min (U n (j - 1)) (L - U n j) - min (U n j) (L - U n (j + 1))

/-- Definitional expansion of `IsUltradiscreteBurgers`. -/
theorem isUltradiscreteBurgers_def {α : Type*} [AddCommGroup α] [LinearOrder α]
    (L : α) (U : ℤ → ℤ → α) :
    IsUltradiscreteBurgers L U =
      (∀ n j : ℤ,
        U (n + 1) j =
          U n j + min (U n (j - 1)) (L - U n j) - min (U n j) (L - U n (j + 1))) := by
  unfold IsUltradiscreteBurgers; rfl

/-- Characterization of `IsUltradiscreteBurgers`. -/
@[simp, grind =]
theorem isUltradiscreteBurgers_iff {α : Type*} [AddCommGroup α] [LinearOrder α]
    {L : α} {U : ℤ → ℤ → α} :
    IsUltradiscreteBurgers L U ↔
      ∀ n j : ℤ,
        U (n + 1) j =
          U n j + min (U n (j - 1)) (L - U n j) - min (U n j) (L - U n (j + 1)) := by
  rw [isUltradiscreteBurgers_def]

/-- As `R → -∞` (`Filter.atBot`), the `U`-update operator of the CRW-type ultradiscrete Burgers
equation eventually equals the standard ultradiscrete Burgers update at every fixed `(n, j)`. -/
theorem eventually_ud_gburgers_eq_ud_burgers {α : Type*} [AddCommGroup α] [LinearOrder α]
    [IsOrderedAddMonoid α] (L : α) (U V : ℤ → ℤ → α) (n j : ℤ) :
    ∀ᶠ R in atBot,
      U n j + min (U n (j - 1)) (min (L - U n j) (V (n - 1) j - R)) -
          min (U n j) (min (L - U n (j + 1)) (V (n - 1) (j + 1) - R)) =
        U n j + min (U n (j - 1)) (L - U n j) - min (U n j) (L - U n (j + 1)) := by
  let B := min (V (n - 1) j - min (U n (j - 1)) (L - U n j))
    (V (n - 1) (j + 1) - min (U n j) (L - U n (j + 1)))
  filter_upwards [eventually_le_atBot B] with R hR
  have h1 : min (U n (j - 1)) (L - U n j) ≤ V (n - 1) j - R := by
    have hR1 : R ≤ V (n - 1) j - min (U n (j - 1)) (L - U n j) := hR.trans (min_le_left _ _)
    exact le_sub_iff_add_le.mpr (add_comm R _ ▸ le_sub_iff_add_le.mp hR1)
  have h2 : min (U n j) (L - U n (j + 1)) ≤ V (n - 1) (j + 1) - R := by
    have hR2 : R ≤ V (n - 1) (j + 1) - min (U n j) (L - U n (j + 1)) := hR.trans (min_le_right _ _)
    exact le_sub_iff_add_le.mpr (add_comm R _ ▸ le_sub_iff_add_le.mp hR2)
  have hm1 : min (U n (j - 1)) (min (L - U n j) (V (n - 1) j - R)) =
      min (U n (j - 1)) (L - U n j) := by
    rw [← min_assoc, min_eq_left h1]
  have hm2 : min (U n j) (min (L - U n (j + 1)) (V (n - 1) (j + 1) - R)) =
      min (U n j) (L - U n (j + 1)) := by
    rw [← min_assoc, min_eq_left h2]
  rw [hm1, hm2]

/-- Local update rule of Elementary Cellular Automaton Rule 184 (`10111000₂ = 184`) on binary
neighborhoods `(a, b, c) ∈ {0, 1}^3` (coded over `ℤ`). -/
def rule184Local (a b c : ℤ) : ℤ :=
  if b = 1 then (if c = 1 then 1 else 0) else (if a = 1 then 1 else 0)

/-- Definitional expansion of `rule184Local`. -/
theorem rule184Local_def :
    rule184Local = fun a b c ↦
      if b = 1 then (if c = 1 then 1 else 0) else (if a = 1 then 1 else 0) := by
  unfold rule184Local; rfl

/-- Pointwise evaluation of `rule184Local`. -/
@[simp, grind =]
theorem rule184Local_apply (a b c : ℤ) :
    rule184Local a b c =
      if b = 1 then (if c = 1 then 1 else 0) else (if a = 1 then 1 else 0) := by
  rw [rule184Local_def]

/-- When `L = 1` and neighboring states lie in `{0, 1}`, the ultradiscrete Burgers update rule
coincides with Elementary Cellular Automaton Rule 184. -/
theorem rule184_eq_ultradiscreteBurgers {a b c : ℤ}
    (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) (hc : c = 0 ∨ c = 1) :
    b + min a (1 - b) - min b (1 - c) = rule184Local a b c := by
  rw [rule184Local_apply]
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> simp

/-- Non-vacuity witness: the non-affine space-time wave `F n j = max 0 (n + j)` solves the
CRW-type ultradiscrete diffusion equation at `R = 0`, and its ultradiscrete Cole--Hopf transform
yields a non-constant solution of the CRW-type ultradiscrete Burgers equation for `L = 2`. -/
theorem exists_nonconstant_ultradiscrete_coleHopf_sol :
    let F : ℤ → ℤ → ℝ := fun n j ↦ max 0 ((n + j : ℤ) : ℝ)
    IsCRWUltradiscreteDiffusion 0 F ∧
      IsCRWUltradiscreteBurgersWithR (2 : ℝ) 0
        (crwUltradiscreteColeHopfU 2 F) (crwUltradiscreteColeHopfV 2 F) ∧
      crwUltradiscreteColeHopfU 2 F 0 0 ≠ crwUltradiscreteColeHopfU 2 F 0 (-1) := by
  intro F
  have hF : IsCRWUltradiscreteDiffusion 0 F := by
    intro n j
    dsimp [F]
    rw [zero_add]
    have h1 : ((n + (j - 1) : ℤ) : ℝ) ≤ ((n + (j + 1) : ℤ) : ℝ) := by
      exact_mod_cast (by omega : n + (j - 1) ≤ n + (j + 1))
    have h2 : ((n - 1 + j : ℤ) : ℝ) ≤ ((n + (j + 1) : ℤ) : ℝ) := by
      exact_mod_cast (by omega : n - 1 + j ≤ n + (j + 1))
    have h3 : ((n + 1 + j : ℤ) : ℝ) = ((n + (j + 1) : ℤ) : ℝ) := by
      exact_mod_cast (by omega : n + 1 + j = n + (j + 1))
    have hm1 : max (0 : ℝ) ((n + (j - 1) : ℤ) : ℝ) ≤ max 0 ((n + (j + 1) : ℤ) : ℝ) :=
      max_le_max_left 0 h1
    have hm2 : max (0 : ℝ) ((n - 1 + j : ℤ) : ℝ) ≤ max 0 ((n + (j + 1) : ℤ) : ℝ) :=
      max_le_max_left 0 h2
    rw [h3, max_eq_left hm2, max_eq_right hm1]
  refine ⟨hF, isCRWUltradiscreteBurgersWithR_of_coleHopf 2 hF, ?_⟩
  simp only [crwUltradiscreteColeHopfU_apply, F]
  norm_num

end Papers.arxiv_2104_14009

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James David Nixon, "A Family of Bounded and
   Analytic Hyper-Operators", arXiv:2106.03935, https://arxiv.org/abs/2106.03935. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_03935.BoundedTetration
public import Papers.arxiv_2106_03935.Defs

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Papers.arxiv_2106_03935.BoundedTetrationSeries
import Papers.arxiv_2106_03935.HexationCert
import Papers.arxiv_2106_03935.HexationKoenigsCert
import Papers.arxiv_2106_03935.HexationTetCert
import Papers.arxiv_2106_03935.SchwarzKoenigsLift

/-!
# Refutation of the Hyper-Operator Chain Theorem (`arXiv:2106.03935v1`, Section 5)

This module formalizes Section 5 (`ALGBND`, `main.tex:647-669`) of James David Nixon, *A Family of
Bounded and Analytic Hyper-Operators* (`arXiv:2106.03935v1`), establishing:

1. **Literal $n = 0, 1$ obstructions**: `algbnd_literal_n0_refuted` shows no sequence satisfies
   `IsHyperOpChain α` (`F₀ z = α z` fails `1 < (F₀ x).re` near `0`), and
   `algbnd_literal_n1_not_mapsTo_and_unbounded` shows $F_1(z) = \alpha^z$ neither preserves
   `rightHalfPlane` nor satisfies `F₁ x < e` for $x > 0$.
2. **Prefix validity at $n = 2$**: `algbnd_prefix_n2_valid` verifies that `tet α` satisfies all
   `ALGBND` properties (1)–(5) on `rightHalfPlane` for all $\alpha \in (1, \eta)$.
3. **Uniqueness of level 2 on the satisfiable prefix**: `tet_eq_of_level2_prefix` proves that
   any function `f : ℂ → ℂ` satisfying the level-2 `ALGBND` properties at $\alpha = \sqrt{2}$
   agrees identically with `tet (Real.sqrt 2)` on `rightHalfPlane`, with non-vacuity witness
   `tet_sqrt_two_level2_prefix_witness`.
4. **Hexation obstruction (`n = 4`)**: `algbnd_tailChain_refuted` and `algbnd_chain_refuted`
   disprove the existence of any `IsHyperOpTailChain (Real.sqrt 2)` (and hence any
   `IsHyperOpChain (Real.sqrt 2)`) under standard Lean axioms by lifting `F 3` and `F 4` to the
   unit disk via `period_disk_lift`, locating the unique fixed point $w_3$ of `F 3` in
   $(w_{3,\mathrm{lo}}/D, w_{3,\mathrm{hi}}/D)$, bounding $\lambda_3 = F_3'(w_3)$, and applying
   the Schwarz-lemma even-part estimate to the centered Cayley transform of `G₄` against
   `cert_schwarz_ineq`.

## Source correspondence

* `arXiv:2106.03935v1`, Section 5 (`main.tex` lines 647–669): `\label{ALGBND}`.

## Formalization notes

* `ALGBND` (`main.tex:647-669`) is irreparably false both at $n = 0, 1$
  (`algbnd_literal_n0_refuted`, `algbnd_literal_n1_not_mapsTo_and_unbounded`) and for the weakened
  tail specification starting at level $n = 2$ for $\alpha = \sqrt{2}$ (`algbnd_tailChain_refuted`,
  stopping by level $n = 4$).
-/

public section

open Filter Function Metric Set Topology
open scoped BigOperators Real

namespace Papers.arxiv_2106_03935

/-! ### 1. Literal `n = 0, 1` refutations and `n = 2` prefix validity -/

/-- No sequence `F : ℕ → ℂ → ℂ` satisfies the literal `ALGBND` specification
`IsHyperOpChain α F`, since `F 0 x = α * x` fails `1 < (F 0 x).re` for small positive `x`. -/
theorem algbnd_literal_n0_refuted :
    ∀ (α : ℝ) (F : ℕ → ℂ → ℂ), ¬ IsHyperOpChain α F := by
  intro α F hF
  rcases isHyperOpChain_iff.mp hF with ⟨h0, _, _, hbd, _, _, _⟩
  let x : ℝ := 1 / (|α| + 1)
  have hx_pos : 0 < x := by dsimp [x]; positivity
  have h1 := ((hbd 0).1 x hx_pos).2.1
  rw [h0] at h1
  have hre : ((α : ℂ) * (x : ℂ)).re = α * x := by simp
  rw [hre] at h1
  have hle : α * x ≤ |α| * x := mul_le_mul_of_nonneg_right (le_abs_self α) hx_pos.le
  have hlt1 : |α| * x < 1 := by
    dsimp [x]
    rw [mul_one_div, div_lt_one (by positivity)]
    linarith
  linarith

/-- For every `α > 1`, `F₁ z = exp (z * log α)` neither maps `rightHalfPlane` into `rightHalfPlane`
nor stays bounded below `Real.exp 1` on `(0, ∞)`. -/
theorem algbnd_literal_n1_not_mapsTo_and_unbounded {α : ℝ} (hα : 1 < α) :
    let F₁ : ℂ → ℂ := fun z ↦ Complex.exp (z * (Real.log α : ℂ))
    ¬ MapsTo F₁ rightHalfPlane rightHalfPlane ∧
      ¬ (∀ x : ℝ, 0 < x → (F₁ (x : ℂ)).re < Real.exp 1) := by
  intro F₁
  have hα_pos : 0 < α := by linarith
  have hlog_pos : 0 < Real.log α := Real.log_pos hα
  refine ⟨fun hmaps ↦ ?_, fun hbd ↦ ?_⟩
  · let z : ℂ := 1 + ((Real.pi / Real.log α : ℝ) : ℂ) * Complex.I
    have hz_rhp : z ∈ rightHalfPlane := by rw [mem_rightHalfPlane_iff]; simp [z]
    have hfz : F₁ z = -(α : ℂ) := by
      have hmul : z * (Real.log α : ℂ) = (Real.log α : ℂ) + (Real.pi : ℂ) * Complex.I := by
        dsimp [z]; push_cast; field_simp [hlog_pos.ne']
      dsimp only [F₁]
      rw [hmul, Complex.exp_add, Complex.exp_pi_mul_I, ← Complex.ofReal_exp, Real.exp_log hα_pos]
      ring
    have hre := mem_rightHalfPlane_iff.mp (hmaps hz_rhp)
    rw [hfz, Complex.neg_re, Complex.ofReal_re] at hre
    linarith
  · let x : ℝ := 2 / Real.log α
    have hx_pos : 0 < x := div_pos (by norm_num) hlog_pos
    have hlt := hbd x hx_pos
    have hfx : (F₁ (x : ℂ)).re = Real.exp 2 := by
      dsimp only [F₁, x]
      rw [← Complex.ofReal_mul, div_mul_cancel₀ _ hlog_pos.ne', ← Complex.ofReal_exp,
        Complex.ofReal_re]
    rw [hfx, Real.exp_lt_exp] at hlt
    linarith

/-- For every `α ∈ (1, etaThreshold)`, `tet α` satisfies all `ALGBND` properties (1)–(5) on
`rightHalfPlane`. -/
theorem algbnd_prefix_n2_valid {α : ℝ} (hα1 : 1 < α) (hαη : α < etaThreshold) :
    DifferentiableOn ℂ (tet α) rightHalfPlane ∧
      MapsTo (tet α) rightHalfPlane rightHalfPlane ∧
      (∀ x : ℝ, 0 < x → (tet α (x : ℂ)).im = 0 ∧ 1 < (tet α (x : ℂ)).re ∧
        (tet α (x : ℂ)).re < Real.exp 1) ∧
      StrictMonoOn (fun x : ℝ ↦ (tet α (x : ℂ)).re) (Set.Ioi 0) ∧
      (let P : ℝ := 2 * Real.pi / |Real.log (tetMultiplier α)|;
        0 < P ∧
        (∀ z ∈ rightHalfPlane, tet α (z + (P : ℂ) * Complex.I) = tet α z) ∧
        InjOn (tet α) {z ∈ rightHalfPlane | 0 ≤ z.im ∧ z.im < P}) ∧
      (∀ z ∈ rightHalfPlane, deriv (tet α) z ≠ 0) ∧
      (∀ z ∈ rightHalfPlane,
        Complex.exp (tet α z * (Real.log α : ℂ)) = tet α (z + 1)) ∧
      tet α 1 = (α : ℂ) := by
  have hlog_neg : Real.log (tetMultiplier α) < 0 :=
    Real.log_neg (tetMultiplier_pos hα1 hαη) (tetMultiplier_lt_one hα1 hαη)
  have hP_pos : 0 < 2 * Real.pi / |Real.log (tetMultiplier α)| :=
    div_pos Real.two_pi_pos (abs_pos.mpr hlog_neg.ne)
  let P : ℝ := 2 * Real.pi / |Real.log (tetMultiplier α)|
  have h5 : 0 < P ∧
      (∀ z ∈ rightHalfPlane, tet α (z + (P : ℂ) * Complex.I) = tet α z) ∧
      InjOn (tet α) {z ∈ rightHalfPlane | 0 ≤ z.im ∧ z.im < P} := by
    refine ⟨hP_pos, fun z _ ↦ tet_periodic hα1 hαη z, (injOn_tet_strip hα1 hαη).mono ?_⟩
    intro z hz
    exact ⟨by linarith [mem_rightHalfPlane_iff.mp hz.1], hz.2.1, hz.2.2⟩
  exact ⟨differentiableOn_tet hα1 hαη, tet_mapsTo_rightHalfPlane hα1 hαη,
    fun x hx ↦ ⟨tet_real_im_eq_zero hα1 hαη (by linarith),
      (tet_real_mem_Ioo hα1 hαη hx).1,
      (tet_real_mem_Ioo hα1 hαη hx).2.trans (tetFixedPt_lt_exp_one hα1 hαη)⟩,
    (strictMonoOn_tet_real hα1 hαη).mono fun x hx ↦ by
      change (-1 : ℝ) < x; linarith [show (0 : ℝ) < x from hx],
    h5,
    fun _ hz ↦ deriv_tet_ne_zero hα1 hαη hz,
    fun _ hz ↦ tet_add_one hα1 hαη (by linarith [mem_rightHalfPlane_iff.mp hz]),
    tet_one hα1 hαη⟩

/-! ### 2. Monotone squeeze and uniqueness of `F 2 = tet (Real.sqrt 2)` -/

private lemma certScale_eq : certScale = 100000000000 := by decide

private lemma scalar_const_checks :
    141000000000 ≤ sqrt2Lo ∧ 0 < w3Lo ∧ sqrt2Hi < w3Lo ∧ w3Lo < w2Lo ∧
      sqrt2Hi ≤ 2 * certScale ∧ w2Hi < 2 * certScale ∧ 0 < lam2Lo ∧ lam2Hi < certScale ∧
      2 * y0Hi * z0Hi ≤ 2 * w3Lo ^ 2 := by
  decide

private lemma sqrt2_ge_141 : (1.41 : ℝ) ≤ Real.sqrt 2 := by
  have h141 : ((141000000000 : ℕ) : ℝ) / certScale = 1.41 := by rw [certScale_eq]; norm_num
  have hdiv : ((141000000000 : ℕ) : ℝ) / certScale ≤ (sqrt2Lo : ℝ) / certScale :=
    div_le_div_of_nonneg_right (by exact_mod_cast scalar_const_checks.1) certScale_pos.le
  exact (h141.symm.le.trans hdiv).trans sqrt2_mem_Icc.1

private lemma sqrt2_gt_141 : (1.41 : ℝ) < Real.sqrt 2 := by
  rw [Real.lt_sqrt (by norm_num)]; norm_num

private lemma sqrt2_lt_w3Lo : Real.sqrt 2 < (w3Lo : ℝ) / certScale :=
  sqrt2_mem_Icc.2.trans_lt
    (div_lt_div_of_pos_right (by exact_mod_cast scalar_const_checks.2.2.1) certScale_pos)

private lemma sqrt2_lt_fixedPtF2 : Real.sqrt 2 < fixedPtF2 := by
  have hw : (w3Lo : ℝ) / certScale < (w2Lo : ℝ) / certScale :=
    div_lt_div_of_pos_right (by exact_mod_cast scalar_const_checks.2.2.2.1) certScale_pos
  exact (sqrt2_lt_w3Lo.trans hw).trans_le fixedPtF2_mem_Icc.1

private lemma fixedPtF2_gt_141 : (1.41 : ℝ) < fixedPtF2 :=
  sqrt2_ge_141.trans_lt sqrt2_lt_fixedPtF2

private lemma fixedPtF2_lt_two : fixedPtF2 < 2 := by
  have hlt : (w2Hi : ℝ) / certScale < 2 := by
    rw [div_lt_iff₀ certScale_pos]
    exact_mod_cast (by simpa [mul_comm] using scalar_const_checks.2.2.2.2.2.1 :
      w2Hi < 2 * certScale)
  exact fixedPtF2_mem_Icc.2.trans_lt hlt

private lemma lam2_pos_and_lt_one :
    0 < deriv tetReal fixedPtF2 ∧ deriv tetReal fixedPtF2 < 1 := by
  have h0 : (0 : ℝ) < (lam2Lo : ℝ) / certScale :=
    div_pos (by exact_mod_cast scalar_const_checks.2.2.2.2.2.2.1) certScale_pos
  have h1 : (lam2Hi : ℝ) / certScale < 1 :=
    (div_lt_one certScale_pos).mpr (by exact_mod_cast scalar_const_checks.2.2.2.2.2.2.2.1)
  exact ⟨h0.trans_le lam2_mem_Icc.1, lam2_mem_Icc.2.trans_lt h1⟩

private lemma tailChain_F1 {α : ℝ} {F : ℕ → ℂ → ℂ} (hF : IsHyperOpTailChain α F) :
    F 1 = fun z ↦ Complex.exp (z * (Real.log α : ℂ)) :=
  (isHyperOpTailChain_iff.mp hF).1

private lemma tailChain_diff {α : ℝ} {F : ℕ → ℂ → ℂ} (hF : IsHyperOpTailChain α F)
    (n : ℕ) (hn : 2 ≤ n) : DifferentiableOn ℂ (F n) rightHalfPlane :=
  ((isHyperOpTailChain_iff.mp hF).2.1 n hn).1

private lemma tailChain_maps {α : ℝ} {F : ℕ → ℂ → ℂ} (hF : IsHyperOpTailChain α F)
    (n : ℕ) (hn : 2 ≤ n) : MapsTo (F n) rightHalfPlane rightHalfPlane :=
  ((isHyperOpTailChain_iff.mp hF).2.1 n hn).2

private lemma tailChain_real_im {α : ℝ} {F : ℕ → ℂ → ℂ} (hF : IsHyperOpTailChain α F)
    (n : ℕ) (hn : 2 ≤ n) {x : ℝ} (hx : 0 < x) : (F n (x : ℂ)).im = 0 :=
  (((isHyperOpTailChain_iff.mp hF).2.2.1 n hn).1 x hx).1

private lemma tailChain_real_one_lt {α : ℝ} {F : ℕ → ℂ → ℂ} (hF : IsHyperOpTailChain α F)
    (n : ℕ) (hn : 2 ≤ n) {x : ℝ} (hx : 0 < x) : 1 < (F n (x : ℂ)).re :=
  (((isHyperOpTailChain_iff.mp hF).2.2.1 n hn).1 x hx).2.1

private lemma tailChain_mono {α : ℝ} {F : ℕ → ℂ → ℂ} (hF : IsHyperOpTailChain α F)
    (n : ℕ) (hn : 2 ≤ n) : MonotoneOn (fun x : ℝ ↦ (F n (x : ℂ)).re) (Set.Ioi 0) :=
  ((isHyperOpTailChain_iff.mp hF).2.2.1 n hn).2

private lemma tailChain_per {α : ℝ} {F : ℕ → ℂ → ℂ} (hF : IsHyperOpTailChain α F)
    (n : ℕ) (hn : 2 ≤ n) :
    ∃ P : ℝ, P ≠ 0 ∧ ∀ z ∈ rightHalfPlane, F n (z + (P : ℂ) * Complex.I) = F n z :=
  (isHyperOpTailChain_iff.mp hF).2.2.2.1 n hn

private lemma tailChain_fe {α : ℝ} {F : ℕ → ℂ → ℂ} (hF : IsHyperOpTailChain α F)
    (n : ℕ) (hn : 2 ≤ n) : ∀ z ∈ rightHalfPlane, F (n - 1) (F n z) = F n (z + 1) :=
  ((isHyperOpTailChain_iff.mp hF).2.2.2.2 n hn).1

private lemma tailChain_at_one {α : ℝ} {F : ℕ → ℂ → ℂ} (hF : IsHyperOpTailChain α F)
    (n : ℕ) (hn : 2 ≤ n) : F n 1 = (α : ℂ) :=
  ((isHyperOpTailChain_iff.mp hF).2.2.2.2 n hn).2

private lemma tendsto_of_monotoneOn_nat_tendsto {f : ℝ → ℝ} {L : ℝ}
    (hf_mono : MonotoneOn f (Set.Ioi 0))
    (hf_nat : Tendsto (fun k : ℕ ↦ f ((k + 1 : ℕ) : ℝ)) atTop (𝓝 L)) :
    Tendsto f atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop] at hf_nat ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hf_nat ε hε
  refine ⟨(N + 1 : ℕ), fun x hx ↦ ?_⟩
  have hfx_pos : 0 < x := lt_of_lt_of_le (by positivity) hx
  have hN_le_fl : N + 1 ≤ Nat.floor x := Nat.le_floor hx
  have hfl_pos : 0 < Nat.floor x := Nat.lt_of_lt_of_le (Nat.succ_pos N) hN_le_fl
  let m : ℕ := Nat.floor x - 1
  have hm_ge : N ≤ m := by omega
  have hm1_eq : (m + 1 : ℕ) = Nat.floor x := by omega
  have hm1_le : ((m + 1 : ℕ) : ℝ) ≤ x := by rw [hm1_eq]; exact Nat.floor_le hfx_pos.le
  have hx_le : x ≤ ((m + 2 : ℕ) : ℝ) := by
    rw [show m + 2 = Nat.floor x + 1 by omega]
    push_cast
    exact (Nat.lt_floor_add_one x).le
  have hlo0 := hf_mono (by positivity : (0 : ℝ) < ((m + 1 : ℕ) : ℝ)) hfx_pos hm1_le
  have hhi0 := hf_mono hfx_pos (by positivity : (0 : ℝ) < ((m + 2 : ℕ) : ℝ)) hx_le
  have hlo : f ((m : ℝ) + 1) ≤ f x := by
    have heq : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
    exact heq ▸ hlo0
  have hhi : f x ≤ f ((m : ℝ) + 1 + 1) := by
    have heq : ((m + 2 : ℕ) : ℝ) = (m : ℝ) + 1 + 1 := by push_cast; ring
    exact heq ▸ hhi0
  have hd1 := abs_lt.mp (by simpa [Real.dist_eq] using hN m hm_ge)
  have hd2 := abs_lt.mp (by simpa [Real.dist_eq] using hN (m + 1) (by omega))
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

private lemma real_deriv_eq_of_differentiableOn {g : ℂ → ℂ}
    (hg_diff : DifferentiableOn ℂ g rightHalfPlane)
    (hg_real : ∀ x : ℝ, 0 < x → (g (x : ℂ)).im = 0) {w : ℝ} (hw : 0 < w) :
    deriv g (w : ℂ) = ((deriv (fun x : ℝ ↦ (g (x : ℂ)).re) w : ℝ) : ℂ) := by
  have hw_rhp : (w : ℂ) ∈ rightHalfPlane := by rw [mem_rightHalfPlane_iff]; simpa using hw
  have hg_at : HasDerivAt (fun x : ℝ ↦ g (x : ℂ)) (deriv g (w : ℂ)) w := by
    simpa using (hg_diff.differentiableAt (isOpen_rightHalfPlane.mem_nhds hw_rhp)).hasDerivAt
      |>.comp_ofReal
  have hr_at : HasDerivAt (fun x : ℝ ↦ (g (x : ℂ)).re)
      (deriv (fun x : ℝ ↦ (g (x : ℂ)).re) w) w := by
    have h := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt w hg_at).differentiableAt.hasDerivAt
    exact h.congr_deriv h.deriv.symm
  have hc_at : HasDerivAt (fun x : ℝ ↦ ((g (x : ℂ)).re : ℂ))
      ((deriv (fun x : ℝ ↦ (g (x : ℂ)).re) w : ℝ) : ℂ) w :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt w hr_at
  have hev : (fun x : ℝ ↦ g (x : ℂ)) =ᶠ[𝓝 w] fun x : ℝ ↦ ((g (x : ℂ)).re : ℂ) := by
    filter_upwards [isOpen_Ioi.mem_nhds hw] with x hx
    exact Complex.ext rfl (hg_real x hx)
  exact hg_at.unique (hc_at.congr_of_eventuallyEq hev)

private lemma hasDerivAt_re_of_differentiableOn {g : ℂ → ℂ}
    (hg_diff : DifferentiableOn ℂ g rightHalfPlane) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ ↦ (g (t : ℂ)).re) (deriv (fun t : ℝ ↦ (g (t : ℂ)).re) x) x := by
  have hx_rhp : (x : ℂ) ∈ rightHalfPlane := by rw [mem_rightHalfPlane_iff]; simpa using hx
  have hg_at := (hg_diff.differentiableAt (isOpen_rightHalfPlane.mem_nhds hx_rhp)).hasDerivAt
    |>.comp_ofReal
  have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hg_at
  exact h.congr_deriv h.deriv.symm

private lemma tet_sqrt_two_series_ball_analytic :
    let T₂ : ℂ → ℂ :=
      fun u ↦ (2 : ℂ) - tetInvSum (Real.sqrt 2) (u * (tetInitCoord (Real.sqrt 2) : ℂ))
    AnalyticOnNhd ℂ T₂ (ball (0 : ℂ) 1) ∧ T₂ 0 = (2 : ℂ) ∧
      ∀ z : ℂ, Complex.exp (z * (Real.log (Real.log 2) : ℂ)) ∈ ball (0 : ℂ) 1 →
        T₂ (Complex.exp (z * (Real.log (Real.log 2) : ℂ))) = tet (Real.sqrt 2) z := by
  intro T₂
  have hα1 := sqrt_two_gt_one
  have hαη := sqrt_two_lt_etaThreshold
  have hanS := (hasFPowerSeriesOnBall_tetInvSum hα1 hαη).analyticOnNhd
  have hv1 := tetInitCoord_pos hα1 hαη
  have hlam_pos : 0 < tetMultiplier (Real.sqrt 2) := tetMultiplier_pos hα1 hαη
  have hlam_lt : tetMultiplier (Real.sqrt 2) < 1 := tetMultiplier_lt_one hα1 hαη
  have hrad_div : ENNReal.ofReal (tetInitCoord (Real.sqrt 2) / tetMultiplier (Real.sqrt 2)) <
      (tetInvSeries (Real.sqrt 2)).radius := by
    rw [tetInvSeries_def]; exact tetInitCoord_div_lt_radius hα1 hαη
  refine ⟨fun u hu ↦ ?_, ?_, fun z _ ↦ ?_⟩
  · have hmem_e : u * (tetInitCoord (Real.sqrt 2) : ℂ) ∈
        Metric.eball (0 : ℂ) (tetInvSeries (Real.sqrt 2)).radius := by
      rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hv1.le]
      have hlt : ‖u‖ * tetInitCoord (Real.sqrt 2) <
          tetInitCoord (Real.sqrt 2) / tetMultiplier (Real.sqrt 2) := by
        have h1 : ‖u‖ * tetInitCoord (Real.sqrt 2) < tetInitCoord (Real.sqrt 2) := by
          simpa using mul_lt_mul_of_pos_right (mem_ball_zero_iff.mp hu) hv1
        have h2 : tetInitCoord (Real.sqrt 2) <
            tetInitCoord (Real.sqrt 2) / tetMultiplier (Real.sqrt 2) :=
          (lt_div_iff₀ hlam_pos).mpr (mul_lt_of_lt_one_right hv1 hlam_lt)
        exact h1.trans h2
      exact ((ENNReal.ofReal_lt_ofReal_iff (div_pos hv1 hlam_pos)).mpr hlt).trans hrad_div
    have hmul : AnalyticAt ℂ (fun x : ℂ ↦ x * (tetInitCoord (Real.sqrt 2) : ℂ)) u :=
      analyticAt_id.mul analyticAt_const
    exact analyticAt_const.sub (AnalyticAt.comp (g := tetInvSum (Real.sqrt 2))
      (f := fun x : ℂ ↦ x * (tetInitCoord (Real.sqrt 2) : ℂ)) (hanS _ hmem_e) hmul)
  · dsimp only [T₂]
    rw [zero_mul, tetInvSum_def, tsum_eq_single 0 (fun n hn ↦ by simp [zero_pow hn]),
      pow_zero, mul_one, tetInvSeriesCoeff_zero]
    simp
  · dsimp only [T₂]
    rw [tet_def, tetFixedPt_sqrt_two, tetMultiplier_sqrt_two, tetInvSum_def]
    norm_cast

private lemma tailChain_succ_real {F : ℕ → ℂ → ℂ} (hF : IsHyperOpTailChain (Real.sqrt 2) F)
    {n : ℕ} (hn : 3 ≤ n) {x : ℝ} (hx : 0 < x) :
    (F n ((x + 1 : ℝ) : ℂ)).re = (F (n - 1) ((F n (x : ℂ)).re : ℂ)).re := by
  have hx_rhp : (x : ℂ) ∈ rightHalfPlane := by rw [mem_rightHalfPlane_iff]; simpa using hx
  have hreal_n := tailChain_real_im hF n (by omega) hx
  have hfn_eq : F n (x : ℂ) = (((F n (x : ℂ)).re : ℝ) : ℂ) := Complex.ext rfl hreal_n
  have hfe := tailChain_fe hF n (by omega) (x : ℂ) hx_rhp
  rw [show ((x + 1 : ℝ) : ℂ) = (x : ℂ) + 1 by push_cast; rfl]
  conv_lhs => rw [← hfe, hfn_eq]

private lemma level2_prefix_nat_eq_tet {f : ℂ → ℂ}
    (hfe : ∀ z ∈ rightHalfPlane,
      Complex.exp (f z * (Real.log (Real.sqrt 2) : ℂ)) = f (z + 1))
    (h1 : f 1 = (Real.sqrt 2 : ℂ)) :
    ∀ k : ℕ, f ((k + 1 : ℕ) : ℂ) = tet (Real.sqrt 2) ((k + 1 : ℕ) : ℂ)
  | 0 => by
    simp only [zero_add, Nat.cast_one]
    exact h1.trans (tet_one sqrt_two_gt_one sqrt_two_lt_etaThreshold).symm
  | k + 1 => by
    have hk_rhp : ((k + 1 : ℕ) : ℂ) ∈ rightHalfPlane := by
      rw [mem_rightHalfPlane_iff, Complex.natCast_re]; positivity
    have ih := level2_prefix_nat_eq_tet hfe h1 k
    rw [Nat.cast_add, Nat.cast_one, ← hfe _ hk_rhp, ih,
      tet_add_one sqrt_two_gt_one sqrt_two_lt_etaThreshold (by simp; linarith)]

/-- **Uniqueness of level 2 on the satisfiable prefix**: any function `f : ℂ → ℂ` satisfying the
level-2 `ALGBND` properties at $\alpha = \sqrt{2}$ (analyticity and self-map on `rightHalfPlane`,
real-valuedness and monotonicity on `(0, ∞)`, nonzero pure-imaginary periodicity, the functional
equation $\exp(f(z) \log \sqrt{2}) = f(z + 1)$, and $f(1) = \sqrt{2}$) agrees identically with
`tet (Real.sqrt 2)` on `rightHalfPlane`. -/
theorem tet_eq_of_level2_prefix {f : ℂ → ℂ}
    (hdiff : DifferentiableOn ℂ f rightHalfPlane)
    (hmaps : MapsTo f rightHalfPlane rightHalfPlane)
    (him : ∀ x : ℝ, 0 < x → (f (x : ℂ)).im = 0)
    (hmono : MonotoneOn (fun x : ℝ ↦ (f (x : ℂ)).re) (Set.Ioi 0))
    (hper : ∃ P : ℝ, P ≠ 0 ∧ ∀ z ∈ rightHalfPlane, f (z + (P : ℂ) * Complex.I) = f z)
    (hfe : ∀ z ∈ rightHalfPlane,
      Complex.exp (f z * (Real.log (Real.sqrt 2) : ℂ)) = f (z + 1))
    (h1 : f 1 = (Real.sqrt 2 : ℂ)) :
    ∀ z ∈ rightHalfPlane, f z = tet (Real.sqrt 2) z := by
  let T₂ : ℂ → ℂ :=
    fun u ↦ (2 : ℂ) - tetInvSum (Real.sqrt 2) (u * (tetInitCoord (Real.sqrt 2) : ℂ))
  obtain ⟨hT₂_an, hT₂0, hT₂_tet⟩ := tet_sqrt_two_series_ball_analytic
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_lt : Real.log 2 < 1 := by
    rw [← Real.log_exp 1]; exact Real.log_lt_log (by norm_num) Real.exp_one_gt_two
  have hu_tend : Tendsto (fun k : ℕ ↦ (((Real.log 2) ^ (k + 1) : ℝ) : ℂ)) atTop (𝓝[≠] (0 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun k ↦
      Complex.ofReal_ne_zero.mpr (pow_pos hlog2_pos _).ne'⟩
    have ht : Tendsto (fun k : ℕ ↦ (Real.log 2) ^ (k + 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hlog2_pos.le hlog2_lt).comp (tendsto_add_atTop_nat 1)
    simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp ht
  have htet_nat_tend : Tendsto (fun k : ℕ ↦ (f ((k + 1 : ℕ) : ℂ)).re) atTop (𝓝 2) := by
    have hcont : ContinuousAt T₂ 0 := (hT₂_an 0 (mem_ball_self zero_lt_one)).continuousAt
    have hlim_c : Tendsto (fun k : ℕ ↦ T₂ (((Real.log 2) ^ (k + 1) : ℝ) : ℂ))
        atTop (𝓝 (2 : ℂ)) := by
      rw [← hT₂0]; exact hcont.tendsto.comp (hu_tend.mono_right nhdsWithin_le_nhds)
    have heq_fn : (fun k : ℕ ↦ (f ((k + 1 : ℕ) : ℂ)).re) =
        fun k : ℕ ↦ (T₂ (((Real.log 2) ^ (k + 1) : ℝ) : ℂ)).re := funext fun k ↦ by
      have hexp : Complex.exp (((k + 1 : ℕ) : ℂ) * (Real.log (Real.log 2) : ℂ)) =
          (((Real.log 2) ^ (k + 1) : ℝ) : ℂ) := by
        rw [Complex.exp_nat_mul, ← Complex.ofReal_exp, Real.exp_log hlog2_pos]; push_cast; rfl
      have hmem :
          Complex.exp (((k + 1 : ℕ) : ℂ) * (Real.log (Real.log 2) : ℂ)) ∈ ball (0 : ℂ) 1 := by
        rw [hexp, mem_ball_zero_iff, Complex.norm_real,
          Real.norm_of_nonneg (pow_nonneg hlog2_pos.le _)]
        exact pow_lt_one₀ hlog2_pos.le hlog2_lt (Nat.succ_ne_zero k)
      rw [level2_prefix_nat_eq_tet hfe h1 k, ← hT₂_tet _ hmem, hexp]
    rw [heq_fn]
    exact Complex.continuous_re.continuousAt.tendsto.comp hlim_c
  have hg_tend : Tendsto (fun x : ℝ ↦ (f (x : ℂ)).re) atTop (𝓝 2) :=
    tendsto_of_monotoneOn_nat_tendsto hmono htet_nat_tend
  have h1ne2 : f 1 ≠ f 2 := by
    have h1' := level2_prefix_nat_eq_tet hfe h1 0
    have h2' := level2_prefix_nat_eq_tet hfe h1 1
    norm_num at h1' h2'
    intro heq
    have hre := congrArg Complex.re heq
    rw [h1', h2'] at hre
    exact ((strictMonoOn_tet_real sqrt_two_gt_one sqrt_two_lt_etaThreshold)
      (show (-1 : ℝ) < 1 by norm_num) (show (-1 : ℝ) < 2 by norm_num) (by norm_num)).ne hre
  have h2log : (2 : ℂ) * (Real.log (Real.sqrt 2) : ℂ) = (Real.log 2 : ℂ) := by
    have hR : (2 : ℝ) * Real.log (Real.sqrt 2) = Real.log 2 := by
      rw [Real.log_sqrt (by norm_num)]; ring
    simpa [Complex.ofReal_mul] using congrArg ((↑) : ℝ → ℂ) hR
  let F₁ : ℂ → ℂ := fun ξ ↦ Complex.exp (ξ * (Real.log (Real.sqrt 2) : ℂ))
  have hf1_deriv : HasDerivAt F₁ ((Real.log 2 : ℂ)) ((2 : ℝ) : ℂ) := by
    have hlin : HasDerivAt (fun ξ : ℂ ↦ ξ * (Real.log (Real.sqrt 2) : ℂ))
        (Real.log (Real.sqrt 2) : ℂ) ((2 : ℝ) : ℂ) := by
      simpa using (hasDerivAt_id ((2 : ℝ) : ℂ)).mul_const _
    refine (hlin.cexp).congr_deriv ?_
    rw [Complex.ofReal_ofNat, h2log, ← Complex.ofReal_exp, Real.exp_log (by norm_num)]
    exact h2log
  have hfix : F₁ 2 = 2 := by
    dsimp only [F₁]
    rw [h2log, ← Complex.ofReal_exp, Real.exp_log (by norm_num)]; norm_num
  rcases hper with ⟨P₂, hP₂, hper₂⟩
  obtain ⟨G₂, hG₂_diff, _, _, _, hG₂_lift, _, _⟩ := period_disk_lift
    hdiff hmaps him ⟨1, by norm_num, 2, by norm_num, h1ne2⟩ hP₂ hper₂ (by norm_num : (0 : ℝ) < 2)
    hg_tend ((by fun_prop : Differentiable ℂ F₁).analyticAt 2) hfix
    (by rw [hf1_deriv.deriv, Complex.ofReal_re]; exact hlog2_pos)
    (by rw [hf1_deriv.deriv, Complex.ofReal_re]; exact hlog2_lt)
    (by rw [hf1_deriv.deriv, Complex.ofReal_im]) hfe
  have hd_eq : (deriv F₁ ((2 : ℝ) : ℂ)).re = Real.log 2 := by
    rw [hf1_deriv.deriv, Complex.ofReal_re]
  have hfreq : ∃ᶠ u in 𝓝[≠] (0 : ℂ), G₂ u = T₂ u := hu_tend.frequently <|
    (Eventually.of_forall fun k : ℕ ↦ by
      have hexp : Complex.exp (((k + 1 : ℕ) : ℂ) * (Real.log (Real.log 2) : ℂ)) =
          (((Real.log 2) ^ (k + 1) : ℝ) : ℂ) := by
        rw [Complex.exp_nat_mul, ← Complex.ofReal_exp, Real.exp_log hlog2_pos]; push_cast; rfl
      have hmem :
          Complex.exp (((k + 1 : ℕ) : ℂ) * (Real.log (Real.log 2) : ℂ)) ∈ ball (0 : ℂ) 1 := by
        rw [hexp, mem_ball_zero_iff, Complex.norm_real,
          Real.norm_of_nonneg (pow_nonneg hlog2_pos.le _)]
        exact pow_lt_one₀ hlog2_pos.le hlog2_lt (Nat.succ_ne_zero k)
      have hlift := hG₂_lift ((k + 1 : ℕ) : ℂ)
        (by rw [mem_rightHalfPlane_iff, Complex.natCast_re]; positivity)
      rw [hd_eq, hexp] at hlift
      rw [hlift, level2_prefix_nat_eq_tet hfe h1 k, ← hT₂_tet _ hmem, hexp]).frequently
  have hEq : EqOn G₂ T₂ (ball (0 : ℂ) 1) :=
    (hG₂_diff.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_frequently_eq
      hT₂_an (convex_ball (0 : ℂ) 1).isPreconnected (mem_ball_self zero_lt_one) hfreq
  intro z hz
  have hu_mem : Complex.exp (z * (Real.log (Real.log 2) : ℂ)) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_exp, Real.exp_lt_one_iff,
      show (z * (Real.log (Real.log 2) : ℂ)).re = z.re * Real.log (Real.log 2) by simp]
    exact mul_neg_of_pos_of_neg (mem_rightHalfPlane_iff.mp hz) (Real.log_neg hlog2_pos hlog2_lt)
  have hlift := hG₂_lift z hz
  rw [hd_eq] at hlift
  rw [← hlift, hEq hu_mem]
  exact hT₂_tet z hu_mem

/-- Non-vacuity witness for `tet_eq_of_level2_prefix`: `tet (Real.sqrt 2)` satisfies every
level-2 prefix hypothesis of `tet_eq_of_level2_prefix`. -/
theorem tet_sqrt_two_level2_prefix_witness :
    DifferentiableOn ℂ (tet (Real.sqrt 2)) rightHalfPlane ∧
      MapsTo (tet (Real.sqrt 2)) rightHalfPlane rightHalfPlane ∧
      (∀ x : ℝ, 0 < x → (tet (Real.sqrt 2) (x : ℂ)).im = 0) ∧
      MonotoneOn (fun x : ℝ ↦ (tet (Real.sqrt 2) (x : ℂ)).re) (Set.Ioi 0) ∧
      (∃ P : ℝ, P ≠ 0 ∧ ∀ z ∈ rightHalfPlane,
        tet (Real.sqrt 2) (z + (P : ℂ) * Complex.I) = tet (Real.sqrt 2) z) ∧
      (∀ z ∈ rightHalfPlane,
        Complex.exp (tet (Real.sqrt 2) z * (Real.log (Real.sqrt 2) : ℂ)) =
          tet (Real.sqrt 2) (z + 1)) ∧
      tet (Real.sqrt 2) 1 = (Real.sqrt 2 : ℂ) := by
  rcases algbnd_prefix_n2_valid sqrt_two_gt_one sqrt_two_lt_etaThreshold with
    ⟨hdiff, hmaps, hreal, hmono, ⟨hP_pos, hper, _⟩, _, hfe, h1⟩
  exact ⟨hdiff, hmaps, fun x hx ↦ (hreal x hx).1, hmono.monotoneOn,
    ⟨_, hP_pos.ne', hper⟩, hfe, h1⟩

private lemma tailChain_two_eq_tet {F : ℕ → ℂ → ℂ} (hF : IsHyperOpTailChain (Real.sqrt 2) F) :
    ∀ z ∈ rightHalfPlane, F 2 z = tet (Real.sqrt 2) z :=
  tet_eq_of_level2_prefix
    (tailChain_diff hF 2 le_rfl) (tailChain_maps hF 2 le_rfl)
    (fun _ hx ↦ tailChain_real_im hF 2 le_rfl hx) (tailChain_mono hF 2 le_rfl)
    (tailChain_per hF 2 le_rfl)
    (fun z hz ↦ by
      have hfe := tailChain_fe hF 2 le_rfl z hz
      have hF1 : F (2 - 1) (F 2 z) =
          Complex.exp (F 2 z * (Real.log (Real.sqrt 2) : ℂ)) := by
        simpa using congrArg (fun f : ℂ → ℂ ↦ f (F 2 z)) (tailChain_F1 hF)
      exact hF1.symm.trans hfe)
    (tailChain_at_one hF 2 le_rfl)

/-! ### 3. Level-3 and level-4 Schwarz obstruction (`ALGBND` refutation at `n = 4`) -/

private lemma f3r_global_properties {F : ℕ → ℂ → ℂ} (hF : IsHyperOpTailChain (Real.sqrt 2) F) :
    let f3r : ℝ → ℝ := fun x ↦ (F 3 (x : ℂ)).re
    f3r 1 = Real.sqrt 2 ∧
      (∀ x : ℝ, 0 < x → f3r (x + 1) = tetReal (f3r x)) ∧
      (∀ k : ℕ, f3r ((k + 1 : ℕ) : ℝ) = tetReal^[k] (Real.sqrt 2)) ∧
      (∀ x : ℝ, 0 < x → f3r x ≤ fixedPtF2) ∧
      Tendsto f3r atTop (𝓝 fixedPtF2) := by
  intro f3r
  have h1 : f3r 1 = Real.sqrt 2 := by
    simp only [f3r]
    rw [Complex.ofReal_one, tailChain_at_one hF 3 (by omega), Complex.ofReal_re]
  have hstep : ∀ x : ℝ, 0 < x → f3r (x + 1) = tetReal (f3r x) := fun x hx ↦ by
    dsimp only [f3r]
    have hfx_pos : 0 < (F 3 (x : ℂ)).re := by linarith [tailChain_real_one_lt hF 3 (by omega) hx]
    have hfx_rhp : (((F 3 (x : ℂ)).re : ℝ) : ℂ) ∈ rightHalfPlane := by
      rw [mem_rightHalfPlane_iff]; simpa using hfx_pos
    rw [tailChain_succ_real hF (by omega) hx, tailChain_two_eq_tet hF _ hfx_rhp,
      tetReal_def]
  have hnat : ∀ k : ℕ, f3r ((k + 1 : ℕ) : ℝ) = tetReal^[k] (Real.sqrt 2) := by
    intro k
    induction k with
    | zero => simpa using h1
    | succ k ih =>
      rw [Nat.cast_add, Nat.cast_one, hstep _ (by positivity), ih, iterate_succ_apply']
  have htet_le :
      ∀ k : ℕ, 0 < tetReal^[k] (Real.sqrt 2) ∧ tetReal^[k] (Real.sqrt 2) ≤ fixedPtF2 := by
    intro k
    induction k with
    | zero => exact ⟨Real.sqrt_pos.mpr zero_lt_two, sqrt2_lt_fixedPtF2.le⟩
    | succ k ih =>
      obtain ⟨hk_pos, hk_le⟩ := ih
      rw [iterate_succ_apply']
      have hpos1 : 0 < tetReal (tetReal^[k] (Real.sqrt 2)) := by
        rw [tetReal_def]
        exact (by norm_num : (0 : ℝ) < 1).trans
          (one_lt_re_tet sqrt_two_gt_one sqrt_two_lt_etaThreshold
            (by rw [mem_rightHalfPlane_iff]; simpa using hk_pos))
      have hmono := (strictMonoOn_tet_real sqrt_two_gt_one sqrt_two_lt_etaThreshold).monotoneOn
        (show (-1 : ℝ) < tetReal^[k] (Real.sqrt 2) by linarith)
        (show (-1 : ℝ) < fixedPtF2 by linarith [fixedPtF2_gt_141]) hk_le
      rw [← tetReal_def, ← tetReal_def, tetReal_fixedPtF2] at hmono
      exact ⟨hpos1, hmono⟩
  have hle_all : ∀ x : ℝ, 0 < x → f3r x ≤ fixedPtF2 := fun x hx ↦ by
    let k : ℕ := Nat.ceil x
    have hxk : x ≤ ((k + 1 : ℕ) : ℝ) := (Nat.le_ceil x).trans (by exact_mod_cast Nat.le_succ k)
    have hmono := (tailChain_mono hF 3 (by omega)) hx
      (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ)) hxk
    change f3r x ≤ f3r ((k + 1 : ℕ) : ℝ) at hmono
    exact hmono.trans (by rw [hnat k]; exact (htet_le k).2)
  have hiter_ofReal : ∀ k : ℕ,
      (tet (Real.sqrt 2))^[k] (Real.sqrt 2 : ℂ) = (tetReal^[k] (Real.sqrt 2) : ℂ) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [iterate_succ_apply', iterate_succ_apply', ih]
      exact Complex.ext (tetReal_def _).symm
        (tet_real_im_eq_zero sqrt_two_gt_one sqrt_two_lt_etaThreshold (by linarith [(htet_le k).1]))
  have hnat_tend : Tendsto (fun k : ℕ ↦ f3r ((k + 1 : ℕ) : ℝ)) atTop (𝓝 fixedPtF2) := by
    have hsqrt_mem : Real.sqrt 2 ∈ Set.Icc (1.41 : ℝ) 2 := by
      have h2_le : (sqrt2Hi : ℝ) / certScale ≤ 2 := by
        rw [div_le_iff₀ certScale_pos]
        exact_mod_cast (by simpa [mul_comm] using scalar_const_checks.2.2.2.2.1 :
          sqrt2Hi ≤ 2 * certScale)
      exact ⟨sqrt2_ge_141, sqrt2_mem_Icc.2.trans h2_le⟩
    have ht := Complex.continuous_re.continuousAt.tendsto.comp (tet_iterate_tendsto_w2 hsqrt_mem)
    exact ht.congr fun k ↦ by
      dsimp only [Function.comp_def]
      rw [hiter_ofReal k, Complex.ofReal_re, hnat k]
  exact ⟨h1, hstep, hnat, hle_all,
    tendsto_of_monotoneOn_nat_tendsto (tailChain_mono hF 3 (by omega)) hnat_tend⟩

private lemma f3r_koenigs_relation {F : ℕ → ℂ → ℂ} (hF : IsHyperOpTailChain (Real.sqrt 2) F) :
    let f3r : ℝ → ℝ := fun x ↦ (F 3 (x : ℂ)).re
    ∀ x : ℝ, 0 < x →
      -psi2 (f3r x) = (-psi2 (Real.sqrt 2)) * (deriv tetReal fixedPtF2) ^ (x - 1) := by
  intro f3r
  obtain ⟨hf3_1, hf3_step, _, _, hf3_tend⟩ := f3r_global_properties hF
  have hf3_diff := tailChain_diff hF 3 (by omega)
  have hf3_maps := tailChain_maps hF 3 (by omega)
  have hf3_real : ∀ x : ℝ, 0 < x → (F 3 (x : ℂ)).im = 0 := fun x hx ↦
    tailChain_real_im hF 3 (by omega) hx
  have hf3_1ne2 : F 3 1 ≠ F 3 2 := fun h ↦ by
    have hre : f3r 1 = f3r 2 := by simpa [f3r] using congrArg Complex.re h
    have h2 : f3r 2 = tetReal (Real.sqrt 2) := by
      have hs := hf3_step 1 zero_lt_one
      rw [show (1 + 1 : ℝ) = 2 by norm_num, hf3_1] at hs
      exact hs
    have h1' : f3r 1 = Real.sqrt 2 := hf3_1
    rw [h1', h2] at hre
    exact sqrt2_lt_fixedPtF2.ne (fixedPtF2_unique sqrt2_ge_141 hre.symm)
  rcases tailChain_per hF 3 (by omega) with ⟨P₃, hP₃, hper₃⟩
  obtain ⟨hlam_pos, hlam_lt⟩ := lam2_pos_and_lt_one
  have hd_eq : deriv (tet (Real.sqrt 2)) (fixedPtF2 : ℂ) =
      ((deriv tetReal fixedPtF2 : ℝ) : ℂ) :=
    deriv_tet_sqrt_two_ofReal (by linarith [fixedPtF2_gt_141])
  have htet_an : AnalyticAt ℂ (tet (Real.sqrt 2)) (fixedPtF2 : ℂ) :=
    analyticOnNhd_tet sqrt_two_gt_one sqrt_two_lt_etaThreshold (fixedPtF2 : ℂ)
      (by simp; linarith [fixedPtF2_gt_141])
  have htet_eq : ∀ z ∈ rightHalfPlane, tet (Real.sqrt 2) (F 3 z) = F 3 (z + 1) := fun z hz ↦ by
    rw [← tailChain_two_eq_tet hF _ (hf3_maps hz), tailChain_fe hF 3 (by omega) z hz]
  obtain ⟨G₃, hG₃_diff, _, hG₃_0, hG₃_conj, hG₃_lift, _, _⟩ := period_disk_lift
    hf3_diff hf3_maps hf3_real ⟨1, by norm_num, 2, by norm_num, hf3_1ne2⟩ hP₃ hper₃
    (by linarith [fixedPtF2_gt_141]) hf3_tend htet_an tet_sqrt_two_fixedPtF2
    (by rw [hd_eq, Complex.ofReal_re]; exact hlam_pos)
    (by rw [hd_eq, Complex.ofReal_re]; exact hlam_lt)
    (by rw [hd_eq, Complex.ofReal_im]) htet_eq
  have hlam_re : (deriv (tet (Real.sqrt 2)) (fixedPtF2 : ℂ)).re = deriv tetReal fixedPtF2 := by
    rw [hd_eq, Complex.ofReal_re]
  have hK := koenigsCoord_comp_disk_lift_eq htet_an tet_sqrt_two_fixedPtF2
    (by rw [hlam_re]; exact hlam_pos) (by rw [hlam_re]; exact hlam_lt)
    (by rw [hd_eq, Complex.ofReal_im]) hG₃_diff hG₃_0 (by simpa [hlam_re] using hG₃_conj)
  have hlam_ball : ((deriv tetReal fixedPtF2 : ℝ) : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hlam_pos.le]; exact hlam_lt
  have hG₃_lam : G₃ ((deriv tetReal fixedPtF2 : ℝ) : ℂ) = (Real.sqrt 2 : ℂ) := by
    have hexp : Complex.exp ((1 : ℂ) * (Real.log (deriv tetReal fixedPtF2) : ℂ)) =
        ((deriv tetReal fixedPtF2 : ℝ) : ℂ) := by
      rw [one_mul, ← Complex.ofReal_exp, Real.exp_log hlam_pos]
    have hlift := hG₃_lift 1 (by rw [mem_rightHalfPlane_iff]; simp)
    rw [hlam_re, hexp] at hlift
    exact hlift.trans (tailChain_at_one hF 3 (by omega))
  have hsqrt_mem : Real.sqrt 2 ∈ Set.Icc (1.41 : ℝ) 2 :=
    ⟨sqrt2_ge_141, sqrt2_lt_fixedPtF2.le.trans fixedPtF2_lt_two.le⟩
  have hderivG : deriv G₃ 0 * ((deriv tetReal fixedPtF2 : ℝ) : ℂ) =
      (psi2 (Real.sqrt 2) : ℂ) := by
    rw [← hK _ hlam_ball, hG₃_lam, koenigsCoord_tet_ofReal_eq hsqrt_mem]
  intro x hx
  have hpow_lt : (deriv tetReal fixedPtF2) ^ x < 1 :=
    Real.rpow_lt_one hlam_pos.le hlam_lt hx
  have hpow_pos : 0 < (deriv tetReal fixedPtF2) ^ x := Real.rpow_pos_of_pos hlam_pos x
  have hx_ball : (((deriv tetReal fixedPtF2) ^ x : ℝ) : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hpow_pos.le]; exact hpow_lt
  have hexp_x : Complex.exp ((x : ℂ) * (Real.log (deriv tetReal fixedPtF2) : ℂ)) =
      (((deriv tetReal fixedPtF2) ^ x : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_exp, Real.rpow_def_of_pos hlam_pos, mul_comm]
  have hGx : G₃ (((deriv tetReal fixedPtF2) ^ x : ℝ) : ℂ) = (f3r x : ℂ) := by
    have hlift := hG₃_lift (x : ℂ) (by rw [mem_rightHalfPlane_iff]; simpa using hx)
    rw [hlam_re, hexp_x] at hlift
    exact hlift.trans (Complex.ext rfl (hf3_real x hx))
  have hKx := congrArg Complex.re (hK (((deriv tetReal fixedPtF2) ^ x : ℝ) : ℂ) hx_ball)
  rw [hGx, ← psi2_def (f3r x)] at hKx
  have hd_val : deriv G₃ 0 = ((psi2 (Real.sqrt 2) / deriv tetReal fixedPtF2 : ℝ) : ℂ) := by
    have hlam_c : ((deriv tetReal fixedPtF2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hlam_pos.ne'
    push_cast
    exact eq_div_of_mul_eq hlam_c hderivG
  rw [hd_val, ← Complex.ofReal_mul, Complex.ofReal_re] at hKx
  have hpow_split : (deriv tetReal fixedPtF2) ^ x =
      deriv tetReal fixedPtF2 * (deriv tetReal fixedPtF2) ^ (x - 1) := by
    conv_lhs => rw [show x = 1 + (x - 1) by ring]
    rw [Real.rpow_add hlam_pos, Real.rpow_one]
  have hpsi_eq : psi2 (f3r x) = psi2 (Real.sqrt 2) * (deriv tetReal fixedPtF2) ^ (x - 1) := by
    rw [hKx, hpow_split]
    field_simp [hlam_pos.ne']
  linarith

private lemma f3r_fixedPt_and_lam3 {F : ℕ → ℂ → ℂ} (hF : IsHyperOpTailChain (Real.sqrt 2) F) :
    let f3r : ℝ → ℝ := fun x ↦ (F 3 (x : ℂ)).re
    ∃ w₃ : ℝ,
      w₃ ∈ Set.Ioo ((w3Lo : ℝ) / certScale) ((w3Hi : ℝ) / certScale) ∧
      f3r w₃ = w₃ ∧
      F 3 (w₃ : ℂ) = (w₃ : ℂ) ∧
      0 < (deriv (F 3) (w₃ : ℂ)).re ∧
      (deriv (F 3) (w₃ : ℂ)).re ≤
        (((w2Hi : ℝ) - (w3Lo : ℝ)) / certScale) * ((u2Hi : ℝ) / certScale) ∧
      (deriv (F 3) (w₃ : ℂ)).im = 0 := by
  intro f3r
  obtain ⟨hf3_1, _, _, hf3_le, _⟩ := f3r_global_properties hF
  have hf3_diff := tailChain_diff hF 3 (by omega)
  have hf3_real : ∀ x : ℝ, 0 < x → (F 3 (x : ℂ)).im = 0 := fun x hx ↦
    tailChain_real_im hF 3 (by omega) hx
  have hcont : ContinuousOn (fun t : ℝ ↦ f3r t - t) (Set.Icc (1.41 : ℝ) fixedPtF2) := fun t ht ↦
    (((hasDerivAt_re_of_differentiableOn hf3_diff (by linarith [ht.1])).continuousAt).sub
      continuousAt_id).continuousWithinAt
  have hlo : 0 < f3r 1.41 - 1.41 := by
    have hmono := (tailChain_mono hF 3 (by omega))
      (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1.41) (by norm_num)
    have hge : Real.sqrt 2 ≤ f3r 1.41 := hf3_1 ▸ hmono
    linarith [sqrt2_gt_141]
  have hhi : f3r fixedPtF2 - fixedPtF2 ≤ 0 := by
    linarith [hf3_le fixedPtF2 (by linarith [fixedPtF2_gt_141])]
  obtain ⟨w₃, hw₃_mem, hw₃_eq⟩ :=
    intermediate_value_Icc' fixedPtF2_gt_141.le hcont ⟨hhi, by linarith [hlo]⟩
  have hf3_w₃ : f3r w₃ = w₃ := by dsimp only at hw₃_eq; linarith
  have hw₃_pos : 0 < w₃ := by linarith [hw₃_mem.1]
  have hkoenigs := f3r_koenigs_relation hF
  have hphi_w₃ : phi3 w₃ = 0 := by
    rw [phi3_def, ← hf3_w₃, hkoenigs w₃ hw₃_pos, hf3_w₃, sub_self]
  have hw₃_Ioo := fixedPtF3_mem_Ioo_of_phi3_eq hw₃_mem.1 hw₃_mem.2 hphi_w₃
  have hF3_w₃ : F 3 (w₃ : ℂ) = (w₃ : ℂ) :=
    Complex.ext (by simpa [f3r] using hf3_w₃) (hf3_real w₃ hw₃_pos)
  have hd_F3 : deriv (F 3) (w₃ : ℂ) = ((deriv f3r w₃ : ℝ) : ℂ) :=
    real_deriv_eq_of_differentiableOn hf3_diff hf3_real hw₃_pos
  have hlam2 := lam2_pos_and_lt_one
  have hw₃_Icc2 : w₃ ∈ Set.Icc (1.41 : ℝ) 2 := ⟨hw₃_mem.1, hw₃_mem.2.trans fixedPtF2_lt_two.le⟩
  have hd_psi := (differentiableAt_psi2 hw₃_Icc2).hasDerivAt
  have hd_f3 := hasDerivAt_re_of_differentiableOn hf3_diff hw₃_pos
  have hd_lhs : HasDerivAt (fun t : ℝ ↦ -psi2 (f3r t)) (-deriv psi2 w₃ * deriv f3r w₃) w₃ := by
    convert (hd_psi.comp_of_eq w₃ hd_f3 hf3_w₃.symm).neg using 1
    · rfl
    · ring
  have hd_rpow : HasDerivAt (fun t : ℝ ↦ (deriv tetReal fixedPtF2) ^ (t - 1))
      ((deriv tetReal fixedPtF2) ^ (w₃ - 1) * Real.log (deriv tetReal fixedPtF2)) w₃ := by
    simpa using (hasDerivAt_const w₃ (deriv tetReal fixedPtF2)).rpow
      ((hasDerivAt_id w₃).sub_const 1) hlam2.1
  have hd_rhs : HasDerivAt
      (fun t : ℝ ↦ (-psi2 (Real.sqrt 2)) * (deriv tetReal fixedPtF2) ^ (t - 1))
      ((-psi2 (Real.sqrt 2)) * ((deriv tetReal fixedPtF2) ^ (w₃ - 1) *
        Real.log (deriv tetReal fixedPtF2))) w₃ := hd_rpow.const_mul _
  have hev_eq : (fun t : ℝ ↦ -psi2 (f3r t)) =ᶠ[𝓝 w₃]
      fun t : ℝ ↦ (-psi2 (Real.sqrt 2)) * (deriv tetReal fixedPtF2) ^ (t - 1) := by
    filter_upwards [isOpen_Ioi.mem_nhds hw₃_pos] with t ht
    exact hkoenigs t ht
  have hd_eq_val := (hd_lhs.congr_of_eventuallyEq hev_eq.symm).unique hd_rhs
  have hd_mul_eq : deriv psi2 w₃ * deriv f3r w₃ =
      (-psi2 w₃) * (-Real.log (deriv tetReal fixedPtF2)) := by
    have hpsi_w₃ : -psi2 w₃ = (-psi2 (Real.sqrt 2)) * (deriv tetReal fixedPtF2) ^ (w₃ - 1) := by
      linarith [phi3_def w₃ ▸ hphi_w₃]
    rw [hpsi_w₃]
    linear_combination -hd_eq_val
  have ho := w3_y0_z0_order
  have hw₃_lt_w2 : w₃ < fixedPtF2 := hw₃_Ioo.2.trans ho.2.2.1
  have hd_psi_ge : 1 ≤ deriv psi2 w₃ := deriv_psi2_ge_one ⟨hw₃_mem.1, hw₃_lt_w2.le⟩
  have hneg_psi_pos : 0 < -psi2 w₃ := negPsi2_pos hw₃_mem.1 hw₃_lt_w2
  have hnl_pos : 0 < -Real.log (deriv tetReal fixedPtF2) :=
    neg_pos.mpr (Real.log_neg hlam2.1 hlam2.2)
  have hlam3_pos : 0 < deriv f3r w₃ := by
    have hprod_pos : 0 < deriv psi2 w₃ * deriv f3r w₃ := by
      rw [hd_mul_eq]; exact mul_pos hneg_psi_pos hnl_pos
    exact pos_of_mul_pos_right hprod_pos (by linarith)
  have hlam3_le : deriv f3r w₃ ≤
      (((w2Hi : ℝ) - (w3Lo : ℝ)) / certScale) * ((u2Hi : ℝ) / certScale) := by
    have h1 := negPsi2_le_mul_deriv ⟨hw₃_mem.1, hw₃_lt_w2.le⟩
    have h2 : deriv psi2 w₃ * deriv f3r w₃ ≤
        deriv psi2 w₃ * ((fixedPtF2 - w₃) * (-Real.log (deriv tetReal fixedPtF2))) := by
      rw [hd_mul_eq]
      calc (-psi2 w₃) * (-Real.log (deriv tetReal fixedPtF2))
          ≤ ((fixedPtF2 - w₃) * deriv psi2 w₃) * (-Real.log (deriv tetReal fixedPtF2)) :=
            mul_le_mul_of_nonneg_right h1 hnl_pos.le
        _ = deriv psi2 w₃ * ((fixedPtF2 - w₃) * (-Real.log (deriv tetReal fixedPtF2))) := by ring
    have h3 : deriv f3r w₃ ≤ (fixedPtF2 - w₃) * (-Real.log (deriv tetReal fixedPtF2)) :=
      le_of_mul_le_mul_left h2 (by linarith)
    have hdw : fixedPtF2 - w₃ ≤ ((w2Hi : ℝ) - (w3Lo : ℝ)) / certScale := by
      rw [sub_div]; linarith [fixedPtF2_mem_Icc.2, hw₃_Ioo.1]
    exact h3.trans (mul_le_mul hdw negLogLam2_mem_Icc.2 hnl_pos.le (by linarith [hw₃_lt_w2]))
  exact ⟨w₃, hw₃_Ioo, hf3_w₃, hF3_w₃, by rw [hd_F3, Complex.ofReal_re]; exact hlam3_pos,
    by rw [hd_F3, Complex.ofReal_re]; exact hlam3_le, by rw [hd_F3, Complex.ofReal_im]⟩

private lemma f4r_tendsto_and_nonconst {F : ℕ → ℂ → ℂ} (hF : IsHyperOpTailChain (Real.sqrt 2) F)
    {w₃ : ℝ} (hw₃_Ioo : w₃ ∈ Set.Ioo ((w3Lo : ℝ) / certScale) ((w3Hi : ℝ) / certScale))
    (hf3_w₃ : (F 3 (w₃ : ℂ)).re = w₃) :
    let f4r : ℝ → ℝ := fun x ↦ (F 4 (x : ℂ)).re
    Tendsto f4r atTop (𝓝 w₃) ∧ F 4 1 ≠ F 4 2 := by
  intro f4r
  let f3r : ℝ → ℝ := fun x ↦ (F 3 (x : ℂ)).re
  have ho := w3_y0_z0_order
  have hw₃_mem : w₃ ∈ Set.Icc (1.41 : ℝ) fixedPtF2 :=
    ⟨(ho.1.trans hw₃_Ioo.1).le, (hw₃_Ioo.2.trans ho.2.2.1).le⟩
  have hf3_1 : f3r 1 = Real.sqrt 2 := (f3r_global_properties hF).1
  have hf4_1 : f4r 1 = Real.sqrt 2 := by
    simp only [f4r]
    rw [Complex.ofReal_one, tailChain_at_one hF 4 (by omega), Complex.ofReal_re]
  have hf4_step : ∀ x : ℝ, 0 < x → f4r (x + 1) = f3r (f4r x) := fun x hx ↦
    tailChain_succ_real hF (by omega) hx
  have hf4_nat : ∀ k : ℕ, f4r ((k + 1 : ℕ) : ℝ) = f3r^[k] (Real.sqrt 2) := by
    intro k
    induction k with
    | zero => simpa using hf4_1
    | succ k ih =>
      rw [Nat.cast_add, Nat.cast_one, hf4_step _ (by positivity), ih, iterate_succ_apply']
  have hseq_bounds : ∀ k : ℕ,
      1.41 ≤ f3r^[k] (Real.sqrt 2) ∧ f3r^[k] (Real.sqrt 2) ≤ w₃ ∧
        f3r^[k] (Real.sqrt 2) ≤ f3r^[k + 1] (Real.sqrt 2) := by
    intro k
    induction k with
    | zero =>
      refine ⟨sqrt2_ge_141, (sqrt2_lt_w3Lo.trans hw₃_Ioo.1).le, ?_⟩
      have h0 : f3r 1 ≤ f3r (Real.sqrt 2) := (tailChain_mono hF 3 (by omega))
        (by norm_num : (0 : ℝ) < 1) (Real.sqrt_pos.mpr zero_lt_two) (by linarith [sqrt2_ge_141])
      rw [hf3_1] at h0; simpa using h0
    | succ k ih =>
      obtain ⟨hk1, hk2, hk3⟩ := ih
      have hk_pos : 0 < f3r^[k] (Real.sqrt 2) := by linarith
      have hk1_pos : 0 < f3r^[k + 1] (Real.sqrt 2) := by linarith
      have hw₃_pos : 0 < w₃ := by linarith [hw₃_mem.1]
      have h_lo : Real.sqrt 2 ≤ f3r^[k + 1] (Real.sqrt 2) := by
        conv_lhs => rw [← hf3_1]
        conv_rhs => rw [iterate_succ_apply']
        exact (tailChain_mono hF 3 (by omega)) (by norm_num : (0 : ℝ) < 1) hk_pos
          (by linarith [sqrt2_ge_141])
      have h_hi : f3r^[k + 1] (Real.sqrt 2) ≤ w₃ := by
        conv_lhs => rw [iterate_succ_apply']
        conv_rhs => rw [← hf3_w₃]
        exact (tailChain_mono hF 3 (by omega)) hk_pos hw₃_pos hk2
      have h_mono : f3r^[k + 1] (Real.sqrt 2) ≤ f3r^[k + 2] (Real.sqrt 2) := by
        rw [iterate_succ_apply', iterate_succ_apply']
        exact (tailChain_mono hF 3 (by omega)) hk_pos hk1_pos hk3
      exact ⟨sqrt2_ge_141.trans h_lo, h_hi, h_mono⟩
  have hmono_seq : Monotone (fun k : ℕ ↦ f3r^[k] (Real.sqrt 2)) :=
    monotone_nat_of_le_succ fun k ↦ (hseq_bounds k).2.2
  have hbdd_seq : BddAbove (Set.range (fun k : ℕ ↦ f3r^[k] (Real.sqrt 2))) :=
    ⟨w₃, by rintro _ ⟨k, rfl⟩; exact (hseq_bounds k).2.1⟩
  have htend_sup := tendsto_atTop_ciSup hmono_seq hbdd_seq
  set L : ℝ := ⨆ k : ℕ, f3r^[k] (Real.sqrt 2)
  have hL_ge : 1.41 ≤ L := by
    calc (1.41 : ℝ) ≤ f3r^[0] (Real.sqrt 2) := (hseq_bounds 0).1
      _ ≤ L := le_ciSup hbdd_seq 0
  have hL_le : L ≤ w₃ := ciSup_le fun k ↦ (hseq_bounds k).2.1
  have hL_pos : 0 < L := by linarith
  have hf3_cont : ContinuousAt f3r L :=
    (hasDerivAt_re_of_differentiableOn (tailChain_diff hF 3 (by omega)) hL_pos).continuousAt
  have ht_comp : Tendsto (fun k : ℕ ↦ f3r (f3r^[k] (Real.sqrt 2))) atTop (𝓝 (f3r L)) :=
    hf3_cont.tendsto.comp htend_sup
  have ht_shift : Tendsto (fun k : ℕ ↦ f3r (f3r^[k] (Real.sqrt 2))) atTop (𝓝 L) :=
    ((tendsto_add_atTop_iff_nat 1).mpr htend_sup).congr fun k ↦ by rw [iterate_succ_apply']
  have hfix_L : f3r L = L := tendsto_nhds_unique ht_comp ht_shift
  have hL_mem : L ∈ Set.Icc (1.41 : ℝ) fixedPtF2 := ⟨hL_ge, hL_le.trans hw₃_mem.2⟩
  have hphi_L : phi3 L = 0 := by
    rw [phi3_def, ← hfix_L, f3r_koenigs_relation hF L hL_pos, hfix_L, sub_self]
  have hphi_w₃ : phi3 w₃ = 0 := by
    rw [phi3_def, ← hf3_w₃, f3r_koenigs_relation hF w₃ (by linarith [hw₃_mem.1]), hf3_w₃, sub_self]
  have hL_eq : L = w₃ := phi3_strictAntiOn.injOn hL_mem hw₃_mem (hphi_L.trans hphi_w₃.symm)
  have hf4_nat_tend : Tendsto (fun k : ℕ ↦ f4r ((k + 1 : ℕ) : ℝ)) atTop (𝓝 w₃) := by
    have ht : Tendsto (fun k : ℕ ↦ f3r^[k] (Real.sqrt 2)) atTop (𝓝 w₃) := by
      simpa [hL_eq] using htend_sup
    exact ht.congr fun k ↦ (hf4_nat k).symm
  refine ⟨tendsto_of_monotoneOn_nat_tendsto (tailChain_mono hF 4 (by omega)) hf4_nat_tend,
    fun heq ↦ ?_⟩
  have hre := congrArg Complex.re heq
  change f4r 1 = f4r 2 at hre
  have hf4_2 : f4r 2 = f3r (Real.sqrt 2) := by
    have hs := hf4_step 1 zero_lt_one
    rw [show (1 + 1 : ℝ) = 2 by norm_num, hf4_1] at hs
    exact hs
  rw [hf4_1, hf4_2] at hre
  have hk_sqrt : -psi2 (Real.sqrt 2) =
      (-psi2 (Real.sqrt 2)) * (deriv tetReal fixedPtF2) ^ (Real.sqrt 2 - 1) := by
    have hk := f3r_koenigs_relation hF (Real.sqrt 2) (Real.sqrt_pos.mpr zero_lt_two)
    dsimp only [f3r] at hre
    dsimp only at hk
    rwa [← hre] at hk
  have hphi_s : phi3 (Real.sqrt 2) = 0 := by rw [phi3_def]; linarith [hk_sqrt]
  have hs_mem := fixedPtF3_mem_Ioo_of_phi3_eq sqrt2_ge_141 sqrt2_lt_fixedPtF2.le hphi_s
  linarith [hs_mem.1, sqrt2_lt_w3Lo]

/-- **Main Section 5 Refutation (`ALGBND` tail chain)**: no function sequence
`F : ℕ → ℂ → ℂ` satisfies `IsHyperOpTailChain (Real.sqrt 2) F` (obstruction at level 4
hexation via Koenigs-lift Schwarz lemma). -/
theorem algbnd_tailChain_refuted :
    ¬ ∃ F : ℕ → ℂ → ℂ, IsHyperOpTailChain (Real.sqrt 2) F := by
  rintro ⟨F, hF⟩
  let f3r : ℝ → ℝ := fun x ↦ (F 3 (x : ℂ)).re
  obtain ⟨w₃, hw₃_Ioo, hf3_w₃, hF3_w₃, hlam3_pos, hlam3_ub, hlam3_im⟩ := f3r_fixedPt_and_lam3 hF
  have hlam3_lt1 : (deriv (F 3) (w₃ : ℂ)).re < 1 := hlam3_ub.trans_lt lam3_bound_lt_one
  have ho := w3_y0_z0_order
  have hw₃_pos : 0 < w₃ := by linarith [ho.1.trans hw₃_Ioo.1]
  have hw₃_rhp : (w₃ : ℂ) ∈ rightHalfPlane := by rw [mem_rightHalfPlane_iff]; simpa using hw₃_pos
  obtain ⟨hf4_tend, hf4_nonconst⟩ := f4r_tendsto_and_nonconst hF hw₃_Ioo hf3_w₃
  rcases tailChain_per hF 4 (by omega) with ⟨P₄, hP₄, hper₄⟩
  have hf3_an : AnalyticAt ℂ (F 3) (w₃ : ℂ) :=
    ((tailChain_diff hF 3 (by omega)).analyticOnNhd isOpen_rightHalfPlane) (w₃ : ℂ) hw₃_rhp
  obtain ⟨G₄, hG₄_diff, hG₄_maps, hG₄_0, hG₄_conj, hG₄_lift, hG₄_real, _⟩ := period_disk_lift
    (tailChain_diff hF 4 (by omega)) (tailChain_maps hF 4 (by omega))
    (fun x hx ↦ tailChain_real_im hF 4 (by omega) hx)
    ⟨1, by norm_num, 2, by norm_num, hf4_nonconst⟩ hP₄ hper₄ hw₃_pos hf4_tend hf3_an hF3_w₃
    hlam3_pos hlam3_lt1 hlam3_im (tailChain_fe hF 4 (by omega))
  let lam3 : ℝ := (deriv (F 3) (w₃ : ℂ)).re
  let g4r : ℝ → ℝ := fun t ↦ (G₄ (t : ℂ)).re
  have hg4_mem : ∀ {t : ℝ}, t ∈ Set.Ioo (-1 : ℝ) 1 →
      (t : ℂ) ∈ ball (0 : ℂ) 1 ∧ 0 < g4r t ∧ G₄ (t : ℂ) = (g4r t : ℂ) := fun {t} ht ↦ by
    have htb : (t : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt]; exact ht
    exact ⟨htb, mem_rightHalfPlane_iff.mp (hG₄_maps htb), Complex.ext rfl (hG₄_real t ht)⟩
  have hlam3_sq_mem : lam3 ^ 2 ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by nlinarith, by nlinarith⟩
  have hneg_lam3_sq_mem : -lam3 ^ 2 ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by nlinarith, by nlinarith⟩
  have hneg_lam3_mem : -lam3 ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  let y₀ : ℝ := g4r (lam3 ^ 2)
  let z₀' : ℝ := g4r (-lam3 ^ 2)
  have hy₀_pos : 0 < y₀ := (hg4_mem hlam3_sq_mem).2.1
  have hz₀'_pos : 0 < z₀' := (hg4_mem hneg_lam3_sq_mem).2.1
  have hy₀_eq : y₀ = f3r (Real.sqrt 2) := by
    have hexp : Complex.exp ((2 : ℂ) * (Real.log lam3 : ℂ)) = ((lam3 ^ 2 : ℝ) : ℂ) := by
      rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.exp_nat_mul, ← Complex.ofReal_exp,
        Real.exp_log hlam3_pos]; push_cast; rfl
    have hlift := hG₄_lift 2 (by rw [mem_rightHalfPlane_iff]; simp)
    change G₄ (Complex.exp ((2 : ℂ) * (Real.log lam3 : ℂ))) = F 4 2 at hlift
    rw [hexp] at hlift
    have h42 : F 4 2 = F 3 (Real.sqrt 2 : ℂ) := by
      have hs := tailChain_fe hF 4 (by omega) 1 (by rw [mem_rightHalfPlane_iff]; simp)
      rw [show (1 + 1 : ℂ) = 2 by norm_num, tailChain_at_one hF 4 (by omega)] at hs
      exact hs.symm
    exact congrArg Complex.re (hlift.trans h42)
  have hy₀_lt : y₀ < (y0Hi : ℝ) / certScale := by
    rw [hy₀_eq]
    exact y0_lt_of_psi2_eq
      ((f3r_global_properties hF).2.2.2.1 (Real.sqrt 2) (Real.sqrt_pos.mpr zero_lt_two))
      (f3r_koenigs_relation hF (Real.sqrt 2) (Real.sqrt_pos.mpr zero_lt_two))
  have hg4_step : ∀ {t : ℝ}, t ∈ Set.Ioo (-1 : ℝ) 1 → g4r (lam3 * t) = f3r (g4r t) :=
    fun {t} ht ↦ by
      obtain ⟨htb, _, ht_real⟩ := hg4_mem ht
      have hconj := hG₄_conj (t : ℂ) htb
      change G₄ ((lam3 : ℂ) * (t : ℂ)) = F 3 (G₄ (t : ℂ)) at hconj
      rw [← Complex.ofReal_mul, ht_real] at hconj
      exact congrArg Complex.re hconj
  have hg4_neg_lam3_le : g4r (-lam3) ≤ fixedPtF2 := by
    have hle_on : ∀ t ∈ Set.Ioo (0 : ℝ) 1, g4r (-(lam3 * t)) ≤ fixedPtF2 := fun t ht ↦ by
      have hnt_mem : -t ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
      have hpos_nt : 0 < g4r (-t) := (hg4_mem hnt_mem).2.1
      have hstep := hg4_step hnt_mem
      rw [mul_neg] at hstep
      rw [hstep]
      exact (f3r_global_properties hF).2.2.2.1 _ hpos_nt
    have hcont_at : ContinuousAt (fun t : ℝ ↦ g4r (-(lam3 * t))) 1 := by
      have h1 : (-((lam3 : ℝ) : ℂ)) ∈ ball (0 : ℂ) 1 := by
        rw [← Complex.ofReal_neg]; exact (hg4_mem hneg_lam3_mem).1
      have hG_c : ContinuousAt G₄ (-((lam3 : ℝ) : ℂ)) :=
        (hG₄_diff.differentiableAt (isOpen_ball.mem_nhds h1)).continuousAt
      have hm_c : ContinuousAt (fun t : ℝ ↦ ((-(lam3 * t) : ℝ) : ℂ)) 1 := by fun_prop
      exact Complex.continuous_re.continuousAt.comp (hG_c.comp_of_eq hm_c (by simp))
    have htend : Tendsto (fun t : ℝ ↦ g4r (-(lam3 * t))) (𝓝[<] (1 : ℝ)) (𝓝 (g4r (-lam3))) := by
      have h := hcont_at.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))
      simpa using h
    have hev : ∀ᶠ t : ℝ in 𝓝[<] (1 : ℝ), g4r (-(lam3 * t)) ≤ fixedPtF2 :=
      eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one) hle_on
    exact le_of_tendsto htend hev
  have hz₀'_lt : z₀' < (z0Hi : ℝ) / certScale := by
    have hpos_neg_lam3 : 0 < g4r (-lam3) := (hg4_mem hneg_lam3_mem).2.1
    have hstep := hg4_step hneg_lam3_mem
    rw [show lam3 * (-lam3) = -lam3 ^ 2 by ring] at hstep
    have hmono := (tailChain_mono hF 3 (by omega)) hpos_neg_lam3
      (by linarith [fixedPtF2_gt_141] : (0 : ℝ) < fixedPtF2) hg4_neg_lam3_le
    have hz₀'_le : z₀' ≤ f3r fixedPtF2 := by
      calc z₀' = f3r (g4r (-lam3)) := hstep
        _ ≤ f3r fixedPtF2 := hmono
    have hfp_pos : (0 : ℝ) < fixedPtF2 := by linarith [fixedPtF2_gt_141]
    have hz0_lt : f3r fixedPtF2 < (z0Hi : ℝ) / certScale :=
      z0_lt_of_psi2_eq ((f3r_global_properties hF).2.2.2.1 fixedPtF2 hfp_pos)
        (f3r_koenigs_relation hF fixedPtF2 hfp_pos)
    linarith
  let h : ℂ → ℂ := fun u ↦ (G₄ u - (w₃ : ℂ)) / (G₄ u + (w₃ : ℂ))
  have hh_diff : DifferentiableOn ℂ h (ball (0 : ℂ) 1) := fun u hu ↦ by
    have hne : G₄ u + (w₃ : ℂ) ≠ 0 := fun h0 ↦ by
      have hre := congrArg Complex.re h0
      rw [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at hre
      linarith [mem_rightHalfPlane_iff.mp (hG₄_maps hu)]
    exact ((hG₄_diff u hu).sub (differentiableWithinAt_const (w₃ : ℂ))).div
      ((hG₄_diff u hu).add (differentiableWithinAt_const (w₃ : ℂ))) hne
  have hh_maps : MapsTo h (ball (0 : ℂ) 1) (closedBall (0 : ℂ) 1) := fun u hu ↦ by
    rw [mem_closedBall_zero_iff]
    exact (norm_centeredCayley_lt_one hw₃_pos (hG₄_maps hu)).le
  have hh0 : h 0 = 0 := by simp [h, hG₄_0]
  have hu_ball : ((lam3 ^ 2 : ℝ) : ℂ) ∈ ball (0 : ℂ) 1 := (hg4_mem hlam3_sq_mem).1
  have hsch := norm_add_neg_le_two_mul_sq_of_mapsTo_ball hh_diff hh_maps hh0 hu_ball
  have hnorm_u : ‖((lam3 ^ 2 : ℝ) : ℂ)‖ = lam3 ^ 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
  have heq_sum : h ((lam3 ^ 2 : ℝ) : ℂ) + h (-((lam3 ^ 2 : ℝ) : ℂ)) =
      ((-(2 * (w₃ ^ 2 - y₀ * z₀') / ((y₀ + w₃) * (z₀' + w₃))) : ℝ) : ℂ) := by
    have hGu : G₄ ((lam3 ^ 2 : ℝ) : ℂ) = (y₀ : ℂ) := (hg4_mem hlam3_sq_mem).2.2
    have hGnu : G₄ (-((lam3 ^ 2 : ℝ) : ℂ)) = (z₀' : ℂ) := by
      rw [← Complex.ofReal_neg]; exact (hg4_mem hneg_lam3_sq_mem).2.2
    have hyw : y₀ + w₃ ≠ 0 := by linarith
    have hzw : z₀' + w₃ ≠ 0 := by linarith
    dsimp only [h]
    rw [hGu, hGnu]
    push_cast
    have hyw_c : (y₀ : ℂ) + (w₃ : ℂ) ≠ 0 := by
      rw [← Complex.ofReal_add]; exact Complex.ofReal_ne_zero.mpr hyw
    have hzw_c : (z₀' : ℂ) + (w₃ : ℂ) ≠ 0 := by
      rw [← Complex.ofReal_add]; exact Complex.ofReal_ne_zero.mpr hzw
    field_simp [hyw_c, hzw_c]
    ring
  rw [heq_sum, hnorm_u, Complex.norm_real, Real.norm_eq_abs, abs_neg] at hsch
  have hw3Lo_pos : 0 < (w3Lo : ℝ) / certScale :=
    div_pos (by exact_mod_cast scalar_const_checks.2.1) certScale_pos
  have hnum_gt : 2 * (((w3Lo : ℝ) / certScale) ^ 2 -
      ((y0Hi : ℝ) / certScale) * ((z0Hi : ℝ) / certScale)) <
      2 * (w₃ ^ 2 - y₀ * z₀') := by
    have hsq : ((w3Lo : ℝ) / certScale) ^ 2 < w₃ ^ 2 := by nlinarith [hw₃_Ioo.1, hw3Lo_pos]
    have hprod : y₀ * z₀' < ((y0Hi : ℝ) / certScale) * ((z0Hi : ℝ) / certScale) :=
      mul_lt_mul hy₀_lt hz₀'_lt.le hz₀'_pos (by positivity)
    linarith
  have hden_pos : 0 < (y₀ + w₃) * (z₀' + w₃) := mul_pos (by linarith) (by linarith)
  have hden_lt : (y₀ + w₃) * (z₀' + w₃) <
      ((y0Hi : ℝ) / certScale + (w3Hi : ℝ) / certScale) *
      ((z0Hi : ℝ) / certScale + (w3Hi : ℝ) / certScale) :=
    mul_lt_mul (by linarith [hy₀_lt, hw₃_Ioo.2]) (by linarith [hz₀'_lt, hw₃_Ioo.2])
      (by linarith) (by positivity)
  have hnum_nn : 0 ≤ 2 * (w₃ ^ 2 - y₀ * z₀') := by
    have h1 : ((y0Hi : ℝ) / certScale) * ((z0Hi : ℝ) / certScale) ≤
        ((w3Lo : ℝ) / certScale) ^ 2 := by
      have hnat : 2 * y0Hi * z0Hi ≤ 2 * w3Lo ^ 2 := scalar_const_checks.2.2.2.2.2.2.2.2
      have hD : (0 : ℝ) < certScale := certScale_pos
      rw [div_mul_div_comm, div_pow, ← pow_two (certScale : ℝ),
        div_le_div_iff_of_pos_right (pow_pos hD 2)]
      have hR : ((2 * y0Hi * z0Hi : ℕ) : ℝ) ≤ ((2 * w3Lo ^ 2 : ℕ) : ℝ) := by exact_mod_cast hnat
      push_cast at hR; linarith
    linarith [hnum_gt]
  have hsch_clean : 2 * (w₃ ^ 2 - y₀ * z₀') ≤
      2 * ((((w2Hi : ℝ) - (w3Lo : ℝ)) / certScale * ((u2Hi : ℝ) / certScale)) ^ 4) *
        ((y₀ + w₃) * (z₀' + w₃)) := by
    have h1 := (le_abs_self
      (2 * (w₃ ^ 2 - y₀ * z₀') / ((y₀ + w₃) * (z₀' + w₃)))).trans hsch
    have h2 : (2 * (w₃ ^ 2 - y₀ * z₀')) / ((y₀ + w₃) * (z₀' + w₃)) ≤
        2 * ((((w2Hi : ℝ) - (w3Lo : ℝ)) / certScale * ((u2Hi : ℝ) / certScale)) ^ 4) := by
      calc (2 * (w₃ ^ 2 - y₀ * z₀')) / ((y₀ + w₃) * (z₀' + w₃))
          ≤ 2 * (lam3 ^ 2) ^ 2 := h1
        _ = 2 * lam3 ^ 4 := by ring
        _ ≤ 2 * ((((w2Hi : ℝ) - (w3Lo : ℝ)) / certScale * ((u2Hi : ℝ) / certScale)) ^ 4) := by
            gcongr
    exact (div_le_iff₀ hden_pos).mp h2
  have hmul_rhs : 2 * ((((w2Hi : ℝ) - (w3Lo : ℝ)) / certScale * ((u2Hi : ℝ) / certScale)) ^ 4) *
        ((y₀ + w₃) * (z₀' + w₃)) ≤
      2 * ((((w2Hi : ℝ) - (w3Lo : ℝ)) / certScale * ((u2Hi : ℝ) / certScale)) ^ 4) *
        ((y0Hi : ℝ) / certScale + (w3Hi : ℝ) / certScale) *
        ((z0Hi : ℝ) / certScale + (w3Hi : ℝ) / certScale) := by
    rw [mul_assoc (2 * _)]
    exact mul_le_mul_of_nonneg_left hden_lt.le (by positivity)
  linarith [cert_schwarz_ineq]

/-- **Literal `ALGBND` refutation for base $\alpha = \sqrt{2}$**: no sequence `F : ℕ → ℂ → ℂ`
satisfies `IsHyperOpChain (Real.sqrt 2) F` (even omitting `n = 0, 1`, by
`algbnd_tailChain_refuted`). -/
theorem algbnd_chain_refuted :
    ¬ ∃ F : ℕ → ℂ → ℂ, IsHyperOpChain (Real.sqrt 2) F :=
  fun ⟨F, hF⟩ ↦ algbnd_tailChain_refuted ⟨F, hF.toTailChain⟩

end Papers.arxiv_2106_03935

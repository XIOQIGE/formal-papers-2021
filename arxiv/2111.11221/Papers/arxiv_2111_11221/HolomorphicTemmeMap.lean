module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Swaine Chen, Nico Temme, "A distribution
   function from population genetics statistics using Stirling numbers of the first kind:
   Asymptotics, inversion and numerical evaluation", arXiv:2111.11221,
   https://arxiv.org/abs/2111.11221, DOI: https://doi.org/10.1090/mcom/3711. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2111_11221.BetaContour
public import Papers.arxiv_2111_11221.SaddlePoint
public import Mathlib.Analysis.Calculus.DSlope

import TauCeti.Analysis.Analytic.Inverse
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Incomplete-Beta Remainder and Holomorphic Temme Change of Variables

This module formalizes Theorem 3.2 (``) and constructs the canonical holomorphic
extension `temmeZComplex` of Temme's saddle-point change of variables $t \mapsto z(t)$ to an open
complex neighborhood `temmeDomain` of $[0, \infty)$ (including $t = 0$ and $t = t_0$) for Swaine L.
Chen and Nico M. Temme (`arXiv:2111.11221v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2111_11221.remainderR` /
  `stirlingSumS_succ_and_T_succ_eq_incompleteBeta_add_remainderR`: Theorem 3.2 splitting
  $S'_{n+1,m+1}(\theta)$ and $T'_{n+1,m+1}(\theta)$ into $I_x(m, n - m + 1)$ and
  $R'_{n+1,m+1}(\theta)$.
* `Papers.arxiv_2111_11221.complexChi` / `temmeDomain` / `temmeZComplex` /
  `analyticOnNhd_temmeZComplex`: holomorphic extension of $t \mapsto z(t)$ across $[0, \infty)$,
  the polynomial-exponential identity `temmeZComplex_phase_eq`, and nonvanishing of $z'(0)$.

## Source correspondence

* `SumAsy02-Rev.tex`, ``, ``,
  ``, `` (`arXiv:2111.11221v1`).

## Formalization Notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2111_11221

open Filter Polynomial Topology

/-! ### Theorem 3.2: Incomplete-beta decomposition and remainder `R'_{n+1,m+1}(θ)` -/

/-- The asymptotic remainder `R'_{n+1,m+1}(θ) = S'_{n+1,m+1}(θ) - I_x(m, n - m + 1)` with
`x = τ / (1 + τ)` and `τ = tauParam n m θ` (``). -/
def remainderR (n m : ℕ) (θ : ℝ) : ℝ :=
  stirlingSumS (n + 1) (m + 1) θ -
    TauCeti.regularizedIncompleteBeta m ((n : ℝ) - m + 1)
      (tauParam n m θ / (1 + tauParam n m θ))

theorem remainderR_def (n m : ℕ) (θ : ℝ) :
    remainderR n m θ =
      stirlingSumS (n + 1) (m + 1) θ -
        TauCeti.regularizedIncompleteBeta m ((n : ℝ) - m + 1)
          (tauParam n m θ / (1 + tauParam n m θ)) := by rfl

/-- Theorem 3.2 (``, ``): representations of
`S'_{n+1,m+1}(θ)` and `T'_{n+1,m+1}(θ)` in terms of `I_x(m, n - m + 1)`,
`I_{1-x}(n - m + 1, m)`, and `remainderR n m θ`, with `x = τ / (1 + τ)` and
`1 - x = 1 / (1 + τ)`. -/
theorem stirlingSumS_succ_and_T_succ_eq_incompleteBeta_add_remainderR {n m : ℕ} (hm : 1 ≤ m)
    (hmn : m < n) {θ : ℝ} (hθ : 0 < θ) :
    let τ := tauParam n m θ
    let x := τ / (1 + τ)
    (0 < x ∧ x < 1) ∧
      1 - x = 1 / (1 + τ) ∧
      stirlingSumS (n + 1) (m + 1) θ =
        TauCeti.regularizedIncompleteBeta m ((n : ℝ) - m + 1) x + remainderR n m θ ∧
      stirlingSumT (n + 1) (m + 1) θ =
        TauCeti.regularizedIncompleteBeta ((n : ℝ) - m + 1) m (1 - x) - remainderR n m θ := by
  intro τ x
  have hτ : 0 < τ := (tauParam_spec hm hmn hθ).1
  have h1τ : 0 < 1 + τ := by linarith
  have hx0 : 0 < x := div_pos hτ h1τ
  have hx1 : x < 1 := (div_lt_one h1τ).mpr (by linarith)
  have h1x : 1 - x = 1 / (1 + τ) := by
    dsimp only [x]; field_simp; ring
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hq_pos : (0 : ℝ) < (n : ℝ) - m + 1 := by
    have : (m : ℝ) < n := Nat.cast_lt.mpr hmn
    linarith
  refine ⟨⟨hx0, hx1⟩, h1x, by rw [remainderR_def]; ring, ?_⟩
  rw [stirlingSumT_eq_one_sub (n + 1) (m + 1) hθ, remainderR_def,
    TauCeti.regularizedIncompleteBeta_symm hm_pos hq_pos x, h1x]
  dsimp only [x, τ]
  ring

/-! ### Complex phase functions and local holomorphic charts of `z(t)` on `[0, ∞)` -/

/-- Complex comparison phase `χ(t) = n log(t + 1) - m log t` (``). -/
def complexChi (n m : ℕ) (t : ℂ) : ℂ :=
  (n : ℂ) * Complex.log (t + 1) - (m : ℂ) * Complex.log t

theorem complexChi_def (n m : ℕ) (t : ℂ) :
    complexChi n m t = (n : ℂ) * Complex.log (t + 1) - (m : ℂ) * Complex.log t := by rfl

private lemma ofReal_mem_slitPlane {x : ℝ} (hx : 0 < x) : (x : ℂ) ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa using hx))

private lemma complexPhi_ofReal (n m : ℕ) {z : ℝ} (hz : 0 < z) :
    complexPhi n m (z : ℂ) = (phi n m z : ℂ) := by
  rw [complexPhi_def, phi_eq_sum_log n m hz, Complex.ofReal_sub, Complex.ofReal_sum,
    Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_log hz.le]
  refine congrArg (· - (m : ℂ) * Complex.log (z : ℂ)) (Finset.sum_congr rfl fun k _ ↦ ?_)
  have hk : 0 ≤ z + 1 + (k : ℝ) := by positivity
  have hcast : ((z + 1 + (k : ℝ) : ℝ) : ℂ) = (z : ℂ) + 1 + (k : ℂ) := by push_cast; rfl
  rw [← hcast, Complex.ofReal_log hk]

private lemma complexChi_ofReal (n m : ℕ) {t : ℝ} (ht : 0 < t) :
    complexChi n m (t : ℂ) = (chi n m t : ℂ) := by
  have hcast : ((t + 1 : ℝ) : ℂ) = (t : ℂ) + 1 := by push_cast; rfl
  rw [complexChi_def, chi_def, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_mul,
    Complex.ofReal_natCast, Complex.ofReal_natCast, Complex.ofReal_log ht.le, ← hcast,
    Complex.ofReal_log (by linarith : 0 ≤ t + 1)]

private lemma analyticAt_complexPhi {n m : ℕ} {z : ℂ} (hz : 0 < z.re) :
    AnalyticAt ℂ (complexPhi n m) z := by
  have hfn : complexPhi n m = fun w ↦
      (∑ k ∈ Finset.range n, Complex.log (w + 1 + (k : ℂ))) - (m : ℂ) * Complex.log w :=
    funext fun w ↦ complexPhi_def n m w
  rw [hfn]
  refine (Finset.analyticAt_fun_sum _ fun k _ ↦ ?_).sub
    (analyticAt_const.mul (analyticAt_id.clog (Complex.mem_slitPlane_iff.mpr (Or.inl hz))))
  refine ((analyticAt_id.add analyticAt_const).add analyticAt_const).clog ?_
  refine Complex.mem_slitPlane_iff.mpr (Or.inl ?_)
  change 0 < (z + 1 + (k : ℂ)).re
  simp only [Complex.add_re, Complex.one_re, Complex.natCast_re]
  positivity

private lemma analyticAt_complexChi {n m : ℕ} {t : ℂ} (ht : 0 < t.re) :
    AnalyticAt ℂ (complexChi n m) t := by
  have hfn : complexChi n m = fun w ↦ (n : ℂ) * Complex.log (w + 1) - (m : ℂ) * Complex.log w :=
    funext fun w ↦ complexChi_def n m w
  rw [hfn]
  refine (analyticAt_const.mul ((analyticAt_id.add analyticAt_const).clog ?_)).sub
    (analyticAt_const.mul (analyticAt_id.clog (Complex.mem_slitPlane_iff.mpr (Or.inl ht))))
  refine Complex.mem_slitPlane_iff.mpr (Or.inl ?_)
  change 0 < (t + 1).re
  simp only [Complex.one_re, Complex.add_re]
  linarith

private lemma deriv_complexPhi_ofReal (n m : ℕ) {z : ℝ} (hz : 0 < z) :
    deriv (complexPhi n m) (z : ℂ) = Complex.ofReal (deriv (phi n m) z) := by
  have hd_c : DifferentiableAt ℂ (complexPhi n m) (z : ℂ) :=
    (@analyticAt_complexPhi n m (z : ℂ) (by simpa using hz)).differentiableAt
  have hcomp : HasDerivAt (fun x : ℝ ↦ complexPhi n m (x : ℂ))
      (deriv (complexPhi n m) (z : ℂ)) z :=
    hd_c.hasDerivAt.comp_ofReal
  have hreal : HasDerivAt (fun x : ℝ ↦ ((phi n m x : ℝ) : ℂ))
      (Complex.ofReal (deriv (phi n m) z)) z :=
    HasDerivAt.ofReal_comp (deriv_phi_eq_sum n m hz ▸ hasDerivAt_phi n m hz)
  refine (hcomp.congr_of_eventuallyEq ?_).unique hreal
  filter_upwards [Ioi_mem_nhds hz] with x hx
  exact (complexPhi_ofReal n m hx).symm

private lemma tendsto_temmeZOfT_nhdsGE_zero {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    Tendsto (temmeZOfT n m) (𝓝[≥] (0 : ℝ)) (𝓝 0) := by
  have h0 : temmeZOfT n m 0 = 0 := temmeZOfT_zero n m
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  set δ := min (ε / 2) (saddlePointZ0 n m / 2)
  have hδ : 0 < δ := lt_min (half_pos hε) (half_pos (saddlePointZ0_pos hm hmn))
  set r := temmeTOfZ n m δ
  have hr : 0 < r := temmeTOfZ_pos hm hmn hδ
  refine ⟨r, hr, fun {t} ht_nonneg hdist ↦ ?_⟩
  rw [Real.dist_eq, sub_zero] at hdist ⊢
  rcases eq_or_lt_of_le (show 0 ≤ t from ht_nonneg) with rfl | ht_pos
  · simpa [h0] using hε
  · have ht_lt : t < r := by linarith [(abs_lt.mp hdist).2]
    have hz_pos := temmeZOfT_pos hm hmn ht_pos
    have hz_lt : temmeZOfT n m t < δ := by
      simpa [r, temmeZOfT_temmeTOfZ hm hmn hδ] using
        strictMonoOn_temmeZOfT hm hmn ht_pos hr ht_lt
    rw [abs_of_pos hz_pos]
    exact hz_lt.trans ((min_le_left _ _).trans_lt (half_lt_self hε))

private lemma exists_localChart_zero {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    ∃ r > 0, ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (Metric.ball (0 : ℂ) r) ∧
      ∀ t : ℝ, 0 ≤ t → (t : ℂ) ∈ Metric.ball (0 : ℂ) r →
        g (t : ℂ) = (temmeZOfT n m t : ℂ) := by
  let z₀ := saddlePointZ0 n m
  let t₀ := saddlePointT0 n m
  let P : ℂ → ℂ := fun z ↦ Complex.exp
    (-(((∑ k ∈ Finset.range n, Complex.log (z + 1 + (k : ℂ))) - (phi n m z₀ : ℂ)) / (m : ℂ)))
  let Q : ℂ → ℂ := fun t ↦ Complex.exp
    (-(((n : ℂ) * Complex.log (t + 1) - (chi n m t₀ : ℂ)) / (m : ℂ)))
  let F : ℂ × ℂ → ℂ := fun p ↦ p.2 * P p.2 - p.1 * Q p.1
  have hP_an : AnalyticAt ℂ P 0 := by
    refine AnalyticAt.cexp (((Finset.analyticAt_fun_sum _ fun k _ ↦ ?_).sub
      analyticAt_const).div analyticAt_const (Nat.cast_ne_zero.mpr (by omega))).neg
    refine ((analyticAt_id.add analyticAt_const).add analyticAt_const).clog ?_
    refine Complex.mem_slitPlane_iff.mpr (Or.inl ?_)
    change 0 < ((0 : ℂ) + (1 : ℂ) + (k : ℂ)).re
    simp only [Complex.add_re, Complex.one_re, Complex.natCast_re, zero_add]
    positivity
  have hQ_an : AnalyticAt ℂ Q 0 := by
    refine AnalyticAt.cexp
      (((analyticAt_const.mul ((analyticAt_id.add analyticAt_const).clog ?_)).sub
        analyticAt_const).div analyticAt_const (Nat.cast_ne_zero.mpr (by omega))).neg
    refine Complex.mem_slitPlane_iff.mpr (Or.inl ?_)
    change 0 < ((0 : ℂ) + (1 : ℂ)).re
    simp only [Complex.one_re, Complex.add_re, Complex.zero_re]
    norm_num
  have hP_snd : AnalyticAt ℂ (fun p : ℂ × ℂ ↦ P p.2) ((0 : ℂ), (0 : ℂ)) :=
    AnalyticAt.fun_comp (g := P) (f := Prod.snd) (x := ((0 : ℂ), (0 : ℂ))) hP_an analyticAt_snd
  have hQ_fst : AnalyticAt ℂ (fun p : ℂ × ℂ ↦ Q p.1) ((0 : ℂ), (0 : ℂ)) :=
    AnalyticAt.fun_comp (g := Q) (f := Prod.fst) (x := ((0 : ℂ), (0 : ℂ))) hQ_an analyticAt_fst
  have hF_an : AnalyticAt ℂ F ((0 : ℂ), (0 : ℂ)) :=
    (analyticAt_snd.mul hP_snd).sub (analyticAt_fst.mul hQ_fst)
  have hF0 : F ((0 : ℂ), (0 : ℂ)) = 0 := by simp [F]
  have hdF : deriv (fun z : ℂ ↦ F ((0 : ℂ), z)) 0 ≠ 0 := by
    have hd : HasDerivAt (fun z : ℂ ↦ z * P z - (0 : ℂ) * Q 0)
        (1 * P 0 + 0 * deriv P 0) 0 :=
      ((hasDerivAt_id 0).mul hP_an.differentiableAt.hasDerivAt).sub_const ((0 : ℂ) * Q 0)
    have hd_eq : deriv (fun z : ℂ ↦ F ((0 : ℂ), z)) 0 = P 0 := by
      simpa [F] using hd.deriv
    rw [hd_eq]
    exact Complex.exp_ne_zero _
  obtain ⟨g, hg_an, -, -, hiff⟩ := hF_an.exists_analyticAt_eventually_eq_zero_iff hF0 hdF
  have hcont_curve : Tendsto (fun t : ℝ ↦ ((t : ℂ), (temmeZOfT n m t : ℂ)))
      (𝓝[≥] (0 : ℝ)) (𝓝 ((0 : ℂ), (0 : ℂ))) :=
    ((Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds).prodMk_nhds
      ((Complex.continuous_ofReal.tendsto 0).comp (tendsto_temmeZOfT_nhdsGE_zero hm hmn))
  have hev_real : ∀ᶠ t : ℝ in 𝓝[≥] (0 : ℝ), g (t : ℂ) = (temmeZOfT n m t : ℂ) := by
    filter_upwards [hcont_curve.eventually hiff, self_mem_nhdsWithin] with t hiff_t ht
    refine hiff_t.mp ?_
    rcases eq_or_lt_of_le (show 0 ≤ t from ht) with rfl | ht_pos
    · rw [temmeZOfT_zero]; simp [F]
    · set z := temmeZOfT n m t
      have hz_pos : 0 < z := temmeZOfT_pos hm hmn ht_pos
      have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hPz : (z : ℂ) * P (z : ℂ) =
          Complex.exp (-((phi n m z - phi n m z₀ : ℝ) : ℂ) / (m : ℂ)) := by
        have hzl : Complex.exp (Complex.log (z : ℂ)) = (z : ℂ) :=
          Complex.exp_log (Complex.ofReal_ne_zero.mpr hz_pos.ne')
        have hsum : (∑ k ∈ Finset.range n, Complex.log ((z : ℂ) + 1 + (k : ℂ))) =
            ((∑ k ∈ Finset.range n, Real.log (z + 1 + (k : ℝ)) : ℝ) : ℂ) := by
          rw [Complex.ofReal_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hk : 0 ≤ z + 1 + (k : ℝ) := by positivity
          have hcast : ((z + 1 + (k : ℝ) : ℝ) : ℂ) = (z : ℂ) + 1 + (k : ℂ) := by push_cast; rfl
          rw [← hcast, Complex.ofReal_log hk]
        have heq_p : (z : ℂ) * P (z : ℂ) =
            Complex.exp (Complex.log (z : ℂ) +
              -(((∑ k ∈ Finset.range n, Complex.log ((z : ℂ) + 1 + (k : ℂ))) -
                (phi n m z₀ : ℂ)) / (m : ℂ))) := by
          dsimp only [P]
          rw [Complex.exp_add, hzl]
        rw [heq_p, hsum, phi_eq_sum_log n m hz_pos, ← Complex.ofReal_log hz_pos.le]
        congr 1; push_cast; field_simp; ring
      have hQt : (t : ℂ) * Q (t : ℂ) =
          Complex.exp (-((chi n m t - chi n m t₀ : ℝ) : ℂ) / (m : ℂ)) := by
        have htl : Complex.exp (Complex.log (t : ℂ)) = (t : ℂ) :=
          Complex.exp_log (Complex.ofReal_ne_zero.mpr ht_pos.ne')
        have hlog1 : Complex.log ((t : ℂ) + 1) = (Real.log (t + 1) : ℂ) := by
          have ht1 : 0 ≤ t + 1 := by linarith
          have hcast : ((t + 1 : ℝ) : ℂ) = (t : ℂ) + 1 := by push_cast; rfl
          rw [← hcast, Complex.ofReal_log ht1]
        have heq_q : (t : ℂ) * Q (t : ℂ) =
            Complex.exp (Complex.log (t : ℂ) +
              -(((n : ℂ) * Complex.log ((t : ℂ) + 1) - (chi n m t₀ : ℂ)) / (m : ℂ))) := by
          dsimp only [Q]
          rw [Complex.exp_add, htl]
        rw [heq_q, hlog1, chi_def n m t, chi_def n m t₀, ← Complex.ofReal_log ht_pos.le]
        congr 1; push_cast; field_simp; ring
      dsimp only [F]
      rw [hPz, hQt, phi_temmeZOfT_sub_eq hm hmn ht_pos, sub_self]
  obtain ⟨r₁, hr₁_pos, hr₁_an⟩ := Metric.mem_nhds_iff.mp hg_an.eventually_analyticAt
  obtain ⟨r₂, hr₂_pos, hr₂_eq⟩ := Metric.mem_nhdsWithin_iff.mp hev_real
  refine ⟨min r₁ r₂, lt_min hr₁_pos hr₂_pos, g, fun w hw ↦
    hr₁_an (Metric.ball_subset_ball (min_le_left _ _) hw), fun t ht hball ↦ ?_⟩
  refine hr₂_eq ⟨?_, ht⟩
  rw [Metric.mem_ball, Complex.dist_eq, sub_zero, Complex.norm_real, Real.norm_eq_abs] at hball
  rw [Metric.mem_ball, Real.dist_eq, sub_zero]
  exact hball.trans_le (min_le_right _ _)

private lemma exists_localChart_pos_ne {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) {x : ℝ} (hx : 0 < x)
    (hne : x ≠ saddlePointT0 n m) :
    ∃ r > 0, ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (Metric.ball (x : ℂ) r) ∧
      ∀ t : ℝ, 0 ≤ t → (t : ℂ) ∈ Metric.ball (x : ℂ) r →
        g (t : ℂ) = (temmeZOfT n m t : ℂ) := by
  let z₀ := saddlePointZ0 n m
  let t₀ := saddlePointT0 n m
  let zx := temmeZOfT n m x
  have hzx : 0 < zx := temmeZOfT_pos hm hmn hx
  have hzx_ne : zx ≠ z₀ := fun h ↦ hne <| by
    have := congrArg (temmeTOfZ n m) h
    rwa [temmeTOfZ_temmeZOfT hm hmn hx, temmeTOfZ_saddlePointZ0 hm hmn] at this
  let F : ℂ × ℂ → ℂ := fun p ↦
    (complexPhi n m p.2 - (phi n m z₀ : ℂ)) - (complexChi n m p.1 - (chi n m t₀ : ℂ))
  have hzx_re : 0 < (zx : ℂ).re := by simpa using hzx
  have hx_re : 0 < (x : ℂ).re := by simpa using hx
  have hphi_snd : AnalyticAt ℂ (fun p : ℂ × ℂ ↦ complexPhi n m p.2) ((x : ℂ), (zx : ℂ)) :=
    AnalyticAt.fun_comp (g := complexPhi n m) (f := Prod.snd) (x := ((x : ℂ), (zx : ℂ)))
      (analyticAt_complexPhi hzx_re) analyticAt_snd
  have hchi_fst : AnalyticAt ℂ (fun p : ℂ × ℂ ↦ complexChi n m p.1) ((x : ℂ), (zx : ℂ)) :=
    AnalyticAt.fun_comp (g := complexChi n m) (f := Prod.fst) (x := ((x : ℂ), (zx : ℂ)))
      (analyticAt_complexChi hx_re) analyticAt_fst
  have hF_an : AnalyticAt ℂ F ((x : ℂ), (zx : ℂ)) :=
    (hphi_snd.sub analyticAt_const).sub (hchi_fst.sub analyticAt_const)
  have hFu : F ((x : ℂ), (zx : ℂ)) = 0 := by
    dsimp only [F]
    rw [complexPhi_ofReal n m hzx, complexChi_ofReal n m hx]
    exact_mod_cast sub_eq_zero.mpr (phi_temmeZOfT_sub_eq hm hmn hx)
  have hdF : deriv (fun z ↦ F ((x : ℂ), z)) (zx : ℂ) ≠ 0 := by
    have hd : deriv (fun z ↦ F ((x : ℂ), z)) (zx : ℂ) = deriv (complexPhi n m) (zx : ℂ) := by
      dsimp only [F]
      have h1 := (@analyticAt_complexPhi n m (zx : ℂ) hzx_re).differentiableAt.hasDerivAt
      exact ((h1.sub_const _).sub_const _).deriv
    rw [hd, deriv_complexPhi_ofReal n m hzx]
    exact Complex.ofReal_ne_zero.mpr (hzx_ne.lt_or_gt.elim
      (fun h ↦ (deriv_phi_neg_of_lt hm hmn hzx h).ne)
      fun h ↦ (deriv_phi_pos_of_gt hm hmn h).ne')
  obtain ⟨g, hg_an, -, -, hiff⟩ := hF_an.exists_analyticAt_eventually_eq_zero_iff hFu hdF
  have hcont_z : ContinuousAt (temmeZOfT n m) x :=
    (continuousOn_temmeZOfT hm hmn).continuousAt (Ioi_mem_nhds hx)
  have hcont_curve : ContinuousAt (fun t : ℝ ↦ ((t : ℂ), (temmeZOfT n m t : ℂ))) x :=
    (Complex.continuous_ofReal.continuousAt).prodMk
      (Complex.continuous_ofReal.continuousAt.comp hcont_z)
  have hev_real : ∀ᶠ t : ℝ in 𝓝 x, g (t : ℂ) = (temmeZOfT n m t : ℂ) := by
    filter_upwards [hcont_curve.eventually hiff, Ioi_mem_nhds hx] with t hiff_t ht
    refine hiff_t.mp ?_
    dsimp only [F]
    rw [complexPhi_ofReal n m (temmeZOfT_pos hm hmn ht), complexChi_ofReal n m ht]
    exact_mod_cast sub_eq_zero.mpr (phi_temmeZOfT_sub_eq hm hmn ht)
  obtain ⟨r₁, hr₁_pos, hr₁_an⟩ := Metric.mem_nhds_iff.mp hg_an.eventually_analyticAt
  obtain ⟨r₂, hr₂_pos, hr₂_eq⟩ := Metric.mem_nhds_iff.mp hev_real
  refine ⟨min r₁ r₂, lt_min hr₁_pos hr₂_pos, g, fun w hw ↦
    hr₁_an (Metric.ball_subset_ball (min_le_left _ _) hw), fun t _ hball ↦ ?_⟩
  refine hr₂_eq ?_
  rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs] at hball
  rw [Metric.mem_ball, Real.dist_eq]
  exact hball.trans_le (min_le_right _ _)

private lemma iterate_two_dslope_same_of_deriv_zero {f : ℂ → ℂ} {c : ℂ} (hf : AnalyticAt ℂ f c)
    (hf0 : f c = 0) (hd0 : deriv f c = 0) :
    dslope (dslope f c) c c = deriv (deriv f) c / 2 ∧
      ∀ z : ℂ, (z - c) ^ 2 * dslope (dslope f c) c z = f z := by
  have hpow : ∀ z : ℂ, (z - c) ^ 2 * dslope (dslope f c) c z = f z := fun z ↦ by
    simpa [Function.iterate_succ, Function.iterate_zero, smul_eq_mul] using
      pow_sub_smul_iterate_dslope_of_zero (f := f) (a := c) 2
        (fun k hk ↦ by
          interval_cases k
          · simpa using hf0
          · simpa [dslope_same] using hd0) z
  refine ⟨?_, hpow⟩
  set g2 : ℂ → ℂ := dslope (dslope f c) c
  have hd_an : AnalyticAt ℂ g2 c := (hf.dslope c).dslope c
  have hd1 : ∀ z : ℂ, dslope f c z = (z - c) * g2 z := fun z ↦ by
    simpa [g2, smul_eq_mul] using
      (sub_smul_dslope_of_zero (f := dslope f c) (a := c) (by simp [dslope_same, hd0]) z).symm
  have hdf : ∀ᶠ z in 𝓝 c, deriv f z = 2 * (z - c) * g2 z + (z - c) ^ 2 * deriv g2 z := by
    filter_upwards [hf.eventually_analyticAt, hd_an.eventually_analyticAt] with z _ hdz
    have hmul : HasDerivAt (fun w ↦ (w - c) ^ 2 * g2 w)
        ((2 * (z - c) ^ 1 * 1) * g2 z + (z - c) ^ 2 * deriv g2 z) z :=
      (((hasDerivAt_id z).sub_const c).pow 2).mul hdz.differentiableAt.hasDerivAt
    have hder := (hmul.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ (hpow z).symm)).deriv
    simpa [pow_one, mul_one, mul_assoc] using hder
  have hdg2 : HasDerivAt (fun w ↦ 2 * (w - c) * g2 w + (w - c) ^ 2 * deriv g2 w)
      (2 * 1 * g2 c + 2 * (c - c) * deriv g2 c +
        (2 * (c - c) ^ 1 * 1 * deriv g2 c + (c - c) ^ 2 * deriv (deriv g2) c)) c := by
    have h1 : HasDerivAt (fun w ↦ 2 * (w - c)) (2 * 1) c :=
      (((hasDerivAt_id c).sub_const c).const_mul 2)
    have h2 : HasDerivAt (fun w ↦ (w - c) ^ 2) (2 * (c - c) ^ 1 * 1) c :=
      ((hasDerivAt_id c).sub_const c).pow 2
    exact (h1.mul hd_an.differentiableAt.hasDerivAt).add
      (h2.mul hd_an.deriv.differentiableAt.hasDerivAt)
  have hd2 := (hdg2.congr_of_eventuallyEq hdf).deriv
  simp only [sub_self, mul_zero, zero_mul, zero_pow (by norm_num : 2 ≠ 0), add_zero,
    mul_one] at hd2
  change g2 c = deriv (deriv f) c / 2
  rw [hd2]; ring

private lemma exists_localChart_saddle {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    ∃ r > 0, ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (Metric.ball (saddlePointT0 n m : ℂ) r) ∧
      ∀ t : ℝ, 0 ≤ t → (t : ℂ) ∈ Metric.ball (saddlePointT0 n m : ℂ) r →
        g (t : ℂ) = (temmeZOfT n m t : ℂ) := by
  let z₀ := saddlePointZ0 n m
  let t₀ := saddlePointT0 n m
  have hz₀ : 0 < z₀ := saddlePointZ0_pos hm hmn
  have ht₀ : 0 < t₀ := saddlePointT0_pos hm hmn
  let φc : ℂ → ℂ := fun z ↦ complexPhi n m z - (phi n m z₀ : ℂ)
  let χc : ℂ → ℂ := fun t ↦ complexChi n m t - (chi n m t₀ : ℂ)
  let Φ₂ : ℂ → ℂ := dslope (dslope φc (z₀ : ℂ)) (z₀ : ℂ)
  let Χ₂ : ℂ → ℂ := dslope (dslope χc (t₀ : ℂ)) (t₀ : ℂ)
  have hφc_on : AnalyticOnNhd ℂ φc {z : ℂ | 0 < z.re} :=
    fun z hz ↦ (analyticAt_complexPhi hz).sub analyticAt_const
  have hχc_on : AnalyticOnNhd ℂ χc {t : ℂ | 0 < t.re} :=
    fun t ht ↦ (analyticAt_complexChi ht).sub analyticAt_const
  have hΦ₂_on : AnalyticOnNhd ℂ Φ₂ {z : ℂ | 0 < z.re} := (hφc_on.dslope _).dslope _
  have hΧ₂_on : AnalyticOnNhd ℂ Χ₂ {t : ℂ | 0 < t.re} := (hχc_on.dslope _).dslope _
  have hφc0 : φc (z₀ : ℂ) = 0 := by
    dsimp only [φc]; rw [complexPhi_ofReal n m hz₀, sub_self]
  have hdφc0 : deriv φc (z₀ : ℂ) = 0 := by
    have hd : deriv φc (z₀ : ℂ) = deriv (complexPhi n m) (z₀ : ℂ) :=
      ((analyticAt_complexPhi (by simpa using hz₀)).differentiableAt.hasDerivAt.sub_const _).deriv
    rw [hd, deriv_complexPhi_ofReal n m hz₀, deriv_phi_saddlePointZ0 hm hmn, Complex.ofReal_zero]
  have hχc0 : χc (t₀ : ℂ) = 0 := by
    dsimp only [χc]; rw [complexChi_ofReal n m ht₀, sub_self]
  have hdχc0 : deriv χc (t₀ : ℂ) = 0 := by
    have hcomp : HasDerivAt (fun x : ℝ ↦ χc (x : ℂ)) (deriv χc (t₀ : ℂ)) t₀ :=
      (hχc_on (t₀ : ℂ) (by simpa using ht₀)).differentiableAt.hasDerivAt.comp_ofReal
    have hreal : HasDerivAt (fun x : ℝ ↦ ((chi n m x - chi n m t₀ : ℝ) : ℂ))
        ((deriv (chi n m) t₀ : ℝ) : ℂ) t₀ :=
      ((deriv_chi_eq hmn ht₀ ▸ hasDerivAt_chi hmn ht₀).sub_const _).ofReal_comp
    have heq := (hcomp.congr_of_eventuallyEq (by
      filter_upwards [Ioi_mem_nhds ht₀] with x hx
      dsimp only [χc]; rw [complexChi_ofReal n m hx]; push_cast; rfl)).unique hreal
    rw [heq, deriv_chi_saddlePointT0 hm hmn, Complex.ofReal_zero]
  obtain ⟨hΦ₂_val_c, hΦ₂_mul⟩ :=
    iterate_two_dslope_same_of_deriv_zero (hφc_on (z₀ : ℂ) (by simpa using hz₀)) hφc0 hdφc0
  obtain ⟨hΧ₂_val_c, hΧ₂_mul⟩ :=
    iterate_two_dslope_same_of_deriv_zero (hχc_on (t₀ : ℂ) (by simpa using ht₀)) hχc0 hdχc0
  have hΦ₂_z₀ : Φ₂ (z₀ : ℂ) = ((iteratedDeriv 2 (phi n m) z₀ / 2 : ℝ) : ℂ) := by
    dsimp only [Φ₂]; rw [hΦ₂_val_c]
    have hcomp : HasDerivAt (fun x : ℝ ↦ deriv φc (x : ℂ)) (deriv (deriv φc) (z₀ : ℂ)) z₀ :=
      ((hφc_on (z₀ : ℂ) (by simpa using hz₀)).deriv).differentiableAt.hasDerivAt.comp_ofReal
    have hreal : HasDerivAt (fun x : ℝ ↦ ((deriv (phi n m) x : ℝ) : ℂ))
        ((iteratedDeriv 2 (phi n m) z₀ : ℝ) : ℂ) z₀ := by
      simpa [iteratedDeriv_two_phi n m hz₀] using (hasDerivAt_deriv_phi n m hz₀).ofReal_comp
    have heq := (hcomp.congr_of_eventuallyEq (by
      filter_upwards [Ioi_mem_nhds hz₀] with x hx
      have hd : deriv φc (x : ℂ) = deriv (complexPhi n m) (x : ℂ) :=
        ((analyticAt_complexPhi (by simpa using hx)).differentiableAt.hasDerivAt.sub_const _).deriv
      exact (hd.trans (deriv_complexPhi_ofReal n m hx)).symm)).unique hreal
    rw [heq]; push_cast; rfl
  have hΧ₂_t₀ : Χ₂ (t₀ : ℂ) = ((iteratedDeriv 2 (chi n m) t₀ / 2 : ℝ) : ℂ) := by
    dsimp only [Χ₂]; rw [hΧ₂_val_c]
    have hcomp : HasDerivAt (fun x : ℝ ↦ deriv χc (x : ℂ)) (deriv (deriv χc) (t₀ : ℂ)) t₀ :=
      ((hχc_on (t₀ : ℂ) (by simpa using ht₀)).deriv).differentiableAt.hasDerivAt.comp_ofReal
    have hreal : HasDerivAt (fun x : ℝ ↦ ((deriv (chi n m) x : ℝ) : ℂ))
        ((iteratedDeriv 2 (chi n m) t₀ : ℝ) : ℂ) t₀ := by
      simpa [iteratedDeriv_two_chi n m ht₀] using (hasDerivAt_deriv_chi n m ht₀).ofReal_comp
    have heq := (hcomp.congr_of_eventuallyEq (by
      filter_upwards [Ioi_mem_nhds ht₀] with x hx
      have h1 : HasDerivAt (fun s : ℝ ↦ χc (s : ℂ)) (deriv χc (x : ℂ)) x :=
        (hχc_on (x : ℂ) (by simpa using hx)).differentiableAt.hasDerivAt.comp_ofReal
      have h2 : HasDerivAt (fun s : ℝ ↦ ((chi n m s - chi n m t₀ : ℝ) : ℂ))
          ((deriv (chi n m) x : ℝ) : ℂ) x :=
        ((deriv_chi_eq hmn hx ▸ hasDerivAt_chi hmn hx).sub_const _).ofReal_comp
      exact ((h1.congr_of_eventuallyEq (by
        filter_upwards [Ioi_mem_nhds hx] with s hs
        dsimp only [χc]; rw [complexChi_ofReal n m hs]; push_cast; rfl)).unique h2).symm)).unique
      hreal
    rw [heq]; push_cast; rfl
  have hΦ₂_pos : 0 < iteratedDeriv 2 (phi n m) z₀ / 2 :=
    half_pos (iteratedDeriv_two_phi_saddlePointZ0_pos hm hmn)
  have hΧ₂_pos : 0 < iteratedDeriv 2 (chi n m) t₀ / 2 :=
    half_pos (iteratedDeriv_two_chi_saddlePointT0_pos hm hmn).2
  let u : ℂ → ℂ := fun z ↦ (z - (z₀ : ℂ)) * Complex.exp (Complex.log (Φ₂ z) / 2)
  let v : ℂ → ℂ := fun t ↦ (t - (t₀ : ℂ)) * Complex.exp (Complex.log (Χ₂ t) / 2)
  let F : ℂ × ℂ → ℂ := fun p ↦ u p.2 - v p.1
  have hu_an : AnalyticAt ℂ u (z₀ : ℂ) :=
    (analyticAt_id.sub analyticAt_const).mul
      (((hΦ₂_on (z₀ : ℂ) (by simpa using hz₀)).clog
        (hΦ₂_z₀ ▸ ofReal_mem_slitPlane hΦ₂_pos)).div analyticAt_const two_ne_zero).cexp
  have hv_an : AnalyticAt ℂ v (t₀ : ℂ) :=
    (analyticAt_id.sub analyticAt_const).mul
      (((hΧ₂_on (t₀ : ℂ) (by simpa using ht₀)).clog
        (hΧ₂_t₀ ▸ ofReal_mem_slitPlane hΧ₂_pos)).div analyticAt_const two_ne_zero).cexp
  have hu_snd : AnalyticAt ℂ (fun p : ℂ × ℂ ↦ u p.2) ((t₀ : ℂ), (z₀ : ℂ)) :=
    AnalyticAt.fun_comp (g := u) (f := Prod.snd) (x := ((t₀ : ℂ), (z₀ : ℂ))) hu_an analyticAt_snd
  have hv_fst : AnalyticAt ℂ (fun p : ℂ × ℂ ↦ v p.1) ((t₀ : ℂ), (z₀ : ℂ)) :=
    AnalyticAt.fun_comp (g := v) (f := Prod.fst) (x := ((t₀ : ℂ), (z₀ : ℂ))) hv_an analyticAt_fst
  have hF_an : AnalyticAt ℂ F ((t₀ : ℂ), (z₀ : ℂ)) := hu_snd.sub hv_fst
  have hFu : F ((t₀ : ℂ), (z₀ : ℂ)) = 0 := by simp [F, u, v]
  have hdF : deriv (fun z ↦ F ((t₀ : ℂ), z)) (z₀ : ℂ) ≠ 0 := by
    have hsqrt_an : AnalyticAt ℂ (fun z ↦ Complex.exp (Complex.log (Φ₂ z) / 2)) (z₀ : ℂ) :=
      (((hΦ₂_on (z₀ : ℂ) (by simpa using hz₀)).clog
        (hΦ₂_z₀ ▸ ofReal_mem_slitPlane hΦ₂_pos)).div analyticAt_const two_ne_zero).cexp
    have hd : HasDerivAt (fun z ↦ u z - v (t₀ : ℂ))
        (1 * Complex.exp (Complex.log (Φ₂ (z₀ : ℂ)) / 2) +
          ((z₀ : ℂ) - (z₀ : ℂ)) * deriv (fun z ↦ Complex.exp (Complex.log (Φ₂ z) / 2)) (z₀ : ℂ))
        (z₀ : ℂ) :=
      (((hasDerivAt_id (z₀ : ℂ)).sub_const (z₀ : ℂ)).mul
        hsqrt_an.differentiableAt.hasDerivAt).sub_const (v (t₀ : ℂ))
    have hd_eq : deriv (fun z ↦ F ((t₀ : ℂ), z)) (z₀ : ℂ) =
        Complex.exp (Complex.log (Φ₂ (z₀ : ℂ)) / 2) := by
      simpa [F, u, sub_self] using hd.deriv
    rw [hd_eq]
    exact Complex.exp_ne_zero _
  obtain ⟨g, hg_an, -, -, hiff⟩ := hF_an.exists_analyticAt_eventually_eq_zero_iff hFu hdF
  have hcont_z : ContinuousAt (temmeZOfT n m) t₀ :=
    (continuousOn_temmeZOfT hm hmn).continuousAt (Ioi_mem_nhds ht₀)
  have hcont_curve0 : ContinuousAt (fun t : ℝ ↦ ((t : ℂ), (temmeZOfT n m t : ℂ))) t₀ :=
    Complex.continuous_ofReal.continuousAt.prodMk
      (Complex.continuous_ofReal.continuousAt.comp hcont_z)
  have hzt₀ : temmeZOfT n m t₀ = z₀ := temmeZOfT_saddlePointT0 hm hmn
  have hcont_curve : Tendsto (fun t : ℝ ↦ ((t : ℂ), (temmeZOfT n m t : ℂ)))
      (𝓝 t₀) (𝓝 ((t₀ : ℂ), (z₀ : ℂ))) := by
    simpa [hzt₀] using hcont_curve0.tendsto
  have hev_real : ∀ᶠ t : ℝ in 𝓝 t₀, g (t : ℂ) = (temmeZOfT n m t : ℂ) := by
    filter_upwards [hcont_curve.eventually hiff, Ioi_mem_nhds ht₀] with t hiff_t ht
    refine hiff_t.mp ?_
    rcases eq_or_ne t t₀ with rfl | hne
    · simp [F, u, v, hzt₀]
    · set z := temmeZOfT n m t
      have hz : 0 < z := temmeZOfT_pos hm hmn ht
      have hz_ne : z ≠ z₀ := fun h ↦ hne <| by
        have := congrArg (temmeTOfZ n m) h
        rwa [temmeTOfZ_temmeZOfT hm hmn ht, temmeTOfZ_saddlePointZ0 hm hmn] at this
      have hφ_pos : 0 < phi n m z - phi n m z₀ :=
        hz_ne.lt_or_gt.elim
          (fun hlt ↦ sub_pos.mpr (strictAntiOn_phi_Ioc hm hmn ⟨hz, hlt.le⟩ ⟨hz₀, le_rfl⟩ hlt))
          fun hgt ↦ sub_pos.mpr (strictMonoOn_phi_Ici hm hmn (le_rfl : _ ∈ Set.Ici _) hgt.le hgt)
      have hχ_pos : 0 < chi n m t - chi n m t₀ :=
        (phi_temmeZOfT_sub_eq hm hmn ht) ▸ hφ_pos
      have hΦ₂_real : Φ₂ (z : ℂ) = (((phi n m z - phi n m z₀) / (z - z₀) ^ 2 : ℝ) : ℂ) := by
        have hm1 := hΦ₂_mul (z : ℂ)
        dsimp only [φc] at hm1
        rw [complexPhi_ofReal n m hz] at hm1
        have hsq_ne : ((z : ℂ) - (z₀ : ℂ)) ^ 2 ≠ 0 := by
          rw [← Complex.ofReal_sub]
          exact pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hz_ne))
        apply mul_left_cancel₀ hsq_ne
        rw [hm1]; push_cast
        exact (mul_div_cancel₀ (((phi n m z : ℂ) - (phi n m z₀ : ℂ))) hsq_ne).symm
      have hΧ₂_real : Χ₂ (t : ℂ) = (((chi n m t - chi n m t₀) / (t - t₀) ^ 2 : ℝ) : ℂ) := by
        have hm1 := hΧ₂_mul (t : ℂ)
        dsimp only [χc] at hm1
        rw [complexChi_ofReal n m ht] at hm1
        have hsq_ne : ((t : ℂ) - (t₀ : ℂ)) ^ 2 ≠ 0 := by
          rw [← Complex.ofReal_sub]
          exact pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hne))
        apply mul_left_cancel₀ hsq_ne
        rw [hm1]; push_cast
        exact (mul_div_cancel₀ (((chi n m t : ℂ) - (chi n m t₀ : ℂ))) hsq_ne).symm
      have hq1_pos : 0 < (phi n m z - phi n m z₀) / (z - z₀) ^ 2 :=
        div_pos hφ_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hz_ne))
      have hq2_pos : 0 < (chi n m t - chi n m t₀) / (t - t₀) ^ 2 :=
        div_pos hχ_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
      have hexp_sqrt : ∀ {q : ℝ}, 0 < q →
          Complex.exp (Complex.log (q : ℂ) / 2) = (Real.sqrt q : ℂ) := fun {q} hq ↦ by
        rw [← Complex.ofReal_log hq.le, show ((Real.log q : ℂ) / 2) = ((Real.log q / 2 : ℝ) : ℂ)
          by push_cast; rfl, ← Complex.ofReal_exp, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hq]
        ring_nf
      dsimp only [F, u, v]
      rw [hΦ₂_real, hΧ₂_real, hexp_sqrt hq1_pos, hexp_sqrt hq2_pos,
        Real.sqrt_div hφ_pos.le, Real.sqrt_div hχ_pos.le, Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs,
        phi_temmeZOfT_sub_eq hm hmn ht]
      have hratio : (z - z₀) / |z - z₀| = (t - t₀) / |t - t₀| := by
        have hsign := sign_temmeZOfT_sub_eq hm hmn ht
        rcases lt_trichotomy z z₀ with hzl | hzeq | hzg
        · rw [Real.sign_of_neg (sub_neg.mpr hzl)] at hsign
          have htl : t < t₀ := by
            rcases lt_trichotomy t t₀ with htl | hteq | htg
            · exact htl
            · rw [hteq, sub_self, Real.sign_zero] at hsign; norm_num at hsign
            · rw [Real.sign_of_pos (sub_pos.mpr htg)] at hsign; norm_num at hsign
          rw [abs_of_neg (sub_neg.mpr hzl), abs_of_neg (sub_neg.mpr htl)]
          have h1 : z - z₀ ≠ 0 := (sub_neg.mpr hzl).ne
          have h2 : t - t₀ ≠ 0 := (sub_neg.mpr htl).ne
          field_simp
        · exact absurd hzeq hz_ne
        · rw [Real.sign_of_pos (sub_pos.mpr hzg)] at hsign
          have htg : t₀ < t := by
            rcases lt_trichotomy t t₀ with htl | hteq | htg
            · rw [Real.sign_of_neg (sub_neg.mpr htl)] at hsign; norm_num at hsign
            · rw [hteq, sub_self, Real.sign_zero] at hsign; norm_num at hsign
            · exact htg
          rw [abs_of_pos (sub_pos.mpr hzg), abs_of_pos (sub_pos.mpr htg)]
          have h1 : z - z₀ ≠ 0 := (sub_pos.mpr hzg).ne'
          have h2 : t - t₀ ≠ 0 := (sub_pos.mpr htg).ne'
          field_simp
      push_cast
      have hsub_eq : (((z - z₀) * (Real.sqrt (chi n m t - chi n m t₀) / |z - z₀|) : ℝ) : ℂ) =
          (((t - t₀) * (Real.sqrt (chi n m t - chi n m t₀) / |t - t₀|) : ℝ) : ℂ) := by
        congr 1
        calc (z - z₀) * (Real.sqrt (chi n m t - chi n m t₀) / |z - z₀|)
            = ((z - z₀) / |z - z₀|) * Real.sqrt (chi n m t - chi n m t₀) := by ring
          _ = ((t - t₀) / |t - t₀|) * Real.sqrt (chi n m t - chi n m t₀) := by rw [hratio]
          _ = (t - t₀) * (Real.sqrt (chi n m t - chi n m t₀) / |t - t₀|) := by ring
      simpa [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_sub] using
        sub_eq_zero.mpr hsub_eq
  obtain ⟨r₁, hr₁_pos, hr₁_an⟩ := Metric.mem_nhds_iff.mp hg_an.eventually_analyticAt
  obtain ⟨r₂, hr₂_pos, hr₂_eq⟩ := Metric.mem_nhds_iff.mp hev_real
  refine ⟨min r₁ r₂, lt_min hr₁_pos hr₂_pos, g, fun w hw ↦
    hr₁_an (Metric.ball_subset_ball (min_le_left _ _) hw), fun t _ hball ↦ ?_⟩
  refine hr₂_eq ?_
  rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs] at hball
  rw [Metric.mem_ball, Real.dist_eq]
  exact hball.trans_le (min_le_right _ _)

private lemma exists_localChart_all (n m : ℕ) (x : ℝ) :
    ∃ r > 0, ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (Metric.ball (x : ℂ) r) ∧
      (1 ≤ m → m < n → 0 ≤ x →
        ∀ t : ℝ, 0 ≤ t → (t : ℂ) ∈ Metric.ball (x : ℂ) r →
          g (t : ℂ) = (temmeZOfT n m t : ℂ)) := by
  by_cases h : 1 ≤ m ∧ m < n ∧ 0 ≤ x
  · rcases h with ⟨hm, hmn, hx⟩
    rcases eq_or_lt_of_le hx with rfl | hx_pos
    · obtain ⟨r, hr, g, hg, heq⟩ := exists_localChart_zero hm hmn
      exact ⟨r, hr, g, hg, fun _ _ _ ↦ heq⟩
    · by_cases hne : x = saddlePointT0 n m
      · subst hne
        obtain ⟨r, hr, g, hg, heq⟩ := exists_localChart_saddle hm hmn
        exact ⟨r, hr, g, hg, fun _ _ _ ↦ heq⟩
      · obtain ⟨r, hr, g, hg, heq⟩ := exists_localChart_pos_ne hm hmn hx_pos hne
        exact ⟨r, hr, g, hg, fun _ _ _ ↦ heq⟩
  · refine ⟨1, zero_lt_one, fun _ ↦ 0, fun _ _ ↦ analyticAt_const, fun hm hmn hx ↦ ?_⟩
    exact absurd ⟨hm, hmn, hx⟩ h

private def localChartRadius (n m : ℕ) (x : ℝ) : ℝ :=
  Classical.choose (exists_localChart_all n m x)

private def localChartFun (n m : ℕ) (x : ℝ) : ℂ → ℂ :=
  Classical.choose (Classical.choose_spec (exists_localChart_all n m x)).2

private lemma localChart_spec (n m : ℕ) (x : ℝ) :
    0 < localChartRadius n m x ∧
      AnalyticOnNhd ℂ (localChartFun n m x) (Metric.ball (x : ℂ) (localChartRadius n m x)) ∧
      (1 ≤ m → m < n → 0 ≤ x →
        ∀ t : ℝ, 0 ≤ t → (t : ℂ) ∈ Metric.ball (x : ℂ) (localChartRadius n m x) →
          localChartFun n m x (t : ℂ) = (temmeZOfT n m t : ℂ)) := by
  have h1 := Classical.choose_spec (exists_localChart_all n m x)
  have h2 := Classical.choose_spec h1.2
  exact ⟨h1.1, h2.1, h2.2⟩

private lemma localChartFun_compat {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) {w : ℂ}
    (hwx : w ∈ Metric.ball (x : ℂ) (localChartRadius n m x))
    (hwy : w ∈ Metric.ball (y : ℂ) (localChartRadius n m y)) :
    localChartFun n m x w = localChartFun n m y w := by
  set rx := localChartRadius n m x
  set ry := localChartRadius n m y
  have hrx : 0 < rx := (localChart_spec n m x).1
  have hry : 0 < ry := (localChart_spec n m y).1
  have hdist : |x - y| < rx + ry := by
    have h1 : dist (x : ℂ) (y : ℂ) ≤ dist (x : ℂ) w + dist w (y : ℂ) := dist_triangle _ _ _
    have hwx' : dist (x : ℂ) w < rx := by simpa [dist_comm] using Metric.mem_ball.mp hwx
    have hwy' : dist w (y : ℂ) < ry := Metric.mem_ball.mp hwy
    have hxy : dist (x : ℂ) (y : ℂ) = |x - y| := by
      rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    linarith
  set a := max 0 (max (x - rx) (y - ry))
  set b := min (x + rx) (y + ry)
  have hab : a < b := by
    rw [abs_lt] at hdist
    have h1 : (0 : ℝ) < x + rx := by linarith
    have h2 : (0 : ℝ) < y + ry := by linarith
    have h3 : x - rx < x + rx := by linarith
    have h4 : x - rx < y + ry := by linarith
    have h5 : y - ry < x + rx := by linarith
    have h6 : y - ry < y + ry := by linarith
    exact max_lt (lt_min h1 h2) (max_lt (lt_min h3 h4) (lt_min h5 h6))
  set t₁ := (a + b) / 2
  have ht₁_gt_a : a < t₁ := by dsimp [t₁]; linarith
  have ht₁_lt_b : t₁ < b := by dsimp [t₁]; linarith
  have hmem_balls : ∀ s : ℝ, a < s → s < b →
      (s : ℂ) ∈ Metric.ball (x : ℂ) rx ∩ Metric.ball (y : ℂ) ry := fun s hsa hsb ↦ by
    have hx_lo : x - rx < s := ((le_max_left _ _).trans (le_max_right 0 _)).trans_lt hsa
    have hy_lo : y - ry < s := ((le_max_right _ _).trans (le_max_right 0 _)).trans_lt hsa
    have hx_hi : s < x + rx := hsb.trans_le (min_le_left _ _)
    have hy_hi : s < y + ry := hsb.trans_le (min_le_right _ _)
    refine ⟨?_, ?_⟩ <;>
      rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, abs_lt]
    · exact ⟨by linarith, by linarith⟩
    · exact ⟨by linarith, by linarith⟩
  have hU_pre : IsPreconnected (Metric.ball (x : ℂ) rx ∩ Metric.ball (y : ℂ) ry) :=
    ((convex_ball (x : ℂ) rx).inter (convex_ball (y : ℂ) ry)).isPreconnected
  have hfreq : ∃ᶠ z : ℂ in 𝓝[≠] (t₁ : ℂ), localChartFun n m x z = localChartFun n m y z := by
    rw [frequently_iff]
    intro U hU
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp hU
    set s := t₁ + min (δ / 2) ((b - t₁) / 2)
    have hstep : 0 < min (δ / 2) ((b - t₁) / 2) :=
      lt_min (half_pos hδ) (half_pos (sub_pos.mpr ht₁_lt_b))
    have hs_gt : a < s := by dsimp [s]; linarith
    have hs_lt : s < b := by
      dsimp [s]; linarith [min_le_right (δ / 2) ((b - t₁) / 2)]
    have hs_nonneg : 0 ≤ s := (le_max_left 0 _).trans hs_gt.le
    have hs_mem := hmem_balls s hs_gt hs_lt
    refine ⟨(s : ℂ), hball ⟨?_, ?_⟩, ?_⟩
    · rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs]
      have : s - t₁ = min (δ / 2) ((b - t₁) / 2) := by dsimp [s]; ring
      rw [this, abs_of_pos hstep]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ)
    · exact Complex.ofReal_injective.ne (by dsimp [s]; linarith)
    · rw [(localChart_spec n m x).2.2 hm hmn hx s hs_nonneg hs_mem.1,
        (localChart_spec n m y).2.2 hm hmn hy s hs_nonneg hs_mem.2]
  exact AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq
    ((localChart_spec n m x).2.1.mono Set.inter_subset_left)
    ((localChart_spec n m y).2.1.mono Set.inter_subset_right)
    hU_pre (hmem_balls t₁ ht₁_gt_a ht₁_lt_b) hfreq ⟨hwx, hwy⟩

/-! ### Global holomorphic Temme map `temmeZComplex` on `temmeDomain` -/

/-- Open complex neighborhood of `[0, ∞)` on which `temmeZComplex n m` is holomorphic. -/
def temmeDomain (n m : ℕ) : Set ℂ :=
  if 1 ≤ m ∧ m < n then
    ⋃ (x : ℝ) (_ : 0 ≤ x), Metric.ball (x : ℂ) (localChartRadius n m x)
  else ∅

/-- Canonical holomorphic extension of `t ↦ temmeZOfT n m t` to `temmeDomain n m`. -/
noncomputable def temmeZComplex (n m : ℕ) (w : ℂ) : ℂ :=
  let _ := Classical.propDecidable
  if h : 1 ≤ m ∧ m < n ∧ ∃ x : ℝ, 0 ≤ x ∧ w ∈ Metric.ball (x : ℂ) (localChartRadius n m x) then
    localChartFun n m (Classical.choose h.2.2) w
  else 0

/-- Openness of `temmeDomain n m`. -/
theorem isOpen_temmeDomain (n m : ℕ) : IsOpen (temmeDomain n m) := by
  unfold temmeDomain
  split_ifs with h
  · exact isOpen_iUnion fun (x : ℝ) ↦ isOpen_iUnion fun _ ↦ Metric.isOpen_ball
  · exact isOpen_empty

/-- Every nonnegative real `t ≥ 0` lies in `temmeDomain n m` for `1 ≤ m < n`. -/
theorem ofReal_mem_temmeDomain {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) {t : ℝ} (ht : 0 ≤ t) :
    (t : ℂ) ∈ temmeDomain n m := by
  rw [temmeDomain, ite_eq_left ⟨hm, hmn⟩]
  exact Set.mem_iUnion₂.mpr ⟨t, ht, Metric.mem_ball_self (localChart_spec n m t).1⟩

private lemma temmeZComplex_eq_localChartFun {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) {x : ℝ}
    (hx : 0 ≤ x) {w : ℂ} (hw : w ∈ Metric.ball (x : ℂ) (localChartRadius n m x)) :
    temmeZComplex n m w = localChartFun n m x w := by
  let _ := Classical.propDecidable
  have hex : ∃ y : ℝ, 0 ≤ y ∧ w ∈ Metric.ball (y : ℂ) (localChartRadius n m y) := ⟨x, hx, hw⟩
  rw [temmeZComplex, dite_eq_left ⟨hm, hmn, hex⟩]
  have hspec := Classical.choose_spec hex
  exact localChartFun_compat hm hmn hspec.1 hx hspec.2 hw

/-- Complex analyticity of `temmeZComplex n m` on `temmeDomain n m`. -/
theorem analyticOnNhd_temmeZComplex (n m : ℕ) :
    AnalyticOnNhd ℂ (temmeZComplex n m) (temmeDomain n m) := by
  intro w hw
  unfold temmeDomain at hw
  split_ifs at hw with h
  · obtain ⟨x, hx, hwx⟩ := Set.mem_iUnion₂.mp hw
    refine ((localChart_spec n m x).2.1 w hwx).congr ?_
    filter_upwards [Metric.isOpen_ball.mem_nhds hwx] with z hz
    exact (temmeZComplex_eq_localChartFun h.1 h.2 hx hz).symm
  · exact absurd hw (Set.notMem_empty w)

/-- Agreement `temmeZComplex n m (t : ℂ) = (temmeZOfT n m t : ℂ)` for all `t ≥ 0` when
`1 ≤ m < n`. -/
@[simp]
theorem temmeZComplex_ofReal {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) {t : ℝ} (ht : 0 ≤ t) :
    temmeZComplex n m (t : ℂ) = (temmeZOfT n m t : ℂ) := by
  have hmem : (t : ℂ) ∈ Metric.ball (t : ℂ) (localChartRadius n m t) :=
    Metric.mem_ball_self (localChart_spec n m t).1
  rw [temmeZComplex_eq_localChartFun hm hmn ht hmem]
  exact (localChart_spec n m t).2.2 hm hmn ht t ht hmem

/-- Vanishing `temmeZComplex n m 0 = 0` at the origin for `1 ≤ m < n`. -/
@[simp]
theorem temmeZComplex_zero {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    temmeZComplex n m 0 = 0 := by
  simpa [temmeZOfT_zero] using temmeZComplex_ofReal hm hmn (le_rfl : (0 : ℝ) ≤ 0)

/-- Agreement of the complex derivative of `temmeZComplex n m` with the real derivative of
`temmeZOfT n m` on `(0, ∞)` for `1 ≤ m < n`. -/
theorem deriv_temmeZComplex_ofReal {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) {t : ℝ} (ht : 0 < t) :
    deriv (temmeZComplex n m) (t : ℂ) = Complex.ofReal (deriv (temmeZOfT n m) t) := by
  have han : AnalyticAt ℂ (temmeZComplex n m) (t : ℂ) :=
    analyticOnNhd_temmeZComplex n m (t : ℂ) (ofReal_mem_temmeDomain hm hmn ht.le)
  have hcomp : HasDerivAt (fun s : ℝ ↦ temmeZComplex n m (s : ℂ))
      (deriv (temmeZComplex n m) (t : ℂ)) t :=
    han.differentiableAt.hasDerivAt.comp_ofReal
  have hdiff_real : DifferentiableAt ℝ (temmeZOfT n m) t := by
    by_cases hne : t = saddlePointT0 n m
    · subst hne; exact (hasDerivAt_temmeZOfT_saddlePointT0 hm hmn).differentiableAt
    · exact (hasDerivAt_temmeZOfT_of_ne hm hmn ht hne).differentiableAt
  have hreal : HasDerivAt (fun s : ℝ ↦ ((temmeZOfT n m s : ℝ) : ℂ))
      (Complex.ofReal (deriv (temmeZOfT n m) t)) t :=
    HasDerivAt.ofReal_comp hdiff_real.hasDerivAt
  refine (hcomp.congr_of_eventuallyEq ?_).unique hreal
  filter_upwards [Ioi_mem_nhds ht] with s hs
  exact (temmeZComplex_ofReal hm hmn hs.le).symm

/-- Strict positivity `0 < deriv (temmeZOfT n m) t` on `(0, ∞)` for `1 ≤ m < n`. -/
theorem deriv_temmeZOfT_pos {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) {t : ℝ} (ht : 0 < t) :
    0 < deriv (temmeZOfT n m) t := by
  by_cases hne : t = saddlePointT0 n m
  · subst hne
    rw [(hasDerivAt_temmeZOfT_saddlePointT0 hm hmn).deriv]
    exact Real.sqrt_pos.mpr (div_pos
      (iteratedDeriv_two_chi_saddlePointT0_pos hm hmn).2
      (iteratedDeriv_two_phi_saddlePointZ0_pos hm hmn))
  · rw [(hasDerivAt_temmeZOfT_of_ne hm hmn ht hne).deriv]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hchi : deriv (chi n m) t < 0 := by
        rw [deriv_chi_eq hmn ht]
        exact div_neg_of_neg_of_pos
          (mul_neg_of_pos_of_neg (sub_pos.mpr (Nat.cast_lt.mpr hmn)) (sub_neg.mpr hlt))
          (mul_pos ht (by linarith))
      have hz_lt : temmeZOfT n m t < saddlePointZ0 n m := by
        simpa [temmeZOfT_saddlePointT0 hm hmn] using
          strictMonoOn_temmeZOfT hm hmn ht (saddlePointT0_pos hm hmn) hlt
      exact div_pos_of_neg_of_neg hchi
        (deriv_phi_neg_of_lt hm hmn (temmeZOfT_pos hm hmn ht) hz_lt)
    · have hchi : 0 < deriv (chi n m) t := by
        rw [deriv_chi_eq hmn ht]
        exact div_pos
          (mul_pos (sub_pos.mpr (Nat.cast_lt.mpr hmn)) (sub_pos.mpr hgt))
          (mul_pos ht (by linarith))
      have hz_gt : saddlePointZ0 n m < temmeZOfT n m t := by
        simpa [temmeZOfT_saddlePointT0 hm hmn] using
          strictMonoOn_temmeZOfT hm hmn (saddlePointT0_pos hm hmn) ht hgt
      exact div_pos hchi (deriv_phi_pos_of_gt hm hmn hz_gt)

private lemma ascPochhammer_eval_add_one_ofReal (n : ℕ) (θ : ℝ) :
    (((ascPochhammer ℝ n).eval (θ + 1) : ℝ) : ℂ) = (ascPochhammer ℂ n).eval ((θ : ℂ) + 1) := by
  rw [ascPochhammer_eval_add_one, ascPochhammer_eval_add_one]; push_cast; rfl

/-- Global polynomial-exponential phase identity
`z(w)^m (w + 1)^n exp(-χ(t_0)) = w^m (z(w) + 1)_n exp(-φ(z_0))` for all `w ∈ temmeDomain n m`. -/
theorem temmeZComplex_phase_eq {n m : ℕ} {w : ℂ} (hw : w ∈ temmeDomain n m) :
    (temmeZComplex n m w) ^ m * (w + 1) ^ n *
        (Real.exp (-chi n m (saddlePointT0 n m)) : ℂ) =
      w ^ m * (ascPochhammer ℂ n).eval (temmeZComplex n m w + 1) *
        (Real.exp (-phi n m (saddlePointZ0 n m)) : ℂ) := by
  unfold temmeDomain at hw
  split_ifs at hw with h
  · rcases h with ⟨hm, hmn⟩
    obtain ⟨x, hx, hwx⟩ := Set.mem_iUnion₂.mp hw
    set r := localChartRadius n m x
    have hr : 0 < r := (localChart_spec n m x).1
    let lhs : ℂ → ℂ := fun ζ ↦ (temmeZComplex n m ζ) ^ m * (ζ + 1) ^ n *
      (Real.exp (-chi n m (saddlePointT0 n m)) : ℂ)
    let rhs : ℂ → ℂ := fun ζ ↦ ζ ^ m * (ascPochhammer ℂ n).eval (temmeZComplex n m ζ + 1) *
      (Real.exp (-phi n m (saddlePointZ0 n m)) : ℂ)
    have hball_sub : Metric.ball (x : ℂ) r ⊆ temmeDomain n m := fun ζ hζ ↦ by
      rw [temmeDomain, ite_eq_left ⟨hm, hmn⟩]
      exact Set.mem_iUnion₂.mpr ⟨x, hx, hζ⟩
    have han_z : AnalyticOnNhd ℂ (temmeZComplex n m) (Metric.ball (x : ℂ) r) :=
      (analyticOnNhd_temmeZComplex n m).mono hball_sub
    have han_lhs : AnalyticOnNhd ℂ lhs (Metric.ball (x : ℂ) r) := fun ζ hζ ↦
      (((han_z ζ hζ).pow m).mul ((analyticAt_id.add analyticAt_const).pow n)).mul analyticAt_const
    have han_poch : AnalyticOnNhd ℂ (fun ζ ↦ (ascPochhammer ℂ n).eval (temmeZComplex n m ζ + 1))
        (Metric.ball (x : ℂ) r) := fun ζ hζ ↦ by
      simp_rw [ascPochhammer_eval_add_one]
      exact Finset.analyticAt_fun_sum _ fun k _ ↦ analyticAt_const.mul ((han_z ζ hζ).pow k)
    have han_rhs : AnalyticOnNhd ℂ rhs (Metric.ball (x : ℂ) r) := fun ζ hζ ↦
      ((analyticAt_id.pow m).mul (han_poch ζ hζ)).mul analyticAt_const
    set t₁ := x + r / 2
    have ht₁_mem : (t₁ : ℂ) ∈ Metric.ball (x : ℂ) r := by
      rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs]
      have : t₁ - x = r / 2 := by dsimp [t₁]; ring
      rw [this, abs_of_pos (half_pos hr)]
      exact half_lt_self hr
    have hfreq : ∃ᶠ ζ : ℂ in 𝓝[≠] (t₁ : ℂ), lhs ζ = rhs ζ := by
      rw [frequently_iff]
      intro U hU
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp hU
      set s := t₁ + min (δ / 2) (r / 4)
      have hstep : 0 < min (δ / 2) (r / 4) := lt_min (half_pos hδ) (by positivity)
      have hs_pos : 0 < s := by dsimp [s, t₁]; linarith
      refine ⟨(s : ℂ), hball ⟨?_, ?_⟩, ?_⟩
      · rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_eq_abs]
        have : s - t₁ = min (δ / 2) (r / 4) := by dsimp [s]; ring
        rw [this, abs_of_pos hstep]
        exact (min_le_left _ _).trans_lt (half_lt_self hδ)
      · exact Complex.ofReal_injective.ne (by dsimp [s]; linarith)
      · dsimp only [lhs, rhs]
        rw [temmeZComplex_ofReal hm hmn hs_pos.le, ← ascPochhammer_eval_add_one_ofReal]
        set z := temmeZOfT n m s
        have hz_pos : 0 < z := temmeZOfT_pos hm hmn hs_pos
        have hpoch_pos : 0 < (ascPochhammer ℝ n).eval (z + 1) :=
          ascPochhammer_pos n (z + 1) (by linarith)
        have hphase := phi_temmeZOfT_sub_eq hm hmn hs_pos
        have hexp_eq : Real.exp (phi n m z - phi n m (saddlePointZ0 n m)) =
            Real.exp (chi n m s - chi n m (saddlePointT0 n m)) := congrArg Real.exp hphase
        rw [phi_def, Real.exp_sub, Real.exp_sub, Real.exp_log hpoch_pos,
          Real.exp_nat_mul, Real.exp_log hz_pos,
          chi_def n m s, Real.exp_sub, Real.exp_sub, Real.exp_nat_mul,
          Real.exp_log (by linarith : 0 < s + 1), Real.exp_nat_mul, Real.exp_log hs_pos] at hexp_eq
        have hz_ne : z ^ m ≠ 0 := pow_ne_zero m hz_pos.ne'
        have hs_ne : s ^ m ≠ 0 := pow_ne_zero m hs_pos.ne'
        have h1 : z ^ m * (s + 1) ^ n * Real.exp (-chi n m (saddlePointT0 n m)) =
            s ^ m * (ascPochhammer ℝ n).eval (z + 1) *
              Real.exp (-phi n m (saddlePointZ0 n m)) := by
          rw [Real.exp_neg, Real.exp_neg]
          have hez0 : Real.exp (phi n m (saddlePointZ0 n m)) ≠ 0 := Real.exp_ne_zero _
          have het0 : Real.exp (chi n m (saddlePointT0 n m)) ≠ 0 := Real.exp_ne_zero _
          field_simp at hexp_eq ⊢
          linarith
        exact_mod_cast h1
    exact AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq han_lhs han_rhs
      (convex_ball (x : ℂ) r).isPreconnected ht₁_mem hfreq hwx
  · exact absurd hw (Set.notMem_empty w)

/-- Nonvanishing `(deriv (temmeZComplex n m) 0) ≠ 0` at the origin for `1 ≤ m < n`. -/
theorem deriv_temmeZComplex_zero_ne_zero {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    deriv (temmeZComplex n m) 0 ≠ 0 := by
  intro hd0
  have han0 : AnalyticAt ℂ (temmeZComplex n m) 0 :=
    analyticOnNhd_temmeZComplex n m 0 (ofReal_mem_temmeDomain hm hmn le_rfl)
  have hz0 : temmeZComplex n m 0 = 0 := temmeZComplex_zero hm hmn
  obtain ⟨_, hpow⟩ := iterate_two_dslope_same_of_deriv_zero han0 hz0 hd0
  set u₂ := dslope (dslope (temmeZComplex n m) 0) 0
  have hu₂_an : AnalyticAt ℂ u₂ 0 := (han0.dslope 0).dslope 0
  obtain ⟨r, hr_pos, hr_mem⟩ :=
    Metric.mem_nhds_iff.mp
      ((isOpen_temmeDomain n m).mem_nhds (ofReal_mem_temmeDomain hm hmn le_rfl))
  have hlim : Tendsto (fun t : ℝ ↦ (t : ℂ) ^ m * (u₂ (t : ℂ)) ^ m * ((t : ℂ) + 1) ^ n *
      (Real.exp (-chi n m (saddlePointT0 n m)) : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℂ)) := by
    have hu₂_real : ContinuousAt (fun t : ℝ ↦ u₂ (t : ℂ)) 0 := by
      change ContinuousAt (u₂ ∘ Complex.ofReal) 0
      have hu₂_c : ContinuousAt u₂ ((0 : ℝ) : ℂ) := by simpa using hu₂_an.continuousAt
      exact hu₂_c.comp Complex.continuous_ofReal.continuousAt
    have hcont : ContinuousAt (fun t : ℝ ↦ (t : ℂ) ^ m * (u₂ (t : ℂ)) ^ m * ((t : ℂ) + 1) ^ n *
        (Real.exp (-chi n m (saddlePointT0 n m)) : ℂ)) (0 : ℝ) :=
      ((((Complex.continuous_ofReal.continuousAt (x := (0 : ℝ))).pow m).mul
        (hu₂_real.pow m)).mul
        (((Complex.continuous_ofReal.continuousAt (x := (0 : ℝ))).add
          continuousAt_const).pow n)).mul continuousAt_const
    have hval0 : ((0 : ℝ) : ℂ) ^ m * (u₂ ((0 : ℝ) : ℂ)) ^ m * (((0 : ℝ) : ℂ) + 1) ^ n *
        (Real.exp (-chi n m (saddlePointT0 n m)) : ℂ) = 0 := by
      simp [zero_pow (by omega : m ≠ 0)]
    exact (hval0 ▸ hcont.tendsto).mono_left nhdsWithin_le_nhds
  have hrhs_lim : Tendsto (fun t : ℝ ↦
      (ascPochhammer ℂ n).eval (temmeZComplex n m (t : ℂ) + 1) *
        (Real.exp (-phi n m (saddlePointZ0 n m)) : ℂ))
      (𝓝[>] (0 : ℝ))
      (𝓝 ((ascPochhammer ℂ n).eval 1 * (Real.exp (-phi n m (saddlePointZ0 n m)) : ℂ))) := by
    have hp_cont : Continuous fun w : ℂ ↦ (ascPochhammer ℂ n).eval (w + 1) := by
      have hpeq : (fun w : ℂ ↦ (ascPochhammer ℂ n).eval (w + 1)) =
          fun w ↦ ∑ k ∈ Finset.range (n + 1),
            (Nat.stirlingFirst (n + 1) (k + 1) : ℂ) * w ^ k :=
        funext fun w ↦ ascPochhammer_eval_add_one n w
      rw [hpeq]
      classical
      induction (Finset.range (n + 1)) using Finset.induction_on with
      | empty => simp [continuous_const]
      | insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (continuous_const.mul (continuous_pow a)).add ih
    have h0_eq : temmeZComplex n m ((0 : ℝ) : ℂ) = 0 := by simpa using hz0
    have hz_real : ContinuousAt (fun t : ℝ ↦ temmeZComplex n m (t : ℂ)) 0 := by
      change ContinuousAt (temmeZComplex n m ∘ Complex.ofReal) 0
      have hz_c : ContinuousAt (temmeZComplex n m) ((0 : ℝ) : ℂ) := by simpa using han0.continuousAt
      exact hz_c.comp Complex.continuous_ofReal.continuousAt
    have hcomp_c : ContinuousAt
        (fun t : ℝ ↦ (ascPochhammer ℂ n).eval (temmeZComplex n m (t : ℂ) + 1)) (0 : ℝ) :=
      ContinuousAt.comp (g := fun w : ℂ ↦ (ascPochhammer ℂ n).eval (w + 1))
        (f := fun t : ℝ ↦ temmeZComplex n m (t : ℂ)) hp_cont.continuousAt hz_real
    have hc : ContinuousAt (fun t : ℝ ↦
        (ascPochhammer ℂ n).eval (temmeZComplex n m (t : ℂ) + 1) *
          (Real.exp (-phi n m (saddlePointZ0 n m)) : ℂ)) (0 : ℝ) :=
      hcomp_c.mul continuousAt_const
    have ht := hc.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ))
    rwa [h0_eq, zero_add] at ht
  have hev_eq : (fun t : ℝ ↦ (t : ℂ) ^ m * (u₂ (t : ℂ)) ^ m * ((t : ℂ) + 1) ^ n *
      (Real.exp (-chi n m (saddlePointT0 n m)) : ℂ)) =ᶠ[𝓝[>] (0 : ℝ)]
      fun t : ℝ ↦ (ascPochhammer ℂ n).eval (temmeZComplex n m (t : ℂ) + 1) *
        (Real.exp (-phi n m (saddlePointZ0 n m)) : ℂ) := by
    filter_upwards [Ioo_mem_nhdsGT hr_pos] with t ht
    have htm : (t : ℂ) ∈ temmeDomain n m := hr_mem (by
      rw [Metric.mem_ball, Complex.dist_eq, Complex.ofReal_zero, sub_zero, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos ht.1]
      exact ht.2)
    have hph := temmeZComplex_phase_eq htm
    have hzt : temmeZComplex n m (t : ℂ) = (t : ℂ) ^ 2 * u₂ (t : ℂ) := by
      simpa [u₂] using (hpow (t : ℂ)).symm
    have htm_ne : (t : ℂ) ^ m ≠ 0 := pow_ne_zero m (Complex.ofReal_ne_zero.mpr ht.1.ne')
    apply mul_left_cancel₀ htm_ne
    calc (t : ℂ) ^ m * ((t : ℂ) ^ m * (u₂ (t : ℂ)) ^ m * ((t : ℂ) + 1) ^ n *
            (Real.exp (-chi n m (saddlePointT0 n m)) : ℂ))
        = ((t : ℂ) ^ 2 * u₂ (t : ℂ)) ^ m * ((t : ℂ) + 1) ^ n *
            (Real.exp (-chi n m (saddlePointT0 n m)) : ℂ) := by ring
      _ = (temmeZComplex n m (t : ℂ)) ^ m * ((t : ℂ) + 1) ^ n *
            (Real.exp (-chi n m (saddlePointT0 n m)) : ℂ) := by rw [← hzt]
      _ = (t : ℂ) ^ m * ((ascPochhammer ℂ n).eval (temmeZComplex n m (t : ℂ) + 1) *
            (Real.exp (-phi n m (saddlePointZ0 n m)) : ℂ)) := by rw [hph]; ring
  have hzero_eq := tendsto_nhds_unique (hlim.congr' hev_eq) hrhs_lim
  have hpoch1_ne : (ascPochhammer ℂ n).eval 1 ≠ 0 := by
    have hreal_pos := ascPochhammer_pos n (1 : ℝ) zero_lt_one
    have hcast := ascPochhammer_eval_add_one_ofReal n 0
    rw [zero_add, Complex.ofReal_zero, zero_add] at hcast
    exact hcast ▸ Complex.ofReal_ne_zero.mpr hreal_pos.ne'
  exact mul_ne_zero hpoch1_ne (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)) hzero_eq.symm

end Papers.arxiv_2111_11221

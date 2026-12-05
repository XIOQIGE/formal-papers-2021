module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yakir Aharonov, Jussi Behrndt, Fabrizio
   Colombo, Peter Schlosser, "A unified approach to Schrödinger evolution of superoscillations
   and supershifts", arXiv:2102.11795v1, https://arxiv.org/abs/2102.11795. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_11795.SchrodingerDefs
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.PicardLindelof

/-!
# Harmonic Oscillator Coefficient ODEs and Time Horizon

This module constructs and analyzes the coefficient functions $\alpha, \beta : [0, \infty) \to
\mathbb{R}$ for the time-dependent harmonic oscillator potential $V(t, x) = \lambda(t) x^2$ in
Section 5 (`EXAMP`, `main.tex:1004-1035`) of Aharonov, Behrndt, Colombo, and Schlosser
(`arXiv:2102.11795`):

* `IsHarmonicOscillatorCoeff`: Second-order linear ODE $y''(t) = -4\lambda(t) y(t)$ for $t \ge 0$
  with initial conditions $y(0) = y_0$, $y'(0) = v_0$.
* `harmonicOscillatorCoeff_unique` and `exists_harmonicOscillatorCoeff`: Uniqueness and global
  existence on $[0, \infty)$ for any continuous $\lambda : [0, \infty) \to \mathbb{R}$.
* `harmonicOscillatorAlpha` and `harmonicOscillatorBeta`: Canonical solutions with initial data
  $(\alpha(0), \alpha'(0)) = (0, 1)$ and $(\beta(0), \beta'(0)) = (1, 0)$, satisfying the
  Wronskian identity $\alpha'(t)\beta(t) - \alpha(t)\beta'(t) = 1$ (`harmonicOscillator_wronskian`).
* `harmonicOscillatorTimeHorizon`: The positive time horizon $T > 0$ up to the first positive zero
  of $\alpha \cdot \beta$ (or $\top = \infty$ if none exists), on which both $\alpha(t) > 0$ and
  $\beta(t) > 0$, together with the $t \to 0^+$ asymptotic limits
  `tendsto_one_sub_beta_div_alpha` and `tendsto_beta_sub_deriv_alpha_div_alpha`.
-/

public section

namespace Papers.arxiv_2102_11795

open Filter MeasureTheory Metric Set Topology
open scoped Interval NNReal

/-! ### Harmonic Oscillator Coefficient ODE (`Eq_Coefficients_Harmonic_oscillator`) -/

/-- Second-order linear ODE $y''(t) = -4\lambda(t) y(t)$ for $t \ge 0$ with initial data
$y(0) = y_0$ and $y'(0) = v_0$. -/
@[expose] def IsHarmonicOscillatorCoeff (lam y : ℝ → ℝ) (y₀ v₀ : ℝ) : Prop :=
  y 0 = y₀ ∧ deriv y 0 = v₀ ∧
  (∀ t : ℝ, HasDerivAt y (deriv y t) t) ∧
  (∀ t ≥ 0, HasDerivAt (deriv y) (-4 * lam t * y t) t)

lemma IsHarmonicOscillatorCoeff.continuous {lam y : ℝ → ℝ} {y₀ v₀ : ℝ}
    (hy : IsHarmonicOscillatorCoeff lam y y₀ v₀) : Continuous y :=
  Differentiable.continuous fun t => (hy.2.2.1 t).differentiableAt

lemma IsHarmonicOscillatorCoeff.continuousOn_deriv {lam y : ℝ → ℝ} {y₀ v₀ : ℝ}
    (hy : IsHarmonicOscillatorCoeff lam y y₀ v₀) : ContinuousOn (deriv y) (Ici 0) :=
  fun t ht => (hy.2.2.2 t ht).continuousAt.continuousWithinAt

lemma IsHarmonicOscillatorCoeff.deriv_deriv_eq {lam y : ℝ → ℝ} {y₀ v₀ : ℝ}
    (hy : IsHarmonicOscillatorCoeff lam y y₀ v₀) {t : ℝ} (ht : 0 ≤ t) :
    deriv (deriv y) t = -4 * lam t * y t :=
  (hy.2.2.2 t ht).deriv

/-- Uniqueness of solutions to $y''(t) = -4\lambda(t) y(t)$ on $[0, \infty)$. -/
theorem harmonicOscillatorCoeff_unique {lam y₁ y₂ : ℝ → ℝ} {y₀ v₀ : ℝ}
    (hlam : ContinuousOn lam (Ici 0))
    (hy₁ : IsHarmonicOscillatorCoeff lam y₁ y₀ v₀)
    (hy₂ : IsHarmonicOscillatorCoeff lam y₂ y₀ v₀) {t : ℝ} (ht : 0 ≤ t) :
    y₁ t = y₂ t ∧ deriv y₁ t = deriv y₂ t := by
  let b : ℝ := t + 1
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := 0) (b := b)).exists_bound_of_continuousOn
    (hlam.mono fun _ hs => hs.1)
  set K : ℝ≥0 := ⟨max 1 (4 * max M 0), by positivity⟩
  let vf : ℝ → ℝ × ℝ → ℝ × ℝ := fun s p => (p.2, -4 * lam s * p.1)
  have hlip : ∀ s ∈ Ico 0 b, LipschitzOnWith K (vf s) univ := by
    intro s hs
    refine LipschitzOnWith.of_dist_le_mul fun p _ q _ => ?_
    have hsM : |lam s| ≤ max M 0 := le_trans (hM s ⟨hs.1, hs.2.le⟩) (le_max_left M 0)
    have h1 : dist p.2 q.2 ≤ (K : ℝ) * dist p q := by
      calc dist p.2 q.2 ≤ dist p q := le_max_right _ _
        _ = 1 * dist p q := (one_mul _).symm
        _ ≤ (K : ℝ) * dist p q := by gcongr; exact le_max_left 1 _
    have h2 : dist (-4 * lam s * p.1) (-4 * lam s * q.1) ≤ (K : ℝ) * dist p q := by
      rw [Real.dist_eq, show -4 * lam s * p.1 - -4 * lam s * q.1 = -4 * lam s * (p.1 - q.1) by ring,
        abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 4), ← Real.dist_eq]
      calc 4 * |lam s| * dist p.1 q.1
        _ ≤ 4 * max M 0 * dist p q := by gcongr; exact le_max_left _ _
        _ ≤ (K : ℝ) * dist p q := by gcongr; exact le_max_right 1 _
    rw [Prod.dist_eq]
    exact max_le h1 h2
  let X₁ : ℝ → ℝ × ℝ := fun s => (y₁ s, deriv y₁ s)
  let X₂ : ℝ → ℝ × ℝ := fun s => (y₂ s, deriv y₂ s)
  have hX₁_cont : ContinuousOn X₁ (Icc 0 b) :=
    hy₁.continuous.continuousOn.prodMk (hy₁.continuousOn_deriv.mono Icc_subset_Ici_self)
  have hX₂_cont : ContinuousOn X₂ (Icc 0 b) :=
    hy₂.continuous.continuousOn.prodMk (hy₂.continuousOn_deriv.mono Icc_subset_Ici_self)
  have hX₁_deriv : ∀ s ∈ Ico 0 b, HasDerivWithinAt X₁ (vf s (X₁ s)) (Ici s) s :=
    fun s hs => HasDerivAt.hasDerivWithinAt ((hy₁.2.2.1 s).prodMk (hy₁.2.2.2 s hs.1))
  have hX₂_deriv : ∀ s ∈ Ico 0 b, HasDerivWithinAt X₂ (vf s (X₂ s)) (Ici s) s :=
    fun s hs => HasDerivAt.hasDerivWithinAt ((hy₂.2.2.1 s).prodMk (hy₂.2.2.2 s hs.1))
  have h0 : X₁ 0 = X₂ 0 := Prod.ext (hy₁.1.trans hy₂.1.symm) (hy₁.2.1.trans hy₂.2.1.symm)
  have heq := ODE_solution_unique_of_mem_Icc_right hlip hX₁_cont hX₁_deriv
    (fun _ _ => trivial) hX₂_cont hX₂_deriv (fun _ _ => trivial) h0 ⟨ht, by linarith⟩
  exact ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩

private lemma hasDerivWithinAt_piecewise_Icc {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    {f g : ℝ → ℝ × ℝ} {vf : ℝ → ℝ × ℝ → ℝ × ℝ} (heq : f b = g b)
    (hf : ∀ t ∈ Icc a b, HasDerivWithinAt f (vf t (f t)) (Icc a b) t)
    (hg : ∀ t ∈ Icc b c, HasDerivWithinAt g (vf t (g t)) (Icc b c) t) :
    ∀ t ∈ Icc a c, HasDerivWithinAt (fun s => if s ≤ b then f s else g s)
      (vf t (if t ≤ b then f t else g t)) (Icc a c) t := by
  intro t ht
  have hunion : Icc a c = Icc a b ∪ Icc b c := (Icc_union_Icc_eq_Icc hab hbc).symm
  rw [hunion]
  by_cases htb : t ≤ b
  · have ht1 : t ∈ Icc a b := ⟨ht.1, htb⟩
    have hf_congr : HasDerivWithinAt (fun s => if s ≤ b then f s else g s)
        (vf t (if t ≤ b then f t else g t)) (Icc a b) t := by
      rw [ite_eq_left_iff.mpr (fun h => (h htb).elim)]
      exact (hf t ht1).congr (fun s hs => ite_eq_left_iff.mpr (fun h => (h hs.2).elim))
        (ite_eq_left_iff.mpr (fun h => (h htb).elim))
    by_cases ht2 : t ∈ Icc b c
    · have ht_eq : t = b := le_antisymm htb ht2.1
      have hg_congr : HasDerivWithinAt (fun s => if s ≤ b then f s else g s)
          (vf t (if t ≤ b then f t else g t)) (Icc b c) t := by
        rw [ht_eq, ite_eq_left_iff.mpr (fun h => (h le_rfl).elim), heq]
        refine (hg b (ht_eq ▸ ht2)).congr (fun s hs => ?_)
          ((ite_eq_left_iff.mpr (fun h => (h le_rfl).elim)).trans heq)
        by_cases hsb : s ≤ b
        · rw [ite_eq_left_iff.mpr (fun h => (h hsb).elim), le_antisymm hsb hs.1, heq]
        · exact ite_eq_right_iff.mpr (fun h => (hsb h).elim)
      exact hf_congr.union hg_congr
    · refine hf_congr.mono_of_mem_nhdsWithin ?_
      rw [mem_nhdsWithin]
      exact ⟨(Icc b c)ᶜ, isClosed_Icc.isOpen_compl, ht2,
        fun s hs => Or.resolve_right hs.2 hs.1⟩
  · push Not at htb
    have ht2 : t ∈ Icc b c := ⟨htb.le, ht.2⟩
    have hg_congr : HasDerivWithinAt (fun s => if s ≤ b then f s else g s)
        (vf t (if t ≤ b then f t else g t)) (Icc b c) t := by
      rw [ite_eq_right_iff.mpr (fun h => (not_le.mpr htb h).elim)]
      refine (hg t ht2).congr (fun s hs => ?_)
        (ite_eq_right_iff.mpr (fun h => (not_le.mpr htb h).elim))
      by_cases hsb : s ≤ b
      · rw [ite_eq_left_iff.mpr (fun h => (h hsb).elim), le_antisymm hsb hs.1, heq]
      · exact ite_eq_right_iff.mpr (fun h => (hsb h).elim)
    have hnot : t ∉ Icc a b := fun h => not_lt.mpr h.2 htb
    · refine hg_congr.mono_of_mem_nhdsWithin ?_
      rw [mem_nhdsWithin]
      exact ⟨(Icc a b)ᶜ, isClosed_Icc.isOpen_compl, hnot,
        fun s hs => Or.resolve_left hs.2 hs.1⟩

/-- Global existence of solutions to $y''(t) = -4\lambda(t) y(t)$ on $[0, \infty)$ for any
continuous $\lambda : [0, \infty) \to \mathbb{R}$ and initial data $(y_0, v_0)$. -/
theorem exists_harmonicOscillatorCoeff {lam : ℝ → ℝ} (hlam : ContinuousOn lam (Ici 0))
    (y₀ v₀ : ℝ) :
    ∃ y : ℝ → ℝ, IsHarmonicOscillatorCoeff lam y y₀ v₀ := by
  let lamExt : ℝ → ℝ := fun t => lam (max t 0)
  have hlamExt_cont : Continuous lamExt :=
    hlam.comp_continuous (continuous_id.max continuous_const) fun t => le_max_right t 0
  let vf : ℝ → ℝ × ℝ → ℝ × ℝ := fun t p => (p.2, -4 * lamExt t * p.1)
  have hvf_cont : Continuous (Function.uncurry vf) :=
    (continuous_snd.comp continuous_snd).prodMk
      ((continuous_const.mul (hlamExt_cont.comp continuous_fst)).mul
        (continuous_fst.comp continuous_snd))
  have hex_box : ∀ N : ℕ, ∃ X : ℝ → ℝ × ℝ, X 0 = (y₀, v₀) ∧
      ∀ t ∈ Icc (-(N : ℝ)) (N : ℝ),
        HasDerivWithinAt X (vf t (X t)) (Icc (-(N : ℝ)) (N : ℝ)) t := by
    intro N
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hlamExt_cont.continuousOn (s := Icc (-(N : ℝ)) (N : ℝ)))
    let K_real : ℝ := max 1 (4 * max M 0)
    have hK_pos : 0 < K_real := by positivity
    set K : ℝ≥0 := ⟨K_real, hK_pos.le⟩
    have hlip_all : ∀ t ∈ Icc (-(N : ℝ)) (N : ℝ), ∀ p q : ℝ × ℝ,
        dist (vf t p) (vf t q) ≤ K_real * dist p q := by
      intro t ht p q
      have htM : |lamExt t| ≤ max M 0 := le_trans (hM t ht) (le_max_left M 0)
      have h1 : dist p.2 q.2 ≤ K_real * dist p q := by
        calc dist p.2 q.2 ≤ dist p q := le_max_right _ _
          _ = 1 * dist p q := (one_mul _).symm
          _ ≤ (K : ℝ) * dist p q := by gcongr; exact le_max_left 1 _
      have h2 : dist (-4 * lamExt t * p.1) (-4 * lamExt t * q.1) ≤ K_real * dist p q := by
        rw [Real.dist_eq,
          show -4 * lamExt t * p.1 - -4 * lamExt t * q.1 = -4 * lamExt t * (p.1 - q.1) by ring,
          abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 4), ← Real.dist_eq]
        calc 4 * |lamExt t| * dist p.1 q.1
          _ ≤ 4 * max M 0 * dist p q := by gcongr; exact le_max_left _ _
          _ ≤ (K : ℝ) * dist p q := by gcongr; exact le_max_right 1 _
      rw [Prod.dist_eq]
      exact max_le h1 h2
    have hfwd_gen : ∀ (w : ℝ → ℝ × ℝ → ℝ × ℝ), Continuous (Function.uncurry w) →
        (∀ t ∈ Icc 0 (N : ℝ), ∀ p q, dist (w t p) (w t q) ≤ K_real * dist p q) →
        (∀ t ∈ Icc 0 (N : ℝ), w t 0 = 0) →
        ∃ Y : ℝ → ℝ × ℝ, Y 0 = (y₀, v₀) ∧
          ∀ t ∈ Icc 0 (N : ℝ), HasDerivWithinAt Y (w t (Y t)) (Icc 0 (N : ℝ)) t := by
      intro w hw_cont hwlip hw0
      obtain ⟨m, hm⟩ := exists_nat_gt ((N : ℝ) * (2 * K_real))
      let n : ℕ := m + 1
      let h : ℝ := (N : ℝ) / (n : ℝ)
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hh_nonneg : 0 ≤ h := by positivity
      have hh_le : h ≤ 1 / (2 * K_real) := by
        dsimp only [h, n]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have : (N : ℝ) * (2 * K_real) ≤ (m : ℝ) + 1 := by linarith
        push_cast
        linarith
      have hstep : ∀ {t₀ tmin tmax : ℝ} (ht₀ : t₀ ∈ Icc tmin tmax),
          0 ≤ tmin → tmax ≤ (N : ℝ) →
          max (tmax - t₀) (t₀ - tmin) ≤ 1 / (2 * K_real) →
          ∀ x₀ : ℝ × ℝ, ∃ Y : ℝ → ℝ × ℝ, Y t₀ = x₀ ∧
            ∀ t ∈ Icc tmin tmax, HasDerivWithinAt Y (w t (Y t)) (Icc tmin tmax) t := by
        intro t₀ tmin tmax ht₀ hmin hmax hdt x₀
        let a_r : ℝ := 2 * (‖x₀‖ + 1)
        let L_r : ℝ := K_real * (a_r + ‖x₀‖ + 1)
        have ha_pos : 0 < a_r := by positivity
        have hL_pos : 0 < L_r := by positivity
        set a : ℝ≥0 := ⟨a_r, ha_pos.le⟩
        set L : ℝ≥0 := ⟨L_r, hL_pos.le⟩
        have hPL : IsPicardLindelof w ⟨t₀, ht₀⟩ x₀ a 0 L K :=
          { lipschitzOnWith := fun t ht => LipschitzOnWith.of_dist_le_mul fun p _ q _ =>
              hwlip t ⟨hmin.trans ht.1, ht.2.trans hmax⟩ p q
            continuousOn := fun x _ =>
              (hw_cont.comp (continuous_id.prodMk continuous_const)).continuousOn
            norm_le := fun t ht x hx => by
              have htN : t ∈ Icc 0 (N : ℝ) := ⟨hmin.trans ht.1, ht.2.trans hmax⟩
              have hdist : dist (w t x) (w t 0) ≤ K_real * dist x 0 := hwlip t htN x 0
              rw [hw0 t htN, dist_zero_right, dist_zero_right] at hdist
              have hx_le : ‖x‖ ≤ a_r + ‖x₀‖ := by
                have hxb : ‖x - x₀‖ ≤ a_r := by rw [mem_closedBall, dist_eq_norm] at hx; exact hx
                calc ‖x‖ = ‖(x - x₀) + x₀‖ := by ring_nf
                  _ ≤ ‖x - x₀‖ + ‖x₀‖ := norm_add_le _ _
                  _ ≤ a_r + ‖x₀‖ := by linarith
              calc ‖w t x‖ ≤ K_real * ‖x‖ := hdist
                _ ≤ K_real * (a_r + ‖x₀‖ + 1) := by gcongr; linarith
            mul_max_le := by
              simp only [NNReal.coe_zero, sub_zero]
              calc L_r * max (tmax - t₀) (t₀ - tmin)
                _ ≤ L_r * (1 / (2 * K_real)) := by gcongr
                _ = (a_r + ‖x₀‖ + 1) / 2 := by dsimp only [L_r]; field_simp [hK_pos.ne']
                _ ≤ a_r := by dsimp only [a_r]; linarith [norm_nonneg x₀] }
        obtain ⟨φ, hφ⟩ := ODE.FunSpace.exists_isFixedPt_next hPL (mem_closedBall_self le_rfl)
        let Y : ℝ → ℝ × ℝ := φ.compProj
        have hY_cont : Continuous Y := φ.continuous.comp continuous_projIcc
        have hY_eq : ∀ t ∈ Icc tmin tmax, Y t = ODE.picard w t₀ x₀ Y t := by
          intro t ht
          have h1 : (ODE.FunSpace.next hPL (mem_closedBall_self le_rfl) φ) ⟨t, ht⟩ = φ ⟨t, ht⟩ :=
            congrArg (fun ψ => ψ ⟨t, ht⟩) hφ
          rw [ODE.FunSpace.next_apply] at h1
          dsimp only [Y, ODE.FunSpace.compProj]
          rw [projIcc_of_mem _ ht]
          exact h1.symm
        refine ⟨Y, ?_, fun t ht => ?_⟩
        · dsimp only [Y, ODE.FunSpace.compProj]
          rw [projIcc_of_mem _ ht₀]
          exact φ.apply_of_zero
        · have hpic := ODE.hasDerivWithinAt_picard_Icc ht₀ hw_cont.continuousOn
            hY_cont.continuousOn (fun _ _ => mem_univ _) x₀ ht
          exact hpic.congr_of_eventuallyEq
            (eventuallyEq_nhdsWithin_of_eqOn fun s hs => hY_eq s hs) (hY_eq t ht)
      have hind : ∀ k ≤ n, ∃ Y : ℝ → ℝ × ℝ, Y 0 = (y₀, v₀) ∧
          ∀ t ∈ Icc 0 ((k : ℝ) * h), HasDerivWithinAt Y (w t (Y t)) (Icc 0 ((k : ℝ) * h)) t := by
        intro k hk
        induction k with
        | zero =>
          refine ⟨fun _ => (y₀, v₀), rfl, fun t ht => ?_⟩
          simp only [Nat.cast_zero, zero_mul, Icc_self, mem_singleton_iff] at ht
          subst ht
          simp only [Nat.cast_zero, zero_mul, Icc_self]
          rw [hasDerivWithinAt_iff_tendsto_slope]
          simp
        | succ k ih =>
          obtain ⟨Yk, hYk0, hYk⟩ := ih (Nat.le_of_succ_le hk)
          have hkh_nonneg : 0 ≤ (k : ℝ) * h := mul_nonneg (Nat.cast_nonneg k) hh_nonneg
          have hk1h_le : ((k + 1 : ℕ) : ℝ) * h ≤ (N : ℝ) := by
            calc ((k + 1 : ℕ) : ℝ) * h ≤ (n : ℝ) * h := by gcongr
              _ = (N : ℝ) := by dsimp only [h]; field_simp [hn_pos.ne']
          have hstep_len : ((k + 1 : ℕ) : ℝ) * h - (k : ℝ) * h = h := by push_cast; ring
          have ht₀_mem : (k : ℝ) * h ∈ Icc ((k : ℝ) * h) (((k + 1 : ℕ) : ℝ) * h) :=
            ⟨le_rfl, by linarith⟩
          obtain ⟨Z, hZ0, hZ⟩ := hstep ht₀_mem hkh_nonneg hk1h_le
            (by rw [hstep_len, sub_self, max_eq_left hh_nonneg]; exact hh_le) (Yk ((k : ℝ) * h))
          refine ⟨fun s => if s ≤ (k : ℝ) * h then Yk s else Z s, ?_, ?_⟩
          · dsimp only
            rw [ite_eq_left_iff.mpr (fun h => (h hkh_nonneg).elim), hYk0]
          · exact hasDerivWithinAt_piecewise_Icc hkh_nonneg (by linarith) hZ0.symm hYk hZ
      obtain ⟨Yn, hYn0, hYn⟩ := hind n le_rfl
      have hnh : (n : ℝ) * h = (N : ℝ) := by dsimp only [h]; field_simp [hn_pos.ne']
      rw [hnh] at hYn
      exact ⟨Yn, hYn0, hYn⟩
    obtain ⟨Ypos, hYpos0, hYpos⟩ := hfwd_gen vf hvf_cont
      (fun t ht => hlip_all t ⟨by linarith [ht.1], ht.2⟩) (fun _ _ => by simp [vf])
    let vf_rev : ℝ → ℝ × ℝ → ℝ × ℝ := fun t p => -vf (-t) p
    have hvf_rev_cont : Continuous (Function.uncurry vf_rev) :=
      (hvf_cont.comp (continuous_fst.neg.prodMk continuous_snd)).neg
    obtain ⟨Yrev, hYrev0, hYrev⟩ := hfwd_gen vf_rev hvf_rev_cont
      (fun t ht p q => by
        simpa [vf_rev, dist_neg_neg] using
          hlip_all (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ p q)
      (fun _ _ => by simp [vf_rev, vf])
    let Yneg : ℝ → ℝ × ℝ := fun s => Yrev (-s)
    have hYneg0 : Yneg 0 = (y₀, v₀) := by simp [Yneg, hYrev0]
    have hYneg : ∀ t ∈ Icc (-(N : ℝ)) 0,
        HasDerivWithinAt Yneg (vf t (Yneg t)) (Icc (-(N : ℝ)) 0) t := by
      intro t ht
      have hmt : -t ∈ Icc 0 (N : ℝ) := ⟨by linarith [ht.2], by linarith [ht.1]⟩
      have hneg_map : MapsTo Neg.neg (Icc (-(N : ℝ)) 0) (Icc 0 (N : ℝ)) :=
        fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩
      have hcomp := (hYrev (-t) hmt).scomp t (hasDerivAt_neg t).hasDerivWithinAt hneg_map
      refine hcomp.congr_deriv ?_
      dsimp only [vf_rev]
      rw [neg_neg, neg_smul, one_smul, neg_neg]
    refine ⟨fun s => if s ≤ 0 then Yneg s else Ypos s, ?_, ?_⟩
    · dsimp only
      rw [ite_eq_left_iff.mpr (fun h => (h le_rfl).elim), hYneg0]
    · exact hasDerivWithinAt_piecewise_Icc (by linarith [Nat.cast_nonneg (α := ℝ) N])
        (Nat.cast_nonneg N) (hYneg0.trans hYpos0.symm) hYneg hYpos
  let Xseq : ℕ → ℝ → ℝ × ℝ := fun N => Classical.choose (hex_box N)
  have hXseq0 : ∀ N, Xseq N 0 = (y₀, v₀) := fun N => (Classical.choose_spec (hex_box N)).1
  have hXseq_deriv : ∀ N : ℕ, ∀ t ∈ Icc (-(N : ℝ)) (N : ℝ),
      HasDerivWithinAt (Xseq N) (vf t (Xseq N t)) (Icc (-(N : ℝ)) (N : ℝ)) t :=
    fun N => (Classical.choose_spec (hex_box N)).2
  have hXseq_agree : ∀ N M : ℕ, N ≤ M → ∀ t ∈ Icc (-(N : ℝ)) (N : ℝ), Xseq N t = Xseq M t := by
    intro N M hNM t ht
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hlamExt_cont.continuousOn (s := Icc (-(N : ℝ)) (N : ℝ)))
    set K : ℝ≥0 := ⟨max 1 (4 * max B 0), by positivity⟩
    have hlip : ∀ s ∈ Ioo (-(N : ℝ)) (N : ℝ), LipschitzOnWith K (vf s) univ := by
      intro s hs
      refine LipschitzOnWith.of_dist_le_mul fun p _ q _ => ?_
      have hsB : |lamExt s| ≤ max B 0 := le_trans (hB s ⟨hs.1.le, hs.2.le⟩) (le_max_left B 0)
      have h1 : dist p.2 q.2 ≤ (K : ℝ) * dist p q := by
        calc dist p.2 q.2 ≤ dist p q := le_max_right _ _
          _ = 1 * dist p q := (one_mul _).symm
          _ ≤ (K : ℝ) * dist p q := by gcongr; exact le_max_left 1 _
      have h2 : dist (-4 * lamExt s * p.1) (-4 * lamExt s * q.1) ≤ (K : ℝ) * dist p q := by
        rw [Real.dist_eq,
          show -4 * lamExt s * p.1 - -4 * lamExt s * q.1 = -4 * lamExt s * (p.1 - q.1) by ring,
          abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 4), ← Real.dist_eq]
        calc 4 * |lamExt s| * dist p.1 q.1
          _ ≤ 4 * max B 0 * dist p q := by gcongr; exact le_max_left _ _
          _ ≤ (K : ℝ) * dist p q := by gcongr; exact le_max_right 1 _
      rw [Prod.dist_eq]
      exact max_le h1 h2
    have hNM_r : (N : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hNM
    have hsub : Icc (-(N : ℝ)) (N : ℝ) ⊆ Icc (-(M : ℝ)) (M : ℝ) :=
      Icc_subset_Icc (by linarith) hNM_r
    have hcontN : ContinuousOn (Xseq N) (Icc (-(N : ℝ)) (N : ℝ)) :=
      HasDerivWithinAt.continuousOn (hXseq_deriv N)
    have hcontM : ContinuousOn (Xseq M) (Icc (-(N : ℝ)) (N : ℝ)) :=
      (HasDerivWithinAt.continuousOn (hXseq_deriv M)).mono hsub
    by_cases hN0 : N = 0
    · subst hN0; simp only [Nat.cast_zero, neg_zero, Icc_self, mem_singleton_iff] at ht
      subst ht; exact (hXseq0 0).trans (hXseq0 M).symm
    · have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
      exact ODE_solution_unique_of_mem_Icc hlip ⟨by linarith, hNpos⟩
        hcontN (fun s hs => (hXseq_deriv N s (Ioo_subset_Icc_self hs)).hasDerivAt
          (Icc_mem_nhds hs.1 hs.2)) (fun _ _ => trivial)
        hcontM (fun s hs => (hXseq_deriv M s (hsub (Ioo_subset_Icc_self hs))).hasDerivAt
          (Icc_mem_nhds (by linarith [hs.1]) (by linarith [hs.2]))) (fun _ _ => trivial)
        ((hXseq0 N).trans (hXseq0 M).symm) ht
  let idx : ℝ → ℕ := fun t => Nat.ceil |t| + 1
  let X : ℝ → ℝ × ℝ := fun t => Xseq (idx t) t
  have hX_eq_box : ∀ N : ℕ, ∀ t ∈ Icc (-(N : ℝ)) (N : ℝ), X t = Xseq N t := by
    intro N t ht
    dsimp only [X]
    have hceil : |t| ≤ (Nat.ceil |t| : ℝ) := Nat.le_ceil |t|
    rw [abs_le] at hceil
    have ht_idx : t ∈ Icc (-((idx t : ℕ) : ℝ)) ((idx t : ℕ) : ℝ) := by
      dsimp only [idx]; push_cast; exact ⟨by linarith, by linarith⟩
    rcases le_total (idx t) N with h1 | h2
    · exact hXseq_agree (idx t) N h1 t ht_idx
    · exact (hXseq_agree N (idx t) h2 t ht).symm
  have hX_deriv : ∀ t : ℝ, HasDerivAt X (vf t (X t)) t := by
    intro t
    let N : ℕ := idx t
    have hceil : |t| ≤ (Nat.ceil |t| : ℝ) := Nat.le_ceil |t|
    rw [abs_le] at hceil
    have ht_in : t ∈ Ioo (-(N : ℝ)) (N : ℝ) := by
      dsimp only [N, idx]; push_cast; exact ⟨by linarith, by linarith⟩
    have hdN : HasDerivAt (Xseq N) (vf t (Xseq N t)) t :=
      (hXseq_deriv N t (Ioo_subset_Icc_self ht_in)).hasDerivAt (Icc_mem_nhds ht_in.1 ht_in.2)
    have hev : X =ᶠ[𝓝 t] Xseq N := by
      filter_upwards [Ioo_mem_nhds ht_in.1 ht_in.2] with s hs
      exact hX_eq_box N s (Ioo_subset_Icc_self hs)
    have hXt : X t = Xseq N t := hX_eq_box N t (Ioo_subset_Icc_self ht_in)
    rw [hXt]
    exact hdN.congr_of_eventuallyEq hev
  let y : ℝ → ℝ := fun t => (X t).1
  have hy_deriv : ∀ t : ℝ, HasDerivAt y (X t).2 t :=
    fun t => (hX_deriv t).fst
  have hv_deriv : ∀ t : ℝ, HasDerivAt (fun s => (X s).2) (-4 * lamExt t * y t) t :=
    fun t => (hX_deriv t).snd
  have hderiv_eq : ∀ t : ℝ, deriv y t = (X t).2 := fun t => (hy_deriv t).deriv
  refine ⟨y, ?_, ?_, ?_, ?_⟩
  · dsimp only [y, X]; rw [hXseq0]
  · rw [hderiv_eq 0]; dsimp only [X]; rw [hXseq0]
  · intro t; rw [hderiv_eq t]; exact hy_deriv t
  · intro t ht
    have heq : deriv y = fun s => (X s).2 := funext hderiv_eq
    rw [heq]
    have hlam_eq : lamExt t = lam t := by dsimp only [lamExt]; rw [max_eq_left ht]
    simpa [hlam_eq] using hv_deriv t

/-- Canonical solution $\alpha$ of $\alpha''(t) = -4\lambda(t)\alpha(t)$ with $\alpha(0) = 0,
\alpha'(0) = 1$. -/
noncomputable def harmonicOscillatorAlpha {lam : ℝ → ℝ} (hlam : ContinuousOn lam (Ici 0)) :
    ℝ → ℝ :=
  Classical.choose (exists_harmonicOscillatorCoeff hlam 0 1)

/-- Canonical solution $\beta$ of $\beta''(t) = -4\lambda(t)\beta(t)$ with $\beta(0) = 1,
\beta'(0) = 0$. -/
noncomputable def harmonicOscillatorBeta {lam : ℝ → ℝ} (hlam : ContinuousOn lam (Ici 0)) :
    ℝ → ℝ :=
  Classical.choose (exists_harmonicOscillatorCoeff hlam 1 0)

lemma harmonicOscillatorAlpha_spec {lam : ℝ → ℝ} (hlam : ContinuousOn lam (Ici 0)) :
    IsHarmonicOscillatorCoeff lam (harmonicOscillatorAlpha hlam) 0 1 :=
  Classical.choose_spec (exists_harmonicOscillatorCoeff hlam 0 1)

lemma harmonicOscillatorBeta_spec {lam : ℝ → ℝ} (hlam : ContinuousOn lam (Ici 0)) :
    IsHarmonicOscillatorCoeff lam (harmonicOscillatorBeta hlam) 1 0 :=
  Classical.choose_spec (exists_harmonicOscillatorCoeff hlam 1 0)

/-- Constancy of the Wronskian $\alpha'(t)\beta(t) - \alpha(t)\beta'(t) = 1$ for $t \ge 0$. -/
theorem harmonicOscillator_wronskian {lam α_osc β_osc : ℝ → ℝ}
    (hα : IsHarmonicOscillatorCoeff lam α_osc 0 1)
    (hβ : IsHarmonicOscillatorCoeff lam β_osc 1 0) {t : ℝ} (ht : 0 ≤ t) :
    deriv α_osc t * β_osc t - α_osc t * deriv β_osc t = 1 := by
  let W : ℝ → ℂ := fun s => ((deriv α_osc s * β_osc s - α_osc s * deriv β_osc s : ℝ) : ℂ)
  have hW_deriv : ∀ s ∈ Ici (0 : ℝ), HasDerivAt W 0 s := by
    intro s hs
    have h1 := ((hα.2.2.2 s hs).mul (hβ.2.2.1 s)).sub ((hα.2.2.1 s).mul (hβ.2.2.2 s hs))
    have h1' : HasDerivAt (fun u => deriv α_osc u * β_osc u - α_osc u * deriv β_osc u) 0 s := by
      convert h1 using 1; ring
    simpa [W] using h1'.ofReal_comp
  have h0 : W t - W 0 = 0 := by
    have hsub : uIcc (0 : ℝ) t ⊆ Ici 0 := by rw [uIcc_of_le ht]; exact Icc_subset_Ici_self
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs => hW_deriv s (hsub hs)) (intervalIntegrable_const (c := (0 : ℂ)))
    simp only [intervalIntegral.integral_zero] at hint
    exact hint.symm
  have hW_eq : W t = W 0 := sub_eq_zero.mp h0
  have hre := congrArg Complex.re hW_eq
  dsimp only [W] at hre
  simp only [Complex.ofReal_re] at hre
  rw [hre, hα.1, hα.2.1, hβ.1, hβ.2.1]
  ring

/-! ### Time Horizon and Positivity of $\alpha, \beta$ -/

/-- The positive time horizon $T \in (0, \infty]$ defined as the smallest positive zero of
$\alpha \cdot \beta$ (or $\top = \infty$ if neither $\alpha$ nor $\beta$ has a positive zero). -/
@[expose] noncomputable def harmonicOscillatorTimeHorizon (α_osc β_osc : ℝ → ℝ) : EReal :=
  sInf ((fun t : ℝ => (t : EReal)) '' {t : ℝ | 0 < t ∧ (α_osc t = 0 ∨ β_osc t = 0)})

/-- Defining equation for `harmonicOscillatorTimeHorizon`. -/
theorem harmonicOscillatorTimeHorizon_def (α_osc β_osc : ℝ → ℝ) :
    harmonicOscillatorTimeHorizon α_osc β_osc =
      sInf ((fun t : ℝ => (t : EReal)) '' {t : ℝ | 0 < t ∧ (α_osc t = 0 ∨ β_osc t = 0)}) :=
  rfl

/-- Near $0^+$, both $\alpha(t) > 0$ and $\beta(t) > 0$. -/
lemma exists_delta_alpha_beta_pos {lam α_osc β_osc : ℝ → ℝ}
    (hα : IsHarmonicOscillatorCoeff lam α_osc 0 1)
    (hβ : IsHarmonicOscillatorCoeff lam β_osc 1 0) :
    ∃ δ > 0, ∀ t ∈ Ioo 0 δ, 0 < α_osc t ∧ 0 < β_osc t := by
  have hα_slope : Tendsto (fun t => t⁻¹ * (α_osc t - 0)) (𝓝[≠] 0) (𝓝 1) := by
    have h := hasDerivAt_iff_tendsto_slope_zero.mp (hα.2.2.1 0)
    simpa [hα.1, hα.2.1, smul_eq_mul] using h
  have hα_gt : Tendsto (fun t => t⁻¹ * α_osc t) (𝓝[>] 0) (𝓝 1) := by
    simpa [sub_zero] using hα_slope.mono_left
      (nhdsWithin_mono 0 fun _ (ht : _ ∈ Ioi (0 : ℝ)) => ht.ne')
  have hβ_gt : Tendsto β_osc (𝓝[>] 0) (𝓝 1) := by
    rw [← hβ.1]
    exact hβ.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  obtain ⟨δ₁, hδ₁, h1⟩ := Metric.tendsto_nhdsWithin_nhds.mp hα_gt (1 / 2) (by norm_num)
  obtain ⟨δ₂, hδ₂, h2⟩ := Metric.tendsto_nhdsWithin_nhds.mp hβ_gt (1 / 2) (by norm_num)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t ht => ⟨?_, ?_⟩⟩
  · have hd1 := h1 ht.1 (by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]
      exact lt_of_lt_of_le ht.2 (min_le_left _ _))
    rw [Real.dist_eq, abs_lt] at hd1
    exact (mul_pos_iff_of_pos_left (inv_pos.mpr ht.1)).mp (by linarith)
  · have hd2 := h2 ht.1 (by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]
      exact lt_of_lt_of_le ht.2 (min_le_right _ _))
    rw [Real.dist_eq, abs_lt] at hd2
    linarith

/-- The harmonic oscillator time horizon $T$ is strictly positive. -/
theorem harmonicOscillatorTimeHorizon_pos {lam α_osc β_osc : ℝ → ℝ}
    (hα : IsHarmonicOscillatorCoeff lam α_osc 0 1)
    (hβ : IsHarmonicOscillatorCoeff lam β_osc 1 0) :
    0 < harmonicOscillatorTimeHorizon α_osc β_osc := by
  obtain ⟨δ, hδ, hpos⟩ := exists_delta_alpha_beta_pos hα hβ
  have hle : (δ : EReal) ≤ harmonicOscillatorTimeHorizon α_osc β_osc := by
    apply le_sInf
    rintro _ ⟨t, ⟨ht0, hzero⟩, rfl⟩
    rw [EReal.coe_le_coe_iff]
    by_contra hlt
    push Not at hlt
    obtain ⟨hαt, hβt⟩ := hpos t ⟨ht0, hlt⟩
    rcases hzero with h1 | h2
    · exact hαt.ne' h1
    · exact hβt.ne' h2
  exact lt_of_lt_of_le (EReal.coe_pos.mpr hδ) hle

/-- On $(0, T)$, $\alpha(t) > 0$. -/
theorem alpha_pos_of_mem_timeInterval {lam α_osc β_osc : ℝ → ℝ}
    (hα : IsHarmonicOscillatorCoeff lam α_osc 0 1)
    (hβ : IsHarmonicOscillatorCoeff lam β_osc 1 0)
    {t : ℝ} (ht : t ∈ timeInterval (harmonicOscillatorTimeHorizon α_osc β_osc)) :
    0 < α_osc t := by
  have ht0 : 0 < t := EReal.coe_pos.mp ht.1
  obtain ⟨δ, hδ, hpos⟩ := exists_delta_alpha_beta_pos hα hβ
  let s₀ : ℝ := min (δ / 2) (t / 2)
  have hs₀_pos : 0 < s₀ := lt_min (half_pos hδ) (half_pos ht0)
  have hs₀_lt_t : s₀ < t := lt_of_le_of_lt (min_le_right _ _) (half_lt_self ht0)
  have hαs₀ : 0 < α_osc s₀ :=
    (hpos s₀ ⟨hs₀_pos, lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)⟩).1
  by_contra hle
  push Not at hle
  obtain ⟨c, hc_mem, hc_zero⟩ := intermediate_value_Icc' hs₀_lt_t.le
    hα.continuous.continuousOn ⟨hle, hαs₀.le⟩
  have hc0 : 0 < c := lt_of_lt_of_le hs₀_pos hc_mem.1
  have hT_le : harmonicOscillatorTimeHorizon α_osc β_osc ≤ (c : EReal) :=
    sInf_le ⟨c, ⟨hc0, Or.inl hc_zero⟩, rfl⟩
  exact not_lt_of_ge (hT_le.trans (EReal.coe_le_coe_iff.mpr hc_mem.2)) ht.2

/-- On $(0, T)$, $\beta(t) > 0$. -/
theorem beta_pos_of_mem_timeInterval {lam α_osc β_osc : ℝ → ℝ}
    (hα : IsHarmonicOscillatorCoeff lam α_osc 0 1)
    (hβ : IsHarmonicOscillatorCoeff lam β_osc 1 0)
    {t : ℝ} (ht : t ∈ timeInterval (harmonicOscillatorTimeHorizon α_osc β_osc)) :
    0 < β_osc t := by
  have ht0 : 0 < t := EReal.coe_pos.mp ht.1
  obtain ⟨δ, hδ, hpos⟩ := exists_delta_alpha_beta_pos hα hβ
  let s₀ : ℝ := min (δ / 2) (t / 2)
  have hs₀_pos : 0 < s₀ := lt_min (half_pos hδ) (half_pos ht0)
  have hs₀_lt_t : s₀ < t := lt_of_le_of_lt (min_le_right _ _) (half_lt_self ht0)
  have hβs₀ : 0 < β_osc s₀ :=
    (hpos s₀ ⟨hs₀_pos, lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)⟩).2
  by_contra hle
  push Not at hle
  obtain ⟨c, hc_mem, hc_zero⟩ := intermediate_value_Icc' hs₀_lt_t.le
    hβ.continuous.continuousOn ⟨hle, hβs₀.le⟩
  have hc0 : 0 < c := lt_of_lt_of_le hs₀_pos hc_mem.1
  have hT_le : harmonicOscillatorTimeHorizon α_osc β_osc ≤ (c : EReal) :=
    sInf_le ⟨c, ⟨hc0, Or.inr hc_zero⟩, rfl⟩
  exact not_lt_of_ge (hT_le.trans (EReal.coe_le_coe_iff.mpr hc_mem.2)) ht.2

/-- Equation (`Eq_Limit`, `main.tex:1028`):
$\lim_{t \to 0^+} \frac{1 - \beta(t)}{\alpha(t)} = 0$. -/
theorem tendsto_one_sub_beta_div_alpha {lam α_osc β_osc : ℝ → ℝ}
    (hα : IsHarmonicOscillatorCoeff lam α_osc 0 1)
    (hβ : IsHarmonicOscillatorCoeff lam β_osc 1 0) :
    Tendsto (fun t => (1 - β_osc t) / α_osc t) (𝓝[>] 0) (𝓝 0) := by
  have hα_lim : Tendsto (fun t => α_osc t / t) (𝓝[>] 0) (𝓝 1) := by
    have h := (hasDerivAt_iff_tendsto_slope_zero.mp (hα.2.2.1 0)).mono_left
      (nhdsWithin_mono 0 fun _ (ht : _ ∈ Ioi (0 : ℝ)) => ht.ne')
    simpa [hα.1, hα.2.1, smul_eq_mul, div_eq_inv_mul] using h
  have hβ_lim : Tendsto (fun t => (1 - β_osc t) / t) (𝓝[>] 0) (𝓝 0) := by
    have h := (hasDerivAt_iff_tendsto_slope_zero.mp (hβ.2.2.1 0)).mono_left
      (nhdsWithin_mono 0 fun _ (ht : _ ∈ Ioi (0 : ℝ)) => ht.ne')
    have h' : Tendsto (fun t => -(t⁻¹ * (β_osc t - 1))) (𝓝[>] 0) (𝓝 (-0)) := by
      simpa [hβ.1, hβ.2.1, smul_eq_mul] using h.neg
    simpa [neg_zero, div_eq_inv_mul] using h'.congr fun t => by ring
  have hdiv := hβ_lim.div hα_lim one_ne_zero
  rw [zero_div] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : _ ∈ Ioi (0 : ℝ))
  simp only [Pi.div_apply]
  field_simp [ht.ne']

/-- Second limit in `main.tex:1032`:
$\lim_{t \to 0^+} \frac{\beta(t) - \alpha'(t)}{\alpha(t)} = 0$. -/
theorem tendsto_beta_sub_deriv_alpha_div_alpha {lam α_osc β_osc : ℝ → ℝ}
    (hα : IsHarmonicOscillatorCoeff lam α_osc 0 1)
    (hβ : IsHarmonicOscillatorCoeff lam β_osc 1 0) :
    Tendsto (fun t => (β_osc t - deriv α_osc t) / α_osc t) (𝓝[>] 0) (𝓝 0) := by
  have hα_lim : Tendsto (fun t => α_osc t / t) (𝓝[>] 0) (𝓝 1) := by
    have h := (hasDerivAt_iff_tendsto_slope_zero.mp (hα.2.2.1 0)).mono_left
      (nhdsWithin_mono 0 fun _ (ht : _ ∈ Ioi (0 : ℝ)) => ht.ne')
    simpa [hα.1, hα.2.1, smul_eq_mul, div_eq_inv_mul] using h
  have hβ_lim : Tendsto (fun t => (β_osc t - 1) / t) (𝓝[>] 0) (𝓝 0) := by
    have h := (hasDerivAt_iff_tendsto_slope_zero.mp (hβ.2.2.1 0)).mono_left
      (nhdsWithin_mono 0 fun _ (ht : _ ∈ Ioi (0 : ℝ)) => ht.ne')
    simpa [hβ.1, hβ.2.1, smul_eq_mul, div_eq_inv_mul] using h
  have hdα_lim : Tendsto (fun t => (deriv α_osc t - 1) / t) (𝓝[>] 0) (𝓝 0) := by
    have hd0 := hα.2.2.2 0 le_rfl
    rw [hα.1] at hd0
    norm_num at hd0
    have h := (hasDerivAt_iff_tendsto_slope_zero.mp hd0).mono_left
      (nhdsWithin_mono 0 fun _ (ht : _ ∈ Ioi (0 : ℝ)) => ht.ne')
    simpa [hα.2.1, smul_eq_mul, div_eq_inv_mul] using h
  have hnum : Tendsto (fun t => (β_osc t - deriv α_osc t) / t) (𝓝[>] 0) (𝓝 0) := by
    simpa using (hβ_lim.sub hdα_lim).congr fun t => by ring
  have hdiv := hnum.div hα_lim one_ne_zero
  rw [zero_div] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : _ ∈ Ioi (0 : ℝ))
  simp only [Pi.div_apply]
  field_simp [ht.ne']

end Papers.arxiv_2102_11795

module

/- Source paper attribution (adapted work):
   Adapted from: Labib Haddad, "Des critères de transcendance inspirés par un texte de
   Kolberg daté de 1962", arXiv:2103.13307 (v1), https://arxiv.org/abs/2103.13307.
   Copyright (c) 2021 Labib Haddad, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5). Modifications: AI-generated Lean 4 formalization adapted from the source
   preprint; no endorsement by the original author is implied.
-/

public import Papers.arxiv_2103_13307.Kolbergisation

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Uniqueness

/-!
# Kolbergisation Transcendence Theorems and Sharpness Witnesses

Formalization under standard Lean axioms of the Kolbergisation transcendence theorems from
Labib Haddad (`arXiv:2103.13307v1`, `Kolbergisation`, lines 707–720):

* `transcendental_sum_kolbergisationComplex`, `transcendental_sum_kolbergisation`:
  transcendence of every nonzero algebraic linear combination
  $\sum_{k \in s} A_k K_k^{\mathcal{E}}(x)$ for algebraic $x$ with $0 < |x| < e^{-1}$
  (lines 707–709).
* `transcendental_kolbergisation_poly_complex`, `transcendental_kolbergisation_poly_real`:
  boxed polynomial series form $\sum_{n=2}^\infty (n - 1) n^{n + a} P(1 / n) x^n / n!$
  (lines 717–719).
* `not_mul_deriv_kolbergisation_plus_sign`, `not_transcendental_sum_kolbergisation_zero`:
  counterexamples for the exponent sign typo (line 702) and the trivial zero-coefficient
  linear combination (line 708).

## Source correspondence & formalization notes

* `main.tex` (`arXiv:2103.13307v1`, lines 702, 707–720).
* **Index sign (line 702)**: `main.tex` writes $n^{n + k - 2}$, reversing $k$ relative to `(1k)`.
  `not_mul_deriv_kolbergisation_plus_sign` witnesses that $K_k^+$ violates `(1k)`.
* **Nondegeneracy (line 708)**: `not_transcendental_sum_kolbergisation_zero` witnesses that
  `transcendental_sum_kolbergisation` requires at least one nonzero coefficient $A_k \neq 0$.
-/

public section

namespace Papers.arxiv_2103_13307

open Filter
open scoped Topology nonZeroDivisors

section KolbergisationTheorem

/-- **Kolbergisation transcendence theorem (linear combination form over $\mathbb{C}$)**:
for every nonzero finite linear combination $\sum_{k \in s} A_k K_k^{\mathcal{E}}(x)$ with
algebraic coefficients $A_k$ and every algebraic $x \in \mathbb{C}$ with $0 < \|x\| < e^{-1}$,
the value is transcendental over $\mathbb{Q}$. -/
theorem transcendental_sum_kolbergisationComplex {s : Finset ℤ} {A : ℤ → ℂ}
    (hA_alg : ∀ k ∈ s, IsAlgebraic ℚ (A k)) (hA_ne : ∃ k ∈ s, A k ≠ 0)
    {x : ℂ} (hx_alg : IsAlgebraic ℚ x) (hx0 : x ≠ 0) (hx : ‖x‖ < (Real.exp 1)⁻¹) :
    Transcendental ℚ (∑ k ∈ s, A k * kolbergisationComplex k x) := by
  classical
  let φ_alg : ℚ →+* algebraicClosure ℚ ℂ := algebraMap ℚ (algebraicClosure ℚ ℂ)
  have hφ_inj : Function.Injective (Polynomial.mapRingHom φ_alg) :=
    Polynomial.map_injective _ φ_alg.injective
  have hφ_nzd : (Polynomial ℚ)⁰ ≤ (Polynomial (algebraicClosure ℚ ℂ))⁰.comap
      (Polynomial.mapRingHom φ_alg) :=
    nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ hφ_inj
  let mapRat : RatFunc ℚ →+* RatFunc (algebraicClosure ℚ ℂ) :=
    RatFunc.mapRingHom (Polynomial.mapRingHom φ_alg) hφ_nzd
  let A' : ℤ → algebraicClosure ℚ ℂ := fun k ↦
    if hk : k ∈ s then ⟨A k, (hA_alg k hk).isIntegral⟩ else 0
  let g : RatFunc (algebraicClosure ℚ ℂ) :=
    ∑ k ∈ s, RatFunc.C (A' k) * mapRat (kolbergisationRatFunc k)
  have heval_at : ∀ z : ℂ, IsAlgebraic ℚ z → z ≠ 0 → ‖z‖ < (Real.exp 1)⁻¹ →
      Transcendental ℚ (kolbergOpus2Complex 1 z) ∧
        Complex.evalAlgRatFunc g (kolbergOpus2Complex 1 z) =
          ∑ k ∈ s, A k * kolbergisationComplex k z := by
    intro z hz_alg hz0 hz
    set w : ℂ := kolbergOpus2Complex 1 z
    have hw1 : ‖w‖ < 1 := norm_kolbergOpus2Complex_one_lt_one hz
    have hwx : w * Complex.exp (-w) = z := kolbergOpus2Complex_one_mul_exp_neg hz
    have hw_tr : Transcendental ℚ w :=
      Complex.transcendental_of_mul_exp_neg_isAlgebraic (hwx.symm ▸ hz_alg) (hwx.symm ▸ hz0)
    refine ⟨hw_tr, ?_⟩
    rw [Complex.evalAlgRatFunc_sum hw_tr]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Complex.evalAlgRatFunc_mul hw_tr, Complex.evalAlgRatFunc_C, Complex.evalAlgRatFunc_map_rat,
      ← kolbergisationComplex_comp_eq_evalRatFunc k hw1 (hwx.symm ▸ hz), hwx]
    simp [A', hk]
  have h0_not_mem : 0 ∉ RatFunc.exceptionalExponents g := by
    intro hmem
    obtain ⟨c, hc⟩ := RatFunc.zero_mem_exceptionalExponents_iff.mp hmem
    let L : ℂ → ℂ := fun z ↦ ∑ k ∈ s, A k * kolbergisationComplex k z
    have hL_an : AnalyticOnNhd ℂ L (Metric.ball 0 (Real.exp 1)⁻¹) := fun z hz ↦
      Finset.analyticAt_fun_sum s fun k _ ↦
        analyticAt_const.mul (analyticOnNhd_kolbergisationComplex k z hz)
    let seq : ℕ → ℂ := fun n ↦ ((n + 4 : ℕ) : ℂ)⁻¹
    have hlim : Tendsto seq atTop (𝓝 0) := by
      have hR : Tendsto (fun n : ℕ ↦ ((n + 4 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).comp (tendsto_add_atTop_nat 4)
      have hC := (Complex.continuous_ofReal.tendsto 0).comp hR
      rw [Complex.ofReal_zero] at hC
      exact hC.congr fun n ↦ by simp [seq]
    have hne : ∀ n : ℕ, seq n ≠ 0 := fun n ↦ inv_ne_zero (Nat.cast_ne_zero.mpr (by omega))
    have heq : ∀ n : ℕ, L (seq n) = (c : ℂ) := by
      intro n
      have hznorm : ‖seq n‖ < (Real.exp 1)⁻¹ := by
        rw [norm_inv, Complex.norm_natCast]
        have h4 : (3 : ℝ) < ((n + 4 : ℕ) : ℝ) := by exact_mod_cast (show 3 < n + 4 by omega)
        exact (inv_strictAnti₀ (by norm_num) h4).trans
          (by simpa only [one_div] using inv_three_lt_exp_neg_one)
      have hz_alg : IsAlgebraic ℚ (seq n) := by
        simpa [seq] using (isAlgebraic_natCast (R := ℚ) (A := ℂ) (n + 4)).inv
      have hstep := (heval_at (seq n) hz_alg (hne n) hznorm).2
      rw [hc, Complex.evalAlgRatFunc_C] at hstep
      exact hstep.symm
    have hL_const : Set.EqOn L (fun _ ↦ (c : ℂ)) (Metric.ball 0 (Real.exp 1)⁻¹) :=
      hL_an.eqOn_of_preconnected_of_frequently_eq analyticOnNhd_const
        (convex_ball (0 : ℂ) (Real.exp 1)⁻¹).isPreconnected
        (Metric.mem_ball_self (inv_pos.mpr (Real.exp_pos 1)))
        (frequently_eq_of_tendsto_ne hlim hne heq)
    let aL : ℕ → ℂ := fun n ↦ ∑ k ∈ s, A k * kolbergisationCoeffC k n
    have haL : ∀ r : ℝ, 0 ≤ r → r < (Real.exp 1)⁻¹ →
        Summable (fun n : ℕ ↦ ‖aL n‖ * r ^ n / (n.factorial : ℝ)) := by
      intro r hr0 hr
      have hsum_fin : Summable (fun n : ℕ ↦
          ∑ k ∈ s, (‖A k‖ * (‖kolbergisationCoeffC k n‖ * r ^ n / (n.factorial : ℝ)))) :=
        summable_sum fun k _ ↦ (summable_kolbergisationCoeffC k hr0 hr).mul_left ‖A k‖
      refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_) hsum_fin
      have htri : ‖aL n‖ ≤ ∑ k ∈ s, ‖A k‖ * ‖kolbergisationCoeffC k n‖ := by
        simpa only [norm_mul] using norm_sum_le s fun k ↦ A k * kolbergisationCoeffC k n
      calc ‖aL n‖ * r ^ n / (n.factorial : ℝ)
          ≤ (∑ k ∈ s, ‖A k‖ * ‖kolbergisationCoeffC k n‖) * r ^ n / (n.factorial : ℝ) := by
              gcongr
        _ = ∑ k ∈ s, ‖A k‖ * (‖kolbergisationCoeffC k n‖ * r ^ n / (n.factorial : ℝ)) := by
              rw [Finset.sum_mul, Finset.sum_div]
              refine Finset.sum_congr rfl fun k _ ↦ by ring
    have hpL := hasFPowerSeriesOnBall_expSeries_complex (inv_pos.mpr (Real.exp_pos 1)) haL
    have hL_eq : ∀ z ∈ Metric.ball (0 : ℂ) (Real.exp 1)⁻¹,
        (∑' n : ℕ, aL n * z ^ n / (n.factorial : ℂ)) = (c : ℂ) := by
      intro z hz
      rw [Metric.mem_ball, dist_zero_right] at hz
      have hLz : L z = (c : ℂ) := hL_const (by simpa [Metric.mem_ball, dist_zero_right] using hz)
      rw [← hLz]
      have hterm : ∀ k ∈ s, Summable (fun n : ℕ ↦
          A k * kolbergisationCoeffC k n * z ^ n / (n.factorial : ℂ)) := by
        intro k _
        refine Summable.of_norm ?_
        refine ((summable_kolbergisationCoeffC k (norm_nonneg z) hz).mul_left
          ‖A k‖).congr fun n ↦ ?_
        rw [norm_div, norm_mul, norm_mul, norm_pow, Complex.norm_natCast]; ring
      dsimp only [L, aL]
      have hrewrite :
          (fun n : ℕ ↦ (∑ k ∈ s, A k * kolbergisationCoeffC k n) * z ^ n / (n.factorial : ℂ)) =
            fun n : ℕ ↦ ∑ k ∈ s, A k * kolbergisationCoeffC k n * z ^ n / (n.factorial : ℂ) := by
        ext n; rw [Finset.sum_mul, Finset.sum_div]
      rw [hrewrite, Summable.tsum_finsetSum hterm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [kolbergisationComplex_eq_tsum_nat k hz, ← tsum_mul_left]
      refine tsum_congr fun n ↦ by ring
    have hp_const : HasFPowerSeriesAt (fun _ : ℂ ↦ (c : ℂ))
        (constFormalMultilinearSeries ℂ ℂ (c : ℂ)) 0 :=
      hasFPowerSeriesAt_const
    have hpL_const : HasFPowerSeriesAt (fun _ : ℂ ↦ (c : ℂ))
        (FormalMultilinearSeries.ofScalars ℂ (fun n ↦ aL n / (n.factorial : ℂ))) 0 := by
      refine hpL.hasFPowerSeriesAt.congr ?_
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (inv_pos.mpr (Real.exp_pos 1))] with z hz
      exact hL_eq z hz
    have hseries_eq := hpL_const.eq_formalMultilinearSeries hp_const
    have haL_zero : ∀ n : ℕ, 2 ≤ n → aL n = 0 := by
      intro n hn
      have hcoef := congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ ↦ p.coeff n) hseries_eq
      rw [FormalMultilinearSeries.coeff_ofScalars, FormalMultilinearSeries.coeff_eq_zero.mpr
        (constFormalMultilinearSeries_apply_of_ne_zero (by omega))] at hcoef
      exact (div_eq_zero_iff.mp hcoef).resolve_right
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
    obtain ⟨k₀, hk₀s, hk₀ne⟩ := hA_ne
    let M : ℤ := s.max' ⟨k₀, hk₀s⟩
    let Q : Polynomial ℂ := ∑ k ∈ s, Polynomial.C (A k) * Polynomial.X ^ (M - k).toNat
    have hQ_ne : Q ≠ 0 := by
      intro hQ0
      have hc0 : Q.coeff (M - k₀).toNat = 0 := by rw [hQ0, Polynomial.coeff_zero]
      have hcoeff : Q.coeff (M - k₀).toNat = A k₀ := by
        rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single k₀]
        · simp
        · intro k hks hne
          have hkM : k ≤ M := Finset.le_max' s k hks
          have hk₀M : k₀ ≤ M := Finset.le_max' s k₀ hk₀s
          rw [Polynomial.coeff_C_mul_X_pow]
          split_ifs with h
          · omega
          · rfl
        · intro h; exact absurd hk₀s h
      exact hk₀ne (hcoeff ▸ hc0)
    have hQ_eval : ∀ m : ℕ, Q.eval ((m + 2 : ℕ) : ℂ) = 0 := by
      intro m
      have ha0 := haL_zero (m + 2) (by omega)
      have hnotle : ¬ m + 2 ≤ 1 := by omega
      have hsum0 : ∑ k ∈ s, A k * ((m + 2 : ℕ) : ℂ) ^ (-k) = 0 := by
        have hfact : aL (m + 2) =
            ((((m + 2 : ℕ) : ℂ) - 1) * ((m + 2 : ℕ) : ℂ) ^ (((m + 2 : ℕ) : ℤ) - 2)) *
              ∑ k ∈ s, A k * ((m + 2 : ℕ) : ℂ) ^ (-k) := by
          dsimp only [aL]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp only [kolbergisationCoeffC_apply, hnotle, ↓reduceIte]
          have hm0 : ((m + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hzp : ((m + 2 : ℕ) : ℂ) ^ (((m + 2 : ℕ) : ℤ) - k - 2) =
              ((m + 2 : ℕ) : ℂ) ^ (((m + 2 : ℕ) : ℤ) - 2) * ((m + 2 : ℕ) : ℂ) ^ (-k) := by
            rw [← zpow_add₀ hm0]; congr 1; omega
          rw [hzp]; ring
        rw [hfact] at ha0
        have hpre : ((((m + 2 : ℕ) : ℂ) - 1) *
            ((m + 2 : ℕ) : ℂ) ^ (((m + 2 : ℕ) : ℤ) - 2)) ≠ 0 := by
          refine mul_ne_zero ?_ (zpow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega)))
          rw [show (((m + 2 : ℕ) : ℂ) - 1) = ((m + 1 : ℕ) : ℂ) by push_cast; ring]
          exact Nat.cast_ne_zero.mpr (by omega)
        exact (mul_eq_zero.mp ha0).resolve_left hpre
      have hQ_eq : Q.eval ((m + 2 : ℕ) : ℂ) =
          ((m + 2 : ℕ) : ℂ) ^ M * ∑ k ∈ s, A k * ((m + 2 : ℕ) : ℂ) ^ (-k) := by
        dsimp only [Q]
        rw [Polynomial.eval_finsetSum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hks ↦ ?_
        rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
        have hkM : k ≤ M := Finset.le_max' s k hks
        have hm0 : ((m + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [← zpow_natCast, show ((M - k).toNat : ℤ) = M + -k by omega, zpow_add₀ hm0]
        ring
      rw [hQ_eq, hsum0, mul_zero]
    let img : Finset ℂ := (Finset.range (Q.natDegree + 1)).image (fun m : ℕ ↦ ((m + 2 : ℕ) : ℂ))
    have hsub : img ⊆ Q.roots.toFinset := by
      intro z hz
      obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hz
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ_ne, Polynomial.IsRoot]
      exact hQ_eval m
    have hcard_img : img.card = Q.natDegree + 1 := by
      rw [Finset.card_image_of_injective _ (fun a b h ↦ by
        have := Nat.cast_injective (R := ℂ) h; omega), Finset.card_range]
    have hcard_le : Q.natDegree + 1 ≤ Q.natDegree := by
      calc Q.natDegree + 1 = img.card := hcard_img.symm
        _ ≤ Q.roots.toFinset.card := Finset.card_le_card hsub
        _ ≤ Q.roots.card := Multiset.toFinset_card_le Q.roots
        _ ≤ Q.natDegree := Polynomial.card_roots' Q
    omega
  obtain ⟨ht_tr, heval⟩ := heval_at x hx_alg hx0 hx
  rw [← heval]
  exact Complex.transcendental_evalAlgRatFunc h0_not_mem ht_tr

/-- **Kolbergisation transcendence theorem (linear combination form over $\mathbb{R}$)**:
for every nonzero finite linear combination $\sum_{k \in s} A_k K_k^{\mathcal{E}}(x)$ with real
algebraic coefficients $A_k$ and every real algebraic $x$ with $0 < |x| < e^{-1}$, the value is
transcendental over $\mathbb{Q}$. -/
theorem transcendental_sum_kolbergisation {s : Finset ℤ} {A : ℤ → ℝ}
    (hA_alg : ∀ k ∈ s, IsAlgebraic ℚ (A k)) (hA_ne : ∃ k ∈ s, A k ≠ 0)
    {x : ℝ} (hx_alg : IsAlgebraic ℚ x) (hx0 : x ≠ 0) (hx : |x| < (Real.exp 1)⁻¹) :
    Transcendental ℚ (∑ k ∈ s, A k * kolbergisation k x) := by
  intro halg
  have htrC := transcendental_sum_kolbergisationComplex (s := s) (A := fun k ↦ ((A k : ℝ) : ℂ))
    (fun k hk ↦ (hA_alg k hk).algebraMap (A := ℂ))
    (let ⟨k, hk, hne⟩ := hA_ne; ⟨k, hk, Complex.ofReal_ne_zero.mpr hne⟩)
    (hx_alg.algebraMap (A := ℂ)) (Complex.ofReal_ne_zero.mpr hx0)
    (by simpa [Complex.norm_real, Real.norm_eq_abs] using hx)
  have hcast : ((∑ k ∈ s, A k * kolbergisation k x : ℝ) : ℂ) =
      ∑ k ∈ s, ((A k : ℝ) : ℂ) * kolbergisationComplex k ((x : ℝ) : ℂ) := by
    simp [Complex.ofReal_sum, kolbergisationComplex_ofReal]
  exact htrC (hcast ▸ halg.algebraMap (A := ℂ))

private lemma sum_eq_poly_kolbergisationComplex (a : ℤ) (P : Polynomial ℂ) {x : ℂ}
    (hx : ‖x‖ < (Real.exp 1)⁻¹) :
    (∑ k ∈ P.support.image (fun i : ℕ ↦ (i : ℤ) - a - 2),
        P.coeff (k + a + 2).toNat * kolbergisationComplex k x) =
      ∑' n : ℕ, (((n + 2 : ℕ) : ℂ) - 1) * ((n + 2 : ℂ) ^ (((n + 2 : ℕ) : ℤ) + a)) *
        P.eval ((n + 2 : ℂ)⁻¹) * x ^ (n + 2) / ((n + 2).factorial : ℂ) := by
  let f : ℕ → ℤ := fun i ↦ (i : ℤ) - a - 2
  have hf_inj : Function.Injective f := fun i j h ↦ by dsimp only [f] at h; omega
  let s : Finset ℤ := P.support.image f
  let A : ℤ → ℂ := fun k ↦ P.coeff (k + a + 2).toNat
  change (∑ k ∈ s, A k * kolbergisationComplex k x) = _
  have hterm : ∀ k ∈ s, Summable (fun n : ℕ ↦
      A k * ((((n + 2 : ℕ) : ℂ) - 1) * ((n + 2 : ℂ) ^ (((n + 2 : ℕ) : ℤ) - k - 2)) *
        x ^ (n + 2) / ((n + 2).factorial : ℂ))) :=
    fun k _ ↦ (summable_kolbergisationTerm_complex k hx).mul_left (A k)
  have hlhs : (∑ k ∈ s, A k * kolbergisationComplex k x) =
      ∑' n : ℕ, ∑ k ∈ s, A k * ((((n + 2 : ℕ) : ℂ) - 1) *
        ((n + 2 : ℂ) ^ (((n + 2 : ℕ) : ℤ) - k - 2)) * x ^ (n + 2) /
        ((n + 2).factorial : ℂ)) := by
    rw [Summable.tsum_finsetSum hterm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [kolbergisationComplex_def, tsum_mul_left]
  rw [hlhs]
  refine tsum_congr fun n ↦ ?_
  rw [Finset.sum_image (fun i _ j _ h ↦ hf_inj h), Polynomial.eval_eq_sum,
    Polynomial.sum_def, Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hto : (f i + a + 2).toNat = i := by dsimp only [f]; omega
  have hn0 : (n + 2 : ℂ) ≠ 0 := by
    rw [show (n + 2 : ℂ) = ((n + 2 : ℕ) : ℂ) by push_cast; rfl]
    exact Nat.cast_ne_zero.mpr (by omega)
  have hpow : (n + 2 : ℂ) ^ (((n + 2 : ℕ) : ℤ) - f i - 2) =
      (n + 2 : ℂ) ^ (((n + 2 : ℕ) : ℤ) + a) * ((n + 2 : ℂ)⁻¹) ^ i := by
    rw [inv_pow, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ hn0]
    congr 1; dsimp only [f]; omega
  simp only [A, hto, hpow]; ring

/-- **Kolbergisation transcendence theorem (boxed polynomial form over $\mathbb{C}$)**:
for any $a \in \mathbb{Z}$, any nonzero polynomial $P \in \mathbb{C}[z]$ with algebraic
coefficients, and any algebraic $x \in \mathbb{C}$ with $0 < \|x\| < e^{-1}$,
$\sum_{n=2}^\infty (n - 1) n^{n+a} P(1 / n) x^n / n!$ is transcendental over $\mathbb{Q}$. -/
theorem transcendental_kolbergisation_poly_complex (a : ℤ) {P : Polynomial ℂ} (hP : P ≠ 0)
    (hP_alg : ∀ i : ℕ, IsAlgebraic ℚ (P.coeff i))
    {x : ℂ} (hx_alg : IsAlgebraic ℚ x) (hx0 : x ≠ 0) (hx : ‖x‖ < (Real.exp 1)⁻¹) :
    Transcendental ℚ (∑' n : ℕ, (((n + 2 : ℕ) : ℂ) - 1) *
      ((n + 2 : ℂ) ^ (((n + 2 : ℕ) : ℤ) + a)) * P.eval ((n + 2 : ℂ)⁻¹) *
      x ^ (n + 2) / ((n + 2).factorial : ℂ)) := by
  let s : Finset ℤ := P.support.image (fun i : ℕ ↦ (i : ℤ) - a - 2)
  let A : ℤ → ℂ := fun k ↦ P.coeff (k + a + 2).toNat
  have hA_alg : ∀ k ∈ s, IsAlgebraic ℚ (A k) := fun k _ ↦ hP_alg _
  have hA_ne : ∃ k ∈ s, A k ≠ 0 := by
    obtain ⟨i, hi⟩ := Polynomial.support_nonempty.mpr hP
    refine ⟨(i : ℤ) - a - 2, Finset.mem_image_of_mem _ hi, ?_⟩
    have hto : ((i : ℤ) - a - 2 + a + 2).toNat = i := by omega
    simpa [A, hto] using Polynomial.mem_support_iff.mp hi
  have htr := transcendental_sum_kolbergisationComplex hA_alg hA_ne hx_alg hx0 hx
  rwa [sum_eq_poly_kolbergisationComplex a P hx] at htr

/-- **Kolbergisation transcendence theorem (boxed polynomial form over $\mathbb{R}$)**:
for any $a \in \mathbb{Z}$, any nonzero polynomial $P \in \mathbb{R}[z]$ with real algebraic
coefficients, and any real algebraic $x$ with $0 < |x| < e^{-1}$,
$\sum_{n=2}^\infty (n - 1) n^{n+a} P(1 / n) x^n / n!$ is transcendental over $\mathbb{Q}$. -/
theorem transcendental_kolbergisation_poly_real (a : ℤ) {P : Polynomial ℝ} (hP : P ≠ 0)
    (hP_alg : ∀ i : ℕ, IsAlgebraic ℚ (P.coeff i))
    {x : ℝ} (hx_alg : IsAlgebraic ℚ x) (hx0 : x ≠ 0) (hx : |x| < (Real.exp 1)⁻¹) :
    Transcendental ℚ (∑' n : ℕ, (((n + 2 : ℕ) : ℝ) - 1) *
      ((n + 2 : ℝ) ^ (((n + 2 : ℕ) : ℤ) + a)) * P.eval ((n + 2 : ℝ)⁻¹) *
      x ^ (n + 2) / ((n + 2).factorial : ℝ)) := by
  intro halg
  have hPC : P.map (algebraMap ℝ ℂ) ≠ 0 := fun h0 ↦ hP
    (Polynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective (by simpa using h0))
  have hPC_alg : ∀ i : ℕ, IsAlgebraic ℚ ((P.map (algebraMap ℝ ℂ)).coeff i) := fun i ↦ by
    rw [Polynomial.coeff_map]
    exact (hP_alg i).algebraMap (A := ℂ)
  have htrC := transcendental_kolbergisation_poly_complex a hPC hPC_alg
    (hx_alg.algebraMap (A := ℂ)) (Complex.ofReal_ne_zero.mpr hx0)
    (by simpa [Complex.norm_real, Real.norm_eq_abs] using hx)
  have hcast : ((∑' n : ℕ, (((n + 2 : ℕ) : ℝ) - 1) *
      ((n + 2 : ℝ) ^ (((n + 2 : ℕ) : ℤ) + a)) * P.eval ((n + 2 : ℝ)⁻¹) *
      x ^ (n + 2) / ((n + 2).factorial : ℝ) : ℝ) : ℂ) =
      ∑' n : ℕ, (((n + 2 : ℕ) : ℂ) - 1) * ((n + 2 : ℂ) ^ (((n + 2 : ℕ) : ℤ) + a)) *
        (P.map (algebraMap ℝ ℂ)).eval ((n + 2 : ℂ)⁻¹) *
        ((x : ℝ) : ℂ) ^ (n + 2) / ((n + 2).factorial : ℂ) := by
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun n ↦ ?_
    have heval : ((P.eval ((n + 2 : ℝ)⁻¹) : ℝ) : ℂ) =
        (P.map (algebraMap ℝ ℂ)).eval ((n + 2 : ℂ)⁻¹) := by
      rw [Polynomial.eval_map, ← Polynomial.eval₂_id (p := P)]
      simpa [RingHom.comp_id] using
        Polynomial.hom_eval₂ P (RingHom.id ℝ) (algebraMap ℝ ℂ) ((n + 2 : ℝ)⁻¹)
    push_cast [← heval]; rfl
  exact htrC (hcast ▸ halg.algebraMap (A := ℂ))

/-- **Errata witness for the `+k` exponent sign**: the variant
$K_k^+(x) = \sum_{n=2}^\infty (n - 1) n^{n + k - 2} x^n / n!$ violates the quatuor differential
equation `(1k)` ($x (K_{k+1}^+)'(x) = K_k^+(x)$) on $(0, e^{-1})$. -/
theorem not_mul_deriv_kolbergisation_plus_sign :
    let Kplus : ℤ → ℝ → ℝ := fun k x ↦
      ∑' n : ℕ, (((n + 2 : ℕ) : ℝ) - 1) * ((n + 2 : ℝ) ^ (((n + 2 : ℕ) : ℤ) + k - 2)) *
        x ^ (n + 2) / ((n + 2).factorial : ℝ)
    ¬ ∀ k : ℤ, ∀ x ∈ Set.Ioo (0 : ℝ) (Real.exp 1)⁻¹,
      x * deriv (Kplus (k + 1)) x = Kplus k x := by
  intro Kplus h
  have h14 : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) (Real.exp 1)⁻¹ :=
    ⟨by norm_num, (by norm_num : (1 / 4 : ℝ) < 1 / 3).trans inv_three_lt_exp_neg_one⟩
  have hKeq : ∀ k : ℤ, Kplus k = kolbergisation (-k) := by
    intro k; ext x
    dsimp only [Kplus]; rw [kolbergisation_def]
    refine tsum_congr fun n ↦ ?_
    simp only [sub_neg_eq_add]
  have h0 := h 0 (1 / 4) h14
  rw [zero_add, hKeq 1, hKeq 0, neg_zero] at h0
  have h1k := mul_deriv_kolbergisation_succ (-2) (x := (1 / 4 : ℝ))
    (by rw [abs_of_pos h14.1]; exact h14.2)
  rw [show (-2 : ℤ) + 1 = -1 by omega, h0] at h1k
  have hlt : kolbergisation 0 (1 / 4) < kolbergisation (-2) (1 / 4) := by
    rw [kolbergisation_def, kolbergisation_def]
    refine Summable.tsum_lt_tsum_of_nonneg (i := 0) (fun n ↦ ?_) (fun n ↦ ?_) ?_
      (summable_kolbergisationTerm (-2) (by rw [abs_of_pos h14.1]; exact h14.2))
    · have hsub : (0 : ℝ) ≤ (((n + 2 : ℕ) : ℝ) - 1) := by
        have : (1 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n + 2 by omega)
        linarith
      positivity
    · have hn1 : (1 : ℝ) ≤ (n + 2 : ℝ) := by linarith
      have hpow : (n + 2 : ℝ) ^ (((n + 2 : ℕ) : ℤ) - 0 - 2) ≤
          (n + 2 : ℝ) ^ (((n + 2 : ℕ) : ℤ) - (-2) - 2) :=
        zpow_le_zpow_right₀ hn1 (by omega)
      have hsub : (0 : ℝ) ≤ (((n + 2 : ℕ) : ℝ) - 1) := by
        have : (1 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n + 2 by omega)
        linarith
      gcongr
    · norm_num
  linarith

/-- **Errata witness for vanishing coefficients**: when all coefficients $A_k$ vanish, the
algebraic linear combination $\sum_{k \in s} A_k K_k^{\mathcal{E}}(x) = 0$ is algebraic rather
than transcendental even for algebraic $x$ with $0 < |x| < e^{-1}$. -/
theorem not_transcendental_sum_kolbergisation_zero :
    let s : Finset ℤ := {0}
    let A : ℤ → ℝ := fun _ ↦ 0
    let x : ℝ := 1 / 4
    IsAlgebraic ℚ x ∧ x ≠ 0 ∧ |x| < (Real.exp 1)⁻¹ ∧ (∀ k ∈ s, IsAlgebraic ℚ (A k)) ∧
      IsAlgebraic ℚ (∑ k ∈ s, A k * kolbergisation k x) ∧
      ¬ Transcendental ℚ (∑ k ∈ s, A k * kolbergisation k x) := by
  dsimp only
  refine ⟨?_, by norm_num, ?_, fun _ _ ↦ isAlgebraic_zero, by simp [isAlgebraic_zero],
    by simp [Transcendental, isAlgebraic_zero]⟩
  · simpa using (isAlgebraic_ratCast (R := ℚ) (A := ℝ) (1 / 4 : ℚ))
  · rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    exact (by norm_num : (1 / 4 : ℝ) < 1 / 3).trans inv_three_lt_exp_neg_one

private lemma poly_from_finset_ne_zero_and_alg {K : Type*} [Field K] [Algebra ℚ K]
    {s : Finset ℤ} (hs : s.Nonempty) {A : ℤ → K}
    (hA_alg : ∀ k ∈ s, IsAlgebraic ℚ (A k)) (hA_ne : ∃ k ∈ s, A k ≠ 0) :
    let m : ℤ := s.min' hs
    let P : Polynomial K := ∑ k ∈ s, Polynomial.C (A k) * Polynomial.X ^ (k - m).toNat
    P ≠ 0 ∧ ∀ i : ℕ, IsAlgebraic ℚ (P.coeff i) := by
  classical
  intro m P
  refine ⟨?_, ?_⟩
  · obtain ⟨k₀, hk₀s, hk₀ne⟩ := hA_ne
    intro hP0
    have hc0 : P.coeff (k₀ - m).toNat = 0 := by rw [hP0, Polynomial.coeff_zero]
    have hcoeff : P.coeff (k₀ - m).toNat = A k₀ := by
      rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single k₀]
      · simp
      · intro k hks hne
        have hmk : m ≤ k := Finset.min'_le s k hks
        have hmk₀ : m ≤ k₀ := Finset.min'_le s k₀ hk₀s
        rw [Polynomial.coeff_C_mul_X_pow]
        split_ifs with h
        · omega
        · rfl
      · intro h; exact absurd hk₀s h
    exact hk₀ne (hcoeff ▸ hc0)
  · intro i
    rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_induction _ (fun z : K ↦ IsAlgebraic ℚ z)
      (fun _ _ hz₁ hz₂ ↦ hz₁.add hz₂) isAlgebraic_zero fun k hks ↦ ?_
    rw [Polynomial.coeff_C_mul_X_pow]
    split_ifs
    · exact hA_alg k hks
    · exact isAlgebraic_zero

/-- **Polynomial series representation of Kolbergisation combinations over $\mathbb{C}$**:
every nonzero finite linear combination $\sum_{k \in s} A_k K_k^{\mathcal{E}}(x)$ with
algebraic coefficients $A_k$ equals $\sum_{n=2}^\infty (n - 1) n^{n+a} P(1 / n) x^n / n!$
on $\|x\| < e^{-1}$ for some $a \in \mathbb{Z}$ and nonzero polynomial $P \in \mathbb{C}[z]$
with algebraic coefficients. -/
theorem exists_poly_eq_sum_kolbergisationComplex {s : Finset ℤ} {A : ℤ → ℂ}
    (hA_alg : ∀ k ∈ s, IsAlgebraic ℚ (A k)) (hA_ne : ∃ k ∈ s, A k ≠ 0) :
    ∃ (a : ℤ) (P : Polynomial ℂ), P ≠ 0 ∧ (∀ i : ℕ, IsAlgebraic ℚ (P.coeff i)) ∧
      ∀ {x : ℂ}, ‖x‖ < (Real.exp 1)⁻¹ →
        (∑ k ∈ s, A k * kolbergisationComplex k x) =
          ∑' n : ℕ, (((n + 2 : ℕ) : ℂ) - 1) * ((n + 2 : ℂ) ^ (((n + 2 : ℕ) : ℤ) + a)) *
            P.eval ((n + 2 : ℂ)⁻¹) * x ^ (n + 2) / ((n + 2).factorial : ℂ) := by
  have hs : s.Nonempty := let ⟨k₀, hk₀s, _⟩ := hA_ne; ⟨k₀, hk₀s⟩
  let m : ℤ := s.min' hs
  let a : ℤ := -m - 2
  let P : Polynomial ℂ := ∑ k ∈ s, Polynomial.C (A k) * Polynomial.X ^ (k - m).toNat
  obtain ⟨hP_ne, hP_alg⟩ := poly_from_finset_ne_zero_and_alg hs hA_alg hA_ne
  refine ⟨a, P, hP_ne, hP_alg, fun {x} hx ↦ ?_⟩
  have hterm : ∀ k ∈ s, Summable (fun n : ℕ ↦
      A k * ((((n + 2 : ℕ) : ℂ) - 1) * ((n + 2 : ℂ) ^ (((n + 2 : ℕ) : ℤ) - k - 2)) *
        x ^ (n + 2) / ((n + 2).factorial : ℂ))) :=
    fun k _ ↦ (summable_kolbergisationTerm_complex k hx).mul_left (A k)
  have hlhs : (∑ k ∈ s, A k * kolbergisationComplex k x) =
      ∑' n : ℕ, ∑ k ∈ s, A k * ((((n + 2 : ℕ) : ℂ) - 1) *
        ((n + 2 : ℂ) ^ (((n + 2 : ℕ) : ℤ) - k - 2)) * x ^ (n + 2) /
        ((n + 2).factorial : ℂ)) := by
    rw [Summable.tsum_finsetSum hterm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [kolbergisationComplex_def, tsum_mul_left]
  rw [hlhs]
  refine tsum_congr fun n ↦ ?_
  dsimp only [P]
  rw [Polynomial.eval_finsetSum, Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
  refine Finset.sum_congr rfl fun k hks ↦ ?_
  have hmk : m ≤ k := Finset.min'_le s k hks
  have hn0 : (n + 2 : ℂ) ≠ 0 := by
    rw [show (n + 2 : ℂ) = ((n + 2 : ℕ) : ℂ) by push_cast; rfl]
    exact Nat.cast_ne_zero.mpr (by omega)
  have hpow : (n + 2 : ℂ) ^ (((n + 2 : ℕ) : ℤ) - k - 2) =
      (n + 2 : ℂ) ^ (((n + 2 : ℕ) : ℤ) + a) * ((n + 2 : ℂ)⁻¹) ^ (k - m).toNat := by
    rw [inv_pow, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ hn0]
    congr 1; dsimp only [a]; omega
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    hpow]
  ring

/-- **Polynomial series representation of Kolbergisation combinations over $\mathbb{R}$**:
every nonzero finite linear combination $\sum_{k \in s} A_k K_k^{\mathcal{E}}(x)$ with real
algebraic coefficients $A_k$ equals $\sum_{n=2}^\infty (n - 1) n^{n+a} P(1 / n) x^n / n!$
on $|x| < e^{-1}$ for some $a \in \mathbb{Z}$ and nonzero polynomial $P \in \mathbb{R}[z]$
with real algebraic coefficients. -/
theorem exists_poly_eq_sum_kolbergisation {s : Finset ℤ} {A : ℤ → ℝ}
    (hA_alg : ∀ k ∈ s, IsAlgebraic ℚ (A k)) (hA_ne : ∃ k ∈ s, A k ≠ 0) :
    ∃ (a : ℤ) (P : Polynomial ℝ), P ≠ 0 ∧ (∀ i : ℕ, IsAlgebraic ℚ (P.coeff i)) ∧
      ∀ {x : ℝ}, |x| < (Real.exp 1)⁻¹ →
        (∑ k ∈ s, A k * kolbergisation k x) =
          ∑' n : ℕ, (((n + 2 : ℕ) : ℝ) - 1) * ((n + 2 : ℝ) ^ (((n + 2 : ℕ) : ℤ) + a)) *
            P.eval ((n + 2 : ℝ)⁻¹) * x ^ (n + 2) / ((n + 2).factorial : ℝ) := by
  have hs : s.Nonempty := let ⟨k₀, hk₀s, _⟩ := hA_ne; ⟨k₀, hk₀s⟩
  let m : ℤ := s.min' hs
  let a : ℤ := -m - 2
  let P : Polynomial ℝ := ∑ k ∈ s, Polynomial.C (A k) * Polynomial.X ^ (k - m).toNat
  obtain ⟨hP_ne, hP_alg⟩ := poly_from_finset_ne_zero_and_alg hs hA_alg hA_ne
  refine ⟨a, P, hP_ne, hP_alg, fun {x} hx ↦ ?_⟩
  have hterm : ∀ k ∈ s, Summable (fun n : ℕ ↦
      A k * ((((n + 2 : ℕ) : ℝ) - 1) * ((n + 2 : ℝ) ^ (((n + 2 : ℕ) : ℤ) - k - 2)) *
        x ^ (n + 2) / ((n + 2).factorial : ℝ))) :=
    fun k _ ↦ (summable_kolbergisationTerm k hx).mul_left (A k)
  have hlhs : (∑ k ∈ s, A k * kolbergisation k x) =
      ∑' n : ℕ, ∑ k ∈ s, A k * ((((n + 2 : ℕ) : ℝ) - 1) *
        ((n + 2 : ℝ) ^ (((n + 2 : ℕ) : ℤ) - k - 2)) * x ^ (n + 2) /
        ((n + 2).factorial : ℝ)) := by
    rw [Summable.tsum_finsetSum hterm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [kolbergisation_def, tsum_mul_left]
  rw [hlhs]
  refine tsum_congr fun n ↦ ?_
  dsimp only [P]
  rw [Polynomial.eval_finsetSum, Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
  refine Finset.sum_congr rfl fun k hks ↦ ?_
  have hmk : m ≤ k := Finset.min'_le s k hks
  have hn0 : (n + 2 : ℝ) ≠ 0 := by
    rw [show (n + 2 : ℝ) = ((n + 2 : ℕ) : ℝ) by push_cast; rfl]
    exact Nat.cast_ne_zero.mpr (by omega)
  have hpow : (n + 2 : ℝ) ^ (((n + 2 : ℕ) : ℤ) - k - 2) =
      (n + 2 : ℝ) ^ (((n + 2 : ℕ) : ℤ) + a) * ((n + 2 : ℝ)⁻¹) ^ (k - m).toNat := by
    rw [inv_pow, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ hn0]
    congr 1; dsimp only [a]; omega
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    hpow]
  ring

/-- **Linear-combination representation of Kolbergisation polynomial series over $\mathbb{C}$**:
for every $a \in \mathbb{Z}$ and nonzero polynomial $P \in \mathbb{C}[z]$ with algebraic
coefficients, the series $\sum_{n=2}^\infty (n - 1) n^{n+a} P(1 / n) x^n / n!$ equals a nonzero
finite algebraic linear combination $\sum_{k \in s} A_k K_k^{\mathcal{E}}(x)$ on
$\|x\| < e^{-1}$. -/
theorem exists_sum_eq_poly_kolbergisationComplex (a : ℤ) {P : Polynomial ℂ} (hP : P ≠ 0)
    (hP_alg : ∀ i : ℕ, IsAlgebraic ℚ (P.coeff i)) :
    ∃ (s : Finset ℤ) (A : ℤ → ℂ), (∀ k ∈ s, IsAlgebraic ℚ (A k)) ∧ (∃ k ∈ s, A k ≠ 0) ∧
      ∀ {x : ℂ}, ‖x‖ < (Real.exp 1)⁻¹ →
        (∑' n : ℕ, (((n + 2 : ℕ) : ℂ) - 1) * ((n + 2 : ℂ) ^ (((n + 2 : ℕ) : ℤ) + a)) *
          P.eval ((n + 2 : ℂ)⁻¹) * x ^ (n + 2) / ((n + 2).factorial : ℂ)) =
          ∑ k ∈ s, A k * kolbergisationComplex k x := by
  let s : Finset ℤ := P.support.image (fun i : ℕ ↦ (i : ℤ) - a - 2)
  let A : ℤ → ℂ := fun k ↦ P.coeff (k + a + 2).toNat
  refine ⟨s, A, fun k _ ↦ hP_alg _, ?_, fun {x} hx ↦
    (sum_eq_poly_kolbergisationComplex a P hx).symm⟩
  obtain ⟨i, hi⟩ := Polynomial.support_nonempty.mpr hP
  refine ⟨(i : ℤ) - a - 2, Finset.mem_image_of_mem _ hi, ?_⟩
  have hto : ((i : ℤ) - a - 2 + a + 2).toNat = i := by omega
  simpa [A, hto] using Polynomial.mem_support_iff.mp hi

/-- **Linear-combination representation of Kolbergisation polynomial series over $\mathbb{R}$**:
for every $a \in \mathbb{Z}$ and nonzero polynomial $P \in \mathbb{R}[z]$ with real algebraic
coefficients, the series $\sum_{n=2}^\infty (n - 1) n^{n+a} P(1 / n) x^n / n!$ equals a nonzero
finite real algebraic linear combination $\sum_{k \in s} A_k K_k^{\mathcal{E}}(x)$ on
$|x| < e^{-1}$. -/
theorem exists_sum_eq_poly_kolbergisation (a : ℤ) {P : Polynomial ℝ} (hP : P ≠ 0)
    (hP_alg : ∀ i : ℕ, IsAlgebraic ℚ (P.coeff i)) :
    ∃ (s : Finset ℤ) (A : ℤ → ℝ), (∀ k ∈ s, IsAlgebraic ℚ (A k)) ∧ (∃ k ∈ s, A k ≠ 0) ∧
      ∀ {x : ℝ}, |x| < (Real.exp 1)⁻¹ →
        (∑' n : ℕ, (((n + 2 : ℕ) : ℝ) - 1) * ((n + 2 : ℝ) ^ (((n + 2 : ℕ) : ℤ) + a)) *
          P.eval ((n + 2 : ℝ)⁻¹) * x ^ (n + 2) / ((n + 2).factorial : ℝ)) =
          ∑ k ∈ s, A k * kolbergisation k x := by
  let s : Finset ℤ := P.support.image (fun i : ℕ ↦ (i : ℤ) - a - 2)
  let A : ℤ → ℝ := fun k ↦ P.coeff (k + a + 2).toNat
  refine ⟨s, A, fun k _ ↦ hP_alg _, ?_, fun {x} hx ↦ ?_⟩
  · obtain ⟨i, hi⟩ := Polynomial.support_nonempty.mpr hP
    refine ⟨(i : ℤ) - a - 2, Finset.mem_image_of_mem _ hi, ?_⟩
    have hto : ((i : ℤ) - a - 2 + a + 2).toNat = i := by omega
    simpa [A, hto] using Polynomial.mem_support_iff.mp hi
  · apply Complex.ofReal_injective
    have hxC : ‖(x : ℂ)‖ < (Real.exp 1)⁻¹ := by
      simpa [Complex.norm_real, Real.norm_eq_abs] using hx
    have hsumC := sum_eq_poly_kolbergisationComplex a (P.map (algebraMap ℝ ℂ)) hxC
    have hsupp : (P.map (algebraMap ℝ ℂ)).support = P.support :=
      Polynomial.support_map_of_injective P Complex.ofReal_injective
    have hcast_lhs : ((∑' n : ℕ, (((n + 2 : ℕ) : ℝ) - 1) *
        ((n + 2 : ℝ) ^ (((n + 2 : ℕ) : ℤ) + a)) * P.eval ((n + 2 : ℝ)⁻¹) *
        x ^ (n + 2) / ((n + 2).factorial : ℝ) : ℝ) : ℂ) =
        ∑' n : ℕ, (((n + 2 : ℕ) : ℂ) - 1) * ((n + 2 : ℂ) ^ (((n + 2 : ℕ) : ℤ) + a)) *
          (P.map (algebraMap ℝ ℂ)).eval ((n + 2 : ℂ)⁻¹) *
          ((x : ℝ) : ℂ) ^ (n + 2) / ((n + 2).factorial : ℂ) := by
      rw [Complex.ofReal_tsum]
      refine tsum_congr fun n ↦ ?_
      have heval : ((P.eval ((n + 2 : ℝ)⁻¹) : ℝ) : ℂ) =
          (P.map (algebraMap ℝ ℂ)).eval ((n + 2 : ℂ)⁻¹) := by
        rw [Polynomial.eval_map, ← Polynomial.eval₂_id (p := P)]
        simpa [RingHom.comp_id] using
          Polynomial.hom_eval₂ P (RingHom.id ℝ) (algebraMap ℝ ℂ) ((n + 2 : ℝ)⁻¹)
      push_cast [← heval]; rfl
    have hcast_rhs : ((∑ k ∈ s, A k * kolbergisation k x : ℝ) : ℂ) =
        ∑ k ∈ (P.map (algebraMap ℝ ℂ)).support.image (fun i : ℕ ↦ (i : ℤ) - a - 2),
          (P.map (algebraMap ℝ ℂ)).coeff (k + a + 2).toNat *
            kolbergisationComplex k (x : ℂ) := by
      rw [hsupp]
      simp [s, A, Complex.ofReal_sum, kolbergisationComplex_ofReal]
    exact hcast_lhs.trans (hsumC.symm.trans hcast_rhs.symm)

/-- **Positive joint-hypothesis witness for Kolbergisation transcendence**: for $s = \{0, 1\}$,
$A_0 = 1$, $A_1 = 2$, and $x = 1 / 4$, all hypotheses of `transcendental_sum_kolbergisation`
hold jointly and $K_0^{\mathcal{E}}(1/4) + 2 K_1^{\mathcal{E}}(1/4)$ is transcendental over
$\mathbb{Q}$. -/
theorem exists_transcendental_kolbergisation :
    let s : Finset ℤ := {0, 1}
    let A : ℤ → ℝ := fun k ↦ if k = 0 then (1 : ℝ) else 2
    let x : ℝ := 1 / 4
    (∀ k ∈ s, IsAlgebraic ℚ (A k)) ∧ (∃ k ∈ s, A k ≠ 0) ∧
      IsAlgebraic ℚ x ∧ x ≠ 0 ∧ |x| < (Real.exp 1)⁻¹ ∧
      Transcendental ℚ (∑ k ∈ s, A k * kolbergisation k x) := by
  intro s A x
  have hA_alg : ∀ k ∈ s, IsAlgebraic ℚ (A k) := by
    intro k hk
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl
    · simpa [A] using isAlgebraic_one
    · simpa [A] using (isAlgebraic_natCast (R := ℚ) (A := ℝ) 2)
  have hA_ne : ∃ k ∈ s, A k ≠ 0 := ⟨0, by simp [s], by simp [A]⟩
  have hx_alg : IsAlgebraic ℚ x := by
    simpa [x] using (isAlgebraic_ratCast (R := ℚ) (A := ℝ) (1 / 4 : ℚ))
  have hx0 : x ≠ 0 := by norm_num [x]
  have hx : |x| < (Real.exp 1)⁻¹ := by
    rw [abs_of_pos (by norm_num [x] : (0 : ℝ) < x)]
    exact (by norm_num [x] : x < 1 / 3).trans inv_three_lt_exp_neg_one
  exact ⟨hA_alg, hA_ne, hx_alg, hx0, hx,
    transcendental_sum_kolbergisation hA_alg hA_ne hx_alg hx0 hx⟩

/-- **Positive joint-hypothesis witness for Kolbergisation polynomial transcendence**: for
$a = 1$, $P(z) = z + 1$, and $x = 1 / 4$, all hypotheses of
`transcendental_kolbergisation_poly_real` hold jointly and
$\sum_{n=2}^\infty (n - 1) n^{n+1} (1/n + 1) (1/4)^n / n!$ is transcendental over $\mathbb{Q}$. -/
theorem exists_transcendental_kolbergisation_poly :
    (Polynomial.X + (1 : Polynomial ℝ)) ≠ 0 ∧
      (∀ i : ℕ, IsAlgebraic ℚ ((Polynomial.X + (1 : Polynomial ℝ)).coeff i)) ∧
      IsAlgebraic ℚ (1 / 4 : ℝ) ∧ (1 / 4 : ℝ) ≠ 0 ∧ |(1 / 4 : ℝ)| < (Real.exp 1)⁻¹ ∧
      Transcendental ℚ (∑' n : ℕ, (((n + 2 : ℕ) : ℝ) - 1) *
        ((n + 2 : ℝ) ^ (((n + 2 : ℕ) : ℤ) + 1)) *
        (Polynomial.X + (1 : Polynomial ℝ)).eval ((n + 2 : ℝ)⁻¹) *
        (1 / 4 : ℝ) ^ (n + 2) / ((n + 2).factorial : ℝ)) := by
  have hP : (Polynomial.X + (1 : Polynomial ℝ)) ≠ 0 := Polynomial.X_add_C_ne_zero 1
  have hP_alg : ∀ i : ℕ, IsAlgebraic ℚ ((Polynomial.X + (1 : Polynomial ℝ)).coeff i) := by
    intro i
    rw [Polynomial.coeff_add, Polynomial.coeff_X, Polynomial.coeff_one]
    exact IsAlgebraic.add (by split_ifs <;> simp [isAlgebraic_zero, isAlgebraic_one])
      (by split_ifs <;> simp [isAlgebraic_zero, isAlgebraic_one])
  have hx_alg : IsAlgebraic ℚ (1 / 4 : ℝ) := by
    simpa using (isAlgebraic_ratCast (R := ℚ) (A := ℝ) (1 / 4 : ℚ))
  have hx0 : (1 / 4 : ℝ) ≠ 0 := by norm_num
  have hx : |(1 / 4 : ℝ)| < (Real.exp 1)⁻¹ := by
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    exact (by norm_num : (1 / 4 : ℝ) < 1 / 3).trans inv_three_lt_exp_neg_one
  exact ⟨hP, hP_alg, hx_alg, hx0, hx,
    transcendental_kolbergisation_poly_real 1 hP hP_alg hx_alg hx0 hx⟩

end KolbergisationTheorem

end Papers.arxiv_2103_13307

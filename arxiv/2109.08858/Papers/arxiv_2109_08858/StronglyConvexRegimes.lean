module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiyuan Wei, Bin Gu, Heng Huang, "An
   Accelerated Variance-Reduced Conditional Gradient Sliding Algorithm for First-order and
   Zeroth-order Optimization", arXiv:2109.08858 (v1), https://arxiv.org/abs/2109.08858. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_08858.StronglyConvexEpochs

/-!
# Strongly Convex ARCS: Warm-Up and Large-Sample Convergence Regimes

Formalizes the warm-up bounds (`Theorem 13`, ``), large-sample geometric
bounds (`Theorem 14`, ``), and matching `Theorem 7` (``)
branches for first-order and zeroth-order strongly convex `ARCS` (`arXiv:2109.08858v1`) under
standard Lean axioms.

## Source correspondence & errata

* `main.tex:404-444` (`Theorem 7`, ``): `arcs_theorem2a_zo_thm2`,
  `arcs_theorem2b_zo_thm2`.
* `main.tex:1227-1324` (`Theorem 13`, ``): `arcs_theorem2a_fo_lyapunov`,
  `arcs_theorem2a_fo`, `arcs_theorem2a_zo_lyapunov_sharp`, `arcs_theorem2a_zo`. Erratum
  (`main.tex:1252, 1292`): unweighted inner sum repaired via `θ_t = Γ_{t-1}` and `T_s / W_s`.
* `main.tex:1326-1473` (`Theorem 14`, ``): `arcs_theorem2b_fo`,
  `arcs_theorem2b_zo_sharp_of_gamma_ge`, `arcs_theorem2b_zo_sharp`, `arcs_theorem2b_zo`. Erratum
  (`main.tex:1431`): `(1 + τ * γ_s / 2) ^ T_{s0} ≥ 5 / 4` can fail near `n = 5L/(4τ)`, repaired
  via `c = 1/2` (`5/4 ≤ Γ_{T_{s0}}`) and `c = 1/10` + quadratic binomial expansion otherwise.
-/

public section

noncomputable section

namespace Papers.arxiv_2109_08858

open MeasureTheory NumericalAnalysis Optimization Set TauCeti
open scoped ENNReal RealInnerProductSpace

section Helpers

private lemma avg_sq_nonneg {E : Type*} [NormedAddCommGroup E] (n T : ℕ)
    (φ : (Fin T → Fin n) → E) :
    0 ≤ ((n ^ T : ℕ) : ℝ)⁻¹ * ∑ σ : Fin T → Fin n, ‖φ σ‖ ^ 2 :=
  mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Nonnegativity of `∫ ω, ‖φ ω‖ ^ 2 ∂arcsMeasure T n S`. -/
lemma integral_arcsMeasure_sq_nonneg {E : Type*} [NormedAddCommGroup E]
    (T : ℕ → ℕ) (n S : ℕ) (φ : ArcsTape T n S → E) :
    0 ≤ ∫ ω, ‖φ ω‖ ^ 2 ∂arcsMeasure T n S := by
  rw [integral_arcsMeasure_eq_avg]
  exact mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Nonnegativity of expected objective gap when all `arcsRun` iterates remain feasible. -/
lemma integral_arcsMeasure_obj_nonneg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {C : Set E} {D τ : ℝ} {n : ℕ} (sched : ArcsSchedule)
    (g : Fin n → E → E) {x0 xTil0 xStar : E} (f : Fin n → E → ℝ)
    (hmin : IsMinOn (finiteSumObj f) C xStar) (S : ℕ)
    (hmem : ∀ ω : ArcsTape sched.T n S, (arcsRun C D τ sched g x0 xTil0 S ω).2 ∈ C) :
    0 ≤ ∫ ω, (finiteSumObj f (arcsRun C D τ sched g x0 xTil0 S ω).2 - finiteSumObj f xStar)
      ∂arcsMeasure sched.T n S := by
  rw [integral_arcsMeasure_eq_avg]
  exact mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun ω _ ↦ sub_nonneg.2 (hmin (hmem ω)))

/-- Drops the nonnegative squared-norm term from a Lyapunov inequality under `arcsMeasure`. -/
lemma obj_le_of_lyap {E : Type*} [NormedAddCommGroup E]
    {T : ℕ → ℕ} {n S : ℕ} {c : ℝ} (hc : 0 ≤ c) {F : ArcsTape T n S → ℝ}
    {φ : ArcsTape T n S → E} {B : ℝ}
    (h : (∫ ω, F ω ∂arcsMeasure T n S) + c * (∫ ω, ‖φ ω‖ ^ 2 ∂arcsMeasure T n S) ≤ B) :
    ∫ ω, F ω ∂arcsMeasure T n S ≤ B :=
  by linarith [mul_nonneg hc (integral_arcsMeasure_sq_nonneg T n S φ)]

/-- Feasibility invariant for `stronglyConvexFOSchedule` across `S` epochs. -/
lemma scFOSchedule_arcsRun_mem {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {C : Set E} {D : ℝ} (hC : HasBoundedDiam C D) {n : ℕ} {L τ D0 : ℝ} (hn : 0 < n) (hL : 0 < L)
    (hτ : 0 < τ) (hD0 : 0 ≤ D0) (g : Fin n → E → E) {x0 xTil0 : E} (hx0 : x0 ∈ C)
    (hxTil0 : xTil0 ∈ C) (S : ℕ) (ω : ArcsTape (stronglyConvexFOSchedule n L τ D0).T n S) :
    (arcsRun C D τ (stronglyConvexFOSchedule n L τ D0) g x0 xTil0 S ω).1 ∈ C ∧
      (arcsRun C D τ (stronglyConvexFOSchedule n L τ D0) g x0 xTil0 S ω).2 ∈ C :=
  have hv := fun r ↦ stronglyConvexFOSchedule_valid hn hL hτ hD0 r
  arcsRun_mem hC τ _ g hx0 hxTil0 (fun r _ ↦ (hv r).2.1.le)
    (fun r _ ↦ by rw [(hv r).2.2.2.2.1]; norm_num) (fun r _ ↦ (hv r).2.2.2.2.2.2.1)
    (fun r _ t _ ↦ ((hv r).2.2.2.2.2.2.2.2.2.1 t).le) (fun r _ ↦ (hv r).2.2.2.2.2.2.2.2.2.2) ω

/-- Feasibility invariant for `stronglyConvexZOSchedule` across `S` epochs. -/
lemma scZOSchedule_arcsRun_mem {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {C : Set E} {D : ℝ} (hC : HasBoundedDiam C D) {n : ℕ} {L τ D0 : ℝ} (hn : 0 < n) (hL : 0 < L)
    (hτ : 0 < τ) (hD0 : 0 ≤ D0) (g : Fin n → E → E) {x0 xTil0 : E} (hx0 : x0 ∈ C)
    (hxTil0 : xTil0 ∈ C) (S : ℕ) (ω : ArcsTape (stronglyConvexZOSchedule n L τ D0).T n S) :
    (arcsRun C D τ (stronglyConvexZOSchedule n L τ D0) g x0 xTil0 S ω).1 ∈ C ∧
      (arcsRun C D τ (stronglyConvexZOSchedule n L τ D0) g x0 xTil0 S ω).2 ∈ C :=
  have hv := fun r ↦ stronglyConvexZOSchedule_valid hn hL hτ hD0 r
  arcsRun_mem hC τ _ g hx0 hxTil0 (fun r _ ↦ (hv r).2.1.le)
    (fun r _ ↦ by rw [(hv r).2.2.2.2.1]; norm_num) (fun r _ ↦ (hv r).2.2.2.2.2.2.1)
    (fun r _ t _ ↦ ((hv r).2.2.2.2.2.2.2.2.2.1 t).le) (fun r _ ↦ (hv r).2.2.2.2.2.2.2.2.2.2) ω

private lemma scAlpha_half {n : ℕ} {ς : ℝ} (hς : 0 < ς) {s : ℕ}
    (hs : s ≤ epochThreshold n ∨ (epochThreshold n < s ∧ ς ≤ (n : ℝ))) :
    scArcsAlpha n ς s = 1 / 2 :=
  hs.elim scArcsAlpha_of_le fun h ↦ scArcsAlpha_of_gt_ge h.1 hς h.2

/-- Lifts a pointwise-in-epoch Lyapunov inequality to `arcsMeasure` expectations at epoch `s`. -/
lemma integral_arcsRun_lyapunov_succ {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (C : Set E) (D τ : ℝ) (sched : ArcsSchedule) {n : ℕ} (hn : 0 < n)
    (gradComp : Fin n → E → E) (x0 xTil0 xStar : E) (f : Fin n → E → ℝ) (s : ℕ) (hs : 1 ≤ s)
    (a1 b1 a2 b2 err : ℝ)
    (hpt : ∀ ωPrev : ArcsTape sched.T n (s - 1),
      let prev := arcsRun C D τ sched gradComp x0 xTil0 (s - 1) ωPrev
      a1 * (((n ^ sched.T s : ℕ) : ℝ)⁻¹ * ∑ σ : Fin (sched.T s) → Fin n,
          (finiteSumObj f (arcsEpoch C D τ sched s gradComp prev.1 prev.2 σ).2 -
            finiteSumObj f xStar)) + b1 * (((n ^ sched.T s : ℕ) : ℝ)⁻¹ *
          ∑ σ : Fin (sched.T s) → Fin n,
            ‖(arcsEpoch C D τ sched s gradComp prev.1 prev.2 σ).1 - xStar‖ ^ 2) ≤
        a2 * (finiteSumObj f prev.2 - finiteSumObj f xStar) + b2 * ‖prev.1 - xStar‖ ^ 2 + err) :
    a1 * (∫ ω, (finiteSumObj f (arcsRun C D τ sched gradComp x0 xTil0 s ω).2 -
          finiteSumObj f xStar) ∂arcsMeasure sched.T n s) +
      b1 * (∫ ω, ‖(arcsRun C D τ sched gradComp x0 xTil0 s ω).1 - xStar‖ ^ 2
        ∂arcsMeasure sched.T n s) ≤
      a2 * (∫ ω, (finiteSumObj f (arcsRun C D τ sched gradComp x0 xTil0 (s - 1) ω).2 -
            finiteSumObj f xStar) ∂arcsMeasure sched.T n (s - 1)) +
        b2 * (∫ ω, ‖(arcsRun C D τ sched gradComp x0 xTil0 (s - 1) ω).1 - xStar‖ ^ 2
          ∂arcsMeasure sched.T n (s - 1)) + err := by
  have hsucF := integral_arcsMeasure_succ C D τ sched gradComp x0 xTil0 (s - 1)
    (fun p ↦ finiteSumObj f p.2 - finiteSumObj f xStar)
  have hsucX := integral_arcsMeasure_succ C D τ sched gradComp x0 xTil0 (s - 1)
    (fun p ↦ ‖p.1 - xStar‖ ^ 2)
  rw [Nat.sub_add_cancel hs] at hsucF hsucX; rw [hsucF, hsucX]
  have hmono := integral_arcsMeasure_mono hpt; simp only [integral_arcsMeasure_eq_avg] at hmono ⊢
  have hM : (Fintype.card (ArcsTape sched.T n (s - 1)) : ℝ) ≠ 0 :=
    (Nat.cast_pos.2 (@Fintype.card_pos _ _ ⟨fun _ _ ↦ ⟨0, hn⟩⟩)).ne'
  have hN : ((n ^ sched.T s : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (pow_ne_zero _ hn.ne')
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at hmono ⊢; change _ ≤ _ at hmono
  refine (le_of_eq ?_).trans (hmono.trans (le_of_eq ?_)) <;> field_simp [hM, hN]

private lemma sum_Icc_one_eq_sum_range (f : ℕ → ℝ) (T : ℕ) :
    ∑ t ∈ Finset.Icc 1 T, f t = ∑ k ∈ Finset.range T, f (k + 1) := by
  induction T with
  | zero => simp
  | succ T ih => rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ T + 1), Finset.sum_range_succ, ih]

/-- Weighted geometric inner-loop epoch descent inequality over `Fin (sched.T s) → Fin n`. -/
lemma arcs_epoch_weighted_sum_descent {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {C : Set E} {D τ : ℝ} (hC : HasBoundedDiam C D) {n : ℕ} (hn : 0 < n)
    {f : Fin n → E → ℝ} (hconv : ∀ i : Fin n, ConvexOn ℝ univ (f i)) (sched : ArcsSchedule)
    (s : ℕ) (hα : 0 ≤ sched.α s) (hp : 0 ≤ sched.p s) (h1αp : 0 ≤ 1 - sched.α s - sched.p s)
    (hθ_nn : ∀ t ∈ Finset.Icc 1 (sched.T s), 0 ≤ sched.θ s t)
    (hθ_pos : 0 < ∑ t ∈ Finset.Icc 1 (sched.T s), sched.θ s t) {ηs : ℝ}
    (hη : ∀ t ∈ Finset.Icc 1 (sched.T s), sched.η s t = ηs) (gradComp : Fin n → E → E)
    {xPrevEpoch xTilPrev xStar : E} (hxPrev : xPrevEpoch ∈ C) (hxTil : xTilPrev ∈ C)
    (hmin : IsMinOn (finiteSumObj f) C xStar) {ρ A B err : ℝ} (hρ : 0 ≤ ρ) (hA : 0 ≤ A)
    (hθ_le : ∀ t ∈ Finset.Icc 1 (sched.T s), sched.θ s t ≤ (1 + ρ) ^ (t - 1))
    (hpw : ∀ {xPrev xBarPrev : E}, xPrev ∈ C → xBarPrev ∈ C →
      A * ((n : ℝ)⁻¹ * ∑ i : Fin n, (finiteSumObj f (arcsInnerStep C D τ (sched.γ s)
        (sched.α s) (sched.p s) ηs gradComp xTilPrev i xPrev xBarPrev).2 - finiteSumObj f xStar))
        + (1 + ρ) / 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖xStar - (arcsInnerStep C D τ (sched.γ s)
          (sched.α s) (sched.p s) ηs gradComp xTilPrev i xPrev xBarPrev).1‖ ^ 2) ≤
        B * (finiteSumObj f xTilPrev - finiteSumObj f xStar) + 1 / 2 * ‖xStar - xPrev‖ ^ 2 + err) :
    let Γ : ℕ → ℝ := fun r ↦ (1 + ρ) ^ r
    let Ww : ℝ := ∑ t ∈ Finset.Icc 1 (sched.T s), Γ (t - 1)
    let Wθ : ℝ := ∑ t ∈ Finset.Icc 1 (sched.T s), sched.θ s t
    A * Wθ * (((n ^ sched.T s : ℕ) : ℝ)⁻¹ * ∑ σ : Fin (sched.T s) → Fin n,
        (finiteSumObj f (arcsEpoch C D τ sched s gradComp xPrevEpoch xTilPrev σ).2 -
          finiteSumObj f xStar)) + (1 / 2) * Γ (sched.T s) * (((n ^ sched.T s : ℕ) : ℝ)⁻¹ *
        ∑ σ : Fin (sched.T s) → Fin n,
          ‖(arcsEpoch C D τ sched s gradComp xPrevEpoch xTilPrev σ).1 - xStar‖ ^ 2) ≤
      B * Ww * (finiteSumObj f xTilPrev - finiteSumObj f xStar) +
        (1 / 2) * ‖xPrevEpoch - xStar‖ ^ 2 + Ww * err := by
  dsimp only; let Γ : ℕ → ℝ := fun r ↦ (1 + ρ) ^ r
  let Ww : ℝ := ∑ t ∈ Finset.Icc 1 (sched.T s), Γ (t - 1)
  let Wθ : ℝ := ∑ t ∈ Finset.Icc 1 (sched.T s), sched.θ s t
  let avgF : ℕ → ℝ := fun r ↦ ((n ^ sched.T s : ℕ) : ℝ)⁻¹ * ∑ σ : Fin (sched.T s) → Fin n,
    (finiteSumObj f (arcsInner C D τ sched s gradComp xPrevEpoch xTilPrev σ r).2 -
      finiteSumObj f xStar)
  let avgX : ℕ → ℝ := fun r ↦ ((n ^ sched.T s : ℕ) : ℝ)⁻¹ * ∑ σ : Fin (sched.T s) → Fin n,
    ‖xStar - (arcsInner C D τ sched s gradComp xPrevEpoch xTilPrev σ r).1‖ ^ 2
  have hnT_ne : ((n ^ sched.T s : ℕ) : ℝ) ≠ 0 := by positivity
  have hcard : (Fintype.card (Fin (sched.T s) → Fin n) : ℝ) = ((n ^ sched.T s : ℕ) : ℝ) := by simp
  have hweighted : ∀ k ∈ Finset.range (sched.T s),
      A * (Γ k * avgF (k + 1)) + (1 / 2) * (Γ (k + 1) * avgX (k + 1)) ≤
        B * Γ k * (finiteSumObj f xTilPrev - finiteSumObj f xStar) +
          (1 / 2) * (Γ k * avgX k) + Γ k * err := fun k hk ↦ by
    have hk' : k < sched.T s := Finset.mem_range.1 hk
    have hsum := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ (_ : σ ∈ Finset.univ) ↦
      have hm := arcsInner_mem hC τ sched s hα hp h1αp gradComp hxPrev hxTil σ k
      hpw hm.1 hm.2) (inv_nonneg.2 (Nat.cast_nonneg (n ^ sched.T s)))
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      hcard] at hsum
    have hstep : A * avgF (k + 1) + (1 + ρ) / 2 * avgX (k + 1) ≤
        B * (finiteSumObj f xTilPrev - finiteSumObj f xStar) + (1 / 2) * avgX k + err := by
      dsimp only [avgF, avgX]
      rw [arcsInner_avg_step_eq C D τ sched s hn gradComp xPrevEpoch xTilPrev hk'
          (fun p ↦ finiteSumObj f p.2 - finiteSumObj f xStar),
        arcsInner_avg_step_eq C D τ sched s hn gradComp xPrevEpoch xTilPrev hk'
          (fun p ↦ ‖xStar - p.1‖ ^ 2), hη (k + 1) (Finset.mem_Icc.2 ⟨by omega, hk'⟩)]
      simp only [← Finset.mul_sum] at hsum ⊢
      refine (le_of_eq (by ring)).trans (hsum.trans (le_of_eq ?_)); field_simp [hnT_ne]
    have hmul := mul_le_mul_of_nonneg_left hstep (by dsimp only [Γ]; positivity : 0 ≤ Γ k)
    have hΓsucc : Γ (k + 1) = Γ k * (1 + ρ) := by dsimp only [Γ]; rw [pow_succ]
    rw [hΓsucc]
    exact (le_of_eq (by ring)).trans (hmul.trans (le_of_eq (by ring)))
  have hsum_range := Finset.sum_le_sum hweighted
  have hIcc_eq : ∑ k ∈ Finset.range (sched.T s), Γ k = Ww := by
    dsimp only [Ww]; rw [sum_Icc_one_eq_sum_range]; exact Finset.sum_congr rfl fun _ _ ↦ by simp
  have hsum_F : ∑ k ∈ Finset.range (sched.T s), Γ k * avgF (k + 1) =
      ∑ t ∈ Finset.Icc 1 (sched.T s), Γ (t - 1) * avgF t := by
    rw [sum_Icc_one_eq_sum_range]; exact Finset.sum_congr rfl fun _ _ ↦ by simp
  have havgX0 : Γ 0 * avgX 0 = ‖xPrevEpoch - xStar‖ ^ 2 := by
    simp only [Γ, pow_zero, one_mul, avgX, arcsInner_zero, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, hcard, ← mul_assoc, inv_mul_cancel₀ hnT_ne, norm_sub_rev]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hsum_F] at hsum_range
  have hB_sum : ∑ k ∈ Finset.range (sched.T s),
      B * Γ k * (finiteSumObj f xTilPrev - finiteSumObj f xStar) =
      B * Ww * (finiteSumObj f xTilPrev - finiteSumObj f xStar) := by
    rw [← Finset.sum_mul, ← Finset.mul_sum, hIcc_eq]
  have hE_sum : ∑ k ∈ Finset.range (sched.T s), Γ k * err = Ww * err := by
    rw [← Finset.sum_mul, hIcc_eq]
  have hdiff_X : (1 / 2) * (Γ (sched.T s) * avgX (sched.T s)) - (1 / 2) * ‖xPrevEpoch - xStar‖ ^ 2 =
      (1 / 2) * ∑ k ∈ Finset.range (sched.T s), Γ (k + 1) * avgX (k + 1) -
        (1 / 2) * ∑ k ∈ Finset.range (sched.T s), Γ k * avgX k := by
    rw [← mul_sub, ← mul_sub, ← Finset.sum_sub_distrib,
      Finset.sum_range_sub (fun k ↦ Γ k * avgX k) (sched.T s), havgX0]
  have hjensen : Wθ * (((n ^ sched.T s : ℕ) : ℝ)⁻¹ * ∑ σ : Fin (sched.T s) → Fin n,
        (finiteSumObj f (arcsEpoch C D τ sched s gradComp xPrevEpoch xTilPrev σ).2 -
          finiteSumObj f xStar)) ≤ ∑ t ∈ Finset.Icc 1 (sched.T s), sched.θ s t * avgF t := by
    have hpt : ∀ σ : Fin (sched.T s) → Fin n,
        Wθ * (finiteSumObj f (arcsEpoch C D τ sched s gradComp xPrevEpoch xTilPrev σ).2 -
            finiteSumObj f xStar) ≤ ∑ t ∈ Finset.Icc 1 (sched.T s), sched.θ s t *
          (finiteSumObj f (arcsInner C D τ sched s gradComp xPrevEpoch xTilPrev σ t).2 -
            finiteSumObj f xStar) := fun σ ↦ by
      have hm := mul_le_mul_of_nonneg_left (finiteSumObj_arcsEpoch_snd_le hconv C D τ sched s
        hθ_nn hθ_pos gradComp xPrevEpoch xTilPrev σ) hθ_pos.le
      rw [← mul_assoc, mul_inv_cancel₀ hθ_pos.ne', one_mul] at hm
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]; dsimp only [Wθ] at hm ⊢
      linarith
    have hsum_σ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ (_ : σ ∈ Finset.univ) ↦
      hpt σ) (inv_nonneg.2 (Nat.cast_nonneg (n ^ sched.T s)))
    refine (le_of_eq (by rw [← Finset.mul_sum]; ring)).trans (hsum_σ.trans (le_of_eq ?_))
    rw [Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ ↦ by dsimp only [avgF]; rw [← Finset.mul_sum, mul_left_comm]
  have hθ_le_Γ : ∑ t ∈ Finset.Icc 1 (sched.T s), sched.θ s t * avgF t ≤
      ∑ t ∈ Finset.Icc 1 (sched.T s), Γ (t - 1) * avgF t :=
    Finset.sum_le_sum fun t ht ↦ mul_le_mul_of_nonneg_right (hθ_le t ht)
      (mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (Finset.sum_nonneg fun σ _ ↦
        sub_nonneg.2 (hmin (arcsInner_mem hC τ sched s hα hp h1αp gradComp hxPrev hxTil σ t).2)))
  have havgF_mul := mul_le_mul_of_nonneg_left (hjensen.trans hθ_le_Γ) hA
  have hX_eq : avgX (sched.T s) = ((n ^ sched.T s : ℕ) : ℝ)⁻¹ * ∑ σ : Fin (sched.T s) → Fin n,
      ‖(arcsEpoch C D τ sched s gradComp xPrevEpoch xTilPrev σ).1 - xStar‖ ^ 2 :=
    congrArg (((n ^ sched.T s : ℕ) : ℝ)⁻¹ * ·)
      (Finset.sum_congr rfl fun σ _ ↦ by rw [arcsEpoch_fst, norm_sub_rev])
  rw [← hX_eq]; linarith

/-- Upper and lower bounds on `∑_{t=1}^T (1 + a)^{t-1}` for `0 ≤ a`. -/
lemma sum_Icc_one_add_pow_bounds {a : ℝ} (ha : 0 ≤ a) (T : ℕ) :
    (T : ℝ) ≤ ∑ t ∈ Finset.Icc 1 T, (1 + a) ^ (t - 1) ∧
      ∑ t ∈ Finset.Icc 1 T, (1 + a) ^ (t - 1) ≤ (T : ℝ) * (1 + a) ^ T :=
  ⟨by simpa only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one] using
    Finset.sum_le_sum fun t (_ : t ∈ Finset.Icc 1 T) ↦ one_le_pow₀ (by linarith : 1 ≤ 1 + a),
  by simpa only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] using
    Finset.sum_le_sum fun t (ht : t ∈ Finset.Icc 1 T) ↦ pow_le_pow_right₀
      (by linarith : 1 ≤ 1 + a) (by have := (Finset.mem_Icc.1 ht).2; omega : t - 1 ≤ T)⟩

private lemma weighted_epoch_scale_le {T W ΓT A B avgFe avgXe F0 X0 err0 err : ℝ}
    (hT : 0 < T) (hTW : T ≤ W) (hWT : W ≤ T * ΓT) (hX1 : 0 ≤ avgXe) (hX0 : 0 ≤ X0)
    (hdesc : A * W * avgFe + 1 / 2 * ΓT * avgXe ≤ B * W * F0 + 1 / 2 * X0 + W * err0)
    (herr : T * err0 = err) : T * A * avgFe + 1 / 2 * avgXe ≤ T * B * F0 + 1 / 2 * X0 + err := by
  have hW : 0 < W := hT.trans_le hTW
  have hmul := mul_le_mul_of_nonneg_left hdesc (div_nonneg hT.le hW.le)
  have h1 : 1 ≤ T / W * ΓT := by rw [div_mul_eq_mul_div, one_le_div hW]; exact hWT
  have hL := mul_le_mul_of_nonneg_right h1 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) hX1)
  have hR := mul_le_mul_of_nonneg_right ((div_le_one hW).2 hTW)
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) hX0)
  simp only [mul_add] at hmul
  rw [show T / W * (A * W * avgFe) = T * A * avgFe by field_simp [hW.ne'],
    show T / W * (B * W * F0) = T * B * F0 by field_simp [hW.ne'],
    show T / W * (W * err0) = err by rw [← herr]; field_simp [hW.ne']] at hmul; linarith

private lemma large_n_contraction_step {A B Wθ Ww ΓT avgFe avgXe F0 X0 err0 err : ℝ}
    (hA : 0 < A) (hB : A = 2 * B) (hWw : 0 < Ww) (hWθ : (5 / 8 : ℝ) * Ww ≤ Wθ)
    (hΓ : (5 / 4 : ℝ) ≤ ΓT) (hFe : 0 ≤ avgFe) (hXe : 0 ≤ avgXe)
    (hdesc : A * Wθ * avgFe + 1 / 2 * ΓT * avgXe ≤ B * Ww * F0 + 1 / 2 * X0 + Ww * err0)
    (herr : 8 / (5 * A) * err0 = err) :
    avgFe + 1 / (A * Ww) * avgXe ≤ (4 / 5 : ℝ) * (F0 + 1 / (A * Ww) * X0) + err := by
  subst hB; have hB_pos : 0 < B := by linarith
  have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hWθ hA.le) hFe
  have h2 := mul_le_mul_of_nonneg_right hΓ (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) hXe)
  have hlhs : (5 / 4 : ℝ) * (B * Ww * avgFe + 1 / 2 * avgXe) ≤
      (2 * B) * Wθ * avgFe + 1 / 2 * ΓT * avgXe := by
    linarith [show (2 * B) * ((5 / 8 : ℝ) * Ww) * avgFe = (5 / 4 : ℝ) * (B * Ww * avgFe) by ring]
  have hmul := mul_le_mul_of_nonneg_left (hlhs.trans hdesc) (by positivity : 0 ≤ 4 / (5 * B * Ww))
  simp only [mul_add] at hmul
  rw [show 4 / (5 * B * Ww) * ((5 / 4 : ℝ) * (B * Ww * avgFe)) +
      4 / (5 * B * Ww) * ((5 / 4 : ℝ) * (1 / 2 * avgXe)) = avgFe + 1 / (2 * B * Ww) * avgXe by
      field_simp [hB_pos.ne', hWw.ne'],
    show 4 / (5 * B * Ww) * (B * Ww * F0) + 4 / (5 * B * Ww) * (1 / 2 * X0) =
      (4 / 5 : ℝ) * (F0 + 1 / (2 * B * Ww) * X0) by field_simp [hB_pos.ne', hWw.ne'],
    show 4 / (5 * B * Ww) * (Ww * err0) = err by
      rw [← herr]; field_simp [hB_pos.ne', hWw.ne']; ring] at hmul; exact hmul

private lemma one_add_mul_add_sq_le_pow {a : ℝ} (ha : 0 ≤ a) (k : ℕ) :
    1 + (k : ℝ) * a + (k : ℝ) * ((k : ℝ) - 1) / 2 * a ^ 2 ≤ (1 + a) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep := mul_le_mul_of_nonneg_right ih (by linarith : 0 ≤ 1 + a); rw [← pow_succ] at hstep
    have hdiff : (1 + (k : ℝ) * a + (k : ℝ) * ((k : ℝ) - 1) / 2 * a ^ 2) * (1 + a) -
        (1 + ((k + 1 : ℕ) : ℝ) * a + ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - 1) / 2 * a ^ 2) =
        (k : ℝ) * ((k : ℝ) - 1) / 2 * a ^ 3 := by push_cast; ring
    have hnn : 0 ≤ (k : ℝ) * ((k : ℝ) - 1) / 2 * a ^ 3 := by
      rcases k with _ | k; · simp
      · have : (0 : ℝ) ≤ (((k + 1 : ℕ) : ℝ) - 1) := by push_cast; linarith
        positivity
    linarith

/-- Bernoulli inequality `1 + k * a ≤ (1 + a) ^ k` for `0 ≤ a`. -/
lemma one_add_mul_le_pow_self {a : ℝ} (ha : 0 ≤ a) (k : ℕ) :
    1 + (k : ℝ) * a ≤ (1 + a) ^ k :=
  have hq : 0 ≤ (k : ℝ) * ((k : ℝ) - 1) / 2 * a ^ 2 := by
    rcases k with _ | k; · simp
    · have : (0 : ℝ) ≤ (((k + 1 : ℕ) : ℝ) - 1) := by push_cast; linarith
      positivity
  by linarith [one_add_mul_add_sq_le_pow ha k]

/-- Closed form `∑_{s=1}^S 2^{s-1} = 2^S - 1` for `1 ≤ S`. -/
lemma sum_Icc_two_pow_sub_one {S : ℕ} (hS : 1 ≤ S) :
    ∑ s ∈ Finset.Icc 1 S, (2 : ℝ) ^ (s - 1) = (2 : ℝ) ^ S - 1 := by
  induction S with
  | zero => omega
  | succ S ih =>
    by_cases h0 : S = 0; · subst h0; norm_num
    · rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ S + 1), Nat.add_sub_cancel, ih (by omega),
        pow_succ]; ring

private lemma sc_warmup_lyapunov_of_epoch {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {C : Set E} {D τ : ℝ} (sched : ArcsSchedule) {n : ℕ} (hn : 0 < n)
    {L k D0 ρ Ezo : ℝ} (hL : 0 < L) (hk1 : 1 ≤ k) (hD0 : 0 ≤ D0) (hρ : 0 ≤ ρ) (hEzo : 0 ≤ Ezo)
    (g : Fin n → E → E) (f : Fin n → E → ℝ) {x0 xTil0 xStar : E} {S : ℕ} (hS1 : 1 ≤ S)
    (hS0 : S ≤ epochThreshold n) (hT : ∀ s, 1 ≤ s → s ≤ S → sched.T s = scArcsT n s)
    (h0 : 2 / (k * L) * (finiteSumObj f xTil0 - finiteSumObj f xStar) +
        1 / 2 * ‖x0 - xStar‖ ^ 2 = D0 / (2 * k * L))
    (hdesc : ∀ s, 1 ≤ s → s ≤ S → ∀ ωPrev : ArcsTape sched.T n (s - 1),
      let prev := arcsRun C D τ sched g x0 xTil0 (s - 1) ωPrev
      let Γ : ℕ → ℝ := fun r ↦ (1 + ρ) ^ r
      let W : ℝ := ∑ t ∈ Finset.Icc 1 (sched.T s), Γ (t - 1)
      (4 / (k * L)) * W * (((n ^ sched.T s : ℕ) : ℝ)⁻¹ * ∑ σ : Fin (sched.T s) → Fin n,
          (finiteSumObj f (arcsEpoch C D τ sched s g prev.1 prev.2 σ).2 - finiteSumObj f xStar)) +
        (1 / 2) * Γ (sched.T s) * (((n ^ sched.T s : ℕ) : ℝ)⁻¹ * ∑ σ : Fin (sched.T s) → Fin n,
          ‖(arcsEpoch C D τ sched s g prev.1 prev.2 σ).1 - xStar‖ ^ 2) ≤
        (2 / (k * L)) * W * (finiteSumObj f prev.2 - finiteSumObj f xStar) +
          (1 / 2) * ‖prev.1 - xStar‖ ^ 2 + W * (D0 / ((s : ℝ) * (scArcsT n s : ℝ) * L) + Ezo)) :
    (∫ ω, (finiteSumObj f (arcsRun C D τ sched g x0 xTil0 S ω).2 - finiteSumObj f xStar)
        ∂arcsMeasure sched.T n S) + k * L / (8 * (scArcsT n S : ℝ)) *
        (∫ ω, ‖(arcsRun C D τ sched g x0 xTil0 S ω).1 - xStar‖ ^ 2 ∂arcsMeasure sched.T n S) ≤
      k * D0 * (Real.log S + 2) / 2 ^ (S + 1) + k * L / 2 * Ezo := by
  have hk0 : k ≠ 0 := by linarith
  let EF : ℕ → ℝ := fun s ↦ ∫ ω, (finiteSumObj f (arcsRun C D τ sched g x0 xTil0 s ω).2 -
    finiteSumObj f xStar) ∂arcsMeasure sched.T n s
  let EX : ℕ → ℝ := fun s ↦
    ∫ ω, ‖(arcsRun C D τ sched g x0 xTil0 s ω).1 - xStar‖ ^ 2 ∂arcsMeasure sched.T n s
  have hstep_s : ∀ s, 1 ≤ s → s ≤ S →
      4 * (scArcsT n s : ℝ) / (k * L) * EF s + 1 / 2 * EX s ≤
        2 * (scArcsT n s : ℝ) / (k * L) * EF (s - 1) + 1 / 2 * EX (s - 1) +
          (D0 / ((s : ℝ) * L) + (scArcsT n s : ℝ) * Ezo) := fun s hs1 hsS ↦
    integral_arcsRun_lyapunov_succ C D τ sched hn g x0 xTil0 xStar f s hs1
      (4 * (scArcsT n s : ℝ) / (k * L)) (1 / 2) (2 * (scArcsT n s : ℝ) / (k * L)) (1 / 2)
      (D0 / ((s : ℝ) * L) + (scArcsT n s : ℝ) * Ezo) fun ωPrev ↦ by
      dsimp only; have hTs_eq : (sched.T s : ℝ) = (scArcsT n s : ℝ) := by rw [hT s hs1 hsS]
      have hTs_pos : (0 : ℝ) < (sched.T s : ℝ) :=
        Nat.cast_pos.2 (by rw [hT s hs1 hsS]; exact scArcsT_pos n s)
      have hbnds := sum_Icc_one_add_pow_bounds hρ (sched.T s)
      have hs_ne : (s : ℝ) ≠ 0 := (Nat.cast_pos.2 hs1).ne'
      have hT0_ne : (scArcsT n s : ℝ) ≠ 0 := by rw [← hTs_eq]; exact hTs_pos.ne'
      have herr : (sched.T s : ℝ) * (D0 / ((s : ℝ) * (scArcsT n s : ℝ) * L) + Ezo) =
          D0 / ((s : ℝ) * L) + (scArcsT n s : ℝ) * Ezo := by
        rw [hTs_eq]; field_simp [hL.ne', hs_ne, hT0_ne]
      have hsc := weighted_epoch_scale_le (err := D0 / ((s : ℝ) * L) + (scArcsT n s : ℝ) * Ezo)
        hTs_pos hbnds.1 hbnds.2 (avg_sq_nonneg _ _ _) (sq_nonneg _) (hdesc s hs1 hsS ωPrev) herr
      refine (le_of_eq ?_).trans (hsc.trans (le_of_eq ?_)) <;> (rw [hTs_eq]; ring)
  have hsum : ∀ r : ℕ, 1 ≤ r → r ≤ S → 4 * (scArcsT n r : ℝ) / (k * L) * EF r + 1 / 2 * EX r ≤
      D0 / (2 * k * L) + ∑ s ∈ Finset.Icc 1 r, D0 / ((s : ℝ) * L) +
        (∑ s ∈ Finset.Icc 1 r, (scArcsT n s : ℝ)) * Ezo := by
    intro r; induction r with
    | zero => intro h; omega
    | succ r ih =>
      intro _ hrS; rcases Nat.eq_zero_or_pos r with rfl | hrpos
      · have hs := hstep_s 1 le_rfl hrS
        have hT1 : (scArcsT n 1 : ℝ) = 1 := by
          rw [scArcsT_of_le (epochThreshold_pos n), Nat.sub_self, pow_zero, Nat.cast_one]
        have h0' : 2 / (k * L) * EF 0 + 1 / 2 * EX 0 = D0 / (2 * k * L) := by
          dsimp only [EF, EX]; rw [integral_arcsMeasure_zero C D τ sched g x0 xTil0
            (fun p ↦ finiteSumObj f p.2 - finiteSumObj f xStar), integral_arcsMeasure_zero C D τ
            sched g x0 xTil0 (fun p ↦ ‖p.1 - xStar‖ ^ 2)]; exact h0
        rw [Nat.sub_self, hT1] at hs
        rw [Nat.zero_add, Finset.Icc_self, Finset.sum_singleton, Finset.sum_singleton, hT1]
        simp only [Nat.cast_one, one_mul, mul_one] at hs h0' ⊢; linarith
      · have hprev := ih hrpos (by omega); have hs := hstep_s (r + 1) (by omega) hrS
        have hTm : 2 * (scArcsT n r : ℝ) = (scArcsT n (r + 1) : ℝ) := by
          rw [scArcsT_of_le (by omega : r ≤ epochThreshold n), scArcsT_of_le
            (by omega : r + 1 ≤ epochThreshold n), Nat.add_sub_cancel, show r = (r - 1) + 1 by
            omega, pow_succ']; push_cast; ring
        rw [Nat.add_sub_cancel, show 2 * (scArcsT n (r + 1) : ℝ) / (k * L) =
          4 * (scArcsT n r : ℝ) / (k * L) by rw [← hTm]; ring] at hs
        rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ r + 1),
          Finset.sum_Icc_succ_top (by omega : 1 ≤ r + 1)]; linarith
  have hTS : (scArcsT n S : ℝ) = (2 : ℝ) ^ (S - 1) := by rw [scArcsT_of_le hS0]; push_cast; rfl
  have hTS_pos : 0 < (scArcsT n S : ℝ) := by rw [hTS]; positivity
  have hscale_pos : 0 < k * L / (4 * (scArcsT n S : ℝ)) := by positivity
  have hmul := mul_le_mul_of_nonneg_left (hsum S hS1 le_rfl) hscale_pos.le
  have h2S : (2 : ℝ) ^ (S + 1) = 4 * (scArcsT n S : ℝ) := by
    rw [hTS, show S + 1 = (S - 1) + 2 by omega, pow_add]; ring
  have hD0_eq : k * L / (4 * (scArcsT n S : ℝ)) * (D0 / (2 * k * L)) = D0 / 2 ^ (S + 2) := by
    rw [pow_succ', h2S]; field_simp [hL.ne', hTS_pos.ne', hk0]
  have hharm : k * L / (4 * (scArcsT n S : ℝ)) * ∑ s ∈ Finset.Icc 1 S, D0 / ((s : ℝ) * L) ≤
      k * D0 * (Real.log S + 1) / 2 ^ (S + 1) := by
    have heq : k * L / (4 * (scArcsT n S : ℝ)) * ∑ s ∈ Finset.Icc 1 S, D0 / ((s : ℝ) * L) =
        (k * D0 / 2 ^ (S + 1)) * ∑ s ∈ Finset.Icc 1 S, (s : ℝ)⁻¹ := by
      rw [h2S, Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hs_ne : (s : ℝ) ≠ 0 := (Nat.cast_pos.2 (Finset.mem_Icc.1 hs).1).ne'
      field_simp [hL.ne', hTS_pos.ne', hs_ne]
    rw [heq, show k * D0 * (Real.log S + 1) / 2 ^ (S + 1) =
      (k * D0 / 2 ^ (S + 1)) * (Real.log S + 1) by ring]
    exact mul_le_mul_of_nonneg_left (harmonic_sum_Icc_le_log_add_one hS1) (by positivity)
  have hTsum : ∑ s ∈ Finset.Icc 1 S, (scArcsT n s : ℝ) ≤ 2 * (scArcsT n S : ℝ) := by
    rw [show ∑ s ∈ Finset.Icc 1 S, (scArcsT n s : ℝ) = ∑ s ∈ Finset.Icc 1 S, (2 : ℝ) ^ (s - 1)
        from Finset.sum_congr rfl fun s hs ↦ by
          rw [scArcsT_of_le ((Finset.mem_Icc.1 hs).2.trans hS0)]; push_cast; rfl,
      sum_Icc_two_pow_sub_one hS1,
      show (2 : ℝ) ^ S = 2 * (scArcsT n S : ℝ) by rw [hTS, ← pow_succ', Nat.sub_add_cancel hS1]]
    linarith
  have hE : k * L / (4 * (scArcsT n S : ℝ)) * ((∑ s ∈ Finset.Icc 1 S, (scArcsT n s : ℝ)) * Ezo) ≤
      k * L / 2 * Ezo := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hTsum hEzo)
    hscale_pos.le).trans_eq (by field_simp [hTS_pos.ne']; ring)
  have h12 : D0 / 2 ^ (S + 2) ≤ k * D0 / 2 ^ (S + 1) :=
    calc D0 / 2 ^ (S + 2) = (1 / 2 : ℝ) * (D0 / 2 ^ (S + 1)) := by rw [pow_succ']; ring
      _ ≤ k * (D0 / 2 ^ (S + 1)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = k * D0 / 2 ^ (S + 1) := by ring
  simp only [mul_add] at hmul; rw [hD0_eq] at hmul
  rw [show k * L / (4 * (scArcsT n S : ℝ)) * (4 * (scArcsT n S : ℝ) / (k * L) * EF S) +
      k * L / (4 * (scArcsT n S : ℝ)) * (1 / 2 * EX S) = EF S + k * L / (8 * (scArcsT n S : ℝ)) *
      EX S by field_simp [hL.ne', hTS_pos.ne', hk0]; ring] at hmul
  dsimp only [EF, EX] at hmul
  linarith [show k * D0 / 2 ^ (S + 1) + k * D0 * (Real.log S + 1) / 2 ^ (S + 1) =
    k * D0 * (Real.log S + 2) / 2 ^ (S + 1) by ring]

private lemma sc_large_n_lyapunov_bound {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {C : Set E} {D τ : ℝ} (hC : HasBoundedDiam C D) (sched : ArcsSchedule)
    {n S : ℕ} (hn : 0 < n) (hS0 : epochThreshold n < S) {k L Ww Wθ ΓT D0 E_init Ezo_in c_out : ℝ}
    (hk : 0 < k) (hL : 0 < L) (hWw_ge : (scArcsT n (epochThreshold n) : ℝ) ≤ Ww)
    (hWθ : (5 / 8 : ℝ) * Ww ≤ Wθ) (hΓ : (5 / 4 : ℝ) ≤ ΓT) (hD0 : 0 ≤ D0)
    (hc_out : k + k / 2 ≤ c_out) (g : Fin n → E → E) (f : Fin n → E → ℝ) {x0 xTil0 xStar : E}
    (hx0 : x0 ∈ C) (hxTil0 : xTil0 ∈ C) (hmin : IsMinOn (finiteSumObj f) C xStar)
    (hvalid : ∀ r, 0 ≤ sched.α r ∧ sched.p r = 1 / 2 ∧ 0 ≤ 1 - sched.α r - sched.p r ∧
      (∀ t, 0 ≤ sched.θ r t) ∧ 0 < ∑ t ∈ Finset.Icc 1 (sched.T r), sched.θ r t)
    (hdesc : ∀ s, epochThreshold n < s → s ≤ S → ∀ ωPrev : ArcsTape sched.T n (s - 1),
      let prev := arcsRun C D τ sched g x0 xTil0 (s - 1) ωPrev
      (4 / (k * L)) * Wθ * (((n ^ sched.T s : ℕ) : ℝ)⁻¹ * ∑ σ : Fin (sched.T s) → Fin n,
          (finiteSumObj f (arcsEpoch C D τ sched s g prev.1 prev.2 σ).2 - finiteSumObj f xStar)) +
        (1 / 2) * ΓT * (((n ^ sched.T s : ℕ) : ℝ)⁻¹ * ∑ σ : Fin (sched.T s) → Fin n,
          ‖(arcsEpoch C D τ sched s g prev.1 prev.2 σ).1 - xStar‖ ^ 2) ≤
        (2 / (k * L)) * Ww * (finiteSumObj f prev.2 - finiteSumObj f xStar) +
          (1 / 2) * ‖prev.1 - xStar‖ ^ 2 +
          Ww * ((4 / 5 : ℝ) ^ (s - epochThreshold n - 1) * D0 / ((s : ℝ) * (n : ℝ) * L) + Ezo_in))
    (hs0_lyap : (∫ ω, (finiteSumObj f (arcsRun C D τ sched g x0 xTil0
          (epochThreshold n) ω).2 - finiteSumObj f xStar)
        ∂arcsMeasure sched.T n (epochThreshold n)) +
      k * L / (8 * (scArcsT n (epochThreshold n) : ℝ)) *
        (∫ ω, ‖(arcsRun C D τ sched g x0 xTil0 (epochThreshold n) ω).1 - xStar‖ ^ 2
          ∂arcsMeasure sched.T n (epochThreshold n)) ≤
      k * D0 * (Real.log (epochThreshold n) + 2) / 2 ^ (epochThreshold n + 1) + E_init) :
    ∫ ω, (finiteSumObj f (arcsRun C D τ sched g x0 xTil0 S ω).2 - finiteSumObj f xStar)
        ∂arcsMeasure sched.T n S ≤
      (4 / 5 : ℝ) ^ (S - epochThreshold n) * (c_out * D0 * (Real.log S + 2) / (n : ℝ)) +
        4 * (1 - (4 / 5 : ℝ) ^ (S - epochThreshold n)) * (k * L / 2 * Ezo_in) +
        (4 / 5 : ℝ) ^ (S - epochThreshold n) * (2 * E_init) := by
  set s0 : ℕ := epochThreshold n; have hs0_pos : 1 ≤ s0 := epochThreshold_pos n
  have hS1 : 1 ≤ S := hs0_pos.trans hS0.le; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hT0_pos : 0 < (scArcsT n s0 : ℝ) := Nat.cast_pos.2 (scArcsT_pos n s0)
  have hWw_pos : 0 < Ww := hT0_pos.trans_le hWw_ge
  have hmem : ∀ r ω, (arcsRun C D τ sched g x0 xTil0 r ω).1 ∈ C ∧
      (arcsRun C D τ sched g x0 xTil0 r ω).2 ∈ C := fun r ω ↦
    arcsRun_mem hC τ _ g hx0 hxTil0 (fun m _ ↦ (hvalid m).1)
      (fun m _ ↦ by rw [(hvalid m).2.1]; norm_num) (fun m _ ↦ (hvalid m).2.2.1)
      (fun m _ t _ ↦ (hvalid m).2.2.2.1 t) (fun m _ ↦ (hvalid m).2.2.2.2) ω
  let EF : ℕ → ℝ := fun s ↦ ∫ ω, (finiteSumObj f (arcsRun C D τ sched g x0 xTil0 s ω).2 -
    finiteSumObj f xStar) ∂arcsMeasure sched.T n s
  let EX : ℕ → ℝ := fun s ↦
    ∫ ω, ‖(arcsRun C D τ sched g x0 xTil0 s ω).1 - xStar‖ ^ 2 ∂arcsMeasure sched.T n s
  let E_zo : ℝ := k * L / 2 * Ezo_in; let Φ : ℕ → ℝ := fun s ↦ EF s + k * L / (4 * Ww) * EX s
  have hstep : ∀ s : ℕ, s0 < s → s ≤ S → Φ s ≤ (4 / 5 : ℝ) * Φ (s - 1) +
      ((4 / 5 : ℝ) ^ (s - s0) * (k * D0 / (2 * (s : ℝ) * n)) + (4 / 5 : ℝ) * E_zo) := by
    intro s hs_gt hsS; have hs1 : 1 ≤ s := by omega
    have hsucc := integral_arcsRun_lyapunov_succ C D τ sched hn g x0 xTil0 xStar f s hs1
      1 (k * L / (4 * Ww)) (4 / 5) (4 / 5 * (k * L / (4 * Ww)))
      ((4 / 5 : ℝ) ^ (s - s0) * (k * D0 / (2 * (s : ℝ) * n)) + (4 / 5 : ℝ) * E_zo) fun ωPrev ↦ by
      dsimp only; have hs_ne : (s : ℝ) ≠ 0 := (Nat.cast_pos.2 hs1).ne'
      have hexp : s - s0 = (s - s0 - 1) + 1 := by omega
      have hc1 : 8 / (5 * (4 / (k * L))) * (D0 / ((s : ℝ) * (n : ℝ) * L)) =
          (4 / 5 : ℝ) * (k * D0 / (2 * (s : ℝ) * n)) := by
        field_simp [hk.ne', hL.ne', hs_ne, hn_pos.ne']; ring
      have hc2 : 8 / (5 * (4 / (k * L))) * Ezo_in = (4 / 5 : ℝ) * E_zo := by
        dsimp only [E_zo]; field_simp [hk.ne', hL.ne']; ring
      have herr : 8 / (5 * (4 / (k * L))) * ((4 / 5 : ℝ) ^ (s - s0 - 1) * D0 /
          ((s : ℝ) * (n : ℝ) * L) + Ezo_in) =
          (4 / 5 : ℝ) ^ (s - s0) * (k * D0 / (2 * (s : ℝ) * n)) + (4 / 5 : ℝ) * E_zo := calc
        8 / (5 * (4 / (k * L))) * ((4 / 5 : ℝ) ^ (s - s0 - 1) * D0 /
            ((s : ℝ) * (n : ℝ) * L) + Ezo_in) = (4 / 5 : ℝ) ^ (s - s0 - 1) *
            (8 / (5 * (4 / (k * L))) * (D0 / ((s : ℝ) * (n : ℝ) * L))) +
            8 / (5 * (4 / (k * L))) * Ezo_in := by ring
        _ = (4 / 5 : ℝ) ^ (s - s0 - 1) * ((4 / 5 : ℝ) * (k * D0 / (2 * (s : ℝ) * n))) +
            (4 / 5 : ℝ) * E_zo := by rw [hc1, hc2]
        _ = (4 / 5 : ℝ) ^ (s - s0) * (k * D0 / (2 * (s : ℝ) * n)) + (4 / 5 : ℝ) * E_zo := by
            conv_rhs => rw [hexp, pow_succ']
            ring
      have havg_nn : 0 ≤ ((n ^ sched.T s : ℕ) : ℝ)⁻¹ * ∑ σ : Fin (sched.T s) → Fin n,
          (finiteSumObj f (arcsEpoch C D τ sched s g (arcsRun C D τ sched g x0 xTil0 (s - 1)
            ωPrev).1 (arcsRun C D τ sched g x0 xTil0 (s - 1) ωPrev).2 σ).2 -
            finiteSumObj f xStar) :=
        mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (Finset.sum_nonneg fun σ _ ↦ sub_nonneg.2
          (hmin (arcsEpoch_mem hC τ sched s (hvalid s).1 (by rw [(hvalid s).2.1]; norm_num)
            (hvalid s).2.2.1 (fun t _ ↦ (hvalid s).2.2.2.1 t) (hvalid s).2.2.2.2 g
            (hmem _ ωPrev).1 (hmem _ ωPrev).2 σ).2))
      have hsc := large_n_contraction_step (by positivity : 0 < 4 / (k * L)) (by ring) hWw_pos
        hWθ hΓ havg_nn (avg_sq_nonneg _ _ _) (hdesc s hs_gt hsS ωPrev) herr
      rw [show 1 / (4 / (k * L) * Ww) = k * L / (4 * Ww) by
        field_simp [hk.ne', hL.ne', hWw_pos.ne']] at hsc
      refine (le_of_eq (by ring)).trans (hsc.trans (le_of_eq (by ring)))
    refine (le_of_eq (by dsimp only [Φ]; ring)).trans
      (hsucc.trans (le_of_eq (by dsimp only [Φ]; ring)))
  obtain ⟨m, hm_eq⟩ := Nat.exists_eq_add_of_le hS0.le
  have htel_ind : ∀ r : ℕ, r ≤ m → Φ (s0 + r) ≤ (4 / 5 : ℝ) ^ r * Φ s0 +
      (4 / 5 : ℝ) ^ r * (k * D0 / (2 * (n : ℝ)) * ∑ j ∈ Finset.Icc (s0 + 1) (s0 + r), (j : ℝ)⁻¹)
      + 4 * (1 - (4 / 5 : ℝ) ^ r) * E_zo := by
    intro r; induction r with
    | zero => intro _; simp
    | succ r ih =>
      intro hr; have hprev := ih (by omega); have hs := hstep (s0 + r + 1) (by omega) (by omega)
      rw [Nat.add_sub_cancel, show s0 + r + 1 - s0 = r + 1 by omega] at hs
      have hsplit : ∑ j ∈ Finset.Icc (s0 + 1) (s0 + (r + 1)), (j : ℝ)⁻¹ =
          (∑ j ∈ Finset.Icc (s0 + 1) (s0 + r), (j : ℝ)⁻¹) + ((s0 + (r + 1) : ℕ) : ℝ)⁻¹ := by
        rw [show s0 + (r + 1) = s0 + r + 1 by omega,
          Finset.sum_Icc_succ_top (by omega : s0 + 1 ≤ s0 + r + 1)]
      have hmul := mul_le_mul_of_nonneg_left hprev (by norm_num : (0 : ℝ) ≤ 4 / 5)
      have hterm : (4 / 5 : ℝ) ^ (r + 1) * (k * D0 / (2 * ((s0 + (r + 1) : ℕ) : ℝ) * n)) =
          (4 / 5 : ℝ) ^ (r + 1) * (k * D0 / (2 * (n : ℝ)) * ((s0 + (r + 1) : ℕ) : ℝ)⁻¹) := by
        have hne : ((s0 + (r + 1) : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [hn_pos.ne', hne]
      rw [show s0 + r + 1 = s0 + (r + 1) by omega] at hs; rw [hsplit]; simp only [mul_add] at hmul ⊢
      linarith [show (4 / 5 : ℝ) * ((4 / 5 : ℝ) ^ r * Φ s0) = (4 / 5 : ℝ) ^ (r + 1) * Φ s0 by
          rw [pow_succ']; ring,
        show (4 / 5 : ℝ) * ((4 / 5 : ℝ) ^ r * (k * D0 / (2 * (n : ℝ)) *
            ∑ j ∈ Finset.Icc (s0 + 1) (s0 + r), (j : ℝ)⁻¹)) = (4 / 5 : ℝ) ^ (r + 1) *
          (k * D0 / (2 * (n : ℝ)) * ∑ j ∈ Finset.Icc (s0 + 1) (s0 + r), (j : ℝ)⁻¹) by
          rw [pow_succ']; ring,
        show (4 / 5 : ℝ) * (4 * (1 - (4 / 5 : ℝ) ^ r) * E_zo) + (4 / 5 : ℝ) * E_zo =
          4 * (1 - (4 / 5 : ℝ) ^ (r + 1)) * E_zo by rw [pow_succ']; ring]
  have htel := htel_ind m le_rfl; rw [← hm_eq, show m = S - s0 by omega] at htel
  have hEX_s0 := integral_arcsMeasure_sq_nonneg sched.T n s0
    (fun ω ↦ (arcsRun C D τ sched g x0 xTil0 s0 ω).1 - xStar)
  have hEX_S := integral_arcsMeasure_sq_nonneg sched.T n S
    (fun ω ↦ (arcsRun C D τ sched g x0 xTil0 S ω).1 - xStar)
  have hEF_s0 := integral_arcsMeasure_obj_nonneg sched g _ hmin s0 fun ω ↦ (hmem s0 ω).2
  have hW_coef : k * L / (4 * Ww) ≤ 2 * (k * L / (8 * (scArcsT n s0 : ℝ))) :=
    (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (by linarith : 4 * (scArcsT n s0 : ℝ) ≤ 4 * Ww)).trans_eq (by ring)
  have h1 : Φ s0 ≤ 2 * (EF s0 + k * L / (8 * (scArcsT n s0 : ℝ)) * EX s0) := by
    dsimp only [Φ]; nlinarith [mul_le_mul_of_nonneg_right hW_coef hEX_s0]
  have h2 : Φ s0 ≤ k * D0 * (Real.log s0 + 2) / 2 ^ s0 + 2 * E_init := h1.trans
    ((mul_le_mul_of_nonneg_left hs0_lyap (by norm_num)).trans_eq (by rw [pow_succ]; ring))
  have hls0 : 0 ≤ Real.log s0 := Real.log_nonneg (by exact_mod_cast hs0_pos)
  have hlog_le := Real.log_le_log (Nat.cast_pos.2 hs0_pos) (Nat.cast_le.2 hS0.le)
  have hdiv : k * D0 * (Real.log s0 + 2) / 2 ^ s0 ≤ k * D0 * (Real.log S + 2) / (n : ℝ) :=
    (div_le_div_of_nonneg_left (by positivity) hn_pos (by
      simpa [s0] using nat_le_two_pow_epochThreshold n)).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hn_pos.le)
  have hharm : k * D0 / (2 * (n : ℝ)) * ∑ j ∈ Finset.Icc (s0 + 1) S, (j : ℝ)⁻¹ ≤
      k * D0 * (Real.log S + 1) / (2 * (n : ℝ)) :=
    (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum_of_subset_of_nonneg (fun x hx ↦ by
      simp only [Finset.mem_Icc] at hx ⊢; omega) fun _ _ _ ↦ inv_nonneg.2 (Nat.cast_nonneg _)).trans
      (harmonic_sum_Icc_le_log_add_one hS1)) (by positivity : 0 ≤ k * D0 / (2 * (n : ℝ)))).trans_eq
      (by ring)
  have hlogS : 0 ≤ Real.log S := Real.log_nonneg (by exact_mod_cast hS1)
  have hcoef : k * D0 * (Real.log S + 2) / (n : ℝ) + k * D0 * (Real.log S + 1) / (2 * (n : ℝ)) ≤
      c_out * D0 * (Real.log S + 2) / (n : ℝ) := by
    have h12 : k * D0 * (Real.log S + 1) / (2 * (n : ℝ)) ≤
        k * D0 * (Real.log S + 2) / (2 * (n : ℝ)) := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) (by positivity)
    linarith [mul_le_mul_of_nonneg_right hc_out (by positivity : 0 ≤ D0 * (Real.log S + 2) / n),
      show k * D0 * (Real.log S + 2) / (n : ℝ) + k * D0 * (Real.log S + 2) / (2 * (n : ℝ)) =
        (k + k / 2) * (D0 * (Real.log S + 2) / (n : ℝ)) by ring,
      show c_out * D0 * (Real.log S + 2) / (n : ℝ) =
        c_out * (D0 * (Real.log S + 2) / (n : ℝ)) by ring]
  have hmul := mul_le_mul_of_nonneg_left (by linarith : Φ s0 + k * D0 / (2 * (n : ℝ)) *
      ∑ j ∈ Finset.Icc (s0 + 1) S, (j : ℝ)⁻¹ ≤ c_out * D0 * (Real.log S + 2) / (n : ℝ) + 2 * E_init)
    (by positivity : 0 ≤ (4 / 5 : ℝ) ^ (S - s0))
  rw [mul_add, mul_add] at hmul
  have hbound : Φ S ≤ (4 / 5 : ℝ) ^ (S - s0) * (c_out * D0 * (Real.log S + 2) / (n : ℝ)) +
      4 * (1 - (4 / 5 : ℝ) ^ (S - s0)) * (k * L / 2 * Ezo_in) +
      (4 / 5 : ℝ) ^ (S - s0) * (2 * E_init) := by dsimp only [E_zo] at htel; linarith
  dsimp only [Φ, EF] at hbound; linarith [mul_nonneg (by positivity : 0 ≤ k * L / (4 * Ww)) hEX_S]

private lemma zo_case2_gamma_ge_five_fourths {n : ℕ} (hn : 0 < n) {L τ : ℝ} (hL : 0 < L)
    (hτ : 0 < τ) (hς : scVarSigmaZO L τ ≤ (n : ℝ)) :
    (5 / 4 : ℝ) ≤ (1 + (9 / 10 : ℝ) * τ * (2 / (5 * L))) ^ (2 ^ (epochThreshold n - 1)) := by
  set T0 : ℕ := 2 ^ (epochThreshold n - 1); have hT0_pos : 1 ≤ T0 := Nat.one_le_two_pow
  have hn_lt : n < 2 * T0 := by
    simpa [T0, epochThreshold_def, Nat.add_sub_cancel, pow_succ'] using lt_two_pow_epochThreshold n
  have hς' : 5 * L / (4 * τ) ≤ (n : ℝ) := by simpa [scVarSigmaZO_apply] using hς
  rcases eq_or_lt_of_le hT0_pos with hT0_eq | hT0_gt
  · have hn1 : n = 1 := by omega
    have hLτ : 5 * L ≤ 4 * τ := by
      rw [hn1, Nat.cast_one, div_le_one (by positivity)] at hς'; exact hς'
    have hτL : (5 / 4 : ℝ) ≤ τ / L := by rw [le_div_iff₀ hL]; linarith
    have h2 := mul_le_mul_of_nonneg_left hτL (by norm_num : (0 : ℝ) ≤ 9 / 25)
    linarith [show 1 + (9 / 25 : ℝ) * (τ / L) = (1 + (9 / 10 : ℝ) * τ * (2 / (5 * L))) ^ T0 by
      rw [← hT0_eq, pow_one]; ring]
  · have hT0_ge2 : (2 : ℝ) ≤ (T0 : ℝ) := by exact_mod_cast hT0_gt
    have hn_le : (n : ℝ) ≤ 2 * (T0 : ℝ) - 1 := by
      have : (n : ℝ) + 1 ≤ 2 * (T0 : ℝ) := by exact_mod_cast hn_lt
      linarith
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
    have h2T0_pos : (0 : ℝ) < 2 * (T0 : ℝ) - 1 := by linarith
    have hτL : 5 / (4 * (2 * (T0 : ℝ) - 1)) ≤ τ / L :=
      (by rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith :
        5 / (4 * (2 * (T0 : ℝ) - 1)) ≤ 5 / (4 * (n : ℝ))).trans
        (by rw [div_le_div_iff₀ (by positivity) hL]; linarith [(div_le_iff₀ (by positivity)).1 hς'])
    set a₀ : ℝ := 9 / (20 * (2 * (T0 : ℝ) - 1)); set a : ℝ := (9 / 10 : ℝ) * τ * (2 / (5 * L))
    have ha₀_pos : 0 < a₀ := by positivity
    have ha₀_le : a₀ ≤ a := by
      rw [show a₀ = (9 / 25 : ℝ) * (5 / (4 * (2 * (T0 : ℝ) - 1))) by
          dsimp only [a₀]; field_simp [h2T0_pos.ne']; ring,
        show a = (9 / 25 : ℝ) * (τ / L) by dsimp only [a]; ring]
      exact mul_le_mul_of_nonneg_left hτL (by norm_num)
    have hpoly : (5 / 4 : ℝ) ≤ 1 + (T0 : ℝ) * a₀ + (T0 : ℝ) * ((T0 : ℝ) - 1) / 2 * a₀ ^ 2 := by
      have hdiff : (2 * (T0 : ℝ) - 1) ^ 2 * (1 + (T0 : ℝ) * a₀ + (T0 : ℝ) * ((T0 : ℝ) - 1) / 2 *
          a₀ ^ 2 - 5 / 4) = ((T0 : ℝ) ^ 2 + 359 * (T0 : ℝ) - 200) / 800 := by
        dsimp only [a₀]; field_simp [h2T0_pos.ne']; ring
      have h1 := nonneg_of_mul_nonneg_right
        (hdiff ▸ (by nlinarith : 0 ≤ ((T0 : ℝ) ^ 2 + 359 * (T0 : ℝ) - 200) / 800))
        (sq_pos_of_pos h2T0_pos)
      linarith
    have hmono : 1 + (T0 : ℝ) * a₀ + (T0 : ℝ) * ((T0 : ℝ) - 1) / 2 * a₀ ^ 2 ≤
        1 + (T0 : ℝ) * a + (T0 : ℝ) * ((T0 : ℝ) - 1) / 2 * a ^ 2 := by
      have hquad_nn : 0 ≤ (T0 : ℝ) * ((T0 : ℝ) - 1) / 2 := by nlinarith
      have ha_sq : a₀ ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ ha₀_pos.le ha₀_le 2; nlinarith
    exact (hpoly.trans hmono).trans (one_add_mul_add_sq_le_pow (ha₀_pos.le.trans ha₀_le) T0)

end Helpers

section FirstOrder

private lemma fo_scEpoch_descent {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {C : Set E} {D : ℝ} (hC : HasBoundedDiam C D) {n : ℕ} {L τ D0 : ℝ} (hD0 : 0 ≤ D0)
    {f : Fin n → E → ℝ} {g : Fin n → E → E} (hfs : IsStronglyConvexSmoothFiniteSum L τ f g)
    (s : ℕ) (hs : s ≤ epochThreshold n ∨ (epochThreshold n < s ∧ scVarSigmaFO L τ ≤ (n : ℝ)))
    {ηs : ℝ} (hη_nn : 0 ≤ ηs) (hη : ∀ t ∈ Finset.Icc 1 ((stronglyConvexFOSchedule n L τ D0).T s),
      (stronglyConvexFOSchedule n L τ D0).η s t = ηs)
    {xPrevEpoch xTilPrev xStar : E} (hxPrev : xPrevEpoch ∈ C) (hxTil : xTilPrev ∈ C)
    (hxStar : xStar ∈ C) (hmin : IsMinOn (finiteSumObj f) C xStar) :
    let sched := stronglyConvexFOSchedule n L τ D0
    let Γ : ℕ → ℝ := fun r ↦ (1 + τ * (2 / (3 * L))) ^ r
    let W : ℝ := ∑ t ∈ Finset.Icc 1 (sched.T s), Γ (t - 1)
    (4 / (3 * L)) * W * (((n ^ sched.T s : ℕ) : ℝ)⁻¹ * ∑ σ : Fin (sched.T s) → Fin n,
        (finiteSumObj f (arcsEpoch C D τ sched s g xPrevEpoch xTilPrev σ).2 -
          finiteSumObj f xStar)) + (1 / 2) * Γ (sched.T s) * (((n ^ sched.T s : ℕ) : ℝ)⁻¹ *
        ∑ σ : Fin (sched.T s) → Fin n,
          ‖(arcsEpoch C D τ sched s g xPrevEpoch xTilPrev σ).1 - xStar‖ ^ 2) ≤
      (2 / (3 * L)) * W * (finiteSumObj f xTilPrev - finiteSumObj f xStar) +
        (1 / 2) * ‖xPrevEpoch - xStar‖ ^ 2 + W * ηs := by
  dsimp only; set sched : ArcsSchedule := stronglyConvexFOSchedule n L τ D0
  set γ : ℝ := 2 / (3 * L); have hL := hfs.L_pos; have hτ := hfs.τ_pos; have hn := hfs.n_pos
  have ⟨_, hα0, _, hγ_pos, hp, hden, h1αp, hp_cond, _, hθ_pos_pt, hθ_pos⟩ :=
    stronglyConvexFOSchedule_valid hn hL hτ hD0 s
  have hα_val : scArcsAlpha n (scVarSigmaFO L τ) s = 1 / 2 :=
    scAlpha_half (by rw [scVarSigmaFO_apply]; positivity) hs
  have hα : sched.α s = 1 / 2 := by rw [stronglyConvexFOSchedule_α, hα_val]
  have hγ : sched.γ s = γ := by
    rw [stronglyConvexFOSchedule_γ, hα_val]; dsimp only [γ]; field_simp [hL.ne']
  have hθ : ∀ t : ℕ, sched.θ s t = (1 + τ * γ) ^ (t - 1) := fun t ↦ by
    rw [stronglyConvexFOSchedule_θ, hα_val,
      show γ = 1 / (3 * L * (1 / 2)) by dsimp only [γ]; field_simp [hL.ne'],
      scTheta_of_add_eq_one (by norm_num), scGammaSeqFO_apply]
  have hres := arcs_epoch_weighted_sum_descent hC (τ := τ) hn hfs.convex_comp sched s hα0.le
    (by linarith) h1αp (fun t _ ↦ (hθ_pos_pt t).le) hθ_pos hη g hxPrev hxTil hmin (ρ := τ * γ)
    (A := 4 / (3 * L)) (B := 2 / (3 * L)) (err := ηs) (by dsimp only [γ]; positivity)
    (by positivity) (fun t _ ↦ (hθ t).le) fun {xPrev xBarPrev} hxP _ ↦ by
      have hl9 := arcs_lemma9_fo hC hfs hα0 (by linarith) hγ_pos hη_nn hden h1αp hp_cond.le
        xBarPrev xTilPrev hxP hxStar
      rw [show sched.γ s / sched.α s = 4 / (3 * L) by
          rw [hγ, hα]; dsimp only [γ]; field_simp [hL.ne']; norm_num,
        show sched.γ s * sched.p s / sched.α s = 2 / (3 * L) by
          rw [hγ, hp, hα]; dsimp only [γ]; field_simp [hL.ne'],
        show sched.γ s * (1 - sched.α s - sched.p s) / sched.α s = 0 by rw [hα, hp]; ring,
        zero_mul, zero_add, show (1 + τ * sched.γ s) / 2 = (1 + τ * γ) / 2 by rw [hγ]] at hl9
      exact hl9
  dsimp only at hres
  rwa [show ∑ t ∈ Finset.Icc 1 (sched.T s), sched.θ s t =
    ∑ t ∈ Finset.Icc 1 (sched.T s), (1 + τ * γ) ^ (t - 1) from
      Finset.sum_congr rfl fun t _ ↦ hθ t] at hres

/-- First-order warm-up phase Lyapunov bound: for `1 ≤ S ≤ epochThreshold n`,
`𝔼[f(x̃^S) - f(x*)] + 3 * L / (8 * T_S) * 𝔼[‖x^S - x*‖^2] ≤
3 * D0 * (Real.log S + 2) / 2 ^ (S + 1)`. -/
theorem arcs_theorem2a_fo_lyapunov {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {C : Set E} {D : ℝ} (hC : HasBoundedDiam C D) {n : ℕ} {L τ : ℝ} {f : Fin n → E → ℝ}
    {g : Fin n → E → E} (hfs : IsStronglyConvexSmoothFiniteSum L τ f g) {x0 xTil0 xStar : E}
    (hx0 : x0 ∈ C) (hxTil0 : xTil0 ∈ C) (hxStar : xStar ∈ C)
    (hmin : IsMinOn (finiteSumObj f) C xStar) {S : ℕ} (hS1 : 1 ≤ S) (hS0 : S ≤ epochThreshold n) :
    let D0 := scFOD0 f L x0 xTil0 xStar
    let sched := stronglyConvexFOSchedule n L τ D0
    (∫ ω, (finiteSumObj f (arcsRun C D τ sched g x0 xTil0 S ω).2 - finiteSumObj f xStar)
        ∂arcsMeasure sched.T n S) + 3 * L / (8 * (scArcsT n S : ℝ)) *
        (∫ ω, ‖(arcsRun C D τ sched g x0 xTil0 S ω).1 - xStar‖ ^ 2 ∂arcsMeasure sched.T n S) ≤
      3 * D0 * (Real.log S + 2) / 2 ^ (S + 1) := by
  dsimp only; set D0 : ℝ := scFOD0 f L x0 xTil0 xStar
  set sched : ArcsSchedule := stronglyConvexFOSchedule n L τ D0
  have hL := hfs.L_pos; have hτ := hfs.τ_pos; have hn := hfs.n_pos
  have hD0 : 0 ≤ D0 := scFOD0_nonneg hL.le hxTil0 hmin
  have h0 : 2 / (3 * L) * (finiteSumObj f xTil0 - finiteSumObj f xStar) +
      1 / 2 * ‖x0 - xStar‖ ^ 2 = D0 / (2 * 3 * L) := by
    dsimp only [D0]; rw [scFOD0_def]; field_simp [hL.ne']; ring
  have hw := sc_warmup_lyapunov_of_epoch (C := C) (D := D) (τ := τ) sched hn (k := 3)
    (ρ := τ * (2 / (3 * L))) (Ezo := 0) hL (by norm_num) hD0 (by positivity) le_rfl g f hS1 hS0
    (fun s _ _ ↦ stronglyConvexFOSchedule_T n L τ D0 ▸ rfl) h0 fun s hs1 hsS ωPrev ↦ by
      have hs0 := hsS.trans hS0; set ηs : ℝ := D0 / ((s : ℝ) * (scArcsT n s : ℝ) * L)
      have hη : ∀ t ∈ Finset.Icc 1 (sched.T s), sched.η s t = ηs := fun t _ ↦ by
        rw [stronglyConvexFOSchedule_η, scEta_of_le hs0]
      have hmem := scFOSchedule_arcsRun_mem hC hn hL hτ hD0 g hx0 hxTil0 (s - 1) ωPrev
      rw [add_zero]; exact fo_scEpoch_descent hC hD0 hfs s (Or.inl hs0)
        (by dsimp only [ηs]; positivity) hη hmem.1 hmem.2 hxStar hmin
  linarith

/-- First-order warm-up phase suboptimality bound: for `1 ≤ S ≤ epochThreshold n`,
`𝔼[f(x̃^S) - f(x*)] ≤ 3 * D0 * (Real.log S + 2) / 2 ^ (S + 1)`. -/
theorem arcs_theorem2a_fo {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {C : Set E} {D : ℝ} (hC : HasBoundedDiam C D) {n : ℕ} {L τ : ℝ} {f : Fin n → E → ℝ}
    {g : Fin n → E → E} (hfs : IsStronglyConvexSmoothFiniteSum L τ f g) {x0 xTil0 xStar : E}
    (hx0 : x0 ∈ C) (hxTil0 : xTil0 ∈ C) (hxStar : xStar ∈ C)
    (hmin : IsMinOn (finiteSumObj f) C xStar) {S : ℕ} (hS1 : 1 ≤ S) (hS0 : S ≤ epochThreshold n) :
    let D0 := scFOD0 f L x0 xTil0 xStar
    let sched := stronglyConvexFOSchedule n L τ D0
    ∫ ω, (finiteSumObj f (arcsRun C D τ sched g x0 xTil0 S ω).2 - finiteSumObj f xStar)
        ∂arcsMeasure sched.T n S ≤ 3 * D0 * (Real.log S + 2) / 2 ^ (S + 1) :=
  let _ := hfs.L_pos.le
  obj_le_of_lyap (by positivity) (arcs_theorem2a_fo_lyapunov hC hfs hx0 hxTil0 hxStar hmin hS1 hS0)

/-- First-order large-sample geometric convergence bound: for `epochThreshold n < S` and
`scVarSigmaFO L τ ≤ n`,
`𝔼[f(x̃^S) - f(x*)] ≤ (4 / 5) ^ (S - epochThreshold n) * (5 * D0 * (Real.log S + 2) / n)`. -/
theorem arcs_theorem2b_fo {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {C : Set E} {D : ℝ} (hC : HasBoundedDiam C D) {n : ℕ} {L τ : ℝ} {f : Fin n → E → ℝ}
    {g : Fin n → E → E} (hfs : IsStronglyConvexSmoothFiniteSum L τ f g) {x0 xTil0 xStar : E}
    (hx0 : x0 ∈ C) (hxTil0 : xTil0 ∈ C) (hxStar : xStar ∈ C)
    (hmin : IsMinOn (finiteSumObj f) C xStar) {S : ℕ} (hS0 : epochThreshold n < S)
    (hς : scVarSigmaFO L τ ≤ (n : ℝ)) :
    let D0 := scFOD0 f L x0 xTil0 xStar
    let sched := stronglyConvexFOSchedule n L τ D0
    ∫ ω, (finiteSumObj f (arcsRun C D τ sched g x0 xTil0 S ω).2 - finiteSumObj f xStar)
        ∂arcsMeasure sched.T n S ≤
      (4 / 5 : ℝ) ^ (S - epochThreshold n) * (5 * D0 * (Real.log S + 2) / (n : ℝ)) := by
  dsimp only; set s0 : ℕ := epochThreshold n; set D0 : ℝ := scFOD0 f L x0 xTil0 xStar
  set sched : ArcsSchedule := stronglyConvexFOSchedule n L τ D0
  have hL := hfs.L_pos; have hτ := hfs.τ_pos; have hn := hfs.n_pos
  have hs0_pos : 1 ≤ s0 := epochThreshold_pos n
  have hD0 : 0 ≤ D0 := scFOD0_nonneg hL.le hxTil0 hmin
  set T0 : ℕ := 2 ^ (s0 - 1); set γ : ℝ := 2 / (3 * L)
  set W : ℝ := ∑ t ∈ Finset.Icc 1 T0, (1 + τ * γ) ^ (t - 1)
  have hW_ge : (T0 : ℝ) ≤ W := (sum_Icc_one_add_pow_bounds (by dsimp only [γ]; positivity) T0).1
  have hΓ_T0 : (5 / 4 : ℝ) ≤ (1 + τ * γ) ^ T0 := by
    have hn2 : (n : ℝ) / 2 < (T0 : ℝ) := by
      simpa [T0, s0] using half_lt_two_pow_epochThreshold_sub_one n
    have hς' : 3 * L / (4 * τ) ≤ (n : ℝ) := by simpa [scVarSigmaFO_apply] using hς
    have h1 := one_add_mul_le_pow_self (by dsimp only [γ]; positivity : 0 ≤ τ * γ) T0
    have h3L : (3 * L / (4 * τ)) * (τ * γ / 2) = 1 / 4 := by
      dsimp only [γ]; field_simp [hτ.ne', hL.ne']
    nlinarith [mul_pos hτ (by dsimp only [γ]; positivity : 0 < γ)]
  have hvalid := fun r ↦ stronglyConvexFOSchedule_valid hn hL hτ hD0 r
  have htel := sc_large_n_lyapunov_bound hC sched hn hS0 (k := 3) (Ww := W) (Wθ := W)
    (E_init := 0) (Ezo_in := 0) (c_out := 5) (by norm_num) hL
    (by rw [scArcsT_of_le le_rfl]; exact hW_ge)
    (by linarith [hW_ge.trans_lt' (by positivity : (0 : ℝ) < T0)]) hΓ_T0 hD0 (by norm_num) g f
    hx0 hxTil0 hmin (fun r ↦ ⟨(hvalid r).2.1.le, (hvalid r).2.2.2.2.1, (hvalid r).2.2.2.2.2.2.1,
      fun t ↦ ((hvalid r).2.2.2.2.2.2.2.2.2.1 t).le, (hvalid r).2.2.2.2.2.2.2.2.2.2⟩)
    (fun s hs_gt _ ωPrev ↦ by
      have hTs : sched.T s = T0 := by rw [stronglyConvexFOSchedule_T, scArcsT_of_gt hs_gt]
      set ηs : ℝ := (4 / 5 : ℝ) ^ (s - s0 - 1) * D0 / ((s : ℝ) * (n : ℝ) * L)
      have hη : ∀ t ∈ Finset.Icc 1 (sched.T s), sched.η s t = ηs := fun t _ ↦ by
        rw [stronglyConvexFOSchedule_η, scEta_of_gt_ge hs_gt hς]
      have hmem := scFOSchedule_arcsRun_mem hC hn hL hτ hD0 g hx0 hxTil0 (s - 1) ωPrev
      have hdesc := fo_scEpoch_descent hC hD0 hfs s (Or.inr ⟨hs_gt, hς⟩)
        (by dsimp only [ηs]; positivity) hη hmem.1 hmem.2 hxStar hmin
      dsimp only at hdesc
      rw [show ∑ t ∈ Finset.Icc 1 (sched.T s), (1 + τ * (2 / (3 * L))) ^ (t - 1) = W by rw [hTs],
        show (1 + τ * (2 / (3 * L))) ^ sched.T s = (1 + τ * γ) ^ T0 by rw [hTs]] at hdesc
      rwa [add_zero])
    (by have h := arcs_theorem2a_fo_lyapunov hC hfs hx0 hxTil0 hxStar hmin hs0_pos le_rfl
        dsimp only at h; linarith)
  simpa using htel

end FirstOrder

section ZerothOrder

private lemma zo_scEpoch_descent {n d : ℕ} {C : Set (EuclideanSpace ℝ (Fin d))} {D : ℝ}
    (hC : HasBoundedDiam C D) {L τ μ c D0 : ℝ} (hD0 : 0 ≤ D0)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hfs : IsStronglyConvexSmoothFiniteSum L τ f g) (hμ : 0 < μ) (hc0 : 0 < c) (hc1 : c ≤ 1 / 2)
    (s : ℕ) (hs : s ≤ epochThreshold n ∨ (epochThreshold n < s ∧ scVarSigmaZO L τ ≤ (n : ℝ)))
    {ηs : ℝ} (hη_nn : 0 ≤ ηs) (hη : ∀ t ∈ Finset.Icc 1 ((stronglyConvexZOSchedule n L τ D0).T s),
      (stronglyConvexZOSchedule n L τ D0).η s t = ηs)
    {xPrevEpoch xTilPrev xStar : EuclideanSpace ℝ (Fin d)} (hxPrev : xPrevEpoch ∈ C)
    (hxTil : xTilPrev ∈ C) (hxStar : xStar ∈ C) (hmin : IsMinOn (finiteSumObj f) C xStar) :
    let sched := stronglyConvexZOSchedule n L τ D0
    let γ : ℝ := 2 / (5 * L)
    let Γw : ℕ → ℝ := fun r ↦ (1 + (1 - c) * τ * γ) ^ r
    let Ww : ℝ := ∑ t ∈ Finset.Icc 1 (sched.T s), Γw (t - 1)
    let Wθ : ℝ := ∑ t ∈ Finset.Icc 1 (sched.T s), (1 + τ * γ / 2) ^ (t - 1)
    (4 / (5 * L)) * Wθ * (((n ^ sched.T s : ℕ) : ℝ)⁻¹ * ∑ σ : Fin (sched.T s) → Fin n,
        (finiteSumObj f (arcsEpoch C D τ sched s (arcsZOGrad f μ) xPrevEpoch xTilPrev σ).2 -
          finiteSumObj f xStar)) + (1 / 2) * Γw (sched.T s) * (((n ^ sched.T s : ℕ) : ℝ)⁻¹ *
        ∑ σ : Fin (sched.T s) → Fin n,
          ‖(arcsEpoch C D τ sched s (arcsZOGrad f μ) xPrevEpoch xTilPrev σ).1 - xStar‖ ^ 2) ≤
      (2 / (5 * L)) * Ww * (finiteSumObj f xTilPrev - finiteSumObj f xStar) +
        (1 / 2) * ‖xPrevEpoch - xStar‖ ^ 2 +
        Ww * (ηs + (μ ^ 2 * L * (d : ℝ) / (20 * c * τ) + μ ^ 2 * (d : ℝ) / 5)) := by
  dsimp only; set sched : ArcsSchedule := stronglyConvexZOSchedule n L τ D0
  set γ : ℝ := 2 / (5 * L); have hL := hfs.L_pos; have hτ := hfs.τ_pos; have hn := hfs.n_pos
  have ⟨_, hα0, _, hγ_pos, hp, hden, h1αp, hp_cond, _, hθ_pos_pt, hθ_pos⟩ :=
    stronglyConvexZOSchedule_valid hn hL hτ hD0 s
  have hα_val : scArcsAlpha n (scVarSigmaZO L τ) s = 1 / 2 :=
    scAlpha_half (by rw [scVarSigmaZO_apply]; positivity) hs
  have hα : sched.α s = 1 / 2 := by rw [stronglyConvexZOSchedule_α, hα_val]
  have hγ : sched.γ s = γ := by
    rw [stronglyConvexZOSchedule_γ, hα_val]; dsimp only [γ]; field_simp [hL.ne']
  have hθ : ∀ t : ℕ, sched.θ s t = (1 + τ * γ / 2) ^ (t - 1) := fun t ↦ by
    rw [stronglyConvexZOSchedule_θ, hα_val,
      show γ = 1 / (5 * L * (1 / 2)) by dsimp only [γ]; field_simp [hL.ne'],
      scTheta_of_add_eq_one (by norm_num), scGammaSeqZO_apply]
  have hτγ : 0 ≤ τ * γ := mul_nonneg hτ.le (by dsimp only [γ]; positivity)
  have hden_ge : (4 / 5 : ℝ) ≤ 1 + τ * sched.γ s - L * sched.α s * sched.γ s := by
    rw [hα, hγ, show L * (1 / 2 : ℝ) * γ = 1 / 5 by dsimp only [γ]; field_simp [hL.ne']]; linarith
  have herr_bnd : sched.γ s * μ ^ 2 * L ^ 2 * (d : ℝ) / (8 * c * τ) +
      sched.γ s ^ 2 * μ ^ 2 * L ^ 2 * (d : ℝ) / (1 + τ * sched.γ s - L * sched.α s * sched.γ s) ≤
      μ ^ 2 * L * (d : ℝ) / (20 * c * τ) + μ ^ 2 * (d : ℝ) / 5 := by
    have ht1 : sched.γ s * μ ^ 2 * L ^ 2 * (d : ℝ) / (8 * c * τ) =
        μ ^ 2 * L * (d : ℝ) / (20 * c * τ) := by
      rw [hγ]; dsimp only [γ]; field_simp [hL.ne', hc0.ne', hτ.ne']; ring
    have ht2 := (div_le_div_of_nonneg_left
      (by positivity : 0 ≤ sched.γ s ^ 2 * μ ^ 2 * L ^ 2 * (d : ℝ))
      (by norm_num : (0 : ℝ) < 4 / 5) hden_ge).trans_eq (by
        rw [hγ]; dsimp only [γ]; field_simp [hL.ne']; ring :
        sched.γ s ^ 2 * μ ^ 2 * L ^ 2 * (d : ℝ) / (4 / 5 : ℝ) = μ ^ 2 * (d : ℝ) / 5)
    linarith
  have h1c : 0 ≤ 1 - c := by linarith
  have hθ_le : ∀ t ∈ Finset.Icc 1 (sched.T s), sched.θ s t ≤ (1 + (1 - c) * τ * γ) ^ (t - 1) := by
    intro t _; rw [hθ]; exact pow_le_pow_left₀ (by dsimp only [γ]; positivity) (by nlinarith) _
  have hres := arcs_epoch_weighted_sum_descent hC (τ := τ) hn hfs.convex_comp sched s hα0.le
    (by linarith) h1αp (fun t _ ↦ (hθ_pos_pt t).le) hθ_pos hη (arcsZOGrad f μ) hxPrev hxTil hmin
    (ρ := (1 - c) * τ * γ) (A := 4 / (5 * L)) (B := 2 / (5 * L))
    (err := ηs + (μ ^ 2 * L * (d : ℝ) / (20 * c * τ) + μ ^ 2 * (d : ℝ) / 5))
    (by dsimp only [γ]; positivity) (by positivity) hθ_le fun {xPrev xBarPrev} hxP _ ↦ by
      have hl9 := arcs_lemma9_zo_sharp hC hfs hα0 (by linarith) hγ_pos hη_nn hμ hc0 hden h1αp
        hp_cond.le xBarPrev xTilPrev hxP hxStar
      rw [show sched.γ s / sched.α s = 4 / (5 * L) by
          rw [hγ, hα]; dsimp only [γ]; field_simp [hL.ne']; norm_num,
        show sched.γ s * sched.p s / sched.α s = 2 / (5 * L) by
          rw [hγ, hp, hα]; dsimp only [γ]; field_simp [hL.ne'],
        show sched.γ s * (1 - sched.α s - sched.p s) / sched.α s = 0 by rw [hα, hp]; ring,
        zero_mul, zero_add,
        show (1 + (1 - c) * τ * sched.γ s) / 2 = (1 + (1 - c) * τ * γ) / 2 by rw [hγ]] at hl9
      linarith
  dsimp only at hres
  rwa [show ∑ t ∈ Finset.Icc 1 (sched.T s), sched.θ s t =
    ∑ t ∈ Finset.Icc 1 (sched.T s), (1 + τ * γ / 2) ^ (t - 1) from
      Finset.sum_congr rfl fun t _ ↦ hθ t] at hres

/-- Sharp warm-up phase zeroth-order Lyapunov bound: for `1 ≤ S ≤ epochThreshold n`,
`𝔼[f(x̃^S) - f(x*)] + 5 * L / (8 * T_S) * 𝔼[‖x^S - x*‖^2] ≤
5 * D0 * (Real.log S + 2) / 2 ^ (S + 1) + μ^2 * L^2 * d / (4 * τ) + μ^2 * L * d / 2`. -/
theorem arcs_theorem2a_zo_lyapunov_sharp {n d : ℕ} {C : Set (EuclideanSpace ℝ (Fin d))} {D : ℝ}
    (hC : HasBoundedDiam C D) {L τ μ : ℝ} {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hfs : IsStronglyConvexSmoothFiniteSum L τ f g) (hμ : 0 < μ)
    {x0 xTil0 xStar : EuclideanSpace ℝ (Fin d)} (hx0 : x0 ∈ C) (hxTil0 : xTil0 ∈ C)
    (hxStar : xStar ∈ C) (hmin : IsMinOn (finiteSumObj f) C xStar)
    {S : ℕ} (hS1 : 1 ≤ S) (hS0 : S ≤ epochThreshold n) :
    let D0 := scZOD0 f L x0 xTil0 xStar
    let sched := stronglyConvexZOSchedule n L τ D0
    (∫ ω, (finiteSumObj f (arcsRun C D τ sched (arcsZOGrad f μ) x0 xTil0 S ω).2 -
          finiteSumObj f xStar) ∂arcsMeasure sched.T n S) + 5 * L / (8 * (scArcsT n S : ℝ)) *
        (∫ ω, ‖(arcsRun C D τ sched (arcsZOGrad f μ) x0 xTil0 S ω).1 - xStar‖ ^ 2
          ∂arcsMeasure sched.T n S) ≤
      5 * D0 * (Real.log S + 2) / 2 ^ (S + 1) +
        μ ^ 2 * L ^ 2 * (d : ℝ) / (4 * τ) + μ ^ 2 * L * (d : ℝ) / 2 := by
  dsimp only; set D0 : ℝ := scZOD0 f L x0 xTil0 xStar
  set sched : ArcsSchedule := stronglyConvexZOSchedule n L τ D0
  have hL := hfs.L_pos; have hτ := hfs.τ_pos; have hn := hfs.n_pos
  have hD0 : 0 ≤ D0 := scZOD0_nonneg hL.le hxTil0 hmin
  have h0 : 2 / (5 * L) * (finiteSumObj f xTil0 - finiteSumObj f xStar) +
      1 / 2 * ‖x0 - xStar‖ ^ 2 = D0 / (2 * 5 * L) := by
    dsimp only [D0]; rw [scZOD0_def]; field_simp [hL.ne']; ring
  have hw := sc_warmup_lyapunov_of_epoch (C := C) (D := D) (τ := τ) sched hn (k := 5)
    (ρ := (1 - (1 / 2 : ℝ)) * τ * (2 / (5 * L)))
    (Ezo := μ ^ 2 * L * (d : ℝ) / (10 * τ) + μ ^ 2 * (d : ℝ) / 5) hL (by norm_num) hD0
    (by positivity) (by positivity) (arcsZOGrad f μ) f hS1 hS0
    (fun s _ _ ↦ stronglyConvexZOSchedule_T n L τ D0 ▸ rfl) h0 fun s hs1 hsS ωPrev ↦ by
      have hs0 := hsS.trans hS0; set ηs : ℝ := D0 / ((s : ℝ) * (scArcsT n s : ℝ) * L)
      have hη : ∀ t ∈ Finset.Icc 1 (sched.T s), sched.η s t = ηs := fun t _ ↦ by
        rw [stronglyConvexZOSchedule_η, scEta_of_le hs0]
      have hmem := scZOSchedule_arcsRun_mem hC hn hL hτ hD0 (arcsZOGrad f μ) hx0 hxTil0 (s - 1)
        ωPrev
      have hdesc := zo_scEpoch_descent hC hD0 hfs hμ (by norm_num : (0 : ℝ) < 1 / 2) le_rfl s
        (Or.inl hs0) (by dsimp only [ηs]; positivity) hη hmem.1 hmem.2 hxStar hmin
      dsimp only at hdesc
      rw [show ∑ t ∈ Finset.Icc 1 (sched.T s), (1 + τ * (2 / (5 * L)) / 2) ^ (t - 1) =
          ∑ t ∈ Finset.Icc 1 (sched.T s), (1 + (1 - (1 / 2 : ℝ)) * τ * (2 / (5 * L))) ^ (t - 1)
          from Finset.sum_congr rfl fun t _ ↦ by ring_nf,
        show (20 * (1 / 2 : ℝ) * τ) = 10 * τ by ring] at hdesc
      exact hdesc
  have hE_eq : 5 * L / 2 * (μ ^ 2 * L * (d : ℝ) / (10 * τ) + μ ^ 2 * (d : ℝ) / 5) =
      μ ^ 2 * L ^ 2 * (d : ℝ) / (4 * τ) + μ ^ 2 * L * (d : ℝ) / 2 := by
    field_simp [hτ.ne']; ring
  rw [hE_eq] at hw; linarith

/-- Warm-up phase zeroth-order suboptimality bound: for `1 ≤ S ≤ epochThreshold n`,
`𝔼[f(x̃^S) - f(x*)] ≤ 5 * D0 * (Real.log S + 2) / 2 ^ (S + 1) +
μ^2 * L^2 * d / (2 * τ) + 3 * μ^2 * L * d`. -/
theorem arcs_theorem2a_zo {n d : ℕ} {C : Set (EuclideanSpace ℝ (Fin d))} {D : ℝ}
    (hC : HasBoundedDiam C D) {L τ μ : ℝ} {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hfs : IsStronglyConvexSmoothFiniteSum L τ f g) (hμ : 0 < μ)
    {x0 xTil0 xStar : EuclideanSpace ℝ (Fin d)} (hx0 : x0 ∈ C) (hxTil0 : xTil0 ∈ C)
    (hxStar : xStar ∈ C) (hmin : IsMinOn (finiteSumObj f) C xStar)
    {S : ℕ} (hS1 : 1 ≤ S) (hS0 : S ≤ epochThreshold n) :
    let D0 := scZOD0 f L x0 xTil0 xStar
    let sched := stronglyConvexZOSchedule n L τ D0
    ∫ ω, (finiteSumObj f (arcsRun C D τ sched (arcsZOGrad f μ) x0 xTil0 S ω).2 -
          finiteSumObj f xStar) ∂arcsMeasure sched.T n S ≤
      5 * D0 * (Real.log S + 2) / 2 ^ (S + 1) +
        μ ^ 2 * L ^ 2 * (d : ℝ) / (2 * τ) + 3 * μ ^ 2 * L * (d : ℝ) := by
  dsimp only; have hL := hfs.L_pos; have hτ := hfs.τ_pos
  have h1 : μ ^ 2 * L ^ 2 * (d : ℝ) / (4 * τ) ≤ μ ^ 2 * L ^ 2 * (d : ℝ) / (2 * τ) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  linarith [(by positivity : 0 ≤ μ ^ 2 * L * (d : ℝ)), obj_le_of_lyap (by positivity)
    (arcs_theorem2a_zo_lyapunov_sharp hC hfs hμ hx0 hxTil0 hxStar hmin hS1 hS0)]

/-- Warm-up zeroth-order suboptimality bound (quadratic-in-`d` error form): for
`1 ≤ S ≤ epochThreshold n`, `𝔼[f(x̃^S) - f(x*)] ≤ 5 * D0 * (Real.log S + 2) / 2 ^ (S + 1) +
μ^2 * L^2 * d * (d + 4) / (4 * τ) + 2 * μ^2 * L * d`. -/
theorem arcs_theorem2a_zo_thm2 {n d : ℕ} {C : Set (EuclideanSpace ℝ (Fin d))} {D : ℝ}
    (hC : HasBoundedDiam C D) {L τ μ : ℝ} {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hfs : IsStronglyConvexSmoothFiniteSum L τ f g) (hμ : 0 < μ)
    {x0 xTil0 xStar : EuclideanSpace ℝ (Fin d)} (hx0 : x0 ∈ C) (hxTil0 : xTil0 ∈ C)
    (hxStar : xStar ∈ C) (hmin : IsMinOn (finiteSumObj f) C xStar)
    {S : ℕ} (hS1 : 1 ≤ S) (hS0 : S ≤ epochThreshold n) :
    let D0 := scZOD0 f L x0 xTil0 xStar
    let sched := stronglyConvexZOSchedule n L τ D0
    ∫ ω, (finiteSumObj f (arcsRun C D τ sched (arcsZOGrad f μ) x0 xTil0 S ω).2 -
          finiteSumObj f xStar) ∂arcsMeasure sched.T n S ≤
      5 * D0 * (Real.log S + 2) / 2 ^ (S + 1) +
        μ ^ 2 * L ^ 2 * (d : ℝ) * ((d : ℝ) + 4) / (4 * τ) + 2 * μ ^ 2 * L * (d : ℝ) := by
  dsimp only; have hL := hfs.L_pos; have hτ := hfs.τ_pos
  have h1 : μ ^ 2 * L ^ 2 * (d : ℝ) / (4 * τ) ≤
      μ ^ 2 * L ^ 2 * (d : ℝ) * ((d : ℝ) + 4) / (4 * τ) :=
    div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity)
      (by linarith [Nat.cast_nonneg (α := ℝ) d])) (by positivity)
  linarith [(by positivity : 0 ≤ μ ^ 2 * L * (d : ℝ)), obj_le_of_lyap (by positivity)
    (arcs_theorem2a_zo_lyapunov_sharp hC hfs hμ hx0 hxTil0 hxStar hmin hS1 hS0)]

private lemma zo_large_n_of_param {n d : ℕ} {C : Set (EuclideanSpace ℝ (Fin d))} {D : ℝ}
    (hC : HasBoundedDiam C D) {L τ μ c : ℝ} {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hfs : IsStronglyConvexSmoothFiniteSum L τ f g) (hμ : 0 < μ) (hc0 : 0 < c) (hc1 : c ≤ 1 / 2)
    {S : ℕ} (hS0 : epochThreshold n < S) (hς : scVarSigmaZO L τ ≤ (n : ℝ))
    (hΓ : (5 / 4 : ℝ) ≤ (1 + (1 - c) * τ * (2 / (5 * L))) ^ (2 ^ (epochThreshold n - 1)))
    (hW : ∑ t ∈ Finset.Icc 1 (2 ^ (epochThreshold n - 1)),
        (1 + (1 - c) * τ * (2 / (5 * L))) ^ (t - 1) ≤
      (8 / 5 : ℝ) * ∑ t ∈ Finset.Icc 1 (2 ^ (epochThreshold n - 1)),
        (1 + τ * (2 / (5 * L)) / 2) ^ (t - 1))
    {x0 xTil0 xStar : EuclideanSpace ℝ (Fin d)} (hx0 : x0 ∈ C) (hxTil0 : xTil0 ∈ C)
    (hxStar : xStar ∈ C) (hmin : IsMinOn (finiteSumObj f) C xStar) :
    ∫ ω, (finiteSumObj f (arcsRun C D τ (stronglyConvexZOSchedule n L τ
          (scZOD0 f L x0 xTil0 xStar)) (arcsZOGrad f μ) x0 xTil0 S ω).2 - finiteSumObj f xStar)
        ∂arcsMeasure (stronglyConvexZOSchedule n L τ (scZOD0 f L x0 xTil0 xStar)).T n S ≤
      (4 / 5 : ℝ) ^ (S - epochThreshold n) *
          (8 * scZOD0 f L x0 xTil0 xStar * (Real.log S + 2) / (n : ℝ)) +
        4 * (1 - (4 / 5 : ℝ) ^ (S - epochThreshold n)) *
          (μ ^ 2 * L ^ 2 * (d : ℝ) / (8 * c * τ) + μ ^ 2 * L * (d : ℝ) / 2) +
        (4 / 5 : ℝ) ^ (S - epochThreshold n) *
          (μ ^ 2 * L ^ 2 * (d : ℝ) / (2 * τ) + μ ^ 2 * L * (d : ℝ)) := by
  set s0 : ℕ := epochThreshold n; set D0 : ℝ := scZOD0 f L x0 xTil0 xStar
  set sched : ArcsSchedule := stronglyConvexZOSchedule n L τ D0
  have hL := hfs.L_pos; have hτ := hfs.τ_pos; have hn := hfs.n_pos
  have hs0_pos : 1 ≤ s0 := epochThreshold_pos n
  have hD0 : 0 ≤ D0 := scZOD0_nonneg hL.le hxTil0 hmin
  set T0 : ℕ := 2 ^ (s0 - 1); set γ : ℝ := 2 / (5 * L)
  set Ww : ℝ := ∑ t ∈ Finset.Icc 1 T0, (1 + (1 - c) * τ * γ) ^ (t - 1)
  set Wθ : ℝ := ∑ t ∈ Finset.Icc 1 T0, (1 + τ * γ / 2) ^ (t - 1)
  have h1c : 0 ≤ 1 - c := by linarith
  have hWw_ge : (T0 : ℝ) ≤ Ww := (sum_Icc_one_add_pow_bounds (by dsimp only [γ]; positivity) T0).1
  have hvalid := fun r ↦ stronglyConvexZOSchedule_valid hn hL hτ hD0 r
  have hs0_lyap := arcs_theorem2a_zo_lyapunov_sharp hC hfs hμ hx0 hxTil0 hxStar hmin hs0_pos le_rfl
  dsimp only at hs0_lyap
  have htel := sc_large_n_lyapunov_bound hC sched hn hS0 (k := 5) (Ww := Ww) (Wθ := Wθ)
    (E_init := μ ^ 2 * L ^ 2 * (d : ℝ) / (4 * τ) + μ ^ 2 * L * (d : ℝ) / 2)
    (Ezo_in := μ ^ 2 * L * (d : ℝ) / (20 * c * τ) + μ ^ 2 * (d : ℝ) / 5) (c_out := 8)
    (by norm_num) hL (by rw [scArcsT_of_le le_rfl]; exact hWw_ge) (by linarith) hΓ hD0
    (by norm_num) (arcsZOGrad f μ) f hx0 hxTil0 hmin
    (fun r ↦ ⟨(hvalid r).2.1.le, (hvalid r).2.2.2.2.1, (hvalid r).2.2.2.2.2.2.1,
      fun t ↦ ((hvalid r).2.2.2.2.2.2.2.2.2.1 t).le, (hvalid r).2.2.2.2.2.2.2.2.2.2⟩)
    (fun s hs_gt _ ωPrev ↦ by
      have hTs : sched.T s = T0 := by rw [stronglyConvexZOSchedule_T, scArcsT_of_gt hs_gt]
      set ηs : ℝ := (4 / 5 : ℝ) ^ (s - s0 - 1) * D0 / ((s : ℝ) * (n : ℝ) * L)
      have hη : ∀ t ∈ Finset.Icc 1 (sched.T s), sched.η s t = ηs := fun t _ ↦ by
        rw [stronglyConvexZOSchedule_η, scEta_of_gt_ge hs_gt hς]
      have hmem := scZOSchedule_arcsRun_mem hC hn hL hτ hD0 (arcsZOGrad f μ) hx0 hxTil0 (s - 1)
        ωPrev
      have hdesc := zo_scEpoch_descent hC hD0 hfs hμ hc0 hc1 s (Or.inr ⟨hs_gt, hς⟩)
        (by dsimp only [ηs]; positivity) hη hmem.1 hmem.2 hxStar hmin
      dsimp only at hdesc
      rw [show ∑ t ∈ Finset.Icc 1 (sched.T s), (1 + (1 - c) * τ * (2 / (5 * L))) ^ (t - 1) = Ww
          by rw [hTs],
        show ∑ t ∈ Finset.Icc 1 (sched.T s), (1 + τ * (2 / (5 * L)) / 2) ^ (t - 1) = Wθ
          by rw [hTs],
        show (1 + (1 - c) * τ * (2 / (5 * L))) ^ sched.T s = (1 + (1 - c) * τ * γ) ^ T0
          by rw [hTs]] at hdesc
      exact hdesc)
    (by linarith [hs0_lyap])
  refine htel.trans_eq ?_; field_simp [hτ.ne', hc0.ne']; ring

/-- Sharp large-sample zeroth-order bound when `(5 / 4) ≤ scGammaSeqZO (2 / (5 * L)) τ
(2 ^ (epochThreshold n - 1))` (for instance whenever `5 * L / (2 * τ) ≤ n`):
`𝔼[f(x̃^S) - f(x*)] ≤ (4 / 5) ^ (S - s0) * (8 * D0 * (Real.log S + 2) / n) +
3 * μ^2 * L^2 * d / (2 * τ) + 3 * μ^2 * L * d`. -/
theorem arcs_theorem2b_zo_sharp_of_gamma_ge {n d : ℕ} {C : Set (EuclideanSpace ℝ (Fin d))} {D : ℝ}
    (hC : HasBoundedDiam C D) {L τ μ : ℝ} {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hfs : IsStronglyConvexSmoothFiniteSum L τ f g) (hμ : 0 < μ)
    {x0 xTil0 xStar : EuclideanSpace ℝ (Fin d)} (hx0 : x0 ∈ C) (hxTil0 : xTil0 ∈ C)
    (hxStar : xStar ∈ C) (hmin : IsMinOn (finiteSumObj f) C xStar)
    {S : ℕ} (hS0 : epochThreshold n < S) (hς : scVarSigmaZO L τ ≤ (n : ℝ))
    (hΓ : (5 / 4 : ℝ) ≤ scGammaSeqZO (2 / (5 * L)) τ (2 ^ (epochThreshold n - 1))) :
    let D0 := scZOD0 f L x0 xTil0 xStar
    let sched := stronglyConvexZOSchedule n L τ D0
    ∫ ω, (finiteSumObj f (arcsRun C D τ sched (arcsZOGrad f μ) x0 xTil0 S ω).2 -
          finiteSumObj f xStar) ∂arcsMeasure sched.T n S ≤
      (4 / 5 : ℝ) ^ (S - epochThreshold n) * (8 * D0 * (Real.log S + 2) / (n : ℝ)) +
        3 * μ ^ 2 * L ^ 2 * (d : ℝ) / (2 * τ) + 3 * μ ^ 2 * L * (d : ℝ) := by
  dsimp only; have hL := hfs.L_pos; have hτ := hfs.τ_pos
  have hΓ' : (5 / 4 : ℝ) ≤
      (1 + (1 - (1 / 2 : ℝ)) * τ * (2 / (5 * L))) ^ (2 ^ (epochThreshold n - 1)) := by
    rw [scGammaSeqZO_apply] at hΓ; convert hΓ using 2; ring
  have hW : ∑ t ∈ Finset.Icc 1 (2 ^ (epochThreshold n - 1)),
        (1 + (1 - (1 / 2 : ℝ)) * τ * (2 / (5 * L))) ^ (t - 1) ≤
      (8 / 5 : ℝ) * ∑ t ∈ Finset.Icc 1 (2 ^ (epochThreshold n - 1)),
        (1 + τ * (2 / (5 * L)) / 2) ^ (t - 1) := by
    rw [show ∑ t ∈ Finset.Icc 1 (2 ^ (epochThreshold n - 1)),
          (1 + (1 - (1 / 2 : ℝ)) * τ * (2 / (5 * L))) ^ (t - 1) =
        ∑ t ∈ Finset.Icc 1 (2 ^ (epochThreshold n - 1)),
          (1 + τ * (2 / (5 * L)) / 2) ^ (t - 1) from Finset.sum_congr rfl fun t _ ↦ by ring_nf]
    linarith [Finset.sum_nonneg (s := Finset.Icc 1 (2 ^ (epochThreshold n - 1)))
      fun t _ ↦ (by positivity : 0 ≤ (1 + τ * (2 / (5 * L)) / 2) ^ (t - 1))]
  have hbase := zo_large_n_of_param hC hfs hμ (by norm_num : (0 : ℝ) < 1 / 2) le_rfl hS0 hς hΓ' hW
    hx0 hxTil0 hxStar hmin
  have hpow0 : 0 ≤ (4 / 5 : ℝ) ^ (S - epochThreshold n) := by positivity
  have hpow1 : (4 / 5 : ℝ) ^ (S - epochThreshold n) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h1 := mul_le_mul_of_nonneg_right
    (by linarith : 4 * (1 - (4 / 5 : ℝ) ^ (S - epochThreshold n)) ≤ 4)
    (by positivity : 0 ≤ μ ^ 2 * L ^ 2 * (d : ℝ) / (4 * τ) + μ ^ 2 * L * (d : ℝ) / 2)
  have h2 := mul_le_of_le_one_left
    (by positivity : 0 ≤ μ ^ 2 * L ^ 2 * (d : ℝ) / (2 * τ) + μ ^ 2 * L * (d : ℝ)) hpow1
  rw [show μ ^ 2 * L ^ 2 * (d : ℝ) / (8 * (1 / 2 : ℝ) * τ) + μ ^ 2 * L * (d : ℝ) / 2 =
    μ ^ 2 * L ^ 2 * (d : ℝ) / (4 * τ) + μ ^ 2 * L * (d : ℝ) / 2 by ring] at hbase
  linarith [show 4 * (μ ^ 2 * L ^ 2 * (d : ℝ) / (4 * τ) + μ ^ 2 * L * (d : ℝ) / 2) +
    (μ ^ 2 * L ^ 2 * (d : ℝ) / (2 * τ) + μ ^ 2 * L * (d : ℝ)) =
    3 * μ ^ 2 * L ^ 2 * (d : ℝ) / (2 * τ) + 3 * μ ^ 2 * L * (d : ℝ) by
    field_simp [hτ.ne']; ring]

/-- Sharp unconditional large-sample zeroth-order convergence bound for `epochThreshold n < S` and
`scVarSigmaZO L τ ≤ n`:
`𝔼[f(x̃^S) - f(x*)] ≤ (4 / 5) ^ (S - s0) * (8 * D0 * (Real.log S + 2) / n) +
5 * μ^2 * L^2 * d / τ + 3 * μ^2 * L * d`. -/
theorem arcs_theorem2b_zo_sharp {n d : ℕ} {C : Set (EuclideanSpace ℝ (Fin d))} {D : ℝ}
    (hC : HasBoundedDiam C D) {L τ μ : ℝ} {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hfs : IsStronglyConvexSmoothFiniteSum L τ f g) (hμ : 0 < μ)
    {x0 xTil0 xStar : EuclideanSpace ℝ (Fin d)} (hx0 : x0 ∈ C) (hxTil0 : xTil0 ∈ C)
    (hxStar : xStar ∈ C) (hmin : IsMinOn (finiteSumObj f) C xStar)
    {S : ℕ} (hS0 : epochThreshold n < S) (hς : scVarSigmaZO L τ ≤ (n : ℝ)) :
    let D0 := scZOD0 f L x0 xTil0 xStar
    let sched := stronglyConvexZOSchedule n L τ D0
    ∫ ω, (finiteSumObj f (arcsRun C D τ sched (arcsZOGrad f μ) x0 xTil0 S ω).2 -
          finiteSumObj f xStar) ∂arcsMeasure sched.T n S ≤
      (4 / 5 : ℝ) ^ (S - epochThreshold n) * (8 * D0 * (Real.log S + 2) / (n : ℝ)) +
        5 * μ ^ 2 * L ^ 2 * (d : ℝ) / τ + 3 * μ ^ 2 * L * (d : ℝ) := by
  dsimp only; have hL := hfs.L_pos; have hτ := hfs.τ_pos; have hn := hfs.n_pos
  by_cases hΓ : (5 / 4 : ℝ) ≤ scGammaSeqZO (2 / (5 * L)) τ (2 ^ (epochThreshold n - 1))
  · have hs := arcs_theorem2b_zo_sharp_of_gamma_ge hC hfs hμ hx0 hxTil0 hxStar hmin hS0 hς hΓ
    dsimp only at hs; have hnn : 0 ≤ μ ^ 2 * L ^ 2 * (d : ℝ) := by positivity
    have h1 : 3 * μ ^ 2 * L ^ 2 * (d : ℝ) / (2 * τ) ≤ 5 * μ ^ 2 * L ^ 2 * (d : ℝ) / τ := by
      rw [div_le_div_iff₀ (by positivity) hτ]; nlinarith
    linarith
  · push Not at hΓ; rw [scGammaSeqZO_apply] at hΓ
    set T0 : ℕ := 2 ^ (epochThreshold n - 1); set γ : ℝ := 2 / (5 * L)
    have hΓ_ge : (5 / 4 : ℝ) ≤ (1 + (1 - (1 / 10 : ℝ)) * τ * γ) ^ T0 := by
      rw [show (1 + (1 - (1 / 10 : ℝ)) * τ * γ) ^ T0 =
        (1 + (9 / 10 : ℝ) * τ * (2 / (5 * L))) ^ T0 by dsimp only [γ]; ring_nf]
      exact zo_case2_gamma_ge_five_fourths hn hL hτ hς
    have hτγT0 : τ * γ * (T0 : ℝ) < 1 / 2 := by
      linarith [one_add_mul_le_pow_self (by dsimp only [γ]; positivity : 0 ≤ τ * γ / 2) T0]
    have hW : ∑ t ∈ Finset.Icc 1 T0, (1 + (1 - (1 / 10 : ℝ)) * τ * γ) ^ (t - 1) ≤
        (8 / 5 : ℝ) * ∑ t ∈ Finset.Icc 1 T0, (1 + τ * γ / 2) ^ (t - 1) := by
      refine (Finset.sum_le_sum fun t ht ↦ ?_).trans_eq (Finset.mul_sum ..).symm
      have ht_le : t - 1 ≤ T0 := by have := (Finset.mem_Icc.1 ht).2; omega
      have hratio : 1 + (1 - (1 / 10 : ℝ)) * τ * γ ≤
          (1 + (2 / 5 : ℝ) * τ * γ) * (1 + τ * γ / 2) := by
        have hsq : 0 ≤ (1 / 5 : ℝ) * (τ * γ) ^ 2 := by positivity
        linarith [show (1 + (2 / 5 : ℝ) * τ * γ) * (1 + τ * γ / 2) =
          1 + (9 / 10 : ℝ) * τ * γ + (1 / 5 : ℝ) * (τ * γ) ^ 2 by ring]
      have hpow1 : (1 + (1 - (1 / 10 : ℝ)) * τ * γ) ^ (t - 1) ≤
          (1 + (2 / 5 : ℝ) * τ * γ) ^ (t - 1) * (1 + τ * γ / 2) ^ (t - 1) := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by dsimp only [γ]; positivity) hratio _
      have hpow2 : (1 + (2 / 5 : ℝ) * τ * γ) ^ (t - 1) ≤ (1 + (2 / 5 : ℝ) * τ * γ) ^ T0 :=
        pow_le_pow_right₀ (by dsimp only [γ]; linarith [mul_pos hτ (by positivity : 0 < γ)]) ht_le
      have hpow3 : (1 + (2 / 5 : ℝ) * τ * γ) ^ T0 ≤ 8 / 5 := by
        linarith [one_add_pow_le_one_add_two_mul (by dsimp only [γ]; positivity)
          (by linarith : (2 / 5 : ℝ) * τ * γ * (T0 : ℝ) ≤ 1)]
      exact hpow1.trans (mul_le_mul_of_nonneg_right (hpow2.trans hpow3) (by positivity))
    have hbase := zo_large_n_of_param hC hfs hμ (by norm_num : (0 : ℝ) < 1 / 10) (by norm_num)
      hS0 hς hΓ_ge hW hx0 hxTil0 hxStar hmin
    set q : ℝ := (4 / 5 : ℝ) ^ (S - epochThreshold n)
    set a : ℝ := μ ^ 2 * L ^ 2 * (d : ℝ) / τ; set b : ℝ := μ ^ 2 * L * (d : ℝ)
    have hq0 : 0 ≤ q := by positivity
    have hq1 : q ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have ha : 0 ≤ a := by positivity
    have hb : 0 ≤ b := by positivity
    have heq1 : 4 * (1 - q) * (μ ^ 2 * L ^ 2 * (d : ℝ) / (8 * (1 / 10 : ℝ) * τ) + b / 2) +
        q * (μ ^ 2 * L ^ 2 * (d : ℝ) / (2 * τ) + b) = (5 - 9 / 2 * q) * a + (2 - q) * b := by
      dsimp only [a]; field_simp [hτ.ne']; ring
    have heq2 : 5 * μ ^ 2 * L ^ 2 * (d : ℝ) / τ + 3 * μ ^ 2 * L * (d : ℝ) = 5 * a + 3 * b := by
      dsimp only [a, b]; ring
    have hcomb : 4 * (1 - q) * (μ ^ 2 * L ^ 2 * (d : ℝ) / (8 * (1 / 10 : ℝ) * τ) + b / 2) +
        q * (μ ^ 2 * L ^ 2 * (d : ℝ) / (2 * τ) + b) ≤
        5 * μ ^ 2 * L ^ 2 * (d : ℝ) / τ + 3 * μ ^ 2 * L * (d : ℝ) := by rw [heq1, heq2]; nlinarith
    linarith

/-- Large-sample zeroth-order convergence bound: for `epochThreshold n < S` and
`scVarSigmaZO L τ ≤ n`,
`𝔼[f(x̃^S) - f(x*)] ≤ (4 / 5) ^ (S - s0) * (8 * D0 * (Real.log S + 2) / n) +
5 * μ^2 * L^2 * d / τ + 18 * μ^2 * L * d`. -/
theorem arcs_theorem2b_zo {n d : ℕ} {C : Set (EuclideanSpace ℝ (Fin d))} {D : ℝ}
    (hC : HasBoundedDiam C D) {L τ μ : ℝ} {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hfs : IsStronglyConvexSmoothFiniteSum L τ f g) (hμ : 0 < μ)
    {x0 xTil0 xStar : EuclideanSpace ℝ (Fin d)} (hx0 : x0 ∈ C) (hxTil0 : xTil0 ∈ C)
    (hxStar : xStar ∈ C) (hmin : IsMinOn (finiteSumObj f) C xStar)
    {S : ℕ} (hS0 : epochThreshold n < S) (hς : scVarSigmaZO L τ ≤ (n : ℝ)) :
    ∫ ω, (finiteSumObj f (arcsRun C D τ (stronglyConvexZOSchedule n L τ
          (scZOD0 f L x0 xTil0 xStar)) (arcsZOGrad f μ) x0 xTil0 S ω).2 - finiteSumObj f xStar)
        ∂arcsMeasure (stronglyConvexZOSchedule n L τ (scZOD0 f L x0 xTil0 xStar)).T n S ≤
      (4 / 5 : ℝ) ^ (S - epochThreshold n) *
          (8 * scZOD0 f L x0 xTil0 xStar * (Real.log S + 2) / (n : ℝ)) +
        5 * μ ^ 2 * L ^ 2 * (d : ℝ) / τ + 18 * μ ^ 2 * L * (d : ℝ) := by
  have hs := arcs_theorem2b_zo_sharp hC hfs hμ hx0 hxTil0 hxStar hmin hS0 hς
  dsimp only at hs; have hL := hfs.L_pos; linarith [(by positivity : 0 ≤ μ ^ 2 * L * (d : ℝ))]

/-- Large-sample zeroth-order convergence bound (quadratic-in-`d` error form): for
`epochThreshold n < S` and `scVarSigmaZO L τ ≤ n`,
`𝔼[f(x̃^S) - f(x*)] ≤ (4 / 5) ^ (S - s0) * (8 * D0 * (Real.log S + 2) / n) +
5 * μ^2 * L^2 * d * (d + 4) / τ + 12 * μ^2 * L * d`. -/
theorem arcs_theorem2b_zo_thm2 {n d : ℕ} {C : Set (EuclideanSpace ℝ (Fin d))} {D : ℝ}
    (hC : HasBoundedDiam C D) {L τ μ : ℝ} {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hfs : IsStronglyConvexSmoothFiniteSum L τ f g) (hμ : 0 < μ)
    {x0 xTil0 xStar : EuclideanSpace ℝ (Fin d)} (hx0 : x0 ∈ C) (hxTil0 : xTil0 ∈ C)
    (hxStar : xStar ∈ C) (hmin : IsMinOn (finiteSumObj f) C xStar)
    {S : ℕ} (hS0 : epochThreshold n < S) (hς : scVarSigmaZO L τ ≤ (n : ℝ)) :
    ∫ ω, (finiteSumObj f (arcsRun C D τ (stronglyConvexZOSchedule n L τ
          (scZOD0 f L x0 xTil0 xStar)) (arcsZOGrad f μ) x0 xTil0 S ω).2 - finiteSumObj f xStar)
        ∂arcsMeasure (stronglyConvexZOSchedule n L τ (scZOD0 f L x0 xTil0 xStar)).T n S ≤
      (4 / 5 : ℝ) ^ (S - epochThreshold n) *
          (8 * scZOD0 f L x0 xTil0 xStar * (Real.log S + 2) / (n : ℝ)) +
        5 * μ ^ 2 * L ^ 2 * (d : ℝ) * ((d : ℝ) + 4) / τ + 12 * μ ^ 2 * L * (d : ℝ) := by
  have hs := arcs_theorem2b_zo_sharp hC hfs hμ hx0 hxTil0 hxStar hmin hS0 hς
  dsimp only at hs; have hL := hfs.L_pos; have hτ := hfs.τ_pos
  have h1 : 5 * μ ^ 2 * L ^ 2 * (d : ℝ) / τ ≤
      5 * μ ^ 2 * L ^ 2 * (d : ℝ) * ((d : ℝ) + 4) / τ :=
    div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity)
      (by linarith [Nat.cast_nonneg (α := ℝ) d])) hτ.le
  linarith [(by positivity : 0 ≤ μ ^ 2 * L * (d : ℝ))]

end ZerothOrder

end Papers.arxiv_2109_08858

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge Cisneros, Bernard Deconinck, "The
   numerical solution of semidiscrete linear evolution problems on the finite interval using the
   Unified Transform Method", arXiv:2112.01631, https://arxiv.org/abs/2112.01631. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_01631.HeatNeumann
public import Papers.arxiv_2112_01631.SchrodingerDirichlet

/-!
# Semidiscrete Linear Schrödinger Equation with Neumann Boundary Conditions

Formalization of the centered second-order semidiscretization of the linear Schrödinger equation
`q_t = (i / 2) q_{xx}` on `(0, L)` with first-order Neumann boundary stencils, its semidiscrete
Unified Transform Method integral representation, and its continuum limits as `h → 0` in §6.2 of
Cisneros–Deconinck (`arXiv:2112.01631v1`), formalized under standard Lean axioms.

## Main declarations

* `lsDispersion_eq_mul_heatDispersion`, `lsDispersion_zero`: algebraic identity
  `lsDispersion h k = (I / 2) * heatDispersion h k` linking the centered linear Schrödinger and
  heat dispersion relations, and evaluation at `k = 0`.
* `IsLSNeumannSol`, `localRelation_lsNeumann`, `globalRelation_lsNeumann`, `soln1_LS_centered_N`,
  `lsNeumann_system_solve`: semidiscrete Neumann initial-boundary value problem on
  `0 ≤ n ≤ N + 1`, local divergence identity, global relation, pre-elimination inverse Fourier
  representation, and algebraic solution of the `4 × 4` boundary system.
* `integral_lsNeumannRemainder_eq_zero`, `lsNeumannUpperIntegrand`, `lsNeumannLowerIntegrand`,
  `soln_LS_centered_N`, `soln_LS_centered_N_eq_sol`: vanishing of final-time `q̂(±k, T)` remainder
  integrals on `Im k = ±δ` and shifted-contour SD-UTM solution representation.
* `tendsto_timeTransform_lsDispersion`, `tendsto_lsNeumannBoundaryKernel`,
  `tendsto_exp_neg_lsDispersion_mul`: continuum limits as `h → 0` matching the continuous Neumann
  Unified Transform Method kernels.

## Source correspondence

* `main.tex:1691–1710` (`\eqref{LS_prob_N}`, `\eqref{LS_centered_D}`, `\eqref{LR_LS_centered}`,
  `\eqref{GR_LS_centered_N}`, `\eqref{soln1_LS_centered_N}`): `IsLSNeumannSol`,
  `localRelation_lsNeumann`, `globalRelation_lsNeumann`, `soln1_LS_centered_N`.
* `main.tex:1711–1728` (`4 × 4` boundary system and `\eqref{soln_LS_centered_N}`):
  `lsNeumann_system_solve`, `integral_lsNeumannRemainder_eq_zero`, `lsNeumannUpperIntegrand`,
  `lsNeumannLowerIntegrand`, `soln_LS_centered_N`, `soln_LS_centered_N_eq_sol`.
* `main.tex:1729–1738` (`\eqref{soln_LS_cont_FI_Neumann}`): `tendsto_timeTransform_lsDispersion`,
  `tendsto_lsNeumannBoundaryKernel`, `tendsto_exp_neg_lsDispersion_mul`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2112_01631

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped Interval Real

private lemma intCast_add_one_mul_eq {h L : ℝ} {N : ℕ} (hL_eq : ((N : ℝ) + 1) * h = L) :
    (((N : ℤ) + 1 : ℤ) : ℂ) * (h : ℂ) = (L : ℂ) :=
  mod_cast (by push_cast; exact hL_eq : (((N : ℤ) + 1 : ℤ) : ℝ) * h = L)

private lemma intCast_add_two_mul_eq {h L : ℝ} {N : ℕ} (hL_eq : ((N : ℝ) + 1) * h = L) :
    (((N : ℤ) + 2 : ℤ) : ℂ) * (h : ℂ) = (L : ℂ) + (h : ℂ) :=
  mod_cast (by push_cast; linarith [hL_eq] : (((N : ℤ) + 2 : ℤ) : ℝ) * h = L + h)

private lemma exp_neg_mul_exp (a : ℂ) : exp (-a) * exp a = 1 := by
  rw [← Complex.exp_add, neg_add_cancel, exp_zero]

private lemma sdFourier_Icc_zero_add_one (h : ℝ) (N : ℕ) (q : ℤ → ℂ) (k : ℂ) :
    sdFourier h 0 ((N : ℤ) + 1) q k = (h : ℂ) * ∑ m ∈ Finset.Icc 0 (N + 1),
      exp (-I * k * (m : ℂ) * (h : ℂ)) * q (m : ℤ) := by
  have h1 := sdFourier_Icc_zero_natCast h (N + 1) q k
  push_cast at h1; rw [h1]; congr 1
  exact Finset.sum_congr (by ext m; simp only [Finset.mem_range, Finset.mem_Icc]; omega)
    fun _ _ ↦ rfl

private lemma lsNeumannE0_periodic (h : ℝ) (n : ℤ) (T : ℝ) (k : ℂ) :
    exp (I * (k + 2 * (π : ℂ) / ↑h) * ↑n * ↑h) *
        exp (-lsDispersion h (k + 2 * (π : ℂ) / ↑h) * ↑T) =
      exp (I * k * ↑n * ↑h) * exp (-lsDispersion h k * ↑T) := by
  have hp := periodic_exp_I_mul_int h n k; dsimp only at hp
  rw [hp, periodic_lsDispersion h k]

private lemma exp_int_Lh_periodic {h L : ℝ} {N : ℕ} (hL_eq : ((N : ℝ) + 1) * h = L) (c : ℤ) :
    Function.Periodic (fun k : ℂ ↦ exp ((c : ℂ) * I * k * ((L : ℂ) + (h : ℂ))))
      (2 * (π : ℂ) / ↑h) := fun k ↦ by
  have hrew (ζ : ℂ) : (c : ℂ) * I * ζ * ((L : ℂ) + ↑h) =
      I * ζ * ↑(c * ((N : ℤ) + 2)) * ↑h := by
    rw [← intCast_add_two_mul_eq hL_eq]; push_cast; ring
  simpa only [hrew] using periodic_exp_I_mul_int h (c * ((N : ℤ) + 2)) k

private lemma lsNeumann_continuous_div_exp_sub_one {L y : ℝ} (hL : 0 < L) (hy : y ≠ 0)
    {G : ℂ → ℂ} (hG : Differentiable ℂ G) : Continuous fun x : ℝ ↦
      G ((x : ℂ) + ↑y * I) / (exp (2 * I * ((x : ℂ) + ↑y * I) * ↑L) - 1) :=
  (hG.continuous.comp (by fun_prop)).div (by fun_prop) fun _ ↦
    exp_two_I_mul_sub_one_ne_zero_of_im_ne_zero hL (by simpa using hy)

/-- Algebraic factorization `lsDispersion h k = (I / 2) * heatDispersion h k` relating the
centered linear Schrödinger and heat dispersion relations. -/
theorem lsDispersion_eq_mul_heatDispersion (h : ℝ) (k : ℂ) :
    lsDispersion h k = (I / 2) * heatDispersion h k := by
  rw [lsDispersion_apply, heatDispersion_apply, mul_div_assoc]

/-- Evaluation of `lsDispersion` at spectral origin `k = 0`. -/
theorem lsDispersion_zero (h : ℝ) : lsDispersion h 0 = 0 := by
  rw [lsDispersion_apply]; norm_num

/-! ### 1. Semidiscrete LS Neumann IBVP, Local/Global Relations, and `4 × 4` System -/

section GlobalRelationAndUTM

/-- Semidiscrete centered linear Schrödinger Neumann initial-boundary value problem on
`0 ≤ n ≤ N + 1` over `[0, T]` with first-order backward/forward Neumann boundary stencils. -/
def IsLSNeumannSol (h : ℝ) (N : ℕ) (φ : ℤ → ℂ) (u₁ v₁ : ℝ → ℂ) (T : ℝ)
    (q : ℤ → ℝ → ℂ) : Prop :=
  (∀ n ∈ Finset.Icc (0 : ℤ) ((N : ℤ) + 1), ∀ t ∈ Icc (0 : ℝ) T,
    HasDerivAt (q n) ((I / 2) * (q (n + 1) t - 2 * q n t + q (n - 1) t) / (h : ℂ) ^ 2) t) ∧
  (∀ n ∈ Finset.Icc (0 : ℤ) ((N : ℤ) + 1), q n 0 = φ n) ∧
  (∀ t ∈ Icc (0 : ℝ) T, (q 0 t - q (-1) t) / (h : ℂ) = u₁ t) ∧
  (∀ t ∈ Icc (0 : ℝ) T, (q ((N : ℤ) + 2) t - q ((N : ℤ) + 1) t) / (h : ℂ) = v₁ t)

/-- Definitional formula for `IsLSNeumannSol`. -/
theorem isLSNeumannSol_def (h : ℝ) (N : ℕ) (φ : ℤ → ℂ) (u₁ v₁ : ℝ → ℂ) (T : ℝ)
    (q : ℤ → ℝ → ℂ) : IsLSNeumannSol h N φ u₁ v₁ T q =
      ((∀ n ∈ Finset.Icc (0 : ℤ) ((N : ℤ) + 1), ∀ t ∈ Icc (0 : ℝ) T,
        HasDerivAt (q n) ((I / 2) * (q (n + 1) t - 2 * q n t + q (n - 1) t) / (h : ℂ) ^ 2) t) ∧
      (∀ n ∈ Finset.Icc (0 : ℤ) ((N : ℤ) + 1), q n 0 = φ n) ∧
      (∀ t ∈ Icc (0 : ℝ) T, (q 0 t - q (-1) t) / (h : ℂ) = u₁ t) ∧
      (∀ t ∈ Icc (0 : ℝ) T, (q ((N : ℤ) + 2) t - q ((N : ℤ) + 1) t) / (h : ℂ) = v₁ t)) := by
  rfl

/-- Definitional equivalence for `IsLSNeumannSol`. -/
@[simp, grind =]
theorem isLSNeumannSol_iff (h : ℝ) (N : ℕ) (φ : ℤ → ℂ) (u₁ v₁ : ℝ → ℂ) (T : ℝ)
    (q : ℤ → ℝ → ℂ) : IsLSNeumannSol h N φ u₁ v₁ T q ↔
      (∀ n ∈ Finset.Icc (0 : ℤ) ((N : ℤ) + 1), ∀ t ∈ Icc (0 : ℝ) T,
        HasDerivAt (q n) ((I / 2) * (q (n + 1) t - 2 * q n t + q (n - 1) t) / (h : ℂ) ^ 2) t) ∧
      (∀ n ∈ Finset.Icc (0 : ℤ) ((N : ℤ) + 1), q n 0 = φ n) ∧
      (∀ t ∈ Icc (0 : ℝ) T, (q 0 t - q (-1) t) / (h : ℂ) = u₁ t) ∧
      (∀ t ∈ Icc (0 : ℝ) T, (q ((N : ℤ) + 2) t - q ((N : ℤ) + 1) t) / (h : ℂ) = v₁ t) := by
  rfl

/-- Local divergence relation for the centered semidiscrete linear Schrödinger Neumann problem on
`0 ≤ n ≤ N + 1`. -/
theorem localRelation_lsNeumann {h : ℝ} {N : ℕ} {φ : ℤ → ℂ} {u₁ v₁ : ℝ → ℂ} {T : ℝ}
    {q : ℤ → ℝ → ℂ} (hq : IsLSNeumannSol h N φ u₁ v₁ T q) (k : ℂ) {n : ℤ}
    (hn : n ∈ Finset.Icc (0 : ℤ) ((N : ℤ) + 1)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    HasDerivAt (fun τ : ℝ ↦ exp (-I * k * (n : ℂ) * (h : ℂ)) *
        exp (lsDispersion h k * ↑τ) * q n τ)
      (exp (lsDispersion h k * ↑t) * shiftOp (lsFlux h k q t) n) t := by
  refine hasDerivAt_exp_mul_shift (hq.1 n hn t ht) ?_
  have he (s : ℤ) : exp (-I * k * ↑(n + s) * ↑h) =
      exp (-I * k * ↑n * ↑h) * exp (-I * k * ↑s * ↑h) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [shiftOp_apply, lsFlux_apply, lsFlux_apply, add_sub_cancel_right, lsDispersion_apply, he 1,
    show n - 1 = n + (-1) by ring, he (-1)]
  simp only [Int.cast_one, Int.cast_neg, mul_one, mul_neg, neg_mul, neg_neg,
    div_eq_mul_inv, mul_inv]; ring

/-- Global relation for the centered semidiscrete linear Schrödinger Neumann problem on
`0 ≤ n ≤ N + 1`. -/
theorem globalRelation_lsNeumann {h L : ℝ} {N : ℕ} (hh : h ≠ 0)
    (hL_eq : ((N : ℝ) + 1) * h = L) {φ : ℤ → ℂ} {u₁ v₁ : ℝ → ℂ} {T : ℝ} (hT : 0 ≤ T)
    {q : ℤ → ℝ → ℂ} (hq : IsLSNeumannSol h N φ u₁ v₁ T q)
    (hu₁ : IntervalIntegrable u₁ volume 0 T) (hv₁ : IntervalIntegrable v₁ volume 0 T) (k : ℂ) :
    exp (lsDispersion h k * ↑T) * sdFourier h 0 ((N : ℤ) + 1) (fun n ↦ q n T) k -
      sdFourier h 0 ((N : ℤ) + 1) φ k -
      (I / 2) * ((leftTimeTransform (-1) q (lsDispersion h k) T -
        exp (I * k * (h : ℂ)) * leftTimeTransform 0 q (lsDispersion h k) T +
        exp (-I * k * (L : ℂ)) * (rightTimeTransform N 1 q (lsDispersion h k) T -
          exp (-I * k * (h : ℂ)) * rightTimeTransform N 0 q (lsDispersion h k) T)) /
        (h : ℂ)) = 0 := by
  rcases hq with ⟨hq1, hq2, hq3, hq4⟩; let W := lsDispersion h k
  let E (m : ℤ) := (I / (2 * (h : ℂ) ^ 2)) * exp (-I * k * ↑m * ↑h)
  have hcont (m : ℤ) (h0 : 0 ≤ m) (hN : m ≤ (N : ℤ) + 1) :
      IntervalIntegrable (q m) volume 0 T :=
    ContinuousOn.intervalIntegrable_of_Icc hT fun τ hτ ↦
      (hq1 m (Finset.mem_Icc.mpr ⟨h0, hN⟩) τ hτ).continuousAt.continuousWithinAt
  have hq_int (m : ℤ) (h0 : -1 ≤ m) (hN : m ≤ (N : ℤ) + 2) :
      IntervalIntegrable (q m) volume 0 T := by
    have hI {τ} (hτ : τ ∈ Ι 0 T) := Ioc_subset_Icc_self (uIoc_of_le hT ▸ hτ)
    rcases eq_or_lt_of_le h0 with rfl | _
    · have hcon : (fun τ ↦ q 0 τ - (h : ℂ) * u₁ τ) =ᵐ[volume.restrict (Ι 0 T)] q (-1) :=
        ae_restrict_of_forall_mem measurableSet_uIoc fun τ hτ ↦ by
          have hst := (div_eq_iff (ofReal_ne_zero.mpr hh)).mp (hq3 τ (hI hτ))
          linear_combination hst
      exact ((hcont 0 le_rfl (by omega)).sub (hu₁.const_mul (h : ℂ))).congr_ae hcon
    rcases eq_or_lt_of_le hN with rfl | _
    · have hcon : (fun τ ↦ q ((N : ℤ) + 1) τ + (h : ℂ) * v₁ τ) =ᵐ[volume.restrict (Ι 0 T)]
          q ((N : ℤ) + 2) :=
        ae_restrict_of_forall_mem measurableSet_uIoc fun τ hτ ↦ by
          have hst := (div_eq_iff (ofReal_ne_zero.mpr hh)).mp (hq4 τ (hI hτ))
          linear_combination -hst
      exact ((hcont ((N : ℤ) + 1) (by omega) le_rfl).add (hv₁.const_mul (h : ℂ))).congr_ae hcon
    exact hcont m (by omega) (by omega)
  have hB_eq (m : ℤ) : (fun τ ↦ lsFlux h k q τ m) = (fun τ ↦ E (m - 1) * q m τ) +
      fun τ ↦ (-E m) * q (m - 1) τ :=
    funext fun _ ↦ by simp only [Pi.add_apply, lsFlux_apply, E]; ring
  have hglob := globalRelation_of_localRelation (h := h) (T := T) (k := k) (W := W) (a := 0)
    (b := (N : ℤ) + 1) (q := q) (B := lsFlux h k q) (by omega) (fun n hn τ hτ ↦
      localRelation_lsNeumann ⟨hq1, hq2, hq3, hq4⟩ k hn (uIcc_of_le hT ▸ hτ)) fun m hm ↦ by
    simp only [Finset.mem_Icc] at hm; rw [hB_eq m]
    exact ((hq_int m (by omega) hm.2).const_mul _).add
      ((hq_int (m - 1) (by omega) (by omega)).const_mul _)
  have hB_tt {m : ℤ} (h0 : 0 ≤ m) (hN : m ≤ (N : ℤ) + 2) := by
    have := timeTransform_add ((hq_int m (by omega) hN).const_mul (E (m - 1)))
      ((hq_int (m - 1) (by omega) (by omega)).const_mul (-E m)) (W := W)
    rw [← hB_eq m, timeTransform_const_mul, timeTransform_const_mul] at this; exact this
  have hB0 := hB_tt (m := 0) le_rfl (by omega)
  have hBN := hB_tt (m := (N : ℤ) + 2) (by omega) le_rfl
  have hL_c := intCast_add_one_mul_eq hL_eq
  have hrt1 : timeTransform (q ((N : ℤ) + 2)) W 0 T = rightTimeTransform N 1 q W T := by
    rw [rightTimeTransform_eq_timeTransform, show (N : ℤ) + 1 + 1 = (N : ℤ) + 2 by ring]
  have hrt0 : timeTransform (q ((N : ℤ) + 1)) W 0 T = rightTimeTransform N 0 q W T := by
    rw [rightTimeTransform_eq_timeTransform, add_zero]
  simp only [E, zero_sub, Int.cast_neg, Int.cast_one, mul_neg, mul_one, Int.cast_zero,
    mul_zero, zero_mul, exp_zero, show ((N : ℤ) + 2 - 1 : ℤ) = (N : ℤ) + 1 by ring,
    ← leftTimeTransform_eq_timeTransform, hrt1, hrt0] at hB0 hBN
  rw [show -(-I * k) * (h : ℂ) = I * k * ↑h by ring] at hB0
  rw [show -I * k * ↑((N : ℤ) + 1) * ↑h = -I * k * ↑L by rw [mul_assoc (-I * k), hL_c],
    show -I * k * ↑((N : ℤ) + 2) * ↑h = -I * k * ↑L + -I * k * ↑h by
      rw [← hL_c]; push_cast; ring, Complex.exp_add] at hBN
  rw [sdFourier_congr hq2 k, show (N : ℤ) + 1 + 1 = (N : ℤ) + 2 by ring] at hglob
  rw [hglob, hB0, hBN]
  field_simp [ofReal_ne_zero.mpr hh]; ring

/-- Pre-elimination inverse Fourier integral representation for the centered semidiscrete linear
Schrödinger Neumann problem on `0 ≤ n ≤ N + 1` before contour deformation and elimination of the
nodal boundary transforms. -/
theorem soln1_LS_centered_N {h L : ℝ} {N : ℕ} (hh : 0 < h)
    (hL_eq : ((N : ℝ) + 1) * h = L) {φ : ℤ → ℂ} {u₁ v₁ : ℝ → ℂ} {T : ℝ} (hT : 0 ≤ T)
    {q : ℤ → ℝ → ℂ} (hq : IsLSNeumannSol h N φ u₁ v₁ T q)
    (hu₁ : IntervalIntegrable u₁ volume 0 T) (hv₁ : IntervalIntegrable v₁ volume 0 T)
    {n : ℤ} (hn₁ : 0 ≤ n) (hn₂ : n ≤ (N : ℤ) + 1) :
    q n T =
      sdInvFourier h n (fun k ↦ exp (-lsDispersion h k * ↑T) *
        sdFourier h 0 ((N : ℤ) + 1) φ k) +
      sdInvFourier h n (fun k ↦ exp (-lsDispersion h k * ↑T) *
        ((I / 2) * ((leftTimeTransform (-1) q (lsDispersion h k) T -
          exp (I * k * ↑h) * leftTimeTransform 0 q (lsDispersion h k) T) / ↑h))) +
      sdInvFourier h n (fun k ↦ exp (-lsDispersion h k * ↑T) *
        ((I / 2) * (exp (-I * k * ↑L) * (rightTimeTransform N 1 q (lsDispersion h k) T -
          exp (-I * k * ↑h) * rightTimeTransform N 0 q (lsDispersion h k) T) / ↑h))) := by
  let F₁ : ℂ → ℂ := fun k ↦ exp (-lsDispersion h k * ↑T) * sdFourier h 0 ((N : ℤ) + 1) φ k
  let F₂ : ℂ → ℂ := fun k ↦ exp (-lsDispersion h k * ↑T) *
    ((I / 2) * ((leftTimeTransform (-1) q (lsDispersion h k) T -
      exp (I * k * ↑h) * leftTimeTransform 0 q (lsDispersion h k) T) / ↑h))
  let F₃ : ℂ → ℂ := fun k ↦ exp (-lsDispersion h k * ↑T) *
    ((I / 2) * (exp (-I * k * ↑L) * (rightTimeTransform N 1 q (lsDispersion h k) T -
      exp (-I * k * ↑h) * rightTimeTransform N 0 q (lsDispersion h k) T) / ↑h))
  have hc1 : Continuous F₁ := (by dsimp only [F₁]; fun_prop : Differentiable ℂ F₁).continuous
  have hc2 : Continuous F₂ := (by
    dsimp only [F₂]; simp only [leftTimeTransform_eq_timeTransform]; fun_prop :
      Differentiable ℂ F₂).continuous
  have hc3 : Continuous F₃ := (by
    dsimp only [F₃]; simp only [rightTimeTransform_eq_timeTransform]; fun_prop :
      Differentiable ℂ F₃).continuous
  have hi (F : ℂ → ℂ) (hF : Continuous F) : IntervalIntegrable
      (fun k : ℝ ↦ exp (I * ↑k * ↑n * ↑h) * F ↑k) volume (-(π / h)) (π / h) :=
    ((by fun_prop : Continuous fun k : ℝ ↦ exp (I * ↑k * ↑n * ↑h)).mul
      (hF.comp continuous_ofReal)).intervalIntegrable _ _
  have hsum : sdFourier h 0 ((N : ℤ) + 1) (fun m ↦ q m T) = F₁ + F₂ + F₃ :=
    funext fun k ↦ by
      have hm := congrArg (exp (-lsDispersion h k * ↑T) * ·)
        (globalRelation_lsNeumann hh.ne' hL_eq hT hq hu₁ hv₁ k)
      have hinv : exp (-lsDispersion h k * ↑T) * exp (lsDispersion h k * ↑T) = 1 := by
        rw [neg_mul, exp_neg_mul_exp]
      simp only [mul_zero, Pi.add_apply] at hm ⊢; dsimp only [F₁, F₂, F₃] at hm ⊢
      linear_combination hm - sdFourier h 0 ((N : ℤ) + 1) (fun m ↦ q m T) k * hinv
  have hinv := sdInvFourier_sdFourier hh (a := 0) (b := (N : ℤ) + 1) (fun m ↦ q m T) hn₁ hn₂
  rw [hsum, sdInvFourier_add (hi _ (hc1.add hc2)) (hi _ hc3),
    sdInvFourier_add (hi F₁ hc1) (hi F₂ hc2)] at hinv
  exact hinv.symm

/-- Algebraic solution of the `4 × 4` linear Schrödinger Neumann boundary system combining the
global relations at `k` and `-k` with `(f₀ - f_{-1}) / h = U₁` and `(g₁ - g₀) / h = V₁`. -/
theorem lsNeumann_system_solve {h L : ℝ} {k W fm1 f₀ g₀ g₁ qT qTn q0 q0n U₁ V₁ : ℂ}
    (hh : (h : ℂ) ≠ 0) (hden : exp (2 * I * k * ((L : ℂ) + (h : ℂ))) - 1 ≠ 0)
    (heq₁ : exp W * qT - q0 - (I / 2) * ((fm1 - exp (I * k * (h : ℂ)) * f₀ +
      exp (-I * k * (L : ℂ)) * (g₁ - exp (-I * k * (h : ℂ)) * g₀)) / (h : ℂ)) = 0)
    (heq₂ : exp W * qTn - q0n - (I / 2) * ((fm1 - exp (-I * k * (h : ℂ)) * f₀ +
      exp (I * k * (L : ℂ)) * (g₁ - exp (I * k * (h : ℂ)) * g₀)) / (h : ℂ)) = 0)
    (hf : (f₀ - fm1) / (h : ℂ) = U₁) (hg : (g₁ - g₀) / (h : ℂ) = V₁) :
    (I / 2) * ((fm1 - exp (I * k * (h : ℂ)) * f₀) / (h : ℂ)) =
      (exp (2 * I * k * ((L : ℂ) + (h : ℂ))) * exp W * qT -
        exp (2 * I * k * ((L : ℂ) + (h : ℂ))) * q0 + exp (I * k * (h : ℂ)) * exp W * qTn -
        exp (I * k * (h : ℂ)) * q0n + (I / 2) * (1 + exp (I * k * (h : ℂ))) * U₁ -
        (I / 2) * (exp (I * k * ((L : ℂ) + (h : ℂ))) +
          exp (I * k * ((L : ℂ) + 2 * (h : ℂ)))) * V₁) /
        (exp (2 * I * k * ((L : ℂ) + (h : ℂ))) - 1) ∧
    (I / 2) * (exp (-I * k * (L : ℂ)) * (g₁ - exp (-I * k * (h : ℂ)) * g₀) / (h : ℂ)) =
      (-exp (I * k * (h : ℂ)) * exp W * qTn + exp (I * k * (h : ℂ)) * q0n -
        exp W * qT + q0 - (I / 2) * (1 + exp (I * k * (h : ℂ))) * U₁ +
        (I / 2) * (exp (I * k * ((L : ℂ) + (h : ℂ))) +
          exp (I * k * ((L : ℂ) + 2 * (h : ℂ)))) * V₁) /
        (exp (2 * I * k * ((L : ℂ) + (h : ℂ))) - 1) := by
  have hsol := heatNeumann_system_solve (h := h) (L := L) (k := k) (W := W)
    (fm1 := (I / 2) * fm1) (f₀ := (I / 2) * f₀) (g₀ := (I / 2) * g₀) (g₁ := (I / 2) * g₁)
    (qT := qT) (qTn := qTn) (q0 := q0) (q0n := q0n) (U₁ := (I / 2) * U₁) (V₁ := (I / 2) * V₁)
    hh hden
    (by rw [← heq₁]; ring) (by rw [← heq₂]; ring)
    (by rw [← mul_sub, mul_div_assoc, hf]) (by rw [← mul_sub, mul_div_assoc, hg])
  refine ⟨?_, ?_⟩
  · rw [show (I / 2) * ((fm1 - exp (I * k * ↑h) * f₀) / ↑h) =
        ((I / 2) * fm1 - exp (I * k * ↑h) * ((I / 2) * f₀)) / ↑h by ring, hsol.1]
    congr 1; ring
  · rw [show (I / 2) * (exp (-I * k * ↑L) * (g₁ - exp (-I * k * ↑h) * g₀) / ↑h) =
        exp (-I * k * ↑L) * ((I / 2) * g₁ - exp (-I * k * ↑h) * ((I / 2) * g₀)) / ↑h by ring,
      hsol.2]
    congr 1; ring

private def lsNeumannExpModeDiv (h L : ℝ) (r : ℤ) (k : ℂ) : ℂ :=
  exp (I * k * ↑r * ↑h) / (exp (2 * I * k * ↑L) - 1)

private lemma lsNeumann_integral_exp_pos_div_eq_zero {h L δ : ℝ} {N : ℕ} (hh : 0 < h) (hL : 0 < L)
    (hδ : 0 < δ) (hL_eq : ((N : ℝ) + 1) * h = L) {r : ℤ} (hr : 1 ≤ r) :
    ∫ x : ℝ in -(π / h)..π / h, lsNeumannExpModeDiv h (L + h) r ((x : ℂ) + ↑δ * I) = 0 := by
  have hLp : 0 < L + h := by positivity
  have hhol : DifferentiableOn ℂ (lsNeumannExpModeDiv h (L + h) r) {z : ℂ | δ ≤ z.im} :=
    (Differentiable.differentiableOn (by fun_prop)).div (Differentiable.differentiableOn
      (by fun_prop)) fun z hz ↦
      exp_two_I_mul_sub_one_ne_zero_of_im_ne_zero hLp (by linarith [show δ ≤ z.im from hz])
  refine intervalIntegral_eq_zero_of_periodic_tendsto_atTop hh (fun k ↦ by
    have h1 := periodic_exp_I_mul_int h r k
    have h2 := exp_int_Lh_periodic hL_eq 2 k
    dsimp only at h1 h2; simp only [Int.cast_ofNat] at h2
    simp only [lsNeumannExpModeDiv, ofReal_add, h1, h2])
    (hhol.mono fun _ hz ↦ (mem_reProdIm.mp hz).2).continuousOn
    (hhol.mono fun _ hz ↦ (mem_reProdIm.mp hz).2.le) ?_ (by
      simpa [neg_mul] using
        (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.atBot_mul_const hh)).const_mul 2)
  filter_upwards [(eventually_ge_atTop (1 : ℝ)).and ((Real.tendsto_exp_atBot.comp
    ((tendsto_id.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0)).atBot_mul_const
      hLp)).eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2))] with R ⟨_, hRe⟩ x _
  have hden : (1 / 2 : ℝ) ≤ ‖exp (2 * I * ((x : ℂ) + ↑R * I) * ↑(L + h)) - 1‖ := by
    have hle := norm_sub_norm_le 1 (exp (2 * I * ((x : ℂ) + ↑R * I) * ↑(L + h)))
    rw [norm_one, norm_sub_rev, norm_exp, (by simp [mul_re] :
      (2 * I * ((x : ℂ) + ↑R * I) * ↑(L + h)).re = -2 * R * (L + h))] at hle
    dsimp at hRe; linarith
  have hnum : ‖exp (I * ((x : ℂ) + ↑R * I) * ↑r * ↑h)‖ ≤ Real.exp (-R * h) := by
    rw [norm_exp_I_mul_add_mul_I]; exact Real.exp_le_exp.mpr
      (by nlinarith [mul_pos (by linarith : (0 : ℝ) < R) hh, (by exact_mod_cast hr : (1 : ℝ) ≤ r)])
  rw [lsNeumannExpModeDiv, norm_div]
  exact (div_le_div₀ (Real.exp_pos _).le hnum (by norm_num) hden).trans_eq (by rw [neg_mul]; ring)

private lemma lsNeumann_integral_exp_neg_div_eq_zero {h L δ : ℝ} {N : ℕ} (hh : 0 < h) (hL : 0 < L)
    (hδ : 0 < δ) (hL_eq : ((N : ℝ) + 1) * h = L) {r : ℤ} (hr : r ≤ 2 * ↑N + 3) :
    ∫ x : ℝ in -(π / h)..π / h, lsNeumannExpModeDiv h (L + h) r ((x : ℂ) - ↑δ * I) = 0 := by
  have hrew (x : ℝ) : lsNeumannExpModeDiv h (L + h) r ((x : ℂ) - ↑δ * I) =
      -lsNeumannExpModeDiv h (L + h) (2 * ↑N + 4 - r) (((-x : ℝ) : ℂ) + ↑δ * I) := by
    let w : ℂ := ((-x : ℝ) : ℂ) + ↑δ * I
    rw [lsNeumannExpModeDiv, lsNeumannExpModeDiv, show (x : ℂ) - ↑δ * I = -w by
      dsimp only [w]; push_cast; ring, ← mul_div_mul_right _ _ (exp_ne_zero (2 * I * w * ↑(L + h))),
      ← Complex.exp_add, show I * (-w) * ↑r * ↑h + 2 * I * w * ↑(L + h) =
      I * w * ↑(2 * (N : ℤ) + 4 - r) * ↑h by
        rw [ofReal_add, ← intCast_add_two_mul_eq hL_eq]; push_cast; ring,
      sub_mul, one_mul, ← Complex.exp_add, show 2 * I * (-w) * ↑(L + h) + 2 * I * w * ↑(L + h) =
      0 by ring, exp_zero, show (1 : ℂ) - exp (2 * I * w * ↑(L + h)) =
      -(exp (2 * I * w * ↑(L + h)) - 1) by ring, div_neg]
  have hcomp := intervalIntegral.integral_comp_neg (a := -(π / h)) (b := π / h)
    (fun y : ℝ ↦ lsNeumannExpModeDiv h (L + h) (2 * ↑N + 4 - r) ((y : ℂ) + ↑δ * I))
  rw [neg_neg] at hcomp; rw [intervalIntegral.integral_congr (fun x _ ↦ hrew x),
    intervalIntegral.integral_neg, hcomp,
    lsNeumann_integral_exp_pos_div_eq_zero hh hL hδ hL_eq (by omega), neg_zero]

/-- Exact vanishing of the upper (`Im k = +δ`) and lower (`Im k = -δ`) final-time `q̂(±k, T)`
remainder integrals for all nodes `0 ≤ n ≤ N + 1` and shift heights `δ > 0`. -/
theorem integral_lsNeumannRemainder_eq_zero {h L δ : ℝ} {N : ℕ} (hh : 0 < h) (hL : 0 < L)
    (hδ : 0 < δ) (hL_eq : ((N : ℝ) + 1) * h = L) {n : ℤ} (hn₁ : 0 ≤ n) (hn₂ : n ≤ (N : ℤ) + 1)
    (qT : ℤ → ℂ) :
    (∫ x : ℝ in -(π / h)..π / h, exp (I * ((x : ℂ) + ↑δ * I) * ↑n * ↑h) *
      (exp (2 * I * ((x : ℂ) + ↑δ * I) * (↑L + ↑h)) * sdFourier h 0 ((N : ℤ) + 1) qT ((x : ℂ) +
        ↑δ * I) + exp (I * ((x : ℂ) + ↑δ * I) * ↑h) * sdFourier h 0 ((N : ℤ) + 1) qT (-((x : ℂ) +
        ↑δ * I))) / (exp (2 * I * ((x : ℂ) + ↑δ * I) * (↑L + ↑h)) - 1)) = 0 ∧
    (∫ x : ℝ in -(π / h)..π / h, exp (I * ((x : ℂ) - ↑δ * I) * ↑n * ↑h) *
      (-exp (I * ((x : ℂ) - ↑δ * I) * ↑h) * sdFourier h 0 ((N : ℤ) + 1) qT (-((x : ℂ) - ↑δ * I)) -
        sdFourier h 0 ((N : ℤ) + 1) qT ((x : ℂ) - ↑δ * I)) /
        (exp (2 * I * ((x : ℂ) - ↑δ * I) * (↑L + ↑h)) - 1)) = 0 := by
  have hsd_neg (k : ℂ) : sdFourier h 0 ((N : ℤ) + 1) qT (-k) = ↑h * ∑ m ∈ Finset.Icc 0 (N + 1),
      exp (I * k * ↑m * ↑h) * qT ↑m := by
    simpa [mul_neg, neg_mul, neg_neg] using sdFourier_Icc_zero_add_one h N qT (-k)
  have hLp : 0 < L + h := by positivity
  have hsum_zero {y : ℝ} (hy : y ≠ 0) (s : ℂ) (a b : ℕ → ℤ)
      (ha : ∀ m ∈ Finset.Icc 0 (N + 1),
        ∫ x in -(π / h)..π / h, lsNeumannExpModeDiv h (L + h) (a m) ((x : ℂ) + ↑y * I) = 0)
      (hb : ∀ m ∈ Finset.Icc 0 (N + 1),
        ∫ x in -(π / h)..π / h, lsNeumannExpModeDiv h (L + h) (b m) ((x : ℂ) + ↑y * I) = 0)
      {lhs : ℝ → ℂ} (hlhs : ∀ x : ℝ, lhs x = ∑ m ∈ Finset.Icc 0 (N + 1), s * (h : ℂ) * qT ↑m *
        (lsNeumannExpModeDiv h (L + h) (a m) ((x : ℂ) + ↑y * I) +
          lsNeumannExpModeDiv h (L + h) (b m) ((x : ℂ) + ↑y * I))) :
      ∫ x in -(π / h)..π / h, lhs x = 0 := by
    have hc (r : ℤ) : IntervalIntegrable (fun x : ℝ ↦
        lsNeumannExpModeDiv h (L + h) r ((x : ℂ) + ↑y * I)) volume (-(π / h)) (π / h) :=
      (lsNeumann_continuous_div_exp_sub_one hLp hy
        (G := fun ζ ↦ exp (I * ζ * (r : ℂ) * (h : ℂ))) (by fun_prop)).intervalIntegrable _ _
    rw [intervalIntegral.integral_congr (fun x _ ↦ hlhs x), intervalIntegral.integral_finsetSum
      (f := fun (m : ℕ) (x : ℝ) ↦ s * (h : ℂ) * qT ↑m *
        (lsNeumannExpModeDiv h (L + h) (a m) ((x : ℂ) + ↑y * I) +
          lsNeumannExpModeDiv h (L + h) (b m) ((x : ℂ) + ↑y * I)))
      fun m _ ↦ ((hc (a m)).add (hc (b m))).const_mul _]
    exact Finset.sum_eq_zero fun m hm ↦ by simp [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (hc (a m)) (hc (b m)), ha m hm, hb m hm]
  refine ⟨hsum_zero hδ.ne' 1 (fun m ↦ n - ↑m + 2 * ↑N + 4) (fun m ↦ n + ↑m + 1)
      (fun m hm ↦ lsNeumann_integral_exp_pos_div_eq_zero hh hL hδ hL_eq (by simp at hm; omega))
      (fun m hm ↦ lsNeumann_integral_exp_pos_div_eq_zero hh hL hδ hL_eq (by simp at hm; omega))
      fun x ↦ ?_,
    hsum_zero (neg_ne_zero.mpr hδ.ne') (-1) (fun m ↦ n + ↑m + 1) (fun m ↦ n - ↑m)
      (fun m hm ↦ by simpa only [ofReal_neg, neg_mul, ← sub_eq_add_neg] using
        lsNeumann_integral_exp_neg_div_eq_zero hh hL hδ hL_eq (by simp at hm; omega))
      (fun m hm ↦ by simpa only [ofReal_neg, neg_mul, ← sub_eq_add_neg] using
        lsNeumann_integral_exp_neg_div_eq_zero hh hL hδ hL_eq (by simp at hm; omega))
      fun x ↦ ?_⟩
  · set k : ℂ := (x : ℂ) + ↑δ * I; rw [hsd_neg, sdFourier_Icc_zero_add_one]
    have hpull : exp (I * k * ↑n * ↑h) *
        (exp (2 * I * k * (↑L + ↑h)) *
            (↑h * ∑ m ∈ Finset.Icc 0 (N + 1), exp (-I * k * ↑m * ↑h) * qT ↑m) +
          exp (I * k * ↑h) * (↑h * ∑ m ∈ Finset.Icc 0 (N + 1), exp (I * k * ↑m * ↑h) * qT ↑m)) /
        (exp (2 * I * k * (↑L + ↑h)) - 1) =
        ∑ m ∈ Finset.Icc 0 (N + 1), (1 : ℂ) * ↑h * qT ↑m *
          ((exp (I * k * ↑n * ↑h) * exp (2 * I * k * (↑L + ↑h)) * exp (-I * k * ↑m * ↑h)) /
            (exp (2 * I * k * (↑L + ↑h)) - 1) +
          (exp (I * k * ↑n * ↑h) * exp (I * k * ↑h) * exp (I * k * ↑m * ↑h)) /
            (exp (2 * I * k * (↑L + ↑h)) - 1)) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun m _ ↦ by ring
    rw [hpull]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [lsNeumannExpModeDiv, ofReal_add]
    have hexp1 : exp (I * k * ↑n * ↑h) * exp (2 * I * k * (↑L + ↑h)) * exp (-I * k * ↑m * ↑h) =
        exp (I * k * ↑(n - (m : ℤ) + 2 * ↑N + 4) * ↑h) := by
      rw [← Complex.exp_add, ← Complex.exp_add, ← intCast_add_two_mul_eq hL_eq]
      congr 1; push_cast; ring
    have hexp2 : exp (I * k * ↑n * ↑h) * exp (I * k * ↑h) * exp (I * k * ↑m * ↑h) =
        exp (I * k * ↑(n + (m : ℤ) + 1) * ↑h) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
    rw [hexp1, hexp2]
  · set k : ℂ := (x : ℂ) - ↑δ * I
    rw [show (x : ℂ) + ((-δ : ℝ) : ℂ) * I = k by dsimp only [k]; push_cast; ring, hsd_neg,
      sdFourier_Icc_zero_add_one]
    have hpull : exp (I * k * ↑n * ↑h) *
        (-exp (I * k * ↑h) * (↑h * ∑ m ∈ Finset.Icc 0 (N + 1), exp (I * k * ↑m * ↑h) * qT ↑m) -
          ↑h * ∑ m ∈ Finset.Icc 0 (N + 1), exp (-I * k * ↑m * ↑h) * qT ↑m) /
        (exp (2 * I * k * ↑(L + h)) - 1) =
        ∑ m ∈ Finset.Icc 0 (N + 1), (-1 : ℂ) * ↑h * qT ↑m *
          ((exp (I * k * ↑n * ↑h) * exp (I * k * ↑h) * exp (I * k * ↑m * ↑h)) /
            (exp (2 * I * k * ↑(L + h)) - 1) +
          (exp (I * k * ↑n * ↑h) * exp (-I * k * ↑m * ↑h)) /
            (exp (2 * I * k * ↑(L + h)) - 1)) := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun m _ ↦ by ring
    rw [ofReal_add] at hpull; rw [hpull]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [lsNeumannExpModeDiv, ofReal_add]
    have hexp1 : exp (I * k * ↑n * ↑h) * exp (I * k * ↑h) * exp (I * k * ↑m * ↑h) =
        exp (I * k * ↑(n + (m : ℤ) + 1) * ↑h) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
    have hexp2 : exp (I * k * ↑n * ↑h) * exp (-I * k * ↑m * ↑h) =
        exp (I * k * ↑(n - (m : ℤ)) * ↑h) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hexp1, hexp2]

/-- Upper-contour integrand on `Im k = +δ` in the shifted-contour SD-UTM representation for the
centered semidiscrete linear Schrödinger Neumann problem. -/
def lsNeumannUpperIntegrand (h L : ℝ) (N : ℕ) (φ : ℤ → ℂ) (u₁ v₁ : ℝ → ℂ)
    (n : ℤ) (T : ℝ) (k : ℂ) : ℂ :=
  exp (I * k * (n : ℂ) * (h : ℂ)) * exp (-lsDispersion h k * (T : ℂ)) *
    ((exp (2 * I * k * ((L : ℂ) + (h : ℂ))) * sdFourier h 0 ((N : ℤ) + 1) φ k +
        exp (I * k * (h : ℂ)) * sdFourier h 0 ((N : ℤ) + 1) φ (-k)) /
      (exp (2 * I * k * ((L : ℂ) + (h : ℂ))) - 1) -
      I * (1 + exp (I * k * (h : ℂ))) *
        (timeTransform u₁ (lsDispersion h k) 0 T -
          exp (I * k * ((L : ℂ) + (h : ℂ))) * timeTransform v₁ (lsDispersion h k) 0 T) /
        (2 * (exp (2 * I * k * ((L : ℂ) + (h : ℂ))) - 1)))

/-- Definitional formula for `lsNeumannUpperIntegrand`. -/
theorem lsNeumannUpperIntegrand_def (h L : ℝ) (N : ℕ) (φ : ℤ → ℂ) (u₁ v₁ : ℝ → ℂ)
    (n : ℤ) (T : ℝ) : lsNeumannUpperIntegrand h L N φ u₁ v₁ n T = fun (k : ℂ) ↦
  exp (I * k * (n : ℂ) * (h : ℂ)) * exp (-lsDispersion h k * (T : ℂ)) *
    ((exp (2 * I * k * ((L : ℂ) + (h : ℂ))) * sdFourier h 0 ((N : ℤ) + 1) φ k +
        exp (I * k * (h : ℂ)) * sdFourier h 0 ((N : ℤ) + 1) φ (-k)) /
      (exp (2 * I * k * ((L : ℂ) + (h : ℂ))) - 1) -
      I * (1 + exp (I * k * (h : ℂ))) *
        (timeTransform u₁ (lsDispersion h k) 0 T -
          exp (I * k * ((L : ℂ) + (h : ℂ))) * timeTransform v₁ (lsDispersion h k) 0 T) /
        (2 * (exp (2 * I * k * ((L : ℂ) + (h : ℂ))) - 1))) := by
  rfl

/-- Evaluation of `lsNeumannUpperIntegrand`. -/
@[simp, grind =]
theorem lsNeumannUpperIntegrand_apply (h L : ℝ) (N : ℕ) (φ : ℤ → ℂ) (u₁ v₁ : ℝ → ℂ)
    (n : ℤ) (T : ℝ) (k : ℂ) : lsNeumannUpperIntegrand h L N φ u₁ v₁ n T k =
  exp (I * k * (n : ℂ) * (h : ℂ)) * exp (-lsDispersion h k * (T : ℂ)) *
    ((exp (2 * I * k * ((L : ℂ) + (h : ℂ))) * sdFourier h 0 ((N : ℤ) + 1) φ k +
        exp (I * k * (h : ℂ)) * sdFourier h 0 ((N : ℤ) + 1) φ (-k)) /
      (exp (2 * I * k * ((L : ℂ) + (h : ℂ))) - 1) -
      I * (1 + exp (I * k * (h : ℂ))) *
        (timeTransform u₁ (lsDispersion h k) 0 T -
          exp (I * k * ((L : ℂ) + (h : ℂ))) * timeTransform v₁ (lsDispersion h k) 0 T) /
        (2 * (exp (2 * I * k * ((L : ℂ) + (h : ℂ))) - 1))) := by
  rfl

/-- Lower-contour integrand on `Im k = -δ` in the shifted-contour SD-UTM representation for the
centered semidiscrete linear Schrödinger Neumann problem. -/
def lsNeumannLowerIntegrand (h L : ℝ) (N : ℕ) (φ : ℤ → ℂ) (u₁ v₁ : ℝ → ℂ)
    (n : ℤ) (T : ℝ) (k : ℂ) : ℂ :=
  exp (I * k * (n : ℂ) * (h : ℂ)) * exp (-lsDispersion h k * (T : ℂ)) *
    ((sdFourier h 0 ((N : ℤ) + 1) φ k +
        exp (I * k * (h : ℂ)) * sdFourier h 0 ((N : ℤ) + 1) φ (-k)) /
      (exp (2 * I * k * ((L : ℂ) + (h : ℂ))) - 1) -
      I * (1 + exp (I * k * (h : ℂ))) *
        (timeTransform u₁ (lsDispersion h k) 0 T -
          exp (I * k * ((L : ℂ) + (h : ℂ))) * timeTransform v₁ (lsDispersion h k) 0 T) /
        (2 * (exp (2 * I * k * ((L : ℂ) + (h : ℂ))) - 1)))

/-- Definitional formula for `lsNeumannLowerIntegrand`. -/
theorem lsNeumannLowerIntegrand_def (h L : ℝ) (N : ℕ) (φ : ℤ → ℂ) (u₁ v₁ : ℝ → ℂ)
    (n : ℤ) (T : ℝ) : lsNeumannLowerIntegrand h L N φ u₁ v₁ n T = fun (k : ℂ) ↦
  exp (I * k * (n : ℂ) * (h : ℂ)) * exp (-lsDispersion h k * (T : ℂ)) *
    ((sdFourier h 0 ((N : ℤ) + 1) φ k +
        exp (I * k * (h : ℂ)) * sdFourier h 0 ((N : ℤ) + 1) φ (-k)) /
      (exp (2 * I * k * ((L : ℂ) + (h : ℂ))) - 1) -
      I * (1 + exp (I * k * (h : ℂ))) *
        (timeTransform u₁ (lsDispersion h k) 0 T -
          exp (I * k * ((L : ℂ) + (h : ℂ))) * timeTransform v₁ (lsDispersion h k) 0 T) /
        (2 * (exp (2 * I * k * ((L : ℂ) + (h : ℂ))) - 1))) := by
  rfl

/-- Evaluation of `lsNeumannLowerIntegrand`. -/
@[simp, grind =]
theorem lsNeumannLowerIntegrand_apply (h L : ℝ) (N : ℕ) (φ : ℤ → ℂ) (u₁ v₁ : ℝ → ℂ)
    (n : ℤ) (T : ℝ) (k : ℂ) : lsNeumannLowerIntegrand h L N φ u₁ v₁ n T k =
  exp (I * k * (n : ℂ) * (h : ℂ)) * exp (-lsDispersion h k * (T : ℂ)) *
    ((sdFourier h 0 ((N : ℤ) + 1) φ k +
        exp (I * k * (h : ℂ)) * sdFourier h 0 ((N : ℤ) + 1) φ (-k)) /
      (exp (2 * I * k * ((L : ℂ) + (h : ℂ))) - 1) -
      I * (1 + exp (I * k * (h : ℂ))) *
        (timeTransform u₁ (lsDispersion h k) 0 T -
          exp (I * k * ((L : ℂ) + (h : ℂ))) * timeTransform v₁ (lsDispersion h k) 0 T) /
        (2 * (exp (2 * I * k * ((L : ℂ) + (h : ℂ))) - 1))) := by
  rfl

/-- Shifted-contour SD-UTM integral representation for the centered semidiscrete linear
Schrödinger Neumann problem with horizontal contours at `Im k = ±δ` (since the lower strip
boundary is oriented right-to-left, subtracting the right-to-left integral adds the left-to-right
integral along `x - i δ`). -/
def soln_LS_centered_N (h L δ : ℝ) (N : ℕ) (φ : ℤ → ℂ) (u₁ v₁ : ℝ → ℂ)
    (n : ℤ) (T : ℝ) : ℂ :=
  (2 * (π : ℂ))⁻¹ * (∫ x : ℝ in -(π / h)..π / h,
    exp (I * (x : ℂ) * (n : ℂ) * (h : ℂ)) * exp (-lsDispersion h (x : ℂ) * (T : ℂ)) *
      sdFourier h 0 ((N : ℤ) + 1) φ (x : ℂ)) -
  (2 * (π : ℂ))⁻¹ * (∫ x : ℝ in -(π / h)..π / h,
    lsNeumannUpperIntegrand h L N φ u₁ v₁ n T ((x : ℂ) + (δ : ℂ) * I)) +
  (2 * (π : ℂ))⁻¹ * (∫ x : ℝ in -(π / h)..π / h,
    lsNeumannLowerIntegrand h L N φ u₁ v₁ n T ((x : ℂ) - (δ : ℂ) * I))

/-- Definitional formula for `soln_LS_centered_N`. -/
theorem soln_LS_centered_N_def (h L δ : ℝ) (N : ℕ) (φ : ℤ → ℂ) (u₁ v₁ : ℝ → ℂ) (n : ℤ) :
    soln_LS_centered_N h L δ N φ u₁ v₁ n = fun (T : ℝ) ↦
  (2 * (π : ℂ))⁻¹ * (∫ x : ℝ in -(π / h)..π / h,
    exp (I * (x : ℂ) * (n : ℂ) * (h : ℂ)) * exp (-lsDispersion h (x : ℂ) * (T : ℂ)) *
      sdFourier h 0 ((N : ℤ) + 1) φ (x : ℂ)) -
  (2 * (π : ℂ))⁻¹ * (∫ x : ℝ in -(π / h)..π / h,
    lsNeumannUpperIntegrand h L N φ u₁ v₁ n T ((x : ℂ) + (δ : ℂ) * I)) +
  (2 * (π : ℂ))⁻¹ * (∫ x : ℝ in -(π / h)..π / h,
    lsNeumannLowerIntegrand h L N φ u₁ v₁ n T ((x : ℂ) - (δ : ℂ) * I)) := by
  rfl

/-- Evaluation of `soln_LS_centered_N`. -/
@[simp, grind =]
theorem soln_LS_centered_N_apply (h L δ : ℝ) (N : ℕ) (φ : ℤ → ℂ) (u₁ v₁ : ℝ → ℂ)
    (n : ℤ) (T : ℝ) : soln_LS_centered_N h L δ N φ u₁ v₁ n T =
  (2 * (π : ℂ))⁻¹ * (∫ x : ℝ in -(π / h)..π / h,
    exp (I * (x : ℂ) * (n : ℂ) * (h : ℂ)) * exp (-lsDispersion h (x : ℂ) * (T : ℂ)) *
      sdFourier h 0 ((N : ℤ) + 1) φ (x : ℂ)) -
  (2 * (π : ℂ))⁻¹ * (∫ x : ℝ in -(π / h)..π / h,
    lsNeumannUpperIntegrand h L N φ u₁ v₁ n T ((x : ℂ) + (δ : ℂ) * I)) +
  (2 * (π : ℂ))⁻¹ * (∫ x : ℝ in -(π / h)..π / h,
    lsNeumannLowerIntegrand h L N φ u₁ v₁ n T ((x : ℂ) - (δ : ℂ) * I)) := by
  rfl

/-- Every solution of `IsLSNeumannSol` satisfies the shifted-contour SD-UTM integral formula
`soln_LS_centered_N` for all `0 ≤ n ≤ N + 1` and `δ > 0`. -/
theorem soln_LS_centered_N_eq_sol {h L δ : ℝ} {N : ℕ} (hh : 0 < h) (hL : 0 < L) (hδ : 0 < δ)
    (hL_eq : ((N : ℝ) + 1) * h = L) {φ : ℤ → ℂ} {u₁ v₁ : ℝ → ℂ} {T : ℝ} (hT : 0 ≤ T)
    {q : ℤ → ℝ → ℂ} (hq : IsLSNeumannSol h N φ u₁ v₁ T q)
    (hu₁ : IntervalIntegrable u₁ volume 0 T) (hv₁ : IntervalIntegrable v₁ volume 0 T)
    {n : ℤ} (hn₁ : 0 ≤ n) (hn₂ : n ≤ (N : ℤ) + 1) :
    q n T = soln_LS_centered_N h L δ N φ u₁ v₁ n T := by
  have hh_c : (h : ℂ) ≠ 0 := ofReal_ne_zero.mpr hh.ne'
  have hLp : 0 < L + h := by positivity
  let qT (m : ℤ) := q m T
  let E0 (k : ℂ) := exp (I * k * ↑n * ↑h) * exp (-lsDispersion h k * ↑T)
  let Ff k := E0 k * ((I / 2) * ((leftTimeTransform (-1) q (lsDispersion h k) T -
    exp (I * k * ↑h) * leftTimeTransform 0 q (lsDispersion h k) T) / ↑h))
  let Fg k := E0 k * ((I / 2) * (exp (-I * k * ↑L) *
    (rightTimeTransform N 1 q (lsDispersion h k) T -
      exp (-I * k * ↑h) * rightTimeTransform N 0 q (lsDispersion h k) T) / ↑h))
  have hFf_diff : Differentiable ℂ Ff := by
    dsimp only [Ff, E0]; simp only [leftTimeTransform_eq_timeTransform]; fun_prop
  have hFg_diff : Differentiable ℂ Fg := by
    dsimp only [Fg, E0]; simp only [rightTimeTransform_eq_timeTransform]; fun_prop
  have hshift_f := intervalIntegral_shift_im_eq_of_differentiable hh (fun k ↦ by
    have hp1 : exp (I * (k + 2 * ↑π / ↑h) * ↑h) = exp (I * k * ↑h) := by
      simpa using periodic_exp_I_mul_int h 1 k
    dsimp only [Ff, E0]; rw [lsNeumannE0_periodic, periodic_lsDispersion h k, hp1]) hFf_diff 0 δ
  have hshift_g := intervalIntegral_shift_im_eq_of_differentiable hh (fun k ↦ by
    have hp1 : exp (-I * (k + 2 * ↑π / ↑h) * ↑h) = exp (-I * k * ↑h) := by
      simpa using periodic_exp_neg_I_mul_int h 1 k
    have hpL : exp (-I * (k + 2 * ↑π / ↑h) * ↑L) = exp (-I * k * ↑L) := by
      have hLh := exp_int_Lh_periodic hL_eq (-1) k; dsimp only at hLh
      rw [show ((-1 : ℤ) : ℂ) * I * (k + 2 * ↑π / ↑h) * ((L : ℂ) + ↑h) =
          -I * (k + 2 * ↑π / ↑h) * ↑L + (-I * (k + 2 * ↑π / ↑h) * ↑h) by push_cast; ring,
        show ((-1 : ℤ) : ℂ) * I * k * ((L : ℂ) + ↑h) =
          -I * k * ↑L + (-I * k * ↑h) by push_cast; ring,
        Complex.exp_add, Complex.exp_add, hp1] at hLh
      exact mul_right_cancel₀ (exp_ne_zero _) hLh
    dsimp only [Fg, E0]; rw [lsNeumannE0_periodic, periodic_lsDispersion h k, hpL, hp1])
    hFg_diff 0 (-δ)
  simp only [ofReal_zero, zero_mul, add_zero, ofReal_neg, neg_mul, ← sub_eq_add_neg]
    at hshift_f hshift_g
  let N₁ k := exp (I * k * ↑n * ↑h) * (exp (2 * I * k * (↑L + ↑h)) *
    sdFourier h 0 ((N : ℤ) + 1) qT k + exp (I * k * ↑h) * sdFourier h 0 ((N : ℤ) + 1) qT (-k))
  let N₂ k := exp (I * k * ↑n * ↑h) * (-exp (I * k * ↑h) *
    sdFourier h 0 ((N : ℤ) + 1) qT (-k) - sdFourier h 0 ((N : ℤ) + 1) qT k)
  let R₁ k := N₁ k / (exp (2 * I * k * (↑L + ↑h)) - 1)
  let R₂ k := N₂ k / (exp (2 * I * k * (↑L + ↑h)) - 1)
  have hU_eq (k : ℂ) : (leftTimeTransform 0 q (lsDispersion h k) T -
      leftTimeTransform (-1) q (lsDispersion h k) T) / ↑h =
      timeTransform u₁ (lsDispersion h k) 0 T := by
    rw [leftTimeTransform_eq_timeTransform, leftTimeTransform_eq_timeTransform,
      timeTransform_apply, timeTransform_apply, ← intervalIntegral.integral_sub]
    · simp only [timeTransform_apply, ← intervalIntegral.integral_div]
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [← mul_sub, mul_div_assoc, hq.2.2.1 t (uIcc_of_le hT ▸ ht)]
    · exact ((Continuous.intervalIntegrable (by fun_prop) 0 T).mul_continuousOn
        ((ContinuousOn.mono (fun t ht ↦ (hq.1 0 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) t
          ht).continuousAt.continuousWithinAt) (uIcc_of_le hT ▸ subset_rfl))))
    · have hc0 : ContinuousOn (fun t ↦ q 0 t) (Icc 0 T) := fun t ht ↦
        (hq.1 0 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) t ht).continuousAt.continuousWithinAt
      have heq_m1 : ∀ t ∈ Ι 0 T, exp (lsDispersion h k * ↑t) * q (-1) t =
          exp (lsDispersion h k * ↑t) * (q 0 t - ↑h * u₁ t) := fun t ht ↦ by
        have hst := (div_eq_iff hh_c).mp (hq.2.2.1 t (Ioc_subset_Icc_self (uIoc_of_le hT ▸ ht)))
        congr 1; linear_combination -hst
      exact ((hc0.intervalIntegrable_of_Icc hT).sub (hu₁.const_mul (h : ℂ))
        |>.continuousOn_mul (by fun_prop : Continuous fun t : ℝ ↦
          exp (lsDispersion h k * ↑t)).continuousOn).congr_ae
        (ae_restrict_of_forall_mem measurableSet_uIoc fun t ht ↦ (heq_m1 t ht).symm)
  have hV_eq (k : ℂ) : (rightTimeTransform N 1 q (lsDispersion h k) T -
      rightTimeTransform N 0 q (lsDispersion h k) T) / ↑h =
      timeTransform v₁ (lsDispersion h k) 0 T := by
    rw [rightTimeTransform_eq_timeTransform, rightTimeTransform_eq_timeTransform,
      timeTransform_apply, timeTransform_apply, ← intervalIntegral.integral_sub]
    · simp only [timeTransform_apply, ← intervalIntegral.integral_div]
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [← mul_sub, mul_div_assoc, show (N : ℤ) + 1 + 1 = (N : ℤ) + 2 by ring, add_zero,
        hq.2.2.2 t (uIcc_of_le hT ▸ ht)]
    · have hcN : ContinuousOn (fun t ↦ q ((N : ℤ) + 1) t) (Icc 0 T) := fun t ht ↦
        (hq.1 ((N : ℤ) + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) t
          ht).continuousAt.continuousWithinAt
      have heq_N2 : ∀ t ∈ Ι 0 T, exp (lsDispersion h k * ↑t) * q ((N : ℤ) + 1 + 1) t =
          exp (lsDispersion h k * ↑t) * (q ((N : ℤ) + 1) t + ↑h * v₁ t) := fun t ht ↦ by
        have hst := (div_eq_iff hh_c).mp (hq.2.2.2 t (Ioc_subset_Icc_self (uIoc_of_le hT ▸ ht)))
        rw [show (N : ℤ) + 1 + 1 = (N : ℤ) + 2 by ring]
        congr 1; linear_combination hst
      exact ((hcN.intervalIntegrable_of_Icc hT).add (hv₁.const_mul (h : ℂ))
        |>.continuousOn_mul (by fun_prop : Continuous fun t : ℝ ↦
          exp (lsDispersion h k * ↑t)).continuousOn).congr_ae
        (ae_restrict_of_forall_mem measurableSet_uIoc fun t ht ↦ (heq_N2 t ht).symm)
    · simp only [add_zero]
      exact ((Continuous.intervalIntegrable (by fun_prop) 0 T).mul_continuousOn
        (fun t ht ↦ (hq.1 ((N : ℤ) + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) t
          (uIcc_of_le hT ▸ ht)).continuousAt.continuousWithinAt))
  have hsolve {k : ℂ} (hk : k.im ≠ 0) :
      Ff k = -lsNeumannUpperIntegrand h L N φ u₁ v₁ n T k + R₁ k ∧
      Fg k = lsNeumannLowerIntegrand h L N φ u₁ v₁ n T k + R₂ k := by
    have hden' : exp (2 * I * k * ↑(L + h)) - 1 ≠ 0 :=
      exp_two_I_mul_sub_one_ne_zero_of_im_ne_zero hLp hk
    have hden : exp (2 * I * k * (↑L + ↑h)) - 1 ≠ 0 := by rwa [← ofReal_add]
    have h1 := globalRelation_lsNeumann hh.ne' hL_eq hT hq hu₁ hv₁ k
    have h2 := globalRelation_lsNeumann hh.ne' hL_eq hT hq hu₁ hv₁ (-k)
    rw [lsDispersion_neg, show I * (-k) * ↑h = -I * k * ↑h by ring,
      show -I * (-k) * ↑L = I * k * ↑L by ring, show -I * (-k) * ↑h = I * k * ↑h by ring] at h2
    have hsol := lsNeumann_system_solve hh_c hden h1 h2 (hU_eq k) (hV_eq k)
    have hR (z : ℂ) : z = exp (-lsDispersion h k * ↑T) * exp (lsDispersion h k * ↑T) * z := by
      rw [neg_mul, exp_neg_mul_exp, one_mul]
    have hLh_exp : exp (I * k * (↑L + ↑h)) + exp (I * k * (↑L + 2 * ↑h)) =
        (1 + exp (I * k * ↑h)) * exp (I * k * (↑L + ↑h)) := by
      rw [one_add_mul, mul_assoc, ← Complex.exp_add]; congr 1; congr 1; ring
    constructor
    · rw [hR (R₁ k)]; dsimp only [Ff, E0, R₁, N₁, qT]
      rw [lsNeumannUpperIntegrand_apply, hsol.1, hLh_exp]
      generalize exp (2 * I * k * (↑L + ↑h)) = E at hden ⊢
      have h2den : 2 * (E - 1) ≠ 0 := mul_ne_zero two_ne_zero hden
      field_simp [hden, h2den]; ring
    · rw [hR (R₂ k)]; dsimp only [Fg, E0, R₂, N₂, qT]
      rw [lsNeumannLowerIntegrand_apply, hsol.2, hLh_exp]
      generalize exp (2 * I * k * (↑L + ↑h)) = E at hden ⊢
      have h2den : 2 * (E - 1) ≠ 0 := mul_ne_zero two_ne_zero hden
      field_simp [hden, h2den]; ring
  let kp (x : ℝ) : ℂ := ↑x + ↑δ * I; let km (x : ℝ) : ℂ := ↑x - ↑δ * I
  have hsys_pos (x : ℝ) := (hsolve (k := kp x) (by simp [kp, hδ.ne'])).1
  have hsys_neg (x : ℝ) := (hsolve (k := km x) (by simp [km, hδ.ne'])).2
  have hc_R1 : Continuous fun x : ℝ ↦ R₁ (kp x) :=
    (lsNeumann_continuous_div_exp_sub_one hLp hδ.ne' (G := N₁)
      (by dsimp only [N₁, qT]; fun_prop)).congr fun x ↦ by simp only [R₁, ofReal_add, kp]
  have hc_R2 : Continuous fun x : ℝ ↦ R₂ (km x) :=
    (lsNeumann_continuous_div_exp_sub_one hLp (neg_ne_zero.mpr hδ.ne') (G := N₂) (by
      have := (differentiable_sdFourier h 0 ((N : ℤ) + 1) qT).comp differentiable_neg
      dsimp only [N₂, qT]; fun_prop)).congr fun x ↦ by
        simp only [R₂, km, ofReal_neg, neg_mul, ← sub_eq_add_neg, ofReal_add]
  have hc_P1 := ((hFf_diff.continuous.comp (by dsimp only [kp]; fun_prop)).sub hc_R1).congr
    fun x ↦ sub_eq_iff_eq_add.mpr (hsys_pos x)
  have hc_P2 := ((hFg_diff.continuous.comp (by dsimp only [km]; fun_prop)).sub hc_R2).congr
    fun x ↦ sub_eq_iff_eq_add.mpr (hsys_neg x)
  obtain ⟨hS1, hS2⟩ := integral_lsNeumannRemainder_eq_zero hh hL hδ hL_eq hn₁ hn₂ qT
  have h1 := soln1_LS_centered_N hh hL_eq hT hq hu₁ hv₁ hn₁ hn₂
  rw [h1, soln_LS_centered_N_apply]
  simp only [sdInvFourier_apply]
  have him0 (x : ℝ) : exp (I * ↑x * ↑n * ↑h) *
      (exp (-lsDispersion h ↑x * ↑T) * sdFourier h 0 ((N : ℤ) + 1) φ ↑x) =
      exp (I * ↑x * ↑n * ↑h) * exp (-lsDispersion h ↑x * ↑T) *
        sdFourier h 0 ((N : ℤ) + 1) φ ↑x := by ring
  have himf (x : ℝ) : exp (I * ↑x * ↑n * ↑h) *
      (exp (-lsDispersion h ↑x * ↑T) * ((I / 2) *
        ((leftTimeTransform (-1) q (lsDispersion h ↑x) T -
          exp (I * ↑x * ↑h) * leftTimeTransform 0 q (lsDispersion h ↑x) T) / ↑h))) =
      Ff ↑x := by dsimp only [Ff, E0]; ring
  have himg (x : ℝ) : exp (I * ↑x * ↑n * ↑h) *
      (exp (-lsDispersion h ↑x * ↑T) * ((I / 2) *
        (exp (-I * ↑x * ↑L) * (rightTimeTransform N 1 q (lsDispersion h ↑x) T -
          exp (-I * ↑x * ↑h) * rightTimeTransform N 0 q (lsDispersion h ↑x) T) / ↑h))) =
      Fg ↑x := by dsimp only [Fg, E0]; ring
  rw [intervalIntegral.integral_congr (fun x _ ↦ him0 x),
    intervalIntegral.integral_congr (fun x _ ↦ himf x),
    intervalIntegral.integral_congr (fun x _ ↦ himg x), hshift_f, hshift_g,
    intervalIntegral.integral_congr (fun x _ ↦ hsys_pos x),
    intervalIntegral.integral_congr (fun x _ ↦ hsys_neg x),
    intervalIntegral.integral_add (hc_P1.intervalIntegrable _ _) (hc_R1.intervalIntegrable _ _),
    intervalIntegral.integral_add (hc_P2.intervalIntegrable _ _) (hc_R2.intervalIntegrable _ _)]
  simp only [R₁, R₂, N₁, N₂, qT, kp, km, hS1, hS2, add_zero, intervalIntegral.integral_neg,
    mul_neg, ← sub_eq_add_neg]

end GlobalRelationAndUTM

/-! ### 2. Continuum Limits as `h → 0` -/

section ContinuumLimits

/-- Continuum limit of the temporal transform evaluated at `lsDispersion h k` as `h → 0`. -/
theorem tendsto_timeTransform_lsDispersion (v : ℝ → ℂ) (k : ℂ) (t₀ T : ℝ) :
    Tendsto (fun h : ℝ ↦ timeTransform v (lsDispersion h k) t₀ T)
      (𝓝[≠] (0 : ℝ)) (𝓝 (timeTransform v (contLSDispersion k) t₀ T)) :=
  ((differentiable_timeTransform v t₀ T).continuous.tendsto (contLSDispersion k)).comp
    (tendsto_lsDispersion k)

/-- Continuum limit of the semidiscrete linear Schrödinger Neumann boundary kernel toward the
continuous Unified Transform Method boundary kernel `i (F₁ - e^{i k L} G₁) / (e^{2 i k L} - 1)`
as `h → 0`. -/
theorem tendsto_lsNeumannBoundaryKernel {L : ℝ} {k : ℂ} (u₁ v₁ : ℝ → ℂ) (T : ℝ)
    (hden : exp (2 * I * k * (L : ℂ)) - 1 ≠ 0) :
    Tendsto (fun h : ℝ ↦ I * (1 + exp (I * k * (h : ℂ))) *
        (timeTransform u₁ (lsDispersion h k) 0 T -
          exp (I * k * ((L : ℂ) + (h : ℂ))) * timeTransform v₁ (lsDispersion h k) 0 T) /
        (2 * (exp (2 * I * k * ((L : ℂ) + (h : ℂ))) - 1)))
      (𝓝[≠] (0 : ℝ)) (𝓝 (I * (timeTransform u₁ (contLSDispersion k) 0 T -
        exp (I * k * (L : ℂ)) * timeTransform v₁ (contLSDispersion k) 0 T) /
        (exp (2 * I * k * (L : ℂ)) - 1))) := by
  have h1 : Tendsto (fun h : ℝ ↦ I * (1 + exp (I * k * (h : ℂ)))) (𝓝[≠] 0) (𝓝 (2 * I)) := by
    have hc : Continuous fun h : ℝ ↦ I * (1 + exp (I * k * (h : ℂ))) := by fun_prop
    simpa [mul_comm I 2, one_add_one_eq_two] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hL : Tendsto (fun h : ℝ ↦ exp (I * k * ((L : ℂ) + (h : ℂ)))) (𝓝[≠] 0)
      (𝓝 (exp (I * k * (L : ℂ)))) := by
    have hc : Continuous fun h : ℝ ↦ exp (I * k * ((L : ℂ) + (h : ℂ))) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hd : Tendsto (fun h : ℝ ↦ 2 * (exp (2 * I * k * ((L : ℂ) + (h : ℂ))) - 1)) (𝓝[≠] 0)
      (𝓝 (2 * (exp (2 * I * k * (L : ℂ)) - 1))) := by
    have hc : Continuous fun h : ℝ ↦ 2 * (exp (2 * I * k * ((L : ℂ) + (h : ℂ))) - 1) := by
      fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have h2den : 2 * (exp (2 * I * k * (L : ℂ)) - 1) ≠ 0 := mul_ne_zero two_ne_zero hden
  refine ((h1.mul ((tendsto_timeTransform_lsDispersion u₁ k 0 T).sub
    (hL.mul (tendsto_timeTransform_lsDispersion v₁ k 0 T)))).div hd h2den).trans_eq ?_
  field_simp [hden, h2den]

/-- Continuum limit of the linear Schrödinger temporal propagator `exp (-lsDispersion h k * T)`
as `h → 0`. -/
theorem tendsto_exp_neg_lsDispersion_mul (k : ℂ) (T : ℝ) :
    Tendsto (fun h : ℝ ↦ exp (-lsDispersion h k * (T : ℂ)))
      (𝓝[≠] (0 : ℝ)) (𝓝 (exp (-contLSDispersion k * (T : ℂ)))) :=
  ((continuous_exp.comp ((continuous_neg.mul continuous_const))).tendsto
    (contLSDispersion k)).comp (tendsto_lsDispersion k)

end ContinuumLimits

end

end Papers.arxiv_2112_01631

end

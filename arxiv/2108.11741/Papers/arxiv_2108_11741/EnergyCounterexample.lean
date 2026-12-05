module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yong Zhang, Fei Xu, Fengquan Li, "The
   singularities for a periodic transport equation", arXiv:2108.11741,
   https://arxiv.org/abs/2108.11741. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_11741.Defs

/-!
# Counterexample to the `H³` Energy Inequality `\eqref{e21}`–`\eqref{e22}`

This module formalizes the genuine-carrier counterexample refuting the differential energy
inequalities `\eqref{e21}` and `\eqref{e22}` (used in Theorem 2.1 `\label{th21}`, lines 141–163
of Zhang, Xu, and Li):

* `blowupTestProfile N` defines the real-valued trigonometric polynomial
  `u_N(x) = 2 cos x + 2 N^{-3} sin(N x) + 2 N^{-3} cos((N + 1) x) ∈ CircleSobolev 3 ℂ`.
* `norm_blowupTestProfile_le` proves the uniform bound `‖u_N‖_{H³} ≤ 20` for all `N ≥ 2`.
* `coeff_nonlocalTransportRHS_blowupTestProfile_succ` proves that the `(N + 1)`-st Fourier mode of
  `(H u_N)_x (u_N)_x` equals `2 N^{-2}` for all `N ≥ 4`.
* `exists_counterexample_h3_dot_energy_ineq` and `exists_counterexample_h3_energy_ineq` prove that
  both the homogeneous `\dot{H}^3` pairing (`\eqref{e21}`) and the full `H³` pairing (`\eqref{e22}`)
  grow at least like `4 N`, strictly exceeding `c ‖u_N‖_{H³}^3` for every `c : ℝ`.

## Main declarations

* `Papers.arxiv_2108_11741.blowupTestCoeff`,
  `Papers.arxiv_2108_11741.blowupTestProfile`,
  `Papers.arxiv_2108_11741.isRealProfile_blowupTestProfile`: real-valued trigonometric polynomial
  sequence `u_N ∈ CircleSobolev 3 ℂ`.
* `Papers.arxiv_2108_11741.norm_blowupTestProfile_le`: uniform bound `‖u_N‖_{H³} ≤ 20`.
* `Papers.arxiv_2108_11741.coeff_nonlocalTransportRHS_blowupTestProfile_succ`: exact `(N + 1)`-st
  Fourier coefficient `2 N^{-2}` of `(H u_N)_x (u_N)_x`.
* `Papers.arxiv_2108_11741.exists_counterexample_h3_dot_energy_ineq`: refutation of `\eqref{e21}`.
* `Papers.arxiv_2108_11741.exists_counterexample_h3_energy_ineq`: refutation of `\eqref{e22}`.

## Source correspondence

* `main.tex`:
  - `\eqref{e21}` (lines 147–154):
    `Papers.arxiv_2108_11741.exists_counterexample_h3_dot_energy_ineq`.
  - `\eqref{e22}` & Theorem 2.1 (`\label{th21}`, lines 141–163):
    `Papers.arxiv_2108_11741.blowupTestProfile`,
    `Papers.arxiv_2108_11741.norm_blowupTestProfile_le`,
    `Papers.arxiv_2108_11741.exists_counterexample_h3_energy_ineq`.

## Formalization Notes

* In `\eqref{e21}`–`\eqref{e22}` (lines 147–156), expanding `[(H u)_x u_x]_{xxx}` omits the
  principal commutator term `∫_{-π}^π (Λ u_{xxx}) u_x u_{xxx} dx`, which cannot be absorbed into
  `c ‖u‖_{H³}^3`. On `blowupTestProfile N`, `‖u_N‖_{H³} ≤ 20` while both the `\dot{H}^3` and
  `H³` pairings grow at least like `4 N`; see `exists_counterexample_h3_dot_energy_ineq`,
  `exists_counterexample_h3_energy_ineq`, and `README.md#formalization-notes`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Topology Real
open TauCeti TauCeti.CircleSobolev
open scoped TauCeti.CircleSobolev

namespace Papers.arxiv_2108_11741

open scoped Papers.arxiv_2108_11741

/-- Fourier coefficients of the real-valued trigonometric polynomial
`u_N(x) = 2 cos x + 2 N^{-3} sin(N x) + 2 N^{-3} cos((N + 1) x)`. -/
def blowupTestCoeff (N : ℕ) (k : ℤ) : ℂ :=
  if k = 1 ∨ k = -1 then 1
  else if k = (N : ℤ) then -Complex.I * (((N : ℝ) ^ 3 : ℝ) : ℂ)⁻¹
  else if k = -((N : ℤ)) then Complex.I * (((N : ℝ) ^ 3 : ℝ) : ℂ)⁻¹
  else if k = ((N + 1 : ℕ) : ℤ) ∨ k = -(((N + 1 : ℕ) : ℤ)) then (((N : ℝ) ^ 3 : ℝ) : ℂ)⁻¹
  else 0

/-- Support finset `{-N-1, -N, -1, 1, N, N+1}` of `blowupTestCoeff N`. -/
private def blowupTestSupport (N : ℕ) : Finset ℤ :=
  {1, -1, (N : ℤ), -((N : ℤ)), ((N + 1 : ℕ) : ℤ), -(((N + 1 : ℕ) : ℤ))}

private lemma blowupTestCoeff_eq_zero_of_notMem {N : ℕ} {k : ℤ} (hk : k ∉ blowupTestSupport N) :
    blowupTestCoeff N k = 0 := by
  simp only [blowupTestSupport, Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  unfold blowupTestCoeff
  split_ifs <;> tauto

/-- Real-valued trigonometric polynomial `u_N ∈ CircleSobolev 3 ℂ` refuting
`\eqref{e21}`–`\eqref{e22}`. -/
def blowupTestProfile (N : ℕ) : CircleSobolev 3 ℂ where
  coeff := blowupTestCoeff N
  memℓp_weight_smul_coeff := by
    rw [memℓp_weight_smul_iff]
    refine summable_of_ne_finset_zero (s := blowupTestSupport N) fun k hk ↦ ?_
    rw [blowupTestCoeff_eq_zero_of_notMem hk, norm_zero, sq, mul_zero, mul_zero]

/-- `blowupTestProfile N` is real-valued (`IsRealProfile`). -/
theorem isRealProfile_blowupTestProfile (N : ℕ) : IsRealProfile (blowupTestProfile N) := by
  rw [isRealProfile_iff]
  intro k
  change blowupTestCoeff N (-k) = star (blowupTestCoeff N k)
  unfold blowupTestCoeff
  split_ifs <;> simp_all <;> omega

/-- Uniform `H³` norm bound `‖blowupTestProfile N‖ ≤ 20` for all `N ≥ 2`. -/
theorem norm_blowupTestProfile_le {N : ℕ} (hN : 2 ≤ N) :
    ‖blowupTestProfile N‖ ≤ 20 := by
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hsq_eq := (hasSum_norm_sq (blowupTestProfile N)).tsum_eq
  rw [tsum_eq_sum (s := blowupTestSupport N)] at hsq_eq
  · have hbound_term : ∀ k ∈ blowupTestSupport N,
        weight (2 * 3) k * ‖(blowupTestProfile N).coeff k‖ ^ 2 ≤ 64 := by
      intro k hk
      change weight (2 * 3) k * ‖blowupTestCoeff N k‖ ^ 2 ≤ 64
      have habs_le : |(k : ℝ)| ≤ (N : ℝ) + 1 := by
        simp only [blowupTestSupport, Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
        · norm_num
        · norm_num
        · rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg N)]; linarith
        · rw [Int.cast_neg, abs_neg, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg N)]; linarith
        · push_cast; rw [abs_of_nonneg (by positivity)]
        · push_cast; rw [abs_of_nonpos (by linarith)]; linarith
      have hw_le : weight (2 * 3) k ≤ (2 * (N : ℝ)) ^ 6 := by
        rw [weight_def]
        have h1 : 1 + |(k : ℝ)| ≤ 2 * (N : ℝ) := by
          linarith [show (2 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN]
        have hpow : (1 + |(k : ℝ)|) ^ 6 ≤ (2 * (N : ℝ)) ^ 6 := by gcongr
        calc (1 + |(k : ℝ)|) ^ (2 * 3 : ℝ)
            = (1 + |(k : ℝ)|) ^ (6 : ℕ) := by norm_cast
          _ ≤ (2 * (N : ℝ)) ^ 6 := hpow
      unfold blowupTestCoeff
      split_ifs with h1 h2 h3 h4
      · have hw1 : weight (2 * 3) k = 64 := by
          rw [weight_def]
          rcases h1 with rfl | rfl <;> norm_num
        rw [hw1, norm_one]
        norm_num
      · rw [norm_mul, norm_neg, Complex.norm_I, one_mul, ← Complex.ofReal_inv,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (pow_pos hN0 3))]
        calc weight (2 * 3) k * (((N : ℝ) ^ 3)⁻¹) ^ 2
            ≤ (2 * (N : ℝ)) ^ 6 * (((N : ℝ) ^ 3)⁻¹) ^ 2 := by gcongr
          _ = 64 := by field_simp [hN0.ne']; ring
      · rw [norm_mul, Complex.norm_I, one_mul, ← Complex.ofReal_inv,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (pow_pos hN0 3))]
        calc weight (2 * 3) k * (((N : ℝ) ^ 3)⁻¹) ^ 2
            ≤ (2 * (N : ℝ)) ^ 6 * (((N : ℝ) ^ 3)⁻¹) ^ 2 := by gcongr
          _ = 64 := by field_simp [hN0.ne']; ring
      · rw [← Complex.ofReal_inv, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (inv_pos.2 (pow_pos hN0 3))]
        calc weight (2 * 3) k * (((N : ℝ) ^ 3)⁻¹) ^ 2
            ≤ (2 * (N : ℝ)) ^ 6 * (((N : ℝ) ^ 3)⁻¹) ^ 2 := by gcongr
          _ = 64 := by field_simp [hN0.ne']; ring
      · simp
    have hcard : (blowupTestSupport N).card ≤ 6 := by
      dsimp [blowupTestSupport]
      exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
        ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
          ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
            ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
              (Finset.card_insert_le _ _))))))))
    have hcard_real : ((blowupTestSupport N).card : ℝ) ≤ 6 := by exact_mod_cast hcard
    have hsum_le : ‖blowupTestProfile N‖ ^ 2 ≤ 400 := by
      rw [← hsq_eq]
      calc ∑ k ∈ blowupTestSupport N, weight (2 * 3) k * ‖(blowupTestProfile N).coeff k‖ ^ 2
          ≤ ∑ _ ∈ blowupTestSupport N, (64 : ℝ) := Finset.sum_le_sum hbound_term
        _ = ((blowupTestSupport N).card : ℝ) * 64 := by simp
        _ ≤ 6 * 64 := by gcongr
        _ ≤ 400 := by norm_num
    nlinarith [norm_nonneg (blowupTestProfile N)]
  · intro k hk
    change weight (2 * 3) k * ‖blowupTestCoeff N k‖ ^ 2 = 0
    rw [blowupTestCoeff_eq_zero_of_notMem hk, norm_zero, sq, mul_zero, mul_zero]

/-- Exact `(N + 1)`-st Fourier mode of `(H u_N)_x (u_N)_x` for `N ≥ 4`: the cross-terms `(1, N)` and
`(N, 1)` add constructively to give `2 N^{-2}`. -/
theorem coeff_nonlocalTransportRHS_blowupTestProfile_succ (α : ℝ) (hα : 0 < α) (hα1 : α ≤ 1)
    {N : ℕ} (hN : 4 ≤ N) :
    (nonlocalTransportRHS 0 α hα hα1 (blowupTestProfile N)).coeff ((N + 1 : ℕ) : ℤ) =
      (((2 * ((N : ℝ) ^ 2)⁻¹ : ℝ) : ℂ)) := by
  rw [coeff_nonlocalTransportRHS_natCast]
  simp only [Complex.ofReal_zero, zero_mul, sub_zero]
  have hsum : ∑ l ∈ Finset.Ico 1 (N + 1),
      (l : ℂ) * (blowupTestProfile N).coeff l * (((N + 1 - l : ℕ) : ℂ)) *
        (blowupTestProfile N).coeff ((N + 1 - l : ℕ) : ℤ) =
      (1 : ℂ) * (blowupTestProfile N).coeff 1 * ((N : ℂ)) * (blowupTestProfile N).coeff N +
        (N : ℂ) * (blowupTestProfile N).coeff N * (1 : ℂ) * (blowupTestProfile N).coeff 1 := by
    have hsplit : Finset.Ico 1 (N + 1) = insert 1 (insert N (Finset.Ioo 1 N)) := by
      ext l
      simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_Ioo]
      omega
    rw [hsplit, Finset.sum_insert, Finset.sum_insert]
    · have hzero : ∑ l ∈ Finset.Ioo 1 N,
          (l : ℂ) * (blowupTestProfile N).coeff l * (((N + 1 - l : ℕ) : ℂ)) *
            (blowupTestProfile N).coeff ((N + 1 - l : ℕ) : ℤ) = 0 := by
        refine Finset.sum_eq_zero fun l hl ↦ ?_
        rw [Finset.mem_Ioo] at hl
        have hnot : (l : ℤ) ∉ blowupTestSupport N := by
          simp only [blowupTestSupport, Finset.mem_insert, Finset.mem_singleton]
          omega
        change (l : ℂ) * blowupTestCoeff N l * _ * _ = 0
        rw [blowupTestCoeff_eq_zero_of_notMem hnot, mul_zero, zero_mul, zero_mul]
      have hsub1 : N + 1 - 1 = N := Nat.add_sub_cancel N 1
      have hsubN : N + 1 - N = 1 := by omega
      rw [hzero, add_zero, hsub1, hsubN]
      simp
    · simp only [Finset.mem_Ioo]
      omega
    · simp only [Finset.mem_insert, Finset.mem_Ioo]
      omega
  rw [hsum]
  have hc1 : (blowupTestProfile N).coeff 1 = 1 := by
    change blowupTestCoeff N 1 = 1
    unfold blowupTestCoeff
    simp
  have hcN : (blowupTestProfile N).coeff N = -Complex.I * (((N : ℝ) ^ 3 : ℝ) : ℂ)⁻¹ := by
    change blowupTestCoeff N N = _
    unfold blowupTestCoeff
    split_ifs <;> simp at * <;> omega
  rw [hc1, hcN]
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hreal_eq : 2 * (N : ℝ) * (((N : ℝ) ^ 3)⁻¹) = 2 * ((N : ℝ) ^ 2)⁻¹ := by
    field_simp [hN0.ne']
  calc Complex.I * (1 * 1 * (N : ℂ) * (-Complex.I * (((N : ℝ) ^ 3 : ℝ) : ℂ)⁻¹) +
          (N : ℂ) * (-Complex.I * (((N : ℝ) ^ 3 : ℝ) : ℂ)⁻¹) * 1 * 1)
      = (-(Complex.I * Complex.I)) * (2 * (N : ℂ) * (((N : ℝ) ^ 3 : ℝ) : ℂ)⁻¹) := by ring
    _ = 2 * (N : ℂ) * (((N : ℝ) ^ 3 : ℝ) : ℂ)⁻¹ := by simp
    _ = (((2 * (N : ℝ) * (((N : ℝ) ^ 3)⁻¹) : ℝ) : ℂ)) := by push_cast; ring
    _ = (((2 * ((N : ℝ) ^ 2)⁻¹ : ℝ) : ℂ)) := by rw [hreal_eq]

/-- Exact `-(N + 1)`-st Fourier mode of `(H u_N)_x (u_N)_x` for `N ≥ 4`. -/
private lemma coeff_nonlocalTransportRHS_blowupTestProfile_neg_succ (α : ℝ) (hα : 0 < α)
    (hα1 : α ≤ 1) {N : ℕ} (hN : 4 ≤ N) :
    (nonlocalTransportRHS 0 α hα hα1 (blowupTestProfile N)).coeff (-(((N + 1 : ℕ) : ℤ))) =
      (((2 * ((N : ℝ) ^ 2)⁻¹ : ℝ) : ℂ)) := by
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  let u := blowupTestProfile N
  have h := coeff_nonlocalTransportRHS_neg_natCast 0 α hα hα1 u (N + 1)
  simp only [Complex.ofReal_zero, zero_mul, sub_zero] at h
  have hsum : ∑ l ∈ Finset.Ico 1 (N + 1),
      (l : ℂ) * u.coeff (-(l : ℤ)) * (((N + 1 - l : ℕ) : ℂ)) *
        u.coeff (-((N + 1 - l : ℕ) : ℤ)) =
      (1 : ℂ) * u.coeff (-1) * ((N : ℂ)) * u.coeff (-(N : ℤ)) +
        (N : ℂ) * u.coeff (-(N : ℤ)) * (1 : ℂ) * u.coeff (-1) := by
    have hsplit : Finset.Ico 1 (N + 1) = insert 1 (insert N (Finset.Ioo 1 N)) := by
      ext l
      simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_Ioo]
      omega
    rw [hsplit, Finset.sum_insert, Finset.sum_insert]
    · have hzero : ∑ l ∈ Finset.Ioo 1 N,
          (l : ℂ) * u.coeff (-(l : ℤ)) * (((N + 1 - l : ℕ) : ℂ)) *
            u.coeff (-((N + 1 - l : ℕ) : ℤ)) = 0 := by
        refine Finset.sum_eq_zero fun l hl ↦ ?_
        rw [Finset.mem_Ioo] at hl
        have hnot : (-(l : ℤ)) ∉ blowupTestSupport N := by
          simp only [blowupTestSupport, Finset.mem_insert, Finset.mem_singleton]
          omega
        change (l : ℂ) * blowupTestCoeff N _ * _ * _ = 0
        rw [blowupTestCoeff_eq_zero_of_notMem hnot, mul_zero, zero_mul, zero_mul]
      have hsub1 : N + 1 - 1 = N := Nat.add_sub_cancel N 1
      have hsubN : N + 1 - N = 1 := by omega
      rw [hzero, add_zero, hsub1, hsubN]
      simp
    · simp only [Finset.mem_Ioo]
      omega
    · simp only [Finset.mem_insert, Finset.mem_Ioo]
      omega
  rw [hsum] at h
  have hcm1 : u.coeff (-1) = 1 := by
    change blowupTestCoeff N (-1) = 1
    unfold blowupTestCoeff
    simp
  have hcmN : u.coeff (-(N : ℤ)) = Complex.I * (((N : ℝ) ^ 3 : ℝ) : ℂ)⁻¹ := by
    change blowupTestCoeff N (-(N : ℤ)) = _
    unfold blowupTestCoeff
    split_ifs <;> simp at * <;> omega
  rw [hcm1, hcmN] at h
  have hreal_eq : 2 * (N : ℝ) * (((N : ℝ) ^ 3)⁻¹) = 2 * ((N : ℝ) ^ 2)⁻¹ := by
    field_simp [hN0.ne']
  rw [h]
  calc -Complex.I * (1 * 1 * (N : ℂ) * (Complex.I * (((N : ℝ) ^ 3 : ℝ) : ℂ)⁻¹) +
          (N : ℂ) * (Complex.I * (((N : ℝ) ^ 3 : ℝ) : ℂ)⁻¹) * 1 * 1)
      = (-(Complex.I * Complex.I)) * (2 * (N : ℂ) * (((N : ℝ) ^ 3 : ℝ) : ℂ)⁻¹) := by ring
    _ = 2 * (N : ℂ) * (((N : ℝ) ^ 3 : ℝ) : ℂ)⁻¹ := by simp
    _ = (((2 * (N : ℝ) * (((N : ℝ) ^ 3)⁻¹) : ℝ) : ℂ)) := by push_cast; ring
    _ = (((2 * ((N : ℝ) ^ 2)⁻¹ : ℝ) : ℂ)) := by rw [hreal_eq]

/-- Pointwise nonnegativity of the `k`-th Fourier mode pairing
`Re(inner ℂ ((nonlocalTransportRHS 0 α hα hα1 (blowupTestProfile N)).coeff k)
  ((blowupTestProfile N).coeff k))` for every `k : ℤ` and `N ≥ 4`. -/
private lemma blowupTest_mode_pairing_nonneg (α : ℝ) (hα : 0 < α) (hα1 : α ≤ 1)
    {N : ℕ} (hN4 : 4 ≤ N) (k : ℤ) :
    0 ≤ (inner ℂ ((nonlocalTransportRHS 0 α hα hα1 (blowupTestProfile N)).coeff k)
      ((blowupTestProfile N).coeff k)).re := by
  let u := blowupTestProfile N
  let rhs := nonlocalTransportRHS 0 α hα hα1 u
  by_cases hk1 : k = 1 ∨ k = -1
  · rcases hk1 with rfl | rfl
    · have h1 : rhs.coeff 1 = 0 := by
        have h := coeff_nonlocalTransportRHS_natCast 0 α hα hα1 u 1
        simp only [Finset.Ico_self, Finset.sum_empty, mul_zero, Complex.ofReal_zero, zero_mul,
          sub_self, Nat.cast_one] at h
        exact h
      dsimp [rhs]
      rw [h1]
      simp
    · have hm1 : rhs.coeff (-1) = 0 := by
        have h := coeff_nonlocalTransportRHS_neg_natCast 0 α hα hα1 u 1
        simp only [Finset.Ico_self, Finset.sum_empty, mul_zero, Complex.ofReal_zero, zero_mul,
          sub_self, Nat.cast_one] at h
        exact h
      dsimp [rhs]
      rw [hm1]
      simp
  · by_cases hkN : k = (N : ℤ) ∨ k = -((N : ℤ))
    · rcases hkN with rfl | rfl
      · have hN_zero : rhs.coeff (N : ℤ) = 0 := by
          have h := coeff_nonlocalTransportRHS_natCast 0 α hα hα1 u N
          simp only [Complex.ofReal_zero, zero_mul, sub_zero] at h
          have hsum : ∑ l ∈ Finset.Ico 1 N,
              (l : ℂ) * u.coeff l * (((N - l : ℕ) : ℂ)) * u.coeff ((N - l : ℕ) : ℤ) = 0 := by
            refine Finset.sum_eq_zero fun l hl ↦ ?_
            rw [Finset.mem_Ico] at hl
            rcases eq_or_ne l 1 with rfl | hl1
            · have hnot : ((N - 1 : ℕ) : ℤ) ∉ blowupTestSupport N := by
                simp only [blowupTestSupport, Finset.mem_insert, Finset.mem_singleton]
                omega
              change _ * _ * _ * blowupTestCoeff N _ = 0
              rw [blowupTestCoeff_eq_zero_of_notMem hnot, mul_zero]
            · have hnot : (l : ℤ) ∉ blowupTestSupport N := by
                simp only [blowupTestSupport, Finset.mem_insert, Finset.mem_singleton]
                omega
              change (l : ℂ) * blowupTestCoeff N l * _ * _ = 0
              rw [blowupTestCoeff_eq_zero_of_notMem hnot, mul_zero, zero_mul, zero_mul]
          rw [hsum, mul_zero] at h
          exact h
        dsimp [rhs]
        rw [hN_zero]
        simp
      · have hmN_zero : rhs.coeff (-(N : ℤ)) = 0 := by
          have h := coeff_nonlocalTransportRHS_neg_natCast 0 α hα hα1 u N
          simp only [Complex.ofReal_zero, zero_mul, sub_zero] at h
          have hsum : ∑ l ∈ Finset.Ico 1 N,
              (l : ℂ) * u.coeff (-(l : ℤ)) * (((N - l : ℕ) : ℂ)) *
                u.coeff (-((N - l : ℕ) : ℤ)) = 0 := by
            refine Finset.sum_eq_zero fun l hl ↦ ?_
            rw [Finset.mem_Ico] at hl
            rcases eq_or_ne l 1 with rfl | hl1
            · have hnot : (-((N - 1 : ℕ) : ℤ)) ∉ blowupTestSupport N := by
                simp only [blowupTestSupport, Finset.mem_insert, Finset.mem_singleton]
                omega
              change _ * _ * _ * blowupTestCoeff N _ = 0
              rw [blowupTestCoeff_eq_zero_of_notMem hnot, mul_zero]
            · have hnot : (-(l : ℤ)) ∉ blowupTestSupport N := by
                simp only [blowupTestSupport, Finset.mem_insert, Finset.mem_singleton]
                omega
              change (l : ℂ) * blowupTestCoeff N _ * _ * _ = 0
              rw [blowupTestCoeff_eq_zero_of_notMem hnot, mul_zero, zero_mul, zero_mul]
          rw [hsum, mul_zero] at h
          exact h
        dsimp [rhs]
        rw [hmN_zero]
        simp
    · by_cases hkS : k = ((N + 1 : ℕ) : ℤ) ∨ k = -(((N + 1 : ℕ) : ℤ))
      · rcases hkS with rfl | rfl
        · have hsucc := coeff_nonlocalTransportRHS_blowupTestProfile_succ α hα hα1 hN4
          have husucc : u.coeff ((N + 1 : ℕ) : ℤ) = (((N : ℝ) ^ 3 : ℝ) : ℂ)⁻¹ := by
            change blowupTestCoeff N ((N + 1 : ℕ) : ℤ) = _
            unfold blowupTestCoeff
            split_ifs <;> simp at * <;> omega
          rw [RCLike.inner_apply]
          dsimp [rhs, u] at hsucc husucc ⊢
          rw [hsucc, husucc, ← Complex.ofReal_inv, Complex.conj_ofReal,
            ← Complex.ofReal_mul, Complex.ofReal_re]
          positivity
        · have hmsucc := coeff_nonlocalTransportRHS_blowupTestProfile_neg_succ α hα hα1 hN4
          have humsucc : u.coeff (-(((N + 1 : ℕ) : ℤ))) = (((N : ℝ) ^ 3 : ℝ) : ℂ)⁻¹ := by
            change blowupTestCoeff N (-(((N + 1 : ℕ) : ℤ))) = _
            unfold blowupTestCoeff
            split_ifs <;> simp at *; omega
          rw [RCLike.inner_apply]
          dsimp [rhs, u] at hmsucc humsucc ⊢
          rw [hmsucc, humsucc, ← Complex.ofReal_inv, Complex.conj_ofReal,
            ← Complex.ofReal_mul, Complex.ofReal_re]
          positivity
      · have hnot : k ∉ blowupTestSupport N := by
          simp only [blowupTestSupport, Finset.mem_insert, Finset.mem_singleton]
          tauto
        have huk : u.coeff k = 0 := blowupTestCoeff_eq_zero_of_notMem hnot
        simp [u, huk]

/-- Counterexample refuting `\eqref{e21}` (lines 147–154): for every `c : ℝ`, there exists a
real-valued `u ∈ CircleSobolev 3 ℂ` (`u = blowupTestProfile N`) whose homogeneous `\dot{H}^3`
energy pairing `2 Re ∑_{k ∈ ℤ} |k|^6 ⟪(RHS(u))_k, u_k⟫` strictly exceeds `c ‖u‖_{H³}^3`. -/
theorem exists_counterexample_h3_dot_energy_ineq (α : ℝ) (hα : 0 < α) (hα1 : α ≤ 1) (c : ℝ) :
    ∃ u : CircleSobolev 3 ℂ, IsRealProfile u ∧
      c * ‖u‖ ^ 3 <
        2 * (∑' k : ℤ, (((|k| : ℝ) ^ 6 : ℝ) : ℂ) *
          inner ℂ ((nonlocalTransportRHS 0 α hα hα1 u).coeff k) (u.coeff k)).re := by
  let N : ℕ := max 4 (Nat.ceil (max c 0 * 2000) + 1)
  have hN4 : 4 ≤ N := le_max_left _ _
  have hN2 : 2 ≤ N := by omega
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  refine ⟨blowupTestProfile N, isRealProfile_blowupTestProfile N, ?_⟩
  let u := blowupTestProfile N
  let rhs := nonlocalTransportRHS 0 α hα hα1 u
  have hsumm : Summable fun k : ℤ ↦
      ((((|k| : ℝ) ^ 6 : ℝ) : ℂ) * inner ℂ (rhs.coeff k) (u.coeff k)).re := by
    refine summable_of_ne_finset_zero (s := blowupTestSupport N) fun k hk ↦ ?_
    have huk : u.coeff k = 0 := blowupTestCoeff_eq_zero_of_notMem hk
    simp [huk]
  have hre_tsum : (∑' k : ℤ, (((|k| : ℝ) ^ 6 : ℝ) : ℂ) * inner ℂ (rhs.coeff k) (u.coeff k)).re =
      ∑' k : ℤ, ((((|k| : ℝ) ^ 6 : ℝ) : ℂ) * inner ℂ (rhs.coeff k) (u.coeff k)).re := by
    rw [tsum_eq_sum (s := blowupTestSupport N), tsum_eq_sum (s := blowupTestSupport N),
      Complex.re_sum]
    · intro k hk
      have huk : u.coeff k = 0 := blowupTestCoeff_eq_zero_of_notMem hk
      simp [huk]
    · intro k hk
      have huk : u.coeff k = 0 := blowupTestCoeff_eq_zero_of_notMem hk
      simp [huk]
  have hnonneg_term : ∀ k : ℤ,
      0 ≤ ((((|k| : ℝ) ^ 6 : ℝ) : ℂ) * inner ℂ (rhs.coeff k) (u.coeff k)).re := by
    intro k
    rw [Complex.re_ofReal_mul]
    exact mul_nonneg (pow_nonneg (abs_nonneg _) 6)
      (blowupTest_mode_pairing_nonneg α hα hα1 hN4 k)
  have hsingle := hsumm.le_tsum ((N + 1 : ℕ) : ℤ) fun k _ ↦ hnonneg_term k
  have hsucc_val : ((((|(((N + 1 : ℕ) : ℤ))| : ℝ) ^ 6 : ℝ) : ℂ) *
      inner ℂ (rhs.coeff ((N + 1 : ℕ) : ℤ)) (u.coeff ((N + 1 : ℕ) : ℤ))).re =
      (((N : ℝ) + 1) ^ 6) * (2 * ((N : ℝ) ^ 5)⁻¹) := by
    have hsucc := coeff_nonlocalTransportRHS_blowupTestProfile_succ α hα hα1 hN4
    have husucc : u.coeff ((N + 1 : ℕ) : ℤ) = (((N : ℝ) ^ 3 : ℝ) : ℂ)⁻¹ := by
      change blowupTestCoeff N ((N + 1 : ℕ) : ℤ) = _
      unfold blowupTestCoeff
      split_ifs <;> simp at * <;> omega
    have habs : |((((N + 1 : ℕ) : ℤ) : ℝ))| = (N : ℝ) + 1 := by
      rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
      push_cast
      ring
    rw [habs]
    dsimp [rhs, u] at hsucc husucc ⊢
    rw [hsucc, husucc, ← Complex.ofReal_inv, Complex.conj_ofReal,
      ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
    field_simp [hN0.ne']
  have hlower : 4 * (N : ℝ) ≤
      2 * (∑' k : ℤ, (((|k| : ℝ) ^ 6 : ℝ) : ℂ) * inner ℂ (rhs.coeff k) (u.coeff k)).re := by
    rw [hre_tsum]
    have hpow6 : (N : ℝ) ^ 6 ≤ ((N : ℝ) + 1) ^ 6 := by gcongr; linarith
    have h1 : 2 * (N : ℝ) ≤ (((N : ℝ) + 1) ^ 6) * (2 * ((N : ℝ) ^ 5)⁻¹) := by
      calc 2 * (N : ℝ)
          = ((N : ℝ) ^ 6) * (2 * ((N : ℝ) ^ 5)⁻¹) := by field_simp [hN0.ne']
        _ ≤ (((N : ℝ) + 1) ^ 6) * (2 * ((N : ℝ) ^ 5)⁻¹) := by gcongr
    linarith
  have hupper : c * ‖u‖ ^ 3 ≤ max c 0 * 8000 := by
    have hnorm := norm_blowupTestProfile_le hN2
    have hpow3 : ‖u‖ ^ 3 ≤ 20 ^ 3 := by gcongr
    calc c * ‖u‖ ^ 3
        ≤ max c 0 * ‖u‖ ^ 3 :=
          mul_le_mul_of_nonneg_right (le_max_left c 0) (pow_nonneg (norm_nonneg _) 3)
      _ ≤ max c 0 * (20 ^ 3) := mul_le_mul_of_nonneg_left hpow3 (le_max_right c 0)
      _ = max c 0 * 8000 := by norm_num
  have hN_gt : max c 0 * 2000 < (N : ℝ) := by
    have hceil : max c 0 * 2000 ≤ (Nat.ceil (max c 0 * 2000) : ℝ) := Nat.le_ceil _
    have hmax : (Nat.ceil (max c 0 * 2000) + 1 : ℕ) ≤ N := le_max_right _ _
    have hmax' : (Nat.ceil (max c 0 * 2000) : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hmax
    linarith
  by_contra hnot
  push Not at hnot
  change 2 * (∑' k : ℤ, (((|k| : ℝ) ^ 6 : ℝ) : ℂ) * inner ℂ (rhs.coeff k) (u.coeff k)).re ≤
    c * ‖u‖ ^ 3 at hnot
  linarith

/-- Counterexample refuting `\eqref{e22}` (Theorem 2.1, lines 141–163): for every `c : ℝ`, there
exists a real-valued `u ∈ CircleSobolev 3 ℂ` (`u = blowupTestProfile N`) whose `H³` energy
pairing with `nonlocalTransportRHS 0 α hα hα1 u` strictly violates
`2 Re ⟪RHS(u), u⟫_{H³} ≤ c ‖u‖_{H³}^3`. -/
theorem exists_counterexample_h3_energy_ineq (α : ℝ) (hα : 0 < α) (hα1 : α ≤ 1) (c : ℝ) :
    ∃ u : CircleSobolev 3 ℂ, IsRealProfile u ∧
      c * ‖u‖ ^ 3 <
        2 * (∑' k : ℤ, (weight 6 k : ℂ) *
          inner ℂ ((nonlocalTransportRHS 0 α hα hα1 u).coeff k) (u.coeff k)).re := by
  let N : ℕ := max 4 (Nat.ceil (max c 0 * 2000) + 1)
  have hN4 : 4 ≤ N := le_max_left _ _
  have hN2 : 2 ≤ N := by omega
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  refine ⟨blowupTestProfile N, isRealProfile_blowupTestProfile N, ?_⟩
  let u := blowupTestProfile N
  let rhs := nonlocalTransportRHS 0 α hα hα1 u
  have hsumm : Summable fun k : ℤ ↦
      ((weight 6 k : ℂ) * inner ℂ (rhs.coeff k) (u.coeff k)).re := by
    refine summable_of_ne_finset_zero (s := blowupTestSupport N) fun k hk ↦ ?_
    have huk : u.coeff k = 0 := blowupTestCoeff_eq_zero_of_notMem hk
    simp [huk]
  have hre_tsum : (∑' k : ℤ, (weight 6 k : ℂ) * inner ℂ (rhs.coeff k) (u.coeff k)).re =
      ∑' k : ℤ, ((weight 6 k : ℂ) * inner ℂ (rhs.coeff k) (u.coeff k)).re := by
    rw [tsum_eq_sum (s := blowupTestSupport N), tsum_eq_sum (s := blowupTestSupport N),
      Complex.re_sum]
    · intro k hk
      have huk : u.coeff k = 0 := blowupTestCoeff_eq_zero_of_notMem hk
      simp [huk]
    · intro k hk
      have huk : u.coeff k = 0 := blowupTestCoeff_eq_zero_of_notMem hk
      simp [huk]
  have hnonneg_term : ∀ k : ℤ,
      0 ≤ ((weight 6 k : ℂ) * inner ℂ (rhs.coeff k) (u.coeff k)).re := by
    intro k
    rw [Complex.re_ofReal_mul]
    exact mul_nonneg (weight_nonneg 6 k) (blowupTest_mode_pairing_nonneg α hα hα1 hN4 k)
  have hsingle := hsumm.le_tsum ((N + 1 : ℕ) : ℤ) fun k _ ↦ hnonneg_term k
  have hsucc_val : ((weight 6 ((N + 1 : ℕ) : ℤ) : ℂ) *
      inner ℂ (rhs.coeff ((N + 1 : ℕ) : ℤ)) (u.coeff ((N + 1 : ℕ) : ℤ))).re =
      (((N : ℝ) + 2) ^ 6) * (2 * ((N : ℝ) ^ 5)⁻¹) := by
    have hsucc := coeff_nonlocalTransportRHS_blowupTestProfile_succ α hα hα1 hN4
    have husucc : u.coeff ((N + 1 : ℕ) : ℤ) = (((N : ℝ) ^ 3 : ℝ) : ℂ)⁻¹ := by
      change blowupTestCoeff N ((N + 1 : ℕ) : ℤ) = _
      unfold blowupTestCoeff
      split_ifs <;> simp at * <;> omega
    have hw6 : weight 6 ((N + 1 : ℕ) : ℤ) = ((N : ℝ) + 2) ^ 6 := by
      rw [weight_def]
      have habs : |((((N + 1 : ℕ) : ℤ) : ℝ))| = (N : ℝ) + 1 := by
        rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
        push_cast
        ring
      rw [habs]
      have h1 : 1 + ((N : ℝ) + 1) = (N : ℝ) + 2 := by ring
      rw [h1]
      norm_cast
    rw [RCLike.inner_apply, hw6]
    dsimp [rhs, u] at hsucc husucc ⊢
    rw [hsucc, husucc, ← Complex.ofReal_inv, Complex.conj_ofReal,
      ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
    field_simp [hN0.ne']
  have hlower : 4 * (N : ℝ) ≤
      2 * (∑' k : ℤ, (weight 6 k : ℂ) * inner ℂ (rhs.coeff k) (u.coeff k)).re := by
    rw [hre_tsum]
    have hpow6 : (N : ℝ) ^ 6 ≤ ((N : ℝ) + 2) ^ 6 := by gcongr; linarith
    have h1 : 2 * (N : ℝ) ≤ (((N : ℝ) + 2) ^ 6) * (2 * ((N : ℝ) ^ 5)⁻¹) := by
      calc 2 * (N : ℝ)
          = ((N : ℝ) ^ 6) * (2 * ((N : ℝ) ^ 5)⁻¹) := by field_simp [hN0.ne']
        _ ≤ (((N : ℝ) + 2) ^ 6) * (2 * ((N : ℝ) ^ 5)⁻¹) := by gcongr
    linarith
  have hupper : c * ‖u‖ ^ 3 ≤ max c 0 * 8000 := by
    have hnorm := norm_blowupTestProfile_le hN2
    have hpow3 : ‖u‖ ^ 3 ≤ 20 ^ 3 := by gcongr
    calc c * ‖u‖ ^ 3
        ≤ max c 0 * ‖u‖ ^ 3 :=
          mul_le_mul_of_nonneg_right (le_max_left c 0) (pow_nonneg (norm_nonneg _) 3)
      _ ≤ max c 0 * (20 ^ 3) := mul_le_mul_of_nonneg_left hpow3 (le_max_right c 0)
      _ = max c 0 * 8000 := by norm_num
  have hN_gt : max c 0 * 2000 < (N : ℝ) := by
    have hceil : max c 0 * 2000 ≤ (Nat.ceil (max c 0 * 2000) : ℝ) := Nat.le_ceil _
    have hmax : (Nat.ceil (max c 0 * 2000) + 1 : ℕ) ≤ N := le_max_right _ _
    have hmax' : (Nat.ceil (max c 0 * 2000) : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hmax
    linarith
  by_contra hnot
  push Not at hnot
  change 2 * (∑' k : ℤ, (weight 6 k : ℂ) * inner ℂ (rhs.coeff k) (u.coeff k)).re ≤
    c * ‖u‖ ^ 3 at hnot
  linarith

end Papers.arxiv_2108_11741

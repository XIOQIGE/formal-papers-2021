module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas G. Draper, "Quantum Computers Can
   Find Quadratic Nonresidues in Deterministic Polynomial Time", arXiv:2106.03991,
   https://arxiv.org/abs/2106.03991. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_03991.AmplitudeAnalysis
public import CslibFrontier.Computability.QueryComplexity.Quantum.Grover
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Additional Applications: Exact Grover Search and Higher-Order Nonresidues

Formalizes Section 6 (`main.tex`, lines 420–433) of
Thomas G. Draper, *Quantum Computers Can Find Quadratic Nonresidues in Deterministic Polynomial
Time* (`arXiv:2106.03991`):

## Main definitions

* `Papers.arxiv_2106_03991.extIndicator`: doubles a search space `Fin M` by one extra bit
  `Bool` (`Fin (2 * M)`) so that both `|ω, 0⟩` and `|ω, 1⟩` pass the indicator test for `ω ∈ S`.
* `Papers.arxiv_2106_03991.exactGroverSteps`, `exactGroverCos`, `exactGroverAngle`: the
  standard Grover iteration count `k = ⌊π / (4 * searchAngle M t)⌋₊` and complex rotation angle
  `θ` moving the mean to half the unmarked amplitude.
* `Papers.arxiv_2106_03991.exactGroverPhaseOp`, `exactGroverFinalState`: the complex phase
  rotation (`e^{±i θ}` on the two copies of each marked item) followed by `Cslib.Quantum.diffusion`.
* `Papers.arxiv_2106_03991.powerNonresidueFinset`: the `d`-th power nonresidues in
  `{1, …, p - 1}` for a prime `p` with `d ∣ p - 1`.
* `Papers.arxiv_2106_03991.singleStepDoubledState`: single-step (`k = 0`) complex phase
  amplification on a doubled space whenever `4 * |S| ≥ N`.

## Main results

* `exactGroverCos_mem_Icc`: `exactGroverCos M t ∈ [-1, 1]` for every `M ≥ 2` and `1 ≤ t < M`.
* `exactGroverFinalState_uniform_marked`: for ANY marked set `S ⊆ Fin M` of known size
  `1 ≤ |S| < M` (`main.tex:427, 431`), every `x ∈ S` is observed with exact probability
  `1 / |S|`, every `x ∉ S` with probability `0`, and total probability of observing `S` is `1`.
* `exact_grover_single_marked`: specialization to a single marked state `|ω⟩` (`main.tex:421-425`),
  observing `ω` with probability `1` after `⌊π / (4 * groverAngle M)⌋₊` Grover iterations plus
  one complex-rotation step (`≤ π √M / 4 + 1` steps).
* `card_powerNonresidueFinset`: for any `d ≥ 2` and prime `p` with `d ∣ p - 1`, there are
  exactly `(d - 1) * ((p - 1) / d)` `d`-th power nonresidues in `{1, …, p - 1}`.
* `powerNonresidue_single_step_uniform`: cubic and higher `d`-th power nonresidues (`d ≥ 2`,
  prime `p` with `d ∣ p - 1`, `main.tex:429`) are sampled uniformly with probability `1` in a
  single complex-rotation Grover step (`k = 0`).
-/

public section

namespace Papers.arxiv_2106_03991

open Cslib.Quantum Cslib.BitString Finset Real

/-! ### Doubling the search space with one extra bit -/

/-- Canonical bijection `Fin M × Bool ≃ Fin (2 * M)` mapping `(x, false) ↦ 2x` and
`(x, true) ↦ 2x + 1`. -/
def finDoubleEquiv (M : ℕ) : Fin M × Bool ≃ Fin (2 * M) where
  toFun p := ⟨2 * p.1.val + p.2.toNat, by cases p.2 <;> dsimp [Bool.toNat] <;> omega⟩
  invFun j := (⟨j.val / 2, by omega⟩, decide (j.val % 2 = 1))
  left_inv p := by
    rcases p with ⟨⟨x, hx⟩, b⟩
    cases b <;> ext <;> simp; omega
  right_inv j := by
    ext
    dsimp only
    by_cases h : j.val % 2 = 1 <;> simp [h] <;> omega

/-- Indicator function on `Fin (2 * M)` marking both `(ω, false)` and `(ω, true)` for every
`ω ∈ S` (`main.tex:422`). -/
def extIndicator {M : ℕ} (S : Finset (Fin M)) : Fin (2 * M) → Bool :=
  fun j ↦ decide (((finDoubleEquiv M).symm j).1 ∈ S)

/-- The Hamming weight of `extIndicator S` is `2 * S.card`. -/
theorem weight_extIndicator {M : ℕ} (S : Finset (Fin M)) :
    weight (extIndicator S) = 2 * S.card := by
  rw [weight]
  have hbij : (Finset.univ.filter fun j : Fin (2 * M) ↦ extIndicator S j = true).card =
      (S ×ˢ (Finset.univ : Finset Bool)).card := by
    refine Finset.card_bij (fun j _ ↦ (finDoubleEquiv M).symm j) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, extIndicator,
        decide_eq_true_eq] at hj
      exact Finset.mem_product.mpr ⟨hj, Finset.mem_univ _⟩
    · intro j₁ _ j₂ _ h
      exact (finDoubleEquiv M).symm.injective h
    · intro p hp
      refine ⟨finDoubleEquiv M p, ?_, (finDoubleEquiv M).symm_apply_apply p⟩
      simp [extIndicator, (Finset.mem_product.mp hp).1]
  rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_bool, mul_comm]

/-- The Grover search angle is invariant under doubling both `M` and `t`. -/
theorem searchAngle_two_mul (M t : ℕ) : searchAngle (2 * M) (2 * t) = searchAngle M t := by
  simp only [searchAngle, Nat.cast_mul, Nat.cast_ofNat]
  rw [mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]

/-! ### Exact Grover iteration count and complex rotation angle -/

/-- Number of standard Grover iterations before the final complex-rotation step:
`k = ⌊π / (4 * searchAngle M t)⌋₊`. -/
noncomputable def exactGroverSteps (M t : ℕ) : ℕ :=
  ⌊Real.pi / (4 * searchAngle M t)⌋₊

/-- Target cosine of the complex rotation angle `θ` moving the mean to half the unmarked
amplitude after `k = exactGroverSteps M t` standard Grover iterations. -/
noncomputable def exactGroverCos (M t : ℕ) : ℝ :=
  let φ := searchAngle M t
  let ψ := (2 * (exactGroverSteps M t : ℝ) + 1) * φ
  ((2 * (t : ℝ) - (M : ℝ)) * Real.cos ψ) /
    (2 * Real.sqrt ((t : ℝ) * ((M : ℝ) - (t : ℝ))) * Real.sin ψ)

/-- Complex rotation angle `θ = arccos (exactGroverCos M t)` (`main.tex:424`). -/
noncomputable def exactGroverAngle (M t : ℕ) : ℝ :=
  Real.arccos (exactGroverCos M t)

private theorem searchAngle_pos_lt_pi_div_two {M t : ℕ} (ht1 : 1 ≤ t) (htM : t < M) :
    0 < searchAngle M t ∧ searchAngle M t < Real.pi / 2 := by
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have htpos : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  have htM' : (t : ℝ) < M := by exact_mod_cast htM
  have hspos : 0 < Real.sqrt ((t : ℝ) / M) := Real.sqrt_pos.mpr (div_pos htpos hMpos)
  have hslt : Real.sqrt ((t : ℝ) / M) < 1 := by
    rw [Real.sqrt_lt' (by norm_num), one_pow]
    exact (div_lt_one hMpos).mpr htM'
  constructor
  · rw [searchAngle]
    exact Real.arcsin_pos.mpr hspos
  · rw [searchAngle, ← Real.arcsin_one]
    exact Real.arcsin_lt_arcsin (by linarith) hslt le_rfl

/-- Key trigonometric bound: after `k = ⌊π / (4 φ)⌋₊` iterations,
`sin((2k + 1) φ) > 0` and `|cos(2 φ)| ≤ sin((2k + 1) φ)`. -/
theorem sin_exactGrover_ge_abs_cos_two {M t : ℕ} (ht1 : 1 ≤ t) (htM : t < M) :
    0 < Real.sin ((2 * (exactGroverSteps M t : ℝ) + 1) * searchAngle M t) ∧
      |Real.cos (2 * searchAngle M t)| ≤
        Real.sin ((2 * (exactGroverSteps M t : ℝ) + 1) * searchAngle M t) := by
  set φ := searchAngle M t
  obtain ⟨hφpos, hφlt⟩ := searchAngle_pos_lt_pi_div_two ht1 htM
  have hsinφ : Real.sin φ = Real.sqrt ((t : ℝ) / M) := sin_searchAngle htM.le
  by_cases hφ4 : φ ≤ Real.pi / 4
  · -- Case 1: `0 < φ ≤ π / 4`. Then `|(2k + 1) φ - π / 2| ≤ φ`, so
    -- `sin((2k + 1) φ) ≥ cos φ ≥ cos(2 φ) = |cos(2 φ)| ≥ 0`.
    have h4φ : 0 < 4 * φ := by linarith
    have hk_le : (exactGroverSteps M t : ℝ) ≤ Real.pi / (4 * φ) :=
      Nat.floor_le (div_nonneg Real.pi_pos.le h4φ.le)
    have hk_gt : Real.pi / (4 * φ) - 1 < (exactGroverSteps M t : ℝ) :=
      Nat.sub_one_lt_floor _
    have hupper : (2 * (exactGroverSteps M t : ℝ) + 1) * φ ≤ Real.pi / 2 + φ := by
      have h1 : 2 * (exactGroverSteps M t : ℝ) * φ ≤ 2 * (Real.pi / (4 * φ)) * φ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk_le (by norm_num)) hφpos.le
      have h2 : 2 * (Real.pi / (4 * φ)) * φ = Real.pi / 2 := by
        have hφne : φ ≠ 0 := hφpos.ne'
        field_simp [hφne, h4φ.ne']
        ring
      linarith
    have hlower : Real.pi / 2 - φ < (2 * (exactGroverSteps M t : ℝ) + 1) * φ := by
      have h1 : 2 * (Real.pi / (4 * φ) - 1) * φ < 2 * (exactGroverSteps M t : ℝ) * φ :=
        mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hk_gt (by norm_num)) hφpos
      have h2 : 2 * (Real.pi / (4 * φ) - 1) * φ = Real.pi / 2 - 2 * φ := by
        have hφne : φ ≠ 0 := hφpos.ne'
        field_simp [hφne, h4φ.ne']
        ring
      linarith
    have habs : |(2 * (exactGroverSteps M t : ℝ) + 1) * φ - Real.pi / 2| ≤ φ :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    have hsin_eq : Real.sin ((2 * (exactGroverSteps M t : ℝ) + 1) * φ) =
        Real.cos (|(2 * (exactGroverSteps M t : ℝ) + 1) * φ - Real.pi / 2|) := by
      rw [Real.cos_abs, ← Real.sin_add_pi_div_two]
      congr 1
      ring
    have hcos_ge : Real.cos φ ≤
      Real.cos (|(2 * (exactGroverSteps M t : ℝ) + 1) * φ - Real.pi / 2|) :=
      Real.strictAntiOn_cos.antitoneOn
        ⟨abs_nonneg _, habs.trans (by linarith)⟩
        ⟨hφpos.le, by linarith⟩ habs
    have hcos_2φ : Real.cos (2 * φ) ≤ Real.cos φ :=
      Real.strictAntiOn_cos.antitoneOn
        ⟨hφpos.le, by linarith⟩
        ⟨by linarith, by linarith⟩ (by linarith)
    have hcos2_nn : 0 ≤ Real.cos (2 * φ) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
    have hcos_pos : 0 < Real.cos φ :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    rw [hsin_eq, abs_of_nonneg hcos2_nn]
    exact ⟨lt_of_lt_of_le hcos_pos hcos_ge, hcos_2φ.trans hcos_ge⟩
  · -- Case 2: `π / 4 < φ < π / 2`. Then `k = 0`, so `(2k + 1) φ = φ`, and `|cos(2φ)| ≤ sin φ`.
    push Not at hφ4
    have hlt1 : Real.pi / (4 * φ) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    have hk0 : exactGroverSteps M t = 0 := Nat.floor_eq_zero.mpr hlt1
    rw [hk0]
    simp only [Nat.cast_zero, mul_zero, zero_add, one_mul]
    have hspos : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφpos (by linarith)
    have hsle1 : Real.sin φ ≤ 1 := Real.sin_le_one φ
    have hcos2 : Real.cos (2 * φ) = 1 - 2 * Real.sin φ ^ 2 := by
      rw [Real.cos_two_mul']
      linarith [Real.sin_sq_add_cos_sq φ]
    have hs_ge_half : (1 / 2 : ℝ) ≤ Real.sin φ := by
      have hpi6 : Real.pi / 6 < φ := by linarith
      have hmono := Real.sin_le_sin_of_le_of_le_pi_div_two
        (by linarith : -(Real.pi / 2) ≤ Real.pi / 6) hφlt.le hpi6.le
      rw [Real.sin_pi_div_six] at hmono
      exact hmono
    refine ⟨hspos, abs_le.mpr ⟨?_, ?_⟩⟩
    · rw [hcos2]; nlinarith
    · rw [hcos2]; nlinarith

/-- For every `M ≥ 2` and `1 ≤ t < M`, `exactGroverCos M t ∈ [-1, 1]`, so `exactGroverAngle M t`
satisfies `cos (exactGroverAngle M t) = exactGroverCos M t`. -/
theorem exactGroverCos_mem_Icc {M t : ℕ} (ht1 : 1 ≤ t) (htM : t < M) :
    -1 ≤ exactGroverCos M t ∧ exactGroverCos M t ≤ 1 := by
  set φ := searchAngle M t
  set ψ := (2 * (exactGroverSteps M t : ℝ) + 1) * φ
  obtain ⟨hsin_pos, hsin_ge⟩ := sin_exactGrover_ge_abs_cos_two ht1 htM
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have htpos : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  have hMtpos : (0 : ℝ) < (M : ℝ) - t := by
    have : (t : ℝ) < M := by exact_mod_cast htM
    linarith
  have hcos2 : Real.cos (2 * φ) = ((M : ℝ) - 2 * t) / M := by
    have hcos2' : Real.cos (2 * φ) = 1 - 2 * Real.sin φ ^ 2 := by
      rw [Real.cos_two_mul']
      linarith [Real.sin_sq_add_cos_sq φ]
    rw [hcos2', sin_searchAngle htM.le, Real.sq_sqrt (by positivity)]
    field_simp [hMpos.ne']
  have hsq_bound : ((M : ℝ) - 2 * t) ^ 2 ≤ (M : ℝ) ^ 2 * Real.sin ψ ^ 2 := by
    rw [hcos2, abs_div, abs_of_pos hMpos] at hsin_ge
    have h1 : |(M : ℝ) - 2 * t| ≤ Real.sin ψ * (M : ℝ) := (div_le_iff₀ hMpos).mp hsin_ge
    have h2 := mul_self_le_mul_self (abs_nonneg _) h1
    nlinarith [sq_abs ((M : ℝ) - 2 * t)]
  have hden_pos : 0 < 2 * Real.sqrt ((t : ℝ) * ((M : ℝ) - t)) * Real.sin ψ := by positivity
  have hsq_le : exactGroverCos M t ^ 2 ≤ 1 := by
    rw [exactGroverCos, div_pow, div_le_one (by positivity)]
    have hsqrt_sq : Real.sqrt ((t : ℝ) * ((M : ℝ) - t)) ^ 2 = (t : ℝ) * ((M : ℝ) - t) :=
      Real.sq_sqrt (by positivity)
    have hcs : Real.cos ψ ^ 2 = 1 - Real.sin ψ ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq ψ]
    have hmul : (2 * Real.sqrt ((t : ℝ) * ((M : ℝ) - t)) * Real.sin ψ) ^ 2 =
        4 * (t : ℝ) * ((M : ℝ) - t) * Real.sin ψ ^ 2 := by
      rw [mul_pow, mul_pow, hsqrt_sq]; ring
    rw [mul_pow, hcs, hmul]
    nlinarith
  exact abs_le.mp (by nlinarith [sq_abs (exactGroverCos M t)])

/-! ### Complex phase rotation and exact Grover diffusion -/

/-- Unitary operator on `State (2 * M) Unit` rotating `(j, true, ())` by `e^{i θ}` when `j` is an
even copy of `ω ∈ S`, by `e^{-i θ}` when `j` is an odd copy of `ω ∈ S`, and fixing all other
states (`main.tex:424`). -/
noncomputable def exactGroverPhaseMatrix {M : ℕ} (S : Finset (Fin M)) (θ : ℝ) :
    Matrix.unitaryGroup (Fin (2 * M) × Bool × Unit) ℂ :=
  ⟨Matrix.diagonal fun p ↦
      if groverControl p ∧ ((finDoubleEquiv M).symm p.1).1 ∈ S then
        if ((finDoubleEquiv M).symm p.1).2 then
          Complex.exp (-(Complex.I * (θ : ℂ)))
        else
          Complex.exp (Complex.I * (θ : ℂ))
      else 1, by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1 with p : 1
    have hnorm (r : ℝ) :
        Complex.exp (Complex.I * (r : ℂ)) * (starRingEnd ℂ) (Complex.exp (Complex.I * (r : ℂ))) =
          1 := by
      rw [← Complex.exp_conj, ← Complex.exp_add]
      have h0 : Complex.I * (r : ℂ) + (starRingEnd ℂ) (Complex.I * (r : ℂ)) = 0 := by
        simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]; ring
      rw [h0, Complex.exp_zero]
    simp only [Pi.star_apply, RCLike.star_def]
    split_ifs with h1 h2
    · rw [show -(Complex.I * (θ : ℂ)) = Complex.I * ((-θ : ℝ) : ℂ) by push_cast; ring]
      exact hnorm (-θ)
    · exact hnorm θ
    · simp⟩

/-- The complex phase-rotation isometry equivalence for Section 6 (`main.tex:424`). -/
noncomputable def exactGroverPhaseOp {M : ℕ} (S : Finset (Fin M)) (θ : ℝ) :
    State (2 * M) Unit ≃ₗᵢ[ℂ] State (2 * M) Unit :=
  unitaryEquiv (exactGroverPhaseMatrix S θ)

/-- Coordinate formula for `exactGroverPhaseOp`. -/
theorem exactGroverPhaseOp_apply {M : ℕ} (S : Finset (Fin M)) (θ : ℝ)
    (ψ : State (2 * M) Unit) (p : Fin (2 * M) × Bool × Unit) :
    (exactGroverPhaseOp S θ ψ).ofLp p =
      (if groverControl p ∧ ((finDoubleEquiv M).symm p.1).1 ∈ S then
        if ((finDoubleEquiv M).symm p.1).2 then
          Complex.exp (-(Complex.I * (θ : ℂ)))
        else
          Complex.exp (Complex.I * (θ : ℂ))
      else 1) * ψ.ofLp p := by
  simp [exactGroverPhaseOp, exactGroverPhaseMatrix, Matrix.mulVec_diagonal]

/-- Final quantum state of Section 6's deterministic Grover algorithm for any marked set
`S ⊆ Fin M`: `k = exactGroverSteps M S.card` standard Grover iterations on the doubled space
`Fin (2 * M)`, followed by complex phase rotation by `± exactGroverAngle M S.card` on `S × Bool`,
followed by one final Grover diffusion `Cslib.Quantum.diffusion (2 * M)`. -/
noncomputable def exactGroverFinalState {M : ℕ} (S : Finset (Fin M)) : State (2 * M) Unit :=
  diffusion (2 * M)
    (exactGroverPhaseOp S (exactGroverAngle M S.card)
      (run (grover (2 * M)) (uniform (2 * M)) (extIndicator S) (exactGroverSteps M S.card)))

/-- General exact amplification lemma: given a state with uniform real amplitude `α` on `S × Bool`
and uniform real amplitude `β` on `Sᶜ × Bool` (with control bit `1` and `0` on control bit `0`),
rotating `(s, false)` by `e^{i θ}` and `(s, true)` by `e^{-i θ}` where
`2 * t * α * cos θ = (2 * t - M) * β`, followed by `diffusion (2 * M)`, sends every unmarked
state to `0` and gives every marked state squared amplitude `1 / (2 * t)` when the state has unit
norm (`2 * t * α^2 + 2 * (M - t) * β^2 = 1`). -/
theorem diffusion_exactPhase_uniform {M : ℕ} (S : Finset (Fin M))
    (ht1 : 1 ≤ S.card) (htM : S.card < M) (α β θ : ℝ)
    (hmean_cond : 2 * (S.card : ℝ) * α * Real.cos θ = (2 * (S.card : ℝ) - (M : ℝ)) * β)
    (hunit : 2 * (S.card : ℝ) * α ^ 2 + 2 * ((M : ℝ) - (S.card : ℝ)) * β ^ 2 = 1)
    (ψ₀ : State (2 * M) Unit)
    (hψ₀ : ∀ p : Fin (2 * M) × Bool × Unit,
      ψ₀.ofLp p = if groverControl p then
        ((if ((finDoubleEquiv M).symm p.1).1 ∈ S then α else β : ℝ) : ℂ) else 0) :
    let ψ := diffusion (2 * M) (exactGroverPhaseOp S θ ψ₀)
    (∀ p : Fin (2 * M) × Bool × Unit,
      ¬ (groverControl p ∧ ((finDoubleEquiv M).symm p.1).1 ∈ S) → ψ.ofLp p = 0) ∧
    (∀ p : Fin (2 * M) × Bool × Unit,
      groverControl p ∧ ((finDoubleEquiv M).symm p.1).1 ∈ S →
        ‖ψ.ofLp p‖ ^ 2 = (2 * (S.card : ℝ))⁻¹) := by
  intro ψ
  set t := S.card
  have hMpos : 0 < 2 * M := by omega
  have hMne : ((2 * M : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hMpos.ne'
  have htpos : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  -- Step 1: Compute the control-1 sum of `exactGroverPhaseOp S θ ψ₀`.
  have hsum : (∑ q : Fin (2 * M) × Bool × Unit,
      if groverControl q then (exactGroverPhaseOp S θ ψ₀).ofLp q else 0) =
      ((M : ℂ) * (β : ℂ)) := by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.univ_unit, Finset.sum_singleton,
      groverControl_mk, ↓reduceIte, Bool.false_eq_true, add_zero]
    rw [← (finDoubleEquiv M).sum_comp, Fintype.sum_prod_type]
    have hinner (x : Fin M) :
        (∑ b : Bool, (exactGroverPhaseOp S θ ψ₀).ofLp (finDoubleEquiv M (x, b), true, ())) =
          if x ∈ S then (2 * (α : ℂ) * (Real.cos θ : ℂ)) else 2 * (β : ℂ) := by
      rw [Fintype.sum_bool]
      simp only [exactGroverPhaseOp_apply, hψ₀, groverControl_mk, Equiv.symm_apply_apply,
        true_and]
      by_cases hx : x ∈ S
      · simp only [hx, ↓reduceIte, Bool.false_eq_true]
        rw [show -(Complex.I * (θ : ℂ)) = (-(θ : ℂ)) * Complex.I by ring,
          mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I, Complex.exp_mul_I,
          Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos]
        ring
      · simp only [hx, ↓reduceIte, one_mul]
        ring
    simp_rw [hinner]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const]
    have hcardS : (Finset.univ.filter fun x : Fin M ↦ x ∈ S).card = t := by
      rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
    have hcardSc : (Finset.univ.filter fun x : Fin M ↦ x ∉ S).card = M - t := by
      have hcompl : (Finset.univ.filter fun x : Fin M ↦ x ∉ S) = Finset.univ \ S := by
        ext x; simp
      rw [hcompl, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    rw [hcardS, hcardSc, nsmul_eq_mul, nsmul_eq_mul]
    have hsub_c : ((M - t : ℕ) : ℂ) = (M : ℂ) - (t : ℂ) := by
      rw [Nat.cast_sub htM.le]
    have hmc : 2 * (t : ℂ) * (α : ℂ) * (Real.cos θ : ℂ) = (2 * (t : ℂ) - (M : ℂ)) * (β : ℂ) := by
      exact_mod_cast hmean_cond
    rw [hsub_c]
    linear_combination hmc
  -- Step 2: Therefore `2 * (2 * M)⁻¹ * hsum = β`!
  have h2mean : 2 * (((2 * M : ℕ) : ℂ)⁻¹ *
      ∑ q : Fin (2 * M) × Bool × Unit,
        if groverControl q then (exactGroverPhaseOp S θ ψ₀).ofLp q else 0) = (β : ℂ) := by
    rw [hsum]
    push_cast
    have hMne' : (M : ℂ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
    field_simp [hMne']
  -- Step 3: Evaluate `ψ.ofLp p` for every `p`.
  have hψ_eval (p : Fin (2 * M) × Bool × Unit) :
      ψ.ofLp p = (if groverControl p then (β : ℂ) else 0) -
        (exactGroverPhaseOp S θ ψ₀).ofLp p := by
    change (diffusion (2 * M) (exactGroverPhaseOp S θ ψ₀)).ofLp p = _
    rw [diffusion_apply hMpos]
    by_cases hc : groverControl p
    · rw [ite_eq_left hc, ite_eq_left hc, h2mean]
    · simp [hc]
  constructor
  · intro p hp
    rw [hψ_eval p, exactGroverPhaseOp_apply, hψ₀]
    by_cases hc : groverControl p
    · have hnotS : ((finDoubleEquiv M).symm p.1).1 ∉ S := fun h ↦ hp ⟨hc, h⟩
      simp [hc, hnotS]
    · simp [hc]
  · intro p hp
    rcases hp with ⟨hc, hS⟩
    rw [hψ_eval p, exactGroverPhaseOp_apply, hψ₀]
    simp only [hc, hS, and_self, ↓reduceIte]
    have hnorm_sq_eq (s : ℝ) (hs : s = 1 ∨ s = -1) :
        ‖(β : ℂ) - ((Real.cos θ : ℂ) + Complex.I * ((s * Real.sin θ : ℝ) : ℂ)) * (α : ℂ)‖ ^ 2 =
          (2 * (t : ℝ))⁻¹ := by
      have hre_im : (β : ℂ) - ((Real.cos θ : ℂ) + Complex.I * ((s * Real.sin θ : ℝ) : ℂ)) *
            (α : ℂ) =
          (((β - α * Real.cos θ : ℝ) : ℂ)) + Complex.I * (((-(s * α * Real.sin θ) : ℝ) : ℂ)) := by
        push_cast; ring
      rw [hre_im, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
        Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, add_zero, Complex.add_im,
        Complex.mul_im, one_mul, zero_add]
      have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
      have htrig : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
      have hnorm_calc :
          (β - α * Real.cos θ) * (β - α * Real.cos θ) +
            -(s * α * Real.sin θ) * -(s * α * Real.sin θ) =
          β ^ 2 - 2 * α * β * Real.cos θ + α ^ 2 := by
        have : -(s * α * Real.sin θ) * -(s * α * Real.sin θ) = s ^ 2 * α ^ 2 * Real.sin θ ^ 2 := by
          ring
        rw [this, hs2, one_mul]
        linear_combination α ^ 2 * htrig
      rw [hnorm_calc]
      -- Use `2 * t * α * cos θ = (2 * t - M) * β` and `2 * t * α^2 + 2 * (M - t) * β^2 = 1`!
      have htne : (2 * (t : ℝ)) ≠ 0 := by positivity
      field_simp [htne]
      linear_combination hunit - 2 * β * hmean_cond
    by_cases hb : ((finDoubleEquiv M).symm p.1).2 = true
    · rw [ite_eq_left hb,
        show -(Complex.I * (θ : ℂ)) = (-(θ : ℂ)) * Complex.I by ring,
        Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos,
        ← Complex.ofReal_sin]
      have hrewrite :
          (β : ℂ) - ((Real.cos θ : ℂ) + -(Real.sin θ : ℂ) * Complex.I) * (α : ℂ) =
            (β : ℂ) - ((Real.cos θ : ℂ) +
              Complex.I * (((-1 : ℝ) * Real.sin θ : ℝ) : ℂ)) * (α : ℂ) := by
        push_cast; ring
      rw [hrewrite]
      exact hnorm_sq_eq (-1) (Or.inr rfl)
    · rw [ite_eq_right hb, mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      have hrewrite :
          (β : ℂ) - ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I) * (α : ℂ) =
            (β : ℂ) - ((Real.cos θ : ℂ) +
              Complex.I * (((1 : ℝ) * Real.sin θ : ℝ) : ℂ)) * (α : ℂ) := by
        push_cast; ring
      rw [hrewrite]
      exact hnorm_sq_eq 1 (Or.inl rfl)

private theorem measureProb_of_double_support {M : ℕ} (S : Finset (Fin M))
    (ht1 : 1 ≤ S.card) (ψ : State (2 * M) Unit)
    (hzero : ∀ p : Fin (2 * M) × Bool × Unit,
      ¬ (groverControl p ∧ ((finDoubleEquiv M).symm p.1).1 ∈ S) → ψ.ofLp p = 0)
    (hmarked : ∀ p : Fin (2 * M) × Bool × Unit,
      groverControl p ∧ ((finDoubleEquiv M).symm p.1).1 ∈ S →
        ‖ψ.ofLp p‖ ^ 2 = (2 * (S.card : ℝ))⁻¹) :
    (∀ ω : Fin M,
      measureProb ψ
        (Finset.univ.filter fun p : Fin (2 * M) × Bool × Unit ↦
          ((finDoubleEquiv M).symm p.1).1 = ω) =
        if ω ∈ S then (S.card : ℝ)⁻¹ else 0) ∧
    measureProb ψ
      (Finset.univ.filter fun p : Fin (2 * M) × Bool × Unit ↦
        ((finDoubleEquiv M).symm p.1).1 ∈ S) = 1 := by
  have htpos : (0 : ℝ) < S.card := by exact_mod_cast (by omega : 0 < S.card)
  have hsingle (ω : Fin M) :
      measureProb ψ
        (Finset.univ.filter fun p : Fin (2 * M) × Bool × Unit ↦
          ((finDoubleEquiv M).symm p.1).1 = ω) =
        if ω ∈ S then (S.card : ℝ)⁻¹ else 0 := by
    rw [measureProb]
    by_cases hω : ω ∈ S
    · rw [ite_eq_left hω]
      let p₀ : Fin (2 * M) × Bool × Unit := (finDoubleEquiv M (ω, false), true, ())
      let p₁ : Fin (2 * M) × Bool × Unit := (finDoubleEquiv M (ω, true), true, ())
      have hpne : p₀ ≠ p₁ := by
        intro hEq
        have h1 := congrArg
          (fun p : Fin (2 * M) × Bool × Unit ↦ ((finDoubleEquiv M).symm p.1).2) hEq
        simp [p₀, p₁] at h1
      have hsub : ({p₀, p₁} : Finset (Fin (2 * M) × Bool × Unit)) ⊆
          Finset.univ.filter fun p ↦ ((finDoubleEquiv M).symm p.1).1 = ω := by
        intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl <;> simp [p₀, p₁]
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_pair hpne,
          hmarked p₀ ⟨rfl, by simp [p₀, hω]⟩,
          hmarked p₁ ⟨rfl, by simp [p₁, hω]⟩]
        field_simp [htpos.ne']
        ring
      · intro p hp hpnot
        have hnotc : ¬ (groverControl p ∧ ((finDoubleEquiv M).symm p.1).1 ∈ S) := by
          rintro ⟨hc, _⟩
          apply hpnot
          have h1 : ((finDoubleEquiv M).symm p.1).1 = ω := (Finset.mem_filter.mp hp).2
          have hpair : p.1 = finDoubleEquiv M (ω, ((finDoubleEquiv M).symm p.1).2) := by
            have hprod : (finDoubleEquiv M).symm p.1 = (ω, ((finDoubleEquiv M).symm p.1).2) :=
              Prod.ext h1 rfl
            rw [← hprod, Equiv.apply_symm_apply]
          rcases p with ⟨j, b, ⟨⟩⟩
          simp only [groverControl_mk] at hc
          subst hc
          rw [Finset.mem_insert, Finset.mem_singleton]
          cases hb : ((finDoubleEquiv M).symm j).2
          · left; exact Prod.ext (by simpa [hb] using hpair) rfl
          · right; exact Prod.ext (by simpa [hb] using hpair) rfl
        rw [hzero p hnotc]
        simp
    · rw [ite_eq_right hω]
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      have h1 : ((finDoubleEquiv M).symm p.1).1 = ω := (Finset.mem_filter.mp hp).2
      rw [hzero p (fun h ↦ hω (h1 ▸ h.2))]
      simp
  refine ⟨hsingle, ?_⟩
  have hpart : (Finset.univ.filter fun p : Fin (2 * M) × Bool × Unit ↦
      ((finDoubleEquiv M).symm p.1).1 ∈ S) =
      S.biUnion (fun ω ↦ Finset.univ.filter fun p : Fin (2 * M) × Bool × Unit ↦
        ((finDoubleEquiv M).symm p.1).1 = ω) := by
    ext p
    simp
  rw [measureProb, hpart, Finset.sum_biUnion]
  · have hstep : ∀ ω ∈ S,
        ∑ p ∈ Finset.univ.filter (fun p : Fin (2 * M) × Bool × Unit ↦
          ((finDoubleEquiv M).symm p.1).1 = ω), ‖ψ.ofLp p‖ ^ 2 = (S.card : ℝ)⁻¹ := by
      intro ω hω
      have hs := hsingle ω
      rw [measureProb, ite_eq_left hω] at hs
      exact hs
    rw [Finset.sum_congr rfl hstep, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ htpos.ne']
  · intro ω₁ _ ω₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro p h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)

/-- Section 6 (`main.tex:427, 431`): **Exact deterministic uniform sampling of any marked set
`S ⊆ Fin M` of known size `1 ≤ |S| < M`**.
Measuring `exactGroverFinalState S` and discarding the extra bit observes each `ω ∈ S` with
exact probability `1 / |S|`, every `x ∉ S` with probability `0`, and an element of `S` with
total probability `1`. -/
theorem exactGroverFinalState_uniform_marked {M : ℕ} (S : Finset (Fin M))
    (ht1 : 1 ≤ S.card) (htM : S.card < M) :
    (∀ ω : Fin M,
      measureProb (exactGroverFinalState S)
        (Finset.univ.filter fun p : Fin (2 * M) × Bool × Unit ↦
          ((finDoubleEquiv M).symm p.1).1 = ω) =
        if ω ∈ S then (S.card : ℝ)⁻¹ else 0) ∧
    measureProb (exactGroverFinalState S)
      (Finset.univ.filter fun p : Fin (2 * M) × Bool × Unit ↦
        ((finDoubleEquiv M).symm p.1).1 ∈ S) = 1 := by
  set t := S.card
  set φ := searchAngle M t
  set k := exactGroverSteps M t
  set ψ_k := (2 * (k : ℝ) + 1) * φ
  set α := Real.sin ψ_k / Real.sqrt (2 * t)
  set β := Real.cos ψ_k / Real.sqrt (2 * M - 2 * t)
  have hMpos : 0 < 2 * M := by omega
  have htpos : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  have hMtpos : (0 : ℝ) < (M : ℝ) - t := by
    have : (t : ℝ) < M := by exact_mod_cast htM
    linarith
  have hsin_pos : 0 < Real.sin ψ_k := (sin_exactGrover_ge_abs_cos_two ht1 htM).1
  have hcos_θ : Real.cos (exactGroverAngle M t) = exactGroverCos M t := by
    have hIcc := exactGroverCos_mem_Icc ht1 htM
    exact Real.cos_arccos hIcc.1 hIcc.2
  have hmean_cond : 2 * (t : ℝ) * α * Real.cos (exactGroverAngle M t) =
      (2 * (t : ℝ) - (M : ℝ)) * β := by
    rw [hcos_θ, exactGroverCos]
    have h2t_pos : 0 < Real.sqrt (2 * (t : ℝ)) := by positivity
    have h2Mt_pos : 0 < Real.sqrt (2 * ((M : ℝ) - (t : ℝ))) :=
      Real.sqrt_pos.mpr (by linarith)
    have hprod_sqrt : Real.sqrt (2 * (t : ℝ)) * Real.sqrt (2 * ((M : ℝ) - (t : ℝ))) =
        2 * Real.sqrt ((t : ℝ) * ((M : ℝ) - t)) := by
      rw [← Real.sqrt_mul (by positivity),
        show 2 * (t : ℝ) * (2 * ((M : ℝ) - (t : ℝ))) = 2 ^ 2 * ((t : ℝ) * ((M : ℝ) - t)) by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    have hstMt : 0 < Real.sqrt ((t : ℝ) * ((M : ℝ) - t)) := by positivity
    have hsq2t : Real.sqrt (2 * (t : ℝ)) ^ 2 = 2 * (t : ℝ) := Real.sq_sqrt (by positivity)
    have hkey : (t : ℝ) * Real.sqrt (2 * ((M : ℝ) - t)) =
        Real.sqrt (2 * (t : ℝ)) * Real.sqrt ((t : ℝ) * ((M : ℝ) - t)) := by
      apply mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0)
      calc 2 * ((t : ℝ) * Real.sqrt (2 * ((M : ℝ) - t)))
          = (Real.sqrt (2 * (t : ℝ)) ^ 2) * Real.sqrt (2 * ((M : ℝ) - t)) := by
              rw [hsq2t]; ring
        _ = Real.sqrt (2 * (t : ℝ)) *
              (Real.sqrt (2 * (t : ℝ)) * Real.sqrt (2 * ((M : ℝ) - t))) := by ring
        _ = 2 * (Real.sqrt (2 * (t : ℝ)) * Real.sqrt ((t : ℝ) * ((M : ℝ) - t))) := by
              rw [hprod_sqrt]; ring
    change 2 * (t : ℝ) * (Real.sin ψ_k / Real.sqrt (2 * t)) *
        (((2 * (t : ℝ) - (M : ℝ)) * Real.cos ψ_k) /
          (2 * Real.sqrt ((t : ℝ) * ((M : ℝ) - t)) * Real.sin ψ_k)) =
        (2 * (t : ℝ) - (M : ℝ)) * (Real.cos ψ_k / Real.sqrt (2 * M - 2 * t))
    rw [show (2 : ℝ) * M - 2 * t = 2 * ((M : ℝ) - t) by ring]
    field_simp [h2t_pos.ne', h2Mt_pos.ne', hstMt.ne', hsin_pos.ne']
    linear_combination ((2 * (t : ℝ) - (M : ℝ)) * Real.cos ψ_k) * hkey
  have hunit : 2 * (t : ℝ) * α ^ 2 + 2 * ((M : ℝ) - t) * β ^ 2 = 1 := by
    simp only [α, β, div_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * t),
      Real.sq_sqrt (by linarith : (0 : ℝ) ≤ 2 * (M : ℝ) - 2 * t)]
    have h1 : 2 * (t : ℝ) ≠ 0 := by positivity
    have h2 : 2 * (M : ℝ) - 2 * (t : ℝ) ≠ 0 := by linarith
    have htrig := Real.sin_sq_add_cos_sq ψ_k
    field_simp [h1, h2]
    linear_combination htrig
  have hψ₀ : ∀ p : Fin (2 * M) × Bool × Unit,
      (run (grover (2 * M)) (uniform (2 * M)) (extIndicator S) k).ofLp p =
        if groverControl p then
          ((if ((finDoubleEquiv M).symm p.1).1 ∈ S then α else β : ℝ) : ℂ) else 0 := by
    intro p
    rw [run_grover_of_weight hMpos (extIndicator S) k p, weight_extIndicator S, searchAngle_two_mul]
    simp only [extIndicator, decide_eq_true_eq, Nat.cast_mul, Nat.cast_ofNat]
    rfl
  obtain ⟨hzero, hmarked⟩ := diffusion_exactPhase_uniform S ht1 htM α β (exactGroverAngle M t)
    hmean_cond hunit _ hψ₀
  exact measureProb_of_double_support S ht1 (exactGroverFinalState S) hzero hmarked

/-- Section 6 (`main.tex:421-425`): **Exact deterministic Grover's algorithm for a single marked
state `|ω⟩`**.
For any `M ≥ 2` and any `ω : Fin M`, running `⌊π / (4 * groverAngle M)⌋₊ ≤ π √M / 4` standard
Grover iterations on the doubled space `Fin (2 * M)` followed by one complex-rotation Grover step
yields `ω` (either `|ω, 0⟩` or `|ω, 1⟩`) with exact probability `1`. -/
theorem exact_grover_single_marked {M : ℕ} (hM : 2 ≤ M) (ω : Fin M) :
    measureProb (exactGroverFinalState {ω})
      (Finset.univ.filter fun p : Fin (2 * M) × Bool × Unit ↦
        ((finDoubleEquiv M).symm p.1).1 = ω) = 1 ∧
    exactGroverSteps M ({ω} : Finset (Fin M)).card = ⌊Real.pi / (4 * groverAngle M)⌋₊ := by
  have ht1 : 1 ≤ ({ω} : Finset (Fin M)).card := by simp
  have htM : ({ω} : Finset (Fin M)).card < M := by simp; omega
  have hmain := (exactGroverFinalState_uniform_marked {ω} ht1 htM).1 ω
  simp only [Finset.mem_singleton, ↓reduceIte, Finset.card_singleton, Nat.cast_one,
    inv_one] at hmain
  refine ⟨hmain, ?_⟩
  simp only [exactGroverSteps, Finset.card_singleton, searchAngle, groverAngle, Nat.cast_one,
    one_div, Real.sqrt_inv]

/-! ### Cubic and higher `d`-th power nonresidues (`main.tex:429`) -/

/-- The finite set of `d`-th power nonresidues modulo a prime `p` represented in `{1, …, p - 1}`. -/
noncomputable def powerNonresidueFinset (d p : ℕ) : Finset ℕ :=
  let _ := Classical.decPred fun x : ℕ ↦ ¬ ∃ y : ZMod p, y ^ d = (x : ZMod p)
  (Finset.Ico 1 p).filter fun x ↦ ¬ ∃ y : ZMod p, y ^ d = (x : ZMod p)

private theorem mem_powerNonresidueFinset_iff {d p x : ℕ} :
    x ∈ powerNonresidueFinset d p ↔
      (1 ≤ x ∧ x < p) ∧ ¬ ∃ y : ZMod p, y ^ d = (x : ZMod p) := by
  simp [powerNonresidueFinset]

/-- The `d`-th power nonresidues modulo `p` embedded into `Fin (qnrSpaceSize p)`. -/
noncomputable def powerNonresidueSearchSet (d p : ℕ) : Finset (Fin (qnrSpaceSize p)) :=
  Finset.univ.filter fun x ↦ x.val ∈ powerNonresidueFinset d p

/-- Section 6 (`main.tex:429`): for any `d ≥ 2` and prime `p` with `d ∣ p - 1`, there are
exactly `(d - 1) * ((p - 1) / d)` `d`-th power nonresidues in `{1, …, p - 1}`. -/
theorem card_powerNonresidueFinset {d p : ℕ} [hp : Fact p.Prime] (hd : 2 ≤ d) (hdvd : d ∣ p - 1) :
    (powerNonresidueFinset d p).card = (d - 1) * ((p - 1) / d) := by
  classical
  have hp2 : 2 ≤ p := hp.out.two_le
  have hp_card : Fintype.card (ZMod p)ˣ = p - 1 := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime hp.out]
  -- Count `d`-th power residues in `(ZMod p)ˣ` via a cyclic generator `g`.
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, hp_card]
  have hker_card : (Finset.univ.filter fun u : (ZMod p)ˣ ↦ u ^ d = 1).card = d := by
    obtain ⟨q, hq⟩ := hdvd
    have hqpos : 0 < q := by
      have : 0 < p - 1 := by
        have : p ≠ 2 := by
          intro h2; rw [h2] at hq
          have : d * q = 1 := hq.symm
          have := Nat.eq_one_of_mul_eq_one_right this
          omega
        omega
      nlinarith
    have hbij : (Finset.univ.filter fun u : (ZMod p)ˣ ↦ u ^ d = 1).card =
        (Finset.range d).card := by
      refine Finset.card_bij (fun u _ ↦ ?_) ?_ ?_ ?_
      · exact (Nat.find (mem_powers_iff_mem_zpowers.mpr (hg u))) / q
      · intro u hu
        have hu1 : u ^ d = 1 := (Finset.mem_filter.mp hu).2
        set k := Nat.find (mem_powers_iff_mem_zpowers.mpr (hg u))
        have hk : g ^ k = u := Nat.find_spec (mem_powers_iff_mem_zpowers.mpr (hg u))
        have hklt : k < p - 1 := by
          by_contra hge
          push Not at hge
          have hmod : g ^ (k % (p - 1)) = u := by
            rw [← hord, pow_mod_orderOf, hk]
          have hle := Nat.find_min' (mem_powers_iff_mem_zpowers.mpr (hg u)) hmod
          have hlt := Nat.mod_lt k (by omega : 0 < p - 1)
          omega
        exact Finset.mem_range.mpr (Nat.div_lt_of_lt_mul (by nlinarith))
      · intro u₁ hu₁ u₂ hu₂ hEq
        have h1 : u₁ ^ d = 1 := (Finset.mem_filter.mp hu₁).2
        have h2 : u₂ ^ d = 1 := (Finset.mem_filter.mp hu₂).2
        set k₁ := Nat.find (mem_powers_iff_mem_zpowers.mpr (hg u₁))
        set k₂ := Nat.find (mem_powers_iff_mem_zpowers.mpr (hg u₂))
        have hk₁ : g ^ k₁ = u₁ := Nat.find_spec (mem_powers_iff_mem_zpowers.mpr (hg u₁))
        have hk₂ : g ^ k₂ = u₂ := Nat.find_spec (mem_powers_iff_mem_zpowers.mpr (hg u₂))
        have hdvd1 : q ∣ k₁ := by
          have hpow : g ^ (k₁ * d) = 1 := by rw [pow_mul, hk₁, h1]
          have hdvd_p : p - 1 ∣ k₁ * d := by
            rw [← hord, orderOf_dvd_iff_pow_eq_one]
            exact hpow
          rw [hq, mul_comm d q] at hdvd_p
          exact (Nat.mul_dvd_mul_iff_right (by omega : 0 < d)).mp hdvd_p
        have hdvd2 : q ∣ k₂ := by
          have hpow : g ^ (k₂ * d) = 1 := by rw [pow_mul, hk₂, h2]
          have hdvd_p : p - 1 ∣ k₂ * d := by
            rw [← hord, orderOf_dvd_iff_pow_eq_one]
            exact hpow
          rw [hq, mul_comm d q] at hdvd_p
          exact (Nat.mul_dvd_mul_iff_right (by omega : 0 < d)).mp hdvd_p
        have hk_eq : k₁ = k₂ := by
          calc k₁ = q * (k₁ / q) := (Nat.mul_div_cancel' hdvd1).symm
            _ = q * (k₂ / q) := by rw [hEq]
            _ = k₂ := Nat.mul_div_cancel' hdvd2
        rw [← hk₁, ← hk₂, hk_eq]
      · intro r hr
        have hrlt : r < d := Finset.mem_range.mp hr
        refine ⟨g ^ (r * q), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [← pow_mul, show r * q * d = r * (d * q) by ring, ← hq, ← hord, pow_mul',
            pow_orderOf_eq_one, one_pow]
        · set k := Nat.find (mem_powers_iff_mem_zpowers.mpr (hg (g ^ (r * q))))
          have hk : g ^ k = g ^ (r * q) :=
            Nat.find_spec (mem_powers_iff_mem_zpowers.mpr (hg (g ^ (r * q))))
          have hkle : k ≤ r * q :=
            Nat.find_min' (mem_powers_iff_mem_zpowers.mpr (hg (g ^ (r * q)))) rfl
          have hmod : k % (p - 1) = (r * q) % (p - 1) := by
            rw [pow_eq_pow_iff_modEq, hord] at hk
            exact hk
          have hrq_lt : r * q < p - 1 := by nlinarith
          have hk_eq : k = r * q := by
            rw [Nat.mod_eq_of_lt (lt_of_le_of_lt hkle hrq_lt), Nat.mod_eq_of_lt hrq_lt] at hmod
            exact hmod
          rw [hk_eq, Nat.mul_div_cancel r hqpos]
    rw [hbij, Finset.card_range]
  -- Every fiber of `u ↦ u ^ d` over its image has cardinality `d`, so `|image| = (p - 1) / d`.
  let img := (Finset.univ : Finset (ZMod p)ˣ).image (fun u ↦ u ^ d)
  have hfib : ∀ v ∈ img, (Finset.univ.filter fun u : (ZMod p)ˣ ↦ u ^ d = v).card = d := by
    intro v hv
    obtain ⟨u₀, _, rfl⟩ := Finset.mem_image.mp hv
    conv_rhs => rw [← hker_card]
    refine Finset.card_bij (fun u _ ↦ u * u₀⁻¹) ?_ ?_ ?_
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      rw [mul_pow, inv_pow, hu, mul_inv_cancel]
    · intro u₁ _ u₂ _ hEq
      exact mul_right_cancel hEq
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      refine ⟨w * u₀, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [mul_pow, hw, one_mul]
  have hsum := Finset.card_eq_sum_card_image (fun u : (ZMod p)ˣ ↦ u ^ d) Finset.univ
  rw [Finset.card_univ, hp_card, Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul] at hsum
  have himg_card : img.card = (p - 1) / d := by
    have : img.card * d = p - 1 := by linarith
    rw [← this, Nat.mul_div_cancel _ (by omega)]
  -- Biject `powerNonresidueFinset d p` with `(Finset.univ : Finset (ZMod p)ˣ) \ img`.
  have hbij_nr : (powerNonresidueFinset d p).card = (Finset.univ \ img).card := by
    refine Finset.card_bij (fun x hx ↦
      Units.mk0 (x : ZMod p) (by
        have hlt : 1 ≤ x ∧ x < p := (mem_powerNonresidueFinset_iff.mp hx).1
        intro h0
        have hdvd_x : p ∣ x := (ZMod.natCast_eq_zero_iff x p).mp h0
        have := Nat.le_of_dvd (by omega) hdvd_x
        omega)) ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_sdiff]
      refine ⟨Finset.mem_univ _, ?_⟩
      intro him
      obtain ⟨u, _, hu⟩ := Finset.mem_image.mp him
      have hnot : ¬ ∃ y : ZMod p, y ^ d = (x : ZMod p) := (mem_powerNonresidueFinset_iff.mp hx).2
      apply hnot
      refine ⟨(u : ZMod p), ?_⟩
      have hval := congrArg Units.val hu
      simpa using hval
    · intro x₁ hx₁ x₂ hx₂ hEq
      have hlt1 := (mem_powerNonresidueFinset_iff.mp hx₁).1
      have hlt2 := (mem_powerNonresidueFinset_iff.mp hx₂).1
      have hval := congrArg (fun u : (ZMod p)ˣ ↦ (u : ZMod p).val) hEq
      simpa [ZMod.val_natCast_of_lt hlt1.2, ZMod.val_natCast_of_lt hlt2.2] using hval
    · intro u hu
      have hnot_img : u ∉ img := (Finset.mem_sdiff.mp hu).2
      have hu_ne0 : (u : ZMod p) ≠ 0 := u.ne_zero
      have hval_pos : 1 ≤ (u : ZMod p).val := by
        by_contra h0
        have hv : (u : ZMod p).val = 0 := by omega
        exact hu_ne0 ((ZMod.val_eq_zero _).mp hv)
      refine ⟨(u : ZMod p).val, ?_, ?_⟩
      · rw [mem_powerNonresidueFinset_iff]
        refine ⟨⟨hval_pos, ZMod.val_lt _⟩, ?_⟩
        rintro ⟨y, hy⟩
        rw [ZMod.natCast_zmod_val] at hy
        have hy0 : y ≠ 0 := by
          intro h0
          rw [h0, zero_pow (by omega : d ≠ 0)] at hy
          exact hu_ne0 hy.symm
        apply hnot_img
        rw [Finset.mem_image]
        refine ⟨Units.mk0 y hy0, Finset.mem_univ _, ?_⟩
        ext
        simpa using hy
      · ext
        simp
  rw [hbij_nr, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hp_card, himg_card]
  obtain ⟨q, hq⟩ := hdvd
  rw [hq, Nat.mul_div_cancel_left q (by omega)]
  have hq_sub : d * q - q = (d - 1) * q := by
    rw [Nat.sub_mul, one_mul]
  exact hq_sub

/-- Single-step (`k = 0`) complex phase amplification on a doubled space `Fin (2 * M)`:
whenever `1 ≤ S.card < M` and `M ≤ 4 * S.card`, rotating `(s, false)` by `e^{i θ}` and `(s, true)`
by `e^{-i θ}` for `θ = arccos(1 - M / (2 * S.card))` followed by a SINGLE `diffusion (2 * M)`
samples uniformly from `S` with probability `1`. -/
noncomputable def singleStepDoubledState {M : ℕ} (S : Finset (Fin M)) : State (2 * M) Unit :=
  let θ := Real.arccos (1 - (M : ℝ) / (2 * (S.card : ℝ)))
  diffusion (2 * M) (exactGroverPhaseOp S θ (uniform (2 * M)))

/-- Exactness of `singleStepDoubledState` whenever `1 ≤ S.card < M` and `M ≤ 4 * S.card`. -/
theorem singleStepDoubledState_uniform {M : ℕ} (S : Finset (Fin M))
    (ht1 : 1 ≤ S.card) (htM : S.card < M) (h4 : M ≤ 4 * S.card) :
    (∀ ω : Fin M,
      measureProb (singleStepDoubledState S)
        (Finset.univ.filter fun p : Fin (2 * M) × Bool × Unit ↦
          ((finDoubleEquiv M).symm p.1).1 = ω) =
        if ω ∈ S then (S.card : ℝ)⁻¹ else 0) ∧
    measureProb (singleStepDoubledState S)
      (Finset.univ.filter fun p : Fin (2 * M) × Bool × Unit ↦
        ((finDoubleEquiv M).symm p.1).1 ∈ S) = 1 := by
  set t := S.card
  set θ := Real.arccos (1 - (M : ℝ) / (2 * (t : ℝ)))
  set a := (Real.sqrt (2 * M))⁻¹
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have htpos : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  have hcos : Real.cos θ = 1 - (M : ℝ) / (2 * (t : ℝ)) := by
    refine Real.cos_arccos ?_ ?_
    · have hle : (M : ℝ) ≤ 4 * (t : ℝ) := by exact_mod_cast h4
      have hdiv : (M : ℝ) / (2 * (t : ℝ)) ≤ 2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
      linarith
    · have : (0 : ℝ) ≤ (M : ℝ) / (2 * (t : ℝ)) := by positivity
      linarith
  have hmean : 2 * (t : ℝ) * a * Real.cos θ = (2 * (t : ℝ) - (M : ℝ)) * a := by
    rw [hcos]
    field_simp [htpos.ne']
  have hunit : 2 * (t : ℝ) * a ^ 2 + 2 * ((M : ℝ) - t) * a ^ 2 = 1 := by
    simp only [a, inv_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * M)]
    field_simp [hMpos.ne']
    ring
  have hψ₀ : ∀ p : Fin (2 * M) × Bool × Unit,
      (uniform (2 * M)).ofLp p = if groverControl p then
        ((if ((finDoubleEquiv M).symm p.1).1 ∈ S then a else a : ℝ) : ℂ) else 0 := by
    intro p
    simp [uniform, a]
  obtain ⟨hzero, hmarked⟩ := diffusion_exactPhase_uniform S ht1 htM a a θ hmean hunit _ hψ₀
  exact measureProb_of_double_support S ht1 (singleStepDoubledState S) hzero hmarked

/-- Section 6 (`main.tex:429`): for any `d ≥ 2` and prime `p` with `d ∣ p - 1`, the `d`-th power
nonresidues in `{1, …, p - 1}` satisfy `qnrSpaceSize p ≤ 4 * (powerNonresidueFinset d p).card`,
so a single complex-rotation Grover step (`k = 0`) on the doubled space `Fin (2 * qnrSpaceSize p)`
samples a `d`-th power nonresidue modulo `p` uniformly with probability `1`. -/
theorem powerNonresidue_single_step_uniform {d p : ℕ} [hp : Fact p.Prime]
    (hd : 2 ≤ d) (hdvd : d ∣ p - 1) :
    (powerNonresidueSearchSet d p).card = (d - 1) * ((p - 1) / d) ∧
    (∀ ω : Fin (qnrSpaceSize p),
      measureProb (singleStepDoubledState (powerNonresidueSearchSet d p))
        (Finset.univ.filter fun q : Fin (2 * qnrSpaceSize p) × Bool × Unit ↦
          ((finDoubleEquiv (qnrSpaceSize p)).symm q.1).1 = ω) =
        if ω ∈ powerNonresidueSearchSet d p then
          ((powerNonresidueSearchSet d p).card : ℝ)⁻¹
        else 0) ∧
    measureProb (singleStepDoubledState (powerNonresidueSearchSet d p))
      (Finset.univ.filter fun q : Fin (2 * qnrSpaceSize p) × Bool × Unit ↦
        ((finDoubleEquiv (qnrSpaceSize p)).symm q.1).1 ∈ powerNonresidueSearchSet d p) = 1 := by
  let S := powerNonresidueSearchSet d p
  have hp3 : 3 ≤ p := by
    have h2 := hp.out.two_le
    obtain ⟨q, hq⟩ := hdvd
    have hne2 : p ≠ 2 := by
      intro h; rw [h] at hq
      have : d * q = 1 := hq.symm
      have := Nat.eq_one_of_mul_eq_one_right this
      omega
    omega
  have hp_odd : p % 2 = 1 := by have := hp.out.eq_two_or_odd; omega
  have hS_card : S.card = (d - 1) * ((p - 1) / d) := by
    rw [← card_powerNonresidueFinset hd hdvd]
    refine Finset.card_bij (fun x _ ↦ x.val) ?_ ?_ ?_
    · intro x hx; exact (Finset.mem_filter.mp hx).2
    · intro x₁ _ x₂ _ h; exact Fin.ext h
    · intro k hk
      have hklt : k < qnrSpaceSize p :=
        lt_trans (mem_powerNonresidueFinset_iff.mp hk).1.2 (prime_lt_spaceSize p)
      exact ⟨⟨k, hklt⟩, by simp [S, powerNonresidueSearchSet, hk], rfl⟩
  have hN_le : qnrSpaceSize p ≤ 2 * (p - 1) := by
    have h2 : 2 ≤ qnrBitWidth p := by
      by_contra hlt
      have : p < 2 ^ qnrBitWidth p := (qnrBitWidth_spec p).1
      have : 2 ^ qnrBitWidth p ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hprev : 2 ^ (qnrBitWidth p - 1) ≤ p := by
      by_contra hlt
      push Not at hlt
      have := (qnrBitWidth_spec p).2 (qnrBitWidth p - 1) hlt
      omega
    have heven : 2 ∣ 2 ^ (qnrBitWidth p - 1) := by
      rw [show qnrBitWidth p - 1 = (qnrBitWidth p - 2) + 1 by omega, pow_succ]
      exact dvd_mul_left 2 _
    have hne : 2 ^ (qnrBitWidth p - 1) ≠ p := by
      intro h; rw [h] at heven; omega
    have hpow : qnrSpaceSize p = 2 * 2 ^ (qnrBitWidth p - 1) := by
      rw [qnrSpaceSize_eq_two_pow]
      conv_lhs => rw [show qnrBitWidth p = (qnrBitWidth p - 1) + 1 by omega]
      rw [pow_succ, mul_comm]
    omega
  have ht1 : 1 ≤ S.card := by
    rw [hS_card]
    obtain ⟨q, hq⟩ := hdvd
    have hq1 : 1 ≤ q := by
      by_contra h0
      have hq0 : q = 0 := by omega
      rw [hq0, mul_zero] at hq
      omega
    rw [hq, Nat.mul_div_cancel_left q (by omega)]
    exact Nat.mul_pos (by omega) hq1
  have htM : S.card < qnrSpaceSize p := by
    rw [hS_card]
    have hle : (d - 1) * ((p - 1) / d) ≤ p - 1 := by
      obtain ⟨q, hq⟩ := hdvd
      rw [hq, Nat.mul_div_cancel_left q (by omega)]
      exact Nat.mul_le_mul_right q (by omega)
    have := prime_lt_spaceSize p
    omega
  have h4 : qnrSpaceSize p ≤ 4 * S.card := by
    rw [hS_card]
    obtain ⟨q, hq⟩ := hdvd
    rw [hq, Nat.mul_div_cancel_left q (by omega)]
    have h1 : 2 * (d * q) ≤ 4 * ((d - 1) * q) := by
      have : 2 * d ≤ 4 * (d - 1) := by omega
      calc 2 * (d * q) = (2 * d) * q := by ring
        _ ≤ (4 * (d - 1)) * q := Nat.mul_le_mul_right q this
        _ = 4 * ((d - 1) * q) := by ring
    omega
  exact ⟨hS_card, singleStepDoubledState_uniform S ht1 htM h4⟩

/-- Non-vacuity witness for exact deterministic Grover search (`M = 5`, marked item `2`). -/
theorem witness_exact_grover_M5 :
    measureProb (exactGroverFinalState ({⟨2, by omega⟩} : Finset (Fin 5)))
      (Finset.univ.filter fun p : Fin (2 * 5) × Bool × Unit ↦
        ((finDoubleEquiv 5).symm p.1).1 = ⟨2, by omega⟩) = 1 :=
  (exact_grover_single_marked (M := 5) (by omega) ⟨2, by omega⟩).1

/-- Non-vacuity witness for cubic nonresidues modulo `p = 7` (`d = 3`, `4` cubic nonresidues
sampled uniformly in a single complex-rotation Grover step). -/
theorem witness_cubic_nonresidues_p7 :
    (powerNonresidueSearchSet 3 7).card = 4 ∧
      measureProb (singleStepDoubledState (powerNonresidueSearchSet 3 7))
        (Finset.univ.filter fun q : Fin (2 * qnrSpaceSize 7) × Bool × Unit ↦
          ((finDoubleEquiv (qnrSpaceSize 7)).symm q.1).1 ∈ powerNonresidueSearchSet 3 7) = 1 := by
  have h := @powerNonresidue_single_step_uniform 3 7 ⟨by decide⟩ (by norm_num) (by decide)
  exact ⟨by simpa using h.1, h.2.2⟩

end Papers.arxiv_2106_03991

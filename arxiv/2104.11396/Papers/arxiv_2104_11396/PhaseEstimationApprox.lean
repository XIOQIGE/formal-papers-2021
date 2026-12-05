module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Linjian Ma, Chao Yang, "Low Rank
   Approximation in Simulations of Quantum Algorithms", arXiv:2104.11396 (v1),
   https://arxiv.org/abs/2104.11396. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_11396.PhaseEstimation

import PaperLib.LinearAlgebra.QuantumInformation.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Low-Rank Intermediate-State Approximation for Quantum Phase Estimation

Formalizes Appendix A (`appendix.tex`, Theorem A.1 `\label{thm: phase}`)
and Section 5.2 (`qft.tex` L130–134) of `arXiv:2104.11396v1` inside
`namespace Papers.arxiv_2104_11396` under standard Lean axioms.

## Main declarations
- `qpeTruncationRadius`, `qpeWindowOffsets`, `qpeUnnormApproxOutput`, `qpeApproxOutput`:
  central-window truncation of width $2 k(\varepsilon) = \mathcal{O}(1/\varepsilon)$.
- `exists_lowRank_qpe_intermediate_approx`: Theorem A.1 for $\mathrm{QFT}^{-1}$ (`invQftGateList`),
  bounding every intermediate state's `cpRank ≤ 2 * k(ε)` with `stateFidelity > 1 - ε`.
- `exists_lowRank_qpe_forwardQft_intermediate_approx`: Theorem A.1 companion for `qft.tex`
  eq. (5.5)'s forward-QFT convention (reversed `qftGateList`).
- `qpePreQft_multiEigen_cpRank_le`, `qpeInvQft_multiEigen_approx`: $l$-eigenvector second-register
  bounds (`qft.tex` L133–134).
- `qpe_eq55_invQft_ne_qpeOutputState`: explicit $n = 2, \theta = 1/4$ witness separating
  `(qftLinearIsometry 2).symm` from `qpeOutputState`.

## Source correspondence
- `qft.tex`: `\label{eq:phaseout}`, L126–134.
- `appendix.tex`: `\label{appendix:phase}`, `\label{eq:phaseout-rewrite}`.

## Formalization Notes
- `qft.tex` eq. (5.5) and `appendix.tex` eq. (A.3) print forward $F^{(2^n)}$ rather than
  $(F^{(2^n)})^{-1} = F^{(2^n)\mathrm{H}}$ on `qpeInputState n θ`
  (`qpe_eq55_invQft_ne_qpeOutputState`); both `invQftGateList` (with conjugated/negated phase) and
  forward `qftGateList` are proved.
-/

public section

namespace Papers.arxiv_2104_11396

open QuantumInformation
open scoped InnerProductSpace Matrix

/-! ### 1. Central-window truncation, modular injectivity, and normalized output approximation -/

private lemma modBitVec_eq (n : ℕ) (z : ℤ) :
    modBitVec n z = (bitVecEquivFin n).symm (modFinTwoPow n z) := modBitVec_def n z

private lemma qpeShiftedAmplitude_eq (n : ℕ) (θ : ℝ) (a t : ℤ) :
    qpeShiftedAmplitude n θ a t = (qpeOutputState n θ).ofLp (modBitVec n (a - t)) :=
  qpeShiftedAmplitude_def n θ a t

/-- Truncation half-width $k(\varepsilon) = \lceil 1/(2\varepsilon) + 1/2 \rceil + 1$. -/
noncomputable def qpeTruncationRadius (ε : ℝ) : ℕ := Nat.ceil (1 / (2 * ε) + 1 / 2) + 1
theorem qpeTruncationRadius_def (ε : ℝ) :
    qpeTruncationRadius ε = Nat.ceil (1 / (2 * ε) + 1 / 2) + 1 := by rw [qpeTruncationRadius]
theorem one_le_qpeTruncationRadius (ε : ℝ) : 1 ≤ qpeTruncationRadius ε := by
  rw [qpeTruncationRadius_def]; exact Nat.le_add_left 1 _

/-- Strict Cleve et al. threshold $1 / (2 k(\varepsilon) - 1) < \varepsilon$ ($\varepsilon > 0$). -/
theorem one_div_two_mul_qpeTruncationRadius_sub_one_lt {ε : ℝ} (hε : 0 < ε) :
    1 / (2 * (qpeTruncationRadius ε : ℝ) - 1) < ε := by
  rw [qpeTruncationRadius_def]
  have hceil : 1 / (2 * ε) + 1 / 2 ≤ (Nat.ceil (1 / (2 * ε) + 1 / 2) : ℝ) := Nat.le_ceil _
  have h2 : 2 * (1 / (2 * ε)) = 1 / ε := by field_simp [hε.ne']
  have h1 : 1 / ε < 2 * ((Nat.ceil (1 / (2 * ε) + 1 / 2) + 1 : ℕ) : ℝ) - 1 := by
    push_cast; linarith
  have hden : (0 : ℝ) < 2 * ((Nat.ceil (1 / (2 * ε) + 1 / 2) + 1 : ℕ) : ℝ) - 1 :=
    lt_trans (by positivity) h1
  exact (div_lt_iff₀ hden).mpr (by linarith [(div_lt_iff₀ hε).mp h1])

/-- Upper bound $2 k(\varepsilon) \le 1/\varepsilon + 5$ for $\varepsilon > 0$. -/
theorem two_mul_qpeTruncationRadius_le {ε : ℝ} (hε : 0 < ε) :
    (2 * qpeTruncationRadius ε : ℝ) ≤ 1 / ε + 5 := by
  rw [qpeTruncationRadius_def]
  have hceil := Nat.ceil_lt_add_one (by positivity : 0 ≤ 1 / (2 * ε) + 1 / 2)
  have h2 : 2 * (1 / (2 * ε)) = 1 / ε := by field_simp [hε.ne']
  push_cast; linarith

/-- Symmetric modular offset window $\{t \in [-2^{n-1}, 2^{n-1}) : |t| < k\}$. -/
def qpeWindowOffsets (n k : ℕ) : Finset ℤ :=
  (Finset.Ico (-(2 ^ (n - 1) : ℤ)) (2 ^ (n - 1))).filter (fun t ↦ t.natAbs < k)
theorem qpeWindowOffsets_def (n k : ℕ) :
    qpeWindowOffsets n k =
      (Finset.Ico (-(2 ^ (n - 1) : ℤ)) (2 ^ (n - 1))).filter (fun t ↦ t.natAbs < k) := by
  rw [qpeWindowOffsets]

/-- Cardinality bound `(qpeWindowOffsets n k).card ≤ 2 * k`. -/
theorem card_qpeWindowOffsets_le (n k : ℕ) : (qpeWindowOffsets n k).card ≤ 2 * k := by
  have hsub : qpeWindowOffsets n k ⊆ Finset.Ico (-(k : ℤ)) (k : ℤ) := fun t ht ↦ by
    rw [qpeWindowOffsets_def, Finset.mem_filter] at ht; rw [Finset.mem_Ico]; omega
  exact (Finset.card_le_card hsub).trans_eq (by rw [Int.card_Ico]; omega)

/-- For $n \ge 1$ and $a \in \mathbb{Z}$, $t \mapsto \mathrm{modBitVec}\,n\,(a - t)$ is injective on
$[-2^{n-1}, 2^{n-1})$. -/
theorem modBitVec_sub_injOn {n : ℕ} (hn : 1 ≤ n) (a : ℤ) :
    Set.InjOn (fun t ↦ modBitVec n (a - t))
      (Finset.Ico (-(2 ^ (n - 1) : ℤ)) (2 ^ (n - 1)) : Set ℤ) := by
  intro t₁ ht₁ t₂ ht₂ heq
  simp only [Finset.mem_coe, Finset.mem_Ico] at ht₁ ht₂
  have hbv : modFinTwoPow n (a - t₁) = modFinTwoPow n (a - t₂) :=
    (bitVecEquivFin n).symm.injective (by simpa only [modBitVec_eq] using heq)
  have hmod : (a - t₁) % (2 ^ n : ℤ) = (a - t₂) % (2 ^ n : ℤ) := by
    rw [← modFinTwoPow_coe_int, ← modFinTwoPow_coe_int, hbv]
  have hdvd : (2 ^ n : ℤ) ∣ (t₂ - t₁) := by
    simpa [sub_sub_sub_cancel_left] using Int.ModEq.dvd hmod.symm
  have htwo : (2 ^ n : ℤ) = 2 * (2 ^ (n - 1) : ℤ) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
  rcases hdvd with ⟨q, hq⟩
  have hq0 : q = 0 := by
    by_contra hq0
    have hge : (2 ^ n : ℤ) ≤ |(2 ^ n : ℤ) * q| := by
      rw [abs_mul, abs_of_pos (by positivity)]
      exact le_mul_of_one_le_right (by positivity) (Int.one_le_abs hq0)
    rw [← hq] at hge; rcases abs_cases (t₂ - t₁) with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  rw [hq0, mul_zero] at hq; omega

/-- Unnormalized central-window approximation of `qpeOutputState n θ` with half-width $k$. -/
noncomputable def qpeUnnormApproxOutput (n : ℕ) (θ : ℝ) (k : ℕ) : QubitSpace n :=
  ∑ t ∈ qpeWindowOffsets n k,
    qpeShiftedAmplitude n θ (nearestPhaseInt n θ) t •
      ket (modBitVec n (nearestPhaseInt n θ - t))
theorem qpeUnnormApproxOutput_def (n : ℕ) (θ : ℝ) (k : ℕ) :
    qpeUnnormApproxOutput n θ k = ∑ t ∈ qpeWindowOffsets n k,
      qpeShiftedAmplitude n θ (nearestPhaseInt n θ) t •
        ket (modBitVec n (nearestPhaseInt n θ - t)) := by
  rw [qpeUnnormApproxOutput]

private lemma inner_sum_smul_ket_left {n : ℕ} {ι : Type*} (s : Finset ι)
    (c : ι → ℂ) (x : ι → Fin n → Bool) (ψ : QubitSpace n) :
    ⟪∑ t ∈ s, c t • ket (x t), ψ⟫_ℂ = ∑ t ∈ s, starRingEnd ℂ (c t) * ψ.ofLp (x t) := by
  simp [sum_inner, inner_smul_left, inner_ket_left]

private lemma norm_sq_sum_smul_ket {n : ℕ} {ι : Type*} (s : Finset ι)
    (c : ι → ℂ) (x : ι → Fin n → Bool) (hinj : Set.InjOn x s) :
    ‖∑ t ∈ s, c t • ket (x t)‖ ^ 2 = ∑ t ∈ s, ‖c t‖ ^ 2 := by
  classical
  let φ : QubitSpace n := ∑ t ∈ s, c t • ket (x t)
  have hcoord : ∀ t ∈ s, φ.ofLp (x t) = c t := fun t ht ↦ by
    have hof : φ.ofLp (x t) = ∑ u ∈ s, c u * (if x t = x u then 1 else 0) := by
      simp [φ, ket_apply]
    rw [hof]
    refine (Finset.sum_eq_single_of_mem t ht fun u hu hne ↦ ?_).trans (by simp)
    have hne' : x t ≠ x u := fun h ↦ hne (hinj ht hu h).symm
    simp [hne']
  have hinn : ⟪φ, φ⟫_ℂ = ∑ t ∈ s, ((‖c t‖ : ℂ) ^ 2) := by
    rw [inner_sum_smul_ket_left]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [hcoord t ht, Complex.conj_mul']
  change ‖φ‖ ^ 2 = _
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), hinn, RCLike.re_eq_complex_re,
    Complex.re_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [← Complex.ofReal_pow, Complex.ofReal_re]

/-- Exact squared norm of `qpeUnnormApproxOutput n θ k`. -/
theorem norm_qpeUnnormApproxOutput_sq_eq {n : ℕ} (hn : 1 ≤ n) (θ : ℝ) (k : ℕ) :
    ‖qpeUnnormApproxOutput n θ k‖ ^ 2 =
      ∑ t ∈ qpeWindowOffsets n k, ‖qpeShiftedAmplitude n θ (nearestPhaseInt n θ) t‖ ^ 2 := by
  rw [qpeUnnormApproxOutput_def]
  refine norm_sq_sum_smul_ket (qpeWindowOffsets n k) _ _ fun t₁ ht₁ t₂ ht₂ heq ↦ ?_
  rw [qpeWindowOffsets_def, Finset.mem_coe, Finset.mem_filter] at ht₁ ht₂
  exact modBitVec_sub_injOn hn (nearestPhaseInt n θ) ht₁.1 ht₂.1 heq

private lemma norm_qpeUnnormApproxOutput_sq_add_tail {n : ℕ} (hn : 1 ≤ n) (θ : ℝ) (k : ℕ) :
    ‖qpeUnnormApproxOutput n θ k‖ ^ 2 +
      ∑ t ∈ (Finset.Ico (-(2 ^ (n - 1) : ℤ)) (2 ^ (n - 1))).filter (fun t ↦ k ≤ t.natAbs),
        ‖qpeShiftedAmplitude n θ (nearestPhaseInt n θ) t‖ ^ 2 = 1 := by
  rw [norm_qpeUnnormApproxOutput_sq_eq hn θ k, qpeWindowOffsets_def]
  have hnot :
      (Finset.Ico (-(2 ^ (n - 1) : ℤ)) (2 ^ (n - 1))).filter (fun t ↦ ¬ t.natAbs < k) =
        (Finset.Ico (-(2 ^ (n - 1) : ℤ)) (2 ^ (n - 1))).filter (fun t ↦ k ≤ t.natAbs) := by
    ext t; simp
  rw [← hnot, Finset.sum_filter_add_sum_filter_not]
  exact sum_norm_qpeShiftedAmplitude_Ico_eq_one hn θ (nearestPhaseInt n θ)

/-- Strict lower bound `1 - 1 / (2k - 1) < ‖qpeUnnormApproxOutput n θ k‖ ^ 2` ($n, k \ge 1$). -/
theorem norm_qpeUnnormApproxOutput_sq_gt {n : ℕ} (hn : 1 ≤ n) {k : ℕ} (hk : 1 ≤ k) (θ : ℝ) :
    1 - 1 / (2 * (k : ℝ) - 1) < ‖qpeUnnormApproxOutput n θ k‖ ^ 2 := by
  have hadd := norm_qpeUnnormApproxOutput_sq_add_tail hn θ k
  have htail := sum_qpeShiftedAmplitude_tail_lt hn hk θ
  dsimp only at htail; linarith

/-- Upper bound `‖qpeUnnormApproxOutput n θ k‖ ≤ 1` ($n \ge 1$). -/
theorem norm_qpeUnnormApproxOutput_le_one {n : ℕ} (hn : 1 ≤ n) (θ : ℝ) (k : ℕ) :
    ‖qpeUnnormApproxOutput n θ k‖ ≤ 1 := by
  have hadd := norm_qpeUnnormApproxOutput_sq_add_tail hn θ k
  have htail_nn : 0 ≤ ∑ t ∈ (Finset.Ico (-(2 ^ (n - 1) : ℤ)) (2 ^ (n - 1))).filter
      (fun t ↦ k ≤ t.natAbs), ‖qpeShiftedAmplitude n θ (nearestPhaseInt n θ) t‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  exact (abs_le_of_sq_le_sq' (by linarith : ‖qpeUnnormApproxOutput n θ k‖ ^ 2 ≤ 1 ^ 2)
    (by norm_num)).2

/-- Strict norm positivity `0 < ‖qpeUnnormApproxOutput n θ k‖` ($n, k \ge 1$). -/
theorem norm_qpeUnnormApproxOutput_pos {n : ℕ} (hn : 1 ≤ n) {k : ℕ} (hk : 1 ≤ k) (θ : ℝ) :
    0 < ‖qpeUnnormApproxOutput n θ k‖ := by
  have hgt := norm_qpeUnnormApproxOutput_sq_gt hn hk θ
  have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hle1 : 1 / (2 * (k : ℝ) - 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
  have hsq_pos : 0 < ‖qpeUnnormApproxOutput n θ k‖ ^ 2 := by linarith
  by_contra h
  have h0 : ‖qpeUnnormApproxOutput n θ k‖ = 0 := le_antisymm (not_lt.mp h) (norm_nonneg _)
  rw [h0] at hsq_pos; norm_num at hsq_pos

/-- CP rank bound `cpRank (qpeUnnormApproxOutput n θ k) ≤ 2 * k` ($n \ge 1$). -/
theorem cpRank_qpeUnnormApproxOutput_le {n : ℕ} (hn : 1 ≤ n) (θ : ℝ) (k : ℕ) :
    cpRank (qpeUnnormApproxOutput n θ k) ≤ 2 * k := by
  have _ : NeZero n := ⟨by omega⟩; rw [qpeUnnormApproxOutput_def]
  exact (cpRank_sum_smul_ket_le _ _ _).trans (card_qpeWindowOffsets_le n k)

/-- Normalized central-window approximation of `qpeOutputState n θ` with radius
`qpeTruncationRadius ε`, guarded by `ket (fun _ ↦ false)` if the unnormalized norm vanishes. -/
noncomputable def qpeApproxOutput (n : ℕ) (θ ε : ℝ) : QubitSpace n :=
  let u := qpeUnnormApproxOutput n θ (qpeTruncationRadius ε)
  if ‖u‖ = 0 then ket (fun _ ↦ false) else ((‖u‖⁻¹ : ℝ) : ℂ) • u
theorem qpeApproxOutput_def (n : ℕ) (θ ε : ℝ) :
    qpeApproxOutput n θ ε =
      let u := qpeUnnormApproxOutput n θ (qpeTruncationRadius ε)
      if ‖u‖ = 0 then ket (fun _ ↦ false) else ((‖u‖⁻¹ : ℝ) : ℂ) • u := by
  rw [qpeApproxOutput]

/-- `qpeApproxOutput n θ ε` is normalized. -/
theorem isNormalizedState_qpeApproxOutput (n : ℕ) (θ ε : ℝ) :
    IsNormalizedState (qpeApproxOutput n θ ε) := by
  rw [qpeApproxOutput_def]; dsimp only; split_ifs with h0
  · rw [isNormalizedState_iff, ket_def, PiLp.norm_single, norm_one]
  · rw [isNormalizedState_iff, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ h0]

/-- CP rank bound `cpRank (qpeApproxOutput n θ ε) ≤ 2 * qpeTruncationRadius ε` ($n \ge 1$). -/
theorem cpRank_qpeApproxOutput_le {n : ℕ} (hn : 1 ≤ n) (θ ε : ℝ) :
    cpRank (qpeApproxOutput n θ ε) ≤ 2 * qpeTruncationRadius ε := by
  have _ : NeZero n := ⟨by omega⟩
  have hpos := norm_qpeUnnormApproxOutput_pos hn (one_le_qpeTruncationRadius ε) θ
  rw [qpeApproxOutput_def]; dsimp only; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hpos.ne')]
  exact (cpRank_smul_le _ _).trans (cpRank_qpeUnnormApproxOutput_le hn θ _)

/-- Exact inner product `⟪qpeApproxOutput n θ ε, qpeOutputState n θ⟫_ℂ = ‖u‖`. -/
theorem inner_qpeApproxOutput_qpeOutputState {n : ℕ} (hn : 1 ≤ n) (θ ε : ℝ) :
    ⟪qpeApproxOutput n θ ε, qpeOutputState n θ⟫_ℂ =
      (‖qpeUnnormApproxOutput n θ (qpeTruncationRadius ε)‖ : ℂ) := by
  let u := qpeUnnormApproxOutput n θ (qpeTruncationRadius ε)
  have hpos : 0 < ‖u‖ := norm_qpeUnnormApproxOutput_pos hn (one_le_qpeTruncationRadius ε) θ
  have hu_inner : ⟪u, qpeOutputState n θ⟫_ℂ = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
    dsimp [u]; conv_lhs => rw [qpeUnnormApproxOutput_def, inner_sum_smul_ket_left]
    simp_rw [← qpeShiftedAmplitude_eq, Complex.conj_mul', ← Complex.ofReal_pow]
    rw [← Complex.ofReal_sum, ← norm_qpeUnnormApproxOutput_sq_eq hn θ _]
  rw [qpeApproxOutput_def]; dsimp only
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hpos.ne'), inner_smul_left, hu_inner,
    Complex.conj_ofReal]
  have hne : (‖u‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
  dsimp [u]; push_cast; field_simp [hne]

/-- Output fidelity guarantee `1 - ε < stateFidelity (qpeApproxOutput n θ ε) (qpeOutputState n θ)`
($n \ge 1$, $\varepsilon > 0$). -/
theorem stateFidelity_qpeApproxOutput_gt {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) (θ : ℝ) :
    1 - ε < stateFidelity (qpeApproxOutput n θ ε) (qpeOutputState n θ) := by
  rw [stateFidelity_def, inner_qpeApproxOutput_qpeOutputState hn θ ε, Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg _)]
  linarith [norm_qpeUnnormApproxOutput_sq_gt hn (one_le_qpeTruncationRadius ε) θ,
    one_div_two_mul_qpeTruncationRadius_sub_one_lt hε]

/-! ### 2. Conjugation bridge and Theorem A.1 (`exists_lowRank_qpe_intermediate_approx`) -/

private noncomputable def conjState {n : ℕ} (ψ : QubitSpace n) : QubitSpace n :=
  WithLp.toLp 2 fun x ↦ starRingEnd ℂ (ψ.ofLp x)

private lemma norm_conjState {n : ℕ} (ψ : QubitSpace n) : ‖conjState ψ‖ = ‖ψ‖ := by
  have hsq : ‖conjState ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_congr rfl fun x _ ↦ by simp [conjState]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma inner_conjState {n : ℕ} (ψ₁ ψ₂ : QubitSpace n) :
    ⟪conjState ψ₁, conjState ψ₂⟫_ℂ = starRingEnd ℂ ⟪ψ₁, ψ₂⟫_ℂ := by
  simp [conjState, PiLp.inner_apply, RCLike.inner_apply]

private lemma stateFidelity_conjState {n : ℕ} (ψ₁ ψ₂ : QubitSpace n) :
    stateFidelity (conjState ψ₁) (conjState ψ₂) = stateFidelity ψ₁ ψ₂ := by
  rw [stateFidelity_def, stateFidelity_def, inner_conjState, RCLike.norm_conj]

private lemma conjState_smul {n : ℕ} (c : ℂ) (ψ : QubitSpace n) :
    conjState (c • ψ) = starRingEnd ℂ c • conjState ψ := by ext x; simp [conjState]

private lemma conjState_sum {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → QubitSpace n) :
    conjState (∑ r ∈ s, f r) = ∑ r ∈ s, conjState (f r) := by ext x; simp [conjState]

private lemma conjState_ket {n : ℕ} (x : Fin n → Bool) :
    conjState (ket x) = ket x := by ext y; simp [conjState, ket_apply]

private lemma invQft_qpeInputState_eq_conjState (n : ℕ) (θ : ℝ) :
    (qftLinearIsometry n).symm (qpeInputState n θ) = conjState (qpeOutputState n (-θ)) := by
  ext x
  have hlhs : ((qftLinearIsometry n).symm (qpeInputState n θ)).ofLp x =
      (1 / (2 ^ n : ℂ)) * ∑ k : Fin (2 ^ n), Complex.exp ((2 * (Real.pi : ℂ) * Complex.I *
        (k.1 : ℂ) / (2 ^ n : ℂ)) * (((bitVecEquivFin n x).1 : ℂ) + (2 ^ n : ℂ) * (θ : ℂ))) :=
    by rw [invQft_qpeInputState_eq_sum_ket]; simp [ket_apply]
  rw [hlhs]; change _ = starRingEnd ℂ ((qpeOutputState n (-θ)).ofLp x)
  rw [qpeOutputState_apply, map_mul, map_div₀, map_one, map_pow, map_ofNat, map_sum]
  refine congr_arg _ (Finset.sum_congr rfl fun k _ ↦ ?_)
  rw [← Complex.exp_conj]; congr 1
  simp only [map_neg, map_mul, map_div₀, map_sub, map_pow, map_ofNat, map_natCast,
    Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]; ring

private lemma invQft_qpeInputState_step_eq (n : ℕ) (θ : ℝ) (k : ℕ)
    (hk : k ≤ (invQftGateList n).length) :
    circuitEvolution (invQftGateList n).length (fun r ↦ ⇑(invQftGateList n)[r])
        (qpeInputState n θ) k hk =
      circuitUnitaryPrefix (qftGateList n) ((qftGateList n).length - k)
        (conjState (qpeOutputState n (-θ))) := by
  have hconj : qpeInputState n θ = qftLinearIsometry n (conjState (qpeOutputState n (-θ))) :=
    (LinearIsometryEquiv.symm_apply_eq _).mp (invQft_qpeInputState_eq_conjState n θ)
  conv_lhs => rw [hconj, invQftCircuit_eq_qftCircuit_rev]
  rw [circuitEvolution_eq_unitaryPrefix]

/-- Low-rank intermediate approximation at layer $k$ of `invQftGateList n`. -/
noncomputable def qpeApproxInvQftStep (n : ℕ) (θ ε : ℝ) (k : ℕ) : QubitSpace n :=
  circuitEvolution (qftGateList n).length (fun m ↦ ⇑(qftGateList n)[m])
    (conjState (qpeApproxOutput n (-θ) ε)) ((qftGateList n).length - k) (Nat.sub_le _ _)

/-- `qpeApproxInvQftStep n θ ε k` is normalized. -/
theorem isNormalizedState_qpeApproxInvQftStep (n : ℕ) (θ ε : ℝ) (k : ℕ) :
    IsNormalizedState (qpeApproxInvQftStep n θ ε k) := by
  rw [qpeApproxInvQftStep, circuitEvolution_eq_unitaryPrefix,
    LinearIsometryEquiv.isNormalizedState_iff, isNormalizedState_iff, norm_conjState,
    ← isNormalizedState_iff]
  exact isNormalizedState_qpeApproxOutput n (-θ) ε

/-- CP rank bound `cpRank (qpeApproxInvQftStep n θ ε k) ≤ 2 * qpeTruncationRadius ε` ($n \ge 1$). -/
theorem cpRank_qpeApproxInvQftStep_le {n : ℕ} (hn : 1 ≤ n) (θ ε : ℝ) (k : ℕ) :
    cpRank (qpeApproxInvQftStep n θ ε k) ≤ 2 * qpeTruncationRadius ε := by
  have _ : NeZero n := ⟨by omega⟩
  have hpos := norm_qpeUnnormApproxOutput_pos hn (one_le_qpeTruncationRadius ε) (-θ)
  have hexp : conjState (qpeApproxOutput n (-θ) ε) =
      ∑ t ∈ qpeWindowOffsets n (qpeTruncationRadius ε),
        (((‖qpeUnnormApproxOutput n (-θ) (qpeTruncationRadius ε)‖⁻¹ : ℝ) : ℂ) *
          starRingEnd ℂ (qpeShiftedAmplitude n (-θ) (nearestPhaseInt n (-θ)) t)) •
            ket (modBitVec n (nearestPhaseInt n (-θ) - t)) := by
    rw [qpeApproxOutput_def]; dsimp only
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hpos.ne'), qpeUnnormApproxOutput_def,
      conjState_smul, conjState_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun t _ ↦ by
      rw [conjState_smul, conjState_ket, Complex.conj_ofReal, smul_smul]
  rw [qpeApproxInvQftStep, hexp]
  exact (cpRank_qftCircuit_sum_ket_le _ _ _ _ _).trans (card_qpeWindowOffsets_le n _)

/-- Fidelity guarantee `1 - ε < stateFidelity (qpeApproxInvQftStep n θ ε k) (exact k)`. -/
theorem stateFidelity_qpeApproxInvQftStep_gt {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε)
    (θ : ℝ) (k : ℕ) (hk : k ≤ (invQftGateList n).length) :
    1 - ε < stateFidelity (qpeApproxInvQftStep n θ ε k)
      (circuitEvolution (invQftGateList n).length (fun m ↦ ⇑(invQftGateList n)[m])
        (qpeInputState n θ) k hk) := by
  rw [invQft_qpeInputState_step_eq n θ k hk, qpeApproxInvQftStep,
    circuitEvolution_eq_unitaryPrefix, stateFidelity_map_unitary, stateFidelity_conjState]
  exact stateFidelity_qpeApproxOutput_gt hn hε (-θ)

/-- **Theorem A.1 (`appendix.tex` `\label{thm: phase}`)**: For $n \ge 1$, $\varepsilon > 0$, and
any eigenvector $U\psi = e^{2\pi i\theta}\psi$, all $2n$ pre-$\mathrm{QFT}^{-1}$ first-register
states have exact CP rank $1$, and every intermediate and output state of `invQftGateList n` admits
a normalized approximation with CP rank at most $2k \le 1/\varepsilon + 5$ and fidelity strictly
greater than $1 - \varepsilon$. -/
theorem exists_lowRank_qpe_intermediate_approx {n m : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε)
    (U : QubitSpace m →ₗ[ℂ] QubitSpace m) {ψ : QubitSpace m} {θ : ℝ}
    (hU : U ψ = Complex.exp (((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I) • ψ) :
    (∀ (s : ℕ) (hs : s ≤ 2 * n),
      circuitEvolution (2 * n) (fun r ↦ ⇑(qpePreQftStep U r))
          (twoRegProduct (ket (fun _ ↦ false)) ψ) s hs =
        twoRegProduct (qpeFirstRegPreQFT n θ s) ψ ∧
      IsNormalizedState (qpeFirstRegPreQFT n θ s) ∧
      cpRank (qpeFirstRegPreQFT n θ s) = 1) ∧
    (∀ (k : ℕ) (hk : k ≤ (invQftGateList n).length),
      ∃ φ : QubitSpace n,
        IsNormalizedState φ ∧ cpRank φ ≤ 2 * qpeTruncationRadius ε ∧
        (cpRank φ : ℝ) ≤ 1 / ε + 5 ∧
        1 - ε < stateFidelity φ (circuitEvolution (invQftGateList n).length
          (fun r ↦ ⇑(invQftGateList n)[r]) (qpeInputState n θ) k hk)) := by
  have _ : NeZero n := ⟨by omega⟩
  refine ⟨fun s hs ↦ ⟨circuitEvolution_qpePreQft_twoRegProduct U hU s hs,
      isNormalizedState_qpeFirstRegPreQFT n θ s, cpRank_qpeFirstRegPreQFT_eq_one θ s⟩,
    fun k hk ↦ ⟨qpeApproxInvQftStep n θ ε k, isNormalizedState_qpeApproxInvQftStep n θ ε k,
      cpRank_qpeApproxInvQftStep_le hn θ ε k, ?_,
      stateFidelity_qpeApproxInvQftStep_gt hn hε θ k hk⟩⟩
  exact (show (cpRank (qpeApproxInvQftStep n θ ε k) : ℝ) ≤ (2 * qpeTruncationRadius ε : ℝ) by
    exact_mod_cast cpRank_qpeApproxInvQftStep_le hn θ ε k).trans (two_mul_qpeTruncationRadius_le hε)

/-! ### 3. Forward-QFT (`eq:phaseout`) reversed-circuit rank preservation and approximation -/

private lemma circuitUnitaryPrefix_mem_preserve {n : ℕ}
    (L : List (QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n)) (P : QubitSpace n → Prop)
    (hstep : ∀ g ∈ L, ∀ φ, P φ → P (g φ)) {ψ : QubitSpace n} (hψ : P ψ) :
    ∀ k ≤ L.length, P (circuitUnitaryPrefix L k ψ) := fun k hk ↦ by
  induction k with
  | zero => simpa using hψ
  | succ k ih =>
    rw [circuitUnitaryPrefix_succ L (Nat.lt_of_succ_le hk)]
    exact hstep L[k] (List.getElem_mem _) _ (ih (Nat.le_of_succ_le hk))

private lemma invQft_swapGates_ket {n : ℕ} (x : Fin n → Bool) :
    let Ls := (qftSwapGates n).reverse.map LinearIsometryEquiv.symm
    (∀ k ≤ Ls.length, ∃ y : Fin n → Bool, circuitUnitaryPrefix Ls k (ket x) = ket y) ∧
    ∃ y₀ : Fin n → Bool, circuitUnitaryPrefix Ls Ls.length (ket x) = ket y₀ := by
  intro Ls
  have hmem := circuitUnitaryPrefix_mem_preserve Ls (fun φ ↦ ∃ y : Fin n → Bool, φ = ket y)
    (fun g hg φ ⟨y, hy⟩ ↦ by
      subst hy
      rcases List.mem_map.mp hg with ⟨g₀, hg₀, rfl⟩
      rw [qftSwapGates_def] at hg₀
      rcases List.mem_map.mp (List.mem_reverse.mp hg₀) with ⟨r, _, rfl⟩
      refine ⟨y ∘ Equiv.swap ⟨r.1, by have := r.2; omega⟩
        ⟨n - 1 - r.1, by have := r.2; omega⟩, ?_⟩
      rw [swapQubits_symm, ket_eq_pureQubitState, swapQubits_pureQubitState, ket_eq_pureQubitState]
      rfl) ⟨x, rfl⟩
  exact ⟨hmem, hmem Ls.length le_rfl⟩

private lemma controlledGate_phaseConj_pure {n : ℕ} {j i : Fin n} (_hji : j ≠ i) (m : ℕ)
    {a : Fin n → Bool → ℂ} {b₀ : Bool} (hai : a i = qubitBasisVec b₀) :
    let d : ℂ := (phaseGateMat m)ᴴ b₀ b₀
    d ≠ 0 ∧ controlledGate j i (phaseGateMat m)ᴴ (pureQubitState a) =
      pureQubitState (Function.update a j (fun c ↦ (if c then d else 1) * a j c)) := by
  intro d
  have hdiag : ∀ b₁ b₂ : Bool, b₁ ≠ b₂ → (phaseGateMat m)ᴴ b₁ b₂ = 0 := fun b₁ b₂ hne ↦ by
    simp [Matrix.conjTranspose_apply, phaseGateMat_apply, hne.symm]
  have hd_ne : d ≠ 0 := by
    dsimp [d]; rw [phaseGateMat_apply]; cases b₀ <;> simp [Complex.exp_ne_zero]
  refine ⟨hd_ne, ?_⟩; ext x; rw [controlledGate_apply]
  have hprod : (pureQubitState (Function.update a j
      (fun c ↦ (if c then d else 1) * a j c))).ofLp x =
      (if x j then d else 1) * (pureQubitState a).ofLp x := by
    simp only [pureQubitState_apply]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    conv_rhs => rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    simp only [Function.update_self, mul_assoc]
    exact congr_arg _ (congr_arg _ (Finset.prod_congr rfl fun u hu ↦
      by rw [Function.update_of_ne (Finset.ne_of_mem_erase hu)]))
  rw [hprod]
  by_cases hxj : x j
  · simp only [hxj, ↓reduceIte]
    rw [Finset.sum_eq_single (x i) (fun b _ hb ↦ by rw [hdiag (x i) b hb.symm, zero_mul])
      (fun h ↦ (h (Finset.mem_univ _)).elim), Function.update_eq_self]
    by_cases hxb : x i = b₀
    · subst hxb; rfl
    · have hz : (pureQubitState a).ofLp x = 0 := by
        rw [pureQubitState_apply]
        exact Finset.prod_eq_zero (Finset.mem_univ i)
          (by rw [hai, qubitBasisVec_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hxb)])
      rw [hz, mul_zero, mul_zero]
  · simp [hxj]

private def IsNonzeroPure {n : ℕ} (φ : QubitSpace n) : Prop :=
  ∃ a : Fin n → Bool → ℂ, (∀ m, a m ≠ 0) ∧ φ = pureQubitState a

private def InvPreCond {n : ℕ} (s : ℕ) (y₀ : Fin n → Bool) (a : Fin n → Bool → ℂ) : Prop :=
  (∀ m, a m ≠ 0) ∧ (∀ m : Fin n, m.1 < s → a m = qubitBasisVec (y₀ m))

private lemma invQft_stageGates_pure {n : ℕ} (y₀ : Fin n → Bool) (i : Fin n) {a : Fin n → Bool → ℂ}
    (ha : InvPreCond (i.1 + 1) y₀ a) :
    let Ls := (qftStageGates n i).reverse.map LinearIsometryEquiv.symm
    (∀ k ≤ Ls.length, IsNonzeroPure (circuitUnitaryPrefix Ls k (pureQubitState a))) ∧
    ∃ a', InvPreCond i.1 y₀ a' ∧
      circuitUnitaryPrefix Ls Ls.length (pureQubitState a) = pureQubitState a' := by
  intro Ls
  let Lph := (qftStagePhaseGates n i).reverse.map LinearIsometryEquiv.symm
  let gH : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n :=
    (singleQubitUnitary i hadamardMat conjTranspose_hadamardMat_mul_self).symm
  have hLs : Ls = Lph ++ [gH] := by dsimp [Ls, Lph, gH]; rw [qftStageGates_def]; simp
  have hph_inv : ∀ g ∈ Lph, ∀ φ, (∃ b, InvPreCond (i.1 + 1) y₀ b ∧ φ = pureQubitState b) →
      ∃ b', InvPreCond (i.1 + 1) y₀ b' ∧ g φ = pureQubitState b' := by
    intro g hg φ ⟨b, ⟨hbne, hbbas⟩, hφ⟩; subst hφ
    rcases List.mem_map.mp hg with ⟨g₀, hg₀, rfl⟩
    rw [qftStagePhaseGates_def] at hg₀
    rcases List.mem_map.mp (List.mem_reverse.mp hg₀) with ⟨d, _, rfl⟩
    have hd : i.1 + 1 + d.1 < n := by have := i.2; have := d.2; omega
    let j : Fin n := ⟨i.1 + 1 + d.1, hd⟩
    rw [controlledGateUnitary_symm_apply]
    obtain ⟨hd_ne, heq⟩ := controlledGate_phaseConj_pure (fin_stage_ne i d.1 hd)
      ((i.1 + 1 + d.1) - i.1 + 1) (hbbas i (Nat.lt_succ_self i.1))
    refine ⟨Function.update b j (fun c ↦ (if c then _ else 1) * b j c), ⟨fun m h0 ↦ ?_,
      fun m hm ↦ ?_⟩, heq⟩
    · by_cases hm : m = j
      · subst hm; rw [Function.update_self] at h0; apply hbne j; ext c
        have hc := congr_fun h0 c; cases c <;> simp_all
      · rw [Function.update_of_ne hm] at h0; exact hbne m h0
    · have hmj : m ≠ j := fun h ↦ by have := congr_arg Fin.val h; dsimp [j] at this; omega
      rw [Function.update_of_ne hmj]; exact hbbas m hm
  have hph_all := circuitUnitaryPrefix_mem_preserve Lph _ hph_inv ⟨a, ha, rfl⟩
  obtain ⟨b, ⟨hbne, hbbas⟩, hph_out⟩ := hph_all Lph.length le_rfl
  let a' := Function.update b i (hadamardMatᴴ *ᵥ b i)
  have ha'_cond : InvPreCond i.1 y₀ a' := ⟨fun m ↦ by
    by_cases hm : m = i
    · subst hm; dsimp [a']; rw [Function.update_self]; intro h0; apply hbne m
      have hmul := congr_arg (hadamardMat *ᵥ ·) h0
      rwa [Matrix.mulVec_mulVec, conjTranspose_hadamardMat, hadamardMat_mul_self,
        Matrix.one_mulVec, Matrix.mulVec_zero] at hmul
    · dsimp [a']; rw [Function.update_of_ne hm]; exact hbne m, fun m hm ↦ by
    dsimp [a']; rw [Function.update_of_ne (fun h ↦ by have := congr_arg Fin.val h; omega)]
    exact hbbas m (Nat.lt_succ_of_lt hm)⟩
  have hstep1 : circuitUnitaryPrefix [gH] [gH].length (pureQubitState b) = pureQubitState a' := by
    rw [List.length_singleton, circuitUnitaryPrefix_succ [gH] (by simp), circuitUnitaryPrefix_zero]
    dsimp [gH, a']; rw [singleQubitUnitary_symm_apply, singleQubitGate_pureQubitState]
  rw [hLs]
  refine ⟨fun k hk ↦ circuitUnitaryPrefix_append_forall Lph [gH] _ IsNonzeroPure
      (fun r hr ↦ let ⟨c, hc, heq⟩ := hph_all r hr; ⟨c, hc.1, heq⟩)
      (fun r hr ↦ by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hr with rfl | rfl
        · exact ⟨b, hbne, by rw [circuitUnitaryPrefix_zero]; exact hph_out⟩
        · rw [hph_out]; exact ⟨a', ha'_cond.1, hstep1⟩) hk,
    ⟨a', ha'_cond, by rw [List.length_append, circuitUnitaryPrefix_append_add, hph_out, hstep1]⟩⟩

private lemma invQft_preSwap_pure {n : ℕ} (y₀ : Fin n → Bool) :
    ∀ {s : ℕ}, s ≤ n →
      let Lp := (((List.finRange n).take s).flatMap (qftStageGates n)).reverse.map
        LinearIsometryEquiv.symm
      ∀ {a : Fin n → Bool → ℂ}, InvPreCond s y₀ a →
        ∀ k ≤ Lp.length, IsNonzeroPure (circuitUnitaryPrefix Lp k (pureQubitState a))
  | 0, _, a, ha, k, hk => by
    have hk0 : k = 0 := by simp at hk; omega
    subst hk0; exact ⟨a, ha.1, by simp⟩
  | s + 1, hs, a, ha, k, hk => by
    let i : Fin n := ⟨s, hs⟩
    let Ls := (qftStageGates n i).reverse.map LinearIsometryEquiv.symm
    let Lp := (((List.finRange n).take s).flatMap (qftStageGates n)).reverse.map
      LinearIsometryEquiv.symm
    have hsplit : (((List.finRange n).take (s + 1)).flatMap (qftStageGates n)).reverse.map
        LinearIsometryEquiv.symm = Ls ++ Lp := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by simp; omega), Option.toList_some,
        List.flatMap_append, List.reverse_append, List.map_append, List.flatMap_singleton]
      simp [Ls, Lp, i]
    obtain ⟨hst_mid, a', ha', hst_out⟩ := invQft_stageGates_pure y₀ i ha
    rw [hsplit] at hk ⊢
    refine circuitUnitaryPrefix_append_forall Ls Lp _ IsNonzeroPure hst_mid (fun r hr ↦ ?_) hk
    rw [hst_out]; exact invQft_preSwap_pure y₀ (Nat.le_of_succ_le hs) ha' r hr

/-- For $n \ge 1$ and any computational basis ket $|x\rangle$, every intermediate state of
`invQftGateList n` has exact CP rank $1$. -/
theorem cpRank_invQftCircuit_ket_eq_one {n : ℕ} [NeZero n] (x : Fin n → Bool)
    (k : ℕ) (hk : k ≤ (invQftGateList n).length) :
    cpRank (circuitEvolution (invQftGateList n).length (fun m ↦ ⇑(invQftGateList n)[m])
      (ket x) k hk) = 1 := by
  let Lsw := (qftSwapGates n).reverse.map LinearIsometryEquiv.symm
  let Lp := (qftPreSwapGates n).reverse.map LinearIsometryEquiv.symm
  have hL : invQftGateList n = Lsw ++ Lp := by
    rw [invQftGateList_def, qftGateList_def, List.reverse_append, List.map_append]
  obtain ⟨hsw_mid, y₀, hsw_out⟩ := invQft_swapGates_ket x
  have hpure : IsNonzeroPure (circuitEvolution (invQftGateList n).length
      (fun m ↦ ⇑(invQftGateList n)[m]) (ket x) k hk) := by
    rw [circuitEvolution_eq_unitaryPrefix, hL]
    refine circuitUnitaryPrefix_append_forall Lsw Lp (ket x) IsNonzeroPure
      (fun r hr ↦ by
        obtain ⟨y, hy⟩ := hsw_mid r hr; rw [hy, ket_eq_pureQubitState]
        exact ⟨fun i ↦ qubitBasisVec (y i), fun i h0 ↦ by simpa using congr_fun h0 (y i), rfl⟩)
      (fun r hr ↦ ?_) (hL ▸ hk)
    rw [hsw_out, ket_eq_pureQubitState]
    have htake : qftPreSwapGates n = ((List.finRange n).take n).flatMap (qftStageGates n) := by
      rw [qftPreSwapGates_def, List.take_of_length_le (by simp)]
    have hLp : Lp = (((List.finRange n).take n).flatMap (qftStageGates n)).reverse.map
        LinearIsometryEquiv.symm := by simp [Lp, htake]
    have hcond : InvPreCond n y₀ (fun i ↦ qubitBasisVec (y₀ i)) :=
      ⟨fun i h0 ↦ by simpa using congr_fun h0 (y₀ i), fun _ _ ↦ rfl⟩
    rw [hLp] at hr ⊢; exact invQft_preSwap_pure y₀ le_rfl hcond r hr
  obtain ⟨a, ha, heq⟩ := hpure; rw [heq]; exact cpRank_pureQubitState_eq_one ha

/-- Any linear combination of `s.card` basis kets stays of CP rank at most `s.card` at every
intermediate layer of `invQftGateList n` ($n \ge 1$). -/
theorem cpRank_invQftCircuit_sum_ket_le {n : ℕ} [NeZero n] {ι : Type*} (s : Finset ι)
    (c : ι → ℂ) (x : ι → Fin n → Bool) (k : ℕ) (hk : k ≤ (invQftGateList n).length) :
    cpRank (circuitEvolution (invQftGateList n).length (fun m ↦ ⇑(invQftGateList n)[m])
      (∑ r ∈ s, c r • ket (x r)) k hk) ≤ s.card := by
  rw [circuitEvolution_eq_unitaryPrefix, map_sum]
  calc cpRank (∑ r ∈ s, circuitUnitaryPrefix (invQftGateList n) k (c r • ket (x r)))
      ≤ ∑ r ∈ s, cpRank (c r • circuitUnitaryPrefix (invQftGateList n) k (ket (x r))) := by
        simp_rw [map_smul]; exact cpRank_sum_le s _
    _ ≤ ∑ _r ∈ s, 1 := Finset.sum_le_sum fun r _ ↦ (cpRank_smul_le _ _).trans
          (by rw [← circuitEvolution_eq_unitaryPrefix _ _ k hk, cpRank_invQftCircuit_ket_eq_one])
    _ = s.card := by simp

/-- Forward-QFT intermediate approximation at layer $k$ of `qftGateList n` via
`invQftGateList n`. -/
noncomputable def qpeApproxFwdQftStep (n : ℕ) (θ ε : ℝ) (k : ℕ) : QubitSpace n :=
  circuitEvolution (invQftGateList n).length (fun m ↦ ⇑(invQftGateList n)[m])
    (qpeApproxOutput n θ ε) ((invQftGateList n).length - k) (Nat.sub_le _ _)

/-- Forward-QFT (`eq:phaseout`, reversed `qftGateList`) low-rank intermediate approximation. -/
theorem exists_lowRank_qpe_forwardQft_intermediate_approx {n : ℕ} (hn : 1 ≤ n)
    {ε : ℝ} (hε : 0 < ε) (θ : ℝ) (k : ℕ) (hk : k ≤ (qftGateList n).length) :
    let φ := qpeApproxFwdQftStep n θ ε k
    IsNormalizedState φ ∧ cpRank φ ≤ 2 * qpeTruncationRadius ε ∧
    (cpRank φ : ℝ) ≤ 1 / ε + 5 ∧
    1 - ε < stateFidelity φ (circuitEvolution (qftGateList n).length
      (fun m ↦ ⇑(qftGateList n)[m]) (qpeInputState n θ) k hk) := by
  have _ : NeZero n := ⟨by omega⟩
  have hlen : (invQftGateList n).length = (qftGateList n).length := by
    rw [invQftGateList_def]; simp
  have hpos := norm_qpeUnnormApproxOutput_pos hn (one_le_qpeTruncationRadius ε) θ
  have hrank : cpRank (qpeApproxFwdQftStep n θ ε k) ≤ 2 * qpeTruncationRadius ε := by
    rw [qpeApproxFwdQftStep, qpeApproxOutput_def]; dsimp only
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hpos.ne'), qpeUnnormApproxOutput_def,
      Finset.smul_sum]
    simp_rw [smul_smul]
    exact (cpRank_invQftCircuit_sum_ket_le _ _ _ _ _).trans (card_qpeWindowOffsets_le n _)
  refine ⟨?_, hrank, ?_, ?_⟩
  · rw [qpeApproxFwdQftStep, circuitEvolution_eq_unitaryPrefix,
      LinearIsometryEquiv.isNormalizedState_iff]
    exact isNormalizedState_qpeApproxOutput n θ ε
  · exact (show (cpRank (qpeApproxFwdQftStep n θ ε k) : ℝ) ≤ (2 * qpeTruncationRadius ε : ℝ) by
      exact_mod_cast hrank).trans (two_mul_qpeTruncationRadius_le hε)
  · have hk_rev : (invQftGateList n).length - k ≤ (invQftGateList n).length := Nat.sub_le _ _
    have hrev := invQftCircuit_eq_qftCircuit_rev n (qpeInputState n θ)
      ((invQftGateList n).length - k) hk_rev
    rw [← qpeOutputState_def, circuitEvolution_eq_unitaryPrefix,
      circuitEvolution_eq_unitaryPrefix] at hrev
    have hsub : (qftGateList n).length - ((invQftGateList n).length - k) = k := by omega
    rw [hsub] at hrev
    rw [qpeApproxFwdQftStep, circuitEvolution_eq_unitaryPrefix,
      circuitEvolution_eq_unitaryPrefix, ← hrev, stateFidelity_map_unitary]
    exact stateFidelity_qpeApproxOutput_gt hn hε θ

/-! ### 4. Second-register linear combinations of $l$ eigenvectors (`qft.tex` L133) -/

private lemma twoRegProduct_pureQubitState {n m : ℕ} (a : Fin n → Bool → ℂ)
    (b : Fin m → Bool → ℂ) :
    twoRegProduct (pureQubitState a) (pureQubitState b) = pureQubitState (Fin.addCases a b) := by
  ext z; symm; simp only [twoRegProduct_apply, pureQubitState_apply]; rw [Fin.prod_univ_add]
  congr 1 <;> refine Finset.prod_congr rfl fun i _ ↦ by simp

private lemma twoRegProduct_cpEval {n m R₁ R₂ : ℕ}
    (A : CPFactorData n R₁) (B : CPFactorData m R₂) :
    twoRegProduct (cpEval A) (cpEval B) =
      ∑ r : Fin R₁ × Fin R₂,
        pureQubitState (Fin.addCases (fun i s ↦ A i s r.1) (fun j s ↦ B j s r.2)) := by
  ext z
  have hrhs : (∑ r : Fin R₁ × Fin R₂,
      pureQubitState (Fin.addCases (fun i s ↦ A i s r.1) (fun j s ↦ B j s r.2))).ofLp z =
      ∑ r₁ : Fin R₁, ∑ r₂ : Fin R₂, (pureQubitState
        (Fin.addCases (fun i s ↦ A i s r₁) (fun j s ↦ B j s r₂))).ofLp z := by
    rw [WithLp.ofLp_sum, Finset.sum_apply, Fintype.sum_prod_type]
  rw [hrhs, twoRegProduct_apply, cpEval_apply, cpEval_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r₁ _ ↦ ?_; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r₂ _ ↦ ?_
  have he := congr_arg (fun Φ : QubitSpace (n + m) ↦ Φ.ofLp z)
    (twoRegProduct_pureQubitState (fun i s ↦ A i s r₁) (fun j s ↦ B j s r₂))
  simpa [twoRegProduct_apply] using he

/-- Multiplicative CP rank bound `cpRank (twoRegProduct φ ψ) ≤ cpRank φ * cpRank ψ`
($n, m \ge 1$). -/
theorem cpRank_twoRegProduct_le {n m : ℕ} [NeZero n] [NeZero m]
    (φ : QubitSpace n) (ψ : QubitSpace m) :
    cpRank (twoRegProduct φ ψ) ≤ cpRank φ * cpRank ψ := by
  obtain ⟨A, hA⟩ := hasCPRankAtMost_iff.mp (cpRank_le_iff.mp (le_refl (cpRank φ)))
  obtain ⟨B, hB⟩ := hasCPRankAtMost_iff.mp (cpRank_le_iff.mp (le_refl (cpRank ψ)))
  conv_lhs => rw [← hA, ← hB, twoRegProduct_cpEval A B]
  exact (cpRank_sum_le Finset.univ _).trans
    ((Finset.sum_le_sum fun _ _ ↦ cpRank_pureQubitState_le_one _).trans (by simp))

private def twoRegPairEquiv (n m : ℕ) : (Fin n → Bool) × (Fin m → Bool) ≃ (Fin (n + m) → Bool) where
  toFun p := Fin.addCases p.1 p.2
  invFun z := (fun i ↦ z (Fin.castAdd m i), fun j ↦ z (Fin.natAdd n j))
  left_inv _ := Prod.ext (funext fun _ ↦ by simp) (funext fun _ ↦ by simp)
  right_inv z := funext fun r ↦ Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp) r

private lemma inner_twoRegProduct {n m : ℕ} (φ₁ φ₂ : QubitSpace n) (ψ₁ ψ₂ : QubitSpace m) :
    ⟪twoRegProduct φ₁ ψ₁, twoRegProduct φ₂ ψ₂⟫_ℂ = ⟪φ₁, φ₂⟫_ℂ * ⟪ψ₁, ψ₂⟫_ℂ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply]
  rw [← (twoRegPairEquiv n m).sum_comp, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ ↦ ?_; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  simp only [twoRegProduct_apply, twoRegPairEquiv, Equiv.coe_fn_mk, Fin.addCases_left,
    Fin.addCases_right, map_mul]
  ring

private lemma norm_twoRegProduct {n m : ℕ} (φ : QubitSpace n) (ψ : QubitSpace m) :
    ‖twoRegProduct φ ψ‖ = ‖φ‖ * ‖ψ‖ := by
  have hsq : ‖twoRegProduct φ ψ‖ ^ 2 = (‖φ‖ * ‖ψ‖) ^ 2 := by
    have hre := congrArg RCLike.re (inner_twoRegProduct φ φ ψ ψ)
    rw [← InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)] at hre
    have h1 : ⟪φ, φ⟫_ℂ = ((‖φ‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
    have h2 : ⟪ψ, ψ⟫_ℂ = ((‖ψ‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
    rw [h1, h2, ← Complex.ofReal_mul, RCLike.re_eq_complex_re, Complex.ofReal_re] at hre
    rw [hre, mul_pow]
  exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp hsq

/-- Lifts a linear map `T : QubitSpace n →ₗ[ℂ] QubitSpace n` to act on the first $n$ qubits of
`QubitSpace (n + m)`. -/
noncomputable def liftFirstReg {n : ℕ} (m : ℕ) (T : QubitSpace n →ₗ[ℂ] QubitSpace n) :
    QubitSpace (n + m) →ₗ[ℂ] QubitSpace (n + m) where
  toFun Φ := WithLp.toLp 2 fun z ↦
    (T (WithLp.toLp 2 fun x ↦ Φ.ofLp (Fin.addCases x (fun j ↦ z (Fin.natAdd n j))))).ofLp
      (fun i ↦ z (Fin.castAdd m i))
  map_add' Φ₁ Φ₂ := by
    ext z
    have h : (WithLp.toLp 2 fun x ↦ Φ₁.ofLp (Fin.addCases x (fun j ↦ z (Fin.natAdd n j))) +
        Φ₂.ofLp (Fin.addCases x (fun j ↦ z (Fin.natAdd n j)))) =
        (WithLp.toLp 2 fun x ↦ Φ₁.ofLp (Fin.addCases x (fun j ↦ z (Fin.natAdd n j)))) +
        (WithLp.toLp 2 fun x ↦ Φ₂.ofLp (Fin.addCases x (fun j ↦ z (Fin.natAdd n j)))) := rfl
    simp only [PiLp.add_apply]; rw [h, map_add, PiLp.add_apply]
  map_smul' c Φ := by
    ext z
    have h : (WithLp.toLp 2 fun x ↦ c * Φ.ofLp (Fin.addCases x (fun j ↦ z (Fin.natAdd n j)))) =
        c • WithLp.toLp 2 fun x ↦ Φ.ofLp (Fin.addCases x (fun j ↦ z (Fin.natAdd n j))) := rfl
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; rw [h, map_smul, PiLp.smul_apply,
      smul_eq_mul]

/-- Action of `liftFirstReg m T` on `twoRegProduct φ ψ`. -/
@[simp]
theorem liftFirstReg_twoRegProduct {n m : ℕ} (T : QubitSpace n →ₗ[ℂ] QubitSpace n)
    (φ : QubitSpace n) (ψ : QubitSpace m) :
    liftFirstReg m T (twoRegProduct φ ψ) = twoRegProduct (T φ) ψ := by
  ext z
  have hslice : (WithLp.toLp 2 fun x ↦
      (twoRegProduct φ ψ).ofLp (Fin.addCases x (fun j ↦ z (Fin.natAdd n j)))) =
      ψ.ofLp (fun j ↦ z (Fin.natAdd n j)) • φ := by
    ext x; simp only [twoRegProduct_apply, Fin.addCases_left,
      Fin.addCases_right, PiLp.smul_apply, smul_eq_mul]; exact mul_comm _ _
  change (T (WithLp.toLp 2 fun x ↦
      (twoRegProduct φ ψ).ofLp (Fin.addCases x (fun j ↦ z (Fin.natAdd n j))))).ofLp
      (fun i ↦ z (Fin.castAdd m i)) = _
  rw [hslice, map_smul, PiLp.smul_apply, smul_eq_mul, twoRegProduct_apply, mul_comm]

private lemma circuitEvolution_liftFirstReg_twoRegProduct {n m : ℕ}
    (L : List (QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n)) (φ : QubitSpace n) (ψ : QubitSpace m)
    (k : ℕ) (hk : k ≤ L.length) :
    circuitEvolution L.length (fun r ↦ ⇑(liftFirstReg m L[r].toLinearMap))
        (twoRegProduct φ ψ) k hk =
      twoRegProduct (circuitEvolution L.length (fun r ↦ ⇑L[r]) φ k hk) ψ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [circuitEvolution_succ, circuitEvolution_succ, ih (Nat.le_of_succ_le hk)]
    exact liftFirstReg_twoRegProduct L[(⟨k, hk⟩ : Fin L.length)].toLinearMap _ ψ

private lemma circuitEvolution_linear_sum_smul {H : Type*} [AddCommGroup H] [Module ℂ H]
    {ι : Type*} (D : ℕ) (U : Fin D → H →ₗ[ℂ] H) (S : Finset ι) (c : ι → ℂ) (f : ι → H)
    (k : ℕ) (hk : k ≤ D) :
    circuitEvolution D (fun r ↦ ⇑(U r)) (∑ j ∈ S, c j • f j) k hk =
      ∑ j ∈ S, c j • circuitEvolution D (fun r ↦ ⇑(U r)) (f j) k hk := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [circuitEvolution_succ, ih (Nat.le_of_succ_le hk), map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, circuitEvolution_succ]

private lemma twoRegProduct_sum_smul_right {n m : ℕ} {ι : Type*} (φ : QubitSpace n)
    (S : Finset ι) (c : ι → ℂ) (ψ : ι → QubitSpace m) :
    twoRegProduct φ (∑ j ∈ S, c j • ψ j) = ∑ j ∈ S, c j • twoRegProduct φ (ψ j) := by
  ext z; rw [WithLp.ofLp_sum]
  simp only [twoRegProduct_apply, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul,
    Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Exact pre-$\mathrm{QFT}^{-1}$ evolution and CP rank bound when the second register is a linear
combination $\sum_{j \in S} c_j |\psi_j\rangle$ of $l = |S|$ eigenvectors (`qft.tex` L133). -/
theorem qpePreQft_multiEigen_cpRank_le {n m : ℕ} [NeZero n] [NeZero m] {ι : Type*}
    (U : QubitSpace m →ₗ[ℂ] QubitSpace m) (S : Finset ι) (c : ι → ℂ) (θ : ι → ℝ)
    (ψ : ι → QubitSpace m)
    (hU : ∀ j ∈ S, U (ψ j) = Complex.exp (((2 * Real.pi * θ j : ℝ) : ℂ) * Complex.I) • ψ j)
    (s : ℕ) (hs : s ≤ 2 * n) :
    circuitEvolution (2 * n) (fun r ↦ ⇑(qpePreQftStep U r))
        (twoRegProduct (ket (fun _ ↦ false)) (∑ j ∈ S, c j • ψ j)) s hs =
      ∑ j ∈ S, c j • twoRegProduct (qpeFirstRegPreQFT n (θ j) s) (ψ j) ∧
    cpRank (circuitEvolution (2 * n) (fun r ↦ ⇑(qpePreQftStep U r))
      (twoRegProduct (ket (fun _ ↦ false)) (∑ j ∈ S, c j • ψ j)) s hs) ≤
        ∑ j ∈ S, cpRank (ψ j) := by
  have heq : circuitEvolution (2 * n) (fun r ↦ ⇑(qpePreQftStep U r))
        (twoRegProduct (ket (fun _ ↦ false)) (∑ j ∈ S, c j • ψ j)) s hs =
      ∑ j ∈ S, c j • twoRegProduct (qpeFirstRegPreQFT n (θ j) s) (ψ j) := by
    rw [twoRegProduct_sum_smul_right,
      circuitEvolution_linear_sum_smul (2 * n) (qpePreQftStep U) S c _ s hs]
    exact Finset.sum_congr rfl fun j hj ↦
      by rw [circuitEvolution_qpePreQft_twoRegProduct U (hU j hj) s hs]
  refine ⟨heq, ?_⟩; rw [heq]
  exact (cpRank_sum_le S _).trans (Finset.sum_le_sum fun j _ ↦ (cpRank_smul_le _ _).trans
    ((cpRank_twoRegProduct_le _ _).trans (by rw [cpRank_qpeFirstRegPreQFT_eq_one, one_mul])))

private lemma norm_invQft_sub_qpeApproxInvQftStep_le {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε)
    (θ : ℝ) (k : ℕ) (hk : k ≤ (invQftGateList n).length) :
    ‖circuitEvolution (invQftGateList n).length (fun r ↦ ⇑(invQftGateList n)[r])
        (qpeInputState n θ) k hk - qpeApproxInvQftStep n θ ε k‖ ≤ Real.sqrt (2 * ε) := by
  rw [invQft_qpeInputState_step_eq n θ k hk, qpeApproxInvQftStep,
    circuitEvolution_eq_unitaryPrefix, ← map_sub, LinearIsometryEquiv.norm_map]
  have hconj_sub : conjState (qpeOutputState n (-θ)) - conjState (qpeApproxOutput n (-θ) ε) =
      conjState (qpeOutputState n (-θ) - qpeApproxOutput n (-θ) ε) := by ext x; simp [conjState]
  rw [hconj_sub, norm_conjState]
  let u := qpeUnnormApproxOutput n (-θ) (qpeTruncationRadius ε)
  have hsq : ‖qpeOutputState n (-θ) - qpeApproxOutput n (-θ) ε‖ ^ 2 ≤ 2 * ε := by
    rw [norm_sub_sq (𝕜 := ℂ)]
    have h1 := (isNormalizedState_qpeOutputState n (-θ)).norm_eq_one
    have h2 := (isNormalizedState_qpeApproxOutput n (-θ) ε).norm_eq_one
    have hinn : RCLike.re ⟪qpeOutputState n (-θ), qpeApproxOutput n (-θ) ε⟫_ℂ = ‖u‖ := by
      have hre := congrArg Complex.re (inner_qpeApproxOutput_qpeOutputState hn (-θ) ε)
      simpa [RCLike.re_eq_complex_re, inner_re_symm] using hre
    have hu1 : ‖u‖ ≤ 1 := norm_qpeUnnormApproxOutput_le_one hn (-θ) _
    have hfid : 1 - ε < ‖u‖ ^ 2 := by
      simpa [stateFidelity_def, inner_qpeApproxOutput_qpeOutputState hn (-θ) ε,
        Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)] using
        stateFidelity_qpeApproxOutput_gt hn hε (-θ)
    have h1u : 1 - ‖u‖ ≤ 1 - ‖u‖ ^ 2 := by nlinarith [norm_nonneg u]
    rw [h1, h2, hinn]; linarith
  exact Real.le_sqrt_of_sq_le hsq

/-- Low-rank inverse-QFT approximation for a linear combination $\sum_{j \in S} c_j |\psi_j\rangle$
of $l = |S|$ eigenvectors (`qft.tex` L133). -/
theorem qpeInvQft_multiEigen_approx {n m : ℕ} (hn : 1 ≤ n) [NeZero m] {ι : Type*}
    {ε : ℝ} (hε : 0 < ε) (S : Finset ι) (c : ι → ℂ) (θ : ι → ℝ) (ψ : ι → QubitSpace m)
    (k : ℕ) (hk : k ≤ (invQftGateList n).length) :
    let L := invQftGateList n
    let exact := circuitEvolution L.length (fun r ↦ ⇑(liftFirstReg m L[r].toLinearMap))
      (∑ j ∈ S, c j • twoRegProduct (qpeInputState n (θ j)) (ψ j)) k hk
    let approx := ∑ j ∈ S, c j • twoRegProduct (qpeApproxInvQftStep n (θ j) ε k) (ψ j)
    cpRank approx ≤ ∑ j ∈ S, (2 * qpeTruncationRadius ε) * cpRank (ψ j) ∧
    ‖exact - approx‖ ≤ ∑ j ∈ S, ‖c j‖ * ‖ψ j‖ * Real.sqrt (2 * ε) ∧
    ((∀ j ∈ S, IsNormalizedState (ψ j)) →
      Set.Pairwise (S : Set ι) (fun i j ↦ ⟪ψ i, ψ j⟫_ℂ = 0) →
      ∑ j ∈ S, ‖c j‖ ^ 2 = 1 → 1 - ε < stateFidelity approx exact) := by
  have _ : NeZero n := ⟨by omega⟩
  intro L exact approx
  have hrank : cpRank approx ≤ ∑ j ∈ S, (2 * qpeTruncationRadius ε) * cpRank (ψ j) :=
    (cpRank_sum_le S _).trans (Finset.sum_le_sum fun j _ ↦ (cpRank_smul_le _ _).trans
      ((cpRank_twoRegProduct_le _ _).trans
        (Nat.mul_le_mul_right _ (cpRank_qpeApproxInvQftStep_le hn (θ j) ε k))))
  have hexact_eq : exact = ∑ j ∈ S, c j • twoRegProduct
      (circuitEvolution L.length (fun r ↦ ⇑L[r]) (qpeInputState n (θ j)) k hk) (ψ j) := by
    dsimp [exact]
    refine (circuitEvolution_linear_sum_smul L.length
      (fun r ↦ liftFirstReg m L[r].toLinearMap) S c _ k hk).trans ?_
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [circuitEvolution_liftFirstReg_twoRegProduct]; simp only [Fin.getElem_fin]
  have herr : ‖exact - approx‖ ≤ ∑ j ∈ S, ‖c j‖ * ‖ψ j‖ * Real.sqrt (2 * ε) := by
    rw [hexact_eq, ← Finset.sum_sub_distrib]
    refine (norm_sum_le S _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    have hsub : c j • twoRegProduct
          (circuitEvolution L.length (fun r ↦ ⇑L[r]) (qpeInputState n (θ j)) k hk) (ψ j) -
          c j • twoRegProduct (qpeApproxInvQftStep n (θ j) ε k) (ψ j) =
        c j • twoRegProduct (circuitEvolution L.length (fun r ↦ ⇑L[r])
          (qpeInputState n (θ j)) k hk - qpeApproxInvQftStep n (θ j) ε k) (ψ j) := by
      ext z; simp [twoRegProduct_apply]; ring
    rw [hsub, norm_smul, norm_twoRegProduct]
    have hd := norm_invQft_sub_qpeApproxInvQftStep_le hn hε (θ j) k hk
    calc ‖c j‖ * (‖circuitEvolution L.length (fun r ↦ ⇑L[r]) (qpeInputState n (θ j)) k hk -
            qpeApproxInvQftStep n (θ j) ε k‖ * ‖ψ j‖)
        ≤ ‖c j‖ * (Real.sqrt (2 * ε) * ‖ψ j‖) := by gcongr
      _ = ‖c j‖ * ‖ψ j‖ * Real.sqrt (2 * ε) := by ring
  refine ⟨hrank, herr, fun hnorm_ψ hpair hsum_c ↦ ?_⟩
  have hinn_each : ∀ j ∈ S, ⟪qpeApproxInvQftStep n (θ j) ε k,
      circuitEvolution (invQftGateList n).length (fun r ↦ ⇑(invQftGateList n)[r])
        (qpeInputState n (θ j)) k hk⟫_ℂ =
      (‖qpeUnnormApproxOutput n (-θ j) (qpeTruncationRadius ε)‖ : ℂ) := fun j _ ↦ by
    rw [invQft_qpeInputState_step_eq n (θ j) k hk, qpeApproxInvQftStep,
      circuitEvolution_eq_unitaryPrefix, LinearIsometryEquiv.inner_map_map, inner_conjState,
      inner_qpeApproxOutput_qpeOutputState hn (-θ j) ε, Complex.conj_ofReal]
  have hinn_total : ⟪approx, exact⟫_ℂ = ((∑ j ∈ S, ‖c j‖ ^ 2 *
      ‖qpeUnnormApproxOutput n (-θ j) (qpeTruncationRadius ε)‖ : ℝ) : ℂ) := by
    rw [hexact_eq]; dsimp [approx]; rw [sum_inner]
    calc ∑ j ∈ S, ⟪c j • twoRegProduct (qpeApproxInvQftStep n (θ j) ε k) (ψ j),
          ∑ j' ∈ S, c j' • twoRegProduct (circuitEvolution L.length (fun r ↦ ⇑L[r])
            (qpeInputState n (θ j')) k hk) (ψ j')⟫_ℂ
        = ∑ j ∈ S, ∑ j' ∈ S, starRingEnd ℂ (c j) * c j' *
            ⟪twoRegProduct (qpeApproxInvQftStep n (θ j) ε k) (ψ j),
              twoRegProduct (circuitEvolution L.length (fun r ↦ ⇑L[r])
                (qpeInputState n (θ j')) k hk) (ψ j')⟫_ℂ :=
          Finset.sum_congr rfl fun j _ ↦ by
            rw [inner_sum]; exact Finset.sum_congr rfl fun j' _ ↦
              by rw [inner_smul_left, inner_smul_right]; ring
      _ = ∑ j ∈ S, ‖c j‖ ^ 2 * ⟪qpeApproxInvQftStep n (θ j) ε k,
            circuitEvolution L.length (fun r ↦ ⇑L[r]) (qpeInputState n (θ j)) k hk⟫_ℂ :=
          Finset.sum_congr rfl fun j hj ↦
            (Finset.sum_eq_single_of_mem j hj fun j' hj' hne ↦ by
              rw [inner_twoRegProduct, hpair hj hj' hne.symm, mul_zero, mul_zero]).trans (by
                rw [inner_twoRegProduct, (hnorm_ψ j hj).inner_self_eq_one, mul_one,
                  mul_comm (starRingEnd ℂ (c j)), Complex.mul_conj, Complex.normSq_eq_norm_sq,
                  Complex.ofReal_pow])
      _ = _ := by push_cast; exact Finset.sum_congr rfl fun j hj ↦ by rw [hinn_each j hj]
  let R : ℝ := ∑ j ∈ S, ‖c j‖ ^ 2 * ‖qpeUnnormApproxOutput n (-θ j) (qpeTruncationRadius ε)‖
  have hR_nn : 0 ≤ R := Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) (norm_nonneg _)
  rw [stateFidelity_def, hinn_total, Complex.norm_real, Real.norm_of_nonneg hR_nn]
  rcases le_or_gt 1 ε with hε1 | hε1
  · rcases eq_or_lt_of_le hε1 with rfl | hlt
    · have hR_pos : 0 < R := by
        by_contra hR0
        have hzero : ∀ j ∈ S, ‖c j‖ ^ 2 *
            ‖qpeUnnormApproxOutput n (-θ j) (qpeTruncationRadius 1)‖ = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦
            mul_nonneg (sq_nonneg _) (norm_nonneg _))).mp (le_antisymm (not_lt.mp hR0) hR_nn)
        have h0 := Finset.sum_eq_zero fun j hj ↦ (mul_eq_zero.mp (hzero j hj)).resolve_right
          (norm_qpeUnnormApproxOutput_pos hn (one_le_qpeTruncationRadius 1) (-θ j)).ne'
        linarith
      linarith [sq_pos_of_pos hR_pos]
    · linarith [sq_nonneg R]
  · have hlt_j : ∀ j ∈ S,
        Real.sqrt (1 - ε) < ‖qpeUnnormApproxOutput n (-θ j) (qpeTruncationRadius ε)‖ :=
      fun j _ ↦ by
        have hfid := stateFidelity_qpeApproxOutput_gt hn hε (-θ j)
        rw [stateFidelity_def, inner_qpeApproxOutput_qpeOutputState hn (-θ j) ε,
          Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)] at hfid
        exact (Real.sqrt_lt' (norm_qpeUnnormApproxOutput_pos hn
          (one_le_qpeTruncationRadius ε) (-θ j))).mpr hfid
    have hne : ∃ j ∈ S, 0 < ‖c j‖ ^ 2 := by
      by_contra hno; push Not at hno
      linarith [Finset.sum_eq_zero fun j hj ↦ le_antisymm (hno j hj) (sq_nonneg _)]
    have hR_gt : Real.sqrt (1 - ε) < R :=
      calc Real.sqrt (1 - ε)
          = ∑ j ∈ S, ‖c j‖ ^ 2 * Real.sqrt (1 - ε) := by rw [← Finset.sum_mul, hsum_c, one_mul]
        _ < R := Finset.sum_lt_sum (fun j hj ↦ mul_le_mul_of_nonneg_left (hlt_j j hj).le
            (sq_nonneg _)) (let ⟨j₀, hj₀, hcj₀⟩ := hne; ⟨j₀, hj₀,
              mul_lt_mul_of_pos_left (hlt_j j₀ hj₀) hcj₀⟩)
    calc 1 - ε = Real.sqrt (1 - ε) ^ 2 := (Real.sq_sqrt (by linarith)).symm
      _ < R ^ 2 := sq_lt_sq' (by linarith [Real.sqrt_pos.mpr (by linarith : 0 < 1 - ε)]) hR_gt

/-- Erratum witness for `qft.tex` eq. (5.5) and `appendix.tex` eq. (A.3): with
$F^{(N)}_{x,k} = N^{-1/2} e^{-2\pi i x k / N}$, `(qftLinearIsometry 2).symm (qpeInputState 2 (1/4))`
differs from `qpeOutputState 2 (1/4)`. -/
theorem qpe_eq55_invQft_ne_qpeOutputState :
    (qftLinearIsometry 2).symm (qpeInputState 2 (1 / 4 : ℝ)) ≠ qpeOutputState 2 (1 / 4 : ℝ) := by
  intro h
  have h2 := congr_arg (qftLinearIsometry 2) h
  rw [LinearIsometryEquiv.apply_symm_apply,
    qpeOutputState_eq_ket_of_mul_eq 2 (1 : Fin 4) (by norm_num)] at h2
  let y : Fin 2 → Bool := (bitVecEquivFin 2).symm (1 : Fin 4)
  have hy := congr_arg (fun ψ : QubitSpace 2 ↦ ψ.ofLp y) h2
  rw [qpeInputState_apply, qftLinearIsometry_apply,
    Finset.sum_eq_single ((bitVecEquivFin 2).symm 1)] at hy
  · simp only [ket_apply, ↓reduceIte, mul_one, Matrix.dftMatrix_apply, Equiv.apply_symm_apply,
      bitVecToNat_bitVecEquivFin_symm, Fin.val_one, Nat.cast_one, y, Complex.ofReal_inv] at hy
    have hsqrt : ((Real.sqrt ((2 ^ 2 : ℕ) : ℝ) : ℂ)⁻¹) ≠ 0 := by norm_num
    have hexp := mul_left_cancel₀ hsqrt hy
    have hL : Complex.exp (((2 * Real.pi * (1 / 4 : ℝ) : ℝ) : ℂ) * Complex.I) = Complex.I := by
      rw [show (((2 * Real.pi * (1 / 4 : ℝ) : ℝ) : ℂ) * Complex.I) =
          (Real.pi / 2 : ℝ) * Complex.I by push_cast; ring, Complex.exp_mul_I]
      simp
    have hR : Complex.exp (-2 * Real.pi * Complex.I / ((2 ^ 2 : ℕ) : ℂ)) = -Complex.I := by
      rw [show (-2 * Real.pi * Complex.I / ((2 ^ 2 : ℕ) : ℂ)) =
          (-(Real.pi / 2) : ℝ) * Complex.I by push_cast; ring, Complex.exp_mul_I]
      simp
    rw [hL, hR] at hexp
    have him := congr_arg Complex.im hexp
    norm_num at him
  · intro x _ hx; simp [ket_apply, hx]
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

end Papers.arxiv_2104_11396

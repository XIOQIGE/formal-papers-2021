module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. Rabinovich, R. Sengupta, E. Campos, V.
   Akshay, J. Biamonte, "Progress towards analytically optimal angles in quantum approximate
   optimisation", arXiv:2109.11566 (v1), https://arxiv.org/abs/2109.11566, DOI:
   https://doi.org/10.3390/math10152601. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_11566.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fin.Tuple.Basic

import PaperLib.LinearAlgebra.QuantumInformation.Basic
import PaperLib.LinearAlgebra.QuantumInformation.PauliGroup
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Symmetries, Invariance, and Depth Recursion of QAOA State Preparation

This module formalizes Sections 2 and 4.1 of `arXiv:2109.11566v1`
(`QAOA.tex`):
1. Equivalence between maximizing $|g_p(\gamma, \beta)|$ and minimizing the expected energy
   $\langle P^\perp \rangle$ of `targetPerpProjector t` (Eq. (5), `\eqref{equival}`).
2. Remark 1 (`QAOA.tex:L106-113`, Eq. (6), `\eqref{affine}`) affine inversion symmetry
   $(\gamma, \beta) \mapsto (2\pi - \gamma, \pi - \beta)$, proving the exact phase transformation
   $g_p \mapsto (-1)^{np} g_p^*$ and norm invariance, together with an explicit $(n = 1, p = 2)$
   witness clarifying the missing factor $p$ in the exponent of `QAOA.tex:L112`.
3. Proposition 2 (`\label{invar}`, Eq. (7)) and Remark 3 (`QAOA.tex:L133-136`) target independence
   of the depth-$p$ overlap $g_p^{(t)}$ and optimal parameter sets via the unitary involution
   `bitFlipTargetUnitary t`.
4. Angle periodicity ($2\pi$ in $\gamma_k$, $\pi$ up to phase $(-1)^n$ in $\beta_k$) and exact
   domain equivalence between $[0, \pi)^2$, $[0, 2\pi) \times [0, \pi)$, and $\mathbb{R}^2$ for
   $p = 1$.
5. Corrected Section 4.1 depth-$(p+1)$ overlap recursion (Eq. (30), `QAOA.tex:L361-364`), shifting
   only the final mixer angle $\beta_p \mapsto \beta_p + \beta_{p+1}$ for $p \ge 1$ (agreeing with
   `QAOA.tex` at $p = 1$), plus a concrete $(n = 1, p = 2)$ counterexample to shifting all
   $\beta_k$.

## Main declarations

- `Papers.arxiv_2109_11566.expectationValue_targetPerpProjector_qaoaTargetState`,
  `Papers.arxiv_2109_11566.isGlobalOpt_iff_min_perp_energy`:
  equivalence (Eq. (5), `\eqref{equival}`) with minimization of $\langle P^\perp \rangle$.
- `Papers.arxiv_2109_11566.qaoaOverlap_inversion`,
  `Papers.arxiv_2109_11566.norm_qaoaOverlap_inversion`:
  Remark 1 inversion symmetry (Eq. (6), `\eqref{affine}`) and its $(-1)^{np}$ conjugation phase.
- `Papers.arxiv_2109_11566.qaoaOverlap_eq_zeroBitstring`,
  `Papers.arxiv_2109_11566.qaoaOverlap_invar`,
  `Papers.arxiv_2109_11566.isGlobalOpt_iff_zeroBitstring`,
  `Papers.arxiv_2109_11566.isGlobalOptOne_iff_zeroBitstring`,
  `Papers.arxiv_2109_11566.isRestrictedOptOne_iff_zeroBitstring`,
  `Papers.arxiv_2109_11566.isUnrestrictedOptOne_iff_zeroBitstring`:
  Proposition 2 and Remark 3 target independence.
- `Papers.arxiv_2109_11566.isGlobalOptOne_iff_isUnrestrictedOptOne`,
  `Papers.arxiv_2109_11566.isRestrictedOptOne_iff_isGlobalOptOne`,
  `Papers.arxiv_2109_11566.isRestrictedOptOne_iff_isUnrestrictedOptOne`:
  periodicity and single-layer domain equivalences.
- `Papers.arxiv_2109_11566.qaoaOverlap_succ_rec`,
  `Papers.arxiv_2109_11566.qaoaOverlap_two_rec`:
  depth-$(p+1)$ and $p = 2$ overlap recursions (Eq. (30), `QAOA.tex:L361-364`).

## Source correspondence

- `QAOA.tex:L100-104` (Eq. (5), `\eqref{equival}`):
  `expectationValue_targetPerpProjector_qaoaTargetState`, `isGlobalOpt_iff_min_perp_energy`,
  `isGlobalOpt_perp_energy_min_eq`.
- `QAOA.tex:L106-113` (Remark 1, Eq. (6), `\eqref{affine}`): `qaoaOverlap_inversion`,
  `norm_qaoaOverlap_inversion`, `qaoaOverlapOne_inversion`, `norm_qaoaOverlapOne_inversion`,
  `isUnrestrictedOptOne_of_isRestrictedOptOne`, `isRestrictedOptOne_iff_isGlobalOptOne`,
  `qaoaOverlap_inversion_remark1_counterexample`.
- `QAOA.tex:L115-136` (Proposition 2 `\label{invar}`, Eq. (7), and Remark 3):
  `qaoaOverlap_eq_zeroBitstring`, `qaoaOverlap_invar`, `isGlobalOpt_iff_zeroBitstring`,
  `isGlobalOptOne_iff_zeroBitstring`, `isRestrictedOptOne_iff_zeroBitstring`,
  `isUnrestrictedOptOne_iff_zeroBitstring`.
- `QAOA.tex:L360-366` (Eq. (30)): `qaoaOverlap_succ_rec`, `qaoaOverlap_two_rec`,
  `qaoaOverlap_succ_all_shift_counterexample`.

## Formalization Notes

- Remark 1 (`QAOA.tex:L112`) omits the depth factor $p$ in the phase $(-1)^n g_p^*$ (valid for
  odd $p$ or even $n$, false for $n = 1, p = 2$) and cannot narrow $p \ge 2$ searches to
  $[0, \pi)^p \times [0, \pi)^p$; see `qaoaOverlap_inversion` and
  `qaoaOverlap_inversion_remark1_counterexample`.
- The depth-$(p+1)$ recursion (Eq. (30), `QAOA.tex:L361-364`) shifts all $\beta_1, \dots, \beta_p$
  rather than only the outermost layer $\beta_p$; see `qaoaOverlap_succ_rec` and
  `qaoaOverlap_succ_all_shift_counterexample`.
-/

public section

open scoped BigOperators InnerProductSpace
open QuantumInformation

namespace Papers.arxiv_2109_11566

section EnergyEquivalence

variable {n : ℕ}

/-- Every QAOA target overlap satisfies $|g_p^{(t)}(\gamma, \beta)| \le 1$. -/
lemma norm_qaoaOverlap_le_one (t : Fin n → Bool) {p : ℕ} (γ β : Fin p → ℝ) :
    ‖qaoaOverlap t γ β‖ ≤ 1 := by
  rw [qaoaOverlap_def]
  have hcs := norm_inner_le_norm (𝕜 := ℂ) (ket t) (qaoaTargetState t γ β)
  rw [norm_ket, (isNormalizedState_qaoaTargetState t γ β).norm_eq_one, mul_one] at hcs
  exact hcs

/-- For any normalized state $\psi$, $\langle \psi | P^\perp | \psi \rangle =
1 - |\langle t | \psi \rangle|^2$. -/
theorem expectationValue_targetPerpProjector (t : Fin n → Bool) {ψ : QubitSpace n}
    (hψ : IsNormalizedState ψ) :
    expectationValue (targetPerpProjector t) ψ = 1 - ‖⟪ket t, ψ⟫_ℂ‖ ^ 2 := by
  rw [targetPerpProjector_def, expectationValue_sub, hψ.expectationValue_id]
  congr 1
  rw [expectationValue_apply, targetProjector_eq_inner_smul_ket, inner_smul_right,
    inner_ket_right, inner_ket_left]
  have hsq : ψ.ofLp t * starRingEnd ℂ (ψ.ofLp t) = ((‖ψ.ofLp t‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hsq, Complex.ofReal_re]

/-- Exact energy-overlap relation:
$\langle \psi_p | P^\perp | \psi_p \rangle = 1 - |g_p^{(t)}(\gamma, \beta)|^2$. -/
theorem expectationValue_targetPerpProjector_qaoaTargetState (t : Fin n → Bool) {p : ℕ}
    (γ β : Fin p → ℝ) :
    expectationValue (targetPerpProjector t) (qaoaTargetState t γ β) =
      1 - ‖qaoaOverlap t γ β‖ ^ 2 := by
  rw [qaoaOverlap_def]
  exact expectationValue_targetPerpProjector t (isNormalizedState_qaoaTargetState t γ β)

/-- Maximizing $|g_p^{(t)}(\gamma, \beta)|$ over $[0, 2\pi)^p \times [0, \pi)^p$ is equivalent to
minimizing the expected energy $\langle P^\perp \rangle$. -/
theorem isGlobalOpt_iff_min_perp_energy (t : Fin n → Bool) {p : ℕ} (γ β : Fin p → ℝ) :
    IsGlobalOpt t γ β ↔
      (∀ k, γ k ∈ Set.Ico 0 (2 * Real.pi)) ∧
      (∀ k, β k ∈ Set.Ico 0 Real.pi) ∧
      ∀ γ' β' : Fin p → ℝ,
        (∀ k, γ' k ∈ Set.Ico 0 (2 * Real.pi)) →
        (∀ k, β' k ∈ Set.Ico 0 Real.pi) →
        expectationValue (targetPerpProjector t) (qaoaTargetState t γ β) ≤
          expectationValue (targetPerpProjector t) (qaoaTargetState t γ' β') := by
  rw [isGlobalOpt_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro h γ' β' hγ' hβ'
    rw [expectationValue_targetPerpProjector_qaoaTargetState,
      expectationValue_targetPerpProjector_qaoaTargetState]
    have hsq : ‖qaoaOverlap t γ' β'‖ ^ 2 ≤ ‖qaoaOverlap t γ β‖ ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (h γ' β' hγ' hβ')
    linarith
  · intro h γ' β' hγ' hβ'
    have hE := h γ' β' hγ' hβ'
    rw [expectationValue_targetPerpProjector_qaoaTargetState,
      expectationValue_targetPerpProjector_qaoaTargetState] at hE
    have hsq : ‖qaoaOverlap t γ' β'‖ ^ 2 ≤ ‖qaoaOverlap t γ β‖ ^ 2 := by linarith
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- At any global maximizer $(\gamma, \beta)$, the minimum energy of $P^\perp$ equals
$1 - |g_p^{(t)}(\gamma, \beta)|^2$. -/
theorem isGlobalOpt_perp_energy_min_eq (t : Fin n → Bool) {p : ℕ} {γ β : Fin p → ℝ}
    (hopt : IsGlobalOpt t γ β) :
    expectationValue (targetPerpProjector t) (qaoaTargetState t γ β) =
        1 - ‖qaoaOverlap t γ β‖ ^ 2 ∧
      ∀ γ' β' : Fin p → ℝ,
        (∀ k, γ' k ∈ Set.Ico 0 (2 * Real.pi)) →
        (∀ k, β' k ∈ Set.Ico 0 Real.pi) →
        1 - ‖qaoaOverlap t γ β‖ ^ 2 ≤
          expectationValue (targetPerpProjector t) (qaoaTargetState t γ' β') := by
  refine ⟨expectationValue_targetPerpProjector_qaoaTargetState t γ β, fun γ' β' hγ' hβ' ↦ ?_⟩
  rw [← expectationValue_targetPerpProjector_qaoaTargetState t γ β]
  exact ((isGlobalOpt_iff_min_perp_energy t γ β).mp hopt).2.2 γ' β' hγ' hβ'

end EnergyEquivalence

section InversionSymmetry

variable {n : ℕ}

private def conjVec (ψ : QubitSpace n) : QubitSpace n :=
  WithLp.toLp 2 (fun x ↦ starRingEnd ℂ (ψ.ofLp x))

private lemma conjVec_apply (ψ : QubitSpace n) (x : Fin n → Bool) :
    (conjVec ψ).ofLp x = starRingEnd ℂ (ψ.ofLp x) := rfl

private lemma conjVec_smul (c : ℂ) (ψ : QubitSpace n) :
    conjVec (c • ψ) = starRingEnd ℂ c • conjVec ψ := by
  ext x
  simp [conjVec_apply]

private lemma conjVec_plusState : conjVec (plusState n) = plusState n := by
  ext x
  simp [conjVec_apply]

private lemma diagPhaseUnitary_two_pi_sub_conjVec (t : Fin n → Bool) (γ : ℝ) (ψ : QubitSpace n) :
    diagPhaseUnitary (2 * Real.pi - γ) (targetIndicator t) (conjVec ψ) =
      conjVec (diagPhaseUnitary γ (targetIndicator t) ψ) := by
  ext x
  simp only [diagPhaseUnitary_apply, conjVec_apply, map_mul, ← Complex.exp_conj,
    targetIndicator_apply]
  by_cases hxt : x = t
  · subst hxt
    simp only [↓reduceIte, Complex.ofReal_one, mul_one, map_neg, Complex.conj_I,
      Complex.conj_ofReal, neg_neg, map_one]
    congr 1
    rw [show -Complex.I * ((2 * Real.pi - γ : ℝ) : ℂ) =
        -(2 * Real.pi * Complex.I) + Complex.I * (γ : ℂ) by push_cast; ring,
      Complex.exp_add, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one, one_mul]
  · simp [hxt]

private lemma pauliXRotOp_pi_sub_conjVec (β : ℝ) (i : Fin n) (ψ : QubitSpace n) :
    pauliXRotOp (Real.pi - β) i (conjVec ψ) = -conjVec (pauliXRotOp β i ψ) := by
  ext x
  have hcos : Complex.cos ((Real.pi - β : ℝ) : ℂ) = -Complex.cos (β : ℂ) := by
    rw [Complex.ofReal_sub, Complex.cos_pi_sub]
  have hsin : Complex.sin ((Real.pi - β : ℝ) : ℂ) = Complex.sin (β : ℂ) := by
    rw [Complex.ofReal_sub, Complex.sin_pi_sub]
  have hcc : starRingEnd ℂ (Complex.cos (β : ℂ)) = Complex.cos (β : ℂ) := by
    rw [← Complex.ofReal_cos, Complex.conj_ofReal]
  have hcs : starRingEnd ℂ (Complex.sin (β : ℂ)) = Complex.sin (β : ℂ) := by
    rw [← Complex.ofReal_sin, Complex.conj_ofReal]
  simp only [pauliXRotOp_apply, conjVec_apply, PiLp.neg_apply, map_sub, map_mul, hcos, hsin,
    hcc, hcs, Complex.conj_I]
  ring

private lemma qaoaMixerUnitary_pi_sub_conjVec (β : ℝ) (ψ : QubitSpace n) :
    qaoaMixerUnitary (Real.pi - β) (conjVec ψ) =
      ((-1 : ℂ) ^ n) • conjVec (qaoaMixerUnitary β ψ) := by
  suffices h : ∀ (l : List (Fin n)) (φ : QubitSpace n),
      (l.map (fun i ↦ pauliXRotOp (Real.pi - β) i)).foldr LinearMap.comp LinearMap.id
          (conjVec φ) =
        ((-1 : ℂ) ^ l.length) •
          conjVec ((l.map (fun i ↦ pauliXRotOp β i)).foldr LinearMap.comp LinearMap.id φ) by
    simpa [qaoaMixerUnitary_def, List.length_finRange] using h (List.finRange n) ψ
  intro l φ
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, LinearMap.comp_apply, ih, map_smul,
      pauliXRotOp_pi_sub_conjVec, smul_neg, List.length_cons, pow_succ]
    ext x
    simp [conjVec_apply]

private lemma qaoaTargetState_inversion (t : Fin n → Bool) :
    ∀ {p : ℕ} (γ β : Fin p → ℝ),
      qaoaTargetState t (fun k ↦ 2 * Real.pi - γ k) (fun k ↦ Real.pi - β k) =
        ((-1 : ℂ) ^ (n * p)) • conjVec (qaoaTargetState t γ β)
  | 0, _, _ => by
    simp [qaoaTargetState_def, qaoaState_def, conjVec_plusState]
  | p + 1, γ, β => by
    have ih := qaoaTargetState_inversion t (γ ∘ Fin.castSucc) (β ∘ Fin.castSucc)
    simp only [qaoaTargetState_def, qaoaState_def, qaoaUnitary_succ, LinearMap.comp_apply,
      qaoaLayer_apply] at ih ⊢
    have ih_eq : qaoaUnitary (targetIndicator t)
        ((fun k ↦ 2 * Real.pi - γ k) ∘ Fin.castSucc)
        ((fun k ↦ Real.pi - β k) ∘ Fin.castSucc) (plusState n) =
        ((-1 : ℂ) ^ (n * p)) • conjVec (qaoaUnitary (targetIndicator t)
          (γ ∘ Fin.castSucc) (β ∘ Fin.castSucc) (plusState n)) :=
      ih
    rw [ih_eq, map_smul, map_smul, diagPhaseUnitary_two_pi_sub_conjVec,
      qaoaMixerUnitary_pi_sub_conjVec, smul_smul, Nat.mul_succ, pow_add]

/-- Exact depth-$p$ affine inversion identity: under
$(\gamma, \beta) \mapsto (2\pi - \gamma, \pi - \beta)$, the QAOA overlap transforms as
$g_p(2\pi - \gamma, \pi - \beta) = (-1)^{np} g_p(\gamma, \beta)^*$. -/
theorem qaoaOverlap_inversion (t : Fin n → Bool) {p : ℕ} (γ β : Fin p → ℝ) :
    qaoaOverlap t (fun k ↦ 2 * Real.pi - γ k) (fun k ↦ Real.pi - β k) =
      ((-1 : ℂ) ^ (n * p)) * starRingEnd ℂ (qaoaOverlap t γ β) := by
  rw [qaoaOverlap_apply, qaoaTargetState_inversion, PiLp.smul_apply, smul_eq_mul,
    conjVec_apply, qaoaOverlap_apply]

/-- Norm invariance under affine inversion:
$|g_p(2\pi - \gamma, \pi - \beta)| = |g_p(\gamma, \beta)|$. -/
theorem norm_qaoaOverlap_inversion (t : Fin n → Bool) {p : ℕ} (γ β : Fin p → ℝ) :
    ‖qaoaOverlap t (fun k ↦ 2 * Real.pi - γ k) (fun k ↦ Real.pi - β k)‖ =
      ‖qaoaOverlap t γ β‖ := by
  rw [qaoaOverlap_inversion, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    Complex.norm_conj]

/-- Single-layer ($p = 1$) affine inversion identity:
$g_1(2\pi - \gamma, \pi - \beta) = (-1)^n g_1(\gamma, \beta)^*$. -/
theorem qaoaOverlapOne_inversion (t : Fin n → Bool) (γ β : ℝ) :
    qaoaOverlapOne t (2 * Real.pi - γ) (Real.pi - β) =
      ((-1 : ℂ) ^ n) * starRingEnd ℂ (qaoaOverlapOne t γ β) := by
  have h := qaoaOverlap_inversion t (p := 1) ![γ] ![β]
  have h1 : (fun k : Fin 1 ↦ 2 * Real.pi - ![γ] k) = ![2 * Real.pi - γ] := by
    ext k; fin_cases k; rfl
  have h2 : (fun k : Fin 1 ↦ Real.pi - ![β] k) = ![Real.pi - β] := by
    ext k; fin_cases k; rfl
  rw [h1, h2, mul_one] at h
  rw [qaoaOverlapOne_def, qaoaOverlapOne_def]
  exact h

/-- Single-layer norm invariance under affine inversion:
$|g_1(2\pi - \gamma, \pi - \beta)| = |g_1(\gamma, \beta)|$. -/
theorem norm_qaoaOverlapOne_inversion (t : Fin n → Bool) (γ β : ℝ) :
    ‖qaoaOverlapOne t (2 * Real.pi - γ) (Real.pi - β)‖ = ‖qaoaOverlapOne t γ β‖ := by
  rw [qaoaOverlapOne_inversion, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    Complex.norm_conj]

/-- Witness showing that the affine-inversion phase $(-1)^{np} g_p^*$ depends on the circuit depth
$p$ in general: for $n = 1$, $p = 2$, $\gamma = (0, 0)$, and $\beta = (\pi/4, \pi/4)$, the
inverted overlap equals $g_2^* \ne (-1)^1 g_2^*$. -/
theorem qaoaOverlap_inversion_remark1_counterexample :
    let t : Fin 1 → Bool := zeroBitstring
    let γ : Fin 2 → ℝ := fun _ ↦ 0
    let β : Fin 2 → ℝ := fun _ ↦ Real.pi / 4
    qaoaOverlap t (fun k ↦ 2 * Real.pi - γ k) (fun k ↦ Real.pi - β k) ≠
      ((-1 : ℂ) ^ 1) * starRingEnd ℂ (qaoaOverlap t γ β) := by
  intro t γ β
  rw [qaoaOverlap_inversion]
  have hval : qaoaOverlap t γ β =
      (-Complex.I : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) := by
    have hst : qaoaTargetState t γ β = (-Complex.I : ℂ) • plusState 1 := by
      simp only [qaoaTargetState_def, qaoaState_def, qaoaUnitary_succ, qaoaUnitary_zero,
        LinearMap.comp_id, LinearMap.comp_apply, qaoaLayer_apply, Function.comp_apply, γ, β,
        diagPhaseUnitary_zero_left, LinearMap.id_apply]
      rw [qaoaMixerUnitary_plusState, map_smul, qaoaMixerUnitary_plusState, smul_smul,
        ← Complex.exp_add]
      congr 1
      have harg : -Complex.I * ↑(1 : ℕ) * ↑(Real.pi / 4) +
          -Complex.I * ↑(1 : ℕ) * ↑(Real.pi / 4) =
          ((- (Real.pi / 2) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg,
        Complex.ofReal_div, Complex.ofReal_ofNat]
      simp
    rw [qaoaOverlap_apply, hst, PiLp.smul_apply, smul_eq_mul, plusState_apply]
    simp
  rw [hval]
  intro h
  have hne : ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) ≠ 0 := by
    simp only [ne_eq, Complex.ofReal_eq_zero, inv_eq_zero]
    exact ne_of_gt (Real.sqrt_pos.mpr zero_lt_two)
  have hsq : (-1 : ℂ) ^ (1 * 2) * starRingEnd ℂ (-Complex.I * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) =
      Complex.I * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) := by
    simp
  have hsq2 : (-1 : ℂ) ^ 1 * starRingEnd ℂ (-Complex.I * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) =
      -Complex.I * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) := by
    simp
  rw [hsq, hsq2] at h
  have hmul : (Complex.I - -Complex.I) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) = 0 := by
    linear_combination h
  rcases mul_eq_zero.mp hmul with hI | hzero
  · have : (2 : ℂ) * Complex.I = 0 := by linear_combination hI
    simp [Complex.I_ne_zero] at this
  · exact hne hzero

end InversionSymmetry

section TargetInvariance

variable {n : ℕ}

/-- Conjugation invariance of a single QAOA alternating layer:
$U_t \circ U_M(\beta) V_0(\gamma) = U_M(\beta) V_t(\gamma) \circ U_t$. -/
lemma bitFlipTargetUnitary_comp_qaoaLayer (t : Fin n → Bool) (γ β : ℝ) :
    bitFlipTargetUnitary t ∘ₗ qaoaLayer (targetIndicator zeroBitstring) γ β =
      qaoaLayer (targetIndicator t) γ β ∘ₗ bitFlipTargetUnitary t := by
  rw [qaoaLayer_def, qaoaLayer_def]
  have hphase : bitFlipTargetUnitary t ∘ₗ diagPhaseUnitary γ (targetIndicator zeroBitstring) =
      diagPhaseUnitary γ (targetIndicator t) ∘ₗ bitFlipTargetUnitary t := by
    calc bitFlipTargetUnitary t ∘ₗ diagPhaseUnitary γ (targetIndicator zeroBitstring)
        = bitFlipTargetUnitary t ∘ₗ diagPhaseUnitary γ (targetIndicator zeroBitstring) ∘ₗ
            (bitFlipTargetUnitary t ∘ₗ bitFlipTargetUnitary t) := by
          rw [bitFlipTargetUnitary_comp_self, LinearMap.comp_id]
      _ = (bitFlipTargetUnitary t ∘ₗ diagPhaseUnitary γ (targetIndicator zeroBitstring) ∘ₗ
            bitFlipTargetUnitary t) ∘ₗ bitFlipTargetUnitary t := by
          simp only [LinearMap.comp_assoc]
      _ = diagPhaseUnitary γ (targetIndicator t) ∘ₗ bitFlipTargetUnitary t := by
          rw [bitFlipTargetUnitary_conj_diagPhaseUnitary]
  calc bitFlipTargetUnitary t ∘ₗ
        (qaoaMixerUnitary β ∘ₗ diagPhaseUnitary γ (targetIndicator zeroBitstring))
      = (bitFlipTargetUnitary t ∘ₗ qaoaMixerUnitary β) ∘ₗ
          diagPhaseUnitary γ (targetIndicator zeroBitstring) := (LinearMap.comp_assoc _ _ _).symm
    _ = (qaoaMixerUnitary β ∘ₗ bitFlipTargetUnitary t) ∘ₗ
          diagPhaseUnitary γ (targetIndicator zeroBitstring) := by
        rw [bitFlipTargetUnitary_comm_qaoaMixerUnitary]
    _ = qaoaMixerUnitary β ∘ₗ
          (bitFlipTargetUnitary t ∘ₗ diagPhaseUnitary γ (targetIndicator zeroBitstring)) :=
        LinearMap.comp_assoc _ _ _
    _ = qaoaMixerUnitary β ∘ₗ
          (diagPhaseUnitary γ (targetIndicator t) ∘ₗ bitFlipTargetUnitary t) := by rw [hphase]
    _ = (qaoaMixerUnitary β ∘ₗ diagPhaseUnitary γ (targetIndicator t)) ∘ₗ
          bitFlipTargetUnitary t := (LinearMap.comp_assoc _ _ _).symm

/-- Conjugation invariance of the depth-$p$ QAOA circuit unitary:
$U_t \circ U_p^{(0^n)}(\gamma, \beta) = U_p^{(t)}(\gamma, \beta) \circ U_t$. -/
lemma bitFlipTargetUnitary_comp_qaoaUnitary (t : Fin n → Bool) :
    ∀ {p : ℕ} (γ β : Fin p → ℝ),
      bitFlipTargetUnitary t ∘ₗ qaoaUnitary (targetIndicator zeroBitstring) γ β =
        qaoaUnitary (targetIndicator t) γ β ∘ₗ bitFlipTargetUnitary t
  | 0, _, _ => by simp
  | p + 1, γ, β => by
    have ih := bitFlipTargetUnitary_comp_qaoaUnitary t (γ ∘ Fin.castSucc) (β ∘ Fin.castSucc)
    rw [qaoaUnitary_succ, qaoaUnitary_succ]
    calc bitFlipTargetUnitary t ∘ₗ (qaoaLayer _ _ _ ∘ₗ qaoaUnitary _ _ _)
        = (bitFlipTargetUnitary t ∘ₗ qaoaLayer _ _ _) ∘ₗ qaoaUnitary _ _ _ :=
          (LinearMap.comp_assoc _ _ _).symm
      _ = (qaoaLayer _ _ _ ∘ₗ bitFlipTargetUnitary t) ∘ₗ qaoaUnitary _ _ _ := by
          rw [bitFlipTargetUnitary_comp_qaoaLayer]
      _ = qaoaLayer _ _ _ ∘ₗ (bitFlipTargetUnitary t ∘ₗ qaoaUnitary _ _ _) :=
          LinearMap.comp_assoc _ _ _
      _ = qaoaLayer _ _ _ ∘ₗ (qaoaUnitary _ _ _ ∘ₗ bitFlipTargetUnitary t) := by rw [ih]
      _ = (qaoaLayer _ _ _ ∘ₗ qaoaUnitary _ _ _) ∘ₗ bitFlipTargetUnitary t :=
          (LinearMap.comp_assoc _ _ _).symm

/-- `bitFlipTargetUnitary t` maps the $|0^n\rangle$-target QAOA state to the $|t\rangle$-target
QAOA state. -/
lemma bitFlipTargetUnitary_qaoaTargetState (t : Fin n → Bool) {p : ℕ} (γ β : Fin p → ℝ) :
    bitFlipTargetUnitary t (qaoaTargetState zeroBitstring γ β) = qaoaTargetState t γ β := by
  have h := LinearMap.congr_fun (bitFlipTargetUnitary_comp_qaoaUnitary t γ β) (plusState n)
  simpa [qaoaTargetState_def, qaoaState_def] using h

/-- Target independence of the depth-$p$ QAOA overlap: $g_p^{(t)}(\gamma, \beta)$ coincides with
$g_p^{(0^n)}(\gamma, \beta)$ for every target bitstring $t$. -/
theorem qaoaOverlap_eq_zeroBitstring (t : Fin n → Bool) {p : ℕ} (γ β : Fin p → ℝ) :
    qaoaOverlap t γ β = qaoaOverlap (zeroBitstring (n := n)) γ β := by
  rw [qaoaOverlap_def, qaoaOverlap_def, ← bitFlipTargetUnitary_ket_zero t,
    ← bitFlipTargetUnitary_qaoaTargetState t γ β, (isSymmetric_bitFlipTargetUnitary t) _ _]
  have hsq : bitFlipTargetUnitary t (bitFlipTargetUnitary t (qaoaTargetState zeroBitstring γ β)) =
      qaoaTargetState zeroBitstring γ β := by
    rw [← LinearMap.comp_apply, bitFlipTargetUnitary_comp_self, LinearMap.id_apply]
  rw [hsq]

/-- Target independence of the depth-$p$ QAOA overlap across arbitrary target bitstrings $t_1,
t_2$. -/
theorem qaoaOverlap_invar (t₁ t₂ : Fin n → Bool) {p : ℕ} (γ β : Fin p → ℝ) :
    qaoaOverlap t₁ γ β = qaoaOverlap t₂ γ β := by
  rw [qaoaOverlap_eq_zeroBitstring t₁, qaoaOverlap_eq_zeroBitstring t₂]

/-- Target independence of the single-layer QAOA overlap $g_1^{(t)}(\gamma, \beta)$. -/
theorem qaoaOverlapOne_eq_zeroBitstring (t : Fin n → Bool) (γ β : ℝ) :
    qaoaOverlapOne t γ β = qaoaOverlapOne (zeroBitstring (n := n)) γ β := by
  rw [qaoaOverlapOne_def, qaoaOverlapOne_def]
  exact qaoaOverlap_eq_zeroBitstring t ![γ] ![β]

/-- Target independence of single-layer QAOA overlap across arbitrary targets $t_1, t_2$. -/
theorem qaoaOverlapOne_invar (t₁ t₂ : Fin n → Bool) (γ β : ℝ) :
    qaoaOverlapOne t₁ γ β = qaoaOverlapOne t₂ γ β := by
  rw [qaoaOverlapOne_def, qaoaOverlapOne_def]
  exact qaoaOverlap_invar t₁ t₂ ![γ] ![β]

/-- Depth-$p$ global optimality is independent of the target bitstring. -/
theorem isGlobalOpt_iff_zeroBitstring (t : Fin n → Bool) {p : ℕ} (γ β : Fin p → ℝ) :
    IsGlobalOpt t γ β ↔ IsGlobalOpt (zeroBitstring (n := n)) γ β := by
  simp only [isGlobalOpt_iff, qaoaOverlap_eq_zeroBitstring]

/-- Single-layer global optimality on $[0, 2\pi) \times [0, \pi)$ is target independent. -/
theorem isGlobalOptOne_iff_zeroBitstring (t : Fin n → Bool) (γ β : ℝ) :
    IsGlobalOptOne t γ β ↔ IsGlobalOptOne (zeroBitstring (n := n)) γ β := by
  simp only [isGlobalOptOne_iff, qaoaOverlapOne_eq_zeroBitstring]

/-- Single-layer restricted optimality on $[0, \pi) \times [0, \pi)$ is target independent. -/
theorem isRestrictedOptOne_iff_zeroBitstring (t : Fin n → Bool) (γ β : ℝ) :
    IsRestrictedOptOne t γ β ↔ IsRestrictedOptOne (zeroBitstring (n := n)) γ β := by
  simp only [isRestrictedOptOne_iff, qaoaOverlapOne_eq_zeroBitstring]

/-- Unrestricted single-layer optimality on $\mathbb{R}^2$ is target independent. -/
theorem isUnrestrictedOptOne_iff_zeroBitstring (t : Fin n → Bool) (γ β : ℝ) :
    IsUnrestrictedOptOne t γ β ↔ IsUnrestrictedOptOne (zeroBitstring (n := n)) γ β := by
  simp only [isUnrestrictedOptOne_iff, qaoaOverlapOne_eq_zeroBitstring]

end TargetInvariance

section PeriodicityAndDomainReduction

variable {n : ℕ}

/-- The target phase unitary is $2\pi$-periodic in $\gamma$. -/
lemma diagPhaseUnitary_targetIndicator_add_two_pi_mul_int (t : Fin n → Bool) (γ : ℝ) (k : ℤ) :
    diagPhaseUnitary (γ + (k : ℝ) * (2 * Real.pi)) (targetIndicator t) =
      diagPhaseUnitary γ (targetIndicator t) := by
  ext ψ x
  simp only [diagPhaseUnitary_apply, targetIndicator_apply]
  by_cases hxt : x = t
  · subst hxt
    simp only [↓reduceIte, Complex.ofReal_one, mul_one]
    congr 1
    have hsplit : -Complex.I * ((γ + (k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) =
        (-Complex.I * (γ : ℂ)) + ((-k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  · simp [hxt]

/-- Shifting a single-qubit Pauli-$X$ rotation by $\pi$ negates the operator. -/
lemma pauliXRotOp_add_pi (β : ℝ) (i : Fin n) :
    pauliXRotOp (β + Real.pi) i = -pauliXRotOp β i := by
  ext ψ x
  have hcos : Complex.cos ((β + Real.pi : ℝ) : ℂ) = -Complex.cos (β : ℂ) := by
    rw [Complex.ofReal_add, Complex.cos_add_pi]
  have hsin : Complex.sin ((β + Real.pi : ℝ) : ℂ) = -Complex.sin (β : ℂ) := by
    rw [Complex.ofReal_add, Complex.sin_add_pi]
  simp only [pauliXRotOp_apply, LinearMap.neg_apply, PiLp.neg_apply, hcos, hsin]
  ring

/-- Shifting the multi-qubit mixer unitary by $\pi$ multiplies it by $(-1)^n$. -/
lemma qaoaMixerUnitary_add_pi (β : ℝ) :
    qaoaMixerUnitary (n := n) (β + Real.pi) = ((-1 : ℂ) ^ n) • qaoaMixerUnitary β := by
  suffices h : ∀ l : List (Fin n),
      (l.map (fun i ↦ pauliXRotOp (β + Real.pi) i)).foldr LinearMap.comp LinearMap.id =
        ((-1 : ℂ) ^ l.length) •
          (l.map (fun i ↦ pauliXRotOp β i)).foldr LinearMap.comp LinearMap.id by
    simpa [qaoaMixerUnitary_def, List.length_finRange] using h (List.finRange n)
  intro l
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons, List.foldr_cons, ih, pauliXRotOp_add_pi, LinearMap.neg_comp,
      LinearMap.comp_smul, List.length_cons, pow_succ, mul_neg, mul_one, neg_smul,
      List.map_cons, List.foldr_cons]

/-- Shifting the multi-qubit mixer unitary by $k\pi$ multiplies it by $((-1)^n)^k$. -/
lemma qaoaMixerUnitary_add_int_mul_pi (β : ℝ) (k : ℤ) :
    qaoaMixerUnitary (n := n) (β + (k : ℝ) * Real.pi) =
      (((-1 : ℂ) ^ n) ^ k) • qaoaMixerUnitary β := by
  have hnat : ∀ m : ℕ, ∀ α : ℝ,
      qaoaMixerUnitary (n := n) (α + (m : ℝ) * Real.pi) =
        ((-1 : ℂ) ^ n) ^ m • qaoaMixerUnitary α := by
    intro m
    induction m with
    | zero => intro α; simp
    | succ m ih =>
      intro α
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, qaoaMixerUnitary_add_pi, ih α, smul_smul,
        pow_succ']
  cases k with
  | ofNat m => simpa using hnat m β
  | negSucc m =>
    have hshift : qaoaMixerUnitary (n := n) β =
        ((-1 : ℂ) ^ n) ^ (m + 1) •
          qaoaMixerUnitary (β + ((Int.negSucc m : ℤ) : ℝ) * Real.pi) := by
      have hm := hnat (m + 1) (β + ((Int.negSucc m : ℤ) : ℝ) * Real.pi)
      have harg : β + ((Int.negSucc m : ℤ) : ℝ) * Real.pi + ((m + 1 : ℕ) : ℝ) * Real.pi = β := by
        rw [Int.cast_negSucc]
        push_cast
        ring
      rw [harg] at hm
      exact hm
    have hunit : ((-1 : ℂ) ^ n) ^ (m + 1) * (((-1 : ℂ) ^ n) ^ (Int.negSucc m)) = 1 := by
      rw [Int.negSucc_eq, zpow_neg, ← Nat.cast_add_one, zpow_natCast]
      exact mul_inv_cancel₀ (pow_ne_zero _ (pow_ne_zero n (neg_ne_zero.mpr one_ne_zero)))
    have hunit2 : (((-1 : ℂ) ^ n) ^ (Int.negSucc m)) * ((-1 : ℂ) ^ n) ^ (m + 1) = 1 := by
      rw [mul_comm]; exact hunit
    calc qaoaMixerUnitary (n := n) (β + ((Int.negSucc m : ℤ) : ℝ) * Real.pi)
        = (1 : ℂ) • qaoaMixerUnitary (β + ((Int.negSucc m : ℤ) : ℝ) * Real.pi) := by rw [one_smul]
      _ = (((-1 : ℂ) ^ n) ^ (Int.negSucc m) * ((-1 : ℂ) ^ n) ^ (m + 1)) •
            qaoaMixerUnitary (β + ((Int.negSucc m : ℤ) : ℝ) * Real.pi) := by rw [hunit2]
      _ = ((-1 : ℂ) ^ n) ^ (Int.negSucc m) • qaoaMixerUnitary β := by rw [← smul_smul, ← hshift]

private lemma qaoaTargetState_shift_periods (t : Fin n → Bool) :
    ∀ {p : ℕ} (γ β : Fin p → ℝ) (k l : Fin p → ℤ),
      qaoaTargetState t (fun j ↦ γ j + (k j : ℝ) * (2 * Real.pi))
          (fun j ↦ β j + (l j : ℝ) * Real.pi) =
        (∏ j : Fin p, ((-1 : ℂ) ^ n) ^ (l j)) • qaoaTargetState t γ β
  | 0, _, _, _, _ => by simp [qaoaTargetState_def, qaoaState_def]
  | p + 1, γ, β, k, l => by
    have ih := qaoaTargetState_shift_periods t (γ ∘ Fin.castSucc) (β ∘ Fin.castSucc)
      (k ∘ Fin.castSucc) (l ∘ Fin.castSucc)
    simp only [qaoaTargetState_def, qaoaState_def, qaoaUnitary_succ, LinearMap.comp_apply,
      qaoaLayer_apply] at ih ⊢
    have ih_eq : qaoaUnitary (targetIndicator t)
        ((fun j ↦ γ j + (k j : ℝ) * (2 * Real.pi)) ∘ Fin.castSucc)
        ((fun j ↦ β j + (l j : ℝ) * Real.pi) ∘ Fin.castSucc) (plusState n) =
        (∏ j : Fin p, ((-1 : ℂ) ^ n) ^ (l ∘ Fin.castSucc) j) •
          qaoaUnitary (targetIndicator t) (γ ∘ Fin.castSucc) (β ∘ Fin.castSucc) (plusState n) :=
      ih
    rw [ih_eq, map_smul, map_smul, diagPhaseUnitary_targetIndicator_add_two_pi_mul_int,
      qaoaMixerUnitary_add_int_mul_pi, LinearMap.smul_apply, smul_smul, Fin.prod_univ_castSucc]
    rfl

/-- Norm invariance of the depth-$p$ QAOA overlap under $2\pi$-shifts in $\gamma_j$ and
$\pi$-shifts in $\beta_j$. -/
theorem norm_qaoaOverlap_shift_periods (t : Fin n → Bool) {p : ℕ} (γ β : Fin p → ℝ)
    (k l : Fin p → ℤ) :
    ‖qaoaOverlap t (fun j ↦ γ j + (k j : ℝ) * (2 * Real.pi))
        (fun j ↦ β j + (l j : ℝ) * Real.pi)‖ =
      ‖qaoaOverlap t γ β‖ := by
  rw [qaoaOverlap_apply, qaoaTargetState_shift_periods, PiLp.smul_apply, smul_eq_mul,
    qaoaOverlap_apply, norm_mul, norm_prod]
  have hunit : (∏ j : Fin p, ‖((-1 : ℂ) ^ n) ^ (l j)‖) = 1 := by
    refine Finset.prod_eq_one fun j _ ↦ ?_
    rw [norm_zpow, norm_pow, norm_neg, norm_one, one_pow, one_zpow]
  rw [hunit, one_mul]

/-- Single-layer norm invariance under $2\pi$-shifts in $\gamma$ and $\pi$-shifts in $\beta$. -/
theorem norm_qaoaOverlapOne_shift_periods (t : Fin n → Bool) (γ β : ℝ) (k l : ℤ) :
    ‖qaoaOverlapOne t (γ + (k : ℝ) * (2 * Real.pi)) (β + (l : ℝ) * Real.pi)‖ =
      ‖qaoaOverlapOne t γ β‖ := by
  have h := norm_qaoaOverlap_shift_periods t (p := 1) ![γ] ![β] ![k] ![l]
  have h1 : (fun j : Fin 1 ↦ ![γ] j + (![k] j : ℝ) * (2 * Real.pi)) =
      ![γ + (k : ℝ) * (2 * Real.pi)] := by ext j; fin_cases j; rfl
  have h2 : (fun j : Fin 1 ↦ ![β] j + (![l] j : ℝ) * Real.pi) =
      ![β + (l : ℝ) * Real.pi] := by ext j; fin_cases j; rfl
  rw [h1, h2] at h
  rw [qaoaOverlapOne_def, qaoaOverlapOne_def]
  exact h

private lemma reduce_period (x P : ℝ) (hP : 0 < P) :
    ∃ (y : ℝ) (k : ℤ), y ∈ Set.Ico 0 P ∧ x = y + (k : ℝ) * P := by
  refine ⟨x - (⌊x / P⌋ : ℝ) * P, ⌊x / P⌋, ⟨?_, ?_⟩, by ring⟩
  · have hle := Int.floor_le (x / P)
    nlinarith [mul_le_mul_of_nonneg_right hle hP.le, div_mul_cancel₀ x hP.ne']
  · have hlt := Int.lt_floor_add_one (x / P)
    nlinarith [mul_lt_mul_of_pos_right hlt hP, div_mul_cancel₀ x hP.ne']

/-- Every single-layer global optimizer on $[0, 2\pi) \times [0, \pi)$ is an unrestricted global
optimizer on $\mathbb{R}^2$. -/
theorem isGlobalOptOne_iff_isUnrestrictedOptOne {t : Fin n → Bool} {γ β : ℝ}
    (hγ : γ ∈ Set.Ico 0 (2 * Real.pi)) (hβ : β ∈ Set.Ico 0 Real.pi) :
    IsGlobalOptOne t γ β ↔ IsUnrestrictedOptOne t γ β := by
  rw [isGlobalOptOne_iff, isUnrestrictedOptOne_iff]
  constructor
  · rintro ⟨_, _, hmax⟩ γ' β'
    obtain ⟨γ₀, k, hγ₀, hγ_eq⟩ := reduce_period γ' (2 * Real.pi) (by positivity)
    obtain ⟨β₀, l, hβ₀, hβ_eq⟩ := reduce_period β' Real.pi Real.pi_pos
    rw [hγ_eq, hβ_eq, norm_qaoaOverlapOne_shift_periods]
    exact hmax γ₀ hγ₀ β₀ hβ₀
  · intro hmax
    exact ⟨hγ, hβ, fun γ' _ β' _ ↦ hmax γ' β'⟩

private lemma continuous_foldr_pauliXRotOp :
    ∀ (l : List (Fin n)) (ψ : ℝ × ℝ → QubitSpace n),
      (∀ x, Continuous (fun p : ℝ × ℝ ↦ (ψ p).ofLp x)) →
      ∀ x, Continuous (fun p : ℝ × ℝ ↦
        ((l.map (fun i ↦ pauliXRotOp p.2 i)).foldr LinearMap.comp LinearMap.id (ψ p)).ofLp x)
  | [], _, hψ, x => by simpa using hψ x
  | i :: l, ψ, hψ, x => by
    have ih := continuous_foldr_pauliXRotOp l ψ hψ
    simp only [List.map_cons, List.foldr_cons, LinearMap.comp_apply, pauliXRotOp_apply]
    have hcos : Continuous (fun p : ℝ × ℝ ↦ Complex.cos (p.2 : ℂ)) :=
      Complex.continuous_cos.comp (Complex.continuous_ofReal.comp continuous_snd)
    have hsin : Continuous (fun p : ℝ × ℝ ↦ Complex.sin (p.2 : ℂ)) :=
      Complex.continuous_sin.comp (Complex.continuous_ofReal.comp continuous_snd)
    exact (hcos.mul (ih x)).sub ((continuous_const.mul hsin).mul (ih (bitFlip i x)))

/-- The single-layer QAOA overlap $(\gamma, \beta) \mapsto g_1^{(t)}(\gamma, \beta)$ is
continuous on $\mathbb{R}^2$. -/
lemma continuous_qaoaOverlapOne (t : Fin n → Bool) :
    Continuous (fun p : ℝ × ℝ ↦ qaoaOverlapOne t p.1 p.2) := by
  have hdiag : ∀ x : Fin n → Bool, Continuous (fun p : ℝ × ℝ ↦
      (diagPhaseUnitary p.1 (targetIndicator t) (plusState n)).ofLp x) := by
    intro x
    simp only [diagPhaseUnitary_apply]
    refine Continuous.mul ?_ continuous_const
    refine Complex.continuous_exp.comp ?_
    exact (continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst)).mul
      continuous_const
  have hmix := continuous_foldr_pauliXRotOp (List.finRange n)
    (fun p ↦ diagPhaseUnitary p.1 (targetIndicator t) (plusState n)) hdiag t
  refine hmix.congr fun p ↦ ?_
  rw [qaoaOverlapOne_eq_inner, inner_ket_left, qaoaMixerUnitary_def]

/-- Every $(\gamma, \beta) \in \mathbb{R}^2$ has a norm-equivalent representative inside the
inversion-reduced square $[0, \pi] \times [0, \pi)$. -/
theorem exists_reduced_pair_of_real (t : Fin n → Bool) (γ' β' : ℝ) :
    ∃ γ₀ ∈ Set.Icc 0 Real.pi, ∃ β₀ ∈ Set.Ico 0 Real.pi,
      ‖qaoaOverlapOne t γ' β'‖ = ‖qaoaOverlapOne t γ₀ β₀‖ := by
  obtain ⟨γ₁, k, hγ₁, hγ_eq⟩ := reduce_period γ' (2 * Real.pi) (by positivity)
  obtain ⟨β₁, l, hβ₁, hβ_eq⟩ := reduce_period β' Real.pi Real.pi_pos
  have hnorm1 : ‖qaoaOverlapOne t γ' β'‖ = ‖qaoaOverlapOne t γ₁ β₁‖ := by
    rw [hγ_eq, hβ_eq, norm_qaoaOverlapOne_shift_periods]
  by_cases hle : γ₁ ≤ Real.pi
  · exact ⟨γ₁, ⟨hγ₁.1, hle⟩, β₁, hβ₁, hnorm1⟩
  · have hlt : Real.pi < γ₁ := lt_of_not_ge hle
    have hγ₀ : 2 * Real.pi - γ₁ ∈ Set.Icc 0 Real.pi := ⟨by linarith [hγ₁.2], by linarith⟩
    by_cases hβz : β₁ = 0
    · refine ⟨2 * Real.pi - γ₁, hγ₀, 0, ⟨le_rfl, Real.pi_pos⟩, ?_⟩
      rw [hnorm1, ← norm_qaoaOverlapOne_inversion t γ₁ β₁, hβz, sub_zero]
      have hshift : (0 : ℝ) + (1 : ℤ) * Real.pi = Real.pi := by norm_num
      simpa [hshift] using norm_qaoaOverlapOne_shift_periods t (2 * Real.pi - γ₁) 0 0 1
    · have hβpos : 0 < β₁ := lt_of_le_of_ne hβ₁.1 (Ne.symm hβz)
      refine ⟨2 * Real.pi - γ₁, hγ₀, Real.pi - β₁, ⟨by linarith [hβ₁.2], by linarith⟩, ?_⟩
      rw [hnorm1, norm_qaoaOverlapOne_inversion]

/-- A restricted maximizer on $[0, \pi) \times [0, \pi)$ is automatically an unrestricted global
maximizer on all of $\mathbb{R}^2$. -/
theorem isUnrestrictedOptOne_of_isRestrictedOptOne {t : Fin n → Bool} {γ β : ℝ}
    (hopt : IsRestrictedOptOne t γ β) : IsUnrestrictedOptOne t γ β := by
  rw [isRestrictedOptOne_iff] at hopt
  obtain ⟨_, _, hmax⟩ := hopt
  have hclosed : ∀ γ' ∈ Set.Icc 0 Real.pi, ∀ β' ∈ Set.Icc 0 Real.pi,
      ‖qaoaOverlapOne t γ' β'‖ ≤ ‖qaoaOverlapOne t γ β‖ := by
    intro γ' hγ' β' hβ'
    let a : ℕ → ℝ := fun k ↦ min γ' (Real.pi - 1 / ((k : ℝ) + 1))
    let b : ℕ → ℝ := fun k ↦ min β' (Real.pi - 1 / ((k : ℝ) + 1))
    have hlim_seq : Filter.Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) Filter.atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have ha_lim : Filter.Tendsto a Filter.atTop (nhds γ') := by
      have ht : Filter.Tendsto (fun k : ℕ ↦ Real.pi - 1 / ((k : ℝ) + 1))
          Filter.atTop (nhds Real.pi) := by
        simpa using tendsto_const_nhds.sub hlim_seq
      have hm := (tendsto_const_nhds (x := γ')).min ht
      rw [min_eq_left hγ'.2] at hm
      exact hm
    have hb_lim : Filter.Tendsto b Filter.atTop (nhds β') := by
      have ht : Filter.Tendsto (fun k : ℕ ↦ Real.pi - 1 / ((k : ℝ) + 1))
          Filter.atTop (nhds Real.pi) := by
        simpa using tendsto_const_nhds.sub hlim_seq
      have hm := (tendsto_const_nhds (x := β')).min ht
      rw [min_eq_left hβ'.2] at hm
      exact hm
    have hle_seq : ∀ k : ℕ, ‖qaoaOverlapOne t (a k) (b k)‖ ≤ ‖qaoaOverlapOne t γ β‖ := by
      intro k
      have hk_pos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      have hk_le : 1 / ((k : ℝ) + 1) ≤ 1 := div_le_self zero_le_one (by linarith)
      have hpi_sub_pos : 0 < Real.pi - 1 / ((k : ℝ) + 1) := by linarith [Real.pi_gt_three]
      have ha_mem : a k ∈ Set.Ico 0 Real.pi :=
        ⟨le_min hγ'.1 hpi_sub_pos.le, lt_of_le_of_lt (min_le_right _ _) (by linarith)⟩
      have hb_mem : b k ∈ Set.Ico 0 Real.pi :=
        ⟨le_min hβ'.1 hpi_sub_pos.le, lt_of_le_of_lt (min_le_right _ _) (by linarith)⟩
      exact hmax (a k) ha_mem (b k) hb_mem
    have hcont : Continuous (fun p : ℝ × ℝ ↦ ‖qaoaOverlapOne t p.1 p.2‖) :=
      continuous_norm.comp (continuous_qaoaOverlapOne t)
    have htend : Filter.Tendsto (fun k : ℕ ↦ ‖qaoaOverlapOne t (a k) (b k)‖)
        Filter.atTop (nhds ‖qaoaOverlapOne t γ' β'‖) :=
      (hcont.tendsto (γ', β')).comp (ha_lim.prodMk_nhds hb_lim)
    exact le_of_tendsto htend (Filter.Eventually.of_forall hle_seq)
  rw [isUnrestrictedOptOne_iff]
  intro γ' β'
  obtain ⟨γ₀, hγ₀, β₀, hβ₀, heq⟩ := exists_reduced_pair_of_real t γ' β'
  rw [heq]
  exact hclosed γ₀ hγ₀ β₀ ⟨hβ₀.1, hβ₀.2.le⟩

/-- On $[0, \pi) \times [0, \pi)$, restricted optimality coincides with unrestricted global
optimality on $\mathbb{R}^2$. -/
theorem isRestrictedOptOne_iff_isUnrestrictedOptOne {t : Fin n → Bool} {γ β : ℝ}
    (hγ : γ ∈ Set.Ico 0 Real.pi) (hβ : β ∈ Set.Ico 0 Real.pi) :
    IsRestrictedOptOne t γ β ↔ IsUnrestrictedOptOne t γ β := by
  refine ⟨isUnrestrictedOptOne_of_isRestrictedOptOne, fun h ↦ ?_⟩
  rw [isRestrictedOptOne_iff]
  exact ⟨hγ, hβ, fun γ' _ β' _ ↦ (isUnrestrictedOptOne_iff t γ β).mp h γ' β'⟩

/-- On $[0, \pi) \times [0, \pi)$, restricted optimality coincides with global optimality on
$[0, 2\pi) \times [0, \pi)$. -/
theorem isRestrictedOptOne_iff_isGlobalOptOne {t : Fin n → Bool} {γ β : ℝ}
    (hγ : γ ∈ Set.Ico 0 Real.pi) (hβ : β ∈ Set.Ico 0 Real.pi) :
    IsRestrictedOptOne t γ β ↔ IsGlobalOptOne t γ β := by
  have hγ2 : γ ∈ Set.Ico 0 (2 * Real.pi) := ⟨hγ.1, lt_trans hγ.2 (by linarith [Real.pi_pos])⟩
  rw [isRestrictedOptOne_iff_isUnrestrictedOptOne hγ hβ,
    isGlobalOptOne_iff_isUnrestrictedOptOne hγ2 hβ]

end PeriodicityAndDomainReduction

section DepthRecursion

variable {n : ℕ}

private lemma update_last_comp_castSucc {m : ℕ} (β : Fin (m + 1) → ℝ) (v : ℝ) :
    (Function.update β (Fin.last m) v) ∘ Fin.castSucc = β ∘ Fin.castSucc := by
  ext i
  exact Function.update_of_ne (Fin.castSucc_lt_last i).ne v β

/-- Exact depth-$(p+1)$ overlap recursion for $p = m + 1 \ge 1$:
$g_{p+1}(\gamma, \beta, \gamma', \beta') = g_p(\gamma, \tilde{\beta}) +
g_p(\gamma, \beta)\cos^n(\beta')(e^{-i\gamma'} - 1)$, where $\tilde{\beta}$ shifts only the
outermost mixer angle $\beta_p \mapsto \beta_p + \beta'$ rather than all $\beta_1, \dots,
\beta_p$. -/
theorem qaoaOverlap_succ_rec (t : Fin n → Bool) {m : ℕ} (γ β : Fin (m + 1) → ℝ) (γ' β' : ℝ) :
    qaoaOverlap t (Fin.snoc γ γ') (Fin.snoc β β') =
      qaoaOverlap t γ (Function.update β (Fin.last m) (β (Fin.last m) + β')) +
        qaoaOverlap t γ β * ((Complex.cos β') ^ n * (Complex.exp (-Complex.I * γ') - 1)) := by
  have hstep : qaoaTargetState t (Fin.snoc γ γ') (Fin.snoc β β') =
      qaoaMixerUnitary β' (diagPhaseUnitary γ' (targetIndicator t) (qaoaTargetState t γ β)) := by
    simp only [qaoaTargetState_def, qaoaState_def, qaoaUnitary_succ, LinearMap.comp_apply,
      qaoaLayer_apply, Fin.snoc_last, Fin.snoc_comp_castSucc]
  have hshift : qaoaMixerUnitary β' (qaoaTargetState t γ β) =
      qaoaTargetState t γ (Function.update β (Fin.last m) (β (Fin.last m) + β')) := by
    simp only [qaoaTargetState_def, qaoaState_def, qaoaUnitary_succ, LinearMap.comp_apply,
      qaoaLayer_apply]
    rw [← LinearMap.comp_apply (qaoaMixerUnitary β'), ← qaoaMixerUnitary_add, add_comm β',
      Function.update_self, update_last_comp_castSucc]
  rw [qaoaOverlap_def, hstep, diagPhaseUnitary_targetIndicator_eq, LinearMap.add_apply,
    LinearMap.id_apply, LinearMap.smul_apply, map_add, map_smul, hshift,
    targetProjector_eq_inner_smul_ket, map_smul, inner_add_right, inner_smul_right,
    inner_smul_right, inner_ket_qaoaMixerUnitary_self, ← qaoaOverlap_def, ← qaoaOverlap_def]
  ring

/-- Two-layer specialization ($p = 1 \to 2$) of the depth-$(p+1)$ overlap recursion:
$g_2(\gamma_1, \beta_1, \gamma_2, \beta_2) = g_1(\gamma_1, \beta_1 + \beta_2) +
g_1(\gamma_1, \beta_1)\cos^n(\beta_2)(e^{-i\gamma_2} - 1)$. -/
theorem qaoaOverlap_two_rec (t : Fin n → Bool) (γ₁ β₁ γ₂ β₂ : ℝ) :
    qaoaOverlap t ![γ₁, γ₂] ![β₁, β₂] =
      qaoaOverlapOne t γ₁ (β₁ + β₂) +
        qaoaOverlapOne t γ₁ β₁ *
          ((Complex.cos β₂) ^ n * (Complex.exp (-Complex.I * γ₂) - 1)) := by
  have h1 : Fin.snoc ![γ₁] γ₂ = ![γ₁, γ₂] := by ext i; fin_cases i <;> rfl
  have h2 : Fin.snoc ![β₁] β₂ = ![β₁, β₂] := by ext i; fin_cases i <;> rfl
  have h3 : Function.update ![β₁] (Fin.last 0) (![β₁] (Fin.last 0) + β₂) = ![β₁ + β₂] := by
    ext i; fin_cases i; simp
  have hrec := qaoaOverlap_succ_rec t ![γ₁] ![β₁] γ₂ β₂
  rw [h1, h2, h3] at hrec
  simpa [qaoaOverlapOne_def] using hrec

/-- Witness showing that shifting all mixer coordinates $\beta_1, \dots, \beta_p$ by $\beta_{p+1}$
fails for $n = 1, p = 2$: at $\gamma = (\pi/2, \pi/2)$, $\beta = (\pi/4, 0)$, $\gamma_3 = 0$,
$\beta_3 = \pi/2$, the overlap $g_3$ vanishes while shifting both $\beta_1$ and $\beta_2$ yields
$i \ne 0$. -/
theorem qaoaOverlap_succ_all_shift_counterexample :
    let t : Fin 1 → Bool := zeroBitstring
    let γ : Fin 2 → ℝ := ![Real.pi / 2, Real.pi / 2]
    let β : Fin 2 → ℝ := ![Real.pi / 4, 0]
    let γ' : ℝ := 0
    let β' : ℝ := Real.pi / 2
    qaoaOverlap t (Fin.snoc γ γ') (Fin.snoc β β') ≠
      qaoaOverlap t γ (fun k ↦ β k + β') +
        qaoaOverlap t γ β * ((Complex.cos β') ^ 1 * (Complex.exp (-Complex.I * γ') - 1)) := by
  intro t γ β γ' β'
  have heq_sin : Complex.sin ((Real.pi / 4 : ℝ) : ℂ) = Complex.cos ((Real.pi / 4 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_sin, ← Complex.ofReal_cos, Real.sin_pi_div_four, Real.cos_pi_div_four]
  have hsq2_r : Real.cos (Real.pi / 4) * (Real.sqrt 2)⁻¹ = 1 / 2 := by
    rw [Real.cos_pi_div_four, div_mul_eq_mul_div,
      mul_inv_cancel₀ (Real.sqrt_pos.mpr zero_lt_two).ne', one_div]
  have hsq2 : Complex.cos ((Real.pi / 4 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) = (1 / 2 : ℂ) := by
    rw [← Complex.ofReal_cos, ← Complex.ofReal_inv, ← Complex.ofReal_mul, hsq2_r]
    norm_num
  have hpi2_exp : Complex.exp (-Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = -Complex.I := by
    rw [show -Complex.I * ((Real.pi / 2 : ℝ) : ℂ) = ((- (Real.pi / 2) : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]
    norm_num
  have hne : (fun _ : Fin 1 ↦ true) ≠ (fun _ ↦ false) := by
    intro h; have := congrFun h 0; simp at this
  have htt_eq : t = fun _ : Fin 1 ↦ false := by
    ext i; simp [t, zeroBitstring_apply]
  have htf : targetIndicator t (fun _ : Fin 1 ↦ false) = 1 := htt_eq ▸ targetIndicator_self t
  have hne_t : (fun _ : Fin 1 ↦ true) ≠ t := fun h ↦ hne (h.trans htt_eq)
  have htt : targetIndicator t (fun _ : Fin 1 ↦ true) = 0 := targetIndicator_of_ne hne_t
  have hdiag : diagPhaseUnitary (Real.pi / 2) (targetIndicator t) (plusState 1) =
      (-Complex.I * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) • ket (fun _ : Fin 1 ↦ false) +
        ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) • ket (fun _ : Fin 1 ↦ true) := by
    ext x
    have hx : x = (fun _ ↦ false) ∨ x = (fun _ ↦ true) := by
      cases h0 : x 0 with
      | false => left; ext i; fin_cases i; exact h0
      | true => right; ext i; fin_cases i; exact h0
    rcases hx with rfl | rfl
    · simp only [diagPhaseUnitary_apply, plusState_apply, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, ket_apply, ↓reduceIte, hne.symm, htf, Complex.ofReal_one, mul_one, mul_zero,
        add_zero, pow_one]
      rw [hpi2_exp]
    · simp only [diagPhaseUnitary_apply, plusState_apply, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, ket_apply, hne, ↓reduceIte, htt, Complex.ofReal_zero, mul_zero,
        Complex.exp_zero, zero_add, one_mul, pow_one]
      rw [mul_one]
  have hrot1 : qaoaLayer (targetIndicator t) (Real.pi / 2) (Real.pi / 4) (plusState 1) =
      (-Complex.I : ℂ) • ket (fun _ : Fin 1 ↦ false) := by
    rw [qaoaLayer_apply, qaoaMixerUnitary_def, hdiag, List.finRange_succ, List.finRange_zero]
    simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, LinearMap.comp_id]
    ext x
    have hx : x = (fun _ ↦ false) ∨ x = (fun _ ↦ true) := by
      cases h0 : x 0 with
      | false => left; ext i; fin_cases i; exact h0
      | true => right; ext i; fin_cases i; exact h0
    rcases hx with rfl | rfl
    · have hbf : bitFlip (0 : Fin 1) (fun _ ↦ false) = (fun _ ↦ true) := by
        ext i; fin_cases i; simp [bitFlip_same]
      simp only [pauliXRotOp_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ket_apply,
        hbf, ↓reduceIte, hne, hne.symm, mul_zero, add_zero, zero_add, mul_one, heq_sin]
      calc Complex.cos ↑(Real.pi / 4) * (-Complex.I * (↑√2)⁻¹) -
              Complex.I * Complex.cos ↑(Real.pi / 4) * (↑√2)⁻¹
          = (-2 * Complex.I) * (Complex.cos ↑(Real.pi / 4) * (↑√2)⁻¹) := by ring
        _ = -Complex.I := by rw [hsq2]; ring
    · have hbf : bitFlip (0 : Fin 1) (fun _ ↦ true) = (fun _ ↦ false) := by
        ext i; fin_cases i; simp [bitFlip_same]
      simp only [pauliXRotOp_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ket_apply,
        hbf, ↓reduceIte, hne, hne.symm, mul_zero, zero_add, mul_one, add_zero, heq_sin]
      calc Complex.cos ↑(Real.pi / 4) * (↑√2)⁻¹ -
              Complex.I * Complex.cos ↑(Real.pi / 4) * (-Complex.I * (↑√2)⁻¹)
          = (1 + Complex.I ^ 2) * (Complex.cos ↑(Real.pi / 4) * (↑√2)⁻¹) := by ring
        _ = 0 := by rw [Complex.I_sq]; ring
  have hrot2 : qaoaLayer (targetIndicator t) (Real.pi / 2) (Real.pi / 4 + Real.pi / 2)
      (plusState 1) = (-1 : ℂ) • ket (fun _ : Fin 1 ↦ true) := by
    rw [qaoaLayer_apply, qaoaMixerUnitary_def, hdiag, List.finRange_succ, List.finRange_zero]
    simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, LinearMap.comp_id]
    have hcos_shift : Complex.cos ((Real.pi / 4 + Real.pi / 2 : ℝ) : ℂ) =
        -Complex.cos ((Real.pi / 4 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_cos, Real.cos_add_pi_div_two, Complex.ofReal_neg, Complex.ofReal_sin,
        heq_sin]
    have hsin_shift : Complex.sin ((Real.pi / 4 + Real.pi / 2 : ℝ) : ℂ) =
        Complex.cos ((Real.pi / 4 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_sin, Real.sin_add_pi_div_two, Complex.ofReal_cos]
    ext x
    have hx : x = (fun _ ↦ false) ∨ x = (fun _ ↦ true) := by
      cases h0 : x 0 with
      | false => left; ext i; fin_cases i; exact h0
      | true => right; ext i; fin_cases i; exact h0
    rcases hx with rfl | rfl
    · have hbf : bitFlip (0 : Fin 1) (fun _ ↦ false) = (fun _ ↦ true) := by
        ext i; fin_cases i; simp [bitFlip_same]
      simp only [pauliXRotOp_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ket_apply,
        hbf, ↓reduceIte, hne, hne.symm, mul_zero, add_zero, zero_add, mul_one, hcos_shift,
        hsin_shift]
      ring
    · have hbf : bitFlip (0 : Fin 1) (fun _ ↦ true) = (fun _ ↦ false) := by
        ext i; fin_cases i; simp [bitFlip_same]
      simp only [pauliXRotOp_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ket_apply,
        hbf, ↓reduceIte, hne, hne.symm, mul_zero, zero_add, add_zero, mul_one, hcos_shift,
        hsin_shift]
      calc -Complex.cos ↑(Real.pi / 4) * (↑√2)⁻¹ -
              Complex.I * Complex.cos ↑(Real.pi / 4) * (-Complex.I * (↑√2)⁻¹)
          = (-1 + Complex.I ^ 2) * (Complex.cos ↑(Real.pi / 4) * (↑√2)⁻¹) := by ring
        _ = (-2 : ℂ) * (Complex.cos ↑(Real.pi / 4) * (↑√2)⁻¹) := by rw [Complex.I_sq]; ring
        _ = -1 := by rw [hsq2]; ring
  have hstep2_L : qaoaLayer (targetIndicator t) (Real.pi / 2) 0
      (ket (fun _ : Fin 1 ↦ false)) = (-Complex.I : ℂ) • ket (fun _ : Fin 1 ↦ false) := by
    rw [qaoaLayer_apply, diagPhaseUnitary_ket, htf, Complex.ofReal_one, mul_one,
      qaoaMixerUnitary_zero, LinearMap.id_apply, hpi2_exp]
  have hL : qaoaOverlap t (Fin.snoc γ γ') (Fin.snoc β β') = 0 := by
    rw [qaoaOverlap_apply, qaoaTargetState_def, qaoaState_def, qaoaUnitary_succ, qaoaUnitary_succ,
      qaoaUnitary_succ, qaoaUnitary_zero, LinearMap.comp_id]
    simp only [LinearMap.comp_apply, Fin.snoc_last, Fin.snoc_comp_castSucc]
    have hg0 : (γ ∘ Fin.castSucc) (Fin.last 0) = Real.pi / 2 := rfl
    have hg1 : γ (Fin.last 1) = Real.pi / 2 := rfl
    have hb0 : (β ∘ Fin.castSucc) (Fin.last 0) = Real.pi / 4 := rfl
    have hb1 : β (Fin.last 1) = 0 := rfl
    rw [hg0, hg1, hb0, hb1, hrot1, map_smul, hstep2_L, smul_smul]
    have hneg1 : (-Complex.I : ℂ) * (-Complex.I) = -1 := by
      calc (-Complex.I : ℂ) * (-Complex.I) = Complex.I ^ 2 := by ring
        _ = -1 := Complex.I_sq
    rw [hneg1, qaoaLayer_apply, diagPhaseUnitary_zero_left, LinearMap.id_apply, map_smul,
      qaoaMixerUnitary_def, List.finRange_succ, List.finRange_zero]
    simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, LinearMap.comp_id,
      PiLp.smul_apply, smul_eq_mul, pauliXRotOp_apply, β', Complex.ofReal_div, Complex.ofReal_ofNat,
      Complex.cos_pi_div_two, zero_mul, zero_sub]
    have hbf : bitFlip (0 : Fin 1) t = fun _ ↦ true := by
      ext i; fin_cases i; simp [t, zeroBitstring_apply, bitFlip_same]
    rw [hbf, ket_apply]
    simp [hne]
  have hR : qaoaOverlap t γ (fun k ↦ β k + β') +
      qaoaOverlap t γ β * ((Complex.cos β') ^ 1 * (Complex.exp (-Complex.I * γ') - 1)) =
      Complex.I := by
    have hzero : Complex.exp (-Complex.I * (γ' : ℂ)) - 1 = 0 := by simp [γ']
    rw [hzero, mul_zero, mul_zero, add_zero]
    rw [qaoaOverlap_apply, qaoaTargetState_def, qaoaState_def, qaoaUnitary_succ, qaoaUnitary_succ,
      qaoaUnitary_zero, LinearMap.comp_id]
    simp only [LinearMap.comp_apply]
    have h0 : (γ ∘ Fin.castSucc) (Fin.last 0) = Real.pi / 2 := rfl
    have h1 : γ (Fin.last 1) = Real.pi / 2 := rfl
    have hb0 : ((fun k ↦ β k + β') ∘ Fin.castSucc) (Fin.last 0) = Real.pi / 4 + Real.pi / 2 := rfl
    have hb1 : β (Fin.last 1) + β' = 0 + Real.pi / 2 := rfl
    rw [h0, h1, hb0, hb1, hrot2, qaoaLayer_apply, map_smul, diagPhaseUnitary_ket, htt,
      Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul, map_smul, qaoaMixerUnitary_def,
      List.finRange_succ, List.finRange_zero]
    simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, LinearMap.comp_id,
      PiLp.smul_apply, smul_eq_mul, pauliXRotOp_apply, zero_add, Complex.ofReal_div,
      Complex.ofReal_ofNat, Complex.cos_pi_div_two, Complex.sin_pi_div_two, zero_mul,
      zero_sub]
    have hbf : bitFlip (0 : Fin 1) t = fun _ ↦ true := by
      ext i; fin_cases i; simp [t, zeroBitstring_apply, bitFlip_same]
    rw [hbf, ket_apply]
    simp
  rw [hL, hR]
  exact Complex.I_ne_zero.symm

end DepthRecursion

end Papers.arxiv_2109_11566

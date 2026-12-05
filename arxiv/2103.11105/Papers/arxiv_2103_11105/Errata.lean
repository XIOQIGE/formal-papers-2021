module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yun Chen, Da Chen, and Tao Jiang, "Beam-Squint Mitigating for Reconfigurable Intelligent Surface
Aided Wideband MmWave Communications", arXiv:2103.11105 (v1), https://arxiv.org/abs/2103.11105.
Original paper copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical definitions,
statements, and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2103_11105.Defs
import Papers.arxiv_2103_11105.LoSBeamSquint
import Papers.arxiv_2103_11105.NLoSMccm
import Papers.arxiv_2103_11105.SystemModel
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic

/-!
# Formalization Notes Counterexamples and Sharp Repairs

Formalizes verified counterexamples and sharp repairs for two source discrepancies in
`arXiv:2103.11105v1`
inside `namespace Papers.arxiv_2103_11105`:
1. **Lemma 1, Equation `\eqref{3.10}`**: unconstrained $2\pi$-shift counterexample
   (`erratum_lemma1_unconstrained_counterexample`), finite 1-bit discrete phase counterexample
   over $\{0, \pi\}^2$ (`erratum_lemma1_discrete_counterexample`), physical-angle realization of the
   discrete counterexample (`erratum_lemma1_discrete_physical_counterexample`), and sharp repaired
   equivalence (`erratum_lemma1_repaired_iff`).
2. **Section III.C, Equation `\eqref{4.16}` step `(a)` and bound `(c)`**: genuine
   $K = 2, M = 2, N = 2, L = 1$ ULA NLoS counterexample reversing both step `(a)` and the combined
   MCCM bound `(c)` (`erratum_eq416_step_a_counterexample`), exact tightness of the repaired trace
   bound (`erratum_eq416_repaired_bound_sharp`), and non-positive-semidefiniteness on the
   Section IV 28 GHz system (`erratum_eq416_step_a_28GHz_indefinite`).
-/

public section

open scoped Matrix ComplexConjugate

namespace Papers.arxiv_2103_11105

/-- Erratum #1 (unconstrained $\mathbb{R}^M$ counterexample to Lemma 1, Eq. `\eqref{3.10}`):
shifting `losOptPhase` by $2\pi$ preserves the exact maximum squared array gain $M^2$ and global
maximum subcarrier rate $R_k$, while strictly increasing the `\eqref{3.10}` phase error from $0$
to $2\pi > 0$ on every element $m$. -/
theorem erratum_lemma1_unconstrained_counterexample {M N : ℕ} (hM : 0 < M) (hN : 0 < N)
    {P σSq : ℝ} (hP : 0 ≤ P) (hσ : 0 < σSq)
    (αRu βRu αBR βBR : ℂ) (φBR φRu ψBR : ℝ) :
    let φOpt := losOptPhase φBR φRu
    let φShift : Fin M → ℝ := fun m ↦ losOptPhase φBR φRu m + 2 * Real.pi
    (‖losArraySum M φBR φRu φShift‖ ^ 2 = (M : ℝ) ^ 2) ∧
      (subcarrierRate P σSq
          (losUserChannel M αRu βRu φRu * risPhaseMatrix φShift *
            bsRisChannel M N αBR βBR φBR ψBR) =
        subcarrierRate P σSq
          (losUserChannel M αRu βRu φRu * risPhaseMatrix φOpt *
            bsRisChannel M N αBR βBR φBR ψBR)) ∧
      (∀ m : Fin M, lemma1PhaseError M φBR φRu φOpt m = 0 ∧
        lemma1PhaseError M φBR φRu φShift m = 2 * Real.pi ∧
        lemma1PhaseError M φBR φRu φOpt m < lemma1PhaseError M φBR φRu φShift m) := by
  intro φOpt φShift
  have hnorm : ‖losArraySum M φBR φRu φShift‖ ^ 2 = (M : ℝ) ^ 2 :=
    normSq_losArraySum_losOptPhase_add_const M φBR φRu (2 * Real.pi)
  have hrate :
      subcarrierRate P σSq
          (losUserChannel M αRu βRu φRu * risPhaseMatrix φShift *
            bsRisChannel M N αBR βBR φBR ψBR) =
        subcarrierRate P σSq
          (losUserChannel M αRu βRu φRu * risPhaseMatrix φOpt *
            bsRisChannel M N αBR βBR φBR ψBR) := by
    have hle1 := losSubcarrierRate_le_losOptPhase hM hN hP hσ αRu βRu αBR βBR φRu φBR ψBR φShift
    have hle2 :
        subcarrierRate P σSq
            (losUserChannel M αRu βRu φRu * risPhaseMatrix φOpt *
              bsRisChannel M N αBR βBR φBR ψBR) ≤
          subcarrierRate P σSq
            (losUserChannel M αRu βRu φRu * risPhaseMatrix φShift *
              bsRisChannel M N αBR βBR φBR ψBR) := by
      apply subcarrierRate_mono hP hσ
      rw [rowNormSq_losChannel_eq hM hN, rowNormSq_losChannel_eq hM hN, hnorm,
        normSq_losArraySum_losOptPhase]
    exact le_antisymm hle1 hle2
  refine ⟨hnorm, hrate, fun m ↦ ?_⟩
  have hopt_err : lemma1PhaseError M φBR φRu φOpt m = 0 := by
    simp [lemma1PhaseError_def, φOpt]
  have hshift_err : lemma1PhaseError M φBR φRu φShift m = 2 * Real.pi := by
    rw [lemma1PhaseError_def]
    dsimp [φShift]
    have hsub : losOptPhase φBR φRu m - (losOptPhase φBR φRu m + 2 * Real.pi) =
        -(2 * Real.pi) := by ring
    rw [hsub, abs_neg, abs_of_pos (by positivity [Real.pi_pos])]
  exact ⟨hopt_err, hshift_err, by linarith [Real.pi_pos]⟩

/-- Norm-squared helper for 2-element array sum `1 + exp(j * θ)`: equals `2 + 2 * Real.cos θ`. -/
private lemma normSq_one_add_exp_mul_I (θ : ℝ) :
    ‖(1 : ℂ) + Complex.exp (↑θ * Complex.I)‖ ^ 2 = 2 + 2 * Real.cos θ := by
  rw [Complex.sq_norm, Complex.exp_ofReal_mul_I]
  have hre : ((1 : ℂ) + (↑(Real.cos θ) + ↑(Real.sin θ) * Complex.I)).re = 1 + Real.cos θ := by
    rw [Complex.add_re, Complex.one_re, Complex.add_re, Complex.ofReal_re,
      Complex.mul_I_re, Complex.ofReal_im]; ring
  have him : ((1 : ℂ) + (↑(Real.cos θ) + ↑(Real.sin θ) * Complex.I)).im = Real.sin θ := by
    rw [Complex.add_im, Complex.one_im, Complex.add_im, Complex.ofReal_im,
      Complex.mul_I_im, Complex.ofReal_re]; ring
  rw [Complex.normSq_apply, hre, him]
  nlinarith [Real.sin_sq_add_cos_sq θ]

/-- Erratum #1 (finite 1-bit discrete phase counterexample to Lemma 1, Eq. `\eqref{3.10}`):
over the 1-bit discrete phase set $S = \{0, \pi\}^2$ with $\phi_{\mathrm{BR},k} = 0$ and
$\varphi_{\mathrm{Ru},k} = 7/8$, the vector $\boldsymbol{\phi}_{\min} = (0, \pi) \in S$
strictly minimizes the `\eqref{3.10}` distance over $S$ (uniquely attaining `(0, 3π/4)`), yet
strictly underperforms $\boldsymbol{\phi}_{\mathrm{opt}} = (0, 0) \in S$ in both $|z_k|^2$
($2 - \sqrt{2} < 2 + \sqrt{2}$) and achievable rate $R_k$. -/
theorem erratum_lemma1_discrete_counterexample
    {N : ℕ} (hN : 0 < N) {P σSq : ℝ} (hP : 0 < P) (hσ : 0 < σSq)
    {αRu βRu αBR βBR : ℂ}
    (hαRu : αRu ≠ 0) (hβRu : βRu ≠ 0) (hαBR : αBR ≠ 0) (hβBR : βBR ≠ 0) (ψBR : ℝ) :
    let φMin : Fin 2 → ℝ := fun m ↦ if m = 0 then 0 else Real.pi
    let φOpt : Fin 2 → ℝ := fun _ ↦ 0
    φMin ∈ discreteOneBitPhaseSet 2 ∧
      φOpt ∈ discreteOneBitPhaseSet 2 ∧
      (∀ φ ∈ discreteOneBitPhaseSet 2,
        (∀ m : Fin 2, lemma1PhaseError 2 0 (7 / 8) φMin m ≤
          lemma1PhaseError 2 0 (7 / 8) φ m) ∧
        (φ ≠ φMin → ∃ m : Fin 2, lemma1PhaseError 2 0 (7 / 8) φMin m <
          lemma1PhaseError 2 0 (7 / 8) φ m)) ∧
      ‖losArraySum 2 0 (7 / 8) φMin‖ ^ 2 = 2 - Real.sqrt 2 ∧
      ‖losArraySum 2 0 (7 / 8) φOpt‖ ^ 2 = 2 + Real.sqrt 2 ∧
      ‖losArraySum 2 0 (7 / 8) φMin‖ ^ 2 < ‖losArraySum 2 0 (7 / 8) φOpt‖ ^ 2 ∧
      subcarrierRate P σSq
          (losUserChannel 2 αRu βRu (7 / 8) * risPhaseMatrix φMin *
            bsRisChannel 2 N αBR βBR 0 ψBR) <
        subcarrierRate P σSq
          (losUserChannel 2 αRu βRu (7 / 8) * risPhaseMatrix φOpt *
            bsRisChannel 2 N αBR βBR 0 ψBR) := by
  intro φMin φOpt
  have hMin_mem : φMin ∈ discreteOneBitPhaseSet 2 := by
    rw [discreteOneBitPhaseSet_def]
    intro m; fin_cases m <;> [exact Or.inl rfl; exact Or.inr rfl]
  have hOpt_mem : φOpt ∈ discreteOneBitPhaseSet 2 := by
    rw [discreteOneBitPhaseSet_def]; exact fun _ ↦ Or.inl rfl
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have herr_min0 : lemma1PhaseError 2 0 (7 / 8) φMin 0 = 0 := by
    simp [lemma1PhaseError_def, losOptPhase_def, φMin]
  have herr_min1 : lemma1PhaseError 2 0 (7 / 8) φMin 1 = 3 * Real.pi / 4 := by
    rw [lemma1PhaseError_def, losOptPhase_def]
    have h1 : (1 : Fin 2) ≠ 0 := by decide
    simp only [φMin, h1, ↓reduceIte, Fin.val_one, Nat.cast_one]
    rw [show 2 * Real.pi * 1 * (-0 + 7 / 8) - Real.pi = 3 * Real.pi / 4 by ring,
      abs_of_pos (by positivity)]
  have herr_le : ∀ φ ∈ discreteOneBitPhaseSet 2,
      (∀ m : Fin 2, lemma1PhaseError 2 0 (7 / 8) φMin m ≤
        lemma1PhaseError 2 0 (7 / 8) φ m) ∧
      (φ ≠ φMin → ∃ m : Fin 2, lemma1PhaseError 2 0 (7 / 8) φMin m <
        lemma1PhaseError 2 0 (7 / 8) φ m) := by
    rw [discreteOneBitPhaseSet_def]
    intro φ hφ
    refine ⟨fun m ↦ ?_, fun hne ↦ ?_⟩
    · fin_cases m <;> dsimp
      · rw [herr_min0]; exact abs_nonneg _
      · rw [herr_min1, lemma1PhaseError_def, losOptPhase_def]
        rcases hφ 1 with h0 | hpi
        · simp only [Fin.val_one, Nat.cast_one, h0]
          rw [show 2 * Real.pi * 1 * (-0 + 7 / 8) - 0 = 7 * Real.pi / 4 by ring,
            abs_of_pos (by positivity)]
          linarith
        · simp only [Fin.val_one, Nat.cast_one, hpi]
          rw [show 2 * Real.pi * 1 * (-0 + 7 / 8) - Real.pi = 3 * Real.pi / 4 by ring,
            abs_of_pos (by positivity)]
    · have hne_coord : φ 0 ≠ φMin 0 ∨ φ 1 ≠ φMin 1 := by
        by_contra hboth; push Not at hboth; apply hne; ext m; fin_cases m <;> tauto
      rcases hne_coord with h0 | h1
      · refine ⟨0, ?_⟩
        rw [herr_min0, lemma1PhaseError_def, losOptPhase_def]
        rcases hφ 0 with hz | hpi
        · exact False.elim (h0 hz)
        · simp only [Fin.val_zero, Nat.cast_zero, mul_zero, zero_mul, hpi, zero_sub, abs_neg,
            abs_of_pos hpi_pos, hpi_pos]
      · refine ⟨1, ?_⟩
        rw [herr_min1, lemma1PhaseError_def, losOptPhase_def]
        rcases hφ 1 with hz | hpi
        · simp only [Fin.val_one, Nat.cast_one, hz]
          rw [show 2 * Real.pi * 1 * (-0 + 7 / 8) - 0 = 7 * Real.pi / 4 by ring,
            abs_of_pos (by positivity)]
          linarith
        · exact False.elim (h1 (by simpa [φMin] using hpi))
  have hnorm_min : ‖losArraySum 2 0 (7 / 8) φMin‖ ^ 2 = 2 - Real.sqrt 2 := by
    rw [losArraySum_def, Fin.sum_univ_two]
    have h0 :
        Complex.exp (↑(2 * Real.pi * ((0 : Fin 2).1 : ℝ) * (0 - 7 / 8) + φMin 0) * Complex.I) =
          1 := by simp [φMin]
    have h1 : 2 * Real.pi * ((1 : Fin 2).1 : ℝ) * (0 - 7 / 8) + φMin 1 = -(3 * Real.pi / 4) := by
      have hne1 : (1 : Fin 2) ≠ 0 := by decide
      simp only [Fin.val_one, Nat.cast_one, hne1, ↓reduceIte, φMin]; ring
    rw [h0, h1, normSq_one_add_exp_mul_I,
      show -(3 * Real.pi / 4) = Real.pi / 4 - Real.pi by ring,
      Real.cos_sub_pi, Real.cos_pi_div_four]
    ring
  have hnorm_opt : ‖losArraySum 2 0 (7 / 8) φOpt‖ ^ 2 = 2 + Real.sqrt 2 := by
    rw [losArraySum_def, Fin.sum_univ_two]
    have h0 :
        Complex.exp (↑(2 * Real.pi * ((0 : Fin 2).1 : ℝ) * (0 - 7 / 8) + φOpt 0) * Complex.I) =
          1 := by simp [φOpt]
    have h1 : 2 * Real.pi * ((1 : Fin 2).1 : ℝ) * (0 - 7 / 8) + φOpt 1 = -(7 * Real.pi / 4) := by
      simp [φOpt]; ring
    rw [h0, h1, normSq_one_add_exp_mul_I,
      show -(7 * Real.pi / 4) = Real.pi / 4 - 2 * Real.pi by ring,
      Real.cos_sub_two_pi, Real.cos_pi_div_four]
    ring
  have hlt_norm : ‖losArraySum 2 0 (7 / 8) φMin‖ ^ 2 < ‖losArraySum 2 0 (7 / 8) φOpt‖ ^ 2 := by
    linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
  have hlt_rate :
      subcarrierRate P σSq
          (losUserChannel 2 αRu βRu (7 / 8) * risPhaseMatrix φMin *
            bsRisChannel 2 N αBR βBR 0 ψBR) <
        subcarrierRate P σSq
          (losUserChannel 2 αRu βRu (7 / 8) * risPhaseMatrix φOpt *
            bsRisChannel 2 N αBR βBR 0 ψBR) := by
    rw [losSubcarrierRate_eq (by norm_num) hN, losSubcarrierRate_eq (by norm_num) hN]
    set g := P * (N : ℝ) * ‖αRu‖ ^ 2 * ‖βRu‖ ^ 2 * ‖αBR‖ ^ 2 * ‖βBR‖ ^ 2 / σSq
    have := norm_pos_iff.mpr hαRu; have := norm_pos_iff.mpr hβRu
    have := norm_pos_iff.mpr hαBR; have := norm_pos_iff.mpr hβBR
    have hg : 0 < g := by positivity
    refine Real.logb_lt_logb (by norm_num) (by positivity) ?_
    linarith [mul_lt_mul_of_pos_left hlt_norm hg]
  exact ⟨hMin_mem, hOpt_mem, herr_le, hnorm_min, hnorm_opt, hlt_norm, hlt_rate⟩

/-- Physical-angle realization of `erratum_lemma1_discrete_counterexample` at the central carrier
frequency `fc` with $\theta_{\mathrm{BR}} = -\arcsin(7/8)$ and
$\vartheta_{\mathrm{Ru}} = \arcsin(7/8)$. -/
theorem erratum_lemma1_discrete_physical_counterexample
    {N : ℕ} (hN : 0 < N) {c fc P σSq : ℝ} (hc : c ≠ 0) (hfc : fc ≠ 0)
    (hP : 0 < P) (hσ : 0 < σSq)
    {αRu βRu αBR βBR : ℂ}
    (hαRu : αRu ≠ 0) (hβRu : βRu ≠ 0) (hαBR : αBR ≠ 0) (hβBR : βBR ≠ 0) (ψBR : ℝ) :
    let θBR : ℝ := -Real.arcsin (7 / 8)
    let ϑRu : ℝ := Real.arcsin (7 / 8)
    let φBR : ℝ := spatialAnglePhysical c fc fc θBR
    let φRu : ℝ := spatialAnglePhysical c fc fc ϑRu
    let φMin : Fin 2 → ℝ := fun m ↦ if m = 0 then 0 else Real.pi
    let φOpt : Fin 2 → ℝ := fun _ ↦ 0
    φMin ∈ discreteOneBitPhaseSet 2 ∧
      φOpt ∈ discreteOneBitPhaseSet 2 ∧
      (∀ φ ∈ discreteOneBitPhaseSet 2,
        (∀ m : Fin 2, lemma1PhaseError 2 φBR φRu φMin m ≤
          lemma1PhaseError 2 φBR φRu φ m) ∧
        (φ ≠ φMin → ∃ m : Fin 2, lemma1PhaseError 2 φBR φRu φMin m <
          lemma1PhaseError 2 φBR φRu φ m)) ∧
      ‖losArraySum 2 φBR φRu φMin‖ ^ 2 = 2 - Real.sqrt 2 ∧
      ‖losArraySum 2 φBR φRu φOpt‖ ^ 2 = 2 + Real.sqrt 2 ∧
      ‖losArraySum 2 φBR φRu φMin‖ ^ 2 < ‖losArraySum 2 φBR φRu φOpt‖ ^ 2 ∧
      subcarrierRate P σSq
          (losUserChannel 2 αRu βRu φRu * risPhaseMatrix φMin *
            bsRisChannel 2 N αBR βBR φBR ψBR) <
        subcarrierRate P σSq
          (losUserChannel 2 αRu βRu φRu * risPhaseMatrix φOpt *
            bsRisChannel 2 N αBR βBR φBR ψBR) := by
  intro θBR ϑRu φBR φRu φMin φOpt
  have hsin : Real.sin (Real.arcsin (7 / 8)) = 7 / 8 :=
    Real.sin_arcsin (by norm_num) (by norm_num)
  have hφBR : φBR = -(7 / 16) := by
    dsimp [φBR, θBR]; rw [spatialAnglePhysical_eq hc, spatialAngle_center hfc, Real.sin_neg, hsin]
    ring
  have hφRu : φRu = 7 / 16 := by
    dsimp [φRu, ϑRu]; rw [spatialAnglePhysical_eq hc, spatialAngle_center hfc, hsin]; ring
  have herr_eq (φ : Fin 2 → ℝ) (m : Fin 2) :
      lemma1PhaseError 2 φBR φRu φ m = lemma1PhaseError 2 0 (7 / 8) φ m := by
    simp only [lemma1PhaseError_def, losOptPhase_def, hφBR, hφRu]; ring_nf
  have hsum_eq (φ : Fin 2 → ℝ) : losArraySum 2 φBR φRu φ = losArraySum 2 0 (7 / 8) φ := by
    simp only [losArraySum_def, hφBR, hφRu]
    exact Finset.sum_congr rfl fun m _ ↦ by congr 3; ring
  have hrate_eq (φ : Fin 2 → ℝ) :
      subcarrierRate P σSq
          (losUserChannel 2 αRu βRu φRu * risPhaseMatrix φ * bsRisChannel 2 N αBR βBR φBR ψBR) =
        subcarrierRate P σSq (losUserChannel 2 αRu βRu (7 / 8) * risPhaseMatrix φ *
          bsRisChannel 2 N αBR βBR 0 ψBR) := by
    rw [losSubcarrierRate_eq (by norm_num) hN, losSubcarrierRate_eq (by norm_num) hN, hsum_eq]
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ :=
    erratum_lemma1_discrete_counterexample hN hP hσ hαRu hβRu hαBR hβBR ψBR
  simp only [herr_eq, hsum_eq, hrate_eq]
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

/-- Sharp repaired characterization replacing Equation `\eqref{3.10}` in Lemma 1:
1. Over any subset $S \subseteq \mathbb{R}^M$, maximizing $R_k$ is equivalent to maximizing
   $|z_k(\boldsymbol{\phi})|^2$.
2. Over $\mathbb{R}^M$, $|z_k(\boldsymbol{\phi})|^2$ attains its global maximum $M^2$ if and
   only if all effective phases $2\pi m(\phi_{\mathrm{BR},k} - \varphi_{\mathrm{Ru},k}) + \phi_m$
   are congruent modulo $2\pi$ to a common constant $c \in \mathbb{R}$. -/
theorem erratum_lemma1_repaired_iff {M N : ℕ} (hM : 0 < M) (hN : 0 < N)
    {P σSq : ℝ} (hP : 0 < P) (hσ : 0 < σSq)
    {αRu βRu αBR βBR : ℂ}
    (hαRu : αRu ≠ 0) (hβRu : βRu ≠ 0) (hαBR : αBR ≠ 0) (hβBR : βBR ≠ 0)
    (φRu φBR ψBR : ℝ) (S : Set (Fin M → ℝ)) (φ₀ : Fin M → ℝ) :
    ((∀ φ ∈ S,
      subcarrierRate P σSq
          (losUserChannel M αRu βRu φRu * risPhaseMatrix φ * bsRisChannel M N αBR βBR φBR ψBR) ≤
        subcarrierRate P σSq
          (losUserChannel M αRu βRu φRu * risPhaseMatrix φ₀ * bsRisChannel M N αBR βBR φBR ψBR)) ↔
      (∀ φ ∈ S, ‖losArraySum M φBR φRu φ‖ ^ 2 ≤ ‖losArraySum M φBR φRu φ₀‖ ^ 2)) ∧
    (‖losArraySum M φBR φRu φ₀‖ ^ 2 = (M : ℝ) ^ 2 ↔
      ∃ c : ℝ, ∀ m : Fin M, ∃ q : ℤ,
        2 * Real.pi * (m.1 : ℝ) * (φBR - φRu) + φ₀ m = c + 2 * Real.pi * q) :=
  ⟨argmax_losSubcarrierRate_iff_argmax_normSq hM hN hP hσ hαRu hβRu hαBR hβBR φRu φBR ψBR S φ₀,
   normSq_losArraySum_eq_sq_iff hM φBR φRu φ₀⟩

private lemma exp_pi_div_two_mul_I : Complex.exp (↑(Real.pi / 2) * Complex.I) = Complex.I := by
  rw [Complex.exp_ofReal_mul_I, Real.cos_pi_div_two, Real.sin_pi_div_two]; simp

private lemma exp_three_pi_div_two_mul_I :
    Complex.exp (↑(3 * Real.pi / 2) * Complex.I) = -Complex.I := by
  rw [Complex.exp_ofReal_mul_I, show (3 * Real.pi / 2 : ℝ) = Real.pi / 2 + Real.pi by ring,
    Real.cos_add_pi, Real.sin_add_pi, Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp

private lemma sin_three_pi_div_two_eq : Real.sin (3 * Real.pi / 2) = -1 := by
  rw [show (3 * Real.pi / 2 : ℝ) = Real.pi / 2 + Real.pi by ring,
    Real.sin_add_pi, Real.sin_pi_div_two]

/-- Erratum #2 (counterexample to Section III.C, Equation `\eqref{4.16}` step `(a)` and combined
MCCM log-determinant bound `(c)`): on a genuine $K = 2, M = 2, N = 2, L = 1$ ULA NLoS wideband
system with $f_{\mathrm{c}} = 1, f_{\mathrm{s}} = 2, P = 1, \sigma_n^2 = 1$, angles
$\theta_{\mathrm{BR}} = \pi/2$ and $\vartheta_{\mathrm{Ru}} = 3\pi/2$, unit path gains/delays,
central-subcarrier $\mathbf{\Phi}_1 = \mathrm{diag}(1, -1)$, and SVD phase-extracted
$\mathbf{\Phi}_2 = \mathbf{I}_2$ (from $\mathbf{R}_{\mathrm{MCCM}} = \mathbf{I}_2$):
1. On every subcarrier $k \in \mathrm{Fin}\, 2$, the actual effective channel power is $8$, whereas
   step `(a)`'s claimed upper bound $N(\mathbf{h}_{\mathrm{Ru},k}\mathbf{\Phi}_2\mathbf{B}_2
   \mathbf{\Phi}_2^*\mathbf{h}_{\mathrm{Ru},k}^*)_{0,0}$ equals $4 < 8$.
2. The actual wideband achievable sum rate is $R_{\mathrm{sum}}(\mathbf{\Phi}) = \log_2 9$, which
   strictly exceeds both step `(a)`'s intermediate sum rate $\log_2 5$ and step `(c)`'s final
   MCCM log-determinant upper bound $\log_2 5$. -/
theorem erratum_eq416_step_a_counterexample :
    let K : ℕ := 2
    let M : ℕ := 2
    let N : ℕ := 2
    let L : ℕ := 1
    let fc : ℝ := 1
    let fs : ℝ := 2
    let c : ℝ := 1
    let P : ℝ := 1
    let σSq : ℝ := 1
    let θBR : ℝ := Real.pi / 2
    let ϑRu : Fin L → ℝ := fun _ ↦ 3 * Real.pi / 2
    let φBR : Fin K → ℝ := fun k ↦ spatialAnglePhysical c fc (subcarrierFreq fc fs K k) θBR
    let φRu : Fin K → Fin L → ℝ :=
      fun k l ↦ spatialAnglePhysical c fc (subcarrierFreq fc fs K k) (ϑRu l)
    let ψBR : Fin K → ℝ := fun _ ↦ 0
    let hRu : Fin K → Matrix (Fin 1) (Fin M) ℂ :=
      fun k ↦ nlosUserChannel M L (fun _ ↦ 1) (fun _ ↦ 1) (φRu k)
    let HBR : Fin K → Matrix (Fin M) (Fin N) ℂ :=
      fun k ↦ bsRisChannel M N 1 1 (φBR k) (ψBR k)
    let Φ₁ : Matrix (Fin M) (Fin M) ℂ :=
      risPhaseMatrix (fun m : Fin M ↦ -(2 * Real.pi * (m.1 : ℝ) * spatialAngle fc fc θBR))
    let U : Matrix.unitaryGroup (Fin M) ℂ := 1
    let V : Matrix.unitaryGroup (Fin M) ℂ := 1
    let d : Fin M → ℝ := fun _ ↦ 1
    let u₁ : Fin M → ℂ := firstSingularVec (by norm_num : 0 < M) U
    let Φ₂ : Matrix (Fin M) (Fin M) ℂ := phaseExtractMatrix u₁
    let Φ : Matrix (Fin M) (Fin M) ℂ := Φ₂ * Φ₁
    IsUnitModulusDiag Φ₁ ∧
      IsUnitModulusDiag Φ₂ ∧
      IsUnitModulusDiag Φ ∧
      mccmMatrix K M hRu = 1 ∧
      ((∀ i, 0 ≤ d i) ∧ Antitone d ∧
        mccmMatrix K M hRu = (U : Matrix (Fin M) (Fin M) ℂ) *
          Matrix.diagonal (fun i ↦ (d i : ℂ)) * (V : Matrix (Fin M) (Fin M) ℂ)) ∧
      (∀ k : Fin K,
        rowNormSq (hRu k * Φ * HBR k) = 8 ∧
        (N : ℝ) * ((hRu k * Φ₂ * allOnesMatrix M * Φ₂ᴴ * (hRu k)ᴴ) 0 0).re = 4 ∧
        (N : ℝ) * ((hRu k * Φ₂ * allOnesMatrix M * Φ₂ᴴ * (hRu k)ᴴ) 0 0).re <
          rowNormSq (hRu k * Φ * HBR k)) ∧
      sumRate K M N P σSq hRu Φ HBR = Real.logb 2 9 ∧
      (1 / (K : ℝ)) * ∑ k : Fin K,
          Real.logb 2 (1 + (P * (N : ℝ) / σSq) *
            ((hRu k * Φ₂ * allOnesMatrix M * Φ₂ᴴ * (hRu k)ᴴ) 0 0).re) = Real.logb 2 5 ∧
      Real.logb 2 (Matrix.det (1 + ((P * (N : ℝ) / σSq : ℝ) : ℂ) •
        (allOnesMatrix M * Φ₂ᴴ * mccmMatrix K M hRu * Φ₂))).re = Real.logb 2 5 ∧
      Real.logb 2 (Matrix.det (1 + ((P * (N : ℝ) / σSq : ℝ) : ℂ) •
        (allOnesMatrix M * Φ₂ᴴ * mccmMatrix K M hRu * Φ₂))).re <
        sumRate K M N P σSq hRu Φ HBR := by
  intro K M N L fc fs c P σSq θBR ϑRu φBR φRu ψBR hRu HBR Φ₁ U V d u₁ Φ₂ Φ
  dsimp only [K, M, N, L, fc, fs, c, P, σSq] at *
  have hsq2_cancel : ((Real.sqrt 2 : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr (by norm_num)),
      Complex.ofReal_one]
  have hsq2_pair :
      ((Real.sqrt (2 * 2) : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
    have hsq : Real.sqrt (2 * 2) * (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 := by
      rw [show (Real.sqrt (2 * 2) : ℝ) = 2 by norm_num, mul_assoc, ← mul_inv,
        Real.mul_self_sqrt (by norm_num)]
      norm_num
    rw [hsq, Complex.ofReal_one]
  have hf0 : subcarrierFreq 1 2 2 0 = 1 / 2 := by simp [subcarrierFreq_def]; norm_num
  have hf1 : subcarrierFreq 1 2 2 1 = 3 / 2 := by simp [subcarrierFreq_def]; norm_num
  have hφBR0 : φBR 0 = 1 / 4 := by
    dsimp [φBR]; rw [spatialAnglePhysical_eq one_ne_zero, hf0, spatialAngle_def]
    simp [θBR, Real.sin_pi_div_two]; norm_num
  have hφBR1 : φBR 1 = 3 / 4 := by
    dsimp [φBR]; rw [spatialAnglePhysical_eq one_ne_zero, hf1, spatialAngle_def]
    simp [θBR, Real.sin_pi_div_two]; norm_num
  have hφRu0 : φRu 0 0 = -(1 / 4) := by
    dsimp [φRu]; rw [spatialAnglePhysical_eq one_ne_zero, hf0, spatialAngle_def]
    simp [ϑRu, sin_three_pi_div_two_eq]; norm_num
  have hφRu1 : φRu 1 0 = -(3 / 4) := by
    dsimp [φRu]; rw [spatialAnglePhysical_eq one_ne_zero, hf1, spatialAngle_def]
    simp [ϑRu, sin_three_pi_div_two_eq]; norm_num
  have hhRu0 : ∀ j : Fin 2, hRu 0 0 j = if j = 0 then 1 else Complex.I := by
    intro j
    dsimp [hRu, M, L]; rw [nlosUserChannel_def]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, one_mul, one_smul,
      Matrix.smul_apply, Matrix.conjTranspose_apply, ulaCol_apply, ulaVec_apply, smul_eq_mul,
      hφRu0, Nat.cast_ofNat, Nat.cast_one]
    rw [show Real.sqrt ((2 : ℝ) / (1 : ℝ)) = Real.sqrt 2 by norm_num]
    fin_cases j
    · simp only [Fin.zero_eta, ↓reduceIte, Nat.cast_zero, mul_zero, zero_mul, Complex.ofReal_zero,
        Complex.exp_zero, mul_one, Complex.star_def, Complex.conj_ofReal]
      exact hsq2_cancel
    · simp only [Fin.mk_one, one_ne_zero, ↓reduceIte, Nat.cast_one, mul_one, Complex.star_def,
        map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I, mul_neg]
      rw [show -(↑(-(2 * Real.pi * (1 / 4))) * Complex.I) = ↑(Real.pi / 2) * Complex.I by
          push_cast; ring, exp_pi_div_two_mul_I, ← mul_assoc, hsq2_cancel, one_mul]
  have hhRu1 : ∀ j : Fin 2, hRu 1 0 j = if j = 0 then 1 else -Complex.I := by
    intro j
    dsimp [hRu, M, L]; rw [nlosUserChannel_def]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, one_mul, one_smul,
      Matrix.smul_apply, Matrix.conjTranspose_apply, ulaCol_apply, ulaVec_apply, smul_eq_mul,
      hφRu1, Nat.cast_ofNat, Nat.cast_one]
    rw [show Real.sqrt ((2 : ℝ) / (1 : ℝ)) = Real.sqrt 2 by norm_num]
    fin_cases j
    · simp only [Fin.zero_eta, ↓reduceIte, Nat.cast_zero, mul_zero, zero_mul, Complex.ofReal_zero,
        Complex.exp_zero, mul_one, Complex.star_def, Complex.conj_ofReal]
      exact hsq2_cancel
    · simp only [Fin.mk_one, one_ne_zero, ↓reduceIte, Nat.cast_one, mul_one, Complex.star_def,
        map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I, mul_neg]
      rw [show -(↑(-(2 * Real.pi * (3 / 4))) * Complex.I) = ↑(3 * Real.pi / 2) * Complex.I by
          push_cast; ring, exp_three_pi_div_two_mul_I, ← mul_assoc, hsq2_cancel, one_mul]
  have hHBR0 : ∀ i j : Fin 2, HBR 0 i j = if i = 0 then 1 else Complex.I := by
    intro i j
    dsimp [HBR, M, N]; rw [bsRisChannel_def]
    simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, ulaCol_apply,
      ulaVec_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, smul_eq_mul,
      mul_one, hφBR0, ψBR, Complex.star_def, Nat.cast_ofNat]
    fin_cases i
    · simp only [Fin.zero_eta, ↓reduceIte, Nat.cast_zero, mul_zero, zero_mul, Complex.ofReal_zero,
        Complex.exp_zero, mul_one, Complex.conj_ofReal]
      linear_combination hsq2_pair
    · simp only [Fin.mk_one, one_ne_zero, ↓reduceIte, Nat.cast_one, mul_one, mul_zero, zero_mul,
        Complex.ofReal_zero, Complex.exp_zero, Complex.conj_ofReal]
      rw [show (2 * Real.pi * (1 / 4) : ℝ) = Real.pi / 2 by ring, exp_pi_div_two_mul_I]
      linear_combination Complex.I * hsq2_pair
  have hHBR1 : ∀ i j : Fin 2, HBR 1 i j = if i = 0 then 1 else -Complex.I := by
    intro i j
    dsimp [HBR, M, N]; rw [bsRisChannel_def]
    simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, ulaCol_apply,
      ulaVec_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, smul_eq_mul,
      mul_one, hφBR1, ψBR, Complex.star_def, Nat.cast_ofNat]
    fin_cases i
    · simp only [Fin.zero_eta, ↓reduceIte, Nat.cast_zero, mul_zero, zero_mul, Complex.ofReal_zero,
        Complex.exp_zero, mul_one, Complex.conj_ofReal]
      linear_combination hsq2_pair
    · simp only [Fin.mk_one, one_ne_zero, ↓reduceIte, Nat.cast_one, mul_one, mul_zero, zero_mul,
        Complex.ofReal_zero, Complex.exp_zero, Complex.conj_ofReal]
      rw [show (2 * Real.pi * (3 / 4) : ℝ) = 3 * Real.pi / 2 by ring, exp_three_pi_div_two_mul_I]
      linear_combination -Complex.I * hsq2_pair
  have hΦ₁_entry : ∀ i j : Fin 2, Φ₁ i j = if i = j then (if i = 0 then 1 else -1) else 0 := by
    intro i j; dsimp [Φ₁, M]
    fin_cases i <;> fin_cases j <;> try (simp; done)
    dsimp
    rw [risPhaseMatrix_apply_same, spatialAngle_center one_ne_zero,
      show -(2 * Real.pi * ((1 : Fin 2) : ℝ) * (1 / 2 * Real.sin θBR)) = -Real.pi by
        simp [θBR, Real.sin_pi_div_two]; ring,
      Complex.ofReal_neg, neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num
  have hΦ₂_eq : Φ₂ = 1 := by
    ext i j
    have hu0 : u₁ 0 = 1 := by simp [u₁, firstSingularVec_def, U]
    have hu1 : u₁ 1 = 0 := by simp [u₁, firstSingularVec_def, U]
    fin_cases i <;> fin_cases j <;>
      simp [Φ₂, phaseExtractMatrix_def, phaseExtractVec_def, hu0, hu1]
  have hmccm : mccmMatrix 2 2 hRu = 1 := by
    rw [mccmMatrix_def, Fin.sum_univ_two]
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      smul_eq_mul]
    fin_cases i <;> fin_cases j <;> simp [hhRu0, hhRu1] <;> ring
  have hSVD : (∀ i, 0 ≤ d i) ∧ Antitone d ∧
      mccmMatrix 2 2 hRu = (U : Matrix (Fin 2) (Fin 2) ℂ) *
        Matrix.diagonal (fun i ↦ (d i : ℂ)) * (V : Matrix (Fin 2) (Fin 2) ℂ) := by
    refine ⟨fun _ ↦ zero_le_one, fun _ _ _ ↦ le_rfl, ?_⟩
    rw [hmccm]; ext i j; fin_cases i <;> fin_cases j <;> simp [U, V, d]
  have hpow0 : rowNormSq (hRu 0 * Φ * HBR 0) = 8 := by
    have hent (j : Fin 2) : (hRu 0 * Φ * HBR 0) 0 j = 2 := by
      simp only [Φ, hΦ₂_eq, Matrix.one_mul, Matrix.mul_apply]; rw [Fin.sum_univ_two]
      fin_cases j <;> simp [hhRu0, hΦ₁_entry, hHBR0] <;> ring
    rw [rowNormSq_def, Fin.sum_univ_two, hent 0, hent 1]; norm_num
  have hpow1 : rowNormSq (hRu 1 * Φ * HBR 1) = 8 := by
    have hent (j : Fin 2) : (hRu 1 * Φ * HBR 1) 0 j = 2 := by
      simp only [Φ, hΦ₂_eq, Matrix.one_mul, Matrix.mul_apply]; rw [Fin.sum_univ_two]
      fin_cases j <;> simp [hhRu1, hΦ₁_entry, hHBR1] <;> ring
    rw [rowNormSq_def, Fin.sum_univ_two, hent 0, hent 1]; norm_num
  have hrhs0 : (2 : ℝ) * ((hRu 0 * Φ₂ * allOnesMatrix 2 * Φ₂ᴴ * (hRu 0)ᴴ) 0 0).re = 4 := by
    have hre0 : ((hRu 0 * Φ₂ * allOnesMatrix 2 * Φ₂ᴴ * (hRu 0)ᴴ) 0 0) = 2 := by
      simp only [hΦ₂_eq, Matrix.mul_one, Matrix.conjTranspose_one, Matrix.mul_apply,
        Matrix.conjTranspose_apply, allOnesMatrix_apply, mul_one]
      rw [Fin.sum_univ_two, Fin.sum_univ_two, hhRu0 0, hhRu0 1]
      simp; linear_combination -Complex.I_sq
    rw [hre0]; norm_num
  have hrhs1 : (2 : ℝ) * ((hRu 1 * Φ₂ * allOnesMatrix 2 * Φ₂ᴴ * (hRu 1)ᴴ) 0 0).re = 4 := by
    have hre1 : ((hRu 1 * Φ₂ * allOnesMatrix 2 * Φ₂ᴴ * (hRu 1)ᴴ) 0 0) = 2 := by
      simp only [hΦ₂_eq, Matrix.mul_one, Matrix.conjTranspose_one, Matrix.mul_apply,
        Matrix.conjTranspose_apply, allOnesMatrix_apply, mul_one]
      rw [Fin.sum_univ_two, Fin.sum_univ_two, hhRu1 0, hhRu1 1]
      simp; linear_combination -Complex.I_sq
    rw [hre1]; norm_num
  have hk_prop : ∀ k : Fin 2,
      rowNormSq (hRu k * Φ * HBR k) = 8 ∧
      (2 : ℝ) * ((hRu k * Φ₂ * allOnesMatrix 2 * Φ₂ᴴ * (hRu k)ᴴ) 0 0).re = 4 ∧
      (2 : ℝ) * ((hRu k * Φ₂ * allOnesMatrix 2 * Φ₂ᴴ * (hRu k)ᴴ) 0 0).re <
        rowNormSq (hRu k * Φ * HBR k) := fun k ↦ by
    fin_cases k <;> dsimp
    · exact ⟨hpow0, hrhs0, by linarith⟩
    · exact ⟨hpow1, hrhs1, by linarith⟩
  have hsum_actual : sumRate 2 2 2 1 1 hRu Φ HBR = Real.logb 2 9 := by
    rw [sumRate_def, Fin.sum_univ_two]; simp only [subcarrierRate_def, hpow0, hpow1]; norm_num; ring
  have hsum_mid : (1 / (2 : ℝ)) * ∑ k : Fin 2, Real.logb 2 (1 + (1 * (2 : ℝ) / 1) *
      ((hRu k * Φ₂ * allOnesMatrix 2 * Φ₂ᴴ * (hRu k)ᴴ) 0 0).re) = Real.logb 2 5 := by
    rw [Fin.sum_univ_two, show (1 * (2 : ℝ) / 1) *
        ((hRu 0 * Φ₂ * allOnesMatrix 2 * Φ₂ᴴ * (hRu 0)ᴴ) 0 0).re = 4 by linarith,
      show (1 * (2 : ℝ) / 1) * ((hRu 1 * Φ₂ * allOnesMatrix 2 * Φ₂ᴴ * (hRu 1)ᴴ) 0 0).re = 4 by
        linarith]
    norm_num; ring
  have hdet_mccm :
      Real.logb 2 (Matrix.det (1 + ((1 * ((2 : ℕ) : ℝ) / 1 : ℝ) : ℂ) •
        (allOnesMatrix 2 * Φ₂ᴴ * mccmMatrix 2 2 hRu * Φ₂))).re = Real.logb 2 5 := by
    rw [show allOnesMatrix 2 * Φ₂ᴴ * mccmMatrix 2 2 hRu * Φ₂ =
        allOnesMatrix 2 * (Φ₂ᴴ * mccmMatrix 2 2 hRu * Φ₂) by simp only [Matrix.mul_assoc],
      det_one_add_allOnesMatrix_mul_right, hmccm, hΦ₂_eq,
      Matrix.conjTranspose_one, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]
    have hones : ((allOnesCol 2)ᴴ * allOnesCol 2) 0 0 = 2 := by
      rw [Matrix.mul_apply, Fin.sum_univ_two]; simp; norm_num
    rw [hones]; norm_num
  refine ⟨isUnitModulusDiag_risPhaseMatrix _, isUnitModulusDiag_phaseExtractMatrix _,
    isUnitModulusDiag_mul (isUnitModulusDiag_phaseExtractMatrix _)
      (isUnitModulusDiag_risPhaseMatrix _),
    hmccm, hSVD, hk_prop, hsum_actual, hsum_mid, hdet_mccm, ?_⟩
  rw [hdet_mccm, hsum_actual]
  exact Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)

/-- Sharpness of the repaired trace-MCCM upper bound `nlosSumRate_le_traceUpperBound` on the
counterexample system of `erratum_eq416_step_a_counterexample`: both the actual wideband sum
rate and the repaired trace upper bound equal $\log_2 9$ identically. -/
theorem erratum_eq416_repaired_bound_sharp :
    let K : ℕ := 2
    let M : ℕ := 2
    let N : ℕ := 2
    let L : ℕ := 1
    let fc : ℝ := 1
    let fs : ℝ := 2
    let c : ℝ := 1
    let P : ℝ := 1
    let σSq : ℝ := 1
    let θBR : ℝ := Real.pi / 2
    let ϑRu : Fin L → ℝ := fun _ ↦ 3 * Real.pi / 2
    let φBR : Fin K → ℝ := fun k ↦ spatialAnglePhysical c fc (subcarrierFreq fc fs K k) θBR
    let φRu : Fin K → Fin L → ℝ :=
      fun k l ↦ spatialAnglePhysical c fc (subcarrierFreq fc fs K k) (ϑRu l)
    let ψBR : Fin K → ℝ := fun _ ↦ 0
    let hRu : Fin K → Matrix (Fin 1) (Fin M) ℂ :=
      fun k ↦ nlosUserChannel M L (fun _ ↦ 1) (fun _ ↦ 1) (φRu k)
    let HBR : Fin K → Matrix (Fin M) (Fin N) ℂ :=
      fun k ↦ bsRisChannel M N 1 1 (φBR k) (ψBR k)
    let Φ₁ : Matrix (Fin M) (Fin M) ℂ :=
      risPhaseMatrix (fun m : Fin M ↦ -(2 * Real.pi * (m.1 : ℝ) * spatialAngle fc fc θBR))
    let Φ₂ : Matrix (Fin M) (Fin M) ℂ :=
      phaseExtractMatrix
        (firstSingularVec (by norm_num : 0 < M) (1 : Matrix.unitaryGroup (Fin M) ℂ))
    sumRate K M N P σSq hRu (Φ₂ * Φ₁) HBR =
      Real.logb 2 (1 + (P * (M : ℝ) * (N : ℝ) * ‖(1 : ℂ)‖ ^ 2 / σSq) *
        (mccmMatrix K M hRu).trace.re) := by
  intro K M N L fc fs c P σSq θBR ϑRu φBR φRu ψBR hRu HBR Φ₁ Φ₂
  obtain ⟨_, _, _, hmccm, _, _, hsum_actual, _, _, _⟩ := erratum_eq416_step_a_counterexample
  have htr : (mccmMatrix 2 2 hRu).trace.re = 2 := by rw [hmccm]; simp [Matrix.trace]
  have hsum' : sumRate 2 2 2 1 1 hRu (Φ₂ * Φ₁) HBR = Real.logb 2 9 := hsum_actual
  rw [hsum', htr]; norm_num

open scoped ComplexOrder in
/-- Non-positive-semidefiniteness of $\mathbf{B}_M - \mathbf{w}\mathbf{w}^*$ on the Section IV
28 GHz wideband system ($K = 128, M = 64, f_{\mathrm{c}} = 28\,\mathrm{GHz},
f_{\mathrm{s}} = 2\,\mathrm{GHz}, c = 3 \times 10^8\,\mathrm{m/s}, \theta_{\mathrm{BR}} = \pi/2$)
at the edge subcarrier $k = 0$. -/
theorem erratum_eq416_step_a_28GHz_indefinite :
    let K : ℕ := 128
    let M : ℕ := 64
    let fc : ℝ := 28e9
    let fs : ℝ := 2e9
    let c : ℝ := 3e8
    let θBR : ℝ := Real.pi / 2
    let φ₁ : Fin M → ℝ := fun m ↦ -(2 * Real.pi * (m.1 : ℝ) * spatialAngle fc fc θBR)
    let k : Fin K := ⟨0, by norm_num⟩
    let φBR : ℝ := spatialAnglePhysical c fc (subcarrierFreq fc fs K k) θBR
    ¬ (allOnesMatrix M - receivedWaveVec M φ₁ φBR * (receivedWaveVec M φ₁ φBR)ᴴ).PosSemidef := by
  intro K M fc fs c θBR φ₁ k φBR
  dsimp only [K, M]
  apply not_posSemidef_allOnesMatrix_sub_receivedWaveVec
  let v : Fin 64 → ℂ := fun m ↦ receivedWaveVec 64 φ₁ φBR m 0
  change ‖∑ m : Fin 64, v m‖ < ((64 : ℕ) : ℝ)
  have hv0 : v 0 = 1 := by simp [v, receivedWaveVec_apply, φ₁]
  have hfc0 : fc ≠ 0 := by dsimp [fc]; norm_num
  have hc0 : c ≠ 0 := by dsimp [c]; norm_num
  have harg1 : φ₁ 1 + 2 * Real.pi * ((1 : Fin 64).1 : ℝ) * φBR = -(127 * Real.pi / 3584) := by
    dsimp [φ₁, φBR, k, θBR, fc, fs, c]
    rw [spatialAnglePhysical_eq hc0, spatialAngle_center hfc0, spatialAngle_def, subcarrierFreq_def]
    simp [Real.sin_pi_div_two]; ring
  have hv1 : v 1 = Complex.exp (↑(-(127 * Real.pi / 3584)) * Complex.I) := by
    rw [show v 1 = Complex.exp (↑(φ₁ 1 + 2 * Real.pi * ((1 : Fin 64).1 : ℝ) * φBR) * Complex.I)
      from receivedWaveVec_apply 64 φ₁ φBR 1 0, harg1]
  have hcos : Real.cos (-(127 * Real.pi / 3584)) < 1 := by
    rw [Real.cos_neg]
    exact (Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
      ⟨by positivity [Real.pi_pos], by linarith [Real.pi_pos]⟩
      (by positivity [Real.pi_pos])).trans_eq Real.cos_zero
  have hpair : ‖v 0 + v 1‖ < 2 := by
    rw [hv0, hv1]
    have hsq : ‖(1 : ℂ) + Complex.exp (↑(-(127 * Real.pi / 3584)) * Complex.I)‖ ^ 2 < 4 := by
      rw [normSq_one_add_exp_mul_I]; linarith
    nlinarith [norm_nonneg ((1 : ℂ) + Complex.exp (↑(-(127 * Real.pi / 3584)) * Complex.I))]
  let S : Finset (Fin 64) := {0, 1}
  have h01 : (0 : Fin 64) ≠ 1 := by decide
  have hsplit : ∑ m : Fin 64, v m = (v 0 + v 1) + ∑ m ∈ Finset.univ \ S, v m := by
    rw [← Finset.sum_sdiff (Finset.subset_univ S), Finset.sum_pair h01, add_comm]
  have hcard : (Finset.univ \ S).card = 62 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
      Finset.card_pair h01]
  have hnorm_rest : ‖∑ m ∈ Finset.univ \ S, v m‖ ≤ 62 := by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_congr rfl fun m _ ↦ norm_receivedWaveVec_entry 64 φ₁ φBR m,
      Finset.sum_const, nsmul_eq_mul, mul_one, hcard]; norm_num
  calc ‖∑ m : Fin 64, v m‖
      = ‖(v 0 + v 1) + ∑ m ∈ Finset.univ \ S, v m‖ := by rw [hsplit]
    _ ≤ ‖v 0 + v 1‖ + ‖∑ m ∈ Finset.univ \ S, v m‖ := norm_add_le _ _
    _ < 2 + 62 := add_lt_add_of_lt_of_le hpair hnorm_rest
    _ = ((64 : ℕ) : ℝ) := by norm_num

end Papers.arxiv_2103_11105

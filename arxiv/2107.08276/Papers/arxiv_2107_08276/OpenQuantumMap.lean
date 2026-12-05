module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Suresh Eswarathasan, Xiaolong Han, "Fractal
   uncertainty principle for discrete Cantor sets with random alphabets", arXiv:2107.08276,
   https://arxiv.org/abs/2107.08276. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.Uncertainty.OpenBakerGap
public import Papers.arxiv_2107_08276.RandomFUP

/-!
# Spectral Gaps of Open Quantum Maps with Random Alphabets

Formalization under standard Lean axioms of the open quantum map consequences from Section 1 of
`arXiv:2107.08276`:

1. **Extended-real expectation over alphabets**: `alphabetENNRealExpectation`, its definitional
   unfolding `alphabetENNRealExpectation_def`, monotonicity `alphabetENNRealExpectation_mono`, and
   real/extended-real comparison `ofReal_alphabetRealExpectation_le_alphabetENNRealExpectation`.
2. **Dyatlov–Jin spectral gaps of open quantum maps**:
   `dyatlov_jin_open_quantum_spectral_gap` (in terms of `1 < Ac.card < M`) and
   `dyatlov_jin_open_quantum_spectral_gap_dim` (in terms of `δ ∈ (0, 1)`).
3. **Spectral gaps of open quantum maps with random alphabets**:
   high-probability bound `open_quantum_spectral_gap_random_alphabets`, `o_M(1)` expectation lower
   bound `expectation_open_quantum_spectral_gap_ge`, and epsilon-threshold form
   `expectation_open_quantum_spectral_gap_eventually_ge`.
4. **Intended-domain sanity check**: `intended_domain_open_quantum_map_ten_three`.

## Main declarations

* `Papers.arxiv_2107_08276.alphabetENNRealExpectation`,
  `Papers.arxiv_2107_08276.alphabetENNRealExpectation_def`,
  `Papers.arxiv_2107_08276.alphabetENNRealExpectation_mono`,
  `Papers.arxiv_2107_08276.ofReal_alphabetRealExpectation_le_alphabetENNRealExpectation`
* `Papers.arxiv_2107_08276.dyatlov_jin_open_quantum_spectral_gap`,
  `Papers.arxiv_2107_08276.dyatlov_jin_open_quantum_spectral_gap_dim`
* `Papers.arxiv_2107_08276.open_quantum_spectral_gap_random_alphabets`,
  `Papers.arxiv_2107_08276.expectation_open_quantum_spectral_gap_ge`,
  `Papers.arxiv_2107_08276.expectation_open_quantum_spectral_gap_eventually_ge`
* `Papers.arxiv_2107_08276.intended_domain_open_quantum_map_ten_three`

## Source correspondence

* `main.tex` (`arXiv:2107.08276`, Section 1):
  * `\label{thm:gapDJ}` (`main.tex:276-281`):
    `Papers.arxiv_2107_08276.dyatlov_jin_open_quantum_spectral_gap`,
    `Papers.arxiv_2107_08276.dyatlov_jin_open_quantum_spectral_gap_dim`.
  * `\label{cor:gap}` (i) (`main.tex:283-288`):
    `Papers.arxiv_2107_08276.open_quantum_spectral_gap_random_alphabets`.
  * `\label{cor:gap}` (ii) (`main.tex:289-291`):
    `Papers.arxiv_2107_08276.expectation_open_quantum_spectral_gap_ge`,
    `Papers.arxiv_2107_08276.expectation_open_quantum_spectral_gap_eventually_ge`.

## Formalization notes

* **Sign typo in `\label{thm:gapDJ}` (`main.tex:280`)**: The source displays
  `limsup_{N → ∞} max{|λ| : λ ∈ Sp(B_N)} ≤ M^β` with `+β` instead of `-β`. Since `M ≥ 3` and
  `β > max(0, 1/2 - δ) ≥ 0`, one has `M^(-β) < 1 ≤ M^β` (whereas `‖B_N‖ ≤ 1` already implies
  `Sp(B_N) ⊆ {z : |z| ≤ 1}`). Both `dyatlov_jin_open_quantum_spectral_gap` and
  `dyatlov_jin_open_quantum_spectral_gap_dim` state the intended negative-exponent spectral radius
  bound `M^(-β)` and spectral gap lower bound `ENNReal.ofReal β ≤ openQuantumSpectralGap M Ac χ`.
* **Typo in `\label{cor:gap}` (ii) (`main.tex:289`)**: The source writes "expectation of the
  spectral map" for "expectation of the spectral gap".
-/

@[expose] public section

namespace Papers.arxiv_2107_08276

open Fourier
open scoped BigOperators Matrix Matrix.Norms.L2Operator

/-! ### 1. Extended-Real Expectation on Alphabet Spaces -/

section ENNRealExpectation

/-- Uniform extended-real (`ENNReal`) expectation on `Alphabet M A`. -/
noncomputable def alphabetENNRealExpectation {M A : ℕ} (G : Alphabet M A → ENNReal) : ENNReal :=
  (∑ a : Alphabet M A, G a) / (Fintype.card (Alphabet M A) : ENNReal)

/-- Definitional unfolding of `Papers.arxiv_2107_08276.alphabetENNRealExpectation`. -/
theorem alphabetENNRealExpectation_def {M A : ℕ} (G : Alphabet M A → ENNReal) :
    alphabetENNRealExpectation G =
      (∑ a : Alphabet M A, G a) / (Fintype.card (Alphabet M A) : ENNReal) := rfl

/-- Monotonicity of `Papers.arxiv_2107_08276.alphabetENNRealExpectation`. -/
theorem alphabetENNRealExpectation_mono {M A : ℕ} {G₁ G₂ : Alphabet M A → ENNReal}
    (h : ∀ a, G₁ a ≤ G₂ a) :
    alphabetENNRealExpectation G₁ ≤ alphabetENNRealExpectation G₂ := by
  rw [alphabetENNRealExpectation_def, alphabetENNRealExpectation_def]
  exact ENNReal.div_le_div_right (Finset.sum_le_sum fun a _ ↦ h a) _

/-- Comparison between real-valued and `ENNReal`-valued uniform alphabet expectations when
`A ≤ M`, `F` is nonnegative, and `ENNReal.ofReal (F a) ≤ G a` pointwise. -/
theorem ofReal_alphabetRealExpectation_le_alphabetENNRealExpectation {M A : ℕ} (hAM : A ≤ M)
    {F : Alphabet M A → ℝ} (hF : ∀ a, 0 ≤ F a) {G : Alphabet M A → ENNReal}
    (hFG : ∀ a, ENNReal.ofReal (F a) ≤ G a) :
    ENNReal.ofReal (alphabetRealExpectation F) ≤ alphabetENNRealExpectation G := by
  have hcard_pos : (0 : ℝ) < (Fintype.card (Alphabet M A) : ℝ) := by
    rw [card_alphabet]
    exact_mod_cast Nat.choose_pos hAM
  rw [alphabetRealExpectation_def, alphabetENNRealExpectation_def,
    ENNReal.ofReal_div_of_pos hcard_pos,
    ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ hF a), ENNReal.ofReal_natCast]
  exact ENNReal.div_le_div_right (Finset.sum_le_sum fun a _ ↦ hFG a) _

end ENNRealExpectation

/-! ### 2. Dyatlov–Jin Spectral Gaps of Open Quantum Maps (Theorem 1.4) -/

section DyatlovJinSpectralGap

/-- Extract `1 < A` and `A < M` from `3 ≤ M`, `0 < cantorDim M A`, and `cantorDim M A < 1`. -/
private lemma one_lt_and_lt_of_cantorDim_lt_one {M A : ℕ} (hM : 3 ≤ M)
    (hδ0 : 0 < cantorDim M A) (hδ1 : cantorDim M A < 1) : 1 < A ∧ A < M := by
  have hMgt1 : 1 < M := by omega
  have hlogM_pos : 0 < Real.log (M : ℝ) := Real.log_pos (by exact_mod_cast hMgt1)
  have hlogA_pos : 0 < Real.log (A : ℝ) := by
    rw [cantorDim_def, div_pos_iff] at hδ0
    rcases hδ0 with ⟨h, _⟩ | ⟨_, h⟩
    · exact h
    · linarith
  have hA_gt1 : 1 < A := by
    by_contra hle
    have hA_le1 : A ≤ 1 := by omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hA_le1 with rfl | rfl <;>
      simp at hlogA_pos
  have hlogA_lt : Real.log (A : ℝ) < Real.log (M : ℝ) := by
    rw [cantorDim_def] at hδ1
    exact (div_lt_one hlogM_pos).mp hδ1
  have hA_ltM : A < M := by
    have hltR : (A : ℝ) < (M : ℝ) :=
      (Real.log_lt_log_iff (by positivity) (by positivity)).mp hlogA_lt
    exact_mod_cast hltR
  exact ⟨hA_gt1, hA_ltM⟩

/-- Dyatlov–Jin spectral gaps of open quantum maps: for `3 ≤ M` and `1 < Ac.card < M`, there
exists `β > max 0 (1 / 2 - cantorDim M Ac.card)` such that for every admissible cutoff `χ`,
`openQuantumLimsupRadius M Ac χ ≤ M ^ (-β)` and
`ENNReal.ofReal β ≤ openQuantumSpectralGap M Ac χ`. -/
theorem dyatlov_jin_open_quantum_spectral_gap {M : ℕ} {Ac : Finset (Fin M)}
    (hM : 3 ≤ M) (hA : 1 < Ac.card) (hAM : Ac.card < M) :
    ∃ β > max 0 (1 / 2 - Fourier.cantorDim M Ac.card),
      ∀ {χ : ℝ → ℝ}, Fourier.IsOpenQuantumCutoff χ →
        Fourier.openQuantumLimsupRadius M Ac χ ≤ (M : ℝ) ^ (-β) ∧
          ENNReal.ofReal β ≤ Fourier.openQuantumSpectralGap M Ac χ :=
  dyatlov_jin_openQuantumSpectralGap hM hA hAM

/-- Dimension-parameterized formulation of `dyatlov_jin_open_quantum_spectral_gap`, assuming
`3 ≤ M`, `0 < cantorDim M Ac.card`, and `cantorDim M Ac.card < 1`. -/
theorem dyatlov_jin_open_quantum_spectral_gap_dim {M : ℕ} {Ac : Finset (Fin M)}
    (hM : 3 ≤ M) (hδ0 : 0 < Fourier.cantorDim M Ac.card)
    (hδ1 : Fourier.cantorDim M Ac.card < 1) :
    ∃ β > max 0 (1 / 2 - Fourier.cantorDim M Ac.card),
      ∀ {χ : ℝ → ℝ}, Fourier.IsOpenQuantumCutoff χ →
        Fourier.openQuantumLimsupRadius M Ac χ ≤ (M : ℝ) ^ (-β) ∧
          ENNReal.ofReal β ≤ Fourier.openQuantumSpectralGap M Ac χ := by
  obtain ⟨hA, hAM⟩ := one_lt_and_lt_of_cantorDim_lt_one hM hδ0 hδ1
  exact dyatlov_jin_open_quantum_spectral_gap hM hA hAM

end DyatlovJinSpectralGap

/-! ### 3. Spectral Gaps of Open Quantum Maps with Random Alphabets (Corollary 1.5) -/

section RandomAlphabetSpectralGap

/-- Any spectral gap lower bound `ENNReal.ofReal β ≤ openQuantumSpectralGap M Ac χ` implies
the spectral radius upper bound `openQuantumLimsupRadius M Ac χ ≤ M ^ (-β)` for all `β : ℝ`
(including `β ≤ 0`, where `openQuantumLimsupRadius_le_one` gives `≤ 1 ≤ M ^ (-β)`). -/
private lemma openQuantumLimsupRadius_le_rpow_of_le_gap {M : ℕ} (hM : 3 ≤ M)
    (Ac : Finset (Fin M)) {χ : ℝ → ℝ} (hχ : IsOpenQuantumCutoff χ) {β : ℝ}
    (hgap : ENNReal.ofReal β ≤ openQuantumSpectralGap M Ac χ) :
    openQuantumLimsupRadius M Ac χ ≤ (M : ℝ) ^ (-β) := by
  have hMgt1 : (1 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 1 < M)
  by_cases hβ : β ≤ 0
  · have h1 : (1 : ℝ) ≤ (M : ℝ) ^ (-β) := Real.one_le_rpow hMgt1.le (neg_nonneg.mpr hβ)
    exact (openQuantumLimsupRadius_le_one (by omega) Ac hχ.abs_le_one).trans h1
  · push Not at hβ
    set ρ : ℝ := openQuantumLimsupRadius M Ac χ
    have hρ0 : 0 ≤ ρ := openQuantumLimsupRadius_nonneg M Ac χ
    by_cases hρ_zero : ρ = 0
    · change ρ ≤ (M : ℝ) ^ (-β)
      rw [hρ_zero]
      exact Real.rpow_nonneg (by positivity) (-β)
    · have hρ_pos : 0 < ρ := lt_of_le_of_ne hρ0 (Ne.symm hρ_zero)
      have hlogM : 0 < Real.log (M : ℝ) := Real.log_pos hMgt1
      rw [openQuantumSpectralGap_def,
        ite_eq_right_iff.mpr fun h ↦ absurd h hρ_zero] at hgap
      have hle_max : β ≤ max 0 (-Real.log ρ / Real.log (M : ℝ)) :=
        (ENNReal.ofReal_le_ofReal_iff (le_max_left 0 _)).mp hgap
      have hle_div : β ≤ -Real.log ρ / Real.log (M : ℝ) := by
        rcases le_max_iff.mp hle_max with h0 | h1
        · exact absurd h0 hβ.not_ge
        · exact h1
      have hlog_le : Real.log ρ ≤ Real.log (M : ℝ) * (-β) := by
        have hmul := (le_div_iff₀ hlogM).mp hle_div
        linarith
      have hexp := Real.exp_le_exp.mpr hlog_le
      rw [Real.exp_log hρ_pos,
        ← Real.rpow_def_of_pos (by positivity : (0 : ℝ) < (M : ℝ))] at hexp
      exact hexp

/-- High-probability spectral gap bound for open quantum maps with random alphabets: for `3 ≤ M`,
`0 < δ < 2 / 3`, and any `ε : ℝ`, outside a set of alphabets of probability at most
`4 * M * exp (-M^(4ε) / 64)`, every `a ∈ Gb` and admissible cutoff `χ` satisfy
`openQuantumLimsupRadius M a.val χ ≤ M^(-(1/2 - 3/4 * δ - ε))` and
`ENNReal.ofReal (1/2 - 3/4 * δ - ε) ≤ openQuantumSpectralGap M a.val χ`. -/
theorem open_quantum_spectral_gap_random_alphabets {M A : ℕ} (hM : 3 ≤ M)
    (hδ0 : 0 < Fourier.cantorDim M A) (hδ : Fourier.cantorDim M A < 2 / 3) (ε : ℝ) :
    ∃ Gb : Set (Alphabet M A),
      alphabetProb (Set.univ \ Gb) ≤ 4 * (M : ℝ) * Real.exp (-(M : ℝ) ^ (4 * ε) / 64) ∧
        ∀ a ∈ Gb, ∀ {χ : ℝ → ℝ}, Fourier.IsOpenQuantumCutoff χ →
          Fourier.openQuantumLimsupRadius M a.val χ ≤
            (M : ℝ) ^ (-(1 / 2 - 3 / 4 * Fourier.cantorDim M A - ε)) ∧
            ENNReal.ofReal (1 / 2 - 3 / 4 * Fourier.cantorDim M A - ε) ≤
              Fourier.openQuantumSpectralGap M a.val χ := by
  obtain ⟨hA, _⟩ := one_lt_and_lt_of_cantorDim_lt_one hM hδ0 (by linarith)
  obtain ⟨Gb, hprob, hbound⟩ := fup_random_alphabets hM hδ0 hδ ε
  refine ⟨Gb, hprob, fun a ha {χ} hχ ↦ ?_⟩
  have ha_ne : a.val.Nonempty := Finset.card_pos.mp (by rw [a.card_eq]; omega)
  have hgap : ENNReal.ofReal (1 / 2 - 3 / 4 * cantorDim M A - ε) ≤
      openQuantumSpectralGap M a.val χ :=
    (ENNReal.ofReal_le_ofReal (hbound a ha)).trans
      (sharpFUPExponent_le_openQuantumSpectralGap hM ha_ne hχ)
  exact ⟨openQuantumLimsupRadius_le_rpow_of_le_gap hM a.val hχ hgap, hgap⟩

/-- Expected spectral gap lower bound for open quantum maps: there exists `η : ℕ → ℝ` tending to
`0` as `M → ∞` such that for all `3 ≤ M`, `1 < A < M`, and admissible cutoffs `χ`,
`ENNReal.ofReal (max 0 (1/2 - 3/4 * δ + η M))` is at most
`alphabetENNRealExpectation (fun a ↦ openQuantumSpectralGap M a.val χ)`. -/
theorem expectation_open_quantum_spectral_gap_ge :
    ∃ η : ℕ → ℝ, Filter.Tendsto η Filter.atTop (nhds 0) ∧
      ∀ (M A : ℕ), 3 ≤ M → 1 < A → A < M → ∀ {χ : ℝ → ℝ}, Fourier.IsOpenQuantumCutoff χ →
        ENNReal.ofReal (max 0 (1 / 2 - 3 / 4 * Fourier.cantorDim M A + η M)) ≤
          alphabetENNRealExpectation
            (fun a : Alphabet M A ↦ Fourier.openQuantumSpectralGap M a.val χ) := by
  obtain ⟨η, hη_tendsto, hη_bound⟩ := expectation_sharpFUPExponent_ge
  refine ⟨η, hη_tendsto, fun M A hM hA hAM {χ} hχ ↦ ?_⟩
  have hreal := ENNReal.ofReal_le_ofReal (hη_bound M A hM hA hAM)
  refine hreal.trans (ofReal_alphabetRealExpectation_le_alphabetENNRealExpectation hAM.le
    (fun a ↦ sharpFUPExponent_nonneg M a.val) fun a ↦ ?_)
  exact sharpFUPExponent_le_openQuantumSpectralGap hM
    (Finset.card_pos.mp (by rw [a.card_eq]; omega)) hχ

/-- Epsilon-threshold form of `expectation_open_quantum_spectral_gap_ge`: for every `ε > 0`,
there exists `M₀ : ℕ` such that for all `M ≥ M₀` (`M ≥ 3`), `1 < A < M`, and admissible cutoffs
`χ`, `ENNReal.ofReal (max 0 (1/2 - 3/4 * δ - ε))` is at most
`alphabetENNRealExpectation (fun a ↦ openQuantumSpectralGap M a.val χ)`. -/
theorem expectation_open_quantum_spectral_gap_eventually_ge :
    ∀ ε > 0, ∃ M₀ : ℕ, ∀ (M A : ℕ), M₀ ≤ M → 3 ≤ M → 1 < A → A < M →
      ∀ {χ : ℝ → ℝ}, Fourier.IsOpenQuantumCutoff χ →
        ENNReal.ofReal (max 0 (1 / 2 - 3 / 4 * Fourier.cantorDim M A - ε)) ≤
          alphabetENNRealExpectation
            (fun a : Alphabet M A ↦ Fourier.openQuantumSpectralGap M a.val χ) := by
  intro ε hε
  obtain ⟨M₀, hM₀⟩ := expectation_sharpFUPExponent_eventually_ge ε hε
  refine ⟨M₀, fun M A hMM₀ hM hA hAM {χ} hχ ↦ ?_⟩
  have hreal := ENNReal.ofReal_le_ofReal (hM₀ M A hMM₀ hM hA hAM)
  refine hreal.trans (ofReal_alphabetRealExpectation_le_alphabetENNRealExpectation hAM.le
    (fun a ↦ sharpFUPExponent_nonneg M a.val) fun a ↦ ?_)
  exact sharpFUPExponent_le_openQuantumSpectralGap hM
    (Finset.card_pos.mp (by rw [a.card_eq]; omega)) hχ

end RandomAlphabetSpectralGap

/-! ### 4. Intended-Domain Non-Vacuity Sanity Check -/

section SanityCheck

/-- Explicit quadratic inequality proving `‖B x‖^2 ≤ (1/2) ‖x‖^2` for the `M = 10` alphabet
`{0, 1, 5}` via the tenth root of unity `ζ = exp(π i / 5)`. -/
private lemma norm_dft_ten_zero_one_five_sq_le (v₀ v₁ v₅ : ℂ) :
    ‖v₀ + v₁ + v₅‖ ^ 2 +
      ‖v₀ + star (Complex.exp ((Real.pi / 5 : ℝ) * Complex.I)) * v₁ - v₅‖ ^ 2 +
      ‖v₀ - v₁ - v₅‖ ^ 2 ≤ 5 * (‖v₀‖ ^ 2 + ‖v₁‖ ^ 2 + ‖v₅‖ ^ 2) := by
  set ζ : ℂ := Complex.exp ((Real.pi / 5 : ℝ) * Complex.I)
  set c : ℝ := Real.cos (Real.pi / 5)
  set s : ℝ := Real.sin (Real.pi / 5)
  have hζ_eq : ζ = (c : ℂ) + (s : ℂ) * Complex.I := by
    dsimp [ζ, c, s]
    exact Complex.exp_ofReal_mul_I (Real.pi / 5)
  have hcs : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq (Real.pi / 5)
  have hcos_ge : 2 / 3 ≤ c := by
    have hcos_le : Real.cos (Real.pi / 4) ≤ c :=
      Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
        (by linarith [Real.pi_pos])
    rw [Real.cos_pi_div_four] at hcos_le
    have hsqrt2 : (2 / 3 : ℝ) ≤ Real.sqrt 2 / 2 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
    exact hsqrt2.trans hcos_le
  have hnorm_coeff : ‖-4 + 3 * ζ‖ ≤ 3 := by
    refine le_of_sq_le_sq ?_ (by norm_num)
    rw [← Complex.normSq_eq_norm_sq, hζ_eq, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.neg_re, Complex.re_ofNat, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.add_im, Complex.neg_im, Complex.im_ofNat,
      Complex.ofReal_im, Complex.mul_im]
    nlinarith [hcs, hcos_ge]
  have hid :
      5 * (‖v₀‖ ^ 2 + ‖v₁‖ ^ 2 + ‖v₅‖ ^ 2) -
        (‖v₀ + v₁ + v₅‖ ^ 2 + ‖v₀ + star ζ * v₁ - v₅‖ ^ 2 + ‖v₀ - v₁ - v₅‖ ^ 2) =
      (1 / 2 : ℝ) * ‖2 * v₀ - star ζ * v₁ + v₅‖ ^ 2 +
        (3 / 2 : ℝ) * (‖v₁‖ ^ 2 + ‖v₅‖ ^ 2) + ((-4 + 3 * ζ) * star v₁ * v₅).re := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hζ_eq]
    simp only [Complex.add_re, Complex.sub_re, Complex.neg_re, Complex.mul_re,
      Complex.re_ofNat, Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.add_im, Complex.sub_im, Complex.neg_im, Complex.mul_im, Complex.im_ofNat]
    linear_combination -((3 / 2 : ℝ) * (v₁.re ^ 2 + v₁.im ^ 2)) * hcs
  have hre_ge : -((3 : ℝ) * ‖v₁‖ * ‖v₅‖) ≤ ((-4 + 3 * ζ) * star v₁ * v₅).re := by
    have hnorm_prod : ‖(-4 + 3 * ζ) * star v₁ * v₅‖ ≤ 3 * ‖v₁‖ * ‖v₅‖ := by
      rw [norm_mul, norm_mul, norm_star]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hnorm_coeff (norm_nonneg _)) (norm_nonneg _)
    have hre_abs := (abs_le.mp (Complex.abs_re_le_norm ((-4 + 3 * ζ) * star v₁ * v₅))).1
    linarith
  have hsq_nonneg : 0 ≤ (3 / 2 : ℝ) * (‖v₁‖ ^ 2 + ‖v₅‖ ^ 2) - 3 * ‖v₁‖ * ‖v₅‖ := by
    nlinarith [sq_nonneg (‖v₁‖ - ‖v₅‖)]
  have hterm1 : 0 ≤ (1 / 2 : ℝ) * ‖2 * v₀ - star ζ * v₁ + v₅‖ ^ 2 := by positivity
  linarith

/-- For `Ac = {0, 1, 5} ⊆ Fin 10`, the level-1 restricted DFT norm satisfies
`discreteCantorNorm 10 Ac 1 ≤ 1 / Real.sqrt 2`. -/
private lemma discreteCantorNorm_ten_zero_one_five_le :
    discreteCantorNorm 10 ({0, 1, 5} : Finset (Fin 10)) 1 ≤ 1 / Real.sqrt 2 := by
  let Ac : Finset (Fin 10) := {0, 1, 5}
  rw [← norm_alphabetDFTMatrix_eq_discreteCantorNorm_one (by norm_num : 1 ≤ 10) Ac,
    ← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, one_div, inv_pow, Real.sq_sqrt (by norm_num)]
  set ζ : ℂ := Complex.exp ((Real.pi / 5 : ℝ) * Complex.I)
  have h015 : (0 : Fin 10) ∈ Ac ∧ (1 : Fin 10) ∈ Ac ∧ (5 : Fin 10) ∈ Ac := by decide
  have h5val : ((5 : Fin 10).val : ℂ) = 5 := by norm_num
  have hsum_Ac : ∀ (f : Fin 10 → ℂ), (∀ l ∉ Ac, f l = 0) →
      ∑ l : Fin 10, f l = f 0 + f 1 + f 5 := fun f hf ↦ by
    rw [← Finset.sum_subset (Finset.subset_univ Ac) (fun l _ hl ↦ hf l hl)]
    have h0_mem : (0 : Fin 10) ∉ ({1, 5} : Finset (Fin 10)) := by decide
    have h1_mem : (1 : Fin 10) ∉ ({5} : Finset (Fin 10)) := by decide
    change ∑ l ∈ insert (0 : Fin 10) (insert (1 : Fin 10) ({5} : Finset (Fin 10))), f l =
      f 0 + f 1 + f 5
    rw [Finset.sum_insert h0_mem, Finset.sum_insert h1_mem, Finset.sum_singleton]
    ring
  have hsumR_Ac : ∀ (f : Fin 10 → ℝ), (∀ l ∉ Ac, f l = 0) →
      ∑ l : Fin 10, f l = f 0 + f 1 + f 5 := fun f hf ↦ by
    rw [← Finset.sum_subset (Finset.subset_univ Ac) (fun l _ hl ↦ hf l hl)]
    have h0_mem : (0 : Fin 10) ∉ ({1, 5} : Finset (Fin 10)) := by decide
    have h1_mem : (1 : Fin 10) ∉ ({5} : Finset (Fin 10)) := by decide
    change ∑ l ∈ insert (0 : Fin 10) (insert (1 : Fin 10) ({5} : Finset (Fin 10))), f l =
      f 0 + f 1 + f 5
    rw [Finset.sum_insert h0_mem, Finset.sum_insert h1_mem, Finset.sum_singleton]
    ring
  have hentry0 : (alphabetDFTMatrix 10 Ac *ᵥ x.ofLp) 0 =
      (Real.sqrt (10 : ℝ) : ℂ)⁻¹ * (x.ofLp 0 + x.ofLp 1 + x.ofLp 5) := by
    simp only [Matrix.mulVec, dotProduct]
    rw [hsum_Ac _ fun l hl ↦ by simp [alphabetDFTMatrix_apply, hl]]
    simp [Ac, alphabetDFTMatrix_apply, Matrix.unitaryDFT1D_apply]
    ring
  have hentry1 : (alphabetDFTMatrix 10 Ac *ᵥ x.ofLp) 1 =
      (Real.sqrt (10 : ℝ) : ℂ)⁻¹ * (x.ofLp 0 + star ζ * x.ofLp 1 - x.ofLp 5) := by
    simp only [Matrix.mulVec, dotProduct]
    rw [hsum_Ac _ fun l hl ↦ by simp [alphabetDFTMatrix_apply, hl]]
    have h00 : alphabetDFTMatrix 10 Ac 1 0 = (Real.sqrt (10 : ℝ) : ℂ)⁻¹ := by
      simp [Ac, alphabetDFTMatrix_apply, Matrix.unitaryDFT1D_apply]
    have h11 : alphabetDFTMatrix 10 Ac 1 1 = (Real.sqrt (10 : ℝ) : ℂ)⁻¹ * star ζ := by
      simp only [Ac, alphabetDFTMatrix_apply, h015.2.1, and_self, ↓reduceIte,
        Matrix.unitaryDFT1D_apply, Fin.val_one, Nat.cast_one, mul_one, Nat.cast_ofNat]
      congr 1
      rw [Complex.star_def, ← Complex.exp_conj]
      congr 1
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
      push_cast
      ring
    have h15 : alphabetDFTMatrix 10 Ac 1 5 = -(Real.sqrt (10 : ℝ) : ℂ)⁻¹ := by
      simp only [Ac, alphabetDFTMatrix_apply, h015.2.1, h015.2.2, and_self, ↓reduceIte,
        Matrix.unitaryDFT1D_apply, Fin.val_one, Nat.cast_one, mul_one, Nat.cast_ofNat, h5val]
      rw [show -(2 * (Real.pi : ℂ) * Complex.I * 5 / 10) =
          -(Real.pi * Complex.I) by ring, Complex.exp_neg, Complex.exp_pi_mul_I]
      ring
    rw [h00, h11, h15]
    ring
  have hentry5 : (alphabetDFTMatrix 10 Ac *ᵥ x.ofLp) 5 =
      (Real.sqrt (10 : ℝ) : ℂ)⁻¹ * (x.ofLp 0 - x.ofLp 1 - x.ofLp 5) := by
    simp only [Matrix.mulVec, dotProduct]
    rw [hsum_Ac _ fun l hl ↦ by simp [alphabetDFTMatrix_apply, hl]]
    have h50 : alphabetDFTMatrix 10 Ac 5 0 = (Real.sqrt (10 : ℝ) : ℂ)⁻¹ := by
      simp [Ac, alphabetDFTMatrix_apply, Matrix.unitaryDFT1D_apply]
    have h51 : alphabetDFTMatrix 10 Ac 5 1 = -(Real.sqrt (10 : ℝ) : ℂ)⁻¹ := by
      simp only [Ac, alphabetDFTMatrix_apply, h015.2.1, h015.2.2, and_self, ↓reduceIte,
        Matrix.unitaryDFT1D_apply, Fin.val_one, Nat.cast_one, mul_one, Nat.cast_ofNat, h5val]
      rw [show -(2 * (Real.pi : ℂ) * Complex.I * 5 / 10) =
          -(Real.pi * Complex.I) by ring, Complex.exp_neg, Complex.exp_pi_mul_I]
      ring
    have h55 : alphabetDFTMatrix 10 Ac 5 5 = -(Real.sqrt (10 : ℝ) : ℂ)⁻¹ := by
      simp only [Ac, alphabetDFTMatrix_apply, h015.2.2, and_self, ↓reduceIte,
        Matrix.unitaryDFT1D_apply, Nat.cast_ofNat, h5val]
      have hexp5 : Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * 5 * 5 / 10)) = -1 := by
        rw [show -(2 * (Real.pi : ℂ) * Complex.I * 5 * 5 / 10) =
            -(Real.pi * Complex.I) + ((-2 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
          push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one,
          Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
      rw [hexp5]
      ring
    rw [h50, h51, h55]
    ring
  have hLHS : ‖Matrix.toEuclideanCLM (n := Fin 10) (𝕜 := ℂ) (alphabetDFTMatrix 10 Ac) x‖ ^ 2 =
      (10 : ℝ)⁻¹ * (‖x.ofLp 0 + x.ofLp 1 + x.ofLp 5‖ ^ 2 +
        ‖x.ofLp 0 + star ζ * x.ofLp 1 - x.ofLp 5‖ ^ 2 +
        ‖x.ofLp 0 - x.ofLp 1 - x.ofLp 5‖ ^ 2) := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Matrix.ofLp_toEuclideanCLM]
    rw [hsumR_Ac _ fun j hj ↦ by
      have hz : (alphabetDFTMatrix 10 Ac *ᵥ x.ofLp) j = 0 := by
        simp only [Matrix.mulVec, dotProduct]
        exact Finset.sum_eq_zero fun l _ ↦ by simp [alphabetDFTMatrix_apply, hj]
      simp [hz]]
    rw [hentry0, hentry1, hentry5]
    have hnorm_inv : ‖(Real.sqrt (10 : ℝ) : ℂ)⁻¹‖ ^ 2 = (10 : ℝ)⁻¹ := by
      rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
        Real.sq_sqrt (by norm_num)]
    simp only [norm_mul, mul_pow, hnorm_inv]
    ring
  have hRHS : ‖x.ofLp 0‖ ^ 2 + ‖x.ofLp 1‖ ^ 2 + ‖x.ofLp 5‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hsub : ∑ j ∈ Ac, ‖x.ofLp j‖ ^ 2 ≤ ∑ j : Fin 10, ‖x.ofLp j‖ ^ 2 :=
      Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
    have h0_mem : (0 : Fin 10) ∉ ({1, 5} : Finset (Fin 10)) := by decide
    have h1_mem : (1 : Fin 10) ∉ ({5} : Finset (Fin 10)) := by decide
    have hsplit : ∑ j ∈ Ac, ‖x.ofLp j‖ ^ 2 =
        ‖x.ofLp 0‖ ^ 2 + ‖x.ofLp 1‖ ^ 2 + ‖x.ofLp 5‖ ^ 2 := by
      change ∑ j ∈ insert (0 : Fin 10) (insert (1 : Fin 10) ({5} : Finset (Fin 10))),
          ‖x.ofLp j‖ ^ 2 = _
      rw [Finset.sum_insert h0_mem, Finset.sum_insert h1_mem, Finset.sum_singleton]
      ring
    linarith
  have hquad := norm_dft_ten_zero_one_five_sq_le (x.ofLp 0) (x.ofLp 1) (x.ofLp 5)
  rw [hLHS]
  linarith

/-- Concrete non-vacuous intended-domain witness at `M = 10` and `A = 3`, exhibiting an
explicit admissible cutoff `χ` and alphabet `a : Alphabet 10 3` (`{0, 1, 5}`) achieving strict
spectral-gap improvement beyond `max 0 (1/2 - 3/4 * δ)`. -/
theorem intended_domain_open_quantum_map_ten_three :
    ∃ χ : ℝ → ℝ, Fourier.IsOpenQuantumCutoff χ ∧
      3 ≤ 10 ∧ 0 < Fourier.cantorDim 10 3 ∧ Fourier.cantorDim 10 3 < 2 / 3 ∧
      0 < 1 / 2 - 3 / 4 * Fourier.cantorDim 10 3 ∧
      ∃ a : Alphabet 10 3,
        max 0 (1 / 2 - 3 / 4 * Fourier.cantorDim 10 3) < Fourier.asymptoticFUPExponent 10 a.val ∧
        ENNReal.ofReal (Fourier.asymptoticFUPExponent 10 a.val) ≤
          Fourier.openQuantumSpectralGap 10 a.val χ := by
  obtain ⟨χ, hχ, _, _⟩ := exists_isOpenQuantumCutoff
  obtain ⟨h3_10, hdim_pos, hdim_lt, hexp_pos, _⟩ := intended_domain_alphabet_ten_three
  let Ac : Finset (Fin 10) := {0, 1, 5}
  have hcard : Ac.card = 3 := by decide
  let a : Alphabet 10 3 := ⟨Ac, hcard⟩
  let β : ℝ := Real.log 2 / (2 * Real.log 10)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog10_pos : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have hβ_pos : 0 < β := div_pos hlog2_pos (by positivity)
  have hrpow_eq : (10 : ℝ) ^ (-β) = 1 / Real.sqrt 2 := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 10),
      show Real.log 10 * (-β) = -Real.log (Real.sqrt 2) by
        dsimp [β]
        rw [Real.sqrt_eq_rpow, Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
        field_simp [hlog10_pos.ne'],
      Real.exp_neg, Real.exp_log (by positivity), one_div]
  have hβ_sharp : β ≤ sharpFUPExponent 10 Ac :=
    le_sharpFUPExponent_of_norm_one_le (by norm_num) (Finset.card_pos.mp (by rw [hcard]; norm_num))
      hβ_pos.le (discreteCantorNorm_ten_zero_one_five_le.trans_eq hrpow_eq.symm)
  have hβ_asymp : β ≤ asymptoticFUPExponent 10 Ac :=
    hβ_sharp.trans (sharpFUPExponent_le_asymptoticFUPExponent (by norm_num)
      (Finset.card_pos.mp (by rw [hcard]; norm_num)))
  have htarget_lt_β : max 0 (1 / 2 - 3 / 4 * cantorDim 10 3) < β := by
    refine max_lt hβ_pos ?_
    rw [cantorDim_def]
    have hlog100_lt : Real.log ((10 : ℝ) ^ 2) < Real.log ((3 : ℝ) ^ 3 * (2 : ℝ) ^ 2) :=
      Real.log_lt_log (by positivity) (by norm_num)
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow]
      at hlog100_lt
    norm_num at hlog100_lt
    rw [lt_div_iff₀ (by positivity)]
    norm_num
    have hmul : (1 / 2 - 3 / 4 * (Real.log 3 / Real.log 10)) * (2 * Real.log 10) =
        Real.log 10 - 3 / 2 * Real.log 3 := by
      field_simp [hlog10_pos.ne']
      ring
    rw [hmul]
    linarith
  refine ⟨χ, hχ, h3_10, hdim_pos, hdim_lt, hexp_pos, a, htarget_lt_β.trans_le hβ_asymp,
    asymptoticFUPExponent_le_openQuantumSpectralGap (by norm_num) a.val hχ⟩

end SanityCheck

end Papers.arxiv_2107_08276

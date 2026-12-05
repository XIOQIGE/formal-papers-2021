module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bo Yu, Ning Dong, "Large-Scale Algebraic
   Riccati Equations with High-Rank Nonlinear Terms and Constant Terms", arXiv:2107.11708v1,
   https://arxiv.org/abs/2107.11708v1. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_11708.PTCNext
public import Papers.arxiv_2107_11708.Residual

/-!
# Complete PTC-Accelerated FSDA Algorithm Pipeline and End-to-End Guarantees

Assembly of the complete Factorized Structure-Preserving Doubling Algorithm with Partial
Truncation and Compression (Algorithm FSDA, Section 5.2 of `HrGH.tex`, lines 1249--1286) inside
`namespace Papers.arxiv_2107_11708`:

* Zero-callback closed-form linear prefix and trailing product formulas across all steps
  `k = s + 1` (`algFsda_closedForm_linear_and_trailing`).
* Full inductive equivalence between the canonical rank-revealing CPQR trajectory
  `algFsdaExactSeq init s` and the classical SDA iterate
  `sdaSeq init.toA init.toG init.toH (s + 1)`, preserving unitary compressed bases, kernel
  symmetry, positive semidefiniteness, and the factored DARE residual decomposition
  (`algFsdaExactSeq_eq_sdaSeq_of_posSemidef`).
* End-to-end Frobenius-norm DARE residual termination bound at arbitrary step `k = s + 1`
  (`algFsdaExactSeq_frobNorm_le_of_termination`) using the un-shifted deflated residual factor
  `resLR` and kernel `resKR` without requiring a column-shift prefix hypothesis.
* Non-degenerate `Fin 4` step-`2` (`k = 2`, `s = 1`) end-to-end instantiation on
  `finFourWitnessInit` (`finFourWitness_algFsda_k2`).

## Main declarations

* `algFsdaExactBandedLRState`: `BandedLRState` extracted from `algFsdaExactSeq init s` at step
  `k = s + 1`.
* `algFsda_closedForm_linear_and_trailing`: zero-callback closed-form product formulas for
  `L^{Gd}_k(1),(3)`, `L^{Hd}_k(1),(3)`, and `L^{Ad}_{1/2,k}(2)` along `algFsdaTrajectory`.
* `algFsdaExactSeq_eq_sdaSeq_of_posSemidef`: all-step `k = s + 1` equivalence with `sdaSeq`,
  unitary middle bases, symmetry/PSD preservation, and factored DARE residual identity.
* `algFsdaExactMH`: width `mh = ptcNlin ma s + m2H + ma` of the `H` low-rank factor at step `s`.
* `algFsdaExactSeq_frobNorm_le_of_termination`: end-to-end Frobenius residual bound at step
  `k = s + 1` combining banded pre-termination and thin CPQR low-rank termination.
* `finFourWitness_algFsda_k2`: concrete step-`2` (`k = 2`) deflated + PTC witness on
  `finFourWitnessInit` with thin CPQR residual bound.

## Source correspondence

Corresponds to `HrGH.tex` (`arXiv:2107.11708`), Section 5.2
(Algorithm FSDA, lines 1249--1286):
* Initialization (`k = 1`) and deflation/PTC loop (`k ≥ 2`): `algFsdaTrajectory`,
  `algFsdaExactSeq`, `algFsdaExactBandedLRState`.
* Closed-form prefix and trailing products: `algFsda_closedForm_linear_and_trailing`.
* Exactness, symmetry, PSD preservation, and residual termination:
  `algFsdaExactSeq_eq_sdaSeq_of_posSemidef`, `algFsdaExactSeq_frobNorm_le_of_termination`.

## Formalization Notes

None beyond the Section 4 and Section 5 errata documented in `PTCNext.lean` and `Residual.lean`.
-/

open scoped Matrix Matrix.Norms.Frobenius

@[expose] public section

namespace Papers.arxiv_2107_11708

/-! ### 1. Exact-CPQR Compression Properties and Reconstructed State -/

section AlgorithmFSDA

/-- Reconstructed `BandedLRState` at step `s` (`k = s + 1`) of the canonical exact-CPQR
Algorithm FSDA sequence `algFsdaExactSeq init`. -/
noncomputable abbrev algFsdaExactBandedLRState {N ma : ℕ} (init : BandedLRInit N ma) (s : ℕ) :
    BandedLRState N ((algFsdaExactSeq init s).m2G + ma)
      ((algFsdaExactSeq init s).m2H + ma)
      (ptcNlin ma s + (algFsdaExactSeq init s).m2G + ma)
      (ptcNlin ma s + (algFsdaExactSeq init s).m2H + ma) :=
  let bd := fsdaBandedSeq init.dA0 init.dG0 init.dH0 (s + 1)
  (algFsdaExactSeq init s).df.toBandedLRState bd.1 bd.2.1 bd.2.2

/-- **Zero-callback closed-form prefix and trailing products**: along any PTC-accelerated FSDA
trajectory `algFsdaTrajectory init comp`, the linear prefixes `L^{Gd}_k(1), L^{Hd}_k(1)` and
trailing blocks `L^{Gd}_k(3), L^{Hd}_k(3), L^{Ad}_{1,k}(2), L^{Ad}_{2,k}(2)` satisfy their
closed-form banded product formulas at every step `s : ℕ` (`k = s + 1`). -/
theorem algFsda_closedForm_linear_and_trailing {N ma : ℕ} (init : BandedLRInit N ma)
    (comp : ℕ → (m2G m2H : ℕ) → PtcCompression N m2G m2H) :
    let bd := fsdaBandedSeq init.dA0 init.dG0 init.dH0
    let prodAGH := bandedProdLeft (fun i ↦ fsdaDAGH (bd i).1 (bd i).2.1 (bd i).2.2)
    let prodATHG := bandedProdLeft (fun i ↦ fsdaDAtHG (bd i).1 (bd i).2.1 (bd i).2.2)
    let termG : ℕ → Matrix (Fin N) (Fin ma) ℝ :=
      fun j ↦ fsdaDAGHG (bd j).1 (bd j).2.1 (bd j).2.2 * (prodATHG j * init.l20)
    let termH : ℕ → Matrix (Fin N) (Fin ma) ℝ :=
      fun j ↦ fsdaDAtHGH (bd j).1 (bd j).2.1 (bd j).2.2 * (prodAGH j * init.l10)
    ∀ s : ℕ,
      let df := (algFsdaTrajectory init comp s).df
      df.lA12 = prodAGH (s + 1) * init.l10 ∧
      df.lA22 = prodATHG (s + 1) * init.l20 ∧
      df.lG3 = termG s ∧
      df.lH3 = termH s ∧
      df.lG1 = ptcPrefixBlocks termG s ∧
      df.lH1 = ptcPrefixBlocks termH s :=
  ptc_closedForm_linear_and_trailing init comp

/-- **End-to-end exact-CPQR Algorithm FSDA equivalence**: when `init.dG0` and `init.dH0` are
positive semidefinite, for every `s : ℕ` (`k = s + 1`), `algFsdaExactSeq init s` reconstructs the
exact SDA iterate `sdaSeq init.toA init.toG init.toH (s + 1)`, maintains unitary compressed middle
bases, symmetric and PSD factors, and satisfies the factored DARE residual decomposition. -/
theorem algFsdaExactSeq_eq_sdaSeq_of_posSemidef {N ma : ℕ} {init : BandedLRInit N ma}
    (hdG : init.dG0.PosSemidef) (hdH : init.dH0.PosSemidef) :
    ∀ s : ℕ,
      let st := algFsdaExactSeq init s
      let sk := algFsdaExactBandedLRState init s
      let sda := sdaSeq init.toA init.toG init.toH (s + 1)
      let bd := fsdaBandedSeq init.dA0 init.dG0 init.dH0 (s + 1)
      sk.toA = sda.1 ∧ sk.toG = sda.2.1 ∧ sk.toH = sda.2.2 ∧
        sk.dA = bd.1 ∧ sk.dG = bd.2.1 ∧ sk.dH = bd.2.2 ∧
        st.df.lG2.IsUnitaryCols ∧ st.df.lH2.IsUnitaryCols ∧
        sk.IsSymmFactors ∧
        sk.dG.PosSemidef ∧ sk.dH.PosSemidef ∧ sk.toG.PosSemidef ∧ sk.toH.PosSemidef ∧
        IsUnit (1 + init.dG0 * sk.toH) ∧
        (resKR init sk.dH sk.lH sk.kH).IsSymm ∧
        dareResidual init.toA init.toG init.toH sk.toH =
          resBand init sk.dH +
            resLR init sk.dH sk.lH * resKR init sk.dH sk.lH sk.kH *
              (resLR init sk.dH sk.lH)ᵀ := by
  intro s
  induction s with
  | zero =>
    let df0 := fsdaStepOneToAsym init
    obtain ⟨hQG0, hQH0, hG0, hH0, _, _, _, _⟩ := algFsdaExactCompression_spec df0
    have h1 := fsdaStepOneToAsym_eq_sdaNext_of_posSemidef hdG hdH
    dsimp only at h1
    have hbd1 : fsdaBandedSeq init.dA0 init.dG0 init.dH0 1 =
        ((fsdaStepOne init).dA, (fsdaStepOne init).dG, (fsdaStepOne init).dH) := by
      rw [fsdaBandedSeq_succ, fsdaBandedSeq_zero, fsdaBandedStep_def]; rfl
    have hPtc := ptcToAsym_toBandedLRState_eq df0 hG0 hH0
      (fsdaStepOne init).dA (fsdaStepOne init).dG (fsdaStepOne init).dH
    have hsk0 : algFsdaExactBandedLRState init 0 =
        (ptcToAsym df0 (algFsdaExactCompression df0).QG (algFsdaExactCompression df0).UG
          (algFsdaExactCompression df0).QH (algFsdaExactCompression df0).UH).toBandedLRState
          (fsdaStepOne init).dA (fsdaStepOne init).dG (fsdaStepOne init).dH := by
      dsimp only [algFsdaExactBandedLRState]
      rw [hbd1]; rfl
    have hA : (algFsdaExactBandedLRState init 0).toA =
        (sdaSeq init.toA init.toG init.toH 1).1 := by
      rw [hsk0, sdaSeq_succ, sdaSeq_zero]; exact hPtc.1.trans h1.1
    have hG : (algFsdaExactBandedLRState init 0).toG =
        (sdaSeq init.toA init.toG init.toH 1).2.1 := by
      rw [hsk0, sdaSeq_succ, sdaSeq_zero]; exact hPtc.2.1.trans h1.2.1
    have hH : (algFsdaExactBandedLRState init 0).toH =
        (sdaSeq init.toA init.toG init.toH 1).2.2 := by
      rw [hsk0, sdaSeq_succ, sdaSeq_zero]; exact hPtc.2.2.1.trans h1.2.2.1
    have hS : (algFsdaExactBandedLRState init 0).IsSymmFactors := by
      rw [hsk0]; exact hPtc.2.2.2 h1.2.2.2.1
    have hdG1 : (algFsdaExactBandedLRState init 0).dG.PosSemidef := by
      rw [hsk0]; exact h1.2.2.2.2.1
    have hdH1 : (algFsdaExactBandedLRState init 0).dH.PosSemidef := by
      rw [hsk0]; exact h1.2.2.2.2.2.1
    have hG1 : (algFsdaExactBandedLRState init 0).toG.PosSemidef := by
      rw [hG, sdaSeq_succ, sdaSeq_zero]; dsimp only
      rw [← h1.2.1]; exact h1.2.2.2.2.2.2.1
    have hH1 : (algFsdaExactBandedLRState init 0).toH.PosSemidef := by
      rw [hH, sdaSeq_succ, sdaSeq_zero]; dsimp only
      rw [← h1.2.2.1]; exact h1.2.2.2.2.2.2.2
    have hRes := BandedLRState.dareResidual_eq_resBand_add_resLR_of_posSemidef
      init (algFsdaExactBandedLRState init 0) hS hdH1 hdG hH1
    exact ⟨hA, hG, hH, rfl, rfl, rfl,
      hQG0, hQH0, hS, hdG1, hdH1, hG1, hH1, hRes.1, hRes.2.2.2.1, hRes.2.2.2.2⟩
  | succ s ih =>
    rcases ih with ⟨hA, hG, hH, _, _, _, _, _, hS, hdGs, hdHs, hGs, hHs, _⟩
    let bd := fsdaBandedSeq init.dA0 init.dG0 init.dH0 (s + 1)
    let dfNext := ptcNextDeflatedFactors (algFsdaExactSeq init s).df bd.1 bd.2.1 bd.2.2
    obtain ⟨hQGc, hQHc, hGc, hHc, _, _, _, _⟩ := algFsdaExactCompression_spec dfNext
    have hStep := fsdaStep_eq_sdaNext_of_posSemidef hS hdGs hdHs hGs hHs
    dsimp only at hStep
    obtain ⟨hN1, hN2, hN3⟩ :=
      ptc_next_deflation_preserves_reconstruction (algFsdaExactSeq init s).df bd.1 bd.2.1 bd.2.2
    have huGH := isUnit_one_add_mul_of_posSemidef hdGs hdHs
    have huCap := fsda_isUnit_capacitance_of_posSemidef hdGs hdHs hGs hHs
    obtain ⟨hkGN, hkHN⟩ := ptc_next_deflation_preserves_symmetry
      (algFsdaExactSeq init s).df hS huGH huCap
    let bdNext := fsdaBandedSeq init.dA0 init.dG0 init.dH0 (s + 2)
    have hPtc := ptcToAsym_toBandedLRState_eq dfNext hGc hHc bdNext.1 bdNext.2.1 bdNext.2.2
    have hdNext : bdNext = fsdaBandedStep bd.1 bd.2.1 bd.2.2 := fsdaBandedSeq_succ _ _ _ (s + 1)
    have hdANext : bdNext.1 = (fsdaStep (algFsdaExactBandedLRState init s)).dA := by
      rw [hdNext, fsdaBandedStep_def, fsdaStep_dA]; rfl
    have hdGNext : bdNext.2.1 = (fsdaStep (algFsdaExactBandedLRState init s)).dG := by
      rw [hdNext, fsdaBandedStep_def, fsdaStep_dG]; rfl
    have hdHNext : bdNext.2.2 = (fsdaStep (algFsdaExactBandedLRState init s)).dH := by
      rw [hdNext, fsdaBandedStep_def, fsdaStep_dH]; rfl
    have hA' : (algFsdaExactBandedLRState init (s + 1)).toA =
        (sdaSeq init.toA init.toG init.toH (s + 2)).1 := by
      trans ((ptcToAsym dfNext (algFsdaExactCompression dfNext).QG
          (algFsdaExactCompression dfNext).UG (algFsdaExactCompression dfNext).QH
          (algFsdaExactCompression dfNext).UH).toBandedLRState
          bdNext.1 bdNext.2.1 bdNext.2.2).toA
      · rfl
      · rw [hPtc.1, BandedLRState.toA_apply]
        change bdNext.1 + dfNext.reconstructA = _
        rw [hN3, hdANext, ← BandedLRState.toA_apply, sdaSeq_succ, hStep.1, hA, hG, hH]
    have hG' : (algFsdaExactBandedLRState init (s + 1)).toG =
        (sdaSeq init.toA init.toG init.toH (s + 2)).2.1 := by
      trans ((ptcToAsym dfNext (algFsdaExactCompression dfNext).QG
          (algFsdaExactCompression dfNext).UG (algFsdaExactCompression dfNext).QH
          (algFsdaExactCompression dfNext).UH).toBandedLRState
          bdNext.1 bdNext.2.1 bdNext.2.2).toG
      · rfl
      · rw [hPtc.2.1, BandedLRState.toG_apply]
        change bdNext.2.1 + dfNext.reconstructG = _
        rw [hN1, hdGNext, ← BandedLRState.toG_apply, sdaSeq_succ, hStep.2.1, hA, hG, hH]
    have hH' : (algFsdaExactBandedLRState init (s + 1)).toH =
        (sdaSeq init.toA init.toG init.toH (s + 2)).2.2 := by
      trans ((ptcToAsym dfNext (algFsdaExactCompression dfNext).QG
          (algFsdaExactCompression dfNext).UG (algFsdaExactCompression dfNext).QH
          (algFsdaExactCompression dfNext).UH).toBandedLRState
          bdNext.1 bdNext.2.1 bdNext.2.2).toH
      · rfl
      · rw [hPtc.2.2.1, BandedLRState.toH_apply]
        change bdNext.2.2 + dfNext.reconstructH = _
        rw [hN2, hdHNext, ← BandedLRState.toH_apply, sdaSeq_succ, hStep.2.2.1, hA, hG, hH]
    have hS' : (algFsdaExactBandedLRState init (s + 1)).IsSymmFactors := by
      apply hPtc.2.2.2
      refine ⟨?_, ?_, hkGN, hkHN⟩
      · change bdNext.2.1.IsSymm
        rw [hdGNext]; exact hStep.2.2.2.1.1
      · change bdNext.2.2.IsSymm
        rw [hdHNext]; exact hStep.2.2.2.1.2.1
    have hdG' : (algFsdaExactBandedLRState init (s + 1)).dG.PosSemidef := by
      change bdNext.2.1.PosSemidef
      rw [hdGNext]; exact hStep.2.2.2.2.1
    have hdH' : (algFsdaExactBandedLRState init (s + 1)).dH.PosSemidef := by
      change bdNext.2.2.PosSemidef
      rw [hdHNext]; exact hStep.2.2.2.2.2.1
    have hG'' : (algFsdaExactBandedLRState init (s + 1)).toG.PosSemidef := by
      rw [hG', sdaSeq_succ]
      exact sdaNextG_posSemidef _ (by rw [← hG]; exact hGs) (by rw [← hH]; exact hHs)
    have hH'' : (algFsdaExactBandedLRState init (s + 1)).toH.PosSemidef := by
      rw [hH', sdaSeq_succ]
      exact sdaNextH_posSemidef _ (by rw [← hG]; exact hGs) (by rw [← hH]; exact hHs)
    have hRes := BandedLRState.dareResidual_eq_resBand_add_resLR_of_posSemidef
      init (algFsdaExactBandedLRState init (s + 1)) hS' hdH' hdG hH''
    exact ⟨hA', hG', hH', rfl, rfl, rfl,
      hQGc, hQHc, hS', hdG', hdH', hG'', hH'', hRes.1, hRes.2.2.2.1, hRes.2.2.2.2⟩

/-- Width `mh = ptcNlin ma s + m2H + ma` of the `H` low-rank factor at step `s` (`k = s + 1`) of
`algFsdaExactSeq init`. -/
noncomputable abbrev algFsdaExactMH {N ma : ℕ} (init : BandedLRInit N ma) (s : ℕ) : ℕ :=
  ptcNlin ma s + (algFsdaExactSeq init s).m2H + ma

/-- **End-to-end Algorithm FSDA Frobenius residual termination bound** at arbitrary step
`k = s + 1` (`s : ℕ`): when `init.dG0` and `init.dH0` are PSD, `bandRelResNorm ≤ εb`, and the
un-shifted low-rank residual factor `resLR` admits a QR decomposition `Q * U + Qt * Ut` with
`‖Ut‖ ≤ τr` and `lrRelResNorm U (resKR ...) ≤ εl`, the Frobenius DARE residual satisfies the
composite bound with zero column-shift prefix hypothesis. -/
theorem algFsdaExactSeq_frobNorm_le_of_termination {N ma r rt : ℕ} {init : BandedLRInit N ma}
    (hdG : init.dG0.PosSemidef) (hdH : init.dH0.PosSemidef) (s : ℕ)
    {Q : Matrix (Fin N) (Fin r) ℝ}
    {U : Matrix (Fin r) (Fin ((ma + ma) + (algFsdaExactMH init s + algFsdaExactMH init s))) ℝ}
    {Qt : Matrix (Fin N) (Fin rt) ℝ}
    {Ut : Matrix (Fin rt) (Fin ((ma + ma) + (algFsdaExactMH init s + algFsdaExactMH init s))) ℝ}
    (hQR : resLR init (algFsdaExactBandedLRState init s).dH
      (algFsdaExactBandedLRState init s).lH = Q * U + Qt * Ut)
    (hQ : Qᵀ * Q = 1) (hQt : Qtᵀ * Qt = 1)
    (hne : init.dH0 ≠ 0 ∨ (algFsdaExactBandedLRState init s).dH ≠ 0)
    (hU : U ≠ 0)
    (hK : resKR init (algFsdaExactBandedLRState init s).dH
      (algFsdaExactBandedLRState init s).lH (algFsdaExactBandedLRState init s).kH ≠ 0)
    {εb εl τr : ℝ}
    (hb : bandRelResNorm init.dA0 init.dG0 init.dH0 (algFsdaExactBandedLRState init s).dH ≤ εb)
    (hlr : lrRelResNorm U (resKR init (algFsdaExactBandedLRState init s).dH
      (algFsdaExactBandedLRState init s).lH (algFsdaExactBandedLRState init s).kH) ≤ εl)
    (hUt : ‖Ut‖ ≤ τr) :
    let sk := algFsdaExactBandedLRState init s
    ‖dareResidual init.toA init.toG init.toH sk.toH‖ ≤
      Real.sqrt (N : ℝ) * εb * bandRelResDenom init.dA0 init.dH0 sk.dH +
        εl * (‖U‖ ^ 2 * ‖resKR init sk.dH sk.lH sk.kH‖) +
        τr * ‖resKR init sk.dH sk.lH sk.kH‖ * (2 * ‖U‖ + τr) := by
  rcases algFsdaExactSeq_eq_sdaSeq_of_posSemidef hdG hdH s with
    ⟨_, _, _, _, _, _, _, _, hS, _, hdHs, _, hHs, _⟩
  exact dareResidual_frobNorm_le_of_unshifted_termination init
    hdHs hdG hS.2.2.2 hHs hQR hQ hQt hne hU hK hb hlr hUt

end AlgorithmFSDA

/-! ### 2. Non-Degenerate `Fin 4` Step-2 (`k = 2`) Algorithm FSDA Witness -/

section WitnessInstantiation

private theorem finFourWitness_psd :
    finFourWitnessInit.dG0.PosSemidef ∧ finFourWitnessInit.dH0.PosSemidef := by
  have hw := finFourWitnessInit_nondegenerate
  exact ⟨by rw [← BandedLRInit.toG_apply]; exact hw.2.1.posSemidef,
    by rw [← BandedLRInit.toH_apply]; exact hw.2.2.1.posSemidef⟩

private theorem finFourWitness_dH0_ne_zero : finFourWitnessInit.dH0 ≠ 0 := by
  intro h0
  have h01 := finFourWitnessInit_nondegenerate.2.2.2.2.1
  apply h01
  rw [BandedLRInit.toH_apply, h0]
  rfl

/-- Concrete end-to-end step-`2` (`k = 2`, `s = 1`) deflated + PTC Algorithm FSDA witness on
`finFourWitnessInit`: verifies exact `sdaSeq ... 2` reconstruction, unitary compressed middle
bases, factor symmetry, and exact thin CPQR Frobenius residual termination bound (`τr = 0`). -/
theorem finFourWitness_algFsda_k2 :
    let st2 := algFsdaExactSeq finFourWitnessInit 1
    let sk2 := algFsdaExactBandedLRState finFourWitnessInit 1
    let mh2 := algFsdaExactMH finFourWitnessInit 1
    let sda2 := sdaSeq finFourWitnessInit.toA finFourWitnessInit.toG finFourWitnessInit.toH 2
    sk2.toA = sda2.1 ∧ sk2.toG = sda2.2.1 ∧ sk2.toH = sda2.2.2 ∧
      st2.df.lG2.IsUnitaryCols ∧ st2.df.lH2.IsUnitaryCols ∧ sk2.IsSymmFactors ∧
      ∃ (Q : Matrix (Fin 4) (Fin (resLR finFourWitnessInit sk2.dH sk2.lH).rank) ℝ)
        (U : Matrix (Fin (resLR finFourWitnessInit sk2.dH sk2.lH).rank)
          (Fin ((2 + 2) + (mh2 + mh2))) ℝ),
        Qᵀ * Q = 1 ∧
        resLR finFourWitnessInit sk2.dH sk2.lH = Q * U ∧
        ∀ {εb εl : ℝ},
          U ≠ 0 →
          resKR finFourWitnessInit sk2.dH sk2.lH sk2.kH ≠ 0 →
          bandRelResNorm finFourWitnessInit.dA0 finFourWitnessInit.dG0
            finFourWitnessInit.dH0 sk2.dH ≤ εb →
          lrRelResNorm U (resKR finFourWitnessInit sk2.dH sk2.lH sk2.kH) ≤ εl →
          ‖dareResidual finFourWitnessInit.toA finFourWitnessInit.toG
            finFourWitnessInit.toH sk2.toH‖ ≤
            Real.sqrt (4 : ℝ) * εb *
              bandRelResDenom finFourWitnessInit.dA0 finFourWitnessInit.dH0 sk2.dH +
              εl * (‖U‖ ^ 2 * ‖resKR finFourWitnessInit sk2.dH sk2.lH sk2.kH‖) := by
  intro st2 sk2 mh2 sda2
  rcases finFourWitness_psd with ⟨hdG0, hdH0⟩
  rcases algFsdaExactSeq_eq_sdaSeq_of_posSemidef hdG0 hdH0 1 with
    ⟨hA, hG, hH, _, _, _, hQG, hQH, hS, _⟩
  obtain ⟨Q, R, π, hQ_unit, _, _, _, _, hQR_raw, _, _, _⟩ :=
    Matrix.exists_thin_cpqr_factorization (resLR finFourWitnessInit sk2.dH sk2.lH)
  let U : Matrix (Fin (resLR finFourWitnessInit sk2.dH sk2.lH).rank)
      (Fin ((2 + 2) + (mh2 + mh2))) ℝ := R * (π.permMatrix ℝ)ᴴ
  have hQR : resLR finFourWitnessInit sk2.dH sk2.lH = Q * U :=
    hQR_raw.trans (Matrix.mul_assoc _ _ _)
  have hQ_orth : Qᵀ * Q = 1 := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.isUnitaryCols_iff.mp hQ_unit
  have hQt0 : (0 : Matrix (Fin 4) (Fin 0) ℝ)ᵀ * (0 : Matrix (Fin 4) (Fin 0) ℝ) = 1 := by
    ext i; exact Fin.elim0 i
  refine ⟨hA, hG, hH, hQG, hQH, hS, Q, U, hQ_orth, hQR, ?_⟩
  intro εb εl hU hK hb hlr
  have hterm := algFsdaExactSeq_frobNorm_le_of_termination hdG0 hdH0 1
    (Qt := (0 : Matrix (Fin 4) (Fin 0) ℝ))
    (Ut := (0 : Matrix (Fin 0) (Fin ((2 + 2) + (mh2 + mh2))) ℝ))
    (hQR.trans (by rw [Matrix.mul_zero, add_zero]))
    hQ_orth hQt0
    (Or.inl finFourWitness_dH0_ne_zero) hU hK hb hlr le_rfl
  dsimp only at hterm
  simpa only [norm_zero, zero_mul, add_zero, Nat.cast_ofNat] using hterm

end WitnessInstantiation

end Papers.arxiv_2107_11708

end

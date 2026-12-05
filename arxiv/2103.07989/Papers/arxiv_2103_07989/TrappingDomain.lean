module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitrii Rachinskii, Samiha Rouf, "Dynamics
   of SIR model with heterogeneous response to intervention policy", arXiv:2103.07989,
   https://arxiv.org/abs/2103.07989. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_07989.Heteroclinic
public import Papers.arxiv_2103_07989.NodeRegime

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Focus-Regime Trapping Domain `Q_ε`, Determinant `\label{Delta}`, and Global Bound `\label{III}`

Formalization of the trapping-domain invariance part of Appendix 6.4 (`\label{Delta}`–`\label{III}`,
lines 1052–1219) of Dmitrii Rachinskii and Samiha Rouf (`arXiv:2103.07989v1`), under standard Lean
axioms:

- `trappingDomain`, `initialNearInfectionFreeSet_subset_trappingDomain`: the focus-regime
  trapping region `Q_ε` bounded above by `E_* O_ε ∪ Γ_ε` and on the right by `I = I^ε_M`.
- `envelopePreisachDeterminant`, `envelopePreisachDeterminant_eq`,
  `envelopePreisachDeterminant_nonpos_on_perturbedArcGraph`: the determinant `\label{Delta}` and
  its sign `\label{Delta'}` along `Γ_ε`.
- `preisachSIRSolution_pos_and_sum_lt_one`, `trappingDomain_invariant`,
  `trappingDomain_fst_le_peakI`: strict positivity inside `(0, ∞)`, positive invariance of `Q_ε`
  for all SIR–Preisach solutions, and the global upper bound `I(t) ≤ I^ε_M` (`\label{III}`).
-/

public section

open Filter Matrix MeasureTheory Metric Set Topology
open scoped NNReal

namespace Papers.arxiv_2103_07989

/-! ### 1. Trapping Domain `Q_ε`, Determinant `\label{Delta}`, and Strict Positivity -/

/-- Focus-regime trapping domain `Q_ε` (Appendix 6.4, line 1209): states `(I, S)` in `ℝ²` with
`0 < I ≤ I^ε_M`, `0 < S`, `I + S ≤ 1`, and `S ≤ γ_ε(I)` on `[ε, I^ε_M]`. -/
def trappingDomain (Rnat Rint ρ : ℝ) {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q)
    (ε : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 < p.1 ∧ p.1 ≤ (perturbedPeak Rnat Rint ρ hq ε).1 ∧
    0 < p.2 ∧ p.1 + p.2 ≤ 1 ∧ (ε ≤ p.1 → p.2 ≤ perturbedArcGraph Rnat Rint ρ hq ε p.1)}

theorem trappingDomain_def (Rnat Rint ρ : ℝ) {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q)
    (ε : ℝ) :
    trappingDomain Rnat Rint ρ hq ε =
      {p : ℝ × ℝ | 0 < p.1 ∧ p.1 ≤ (perturbedPeak Rnat Rint ρ hq ε).1 ∧
        0 < p.2 ∧ p.1 + p.2 ≤ 1 ∧
        (ε ≤ p.1 → p.2 ≤ perturbedArcGraph Rnat Rint ρ hq ε p.1)} := by
  rfl

@[simp, grind =]
theorem mem_trappingDomain {Rnat Rint ρ : ℝ} {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q)
    {ε : ℝ} {p : ℝ × ℝ} :
    p ∈ trappingDomain Rnat Rint ρ hq ε ↔
      0 < p.1 ∧ p.1 ≤ (perturbedPeak Rnat Rint ρ hq ε).1 ∧
        0 < p.2 ∧ p.1 + p.2 ≤ 1 ∧
        (ε ≤ p.1 → p.2 ≤ perturbedArcGraph Rnat Rint ρ hq ε p.1) := by
  rfl

theorem trappingDomain_subset_sirSimplex (Rnat Rint ρ : ℝ) {q : ℝ × ℝ → ℝ}
    (hq : IsPreisachDensity q) (ε : ℝ) :
    trappingDomain Rnat Rint ρ hq ε ⊆ sirSimplex := fun _ hp ↦
  ⟨hp.1.le, hp.2.2.1.le, hp.2.2.2.1⟩

theorem trappingDomain_subset_openPosQuadrant (Rnat Rint ρ : ℝ) {q : ℝ × ℝ → ℝ}
    (hq : IsPreisachDensity q) (ε : ℝ) :
    trappingDomain Rnat Rint ρ hq ε ⊆ openPosQuadrant := fun _ hp ↦
  ⟨hp.1, hp.2.2.1⟩

theorem initialNearInfectionFreeSet_subset_trappingDomain {Rnat Rint ρ : ℝ}
    (hRint : 1 < Rint) (hR : Rint < Rnat) (hρ : 0 < ρ) (hρ₁ : ρ < 1)
    {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q) (hfoc : IsEnvelopeFocus hRint hR hρ hρ₁.le hq)
    {ε : ℝ} (hε : ε ∈ Ioo 0 (1 - 1 / Rint)) :
    initialNearInfectionFreeSet ε ⊆ trappingDomain Rnat Rint ρ hq ε := by
  intro p hp
  rw [mem_initialNearInfectionFreeSet] at hp
  obtain ⟨htM, _, _, _, _, hm, _, _⟩ := perturbedPeak_spec hRint hR hρ hρ₁ hq hfoc hε
  have hε_lt_M : ε < (perturbedPeak Rnat Rint ρ hq ε).1 := by
    have h0 := hm ⟨le_rfl, htM.le⟩ ⟨htM.le, le_rfl⟩ htM
    dsimp only at h0
    rwa [perturbedTrajectory_zero, ← perturbedPeak_def] at h0
  have hS_pos : 0 < p.2 := by
    have hinv : 0 < 1 / Rint := div_pos zero_lt_one (by linarith)
    linarith [hp.2.2, hε.2]
  exact ⟨hp.1, hp.2.1.trans (hp.2.2.le.trans hε_lt_M.le), hS_pos,
    by linarith [hp.2.1], fun hle ↦ absurd hle (by linarith [hp.2.1, hp.2.2])⟩

/-- Determinant `Δ` of the envelope vector field and Preisach vector field (`\label{Delta}`,
Appendix 6.4, line 1145). -/
noncomputable def envelopePreisachDeterminant (Rnat Rint ρ : ℝ) (q : ℝ × ℝ → ℝ)
    (R₀ I S : ℝ) : ℝ :=
  Matrix.det (Matrix.of fun i j : Fin 2 ↦
    match i, j with
    | 0, 0 => upperEnvelopeR0 Rnat Rint q I * S * I - I
    | 0, 1 => R₀ * S * I - I
    | 1, 0 => -upperEnvelopeR0 Rnat Rint q I * S * I + (1 - S) * ρ
    | 1, 1 => -R₀ * S * I + (1 - S) * ρ)

theorem envelopePreisachDeterminant_def (Rnat Rint ρ : ℝ) (q : ℝ × ℝ → ℝ) (R₀ I S : ℝ) :
    envelopePreisachDeterminant Rnat Rint ρ q R₀ I S =
      Matrix.det (Matrix.of fun i j : Fin 2 ↦
        match i, j with
        | 0, 0 => upperEnvelopeR0 Rnat Rint q I * S * I - I
        | 0, 1 => R₀ * S * I - I
        | 1, 0 => -upperEnvelopeR0 Rnat Rint q I * S * I + (1 - S) * ρ
        | 1, 1 => -R₀ * S * I + (1 - S) * ρ) := by
  rfl

/-- Exact factorization `Δ = S * I * (R̂⁰(I) - R₀) * ((1 - S) * ρ - I)` (`\label{Delta}`). -/
theorem envelopePreisachDeterminant_eq (Rnat Rint ρ : ℝ) (q : ℝ × ℝ → ℝ) (R₀ I S : ℝ) :
    envelopePreisachDeterminant Rnat Rint ρ q R₀ I S =
      S * I * (upperEnvelopeR0 Rnat Rint q I - R₀) * ((1 - S) * ρ - I) := by
  rw [envelopePreisachDeterminant_def, Matrix.det_fin_two]
  simp only [Matrix.of_apply]
  ring

private lemma upperEnvelopeR0_pos_of_pos {Rnat Rint : ℝ} (hRint : 0 < Rint) (hR : Rint ≤ Rnat)
    {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q) (I : ℝ) :
    0 < upperEnvelopeR0 Rnat Rint q I := by
  have hb := envelopeR0_bounds hR hq I
  linarith [hb.1, hb.2.1]

/-- Sign property `\label{Delta'}` on `Γ_ε`: `Δ ≤ 0` when `R₀ ≤ R̂⁰(I)`, and `Δ < 0` strictly
when `R₀ < R̂⁰(I)`. -/
theorem envelopePreisachDeterminant_nonpos_on_perturbedArcGraph {Rnat Rint ρ : ℝ}
    (hRint : 1 < Rint) (hR : Rint < Rnat) (hρ : 0 < ρ) (hρ₁ : ρ < 1)
    {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q) (hfoc : IsEnvelopeFocus hRint hR hρ hρ₁.le hq)
    {ε : ℝ} (hε : ε ∈ Ioo 0 (1 - 1 / Rint)) {I R₀ : ℝ}
    (hI : I ∈ Icc ε (perturbedPeak Rnat Rint ρ hq ε).1)
    (hRle : R₀ ≤ upperEnvelopeR0 Rnat Rint q I) :
    envelopePreisachDeterminant Rnat Rint ρ q R₀ I (perturbedArcGraph Rnat Rint ρ hq ε I) ≤ 0 ∧
      (R₀ < upperEnvelopeR0 Rnat Rint q I →
        envelopePreisachDeterminant Rnat Rint ρ q R₀ I
          (perturbedArcGraph Rnat Rint ρ hq ε I) < 0) := by
  set γ := perturbedArcGraph Rnat Rint ρ hq ε
  obtain ⟨_, _, _, _, h_cross, _, _, _⟩ :=
    perturbedPeak_spec hRint hR hρ hρ₁ hq hfoc hε
  obtain ⟨_, hγM, _, _, h_line, h_graph⟩ :=
    perturbedArcGraph_spec hRint hR hρ hρ₁ hq hfoc hε
  have hI_pos : 0 < I := hε.1.trans_le hI.1
  have hS_pos : 0 < γ I := by
    have hRpos := upperEnvelopeR0_pos_of_pos (by linarith) hR.le hq I
    rcases hI.2.eq_or_lt with hMeq | hMlt
    · dsimp [γ]; rw [hMeq, hγM, h_cross]
      exact div_pos zero_lt_one (upperEnvelopeR0_pos_of_pos (by linarith) hR.le hq _)
    · exact (div_pos zero_lt_one hRpos).trans (h_graph I ⟨hI.1, hMlt⟩).1
  have hln_neg : (1 - γ I) * ρ - I < 0 := h_line I hI
  rw [envelopePreisachDeterminant_eq]
  refine ⟨mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (mul_pos hS_pos hI_pos).le (sub_nonneg.mpr hRle)) hln_neg.le,
    fun hRlt ↦ mul_neg_of_pos_of_neg
      (mul_pos (mul_pos hS_pos hI_pos) (sub_pos.mpr hRlt)) hln_neg⟩

/-- Strict positivity of `I(t)`, `S(t)`, and `I(t) + S(t) < 1` for `t > 0` on SIR–Preisach
solutions starting in `sirSimplex` with `0 < I 0`. -/
theorem preisachSIRSolution_pos_and_sum_lt_one {Rnat Rint ρ : ℝ}
    (hR₀ : 0 ≤ Rint) (hR : Rint ≤ Rnat) (hρ : 0 < ρ) (hρ₁ : ρ < 1)
    {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q) {r₀ : (ℝ × ℝ) → ℝ} {I S : ℝ → ℝ}
    (hr₀ : IsCompatibleInit (I 0) r₀) (h0 : (I 0, S 0) ∈ sirSimplex)
    (hI0 : 0 < I 0) (hsol : IsPreisachSIRSolution Rnat Rint ρ q r₀ I S) :
    (∀ t ≥ 0, 0 < I t) ∧ (∀ t > 0, 0 < S t ∧ I t + S t < 1) ∧
      (0 < S 0 → ∀ t ≥ 0, 0 < S t) := by
  have hinv := sirSimplex_invariant hρ.le hρ₁.le hq hsol hr₀ h0
  have hsolD := hsol; rw [isPreisachSIRSolution_def] at hsolD
  have hI_pos : ∀ t ≥ 0, 0 < I t := fun t ht ↦ by
    have hle := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (V := fun s ↦ -I s)
      (V' := fun s ↦ -(preisachOp Rnat Rint q r₀ I s * S s * I s - I s))
      (a := 0) (b := t) (lam := 1) (hsolD.1.mono Icc_subset_Ici_self).neg
      (fun s hs ↦ ((hsolD.2.2 s hs.1).1.mono (Ici_subset_Ici.mpr hs.1)).neg)
      (fun s hs ↦ by
        have hsp := mem_sirSimplex_iff.mp (hinv s hs.1).1
        have hRs := (preisachOp_bounds hR hq hs.1
          (hsolD.1.mono Icc_subset_Ici_self) hr₀).1
        nlinarith [mul_nonneg (mul_nonneg (hR₀.trans hRs) hsp.2.1) hsp.1])
      ⟨ht, le_rfl⟩
    simp only [sub_zero, neg_mul] at hle
    have hexp : 0 < I 0 * Real.exp (-(1 * t)) := mul_pos hI0 (Real.exp_pos _)
    linarith
  let K : ℝ := Rnat + ρ
  have hK_pos : 0 < K := by dsimp [K]; linarith [hR₀.trans hR]
  have hS_pos_of_pos : ∀ {a : ℝ}, 0 ≤ a → 0 < S a → ∀ t ≥ a, 0 < S t := by
    intro a ha hSa t ht
    have hcont : ContinuousOn (fun s ↦ S s * Real.exp (K * s)) (Icc a t) :=
      (hsolD.2.1.mono fun s (hs : s ∈ Icc a t) ↦ ha.trans hs.1).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
    have hmono : MonotoneOn (fun s ↦ S s * Real.exp (K * s)) (Icc a t) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a t) hcont
        (f' := fun s ↦ ((-preisachOp Rnat Rint q r₀ I s * S s * I s - ρ * S s + ρ) +
          K * S s) * Real.exp (K * s))
        (fun s hs ↦ by
          have hs0 : 0 ≤ s := ha.trans (interior_subset hs).1
          have hexp : HasDerivWithinAt (fun u ↦ Real.exp (K * u)) (K * Real.exp (K * s))
              (Icc a t) s := by
            have hl : HasDerivAt (fun u : ℝ ↦ K * u) K s :=
              ((hasDerivAt_id' s).const_mul K).congr_deriv (mul_one K)
            exact ((Real.hasDerivAt_exp (K * s)).comp s hl).hasDerivWithinAt.congr_deriv
              (mul_comm _ _)
          exact (((hsolD.2.2 s hs0).2.mono fun u (hu : u ∈ Icc a t) ↦ ha.trans hu.1).mul
            hexp).mono interior_subset |>.congr_deriv (by ring))
        (fun s hs ↦ by
          have hs0 : 0 ≤ s := ha.trans (interior_subset hs).1
          have hsp := mem_sirSimplex_iff.mp (hinv s hs0).1
          have hRb := preisachOp_bounds hR hq hs0 (hsolD.1.mono Icc_subset_Ici_self) hr₀
          have hRI : preisachOp Rnat Rint q r₀ I s * I s ≤ Rnat := by
            have hI1 : I s ≤ 1 := by linarith [hsp.2.1, hsp.2.2]
            calc preisachOp Rnat Rint q r₀ I s * I s ≤ Rnat * 1 :=
                  mul_le_mul hRb.2 hI1 hsp.1 (hR₀.trans hR)
              _ = Rnat := mul_one Rnat
          have hfac : (-preisachOp Rnat Rint q r₀ I s * S s * I s - ρ * S s + ρ) + K * S s =
              (K - ρ - preisachOp Rnat Rint q r₀ I s * I s) * S s + ρ := by ring
          rw [hfac]
          exact mul_nonneg (add_nonneg (mul_nonneg (by dsimp [K]; linarith) hsp.2.1) hρ.le)
            (Real.exp_pos _).le)
    have hle := hmono ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
    exact pos_of_mul_pos_left ((mul_pos hSa (Real.exp_pos _)).trans_le hle) (Real.exp_pos _).le
  have hS_pos_gt : ∀ t > 0, 0 < S t := fun t ht ↦ by
    let g : ℝ → ℝ := fun s ↦ S s * Real.exp (K * s)
    have hcont : ContinuousOn g (Icc 0 t) :=
      (hsolD.2.1.mono Icc_subset_Ici_self).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
    have hmono : StrictMonoOn g (Icc 0 t) :=
      strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 t) hcont
        (f' := fun s ↦ ((-preisachOp Rnat Rint q r₀ I s * S s * I s - ρ * S s + ρ) +
          K * S s) * Real.exp (K * s))
        (fun s hs ↦ by
          have hs0 : 0 ≤ s := (interior_subset hs).1
          have hexp : HasDerivWithinAt (fun u ↦ Real.exp (K * u)) (K * Real.exp (K * s))
              (Icc 0 t) s := by
            have hl : HasDerivAt (fun u : ℝ ↦ K * u) K s :=
              ((hasDerivAt_id' s).const_mul K).congr_deriv (mul_one K)
            exact ((Real.hasDerivAt_exp (K * s)).comp s hl).hasDerivWithinAt.congr_deriv
              (mul_comm _ _)
          exact (((hsolD.2.2 s hs0).2.mono Icc_subset_Ici_self).mul hexp).mono
            interior_subset |>.congr_deriv (by ring))
        (fun s hs ↦ by
          have hs0 : 0 ≤ s := (interior_subset hs).1
          have hsp := mem_sirSimplex_iff.mp (hinv s hs0).1
          have hRb := preisachOp_bounds hR hq hs0 (hsolD.1.mono Icc_subset_Ici_self) hr₀
          have hRI : preisachOp Rnat Rint q r₀ I s * I s ≤ Rnat := by
            have hI1 : I s ≤ 1 := by linarith [hsp.2.1, hsp.2.2]
            calc preisachOp Rnat Rint q r₀ I s * I s ≤ Rnat * 1 :=
                  mul_le_mul hRb.2 hI1 hsp.1 (hR₀.trans hR)
              _ = Rnat := mul_one Rnat
          have hfac : (-preisachOp Rnat Rint q r₀ I s * S s * I s - ρ * S s + ρ) + K * S s =
              (K - ρ - preisachOp Rnat Rint q r₀ I s * I s) * S s + ρ := by ring
          rw [hfac]
          exact mul_pos (add_pos_of_nonneg_of_pos
            (mul_nonneg (by dsimp [K]; linarith) hsp.2.1) hρ) (Real.exp_pos _))
    have hlt := hmono ⟨le_rfl, ht.le⟩ ⟨ht.le, le_rfl⟩ ht
    have h0nn : 0 ≤ g 0 := by
      dsimp [g]; rw [mul_zero, Real.exp_zero, mul_one]; exact (mem_sirSimplex_iff.mp h0).2.1
    exact pos_of_mul_pos_left (h0nn.trans_lt hlt) (Real.exp_pos _).le
  have hsum_lt : ∀ t > 0, I t + S t < 1 := fun t ht ↦ by
    let W : ℝ → ℝ := fun s ↦ (1 - I s - S s) * Real.exp (ρ * s)
    have hW_cont : ContinuousOn W (Icc 0 t) :=
      ((continuousOn_const.sub (hsolD.1.mono Icc_subset_Ici_self)).sub
        (hsolD.2.1.mono Icc_subset_Ici_self)).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
    have hW_mono : StrictMonoOn W (Icc 0 t) :=
      strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 t) hW_cont
        (f' := fun s ↦ (1 - ρ) * I s * Real.exp (ρ * s))
        (fun s hs ↦ by
          have hs0 : 0 ≤ s := (interior_subset hs).1
          have h1 : HasDerivWithinAt (fun u ↦ 1 - I u - S u)
              (-(preisachOp Rnat Rint q r₀ I s * S s * I s - I s) -
                (-preisachOp Rnat Rint q r₀ I s * S s * I s - ρ * S s + ρ))
              (Icc 0 t) s :=
            (((hasDerivWithinAt_const s (Icc 0 t) 1).sub
              ((hsolD.2.2 s hs0).1.mono Icc_subset_Ici_self)).sub
              ((hsolD.2.2 s hs0).2.mono Icc_subset_Ici_self)).congr_deriv (by ring)
          have h2 : HasDerivWithinAt (fun u ↦ Real.exp (ρ * u)) (ρ * Real.exp (ρ * s))
              (Icc 0 t) s := by
            have hl : HasDerivAt (fun u : ℝ ↦ ρ * u) ρ s :=
              ((hasDerivAt_id' s).const_mul ρ).congr_deriv (mul_one ρ)
            exact ((Real.hasDerivAt_exp (ρ * s)).comp s hl).hasDerivWithinAt.congr_deriv
              (mul_comm _ _)
          exact ((h1.mul h2).mono interior_subset).congr_deriv (by ring))
        (fun s hs ↦ mul_pos (mul_pos (sub_pos.mpr hρ₁)
          (hI_pos s (interior_subset hs).1)) (Real.exp_pos _))
    have hW0 : 0 ≤ W 0 := by
      dsimp [W]; rw [mul_zero, Real.exp_zero, mul_one]; linarith [(mem_sirSimplex_iff.mp h0).2.2]
    have hlt := hW0.trans_lt (hW_mono ⟨le_rfl, ht.le⟩ ⟨ht.le, le_rfl⟩ ht)
    linarith [pos_of_mul_pos_left hlt (Real.exp_pos _).le]
  exact ⟨hI_pos, fun t ht ↦ ⟨hS_pos_gt t ht, hsum_lt t ht⟩,
    fun hS0 t ht ↦ hS_pos_of_pos le_rfl hS0 t ht⟩

/-! ### 2. Perturbed Arc Helpers, Coincidence, and `Q_ε` Invariance (`\label{III}`) -/

private lemma nhdsGE_ball {P : ℝ → Prop} {t₀ : ℝ} (h : ∀ᶠ t in 𝓝[Ici t₀] t₀, P t) :
    ∃ δ > 0, ∀ t ∈ Ico t₀ (t₀ + δ), P t := by
  obtain ⟨δ, hδ, hm⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp h)
  exact ⟨δ, hδ, fun t ht ↦
    hm (by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]; linarith [ht.2]) ht.1⟩

private lemma nhdsGT_ball {P : ℝ → Prop} {t₀ : ℝ} (h : ∀ᶠ t in 𝓝[>] t₀, P t) :
    ∃ δ > 0, ∀ t ∈ Ioo t₀ (t₀ + δ), P t := by
  obtain ⟨δ, hδ, hm⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp h)
  exact ⟨δ, hδ, fun t ht ↦
    hm (by rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht.1)]; linarith [ht.2]) ht.1⟩

private lemma hasDerivAt_slope_right_lt_zero {f : ℝ → ℝ} {t₀ f' : ℝ}
    (hf : HasDerivWithinAt f f' (Ici t₀) t₀) (hf0 : f t₀ = 0) (hf' : f' < 0) :
    ∃ δ > 0, ∀ t ∈ Ioo t₀ (t₀ + δ), f t < 0 := by
  have hlim : Tendsto (slope f t₀) (𝓝[>] t₀) (𝓝 f') :=
    (hasDerivWithinAt_iff_tendsto_slope.mp hf).mono_left
      (nhdsWithin_mono t₀ fun _ (ht : t₀ < _) ↦ ⟨ht.le, ne_of_gt ht⟩)
  obtain ⟨δ, hδ, hm⟩ := nhdsGT_ball (hlim.eventually (Iio_mem_nhds hf'))
  refine ⟨δ, hδ, fun t ht ↦ ?_⟩
  have hsl := hm t ht
  rw [slope_def_field, hf0, sub_zero, div_lt_iff₀ (sub_pos.mpr ht.1), zero_mul] at hsl
  exact hsl

private lemma hasDerivAt_slope_right_le_bound {f : ℝ → ℝ} {t₀ f' B : ℝ}
    (hf : HasDerivWithinAt f f' (Ici t₀) t₀) (hB : f' < B) :
    ∃ δ > 0, ∀ t ∈ Ioo t₀ (t₀ + δ), f t - f t₀ ≤ B * (t - t₀) := by
  have hlim : Tendsto (slope f t₀) (𝓝[>] t₀) (𝓝 f') :=
    (hasDerivWithinAt_iff_tendsto_slope.mp hf).mono_left
      (nhdsWithin_mono t₀ fun _ (ht : t₀ < _) ↦ ⟨ht.le, ne_of_gt ht⟩)
  obtain ⟨δ, hδ, hm⟩ := nhdsGT_ball (hlim.eventually (Iio_mem_nhds hB))
  refine ⟨δ, hδ, fun t ht ↦ ?_⟩
  have hsl := (hm t ht).le
  rwa [slope_def_field, div_le_iff₀ (sub_pos.mpr ht.1)] at hsl

private lemma hasDerivWithinAt_lip_comp_zero {f g : ℝ → ℝ} {S : Set ℝ} {t₀ L : ℝ}
    (hg : ∀ u v, |g u - g v| ≤ L * |u - v|) (hf : HasDerivWithinAt f 0 S t₀) :
    HasDerivWithinAt (fun t ↦ g (f t)) 0 S t₀ := by
  rw [hasDerivWithinAt_iff_tendsto_slope] at hf ⊢
  refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using
        (tendsto_const_nhds (x := L)).mul (tendsto_zero_iff_norm_tendsto_zero.mp hf))
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Eventually.of_forall fun t ↦ ?_)
  simp only [slope_def_field, Real.norm_eq_abs, abs_div]
  calc |g (f t) - g (f t₀)| / |t - t₀|
      ≤ (L * |f t - f t₀|) / |t - t₀| :=
        div_le_div_of_nonneg_right (hg (f t) (f t₀)) (abs_nonneg _)
    _ = L * (|f t - f t₀| / |t - t₀|) := by ring

/-- Global forward ODE solution property of `perturbedTrajectory` on `sirSimplex`. -/
theorem perturbedTrajectory_isGlobalForwardODESol {Rnat Rint ρ : ℝ}
    (hRint : 1 < Rint) (hR : Rint < Rnat) (hρ : 0 < ρ) (hρ₁ : ρ < 1)
    {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q) {ε : ℝ} (hε : ε ∈ Ioo 0 (1 - 1 / Rint)) :
    ODE.IsGlobalForwardODESol (envelopeSIRField Rnat Rint ρ q) sirSimplex (ε, 1 - ε)
      (perturbedTrajectory Rnat Rint ρ hq ε) := by
  have hinv : 0 < 1 / Rint := div_pos zero_lt_one (by linarith)
  have hfwd := existsUnique_globalForwardODESol_envelopeSIRField_sirSimplex (by linarith) hR.le
    hρ.le hρ₁.le hq (x₀ := (ε, 1 - ε)) ⟨hε.1.le, by linarith [hε.2], by linarith⟩
  obtain ⟨y, hy, _⟩ := hfwd
  have hy_eq : ∀ t ≥ 0, perturbedTrajectory Rnat Rint ρ hq ε t = y t := fun t ht ↦ by
    have heq := TauCeti.eq_flowOfLipschitz_of_isIntegralCurveOn
      (lipschitzWith_clampedEnvelopeSIRField Rnat Rint ρ hq) (s := Icc 0 t)
      (fun s hs ↦ by
        change HasDerivWithinAt y (clampedEnvelopeSIRField Rnat Rint ρ q (y s)) (Icc 0 t) s
        rw [clampedEnvelopeSIRField_eq_of_mem_sirSimplex Rnat Rint ρ q (hy.mem_domain hs.1)]
        exact (hy.hasDerivWithinAt hs.1).mono Icc_subset_Ici_self)
      (by rw [uIcc_of_le ht])
    rw [hy.apply_zero] at heq
    rw [perturbedTrajectory_def, ← heq]
  refine ⟨perturbedTrajectory_zero Rnat Rint ρ hq ε,
    fun t ht ↦ hy_eq t ht ▸ hy.mem_domain ht, fun t ht ↦ ?_⟩
  have hcl := ((TauCeti.hasDerivAt_flowOfLipschitz
    (lipschitzWith_clampedEnvelopeSIRField Rnat Rint ρ hq) (ε, 1 - ε) t).hasDerivWithinAt
    (s := Ici 0)).congr (fun s _ ↦ perturbedTrajectory_def Rnat Rint ρ hq ε s)
    (perturbedTrajectory_def Rnat Rint ρ hq ε t)
  rw [← perturbedTrajectory_def Rnat Rint ρ hq ε t] at hcl
  have hmem : perturbedTrajectory Rnat Rint ρ hq ε t ∈ sirSimplex := hy_eq t ht ▸ hy.mem_domain ht
  rwa [clampedEnvelopeSIRField_eq_of_mem_sirSimplex Rnat Rint ρ q hmem] at hcl

/-- `perturbedArcGraph` is strictly decreasing on `[ε, I^ε_M]`. -/
theorem perturbedArcGraph_strictAntiOn {Rnat Rint ρ : ℝ}
    (hRint : 1 < Rint) (hR : Rint < Rnat) (hρ : 0 < ρ) (hρ₁ : ρ < 1)
    {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q) (hfoc : IsEnvelopeFocus hRint hR hρ hρ₁.le hq)
    {ε : ℝ} (hε : ε ∈ Ioo 0 (1 - 1 / Rint)) :
    StrictAntiOn (perturbedArcGraph Rnat Rint ρ hq ε)
      (Icc ε (perturbedPeak Rnat Rint ρ hq ε).1) := by
  set x := perturbedTrajectory Rnat Rint ρ hq ε
  set tM := perturbedPeakTime Rnat Rint ρ hq ε
  set M_ε := perturbedPeak Rnat Rint ρ hq ε
  set γ := perturbedArcGraph Rnat Rint ρ hq ε
  obtain ⟨htM, _, _, h_above, _, hm, h_line, _⟩ :=
    perturbedPeak_spec hRint hR hρ hρ₁ hq hfoc hε
  obtain ⟨_, _, _, hγ_eq, _, _⟩ :=
    perturbedArcGraph_spec hRint hR hρ hρ₁ hq hfoc hε
  have hx_sol := perturbedTrajectory_isGlobalForwardODESol hRint hR hρ hρ₁ hq hε
  have hS_anti : StrictAntiOn (fun t ↦ (x t).2) (Icc 0 tM) :=
    strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc 0 tM)
      (continuous_snd.comp_continuousOn (hx_sol.continuousOn.mono Icc_subset_Ici_self))
      (fun t ht ↦ ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t
        (hx_sol.hasDerivWithinAt (interior_subset ht).1)).mono
        (interior_subset.trans Icc_subset_Ici_self))
      (fun t ht ↦ by
        have ht_icc := interior_subset ht
        rw [interior_Icc] at ht
        have hI_pos : 0 < (x t).1 := by
          have hlt := hm ⟨le_rfl, htM.le⟩ ht_icc ht.1
          dsimp only at hlt; rw [perturbedTrajectory_zero] at hlt
          exact hε.1.trans hlt
        have hRS_nn : 0 ≤ upperEnvelopeR0 Rnat Rint q (x t).1 * (x t).2 - 1 := by
          have hRp := upperEnvelopeR0_pos_of_pos (by linarith) hR.le hq (x t).1
          have hlt := h_above t ⟨ht.1.le, ht.2⟩
          have := mul_lt_mul_of_pos_left hlt hRp
          rw [mul_one_div_cancel hRp.ne'] at this; linarith
        have hln := h_line t ht_icc
        change (envelopeSIRField Rnat Rint ρ q (x t)).2 < 0
        rw [envelopeSIRField_snd]
        nlinarith)
  have hsurj : SurjOn (fun t ↦ (x t).1) (Icc 0 tM) (Icc ε M_ε.1) := by
    have h0 : (x 0).1 = ε := by simp [x]
    have hM : (x tM).1 = M_ε.1 := (congrArg Prod.fst (perturbedPeak_def Rnat Rint ρ hq ε)).symm
    rw [← h0, ← hM]
    exact intermediate_value_Icc htM.le
      (continuous_fst.comp_continuousOn (hx_sol.continuousOn.mono Icc_subset_Ici_self))
  intro I₁ hI₁ I₂ hI₂ hlt
  obtain ⟨t₁, ht₁, ht₁_eq⟩ := hsurj hI₁
  obtain ⟨t₂, ht₂, ht₂_eq⟩ := hsurj hI₂
  dsimp only at ht₁_eq ht₂_eq
  have ht12 : t₁ < t₂ := by
    by_contra hge
    have hle := hm.monotoneOn ht₂ ht₁ (not_lt.mp hge)
    change (x t₂).1 ≤ (x t₁).1 at hle; linarith
  have hS1 := hγ_eq t₁ ht₁
  have hS2 := hγ_eq t₂ ht₂
  change (x t₁).2 = γ (x t₁).1 at hS1
  change (x t₂).2 = γ (x t₂).1 at hS2
  rw [ht₁_eq] at hS1; rw [ht₂_eq] at hS2; rw [← hS1, ← hS2]
  exact hS_anti ht₁ ht₂ ht12

/-- Linearized affine-below-diagonal extension of `perturbedArcGraph` on `ℝ`, with two-sided
`HasDerivAt` at every point of `[ε, I^ε_M)` and strict separation `1 - u < γ_ext u` for
`u < ε`. -/
theorem perturbedArcGraph_ext_hasDerivAt {Rnat Rint ρ : ℝ}
    (hRint : 1 < Rint) (hR : Rint < Rnat) (hρ : 0 < ρ) (hρ₁ : ρ < 1)
    {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q) (hfoc : IsEnvelopeFocus hRint hR hρ hρ₁.le hq)
    {ε : ℝ} (hε : ε ∈ Ioo 0 (1 - 1 / Rint)) {u₀ : ℝ}
    (hu₀ : u₀ ∈ Ico ε (perturbedPeak Rnat Rint ρ hq ε).1) :
    let γ := perturbedArcGraph Rnat Rint ρ hq ε
    let M_ε := perturbedPeak Rnat Rint ρ hq ε
    let γ_ext : ℝ → ℝ := fun u ↦
      if u < ε then γ ε + envelopePhaseSlope Rnat Rint ρ q ε (γ ε) * (u - ε)
      else if M_ε.1 < u then γ M_ε.1 else γ u
    HasDerivAt γ_ext (envelopePhaseSlope Rnat Rint ρ q u₀ (γ u₀)) u₀ ∧
      (∀ u ≤ M_ε.1, u < ε → 1 - u < γ_ext u) := by
  set γ := perturbedArcGraph Rnat Rint ρ hq ε
  set M_ε := perturbedPeak Rnat Rint ρ hq ε
  let γ_ext : ℝ → ℝ := fun u ↦
    if u < ε then γ ε + envelopePhaseSlope Rnat Rint ρ q ε (γ ε) * (u - ε)
    else if M_ε.1 < u then γ M_ε.1 else γ u
  obtain ⟨htM, _, _, _, _, hm, _, _⟩ := perturbedPeak_spec hRint hR hρ hρ₁ hq hfoc hε
  obtain ⟨hγ0, _, _, _, _, hγ_diff⟩ := perturbedArcGraph_spec hRint hR hρ hρ₁ hq hfoc hε
  have hε_lt_M : ε < M_ε.1 := by
    have h0 := hm ⟨le_rfl, htM.le⟩ ⟨htM.le, le_rfl⟩ htM
    dsimp only at h0; rwa [perturbedTrajectory_zero, ← perturbedPeak_def] at h0
  have hd_u₀ : HasDerivAt γ_ext (envelopePhaseSlope Rnat Rint ρ q u₀ (γ u₀)) u₀ := by
    rcases hu₀.1.eq_or_lt with heq | hε_lt
    · subst heq
      have hleft : HasDerivWithinAt γ_ext
          (envelopePhaseSlope Rnat Rint ρ q ε (γ ε)) (Iic ε) ε := by
        let aff : ℝ → ℝ := fun u ↦ γ ε + envelopePhaseSlope Rnat Rint ρ q ε (γ ε) * (u - ε)
        have haff : HasDerivAt aff (envelopePhaseSlope Rnat Rint ρ q ε (γ ε)) ε := by
          dsimp [aff]
          simpa only [mul_one] using (((hasDerivAt_id' ε).sub_const ε).const_mul
            (envelopePhaseSlope Rnat Rint ρ q ε (γ ε))).const_add (γ ε)
        refine haff.hasDerivWithinAt.congr (fun u hu ↦ ?_) ?_
        · rcases (hu : u ≤ ε).eq_or_lt with hueq | hlt
          · rw [hueq]
            dsimp [γ_ext, aff]
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (lt_irrefl ε)),
              ite_eq_right_iff.mpr (fun h ↦ absurd h hε_lt_M.not_gt)]
            ring
          · dsimp [γ_ext, aff]
            rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlt h)]
        · dsimp [γ_ext, aff]
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (lt_irrefl ε)),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hε_lt_M.not_gt)]
          ring
      have hright : HasDerivWithinAt γ_ext
          (envelopePhaseSlope Rnat Rint ρ q ε (γ ε)) (Ici ε) ε := by
        have hγ_d := (hγ_diff ε ⟨le_rfl, hε_lt_M⟩).2
        have hnhds : Icc ε M_ε.1 ∈ 𝓝[Ici ε] ε := Icc_mem_nhdsGE hε_lt_M
        have heq_on : EqOn γ_ext γ (Icc ε M_ε.1) := fun u hu ↦ by
          dsimp [γ_ext]
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hu.1.not_gt),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hu.2.not_gt)]
        have hγ_i : HasDerivWithinAt γ (envelopePhaseSlope Rnat Rint ρ q ε (γ ε)) (Ici ε) ε :=
          hγ_d.mono_of_mem_nhdsWithin hnhds
        exact hγ_i.congr_of_eventuallyEq (Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨Icc ε M_ε.1, hnhds, heq_on⟩)
          (by
            dsimp [γ_ext]
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (lt_irrefl ε)),
              ite_eq_right_iff.mpr (fun h ↦ absurd h hε_lt_M.not_gt)])
      exact (hleft.union hright).hasDerivAt (by simp [Iic_union_Ici])
    · have hγ_d := (hγ_diff u₀ ⟨hu₀.1, hu₀.2⟩).2
      have hnhds : Ioo ε M_ε.1 ∈ 𝓝 u₀ := Ioo_mem_nhds hε_lt hu₀.2
      have hγ_at : HasDerivAt γ (envelopePhaseSlope Rnat Rint ρ q u₀ (γ u₀)) u₀ :=
        hγ_d.hasDerivAt (Icc_mem_nhds hε_lt hu₀.2)
      refine hγ_at.congr_of_eventuallyEq (Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨Ioo ε M_ε.1, hnhds, fun u hu ↦ ?_⟩)
      dsimp [γ_ext]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hu.1.le.not_gt),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hu.2.le.not_gt)]
  have hbelow : ∀ u ≤ M_ε.1, u < ε → 1 - u < γ_ext u := fun u _ hu_lt ↦ by
    dsimp [γ_ext]
    simp only [hu_lt, ↓reduceIte]; dsimp [γ]; rw [hγ0, envelopePhaseSlope_def]
    have hRε_pos := upperEnvelopeR0_pos_of_pos (by linarith) hR.le hq ε
    have hRε_ge : Rint ≤ upperEnvelopeR0 Rnat Rint q ε :=
      (envelopeR0_bounds hR.le hq ε).1.trans (envelopeR0_bounds hR.le hq ε).2.1
    have hinv : 1 / Rint < 1 - ε := by linarith [hε.2]
    have h1_lt : 1 / upperEnvelopeR0 Rnat Rint q ε < 1 - ε :=
      (one_div_le_one_div_of_le (by linarith) hRε_ge).trans_lt hinv
    have hRS_gt : 1 < upperEnvelopeR0 Rnat Rint q ε * (1 - ε) := by
      have := mul_lt_mul_of_pos_left h1_lt hRε_pos
      rwa [mul_one_div_cancel hRε_pos.ne'] at this
    have hid :
        1 + (-upperEnvelopeR0 Rnat Rint q ε * (1 - ε) * ε + (1 - (1 - ε)) * ρ) /
          (ε * (upperEnvelopeR0 Rnat Rint q ε * (1 - ε) - 1)) =
        -(1 - ρ) / (upperEnvelopeR0 Rnat Rint q ε * (1 - ε) - 1) := by
      field_simp [hε.1.ne', (sub_pos.mpr hRS_gt).ne']; ring
    have hneg :
        1 + (-upperEnvelopeR0 Rnat Rint q ε * (1 - ε) * ε + (1 - (1 - ε)) * ρ) /
          (ε * (upperEnvelopeR0 Rnat Rint q ε * (1 - ε) - 1)) < 0 := by
      rw [hid]; exact div_neg_of_neg_of_pos (neg_neg_iff_pos.mpr (sub_pos.mpr hρ₁))
        (sub_pos.mpr hRS_gt)
    have hmul := mul_neg_of_pos_of_neg (sub_pos.mpr hu_lt) hneg
    linarith
  exact ⟨hd_u₀, hbelow⟩

/-- **Arc-merging coincidence (`\label{bc2}`)**: if at `t₀ ≥ 0` a global SIR–Preisach solution
touches `Γ_ε` at `x(s₀)` (`s₀ ∈ [0, t^ε_M]`) with `R₀(t₀) = R̂⁰(I(t₀))`, then the solution
coincides with `t ↦ x(s₀ + (t - t₀))` for all `t ∈ [t₀, t₀ + (t^ε_M - s₀)]`. -/
theorem preisach_coincides_perturbedArc_from {Rnat Rint ρ : ℝ}
    (hRint : 1 < Rint) (hR : Rint < Rnat) (hρ : 0 < ρ) (hρ₁ : ρ < 1)
    {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q) (hfoc : IsEnvelopeFocus hRint hR hρ hρ₁.le hq)
    {ε : ℝ} (hε : ε ∈ Ioo 0 (1 - 1 / Rint))
    {r₀ : (ℝ × ℝ) → ℝ} {I S : ℝ → ℝ} (hr₀ : IsCompatibleInit (I 0) r₀)
    (hsol : IsPreisachSIRSolution Rnat Rint ρ q r₀ I S)
    {t₀ s₀ : ℝ} (ht₀ : 0 ≤ t₀) (hs₀ : s₀ ∈ Icc 0 (perturbedPeakTime Rnat Rint ρ hq ε))
    (hsym : (I t₀, S t₀) ∈ sirSimplex)
    (hpt : (I t₀, S t₀) = perturbedTrajectory Rnat Rint ρ hq ε s₀)
    (hR_eq : preisachOp Rnat Rint q r₀ I t₀ = upperEnvelopeR0 Rnat Rint q (I t₀)) :
    let x := perturbedTrajectory Rnat Rint ρ hq ε
    let tM := perturbedPeakTime Rnat Rint ρ hq ε
    ∀ u ∈ Icc 0 (tM - s₀), I (t₀ + u) = (x (s₀ + u)).1 ∧ S (t₀ + u) = (x (s₀ + u)).2 := by
  intro x tM
  have hsolD := hsol; rw [isPreisachSIRSolution_def] at hsolD
  obtain ⟨_, _, _, _, _, h_xm, _, _⟩ := perturbedPeak_spec hRint hR hρ hρ₁ hq hfoc hε
  have hx_sol := perturbedTrajectory_isGlobalForwardODESol hRint hR hρ hρ₁ hq hε
  let T : ℝ := tM - s₀
  have hT_nn : 0 ≤ T := sub_nonneg.mpr hs₀.2
  let I₁ : ℝ → ℝ := fun u ↦ I (t₀ + u)
  let S₁ : ℝ → ℝ := fun u ↦ S (t₀ + u)
  let r₁ : (ℝ × ℝ) → ℝ := preisachState r₀ I t₀
  have hr₁ : IsCompatibleInit (I₁ 0) r₁ := by
    simpa [I₁, r₁] using isCompatibleInit_preisachState ht₀
      (hsolD.1.mono Icc_subset_Ici_self) hr₀
  have hsol₁ : IsPreisachSIRSolutionOn Rnat Rint ρ q r₁ I₁ S₁ T := by
    rw [isPreisachSIRSolutionOn_def]
    refine ⟨(hsolD.1.comp (continuous_const.add continuous_id).continuousOn
        (fun u hu ↦ add_nonneg ht₀ hu.1)),
      (hsolD.2.1.comp (continuous_const.add continuous_id).continuousOn
        (fun u hu ↦ add_nonneg ht₀ hu.1)), fun u hu ↦ ?_⟩
    have hop_add : preisachOp Rnat Rint q r₁ I₁ u = preisachOp Rnat Rint q r₀ I (t₀ + u) :=
      preisachOp_add q ht₀ hu.1 (hsolD.1.mono fun τ hτ ↦ ht₀.trans hτ.1)
    have hd_t := hsolD.2.2 (t₀ + u) (add_nonneg ht₀ hu.1)
    have hs_map : MapsTo (fun v : ℝ ↦ t₀ + v) (Icc 0 T) (Ici 0) :=
      fun v hv ↦ add_nonneg ht₀ hv.1
    have hlin : HasDerivWithinAt (fun v : ℝ ↦ t₀ + v) 1 (Icc 0 T) u :=
      ((hasDerivAt_id' u).const_add t₀).hasDerivWithinAt
    refine ⟨?_, ?_⟩
    · rw [hop_add]; simpa only [I₁, Function.comp_def, smul_eq_mul, one_mul] using
        hd_t.1.scomp u hlin hs_map
    · rw [hop_add]; simpa only [I₁, S₁, Function.comp_def, smul_eq_mul, one_mul] using
        hd_t.2.scomp u hlin hs_map
  let y : ℝ → ℝ × ℝ := fun u ↦ x (s₀ + u)
  have hy_sol : ODE.IsLocalForwardODESol (envelopeSIRField Rnat Rint ρ q) sirSimplex (y 0) T y :=
    ⟨hT_nn, rfl, fun u hu ↦ hx_sol.mem_domain (add_nonneg hs₀.1 hu.1), fun u hu ↦ by
      have hs_map : MapsTo (fun v : ℝ ↦ s₀ + v) (Icc 0 T) (Ici 0) :=
        fun v hv ↦ add_nonneg hs₀.1 hv.1
      have hlin : HasDerivWithinAt (fun v : ℝ ↦ s₀ + v) 1 (Icc 0 T) u :=
        ((hasDerivAt_id' u).const_add s₀).hasDerivWithinAt
      simpa only [y, x, Function.comp_def, one_smul] using
        (hx_sol.hasDerivWithinAt (add_nonneg hs₀.1 hu.1)).scomp u hlin hs_map⟩
  have hy_mono : MonotoneOn (fun u ↦ (y u).1) (Icc 0 T) := fun u hu v hv _ ↦ by
    have hT_le : T ≤ perturbedPeakTime Rnat Rint ρ hq ε - s₀ := le_rfl
    exact h_xm.monotoneOn ⟨add_nonneg hs₀.1 hu.1, by linarith [hu.2, hT_le]⟩
      ⟨add_nonneg hs₀.1 hv.1, by linarith [hv.2, hT_le]⟩ (by linarith)
  have hl := isPreisachSIRSolutionOn_of_monotone_envelope q hy_sol hy_mono
  let r₂ : (ℝ × ℝ) → ℝ := upperEnvelopeState (y 0).1
  have hzero_r : ∫ α in preisachTriangle, |r₁ α - r₂ α| = 0 := by
    have hpt1 : I t₀ = (x s₀).1 := congrArg Prod.fst hpt
    have hr₂_eq : r₂ = upperEnvelopeState (I t₀) := by dsimp [r₂, y]; rw [add_zero, hpt1]
    rw [hr₂_eq]
    exact (preisachOp_eq_upperEnvelopeR0_iff hR hq ht₀
      (hsolD.1.mono Icc_subset_Ici_self) hr₀).mp hR_eq
  have hsym₁ : (I₁ 0, S₁ 0) ∈ sirSimplex := by simpa [I₁, S₁] using hsym
  have hgron := preisachSIR_gronwall_bound (by linarith) hR.le hρ.le hρ₁.le hq hT_nn
    hsol₁ hl.2.2.2 hr₁ hl.1 hsym₁ (hx_sol.mem_domain (by simpa [y] using hs₀.1))
  have hpt1 : I₁ 0 = (y 0).1 := by simpa [I₁, y] using congrArg Prod.fst hpt
  have hpt2 : S₁ 0 = (y 0).2 := by simpa [S₁, y] using congrArg Prod.snd hpt
  have hC0 : |I₁ 0 - (y 0).1| + |S₁ 0 - (y 0).2| +
      2 * ((Rnat - Rint) * preisachSup q) * T *
        ∫ α in preisachTriangle, |r₁ α - r₂ α| = 0 := by
    rw [hpt1, hpt2, sub_self, sub_self, abs_zero, hzero_r]; ring
  intro u hu
  have hd := (hgron u hu).1
  rw [hC0, zero_mul] at hd
  have h1 : |I₁ u - (y u).1| = 0 := by
    linarith [abs_nonneg (I₁ u - (y u).1), abs_nonneg (S₁ u - (y u).2)]
  have h2 : |S₁ u - (y u).2| = 0 := by
    linarith [abs_nonneg (I₁ u - (y u).1), abs_nonneg (S₁ u - (y u).2)]
  exact ⟨sub_eq_zero.mp (abs_eq_zero.mp h1), sub_eq_zero.mp (abs_eq_zero.mp h2)⟩

private lemma exists_perturbedArcGraph_steep_near_peak {Rnat Rint ρ : ℝ}
    (hRint : 1 < Rint) (hR : Rint < Rnat) (hρ : 0 < ρ) (hρ₁ : ρ < 1)
    {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q) (hfoc : IsEnvelopeFocus hRint hR hρ hρ₁.le hq)
    {ε : ℝ} (hε : ε ∈ Ioo 0 (1 - 1 / Rint)) (M_slope : ℝ) :
    ∃ η > 0, ε ≤ (perturbedPeak Rnat Rint ρ hq ε).1 - η ∧
      ∀ u ∈ Icc ((perturbedPeak Rnat Rint ρ hq ε).1 - η) (perturbedPeak Rnat Rint ρ hq ε).1,
        (perturbedPeak Rnat Rint ρ hq ε).2 +
          M_slope * ((perturbedPeak Rnat Rint ρ hq ε).1 - u) ≤
            perturbedArcGraph Rnat Rint ρ hq ε u := by
  set x := perturbedTrajectory Rnat Rint ρ hq ε
  set tM := perturbedPeakTime Rnat Rint ρ hq ε
  set M_ε := perturbedPeak Rnat Rint ρ hq ε
  set γ := perturbedArcGraph Rnat Rint ρ hq ε
  obtain ⟨htM, _, _, _, h_cross, hm, h_line, _⟩ :=
    perturbedPeak_spec hRint hR hρ hρ₁ hq hfoc hε
  obtain ⟨_, _, _, hγ_eq, _, _⟩ :=
    perturbedArcGraph_spec hRint hR hρ hρ₁ hq hfoc hε
  have hx_sol := perturbedTrajectory_isGlobalForwardODESol hRint hR hρ hρ₁ hq hε
  have hMx : x tM = M_ε := (perturbedPeak_def Rnat Rint ρ hq ε).symm
  have hRp := upperEnvelopeR0_pos_of_pos (by linarith) hR.le hq M_ε.1
  have hRS : upperEnvelopeR0 Rnat Rint q M_ε.1 * M_ε.2 = 1 := by
    rw [h_cross, mul_one_div_cancel hRp.ne']
  set v₂ : ℝ := (1 - M_ε.2) * ρ - M_ε.1
  have hv₂_neg : v₂ < 0 := by
    have := h_line tM ⟨htM.le, le_rfl⟩
    change (1 - (x tM).2) * ρ - (x tM).1 < 0 at this
    rwa [hMx] at this
  have hf1_at : (envelopeSIRField Rnat Rint ρ q (x tM)).1 = 0 := by
    rw [envelopeSIRField_fst, hMx]; linear_combination M_ε.1 * hRS
  have hf2_at : (envelopeSIRField Rnat Rint ρ q (x tM)).2 = v₂ := by
    rw [envelopeSIRField_snd, hMx]; dsimp [v₂]; linear_combination -M_ε.1 * hRS
  have hf_cont : ContinuousOn (fun s ↦ envelopeSIRField Rnat Rint ρ q (x s)) (Ici 0) :=
    (continuous_envelopeSIRField Rnat Rint ρ hq).comp_continuousOn hx_sol.continuousOn
  have hf_cwa : ContinuousWithinAt (fun s ↦ envelopeSIRField Rnat Rint ρ q (x s)) (Icc 0 tM) tM :=
    (hf_cont tM htM.le).mono Icc_subset_Ici_self
  let B : ℝ := (-v₂) / (2 * (|M_slope| + 1))
  have hB_pos : 0 < B := div_pos (neg_pos.mpr hv₂_neg) (by positivity)
  have hev1 : ∀ᶠ s in 𝓝[Icc 0 tM] tM,
      |(envelopeSIRField Rnat Rint ρ q (x s)).1| < B := by
    have h1 := (continuous_fst.continuousAt.tendsto.comp hf_cwa)
    rw [Function.comp_def, hf1_at] at h1
    exact h1.eventually (by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hB_pos] with y hy
      simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hy)
  have hev2 : ∀ᶠ s in 𝓝[Icc 0 tM] tM,
      (envelopeSIRField Rnat Rint ρ q (x s)).2 < v₂ / 2 :=
    (continuous_snd.continuousAt.tendsto.comp hf_cwa).eventually
      (Iio_mem_nhds (by rw [hf2_at]; linarith))
  obtain ⟨δ_raw, hδ_raw, hδ_m⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp (hev1.and hev2))
  let t₁ : ℝ := max 0 (tM - δ_raw / 2)
  have ht₁_lt : t₁ < tM := max_lt htM (by linarith)
  have ht₁_mem : t₁ ∈ Icc 0 tM := ⟨le_max_left _ _, ht₁_lt.le⟩
  have hsub : Icc t₁ tM ⊆ Icc 0 tM := Icc_subset_Icc_left ht₁_mem.1
  have hanti : AntitoneOn (fun s ↦ (x s).2 + M_slope * (x s).1) (Icc t₁ tM) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc t₁ tM)
      ((continuous_snd.comp_continuousOn
          (hx_sol.continuousOn.mono (hsub.trans Icc_subset_Ici_self))).add
        (continuousOn_const.mul (continuous_fst.comp_continuousOn
          (hx_sol.continuousOn.mono (hsub.trans Icc_subset_Ici_self)))))
      (fun s hs ↦ by
        have hs0 : 0 ≤ s := (hsub (interior_subset hs)).1
        have hd := (hx_sol.hasDerivWithinAt hs0).mono (hsub.trans Icc_subset_Ici_self)
        exact (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s hd).add
          (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s hd).const_mul
            M_slope)).mono interior_subset)
      (fun s hs ↦ by
        have hs_icc := hsub (interior_subset hs)
        have hs_dist : dist s tM < δ_raw := by
          rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hs_icc.2)]
          have : tM - δ_raw / 2 ≤ s := (le_max_right 0 _).trans (interior_subset hs).1
          linarith
        obtain ⟨h1, h2⟩ := hδ_m hs_dist hs_icc
        have h3 : M_slope * (envelopeSIRField Rnat Rint ρ q (x s)).1 ≤ |M_slope| * B :=
          (le_abs_self _).trans <| by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left h1.le (abs_nonneg _)
        have h4 : |M_slope| * B ≤ -v₂ / 2 := by
          dsimp [B]
          rw [mul_div_assoc', div_le_iff₀ (by positivity : 0 < 2 * (|M_slope| + 1))]
          nlinarith [abs_nonneg M_slope, hv₂_neg]
        change (envelopeSIRField Rnat Rint ρ q (x s)).2 +
          M_slope * (envelopeSIRField Rnat Rint ρ q (x s)).1 ≤ 0
        linarith)
  let η : ℝ := M_ε.1 - (x t₁).1
  have hη_pos : 0 < η := by
    have hlt := hm ht₁_mem ⟨htM.le, le_rfl⟩ ht₁_lt
    change (x t₁).1 < (x tM).1 at hlt; rw [hMx] at hlt; exact sub_pos.mpr hlt
  have hε_le : ε ≤ M_ε.1 - η := by
    have : (x 0).1 ≤ (x t₁).1 := hm.monotoneOn ⟨le_rfl, htM.le⟩ ht₁_mem ht₁_mem.1
    dsimp only [x] at this; rw [perturbedTrajectory_zero] at this
    dsimp [η]; linarith
  have hsurj : SurjOn (fun s ↦ (x s).1) (Icc t₁ tM) (Icc (M_ε.1 - η) M_ε.1) := by
    have heq1 : (x t₁).1 = M_ε.1 - η := by dsimp [η]; ring
    have heq2 : (x tM).1 = M_ε.1 := (congrArg Prod.fst hMx)
    rw [← heq1, ← heq2]
    exact intermediate_value_Icc ht₁_lt.le
      (continuous_fst.comp_continuousOn (hx_sol.continuousOn.mono (hsub.trans Icc_subset_Ici_self)))
  refine ⟨η, hη_pos, hε_le, fun u hu ↦ ?_⟩
  obtain ⟨s, hs, hsu⟩ := hsurj hu
  dsimp only at hsu
  have hle := hanti hs ⟨ht₁_lt.le, le_rfl⟩ hs.2
  have hγs := hγ_eq s (hsub hs)
  change (x s).2 = γ (x s).1 at hγs
  rw [hsu] at hγs
  change (x tM).2 + M_slope * (x tM).1 ≤ (x s).2 + M_slope * (x s).1 at hle
  rw [hMx, hγs, hsu] at hle
  linarith

private lemma trappingDomain_local_stay {Rnat Rint ρ : ℝ}
    (hRint : 1 < Rint) (hR : Rint < Rnat) (hρ : 0 < ρ) (hρ₁ : ρ < 1)
    {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q) (hfoc : IsEnvelopeFocus hRint hR hρ hρ₁.le hq)
    {ε : ℝ} (hε : ε ∈ Ioo 0 (1 - 1 / Rint))
    {r₀ : (ℝ × ℝ) → ℝ} {I S : ℝ → ℝ} (hr₀ : IsCompatibleInit (I 0) r₀)
    (hsol : IsPreisachSIRSolution Rnat Rint ρ q r₀ I S)
    (h0_mem : (I 0, S 0) ∈ trappingDomain Rnat Rint ρ hq ε)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (ht₀_mem : (I t₀, S t₀) ∈ trappingDomain Rnat Rint ρ hq ε) :
    ∃ δ > 0, ∀ t ∈ Ico t₀ (t₀ + δ), (I t, S t) ∈ trappingDomain Rnat Rint ρ hq ε := by
  have hsolD := hsol; rw [isPreisachSIRSolution_def] at hsolD
  set x := perturbedTrajectory Rnat Rint ρ hq ε
  set tM := perturbedPeakTime Rnat Rint ρ hq ε
  set M_ε := perturbedPeak Rnat Rint ρ hq ε
  set γ := perturbedArcGraph Rnat Rint ρ hq ε
  obtain ⟨htMp, _, _, _, h_cross, h_xm, h_ln, _⟩ :=
    perturbedPeak_spec hRint hR hρ hρ₁ hq hfoc hε
  obtain ⟨_, hγM, hγc, hγ_eq, _, hγ_spec⟩ :=
    perturbedArcGraph_spec hRint hR hρ hρ₁ hq hfoc hε
  have hε_lt_M : ε < M_ε.1 := by
    have h0 := h_xm ⟨le_rfl, htMp.le⟩ ⟨htMp.le, le_rfl⟩ htMp
    dsimp only at h0; rwa [perturbedTrajectory_zero, ← perturbedPeak_def] at h0
  have hpos := preisachSIRSolution_pos_and_sum_lt_one (by linarith) hR.le hρ hρ₁ hq hr₀
    (trappingDomain_subset_sirSimplex Rnat Rint ρ hq ε h0_mem) h0_mem.1 hsol
  have hinv := sirSimplex_invariant hρ.le hρ₁.le hq hsol hr₀
    (trappingDomain_subset_sirSimplex Rnat Rint ρ hq ε h0_mem)
  let clampγ : ℝ → ℝ := fun u ↦ γ (max ε (min M_ε.1 u))
  have hclamp_cont : Continuous clampγ :=
    hγc.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
      fun u ↦ ⟨le_max_left _ _, max_le hε_lt_M.le (min_le_left _ _)⟩
  have hclamp_eq : ∀ u ∈ Icc ε M_ε.1, clampγ u = perturbedArcGraph Rnat Rint ρ hq ε u :=
    fun u hu ↦ by dsimp [clampγ, γ]; rw [min_eq_right hu.2, max_eq_right hu.1]
  have hI_cont : ContinuousWithinAt I (Ici t₀) t₀ :=
    (hsolD.1 t₀ ht₀).mono (Ici_subset_Ici.mpr ht₀)
  have hS_cont : ContinuousWithinAt S (Ici t₀) t₀ :=
    (hsolD.2.1 t₀ ht₀).mono (Ici_subset_Ici.mpr ht₀)
  have hI_at : ∀ t ≥ t₀, 0 < I t ∧ 0 < S t ∧ I t + S t ≤ 1 := fun t ht ↦
    ⟨hpos.1 t (ht₀.trans ht), hpos.2.2 h0_mem.2.2.1 t (ht₀.trans ht),
      (mem_sirSimplex_iff.mp (hinv t (ht₀.trans ht)).1).2.2⟩
  have hR_le_t₀ : preisachOp Rnat Rint q r₀ I t₀ ≤ upperEnvelopeR0 Rnat Rint q (I t₀) :=
    (preisachOp_le_upperEnvelopeR0 hR.le hq ht₀ (hsolD.1.mono Icc_subset_Ici_self) hr₀).2
  rcases lt_or_ge (I t₀) ε with hlt_ε | hge_ε
  · obtain ⟨δ, hδ, hI_lt⟩ := nhdsGE_ball (hI_cont.eventually (Iio_mem_nhds hlt_ε))
    refine ⟨δ, hδ, fun t ht ↦ ?_⟩
    have hlt : I t < ε := hI_lt t ht
    have hb := hI_at t ht.1
    exact ⟨hb.1, hlt.le.trans hε_lt_M.le, hb.2.1, hb.2.2, fun hge ↦ absurd hge hlt.not_ge⟩
  rcases lt_or_ge (I t₀) M_ε.1 with hlt_M | hge_M
  · rcases lt_or_eq_of_le (ht₀_mem.2.2.2.2 hge_ε) with hS_lt | hS_eq
    · have hdiff_pos : 0 < clampγ (I t₀) - S t₀ := by
        rw [hclamp_eq (I t₀) ⟨hge_ε, hlt_M.le⟩]; exact sub_pos.mpr hS_lt
      have hdiff_c : ContinuousWithinAt (fun t ↦ clampγ (I t) - S t) (Ici t₀) t₀ :=
        (hclamp_cont.continuousAt.comp_continuousWithinAt hI_cont).sub hS_cont
      obtain ⟨δ, hδ, hm⟩ := nhdsGE_ball
        ((hI_cont.eventually (Iio_mem_nhds hlt_M)).and
          (hdiff_c.eventually (Ioi_mem_nhds hdiff_pos)))
      refine ⟨δ, hδ, fun t ht ↦ ?_⟩
      obtain ⟨hIM, hdiff⟩ := hm t ht
      have hb := hI_at t ht.1
      refine ⟨hb.1, hIM.le, hb.2.1, hb.2.2, fun hεt ↦ ?_⟩
      dsimp only at hεt ⊢
      rw [← hclamp_eq (I t) ⟨hεt, hIM.le⟩]; linarith
    · dsimp only at hS_eq
      rcases hR_le_t₀.eq_or_lt with hR_eq | hR_lt
      · have hx_sol := perturbedTrajectory_isGlobalForwardODESol hRint hR hρ hρ₁ hq hε
        have hsurj : SurjOn (fun s ↦ (x s).1) (Icc 0 tM) (Icc ε M_ε.1) := by
          have h0 : (x 0).1 = ε := by simp [x]
          have hM : (x tM).1 = M_ε.1 :=
            (congrArg Prod.fst (perturbedPeak_def Rnat Rint ρ hq ε)).symm
          rw [← h0, ← hM]
          exact intermediate_value_Icc htMp.le
            (continuous_fst.comp_continuousOn (hx_sol.continuousOn.mono Icc_subset_Ici_self))
        obtain ⟨s₀, hs₀, hs₀_eq⟩ := hsurj ⟨hge_ε, hlt_M.le⟩
        dsimp only at hs₀_eq
        have hs₀_lt : s₀ < tM := lt_of_le_of_ne hs₀.2 fun heq ↦ by
          have hMe : (x tM).1 = M_ε.1 :=
            (congrArg Prod.fst (perturbedPeak_def Rnat Rint ρ hq ε)).symm
          linarith [heq ▸ hs₀_eq]
        have hpt : (I t₀, S t₀) = x s₀ := by
          have hγs := hγ_eq s₀ hs₀
          dsimp only [x] at hs₀_eq ⊢
          exact Prod.ext hs₀_eq.symm (by rw [hS_eq, ← hs₀_eq, ← hγs])
        have hcoinc := preisach_coincides_perturbedArc_from hRint hR hρ hρ₁ hq hfoc hε hr₀ hsol
          ht₀ hs₀ (trappingDomain_subset_sirSimplex Rnat Rint ρ hq ε ht₀_mem) hpt hR_eq
        refine ⟨tM - s₀, sub_pos.mpr hs₀_lt, fun t ht ↦ ?_⟩
        have hu_mem : t - t₀ ∈ Icc 0 (tM - s₀) := ⟨sub_nonneg.mpr ht.1, by linarith [ht.2]⟩
        obtain ⟨hI_eq, hS_eq'⟩ := hcoinc (t - t₀) hu_mem
        rw [add_sub_cancel] at hI_eq hS_eq'
        have hs_mem : s₀ + (t - t₀) ∈ Icc 0 tM := ⟨add_nonneg hs₀.1 hu_mem.1, by linarith [ht.2]⟩
        have hb := hI_at t ht.1
        refine ⟨hb.1, ?_, hb.2.1, hb.2.2, fun _ ↦ ?_⟩
        · dsimp only [x, M_ε]; rw [hI_eq, perturbedPeak_def]
          exact h_xm.monotoneOn hs_mem ⟨htMp.le, le_rfl⟩ hs_mem.2
        · dsimp only [x]; rw [hI_eq, hS_eq']; exact (hγ_eq _ hs_mem).le
      · let γ_ext : ℝ → ℝ := fun u ↦
          if u < ε then γ ε + envelopePhaseSlope Rnat Rint ρ q ε (γ ε) * (u - ε)
          else if M_ε.1 < u then γ M_ε.1 else γ u
        obtain ⟨hγ_d, _⟩ := perturbedArcGraph_ext_hasDerivAt hRint hR hρ hρ₁ hq hfoc hε
          ⟨hge_ε, hlt_M⟩
        have hγ_ext_eq : γ_ext (I t₀) = γ (I t₀) := by
          dsimp [γ_ext]
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hge_ε.not_gt),
            ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt_of_gt hlt_M))]
        have hIe_pos : 0 < upperEnvelopeR0 Rnat Rint q (I t₀) * γ (I t₀) * I t₀ - I t₀ := by
          have hab := (hγ_spec (I t₀) ⟨hge_ε, hlt_M⟩).1
          have hR_pos := upperEnvelopeR0_pos_of_pos (by linarith) hR.le hq (I t₀)
          have hRS := mul_lt_mul_of_pos_left hab hR_pos
          rw [mul_one_div_cancel hR_pos.ne'] at hRS
          have hI_p : 0 < I t₀ := hε.1.trans_le hge_ε
          nlinarith
        have hdet_neg := (envelopePreisachDeterminant_nonpos_on_perturbedArcGraph hRint hR hρ
          hρ₁ hq hfoc hε ⟨hge_ε, hlt_M.le⟩ hR_lt.le).2 hR_lt
        have hd_I := (hsolD.2.2 t₀ ht₀).1.mono (Ici_subset_Ici.mpr ht₀)
        have hd_S := (hsolD.2.2 t₀ ht₀).2.mono (Ici_subset_Ici.mpr ht₀)
        have hd_comp : HasDerivWithinAt (fun t ↦ S t - γ_ext (I t))
            ((-preisachOp Rnat Rint q r₀ I t₀ * S t₀ * I t₀ - ρ * S t₀ + ρ) -
              envelopePhaseSlope Rnat Rint ρ q (I t₀) (γ (I t₀)) *
                (preisachOp Rnat Rint q r₀ I t₀ * S t₀ * I t₀ - I t₀))
            (Ici t₀) t₀ :=
          hd_S.sub (hγ_d.comp_hasDerivWithinAt t₀ hd_I)
        have hslope_neg :
            (-preisachOp Rnat Rint q r₀ I t₀ * S t₀ * I t₀ - ρ * S t₀ + ρ) -
              envelopePhaseSlope Rnat Rint ρ q (I t₀) (γ (I t₀)) *
                (preisachOp Rnat Rint q r₀ I t₀ * S t₀ * I t₀ - I t₀) < 0 := by
          have hid :
              (-preisachOp Rnat Rint q r₀ I t₀ * S t₀ * I t₀ - ρ * S t₀ + ρ) -
                envelopePhaseSlope Rnat Rint ρ q (I t₀) (γ (I t₀)) *
                  (preisachOp Rnat Rint q r₀ I t₀ * S t₀ * I t₀ - I t₀) =
              envelopePreisachDeterminant Rnat Rint ρ q (preisachOp Rnat Rint q r₀ I t₀)
                (I t₀) (γ (I t₀)) /
                (upperEnvelopeR0 Rnat Rint q (I t₀) * γ (I t₀) * I t₀ - I t₀) := by
            rw [envelopePhaseSlope_def, envelopePreisachDeterminant_eq]
            dsimp only [γ] at hIe_pos ⊢
            set d := upperEnvelopeR0 Rnat Rint q (I t₀) *
              perturbedArcGraph Rnat Rint ρ hq ε (I t₀) * I t₀ - I t₀
            have hd_eq : I t₀ * (upperEnvelopeR0 Rnat Rint q (I t₀) *
                perturbedArcGraph Rnat Rint ρ hq ε (I t₀) - 1) = d := by ring
            have hdiv := div_mul_cancel₀
              (-upperEnvelopeR0 Rnat Rint q (I t₀) *
                perturbedArcGraph Rnat Rint ρ hq ε (I t₀) * I t₀ +
                (1 - perturbedArcGraph Rnat Rint ρ hq ε (I t₀)) * ρ) hIe_pos.ne'
            rw [hS_eq, hd_eq, eq_div_iff hIe_pos.ne']
            linear_combination
              -(preisachOp Rnat Rint q r₀ I t₀ *
                perturbedArcGraph Rnat Rint ρ hq ε (I t₀) * I t₀ - I t₀) * hdiv
          rw [hid]
          exact div_neg_of_neg_of_pos hdet_neg hIe_pos
        obtain ⟨δ₁, hδ₁, hneg_lt⟩ := hasDerivAt_slope_right_lt_zero hd_comp
          (by rw [hγ_ext_eq, hS_eq, sub_self]) hslope_neg
        obtain ⟨δ₂, hδ₂, hI_ltM⟩ := nhdsGE_ball (hI_cont.eventually (Iio_mem_nhds hlt_M))
        refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t ht ↦ ?_⟩
        have hb := hI_at t ht.1
        rcases ht.1.eq_or_lt with rfl | ht0_lt
        · exact ht₀_mem
        have hItM : I t < M_ε.1 := hI_ltM t ⟨ht.1, by linarith [ht.2, min_le_right δ₁ δ₂]⟩
        have hS_lt_ext : S t < γ_ext (I t) := by
          have := hneg_lt t ⟨ht0_lt, by linarith [ht.2, min_le_left δ₁ δ₂]⟩
          linarith
        refine ⟨hb.1, hItM.le, hb.2.1, hb.2.2, fun hεt ↦ ?_⟩
        have hγ_t : γ_ext (I t) = γ (I t) := by
          dsimp [γ_ext]
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hεt.not_gt),
            ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt_of_gt hItM))]
        linarith
  · have hI_eq_M : I t₀ = M_ε.1 := le_antisymm ht₀_mem.2.1 hge_M
    have hS_le_M : S t₀ ≤ M_ε.2 := by
      have := ht₀_mem.2.2.2.2 (hI_eq_M ▸ hε_lt_M.le)
      rwa [hI_eq_M, hγM] at this
    have hRM_pos := upperEnvelopeR0_pos_of_pos (by linarith) hR.le hq M_ε.1
    have hRM_prod : upperEnvelopeR0 Rnat Rint q M_ε.1 * M_ε.2 = 1 := by
      rw [h_cross, mul_one_div_cancel hRM_pos.ne']
    rcases lt_or_eq_of_le hS_le_M with hS_lt | hS_eq
    · have hRS_lt : preisachOp Rnat Rint q r₀ I t₀ * S t₀ < 1 := by
        have h1 : preisachOp Rnat Rint q r₀ I t₀ * S t₀ ≤
            upperEnvelopeR0 Rnat Rint q M_ε.1 * S t₀ :=
          mul_le_mul_of_nonneg_right (hI_eq_M ▸ hR_le_t₀) ht₀_mem.2.2.1.le
        nlinarith [mul_lt_mul_of_pos_left hS_lt hRM_pos]
      have hd_I : HasDerivWithinAt I (I t₀ * (preisachOp Rnat Rint q r₀ I t₀ * S t₀ - 1))
          (Ici t₀) t₀ :=
        ((hsolD.2.2 t₀ ht₀).1.mono (Ici_subset_Ici.mpr ht₀)).congr_deriv (by ring)
      have hIp_neg : I t₀ * (preisachOp Rnat Rint q r₀ I t₀ * S t₀ - 1) < 0 :=
        mul_neg_of_pos_of_neg ht₀_mem.1 (sub_neg.mpr hRS_lt)
      obtain ⟨δ₁, hδ₁, hI_dec⟩ := hasDerivAt_slope_right_lt_zero
        (hd_I.sub_const M_ε.1) (sub_eq_zero.mpr hI_eq_M) hIp_neg
      have hdiff_pos : 0 < clampγ (I t₀) - S t₀ := by
        rw [hclamp_eq (I t₀) ⟨hI_eq_M ▸ hε_lt_M.le, hI_eq_M.le⟩, hI_eq_M, hγM]
        exact sub_pos.mpr hS_lt
      have hdiff_c : ContinuousWithinAt (fun t ↦ clampγ (I t) - S t) (Ici t₀) t₀ :=
        (hclamp_cont.continuousAt.comp_continuousWithinAt hI_cont).sub hS_cont
      obtain ⟨δ₂, hδ₂, hdiff_gt⟩ := nhdsGE_ball (hdiff_c.eventually (Ioi_mem_nhds hdiff_pos))
      refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t ht ↦ ?_⟩
      rcases ht.1.eq_or_lt with rfl | ht0_lt
      · exact ht₀_mem
      have hIM : I t < M_ε.1 := by
        have := hI_dec t ⟨ht0_lt, by linarith [ht.2, min_le_left δ₁ δ₂]⟩; linarith
      have hcd : 0 < clampγ (I t) - S t :=
        hdiff_gt t ⟨ht.1, by linarith [ht.2, min_le_right δ₁ δ₂]⟩
      have hb := hI_at t ht.1
      refine ⟨hb.1, hIM.le, hb.2.1, hb.2.2, fun hεt ↦ ?_⟩
      dsimp only at hεt ⊢
      rw [← hclamp_eq (I t) ⟨hεt, hIM.le⟩]; linarith
    · rcases (hI_eq_M ▸ hR_le_t₀).eq_or_lt with hR_eq | hR_lt
      · have hIp_zero : preisachOp Rnat Rint q r₀ I t₀ * S t₀ * I t₀ - I t₀ = 0 := by
          rw [hI_eq_M, hS_eq, hR_eq]; linear_combination M_ε.1 * hRM_prod
        have hd_I0 : HasDerivWithinAt I 0 (Ici t₀) t₀ := by
          simpa [hIp_zero] using (hsolD.2.2 t₀ ht₀).1.mono (Ici_subset_Ici.mpr ht₀)
        have hSp_eq : -preisachOp Rnat Rint q r₀ I t₀ * S t₀ * I t₀ - ρ * S t₀ + ρ =
            (1 - M_ε.2) * ρ - M_ε.1 := by
          rw [hI_eq_M, hS_eq, hR_eq]; linear_combination -M_ε.1 * hRM_prod
        have hMx : perturbedTrajectory Rnat Rint ρ hq ε tM = M_ε :=
          (perturbedPeak_def Rnat Rint ρ hq ε).symm
        have hSp_neg : (1 - M_ε.2) * ρ - M_ε.1 < 0 := by
          simpa only [hMx] using h_ln tM ⟨htMp.le, le_rfl⟩
        have hd_S : HasDerivWithinAt S ((1 - M_ε.2) * ρ - M_ε.1) (Ici t₀) t₀ :=
          ((hsolD.2.2 t₀ ht₀).2.mono (Ici_subset_Ici.mpr ht₀)).congr_deriv hSp_eq
        let ψ : ℝ → ℝ := fun t ↦ upperEnvelopeR0 Rnat Rint q (I t) * S t - 1
        have hd_R : HasDerivWithinAt (fun t ↦ upperEnvelopeR0 Rnat Rint q (I t)) 0 (Ici t₀) t₀ :=
          hasDerivWithinAt_lip_comp_zero (abs_upperEnvelopeR0_sub_le Rnat Rint hq) hd_I0
        have hd_ψ : HasDerivWithinAt ψ
            (upperEnvelopeR0 Rnat Rint q M_ε.1 * ((1 - M_ε.2) * ρ - M_ε.1)) (Ici t₀) t₀ :=
          ((hd_R.mul hd_S).sub_const 1).congr_deriv (by rw [hI_eq_M]; ring)
        obtain ⟨δ₁, hδ₁, hψ_neg⟩ := hasDerivAt_slope_right_lt_zero hd_ψ
          (by dsimp [ψ]; rw [hI_eq_M, hS_eq, hRM_prod, sub_self])
          (mul_neg_of_pos_of_neg hRM_pos hSp_neg)
        obtain ⟨δ₂, hδ₂, hI_gt_ε⟩ := nhdsGE_ball
          (hI_cont.eventually (Ioi_mem_nhds (hI_eq_M ▸ hε_lt_M)))
        obtain ⟨δ₃, hδ₃, hS_dec⟩ := hasDerivAt_slope_right_lt_zero
          (hd_S.sub_const M_ε.2) (sub_eq_zero.mpr hS_eq) hSp_neg
        let δ : ℝ := min δ₁ (min δ₂ δ₃)
        have hδ : 0 < δ := lt_min hδ₁ (lt_min hδ₂ hδ₃)
        have hanti_I : StrictAntiOn I (Ico t₀ (t₀ + δ)) :=
          strictAntiOn_of_hasDerivWithinAt_neg (convex_Ico t₀ (t₀ + δ))
            (hsolD.1.mono fun _ h ↦ ht₀.trans h.1)
            (fun t ht ↦ ((hsolD.2.2 t (ht₀.trans (interior_subset ht).1)).1.mono
              (interior_subset.trans fun _ (h : _ ∈ Ico t₀ (t₀ + δ)) ↦ ht₀.trans h.1)))
            (fun t ht ↦ by
              have hto : t ∈ Ioo t₀ (t₀ + δ) := by rwa [interior_Ico] at ht
              have hψt := hψ_neg t ⟨hto.1, by linarith [hto.2, min_le_left δ₁ (min δ₂ δ₃)]⟩
              have hb := hI_at t hto.1.le
              have hRt : preisachOp Rnat Rint q r₀ I t ≤ upperEnvelopeR0 Rnat Rint q (I t) :=
                (preisachOp_le_upperEnvelopeR0 hR.le hq (ht₀.trans hto.1.le)
                  (hsolD.1.mono Icc_subset_Ici_self) hr₀).2
              dsimp [ψ] at hψt
              have hprod_lt : preisachOp Rnat Rint q r₀ I t * S t < 1 := by
                nlinarith [mul_le_mul_of_nonneg_right hRt hb.2.1.le]
              nlinarith [hb.1])
        have hγ_anti := perturbedArcGraph_strictAntiOn hRint hR hρ hρ₁ hq hfoc hε
        refine ⟨δ, hδ, fun t ht ↦ ?_⟩
        rcases ht.1.eq_or_lt with rfl | ht0_lt
        · exact ht₀_mem
        have hI_lt : I t < M_ε.1 := hI_eq_M ▸ hanti_I ⟨le_rfl, by linarith⟩ ht ht0_lt
        have hε_lt_I : ε < I t := hI_gt_ε t
          ⟨ht.1, by linarith [ht.2, min_le_right δ₁ (min δ₂ δ₃), min_le_left δ₂ δ₃]⟩
        have hS_lt_M : S t < M_ε.2 := by
          have := hS_dec t
            ⟨ht0_lt, by linarith [ht.2, min_le_right δ₁ (min δ₂ δ₃), min_le_right δ₂ δ₃]⟩
          linarith
        have hγ_lt := hγ_anti ⟨hε_lt_I.le, hI_lt.le⟩ ⟨hε_lt_M.le, le_rfl⟩ hI_lt
        rw [hγM] at hγ_lt
        have hb := hI_at t ht.1
        exact ⟨hb.1, hI_lt.le, hb.2.1, hb.2.2, fun _ ↦ (hS_lt_M.trans hγ_lt).le⟩
      · have hRS_lt : preisachOp Rnat Rint q r₀ I t₀ * S t₀ < 1 := by
          have hS_pos : 0 < M_ε.2 := hS_eq ▸ (ht₀_mem.2.2.1 : 0 < S t₀)
          have := mul_lt_mul_of_pos_right hR_lt hS_pos
          rw [hRM_prod] at this; rwa [hS_eq]
        have hd_I : HasDerivWithinAt I (I t₀ * (preisachOp Rnat Rint q r₀ I t₀ * S t₀ - 1))
            (Ici t₀) t₀ :=
          ((hsolD.2.2 t₀ ht₀).1.mono (Ici_subset_Ici.mpr ht₀)).congr_deriv (by ring)
        have hd_S := (hsolD.2.2 t₀ ht₀).2.mono (Ici_subset_Ici.mpr ht₀)
        let a₁ : ℝ := -(I t₀ * (preisachOp Rnat Rint q r₀ I t₀ * S t₀ - 1))
        have ha₁ : 0 < a₁ := neg_pos.mpr (mul_neg_of_pos_of_neg ht₀_mem.1 (sub_neg.mpr hRS_lt))
        set s' := -preisachOp Rnat Rint q r₀ I t₀ * S t₀ * I t₀ - ρ * S t₀ + ρ
        let B_S : ℝ := |s'| + 1
        have hB_S : s' < B_S := (le_abs_self s').trans_lt (lt_add_one _)
        let M_slope : ℝ := 2 * B_S / a₁
        obtain ⟨η, hη, _, hsteep⟩ :=
          exists_perturbedArcGraph_steep_near_peak hRint hR hρ hρ₁ hq hfoc hε M_slope
        obtain ⟨δ₁, hδ₁, hI_ge_η⟩ := nhdsGE_ball
          (hI_cont.eventually (Ioi_mem_nhds (show M_ε.1 - η < I t₀ by linarith [hI_eq_M])))
        obtain ⟨δ₂, hδ₂, hI_steep⟩ := hasDerivAt_slope_right_le_bound (B := -(a₁ / 2))
          (hd_I.sub_const M_ε.1) (by dsimp [a₁]; linarith)
        obtain ⟨δ₃, hδ₃, hS_steep⟩ := hasDerivAt_slope_right_le_bound hd_S hB_S
        refine ⟨min δ₁ (min δ₂ δ₃), lt_min hδ₁ (lt_min hδ₂ hδ₃), fun t ht ↦ ?_⟩
        rcases ht.1.eq_or_lt with rfl | ht0_lt
        · exact ht₀_mem
        have hI_ge : M_ε.1 - η < I t :=
          hI_ge_η t ⟨ht.1, by linarith [ht.2, min_le_left δ₁ (min δ₂ δ₃)]⟩
        have hI_drop : (a₁ / 2) * (t - t₀) ≤ M_ε.1 - I t := by
          have := hI_steep t
            ⟨ht0_lt, by linarith [ht.2, min_le_right δ₁ (min δ₂ δ₃), min_le_left δ₂ δ₃]⟩
          rw [hI_eq_M, sub_self, sub_zero] at this
          linarith
        have hI_lt : I t < M_ε.1 := by
          have : 0 < (a₁ / 2) * (t - t₀) := mul_pos (half_pos ha₁) (sub_pos.mpr ht0_lt)
          linarith
        have hS_rise : S t ≤ M_ε.2 + B_S * (t - t₀) := by
          have := hS_steep t
            ⟨ht0_lt, by linarith [ht.2, min_le_right δ₁ (min δ₂ δ₃), min_le_right δ₂ δ₃]⟩
          linarith [hS_eq]
        have hM_mul : M_slope * (a₁ / 2) = B_S := by
          dsimp [M_slope]; field_simp [ha₁.ne']
        have hS_le_lin : M_ε.2 + B_S * (t - t₀) ≤ M_ε.2 + M_slope * (M_ε.1 - I t) := by
          have hM_nn : 0 ≤ M_slope := div_nonneg (by positivity) ha₁.le
          nlinarith
        have hb := hI_at t ht.1
        refine ⟨hb.1, hI_lt.le, hb.2.1, hb.2.2, fun _ ↦ ?_⟩
        exact (hS_rise.trans hS_le_lin).trans (hsteep (I t) ⟨hI_ge.le, hI_lt.le⟩)

/-- **Positive invariance of `Q_ε` (`\label{III}`)**: any global SIR–Preisach solution starting
in `trappingDomain Rnat Rint ρ hq ε` stays in `trappingDomain Rnat Rint ρ hq ε` for all `t ≥ 0`. -/
theorem trappingDomain_invariant {Rnat Rint ρ : ℝ}
    (hRint : 1 < Rint) (hR : Rint < Rnat) (hρ : 0 < ρ) (hρ₁ : ρ < 1)
    {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q) (hfoc : IsEnvelopeFocus hRint hR hρ hρ₁.le hq)
    {ε : ℝ} (hε : ε ∈ Ioo 0 (1 - 1 / Rint))
    {r₀ : (ℝ × ℝ) → ℝ} {I S : ℝ → ℝ} (hr₀ : IsCompatibleInit (I 0) r₀)
    (hsol : IsPreisachSIRSolution Rnat Rint ρ q r₀ I S)
    (h0_mem : (I 0, S 0) ∈ trappingDomain Rnat Rint ρ hq ε) :
    ∀ t ≥ 0, (I t, S t) ∈ trappingDomain Rnat Rint ρ hq ε := by
  have hsolD := hsol; rw [isPreisachSIRSolution_def] at hsolD
  set M_ε := perturbedPeak Rnat Rint ρ hq ε
  set γ := perturbedArcGraph Rnat Rint ρ hq ε
  obtain ⟨htMp, _, _, _, _, h_xm, _, _⟩ := perturbedPeak_spec hRint hR hρ hρ₁ hq hfoc hε
  obtain ⟨hγ0, _, hγc, _, _, _⟩ := perturbedArcGraph_spec hRint hR hρ hρ₁ hq hfoc hε
  have hε_lt_M : ε < M_ε.1 := by
    have h0 := h_xm ⟨le_rfl, htMp.le⟩ ⟨htMp.le, le_rfl⟩ htMp
    dsimp only at h0; rwa [perturbedTrajectory_zero, ← perturbedPeak_def] at h0
  have hpos := preisachSIRSolution_pos_and_sum_lt_one (by linarith) hR.le hρ hρ₁ hq hr₀
    (trappingDomain_subset_sirSimplex Rnat Rint ρ hq ε h0_mem) h0_mem.1 hsol
  have hinv := sirSimplex_invariant hρ.le hρ₁.le hq hsol hr₀
    (trappingDomain_subset_sirSimplex Rnat Rint ρ hq ε h0_mem)
  let clampγ : ℝ → ℝ := fun u ↦ γ (max ε (min M_ε.1 u))
  have hclamp_cont : Continuous clampγ :=
    hγc.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
      fun u ↦ ⟨le_max_left _ _, max_le hε_lt_M.le (min_le_left _ _)⟩
  have hclamp_eq : ∀ u ∈ Icc ε M_ε.1, clampγ u = perturbedArcGraph Rnat Rint ρ hq ε u :=
    fun u hu ↦ by dsimp [clampγ, γ]; rw [min_eq_right hu.2, max_eq_right hu.1]
  let ψ_bd : ℝ → ℝ := fun u ↦ if u ≤ ε then 1 - u else clampγ u
  have hψ_cont : Continuous ψ_bd := Continuous.if_le (by fun_prop) hclamp_cont continuous_id
    continuous_const fun u hu ↦ by rw [hu, hclamp_eq ε ⟨le_rfl, hε_lt_M.le⟩, hγ0]
  have hmem_iff : ∀ t ≥ 0, (I t, S t) ∈ trappingDomain Rnat Rint ρ hq ε ↔
      I t ≤ M_ε.1 ∧ S t ≤ ψ_bd (I t) := fun t ht ↦ by
    have hb_I : 0 < I t := hpos.1 t ht
    have hb_S : 0 < S t := hpos.2.2 h0_mem.2.2.1 t ht
    have hb_sum : I t + S t ≤ 1 := (mem_sirSimplex_iff.mp (hinv t ht).1).2.2
    refine ⟨fun hm ↦ ⟨hm.2.1, ?_⟩, fun ⟨hIM, hSψ⟩ ↦ ⟨hb_I, hIM, hb_S, hb_sum, fun hεt ↦ ?_⟩⟩
    · dsimp [ψ_bd]; split_ifs with hle
      · linarith
      · rw [hclamp_eq (I t) ⟨(not_le.mp hle).le, hm.2.1⟩]; exact hm.2.2.2.2 (not_le.mp hle).le
    · dsimp [ψ_bd] at hSψ
      rcases hεt.eq_or_lt with rfl | hlt
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h)] at hSψ; linarith [hγ0]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hlt.not_ge),
          hclamp_eq (I t) ⟨hlt.le, hIM⟩] at hSψ
        exact hSψ
  intro T hT; by_contra hnot
  let Bad : Set ℝ := {t ∈ Icc 0 T | (I t, S t) ∉ trappingDomain Rnat Rint ρ hq ε}
  have hBad_ne : Bad.Nonempty := ⟨T, ⟨hT, le_rfl⟩, hnot⟩
  have hBad_bdd : BddBelow Bad := ⟨0, fun _ ht ↦ ht.1.1⟩
  let t₁ : ℝ := sInf Bad
  have ht₁_nn : 0 ≤ t₁ := le_csInf hBad_ne fun _ ht ↦ ht.1.1
  have ht₁_le : t₁ ≤ T := csInf_le hBad_bdd ⟨⟨hT, le_rfl⟩, hnot⟩
  have ht₁_mem : (I t₁, S t₁) ∈ trappingDomain Rnat Rint ρ hq ε := by
    rcases ht₁_nn.eq_or_lt with h0 | ht₁_pos
    · rwa [← h0]
    have hbefore : ∀ t ∈ Ico 0 t₁, I t ≤ M_ε.1 ∧ S t ≤ ψ_bd (I t) := fun t ht ↦ by
      rw [← hmem_iff t ht.1]
      by_contra hbad
      exact not_le_of_gt ht.2 (csInf_le hBad_bdd ⟨⟨ht.1, ht.2.le.trans ht₁_le⟩, hbad⟩)
    have hIc : ContinuousWithinAt I (Ico 0 t₁) t₁ :=
      (hsolD.1 t₁ ht₁_nn).mono fun _ (hs : _ ∈ Ico 0 t₁) ↦ hs.1
    have hSc : ContinuousWithinAt S (Ico 0 t₁) t₁ :=
      (hsolD.2.1 t₁ ht₁_nn).mono fun _ (hs : _ ∈ Ico 0 t₁) ↦ hs.1
    have hψc : ContinuousWithinAt (fun t ↦ ψ_bd (I t)) (Ico 0 t₁) t₁ :=
      hψ_cont.continuousAt.comp_continuousWithinAt hIc
    have : (𝓝[Ico 0 t₁] t₁).NeBot := by rw [nhdsWithin_Ico_eq_nhdsLT ht₁_pos]; infer_instance
    exact (hmem_iff t₁ ht₁_nn).mpr
      ⟨le_of_tendsto hIc (eventually_nhdsWithin_of_forall fun t ht ↦ (hbefore t ht).1),
       le_of_tendsto_of_tendsto hSc hψc
         (eventually_nhdsWithin_of_forall fun t ht ↦ (hbefore t ht).2)⟩
  obtain ⟨δ, hδ, hstay⟩ :=
    trappingDomain_local_stay hRint hR hρ hρ₁ hq hfoc hε hr₀ hsol h0_mem ht₁_nn ht₁_mem
  obtain ⟨t, ht_bad, ht_lt⟩ := exists_lt_of_csInf_lt hBad_ne (lt_add_of_pos_right t₁ hδ)
  exact ht_bad.2 (hstay t ⟨csInf_le hBad_bdd ht_bad, ht_lt⟩)

/-- **Global peak bound on `U_δ` (`\label{III}`)**: for `0 < δ ≤ ε < 1 - 1 / Rint`, any global
SIR–Preisach solution starting in `initialNearInfectionFreeSet δ` satisfies
`I(t) ≤ (perturbedPeak Rnat Rint ρ hq ε).1` for all `t ≥ 0` and `sSup (I '' Ioi 0) ≤ I^ε_M`. -/
theorem trappingDomain_fst_le_peakI {Rnat Rint ρ : ℝ}
    (hRint : 1 < Rint) (hR : Rint < Rnat) (hρ : 0 < ρ) (hρ₁ : ρ < 1)
    {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q) (hfoc : IsEnvelopeFocus hRint hR hρ hρ₁.le hq)
    {ε δ : ℝ} (hε : ε ∈ Ioo 0 (1 - 1 / Rint)) (hδε : δ ≤ ε)
    (u : PreisachPhasePoint) (hu : (u.I₀, u.S₀) ∈ initialNearInfectionFreeSet δ)
    {I S : ℝ → ℝ} (hI0 : I 0 = u.I₀) (hS0 : S 0 = u.S₀)
    (hsol : IsPreisachSIRSolution Rnat Rint ρ q u.r₀ I S) :
    (∀ t ≥ 0, I t ≤ (perturbedPeak Rnat Rint ρ hq ε).1) ∧
      sSup (I '' Ioi 0) ≤ (perturbedPeak Rnat Rint ρ hq ε).1 := by
  have hmem_ε : (I 0, S 0) ∈ initialNearInfectionFreeSet ε := by
    rw [← hI0, ← hS0] at hu
    rw [mem_initialNearInfectionFreeSet] at hu ⊢
    exact ⟨hu.1, hu.2.1, hu.2.2.trans_le hδε⟩
  have hinv := trappingDomain_invariant hRint hR hρ hρ₁ hq hfoc hε (hI0.symm ▸ u.compat) hsol
    (initialNearInfectionFreeSet_subset_trappingDomain hRint hR hρ hρ₁ hq hfoc hε hmem_ε)
  refine ⟨fun t ht ↦ (hinv t ht).2.1,
    csSup_le ⟨I 1, 1, zero_lt_one, rfl⟩ fun y ⟨t, ht, hy⟩ ↦ hy ▸ (hinv t ht.le).2.1⟩

end Papers.arxiv_2103_07989

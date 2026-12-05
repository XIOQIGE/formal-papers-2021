module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vaibhav Kumar, Mark F. Flanagan, Derrick
   Wing Kwan Ng, Le-Nam Tran, "On the Secrecy Rate under Statistical QoS Provisioning for
   RIS-Assisted MISO Wiretap Channel", arXiv:2105.14641 (v1), https://arxiv.org/abs/2105.14641.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2105_14641.Convergence
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Woodbury Pencil Decomposition, Complexity Analysis, and Non-Vacuity Witnesses

This module formalizes Section III.D (Efficient Implementation and Complexity Analysis, lines
573–617) and concrete non-vacuity verification of
`Draft_Vaibhav_v5.tex` (`arXiv:2105.14641v1`) under standard Lean
axioms.

## Main declarations

- `eveShiftedGram_inv_eq_woodbury`, `rayleighPencilMatrix_eq_woodbury_gram`,
  `rayleighPencilMatrix_eq_woodbury`, `exists_woodbury_pencil_omitted_term_counterexample`:
  rank-1 Woodbury inverse and pencil decomposition (Section III.D, lines 589–594), including the
  restored `-P\mathbf{Z}_e(\boldsymbol{\theta})/(1 + P\mathbf{z}_e\mathbf{z}_e^\dagger)` term
  and a counterexample to the literal line-593 formula without that term.
- `wUpdateMulCount`, `phaseUpdateMulCount`, `phaseSweepMulCount`, `bcamIterMulCount`,
  `wUpdateMulCount_isBigO`, `phaseUpdateMulCount_isBigO`, `phaseSweepMulCount_isBigO`,
  `bcamIterMulCount_isBigO`: complex multiplication counts and
  `\mathcal{O}(N^3 + N N_{\mathrm{ris}} + N_{\mathrm{ris}}^2)` per-iteration complexity bounds.
- `exists_nonVacuityWitness`, `exists_hasUniquePhaseCoordMax_witness`: concrete non-degenerate
  MISO-RIS witnesses (`N = 2`, `N_{\mathrm{ris}} = 2`, `P = 1`).

## Source correspondence

`Draft_Vaibhav_v5.tex`:
- Section III.D (lines 573–617): Woodbury pencil simplification and big-O multiplication counts.

## Formalization Notes

- Section III.D, line 593: the expansion of
  `(P\mathbf{Z}_e(\boldsymbol{\theta}) + \mathbf{I})^{-1}(P\mathbf{Z}_b(\boldsymbol{\theta}) +
  \mathbf{I})` omits the term
  `-\frac{P\mathbf{z}_e(\boldsymbol{\theta})^\dagger\mathbf{z}_e(\boldsymbol{\theta})}{1 +
  P\mathbf{z}_e(\boldsymbol{\theta})\mathbf{z}_e^\dagger(\boldsymbol{\theta})}` arising from
  multiplying the rank-1 Woodbury correction in line 589 against `\mathbf{I}`. Both the exact
  repaired identity (`rayleighPencilMatrix_eq_woodbury`) and a concrete counterexample to the
  unrepaired formula (`exists_woodbury_pencil_omitted_term_counterexample`) are proved below.
-/

public section

open scoped ComplexOrder InnerProductSpace Matrix

namespace Papers.arxiv_2105_14641

/-! ### Section III.D: Woodbury Pencil Simplification and Complexity Analysis -/

section ComplexityAndWoodbury

variable {N N_ris : ℕ}

private lemma effectiveRow_mul_conjTranspose_eq_smul (z : Fin N → ℂ) :
    effectiveRow z * (effectiveRow z)ᴴ =
      ((effectiveRow z * (effectiveRow z)ᴴ) 0 0) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
  ext i j
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
  simp

private lemma effectiveRow_mul_conjTranspose_zero_re_nonneg (z : Fin N → ℂ) :
    0 ≤ ((effectiveRow z * (effectiveRow z)ᴴ) 0 0).re := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, effectiveRow_apply]
  rw [Complex.re_sum]
  refine Finset.sum_nonneg fun j _ ↦ ?_
  change 0 ≤ (z j * starRingEnd ℂ (z j)).re
  rw [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  nlinarith [mul_self_nonneg (z j).re, mul_self_nonneg (z j).im]

private lemma one_add_mul_effectiveRow_ne_zero {P : ℝ} (hP : 0 ≤ P) (z : Fin N → ℂ) :
    (1 : ℂ) + (P : ℂ) * (effectiveRow z * (effectiveRow z)ᴴ) 0 0 ≠ 0 := by
  intro h0
  have hre := congr_arg Complex.re h0
  simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.zero_re] at hre
  have hnn := effectiveRow_mul_conjTranspose_zero_re_nonneg z
  nlinarith

private lemma channelGramEve_mul_self (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ie_hat : Fin N_ris → ℂ) (h_ae_hat : Fin N → ℂ) (θ : Fin N_ris → ℂ) :
    channelGramEve H_ai h_ie_hat h_ae_hat θ * channelGramEve H_ai h_ie_hat h_ae_hat θ =
      ((effectiveRow (effectiveChannelEve H_ai h_ie_hat h_ae_hat θ) *
        (effectiveRow (effectiveChannelEve H_ai h_ie_hat h_ae_hat θ))ᴴ) 0 0) •
        channelGramEve H_ai h_ie_hat h_ae_hat θ := by
  set z_e := effectiveChannelEve H_ai h_ie_hat h_ae_hat θ
  rw [channelGramEve_def]
  calc ((effectiveRow z_e)ᴴ * effectiveRow z_e) * ((effectiveRow z_e)ᴴ * effectiveRow z_e)
      = (effectiveRow z_e)ᴴ * (effectiveRow z_e * (effectiveRow z_e)ᴴ) * effectiveRow z_e := by
          simp only [Matrix.mul_assoc]
    _ = (effectiveRow z_e)ᴴ *
          (((effectiveRow z_e * (effectiveRow z_e)ᴴ) 0 0) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) *
          effectiveRow z_e := by
          conv_lhs => rw [effectiveRow_mul_conjTranspose_eq_smul z_e]
    _ = ((effectiveRow z_e * (effectiveRow z_e)ᴴ) 0 0) •
          ((effectiveRow z_e)ᴴ * effectiveRow z_e) := by
          simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]

/-- Rank-1 Woodbury matrix inverse identity
`(P\mathbf{Z}_e(\boldsymbol{\theta}) + \mathbf{I})^{-1} =
\mathbf{I} - \frac{P\mathbf{Z}_e(\boldsymbol{\theta})}
{1 + P\mathbf{z}_e(\boldsymbol{\theta})\mathbf{z}_e^\dagger(\boldsymbol{\theta})}`
(Section III.D, line 589). -/
theorem eveShiftedGram_inv_eq_woodbury (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ie_hat : Fin N_ris → ℂ) (h_ae_hat : Fin N → ℂ)
    {P : ℝ} (hP : 0 ≤ P) (θ : Fin N_ris → ℂ) :
    (eveShiftedGram H_ai h_ie_hat h_ae_hat P θ)⁻¹ =
      1 - ((P : ℂ) / (1 + (P : ℂ) *
        (effectiveRow (effectiveChannelEve H_ai h_ie_hat h_ae_hat θ) *
          (effectiveRow (effectiveChannelEve H_ai h_ie_hat h_ae_hat θ))ᴴ) 0 0)) •
        channelGramEve H_ai h_ie_hat h_ae_hat θ := by
  set z_e := effectiveChannelEve H_ai h_ie_hat h_ae_hat θ
  set Z_e := channelGramEve H_ai h_ie_hat h_ae_hat θ
  set s : ℂ := (effectiveRow z_e * (effectiveRow z_e)ᴴ) 0 0
  have hd : (1 : ℂ) + (P : ℂ) * s ≠ 0 := one_add_mul_effectiveRow_ne_zero hP z_e
  refine Matrix.inv_eq_right_inv ?_
  rw [eveShiftedGram_def, mul_sub, mul_one, add_mul, one_mul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, channelGramEve_mul_self]
  have hcombine :
      ((P : ℂ) • Z_e - (((P : ℂ) * ((P : ℂ) / (1 + (P : ℂ) * s))) • (s • Z_e) +
        ((P : ℂ) / (1 + (P : ℂ) * s)) • Z_e)) = 0 := by
    rw [smul_smul, ← add_smul, ← sub_smul]
    have hcoeff : (P : ℂ) - ((P : ℂ) * ((P : ℂ) / (1 + (P : ℂ) * s)) * s +
        (P : ℂ) / (1 + (P : ℂ) * s)) = 0 := by
      field_simp [hd]
      ring
    rw [hcoeff, zero_smul]
  calc ((P : ℂ) • Z_e + 1) -
        (((P : ℂ) * ((P : ℂ) / (1 + (P : ℂ) * s))) • (s • Z_e) +
          ((P : ℂ) / (1 + (P : ℂ) * s)) • Z_e)
      = 1 + ((P : ℂ) • Z_e - (((P : ℂ) * ((P : ℂ) / (1 + (P : ℂ) * s))) • (s • Z_e) +
          ((P : ℂ) / (1 + (P : ℂ) * s)) • Z_e)) := by
          abel
    _ = 1 := by rw [hcombine, add_zero]

/-- Exact Woodbury decomposition of the generalized Rayleigh pencil
`(P\mathbf{Z}_e(\boldsymbol{\theta}) + \mathbf{I})^{-1}
(P\mathbf{Z}_b(\boldsymbol{\theta}) + \mathbf{I})` in Gram-matrix form
(Section III.D, lines 591–594, with the omitted `-P\mathbf{Z}_e(\boldsymbol{\theta})` term
restored). -/
theorem rayleighPencilMatrix_eq_woodbury_gram (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ib_hat h_ie_hat : Fin N_ris → ℂ) (h_ab_hat h_ae_hat : Fin N → ℂ)
    {P : ℝ} (hP : 0 ≤ P) (θ : Fin N_ris → ℂ) :
    rayleighPencilMatrix H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P θ =
      1 + (P : ℂ) • channelGramBob H_ai h_ib_hat h_ab_hat θ -
        ((1 + (P : ℂ) *
            (effectiveRow (effectiveChannelEve H_ai h_ie_hat h_ae_hat θ) *
              (effectiveRow (effectiveChannelEve H_ai h_ie_hat h_ae_hat θ))ᴴ) 0 0)⁻¹) •
          ((P : ℂ) • channelGramEve H_ai h_ie_hat h_ae_hat θ +
            (P : ℂ) ^ 2 • (channelGramEve H_ai h_ie_hat h_ae_hat θ *
              channelGramBob H_ai h_ib_hat h_ab_hat θ)) := by
  set Z_b := channelGramBob H_ai h_ib_hat h_ab_hat θ
  set Z_e := channelGramEve H_ai h_ie_hat h_ae_hat θ
  set d : ℂ := 1 + (P : ℂ) *
    (effectiveRow (effectiveChannelEve H_ai h_ie_hat h_ae_hat θ) *
      (effectiveRow (effectiveChannelEve H_ai h_ie_hat h_ae_hat θ))ᴴ) 0 0
  rw [rayleighPencilMatrix_def,
    eveShiftedGram_inv_eq_woodbury H_ai h_ie_hat h_ae_hat hP θ,
    bobShiftedGram_def, sub_mul, one_mul, mul_add, mul_one, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, smul_add, smul_smul, smul_smul]
  have hc1 : d⁻¹ * (P : ℂ) = (P : ℂ) / d := div_eq_inv_mul (P : ℂ) d |>.symm
  have hc2 : d⁻¹ * (P : ℂ) ^ 2 = (P : ℂ) / d * (P : ℂ) := by
    rw [div_eq_inv_mul]
    ring
  rw [hc1, hc2, add_comm (1 : Matrix (Fin N) (Fin N) ℂ) ((P : ℂ) • Z_b)]
  abel

/-- Factored scalar-inner-product Woodbury form of
`(P\mathbf{Z}_e(\boldsymbol{\theta}) + \mathbf{I})^{-1}
(P\mathbf{Z}_b(\boldsymbol{\theta}) + \mathbf{I})` isolating the `1 \times 1` scalars
`\mathbf{z}_e\mathbf{z}_e^\dagger` and `\mathbf{z}_e\mathbf{z}_b^\dagger`
(Section III.D, lines 593–598). -/
theorem rayleighPencilMatrix_eq_woodbury (H_ai : Matrix (Fin N_ris) (Fin N) ℂ)
    (h_ib_hat h_ie_hat : Fin N_ris → ℂ) (h_ab_hat h_ae_hat : Fin N → ℂ)
    {P : ℝ} (hP : 0 ≤ P) (θ : Fin N_ris → ℂ) :
    rayleighPencilMatrix H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P θ =
      1 + (P : ℂ) • channelGramBob H_ai h_ib_hat h_ab_hat θ -
        ((1 + (P : ℂ) *
            (effectiveRow (effectiveChannelEve H_ai h_ie_hat h_ae_hat θ) *
              (effectiveRow (effectiveChannelEve H_ai h_ie_hat h_ae_hat θ))ᴴ) 0 0)⁻¹) •
          ((P : ℂ) • channelGramEve H_ai h_ie_hat h_ae_hat θ +
            ((P : ℂ) ^ 2 *
              (effectiveRow (effectiveChannelEve H_ai h_ie_hat h_ae_hat θ) *
                (effectiveRow (effectiveChannelBob H_ai h_ib_hat h_ab_hat θ))ᴴ) 0 0) •
              ((effectiveRow (effectiveChannelEve H_ai h_ie_hat h_ae_hat θ))ᴴ *
                effectiveRow (effectiveChannelBob H_ai h_ib_hat h_ab_hat θ))) := by
  rw [rayleighPencilMatrix_eq_woodbury_gram H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat hP θ]
  congr 2
  set z_b := effectiveChannelBob H_ai h_ib_hat h_ab_hat θ
  set z_e := effectiveChannelEve H_ai h_ie_hat h_ae_hat θ
  have hprod : channelGramEve H_ai h_ie_hat h_ae_hat θ *
      channelGramBob H_ai h_ib_hat h_ab_hat θ =
      ((effectiveRow z_e * (effectiveRow z_b)ᴴ) 0 0) •
        ((effectiveRow z_e)ᴴ * effectiveRow z_b) := by
    rw [channelGramEve_def, channelGramBob_def]
    have h1x1 : effectiveRow z_e * (effectiveRow z_b)ᴴ =
        ((effectiveRow z_e * (effectiveRow z_b)ᴴ) 0 0) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
      ext i j
      rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
      simp
    calc ((effectiveRow z_e)ᴴ * effectiveRow z_e) * ((effectiveRow z_b)ᴴ * effectiveRow z_b)
        = (effectiveRow z_e)ᴴ * (effectiveRow z_e * (effectiveRow z_b)ᴴ) * effectiveRow z_b := by
            simp only [Matrix.mul_assoc]
      _ = (effectiveRow z_e)ᴴ *
            (((effectiveRow z_e * (effectiveRow z_b)ᴴ) 0 0) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) *
            effectiveRow z_b := by
            conv_lhs => rw [h1x1]
      _ = ((effectiveRow z_e * (effectiveRow z_b)ᴴ) 0 0) •
            ((effectiveRow z_e)ᴴ * effectiveRow z_b) := by
            simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
  rw [hprod, smul_smul]

/-- Concrete counterexample (`N = 2`, `N_ris = 1`, `P = 1`) demonstrating that the literal
display in Section III.D, line 593—which omits
`-\frac{P\mathbf{Z}_e(\boldsymbol{\theta})}{1 +
P\mathbf{z}_e(\boldsymbol{\theta})\mathbf{z}_e^\dagger(\boldsymbol{\theta})}`—does not equal
`(P\mathbf{Z}_e(\boldsymbol{\theta}) + \mathbf{I})^{-1}
(P\mathbf{Z}_b(\boldsymbol{\theta}) + \mathbf{I})` even when `\mathbf{z}_b(\boldsymbol{\theta}) =
\mathbf{0}`. -/
theorem exists_woodbury_pencil_omitted_term_counterexample :
    ∃ (H_ai : Matrix (Fin 1) (Fin 2) ℂ) (h_ib_hat h_ie_hat : Fin 1 → ℂ)
      (h_ab_hat h_ae_hat : Fin 2 → ℂ) (P : ℝ) (θ : Fin 1 → ℂ),
      0 < P ∧ θ ∈ feasiblePhaseShifts 1 ∧
      rayleighPencilMatrix H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat P θ ≠
        1 + (P : ℂ) • channelGramBob H_ai h_ib_hat h_ab_hat θ -
          ((P : ℂ) ^ 2 / (1 + (P : ℂ) *
            (effectiveRow (effectiveChannelEve H_ai h_ie_hat h_ae_hat θ) *
              (effectiveRow (effectiveChannelEve H_ai h_ie_hat h_ae_hat θ))ᴴ) 0 0)) •
            (channelGramEve H_ai h_ie_hat h_ae_hat θ *
              channelGramBob H_ai h_ib_hat h_ab_hat θ) := by
  refine ⟨0, 0, 0, 0, ![1, 0], 1, fun _ ↦ 1, zero_lt_one,
    mem_feasiblePhaseShifts_iff.mpr fun _ ↦ norm_one, ?_⟩
  intro heq
  have h00 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) heq
  rw [rayleighPencilMatrix_eq_woodbury_gram _ _ _ _ _ zero_le_one] at h00
  have hzb : channelGramBob (0 : Matrix (Fin 1) (Fin 2) ℂ) 0 0 (fun _ ↦ 1) = 0 := by
    ext i j
    rw [channelGramBob_def]
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, effectiveRow_apply,
      effectiveChannelBob_apply]
  have hze00 : channelGramEve (0 : Matrix (Fin 1) (Fin 2) ℂ) 0 ![1, 0] (fun _ ↦ 1) 0 0 = 1 := by
    rw [channelGramEve_def]
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, effectiveRow_apply,
      effectiveChannelEve_apply]
  have hsee : (effectiveRow (effectiveChannelEve (0 : Matrix (Fin 1) (Fin 2) ℂ) 0 ![1, 0]
      (fun _ ↦ 1)) *
      (effectiveRow (effectiveChannelEve (0 : Matrix (Fin 1) (Fin 2) ℂ) 0 ![1, 0]
        (fun _ ↦ 1)))ᴴ) 0 0 = 1 := by
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, effectiveRow_apply,
      effectiveChannelEve_apply]
  rw [hzb, hsee] at h00
  simp only [smul_zero, Matrix.mul_zero, add_zero, Matrix.sub_apply,
    Matrix.one_apply_eq, Matrix.smul_apply, hze00, smul_eq_mul, mul_one, Complex.ofReal_one] at h00
  norm_num at h00

/-- Complex multiplication count per beamforming update `\mathbf{w}_n`
(Section III.D, lines 580–608): `N N_{\mathrm{ris}}` for `P\mathbf{z}_b`, `N^2 / 2` for
`P\mathbf{Z}_b`, `2N + N^2` for the rank-1 Woodbury pencil product, and `N^3` for
`\mathbf{u}_{\max}`. -/
def wUpdateMulCount (N N_ris : ℕ) : ℕ :=
  N * N_ris + N ^ 2 / 2 + (2 * N + N ^ 2) + N ^ 3

theorem wUpdateMulCount_def (N N_ris : ℕ) :
    wUpdateMulCount N N_ris = N * N_ris + N ^ 2 / 2 + (2 * N + N ^ 2) + N ^ 3 := by
  unfold wUpdateMulCount; rfl

/-- Complex multiplication count to update one phase shift `\theta_l` via
`\alpha_{bl}, \beta_{bl}, \alpha_{el}, \beta_{el}` once `\mathbf{a}_b, \mathbf{a}_e` are formed
(Section III.D, lines 609–611): `O(N_{\mathrm{ris}})` multiplications. -/
def phaseUpdateMulCount (N_ris : ℕ) : ℕ :=
  4 * N_ris

theorem phaseUpdateMulCount_def (N_ris : ℕ) :
    phaseUpdateMulCount N_ris = 4 * N_ris := by
  unfold phaseUpdateMulCount; rfl

/-- Complex multiplication count per full RIS phase-shift sweep across `N_{\mathrm{ris}}`
elements (Section III.D, lines 609–613): `2 N N_{\mathrm{ris}}` to compute `\mathbf{a}_b,
\mathbf{a}_e` and `N_{\mathrm{ris}} \cdot \mathrm{phaseUpdateMulCount}(N_{\mathrm{ris}})` across
`l \in \mathcal{L}`. -/
def phaseSweepMulCount (N N_ris : ℕ) : ℕ :=
  2 * N * N_ris + N_ris * phaseUpdateMulCount N_ris

theorem phaseSweepMulCount_def (N N_ris : ℕ) :
    phaseSweepMulCount N N_ris = 2 * N * N_ris + N_ris * phaseUpdateMulCount N_ris := by
  unfold phaseSweepMulCount; rfl

/-- Total complex multiplication count per iteration of Algorithm 1
(Section III.D, lines 614–616). -/
def bcamIterMulCount (N N_ris : ℕ) : ℕ :=
  wUpdateMulCount N N_ris + phaseSweepMulCount N N_ris

theorem bcamIterMulCount_def (N N_ris : ℕ) :
    bcamIterMulCount N N_ris = wUpdateMulCount N N_ris + phaseSweepMulCount N N_ris := by
  unfold bcamIterMulCount; rfl

/-- Per-`w`-update complexity `\mathcal{O}(N^3 + N N_{\mathrm{ris}})` (Section III.D, line 608). -/
theorem wUpdateMulCount_isBigO :
    (fun p : ℕ × ℕ ↦ (wUpdateMulCount p.1 p.2 : ℝ)) =O[Filter.atTop]
      (fun p : ℕ × ℕ ↦ (p.1 : ℝ) ^ 3 + (p.1 : ℝ) * (p.2 : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨5, Filter.eventually_atTop.mpr ⟨(1, 1), fun p hp ↦ ?_⟩⟩
  have hN1 : (1 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast hp.1
  have hR1 : (1 : ℝ) ≤ (p.2 : ℝ) := by exact_mod_cast hp.2
  have hhalf : ((p.1 ^ 2 / 2 : ℕ) : ℝ) ≤ (p.1 : ℝ) ^ 2 := by
    have hnat : p.1 ^ 2 / 2 ≤ p.1 ^ 2 := Nat.div_le_self _ _
    exact_mod_cast hnat
  have hN_le_N3 : (p.1 : ℝ) ≤ (p.1 : ℝ) ^ 3 := by nlinarith
  have hN2_le_N3 : (p.1 : ℝ) ^ 2 ≤ (p.1 : ℝ) ^ 3 := by nlinarith
  have hNR_nn : 0 ≤ (p.1 : ℝ) * (p.2 : ℝ) := by positivity
  have hN3_nn : 0 ≤ (p.1 : ℝ) ^ 3 := by positivity
  rw [wUpdateMulCount_def, Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (by positivity)]
  push_cast
  nlinarith

/-- Per-element phase-shift parameter complexity `\mathcal{O}(N_{\mathrm{ris}})`
(Section III.D, lines 609–611). -/
theorem phaseUpdateMulCount_isBigO :
    (fun N_ris : ℕ ↦ (phaseUpdateMulCount N_ris : ℝ)) =O[Filter.atTop]
      (fun N_ris : ℕ ↦ (N_ris : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨4, Filter.eventually_atTop.mpr ⟨0, fun N_ris _ ↦ ?_⟩⟩
  rw [phaseUpdateMulCount_def, Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (Nat.cast_nonneg _)]
  push_cast
  linarith

/-- Per-sweep RIS phase-shift complexity `\mathcal{O}(N N_{\mathrm{ris}} + N_{\mathrm{ris}}^2)`
(Section III.D, lines 609–613). -/
theorem phaseSweepMulCount_isBigO :
    (fun p : ℕ × ℕ ↦ (phaseSweepMulCount p.1 p.2 : ℝ)) =O[Filter.atTop]
      (fun p : ℕ × ℕ ↦ (p.1 : ℝ) * (p.2 : ℝ) + (p.2 : ℝ) ^ 2) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨4, Filter.eventually_atTop.mpr ⟨(0, 0), fun p _ ↦ ?_⟩⟩
  have hNR_nn : 0 ≤ (p.1 : ℝ) * (p.2 : ℝ) := by positivity
  have hR2_nn : 0 ≤ (p.2 : ℝ) ^ 2 := by positivity
  rw [phaseSweepMulCount_def, phaseUpdateMulCount_def, Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (by positivity)]
  push_cast
  nlinarith

/-- Overall per-iteration complexity
`\mathcal{O}(N^3 + N N_{\mathrm{ris}} + N_{\mathrm{ris}}^2)` of Algorithm 1
(Section III.D, line 616). -/
theorem bcamIterMulCount_isBigO :
    (fun p : ℕ × ℕ ↦ (bcamIterMulCount p.1 p.2 : ℝ)) =O[Filter.atTop]
      (fun p : ℕ × ℕ ↦ (p.1 : ℝ) ^ 3 + (p.1 : ℝ) * (p.2 : ℝ) + (p.2 : ℝ) ^ 2) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨5, Filter.eventually_atTop.mpr ⟨(1, 1), fun p hp ↦ ?_⟩⟩
  have hN1 : (1 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast hp.1
  have hR1 : (1 : ℝ) ≤ (p.2 : ℝ) := by exact_mod_cast hp.2
  have hhalf : ((p.1 ^ 2 / 2 : ℕ) : ℝ) ≤ (p.1 : ℝ) ^ 2 := by
    have hnat : p.1 ^ 2 / 2 ≤ p.1 ^ 2 := Nat.div_le_self _ _
    exact_mod_cast hnat
  have hN_le_N3 : (p.1 : ℝ) ≤ (p.1 : ℝ) ^ 3 := by nlinarith
  have hN2_le_N3 : (p.1 : ℝ) ^ 2 ≤ (p.1 : ℝ) ^ 3 := by nlinarith
  have hNR_nn : 0 ≤ (p.1 : ℝ) * (p.2 : ℝ) := by positivity
  have hN3_nn : 0 ≤ (p.1 : ℝ) ^ 3 := by positivity
  have hR2_nn : 0 ≤ (p.2 : ℝ) ^ 2 := by positivity
  rw [bcamIterMulCount_def, wUpdateMulCount_def, phaseSweepMulCount_def, phaseUpdateMulCount_def,
    Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  push_cast
  nlinarith

end ComplexityAndWoodbury

/-! ### Concrete Non-Vacuity Verification (`N = 2`, `N_ris = 2`, `P = 1`) -/

section NonVacuityWitness

private noncomputable def witnessHai : Matrix (Fin 2) (Fin 2) ℂ := 1

private noncomputable def witnessHib : Fin 2 → ℂ := ![1, 1]

private noncomputable def witnessHie : Fin 2 → ℂ := ![0, 1]

private noncomputable def witnessHab : Fin 2 → ℂ := ![1, 0]

private noncomputable def witnessHae : Fin 2 → ℂ := ![0, 1]

private noncomputable def witnessTheta0 : Fin 2 → ℂ := ![1, 1]

private noncomputable def witnessW0 : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 0]

private lemma witnessTheta0_mem : witnessTheta0 ∈ feasiblePhaseShifts 2 := by
  rw [mem_feasiblePhaseShifts_iff]
  intro l
  fin_cases l <;> simp [witnessTheta0]

private lemma witnessW0_norm_sq : ‖witnessW0‖ ^ 2 = 1 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [witnessW0, Fin.sum_univ_two]

private lemma witnessSinrRatio_w0 :
    sinrRatio witnessHai witnessHib witnessHie witnessHab witnessHae
      witnessW0 witnessTheta0 = 5 := by
  rw [sinrRatio_def]
  have hbob : effectiveChannelBob witnessHai witnessHib witnessHab witnessTheta0 ⬝ᵥ
      witnessW0.ofLp = 2 := by
    simp [effectiveChannelBob_apply, witnessHai, witnessHib, witnessHab, witnessTheta0, witnessW0,
      dotProduct, Fin.sum_univ_two]
    norm_num
  have heve : effectiveChannelEve witnessHai witnessHie witnessHae witnessTheta0 ⬝ᵥ
      witnessW0.ofLp = 0 := by
    simp [effectiveChannelEve_apply, witnessHai, witnessHie, witnessHae, witnessTheta0, witnessW0,
      dotProduct, Fin.sum_univ_two]
  rw [hbob, heve]
  norm_num

/-- Concrete non-vacuity witness (`N = 2`, `N_ris = 2`, `P = 1`) jointly satisfying the feasible
set constraints `(\mathbf{w}_0, \boldsymbol{\theta}_0) \in \mathcal{S}_w \times
\mathcal{S}_\theta`, strict secrecy SINR advantage `1 < f(\mathbf{w}_{\mathrm{opt}},
\boldsymbol{\theta}_0)`, strictly positive achievable secrecy rate `0 < R_s`, and strictly
positive statistical-QoS effective secrecy rate `0 < E_s`. -/
theorem exists_nonVacuityWitness {Ω : Type*} [MeasureTheory.MeasureSpace Ω]
    [MeasureTheory.IsProbabilityMeasure (MeasureTheory.volume : MeasureTheory.Measure Ω)] :
    ∃ (H_ai : Matrix (Fin 2) (Fin 2) ℂ) (h_ib_hat h_ie_hat : Fin 2 → ℂ)
      (h_ab_hat h_ae_hat : Fin 2 → ℂ) (w₀ : EuclideanSpace ℂ (Fin 2)) (θ₀ : Fin 2 → ℂ),
      (w₀, θ₀) ∈ feasibleBeamformers 2 1 ×ˢ feasiblePhaseShifts 2 ∧
      1 < sinrRatio H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat
        (optimalBeamformer H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat 1 zero_lt_one θ₀) θ₀ ∧
      0 < achievableSecrecyRate H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat
        (optimalBeamformer H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat 1 zero_lt_one θ₀) θ₀ ∧
      0 < effectiveSecrecyRate (Ω := Ω) 1 1 1
        (fun _ ↦ achievableSecrecyRate H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat
          (optimalBeamformer H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat 1 zero_lt_one θ₀) θ₀) := by
  have hgt : 1 < sinrRatio witnessHai witnessHib witnessHie witnessHab witnessHae
      (optimalBeamformer witnessHai witnessHib witnessHie witnessHab witnessHae 1 zero_lt_one
        witnessTheta0)
      witnessTheta0 := by
    have hle := sinrRatio_le_optimalBeamformer_of_norm_sq_eq witnessHai witnessHib witnessHie
      witnessHab witnessHae 1 zero_lt_one witnessTheta0 witnessW0_norm_sq
    rw [witnessSinrRatio_w0] at hle
    linarith
  refine ⟨witnessHai, witnessHib, witnessHie, witnessHab, witnessHae, witnessW0, witnessTheta0,
    ⟨by rw [mem_feasibleBeamformers_iff, witnessW0_norm_sq], witnessTheta0_mem⟩, hgt, ?_, ?_⟩
  · rw [achievableSecrecyRate_def]
    exact Real.logb_pos (by norm_num) hgt
  · rw [effectiveSecrecyRate_const one_ne_zero one_ne_zero one_ne_zero, achievableSecrecyRate_def]
    exact Real.logb_pos (by norm_num) hgt

private lemma complex_eq_one_of_norm_one_and_le_norm_sq_two_add {z : ℂ} (hz : ‖z‖ = 1)
    (hle : 9 ≤ ‖(2 : ℂ) + z‖ ^ 2) : z = 1 := by
  have hnormsq : ‖(2 : ℂ) + z‖ ^ 2 = 5 + 4 * z.re := by
    rw [← Complex.normSq_eq_norm_sq]
    have hnz : Complex.normSq z = 1 := by rw [Complex.normSq_eq_norm_sq, hz, one_pow]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.re_ofNat,
      Complex.im_ofNat] at hnz ⊢
    linarith
  have hre : z.re = 1 := by
    have hre_le : z.re ≤ 1 := hz ▸ Complex.re_le_norm z
    linarith
  have him : z.im = 0 := by
    have hnz : z.re ^ 2 + z.im ^ 2 = 1 := by
      have h := Complex.normSq_eq_norm_sq z
      rw [hz, one_pow, Complex.normSq_apply] at h
      linarith
    nlinarith
  exact Complex.ext hre him

private lemma unique_coord_max_at_witness :
    HasUniquePhaseCoordMax (Matrix.of ![![1, 0], ![1, 0]] : Matrix (Fin 2) (Fin 2) ℂ)
      ![1, 1] 0 ![1, 0] 0 (WithLp.toLp 2 ![1, 0]) ![1, 1] := by
  rw [hasUniquePhaseCoordMax_def]
  intro l z₁ z₂ hz₁ hz₂ hmax₁ hmax₂
  have hdot : ∀ u : ℂ,
      effectiveChannelBob (Matrix.of ![![1, 0], ![1, 0]] : Matrix (Fin 2) (Fin 2) ℂ)
          ![1, 1] ![1, 0] (Function.update (![1, 1] : Fin 2 → ℂ) l u) ⬝ᵥ
          (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℂ (Fin 2)).ofLp = (2 : ℂ) + u := by
    intro u
    fin_cases l <;>
      simp [effectiveChannelBob_apply, dotProduct, Fin.sum_univ_two] <;> ring
  have heve : ∀ u : ℂ,
      effectiveChannelEve (Matrix.of ![![1, 0], ![1, 0]] : Matrix (Fin 2) (Fin 2) ℂ) 0 0
          (Function.update (![1, 1] : Fin 2 → ℂ) l u) ⬝ᵥ
          (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℂ (Fin 2)).ofLp = 0 := by
    intro u
    simp [effectiveChannelEve_apply, dotProduct]
  have hratio : ∀ u : ℂ,
      sinrRatio (Matrix.of ![![1, 0], ![1, 0]] : Matrix (Fin 2) (Fin 2) ℂ) ![1, 1] 0 ![1, 0] 0
          (WithLp.toLp 2 ![1, 0]) (Function.update (![1, 1] : Fin 2 → ℂ) l u) =
        1 + ‖(2 : ℂ) + u‖ ^ 2 := by
    intro u
    rw [sinrRatio_def, hdot u, heve u]
    simp
  have h1 := hmax₁ 1 norm_one
  have h2 := hmax₂ 1 norm_one
  simp only [hratio 1, hratio z₁, hratio z₂] at h1 h2
  have hnorm9 : (9 : ℝ) = ‖(2 : ℂ) + 1‖ ^ 2 := by norm_num
  have hz₁1 := complex_eq_one_of_norm_one_and_le_norm_sq_two_add hz₁ (by linarith)
  have hz₂1 := complex_eq_one_of_norm_one_and_le_norm_sq_two_add hz₂ (by linarith)
  exact hz₁1.trans hz₂1.symm

/-- Concrete non-degenerate witness (`N = 2`, `N_{\mathrm{ris}} = 2`, `P = 1`) demonstrating that
`HasUniquePhaseCoordMax` and `IsBlockCoordinateMaximizer` are jointly satisfiable on genuine
MISO-RIS carriers. -/
theorem exists_hasUniquePhaseCoordMax_witness :
    ∃ (H_ai : Matrix (Fin 2) (Fin 2) ℂ) (h_ib_hat h_ie_hat : Fin 2 → ℂ)
      (h_ab_hat h_ae_hat : Fin 2 → ℂ) (w : EuclideanSpace ℂ (Fin 2)) (θ : Fin 2 → ℂ),
      (w, θ) ∈ feasibleBeamformers 2 1 ×ˢ feasiblePhaseShifts 2 ∧
      HasUniquePhaseCoordMax H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat w θ ∧
      IsBlockCoordinateMaximizer H_ai h_ib_hat h_ie_hat h_ab_hat h_ae_hat 1 w θ := by
  let H_ai : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 0], ![1, 0]]
  let w : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let θ : Fin 2 → ℂ := ![1, 1]
  refine ⟨H_ai, ![1, 1], 0, ![1, 0], 0, w, θ, ⟨?_, ?_⟩, unique_coord_max_at_witness, ?_⟩
  · rw [mem_feasibleBeamformers_iff, EuclideanSpace.norm_sq_eq]
    simp [w, Fin.sum_univ_two]
  · rw [mem_feasiblePhaseShifts_iff]
    intro l
    fin_cases l <;> simp [θ]
  · rw [isBlockCoordinateMaximizer_def]
    refine ⟨?_, ?_⟩
    · intro w' hw'
      have hbob_w' : ‖effectiveChannelBob H_ai ![1, 1] ![1, 0] θ ⬝ᵥ w'.ofLp‖ ^ 2 ≤ 9 := by
        have hdot : effectiveChannelBob H_ai ![1, 1] ![1, 0] θ ⬝ᵥ w'.ofLp = 3 * w'.ofLp 0 := by
          simp only [H_ai, θ, effectiveChannelBob_apply, dotProduct, Fin.sum_univ_two,
            Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
          ring
        have hw'0 : ‖w'.ofLp 0‖ ^ 2 ≤ 1 := by
          have hw'norm : ‖w'‖ ^ 2 ≤ 1 := mem_feasibleBeamformers_iff.mp hw'
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hw'norm
          nlinarith [sq_nonneg ‖w'.ofLp 1‖]
        rw [hdot, norm_mul, mul_pow]
        norm_num
        nlinarith
      have hbob_w : effectiveChannelBob H_ai ![1, 1] ![1, 0] θ ⬝ᵥ w.ofLp = 3 := by
        dsimp [H_ai, θ, w]
        simp [effectiveChannelBob_apply, dotProduct, Fin.sum_univ_two]
        norm_num
      have heve_w : effectiveChannelEve H_ai 0 0 θ ⬝ᵥ w.ofLp = 0 := by
        simp [effectiveChannelEve_apply, dotProduct]
      rw [sinrRatio_def, sinrRatio_def, hbob_w, heve_w]
      have hden : 1 ≤ 1 + ‖effectiveChannelEve H_ai 0 0 θ ⬝ᵥ w'.ofLp‖ ^ 2 := by
        linarith [sq_nonneg ‖effectiveChannelEve H_ai 0 0 θ ⬝ᵥ w'.ofLp‖]
      have hnum_nn : 0 ≤ 1 + ‖effectiveChannelBob H_ai ![1, 1] ![1, 0] θ ⬝ᵥ w'.ofLp‖ ^ 2 := by
        linarith [sq_nonneg ‖effectiveChannelBob H_ai ![1, 1] ![1, 0] θ ⬝ᵥ w'.ofLp‖]
      have hnum : 1 + ‖effectiveChannelBob H_ai ![1, 1] ![1, 0] θ ⬝ᵥ w'.ofLp‖ ^ 2 ≤ 10 := by
        linarith
      calc (1 + ‖effectiveChannelBob H_ai ![1, 1] ![1, 0] θ ⬝ᵥ w'.ofLp‖ ^ 2) /
            (1 + ‖effectiveChannelEve H_ai 0 0 θ ⬝ᵥ w'.ofLp‖ ^ 2)
          ≤ (1 + ‖effectiveChannelBob H_ai ![1, 1] ![1, 0] θ ⬝ᵥ w'.ofLp‖ ^ 2) / 1 :=
            div_le_div_of_nonneg_left hnum_nn zero_lt_one hden
        _ ≤ 10 := by linarith
        _ = (1 + ‖(3 : ℂ)‖ ^ 2) / (1 + ‖(0 : ℂ)‖ ^ 2) := by norm_num
    · intro l θ_l hθ_l
      have hdot : effectiveChannelBob H_ai ![1, 1] ![1, 0] (Function.update θ l θ_l) ⬝ᵥ w.ofLp =
          2 + θ_l := by
        dsimp [H_ai, θ, w]
        fin_cases l <;>
          simp [effectiveChannelBob_apply, dotProduct, Fin.sum_univ_two] <;> ring
      have heve_upd : effectiveChannelEve H_ai 0 0 (Function.update θ l θ_l) ⬝ᵥ w.ofLp = 0 := by
        simp [effectiveChannelEve_apply, dotProduct]
      have hbob_w : effectiveChannelBob H_ai ![1, 1] ![1, 0] θ ⬝ᵥ w.ofLp = 3 := by
        dsimp [H_ai, θ, w]
        simp [effectiveChannelBob_apply, dotProduct, Fin.sum_univ_two]
        norm_num
      have heve_w : effectiveChannelEve H_ai 0 0 θ ⬝ᵥ w.ofLp = 0 := by
        simp [effectiveChannelEve_apply, dotProduct]
      rw [sinrRatio_def, sinrRatio_def, hdot, heve_upd, hbob_w, heve_w]
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
        div_one]
      have hnorm : ‖(2 : ℂ) + θ_l‖ ≤ 3 := by
        calc ‖(2 : ℂ) + θ_l‖ ≤ ‖(2 : ℂ)‖ + ‖θ_l‖ := norm_add_le _ _
          _ = 3 := by rw [hθ_l]; norm_num
      have hsq : ‖(2 : ℂ) + θ_l‖ ^ 2 ≤ 9 := by
        nlinarith [norm_nonneg ((2 : ℂ) + θ_l)]
      have h9 : (‖(3 : ℂ)‖ ^ 2 : ℝ) = 9 := by norm_num
      linarith

end NonVacuityWitness

end Papers.arxiv_2105_14641

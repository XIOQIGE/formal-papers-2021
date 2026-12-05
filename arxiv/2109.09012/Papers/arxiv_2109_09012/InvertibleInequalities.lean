module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mubariz Garayev, Hocine Guediri, Najla
   Altwaijry, "Reverse inequalities for the Berezin number of operators", arXiv:2109.09012,
   https://arxiv.org/abs/2109.09012. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.ReproducingKernel.Berezin

/-!
# Reverse Berezin Number and Berezin Norm Inequalities for Invertible Operators

This module formalizes Section 2 of Mubariz Garayev, Hocine Guediri, and Najla Altwaijry,
*Reverse inequalities for the Berezin number of operators* (`arXiv:2109.09012v1`), on general
nonvanishing scalar reproducing kernel Hilbert spaces (`RKHS 𝕜 H X 𝕜` over `RCLike 𝕜`), together
with a concrete intended-domain realization on `TauCeti.HardySpace`.

## Main declarations

- `Papers.arxiv_2109_09012.berezinNorm_sub_le_iff_sq`: quadratic expansion characterization of
  `RKHS.berezinNorm (A - B) ≤ r` (`equ(2.3)`–`equ(2.4)`).
- `Papers.arxiv_2109_09012.norm_sq_apply_ge_inv_norm_sq`: lower norm bound
  `‖x‖ ^ 2 / ‖B⁻¹‖ ^ 2 ≤ ‖B x‖ ^ 2` for an invertible operator `B` (`equ(2.5)`).
- `Papers.arxiv_2109_09012.berezinNorm_le_inv_mul_berezinNumber_add_half_sq`: Proposition 2.1
  (`pro(2.1)`, `equ(2.2)`).
- `Papers.arxiv_2109_09012.berezinNorm_sub_berezinNumber_le_of_sub_smul_id`,
  `Papers.arxiv_2109_09012.berezinNorm_le_inv_mul_berezinNumber_sq_add`: Corollary 2.1(i)–(ii)
  (`cor(2.1)`).
- `Papers.arxiv_2109_09012.berezinNorm_le_of_berezinSymbol_modulus_sq_ge`: Proposition 2.2
  (`pro(2.2)`, `equ(2.10)`).
- `Papers.arxiv_2109_09012.berezinNorm_mul_opNorm_le`: Proposition 2.3 (`pro(2.3)`, `equ(2.13)`).
- `Papers.arxiv_2109_09012.berezinNorm_sq_sub_berezinNumber_sq_le`: the invertible adjoint-shift
  estimate (`equ(2.17)`).
- `Papers.arxiv_2109_09012.berezinNorm_le_inv_sqrt_sub_sq`: Proposition 2.4 (`pro(2.4)`,
  `equ(2.19)`).
- `Papers.arxiv_2109_09012.berezinNorm_le_berezinNumber_div_sqrt_one_sub_sq`,
  `Papers.arxiv_2109_09012.berezinNorm_le_inv_sqrt_sub_div_sq`: Remark 2.1(a)–(b) (`rem(2.1)`,
  `equ(2.20)`–`equ(2.21)`).
- `Papers.arxiv_2109_09012.berezinNorm_sq_le_of_inv_opNorm_mem_Ico`: Theorem 2.1 (`thm(2.1)`,
  `equ(2.23)`).
- `Papers.arxiv_2109_09012.berezinNorm_sq_le_sq_mul_berezinNumber_sq`,
  `Papers.arxiv_2109_09012.berezinNorm_sq_le_berezinNumber_sq_of_sub_adjoint`: repaired
  scalar-shift specialization (`equ(2.29)`) and adjoint-shift specialization (`equ(2.30)`).
- `Papers.arxiv_2109_09012.berezinNorm_sq_mul_opNorm_sq_sub_berezinNumber_sq`: Theorem 2.2
  (`thm(2.2)`, `equ(2.31)`).
- `Papers.arxiv_2109_09012.berezinNorm_sq_sub_berezinNumber_sq_of_sub_smul_id`,
  `Papers.arxiv_2109_09012.berezinNorm_sq_mul_opNorm_sq_sub_berezinNumber_sq_of_sub_adjoint`:
  repaired specializations (`equ(2.35)` and `equ(2.36)`).
- `Papers.arxiv_2109_09012.hardySpace_invertible_inequalities_witness`: concrete intended-domain
  witness on `TauCeti.HardySpace` for a non-scalar invertible operator.

## Source correspondence

From `main.tex` (Section 2, `arXiv:2109.09012v1`):
- `\label{pro(2.1)}`, `\label{equ(2.1)}`–`\label{equ(2.8)}`: `berezinNorm_sub_le_iff_sq`,
  `norm_sq_apply_ge_inv_norm_sq`, `berezinNorm_sq_add_inv_norm_sq_le`,
  `berezinNorm_le_inv_mul_berezinNumber_add_half_sq`.
- `\label{cor(2.1)}`: `berezinNorm_sub_berezinNumber_le_of_sub_smul_id`,
  `berezinNorm_le_inv_mul_berezinNumber_sq_add`.
- `\label{pro(2.2)}`, `\label{equ(2.10)}`:
  `berezinNorm_le_of_berezinSymbol_modulus_sq_ge`.
- `\label{pro(2.3)}`, `\label{equ(2.13)}`–`\label{equ(2.17)}`:
  `berezinNorm_mul_opNorm_le`, `berezinNorm_sq_sub_berezinNumber_sq_le`.
- `\label{pro(2.4)}`, `\label{equ(2.19)}`:
  `berezinNorm_le_inv_sqrt_sub_sq`.
- `\label{rem(2.1)}`, `\label{equ(2.21)}`:
  `berezinNorm_le_berezinNumber_div_sqrt_one_sub_sq`, `berezinNorm_le_inv_sqrt_sub_div_sq`.
- `\label{thm(2.1)}`, `\label{equ(2.22)}`–`\label{equ(2.30)}`:
  `berezinNorm_sq_le_of_inv_opNorm_mem_Ico`, `berezinNorm_sq_le_sq_mul_berezinNumber_sq`,
  `berezinNorm_sq_le_berezinNumber_sq_of_sub_adjoint`.
- `\label{thm(2.2)}`, `\label{equ(2.31)}`–`\label{equ(2.36)}`:
  `berezinNorm_sq_mul_opNorm_sq_sub_berezinNumber_sq`,
  `berezinNorm_sq_sub_berezinNumber_sq_of_sub_smul_id`,
  `berezinNorm_sq_mul_opNorm_sq_sub_berezinNumber_sq_of_sub_adjoint`.

## Formalization Notes

In `main.tex` (`arXiv:2109.09012v1`):
1. `equ(2.29)` writes `|\mu|^2 ber(A^2)` in place of `|\mu|^2 ber^2(A)` when specializing
   Theorem 2.1 (`equ(2.23)`) to `B = \mu I`.
2. `equ(2.35)` writes `\|A\|_{ber}^2 - ber(A^2)` in place of `\|A\|_{ber}^2 - ber^2(A)` when
   specializing Theorem 2.2 (`equ(2.31)`) to `B = \mu I`.
3. `equ(2.36)` writes `\|A\|_{ber}^4 - ber^2(A^2)` in place of `\|A\|_{ber}^2 \|A\|^2 - ber^2(A^2)`
   when specializing Theorem 2.2 (`equ(2.31)`) to `B = \mu A^*`.
4. `rem(2.1)(b)` (`equ(2.21)`) writes `\|A\| \ge r / |\mu|`; strict inequality `\|A\| > r / |\mu|`
   (corresponding to `r < \|B\|` in Proposition 2.4) is required for a nonzero denominator.

Machine-checked counterexamples on `TauCeti.HardySpace` for all four items are proved in
`Papers/arxiv_2109_09012/Errata.lean`.
-/

public section

noncomputable section

open ContinuousLinearMap Metric Set
open scoped ComplexConjugate InnerProductSpace

namespace Papers.arxiv_2109_09012

section GeneralRKHS

variable {𝕜 X H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H] [RKHS 𝕜 H X 𝕜]

omit [CompleteSpace H] in
private lemma inv_mul_self_apply {B : H →L[𝕜] H} (hB : IsUnit B) (x : H) :
    (↑(hB.unit⁻¹) : H →L[𝕜] H) (B x) = x := by
  have h1 : (↑(hB.unit⁻¹) : H →L[𝕜] H) * B = 1 := by
    calc (↑(hB.unit⁻¹) : H →L[𝕜] H) * B
        = (↑(hB.unit⁻¹) : H →L[𝕜] H) * ↑hB.unit := by rw [hB.unit_spec]
      _ = ↑(hB.unit⁻¹ * hB.unit) := (Units.val_mul _ _).symm
      _ = 1 := by rw [inv_mul_cancel, Units.val_one]
  have h2 := DFunLike.congr_fun h1 x
  simp only [mul_apply_eq_comp, one_apply_eq_self] at h2
  exact h2

omit [CompleteSpace H] in
private lemma self_mul_inv_apply {B : H →L[𝕜] H} (hB : IsUnit B) (x : H) :
    B ((↑(hB.unit⁻¹) : H →L[𝕜] H) x) = x := by
  have h1 : B * (↑(hB.unit⁻¹) : H →L[𝕜] H) = 1 := by
    calc B * (↑(hB.unit⁻¹) : H →L[𝕜] H)
        = (↑hB.unit : H →L[𝕜] H) * ↑(hB.unit⁻¹) := by rw [hB.unit_spec]
      _ = ↑(hB.unit * hB.unit⁻¹) := (Units.val_mul _ _).symm
      _ = 1 := by rw [mul_inv_cancel, Units.val_one]
  have h2 := DFunLike.congr_fun h1 x
  simp only [mul_apply_eq_comp, one_apply_eq_self] at h2
  exact h2

omit [CompleteSpace H] in
private lemma inv_opNorm_pos [Nontrivial H] {B : H →L[𝕜] H} (hB : IsUnit B) :
    0 < ‖(↑(hB.unit⁻¹) : H →L[𝕜] H)‖ := by
  refine norm_pos_iff.mpr fun h0 ↦ ?_
  obtain ⟨x, hx⟩ := exists_ne (0 : H)
  have h1 := inv_mul_self_apply hB x
  rw [h0, zero_apply] at h1
  exact hx h1.symm

omit [CompleteSpace H] in
private lemma opNorm_pos [Nontrivial H] {B : H →L[𝕜] H} (hB : IsUnit B) : 0 < ‖B‖ := by
  refine norm_pos_iff.mpr fun h0 ↦ ?_
  obtain ⟨x, hx⟩ := exists_ne (0 : H)
  have h1 := congrArg (fun T : H →L[𝕜] H ↦ T ((↑(hB.unit⁻¹) : H →L[𝕜] H) x)) h0
  rw [self_mul_inv_apply hB x, zero_apply] at h1
  exact hx h1

omit [CompleteSpace H] in
private lemma one_le_opNorm_mul_inv_opNorm [Nontrivial H] {B : H →L[𝕜] H} (hB : IsUnit B) :
    1 ≤ ‖B‖ * ‖(↑(hB.unit⁻¹) : H →L[𝕜] H)‖ := by
  have h1 : B * (↑(hB.unit⁻¹) : H →L[𝕜] H) = 1 := by
    calc B * (↑(hB.unit⁻¹) : H →L[𝕜] H)
        = (↑hB.unit : H →L[𝕜] H) * ↑(hB.unit⁻¹) := by rw [hB.unit_spec]
      _ = ↑(hB.unit * hB.unit⁻¹) := (Units.val_mul _ _).symm
      _ = 1 := by rw [mul_inv_cancel, Units.val_one]
  calc (1 : ℝ) = ‖(1 : H →L[𝕜] H)‖ := norm_one.symm
    _ = ‖B * (↑(hB.unit⁻¹) : H →L[𝕜] H)‖ := by rw [h1]
    _ ≤ ‖B‖ * ‖(↑(hB.unit⁻¹) : H →L[𝕜] H)‖ := norm_mul_le _ _

omit [CompleteSpace H] in
private lemma norm_sub_sq_expand (u v : H) :
    ‖u - v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 - 2 * RCLike.re ⟪v, u⟫_𝕜 := by
  have h1 : ⟪u - v, u - v⟫_𝕜 = ⟪u, u⟫_𝕜 + ⟪v, v⟫_𝕜 - (⟪v, u⟫_𝕜 + ⟪u, v⟫_𝕜) := by
    simp only [inner_sub_left, inner_sub_right]; ring
  have hconj : ⟪v, u⟫_𝕜 + ⟪u, v⟫_𝕜 = ((2 * RCLike.re ⟪v, u⟫_𝕜 : ℝ) : 𝕜) := by
    rw [← inner_conj_symm u v, RCLike.add_conj]
    push_cast
    ring
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K,
    hconj, ← RCLike.ofReal_pow, ← RCLike.ofReal_pow, ← RCLike.ofReal_pow,
    ← RCLike.ofReal_add, ← RCLike.ofReal_sub] at h1
  exact RCLike.ofReal_injective h1

/-- Quadratic inner-product expansion characterization of `RKHS.berezinNorm (A - B) ≤ r`
(`equ(2.3)`–`equ(2.4)`). -/
theorem berezinNorm_sub_le_iff_sq {A B : H →L[𝕜] H} {r : ℝ} (hr : 0 ≤ r) :
    RKHS.berezinNorm (A - B) ≤ r ↔
      ∀ x : X, ‖A (RKHS.normKerFun H x)‖ ^ 2 + ‖B (RKHS.normKerFun H x)‖ ^ 2 ≤
        2 * RCLike.re (RKHS.berezinSymbol (B.adjoint ∘L A) x) + r ^ 2 := by
  rw [RKHS.berezinNorm_le_iff hr]
  refine forall_congr' fun x ↦ ?_
  have hadj_x :
      ⟪RKHS.normKerFun H x, (B.adjoint ∘L A) (RKHS.normKerFun H x)⟫_𝕜 =
        ⟪B (RKHS.normKerFun H x), A (RKHS.normKerFun H x)⟫_𝕜 := by
    rw [comp_apply]
    exact ContinuousLinearMap.adjoint_inner_right B (RKHS.normKerFun H x)
      (A (RKHS.normKerFun H x))
  rw [sub_apply, ← sq_le_sq₀ (norm_nonneg _) hr,
    norm_sub_sq_expand (𝕜 := 𝕜) (A (RKHS.normKerFun H x)) (B (RKHS.normKerFun H x)),
    RKHS.berezinSymbol_def, hadj_x]
  constructor <;> intro h <;> linarith

omit [CompleteSpace H] in
/-- Pointwise quadratic lower bound `‖x‖ ^ 2 / ‖B⁻¹‖ ^ 2 ≤ ‖B x‖ ^ 2` for an invertible
operator `B` (`equ(2.5)`). -/
theorem norm_sq_apply_ge_inv_norm_sq [Nontrivial H] {B : H →L[𝕜] H} (hB : IsUnit B) (x : H) :
    ‖x‖ ^ 2 / ‖(↑(hB.unit⁻¹) : H →L[𝕜] H)‖ ^ 2 ≤ ‖B x‖ ^ 2 := by
  set Binv : H →L[𝕜] H := ↑(hB.unit⁻¹)
  have hβ : 0 < ‖Binv‖ := inv_opNorm_pos hB
  have hx : ‖x‖ ≤ ‖Binv‖ * ‖B x‖ := by
    calc ‖x‖ = ‖Binv (B x)‖ := by rw [inv_mul_self_apply hB x]
      _ ≤ ‖Binv‖ * ‖B x‖ := Binv.le_opNorm (B x)
  have hsq : ‖x‖ ^ 2 ≤ (‖Binv‖ * ‖B x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx 2
  rw [div_le_iff₀ (sq_pos_of_pos hβ)]
  nlinarith

/-- Intermediate quadratic Berezin norm estimate (`equ(2.7)`): if `B` is invertible and
`RKHS.berezinNorm (A - B) ≤ r`, then
`RKHS.berezinNorm A ^ 2 + ‖B⁻¹‖⁻¹ ^ 2 ≤ 2 * RKHS.berezinNumber (B.adjoint ∘L A) + r ^ 2`. -/
theorem berezinNorm_sq_add_inv_norm_sq_le [Nonempty X] [RKHS.IsNonvanishing H]
    {A B : H →L[𝕜] H} (hB : IsUnit B) {r : ℝ} (hr : 0 ≤ r) (hAB : RKHS.berezinNorm (A - B) ≤ r) :
    RKHS.berezinNorm A ^ 2 + ‖(↑(hB.unit⁻¹) : H →L[𝕜] H)‖⁻¹ ^ 2 ≤
      2 * RKHS.berezinNumber (B.adjoint ∘L A) + r ^ 2 := by
  have : Nontrivial H := RKHS.nontrivial_of_isNonvanishing H
  set Binv : H →L[𝕜] H := ↑(hB.unit⁻¹)
  have hβ : 0 < ‖Binv‖ := inv_opNorm_pos hB
  have hpt : ∀ x : X, ‖A (RKHS.normKerFun H x)‖ ≤
      √(2 * RKHS.berezinNumber (B.adjoint ∘L A) + r ^ 2 - ‖Binv‖⁻¹ ^ 2) := by
    intro x
    have h1 := (berezinNorm_sub_le_iff_sq hr).mp hAB x
    have h2 := norm_sq_apply_ge_inv_norm_sq hB (RKHS.normKerFun H x)
    rw [RKHS.norm_normKerFun_of_isNonvanishing, one_pow, one_div, ← inv_pow] at h2
    have hre : RCLike.re (RKHS.berezinSymbol (B.adjoint ∘L A) x) ≤
        RKHS.berezinNumber (B.adjoint ∘L A) :=
      (RCLike.re_le_norm _).trans (RKHS.norm_berezinSymbol_le_berezinNumber _ x)
    have hsq_le : ‖A (RKHS.normKerFun H x)‖ ^ 2 ≤
        2 * RKHS.berezinNumber (B.adjoint ∘L A) + r ^ 2 - ‖Binv‖⁻¹ ^ 2 := by linarith
    rw [← Real.sqrt_sq (norm_nonneg _)]
    exact Real.sqrt_le_sqrt hsq_le
  have hnonneg : 0 ≤ 2 * RKHS.berezinNumber (B.adjoint ∘L A) + r ^ 2 - ‖Binv‖⁻¹ ^ 2 := by
    obtain ⟨x₀⟩ := ‹Nonempty X›
    have h1 := (berezinNorm_sub_le_iff_sq hr).mp hAB x₀
    have h2 := norm_sq_apply_ge_inv_norm_sq hB (RKHS.normKerFun H x₀)
    rw [RKHS.norm_normKerFun_of_isNonvanishing, one_pow, one_div, ← inv_pow] at h2
    have hre : RCLike.re (RKHS.berezinSymbol (B.adjoint ∘L A) x₀) ≤
        RKHS.berezinNumber (B.adjoint ∘L A) :=
      (RCLike.re_le_norm _).trans (RKHS.norm_berezinSymbol_le_berezinNumber _ x₀)
    linarith [sq_nonneg ‖A (RKHS.normKerFun H x₀)‖]
  have hber_le : RKHS.berezinNorm A ≤
      √(2 * RKHS.berezinNumber (B.adjoint ∘L A) + r ^ 2 - ‖Binv‖⁻¹ ^ 2) :=
    (RKHS.berezinNorm_le_iff (Real.sqrt_nonneg _)).mpr hpt
  have hsq := pow_le_pow_left₀ (RKHS.berezinNorm_nonneg A) hber_le 2
  rw [Real.sq_sqrt hnonneg] at hsq
  linarith

/-- **Proposition 2.1** (`pro(2.1)`, `equ(2.2)`): if `B` is invertible and
`RKHS.berezinNorm (A - B) ≤ r` (`0 ≤ r`), then
`RKHS.berezinNorm A ≤ ‖B⁻¹‖ * (RKHS.berezinNumber (B.adjoint ∘L A) + r ^ 2 / 2)`. -/
theorem berezinNorm_le_inv_mul_berezinNumber_add_half_sq [Nonempty X] [RKHS.IsNonvanishing H]
    {A B : H →L[𝕜] H} (hB : IsUnit B) {r : ℝ} (hr : 0 ≤ r) (hAB : RKHS.berezinNorm (A - B) ≤ r) :
    RKHS.berezinNorm A ≤
      ‖(↑(hB.unit⁻¹) : H →L[𝕜] H)‖ * (RKHS.berezinNumber (B.adjoint ∘L A) + r ^ 2 / 2) := by
  have : Nontrivial H := RKHS.nontrivial_of_isNonvanishing H
  set Binv : H →L[𝕜] H := ↑(hB.unit⁻¹)
  have hβ : 0 < ‖Binv‖ := inv_opNorm_pos hB
  have hquad := berezinNorm_sq_add_inv_norm_sq_le hB hr hAB
  have hamgm : 2 * (RKHS.berezinNorm A * ‖Binv‖⁻¹) ≤
      RKHS.berezinNorm A ^ 2 + ‖Binv‖⁻¹ ^ 2 := by
    nlinarith [sq_nonneg (RKHS.berezinNorm A - ‖Binv‖⁻¹)]
  have h2 : 2 * (RKHS.berezinNorm A * ‖Binv‖⁻¹) ≤
      2 * RKHS.berezinNumber (B.adjoint ∘L A) + r ^ 2 := hamgm.trans hquad
  have h3 := mul_le_mul_of_nonneg_left h2 hβ.le
  have h4 : ‖Binv‖ * (2 * (RKHS.berezinNorm A * ‖Binv‖⁻¹)) = 2 * RKHS.berezinNorm A := by
    calc ‖Binv‖ * (2 * (RKHS.berezinNorm A * ‖Binv‖⁻¹))
        = 2 * RKHS.berezinNorm A * (‖Binv‖ * ‖Binv‖⁻¹) := by ring
      _ = 2 * RKHS.berezinNorm A := by rw [mul_inv_cancel₀ hβ.ne', mul_one]
  linarith

omit [CompleteSpace H] in
private lemma isUnit_smul_one {μ : 𝕜} (hμ : μ ≠ 0) : IsUnit (μ • (1 : H →L[𝕜] H)) :=
  ⟨⟨μ • 1, μ⁻¹ • 1,
      by ext1 x; simp [smul_smul, inv_mul_cancel₀ hμ],
      by ext1 x; simp [smul_smul, mul_inv_cancel₀ hμ]⟩,
    rfl⟩

omit [CompleteSpace H] in
private lemma inv_smul_one_eq [Nontrivial H] {μ : 𝕜} (hμ : μ ≠ 0) :
    ‖(↑((isUnit_smul_one (H := H) hμ).unit⁻¹) : H →L[𝕜] H)‖ = ‖μ‖⁻¹ := by
  have hinv : (↑((isUnit_smul_one (H := H) hμ).unit⁻¹) : H →L[𝕜] H) = μ⁻¹ • 1 := by
    apply (isUnit_smul_one (H := H) hμ).mul_right_inj.mp
    calc (μ • (1 : H →L[𝕜] H)) * ↑((isUnit_smul_one (H := H) hμ).unit⁻¹)
        = ↑((isUnit_smul_one (H := H) hμ).unit * (isUnit_smul_one (H := H) hμ).unit⁻¹) := by
            rw [Units.val_mul, IsUnit.unit_spec]
      _ = 1 := by rw [mul_inv_cancel, Units.val_one]
      _ = (μ • (1 : H →L[𝕜] H)) * (μ⁻¹ • 1) := by
            ext1 x
            simp [smul_smul, inv_mul_cancel₀ hμ]
  rw [hinv, norm_smul, norm_one, mul_one, norm_inv]

private lemma isUnit_smul_adjoint {A : H →L[𝕜] H} (hA : IsUnit A) {μ : 𝕜} (hμ : μ ≠ 0) :
    IsUnit (μ • A.adjoint) := by
  have hA_adj : IsUnit A.adjoint := by
    rw [← star_eq_adjoint]
    exact isUnit_star.mpr hA
  obtain ⟨u, hu⟩ := hA_adj
  refine ⟨⟨μ • (↑u : H →L[𝕜] H), μ⁻¹ • (↑u⁻¹ : H →L[𝕜] H), ?_, ?_⟩,
    by change μ • (↑u : H →L[𝕜] H) = μ • A.adjoint; rw [hu]⟩
  · ext1 x
    simp [smul_smul, inv_mul_cancel₀ hμ]
  · ext1 x
    simp [smul_smul, mul_inv_cancel₀ hμ]

private lemma inv_smul_adjoint_norm {A : H →L[𝕜] H} (hA : IsUnit A) {μ : 𝕜} (hμ : μ ≠ 0) :
    ‖(↑((isUnit_smul_adjoint hA hμ).unit⁻¹) : H →L[𝕜] H)‖ =
      ‖μ‖⁻¹ * ‖(↑(hA.unit⁻¹) : H →L[𝕜] H)‖ := by
  set Ainv : H →L[𝕜] H := ↑(hA.unit⁻¹)
  have hinv : (↑((isUnit_smul_adjoint hA hμ).unit⁻¹) : H →L[𝕜] H) = μ⁻¹ • Ainv.adjoint := by
    apply (isUnit_smul_adjoint hA hμ).mul_right_inj.mp
    calc (μ • A.adjoint) * ↑((isUnit_smul_adjoint hA hμ).unit⁻¹)
        = ↑((isUnit_smul_adjoint hA hμ).unit * (isUnit_smul_adjoint hA hμ).unit⁻¹) := by
            rw [Units.val_mul, IsUnit.unit_spec]
      _ = 1 := by rw [mul_inv_cancel, Units.val_one]
      _ = (μ • A.adjoint) * (μ⁻¹ • Ainv.adjoint) := by
            ext1 x
            have hmul : A.adjoint (Ainv.adjoint x) = x := by
              rw [← comp_apply, ← adjoint_comp, show Ainv ∘L A = 1 by
                ext1 y; exact inv_mul_self_apply hA y, adjoint_one, one_apply_eq_self]
            simp [smul_smul, inv_mul_cancel₀ hμ, hmul]
  rw [hinv, norm_smul, norm_inv, ContinuousLinearMap.adjoint.norm_map]

/-- **Corollary 2.1(i)** (`cor(2.1)`): if `μ ≠ 0` and `RKHS.berezinNorm (A - μ • 1) ≤ r`, then
`0 ≤ RKHS.berezinNorm A - RKHS.berezinNumber A ≤ r ^ 2 / (2 * ‖μ‖)`. -/
theorem berezinNorm_sub_berezinNumber_le_of_sub_smul_id [Nonempty X] [RKHS.IsNonvanishing H]
    {A : H →L[𝕜] H} {μ : 𝕜} (hμ : μ ≠ 0) {r : ℝ} (hAμ : RKHS.berezinNorm (A - μ • 1) ≤ r) :
    0 ≤ RKHS.berezinNorm A - RKHS.berezinNumber A ∧
      RKHS.berezinNorm A - RKHS.berezinNumber A ≤ r ^ 2 / (2 * ‖μ‖) := by
  have : Nontrivial H := RKHS.nontrivial_of_isNonvanishing H
  have hr : 0 ≤ r := (RKHS.berezinNorm_nonneg _).trans hAμ
  refine ⟨sub_nonneg.mpr (RKHS.berezinNumber_le_berezinNorm A), ?_⟩
  have hp := berezinNorm_le_inv_mul_berezinNumber_add_half_sq (isUnit_smul_one hμ) hr hAμ
  have hadj : (μ • (1 : H →L[𝕜] H)).adjoint ∘L A = starRingEnd 𝕜 μ • A := by
    ext1 x; simp [comp_apply, map_smulₛₗ, adjoint_one]
  rw [inv_smul_one_eq hμ, hadj, RKHS.berezinNumber_smul, RCLike.norm_conj] at hp
  have hμ_pos : 0 < ‖μ‖ := norm_pos_iff.mpr hμ
  have h1 : ‖μ‖ * RKHS.berezinNorm A ≤ ‖μ‖ * RKHS.berezinNumber A + r ^ 2 / 2 := by
    have hmul := mul_le_mul_of_nonneg_left hp hμ_pos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hμ_pos.ne', one_mul] at hmul
  rw [le_div_iff₀ (by positivity)]
  linarith

/-- **Corollary 2.1(ii)** (`cor(2.1)`): if `A` is invertible, `μ ≠ 0`, and
`RKHS.berezinNorm (A - μ • A.adjoint) ≤ r`, then
`RKHS.berezinNorm A ≤ ‖A⁻¹‖ * (RKHS.berezinNumber (A ^ 2) + r ^ 2 / (2 * ‖μ‖))`. -/
theorem berezinNorm_le_inv_mul_berezinNumber_sq_add [Nonempty X] [RKHS.IsNonvanishing H]
    {A : H →L[𝕜] H} (hA : IsUnit A) {μ : 𝕜} (hμ : μ ≠ 0) {r : ℝ}
    (hAμ : RKHS.berezinNorm (A - μ • A.adjoint) ≤ r) :
    RKHS.berezinNorm A ≤
      ‖(↑(hA.unit⁻¹) : H →L[𝕜] H)‖ * (RKHS.berezinNumber (A ^ 2) + r ^ 2 / (2 * ‖μ‖)) := by
  have hr : 0 ≤ r := (RKHS.berezinNorm_nonneg _).trans hAμ
  have hp := berezinNorm_le_inv_mul_berezinNumber_add_half_sq (isUnit_smul_adjoint hA hμ) hr hAμ
  have hadj : (μ • A.adjoint).adjoint ∘L A = starRingEnd 𝕜 μ • (A ^ 2) := by
    ext1 x; simp [sq, mul_apply_eq_comp, map_smulₛₗ]
  rw [inv_smul_adjoint_norm hA hμ, hadj, RKHS.berezinNumber_smul, RCLike.norm_conj] at hp
  have hμ_pos : 0 < ‖μ‖ := norm_pos_iff.mpr hμ
  have hdiv : ‖μ‖⁻¹ * (‖μ‖ * RKHS.berezinNumber (A ^ 2) + r ^ 2 / 2) =
      RKHS.berezinNumber (A ^ 2) + r ^ 2 / (2 * ‖μ‖) := by
    field_simp [hμ_pos.ne']
  rw [mul_comm ‖μ‖⁻¹ _, mul_assoc, hdiv] at hp
  exact hp

/-- **Proposition 2.2** (`pro(2.2)`, `equ(2.10)`): if `RKHS.berezinNorm (A - B) ≤ r` (`0 ≤ r`)
and `C ≤ RCLike.re (RKHS.berezinSymbol (B.modulus ^ 2) x)` for all `x : X` with `0 < C`, then
`RKHS.berezinNorm A = √(RKHS.berezinNumber (A.modulus ^ 2))` and
`RKHS.berezinNorm A ≤ (√C)⁻¹ * (RKHS.berezinNumber (B.adjoint ∘L A) + r ^ 2 / 2)`. -/
theorem berezinNorm_le_of_berezinSymbol_modulus_sq_ge [Nonempty X]
    {A B : H →L[𝕜] H} {r C : ℝ} (hr : 0 ≤ r) (hC : 0 < C)
    (hAB : RKHS.berezinNorm (A - B) ≤ r)
    (hBC : ∀ x : X, C ≤ RCLike.re (RKHS.berezinSymbol (B.modulus ^ 2) x)) :
    RKHS.berezinNorm A = √(RKHS.berezinNumber (A.modulus ^ 2)) ∧
      RKHS.berezinNorm A ≤ (√C)⁻¹ * (RKHS.berezinNumber (B.adjoint ∘L A) + r ^ 2 / 2) := by
  refine ⟨RKHS.berezinNorm_eq_sqrt_berezinNumber_modulus_sq A, ?_⟩
  have hpt : ∀ x : X, ‖A (RKHS.normKerFun H x)‖ ≤
      √(2 * RKHS.berezinNumber (B.adjoint ∘L A) + r ^ 2 - C) := by
    intro x
    have h1 := (berezinNorm_sub_le_iff_sq hr).mp hAB x
    have h2 := hBC x
    rw [RKHS.berezinSymbol_modulus_sq, RCLike.ofReal_re] at h2
    have hre : RCLike.re (RKHS.berezinSymbol (B.adjoint ∘L A) x) ≤
        RKHS.berezinNumber (B.adjoint ∘L A) :=
      (RCLike.re_le_norm _).trans (RKHS.norm_berezinSymbol_le_berezinNumber _ x)
    rw [← Real.sqrt_sq (norm_nonneg _)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hnonneg : 0 ≤ 2 * RKHS.berezinNumber (B.adjoint ∘L A) + r ^ 2 - C := by
    obtain ⟨x₀⟩ := ‹Nonempty X›
    have h1 := (berezinNorm_sub_le_iff_sq hr).mp hAB x₀
    have h2 := hBC x₀
    rw [RKHS.berezinSymbol_modulus_sq, RCLike.ofReal_re] at h2
    have hre : RCLike.re (RKHS.berezinSymbol (B.adjoint ∘L A) x₀) ≤
        RKHS.berezinNumber (B.adjoint ∘L A) :=
      (RCLike.re_le_norm _).trans (RKHS.norm_berezinSymbol_le_berezinNumber _ x₀)
    linarith [sq_nonneg ‖A (RKHS.normKerFun H x₀)‖]
  have hber_sq : RKHS.berezinNorm A ^ 2 + C ≤ 2 * RKHS.berezinNumber (B.adjoint ∘L A) + r ^ 2 := by
    have hsq := pow_le_pow_left₀ (RKHS.berezinNorm_nonneg A)
      ((RKHS.berezinNorm_le_iff (Real.sqrt_nonneg _)).mpr hpt) 2
    rw [Real.sq_sqrt hnonneg] at hsq
    linarith
  have hsc : 0 < √C := Real.sqrt_pos.mpr hC
  have hamgm : 2 * (RKHS.berezinNorm A * √C) ≤ RKHS.berezinNorm A ^ 2 + C := by
    have hsqc : √C ^ 2 = C := Real.sq_sqrt hC.le
    nlinarith [sq_nonneg (RKHS.berezinNorm A - √C)]
  rw [inv_mul_eq_div, le_div_iff₀ hsc]
  linarith

/-- **Proposition 2.3** (`pro(2.3)`, `equ(2.13)`): if `B` is invertible and
`RKHS.berezinNorm (A - B) ≤ r` (`0 ≤ r`), then
`‖A‖_{ber} ‖B‖ ≤ ber(B^* A) + (r ^ 2 + ‖B‖ ^ 2 - ‖B⁻¹‖⁻¹ ^ 2) / 2`. -/
theorem berezinNorm_mul_opNorm_le [Nonempty X] [RKHS.IsNonvanishing H]
    {A B : H →L[𝕜] H} (hB : IsUnit B) {r : ℝ} (hr : 0 ≤ r) (hAB : RKHS.berezinNorm (A - B) ≤ r) :
    RKHS.berezinNorm A * ‖B‖ ≤
      RKHS.berezinNumber (B.adjoint ∘L A) +
        (r ^ 2 + ‖B‖ ^ 2 - ‖(↑(hB.unit⁻¹) : H →L[𝕜] H)‖⁻¹ ^ 2) / 2 := by
  have : Nontrivial H := RKHS.nontrivial_of_isNonvanishing H
  set Binv : H →L[𝕜] H := ↑(hB.unit⁻¹)
  have hb_pos : 0 < ‖B‖ := opNorm_pos hB
  have hβ_pos : 0 < ‖Binv‖ := inv_opNorm_pos hB
  have h1 : 1 ≤ ‖B‖ * ‖Binv‖ := one_le_opNorm_mul_inv_opNorm hB
  have hinv_le : ‖Binv‖⁻¹ ≤ ‖B‖ := by
    rw [inv_le_iff_one_le_mul₀' hβ_pos]
    linarith
  have hrem_nonneg : 0 ≤ 2 * RKHS.berezinNumber (B.adjoint ∘L A) +
      r ^ 2 + ‖B‖ ^ 2 - ‖Binv‖⁻¹ ^ 2 := by
    have hsq_le : ‖Binv‖⁻¹ ^ 2 ≤ ‖B‖ ^ 2 := pow_le_pow_left₀ (by positivity) hinv_le 2
    have hbn := RKHS.berezinNumber_nonneg (B.adjoint ∘L A)
    nlinarith [sq_nonneg r]
  have hpt : ∀ x : X, ‖A (RKHS.normKerFun H x)‖ ≤
      (2 * RKHS.berezinNumber (B.adjoint ∘L A) + r ^ 2 + ‖B‖ ^ 2 - ‖Binv‖⁻¹ ^ 2) / (2 * ‖B‖) := by
    intro x
    have hsub := (berezinNorm_sub_le_iff_sq hr).mp hAB x
    have hlow := norm_sq_apply_ge_inv_norm_sq hB (RKHS.normKerFun H x)
    rw [RKHS.norm_normKerFun_of_isNonvanishing, one_pow, one_div, ← inv_pow] at hlow
    have hre : RCLike.re (RKHS.berezinSymbol (B.adjoint ∘L A) x) ≤
        RKHS.berezinNumber (B.adjoint ∘L A) :=
      (RCLike.re_le_norm _).trans (RKHS.norm_berezinSymbol_le_berezinNumber _ x)
    have hamgm : 2 * ‖B‖ * ‖A (RKHS.normKerFun H x)‖ ≤
        ‖A (RKHS.normKerFun H x)‖ ^ 2 + ‖B‖ ^ 2 := by
      nlinarith [sq_nonneg (‖A (RKHS.normKerFun H x)‖ - ‖B‖)]
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hber := (RKHS.berezinNorm_le_iff (div_nonneg hrem_nonneg (by positivity))).mpr hpt
  rw [le_div_iff₀ (by positivity)] at hber
  linarith

/-- Invertible adjoint-shift specialization (`equ(2.17)`): if `A` is invertible, `μ ≠ 0`, and
`‖A - μ • A.adjoint‖ ≤ r`, then
`‖A‖_{ber} ^ 2 - ber(A ^ 2) ≤ (r ^ 2 / ‖μ‖ + ‖μ‖ * (‖A‖ ^ 2 - ‖A⁻¹‖⁻¹ ^ 2)) / 2`. -/
theorem berezinNorm_sq_sub_berezinNumber_sq_le [Nonempty X] [RKHS.IsNonvanishing H]
    {A : H →L[𝕜] H} (hA : IsUnit A) {μ : 𝕜} (hμ : μ ≠ 0) {r : ℝ}
    (hAμ : ‖A - μ • A.adjoint‖ ≤ r) :
    RKHS.berezinNorm A ^ 2 - RKHS.berezinNumber (A ^ 2) ≤
      (r ^ 2 / ‖μ‖ + ‖μ‖ * (‖A‖ ^ 2 - ‖(↑(hA.unit⁻¹) : H →L[𝕜] H)‖⁻¹ ^ 2)) / 2 := by
  have hr : 0 ≤ r := (norm_nonneg _).trans hAμ
  have hp := berezinNorm_mul_opNorm_le (isUnit_smul_adjoint hA hμ) hr
    ((RKHS.berezinNorm_le_opNorm _).trans hAμ)
  have hadj : (μ • A.adjoint).adjoint ∘L A = starRingEnd 𝕜 μ • (A ^ 2) := by
    ext1 x; simp [sq, mul_apply_eq_comp, map_smulₛₗ]
  rw [norm_smul, ContinuousLinearMap.adjoint.norm_map, inv_smul_adjoint_norm hA hμ, hadj,
    RKHS.berezinNumber_smul, RCLike.norm_conj] at hp
  have hμ_pos : 0 < ‖μ‖ := norm_pos_iff.mpr hμ
  have hmul_inv : (‖μ‖⁻¹ * ‖(↑(hA.unit⁻¹) : H →L[𝕜] H)‖)⁻¹ ^ 2 =
      ‖μ‖ ^ 2 * ‖(↑(hA.unit⁻¹) : H →L[𝕜] H)‖⁻¹ ^ 2 := by
    rw [mul_inv, inv_inv, mul_pow]
  rw [hmul_inv] at hp
  have hdiv : RKHS.berezinNorm A * ‖A‖ ≤ RKHS.berezinNumber (A ^ 2) +
      (r ^ 2 / ‖μ‖ + ‖μ‖ * (‖A‖ ^ 2 - ‖(↑(hA.unit⁻¹) : H →L[𝕜] H)‖⁻¹ ^ 2)) / 2 := by
    rw [← mul_le_mul_iff_of_pos_left hμ_pos]
    have hlhs : ‖μ‖ * (RKHS.berezinNorm A * ‖A‖) = RKHS.berezinNorm A * (‖μ‖ * ‖A‖) := by ring
    have hrhs : ‖μ‖ * (RKHS.berezinNumber (A ^ 2) +
        (r ^ 2 / ‖μ‖ + ‖μ‖ * (‖A‖ ^ 2 - ‖(↑(hA.unit⁻¹) : H →L[𝕜] H)‖⁻¹ ^ 2)) / 2) =
        ‖μ‖ * RKHS.berezinNumber (A ^ 2) +
          (r ^ 2 + (‖μ‖ * ‖A‖) ^ 2 - ‖μ‖ ^ 2 * ‖(↑(hA.unit⁻¹) : H →L[𝕜] H)‖⁻¹ ^ 2) / 2 := by
      field_simp [hμ_pos.ne']
      ring
    rw [hlhs, hrhs]
    exact hp
  have hsq : RKHS.berezinNorm A ^ 2 ≤ RKHS.berezinNorm A * ‖A‖ := by
    rw [sq]
    exact mul_le_mul_of_nonneg_left (RKHS.berezinNorm_le_opNorm A) (RKHS.berezinNorm_nonneg A)
  linarith

/-- **Proposition 2.4** (`pro(2.4)`, `equ(2.19)`): if `B` is invertible and
`RKHS.berezinNorm (A - B) ≤ r < ‖B‖` (`0 < r`), then
`‖A‖_{ber} ≤ (√(‖B‖ ^ 2 - r ^ 2))⁻¹ * (ber(B^* A) + (‖B‖ ^ 2 - ‖B⁻¹‖⁻¹ ^ 2) / 2)`. -/
theorem berezinNorm_le_inv_sqrt_sub_sq [Nonempty X] [RKHS.IsNonvanishing H]
    {A B : H →L[𝕜] H} (hB : IsUnit B) {r : ℝ} (hr : 0 < r)
    (hAB : RKHS.berezinNorm (A - B) ≤ r) (hrB : r < ‖B‖) :
    RKHS.berezinNorm A ≤
      (√(‖B‖ ^ 2 - r ^ 2))⁻¹ *
        (RKHS.berezinNumber (B.adjoint ∘L A) +
          (‖B‖ ^ 2 - ‖(↑(hB.unit⁻¹) : H →L[𝕜] H)‖⁻¹ ^ 2) / 2) := by
  have : Nontrivial H := RKHS.nontrivial_of_isNonvanishing H
  set Binv : H →L[𝕜] H := ↑(hB.unit⁻¹)
  have hβ_pos : 0 < ‖Binv‖ := inv_opNorm_pos hB
  have h1 : 1 ≤ ‖B‖ * ‖Binv‖ := one_le_opNorm_mul_inv_opNorm hB
  have hinv_le : ‖Binv‖⁻¹ ≤ ‖B‖ := by
    rw [inv_le_iff_one_le_mul₀' hβ_pos]
    linarith
  have hdiff_pos : 0 < ‖B‖ ^ 2 - r ^ 2 := by nlinarith
  set d : ℝ := √(‖B‖ ^ 2 - r ^ 2)
  have hd_pos : 0 < d := Real.sqrt_pos.mpr hdiff_pos
  have hd_sq : d ^ 2 = ‖B‖ ^ 2 - r ^ 2 := Real.sq_sqrt hdiff_pos.le
  have hnum_nonneg : 0 ≤ 2 * RKHS.berezinNumber (B.adjoint ∘L A) +
      ‖B‖ ^ 2 - ‖Binv‖⁻¹ ^ 2 := by
    have hsq_le : ‖Binv‖⁻¹ ^ 2 ≤ ‖B‖ ^ 2 := pow_le_pow_left₀ (by positivity) hinv_le 2
    have hbn := RKHS.berezinNumber_nonneg (B.adjoint ∘L A)
    linarith
  have hpt : ∀ x : X, ‖A (RKHS.normKerFun H x)‖ ≤
      (2 * RKHS.berezinNumber (B.adjoint ∘L A) + ‖B‖ ^ 2 - ‖Binv‖⁻¹ ^ 2) / (2 * d) := by
    intro x
    have hsub := (berezinNorm_sub_le_iff_sq hr.le).mp hAB x
    have hlow := norm_sq_apply_ge_inv_norm_sq hB (RKHS.normKerFun H x)
    rw [RKHS.norm_normKerFun_of_isNonvanishing, one_pow, one_div, ← inv_pow] at hlow
    have hre : RCLike.re (RKHS.berezinSymbol (B.adjoint ∘L A) x) ≤
        RKHS.berezinNumber (B.adjoint ∘L A) :=
      (RCLike.re_le_norm _).trans (RKHS.norm_berezinSymbol_le_berezinNumber _ x)
    have hamgm : 2 * d * ‖A (RKHS.normKerFun H x)‖ ≤
        ‖A (RKHS.normKerFun H x)‖ ^ 2 + d ^ 2 := by
      nlinarith [sq_nonneg (‖A (RKHS.normKerFun H x)‖ - d)]
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hber := (RKHS.berezinNorm_le_iff (div_nonneg hnum_nonneg (by positivity))).mpr hpt
  rw [inv_mul_eq_div, le_div_iff₀ hd_pos]
  rw [le_div_iff₀ (by positivity)] at hber
  linarith

/-- **Remark 2.1(a)** (`rem(2.1)`, `equ(2.20)`): if `0 < r < ‖μ‖` and `‖A - μ • 1‖ ≤ r`, then
`RKHS.berezinNorm A ≤ RKHS.berezinNumber A / √(1 - (r / ‖μ‖) ^ 2)`. -/
theorem berezinNorm_le_berezinNumber_div_sqrt_one_sub_sq [Nonempty X] [RKHS.IsNonvanishing H]
    {A : H →L[𝕜] H} {μ : 𝕜} {r : ℝ} (hr : 0 < r) (hrμ : r < ‖μ‖) (hAμ : ‖A - μ • 1‖ ≤ r) :
    RKHS.berezinNorm A ≤ RKHS.berezinNumber A / √(1 - (r / ‖μ‖) ^ 2) := by
  have : Nontrivial H := RKHS.nontrivial_of_isNonvanishing H
  have hμ : μ ≠ 0 := norm_ne_zero_iff.mp (hr.trans hrμ).ne'
  have hμ_pos : 0 < ‖μ‖ := hr.trans hrμ
  have hB_norm : ‖μ • (1 : H →L[𝕜] H)‖ = ‖μ‖ := by
    rw [norm_smul, norm_one, mul_one]
  have hp := berezinNorm_le_inv_sqrt_sub_sq (isUnit_smul_one hμ) hr
    ((RKHS.berezinNorm_le_opNorm _).trans hAμ) (hB_norm.symm ▸ hrμ)
  have hadj : (μ • (1 : H →L[𝕜] H)).adjoint ∘L A = starRingEnd 𝕜 μ • A := by
    ext1 x; simp [comp_apply, map_smulₛₗ, adjoint_one]
  rw [hB_norm, inv_smul_one_eq hμ, inv_inv, sub_self, zero_div, add_zero, hadj,
    RKHS.berezinNumber_smul, RCLike.norm_conj] at hp
  have hsqrt : √(‖μ‖ ^ 2 - r ^ 2) = ‖μ‖ * √(1 - (r / ‖μ‖) ^ 2) := by
    have hrew : ‖μ‖ ^ 2 - r ^ 2 = ‖μ‖ ^ 2 * (1 - (r / ‖μ‖) ^ 2) := by
      field_simp [hμ_pos.ne']
    rw [hrew, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hμ_pos.le]
  rw [hsqrt] at hp
  have h1sub_pos : 0 < √(1 - (r / ‖μ‖) ^ 2) := by
    refine Real.sqrt_pos.mpr ?_
    rw [sub_pos, sq_lt_one_iff₀ (div_nonneg hr.le hμ_pos.le)]
    exact (div_lt_one hμ_pos).mpr hrμ
  rw [le_div_iff₀ h1sub_pos]
  rw [inv_mul_eq_div, le_div_iff₀ (mul_pos hμ_pos h1sub_pos)] at hp
  nlinarith

/-- **Remark 2.1(b)** (`rem(2.1)`, `equ(2.21)`): if `A` is invertible, `μ ≠ 0`, `0 < r`,
`r / ‖μ‖ < ‖A‖`, and `‖A - μ • A.adjoint‖ ≤ r`, then
`‖A‖_{ber} ≤ (√(‖A‖ ^ 2 - (r / ‖μ‖) ^ 2))⁻¹ * (ber(A ^ 2) + ‖μ‖ / 2 * (‖A‖ ^ 2 - ‖A⁻¹‖⁻¹ ^ 2))`. -/
theorem berezinNorm_le_inv_sqrt_sub_div_sq [Nonempty X] [RKHS.IsNonvanishing H]
    {A : H →L[𝕜] H} (hA : IsUnit A) {μ : 𝕜} (hμ : μ ≠ 0) {r : ℝ} (hr : 0 < r)
    (hrA : r / ‖μ‖ < ‖A‖) (hAμ : ‖A - μ • A.adjoint‖ ≤ r) :
    RKHS.berezinNorm A ≤
      (√(‖A‖ ^ 2 - (r / ‖μ‖) ^ 2))⁻¹ *
        (RKHS.berezinNumber (A ^ 2) +
          ‖μ‖ / 2 * (‖A‖ ^ 2 - ‖(↑(hA.unit⁻¹) : H →L[𝕜] H)‖⁻¹ ^ 2)) := by
  have hμ_pos : 0 < ‖μ‖ := norm_pos_iff.mpr hμ
  have hB_norm : ‖μ • A.adjoint‖ = ‖μ‖ * ‖A‖ := by
    rw [norm_smul, ContinuousLinearMap.adjoint.norm_map]
  have hrB : r < ‖μ • A.adjoint‖ := by
    rw [hB_norm, ← div_lt_iff₀' hμ_pos]; exact hrA
  have hp := berezinNorm_le_inv_sqrt_sub_sq (isUnit_smul_adjoint hA hμ) hr
    ((RKHS.berezinNorm_le_opNorm _).trans hAμ) hrB
  have hadj : (μ • A.adjoint).adjoint ∘L A = starRingEnd 𝕜 μ • (A ^ 2) := by
    ext1 x; simp [sq, mul_apply_eq_comp, map_smulₛₗ]
  rw [hB_norm, inv_smul_adjoint_norm hA hμ, hadj, RKHS.berezinNumber_smul, RCLike.norm_conj] at hp
  have hmul_inv : (‖μ‖⁻¹ * ‖(↑(hA.unit⁻¹) : H →L[𝕜] H)‖)⁻¹ ^ 2 =
      ‖μ‖ ^ 2 * ‖(↑(hA.unit⁻¹) : H →L[𝕜] H)‖⁻¹ ^ 2 := by
    rw [mul_inv, inv_inv, mul_pow]
  have hsqrt : √((‖μ‖ * ‖A‖) ^ 2 - r ^ 2) = ‖μ‖ * √(‖A‖ ^ 2 - (r / ‖μ‖) ^ 2) := by
    have hrew : (‖μ‖ * ‖A‖) ^ 2 - r ^ 2 = ‖μ‖ ^ 2 * (‖A‖ ^ 2 - (r / ‖μ‖) ^ 2) := by
      field_simp [hμ_pos.ne']
    rw [hrew, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hμ_pos.le]
  rw [hmul_inv, hsqrt] at hp
  have halg : (‖μ‖ * √(‖A‖ ^ 2 - (r / ‖μ‖) ^ 2))⁻¹ *
      (‖μ‖ * RKHS.berezinNumber (A ^ 2) +
        ((‖μ‖ * ‖A‖) ^ 2 - ‖μ‖ ^ 2 * ‖(↑(hA.unit⁻¹) : H →L[𝕜] H)‖⁻¹ ^ 2) / 2) =
      (√(‖A‖ ^ 2 - (r / ‖μ‖) ^ 2))⁻¹ *
        (RKHS.berezinNumber (A ^ 2) +
          ‖μ‖ / 2 * (‖A‖ ^ 2 - ‖(↑(hA.unit⁻¹) : H →L[𝕜] H)‖⁻¹ ^ 2)) := by
    field_simp [hμ_pos.ne']
  rwa [halg] at hp

/-- **Theorem 2.1** (`thm(2.1)`, `equ(2.23)`): if `B` is invertible, `0 < r`, `‖A - B‖ ≤ r`, and
`(√(r ^ 2 + 1))⁻¹ ≤ ‖B⁻¹‖ < r⁻¹`, then
`‖A‖_{ber} ^ 2 ≤ ber(B^* A) ^ 2 + 2 * ber(B^* A) * ((‖B⁻¹‖ - √(1 - r ^ 2 * ‖B⁻¹‖ ^ 2)) / ‖B⁻¹‖)`. -/
theorem berezinNorm_sq_le_of_inv_opNorm_mem_Ico [Nonempty X] [RKHS.IsNonvanishing H]
    {A B : H →L[𝕜] H} (hB : IsUnit B) {r : ℝ} (hr : 0 < r) (hAB : ‖A - B‖ ≤ r)
    (hlow : (√(r ^ 2 + 1))⁻¹ ≤ ‖(↑(hB.unit⁻¹) : H →L[𝕜] H)‖)
    (hhigh : ‖(↑(hB.unit⁻¹) : H →L[𝕜] H)‖ < r⁻¹) :
    RKHS.berezinNorm A ^ 2 ≤
      RKHS.berezinNumber (B.adjoint ∘L A) ^ 2 +
        2 * RKHS.berezinNumber (B.adjoint ∘L A) *
          ((‖(↑(hB.unit⁻¹) : H →L[𝕜] H)‖ -
              √(1 - r ^ 2 * ‖(↑(hB.unit⁻¹) : H →L[𝕜] H)‖ ^ 2)) /
            ‖(↑(hB.unit⁻¹) : H →L[𝕜] H)‖) := by
  have : Nontrivial H := RKHS.nontrivial_of_isNonvanishing H
  set Binv : H →L[𝕜] H := ↑(hB.unit⁻¹)
  set β : ℝ := ‖Binv‖
  have hβ_pos : 0 < β := inv_opNorm_pos hB
  have hrβ : r * β < 1 := by rwa [← lt_div_iff₀' hr, one_div]
  have h1rβ_pos : 0 < 1 - r ^ 2 * β ^ 2 := by nlinarith [mul_nonneg hr.le hβ_pos.le]
  set s : ℝ := √(1 - r ^ 2 * β ^ 2)
  have hs_sq : s ^ 2 = 1 - r ^ 2 * β ^ 2 := Real.sq_sqrt h1rβ_pos.le
  have hs_le_β : s ≤ β := by
    have hlow' : 1 ≤ β * √(r ^ 2 + 1) := by
      rwa [inv_le_iff_one_le_mul₀ (Real.sqrt_pos.mpr (by positivity))] at hlow
    have hsq_low : 1 ≤ β ^ 2 * (r ^ 2 + 1) := by
      have h1 := pow_le_pow_left₀ zero_le_one hlow' 2
      rw [one_pow, mul_pow, Real.sq_sqrt (by positivity)] at h1
      exact h1
    rw [← Real.sqrt_sq hβ_pos.le]
    exact Real.sqrt_le_sqrt (by linarith)
  set v₀ : ℝ := RKHS.berezinNumber (B.adjoint ∘L A)
  have hv₀_nonneg : 0 ≤ v₀ := RKHS.berezinNumber_nonneg _
  have hcoeff_nonneg : 0 ≤ (β - s) / β := div_nonneg (sub_nonneg.mpr hs_le_β) hβ_pos.le
  have hrhs_nonneg : 0 ≤ v₀ ^ 2 + 2 * v₀ * ((β - s) / β) := by positivity
  have hpt : ∀ x : X, ‖A (RKHS.normKerFun H x)‖ ≤ √(v₀ ^ 2 + 2 * v₀ * ((β - s) / β)) := by
    intro x
    have hsub := (berezinNorm_sub_le_iff_sq hr.le).mp ((RKHS.berezinNorm_le_opNorm _).trans hAB) x
    have hlow_x := norm_sq_apply_ge_inv_norm_sq hB (RKHS.normKerFun H x)
    rw [RKHS.norm_normKerFun_of_isNonvanishing, one_pow, one_div, ← inv_pow] at hlow_x
    set v : ℝ := ‖RKHS.berezinSymbol (B.adjoint ∘L A) x‖
    have hre : RCLike.re (RKHS.berezinSymbol (B.adjoint ∘L A) x) ≤ v := RCLike.re_le_norm _
    have hv_le : v ≤ v₀ := RKHS.norm_berezinSymbol_le_berezinNumber _ x
    have hv_nonneg : 0 ≤ v := norm_nonneg _
    have hquad_v : ‖A (RKHS.normKerFun H x)‖ ^ 2 + (s / β) ^ 2 ≤ 2 * v := by
      have hrew : (s / β) ^ 2 = β⁻¹ ^ 2 - r ^ 2 := by
        rw [div_pow, hs_sq]; field_simp [hβ_pos.ne']
      linarith
    have hamgm : 2 * v * (s / β) ≤ v ^ 2 + (s / β) ^ 2 := by
      nlinarith [sq_nonneg (v - s / β)]
    have hstep_v : ‖A (RKHS.normKerFun H x)‖ ^ 2 ≤ v ^ 2 + 2 * v * ((β - s) / β) := by
      have hsplit : 2 * v * ((β - s) / β) = 2 * v - 2 * v * (s / β) := by
        field_simp [hβ_pos.ne']
      linarith
    have hmono : v ^ 2 + 2 * v * ((β - s) / β) ≤ v₀ ^ 2 + 2 * v₀ * ((β - s) / β) := by
      have hsq_mono : v ^ 2 ≤ v₀ ^ 2 := pow_le_pow_left₀ hv_nonneg hv_le 2
      nlinarith
    rw [← Real.sqrt_sq (norm_nonneg _)]
    exact Real.sqrt_le_sqrt (hstep_v.trans hmono)
  have hber := (RKHS.berezinNorm_le_iff (Real.sqrt_nonneg _)).mpr hpt
  have hsq := pow_le_pow_left₀ (RKHS.berezinNorm_nonneg A) hber 2
  rwa [Real.sq_sqrt hrhs_nonneg] at hsq

/-- **Repaired Eq. (2.29)** (`equ(2.29)`): if `0 < r ≤ ‖μ‖ ≤ √(r ^ 2 + 1)` and `‖A - μ • 1‖ ≤ r`,
then `‖A‖_{ber} ^ 2 ≤ ‖μ‖ ^ 2 * ber(A) ^ 2 + 2 * ‖μ‖ * (1 - √(‖μ‖ ^ 2 - r ^ 2)) * ber(A)`
(correcting `ber(A^2)` in the source to `ber^2(A)`). -/
theorem berezinNorm_sq_le_sq_mul_berezinNumber_sq [Nonempty X] [RKHS.IsNonvanishing H]
    {A : H →L[𝕜] H} {μ : 𝕜} {r : ℝ} (hr : 0 < r) (hrμ : r ≤ ‖μ‖)
    (hμ_hi : ‖μ‖ ≤ √(r ^ 2 + 1)) (hAμ : ‖A - μ • 1‖ ≤ r) :
    RKHS.berezinNorm A ^ 2 ≤
      ‖μ‖ ^ 2 * RKHS.berezinNumber A ^ 2 +
        2 * ‖μ‖ * (1 - √(‖μ‖ ^ 2 - r ^ 2)) * RKHS.berezinNumber A := by
  have : Nontrivial H := RKHS.nontrivial_of_isNonvanishing H
  have hμ_pos : 0 < ‖μ‖ := hr.trans_le hrμ
  have hμ : μ ≠ 0 := norm_ne_zero_iff.mp hμ_pos.ne'
  by_cases hlt : r < ‖μ‖
  · have hlow : (√(r ^ 2 + 1))⁻¹ ≤ ‖(↑((isUnit_smul_one (H := H) hμ).unit⁻¹) : H →L[𝕜] H)‖ := by
      rw [inv_smul_one_eq hμ]
      exact inv_anti₀ hμ_pos hμ_hi
    have hhigh : ‖(↑((isUnit_smul_one (H := H) hμ).unit⁻¹) : H →L[𝕜] H)‖ < r⁻¹ := by
      rw [inv_smul_one_eq hμ]
      exact inv_strictAnti₀ hr hlt
    have hp := berezinNorm_sq_le_of_inv_opNorm_mem_Ico (isUnit_smul_one hμ) hr hAμ hlow hhigh
    have hadj : (μ • (1 : H →L[𝕜] H)).adjoint ∘L A = starRingEnd 𝕜 μ • A := by
      ext1 x; simp [comp_apply, map_smulₛₗ, adjoint_one]
    rw [inv_smul_one_eq hμ, hadj, RKHS.berezinNumber_smul, RCLike.norm_conj] at hp
    have hsqrt : √(1 - r ^ 2 * ‖μ‖⁻¹ ^ 2) = ‖μ‖⁻¹ * √(‖μ‖ ^ 2 - r ^ 2) := by
      have hrew : 1 - r ^ 2 * ‖μ‖⁻¹ ^ 2 = ‖μ‖⁻¹ ^ 2 * (‖μ‖ ^ 2 - r ^ 2) := by
        field_simp [hμ_pos.ne']
      rw [hrew, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr hμ_pos.le)]
    rw [hsqrt] at hp
    have halg : (‖μ‖ * RKHS.berezinNumber A) ^ 2 +
        2 * (‖μ‖ * RKHS.berezinNumber A) * ((‖μ‖⁻¹ - ‖μ‖⁻¹ * √(‖μ‖ ^ 2 - r ^ 2)) / ‖μ‖⁻¹) =
        ‖μ‖ ^ 2 * RKHS.berezinNumber A ^ 2 +
          2 * ‖μ‖ * (1 - √(‖μ‖ ^ 2 - r ^ 2)) * RKHS.berezinNumber A := by
      field_simp [hμ_pos.ne']
    rwa [halg] at hp
  · have heq : ‖μ‖ = r := le_antisymm (not_lt.mp hlt) hrμ
    have hquad := berezinNorm_sq_add_inv_norm_sq_le (isUnit_smul_one hμ) hr.le
      ((RKHS.berezinNorm_le_opNorm _).trans hAμ)
    have hadj : (μ • (1 : H →L[𝕜] H)).adjoint ∘L A = starRingEnd 𝕜 μ • A := by
      ext1 x; simp [comp_apply, map_smulₛₗ, adjoint_one]
    rw [inv_smul_one_eq hμ, inv_inv, hadj, RKHS.berezinNumber_smul, RCLike.norm_conj, heq] at hquad
    rw [heq, sub_self, Real.sqrt_zero, sub_zero, mul_one]
    have hbn := RKHS.berezinNumber_nonneg A
    nlinarith [sq_nonneg (r * RKHS.berezinNumber A), sq_nonneg r]

/-- Adjoint-shift specialization (`equ(2.30)`): if `A` is invertible, `0 < r`,
`‖A - A.adjoint‖ ≤ r`, and `(√(r ^ 2 + 1))⁻¹ ≤ ‖A⁻¹‖ ≤ r⁻¹`, then
`‖A‖_{ber} ^ 2 ≤ ber(A ^ 2) ^ 2 + 2 * ber(A ^ 2) * ((‖A⁻¹‖ - √(1 - r ^ 2 * ‖A⁻¹‖ ^ 2)) / ‖A⁻¹‖)`. -/
theorem berezinNorm_sq_le_berezinNumber_sq_of_sub_adjoint [Nonempty X] [RKHS.IsNonvanishing H]
    {A : H →L[𝕜] H} (hA : IsUnit A) {r : ℝ} (hr : 0 < r) (hAA : ‖A - A.adjoint‖ ≤ r)
    (hlow : (√(r ^ 2 + 1))⁻¹ ≤ ‖(↑(hA.unit⁻¹) : H →L[𝕜] H)‖)
    (hhigh : ‖(↑(hA.unit⁻¹) : H →L[𝕜] H)‖ ≤ r⁻¹) :
    RKHS.berezinNorm A ^ 2 ≤
      RKHS.berezinNumber (A ^ 2) ^ 2 +
        2 * RKHS.berezinNumber (A ^ 2) *
          ((‖(↑(hA.unit⁻¹) : H →L[𝕜] H)‖ -
              √(1 - r ^ 2 * ‖(↑(hA.unit⁻¹) : H →L[𝕜] H)‖ ^ 2)) /
            ‖(↑(hA.unit⁻¹) : H →L[𝕜] H)‖) := by
  have : Nontrivial H := RKHS.nontrivial_of_isNonvanishing H
  have hA_adj : IsUnit A.adjoint := by
    rw [← star_eq_adjoint]; exact isUnit_star.mpr hA
  have hinv_adj : ‖(↑(hA_adj.unit⁻¹) : H →L[𝕜] H)‖ = ‖(↑(hA.unit⁻¹) : H →L[𝕜] H)‖ := by
    simpa [one_mul, inv_one] using inv_smul_adjoint_norm hA (one_ne_zero (α := 𝕜))
  have hadj : A.adjoint.adjoint ∘L A = A ^ 2 := by
    ext1 x; simp [sq, mul_apply_eq_comp]
  by_cases hlt : ‖(↑(hA.unit⁻¹) : H →L[𝕜] H)‖ < r⁻¹
  · have hp := berezinNorm_sq_le_of_inv_opNorm_mem_Ico hA_adj hr hAA
      (hinv_adj.symm ▸ hlow) (hinv_adj.symm ▸ hlt)
    rwa [hinv_adj, hadj] at hp
  · have heq : ‖(↑(hA.unit⁻¹) : H →L[𝕜] H)‖ = r⁻¹ := le_antisymm hhigh (not_lt.mp hlt)
    have hquad := berezinNorm_sq_add_inv_norm_sq_le hA_adj hr.le
      ((RKHS.berezinNorm_le_opNorm _).trans hAA)
    rw [hinv_adj, hadj, heq, inv_inv] at hquad
    rw [heq]
    have hr_sq : 1 - r ^ 2 * (r⁻¹) ^ 2 = 0 := by field_simp [hr.ne']; ring
    rw [hr_sq, Real.sqrt_zero, sub_zero, div_self (inv_ne_zero hr.ne'), mul_one]
    have hbn := RKHS.berezinNumber_nonneg (A ^ 2)
    nlinarith [sq_nonneg (RKHS.berezinNumber (A ^ 2))]

/-- **Theorem 2.2** (`thm(2.2)`, `equ(2.31)`): if `B` is invertible, `0 < r`, `‖A - B‖ ≤ r`, and
`‖B⁻¹‖ < r⁻¹`, then `0 ≤ ‖A‖_{ber} ^ 2 * ‖B‖ ^ 2 - ber(B^* A) ^ 2` and
`‖A‖_{ber} ^ 2 * ‖B‖ ^ 2 - ber(B^* A) ^ 2 ≤ 2 * ber(B^* A) * (‖B‖ / ‖B⁻¹‖) *
  (‖B‖ * ‖B⁻¹‖ - √(1 - r ^ 2 * ‖B⁻¹‖ ^ 2))`. -/
theorem berezinNorm_sq_mul_opNorm_sq_sub_berezinNumber_sq [Nonempty X] [RKHS.IsNonvanishing H]
    {A B : H →L[𝕜] H} (hB : IsUnit B) {r : ℝ} (hr : 0 < r) (hAB : ‖A - B‖ ≤ r)
    (hhigh : ‖(↑(hB.unit⁻¹) : H →L[𝕜] H)‖ < r⁻¹) :
    0 ≤ RKHS.berezinNorm A ^ 2 * ‖B‖ ^ 2 - RKHS.berezinNumber (B.adjoint ∘L A) ^ 2 ∧
      RKHS.berezinNorm A ^ 2 * ‖B‖ ^ 2 - RKHS.berezinNumber (B.adjoint ∘L A) ^ 2 ≤
        2 * RKHS.berezinNumber (B.adjoint ∘L A) *
          (‖B‖ / ‖(↑(hB.unit⁻¹) : H →L[𝕜] H)‖) *
          (‖B‖ * ‖(↑(hB.unit⁻¹) : H →L[𝕜] H)‖ -
            √(1 - r ^ 2 * ‖(↑(hB.unit⁻¹) : H →L[𝕜] H)‖ ^ 2)) := by
  have : Nontrivial H := RKHS.nontrivial_of_isNonvanishing H
  set Binv : H →L[𝕜] H := ↑(hB.unit⁻¹)
  set β : ℝ := ‖Binv‖
  set b : ℝ := ‖B‖
  have hβ_pos : 0 < β := inv_opNorm_pos hB
  have hb_pos : 0 < b := opNorm_pos hB
  have hrβ : r * β < 1 := by rwa [← lt_div_iff₀' hr, one_div]
  have h1rβ_pos : 0 < 1 - r ^ 2 * β ^ 2 := by nlinarith [mul_nonneg hr.le hβ_pos.le]
  set s : ℝ := √(1 - r ^ 2 * β ^ 2)
  have hs_sq : s ^ 2 = 1 - r ^ 2 * β ^ 2 := Real.sq_sqrt h1rβ_pos.le
  have hs_le_one : s ≤ 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have h1_le_bβ : 1 ≤ b * β := one_le_opNorm_mul_inv_opNorm hB
  have hs_le_bβ : s ≤ b * β := hs_le_one.trans h1_le_bβ
  set v₀ : ℝ := RKHS.berezinNumber (B.adjoint ∘L A)
  have hv₀_nonneg : 0 ≤ v₀ := RKHS.berezinNumber_nonneg _
  have hv₀_le : v₀ ≤ RKHS.berezinNorm A * b := by
    rw [RKHS.berezinNumber_le_iff (mul_nonneg (RKHS.berezinNorm_nonneg A) hb_pos.le)]
    intro x
    rw [RKHS.berezinSymbol_def, comp_apply, adjoint_inner_right]
    calc ‖⟪B (RKHS.normKerFun H x), A (RKHS.normKerFun H x)⟫_𝕜‖
        ≤ ‖B (RKHS.normKerFun H x)‖ * ‖A (RKHS.normKerFun H x)‖ := norm_inner_le_norm _ _
      _ ≤ (b * ‖RKHS.normKerFun H x‖) * RKHS.berezinNorm A :=
          mul_le_mul (B.le_opNorm _) (RKHS.norm_apply_normKerFun_le_berezinNorm A x)
            (norm_nonneg _) (mul_nonneg hb_pos.le (norm_nonneg _))
      _ = RKHS.berezinNorm A * b := by
          rw [RKHS.norm_normKerFun_of_isNonvanishing, mul_one, mul_comm]
  refine ⟨?_, ?_⟩
  · have hsq : v₀ ^ 2 ≤ (RKHS.berezinNorm A * b) ^ 2 := pow_le_pow_left₀ hv₀_nonneg hv₀_le 2
    nlinarith
  · have hrhs_nonneg : 0 ≤ v₀ ^ 2 + 2 * v₀ * (b / β) * (b * β - s) := by
      have hpos1 : 0 ≤ b / β := div_nonneg hb_pos.le hβ_pos.le
      have hpos2 : 0 ≤ b * β - s := sub_nonneg.mpr hs_le_bβ
      positivity
    have hpt : ∀ x : X, ‖A (RKHS.normKerFun H x)‖ ≤
        √(v₀ ^ 2 + 2 * v₀ * (b / β) * (b * β - s)) / b := by
      intro x
      have hsub := (berezinNorm_sub_le_iff_sq hr.le).mp ((RKHS.berezinNorm_le_opNorm _).trans hAB) x
      have hlow_x := norm_sq_apply_ge_inv_norm_sq hB (RKHS.normKerFun H x)
      rw [RKHS.norm_normKerFun_of_isNonvanishing, one_pow, one_div, ← inv_pow] at hlow_x
      set v : ℝ := ‖RKHS.berezinSymbol (B.adjoint ∘L A) x‖
      have hre : RCLike.re (RKHS.berezinSymbol (B.adjoint ∘L A) x) ≤ v := RCLike.re_le_norm _
      have hv_le : v ≤ v₀ := RKHS.norm_berezinSymbol_le_berezinNumber _ x
      have hv_nonneg : 0 ≤ v := norm_nonneg _
      have hquad_v : ‖A (RKHS.normKerFun H x)‖ ^ 2 + (s / β) ^ 2 ≤ 2 * v := by
        have hrew : (s / β) ^ 2 = β⁻¹ ^ 2 - r ^ 2 := by
          rw [div_pow, hs_sq]; field_simp [hβ_pos.ne']
        linarith
      have hamgm : 2 * (v / b) * (s / β) ≤ (v / b) ^ 2 + (s / β) ^ 2 := by
        nlinarith [sq_nonneg (v / b - s / β)]
      have hstep_v : ‖A (RKHS.normKerFun H x)‖ ^ 2 * b ^ 2 ≤
          v ^ 2 + 2 * v * (b / β) * (b * β - s) := by
        have h1 : ‖A (RKHS.normKerFun H x)‖ ^ 2 + 2 * (v / b) * (s / β) - (v / b) ^ 2 ≤ 2 * v := by
          linarith [hamgm]
        have h2 : (‖A (RKHS.normKerFun H x)‖ ^ 2 + 2 * (v / b) * (s / β) - (v / b) ^ 2) * b ^ 2 ≤
            (2 * v) * b ^ 2 :=
          mul_le_mul_of_nonneg_right h1 (sq_nonneg b)
        have hlhs_eq :
            (‖A (RKHS.normKerFun H x)‖ ^ 2 + 2 * (v / b) * (s / β) - (v / b) ^ 2) * b ^ 2 =
            ‖A (RKHS.normKerFun H x)‖ ^ 2 * b ^ 2 + 2 * v * (b / β) * s - v ^ 2 := by
          field_simp [hb_pos.ne', hβ_pos.ne']
        have hrhs_eq : (2 * v) * b ^ 2 = 2 * v * (b / β) * (b * β) := by
          field_simp [hβ_pos.ne']
        rw [hlhs_eq, hrhs_eq] at h2
        have hsplit : v ^ 2 + 2 * v * (b / β) * (b * β - s) =
            2 * v * (b / β) * (b * β) + v ^ 2 - 2 * v * (b / β) * s := by ring
        linarith
      have hmono : v ^ 2 + 2 * v * (b / β) * (b * β - s) ≤
          v₀ ^ 2 + 2 * v₀ * (b / β) * (b * β - s) := by
        have hsq_mono : v ^ 2 ≤ v₀ ^ 2 := pow_le_pow_left₀ hv_nonneg hv_le 2
        have hpos1 : 0 ≤ b / β := div_nonneg hb_pos.le hβ_pos.le
        have hpos2 : 0 ≤ b * β - s := sub_nonneg.mpr hs_le_bβ
        nlinarith [mul_nonneg hpos1 hpos2]
      rw [le_div_iff₀ hb_pos, ← Real.sqrt_sq (mul_nonneg (norm_nonneg _) hb_pos.le)]
      refine Real.sqrt_le_sqrt ?_
      have hmul_sq : (‖A (RKHS.normKerFun H x)‖ * b) ^ 2 =
          ‖A (RKHS.normKerFun H x)‖ ^ 2 * b ^ 2 := by ring
      rw [hmul_sq]
      exact hstep_v.trans hmono
    have hber := (RKHS.berezinNorm_le_iff (div_nonneg (Real.sqrt_nonneg _) hb_pos.le)).mpr hpt
    rw [le_div_iff₀ hb_pos] at hber
    have hsq := pow_le_pow_left₀ (mul_nonneg (RKHS.berezinNorm_nonneg A) hb_pos.le) hber 2
    rw [mul_pow, Real.sq_sqrt hrhs_nonneg] at hsq
    linarith

/-- **Repaired Eq. (2.35)** (`equ(2.35)`): if `0 < r ≤ ‖μ‖` and `‖A - μ • 1‖ ≤ r`, then
`0 ≤ ‖A‖_{ber} ^ 2 - ber(A) ^ 2 ≤ 2 * ‖μ‖ * ber(A) * (1 - √(1 - (r / ‖μ‖) ^ 2))`
(correcting `ber(A^2)` in the source to `ber^2(A)`). -/
theorem berezinNorm_sq_sub_berezinNumber_sq_of_sub_smul_id [Nonempty X] [RKHS.IsNonvanishing H]
    {A : H →L[𝕜] H} {μ : 𝕜} {r : ℝ} (hr : 0 < r) (hrμ : r ≤ ‖μ‖) (hAμ : ‖A - μ • 1‖ ≤ r) :
    0 ≤ RKHS.berezinNorm A ^ 2 - RKHS.berezinNumber A ^ 2 ∧
      RKHS.berezinNorm A ^ 2 - RKHS.berezinNumber A ^ 2 ≤
        2 * ‖μ‖ * RKHS.berezinNumber A * (1 - √(1 - (r / ‖μ‖) ^ 2)) := by
  have : Nontrivial H := RKHS.nontrivial_of_isNonvanishing H
  have hμ_pos : 0 < ‖μ‖ := hr.trans_le hrμ
  have hμ : μ ≠ 0 := norm_ne_zero_iff.mp hμ_pos.ne'
  refine ⟨?_, ?_⟩
  · have hle := RKHS.berezinNumber_le_berezinNorm A
    have hsq := pow_le_pow_left₀ (RKHS.berezinNumber_nonneg A) hle 2
    linarith
  · by_cases hlt : r < ‖μ‖
    · have hhigh : ‖(↑((isUnit_smul_one (H := H) hμ).unit⁻¹) : H →L[𝕜] H)‖ < r⁻¹ := by
        rw [inv_smul_one_eq hμ]
        exact inv_strictAnti₀ hr hlt
      have hp := (berezinNorm_sq_mul_opNorm_sq_sub_berezinNumber_sq
        (isUnit_smul_one hμ) hr hAμ hhigh).2
      have hB_norm : ‖μ • (1 : H →L[𝕜] H)‖ = ‖μ‖ := by
        rw [norm_smul, norm_one, mul_one]
      have hadj : (μ • (1 : H →L[𝕜] H)).adjoint ∘L A = starRingEnd 𝕜 μ • A := by
        ext1 x; simp [comp_apply, map_smulₛₗ, adjoint_one]
      rw [hB_norm, inv_smul_one_eq hμ, hadj, RKHS.berezinNumber_smul, RCLike.norm_conj] at hp
      have hμ_sq_pos : 0 < ‖μ‖ ^ 2 := sq_pos_of_pos hμ_pos
      rw [← mul_le_mul_iff_of_pos_left hμ_sq_pos]
      have hlhs : ‖μ‖ ^ 2 * (RKHS.berezinNorm A ^ 2 - RKHS.berezinNumber A ^ 2) =
          RKHS.berezinNorm A ^ 2 * ‖μ‖ ^ 2 - (‖μ‖ * RKHS.berezinNumber A) ^ 2 := by ring
      have hrhs : ‖μ‖ ^ 2 * (2 * ‖μ‖ * RKHS.berezinNumber A * (1 - √(1 - (r / ‖μ‖) ^ 2))) =
          2 * (‖μ‖ * RKHS.berezinNumber A) * (‖μ‖ / ‖μ‖⁻¹) *
            (‖μ‖ * ‖μ‖⁻¹ - √(1 - r ^ 2 * ‖μ‖⁻¹ ^ 2)) := by
        have hdiv : r ^ 2 * ‖μ‖⁻¹ ^ 2 = (r / ‖μ‖) ^ 2 := by field_simp [hμ_pos.ne']
        rw [hdiv]
        field_simp [hμ_pos.ne']
      rw [hlhs, hrhs]
      exact hp
    · have heq : ‖μ‖ = r := le_antisymm (not_lt.mp hlt) hrμ
      have hquad := berezinNorm_sq_add_inv_norm_sq_le (isUnit_smul_one hμ) hr.le
        ((RKHS.berezinNorm_le_opNorm _).trans hAμ)
      have hadj : (μ • (1 : H →L[𝕜] H)).adjoint ∘L A = starRingEnd 𝕜 μ • A := by
        ext1 x; simp [comp_apply, map_smulₛₗ, adjoint_one]
      rw [inv_smul_one_eq hμ, inv_inv, hadj, RKHS.berezinNumber_smul, RCLike.norm_conj, heq]
        at hquad
      rw [heq, div_self hr.ne', one_pow, sub_self, Real.sqrt_zero, sub_zero, mul_one]
      have hbn := RKHS.berezinNumber_nonneg A
      nlinarith [sq_nonneg (r * RKHS.berezinNumber A), sq_nonneg r]

/-- **Repaired Eq. (2.36)** (`equ(2.36)`): if `A` is invertible, `μ ≠ 0`, `0 < r`,
`‖A - μ • A.adjoint‖ ≤ r`, and `‖A⁻¹‖ ≤ ‖μ‖ / r`, then
`0 ≤ ‖A‖_{ber} ^ 2 * ‖A‖ ^ 2 - ber(A ^ 2) ^ 2 ≤ 2 * ‖μ‖ * ber(A ^ 2) * (‖A‖ / ‖A⁻¹‖) *
  (‖A‖ * ‖A⁻¹‖ - √(1 - r ^ 2 / ‖μ‖ ^ 2 * ‖A⁻¹‖ ^ 2))`
(correcting `‖A\|_{ber}^4` in the source to `‖A\|_{ber}^2 ‖A‖^2`). -/
theorem berezinNorm_sq_mul_opNorm_sq_sub_berezinNumber_sq_of_sub_adjoint [Nonempty X]
    [RKHS.IsNonvanishing H] {A : H →L[𝕜] H} (hA : IsUnit A) {μ : 𝕜} (hμ : μ ≠ 0) {r : ℝ}
    (hr : 0 < r) (hAμ : ‖A - μ • A.adjoint‖ ≤ r)
    (hhigh : ‖(↑(hA.unit⁻¹) : H →L[𝕜] H)‖ ≤ ‖μ‖ / r) :
    0 ≤ RKHS.berezinNorm A ^ 2 * ‖A‖ ^ 2 - RKHS.berezinNumber (A ^ 2) ^ 2 ∧
      RKHS.berezinNorm A ^ 2 * ‖A‖ ^ 2 - RKHS.berezinNumber (A ^ 2) ^ 2 ≤
        2 * ‖μ‖ * RKHS.berezinNumber (A ^ 2) *
          (‖A‖ / ‖(↑(hA.unit⁻¹) : H →L[𝕜] H)‖) *
          (‖A‖ * ‖(↑(hA.unit⁻¹) : H →L[𝕜] H)‖ -
            √(1 - r ^ 2 / ‖μ‖ ^ 2 * ‖(↑(hA.unit⁻¹) : H →L[𝕜] H)‖ ^ 2)) := by
  have : Nontrivial H := RKHS.nontrivial_of_isNonvanishing H
  have hμ_pos : 0 < ‖μ‖ := norm_pos_iff.mpr hμ
  set Ainv : H →L[𝕜] H := ↑(hA.unit⁻¹)
  have hβ_pos : 0 < ‖Ainv‖ := inv_opNorm_pos hA
  have ha_pos : 0 < ‖A‖ := opNorm_pos hA
  refine ⟨?_, ?_⟩
  · have hber_sq_le : RKHS.berezinNumber (A ^ 2) ≤ RKHS.berezinNorm A * ‖A‖ := by
      rw [RKHS.berezinNumber_le_iff (mul_nonneg (RKHS.berezinNorm_nonneg A) ha_pos.le)]
      intro x
      have hsym : ‖RKHS.berezinSymbol (A ^ 2) x‖ ≤ ‖(A ^ 2) (RKHS.normKerFun H x)‖ :=
        RKHS.norm_berezinSymbol_le_norm_apply (A ^ 2) x
      have hap : ‖(A ^ 2) (RKHS.normKerFun H x)‖ ≤ ‖A‖ * ‖A (RKHS.normKerFun H x)‖ := by
        simp only [sq, mul_apply_eq_comp]
        exact A.le_opNorm _
      have hmul : ‖A‖ * ‖A (RKHS.normKerFun H x)‖ ≤ RKHS.berezinNorm A * ‖A‖ := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right
          (RKHS.norm_apply_normKerFun_le_berezinNorm A x) ha_pos.le
      exact hsym.trans (hap.trans hmul)
    have hsq := pow_le_pow_left₀ (RKHS.berezinNumber_nonneg (A ^ 2)) hber_sq_le 2
    nlinarith
  · by_cases hlt : ‖Ainv‖ < ‖μ‖ / r
    · have hhigh' : ‖(↑((isUnit_smul_adjoint hA hμ).unit⁻¹) : H →L[𝕜] H)‖ < r⁻¹ := by
        rw [inv_smul_adjoint_norm hA hμ]
        rw [← mul_lt_mul_iff_of_pos_left hμ_pos]
        have hlhs : ‖μ‖ * (‖μ‖⁻¹ * ‖Ainv‖) = ‖Ainv‖ := by field_simp [hμ_pos.ne']
        have hrhs : ‖μ‖ * r⁻¹ = ‖μ‖ / r := by ring
        rw [hlhs, hrhs]; exact hlt
      have hp := (berezinNorm_sq_mul_opNorm_sq_sub_berezinNumber_sq
        (isUnit_smul_adjoint hA hμ) hr hAμ hhigh').2
      have hB_norm : ‖μ • A.adjoint‖ = ‖μ‖ * ‖A‖ := by
        rw [norm_smul, ContinuousLinearMap.adjoint.norm_map]
      have hadj : (μ • A.adjoint).adjoint ∘L A = starRingEnd 𝕜 μ • (A ^ 2) := by
        ext1 x; simp [sq, mul_apply_eq_comp, map_smulₛₗ]
      rw [hB_norm, inv_smul_adjoint_norm hA hμ, hadj, RKHS.berezinNumber_smul, RCLike.norm_conj]
        at hp
      have hμ_sq_pos : 0 < ‖μ‖ ^ 2 := sq_pos_of_pos hμ_pos
      rw [← mul_le_mul_iff_of_pos_left hμ_sq_pos]
      have hlhs : ‖μ‖ ^ 2 * (RKHS.berezinNorm A ^ 2 * ‖A‖ ^ 2 - RKHS.berezinNumber (A ^ 2) ^ 2) =
          RKHS.berezinNorm A ^ 2 * (‖μ‖ * ‖A‖) ^ 2 -
            (‖μ‖ * RKHS.berezinNumber (A ^ 2)) ^ 2 := by ring
      have hrhs : ‖μ‖ ^ 2 * (2 * ‖μ‖ * RKHS.berezinNumber (A ^ 2) * (‖A‖ / ‖Ainv‖) *
          (‖A‖ * ‖Ainv‖ - √(1 - r ^ 2 / ‖μ‖ ^ 2 * ‖Ainv‖ ^ 2))) =
          2 * (‖μ‖ * RKHS.berezinNumber (A ^ 2)) * (‖μ‖ * ‖A‖ / (‖μ‖⁻¹ * ‖Ainv‖)) *
            ((‖μ‖ * ‖A‖) * (‖μ‖⁻¹ * ‖Ainv‖) -
              √(1 - r ^ 2 * (‖μ‖⁻¹ * ‖Ainv‖) ^ 2)) := by
        have hrad : r ^ 2 * (‖μ‖⁻¹ * ‖Ainv‖) ^ 2 = r ^ 2 / ‖μ‖ ^ 2 * ‖Ainv‖ ^ 2 := by
          field_simp [hμ_pos.ne']
        rw [hrad]
        field_simp [hμ_pos.ne', hβ_pos.ne']
      rw [hlhs, hrhs]
      exact hp
    · have heq : ‖Ainv‖ = ‖μ‖ / r := le_antisymm hhigh (not_lt.mp hlt)
      have hquad := berezinNorm_sq_add_inv_norm_sq_le (isUnit_smul_adjoint hA hμ) hr.le
        ((RKHS.berezinNorm_le_opNorm _).trans hAμ)
      have hadj : (μ • A.adjoint).adjoint ∘L A = starRingEnd 𝕜 μ • (A ^ 2) := by
        ext1 x; simp [sq, mul_apply_eq_comp, map_smulₛₗ]
      rw [inv_smul_adjoint_norm hA hμ, hadj, RKHS.berezinNumber_smul, RCLike.norm_conj] at hquad
      have hinv_eq : (‖μ‖⁻¹ * ‖Ainv‖)⁻¹ ^ 2 = r ^ 2 := by
        rw [heq]; field_simp [hμ_pos.ne', hr.ne']
      rw [hinv_eq] at hquad
      have hrad : 1 - r ^ 2 / ‖μ‖ ^ 2 * ‖Ainv‖ ^ 2 = 0 := by
        rw [heq]; field_simp [hμ_pos.ne', hr.ne']; norm_num
      rw [hrad, Real.sqrt_zero, sub_zero]
      have hbn := RKHS.berezinNumber_nonneg (A ^ 2)
      have h1 : 1 ≤ ‖A‖ * ‖Ainv‖ := one_le_opNorm_mul_inv_opNorm hA
      have hA_ge : r / ‖μ‖ ≤ ‖A‖ := by
        have hmul : 1 ≤ ‖A‖ * (‖μ‖ / r) := heq ▸ h1
        rw [div_le_iff₀ hμ_pos]
        rw [← mul_le_mul_iff_of_pos_right hr] at hmul
        have hrhs_eq : ‖A‖ * (‖μ‖ / r) * r = ‖A‖ * ‖μ‖ := by field_simp [hr.ne']
        linarith
      have hstep1 : RKHS.berezinNorm A ^ 2 ≤ 2 * ‖μ‖ * RKHS.berezinNumber (A ^ 2) := by linarith
      have hstep2 : RKHS.berezinNorm A ^ 2 * ‖A‖ ^ 2 ≤
          2 * ‖μ‖ * RKHS.berezinNumber (A ^ 2) * (‖A‖ / ‖Ainv‖) * (‖A‖ * ‖Ainv‖) := by
        have hsimp : 2 * ‖μ‖ * RKHS.berezinNumber (A ^ 2) * (‖A‖ / ‖Ainv‖) * (‖A‖ * ‖Ainv‖) =
            2 * ‖μ‖ * RKHS.berezinNumber (A ^ 2) * ‖A‖ ^ 2 := by
          field_simp [hβ_pos.ne']
        rw [hsimp]
        exact mul_le_mul_of_nonneg_right hstep1 (sq_nonneg ‖A‖)
      linarith [sq_nonneg (RKHS.berezinNumber (A ^ 2))]

end GeneralRKHS

section IntendedDomainWitness

attribute [-instance] instCommCStarAlgebraComplex in
/-- Intended-domain inhabitation witness on `TauCeti.HardySpace`: there exist non-scalar
bounded operators `A, B : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace` and `r > 0` satisfying
`IsUnit B`, `‖A - B‖ ≤ r`, and `(√(r ^ 2 + 1))⁻¹ ≤ ‖B⁻¹‖ < r⁻¹` jointly. -/
theorem hardySpace_invertible_inequalities_witness :
    ∃ (A B : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) (hB : IsUnit B) (r : ℝ),
      0 < r ∧ ‖A - B‖ ≤ r ∧
        (√(r ^ 2 + 1))⁻¹ ≤ ‖(↑(hB.unit⁻¹) : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace)‖ ∧
        ‖(↑(hB.unit⁻¹) : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace)‖ < r⁻¹ ∧
        ∀ c : ℂ, B ≠ c • 1 := by
  let P0 : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace :=
    InnerProductSpace.rankOne ℂ (TauCeti.hardyBasis 0) (TauCeti.hardyBasis 0)
  let B : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace := 1 + ((1 / 2 : ℝ) : ℂ) • P0
  let Binv : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace := 1 - ((1 / 3 : ℝ) : ℂ) • P0
  have hP0_idem : P0 ∘L P0 = P0 := by
    ext1 x
    simp [P0, InnerProductSpace.rankOne_apply, TauCeti.hardyBasis.orthonormal.1 0]
  have hBBinv : B * Binv = 1 := by
    ext1 x
    have h1 := DFunLike.congr_fun hP0_idem x
    simp only [mul_apply_eq_comp, comp_apply, B, Binv, add_apply, sub_apply, smul_apply,
      one_apply_eq_self] at h1 ⊢
    rw [map_sub, map_smul, h1, smul_sub, smul_smul]
    simp only [sub_eq_add_neg, add_assoc]
    have hsc : -(((1 / 3 : ℝ) : ℂ) • P0 x) +
        (((1 / 2 : ℝ) : ℂ) • P0 x + -((((1 / 2 : ℝ) : ℂ) * ((1 / 3 : ℝ) : ℂ)) • P0 x)) =
          0 := by
      rw [← neg_smul, ← neg_smul, ← add_smul, ← add_smul]
      have hc : -((1 / 3 : ℝ) : ℂ) +
          (((1 / 2 : ℝ) : ℂ) + -(((1 / 2 : ℝ) : ℂ) * ((1 / 3 : ℝ) : ℂ))) = 0 := by
        push_cast; norm_num
      rw [hc, zero_smul]
    rw [hsc, add_zero]
  have hBinvB : Binv * B = 1 := by
    ext1 x
    have h1 := DFunLike.congr_fun hP0_idem x
    simp only [mul_apply_eq_comp, comp_apply, B, Binv, add_apply, sub_apply, smul_apply,
      one_apply_eq_self] at h1 ⊢
    rw [map_add, map_smul, h1, smul_add, smul_smul, sub_eq_add_neg, neg_add, add_assoc]
    have hsc : (((1 / 2 : ℝ) : ℂ) • P0 x) +
        (-(((1 / 3 : ℝ) : ℂ) • P0 x) + -((((1 / 3 : ℝ) : ℂ) * ((1 / 2 : ℝ) : ℂ)) • P0 x)) =
          0 := by
      rw [← neg_smul, ← neg_smul, ← add_smul, ← add_smul]
      have hc : ((1 / 2 : ℝ) : ℂ) +
          (-((1 / 3 : ℝ) : ℂ) + -(((1 / 3 : ℝ) : ℂ) * ((1 / 2 : ℝ) : ℂ))) = 0 := by
        push_cast; norm_num
      rw [hc, zero_smul]
    rw [hsc, add_zero]
  let uB : (TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace)ˣ := ⟨B, Binv, hBBinv, hBinvB⟩
  have hB : IsUnit B := ⟨uB, rfl⟩
  have hBinv_eq : (↑(hB.unit⁻¹) : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) = Binv := by
    apply hB.mul_right_inj.mp
    have hmul : B * (↑(hB.unit⁻¹) : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) = 1 := by
      calc B * (↑(hB.unit⁻¹) : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace)
          = (↑hB.unit : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace) * ↑(hB.unit⁻¹) := by
              rw [hB.unit_spec]
        _ = ↑(hB.unit * hB.unit⁻¹) := (Units.val_mul _ _).symm
        _ = 1 := by rw [mul_inv_cancel, Units.val_one]
    exact hmul.trans hBBinv.symm
  have hP0_norm : ‖P0‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [one_mul, InnerProductSpace.rankOne_apply, norm_smul,
      TauCeti.hardyBasis.orthonormal.1 0, mul_one]
    exact (norm_inner_le_norm _ _).trans_eq (by
      rw [TauCeti.hardyBasis.orthonormal.1 0, one_mul])
  have hBinv_norm_le : ‖Binv‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [one_mul]
    have hpyth : ‖x - ((1 / 3 : ℝ) : ℂ) • P0 x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      have hexp : ⟪x - ((1 / 3 : ℝ) : ℂ) • P0 x, x - ((1 / 3 : ℝ) : ℂ) • P0 x⟫_ℂ =
          ⟪x, x⟫_ℂ - RCLike.ofReal (5 / 9 : ℝ) *
            RCLike.ofReal (‖⟪TauCeti.hardyBasis 0, x⟫_ℂ‖ ^ 2) := by
        simp only [P0, InnerProductSpace.rankOne_apply, inner_sub_left, inner_sub_right,
          inner_smul_left, inner_smul_right]
        rw [inner_self_eq_norm_sq_to_K (x := TauCeti.hardyBasis 0),
          TauCeti.hardyBasis.orthonormal.1 0, Complex.conj_ofReal,
          ← inner_conj_symm x (TauCeti.hardyBasis 0)]
        have hcc : starRingEnd ℂ ⟪TauCeti.hardyBasis 0, x⟫_ℂ * ⟪TauCeti.hardyBasis 0, x⟫_ℂ =
            RCLike.ofReal (‖⟪TauCeti.hardyBasis 0, x⟫_ℂ‖) ^ 2 := by
          rw [mul_comm, RCLike.mul_conj]
        rw [RCLike.ofReal_pow]
        push_cast at hcc ⊢
        linear_combination (-5 / 9 : ℂ) * hcc
      rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow,
        ← RCLike.ofReal_pow, ← RCLike.ofReal_mul, ← RCLike.ofReal_sub] at hexp
      have hreal := RCLike.ofReal_injective hexp
      nlinarith [sq_nonneg ‖⟪TauCeti.hardyBasis 0, x⟫_ℂ‖]
    have hle := Real.sqrt_le_sqrt hpyth
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hle
  have hBinv_norm_ge : 1 ≤ ‖Binv‖ := by
    have h1 := Binv.le_opNorm (TauCeti.hardyBasis 1)
    have horth : ⟪TauCeti.hardyBasis 0, TauCeti.hardyBasis 1⟫_ℂ = 0 :=
      TauCeti.hardyBasis.orthonormal.2 (by decide)
    have happ : Binv (TauCeti.hardyBasis 1) = TauCeti.hardyBasis 1 := by
      simp [Binv, P0, InnerProductSpace.rankOne_apply, horth]
    rw [happ, TauCeti.hardyBasis.orthonormal.1 1, mul_one] at h1
    exact h1
  have hBinv_norm : ‖Binv‖ = 1 := le_antisymm hBinv_norm_le hBinv_norm_ge
  let A : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace := B + ((1 / 4 : ℝ) : ℂ) • P0
  refine ⟨A, B, hB, 1 / 2, by norm_num, ?_, ?_, ?_, ?_⟩
  · have hsub : A - B = ((1 / 4 : ℝ) : ℂ) • P0 := by simp [A]
    have h4 : ‖((1 / 4 : ℝ) : ℂ)‖ = 1 / 4 := by push_cast; norm_num
    rw [hsub, norm_smul, h4]
    nlinarith
  · rw [hBinv_eq, hBinv_norm]
    have hsq : 1 ≤ √((1 / 2 : ℝ) ^ 2 + 1) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by norm_num)
    exact inv_le_one_of_one_le₀ hsq
  · rw [hBinv_eq, hBinv_norm]
    norm_num
  · intro c hc
    have h0 := DFunLike.congr_fun hc (TauCeti.hardyBasis 0)
    have h1 := DFunLike.congr_fun hc (TauCeti.hardyBasis 1)
    have horth : ⟪TauCeti.hardyBasis 0, TauCeti.hardyBasis 1⟫_ℂ = 0 :=
      TauCeti.hardyBasis.orthonormal.2 (by decide)
    have h0' : ((3 / 2 : ℝ) : ℂ) • TauCeti.hardyBasis 0 = c • TauCeti.hardyBasis 0 := by
      have h0'' : (1 + ((1 / 2 : ℝ) : ℂ)) • TauCeti.hardyBasis 0 = c • TauCeti.hardyBasis 0 := by
        simpa [B, P0, InnerProductSpace.rankOne_apply, TauCeti.hardyBasis.orthonormal.1 0,
          add_smul] using h0
      convert h0'' using 2
      push_cast
      norm_num
    have h1' : TauCeti.hardyBasis 1 = c • TauCeti.hardyBasis 1 := by
      simpa [B, P0, InnerProductSpace.rankOne_apply, horth] using h1
    have hc0 : ((3 / 2 : ℝ) : ℂ) = c :=
      smul_left_injective ℂ (TauCeti.hardyBasis.orthonormal.ne_zero 0) h0'
    have hc1 : (1 : ℂ) = c := by
      have h1'' : (1 : ℂ) • TauCeti.hardyBasis 1 = c • TauCeti.hardyBasis 1 := by
        rwa [one_smul]
      exact smul_left_injective ℂ (TauCeti.hardyBasis.orthonormal.ne_zero 1) h1''
    rw [← hc0] at hc1
    norm_num at hc1

end IntendedDomainWitness

end Papers.arxiv_2109_09012

end

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chun-Yueh Chiang, "The convergence analysis
   of an accelerated iteration for solving algebraic Riccati equations", arXiv:2110.11706v1,
   https://arxiv.org/abs/2110.11706v1. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_11706.Defs

import PaperLib.Analysis.Matrix.Loewner.Basic
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Instances.Matrix
import TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Order
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Loewner Monotone Convergence, Riccati Monotonicity, and Order-Preserving Fixed Points

Formalizes Section 2's order-theoretic and topological preliminaries from `arXiv:2110.11706`:

1. **Loewner monotone convergence (`\label{MCT}`)**: `posSemidef_monotone_tendsto` and
   `posSemidef_antitone_tendsto` over complex Hermitian matrices via diagonal monotone bounded
   limits and real/imaginary polarization.
2. **DARE operator monotonicity (`\label{pro1}`)**: `one_add_mul_inv_mul_le` (for PSD
   `A ≥ B ≥ 0`, `C ≥ 0`, proving `(1 + A * C)⁻¹ * A ≥ (1 + B * C)⁻¹ * B` by ε-regularization
   `A + ε • 1`, `B + ε • 1`, Loewner inverse antitoneity, and limit as `ε → 0+`), yielding
   `dareOp_monoOn` on PSD matrices and `dareOp_continuousOn_posSemidef`.
3. **Brouwer and monotone fixed-point theorem (`\label{pre}`)**: `fixedPoint_interval_exists`,
   `monotone_subsol_tendsto_fixedPoint`, `monotone_supersol_tendsto_fixedPoint`, and
   `monotone_extremal_fixedPoints` covering parts (1a)–(1d) of Theorem `\ref{pre}`.

## Main declarations

* `Papers.arxiv_2110_11706.loewnerLim`
* `Papers.arxiv_2110_11706.posSemidef_monotone_tendsto`
* `Papers.arxiv_2110_11706.posSemidef_antitone_tendsto`
* `Papers.arxiv_2110_11706.hermitian_monotone_tendsto`
* `Papers.arxiv_2110_11706.hermitian_antitone_tendsto`
* `Papers.arxiv_2110_11706.one_add_mul_inv_mul_le`
* `Papers.arxiv_2110_11706.dareOp_monoOn`
* `Papers.arxiv_2110_11706.dareOp_continuousOn_posSemidef`
* `Papers.arxiv_2110_11706.fixedPoint_interval_exists`
* `Papers.arxiv_2110_11706.monotone_subsol_tendsto_fixedPoint`
* `Papers.arxiv_2110_11706.monotone_supersol_tendsto_fixedPoint`
* `Papers.arxiv_2110_11706.monotone_extremal_fixedPoints`

## Source correspondence

Corresponds to `CDARE_by_Chiang_1009_revise.tex` (`arXiv:2110.11706`,
2021-10-22):
* Section 2 (`\label{MCT}`, lines 279–284): `posSemidef_monotone_tendsto`,
  `posSemidef_antitone_tendsto`.
* Section 2 (`\label{pro1}`, lines 288–322): `one_add_mul_inv_mul_le`, `dareOp_monoOn`.
* Section 2 (`\label{pre}`, lines 329–403): `fixedPoint_interval_exists` (1a),
  `monotone_subsol_tendsto_fixedPoint` (1b), `monotone_supersol_tendsto_fixedPoint` (1c),
  `monotone_extremal_fixedPoints` (1d).

## Formalization notes

* In `Theorem \ref{pre}`, continuity of `F` on `[X₂, X₁]` is explicitly stated in part (1a) but
  is also required in parts (1b)–(1c) to pass limits inside `X_{k+1} = F(X_k)`; accordingly,
  `ContinuousOn F (Set.Icc X₂ X₁)` is included as an explicit hypothesis in (1b)–(1d).
-/

public section

open Filter Matrix
open scoped Topology MatrixOrder ComplexOrder

namespace Papers.arxiv_2110_11706

/-! ### 1. Complex Loewner Monotone Convergence (`Lemma \ref{MCT}`) -/

section MonotoneConvergence

private lemma tendsto_matrix_iff {ι m n R : Type*} [TopologicalSpace R]
    {l : Filter ι} {f : ι → Matrix m n R} {M : Matrix m n R} :
    Tendsto f l (𝓝 M) ↔ ∀ i j, Tendsto (fun k ↦ f k i j) l (𝓝 (M i j)) :=
  tendsto_pi_nhds.trans (forall_congr' fun _ ↦ tendsto_pi_nhds)

private lemma complex_posSemidef_polarization_re {n : ℕ} {S : Matrix (Fin n) (Fin n) ℂ}
    (hS : S.PosSemidef) (i j : Fin n) :
    0 ≤ (S i i).re + 2 * (S i j).re + (S j j).re := by
  classical
  have h1 := hS.re_dotProduct_nonneg (Pi.single i (1 : ℂ) + Pi.single j 1)
  have hsum : (star (Pi.single i (1 : ℂ) + Pi.single j 1) ⬝ᵥ
      (S *ᵥ (Pi.single i (1 : ℂ) + Pi.single j 1))) =
      S i i + S i j + S j i + S j j := by
    simp [dotProduct, Matrix.mulVec, Pi.single_apply, Finset.sum_add_distrib, mul_add, add_mul]
    ring
  rw [hsum] at h1
  have hji : S j i = star (S i j) := by simpa using (hS.isHermitian.apply j i).symm
  rw [hji] at h1
  change 0 ≤ (S i i + S i j + star (S i j) + S j j).re at h1
  simp only [Complex.add_re, Complex.star_def, Complex.conj_re] at h1
  linarith

private lemma complex_posSemidef_polarization_im {n : ℕ} {S : Matrix (Fin n) (Fin n) ℂ}
    (hS : S.PosSemidef) (i j : Fin n) :
    0 ≤ (S i i).re - 2 * (S i j).im + (S j j).re := by
  classical
  have h1 := hS.re_dotProduct_nonneg (Pi.single i (1 : ℂ) + Pi.single j Complex.I)
  have hsum : (star (Pi.single i (1 : ℂ) + Pi.single j Complex.I) ⬝ᵥ
      (S *ᵥ (Pi.single i (1 : ℂ) + Pi.single j Complex.I))) =
      S i i + S i j * Complex.I - Complex.I * S j i + S j j := by
    simp [dotProduct, Matrix.mulVec, Pi.single_apply, Finset.sum_add_distrib, mul_add, add_mul,
      apply_ite (starRingEnd ℂ)]
    linear_combination -S j j * Complex.I_sq
  rw [hsum] at h1
  have hji : S j i = star (S i j) := by simpa using (hS.isHermitian.apply j i).symm
  rw [hji] at h1
  change 0 ≤ (S i i + S i j * Complex.I - Complex.I * star (S i j) + S j j).re at h1
  simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.star_def, Complex.conj_re, Complex.conj_im, mul_zero, mul_one, zero_mul, one_mul,
    zero_sub, mul_neg, sub_neg_eq_add] at h1
  linarith

/-- Entrywise limit candidate for a Loewner-monotone complex matrix sequence. -/
noncomputable def loewnerLim {n : ℕ} (A : ℕ → Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  Filter.limUnder Filter.atTop A

/-- Definitional formula for `loewnerLim`. -/
theorem loewnerLim_def {n : ℕ} (A : ℕ → Matrix (Fin n) (Fin n) ℂ) :
    loewnerLim A = Filter.limUnder Filter.atTop A := by rfl

/-- If `A k → L` entrywise, then `loewnerLim A = L`. -/
theorem loewnerLim_eq_of_tendsto {n : ℕ} {A : ℕ → Matrix (Fin n) (Fin n) ℂ}
    {L : Matrix (Fin n) (Fin n) ℂ} (h : Tendsto A atTop (𝓝 L)) : loewnerLim A = L :=
  h.limUnder_eq

private lemma exists_tendsto_complex_posSemidef_monotone {n : ℕ}
    {A : ℕ → Matrix (Fin n) (Fin n) ℂ} {B : Matrix (Fin n) (Fin n) ℂ}
    (hmono : ∀ k, A k ≤ A (k + 1)) (hbdd : ∀ k, A k ≤ B) :
    ∃ L : Matrix (Fin n) (Fin n) ℂ, Tendsto A atTop (𝓝 L) := by
  have hdiag : ∀ i : Fin n, ∃ l : ℝ, Tendsto (fun k ↦ (A k i i).re) atTop (𝓝 l) := fun i ↦
    ⟨_, tendsto_atTop_ciSup
      (monotone_nat_of_le_succ fun k ↦ by
        have h := complex_posSemidef_polarization_re (Matrix.le_iff.mp (hmono k)) i i
        simp only [Matrix.sub_apply, Complex.sub_re] at h
        linarith)
      ⟨(B i i).re, by
        rintro _ ⟨k, rfl⟩
        have h := complex_posSemidef_polarization_re (Matrix.le_iff.mp (hbdd k)) i i
        simp only [Matrix.sub_apply, Complex.sub_re] at h
        linarith⟩⟩
  have hquad_re : ∀ i j : Fin n, ∃ q : ℝ,
      Tendsto (fun k ↦ (A k i i).re + 2 * (A k i j).re + (A k j j).re) atTop (𝓝 q) :=
    fun i j ↦ ⟨_, tendsto_atTop_ciSup
      (monotone_nat_of_le_succ fun k ↦ by
        have h := complex_posSemidef_polarization_re (Matrix.le_iff.mp (hmono k)) i j
        simp only [Matrix.sub_apply, Complex.sub_re] at h
        linarith)
      ⟨(B i i).re + 2 * (B i j).re + (B j j).re, by
        rintro _ ⟨k, rfl⟩
        have h := complex_posSemidef_polarization_re (Matrix.le_iff.mp (hbdd k)) i j
        simp only [Matrix.sub_apply, Complex.sub_re] at h
        linarith⟩⟩
  have hquad_im : ∀ i j : Fin n, ∃ q : ℝ,
      Tendsto (fun k ↦ (A k i i).re - 2 * (A k i j).im + (A k j j).re) atTop (𝓝 q) :=
    fun i j ↦ ⟨_, tendsto_atTop_ciSup
      (monotone_nat_of_le_succ fun k ↦ by
        have h := complex_posSemidef_polarization_im (Matrix.le_iff.mp (hmono k)) i j
        simp only [Matrix.sub_apply, Complex.sub_re, Complex.sub_im] at h
        linarith)
      ⟨(B i i).re - 2 * (B i j).im + (B j j).re, by
        rintro _ ⟨k, rfl⟩
        have h := complex_posSemidef_polarization_im (Matrix.le_iff.mp (hbdd k)) i j
        simp only [Matrix.sub_apply, Complex.sub_re, Complex.sub_im] at h
        linarith⟩⟩
  choose d hd using hdiag
  choose qr hqr using hquad_re
  choose qi hqi using hquad_im
  refine ⟨Matrix.of fun i j ↦
      (((qr i j - d i - d j) / 2 : ℝ) : ℂ) + (((d i + d j - qi i j) / 2 : ℝ) : ℂ) * Complex.I,
    tendsto_matrix_iff.mpr fun i j ↦ ?_⟩
  have hre : Tendsto (fun k ↦ (A k i j).re) atTop (𝓝 ((qr i j - d i - d j) / 2)) :=
    (((hqr i j).sub (hd i)).sub (hd j)).div_const 2 |>.congr fun k ↦ by ring
  have him : Tendsto (fun k ↦ (A k i j).im) atTop (𝓝 ((d i + d j - qi i j) / 2)) :=
    (((hd i).add (hd j)).sub (hqi i j)).div_const 2 |>.congr fun k ↦ by ring
  have hcomp := (Complex.continuous_ofReal.tendsto _ |>.comp hre).add
    ((Complex.continuous_ofReal.tendsto _ |>.comp him).mul_const Complex.I)
  exact hcomp.congr fun k ↦ Complex.re_add_im (A k i j)

/-- **Monotone convergence for Hermitian sequences** (without needing `0 ≤ A 0`, used in
`Theorem \ref{pre}`): if `A k ≤ A (k + 1)` and `A k ≤ B`, then `A k → loewnerLim A` with
`A k ≤ loewnerLim A ≤ B`. -/
theorem hermitian_monotone_tendsto {n : ℕ} {A : ℕ → Matrix (Fin n) (Fin n) ℂ}
    {B : Matrix (Fin n) (Fin n) ℂ} (hmono : ∀ k, A k ≤ A (k + 1)) (hbdd : ∀ k, A k ≤ B) :
    Tendsto A atTop (𝓝 (loewnerLim A)) ∧
      (∀ k, A k ≤ loewnerLim A) ∧
      loewnerLim A ≤ B := by
  obtain ⟨L, hL⟩ := exists_tendsto_complex_posSemidef_monotone hmono hbdd
  have hlim : Tendsto A atTop (𝓝 (loewnerLim A)) := by rwa [loewnerLim_eq_of_tendsto hL]
  have hmono_fun : Monotone A := monotone_nat_of_le_succ hmono
  have hAk_le : ∀ k, A k ≤ loewnerLim A := fun k ↦
    isClosed_Ici.mem_of_tendsto hlim
      (eventually_ge_atTop k |>.mono fun m hm ↦ hmono_fun hm)
  have hle_B : loewnerLim A ≤ B :=
    isClosed_Iic.mem_of_tendsto hlim (Eventually.of_forall hbdd)
  exact ⟨hlim, hAk_le, hle_B⟩

/-- **Antitone convergence for Hermitian sequences** (`Theorem \ref{pre}` (1c)): if
`A (k + 1) ≤ A k` and `B ≤ A k` for all `k`, then `A k → loewnerLim A` with
`B ≤ loewnerLim A ≤ A k`. -/
theorem hermitian_antitone_tendsto {n : ℕ} {A : ℕ → Matrix (Fin n) (Fin n) ℂ}
    {B : Matrix (Fin n) (Fin n) ℂ} (hanti : ∀ k, A (k + 1) ≤ A k) (hbdd : ∀ k, B ≤ A k) :
    Tendsto A atTop (𝓝 (loewnerLim A)) ∧
      (∀ k, loewnerLim A ≤ A k) ∧
      B ≤ loewnerLim A := by
  have hneg := hermitian_monotone_tendsto (A := fun k ↦ -A k) (B := -B)
    (fun k ↦ neg_le_neg (hanti k)) (fun k ↦ neg_le_neg (hbdd k))
  have hlim_neg : Tendsto A atTop (𝓝 (-loewnerLim (fun k ↦ -A k))) := by
    simpa using hneg.1.neg
  have heq : loewnerLim A = -loewnerLim (fun k ↦ -A k) := loewnerLim_eq_of_tendsto hlim_neg
  rw [heq]
  exact ⟨hlim_neg, fun k ↦ neg_le.mp (hneg.2.1 k), le_neg.mp hneg.2.2⟩

/-- **Monotone convergence theorem for complex PSD matrices (`Lemma \ref{MCT}`)**:
if `{A k}` is Loewner-nondecreasing (`0 ≤ A 0` and `A k ≤ A (k + 1)`) and bounded above by `B`,
then `A k → loewnerLim A`, `(loewnerLim A).PosSemidef`, and `A k ≤ loewnerLim A ≤ B`. -/
theorem posSemidef_monotone_tendsto {n : ℕ} {A : ℕ → Matrix (Fin n) (Fin n) ℂ}
    {B : Matrix (Fin n) (Fin n) ℂ} (h0 : (A 0).PosSemidef)
    (hmono : ∀ k, A k ≤ A (k + 1)) (hbdd : ∀ k, A k ≤ B) :
    Tendsto A atTop (𝓝 (loewnerLim A)) ∧
      (loewnerLim A).PosSemidef ∧
      (∀ k, A k ≤ loewnerLim A) ∧
      loewnerLim A ≤ B := by
  obtain ⟨hlim, hAk, hB⟩ := hermitian_monotone_tendsto hmono hbdd
  have hpsd : (loewnerLim A).PosSemidef := by
    rw [← Matrix.nonneg_iff_posSemidef] at h0 ⊢
    exact h0.trans (hAk 0)
  exact ⟨hlim, hpsd, hAk, hB⟩

/-- **Antitone convergence theorem for complex PSD matrices**: if `0 ≤ A k` and `A (k + 1) ≤ A k`
for all `k`, then `A k → loewnerLim A`, `(loewnerLim A).PosSemidef`, and
`0 ≤ loewnerLim A ≤ A k`. -/
theorem posSemidef_antitone_tendsto {n : ℕ} {A : ℕ → Matrix (Fin n) (Fin n) ℂ}
    (hpsd : ∀ k, (A k).PosSemidef) (hanti : ∀ k, A (k + 1) ≤ A k) :
    Tendsto A atTop (𝓝 (loewnerLim A)) ∧
      (loewnerLim A).PosSemidef ∧
      (∀ k, loewnerLim A ≤ A k) := by
  obtain ⟨hlim, hle, h0⟩ := hermitian_antitone_tendsto hanti fun k ↦
    Matrix.nonneg_iff_posSemidef.mpr (hpsd k)
  exact ⟨hlim, Matrix.nonneg_iff_posSemidef.mp h0, hle⟩

end MonotoneConvergence

/-! ### 2. DARE Operator Monotonicity and Continuity (`Proposition \ref{pro1}`) -/

section DareMonotonicity

private lemma posDef_add_pos_smul_one {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosSemidef) {ε : ℝ} (hε : 0 < ε) :
    (A + (ε : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)).PosDef := by
  have heq : A + (ε : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) =
      ε • (1 : Matrix (Fin n) (Fin n) ℂ) + A := by
    ext i j
    simp [Complex.real_smul, add_comm]
  rw [heq]
  exact (PosDef.one.smul hε).add_posSemidef hA

private lemma continuousAt_inv_of_isUnit {n : ℕ} {X : Matrix (Fin n) (Fin n) ℂ}
    (hX : IsUnit X) :
    ContinuousAt (fun Y : Matrix (Fin n) (Fin n) ℂ ↦ Y⁻¹) X := by
  open scoped Matrix.Norms.L2Operator in
  have hinv_eq : ∀ Y : Matrix (Fin n) (Fin n) ℂ, Y⁻¹ = Ring.inverse Y := fun Y ↦ by
    by_cases hU : IsUnit Y
    · have hdet : IsUnit Y.det := (Matrix.isUnit_iff_isUnit_det Y).mp hU
      let v : (Matrix (Fin n) (Fin n) ℂ)ˣ :=
        ⟨Y, Y⁻¹, Matrix.mul_nonsing_inv Y hdet, Matrix.nonsing_inv_mul Y hdet⟩
      have hv : Ring.inverse (v : Matrix (Fin n) (Fin n) ℂ) =
          ((v⁻¹ : _) : Matrix (Fin n) (Fin n) ℂ) := Ring.inverse_unit v
      exact hv.symm
    · simp only [Ring.inverse_non_unit Y hU]
      have hdet : ¬IsUnit Y.det := mt (Matrix.isUnit_iff_isUnit_det Y).mpr hU
      simp [Matrix.inv_def, Ring.inverse_non_unit Y.det hdet]
  have heq : (fun Y : Matrix (Fin n) (Fin n) ℂ ↦ Y⁻¹) = Ring.inverse := funext hinv_eq
  rw [heq]
  exact NormedRing.inverse_continuousAt hX.unit

/-- **Loewner monotonicity of `(1 + X * C)⁻¹ * X` (`\label{pro1}`)**: if `A, B, C ≥ 0` with
`B ≤ A`, then `(1 + B * C)⁻¹ * B ≤ (1 + A * C)⁻¹ * A`, equivalently
`B * (1 + C * B)⁻¹ ≤ A * (1 + C * A)⁻¹`. -/
theorem one_add_mul_inv_mul_le {n : ℕ} {A B C : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hC : C.PosSemidef) (hBA : B ≤ A) :
    (1 + B * C)⁻¹ * B ≤ (1 + A * C)⁻¹ * A := by
  have hε_ineq : ∀ ε : ℝ, 0 < ε →
      (1 + (B + (ε : ℂ) • 1) * C)⁻¹ * (B + (ε : ℂ) • 1) ≤
        (1 + (A + (ε : ℂ) • 1) * C)⁻¹ * (A + (ε : ℂ) • 1) := by
    intro ε hε
    let Aε := A + (ε : ℂ) • 1
    let Bε := B + (ε : ℂ) • 1
    have hAε : Aε.PosDef := posDef_add_pos_smul_one hA hε
    have hBε : Bε.PosDef := posDef_add_pos_smul_one hB hε
    have hBε_le_Aε : Bε ≤ Aε := by
      rw [Matrix.le_iff] at hBA ⊢
      have heq : Aε - Bε = A - B := by dsimp only [Aε, Bε]; abel
      rwa [heq]
    have hinv_le : Aε⁻¹ ≤ Bε⁻¹ := hBε.inv_le_inv hBε_le_Aε
    have hadd_le : Aε⁻¹ + C ≤ Bε⁻¹ + C := by
      rw [Matrix.le_iff] at hinv_le ⊢
      have heq : (Bε⁻¹ + C) - (Aε⁻¹ + C) = Bε⁻¹ - Aε⁻¹ := by abel
      rwa [heq]
    have hAεC : (Aε⁻¹ + C).PosDef := hAε.inv.add_posSemidef hC
    have hinv_add : (Bε⁻¹ + C)⁻¹ ≤ (Aε⁻¹ + C)⁻¹ := hAεC.inv_le_inv hadd_le
    have hident : ∀ {X : Matrix (Fin n) (Fin n) ℂ}, X.PosDef →
        (X⁻¹ + C)⁻¹ = (1 + X * C)⁻¹ * X := by
      intro X hX
      have hXU : IsUnit X := hX.isUnit
      have hXC : IsUnit (1 + X * C) := one_add_mul_posSemidef_isUnit hX.posSemidef hC
      have hX_inv_mul : X⁻¹ * X = 1 :=
        Matrix.nonsing_inv_mul X ((Matrix.isUnit_iff_isUnit_det X).mp hXU)
      have hprod : (X⁻¹ + C) * ((1 + X * C)⁻¹ * X) = 1 := by
        have h1 : (X⁻¹ + C) = X⁻¹ * (1 + X * C) := by
          rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, hX_inv_mul, Matrix.one_mul]
        rw [h1, Matrix.mul_assoc, ← Matrix.mul_assoc (1 + X * C) (1 + X * C)⁻¹ X,
          Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hXC),
          Matrix.one_mul, hX_inv_mul]
      exact Matrix.inv_eq_right_inv hprod
    rw [hident hBε, hident hAε] at hinv_add
    exact hinv_add
  let f : ℝ → Matrix (Fin n) (Fin n) ℂ := fun ε ↦
    (1 + (A + (ε : ℂ) • 1) * C)⁻¹ * (A + (ε : ℂ) • 1) -
      (1 + (B + (ε : ℂ) • 1) * C)⁻¹ * (B + (ε : ℂ) • 1)
  have hf_contAt : ContinuousAt f 0 := by
    have hcontA : Continuous (fun ε : ℝ ↦ A + (ε : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) :=
      continuous_const.add (Complex.continuous_ofReal.smul continuous_const)
    have hcontB : Continuous (fun ε : ℝ ↦ B + (ε : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) :=
      continuous_const.add (Complex.continuous_ofReal.smul continuous_const)
    have hinvA : ContinuousAt (fun ε : ℝ ↦ (1 + (A + (ε : ℂ) • 1) * C)⁻¹) 0 := by
      have hg : Continuous (fun ε : ℝ ↦ 1 + (A + (ε : ℂ) • 1) * C) :=
        continuous_const.add (hcontA.mul continuous_const)
      refine ContinuousAt.comp (g := fun Y : Matrix (Fin n) (Fin n) ℂ ↦ Y⁻¹)
        (f := fun ε : ℝ ↦ 1 + (A + (ε : ℂ) • 1) * C) (continuousAt_inv_of_isUnit ?_)
        hg.continuousAt
      simpa using one_add_mul_posSemidef_isUnit hA hC
    have hinvB : ContinuousAt (fun ε : ℝ ↦ (1 + (B + (ε : ℂ) • 1) * C)⁻¹) 0 := by
      have hg : Continuous (fun ε : ℝ ↦ 1 + (B + (ε : ℂ) • 1) * C) :=
        continuous_const.add (hcontB.mul continuous_const)
      refine ContinuousAt.comp (g := fun Y : Matrix (Fin n) (Fin n) ℂ ↦ Y⁻¹)
        (f := fun ε : ℝ ↦ 1 + (B + (ε : ℂ) • 1) * C) (continuousAt_inv_of_isUnit ?_)
        hg.continuousAt
      simpa using one_add_mul_posSemidef_isUnit hB hC
    exact (hinvA.mul hcontA.continuousAt).sub (hinvB.mul hcontB.continuousAt)
  have hlim : Tendsto (fun k : ℕ ↦ f (1 / ((k : ℝ) + 1))) atTop (𝓝 (f 0)) :=
    hf_contAt.tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat
  have hpsd_diff : f 0 ∈ {M : Matrix (Fin n) (Fin n) ℂ | M.PosSemidef} := by
    refine isClosed_setOfPred_posSemidef.mem_of_tendsto hlim (Eventually.of_forall fun k ↦ ?_)
    have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    exact Matrix.le_iff.mp (hε_ineq _ hk)
  have hf0 : f 0 = (1 + A * C)⁻¹ * A - (1 + B * C)⁻¹ * B := by
    simp [f]
  rw [Set.mem_ofPred_eq, hf0] at hpsd_diff
  exact Matrix.le_iff.mpr hpsd_diff

/-- **DARE operator monotonicity (`Proposition \ref{pro1}`)**: for `G ≥ 0` and any `H`,
`X ↦ dareOp A G H X` is monotone on `{X | X.PosSemidef}` with respect to the Loewner partial
order. -/
theorem dareOp_monoOn {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    {G : Matrix (Fin n) (Fin n) ℂ} (H : Matrix (Fin n) (Fin n) ℂ) (hG : G.PosSemidef) :
    MonotoneOn (dareOp A G H) {X : Matrix (Fin n) (Fin n) ℂ | X.PosSemidef} := by
  intro X hX Y hY hXY
  have hUX : IsUnit (1 + G * X) := one_add_mul_posSemidef_isUnit hG hX
  have hUY : IsUnit (1 + G * Y) := one_add_mul_posSemidef_isUnit hG hY
  have hmid : X * (1 + G * X)⁻¹ ≤ Y * (1 + G * Y)⁻¹ := by
    rw [mul_one_add_mul_inv_eq hUX, mul_one_add_mul_inv_eq hUY]
    exact one_add_mul_inv_mul_le hY hX hG hXY
  rw [dareOp_def, dareOp_def]
  have hdiff : (H + Aᴴ * Y * (1 + G * Y)⁻¹ * A) - (H + Aᴴ * X * (1 + G * X)⁻¹ * A) =
      Aᴴ * (Y * (1 + G * Y)⁻¹ - X * (1 + G * X)⁻¹) * A := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    abel
  rw [Matrix.le_iff, hdiff]
  exact (Matrix.le_iff.mp hmid).conjTranspose_mul_mul_same A

/-- Continuity of `X ↦ dareOp A G H X` on `{X | X.PosSemidef}` whenever `G.PosSemidef`. -/
theorem dareOp_continuousOn_posSemidef {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    {G H : Matrix (Fin n) (Fin n) ℂ} (hG : G.PosSemidef) :
    ContinuousOn (dareOp A G H) {X : Matrix (Fin n) (Fin n) ℂ | X.PosSemidef} := by
  intro X hX
  refine ContinuousAt.continuousWithinAt ?_
  have hunit : IsUnit (1 + G * X) := one_add_mul_posSemidef_isUnit hG hX
  have hg : Continuous (fun Y : Matrix (Fin n) (Fin n) ℂ ↦ 1 + G * Y) :=
    continuous_const.add (continuous_const.mul continuous_id)
  have hinv : ContinuousAt (fun Y : Matrix (Fin n) (Fin n) ℂ ↦ (1 + G * Y)⁻¹) X :=
    ContinuousAt.comp (g := fun Z : Matrix (Fin n) (Fin n) ℂ ↦ Z⁻¹)
      (f := fun Y : Matrix (Fin n) (Fin n) ℂ ↦ 1 + G * Y)
      (continuousAt_inv_of_isUnit hunit) hg.continuousAt
  have hfn : dareOp A G H = fun Y ↦ H + Aᴴ * Y * (1 + G * Y)⁻¹ * A := by
    ext Y i j; exact dareOp_apply A G H Y i j
  rw [hfn]
  exact continuousAt_const.add
    (((continuousAt_const.mul continuousAt_id).mul hinv).mul continuousAt_const)

end DareMonotonicity

/-! ### 3. Brouwer Fixed Point & Monotone Order Iteration (`Theorem \ref{pre}`) -/

section MonotoneFixedPoints

/-- **Existence of a fixed point on a Loewner interval (`Theorem \ref{pre}` (1a))**:
if `F` is continuous on `[X₂, X₁]` and maps `[X₂, X₁]` into itself (`X₂ ≤ X₁`), then `F` has a
fixed point in `[X₂, X₁]`. -/
theorem fixedPoint_interval_exists {n : ℕ}
    {F : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ}
    {X₁ X₂ : Matrix (Fin n) (Fin n) ℂ} (hX : X₂ ≤ X₁)
    (hcont : ContinuousOn F (Set.Icc X₂ X₁))
    (hmaps : Set.MapsTo F (Set.Icc X₂ X₁) (Set.Icc X₂ X₁)) :
    ∃ X ∈ Set.Icc X₂ X₁, F X = X := by
  have hcompact : IsCompact (Set.Icc X₂ X₁) := isCompact_Icc
  have hconv : Convex ℝ (Set.Icc X₂ X₁) := convex_Icc X₂ X₁
  have hne : (Set.Icc X₂ X₁).Nonempty := ⟨X₂, Set.left_mem_Icc.mpr hX⟩
  open scoped Matrix.Norms.L2Operator in
  exact @TauCeti.brouwerFixedPoint_compactConvex_continuousOn
    (Matrix (Fin n) (Fin n) ℂ) _
    (Matrix.l2OpNormedAlgebraReal (n := Fin n) (𝕜 := ℂ)).toNormedSpace
    (Set.Icc X₂ X₁)
    (Submodule.finiteDimensional_of_le le_top)
    hcompact hconv hne F hcont hmaps

/-- **Monotone subsolution iteration (`Theorem \ref{pre}` (1b))**:
if `F` is monotone and continuous on `[X₂, X₁]`, maps `[X₂, X₁]` into itself (`X₂ ≤ X₁`), and
`X₀ ∈ [X₂, X₁]` satisfies `X₀ ≤ F X₀`, then `X_k = F^[k] X₀` is nondecreasing, remains in
`[X₂, X₁]`, and converges to `X_star ∈ [X₂, X₁]` with `F X_star = X_star`. -/
theorem monotone_subsol_tendsto_fixedPoint {n : ℕ}
    {F : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ}
    {X₁ X₂ X₀ : Matrix (Fin n) (Fin n) ℂ}
    (hmono : MonotoneOn F (Set.Icc X₂ X₁)) (hcont : ContinuousOn F (Set.Icc X₂ X₁))
    (hmaps : Set.MapsTo F (Set.Icc X₂ X₁) (Set.Icc X₂ X₁))
    (hX₀_mem : X₀ ∈ Set.Icc X₂ X₁) (hsub : X₀ ≤ F X₀) :
    (∀ k, F^[k] X₀ ∈ Set.Icc X₂ X₁) ∧
      (∀ k, F^[k] X₀ ≤ F^[k + 1] X₀) ∧
      Tendsto (fun k ↦ F^[k] X₀) atTop (𝓝 (loewnerLim fun k ↦ F^[k] X₀)) ∧
      loewnerLim (fun k ↦ F^[k] X₀) ∈ Set.Icc X₂ X₁ ∧
      F (loewnerLim fun k ↦ F^[k] X₀) = loewnerLim fun k ↦ F^[k] X₀ := by
  have hmem : ∀ k, F^[k] X₀ ∈ Set.Icc X₂ X₁ := by
    intro k
    induction k with
    | zero => exact hX₀_mem
    | succ k hk =>
        rw [Function.iterate_succ_apply']
        exact hmaps hk
  have hinc : ∀ k, F^[k] X₀ ≤ F^[k + 1] X₀ := by
    intro k
    induction k with
    | zero => exact hsub
    | succ k hk =>
        have hstep := hmono (hmem k) (hmem (k + 1)) hk
        simpa only [Function.iterate_succ_apply'] using hstep
  obtain ⟨hlim, hle, hleX1⟩ := hermitian_monotone_tendsto hinc fun k ↦ (hmem k).2
  let L := loewnerLim fun k ↦ F^[k] X₀
  have hL_mem : L ∈ Set.Icc X₂ X₁ := ⟨(hmem 0).1.trans (hle 0), hleX1⟩
  have hF_lim : Tendsto (fun k ↦ F^[k + 1] X₀) atTop (𝓝 (F L)) := by
    have hsublim : Tendsto (fun k ↦ F^[k] X₀) atTop (𝓝[Set.Icc X₂ X₁] L) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim (Eventually.of_forall hmem)
    exact ((hcont L hL_mem).tendsto.comp hsublim).congr fun k ↦
      (Function.iterate_succ_apply' F k X₀).symm
  have hlim_shift : Tendsto (fun k ↦ F^[k + 1] X₀) atTop (𝓝 L) :=
    hlim.comp (tendsto_add_atTop_nat 1)
  have hfix : F L = L := tendsto_nhds_unique hF_lim hlim_shift
  exact ⟨hmem, hinc, hlim, hL_mem, hfix⟩

/-- **Monotone supersolution iteration (`Theorem \ref{pre}` (1c))**:
if `F` is monotone and continuous on `[X₂, X₁]`, maps `[X₂, X₁]` into itself (`X₂ ≤ X₁`), and
`X₀ ∈ [X₂, X₁]` satisfies `F X₀ ≤ X₀`, then `X_k = F^[k] X₀` is nonincreasing, remains in
`[X₂, X₁]`, and converges to `X_star ∈ [X₂, X₁]` with `F X_star = X_star`. -/
theorem monotone_supersol_tendsto_fixedPoint {n : ℕ}
    {F : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ}
    {X₁ X₂ X₀ : Matrix (Fin n) (Fin n) ℂ}
    (hmono : MonotoneOn F (Set.Icc X₂ X₁)) (hcont : ContinuousOn F (Set.Icc X₂ X₁))
    (hmaps : Set.MapsTo F (Set.Icc X₂ X₁) (Set.Icc X₂ X₁))
    (hX₀_mem : X₀ ∈ Set.Icc X₂ X₁) (hsup : F X₀ ≤ X₀) :
    (∀ k, F^[k] X₀ ∈ Set.Icc X₂ X₁) ∧
      (∀ k, F^[k + 1] X₀ ≤ F^[k] X₀) ∧
      Tendsto (fun k ↦ F^[k] X₀) atTop (𝓝 (loewnerLim fun k ↦ F^[k] X₀)) ∧
      loewnerLim (fun k ↦ F^[k] X₀) ∈ Set.Icc X₂ X₁ ∧
      F (loewnerLim fun k ↦ F^[k] X₀) = loewnerLim fun k ↦ F^[k] X₀ := by
  have hmem : ∀ k, F^[k] X₀ ∈ Set.Icc X₂ X₁ := by
    intro k
    induction k with
    | zero => exact hX₀_mem
    | succ k hk =>
        rw [Function.iterate_succ_apply']
        exact hmaps hk
  have hdec : ∀ k, F^[k + 1] X₀ ≤ F^[k] X₀ := by
    intro k
    induction k with
    | zero => exact hsup
    | succ k hk =>
        have hstep := hmono (hmem (k + 1)) (hmem k) hk
        simpa only [Function.iterate_succ_apply'] using hstep
  obtain ⟨hlim, hle, hX2le⟩ := hermitian_antitone_tendsto hdec fun k ↦ (hmem k).1
  let L := loewnerLim fun k ↦ F^[k] X₀
  have hL_mem : L ∈ Set.Icc X₂ X₁ := ⟨hX2le, (hle 0).trans (hmem 0).2⟩
  have hF_lim : Tendsto (fun k ↦ F^[k + 1] X₀) atTop (𝓝 (F L)) := by
    have hsublim : Tendsto (fun k ↦ F^[k] X₀) atTop (𝓝[Set.Icc X₂ X₁] L) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim (Eventually.of_forall hmem)
    exact ((hcont L hL_mem).tendsto.comp hsublim).congr fun k ↦
      (Function.iterate_succ_apply' F k X₀).symm
  have hlim_shift : Tendsto (fun k ↦ F^[k + 1] X₀) atTop (𝓝 L) :=
    hlim.comp (tendsto_add_atTop_nat 1)
  have hfix : F L = L := tendsto_nhds_unique hF_lim hlim_shift
  exact ⟨hmem, hdec, hlim, hL_mem, hfix⟩

/-- **Maximal and minimal fixed points on `[X₂, X₁]` (`Theorem \ref{pre}` (1d))**:
under the assumptions of `(1a)–(1c)`, the monotone iterations from `X₂` and `X₁` converge
to the least fixed point `X_star` and greatest fixed point `X_plus` of `F` in `[X₂, X₁]`,
so every fixed point `X ∈ [X₂, X₁]` satisfies `X_star ≤ X ≤ X_plus`. -/
theorem monotone_extremal_fixedPoints {n : ℕ}
    {F : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ}
    {X₁ X₂ : Matrix (Fin n) (Fin n) ℂ} (hX : X₂ ≤ X₁)
    (hmono : MonotoneOn F (Set.Icc X₂ X₁)) (hcont : ContinuousOn F (Set.Icc X₂ X₁))
    (hmaps : Set.MapsTo F (Set.Icc X₂ X₁) (Set.Icc X₂ X₁)) :
    let Xstar := loewnerLim fun k ↦ F^[k] X₂
    let Xplus := loewnerLim fun k ↦ F^[k] X₁
    Xstar ∈ Set.Icc X₂ X₁ ∧ F Xstar = Xstar ∧
      Xplus ∈ Set.Icc X₂ X₁ ∧ F Xplus = Xplus ∧
      ∀ X ∈ Set.Icc X₂ X₁, F X = X → Xstar ≤ X ∧ X ≤ Xplus := by
  have hX2_mem : X₂ ∈ Set.Icc X₂ X₁ := Set.left_mem_Icc.mpr hX
  have hX1_mem : X₁ ∈ Set.Icc X₂ X₁ := Set.right_mem_Icc.mpr hX
  have hsub := monotone_subsol_tendsto_fixedPoint hmono hcont hmaps hX2_mem (hmaps hX2_mem).1
  have hsup := monotone_supersol_tendsto_fixedPoint hmono hcont hmaps hX1_mem (hmaps hX1_mem).2
  refine ⟨hsub.2.2.2.1, hsub.2.2.2.2, hsup.2.2.2.1, hsup.2.2.2.2, fun X hX_mem hFX ↦ ⟨?_, ?_⟩⟩
  · have hle_k : ∀ k, F^[k] X₂ ≤ X := by
      intro k
      induction k with
      | zero => exact hX_mem.1
      | succ k hk =>
          rw [Function.iterate_succ_apply', ← hFX]
          exact hmono (hsub.1 k) hX_mem hk
    exact isClosed_Iic.mem_of_tendsto hsub.2.2.1 (Eventually.of_forall hle_k)
  · have hk_le : ∀ k, X ≤ F^[k] X₁ := by
      intro k
      induction k with
      | zero => exact hX_mem.2
      | succ k hk =>
          rw [Function.iterate_succ_apply', ← hFX]
          exact hmono hX_mem (hsup.1 k) hk
    exact isClosed_Ici.mem_of_tendsto hsup.2.2.1 (Eventually.of_forall hk_le)

/-- **Full monotone operator interval theorem (`Theorem \ref{pre}` (1a)–(1d))**:
for an order-preserving operator `F` on Hermitian matrices that is continuous on `[X₂, X₁]`,
given Hermitian `X₂ ≤ X₁` with `X₂ ≤ F X₂` and `F X₁ ≤ X₁`:
- `(1a)` `F` maps `[X₂, X₁]` into itself and has a fixed point in `[X₂, X₁]`;
- `(1b)` the lower iteration `F^[k] X₂` increases to a fixed point `Xstar ∈ [X₂, X₁]`;
- `(1c)` the upper iteration `F^[k] X₁` decreases to a fixed point `Xplus ∈ [X₂, X₁]`;
- `(1d)` `X₂ ≤ F^[k] X₂ ≤ F^[k+1] X₂ ≤ Xstar ≤ Xplus ≤ F^[k+1] X₁ ≤ F^[k] X₁ ≤ X₁` for all `k`;
  furthermore, if `X₁` upper-bounds `{Y | Y.IsHermitian ∧ Y ≤ F Y}`, then `Xplus` is the maximal
  Hermitian fixed point, and if `X₂` lower-bounds `{Y | Y.IsHermitian ∧ F Y ≤ Y}`, then `Xstar`
  is the minimal Hermitian fixed point. -/
theorem monotone_orderInterval_theorem {n : ℕ}
    {F : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ}
    {X₁ X₂ : Matrix (Fin n) (Fin n) ℂ}
    (hmono : MonotoneOn F {X : Matrix (Fin n) (Fin n) ℂ | X.IsHermitian})
    (hcont : ContinuousOn F (Set.Icc X₂ X₁))
    (hX₂_herm : X₂.IsHermitian) (hX : X₂ ≤ X₁)
    (hX₂_sub : X₂ ≤ F X₂) (hX₁_sup : F X₁ ≤ X₁) :
    let Xstar := loewnerLim fun k ↦ F^[k] X₂
    let Xplus := loewnerLim fun k ↦ F^[k] X₁
    Set.MapsTo F (Set.Icc X₂ X₁) (Set.Icc X₂ X₁) ∧
      (∃ X ∈ Set.Icc X₂ X₁, F X = X) ∧
      (Tendsto (fun k ↦ F^[k] X₂) atTop (𝓝 Xstar) ∧ Xstar ∈ Set.Icc X₂ X₁ ∧ F Xstar = Xstar) ∧
      (Tendsto (fun k ↦ F^[k] X₁) atTop (𝓝 Xplus) ∧ Xplus ∈ Set.Icc X₂ X₁ ∧ F Xplus = Xplus) ∧
      (∀ k, X₂ ≤ F^[k] X₂ ∧ F^[k] X₂ ≤ F^[k + 1] X₂ ∧ F^[k + 1] X₂ ≤ Xstar ∧
        Xstar ≤ Xplus ∧ Xplus ≤ F^[k + 1] X₁ ∧ F^[k + 1] X₁ ≤ F^[k] X₁ ∧ F^[k] X₁ ≤ X₁) ∧
      ((∀ Y, Y.IsHermitian → Y ≤ F Y → Y ≤ X₁) →
        Xplus.IsHermitian ∧ F Xplus = Xplus ∧ ∀ Y, Y.IsHermitian → F Y = Y → Y ≤ Xplus) ∧
      ((∀ Y, Y.IsHermitian → F Y ≤ Y → X₂ ≤ Y) →
        Xstar.IsHermitian ∧ F Xstar = Xstar ∧ ∀ Y, Y.IsHermitian → F Y = Y → Xstar ≤ Y) := by
  have hsub_herm : ∀ {A B : Matrix (Fin n) (Fin n) ℂ},
      A.IsHermitian → (B - A).PosSemidef → B.IsHermitian := by
    intro A B hA hBA
    have hB : B = (B - A) + A := by abel
    rw [hB]
    exact hBA.isHermitian.add hA
  have hIcc_herm : ∀ X ∈ Set.Icc X₂ X₁, X.IsHermitian := fun X hX_mem ↦
    hsub_herm hX₂_herm (Matrix.le_iff.mp hX_mem.1)
  have hmono_Icc : MonotoneOn F (Set.Icc X₂ X₁) := fun A hA B hB hAB ↦
    hmono (hIcc_herm A hA) (hIcc_herm B hB) hAB
  have hX2_mem : X₂ ∈ Set.Icc X₂ X₁ := Set.left_mem_Icc.mpr hX
  have hX1_mem : X₁ ∈ Set.Icc X₂ X₁ := Set.right_mem_Icc.mpr hX
  have hmaps : Set.MapsTo F (Set.Icc X₂ X₁) (Set.Icc X₂ X₁) := fun X hX_mem ↦
    ⟨hX₂_sub.trans (hmono_Icc hX2_mem hX_mem hX_mem.1),
      (hmono_Icc hX_mem hX1_mem hX_mem.2).trans hX₁_sup⟩
  have hex := fixedPoint_interval_exists hX hcont hmaps
  have hsub := monotone_subsol_tendsto_fixedPoint hmono_Icc hcont hmaps hX2_mem hX₂_sub
  have hsup := monotone_supersol_tendsto_fixedPoint hmono_Icc hcont hmaps hX1_mem hX₁_sup
  have hstar_le_plus : loewnerLim (fun k ↦ F^[k] X₂) ≤ loewnerLim (fun k ↦ F^[k] X₁) := by
    have hk_le : ∀ k, F^[k] X₂ ≤ F^[k] X₁ := fun k ↦ by
      induction k with
      | zero => exact hX
      | succ k ih =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
          exact hmono_Icc (hsub.1 k) (hsup.1 k) ih
    have hle_plus : ∀ k, F^[k] X₂ ≤ loewnerLim (fun k ↦ F^[k] X₁) := fun k ↦
      isClosed_Ici.mem_of_tendsto hsup.2.2.1 <|
        (eventually_ge_atTop k).mono fun m hm ↦
          (monotone_nat_of_le_succ hsub.2.1 hm).trans (hk_le m)
    exact isClosed_Iic.mem_of_tendsto hsub.2.2.1 (Eventually.of_forall hle_plus)
  have hX2_k_herm : ∀ k, (F^[k] X₂).IsHermitian := fun k ↦ hIcc_herm _ (hsub.1 k)
  have hX1_k_herm : ∀ k, (F^[k] X₁).IsHermitian := fun k ↦ hIcc_herm _ (hsup.1 k)
  have hstar_herm : (loewnerLim fun k ↦ F^[k] X₂).IsHermitian :=
    hIcc_herm _ hsub.2.2.2.1
  have hplus_herm : (loewnerLim fun k ↦ F^[k] X₁).IsHermitian :=
    hIcc_herm _ hsup.2.2.2.1
  refine ⟨hmaps, hex, ⟨hsub.2.2.1, hsub.2.2.2.1, hsub.2.2.2.2⟩,
    ⟨hsup.2.2.1, hsup.2.2.2.1, hsup.2.2.2.2⟩, fun k ↦ ?_, fun hup ↦ ?_, fun hlo ↦ ?_⟩
  · have hsub_le_star : F^[k + 1] X₂ ≤ loewnerLim (fun k ↦ F^[k] X₂) :=
      isClosed_Ici.mem_of_tendsto hsub.2.2.1 <|
        (eventually_ge_atTop (k + 1)).mono fun m hm ↦ monotone_nat_of_le_succ hsub.2.1 hm
    have hplus_le_sup : loewnerLim (fun k ↦ F^[k] X₁) ≤ F^[k + 1] X₁ :=
      isClosed_Iic.mem_of_tendsto hsup.2.2.1 <|
        (eventually_ge_atTop (k + 1)).mono fun m hm ↦
          antitone_nat_of_succ_le (f := fun j ↦ F^[j] X₁) hsup.2.1 hm
    exact ⟨(hsub.1 k).1, hsub.2.1 k, hsub_le_star, hstar_le_plus, hplus_le_sup,
      hsup.2.1 k, (hsup.1 k).2⟩
  · refine ⟨hplus_herm, hsup.2.2.2.2, fun Y hY hFY ↦ ?_⟩
    have hY_le_X1 : Y ≤ X₁ := hup Y hY hFY.ge
    have hk_le : ∀ k, Y ≤ F^[k] X₁ := fun k ↦ by
      induction k with
      | zero => exact hY_le_X1
      | succ k ih =>
          rw [Function.iterate_succ_apply', ← hFY]
          exact hmono hY (hX1_k_herm k) ih
    exact isClosed_Ici.mem_of_tendsto hsup.2.2.1 (Eventually.of_forall hk_le)
  · refine ⟨hstar_herm, hsub.2.2.2.2, fun Y hY hFY ↦ ?_⟩
    have hX2_le_Y : X₂ ≤ Y := hlo Y hY hFY.le
    have hle_k : ∀ k, F^[k] X₂ ≤ Y := fun k ↦ by
      induction k with
      | zero => exact hX2_le_Y
      | succ k ih =>
          rw [Function.iterate_succ_apply', ← hFY]
          exact hmono (hX2_k_herm k) hY ih
    exact isClosed_Iic.mem_of_tendsto hsub.2.2.1 (Eventually.of_forall hle_k)

end MonotoneFixedPoints

end Papers.arxiv_2110_11706

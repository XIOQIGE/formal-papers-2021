module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thang X. Vu, Symeon Chatzinotas, Van-Dinh
   Nguyen, Dinh Thai Hoang, Diep N. Nguyen, Marco Di Renzo, Bjorn Ottersten, "Machine
   Learning-Enabled Joint Antenna Selection and Precoding Design: From Offline Complexity to
   Online Performance", arXiv:2101.07004 (v1), https://arxiv.org/abs/2101.07004. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Topology.Instances.Matrix
public import Papers.arxiv_2101_07004.SystemModel
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Semidefinite Relaxation Formulation and Inner Approximation P2 (Section III-A1)

This module formalizes the semidefinite relaxation (SDR) lifting, reformulations, convexity,
compactness, and initialization of Section III-A1 of Vu et al. (`arXiv:2101.07004v1`):

- Channel matrix $\mathbf{H}_k = \mathbf{h}_{k,\mathcal{A}}^H \mathbf{h}_{k,\mathcal{A}}$ and
  lifted precoding matrix $\mathbf{W}_k = \mathbf{w}_{k,\mathcal{A}}\mathbf{w}_{k,\mathcal{A}}^H$,
  with exact trace identities $\mathrm{Tr}(\mathbf{H}_k \mathbf{W}_l) =
  |\mathbf{h}_{k,\mathcal{A}}\mathbf{w}_{l,\mathcal{A}}|^2$ and
  $\mathrm{Tr}(\mathbf{W}_k) = \|\mathbf{w}_{k,\mathcal{A}}\|^2$.
- Rank-one Hermitian PSD factorization (`exists_precodingMat_of_posSemidef_rank_le_one`) and
  exact equivalence between Problem `P1` (eq:OP:1) and Problem `(OP:SDR1)`.
- Slack-variable reformulation (eq:app1)–(eq:app2) and first-order exponential inner
  approximation `P2(y_0)` (eq:OP:SDR1 app).
- Convexity of the SDR of `P2(y_0)`, suboptimality (lower bound) relative to `(OP:SDR1)`,
  compactness of the feasible set, and existence of a global maximizer.
- **Remark 2**: Convexity of the initialization feasibility problem `(OP:SDR1 ini)` and proof
  that $y_{0k} = \log(\sum_{i \neq k} \mathrm{Tr}(\mathbf{H}_k \mathbf{W}_i^*) + \sigma^2)$
  yields a feasible initial point for the SDR of `P2(y_0)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2101_07004

open Matrix
open scoped ComplexOrder

/-! ### Matrix Lifting and PSD Trace Identities (Section III-A1) -/

/-- Lifted channel matrix $\mathbf{H}_k = \mathbf{h}_{k,\mathcal{A}}^H \mathbf{h}_{k,\mathcal{A}}
\in \mathbb{C}^{M \times M}$ (Section III-A1). -/
def channelMat {M : ℕ} (h : Fin M → ℂ) : Matrix (Fin M) (Fin M) ℂ :=
  Matrix.vecMulVec (star h) h

lemma channelMat_apply {M : ℕ} (h : Fin M → ℂ) (i j : Fin M) :
    channelMat h i j = star (h i) * h j := by rfl

/-- Lifted rank-one precoding matrix
$\mathbf{W}_k = \mathbf{w}_{k,\mathcal{A}} \mathbf{w}_{k,\mathcal{A}}^H
\in \mathbb{C}^{M \times M}$ (Section III-A1). -/
def precodingMat {M : ℕ} (w : Fin M → ℂ) : Matrix (Fin M) (Fin M) ℂ :=
  Matrix.vecMulVec w (star w)

lemma precodingMat_apply {M : ℕ} (w : Fin M → ℂ) (i j : Fin M) :
    precodingMat w i j = w i * star (w j) := by rfl

private lemma complex_mul_star_eq_norm_sq (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma complex_star_mul_eq_norm_sq (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, complex_mul_star_eq_norm_sq]

lemma channelMat_posSemidef {M : ℕ} (h : Fin M → ℂ) : (channelMat h).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · ext i j
    simp [channelMat, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
  · intro v
    have hcalc : dotProduct (star v) ((channelMat h).mulVec v) =
        star (dotProduct h v) * dotProduct h v := by
      simp only [dotProduct, mulVec, channelMat, Matrix.vecMulVec_apply, Pi.star_apply,
        Finset.mul_sum, Finset.sum_mul, star_sum, star_mul']
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hcalc, complex_star_mul_eq_norm_sq]
    exact Complex.zero_le_real.mpr (sq_nonneg _)

lemma precodingMat_posSemidef {M : ℕ} (w : Fin M → ℂ) : (precodingMat w).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · ext i j
    simp [precodingMat, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
  · intro v
    have hcalc : dotProduct (star v) ((precodingMat w).mulVec v) =
        star (dotProduct (star w) v) * dotProduct (star w) v := by
      simp only [dotProduct, mulVec, precodingMat, Matrix.vecMulVec_apply, Pi.star_apply,
        Finset.mul_sum, Finset.sum_mul, star_sum, star_mul', star_star]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hcalc, complex_star_mul_eq_norm_sq]
    exact Complex.zero_le_real.mpr (sq_nonneg _)

/-- Exact identity $\mathrm{Tr}(\mathbf{H}_k \mathbf{W}) = \mathbf{h}_k \mathbf{W} \mathbf{h}_k^H$
written as a quadratic form in `star h`. -/
lemma trace_channelMat_mul_eq_quadForm {M : ℕ} (h : Fin M → ℂ) (W : Matrix (Fin M) (Fin M) ℂ) :
    (channelMat h * W).trace = dotProduct (star (star h)) (W.mulVec (star h)) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, channelMat,
    Matrix.vecMulVec_apply, dotProduct, mulVec, Pi.star_apply, star_star, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  ring

/-- Trace identity $|\mathbf{h}\mathbf{w}|^2 = \mathrm{Tr}(\mathbf{H}\mathbf{W})$
(Section III-A1). -/
theorem trace_channelMat_mul_precodingMat {M : ℕ} (h w : Fin M → ℂ) :
    (channelMat h * precodingMat w).trace = ((‖channelProj h w‖ ^ 2 : ℝ) : ℂ) := by
  rw [trace_channelMat_mul_eq_quadForm]
  have hcalc : dotProduct (star (star h)) ((precodingMat w).mulVec (star h)) =
      channelProj h w * star (channelProj h w) := by
    rw [channelProj_def]
    simp only [dotProduct, mulVec, precodingMat, Matrix.vecMulVec_apply, Pi.star_apply,
      star_star, star_sum, star_mul', Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hcalc, complex_mul_star_eq_norm_sq]

/-- Trace identity $\|\mathbf{w}\|^2 = \mathrm{Tr}(\mathbf{W})$ (Section III-A1). -/
theorem trace_precodingMat {M : ℕ} (w : Fin M → ℂ) :
    (precodingMat w).trace = ((vecNormSq w : ℝ) : ℂ) := by
  rw [vecNormSq_def]
  simp only [Matrix.trace, Matrix.diag_apply, precodingMat, Matrix.vecMulVec_apply,
    Pi.star_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => complex_mul_star_eq_norm_sq (w i)

/-- Real trace pairing $\mathrm{Tr}(\mathbf{H}\mathbf{W}) \in \mathbb{R}$ used in SDR
constraints. -/
def sdrTrace {M : ℕ} (h : Fin M → ℂ) (W : Matrix (Fin M) (Fin M) ℂ) : ℝ :=
  (channelMat h * W).trace.re

lemma sdrTrace_precodingMat {M : ℕ} (h w : Fin M → ℂ) :
    sdrTrace h (precodingMat w) = ‖channelProj h w‖ ^ 2 := by
  unfold sdrTrace
  rw [trace_channelMat_mul_precodingMat, Complex.ofReal_re]

lemma sdrTrace_add {M : ℕ} (h : Fin M → ℂ) (W₁ W₂ : Matrix (Fin M) (Fin M) ℂ) :
    sdrTrace h (W₁ + W₂) = sdrTrace h W₁ + sdrTrace h W₂ := by
  simp [sdrTrace, mul_add, Matrix.trace_add]

lemma sdrTrace_smul {M : ℕ} (h : Fin M → ℂ) (r : ℝ) (W : Matrix (Fin M) (Fin M) ℂ) :
    sdrTrace h (r • W) = r * sdrTrace h W := by
  have hr : r • W = (r : ℂ) • W := by ext i j; simp [Complex.real_smul]
  unfold sdrTrace
  rw [hr, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

lemma sdrTrace_nonneg {M : ℕ} (h : Fin M → ℂ) {W : Matrix (Fin M) (Fin M) ℂ}
    (hW : W.PosSemidef) : 0 ≤ sdrTrace h W := by
  unfold sdrTrace
  rw [trace_channelMat_mul_eq_quadForm]
  have hnn := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hW).2 (star h)
  exact (Complex.le_def.mp hnn).1

lemma trace_channelMat_mul_im_eq_zero {M : ℕ} (h : Fin M → ℂ) {W : Matrix (Fin M) (Fin M) ℂ}
    (hW : W.PosSemidef) : (channelMat h * W).trace.im = 0 := by
  rw [trace_channelMat_mul_eq_quadForm]
  have hnn := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hW).2 (star h)
  exact (Complex.le_def.mp hnn).2.symm

lemma posSemidef_diag_nonneg {M : ℕ} {W : Matrix (Fin M) (Fin M) ℂ} (hW : W.PosSemidef)
    (i : Fin M) : 0 ≤ (W i i).re ∧ (W i i).im = 0 := by
  have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hW).2 (Pi.single i 1)
  have hcalc : dotProduct (star (Pi.single i (1 : ℂ))) (W.mulVec (Pi.single i 1)) = W i i := by
    simp [dotProduct, mulVec, Pi.single_apply]
  rw [hcalc] at h
  exact ⟨(Complex.le_def.mp h).1, (Complex.le_def.mp h).2.symm⟩

lemma posSemidef_trace_re_nonneg {M : ℕ} {W : Matrix (Fin M) (Fin M) ℂ} (hW : W.PosSemidef) :
    0 ≤ W.trace.re := by
  simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
  exact Finset.sum_nonneg fun i _ => (posSemidef_diag_nonneg hW i).1

private lemma posSemidef_real_smul {M : ℕ} {r : ℝ} {U : Matrix (Fin M) (Fin M) ℂ}
    (hr : 0 ≤ r) (hU : U.PosSemidef) : (r • U).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hU ⊢
  refine ⟨?_, ?_⟩
  · ext i j
    have hH := congr_fun (congr_fun hU.1.eq i) j
    simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Complex.real_smul,
      Complex.star_def, map_mul, Complex.conj_ofReal]
    exact congr_arg ((r : ℂ) * ·) hH
  · intro v
    have hr' : r • U = (r : ℂ) • U := by ext i j; simp [Complex.real_smul]
    rw [hr', Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    have hUv := Complex.le_def.mp (hU.2 v)
    rw [Complex.le_def]
    simp only [Complex.zero_re, Complex.zero_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hUv ⊢
    exact ⟨mul_nonneg hr hUv.1, by rw [← hUv.2]; ring⟩

private lemma real_smul_trace_re {M : ℕ} (r : ℝ) (U : Matrix (Fin M) (Fin M) ℂ) :
    (r • U).trace.re = r * U.trace.re := by
  have hr : r • U = (r : ℂ) • U := by ext i j; simp [Complex.real_smul]
  rw [hr, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma quadForm_two_basis {M : ℕ} (W : Matrix (Fin M) (Fin M) ℂ) (i j : Fin M) (a b : ℂ) :
    dotProduct (star (Pi.single i a + Pi.single j b))
      (W.mulVec (Pi.single i a + Pi.single j b)) =
      star a * a * W i i + star a * b * W i j + star b * a * W j i + star b * b * W j j := by
  simp only [star_add, mulVec_add, dotProduct_add, add_dotProduct]
  have hsingle : ∀ (p q : Fin M) (c d : ℂ),
      dotProduct (star (Pi.single p c : Fin M → ℂ)) (W.mulVec (Pi.single q d)) =
        star c * d * W p q := by
    intro p q c d
    simp only [dotProduct, mulVec, Pi.star_apply, Pi.single_apply]
    have h1 : ∀ x : Fin M, ∑ y : Fin M, W x y * (if y = q then d else 0) = W x q * d := by
      intro x
      simp [mul_ite]
    simp only [h1, apply_ite star, star_zero, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    ring
  rw [hsingle i i a a, hsingle i j a b, hsingle j i b a, hsingle j j b b]
  ring

/-- Entrywise Cauchy–Schwarz bound for Hermitian PSD matrices:
$|W_{ij}|^2 \le W_{ii} W_{jj}$. -/
theorem posSemidef_norm_entry_sq_le {M : ℕ} {W : Matrix (Fin M) (Fin M) ℂ}
    (hW : W.PosSemidef) (i j : Fin M) :
    ‖W i j‖ ^ 2 ≤ (W i i).re * (W j j).re := by
  have hH : W j i = star (W i j) := by
    have := congr_fun (congr_fun hW.isHermitian.eq j) i
    simpa [Matrix.conjTranspose_apply] using this.symm
  have hdiag_i := posSemidef_diag_nonneg hW i
  have hdiag_j := posSemidef_diag_nonneg hW j
  have hquad : ∀ (a b : ℂ),
      0 ≤ (star a * a * W i i + star a * b * W i j +
        star b * a * W j i + star b * b * W j j).re := by
    intro a b
    have hnn := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hW).2 (Pi.single i a + Pi.single j b)
    rw [quadForm_two_basis] at hnn
    exact (Complex.le_def.mp hnn).1
  by_cases hjj : (W j j).re = 0
  · have hWjj : W j j = 0 := Complex.ext hjj hdiag_j.2
    by_contra hlt
    push Not at hlt
    have hpos : 0 < ‖W i j‖ ^ 2 := by rw [hjj, mul_zero] at hlt; exact hlt
    have hnorm_ne : ‖W i j‖ ≠ 0 := by
      intro hz; rw [hz] at hpos; norm_num at hpos
    let t : ℝ := -((W i i).re + 1) / (2 * ‖W i j‖ ^ 2)
    have h := hquad 1 ((t : ℂ) * star (W i j))
    have hval : star (1 : ℂ) * 1 * W i i + star 1 * ((t : ℂ) * star (W i j)) * W i j +
        star ((t : ℂ) * star (W i j)) * 1 * W j i +
        star ((t : ℂ) * star (W i j)) * ((t : ℂ) * star (W i j)) * W j j =
        W i i + ((2 * t * ‖W i j‖ ^ 2 : ℝ) : ℂ) := by
      rw [hWjj, hH]
      have h1 := complex_star_mul_eq_norm_sq (W i j)
      have h2 := complex_mul_star_eq_norm_sq (W i j)
      have hstar_t : star ((t : ℂ) * star (W i j)) = W i j * (t : ℂ) := by
        rw [star_mul', star_star, Complex.star_def, Complex.conj_ofReal, mul_comm]
      rw [hstar_t]
      calc star (1 : ℂ) * 1 * W i i + star 1 * ((t : ℂ) * star (W i j)) * W i j +
            W i j * (t : ℂ) * 1 * star (W i j) +
            W i j * (t : ℂ) * ((t : ℂ) * star (W i j)) * 0
          = W i i + (t : ℂ) * (star (W i j) * W i j) + (t : ℂ) * (W i j * star (W i j)) := by
              simp only [star_one, one_mul, mul_one, mul_zero, add_zero]; ring
        _ = W i i + (t : ℂ) * ((‖W i j‖ ^ 2 : ℝ) : ℂ) + (t : ℂ) * ((‖W i j‖ ^ 2 : ℝ) : ℂ) := by
              rw [h1, h2]
        _ = W i i + ((2 * t * ‖W i j‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hval, Complex.add_re, Complex.ofReal_re] at h
    have ht_val : 2 * t * ‖W i j‖ ^ 2 = -((W i i).re + 1) := by
      simp only [t]
      field_simp [hnorm_ne]
    linarith
  · have hjj_pos : 0 < (W j j).re := lt_of_le_of_ne hdiag_j.1 (Ne.symm hjj)
    let d : ℝ := (W j j).re
    have hWjj : W j j = (d : ℂ) := Complex.ext rfl hdiag_j.2
    have h := hquad (d : ℂ) (-(star (W i j)))
    have hval : star (d : ℂ) * (d : ℂ) * W i i +
        star (d : ℂ) * (-(star (W i j))) * W i j +
        star (-(star (W i j))) * (d : ℂ) * W j i +
        star (-(star (W i j))) * (-(star (W i j))) * W j j =
        (d : ℂ) * ((d : ℂ) * W i i - ((‖W i j‖ ^ 2 : ℝ) : ℂ)) := by
      rw [hWjj, hH]
      have h1 := complex_star_mul_eq_norm_sq (W i j)
      have h2 := complex_mul_star_eq_norm_sq (W i j)
      have hsr : star (d : ℂ) = (d : ℂ) := by
        rw [Complex.star_def, Complex.conj_ofReal]
      have hsn : star (-(star (W i j))) = -W i j := by rw [star_neg, star_star]
      rw [hsr, hsn]
      calc (d : ℂ) * (d : ℂ) * W i i +
            (d : ℂ) * -(star (W i j)) * W i j +
            -W i j * (d : ℂ) * star (W i j) +
            -W i j * -(star (W i j)) * (d : ℂ)
          = (d : ℂ) * (d : ℂ) * W i i -
            (d : ℂ) * (star (W i j) * W i j) -
            (d : ℂ) * (W i j * star (W i j)) +
            (d : ℂ) * (W i j * star (W i j)) := by ring
        _ = (d : ℂ) * ((d : ℂ) * W i i - ((‖W i j‖ ^ 2 : ℝ) : ℂ)) := by
            rw [h1, h2]; ring
    rw [hval] at h
    simp only [Complex.mul_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero] at h
    have hd_pos : 0 < d := hjj_pos
    nlinarith

/-- Entry norm bound for Hermitian PSD matrices: $\|W_{ij}\| \le \mathrm{Re}(\mathrm{Tr}(W))$. -/
theorem posSemidef_norm_entry_le_trace {M : ℕ} {W : Matrix (Fin M) (Fin M) ℂ}
    (hW : W.PosSemidef) (i j : Fin M) :
    ‖W i j‖ ≤ W.trace.re := by
  have htr : ∀ k : Fin M, (W k k).re ≤ W.trace.re := by
    intro k
    simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
    exact Finset.single_le_sum (fun l _ => (posSemidef_diag_nonneg hW l).1) (Finset.mem_univ k)
  have hsq : ‖W i j‖ ^ 2 ≤ W.trace.re ^ 2 := by
    calc ‖W i j‖ ^ 2 ≤ (W i i).re * (W j j).re := posSemidef_norm_entry_sq_le hW i j
      _ ≤ W.trace.re * W.trace.re :=
          mul_le_mul (htr i) (htr j) (posSemidef_diag_nonneg hW j).1 (posSemidef_trace_re_nonneg hW)
      _ = W.trace.re ^ 2 := by ring
  nlinarith [norm_nonneg (W i j), posSemidef_trace_re_nonneg hW]

/-- Trace upper bound $\mathrm{Tr}(\mathbf{H}_k \mathbf{W}) \le \|\mathbf{h}_k\|^2
\mathrm{Tr}(\mathbf{W})$ for any Hermitian PSD $\mathbf{W}$. -/
theorem sdrTrace_le_vecNormSq_mul_trace {M : ℕ} (h : Fin M → ℂ)
    {W : Matrix (Fin M) (Fin M) ℂ} (hW : W.PosSemidef) :
    sdrTrace h W ≤ vecNormSq h * W.trace.re := by
  have h1 : sdrTrace h W ≤ ∑ i : Fin M, ∑ j : Fin M,
      ‖h i‖ * ‖h j‖ * (Real.sqrt (W i i).re * Real.sqrt (W j j).re) := by
    unfold sdrTrace
    rw [trace_channelMat_mul_eq_quadForm]
    simp only [dotProduct, mulVec, Pi.star_apply, star_star, Finset.mul_sum, Complex.re_sum]
    apply Finset.sum_le_sum; intro i _
    apply Finset.sum_le_sum; intro j _
    have hre_le : (h i * (W i j * star (h j))).re ≤ ‖h i * (W i j * star (h j))‖ :=
      Complex.re_le_norm _
    have hnorm_eq : ‖h i * (W i j * star (h j))‖ = ‖h i‖ * ‖h j‖ * ‖W i j‖ := by
      simp only [norm_mul, norm_star]
      ring
    have hWij : ‖W i j‖ ≤ Real.sqrt (W i i).re * Real.sqrt (W j j).re := by
      rw [← Real.sqrt_mul (posSemidef_diag_nonneg hW i).1]
      exact Real.le_sqrt_of_sq_le (posSemidef_norm_entry_sq_le hW i j)
    calc (h i * (W i j * star (h j))).re
        ≤ ‖h i‖ * ‖h j‖ * ‖W i j‖ := hnorm_eq ▸ hre_le
      _ ≤ ‖h i‖ * ‖h j‖ * (Real.sqrt (W i i).re * Real.sqrt (W j j).re) := by gcongr
  have h2 : ∑ i : Fin M, ∑ j : Fin M,
      ‖h i‖ * ‖h j‖ * (Real.sqrt (W i i).re * Real.sqrt (W j j).re) =
      (∑ i : Fin M, ‖h i‖ * Real.sqrt (W i i).re) ^ 2 := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have h3 : (∑ i : Fin M, ‖h i‖ * Real.sqrt (W i i).re) ^ 2 ≤
      (∑ i : Fin M, ‖h i‖ ^ 2) * (∑ i : Fin M, (Real.sqrt (W i i).re) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖h i‖) (fun i => Real.sqrt (W i i).re)
  have h4 : ∑ i : Fin M, (Real.sqrt (W i i).re) ^ 2 = W.trace.re := by
    simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => Real.sq_sqrt (posSemidef_diag_nonneg hW i).1
  calc sdrTrace h W ≤ (∑ i : Fin M, ‖h i‖ * Real.sqrt (W i i).re) ^ 2 := h2 ▸ h1
    _ ≤ vecNormSq h * W.trace.re := by rw [vecNormSq_def, ← h4]; exact h3

/-- Rank of a nonzero outer product $\mathbf{w}\mathbf{w}^H$ is $1$. -/
theorem rank_precodingMat_eq_one {M : ℕ} {w : Fin M → ℂ} (hw : w ≠ 0) :
    (precodingMat w).rank = 1 := by
  have hle : (precodingMat w).rank ≤ 1 := by
    unfold Matrix.rank
    have hrange : LinearMap.range (precodingMat w).mulVecLin ≤ Submodule.span ℂ {w} := by
      rintro y ⟨x, rfl⟩
      have hx : (precodingMat w).mulVec x = (dotProduct (star w) x) • w := by
        ext i
        simp only [precodingMat, mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply,
          Pi.star_apply, smul_eq_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      change (precodingMat w).mulVec x ∈ Submodule.span ℂ {w}
      rw [hx]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    calc Module.finrank ℂ (LinearMap.range (precodingMat w).mulVecLin)
        ≤ Module.finrank ℂ (Submodule.span ℂ ({w} : Set (Fin M → ℂ))) :=
          Submodule.finrank_mono hrange
      _ = 1 := finrank_span_singleton hw
  have hne : precodingMat w ≠ 0 := by
    intro h0
    have htr := trace_precodingMat w
    rw [h0, Matrix.trace_zero] at htr
    have hnorm : vecNormSq w = 0 := Complex.ofReal_eq_zero.mp htr.symm
    exact hw ((vecNormSq_eq_zero_iff w).mp hnorm)
  have hpos : 0 < (precodingMat w).rank := by
    by_contra h0
    have hrank0 : (precodingMat w).rank = 0 := Nat.eq_zero_of_not_pos h0
    have hbot : LinearMap.range (precodingMat w).mulVecLin = ⊥ :=
      Submodule.finrank_eq_zero.mp hrank0
    apply hne
    ext i j
    have hj : (precodingMat w).mulVec (Pi.single j 1) ∈
        LinearMap.range (precodingMat w).mulVecLin := ⟨Pi.single j 1, rfl⟩
    rw [hbot, Submodule.mem_bot] at hj
    have := congr_fun hj i
    simpa [mulVec, Pi.single_apply] using this
  omega

/-- **Rank-one Hermitian PSD Factorization**: Every Hermitian PSD matrix $\mathbf{W}$ with
$\mathrm{rank}(\mathbf{W}) \le 1$ factors as $\mathbf{W} = \mathbf{w}\mathbf{w}^H$ for some
$\mathbf{w} \in \mathbb{C}^M$. -/
theorem exists_precodingMat_of_posSemidef_rank_le_one {M : ℕ} {W : Matrix (Fin M) (Fin M) ℂ}
    (hW : W.PosSemidef) (hrank : W.rank ≤ 1) :
    ∃ w : Fin M → ℂ, W = precodingMat w := by
  by_cases h0 : W = 0
  · refine ⟨0, ?_⟩
    subst h0
    ext i j; simp [precodingMat]
  · have hex_diag : ∃ j : Fin M, 0 < (W j j).re := by
      by_contra hall
      push Not at hall
      apply h0
      ext i j
      have hdi : (W i i).re = 0 := le_antisymm (hall i) (posSemidef_diag_nonneg hW i).1
      have hdj : (W j j).re = 0 := le_antisymm (hall j) (posSemidef_diag_nonneg hW j).1
      have hsq := posSemidef_norm_entry_sq_le hW i j
      rw [hdi, hdj, mul_zero] at hsq
      have hnorm0 : ‖W i j‖ = 0 := by nlinarith [norm_nonneg (W i j)]
      exact norm_eq_zero.mp hnorm0
    rcases hex_diag with ⟨j, hj_pos⟩
    let u : Fin M → ℂ := W.mulVec (Pi.single j 1)
    have hu_eq : ∀ i : Fin M, u i = W i j := by
      intro i; simp [u]
    have hu_ne : u ≠ 0 := by
      intro hu0
      have := congr_fun hu0 j
      rw [hu_eq j] at this
      have : (W j j).re = 0 := by rw [this]; simp
      linarith
    have hu_mem : u ∈ LinearMap.range W.mulVecLin := ⟨Pi.single j 1, rfl⟩
    have hspan_le : Submodule.span ℂ {u} ≤ LinearMap.range W.mulVecLin := by
      rw [Submodule.span_singleton_le_iff_mem]
      exact hu_mem
    have hfin_span : Module.finrank ℂ (Submodule.span ℂ ({u} : Set (Fin M → ℂ))) = 1 :=
      finrank_span_singleton hu_ne
    have hrange_eq : LinearMap.range W.mulVecLin = Submodule.span ℂ {u} :=
      (Submodule.eq_of_le_of_finrank_le hspan_le (by rw [hfin_span]; exact hrank)).symm
    let r : ℝ := Real.sqrt (W j j).re
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hj_pos
    let w : Fin M → ℂ := fun i => u i / (r : ℂ)
    refine ⟨w, ?_⟩
    have hWjj : W j j = ((W j j).re : ℂ) := Complex.ext rfl (posSemidef_diag_nonneg hW j).2
    have hcol : ∀ k : Fin M, ∃ c : ℂ, W.mulVec (Pi.single k 1) = c • u := by
      intro k
      have hk : W.mulVec (Pi.single k 1) ∈ Submodule.span ℂ {u} := by
        rw [← hrange_eq]; exact ⟨Pi.single k 1, rfl⟩
      rcases Submodule.mem_span_singleton.mp hk with ⟨c, hc⟩
      exact ⟨c, hc.symm⟩
    ext i k
    rcases hcol k with ⟨c, hc⟩
    have hci : W i k = c * u i := by
      have := congr_fun hc i
      simpa [mulVec, Pi.single_apply] using this
    have hcj : W j k = c * W j j := by
      have := congr_fun hc j
      simpa [mulVec, Pi.single_apply, hu_eq j] using this
    have hH : W j k = star (W k j) := by
      have := congr_fun (congr_fun hW.isHermitian.eq j) k
      simpa [Matrix.conjTranspose_apply] using this.symm
    have hr_sq : (r : ℂ) * (r : ℂ) = W j j := by
      rw [hWjj, ← Complex.ofReal_mul, Real.mul_self_sqrt (le_of_lt hj_pos)]
    have hWjj_ne : W j j ≠ 0 := by
      rw [hWjj]
      exact Complex.ofReal_ne_zero.mpr (ne_of_gt hj_pos)
    have hc_val : c = star (u k) / W j j := by
      rw [eq_div_iff hWjj_ne, ← hcj, hH, hu_eq k]
    rw [hci, hc_val, precodingMat_apply]
    simp only [w, star_div₀, Complex.star_def, Complex.conj_ofReal]
    have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr_pos)
    rw [← hr_sq]
    field_simp [hr_ne]

/-! ### Problem (OP:SDR1) and Equivalence with P1 (Section III-A1) -/

/-- Objective function of `(OP:SDR1)` and `P2(y_0)`:
$\frac{\bar{B}}{\log 2} \sum_{k=1}^K x_k$. -/
def objSDR {K : ℕ} (Bbar : ℝ) (x : Fin K → ℝ) : ℝ :=
  (Bbar / Real.log 2) * ∑ k : Fin K, x k

lemma objSDR_def {K : ℕ} (Bbar : ℝ) (x : Fin K → ℝ) :
    objSDR Bbar x = (Bbar / Real.log 2) * ∑ k : Fin K, x k := by rfl

/-- Feasibility for the semidefinite relaxation of `(OP:SDR1)` (without the rank-one
constraint): $\mathbf{W}_k \succeq 0$ plus constraints (eq:OP SDR1 c1)–(eq:OP SDR1 c3). -/
def IsFeasibleSDR1Relaxed {M K : ℕ} (Bbar σ_sq P_tot : ℝ) (η : Fin K → ℝ)
    (hA : Fin K → Fin M → ℂ) (W : Fin K → Matrix (Fin M) (Fin M) ℂ) (x : Fin K → ℝ) : Prop :=
  (∀ k : Fin K, (W k).PosSemidef) ∧
  (∀ k : Fin K, x k ≤ Real.log (1 + sdrTrace (hA k) (W k) /
    ((∑ i ∈ Finset.univ.erase k, sdrTrace (hA k) (W i)) + σ_sq))) ∧
  (∀ k : Fin K, η k * Real.log 2 / Bbar ≤ x k) ∧
  (∑ k : Fin K, (W k).trace.re ≤ P_tot)

lemma isFeasibleSDR1Relaxed_iff {M K : ℕ} (Bbar σ_sq P_tot : ℝ) (η : Fin K → ℝ)
    (hA : Fin K → Fin M → ℂ) (W : Fin K → Matrix (Fin M) (Fin M) ℂ) (x : Fin K → ℝ) :
    IsFeasibleSDR1Relaxed Bbar σ_sq P_tot η hA W x ↔
      (∀ k : Fin K, (W k).PosSemidef) ∧
      (∀ k : Fin K, x k ≤ Real.log (1 + sdrTrace (hA k) (W k) /
        ((∑ i ∈ Finset.univ.erase k, sdrTrace (hA k) (W i)) + σ_sq))) ∧
      (∀ k : Fin K, η k * Real.log 2 / Bbar ≤ x k) ∧
      (∑ k : Fin K, (W k).trace.re ≤ P_tot) := by rfl

/-- Exact feasibility for `(OP:SDR1)` (eqs. (6a)–(6c) plus $\mathrm{rank}(\mathbf{W}_k) = 1$). -/
def IsFeasibleSDR1 {M K : ℕ} (Bbar σ_sq P_tot : ℝ) (η : Fin K → ℝ)
    (hA : Fin K → Fin M → ℂ) (W : Fin K → Matrix (Fin M) (Fin M) ℂ) (x : Fin K → ℝ) : Prop :=
  IsFeasibleSDR1Relaxed Bbar σ_sq P_tot η hA W x ∧ ∀ k : Fin K, (W k).rank = 1

/-- Rank-$\le 1$ variant of `(OP:SDR1)` accommodating the edge case $\eta_k = 0$ where
$\mathbf{w}_k = 0$ is permitted. -/
def IsFeasibleSDR1RankLeOne {M K : ℕ} (Bbar σ_sq P_tot : ℝ) (η : Fin K → ℝ)
    (hA : Fin K → Fin M → ℂ) (W : Fin K → Matrix (Fin M) (Fin M) ℂ) (x : Fin K → ℝ) : Prop :=
  IsFeasibleSDR1Relaxed Bbar σ_sq P_tot η hA W x ∧ ∀ k : Fin K, (W k).rank ≤ 1

/-- Forward lift from `P1` to `(OP:SDR1)`: every feasible precoder `w` of `P1` maps to a feasible
point `(W, x)` of `(OP:SDR1)` with equal objective (and exact `rank = 1` when $\eta_k > 0$). -/
theorem feasibleP1_to_SDR1 {M K : ℕ} {Bbar σ_sq P_tot : ℝ}
    (hB : 0 < Bbar) {η : Fin K → ℝ} {hA w : Fin K → Fin M → ℂ}
    (hw : IsFeasibleP1 Bbar σ_sq P_tot η hA w) :
    let W : Fin K → Matrix (Fin M) (Fin M) ℂ := fun k => precodingMat (w k)
    let x : Fin K → ℝ := fun k => Real.log (1 + sinr hA w σ_sq k)
    IsFeasibleSDR1RankLeOne Bbar σ_sq P_tot η hA W x ∧
      objSDR Bbar x = effectiveSumRate Bbar hA w σ_sq ∧
      ((∀ k, 0 < η k) → IsFeasibleSDR1 Bbar σ_sq P_tot η hA W x) := by
  intro W x
  have hw' := (isFeasibleP1_iff Bbar σ_sq P_tot η hA w).mp hw
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsinr_eq : ∀ k : Fin K, sdrTrace (hA k) (W k) /
      ((∑ i ∈ Finset.univ.erase k, sdrTrace (hA k) (W i)) + σ_sq) = sinr hA w σ_sq k := by
    intro k
    rw [sinr_def, signalPower_def, interferencePlusNoise_def]
    simp [W, sdrTrace_precodingMat]
  have hrel : IsFeasibleSDR1Relaxed Bbar σ_sq P_tot η hA W x := by
    refine ⟨fun k => precodingMat_posSemidef (w k), ?_, ?_, ?_⟩
    · intro k
      rw [hsinr_eq k]
    · intro k
      have hqos := hw'.1 k
      rw [effectiveRate_def, Real.logb] at hqos
      rw [div_le_iff₀ hB]
      have hmul := mul_le_mul_of_nonneg_right hqos (le_of_lt hlog2_pos)
      have hEq : Bbar * (Real.log (1 + sinr hA w σ_sq k) / Real.log 2) * Real.log 2 =
          Bbar * Real.log (1 + sinr hA w σ_sq k) := by
        field_simp [ne_of_gt hlog2_pos]
      linarith
    · have htr : ∑ k : Fin K, (W k).trace.re = totalTransmitPower w := by
        rw [totalTransmitPower_def]
        simp [W, trace_precodingMat]
      rw [htr]
      exact hw'.2
  have hrank_le : ∀ k : Fin K, (W k).rank ≤ 1 := by
    intro k
    by_cases hwk : w k = 0
    · have hW0 : W k = 0 := by
        ext i j; simp [W, precodingMat, hwk]
      rw [hW0, Matrix.rank_zero]
      exact Nat.zero_le 1
    · rw [rank_precodingMat_eq_one hwk]
  have hobj : objSDR Bbar x = effectiveSumRate Bbar hA w σ_sq := by
    rw [objSDR_def, effectiveSumRate_eq_mul_sum]
    simp only [x, Real.logb, ← Finset.sum_div]
    ring
  refine ⟨⟨hrel, hrank_le⟩, hobj, ?_⟩
  intro hη_pos
  refine ⟨hrel, fun k => ?_⟩
  apply rank_precodingMat_eq_one
  intro hwk
  have hqos := hw'.1 k
  have hrate0 : effectiveRate Bbar hA w σ_sq k = 0 := by
    rw [effectiveRate_def, sinr_def, signalPower_def, channelProj_def, hwk]
    simp
  linarith [hη_pos k]

/-- Backward extraction from `(OP:SDR1)` to `P1`: any feasible rank-$\le 1$ point `(W, x)`
extracts a feasible precoder `w` of `P1` with objective at least `objSDR Bbar x`. -/
theorem feasibleSDR1_to_P1 {M K : ℕ} {Bbar σ_sq P_tot : ℝ}
    (hB : 0 < Bbar) {η : Fin K → ℝ} {hA : Fin K → Fin M → ℂ}
    {W : Fin K → Matrix (Fin M) (Fin M) ℂ} {x : Fin K → ℝ}
    (hWx : IsFeasibleSDR1RankLeOne Bbar σ_sq P_tot η hA W x) :
    ∃ w : Fin K → Fin M → ℂ,
      (∀ k, W k = precodingMat (w k)) ∧
      IsFeasibleP1 Bbar σ_sq P_tot η hA w ∧
      objSDR Bbar x ≤ effectiveSumRate Bbar hA w σ_sq := by
  have hfact : ∀ k : Fin K, ∃ w : Fin M → ℂ, W k = precodingMat w :=
    fun k => exists_precodingMat_of_posSemidef_rank_le_one (hWx.1.1 k) (hWx.2 k)
  choose w hw using hfact
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsinr_eq : ∀ k : Fin K, sdrTrace (hA k) (W k) /
      ((∑ i ∈ Finset.univ.erase k, sdrTrace (hA k) (W i)) + σ_sq) = sinr hA w σ_sq k := by
    intro k
    rw [sinr_def, signalPower_def, interferencePlusNoise_def]
    simp [hw, sdrTrace_precodingMat]
  have hx_le : ∀ k : Fin K, x k ≤ Real.log (1 + sinr hA w σ_sq k) := by
    intro k
    have hc := hWx.1.2.1 k
    rwa [hsinr_eq k] at hc
  refine ⟨w, hw, (isFeasibleP1_iff Bbar σ_sq P_tot η hA w).mpr ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · intro k
      have hxk := hWx.1.2.2.1 k
      have hle : η k * Real.log 2 / Bbar ≤ Real.log (1 + sinr hA w σ_sq k) :=
        hxk.trans (hx_le k)
      rw [effectiveRate_def, Real.logb]
      rw [div_le_iff₀ hB] at hle
      have hdiv := div_le_div_of_nonneg_right hle (le_of_lt hlog2_pos)
      have hL : η k * Real.log 2 / Real.log 2 = η k := by field_simp [ne_of_gt hlog2_pos]
      have hR : Real.log (1 + sinr hA w σ_sq k) * Bbar / Real.log 2 =
          Bbar * (Real.log (1 + sinr hA w σ_sq k) / Real.log 2) := by ring
      linarith
    · have htr : totalTransmitPower w = ∑ k : Fin K, (W k).trace.re := by
        rw [totalTransmitPower_def]
        simp [hw, trace_precodingMat]
      rw [htr]
      exact hWx.1.2.2.2
  · rw [objSDR_def, effectiveSumRate_eq_mul_sum]
    have hsum : ∑ k : Fin K, x k ≤ ∑ k : Fin K, Real.log (1 + sinr hA w σ_sq k) :=
      Finset.sum_le_sum fun k _ => hx_le k
    have hfac : 0 ≤ Bbar / Real.log 2 := div_nonneg (le_of_lt hB) (le_of_lt hlog2_pos)
    have hmul := mul_le_mul_of_nonneg_left hsum hfac
    have hR : Bbar / Real.log 2 * ∑ k : Fin K, Real.log (1 + sinr hA w σ_sq k) =
        Bbar * ∑ k : Fin K, Real.logb 2 (1 + sinr hA w σ_sq k) := by
      simp only [Real.logb, ← Finset.sum_div]
      ring
    linarith

/-- **Equivalence between `(OP:SDR1)` and `P1` (Section III-A1)**: When $\bar{B} > 0$,
$\sigma^2 > 0$, and $\eta_k > 0$, Problem `(OP:SDR1)` and Problem `P1` have identical optimal
values (`sSup`). -/
theorem optVal_SDR1_eq_optValP1 {M K : ℕ} {Bbar σ_sq P_tot : ℝ}
    (hB : 0 < Bbar) (hσ : 0 < σ_sq) {η : Fin K → ℝ} (hη : ∀ k, 0 < η k)
    (hA : Fin K → Fin M → ℂ)
    (hfeas : ∃ w, IsFeasibleP1 Bbar σ_sq P_tot η hA w) :
    sSup {r : ℝ | ∃ W x, IsFeasibleSDR1 Bbar σ_sq P_tot η hA W x ∧ r = objSDR Bbar x} =
      optValP1 Bbar σ_sq P_tot η hA := by
  rw [optValP1_def]
  let S_sdr : Set ℝ :=
    {r : ℝ | ∃ W x, IsFeasibleSDR1 Bbar σ_sq P_tot η hA W x ∧ r = objSDR Bbar x}
  let S_p1 : Set ℝ :=
    {r : ℝ | ∃ w, IsFeasibleP1 Bbar σ_sq P_tot η hA w ∧ r = effectiveSumRate Bbar hA w σ_sq}
  have hSp1_ne : S_p1.Nonempty := by
    rcases hfeas with ⟨w, hw⟩
    exact ⟨effectiveSumRate Bbar hA w σ_sq, w, hw, rfl⟩
  have hSsdr_ne : S_sdr.Nonempty := by
    rcases hfeas with ⟨w, hw⟩
    obtain ⟨_, _, hsdr⟩ := feasibleP1_to_SDR1 hB hw
    exact ⟨objSDR Bbar (fun k => Real.log (1 + sinr hA w σ_sq k)),
      fun k => precodingMat (w k), fun k => Real.log (1 + sinr hA w σ_sq k), hsdr hη, rfl⟩
  have hSp1_bdd : BddAbove S_p1 := by
    refine ⟨p1SumRateUpperBound Bbar σ_sq P_tot hA, ?_⟩
    rintro r ⟨w, hw, rfl⟩
    exact effectiveSumRate_le_upperBound (le_of_lt hB) hσ hw
  have hSsdr_bdd : BddAbove S_sdr := by
    refine ⟨p1SumRateUpperBound Bbar σ_sq P_tot hA, ?_⟩
    rintro r ⟨W, x, hWx, rfl⟩
    have hle : IsFeasibleSDR1RankLeOne Bbar σ_sq P_tot η hA W x :=
      ⟨hWx.1, fun k => le_of_eq (hWx.2 k)⟩
    rcases feasibleSDR1_to_P1 hB hle with ⟨w, _, hw, hobj⟩
    exact hobj.trans (effectiveSumRate_le_upperBound (le_of_lt hB) hσ hw)
  apply le_antisymm
  · refine csSup_le hSsdr_ne ?_
    rintro r ⟨W, x, hWx, rfl⟩
    have hle : IsFeasibleSDR1RankLeOne Bbar σ_sq P_tot η hA W x :=
      ⟨hWx.1, fun k => le_of_eq (hWx.2 k)⟩
    rcases feasibleSDR1_to_P1 hB hle with ⟨w, _, hw, hobj⟩
    exact hobj.trans (le_csSup hSp1_bdd ⟨w, hw, rfl⟩)
  · refine csSup_le hSp1_ne ?_
    rintro r ⟨w, hw, rfl⟩
    obtain ⟨_, hobj, hsdr⟩ := feasibleP1_to_SDR1 hB hw
    rw [← hobj]
    exact le_csSup hSsdr_bdd ⟨fun k => precodingMat (w k),
      fun k => Real.log (1 + sinr hA w σ_sq k), hsdr hη, rfl⟩

/-! ### Slack Reformulation (eq:app1)–(eq:app2) and Inner Approximation P2(y_0) -/

/-- First-order Taylor approximation of $e^y$ at $a$: $f(y; a) = e^a(y - a + 1)$
(Section III-A1 and Appendix A). -/
def expTangent (a y : ℝ) : ℝ :=
  Real.exp a * (y - a + 1)

lemma expTangent_def (a y : ℝ) : expTangent a y = Real.exp a * (y - a + 1) := by rfl

@[simp]
lemma expTangent_self (a : ℝ) : expTangent a a = Real.exp a := by
  simp [expTangent]

/-- First-order lower bound $e^a(y - a + 1) \le e^y$ for all $a, y \in \mathbb{R}$
(Section III-A1, p. 4). -/
theorem expTangent_le_exp (a y : ℝ) : expTangent a y ≤ Real.exp y := by
  unfold expTangent
  have h := Real.add_one_le_exp (y - a)
  have hmul := mul_le_mul_of_nonneg_left h (le_of_lt (Real.exp_pos a))
  rw [← Real.exp_add] at hmul
  simpa [add_sub_cancel] using hmul

/-- Strict first-order lower bound $e^a(y - a + 1) < e^y$ whenever $y \neq a$. -/
theorem expTangent_lt_exp_of_ne {a y : ℝ} (h : y ≠ a) : expTangent a y < Real.exp y := by
  unfold expTangent
  have hne : y - a ≠ 0 := sub_ne_zero.mpr h
  have hlt := Real.add_one_lt_exp hne
  have hmul := mul_lt_mul_of_pos_left hlt (Real.exp_pos a)
  rw [← Real.exp_add] at hmul
  simpa [add_sub_cancel] using hmul

/-- Slack-variable reformulation of the SDR of `(OP:SDR1)` with constraints (eq:app1) and
(eq:app2). -/
def IsFeasibleSDR1Slack {M K : ℕ} (Bbar σ_sq P_tot : ℝ) (η : Fin K → ℝ)
    (hA : Fin K → Fin M → ℂ)
    (W : Fin K → Matrix (Fin M) (Fin M) ℂ) (x y : Fin K → ℝ) : Prop :=
  (∀ k : Fin K, (W k).PosSemidef) ∧
  (∀ k : Fin K, x k + y k ≤ Real.log (σ_sq + ∑ i : Fin K, sdrTrace (hA k) (W i))) ∧
  (∀ k : Fin K, σ_sq + ∑ i ∈ Finset.univ.erase k, sdrTrace (hA k) (W i) ≤ Real.exp (y k)) ∧
  (∀ k : Fin K, η k * Real.log 2 / Bbar ≤ x k) ∧
  (∑ k : Fin K, (W k).trace.re ≤ P_tot)

/-- Exact equivalence between the SDR of `(OP:SDR1)` and the slack-variable reformulation
(eq:app1)–(eq:app2). -/
theorem isFeasibleSDR1Relaxed_iff_exists_slack {M K : ℕ} {Bbar σ_sq P_tot : ℝ} (hσ : 0 < σ_sq)
    {η : Fin K → ℝ} {hA : Fin K → Fin M → ℂ}
    {W : Fin K → Matrix (Fin M) (Fin M) ℂ} {x : Fin K → ℝ} :
    IsFeasibleSDR1Relaxed Bbar σ_sq P_tot η hA W x ↔
      ∃ y : Fin K → ℝ, IsFeasibleSDR1Slack Bbar σ_sq P_tot η hA W x y := by
  have hden_pos : ∀ (hW : ∀ k, (W k).PosSemidef) (k : Fin K),
      0 < σ_sq + ∑ i ∈ Finset.univ.erase k, sdrTrace (hA k) (W i) := by
    intro hW k
    have hnn : 0 ≤ ∑ i ∈ Finset.univ.erase k, sdrTrace (hA k) (W i) :=
      Finset.sum_nonneg fun i _ => sdrTrace_nonneg (hA k) (hW i)
    linarith
  have hratio : ∀ (hW : ∀ k, (W k).PosSemidef) (k : Fin K),
      1 + sdrTrace (hA k) (W k) /
          ((∑ i ∈ Finset.univ.erase k, sdrTrace (hA k) (W i)) + σ_sq) =
        (σ_sq + ∑ i : Fin K, sdrTrace (hA k) (W i)) /
          (σ_sq + ∑ i ∈ Finset.univ.erase k, sdrTrace (hA k) (W i)) := by
    intro hW k
    have hd : σ_sq + ∑ i ∈ Finset.univ.erase k, sdrTrace (hA k) (W i) ≠ 0 :=
      ne_of_gt (hden_pos hW k)
    have hsplit : ∑ i : Fin K, sdrTrace (hA k) (W i) =
        sdrTrace (hA k) (W k) + ∑ i ∈ Finset.univ.erase k, sdrTrace (hA k) (W i) :=
      (Finset.add_sum_erase Finset.univ (fun i => sdrTrace (hA k) (W i)) (Finset.mem_univ k)).symm
    rw [hsplit, add_comm (∑ i ∈ Finset.univ.erase k, sdrTrace (hA k) (W i)) σ_sq]
    field_simp [hd]
    ring
  constructor
  · intro h
    refine ⟨fun k => Real.log (σ_sq + ∑ i ∈ Finset.univ.erase k, sdrTrace (hA k) (W i)),
      h.1, ?_, ?_, h.2.2.1, h.2.2.2⟩
    · intro k
      have hd := hden_pos h.1 k
      have hn : 0 < σ_sq + ∑ i : Fin K, sdrTrace (hA k) (W i) := by
        have hnn : 0 ≤ ∑ i : Fin K, sdrTrace (hA k) (W i) :=
          Finset.sum_nonneg fun i _ => sdrTrace_nonneg (hA k) (h.1 i)
        linarith
      have hc1 := h.2.1 k
      rw [hratio h.1 k, Real.log_div (ne_of_gt hn) (ne_of_gt hd)] at hc1
      linarith
    · intro k
      rw [Real.exp_log (hden_pos h.1 k)]
  · rintro ⟨y, hW, happ1, happ2, hc2, hc3⟩
    refine ⟨hW, ?_, hc2, hc3⟩
    intro k
    have hd := hden_pos hW k
    have hn : 0 < σ_sq + ∑ i : Fin K, sdrTrace (hA k) (W i) := by
      have hnn : 0 ≤ ∑ i : Fin K, sdrTrace (hA k) (W i) :=
        Finset.sum_nonneg fun i _ => sdrTrace_nonneg (hA k) (hW i)
      linarith
    rw [hratio hW k, Real.log_div (ne_of_gt hn) (ne_of_gt hd)]
    have hlogy : Real.log (σ_sq + ∑ i ∈ Finset.univ.erase k, sdrTrace (hA k) (W i)) ≤ y k := by
      rw [← Real.log_exp (y k)]
      exact Real.log_le_log hd (happ2 k)
    linarith [happ1 k]

/-- Feasibility for the SDR of the inner-approximation problem `P2(y_0)`
(eq:OP:SDR1 app, constraints (eq:OP SDR1 c2), (eq:OP SDR1 c3), (eq:app1), and
(eq:OP SDR1 app c1), dropping the rank-one constraint). -/
def IsFeasibleP2SDR {M K : ℕ} (Bbar σ_sq P_tot : ℝ) (η : Fin K → ℝ)
    (hA : Fin K → Fin M → ℂ) (y₀ : Fin K → ℝ)
    (W : Fin K → Matrix (Fin M) (Fin M) ℂ) (x y : Fin K → ℝ) : Prop :=
  (∀ k : Fin K, (W k).PosSemidef) ∧
  (∀ k : Fin K, η k * Real.log 2 / Bbar ≤ x k) ∧
  (∑ k : Fin K, (W k).trace.re ≤ P_tot) ∧
  (∀ k : Fin K, x k + y k ≤ Real.log (σ_sq + ∑ i : Fin K, sdrTrace (hA k) (W i))) ∧
  (∀ k : Fin K, σ_sq + ∑ i ∈ Finset.univ.erase k, sdrTrace (hA k) (W i) ≤
    expTangent (y₀ k) (y k))

lemma isFeasibleP2SDR_iff {M K : ℕ} (Bbar σ_sq P_tot : ℝ) (η : Fin K → ℝ)
    (hA : Fin K → Fin M → ℂ) (y₀ : Fin K → ℝ)
    (W : Fin K → Matrix (Fin M) (Fin M) ℂ) (x y : Fin K → ℝ) :
    IsFeasibleP2SDR Bbar σ_sq P_tot η hA y₀ W x y ↔
      (∀ k : Fin K, (W k).PosSemidef) ∧
      (∀ k : Fin K, η k * Real.log 2 / Bbar ≤ x k) ∧
      (∑ k : Fin K, (W k).trace.re ≤ P_tot) ∧
      (∀ k : Fin K, x k + y k ≤ Real.log (σ_sq + ∑ i : Fin K, sdrTrace (hA k) (W i))) ∧
      (∀ k : Fin K, σ_sq + ∑ i ∈ Finset.univ.erase k, sdrTrace (hA k) (W i) ≤
        expTangent (y₀ k) (y k)) := by rfl

/-- **Suboptimality / Safe Inner Approximation (Section III-A1, p. 4)**: Every feasible point of
the SDR of `P2(y_0)` is feasible for the slack reformulation and hence for the SDR of
`(OP:SDR1)`. -/
theorem feasibleP2SDR_imp_feasibleSDR1Relaxed {M K : ℕ} {Bbar σ_sq P_tot : ℝ} (hσ : 0 < σ_sq)
    {η : Fin K → ℝ} {hA : Fin K → Fin M → ℂ} {y₀ : Fin K → ℝ}
    {W : Fin K → Matrix (Fin M) (Fin M) ℂ} {x y : Fin K → ℝ}
    (h : IsFeasibleP2SDR Bbar σ_sq P_tot η hA y₀ W x y) :
    IsFeasibleSDR1Relaxed Bbar σ_sq P_tot η hA W x := by
  rw [isFeasibleSDR1Relaxed_iff_exists_slack hσ]
  exact ⟨y, h.1, h.2.2.2.1, fun k => (h.2.2.2.2 k).trans (expTangent_le_exp (y₀ k) (y k)),
    h.2.1, h.2.2.1⟩

/-- **Convexity of the SDR of `P2(y_0)` (Section III-A1, p. 4)**: For any fixed $\mathbf{y}_0$
and $\sigma^2 > 0$, the feasible set of the SDR of `P2(y_0)` is convex in $(\mathbf{W},
\mathbf{x}, \mathbf{y})$. -/
theorem convex_feasibleP2SDR {M K : ℕ} {Bbar σ_sq P_tot : ℝ} (hσ : 0 < σ_sq)
    (η : Fin K → ℝ) (hA : Fin K → Fin M → ℂ) (y₀ : Fin K → ℝ) :
    Convex ℝ {p : (Fin K → Matrix (Fin M) (Fin M) ℂ) × (Fin K → ℝ) × (Fin K → ℝ) |
      IsFeasibleP2SDR Bbar σ_sq P_tot η hA y₀ p.1 p.2.1 p.2.2} := by
  rintro ⟨W₁, x₁, y₁⟩ hp ⟨W₂, x₂, y₂⟩ hq a b ha hb hab
  change IsFeasibleP2SDR Bbar σ_sq P_tot η hA y₀ W₁ x₁ y₁ at hp
  change IsFeasibleP2SDR Bbar σ_sq P_tot η hA y₀ W₂ x₂ y₂ at hq
  change IsFeasibleP2SDR Bbar σ_sq P_tot η hA y₀ (a • W₁ + b • W₂) (a • x₁ + b • x₂)
    (a • y₁ + b • y₂)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k
    exact (posSemidef_real_smul ha (hp.1 k)).add (posSemidef_real_smul hb (hq.1 k))
  · intro k
    have h1 := hp.2.1 k
    have h2 := hq.2.1 k
    change η k * Real.log 2 / Bbar ≤ a * x₁ k + b * x₂ k
    calc η k * Real.log 2 / Bbar = (a + b) * (η k * Real.log 2 / Bbar) := by rw [hab, one_mul]
      _ ≤ a * x₁ k + b * x₂ k := by nlinarith
  · have htr : ∑ k : Fin K, ((a • W₁ + b • W₂) k).trace.re =
        a * (∑ k : Fin K, (W₁ k).trace.re) + b * (∑ k : Fin K, (W₂ k).trace.re) := by
      simp only [Pi.add_apply, Pi.smul_apply, Matrix.trace_add, Complex.add_re,
        real_smul_trace_re, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [htr]
    have h1 := hp.2.2.1
    have h2 := hq.2.2.1
    calc a * ∑ k : Fin K, (W₁ k).trace.re + b * ∑ k : Fin K, (W₂ k).trace.re
        ≤ (a + b) * P_tot := by nlinarith
      _ = P_tot := by rw [hab, one_mul]
  · intro k
    have hpos₁ : 0 < σ_sq + ∑ i : Fin K, sdrTrace (hA k) (W₁ i) := by
      have : 0 ≤ ∑ i : Fin K, sdrTrace (hA k) (W₁ i) :=
        Finset.sum_nonneg fun i _ => sdrTrace_nonneg (hA k) (hp.1 i)
      linarith
    have hpos₂ : 0 < σ_sq + ∑ i : Fin K, sdrTrace (hA k) (W₂ i) := by
      have : 0 ≤ ∑ i : Fin K, sdrTrace (hA k) (W₂ i) :=
        Finset.sum_nonneg fun i _ => sdrTrace_nonneg (hA k) (hq.1 i)
      linarith
    have hlin : σ_sq + ∑ i : Fin K, sdrTrace (hA k) ((a • W₁ + b • W₂) i) =
        a * (σ_sq + ∑ i : Fin K, sdrTrace (hA k) (W₁ i)) +
        b * (σ_sq + ∑ i : Fin K, sdrTrace (hA k) (W₂ i)) := by
      simp only [Pi.add_apply, Pi.smul_apply, sdrTrace_add, sdrTrace_smul,
        Finset.sum_add_distrib, ← Finset.mul_sum]
      calc σ_sq + (a * ∑ i : Fin K, sdrTrace (hA k) (W₁ i) +
              b * ∑ i : Fin K, sdrTrace (hA k) (W₂ i))
          = (a + b) * σ_sq + a * ∑ i : Fin K, sdrTrace (hA k) (W₁ i) +
              b * ∑ i : Fin K, sdrTrace (hA k) (W₂ i) := by rw [hab]; ring
        _ = a * (σ_sq + ∑ i : Fin K, sdrTrace (hA k) (W₁ i)) +
              b * (σ_sq + ∑ i : Fin K, sdrTrace (hA k) (W₂ i)) := by ring
    rw [hlin]
    have hlog := strictConcaveOn_log_Ioi.concaveOn.2 hpos₁ hpos₂ ha hb hab
    simp only [smul_eq_mul] at hlog
    change a * x₁ k + b * x₂ k + (a * y₁ k + b * y₂ k) ≤ _
    have h1 := hp.2.2.2.1 k
    have h2 := hq.2.2.2.1 k
    nlinarith
  · intro k
    have hlin : σ_sq + ∑ i ∈ Finset.univ.erase k, sdrTrace (hA k) ((a • W₁ + b • W₂) i) =
        a * (σ_sq + ∑ i ∈ Finset.univ.erase k, sdrTrace (hA k) (W₁ i)) +
        b * (σ_sq + ∑ i ∈ Finset.univ.erase k, sdrTrace (hA k) (W₂ i)) := by
      simp only [Pi.add_apply, Pi.smul_apply, sdrTrace_add, sdrTrace_smul,
        Finset.sum_add_distrib, ← Finset.mul_sum]
      calc σ_sq + (a * ∑ i ∈ Finset.univ.erase k, sdrTrace (hA k) (W₁ i) +
              b * ∑ i ∈ Finset.univ.erase k, sdrTrace (hA k) (W₂ i))
          = (a + b) * σ_sq + a * ∑ i ∈ Finset.univ.erase k, sdrTrace (hA k) (W₁ i) +
              b * ∑ i ∈ Finset.univ.erase k, sdrTrace (hA k) (W₂ i) := by rw [hab]; ring
        _ = a * (σ_sq + ∑ i ∈ Finset.univ.erase k, sdrTrace (hA k) (W₁ i)) +
              b * (σ_sq + ∑ i ∈ Finset.univ.erase k, sdrTrace (hA k) (W₂ i)) := by ring
    have hrhs : expTangent (y₀ k) ((a • y₁ + b • y₂) k) =
        a * expTangent (y₀ k) (y₁ k) + b * expTangent (y₀ k) (y₂ k) := by
      unfold expTangent
      change Real.exp (y₀ k) * (a * y₁ k + b * y₂ k - y₀ k + 1) =
        a * (Real.exp (y₀ k) * (y₁ k - y₀ k + 1)) +
        b * (Real.exp (y₀ k) * (y₂ k - y₀ k + 1))
      calc Real.exp (y₀ k) * (a * y₁ k + b * y₂ k - y₀ k + 1)
          = Real.exp (y₀ k) * (a * y₁ k + b * y₂ k - (a + b) * y₀ k + (a + b)) := by
              rw [hab]; ring
        _ = a * (Real.exp (y₀ k) * (y₁ k - y₀ k + 1)) +
              b * (Real.exp (y₀ k) * (y₂ k - y₀ k + 1)) := by ring
    rw [hlin, hrhs]
    nlinarith [hp.2.2.2.2 k, hq.2.2.2.2 k]

/-! ### Compactness of `P2(y_0)` and Existence of Global Maximizers -/

private lemma isClosed_posSemidef (M : ℕ) :
    IsClosed {W : Matrix (Fin M) (Fin M) ℂ | W.PosSemidef} := by
  have heq : {W : Matrix (Fin M) (Fin M) ℂ | W.PosSemidef} =
      (⋂ (i : Fin M) (j : Fin M), {W : Matrix (Fin M) (Fin M) ℂ | star (W j i) = W i j}) ∩
      (⋂ v : Fin M → ℂ, {W : Matrix (Fin M) (Fin M) ℂ |
        0 ≤ (dotProduct (star v) (W.mulVec v)).re ∧
        (dotProduct (star v) (W.mulVec v)).im = 0}) := by
    ext W
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
      Matrix.posSemidef_iff_dotProduct_mulVec]
    constructor
    · rintro ⟨hH, hnn⟩
      refine ⟨fun i j => ?_, fun v => ?_⟩
      · have := congr_fun (congr_fun hH.eq i) j
        simpa [Matrix.conjTranspose_apply] using this
      · have hv := Complex.le_def.mp (hnn v)
        exact ⟨hv.1, hv.2.symm⟩
    · rintro ⟨hH, hnn⟩
      refine ⟨?_, fun v => ?_⟩
      · ext i j
        simpa [Matrix.conjTranspose_apply] using hH i j
      · exact Complex.le_def.mpr ⟨(hnn v).1, (hnn v).2.symm⟩
  rw [heq]
  refine IsClosed.inter (isClosed_iInter fun i => isClosed_iInter fun j => ?_)
    (isClosed_iInter fun v => ?_)
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  · have hcont : Continuous (fun W : Matrix (Fin M) (Fin M) ℂ =>
        dotProduct (star v) (W.mulVec v)) := by
      unfold dotProduct mulVec
      fun_prop
    exact (isClosed_le continuous_const (Complex.continuous_re.comp hcont)).inter
      (isClosed_eq (Complex.continuous_im.comp hcont) continuous_const)

/-- Compactness of the feasible set of the SDR of `P2(y_0)` for $\sigma^2 > 0$. -/
theorem isCompact_feasibleP2SDR {M K : ℕ} {Bbar σ_sq P_tot : ℝ}
    (hσ : 0 < σ_sq) (η : Fin K → ℝ)
    (hA : Fin K → Fin M → ℂ) (y₀ : Fin K → ℝ) :
    IsCompact {p : (Fin K → Matrix (Fin M) (Fin M) ℂ) × (Fin K → ℝ) × (Fin K → ℝ) |
      IsFeasibleP2SDR Bbar σ_sq P_tot η hA y₀ p.1 p.2.1 p.2.2} := by
  let S := {p : (Fin K → Matrix (Fin M) (Fin M) ℂ) × (Fin K → ℝ) × (Fin K → ℝ) |
    IsFeasibleP2SDR Bbar σ_sq P_tot η hA y₀ p.1 p.2.1 p.2.2}
  have hcont_tr : ∀ k : Fin K,
      Continuous (fun W : Fin K → Matrix (Fin M) (Fin M) ℂ => (W k).trace.re) := by
    intro k; unfold Matrix.trace Matrix.diag; fun_prop
  have hcont_sdr : ∀ (k i : Fin K),
      Continuous (fun W : Fin K → Matrix (Fin M) (Fin M) ℂ => sdrTrace (hA k) (W i)) := by
    intro k i
    have : (fun W : Fin K → Matrix (Fin M) (Fin M) ℂ => sdrTrace (hA k) (W i)) =
        fun W => (dotProduct (star (star (hA k))) ((W i).mulVec (star (hA k)))).re := by
      ext W; unfold sdrTrace; rw [trace_channelMat_mul_eq_quadForm]
    rw [this]; unfold dotProduct mulVec; fun_prop
  have hclosed : IsClosed S := by
    have hS_eq : S =
        (⋂ k : Fin K, (fun p : (Fin K → Matrix (Fin M) (Fin M) ℂ) × (Fin K → ℝ) × (Fin K → ℝ) =>
          p.1 k) ⁻¹' {W | W.PosSemidef}) ∩
        (⋂ k : Fin K, {p | η k * Real.log 2 / Bbar ≤ p.2.1 k}) ∩
        {p | ∑ k : Fin K, (p.1 k).trace.re ≤ P_tot} ∩
        (⋂ k : Fin K, {p | Real.exp (p.2.1 k + p.2.2 k) ≤
          σ_sq + ∑ i : Fin K, sdrTrace (hA k) (p.1 i)}) ∩
        (⋂ k : Fin K, {p | σ_sq + ∑ i ∈ Finset.univ.erase k, sdrTrace (hA k) (p.1 i) ≤
          expTangent (y₀ k) (p.2.2 k)}) := by
      ext ⟨W, x, y⟩
      simp only [S, IsFeasibleP2SDR, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
        Set.mem_preimage]
      constructor
      · rintro ⟨h1, h2, h3, h4, h5⟩
        refine ⟨⟨⟨⟨h1, h2⟩, h3⟩, fun k => ?_⟩, h5⟩
        have hpos : 0 < σ_sq + ∑ i : Fin K, sdrTrace (hA k) (W i) := by
          have : 0 ≤ ∑ i : Fin K, sdrTrace (hA k) (W i) :=
            Finset.sum_nonneg fun i _ => sdrTrace_nonneg (hA k) (h1 i)
          linarith
        exact (Real.le_log_iff_exp_le hpos).mp (h4 k)
      · rintro ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
        refine ⟨h1, h2, h3, fun k => ?_, h5⟩
        have hpos : 0 < σ_sq + ∑ i : Fin K, sdrTrace (hA k) (W i) := by
          have : 0 ≤ ∑ i : Fin K, sdrTrace (hA k) (W i) :=
            Finset.sum_nonneg fun i _ => sdrTrace_nonneg (hA k) (h1 i)
          linarith
        exact (Real.le_log_iff_exp_le hpos).mpr (h4 k)
    rw [hS_eq]
    have hcont_sdr_p : ∀ (k i : Fin K),
        Continuous (fun p : (Fin K → Matrix (Fin M) (Fin M) ℂ) × (Fin K → ℝ) × (Fin K → ℝ) =>
          sdrTrace (hA k) (p.1 i)) := fun k i => (hcont_sdr k i).comp continuous_fst
    refine IsClosed.inter (IsClosed.inter (IsClosed.inter (IsClosed.inter ?_ ?_) ?_) ?_) ?_
    · exact isClosed_iInter fun k => (isClosed_posSemidef M).preimage (by fun_prop)
    · exact isClosed_iInter fun k => isClosed_le continuous_const (by fun_prop)
    · exact isClosed_le (by fun_prop) continuous_const
    · exact isClosed_iInter fun k => isClosed_le (by fun_prop) (by fun_prop)
    · exact isClosed_iInter fun k => isClosed_le (by fun_prop) (by unfold expTangent; fun_prop)
  let xMin : Fin K → ℝ := fun k => η k * Real.log 2 / Bbar
  let yMin : Fin K → ℝ := fun k => y₀ k - 1 + Real.exp (-(y₀ k)) * σ_sq
  let uMax : Fin K → ℝ := fun k => Real.log (σ_sq + P_tot * vecNormSq (hA k))
  let WBox : Set (Fin K → Matrix (Fin M) (Fin M) ℂ) :=
    Set.univ.pi fun _ => Set.univ.pi fun _ => Set.univ.pi fun _ => Metric.closedBall (0 : ℂ) P_tot
  let XBox : Set (Fin K → ℝ) := Set.univ.pi fun k => Set.Icc (xMin k) (uMax k - yMin k)
  let YBox : Set (Fin K → ℝ) := Set.univ.pi fun k => Set.Icc (yMin k) (uMax k - xMin k)
  have hcomp_box : IsCompact (WBox ×ˢ (XBox ×ˢ YBox)) := by
    have hW : IsCompact WBox :=
      isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_univ_pi fun _ =>
        isCompact_closedBall _ _
    have hX : IsCompact XBox := isCompact_univ_pi fun _ => isCompact_Icc
    have hY : IsCompact YBox := isCompact_univ_pi fun _ => isCompact_Icc
    exact hW.prod (hX.prod hY)
  have hsub : S ⊆ WBox ×ˢ (XBox ×ˢ YBox) := by
    rintro ⟨W, x, y⟩ hp
    change IsFeasibleP2SDR Bbar σ_sq P_tot η hA y₀ W x y at hp
    have hW_tr : ∀ k : Fin K, (W k).trace.re ≤ P_tot := fun k =>
      (Finset.single_le_sum (fun j _ => posSemidef_trace_re_nonneg (hp.1 j))
        (Finset.mem_univ k)).trans hp.2.2.1
    have hy_ge : ∀ k : Fin K, yMin k ≤ y k := by
      intro k
      have hc := hp.2.2.2.2 k
      have hnn : 0 ≤ ∑ i ∈ Finset.univ.erase k, sdrTrace (hA k) (W i) :=
        Finset.sum_nonneg fun i _ => sdrTrace_nonneg (hA k) (hp.1 i)
      have h1 : σ_sq ≤ Real.exp (y₀ k) * (y k - y₀ k + 1) := by
        unfold expTangent at hc; linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt (Real.exp_pos (-(y₀ k))))
      have hcancel : Real.exp (-(y₀ k)) * (Real.exp (y₀ k) * (y k - y₀ k + 1)) =
          y k - y₀ k + 1 := by
        rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
      rw [hcancel] at h2
      simp only [yMin]
      linarith
    have hxy_le : ∀ k : Fin K, x k + y k ≤ uMax k := by
      intro k
      have hc := hp.2.2.2.1 k
      have hsum_le : ∑ i : Fin K, sdrTrace (hA k) (W i) ≤ P_tot * vecNormSq (hA k) := by
        calc ∑ i : Fin K, sdrTrace (hA k) (W i)
            ≤ ∑ i : Fin K, vecNormSq (hA k) * (W i).trace.re :=
              Finset.sum_le_sum fun i _ => sdrTrace_le_vecNormSq_mul_trace (hA k) (hp.1 i)
          _ = vecNormSq (hA k) * ∑ i : Fin K, (W i).trace.re := by rw [← Finset.mul_sum]
          _ ≤ vecNormSq (hA k) * P_tot :=
              mul_le_mul_of_nonneg_left hp.2.2.1 (vecNormSq_nonneg _)
          _ = P_tot * vecNormSq (hA k) := mul_comm _ _
      have hpos : 0 < σ_sq + ∑ i : Fin K, sdrTrace (hA k) (W i) := by
        have : 0 ≤ ∑ i : Fin K, sdrTrace (hA k) (W i) :=
          Finset.sum_nonneg fun i _ => sdrTrace_nonneg (hA k) (hp.1 i)
        linarith
      exact hc.trans (Real.log_le_log hpos (by linarith))
    refine ⟨?_, ?_, ?_⟩
    · intro k _ i _ j _
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (posSemidef_norm_entry_le_trace (hp.1 k) i j).trans (hW_tr k)
    · intro k _
      exact ⟨hp.2.1 k, by linarith [hy_ge k, hxy_le k]⟩
    · intro k _
      exact ⟨hy_ge k, by linarith [hp.2.1 k, hxy_le k]⟩
  exact hcomp_box.of_isClosed_subset hclosed hsub

/-- **Existence of a Global Maximizer of `P2(y_0)`**: Whenever the SDR of `P2(y_0)` is feasible
(with $\sigma^2 > 0$), it attains a global maximum. -/
theorem exists_maximizer_P2SDR {M K : ℕ} {Bbar σ_sq P_tot : ℝ}
    (hσ : 0 < σ_sq) (η : Fin K → ℝ)
    (hA : Fin K → Fin M → ℂ) (y₀ : Fin K → ℝ)
    (hne : ∃ W x y, IsFeasibleP2SDR Bbar σ_sq P_tot η hA y₀ W x y) :
    ∃ W x y, IsFeasibleP2SDR Bbar σ_sq P_tot η hA y₀ W x y ∧
      ∀ W' x' y', IsFeasibleP2SDR Bbar σ_sq P_tot η hA y₀ W' x' y' →
        objSDR Bbar x' ≤ objSDR Bbar x := by
  let S := {p : (Fin K → Matrix (Fin M) (Fin M) ℂ) × (Fin K → ℝ) × (Fin K → ℝ) |
    IsFeasibleP2SDR Bbar σ_sq P_tot η hA y₀ p.1 p.2.1 p.2.2}
  have hS_comp : IsCompact S := isCompact_feasibleP2SDR hσ η hA y₀
  have hS_ne : S.Nonempty := by
    rcases hne with ⟨W, x, y, h⟩
    exact ⟨(W, x, y), h⟩
  have hcont : ContinuousOn (fun p : (Fin K → Matrix (Fin M) (Fin M) ℂ) × (Fin K → ℝ) ×
      (Fin K → ℝ) => objSDR Bbar p.2.1) S := by
    apply Continuous.continuousOn
    unfold objSDR
    fun_prop
  rcases hS_comp.exists_isMaxOn hS_ne hcont with ⟨⟨W, x, y⟩, hmem, hmax⟩
  exact ⟨W, x, y, hmem, fun W' x' y' h' => (isMaxOn_iff.mp hmax) (W', x', y') h'⟩

/-! ### Remark 2: Initialization of Algorithm 1 (eq:OP:SDR1 ini) -/

/-- Feasibility for the initialization problem `(OP:SDR1 ini)` (Remark 2, Section III-A1):
find $\mathbf{W}_k \succeq 0$ satisfying
$\frac{\mathrm{Tr}(\mathbf{H}_k \mathbf{W}_k)}{2^{\eta_k / \bar{B}} - 1} \ge
\sum_{i \neq k} \mathrm{Tr}(\mathbf{H}_k \mathbf{W}_i) + \sigma^2$ and
$\sum_{k=1}^K \mathrm{Tr}(\mathbf{W}_k) \le P_{\mathrm{tot}}$. -/
def IsFeasibleSDR1Init {M K : ℕ} (Bbar σ_sq P_tot : ℝ) (η : Fin K → ℝ)
    (hA : Fin K → Fin M → ℂ) (W : Fin K → Matrix (Fin M) (Fin M) ℂ) : Prop :=
  (∀ k : Fin K, (W k).PosSemidef) ∧
  (∀ k : Fin K, (∑ i ∈ Finset.univ.erase k, sdrTrace (hA k) (W i)) + σ_sq ≤
    sdrTrace (hA k) (W k) / ((2 : ℝ) ^ (η k / Bbar) - 1)) ∧
  (∑ k : Fin K, (W k).trace.re ≤ P_tot)

lemma isFeasibleSDR1Init_iff {M K : ℕ} (Bbar σ_sq P_tot : ℝ) (η : Fin K → ℝ)
    (hA : Fin K → Fin M → ℂ) (W : Fin K → Matrix (Fin M) (Fin M) ℂ) :
    IsFeasibleSDR1Init Bbar σ_sq P_tot η hA W ↔
      (∀ k : Fin K, (W k).PosSemidef) ∧
      (∀ k : Fin K, (∑ i ∈ Finset.univ.erase k, sdrTrace (hA k) (W i)) + σ_sq ≤
        sdrTrace (hA k) (W k) / ((2 : ℝ) ^ (η k / Bbar) - 1)) ∧
      (∑ k : Fin K, (W k).trace.re ≤ P_tot) := by rfl

/-- **Remark 2 (Convexity of `(OP:SDR1 ini)`)**: The initialization feasibility problem
`(OP:SDR1 ini)` is convex in $\mathbf{W}$. -/
theorem convex_feasibleSDR1Init {M K : ℕ} (Bbar σ_sq P_tot : ℝ) (η : Fin K → ℝ)
    (hA : Fin K → Fin M → ℂ) :
    Convex ℝ {W : Fin K → Matrix (Fin M) (Fin M) ℂ |
      IsFeasibleSDR1Init Bbar σ_sq P_tot η hA W} := by
  intro W₁ h₁ W₂ h₂ a b ha hb hab
  change IsFeasibleSDR1Init Bbar σ_sq P_tot η hA W₁ at h₁
  change IsFeasibleSDR1Init Bbar σ_sq P_tot η hA W₂ at h₂
  change IsFeasibleSDR1Init Bbar σ_sq P_tot η hA (a • W₁ + b • W₂)
  refine ⟨fun k => (posSemidef_real_smul ha (h₁.1 k)).add (posSemidef_real_smul hb (h₂.1 k)),
    ?_, ?_⟩
  · intro k
    have hL : (∑ i ∈ Finset.univ.erase k, sdrTrace (hA k) ((a • W₁ + b • W₂) i)) + σ_sq =
        a * ((∑ i ∈ Finset.univ.erase k, sdrTrace (hA k) (W₁ i)) + σ_sq) +
        b * ((∑ i ∈ Finset.univ.erase k, sdrTrace (hA k) (W₂ i)) + σ_sq) := by
      simp only [Pi.add_apply, Pi.smul_apply, sdrTrace_add, sdrTrace_smul,
        Finset.sum_add_distrib, ← Finset.mul_sum]
      calc (a * ∑ i ∈ Finset.univ.erase k, sdrTrace (hA k) (W₁ i) +
              b * ∑ i ∈ Finset.univ.erase k, sdrTrace (hA k) (W₂ i)) + σ_sq
          = a * ∑ i ∈ Finset.univ.erase k, sdrTrace (hA k) (W₁ i) +
              b * ∑ i ∈ Finset.univ.erase k, sdrTrace (hA k) (W₂ i) + (a + b) * σ_sq := by
              rw [hab]; ring
        _ = a * ((∑ i ∈ Finset.univ.erase k, sdrTrace (hA k) (W₁ i)) + σ_sq) +
              b * ((∑ i ∈ Finset.univ.erase k, sdrTrace (hA k) (W₂ i)) + σ_sq) := by ring
    have hR : sdrTrace (hA k) ((a • W₁ + b • W₂) k) / ((2 : ℝ) ^ (η k / Bbar) - 1) =
        a * (sdrTrace (hA k) (W₁ k) / ((2 : ℝ) ^ (η k / Bbar) - 1)) +
        b * (sdrTrace (hA k) (W₂ k) / ((2 : ℝ) ^ (η k / Bbar) - 1)) := by
      simp only [Pi.add_apply, Pi.smul_apply, sdrTrace_add, sdrTrace_smul]
      ring
    rw [hL, hR]
    nlinarith [h₁.2.1 k, h₂.2.1 k]
  · have htr : ∑ k : Fin K, ((a • W₁ + b • W₂) k).trace.re =
        a * (∑ k : Fin K, (W₁ k).trace.re) + b * (∑ k : Fin K, (W₂ k).trace.re) := by
      simp only [Pi.add_apply, Pi.smul_apply, Matrix.trace_add, Complex.add_re,
        real_smul_trace_re, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [htr]
    have h1 := h₁.2.2
    have h2 := h₂.2.2
    calc a * ∑ k : Fin K, (W₁ k).trace.re + b * ∑ k : Fin K, (W₂ k).trace.re
        ≤ (a + b) * P_tot := by nlinarith
      _ = P_tot := by rw [hab, one_mul]

/-- **Remark 2 (Validity of Initialization)**: Given any solution $\mathbf{W}^*$ of
`(OP:SDR1 ini)`, setting $y_{0k} = \log(\sum_{i \neq k} \mathrm{Tr}(\mathbf{H}_k
\mathbf{W}_i^*) + \sigma^2)$ produces a feasible initial point $(\mathbf{W}^*, \mathbf{x},
\mathbf{y}_0)$ for the SDR of `P2(y_0)`. -/
theorem remark2_init_yields_feasibleP2SDR {M K : ℕ} {Bbar σ_sq P_tot : ℝ}
    (hB : 0 < Bbar) (hσ : 0 < σ_sq) {η : Fin K → ℝ} (hη : ∀ k, 0 < η k)
    {hA : Fin K → Fin M → ℂ} {W : Fin K → Matrix (Fin M) (Fin M) ℂ}
    (hW : IsFeasibleSDR1Init Bbar σ_sq P_tot η hA W) :
    let y₀ : Fin K → ℝ := fun k =>
      Real.log ((∑ i ∈ Finset.univ.erase k, sdrTrace (hA k) (W i)) + σ_sq)
    let x₀ : Fin K → ℝ := fun k => η k * Real.log 2 / Bbar
    IsFeasibleP2SDR Bbar σ_sq P_tot η hA y₀ W x₀ y₀ := by
  intro y₀ x₀
  refine ⟨hW.1, fun _ => le_rfl, hW.2.2, ?_, ?_⟩
  · intro k
    have hden_pos : 0 < (∑ i ∈ Finset.univ.erase k, sdrTrace (hA k) (W i)) + σ_sq := by
      have : 0 ≤ ∑ i ∈ Finset.univ.erase k, sdrTrace (hA k) (W i) :=
        Finset.sum_nonneg fun i _ => sdrTrace_nonneg (hA k) (hW.1 i)
      linarith
    have hpow_gt : 1 < (2 : ℝ) ^ (η k / Bbar) :=
      Real.one_lt_rpow (by norm_num) (div_pos (hη k) hB)
    have hsub_pos : 0 < (2 : ℝ) ^ (η k / Bbar) - 1 := sub_pos.mpr hpow_gt
    have hc := hW.2.1 k
    rw [le_div_iff₀ hsub_pos] at hc
    have htot : (2 : ℝ) ^ (η k / Bbar) *
        ((∑ i ∈ Finset.univ.erase k, sdrTrace (hA k) (W i)) + σ_sq) ≤
        σ_sq + ∑ i : Fin K, sdrTrace (hA k) (W i) := by
      have hsplit : ∑ i : Fin K, sdrTrace (hA k) (W i) =
          sdrTrace (hA k) (W k) + ∑ i ∈ Finset.univ.erase k, sdrTrace (hA k) (W i) :=
        (Finset.add_sum_erase Finset.univ (fun i => sdrTrace (hA k) (W i))
          (Finset.mem_univ k)).symm
      rw [hsplit]
      linarith
    have hexp_x : Real.exp (x₀ k) = (2 : ℝ) ^ (η k / Bbar) := by
      simp only [x₀, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      congr 1; ring
    have hexp_sum : Real.exp (x₀ k + y₀ k) ≤ σ_sq + ∑ i : Fin K, sdrTrace (hA k) (W i) := by
      rw [Real.exp_add, hexp_x, Real.exp_log hden_pos]
      exact htot
    have htot_pos : 0 < σ_sq + ∑ i : Fin K, sdrTrace (hA k) (W i) := by
      have : 0 ≤ ∑ i : Fin K, sdrTrace (hA k) (W i) :=
        Finset.sum_nonneg fun i _ => sdrTrace_nonneg (hA k) (hW.1 i)
      linarith
    exact (Real.le_log_iff_exp_le htot_pos).mpr hexp_sum
  · intro k
    have hden_pos : 0 < (∑ i ∈ Finset.univ.erase k, sdrTrace (hA k) (W i)) + σ_sq := by
      have : 0 ≤ ∑ i ∈ Finset.univ.erase k, sdrTrace (hA k) (W i) :=
        Finset.sum_nonneg fun i _ => sdrTrace_nonneg (hA k) (hW.1 i)
      linarith
    rw [expTangent_self, Real.exp_log hden_pos, add_comm]

end Papers.arxiv_2101_07004

end

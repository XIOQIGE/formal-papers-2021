module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Khosravi, Roy S. Smith,
   "Regularized Identification with Internal Positivity Side-Information", arXiv:2111.00407
   (v1), https://arxiv.org/abs/2111.00407. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_00407.MultipleSimplePolesDFT

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Order.Compact

/-!
# Finite-Dimensional Convex QP and Stabilization for Multiple Simple Dominant Poles

Representer theorem, finite-horizon stabilization (`prp_rep_posi_id_SNP`), and $n = 3$ joint
intended-domain non-vacuity for Section 7.2 of M. Khosravi and R. S. Smith, *Regularized
Identification with Internal Positivity Side-Information*, `arXiv:2111.00407v1`, proved under
standard Lean axioms.

## Main declarations

- **Exact representer and horizon stabilization**: `prp_rep_posi_id_SNP`.
- **Joint $n = 3$ intended-domain non-vacuity**: `snp_three_joint_nonvacuity`.

## Source correspondence

Anchored to `sec_007_Extentions.tex` (`arXiv:2111.00407v1`,
Theorem `\label{prp:rep_posi_id_SNP}` and `\label{eqn:min_rho_x_finite_dim_SNP}`, lines 270--336).

## Formalization notes

1. In Eq. (100) (`sec_007_Extentions.tex`, line 289), the QP data-fit
   residual writes $y - B^{\mathrm{r}} \mathbf{a}^{\mathrm{r}} - B^{\mathrm{i}}
   \mathbf{a}^{\mathrm{i}} - [O\ L] x$ with a minus sign on $B^{\mathrm{i}} \mathbf{a}^{\mathrm{i}}$
   instead of the plus sign matching `snpEmpiricalLoss` (line 203); `prp_rep_posi_id_SNP` uses
   the repaired objective `snpQPObjective`; see `README.md#formalization-notes`.
2. Line 328 defines $h^{(m)}$ via `\label{eqn:hm_rep}`, whose first summation upper limit is
   repaired to `Fin n_D` ($0, \dots, n_{\mathscr{D}} - 1$) in `reconstructH` and `reconstructSeq`;
   see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2111_00407

open scoped BigOperators ENNReal InnerProductSpace Matrix

private lemma abs_apply_le_norm_mul_sqrt_pow {K : ℕ → ℕ → ℝ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ℕ ℝ] (hKH : RKHS.IsSeqRKHS K H)
    {C ρ_d : ℝ} (hC_nn : 0 ≤ C) (hρd0 : 0 ≤ ρ_d)
    (hK_bd : ∀ t : ℕ, |K t t| ≤ C * ρ_d ^ (2 * t)) (h : H) (t : ℕ) :
    |h t| ≤ ‖h‖ * (Real.sqrt C * ρ_d ^ t) := by
  have hdiag_nn : 0 ≤ K t t := by rw [← RKHS.norm_sq_seqKerFun hKH t]; exact sq_nonneg _
  have hK_t : K t t ≤ C * (ρ_d ^ t) ^ 2 := by
    have := hK_bd t; rwa [abs_of_nonneg hdiag_nn, mul_comm 2 t, pow_mul] at this
  have hsqrt_le : Real.sqrt (K t t) ≤ Real.sqrt C * ρ_d ^ t := by
    calc Real.sqrt (K t t) ≤ Real.sqrt (C * (ρ_d ^ t) ^ 2) := Real.sqrt_le_sqrt hK_t
      _ = Real.sqrt C * Real.sqrt ((ρ_d ^ t) ^ 2) := Real.sqrt_mul hC_nn _
      _ = Real.sqrt C * ρ_d ^ t := by rw [Real.sqrt_sq (pow_nonneg hρd0 t)]
  exact (RKHS.abs_apply_le_norm_mul_sqrt hKH h t).trans
    (mul_le_mul_of_nonneg_left hsqrt_le (norm_nonneg _))

private lemma snp_strict_midpoint {n_D n : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ℕ ℝ] (hn : 0 < n)
    (D : IdentificationData n_D) {t_min : ℤ} (hu : VanishesBefore D.u t_min) {ρ lam eps : ℝ}
    (hlam : 0 < lam) (heps : 0 < eps) (hexc : DomPoleExciting D ρ)
    {aRe₁ aIm₁ aRe₂ aIm₂ : Fin n → ℝ} {h₁ h₂ : H}
    (him₁ : matVr n n *ᵥ aIm₁ + matVi n n *ᵥ aRe₁ = 0)
    (him₂ : matVr n n *ᵥ aIm₂ + matVi n n *ᵥ aRe₂ = 0)
    (hle : snpRegObjective D ρ n lam eps aRe₁ aIm₁ h₁ ≤
      snpRegObjective D ρ n lam eps aRe₂ aIm₂ h₂)
    (hmid : snpRegObjective D ρ n lam eps aRe₂ aIm₂ h₂ ≤
      snpRegObjective D ρ n lam eps ((1 / 2 : ℝ) • aRe₁ + (1 / 2 : ℝ) • aRe₂)
        ((1 / 2 : ℝ) • aIm₁ + (1 / 2 : ℝ) • aIm₂) ((1 / 2 : ℝ) • h₁ + (1 / 2 : ℝ) • h₂)) :
    (aRe₁, aIm₁, h₁) = (aRe₂, aIm₂, h₂) := by
  let aRe_m := (1 / 2 : ℝ) • aRe₁ + (1 / 2 : ℝ) • aRe₂
  let aIm_m := (1 / 2 : ℝ) • aIm₁ + (1 / 2 : ℝ) • aIm₂
  let h_m : H := (1 / 2 : ℝ) • h₁ + (1 / 2 : ℝ) • h₂
  let dRe : Fin n → ℝ := aRe₁ - aRe₂
  let dIm : Fin n → ℝ := aIm₁ - aIm₂
  let pred (ar ai : Fin n → ℝ) (hh : H) (i : Fin n_D) : ℝ :=
    PositiveSystem.causalReadoutSeq D.u (D.t i) (snpDominantMode ρ n ar ai) +
      PositiveSystem.causalReadoutSeq D.u (D.t i) hh
  have hread_mid : ∀ i : Fin n_D,
      pred aRe_m aIm_m h_m i = (1 / 2 : ℝ) * pred aRe₁ aIm₁ h₁ i +
        (1 / 2 : ℝ) * pred aRe₂ aIm₂ h₂ i := fun i ↦ by
    dsimp only [pred]
    rw [snp_readout_expand D hu ρ aRe_m aIm_m i, snp_readout_expand D hu ρ aRe₁ aIm₁ i,
      snp_readout_expand D hu ρ aRe₂ aIm₂ i, ← inner_representerPhi D hu h_m i,
      ← inner_representerPhi D hu h₁ i, ← inner_representerPhi D hu h₂ i]
    dsimp only [aRe_m, aIm_m, h_m]
    rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      Matrix.mulVec_smul, Matrix.mulVec_smul, inner_add_left, inner_smul_left, inner_smul_left]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, conj_trivial]; ring
  let fitSq : ℝ := ∑ i : Fin n_D, (pred aRe₁ aIm₁ h₁ i - pred aRe₂ aIm₂ h₂ i) ^ 2
  have hloss_id : snpEmpiricalLoss D ρ n aRe_m aIm_m h_m =
      (1 / 2 : ℝ) * snpEmpiricalLoss D ρ n aRe₁ aIm₁ h₁ +
        (1 / 2 : ℝ) * snpEmpiricalLoss D ρ n aRe₂ aIm₂ h₂ - (1 / 4 : ℝ) * fitSq := by
    simp only [snpEmpiricalLoss_apply, fitSq, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsq : ∀ ar ai (hh : H), D.y i - PositiveSystem.causalReadoutSeq D.u (D.t i)
          (snpDominantMode ρ n ar ai) - PositiveSystem.causalReadoutSeq D.u (D.t i) hh =
        D.y i - pred ar ai hh i := fun _ _ _ ↦ sub_sub _ _ _
    rw [hsq aRe_m aIm_m h_m, hsq aRe₁ aIm₁ h₁, hsq aRe₂ aIm₂ h₂, hread_mid i]; ring
  have hE_mid : ∀ u₁ u₂ : Fin n → ℝ,
      (∑ j : Fin n, ((matE n *ᵥ ((1 / 2 : ℝ) • u₁ + (1 / 2 : ℝ) • u₂)) j) ^ 2) =
      (1 / 2 : ℝ) * (∑ j : Fin n, ((matE n *ᵥ u₁) j) ^ 2) +
        (1 / 2 : ℝ) * (∑ j : Fin n, ((matE n *ᵥ u₂) j) ^ 2) -
        (1 / 4 : ℝ) * (∑ j : Fin n, ((matE n *ᵥ (u₁ - u₂)) j) ^ 2) := fun u₁ u₂ ↦ by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_sub,
      Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  let loss₁ := snpEmpiricalLoss D ρ n aRe₁ aIm₁ h₁
  let loss₂ := snpEmpiricalLoss D ρ n aRe₂ aIm₂ h₂
  let ere₁ := ∑ j : Fin n, ((matE n *ᵥ aRe₁) j) ^ 2
  let ere₂ := ∑ j : Fin n, ((matE n *ᵥ aRe₂) j) ^ 2
  let eim₁ := ∑ j : Fin n, ((matE n *ᵥ aIm₁) j) ^ 2
  let eim₂ := ∑ j : Fin n, ((matE n *ᵥ aIm₂) j) ^ 2
  let ere_d : ℝ := ∑ j : Fin n, ((matE n *ᵥ dRe) j) ^ 2
  let eim_d : ℝ := ∑ j : Fin n, ((matE n *ᵥ dIm) j) ^ 2
  let nrm_d : ℝ := ‖h₁ - h₂‖ ^ 2
  have hle' : loss₁ + lam * ‖h₁‖ ^ 2 + eps * ere₁ + eps * eim₁ ≤
      loss₂ + lam * ‖h₂‖ ^ 2 + eps * ere₂ + eps * eim₂ := by
    simpa only [snpRegObjective_apply] using hle
  have hmid' : loss₂ + lam * ‖h₂‖ ^ 2 + eps * ere₂ + eps * eim₂ ≤
      (1 / 2 * loss₁ + 1 / 2 * loss₂ - 1 / 4 * fitSq) +
      lam * (1 / 2 * ‖h₁‖ ^ 2 + 1 / 2 * ‖h₂‖ ^ 2 - 1 / 4 * nrm_d) +
      eps * (1 / 2 * ere₁ + 1 / 2 * ere₂ - 1 / 4 * ere_d) +
      eps * (1 / 2 * eim₁ + 1 / 2 * eim₂ - 1 / 4 * eim_d) := by
    change snpRegObjective D ρ n lam eps aRe₂ aIm₂ h₂ ≤
      snpRegObjective D ρ n lam eps aRe_m aIm_m h_m at hmid
    rw [snpRegObjective_apply, snpRegObjective_apply, hloss_id, midpoint_norm_sq_H h₁ h₂,
      hE_mid aRe₁ aRe₂, hE_mid aIm₁ aIm₂] at hmid
    exact hmid
  have hcomb : (1 / 4 : ℝ) * fitSq + (lam / 4) * nrm_d + (eps / 4) * ere_d +
      (eps / 4) * eim_d ≤ 0 := by linarith
  have hfit_nn : 0 ≤ fitSq := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hnrm_nn : 0 ≤ nrm_d := sq_nonneg _
  have here_nn : 0 ≤ ere_d := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have heim_nn : 0 ≤ eim_d := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hh_eq : h₁ = h₂ := by
    have h4 : (lam / 4) * nrm_d ≤ 0 := by nlinarith
    have h0 : nrm_d = 0 := le_antisymm (nonpos_of_mul_nonpos_right h4 (by positivity)) hnrm_nn
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))
  have hd_zero : ∀ u : Fin n → ℝ, (∑ j : Fin n, ((matE n *ᵥ u) j) ^ 2) = 0 →
      ∀ j : Fin n, 0 < j.1 → u j = 0 := fun u hu0 j hj ↦ by
    have hj_le := Finset.single_le_sum (fun k _ ↦ sq_nonneg ((matE n *ᵥ u) k)) (Finset.mem_univ j)
    have hsq0 : ((matE n *ᵥ u) j) ^ 2 = 0 := le_antisymm (hj_le.trans hu0.le) (sq_nonneg _)
    simpa [matE_def, Matrix.mulVec_diagonal, hj.ne'] using sq_eq_zero_iff.mp hsq0
  have hdRe_pos := hd_zero dRe (le_antisymm (nonpos_of_mul_nonpos_right (by nlinarith :
    (eps / 4) * ere_d ≤ 0) (by positivity)) here_nn)
  have hdIm_pos := hd_zero dIm (le_antisymm (nonpos_of_mul_nonpos_right (by nlinarith :
    (eps / 4) * eim_d ≤ 0) (by positivity)) heim_nn)
  have hdIm_sys : matVr n n *ᵥ dIm + matVi n n *ᵥ dRe = 0 := by
    dsimp only [dRe, dIm]; rw [Matrix.mulVec_sub, Matrix.mulVec_sub]
    calc matVr n n *ᵥ aIm₁ - matVr n n *ᵥ aIm₂ + (matVi n n *ᵥ aRe₁ - matVi n n *ᵥ aRe₂)
        = (matVr n n *ᵥ aIm₁ + matVi n n *ᵥ aRe₁) - (matVr n n *ᵥ aIm₂ + matVi n n *ᵥ aRe₂) := by
            abel
      _ = 0 := by rw [him₁, him₂, sub_zero]
  have hdIm_0 := snpImagConstraint_zero_first hn hdIm_sys
  have haIm_eq : aIm₁ = aIm₂ := sub_eq_zero.mp (by
    ext j; rcases eq_or_lt_of_le (Nat.zero_le j.1) with hj0 | hjpos
    · have hj : j = ⟨0, hn⟩ := Fin.ext hj0.symm
      rw [hj]; exact hdIm_0
    · exact hdIm_pos j hjpos)
  obtain ⟨i₀, hi₀⟩ := domPoleExciting_iff.mp hexc
  have h1 : 0 ≤ (lam / 4) * nrm_d := by positivity
  have h2 : 0 ≤ (eps / 4) * ere_d := by positivity
  have h3 : 0 ≤ (eps / 4) * eim_d := by positivity
  have hfit_eq0 : fitSq = 0 := by linarith
  have hi₀_sq := Finset.single_le_sum (fun i _ ↦ sq_nonneg (pred aRe₁ aIm₁ h₁ i -
    pred aRe₂ aIm₂ h₂ i)) (Finset.mem_univ i₀)
  have hi₀_eq : pred aRe₁ aIm₁ h₁ i₀ - pred aRe₂ aIm₂ h₂ i₀ = 0 :=
    sq_eq_zero_iff.mp (le_antisymm (hi₀_sq.trans hfit_eq0.le) (sq_nonneg _))
  dsimp only [pred] at hi₀_eq
  rw [hh_eq, snp_readout_expand D hu ρ aRe₁ aIm₁ i₀, snp_readout_expand D hu ρ aRe₂ aIm₂ i₀,
    haIm_eq] at hi₀_eq
  have hbr : (matBr D ρ n *ᵥ aRe₁) i₀ - (matBr D ρ n *ᵥ aRe₂) i₀ = (matBr D ρ n *ᵥ dRe) i₀ := by
    dsimp only [dRe]; rw [Matrix.mulVec_sub, Pi.sub_apply]
  have hbr0 : (matBr D ρ n *ᵥ dRe) i₀ =
      dRe ⟨0, hn⟩ * PositiveSystem.causalReadoutSeq D.u (D.t i₀) (geomMode ρ) := by
    rw [Matrix.mulVec_apply, dotProduct, Finset.sum_eq_single ⟨0, hn⟩]
    · simp [Matrix.row_apply, snpModeRe_zero, mul_comm]
    · intro k _ hk; rw [hdRe_pos k (Nat.pos_of_ne_zero fun h0 ↦ hk (Fin.ext h0)), mul_zero]
    · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem
  have hmul : dRe ⟨0, hn⟩ * PositiveSystem.causalReadoutSeq D.u (D.t i₀) (geomMode ρ) = 0 := by
    linarith
  have hdRe_0 := (mul_eq_zero.mp hmul).resolve_right hi₀
  have haRe_eq : aRe₁ = aRe₂ := sub_eq_zero.mp (by
    ext j; rcases eq_or_lt_of_le (Nat.zero_le j.1) with hj0 | hjpos
    · have hj : j = ⟨0, hn⟩ := Fin.ext hj0.symm
      rw [hj]; exact hdRe_0
    · exact hdRe_pos j hjpos)
  exact Prod.ext haRe_eq (Prod.ext haIm_eq hh_eq)

private lemma continuous_sum_finset_snp {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x : X ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma snp_truncMin_mem_allPositivitySet {K : ℕ → ℕ → ℝ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ℕ ℝ]
    (hKH : RKHS.IsSeqRKHS K H) {n_D n : ℕ} (hn : 0 < n) {ρ a_min lam eps C ρ_d : ℝ}
    (hρ0 : 0 < ρ) (hlam : 0 < lam) (heps : 0 < eps) (hC_nn : 0 ≤ C) (hρd0 : 0 < ρ_d)
    (hK_bd : ∀ t : ℕ, |K t t| ≤ C * ρ_d ^ (2 * t)) (D : IdentificationData n_D) (M₀ : ℝ)
    (T₀ : ℕ) (hT₀ : ∀ t ≥ T₀, Real.sqrt ((|M₀| + 1) / lam) * Real.sqrt C * (ρ_d / ρ) ^ t < a_min)
    {m : ℕ} (hm : T₀ ≤ m) {aRe_m aIm_m : Fin n → ℝ} {h_m : H}
    (hfeas_m : (aRe_m, aIm_m, h_m) ∈ snpTruncPositivitySet ρ n a_min m)
    (hobj_m : snpRegObjective D ρ n lam eps aRe_m aIm_m h_m ≤ M₀) :
    (aRe_m, aIm_m, h_m) ∈ snpAllPositivitySet ρ n a_min := by
  let B_h : ℝ := Real.sqrt ((|M₀| + 1) / lam)
  have hM_lt : snpRegObjective D ρ n lam eps aRe_m aIm_m h_m ≤ |M₀| + 1 :=
    hobj_m.trans (by linarith [le_abs_self M₀])
  rw [snpRegObjective_apply] at hM_lt
  have hloss_nn : 0 ≤ snpEmpiricalLoss D ρ n aRe_m aIm_m h_m := by
    rw [snpEmpiricalLoss_def]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hEre_nn : 0 ≤ ∑ j : Fin n, ((matE n *ᵥ aRe_m) j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hEim_nn : 0 ≤ ∑ j : Fin n, ((matE n *ᵥ aIm_m) j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hh_le : ‖h_m‖ ≤ B_h := Real.le_sqrt_of_sq_le ((le_div_iff₀ hlam).mpr (by nlinarith))
  rw [mem_snpTruncPositivitySet_iff] at hfeas_m
  rw [mem_snpAllPositivitySet_iff]
  refine ⟨fun t ↦ ?_, (snp_imagConstraint_iff hρ0 hn aRe_m aIm_m).mpr hfeas_m.2.1, hfeas_m.2.2⟩
  rcases le_or_gt t m with htm | hmt
  · exact hfeas_m.1 t htm
  · have htail_lt := hT₀ t (hm.trans hmt.le)
    have hh_t_bd : |h_m t| ≤ B_h * Real.sqrt C * ρ_d ^ t := by
      calc |h_m t| ≤ ‖h_m‖ * (Real.sqrt C * ρ_d ^ t) :=
            abs_apply_le_norm_mul_sqrt_pow hKH hC_nn hρd0.le hK_bd h_m t
        _ ≤ B_h * (Real.sqrt C * ρ_d ^ t) := mul_le_mul_of_nonneg_right hh_le (by positivity)
        _ = B_h * Real.sqrt C * ρ_d ^ t := by ring
    have hdom_mul : a_min * ρ ^ t ≤ snpDominantMode ρ n aRe_m aIm_m t :=
      (le_div_iff₀ (pow_pos hρ0 t)).mp
        ((snp_liminf_ge_iff_matVr_add_matVi_ge hρ0 hn aRe_m aIm_m a_min).mpr hfeas_m.2.2 t)
    have hh_mul : |h_m t| ≤ a_min * ρ ^ t := by
      have hmul := mul_le_mul_of_nonneg_right htail_lt.le (pow_nonneg hρ0.le t)
      have hrew : B_h * Real.sqrt C * (ρ_d / ρ) ^ t * ρ ^ t = B_h * Real.sqrt C * ρ_d ^ t := by
        rw [div_pow, mul_assoc, div_mul_cancel₀ _ (pow_ne_zero t hρ0.ne')]
      rw [hrew] at hmul; exact hh_t_bd.trans hmul
    linarith [(neg_le_abs (h_m t)).trans hh_mul]

private lemma snpTrunc_exists_unique_qp {K : ℕ → ℕ → ℝ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ℕ ℝ] {n_D n : ℕ} (hn : 0 < n)
    {ρ a_min lam eps : ℝ} (hlam : 0 < lam) (heps : 0 < eps)
    (hKH : RKHS.IsSeqRKHS K H) {D : IdentificationData n_D} (hexc : DomPoleExciting D ρ)
    {t_min : ℤ} (hu : VanishesBefore D.u t_min) {aRe₀ aIm₀ : Fin n → ℝ}
    (hv₀_trunc : ∀ m, (aRe₀, aIm₀, (0 : H)) ∈ snpTruncPositivitySet ρ n a_min m) (m : ℕ) :
    ∃ (aRe_m aIm_m : Fin n → ℝ) (h_m : H) (x_m : Fin (n_D + (m + 1)) → ℝ),
      (aRe_m, aIm_m, h_m) ∈ snpTruncPositivitySet ρ n a_min m ∧
      IsMinOn (J_trunc_SNP D ρ n a_min lam eps m) Set.univ (aRe_m, aIm_m, h_m) ∧
      (∀ v : (Fin n → ℝ) × (Fin n → ℝ) × H,
        IsMinOn (J_trunc_SNP D ρ n a_min lam eps m) Set.univ v → v = (aRe_m, aIm_m, h_m)) ∧
      h_m = reconstructH H D t_min m x_m ∧
      IsSNPQPFeasible K D.u D.t ρ n a_min m aRe_m aIm_m x_m ∧
      IsMinOn (fun p : (Fin n → ℝ) × (Fin n → ℝ) × (Fin (n_D + (m + 1)) → ℝ) ↦
          snpQPObjective K D ρ n lam eps m p.1 p.2.1 p.2.2)
        {p | IsSNPQPFeasible K D.u D.t ρ n a_min m p.1 p.2.1 p.2.2} (aRe_m, aIm_m, x_m) ∧
      (∀ (aRe' aIm' : Fin n → ℝ) (x' : Fin (n_D + (m + 1)) → ℝ),
        IsSNPQPFeasible K D.u D.t ρ n a_min m aRe' aIm' x' →
        IsMinOn (fun p : (Fin n → ℝ) × (Fin n → ℝ) × (Fin (n_D + (m + 1)) → ℝ) ↦
            snpQPObjective K D ρ n lam eps m p.1 p.2.1 p.2.2)
          {p | IsSNPQPFeasible K D.u D.t ρ n a_min m p.1 p.2.1 p.2.2} (aRe', aIm', x') →
        aRe' = aRe_m ∧ aIm' = aIm_m ∧ reconstructH H D t_min m x' = h_m) := by
  let M₀ : ℝ := snpRegObjective D ρ n lam eps aRe₀ aIm₀ (0 : H)
  let W : Submodule ℝ H := LinearMap.range (reconstructLinMap H D t_min m)
  have : FiniteDimensional ℝ W := Module.Finite.range (reconstructLinMap H D t_min m)
  have : CompleteSpace W := FiniteDimensional.completeSpace ℝ W
  have : W.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace W
  have : ProperSpace ((Fin n → ℝ) × (Fin n → ℝ) × W) := inferInstance
  let objW : (Fin n → ℝ) × (Fin n → ℝ) × W → ℝ :=
    fun p ↦ snpRegObjective D ρ n lam eps p.1 p.2.1 (p.2.2 : H)
  have hcont_objW : Continuous objW := by
    have heq : objW = fun p : (Fin n → ℝ) × (Fin n → ℝ) × W ↦
        (∑ i : Fin n_D, (D.y i - ((matBr D ρ n *ᵥ p.1) i - (matBi D ρ n *ᵥ p.2.1) i) -
          PositiveSystem.causalReadoutSeq D.u (D.t i) (p.2.2 : H)) ^ 2) +
        lam * ‖(p.2.2 : H)‖ ^ 2 +
        eps * (∑ j : Fin n, ((matE n *ᵥ p.1) j) ^ 2) +
        eps * (∑ j : Fin n, ((matE n *ᵥ p.2.1) j) ^ 2) := by
      ext p; simp only [objW, snpRegObjective_apply, snpEmpiricalLoss_apply]; congr 3
      exact Finset.sum_congr rfl fun i _ ↦ by rw [snp_readout_expand D hu ρ p.1 p.2.1 i]
    rw [heq]
    refine (((continuous_sum_finset_snp Finset.univ _ fun i _ ↦ ?_).add ?_).add ?_).add ?_
    · refine ((continuous_const.sub ?_).sub ?_).pow 2
      · refine (continuous_sum_finset_snp Finset.univ _ fun k _ ↦
            continuous_const.mul ((continuous_apply k).comp continuous_fst)).sub
          (continuous_sum_finset_snp Finset.univ _ fun k _ ↦
            continuous_const.mul ((continuous_apply k).comp (continuous_fst.comp continuous_snd)))
      · exact (continuous_causalReadout_H D hu i).comp
          (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))
    · exact continuous_const.mul ((continuous_norm.comp
        (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))).pow 2)
    · exact continuous_const.mul (continuous_sum_finset_snp Finset.univ _ fun j _ ↦
        (continuous_sum_finset_snp Finset.univ _ fun k _ ↦
          continuous_const.mul ((continuous_apply k).comp continuous_fst)).pow 2)
    · exact continuous_const.mul (continuous_sum_finset_snp Finset.univ _ fun j _ ↦
        (continuous_sum_finset_snp Finset.univ _ fun k _ ↦
          continuous_const.mul ((continuous_apply k).comp
            (continuous_fst.comp continuous_snd))).pow 2)
  let S_feas : Set ((Fin n → ℝ) × (Fin n → ℝ) × W) :=
    {p | (p.1, p.2.1, (p.2.2 : H)) ∈ snpTruncPositivitySet ρ n a_min m}
  let S_sub : Set ((Fin n → ℝ) × (Fin n → ℝ) × W) := S_feas ∩ {p | objW p ≤ M₀}
  let p₀ : (Fin n → ℝ) × (Fin n → ℝ) × W := (aRe₀, aIm₀, 0)
  have hp₀_mem : p₀ ∈ S_sub := ⟨hv₀_trunc m, show objW p₀ ≤ M₀ from le_rfl⟩
  have hS_closed : IsClosed S_sub := by
    have hfeas_eq : S_feas =
        (⋂ t ∈ Finset.range (m + 1),
          {p : (Fin n → ℝ) × (Fin n → ℝ) × W |
            0 ≤ (p.2.2 : H) t + snpDominantMode ρ n p.1 p.2.1 t}) ∩
          {p | matVr n n *ᵥ p.2.1 + matVi n n *ᵥ p.1 = 0} ∩
          (⋂ r : Fin n, {p | a_min ≤ (matVr n n *ᵥ p.1 + matVi n n *ᵥ p.2.1) r}) := by
      ext p; simp only [S_feas, Set.mem_ofPred, mem_snpTruncPositivitySet_iff, Set.mem_inter_iff,
        Set.mem_iInter, Finset.mem_range, Nat.lt_succ_iff]; tauto
    refine IsClosed.inter ?_ (isClosed_le hcont_objW continuous_const)
    rw [hfeas_eq]; refine IsClosed.inter (IsClosed.inter ?_ ?_) ?_
    · refine isClosed_biInter fun t _ ↦ isClosed_le continuous_const ?_
      simp_rw [snpDominantMode_apply]
      refine ((continuous_eval_H t).comp
        (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))).add
        (continuous_sum_finset_snp Finset.univ
          (fun k (p : (Fin n → ℝ) × (Fin n → ℝ) × W) ↦
            p.1 k * snpModeRe ρ n k.1 t - p.2.1 k * snpModeIm ρ n k.1 t)
          fun k _ ↦
            (((continuous_apply k).comp continuous_fst).mul continuous_const).sub
              (((continuous_apply k).comp
                (continuous_fst.comp continuous_snd)).mul continuous_const))
    · refine isClosed_eq ?_ continuous_const
      rw [continuous_pi_iff]; intro r
      simp only [Pi.add_apply, Matrix.mulVec_apply, dotProduct, Matrix.row_apply]
      refine Continuous.add
        (continuous_sum_finset_snp Finset.univ
          (fun k (p : (Fin n → ℝ) × (Fin n → ℝ) × W) ↦ matVr n n r k * p.2.1 k)
          fun k _ ↦
            continuous_const.mul ((continuous_apply k).comp (continuous_fst.comp continuous_snd)))
        (continuous_sum_finset_snp Finset.univ
          (fun k (p : (Fin n → ℝ) × (Fin n → ℝ) × W) ↦ matVi n n r k * p.1 k)
          fun k _ ↦ continuous_const.mul ((continuous_apply k).comp continuous_fst))
    · refine isClosed_iInter fun r ↦ isClosed_le continuous_const ?_
      simp only [Pi.add_apply, Matrix.mulVec_apply, dotProduct, Matrix.row_apply]
      refine Continuous.add
        (continuous_sum_finset_snp Finset.univ
          (fun k (p : (Fin n → ℝ) × (Fin n → ℝ) × W) ↦ matVr n n r k * p.1 k)
          fun k _ ↦ continuous_const.mul ((continuous_apply k).comp continuous_fst))
        (continuous_sum_finset_snp Finset.univ
          (fun k (p : (Fin n → ℝ) × (Fin n → ℝ) × W) ↦ matVi n n r k * p.2.1 k)
          fun k _ ↦
            continuous_const.mul ((continuous_apply k).comp (continuous_fst.comp continuous_snd)))
  have hS_bdd : Bornology.IsBounded S_sub := by
    obtain ⟨i₀, hi₀⟩ := domPoleExciting_iff.mp hexc
    let β₀ := PositiveSystem.causalReadoutSeq D.u (D.t i₀) (geomMode ρ)
    have hβ₀_pos : 0 < |β₀| := abs_pos.mpr hi₀
    let B_h := Real.sqrt ((|M₀| + 1) / lam); let B_E := Real.sqrt ((|M₀| + 1) / eps)
    let S_re := ∑ k : Fin n,
      (if k.1 = 0 then 0 else |PositiveSystem.causalReadoutSeq D.u (D.t i₀) (snpModeRe ρ n k.1)|)
    let S_im := ∑ k : Fin n,
      (if k.1 = 0 then 0 else |PositiveSystem.causalReadoutSeq D.u (D.t i₀) (snpModeIm ρ n k.1)|)
    let B_0 := (|D.y i₀| + Real.sqrt (|M₀| + 1) + B_E * S_re + B_E * S_im +
      B_h * ‖representerPhi H D t_min i₀‖) / |β₀|
    rw [Metric.isBounded_iff_subset_closedBall p₀]
    refine ⟨‖p₀‖ + (max B_0 B_E + B_E + B_h), fun p ⟨hp_feas, hp_obj⟩ ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hM_lt : snpRegObjective D ρ n lam eps p.1 p.2.1 (p.2.2 : H) ≤ |M₀| + 1 :=
      hp_obj.trans (by linarith [le_abs_self M₀])
    rw [snpRegObjective_apply] at hM_lt
    have hloss_nn : 0 ≤ snpEmpiricalLoss D ρ n p.1 p.2.1 (p.2.2 : H) := by
      rw [snpEmpiricalLoss_def]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hEre_nn : 0 ≤ ∑ j : Fin n, ((matE n *ᵥ p.1) j) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hEim_nn : 0 ≤ ∑ j : Fin n, ((matE n *ᵥ p.2.1) j) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hnorm_nn : 0 ≤ ‖(p.2.2 : H)‖ ^ 2 := sq_nonneg _
    have hh_le : ‖p.2.2‖ ≤ B_h := by
      change ‖(p.2.2 : H)‖ ≤ B_h
      exact Real.le_sqrt_of_sq_le ((le_div_iff₀ hlam).mpr (by nlinarith))
    have hE_pos_le : ∀ u : Fin n → ℝ, (∑ j : Fin n, ((matE n *ᵥ u) j) ^ 2) ≤ (|M₀| + 1) / eps →
        ∀ j : Fin n, 0 < j.1 → |u j| ≤ B_E := fun u hu_le j hj ↦ by
      dsimp only [B_E]
      refine Real.le_sqrt_of_sq_le ?_
      rw [sq_abs]
      have hj_sq : u j ^ 2 = ((matE n *ᵥ u) j) ^ 2 := by
        rw [matE_def, Matrix.mulVec_diagonal]; simp [hj.ne']
      rw [hj_sq]
      exact (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)).trans hu_le
    have hre_pos_le := hE_pos_le p.1 ((le_div_iff₀ heps).mpr (by nlinarith))
    have him_pos_le := hE_pos_le p.2.1 ((le_div_iff₀ heps).mpr (by nlinarith))
    have him_0 : p.2.1 ⟨0, hn⟩ = 0 :=
      snpImagConstraint_zero_first hn (mem_snpTruncPositivitySet_iff.mp hp_feas).2.1
    have him_le : ∀ j : Fin n, |p.2.1 j| ≤ B_E := fun j ↦ by
      rcases eq_or_lt_of_le (Nat.zero_le j.1) with hj0 | hjpos
      · have hj : j = ⟨0, hn⟩ := Fin.ext hj0.symm
        rw [hj, him_0, abs_zero]; exact Real.sqrt_nonneg _
      · exact him_pos_le j hjpos
    have him_norm : ‖p.2.1‖ ≤ B_E := by
      rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
      exact fun j ↦ by simpa [Real.norm_eq_abs] using him_le j
    have hre_0_le : |p.1 ⟨0, hn⟩| ≤ B_0 := by
      let res₀ := D.y i₀ - PositiveSystem.causalReadoutSeq D.u (D.t i₀)
          (snpDominantMode ρ n p.1 p.2.1) - PositiveSystem.causalReadoutSeq D.u (D.t i₀) (p.2.2 : H)
      have hi₀_sq : res₀ ^ 2 ≤ |M₀| + 1 := by
        have hle_sum : res₀ ^ 2 ≤ snpEmpiricalLoss D ρ n p.1 p.2.1 (p.2.2 : H) := by
          rw [snpEmpiricalLoss_apply]
          exact Finset.single_le_sum (f := fun i : Fin n_D ↦ (D.y i -
            PositiveSystem.causalReadoutSeq D.u (D.t i) (snpDominantMode ρ n p.1 p.2.1) -
            PositiveSystem.causalReadoutSeq D.u (D.t i) (p.2.2 : H)) ^ 2)
            (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i₀)
        nlinarith
      have hi₀_abs : |res₀| ≤ Real.sqrt (|M₀| + 1) := by
        refine abs_le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
        rwa [Real.sq_sqrt (by positivity)]
      have hexp := snp_readout_expand D hu ρ p.1 p.2.1 i₀
      have hbr0 : (matBr D ρ n *ᵥ p.1) i₀ = p.1 ⟨0, hn⟩ * β₀ +
          ∑ k : Fin n, if k.1 = 0 then 0 else p.1 k * matBr D ρ n i₀ k := by
        rw [Matrix.mulVec_apply, dotProduct, ← Finset.add_sum_erase Finset.univ _
          (Finset.mem_univ ⟨0, hn⟩)]
        congr 1
        · simp [Matrix.row_apply, snpModeRe_zero, β₀, mul_comm]
        · conv_rhs =>
            rw [← Finset.add_sum_erase Finset.univ
              (fun k : Fin n ↦ if k.1 = 0 then 0 else p.1 k * matBr D ρ n i₀ k)
              (Finset.mem_univ ⟨0, hn⟩)]
          simp only [↓reduceIte, zero_add]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hk0 : k.1 ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp hk).1 (Fin.ext h0)
          simp [hk0, Matrix.row_apply, mul_comm]
      have hsum_re :
          |∑ k : Fin n, if k.1 = 0 then 0 else p.1 k * matBr D ρ n i₀ k| ≤ B_E * S_re := by
        dsimp only [S_re]; rw [Finset.mul_sum]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
        split_ifs with hk0
        · simp
        · rw [abs_mul, matBr_apply]
          exact mul_le_mul_of_nonneg_right (hre_pos_le k (Nat.pos_of_ne_zero hk0)) (abs_nonneg _)
      have hsum_im : |(matBi D ρ n *ᵥ p.2.1) i₀| ≤ B_E * S_im := by
        dsimp only [S_im]; rw [Matrix.mulVec_apply, dotProduct, Finset.mul_sum]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
        simp only [Matrix.row_apply, matBi_apply]
        by_cases hk0 : k.1 = 0
        · have hk : k = ⟨0, hn⟩ := Fin.ext hk0
          rw [hk, him_0, mul_zero, abs_zero]; positivity
        · simp only [hk0, ↓reduceIte, abs_mul]
          rw [mul_comm B_E _]
          exact mul_le_mul_of_nonneg_left (him_le k) (abs_nonneg _)
      have hh_read : |PositiveSystem.causalReadoutSeq D.u (D.t i₀) (p.2.2 : H)| ≤
          B_h * ‖representerPhi H D t_min i₀‖ := by
        rw [← inner_representerPhi D hu _ i₀]
        exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hh_le (norm_nonneg _))
      rw [le_div_iff₀ hβ₀_pos, ← abs_mul]
      let sr := ∑ k : Fin n, if k.1 = 0 then 0 else p.1 k * matBr D ρ n i₀ k
      let si := (matBi D ρ n *ᵥ p.2.1) i₀
      let sh := PositiveSystem.causalReadoutSeq D.u (D.t i₀) (p.2.2 : H)
      have h_id : p.1 ⟨0, hn⟩ * β₀ = D.y i₀ - res₀ - sr + si - sh := by
        dsimp only [res₀, sr, si, sh]; rw [hexp, hbr0]; ring
      have htri : |p.1 ⟨0, hn⟩ * β₀| ≤ |D.y i₀| + |res₀| + |sr| + |si| + |sh| := by
        rw [h_id]; linarith [abs_sub (D.y i₀ - res₀ - sr + si) sh,
          abs_add_le (D.y i₀ - res₀ - sr) si, abs_sub (D.y i₀ - res₀) sr, abs_sub (D.y i₀) res₀]
      linarith
    have hre_norm : ‖p.1‖ ≤ max B_0 B_E := by
      rw [pi_norm_le_iff_of_nonneg (le_trans (Real.sqrt_nonneg _) (le_max_right B_0 B_E))]
      intro j; rw [Real.norm_eq_abs]
      rcases eq_or_lt_of_le (Nat.zero_le j.1) with hj0 | hjpos
      · have hj : j = ⟨0, hn⟩ := Fin.ext hj0.symm
        rw [hj]; exact hre_0_le.trans (le_max_left B_0 B_E)
      · exact (hre_pos_le j hjpos).trans (le_max_right B_0 B_E)
    have hp_norm : ‖p‖ ≤ max B_0 B_E + B_E + B_h := by
      have h1 : ‖p‖ = max ‖p.1‖ (max ‖p.2.1‖ ‖p.2.2‖) := rfl
      rw [h1]; refine max_le (hre_norm.trans ?_) (max_le (him_norm.trans ?_) (hh_le.trans ?_)) <;>
        linarith [Real.sqrt_nonneg ((|M₀| + 1) / eps), Real.sqrt_nonneg ((|M₀| + 1) / lam),
          le_max_right B_0 B_E]
    exact (norm_sub_le p p₀).trans (by linarith)
  obtain ⟨p_star, hp_star_mem, hp_star_min⟩ :=
    (Metric.isCompact_iff_isClosed_bounded.mpr ⟨hS_closed, hS_bdd⟩).exists_isMinOn
      ⟨p₀, hp₀_mem⟩ hcont_objW.continuousOn
  obtain ⟨x_m, hx_m⟩ := p_star.2.2.2; rw [reconstructLinMap_apply] at hx_m
  let aRe_m := p_star.1; let aIm_m := p_star.2.1; let h_m : H := p_star.2.2
  have hx_m_eq : h_m = reconstructH H D t_min m x_m := hx_m.symm
  have hm_feas : (aRe_m, aIm_m, h_m) ∈ snpTruncPositivitySet ρ n a_min m := hp_star_mem.1
  have hmin_trunc : IsMinOn (J_trunc_SNP D ρ n a_min lam eps m) Set.univ (aRe_m, aIm_m, h_m) := by
    rw [isMinOn_iff]; intro v _
    by_cases hv : v ∈ snpTruncPositivitySet ρ n a_min m
    · rw [J_trunc_SNP_def, J_trunc_SNP_def, indicatorWithTop_of_mem hm_feas,
        indicatorWithTop_of_mem hv, add_zero, add_zero, WithTop.coe_le_coe]
      let h_projW : W := W.orthogonalProjectionOnto v.2.2
      have hproj_inner : ∀ w ∈ W, ⟪(h_projW : H), w⟫_ℝ = ⟪v.2.2, w⟫_ℝ := fun w hw ↦ by
        rw [Submodule.coe_orthogonalProjectionOnto_apply, W.inner_starProjection_left_eq_right,
          W.starProjection_eq_self_iff.mpr hw]
      have hproj_read : ∀ i : Fin n_D, PositiveSystem.causalReadoutSeq D.u (D.t i) (h_projW : H) =
          PositiveSystem.causalReadoutSeq D.u (D.t i) v.2.2 := fun i ↦ by
        rw [← inner_representerPhi D hu _ i, ← inner_representerPhi D hu v.2.2 i]
        exact hproj_inner _ (representerPhi_mem_range_reconstruct H D t_min m i)
      have hproj_eval : ∀ t ≤ m, (h_projW : H) t = v.2.2 t := fun t htm ↦ by
        rw [← RKHS.inner_seqKerFun _ t, ← RKHS.inner_seqKerFun v.2.2 t]
        exact hproj_inner _ (seqKerFun_mem_range_reconstruct H D t_min m ⟨t, Nat.lt_succ_of_le htm⟩)
      have hproj_feas : (v.1, v.2.1, (h_projW : H)) ∈ snpTruncPositivitySet ρ n a_min m := by
        have hv_f := mem_snpTruncPositivitySet_iff.mp hv
        rw [mem_snpTruncPositivitySet_iff]
        exact ⟨fun t htm ↦ by rw [hproj_eval t htm]; exact hv_f.1 t htm, hv_f.2.1, hv_f.2.2⟩
      have hproj_obj_le : objW (v.1, v.2.1, h_projW) ≤
          snpRegObjective D ρ n lam eps v.1 v.2.1 v.2.2 := by
        dsimp only [objW]; rw [snpRegObjective_apply, snpRegObjective_apply, snpEmpiricalLoss_apply,
          snpEmpiricalLoss_apply]
        have hloss_eq : (∑ i : Fin n_D, (D.y i - PositiveSystem.causalReadoutSeq D.u (D.t i)
              (snpDominantMode ρ n v.1 v.2.1) -
            PositiveSystem.causalReadoutSeq D.u (D.t i) (h_projW : H)) ^ 2) =
            ∑ i : Fin n_D, (D.y i - PositiveSystem.causalReadoutSeq D.u (D.t i)
                (snpDominantMode ρ n v.1 v.2.1) -
              PositiveSystem.causalReadoutSeq D.u (D.t i) v.2.2) ^ 2 :=
          Finset.sum_congr rfl fun i _ ↦ by rw [hproj_read i]
        have hnorm_le : ‖(h_projW : H)‖ ^ 2 ≤ ‖v.2.2‖ ^ 2 := by
          have hpyth := W.norm_sq_eq_add_norm_sq_starProjection v.2.2
          have hnn : 0 ≤ ‖Wᗮ.starProjection v.2.2‖ ^ 2 := sq_nonneg _
          rw [Submodule.coe_orthogonalProjectionOnto_apply]; linarith
        rw [hloss_eq]; nlinarith
      rcases le_or_gt (objW (v.1, v.2.1, h_projW)) M₀ with hle_M₀ | hgt_M₀
      · exact (hp_star_min ⟨hproj_feas, hle_M₀⟩).trans hproj_obj_le
      · exact hp_star_mem.2.trans (hgt_M₀.le.trans hproj_obj_le)
    · simp [J_trunc_SNP_def, hv]
  have huniq_trunc : ∀ v : (Fin n → ℝ) × (Fin n → ℝ) × H,
      IsMinOn (J_trunc_SNP D ρ n a_min lam eps m) Set.univ v → v = (aRe_m, aIm_m, h_m) := by
    intro v hv_min
    have hv_le := isMinOn_iff.mp hv_min (aRe_m, aIm_m, h_m) (Set.mem_univ _)
    have hv_feas : v ∈ snpTruncPositivitySet ρ n a_min m := by
      by_contra hnot
      rw [J_trunc_SNP_def, indicatorWithTop_of_notMem hnot, WithTop.add_top, J_trunc_SNP_def,
        indicatorWithTop_of_mem hm_feas, add_zero, top_le_iff] at hv_le
      exact WithTop.coe_ne_top hv_le
    rw [J_trunc_SNP_def, J_trunc_SNP_def, indicatorWithTop_of_mem hv_feas,
      indicatorWithTop_of_mem hm_feas, add_zero, add_zero, WithTop.coe_le_coe] at hv_le
    let v_mid : (Fin n → ℝ) × (Fin n → ℝ) × H :=
      ((1 / 2 : ℝ) • v.1 + (1 / 2 : ℝ) • aRe_m, (1 / 2 : ℝ) • v.2.1 + (1 / 2 : ℝ) • aIm_m,
        (1 / 2 : ℝ) • v.2.2 + (1 / 2 : ℝ) • h_m)
    have hv_f := mem_snpTruncPositivitySet_iff.mp hv_feas
    have hm_f := mem_snpTruncPositivitySet_iff.mp hm_feas
    have hmid_feas : v_mid ∈ snpTruncPositivitySet ρ n a_min m := by
      rw [mem_snpTruncPositivitySet_iff]
      refine ⟨fun t htm ↦ ?_, ?_, fun r ↦ ?_⟩
      · have ht_eval : v_mid.2.2 t = (1 / 2 : ℝ) * v.2.2 t + (1 / 2 : ℝ) * h_m t := by
          dsimp [v_mid]; rw [← RKHS.inner_seqKerFun _ t, inner_add_left, inner_smul_left,
            inner_smul_left, RKHS.inner_seqKerFun, RKHS.inner_seqKerFun]; simp
        have ht_dom : snpDominantMode ρ n v_mid.1 v_mid.2.1 t =
            (1 / 2 : ℝ) * snpDominantMode ρ n v.1 v.2.1 t +
              (1 / 2 : ℝ) * snpDominantMode ρ n aRe_m aIm_m t := by
          dsimp [v_mid]; simp only [snpDominantMode_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
        rw [ht_eval, ht_dom]; linarith [hv_f.1 t htm, hm_f.1 t htm]
      · dsimp [v_mid]; rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul,
          Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul]
        calc ((1 / 2 : ℝ) • (matVr n n *ᵥ v.2.1) + (1 / 2 : ℝ) • (matVr n n *ᵥ aIm_m)) +
              ((1 / 2 : ℝ) • (matVi n n *ᵥ v.1) + (1 / 2 : ℝ) • (matVi n n *ᵥ aRe_m))
            = (1 / 2 : ℝ) • (matVr n n *ᵥ v.2.1 + matVi n n *ᵥ v.1) +
                (1 / 2 : ℝ) • (matVr n n *ᵥ aIm_m + matVi n n *ᵥ aRe_m) := by
                simp only [smul_add]; abel
          _ = (1 / 2 : ℝ) • (0 : Fin n → ℝ) + (1 / 2 : ℝ) • (0 : Fin n → ℝ) := by
                rw [hv_f.2.1, hm_f.2.1]
          _ = 0 := by simp
      · dsimp [v_mid]; rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul,
          Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul]
        have hv_r := hv_f.2.2 r; have hm_r := hm_f.2.2 r
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hv_r hm_r ⊢; linarith
    have hmid_ge : snpRegObjective D ρ n lam eps aRe_m aIm_m h_m ≤
        snpRegObjective D ρ n lam eps v_mid.1 v_mid.2.1 v_mid.2.2 := by
      have h := isMinOn_iff.mp hmin_trunc v_mid (Set.mem_univ _)
      rwa [J_trunc_SNP_def, J_trunc_SNP_def, indicatorWithTop_of_mem hm_feas,
        indicatorWithTop_of_mem hmid_feas, add_zero, add_zero, WithTop.coe_le_coe] at h
    exact snp_strict_midpoint hn D hu hlam heps hexc hv_f.2.1 hm_f.2.1 hv_le hmid_ge
  have hqp_feas : IsSNPQPFeasible K D.u D.t ρ n a_min m aRe_m aIm_m x_m := by
    rw [isSNPQPFeasible_iff_trunc hKH D hu, ← hx_m_eq]; exact hm_feas
  have hqp_min : IsMinOn (fun p : (Fin n → ℝ) × (Fin n → ℝ) × (Fin (n_D + (m + 1)) → ℝ) ↦
        snpQPObjective K D ρ n lam eps m p.1 p.2.1 p.2.2)
      {p | IsSNPQPFeasible K D.u D.t ρ n a_min m p.1 p.2.1 p.2.2} (aRe_m, aIm_m, x_m) := by
    rw [isMinOn_iff]; intro p hp
    rw [snpQPObjective_eq_regObjective hKH D hu, snpQPObjective_eq_regObjective hKH D hu, ← hx_m_eq]
    have hp_trunc := (isSNPQPFeasible_iff_trunc hKH D hu ρ a_min m p.1 p.2.1 p.2.2).mp hp
    have h := isMinOn_iff.mp hmin_trunc
      (p.1, p.2.1, reconstructH H D t_min m p.2.2) (Set.mem_univ _)
    rwa [J_trunc_SNP_def, J_trunc_SNP_def, indicatorWithTop_of_mem hm_feas,
      indicatorWithTop_of_mem hp_trunc, add_zero, add_zero, WithTop.coe_le_coe] at h
  refine ⟨aRe_m, aIm_m, h_m, x_m, hm_feas, hmin_trunc, huniq_trunc, hx_m_eq, hqp_feas, hqp_min,
    fun aRe' aIm' x' hx'_feas hx'_min ↦ ?_⟩
  have hle1 := isMinOn_iff.mp hx'_min (aRe_m, aIm_m, x_m) hqp_feas
  have hx'_trunc := (isSNPQPFeasible_iff_trunc hKH D hu ρ a_min m aRe' aIm' x').mp hx'_feas
  have hmin_cand : IsMinOn (J_trunc_SNP D ρ n a_min lam eps m) Set.univ
      (aRe', aIm', reconstructH H D t_min m x') := by
    rw [isMinOn_iff]; intro w _
    refine le_trans ?_ (isMinOn_iff.mp hmin_trunc w (Set.mem_univ _))
    rw [J_trunc_SNP_def, J_trunc_SNP_def, indicatorWithTop_of_mem hx'_trunc,
      indicatorWithTop_of_mem hm_feas, add_zero, add_zero, WithTop.coe_le_coe]
    rwa [snpQPObjective_eq_regObjective hKH D hu, snpQPObjective_eq_regObjective hKH D hu,
      ← hx_m_eq] at hle1
  have heq := huniq_trunc (aRe', aIm', reconstructH H D t_min m x') hmin_cand
  exact ⟨congrArg Prod.fst heq, congrArg (fun z ↦ z.2.1) heq, congrArg (fun z ↦ z.2.2) heq⟩

/-- **Multiple Simple Dominant Poles Representer and QP Stabilization Theorem**
(`\label{prp:rep_posi_id_SNP}`): for $n \ge 1$, $\rho \in (0, 1)$, $a_{\min}, \lambda, \varepsilon
> 0$, finite-Hankel-rank sequence RKHS $(K, H)$ dominated by $\rho$, and finite-past input
satisfying `DomPoleExciting D ρ`:
1. At every constraint horizon $m \in \mathbb{N}$, the truncated infinite-dimensional objective
   `J_trunc_SNP` admits a unique minimizer $(a^{\mathrm{r}, m}, a^{\mathrm{i}, m}, h^{(m)})$, which
   admits a finite-dimensional representer `h_m = reconstructH H D t_min m x_m` solving the convex
   quadratic program `snpQPObjective` over `IsSNPQPFeasible` (and conversely every QP minimizer
   reconstructs $(a^{\mathrm{r}, m}, a^{\mathrm{i}, m}, h^{(m)})$);
2. There exists a threshold horizon $m^*$ such that for all $m \ge m^*$,
   $(a^{\mathrm{r}, m}, a^{\mathrm{i}, m}, h^{(m)})$ globally minimizes `J_F_SNP`, synthesizes an
   internally positive impulse response in $\mathscr{P}_\rho^{(n)} \subseteq \mathscr{P}$, and
   stabilizes identically for all $m_1, m_2 \ge m^*$. -/
theorem prp_rep_posi_id_SNP {K : ℕ → ℕ → ℝ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ℕ ℝ] {n_D n : ℕ} (hn : 0 < n)
    {ρ a_min lam eps : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (ha_min : 0 < a_min) (hlam : 0 < lam)
    (heps : 0 < eps) (hK_fhr : RKHS.IsFiniteHankelRankKernel K)
    (hKH : RKHS.IsSeqRKHS K H) (hdom : KernelDominated K ρ)
    {D : IdentificationData n_D} (hexc : DomPoleExciting D ρ) {t_min : ℤ}
    (hu : VanishesBefore D.u t_min) :
    (∀ m : ℕ, ∃ (aRe_m aIm_m : Fin n → ℝ) (h_m : H) (x_m : Fin (n_D + (m + 1)) → ℝ),
      (aRe_m, aIm_m, h_m) ∈ snpTruncPositivitySet ρ n a_min m ∧
      IsMinOn (J_trunc_SNP D ρ n a_min lam eps m) Set.univ (aRe_m, aIm_m, h_m) ∧
      (∀ v : (Fin n → ℝ) × (Fin n → ℝ) × H,
        IsMinOn (J_trunc_SNP D ρ n a_min lam eps m) Set.univ v → v = (aRe_m, aIm_m, h_m)) ∧
      h_m = reconstructH H D t_min m x_m ∧
      IsSNPQPFeasible K D.u D.t ρ n a_min m aRe_m aIm_m x_m ∧
      IsMinOn (fun p : (Fin n → ℝ) × (Fin n → ℝ) × (Fin (n_D + (m + 1)) → ℝ) ↦
          snpQPObjective K D ρ n lam eps m p.1 p.2.1 p.2.2)
        {p | IsSNPQPFeasible K D.u D.t ρ n a_min m p.1 p.2.1 p.2.2} (aRe_m, aIm_m, x_m) ∧
      (∀ (aRe' aIm' : Fin n → ℝ) (x' : Fin (n_D + (m + 1)) → ℝ),
        IsSNPQPFeasible K D.u D.t ρ n a_min m aRe' aIm' x' →
        IsMinOn (fun p : (Fin n → ℝ) × (Fin n → ℝ) × (Fin (n_D + (m + 1)) → ℝ) ↦
            snpQPObjective K D ρ n lam eps m p.1 p.2.1 p.2.2)
          {p | IsSNPQPFeasible K D.u D.t ρ n a_min m p.1 p.2.1 p.2.2} (aRe', aIm', x') →
        aRe' = aRe_m ∧ aIm' = aIm_m ∧ reconstructH H D t_min m x' = h_m)) ∧
    (∃ m_star : ℕ, ∀ (m : ℕ), m_star ≤ m →
      ∀ (aRe_m aIm_m : Fin n → ℝ) (h_m : H),
        IsMinOn (J_trunc_SNP D ρ n a_min lam eps m) Set.univ (aRe_m, aIm_m, h_m) →
        IsMinOn (J_F_SNP D ρ n a_min lam eps) Set.univ (aRe_m, aIm_m, h_m) ∧
        (fun t : ℕ ↦ snpDominantMode ρ n aRe_m aIm_m t + h_m t) ∈ cyclicDomPoleSet ρ n ∧
        (fun t : ℕ ↦ snpDominantMode ρ n aRe_m aIm_m t + h_m t) ∈ intPosSet ∧
        ∀ (m₂ : ℕ), m_star ≤ m₂ →
          ∀ (aRe₂ aIm₂ : Fin n → ℝ) (h₂ : H),
            IsMinOn (J_trunc_SNP D ρ n a_min lam eps m₂) Set.univ (aRe₂, aIm₂, h₂) →
            (aRe_m, aIm_m, h_m) = (aRe₂, aIm₂, h₂)) := by
  obtain ⟨⟨aRe₀, aIm₀⟩, ⟨hDFT_re, hDFT_im⟩, _⟩ := snp_dft_existsUnique hn (fun _ ↦ a_min)
  dsimp only at hDFT_re hDFT_im
  let v₀ : (Fin n → ℝ) × (Fin n → ℝ) × H := (aRe₀, aIm₀, (0 : H))
  have hVr_ge : ∀ r : Fin n, a_min ≤ (matVr n n *ᵥ aRe₀ + matVi n n *ᵥ aIm₀) r :=
    (snp_liminf_ge_iff_matVr_add_matVi_ge hρ0 hn aRe₀ aIm₀ a_min).mp fun t ↦ by
      rw [snpDominantMode_mulVec hn, mul_div_cancel_left₀ _ (pow_ne_zero t hρ0.ne')]
      have h0 := congrFun hDFT_re ⟨t % n, Nat.mod_lt t hn⟩; rw [Pi.sub_apply] at h0; rw [h0]
  have hv₀_all : v₀ ∈ snpAllPositivitySet ρ n a_min := by
    rw [mem_snpAllPositivitySet_iff]
    refine ⟨fun t ↦ ?_, (snp_imagConstraint_iff hρ0 hn aRe₀ aIm₀).mpr hDFT_im, hVr_ge⟩
    have h0 : (0 : H) t = 0 := by rw [← RKHS.inner_seqKerFun (0 : H) t, inner_zero_left]
    dsimp only [v₀]; rw [h0, zero_add, snpDominantMode_mulVec hn]
    have hre := congrFun hDFT_re ⟨t % n, Nat.mod_lt t hn⟩; rw [Pi.sub_apply] at hre; rw [hre]
    exact mul_nonneg (pow_nonneg hρ0.le t) ha_min.le
  have hv₀_trunc : ∀ m : ℕ, (aRe₀, aIm₀, (0 : H)) ∈ snpTruncPositivitySet ρ n a_min m := fun m ↦
    mem_snpTruncPositivitySet_iff.mpr
      ⟨fun t _ ↦ (mem_snpAllPositivitySet_iff.mp hv₀_all).1 t, hDFT_im, hVr_ge⟩
  let M₀ : ℝ := snpRegObjective D ρ n lam eps aRe₀ aIm₀ (0 : H)
  have htrunc_sol := snpTrunc_exists_unique_qp hn hlam heps hKH hexc hu hv₀_trunc
  refine ⟨htrunc_sol, ?_⟩
  obtain ⟨C, hC_nn, ρ_d, hρd0, hρd_lt, hK_bd⟩ := kernelDominated_iff.mp hdom
  let B_h : ℝ := Real.sqrt ((|M₀| + 1) / lam)
  have htail_tendsto : Filter.Tendsto (fun t : ℕ ↦ B_h * Real.sqrt C * (ρ_d / ρ) ^ t)
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hρd0.le hρ0.le)
      ((div_lt_one hρ0).mpr hρd_lt)).const_mul (B_h * Real.sqrt C)
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp htail_tendsto).2 a_min ha_min)
  refine ⟨T₀, fun m hm aRe_m aIm_m h_m hmin_m ↦ ?_⟩
  obtain ⟨aRe_w, aIm_w, h_w, x_w, hfeas_w, hmin_w, huniq_w, hx_w, _, _, _⟩ := htrunc_sol m
  have heq_w := huniq_w (aRe_m, aIm_m, h_m) hmin_m
  have haRe_eq : aRe_m = aRe_w := congrArg Prod.fst heq_w
  have haIm_eq : aIm_m = aIm_w := congrArg (fun z ↦ z.2.1) heq_w
  have hh_eq : h_m = h_w := congrArg (fun z ↦ z.2.2) heq_w
  subst haRe_eq haIm_eq hh_eq
  have hobj_le_M₀ : snpRegObjective D ρ n lam eps aRe_m aIm_m h_m ≤ M₀ := by
    have h := isMinOn_iff.mp hmin_w v₀ (Set.mem_univ _)
    rwa [J_trunc_SNP_def, J_trunc_SNP_def, indicatorWithTop_of_mem hfeas_w,
      indicatorWithTop_of_mem (hv₀_trunc m), add_zero, add_zero, WithTop.coe_le_coe] at h
  have hall_feas := snp_truncMin_mem_allPositivitySet hKH hn hρ0 hlam heps hC_nn hρd0
    hK_bd D M₀ T₀ hT₀ hm hfeas_w hobj_le_M₀
  obtain ⟨hall_1, _, _⟩ := mem_snpAllPositivitySet_iff.mp hall_feas
  have hfeas_f := mem_snpTruncPositivitySet_iff.mp hfeas_w
  have hh_fhr : h_m ∈ finiteRankSubspaceSet H := by
    rw [mem_finiteRankSubspaceSet_iff, hx_w]
    exact hasFiniteHankelRank_reconstructH hK_fhr hKH D t_min m x_w
  have hmin_J_F : IsMinOn (J_F_SNP D ρ n a_min lam eps) Set.univ (aRe_m, aIm_m, h_m) := by
    rw [isMinOn_iff]; intro w _
    by_cases hw : w ∈ snpAllPositivitySet ρ n a_min
    · have hw_f := mem_snpAllPositivitySet_iff.mp hw
      have hw_trunc : w ∈ snpTruncPositivitySet ρ n a_min m :=
        mem_snpTruncPositivitySet_iff.mpr
          ⟨fun t _ ↦ hw_f.1 t, (snp_imagConstraint_iff hρ0 hn w.1 w.2.1).mp hw_f.2.1, hw_f.2.2⟩
      have h := isMinOn_iff.mp hmin_w w (Set.mem_univ _)
      rw [J_trunc_SNP_def, J_trunc_SNP_def, indicatorWithTop_of_mem hfeas_w,
        indicatorWithTop_of_mem hw_trunc, add_zero, add_zero] at h
      rw [J_F_SNP_def, J_F_SNP_def, indicatorWithTop_of_mem hall_feas,
        indicatorWithTop_of_mem hh_fhr, indicatorWithTop_of_mem hw, add_zero, add_zero, add_zero]
      exact h.trans (le_add_of_nonneg_right (indicatorWithTop_nonneg _ _))
    · simp [J_F_SNP_def, hw]
  have hg_posSet : (fun t : ℕ ↦ snpDominantMode ρ n aRe_m aIm_m t + h_m t) ∈
      cyclicDomPoleSet ρ n := by
    have hf_mem := (mem_cyclicDomModeSet_iff_exists_dft hρ0 hρ1 hn).mpr ⟨aRe_m, aIm_m, hfeas_f.2.1,
      fun r ↦ ha_min.trans_le (hfeas_f.2.2 r), rfl⟩
    have hh_l1 : Memℓp (h_m : ℕ → ℝ) 1 := by
      rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun t ↦ ?_)
        ((summable_geometric_of_lt_one hρd0.le (hρd_lt.trans hρ1)).mul_left
          (‖h_m‖ * Real.sqrt C))
      simpa [Real.norm_eq_abs, mul_assoc] using
        abs_apply_le_norm_mul_sqrt_pow hKH hC_nn hρd0.le hK_bd h_m t
    have hf_ext_fhr := mem_extPosFiniteRankSet_iff.mp (mem_cyclicDomModeSet_iff.mp hf_mem).1
    have hf_l1 := (mem_extPosSet_iff_nonneg.mp hf_ext_fhr.1).1
    have hg_l1 : Memℓp (fun t : ℕ ↦ snpDominantMode ρ n aRe_m aIm_m t + h_m t) 1 := hf_l1.add hh_l1
    have hg_nn : ∀ t : ℕ, 0 ≤ snpDominantMode ρ n aRe_m aIm_m t + h_m t :=
      fun t ↦ by linarith [hall_1 t]
    have hg_fhr := hf_ext_fhr.2.add (mem_finiteRankSubspaceSet_iff.mp hh_fhr)
    have hh_lim : Filter.Tendsto (fun t : ℕ ↦ h_m t / ρ ^ t) Filter.atTop (nhds 0) := by
      have hgeom : Filter.Tendsto (fun t : ℕ ↦ ‖h_m‖ * Real.sqrt C * (ρ_d / ρ) ^ t)
          Filter.atTop (nhds 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hρd0.le hρ0.le)
          ((div_lt_one hρ0).mpr hρd_lt)).const_mul (‖h_m‖ * Real.sqrt C)
      refine tendsto_zero_iff_norm_tendsto_zero.mpr
        (squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ ?_) hgeom)
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hρ0 t), div_pow]
      calc |h_m t| / ρ ^ t ≤ (‖h_m‖ * (Real.sqrt C * ρ_d ^ t)) / ρ ^ t :=
            div_le_div_of_nonneg_right
              (abs_apply_le_norm_mul_sqrt_pow hKH hC_nn hρd0.le hK_bd h_m t) (pow_nonneg hρ0.le t)
        _ = ‖h_m‖ * Real.sqrt C * (ρ_d ^ t / ρ ^ t) := by ring
    exact mem_cyclicDomPoleSet_iff.mpr
      ⟨mem_extPosFiniteRankSet_iff.mpr ⟨mem_extPosSet_iff_nonneg.mpr ⟨hg_l1, hg_nn⟩, hg_fhr⟩,
        snpDominantMode ρ n aRe_m aIm_m, hf_mem, h_m, hh_l1, hh_lim, rfl⟩
  refine ⟨hmin_J_F, hg_posSet, cyclicDomPoleSet_subset_intPosSet hn hρ0 hρ1 hg_posSet, ?_⟩
  intro m₂ hm₂ aRe₂ aIm₂ h₂ hmin₂
  obtain ⟨aRe₂_w, aIm₂_w, h₂_w, _, hfeas₂_w, hmin₂_w, huniq₂_w, _, _, _, _⟩ := htrunc_sol m₂
  have heq₂ := huniq₂_w (aRe₂, aIm₂, h₂) hmin₂
  have hobj₂_le_M₀ : snpRegObjective D ρ n lam eps aRe₂_w aIm₂_w h₂_w ≤ M₀ := by
    have h := isMinOn_iff.mp hmin₂_w v₀ (Set.mem_univ _)
    rwa [J_trunc_SNP_def, J_trunc_SNP_def, indicatorWithTop_of_mem hfeas₂_w,
      indicatorWithTop_of_mem (hv₀_trunc m₂), add_zero, add_zero, WithTop.coe_le_coe] at h
  have hall₂_feas := snp_truncMin_mem_allPositivitySet hKH hn hρ0 hlam heps hC_nn hρd0
    hK_bd D M₀ T₀ hT₀ hm₂ hfeas₂_w hobj₂_le_M₀
  obtain ⟨hall₂_1, _, _⟩ := mem_snpAllPositivitySet_iff.mp hall₂_feas
  have hfeas₂_f := mem_snpTruncPositivitySet_iff.mp hfeas₂_w
  have hle_1to2 : snpRegObjective D ρ n lam eps aRe₂_w aIm₂_w h₂_w ≤
      snpRegObjective D ρ n lam eps aRe_m aIm_m h_m := by
    have hw1_m2 : (aRe_m, aIm_m, h_m) ∈ snpTruncPositivitySet ρ n a_min m₂ :=
      mem_snpTruncPositivitySet_iff.mpr ⟨fun t _ ↦ hall_1 t, hfeas_f.2.1, hfeas_f.2.2⟩
    have h := isMinOn_iff.mp hmin₂_w (aRe_m, aIm_m, h_m) (Set.mem_univ _)
    rwa [J_trunc_SNP_def, J_trunc_SNP_def, indicatorWithTop_of_mem hfeas₂_w,
      indicatorWithTop_of_mem hw1_m2, add_zero, add_zero, WithTop.coe_le_coe] at h
  have hmin_at_m : IsMinOn (J_trunc_SNP D ρ n a_min lam eps m) Set.univ
      (aRe₂_w, aIm₂_w, h₂_w) := by
    have hw2_m : (aRe₂_w, aIm₂_w, h₂_w) ∈ snpTruncPositivitySet ρ n a_min m :=
      mem_snpTruncPositivitySet_iff.mpr ⟨fun t _ ↦ hall₂_1 t, hfeas₂_f.2.1, hfeas₂_f.2.2⟩
    rw [isMinOn_iff]; intro w _
    refine le_trans ?_ (isMinOn_iff.mp hmin_w w (Set.mem_univ _))
    rwa [J_trunc_SNP_def, J_trunc_SNP_def, indicatorWithTop_of_mem hw2_m,
      indicatorWithTop_of_mem hfeas_w, add_zero, add_zero, WithTop.coe_le_coe]
  rw [heq₂, huniq_w (aRe₂_w, aIm₂_w, h₂_w) hmin_at_m]

/-! ### 6. Joint $n = 3$ Intended-Domain Non-Vacuity Witness -/

/-- Concrete $n = 3$ joint non-vacuity witness for `prp_rep_posi_id_SNP`: using $\rho = 1 / 2$,
`K = RKHS.tcKernel (1 / 16)` on `RKHS.SeqRKHS`, and unit-impulse dataset $n_{\mathscr{D}} = 1$,
all hypotheses of `prp_rep_posi_id_SNP` hold simultaneously at cyclotomic order $n = 3$. -/
theorem snp_three_joint_nonvacuity :
    ∃ (K : ℕ → ℕ → ℝ) (hK_psd : Matrix.PosSemidef (Matrix.of K))
      (D : IdentificationData 1) (m_star : ℕ),
      RKHS.IsFiniteHankelRankKernel K ∧
      RKHS.IsStableKernel K ∧
      KernelDominated K (1 / 2 : ℝ) ∧
      DomPoleExciting D (1 / 2 : ℝ) ∧
      VanishesBefore D.u 0 ∧
      ∀ (m : ℕ), m_star ≤ m →
        ∃ (aRe_m aIm_m : Fin 3 → ℝ) (h_m : RKHS.SeqRKHS K hK_psd),
          IsMinOn (J_trunc_SNP D (1 / 2) 3 (1 / 10) 1 1 m) Set.univ (aRe_m, aIm_m, h_m) ∧
          IsMinOn (J_F_SNP D (1 / 2) 3 (1 / 10) 1 1) Set.univ (aRe_m, aIm_m, h_m) ∧
          (fun t : ℕ ↦ snpDominantMode (1 / 2) 3 aRe_m aIm_m t + h_m t) ∈
            cyclicDomPoleSet (1 / 2) 3 ∧
          (fun t : ℕ ↦ snpDominantMode (1 / 2) 3 aRe_m aIm_m t + h_m t) ∈ intPosSet := by
  let K : ℕ → ℕ → ℝ := RKHS.tcKernel (1 / 16 : ℝ)
  have hK_mercer : RKHS.IsMercerKernel K :=
    RKHS.isMercerKernel_tcKernel (by norm_num) (by norm_num)
  have hK_psd : Matrix.PosSemidef (Matrix.of K) := hK_mercer.posSemidef
  let H := RKHS.SeqRKHS K hK_psd
  have hKH : RKHS.IsSeqRKHS K H := RKHS.isSeqRKHS_seqRKHS hK_psd
  have hK_fhr : RKHS.IsFiniteHankelRankKernel K :=
    RKHS.isFiniteHankelRankKernel_tcKernel (by norm_num) (by norm_num)
  have hK_stab : RKHS.IsStableKernel K :=
    RKHS.isStableKernel_tcKernel (by norm_num) (by norm_num)
  have hdom : KernelDominated K (1 / 2 : ℝ) := by
    rw [kernelDominated_iff]
    refine ⟨1, zero_le_one, 1 / 4, by norm_num, by norm_num, fun t ↦ ?_⟩
    change |RKHS.tcKernel (1 / 16 : ℝ) t t| ≤ 1 * (1 / 4 : ℝ) ^ (2 * t)
    rw [RKHS.tcKernel_self, one_mul, pow_mul, abs_of_nonneg (pow_nonneg (by norm_num) t)]; norm_num
  let D : IdentificationData 1 :=
    { u := fun k : ℤ ↦ if k = 0 then 1 else 0, t := ![0], y := ![1] }
  have hu0 : ∀ k : ℤ, k < 0 → D.u k = 0 :=
    fun _ hk ↦ ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (ne_of_lt hk)
  have hu : VanishesBefore D.u 0 := vanishesBefore_iff.mpr ⟨le_rfl, hu0⟩
  have hexc : DomPoleExciting D (1 / 2 : ℝ) := by
    rw [domPoleExciting_iff]; refine ⟨0, ?_⟩
    rw [PositiveSystem.causalReadoutSeq_eq_sum_of_vanishes_before hu0 (D.t 0)]
    have ht0 : D.t 0 = 0 := rfl
    rw [ht0]; norm_num [D, geomMode_apply]
  obtain ⟨htrunc, m_star, hm_star⟩ :=
    prp_rep_posi_id_SNP (H := H) (by decide : 0 < 3)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
      (by norm_num : (0 : ℝ) < 1 / 10) zero_lt_one zero_lt_one
      hK_fhr hKH hdom hexc hu
  refine ⟨K, hK_psd, D, m_star, hK_fhr, hK_stab, hdom, hexc, hu, fun m hm ↦ ?_⟩
  obtain ⟨aRe_m, aIm_m, h_m, _, _, hmin_m, _, _, _, _, _⟩ := htrunc m
  obtain ⟨hJF, hcyc, hint, _⟩ := hm_star m hm aRe_m aIm_m h_m hmin_m
  exact ⟨aRe_m, aIm_m, h_m, hmin_m, hJF, hcyc, hint⟩

end Papers.arxiv_2111_00407

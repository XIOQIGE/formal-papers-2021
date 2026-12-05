module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey Kudryavtsev, "On the nonlocal
   Darboux transformation for the stationary axially symmetric Schr\"odinger and Helmholtz
   equations", arXiv:2101.10654 (arXiv:2101.10654v1), https://arxiv.org/abs/2101.10654, DOI:
   https://doi.org/10.1134/S0021364021060084. Original paper copyright (c) 2021 Andrey
   Kudryavtsev, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2101_10654.Foundations

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Generalized Moutard Transformation and Twofold Superposition (`arXiv:2101.10654v1`)

Formalization of Eqs. (7)–(20) of A. G. Kudryavtsev, *On the nonlocal Darboux transformation for
the stationary axially symmetric Schrödinger and Helmholtz equations* (`arXiv:2101.10654v1`): the
$V = 0$ shift $s = -2h - \ln r$, transformed weight $\tilde{h} = -h - \ln r$, Eq. (9) Darboux
operator and intertwining with $\hat{L}(h)$, transformed Moutard potentials Eqs. (10) and (12),
transformed waves Eqs. (13)–(15), Moutard solution system Eqs. (16)–(17) with arbitrary-sign $C^2$
seed solutions and reciprocal solution $(r Y_h)^{-1}$, twofold superposition Eqs. (18)–(20) with
commutativity, $Y_i F^{-1}$ solutions, rectangular existence, and half-plane witnesses.

## Main declarations

* `Papers.arxiv_2101_10654.moutardShift`, `Papers.arxiv_2101_10654.moutardWeight`,
  `Papers.arxiv_2101_10654.darbouxAuxV_moutardShift`,
  `Papers.arxiv_2101_10654.moutardDarbouxOp`,
  `Papers.arxiv_2101_10654.moutardDarbouxOp_eq_firstOrderDarbouxOp`,
  `Papers.arxiv_2101_10654.nonlocalOp_moutardDarbouxOp`,
  `Papers.arxiv_2101_10654.isNonlocalSolOn_moutardDarbouxOp`.
* `Papers.arxiv_2101_10654.moutardPotential`,
  `Papers.arxiv_2101_10654.moutardPotentialOfWave`,
  `Papers.arxiv_2101_10654.fokkerPlanckPotential_moutardWeight_eq`,
  `Papers.arxiv_2101_10654.moutardPotentialOfWave_seedWave_eq`,
  `Papers.arxiv_2101_10654.moutardPotentialOfWave_eq`,
  `Papers.arxiv_2101_10654.moutardDarbouxOp_fst_mul_exp_moutardWeight`.
* `Papers.arxiv_2101_10654.moutardSystemFst`, `Papers.arxiv_2101_10654.moutardSystemSnd`,
  `Papers.arxiv_2101_10654.IsMoutardPairOn`,
  `Papers.arxiv_2101_10654.moutardSystem_eq_nonlocalOp`,
  `Papers.arxiv_2101_10654.schrodingerOp_of_isMoutardPairOn`,
  `Papers.arxiv_2101_10654.isSchrodingerSolOn_of_isMoutardPairOn`,
  `Papers.arxiv_2101_10654.isMoutardPairOn_inv_mul_self`,
  `Papers.arxiv_2101_10654.isSchrodingerSolOn_inv_mul_self`,
  `Papers.arxiv_2101_10654.exists_moutardSol_of_isSchrodingerSolOn`.
* `Papers.arxiv_2101_10654.doubleMoutardFactorCond`,
  `Papers.arxiv_2101_10654.doubleMoutardPotentialLog`,
  `Papers.arxiv_2101_10654.doubleMoutardPotentialExplicit`,
  `Papers.arxiv_2101_10654.doubleMoutardPotentialLog_eq_explicit`,
  `Papers.arxiv_2101_10654.doubleMoutardPotentialLog_eq_iterated`,
  `Papers.arxiv_2101_10654.doubleMoutardFactorCond_swap`,
  `Papers.arxiv_2101_10654.doubleMoutardPotentialLog_neg`,
  `Papers.arxiv_2101_10654.doubleMoutardPotentialExplicit_swap`,
  `Papers.arxiv_2101_10654.isSchrodingerSolOn_div_factor_fst`,
  `Papers.arxiv_2101_10654.isSchrodingerSolOn_div_factor_snd`,
  `Papers.arxiv_2101_10654.exists_doubleMoutardFactor`,
  `Papers.arxiv_2101_10654.isSchrodingerSolOn_doubleMoutard_witness`.

## Source correspondence

* `main.tex` (`arXiv:2101.10654v1`):
  ``–`` (`moutardShift`, `moutardWeight`, `darbouxAuxV_moutardShift`,
  `moutardDarbouxOp`, `moutardDarbouxOp_eq_firstOrderDarbouxOp`, `nonlocalOp_moutardDarbouxOp`,
  `isNonlocalSolOn_moutardDarbouxOp`),
  ``–`` (`moutardPotential`, `moutardPotentialOfWave`,
  `fokkerPlanckPotential_moutardWeight_eq`, `moutardPotentialOfWave_seedWave_eq`,
  `moutardPotentialOfWave_eq`), ``–``
  (`moutardDarbouxOp_fst_mul_exp_moutardWeight`, `isSchrodingerSolOn_exp_mul_of_isNonlocalSolOn`),
  ``–`` (`moutardSystemFst`, `moutardSystemSnd`, `IsMoutardPairOn`,
  `moutardSystem_eq_nonlocalOp`, `schrodingerOp_of_isMoutardPairOn`,
  `isSchrodingerSolOn_of_isMoutardPairOn`, `isMoutardPairOn_inv_mul_self`,
  `isSchrodingerSolOn_inv_mul_self`, `exists_moutardSol_of_isSchrodingerSolOn`),
  ``–`` (`doubleMoutardFactorCond`, `doubleMoutardPotentialLog`,
  `doubleMoutardPotentialExplicit`, `doubleMoutardPotentialLog_eq_explicit`,
  `doubleMoutardPotentialLog_eq_iterated`, `doubleMoutardFactorCond_swap`,
  `doubleMoutardPotentialLog_neg`, `doubleMoutardPotentialExplicit_swap`,
  `isSchrodingerSolOn_div_factor_fst`, `isSchrodingerSolOn_div_factor_snd`,
  `exists_doubleMoutardFactor`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2101_10654

open Filter Set TauCeti.PDE Topology
open scoped ContDiff Papers.arxiv_2101_10654

private lemma diff_div {f g : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) (h0 : g p ≠ 0) :
    DifferentiableAt ℝ (fun q ↦ f q / g q) p := by
  simpa only [div_eq_mul_inv] using hf.fun_mul (hg.fun_inv h0)

private lemma partialRho_partialRho_log {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : ContDiffAt ℝ 2 f p) (h0 : f p ≠ 0) :
    partialRho (partialRho (fun q ↦ Real.log (f q))) p =
      (partialRho (partialRho f) p * f p - partialRho f p ^ 2) / f p ^ 2 := by
  have hev : partialRho (fun q ↦ Real.log (f q)) =ᶠ[𝓝 p] fun q ↦ partialRho f q / f q := by
    filter_upwards [hf.eventually (by simp : (2 : ℕ∞ω) ≠ ∞),
      hf.continuousAt.eventually_ne h0] with q hfq hq0
    exact partialRho_log (hfq.differentiableAt (by norm_num)) hq0
  rw [partialRho_congr_nhds hev,
    partialRho_div (differentiableAt_partialRho hf) (hf.differentiableAt (by norm_num)) h0]; ring

private lemma partialZ_partialZ_log {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : ContDiffAt ℝ 2 f p) (h0 : f p ≠ 0) :
    partialZ (partialZ (fun q ↦ Real.log (f q))) p =
      (partialZ (partialZ f) p * f p - partialZ f p ^ 2) / f p ^ 2 := by
  have hev : partialZ (fun q ↦ Real.log (f q)) =ᶠ[𝓝 p] fun q ↦ partialZ f q / f q := by
    filter_upwards [hf.eventually (by simp : (2 : ℕ∞ω) ≠ ∞),
      hf.continuousAt.eventually_ne h0] with q hfq hq0
    exact partialZ_log (hfq.differentiableAt (by norm_num)) hq0
  rw [partialZ_congr_nhds hev,
    partialZ_div (differentiableAt_partialZ hf) (hf.differentiableAt (by norm_num)) h0]; ring

private lemma partialRho_partialRho_div {f g : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : ContDiffAt ℝ 2 f p) (hg : ContDiffAt ℝ 2 g p) (h0 : g p ≠ 0) :
    partialRho (partialRho (fun q ↦ f q / g q)) p =
      ((partialRho (partialRho f) p * g p - f p * partialRho (partialRho g) p) * g p -
        2 * partialRho g p * (partialRho f p * g p - f p * partialRho g p)) / g p ^ 3 := by
  have hf_d := hf.differentiableAt (by norm_num); have hg_d := hg.differentiableAt (by norm_num)
  have hfr_d := differentiableAt_partialRho hf; have hgr_d := differentiableAt_partialRho hg
  have hev : partialRho (fun q ↦ f q / g q) =ᶠ[𝓝 p]
      fun q ↦ (partialRho f q * g q - f q * partialRho g q) / g q ^ 2 := by
    filter_upwards [hf.eventually (by simp : (2 : ℕ∞ω) ≠ ∞),
      hg.eventually (by simp : (2 : ℕ∞ω) ≠ ∞), hg.continuousAt.eventually_ne h0]
      with q hfq hgq hq0
    exact partialRho_div (hfq.differentiableAt (by norm_num))
      (hgq.differentiableAt (by norm_num)) hq0
  rw [partialRho_congr_nhds hev,
    partialRho_div ((hfr_d.fun_mul hg_d).fun_sub (hf_d.fun_mul hgr_d))
      (hg_d.fun_pow 2) (pow_ne_zero 2 h0),
    partialRho_sub (hfr_d.fun_mul hg_d) (hf_d.fun_mul hgr_d),
    partialRho_mul hfr_d hg_d, partialRho_mul hf_d hgr_d, partialRho_pow 2 hg_d]
  field_simp [h0]; ring

private lemma partialZ_partialZ_div {f g : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : ContDiffAt ℝ 2 f p) (hg : ContDiffAt ℝ 2 g p) (h0 : g p ≠ 0) :
    partialZ (partialZ (fun q ↦ f q / g q)) p =
      ((partialZ (partialZ f) p * g p - f p * partialZ (partialZ g) p) * g p -
        2 * partialZ g p * (partialZ f p * g p - f p * partialZ g p)) / g p ^ 3 := by
  have hf_d := hf.differentiableAt (by norm_num); have hg_d := hg.differentiableAt (by norm_num)
  have hfz_d := differentiableAt_partialZ hf; have hgz_d := differentiableAt_partialZ hg
  have hev : partialZ (fun q ↦ f q / g q) =ᶠ[𝓝 p]
      fun q ↦ (partialZ f q * g q - f q * partialZ g q) / g q ^ 2 := by
    filter_upwards [hf.eventually (by simp : (2 : ℕ∞ω) ≠ ∞),
      hg.eventually (by simp : (2 : ℕ∞ω) ≠ ∞), hg.continuousAt.eventually_ne h0]
      with q hfq hgq hq0
    exact partialZ_div (hfq.differentiableAt (by norm_num))
      (hgq.differentiableAt (by norm_num)) hq0
  rw [partialZ_congr_nhds hev,
    partialZ_div ((hfz_d.fun_mul hg_d).fun_sub (hf_d.fun_mul hgz_d))
      (hg_d.fun_pow 2) (pow_ne_zero 2 h0),
    partialZ_sub (hfz_d.fun_mul hg_d) (hf_d.fun_mul hgz_d),
    partialZ_mul hfz_d hg_d, partialZ_mul hf_d hgz_d, partialZ_pow 2 hg_d]
  field_simp [h0]; ring

private lemma exists_wronskian_potential_rect {I J : Set ℝ}
    (hI : IsOpen I) (hIc : Convex ℝ I) (hJ : IsOpen J) (hJc : Convex ℝ J)
    (hsub : I ×ˢ J ⊆ meridionalHalfPlane) {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ I ×ˢ J)
    {u Y₁ Y₂ : ℝ × ℝ → ℝ} (c₀ : ℝ)
    (hY₁ : ContDiffOn ℝ 2 Y₁ (I ×ˢ J)) (hY₂ : ContDiffOn ℝ 2 Y₂ (I ×ˢ J))
    (hY₁_sol : IsSchrodingerSolOn u Y₁ (I ×ˢ J)) (hY₂_sol : IsSchrodingerSolOn u Y₂ (I ×ˢ J)) :
    ∃ F : ℝ × ℝ → ℝ, ContDiffOn ℝ 2 F (I ×ˢ J) ∧ F p₀ = c₀ ∧
      ∀ p ∈ I ×ˢ J,
        partialZ F p = p.1 * (partialRho Y₂ p * Y₁ p - Y₂ p * partialRho Y₁ p) ∧
        partialRho F p = -p.1 * (partialZ Y₂ p * Y₁ p - Y₂ p * partialZ Y₁ p) := by
  have hIJ : IsOpen (I ×ˢ J) := hI.prod hJ
  let A : ℝ × ℝ → ℝ := fun q ↦ -q.1 * (partialZ Y₂ q * Y₁ q - Y₂ q * partialZ Y₁ q)
  let B : ℝ × ℝ → ℝ := fun q ↦ q.1 * (partialRho Y₂ q * Y₁ q - Y₂ q * partialRho Y₁ q)
  have hY₁1 : ContDiffOn ℝ (1 : ℕ∞) Y₁ (I ×ˢ J) := hY₁.of_le (by norm_num)
  have hY₂1 : ContDiffOn ℝ (1 : ℕ∞) Y₂ (I ×ˢ J) := hY₂.of_le (by norm_num)
  have hA : ContDiffOn ℝ (1 : ℕ∞) A (I ×ˢ J) :=
    contDiffOn_fst.neg.mul (((partialZ_contDiffOn hIJ hY₂ (by norm_num)).mul hY₁1).sub
      (hY₂1.mul (partialZ_contDiffOn hIJ hY₁ (by norm_num))))
  have hB : ContDiffOn ℝ (1 : ℕ∞) B (I ×ˢ J) :=
    contDiffOn_fst.mul (((partialRho_contDiffOn hIJ hY₂ (by norm_num)).mul hY₁1).sub
      (hY₂1.mul (partialRho_contDiffOn hIJ hY₁ (by norm_num))))
  have hclosed : ∀ p ∈ I ×ˢ J, partialSnd A p = partialFst B p := fun p hp ↦ by
    have hp1 : 0 < p.1 := (mem_meridionalHalfPlane_iff p).mp (hsub hp)
    have h1 := hY₁.contDiffAt (hIJ.mem_nhds hp); have h2 := hY₂.contDiffAt (hIJ.mem_nhds hp)
    have h1d := h1.differentiableAt (by norm_num); have h2d := h2.differentiableAt (by norm_num)
    have h1r := differentiableAt_partialRho h1; have h1z := differentiableAt_partialZ h1
    have h2r := differentiableAt_partialRho h2; have h2z := differentiableAt_partialZ h2
    have hs1 := hY₁_sol p hp; have hs2 := hY₂_sol p hp
    rw [schrodingerOp_def, axisymmetricLaplacian_def] at hs1 hs2
    rw [← partialZ_eq_partialSnd, ← partialRho_eq_partialFst]; dsimp only [A, B]
    rw [partialZ_mul (differentiableAt_fst (𝕜 := ℝ)).fun_neg
        ((h2z.fun_mul h1d).fun_sub (h2d.fun_mul h1z)),
      partialZ_neg, partialZ_fst, partialZ_sub (h2z.fun_mul h1d) (h2d.fun_mul h1z),
      partialZ_mul h2z h1d, partialZ_mul h2d h1z,
      partialRho_mul (differentiableAt_fst (𝕜 := ℝ))
        ((h2r.fun_mul h1d).fun_sub (h2d.fun_mul h1r)),
      partialRho_fst, partialRho_sub (h2r.fun_mul h1d) (h2d.fun_mul h1r),
      partialRho_mul h2r h1d, partialRho_mul h2d h1r, ← sub_eq_zero]
    calc (-0 * (partialZ Y₂ p * Y₁ p - Y₂ p * partialZ Y₁ p) +
          -p.1 * ((partialZ (partialZ Y₂) p * Y₁ p + partialZ Y₂ p * partialZ Y₁ p) -
            (partialZ Y₂ p * partialZ Y₁ p + Y₂ p * partialZ (partialZ Y₁) p))) -
        (1 * (partialRho Y₂ p * Y₁ p - Y₂ p * partialRho Y₁ p) +
          p.1 * ((partialRho (partialRho Y₂) p * Y₁ p + partialRho Y₂ p * partialRho Y₁ p) -
            (partialRho Y₂ p * partialRho Y₁ p + Y₂ p * partialRho (partialRho Y₁) p)))
        = -p.1 * ((partialRho (partialRho Y₂) p + partialRho Y₂ p / p.1 +
            partialZ (partialZ Y₂) p - u p * Y₂ p) * Y₁ p -
            Y₂ p * (partialRho (partialRho Y₁) p + partialRho Y₁ p / p.1 +
              partialZ (partialZ Y₁) p - u p * Y₁ p)) := by field_simp [hp1.ne']; ring
      _ = 0 := by rw [hs1, hs2]; ring
  rcases p₀ with ⟨r₀, z₀⟩
  obtain ⟨F, hF_cd, hF_val, hF_fst, hF_snd⟩ :=
    exists_potential_of_closed_rect (n := 1) le_rfl hI hIc hJ hJc hp₀.1 hp₀.2 (c₀ := c₀)
      hA hB hclosed
  refine ⟨F, hF_cd.of_le (by norm_num), hF_val, fun p hp ↦ ?_⟩
  rw [partialZ_eq_partialSnd F p, partialRho_eq_partialFst F p, hF_snd p hp, hF_fst p hp]
  exact ⟨rfl, rfl⟩

/-! ### 1. Special case `V = 0` (`s = -2h - ln r`) and Eq. (9) Darboux operator -/

/-- Darboux weight shift $s(r, z) = -2 h(r, z) - \ln r$ for the $V = 0$ generalized Moutard case
of Eq. (8). -/
def moutardShift (h : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := -2 * h p - Real.log p.1
theorem moutardShift_def (h : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    moutardShift h p = -2 * h p - Real.log p.1 := rfl

/-- Transformed Fokker–Planck log-weight $\tilde{h}(r, z) = -h(r, z) - \ln r$ for the $V = 0$
generalized Moutard transformation. -/
def moutardWeight (h : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := -h p - Real.log p.1
theorem moutardWeight_def (h : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    moutardWeight h p = -h p - Real.log p.1 := rfl

@[simp, grind =] theorem add_moutardShift_eq_moutardWeight (h : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    h p + moutardShift h p = moutardWeight h p := by
  rw [moutardShift_def, moutardWeight_def]; ring

/-- The shift `moutardShift h` annihilates the auxiliary function `darbouxAuxV` of Eq. (8). -/
@[simp, grind =] theorem darbouxAuxV_moutardShift (h : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    darbouxAuxV h (moutardShift h) p = 0 := by
  rw [darbouxAuxV_def, moutardShift_def]; ring

private lemma partialRho_moutardWeight {h : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hp : p ∈ meridionalHalfPlane) (hh : DifferentiableAt ℝ h p) :
    partialRho (moutardWeight h) p = -partialRho h p - 1 / p.1 := by
  have hp1 : 0 < p.1 := (mem_meridionalHalfPlane_iff p).mp hp
  rw [show moutardWeight h = fun q ↦ -h q - Real.log q.1 from rfl,
    partialRho_sub hh.fun_neg ((differentiableAt_fst (𝕜 := ℝ)).log hp1.ne'),
    partialRho_neg, partialRho_log (differentiableAt_fst (𝕜 := ℝ)) hp1.ne', partialRho_fst]

private lemma partialZ_moutardWeight {h : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hp : p ∈ meridionalHalfPlane) (hh : DifferentiableAt ℝ h p) :
    partialZ (moutardWeight h) p = -partialZ h p := by
  have hp1 : 0 < p.1 := (mem_meridionalHalfPlane_iff p).mp hp
  rw [show moutardWeight h = fun q ↦ -h q - Real.log q.1 from rfl,
    partialZ_sub hh.fun_neg ((differentiableAt_fst (𝕜 := ℝ)).log hp1.ne'),
    partialZ_neg, partialZ_comp_fst, sub_zero]

private lemma partialRho_partialRho_moutardWeight {h : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hp : p ∈ meridionalHalfPlane) (hh : ContDiffAt ℝ 2 h p) :
    partialRho (partialRho (moutardWeight h)) p = -partialRho (partialRho h) p + 1 / p.1 ^ 2 := by
  have hp1 : 0 < p.1 := (mem_meridionalHalfPlane_iff p).mp hp
  have hev : partialRho (moutardWeight h) =ᶠ[𝓝 p] fun q ↦ -partialRho h q - 1 / q.1 := by
    filter_upwards [isOpen_meridionalHalfPlane.mem_nhds hp,
      hh.eventually (by simp : (2 : ℕ∞ω) ≠ ∞)] with q hqM hhq
    exact partialRho_moutardWeight hqM (hhq.differentiableAt (by norm_num))
  rw [partialRho_congr_nhds hev,
    partialRho_sub (differentiableAt_partialRho hh).fun_neg
      (diff_div (differentiableAt_const 1) (differentiableAt_fst (𝕜 := ℝ)) hp1.ne'),
    partialRho_neg,
    partialRho_div (differentiableAt_const 1) (differentiableAt_fst (𝕜 := ℝ)) hp1.ne',
    partialRho_const, partialRho_fst]; ring

private lemma partialZ_partialZ_moutardWeight {h : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hp : p ∈ meridionalHalfPlane) (hh : ContDiffAt ℝ 2 h p) :
    partialZ (partialZ (moutardWeight h)) p = -partialZ (partialZ h) p := by
  have hev : partialZ (moutardWeight h) =ᶠ[𝓝 p] fun q ↦ -partialZ h q := by
    filter_upwards [isOpen_meridionalHalfPlane.mem_nhds hp,
      hh.eventually (by simp : (2 : ℕ∞ω) ≠ ∞)] with q hqM hhq
    exact partialZ_moutardWeight hqM (hhq.differentiableAt (by norm_num))
  rw [partialZ_congr_nhds hev, partialZ_neg]

/-- Matrix Darboux operator $\hat{L}_D = r e^{2h} \begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix}$
from Eq. (9) for the $V = 0$ generalized Moutard transformation. -/
def moutardDarbouxOp (h : ℝ × ℝ → ℝ) (f : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)) :
    (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) :=
  (fun p ↦ p.1 * Real.exp (2 * h p) * f.2 p, fun p ↦ -(p.1 * Real.exp (2 * h p) * f.1 p))
theorem moutardDarbouxOp_def (h : ℝ × ℝ → ℝ) (f : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)) :
    moutardDarbouxOp h f =
      (fun p ↦ p.1 * Real.exp (2 * h p) * f.2 p,
       fun p ↦ -(p.1 * Real.exp (2 * h p) * f.1 p)) := rfl

@[simp, grind =] theorem moutardDarbouxOp_fst (h : ℝ × ℝ → ℝ)
    (f : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)) (p : ℝ × ℝ) :
    (moutardDarbouxOp h f).1 p = p.1 * Real.exp (2 * h p) * f.2 p := rfl
@[simp, grind =] theorem moutardDarbouxOp_snd (h : ℝ × ℝ → ℝ)
    (f : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)) (p : ℝ × ℝ) :
    (moutardDarbouxOp h f).2 p = -(p.1 * Real.exp (2 * h p) * f.1 p) := rfl

/-- Representation of `moutardDarbouxOp h` (Eq. (9)) as a zeroth-order specialization of
`firstOrderDarbouxOp`. -/
theorem moutardDarbouxOp_eq_firstOrderDarbouxOp (h : ℝ × ℝ → ℝ)
    (f : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)) :
    moutardDarbouxOp h f =
      firstOrderDarbouxOp
        (fun _ ↦ 0) (fun p ↦ p.1 * Real.exp (2 * h p))
        (fun p ↦ -(p.1 * Real.exp (2 * h p))) (fun _ ↦ 0)
        (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
        (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) f := by
  refine Prod.ext (funext fun p ↦ ?_) (funext fun p ↦ ?_)
  · rw [moutardDarbouxOp_fst, firstOrderDarbouxOp_fst]; ring
  · rw [moutardDarbouxOp_snd, firstOrderDarbouxOp_snd]; ring

/-- **Intertwining relation for the $V = 0$ Darboux operator (Eqs. (7)–(9))**: for any $C^1$ weight
`h` and $C^1$ pair `f = (f₁, f₂)` at `p ∈ meridionalHalfPlane`,
$\hat{L}(\tilde{h}) (\hat{L}_D f) = \hat{L}_D (\hat{L}(h) f)$ at `p` with $\tilde{h} = -h - \ln r$.
-/
theorem nonlocalOp_moutardDarbouxOp {h : ℝ × ℝ → ℝ} {f : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)}
    {p : ℝ × ℝ} (hp : p ∈ meridionalHalfPlane) (hh : ContDiffAt ℝ 1 h p)
    (hf1 : ContDiffAt ℝ 1 f.1 p) (hf2 : ContDiffAt ℝ 1 f.2 p) :
    (nonlocalOp (moutardWeight h) (moutardDarbouxOp h f)).1 p =
      (moutardDarbouxOp h (nonlocalOp h f)).1 p ∧
    (nonlocalOp (moutardWeight h) (moutardDarbouxOp h f)).2 p =
      (moutardDarbouxOp h (nonlocalOp h f)).2 p := by
  have hp1 : 0 < p.1 := (mem_meridionalHalfPlane_iff p).mp hp
  have hh_d := hh.differentiableAt one_ne_zero
  have hf1_d := hf1.differentiableAt one_ne_zero; have hf2_d := hf2.differentiableAt one_ne_zero
  have h2h_d : DifferentiableAt ℝ (fun q ↦ 2 * h q) p := (differentiableAt_const 2).fun_mul hh_d
  have hW_d : DifferentiableAt ℝ (fun q ↦ q.1 * Real.exp (2 * h q)) p :=
    (differentiableAt_fst (𝕜 := ℝ)).fun_mul h2h_d.exp
  have hWr : partialRho (fun q ↦ q.1 * Real.exp (2 * h q)) p =
      Real.exp (2 * h p) * (1 + 2 * p.1 * partialRho h p) := by
    rw [partialRho_mul (differentiableAt_fst (𝕜 := ℝ)) h2h_d.exp, partialRho_fst,
      partialRho_exp h2h_d, partialRho_const_mul]; ring
  have hWz : partialZ (fun q ↦ q.1 * Real.exp (2 * h q)) p =
      2 * p.1 * Real.exp (2 * h p) * partialZ h p := by
    rw [partialZ_mul (differentiableAt_fst (𝕜 := ℝ)) h2h_d.exp, partialZ_fst,
      partialZ_exp h2h_d, partialZ_const_mul]; ring
  have hg1r : partialRho (moutardDarbouxOp h f).1 p =
      Real.exp (2 * h p) * (1 + 2 * p.1 * partialRho h p) * f.2 p +
        p.1 * Real.exp (2 * h p) * partialRho f.2 p := by
    rw [show (moutardDarbouxOp h f).1 = fun q ↦ (q.1 * Real.exp (2 * h q)) * f.2 q from rfl,
      partialRho_mul hW_d hf2_d, hWr]
  have hg1z : partialZ (moutardDarbouxOp h f).1 p =
      2 * p.1 * Real.exp (2 * h p) * partialZ h p * f.2 p +
        p.1 * Real.exp (2 * h p) * partialZ f.2 p := by
    rw [show (moutardDarbouxOp h f).1 = fun q ↦ (q.1 * Real.exp (2 * h q)) * f.2 q from rfl,
      partialZ_mul hW_d hf2_d, hWz]
  have hg2r : partialRho (moutardDarbouxOp h f).2 p =
      -(Real.exp (2 * h p) * (1 + 2 * p.1 * partialRho h p) * f.1 p +
        p.1 * Real.exp (2 * h p) * partialRho f.1 p) := by
    rw [show (moutardDarbouxOp h f).2 = fun q ↦ -((q.1 * Real.exp (2 * h q)) * f.1 q) from rfl,
      partialRho_neg, partialRho_mul hW_d hf1_d, hWr]
  have hg2z : partialZ (moutardDarbouxOp h f).2 p =
      -(2 * p.1 * Real.exp (2 * h p) * partialZ h p * f.1 p +
        p.1 * Real.exp (2 * h p) * partialZ f.1 p) := by
    rw [show (moutardDarbouxOp h f).2 = fun q ↦ -((q.1 * Real.exp (2 * h q)) * f.1 q) from rfl,
      partialZ_neg, partialZ_mul hW_d hf1_d, hWz]
  rw [nonlocalOp_fst, nonlocalOp_snd, hg1r, hg1z, hg2r, hg2z,
    moutardDarbouxOp_fst, moutardDarbouxOp_fst, moutardDarbouxOp_snd,
    nonlocalOp_fst, nonlocalOp_snd,
    partialRho_moutardWeight hp hh_d, partialZ_moutardWeight hp hh_d]
  constructor <;> · field_simp [hp1.ne']; ring

/-- **Solution invariance under the Eq. (9) Darboux operator**: on an open subdomain
`Ω ⊆ meridionalHalfPlane`, if `h, f.1, f.2` are $C^1$ and `f` solves `IsNonlocalSolOn h f Ω`,
then `moutardDarbouxOp h f` solves `IsNonlocalSolOn (moutardWeight h) · Ω`. -/
theorem isNonlocalSolOn_moutardDarbouxOp {h : ℝ × ℝ → ℝ}
    {f : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)} {Ω : Set (ℝ × ℝ)}
    (hΩ : IsOpen Ω) (hΩsub : Ω ⊆ meridionalHalfPlane) (hh : ContDiffOn ℝ 1 h Ω)
    (hf1 : ContDiffOn ℝ 1 f.1 Ω) (hf2 : ContDiffOn ℝ 1 f.2 Ω)
    (hsol : IsNonlocalSolOn h f Ω) :
    IsNonlocalSolOn (moutardWeight h) (moutardDarbouxOp h f) Ω := by
  have hwt : (fun q ↦ h q + moutardShift h q) = moutardWeight h :=
    funext (add_moutardShift_eq_moutardWeight h)
  rw [← hwt, moutardDarbouxOp_eq_firstOrderDarbouxOp]
  refine isNonlocalSolOn_firstOrderDarbouxOp_of_intertwining _ _ _ _ _ _ _ _ _ _ _ _ hΩ hsol
    fun p hp ↦ ?_
  rw [hwt, ← moutardDarbouxOp_eq_firstOrderDarbouxOp, ← moutardDarbouxOp_eq_firstOrderDarbouxOp]
  exact nonlocalOp_moutardDarbouxOp (hΩsub hp) (hh.contDiffAt (hΩ.mem_nhds hp))
    (hf1.contDiffAt (hΩ.mem_nhds hp)) (hf2.contDiffAt (hΩ.mem_nhds hp))

/-! ### 2. Generalized Moutard potential (Eqs. (10), (12)) and solutions (Eqs. (13)–(17)) -/

/-- Transformed potential for the generalized Moutard transformation in terms of `h` (Eq. (10)):
$\tilde{u}(r, z) = u(r, z) + 2 h_{rr} + 2 h_{zz} - r^{-2}$. -/
def moutardPotential (u h : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  u p + 2 * partialRho (partialRho h) p + 2 * partialZ (partialZ h) p - 1 / p.1 ^ 2
theorem moutardPotential_def (u h : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    moutardPotential u h p =
      u p + 2 * partialRho (partialRho h) p + 2 * partialZ (partialZ h) p - 1 / p.1 ^ 2 := rfl

/-- Transformed potential for the generalized Moutard transformation in terms of a seed wave
function $Y_h$ (Eq. (12)):
$\tilde{u}(r, z) = u(r, z) - 2 (\ln Y_h)_{rr} + r^{-2} - 2 (\ln Y_h)_{zz}$. -/
def moutardPotentialOfWave (u Yh : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  u p - 2 * partialRho (partialRho (fun q ↦ Real.log (Yh q))) p + 1 / p.1 ^ 2 -
    2 * partialZ (partialZ (fun q ↦ Real.log (Yh q))) p
theorem moutardPotentialOfWave_def (u Yh : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    moutardPotentialOfWave u Yh p =
      u p - 2 * partialRho (partialRho (fun q ↦ Real.log (Yh q))) p + 1 / p.1 ^ 2 -
        2 * partialZ (partialZ (fun q ↦ Real.log (Yh q))) p := rfl

@[simp] theorem moutardPotentialOfWave_neg (u Yh : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    moutardPotentialOfWave u (fun q ↦ -Yh q) p = moutardPotentialOfWave u Yh p := by
  have hlog : (fun q ↦ Real.log (-Yh q)) = fun q ↦ Real.log (Yh q) :=
    funext fun q ↦ Real.log_neg_eq_log (Yh q)
  rw [moutardPotentialOfWave_def, moutardPotentialOfWave_def, hlog]

/-- **Transformed potential formula (Eq. (10))**: substituting $\tilde{h} = -h - \ln r$ into the
Fokker–Planck potential relation Eq. (4) produces `moutardPotential (fokkerPlanckPotential h) h`. -/
theorem fokkerPlanckPotential_moutardWeight_eq {h : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hp : p ∈ meridionalHalfPlane) (hh : ContDiffAt ℝ 2 h p) :
    fokkerPlanckPotential (moutardWeight h) p =
      moutardPotential (fokkerPlanckPotential h) h p := by
  have hp1 : 0 < p.1 := (mem_meridionalHalfPlane_iff p).mp hp
  have hh_d := hh.differentiableAt (by norm_num)
  rw [fokkerPlanckPotential_def, moutardPotential_def, fokkerPlanckPotential_def,
    partialRho_moutardWeight hp hh_d, partialZ_moutardWeight hp hh_d,
    partialRho_partialRho_moutardWeight hp hh, partialZ_partialZ_moutardWeight hp hh]
  field_simp [hp1.ne']; ring

/-- **Wave-function form of the transformed potential (Eq. (12))**: when $Y_h = r^{-1} e^{-h}$,
`moutardPotentialOfWave u (seedWave h)` coincides with `moutardPotential u h`. -/
theorem moutardPotentialOfWave_seedWave_eq {u h : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hp : p ∈ meridionalHalfPlane) (hh : ContDiffAt ℝ 2 h p) :
    moutardPotentialOfWave u (seedWave h) p = moutardPotential u h p := by
  have hlog_ev : (fun q ↦ Real.log (seedWave h q)) =ᶠ[𝓝 p] moutardWeight h := by
    filter_upwards [isOpen_meridionalHalfPlane.mem_nhds hp] with q hqM
    have hq1 : 0 < q.1 := (mem_meridionalHalfPlane_iff q).mp hqM
    rw [seedWave_def, moutardWeight_def,
      Real.log_mul (one_div_pos.mpr hq1).ne' (Real.exp_pos _).ne',
      Real.log_div one_ne_zero hq1.ne', Real.log_one, Real.log_exp]; ring
  rw [moutardPotentialOfWave_def, moutardPotential_def,
    partialRho_congr_nhds (hlog_ev.eventually_nhds.mono fun _ hq ↦ partialRho_congr_nhds hq),
    partialZ_congr_nhds (hlog_ev.eventually_nhds.mono fun _ hq ↦ partialZ_congr_nhds hq),
    partialRho_partialRho_moutardWeight hp hh, partialZ_partialZ_moutardWeight hp hh]; ring

/-- **Direct Fokker–Planck characterization of Eq. (12) without `h`**: for any $C^2$ nonvanishing
solution `Yh` of Eq. (1) with potential `u` at `p ∈ meridionalHalfPlane` (of either sign),
`moutardPotentialOfWave u Yh p = fokkerPlanckPotential (fun q ↦ Real.log (Yh q)) p`. -/
theorem moutardPotentialOfWave_eq {u Yh : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hp : p ∈ meridionalHalfPlane) (hYh : ContDiffAt ℝ 2 Yh p)
    (hYh0 : Yh p ≠ 0) (hsol : schrodingerOp u Yh p = 0) :
    moutardPotentialOfWave u Yh p = fokkerPlanckPotential (fun q ↦ Real.log (Yh q)) p := by
  have hp1 : 0 < p.1 := (mem_meridionalHalfPlane_iff p).mp hp
  have hYh_d := hYh.differentiableAt (by norm_num)
  rw [schrodingerOp_def, axisymmetricLaplacian_def] at hsol
  rw [moutardPotentialOfWave_def, fokkerPlanckPotential_def,
    partialRho_log hYh_d hYh0, partialZ_log hYh_d hYh0,
    partialRho_partialRho_log hYh hYh0, partialZ_partialZ_log hYh hYh0, ← sub_eq_zero]
  calc u p - 2 * ((partialRho (partialRho Yh) p * Yh p - partialRho Yh p ^ 2) / Yh p ^ 2) +
        1 / p.1 ^ 2 -
        2 * ((partialZ (partialZ Yh) p * Yh p - partialZ Yh p ^ 2) / Yh p ^ 2) -
      (-((partialRho (partialRho Yh) p * Yh p - partialRho Yh p ^ 2) / Yh p ^ 2) +
        (partialRho Yh p / Yh p) ^ 2 + partialRho Yh p / Yh p / p.1 + 1 / p.1 ^ 2 -
        (partialZ (partialZ Yh) p * Yh p - partialZ Yh p ^ 2) / Yh p ^ 2 +
        (partialZ Yh p / Yh p) ^ 2)
      = -(partialRho (partialRho Yh) p + partialRho Yh p / p.1 + partialZ (partialZ Yh) p -
          u p * Yh p) / Yh p := by field_simp [hp1.ne', hYh0]; ring
    _ = 0 := by rw [hsol]; ring

/-- **Transformed wave relation (Eqs. (13)–(15))**: multiplying $\tilde{P} = r e^{2h} Q$ by
$e^{\tilde{h}} = e^{-h - \ln r}$ yields $\tilde{Y} = e^h Q$ for $r > 0$. -/
theorem moutardDarbouxOp_fst_mul_exp_moutardWeight (h : ℝ × ℝ → ℝ)
    (f : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)) {p : ℝ × ℝ} (hp : 0 < p.1) :
    (moutardDarbouxOp h f).1 p * Real.exp (moutardWeight h p) = Real.exp (h p) * f.2 p := by
  rw [moutardDarbouxOp_fst, moutardWeight_def, sub_eq_add_neg, Real.exp_add, Real.exp_neg,
    Real.exp_neg, Real.exp_log hp]
  have hexp : Real.exp (2 * h p) * (Real.exp (h p))⁻¹ = Real.exp (h p) := by
    rw [← Real.exp_neg, ← Real.exp_add]; congr 1; ring
  calc p.1 * Real.exp (2 * h p) * f.2 p * ((Real.exp (h p))⁻¹ * p.1⁻¹)
      = (p.1 * p.1⁻¹) * (Real.exp (2 * h p) * (Real.exp (h p))⁻¹) * f.2 p := by ring
    _ = Real.exp (h p) * f.2 p := by rw [mul_inv_cancel₀ hp.ne', one_mul, hexp]

/-- **Darboux-to-Schrödinger wave transformation (Eqs. (9)–(15))**: if `(P, Q)` is a $C^2$ solution
of the nonlocal system Eqs. (5)–(6) for a $C^2$ weight `h` on an open `Ω ⊆ meridionalHalfPlane`,
then $\tilde{Y} = e^h Q$ solves Eq. (1) with `moutardPotential (fokkerPlanckPotential h) h`. -/
theorem isSchrodingerSolOn_exp_mul_of_isNonlocalSolOn {h P Q : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)}
    (hΩ : IsOpen Ω) (hΩsub : Ω ⊆ meridionalHalfPlane) (hh : ContDiffOn ℝ 2 h Ω)
    (hP : ContDiffOn ℝ 2 P Ω) (hQ : ContDiffOn ℝ 2 Q Ω)
    (hsol : IsNonlocalSolOn h (P, Q) Ω) :
    IsSchrodingerSolOn (moutardPotential (fokkerPlanckPotential h) h)
      (fun q ↦ Real.exp (h q) * Q q) Ω := by
  have hwt_cd : ContDiffOn ℝ 2 (moutardWeight h) Ω :=
    hh.neg.sub (contDiffOn_fst.log fun q hq ↦ ((mem_meridionalHalfPlane_iff q).mp (hΩsub hq)).ne')
  have hW_cd : ContDiffOn ℝ 2 (fun q ↦ q.1 * Real.exp (2 * h q)) Ω :=
    contDiffOn_fst.mul ((contDiffOn_const.mul hh).exp)
  have hsch := isSchrodingerSolOn_of_isNonlocalSolOn hΩ hΩsub hwt_cd (hW_cd.mul hQ)
    (hW_cd.mul hP).neg (fun p hp ↦ (fokkerPlanckPotential_moutardWeight_eq (hΩsub hp)
      (hh.contDiffAt (hΩ.mem_nhds hp))).symm)
    (isNonlocalSolOn_moutardDarbouxOp hΩ hΩsub (hh.of_le (by norm_num))
      (hP.of_le (by norm_num)) (hQ.of_le (by norm_num)) hsol)
  intro p hp
  rw [← schrodingerOp_congr_open hΩ (fun _ _ ↦ rfl)
    (fun q hq ↦ moutardDarbouxOp_fst_mul_exp_moutardWeight h (P, Q)
      ((mem_meridionalHalfPlane_iff q).mp (hΩsub hq))) hp]
  exact hsch p hp

/-- First residual of the generalized Moutard solution system (Eq. (16)):
$\partial_z (Y_h \tilde{Y}) - Y_h^2 \partial_r (Y / Y_h)$. -/
def moutardSystemFst (Yh Y Yt : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  partialZ (fun q ↦ Yh q * Yt q) p - Yh p ^ 2 * partialRho (fun q ↦ Y q / Yh q) p
theorem moutardSystemFst_def (Yh Y Yt : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    moutardSystemFst Yh Y Yt p =
      partialZ (fun q ↦ Yh q * Yt q) p - Yh p ^ 2 * partialRho (fun q ↦ Y q / Yh q) p := rfl

/-- Second residual of the generalized Moutard solution system (Eq. (17)):
$\partial_r (Y_h \tilde{Y}) + r^{-1} Y_h \tilde{Y} + Y_h^2 \partial_z (Y / Y_h)$. -/
def moutardSystemSnd (Yh Y Yt : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  partialRho (fun q ↦ Yh q * Yt q) p + (1 / p.1) * Yh p * Yt p +
    Yh p ^ 2 * partialZ (fun q ↦ Y q / Yh q) p
theorem moutardSystemSnd_def (Yh Y Yt : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    moutardSystemSnd Yh Y Yt p =
      partialRho (fun q ↦ Yh q * Yt q) p + (1 / p.1) * Yh p * Yt p +
        Yh p ^ 2 * partialZ (fun q ↦ Y q / Yh q) p := rfl

/-- Predicate stating that `(Yh, Y, Yt)` satisfies the generalized Moutard system Eqs. (16)–(17)
on `Ω`. -/
def IsMoutardPairOn (Yh Y Yt : ℝ × ℝ → ℝ) (Ω : Set (ℝ × ℝ)) : Prop :=
  ∀ p ∈ Ω, moutardSystemFst Yh Y Yt p = 0 ∧ moutardSystemSnd Yh Y Yt p = 0
theorem isMoutardPairOn_def (Yh Y Yt : ℝ × ℝ → ℝ) (Ω : Set (ℝ × ℝ)) :
    IsMoutardPairOn Yh Y Yt Ω ↔
      ∀ p ∈ Ω, moutardSystemFst Yh Y Yt p = 0 ∧ moutardSystemSnd Yh Y Yt p = 0 := Iff.rfl
@[simp, grind =] theorem isMoutardPairOn_iff (Yh Y Yt : ℝ × ℝ → ℝ) (Ω : Set (ℝ × ℝ)) :
    IsMoutardPairOn Yh Y Yt Ω ↔
      ∀ p ∈ Ω, moutardSystemFst Yh Y Yt p = 0 ∧ moutardSystemSnd Yh Y Yt p = 0 := Iff.rfl

/-- Monotonicity of `IsMoutardPairOn` under subset inclusion. -/
theorem IsMoutardPairOn.mono {Yh Y Yt : ℝ × ℝ → ℝ} {Ω₁ Ω₂ : Set (ℝ × ℝ)}
    (h : IsMoutardPairOn Yh Y Yt Ω₂) (hsub : Ω₁ ⊆ Ω₂) : IsMoutardPairOn Yh Y Yt Ω₁ :=
  fun p hp ↦ h p (hsub hp)

/-- **Equivalence between Eqs. (16)–(17) and Eqs. (5)–(6)**: for $Y_h = r^{-1} e^{-h}$,
$P = Y e^{-h}$, $Q = \tilde{Y} e^{-h}$, the residuals of `moutardSystemFst` and `moutardSystemSnd`
equal $-r^{-1} (\hat{L}(h)(P, Q))_1$ and $r^{-1} (\hat{L}(h)(P, Q))_2$. -/
theorem moutardSystem_eq_nonlocalOp {h Y Yt : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hp : p ∈ meridionalHalfPlane) (hh : ContDiffAt ℝ 1 h p)
    (hY : ContDiffAt ℝ 1 Y p) (hYt : ContDiffAt ℝ 1 Yt p) :
    moutardSystemFst (seedWave h) Y Yt p =
      -(1 / p.1) * (nonlocalOp h (fun q ↦ Y q * Real.exp (-h q),
        fun q ↦ Yt q * Real.exp (-h q))).1 p ∧
    moutardSystemSnd (seedWave h) Y Yt p =
      (1 / p.1) * (nonlocalOp h (fun q ↦ Y q * Real.exp (-h q),
        fun q ↦ Yt q * Real.exp (-h q))).2 p := by
  have hp1 : 0 < p.1 := (mem_meridionalHalfPlane_iff p).mp hp
  have hh_d := hh.differentiableAt one_ne_zero
  have hY_d := hY.differentiableAt one_ne_zero; have hYt_d := hYt.differentiableAt one_ne_zero
  have hinv_d : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ 1 / q.1) p :=
    diff_div (differentiableAt_const 1) (differentiableAt_fst (𝕜 := ℝ)) hp1.ne'
  have hseed_d : DifferentiableAt ℝ (seedWave h) p := hinv_d.fun_mul hh_d.fun_neg.exp
  have hseed0 : seedWave h p ≠ 0 := (seedWave_pos hp).ne'
  have hseed_r : partialRho (seedWave h) p =
      (-1 / p.1 ^ 2 - (1 / p.1) * partialRho h p) * Real.exp (-h p) := by
    rw [show seedWave h = fun q ↦ (1 / q.1) * Real.exp (-h q) from rfl,
      partialRho_mul hinv_d hh_d.fun_neg.exp,
      partialRho_div (differentiableAt_const 1) (differentiableAt_fst (𝕜 := ℝ)) hp1.ne',
      partialRho_const, partialRho_fst, partialRho_exp hh_d.fun_neg, partialRho_neg]; ring
  have hseed_z : partialZ (seedWave h) p = -(1 / p.1) * partialZ h p * Real.exp (-h p) := by
    rw [show seedWave h = fun q ↦ (1 / q.1) * Real.exp (-h q) from rfl,
      partialZ_mul hinv_d hh_d.fun_neg.exp, partialZ_comp_fst,
      partialZ_exp hh_d.fun_neg, partialZ_neg]; ring
  rw [moutardSystemFst_def, moutardSystemSnd_def, nonlocalOp_fst, nonlocalOp_snd,
    partialZ_mul hseed_d hYt_d, partialRho_mul hseed_d hYt_d,
    partialRho_div hY_d hseed_d hseed0, partialZ_div hY_d hseed_d hseed0,
    partialRho_mul hY_d hh_d.fun_neg.exp, partialZ_mul hY_d hh_d.fun_neg.exp,
    partialRho_mul hYt_d hh_d.fun_neg.exp, partialZ_mul hYt_d hh_d.fun_neg.exp,
    partialRho_exp hh_d.fun_neg, partialZ_exp hh_d.fun_neg,
    partialRho_neg, partialZ_neg, hseed_r, hseed_z, seedWave_def]
  have hexp0 : Real.exp (-h p) ≠ 0 := (Real.exp_pos _).ne'
  constructor <;> · field_simp [hp1.ne', hexp0]; ring

/-- **One-step generalized Moutard theorem (pointwise form, Eqs. (16)–(17))**: for any $C^2$
functions `Yh, Y, Yt` at `p ∈ Ω ∩ meridionalHalfPlane` (`Ω` open) with `Yh p ≠ 0` (arbitrary sign),
if `Yh` solves Eq. (1) with potential `u` at `p` and `(Yh, Y, Yt)` solves Eqs. (16)–(17) on `Ω`,
then `Yt` solves Eq. (1) with transformed potential `moutardPotentialOfWave u Yh` at `p`. -/
theorem schrodingerOp_of_isMoutardPairOn {u Yh Y Yt : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)}
    {p : ℝ × ℝ} (hΩ : IsOpen Ω) (hp : p ∈ Ω) (hpM : p ∈ meridionalHalfPlane)
    (hYh : ContDiffAt ℝ 2 Yh p) (hY : ContDiffAt ℝ 2 Y p) (hYt : ContDiffAt ℝ 2 Yt p)
    (hYh0 : Yh p ≠ 0) (hYh_sol : schrodingerOp u Yh p = 0)
    (hpair : IsMoutardPairOn Yh Y Yt Ω) :
    schrodingerOp (moutardPotentialOfWave u Yh) Yt p = 0 := by
  have hp1 : 0 < p.1 := (mem_meridionalHalfPlane_iff p).mp hpM
  have hYh_d := hYh.differentiableAt (by norm_num); have hYt_d := hYt.differentiableAt (by norm_num)
  have hYhr_d := differentiableAt_partialRho hYh; have hYhz_d := differentiableAt_partialZ hYh
  have hYtr_d := differentiableAt_partialRho hYt; have hYtz_d := differentiableAt_partialZ hYt
  have hsymm : partialRho (partialZ (fun q ↦ Y q / Yh q)) p =
      partialZ (partialRho (fun q ↦ Y q / Yh q)) p := partialRho_partialZ_comm (hY.div hYh hYh0)
  have hYr_ev : partialRho (fun q ↦ Y q / Yh q) =ᶠ[𝓝 p]
      fun q ↦ (partialZ Yh q * Yt q + Yh q * partialZ Yt q) / Yh q ^ 2 := by
    filter_upwards [hΩ.mem_nhds hp, hYh.eventually (by simp : (2 : ℕ∞ω) ≠ ∞),
      hYt.eventually (by simp : (2 : ℕ∞ω) ≠ ∞), hYh.continuousAt.eventually_ne hYh0]
      with q hq hYhq hYtq hq0
    have h1 := (hpair q hq).1
    rw [moutardSystemFst_def, partialZ_mul (hYhq.differentiableAt (by norm_num))
      (hYtq.differentiableAt (by norm_num))] at h1
    rw [eq_div_iff (pow_ne_zero 2 hq0)]; linarith
  have hYz_ev : partialZ (fun q ↦ Y q / Yh q) =ᶠ[𝓝 p]
      fun q ↦ -((partialRho Yh q * Yt q + Yh q * partialRho Yt q) +
        (1 / q.1) * Yh q * Yt q) / Yh q ^ 2 := by
    filter_upwards [hΩ.mem_nhds hp, hYh.eventually (by simp : (2 : ℕ∞ω) ≠ ∞),
      hYt.eventually (by simp : (2 : ℕ∞ω) ≠ ∞), hYh.continuousAt.eventually_ne hYh0]
      with q hq hYhq hYtq hq0
    have h2 := (hpair q hq).2
    rw [moutardSystemSnd_def, partialRho_mul (hYhq.differentiableAt (by norm_num))
      (hYtq.differentiableAt (by norm_num))] at h2
    rw [eq_div_iff (pow_ne_zero 2 hq0)]; linarith
  have hinv_d : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ 1 / q.1) p :=
    diff_div (differentiableAt_const 1) (differentiableAt_fst (𝕜 := ℝ)) hp1.ne'
  have hB1_d := (hYhr_d.fun_mul hYt_d).fun_add (hYh_d.fun_mul hYtr_d)
  have hB2_d := (hinv_d.fun_mul hYh_d).fun_mul hYt_d
  have hinv_r : partialRho (fun q : ℝ × ℝ ↦ 1 / q.1) p = -1 / p.1 ^ 2 := by
    rw [partialRho_div (differentiableAt_const 1) (differentiableAt_fst (𝕜 := ℝ)) hp1.ne',
      partialRho_const, partialRho_fst]; ring
  have hZ : partialZ (partialRho (fun q ↦ Y q / Yh q)) p =
      ((partialZ (partialZ Yh) p * Yt p + 2 * partialZ Yh p * partialZ Yt p +
          Yh p * partialZ (partialZ Yt) p) * Yh p ^ 2 -
        (partialZ Yh p * Yt p + Yh p * partialZ Yt p) * (2 * Yh p * partialZ Yh p)) /
        (Yh p ^ 2) ^ 2 := by
    rw [partialZ_congr_nhds hYr_ev,
      partialZ_div ((hYhz_d.fun_mul hYt_d).fun_add (hYh_d.fun_mul hYtz_d))
        (hYh_d.fun_pow 2) (pow_ne_zero 2 hYh0),
      partialZ_fun_add (hYhz_d.fun_mul hYt_d) (hYh_d.fun_mul hYtz_d),
      partialZ_mul hYhz_d hYt_d, partialZ_mul hYh_d hYtz_d, partialZ_pow 2 hYh_d]; ring
  have hR : partialRho (partialZ (fun q ↦ Y q / Yh q)) p =
      (-((partialRho (partialRho Yh) p * Yt p + 2 * partialRho Yh p * partialRho Yt p +
            Yh p * partialRho (partialRho Yt) p) +
          ((-1 / p.1 ^ 2) * Yh p * Yt p + (1 / p.1) * partialRho Yh p * Yt p +
            (1 / p.1) * Yh p * partialRho Yt p)) * Yh p ^ 2 -
        (-((partialRho Yh p * Yt p + Yh p * partialRho Yt p) + (1 / p.1) * Yh p * Yt p)) *
          (2 * Yh p * partialRho Yh p)) / (Yh p ^ 2) ^ 2 := by
    rw [partialRho_congr_nhds hYz_ev,
      partialRho_div (hB1_d.fun_add hB2_d).fun_neg (hYh_d.fun_pow 2) (pow_ne_zero 2 hYh0),
      partialRho_neg, partialRho_fun_add hB1_d hB2_d,
      partialRho_fun_add (hYhr_d.fun_mul hYt_d) (hYh_d.fun_mul hYtr_d),
      partialRho_mul hYhr_d hYt_d, partialRho_mul hYh_d hYtr_d,
      partialRho_mul (hinv_d.fun_mul hYh_d) hYt_d, partialRho_mul hinv_d hYh_d,
      hinv_r, partialRho_pow 2 hYh_d]; ring
  rw [hR, hZ] at hsymm
  rw [schrodingerOp_def, axisymmetricLaplacian_def, moutardPotentialOfWave_def,
    partialRho_partialRho_log hYh hYh0, partialZ_partialZ_log hYh hYh0]
  rw [schrodingerOp_def, axisymmetricLaplacian_def] at hYh_sol
  have hcomb : partialRho (partialRho Yt) p + partialRho Yt p / p.1 + partialZ (partialZ Yt) p -
      (u p - 2 * ((partialRho (partialRho Yh) p * Yh p - partialRho Yh p ^ 2) / Yh p ^ 2) +
        1 / p.1 ^ 2 -
        2 * ((partialZ (partialZ Yh) p * Yh p - partialZ Yh p ^ 2) / Yh p ^ 2)) * Yt p =
      Yh p * (((partialZ (partialZ Yh) p * Yt p + 2 * partialZ Yh p * partialZ Yt p +
          Yh p * partialZ (partialZ Yt) p) * Yh p ^ 2 -
        (partialZ Yh p * Yt p + Yh p * partialZ Yt p) * (2 * Yh p * partialZ Yh p)) /
        (Yh p ^ 2) ^ 2 -
      (-((partialRho (partialRho Yh) p * Yt p + 2 * partialRho Yh p * partialRho Yt p +
            Yh p * partialRho (partialRho Yt) p) +
          ((-1 / p.1 ^ 2) * Yh p * Yt p + (1 / p.1) * partialRho Yh p * Yt p +
            (1 / p.1) * Yh p * partialRho Yt p)) * Yh p ^ 2 -
        (-((partialRho Yh p * Yt p + Yh p * partialRho Yt p) + (1 / p.1) * Yh p * Yt p)) *
          (2 * Yh p * partialRho Yh p)) / (Yh p ^ 2) ^ 2) +
      (Yt p / Yh p) * (partialRho (partialRho Yh) p + partialRho Yh p / p.1 +
        partialZ (partialZ Yh) p - u p * Yh p) := by field_simp [hp1.ne', hYh0]; ring
  rw [hcomb, ← hsymm, sub_self, hYh_sol]; ring

/-- **One-step generalized Moutard theorem on an open domain (Eqs. (16)–(17))**: on an open
subdomain `Ω ⊆ meridionalHalfPlane`, if `Yh, Y, Yt` are $C^2$ on `Ω` with `Yh` nonvanishing on `Ω`,
`Yh` solves Eq. (1) with potential `u`, and `(Yh, Y, Yt)` solves Eqs. (16)–(17) on `Ω`, then `Yt`
solves Eq. (1) with potential `moutardPotentialOfWave u Yh` on `Ω`. -/
theorem isSchrodingerSolOn_of_isMoutardPairOn {u Yh Y Yt : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)}
    (hΩ : IsOpen Ω) (hΩsub : Ω ⊆ meridionalHalfPlane)
    (hYh : ContDiffOn ℝ 2 Yh Ω) (hY : ContDiffOn ℝ 2 Y Ω) (hYt : ContDiffOn ℝ 2 Yt Ω)
    (hYh0 : ∀ p ∈ Ω, Yh p ≠ 0) (hYh_sol : IsSchrodingerSolOn u Yh Ω)
    (hpair : IsMoutardPairOn Yh Y Yt Ω) :
    IsSchrodingerSolOn (moutardPotentialOfWave u Yh) Yt Ω := fun p hp ↦
  schrodingerOp_of_isMoutardPairOn hΩ hp (hΩsub hp)
    (hYh.contDiffAt (hΩ.mem_nhds hp)) (hY.contDiffAt (hΩ.mem_nhds hp))
    (hYt.contDiffAt (hΩ.mem_nhds hp)) (hYh0 p hp) (hYh_sol p hp) hpair

/-- **Simple reciprocal seed solution of Eqs. (16)–(17)**: taking $Y = Y_h$, the function
$\tilde{Y}(r, z) = (r Y_h(r, z))^{-1}$ solves Eqs. (16)–(17) on any open `Ω ⊆ meridionalHalfPlane`
where `Yh` does not vanish. -/
theorem isMoutardPairOn_inv_mul_self {Yh : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)}
    (hΩ : IsOpen Ω) (hΩsub : Ω ⊆ meridionalHalfPlane) (hYh0 : ∀ p ∈ Ω, Yh p ≠ 0) :
    IsMoutardPairOn Yh Yh (fun q ↦ (q.1 * Yh q)⁻¹) Ω := by
  intro p hp
  have hp1 : 0 < p.1 := (mem_meridionalHalfPlane_iff p).mp (hΩsub hp)
  have hprod : EqOn (fun q ↦ Yh q * (q.1 * Yh q)⁻¹) (fun q ↦ q.1⁻¹) Ω := fun q hq ↦ by
    have hq1 : 0 < q.1 := (mem_meridionalHalfPlane_iff q).mp (hΩsub hq)
    field_simp [hq1.ne', hYh0 q hq]
  have hquot : EqOn (fun q ↦ Yh q / Yh q) (fun _ ↦ (1 : ℝ)) Ω := fun q hq ↦ div_self (hYh0 q hq)
  rw [moutardSystemFst_def, moutardSystemSnd_def,
    partialZ_congr_open hΩ hprod hp, partialRho_congr_open hΩ hprod hp,
    partialRho_congr_open hΩ hquot hp, partialZ_congr_open hΩ hquot hp,
    partialZ_comp_fst, partialRho_const, partialZ_const,
    partialRho_inv (differentiableAt_fst (𝕜 := ℝ)) hp1.ne', partialRho_fst]
  exact ⟨by ring, by field_simp [hp1.ne', hYh0 p hp]; ring⟩

/-- Pointwise Schrödinger verification for the reciprocal seed wave $\tilde{Y} = (r Y_h)^{-1}$. -/
theorem schrodingerOp_inv_mul_self {u Yh : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hp : p ∈ meridionalHalfPlane) (hYh : ContDiffAt ℝ 2 Yh p)
    (hYh0 : Yh p ≠ 0) (hsol : schrodingerOp u Yh p = 0) :
    schrodingerOp (moutardPotentialOfWave u Yh) (fun q ↦ (q.1 * Yh q)⁻¹) p = 0 := by
  have hp1 : 0 < p.1 := (mem_meridionalHalfPlane_iff p).mp hp
  have hmem : {q : ℝ × ℝ | 0 < q.1 ∧ Yh q ≠ 0} ∈ 𝓝 p :=
    Filter.inter_mem (isOpen_meridionalHalfPlane.mem_nhds hp) (hYh.continuousAt.eventually_ne hYh0)
  obtain ⟨U, hUsub, hUopen, hpU⟩ := mem_nhds_iff.mp hmem
  exact schrodingerOp_of_isMoutardPairOn hUopen hpU hp hYh hYh
    ((contDiffAt_fst.mul hYh).inv (mul_ne_zero hp1.ne' hYh0)) hYh0 hsol
    (isMoutardPairOn_inv_mul_self hUopen (fun q hq ↦ (hUsub hq).1) (fun q hq ↦ (hUsub hq).2))

/-- On an open subdomain `Ω ⊆ meridionalHalfPlane`, if `Yh` is a nonvanishing $C^2$ solution of
Eq. (1) with potential `u`, then $\tilde{Y} = (r Y_h)^{-1}$ solves Eq. (1) with transformed
potential `moutardPotentialOfWave u Yh` on `Ω`. -/
theorem isSchrodingerSolOn_inv_mul_self {u Yh : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)}
    (hΩ : IsOpen Ω) (hΩsub : Ω ⊆ meridionalHalfPlane) (hYh : ContDiffOn ℝ 2 Yh Ω)
    (hYh0 : ∀ p ∈ Ω, Yh p ≠ 0) (hsol : IsSchrodingerSolOn u Yh Ω) :
    IsSchrodingerSolOn (moutardPotentialOfWave u Yh) (fun q ↦ (q.1 * Yh q)⁻¹) Ω := fun p hp ↦
  schrodingerOp_inv_mul_self (hΩsub hp) (hYh.contDiffAt (hΩ.mem_nhds hp)) (hYh0 p hp) (hsol p hp)

/-! ### 3. Superposition of two generalized Moutard transformations (Eqs. (18)–(20)) -/

/-- Superposition compatibility system for the factor function `F` (Eqs. (19)–(20)):
$\partial_z F = r (Y_{2,r} Y_1 - Y_2 Y_{1,r})$ and
$\partial_r F = -r (Y_{2,z} Y_1 - Y_2 Y_{1,z})$ on `Ω`. -/
def doubleMoutardFactorCond (Y₁ Y₂ F : ℝ × ℝ → ℝ) (Ω : Set (ℝ × ℝ)) : Prop :=
  ∀ p ∈ Ω,
    partialZ F p = p.1 * (partialRho Y₂ p * Y₁ p - Y₂ p * partialRho Y₁ p) ∧
    partialRho F p = -p.1 * (partialZ Y₂ p * Y₁ p - Y₂ p * partialZ Y₁ p)
theorem doubleMoutardFactorCond_def (Y₁ Y₂ F : ℝ × ℝ → ℝ) (Ω : Set (ℝ × ℝ)) :
    doubleMoutardFactorCond Y₁ Y₂ F Ω ↔
      ∀ p ∈ Ω,
        partialZ F p = p.1 * (partialRho Y₂ p * Y₁ p - Y₂ p * partialRho Y₁ p) ∧
        partialRho F p = -p.1 * (partialZ Y₂ p * Y₁ p - Y₂ p * partialZ Y₁ p) := Iff.rfl
@[simp, grind =] theorem doubleMoutardFactorCond_iff (Y₁ Y₂ F : ℝ × ℝ → ℝ) (Ω : Set (ℝ × ℝ)) :
    doubleMoutardFactorCond Y₁ Y₂ F Ω ↔
      ∀ p ∈ Ω,
        partialZ F p = p.1 * (partialRho Y₂ p * Y₁ p - Y₂ p * partialRho Y₁ p) ∧
        partialRho F p = -p.1 * (partialZ Y₂ p * Y₁ p - Y₂ p * partialZ Y₁ p) := Iff.rfl

/-- Intermediate wave function $\tilde{Y}_2 = F / (r Y_1)$ satisfies Eqs. (16)–(17) for `(Y₁, Y₂)`
whenever `F` satisfies Eqs. (19)–(20) on an open `Ω ⊆ meridionalHalfPlane` with `Y₁ ≠ 0`. -/
theorem isMoutardPairOn_doubleMoutardSeed {Y₁ Y₂ F : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)}
    (hΩ : IsOpen Ω) (hΩsub : Ω ⊆ meridionalHalfPlane)
    (hY₁ : ContDiffOn ℝ 1 Y₁ Ω) (hY₂ : ContDiffOn ℝ 1 Y₂ Ω) (hF : ContDiffOn ℝ 1 F Ω)
    (hY₁0 : ∀ p ∈ Ω, Y₁ p ≠ 0) (hcond : doubleMoutardFactorCond Y₁ Y₂ F Ω) :
    IsMoutardPairOn Y₁ Y₂ (fun q ↦ F q / (q.1 * Y₁ q)) Ω := by
  intro p hp
  have hp1 : 0 < p.1 := (mem_meridionalHalfPlane_iff p).mp (hΩsub hp)
  have hprod : EqOn (fun q ↦ Y₁ q * (F q / (q.1 * Y₁ q))) (fun q ↦ F q / q.1) Ω := fun q hq ↦ by
    have hq1 : 0 < q.1 := (mem_meridionalHalfPlane_iff q).mp (hΩsub hq)
    field_simp [hq1.ne', hY₁0 q hq]
  have hFd := (hF.contDiffAt (hΩ.mem_nhds hp)).differentiableAt one_ne_zero
  have h1d := (hY₁.contDiffAt (hΩ.mem_nhds hp)).differentiableAt one_ne_zero
  have h2d := (hY₂.contDiffAt (hΩ.mem_nhds hp)).differentiableAt one_ne_zero
  have ⟨hFz, hFr⟩ := hcond p hp
  rw [moutardSystemFst_def, moutardSystemSnd_def,
    partialZ_congr_open hΩ hprod hp, partialRho_congr_open hΩ hprod hp,
    partialZ_div hFd (differentiableAt_fst (𝕜 := ℝ)) hp1.ne', partialZ_fst,
    partialRho_div hFd (differentiableAt_fst (𝕜 := ℝ)) hp1.ne', partialRho_fst,
    partialRho_div h2d h1d (hY₁0 p hp), partialZ_div h2d h1d (hY₁0 p hp), hFz, hFr]
  constructor <;> · field_simp [hp1.ne', hY₁0 p hp]; ring

/-- **Local rectangular existence for the generalized Moutard transformation**: on any open convex
rectangle `I ×ˢ J ⊆ meridionalHalfPlane`, for $C^2$ solutions `Yh, Y` of Eq. (1) with `Yh ≠ 0`,
there exists a $C^2$ function `Yt` satisfying Eqs. (16)–(17) and solving Eq. (1) with potential
`moutardPotentialOfWave u Yh` on `I ×ˢ J`. -/
theorem exists_moutardSol_of_isSchrodingerSolOn {I J : Set ℝ}
    (hI : IsOpen I) (hIc : Convex ℝ I) (hJ : IsOpen J) (hJc : Convex ℝ J)
    (hsub : I ×ˢ J ⊆ meridionalHalfPlane) {u Yh Y : ℝ × ℝ → ℝ}
    (hYh : ContDiffOn ℝ 2 Yh (I ×ˢ J)) (hY : ContDiffOn ℝ 2 Y (I ×ˢ J))
    (hYh0 : ∀ p ∈ I ×ˢ J, Yh p ≠ 0)
    (hYh_sol : IsSchrodingerSolOn u Yh (I ×ˢ J)) (hY_sol : IsSchrodingerSolOn u Y (I ×ˢ J)) :
    ∃ Yt : ℝ × ℝ → ℝ, ContDiffOn ℝ 2 Yt (I ×ˢ J) ∧
      IsMoutardPairOn Yh Y Yt (I ×ˢ J) ∧
      IsSchrodingerSolOn (moutardPotentialOfWave u Yh) Yt (I ×ˢ J) := by
  by_cases hne : (I ×ˢ J).Nonempty
  · obtain ⟨p₀, hp₀⟩ := hne
    have hIJ : IsOpen (I ×ˢ J) := hI.prod hJ
    obtain ⟨F, hF_cd, _, hF_cond⟩ :=
      exists_wronskian_potential_rect hI hIc hJ hJc hsub hp₀ 0 hYh hY hYh_sol hY_sol
    have hYt_cd : ContDiffOn ℝ 2 (fun q ↦ F q / (q.1 * Yh q)) (I ×ˢ J) :=
      hF_cd.div (contDiffOn_fst.mul hYh) fun q hq ↦
        mul_ne_zero ((mem_meridionalHalfPlane_iff q).mp (hsub hq)).ne' (hYh0 q hq)
    have hpair := isMoutardPairOn_doubleMoutardSeed hIJ hsub (hYh.of_le (by norm_num))
      (hY.of_le (by norm_num)) (hF_cd.of_le (by norm_num)) hYh0 hF_cond
    exact ⟨fun q ↦ F q / (q.1 * Yh q), hYt_cd, hpair,
      isSchrodingerSolOn_of_isMoutardPairOn hIJ hsub hYh hY hYt_cd hYh0 hYh_sol hpair⟩
  · exact ⟨fun _ ↦ 0, contDiffOn_const, fun p hp ↦ absurd ⟨p, hp⟩ hne,
      fun p hp ↦ absurd ⟨p, hp⟩ hne⟩

/-- Intermediate wave function $\tilde{Y}_2 = F / (r Y_1)$ solves Eq. (1) with the intermediate
Moutard potential `moutardPotentialOfWave u Y₁`. -/
theorem isSchrodingerSolOn_doubleMoutardSeed {u Y₁ Y₂ F : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)}
    (hΩ : IsOpen Ω) (hΩsub : Ω ⊆ meridionalHalfPlane)
    (hY₁ : ContDiffOn ℝ 2 Y₁ Ω) (hY₂ : ContDiffOn ℝ 2 Y₂ Ω) (hF : ContDiffOn ℝ 2 F Ω)
    (hY₁0 : ∀ p ∈ Ω, Y₁ p ≠ 0) (hY₁_sol : IsSchrodingerSolOn u Y₁ Ω)
    (hcond : doubleMoutardFactorCond Y₁ Y₂ F Ω) :
    IsSchrodingerSolOn (moutardPotentialOfWave u Y₁) (fun q ↦ F q / (q.1 * Y₁ q)) Ω :=
  isSchrodingerSolOn_of_isMoutardPairOn hΩ hΩsub hY₁ hY₂
    (hF.div (contDiffOn_fst.mul hY₁) fun q hq ↦
      mul_ne_zero ((mem_meridionalHalfPlane_iff q).mp (hΩsub hq)).ne' (hY₁0 q hq))
    hY₁0 hY₁_sol
    (isMoutardPairOn_doubleMoutardSeed hΩ hΩsub (hY₁.of_le (by norm_num))
      (hY₂.of_le (by norm_num)) (hF.of_le (by norm_num)) hY₁0 hcond)

/-- Logarithmic form of the twofold Moutard potential (Eq. (18), first expression):
$\tilde{\tilde{u}} = u - 2 (\ln F)_{rr} - 2 (\ln F)_{zz}$. -/
def doubleMoutardPotentialLog (u F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  u p - 2 * partialRho (partialRho (fun q ↦ Real.log (F q))) p -
    2 * partialZ (partialZ (fun q ↦ Real.log (F q))) p
theorem doubleMoutardPotentialLog_def (u F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    doubleMoutardPotentialLog u F p =
      u p - 2 * partialRho (partialRho (fun q ↦ Real.log (F q))) p -
        2 * partialZ (partialZ (fun q ↦ Real.log (F q))) p := rfl

/-- Explicit algebraic form of the twofold Moutard potential (Eq. (18), second expression). -/
def doubleMoutardPotentialExplicit (u Y₁ Y₂ F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  u p + 2 * partialZ Y₂ p * (2 * p.1 * partialRho Y₁ p + Y₁ p) * (F p)⁻¹ -
    2 * partialZ Y₁ p * (2 * p.1 * partialRho Y₂ p + Y₂ p) * (F p)⁻¹ +
    2 * p.1 ^ 2 * (partialRho Y₂ p * Y₁ p - Y₂ p * partialRho Y₁ p) ^ 2 * (F p)⁻¹ ^ 2 +
    2 * p.1 ^ 2 * (partialZ Y₂ p * Y₁ p - Y₂ p * partialZ Y₁ p) ^ 2 * (F p)⁻¹ ^ 2
theorem doubleMoutardPotentialExplicit_def (u Y₁ Y₂ F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    doubleMoutardPotentialExplicit u Y₁ Y₂ F p =
      u p + 2 * partialZ Y₂ p * (2 * p.1 * partialRho Y₁ p + Y₁ p) * (F p)⁻¹ -
        2 * partialZ Y₁ p * (2 * p.1 * partialRho Y₂ p + Y₂ p) * (F p)⁻¹ +
        2 * p.1 ^ 2 * (partialRho Y₂ p * Y₁ p - Y₂ p * partialRho Y₁ p) ^ 2 * (F p)⁻¹ ^ 2 +
        2 * p.1 ^ 2 * (partialZ Y₂ p * Y₁ p - Y₂ p * partialZ Y₁ p) ^ 2 * (F p)⁻¹ ^ 2 := rfl

private lemma doubleMoutardFactor_laplacian {Y₁ Y₂ F : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)}
    {p : ℝ × ℝ} (hΩ : IsOpen Ω) (hp : p ∈ Ω)
    (hY₁ : ContDiffAt ℝ 2 Y₁ p) (hY₂ : ContDiffAt ℝ 2 Y₂ p)
    (hcond : doubleMoutardFactorCond Y₁ Y₂ F Ω) :
    partialRho (partialRho F) p + partialZ (partialZ F) p =
      -partialZ Y₂ p * (2 * p.1 * partialRho Y₁ p + Y₁ p) +
        partialZ Y₁ p * (2 * p.1 * partialRho Y₂ p + Y₂ p) := by
  have h1d := hY₁.differentiableAt (by norm_num); have h2d := hY₂.differentiableAt (by norm_num)
  have h1r := differentiableAt_partialRho hY₁; have h1z := differentiableAt_partialZ hY₁
  have h2r := differentiableAt_partialRho hY₂; have h2z := differentiableAt_partialZ hY₂
  have hFr_ev : partialRho F =ᶠ[𝓝 p]
      fun q ↦ -q.1 * (partialZ Y₂ q * Y₁ q - Y₂ q * partialZ Y₁ q) :=
    Filter.eventually_of_mem (hΩ.mem_nhds hp) fun q hq ↦ (hcond q hq).2
  have hFz_ev : partialZ F =ᶠ[𝓝 p]
      fun q ↦ q.1 * (partialRho Y₂ q * Y₁ q - Y₂ q * partialRho Y₁ q) :=
    Filter.eventually_of_mem (hΩ.mem_nhds hp) fun q hq ↦ (hcond q hq).1
  rw [partialRho_congr_nhds hFr_ev, partialZ_congr_nhds hFz_ev,
    partialRho_mul (differentiableAt_fst (𝕜 := ℝ)).fun_neg
      ((h2z.fun_mul h1d).fun_sub (h2d.fun_mul h1z)),
    partialRho_neg, partialRho_fst, partialRho_sub (h2z.fun_mul h1d) (h2d.fun_mul h1z),
    partialRho_mul h2z h1d, partialRho_mul h2d h1z,
    partialZ_mul (differentiableAt_fst (𝕜 := ℝ))
      ((h2r.fun_mul h1d).fun_sub (h2d.fun_mul h1r)),
    partialZ_fst, partialZ_sub (h2r.fun_mul h1d) (h2d.fun_mul h1r),
    partialZ_mul h2r h1d, partialZ_mul h2d h1r,
    partialRho_partialZ_comm hY₁, partialRho_partialZ_comm hY₂]; ring

/-- **Equivalence of the logarithmic and explicit forms of Eq. (18)**: whenever `Y₁, Y₂, F` are
$C^2$ at `p ∈ Ω` (`Ω` open) with `F p ≠ 0` and satisfy Eqs. (19)–(20) on `Ω`,
`doubleMoutardPotentialLog u F p = doubleMoutardPotentialExplicit u Y₁ Y₂ F p`. -/
theorem doubleMoutardPotentialLog_eq_explicit {u Y₁ Y₂ F : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)}
    {p : ℝ × ℝ} (hΩ : IsOpen Ω) (hp : p ∈ Ω)
    (hY₁ : ContDiffAt ℝ 2 Y₁ p) (hY₂ : ContDiffAt ℝ 2 Y₂ p) (hF : ContDiffAt ℝ 2 F p)
    (hF0 : F p ≠ 0) (hcond : doubleMoutardFactorCond Y₁ Y₂ F Ω) :
    doubleMoutardPotentialLog u F p = doubleMoutardPotentialExplicit u Y₁ Y₂ F p := by
  have hlap := doubleMoutardFactor_laplacian hΩ hp hY₁ hY₂ hcond
  have ⟨hFz, hFr⟩ := hcond p hp
  rw [doubleMoutardPotentialLog_def, doubleMoutardPotentialExplicit_def,
    partialRho_partialRho_log hF hF0, partialZ_partialZ_log hF hF0]
  have hsum :
      u p - 2 * ((partialRho (partialRho F) p * F p - partialRho F p ^ 2) / F p ^ 2) -
        2 * ((partialZ (partialZ F) p * F p - partialZ F p ^ 2) / F p ^ 2) =
      u p - 2 * (partialRho (partialRho F) p + partialZ (partialZ F) p) * (F p)⁻¹ +
        2 * partialZ F p ^ 2 * (F p)⁻¹ ^ 2 + 2 * partialRho F p ^ 2 * (F p)⁻¹ ^ 2 := by
    field_simp [hF0]; ring
  rw [hsum, hlap, hFz, hFr]; ring

/-- **Iterated Moutard derivation of Eq. (18)**: applying `moutardPotentialOfWave` first with `Y₁`
and then with the intermediate seed $\tilde{Y}_2 = F / (r Y_1)$ yields `doubleMoutardPotentialLog`.
-/
theorem doubleMoutardPotentialLog_eq_iterated {u Y₁ F : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hp : p ∈ meridionalHalfPlane) (hY₁ : ContDiffAt ℝ 2 Y₁ p) (hF : ContDiffAt ℝ 2 F p)
    (hY₁0 : Y₁ p ≠ 0) (hF0 : F p ≠ 0) :
    doubleMoutardPotentialLog u F p =
      moutardPotentialOfWave (moutardPotentialOfWave u Y₁)
        (fun q ↦ F q / (q.1 * Y₁ q)) p := by
  have hp1 : 0 < p.1 := (mem_meridionalHalfPlane_iff p).mp hp
  have hYt_cd : ContDiffAt ℝ 2 (fun q ↦ F q / (q.1 * Y₁ q)) p :=
    hF.div (contDiffAt_fst.mul hY₁) (mul_ne_zero hp1.ne' hY₁0)
  have hYt0 : F p / (p.1 * Y₁ p) ≠ 0 := div_ne_zero hF0 (mul_ne_zero hp1.ne' hY₁0)
  have h1d := hY₁.differentiableAt (by norm_num); have hFd := hF.differentiableAt (by norm_num)
  have hYtr := partialRho_div hFd ((differentiableAt_fst (𝕜 := ℝ)).fun_mul h1d)
    (mul_ne_zero hp1.ne' hY₁0)
  have hYtz := partialZ_div hFd ((differentiableAt_fst (𝕜 := ℝ)).fun_mul h1d)
    (mul_ne_zero hp1.ne' hY₁0)
  rw [partialRho_mul (differentiableAt_fst (𝕜 := ℝ)) h1d, partialRho_fst] at hYtr
  rw [partialZ_mul (differentiableAt_fst (𝕜 := ℝ)) h1d, partialZ_fst] at hYtz
  have hYtrr := partialRho_partialRho_div hF (contDiffAt_fst.mul hY₁) (mul_ne_zero hp1.ne' hY₁0)
  have hYtzz := partialZ_partialZ_div hF (contDiffAt_fst.mul hY₁) (mul_ne_zero hp1.ne' hY₁0)
  have hrY_rr : partialRho (partialRho (fun q ↦ q.1 * Y₁ q)) p =
      2 * partialRho Y₁ p + p.1 * partialRho (partialRho Y₁) p := by
    have hev : partialRho (fun q ↦ q.1 * Y₁ q) =ᶠ[𝓝 p] fun q ↦ Y₁ q + q.1 * partialRho Y₁ q := by
      filter_upwards [hY₁.eventually (by simp : (2 : ℕ∞ω) ≠ ∞)] with q hq
      rw [partialRho_mul (differentiableAt_fst (𝕜 := ℝ)) (hq.differentiableAt (by norm_num)),
        partialRho_fst]; ring
    rw [partialRho_congr_nhds hev,
      partialRho_fun_add h1d ((differentiableAt_fst (𝕜 := ℝ)).fun_mul
        (differentiableAt_partialRho hY₁)),
      partialRho_mul (differentiableAt_fst (𝕜 := ℝ)) (differentiableAt_partialRho hY₁),
      partialRho_fst]; ring
  have hrY_zz : partialZ (partialZ (fun q ↦ q.1 * Y₁ q)) p = p.1 * partialZ (partialZ Y₁) p := by
    have hev : partialZ (fun q ↦ q.1 * Y₁ q) =ᶠ[𝓝 p] fun q ↦ q.1 * partialZ Y₁ q := by
      filter_upwards [hY₁.eventually (by simp : (2 : ℕ∞ω) ≠ ∞)] with q hq
      rw [partialZ_mul (differentiableAt_fst (𝕜 := ℝ)) (hq.differentiableAt (by norm_num)),
        partialZ_fst]; ring
    rw [partialZ_congr_nhds hev,
      partialZ_mul (differentiableAt_fst (𝕜 := ℝ)) (differentiableAt_partialZ hY₁),
      partialZ_fst]; ring
  rw [partialRho_mul (differentiableAt_fst (𝕜 := ℝ)) h1d, partialRho_fst, hrY_rr] at hYtrr
  rw [partialZ_mul (differentiableAt_fst (𝕜 := ℝ)) h1d, partialZ_fst, hrY_zz] at hYtzz
  rw [doubleMoutardPotentialLog_def, moutardPotentialOfWave_def, moutardPotentialOfWave_def,
    partialRho_partialRho_log hF hF0, partialZ_partialZ_log hF hF0,
    partialRho_partialRho_log hY₁ hY₁0, partialZ_partialZ_log hY₁ hY₁0,
    partialRho_partialRho_log hYt_cd hYt0, partialZ_partialZ_log hYt_cd hYt0,
    hYtr, hYtz, hYtrr, hYtzz]
  field_simp [hp1.ne', hY₁0, hF0]; ring

/-- **Commutativity invariance of Eqs. (19)–(20)**: swapping `Y₁ ↔ Y₂` and negating `F ↦ -F`
preserves `doubleMoutardFactorCond`. -/
theorem doubleMoutardFactorCond_swap {Y₁ Y₂ F : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)}
    (hcond : doubleMoutardFactorCond Y₁ Y₂ F Ω) :
    doubleMoutardFactorCond Y₂ Y₁ (-F) Ω := by
  intro p hp; have ⟨hFz, hFr⟩ := hcond p hp
  rw [show partialZ (-F) p = -partialZ F p from partialZ_neg F p,
    show partialRho (-F) p = -partialRho F p from partialRho_neg F p, hFz, hFr]
  exact ⟨by ring, by ring⟩

/-- **Sign invariance of the logarithmic twofold potential (Eq. (18))**: negating `F` leaves
`doubleMoutardPotentialLog u F` unchanged. -/
@[simp] theorem doubleMoutardPotentialLog_neg (u F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    doubleMoutardPotentialLog u (-F) p = doubleMoutardPotentialLog u F p := by
  have hlog : (fun q ↦ Real.log ((-F) q)) = fun q ↦ Real.log (F q) :=
    funext fun q ↦ Real.log_neg_eq_log (F q)
  rw [doubleMoutardPotentialLog_def, doubleMoutardPotentialLog_def, hlog]

/-- **Commutativity invariance of the explicit twofold potential (Eq. (18))**: swapping `Y₁ ↔ Y₂`
and negating `F ↦ -F` leaves `doubleMoutardPotentialExplicit` unchanged. -/
theorem doubleMoutardPotentialExplicit_swap (u Y₁ Y₂ F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    doubleMoutardPotentialExplicit u Y₂ Y₁ (-F) p =
      doubleMoutardPotentialExplicit u Y₁ Y₂ F p := by
  rw [doubleMoutardPotentialExplicit_def, doubleMoutardPotentialExplicit_def,
    Pi.neg_apply, inv_neg]; ring

/-- **Exact operator identity for twofold Moutard solutions**: whenever `Y₁, Y₂, F` are $C^2$ at
`p ∈ Ω ∩ meridionalHalfPlane` (`Ω` open) with `F p ≠ 0` and satisfy Eqs. (19)–(20) on `Ω`
(without requiring `Y₁` or `Y₂` to be nonvanishing),
`schrodingerOp (doubleMoutardPotentialLog u F) (Y₁ / F) p = schrodingerOp u Y₁ p / F p`. -/
theorem schrodingerOp_doubleMoutard_div_factor {u Y₁ Y₂ F : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)}
    {p : ℝ × ℝ} (hΩ : IsOpen Ω) (hp : p ∈ Ω) (hpM : p ∈ meridionalHalfPlane)
    (hY₁ : ContDiffAt ℝ 2 Y₁ p) (hY₂ : ContDiffAt ℝ 2 Y₂ p) (hF : ContDiffAt ℝ 2 F p)
    (hF0 : F p ≠ 0) (hcond : doubleMoutardFactorCond Y₁ Y₂ F Ω) :
    schrodingerOp (doubleMoutardPotentialLog u F) (fun q ↦ Y₁ q / F q) p =
      schrodingerOp u Y₁ p / F p := by
  have hp1 : 0 < p.1 := (mem_meridionalHalfPlane_iff p).mp hpM
  have hlap := doubleMoutardFactor_laplacian hΩ hp hY₁ hY₂ hcond
  have ⟨hFz, hFr⟩ := hcond p hp
  have h1d := hY₁.differentiableAt (by norm_num); have hFd := hF.differentiableAt (by norm_num)
  rw [schrodingerOp_def, schrodingerOp_def, axisymmetricLaplacian_def, axisymmetricLaplacian_def,
    doubleMoutardPotentialLog_def, partialRho_div h1d hFd hF0,
    partialRho_partialRho_div hY₁ hF hF0, partialZ_partialZ_div hY₁ hF hF0,
    partialRho_partialRho_log hF hF0, partialZ_partialZ_log hF hF0]
  have hrewrite :
      ((partialRho (partialRho Y₁) p * F p - Y₁ p * partialRho (partialRho F) p) * F p -
          2 * partialRho F p * (partialRho Y₁ p * F p - Y₁ p * partialRho F p)) / F p ^ 3 +
        (partialRho Y₁ p * F p - Y₁ p * partialRho F p) / F p ^ 2 / p.1 +
        ((partialZ (partialZ Y₁) p * F p - Y₁ p * partialZ (partialZ F) p) * F p -
          2 * partialZ F p * (partialZ Y₁ p * F p - Y₁ p * partialZ F p)) / F p ^ 3 -
        (u p - 2 * ((partialRho (partialRho F) p * F p - partialRho F p ^ 2) / F p ^ 2) -
          2 * ((partialZ (partialZ F) p * F p - partialZ F p ^ 2) / F p ^ 2)) * (Y₁ p / F p) -
      (partialRho (partialRho Y₁) p + partialRho Y₁ p / p.1 +
        partialZ (partialZ Y₁) p - u p * Y₁ p) / F p =
      ((partialRho (partialRho F) p + partialZ (partialZ F) p - partialRho F p / p.1) * Y₁ p -
        2 * (partialRho F p * partialRho Y₁ p + partialZ F p * partialZ Y₁ p)) / F p ^ 2 := by
    field_simp [hp1.ne', hF0]; ring
  rw [← sub_eq_zero, hrewrite, hlap, hFr, hFz]; field_simp [hp1.ne', hF0]; ring

/-- **First twofold Moutard solution $\tilde{\tilde{Y}}_1 = Y_1 F^{-1}$**: solves Eq. (1) with
potential `doubleMoutardPotentialLog u F` on any open `Ω ⊆ meridionalHalfPlane` where `F ≠ 0`. -/
theorem isSchrodingerSolOn_div_factor_fst {u Y₁ Y₂ F : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)}
    (hΩ : IsOpen Ω) (hΩsub : Ω ⊆ meridionalHalfPlane)
    (hY₁ : ContDiffOn ℝ 2 Y₁ Ω) (hY₂ : ContDiffOn ℝ 2 Y₂ Ω) (hF : ContDiffOn ℝ 2 F Ω)
    (hF0 : ∀ p ∈ Ω, F p ≠ 0) (hY₁_sol : IsSchrodingerSolOn u Y₁ Ω)
    (hcond : doubleMoutardFactorCond Y₁ Y₂ F Ω) :
    IsSchrodingerSolOn (doubleMoutardPotentialLog u F) (fun q ↦ Y₁ q / F q) Ω := fun p hp ↦ by
  rw [schrodingerOp_doubleMoutard_div_factor hΩ hp (hΩsub hp)
    (hY₁.contDiffAt (hΩ.mem_nhds hp)) (hY₂.contDiffAt (hΩ.mem_nhds hp))
    (hF.contDiffAt (hΩ.mem_nhds hp)) (hF0 p hp) hcond, hY₁_sol p hp, zero_div]

/-- **Second twofold Moutard solution $\tilde{\tilde{Y}}_2 = Y_2 F^{-1}$**: follows by
commutativity `(Y₁, Y₂, F) ↦ (Y₂, Y₁, -F)` from `isSchrodingerSolOn_div_factor_fst`. -/
theorem isSchrodingerSolOn_div_factor_snd {u Y₁ Y₂ F : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)}
    (hΩ : IsOpen Ω) (hΩsub : Ω ⊆ meridionalHalfPlane)
    (hY₁ : ContDiffOn ℝ 2 Y₁ Ω) (hY₂ : ContDiffOn ℝ 2 Y₂ Ω) (hF : ContDiffOn ℝ 2 F Ω)
    (hF0 : ∀ p ∈ Ω, F p ≠ 0) (hY₂_sol : IsSchrodingerSolOn u Y₂ Ω)
    (hcond : doubleMoutardFactorCond Y₁ Y₂ F Ω) :
    IsSchrodingerSolOn (doubleMoutardPotentialLog u F) (fun q ↦ Y₂ q / F q) Ω := by
  have hneg := (isSchrodingerSolOn_div_factor_fst hΩ hΩsub hY₂ hY₁ hF.neg
    (fun p hp ↦ neg_ne_zero.mpr (hF0 p hp)) hY₂_sol (doubleMoutardFactorCond_swap hcond)).neg
  have hwav : EqOn (fun q ↦ -(Y₂ q / (-F) q)) (fun q ↦ Y₂ q / F q) Ω :=
    fun q _ ↦ by dsimp only [Pi.neg_apply]; rw [div_neg, neg_neg]
  exact fun p hp ↦ (schrodingerOp_congr_open hΩ
    (fun q _ ↦ doubleMoutardPotentialLog_neg u F q) hwav hp).symm.trans (hneg p hp)

/-- **First twofold Moutard solution for the explicit Eq. (18) potential**: `Y₁ / F` solves
Eq. (1) with potential `doubleMoutardPotentialExplicit u Y₁ Y₂ F` on `Ω`. -/
theorem isSchrodingerSolOn_explicit_div_factor_fst {u Y₁ Y₂ F : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)}
    (hΩ : IsOpen Ω) (hΩsub : Ω ⊆ meridionalHalfPlane)
    (hY₁ : ContDiffOn ℝ 2 Y₁ Ω) (hY₂ : ContDiffOn ℝ 2 Y₂ Ω) (hF : ContDiffOn ℝ 2 F Ω)
    (hF0 : ∀ p ∈ Ω, F p ≠ 0) (hY₁_sol : IsSchrodingerSolOn u Y₁ Ω)
    (hcond : doubleMoutardFactorCond Y₁ Y₂ F Ω) :
    IsSchrodingerSolOn (doubleMoutardPotentialExplicit u Y₁ Y₂ F) (fun q ↦ Y₁ q / F q) Ω :=
  fun p hp ↦ (schrodingerOp_congr_open hΩ
    (fun q hq ↦ doubleMoutardPotentialLog_eq_explicit hΩ hq (hY₁.contDiffAt (hΩ.mem_nhds hq))
      (hY₂.contDiffAt (hΩ.mem_nhds hq)) (hF.contDiffAt (hΩ.mem_nhds hq)) (hF0 q hq) hcond)
    (fun _ _ ↦ rfl) hp).symm.trans
    (isSchrodingerSolOn_div_factor_fst hΩ hΩsub hY₁ hY₂ hF hF0 hY₁_sol hcond p hp)

/-- **Second twofold Moutard solution for the explicit Eq. (18) potential**: `Y₂ / F` solves
Eq. (1) with potential `doubleMoutardPotentialExplicit u Y₁ Y₂ F` on `Ω`. -/
theorem isSchrodingerSolOn_explicit_div_factor_snd {u Y₁ Y₂ F : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)}
    (hΩ : IsOpen Ω) (hΩsub : Ω ⊆ meridionalHalfPlane)
    (hY₁ : ContDiffOn ℝ 2 Y₁ Ω) (hY₂ : ContDiffOn ℝ 2 Y₂ Ω) (hF : ContDiffOn ℝ 2 F Ω)
    (hF0 : ∀ p ∈ Ω, F p ≠ 0) (hY₂_sol : IsSchrodingerSolOn u Y₂ Ω)
    (hcond : doubleMoutardFactorCond Y₁ Y₂ F Ω) :
    IsSchrodingerSolOn (doubleMoutardPotentialExplicit u Y₁ Y₂ F) (fun q ↦ Y₂ q / F q) Ω :=
  fun p hp ↦ (schrodingerOp_congr_open hΩ
    (fun q hq ↦ doubleMoutardPotentialLog_eq_explicit hΩ hq (hY₁.contDiffAt (hΩ.mem_nhds hq))
      (hY₂.contDiffAt (hΩ.mem_nhds hq)) (hF.contDiffAt (hΩ.mem_nhds hq)) (hF0 q hq) hcond)
    (fun _ _ ↦ rfl) hp).symm.trans
    (isSchrodingerSolOn_div_factor_snd hΩ hΩsub hY₁ hY₂ hF hF0 hY₂_sol hcond p hp)

/-- **Local rectangular existence of a pinned nonvanishing factor `F` (Eqs. (19)–(20))**: on an
open convex rectangle `I ×ˢ J ⊆ meridionalHalfPlane` containing `p₀`, $C^2$ solutions `Y₁, Y₂` of
Eq. (1) admit a $C^2$ factor `F` with `F p₀ = 1` and `doubleMoutardFactorCond Y₁ Y₂ F (I ×ˢ J)`. -/
theorem exists_doubleMoutardFactor_eq_one {I J : Set ℝ}
    (hI : IsOpen I) (hIc : Convex ℝ I) (hJ : IsOpen J) (hJc : Convex ℝ J)
    (hsub : I ×ˢ J ⊆ meridionalHalfPlane) {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ I ×ˢ J) {u Y₁ Y₂ : ℝ × ℝ → ℝ}
    (hY₁ : ContDiffOn ℝ 2 Y₁ (I ×ˢ J)) (hY₂ : ContDiffOn ℝ 2 Y₂ (I ×ˢ J))
    (hY₁_sol : IsSchrodingerSolOn u Y₁ (I ×ˢ J)) (hY₂_sol : IsSchrodingerSolOn u Y₂ (I ×ˢ J)) :
    ∃ F : ℝ × ℝ → ℝ, ContDiffOn ℝ 2 F (I ×ˢ J) ∧ F p₀ = 1 ∧
      doubleMoutardFactorCond Y₁ Y₂ F (I ×ˢ J) :=
  exists_wronskian_potential_rect hI hIc hJ hJc hsub hp₀ 1 hY₁ hY₂ hY₁_sol hY₂_sol

/-- **Local rectangular existence of `F` (Eqs. (19)–(20))**: on any open convex rectangle
`I ×ˢ J ⊆ meridionalHalfPlane`, $C^2$ solutions `Y₁, Y₂` of Eq. (1) admit a $C^2$ factor `F`
satisfying `doubleMoutardFactorCond Y₁ Y₂ F (I ×ˢ J)`. -/
theorem exists_doubleMoutardFactor {I J : Set ℝ}
    (hI : IsOpen I) (hIc : Convex ℝ I) (hJ : IsOpen J) (hJc : Convex ℝ J)
    (hsub : I ×ˢ J ⊆ meridionalHalfPlane) {u Y₁ Y₂ : ℝ × ℝ → ℝ}
    (hY₁ : ContDiffOn ℝ 2 Y₁ (I ×ˢ J)) (hY₂ : ContDiffOn ℝ 2 Y₂ (I ×ˢ J))
    (hY₁_sol : IsSchrodingerSolOn u Y₁ (I ×ˢ J)) (hY₂_sol : IsSchrodingerSolOn u Y₂ (I ×ˢ J)) :
    ∃ F : ℝ × ℝ → ℝ, ContDiffOn ℝ 2 F (I ×ˢ J) ∧ doubleMoutardFactorCond Y₁ Y₂ F (I ×ˢ J) := by
  by_cases hne : (I ×ˢ J).Nonempty
  · obtain ⟨p₀, hp₀⟩ := hne
    obtain ⟨F, hF_cd, _, hF_cond⟩ :=
      exists_doubleMoutardFactor_eq_one hI hIc hJ hJc hsub hp₀ hY₁ hY₂ hY₁_sol hY₂_sol
    exact ⟨F, hF_cd, hF_cond⟩
  · exact ⟨fun _ ↦ 0, contDiffOn_const, fun p hp ↦ absurd ⟨p, hp⟩ hne⟩

/-- End-to-end twofold Moutard witness on `meridionalHalfPlane`: for the zero-potential solutions
`Y₁ = 1` and `Y₂(r, z) = z`, the factor `F(r, z) = -r² / 2` satisfies Eqs. (19)–(20) and yields the
centrifugal potential `4 / r²` together with exact solutions `Y₁ / F` and `Y₂ / F`. -/
theorem isSchrodingerSolOn_doubleMoutard_witness :
    doubleMoutardFactorCond (fun _ ↦ (1 : ℝ)) Prod.snd (fun q ↦ -(q.1 ^ 2 / 2))
      meridionalHalfPlane ∧
    (∀ p ∈ meridionalHalfPlane,
      doubleMoutardPotentialLog (fun _ ↦ 0) (fun q ↦ -(q.1 ^ 2 / 2)) p = 4 / p.1 ^ 2) ∧
    IsSchrodingerSolOn (fun q ↦ 4 / q.1 ^ 2)
      (fun q ↦ 1 / -(q.1 ^ 2 / 2)) meridionalHalfPlane ∧
    IsSchrodingerSolOn (fun q ↦ 4 / q.1 ^ 2)
      (fun q ↦ q.2 / -(q.1 ^ 2 / 2)) meridionalHalfPlane := by
  have hcond : doubleMoutardFactorCond (fun _ ↦ (1 : ℝ)) Prod.snd (fun q ↦ -(q.1 ^ 2 / 2))
      meridionalHalfPlane := fun p _ ↦ by
    rw [partialZ_neg, partialZ_comp_fst (fun r ↦ r ^ 2 / 2), partialRho_neg,
      partialRho_div ((differentiableAt_fst (𝕜 := ℝ)).fun_pow 2) (differentiableAt_const 2)
        (by norm_num),
      partialRho_pow 2 (differentiableAt_fst (𝕜 := ℝ)), partialRho_fst, partialRho_const,
      partialRho_const, partialRho_snd, partialZ_snd, partialZ_const]
    exact ⟨by ring, by ring⟩
  have hF_cd : ContDiffOn ℝ 2 (fun q : ℝ × ℝ ↦ -(q.1 ^ 2 / 2)) meridionalHalfPlane :=
    ((contDiffOn_fst.pow 2).div contDiffOn_const fun _ _ ↦ by norm_num).neg
  have hF0 : ∀ p ∈ meridionalHalfPlane, -(p.1 ^ 2 / 2) ≠ 0 := fun p hp ↦ by
    nlinarith [sq_pos_of_pos ((mem_meridionalHalfPlane_iff p).mp hp)]
  have hY₁_sol : IsSchrodingerSolOn (fun _ ↦ 0) (fun _ ↦ (1 : ℝ)) meridionalHalfPlane :=
    fun p _ ↦ by rw [schrodingerOp_def, axisymmetricLaplacian_const]; ring
  have hpot : ∀ p ∈ meridionalHalfPlane,
      doubleMoutardPotentialLog (fun _ ↦ 0) (fun q ↦ -(q.1 ^ 2 / 2)) p = 4 / p.1 ^ 2 := by
    intro p hp; have hp1 : 0 < p.1 := (mem_meridionalHalfPlane_iff p).mp hp
    rw [doubleMoutardPotentialLog_eq_explicit isOpen_meridionalHalfPlane hp contDiffAt_const
        contDiffAt_snd (hF_cd.contDiffAt (isOpen_meridionalHalfPlane.mem_nhds hp)) (hF0 p hp) hcond,
      doubleMoutardPotentialExplicit_def,
      partialRho_const, partialZ_const, partialRho_snd, partialZ_snd]
    field_simp [hp1.ne']; ring
  have hs1 := isSchrodingerSolOn_div_factor_fst isOpen_meridionalHalfPlane subset_rfl
    contDiffOn_const contDiffOn_snd hF_cd hF0 hY₁_sol hcond
  have hs2 := isSchrodingerSolOn_div_factor_snd isOpen_meridionalHalfPlane subset_rfl
    contDiffOn_const contDiffOn_snd hF_cd hF0 isSchrodingerSolOn_snd_zero hcond
  exact ⟨hcond, hpot,
    fun p hp ↦ (schrodingerOp_congr_open isOpen_meridionalHalfPlane hpot
      (fun _ _ ↦ rfl) hp).symm.trans (hs1 p hp),
    fun p hp ↦ (schrodingerOp_congr_open isOpen_meridionalHalfPlane hpot
      (fun _ _ ↦ rfl) hp).symm.trans (hs2 p hp)⟩

end Papers.arxiv_2101_10654

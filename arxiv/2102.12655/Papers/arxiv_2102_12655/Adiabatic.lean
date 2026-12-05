module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changhao Yi, Elizabeth Crosson, "Spectral
   Analysis of Product Formulas for Quantum Simulation", arXiv:2102.12655,
   https://arxiv.org/abs/2102.12655. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_12655.Perturbation
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Monoid
import TauCeti.Analysis.InnerProductSpace.Projection.Gap
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.ODE.DysonSeries

/-!
# Rigorous Quantum Adiabatic Theorem (Lemma 4)

This module proves Lemma 4 (the Jansen–Ruskai–Seiler adiabatic theorem with explicit constant $7$,
`main.tex:255-272`) and the rank-1 adiabatic fidelity equivalence (`main.tex:275`) from Changhao Yi
and Elizabeth Crosson, *Spectral Analysis of Product Formulas for Quantum Simulation*
(`arXiv:2102.12655`), unconditionally under standard Lean axioms.

## Main results

* `adiabatic_theorem`: Lemma 4 (`main.tex:255-272`), proving
  $\epsilon_{\mathrm{adb}} = \|P(1) - A(T) P(0) A^\dagger(T)\| \le \mathcal{G}(T, H)$
  via Kato's adiabatic intertwining unitary and integration by parts with the reduced resolvent.
* `adiabaticError_eq_sqrt_one_sub_fidelity`: Eq. after Lemma 4 (`main.tex:275`), proving
  $\|P_f - A P_i A^\dagger\| = \sqrt{1 - |\langle \psi_f | A | \psi_i \rangle|^2}$
  for pure states $P_i = |\psi_i\rangle\langle\psi_i|$ and $P_f = |\psi_f\rangle\langle\psi_f|$.
-/

public section

namespace Papers.arxiv_2102_12655

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder ContDiff

section AdiabaticTheorem

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private noncomputable local instance instL2OpNormedAlgebraReal :
    NormedAlgebra ℝ (Matrix ι ι ℂ) :=
  Matrix.l2OpNormedAlgebraReal

private def clamp01 (u : ℝ) : ℝ := max 0 (min 1 u)

private lemma clamp01_mem (u : ℝ) : clamp01 u ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private lemma clamp01_eq_self {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) : clamp01 u = u := by
  simp [clamp01, min_eq_right hu.2, max_eq_right hu.1]

private lemma continuous_clamp01 : Continuous clamp01 :=
  continuous_const.max (continuous_const.min continuous_id)

private noncomputable def conjTransposeCLM : Matrix ι ι ℂ →L[ℝ] Matrix ι ι ℂ :=
  ({ toFun := Matrix.conjTranspose
     map_add' := Matrix.conjTranspose_add
     map_smul' := fun r A => by
       change (r • A)ᴴ = r • Aᴴ
       rw [RCLike.real_smul_eq_coe_smul (K := ℂ) r A, Matrix.conjTranspose_smul,
         RCLike.real_smul_eq_coe_smul (K := ℂ)]
       simp } :
    Matrix ι ι ℂ →ₗ[ℝ] Matrix ι ι ℂ).toContinuousLinearMap

private noncomputable def traceCLM : Matrix ι ι ℂ →L[ℝ] ℂ :=
  ({ toFun := Matrix.trace
     map_add' := Matrix.trace_add
     map_smul' := fun r A => by
       change (r • A).trace = r • A.trace
       rw [RCLike.real_smul_eq_coe_smul (K := ℂ) r A, Matrix.trace_smul,
         RCLike.real_smul_eq_coe_smul (K := ℂ)] } :
    Matrix ι ι ℂ →ₗ[ℝ] ℂ).toContinuousLinearMap

private lemma toEuclideanLin_eigenvectorBasis {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (k : ι) :
    H.toEuclideanLin (hH.eigenvectorBasis k) =
      (hH.eigenvalues k : ℂ) • (hH.eigenvectorBasis k : EuclideanSpace ℂ ι) := by
  ext i
  simpa [RCLike.real_smul_eq_coe_smul] using congrFun (hH.mulVec_eigenvectorBasis k) i

omit [Fintype ι] [DecidableEq ι] in
private lemma continuous_matrix_entry (r c : ι) :
    Continuous (fun A : Matrix ι ι ℂ => A r c) :=
  (continuous_apply c).comp (continuous_apply r)

private lemma continuous_matrix_det : Continuous (Matrix.det : Matrix ι ι ℂ → ℂ) := by
  have hdet_eq : (Matrix.det : Matrix ι ι ℂ → ℂ) =
      fun A => ∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, A (σ i) i :=
    funext Matrix.det_apply'
  rw [hdet_eq]
  have hsum : ∀ (t : Finset (Equiv.Perm ι)),
      Continuous (fun A : Matrix ι ι ℂ =>
        ∑ σ ∈ t, ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, A (σ i) i) := by
    intro t
    refine Finset.induction_on t (by simpa using continuous_const) fun σ s hσ ih => ?_
    simp only [Finset.sum_insert hσ]
    have hprod : ∀ (u : Finset ι), Continuous (fun A : Matrix ι ι ℂ => ∏ i ∈ u, A (σ i) i) := by
      intro u
      refine Finset.induction_on u (by simpa using continuous_const) fun i u' hi ihu => ?_
      simp only [Finset.prod_insert hi]
      exact (continuous_matrix_entry (σ i) i).mul ihu
    exact (continuous_const.mul (hprod Finset.univ)).add ih
  exact hsum Finset.univ

private lemma continuous_matrix_adjugate :
    Continuous (Matrix.adjugate : Matrix ι ι ℂ → Matrix ι ι ℂ) := by
  have hcont_entry : ∀ i j : ι, Continuous (fun A : Matrix ι ι ℂ => A.adjugate i j) := by
    intro i j
    have hupd : Continuous (fun A : Matrix ι ι ℂ => A.updateRow j (Pi.single i 1)) := by
      let rowUpd : Matrix ι ι ℂ →ₗ[ℝ] Matrix ι ι ℂ :=
        { toFun := fun A => A.updateRow j 0
          map_add' := fun A B => by
            ext r c
            by_cases hr : r = j
            · subst hr; simp [Matrix.updateRow_self]
            · simp [Matrix.updateRow_ne hr]
          map_smul' := fun s A => by
            ext r c
            by_cases hr : r = j
            · subst hr; simp [Matrix.updateRow_self]
            · simp [Matrix.updateRow_ne hr] }
      have heq : (fun A : Matrix ι ι ℂ => A.updateRow j (Pi.single i 1)) =
          fun A => rowUpd A + (0 : Matrix ι ι ℂ).updateRow j (Pi.single i 1) := by
        ext A r c
        by_cases hr : r = j
        · subst hr; simp [rowUpd, Matrix.updateRow_self]
        · simp [rowUpd, Matrix.updateRow_ne hr]
      rw [heq]
      exact rowUpd.toContinuousLinearMap.continuous.add continuous_const
    have hdet : (fun A : Matrix ι ι ℂ => A.adjugate i j) =
        fun A => (A.updateRow j (Pi.single i 1)).det := funext fun A => Matrix.adjugate_apply A i j
    rw [hdet]
    exact continuous_matrix_det.comp hupd
  have hexpand : (Matrix.adjugate : Matrix ι ι ℂ → Matrix ι ι ℂ) =
      fun A => ∑ i : ι, ∑ j : ι, A.adjugate i j • Matrix.single i j (1 : ℂ) := by
    ext A r c
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single]
    simp [Matrix.of_apply, ite_and]
  rw [hexpand]
  have hsum1 : ∀ (s : Finset ι),
      Continuous (fun A : Matrix ι ι ℂ =>
        ∑ i ∈ s, ∑ j : ι, A.adjugate i j • Matrix.single i j (1 : ℂ)) := by
    intro s
    refine Finset.induction_on s (by simpa using continuous_const) fun i s' hi ih => ?_
    simp only [Finset.sum_insert hi]
    have hsum2 : ∀ (t : Finset ι),
        Continuous (fun A : Matrix ι ι ℂ =>
          ∑ j ∈ t, A.adjugate i j • Matrix.single i j (1 : ℂ)) := by
      intro t
      refine Finset.induction_on t (by simpa using continuous_const) fun j t' hj iht => ?_
      simp only [Finset.sum_insert hj]
      exact ((hcont_entry i j).smul continuous_const).add iht
    exact (hsum2 Finset.univ).add ih
  exact hsum1 Finset.univ

private lemma continuousWithinAt_matrix_inv {M : ℝ → Matrix ι ι ℂ} {S : Set ℝ} {s : ℝ}
    (hs : s ∈ S) (hM_unit : ∀ u ∈ S, IsUnit (M u))
    (hM_cont : ContinuousWithinAt M S s) :
    ContinuousWithinAt (fun u => (M u)⁻¹) S s := by
  have hdet_ne : ∀ u ∈ S, (M u).det ≠ 0 := fun u hu =>
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det (M u)).mp (hM_unit u hu))
  have hdet_c : ContinuousWithinAt (fun u => (M u).det) S s :=
    continuous_matrix_det.continuousAt.comp_continuousWithinAt hM_cont
  have hdet_inv : ContinuousWithinAt (fun u => ((M u).det)⁻¹) S s :=
    hdet_c.inv₀ (hdet_ne s hs)
  have hadj_c : ContinuousWithinAt (fun u => (M u).adjugate) S s :=
    continuous_matrix_adjugate.continuousAt.comp_continuousWithinAt hM_cont
  have hprod : ContinuousWithinAt (fun u => ((M u).det)⁻¹ • (M u).adjugate) S s :=
    hdet_inv.smul hadj_c
  refine hprod.congr (fun u _ => ?_) ?_
  · rw [Matrix.inv_def, Ring.inverse_eq_inv']
  · rw [Matrix.inv_def, Ring.inverse_eq_inv']

private lemma hasDerivWithinAt_matrix_inv {M : ℝ → Matrix ι ι ℂ} {M' : Matrix ι ι ℂ}
    {S : Set ℝ} {s : ℝ} (hs : s ∈ S) (hM_unit : ∀ u ∈ S, IsUnit (M u))
    (hM' : HasDerivWithinAt M M' S s) :
    HasDerivWithinAt (fun u => (M u)⁻¹) (-(M s)⁻¹ * M' * (M s)⁻¹) S s := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hinv_cont := continuousWithinAt_matrix_inv hs hM_unit hM'.continuousWithinAt
  have hinv_t : Filter.Tendsto (fun u => -(M u)⁻¹) (nhdsWithin s (S \ {s})) (nhds (-(M s)⁻¹)) :=
    (hinv_cont.tendsto.mono_left (nhdsWithin_mono _ Set.sdiff_subset)).neg
  have hslope_t : Filter.Tendsto (slope M s) (nhdsWithin s (S \ {s})) (nhds M') :=
    hasDerivWithinAt_iff_tendsto_slope.mp hM'
  have ht := (hinv_t.mul hslope_t).mul tendsto_const_nhds (b := (M s)⁻¹)
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  have huS : u ∈ S := hu.1
  have hMu_inv_mul : (M u)⁻¹ * M u = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (hM_unit u huS))
  have hMs_mul_inv : M s * (M s)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (hM_unit s hs))
  have hdiff : (M u)⁻¹ - (M s)⁻¹ = -(M u)⁻¹ * (M u - M s) * (M s)⁻¹ := by
    calc
      (M u)⁻¹ - (M s)⁻¹ = (M u)⁻¹ * (M s * (M s)⁻¹) - ((M u)⁻¹ * M u) * (M s)⁻¹ := by
          rw [hMs_mul_inv, Matrix.mul_one, hMu_inv_mul, Matrix.one_mul]
      _ = -(M u)⁻¹ * (M u - M s) * (M s)⁻¹ := by
          simp only [mul_sub, sub_mul, neg_mul, Matrix.mul_assoc]
          abel
  simp only [slope, vsub_eq_sub, hdiff, smul_mul_assoc, mul_smul_comm]

private lemma intervalSpectralProj_eq_of_isSpectralProj {H P : Matrix ι ι ℂ} {E g a b : ℝ}
    (hH : H.IsHermitian) (hP : IsSpectralProj H P)
    (hE : H * P = (E : ℂ) • P) (hPne : P ≠ 0) (hgap : HasSpectralGap H P g)
    (ha_low : E - g < a) (ha_hi : a < E) (hb_low : E < b) (hb_hi : b < E + g) :
    intervalSpectralProj H a b = P := by
  have hex_u : ∃ u : EuclideanSpace ℂ ι, u ≠ 0 ∧ P.toEuclideanLin u = u := by
    have hex : ∃ w : EuclideanSpace ℂ ι, P.toEuclideanLin w ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hPne
      apply (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)).injective
      ext1 w
      change (Matrix.toEuclideanCLM (𝕜 := ℂ) P) w = (Matrix.toEuclideanCLM (𝕜 := ℂ) 0) w
      rw [map_zero, zero_apply, Matrix.toEuclideanCLM_apply]
      exact hall w
    rcases hex with ⟨w, hw⟩
    refine ⟨P.toEuclideanLin w, hw, ?_⟩
    rw [← toEuclideanLin_mul, hP.mul_self]
  rcases hex_u with ⟨u, hu_ne, hu_P⟩
  have hu_H : H.toEuclideanLin u = (E : ℂ) • u := by
    calc
      H.toEuclideanLin u = H.toEuclideanLin (P.toEuclideanLin u) := by rw [hu_P]
      _ = (H * P).toEuclideanLin u := (toEuclideanLin_mul _ _ _).symm
      _ = ((E : ℂ) • P).toEuclideanLin u := by rw [hE]
      _ = (E : ℂ) • u := by rw [map_smul, LinearMap.smul_apply, hu_P]
  set d := hH.eigenvalues
  set bH := hH.eigenvectorBasis
  have hd_case : ∀ k : ι,
      (d k = E ∧ P.toEuclideanLin (bH k) = bH k) ∨
      (g ≤ |E - d k| ∧ P.toEuclideanLin (bH k) = 0) := by
    intro k
    have hv_ne : (bH k : EuclideanSpace ℂ ι) ≠ 0 := by
      have h1 : ‖(bH k : EuclideanSpace ℂ ι)‖ = 1 := bH.orthonormal.1 k
      intro h0; simp [h0] at h1
    have hv_H : H.toEuclideanLin (bH k) = (d k : ℂ) • (bH k) :=
      toEuclideanLin_eigenvectorBasis hH k
    by_cases hdk : d k = E
    · left
      refine ⟨hdk, ?_⟩
      set w := (1 - P).toEuclideanLin (bH k)
      have hw_P : P.toEuclideanLin w = 0 := by
        have hPQ : P * (1 - P) = 0 := by simp [mul_sub, hP.mul_self]
        rw [← toEuclideanLin_mul, hPQ, map_zero, LinearMap.zero_apply]
      have hw_H : H.toEuclideanLin w = (E : ℂ) • w := by
        have hcommQ : H * (1 - P) = (1 - P) * H := by simp [mul_sub, sub_mul, hP.comm]
        calc
          H.toEuclideanLin w = (H * (1 - P)).toEuclideanLin (bH k) :=
            (toEuclideanLin_mul _ _ _).symm
          _ = ((1 - P) * H).toEuclideanLin (bH k) := by rw [hcommQ]
          _ = (1 - P).toEuclideanLin (H.toEuclideanLin (bH k)) := toEuclideanLin_mul _ _ _
          _ = (1 - P).toEuclideanLin ((E : ℂ) • (bH k)) := by rw [hv_H, hdk]
          _ = (E : ℂ) • w := by rw [map_smul]
      have hw0 : w = 0 := by
        by_contra hw_ne
        have hle := hgap.gap_le u w E E hu_ne hw_ne hu_P hw_P hu_H hw_H
        simp only [sub_self, abs_zero] at hle
        linarith [hgap.pos]
      have hsub : (bH k : EuclideanSpace ℂ ι) - P.toEuclideanLin (bH k) = 0 := by
        simpa [w, map_sub, LinearMap.sub_apply, toEuclideanLin_one] using hw0
      exact (sub_eq_zero.mp hsub).symm
    · right
      have hPv0 : P.toEuclideanLin (bH k) = 0 := by
        have h1 : H.toEuclideanLin (P.toEuclideanLin (bH k)) =
            (E : ℂ) • P.toEuclideanLin (bH k) := by
          rw [← toEuclideanLin_mul, hE, map_smul, LinearMap.smul_apply]
        have h2 : H.toEuclideanLin (P.toEuclideanLin (bH k)) =
            (d k : ℂ) • P.toEuclideanLin (bH k) := by
          rw [← toEuclideanLin_mul, hP.comm, toEuclideanLin_mul, hv_H, map_smul]
        have h3 : ((E - d k : ℝ) : ℂ) • P.toEuclideanLin (bH k) = 0 := by
          rw [Complex.ofReal_sub, sub_smul, ← h1, ← h2, sub_self]
        rcases smul_eq_zero.mp h3 with hsc | hvec
        · exfalso; exact hdk (sub_eq_zero.mp (Complex.ofReal_eq_zero.mp hsc)).symm
        · exact hvec
      exact ⟨hgap.gap_le u (bH k) E (d k) hu_ne hv_ne hu_P hPv0 hu_H hv_H, hPv0⟩
  have ha_ne : ∀ k, d k ≠ a := by
    intro k
    rcases hd_case k with ⟨hdk, _⟩ | ⟨hge, _⟩
    · linarith
    · rcases le_abs.mp hge with h1 | h2 <;> linarith
  have hb_ne : ∀ k, d k ≠ b := by
    intro k
    rcases hd_case k with ⟨hdk, _⟩ | ⟨hge, _⟩
    · linarith
    · rcases le_abs.mp hge with h1 | h2 <;> linarith
  have hspec := intervalSpectralProj_spectral hH (ha_hi.trans hb_low) ha_ne hb_ne
  apply (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)).injective
  apply ContinuousLinearMap.coe_injective
  apply bH.toBasis.ext
  intro k
  change (intervalSpectralProj H a b).toEuclideanLin (bH k) = P.toEuclideanLin (bH k)
  rw [hspec]
  set U := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
  have hU_left : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2
  have hbH_eq : (bH k : EuclideanSpace ℂ ι) =
      U.toEuclideanLin (EuclideanSpace.single k (1 : ℂ)) := by
    ext i
    simp [bH, U, Matrix.mulVec, dotProduct, EuclideanSpace.single, Pi.single_apply]
  have hdiag_apply : ∀ f : ι → ℂ,
      (U * Matrix.diagonal f * Uᴴ).toEuclideanLin (bH k) = f k • (bH k) := by
    intro f
    rw [hbH_eq, ← toEuclideanLin_mul, Matrix.mul_assoc, Matrix.mul_assoc, hU_left, Matrix.mul_one,
      toEuclideanLin_mul]
    have hdk_single : (Matrix.diagonal f).toEuclideanLin (EuclideanSpace.single k (1 : ℂ)) =
        f k • EuclideanSpace.single k (1 : ℂ) := by
      ext i
      simp [Matrix.mulVec_diagonal, EuclideanSpace.single, Pi.single_apply]
      split_ifs with hik <;> simp [hik]
    rw [hdk_single, map_smul]
  rw [hdiag_apply]
  rcases hd_case k with ⟨hdk, hPk⟩ | ⟨hge, hPk⟩
  · have hin : a < hH.eigenvalues k ∧ hH.eigenvalues k < b := ⟨by linarith, by linarith⟩
    simp [hin, hPk]
  · have hout : ¬(a < hH.eigenvalues k ∧ hH.eigenvalues k < b) := by
      rintro ⟨h1, h2⟩
      rcases le_abs.mp hge with h3 | h4 <;> linarith
    simp [hout, hPk]

omit [DecidableEq ι] in
private lemma trace_re_pos_of_isOrthoProj {P : Matrix ι ι ℂ} (hP : IsOrthoProj P) (hPne : P ≠ 0) :
    0 < P.trace.re := by
  classical
  set U := (hP.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)
  set d := hP.isHermitian.eigenvalues
  have hU_left : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff'.mp hP.isHermitian.eigenvectorUnitary.2
  have hP_eq : P = U * Matrix.diagonal (fun k => (d k : ℂ)) * Uᴴ := by
    simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, U, d, Function.comp_def]
      using hP.isHermitian.spectral_theorem
  have htr : P.trace = ∑ k, (d k : ℂ) := by
    rw [hP_eq, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU_left, Matrix.one_mul,
      Matrix.trace_diagonal]
  have hd01 : ∀ k, d k = 0 ∨ d k = 1 := by
    intro k
    have hPP : P * P = U * Matrix.diagonal (fun j => ((d j ^ 2 : ℝ) : ℂ)) * Uᴴ := by
      rw [hP_eq]
      calc
        _ = U * (Matrix.diagonal (fun j => (d j : ℂ)) * Matrix.diagonal (fun j => (d j : ℂ))) *
              Uᴴ := by
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc Uᴴ U, hU_left, Matrix.one_mul]
        _ = _ := by
            rw [Matrix.diagonal_mul_diagonal]
            congr 2; apply congrArg Matrix.diagonal; ext j; simp [sq]
    have hdiag : Matrix.diagonal (fun j => ((d j ^ 2 : ℝ) : ℂ)) =
        Matrix.diagonal (fun j => (d j : ℂ)) := by
      have h1 := congrArg (fun M => Uᴴ * M * U) (hPP.symm.trans hP.mul_self |>.trans hP_eq)
      simp only [← Matrix.mul_assoc, hU_left, Matrix.one_mul] at h1
      simpa only [Matrix.mul_assoc, hU_left, Matrix.mul_one] using h1
    have hk := congrArg (fun M => (M k k).re) hdiag
    simp only [Matrix.diagonal_apply_eq, Complex.ofReal_re] at hk
    have hfac : d k * (d k - 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  have hex : ∃ k, d k = 1 := by
    by_contra hall
    push Not at hall
    apply hPne
    rw [hP_eq]
    have h0 : Matrix.diagonal (fun k => (d k : ℂ)) = 0 := by
      ext i j
      simp only [Matrix.diagonal_apply, Matrix.zero_apply]
      split_ifs with hij
      · rcases hd01 i with h | h
        · simp [h]
        · exact absurd h (hall i)
      · rfl
    simp [h0]
  rcases hex with ⟨k₀, hk₀⟩
  rw [htr, Complex.re_sum]
  simp only [Complex.ofReal_re]
  have hnonneg : ∀ k ∈ Finset.univ, 0 ≤ d k := by
    intro k _
    rcases hd01 k with h | h <;> linarith
  have hle := Finset.single_le_sum hnonneg (Finset.mem_univ k₀)
  rw [hk₀] at hle
  linarith

private lemma norm_unitary_conj_proj_sub_le {U P : Matrix ι ι ℂ}
    (hU : U ∈ Matrix.unitaryGroup ι ℂ) (hP : IsOrthoProj P) :
    ‖U * P * Uᴴ - P‖ ≤ ‖(U - 1) * P‖ := by
  have hU_left : Uᴴ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  set Q : Matrix ι ι ℂ := U * P * Uᴴ
  have hQ : IsOrthoProj Q := by
    refine ⟨?_, ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, hP.isHermitian.eq, ← Matrix.mul_assoc]
    · calc
        Q * Q = U * P * (Uᴴ * U) * P * Uᴴ := by simp only [Q, Matrix.mul_assoc]
        _ = U * (P * P) * Uᴴ := by rw [hU_left, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = Q := by rw [hP.mul_self]
  set V₁ : Submodule ℂ (EuclideanSpace ℂ ι) := LinearMap.range Q.toEuclideanLin
  set V₀ : Submodule ℂ (EuclideanSpace ℂ ι) := LinearMap.range P.toEuclideanLin
  have hV₁_eq : V₁ = Submodule.map U.toEuclideanLin V₀ := by
    ext x
    simp only [V₁, V₀, LinearMap.mem_range, Submodule.mem_map]
    constructor
    · rintro ⟨y, rfl⟩
      refine ⟨P.toEuclideanLin (Uᴴ.toEuclideanLin y), ⟨Uᴴ.toEuclideanLin y, rfl⟩, ?_⟩
      rw [← toEuclideanLin_mul, ← toEuclideanLin_mul]
    · rintro ⟨z, ⟨w, rfl⟩, rfl⟩
      refine ⟨U.toEuclideanLin w, ?_⟩
      rw [← toEuclideanLin_mul, show Q * U = U * P by
        simp only [Q, Matrix.mul_assoc, hU_left, Matrix.mul_one], toEuclideanLin_mul]
  have hU_inj : Function.Injective U.toEuclideanLin := by
    intro x y hxy
    have h1 := congrArg Uᴴ.toEuclideanLin hxy
    simpa [← toEuclideanLin_mul, hU_left, toEuclideanLin_one] using h1
  have hfin : Module.finrank ℂ V₁ = Module.finrank ℂ V₀ := by
    rw [hV₁_eq]
    exact (Submodule.equivMapOfInjective U.toEuclideanLin hU_inj V₀).finrank_eq.symm
  have hgap_eq : ‖Q - P‖ = ‖(1 - P) * Q‖ := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM, map_sub,
      isOrthoProj_toEuclideanCLM_eq_starProjection hQ,
      isOrthoProj_toEuclideanCLM_eq_starProjection hP,
      ← Submodule.projectionGap_def,
      Submodule.projectionGap_eq_directedProjectionGap_of_finrank_eq V₁ V₀ hfin,
      Submodule.directedProjectionGap_def,
      ← isOrthoProj_one_sub_toEuclideanCLM hP,
      ← isOrthoProj_toEuclideanCLM_eq_starProjection hQ,
      ← Matrix.l2_opNorm_toEuclideanCLM]
    congr 1
    ext1 v
    simp [Matrix.toEuclideanCLM_apply]
  have hQP_norm : ‖(1 - P) * Q‖ = ‖(1 - P) * U * P‖ := by
    have hUstar_mem : Uᴴ ∈ Matrix.unitaryGroup ι ℂ := by
      rw [Matrix.mem_unitaryGroup_iff]
      simpa [Matrix.star_eq_conjTranspose] using hU_left
    have hmul : (1 - P) * Q = ((1 - P) * U * P) * Uᴴ := by simp only [Q, Matrix.mul_assoc]
    rw [hmul]
    exact norm_mul_unitary hUstar_mem ((1 - P) * U * P)
  have hsub_eq : (1 - P) * U * P = (1 - P) * ((U - 1) * P) := by
    simp only [mul_sub, sub_mul, Matrix.one_mul, Matrix.mul_assoc, hP.mul_self, sub_self, sub_zero]
  rw [hgap_eq, hQP_norm, hsub_eq]
  calc
    ‖(1 - P) * ((U - 1) * P)‖ ≤ ‖1 - P‖ * ‖(U - 1) * P‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ 1 * ‖(U - 1) * P‖ :=
        mul_le_mul_of_nonneg_right (norm_isOrthoProj_le_one (isOrthoProj_one_sub hP))
          (norm_nonneg _)
    _ = ‖(U - 1) * P‖ := one_mul _

/-- Helper 1 for Lemma 4: smoothness of `P` and `E` on `[0, 1]`, plus the reduced resolvent `S`
and integration-by-parts auxiliary `X = -S² H' P` with its sharp constant-`7` derivative bound. -/
private lemma adiabatic_branch_smooth {H P : ℝ → Matrix ι ι ℂ} {E gap : ℝ → ℝ}
    (hH_diff : ∀ s ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 2 H s)
    (hH_herm : ∀ s ∈ Set.Icc (0 : ℝ) 1, (H s).IsHermitian)
    (hP_cont : ContinuousOn P (Set.Icc (0 : ℝ) 1))
    (hP_spec : ∀ s ∈ Set.Icc (0 : ℝ) 1, IsSpectralProj (H s) (P s))
    (hE : ∀ s ∈ Set.Icc (0 : ℝ) 1, H s * P s = (E s : ℂ) • P s)
    (hP_ne : ∀ s ∈ Set.Icc (0 : ℝ) 1, P s ≠ 0)
    (hgap : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasSpectralGap (H s) (P s) (gap s))
    (hgap_cont : ContinuousOn gap (Set.Icc (0 : ℝ) 1)) :
    let I : Set ℝ := Set.Icc (0 : ℝ) 1
    let H' := deriv H
    let H'' := deriv H'
    let P' := derivWithin P I
    let S := fun s => reducedResolvent (H s) (P s) (E s)
    let X := fun s => -(S s * S s * H' s * P s)
    (∀ s ∈ I, HasDerivAt H (H' s) s) ∧
    ContinuousOn H' I ∧ ContinuousOn H'' I ∧
    (∀ s ∈ I, HasDerivWithinAt P (P' s) I s) ∧
    ContinuousOn P' I ∧ (∀ s ∈ I, (P' s).IsHermitian) ∧
    (∀ s ∈ I, P' s * P s + P s * P' s = P' s) ∧
    (∀ s ∈ I, P s * P' s * P s = 0) ∧
    (∀ s ∈ I, P' s * P s = -S s * H' s * P s) ∧
    (∀ s ∈ I, (H s - (E s : ℂ) • 1) * S s = 1 - P s) ∧
    (∃ X' : ℝ → Matrix ι ι ℂ,
      (∀ s ∈ I, HasDerivWithinAt X (X' s) I s) ∧
      ContinuousOn X' I ∧
      (∀ s ∈ I, ‖X s‖ ≤ ‖H' s‖ / gap s ^ 2) ∧
      (∀ s ∈ I, ‖X' s * P s‖ ≤ ‖H'' s‖ / gap s ^ 2 + 7 * ‖H' s‖ ^ 2 / gap s ^ 3)) := by
  intro I H' H'' P' S X
  have hI_uniq : UniqueDiffOn ℝ I := uniqueDiffOn_Icc zero_lt_one
  have hH_cont : ContinuousOn H I := fun s hs => (hH_diff s hs).continuousAt.continuousWithinAt
  have hE_cont : ContinuousOn E I := by
    intro s₀ hs₀
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    have hf_cont : ContinuousWithinAt (fun s => H s * P s - (E s₀ : ℂ) • P s) I s₀ :=
      ((hH_cont s₀ hs₀).mul (hP_cont s₀ hs₀)).sub ((hP_cont s₀ hs₀).const_smul (E s₀ : ℂ))
    rw [Metric.continuousWithinAt_iff] at hf_cont
    rcases hf_cont ε hε with ⟨δ, hδ, hdist⟩
    refine ⟨δ, hδ, fun s hs hds => ?_⟩
    have h1 := hdist hs hds
    have hval0 : H s₀ * P s₀ - (E s₀ : ℂ) • P s₀ = 0 := by rw [hE s₀ hs₀, sub_self]
    rw [hval0, dist_zero_right] at h1
    have hvals : H s * P s - (E s₀ : ℂ) • P s = ((E s - E s₀ : ℝ) : ℂ) • P s := by
      rw [hE s hs, Complex.ofReal_sub, sub_smul]
    rw [hvals, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      norm_isOrthoProj_eq_one (hP_spec s hs).toIsOrthoProj (hP_ne s hs), mul_one] at h1
    simpa [Real.dist_eq] using h1
  have hP_loc : ∀ s₀ ∈ I, ∃ Q : ℝ → Matrix ι ι ℂ,
      ContDiffWithinAt ℝ 2 Q I s₀ ∧ P =ᶠ[nhdsWithin s₀ I] Q := by
    intro s₀ hs₀
    set g₀ := gap s₀
    have hg₀ : 0 < g₀ := (hgap s₀ hs₀).pos
    set a := E s₀ - g₀ / 2
    set b := E s₀ + g₀ / 2
    set Q := fun s => intervalSpectralProj (H s) a b
    have hAvoid : ∀ c : ℝ, |E s₀ - c| = g₀ / 2 → ∀ j, (hH_herm s₀ hs₀).eigenvalues j ≠ c := by
      intro c hc j hj
      have hex_u : ∃ u : EuclideanSpace ℂ ι, u ≠ 0 ∧ (P s₀).toEuclideanLin u = u := by
        have hex : ∃ w : EuclideanSpace ℂ ι, (P s₀).toEuclideanLin w ≠ 0 := by
          by_contra hall; push Not at hall
          apply hP_ne s₀ hs₀
          apply (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)).injective
          ext1 w
          change (Matrix.toEuclideanCLM (𝕜 := ℂ) (P s₀)) w = (Matrix.toEuclideanCLM (𝕜 := ℂ) 0) w
          rw [map_zero, zero_apply, Matrix.toEuclideanCLM_apply]; exact hall w
        rcases hex with ⟨w, hw⟩
        exact ⟨(P s₀).toEuclideanLin w, hw, by rw [← toEuclideanLin_mul, (hP_spec s₀ hs₀).mul_self]⟩
      rcases hex_u with ⟨u, hu_ne, hu_P⟩
      have hu_H : (H s₀).toEuclideanLin u = (E s₀ : ℂ) • u := by
        calc
          (H s₀).toEuclideanLin u = (H s₀).toEuclideanLin ((P s₀).toEuclideanLin u) := by rw [hu_P]
          _ = (H s₀ * P s₀).toEuclideanLin u := (toEuclideanLin_mul _ _ _).symm
          _ = ((E s₀ : ℂ) • P s₀).toEuclideanLin u := by rw [hE s₀ hs₀]
          _ = (E s₀ : ℂ) • u := by rw [map_smul, LinearMap.smul_apply, hu_P]
      set v := ((hH_herm s₀ hs₀).eigenvectorBasis j : EuclideanSpace ℂ ι)
      have hv_ne : v ≠ 0 := by
        have h1 : ‖v‖ = 1 := (hH_herm s₀ hs₀).eigenvectorBasis.orthonormal.1 j
        intro h0; simp [h0] at h1
      have hv_H : (H s₀).toEuclideanLin v = ((hH_herm s₀ hs₀).eigenvalues j : ℂ) • v :=
        toEuclideanLin_eigenvectorBasis (hH_herm s₀ hs₀) j
      have hPv0 : (P s₀).toEuclideanLin v = 0 := by
        have h1 : (H s₀).toEuclideanLin ((P s₀).toEuclideanLin v) =
            (E s₀ : ℂ) • (P s₀).toEuclideanLin v := by
          rw [← toEuclideanLin_mul, hE s₀ hs₀, map_smul, LinearMap.smul_apply]
        have h2 : (H s₀).toEuclideanLin ((P s₀).toEuclideanLin v) =
            ((hH_herm s₀ hs₀).eigenvalues j : ℂ) • (P s₀).toEuclideanLin v := by
          rw [← toEuclideanLin_mul, (hP_spec s₀ hs₀).comm, toEuclideanLin_mul, hv_H, map_smul]
        have h3 : ((E s₀ - (hH_herm s₀ hs₀).eigenvalues j : ℝ) : ℂ) •
            (P s₀).toEuclideanLin v = 0 := by
          rw [Complex.ofReal_sub, sub_smul, ← h1, ← h2, sub_self]
        rcases smul_eq_zero.mp h3 with hsc | hvec
        · exfalso
          have hEq := sub_eq_zero.mp (Complex.ofReal_eq_zero.mp hsc)
          rw [hEq, hj, sub_self, abs_zero] at hc
          linarith
        · exact hvec
      have hge := (hgap s₀ hs₀).gap_le u v (E s₀) ((hH_herm s₀ hs₀).eigenvalues j)
        hu_ne hv_ne hu_P hPv0 hu_H hv_H
      rw [hj, hc] at hge
      linarith
    have ha_ne : ∀ j, (hH_herm s₀ hs₀).eigenvalues j ≠ a :=
      hAvoid a (by rw [show E s₀ - a = g₀ / 2 by ring, abs_of_pos (by linarith)])
    have hb_ne : ∀ j, (hH_herm s₀ hs₀).eigenvalues j ≠ b :=
      hAvoid b (by rw [show E s₀ - b = -(g₀ / 2) by ring, abs_neg, abs_of_pos (by linarith)])
    have hQ_smooth : ContDiffWithinAt ℝ 2 Q I s₀ :=
      contDiffWithinAt_intervalSpectralProj hs₀ (hH_diff s₀ hs₀).contDiffWithinAt hH_herm
        ha_ne hb_ne
    have hevE : ∀ᶠ s in nhdsWithin s₀ I, |E s - E s₀| < g₀ / 4 := by
      have h1 := (hE_cont s₀ hs₀).tendsto
      have hmem : Set.Ioo (E s₀ - g₀ / 4) (E s₀ + g₀ / 4) ∈ nhds (E s₀) :=
        Ioo_mem_nhds (by linarith) (by linarith)
      filter_upwards [h1 hmem] with s hs
      rw [abs_lt]
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hevG : ∀ᶠ s in nhdsWithin s₀ I, 3 * g₀ / 4 < gap s := by
      have h1 := (hgap_cont s₀ hs₀).tendsto
      have hmem : Set.Ioi (3 * g₀ / 4) ∈ nhds g₀ := Ioi_mem_nhds (by linarith)
      exact h1 hmem
    refine ⟨Q, hQ_smooth, ?_⟩
    filter_upwards [self_mem_nhdsWithin, hevE, hevG] with s hs hEs hGs
    have hE1 : E s - E s₀ < g₀ / 4 := (abs_lt.mp hEs).2
    have hE2 : -(g₀ / 4) < E s - E s₀ := (abs_lt.mp hEs).1
    have ha_l : E s - gap s < a := by dsimp only [a]; linarith
    have ha_h : a < E s := by dsimp only [a]; linarith
    have hb_l : E s < b := by dsimp only [b]; linarith
    have hb_h : b < E s + gap s := by dsimp only [b]; linarith
    exact (intervalSpectralProj_eq_of_isSpectralProj (hH_herm s hs) (hP_spec s hs)
      (hE s hs) (hP_ne s hs) (hgap s hs) ha_l ha_h hb_l hb_h).symm
  have hH_deriv : ∀ s ∈ I, HasDerivAt H (H' s) s := fun s hs =>
    ((hH_diff s hs).differentiableAt (by norm_num)).hasDerivAt
  have hH'_diff : ∀ s ∈ I, ContDiffAt ℝ 1 H' s := fun s hs =>
    (hH_diff s hs).derivWithin (m := 1) (by norm_num)
  have hH'_deriv : ∀ s ∈ I, HasDerivAt H' (H'' s) s := fun s hs =>
    ((hH'_diff s hs).differentiableAt (by norm_num)).hasDerivAt
  have hH'_cont : ContinuousOn H' I := fun s hs => (hH'_diff s hs).continuousAt.continuousWithinAt
  have hH''_cont : ContinuousOn H'' I := fun s hs =>
    ((hH'_diff s hs).derivWithin (m := 0) (by norm_num)).continuousAt.continuousWithinAt
  have hP_cd : ContDiffOn ℝ 2 P I := by
    intro s₀ hs₀
    rcases hP_loc s₀ hs₀ with ⟨Q, hQ, heq⟩
    exact hQ.congr_of_eventuallyEq heq (heq.self_of_nhdsWithin hs₀)
  have hP_deriv : ∀ s ∈ I, HasDerivWithinAt P (P' s) I s := fun s hs =>
    ((hP_cd s hs).differentiableWithinAt (by norm_num)).hasDerivWithinAt
  have hP'_cont : ContinuousOn P' I :=
    (hP_cd.derivWithin hI_uniq (m := 1) (by norm_num)).continuousOn
  have hP'_herm : ∀ s ∈ I, (P' s).IsHermitian := fun s hs =>
    isHermitian_of_hasDerivWithinAt (hI_uniq s hs) hs
      (fun u hu => (hP_spec u hu).isHermitian) (hP_deriv s hs)
  have hE_eq_div : ∀ s ∈ I, E s = (H s * P s).trace.re / (P s).trace.re := by
    intro s hs
    have htr_pos := trace_re_pos_of_isOrthoProj (hP_spec s hs).toIsOrthoProj (hP_ne s hs)
    have h1 : (H s * P s).trace = (E s : ℂ) * (P s).trace := by
      rw [hE s hs, Matrix.trace_smul, smul_eq_mul]
    have hre : (H s * P s).trace.re = E s * (P s).trace.re := by
      rw [h1, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [hre, mul_div_cancel_right₀ _ htr_pos.ne']
  have hE_cd : ContDiffOn ℝ 1 E I := by
    have hnum : ContDiffOn ℝ 1 (fun s => (H s * P s).trace.re) I := by
      have hH1 : ContDiffOn ℝ 1 H I := fun s hs =>
        (hH_diff s hs).contDiffWithinAt.of_le (by norm_num)
      have hP1 : ContDiffOn ℝ 1 P I := hP_cd.of_le (by norm_num)
      exact (Complex.reCLM.contDiff.comp (traceCLM.contDiff)).comp_contDiffOn (hH1.mul hP1)
    have hden : ContDiffOn ℝ 1 (fun s => (P s).trace.re) I := by
      have hP1 : ContDiffOn ℝ 1 P I := hP_cd.of_le (by norm_num)
      exact (Complex.reCLM.contDiff.comp (traceCLM.contDiff)).comp_contDiffOn hP1
    have hdiv : ContDiffOn ℝ 1 (fun s => (H s * P s).trace.re / (P s).trace.re) I :=
      hnum.div hden fun s hs =>
        (trace_re_pos_of_isOrthoProj (hP_spec s hs).toIsOrthoProj (hP_ne s hs)).ne'
    exact hdiv.congr hE_eq_div
  set E' : ℝ → ℝ := derivWithin E I
  have hE_deriv : ∀ s ∈ I, HasDerivWithinAt E (E' s) I s := fun s hs =>
    ((hE_cd s hs).differentiableWithinAt (by norm_num)).hasDerivWithinAt
  have hE'_cont : ContinuousOn E' I :=
    (hE_cd.derivWithin hI_uniq (m := 0) (by norm_num)).continuousOn
  have hS_props : ∀ s ∈ I,
      (S s).IsHermitian ∧ S s * P s = 0 ∧ P s * S s = 0 ∧
      (H s - (E s : ℂ) • 1) * S s = 1 - P s ∧
      S s * (H s - (E s : ℂ) • 1) = 1 - P s ∧
      ‖S s‖ ≤ 1 / gap s := fun s hs =>
    reducedResolvent_props (hH_herm s hs) (hP_spec s hs) (hE s hs) (hgap s hs) (hP_ne s hs)
  have heig_deriv : ∀ s ∈ I,
      P' s * P s = -S s * H' s * P s ∧
      P s * H' s * P s = (E' s : ℂ) • P s ∧
      |E' s| ≤ ‖H' s‖ ∧
      ‖P' s * P s‖ ≤ ‖H' s‖ / gap s := fun s hs =>
    eigenproj_deriv_formulas (hI_uniq s hs) hs (hH_herm s hs) hP_spec hE (hgap s hs) (hP_ne s hs)
      (hH_deriv s hs).hasDerivWithinAt (hP_deriv s hs) (hE_deriv s hs)
  have hP'_idem : ∀ s ∈ I, P' s * P s + P s * P' s = P' s := by
    intro s hs
    have h1 : HasDerivWithinAt (fun u => P u * P u) (P' s * P s + P s * P' s) I s :=
      (hP_deriv s hs).mul (hP_deriv s hs)
    have h2 : HasDerivWithinAt (fun u => P u * P u) (P' s) I s :=
      (hP_deriv s hs).congr (fun u hu => (hP_spec u hu).mul_self) (hP_spec s hs).mul_self
    exact (h1.derivWithin (hI_uniq s hs)).symm.trans (h2.derivWithin (hI_uniq s hs))
  have hPP'P : ∀ s ∈ I, P s * P' s * P s = 0 := by
    intro s hs
    have h1 : P s * (P' s * P s + P s * P' s) * P s = P s * P' s * P s := by rw [hP'_idem s hs]
    have h2 : P s * (P' s * P s + P s * P' s) * P s = P s * P' s * P s + P s * P' s * P s := by
      simp only [mul_add, add_mul, Matrix.mul_assoc]
      rw [(hP_spec s hs).mul_self, ← Matrix.mul_assoc (P s) (P s), (hP_spec s hs).mul_self]
    have h3 : P s * P' s * P s + P s * P' s * P s = P s * P' s * P s := h2.symm.trans h1
    simpa using congrArg (fun M => M - P s * P' s * P s) h3
  set S' : ℝ → Matrix ι ι ℂ := fun s =>
    -S s * (H' s - (E' s : ℂ) • 1) * S s + S s * S s * H' s * P s + P s * H' s * S s * S s
  have hS_deriv : ∀ s ∈ I, HasDerivWithinAt S (S' s) I s := by
    intro s hs
    set M : ℝ → Matrix ι ι ℂ := fun u => H u - (E u : ℂ) • 1 + P u
    have hM_unit : ∀ u ∈ I, IsUnit (M u) := fun u hu =>
      isUnit_sub_smul_add_proj (hH_herm u hu) (hP_spec u hu) (hE u hu) (hgap u hu) (hP_ne u hu)
    have hM_deriv : HasDerivWithinAt M (H' s - (E' s : ℂ) • 1 + P' s) I s := by
      have hEc : HasDerivWithinAt (fun u => (E u : ℂ)) (E' s : ℂ) I s :=
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivWithinAt s (hE_deriv s hs)
      exact ((hH_deriv s hs).hasDerivWithinAt.sub (hEc.smul_const 1)).add (hP_deriv s hs)
    have hMinv_d := hasDerivWithinAt_matrix_inv hs hM_unit hM_deriv
    have hQ_d : HasDerivWithinAt (fun u => (1 : Matrix ι ι ℂ) - P u) (-P' s) I s := by
      have h1 := (hasDerivWithinAt_const s I (1 : Matrix ι ι ℂ)).sub (hP_deriv s hs)
      convert h1 using 1
      simp
    have hS_d0 : ∃ D : Matrix ι ι ℂ, HasDerivWithinAt S D I s := by
      have hS_eq : ∀ u ∈ I, S u = (M u)⁻¹ * (1 - P u) := by
        intro u hu
        have hMS : M u * S u = 1 - P u := by
          simp only [M, add_mul, (hS_props u hu).2.2.2.1, (hS_props u hu).2.2.1, add_zero]
        have hMinv_mul : (M u)⁻¹ * M u = 1 :=
          Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (hM_unit u hu))
        calc
          S u = ((M u)⁻¹ * M u) * S u := by rw [hMinv_mul, Matrix.one_mul]
          _ = (M u)⁻¹ * (M u * S u) := Matrix.mul_assoc _ _ _
          _ = (M u)⁻¹ * (1 - P u) := by rw [hMS]
      exact ⟨_, (hMinv_d.mul hQ_d).congr hS_eq (hS_eq s hs)⟩
    rcases hS_d0 with ⟨D, hD⟩
    have hDP : D * P s = S s * S s * H' s * P s := by
      have h1 : HasDerivWithinAt (fun u => S u * P u) (D * P s + S s * P' s) I s :=
        hD.mul (hP_deriv s hs)
      have h2 : HasDerivWithinAt (fun u => S u * P u) 0 I s :=
        (hasDerivWithinAt_const s I (0 : Matrix ι ι ℂ)).congr
          (fun u hu => (hS_props u hu).2.1) (hS_props s hs).2.1
      have hsum0 : D * P s + S s * P' s = 0 :=
        (h1.derivWithin (hI_uniq s hs)).symm.trans (h2.derivWithin (hI_uniq s hs))
      have hDP1 : D * P s = -(S s * P' s) := eq_neg_of_add_eq_zero_left hsum0
      calc
        D * P s = (D * P s) * P s := by rw [Matrix.mul_assoc, (hP_spec s hs).mul_self]
        _ = -(S s * P' s) * P s := by rw [hDP1]
        _ = -(S s * (P' s * P s)) := by simp only [neg_mul, Matrix.mul_assoc]
        _ = -(S s * (-S s * H' s * P s)) := by rw [(heig_deriv s hs).1]
        _ = S s * S s * H' s * P s := by simp [Matrix.mul_assoc]
    have hDQ : D * (1 - P s) = -S s * (H' s - (E' s : ℂ) • 1) * S s + P s * H' s * S s * S s := by
      have hEc : HasDerivWithinAt (fun u => (E u : ℂ)) (E' s : ℂ) I s :=
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivWithinAt s (hE_deriv s hs)
      have hHE_d : HasDerivWithinAt (fun u => H u - (E u : ℂ) • 1)
          (H' s - (E' s : ℂ) • 1) I s :=
        (hH_deriv s hs).hasDerivWithinAt.sub (hEc.smul_const 1)
      have h1 : HasDerivWithinAt (fun u => S u * (H u - (E u : ℂ) • 1))
          (D * (H s - (E s : ℂ) • 1) + S s * (H' s - (E' s : ℂ) • 1)) I s :=
        hD.mul hHE_d
      have h2 : HasDerivWithinAt (fun u => S u * (H u - (E u : ℂ) • 1)) (-P' s) I s :=
        hQ_d.congr (fun u hu => (hS_props u hu).2.2.2.2.1) (hS_props s hs).2.2.2.2.1
      have hrel : D * (H s - (E s : ℂ) • 1) + S s * (H' s - (E' s : ℂ) • 1) = -P' s :=
        (h1.derivWithin (hI_uniq s hs)).symm.trans (h2.derivWithin (hI_uniq s hs))
      have hPP'_eq : P s * P' s = -P s * H' s * S s := by
        have hH'_herm : (H' s).IsHermitian :=
          isHermitian_of_hasDerivWithinAt (hI_uniq s hs) hs hH_herm
            (hH_deriv s hs).hasDerivWithinAt
        have hc := congrArg Matrix.conjTranspose (heig_deriv s hs).1
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_neg, (hP_spec s hs).isHermitian.eq, (hP'_herm s hs).eq,
          (hS_props s hs).1.eq, hH'_herm.eq] at hc
        simpa [Matrix.mul_assoc] using hc
      have hP'S : P' s * S s = -P s * H' s * S s * S s := by
        calc
          P' s * S s = (P' s * P s + P s * P' s) * S s := by rw [hP'_idem s hs]
          _ = P' s * (P s * S s) + (P s * P' s) * S s := by simp only [add_mul, Matrix.mul_assoc]
          _ = (P s * P' s) * S s := by rw [(hS_props s hs).2.2.1, Matrix.mul_zero, zero_add]
          _ = -P s * H' s * S s * S s := by rw [hPP'_eq]
      have hmul := congrArg (fun Z => Z * S s) hrel
      simp only [add_mul, Matrix.mul_assoc, (hS_props s hs).2.2.2.1] at hmul
      have hmul' : D * (1 - P s) + S s * ((H' s - (E' s : ℂ) • 1) * S s) =
          -(P' s * S s) := by simpa [neg_mul] using hmul
      have hsub := eq_sub_of_add_eq hmul'
      rw [hP'S] at hsub
      calc
        D * (1 - P s) = -(-P s * H' s * S s * S s) - S s * ((H' s - (E' s : ℂ) • 1) * S s) := hsub
        _ = -S s * (H' s - (E' s : ℂ) • 1) * S s + P s * H' s * S s * S s := by
            simp only [neg_mul, neg_neg, Matrix.mul_assoc]
            abel
    have hD_eq : D = S' s := by
      calc
        D = D * (1 - P s) + D * P s := by simp [mul_sub]
        _ = (-S s * (H' s - (E' s : ℂ) • 1) * S s + P s * H' s * S s * S s) +
              S s * S s * H' s * P s := by rw [hDQ, hDP]
        _ = S' s := by simp only [S']; abel
    rwa [hD_eq] at hD
  have hS_cont : ContinuousOn S I := fun s hs => (hS_deriv s hs).continuousWithinAt
  set X' : ℝ → Matrix ι ι ℂ := fun s =>
    -(S' s * S s * H' s * P s + S s * S' s * H' s * P s +
      S s * S s * H'' s * P s + S s * S s * H' s * P' s)
  have hX_deriv : ∀ s ∈ I, HasDerivWithinAt X (X' s) I s := by
    intro s hs
    have hd1 : HasDerivWithinAt (fun u => S u * S u) (S' s * S s + S s * S' s) I s :=
      (hS_deriv s hs).mul (hS_deriv s hs)
    have hd2 : HasDerivWithinAt (fun u => S u * S u * H' u)
        ((S' s * S s + S s * S' s) * H' s + S s * S s * H'' s) I s :=
      hd1.mul (hH'_deriv s hs).hasDerivWithinAt
    have hd3 : HasDerivWithinAt (fun u => S u * S u * H' u * P u)
        (((S' s * S s + S s * S' s) * H' s + S s * S s * H'' s) * P s +
          S s * S s * H' s * P' s) I s :=
      hd2.mul (hP_deriv s hs)
    have hd4 := hd3.neg
    convert hd4 using 1
    simp only [X', add_mul]
  have hS'_cont : ContinuousOn S' I := by
    have hEc : ContinuousOn (fun s => (E' s : ℂ)) I :=
      Complex.ofRealCLM.continuous.comp_continuousOn hE'_cont
    have h1 : ContinuousOn (fun s => -S s * (H' s - (E' s : ℂ) • 1) * S s) I :=
      (hS_cont.neg.mul (hH'_cont.sub (hEc.smul continuousOn_const))).mul hS_cont
    have h2 : ContinuousOn (fun s => S s * S s * H' s * P s) I :=
      ((hS_cont.mul hS_cont).mul hH'_cont).mul hP_cont
    have h3 : ContinuousOn (fun s => P s * H' s * S s * S s) I :=
      ((hP_cont.mul hH'_cont).mul hS_cont).mul hS_cont
    exact (h1.add h2).add h3
  have hX'_cont : ContinuousOn X' I := by
    have h1 := ((hS'_cont.mul hS_cont).mul hH'_cont).mul hP_cont
    have h2 := ((hS_cont.mul hS'_cont).mul hH'_cont).mul hP_cont
    have h3 := ((hS_cont.mul hS_cont).mul hH''_cont).mul hP_cont
    have h4 := ((hS_cont.mul hS_cont).mul hH'_cont).mul hP'_cont
    exact (((h1.add h2).add h3).add h4).neg
  have hX_norm : ∀ s ∈ I, ‖X s‖ ≤ ‖H' s‖ / gap s ^ 2 := by
    intro s hs
    have hS1 := (hS_props s hs).2.2.2.2.2
    have hP1 := norm_isOrthoProj_le_one (hP_spec s hs).toIsOrthoProj
    have hg := (hgap s hs).pos
    simp only [X, norm_neg]
    calc
      ‖S s * S s * H' s * P s‖ ≤ ‖S s * S s * H' s‖ * ‖P s‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖S s * S s‖ * ‖H' s‖) * 1 :=
          mul_le_mul (Matrix.l2_opNorm_mul _ _) hP1 (norm_nonneg _) (by positivity)
      _ = ‖S s * S s‖ * ‖H' s‖ := mul_one _
      _ ≤ (‖S s‖ * ‖S s‖) * ‖H' s‖ :=
          mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      _ ≤ (1 / gap s * (1 / gap s)) * ‖H' s‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hS1 hS1 (norm_nonneg _) (by positivity)) (norm_nonneg _)
      _ = ‖H' s‖ / gap s ^ 2 := by ring
  have hX'P_norm : ∀ s ∈ I,
      ‖X' s * P s‖ ≤ ‖H'' s‖ / gap s ^ 2 + 7 * ‖H' s‖ ^ 2 / gap s ^ 3 := by
    intro s hs
    have ⟨_, hSP, hPS, _, _, hSn⟩ := hS_props s hs
    have ⟨hP'P, hPH'P, hE'n, _⟩ := heig_deriv s hs
    have hP1 := norm_isOrthoProj_le_one (hP_spec s hs).toIsOrthoProj
    have hPP := (hP_spec s hs).mul_self
    have hg := (hgap s hs).pos
    have hSn3 : ‖S s‖ ^ 3 ≤ 1 / gap s ^ 3 := by
      calc
        ‖S s‖ ^ 3 ≤ (1 / gap s) ^ 3 := pow_le_pow_left₀ (norm_nonneg _) hSn 3
        _ = 1 / gap s ^ 3 := by ring
    have hSn2 : ‖S s‖ ^ 2 ≤ 1 / gap s ^ 2 := by
      calc
        ‖S s‖ ^ 2 ≤ (1 / gap s) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hSn 2
        _ = 1 / gap s ^ 2 := by ring
    have hS2 : ‖S s * S s‖ ≤ ‖S s‖ * ‖S s‖ := Matrix.l2_opNorm_mul _ _
    have hSSS : ‖S s * S s * S s‖ ≤ 1 / gap s ^ 3 := by
      calc
        ‖S s * S s * S s‖ ≤ ‖S s * S s‖ * ‖S s‖ := Matrix.l2_opNorm_mul _ _
        _ ≤ (‖S s‖ * ‖S s‖) * ‖S s‖ := by gcongr
        _ = ‖S s‖ ^ 3 := by ring
        _ ≤ 1 / gap s ^ 3 := hSn3
    have hSSHS : ‖S s * S s * H' s * S s * H' s * P s‖ ≤ ‖H' s‖ ^ 2 / gap s ^ 3 := by
      calc
        ‖S s * S s * H' s * S s * H' s * P s‖
            ≤ ‖S s * S s * H' s * S s * H' s‖ * ‖P s‖ := Matrix.l2_opNorm_mul _ _
        _ ≤ (‖S s * S s * H' s * S s‖ * ‖H' s‖) * 1 :=
            mul_le_mul (Matrix.l2_opNorm_mul _ _) hP1 (norm_nonneg _) (by positivity)
        _ = ‖S s * S s * H' s * S s‖ * ‖H' s‖ := mul_one _
        _ ≤ ((‖S s * S s‖ * ‖H' s‖) * ‖S s‖) * ‖H' s‖ := by
            have h1 : ‖S s * S s * H' s * S s‖ ≤ (‖S s * S s‖ * ‖H' s‖) * ‖S s‖ :=
              (Matrix.l2_opNorm_mul _ _).trans
                (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
            exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
        _ ≤ ((‖S s‖ * ‖S s‖ * ‖H' s‖) * ‖S s‖) * ‖H' s‖ := by gcongr
        _ = ‖S s‖ ^ 3 * ‖H' s‖ ^ 2 := by ring
        _ ≤ (1 / gap s ^ 3) * ‖H' s‖ ^ 2 := by gcongr
        _ = ‖H' s‖ ^ 2 / gap s ^ 3 := by ring
    have hE'term : ‖(E' s : ℂ) • (S s * S s * S s * H' s * P s)‖ ≤ ‖H' s‖ ^ 2 / gap s ^ 3 := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      have h2 : ‖S s * S s * S s * H' s * P s‖ ≤ 1 / gap s ^ 3 * ‖H' s‖ := by
        calc
          ‖S s * S s * S s * H' s * P s‖ ≤ ‖S s * S s * S s * H' s‖ * ‖P s‖ :=
              Matrix.l2_opNorm_mul _ _
          _ ≤ (‖S s * S s * S s‖ * ‖H' s‖) * 1 :=
              mul_le_mul (Matrix.l2_opNorm_mul _ _) hP1 (norm_nonneg _) (by positivity)
          _ = ‖S s * S s * S s‖ * ‖H' s‖ := mul_one _
          _ ≤ (1 / gap s ^ 3) * ‖H' s‖ := by gcongr
      calc
        |E' s| * ‖S s * S s * S s * H' s * P s‖
            ≤ ‖H' s‖ * (1 / gap s ^ 3 * ‖H' s‖) :=
              mul_le_mul hE'n h2 (norm_nonneg _) (norm_nonneg _)
        _ = ‖H' s‖ ^ 2 / gap s ^ 3 := by ring
    have ht3 : ‖S s * S s * H'' s * P s * P s‖ ≤ ‖H'' s‖ / gap s ^ 2 := by
      rw [Matrix.mul_assoc _ (P s) (P s), hPP]
      calc
        ‖S s * S s * H'' s * P s‖ ≤ ‖S s * S s * H'' s‖ * ‖P s‖ := Matrix.l2_opNorm_mul _ _
        _ ≤ (‖S s * S s‖ * ‖H'' s‖) * 1 :=
            mul_le_mul (Matrix.l2_opNorm_mul _ _) hP1 (norm_nonneg _) (by positivity)
        _ = ‖S s * S s‖ * ‖H'' s‖ := mul_one _
        _ ≤ ‖S s‖ ^ 2 * ‖H'' s‖ := by rw [sq]; gcongr
        _ ≤ (1 / gap s ^ 2) * ‖H'' s‖ := by gcongr
        _ = ‖H'' s‖ / gap s ^ 2 := by ring
    have ht4 : ‖S s * S s * H' s * P' s * P s‖ ≤ ‖H' s‖ ^ 2 / gap s ^ 3 := by
      have heq : S s * S s * H' s * P' s * P s = -(S s * S s * H' s * S s * H' s * P s) := by
        calc
          S s * S s * H' s * P' s * P s = S s * S s * H' s * (P' s * P s) := by
              simp only [Matrix.mul_assoc]
          _ = S s * S s * H' s * (-S s * H' s * P s) := by rw [hP'P]
          _ = -(S s * S s * H' s * S s * H' s * P s) := by simp [Matrix.mul_assoc]
      rw [heq, norm_neg]
      exact hSSHS
    have ht2 : ‖S s * S' s * H' s * P s * P s‖ ≤ 3 * (‖H' s‖ ^ 2 / gap s ^ 3) := by
      have heq : S s * S' s * H' s * P s * P s =
          -(S s * S s * H' s * S s * H' s * P s) +
            (E' s : ℂ) • (S s * S s * S s * H' s * P s) +
            (E' s : ℂ) • (S s * S s * S s * H' s * P s) := by
        have hS_S' : S s * S' s =
            -S s * S s * (H' s - (E' s : ℂ) • 1) * S s + S s * S s * S s * H' s * P s := by
          simp only [S', mul_add]
          have h0 : S s * (P s * H' s * S s * S s) = 0 := by
            rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hSP,
              Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul]
          rw [h0, add_zero]
          simp only [mul_neg, neg_mul, Matrix.mul_assoc]
        calc
          S s * S' s * H' s * P s * P s = (S s * S' s) * H' s * P s := by
              rw [Matrix.mul_assoc _ (P s) (P s), hPP]
          _ = (-S s * S s * (H' s - (E' s : ℂ) • 1) * S s + S s * S s * S s * H' s * P s) *
                H' s * P s := by rw [hS_S']
          _ = -S s * S s * (H' s - (E' s : ℂ) • 1) * S s * H' s * P s +
                S s * S s * S s * H' s * (P s * H' s * P s) := by
              simp only [add_mul, Matrix.mul_assoc]
          _ = _ := by
              rw [hPH'P]
              simp only [mul_sub, sub_mul, neg_mul, Matrix.mul_smul, Matrix.smul_mul,
                Matrix.mul_one, Matrix.mul_assoc]
              abel
      rw [heq]
      have ha : ‖-(S s * S s * H' s * S s * H' s * P s)‖ ≤ ‖H' s‖ ^ 2 / gap s ^ 3 := by
        rw [norm_neg]; exact hSSHS
      have htri1 := norm_add_le
        (-(S s * S s * H' s * S s * H' s * P s) + (E' s : ℂ) • (S s * S s * S s * H' s * P s))
        ((E' s : ℂ) • (S s * S s * S s * H' s * P s))
      have htri2 := norm_add_le (-(S s * S s * H' s * S s * H' s * P s))
        ((E' s : ℂ) • (S s * S s * S s * H' s * P s))
      linarith
    have ht1 : ‖S' s * S s * H' s * P s * P s‖ ≤ 3 * (‖H' s‖ ^ 2 / gap s ^ 3) := by
      have heq : S' s * S s * H' s * P s * P s =
          -(S s * H' s * S s * S s * H' s * P s) +
            (E' s : ℂ) • (S s * S s * S s * H' s * P s) +
            P s * H' s * S s * S s * S s * H' s * P s := by
        have hS'_S : S' s * S s =
            -S s * (H' s - (E' s : ℂ) • 1) * S s * S s + P s * H' s * S s * S s * S s := by
          simp only [S', add_mul]
          have h0 : S s * S s * H' s * P s * S s = 0 := by
            rw [Matrix.mul_assoc (S s * S s * H' s) (P s) (S s), hPS, Matrix.mul_zero]
          rw [h0, add_zero]
        calc
          S' s * S s * H' s * P s * P s = (S' s * S s) * H' s * P s := by
              rw [Matrix.mul_assoc _ (P s) (P s), hPP]
          _ = (-S s * (H' s - (E' s : ℂ) • 1) * S s * S s +
                P s * H' s * S s * S s * S s) * H' s * P s := by rw [hS'_S]
          _ = _ := by
              simp only [add_mul, mul_sub, sub_mul, neg_mul, Matrix.mul_smul, Matrix.smul_mul,
                Matrix.mul_one, Matrix.mul_assoc]
              abel
      rw [heq]
      have ha : ‖-(S s * H' s * S s * S s * H' s * P s)‖ ≤ ‖H' s‖ ^ 2 / gap s ^ 3 := by
        rw [norm_neg]
        calc
          ‖S s * H' s * S s * S s * H' s * P s‖
              ≤ ‖S s * H' s * S s * S s * H' s‖ * ‖P s‖ := Matrix.l2_opNorm_mul _ _
          _ ≤ (‖S s * H' s * S s * S s‖ * ‖H' s‖) * 1 :=
              mul_le_mul (Matrix.l2_opNorm_mul _ _) hP1 (norm_nonneg _) (by positivity)
          _ = ‖S s * H' s * S s * S s‖ * ‖H' s‖ := mul_one _
          _ ≤ (((‖S s‖ * ‖H' s‖) * ‖S s‖) * ‖S s‖) * ‖H' s‖ := by
              have h1 : ‖S s * H' s * S s * S s‖ ≤ ((‖S s‖ * ‖H' s‖) * ‖S s‖) * ‖S s‖ := by
                calc
                  ‖S s * H' s * S s * S s‖ ≤ ‖S s * H' s * S s‖ * ‖S s‖ := Matrix.l2_opNorm_mul _ _
                  _ ≤ (‖S s * H' s‖ * ‖S s‖) * ‖S s‖ :=
                      mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
                  _ ≤ ((‖S s‖ * ‖H' s‖) * ‖S s‖) * ‖S s‖ :=
                      mul_le_mul_of_nonneg_right
                        (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
                        (norm_nonneg _)
              exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
          _ = ‖S s‖ ^ 3 * ‖H' s‖ ^ 2 := by ring
          _ ≤ (1 / gap s ^ 3) * ‖H' s‖ ^ 2 := by gcongr
          _ = ‖H' s‖ ^ 2 / gap s ^ 3 := by ring
      have hc : ‖P s * H' s * S s * S s * S s * H' s * P s‖ ≤ ‖H' s‖ ^ 2 / gap s ^ 3 := by
        calc
          ‖P s * H' s * S s * S s * S s * H' s * P s‖
              = ‖(P s * H' s) * (S s * S s * S s) * (H' s * P s)‖ := by
                simp only [Matrix.mul_assoc]
          _ ≤ ‖(P s * H' s) * (S s * S s * S s)‖ * ‖H' s * P s‖ := Matrix.l2_opNorm_mul _ _
          _ ≤ (‖P s * H' s‖ * ‖S s * S s * S s‖) * (‖H' s‖ * ‖P s‖) :=
              mul_le_mul (Matrix.l2_opNorm_mul _ _) (Matrix.l2_opNorm_mul _ _)
                (norm_nonneg _) (by positivity)
          _ ≤ ((‖P s‖ * ‖H' s‖) * (1 / gap s ^ 3)) * (‖H' s‖ * 1) := by
              have h1 := Matrix.l2_opNorm_mul (P s) (H' s)
              gcongr
          _ ≤ ((1 * ‖H' s‖) * (1 / gap s ^ 3)) * (‖H' s‖ * 1) := by gcongr
          _ = ‖H' s‖ ^ 2 / gap s ^ 3 := by ring
      have htri1 := norm_add_le
        (-(S s * H' s * S s * S s * H' s * P s) + (E' s : ℂ) • (S s * S s * S s * H' s * P s))
        (P s * H' s * S s * S s * S s * H' s * P s)
      have htri2 := norm_add_le (-(S s * H' s * S s * S s * H' s * P s))
        ((E' s : ℂ) • (S s * S s * S s * H' s * P s))
      linarith
    have hsplit : X' s * P s =
        -(S' s * S s * H' s * P s * P s + S s * S' s * H' s * P s * P s +
          S s * S s * H'' s * P s * P s + S s * S s * H' s * P' s * P s) := by
      simp only [X', neg_mul, add_mul]
    rw [hsplit, norm_neg]
    have h1 := norm_add_le
      (S' s * S s * H' s * P s * P s + S s * S' s * H' s * P s * P s +
        S s * S s * H'' s * P s * P s)
      (S s * S s * H' s * P' s * P s)
    have h2 := norm_add_le
      (S' s * S s * H' s * P s * P s + S s * S' s * H' s * P s * P s)
      (S s * S s * H'' s * P s * P s)
    have h3 := norm_add_le (S' s * S s * H' s * P s * P s) (S s * S' s * H' s * P s * P s)
    have h7 : 3 * (‖H' s‖ ^ 2 / gap s ^ 3) + 3 * (‖H' s‖ ^ 2 / gap s ^ 3) +
        ‖H' s‖ ^ 2 / gap s ^ 3 = 7 * ‖H' s‖ ^ 2 / gap s ^ 3 := by ring
    linarith
  exact ⟨hH_deriv, hH'_cont, hH''_cont, hP_deriv, hP'_cont, hP'_herm, hP'_idem, hPP'P,
    fun s hs => (heig_deriv s hs).1, fun s hs => (hS_props s hs).2.2.2.1,
    ⟨X', hX_deriv, hX'_cont, hX_norm, hX'P_norm⟩⟩

/-- Helper 2 for Lemma 4: Kato's intertwining unitary `W(s)` solving
`W'(s) = (-i T H(s) + [P'(s), P(s)]) W(s)`, `W(0) = 1`, and intertwining `W(s) P(0) = P(s) W(s)`. -/
private lemma adiabatic_kato_unitary {H P P' : ℝ → Matrix ι ι ℂ} {T : ℝ}
    (hH_cont : ContinuousOn H (Set.Icc (0 : ℝ) 1))
    (hH_herm : ∀ s ∈ Set.Icc (0 : ℝ) 1, (H s).IsHermitian)
    (hP_cont : ContinuousOn P (Set.Icc (0 : ℝ) 1))
    (hP_spec : ∀ s ∈ Set.Icc (0 : ℝ) 1, IsSpectralProj (H s) (P s))
    (hP_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt P (P' s) (Set.Icc (0 : ℝ) 1) s)
    (hP'_cont : ContinuousOn P' (Set.Icc (0 : ℝ) 1))
    (hP'_herm : ∀ s ∈ Set.Icc (0 : ℝ) 1, (P' s).IsHermitian)
    (hP'_idem : ∀ s ∈ Set.Icc (0 : ℝ) 1, P' s * P s + P s * P' s = P' s)
    (hPP'P : ∀ s ∈ Set.Icc (0 : ℝ) 1, P s * P' s * P s = 0) :
    let I : Set ℝ := Set.Icc (0 : ℝ) 1
    ∃ W : ℝ → Matrix ι ι ℂ,
      W 0 = 1 ∧
      (∀ s, W s ∈ Matrix.unitaryGroup ι ℂ) ∧
      (∀ s ∈ I, HasDerivAt W (((-Complex.I * (T : ℂ)) • H s + comm (P' s) (P s)) * W s) s) ∧
      (∀ s ∈ I, HasDerivAt (fun u => (W u)ᴴ)
        ((W s)ᴴ * ((Complex.I * (T : ℂ)) • H s - comm (P' s) (P s))) s) ∧
      (∀ s ∈ I, W s * P 0 = P s * W s) := by
  intro I
  have hI_uniq : UniqueDiffOn ℝ I := uniqueDiffOn_Icc zero_lt_one
  set K : ℝ → Matrix ι ι ℂ := fun u =>
    (-Complex.I * (T : ℂ)) • H (clamp01 u) + comm (P' (clamp01 u)) (P (clamp01 u))
  have hK_cont : Continuous K := by
    have hHc : Continuous (fun u => H (clamp01 u)) :=
      hH_cont.comp_continuous continuous_clamp01 clamp01_mem
    have hPc : Continuous (fun u => P (clamp01 u)) :=
      hP_cont.comp_continuous continuous_clamp01 clamp01_mem
    have hP'c : Continuous (fun u => P' (clamp01 u)) :=
      hP'_cont.comp_continuous continuous_clamp01 clamp01_mem
    have hKeq : K = fun u => (-Complex.I * (T : ℂ)) • H (clamp01 u) +
        (P' (clamp01 u) * P (clamp01 u) - P (clamp01 u) * P' (clamp01 u)) := by
      ext u i j; simp [K, comm_eq]
    rw [hKeq]
    exact (hHc.const_smul (-Complex.I * (T : ℂ))).add ((hP'c.mul hPc).sub (hPc.mul hP'c))
  have hK_skew : ∀ u, star (K u) = -K u := by
    intro u
    change (K u)ᴴ = -K u
    have hu := clamp01_mem u
    simp only [K, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, comm_conjTranspose,
      (hH_herm _ hu).eq, (hP'_herm _ hu).eq, (hP_spec _ hu).isHermitian.eq]
    rw [neg_add, ← neg_smul]
    congr 1
    simp
  set W : ℝ → Matrix ι ι ℂ := TauCeti.dysonSeriesLeft K
  have hW_zero : W 0 = 1 := TauCeti.dysonSeriesLeft_zero K
  have hW_unitary : ∀ s, W s ∈ Matrix.unitaryGroup ι ℂ := by
    intro s
    have hop := TauCeti.op_dysonSeriesLeft K s
    have hskew_op : ∀ u : ℝ, star ((MulOpposite.op ∘ K) u) = -(MulOpposite.op ∘ K) u := by
      intro u
      change star (MulOpposite.op (K u)) = -MulOpposite.op (K u)
      rw [← MulOpposite.op_star, hK_skew u, MulOpposite.op_neg]
    have hmem := TauCeti.dysonSeries_mem_unitary (MulOpposite.continuous_op.comp hK_cont) hskew_op s
    change TauCeti.dysonSeries (fun u => MulOpposite.op (K u)) s ∈ unitary (Matrix ι ι ℂ)ᵐᵒᵖ at hmem
    rw [← hop, Unitary.mem_iff] at hmem
    rw [Matrix.mem_unitaryGroup_iff']
    exact MulOpposite.op_injective (by rw [MulOpposite.op_mul, MulOpposite.op_star]; exact hmem.2)
  have hW_deriv : ∀ s ∈ I,
      HasDerivAt W (((-Complex.I * (T : ℂ)) • H s + comm (P' s) (P s)) * W s) s := by
    intro s hs
    have hd := TauCeti.hasDerivAt_dysonSeriesLeft hK_cont s
    have hKs : K s = (-Complex.I * (T : ℂ)) • H s + comm (P' s) (P s) := by
      simp [K, clamp01_eq_self hs]
    simpa [W, hKs] using hd
  have hW_conj_deriv : ∀ s ∈ I,
      HasDerivAt (fun u => (W u)ᴴ)
        ((W s)ᴴ * ((Complex.I * (T : ℂ)) • H s - comm (P' s) (P s))) s := by
    intro s hs
    have hd := conjTransposeCLM.hasFDerivAt.comp_hasDerivAt s (hW_deriv s hs)
    have hval : conjTransposeCLM (((-Complex.I * (T : ℂ)) • H s + comm (P' s) (P s)) * W s) =
        (W s)ᴴ * ((Complex.I * (T : ℂ)) • H s - comm (P' s) (P s)) := by
      change (((-Complex.I * (T : ℂ)) • H s + comm (P' s) (P s)) * W s)ᴴ = _
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
        comm_conjTranspose, (hH_herm s hs).eq, (hP'_herm s hs).eq, (hP_spec s hs).isHermitian.eq]
      congr 1
      simp [sub_eq_add_neg]
    rw [hval] at hd
    exact hd
  have hW_intertwine : ∀ s ∈ I, W s * P 0 = P s * W s := by
    set f : ℝ → Matrix ι ι ℂ := fun u => (W u)ᴴ * P u * W u
    have hf_zero : ∀ s ∈ I, HasDerivWithinAt f 0 I s := by
      intro s hs
      have hd1 := (hW_conj_deriv s hs).hasDerivWithinAt.mul (hP_deriv s hs)
      have hd2 := hd1.mul (hW_deriv s hs).hasDerivWithinAt
      convert hd2 using 1
      have hcommP : comm (P' s) (P s) * P s - P s * comm (P' s) (P s) = P' s := by
        calc
          comm (P' s) (P s) * P s - P s * comm (P' s) (P s)
              = (P' s * P s - P s * P' s) * P s - P s * (P' s * P s - P s * P' s) := by
                rw [comm_eq]
          _ = P' s * P s + P s * P' s := by
                simp only [sub_mul, mul_sub, Matrix.mul_assoc, (hP_spec s hs).mul_self]
                rw [← Matrix.mul_assoc (P s) (P' s) (P s), hPP'P s hs,
                  ← Matrix.mul_assoc (P s) (P s) (P' s), (hP_spec s hs).mul_self]
                abel
          _ = P' s := hP'_idem s hs
      have hHP_eq : H s * P s = P s * H s := (hP_spec s hs).comm
      have hmid : ((Complex.I * (T : ℂ)) • H s - comm (P' s) (P s)) * P s + P' s +
          P s * ((-Complex.I * (T : ℂ)) • H s + comm (P' s) (P s)) = 0 := by
        have h1 : (Complex.I * (T : ℂ)) • (P s * H s) +
            (-((Complex.I * (T : ℂ)) • (P s * H s))) = 0 := add_neg_cancel _
        have h2 : -(comm (P' s) (P s) * P s) + P' s + P s * comm (P' s) (P s) = 0 := by
          calc
            -(comm (P' s) (P s) * P s) + P' s + P s * comm (P' s) (P s)
                = P' s - (comm (P' s) (P s) * P s - P s * comm (P' s) (P s)) := by abel
            _ = P' s - P' s := by rw [hcommP]
            _ = 0 := sub_self _
        calc
          ((Complex.I * (T : ℂ)) • H s - comm (P' s) (P s)) * P s + P' s +
              P s * ((-Complex.I * (T : ℂ)) • H s + comm (P' s) (P s))
              = (Complex.I * (T : ℂ)) • (P s * H s) - comm (P' s) (P s) * P s + P' s +
                (-((Complex.I * (T : ℂ)) • (P s * H s)) + P s * comm (P' s) (P s)) := by
                rw [sub_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, neg_mul, neg_smul, hHP_eq]
          _ = ((Complex.I * (T : ℂ)) • (P s * H s) + -((Complex.I * (T : ℂ)) • (P s * H s))) +
                (-(comm (P' s) (P s) * P s) + P' s + P s * comm (P' s) (P s)) := by abel
          _ = 0 := by rw [h1, h2, add_zero]
      calc
        0 = (W s)ᴴ * 0 * W s := by simp
        _ = (W s)ᴴ * (((Complex.I * (T : ℂ)) • H s - comm (P' s) (P s)) * P s + P' s +
              P s * ((-Complex.I * (T : ℂ)) • H s + comm (P' s) (P s))) * W s := by rw [hmid]
        _ = ((W s)ᴴ * ((Complex.I * (T : ℂ)) • H s - comm (P' s) (P s)) * P s +
              (W s)ᴴ * P' s) * W s +
            (W s)ᴴ * P s * (((-Complex.I * (T : ℂ)) • H s + comm (P' s) (P s)) * W s) := by
            simp only [mul_add, add_mul, Matrix.mul_assoc]
    have hf_const : ∀ s ∈ I, f s = f 0 := by
      intro s hs
      have h0 := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := f) (f' := fun _ => 0) (C := 0) hf_zero (fun _ _ => by simp)
        ⟨le_refl 0, zero_le_one⟩ hs
      rw [zero_mul] at h0
      exact sub_eq_zero.mp (norm_le_zero_iff.mp h0)
    intro s hs
    have h1 := hf_const s hs
    simp only [f, hW_zero, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one] at h1
    have hWr : W s * (W s)ᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp (hW_unitary s)
    calc
      W s * P 0 = W s * ((W s)ᴴ * P s * W s) := by rw [h1]
      _ = (W s * (W s)ᴴ) * P s * W s := by simp only [Matrix.mul_assoc]
      _ = P s * W s := by rw [hWr, Matrix.one_mul]
  exact ⟨W, hW_zero, hW_unitary, hW_deriv, hW_conj_deriv, hW_intertwine⟩

/-- **Lemma 4 (Adiabatic theorem, Jansen–Ruskai–Seiler, `main.tex:255-272`)**:
Let `H : ℝ → Matrix ι ι ℂ` be a $C^2$ family of Hermitian Hamiltonians on `[0, 1]` with continuous
isolated eigenprojection branch `P(s)` (`H(s) P(s) = E(s) P(s)`, `P(s) ≠ 0`) separated from the
rest of the spectrum by a continuous positive spectral gap `gap(s) > 0`. Then for any `T > 0`,
`‖P(1) - A_T(1) P(0) A_T(1)ᴴ‖ ≤ adiabaticBound T H gap`. -/
theorem adiabatic_theorem {H P : ℝ → Matrix ι ι ℂ} {E gap : ℝ → ℝ} {T : ℝ}
    (hT : 0 < T)
    (hH_diff : ∀ s ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 2 H s)
    (hH_herm : ∀ s ∈ Set.Icc (0 : ℝ) 1, (H s).IsHermitian)
    (hP_cont : ContinuousOn P (Set.Icc (0 : ℝ) 1))
    (hP_spec : ∀ s ∈ Set.Icc (0 : ℝ) 1, IsSpectralProj (H s) (P s))
    (hE : ∀ s ∈ Set.Icc (0 : ℝ) 1, H s * P s = (E s : ℂ) • P s)
    (hP_ne : ∀ s ∈ Set.Icc (0 : ℝ) 1, P s ≠ 0)
    (hgap : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasSpectralGap (H s) (P s) (gap s))
    (hgap_cont : ContinuousOn gap (Set.Icc (0 : ℝ) 1)) :
    ‖P 1 - adiabaticEvolution H T 1 * P 0 * (adiabaticEvolution H T 1)ᴴ‖ ≤
      adiabaticBound T H gap := by
  set I : Set ℝ := Set.Icc (0 : ℝ) 1
  have hH_cont : ContinuousOn H I := fun s hs => (hH_diff s hs).continuousAt.continuousWithinAt
  have ⟨_, hH'_cont, hH''_cont, hP_deriv, hP'_cont, hP'_herm, hP'_idem, hPP'P, hP'P_eq,
    hHS_eq, X', hX_deriv, hX'_cont, hX_norm, hX'P_norm⟩ :=
    adiabatic_branch_smooth hH_diff hH_herm hP_cont hP_spec hE hP_ne hgap hgap_cont
  set H' := deriv H
  set H'' := deriv H'
  set P' := derivWithin P I
  set S := fun s => reducedResolvent (H s) (P s) (E s)
  set X := fun s => -(S s * S s * H' s * P s)
  rcases adiabatic_kato_unitary (T := T) hH_cont hH_herm hP_cont hP_spec hP_deriv hP'_cont
    hP'_herm hP'_idem hPP'P with
    ⟨W, hW_zero, hW_unitary, hW_deriv, _, hW_intertwine⟩
  set A : ℝ → Matrix ι ι ℂ := adiabaticEvolution H T
  have hA_zero : A 0 = 1 := adiabaticEvolution_zero H T
  have hA_unitary : ∀ s, A s ∈ Matrix.unitaryGroup ι ℂ := fun s =>
    adiabaticEvolution_mem_unitaryGroup hH_cont hH_herm T s
  have hA_deriv : ∀ s ∈ I, HasDerivAt A (((-Complex.I * (T : ℂ)) • H s) * A s) s :=
    fun s hs => hasDerivAt_adiabaticEvolution_of_mem hH_cont T hs
  have hA_conj_deriv : ∀ s ∈ I,
      HasDerivAt (fun u => (A u)ᴴ) ((A s)ᴴ * ((Complex.I * (T : ℂ)) • H s)) s := by
    intro s hs
    have hd := conjTransposeCLM.hasFDerivAt.comp_hasDerivAt s (hA_deriv s hs)
    have hval : conjTransposeCLM (((-Complex.I * (T : ℂ)) • H s) * A s) =
        (A s)ᴴ * ((Complex.I * (T : ℂ)) • H s) := by
      change (((-Complex.I * (T : ℂ)) • H s) * A s)ᴴ = _
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, (hH_herm s hs).eq]
      congr 1; simp
    rw [hval] at hd
    exact hd
  set cT : ℂ := (Complex.I * (T : ℂ))⁻¹
  have hcT_mul : cT * (Complex.I * (T : ℂ)) = 1 :=
    inv_mul_cancel₀ (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hT.ne'))
  set Φ : ℝ → Matrix ι ι ℂ := fun s =>
    (A s)ᴴ * W s * P 0 - cT • ((A s)ᴴ * X s * W s * P 0)
  set Ψ : ℝ → Matrix ι ι ℂ := fun s => -(cT • ((A s)ᴴ * (X' s * P s) * W s))
  have hΦ_deriv : ∀ s ∈ I, HasDerivWithinAt Φ (Ψ s) I s := by
    intro s hs
    have hcommP_P : comm (P' s) (P s) * P s = P' s * P s := by
      rw [comm_eq]
      simp only [sub_mul, Matrix.mul_assoc, (hP_spec s hs).mul_self]
      rw [← Matrix.mul_assoc (P s) (P' s) (P s), hPP'P s hs, sub_zero]
    have hdAW : HasDerivWithinAt (fun u => (A u)ᴴ * W u * P 0)
        ((A s)ᴴ * (P' s * P s) * W s) I s := by
      have hd1 := (((hA_conj_deriv s hs).hasDerivWithinAt (s := I)).mul
        ((hW_deriv s hs).hasDerivWithinAt (s := I))).mul_const (P 0)
      convert hd1 using 1
      calc
        (A s)ᴴ * (P' s * P s) * W s = (A s)ᴴ * comm (P' s) (P s) * (P s * W s) := by
            simp only [Matrix.mul_assoc, ← hcommP_P]
        _ = (A s)ᴴ * comm (P' s) (P s) * (W s * P 0) := by rw [← hW_intertwine s hs]
        _ = ((A s)ᴴ * ((Complex.I * (T : ℂ)) • H s) * W s +
              (A s)ᴴ * (((-Complex.I * (T : ℂ)) • H s + comm (P' s) (P s)) * W s)) * P 0 := by
            simp only [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, neg_mul, mul_neg,
              neg_smul, Matrix.mul_assoc]
            abel
    have hdAXW : HasDerivWithinAt (fun u => (A u)ᴴ * X u * W u * P 0)
        ((Complex.I * (T : ℂ)) • ((A s)ᴴ * (P' s * P s) * W s) +
          (A s)ᴴ * (X' s * P s) * W s) I s := by
      have hd1 := (((hA_conj_deriv s hs).hasDerivWithinAt.mul (hX_deriv s hs)).mul
        (hW_deriv s hs).hasDerivWithinAt).mul_const (P 0)
      convert hd1 using 1
      have hXP : X s * P s = X s := by
        simp only [X, neg_mul, Matrix.mul_assoc, (hP_spec s hs).mul_self]
      have hHX : (H s - (E s : ℂ) • 1) * X s = P' s * P s := by
        have h1 : X s = S s * (P' s * P s) := by
          simp only [X, hP'P_eq s hs, mul_neg, neg_mul, Matrix.mul_assoc]
        calc
          (H s - (E s : ℂ) • 1) * X s = ((H s - (E s : ℂ) • 1) * S s) * (P' s * P s) := by
              rw [h1, Matrix.mul_assoc]
          _ = (1 - P s) * (P' s * P s) := by rw [hHS_eq s hs]
          _ = P' s * P s := by
              rw [sub_mul, Matrix.one_mul, ← Matrix.mul_assoc, hPP'P s hs, sub_zero]
      have hXH : X s * (H s - (E s : ℂ) • 1) = 0 := by
        calc
          X s * (H s - (E s : ℂ) • 1) = X s * (P s * (H s - (E s : ℂ) • 1)) := by
              rw [← Matrix.mul_assoc, hXP]
          _ = 0 := by
              have h0 : P s * (H s - (E s : ℂ) • 1) = 0 := by
                rw [mul_sub, ← (hP_spec s hs).comm, hE s hs, Matrix.mul_smul, Matrix.mul_one,
                  sub_self]
              rw [h0, Matrix.mul_zero]
      have hcommHX : H s * X s - X s * H s = P' s * P s := by
        have h1 : (H s - (E s : ℂ) • 1) * X s - X s * (H s - (E s : ℂ) • 1) = P' s * P s := by
          rw [hHX, hXH, sub_zero]
        simpa [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul] using h1
      have hXcommP : X s * comm (P' s) (P s) * P s = 0 := by
        calc
          X s * comm (P' s) (P s) * P s = X s * (comm (P' s) (P s) * P s) := Matrix.mul_assoc _ _ _
          _ = (X s * P s) * (P' s * P s) := by rw [hcommP_P, hXP]
          _ = X s * (P s * P' s * P s) := by simp only [Matrix.mul_assoc]
          _ = 0 := by rw [hPP'P s hs, Matrix.mul_zero]
      have hHXP : H s * X s * P s = H s * X s := by rw [Matrix.mul_assoc, hXP]
      have hXHP : X s * H s * P s = X s * H s := by
        rw [Matrix.mul_assoc, (hP_spec s hs).comm, ← Matrix.mul_assoc, hXP]
      have hmain : (Complex.I * (T : ℂ)) • ((A s)ᴴ * (P' s * P s) * W s) +
            (A s)ᴴ * (X' s * P s) * W s =
          (A s)ᴴ * ((Complex.I * (T : ℂ)) • (H s * X s - X s * H s) +
            X' s + X s * comm (P' s) (P s)) * (W s * P 0) := by
        rw [hW_intertwine s hs, ← hcommHX]
        have hmid : ((Complex.I * (T : ℂ)) • (H s * X s - X s * H s) +
              X' s + X s * comm (P' s) (P s)) * P s =
            (Complex.I * (T : ℂ)) • (H s * X s - X s * H s) + X' s * P s := by
          rw [add_mul, add_mul, Matrix.smul_mul, sub_mul, hHXP, hXHP, hXcommP, add_zero]
        calc
          (Complex.I * (T : ℂ)) • ((A s)ᴴ * (H s * X s - X s * H s) * W s) +
              (A s)ᴴ * (X' s * P s) * W s
              = (A s)ᴴ * ((Complex.I * (T : ℂ)) • (H s * X s - X s * H s) + X' s * P s) * W s := by
                simp only [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul]
          _ = (A s)ᴴ * (((Complex.I * (T : ℂ)) • (H s * X s - X s * H s) +
                X' s + X s * comm (P' s) (P s)) * P s) * W s := by rw [hmid]
          _ = (A s)ᴴ * ((Complex.I * (T : ℂ)) • (H s * X s - X s * H s) +
                X' s + X s * comm (P' s) (P s)) * (P s * W s) := by
                simp only [Matrix.mul_assoc]
      rw [hmain]
      simp only [Pi.mul_apply, mul_add, add_mul, mul_sub, sub_mul, smul_sub, Matrix.mul_smul,
        Matrix.smul_mul, neg_mul, neg_smul, mul_neg, Matrix.mul_assoc]
      abel
    have hd := hdAW.sub (hdAXW.const_smul cT)
    convert hd using 1
    simp only [Ψ, smul_add, smul_smul, hcT_mul, one_smul]
    abel
  have hΨ_cont : ContinuousOn Ψ I := by
    have hA_cont : ContinuousOn (fun s => (A s)ᴴ) I :=
      conjTransposeCLM.continuous.comp_continuousOn
        (fun s hs => (hA_deriv s hs).continuousAt.continuousWithinAt)
    have hW_cont : ContinuousOn W I :=
      fun s hs => (hW_deriv s hs).continuousAt.continuousWithinAt
    exact (((hA_cont.mul (hX'_cont.mul hP_cont)).mul hW_cont).const_smul cT).neg
  have hΦ_cont : ContinuousOn Φ I := fun s hs => (hΦ_deriv s hs).continuousWithinAt
  have hftc : ∫ s in (0 : ℝ)..1, Ψ s = Φ 1 - Φ 0 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hΦ_cont
      (fun s hs => ?_) (hΨ_cont.intervalIntegrable_of_Icc zero_le_one)
    exact (hΦ_deriv s ⟨hs.1.le, hs.2.le⟩).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
  have hmain_id : ((A 1)ᴴ * W 1 - 1) * P 0 =
      cT • ((A 1)ᴴ * X 1 * W 1 * P 0 - X 0 * P 0) + ∫ s in (0 : ℝ)..1, Ψ s := by
    have hΦ0 : Φ 0 = P 0 - cT • (X 0 * P 0) := by simp [Φ, hA_zero, hW_zero]
    rw [hftc, hΦ0]
    simp only [Φ, sub_mul, Matrix.one_mul, smul_sub]
    abel
  have hcT_norm : ‖cT‖ = 1 / T := by
    simp only [cT, norm_inv, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hT, one_div]
  have hA1star : (A 1)ᴴ ∈ Matrix.unitaryGroup ι ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp (hA_unitary 1)
  have hbdy_norm : ‖cT • ((A 1)ᴴ * X 1 * W 1 * P 0 - X 0 * P 0)‖ ≤
      (‖H' 0‖ / gap 0 ^ 2 + ‖H' 1‖ / gap 1 ^ 2) / T := by
    have h0I : (0 : ℝ) ∈ I := ⟨le_refl 0, zero_le_one⟩
    have h1I : (1 : ℝ) ∈ I := ⟨zero_le_one, le_refl 1⟩
    have hP0_1 : ‖P 0‖ ≤ 1 := norm_isOrthoProj_le_one (hP_spec 0 h0I).toIsOrthoProj
    have hterm1 : ‖(A 1)ᴴ * X 1 * W 1 * P 0‖ ≤ ‖H' 1‖ / gap 1 ^ 2 := by
      calc
        ‖(A 1)ᴴ * X 1 * W 1 * P 0‖ ≤ ‖(A 1)ᴴ * X 1 * W 1‖ * ‖P 0‖ := Matrix.l2_opNorm_mul _ _
        _ ≤ ‖(A 1)ᴴ * X 1 * W 1‖ * 1 := mul_le_mul_of_nonneg_left hP0_1 (norm_nonneg _)
        _ = ‖(A 1)ᴴ * X 1 * W 1‖ := mul_one _
        _ = ‖(A 1)ᴴ * X 1‖ := norm_mul_unitary (hW_unitary 1) ((A 1)ᴴ * X 1)
        _ = ‖X 1‖ := norm_unitary_mul hA1star (X 1)
        _ ≤ ‖H' 1‖ / gap 1 ^ 2 := hX_norm 1 h1I
    have hterm0 : ‖X 0 * P 0‖ ≤ ‖H' 0‖ / gap 0 ^ 2 := by
      calc
        ‖X 0 * P 0‖ ≤ ‖X 0‖ * ‖P 0‖ := Matrix.l2_opNorm_mul _ _
        _ ≤ ‖X 0‖ * 1 := mul_le_mul_of_nonneg_left hP0_1 (norm_nonneg _)
        _ = ‖X 0‖ := mul_one _
        _ ≤ ‖H' 0‖ / gap 0 ^ 2 := hX_norm 0 h0I
    rw [norm_smul, hcT_norm]
    calc
      (1 / T) * ‖(A 1)ᴴ * X 1 * W 1 * P 0 - X 0 * P 0‖
          ≤ (1 / T) * (‖(A 1)ᴴ * X 1 * W 1 * P 0‖ + ‖X 0 * P 0‖) :=
            mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)
      _ ≤ (1 / T) * (‖H' 1‖ / gap 1 ^ 2 + ‖H' 0‖ / gap 0 ^ 2) :=
            mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm0) (by positivity)
      _ = (‖H' 0‖ / gap 0 ^ 2 + ‖H' 1‖ / gap 1 ^ 2) / T := by ring
  have hint_norm : ‖∫ s in (0 : ℝ)..1, Ψ s‖ ≤
      (∫ s in (0 : ℝ)..1, (‖H'' s‖ / gap s ^ 2 + 7 * ‖H' s‖ ^ 2 / gap s ^ 3)) / T := by
    set g_int : ℝ → ℝ := fun s =>
      (‖H'' s‖ / gap s ^ 2 + 7 * ‖H' s‖ ^ 2 / gap s ^ 3) / T
    have hg_cont : ContinuousOn g_int I := by
      have h1 : ContinuousOn (fun s => ‖H'' s‖ / gap s ^ 2) I :=
        hH''_cont.norm.div (hgap_cont.pow 2) fun s hs => pow_ne_zero 2 (hgap s hs).pos.ne'
      have h2 : ContinuousOn (fun s => 7 * ‖H' s‖ ^ 2 / gap s ^ 3) I :=
        (continuousOn_const.mul (hH'_cont.norm.pow 2)).div (hgap_cont.pow 3)
          fun s hs => pow_ne_zero 3 (hgap s hs).pos.ne'
      exact (h1.add h2).div_const T
    have hpt : ∀ s ∈ Set.Ioc (0 : ℝ) 1, ‖Ψ s‖ ≤ g_int s := by
      intro s hs
      have hsI : s ∈ I := ⟨hs.1.le, hs.2⟩
      have hAs_star : (A s)ᴴ ∈ Matrix.unitaryGroup ι ℂ := by
        rw [Matrix.mem_unitaryGroup_iff]
        simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp (hA_unitary s)
      simp only [Ψ, norm_neg, norm_smul, hcT_norm, g_int]
      rw [norm_mul_unitary (hW_unitary s) ((A s)ᴴ * (X' s * P s)),
        norm_unitary_mul hAs_star (X' s * P s), one_div, inv_mul_eq_div]
      exact div_le_div_of_nonneg_right (hX'P_norm s hsI) hT.le
    have hle := intervalIntegral.norm_integral_le_of_norm_le zero_le_one
      (Filter.Eventually.of_forall hpt)
      (hg_cont.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) zero_le_one)
    simpa [g_int, intervalIntegral.integral_div] using hle
  have hP1_eq : P 1 = W 1 * P 0 * (W 1)ᴴ := by
    have hWr : W 1 * (W 1)ᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp (hW_unitary 1)
    calc
      P 1 = P 1 * (W 1 * (W 1)ᴴ) := by rw [hWr, Matrix.mul_one]
      _ = (P 1 * W 1) * (W 1)ᴴ := (Matrix.mul_assoc _ _ _).symm
      _ = W 1 * P 0 * (W 1)ᴴ := by rw [hW_intertwine 1 ⟨zero_le_one, le_refl 1⟩]
  set U : Matrix ι ι ℂ := (A 1)ᴴ * W 1
  have hU_mem : U ∈ Matrix.unitaryGroup ι ℂ := Submonoid.mul_mem _ hA1star (hW_unitary 1)
  have hdiff_eq : P 1 - A 1 * P 0 * (A 1)ᴴ = A 1 * (U * P 0 * Uᴴ - P 0) * (A 1)ᴴ := by
    have hA1_right : A 1 * (A 1)ᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp (hA_unitary 1)
    rw [hP1_eq]
    simp only [U, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, mul_sub, sub_mul,
      Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (A 1) (A 1)ᴴ, hA1_right, Matrix.one_mul, Matrix.mul_one]
  have hstep_proj : ‖P 1 - A 1 * P 0 * (A 1)ᴴ‖ ≤ ‖(U - 1) * P 0‖ := by
    rw [hdiff_eq, norm_mul_unitary hA1star (A 1 * (U * P 0 * Uᴴ - P 0)),
      norm_unitary_mul (hA_unitary 1) (U * P 0 * Uᴴ - P 0)]
    exact norm_unitary_conj_proj_sub_le hU_mem (hP_spec 0 ⟨le_refl 0, zero_le_one⟩).toIsOrthoProj
  have htotal : ‖(U - 1) * P 0‖ ≤ adiabaticBound T H gap := by
    rw [adiabaticBound_eq]
    change ‖((A 1)ᴴ * W 1 - 1) * P 0‖ ≤ _
    rw [hmain_id]
    exact (norm_add_le _ _).trans (add_le_add hbdy_norm hint_norm)
  exact hstep_proj.trans htotal

/-- Conjugation of a pure state by any matrix `A`:
`A * |ψ⟩⟨ψ| * Aᴴ = |A ψ⟩⟨A ψ|`. -/
theorem pureState_conj_eq (A : Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ ι) :
    A * Cslib.Quantum.pureState ψ * Aᴴ = Cslib.Quantum.pureState (A.toEuclideanLin ψ) := by
  apply (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)).injective
  apply ContinuousLinearMap.coe_injective
  apply LinearMap.ext
  intro v
  change (A * Cslib.Quantum.pureState ψ * Aᴴ).toEuclideanLin v =
    (Cslib.Quantum.pureState (A.toEuclideanLin ψ)).toEuclideanLin v
  rw [toEuclideanLin_mul, toEuclideanLin_mul, pureState_toEuclideanLin_apply,
    pureState_toEuclideanLin_apply, map_smul]
  congr 1
  have ha := Matrix.toEuclideanLin_conjTranspose_eq_adjoint A
  have hb := LinearMap.adjoint_inner_right (A := A.toEuclideanLin) ψ v
  rw [← ha] at hb
  exact hb

/-- Equation after Lemma 4 (`main.tex:275`): for pure states `P_i = |ψ_i⟩⟨ψ_i|`,
`P_f = |ψ_f⟩⟨ψ_f|` and any unitary `A`,
`‖P_f - A P_i Aᴴ‖ = √(1 - |⟨ψ_f | A | ψ_i⟩|²)`. -/
theorem adiabaticError_eq_sqrt_one_sub_fidelity {A : Matrix ι ι ℂ}
    (hA : A ∈ Matrix.unitaryGroup ι ℂ) {ψ_i ψ_f : EuclideanSpace ℂ ι}
    (hψi : ‖ψ_i‖ = 1) (hψf : ‖ψ_f‖ = 1) :
    ‖Cslib.Quantum.pureState ψ_f - A * Cslib.Quantum.pureState ψ_i * Aᴴ‖ =
      Real.sqrt (1 - ‖inner ℂ ψ_f (A.toEuclideanLin ψ_i)‖ ^ 2) := by
  rw [pureState_conj_eq A ψ_i]
  have hAψi : ‖A.toEuclideanLin ψ_i‖ = 1 := by
    rw [norm_toEuclideanLin_unitary hA, hψi]
  exact rankOne_projector_norm_sub_eq hψf hAψi

end AdiabaticTheorem

end Papers.arxiv_2102_12655

end

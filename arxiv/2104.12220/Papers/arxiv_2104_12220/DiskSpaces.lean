module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alejandro Mas, Dragan Vukotić, "Invertible
   and isometric weighted composition operators", arXiv:2104.12220,
   https://arxiv.org/abs/2104.12220, DOI: https://doi.org/10.1007/s00009-022-02071-w. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.DiskSpace.Bloch
public import Papers.arxiv_2104_12220.Isometries

import TauCeti.Analysis.Complex.BranchLogRoot
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Derivative
import TauCeti.Analysis.Convex.SimplyConnected

/-!
# Verification of Axioms (A1)--(A6) on the Disk Bloch Space

This module verifies that the canonical Bloch space $\mathscr{B}(\mathbb{D})$
(`Complex.DiskBlochSpace`) on `Metric.ball (0 : ℂ) 1` satisfies `IsAnalyticFunctionSpace` and all
six axioms **(A1)**--**(A6)** of Mas and Vukotić (Section 2.2 and Section 3), specializes
Theorem 1 and Theorem 2 to `Complex.DiskBlochSpace`, and constructs rotational weighted composition
operators $W_{c, \omega z}$ ($|c| = |\omega| = 1$) witnessing joint non-vacuity on
$\mathscr{B}(\mathbb{D})$.

## Main declarations

- `Papers.arxiv_2104_12220.instIsAnalyticFunctionSpaceDiskBlochSpace`: canonical
  `IsAnalyticFunctionSpace` instance on `Complex.DiskBlochSpace`.
- `Papers.arxiv_2104_12220.diskBlochSpace_satisfiesAxiomA1`,
  `Papers.arxiv_2104_12220.diskBlochSpace_satisfiesAxiomA2`,
  `Papers.arxiv_2104_12220.diskBlochSpace_satisfiesAxiomA3`,
  `Papers.arxiv_2104_12220.diskBlochSpace_satisfiesAxiomA4`,
  `Papers.arxiv_2104_12220.diskBlochSpace_satisfiesAxiomA5`: verification of Axioms
  **(A1)**--**(A5)** for `Complex.DiskBlochSpace`.
- `Papers.arxiv_2104_12220.diskBlochSpaceSeminorm`,
  `Papers.arxiv_2104_12220.diskBlochSpace_hasTranslationInvariantSeminorm`: verification of
  Axiom **(A6)** for `Complex.DiskBlochSpace`.
- `Papers.arxiv_2104_12220.diskBlochSpace_invertible_wco_iff`,
  `Papers.arxiv_2104_12220.diskBlochSpace_surjective_isometric_wco_char`,
  `Papers.arxiv_2104_12220.exists_surjective_isometric_wco_diskBlochSpace`: specializations of
  Theorem 1 and Theorem 2 to `Complex.DiskBlochSpace` and non-vacuity witness.

## Source correspondence

In `main.tex`:
- Section 2.2 (lines 205--210, 239--251, 262, 280--295, 328):
  `instIsAnalyticFunctionSpaceDiskBlochSpace`, `diskBlochSpace_satisfiesAxiomA1` through
  `diskBlochSpace_satisfiesAxiomA5`.
- Section 3 (lines 410--444): `diskBlochSpaceSeminorm`,
  `diskBlochSpace_hasTranslationInvariantSeminorm`, `diskBlochSpace_surjective_isometric_wco_char`,
  `exists_surjective_isometric_wco_diskBlochSpace`.
-/

public section

namespace Papers.arxiv_2104_12220

open Complex Metric Set Topology

/-! ### Canonical `IsAnalyticFunctionSpace` structure on `Complex.DiskBlochSpace` -/

/-- `Complex.DiskBlochSpace` is a functional Banach space of analytic functions on the open unit
disk `Metric.ball (0 : ℂ) 1`. -/
instance instIsAnalyticFunctionSpaceDiskBlochSpace :
    IsAnalyticFunctionSpace (ball (0 : ℂ) 1) DiskBlochSpace where
  holomorphic f := f.differentiableOn
  ext_on _ _ h := DiskBlochSpace.ext_on_ball h
  add_apply_of_mem f g {z} _ := DiskBlochSpace.add_apply f g z
  smul_apply_of_mem c f {z} _ := DiskBlochSpace.smul_apply c f z

/-! ### Verification of Axioms (A1)--(A5) on `Complex.DiskBlochSpace` -/

/-- **Axiom (A1)** holds on `Complex.DiskBlochSpace`: every point evaluation functional
$\Lambda_z$ ($z \in \mathbb{D}$) is bounded. -/
theorem diskBlochSpace_satisfiesAxiomA1 :
    SatisfiesAxiomA1 (ball (0 : ℂ) 1) DiskBlochSpace := by
  rw [satisfiesAxiomA1_iff]
  exact fun _ hz ↦ (DiskBlochSpace.evalCLM hz).continuous

/-- **Axiom (A2)** holds on `Complex.DiskBlochSpace`: the constant function $\mathbf{1}$ belongs
to $\mathscr{B}(\mathbb{D})$. -/
theorem diskBlochSpace_satisfiesAxiomA2 :
    SatisfiesAxiomA2 (ball (0 : ℂ) 1) DiskBlochSpace := by
  rw [satisfiesAxiomA2_iff]
  exact ⟨DiskBlochSpace.monomial 0, fun z hz ↦ by
    simp [DiskBlochSpace.monomial_apply_of_mem 0 hz]⟩

/-- **Axiom (A3)** holds on `Complex.DiskBlochSpace`: multiplying $f \in \mathscr{B}(\mathbb{D})$
by $\chi(z) = z$ stays in $\mathscr{B}(\mathbb{D})$. -/
theorem diskBlochSpace_satisfiesAxiomA3 :
    SatisfiesAxiomA3 (ball (0 : ℂ) 1) DiskBlochSpace := by
  rw [satisfiesAxiomA3_iff]
  intro f
  have hdiff : DifferentiableOn ℂ (fun z : ℂ ↦ z * f z) (ball (0 : ℂ) 1) :=
    differentiableOn_id.mul f.differentiableOn
  have hbloch : SatisfiesBlochBound (fun z : ℂ ↦ z * f z) := by
    refine ⟨4 * ‖f‖, fun z hz ↦ ?_⟩
    have hzr : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have h1sub_pos : 0 < 1 - ‖z‖ := sub_pos.mpr hzr
    have h1subsq_pos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
    have hf_at : DifferentiableAt ℂ f z :=
      f.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)
    have hprod : HasDerivAt (fun w : ℂ ↦ w * f w) (1 * f z + z * deriv f z) z :=
      (hasDerivAt_id z).mul hf_at.hasDerivAt
    rw [hprod.deriv, one_mul]
    have hlog_pos : 0 < (1 + ‖z‖) / (1 - ‖z‖) :=
      div_pos (by linarith [norm_nonneg z]) h1sub_pos
    have hlog_le : Real.log ((1 + ‖z‖) / (1 - ‖z‖)) ≤ 2 * ‖z‖ / (1 - ‖z‖) := by
      have h1 := Real.log_le_sub_one_of_pos hlog_pos
      have h2 : (1 + ‖z‖) / (1 - ‖z‖) - 1 = 2 * ‖z‖ / (1 - ‖z‖) := by
        field_simp [h1sub_pos.ne']
        ring
      linarith
    have hweight_log :
        (1 - ‖z‖ ^ 2) * ((1 / 2 : ℝ) * Real.log ((1 + ‖z‖) / (1 - ‖z‖))) ≤ 2 := by
      have hmul := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hlog_le (by norm_num : (0 : ℝ) ≤ 1 / 2))
        h1subsq_pos.le
      have halg : (1 - ‖z‖ ^ 2) * ((1 / 2 : ℝ) * (2 * ‖z‖ / (1 - ‖z‖))) =
          ‖z‖ * (1 + ‖z‖) := by
        have hfac : 1 - ‖z‖ ^ 2 = (1 - ‖z‖) * (1 + ‖z‖) := by ring
        rw [hfac]
        field_simp [h1sub_pos.ne']
      rw [halg] at hmul
      nlinarith [norm_nonneg z]
    have hfz_bound : (1 - ‖z‖ ^ 2) * ‖f z‖ ≤ 3 * ‖f‖ := by
      have h1 := mul_le_mul_of_nonneg_left (f.norm_apply_le_log_mul_norm hz) h1subsq_pos.le
      have h2 : (1 - ‖z‖ ^ 2) *
          ((1 + (1 / 2 : ℝ) * Real.log ((1 + ‖z‖) / (1 - ‖z‖))) * ‖f‖) =
          ((1 - ‖z‖ ^ 2) +
            (1 - ‖z‖ ^ 2) * ((1 / 2 : ℝ) * Real.log ((1 + ‖z‖) / (1 - ‖z‖)))) * ‖f‖ := by
        ring
      rw [h2] at h1
      have h3 : (1 - ‖z‖ ^ 2) +
          (1 - ‖z‖ ^ 2) * ((1 / 2 : ℝ) * Real.log ((1 + ‖z‖) / (1 - ‖z‖))) ≤ 3 := by
        nlinarith [sq_nonneg ‖z‖]
      exact h1.trans (mul_le_mul_of_nonneg_right h3 (norm_nonneg f))
    have hdfz_bound : ‖z‖ * ((1 - ‖z‖ ^ 2) * ‖deriv f z‖) ≤ 1 * ‖f‖ :=
      mul_le_mul hzr.le (f.one_sub_sq_mul_norm_deriv_le hz)
        (mul_nonneg h1subsq_pos.le (norm_nonneg _)) zero_le_one
    calc
      (1 - ‖z‖ ^ 2) * ‖f z + z * deriv f z‖ ≤
          (1 - ‖z‖ ^ 2) * (‖f z‖ + ‖z * deriv f z‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) h1subsq_pos.le
      _ = (1 - ‖z‖ ^ 2) * ‖f z‖ + ‖z‖ * ((1 - ‖z‖ ^ 2) * ‖deriv f z‖) := by
        rw [norm_mul]; ring
      _ ≤ 3 * ‖f‖ + 1 * ‖f‖ := add_le_add hfz_bound hdfz_bound
      _ = 4 * ‖f‖ := by ring
  exact ⟨DiskBlochSpace.mkOfDifferentiableOn (fun z ↦ z * f z) hdiff hbloch,
    fun z hz ↦ DiskBlochSpace.mkOfDifferentiableOn_of_mem _ hdiff hbloch hz⟩

/-- **Axiom (A4)** holds on `Complex.DiskBlochSpace`: taking $\alpha = 3/2$ and a holomorphic
logarithm $h$ of a non-vanishing $u \in H^\infty(\mathbb{D})$, if $fu \in \mathscr{B}(\mathbb{D})$
then $f u^{3/2} \in \mathscr{B}(\mathbb{D})$. -/
theorem diskBlochSpace_satisfiesAxiomA4 :
    SatisfiesAxiomA4 (ball (0 : ℂ) 1) DiskBlochSpace := by
  rw [satisfiesAxiomA4_iff]
  intro u hu hu_ne f hpow
  have hsc : IsSimplyConnected (ball (0 : ℂ) 1) :=
    (convex_ball (0 : ℂ) 1).isSimplyConnected ⟨0, mem_ball_self zero_lt_one⟩
  have himg0 : (0 : ℂ) ∉ u '' ball (0 : ℂ) 1 := by
    rintro ⟨z, hz, huz⟩
    exact hu_ne z hz huz
  obtain ⟨h, hh_diff, hh_exp⟩ :=
    TauCeti.exists_differentiableOn_eqOn_exp_comp hsc isOpen_ball hu.differentiableOn himg0
  let f₁ : DiskBlochSpace := (hpow 1 le_rfl).choose
  have hf₁_eq : ∀ z ∈ ball (0 : ℂ) 1, f₁ z = f z * u z := by
    intro z hz
    have hspec := (hpow 1 le_rfl).choose_spec z hz
    rwa [pow_one] at hspec
  obtain ⟨M, hM0, hMb⟩ := hu.exists_norm_le
  let gfun : ℂ → ℂ := fun z ↦ f z * Complex.exp (((3 / 2 : ℝ) : ℂ) * h z)
  have hg_diff : DifferentiableOn ℂ gfun (ball (0 : ℂ) 1) :=
    f.differentiableOn.mul ((hh_diff.const_mul _).cexp)
  have hg_bloch : SatisfiesBlochBound gfun := by
    refine ⟨((1 / 2 : ℝ) * M * ‖f‖ + (3 / 2 : ℝ) * ‖f₁‖) * Real.sqrt M, fun z hz ↦ ?_⟩
    have hhz : Complex.exp (h z) = u z := hh_exp hz
    have h1subsq_pos : 0 < 1 - ‖z‖ ^ 2 := by
      nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]
    have hf_at : DifferentiableAt ℂ f z :=
      f.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)
    have hf₁_at : DifferentiableAt ℂ f₁ z :=
      f₁.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)
    have hu_at : DifferentiableAt ℂ u z :=
      hu.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)
    have hh_at : DifferentiableAt ℂ h z :=
      hh_diff.differentiableAt (isOpen_ball.mem_nhds hz)
    have hexp_h_eq : (Complex.exp ∘ h) =ᶠ[𝓝 z] u :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨ball (0 : ℂ) 1, isOpen_ball.mem_nhds hz, hh_exp⟩
    have hlog_deriv : u z * deriv h z = deriv u z := by
      have h1 : HasDerivAt (Complex.exp ∘ h) (Complex.exp (h z) * deriv h z) z :=
        (Complex.hasDerivAt_exp (h z)).comp z hh_at.hasDerivAt
      have h2 := (h1.congr_of_eventuallyEq hexp_h_eq.symm).unique hu_at.hasDerivAt
      rw [hhz] at h2
      exact h2
    have hf₁_deriv : deriv f₁ z = deriv f z * u z + f z * deriv u z := by
      have hev : (f₁ : ℂ → ℂ) =ᶠ[𝓝 z] (fun w ↦ f w * u w) :=
        Filter.eventuallyEq_iff_exists_mem.mpr ⟨ball (0 : ℂ) 1, isOpen_ball.mem_nhds hz, hf₁_eq⟩
      have hprod : HasDerivAt (fun w ↦ f w * u w) (deriv f z * u z + f z * deriv u z) z :=
        hf_at.hasDerivAt.mul hu_at.hasDerivAt
      exact (hprod.congr_of_eventuallyEq hev).deriv
    have hg_at : HasDerivAt gfun
        (deriv f z * Complex.exp (((3 / 2 : ℝ) : ℂ) * h z) +
          f z * (Complex.exp (((3 / 2 : ℝ) : ℂ) * h z) *
            (((3 / 2 : ℝ) : ℂ) * deriv h z))) z :=
      hf_at.hasDerivAt.mul
        ((Complex.hasDerivAt_exp (((3 / 2 : ℝ) : ℂ) * h z)).comp z
          (hh_at.hasDerivAt.const_mul _))
    let ehalf : ℂ := Complex.exp (((1 / 2 : ℝ) : ℂ) * h z)
    have hexp_split : Complex.exp (((3 / 2 : ℝ) : ℂ) * h z) = u z * ehalf := by
      have harg : (((3 / 2 : ℝ) : ℂ) * h z) = h z + ((1 / 2 : ℝ) : ℂ) * h z := by
        push_cast; ring
      rw [harg, Complex.exp_add, hhz]
    have hderiv_id : deriv gfun z =
        (-(1 / 2 : ℂ) * deriv f z * u z + (3 / 2 : ℂ) * deriv f₁ z) * ehalf := by
      rw [hg_at.deriv, hexp_split, hf₁_deriv, ← hlog_deriv]
      push_cast
      ring
    have hehalf_sq : ‖ehalf‖ ^ 2 = ‖u z‖ := by
      calc
        ‖ehalf‖ ^ 2 = ‖ehalf * ehalf‖ := by rw [norm_mul, sq]
        _ = ‖Complex.exp (((1 / 2 : ℝ) : ℂ) * h z + ((1 / 2 : ℝ) : ℂ) * h z)‖ := by
          rw [Complex.exp_add]
        _ = ‖Complex.exp (h z)‖ := by
          congr 2; push_cast; ring
        _ = ‖u z‖ := by rw [hhz]
    have hehalf_le : ‖ehalf‖ ≤ Real.sqrt M := by
      have hsq : ‖ehalf‖ ^ 2 ≤ M := by rw [hehalf_sq]; exact hMb z hz
      exact Real.le_sqrt_of_sq_le hsq
    have hterm1 : (1 - ‖z‖ ^ 2) * ‖-(1 / 2 : ℂ) * deriv f z * u z‖ ≤
        (1 / 2 : ℝ) * M * ‖f‖ := by
      rw [norm_mul, norm_mul, norm_neg, norm_div, norm_one, Complex.norm_ofNat]
      calc
        (1 - ‖z‖ ^ 2) * (1 / 2 * ‖deriv f z‖ * ‖u z‖) =
            (1 / 2 : ℝ) * ‖u z‖ * ((1 - ‖z‖ ^ 2) * ‖deriv f z‖) := by ring
        _ ≤ (1 / 2 : ℝ) * M * ‖f‖ := by
          exact mul_le_mul
            (mul_le_mul_of_nonneg_left (hMb z hz) (by norm_num))
            (f.one_sub_sq_mul_norm_deriv_le hz)
            (mul_nonneg h1subsq_pos.le (norm_nonneg _))
            (mul_nonneg (by norm_num) hM0)
    have hterm2 : (1 - ‖z‖ ^ 2) * ‖(3 / 2 : ℂ) * deriv f₁ z‖ ≤ (3 / 2 : ℝ) * ‖f₁‖ := by
      have h32 : ‖(3 / 2 : ℂ)‖ = (3 / 2 : ℝ) := by norm_num
      rw [norm_mul, h32]
      calc
        (1 - ‖z‖ ^ 2) * ((3 / 2 : ℝ) * ‖deriv f₁ z‖) =
            (3 / 2 : ℝ) * ((1 - ‖z‖ ^ 2) * ‖deriv f₁ z‖) := by ring
        _ ≤ (3 / 2 : ℝ) * ‖f₁‖ :=
          mul_le_mul_of_nonneg_left (f₁.one_sub_sq_mul_norm_deriv_le hz) (by norm_num)
    rw [hderiv_id, norm_mul]
    have hstep1 :
        (1 - ‖z‖ ^ 2) * (‖-(1 / 2 : ℂ) * deriv f z * u z + (3 / 2 : ℂ) * deriv f₁ z‖ * ‖ehalf‖) ≤
          ((1 - ‖z‖ ^ 2) * ‖-(1 / 2 : ℂ) * deriv f z * u z‖ +
            (1 - ‖z‖ ^ 2) * ‖(3 / 2 : ℂ) * deriv f₁ z‖) * ‖ehalf‖ := by
      calc
        (1 - ‖z‖ ^ 2) * (‖-(1 / 2 : ℂ) * deriv f z * u z + (3 / 2 : ℂ) * deriv f₁ z‖ * ‖ehalf‖) =
            ((1 - ‖z‖ ^ 2) * ‖-(1 / 2 : ℂ) * deriv f z * u z + (3 / 2 : ℂ) * deriv f₁ z‖) *
              ‖ehalf‖ := by ring
        _ ≤ ((1 - ‖z‖ ^ 2) * (‖-(1 / 2 : ℂ) * deriv f z * u z‖ +
              ‖(3 / 2 : ℂ) * deriv f₁ z‖)) * ‖ehalf‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (norm_add_le _ _) h1subsq_pos.le) (norm_nonneg _)
        _ = ((1 - ‖z‖ ^ 2) * ‖-(1 / 2 : ℂ) * deriv f z * u z‖ +
              (1 - ‖z‖ ^ 2) * ‖(3 / 2 : ℂ) * deriv f₁ z‖) * ‖ehalf‖ := by ring
    exact hstep1.trans
      (mul_le_mul (add_le_add hterm1 hterm2) hehalf_le (norm_nonneg _)
        (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hM0) (norm_nonneg _))
          (mul_nonneg (by norm_num) (norm_nonneg _))))
  refine ⟨3 / 2, h, DiskBlochSpace.mkOfDifferentiableOn gfun hg_diff hg_bloch,
    by norm_num, ?_, hh_diff, fun z hz ↦ hh_exp hz,
    fun z hz ↦ DiskBlochSpace.mkOfDifferentiableOn_of_mem _ hg_diff hg_bloch hz⟩
  intro n hn
  have h2 : (3 : ℝ) = 2 * (n : ℝ) := by linarith
  have hnat : 3 = 2 * n := by exact_mod_cast h2
  omega

private noncomputable def blochCompElement (φ : ℂ → ℂ)
    (hφ_diff : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (f : DiskBlochSpace) : DiskBlochSpace :=
  DiskBlochSpace.mkOfDifferentiableOn (f ∘ φ)
    (f.differentiableOn.comp hφ_diff hφ_maps)
    (by
      refine ⟨‖f‖, fun z hz ↦ ?_⟩
      have hφz : φ z ∈ ball (0 : ℂ) 1 := hφ_maps hz
      have h1subsq_pos : 0 < 1 - ‖z‖ ^ 2 := by
        nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]
      have h1subφ_pos : 0 < 1 - ‖φ z‖ ^ 2 := by
        nlinarith [mem_ball_zero_iff.mp hφz, norm_nonneg (φ z)]
      have hsp := TauCeti.norm_deriv_div_one_sub_norm_sq_le hφ_diff hφ_maps hz
      have hsp' : (1 - ‖z‖ ^ 2) * ‖deriv φ z‖ ≤ 1 - ‖φ z‖ ^ 2 := by
        rw [div_le_div_iff₀ h1subφ_pos h1subsq_pos] at hsp
        linarith
      have hchain : HasDerivAt (f ∘ φ) (deriv f (φ z) * deriv φ z) z :=
        (f.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hφz)).hasDerivAt.comp z
          (hφ_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
      rw [hchain.deriv, norm_mul]
      calc
        (1 - ‖z‖ ^ 2) * (‖deriv f (φ z)‖ * ‖deriv φ z‖) =
            ((1 - ‖z‖ ^ 2) * ‖deriv φ z‖) * ‖deriv f (φ z)‖ := by ring
        _ ≤ (1 - ‖φ z‖ ^ 2) * ‖deriv f (φ z)‖ :=
          mul_le_mul_of_nonneg_right hsp' (norm_nonneg _)
        _ ≤ ‖f‖ := f.one_sub_sq_mul_norm_deriv_le hφz)

@[simp]
private lemma blochCompElement_apply_of_mem {φ : ℂ → ℂ}
    {hφ_diff : DifferentiableOn ℂ φ (ball (0 : ℂ) 1)}
    {hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)}
    (f : DiskBlochSpace) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    blochCompElement φ hφ_diff hφ_maps f z = f (φ z) :=
  DiskBlochSpace.mkOfDifferentiableOn_of_mem _ _ _ hz

/-- **Axiom (A5)** holds on `Complex.DiskBlochSpace`: every automorphism of $\mathbb{D}$ induces a
bounded composition operator on $\mathscr{B}(\mathbb{D})$. -/
theorem diskBlochSpace_satisfiesAxiomA5 :
    SatisfiesAxiomA5 (ball (0 : ℂ) 1) DiskBlochSpace := by
  rw [satisfiesAxiomA5_iff]
  intro φ hφ
  obtain ⟨hφ_diff, hφ_bij, _⟩ := isDomainAutomorphism_iff.mp hφ
  let Slin : DiskBlochSpace →ₗ[ℂ] DiskBlochSpace :=
    { toFun := blochCompElement φ hφ_diff hφ_bij.mapsTo
      map_add' := fun f g ↦ DiskBlochSpace.ext_on_ball fun z hz ↦ by
        simp [blochCompElement_apply_of_mem _ hz, DiskBlochSpace.add_apply]
      map_smul' := fun c f ↦ DiskBlochSpace.ext_on_ball fun z hz ↦ by
        simp [blochCompElement_apply_of_mem _ hz, DiskBlochSpace.smul_apply] }
  have hcont : ∀ z ∈ ball (0 : ℂ) 1, Continuous fun f : DiskBlochSpace ↦ Slin f z := by
    intro z hz
    have heq : (fun f : DiskBlochSpace ↦ Slin f z) = (fun f : DiskBlochSpace ↦ f (φ z)) := by
      ext f
      dsimp only [Slin]
      exact blochCompElement_apply_of_mem (hφ_diff := hφ_diff) (hφ_maps := hφ_bij.mapsTo) f hz
    rw [heq]
    exact (satisfiesAxiomA1_iff.mp diskBlochSpace_satisfiesAxiomA1) (φ z) (hφ_bij.mapsTo hz)
  refine ⟨continuousLinearMap_of_axiomA1 diskBlochSpace_satisfiesAxiomA1 Slin hcont,
    fun f z hz ↦ ?_⟩
  rw [continuousLinearMap_of_axiomA1_apply]
  dsimp only [Slin]
  exact blochCompElement_apply_of_mem (hφ_diff := hφ_diff) (hφ_maps := hφ_bij.mapsTo) f hz

/-! ### Verification of Axiom (A6) and joint specialization of Theorems 1 and 2 -/

/-- The Bloch seminorm $\beta(f) = \sup_{z \in \mathbb{D}} (1 - |z|^2)|f'(z)|$ bundled as a
`Seminorm ℂ Complex.DiskBlochSpace`. -/
noncomputable def diskBlochSpaceSeminorm : Seminorm ℂ DiskBlochSpace :=
  Seminorm.ofSMulLE DiskBlochSpace.seminorm
    (by
      rw [DiskBlochSpace.seminorm_def]
      have h0 : ∀ z : ball (0 : ℂ) 1,
          (1 - ‖(z : ℂ)‖ ^ 2) * ‖deriv (0 : DiskBlochSpace) z‖ = 0 := by
        intro z
        have hev : ((0 : DiskBlochSpace) : ℂ → ℂ) =ᶠ[𝓝 (z : ℂ)] 0 :=
          Filter.eventuallyEq_iff_exists_mem.mpr
            ⟨ball (0 : ℂ) 1, isOpen_ball.mem_nhds z.2, fun w _ ↦ DiskBlochSpace.zero_apply w⟩
        rw [hev.deriv_eq]
        simp
      simp [h0])
    (fun f g ↦ by
      rw [DiskBlochSpace.seminorm_le_iff]
      intro z hz
      have h1subsq_pos : 0 < 1 - ‖z‖ ^ 2 := by
        nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]
      have hf_at : DifferentiableAt ℂ f z :=
        f.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)
      have hg_at : DifferentiableAt ℂ g z :=
        g.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)
      have hev : ((f + g : DiskBlochSpace) : ℂ → ℂ) =ᶠ[𝓝 z] (fun w ↦ f w + g w) :=
        Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨ball (0 : ℂ) 1, isOpen_ball.mem_nhds hz, fun w _ ↦ DiskBlochSpace.add_apply f g w⟩
      have hadd_at : HasDerivAt (fun w ↦ f w + g w) (deriv f z + deriv g z) z := by
        convert hf_at.hasDerivAt.add hg_at.hasDerivAt using 1
      rw [hev.deriv_eq, hadd_at.deriv]
      calc
        (1 - ‖z‖ ^ 2) * ‖deriv f z + deriv g z‖ ≤
            (1 - ‖z‖ ^ 2) * (‖deriv f z‖ + ‖deriv g z‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) h1subsq_pos.le
        _ = (1 - ‖z‖ ^ 2) * ‖deriv f z‖ + (1 - ‖z‖ ^ 2) * ‖deriv g z‖ := by ring
        _ ≤ f.seminorm + g.seminorm :=
          add_le_add (f.one_sub_sq_mul_norm_deriv_le_seminorm hz)
            (g.one_sub_sq_mul_norm_deriv_le_seminorm hz))
    (fun c f ↦ by rw [DiskBlochSpace.seminorm_smul])

/-- **Axiom (A6)** holds on `Complex.DiskBlochSpace`: $\|f\| = |f(0)| + \beta(f)$ where
$\beta$ is translation-invariant. -/
theorem diskBlochSpace_hasTranslationInvariantSeminorm :
    HasTranslationInvariantSeminorm DiskBlochSpace diskBlochSpace_satisfiesAxiomA2
      diskBlochSpaceSeminorm := by
  rw [hasTranslationInvariantSeminorm_iff]
  refine ⟨fun f ↦ DiskBlochSpace.norm_eq_norm_zero_add_seminorm f, fun f c ↦ ?_⟩
  change (f + c • unitElement diskBlochSpace_satisfiesAxiomA2).seminorm = f.seminorm
  rw [DiskBlochSpace.seminorm_def, DiskBlochSpace.seminorm_def]
  congr 1
  ext z
  have hev :
      ((f + c • unitElement diskBlochSpace_satisfiesAxiomA2 : DiskBlochSpace) : ℂ → ℂ) =ᶠ[
        𝓝 (z : ℂ)] (fun w ↦ f w + c) :=
    Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨ball (0 : ℂ) 1, isOpen_ball.mem_nhds z.2, fun w hw ↦ by
        rw [DiskBlochSpace.add_apply, DiskBlochSpace.smul_apply,
          unitElement_apply_of_mem diskBlochSpace_satisfiesAxiomA2 hw, mul_one]⟩
  rw [hev.deriv_eq, deriv_add_const]

/-- Specialization of **Theorem 1(b)** to the disk Bloch space `Complex.DiskBlochSpace`. -/
theorem diskBlochSpace_invertible_wco_iff
    {F φ : ℂ → ℂ} {T : DiskBlochSpace →L[ℂ] DiskBlochSpace}
    (hT : IsWeightedCompositionOp (ball (0 : ℂ) 1) DiskBlochSpace F φ T) :
    IsUnit T ↔
      IsDomainAutomorphism (ball (0 : ℂ) 1) φ ∧
        (∀ z ∈ ball (0 : ℂ) 1, F z ≠ 0) ∧
        IsPointwiseMultiplier (ball (0 : ℂ) 1) DiskBlochSpace (fun z ↦ (F z)⁻¹) :=
  invertible_wco_iff isBoundedPlanarDomain_ball
    diskBlochSpace_satisfiesAxiomA1 diskBlochSpace_satisfiesAxiomA2
    diskBlochSpace_satisfiesAxiomA3 diskBlochSpace_satisfiesAxiomA4
    diskBlochSpace_satisfiesAxiomA5 hT

/-- Specialization of **Theorem 2** to the disk Bloch space `Complex.DiskBlochSpace`: every
surjective isometric weighted composition operator on $\mathscr{B}(\mathbb{D})$ has a unimodular
constant weight and a rotation symbol. -/
theorem diskBlochSpace_surjective_isometric_wco_char
    {F φ : ℂ → ℂ} {T : DiskBlochSpace →L[ℂ] DiskBlochSpace}
    (hT : IsWeightedCompositionOp (ball (0 : ℂ) 1) DiskBlochSpace F φ T)
    (hSurj : Function.Surjective T) (hIso : ∀ f : DiskBlochSpace, ‖T f‖ = ‖f‖) :
    (∃ c : ℂ, ‖c‖ = 1 ∧ ∀ z ∈ ball (0 : ℂ) 1, F z = c) ∧ IsDiskRotation φ :=
  surjective_isometric_wco_char diskBlochSpace_satisfiesAxiomA3
    diskBlochSpace_satisfiesAxiomA4 diskBlochSpace_hasTranslationInvariantSeminorm
    hT hSurj hIso

/-- Non-vacuity witness on `Complex.DiskBlochSpace`: for any unimodular constants
$c, \omega \in \mathbb{C}$ ($\|c\| = 1, \|\omega\| = 1$), the rotational weighted composition
operator $W_{c, \omega z}$ is a surjective linear isometry on $\mathscr{B}(\mathbb{D})$. -/
theorem exists_surjective_isometric_wco_diskBlochSpace {c ω : ℂ} (hc : ‖c‖ = 1) (hω : ‖ω‖ = 1) :
    ∃ T : DiskBlochSpace →L[ℂ] DiskBlochSpace,
      IsWeightedCompositionOp (ball (0 : ℂ) 1) DiskBlochSpace (fun _ ↦ c) (fun z ↦ ω * z) T ∧
      Function.Surjective T ∧ ∀ f : DiskBlochSpace, ‖T f‖ = ‖f‖ := by
  have hmaps : MapsTo (fun z : ℂ ↦ ω * z) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
    intro z hz
    rw [mem_ball_zero_iff, norm_mul, hω, one_mul]
    exact mem_ball_zero_iff.mp hz
  have hdiff : DifferentiableOn ℂ (fun z : ℂ ↦ ω * z) (ball (0 : ℂ) 1) :=
    differentiableOn_id.const_mul ω
  have hrot_maps : ∀ {u : ℂ}, ‖u‖ = 1 →
      MapsTo (fun z : ℂ ↦ u * z) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
    intro u hu z hz
    rw [mem_ball_zero_iff, norm_mul, hu, one_mul]
    exact mem_ball_zero_iff.mp hz
  let Slin : DiskBlochSpace →ₗ[ℂ] DiskBlochSpace :=
    { toFun := fun f ↦ c • blochCompElement (fun z ↦ ω * z) hdiff hmaps f
      map_add' := fun f g ↦ DiskBlochSpace.ext_on_ball fun z hz ↦ by
        simp [blochCompElement_apply_of_mem _ hz, DiskBlochSpace.add_apply,
          DiskBlochSpace.smul_apply, mul_add]
      map_smul' := fun a f ↦ DiskBlochSpace.ext_on_ball fun z hz ↦ by
        simp [blochCompElement_apply_of_mem _ hz]
        ring }
  have hcont : ∀ z ∈ ball (0 : ℂ) 1, Continuous fun f : DiskBlochSpace ↦ Slin f z := by
    intro z hz
    have heq : (fun f : DiskBlochSpace ↦ Slin f z) = (fun f : DiskBlochSpace ↦ c * f (ω * z)) := by
      ext f
      simp [Slin, DiskBlochSpace.smul_apply, blochCompElement_apply_of_mem f hz]
    rw [heq]
    exact continuous_const.mul
      ((satisfiesAxiomA1_iff.mp diskBlochSpace_satisfiesAxiomA1) (ω * z) (hmaps hz))
  let T : DiskBlochSpace →L[ℂ] DiskBlochSpace :=
    continuousLinearMap_of_axiomA1 diskBlochSpace_satisfiesAxiomA1 Slin hcont
  have hTwco : IsWeightedCompositionOp (ball (0 : ℂ) 1) DiskBlochSpace
      (fun _ ↦ c) (fun z ↦ ω * z) T := by
    rw [isWeightedCompositionOp_iff]
    refine ⟨differentiableOn_const c, hdiff, hmaps, fun f z hz ↦ ?_⟩
    dsimp only [T]
    rw [continuousLinearMap_of_axiomA1_apply]
    simp [Slin, DiskBlochSpace.smul_apply, blochCompElement_apply_of_mem f hz]
  have hc_ne : c ≠ 0 := norm_ne_zero_iff.mp (by rw [hc]; exact one_ne_zero)
  have hω_ne : ω ≠ 0 := norm_ne_zero_iff.mp (by rw [hω]; exact one_ne_zero)
  have hωinv : ‖ω⁻¹‖ = 1 := by rw [norm_inv, hω, inv_one]
  refine ⟨T, hTwco, ?_, ?_⟩
  · intro g
    let pre : DiskBlochSpace :=
      c⁻¹ • blochCompElement (fun z ↦ ω⁻¹ * z)
        (differentiableOn_id.const_mul ω⁻¹) (hrot_maps hωinv) g
    refine ⟨pre, DiskBlochSpace.ext_on_ball fun z hz ↦ ?_⟩
    rw [(isWeightedCompositionOp_iff.mp hTwco).2.2.2 pre hz]
    simp only [pre, DiskBlochSpace.smul_apply, blochCompElement_apply_of_mem g (hmaps hz)]
    calc
      c * (c⁻¹ * g (ω⁻¹ * (ω * z))) = (c * c⁻¹) * g ((ω⁻¹ * ω) * z) := by
        rw [← mul_assoc c c⁻¹, ← mul_assoc ω⁻¹ ω]
      _ = g z := by rw [mul_inv_cancel₀ hc_ne, inv_mul_cancel₀ hω_ne, one_mul, one_mul]
  · intro f
    have h0 : (T f) 0 = c * f 0 := by
      rw [(isWeightedCompositionOp_iff.mp hTwco).2.2.2 f (mem_ball_self zero_lt_one), mul_zero]
    have hsem : (T f).seminorm = f.seminorm := by
      rw [DiskBlochSpace.seminorm_def, DiskBlochSpace.seminorm_def]
      refine le_antisymm (ciSup_le fun z ↦ ?_) (ciSup_le fun z ↦ ?_)
      · have hz := z.2
        have hωz := hmaps hz
        have hev : ((T f : DiskBlochSpace) : ℂ → ℂ) =ᶠ[𝓝 (z : ℂ)] (fun w ↦ c * f (ω * w)) :=
          Filter.eventuallyEq_iff_exists_mem.mpr
            ⟨ball (0 : ℂ) 1, isOpen_ball.mem_nhds hz,
              fun w hw ↦ (isWeightedCompositionOp_iff.mp hTwco).2.2.2 f hw⟩
        have hchain :
            HasDerivAt (fun w ↦ c * f (ω * w)) (c * (deriv f (ω * (z : ℂ)) * ω)) (z : ℂ) := by
          have hd1 : HasDerivAt f (deriv f (ω * (z : ℂ))) (ω * (z : ℂ)) :=
            (f.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hωz)).hasDerivAt
          have hd2 : HasDerivAt (fun w : ℂ ↦ ω * w) (ω * 1) (z : ℂ) :=
            (hasDerivAt_id (z : ℂ)).const_mul ω
          simpa [Function.comp_def, mul_one] using (hd1.comp (z : ℂ) hd2).const_mul c
        rw [hev.deriv_eq, hchain.deriv, norm_mul, norm_mul, hc, hω, one_mul, mul_one]
        have hnorm_ωz : ‖ω * (z : ℂ)‖ = ‖(z : ℂ)‖ := by rw [norm_mul, hω, one_mul]
        rw [← hnorm_ωz]
        exact f.one_sub_sq_mul_norm_deriv_le_seminorm hωz
      · have hz := z.2
        let w : ℂ := ω⁻¹ * (z : ℂ)
        have hw : w ∈ ball (0 : ℂ) 1 := hrot_maps hωinv hz
        have hωw : ω * w = (z : ℂ) := by
          simp only [w, ← mul_assoc, mul_inv_cancel₀ hω_ne, one_mul]
        have hev : ((T f : DiskBlochSpace) : ℂ → ℂ) =ᶠ[𝓝 w] (fun u ↦ c * f (ω * u)) :=
          Filter.eventuallyEq_iff_exists_mem.mpr
            ⟨ball (0 : ℂ) 1, isOpen_ball.mem_nhds hw,
              fun u hu ↦ (isWeightedCompositionOp_iff.mp hTwco).2.2.2 f hu⟩
        have hchain : HasDerivAt (fun u ↦ c * f (ω * u)) (c * (deriv f (ω * w) * ω)) w := by
          have hd1 : HasDerivAt f (deriv f (ω * w)) (ω * w) :=
            (f.differentiableOn.differentiableAt (isOpen_ball.mem_nhds (hmaps hw))).hasDerivAt
          have hd2 : HasDerivAt (fun u : ℂ ↦ ω * u) (ω * 1) w :=
            (hasDerivAt_id w).const_mul ω
          simpa [Function.comp_def, mul_one] using (hd1.comp w hd2).const_mul c
        have hbound := (T f).one_sub_sq_mul_norm_deriv_le_seminorm hw
        simp only [hev.deriv_eq, hchain.deriv, norm_mul, hc, hω, hωw, one_mul, mul_one] at hbound
        have hnw : ‖w‖ = ‖(z : ℂ)‖ := by simp [w, hωinv]
        rwa [hnw] at hbound
    rw [DiskBlochSpace.norm_eq_norm_zero_add_seminorm,
      DiskBlochSpace.norm_eq_norm_zero_add_seminorm,
      h0, norm_mul, hc, one_mul, hsem]

end Papers.arxiv_2104_12220

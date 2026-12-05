module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yating Niu, "Liouville type theorem of
   integral equation with anisotropic struture", arXiv:2107.03902,
   https://arxiv.org/abs/2107.03902. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_03902.Defs
public import Papers.arxiv_2107_03902.MovingPlanes
public import Papers.arxiv_2107_03902.KernelPDE
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Calculus.FDeriv.Norm
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Box Divergence Theorem and Cutoff Green's Identity

This module establishes the smooth radial and singularity-excision cutoff machinery together with
the weighted cutoff Green's identity (`green_identity_cutoff`) for the anisotropic operator
$\mathcal{L}_\beta u = -\mathrm{div}(y_d^\beta \nabla u)$ on $\mathbb{R}^d_+$, supporting
the PDE-to-integral equivalence in `Papers.«arxiv-2107.03902».PDEEquivalence`.
-/

public section

namespace Papers.arxiv_2107_03902

open Filter MeasureTheory Metric Set Topology
open scoped Laplacian InnerProductSpace

variable {d : ℕ}

/-! ### Section 1: Box Divergence Theorem, Cutoffs, and Elementary Bounds -/

private def boxLo [NeZero d] (R : ℝ) : Fin d → ℝ := fun i ↦ if i = lastIdx d then 0 else -R
private def boxHi (d : ℕ) (R : ℝ) : Fin d → ℝ := fun _ ↦ R
private def upperBox [NeZero d] (R : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {y | ∀ i, boxLo R i ≤ y i ∧ y i ≤ boxHi d R i}
private def openUpperBox [NeZero d] (R : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {y | ∀ i, boxLo R i < y i ∧ y i < boxHi d R i}

private theorem upperBox_subset_closedUpperHalfSpace [NeZero d] {R : ℝ} :
    upperBox (d := d) R ⊆ closedUpperHalfSpace d := fun _ hy ↦
  mem_closedUpperHalfSpace_iff.mpr <| by simpa [boxLo] using (hy (lastIdx d)).1

private theorem openUpperBox_subset_upperHalfSpace [NeZero d] {R : ℝ} :
    openUpperBox (d := d) R ⊆ upperHalfSpace d := fun _ hy ↦
  mem_upperHalfSpace_iff.mpr <| by simpa [boxLo] using (hy (lastIdx d)).1

private theorem isCompact_upperBox [NeZero d] (R : ℝ) : IsCompact (upperBox (d := d) R) := by
  have hEq : upperBox (d := d) R =
      (EuclideanSpace.equiv (Fin d) ℝ).symm '' Icc (boxLo R) (boxHi d R) := by
    ext y
    exact ⟨fun hy ↦ ⟨WithLp.ofLp y, ⟨fun i ↦ (hy i).1, fun i ↦ (hy i).2⟩, rfl⟩,
      fun ⟨_, ⟨h1, h2⟩, hp⟩ i ↦ hp ▸ ⟨h1 i, h2 i⟩⟩
  rw [hEq]; exact isCompact_Icc.image (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous

private theorem measurableSet_openUpperBox [NeZero d] (R : ℝ) :
    MeasurableSet (openUpperBox (d := d) R) := by
  rw [show openUpperBox (d := d) R =
      ⋂ i : Fin d, {y : EuclideanSpace ℝ (Fin d) | boxLo R i < y i ∧ y i < boxHi d R i} by
    ext y; simp [openUpperBox]]
  exact MeasurableSet.iInter fun i ↦
    (measurableSet_lt measurable_const (EuclideanSpace.proj i).continuous.measurable).inter
      (measurableSet_lt (EuclideanSpace.proj i).continuous.measurable measurable_const)

private theorem openUpperBox_ae_eq_upperBox [NeZero d] (R : ℝ) :
    openUpperBox (d := d) R =ᵐ[volume] upperBox (d := d) R := by
  have hpi : (Set.univ.pi fun i : Fin d ↦ Ioo (boxLo R i) (boxHi d R i)) =ᵐ[volume]
      Icc (boxLo R) (boxHi d R) := by
    rw [← Set.pi_univ_Icc]
    exact MeasureTheory.Measure.ae_eq_set_pi fun _ _ ↦ MeasureTheory.Ioo_ae_eq_Icc
  have h1 : WithLp.ofLp ⁻¹' (Set.univ.pi fun i : Fin d ↦ Ioo (boxLo R i) (boxHi d R i)) =
      openUpperBox R := by ext y; simp [openUpperBox]
  have h2 : WithLp.ofLp ⁻¹' Icc (boxLo R) (boxHi d R) = upperBox R := by
    ext y; simp only [mem_preimage, upperBox, mem_ofPred_eq, mem_Icc, Pi.le_def]
    exact ⟨fun ⟨h1, h2⟩ i ↦ ⟨h1 i, h2 i⟩, fun h ↦ ⟨fun i ↦ (h i).1, fun i ↦ (h i).2⟩⟩
  rw [← h1, ← h2]
  exact (PiLp.volume_preserving_ofLp (Fin d)).quasiMeasurePreserving.preimage_ae_eq hpi

private theorem integral_sum_fderiv_eq_zero_of_box [NeZero d] {R : ℝ} (hR : 0 < R)
    {V : Fin d → EuclideanSpace ℝ (Fin d) → ℝ}
    {V' : Fin d → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ}
    (hcont : ∀ i, ContinuousOn (V i) (upperBox R))
    (hderiv : ∀ y ∈ openUpperBox R, ∀ i, HasFDerivAt (V i) (V' i y) y)
    (hint : IntegrableOn (fun y ↦ ∑ i, V' i y (EuclideanSpace.single i 1)) (upperBox R) volume)
    (hbot : ∀ y ∈ upperBox R, y (lastIdx d) = 0 → V (lastIdx d) y = 0)
    (htop : ∀ y ∈ upperBox R, y (lastIdx d) = R → V (lastIdx d) y = 0)
    (hside : ∀ y ∈ upperBox R, ∀ i, i ≠ lastIdx d → (y i = R ∨ y i = -R) → V i y = 0) :
    ∫ y in upperBox R, ∑ i, V' i y (EuclideanSpace.single i 1) = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne d)
  let e := EuclideanSpace.equiv (Fin (m + 1)) ℝ
  let a : Fin (m + 1) → ℝ := boxLo R; let b : Fin (m + 1) → ℝ := boxHi (m + 1) R
  have hab : a ≤ b := fun i ↦ by dsimp only [a, b, boxLo, boxHi]; split_ifs <;> linarith
  let f : (Fin (m + 1) → ℝ) → Fin (m + 1) → ℝ := fun p i ↦ V i (e.symm p)
  let f' : (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ) →L[ℝ] Fin (m + 1) → ℝ :=
    fun p ↦ ContinuousLinearMap.pi fun i ↦ (V' i (e.symm p)).comp e.symm.toContinuousLinearMap
  have hpre_box : e.symm ⁻¹' upperBox R = Icc a b := by
    ext p; simp only [mem_preimage, upperBox, mem_ofPred_eq, mem_Icc, Pi.le_def, a, b]
    exact ⟨fun h ↦ ⟨fun i ↦ (h i).1, fun i ↦ (h i).2⟩, fun ⟨h1, h2⟩ i ↦ ⟨h1 i, h2 i⟩⟩
  have hf_cont : ContinuousOn f (Icc a b) := continuousOn_pi.mpr fun i ↦
    (hcont i).comp e.symm.continuous.continuousOn (by rw [← hpre_box]; exact mapsTo_preimage _ _)
  have hf_deriv : ∀ p ∈ (Set.univ.pi fun i ↦ Ioo (a i) (b i)) \ ∅, HasFDerivAt f (f' p) p :=
    fun p ⟨hp, _⟩ ↦ hasFDerivAt_pi.mpr fun i ↦
      (hderiv (e.symm p) (fun j ↦ hp j (mem_univ j)) i).comp p e.symm.hasFDerivAt
  have he_single : ∀ i : Fin (m + 1), e.symm (Pi.single i 1) = EuclideanSpace.single i 1 :=
    fun i ↦ by ext j; simp [e, EuclideanSpace.single]
  have hmp : MeasurePreserving e.symm volume volume := PiLp.volume_preserving_toLp (Fin (m + 1))
  have hemb : MeasurableEmbedding e.symm := e.symm.toHomeomorph.measurableEmbedding
  have hdiv_eq : ∀ p, (∑ i, f' p (Pi.single i 1) i) =
      ∑ i, V' i (e.symm p) (EuclideanSpace.single i 1) := fun p ↦
    Finset.sum_congr rfl fun i _ ↦ by simp [f', he_single]
  have hf_int : IntegrableOn (fun p ↦ ∑ i, f' p (Pi.single i 1) i) (Icc a b) volume := by
    rw [← hpre_box]
    exact ((hmp.integrableOn_comp_preimage hemb).mpr hint).congr_fun
      (fun p _ ↦ (hdiv_eq p).symm) (by rw [hpre_box]; exact isClosed_Icc.measurableSet)
  have hdiv := MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable a b hab f f' ∅
    countable_empty hf_cont hf_deriv hf_int
  have hfaces : ∀ i : Fin (m + 1),
      (∫ x in Icc (a ∘ i.succAbove) (b ∘ i.succAbove), f (i.insertNth (b i) x) i) -
      (∫ x in Icc (a ∘ i.succAbove) (b ∘ i.succAbove), f (i.insertNth (a i) x) i) = 0 := fun i ↦ by
    have hmem : ∀ c, a i ≤ c → c ≤ b i → ∀ x ∈ Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
        e.symm (i.insertNth c x) ∈ upperBox R := fun c hc1 hc2 x hx j ↦ by
      by_cases hj : j = i
      · subst hj; simpa [e, a, b] using ⟨hc1, hc2⟩
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj; simpa [e, a, b] using ⟨hx.1 k, hx.2 k⟩
    rw [setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
          have hbox := hmem (b i) (hab i) le_rfl x hx
          have hval : (e.symm (i.insertNth (b i) x)) i = R := by simp [e, b, boxHi]
          by_cases hi : i = lastIdx (m + 1)
          · subst hi; exact htop _ hbox hval
          · exact hside _ hbox i hi (Or.inl hval),
        setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
          have hbox := hmem (a i) le_rfl (hab i) x hx
          by_cases hi : i = lastIdx (m + 1)
          · subst hi; exact hbot _ hbox (by simp [e, a, boxLo])
          · exact hside _ hbox i hi (Or.inr (by simp [e, a, boxLo, hi])), sub_self]
  rw [Finset.sum_eq_zero fun i _ ↦ hfaces i] at hdiv
  have hch := hmp.setIntegral_preimage_emb hemb
    (fun y ↦ ∑ i, V' i y (EuclideanSpace.single i 1)) (upperBox R)
  rw [hpre_box] at hch; rw [← hch, ← hdiv]
  exact setIntegral_congr_fun measurableSet_Icc fun p _ ↦ (hdiv_eq p).symm

/-- Smooth compactly supported 1D bump function equal to `1` on `[-1, 1]` and `0` outside
`(-4, 4)`, used to build the radial and singularity-excision cutoffs. -/
@[expose]
noncomputable def bumpOneFour : ContDiffBump (0 : ℝ) := ⟨1, 4, zero_lt_one, by norm_num⟩

theorem bumpOneFour_contDiff {k : ℕ∞} : ContDiff ℝ (k : WithTop ℕ∞) bumpOneFour :=
  bumpOneFour.contDiff

theorem bumpOneFour_eq_one {t : ℝ} (ht : |t| ≤ 1) : bumpOneFour t = 1 :=
  bumpOneFour.one_of_mem_closedBall (by simpa [mem_closedBall, Real.dist_eq, bumpOneFour] using ht)

theorem bumpOneFour_eq_zero {t : ℝ} (ht : 4 ≤ |t|) : bumpOneFour t = 0 :=
  bumpOneFour.zero_of_le_dist (by simpa [Real.dist_eq, bumpOneFour] using ht)

theorem deriv_bumpOneFour_eq_zero_of_lt_one {t : ℝ} (ht : |t| < 1) :
    deriv bumpOneFour t = 0 := by
  have h : bumpOneFour =ᶠ[𝓝 t] fun _ ↦ (1 : ℝ) :=
    Filter.mem_of_superset
      ((isOpen_lt continuous_abs continuous_const).mem_nhds (by exact ht : t ∈ {s : ℝ | |s| < 1}))
      fun _ hs ↦ bumpOneFour_eq_one hs.le
  rw [h.deriv_eq, deriv_const]

theorem deriv_bumpOneFour_eq_zero_of_four_lt {t : ℝ} (ht : 4 < |t|) :
    deriv bumpOneFour t = 0 := by
  have h : bumpOneFour =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
    Filter.mem_of_superset
      ((isOpen_lt continuous_const continuous_abs).mem_nhds (by exact ht : t ∈ {s : ℝ | 4 < |s|}))
      fun _ hs ↦ bumpOneFour_eq_zero hs.le
  rw [h.deriv_eq, deriv_const]

private theorem deriv2_bumpOneFour_eq_zero_of_lt_one {t : ℝ} (ht : |t| < 1) :
    deriv (deriv bumpOneFour) t = 0 := by
  have h : deriv bumpOneFour =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
    Filter.mem_of_superset
      ((isOpen_lt continuous_abs continuous_const).mem_nhds (by exact ht : t ∈ {s : ℝ | |s| < 1}))
      fun _ hs ↦ deriv_bumpOneFour_eq_zero_of_lt_one hs
  rw [h.deriv_eq, deriv_const]

private theorem deriv2_bumpOneFour_eq_zero_of_four_lt {t : ℝ} (ht : 4 < |t|) :
    deriv (deriv bumpOneFour) t = 0 := by
  have h : deriv bumpOneFour =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
    Filter.mem_of_superset
      ((isOpen_lt continuous_const continuous_abs).mem_nhds (by exact ht : t ∈ {s : ℝ | 4 < |s|}))
      fun _ hs ↦ deriv_bumpOneFour_eq_zero_of_four_lt hs
  rw [h.deriv_eq, deriv_const]

theorem exists_bound_deriv_bumpOneFour :
    ∃ M₁ M₂ : ℝ, 0 < M₁ ∧ 0 ≤ M₂ ∧
      (∀ t : ℝ, |deriv bumpOneFour t| ≤ M₁) ∧ (∀ t : ℝ, |deriv (deriv bumpOneFour) t| ≤ M₂) := by
  have hc1 : Continuous (deriv bumpOneFour) :=
    (bumpOneFour_contDiff (k := 2)).continuous_deriv (by norm_num)
  have hc2 : Continuous (deriv (deriv bumpOneFour)) :=
    (show ContDiff ℝ 2 (deriv bumpOneFour) by
      simpa [contDiffOn_univ] using
        (bumpOneFour_contDiff (k := 3)).contDiffOn.deriv_of_isOpen isOpen_univ
          (by norm_num)).continuous_deriv (by norm_num)
  obtain ⟨M₁, hM₁⟩ := (isCompact_Icc (a := (-5 : ℝ)) (b := 5)).exists_bound_of_continuousOn
    hc1.continuousOn
  obtain ⟨M₂, hM₂⟩ := (isCompact_Icc (a := (-5 : ℝ)) (b := 5)).exists_bound_of_continuousOn
    hc2.continuousOn
  refine ⟨max M₁ 1, max M₂ 0, by positivity, le_max_right _ _, fun t ↦ ?_, fun t ↦ ?_⟩
  · by_cases ht : |t| ≤ 5
    · exact (Real.norm_eq_abs _ ▸ hM₁ t (abs_le.mp ht)).trans (le_max_left _ _)
    · rw [deriv_bumpOneFour_eq_zero_of_four_lt (by linarith [not_le.mp ht]), abs_zero]; positivity
  · by_cases ht : |t| ≤ 5
    · exact (Real.norm_eq_abs _ ▸ hM₂ t (abs_le.mp ht)).trans (le_max_left _ _)
    · rw [deriv2_bumpOneFour_eq_zero_of_four_lt (by linarith [not_le.mp ht]), abs_zero]
      exact le_max_right _ _

/-- Smooth radial cutoff $\eta_R(y) = \text{bumpOneFour}(|y|^2 / R^2)$, equal to `1` for
$|y| \le R$ and `0` for $|y| \ge 2R$. -/
@[expose]
noncomputable def radialCutoff (R : ℝ) (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  bumpOneFour (‖y‖ ^ 2 / R ^ 2)

theorem radialCutoff_apply (R : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    radialCutoff R y = bumpOneFour (‖y‖ ^ 2 / R ^ 2) := rfl

/-- Smooth singularity-excision cutoff $\zeta_\varepsilon(y) = 1 - \text{bumpOneFour}(|y - x|^2 /
\varepsilon^2)$, vanishing for $|y - x| \le \varepsilon$ and equal to `1` for
$|y - x| \ge 2\varepsilon$. -/
@[expose]
noncomputable def excisionCutoff (x : EuclideanSpace ℝ (Fin d)) (ε : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  1 - bumpOneFour (‖y - x‖ ^ 2 / ε ^ 2)

theorem contDiff_radialCutoff {R : ℝ} : ContDiff ℝ (2 : ℕ) (radialCutoff (d := d) R) :=
  (bumpOneFour_contDiff (k := 2)).comp (((contDiff_norm_sq ℝ).of_le le_top).div_const (R ^ 2))

private theorem hasFDerivAt_bump_norm_sq_div (x : EuclideanSpace ℝ (Fin d)) (r : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun y' : EuclideanSpace ℝ (Fin d) ↦ bumpOneFour (‖y' - x‖ ^ 2 / r ^ 2))
      ((2 / r ^ 2 * deriv bumpOneFour (‖y - x‖ ^ 2 / r ^ 2)) • innerSL ℝ (y - x)) y := by
  have hsq : HasFDerivAt (fun y' : EuclideanSpace ℝ (Fin d) ↦ ‖y' - x‖ ^ 2 / r ^ 2)
      ((2 / r ^ 2) • innerSL ℝ (y - x)) y := by
    refine (((TauCeti.hasFDerivAt_norm_sq_sub x y).const_mul (1 / r ^ 2)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by simp [div_eq_mul_inv, mul_comm])).congr_fderiv ?_
    ext v; simp [two_smul, div_eq_mul_inv]; ring
  have hd := ((bumpOneFour_contDiff (k := 1)).differentiable one_ne_zero
    (‖y - x‖ ^ 2 / r ^ 2)).hasDerivAt
  refine (hd.comp_hasFDerivAt y hsq).congr_fderiv ?_; ext v; simp; ring

theorem hasFDerivAt_radialCutoff {R : ℝ} (y : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (radialCutoff R)
      ((2 / R ^ 2 * deriv bumpOneFour (‖y‖ ^ 2 / R ^ 2)) • innerSL ℝ y) y := by
  change HasFDerivAt (fun y' : EuclideanSpace ℝ (Fin d) ↦ bumpOneFour (‖y'‖ ^ 2 / R ^ 2)) _ y
  simpa using hasFDerivAt_bump_norm_sq_div (0 : EuclideanSpace ℝ (Fin d)) R y

private theorem hasFDerivAt_excisionCutoff {x : EuclideanSpace ℝ (Fin d)} {ε : ℝ}
    (y : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (excisionCutoff x ε)
      (-(2 / ε ^ 2 * deriv bumpOneFour (‖y - x‖ ^ 2 / ε ^ 2)) • innerSL ℝ (y - x)) y := by
  refine ((hasFDerivAt_const (1 : ℝ) y).sub (hasFDerivAt_bump_norm_sq_div x ε y)).congr_fderiv ?_
  ext v; simp

theorem laplacian_radialCutoff {R : ℝ} (y : EuclideanSpace ℝ (Fin d)) :
    Laplacian.laplacian (radialCutoff R) y =
      4 * ‖y‖ ^ 2 / R ^ 4 * deriv (deriv bumpOneFour) (‖y‖ ^ 2 / R ^ 2) +
        2 * (d : ℝ) / R ^ 2 * deriv bumpOneFour (‖y‖ ^ 2 / R ^ 2) := by
  let ρ : ℝ → ℝ := fun t ↦ bumpOneFour (t / R ^ 2)
  have hρ : ContDiff ℝ 2 ρ := (bumpOneFour_contDiff (k := 2)).comp (contDiff_id.div_const (R ^ 2))
  have h1 : ∀ t, HasDerivAt (fun s : ℝ ↦ s / R ^ 2) (1 / R ^ 2) t := fun t ↦ by
    simpa using (hasDerivAt_id t).div_const (R ^ 2)
  have hd1 : ∀ t, deriv ρ t = (1 / R ^ 2) * deriv bumpOneFour (t / R ^ 2) := fun t ↦ by
    simpa [ρ, Function.comp_def, mul_comm] using
      ((((bumpOneFour_contDiff (k := 1)).differentiable one_ne_zero _).hasDerivAt).comp t
        (h1 t)).deriv
  have hd2 : ∀ t, deriv (deriv ρ) t = (1 / R ^ 4) * deriv (deriv bumpOneFour) (t / R ^ 2) :=
    fun t ↦ by
      have hcd1 : ContDiff ℝ 1 (deriv bumpOneFour) := by
        simpa [contDiffOn_univ] using
          (bumpOneFour_contDiff (k := 2)).contDiffOn.deriv_of_isOpen isOpen_univ (by norm_num)
      have hcomp := ((((hcd1.differentiable one_ne_zero _).hasDerivAt).comp t (h1 t)).const_mul
        (1 / R ^ 2)).deriv
      rw [show deriv ρ = fun s ↦ (1 / R ^ 2) * deriv bumpOneFour (s / R ^ 2) from funext hd1]
      simp only [Function.comp_def] at hcomp; rw [hcomp]; ring
  have hlap := hρ.laplacian_comp_norm_sq y
  rw [finrank_euclideanSpace_fin, hd1, hd2] at hlap
  rw [show radialCutoff (d := d) R = fun y' ↦ ρ (‖y'‖ ^ 2) from rfl, hlap]; ring

theorem radialCutoff_eq_one_of_norm_le {R : ℝ} (hR : 0 < R)
    {y : EuclideanSpace ℝ (Fin d)} (hy : ‖y‖ ≤ R) : radialCutoff R y = 1 :=
  bumpOneFour_eq_one <| by
    rw [abs_of_nonneg (by positivity), div_le_one (sq_pos_of_pos hR)]; nlinarith [norm_nonneg y]

private theorem radialCutoff_eq_zero_of_two_mul_le {R : ℝ} (hR : 0 < R)
    {y : EuclideanSpace ℝ (Fin d)} (hy : 2 * R ≤ ‖y‖) : radialCutoff R y = 0 :=
  bumpOneFour_eq_zero <| by
    rw [abs_of_nonneg (by positivity), le_div_iff₀ (sq_pos_of_pos hR)]; nlinarith

private theorem excisionCutoff_eq_zero_of_norm_le {x y : EuclideanSpace ℝ (Fin d)} {ε : ℝ}
    (hε : 0 < ε) (hy : ‖y - x‖ ≤ ε) : excisionCutoff x ε y = 0 := by
  dsimp only [excisionCutoff]; rw [bumpOneFour_eq_one (by
    rw [abs_of_nonneg (by positivity), div_le_one (sq_pos_of_pos hε)]
    nlinarith [norm_nonneg (y - x)]), sub_self]

theorem excisionCutoff_eq_one_of_two_mul_le {x y : EuclideanSpace ℝ (Fin d)} {ε : ℝ}
    (hε : 0 < ε) (hy : 2 * ε ≤ ‖y - x‖) : excisionCutoff x ε y = 1 := by
  dsimp only [excisionCutoff]; rw [bumpOneFour_eq_zero (by
    rw [abs_of_nonneg (by positivity), le_div_iff₀ (sq_pos_of_pos hε)]; nlinarith), sub_zero]

theorem deriv_bump_norm_sq_div_eq_zero_of_lt {v : EuclideanSpace ℝ (Fin d)} {r : ℝ}
    (hr : 0 < r) (hv : ‖v‖ < r) : deriv bumpOneFour (‖v‖ ^ 2 / r ^ 2) = 0 :=
  deriv_bumpOneFour_eq_zero_of_lt_one <| by
    rw [abs_of_nonneg (by positivity), div_lt_one (sq_pos_of_pos hr)]; nlinarith [norm_nonneg v]

theorem deriv_bump_norm_sq_div_eq_zero_of_gt {v : EuclideanSpace ℝ (Fin d)} {r : ℝ}
    (hr : 0 < r) (hv : 2 * r < ‖v‖) : deriv bumpOneFour (‖v‖ ^ 2 / r ^ 2) = 0 :=
  deriv_bumpOneFour_eq_zero_of_four_lt <| by
    rw [abs_of_nonneg (by positivity), lt_div_iff₀ (sq_pos_of_pos hr)]; nlinarith

theorem laplacian_radialCutoff_eq_zero_of_lt {R : ℝ} (hR : 0 < R)
    {y : EuclideanSpace ℝ (Fin d)} (hy : ‖y‖ < R) : Laplacian.laplacian (radialCutoff R) y = 0 := by
  have harg : |‖y‖ ^ 2 / R ^ 2| < 1 := by
    rw [abs_of_nonneg (by positivity), div_lt_one (sq_pos_of_pos hR)]; nlinarith [norm_nonneg y]
  rw [laplacian_radialCutoff, deriv_bumpOneFour_eq_zero_of_lt_one harg,
    deriv2_bumpOneFour_eq_zero_of_lt_one harg]; ring

theorem laplacian_radialCutoff_eq_zero_of_gt {R : ℝ} (hR : 0 < R)
    {y : EuclideanSpace ℝ (Fin d)} (hy : 2 * R < ‖y‖) :
    Laplacian.laplacian (radialCutoff R) y = 0 := by
  have harg : 4 < |‖y‖ ^ 2 / R ^ 2| := by
    rw [abs_of_nonneg (by positivity), lt_div_iff₀ (sq_pos_of_pos hR)]; nlinarith
  rw [laplacian_radialCutoff, deriv_bumpOneFour_eq_zero_of_four_lt harg,
    deriv2_bumpOneFour_eq_zero_of_four_lt harg]; ring

theorem closedBall_subset_upperHalfSpace [NeZero d] {x : EuclideanSpace ℝ (Fin d)} {r : ℝ}
    (hr : r < x (lastIdx d)) : closedBall x r ⊆ upperHalfSpace d := fun y hy ↦ by
  rw [mem_upperHalfSpace_iff]
  have h1 : |y (lastIdx d) - x (lastIdx d)| ≤ ‖y - x‖ := by
    simpa [PiLp.sub_apply] using PiLp.norm_apply_le (y - x) (lastIdx d)
  linarith [(abs_le.mp (h1.trans (by simpa [mem_closedBall, dist_eq_norm] using hy))).1]

theorem div_two_rpow_eq {r a : ℝ} (hr : 0 < r) : (r / 2) ^ a = (2 : ℝ) ^ (-a) * r ^ a := by
  rw [div_eq_mul_inv, Real.mul_rpow hr.le (by positivity), Real.inv_rpow two_pos.le,
    ← Real.rpow_neg two_pos.le, mul_comm]

theorem volume_real_closedBall_eq (x : EuclideanSpace ℝ (Fin d)) {r : ℝ}
    (hr : 0 ≤ r) :
    volume.real (closedBall x r) =
      r ^ (d : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  rw [Measure.real, Measure.real, Measure.addHaar_closedBall volume x hr, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hr _), finrank_euclideanSpace_fin, Real.rpow_natCast]

private theorem volume_real_unit_ball_pos :
    0 < volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) :=
  ENNReal.toReal_pos (measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne

private theorem sdiff_singleton_ae_eq [NeZero d] (s : Set (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) : (s \ {x} : Set _) =ᵐ[volume] s :=
  sdiff_ae_eq_self.mpr (measure_mono_null inter_subset_right (measure_singleton x))

private theorem apply_eq_sum_single (L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    (v : EuclideanSpace ℝ (Fin d)) : L v = ∑ i, v i * L (EuclideanSpace.single i 1) := by
  have hv : v = ∑ i, v i • EuclideanSpace.single i (1 : ℝ) := by
    ext j; simp [Finset.sum_apply, EuclideanSpace.single, Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_smul, smul_eq_mul]

theorem continuousOn_fderivWithin_of_contDiffOn_two [NeZero d]
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiffOn ℝ 2 u (closedUpperHalfSpace d)) :
    ContinuousOn (fderivWithin ℝ u (closedUpperHalfSpace d)) (closedUpperHalfSpace d) :=
  (hu.fderivWithin uniqueDiffOn_closedUpperHalfSpace (m := 1) (by norm_num)).continuousOn

private theorem differentiableAt_fderiv_of_contDiffOn_two [NeZero d]
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiffOn ℝ 2 u (closedUpperHalfSpace d))
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ upperHalfSpace d) :
    DifferentiableAt ℝ (fderiv ℝ u) y :=
  ((hu.contDiffAt (mem_of_superset (isOpen_upperHalfSpace.mem_nhds hy)
    upperHalfSpace_subset_closedUpperHalfSpace)).fderiv_right (m := 1)
    (by norm_num)).differentiableAt one_ne_zero

private theorem hasFDerivAt_lastIdx_rpow [NeZero d] {β : ℝ} {y : EuclideanSpace ℝ (Fin d)}
    (hy : y ∈ upperHalfSpace d) :
    HasFDerivAt (fun y' : EuclideanSpace ℝ (Fin d) ↦ y' (lastIdx d) ^ β)
      ((β * y (lastIdx d) ^ (β - 1)) • innerSL ℝ (EuclideanSpace.single (lastIdx d) 1)) y := by
  have hcoord : HasFDerivAt (fun y' : EuclideanSpace ℝ (Fin d) ↦ y' (lastIdx d))
      (innerSL ℝ (EuclideanSpace.single (lastIdx d) (1 : ℝ))) y :=
    (innerSL ℝ (EuclideanSpace.single (lastIdx d) (1 : ℝ))).hasFDerivAt.congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by simp [EuclideanSpace.inner_single_left])
  exact (Real.hasDerivAt_rpow_const (p := β) (x := y (lastIdx d))
    (Or.inl (mem_upperHalfSpace_iff.mp hy).ne')).comp_hasFDerivAt y hcoord

private theorem laplacian_eq_sum_single {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {y : EuclideanSpace ℝ (Fin d)} (hf : DifferentiableAt ℝ (fderiv ℝ f) y) :
    Laplacian.laplacian f y =
      ∑ i, fderiv ℝ (fun y' ↦ fderiv ℝ f y' (EuclideanSpace.single i 1)) y
        (EuclideanSpace.single i 1) := by
  simpa only [EuclideanSpace.basisFun_apply] using
    TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin d) ℝ) hf

private theorem fderiv_radialCutoff_apply_single {R : ℝ}
    (y : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    fderiv ℝ (radialCutoff R) y (EuclideanSpace.single i 1) =
      2 / R ^ 2 * deriv bumpOneFour (‖y‖ ^ 2 / R ^ 2) * y i := by
  rw [(hasFDerivAt_radialCutoff y).fderiv]
  simp [innerSL_apply_apply, EuclideanSpace.inner_single_right]

private theorem sum_fderiv_radialCutoff_mul_single {R : ℝ}
    (y : EuclideanSpace ℝ (Fin d)) (L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :
    (∑ i, fderiv ℝ (radialCutoff R) y (EuclideanSpace.single i 1) *
      L (EuclideanSpace.single i 1)) = 2 / R ^ 2 * deriv bumpOneFour (‖y‖ ^ 2 / R ^ 2) * L y := by
  simp_rw [fderiv_radialCutoff_apply_single, mul_assoc, ← Finset.mul_sum, apply_eq_sum_single L y]

private theorem sum_fderiv_excisionCutoff_mul_single
    {x : EuclideanSpace ℝ (Fin d)} {ε : ℝ}
    (y : EuclideanSpace ℝ (Fin d)) (L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :
    (∑ i, fderiv ℝ (excisionCutoff x ε) y (EuclideanSpace.single i 1) *
      L (EuclideanSpace.single i 1)) =
      -(2 / ε ^ 2 * deriv bumpOneFour (‖y - x‖ ^ 2 / ε ^ 2)) * L (y - x) := by
  have hc : ∀ i, fderiv ℝ (excisionCutoff x ε) y (EuclideanSpace.single i 1) =
      -(2 / ε ^ 2 * deriv bumpOneFour (‖y - x‖ ^ 2 / ε ^ 2)) * (y - x) i := fun i ↦ by
    rw [(hasFDerivAt_excisionCutoff y).fderiv]
    simp [innerSL_apply_apply, EuclideanSpace.inner_single_right]
  simp_rw [hc, mul_assoc, ← Finset.mul_sum, apply_eq_sum_single L (y - x)]

/-! ### Section 2: Cutoff Green's Identity -/

theorem green_identity_cutoff [NeZero d] {β : ℝ} (hβ : 0 < β)
    {F u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : IsAnisotropicPDESolution β F u)
    (hF_cont : ContinuousOn F (closedUpperHalfSpace d))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ upperHalfSpace d)
    {R ε : ℝ} (hε : 0 < ε) (hR : ‖x‖ + 2 * ε < R) :
    (∫ y in upperHalfSpace d,
      excisionCutoff x ε y * radialCutoff R y * y (lastIdx d) ^ β * greenKernelK β x y * F y) =
    (∫ y in upperHalfSpace d,
      y (lastIdx d) ^ β * greenKernelK β x y *
        (-(2 / ε ^ 2 * deriv bumpOneFour (‖y - x‖ ^ 2 / ε ^ 2)) *
          fderivWithin ℝ u (closedUpperHalfSpace d) y (y - x))) -
    (∫ y in upperHalfSpace d,
      y (lastIdx d) ^ β * u y *
        (-(2 / ε ^ 2 * deriv bumpOneFour (‖y - x‖ ^ 2 / ε ^ 2)) *
          greenKernelDeriv β x y (y - x))) -
    (∫ y in upperHalfSpace d,
      u y * y (lastIdx d) ^ β *
        (2 * (2 / R ^ 2 * deriv bumpOneFour (‖y‖ ^ 2 / R ^ 2) * greenKernelDeriv β x y y) +
          greenKernelK β x y *
            (Laplacian.laplacian (radialCutoff R) y +
              2 * β / R ^ 2 * deriv bumpOneFour (‖y‖ ^ 2 / R ^ 2)))) := by
  have hR_pos : 0 < R := by linarith [norm_nonneg x]
  have h3R_pos : 0 < 3 * R := by linarith
  obtain ⟨hu_c2, hu_pde, _⟩ := (isAnisotropicPDESolution_iff β F u).mp hu
  have hu_cont := hu_c2.continuousOn
  have hDu_cont := continuousOn_fderivWithin_of_contDiffOn_two hu_c2
  have hK_cont := continuousOn_greenKernelK hβ hx
  have hDK_cont := continuousOn_greenKernelDeriv hβ hx
  let η := radialCutoff (d := d) R
  let χ := excisionCutoff x ε
  let e : Fin d → EuclideanSpace ℝ (Fin d) := fun i ↦ EuclideanSpace.single i 1
  let V : Fin d → EuclideanSpace ℝ (Fin d) → ℝ := fun i y ↦
    y (lastIdx d) ^ β * χ y *
      (η y * greenKernelK β x y * fderivWithin ℝ u (closedUpperHalfSpace d) y (e i) -
        u y * (fderiv ℝ η y (e i) * greenKernelK β x y + η y * greenKernelDeriv β x y (e i)))
  let A_t : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦
    χ y * η y * y (lastIdx d) ^ β * greenKernelK β x y * F y
  let B1_t : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦
    y (lastIdx d) ^ β * greenKernelK β x y *
      (-(2 / ε ^ 2 * deriv bumpOneFour (‖y - x‖ ^ 2 / ε ^ 2)) *
        fderivWithin ℝ u (closedUpperHalfSpace d) y (y - x))
  let B2_t : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦
    y (lastIdx d) ^ β * u y *
      (-(2 / ε ^ 2 * deriv bumpOneFour (‖y - x‖ ^ 2 / ε ^ 2)) *
        greenKernelDeriv β x y (y - x))
  let C_t : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦
    u y * y (lastIdx d) ^ β *
      (2 * (2 / R ^ 2 * deriv bumpOneFour (‖y‖ ^ 2 / R ^ 2) * greenKernelDeriv β x y y) +
        greenKernelK β x y *
          (Laplacian.laplacian η y + 2 * β / R ^ 2 * deriv bumpOneFour (‖y‖ ^ 2 / R ^ 2)))
  let divV : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ -A_t y - C_t y + B1_t y - B2_t y
  have hη_c2 : ContDiff ℝ (2 : ℕ) η := contDiff_radialCutoff
  have hη_cont := hη_c2.continuous; have hDη_cont := hη_c2.continuous_fderiv (by norm_num)
  have hLapη_cont := hη_c2.continuous_laplacian
  have hχ_cont : Continuous χ := continuous_const.sub
    ((bumpOneFour_contDiff (k := 1)).continuous.comp
      (((continuous_id.sub continuous_const).norm.pow 2).div_const (ε ^ 2)))
  have hψ'_cont := (bumpOneFour_contDiff (k := 2)).continuous_deriv (by norm_num)
  have hyd_cont : Continuous (fun y : EuclideanSpace ℝ (Fin d) ↦ y (lastIdx d) ^ β) :=
    (Real.continuous_rpow_const hβ.le).comp (EuclideanSpace.proj (lastIdx d)).continuous
  have hcont_patch : ∀ (g : EuclideanSpace ℝ (Fin d) → ℝ), (∀ y ∈ ball x ε, g y = 0) →
      ContinuousOn g (closedUpperHalfSpace d \ {x}) → ContinuousOn g (upperBox (3 * R)) :=
    fun g hzero hg y hy ↦ by
      by_cases hball : y ∈ ball x ε
      · exact (continuousAt_const.congr (Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨ball x ε, isOpen_ball.mem_nhds hball,
            fun y' hy' ↦ (hzero y' hy').symm⟩)).continuousWithinAt
      · have hne : y ≠ x := fun h ↦ hball (h ▸ mem_ball_self hε)
        have hnhds : 𝓝[upperBox (3 * R) ∩ {x}ᶜ] y = 𝓝[upperBox (3 * R)] y :=
          nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds
            (isClosed_singleton.isOpen_compl.mem_nhds hne))
        rw [ContinuousWithinAt, ← hnhds]
        exact (hg y ⟨upperBox_subset_closedUpperHalfSpace hy, hne⟩).mono
          (sdiff_subset_sdiff_left upperBox_subset_closedUpperHalfSpace)
  have hV_cont : ∀ i, ContinuousOn (V i) (upperBox (3 * R)) := fun i ↦
    hcont_patch (V i) (fun y hy ↦ by
      simp [V, χ, excisionCutoff_eq_zero_of_norm_le hε
        (by simpa [mem_ball, dist_eq_norm] using hy : ‖y - x‖ < ε).le]) <| by
      have hev := (ContinuousLinearMap.apply ℝ ℝ (e i)).continuous
      exact (hyd_cont.continuousOn.mul hχ_cont.continuousOn).mul
        (((hη_cont.continuousOn.mul hK_cont).mul
          ((hev.comp_continuousOn hDu_cont).mono sdiff_subset)).sub
          ((hu_cont.mono sdiff_subset).mul (((hev.comp hDη_cont).continuousOn.mul hK_cont).add
            (hη_cont.continuousOn.mul (hev.comp_continuousOn hDK_cont)))))
  have hA_cont : ContinuousOn A_t (upperBox (3 * R)) :=
    hcont_patch A_t (fun y hy ↦ by
      simp [A_t, χ, excisionCutoff_eq_zero_of_norm_le hε
        (by simpa [mem_ball, dist_eq_norm] using hy : ‖y - x‖ < ε).le])
      ((((hχ_cont.continuousOn.mul hη_cont.continuousOn).mul hyd_cont.continuousOn).mul hK_cont).mul
        (hF_cont.mono sdiff_subset))
  have hψ'_exc : Continuous (fun y : EuclideanSpace ℝ (Fin d) ↦
      -(2 / ε ^ 2 * deriv bumpOneFour (‖y - x‖ ^ 2 / ε ^ 2))) :=
    (continuous_const.mul (hψ'_cont.comp
      (((continuous_id.sub continuous_const).norm.pow 2).div_const (ε ^ 2)))).neg
  have hB1_cont : ContinuousOn B1_t (upperBox (3 * R)) :=
    hcont_patch B1_t (fun y hy ↦ by
      have hy' : ‖y - x‖ < ε := by simpa [mem_ball, dist_eq_norm] using hy
      simp [B1_t, deriv_bump_norm_sq_div_eq_zero_of_lt hε hy'])
      ((hyd_cont.continuousOn.mul hK_cont).mul (hψ'_exc.continuousOn.mul
        ((hDu_cont.mono sdiff_subset).clm_apply (continuous_id.sub continuous_const).continuousOn)))
  have hB2_cont : ContinuousOn B2_t (upperBox (3 * R)) :=
    hcont_patch B2_t (fun y hy ↦ by
      have hy' : ‖y - x‖ < ε := by simpa [mem_ball, dist_eq_norm] using hy
      simp [B2_t, deriv_bump_norm_sq_div_eq_zero_of_lt hε hy'])
      ((hyd_cont.continuousOn.mul (hu_cont.mono sdiff_subset)).mul (hψ'_exc.continuousOn.mul
        (hDK_cont.clm_apply (continuous_id.sub continuous_const).continuousOn)))
  have hC_cont : ContinuousOn C_t (upperBox (3 * R)) :=
    hcont_patch C_t (fun y hy ↦ by
      have hlt : ‖y‖ < R := by
        have h1 : ‖y‖ ≤ ‖y - x‖ + ‖x‖ := by simpa [sub_add_cancel] using norm_add_le (y - x) x
        linarith [(by simpa [mem_ball, dist_eq_norm] using hy : ‖y - x‖ < ε)]
      simp [C_t, η, laplacian_radialCutoff_eq_zero_of_lt hR_pos hlt,
        deriv_bump_norm_sq_div_eq_zero_of_lt hR_pos hlt]) <| by
      have hψ'_rad : Continuous (fun y : EuclideanSpace ℝ (Fin d) ↦
          deriv bumpOneFour (‖y‖ ^ 2 / R ^ 2)) :=
        hψ'_cont.comp ((continuous_norm.pow 2).div_const (R ^ 2))
      exact ((hu_cont.mono sdiff_subset).mul hyd_cont.continuousOn).mul
        ((continuousOn_const.mul ((continuousOn_const.mul hψ'_rad.continuousOn).mul
          (hDK_cont.clm_apply continuousOn_id))).add
          (hK_cont.mul (hLapη_cont.continuousOn.add (continuousOn_const.mul hψ'_rad.continuousOn))))
  have hV_diff : ∀ y ∈ openUpperBox (3 * R),
      (∀ i, DifferentiableAt ℝ (V i) y) ∧ (∑ i, fderiv ℝ (V i) y (e i)) = divV y := by
    intro y hy_open
    have hy_uhs := openUpperBox_subset_upperHalfSpace hy_open
    have hyd : 0 < y (lastIdx d) := mem_upperHalfSpace_iff.mp hy_uhs
    by_cases hball : y ∈ ball x ε
    · have hV0 : ∀ i, V i =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := fun i ↦ by
        filter_upwards [isOpen_ball.mem_nhds hball] with y' hy'
        simp [V, χ, excisionCutoff_eq_zero_of_norm_le hε
          (by simpa [mem_ball, dist_eq_norm] using hy' : ‖y' - x‖ < ε).le]
      refine ⟨fun i ↦ (differentiableAt_const (0 : ℝ)).congr_of_eventuallyEq (hV0 i), ?_⟩
      have hdist : ‖y - x‖ < ε := by simpa [mem_ball, dist_eq_norm] using hball
      have hltR : ‖y‖ < R := by
        have h1 : ‖y‖ ≤ ‖y - x‖ + ‖x‖ := by simpa [sub_add_cancel] using norm_add_le (y - x) x
        linarith
      rw [Finset.sum_eq_zero fun i _ ↦ by rw [(hV0 i).fderiv_eq, fderiv_const_apply]; rfl]
      simp [divV, A_t, B1_t, B2_t, C_t, χ, η, excisionCutoff_eq_zero_of_norm_le hε hdist.le,
        deriv_bump_norm_sq_div_eq_zero_of_lt hε hdist,
        laplacian_radialCutoff_eq_zero_of_lt hR_pos hltR,
        deriv_bump_norm_sq_div_eq_zero_of_lt hR_pos hltR]
    · have hne : x ≠ y := fun h ↦ hball (h ▸ mem_ball_self hε)
      have hDu_eq : fderivWithin ℝ u (closedUpperHalfSpace d) =ᶠ[𝓝 y] fderiv ℝ u := by
        filter_upwards [isOpen_upperHalfSpace.mem_nhds hy_uhs] with y' hy'
        exact fderivWithin_of_mem_nhds (mem_of_superset (isOpen_upperHalfSpace.mem_nhds hy')
          upperHalfSpace_subset_closedUpperHalfSpace)
      have hDK_eq : greenKernelDeriv β x =ᶠ[𝓝 y] fderiv ℝ (fun y' ↦ greenKernelK β x y') := by
        filter_upwards
          [(isOpen_upperHalfSpace.sdiff isClosed_singleton).mem_nhds ⟨hy_uhs, hne.symm⟩]
          with y' hy'
        exact (hasFDerivAt_greenKernelK hβ hx hy'.1 (Ne.symm hy'.2)).fderiv.symm
      have hd_yd := (hasFDerivAt_lastIdx_rpow (β := β) hy_uhs).differentiableAt
      have hd_χ := (hasFDerivAt_excisionCutoff (x := x) (ε := ε) y).differentiableAt
      have hd_η := (hasFDerivAt_radialCutoff (R := R) y).differentiableAt
      have hd_K := (hasFDerivAt_greenKernelK hβ hx hy_uhs hne).differentiableAt
      have hd_u := (hu_c2.contDiffAt (mem_of_superset (isOpen_upperHalfSpace.mem_nhds hy_uhs)
        upperHalfSpace_subset_closedUpperHalfSpace)).differentiableAt (by norm_num)
      have hd_Du := differentiableAt_fderiv_of_contDiffOn_two hu_c2 hy_uhs
      have hd_Dη : DifferentiableAt ℝ (fderiv ℝ η) y :=
        ((hη_c2.contDiffAt (x := y)).fderiv_right (m := 1) (by norm_num)).differentiableAt
          one_ne_zero
      have hd_DK := differentiableAt_fderiv_greenKernelK hβ hx hy_uhs hne
      let W : Fin d → EuclideanSpace ℝ (Fin d) → ℝ := fun i y' ↦
        η y' * greenKernelK β x y' * fderiv ℝ u y' (e i) -
          u y' * (fderiv ℝ η y' (e i) * greenKernelK β x y' +
            η y' * fderiv ℝ (fun z ↦ greenKernelK β x z) y' (e i))
      have hVi_eq : ∀ i, V i =ᶠ[𝓝 y] fun y' ↦ (y' (lastIdx d) ^ β * χ y') * W i y' := fun i ↦ by
        filter_upwards [hDu_eq, hDK_eq] with y' h1 h2; simp [V, W, h1, h2]
      have hd_eval : ∀ i, DifferentiableAt ℝ (fun y' ↦ fderiv ℝ u y' (e i)) y ∧
          DifferentiableAt ℝ (fun y' ↦ fderiv ℝ η y' (e i)) y ∧
          DifferentiableAt ℝ (fun y' ↦ fderiv ℝ (fun z ↦ greenKernelK β x z) y' (e i)) y :=
        fun i ↦ ⟨(ContinuousLinearMap.apply ℝ ℝ (e i)).differentiableAt.comp y hd_Du,
          (ContinuousLinearMap.apply ℝ ℝ (e i)).differentiableAt.comp y hd_Dη,
          (ContinuousLinearMap.apply ℝ ℝ (e i)).differentiableAt.comp y hd_DK⟩
      have hd_W : ∀ i, DifferentiableAt ℝ (W i) y := fun i ↦ by
        obtain ⟨h1, h2, h3⟩ := hd_eval i
        exact ((hd_η.mul hd_K).mul h1).sub (hd_u.mul ((h2.mul hd_K).add (hd_η.mul h3)))
      refine ⟨fun i ↦ ((hd_yd.mul hd_χ).mul (hd_W i)).congr_of_eventuallyEq (hVi_eq i), ?_⟩
      have hterm : ∀ i, fderiv ℝ (V i) y (e i) =
          (if i = lastIdx d then β * y (lastIdx d) ^ (β - 1) else 0) * χ y * W i y +
          y (lastIdx d) ^ β * fderiv ℝ χ y (e i) * W i y +
          y (lastIdx d) ^ β * χ y * fderiv ℝ (W i) y (e i) := fun i ↦ by
        have hmul := ((hd_yd.hasFDerivAt.mul hd_χ.hasFDerivAt).mul (hd_W i).hasFDerivAt).fderiv
        rw [(hVi_eq i).fderiv_eq, show (fun y' ↦ y' (lastIdx d) ^ β * χ y' * W i y') =
            ((fun y' ↦ y' (lastIdx d) ^ β) * excisionCutoff x ε * W i) from rfl, hmul]
        have hyd_i : fderiv ℝ (fun y' : EuclideanSpace ℝ (Fin d) ↦ y' (lastIdx d) ^ β) y (e i) =
            if i = lastIdx d then β * y (lastIdx d) ^ (β - 1) else 0 := by
          rw [(hasFDerivAt_lastIdx_rpow hy_uhs).fderiv]
          simp only [smul_apply, smul_eq_mul, innerSL_apply_apply, e,
            EuclideanSpace.inner_single_left, EuclideanSpace.single]
          split_ifs with h <;> simp [h]
        simp only [add_apply, smul_apply, smul_eq_mul, Pi.mul_apply, hyd_i]; dsimp only [χ]; ring
      have hWi_deriv : ∀ i, fderiv ℝ (W i) y (e i) =
          η y * greenKernelK β x y * fderiv ℝ (fun y' ↦ fderiv ℝ u y' (e i)) y (e i) -
          u y * (fderiv ℝ (fun y' ↦ fderiv ℝ η y' (e i)) y (e i) * greenKernelK β x y +
            2 * fderiv ℝ η y (e i) * fderiv ℝ (fun z ↦ greenKernelK β x z) y (e i) +
            η y * fderiv ℝ (fun y' ↦ fderiv ℝ (fun z ↦ greenKernelK β x z) y' (e i)) y (e i)) :=
        fun i ↦ by
          obtain ⟨h1, h2, h3⟩ := hd_eval i
          have hW_f := (((hd_η.hasFDerivAt.mul hd_K.hasFDerivAt).mul h1.hasFDerivAt).sub
            (hd_u.hasFDerivAt.mul ((h2.hasFDerivAt.mul hd_K.hasFDerivAt).add
              (hd_η.hasFDerivAt.mul h3.hasFDerivAt)))).fderiv
          rw [show W i = ((η * fun y' ↦ greenKernelK β x y') * fun y' ↦ fderiv ℝ u y' (e i)) -
              (u * (((fun y' ↦ fderiv ℝ η y' (e i)) * fun y' ↦ greenKernelK β x y') +
                (η * fun y' ↦ fderiv ℝ (fun z ↦ greenKernelK β x z) y' (e i)))) from rfl, hW_f]
          simp only [sub_apply, add_apply, smul_apply, smul_eq_mul, Pi.mul_apply, Pi.add_apply]
          dsimp only [η]; ring
      simp_rw [hterm, Finset.sum_add_distrib]
      have hS1 : (∑ i, (if i = lastIdx d then β * y (lastIdx d) ^ (β - 1) else 0) * χ y * W i y) =
          y (lastIdx d) ^ β * χ y * (β / y (lastIdx d) * W (lastIdx d) y) := by
        rw [Finset.sum_eq_single (lastIdx d) (fun _ _ hi ↦ by simp [hi])
          (fun h ↦ (h (Finset.mem_univ _)).elim)]
        simp only [↓reduceIte, Real.rpow_sub hyd, Real.rpow_one]; ring
      have hS3 : (∑ i, y (lastIdx d) ^ β * χ y * fderiv ℝ (W i) y (e i)) =
          y (lastIdx d) ^ β * χ y * (η y * greenKernelK β x y * Laplacian.laplacian u y -
            u y * (Laplacian.laplacian η y * greenKernelK β x y +
              2 * (2 / R ^ 2 * deriv bumpOneFour (‖y‖ ^ 2 / R ^ 2) *
                fderiv ℝ (fun z ↦ greenKernelK β x z) y y) +
              η y * Laplacian.laplacian (fun z ↦ greenKernelK β x z) y)) := by
        rw [← Finset.mul_sum]; congr 1
        simp_rw [hWi_deriv, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
          ← Finset.sum_mul, ← Finset.mul_sum]
        rw [← laplacian_eq_sum_single hd_Du, ← laplacian_eq_sum_single hd_Dη,
          ← laplacian_eq_sum_single hd_DK]
        congr 3
        rw [show (∑ i, 2 * fderiv ℝ η y (e i) * fderiv ℝ (fun z ↦ greenKernelK β x z) y (e i)) =
            2 * ∑ i, fderiv ℝ η y (e i) * fderiv ℝ (fun z ↦ greenKernelK β x z) y (e i) by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
          sum_fderiv_radialCutoff_mul_single]
      have hS13 : (∑ i, (if i = lastIdx d then β * y (lastIdx d) ^ (β - 1) else 0) * χ y * W i y) +
          (∑ i, y (lastIdx d) ^ β * χ y * fderiv ℝ (W i) y (e i)) = -A_t y - C_t y := by
        rw [hS1, hS3]
        have hu_eq := hu_pde y hy_uhs
        have hK_eq := laplacian_add_anisotropic_greenKernelK hβ hx hy_uhs hne
        have hDη_d : β / y (lastIdx d) * fderiv ℝ η y (e (lastIdx d)) =
            2 * β / R ^ 2 * deriv bumpOneFour (‖y‖ ^ 2 / R ^ 2) := by
          rw [fderiv_radialCutoff_apply_single]; field_simp [hyd.ne']
        have hDK_y := (hasFDerivAt_greenKernelK hβ hx hy_uhs hne).fderiv
        have hχ_C : χ y * C_t y = C_t y := by
          by_cases hyR : ‖y‖ < R
          · simp [C_t, η, laplacian_radialCutoff_eq_zero_of_lt hR_pos hyR,
              deriv_bump_norm_sq_div_eq_zero_of_lt hR_pos hyR]
          · have h2ε_le : 2 * ε ≤ ‖y - x‖ := by
              have htri : ‖y‖ ≤ ‖y - x‖ + ‖x‖ := by
                simpa [sub_add_cancel] using norm_add_le (y - x) x
              linarith [not_lt.mp hyR]
            dsimp only [χ]; rw [excisionCutoff_eq_one_of_two_mul_le hε h2ε_le, one_mul]
        rw [← hχ_C]; dsimp only [A_t, C_t, W]
        have hu_r :
            Laplacian.laplacian u y =
              -F y - β / y (lastIdx d) * fderiv ℝ u y (e (lastIdx d)) :=
          by linarith
        have hK_r : Laplacian.laplacian (fun z ↦ greenKernelK β x z) y =
            -(β / y (lastIdx d) * fderiv ℝ (fun z ↦ greenKernelK β x z) y (e (lastIdx d))) := by
          linarith
        rw [hu_r, hK_r, hDK_y]
        have hDη_r : fderiv ℝ η y (e (lastIdx d)) =
            y (lastIdx d) / β * (2 * β / R ^ 2 * deriv bumpOneFour (‖y‖ ^ 2 / R ^ 2)) := by
          rw [← hDη_d]; field_simp [hyd.ne', hβ.ne']
        rw [hDη_r]; field_simp [hyd.ne', hβ.ne']; ring
      have hS2 : (∑ i, y (lastIdx d) ^ β * fderiv ℝ χ y (e i) * W i y) = B1_t y - B2_t y := by
        by_cases h2ε_lt : 2 * ε < ‖y - x‖
        · have hψ0 := deriv_bump_norm_sq_div_eq_zero_of_gt hε h2ε_lt
          have hDχ0 : ∀ i, fderiv ℝ χ y (e i) = 0 := fun i ↦ by
            rw [(hasFDerivAt_excisionCutoff y).fderiv]; simp [hψ0]
          simp [hDχ0, B1_t, B2_t, hψ0]
        · have hyR : ‖y‖ < R := by
            have htri : ‖y‖ ≤ ‖y - x‖ + ‖x‖ := by
              simpa [sub_add_cancel] using norm_add_le (y - x) x
            linarith [not_lt.mp h2ε_lt]
          have hη1 : η y = 1 := radialCutoff_eq_one_of_norm_le hR_pos hyR.le
          have hDη0 : ∀ i, fderiv ℝ η y (e i) = 0 := fun i ↦ by
            rw [fderiv_radialCutoff_apply_single, deriv_bump_norm_sq_div_eq_zero_of_lt hR_pos hyR]
            ring
          simp_rw [show ∀ i, W i y = greenKernelK β x y * fderiv ℝ u y (e i) -
              u y * fderiv ℝ (fun z ↦ greenKernelK β x z) y (e i) from fun i ↦ by
            simp [W, hη1, hDη0], mul_sub, Finset.sum_sub_distrib]
          have hT1 : (∑ i, y (lastIdx d) ^ β * fderiv ℝ χ y (e i) *
                (greenKernelK β x y * fderiv ℝ u y (e i))) = B1_t y := by
            rw [show (∑ i, y (lastIdx d) ^ β * fderiv ℝ χ y (e i) *
                  (greenKernelK β x y * fderiv ℝ u y (e i))) =
                y (lastIdx d) ^ β * greenKernelK β x y *
                  ∑ i, fderiv ℝ χ y (e i) * fderiv ℝ u y (e i)
              by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
              sum_fderiv_excisionCutoff_mul_single]
            dsimp only [B1_t]
            rw [fderivWithin_of_mem_nhds (mem_of_superset (isOpen_upperHalfSpace.mem_nhds hy_uhs)
              upperHalfSpace_subset_closedUpperHalfSpace)]
          have hT2 : (∑ i, y (lastIdx d) ^ β * fderiv ℝ χ y (e i) *
                (u y * fderiv ℝ (fun z ↦ greenKernelK β x z) y (e i))) = B2_t y := by
            rw [show (∑ i, y (lastIdx d) ^ β * fderiv ℝ χ y (e i) *
                  (u y * fderiv ℝ (fun z ↦ greenKernelK β x z) y (e i))) =
                y (lastIdx d) ^ β * u y *
                  ∑ i, fderiv ℝ χ y (e i) * fderiv ℝ (fun z ↦ greenKernelK β x z) y (e i) by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
              sum_fderiv_excisionCutoff_mul_single,
              (hasFDerivAt_greenKernelK hβ hx hy_uhs hne).fderiv]
          rw [hT1, hT2]
      dsimp only [divV]; linarith
  have hbox_ae := openUpperBox_ae_eq_upperBox (d := d) (3 * R)
  have hdiv_int : IntegrableOn divV (upperBox (3 * R)) volume :=
    (((hA_cont.neg.sub hC_cont).add hB1_cont).sub hB2_cont).integrableOn_compact
      (isCompact_upperBox (3 * R))
  have hsum_int : IntegrableOn (fun y ↦ ∑ i, fderiv ℝ (V i) y (e i)) (upperBox (3 * R)) volume := by
    rw [← integrableOn_congr_set_ae hbox_ae]
    exact (hdiv_int.congr_set_ae hbox_ae).congr_fun (fun y hy ↦ (hV_diff y hy).2.symm)
      (measurableSet_openUpperBox (3 * R))
  have hface : ∀ {y : EuclideanSpace ℝ (Fin d)} (i : Fin d), 3 * R ≤ |y i| → V i y = 0 :=
    fun {y} i hyi ↦ by
      have hnorm : 2 * R < ‖y‖ :=
        lt_of_lt_of_le (by linarith) (hyi.trans (by simpa using PiLp.norm_apply_le y i))
      have hDη0 : fderiv ℝ η y (e i) = 0 := by
        rw [fderiv_radialCutoff_apply_single, deriv_bump_norm_sq_div_eq_zero_of_gt hR_pos hnorm]
        ring
      simp [V, η, radialCutoff_eq_zero_of_two_mul_le hR_pos hnorm.le, hDη0]
  have hbox_zero : (∫ y in upperBox (3 * R), divV y) = 0 := by
    have h0 := integral_sum_fderiv_eq_zero_of_box h3R_pos hV_cont
      (fun y hy i ↦ ((hV_diff y hy).1 i).hasFDerivAt) hsum_int
      (fun y _ hy0 ↦ by simp [V, hy0, Real.zero_rpow hβ.ne'])
      (fun y _ hyR ↦ hface (lastIdx d) (by rw [hyR, abs_of_pos h3R_pos]))
      (fun y _ i _ hs ↦ hface i (hs.elim (fun h ↦ by rw [h, abs_of_pos h3R_pos])
        (fun h ↦ by rw [h, abs_neg, abs_of_pos h3R_pos])))
    rw [← setIntegral_congr_set hbox_ae,
      setIntegral_congr_fun (measurableSet_openUpperBox (3 * R)) (fun y hy ↦ (hV_diff y hy).2),
      setIntegral_congr_set hbox_ae] at h0
    exact h0
  have hsupp_UHS : ∀ (g : EuclideanSpace ℝ (Fin d) → ℝ),
      (∀ y ∈ upperHalfSpace d, 2 * R < ‖y‖ → g y = 0) →
      (∫ y in upperHalfSpace d, g y) = ∫ y in upperBox (3 * R), g y := fun g hg_zero ↦ by
    rw [← setIntegral_congr_set hbox_ae]
    refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
      isOpen_upperHalfSpace.measurableSet.nullMeasurableSet openUpperBox_subset_upperHalfSpace
      (Eventually.of_forall fun y ⟨hy_uhs, hy_not⟩ ↦ ?_)
    by_cases h2R : 2 * R < ‖y‖
    · exact hg_zero y hy_uhs h2R
    · exfalso; apply hy_not; intro i
      rcases abs_le.mp ((by simpa using PiLp.norm_apply_le y i : |y i| ≤ ‖y‖).trans
        (not_lt.mp h2R)) with ⟨hlo, hhi⟩
      dsimp only [boxLo, boxHi]; refine ⟨?_, by linarith⟩
      split_ifs with h
      · subst h; exact mem_upperHalfSpace_iff.mp hy_uhs
      · linarith
  have hA_eq := hsupp_UHS A_t fun y _ hy ↦ by
    simp [A_t, η, radialCutoff_eq_zero_of_two_mul_le hR_pos hy.le]
  have hB1_eq := hsupp_UHS B1_t fun y _ hy ↦ by
    have htri : ‖y‖ ≤ ‖y - x‖ + ‖x‖ := by simpa [sub_add_cancel] using norm_add_le (y - x) x
    simp [B1_t, deriv_bump_norm_sq_div_eq_zero_of_gt hε (by linarith)]
  have hB2_eq := hsupp_UHS B2_t fun y _ hy ↦ by
    have htri : ‖y‖ ≤ ‖y - x‖ + ‖x‖ := by simpa [sub_add_cancel] using norm_add_le (y - x) x
    simp [B2_t, deriv_bump_norm_sq_div_eq_zero_of_gt hε (by linarith)]
  have hC_eq := hsupp_UHS C_t fun y _ hy ↦ by
    simp [C_t, η, laplacian_radialCutoff_eq_zero_of_gt hR_pos hy,
      deriv_bump_norm_sq_div_eq_zero_of_gt hR_pos hy]
  have hAi := hA_cont.integrableOn_compact (μ := volume) (isCompact_upperBox (3 * R))
  have hB1i := hB1_cont.integrableOn_compact (μ := volume) (isCompact_upperBox (3 * R))
  have hB2i := hB2_cont.integrableOn_compact (μ := volume) (isCompact_upperBox (3 * R))
  have hCi := hC_cont.integrableOn_compact (μ := volume) (isCompact_upperBox (3 * R))
  have hsplit : (∫ y in upperBox (3 * R), divV y) =
      -(∫ y in upperBox (3 * R), A_t y) - (∫ y in upperBox (3 * R), C_t y) +
      (∫ y in upperBox (3 * R), B1_t y) - (∫ y in upperBox (3 * R), B2_t y) := by
    dsimp only [divV]
    rw [integral_sub (f := fun y ↦ -A_t y - C_t y + B1_t y) (g := B2_t)
        ((hAi.neg.sub hCi).add hB1i) hB2i,
      integral_add (f := fun y ↦ -A_t y - C_t y) (g := B1_t) (hAi.neg.sub hCi) hB1i,
      integral_sub (f := fun y ↦ -A_t y) (g := C_t) hAi.neg hCi, integral_neg]
  rw [hsplit] at hbox_zero
  change (∫ y in upperHalfSpace d, A_t y) = (∫ y in upperHalfSpace d, B1_t y) -
    (∫ y in upperHalfSpace d, B2_t y) - (∫ y in upperHalfSpace d, C_t y)
  rw [hA_eq, hB1_eq, hB2_eq, hC_eq]; linarith


end Papers.arxiv_2107_03902

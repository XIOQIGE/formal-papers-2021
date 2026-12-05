/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Klibanov, Loc H. Nguyen, Hung V.
   Tran, "Numerical viscosity solutions to Hamilton-Jacobi equations via a Carleman estimate and
   the convexification method", arXiv:2104.05870, https://arxiv.org/abs/2104.05870, DOI:
   https://doi.org/10.1016/j.jcp.2021.110828. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import «Papers».arxiv_2104_05870.DomainAndViscosity

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Carleman Estimate on Hypercubes

Formalization of Section 3 (Theorem 3.1, `\label{thm Car est}`) of Klibanov, Nguyen, and Tran
(`arXiv:2104.05870`), establishing a global $L^2$ Carleman estimate for the Laplacian on
$\Omega = (-R, R)^d$ with weight $e^{2 \lambda ((z + r)/b)^\beta}$ ($z = x_{d-1}$) for functions
$u \in C^2(\overline{\Omega})$ vanishing on $\partial\Omega$ with $u_z = 0$ on $\Gamma^+$.

## Main declarations

* `Papers.«arxiv-2104.05870».carlemanWeight`, `Papers.«arxiv-2104.05870».carlemanWeight_apply`,
  `Papers.«arxiv-2104.05870».carlemanWeight_pos`: the Carleman weight
  $e^{2\lambda ((x_{d-1} + r)/b)^\beta}$ and its positivity.
* `Papers.«arxiv-2104.05870».carleman_estimate`: Theorem 3.1 (`\label{thm Car est}`).

## Source correspondence

Corresponds to Section 3 of `paper-revision-no_color.tex`
(`arXiv:2104.05870`): Eq. (3.2)–(3.5) (`\label{3.3}`–`\label{I2}`), Eq. (3.6) (`\label{3.6}`),
Eq. (3.7)–(3.9) (`\label{3.7}`–`\label{3.9}`), Eq. (3.10) (`\label{3.12}`), and Eq. (3.11)–(3.13)
(`\label{3.1222}`–`\label{3.14}`).
-/

public section

noncomputable section

open InnerProductSpace Laplacian MeasureTheory Metric Set Topology
open scoped Gradient

namespace Papers.arxiv_2104_05870

/-! ### Section 3: The Carleman Weight Function -/

/-- The Carleman weight function $e^{2 \lambda ((z + r)/b)^\beta}$ with $z = x_{d-1}$. -/
@[expose] def carlemanWeight (d : ℕ) [NeZero d] (lam beta r b : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp (2 * lam * ((x (zIdx d) + r) / b) ^ beta)

@[simp]
theorem carlemanWeight_apply (d : ℕ) [NeZero d] (lam beta r b : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    carlemanWeight d lam beta r b x = Real.exp (2 * lam * ((x (zIdx d) + r) / b) ^ beta) :=
  rfl

theorem carlemanWeight_pos (d : ℕ) [NeZero d] (lam beta r b : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    0 < carlemanWeight d lam beta r b x := Real.exp_pos _

private abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### Within-Closure Partial Derivatives and 1D Slice Calculus -/

section SliceCalculus

private def partialWithin (d : ℕ) (R : ℝ) (f : Vec d → ℝ) (i : Fin d) (x : Vec d) : ℝ :=
  fderivWithin ℝ f (cubeClosed d R) x (EuclideanSpace.single i 1)
private def partial2Within (d : ℕ) (R : ℝ) (f : Vec d → ℝ) (i j : Fin d) (x : Vec d) : ℝ :=
  partialWithin d R (partialWithin d R f j) i x
private def coordUpd {d : ℕ} (y : Vec d) (i : Fin d) (t : ℝ) : Vec d :=
  y + (t - y i) • EuclideanSpace.single i 1
private lemma coordUpd_apply_self {d : ℕ} (y : Vec d) (i : Fin d) (t : ℝ) :
    coordUpd y i t i = t := by simp [coordUpd]
private lemma coordUpd_apply_ne {d : ℕ} (y : Vec d) {i j : Fin d} (hij : j ≠ i) (t : ℝ) :
    coordUpd y i t j = y j := by simp [coordUpd, hij]
private lemma coordUpd_mem_cubeClosed {d : ℕ} {R : ℝ} {y : Vec d} (hy : y ∈ cubeClosed d R)
    (i : Fin d) {t : ℝ} (ht : t ∈ Icc (-R) R) : coordUpd y i t ∈ cubeClosed d R := fun j ↦ by
  by_cases hji : j = i
  · subst hji; simpa [coordUpd_apply_self] using ht
  · rw [coordUpd_apply_ne y hji]; exact hy j
private lemma coordUpd_endpoints_mem_frontier {d : ℕ} {R : ℝ} (hR : 0 < R) {y : Vec d}
    (hy : y ∈ cubeClosed d R) (i : Fin d) :
    coordUpd y i R ∈ frontier (cubeOpen d R : Set (Vec d)) ∧
      coordUpd y i (-R) ∈ frontier (cubeOpen d R : Set (Vec d)) := by
  rw [frontier_cubeOpen_eq d hR]
  refine ⟨⟨coordUpd_mem_cubeClosed hy i (right_mem_Icc.2 (by linarith)), fun ho ↦ ?_⟩,
    ⟨coordUpd_mem_cubeClosed hy i (left_mem_Icc.2 (by linarith)), fun ho ↦ ?_⟩⟩
  · linarith [(ho i).2, coordUpd_apply_self y i R]
  · linarith [(ho i).1, coordUpd_apply_self y i (-R)]
private lemma hasDerivAt_coordUpd {d : ℕ} (y : Vec d) (i : Fin d) (t : ℝ) :
    HasDerivAt (coordUpd y i) (EuclideanSpace.single i 1) t := by
  have h2 := ((hasDerivAt_id t).sub_const (y i)).smul_const (EuclideanSpace.single i (1 : ℝ))
  rw [one_smul] at h2; exact h2.const_add y
private lemma continuousOn_partialWithin {d : ℕ} {R : ℝ} (hR : 0 < R) {f : Vec d → ℝ}
    (hf : ContDiffOn ℝ 1 f (cubeClosed d R)) (i : Fin d) :
    ContinuousOn (partialWithin d R f i) (cubeClosed d R) :=
  (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).continuous.comp_continuousOn
    (hf.continuousOn_fderivWithin (uniqueDiffOn_cubeClosed d hR) le_rfl)
private lemma contDiffOn_one_partialWithin {d : ℕ} {R : ℝ} (hR : 0 < R) {f : Vec d → ℝ}
    (hf : ContDiffOn ℝ 2 f (cubeClosed d R)) (i : Fin d) :
    ContDiffOn ℝ 1 (partialWithin d R f i) (cubeClosed d R) :=
  (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).contDiff.comp_contDiffOn
    (hf.fderivWithin (uniqueDiffOn_cubeClosed d hR) (by norm_num))
private lemma continuousOn_partial2Within {d : ℕ} {R : ℝ} (hR : 0 < R) {f : Vec d → ℝ}
    (hf : ContDiffOn ℝ 2 f (cubeClosed d R)) (i j : Fin d) :
    ContinuousOn (partial2Within d R f i j) (cubeClosed d R) :=
  continuousOn_partialWithin hR (contDiffOn_one_partialWithin hR hf j) i
private lemma partialWithin_eq_fderiv {d : ℕ} {R : ℝ} {f : Vec d → ℝ} {x : Vec d}
    (hx : x ∈ (cubeOpen d R : Set (Vec d))) (i : Fin d) :
    partialWithin d R f i x = fderiv ℝ f x (EuclideanSpace.single i 1) := by
  rw [partialWithin, fderivWithin_of_mem_nhds
    (Filter.mem_of_superset ((cubeOpen d R).isOpen.mem_nhds hx) (cubeOpen_subset_cubeClosed d R))]
private lemma partial2Within_eq_fderiv {d : ℕ} {R : ℝ} {f : Vec d → ℝ} {x : Vec d}
    (hx : x ∈ (cubeOpen d R : Set (Vec d))) (i j : Fin d) :
    partial2Within d R f i j x =
      fderiv ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.single j 1)) x
        (EuclideanSpace.single i 1) := by
  have hev : partialWithin d R f j =ᶠ[𝓝 x] fun y ↦ fderiv ℝ f y (EuclideanSpace.single j 1) :=
    Filter.eventually_of_mem ((cubeOpen d R).isOpen.mem_nhds hx)
      fun y hy ↦ partialWithin_eq_fderiv hy j
  rw [partial2Within, partialWithin_eq_fderiv hx i, Filter.EventuallyEq.fderiv_eq hev]
private lemma partial2Within_symm {d : ℕ} {R : ℝ} {f : Vec d → ℝ}
    (hf : ContDiffOn ℝ 2 f (cubeClosed d R)) {x : Vec d} (hx : x ∈ (cubeOpen d R : Set (Vec d)))
    (i j : Fin d) : partial2Within d R f i j x = partial2Within d R f j i x := by
  rw [partial2Within_eq_fderiv hx i j, partial2Within_eq_fderiv hx j i]
  have hf_at := hf.contDiffAt (Filter.mem_of_superset ((cubeOpen d R).isOpen.mem_nhds hx)
    (cubeOpen_subset_cubeClosed d R))
  have hdiff_ev : ∀ᶠ y in 𝓝 x, HasFDerivAt f (fderiv ℝ f y) y := (hf_at.eventually
    (by norm_num)).mono fun _ hy ↦ (hy.differentiableAt (by norm_num)).hasFDerivAt
  have hfd_diff := (hf_at.fderiv_right (by norm_num)).differentiableAt one_ne_zero
  have happ : ∀ (w v : Vec d),
      fderiv ℝ (fun y ↦ fderiv ℝ f y w) x v = fderiv ℝ (fderiv ℝ f) x v w := fun w v ↦
    congrArg (fun L ↦ L v)
      ((ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp x hfd_diff.hasFDerivAt).fderiv
  rw [happ, happ]
  exact second_derivative_symmetric_of_eventually_of_real hdiff_ev hfd_diff.hasFDerivAt _ _

private lemma norm_sq_gradient_eq_sum {d : ℕ} {R : ℝ} {f : Vec d → ℝ} {x : Vec d}
    (hx : x ∈ (cubeOpen d R : Set (Vec d))) :
    ‖gradient f x‖ ^ 2 = ∑ i : Fin d, partialWithin d R f i x ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi : gradient f x i = partialWithin d R f i x := by
    rw [← gradWithin_eq_gradient_of_mem_cubeOpen d R hx]
    have h1 : gradWithin d R f x i = ⟪gradWithin d R f x, EuclideanSpace.single i 1⟫_ℝ := by
      simp [EuclideanSpace.inner_single_right]
    rw [h1, inner_gradWithin_single]; rfl
  rw [Real.norm_eq_abs, sq_abs, hi]

private lemma laplacian_eq_sum {d : ℕ} {R : ℝ} {f : Vec d → ℝ}
    (hf : ContDiffOn ℝ 2 f (cubeClosed d R)) {x : Vec d} (hx : x ∈ (cubeOpen d R : Set (Vec d))) :
    Δ f x = ∑ i : Fin d, partial2Within d R f i i x := by
  have hfd_diff := ((hf.contDiffAt (Filter.mem_of_superset ((cubeOpen d R).isOpen.mem_nhds hx)
    (cubeOpen_subset_cubeClosed d R))).fderiv_right (by norm_num)).differentiableAt one_ne_zero
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin d) ℝ) hfd_diff]
  exact Finset.sum_congr rfl fun i _ ↦ by
    simp [EuclideanSpace.basisFun_apply, partial2Within_eq_fderiv hx i i]

private lemma partialWithin_eq_zero_of_face_zero {d : ℕ} {R s : ℝ} {i j : Fin d}
    {g : Vec d → ℝ} (hg : ContDiffOn ℝ 1 g (cubeClosed d R))
    (hg_face : ∀ y ∈ cubeClosed d R, y j = s → g y = 0)
    {x : Vec d} (hx : x ∈ cubeClosed d R) (hxj : x j = s)
    (hij : i ≠ j) (hxi : x i ∈ Ioo (-R) R) : partialWithin d R g i x = 0 := by
  let δ : ℝ := min (R + x i) (R - x i)
  have hδ : 0 < δ := lt_min (by linarith [hxi.1]) (by linarith [hxi.2])
  let γ : ℝ → Vec d := fun t ↦ x + t • EuclideanSpace.single i 1
  have hγ_mem : ∀ t ∈ Ioo (-δ) δ, γ t ∈ cubeClosed d R ∧ γ t j = s := fun t ht ↦ ⟨fun k ↦ by
    by_cases hki : k = i
    · subst hki; have hγk : γ t k = x k + t := by simp [γ]
      rw [hγk, mem_Icc]; have := min_le_left (R + x k) (R - x k)
      have := min_le_right (R + x k) (R - x k); exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    · rw [show γ t k = x k by simp [γ, Ne.symm hki]]; exact hx k, by
    simp [γ, Ne.symm hij, hxj]⟩
  have hγ_diff : HasDerivAt γ (EuclideanSpace.single i 1) 0 := by
    simpa [γ] using
      ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add x
  have hg_at :
      HasFDerivWithinAt g (fderivWithin ℝ g (cubeClosed d R) x) (cubeClosed d R) (γ 0) := by
    rw [show γ 0 = x by simp [γ]]; exact (hg.differentiableOn one_ne_zero x hx).hasFDerivWithinAt
  have hcomp1 : HasDerivWithinAt (g ∘ γ) (partialWithin d R g i x) (Ioo (-δ) δ) 0 := by
    simpa [partialWithin] using
      hg_at.comp_hasDerivWithinAt (0 : ℝ) hγ_diff.hasDerivWithinAt fun t ht ↦ (hγ_mem t ht).1
  have hcomp0 : HasDerivWithinAt (g ∘ γ) 0 (Ioo (-δ) δ) 0 :=
    (hasDerivWithinAt_const (0 : ℝ) (Ioo (-δ) δ) (0 : ℝ)).congr
      (fun t ht ↦ hg_face (γ t) (hγ_mem t ht).1 (hγ_mem t ht).2) (by simp [γ, hg_face x hx hxj])
  have hnhds0 : Ioo (-δ) δ ∈ 𝓝 (0 : ℝ) := isOpen_Ioo.mem_nhds ⟨neg_lt_zero.2 hδ, hδ⟩
  exact (hcomp1.hasDerivAt hnhds0).unique (hcomp0.hasDerivAt hnhds0)

private lemma hasDerivAt_comp_coordUpd {d : ℕ} {R : ℝ} {g : Vec d → ℝ}
    (hg : ContDiffOn ℝ 1 g (cubeClosed d R)) {y : Vec d} (hy : y ∈ cubeClosed d R)
    (i : Fin d) {t : ℝ} (ht : t ∈ Ioo (-R) R) :
    HasDerivAt (fun s ↦ g (coordUpd y i s)) (partialWithin d R g i (coordUpd y i t)) t :=
  ((hg.differentiableOn one_ne_zero _ (coordUpd_mem_cubeClosed hy i
    (Ioo_subset_Icc_self ht))).hasFDerivWithinAt.comp_hasDerivWithinAt t
    (hasDerivAt_coordUpd y i t).hasDerivWithinAt
    fun _s hs ↦ coordUpd_mem_cubeClosed hy i (Ioo_subset_Icc_self hs)).hasDerivAt
    (isOpen_Ioo.mem_nhds ht)

private lemma continuousOn_comp_coordUpd {d : ℕ} {R : ℝ} {F : Vec d → ℝ}
    (hF : ContinuousOn F (cubeClosed d R)) {y : Vec d} (hy : y ∈ cubeClosed d R) (i : Fin d) :
    ContinuousOn (fun s ↦ F (coordUpd y i s)) (Icc (-R) R) :=
  hF.comp (continuous_const.add ((continuous_id.sub continuous_const).smul
    continuous_const)).continuousOn fun _s hs ↦ coordUpd_mem_cubeClosed hy i hs

private lemma intervalIntegrable_comp_coordUpd {d : ℕ} {R : ℝ} (hR : 0 < R) {F : Vec d → ℝ}
    (hF : ContinuousOn F (cubeClosed d R)) {y : Vec d} (hy : y ∈ cubeClosed d R) (i : Fin d) :
    IntervalIntegrable (fun s ↦ F (coordUpd y i s)) volume (-R) R :=
  (continuousOn_comp_coordUpd hF hy i).intervalIntegrable_of_Icc (by linarith)

private lemma intervalIntegral_partialWithin_eq_sub {d : ℕ} {R : ℝ} (hR : 0 < R) {g : Vec d → ℝ}
    (hg : ContDiffOn ℝ 1 g (cubeClosed d R)) {y : Vec d} (hy : y ∈ cubeClosed d R) (i : Fin d) :
    ∫ t in (-R)..R, partialWithin d R g i (coordUpd y i t) =
      g (coordUpd y i R) - g (coordUpd y i (-R)) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by linarith)
    (continuousOn_comp_coordUpd hg.continuousOn hy i)
    (fun _t ht ↦ hasDerivAt_comp_coordUpd hg hy i ht)
    (intervalIntegrable_comp_coordUpd hR (continuousOn_partialWithin hR hg i) hy i)

private lemma intervalIntegral_mul_partialWithin_add {d : ℕ} {R : ℝ} (hR : 0 < R)
    {f g : Vec d → ℝ} (hf : ContDiffOn ℝ 1 f (cubeClosed d R))
    (hg : ContDiffOn ℝ 1 g (cubeClosed d R)) {y : Vec d} (hy : y ∈ cubeClosed d R) (i : Fin d) :
    ∫ t in (-R)..R, (partialWithin d R f i (coordUpd y i t) * g (coordUpd y i t) +
        f (coordUpd y i t) * partialWithin d R g i (coordUpd y i t)) =
      f (coordUpd y i R) * g (coordUpd y i R) -
        f (coordUpd y i (-R)) * g (coordUpd y i (-R)) := by
  have hfg := hf.mul hg; refine Eq.trans ?_ (intervalIntegral_partialWithin_eq_sub hR hfg hy i)
  refine intervalIntegral.integral_congr_ae ?_
  refine (by rw [ae_iff]; simp : ∀ᵐ t ∂volume, t ≠ R).mono fun t htR htu ↦ ?_
  rw [uIoc_of_le (by linarith)] at htu
  have ht : t ∈ Ioo (-R) R := ⟨htu.1, lt_of_le_of_ne htu.2 htR⟩
  exact ((hasDerivAt_comp_coordUpd hf hy i ht).mul
    (hasDerivAt_comp_coordUpd hg hy i ht)).unique (hasDerivAt_comp_coordUpd hfg hy i ht)

private lemma partialWithin_mul {d : ℕ} {R : ℝ} (hR : 0 < R) {f g : Vec d → ℝ}
    (hf : ContDiffOn ℝ 1 f (cubeClosed d R)) (hg : ContDiffOn ℝ 1 g (cubeClosed d R))
    {x : Vec d} (hx : x ∈ cubeClosed d R) (i : Fin d) :
    partialWithin d R (fun y ↦ f y * g y) i x =
      partialWithin d R f i x * g x + f x * partialWithin d R g i x := by
  have hfg := ((hf.differentiableOn one_ne_zero x hx).hasFDerivWithinAt.mul
    (hg.differentiableOn one_ne_zero x hx).hasFDerivWithinAt).fderivWithin
    (uniqueDiffOn_cubeClosed d hR x hx)
  change (fderivWithin ℝ (f * g) (cubeClosed d R) x) (EuclideanSpace.single i 1) = _
  rw [hfg]; simp only [partialWithin, add_apply, smul_apply, smul_eq_mul]; ring

end SliceCalculus

/-! ### Integration and Fubini Slicing over `cubeOpen d R` -/

section CubeFubini

private lemma integrableOn_cubeOpen_of_continuousOn {d : ℕ} {R : ℝ} {F : Vec d → ℝ}
    (hF : ContinuousOn F (cubeClosed d R)) : IntegrableOn F (cubeOpen d R : Set (Vec d)) volume :=
  (hF.integrableOn_compact (isCompact_cubeClosed d R)).mono_set (cubeOpen_subset_cubeClosed d R)

private lemma integrableOn_finset_sum_cubeOpen {d : ℕ} {R : ℝ} {ι : Type*}
    (s : Finset ι) {f : ι → Vec d → ℝ}
    (hf : ∀ i ∈ s, IntegrableOn (f i) (cubeOpen d R : Set (Vec d)) volume) :
    IntegrableOn (fun x ↦ ∑ i ∈ s, f i x) (cubeOpen d R : Set (Vec d)) volume := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_cubeOpen {d : ℕ} {R : ℝ} {ι : Type*}
    (s : Finset ι) {f : ι → Vec d → ℝ}
    (hf : ∀ i ∈ s, IntegrableOn (f i) (cubeOpen d R : Set (Vec d)) volume) :
    ∫ x in cubeOpen d R, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in cubeOpen d R, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [MeasureTheory.integral_add (hf a (Finset.mem_insert_self a s))
      (integrableOn_finset_sum_cubeOpen s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma setIntegral_cubeOpen_nonneg_of_slice {d : ℕ} [NeZero d] {R : ℝ} (hR : 0 < R)
    {F : Vec d → ℝ} (hF : ContinuousOn F (cubeClosed d R)) (i : Fin d)
    (hslice : ∀ y ∈ (cubeOpen d R : Set (Vec d)), 0 ≤ ∫ t in (-R)..R, F (coordUpd y i t)) :
    0 ≤ ∫ x in cubeOpen d R, F x := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne d)
  let μ : Measure ℝ := volume.restrict (Ioo (-R) R)
  have hμ_fin : IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Ioo]⟩
  let S : Set (Fin (n + 1) → ℝ) := Set.univ.pi (fun _ : Fin (n + 1) ↦ Ioo (-R) R)
  have hpre : WithLp.toLp 2 ⁻¹' (cubeOpen (n + 1) R : Set (Vec (n + 1))) = S := by
    ext w; simp [S, mem_cubeOpen_iff]
  have hemp := (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)).measurableEmbedding
  have hpi_eq : (Measure.pi (fun _ : Fin (n + 1) ↦ (volume : Measure ℝ))).restrict S =
      Measure.pi (fun _ : Fin (n + 1) ↦ μ) :=
    Measure.restrict_pi_pi (μ := fun _ : Fin (n + 1) ↦ (volume : Measure ℝ)) _
  have h1 : ∫ x in cubeOpen (n + 1) R, F x =
      ∫ w : Fin (n + 1) → ℝ, F (WithLp.toLp 2 w) ∂Measure.pi (fun _ : Fin (n + 1) ↦ μ) := by
    rw [← (PiLp.volume_preserving_toLp (Fin (n + 1))).setIntegral_preimage_emb hemp F _, hpre]
    change ∫ w in S, F (WithLp.toLp 2 w)
      ∂(Measure.pi (fun _ : Fin (n + 1) ↦ (volume : Measure ℝ))) = _
    rw [← hpi_eq]
  rw [h1]
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ μ) i
  have hF_int : Integrable (fun p : ℝ × (Fin n → ℝ) ↦ F (WithLp.toLp 2 (e.symm p)))
      (μ.prod (Measure.pi (fun _ : Fin n ↦ μ))) := by
    have hint := integrableOn_cubeOpen_of_continuousOn hF
    rw [← (PiLp.volume_preserving_toLp (Fin (n + 1))).integrableOn_comp_preimage hemp,
      hpre] at hint
    change IntegrableOn (F ∘ WithLp.toLp 2) S
      (Measure.pi (fun _ : Fin (n + 1) ↦ (volume : Measure ℝ))) at hint
    rw [IntegrableOn, hpi_eq] at hint; exact hmp.symm.integrable_comp_of_integrable hint
  rw [← hmp.symm.integral_comp', integral_prod_symm _ hF_int]
  refine integral_nonneg_of_ae (f := fun z' ↦ ∫ t : ℝ, F (WithLp.toLp 2 (e.symm (t, z'))) ∂μ) ?_
  have hae_z : ∀ᵐ z' ∂Measure.pi (fun _ : Fin n ↦ μ),
      z' ∈ Set.univ.pi (fun _ : Fin n ↦ Ioo (-R) R) := by
    rw [ae_iff, ← Measure.restrict_pi_pi (μ := fun _ : Fin n ↦ (volume : Measure ℝ)) _,
      Measure.restrict_apply' (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo),
      show {a : Fin n → ℝ | a ∉ Set.univ.pi (fun _ : Fin n ↦ Ioo (-R) R)} ∩
        Set.univ.pi (fun _ : Fin n ↦ Ioo (-R) R) = ∅ by ext; simp, measure_empty]
  refine hae_z.mono fun z' hz' ↦ ?_; simp only [Pi.zero_apply]
  let y : Vec (n + 1) := WithLp.toLp 2 (i.insertNth 0 z')
  have hy_open : y ∈ (cubeOpen (n + 1) R : Set (Vec (n + 1))) := fun k ↦
    Fin.succAboveCases i (by simpa [y] using (⟨neg_lt_zero.2 hR, hR⟩ : (0 : ℝ) ∈ Ioo (-R) R))
      (fun j ↦ by simpa [y] using hz' j trivial) k
  have h_eq : ∀ t : ℝ, WithLp.toLp 2 (e.symm (t, z')) = coordUpd y i t := fun t ↦ by
    ext k; refine Fin.succAboveCases i ?_ ?_ k <;> simp [e, y, coordUpd, Fin.succAbove_ne]
  simp_rw [h_eq]; rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith : -R ≤ R)]
  exact hslice y hy_open

private lemma setIntegral_cubeOpen_eq_zero_of_slice {d : ℕ} [NeZero d] {R : ℝ} (hR : 0 < R)
    {F : Vec d → ℝ} (hF : ContinuousOn F (cubeClosed d R)) (i : Fin d)
    (hslice : ∀ y ∈ (cubeOpen d R : Set (Vec d)), ∫ t in (-R)..R, F (coordUpd y i t) = 0) :
    ∫ x in cubeOpen d R, F x = 0 :=
  le_antisymm
    (by
      simpa [MeasureTheory.integral_neg] using
        setIntegral_cubeOpen_nonneg_of_slice hR hF.neg i fun y hy ↦ by
          simp [intervalIntegral.integral_neg, hslice y hy])
    (setIntegral_cubeOpen_nonneg_of_slice hR hF i fun y hy ↦ (hslice y hy).ge)

private lemma setIntegral_cubeOpen_eq_of_slice {d : ℕ} [NeZero d] {R : ℝ} (hR : 0 < R)
    {F G : Vec d → ℝ} (hF : ContinuousOn F (cubeClosed d R))
    (hG : ContinuousOn G (cubeClosed d R)) (i : Fin d)
    (hslice : ∀ y ∈ (cubeOpen d R : Set (Vec d)),
      ∫ t in (-R)..R, F (coordUpd y i t) = ∫ t in (-R)..R, G (coordUpd y i t)) :
    ∫ x in cubeOpen d R, F x = ∫ x in cubeOpen d R, G x := by
  have hsub := setIntegral_cubeOpen_eq_zero_of_slice hR (hF.sub hG) i fun y hy ↦ by
    simp only [Pi.sub_apply]
    rw [intervalIntegral.integral_sub
      (intervalIntegrable_comp_coordUpd hR hF (cubeOpen_subset_cubeClosed d R hy) i)
      (intervalIntegrable_comp_coordUpd hR hG (cubeOpen_subset_cubeClosed d R hy) i)]
    linarith [hslice y hy]
  simp only [Pi.sub_apply] at hsub
  rw [MeasureTheory.integral_sub (integrableOn_cubeOpen_of_continuousOn hF)
    (integrableOn_cubeOpen_of_continuousOn hG)] at hsub; linarith

private lemma integral_cubeOpen_mul_partialWithin_eq_neg_of_slice_zero {d : ℕ} [NeZero d]
    {R : ℝ} (hR : 0 < R) {f g : Vec d → ℝ}
    (hf : ContDiffOn ℝ 1 f (cubeClosed d R)) (hg : ContDiffOn ℝ 1 g (cubeClosed d R)) (i : Fin d)
    (hbdry : ∀ y ∈ (cubeOpen d R : Set (Vec d)), f (coordUpd y i R) * g (coordUpd y i R) -
      f (coordUpd y i (-R)) * g (coordUpd y i (-R)) = 0) :
    ∫ x in cubeOpen d R, f x * partialWithin d R g i x =
      ∫ x in cubeOpen d R, -(partialWithin d R f i x * g x) := by
  refine setIntegral_cubeOpen_eq_of_slice hR
    (hf.continuousOn.mul (continuousOn_partialWithin hR hg i))
    ((continuousOn_partialWithin hR hf i).mul hg.continuousOn).neg i fun y hy ↦ ?_
  have hy_cl := cubeOpen_subset_cubeClosed d R hy
  have hibp := intervalIntegral_mul_partialWithin_add hR hf hg hy_cl i
  rw [hbdry y hy] at hibp
  have hadd := intervalIntegral.integral_add
    (intervalIntegrable_comp_coordUpd hR
      ((continuousOn_partialWithin hR hf i).mul hg.continuousOn) hy_cl i)
    (intervalIntegrable_comp_coordUpd hR
      (hf.continuousOn.mul (continuousOn_partialWithin hR hg i)) hy_cl i)
  simp only [Pi.mul_apply] at hadd; rw [intervalIntegral.integral_neg]; linarith

end CubeFubini

/-! ### Carleman Weight Profile and Steps 1–5 of Theorem 3.1 -/

section CarlemanProof

private def psi (lam beta r b z : ℝ) : ℝ := lam * ((z + r) / b) ^ beta
private def psi1 (lam beta r b z : ℝ) : ℝ := lam * beta * b ^ (-beta) * (z + r) ^ (beta - 1)
private def psi2 (lam beta r b z : ℝ) : ℝ :=
  lam * beta * (beta - 1) * b ^ (-beta) * (z + r) ^ (beta - 2)
private def psi3 (lam beta r b z : ℝ) : ℝ :=
  lam * beta * (beta - 1) * (beta - 2) * b ^ (-beta) * (z + r) ^ (beta - 3)
private def phi (lam beta r b z : ℝ) : ℝ := psi1 lam beta r b z ^ 2 - psi2 lam beta r b z
private def phi1 (lam beta r b z : ℝ) : ℝ :=
  2 * psi1 lam beta r b z * psi2 lam beta r b z - psi3 lam beta r b z
private def weightPlus (d : ℕ) [NeZero d] (lam beta r b : ℝ) (x : Vec d) : ℝ :=
  Real.exp (psi lam beta r b (x (zIdx d)))
private def weightMinus (d : ℕ) [NeZero d] (lam beta r b : ℝ) (x : Vec d) : ℝ :=
  Real.exp (-psi lam beta r b (x (zIdx d)))
private def projZCLM (d : ℕ) [NeZero d] : Vec d →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (zIdx d) ∘L (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toContinuousLinearMap

private lemma projZCLM_apply (d : ℕ) [NeZero d] (x : Vec d) : projZCLM d x = x (zIdx d) := rfl

private lemma projZCLM_single (d : ℕ) [NeZero d] (i : Fin d) :
    projZCLM d (EuclideanSpace.single i 1) = if i = zIdx d then 1 else 0 := by
  change (EuclideanSpace.single i (1 : ℝ)) (zIdx d) = _
  rw [EuclideanSpace.single, PiLp.single_apply]
  by_cases h : i = zIdx d <;> simp [h, Ne.symm]

private lemma z_add_r_pos {R r z : ℝ} (hr : R + 1 < r) (hz : z ∈ Icc (-R) R) : 0 < z + r := by
  linarith [hz.1]

private lemma psi1_pos {R beta r b lam z : ℝ} (hbeta : 1 < beta) (hr : R + 1 < r)
    (hb : R + r < b) (hR : 0 < R) (hlam : 0 < lam) (hz : z ∈ Icc (-R) R) :
    0 < psi1 lam beta r b z := by
  have ⟨hb_pos, hzr⟩ : 0 < b ∧ 0 < z + r := ⟨by linarith, z_add_r_pos hr hz⟩
  unfold psi1; positivity

private lemma hasDerivAt_psi {lam beta r b z : ℝ} (hb : 0 < b) (hz : 0 < z + r) :
    HasDerivAt (psi lam beta r b) (psi1 lam beta r b z) z := by
  have hbase : HasDerivAt (fun t : ℝ ↦ lam * b ^ (-beta) * (t + r) ^ beta)
      (psi1 lam beta r b z) z :=
    (((Real.hasDerivAt_rpow_const (p := beta) (Or.inl hz.ne')).comp z
      ((hasDerivAt_id z).add_const r)).const_mul (lam * b ^ (-beta))).congr_deriv
      (by rw [psi1]; ring)
  refine hbase.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioi.mem_nhds (by linarith : -r < z)] with t (ht : -r < t)
  have htr : 0 < t + r := by linarith
  rw [psi, Real.div_rpow htr.le hb.le, Real.rpow_neg hb.le]; ring

private lemma hasDerivAt_psi1 {lam beta r b z : ℝ} (hz : 0 < z + r) :
    HasDerivAt (psi1 lam beta r b) (psi2 lam beta r b z) z := by
  refine (((Real.hasDerivAt_rpow_const (p := beta - 1) (Or.inl hz.ne')).comp z
    ((hasDerivAt_id z).add_const r)).const_mul (lam * beta * b ^ (-beta))).congr_deriv ?_
  rw [psi2, show beta - 1 - 1 = beta - 2 by ring]; ring

private lemma hasDerivAt_psi2 {lam beta r b z : ℝ} (hz : 0 < z + r) :
    HasDerivAt (psi2 lam beta r b) (psi3 lam beta r b z) z := by
  refine (((Real.hasDerivAt_rpow_const (p := beta - 2) (Or.inl hz.ne')).comp z
    ((hasDerivAt_id z).add_const r)).const_mul
      (lam * beta * (beta - 1) * b ^ (-beta))).congr_deriv ?_
  rw [psi3, show beta - 2 - 1 = beta - 3 by ring]; ring

private lemma hasDerivAt_phi {lam beta r b z : ℝ} (hz : 0 < z + r) :
    HasDerivAt (phi lam beta r b) (phi1 lam beta r b z) z :=
  (((hasDerivAt_psi1 (lam := lam) (beta := beta) (r := r) (b := b) hz).pow 2).sub
    (hasDerivAt_psi2 (lam := lam) (beta := beta) (r := r) (b := b) hz)).congr_deriv
    (by rw [phi1, Nat.cast_ofNat]; ring)

private lemma continuousOn_z_add_r_rpow {R r : ℝ} (hr : R + 1 < r) (p : ℝ) :
    ContinuousOn (fun t : ℝ ↦ (t + r) ^ p) (Icc (-R) R) :=
  ((continuous_id.add continuous_const).continuousOn).rpow continuousOn_const
    fun _t ht ↦ Or.inl (z_add_r_pos hr ht).ne'

private lemma continuousOn_comp_zIdx {d : ℕ} [NeZero d] {R : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-R) R)) :
    ContinuousOn (fun x : Vec d ↦ f (x (zIdx d))) (cubeClosed d R) :=
  hf.comp (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) (zIdx d)).continuousOn
    fun _x hx ↦ hx (zIdx d)

private lemma continuousOn_laplacian_sum {d : ℕ} {R : ℝ} (hR : 0 < R) {f : Vec d → ℝ}
    (hf : ContDiffOn ℝ 2 f (cubeClosed d R)) :
    ContinuousOn (fun x ↦ ∑ i : Fin d, partial2Within d R f i i x) (cubeClosed d R) :=
  continuousOn_finsetSum Finset.univ fun i _ ↦ continuousOn_partial2Within hR hf i i

private lemma continuousOn_psi1 {R lam beta r b : ℝ} (hr : R + 1 < r) :
    ContinuousOn (psi1 lam beta r b) (Icc (-R) R) :=
  continuousOn_const.mul (continuousOn_z_add_r_rpow hr (beta - 1))

private lemma continuousOn_psi2 {R lam beta r b : ℝ} (hr : R + 1 < r) :
    ContinuousOn (psi2 lam beta r b) (Icc (-R) R) :=
  continuousOn_const.mul (continuousOn_z_add_r_rpow hr (beta - 2))

private lemma continuousOn_psi3 {R lam beta r b : ℝ} (hr : R + 1 < r) :
    ContinuousOn (psi3 lam beta r b) (Icc (-R) R) :=
  continuousOn_const.mul (continuousOn_z_add_r_rpow hr (beta - 3))

private lemma contDiffOn_psi {R lam beta r b : ℝ} (hR : 0 < R) (hr : R + 1 < r) (hb : R + r < b) :
    ContDiffOn ℝ 2 (psi lam beta r b) (Icc (-R) R) := by
  have hb_pos : 0 < b := by linarith
  have hbase : ContDiffOn ℝ 2 (fun t : ℝ ↦ lam * b ^ (-beta) * (t + r) ^ beta) (Icc (-R) R) :=
    fun t ht ↦ (contDiffAt_const.mul ((Real.contDiffAt_rpow_const_of_ne
      (z_add_r_pos hr ht).ne').comp t (contDiffAt_id.add contDiffAt_const))).contDiffWithinAt
  refine hbase.congr fun t ht ↦ ?_; have htr := z_add_r_pos hr ht
  rw [psi, Real.div_rpow htr.le hb_pos.le, Real.rpow_neg hb_pos.le]; ring

private lemma contDiffOn_weightPlus (d : ℕ) [NeZero d] {R lam beta r b : ℝ}
    (hR : 0 < R) (hr : R + 1 < r) (hb : R + r < b) :
    ContDiffOn ℝ 2 (weightPlus d lam beta r b) (cubeClosed d R) :=
  (Real.contDiff_exp.contDiffOn.comp (contDiffOn_psi hR hr hb)
    (mapsTo_univ _ _)).comp (projZCLM d).contDiff.contDiffOn fun _x hx ↦ hx (zIdx d)

private lemma contDiffOn_weightMinus (d : ℕ) [NeZero d] {R lam beta r b : ℝ}
    (hR : 0 < R) (hr : R + 1 < r) (hb : R + r < b) :
    ContDiffOn ℝ 2 (weightMinus d lam beta r b) (cubeClosed d R) :=
  (Real.contDiff_exp.contDiffOn.comp (contDiffOn_psi hR hr hb).neg
    (mapsTo_univ _ _)).comp (projZCLM d).contDiff.contDiffOn fun _x hx ↦ hx (zIdx d)

private lemma weightPlus_mul_weightPlus (d : ℕ) [NeZero d] (lam beta r b : ℝ) (x : Vec d) :
    weightPlus d lam beta r b x * weightPlus d lam beta r b x =
      carlemanWeight d lam beta r b x := by
  simp only [weightPlus, carlemanWeight, psi, ← Real.exp_add]; congr 1; ring

private lemma weightPlus_mul_weightMinus (d : ℕ) [NeZero d] (lam beta r b : ℝ) (x : Vec d) :
    weightPlus d lam beta r b x * weightMinus d lam beta r b x = 1 := by
  simp only [weightPlus, weightMinus, ← Real.exp_add, add_neg_cancel, Real.exp_zero]

private lemma contDiffOn_carlemanWeight (d : ℕ) [NeZero d] {R lam beta r b : ℝ}
    (hR : 0 < R) (hr : R + 1 < r) (hb : R + r < b) :
    ContDiffOn ℝ 2 (carlemanWeight d lam beta r b) (cubeClosed d R) :=
  ((contDiffOn_weightPlus d hR hr hb).mul (contDiffOn_weightPlus d hR hr hb)).congr
    fun _x _ ↦ (weightPlus_mul_weightPlus d lam beta r b _x).symm

private lemma partialWithin_weightPlus_closed (d : ℕ) [NeZero d] {R lam beta r b : ℝ}
    (hR : 0 < R) (hr : R + 1 < r) (hb : R + r < b) {x : Vec d} (hx : x ∈ cubeClosed d R)
    (i : Fin d) :
    partialWithin d R (weightPlus d lam beta r b) i x =
      if i = zIdx d then psi1 lam beta r b (x (zIdx d)) * weightPlus d lam beta r b x else 0 := by
  let z := zIdx d; have hb_pos : 0 < b := by linarith
  have hzr := z_add_r_pos hr (hx z)
  have hd_inner : HasDerivAt (fun t : ℝ ↦ Real.exp (psi lam beta r b t))
      (psi1 lam beta r b (x z) * weightPlus d lam beta r b x) (x z) :=
    ((hasDerivAt_psi hb_pos hzr).exp).congr_deriv (by rw [weightPlus]; ring)
  have hcomp : HasFDerivWithinAt (weightPlus d lam beta r b)
      ((psi1 lam beta r b (x z) * weightPlus d lam beta r b x) • projZCLM d) (cubeClosed d R) x :=
    ((hd_inner.comp_hasFDerivAt x (projZCLM d).hasFDerivAt :
      HasFDerivAt ((fun t : ℝ ↦ Real.exp (psi lam beta r b t)) ∘ projZCLM d) _ x).congr_fderiv
      (by ext v; simp [projZCLM_apply, mul_comm])).hasFDerivWithinAt
  rw [partialWithin, hcomp.fderivWithin (uniqueDiffOn_cubeClosed d hR x hx),
    smul_apply, projZCLM_single, smul_eq_mul]; split_ifs <;> simp [z]

private lemma partialWithin_weightMinus_open (d : ℕ) [NeZero d] {R lam beta r b : ℝ}
    (hR : 0 < R) (hr : R + 1 < r) (hb : R + r < b) {x : Vec d}
    (hx : x ∈ (cubeOpen d R : Set (Vec d))) (i : Fin d) :
    partialWithin d R (weightMinus d lam beta r b) i x =
      if i = zIdx d then
        -psi1 lam beta r b (x (zIdx d)) * weightMinus d lam beta r b x
      else 0 := by
  let z := zIdx d; have hb_pos : 0 < b := by linarith
  have hzr := z_add_r_pos hr (cubeOpen_subset_cubeClosed d R hx z)
  have hd_inner : HasDerivAt (fun t : ℝ ↦ Real.exp (-psi lam beta r b t))
      (-psi1 lam beta r b (x z) * weightMinus d lam beta r b x) (x z) :=
    (((hasDerivAt_psi (lam := lam) (beta := beta) hb_pos hzr).neg).exp).congr_deriv
      (by dsimp only [weightMinus, Pi.neg_apply]; ring)
  have hfderiv : HasFDerivAt (weightMinus d lam beta r b)
      ((-psi1 lam beta r b (x z) * weightMinus d lam beta r b x) • projZCLM d) x :=
    (hd_inner.comp_hasFDerivAt x (projZCLM d).hasFDerivAt :
      HasFDerivAt ((fun t : ℝ ↦ Real.exp (-psi lam beta r b t)) ∘ projZCLM d) _ x).congr_fderiv
      (by ext v; simp [projZCLM_apply, mul_comm])
  rw [partialWithin_eq_fderiv hx i, hfderiv.fderiv, smul_apply, projZCLM_single, smul_eq_mul]
  split_ifs <;> simp [z]

private lemma laplacian_weightMinus_open (d : ℕ) [NeZero d] {R lam beta r b : ℝ}
    (hR : 0 < R) (hr : R + 1 < r) (hb : R + r < b) {x : Vec d}
    (hx : x ∈ (cubeOpen d R : Set (Vec d))) :
    Δ (weightMinus d lam beta r b) x =
      (psi1 lam beta r b (x (zIdx d)) ^ 2 - psi2 lam beta r b (x (zIdx d))) *
        weightMinus d lam beta r b x := by
  let z := zIdx d; have hb_pos : 0 < b := by linarith
  let f1D : ℝ → ℝ := fun t ↦ Real.exp (-psi lam beta r b t)
  have hx_z := (mem_cubeOpen_iff d R).1 (SetLike.mem_coe.1 hx) z
  have hzr : 0 < x z + r := z_add_r_pos hr (Ioo_subset_Icc_self hx_z)
  have hf1D_c2 : ContDiffAt ℝ 2 f1D (projZCLM d x) := Real.contDiff_exp.contDiffAt.comp _
    ((contDiffOn_psi hR hr hb).contDiffAt (Icc_mem_nhds hx_z.1 hx_z.2)).neg
  change Δ (f1D ∘ projZCLM d) x = _
  rw [ContDiffAt.laplacian_comp hf1D_c2 (projZCLM d).contDiff.contDiffAt, projZCLM_apply]
  have hlap_proj : Δ (projZCLM d : Vec d → ℝ) x = 0 := by
    have hfd0 : fderiv ℝ (fderiv ℝ (⇑(projZCLM d))) x = 0 := by
      rw [show fderiv ℝ (⇑(projZCLM d)) = fun _ ↦ projZCLM d from
        funext fun _ ↦ (projZCLM d).fderiv]; exact congrFun (fderiv_const (projZCLM d)) x
    rw [TauCeti.laplacian_eq_traceL, hfd0, map_zero]
  have hgrad_proj : ‖gradient (projZCLM d : Vec d → ℝ) x‖ ^ 2 = 1 := by
    rw [norm_sq_gradient_eq_sum hx]
    have hterm : ∀ i : Fin d, partialWithin d R (projZCLM d : Vec d → ℝ) i x ^ 2 =
        if i = z then 1 else 0 := fun i ↦ by
      rw [partialWithin_eq_fderiv hx i, (projZCLM d).fderiv, projZCLM_single]; split_ifs <;> simp
    simp [hterm]
  have hd1_fn : deriv f1D =ᶠ[𝓝 (x z)]
      fun t ↦ -psi1 lam beta r b t * Real.exp (-psi lam beta r b t) := by
    filter_upwards [isOpen_Ioi.mem_nhds (by linarith : -r < x z)] with t (ht : -r < t)
    exact ((((hasDerivAt_psi (lam := lam) (beta := beta) hb_pos
      (by linarith : 0 < t + r)).neg).exp).congr_deriv
      (by simp only [Pi.neg_apply]; ring)).deriv
  have hd2_aux : HasDerivAt (fun t ↦ -psi1 lam beta r b t * Real.exp (-psi lam beta r b t))
      ((psi1 lam beta r b (x z) ^ 2 - psi2 lam beta r b (x z)) *
        weightMinus d lam beta r b x) (x z) := by
    have hpb : HasDerivAt (fun t ↦ Real.exp (-psi lam beta r b t))
        (-psi1 lam beta r b (x z) * weightMinus d lam beta r b x) (x z) :=
      (((hasDerivAt_psi (lam := lam) (beta := beta) hb_pos hzr).neg).exp).congr_deriv
        (by dsimp only [weightMinus, Pi.neg_apply]; ring)
    exact (((hasDerivAt_psi1 (lam := lam) (beta := beta) (r := r) (b := b) hzr).neg).mul
      hpb).congr_deriv (by dsimp only [weightMinus, Pi.neg_apply]; ring)
  rw [hlap_proj, hgrad_proj, hd1_fn.deriv_eq, hd2_aux.deriv]; ring

private lemma integrableOn_laplacian_mul {d : ℕ} {R : ℝ} (hR : 0 < R)
    {u f : Vec d → ℝ} (hf_cont : ContinuousOn f (cubeClosed d R))
    (hu : ContDiffOn ℝ 2 u (cubeClosed d R)) :
    IntegrableOn (fun x ↦ f x * Δ u x) (cubeOpen d R : Set (Vec d)) volume :=
  (integrableOn_cubeOpen_of_continuousOn
    (hf_cont.mul (continuousOn_laplacian_sum hR hu))).congr_fun
    (fun x hx ↦ by
      change f x * ∑ i : Fin d, partial2Within d R u i i x = f x * Δ u x
      rw [laplacian_eq_sum hu hx]) (cubeOpen d R).isOpen.measurableSet

private lemma integrableOn_weight_mul_laplacian_sq_div {d : ℕ} [NeZero d] {R lam beta r b : ℝ}
    (hR : 0 < R) (hr : R + 1 < r) (hb : R + r < b)
    {u : Vec d → ℝ} (hu : ContDiffOn ℝ 2 u (cubeClosed d R))
    {g : Vec d → ℝ} (hg_cont : ContinuousOn g (cubeClosed d R))
    (hg_ne : ∀ x ∈ cubeClosed d R, g x ≠ 0) :
    IntegrableOn (fun x ↦ carlemanWeight d lam beta r b x * (Δ u x) ^ 2 / g x)
      (cubeOpen d R : Set (Vec d)) volume := by
  have hw_cont := (contDiffOn_carlemanWeight (lam := lam) (beta := beta) d hR hr hb).continuousOn
  refine (integrableOn_cubeOpen_of_continuousOn
    ((hw_cont.mul ((continuousOn_laplacian_sum hR hu).pow 2)).div hg_cont hg_ne)).congr_fun
    (fun x hx ↦ ?_) (cubeOpen d R).isOpen.measurableSet
  dsimp only [Pi.div_apply, Pi.mul_apply, Pi.pow_apply]; rw [laplacian_eq_sum hu hx]

private lemma integrableOn_laplacian_div_zr (d : ℕ) [NeZero d] {R lam beta r b : ℝ}
    (hR : 0 < R) (hbeta : 1 < beta) (hr : R + 1 < r) (hb : R + r < b)
    {u : Vec d → ℝ} (hu : ContDiffOn ℝ 2 u (cubeClosed d R)) :
    IntegrableOn
      (fun x ↦ carlemanWeight d lam beta r b x * (Δ u x) ^ 2 /
        (beta * b ^ (-beta) * (x (zIdx d) + r) ^ (beta - 1)))
      (cubeOpen d R : Set (Vec d)) volume :=
  integrableOn_weight_mul_laplacian_sq_div hR hr hb hu
    ((continuousOn_const (c := beta * b ^ (-beta))).mul
      (continuousOn_comp_zIdx (d := d) (continuousOn_z_add_r_rpow hr (beta - 1))))
    fun _x hx ↦ by
      have ⟨hb_pos, hbp, hzr⟩ : 0 < b ∧ 0 < beta ∧ 0 < _x (zIdx d) + r :=
        ⟨by linarith, by linarith, z_add_r_pos hr (hx (zIdx d))⟩; positivity

private lemma integrableOn_zr2b_weight_mul_u_sq (d : ℕ) [NeZero d] {R lam beta r b : ℝ}
    (hR : 0 < R) (hr : R + 1 < r) (hb : R + r < b)
    {u : Vec d → ℝ} (hu : ContDiffOn ℝ 2 u (cubeClosed d R)) :
    IntegrableOn
      (fun x ↦ (x (zIdx d) + r) ^ (2 * beta) * carlemanWeight d lam beta r b x * (u x) ^ 2)
      (cubeOpen d R : Set (Vec d)) volume :=
  integrableOn_cubeOpen_of_continuousOn
    (((continuousOn_comp_zIdx (d := d) (continuousOn_z_add_r_rpow hr (2 * beta))).mul
      (contDiffOn_carlemanWeight d hR hr hb).continuousOn).mul (hu.continuousOn.pow 2))

private def vFun (d : ℕ) [NeZero d] (lam beta r b : ℝ) (u : Vec d → ℝ) (x : Vec d) : ℝ :=
  weightPlus d lam beta r b x * u x

private lemma contDiffOn_vFun (d : ℕ) [NeZero d] (lam beta r b : ℝ) {R : ℝ}
    (hR : 0 < R) (hr : R + 1 < r) (hb : R + r < b) {u : Vec d → ℝ}
    (hu : ContDiffOn ℝ 2 u (cubeClosed d R)) :
    ContDiffOn ℝ 2 (vFun d lam beta r b u) (cubeClosed d R) :=
  (contDiffOn_weightPlus d hR hr hb).mul hu

private lemma pointwise_carleman_step1 (d : ℕ) [NeZero d] {R lam beta r b : ℝ}
    (hR : 0 < R) (hr : R + 1 < r) (hb : R + r < b) {u : Vec d → ℝ}
    (hu : ContDiffOn ℝ 2 u (cubeClosed d R)) {x : Vec d} (hx : x ∈ (cubeOpen d R : Set (Vec d))) :
    let v := vFun d lam beta r b u; let z := x (zIdx d);
    -4 * psi1 lam beta r b z * (psi1 lam beta r b z ^ 2 - psi2 lam beta r b z) *
        partialWithin d R v (zIdx d) x * v x -
      4 * psi1 lam beta r b z * partialWithin d R v (zIdx d) x * Δ v x ≤
      carlemanWeight d lam beta r b x * (Δ u x) ^ 2 := by
  intro v z
  have hnhds := Filter.mem_of_superset ((cubeOpen d R).isOpen.mem_nhds hx)
    (cubeOpen_subset_cubeClosed d R)
  have hu_eq : u = fun y ↦ weightMinus d lam beta r b y * v y := by
    ext y; simp only [v, vFun, ← mul_assoc]
    rw [mul_comm (weightMinus _ _ _ _ _ y), weightPlus_mul_weightMinus, one_mul]
  have hlap_u : Δ u x = weightMinus d lam beta r b x *
      ((psi1 lam beta r b z ^ 2 - psi2 lam beta r b z) * v x -
        2 * psi1 lam beta r b z * partialWithin d R v (zIdx d) x + Δ v x) := by
    rw [hu_eq, ContDiffAt.laplacian_fun_mul
      ((contDiffOn_weightMinus (lam := lam) (beta := beta) d hR hr hb).contDiffAt hnhds)
      ((contDiffOn_vFun d lam beta r b hR hr hb hu).contDiffAt hnhds),
      laplacian_weightMinus_open d hR hr hb hx]
    have hinner : ⟪gradient (weightMinus d lam beta r b) x, gradient v x⟫_ℝ =
        -psi1 lam beta r b z * weightMinus d lam beta r b x * partialWithin d R v (zIdx d) x := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]; simp only [star_trivial, dotProduct]
      have hterm : ∀ i : Fin d,
          (gradient v x).ofLp i * (gradient (weightMinus d lam beta r b) x).ofLp i =
            if i = zIdx d then
              -psi1 lam beta r b z * weightMinus d lam beta r b x * partialWithin d R v (zIdx d) x
            else 0 := fun i ↦ by
        have hgc : ∀ g : Vec d → ℝ, (gradient g x).ofLp i = partialWithin d R g i x := fun g ↦ by
          rw [← gradWithin_eq_gradient_of_mem_cubeOpen d R hx]
          have h1 : (gradWithin d R g x).ofLp i =
              ⟪gradWithin d R g x, EuclideanSpace.single i 1⟫_ℝ := by
            simp [EuclideanSpace.inner_single_right]
          rw [h1, inner_gradWithin_single]; rfl
        rw [hgc v, hgc _, partialWithin_weightMinus_open d hR hr hb hx i]
        split_ifs with hiz
        · subst hiz; ring
        · simp
      simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hinner]; ring
  have hwm_sq : carlemanWeight d lam beta r b x * weightMinus d lam beta r b x ^ 2 = 1 := by
    rw [← weightPlus_mul_weightPlus, sq]
    calc _ = (weightPlus d lam beta r b x * weightMinus d lam beta r b x) *
            (weightPlus d lam beta r b x * weightMinus d lam beta r b x) := by ring
      _ = 1 := by rw [weightPlus_mul_weightMinus, mul_one]
  rw [hlap_u, mul_pow, ← mul_assoc, hwm_sq, one_mul]
  set A : ℝ := (psi1 lam beta r b z ^ 2 - psi2 lam beta r b z) * v x
  set B : ℝ := 2 * psi1 lam beta r b z * partialWithin d R v (zIdx d) x
  set C : ℝ := Δ v x
  have halg : -2 * B * A - 2 * B * C ≤ (A - B + C) ^ 2 := by
    nlinarith [sq_nonneg (A + C), sq_nonneg B]
  convert halg using 1; simp only [A, B, C]; ring

private lemma step1_integral_estimate (d : ℕ) [NeZero d] {R lam beta r b : ℝ}
    (hR : 0 < R) (hbeta : 1 < beta) (hr : R + 1 < r) (hb : R + r < b) (hlam : 0 < lam)
    {u : Vec d → ℝ} (hu : ContDiffOn ℝ 2 u (cubeClosed d R)) :
    let v := vFun d lam beta r b u;
    (∫ x in cubeOpen d R,
        -2 * phi lam beta r b (x (zIdx d)) * partialWithin d R v (zIdx d) x * v x) +
      (-2 * ∫ x in cubeOpen d R, partialWithin d R v (zIdx d) x * Δ v x) ≤
      ∫ x in cubeOpen d R,
        carlemanWeight d lam beta r b x * (Δ u x) ^ 2 / (2 * psi1 lam beta r b (x (zIdx d))) := by
  intro v; let z := zIdx d
  have hv_c2 : ContDiffOn ℝ 2 v (cubeClosed d R) := contDiffOn_vFun d lam beta r b hR hr hb hu
  have hp1_cont := continuousOn_psi1 (lam := lam) (beta := beta) (b := b) hr
  have hp2_cont := continuousOn_psi2 (lam := lam) (beta := beta) (b := b) hr
  have hphi_cont := continuousOn_comp_zIdx (d := d) ((hp1_cont.pow 2).sub hp2_cont)
  have hF1_int : IntegrableOn (fun x ↦ -2 * phi lam beta r b (x z) *
      partialWithin d R v z x * v x) (cubeOpen d R : Set (Vec d)) volume :=
    integrableOn_cubeOpen_of_continuousOn
      ((((continuousOn_const (c := (-2 : ℝ))).mul hphi_cont).mul
        (continuousOn_partialWithin hR (hv_c2.of_le (by norm_num)) z)).mul hv_c2.continuousOn)
  have hF2_int : IntegrableOn (fun x ↦ -2 * (partialWithin d R v z x * Δ v x))
      (cubeOpen d R : Set (Vec d)) volume :=
    (integrableOn_laplacian_mul hR ((continuousOn_const (c := (-2 : ℝ))).mul
      (continuousOn_partialWithin hR (hv_c2.of_le (by norm_num)) z)) hv_c2).congr_fun
      (fun x _ ↦ by dsimp only [Pi.mul_apply]; ring) (cubeOpen d R).isOpen.measurableSet
  have hRHS_int : IntegrableOn (fun x ↦
      carlemanWeight d lam beta r b x * (Δ u x) ^ 2 / (2 * psi1 lam beta r b (x z)))
      (cubeOpen d R : Set (Vec d)) volume :=
    integrableOn_weight_mul_laplacian_sq_div hR hr hb hu
      (continuousOn_comp_zIdx (d := d) ((continuousOn_const (c := (2 : ℝ))).mul hp1_cont))
      fun _x hx ↦ by have hp := psi1_pos hbeta hr hb hR hlam (hx z); linarith
  rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_add hF1_int hF2_int]
  refine setIntegral_mono_on (hF1_int.add hF2_int) hRHS_int (cubeOpen d R).isOpen.measurableSet
    fun x hx ↦ ?_
  have hp1_pos : 0 < 2 * psi1 lam beta r b (x z) := by
    have hp := psi1_pos hbeta hr hb hR hlam (cubeOpen_subset_cubeClosed d R hx z); linarith
  have hpt := pointwise_carleman_step1 (lam := lam) (beta := beta) d hR hr hb hu hx
  dsimp only at hpt
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right hpt hp1_pos.le)
  have hp1_ne : psi1 lam beta r b (x (zIdx d)) ≠ 0 := by dsimp only [z] at hp1_pos; linarith
  dsimp only [phi, v, z]; field_simp [hp1_ne]; ring

private lemma step2_I2_nonneg (d : ℕ) [NeZero d] {R lam beta r b : ℝ}
    (hR : 0 < R) (hr : R + 1 < r) (hb : R + r < b)
    {u : Vec d → ℝ} (hu : ContDiffOn ℝ 2 u (cubeClosed d R))
    (hu_bdry : ∀ x ∈ frontier (cubeOpen d R : Set (Vec d)), u x = 0)
    (hu_gammaPlus : ∀ x ∈ gammaPlus d R, partialZWithin d R u x = 0) :
    let v := vFun d lam beta r b u;
    0 ≤ -2 * ∫ x in cubeOpen d R, partialWithin d R v (zIdx d) x * Δ v x := by
  intro v; let z := zIdx d
  have hv_c2 : ContDiffOn ℝ 2 v (cubeClosed d R) := contDiffOn_vFun d lam beta r b hR hr hb hu
  have hv_c1 : ContDiffOn ℝ 1 v (cubeClosed d R) := hv_c2.of_le (by norm_num)
  have hv_bdry : ∀ x ∈ frontier (cubeOpen d R : Set (Vec d)), v x = 0 :=
    fun x hx ↦ by simp [v, vFun, hu_bdry x hx]
  have hv_face_zero : ∀ (j : Fin d) (s : ℝ), s = R ∨ s = -R →
      ∀ y ∈ cubeClosed d R, y j = s → v y = 0 := fun j s hs y hy hyj ↦ by
    apply hv_bdry y; rw [frontier_cubeOpen_eq d hR]
    refine ⟨hy, fun ho ↦ ?_⟩; rcases hs with rfl | rfl <;> linarith [(ho j).1, (ho j).2]
  have hv_partial_zero : ∀ {i j : Fin d} (hij : i ≠ j) {y : Vec d},
      y ∈ (cubeOpen d R : Set (Vec d)) →
      partialWithin d R v i (coordUpd y j R) = 0 ∧
        partialWithin d R v i (coordUpd y j (-R)) = 0 := fun {i j} hij {y} hy ↦ by
    have hy_cl := cubeOpen_subset_cubeClosed d R hy
    have hy_open := (mem_cubeOpen_iff d R).1 (SetLike.mem_coe.1 hy)
    exact ⟨partialWithin_eq_zero_of_face_zero hv_c1 (hv_face_zero j R (Or.inl rfl))
        (coordUpd_mem_cubeClosed hy_cl j (right_mem_Icc.2 (by linarith)))
        (coordUpd_apply_self y j R) hij (by rw [coordUpd_apply_ne y hij]; exact hy_open i),
      partialWithin_eq_zero_of_face_zero hv_c1 (hv_face_zero j (-R) (Or.inr rfl))
        (coordUpd_mem_cubeClosed hy_cl j (left_mem_Icc.2 (by linarith)))
        (coordUpd_apply_self y j (-R)) hij (by rw [coordUpd_apply_ne y hij]; exact hy_open i)⟩
  have hvz_gammaPlus : ∀ x ∈ gammaPlus d R, partialWithin d R v z x = 0 := fun x hx ↦ by
    have hprod := ((contDiffOn_weightPlus (lam := lam) (beta := beta) d hR hr hb).differentiableOn
      (by norm_num) x hx.1).hasFDerivWithinAt.mul
      (hu.differentiableOn (by norm_num) x hx.1).hasFDerivWithinAt
    change (fderivWithin ℝ (weightPlus d lam beta r b * u) (cubeClosed d R) x)
      (EuclideanSpace.single z 1) = 0
    rw [hprod.fderivWithin (uniqueDiffOn_cubeClosed d hR x hx.1)]
    simp only [add_apply, smul_apply, smul_eq_mul,
      hu_bdry x (gammaPlus_subset_frontier d hR hx), zero_mul, add_zero]
    exact mul_eq_zero_of_right _ (hu_gammaPlus x hx)
  have hsum_eq : ∫ x in cubeOpen d R, partialWithin d R v z x * Δ v x =
      ∑ i : Fin d, ∫ x in cubeOpen d R, partialWithin d R v z x * partial2Within d R v i i x := by
    rw [setIntegral_congr_fun (cubeOpen d R).isOpen.measurableSet fun x hx ↦
        show partialWithin d R v z x * Δ v x =
            ∑ i : Fin d, partialWithin d R v z x * partial2Within d R v i i x by
          rw [laplacian_eq_sum hv_c2 hx, Finset.mul_sum],
      integral_finset_sum_cubeOpen (Finset.univ : Finset (Fin d))
        (f := fun (i : Fin d) (x : Vec d) ↦ partialWithin d R v z x * partial2Within d R v i i x)
        fun i _ ↦ integrableOn_cubeOpen_of_continuousOn
          ((continuousOn_partialWithin hR hv_c1 z).mul
            (continuousOn_partial2Within hR hv_c2 i i))]
  rw [hsum_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ z)]
  have hz_term : 0 ≤ -2 * ∫ x in cubeOpen d R,
      partialWithin d R v z x * partial2Within d R v z z x := by
    rw [← MeasureTheory.integral_const_mul]
    refine setIntegral_cubeOpen_nonneg_of_slice hR
      ((continuousOn_const (c := (-2 : ℝ))).mul
        ((continuousOn_partialWithin hR hv_c1 z).mul (continuousOn_partial2Within hR hv_c2 z z)))
      z fun y hy ↦ ?_
    have hy_cl := cubeOpen_subset_cubeClosed d R hy; let pvz := partialWithin d R v z
    have hibp := intervalIntegral_mul_partialWithin_add hR
      (contDiffOn_one_partialWithin hR hv_c2 z) (contDiffOn_one_partialWithin hR hv_c2 z) hy_cl z
    rw [hvz_gammaPlus _ ⟨coordUpd_mem_cubeClosed hy_cl z (right_mem_Icc.2 (by linarith)),
      coordUpd_apply_self y z R⟩] at hibp
    simp only [partial2Within] at *
    have hdoub : ∫ t in (-R)..R, (-2 * (pvz (coordUpd y z t) *
          partialWithin d R pvz z (coordUpd y z t))) =
        -(∫ t in (-R)..R, (partialWithin d R pvz z (coordUpd y z t) * pvz (coordUpd y z t) +
          pvz (coordUpd y z t) * partialWithin d R pvz z (coordUpd y z t))) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun _ _ ↦ by ring
    change ∫ t in (-R)..R, -2 * (pvz (coordUpd y z t) *
        partialWithin d R pvz z (coordUpd y z t)) ≥ 0
    rw [hdoub, hibp]; nlinarith [sq_nonneg (pvz (coordUpd y z (-R)))]
  have horth_zero : ∀ i ∈ Finset.univ.erase z,
      ∫ x in cubeOpen d R, partialWithin d R v z x * partial2Within d R v i i x = 0 :=
    fun i hi ↦ by
      have hiz : i ≠ z := (Finset.mem_erase.1 hi).1
      have hstepA : ∫ x in cubeOpen d R, partialWithin d R v z x * partial2Within d R v i i x =
          -(∫ x in cubeOpen d R, partial2Within d R v z i x * partialWithin d R v i x) := by
        have h0 := integral_cubeOpen_mul_partialWithin_eq_neg_of_slice_zero hR
          (contDiffOn_one_partialWithin hR hv_c2 z) (contDiffOn_one_partialWithin hR hv_c2 i) i
          fun y hy ↦ by have ⟨hR0, hL0⟩ := hv_partial_zero hiz.symm hy; rw [hR0, hL0]; ring
        rw [MeasureTheory.integral_neg] at h0
        refine h0.trans (congrArg Neg.neg (setIntegral_congr_fun
          (cubeOpen d R).isOpen.measurableSet fun x hx ↦ ?_))
        change partial2Within d R v i z x * partialWithin d R v i x = _
        rw [partial2Within_symm hv_c2 hx i z]
      have hstepC : ∫ x in cubeOpen d R, partial2Within d R v z i x * partialWithin d R v i x =
          -(∫ x in cubeOpen d R, partial2Within d R v z i x * partialWithin d R v i x) := by
        have h0 := integral_cubeOpen_mul_partialWithin_eq_neg_of_slice_zero hR
          (contDiffOn_one_partialWithin hR hv_c2 i) (contDiffOn_one_partialWithin hR hv_c2 i) z
          fun y hy ↦ by have ⟨hR0, hL0⟩ := hv_partial_zero hiz hy; rw [hR0, hL0]; ring
        rw [MeasureTheory.integral_neg] at h0
        have hcomm : ∫ x in cubeOpen d R,
            partialWithin d R v i x * partial2Within d R v z i x =
            ∫ x in cubeOpen d R, partial2Within d R v z i x * partialWithin d R v i x :=
          setIntegral_congr_fun (cubeOpen d R).isOpen.measurableSet fun x _ ↦ mul_comm _ _
        exact hcomm.symm.trans h0
      linarith [hstepA, hstepC]
  rw [Finset.sum_eq_zero horth_zero, add_zero]; linarith [hz_term]

private lemma rpow_ratio_le_one {R beta r b lam z : ℝ} (hbeta : 1 < beta) (hr : R + 1 < r)
    (hb : R + r < b) (hR : 0 < R) (hlam : (b / (r - R)) ^ beta ≤ lam) (hz : z ∈ Icc (-R) R)
    {c : ℝ} (hc_le : c ≤ beta) : (c / (lam * beta)) * (b / (z + r)) ^ beta ≤ 1 := by
  have ⟨hb_pos, hrr_pos⟩ : 0 < b ∧ 0 < r - R := ⟨by linarith, by linarith⟩
  have hzr := z_add_r_pos hr hz
  have hlam_pos : 0 < lam := lt_of_lt_of_le (Real.rpow_pos_of_pos (by positivity) _) hlam
  have h2 : (b / (z + r)) ^ beta ≤ (b / (r - R)) ^ beta := Real.rpow_le_rpow (by positivity)
    (div_le_div_of_nonneg_left hb_pos.le hrr_pos (by linarith [hz.1])) (by linarith)
  have h3 : (1 / lam) * (b / (z + r)) ^ beta ≤ 1 :=
    (mul_le_mul_of_nonneg_left (h2.trans hlam) (by positivity)).trans_eq
      (one_div_mul_cancel hlam_pos.ne')
  rw [show (c / (lam * beta)) * (b / (z + r)) ^ beta =
    (c / beta) * ((1 / lam) * (b / (z + r)) ^ beta) by ring]
  by_cases hc0 : 0 ≤ c
  · exact (mul_le_mul_of_nonneg_left h3 (by positivity)).trans (by
      simpa using (div_le_one (by linarith : 0 < beta)).2 hc_le)
  · exact le_trans (mul_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)) (by positivity)) zero_le_one

private lemma rpow_neg_double_mul {a p : ℝ} (ha : 0 < a) : a ^ (-2 * p) * a ^ p = a ^ (-p) := by
  rw [← Real.rpow_add ha]; congr 1; ring

private lemma rpow_neg_mul_self {a p : ℝ} (ha : 0 < a) : a ^ (-p) * a ^ p = 1 := by
  rw [← Real.rpow_add ha, neg_add_cancel, Real.rpow_zero]

private lemma rpow_neg_sq {a p : ℝ} (ha : 0 < a) : a ^ (-p) * a ^ (-p) = a ^ (-2 * p) := by
  rw [← Real.rpow_add ha]; congr 1; ring

private lemma phi1_lower_bound {R beta r b lam z : ℝ}
    (hbeta : 1 < beta) (hr : R + 1 < r) (hb : R + r < b) (hR : 0 < R)
    (hlam : (b / (r - R)) ^ beta ≤ lam) (hz : z ∈ Icc (-R) R) :
    (R + r) ^ (-3 : ℝ) * lam ^ 2 * beta ^ 2 * (beta - 1) * b ^ (-2 * beta) *
      (z + r) ^ (2 * beta) ≤ phi1 lam beta r b z := by
  have ⟨hb_pos, hrr_pos, hzr⟩ : 0 < b ∧ 0 < r - R ∧ 0 < z + r :=
    ⟨by linarith, by linarith, z_add_r_pos hr hz⟩
  have hlam_pos : 0 < lam := lt_of_lt_of_le (Real.rpow_pos_of_pos (by positivity) _) hlam
  have hdec : phi1 lam beta r b z =
      (lam ^ 2 * beta ^ 2 * (beta - 1) * b ^ (-2 * beta) * (z + r) ^ (2 * beta) *
        (z + r) ^ (-3 : ℝ)) * (2 - ((beta - 2) / (lam * beta)) * (b / (z + r)) ^ beta) := by
    rw [phi1, psi1, psi2, psi3]
    have hz1 : (z + r) ^ (beta - 1) * (z + r) ^ (beta - 2) = (z + r) ^ (2 * beta - 3) := by
      rw [← Real.rpow_add hzr]; congr 1; ring
    have hz2 : (z + r) ^ (2 * beta) * (z + r) ^ (-3 : ℝ) = (z + r) ^ (2 * beta - 3) := by
      rw [← Real.rpow_add hzr]; congr 1
    have hz3 : (z + r) ^ (2 * beta) * (z + r) ^ (-beta) * (z + r) ^ (-3 : ℝ) =
        (z + r) ^ (beta - 3) := by rw [← Real.rpow_add hzr, ← Real.rpow_add hzr]; congr 1; ring
    have hzr_b_ne : (z + r) ^ beta ≠ 0 := (Real.rpow_pos_of_pos hzr beta).ne'
    calc _ = 2 * lam ^ 2 * beta ^ 2 * (beta - 1) * b ^ (-2 * beta) * (z + r) ^ (2 * beta - 3) -
          lam * beta * (beta - 1) * (beta - 2) * b ^ (-beta) * (z + r) ^ (beta - 3) := by
          rw [← rpow_neg_sq hb_pos, ← hz1]; ring
      _ = _ := by
          rw [← hz2, ← hz3, ← rpow_neg_double_mul hb_pos, Real.div_rpow hb_pos.le hzr.le]
          field_simp [hlam_pos.ne', (by linarith : beta ≠ 0), hzr_b_ne]
          linear_combination -(beta - 2) * b ^ beta * rpow_neg_mul_self (p := beta) hzr
  rw [hdec]
  have hbr := rpow_ratio_le_one hbeta hr hb hR hlam hz (by linarith : beta - 2 ≤ beta)
  have hzr3 : (R + r) ^ (-3 : ℝ) ≤ (z + r) ^ (-3 : ℝ) :=
    Real.rpow_le_rpow_of_nonpos hzr (by linarith [hz.2]) (by norm_num)
  have hfac2 : 0 ≤ lam ^ 2 * beta ^ 2 * (beta - 1) * b ^ (-2 * beta) * (z + r) ^ (2 * beta) := by
    have : 0 < beta - 1 := by linarith
    positivity
  calc _ = (lam ^ 2 * beta ^ 2 * (beta - 1) * b ^ (-2 * beta) * (z + r) ^ (2 * beta)) *
          (R + r) ^ (-3 : ℝ) := by ring
    _ ≤ (lam ^ 2 * beta ^ 2 * (beta - 1) * b ^ (-2 * beta) * (z + r) ^ (2 * beta)) *
          (z + r) ^ (-3 : ℝ) := mul_le_mul_of_nonneg_left hzr3 hfac2
    _ ≤ _ := le_mul_of_one_le_right
          (mul_nonneg hfac2 (Real.rpow_nonneg hzr.le (-3 : ℝ))) (by linarith)

private lemma two_psi1_sq_add_psi2_bound {R beta r b lam z : ℝ}
    (hbeta : 1 < beta) (hr : R + 1 < r) (hb : R + r < b) (hR : 0 < R)
    (hlam : (b / (r - R)) ^ beta ≤ lam) (hz : z ∈ Icc (-R) R) :
    2 * psi1 lam beta r b z ^ 2 + psi2 lam beta r b z ≤
      3 * (r - R) ^ (-2 : ℝ) * lam ^ 2 * beta ^ 2 * b ^ (-2 * beta) * (z + r) ^ (2 * beta) := by
  have ⟨hb_pos, hrr_pos⟩ : 0 < b ∧ 0 < r - R := ⟨by linarith, by linarith⟩
  have hzr := z_add_r_pos hr hz
  have hlam_pos : 0 < lam := lt_of_lt_of_le (Real.rpow_pos_of_pos (by positivity) _) hlam
  have hdec : 2 * psi1 lam beta r b z ^ 2 + psi2 lam beta r b z =
      (lam ^ 2 * beta ^ 2 * b ^ (-2 * beta) * (z + r) ^ (2 * beta) * (z + r) ^ (-2 : ℝ)) *
        (2 + ((beta - 1) / (lam * beta)) * (b / (z + r)) ^ beta) := by
    rw [psi1, psi2, sq]
    have hz1 : (z + r) ^ (beta - 1) * (z + r) ^ (beta - 1) = (z + r) ^ (2 * beta - 2) := by
      rw [← Real.rpow_add hzr]; congr 1; ring
    have hz2 : (z + r) ^ (2 * beta) * (z + r) ^ (-2 : ℝ) = (z + r) ^ (2 * beta - 2) := by
      rw [← Real.rpow_add hzr]; congr 1
    have hz3 : (z + r) ^ (2 * beta) * (z + r) ^ (-beta) * (z + r) ^ (-2 : ℝ) =
        (z + r) ^ (beta - 2) := by rw [← Real.rpow_add hzr, ← Real.rpow_add hzr]; congr 1; ring
    have hzr_b_ne : (z + r) ^ beta ≠ 0 := (Real.rpow_pos_of_pos hzr beta).ne'
    calc _ = 2 * lam ^ 2 * beta ^ 2 * b ^ (-2 * beta) * (z + r) ^ (2 * beta - 2) +
          lam * beta * (beta - 1) * b ^ (-beta) * (z + r) ^ (beta - 2) := by
          rw [← rpow_neg_sq hb_pos, ← hz1]; ring
      _ = _ := by
          rw [← hz2, ← hz3, ← rpow_neg_double_mul hb_pos, Real.div_rpow hb_pos.le hzr.le]
          field_simp [hlam_pos.ne', (by linarith : beta ≠ 0), hzr_b_ne]
          linear_combination (beta - 1) * b ^ beta * rpow_neg_mul_self (p := beta) hzr
  rw [hdec]
  have hbr := rpow_ratio_le_one hbeta hr hb hR hlam hz (by linarith : beta - 1 ≤ beta)
  have hzr2 : (z + r) ^ (-2 : ℝ) ≤ (r - R) ^ (-2 : ℝ) :=
    Real.rpow_le_rpow_of_nonpos hrr_pos (by linarith [hz.1]) (by norm_num)
  calc _ ≤ (lam ^ 2 * beta ^ 2 * b ^ (-2 * beta) * (z + r) ^ (2 * beta) *
          (z + r) ^ (-2 : ℝ)) * 3 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ ≤ (lam ^ 2 * beta ^ 2 * b ^ (-2 * beta) * (z + r) ^ (2 * beta) * (r - R) ^ (-2 : ℝ)) * 3 :=
        by gcongr
    _ = _ := by ring

private lemma integral_ibp_z_sq (d : ℕ) [NeZero d] {R : ℝ} (hR : 0 < R)
    {k k' : ℝ → ℝ} (hk_cont : ContinuousOn k (Icc (-R) R))
    (hk'_cont : ContinuousOn k' (Icc (-R) R))
    (hk_deriv : ∀ t ∈ Ioo (-R) R, HasDerivAt k (k' t) t)
    {f : Vec d → ℝ} (hf : ContDiffOn ℝ 1 f (cubeClosed d R))
    (hf_bdry : ∀ x ∈ frontier (cubeOpen d R : Set (Vec d)), f x = 0) :
    ∫ x in cubeOpen d R, -(2 * k (x (zIdx d)) * partialWithin d R f (zIdx d) x * f x) =
      ∫ x in cubeOpen d R, k' (x (zIdx d)) * (f x) ^ 2 := by
  let z := zIdx d
  refine setIntegral_cubeOpen_eq_of_slice hR
    ((((continuousOn_const.mul (continuousOn_comp_zIdx (d := d) hk_cont)).mul
      (continuousOn_partialWithin hR hf z)).mul hf.continuousOn)).neg
    ((continuousOn_comp_zIdx (d := d) hk'_cont).mul (hf.continuousOn.pow 2)) z fun y hy ↦ ?_
  have hy_cl := cubeOpen_subset_cubeClosed d R hy
  let cA : ℝ → ℝ := fun t ↦ k' t * f (coordUpd y z t) ^ 2
  let cB : ℝ → ℝ := fun t ↦ 2 * k t * partialWithin d R f z (coordUpd y z t) * f (coordUpd y z t)
  have hf_comp := continuousOn_comp_coordUpd hf.continuousOn hy_cl z
  have hcA_int : IntervalIntegrable cA volume (-R) R :=
    (hk'_cont.mul (hf_comp.pow 2)).intervalIntegrable_of_Icc (by linarith)
  have hcB_int : IntervalIntegrable cB volume (-R) R :=
    ((((continuousOn_const.mul hk_cont).mul
      (continuousOn_comp_coordUpd (continuousOn_partialWithin hR hf z) hy_cl z)).mul
      hf_comp)).intervalIntegrable_of_Icc (by linarith)
  have hftc : ∫ t in (-R)..R, (cA t + cB t) =
      k R * f (coordUpd y z R) ^ 2 - k (-R) * f (coordUpd y z (-R)) ^ 2 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by linarith)
      (hk_cont.mul (hf_comp.pow 2)) (fun t ht ↦ ?_) (hcA_int.add hcB_int)
    exact ((hk_deriv t ht).mul ((hasDerivAt_comp_coordUpd hf hy_cl z ht).pow 2)).congr_deriv
      (by simp only [cA, cB, Pi.pow_apply, Nat.cast_ofNat]; ring)
  have hend := coordUpd_endpoints_mem_frontier hR hy_cl z
  rw [hf_bdry _ hend.1, hf_bdry _ hend.2, zero_pow two_ne_zero,
    mul_zero, mul_zero, sub_self, intervalIntegral.integral_add hcA_int hcB_int] at hftc
  have hneg : ∫ t in (-R)..R, -(2 * k t * partialWithin d R f z (coordUpd y z t) *
      f (coordUpd y z t)) = -(∫ t in (-R)..R, cB t) := intervalIntegral.integral_neg
  change ∫ t in (-R)..R, -(2 * k (coordUpd y z t z) * partialWithin d R f z (coordUpd y z t) *
    f (coordUpd y z t)) = ∫ t in (-R)..R, k' (coordUpd y z t z) * f (coordUpd y z t) ^ 2
  simp_rw [coordUpd_apply_self]; rw [hneg]; linarith

private lemma step3_laplacian_bound (d : ℕ) [NeZero d] {R lam beta r b : ℝ}
    (hR : 0 < R) (hbeta : 1 < beta) (hr : R + 1 < r) (hb : R + r < b)
    (hlam : (b / (r - R)) ^ beta ≤ lam)
    {u : Vec d → ℝ} (hu : ContDiffOn ℝ 2 u (cubeClosed d R))
    (hu_bdry : ∀ x ∈ frontier (cubeOpen d R : Set (Vec d)), u x = 0)
    (hu_gammaPlus : ∀ x ∈ gammaPlus d R, partialZWithin d R u x = 0) :
    (R + r) ^ (-3 : ℝ) * lam ^ 3 * beta ^ 2 * (beta - 1) * b ^ (-2 * beta) *
        ∫ x in cubeOpen d R,
          (x (zIdx d) + r) ^ (2 * beta) * carlemanWeight d lam beta r b x * (u x) ^ 2 ≤
      ∫ x in cubeOpen d R, carlemanWeight d lam beta r b x * (Δ u x) ^ 2 /
        (beta * b ^ (-beta) * (x (zIdx d) + r) ^ (beta - 1)) := by
  let z := zIdx d; let w := carlemanWeight d lam beta r b
  let p1 := psi1 lam beta r b; let v : Vec d → ℝ := vFun d lam beta r b u
  let Iuz : ℝ := ∫ x in cubeOpen d R, (x z + r) ^ (2 * beta) * w x * (u x) ^ 2
  have hw_pos : ∀ x, 0 < w x := carlemanWeight_pos d lam beta r b
  have ⟨hb_pos, hrr_pos, hbp⟩ : 0 < b ∧ 0 < r - R ∧ 0 < beta :=
    ⟨by linarith, by linarith, by linarith⟩
  have hlam_pos : 0 < lam := lt_of_lt_of_le (Real.rpow_pos_of_pos (by positivity) _) hlam
  have hv_c2 : ContDiffOn ℝ 2 v (cubeClosed d R) := contDiffOn_vFun d lam beta r b hR hr hb hu
  have hv_bdry : ∀ x ∈ frontier (cubeOpen d R : Set (Vec d)), v x = 0 :=
    fun x hx ↦ by simp [v, vFun, hu_bdry x hx]
  have hp1_cont := continuousOn_psi1 (lam := lam) (beta := beta) (b := b) hr
  have hp2_cont := continuousOn_psi2 (lam := lam) (beta := beta) (b := b) hr
  have hphi1_cont : ContinuousOn (phi1 lam beta r b) (Icc (-R) R) :=
    ((continuousOn_const (c := (2 : ℝ))).mul hp1_cont).mul hp2_cont |>.sub
      (continuousOn_psi3 (lam := lam) (beta := beta) (b := b) hr)
  have hI1_ibp :
      ∫ x in cubeOpen d R, -2 * phi lam beta r b (x z) * partialWithin d R v z x * v x =
      ∫ x in cubeOpen d R, phi1 lam beta r b (x z) * (v x) ^ 2 := by
    refine Eq.trans (setIntegral_congr_fun (cubeOpen d R).isOpen.measurableSet fun x _ ↦ ?_)
      (integral_ibp_z_sq d hR ((hp1_cont.pow 2).sub hp2_cont) hphi1_cont
        (fun t ht ↦ hasDerivAt_phi (z_add_r_pos hr (Ioo_subset_Icc_self ht)))
        (hv_c2.of_le (by norm_num)) hv_bdry)
    change -2 * phi lam beta r b (x z) * partialWithin d R v z x * v x =
      -(2 * (psi1 lam beta r b ^ 2 - psi2 lam beta r b) (x z) * partialWithin d R v z x * v x)
    dsimp only [phi, Pi.sub_apply, Pi.pow_apply]; ring
  have hI1_lb : (R + r) ^ (-3 : ℝ) * lam ^ 2 * beta ^ 2 * (beta - 1) * b ^ (-2 * beta) * Iuz ≤
      ∫ x in cubeOpen d R, phi1 lam beta r b (x z) * (v x) ^ 2 := by
    dsimp only [Iuz]; rw [← MeasureTheory.integral_const_mul]
    refine setIntegral_mono_on ((integrableOn_zr2b_weight_mul_u_sq d hR hr hb hu).const_mul _)
      (integrableOn_cubeOpen_of_continuousOn
        ((continuousOn_comp_zIdx (d := d) hphi1_cont).mul (hv_c2.continuousOn.pow 2)))
      (cubeOpen d R).isOpen.measurableSet fun x hx ↦ ?_
    have hv_sq : (v x) ^ 2 = w x * (u x) ^ 2 := by
      dsimp only [v, vFun, w]; rw [← weightPlus_mul_weightPlus]; ring
    rw [hv_sq]
    have hphi1 := phi1_lower_bound hbeta hr hb hR hlam (cubeOpen_subset_cubeClosed d R hx z)
    simpa [mul_assoc, mul_left_comm, mul_comm] using
      mul_le_mul_of_nonneg_right hphi1 (mul_nonneg (hw_pos x).le (sq_nonneg _))
  have hcomb : (R + r) ^ (-3 : ℝ) * lam ^ 2 * beta ^ 2 * (beta - 1) * b ^ (-2 * beta) * Iuz ≤
      ∫ x in cubeOpen d R, w x * (Δ u x) ^ 2 / (2 * p1 (x z)) := by
    have hst1 := step1_integral_estimate d hR hbeta hr hb hlam_pos hu
    have hst2 := step2_I2_nonneg (lam := lam) (beta := beta) (r := r) (b := b)
      d hR hr hb hu hu_bdry hu_gammaPlus
    dsimp only [Iuz] at hst1 hst2 ⊢; linarith only [hI1_lb, hI1_ibp, hst1, hst2]
  have hRHS_eq : lam * (∫ x in cubeOpen d R, w x * (Δ u x) ^ 2 / (2 * p1 (x z))) =
      (1 / 2 : ℝ) * ∫ x in cubeOpen d R,
        w x * (Δ u x) ^ 2 / (beta * b ^ (-beta) * (x z + r) ^ (beta - 1)) := by
    rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun (cubeOpen d R).isOpen.measurableSet fun x hx ↦ ?_
    have hzr := z_add_r_pos hr (cubeOpen_subset_cubeClosed d R hx z)
    have hden_ne : beta * b ^ (-beta) * (x z + r) ^ (beta - 1) ≠ 0 := by positivity
    dsimp only [p1, psi1]; field_simp [hlam_pos.ne', hden_ne]
  have hRHS_pos : 0 ≤ ∫ x in cubeOpen d R,
      w x * (Δ u x) ^ 2 / (beta * b ^ (-beta) * (x z + r) ^ (beta - 1)) :=
    setIntegral_nonneg (cubeOpen d R).isOpen.measurableSet fun x hx ↦ by
      have hzr := z_add_r_pos hr (cubeOpen_subset_cubeClosed d R hx z)
      have hnum : 0 ≤ w x * (Δ u x) ^ 2 := mul_nonneg (hw_pos x).le (sq_nonneg _); positivity
  have hmul := (mul_le_mul_of_nonneg_left hcomb hlam_pos.le).trans_eq hRHS_eq
  dsimp only [Iuz, w, z] at hmul
  calc (R + r) ^ (-3 : ℝ) * lam ^ 3 * beta ^ 2 * (beta - 1) * b ^ (-2 * beta) *
        ∫ x in cubeOpen d R, (x z + r) ^ (2 * beta) * w x * (u x) ^ 2
      = lam * ((R + r) ^ (-3 : ℝ) * lam ^ 2 * beta ^ 2 * (beta - 1) * b ^ (-2 * beta) *
          Iuz) := by dsimp only [Iuz, w, z]; ring
    _ ≤ _ := by linarith

private lemma step4_u_laplacian_lower_bound (d : ℕ) [NeZero d] {R lam beta r b : ℝ}
    (hR : 0 < R) (hbeta : 1 < beta) (hr : R + 1 < r) (hb : R + r < b)
    (hlam : (b / (r - R)) ^ beta ≤ lam)
    {u : Vec d → ℝ} (hu : ContDiffOn ℝ 2 u (cubeClosed d R))
    (hu_bdry : ∀ x ∈ frontier (cubeOpen d R : Set (Vec d)), u x = 0) :
    -3 * (r - R) ^ (-2 : ℝ) * lam ^ 2 * beta ^ 2 * b ^ (-2 * beta) *
        (∫ x in cubeOpen d R,
          (x (zIdx d) + r) ^ (2 * beta) * carlemanWeight d lam beta r b x * (u x) ^ 2) +
      (∫ x in cubeOpen d R, carlemanWeight d lam beta r b x * ‖gradient u x‖ ^ 2) ≤
      -(∫ x in cubeOpen d R, carlemanWeight d lam beta r b x * u x * Δ u x) := by
  let z := zIdx d; let w := carlemanWeight d lam beta r b
  let p1 := psi1 lam beta r b; let p2 := psi2 lam beta r b
  let Iuz : ℝ := ∫ x in cubeOpen d R, (x z + r) ^ (2 * beta) * w x * (u x) ^ 2
  let Ig : ℝ := ∫ x in cubeOpen d R, w x * ‖gradient u x‖ ^ 2
  have hw_pos : ∀ x, 0 < w x := carlemanWeight_pos d lam beta r b
  have hb_pos : 0 < b := by linarith
  have hu_c1 : ContDiffOn ℝ 1 u (cubeClosed d R) := hu.of_le (by norm_num)
  have hw_c2 := contDiffOn_carlemanWeight (lam := lam) (beta := beta) d hR hr hb
  have hw_c1 : ContDiffOn ℝ 1 w (cubeClosed d R) := hw_c2.of_le (by norm_num)
  have hw_deriv : ∀ (i : Fin d) (x : Vec d), x ∈ cubeClosed d R →
      partialWithin d R w i x = if i = z then 2 * p1 (x z) * w x else 0 := fun i x hx ↦ by
    have hwp := (contDiffOn_weightPlus (lam := lam) (beta := beta) d hR hr hb).differentiableOn
      (by norm_num) x hx
    let L := fderivWithin ℝ (weightPlus d lam beta r b) (cubeClosed d R) x
    have hprod : HasFDerivWithinAt w
        (weightPlus d lam beta r b x • L + weightPlus d lam beta r b x • L)
        (cubeClosed d R) x :=
      (hwp.hasFDerivWithinAt.mul hwp.hasFDerivWithinAt).congr
        (fun _y _ ↦ (weightPlus_mul_weightPlus d lam beta r b _y).symm)
        (weightPlus_mul_weightPlus d lam beta r b x).symm
    simp only [partialWithin, hprod.fderivWithin (uniqueDiffOn_cubeClosed d hR x hx),
      add_apply, smul_apply, smul_eq_mul]
    have hp := partialWithin_weightPlus_closed (lam := lam) (beta := beta) d hR hr hb hx i
    simp only [partialWithin] at hp; rw [hp]
    split_ifs with hiz
    · subst hiz; dsimp only [w]; rw [← weightPlus_mul_weightPlus]; ring
    · ring
  have hsum_eq : -(∫ x in cubeOpen d R, w x * u x * Δ u x) =
      ∑ i : Fin d, -(∫ x in cubeOpen d R, w x * u x * partial2Within d R u i i x) := by
    rw [setIntegral_congr_fun (cubeOpen d R).isOpen.measurableSet fun x hx ↦
        show w x * u x * Δ u x = ∑ i : Fin d, w x * u x * partial2Within d R u i i x by
          rw [laplacian_eq_sum hu hx, Finset.mul_sum],
      integral_finset_sum_cubeOpen (Finset.univ : Finset (Fin d))
        (f := fun (i : Fin d) (x : Vec d) ↦ w x * u x * partial2Within d R u i i x) fun i _ ↦
        integrableOn_cubeOpen_of_continuousOn
          ((hw_c2.continuousOn.mul hu.continuousOn).mul (continuousOn_partial2Within hR hu i i)),
      Finset.sum_neg_distrib]
  have hibp_coord : ∀ i : Fin d,
      -(∫ x in cubeOpen d R, w x * u x * partial2Within d R u i i x) =
        (∫ x in cubeOpen d R, partialWithin d R w i x * u x * partialWithin d R u i x) +
        (∫ x in cubeOpen d R, w x * partialWithin d R u i x ^ 2) := fun i ↦ by
    let pwi := partialWithin d R w i; let pui := partialWithin d R u i
    have hcontA : ContinuousOn (fun x ↦ pwi x * u x * pui x) (cubeClosed d R) :=
      ((continuousOn_partialWithin hR hw_c1 i).mul hu.continuousOn).mul
        (continuousOn_partialWithin hR hu_c1 i)
    have hcontC : ContinuousOn (fun x ↦ w x * pui x ^ 2) (cubeClosed d R) :=
      hw_c2.continuousOn.mul ((continuousOn_partialWithin hR hu_c1 i).pow 2)
    have hibp := integral_cubeOpen_mul_partialWithin_eq_neg_of_slice_zero hR
      (hw_c1.mul hu_c1) (contDiffOn_one_partialWithin hR hu i) i fun y hy ↦ by
        have hend := coordUpd_endpoints_mem_frontier hR (cubeOpen_subset_cubeClosed d R hy) i
        simp [hu_bdry _ hend.1, hu_bdry _ hend.2]
    have hprod : ∫ x in cubeOpen d R, partialWithin d R (fun y ↦ w y * u y) i x * pui x =
        (∫ x in cubeOpen d R, pwi x * u x * pui x) + (∫ x in cubeOpen d R, w x * pui x ^ 2) := by
      rw [← MeasureTheory.integral_add (integrableOn_cubeOpen_of_continuousOn hcontA)
        (integrableOn_cubeOpen_of_continuousOn hcontC)]
      refine setIntegral_congr_fun (cubeOpen d R).isOpen.measurableSet fun x hx ↦ ?_
      rw [partialWithin_mul hR hw_c1 hu_c1 (cubeOpen_subset_cubeClosed d R hx) i]
      dsimp only [pwi, pui]; ring
    simp only [MeasureTheory.integral_neg] at hibp
    change -(∫ x in cubeOpen d R, w x * u x * partialWithin d R pui i x) = _
    linarith [hibp, hprod]
  have hgrad_eq : ∑ i : Fin d, (∫ x in cubeOpen d R, w x * partialWithin d R u i x ^ 2) = Ig := by
    dsimp only [Ig]; rw [← integral_finset_sum_cubeOpen (Finset.univ : Finset (Fin d))
      (f := fun (i : Fin d) (x : Vec d) ↦ w x * partialWithin d R u i x ^ 2) fun i _ ↦
      integrableOn_cubeOpen_of_continuousOn
        (hw_c2.continuousOn.mul ((continuousOn_partialWithin hR hu_c1 i).pow 2))]
    exact setIntegral_congr_fun (cubeOpen d R).isOpen.measurableSet fun x hx ↦ by
      rw [norm_sq_gradient_eq_sum hx, Finset.mul_sum]
  have hz_cross_eq : ∑ i : Fin d,
      (∫ x in cubeOpen d R, partialWithin d R w i x * u x * partialWithin d R u i x) =
      ∫ x in cubeOpen d R, 2 * p1 (x z) * w x * u x * partialWithin d R u z x := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z), Finset.sum_eq_zero (fun i hi ↦ by
      rw [setIntegral_congr_fun (cubeOpen d R).isOpen.measurableSet fun x hx ↦
        show partialWithin d R w i x * u x * partialWithin d R u i x = 0 by
          simp [hw_deriv i x (cubeOpen_subset_cubeClosed d R hx), (Finset.mem_erase.1 hi).1],
        MeasureTheory.integral_zero]), add_zero]
    exact setIntegral_congr_fun (cubeOpen d R).isOpen.measurableSet fun x hx ↦ by
      simp [hw_deriv z x (cubeOpen_subset_cubeClosed d R hx)]
  have hp1_cont := continuousOn_psi1 (lam := lam) (beta := beta) (b := b) hr
  have hp2_cont := continuousOn_psi2 (lam := lam) (beta := beta) (b := b) hr
  let E : ℝ → ℝ := fun t ↦ Real.exp (2 * psi lam beta r b t)
  let k : ℝ → ℝ := fun t ↦ p1 t * E t
  let k' : ℝ → ℝ := fun t ↦ (2 * p1 t ^ 2 + p2 t) * E t
  have hexp_cont : ContinuousOn E (Icc (-R) R) := Real.continuous_exp.comp_continuousOn
    (continuousOn_const.mul (contDiffOn_psi hR hr hb).continuousOn)
  have hk_deriv : ∀ t ∈ Ioo (-R) R, HasDerivAt k (k' t) t := fun t ht ↦ by
    have hzr := z_add_r_pos hr (Ioo_subset_Icc_self ht)
    have hE := ((hasDerivAt_psi (lam := lam) (beta := beta) hb_pos hzr).const_mul 2).exp
    exact ((hasDerivAt_psi1 (lam := lam) (beta := beta) (r := r) (b := b) hzr).mul hE).congr_deriv
      (by simp only [k', p1, p2, E]; ring)
  have hz_ibp : ∫ x in cubeOpen d R, 2 * p1 (x z) * w x * u x * partialWithin d R u z x =
      ∫ x in cubeOpen d R, -(2 * p1 (x z) ^ 2 + p2 (x z)) * w x * (u x) ^ 2 := by
    have hibp := integral_ibp_z_sq d hR (hp1_cont.mul hexp_cont)
      (((continuousOn_const.mul (hp1_cont.pow 2)).add hp2_cont).mul hexp_cont)
      hk_deriv hu_c1 hu_bdry
    have hEw : ∀ x : Vec d, E (x z) = w x := fun x ↦ by
      dsimp only [E, w, carlemanWeight, psi]; congr 1; ring
    have heq1 : ∫ x in cubeOpen d R, 2 * p1 (x z) * w x * u x * partialWithin d R u z x =
        -(∫ x in cubeOpen d R, -(2 * k (x z) * partialWithin d R u z x * u x)) := by
      rw [← MeasureTheory.integral_neg]
      exact setIntegral_congr_fun (cubeOpen d R).isOpen.measurableSet fun x _ ↦ by
        simp only [k, hEw x]; ring
    have heq2 : ∫ x in cubeOpen d R, k' (x z) * (u x) ^ 2 =
        -(∫ x in cubeOpen d R, -(2 * p1 (x z) ^ 2 + p2 (x z)) * w x * (u x) ^ 2) := by
      rw [← MeasureTheory.integral_neg]
      exact setIntegral_congr_fun (cubeOpen d R).isOpen.measurableSet fun x _ ↦ by
        simp only [k', hEw x]; ring
    change ∫ x in cubeOpen d R, -(2 * k (x z) * partialWithin d R u z x * u x) =
      ∫ x in cubeOpen d R, k' (x z) * (u x) ^ 2 at hibp
    linarith [heq1, hibp, heq2]
  have hz_bound : -3 * (r - R) ^ (-2 : ℝ) * lam ^ 2 * beta ^ 2 * b ^ (-2 * beta) * Iuz ≤
      ∫ x in cubeOpen d R, -(2 * p1 (x z) ^ 2 + p2 (x z)) * w x * (u x) ^ 2 := by
    dsimp only [Iuz]; rw [← MeasureTheory.integral_const_mul]
    refine setIntegral_mono_on ((integrableOn_zr2b_weight_mul_u_sq d hR hr hb hu).const_mul _)
      (integrableOn_cubeOpen_of_continuousOn ((((continuousOn_const.mul
        ((continuousOn_comp_zIdx (d := d) hp1_cont).pow 2)).add
        (continuousOn_comp_zIdx (d := d) hp2_cont)).neg.mul hw_c2.continuousOn).mul
        (hu.continuousOn.pow 2))) (cubeOpen d R).isOpen.measurableSet fun x hx ↦ ?_
    have hub := two_psi1_sq_add_psi2_bound hbeta hr hb hR hlam
      (cubeOpen_subset_cubeClosed d R hx z)
    dsimp only [p1, p2]
    simpa [mul_assoc, mul_left_comm, mul_comm, neg_mul] using
      mul_le_mul_of_nonneg_right (neg_le_neg hub) (mul_nonneg (hw_pos x).le (sq_nonneg _))
  rw [hsum_eq]; simp_rw [hibp_coord, Finset.sum_add_distrib]
  rw [hz_cross_eq, hgrad_eq, hz_ibp]; dsimp only [Iuz, Ig] at hz_bound ⊢; linarith only [hz_bound]

private lemma step5_amgm_combined (d : ℕ) [NeZero d] {R lam beta r b : ℝ}
    (hR : 0 < R) (hbeta : 1 < beta) (hr : R + 1 < r) (hb : R + r < b)
    (hlam1 : 1 < lam) (hsqrt_pow : (b / (r - R)) ^ beta ≤ Real.sqrt lam)
    {u : Vec d → ℝ} (hu : ContDiffOn ℝ 2 u (cubeClosed d R))
    (hu_bdry : ∀ x ∈ frontier (cubeOpen d R : Set (Vec d)), u x = 0)
    (hu_gammaPlus : ∀ x ∈ gammaPlus d R, partialZWithin d R u x = 0) :
    let C1 : ℝ := (R + r) ^ (-3 : ℝ);
    let C3 : ℝ := 3 * (r - R) ^ (-2 : ℝ) + (r - R) ^ (-1 : ℝ);
    let alpha : ℝ := C1 * (beta - 1) / (2 * C3);
    (C1 / 2) * lam ^ 3 * beta ^ 2 * (beta - 1) * b ^ (-2 * beta) *
        (∫ x in cubeOpen d R,
          (x (zIdx d) + r) ^ (2 * beta) * carlemanWeight d lam beta r b x * (u x) ^ 2) +
      (C1 / (2 * C3)) * lam * (beta - 1) *
        (∫ x in cubeOpen d R, carlemanWeight d lam beta r b x * ‖gradient u x‖ ^ 2) ≤
      (1 + alpha / (4 * Real.sqrt lam)) *
        ∫ x in cubeOpen d R, carlemanWeight d lam beta r b x * (Δ u x) ^ 2 /
          (beta * b ^ (-beta) * (x (zIdx d) + r) ^ (beta - 1)) := by
  intro C1 C3 alpha
  let z := zIdx d; let w := carlemanWeight d lam beta r b
  have hw_pos : ∀ x, 0 < w x := carlemanWeight_pos d lam beta r b
  have ⟨hb_pos, hrr_pos, hRr_pos, hbp, hbm1, hlam_pos⟩ :
      0 < b ∧ 0 < r - R ∧ 0 < R + r ∧ 0 < beta ∧ 0 < beta - 1 ∧ 0 < lam :=
    ⟨by linarith, by linarith, by linarith, by linarith, by linarith, lt_trans zero_lt_one hlam1⟩
  have hsqrt_pos : 0 < Real.sqrt lam := Real.sqrt_pos.2 hlam_pos
  have hlam_ge_pow : (b / (r - R)) ^ beta ≤ lam :=
    hsqrt_pow.trans (by nlinarith [Real.mul_self_sqrt hlam_pos.le] : Real.sqrt lam ≤ lam)
  have hC3_pos : 0 < C3 := add_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos hrr_pos _))
    (Real.rpow_pos_of_pos hrr_pos _)
  have hstep3 := step3_laplacian_bound d hR hbeta hr hb hlam_ge_pow hu hu_bdry hu_gammaPlus
  have hstep4 := step4_u_laplacian_lower_bound d hR hbeta hr hb hlam_ge_pow hu hu_bdry
  have hw_c2 := contDiffOn_carlemanWeight (lam := lam) (beta := beta) d hR hr hb
  let P : Vec d → ℝ := fun x ↦ Real.sqrt lam * beta * b ^ (-beta) * (x z + r) ^ (beta - 1)
  have hP_cont : ContinuousOn P (cubeClosed d R) := continuousOn_const.mul
    (continuousOn_comp_zIdx (d := d) (continuousOn_z_add_r_rpow hr (beta - 1)))
  have hP_pos : ∀ x ∈ cubeClosed d R, 0 < P x := fun x hx ↦ by
    have hzr := z_add_r_pos hr (hx z); dsimp only [P]; positivity
  have hT1_int : IntegrableOn (fun x ↦ lam ^ 2 * P x * w x * (u x) ^ 2)
      (cubeOpen d R : Set (Vec d)) volume := integrableOn_cubeOpen_of_continuousOn
    (((continuousOn_const.mul hP_cont).mul hw_c2.continuousOn).mul (hu.continuousOn.pow 2))
  have hT2_int : IntegrableOn (fun x ↦ w x * (Δ u x) ^ 2 / (4 * P x))
      (cubeOpen d R : Set (Vec d)) volume := integrableOn_weight_mul_laplacian_sq_div
    hR hr hb hu (continuousOn_const.mul hP_cont) fun x hx ↦ by linarith [hP_pos x hx]
  let Iuz := ∫ x in cubeOpen d R, (x z + r) ^ (2 * beta) * w x * (u x) ^ 2
  let Ig := ∫ x in cubeOpen d R, w x * ‖gradient u x‖ ^ 2
  let IP := ∫ x in cubeOpen d R, w x * (Δ u x) ^ 2 / (4 * P x)
  let IlapQ := ∫ x in cubeOpen d R,
    w x * (Δ u x) ^ 2 / (beta * b ^ (-beta) * (x z + r) ^ (beta - 1))
  have hamgm_int : -lam * (∫ x in cubeOpen d R, w x * u x * Δ u x) ≤
      (∫ x in cubeOpen d R, lam ^ 2 * P x * w x * (u x) ^ 2) + IP := by
    have hcross_int : IntegrableOn (fun x ↦ -lam * (w x * u x * Δ u x))
        (cubeOpen d R : Set (Vec d)) volume :=
      (integrableOn_laplacian_mul hR ((continuousOn_const.mul hw_c2.continuousOn).mul
        hu.continuousOn) hu).congr_fun
        (fun x _ ↦ by change ((-lam) * w x * u x) * Δ u x = -lam * (w x * u x * Δ u x); ring)
        (cubeOpen d R).isOpen.measurableSet
    rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_add hT1_int hT2_int]
    refine setIntegral_mono_on hcross_int (hT1_int.add hT2_int)
      (cubeOpen d R).isOpen.measurableSet fun x hx ↦ ?_
    have hPx := hP_pos x (cubeOpen_subset_cubeClosed d R hx)
    have hsq : 0 ≤ P x * (lam * weightPlus d lam beta r b x * u x +
        weightPlus d lam beta r b x * Δ u x / (2 * P x)) ^ 2 := by positivity
    have hkey : -lam * (w x * u x * Δ u x) + P x * (lam * weightPlus d lam beta r b x * u x +
          weightPlus d lam beta r b x * Δ u x / (2 * P x)) ^ 2 =
        lam ^ 2 * P x * w x * (u x) ^ 2 + w x * (Δ u x) ^ 2 / (4 * P x) := by
      dsimp only [w]; rw [← weightPlus_mul_weightPlus]; field_simp [hPx.ne']; ring
    linarith
  have hT1_ub : (∫ x in cubeOpen d R, lam ^ 2 * P x * w x * (u x) ^ 2) ≤
      (r - R) ^ (-1 : ℝ) * lam ^ 3 * beta ^ 2 * b ^ (-2 * beta) * Iuz := by
    rw [← MeasureTheory.integral_const_mul]
    refine setIntegral_mono_on hT1_int
      ((integrableOn_zr2b_weight_mul_u_sq d hR hr hb hu).const_mul _)
      (cubeOpen d R).isOpen.measurableSet fun x hx ↦ ?_
    have hz_mem := cubeOpen_subset_cubeClosed d R hx z
    have hzr := z_add_r_pos hr hz_mem
    have hz1 : (x z + r) ^ (beta - 1) * ((x z + r) ^ beta * (x z + r)) =
        (x z + r) ^ (2 * beta) := by
      rw [← Real.rpow_add_one hzr.ne', ← Real.rpow_add hzr]; congr 1; ring
    have hpow_le : b ^ beta ≤ Real.sqrt lam * (x z + r) ^ beta := by
      have h1 : (b / (x z + r)) ^ beta ≤ Real.sqrt lam := (Real.rpow_le_rpow (by positivity)
        (div_le_div_of_nonneg_left hb_pos.le hrr_pos (by linarith [hz_mem.1]))
        (by linarith)).trans hsqrt_pow
      rwa [Real.div_rpow hb_pos.le hzr.le, div_le_iff₀ (Real.rpow_pos_of_pos hzr beta)] at h1
    have hzr1 : 1 ≤ (r - R) ^ (-1 : ℝ) * (x z + r) := by
      rw [Real.rpow_neg_one, inv_mul_eq_div, one_le_div hrr_pos]; linarith [hz_mem.1]
    have hbeta_le : beta ≤ beta ^ 2 := by nlinarith
    have hcoeff : lam ^ 2 * P x ≤
        (r - R) ^ (-1 : ℝ) * lam ^ 3 * beta ^ 2 * b ^ (-2 * beta) * (x z + r) ^ (2 * beta) :=
      calc _ = lam ^ 2 * Real.sqrt lam * beta * (b ^ (-2 * beta) * b ^ beta) *
              (x z + r) ^ (beta - 1) := by dsimp only [P]; rw [rpow_neg_double_mul hb_pos]; ring
        _ ≤ lam ^ 2 * Real.sqrt lam * beta ^ 2 * (b ^ (-2 * beta) *
              (Real.sqrt lam * (x z + r) ^ beta)) * (x z + r) ^ (beta - 1) := by gcongr
        _ = lam ^ 3 * beta ^ 2 * b ^ (-2 * beta) * ((x z + r) ^ (beta - 1) * (x z + r) ^ beta) :=
            by linear_combination (lam ^ 2 * beta ^ 2 * b ^ (-2 * beta) * (x z + r) ^ (beta - 1) *
              (x z + r) ^ beta) * Real.mul_self_sqrt hlam_pos.le
        _ ≤ ((r - R) ^ (-1 : ℝ) * (x z + r)) * (lam ^ 3 * beta ^ 2 * b ^ (-2 * beta) *
              ((x z + r) ^ (beta - 1) * (x z + r) ^ beta)) :=
            le_mul_of_one_le_left (by positivity) hzr1
        _ = _ := by rw [← hz1]; ring
    simpa [mul_assoc, mul_left_comm, mul_comm] using
      mul_le_mul_of_nonneg_right hcoeff (mul_nonneg (hw_pos x).le (sq_nonneg _))
  have h31414 : -C3 * lam ^ 3 * beta ^ 2 * b ^ (-2 * beta) * Iuz + lam * Ig ≤ IP := by
    have hmul4 := mul_le_mul_of_nonneg_left hstep4 hlam_pos.le
    dsimp only [C3, Iuz, Ig, IP] at *; linarith only [hmul4, hamgm_int, hT1_ub]
  have h313 := mul_le_mul_of_nonneg_left h31414 (by dsimp only [alpha]; positivity : 0 ≤ alpha)
  have h314_lhs : IlapQ + alpha * IP = (1 + alpha / (4 * Real.sqrt lam)) * IlapQ := by
    dsimp only [IlapQ, IP]
    rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul,
      ← MeasureTheory.integral_add
        (integrableOn_laplacian_div_zr d hR hbeta hr hb hu) (hT2_int.const_mul alpha)]
    refine setIntegral_congr_fun (cubeOpen d R).isOpen.measurableSet fun x hx ↦ ?_
    have hzr := z_add_r_pos hr (cubeOpen_subset_cubeClosed d R hx z)
    have hden_ne : beta * b ^ (-beta) * (x z + r) ^ (beta - 1) ≠ 0 := by positivity
    dsimp only [P, w, z] at hden_ne ⊢; field_simp [hsqrt_pos.ne', hden_ne]
  rw [show alpha * (-C3 * lam ^ 3 * beta ^ 2 * b ^ (-2 * beta) * Iuz + lam * Ig) =
      -(C1 / 2) * lam ^ 3 * beta ^ 2 * (beta - 1) * b ^ (-2 * beta) * Iuz +
        (C1 / (2 * C3)) * lam * (beta - 1) * Ig by
    dsimp only [alpha]; field_simp [hC3_pos.ne']] at h313
  rw [← h314_lhs]; dsimp only [C1, Iuz, Ig, IlapQ] at hstep3 h313 ⊢; linarith only [hstep3, h313]

end CarlemanProof

/-! ### Main Theorem: Carleman Estimate (Theorem 3.1) -/

/-- **Theorem 3.1 (Carleman estimate, `\label{thm Car est}`)**:
For $r > R + 1$ and $b > R + r$, there exists $C > 0$ depending only on $r, R, b, d$ (in
particular independent of $\beta$) such that for all $\beta > 1$, there exists $\lambda_0 > 0$
such that for all $\lambda > \lambda_0$ and all $u \in C^2(\overline{\Omega})$ vanishing on
$\partial\Omega$ with $u_z = 0$ on $\Gamma^+$,
$$\int_\Omega e^{2\lambda ((z + r)/b)^\beta} |\Delta u|^2\, d\mathbf{x}
  \ge C \lambda^3 \beta^2 (\beta - 1) b^{-3\beta} (-R + r)^{2\beta}
      \int_\Omega e^{2\lambda ((z + r)/b)^\beta} |u|^2\, d\mathbf{x}
    + C \lambda (\beta - 1) b^{-\beta}
      \int_\Omega e^{2\lambda ((z + r)/b)^\beta} |\nabla u|^2\, d\mathbf{x}.$$ -/
theorem carleman_estimate (d : ℕ) [NeZero d] {R r b : ℝ}
    (hR : 0 < R) (hr : R + 1 < r) (hb : R + r < b) :
    ∃ C > 0, ∀ {beta : ℝ}, 1 < beta → ∃ lam₀ > 0, ∀ lam > lam₀,
      ∀ u : EuclideanSpace ℝ (Fin d) → ℝ,
        ContDiffOn ℝ 2 u (cubeClosed d R) →
        (∀ x ∈ frontier (cubeOpen d R : Set (EuclideanSpace ℝ (Fin d))), u x = 0) →
        (∀ x ∈ gammaPlus d R, partialZWithin d R u x = 0) →
        ∫ x in cubeOpen d R, carlemanWeight d lam beta r b x * (Δ u x) ^ 2 ≥
          C * lam ^ 3 * beta ^ 2 * (beta - 1) * b ^ (-3 * beta) * (-R + r) ^ (2 * beta) *
            (∫ x in cubeOpen d R, carlemanWeight d lam beta r b x * (u x) ^ 2) +
          C * lam * (beta - 1) * b ^ (-beta) *
            ∫ x in cubeOpen d R, carlemanWeight d lam beta r b x * ‖gradient u x‖ ^ 2 := by
  have ⟨hb_pos, hrr_pos, hRr_pos⟩ : 0 < b ∧ 0 < r - R ∧ 0 < R + r :=
    ⟨by linarith, by linarith, by linarith⟩
  let z := zIdx d; let C1 : ℝ := (R + r) ^ (-3 : ℝ)
  let C3 : ℝ := 3 * (r - R) ^ (-2 : ℝ) + (r - R) ^ (-1 : ℝ)
  have ⟨hC1_pos, hC3_pos⟩ : 0 < C1 ∧ 0 < C3 := ⟨Real.rpow_pos_of_pos hRr_pos _,
    add_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos hrr_pos _))
      (Real.rpow_pos_of_pos hrr_pos _)⟩
  let C := min (C1 / 4) (C1 / (4 * C3))
  refine ⟨C, lt_min (by positivity) (by positivity), fun {beta} hbeta ↦ ?_⟩
  have ⟨hbp, hbm1, hbeta_ne⟩ : 0 < beta ∧ 0 < beta - 1 ∧ beta ≠ 0 :=
    ⟨by linarith, by linarith, by linarith⟩
  let lam₀ := max 1 (max ((b / (r - R)) ^ (2 * beta)) ((C1 * (beta - 1) / (8 * C3)) ^ 2))
  refine ⟨lam₀, lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    fun lam hlam u hu hu_bdry hu_gammaPlus ↦ ?_⟩
  let w := carlemanWeight d lam beta r b
  let Iu := ∫ x in cubeOpen d R, w x * (u x) ^ 2
  let Iuz := ∫ x in cubeOpen d R, (x z + r) ^ (2 * beta) * w x * (u x) ^ 2
  let Ig := ∫ x in cubeOpen d R, w x * ‖gradient u x‖ ^ 2
  let Ilap := ∫ x in cubeOpen d R, w x * (Δ u x) ^ 2
  let IlapQ := ∫ x in cubeOpen d R,
    w x * (Δ u x) ^ 2 / (beta * b ^ (-beta) * (x z + r) ^ (beta - 1))
  have hw_pos : ∀ x, 0 < w x := carlemanWeight_pos d lam beta r b
  have hlam1 : 1 < lam := lt_of_le_of_lt (le_max_left _ _) hlam
  have hlam_pos : 0 < lam := lt_trans zero_lt_one hlam1
  have hsqrt_pos : 0 < Real.sqrt lam := Real.sqrt_pos.2 hlam_pos
  have hsqrt_pow : (b / (r - R)) ^ beta ≤ Real.sqrt lam := by
    rw [← Real.sqrt_sq (Real.rpow_nonneg (by positivity) _), ← Real.rpow_natCast,
      ← Real.rpow_mul (by positivity), show beta * (2 : ℕ) = 2 * beta by ring]
    exact Real.sqrt_le_sqrt ((le_trans (le_max_left _ _) (le_max_right _ _)).trans hlam.le)
  have hsqrt_c : C1 * (beta - 1) / (8 * C3) ≤ Real.sqrt lam := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ C1 * (beta - 1) / (8 * C3))]
    exact Real.sqrt_le_sqrt ((le_trans (le_max_right _ _) (le_max_right _ _)).trans hlam.le)
  have h314 := step5_amgm_combined d hR hbeta hr hb hlam1 hsqrt_pow hu hu_bdry hu_gammaPlus
  dsimp only at h314
  have hcoeff_le : 1 + (C1 * (beta - 1) / (2 * C3)) / (4 * Real.sqrt lam) ≤ 2 := by
    have hsc : C1 * (beta - 1) ≤ Real.sqrt lam * (8 * C3) :=
      (div_le_iff₀ (by positivity)).1 hsqrt_c
    have h1 : C1 * (beta - 1) / (2 * C3) ≤ 4 * Real.sqrt lam := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    linarith [(div_le_one (by positivity : 0 < 4 * Real.sqrt lam)).2 h1]
  have hw_c2 := contDiffOn_carlemanWeight (lam := lam) (beta := beta) d hR hr hb
  have hquot_ub : IlapQ ≤ (b ^ beta / beta) * Ilap := by
    dsimp only [IlapQ, Ilap]; rw [← MeasureTheory.integral_const_mul]
    have hlap_int : IntegrableOn (fun x ↦ w x * (Δ u x) ^ 2)
        (cubeOpen d R : Set (Vec d)) volume :=
      (integrableOn_cubeOpen_of_continuousOn
        (hw_c2.continuousOn.mul ((continuousOn_laplacian_sum hR hu).pow 2))).congr_fun
        (fun x hx ↦ by dsimp only [Pi.mul_apply, Pi.pow_apply]; rw [laplacian_eq_sum hu hx])
        (cubeOpen d R).isOpen.measurableSet
    refine setIntegral_mono_on (integrableOn_laplacian_div_zr d hR hbeta hr hb hu)
      (hlap_int.const_mul _) (cubeOpen d R).isOpen.measurableSet fun x hx ↦ ?_
    have hz_mem := cubeOpen_subset_cubeClosed d R hx z
    have hden_ge : beta * b ^ (-beta) ≤ beta * b ^ (-beta) * (x z + r) ^ (beta - 1) :=
      le_mul_of_one_le_right (by positivity)
        (Real.one_le_rpow (by linarith [hz_mem.1]) (by linarith))
    calc _ ≤ w x * (Δ u x) ^ 2 / (beta * b ^ (-beta)) := div_le_div_of_nonneg_left
          (mul_nonneg (hw_pos x).le (sq_nonneg _)) (by positivity) hden_ge
      _ = (b ^ beta / beta) * (w x * (Δ u x) ^ 2) := by
          rw [Real.rpow_neg hb_pos.le]; field_simp [hb_pos.ne', hbeta_ne]
  have hquot_nonneg : 0 ≤ IlapQ := setIntegral_nonneg (cubeOpen d R).isOpen.measurableSet
    fun x hx ↦ by
      have hzr := z_add_r_pos hr (cubeOpen_subset_cubeClosed d R hx z)
      have hnum : 0 ≤ w x * (Δ u x) ^ 2 := mul_nonneg (hw_pos x).le (sq_nonneg _); positivity
  have hscale : 0 < beta * b ^ (-beta) / 2 := by positivity
  have hR_eq : (beta * b ^ (-beta) / 2) * (2 * ((b ^ beta / beta) * Ilap)) = Ilap := by
    calc _ = (beta / beta) * (b ^ (-beta) * b ^ beta) * Ilap := by ring
      _ = _ := by rw [div_self hbeta_ne, rpow_neg_mul_self hb_pos]; ring
  have hscaled' : (beta * b ^ (-beta) / 2) *
        ((C1 / 2) * lam ^ 3 * beta ^ 2 * (beta - 1) * b ^ (-2 * beta) * Iuz) +
      (beta * b ^ (-beta) / 2) * ((C1 / (2 * C3)) * lam * (beta - 1) * Ig) ≤ Ilap := by
    have hcomb : (C1 / 2) * lam ^ 3 * beta ^ 2 * (beta - 1) * b ^ (-2 * beta) * Iuz +
        (C1 / (2 * C3)) * lam * (beta - 1) * Ig ≤ 2 * IlapQ := by
      dsimp only [IlapQ, Iuz, Ig, z] at h314 hquot_nonneg ⊢
      exact h314.trans (mul_le_mul_of_nonneg_right hcoeff_le hquot_nonneg)
    have h2 : (beta * b ^ (-beta) / 2) * (2 * IlapQ) ≤ Ilap := by
      rw [← hR_eq]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hquot_ub zero_le_two) hscale.le
    linarith only [mul_le_mul_of_nonneg_left hcomb hscale.le, h2]
  have hz_int_lb : (-R + r) ^ (2 * beta) * Iu ≤ Iuz := by
    dsimp only [Iu, Iuz]; rw [← MeasureTheory.integral_const_mul]
    refine setIntegral_mono_on ((integrableOn_cubeOpen_of_continuousOn
        (hw_c2.continuousOn.mul (hu.continuousOn.pow 2))).const_mul _)
      (integrableOn_zr2b_weight_mul_u_sq d hR hr hb hu)
      (cubeOpen d R).isOpen.measurableSet fun x hx ↦ ?_
    have hz_mem := cubeOpen_subset_cubeClosed d R hx z
    have hpow := Real.rpow_le_rpow (by linarith)
      (by linarith [hz_mem.1] : -R + r ≤ x z + r) (by linarith : 0 ≤ 2 * beta)
    simpa [mul_assoc, mul_left_comm, mul_comm] using
      mul_le_mul_of_nonneg_right hpow (mul_nonneg (hw_pos x).le (sq_nonneg _))
  have hterm1 : C * lam ^ 3 * beta ^ 2 * (beta - 1) * b ^ (-3 * beta) * (-R + r) ^ (2 * beta) *
        Iu ≤ (beta * b ^ (-beta) / 2) *
          ((C1 / 2) * lam ^ 3 * beta ^ 2 * (beta - 1) * b ^ (-2 * beta) * Iuz) := by
    have hC_b : C * beta ^ 2 ≤ (C1 / 4) * beta ^ 3 :=
      mul_le_mul (min_le_left _ _) (by nlinarith) (sq_nonneg beta) (by positivity)
    have hcoeff_b : C * lam ^ 3 * beta ^ 2 * (beta - 1) * b ^ (-3 * beta) ≤
        (C1 / 4) * lam ^ 3 * beta ^ 3 * (beta - 1) * b ^ (-3 * beta) := by
      have hnonneg : 0 ≤ lam ^ 3 * (beta - 1) * b ^ (-3 * beta) := by positivity
      nlinarith [mul_le_mul_of_nonneg_right hC_b hnonneg]
    have hu_nonneg : 0 ≤ Iu := setIntegral_nonneg (cubeOpen d R).isOpen.measurableSet fun _x _ ↦
      mul_nonneg (hw_pos _x).le (sq_nonneg _)
    have hb_3beta : b ^ (-beta) * b ^ (-2 * beta) = b ^ (-3 * beta) := by
      rw [← Real.rpow_add hb_pos]; congr 1; ring
    rw [show (beta * b ^ (-beta) / 2) *
        ((C1 / 2) * lam ^ 3 * beta ^ 2 * (beta - 1) * b ^ (-2 * beta) * Iuz) =
        ((C1 / 4) * lam ^ 3 * beta ^ 3 * (beta - 1) * b ^ (-3 * beta)) * Iuz by
      rw [← hb_3beta]; ring,
      show C * lam ^ 3 * beta ^ 2 * (beta - 1) * b ^ (-3 * beta) * (-R + r) ^ (2 * beta) * Iu =
        (C * lam ^ 3 * beta ^ 2 * (beta - 1) * b ^ (-3 * beta)) *
          ((-R + r) ^ (2 * beta) * Iu) by ring]
    exact (mul_le_mul_of_nonneg_right hcoeff_b
      (mul_nonneg (Real.rpow_nonneg (by linarith) _) hu_nonneg)).trans
      (mul_le_mul_of_nonneg_left hz_int_lb (by dsimp only [C1]; positivity))
  have hterm2 : C * lam * (beta - 1) * b ^ (-beta) * Ig ≤
      (beta * b ^ (-beta) / 2) * ((C1 / (2 * C3)) * lam * (beta - 1) * Ig) := by
    have hC_beta : C ≤ (C1 / (4 * C3)) * beta :=
      (min_le_right _ _).trans (le_mul_of_one_le_right (by positivity) hbeta.le)
    have hgrad_nonneg : 0 ≤ Ig := setIntegral_nonneg
      (cubeOpen d R).isOpen.measurableSet fun _x _ ↦ mul_nonneg (hw_pos _x).le (sq_nonneg _)
    have h1 := mul_le_mul_of_nonneg_right hC_beta
      (by positivity : 0 ≤ lam * (beta - 1) * b ^ (-beta) * Ig)
    rw [show ((C1 / (4 * C3)) * beta) * (lam * (beta - 1) * b ^ (-beta) * Ig) =
      (beta * b ^ (-beta) / 2) * ((C1 / (2 * C3)) * lam * (beta - 1) * Ig) by
      field_simp [hC3_pos.ne']; ring] at h1
    linarith
  dsimp only [C1, C3, Iu, Ig, Ilap, w] at hscaled' hterm1 hterm2 ⊢
  linarith only [hscaled', hterm1, hterm2]

end Papers.arxiv_2104_05870

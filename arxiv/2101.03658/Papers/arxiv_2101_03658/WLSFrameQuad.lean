module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wanting Lu, Heping Wang, "Approximation and
   quadrature by weighted least squares polynomials on the sphere", arXiv:2101.03658,
   https://arxiv.org/abs/2101.03658. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_03658.MZFamily

/-!
# Weighted Least Squares Operator Norm, Frame Theory, Quadrature, and Hyperinterpolation

Formalizes `wlsOp` and its exact Lebesgue constant `(2.23)` (`exists_norm_wlsOp_eq`,
`norm_wlsOp_eq`), Subsection 2.4 (frame `frameElem`, frame operator `frameOp`, dual frame
`dualFrameElem`, frame bounds, least squares quadrature `lsQuadWeight`/`lsQuadrature`,
`(2.24)`, `(2.25)`), and Subsection 2.5 (equivalence between `L_n` and spherical
hyperinterpolation `H_n` when `κ = 1`) of Wanting Lu and Heping Wang, `arXiv:2101.03658`.

## Main declarations

* `Papers.arxiv_2101_03658.wlsOp`, `Papers.arxiv_2101_03658.exists_norm_wlsOp_eq`,
  `Papers.arxiv_2101_03658.norm_wlsOp_eq`
* `Papers.arxiv_2101_03658.frameElem`, `Papers.arxiv_2101_03658.frameOp`,
  `Papers.arxiv_2101_03658.frameOpEquiv`, `Papers.arxiv_2101_03658.dualFrameElem`,
  `Papers.arxiv_2101_03658.dualFrameElem_bounds`,
  `Papers.arxiv_2101_03658.sqrt_smul_dualFrameElem_eq`
* `Papers.arxiv_2101_03658.lsQuadWeight`, `Papers.arxiv_2101_03658.lsQuadrature`,
  `Papers.arxiv_2101_03658.lsQuadrature_eq_integral_wlsPoly`,
  `Papers.arxiv_2101_03658.abs_integral_sub_lsQuadrature_le`
* `Papers.arxiv_2101_03658.hyperinterpOp`,
  `Papers.arxiv_2101_03658.wlsPoly_eq_hyperinterpOp_of_quadratureExact`,
  `Papers.arxiv_2101_03658.wlsPoly_eq_hyperinterpOp_of_condNumber_one`

## Source correspondence

* `main.tex:317-357, 677-680` (`(2.23)`): `wlsOp`,
  `exists_norm_wlsOp_eq`, `norm_wlsOp_eq`, `frameElem`, `frameOp`, `dualFrameElem`, `lsQuadrature`.
* `main.tex:683-709` (`(2.24)`–`(2.25)`):
  `frameOp_discreteKernelCont`, `sqrt_smul_dualFrameElem_eq`, `lsQuadrature_eq_integral_wlsPoly`,
  `abs_integral_sub_lsQuadrature_le`.
* `main.tex:712-795` (§2.5): `hyperinterpOp`,
  `wlsPoly_eq_hyperinterpOp_of_quadratureExact`, `quadratureExact_two_mul_of_isMZLayer_eq`,
  `wlsPoly_eq_hyperinterpOp_of_condNumber_one`.
-/

public section

noncomputable section

namespace Papers.arxiv_2101_03658

open MeasureTheory Metric MvPolynomial Set
open scoped ENNReal Matrix RealInnerProductSpace Topology

private def baseSpherePt (d : ℕ) : Sphere d := ⟨EuclideanSpace.single 0 1, by simp⟩

/-! ### 1. Bounded Linear Operator `wlsOp` and Operator Norm `(2.23)` -/

private def kernelL1 {d n l : ℕ} (x : Fin l → Sphere d) (τ : Fin l → ℝ) (u : Sphere d) : ℝ :=
  ∑ k : Fin l, |discreteKernel d n l x τ (x k) u| * τ k

private lemma exists_max_kernelL1 {d n l : ℕ} (x : Fin l → Sphere d) (τ : Fin l → ℝ) :
    ∃ u₀ : Sphere d, ∀ u : Sphere d,
      kernelL1 (d := d) (n := n) x τ u ≤ kernelL1 (d := d) (n := n) x τ u₀ := by
  have hcont : Continuous (kernelL1 (d := d) (n := n) x τ) := continuous_finsetSum _ fun k _ ↦
    ((continuous_discreteKernel_uncurry d n l x τ).comp
      (continuous_const.prodMk continuous_id)).abs.mul continuous_const
  obtain ⟨u₀, -, hu₀⟩ := isCompact_univ.exists_isMaxOn ⟨baseSpherePt d, Set.mem_univ _⟩
    hcont.continuousOn
  exact ⟨u₀, fun u ↦ hu₀ (Set.mem_univ u)⟩

private lemma norm_wlsPoly_le {d n l : ℕ} {x : Fin l → Sphere d} {τ : Fin l → ℝ}
    (hτ : ∀ k : Fin l, 0 ≤ τ k) {M : ℝ} (hM : ∀ u, kernelL1 (d := d) (n := n) x τ u ≤ M)
    (hM0 : 0 ≤ M) (f : C(Sphere d, ℝ)) : ‖wlsPoly d n l x τ f‖ ≤ M * ‖f‖ := by
  refine (ContinuousMap.norm_le _ (mul_nonneg hM0 (norm_nonneg f))).mpr fun u ↦ ?_
  rw [Real.norm_eq_abs, wlsPoly_eq_sum_kernel]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ k : Fin l, |f (x k) * discreteKernel d n l x τ (x k) u * τ k|
      = ∑ k : Fin l, |f (x k)| * (|discreteKernel d n l x τ (x k) u| * τ k) :=
        Finset.sum_congr rfl fun k _ ↦ by rw [abs_mul, abs_mul, abs_of_nonneg (hτ k), mul_assoc]
    _ ≤ ∑ k : Fin l, ‖f‖ * (|discreteKernel d n l x τ (x k) u| * τ k) :=
        Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right
          (by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm (x k))
          (mul_nonneg (abs_nonneg _) (hτ k))
    _ = ‖f‖ * kernelL1 (d := d) (n := n) x τ u := by rw [← Finset.mul_sum]; rfl
    _ ≤ ‖f‖ * M := mul_le_mul_of_nonneg_left (hM u) (norm_nonneg f)
    _ = M * ‖f‖ := mul_comm _ _

private def wlsLM {d n l : ℕ} (x : Fin l → Sphere d) (τ : Fin l → ℝ) :
    C(Sphere d, ℝ) →ₗ[ℝ] C(Sphere d, ℝ) where
  toFun := wlsPoly d n l x τ
  map_add' f g := by
    ext u; simpa [wlsPoly_eq_lsApprox] using
      congrFun (Quadrature.lsApprox_add τ x (sphereONBFun d n) f g) u
  map_smul' c f := by
    ext u; simpa [wlsPoly_eq_lsApprox] using
      congrFun (Quadrature.lsApprox_smul τ x (sphereONBFun d n) c f) u

/-- Bounded linear weighted least squares operator `L_n : C(𝕊^d, ℝ) →L[ℝ] C(𝕊^d, ℝ)` (`(1.3)`).
-/
def wlsOp (d n l : ℕ) (x : Fin l → Sphere d) (τ : Fin l → ℝ) {A B : ℝ}
    (h : IsMZLayer d n l x τ A B) : C(Sphere d, ℝ) →L[ℝ] C(Sphere d, ℝ) :=
  let u₀ := Classical.choose (exists_max_kernelL1 (d := d) (n := n) x τ)
  (wlsLM x τ).mkContinuous (kernelL1 (d := d) (n := n) x τ u₀) fun f ↦
    show ‖wlsLM x τ f‖ ≤ kernelL1 (d := d) (n := n) x τ u₀ * ‖f‖ from
      norm_wlsPoly_le h.weights_nonneg
        (Classical.choose_spec (exists_max_kernelL1 (d := d) (n := n) x τ))
        (Finset.sum_nonneg fun k _ ↦ mul_nonneg (abs_nonneg _) (h.weights_nonneg k)) f

@[simp]
theorem wlsOp_apply (d n l : ℕ) (x : Fin l → Sphere d) (τ : Fin l → ℝ) {A B : ℝ}
    (h : IsMZLayer d n l x τ A B) (f : C(Sphere d, ℝ)) :
    wlsOp d n l x τ h f = wlsPoly d n l x τ f := by
  dsimp only [wlsOp]
  exact (wlsLM x τ).mkContinuous_apply _ _ f

theorem wlsOp_mem (d n l : ℕ) (x : Fin l → Sphere d) (τ : Fin l → ℝ) {A B : ℝ}
    (h : IsMZLayer d n l x τ A B) (f : C(Sphere d, ℝ)) :
    wlsOp d n l x τ h f ∈ spherePolySubmodule d n := by
  rw [wlsOp_apply]; exact wlsPoly_mem d n l x τ f

theorem wlsOp_eq_self_of_mem {d n l : ℕ} {x : Fin l → Sphere d} {τ : Fin l → ℝ} {A B : ℝ}
    (h : IsMZLayer d n l x τ A B) {p : C(Sphere d, ℝ)} (hp : p ∈ spherePolySubmodule d n) :
    wlsOp d n l x τ h p = p := by rw [wlsOp_apply]; exact wlsPoly_eq_self_of_mem h hp

theorem wlsOp_idem (d n l : ℕ) (x : Fin l → Sphere d) (τ : Fin l → ℝ) {A B : ℝ}
    (h : IsMZLayer d n l x τ A B) (f : C(Sphere d, ℝ)) :
    wlsOp d n l x τ h (wlsOp d n l x τ h f) = wlsOp d n l x τ h f :=
  wlsOp_eq_self_of_mem h (wlsOp_mem d n l x τ h f)

private lemma exists_continuousMap_eq_on_finset {α : Type*} [MetricSpace α] [CompactSpace α]
    (S : Finset α) (s : α → ℝ) (hs : ∀ y ∈ S, |s y| ≤ 1) :
    ∃ f : C(α, ℝ), ‖f‖ ≤ 1 ∧ ∀ y ∈ S, f y = s y := by
  classical
  let pairs := (S ×ˢ S).filter (fun p ↦ p.1 ≠ p.2)
  let r : ℝ := if hp : pairs.Nonempty then (pairs.inf' hp (fun p ↦ dist p.1 p.2)) / 3 else 1
  have hr_pos : 0 < r := by
    by_cases hp : pairs.Nonempty
    · rw [show r = (pairs.inf' hp (fun p ↦ dist p.1 p.2)) / 3 from dite_eq_left hp]
      exact div_pos ((Finset.lt_inf'_iff hp).mpr fun p hp' ↦
        dist_pos.mpr (Finset.mem_filter.mp hp').2) (by norm_num)
    · rw [show r = 1 from dite_eq_right hp]; exact zero_lt_one
  have hsep : ∀ y₁ ∈ S, ∀ y₂ ∈ S, y₁ ≠ y₂ → 3 * r ≤ dist y₁ y₂ := fun y₁ hy₁ y₂ hy₂ hne ↦ by
    have hm : (y₁, y₂) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hy₁, hy₂⟩, hne⟩
    have hr_eq : r = (pairs.inf' ⟨_, hm⟩ (fun p ↦ dist p.1 p.2)) / 3 := dite_eq_left ⟨_, hm⟩
    linarith [Finset.inf'_le (fun p : α × α ↦ dist p.1 p.2) hm]
  let bump : α → C(α, ℝ) := fun y ↦ ⟨fun z ↦ max 0 (1 - dist z y / r),
    continuous_const.max (continuous_const.sub ((continuous_id.dist continuous_const).div_const r))⟩
  have hdisj {y₁ y₂ : α} (hy₁ : y₁ ∈ S) (hy₂ : y₂ ∈ S) (hne : y₁ ≠ y₂) (z : α)
      (h1 : 0 < bump y₁ z) : bump y₂ z = 0 := by
    have hd1 : dist z y₁ < r := by
      change 0 < max 0 (1 - dist z y₁ / r) at h1
      have hpos1 : 0 < 1 - dist z y₁ / r := lt_of_not_ge fun hle ↦ by
        rw [max_eq_left hle] at h1; exact lt_irrefl 0 h1
      linarith [(div_lt_one hr_pos).mp (by linarith)]
    have htri := dist_triangle y₁ z y₂; rw [dist_comm y₁ z] at htri
    exact max_eq_left (by linarith [(one_le_div hr_pos).mpr (by linarith [hsep y₁ hy₁ y₂ hy₂ hne])])
  let f : C(α, ℝ) := ∑ y ∈ S, s y • bump y
  refine ⟨f, (ContinuousMap.norm_le _ zero_le_one).mpr fun z ↦ ?_, fun y₀ hy₀ ↦ ?_⟩
  · rw [Real.norm_eq_abs]
    by_cases hex : ∃ y₀ ∈ S, 0 < bump y₀ z
    · obtain ⟨y₀, hy₀, hpos⟩ := hex
      have hsum : f z = s y₀ * bump y₀ z := by
        simp only [f, ContinuousMap.coe_sum, ContinuousMap.coe_smul, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul]
        exact Finset.sum_eq_single_of_mem y₀ hy₀ fun y hy hne ↦ by
          rw [hdisj hy₀ hy hne.symm z hpos, mul_zero]
      have hbm : bump y₀ z = max 0 (1 - dist z y₀ / r) := rfl
      rw [hsum, hbm, abs_mul, abs_of_nonneg (le_max_left (0 : ℝ) _)]
      exact (mul_le_mul (hs y₀ hy₀) (max_le zero_le_one (sub_le_self _ (div_nonneg dist_nonneg
        hr_pos.le))) (le_max_left _ _) zero_le_one).trans_eq (one_mul 1)
    · push Not at hex
      have hf0 : f z = 0 := by
        simp only [f, ContinuousMap.coe_sum, ContinuousMap.coe_smul, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul]
        exact Finset.sum_eq_zero fun y hy ↦ by
          rw [le_antisymm (hex y hy) (le_max_left _ _), mul_zero]
      simp [hf0]
  · simp only [f, ContinuousMap.coe_sum, ContinuousMap.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
    rw [Finset.sum_eq_single_of_mem y₀ hy₀]
    · simp [bump]
    · intro y hy hne
      have h3 : 3 * r ≤ dist y₀ y := hsep y₀ hy₀ y hy hne.symm
      have hb0 : bump y y₀ = 0 := max_eq_left (by linarith [(one_le_div hr_pos).mpr (by linarith)])
      rw [hb0, mul_zero]

private lemma kernelL1_le_opNorm {d n l : ℕ} {x : Fin l → Sphere d} {τ : Fin l → ℝ} {A B : ℝ}
    (h : IsMZLayer d n l x τ A B) (u : Sphere d) :
    kernelL1 (d := d) (n := n) x τ u ≤ ‖wlsOp d n l x τ h‖ := by
  classical
  have hnn : 0 ≤ kernelL1 (d := d) (n := n) x τ u :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (abs_nonneg _) (h.weights_nonneg k)
  let s : Sphere d → ℝ := fun y ↦ if 0 ≤ discreteKernel d n l x τ y u then 1 else -1
  obtain ⟨f, hf_norm, hf_eq⟩ := exists_continuousMap_eq_on_finset (Finset.image x Finset.univ) s
    fun y _ ↦ by dsimp [s]; split_ifs <;> norm_num
  have hval : wlsPoly d n l x τ f u = kernelL1 (d := d) (n := n) x τ u := by
    rw [wlsPoly_eq_sum_kernel]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hf_eq (x k) (Finset.mem_image_of_mem x (Finset.mem_univ k))]
    dsimp [s]; split_ifs with hk
    · rw [one_mul, abs_of_nonneg hk]
    · rw [neg_one_mul, abs_of_neg (lt_of_not_ge hk)]
  calc kernelL1 (d := d) (n := n) x τ u = |wlsOp d n l x τ h f u| := by
        rw [wlsOp_apply, hval, abs_of_nonneg hnn]
    _ ≤ ‖wlsOp d n l x τ h f‖ := by
        simpa [Real.norm_eq_abs] using (wlsOp d n l x τ h f).norm_coe_le_norm u
    _ ≤ ‖wlsOp d n l x τ h‖ * ‖f‖ := (wlsOp d n l x τ h).le_opNorm f
    _ ≤ ‖wlsOp d n l x τ h‖ * 1 := mul_le_mul_of_nonneg_left hf_norm (norm_nonneg _)
    _ = ‖wlsOp d n l x τ h‖ := mul_one _

/-- Attainment of the operator norm `(2.23)` at a point `u₀ ∈ 𝕊^d`. -/
theorem exists_norm_wlsOp_eq {d n l : ℕ} {x : Fin l → Sphere d} {τ : Fin l → ℝ} {A B : ℝ}
    (h : IsMZLayer d n l x τ A B) : ∃ u₀ : Sphere d,
      ‖wlsOp d n l x τ h‖ = ∑ k : Fin l, |discreteKernel d n l x τ (x k) u₀| * τ k := by
  let u₀ := Classical.choose (exists_max_kernelL1 (d := d) (n := n) x τ)
  have hu₀ := Classical.choose_spec (exists_max_kernelL1 (d := d) (n := n) x τ)
  have hnn : 0 ≤ kernelL1 (d := d) (n := n) x τ u₀ :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (abs_nonneg _) (h.weights_nonneg k)
  refine ⟨u₀, le_antisymm (ContinuousLinearMap.opNorm_le_bound _ hnn fun f ↦ ?_)
    (kernelL1_le_opNorm h u₀)⟩
  rw [wlsOp_apply]; exact norm_wlsPoly_le h.weights_nonneg hu₀ hnn f

/-- Equation `(2.23)`: exact formula for the operator norm of `L_n` on `C(𝕊^d, ℝ)`. -/
theorem norm_wlsOp_eq {d n l : ℕ} {x : Fin l → Sphere d} {τ : Fin l → ℝ} {A B : ℝ}
    (h : IsMZLayer d n l x τ A B) : ‖wlsOp d n l x τ h‖ =
      ⨆ u : Sphere d, ∑ k : Fin l, |discreteKernel d n l x τ (x k) u| * τ k := by
  have : Nonempty (Sphere d) := ⟨baseSpherePt d⟩
  obtain ⟨u₀, hu₀⟩ := exists_norm_wlsOp_eq h
  obtain ⟨u₁, hu₁⟩ := exists_max_kernelL1 (d := d) (n := n) x τ
  exact le_antisymm (hu₀ ▸ le_ciSup ⟨kernelL1 (d := d) (n := n) x τ u₁, by
    rintro _ ⟨u, rfl⟩; exact hu₁ u⟩ u₀) (ciSup_le fun u ↦ kernelL1_le_opNorm h u)

/-! ### 2. Frame Operator `T_n` and Least Squares Quadrature `I_n` (`§2.4`) -/

/-- Frame element `ẽ_{n,k} = √(τ_k) E_n(·, x_k) ∈ Π_n^d` (`main.tex:335-337, 691`). -/
def frameElem (d n l : ℕ) (x : Fin l → Sphere d) (τ : Fin l → ℝ) (k : Fin l) :
    spherePolySubmodule d n :=
  Real.sqrt (τ k) • ⟨reproducingKernelCont d n (x k), reproducingKernelCont_mem d n (x k)⟩

theorem frameElem_def (d n l : ℕ) (x : Fin l → Sphere d) (τ : Fin l → ℝ) (k : Fin l) :
    frameElem d n l x τ k =
      Real.sqrt (τ k) • ⟨reproducingKernelCont d n (x k), reproducingKernelCont_mem d n (x k)⟩ :=
  (rfl)

theorem frameElem_apply (d n l : ℕ) (x : Fin l → Sphere d) (τ : Fin l → ℝ) (k : Fin l)
    (u : Sphere d) : ((frameElem d n l x τ k : spherePolySubmodule d n) : C(Sphere d, ℝ)) u =
      Real.sqrt (τ k) * reproducingKernel d n u (x k) := by simp [frameElem_def]

theorem sphereL2Inner_frameElem {d n l : ℕ} (x : Fin l → Sphere d) (τ : Fin l → ℝ) (k : Fin l)
    (p : spherePolySubmodule d n) : sphereL2Inner d (p : C(Sphere d, ℝ))
        ((frameElem d n l x τ k : spherePolySubmodule d n) : C(Sphere d, ℝ)) =
      Real.sqrt (τ k) * (p : C(Sphere d, ℝ)) (x k) := by
  rw [sphereL2Inner_def]
  have hfun : (fun u ↦ (p : C(Sphere d, ℝ)) u * ((frameElem d n l x τ k :
      spherePolySubmodule d n) : C(Sphere d, ℝ)) u) = fun u ↦ Real.sqrt (τ k) *
      ((p : C(Sphere d, ℝ)) u * reproducingKernel d n (x k) u) := by
    ext u; rw [frameElem_apply, reproducingKernel_symm]; ring
  rw [hfun, integral_const_mul, reproducing_property p.2 (x k)]

theorem sum_sq_sphereL2Inner_frameElem_eq {d n l : ℕ} (x : Fin l → Sphere d) {τ : Fin l → ℝ}
    (hτ : ∀ k : Fin l, 0 ≤ τ k) (p : spherePolySubmodule d n) :
    ∑ k : Fin l, sphereL2Inner d (p : C(Sphere d, ℝ))
        ((frameElem d n l x τ k : spherePolySubmodule d n) : C(Sphere d, ℝ)) ^ 2 =
      discreteNormSq x τ (p : C(Sphere d, ℝ)) := by
  simp_rw [sphereL2Inner_frameElem, mul_pow, Real.sq_sqrt (hτ _)]
  rw [discreteNormSq_eq_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Frame inequality (`main.tex:339-341`): `A ‖p‖₂² ≤ ∑ k ⟨p, ẽ_{n,k}⟩² ≤ B ‖p‖₂²`. -/
theorem frameElem_bounds {d n l : ℕ} {x : Fin l → Sphere d} {τ : Fin l → ℝ} {A B : ℝ}
    (h : IsMZLayer d n l x τ A B) (p : spherePolySubmodule d n) :
    A * sphereL2NormSq d (p : C(Sphere d, ℝ)) ≤ ∑ k : Fin l, sphereL2Inner d (p : C(Sphere d, ℝ))
        ((frameElem d n l x τ k : spherePolySubmodule d n) : C(Sphere d, ℝ)) ^ 2 ∧
      ∑ k : Fin l, sphereL2Inner d (p : C(Sphere d, ℝ)) ((frameElem d n l x τ k :
          spherePolySubmodule d n) : C(Sphere d, ℝ)) ^ 2 ≤
        B * sphereL2NormSq d (p : C(Sphere d, ℝ)) := by
  rw [sum_sq_sphereL2Inner_frameElem_eq x h.weights_nonneg p]
  exact (isMZLayer_iff.mp h).2.2 p.1 p.2

/-- Frame operator `T_n : Π_n^d →ₗ[ℝ] Π_n^d` (`main.tex:341-344, 688-690`). -/
def frameOp (d n l : ℕ) (x : Fin l → Sphere d) (τ : Fin l → ℝ) :
    spherePolySubmodule d n →ₗ[ℝ] spherePolySubmodule d n where
  toFun p := ∑ k : Fin l, sphereL2Inner d (p : C(Sphere d, ℝ))
    ((frameElem d n l x τ k : spherePolySubmodule d n) : C(Sphere d, ℝ)) • frameElem d n l x τ k
  map_add' p q := by
    simp only [Submodule.coe_add, sphereL2Inner_cont_eq_inner_toLp, map_add, inner_add_left,
      add_smul, Finset.sum_add_distrib]
  map_smul' c p := by
    simp only [SetLike.val_smul, sphereL2Inner_cont_eq_inner_toLp, map_smul, inner_smul_left,
      starRingEnd_apply, star_trivial, mul_smul, Finset.smul_sum, RingHom.id_apply]

theorem frameOp_def (d n l : ℕ) (x : Fin l → Sphere d) (τ : Fin l → ℝ)
    (p : spherePolySubmodule d n) : frameOp d n l x τ p = ∑ k : Fin l, sphereL2Inner d
      (p : C(Sphere d, ℝ)) ((frameElem d n l x τ k : spherePolySubmodule d n) : C(Sphere d, ℝ)) •
      frameElem d n l x τ k := (rfl)

/-- Kernel expansion of the frame operator: `T_n p = ∑ k τ_k p(x_k) E_n(·, x_k)`. -/
theorem frameOp_eq_sum_kernel {d n l : ℕ} (x : Fin l → Sphere d) {τ : Fin l → ℝ}
    (hτ : ∀ k : Fin l, 0 ≤ τ k) (p : spherePolySubmodule d n) :
    ((frameOp d n l x τ p : spherePolySubmodule d n) : C(Sphere d, ℝ)) =
      ∑ k : Fin l, (τ k * (p : C(Sphere d, ℝ)) (x k)) • reproducingKernelCont d n (x k) := by
  rw [frameOp_def]; simp_rw [sphereL2Inner_frameElem]
  simp only [frameElem_def, Submodule.coe_sum, Submodule.coe_smul_of_tower]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_smul, show Real.sqrt (τ k) * (p : C(Sphere d, ℝ)) (x k) * Real.sqrt (τ k) =
    τ k * (p : C(Sphere d, ℝ)) (x k) by rw [mul_right_comm, Real.mul_self_sqrt (hτ k)]]

theorem sphereL2Inner_frameOp_self {d n l : ℕ} (x : Fin l → Sphere d) (τ : Fin l → ℝ)
    (p : spherePolySubmodule d n) : sphereL2Inner d
      ((frameOp d n l x τ p : spherePolySubmodule d n) : C(Sphere d, ℝ)) (p : C(Sphere d, ℝ)) =
      ∑ k : Fin l, sphereL2Inner d (p : C(Sphere d, ℝ))
        ((frameElem d n l x τ k : spherePolySubmodule d n) : C(Sphere d, ℝ)) ^ 2 := by
  simp only [frameOp_def, Submodule.coe_sum, Submodule.coe_smul_of_tower,
    sphereL2Inner_cont_eq_inner_toLp, map_sum, map_smul, sum_inner, inner_smul_left,
    starRingEnd_apply, star_trivial]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [real_inner_comm, sq]

theorem frameOp_symm {d n l : ℕ} (x : Fin l → Sphere d) (τ : Fin l → ℝ)
    (p q : spherePolySubmodule d n) : sphereL2Inner d
      ((frameOp d n l x τ p : spherePolySubmodule d n) : C(Sphere d, ℝ)) (q : C(Sphere d, ℝ)) =
      sphereL2Inner d (p : C(Sphere d, ℝ))
        ((frameOp d n l x τ q : spherePolySubmodule d n) : C(Sphere d, ℝ)) := by
  simp only [frameOp_def, Submodule.coe_sum, Submodule.coe_smul_of_tower,
    sphereL2Inner_cont_eq_inner_toLp, map_sum, map_smul, sum_inner, inner_sum, inner_smul_left,
    inner_smul_right, starRingEnd_apply, star_trivial]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [real_inner_comm (ContinuousMap.toLp 2 (sphereMeasure d) ℝ
    ((frameElem d n l x τ k : spherePolySubmodule d n) : C(Sphere d, ℝ))),
    real_inner_comm (ContinuousMap.toLp 2 (sphereMeasure d) ℝ (q : C(Sphere d, ℝ)))]
  ring

theorem frameOp_injective {d n l : ℕ} {x : Fin l → Sphere d} {τ : Fin l → ℝ} {A B : ℝ}
    (h : IsMZLayer d n l x τ A B) : Function.Injective (frameOp d n l x τ) := by
  rw [injective_iff_map_eq_zero]; intro p hp
  have h0 : sphereL2Inner d ((frameOp d n l x τ p : spherePolySubmodule d n) : C(Sphere d, ℝ))
      (p : C(Sphere d, ℝ)) = 0 := by
    rw [hp, Submodule.coe_zero, sphereL2Inner_cont_eq_inner_toLp, map_zero, inner_zero_left]
  rw [sphereL2Inner_frameOp_self, sum_sq_sphereL2Inner_frameElem_eq x h.weights_nonneg p] at h0
  exact Subtype.ext (h.eq_zero_of_discreteNormSq_eq_zero p.2 h0)

/-- Invertible frame operator `T_n : Π_n^d ≃ₗ[ℝ] Π_n^d` under `IsMZLayer` (`main.tex:345`). -/
def frameOpEquiv (d n l : ℕ) (x : Fin l → Sphere d) (τ : Fin l → ℝ) {A B : ℝ}
    (h : IsMZLayer d n l x τ A B) : spherePolySubmodule d n ≃ₗ[ℝ] spherePolySubmodule d n :=
  LinearEquiv.ofBijective (frameOp d n l x τ)
    ⟨frameOp_injective h, LinearMap.injective_iff_surjective.mp (frameOp_injective h)⟩

theorem frameOpEquiv_def (d n l : ℕ) (x : Fin l → Sphere d) (τ : Fin l → ℝ) {A B : ℝ}
    (h : IsMZLayer d n l x τ A B) (p : spherePolySubmodule d n) :
    frameOpEquiv d n l x τ h p = frameOp d n l x τ p := (rfl)

@[simp]
theorem frameOpEquiv_apply (d n l : ℕ) (x : Fin l → Sphere d) (τ : Fin l → ℝ) {A B : ℝ}
    (h : IsMZLayer d n l x τ A B) (p : spherePolySubmodule d n) :
    frameOpEquiv d n l x τ h p = frameOp d n l x τ p := (rfl)

theorem frameOpEquiv_symm_symm {d n l : ℕ} {x : Fin l → Sphere d} {τ : Fin l → ℝ} {A B : ℝ}
    (h : IsMZLayer d n l x τ A B) (p q : spherePolySubmodule d n) :
    sphereL2Inner d (((frameOpEquiv d n l x τ h).symm p : spherePolySubmodule d n) : C(Sphere d, ℝ))
        (q : C(Sphere d, ℝ)) = sphereL2Inner d (p : C(Sphere d, ℝ))
          (((frameOpEquiv d n l x τ h).symm q : spherePolySubmodule d n) : C(Sphere d, ℝ)) := by
  let p' := (frameOpEquiv d n l x τ h).symm p
  let q' := (frameOpEquiv d n l x τ h).symm q
  change sphereL2Inner d (p' : C(Sphere d, ℝ)) (q : C(Sphere d, ℝ)) =
    sphereL2Inner d (p : C(Sphere d, ℝ)) (q' : C(Sphere d, ℝ))
  conv_lhs => rw [← (frameOpEquiv d n l x τ h).apply_symm_apply q, frameOpEquiv_apply]
  conv_rhs => rw [← (frameOpEquiv d n l x τ h).apply_symm_apply p, frameOpEquiv_apply]
  exact (frameOp_symm x τ p' q').symm

/-- Dual frame element `e_{n,k} = T_n⁻¹(ẽ_{n,k}) ∈ Π_n^d` (`main.tex:346, 692`). -/
def dualFrameElem (d n l : ℕ) (x : Fin l → Sphere d) (τ : Fin l → ℝ) {A B : ℝ}
    (h : IsMZLayer d n l x τ A B) (k : Fin l) : spherePolySubmodule d n :=
  (frameOpEquiv d n l x τ h).symm (frameElem d n l x τ k)

theorem dualFrameElem_def (d n l : ℕ) (x : Fin l → Sphere d) (τ : Fin l → ℝ) {A B : ℝ}
    (h : IsMZLayer d n l x τ A B) (k : Fin l) :
    dualFrameElem d n l x τ h k = (frameOpEquiv d n l x τ h).symm (frameElem d n l x τ k) := (rfl)

/-- Dual-frame reconstruction formula (`main.tex:348-350`): `p = ∑ k √(τ_k) p(x_k) e_{n,k}`. -/
theorem eq_sum_dualFrameElem {d n l : ℕ} {x : Fin l → Sphere d} {τ : Fin l → ℝ} {A B : ℝ}
    (h : IsMZLayer d n l x τ A B) (p : spherePolySubmodule d n) :
    p = ∑ k : Fin l, (Real.sqrt (τ k) * (p : C(Sphere d, ℝ)) (x k)) •
      dualFrameElem d n l x τ h k := by
  have h1 := congrArg (frameOpEquiv d n l x τ h).symm (frameOp_def d n l x τ p)
  rw [← frameOpEquiv_def d n l x τ h, LinearEquiv.symm_apply_apply, map_sum] at h1
  exact h1.trans (Finset.sum_congr rfl fun k _ ↦ by
    rw [map_smul, sphereL2Inner_frameElem, dualFrameElem_def])

/-- Dual frame inequality (`main.tex:347-348`): `B⁻¹ ‖p‖₂² ≤ ∑ k ⟨p, e_{n,k}⟩² ≤ A⁻¹ ‖p‖₂²`. -/
theorem dualFrameElem_bounds {d n l : ℕ} {x : Fin l → Sphere d} {τ : Fin l → ℝ} {A B : ℝ}
    (h : IsMZLayer d n l x τ A B) (p : spherePolySubmodule d n) :
    B⁻¹ * sphereL2NormSq d (p : C(Sphere d, ℝ)) ≤ ∑ k : Fin l, sphereL2Inner d (p : C(Sphere d, ℝ))
        ((dualFrameElem d n l x τ h k : spherePolySubmodule d n) : C(Sphere d, ℝ)) ^ 2 ∧
      ∑ k : Fin l, sphereL2Inner d (p : C(Sphere d, ℝ)) ((dualFrameElem d n l x τ h k :
          spherePolySubmodule d n) : C(Sphere d, ℝ)) ^ 2 ≤
        A⁻¹ * sphereL2NormSq d (p : C(Sphere d, ℝ)) := by
  let q := (frameOpEquiv d n l x τ h).symm p
  have hq_T : frameOp d n l x τ q = p := (frameOpEquiv d n l x τ h).apply_symm_apply p
  have hsum_eq : ∑ k : Fin l, sphereL2Inner d (p : C(Sphere d, ℝ))
        ((dualFrameElem d n l x τ h k : spherePolySubmodule d n) : C(Sphere d, ℝ)) ^ 2 =
      sphereL2Inner d (p : C(Sphere d, ℝ)) (q : C(Sphere d, ℝ)) := by
    have hterm (k : Fin l) : sphereL2Inner d (p : C(Sphere d, ℝ))
          ((dualFrameElem d n l x τ h k : spherePolySubmodule d n) : C(Sphere d, ℝ)) =
        sphereL2Inner d (q : C(Sphere d, ℝ))
          ((frameElem d n l x τ k : spherePolySubmodule d n) : C(Sphere d, ℝ)) := by
      rw [dualFrameElem_def]; exact (frameOpEquiv_symm_symm h p (frameElem d n l x τ k)).symm
    simp_rw [hterm, ← sphereL2Inner_frameOp_self, hq_T]
  rw [hsum_eq]
  have hp_nn := sphereL2NormSq_nonneg d (p : C(Sphere d, ℝ))
  have hq_nn : 0 ≤ sphereL2Inner d (p : C(Sphere d, ℝ)) (q : C(Sphere d, ℝ)) := by
    rw [← hq_T, sphereL2Inner_frameOp_self]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hcs_L2 (u v : spherePolySubmodule d n) :
      sphereL2Inner d (u : C(Sphere d, ℝ)) (v : C(Sphere d, ℝ)) ^ 2 ≤
        sphereL2NormSq d (u : C(Sphere d, ℝ)) * sphereL2NormSq d (v : C(Sphere d, ℝ)) := by
    rw [sphereL2Inner_cont_eq_inner_toLp, sphereL2NormSq_cont_eq_norm_sq_toLp,
      sphereL2NormSq_cont_eq_norm_sq_toLp, ← sq_abs, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
  constructor
  · have hpp : sphereL2NormSq d (p : C(Sphere d, ℝ)) =
        sphereL2Inner d ((frameOp d n l x τ q : spherePolySubmodule d n) : C(Sphere d, ℝ))
          (p : C(Sphere d, ℝ)) := by rw [hq_T, sphereL2NormSq_eq_inner]
    have hmid : sphereL2NormSq d (p : C(Sphere d, ℝ)) = ∑ k : Fin l, sphereL2Inner d
        (p : C(Sphere d, ℝ)) ((frameElem d n l x τ k : spherePolySubmodule d n) :
        C(Sphere d, ℝ)) * sphereL2Inner d (q : C(Sphere d, ℝ))
        ((frameElem d n l x τ k : spherePolySubmodule d n) : C(Sphere d, ℝ)) := by
      rw [hpp]
      simp only [frameOp_def, Submodule.coe_sum, Submodule.coe_smul_of_tower,
        sphereL2Inner_cont_eq_inner_toLp, map_sum, map_smul, sum_inner, inner_smul_left,
        starRingEnd_apply, star_trivial]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [mul_comm]
      congr 1; exact real_inner_comm _ _
    have hq_sq : ∑ k : Fin l, sphereL2Inner d (q : C(Sphere d, ℝ))
        ((frameElem d n l x τ k : spherePolySubmodule d n) : C(Sphere d, ℝ)) ^ 2 =
        sphereL2Inner d (p : C(Sphere d, ℝ)) (q : C(Sphere d, ℝ)) := by
      rw [← sphereL2Inner_frameOp_self, hq_T]
    have hcs_frame : sphereL2NormSq d (p : C(Sphere d, ℝ)) ^ 2 ≤ (∑ k : Fin l, sphereL2Inner d
        (p : C(Sphere d, ℝ)) ((frameElem d n l x τ k : spherePolySubmodule d n) :
        C(Sphere d, ℝ)) ^ 2) * sphereL2Inner d (p : C(Sphere d, ℝ)) (q : C(Sphere d, ℝ)) := by
      rw [hmid]; exact (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _).trans_eq (by rw [hq_sq])
    rcases eq_or_lt_of_le hp_nn with hp0 | hp_pos
    · rw [← hp0, mul_zero]; exact hq_nn
    · have hbd := hcs_frame.trans (mul_le_mul_of_nonneg_right (frameElem_bounds h p).2 hq_nn)
      have hdiv : B⁻¹ * sphereL2NormSq d (p : C(Sphere d, ℝ)) *
            (B * sphereL2NormSq d (p : C(Sphere d, ℝ))) ≤
          sphereL2Inner d (p : C(Sphere d, ℝ)) (q : C(Sphere d, ℝ)) *
            (B * sphereL2NormSq d (p : C(Sphere d, ℝ))) := by
        calc _ = sphereL2NormSq d (p : C(Sphere d, ℝ)) ^ 2 := by field_simp [h.upper_pos.ne']
          _ ≤ _ := hbd.trans_eq (mul_comm _ _)
      exact le_of_mul_le_mul_right hdiv (mul_pos h.upper_pos hp_pos)
  · have hq_frame := (frameElem_bounds h q).1
    rw [← sphereL2Inner_frameOp_self, hq_T] at hq_frame
    rcases eq_or_lt_of_le (sphereL2NormSq_nonneg d (q : C(Sphere d, ℝ))) with hq0 | hq_pos
    · have hc := hcs_L2 p q; rw [← hq0, mul_zero] at hc
      rw [sq_eq_zero_iff.mp (le_antisymm hc (sq_nonneg _))]
      exact mul_nonneg (inv_nonneg.mpr h.lower_pos.le) hp_nn
    · have hpq_pos : 0 < sphereL2Inner d (p : C(Sphere d, ℝ)) (q : C(Sphere d, ℝ)) :=
        (mul_pos h.lower_pos hq_pos).trans_le hq_frame
      have hAq : A * sphereL2Inner d (p : C(Sphere d, ℝ)) (q : C(Sphere d, ℝ)) ^ 2 ≤
          sphereL2Inner d (p : C(Sphere d, ℝ)) (q : C(Sphere d, ℝ)) *
            sphereL2NormSq d (p : C(Sphere d, ℝ)) := by
        calc _ ≤ A * (sphereL2NormSq d (p : C(Sphere d, ℝ)) *
                sphereL2NormSq d (q : C(Sphere d, ℝ))) :=
              mul_le_mul_of_nonneg_left (hcs_L2 p q) h.lower_pos.le
          _ = sphereL2NormSq d (p : C(Sphere d, ℝ)) *
                (A * sphereL2NormSq d (q : C(Sphere d, ℝ))) := by ring
          _ ≤ _ := (mul_le_mul_of_nonneg_left hq_frame hp_nn).trans_eq (mul_comm _ _)
      have hmul : A * sphereL2Inner d (p : C(Sphere d, ℝ)) (q : C(Sphere d, ℝ)) ≤
          sphereL2NormSq d (p : C(Sphere d, ℝ)) :=
        le_of_mul_le_mul_right (by linarith [sq (sphereL2Inner d (p : C(Sphere d, ℝ))
          (q : C(Sphere d, ℝ)))]) hpq_pos
      calc sphereL2Inner d (p : C(Sphere d, ℝ)) (q : C(Sphere d, ℝ))
          = A⁻¹ * (A * sphereL2Inner d (p : C(Sphere d, ℝ)) (q : C(Sphere d, ℝ))) := by
            field_simp [h.lower_pos.ne']
        _ ≤ A⁻¹ * sphereL2NormSq d (p : C(Sphere d, ℝ)) :=
            mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr h.lower_pos.le)

/-- Key frame-kernel identity (`main.tex:701-702`): `T_n(D_n(·, v)) = E_n(·, v)`. -/
theorem frameOp_discreteKernelCont {d n l : ℕ} {x : Fin l → Sphere d} {τ : Fin l → ℝ} {A B : ℝ}
    (h : IsMZLayer d n l x τ A B) (v : Sphere d) :
    frameOp d n l x τ ⟨discreteKernelCont d n l x τ v, discreteKernelCont_mem d n l x τ v⟩ =
      ⟨reproducingKernelCont d n v, reproducingKernelCont_mem d n v⟩ := by
  ext u
  have heq := congrArg (fun f : C(Sphere d, ℝ) ↦ f u) (frameOp_eq_sum_kernel x h.weights_nonneg
    ⟨discreteKernelCont d n l x τ v, discreteKernelCont_mem d n l x τ v⟩)
  simp only [ContinuousMap.coe_sum, ContinuousMap.coe_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, discreteKernelCont_apply, reproducingKernelCont_apply] at heq
  rw [heq]
  have hrhs : ∑ k : Fin l, τ k * discreteKernel d n l x τ (x k) v * reproducingKernel d n u (x k) =
      wlsPoly d n l x τ (reproducingKernelCont d n u) v := by
    rw [wlsPoly_eq_sum_kernel]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [reproducingKernelCont_apply, reproducingKernel_symm]; ring
  rw [hrhs, wlsPoly_eq_self_of_mem h (reproducingKernelCont_mem d n u)]
  simp only [reproducingKernelCont_apply, reproducingKernel_symm]

/-- Key dual-frame identity (`main.tex:699-706`): `√(τ_k) e_{n,k} = τ_k D_n(·, x_k)`. -/
theorem sqrt_smul_dualFrameElem_eq {d n l : ℕ} {x : Fin l → Sphere d} {τ : Fin l → ℝ} {A B : ℝ}
    (h : IsMZLayer d n l x τ A B) (k : Fin l) : Real.sqrt (τ k) • dualFrameElem d n l x τ h k =
      τ k • ⟨discreteKernelCont d n l x τ (x k), discreteKernelCont_mem d n l x τ (x k)⟩ := by
  apply (frameOpEquiv d n l x τ h).injective
  rw [map_smul, map_smul, dualFrameElem_def, (frameOpEquiv d n l x τ h).apply_symm_apply,
    frameOpEquiv_apply, frameOp_discreteKernelCont h (x k), frameElem_def, smul_smul,
    Real.mul_self_sqrt (h.weights_nonneg k)]

/-- Least squares quadrature weight `w_{n,k} = √(τ_k) ∫ e_{n,k} dσ` (`main.tex:352-353`). -/
def lsQuadWeight (d n l : ℕ) (x : Fin l → Sphere d) (τ : Fin l → ℝ) {A B : ℝ}
    (h : IsMZLayer d n l x τ A B) (k : Fin l) : ℝ :=
  Real.sqrt (τ k) * ∫ u : Sphere d,
    ((dualFrameElem d n l x τ h k : spherePolySubmodule d n) : C(Sphere d, ℝ)) u ∂sphereMeasure d

theorem lsQuadWeight_def (d n l : ℕ) (x : Fin l → Sphere d) (τ : Fin l → ℝ) {A B : ℝ}
    (h : IsMZLayer d n l x τ A B) (k : Fin l) : lsQuadWeight d n l x τ h k = Real.sqrt (τ k) *
      ∫ u : Sphere d, ((dualFrameElem d n l x τ h k : spherePolySubmodule d n) :
        C(Sphere d, ℝ)) u ∂sphereMeasure d := (rfl)

theorem lsQuadWeight_eq_mul_integral_discreteKernel {d n l : ℕ} {x : Fin l → Sphere d}
    {τ : Fin l → ℝ} {A B : ℝ} (h : IsMZLayer d n l x τ A B) (k : Fin l) :
    lsQuadWeight d n l x τ h k =
      τ k * ∫ u : Sphere d, discreteKernel d n l x τ (x k) u ∂sphereMeasure d := by
  have hev : ∀ u : Sphere d, Real.sqrt (τ k) *
        ((dualFrameElem d n l x τ h k : spherePolySubmodule d n) : C(Sphere d, ℝ)) u =
      τ k * discreteKernel d n l x τ (x k) u := fun u ↦ by
    have hpt := congrArg (fun p : spherePolySubmodule d n ↦ (p : C(Sphere d, ℝ)) u)
      (sqrt_smul_dualFrameElem_eq h k)
    simp only [SetLike.val_smul, ContinuousMap.smul_apply, smul_eq_mul,
      discreteKernelCont_apply] at hpt
    rw [hpt, discreteKernel_symm]
  rw [lsQuadWeight_def, ← integral_const_mul, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ hev)

/-- Least squares quadrature rule `I_n(f) = ∑ k w_{n,k} f(x_k)` (`main.tex:355, 696`). -/
def lsQuadrature (d n l : ℕ) (x : Fin l → Sphere d) (τ : Fin l → ℝ) {A B : ℝ}
    (h : IsMZLayer d n l x τ A B) (f : Sphere d → ℝ) : ℝ :=
  ∑ k : Fin l, lsQuadWeight d n l x τ h k * f (x k)

theorem lsQuadrature_def (d n l : ℕ) (x : Fin l → Sphere d) (τ : Fin l → ℝ) {A B : ℝ}
    (h : IsMZLayer d n l x τ A B) (f : Sphere d → ℝ) :
    lsQuadrature d n l x τ h f = ∑ k : Fin l, lsQuadWeight d n l x τ h k * f (x k) := (rfl)

@[simp]
theorem lsQuadrature_apply (d n l : ℕ) (x : Fin l → Sphere d) (τ : Fin l → ℝ) {A B : ℝ}
    (h : IsMZLayer d n l x τ A B) (f : Sphere d → ℝ) :
    lsQuadrature d n l x τ h f = ∑ k : Fin l, lsQuadWeight d n l x τ h k * f (x k) := (rfl)

/-- Equation `(2.24)` (kernel-integral form). -/
theorem lsQuadrature_eq_sum_kernel {d n l : ℕ} {x : Fin l → Sphere d} {τ : Fin l → ℝ} {A B : ℝ}
    (h : IsMZLayer d n l x τ A B) (f : Sphere d → ℝ) : lsQuadrature d n l x τ h f =
      ∑ k : Fin l, f (x k) * τ k *
        ∫ u : Sphere d, discreteKernel d n l x τ (x k) u ∂sphereMeasure d := by
  rw [lsQuadrature_def]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [lsQuadWeight_eq_mul_integral_discreteKernel]; ring

/-- Equation `(2.24)`: `I_n(f) = ∫ L_n f dσ`. -/
theorem lsQuadrature_eq_integral_wlsPoly {d n l : ℕ} {x : Fin l → Sphere d} {τ : Fin l → ℝ}
    {A B : ℝ} (h : IsMZLayer d n l x τ A B) (f : C(Sphere d, ℝ)) :
    lsQuadrature d n l x τ h f = ∫ u : Sphere d, wlsPoly d n l x τ f u ∂sphereMeasure d := by
  rw [lsQuadrature_eq_sum_kernel]; simp_rw [wlsPoly_eq_sum_kernel]
  have hint (k : Fin l) :
      Integrable (fun u : Sphere d ↦ f (x k) * discreteKernel d n l x τ (x k) u * τ k)
        (sphereMeasure d) :=
    ((continuous_const.mul ((continuous_discreteKernel_uncurry d n l x τ).comp
      (continuous_const.prodMk continuous_id))).mul
      continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_finsetSum Finset.univ fun k _ ↦ hint k]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hfac : (fun u ↦ f (x k) * discreteKernel d n l x τ (x k) u * τ k) =
      fun u ↦ (f (x k) * τ k) * discreteKernel d n l x τ (x k) u := funext fun _ ↦ by ring
  rw [hfac, integral_const_mul]

/-- Exactness of least squares quadrature on `Π_n^d`: `I_n(p) = ∫ p dσ` for `p ∈ Π_n^d`. -/
theorem lsQuadrature_eq_integral_of_mem {d n l : ℕ} {x : Fin l → Sphere d} {τ : Fin l → ℝ}
    {A B : ℝ} (h : IsMZLayer d n l x τ A B) {p : C(Sphere d, ℝ)}
    (hp : p ∈ spherePolySubmodule d n) :
    lsQuadrature d n l x τ h p = ∫ u : Sphere d, p u ∂sphereMeasure d := by
  rw [lsQuadrature_eq_integral_wlsPoly h p, wlsPoly_eq_self_of_mem h hp]

/-- Equation `(2.25)`: `|∫ f dσ - I_n(f)| ≤ ∫ |f - L_n f| dσ ≤ ‖f - L_n f‖₂`. -/
theorem abs_integral_sub_lsQuadrature_le {d n l : ℕ} {x : Fin l → Sphere d} {τ : Fin l → ℝ}
    {A B : ℝ} (h : IsMZLayer d n l x τ A B) (f : C(Sphere d, ℝ)) :
    |(∫ u : Sphere d, f u ∂sphereMeasure d) - lsQuadrature d n l x τ h f| ≤
        ∫ u : Sphere d, |f u - wlsPoly d n l x τ f u| ∂sphereMeasure d ∧
      ∫ u : Sphere d, |f u - wlsPoly d n l x τ f u| ∂sphereMeasure d ≤
        ‖ContinuousMap.toLp 2 (sphereMeasure d) ℝ (f - wlsPoly d n l x τ f)‖ := by
  let g := f - wlsPoly d n l x τ f
  let gAbs : C(Sphere d, ℝ) := ⟨fun u ↦ |g u|, g.continuous.abs⟩
  have hf_int : Integrable (fun u : Sphere d ↦ f u) (sphereMeasure d) :=
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hw_int : Integrable (fun u : Sphere d ↦ wlsPoly d n l x τ f u) (sphereMeasure d) :=
    (wlsPoly d n l x τ f).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  constructor
  · rw [lsQuadrature_eq_integral_wlsPoly h f, ← integral_sub hf_int hw_int]
    simpa [Real.norm_eq_abs] using
      norm_integral_le_integral_norm (fun u ↦ f u - wlsPoly d n l x τ f u)
  · have hinner : ∫ u : Sphere d, |f u - wlsPoly d n l x τ f u| ∂sphereMeasure d =
        ⟪ContinuousMap.toLp 2 (sphereMeasure d) ℝ gAbs,
          ContinuousMap.toLp 2 (sphereMeasure d) ℝ (1 : C(Sphere d, ℝ))⟫ := by
      rw [← sphereL2Inner_cont_eq_inner_toLp, sphereL2Inner_def]; simp [gAbs, g]
    have h1_norm : ‖ContinuousMap.toLp 2 (sphereMeasure d) ℝ (1 : C(Sphere d, ℝ))‖ = 1 :=
      (sq_eq_one_iff.mp (by
        rw [← sphereL2NormSq_cont_eq_norm_sq_toLp, sphereL2NormSq_one])).resolve_right
        (by linarith [norm_nonneg (ContinuousMap.toLp 2 (sphereMeasure d) ℝ (1 : C(Sphere d, ℝ)))])
    have hAbs_norm : ‖ContinuousMap.toLp 2 (sphereMeasure d) ℝ gAbs‖ =
        ‖ContinuousMap.toLp 2 (sphereMeasure d) ℝ g‖ := by
      have hsq : ‖ContinuousMap.toLp 2 (sphereMeasure d) ℝ gAbs‖ ^ 2 =
          ‖ContinuousMap.toLp 2 (sphereMeasure d) ℝ g‖ ^ 2 := by
        rw [← sphereL2NormSq_cont_eq_norm_sq_toLp, ← sphereL2NormSq_cont_eq_norm_sq_toLp,
          sphereL2NormSq_def, sphereL2NormSq_def]
        exact integral_congr_ae (ae_of_all _ fun u ↦ by simp [gAbs])
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    rw [hinner]
    calc _ ≤ ‖ContinuousMap.toLp 2 (sphereMeasure d) ℝ gAbs‖ *
            ‖ContinuousMap.toLp 2 (sphereMeasure d) ℝ (1 : C(Sphere d, ℝ))‖ :=
          real_inner_le_norm _ _
      _ = ‖ContinuousMap.toLp 2 (sphereMeasure d) ℝ g‖ := by rw [hAbs_norm, h1_norm, mul_one]

/-! ### 3. Equivalence Between Weighted Least Squares and Hyperinterpolation (`§2.5`) -/

/-- Spherical hyperinterpolation operator `H_n f = ∑ k τ'_k f(x_k) E_n(·, x_k)` (`§2.5`). -/
def hyperinterpOp (d n l : ℕ) (x : Fin l → Sphere d) (τ' : Fin l → ℝ)
    (f : C(Sphere d, ℝ)) : C(Sphere d, ℝ) :=
  ∑ k : Fin l, (τ' k * f (x k)) • reproducingKernelCont d n (x k)

theorem hyperinterpOp_def (d n l : ℕ) (x : Fin l → Sphere d) (τ' : Fin l → ℝ)
    (f : C(Sphere d, ℝ)) : hyperinterpOp d n l x τ' f =
      ∑ k : Fin l, (τ' k * f (x k)) • reproducingKernelCont d n (x k) := (rfl)

theorem hyperinterpOp_apply (d n l : ℕ) (x : Fin l → Sphere d) (τ' : Fin l → ℝ)
    (f : C(Sphere d, ℝ)) (u : Sphere d) :
    hyperinterpOp d n l x τ' f u = ∑ k : Fin l, τ' k * f (x k) * reproducingKernel d n u (x k) := by
  simp [hyperinterpOp_def, mul_assoc]

theorem hyperinterpOp_mem (d n l : ℕ) (x : Fin l → Sphere d) (τ' : Fin l → ℝ)
    (f : C(Sphere d, ℝ)) : hyperinterpOp d n l x τ' f ∈ spherePolySubmodule d n :=
  Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (reproducingKernelCont_mem d n (x k))

theorem hyperinterpOp_eq_hyperinterp (d n l : ℕ) (x : Fin l → Sphere d) (τ' : Fin l → ℝ)
    (f : C(Sphere d, ℝ)) : (hyperinterpOp d n l x τ' f : Sphere d → ℝ) =
      Quadrature.hyperinterp τ' x (sphereONBFun d n) f := by
  ext u; rw [hyperinterpOp_apply, Quadrature.hyperinterp_apply]
  have hker (k : Fin l) : reproducingKernel d n u (x k) =
      ∑ j, sphereONBCont d n j u * sphereONBCont d n j (x k) := by
    simp_rw [sphereONBCont_def]
    exact reproducingKernel_eq_sum_onb d n
      (stdOrthonormalBasis ℝ (spherePolyLpSubmodule d n)) u (x k)
  simp_rw [hker, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Quadrature.quadInner_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ ↦ by simp only [sphereONBFun_apply]; ring

theorem isQuadratureExactOn_spherePoly_iff (d n l : ℕ) (x : Fin l → Sphere d) (τ' : Fin l → ℝ) :
    Quadrature.IsQuadratureExactOn τ' x (sphereMeasure d)
        ((spherePolySubmodule d n).map (ContinuousMap.coeFnLinearMap ℝ)) ↔
      ∀ p ∈ spherePolySubmodule d n, ∀ q ∈ spherePolySubmodule d n,
        ∫ u : Sphere d, p u * q u ∂sphereMeasure d = ∑ k : Fin l, τ' k * p (x k) * q (x k) := by
  rw [Quadrature.isQuadratureExactOn_iff]
  refine ⟨fun h p hp q hq ↦ (h p ⟨p, hp, rfl⟩ q ⟨q, hq, rfl⟩).2.symm, ?_⟩
  rintro h _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
  exact ⟨(p.continuous.mul q.continuous).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _), (h p hp q hq).symm⟩

theorem isQuadratureExactOn_of_exact_two_mul {d n l : ℕ} {x : Fin l → Sphere d} {τ' : Fin l → ℝ}
    (hexact : ∀ q ∈ spherePolySubmodule d (2 * n),
      ∫ u : Sphere d, q u ∂sphereMeasure d = ∑ k : Fin l, τ' k * q (x k)) :
    Quadrature.IsQuadratureExactOn τ' x (sphereMeasure d)
      ((spherePolySubmodule d n).map (ContinuousMap.coeFnLinearMap ℝ)) := by
  rw [isQuadratureExactOn_spherePoly_iff]; intro p hp q hq
  have hpq : p * q ∈ spherePolySubmodule d (2 * n) := by
    simpa [two_mul] using mul_mem_spherePolySubmodule hp hq
  simpa [mul_assoc] using hexact (p * q) hpq

theorem isMZLayer_one_of_quadratureExact {d n l : ℕ} {x : Fin l → Sphere d} {τ' : Fin l → ℝ}
    (hτ : ∀ k : Fin l, 0 < τ' k) (hexact : ∀ q ∈ spherePolySubmodule d (2 * n),
      ∫ u : Sphere d, q u ∂sphereMeasure d = ∑ k : Fin l, τ' k * q (x k)) :
    IsMZLayer d n l x τ' 1 1 := by
  refine isMZLayer_iff.mpr ⟨zero_lt_one, hτ, fun p hp ↦ ?_⟩
  have heq := hexact (p * p) (by simpa [two_mul] using mul_mem_spherePolySubmodule hp hp)
  have hL2 : sphereL2NormSq d p = discreteNormSq x τ' p := by
    rw [sphereL2NormSq_def, discreteNormSq_eq_sum]; simpa [sq, mul_assoc] using heq
  rw [one_mul, hL2]; exact ⟨le_rfl, le_rfl⟩

/-- Direction 1 (`§2.5`): for positive quadrature exact on `Π_{2n}^d`, `L_n f = H_n f`. -/
theorem wlsPoly_eq_hyperinterpOp_of_quadratureExact {d n l : ℕ} {x : Fin l → Sphere d}
    {τ' : Fin l → ℝ} (hτ : ∀ k : Fin l, 0 < τ' k)
    (hexact : ∀ q ∈ spherePolySubmodule d (2 * n),
      ∫ u : Sphere d, q u ∂sphereMeasure d = ∑ k : Fin l, τ' k * q (x k))
    (f : C(Sphere d, ℝ)) : wlsPoly d n l x τ' f = hyperinterpOp d n l x τ' f := by
  have _ := isMZLayer_one_of_quadratureExact hτ hexact
  have hQ : Quadrature.IsQuadratureExactOn τ' x (sphereMeasure d)
      (Submodule.span ℝ (Set.range (sphereONBFun d n))) := by
    rw [span_range_sphereONBFun]; exact isQuadratureExactOn_of_exact_two_mul hexact
  have heq := Quadrature.lsApprox_apply_eq_hyperinterp_of_isQuadOrthonormal
    ((isL2Orthonormal_sphereONBFun d n).isQuadOrthonormal hQ) f
  ext u
  rw [congrFun (wlsPoly_eq_lsApprox d n l x τ' f) u, heq,
    ← congrFun (hyperinterpOp_eq_hyperinterp d n l x τ' f) u]

private lemma exists_add_eq_of_sum_le_two_mul {ι : Type*} (n : ℕ) :
    ∀ k : ℕ, k ≤ 2 * n → ∀ γ : ι →₀ ℕ, γ.sum (fun _ e ↦ e) = k →
      ∃ α β : ι →₀ ℕ, α + β = γ ∧
        α.sum (fun _ e ↦ e) ≤ n ∧ β.sum (fun _ e ↦ e) ≤ n := by
  classical
  intro k hk; induction k with
  | zero => intro γ _; exact ⟨γ, 0, add_zero γ, by omega, by simp⟩
  | succ k ih =>
    intro γ hγ
    by_cases hle : k + 1 ≤ n
    · exact ⟨γ, 0, add_zero γ, by omega, by simp⟩
    · have hne : γ ≠ 0 := fun h0 ↦ by simp [h0] at hγ
      obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hne
      have hi_pos : 0 < γ i := (Finsupp.mem_support_iff.mp hi).bot_lt
      let γ' := γ - Finsupp.single i 1
      have hγ'_add : γ' + Finsupp.single i 1 = γ := by
        ext j; simp only [γ', Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
          Finsupp.single_apply]; split_ifs with hij <;> [subst hij; skip] <;> omega
      have hadd (a b : ι →₀ ℕ) : (a + b).sum (fun _ e ↦ e) =
          a.sum (fun _ e ↦ e) + b.sum (fun _ e ↦ e) :=
        Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
      have hγ'_sum : γ'.sum (fun _ e ↦ e) = k := by
        have hs := hadd γ' (Finsupp.single i 1)
        rw [hγ'_add, hγ, Finsupp.sum_single_index rfl] at hs; omega
      obtain ⟨α, β, hαβ, hα_le, hβ_le⟩ := ih (by omega) γ' hγ'_sum
      have hsum_αβ : α.sum (fun _ e ↦ e) + β.sum (fun _ e ↦ e) = k := by rw [← hadd, hαβ, hγ'_sum]
      rcases (by omega : α.sum (fun _ e ↦ e) < n ∨ β.sum (fun _ e ↦ e) < n) with h1 | h2
      · refine ⟨α + Finsupp.single i 1, β, by rw [add_right_comm, hαβ, hγ'_add], ?_, hβ_le⟩
        rw [hadd, Finsupp.sum_single_index rfl]; omega
      · refine ⟨α, β + Finsupp.single i 1, by rw [← add_assoc, hαβ, hγ'_add], hα_le, ?_⟩
        rw [hadd, Finsupp.sum_single_index rfl]; omega

private lemma mem_span_prod_of_mem_two_mul {d n : ℕ} {q : C(Sphere d, ℝ)}
    (hq : q ∈ spherePolySubmodule d (2 * n)) : q ∈ Submodule.span ℝ {r : C(Sphere d, ℝ) |
      ∃ p₁ ∈ spherePolySubmodule d n, ∃ p₂ ∈ spherePolySubmodule d n, r = p₁ * p₂} := by
  rcases mem_spherePolySubmodule_iff.mp hq with ⟨P, hP, rfl⟩
  rw [P.as_sum, map_sum]; refine Submodule.sum_mem _ fun γ hγ ↦ ?_
  obtain ⟨α, β, hαβ, hα_le, hβ_le⟩ := exists_add_eq_of_sum_le_two_mul n
    (γ.sum fun _ e ↦ e) ((MvPolynomial.le_totalDegree hγ).trans hP) γ rfl
  have hmon : MvPolynomial.monomial γ (P.coeff γ) =
      P.coeff γ • (MvPolynomial.monomial α (1 : ℝ) * MvPolynomial.monomial β (1 : ℝ)) := by
    rw [MvPolynomial.monomial_mul_monomial, one_mul, hαβ, MvPolynomial.smul_monomial,
      smul_eq_mul, mul_one]
  rw [hmon, map_smul, map_mul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨_, mem_spherePolySubmodule_iff.mpr ⟨_, (MvPolynomial.totalDegree_monomial_le α 1).trans hα_le,
      rfl⟩, _, mem_spherePolySubmodule_iff.mpr
      ⟨_, (MvPolynomial.totalDegree_monomial_le β 1).trans hβ_le, rfl⟩, rfl⟩)

/-- Direction 2 (`§2.5`): if `κ = 1` (`IsMZLayer d n l x τ A A`), then `τ_k / A` form a positive
quadrature exact on `Π_{2n}^d`. -/
theorem quadratureExact_two_mul_of_isMZLayer_eq {d n l : ℕ} {x : Fin l → Sphere d}
    {τ : Fin l → ℝ} {A : ℝ} (h : IsMZLayer d n l x τ A A) :
    (∀ k : Fin l, 0 < τ k / A) ∧ ∀ q ∈ spherePolySubmodule d (2 * n),
      ∫ u : Sphere d, q u ∂sphereMeasure d = ∑ k : Fin l, (τ k / A) * q (x k) := by
  have hA := h.lower_pos
  refine ⟨fun k ↦ div_pos (h.weights_pos k) hA, fun q hq ↦ ?_⟩
  have hnorm_eq : ∀ p ∈ spherePolySubmodule d n, discreteNormSq x τ p = A * sphereL2NormSq d p :=
    fun p hp ↦ le_antisymm ((isMZLayer_iff.mp h).2.2 p hp).2 ((isMZLayer_iff.mp h).2.2 p hp).1
  have hbilin (p₁ : C(Sphere d, ℝ)) (hp₁ : p₁ ∈ spherePolySubmodule d n) (p₂ : C(Sphere d, ℝ))
      (hp₂ : p₂ ∈ spherePolySubmodule d n) :
      sphereL2Inner d p₁ p₂ = discreteInner x (fun k ↦ τ k / A) p₁ p₂ := by
    have hL2_pol : sphereL2NormSq d (p₁ + p₂ : C(Sphere d, ℝ)) -
        sphereL2NormSq d (p₁ - p₂ : C(Sphere d, ℝ)) = 4 * sphereL2Inner d p₁ p₂ := by
      simp only [sphereL2NormSq_eq_inner, sphereL2Inner_cont_eq_inner_toLp, map_add, map_sub]
      rw [inner_add_left, inner_add_right, inner_add_right, inner_sub_left, inner_sub_right,
        inner_sub_right, real_inner_comm (ContinuousMap.toLp 2 (sphereMeasure d) ℝ p₂)]
      ring
    have hd_pol : discreteNormSq x τ (p₁ + p₂ : C(Sphere d, ℝ)) -
        discreteNormSq x τ (p₁ - p₂ : C(Sphere d, ℝ)) = 4 * discreteInner x τ p₁ p₂ := by
      simp only [discreteNormSq_eq_sum, discreteInner_apply, ContinuousMap.add_apply,
        ContinuousMap.sub_apply, ← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    have h4 : 4 * discreteInner x τ p₁ p₂ = A * (4 * sphereL2Inner d p₁ p₂) := by
      rw [← hd_pol, hnorm_eq (p₁ + p₂) (add_mem hp₁ hp₂), hnorm_eq (p₁ - p₂) (sub_mem hp₁ hp₂),
        ← mul_sub, hL2_pol]
    have hscaled : discreteInner x (fun k ↦ τ k / A) p₁ p₂ = discreteInner x τ p₁ p₂ / A := by
      simp only [discreteInner_apply, Finset.sum_div]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hscaled]; field_simp [hA.ne']; linarith
  let W : Submodule ℝ C(Sphere d, ℝ) :=
    { carrier := {r | ∫ u : Sphere d, r u ∂sphereMeasure d = ∑ k : Fin l, (τ k / A) * r (x k)}
      zero_mem' := by simp
      add_mem' := fun {r₁ r₂} hr₁ hr₂ ↦ by
        change ∫ u : Sphere d, (r₁ + r₂) u ∂sphereMeasure d =
          ∑ k : Fin l, (τ k / A) * (r₁ + r₂) (x k)
        simp only [ContinuousMap.add_apply, mul_add, Finset.sum_add_distrib]
        rw [integral_add (r₁.continuous.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)) (r₂.continuous.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)), hr₁, hr₂]
      smul_mem' := fun c r hr ↦ by
        change ∫ u : Sphere d, (c • r) u ∂sphereMeasure d = ∑ k : Fin l, (τ k / A) * (c • r) (x k)
        simp only [ContinuousMap.smul_apply, smul_eq_mul]
        rw [integral_const_mul, hr, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by ring }
  have hle : Submodule.span ℝ {r : C(Sphere d, ℝ) | ∃ p₁ ∈ spherePolySubmodule d n,
      ∃ p₂ ∈ spherePolySubmodule d n, r = p₁ * p₂} ≤ W := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨p₁, hp₁, p₂, hp₂, rfl⟩
    have hb := hbilin p₁ hp₁ p₂ hp₂; rw [sphereL2Inner_def, discreteInner_apply] at hb
    simpa [W, mul_assoc] using hb
  exact hle (mem_span_prod_of_mem_two_mul hq)

/-- Direction 2 (`§2.5`): when `κ = 1` (`IsMZLayer d n l x τ A A`), `L_n f = H_n f` with
rescaled weights `τ_k / A`. -/
theorem wlsPoly_eq_hyperinterpOp_of_condNumber_one {d n l : ℕ} {x : Fin l → Sphere d}
    {τ : Fin l → ℝ} {A : ℝ} (h : IsMZLayer d n l x τ A A) (f : C(Sphere d, ℝ)) :
    wlsPoly d n l x τ f = hyperinterpOp d n l x (fun k ↦ τ k / A) f := by
  obtain ⟨hτ', hexact⟩ := quadratureExact_two_mul_of_isMZLayer_eq h
  rw [← wlsPoly_eq_hyperinterpOp_of_quadratureExact hτ' hexact f]
  refine (wlsPoly_eq_of_discreteInner_sub_eq_zero h
    (wlsPoly_mem d n l x (fun k ↦ τ k / A) f) fun p hp ↦ ?_).symm
  have horth' := discreteInner_sub_wlsPoly_eq_zero
    (isMZLayer_one_of_quadratureExact hτ' hexact) f hp
  have hscaled : discreteInner x (fun k ↦ τ k / A)
      (f - wlsPoly d n l x (fun k ↦ τ k / A) f) p =
      discreteInner x τ (f - wlsPoly d n l x (fun k ↦ τ k / A) f) p / A := by
    simp only [discreteInner_apply, Finset.sum_div]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hscaled, div_eq_zero_iff] at horth'
  exact horth'.resolve_right h.lower_pos.ne'

end Papers.arxiv_2101_03658

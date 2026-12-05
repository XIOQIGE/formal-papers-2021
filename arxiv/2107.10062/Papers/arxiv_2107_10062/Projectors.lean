module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nguyen Hieu Thao, Oleg Soloviev, Russell
   Luke, Michel Verhaegen, "Projection methods for high numerical aperture phase retrieval",
   arXiv:2107.10062, https://arxiv.org/abs/2107.10062, DOI:
   https://doi.org/10.1088/1361-6420/ac3322. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Papers.arxiv_2107_10062.Feasibility

/-!
# High-NA Phase Retrieval: Closed-Form Projectors and Projection Algorithms

Formalizes Section 3 (``) and Section 4 (``) of
`arXiv:2107.10062` on canonical `Metric.metricProjSet` and `Metric.nearestPointProj` carriers under
standard Lean axioms: pixelwise $\mathbb{C}^6$ slice geometry, closed-form projectors onto $S_d$,
$D$, $B$, $B^+$, $B_\chi$, $\Omega_0$, $\Omega_d$, $\chi$, $A$, and $A_\chi$, multi-valuedness and
nonconvexity witnesses, and two-set and cyclic projection algorithms.

## Main declarations

* `Papers.arxiv_2107_10062.PixelSlice`, `Papers.arxiv_2107_10062.evalPixelSlice`,
  `Papers.arxiv_2107_10062.pixelSliceLIE`, `Papers.arxiv_2107_10062.sphereSliceSet`,
  `Papers.arxiv_2107_10062.metricProjSet_sphereSet`,
  `Papers.arxiv_2107_10062.metricProjSet_omegaZero`,
  `Papers.arxiv_2107_10062.mem_metricProjSet_omegaDiv_iff`: closed-form single-space projectors.
* `Papers.arxiv_2107_10062.complexArgSet`, `Papers.arxiv_2107_10062.metricProjSet_chiSet`,
  `Papers.arxiv_2107_10062.metricProjSet_prodSetA`,
  `Papers.arxiv_2107_10062.metricProjSet_prodSetAChi`: multi-valued argument, product projectors,
  and nonconvexity of $\Omega_d$, $\chi$, and $A_\chi$.
* `Papers.arxiv_2107_10062.reflectOp`, `Papers.arxiv_2107_10062.apOp`,
  `Papers.arxiv_2107_10062.drOp`, `Papers.arxiv_2107_10062.kmdrOp`,
  `Papers.arxiv_2107_10062.hprOp`, `Papers.arxiv_2107_10062.raarOp`,
  `Papers.arxiv_2107_10062.rrrOp`, `Papers.arxiv_2107_10062.drapOp`,
  `Papers.arxiv_2107_10062.cpOp`, `Papers.arxiv_2107_10062.cdrOp`,
  `Papers.arxiv_2107_10062.craarOp`: two-set and cyclic projection algorithms.

## Source correspondence

`manuscript.tex` (`arXiv:2107.10062`):
* Section 1.1 (``, ``): `reflectOp`.
* Section 3 (``, ``, ``,
  ``, ``, ``, ``, ``,
  ``, ``, ``, ``, ``,
  ``, ``): `PixelSlice`, `evalPixelSlice`,
  `pixelSliceLIE`, `sphereSliceSet`, `sphereSliceSet_eq_sphere`, `image_pixelSliceLIE_sphereSet`,
  `metricProjSet_sphereSliceSet`, `mem_metricProjSet_sphereSet_iff_evalPixelSlice`,
  `metricProjSet_sphereSet`, `metricProjSet_diagSetD`, `nearestPointProj_diagSetD`,
  `metricProjSet_prodSetB`, `metricProjSet_prodSetBPlus`, `metricProjSet_prodSetBChi`,
  `omegaZeroProjCoeff`, `norm_sub_polModulateField_sq_eq`, `metricProjSet_omegaZero`,
  `nearestPointProj_omegaZero`, `metricProjSet_omegaDiv_eq_image`, `mem_metricProjSet_omegaDiv_iff`,
  `complexArgSet`, `re_exp_neg_I_mul_le_norm`, `arg_mem_complexArgSet`, `complexArgSet_zero`,
  `mem_complexArgSet_iff_exp_eq`, `norm_sub_polModulateField_amp_exp_sq`, `metricProjSet_chiSet`,
  `metricProjSet_prodSetA`, `nearestPointProj_prodSetA`, `metricProjSet_prodSetAChi`,
  `not_subsingleton_metricProjSet_omegaDiv_zero`, `not_convex_omegaDiv`,
  `not_subsingleton_metricProjSet_chiSet_zero`, `not_convex_chiSet`,
  `not_subsingleton_metricProjSet_prodSetAChi_zero`, `not_convex_prodSetAChi`.
* Section 4 (``, items `(i)`--`(ix)`, ``):
  `apOp`, `drOp`, `drOp_eq`, `kmdrOp`, `hprOp`, `raarOp`, `raarOp_eq_dr`, `rrrOp`,
  `rrrOp_one_eq_drOp`, `drapOp`, `drapOp_zero_eq_apOp`, `drapOp_one_eq_drOp`,
  `drapOp_prodSetA_eq_convex_comb`, `cpOp`, `cpOp_two_eq_apOp`, `cdrOp`, `cdrOp_two`, `craarOp`,
  `craarOp_two`, `not_subsingleton_apOp_prodSetAChi_prodSetB_zero`.

## Formalization Notes

None in this module (see `README.md#formalization-notes` for manuscript-level notes).
-/

public section

open scoped BigOperators InnerProductSpace Matrix Real

namespace Papers.arxiv_2107_10062

private lemma nearestPointProj_of_metricProjSet_eq_singleton {X : Type*} [PseudoMetricSpace X]
    {S : Set X} {x p : X} (h : Metric.metricProjSet S x = {p}) :
    Metric.nearestPointProj S x = p :=
  (Metric.eq_nearestPointProj_of_mem_unpSet
    (Metric.mem_unpSet_iff.mpr (Metric.hasUniqueNearestPoint_iff.mpr ⟨p, by simp [h]⟩))
    (by simp [h])).symm

/-! ### 1. Pixelwise $\mathbb{C}^6$ Slices and Projection onto $S_d$ -/

/-- Six-channel complex Euclidean slice $\mathbb{C}^6$ at a single spatial pixel $\xi$. -/
abbrev PixelSlice : Type := EuclideanSpace ℂ PolIndex
theorem pixelSlice_def : PixelSlice = EuclideanSpace ℂ PolIndex := by rfl

/-- Evaluation $x[\xi] = (x_c[\xi])_{c \in \mathcal{I}} \in \mathbb{C}^6$ at grid pixel $\xi$. -/
def evalPixelSlice {n : ℕ} (x : HighNAField n) (ξ : Fin n × Fin n) : PixelSlice :=
  WithLp.toLp 2 (fun c ↦ x c ξ)
theorem evalPixelSlice_def {n : ℕ} (x : HighNAField n) (ξ : Fin n × Fin n) :
    evalPixelSlice x ξ = WithLp.toLp 2 (fun c ↦ x c ξ) := by rfl
@[simp, grind =] theorem evalPixelSlice_apply {n : ℕ} (x : HighNAField n) (ξ : Fin n × Fin n)
    (c : PolIndex) : evalPixelSlice x ξ c = x c ξ := by rfl
@[simp] theorem evalPixelSlice_zero {n : ℕ} (ξ : Fin n × Fin n) :
    evalPixelSlice (0 : HighNAField n) ξ = 0 := by ext c; rfl

/-- Squared Euclidean norm $\|x[\xi]\|^2 = \sum_{c \in \mathcal{I}} |x_c[\xi]|^2$. -/
theorem norm_sq_evalPixelSlice {n : ℕ} (x : HighNAField n) (ξ : Fin n × Fin n) :
    ‖evalPixelSlice x ξ‖ ^ 2 = ∑ c : PolIndex, ‖x c ξ‖ ^ 2 :=
  EuclideanSpace.norm_sq_eq (evalPixelSlice x ξ)

/-- Pixel-slice norm $\|M_\varphi(x)[\xi]\| = \mathcal{G}_\varphi(x)[\xi]$. -/
@[simp] theorem norm_evalPixelSlice_propOp {n : ℕ} (φ : Fin n × Fin n → ℝ) (x : HighNAField n)
    (ξ : Fin n × Fin n) : ‖evalPixelSlice (propOp φ x) ξ‖ = propAmp φ x ξ := by
  rw [propAmp_apply, ← norm_sq_evalPixelSlice, Real.sqrt_sq (norm_nonneg _)]

/-- Real linear isometric equivalence $\mathcal{H} \simeq_{\ell i} \prod_{\xi} \mathbb{C}^6$. -/
noncomputable def pixelSliceLIE (n : ℕ) :
    HighNAField n ≃ₗᵢ[ℝ] PiLp 2 (fun _ : Fin n × Fin n ↦ PixelSlice) where
  toFun x := WithLp.toLp 2 (fun ξ ↦ evalPixelSlice x ξ)
  invFun f := WithLp.toLp 2 (fun c ↦ WithLp.toLp 2 (fun ξ ↦ f ξ c))
  map_add' _ _ := by ext ξ c; rfl
  map_smul' _ _ := by ext ξ c; rfl
  left_inv _ := highNAField_ext fun _ _ ↦ rfl
  right_inv _ := by ext ξ c; rfl
  norm_map' x := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [PiLp.norm_sq_eq_of_L2, norm_sq_highNAField, ← Finset.sum_comm]
    exact Finset.sum_congr rfl fun ξ _ ↦ norm_sq_evalPixelSlice x ξ
@[simp, grind =] theorem pixelSliceLIE_apply {n : ℕ} (x : HighNAField n) (ξ : Fin n × Fin n) :
    pixelSliceLIE n x ξ = evalPixelSlice x ξ := by rfl
@[simp, grind =] theorem pixelSliceLIE_symm_apply {n : ℕ}
    (f : PiLp 2 (fun _ : Fin n × Fin n ↦ PixelSlice)) (c : PolIndex) (ξ : Fin n × Fin n) :
    (pixelSliceLIE n).symm f c ξ = f ξ c := by rfl

/-- Single-pixel sphere constraint set $S_d[\xi] = \{s \in \mathbb{C}^6 \mid \|s\|^2 = \rho\}$. -/
def sphereSliceSet (ρ : ℝ) : Set PixelSlice := {s | ‖s‖ ^ 2 = ρ}
theorem sphereSliceSet_def (ρ : ℝ) : sphereSliceSet ρ = {s | ‖s‖ ^ 2 = ρ} := by rfl
@[simp, grind =] theorem mem_sphereSliceSet_iff {ρ : ℝ} {s : PixelSlice} :
    s ∈ sphereSliceSet ρ ↔ ‖s‖ ^ 2 = ρ := by rfl
@[simp] theorem sphereSliceSet_zero : sphereSliceSet 0 = {(0 : PixelSlice)} := by
  ext s; simp [mem_sphereSliceSet_iff]

/-- Identification $S_d[\xi] = S(0, \sqrt{\rho})$ in $\mathbb{C}^6$ for $\rho \ge 0$. -/
theorem sphereSliceSet_eq_sphere {ρ : ℝ} (hρ : 0 ≤ ρ) :
    sphereSliceSet ρ = Metric.sphere (0 : PixelSlice) (Real.sqrt ρ) := by
  ext s; nth_rw 1 [mem_sphereSliceSet_iff, ← Real.sq_sqrt hρ]
  rw [Metric.mem_sphere, dist_zero_right, sq_eq_sq₀ (norm_nonneg s) (Real.sqrt_nonneg ρ)]

/-- Product-set decomposition $S_d \simeq \prod_{\xi} S_d[\xi]$ under `pixelSliceLIE`. -/
theorem image_pixelSliceLIE_sphereSet {n : ℕ} (r : Fin n × Fin n → ℝ) :
    pixelSliceLIE n '' sphereSet r = Metric.piLpSet (fun ξ ↦ sphereSliceSet (r ξ)) := by
  ext f; simp only [Set.mem_image, Metric.mem_piLpSet_iff, mem_sphereSliceSet_iff]
  refine ⟨fun ⟨x, hx, hxf⟩ ξ ↦ ?_, fun hf ↦ ⟨(pixelSliceLIE n).symm f,
    mem_sphereSet_iff.mpr fun ξ ↦ by simpa [EuclideanSpace.norm_sq_eq] using hf ξ,
    (pixelSliceLIE n).apply_symm_apply f⟩⟩
  rw [← hxf, pixelSliceLIE_apply, norm_sq_evalPixelSlice]; exact mem_sphereSet_iff.mp hx ξ

/-- Closed-form projection onto $S_d[\xi]$ for $\rho \ge 0$ and $v \neq 0$. -/
theorem metricProjSet_sphereSliceSet_of_ne_zero {ρ : ℝ} (hρ : 0 ≤ ρ) {v : PixelSlice} (hv : v ≠ 0) :
    Metric.metricProjSet (sphereSliceSet ρ) v = {(Real.sqrt ρ / ‖v‖) • v} := by
  rcases hρ.eq_or_lt with rfl | hρ_pos
  · rw [sphereSliceSet_zero, Metric.metricProjSet_singleton, Real.sqrt_zero, zero_div, zero_smul]
  · rw [sphereSliceSet_eq_sphere hρ_pos.le,
      Metric.metricProjSet_sphere_of_ne (Real.sqrt_pos.mpr hρ_pos) hv, sub_zero, zero_add]

/-- At $0 \in \mathbb{C}^6$, the metric projection onto $S_d[\xi]$ is all of $S_d[\xi]$. -/
@[simp] theorem metricProjSet_sphereSliceSet_zero (ρ : ℝ) :
    Metric.metricProjSet (sphereSliceSet ρ) 0 = sphereSliceSet ρ := by
  ext s; simp only [Metric.mem_metricProjSet_iff_norm, mem_sphereSliceSet_iff, zero_sub, norm_neg,
    and_iff_left_iff_imp]
  exact fun hs q hq ↦ ((sq_eq_sq₀ (norm_nonneg s) (norm_nonneg q)).mp (hs.trans hq.symm)).le

/-- Complete two-branch closed form of the single-pixel sphere projector $\Pi_{S_d[\xi]}(v)$. -/
theorem metricProjSet_sphereSliceSet {ρ : ℝ} (hρ : 0 ≤ ρ) (v : PixelSlice) :
    Metric.metricProjSet (sphereSliceSet ρ) v =
      {s | (v ≠ 0 → s = (Real.sqrt ρ / ‖v‖) • v) ∧ (v = 0 → s ∈ sphereSliceSet ρ)} := by
  by_cases hv : v = 0
  · subst hv; ext s; simp
  · rw [metricProjSet_sphereSliceSet_of_ne_zero hρ hv]; ext s; simp [hv]

/-- Pixelwise product factorization $\Pi_{S_d}(z) = \prod_{\xi} \Pi_{S_d[\xi]}(z[\xi])$. -/
theorem mem_metricProjSet_sphereSet_iff_evalPixelSlice {n : ℕ} {r : Fin n × Fin n → ℝ}
    {z y : HighNAField n} :
    y ∈ Metric.metricProjSet (sphereSet r) z ↔
      ∀ ξ, evalPixelSlice y ξ ∈
        Metric.metricProjSet (sphereSliceSet (r ξ)) (evalPixelSlice z ξ) := by
  have himg := Metric.metricProjSet_linearIsometryEquiv_image (pixelSliceLIE n) (sphereSet r)
    (pixelSliceLIE n z)
  rw [image_pixelSliceLIE_sphereSet, (pixelSliceLIE n).symm_apply_apply,
    Metric.metricProjSet_piLpSet] at himg
  rw [← (pixelSliceLIE n).injective.mem_set_image, ← himg, Metric.mem_piLpSet_iff]; rfl

/-- Closed-form characterization of $\Pi_{S_d}(z)$ for nonnegative intensity array $r \ge 0$. -/
theorem metricProjSet_sphereSet {n : ℕ} {r : Fin n × Fin n → ℝ} (hr : ∀ ξ, 0 ≤ r ξ)
    (z : HighNAField n) :
    Metric.metricProjSet (sphereSet r) z =
      {y | ∀ ξ, (evalPixelSlice z ξ ≠ 0 →
          evalPixelSlice y ξ = (Real.sqrt (r ξ) / ‖evalPixelSlice z ξ‖) • evalPixelSlice z ξ) ∧
        (evalPixelSlice z ξ = 0 → evalPixelSlice y ξ ∈ sphereSliceSet (r ξ))} := by
  ext y; rw [mem_metricProjSet_sphereSet_iff_evalPixelSlice, Set.mem_ofPred_eq]
  refine forall_congr' fun ξ ↦ ?_
  by_cases hz : evalPixelSlice z ξ = 0 <;> simp [hz, metricProjSet_sphereSliceSet_of_ne_zero (hr ξ)]

/-! ### 2. Diagonal and Product Projectors $P_D$, $P_B$, $P_{B^+}$, and $P_{B_\chi}$ -/

/-- Orthogonal projection onto the full diagonal subspace $D \subset \mathcal{H}^{m+1}$. -/
theorem metricProjSet_diagSetD {n m : ℕ} (w : HighNAFieldProd n (m + 1)) :
    Metric.metricProjSet (diagSetD n (m + 1)) w = {dupField (m + 1) (Metric.piLpAvg w)} := by
  rw [diagSetD_def, Metric.metricProjSet_diagSet_univ, dupField_def]
@[simp] theorem nearestPointProj_diagSetD {n m : ℕ} (w : HighNAFieldProd n (m + 1)) :
    Metric.nearestPointProj (diagSetD n (m + 1)) w = dupField (m + 1) (Metric.piLpAvg w) :=
  nearestPointProj_of_metricProjSet_eq_singleton (metricProjSet_diagSetD w)

/-- Componentwise product decomposition $\Pi_B(w) = \prod_{d=1}^m \Pi_{\Omega_d}(w_d)$. -/
theorem metricProjSet_prodSetB {n m : ℕ} (φ r : Fin m → Fin n × Fin n → ℝ)
    (w : HighNAFieldProd n m) :
    Metric.metricProjSet (prodSetB φ r) w =
      Metric.piLpSet (fun d ↦ Metric.metricProjSet (omegaDiv (φ d) (r d)) (w d)) := by
  rw [prodSetB_def, Metric.metricProjSet_piLpSet]

/-- Componentwise product decomposition of the projector onto $B^+ \subset \mathcal{H}^{m+1}$. -/
theorem metricProjSet_prodSetBPlus {n m : ℕ} (kX kY kZ : Fin n × Fin n → ℝ)
    (φ r : Fin m → Fin n × Fin n → ℝ) (w : HighNAFieldProd n (m + 1)) :
    Metric.metricProjSet (prodSetBPlus kX kY kZ φ r) w =
      Metric.piLpSet (Fin.cons (Metric.metricProjSet (omegaZero kX kY kZ) (w 0))
        (fun d ↦ Metric.metricProjSet (omegaDiv (φ d) (r d)) (w d.succ))) := by
  rw [prodSetBPlus_def, Metric.metricProjSet_piLpSet]
  congr 1; funext i; refine Fin.cases ?_ (fun _ ↦ ?_) i <;> simp

/-- Componentwise product decomposition of the projector onto $B_\chi \subset \mathcal{H}^{m+1}$. -/
theorem metricProjSet_prodSetBChi {n m : ℕ} (kX kY kZ amp : Fin n × Fin n → ℝ)
    (φ r : Fin m → Fin n × Fin n → ℝ) (w : HighNAFieldProd n (m + 1)) :
    Metric.metricProjSet (prodSetBChi kX kY kZ amp φ r) w =
      Metric.piLpSet (Fin.cons (Metric.metricProjSet (chiSet kX kY kZ amp) (w 0))
        (fun d ↦ Metric.metricProjSet (omegaDiv (φ d) (r d)) (w d.succ))) := by
  rw [prodSetBChi_def, Metric.metricProjSet_piLpSet]
  congr 1; funext i; refine Fin.cases ?_ (fun _ ↦ ?_) i <;> simp

/-! ### 3. Closed-Form Projectors onto $\Omega_0$ and $\Omega_d$ -/

/-- Optimal scalar pupil coefficient $z = \frac{1}{2} \sum_{c \in \mathcal{I}} E_c \cdot x_c$. -/
noncomputable def omegaZeroProjCoeff {n : ℕ} (kX kY kZ : Fin n × Fin n → ℝ) (x : HighNAField n)
    (ξ : Fin n × Fin n) : ℂ :=
  (2 : ℂ)⁻¹ * ∑ c : PolIndex, (polWeight kX kY kZ c ξ : ℂ) * x c ξ
theorem omegaZeroProjCoeff_def {n : ℕ} (kX kY kZ : Fin n × Fin n → ℝ) (x : HighNAField n) :
    omegaZeroProjCoeff kX kY kZ x =
      fun ξ ↦ (2 : ℂ)⁻¹ * ∑ c : PolIndex, (polWeight kX kY kZ c ξ : ℂ) * x c ξ := by rfl
@[simp, grind =] theorem omegaZeroProjCoeff_apply {n : ℕ} (kX kY kZ : Fin n × Fin n → ℝ)
    (x : HighNAField n) (ξ : Fin n × Fin n) :
    omegaZeroProjCoeff kX kY kZ x ξ =
      (2 : ℂ)⁻¹ * ∑ c : PolIndex, (polWeight kX kY kZ c ξ : ℂ) * x c ξ := by rfl

private lemma inner_sub_omegaZeroProjCoeff_polModulateField {n : ℕ} {kX kY kZ : Fin n × Fin n → ℝ}
    (hk_unit : ∀ ξ, kX ξ ^ 2 + kY ξ ^ 2 + kZ ξ ^ 2 = 1) (hk_den : ∀ ξ, 1 + kZ ξ ≠ 0)
    (x : HighNAField n) (u : Fin n × Fin n → ℂ) :
    ⟪x - polModulateField kX kY kZ (omegaZeroProjCoeff kX kY kZ x),
      polModulateField kX kY kZ u⟫_ℝ = 0 := by
  rw [inner_sub_left, inner_polModulateField_right, inner_polModulateField_right, sub_eq_zero]
  refine Finset.sum_congr rfl fun ξ _ ↦ ?_
  have hterm : ∀ c : PolIndex, (polWeight kX kY kZ c ξ : ℂ) *
      polModulateField kX kY kZ (omegaZeroProjCoeff kX kY kZ x) c ξ =
        ((polWeight kX kY kZ c ξ ^ 2 : ℝ) : ℂ) * omegaZeroProjCoeff kX kY kZ x ξ := fun c ↦ by
    rw [polModulateField_apply, Complex.ofReal_pow]; ring
  simp_rw [hterm, ← Finset.sum_mul, ← Complex.ofReal_sum,
    polWeight_sum_sq_eq_two hk_unit hk_den ξ, omegaZeroProjCoeff_apply]; push_cast; ring_nf

/-- Pythagorean norm-square decomposition of $\|x - (E_c \cdot w)_{c \in \mathcal{I}}\|^2$. -/
theorem norm_sub_polModulateField_sq_eq {n : ℕ} {kX kY kZ : Fin n × Fin n → ℝ}
    (hk_unit : ∀ ξ, kX ξ ^ 2 + kY ξ ^ 2 + kZ ξ ^ 2 = 1) (hk_den : ∀ ξ, 1 + kZ ξ ≠ 0)
    (x : HighNAField n) (w : Fin n × Fin n → ℂ) :
    ‖x - polModulateField kX kY kZ w‖ ^ 2 =
      ‖x - polModulateField kX kY kZ (omegaZeroProjCoeff kX kY kZ x)‖ ^ 2 +
        2 * ∑ ξ : Fin n × Fin n, ‖w ξ - omegaZeroProjCoeff kX kY kZ x ξ‖ ^ 2 := by
  set z₀ := omegaZeroProjCoeff kX kY kZ x
  have hsub : polModulateField kX kY kZ w - polModulateField kX kY kZ z₀ =
      polModulateField kX kY kZ (w - z₀) := highNAField_ext fun _ _ ↦ by simp [mul_sub]
  rw [show x - polModulateField kX kY kZ w = (x - polModulateField kX kY kZ z₀) -
      (polModulateField kX kY kZ w - polModulateField kX kY kZ z₀) by abel, hsub, norm_sub_sq_real,
    inner_sub_omegaZeroProjCoeff_polModulateField hk_unit hk_den x (w - z₀), mul_zero, sub_zero,
    norm_sq_polModulateField hk_unit hk_den (w - z₀)]; rfl

/-- Orthogonal projection onto the unknown-amplitude pupil subspace $\Omega_0$. -/
theorem metricProjSet_omegaZero {n : ℕ} {kX kY kZ : Fin n × Fin n → ℝ}
    (hk_unit : ∀ ξ, kX ξ ^ 2 + kY ξ ^ 2 + kZ ξ ^ 2 = 1) (hk_den : ∀ ξ, 1 + kZ ξ ≠ 0)
    (x : HighNAField n) :
    Metric.metricProjSet (omegaZero kX kY kZ) x =
      {polModulateField kX kY kZ (omegaZeroProjCoeff kX kY kZ x)} := by
  set z₀ := omegaZeroProjCoeff kX kY kZ x
  set p₀ := polModulateField kX kY kZ z₀
  have hp₀ : p₀ ∈ Metric.metricProjSet (omegaZero kX kY kZ) x := by
    rw [Metric.mem_metricProjSet_iff_norm]
    refine ⟨mem_omegaZero_iff.mpr ⟨z₀, rfl⟩, fun q hq ↦ ?_⟩
    obtain ⟨w, rfl⟩ := mem_omegaZero_iff.mp hq
    have hnonneg : 0 ≤ ∑ ξ : Fin n × Fin n, ‖w ξ - z₀ ξ‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hsq : ‖x - p₀‖ ^ 2 ≤ ‖x - polModulateField kX kY kZ w‖ ^ 2 := by
      rw [norm_sub_polModulateField_sq_eq hk_unit hk_den x w]; linarith
    nlinarith [norm_nonneg (x - p₀), norm_nonneg (x - polModulateField kX kY kZ w)]
  ext q; simp only [Set.mem_singleton_iff]
  refine ⟨fun hq ↦ ?_, fun hq ↦ hq ▸ hp₀⟩
  obtain ⟨hq_mem, hle⟩ := Metric.mem_metricProjSet_iff_norm.mp hq
  obtain ⟨w, rfl⟩ := mem_omegaZero_iff.mp hq_mem
  have hsq_le : ‖x - polModulateField kX kY kZ w‖ ^ 2 ≤ ‖x - p₀‖ ^ 2 := by
    have := hle p₀ (mem_omegaZero_iff.mpr ⟨z₀, rfl⟩); gcongr
  have hsum_zero : ∑ ξ : Fin n × Fin n, ‖w ξ - z₀ ξ‖ ^ 2 = 0 :=
    le_antisymm (by linarith [norm_sub_polModulateField_sq_eq hk_unit hk_den x w])
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  exact congrArg (polModulateField kX kY kZ) <| funext fun ξ ↦ sub_eq_zero.mp <| norm_eq_zero.mp <|
    sq_eq_zero_iff.mp <| (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hsum_zero ξ
      (Finset.mem_univ ξ)
theorem nearestPointProj_omegaZero {n : ℕ} {kX kY kZ : Fin n × Fin n → ℝ}
    (hk_unit : ∀ ξ, kX ξ ^ 2 + kY ξ ^ 2 + kZ ξ ^ 2 = 1) (hk_den : ∀ ξ, 1 + kZ ξ ≠ 0)
    (x : HighNAField n) :
    Metric.nearestPointProj (omegaZero kX kY kZ) x =
      polModulateField kX kY kZ (omegaZeroProjCoeff kX kY kZ x) :=
  nearestPointProj_of_metricProjSet_eq_singleton (metricProjSet_omegaZero hk_unit hk_den x)

/-- Unitary conjugation identity $\Pi_{\Omega_d}(x) = M_\varphi^{-1}(\Pi_{S_d}(M_\varphi(x)))$. -/
theorem metricProjSet_omegaDiv_eq_image {n : ℕ} [NeZero n] (φ r : Fin n × Fin n → ℝ)
    (x : HighNAField n) :
    Metric.metricProjSet (omegaDiv φ r) x =
      propOpInv φ '' Metric.metricProjSet (sphereSet r) (propOp φ x) := by
  rw [← image_propOpLIE_symm_sphereSet φ r,
    Metric.metricProjSet_linearIsometryEquiv_image (propOpLIE φ).symm,
    show ⇑(propOpLIE φ).symm = propOpInv φ from funext (propOpLIE_symm_apply φ),
    LinearIsometryEquiv.symm_symm, propOpLIE_apply]

/-- Closed-form two-branch characterization of $\Pi_{\Omega_d}(x)$. -/
theorem mem_metricProjSet_omegaDiv_iff {n : ℕ} [NeZero n] {φ r : Fin n × Fin n → ℝ}
    (hr : ∀ ξ, 0 ≤ r ξ) {x p : HighNAField n} :
    p ∈ Metric.metricProjSet (omegaDiv φ r) x ↔
      ∃ y : HighNAField n, p = propOpInv φ y ∧ ∀ ξ,
        (propAmp φ x ξ ≠ 0 → ∀ c : PolIndex,
          y c ξ = ((Real.sqrt (r ξ) / propAmp φ x ξ : ℝ) : ℂ) * propOp φ x c ξ) ∧
        (propAmp φ x ξ = 0 → evalPixelSlice y ξ ∈ sphereSliceSet (r ξ)) := by
  rw [metricProjSet_omegaDiv_eq_image, metricProjSet_sphereSet hr, Set.mem_image]
  have hzero : ∀ ξ, evalPixelSlice (propOp φ x) ξ = 0 ↔ propAmp φ x ξ = 0 := fun ξ ↦ by
    rw [← norm_eq_zero, norm_evalPixelSlice_propOp]
  refine ⟨fun ⟨y, hy, hyp⟩ ↦ ⟨y, hyp.symm, fun ξ ↦ ?_⟩,
    fun ⟨y, hyp, hy⟩ ↦ ⟨y, Set.mem_ofPred_eq.mpr fun ξ ↦ ?_, hyp.symm⟩⟩
  · have hξ := Set.mem_ofPred_eq.mp hy ξ
    refine ⟨fun hne c ↦ ?_, fun heq ↦ hξ.2 ((hzero ξ).mpr heq)⟩
    simpa [evalPixelSlice_apply, norm_evalPixelSlice_propOp, Complex.real_smul] using
      congrArg (fun s : PixelSlice ↦ s c) (hξ.1 (mt (hzero ξ).mp hne))
  · refine ⟨fun hne ↦ PiLp.ext fun c ↦ ?_, fun heq ↦ (hy ξ).2 ((hzero ξ).mp heq)⟩
    simpa [evalPixelSlice_apply, norm_evalPixelSlice_propOp, Complex.real_smul] using
      (hy ξ).1 (mt (hzero ξ).mpr hne) c

/-! ### 4. Multi-Valued Complex Argument, Projectors onto $\chi$, $A$, $A_\chi$, and Nonconvexity -/

/-- Set-valued complex argument $\arg(z) = \{\psi \in \mathbb{R} \mid \mathrm{Re}(e^{-j\psi} z) =
|z|\}$. -/
def complexArgSet (z : ℂ) : Set ℝ :=
  {ψ : ℝ | (Complex.exp (-(Complex.I * (ψ : ℂ))) * z).re = ‖z‖}
theorem complexArgSet_def (z : ℂ) :
    complexArgSet z = {ψ : ℝ | (Complex.exp (-(Complex.I * (ψ : ℂ))) * z).re = ‖z‖} := by rfl
@[simp, grind =] theorem mem_complexArgSet_iff {z : ℂ} {ψ : ℝ} :
    ψ ∈ complexArgSet z ↔ (Complex.exp (-(Complex.I * (ψ : ℂ))) * z).re = ‖z‖ := by rfl
@[simp] theorem complexArgSet_zero : complexArgSet 0 = Set.univ := by ext ψ; simp

private lemma norm_exp_neg_I_mul_ofReal (ψ : ℝ) : ‖Complex.exp (-(Complex.I * (ψ : ℂ)))‖ = 1 := by
  rw [show -(Complex.I * (ψ : ℂ)) = ((-ψ : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I (-ψ)

/-- Pointwise upper bound $\mathrm{Re}(e^{-j\psi} z) \le |z|$ for all $\psi \in \mathbb{R}$. -/
theorem re_exp_neg_I_mul_le_norm (ψ : ℝ) (z : ℂ) :
    (Complex.exp (-(Complex.I * (ψ : ℂ))) * z).re ≤ ‖z‖ :=
  (Complex.re_le_norm _).trans_eq (by rw [norm_mul, norm_exp_neg_I_mul_ofReal, one_mul])

/-- The principal argument `Complex.arg z` belongs to `complexArgSet z`. -/
theorem arg_mem_complexArgSet (z : ℂ) : Complex.arg z ∈ complexArgSet z := by
  rw [mem_complexArgSet_iff]
  have hmul : Complex.exp (-(Complex.I * (Complex.arg z : ℂ))) * z = (‖z‖ : ℂ) := by
    nth_rw 2 [← Complex.norm_mul_exp_arg_mul_I z]
    rw [show Complex.exp (-(Complex.I * (Complex.arg z : ℂ))) *
        ((‖z‖ : ℂ) * Complex.exp ((Complex.arg z : ℂ) * Complex.I)) =
      (‖z‖ : ℂ) * (Complex.exp (-(Complex.I * (Complex.arg z : ℂ))) *
        Complex.exp ((Complex.arg z : ℂ) * Complex.I)) by ring,
      ← Complex.exp_add, show -(Complex.I * (Complex.arg z : ℂ)) +
        (Complex.arg z : ℂ) * Complex.I = 0 by ring, Complex.exp_zero, mul_one]
  rw [hmul, Complex.ofReal_re]

/-- For $z \neq 0$, $\psi \in \arg(z)$ if and only if $e^{j\psi} = z / |z|$. -/
theorem mem_complexArgSet_iff_exp_eq {z : ℂ} (hz : z ≠ 0) {ψ : ℝ} :
    ψ ∈ complexArgSet z ↔ Complex.exp (Complex.I * (ψ : ℂ)) = z / (‖z‖ : ℂ) := by
  have hnz_c : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
  rw [mem_complexArgSet_iff]; refine ⟨fun hre ↦ ?_, fun hexp ↦ ?_⟩
  · set w := Complex.exp (-(Complex.I * (ψ : ℂ))) * z
    have hw_norm : ‖w‖ = ‖z‖ := by simp [w, norm_exp_neg_I_mul_ofReal]
    have hw_sq : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have hre_sq : w.re ^ 2 = ‖w‖ ^ 2 := by rw [hre, hw_norm]
    have hw_eq : w = (‖z‖ : ℂ) := Complex.ext hre (sq_eq_zero_iff.mp (by linarith))
    have hz_eq : z = Complex.exp (Complex.I * (ψ : ℂ)) * (‖z‖ : ℂ) := by
      rw [← hw_eq]; dsimp [w]
      rw [← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
    nth_rw 1 [hz_eq]; rw [mul_div_cancel_right₀ _ hnz_c]
  · have hz_eq : z = Complex.exp (Complex.I * (ψ : ℂ)) * (‖z‖ : ℂ) := by
      rw [hexp, div_mul_cancel₀ _ hnz_c]
    nth_rw 1 [hz_eq]
    rw [← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul,
      Complex.ofReal_re]

/-- Objective expansion of $\|x - (E_c \cdot \mathcal{A} e^{j\Psi})_{c \in \mathcal{I}}\|^2$. -/
theorem norm_sub_polModulateField_amp_exp_sq {n : ℕ} (kX kY kZ amp : Fin n × Fin n → ℝ)
    (x : HighNAField n) (Ψ : Fin n × Fin n → ℝ) :
    ‖x - polModulateField kX kY kZ
        (fun ξ ↦ (amp ξ : ℂ) * Complex.exp (Complex.I * (Ψ ξ : ℂ)))‖ ^ 2 =
      ‖x‖ ^ 2 + ‖polModulateField kX kY kZ (fun ξ ↦ (amp ξ : ℂ))‖ ^ 2 -
        2 * ∑ ξ : Fin n × Fin n, (Complex.exp (-(Complex.I * (Ψ ξ : ℂ))) *
          ∑ c : PolIndex, (polWeight kX kY kZ c ξ : ℂ) * (amp ξ : ℂ) * x c ξ).re := by
  set y := polModulateField kX kY kZ (fun ξ ↦ (amp ξ : ℂ) * Complex.exp (Complex.I * (Ψ ξ : ℂ)))
  have hy_norm : ‖y‖ ^ 2 = ‖polModulateField kX kY kZ (fun ξ ↦ (amp ξ : ℂ))‖ ^ 2 := by
    rw [norm_sq_highNAField, norm_sq_highNAField]
    refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun ξ _ ↦ ?_
    have hexp : ‖Complex.exp (Complex.I * (Ψ ξ : ℂ))‖ = 1 := by
      rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I (Ψ ξ)
    simp [y, polModulateField_apply, hexp]
  have hy_inner : ⟪x, y⟫_ℝ = ∑ ξ : Fin n × Fin n, (Complex.exp (-(Complex.I * (Ψ ξ : ℂ))) *
      ∑ c : PolIndex, (polWeight kX kY kZ c ξ : ℂ) * (amp ξ : ℂ) * x c ξ).re := by
    rw [inner_polModulateField_right]
    refine Finset.sum_congr rfl fun ξ _ ↦ congrArg Complex.re ?_
    have hstar : star ((amp ξ : ℂ) * Complex.exp (Complex.I * (Ψ ξ : ℂ))) =
        (amp ξ : ℂ) * Complex.exp (-(Complex.I * (Ψ ξ : ℂ))) := by
      rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj]; simp
    rw [hstar, Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [norm_sub_sq_real, hy_norm, hy_inner]; ring

/-- Closed-form metric projection set onto the known-amplitude pupil constraint set $\chi$. -/
theorem metricProjSet_chiSet {n : ℕ} (kX kY kZ amp : Fin n × Fin n → ℝ) (x : HighNAField n) :
    Metric.metricProjSet (chiSet kX kY kZ amp) x =
      {y | ∃ Ψ : Fin n × Fin n → ℝ,
        (∀ ξ, Ψ ξ ∈ complexArgSet
          (∑ c : PolIndex, (polWeight kX kY kZ c ξ : ℂ) * (amp ξ : ℂ) * x c ξ)) ∧
        y = polModulateField kX kY kZ
          (fun ξ ↦ (amp ξ : ℂ) * Complex.exp (Complex.I * (Ψ ξ : ℂ)))} := by
  let s : Fin n × Fin n → ℂ :=
    fun ξ ↦ ∑ c : PolIndex, (polWeight kX kY kZ c ξ : ℂ) * (amp ξ : ℂ) * x c ξ
  let mkElem : (Fin n × Fin n → ℝ) → HighNAField n := fun Ψ ↦
    polModulateField kX kY kZ (fun ξ ↦ (amp ξ : ℂ) * Complex.exp (Complex.I * (Ψ ξ : ℂ)))
  ext y; simp only [Set.mem_ofPred_eq]; refine ⟨fun hy ↦ ?_, fun ⟨Ψ, hΨ, hy⟩ ↦ ?_⟩
  · obtain ⟨hy_mem, hmin⟩ := Metric.mem_metricProjSet_iff_norm.mp hy
    obtain ⟨Ψ, rfl⟩ := mem_chiSet_iff.mp hy_mem
    refine ⟨Ψ, fun ξ ↦ ?_, rfl⟩
    let Ψ₀ : Fin n × Fin n → ℝ := fun ζ ↦ Complex.arg (s ζ)
    have hle_sq : ‖x - mkElem Ψ‖ ^ 2 ≤ ‖x - mkElem Ψ₀‖ ^ 2 := by
      have := hmin (mkElem Ψ₀) (mem_chiSet_iff.mpr ⟨Ψ₀, rfl⟩); gcongr
    rw [norm_sub_polModulateField_amp_exp_sq, norm_sub_polModulateField_amp_exp_sq] at hle_sq
    have hΨ₀ : ∀ ζ, (Complex.exp (-(Complex.I * (Ψ₀ ζ : ℂ))) * s ζ).re = ‖s ζ‖ :=
      fun ζ ↦ mem_complexArgSet_iff.mp (arg_mem_complexArgSet (s ζ))
    have hdiff_zero : ∑ ζ : Fin n × Fin n,
        (‖s ζ‖ - (Complex.exp (-(Complex.I * (Ψ ζ : ℂ))) * s ζ).re) = 0 := by
      refine le_antisymm ?_ (Finset.sum_nonneg fun ζ _ ↦ sub_nonneg.mpr
        (re_exp_neg_I_mul_le_norm (Ψ ζ) (s ζ)))
      rw [Finset.sum_sub_distrib]; simp_rw [← hΨ₀]; linarith
    have hξ := (Finset.sum_eq_zero_iff_of_nonneg fun ζ _ ↦
      sub_nonneg.mpr (re_exp_neg_I_mul_le_norm (Ψ ζ) (s ζ))).mp hdiff_zero ξ (Finset.mem_univ ξ)
    exact mem_complexArgSet_iff.mpr (sub_eq_zero.mp hξ).symm
  · subst hy; rw [Metric.mem_metricProjSet_iff_norm]
    refine ⟨mem_chiSet_iff.mpr ⟨Ψ, rfl⟩, fun q hq ↦ ?_⟩
    obtain ⟨Φ, rfl⟩ := mem_chiSet_iff.mp hq
    have hsum_le : ∑ ξ : Fin n × Fin n, (Complex.exp (-(Complex.I * (Φ ξ : ℂ))) * s ξ).re ≤
        ∑ ξ : Fin n × Fin n, (Complex.exp (-(Complex.I * (Ψ ξ : ℂ))) * s ξ).re :=
      Finset.sum_le_sum fun ξ _ ↦
        (re_exp_neg_I_mul_le_norm (Φ ξ) (s ξ)).trans_eq (mem_complexArgSet_iff.mp (hΨ ξ)).symm
    have hsq : ‖x - mkElem Ψ‖ ^ 2 ≤ ‖x - mkElem Φ‖ ^ 2 := by
      rw [norm_sub_polModulateField_amp_exp_sq, norm_sub_polModulateField_amp_exp_sq]; linarith
    nlinarith [norm_nonneg (x - mkElem Ψ), norm_nonneg (x - mkElem Φ)]

/-- Closed-form orthogonal projection onto $A = [\Omega_0]_m \subset \mathcal{H}^m$. -/
theorem metricProjSet_prodSetA {n m : ℕ} [NeZero m] {kX kY kZ : Fin n × Fin n → ℝ}
    (hk_unit : ∀ ξ, kX ξ ^ 2 + kY ξ ^ 2 + kZ ξ ^ 2 = 1) (hk_den : ∀ ξ, 1 + kZ ξ ≠ 0)
    (w : HighNAFieldProd n m) :
    Metric.metricProjSet (prodSetA m kX kY kZ) w =
      {dupField m
        (polModulateField kX kY kZ (omegaZeroProjCoeff kX kY kZ (Metric.piLpAvg w)))} := by
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp (NeZero.pos m)
  rw [prodSetA_def, Metric.metricProjSet_diagSet, metricProjSet_omegaZero hk_unit hk_den,
    Set.image_singleton, dupField_def]
theorem nearestPointProj_prodSetA {n m : ℕ} [NeZero m] {kX kY kZ : Fin n × Fin n → ℝ}
    (hk_unit : ∀ ξ, kX ξ ^ 2 + kY ξ ^ 2 + kZ ξ ^ 2 = 1) (hk_den : ∀ ξ, 1 + kZ ξ ≠ 0)
    (w : HighNAFieldProd n m) :
    Metric.nearestPointProj (prodSetA m kX kY kZ) w =
      dupField m (polModulateField kX kY kZ (omegaZeroProjCoeff kX kY kZ (Metric.piLpAvg w))) :=
  nearestPointProj_of_metricProjSet_eq_singleton (metricProjSet_prodSetA hk_unit hk_den w)

/-- Closed-form metric projection set onto $A_\chi = [\chi]_m \subset \mathcal{H}^m$. -/
theorem metricProjSet_prodSetAChi {n m : ℕ} [NeZero m] (kX kY kZ amp : Fin n × Fin n → ℝ)
    (w : HighNAFieldProd n m) :
    Metric.metricProjSet (prodSetAChi m kX kY kZ amp) w =
      {u | ∃ Ψ : Fin n × Fin n → ℝ,
        (∀ ξ, Ψ ξ ∈ complexArgSet
          (∑ c : PolIndex, (polWeight kX kY kZ c ξ : ℂ) * (amp ξ : ℂ) * Metric.piLpAvg w c ξ)) ∧
        u = dupField m (polModulateField kX kY kZ
          (fun ξ ↦ (amp ξ : ℂ) * Complex.exp (Complex.I * (Ψ ξ : ℂ))))} := by
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp (NeZero.pos m)
  rw [prodSetAChi_def, Metric.metricProjSet_diagSet, metricProjSet_chiSet]
  ext u; simp only [Set.mem_image, Set.mem_ofPred_eq, dupField_def]
  exact ⟨fun ⟨_, ⟨Ψ, hΨ, rfl⟩, hu⟩ ↦ ⟨Ψ, hΨ, hu.symm⟩, fun ⟨Ψ, hΨ, hu⟩ ↦ ⟨_, ⟨Ψ, hΨ, rfl⟩, hu.symm⟩⟩

/-- Multi-valuedness of $\Pi_{\Omega_d}(0)$ and nonconvexity of $\Omega_d$ when $r \not\equiv 0$. -/
theorem not_subsingleton_metricProjSet_omegaDiv_zero {n : ℕ} [NeZero n]
    {φ r : Fin n × Fin n → ℝ} (hr : ∀ ξ, 0 ≤ r ξ) (hpos : ∃ ξ, 0 < r ξ) :
    ¬(Metric.metricProjSet (omegaDiv φ r) 0).Subsingleton := by
  obtain ⟨ξ₀, hξ₀⟩ := hpos
  let y₁ : HighNAField n :=
    WithLp.toLp 2 fun c ↦ WithLp.toLp 2 fun ξ ↦ if c = 0 then (Real.sqrt (r ξ) : ℂ) else 0
  have hy₁ : y₁ ∈ sphereSet r := mem_sphereSet_iff.mpr fun ξ ↦ by
    rw [Fin.sum_univ_six]; simp [y₁, Real.sq_sqrt (hr ξ)]
  have hy₂ : -y₁ ∈ sphereSet r := mem_sphereSet_iff.mpr fun ξ ↦ by
    simpa using mem_sphereSet_iff.mp hy₁ ξ
  have hproj_zero : Metric.metricProjSet (sphereSet r) 0 = sphereSet r := by
    ext z; simp only [mem_metricProjSet_sphereSet_iff_evalPixelSlice, evalPixelSlice_zero,
      metricProjSet_sphereSliceSet_zero, mem_sphereSliceSet_iff, norm_sq_evalPixelSlice,
      mem_sphereSet_iff]
  intro hsub; rw [metricProjSet_omegaDiv_eq_image, propOp_zero, hproj_zero] at hsub
  have hy_eq : y₁ = -y₁ := by
    simpa only [propOp_propOpInv] using congrArg (propOp φ) (hsub ⟨y₁, hy₁, rfl⟩ ⟨-y₁, hy₂, rfl⟩)
  have hval := congrArg Complex.re (congrArg (fun z : HighNAField n ↦ z 0 ξ₀) hy_eq)
  simp only [y₁, ↓reduceIte, PiLp.neg_apply, Complex.neg_re, Complex.ofReal_re] at hval
  linarith [Real.sqrt_pos.mpr hξ₀]
theorem not_convex_omegaDiv {n : ℕ} [NeZero n] {φ r : Fin n × Fin n → ℝ}
    (hr : ∀ ξ, 0 ≤ r ξ) (hpos : ∃ ξ, 0 < r ξ) : ¬Convex ℝ (omegaDiv φ r) :=
  fun hconv ↦ not_subsingleton_metricProjSet_omegaDiv_zero hr hpos
    (Metric.subsingleton_metricProjSet_of_convex hconv 0)

/-- Multi-valuedness of $\Pi_\chi(0)$ and nonconvexity of $\chi$ when $\mathcal{A} \not\equiv 0$. -/
theorem not_subsingleton_metricProjSet_chiSet_zero {n : ℕ} {kX kY kZ amp : Fin n × Fin n → ℝ}
    (hk_unit : ∀ ξ, kX ξ ^ 2 + kY ξ ^ 2 + kZ ξ ^ 2 = 1) (hk_den : ∀ ξ, 1 + kZ ξ ≠ 0)
    (hamp : ∃ ξ, amp ξ ≠ 0) :
    ¬(Metric.metricProjSet (chiSet kX kY kZ amp) 0).Subsingleton := by
  obtain ⟨ξ₀, hξ₀⟩ := hamp
  let p₁ := polModulateField kX kY kZ
    (fun ξ ↦ (amp ξ : ℂ) * Complex.exp (Complex.I * ((0 : ℝ) : ℂ)))
  let p₂ := polModulateField kX kY kZ
    (fun ξ ↦ (amp ξ : ℂ) * Complex.exp (Complex.I * (Real.pi : ℂ)))
  intro hsub
  have heq : p₁ = p₂ := hsub
    (by rw [metricProjSet_chiSet]; exact ⟨fun _ ↦ 0, fun _ ↦ by simp, rfl⟩)
    (by rw [metricProjSet_chiSet]; exact ⟨fun _ ↦ Real.pi, fun _ ↦ by simp, rfl⟩)
  have hdiff : p₁ - p₂ = polModulateField kX kY kZ (fun ξ ↦ (2 * amp ξ : ℂ)) :=
    highNAField_ext fun _ ξ ↦ by
      simp only [p₁, p₂, PiLp.sub_apply, polModulateField_apply, Complex.ofReal_zero, mul_zero,
        Complex.exp_zero, mul_one, mul_comm Complex.I (Real.pi : ℂ), Complex.exp_pi_mul_I]; ring
  have hnorm_zero : ‖polModulateField kX kY kZ (fun ξ ↦ (2 * amp ξ : ℂ))‖ ^ 2 = 0 := by
    rw [← hdiff, heq, sub_self, norm_zero, sq]; ring
  rw [norm_sq_polModulateField hk_unit hk_den] at hnorm_zero
  have hle := Finset.single_le_sum (f := fun ξ : Fin n × Fin n ↦ ‖(2 * amp ξ : ℂ)‖ ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ ξ₀)
  linarith [sq_pos_of_pos (norm_pos_iff.mpr (by simp [hξ₀] : (2 * amp ξ₀ : ℂ) ≠ 0))]
theorem not_convex_chiSet {n : ℕ} {kX kY kZ amp : Fin n × Fin n → ℝ}
    (hk_unit : ∀ ξ, kX ξ ^ 2 + kY ξ ^ 2 + kZ ξ ^ 2 = 1) (hk_den : ∀ ξ, 1 + kZ ξ ≠ 0)
    (hamp : ∃ ξ, amp ξ ≠ 0) : ¬Convex ℝ (chiSet kX kY kZ amp) :=
  fun hconv ↦ not_subsingleton_metricProjSet_chiSet_zero hk_unit hk_den hamp
    (Metric.subsingleton_metricProjSet_of_convex hconv 0)

/-- Multi-valuedness of $\Pi_{A_\chi}(0)$ and nonconvexity of $A_\chi$ (`[NeZero m]`). -/
theorem not_subsingleton_metricProjSet_prodSetAChi_zero {n m : ℕ} [NeZero m]
    {kX kY kZ amp : Fin n × Fin n → ℝ} (hk_unit : ∀ ξ, kX ξ ^ 2 + kY ξ ^ 2 + kZ ξ ^ 2 = 1)
    (hk_den : ∀ ξ, 1 + kZ ξ ≠ 0) (hamp : ∃ ξ, amp ξ ≠ 0) :
    ¬(Metric.metricProjSet (prodSetAChi m kX kY kZ amp) 0).Subsingleton := by
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp (NeZero.pos m)
  intro hsub; rw [prodSetAChi_def, Metric.metricProjSet_diagSet, Metric.piLpAvg_zero] at hsub
  exact not_subsingleton_metricProjSet_chiSet_zero hk_unit hk_den hamp fun x hx y hy ↦
    Metric.diagVec_injective (Fin m) (hsub ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩)
theorem not_convex_prodSetAChi {n m : ℕ} [NeZero m] {kX kY kZ amp : Fin n × Fin n → ℝ}
    (hk_unit : ∀ ξ, kX ξ ^ 2 + kY ξ ^ 2 + kZ ξ ^ 2 = 1) (hk_den : ∀ ξ, 1 + kZ ξ ≠ 0)
    (hamp : ∃ ξ, amp ξ ≠ 0) : ¬Convex ℝ (prodSetAChi m kX kY kZ amp) :=
  fun hconv ↦ not_subsingleton_metricProjSet_prodSetAChi_zero hk_unit hk_den hamp
    (Metric.subsingleton_metricProjSet_of_convex hconv 0)

/-! ### 5. Two-Set and Cyclic Projection Algorithms -/

section MetricProjAlgs
variable {V : Type*} [PseudoMetricSpace V]

/-- Alternating projection operator $T_{\mathrm{AP}}[A, B](x) = P_A(P_B(x))$. -/
def apOp (A B : Set V) (x : V) : Set V :=
  {a | ∃ b ∈ Metric.metricProjSet B x, a ∈ Metric.metricProjSet A b}
theorem apOp_def (A B : Set V) (x : V) :
    apOp A B x = {a | ∃ b ∈ Metric.metricProjSet B x, a ∈ Metric.metricProjSet A b} := by rfl
@[simp, grind =] theorem mem_apOp_iff {A B : Set V} {x a : V} :
    a ∈ apOp A B x ↔ ∃ b ∈ Metric.metricProjSet B x, a ∈ Metric.metricProjSet A b := by rfl

/-- Cyclic projection operator $T_{\mathrm{CP}}[\Omega_0, \dots, \Omega_m] =
P_{\Omega_0} P_{\Omega_1} \cdots P_{\Omega_m}$. -/
def cpOp {m : ℕ} (Ω : Fin (m + 1) → Set V) (x : V) : Set V :=
  Fin.foldr (m + 1) (fun i S ↦ {y | ∃ z ∈ S, y ∈ Metric.metricProjSet (Ω i) z}) {x}
theorem cpOp_def {m : ℕ} (Ω : Fin (m + 1) → Set V) (x : V) : cpOp Ω x =
  Fin.foldr (m + 1) (fun i S ↦ {y | ∃ z ∈ S, y ∈ Metric.metricProjSet (Ω i) z}) {x} := by rfl
theorem cpOp_two_eq_apOp (Ω : Fin 2 → Set V) (x : V) : cpOp Ω x = apOp (Ω 0) (Ω 1) x := by
  ext y; simp [cpOp_def, Fin.foldr_succ, Fin.foldr_zero, apOp_def]
end MetricProjAlgs

/-- Cyclic successor index $(i + 1) \bmod (m + 1)$ on `Fin (m + 1)`. -/
def cyclicNext {m : ℕ} (i : Fin (m + 1)) : Fin (m + 1) :=
  ⟨(i.val + 1) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩
theorem cyclicNext_def {m : ℕ} (i : Fin (m + 1)) :
    cyclicNext i = ⟨(i.val + 1) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩ := by rfl
@[simp, grind =] theorem val_cyclicNext {m : ℕ} (i : Fin (m + 1)) :
    (cyclicNext i).val = (i.val + 1) % (m + 1) := by rfl

section NormedProjAlgs
variable {V : Type*} [NormedAddCommGroup V] [Module ℝ V]

/-- Set-valued metric reflector $R_\Omega(x) = (2 P_\Omega - \mathrm{Id})(x)$. -/
def reflectOp (Ω : Set V) (x : V) : Set V :=
  {y | ∃ p ∈ Metric.metricProjSet Ω x, y = (2 : ℝ) • p - x}
theorem reflectOp_def (Ω : Set V) (x : V) :
    reflectOp Ω x = {y | ∃ p ∈ Metric.metricProjSet Ω x, y = (2 : ℝ) • p - x} := by rfl
@[simp, grind =] theorem mem_reflectOp_iff {Ω : Set V} {x y : V} :
    y ∈ reflectOp Ω x ↔ ∃ p ∈ Metric.metricProjSet Ω x, y = (2 : ℝ) • p - x := by rfl

/-- Douglas--Rachford operator $T_{\mathrm{DR}}[A, B](x) =
\frac{1}{2}(R_A R_B + \mathrm{Id})(x)$. -/
def drOp (A B : Set V) (x : V) : Set V :=
  {y | ∃ b ∈ Metric.metricProjSet B x, ∃ a ∈ Metric.metricProjSet A ((2 : ℝ) • b - x),
    y = (2 : ℝ)⁻¹ • (((2 : ℝ) • a - ((2 : ℝ) • b - x)) + x)}
theorem drOp_def (A B : Set V) (x : V) : drOp A B x =
  {y | ∃ b ∈ Metric.metricProjSet B x, ∃ a ∈ Metric.metricProjSet A ((2 : ℝ) • b - x),
    y = (2 : ℝ)⁻¹ • (((2 : ℝ) • a - ((2 : ℝ) • b - x)) + x)} := by rfl
@[simp, grind =] theorem mem_drOp_iff {A B : Set V} {x y : V} : y ∈ drOp A B x ↔
  ∃ b ∈ Metric.metricProjSet B x, ∃ a ∈ Metric.metricProjSet A ((2 : ℝ) • b - x),
    y = (2 : ℝ)⁻¹ • (((2 : ℝ) • a - ((2 : ℝ) • b - x)) + x) := by rfl
theorem drOp_eq (A B : Set V) (x : V) : drOp A B x =
    {y | ∃ b ∈ Metric.metricProjSet B x, ∃ a ∈ Metric.metricProjSet A ((2 : ℝ) • b - x),
      y = a - b + x} := by
  ext y; simp only [mem_drOp_iff, Set.mem_ofPred_eq]
  refine exists_congr fun b ↦ and_congr_right' <| exists_congr fun a ↦ and_congr_right' ?_
  rw [show ((2 : ℝ) • a - ((2 : ℝ) • b - x)) + x = (2 : ℝ) • (a - b + x) by module,
    inv_smul_smul₀ two_ne_zero]

/-- Krasnoselski--Mann relaxed Douglas--Rachford operator
$\beta T_{\mathrm{DR}} + (1 - \beta)\mathrm{Id}$. -/
def kmdrOp (β : ℝ) (A B : Set V) (x : V) : Set V := {y | ∃ u ∈ drOp A B x, y = β • u + (1 - β) • x}
theorem kmdrOp_def (β : ℝ) (A B : Set V) (x : V) :
    kmdrOp β A B x = {y | ∃ u ∈ drOp A B x, y = β • u + (1 - β) • x} := by rfl
@[simp, grind =] theorem mem_kmdrOp_iff {β : ℝ} {A B : Set V} {x y : V} :
    y ∈ kmdrOp β A B x ↔ ∃ u ∈ drOp A B x, y = β • u + (1 - β) • x := by rfl

/-- Hybrid Projection-Reflection operator
$P_A((1 + \beta) P_B - \mathrm{Id}) - \beta P_B + \mathrm{Id}$. -/
def hprOp (β : ℝ) (A B : Set V) (x : V) : Set V :=
  {y | ∃ b ∈ Metric.metricProjSet B x, ∃ a ∈ Metric.metricProjSet A ((1 + β) • b - x),
    y = a - β • b + x}
theorem hprOp_def (β : ℝ) (A B : Set V) (x : V) : hprOp β A B x =
  {y | ∃ b ∈ Metric.metricProjSet B x, ∃ a ∈ Metric.metricProjSet A ((1 + β) • b - x),
    y = a - β • b + x} := by rfl
@[simp, grind =] theorem mem_hprOp_iff {β : ℝ} {A B : Set V} {x y : V} : y ∈ hprOp β A B x ↔
  ∃ b ∈ Metric.metricProjSet B x, ∃ a ∈ Metric.metricProjSet A ((1 + β) • b - x),
    y = a - β • b + x := by rfl

/-- Relaxed-Averaged-Alternating-Reflections operator $\frac{\beta}{2}(R_A R_B + \mathrm{Id}) +
(1 - \beta) P_B$. -/
def raarOp (β : ℝ) (A B : Set V) (x : V) : Set V :=
  {y | ∃ b ∈ Metric.metricProjSet B x, ∃ a ∈ Metric.metricProjSet A ((2 : ℝ) • b - x),
    y = (β / 2) • (((2 : ℝ) • a - ((2 : ℝ) • b - x)) + x) + (1 - β) • b}
theorem raarOp_def (β : ℝ) (A B : Set V) (x : V) : raarOp β A B x =
  {y | ∃ b ∈ Metric.metricProjSet B x, ∃ a ∈ Metric.metricProjSet A ((2 : ℝ) • b - x),
    y = (β / 2) • (((2 : ℝ) • a - ((2 : ℝ) • b - x)) + x) + (1 - β) • b} := by rfl
@[simp, grind =] theorem mem_raarOp_iff {β : ℝ} {A B : Set V} {x y : V} : y ∈ raarOp β A B x ↔
  ∃ b ∈ Metric.metricProjSet B x, ∃ a ∈ Metric.metricProjSet A ((2 : ℝ) • b - x),
    y = (β / 2) • (((2 : ℝ) • a - ((2 : ℝ) • b - x)) + x) + (1 - β) • b := by rfl
theorem raarOp_eq_dr (β : ℝ) (A B : Set V) (x : V) : raarOp β A B x =
    {y | ∃ b ∈ Metric.metricProjSet B x, ∃ a ∈ Metric.metricProjSet A ((2 : ℝ) • b - x),
      y = β • (a - b + x) + (1 - β) • b} := by
  ext y; simp only [mem_raarOp_iff, Set.mem_ofPred_eq]
  refine exists_congr fun b ↦ and_congr_right' <| exists_congr fun a ↦ and_congr_right' ?_
  rw [show ((2 : ℝ) • a - ((2 : ℝ) • b - x)) + x = (2 : ℝ) • (a - b + x) by module,
    smul_smul, div_mul_cancel₀ β two_ne_zero]

/-- Relaxed-Reflect-Reflect operator $\beta P_A(2 P_B - \mathrm{Id}) - \beta P_B + \mathrm{Id}$. -/
def rrrOp (β : ℝ) (A B : Set V) (x : V) : Set V :=
  {y | ∃ b ∈ Metric.metricProjSet B x, ∃ a ∈ Metric.metricProjSet A ((2 : ℝ) • b - x),
    y = β • a - β • b + x}
theorem rrrOp_def (β : ℝ) (A B : Set V) (x : V) : rrrOp β A B x =
  {y | ∃ b ∈ Metric.metricProjSet B x, ∃ a ∈ Metric.metricProjSet A ((2 : ℝ) • b - x),
    y = β • a - β • b + x} := by rfl
@[simp, grind =] theorem mem_rrrOp_iff {β : ℝ} {A B : Set V} {x y : V} : y ∈ rrrOp β A B x ↔
  ∃ b ∈ Metric.metricProjSet B x, ∃ a ∈ Metric.metricProjSet A ((2 : ℝ) • b - x),
    y = β • a - β • b + x := by rfl
@[simp] theorem rrrOp_one_eq_drOp (A B : Set V) (x : V) : rrrOp 1 A B x = drOp A B x := by
  rw [rrrOp_def, drOp_eq]; simp

/-- DRAP operator $P_A((1 + \beta) P_B - \beta \mathrm{Id}) - \beta (P_B - \mathrm{Id})$. -/
def drapOp (β : ℝ) (A B : Set V) (x : V) : Set V :=
  {y | ∃ b ∈ Metric.metricProjSet B x, ∃ a ∈ Metric.metricProjSet A ((1 + β) • b - β • x),
    y = a - β • (b - x)}
theorem drapOp_def (β : ℝ) (A B : Set V) (x : V) : drapOp β A B x =
  {y | ∃ b ∈ Metric.metricProjSet B x, ∃ a ∈ Metric.metricProjSet A ((1 + β) • b - β • x),
    y = a - β • (b - x)} := by rfl
@[simp, grind =] theorem mem_drapOp_iff {β : ℝ} {A B : Set V} {x y : V} : y ∈ drapOp β A B x ↔
  ∃ b ∈ Metric.metricProjSet B x, ∃ a ∈ Metric.metricProjSet A ((1 + β) • b - β • x),
    y = a - β • (b - x) := by rfl
@[simp] theorem drapOp_zero_eq_apOp (A B : Set V) (x : V) : drapOp 0 A B x = apOp A B x := by
  ext y; simp
@[simp] theorem drapOp_one_eq_drOp (A B : Set V) (x : V) : drapOp 1 A B x = drOp A B x := by
  rw [drapOp_def, drOp_eq]; ext y; simp only [Set.mem_ofPred_eq, one_smul]
  refine exists_congr fun b ↦ and_congr_right' ?_; rw [show (1 + 1 : ℝ) = 2 by norm_num]
  exact exists_congr fun a ↦ and_congr_right' (by rw [show a - (b - x) = a - b + x by abel])

/-- Cyclic Douglas--Rachford operator $T_{\mathrm{CDR}}[\Omega_0, \dots, \Omega_m]$. -/
def cdrOp {m : ℕ} (Ω : Fin (m + 1) → Set V) (x : V) : Set V :=
  Fin.foldr (m + 1) (fun i S ↦ {y | ∃ z ∈ S, y ∈ drOp (Ω i) (Ω (cyclicNext i)) z}) {x}
theorem cdrOp_def {m : ℕ} (Ω : Fin (m + 1) → Set V) (x : V) : cdrOp Ω x =
  Fin.foldr (m + 1) (fun i S ↦ {y | ∃ z ∈ S, y ∈ drOp (Ω i) (Ω (cyclicNext i)) z}) {x} := by rfl
theorem cdrOp_two (Ω : Fin 2 → Set V) (x : V) :
    cdrOp Ω x = {y | ∃ z ∈ drOp (Ω 1) (Ω 0) x, y ∈ drOp (Ω 0) (Ω 1) z} := by
  have hc0 : cyclicNext (0 : Fin 2) = 1 := by decide
  have hc1 : cyclicNext (1 : Fin 2) = 0 := by decide
  ext y; simp [cdrOp_def, Fin.foldr_succ, Fin.foldr_zero, hc0, hc1]

/-- Cyclic RAAR operator $T_{\mathrm{CRAAR}}[\Omega_0, \dots, \Omega_m]$. -/
def craarOp (β : ℝ) {m : ℕ} (Ω : Fin (m + 1) → Set V) (x : V) : Set V :=
  Fin.foldr (m + 1) (fun i S ↦ {y | ∃ z ∈ S, y ∈ raarOp β (Ω i) (Ω (cyclicNext i)) z}) {x}
theorem craarOp_def (β : ℝ) {m : ℕ} (Ω : Fin (m + 1) → Set V) (x : V) : craarOp β Ω x =
  Fin.foldr (m + 1) (fun i S ↦ {y | ∃ z ∈ S, y ∈ raarOp β (Ω i) (Ω (cyclicNext i)) z}) {x} := by
  rfl
theorem craarOp_two (β : ℝ) (Ω : Fin 2 → Set V) (x : V) :
    craarOp β Ω x = {y | ∃ z ∈ raarOp β (Ω 1) (Ω 0) x, y ∈ raarOp β (Ω 0) (Ω 1) z} := by
  have hc0 : cyclicNext (0 : Fin 2) = 1 := by decide
  have hc1 : cyclicNext (1 : Fin 2) = 0 := by decide
  ext y; simp [craarOp_def, Fin.foldr_succ, Fin.foldr_zero, hc0, hc1]
end NormedProjAlgs

/-- On the linear subspace $A = [\Omega_0]_m$, `drapOp` decomposes as the $(1 - \beta, \beta)$
convex combination of the alternating-projection and Douglas--Rachford branches. -/
theorem drapOp_prodSetA_eq_convex_comb {n m : ℕ} [NeZero m] {kX kY kZ : Fin n × Fin n → ℝ}
    (hk_unit : ∀ ξ, kX ξ ^ 2 + kY ξ ^ 2 + kZ ξ ^ 2 = 1) (hk_den : ∀ ξ, 1 + kZ ξ ≠ 0)
    (β : ℝ) (B : Set (HighNAFieldProd n m)) (x : HighNAFieldProd n m) :
    drapOp β (prodSetA m kX kY kZ) B x =
      {y | ∃ b ∈ Metric.metricProjSet B x,
        y = (1 - β) • Metric.nearestPointProj (prodSetA m kX kY kZ) b +
          β • (Metric.nearestPointProj (prodSetA m kX kY kZ) ((2 : ℝ) • b - x) - b + x)} := by
  set A := prodSetA m kX kY kZ
  have hcombo : ∀ (α γ : ℝ) (u v : HighNAFieldProd n m),
      Metric.nearestPointProj A (α • u + γ • v) =
        α • Metric.nearestPointProj A u + γ • Metric.nearestPointProj A v := fun α γ u v ↦ by
    ext d c ξ
    simp only [A, nearestPointProj_prodSetA hk_unit hk_den, Metric.piLpAvg_add,
      Metric.piLpAvg_smul, dupField_def, Metric.diagVec_apply, polModulateField_apply,
      omegaZeroProjCoeff_apply, PiLp.add_apply, PiLp.smul_apply, Complex.real_smul,
      Finset.mul_sum]
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  ext y; simp only [mem_drapOp_iff, Set.mem_ofPred_eq]
  refine exists_congr fun b ↦ and_congr_right' ?_
  have hsingle : Metric.metricProjSet A ((1 + β) • b - β • x) =
      {Metric.nearestPointProj A ((1 + β) • b - β • x)} := by
    rw [metricProjSet_prodSetA hk_unit hk_den, nearestPointProj_prodSetA hk_unit hk_den]
  have hlin : Metric.nearestPointProj A ((1 + β) • b - β • x) =
      (1 - β) • Metric.nearestPointProj A b + β • Metric.nearestPointProj A ((2 : ℝ) • b - x) := by
    rw [show (1 + β) • b - β • x = (1 - β) • b + β • ((2 : ℝ) • b - x) by module, hcombo]
  simp only [hsingle, Set.mem_singleton_iff, exists_eq_left, hlin]
  rw [show (1 - β) • Metric.nearestPointProj A b +
      β • Metric.nearestPointProj A ((2 : ℝ) • b - x) - β • (b - x) =
    (1 - β) • Metric.nearestPointProj A b +
      β • (Metric.nearestPointProj A ((2 : ℝ) • b - x) - b + x) by module]

/-- Multi-valuedness of $T_{\mathrm{AP}}[A_\chi, B]$ on product feasibility sets in general. -/
theorem not_subsingleton_apOp_prodSetAChi_prodSetB_zero {n m : ℕ} [NeZero n] [NeZero m]
    {kX kY kZ amp : Fin n × Fin n → ℝ} (φ : Fin m → Fin n × Fin n → ℝ)
    (hk_unit : ∀ ξ, kX ξ ^ 2 + kY ξ ^ 2 + kZ ξ ^ 2 = 1) (hk_den : ∀ ξ, 1 + kZ ξ ≠ 0)
    (hamp : ∃ ξ, amp ξ ≠ 0) :
    ¬(apOp (prodSetAChi m kX kY kZ amp) (prodSetB φ 0) 0).Subsingleton := by
  have hB : prodSetB φ 0 = {(0 : HighNAFieldProd n m)} := by
    ext w; simp only [mem_prodSetB_iff, Pi.zero_apply, Set.mem_singleton_iff]
    refine ⟨fun hw ↦ highNAFieldProd_ext fun d ↦ norm_eq_zero.mp <| sq_eq_zero_iff.mp ?_,
      fun hw d ↦ by subst hw; rw [mem_omegaDiv_iff]; intro ξ; simp [propOp_zero]⟩
    rw [← sum_norm_sq_propOp (φ d) (w d)]
    simpa using Finset.sum_eq_zero fun ξ _ ↦ mem_omegaDiv_iff.mp (hw d) ξ
  have hap : apOp (prodSetAChi m kX kY kZ amp) (prodSetB φ 0) 0 =
      Metric.metricProjSet (prodSetAChi m kX kY kZ amp) 0 := by
    ext a; simp only [apOp_def, hB, Metric.metricProjSet_singleton, Set.mem_ofPred_eq,
      Set.mem_singleton_iff, exists_eq_left]
  rw [hap]; exact not_subsingleton_metricProjSet_prodSetAChi_zero hk_unit hk_den hamp

end Papers.arxiv_2107_10062

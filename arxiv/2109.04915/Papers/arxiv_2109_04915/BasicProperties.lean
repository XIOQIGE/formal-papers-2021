module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michiel van den Berg, Andrea Malchiodi, "On
   some variational problems involving capacity, torsional rigidity, perimeter and measure",
   arXiv:2109.04915 (v2), https://arxiv.org/abs/2109.04915, DOI:
   https://doi.org/10.1515/acv-2021-0076. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_04915.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.BoundedVariation.Ball
import TauCeti.Analysis.BoundedVariation.Dilation
import TauCeti.Analysis.BoundedVariation.Isoperimetric

/-!
# Scaling, Rigid-Motion Invariance, and Ball/Ellipsoid Evaluations (`arXiv:2109.04915v2`)

Proves rigid-motion (`TorsionalRigidity.mapOpens`) and homothetic (`scaleOpens`) scaling laws for
`T_paper`, `newtonCap`, `logCap`, `perim`, `G`, `H`, `G_alpha`, `H_alpha`, together with explicit
evaluations on Euclidean balls and ellipsoids and eccentricity bounds (`(e30)`).
-/

open MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal Pointwise

namespace Papers.arxiv_2109_04915

public section

noncomputable section

/-! ### 1. Rigid-Motion Invariance and Explicit Ball/Ellipsoid Evaluations -/

theorem T_paper_mapOpens {d : ℕ}
    (g : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d))
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    T_paper (TorsionalRigidity.mapOpens g Ω) = T_paper Ω := by
  rw [T_paper_def, T_paper_def, TorsionalRigidity.torsionalRigidity_mapOpens]

theorem T_paper_ballOpen {d : ℕ} [NeZero d] (x₀ : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) :
    T_paper (TauCeti.PDE.ballOpen x₀ r) = r ^ (d + 2) * tau d := by
  rw [T_paper_def, TauCeti.PDE.torsionalRigidity_ball x₀ hr, tau_def, omega_def]
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  field_simp [hd0]

theorem T_paper_openEllipsoidOpen {d : ℕ} [NeZero d] {a : Fin d → ℝ} (ha : ∀ i, 0 < a i) :
    T_paper (TorsionalRigidity.openEllipsoidOpen a) =
      (omega d / ((d : ℝ) + 2)) * (∏ i, a i) * (∑ i, (a i)⁻¹ ^ 2)⁻¹ := by
  rw [T_paper_def, TorsionalRigidity.torsionalRigidity_openEllipsoid ha, omega_def]

theorem newtonCap_image_affineIsometryEquiv {d : ℕ}
    (g : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d))
    (K : Set (EuclideanSpace ℝ (Fin d))) :
    newtonCap (g '' K) = newtonCap K := by
  rw [newtonCap_def, newtonCap_def,
    MeasureTheory.dirichletCapacity_top_image_affineIsometryEquiv]

theorem newtonCap_smul {d : ℕ} (hd : 2 ≤ d) {t : ℝ} (ht : 0 < t)
    (K : Set (EuclideanSpace ℝ (Fin d))) :
    newtonCap ((t • ·) '' K) = t ^ (d - 2) * newtonCap K := by
  rw [newtonCap_def, newtonCap_def, MeasureTheory.dirichletCapacity_top_smul hd ht,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg ht.le _)]

theorem newtonCap_closedBall {d : ℕ} (hd : 3 ≤ d)
    (x₀ : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 ≤ r) :
    newtonCap (Metric.closedBall x₀ r) = r ^ (d - 2) * kappa d := by
  rw [newtonCap_def, MeasureTheory.dirichletCapacity_closedBall_top hd x₀ hr,
    ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg hr _) (by
      have : (3 : ℝ) ≤ d := by exact_mod_cast hd
      exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) measureReal_nonneg)),
    kappa_def, omega_def]

theorem newtonCap_closedEllipsoid {d : ℕ} (hd : 3 ≤ d) {a : Fin d → ℝ} (ha : ∀ i, 0 < a i) :
    newtonCap (Convex.closedEllipsoid a) =
      (kappa d / ((d : ℝ) / 2 - 1)) * (MeasureTheory.ellipsoidCapacityIntegral a)⁻¹ := by
  rw [newtonCap_def, MeasureTheory.dirichletCapacity_closedEllipsoid hd ha, kappa_def, omega_def]

theorem logCap_image_affineIsometryEquiv
    (g : EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2))
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : Bornology.IsBounded K) :
    logCap (g '' K) = logCap K := by
  rw [logCap_def, logCap_def, Complex.logCapacity_image_affineIsometryEquiv g hK]

theorem logCap_smul {t : ℝ} (ht : 0 < t) {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hK : Bornology.IsBounded K) :
    logCap ((t • ·) '' K) = t * logCap K := by
  have himg : Complex.euclideanFinTwoEquivComplex '' ((t • ·) '' K) =
      ((t : ℂ) * ·) '' (Complex.euclideanFinTwoEquivComplex '' K) := by
    ext z; simp only [Set.mem_image]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨Complex.euclideanFinTwoEquivComplex x, ⟨x, hx, rfl⟩,
        by rw [map_smul, Complex.real_smul]⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨t • x, ⟨x, hx, rfl⟩, by rw [map_smul, Complex.real_smul]⟩
  rw [logCap_def, logCap_def, himg, Complex.logCapacity_image_mul_left (t : ℂ)
    (Complex.euclideanFinTwoEquivComplex.lipschitzWith.isBounded_image hK),
    Complex.norm_real, Real.norm_of_nonneg ht.le]

theorem logCap_closedBall (x₀ : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 ≤ r) :
    logCap (Metric.closedBall x₀ r) = r := by
  have himg : Complex.euclideanFinTwoEquivComplex '' Metric.closedBall x₀ r =
      Metric.closedBall (Complex.euclideanFinTwoEquivComplex x₀) r := by
    ext z; simp only [Set.mem_image, Metric.mem_closedBall, dist_eq_norm]
    constructor
    · rintro ⟨x, hx, rfl⟩; rwa [← map_sub, Complex.euclideanFinTwoEquivComplex.norm_map]
    · intro hz
      refine ⟨Complex.euclideanFinTwoEquivComplex.symm z, ?_,
        Complex.euclideanFinTwoEquivComplex.apply_symm_apply z⟩
      rwa [← Complex.euclideanFinTwoEquivComplex.norm_map, map_sub,
        Complex.euclideanFinTwoEquivComplex.apply_symm_apply]
  rw [logCap_def, himg, Complex.logCapacity_closedBall _ hr]

theorem logCap_openEllipsoid_finTwo {a₁ a₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) :
    logCap (Convex.openEllipsoid ![a₁, a₂]) = (a₁ + a₂) / 2 := by
  have himg : Complex.euclideanFinTwoEquivComplex '' Convex.openEllipsoid ![a₁, a₂] =
      {z : ℂ | (z.re / a₁) ^ 2 + (z.im / a₂) ^ 2 < 1} := by
    ext z
    simp only [Set.mem_image, Convex.mem_openEllipsoid, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨x, hx, rfl⟩; simpa [Complex.euclideanFinTwoEquivComplex_apply] using hx
    · intro hz
      refine ⟨Complex.euclideanFinTwoEquivComplex.symm z, ?_,
        Complex.euclideanFinTwoEquivComplex.apply_symm_apply z⟩
      simpa [Complex.euclideanFinTwoEquivComplex_symm_apply] using hz
  rw [logCap_def, himg, Complex.logCapacity_ellipse ha₁ ha₂]

theorem perim_convex_mapOpens {d : ℕ}
    (g : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d))
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hconv : Convex ℝ (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    perim (TorsionalRigidity.mapOpens g Ω : Set (EuclideanSpace ℝ (Fin d))) =
      perim (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
  have himg := TorsionalRigidity.coe_mapOpens g Ω
  have hconv' : Convex ℝ (TorsionalRigidity.mapOpens g Ω : Set (EuclideanSpace ℝ (Fin d))) :=
    TorsionalRigidity.convex_mapOpens g hconv
  have hfr : frontier (g '' (Ω : Set (EuclideanSpace ℝ (Fin d)))) =
      g '' frontier (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
    (g.toHomeomorph.image_frontier _).symm
  rw [perim_def, perim_def,
    Convex.perimeter_eq_euclideanHausdorffMeasure_frontier hconv'
      (TorsionalRigidity.mapOpens g Ω).isOpen,
    Convex.perimeter_eq_euclideanHausdorffMeasure_frontier hconv Ω.isOpen,
    himg, hfr, g.isometry.euclideanHausdorffMeasure_image]

theorem perim_ball {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) :
    perim (Metric.ball x₀ r) = (d : ℝ) * r ^ (d - 1) * omega d := by
  rw [perim_def, TauCeti.perimeter_ball (μ := volume) hr, finrank_euclideanSpace_fin,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (pow_nonneg hr.le _), omega_def, measureReal_def]

theorem perim_isoperimetric {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hbdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hper : TauCeti.perimeter volume ⊤ (Ω : Set (EuclideanSpace ℝ (Fin d))) ≠ ∞) :
    (d : ℝ) * omega d ^ ((d : ℝ)⁻¹) *
        volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) ^ (1 - (d : ℝ)⁻¹) ≤
      perim (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
  have hpos : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) ≠ 0 :=
    (Ω.isOpen.measure_pos volume hne).ne'
  have hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) ≠ ∞ := hbdd.measure_lt_top.ne
  simpa only [finrank_euclideanSpace_fin, omega_def, perim_def] using
    MeasureTheory.NullMeasurableSet.mul_volume_real_rpow_mul_le_perimeter_toReal
      Ω.isOpen.measurableSet.nullMeasurableSet hfin hpos hper

/-! ### 2. Homothetic Scaling `scaleOpens` -/

/-- Homothetic scaling of an open set in `ℝ^d`. -/
def scaleOpens {d : ℕ} (t : ℝ) (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    Opens (EuclideanSpace ℝ (Fin d)) :=
  Opens.comap ⟨fun y ↦ t⁻¹ • y, continuous_const_smul t⁻¹⟩ Ω

theorem scaleOpens_def {d : ℕ} (t : ℝ) (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    scaleOpens t Ω = Opens.comap ⟨fun y ↦ t⁻¹ • y, continuous_const_smul t⁻¹⟩ Ω := by rfl

@[simp]
theorem mem_scaleOpens {d : ℕ} {t : ℝ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {y : EuclideanSpace ℝ (Fin d)} : y ∈ scaleOpens t Ω ↔ t⁻¹ • y ∈ Ω := by rfl

theorem coe_scaleOpens {d : ℕ} {t : ℝ} (ht : 0 < t) (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    (scaleOpens t Ω : Set (EuclideanSpace ℝ (Fin d))) = (t • ·) '' (Ω : Set _) := by
  ext y; simp only [SetLike.mem_coe, mem_scaleOpens, Set.mem_image]
  exact ⟨fun hy ↦ ⟨t⁻¹ • y, hy, smul_inv_smul₀ ht.ne' y⟩,
    fun ⟨x, hx, hxy⟩ ↦ by rw [← hxy, inv_smul_smul₀ ht.ne']; exact hx⟩

theorem closure_scaleOpens {d : ℕ} {t : ℝ} (ht : 0 < t) (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    closure (scaleOpens t Ω : Set (EuclideanSpace ℝ (Fin d))) =
      (t • ·) '' closure (Ω : Set _) := by
  rw [coe_scaleOpens ht]
  exact ((Homeomorph.smulOfNeZero t ht.ne').image_closure
    (Ω : Set (EuclideanSpace ℝ (Fin d)))).symm

theorem nonempty_scaleOpens {d : ℕ} {t : ℝ} (ht : 0 < t)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty) :
    (scaleOpens t Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty := by
  rw [coe_scaleOpens ht]; exact hne.image _

theorem isBounded_scaleOpens {d : ℕ} {t : ℝ} (ht : 0 < t)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hbdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    Bornology.IsBounded (scaleOpens t Ω : Set (EuclideanSpace ℝ (Fin d))) := by
  rw [coe_scaleOpens ht]
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  refine (isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin d))) (r := t * R)).subset ?_
  rintro _ ⟨x, hx, rfl⟩
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg ht.le]
  exact mul_le_mul_of_nonneg_left (by simpa [mem_closedBall_zero_iff] using hR hx) ht.le

theorem convex_scaleOpens {d : ℕ} {t : ℝ} (ht : 0 < t)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hconv : Convex ℝ (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    Convex ℝ (scaleOpens t Ω : Set (EuclideanSpace ℝ (Fin d))) := by
  rw [coe_scaleOpens ht]; exact hconv.smul t

theorem volume_real_scaleOpens {d : ℕ} {t : ℝ} (ht : 0 < t)
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    volume.real (scaleOpens t Ω : Set (EuclideanSpace ℝ (Fin d))) =
      t ^ d * volume.real (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
  have hsm := Measure.addHaar_smul (volume : Measure (EuclideanSpace ℝ (Fin d))) t
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
  rw [coe_scaleOpens ht, Set.image_smul, measureReal_def, hsm,
    finrank_euclideanSpace_fin, abs_of_nonneg (pow_nonneg ht.le _), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg ht.le _), measureReal_def]

theorem diam_scaleOpens {d : ℕ} {t : ℝ} (ht : 0 < t) (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    Metric.diam (scaleOpens t Ω : Set (EuclideanSpace ℝ (Fin d))) =
      t * Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
  rw [coe_scaleOpens ht]
  by_cases hbdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))
  · refine le_antisymm ?_ ?_
    · refine Metric.diam_le_of_forall_dist_le (mul_nonneg ht.le Metric.diam_nonneg) ?_
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg ht.le, ← dist_eq_norm]
      exact mul_le_mul_of_nonneg_left (Metric.dist_le_diam_of_mem hbdd hx hy) ht.le
    · rw [mul_comm, ← le_div_iff₀ ht]
      refine Metric.diam_le_of_forall_dist_le (div_nonneg Metric.diam_nonneg ht.le) ?_
      intro x hx y hy
      rw [le_div_iff₀ ht]
      have hdist : dist x y * t = dist (t • x) (t • y) := by
        rw [dist_eq_norm (t • x), ← smul_sub, norm_smul, Real.norm_of_nonneg ht.le, mul_comm,
          dist_eq_norm]
      have hbdd' : Bornology.IsBounded ((t • ·) '' (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
        simpa [← coe_scaleOpens ht] using isBounded_scaleOpens ht hbdd
      rw [hdist]; exact Metric.dist_le_diam_of_mem hbdd' ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
  · have hnb : ¬ Bornology.IsBounded ((t • ·) '' (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
      intro hb
      have hsub : (Ω : Set (EuclideanSpace ℝ (Fin d))) ⊆
          (t⁻¹ • ·) '' ((t • ·) '' (Ω : Set (EuclideanSpace ℝ (Fin d)))) := fun x hx ↦
        ⟨t • x, ⟨x, hx, rfl⟩, inv_smul_smul₀ ht.ne' x⟩
      obtain ⟨R, hR⟩ := hb.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
      refine hbdd ((isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin d)))
        (r := t⁻¹ * R)).subset (hsub.trans ?_))
      rintro _ ⟨y, hy, rfl⟩
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ht.le)]
      exact mul_le_mul_of_nonneg_left (by simpa [mem_closedBall_zero_iff] using hR hy)
        (inv_nonneg.2 ht.le)
    rw [Metric.diam_eq_zero_of_unbounded hnb, Metric.diam_eq_zero_of_unbounded hbdd, mul_zero]

theorem T_paper_scaleOpens {d : ℕ} [NeZero d] {t : ℝ} (ht : 0 < t)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hbdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    T_paper (scaleOpens t Ω) = t ^ (d + 2) * T_paper Ω := by
  rw [T_paper_def, T_paper_def, scaleOpens_def, TauCeti.PDE.torsionalRigidity_dilate hbdd ht]; ring

theorem perim_scaleOpens {d : ℕ} {t : ℝ} (ht : 0 < t)
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    perim (scaleOpens t Ω : Set (EuclideanSpace ℝ (Fin d))) =
      t ^ (d - 1) * perim (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
  have h1 : MapsTo (fun x : EuclideanSpace ℝ (Fin d) ↦ t • x)
      (⊤ : Opens (EuclideanSpace ℝ (Fin d))) (⊤ : Opens (EuclideanSpace ℝ (Fin d))) :=
    fun _ _ ↦ trivial
  have h2 : MapsTo (fun y : EuclideanSpace ℝ (Fin d) ↦ t⁻¹ • y)
      (⊤ : Opens (EuclideanSpace ℝ (Fin d))) (⊤ : Opens (EuclideanSpace ℝ (Fin d))) :=
    fun _ _ ↦ trivial
  have hsmul : (scaleOpens t Ω : Set (EuclideanSpace ℝ (Fin d))) =
      t • (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
    rw [coe_scaleOpens ht, Set.image_smul]
  rw [perim_def, perim_def, hsmul, TauCeti.perimeter_smul ht.ne' h1 h2, finrank_euclideanSpace_fin,
    abs_of_pos ht, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg ht.le _)]

/-! ### 3. Invariance, Scaling, and Ball Values for `G`, `H`, `G_α`, `H_α` -/

theorem G_mapOpens {d : ℕ} (g : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d))
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    G (TorsionalRigidity.mapOpens g Ω) = G Ω := by
  have hcl : closure (g '' (Ω : Set (EuclideanSpace ℝ (Fin d)))) =
      g '' closure (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
    (g.toHomeomorph.image_closure _).symm
  rw [G_def, G_def, T_paper_mapOpens, TorsionalRigidity.coe_mapOpens, hcl,
    newtonCap_image_affineIsometryEquiv, ← TorsionalRigidity.coe_mapOpens g Ω,
    TorsionalRigidity.volume_real_mapOpens]

theorem G_scaleOpens {d : ℕ} (hd : 2 ≤ d) {t : ℝ} (ht : 0 < t)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hbdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    G (scaleOpens t Ω) = G Ω := by
  have : NeZero d := ⟨by omega⟩
  rw [G_def, G_def, T_paper_scaleOpens ht hbdd, closure_scaleOpens ht,
    newtonCap_smul hd ht, volume_real_scaleOpens ht, mul_pow]
  have hpow : t ^ (d + 2) * t ^ (d - 2) = (t ^ d) ^ 2 := by
    rw [← pow_add, ← pow_mul]; congr 1; omega
  set S : Set (EuclideanSpace ℝ (Fin d)) := (Ω : Set (EuclideanSpace ℝ (Fin d)))
  set A := T_paper Ω * newtonCap (closure S)
  set B := volume.real S ^ 2
  have hmul : (t ^ (d + 2) * T_paper Ω) * (t ^ (d - 2) * newtonCap (closure S)) =
      (t ^ d) ^ 2 * A := by
    calc (t ^ (d + 2) * T_paper Ω) * (t ^ (d - 2) * newtonCap (closure S))
        = (t ^ (d + 2) * t ^ (d - 2)) * A := by dsimp [A]; ring
      _ = (t ^ d) ^ 2 * A := by rw [hpow]
  change (t ^ (d + 2) * T_paper Ω) * (t ^ (d - 2) * newtonCap (closure S)) /
      ((t ^ d) ^ 2 * B) = A / B
  rw [hmul, mul_div_mul_left A B (pow_ne_zero 2 (pow_ne_zero d ht.ne'))]

theorem G_ballOpen {d : ℕ} (hd : 3 ≤ d) (x₀ : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) :
    G (TauCeti.PDE.ballOpen x₀ r) = kappa d * tau d / omega d ^ 2 := by
  have : NeZero d := ⟨by omega⟩
  have hvol : volume.real (TauCeti.PDE.ballOpen x₀ r : Set (EuclideanSpace ℝ (Fin d))) =
      r ^ d * omega d := by
    rw [TauCeti.PDE.coe_ballOpen, measureReal_def, Measure.addHaar_ball volume x₀ hr.le,
      finrank_euclideanSpace_fin, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr.le _),
      omega_def, measureReal_def]
  rw [G_def, T_paper_ballOpen x₀ hr, hvol, TauCeti.PDE.coe_ballOpen, closure_ball x₀ hr.ne',
    newtonCap_closedBall hd x₀ hr.le, mul_pow]
  have hpow : r ^ (d + 2) * r ^ (d - 2) = (r ^ d) ^ 2 := by
    rw [← pow_add, ← pow_mul]; congr 1; omega
  have hnum : (r ^ (d + 2) * tau d) * (r ^ (d - 2) * kappa d) =
      (r ^ d) ^ 2 * (kappa d * tau d) := by
    calc (r ^ (d + 2) * tau d) * (r ^ (d - 2) * kappa d)
        = (r ^ (d + 2) * r ^ (d - 2)) * (kappa d * tau d) := by ring
      _ = (r ^ d) ^ 2 * (kappa d * tau d) := by rw [hpow]
  rw [hnum, mul_div_mul_left _ _ (pow_ne_zero 2 (pow_ne_zero d hr.ne'))]

theorem H_mapOpens (g : EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2))
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hbdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :
    H (TorsionalRigidity.mapOpens g Ω) = H Ω := by
  have hcl : closure (g '' (Ω : Set (EuclideanSpace ℝ (Fin 2)))) =
      g '' closure (Ω : Set (EuclideanSpace ℝ (Fin 2))) :=
    (g.toHomeomorph.image_closure _).symm
  rw [H_def, H_def, T_paper_mapOpens, TorsionalRigidity.coe_mapOpens, hcl,
    logCap_image_affineIsometryEquiv g hbdd.closure, ← TorsionalRigidity.coe_mapOpens g Ω,
    TorsionalRigidity.volume_real_mapOpens]

theorem H_scaleOpens {t : ℝ} (ht : 0 < t) {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hbdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :
    H (scaleOpens t Ω) = H Ω := by
  rw [H_def, H_def, T_paper_scaleOpens ht hbdd, closure_scaleOpens ht,
    logCap_smul ht hbdd.closure, volume_real_scaleOpens ht]
  have hsqrt : Real.sqrt (t ^ (2 + 2) * T_paper Ω) = t ^ 2 * Real.sqrt (T_paper Ω) := by
    rw [show t ^ (2 + 2) = (t ^ 2) ^ 2 by ring, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (sq_nonneg t)]
  set S : Set (EuclideanSpace ℝ (Fin 2)) := (Ω : Set (EuclideanSpace ℝ (Fin 2)))
  have hrpow : (t ^ 2 * volume.real S) ^ ((3 : ℝ) / 2) = t ^ 3 * volume.real S ^ ((3 : ℝ) / 2) := by
    rw [Real.mul_rpow (sq_nonneg t) measureReal_nonneg, ← Real.rpow_natCast t 2,
      ← Real.rpow_mul ht.le, show (↑(2 : ℕ) : ℝ) * ((3 : ℝ) / 2) = ((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
  rw [hsqrt]; change (t ^ 2 * √(T_paper Ω)) * (t * logCap (closure S)) /
      ((t ^ 2 * volume.real S) ^ ((3 : ℝ) / 2)) =
    √(T_paper Ω) * logCap (closure S) / volume.real S ^ ((3 : ℝ) / 2)
  rw [hrpow]
  set A := Real.sqrt (T_paper Ω) * logCap (closure S)
  set B := volume.real S ^ ((3 : ℝ) / 2)
  have hmul : (t ^ 2 * Real.sqrt (T_paper Ω)) * (t * logCap (closure S)) = t ^ 3 * A := by
    dsimp [A]; ring
  rw [hmul, mul_div_mul_left A B (pow_ne_zero 3 ht.ne')]

theorem H_ballOpen (x₀ : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 < r) :
    H (TauCeti.PDE.ballOpen x₀ r) = (2 : ℝ) ^ (-(3 / 2 : ℝ)) * Real.pi⁻¹ := by
  have hvol : volume.real (TauCeti.PDE.ballOpen x₀ r : Set (EuclideanSpace ℝ (Fin 2))) =
      r ^ 2 * Real.pi := by
    rw [TauCeti.PDE.coe_ballOpen, measureReal_def, Measure.addHaar_ball volume x₀ hr.le,
      finrank_euclideanSpace_fin, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg r),
      ← measureReal_def, ← omega_def, omega_two]
  have htau2 : tau 2 = Real.pi / 8 := by rw [tau_def, omega_two]; norm_num
  rw [H_def, T_paper_ballOpen x₀ hr, htau2, hvol, TauCeti.PDE.coe_ballOpen,
    closure_ball x₀ hr.ne', logCap_closedBall x₀ hr.le]
  have hsqrt : Real.sqrt (r ^ (2 + 2) * (Real.pi / 8)) =
      r ^ 2 * (Real.sqrt Real.pi * (2 : ℝ) ^ (-(3 / 2 : ℝ))) := by
    rw [show r ^ (2 + 2) = (r ^ 2) ^ 2 by ring, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (sq_nonneg r), Real.sqrt_div Real.pi_pos.le,
      show (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) by norm_num, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
      ← Real.rpow_mul (by norm_num), div_eq_mul_inv, ← Real.rpow_neg (by norm_num)]
    ring_nf
  have hrpow : (r ^ 2 * Real.pi) ^ ((3 : ℝ) / 2) = r ^ 3 * (Real.sqrt Real.pi * Real.pi) := by
    rw [Real.mul_rpow (sq_nonneg r) Real.pi_pos.le, ← Real.rpow_natCast r 2,
      ← Real.rpow_mul hr.le, show (↑(2 : ℕ) : ℝ) * ((3 : ℝ) / 2) = ((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, show (3 : ℝ) / 2 = 1 / 2 + 1 by norm_num, Real.rpow_add Real.pi_pos,
      ← Real.sqrt_eq_rpow, Real.rpow_one]
  rw [hsqrt, hrpow]
  field_simp [hr.ne', Real.sqrt_ne_zero'.2 Real.pi_pos, Real.pi_ne_zero]

theorem G_alpha_convex_mapOpens {d : ℕ} (α : ℝ)
    (g : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d))
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hconv : Convex ℝ (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    G_alpha α (TorsionalRigidity.mapOpens g Ω) = G_alpha α Ω := by
  have hcl : closure (g '' (Ω : Set (EuclideanSpace ℝ (Fin d)))) =
      g '' closure (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
    (g.toHomeomorph.image_closure _).symm
  rw [G_alpha_def, G_alpha_def, T_paper_mapOpens, TorsionalRigidity.coe_mapOpens, hcl,
    newtonCap_image_affineIsometryEquiv, ← TorsionalRigidity.coe_mapOpens g Ω,
    TorsionalRigidity.volume_real_mapOpens, perim_convex_mapOpens g hconv]

theorem G_alpha_scaleOpens {d : ℕ} (hd : 3 ≤ d) (α : ℝ) {t : ℝ} (ht : 0 < t)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hbdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    G_alpha α (scaleOpens t Ω) = G_alpha α Ω := by
  have : NeZero d := ⟨by omega⟩
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1 : (d : ℝ) - 1 ≠ 0 := by linarith
  rw [G_alpha_def, G_alpha_def, T_paper_scaleOpens ht hbdd, closure_scaleOpens ht,
    newtonCap_smul (by omega) ht, volume_real_scaleOpens ht, perim_scaleOpens ht,
    Real.mul_rpow (pow_nonneg ht.le _) measureReal_nonneg,
    Real.mul_rpow (pow_nonneg ht.le _) (perim_nonneg _)]
  have hexp : t ^ (d + 2) * t ^ (d - 2) =
      (t ^ d) ^ α * (t ^ (d - 1)) ^ ((d : ℝ) * (2 - α) / ((d : ℝ) - 1)) := by
    rw [← pow_add, show (d + 2) + (d - 2) = 2 * d by omega, ← Real.rpow_natCast t (2 * d),
      ← Real.rpow_natCast t d, ← Real.rpow_natCast t (d - 1), ← Real.rpow_mul ht.le,
      ← Real.rpow_mul ht.le, ← Real.rpow_add ht, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one,
      Nat.cast_mul, Nat.cast_ofNat]
    congr 1; field_simp [hd1]; ring
  set S : Set (EuclideanSpace ℝ (Fin d)) := (Ω : Set (EuclideanSpace ℝ (Fin d)))
  set A := T_paper Ω * newtonCap (closure S)
  set B := volume.real S ^ α * perim S ^ ((d : ℝ) * (2 - α) / ((d : ℝ) - 1))
  set C := (t ^ d) ^ α * (t ^ (d - 1)) ^ ((d : ℝ) * (2 - α) / ((d : ℝ) - 1))
  have hc : C ≠ 0 := mul_ne_zero (Real.rpow_pos_of_pos (pow_pos ht d) _).ne'
    (Real.rpow_pos_of_pos (pow_pos ht (d - 1)) _).ne'
  have hnum : (t ^ (d + 2) * T_paper Ω) * (t ^ (d - 2) * newtonCap (closure S)) = C * A := by
    calc (t ^ (d + 2) * T_paper Ω) * (t ^ (d - 2) * newtonCap (closure S))
        = (t ^ (d + 2) * t ^ (d - 2)) * A := by dsimp [A]; ring
      _ = C * A := by rw [hexp]
  have hden : ((t ^ d) ^ α * volume.real S ^ α) *
      ((t ^ (d - 1)) ^ ((d : ℝ) * (2 - α) / ((d : ℝ) - 1)) *
        perim S ^ ((d : ℝ) * (2 - α) / ((d : ℝ) - 1))) = C * B := by
    dsimp [B, C]; ring
  change (t ^ (d + 2) * T_paper Ω) * (t ^ (d - 2) * newtonCap (closure S)) /
      (((t ^ d) ^ α * volume.real S ^ α) *
        ((t ^ (d - 1)) ^ ((d : ℝ) * (2 - α) / ((d : ℝ) - 1)) *
          perim S ^ ((d : ℝ) * (2 - α) / ((d : ℝ) - 1)))) = A / B
  rw [hnum, hden, mul_div_mul_left A B hc]

theorem G_alpha_ballOpen {d : ℕ} (hd : 3 ≤ d) (α : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) :
    G_alpha α (TauCeti.PDE.ballOpen x₀ r) =
      G (TauCeti.PDE.ballOpen (d := d) 0 1) * omega d ^ (2 - α) *
        ((d : ℝ) * omega d) ^ ((d : ℝ) * (α - 2) / ((d : ℝ) - 1)) := by
  have : NeZero d := ⟨by omega⟩
  have h1 : TauCeti.PDE.ballOpen x₀ r =
      TorsionalRigidity.mapOpens (AffineIsometryEquiv.vaddConst ℝ x₀)
        (scaleOpens r (TauCeti.PDE.ballOpen 0 1)) := by
    ext y
    simp only [SetLike.mem_coe, TauCeti.PDE.mem_ballOpen, TorsionalRigidity.mem_mapOpens,
      mem_scaleOpens, mem_ball, dist_eq_norm, sub_zero]
    have hv : (AffineIsometryEquiv.vaddConst ℝ x₀).symm y = y - x₀ := by
      simp [sub_eq_add_neg]
    rw [hv, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le), inv_mul_lt_iff₀ hr, mul_one]
  have hcb0 : Convex ℝ (TauCeti.PDE.ballOpen (d := d) 0 1 : Set (EuclideanSpace ℝ (Fin d))) := by
    rw [TauCeti.PDE.coe_ballOpen]; exact convex_ball 0 1
  have hcb : Convex ℝ
      (scaleOpens r (TauCeti.PDE.ballOpen (d := d) 0 1) : Set (EuclideanSpace ℝ (Fin d))) :=
    convex_scaleOpens hr hcb0
  rw [h1, G_alpha_convex_mapOpens α _ (Ω := scaleOpens r (TauCeti.PDE.ballOpen 0 1)) hcb,
    G_alpha_scaleOpens hd α hr (TauCeti.PDE.isBounded_ballOpen 0 1),
    G_alpha_def, G_ballOpen hd 0 zero_lt_one, T_paper_ballOpen 0 zero_lt_one,
    TauCeti.PDE.coe_ballOpen, closure_ball 0 one_ne_zero, newtonCap_closedBall hd 0 zero_le_one,
    perim_ball 0 zero_lt_one]
  have hvol1 : volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) = omega d :=
    (omega_def d).symm
  simp only [hvol1, one_pow, one_mul, mul_one]
  have hpow_om : omega d ^ α * omega d ^ (2 - α) = omega d ^ 2 := by
    rw [← Real.rpow_add (omega_pos d), show α + (2 - α) = (2 : ℝ) by ring, Real.rpow_two]
  have hper_neg : ((d : ℝ) * omega d) ^ ((d : ℝ) * (2 - α) / ((d : ℝ) - 1)) =
      (((d : ℝ) * omega d) ^ ((d : ℝ) * (α - 2) / ((d : ℝ) - 1)))⁻¹ := by
    rw [← Real.rpow_neg (mul_nonneg (by positivity) (omega_pos d).le)]; congr 1; ring
  rw [hper_neg, ← hpow_om]
  have hne1 : omega d ^ α ≠ 0 := (Real.rpow_pos_of_pos (omega_pos d) _).ne'
  have hne2 : omega d ^ (2 - α) ≠ 0 := (Real.rpow_pos_of_pos (omega_pos d) _).ne'
  have hne3 : ((d : ℝ) * omega d) ^ ((d : ℝ) * (α - 2) / ((d : ℝ) - 1)) ≠ 0 :=
    (Real.rpow_pos_of_pos (mul_pos (by positivity) (omega_pos d)) _).ne'
  field_simp [hne1, hne2, hne3]

theorem H_alpha_convex_mapOpens (α : ℝ)
    (g : EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2))
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hbdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (hconv : Convex ℝ (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :
    H_alpha α (TorsionalRigidity.mapOpens g Ω) = H_alpha α Ω := by
  have hcl : closure (g '' (Ω : Set (EuclideanSpace ℝ (Fin 2)))) =
      g '' closure (Ω : Set (EuclideanSpace ℝ (Fin 2))) :=
    (g.toHomeomorph.image_closure _).symm
  rw [H_alpha_def, H_alpha_def, T_paper_mapOpens, TorsionalRigidity.coe_mapOpens, hcl,
    logCap_image_affineIsometryEquiv g hbdd.closure, ← TorsionalRigidity.coe_mapOpens g Ω,
    TorsionalRigidity.volume_real_mapOpens, perim_convex_mapOpens g hconv]

theorem H_alpha_scaleOpens (α : ℝ) {t : ℝ} (ht : 0 < t)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hbdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :
    H_alpha α (scaleOpens t Ω) = H_alpha α Ω := by
  rw [H_alpha_def, H_alpha_def, T_paper_scaleOpens ht hbdd, closure_scaleOpens ht,
    logCap_smul ht hbdd.closure, volume_real_scaleOpens ht, perim_scaleOpens ht]
  have hsqrt : Real.sqrt (t ^ (2 + 2) * T_paper Ω) = t ^ 2 * Real.sqrt (T_paper Ω) := by
    rw [show t ^ (2 + 2) = (t ^ 2) ^ 2 by ring, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (sq_nonneg t)]
  rw [hsqrt, Real.mul_rpow (pow_nonneg ht.le _) measureReal_nonneg,
    Real.mul_rpow (pow_nonneg ht.le _) (perim_nonneg _)]
  have hexp : t ^ 3 = (t ^ 2) ^ α * (t ^ (2 - 1 : ℕ)) ^ (3 - 2 * α) := by
    rw [pow_one, ← Real.rpow_natCast t 2, ← Real.rpow_natCast t 3, ← Real.rpow_mul ht.le,
      ← Real.rpow_add ht]; congr 1; ring
  set S : Set (EuclideanSpace ℝ (Fin 2)) := (Ω : Set (EuclideanSpace ℝ (Fin 2)))
  set A := Real.sqrt (T_paper Ω) * logCap (closure S)
  set B := volume.real S ^ α * perim S ^ (3 - 2 * α)
  set C := (t ^ 2) ^ α * (t ^ (2 - 1 : ℕ)) ^ (3 - 2 * α)
  have hc : C ≠ 0 := mul_ne_zero (Real.rpow_pos_of_pos (pow_pos ht 2) _).ne'
    (Real.rpow_pos_of_pos (pow_pos ht 1) _).ne'
  have hnum : (t ^ 2 * Real.sqrt (T_paper Ω)) * (t * logCap (closure S)) = C * A := by
    calc (t ^ 2 * Real.sqrt (T_paper Ω)) * (t * logCap (closure S))
        = t ^ 3 * A := by dsimp [A]; ring
      _ = C * A := by rw [hexp]
  have hden : ((t ^ 2) ^ α * volume.real S ^ α) *
      ((t ^ (2 - 1 : ℕ)) ^ (3 - 2 * α) * perim S ^ (3 - 2 * α)) = C * B := by
    dsimp [B, C]; ring
  change (t ^ 2 * √(T_paper Ω)) * (t * logCap (closure S)) /
      (((t ^ 2) ^ α * volume.real S ^ α) *
        ((t ^ (2 - 1 : ℕ)) ^ (3 - 2 * α) * perim S ^ (3 - 2 * α))) = A / B
  rw [hnum, hden, mul_div_mul_left A B hc]

theorem H_alpha_ballOpen (α : ℝ) (x₀ : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 < r) :
    H_alpha α (TauCeti.PDE.ballOpen x₀ r) =
      (2 : ℝ) ^ ((4 * α - 9) / 2) * Real.pi ^ ((2 * α - 5) / 2) := by
  have h1 : TauCeti.PDE.ballOpen x₀ r =
      TorsionalRigidity.mapOpens (AffineIsometryEquiv.vaddConst ℝ x₀)
        (scaleOpens r (TauCeti.PDE.ballOpen 0 1)) := by
    ext y
    simp only [SetLike.mem_coe, TauCeti.PDE.mem_ballOpen, TorsionalRigidity.mem_mapOpens,
      mem_scaleOpens, mem_ball, dist_eq_norm, sub_zero]
    have hv : (AffineIsometryEquiv.vaddConst ℝ x₀).symm y = y - x₀ := by
      simp [sub_eq_add_neg]
    rw [hv, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le), inv_mul_lt_iff₀ hr, mul_one]
  have hcb0 : Convex ℝ (TauCeti.PDE.ballOpen (d := 2) 0 1 : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [TauCeti.PDE.coe_ballOpen]; exact convex_ball 0 1
  have hcb : Convex ℝ
      (scaleOpens r (TauCeti.PDE.ballOpen (d := 2) 0 1) : Set (EuclideanSpace ℝ (Fin 2))) :=
    convex_scaleOpens hr hcb0
  have htau2 : tau 2 = Real.pi / 8 := by rw [tau_def, omega_two]; norm_num
  have hvol1 : volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) = Real.pi := by
    rw [← omega_def, omega_two]
  have hbdd0 : Bornology.IsBounded
      (TauCeti.PDE.ballOpen (d := 2) 0 1 : Set (EuclideanSpace ℝ (Fin 2))) :=
    TauCeti.PDE.isBounded_ballOpen 0 1
  have hbdd1 : Bornology.IsBounded
      (scaleOpens r (TauCeti.PDE.ballOpen (d := 2) 0 1) : Set (EuclideanSpace ℝ (Fin 2))) :=
    isBounded_scaleOpens hr hbdd0
  rw [h1, H_alpha_convex_mapOpens α _ (Ω := scaleOpens r (TauCeti.PDE.ballOpen (d := 2) 0 1))
      hbdd1 hcb, H_alpha_scaleOpens α hr hbdd0,
    H_alpha_def, T_paper_ballOpen 0 zero_lt_one, htau2, TauCeti.PDE.coe_ballOpen,
    closure_ball 0 one_ne_zero, logCap_closedBall 0 zero_le_one, perim_ball 0 zero_lt_one,
    omega_two, hvol1]
  simp only [one_pow, one_mul, mul_one, Nat.cast_ofNat]
  rw [Real.sqrt_div Real.pi_pos.le, show (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) by norm_num,
    Real.mul_rpow (by norm_num) Real.pi_pos.le, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
    ← Real.rpow_mul (by norm_num)]
  have hnum : Real.pi ^ ((1 : ℝ) / 2) / (2 : ℝ) ^ ((3 : ℝ) / 2) /
      (Real.pi ^ α * ((2 : ℝ) ^ (3 - 2 * α) * Real.pi ^ (3 - 2 * α))) =
      (2 : ℝ) ^ ((4 * α - 9) / 2) * Real.pi ^ ((2 * α - 5) / 2) := by
    have h2 : (2 : ℝ) ^ ((4 * α - 9) / 2) =
        ((2 : ℝ) ^ ((3 : ℝ) / 2) * (2 : ℝ) ^ (3 - 2 * α))⁻¹ := by
      rw [← Real.rpow_add (by norm_num), ← Real.rpow_neg (by norm_num)]; congr 1; ring
    have hp : Real.pi ^ ((2 * α - 5) / 2) =
        Real.pi ^ ((1 : ℝ) / 2) * (Real.pi ^ α * Real.pi ^ (3 - 2 * α))⁻¹ := by
      rw [← Real.rpow_add Real.pi_pos, ← Real.rpow_neg Real.pi_pos.le,
        ← Real.rpow_add Real.pi_pos]; congr 1; ring
    rw [h2, hp]; ring
  convert hnum using 2; norm_num

theorem G_eq_of_isBall {d : ℕ} (hd : 3 ≤ d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBall Ω) : G Ω = G (TauCeti.PDE.ballOpen (d := d) 0 1) := by
  rw [isBall_iff] at hΩ; rcases hΩ with ⟨x₀, r, hr, rfl⟩
  rw [G_ballOpen hd x₀ hr, G_ballOpen hd 0 zero_lt_one]

theorem H_eq_of_isBall {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (hΩ : IsBall Ω) :
    H Ω = H (TauCeti.PDE.ballOpen 0 1) := by
  rw [isBall_iff] at hΩ; rcases hΩ with ⟨x₀, r, hr, rfl⟩
  rw [H_ballOpen x₀ hr, H_ballOpen 0 zero_lt_one]

theorem G_alpha_eq_of_isBall {d : ℕ} (hd : 3 ≤ d) (α : ℝ)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (hΩ : IsBall Ω) :
    G_alpha α Ω = G_alpha α (TauCeti.PDE.ballOpen (d := d) 0 1) := by
  rw [isBall_iff] at hΩ; rcases hΩ with ⟨x₀, r, hr, rfl⟩
  rw [G_alpha_ballOpen hd α x₀ hr, G_alpha_ballOpen hd α 0 zero_lt_one]

theorem H_alpha_eq_of_isBall (α : ℝ) {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (hΩ : IsBall Ω) :
    H_alpha α Ω = H_alpha α (TauCeti.PDE.ballOpen 0 1) := by
  rw [isBall_iff] at hΩ; rcases hΩ with ⟨x₀, r, hr, rfl⟩
  rw [H_alpha_ballOpen α x₀ hr, H_alpha_ballOpen α 0 zero_lt_one]

theorem ellipsoidEccentricity_ge_one {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {a : Fin d → ℝ} (ha : ∀ i, 0 < a i) :
    1 ≤ ellipsoidEccentricity a := by
  set M := Finset.univ.sup' Finset.univ_nonempty a
  have hsum : (d : ℝ) ≤ ∑ i : Fin d, (M / a i) ^ 2 := by
    calc (d : ℝ) = ∑ _i : Fin d, (1 : ℝ) := by simp
      _ ≤ ∑ i : Fin d, (M / a i) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          have h1 : 1 ≤ M / a i := (one_le_div (ha i)).2 (Finset.le_sup' a (Finset.mem_univ i))
          nlinarith
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  rw [ellipsoidEccentricity_def, le_inv_mul_iff₀ hd1, mul_one]
  change (d : ℝ) - 1 ≤ ∑ i : Fin d, (M / a i) ^ 2 - 1; linarith

theorem ellipsoidEccentricity_eq_one_iff {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {a : Fin d → ℝ} (ha : ∀ i, 0 < a i) :
    ellipsoidEccentricity a = 1 ↔ ∀ i j : Fin d, a i = a j := by
  set M := Finset.univ.sup' Finset.univ_nonempty a
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  constructor
  · intro heq
    rw [ellipsoidEccentricity_def, inv_mul_eq_iff_eq_mul₀ hd1.ne', mul_one] at heq
    have hsum : ∑ i : Fin d, ((M / a i) ^ 2 - 1) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]; linarith
    have hterm : ∀ i : Fin d, (M / a i) ^ 2 - 1 = 0 := fun i ↦ by
      have hnn : ∀ j ∈ Finset.univ, 0 ≤ (M / a j) ^ 2 - 1 := fun j _ ↦ by
        have h1 : 1 ≤ M / a j := (one_le_div (ha j)).2 (Finset.le_sup' a (Finset.mem_univ j))
        nlinarith
      exact (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hsum i (Finset.mem_univ i)
    have hall : ∀ i : Fin d, a i = M := fun i ↦ by
      have hsq := sub_eq_zero.1 (hterm i)
      have h1 : 1 ≤ M / a i := (one_le_div (ha i)).2 (Finset.le_sup' a (Finset.mem_univ i))
      have hpos : M / a i = 1 := by nlinarith
      exact ((div_eq_one_iff_eq (ha i).ne').1 hpos).symm
    intro i j; rw [hall i, hall j]
  · intro hconst
    let i₀ : Fin d := ⟨0, NeZero.pos d⟩
    have hM : M = a i₀ := le_antisymm (Finset.sup'_le _ _ fun j _ ↦ (hconst j i₀).le)
      (Finset.le_sup' a (Finset.mem_univ i₀))
    rw [ellipsoidEccentricity_def]
    simp_rw [show Finset.univ.sup' Finset.univ_nonempty a = M from rfl, hM, hconst _ i₀,
      div_self (ha i₀).ne', one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    exact inv_mul_cancel₀ hd1.ne'

end

end

end Papers.arxiv_2109_04915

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

public import Papers.arxiv_2101_03658.DaiSampling
public import Papers.arxiv_2101_03658.MZFamily
public import Papers.arxiv_2101_03658.SphereRotDeriv

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Subsection 2.2 Objects and Quantitative Unconditional Existence of MZ Families on $\mathbb{S}^d$

Formalizes Subsection 2.2 (`main.tex:587-623`) — Fekete points `IsFeketePoints`, mesh norm
`meshNorm`, and uniform separation `IsUniformlySeparated` — and proves unconditional existence
of Marcinkiewicz–Zygmund families on $\mathbb{S}^d$ for every $d \ge 2$ (`exists_mzFamily`,
`exists_mzFamily_card_asymptotic`), with constants $A = 9/16$, $B = 25/16$, uniform separation,
mesh norm $\le \eta/n$ with $\eta < \pi/2$, and layer cardinality $l_n \asymp n^d$ as used in
Remark 1.3 (`main.tex:430`).

## Main declarations

* `Papers.arxiv_2101_03658.IsFeketePoints`,
  `Papers.arxiv_2101_03658.isFeketePoints_iff_indep_of_basis`,
  `Papers.arxiv_2101_03658.exists_isFeketePoints`
* `Papers.arxiv_2101_03658.meshNorm`, `Papers.arxiv_2101_03658.meshNorm_le_iff`,
  `Papers.arxiv_2101_03658.meshNorm_antipodalPair`
* `Papers.arxiv_2101_03658.IsUniformlySeparated`
* `Papers.arxiv_2101_03658.exists_mzLayer_card_asymptotic`,
  `Papers.arxiv_2101_03658.exists_mzFamily`,
  `Papers.arxiv_2101_03658.exists_mzFamily_card_asymptotic`

## Source correspondence

* `main.tex:283-285, 430`: `exists_mzFamily`,
  `exists_mzFamily_card_asymptotic`.
* `main.tex:587-620`: `IsFeketePoints`,
  `isFeketePoints_iff_indep_of_basis`, `exists_isFeketePoints`, `meshNorm`,
  `IsUniformlySeparated`.
-/

public section

noncomputable section

namespace Papers.arxiv_2101_03658

open MeasureTheory Metric MvPolynomial Set
open scoped ENNReal RealInnerProductSpace Topology

private def baseSpherePt (d : ℕ) : Sphere d := ⟨EuclideanSpace.single 0 1, by simp⟩

/-! ### 1. Subsection 2.2: Fekete Points, Mesh Norm, and Uniform Separation -/

/-- Fekete points of degree `n` on `𝕊^d` (`main.tex:589-598`): maximizes `|det (b_j(ξ_i))|`. -/
def IsFeketePoints (d n : ℕ)
    (ξ : Fin (Module.finrank ℝ (spherePolySubmodule d n)) → Sphere d) : Prop :=
  ∀ η : Fin (Module.finrank ℝ (spherePolySubmodule d n)) → Sphere d,
    |(Matrix.of fun i j ↦
      (Module.finBasis ℝ (spherePolySubmodule d n) j : C(Sphere d, ℝ)) (η i)).det| ≤
    |(Matrix.of fun i j ↦
      (Module.finBasis ℝ (spherePolySubmodule d n) j : C(Sphere d, ℝ)) (ξ i)).det|

theorem isFeketePoints_def (d n : ℕ)
    (ξ : Fin (Module.finrank ℝ (spherePolySubmodule d n)) → Sphere d) :
    IsFeketePoints d n ξ = ∀ η : Fin (Module.finrank ℝ (spherePolySubmodule d n)) → Sphere d,
      |(Matrix.of fun i j ↦
        (Module.finBasis ℝ (spherePolySubmodule d n) j : C(Sphere d, ℝ)) (η i)).det| ≤
      |(Matrix.of fun i j ↦
        (Module.finBasis ℝ (spherePolySubmodule d n) j : C(Sphere d, ℝ)) (ξ i)).det| := (rfl)

/-- Basis-independence of Fekete points (`main.tex:597-598`). -/
theorem isFeketePoints_iff_indep_of_basis {d n : ℕ}
    (b : Module.Basis (Fin (Module.finrank ℝ (spherePolySubmodule d n))) ℝ
      (spherePolySubmodule d n))
    (ξ : Fin (Module.finrank ℝ (spherePolySubmodule d n)) → Sphere d) :
    IsFeketePoints d n ξ ↔ ∀ η : Fin (Module.finrank ℝ (spherePolySubmodule d n)) → Sphere d,
      |(Matrix.of fun i j ↦ (b j : C(Sphere d, ℝ)) (η i)).det| ≤
      |(Matrix.of fun i j ↦ (b j : C(Sphere d, ℝ)) (ξ i)).det| := by
  classical
  let b₀ := Module.finBasis ℝ (spherePolySubmodule d n)
  let P := b₀.toMatrix b
  have hP_pos : 0 < |P.det| := by
    have hdet : P.det * (b.toMatrix b₀).det = 1 := by
      rw [← Matrix.det_mul, Module.Basis.toMatrix_mul_toMatrix_flip, Matrix.det_one]
    exact abs_pos.mpr (isUnit_iff_exists_inv.mpr ⟨_, hdet⟩).ne_zero
  have hmat (η : Fin (Module.finrank ℝ (spherePolySubmodule d n)) → Sphere d) :
      (Matrix.of fun i j ↦ (b j : C(Sphere d, ℝ)) (η i)) =
        (Matrix.of fun i j ↦ (b₀ j : C(Sphere d, ℝ)) (η i)) * P := by
    ext i j; simp only [Matrix.of_apply, Matrix.mul_apply]
    have hrep := congrArg (fun p : spherePolySubmodule d n ↦ (p : C(Sphere d, ℝ)) (η i))
      (b₀.sum_toMatrix_smul_self b j)
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, ContinuousMap.coe_sum,
      ContinuousMap.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hrep
    rw [← hrep]; exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  have hdet_eq (η : Fin (Module.finrank ℝ (spherePolySubmodule d n)) → Sphere d) :
      |(Matrix.of fun i j ↦ (b j : C(Sphere d, ℝ)) (η i)).det| =
        |(Matrix.of fun i j ↦ (b₀ j : C(Sphere d, ℝ)) (η i)).det| * |P.det| := by
    rw [hmat η, Matrix.det_mul, abs_mul]
  simp only [isFeketePoints_def]
  exact ⟨fun h η ↦ by rw [hdet_eq η, hdet_eq ξ]; exact mul_le_mul_of_nonneg_right (h η) hP_pos.le,
    fun h η ↦ le_of_mul_le_mul_right (by rw [← hdet_eq η, ← hdet_eq ξ]; exact h η) hP_pos⟩

theorem exists_isFeketePoints (d n : ℕ) :
    ∃ ξ : Fin (Module.finrank ℝ (spherePolySubmodule d n)) → Sphere d, IsFeketePoints d n ξ := by
  let b₀ := Module.finBasis ℝ (spherePolySubmodule d n)
  have hcont : Continuous (fun η : Fin (Module.finrank ℝ (spherePolySubmodule d n)) → Sphere d ↦
      |(Matrix.of fun i j ↦ (b₀ j : C(Sphere d, ℝ)) (η i)).det|) :=
    Continuous.abs (Continuous.matrix_det (continuous_matrix fun i j ↦
      (b₀ j : C(Sphere d, ℝ)).continuous.comp (continuous_apply i)))
  obtain ⟨ξ, -, hmax⟩ := isCompact_univ.exists_isMaxOn
    ⟨fun _ ↦ baseSpherePt d, Set.mem_univ _⟩ hcont.continuousOn
  exact ⟨ξ, fun η ↦ hmax (Set.mem_univ η)⟩

/-- Mesh norm `ρ(X) = sup_{u ∈ 𝕊^d} inf_{z ∈ X} d(u, z)` (`main.tex:607-609`). -/
def meshNorm {d : ℕ} (X : Finset (Sphere d)) : ℝ := ⨆ u : Sphere d, Metric.sphereSetDist X u

theorem meshNorm_def {d : ℕ} (X : Finset (Sphere d)) :
    meshNorm X = ⨆ u : Sphere d, Metric.sphereSetDist X u := (rfl)

theorem sphereSetDist_le_meshNorm {d : ℕ} (X : Finset (Sphere d)) (u : Sphere d) :
    Metric.sphereSetDist X u ≤ meshNorm X := by
  rw [meshNorm_def]
  exact le_ciSup ⟨Real.pi, by rintro _ ⟨v, rfl⟩; exact Metric.sphereSetDist_le_pi X v⟩ u

theorem meshNorm_nonneg {d : ℕ} (X : Finset (Sphere d)) : 0 ≤ meshNorm X :=
  (Metric.sphereSetDist_nonneg X (baseSpherePt d)).trans
    (sphereSetDist_le_meshNorm X (baseSpherePt d))

theorem meshNorm_le_pi {d : ℕ} (X : Finset (Sphere d)) : meshNorm X ≤ Real.pi := by
  have : Nonempty (Sphere d) := ⟨baseSpherePt d⟩
  rw [meshNorm_def]; exact ciSup_le fun u ↦ Metric.sphereSetDist_le_pi X u

theorem exists_eq_meshNorm {d : ℕ} (X : Finset (Sphere d)) :
    ∃ u₀ : Sphere d, meshNorm X = Metric.sphereSetDist X u₀ := by
  have : Nonempty (Sphere d) := ⟨baseSpherePt d⟩
  obtain ⟨u₀, -, hu₀⟩ := isCompact_univ.exists_isMaxOn ⟨baseSpherePt d, Set.mem_univ _⟩
    (Metric.continuous_sphereSetDist X).continuousOn
  exact ⟨u₀, le_antisymm (by rw [meshNorm_def]; exact ciSup_le fun u ↦ hu₀ (Set.mem_univ u))
    (sphereSetDist_le_meshNorm X u₀)⟩

theorem meshNorm_le_iff {d : ℕ} {X : Finset (Sphere d)} (hX : X.Nonempty) {r : ℝ} :
    meshNorm X ≤ r ↔ ∀ u : Sphere d, ∃ z ∈ X, Metric.sphericalDist u z ≤ r := by
  refine ⟨fun hr u ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨z, hzX, hz_eq⟩ := Metric.exists_mem_sphereSetDist_eq hX u
    exact ⟨z, hzX, hz_eq.symm ▸ (sphereSetDist_le_meshNorm X u).trans hr⟩
  · have : Nonempty (Sphere d) := ⟨baseSpherePt d⟩; rw [meshNorm_def]
    exact ciSup_le fun u ↦ let ⟨_, hzX, hz_le⟩ := h u; (Metric.sphereSetDist_le hzX u).trans hz_le

theorem meshNorm_antipodalPair {d : ℕ} (hd : 1 ≤ d) (e : Sphere d) :
    meshNorm (Metric.antipodalPair e) = Real.pi / 2 := by
  refine le_antisymm ?_ ?_
  · have : Nonempty (Sphere d) := ⟨e⟩; rw [meshNorm_def]
    exact ciSup_le fun u ↦ by
      rw [← Metric.antipodalDist_def]; exact Metric.antipodalDist_le_pi_div_two e u
  · have horth_dim : 1 ≤ Module.finrank ℝ (ℝ ∙ (e : EuclideanSpace ℝ (Fin (d + 1))))ᗮ := by
      have he0 : (e : EuclideanSpace ℝ (Fin (d + 1))) ≠ 0 := fun h ↦ by
        have hn := norm_eq_of_mem_sphere e; rw [h, norm_zero] at hn; exact zero_ne_one hn
      have h := (ℝ ∙ (e : EuclideanSpace ℝ (Fin (d + 1)))).finrank_add_finrank_orthogonal
      rw [finrank_span_singleton he0, finrank_euclideanSpace_fin] at h; omega
    have hnt := Module.nontrivial_of_finrank_pos horth_dim
    obtain ⟨w, hw0⟩ := exists_ne (0 : (ℝ ∙ (e : EuclideanSpace ℝ (Fin (d + 1))))ᗮ)
    let uVec : EuclideanSpace ℝ (Fin (d + 1)) := ‖(w : EuclideanSpace ℝ (Fin (d + 1)))‖⁻¹ • w
    have hu_norm : ‖uVec‖ = 1 := by
      have hw0' : (w : EuclideanSpace ℝ (Fin (d + 1))) ≠ 0 := fun h ↦ hw0 (Subtype.ext h)
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw0')]
    let u : Sphere d := ⟨uVec, mem_sphere_zero_iff_norm.mpr hu_norm⟩
    have hu_orth : ⟪(u : EuclideanSpace ℝ (Fin (d + 1))),
        (e : EuclideanSpace ℝ (Fin (d + 1)))⟫ = 0 := by
      change ⟪uVec, (e : EuclideanSpace ℝ (Fin (d + 1)))⟫ = 0; dsimp only [uVec]
      rw [real_inner_smul_left, Submodule.mem_orthogonal_singleton_iff_inner_left.mp w.2, mul_zero]
    have hdist : Metric.sphereSetDist (Metric.antipodalPair e) u = Real.pi / 2 := by
      rw [← Metric.antipodalDist_def, Metric.antipodalDist_eq_arccos_abs_inner, hu_orth, abs_zero,
        Real.arccos_zero]
    exact hdist ▸ sphereSetDist_le_meshNorm (Metric.antipodalPair e) u

/-- Uniform separation of a triangular array `X` on `𝕊^d` (`main.tex:612-615`). -/
def IsUniformlySeparated {d : ℕ} {l : ℕ → ℕ} (x : (n : ℕ) → Fin (l n) → Sphere d) : Prop :=
  ∃ ε > 0, ∀ {n : ℕ}, 1 ≤ n → ∀ k j : Fin (l n), k ≠ j →
    ε / ((n : ℝ) + 1) ≤ Metric.sphericalDist (x n k) (x n j)

theorem isUniformlySeparated_def {d : ℕ} {l : ℕ → ℕ} (x : (n : ℕ) → Fin (l n) → Sphere d) :
    IsUniformlySeparated x = (∃ ε > 0, ∀ {n : ℕ}, 1 ≤ n → ∀ k j : Fin (l n), k ≠ j →
      ε / ((n : ℝ) + 1) ≤ Metric.sphericalDist (x n k) (x n j)) := (rfl)

@[simp]
theorem isUniformlySeparated_iff {d : ℕ} {l : ℕ → ℕ} (x : (n : ℕ) → Fin (l n) → Sphere d) :
    IsUniformlySeparated x ↔ ∃ ε > 0, ∀ {n : ℕ}, 1 ≤ n → ∀ k j : Fin (l n), k ≠ j →
      ε / ((n : ℝ) + 1) ≤ Metric.sphericalDist (x n k) (x n j) := Iff.rfl

/-! ### 2. Quantitative Voronoi MZ Partition and Unconditional Existence -/

private lemma exists_voronoi_asymptotic_partition {d : ℕ} (hd : 2 ≤ d) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ {r : ℝ}, 0 < r → r ≤ 1 →
      ∃ l : ℕ, 1 ≤ l ∧ ∃ x : Fin l → Sphere d, ∃ τ : Fin l → ℝ, ∃ W : Fin l → Set (Sphere d),
        (∀ k, 0 < τ k) ∧ (∀ k, MeasurableSet (W k)) ∧
        (∀ k, ∀ y ∈ W k, Metric.sphericalDist y (x k) ≤ r / 2) ∧
        (∀ k, τ k = (sphereMeasure d).real (W k)) ∧
        (∀ i j, i ≠ j → r / (2 * Real.pi) ≤ Metric.sphericalDist (x i) (x j)) ∧
        Pairwise (fun i j ↦ Disjoint (W i) (W j)) ∧ (∀ y : Sphere d, ∃ k, y ∈ W k) ∧
        c₁ * r ^ (-((d : ℝ))) ≤ (l : ℝ) ∧ (l : ℝ) ≤ c₂ * r ^ (-((d : ℝ))) := by
  classical
  obtain ⟨c₁, hc₁, c₂, hc₂, hcap⟩ :=
    MeasureTheory.uniformSphereMeasure_real_closedSphericalCap_bounds (d := d + 1) (by omega)
  refine ⟨c₂⁻¹ * 2 ^ d, by positivity, c₁⁻¹ * (6 * Real.pi) ^ d, by positivity,
    fun {r} hr_pos hr_le ↦ ?_⟩
  let E := EuclideanSpace ℝ (Fin (d + 1))
  let ρ₁ : ℝ := r / (2 * Real.pi)
  have hρ₁_pos : 0 < ρ₁ := div_pos hr_pos (by positivity)
  have hρ₁_le : ρ₁ / 3 ≤ Real.pi := by
    have h6 : (1 : ℝ) ≤ 6 * Real.pi := by nlinarith [Real.two_le_pi]
    calc r / (2 * Real.pi) / 3 = r / (6 * Real.pi) := by ring
      _ ≤ 1 / 1 := div_le_div₀ zero_le_one hr_le zero_lt_one h6
      _ ≤ Real.pi := by linarith [Real.two_le_pi]
  obtain ⟨Z, _, hZ_sep, hZ_cov⟩ := maximal_separated_cover (Set.univ : Set (Sphere d)) hρ₁_pos
  have hZ_ne : Z.Nonempty :=
    let ⟨z, hz, _⟩ := hZ_cov (baseSpherePt d) (Set.mem_univ _); ⟨z, hz⟩
  have hl_pos : 1 ≤ Z.card := Finset.card_pos.mpr hZ_ne
  let e : Fin Z.card ≃ Z := Z.equivFin.symm
  let x : Fin Z.card → Sphere d := fun i ↦ (e i).1
  have hx_inj : Function.Injective x := fun i j h ↦ e.injective (Subtype.ext h)
  let W : Fin Z.card → Set (Sphere d) := fun i ↦
    {y : Sphere d | (∀ j : Fin Z.card, dist y (x i) ≤ dist y (x j)) ∧
      ∀ j : Fin Z.card, j < i → dist y (x i) < dist y (x j)}
  have hW_meas (i : Fin Z.card) : MeasurableSet (W i) := by
    have hW_eq : W i = (⋂ j : Fin Z.card, {y : Sphere d | dist y (x i) ≤ dist y (x j)}) ∩
        ⋂ j : Fin Z.card, ⋂ (_ : j < i), {y : Sphere d | dist y (x i) < dist y (x j)} := by
      ext y; simp [W]
    rw [hW_eq]
    exact (MeasurableSet.iInter fun j ↦ (isClosed_le (continuous_id.dist continuous_const)
      (continuous_id.dist continuous_const)).measurableSet).inter
      (MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
        (isOpen_lt (continuous_id.dist continuous_const)
          (continuous_id.dist continuous_const)).measurableSet)
  have hW_disj : Pairwise (fun i j ↦ Disjoint (W i) (W j)) := fun i j hij ↦
    Set.disjoint_left.mpr fun y hyi hyj ↦ by
      rcases hij.lt_or_gt with hlt | hgt
      · exact absurd (hyj.2 i hlt) (not_lt_of_ge (hyi.1 j))
      · exact absurd (hyi.2 j hgt) (not_lt_of_ge (hyj.1 i))
  have hW_univ : (⋃ i : Fin Z.card, W i) = Set.univ := by
    ext y; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    let S : Finset (Fin Z.card) :=
      Finset.univ.filter fun i ↦ ∀ j : Fin Z.card, dist y (x i) ≤ dist y (x j)
    obtain ⟨i₀, _, hi₀⟩ := Finset.univ.exists_min_image (fun i ↦ dist y (x i))
      ⟨⟨0, hl_pos⟩, Finset.mem_univ _⟩
    have hS : S.Nonempty :=
      ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, fun j ↦ hi₀ j (Finset.mem_univ j)⟩⟩
    let i := S.min' hS
    refine ⟨i, (Finset.mem_filter.mp (S.min'_mem hS)).2, fun j hji ↦ ?_⟩
    by_contra hle; push Not at hle
    have hj_mem : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, fun k ↦
      hle.trans ((Finset.mem_filter.mp (S.min'_mem hS)).2 k)⟩
    exact absurd hji (not_lt_of_ge (S.min'_le j hj_mem))
  have hW_sub (i : Fin Z.card) (y : Sphere d) (hy : y ∈ W i) :
      Metric.sphericalDist y (x i) ≤ r / 2 := by
    obtain ⟨z₀, hz₀, hyz₀⟩ := hZ_cov y (Set.mem_univ y)
    let j := e.symm ⟨z₀, hz₀⟩
    have hxz : x j = z₀ := by simp [x, j]
    have hdist : dist y (x i) ≤ 2 * ρ₁ := (hy.1 j).trans (hxz ▸ hyz₀)
    have hgeo : Metric.sphericalDist y (x i) ≤ (Real.pi / 2) * dist y (x i) := by
      simpa [Subtype.dist_eq, dist_eq_norm] using
        Metric.sphericalDist_le_pi_div_two_mul_norm_sub y (x i)
    exact (hgeo.trans (mul_le_mul_of_nonneg_left hdist (by positivity))).trans_eq
      (by dsimp only [ρ₁]; field_simp [Real.pi_pos.ne'])
  have hball_sub (i : Fin Z.card) : Metric.closedBall (x i) (ρ₁ / 3) ⊆ W i := fun y hy ↦ by
    have hyi : dist y (x i) ≤ ρ₁ / 3 := mem_closedBall.mp hy
    refine ⟨fun j ↦ ?_, fun j hji ↦ ?_⟩
    · by_cases hij : i = j
      · subst hij; rfl
      · have hxne : x i ≠ x j := fun h ↦ hij (hx_inj h)
        have hsep := hZ_sep (x i) (e i).2 (x j) (e j).2 hxne
        have htri := dist_triangle (x i) y (x j); rw [dist_comm (x i) y] at htri
        linarith
    · have hxne : x i ≠ x j := fun h ↦ hji.ne' (hx_inj h)
      have hsep := hZ_sep (x i) (e i).2 (x j) (e j).2 hxne
      have htri := dist_triangle (x i) y (x j); rw [dist_comm (x i) y] at htri
      linarith
  have hτ_lo (i : Fin Z.card) :
      c₁ * (ρ₁ / 3) ^ d ≤ (sphereMeasure d).real (W i) := by
    have hcap_sub : Metric.closedSphericalCap ((x i : E)) (Real.cos (ρ₁ / 3)) ⊆
        Metric.closedBall (x i) (ρ₁ / 3) := fun w hw ↦ by
      rw [Metric.mem_closedSphericalCap, ← Metric.cos_sphericalDist w (x i)] at hw
      have hdist : Metric.sphericalDist w (x i) ≤ ρ₁ / 3 :=
        (Real.strictAntiOn_cos.le_iff_ge ⟨by positivity, hρ₁_le⟩
          ⟨Metric.sphericalDist_nonneg _ _, Metric.sphericalDist_le_pi _ _⟩).mp hw
      rw [mem_closedBall, Subtype.dist_eq, dist_eq_norm]
      exact (Metric.norm_sub_le_sphericalDist w (x i)).trans hdist
    have hb := (hcap (x i) ⟨by positivity, hρ₁_le⟩).1
    rw [show (d + 1) - 1 = d by omega] at hb
    exact hb.trans (measureReal_mono (hcap_sub.trans (hball_sub i)))
  have hτ_hi (i : Fin Z.card) :
      (sphereMeasure d).real (W i) ≤ c₂ * (r / 2) ^ d := by
    have hr2_le : r / 2 ≤ Real.pi := by linarith [Real.two_le_pi]
    have hsub : W i ⊆ Metric.closedSphericalCap ((x i : E)) (Real.cos (r / 2)) := fun w hw ↦ by
      rw [Metric.mem_closedSphericalCap, ← Metric.cos_sphericalDist w (x i)]
      exact (Real.strictAntiOn_cos.le_iff_ge ⟨by positivity, hr2_le⟩
        ⟨Metric.sphericalDist_nonneg _ _, Metric.sphericalDist_le_pi _ _⟩).mpr (hW_sub i w hw)
    have hb := (hcap (x i) ⟨by positivity, hr2_le⟩).2
    rw [show (d + 1) - 1 = d by omega] at hb
    exact (measureReal_mono hsub).trans hb
  have hsum_τ : ∑ i : Fin Z.card, (sphereMeasure d).real (W i) = 1 := by
    rw [← measureReal_biUnion_finset (s := (Finset.univ : Finset (Fin Z.card)))
      (fun i _ j _ hij ↦ hW_disj hij) fun i _ ↦ hW_meas i]
    have huniv' : (⋃ i ∈ (Finset.univ : Finset (Fin Z.card)), W i) = Set.univ := by
      simpa using hW_univ
    rw [huniv', probReal_univ]
  refine ⟨Z.card, hl_pos, x, fun i ↦ (sphereMeasure d).real (W i), W,
    fun i ↦ lt_of_lt_of_le (by positivity) (hτ_lo i), hW_meas, hW_sub, fun _ ↦ rfl,
    fun i j hij ↦ ?_, hW_disj, fun y ↦ Set.mem_iUnion.mp (hW_univ ▸ Set.mem_univ y), ?_, ?_⟩
  · have hsep := hZ_sep (x i) (e i).2 (x j) (e j).2 (fun h ↦ hij (hx_inj h))
    exact hsep.trans (by simpa [Subtype.dist_eq, dist_eq_norm] using
      Metric.norm_sub_le_sphericalDist (x i) (x j))
  · have hup : 1 ≤ (Z.card : ℝ) * (c₂ * (r / 2) ^ d) := by
      calc (1 : ℝ) = ∑ i : Fin Z.card, (sphereMeasure d).real (W i) := hsum_τ.symm
        _ ≤ ∑ _i : Fin Z.card, c₂ * (r / 2) ^ d := Finset.sum_le_sum fun i _ ↦ hτ_hi i
        _ = (Z.card : ℝ) * (c₂ * (r / 2) ^ d) := by simp
    rw [Real.rpow_neg hr_pos.le, Real.rpow_natCast]
    have hden : 0 < c₂ * (r / 2) ^ d := by positivity
    calc c₂⁻¹ * 2 ^ d * (r ^ d)⁻¹ = (c₂ * (r / 2) ^ d)⁻¹ := by rw [div_pow]; field_simp
      _ ≤ (Z.card : ℝ) := by rw [← one_div, div_le_iff₀ hden]; exact hup
  · have hlo : (Z.card : ℝ) * (c₁ * (ρ₁ / 3) ^ d) ≤ 1 := by
      calc (Z.card : ℝ) * (c₁ * (ρ₁ / 3) ^ d)
          = ∑ _i : Fin Z.card, c₁ * (ρ₁ / 3) ^ d := by simp
        _ ≤ ∑ i : Fin Z.card, (sphereMeasure d).real (W i) := Finset.sum_le_sum fun i _ ↦ hτ_lo i
        _ = 1 := hsum_τ
    rw [Real.rpow_neg hr_pos.le, Real.rpow_natCast]
    have hden : 0 < c₁ * (ρ₁ / 3) ^ d := by positivity
    calc (Z.card : ℝ) ≤ (c₁ * (ρ₁ / 3) ^ d)⁻¹ := by rw [← one_div, le_div_iff₀ hden]; exact hlo
      _ = c₁⁻¹ * (6 * Real.pi) ^ d * (r ^ d)⁻¹ := by
          dsimp only [ρ₁]; rw [div_div, div_pow]; field_simp; ring

private lemma lp_coeFn_sum {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {ι : Type*} (s : Finset ι) (f : ι → Lp ℝ 2 μ) :
    ((∑ i ∈ s, f i : Lp ℝ 2 μ) : α → ℝ) =ᵐ[μ] fun y ↦ ∑ i ∈ s, (f i : α → ℝ) y := by
  classical
  induction s using Finset.induction_on with
  | empty => filter_upwards [Lp.coeFn_zero ℝ 2 μ] with y hy; simpa using hy
  | @insert i s hi ih =>
    filter_upwards [Lp.coeFn_add (f i) (∑ j ∈ s, f j), ih] with y hy_add hy_ih
    simp only [Finset.sum_insert hi, Pi.add_apply] at hy_add ⊢; rw [hy_add, hy_ih]

private lemma sq_integral_abs_mul_nonneg_le {d : ℕ} {u v : Sphere d → ℝ}
    (hv : ∀ w, 0 ≤ v w) (hv_int : Integrable v (sphereMeasure d))
    (huv_int : Integrable (fun w ↦ |u w| * v w) (sphereMeasure d))
    (hu2v_int : Integrable (fun w ↦ (u w) ^ 2 * v w) (sphereMeasure d)) :
    (∫ w, |u w| * v w ∂sphereMeasure d) ^ 2 ≤
      (∫ w, v w ∂sphereMeasure d) * ∫ w, (u w) ^ 2 * v w ∂sphereMeasure d := by
  set a : ℝ := ∫ w, v w ∂sphereMeasure d
  set b : ℝ := ∫ w, |u w| * v w ∂sphereMeasure d
  set c : ℝ := ∫ w, (u w) ^ 2 * v w ∂sphereMeasure d
  have ha0 : 0 ≤ a := integral_nonneg hv
  have hc0 : 0 ≤ c := integral_nonneg fun w ↦ mul_nonneg (sq_nonneg _) (hv w)
  have hq (t : ℝ) : 0 ≤ t ^ 2 * a - 2 * t * b + c := by
    have hnn : 0 ≤ ∫ w, (t - |u w|) ^ 2 * v w ∂sphereMeasure d :=
      integral_nonneg fun w ↦ mul_nonneg (sq_nonneg _) (hv w)
    have hid : (fun w ↦ (t - |u w|) ^ 2 * v w) = fun w ↦
        t ^ 2 * v w - 2 * t * (|u w| * v w) + (u w) ^ 2 * v w := funext fun w ↦ by
      rw [sub_sq, sq_abs]; ring
    have hint1 : Integrable (fun w ↦ t ^ 2 * v w - 2 * t * (|u w| * v w)) (sphereMeasure d) :=
      (hv_int.const_mul (t ^ 2)).sub (huv_int.const_mul (2 * t))
    rw [hid, integral_add hint1 hu2v_int,
      integral_sub (hv_int.const_mul (t ^ 2)) (huv_int.const_mul (2 * t)),
      integral_const_mul, integral_const_mul] at hnn
    exact hnn
  rcases eq_or_lt_of_le ha0 with ha_eq | ha_pos
  · by_contra hlt; push Not at hlt
    have hb_ne : b ≠ 0 := fun h0 ↦ by
      rw [h0, zero_pow two_ne_zero, ← ha_eq, zero_mul] at hlt
      exact lt_irrefl 0 hlt
    have ht := hq ((c + 1) / (2 * b))
    rw [← ha_eq, mul_zero, zero_sub] at ht
    have h2 : 2 * ((c + 1) / (2 * b)) * b = c + 1 := by field_simp [hb_ne]
    linarith
  · have ht := hq (b / a)
    have hmul := mul_le_mul_of_nonneg_left ht ha_pos.le
    have hid : a * ((b / a) ^ 2 * a - 2 * (b / a) * b + c) = a * c - b ^ 2 := by
      field_simp [ha_pos.ne']; ring
    linarith

private lemma exists_mzLayer_card_asymptotic_core {d : ℕ} (hd : 2 ≤ d) :
    ∃ δ > 0, δ ≤ 1 ∧ ∃ c₁ > 0, ∃ c₂ > 0, ∀ {n : ℕ}, 1 ≤ n →
      ∃ l : ℕ, 1 ≤ l ∧ ∃ x : Fin l → Sphere d, ∃ τ : Fin l → ℝ,
        IsMZLayer d n l x τ (9 / 16) (25 / 16) ∧
        (∀ i j, i ≠ j → δ / (2 * Real.pi * ((n : ℝ) + 1)) ≤ Metric.sphericalDist (x i) (x j)) ∧
        meshNorm (Finset.univ.image x) ≤ (δ / 2) / (n : ℝ) ∧
        c₁ * ((n : ℝ) / δ) ^ d ≤ (l : ℝ) ∧ (l : ℝ) ≤ c₂ * ((n : ℝ) / δ) ^ d := by
  obtain ⟨C_L1, hCL1_pos, hL1⟩ := integral_abs_localKernel_le hd
  obtain ⟨C_dec, hCdec_pos, hdec⟩ := abs_localKernel_le hd (d + 1)
  obtain ⟨C_rad, hCrad_pos, hrad⟩ := integral_div_one_add_mul_sphericalDist_le hd
    (by linarith : (d : ℝ) < (d : ℝ) + 1)
  obtain ⟨c₁, hc₁, c₂, hc₂, hpart⟩ := exists_voronoi_asymptotic_partition hd
  let K : ℝ := C_L1 * C_dec * 2 ^ (d + 1) * C_rad * ((d : ℝ) + 1) ^ 2
  have hK_pos : 0 < K := by positivity
  let δ : ℝ := min (1 / 2) (1 / (4 * Real.sqrt K))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_half : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_le : δ ≤ 1 := hδ_half.trans (by norm_num)
  have hδ_sq : δ ^ 2 * K ≤ 1 / 16 := by
    have h1 : δ ≤ 1 / (4 * Real.sqrt K) := min_le_right _ _
    have h2 := pow_le_pow_left₀ hδ_pos.le h1 2
    rw [div_pow, one_pow, mul_pow, Real.sq_sqrt hK_pos.le] at h2
    calc δ ^ 2 * K ≤ 1 / (4 ^ 2 * K) * K := mul_le_mul_of_nonneg_right h2 hK_pos.le
      _ = 1 / 16 := by field_simp [hK_pos.ne']; norm_num
  refine ⟨δ, hδ_pos, hδ_le, c₁, hc₁, c₂, hc₂, fun {n} hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let r : ℝ := δ / (n : ℝ)
  have hr_pos : 0 < r := div_pos hδ_pos hn_pos
  have hr_le : r ≤ 1 := div_le_one_of_le₀ (hδ_le.trans (by exact_mod_cast hn)) hn_pos.le
  obtain ⟨l, hl_pos, x, τ, W, hτ_pos, hW_meas, hW_sub, hτ_eq, hsep, hW_disj, hW_cov, hl_lo,
    hl_hi⟩ := hpart hr_pos hr_le
  have hW_ae : ∀ᵐ y ∂sphereMeasure d, ∃ k, y ∈ W k := Filter.Eventually.of_forall hW_cov
  refine ⟨l, hl_pos, x, τ, ?_, fun i j hij ↦ ?_, ?_, ?_, ?_⟩
  · refine isMZLayer_iff.mpr ⟨by norm_num, hτ_pos, fun p hp ↦ ?_⟩
    rcases mem_spherePolySubmodule_iff.mp hp with ⟨P, hP, rfl⟩
    have hind_memLp (k : Fin l) :
        MemLp ((W k).indicator (fun _ ↦ (1 : ℝ))) 2 (sphereMeasure d) :=
      MeasureTheory.memLp_indicator_const 2 (hW_meas k).nullMeasurableSet (1 : ℝ)
        (Or.inr (measure_ne_top (sphereMeasure d) _))
    let indLp : Fin l → Lp ℝ 2 (sphereMeasure d) := fun k ↦ (hind_memLp k).toLp _
    have hind_inner (i j) : ⟪indLp i, indLp j⟫ = if i = j then τ i else 0 := by
      rw [L2.inner_def]
      have hAE : (fun a ↦ inner ℝ (indLp i a) (indLp j a)) =ᵐ[sphereMeasure d]
          fun a ↦ (W i).indicator (fun _ ↦ (1 : ℝ)) a *
            (W j).indicator (fun _ ↦ (1 : ℝ)) a := by
        filter_upwards [(hind_memLp i).coeFn_toLp, (hind_memLp j).coeFn_toLp] with a hai haj
        dsimp only [indLp]; simp [hai, haj, RCLike.inner_apply, conj_trivial, mul_comm]
      rw [integral_congr_ae hAE]
      split_ifs with hij
      · subst hij
        rw [show (fun a ↦ (W i).indicator (fun _ ↦ (1 : ℝ)) a *
            (W i).indicator (fun _ ↦ (1 : ℝ)) a) = (W i).indicator 1 from by
          ext a; by_cases ha : a ∈ W i <;> simp [ha],
          integral_indicator_one (hW_meas i), hτ_eq i]
      · have h0 : (fun a ↦ (W i).indicator (fun _ ↦ (1 : ℝ)) a *
            (W j).indicator (fun _ ↦ (1 : ℝ)) a) = 0 := by
          ext a; by_cases hai : a ∈ W i
          · simp [hai, fun h' ↦ Set.disjoint_left.mp (hW_disj hij) hai h']
          · simp [hai]
        rw [h0]; simp
    let p₀Lp : Lp ℝ 2 (sphereMeasure d) := ∑ k, MvPolynomial.sphereEval P (x k) • indLp k
    have hp₀_norm : ‖p₀Lp‖ ^ 2 = discreteNormSq x τ (MvPolynomial.sphereEval P) := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [p₀Lp, sum_inner, inner_sum, inner_smul_left, inner_smul_right, hind_inner]
      rw [discreteNormSq_eq_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by simp [mul_comm, mul_left_comm]
    let pLp := ContinuousMap.toLp 2 (sphereMeasure d) ℝ (MvPolynomial.sphereEval P)
    have hp₀_coe : (p₀Lp : Sphere d → ℝ) =ᵐ[sphereMeasure d]
        fun y ↦ ∑ k, MvPolynomial.sphereEval P (x k) *
          (W k).indicator (fun _ ↦ (1 : ℝ)) y := by
      have hterm_ae : ∀ᵐ y ∂sphereMeasure d, ∀ k,
          ((MvPolynomial.sphereEval P (x k) • indLp k : Lp ℝ 2 (sphereMeasure d)) :
            Sphere d → ℝ) y =
            MvPolynomial.sphereEval P (x k) * (W k).indicator (fun _ ↦ (1 : ℝ)) y := by
        rw [ae_all_iff]; intro k
        filter_upwards [Lp.coeFn_smul (MvPolynomial.sphereEval P (x k)) (indLp k),
          (hind_memLp k).coeFn_toLp] with y hy1 hy2
        rw [hy1, Pi.smul_apply, hy2, smul_eq_mul]
      filter_upwards [lp_coeFn_sum (sphereMeasure d) Finset.univ
        (fun k ↦ MvPolynomial.sphereEval P (x k) • indLp k), hterm_ae] with y hy_sum hy_k
      rw [hy_sum]; exact Finset.sum_congr rfl fun k _ ↦ hy_k k
    let D : Fin (d + 1) → Fin (d + 1) → C(Sphere d, ℝ) :=
      fun i j ↦ MvPolynomial.sphereEval (rotDerivPoly d i j P)
    have hD_mem (i j : Fin (d + 1)) : D i j ∈ spherePolySubmodule d n :=
      mem_spherePolySubmodule_iff.mpr ⟨rotDerivPoly d i j P,
        (totalDegree_rotDerivPoly_le d i j P).trans hP, rfl⟩
    let G : Sphere d → ℝ := fun y ↦ ∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
      ∫ w : Sphere d, (D i j w) ^ 2 / (1 + (n : ℝ) * Metric.sphericalDist y w) ^ (d + 1)
        ∂sphereMeasure d
    have hD_pt (i j : Fin (d + 1)) (z y : Sphere d) (hzy : Metric.sphericalDist z y ≤ 2 * r) :
        (D i j z) ^ 2 ≤ C_L1 * C_dec * 2 ^ (d + 1) * (n : ℝ) ^ d *
          ∫ w : Sphere d, (D i j w) ^ 2 / (1 + (n : ℝ) * Metric.sphericalDist y w) ^ (d + 1)
            ∂sphereMeasure d := by
      have hrep : D i j z = ∫ w : Sphere d, D i j w * localKernel d n z w ∂sphereMeasure d :=
        (localKernel_reproducing hn (hD_mem i j) z).symm
      have hsq : (D i j z) ^ 2 ≤
          (∫ w : Sphere d, |D i j w| * |localKernel d n z w| ∂sphereMeasure d) ^ 2 := by
        rw [← sq_abs (D i j z), hrep, ← Real.norm_eq_abs]
        refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
        refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae ?_)
        filter_upwards with w; rw [Real.norm_eq_abs, abs_mul]
      have hint_w : Integrable (fun w : Sphere d ↦ |localKernel d n z w|) (sphereMeasure d) :=
        (continuous_localKernel d n z).abs.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hint_D2w : Integrable (fun w : Sphere d ↦ (D i j w) ^ 2 * |localKernel d n z w|)
          (sphereMeasure d) :=
        (((D i j).continuous.pow 2).mul (continuous_localKernel d n z).abs
          ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hcs : (∫ w : Sphere d, |D i j w| * |localKernel d n z w| ∂sphereMeasure d) ^ 2 ≤
          (∫ w : Sphere d, |localKernel d n z w| ∂sphereMeasure d) *
            ∫ w : Sphere d, (D i j w) ^ 2 * |localKernel d n z w| ∂sphereMeasure d :=
        sq_integral_abs_mul_nonneg_le (fun _ ↦ abs_nonneg _) hint_w
          (((D i j).continuous.abs.mul (continuous_localKernel d n z).abs
            ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) hint_D2w
      have htri (w : Sphere d) : 1 + (n : ℝ) * Metric.sphericalDist y w ≤
          2 * (1 + (n : ℝ) * Metric.sphericalDist z w) := by
        have h1 := Metric.sphericalDist_triangle y z w
        rw [Metric.sphericalDist_comm z y] at hzy
        have hnr : (n : ℝ) * r = δ := by dsimp only [r]; field_simp [hn_pos.ne']
        have h2 : (n : ℝ) * Metric.sphericalDist y w ≤
            2 * δ + (n : ℝ) * Metric.sphericalDist z w := by
          calc (n : ℝ) * Metric.sphericalDist y w
              ≤ (n : ℝ) * (Metric.sphericalDist y z + Metric.sphericalDist z w) :=
                mul_le_mul_of_nonneg_left h1 hn_pos.le
            _ ≤ (n : ℝ) * (2 * r + Metric.sphericalDist z w) := by gcongr
            _ = 2 * δ + (n : ℝ) * Metric.sphericalDist z w := by
              rw [mul_add]; linear_combination 2 * hnr
        have hzw := mul_nonneg hn_pos.le (Metric.sphericalDist_nonneg z w)
        linarith
      have hker_cmp (w : Sphere d) :
          (D i j w) ^ 2 * |localKernel d n z w| ≤ C_dec * 2 ^ (d + 1) * (n : ℝ) ^ d *
            ((D i j w) ^ 2 / (1 + (n : ℝ) * Metric.sphericalDist y w) ^ (d + 1)) := by
        have hdec_w := hdec n hn z w
        have hbase_y : 0 ≤ 1 + (n : ℝ) * Metric.sphericalDist y w :=
          by linarith [mul_nonneg hn_pos.le (Metric.sphericalDist_nonneg y w)]
        have hpow : (1 + (n : ℝ) * Metric.sphericalDist y w) ^ (d + 1) ≤
            2 ^ (d + 1) * (1 + (n : ℝ) * Metric.sphericalDist z w) ^ (d + 1) := by
          rw [← mul_pow]
          exact pow_le_pow_left₀ hbase_y (htri w) (d + 1)
        have hden1 : 0 < (1 + (n : ℝ) * Metric.sphericalDist z w) ^ (d + 1) :=
          pow_pos (by linarith [mul_nonneg hn_pos.le (Metric.sphericalDist_nonneg z w)]) _
        have hden2 : 0 < (1 + (n : ℝ) * Metric.sphericalDist y w) ^ (d + 1) :=
          pow_pos (by linarith [mul_nonneg hn_pos.le (Metric.sphericalDist_nonneg y w)]) _
        have hdiv_le : 1 / (1 + (n : ℝ) * Metric.sphericalDist z w) ^ (d + 1) ≤
            2 ^ (d + 1) / (1 + (n : ℝ) * Metric.sphericalDist y w) ^ (d + 1) := by
          rw [div_le_div_iff₀ hden1 hden2, one_mul]; exact hpow
        calc (D i j w) ^ 2 * |localKernel d n z w|
            ≤ (D i j w) ^ 2 * (C_dec * (n : ℝ) ^ d /
                (1 + (n : ℝ) * Metric.sphericalDist z w) ^ (d + 1)) :=
              mul_le_mul_of_nonneg_left hdec_w (sq_nonneg _)
          _ = C_dec * (n : ℝ) ^ d * (D i j w) ^ 2 *
                (1 / (1 + (n : ℝ) * Metric.sphericalDist z w) ^ (d + 1)) := by ring
          _ ≤ C_dec * (n : ℝ) ^ d * (D i j w) ^ 2 *
                (2 ^ (d + 1) / (1 + (n : ℝ) * Metric.sphericalDist y w) ^ (d + 1)) := by gcongr
          _ = C_dec * 2 ^ (d + 1) * (n : ℝ) ^ d *
                ((D i j w) ^ 2 / (1 + (n : ℝ) * Metric.sphericalDist y w) ^ (d + 1)) := by ring
      have hint_rhs : Integrable (fun w : Sphere d ↦ (D i j w) ^ 2 /
          (1 + (n : ℝ) * Metric.sphericalDist y w) ^ (d + 1)) (sphereMeasure d) := by
        refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
        exact ((D i j).continuous.pow 2).div
          ((continuous_const.add (continuous_const.mul (Metric.continuous_sphericalDist.comp
            (continuous_const.prodMk continuous_id)))).pow _)
          fun w ↦ by
            have hbase : 0 < 1 + (n : ℝ) * Metric.sphericalDist y w := by
              linarith [mul_nonneg hn_pos.le (Metric.sphericalDist_nonneg y w)]
            exact (pow_pos hbase (d + 1)).ne'
      have hint_maj : ∫ w : Sphere d, (D i j w) ^ 2 * |localKernel d n z w| ∂sphereMeasure d ≤
          C_dec * 2 ^ (d + 1) * (n : ℝ) ^ d * ∫ w : Sphere d, (D i j w) ^ 2 /
            (1 + (n : ℝ) * Metric.sphericalDist y w) ^ (d + 1) ∂sphereMeasure d := by
        rw [← integral_const_mul]
        exact integral_mono hint_D2w (hint_rhs.const_mul _) hker_cmp
      calc (D i j z) ^ 2
          ≤ (∫ w : Sphere d, |localKernel d n z w| ∂sphereMeasure d) *
              ∫ w : Sphere d, (D i j w) ^ 2 * |localKernel d n z w| ∂sphereMeasure d :=
            hsq.trans hcs
        _ ≤ C_L1 * (C_dec * 2 ^ (d + 1) * (n : ℝ) ^ d * ∫ w : Sphere d, (D i j w) ^ 2 /
              (1 + (n : ℝ) * Metric.sphericalDist y w) ^ (d + 1) ∂sphereMeasure d) :=
            mul_le_mul (hL1 n hn z) hint_maj
              (integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (abs_nonneg _)) hCL1_pos.le
        _ = C_L1 * C_dec * 2 ^ (d + 1) * (n : ℝ) ^ d * ∫ w : Sphere d, (D i j w) ^ 2 /
              (1 + (n : ℝ) * Metric.sphericalDist y w) ^ (d + 1) ∂sphereMeasure d := by ring
    have hp_diff_ae : ∀ᵐ y ∂sphereMeasure d,
        ((pLp - p₀Lp) y) ^ 2 ≤
          r ^ 2 * (C_L1 * C_dec * 2 ^ (d + 1) * (n : ℝ) ^ d * G y) := by
      filter_upwards [Lp.coeFn_sub pLp p₀Lp,
        (MvPolynomial.sphereEval P).coeFn_toAEEqFun (sphereMeasure d),
        hp₀_coe, hW_ae] with y hsub hp_y hp₀_y ⟨k, hyW⟩
      have hp₀_val : p₀Lp y = MvPolynomial.sphereEval P (x k) := by
        rw [hp₀_y]
        refine (Finset.sum_eq_single_of_mem k (Finset.mem_univ k) fun j _ hjk ↦ ?_).trans
          (by simp [hyW])
        simp [Set.disjoint_left.mp (hW_disj hjk.symm) hyW]
      have hp_val : pLp y = MvPolynomial.sphereEval P y := by simpa [pLp] using hp_y
      rw [hsub, Pi.sub_apply, hp_val, hp₀_val]
      have hxy_r : Metric.sphericalDist (x k) y ≤ r := by
        rw [Metric.sphericalDist_comm]; exact (hW_sub k y hyW).trans (by linarith)
      obtain ⟨z, hxz_r, hftc⟩ := greatCircle_ftc_sq P hxy_r hr_le
      have hzy_r : Metric.sphericalDist z y ≤ 2 * r := by
        have hzx : Metric.sphericalDist z (x k) ≤ r := by
          rw [Metric.sphericalDist_comm]; exact hxz_r
        have hxy2 : Metric.sphericalDist (x k) y ≤ r / 2 := by
          rw [Metric.sphericalDist_comm]; exact hW_sub k y hyW
        exact (Metric.sphericalDist_triangle z (x k) y).trans (by linarith)
      have hsum_bd : ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), (D i j z) ^ 2 ≤
          C_L1 * C_dec * 2 ^ (d + 1) * (n : ℝ) ^ d * G y := by
        dsimp only [G]; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
        exact hD_pt i j z y hzy_r
      simp_rw [← MvPolynomial.sphereEval_apply] at hftc
      exact hftc.trans (mul_le_mul_of_nonneg_left hsum_bd (sq_nonneg r))
    have hint_ker (i j : Fin (d + 1)) : Integrable (fun p : Sphere d × Sphere d ↦
        (D i j p.2) ^ 2 / (1 + (n : ℝ) * Metric.sphericalDist p.1 p.2) ^ (d + 1))
        ((sphereMeasure d).prod (sphereMeasure d)) := by
      refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
      exact (((D i j).continuous.comp continuous_snd).pow 2).div
        ((continuous_const.add (continuous_const.mul Metric.continuous_sphericalDist)).pow _)
        fun p ↦ by
          have hbase : 0 < 1 + (n : ℝ) * Metric.sphericalDist p.1 p.2 := by
            linarith [mul_nonneg hn_pos.le (Metric.sphericalDist_nonneg p.1 p.2)]
          exact (pow_pos hbase (d + 1)).ne'
    have hG_int : Integrable G (sphereMeasure d) := by
      refine integrable_finsetSum Finset.univ fun i _ ↦
        integrable_finsetSum Finset.univ fun j _ ↦ (hint_ker i j).integral_prod_left
    have hG_bound : ∫ y : Sphere d, G y ∂sphereMeasure d ≤
        C_rad * (n : ℝ) ^ (-((d : ℝ))) * ((d : ℝ) + 1) ^ 2 * (n : ℝ) ^ 2 *
          sphereL2NormSq d (MvPolynomial.sphereEval P) := by
      calc ∫ y : Sphere d, G y ∂sphereMeasure d
          = ∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
              ∫ y : Sphere d, ∫ w : Sphere d, (D i j w) ^ 2 /
                (1 + (n : ℝ) * Metric.sphericalDist y w) ^ (d + 1) ∂sphereMeasure d
                ∂sphereMeasure d := by
            rw [integral_finsetSum Finset.univ fun i _ ↦
              integrable_finsetSum Finset.univ fun j _ ↦ (hint_ker i j).integral_prod_left]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            exact integral_finsetSum Finset.univ fun j _ ↦ (hint_ker i j).integral_prod_left
        _ = ∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
              ∫ w : Sphere d, (D i j w) ^ 2 * (∫ y : Sphere d,
                (1 + (n : ℝ) * Metric.sphericalDist y w) ^ (-(((d + 1 : ℕ) : ℝ)))
                  ∂sphereMeasure d) ∂sphereMeasure d := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            rw [MeasureTheory.integral_integral_swap (hint_ker i j)]
            refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
            dsimp only
            rw [← integral_const_mul]
            refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
            dsimp only
            have hbase : 0 < 1 + (n : ℝ) * Metric.sphericalDist y w := by
              linarith [mul_nonneg hn_pos.le (Metric.sphericalDist_nonneg y w)]
            rw [Real.rpow_neg hbase.le, Real.rpow_natCast, div_eq_mul_inv]
        _ ≤ ∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
              ∫ w : Sphere d, (D i j w) ^ 2 * (C_rad * (n : ℝ) ^ (-((d : ℝ))))
                ∂sphereMeasure d := by
            refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
            have hint_L : Integrable (fun w : Sphere d ↦ (D i j w) ^ 2 *
                ∫ y : Sphere d, (1 + (n : ℝ) * Metric.sphericalDist y w) ^
                  (-(((d + 1 : ℕ) : ℝ))) ∂sphereMeasure d) (sphereMeasure d) := by
              refine (hint_ker i j).swap.integral_prod_left.congr (ae_of_all _ fun w ↦ ?_)
              dsimp only [Function.comp_def, Prod.swap]
              rw [← integral_const_mul]; refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
              dsimp only
              have hbase : 0 < 1 + (n : ℝ) * Metric.sphericalDist y w := by
                linarith [mul_nonneg hn_pos.le (Metric.sphericalDist_nonneg y w)]
              rw [Real.rpow_neg hbase.le, Real.rpow_natCast, div_eq_mul_inv]
            refine integral_mono hint_L
              ((((D i j).continuous.pow 2).integrable_of_hasCompactSupport
                (HasCompactSupport.of_compactSpace _)).mul_const _) fun w ↦ ?_
            refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
            refine (le_of_eq (integral_congr_ae (ae_of_all _ fun y ↦ ?_))).trans (hrad n hn w)
            rw [Metric.sphericalDist_comm y w]; push_cast; rfl
        _ = C_rad * (n : ℝ) ^ (-((d : ℝ))) * ∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
              sphereL2NormSq d (D i j) := by
            simp_rw [integral_mul_const, ← Finset.sum_mul, sphereL2NormSq_def]
            ring
        _ ≤ C_rad * (n : ℝ) ^ (-((d : ℝ))) * ∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
              (n : ℝ) ^ 2 * sphereL2NormSq d (MvPolynomial.sphereEval P) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
              Finset.sum_le_sum fun j _ ↦ ?_) (by positivity)
            by_cases hij : i = j
            · subst hij
              have h0 : D i i = 0 := by
                dsimp only [D]; rw [rotDerivPoly_def, sub_self, map_zero]
              rw [h0, sphereL2NormSq_def]
              simp only [ContinuousMap.coe_zero, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero,
                not_false_eq_true, zero_pow, integral_zero]
              exact mul_nonneg (sq_nonneg _) (sphereL2NormSq_nonneg d _)
            · exact sphereL2NormSq_rotDerivPoly_le i j hij hP
        _ = C_rad * (n : ℝ) ^ (-((d : ℝ))) * ((d : ℝ) + 1) ^ 2 * (n : ℝ) ^ 2 *
              sphereL2NormSq d (MvPolynomial.sphereEval P) := by
            simp [Finset.sum_const]; ring
    have hdiff_sq : ‖pLp - p₀Lp‖ ^ 2 ≤ (1 / 16 : ℝ) * ‖pLp‖ ^ 2 := by
      have hint_sub :
          ‖pLp - p₀Lp‖ ^ 2 = ∫ y : Sphere d, ((pLp - p₀Lp) y) ^ 2 ∂sphereMeasure d := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        exact integral_congr_ae (ae_of_all _ fun y ↦ by simp [sq])
      rw [hint_sub]
      calc ∫ y : Sphere d, ((pLp - p₀Lp) y) ^ 2 ∂sphereMeasure d
          ≤ ∫ y : Sphere d, r ^ 2 * (C_L1 * C_dec * 2 ^ (d + 1) * (n : ℝ) ^ d * G y)
              ∂sphereMeasure d := by
            refine integral_mono_ae ?_ ((hG_int.const_mul _).const_mul _) hp_diff_ae
            exact (L2.integrable_inner (pLp - p₀Lp) (pLp - p₀Lp)).congr
              (ae_of_all _ fun y ↦ by simp [sq])
        _ = r ^ 2 * (C_L1 * C_dec * 2 ^ (d + 1) * (n : ℝ) ^ d) *
              ∫ y : Sphere d, G y ∂sphereMeasure d := by
            rw [integral_const_mul, integral_const_mul]; ring
        _ ≤ r ^ 2 * (C_L1 * C_dec * 2 ^ (d + 1) * (n : ℝ) ^ d) *
              (C_rad * (n : ℝ) ^ (-((d : ℝ))) * ((d : ℝ) + 1) ^ 2 * (n : ℝ) ^ 2 *
                sphereL2NormSq d (MvPolynomial.sphereEval P)) := by gcongr
        _ = δ ^ 2 * K * ‖pLp‖ ^ 2 := by
            rw [← sphereL2NormSq_cont_eq_norm_sq_toLp]
            have hnd : (n : ℝ) ^ d * (n : ℝ) ^ (-((d : ℝ))) = 1 := by
              rw [← Real.rpow_natCast (n : ℝ) d, ← Real.rpow_add hn_pos, add_neg_cancel,
                Real.rpow_zero]
            have hrn : r ^ 2 * (n : ℝ) ^ 2 = δ ^ 2 := by
              dsimp only [r]; field_simp [hn_pos.ne']
            dsimp only [K]
            calc r ^ 2 * (C_L1 * C_dec * 2 ^ (d + 1) * (n : ℝ) ^ d) *
                  (C_rad * (n : ℝ) ^ (-((d : ℝ))) * ((d : ℝ) + 1) ^ 2 * (n : ℝ) ^ 2 *
                    sphereL2NormSq d (MvPolynomial.sphereEval P))
                = (r ^ 2 * (n : ℝ) ^ 2) * (C_L1 * C_dec * 2 ^ (d + 1) *
                    ((n : ℝ) ^ d * (n : ℝ) ^ (-((d : ℝ)))) * C_rad * ((d : ℝ) + 1) ^ 2) *
                    sphereL2NormSq d (MvPolynomial.sphereEval P) := by ring
              _ = _ := by rw [hrn, hnd]; ring
        _ ≤ (1 / 16 : ℝ) * ‖pLp‖ ^ 2 := by gcongr
    have hdiff_norm : ‖pLp - p₀Lp‖ ≤ (1 / 4 : ℝ) * ‖pLp‖ := by
      have h4 : ((1 / 4 : ℝ) * ‖pLp‖) ^ 2 = (1 / 16 : ℝ) * ‖pLp‖ ^ 2 := by ring
      rw [← h4] at hdiff_sq
      by_contra hlt; push Not at hlt
      exact absurd (pow_lt_pow_left₀ hlt (by positivity) (by norm_num : 2 ≠ 0))
        (not_lt.mpr hdiff_sq)
    have hlow : (3 / 4 : ℝ) * ‖pLp‖ ≤ ‖p₀Lp‖ := by linarith [norm_sub_norm_le pLp p₀Lp]
    have hhigh : ‖p₀Lp‖ ≤ (5 / 4 : ℝ) * ‖pLp‖ := by
      have htri := norm_add_le pLp (p₀Lp - pLp); rw [add_sub_cancel, norm_sub_rev] at htri; linarith
    rw [← hp₀_norm, sphereL2NormSq_cont_eq_norm_sq_toLp]
    exact ⟨(by linarith [pow_le_pow_left₀ (by positivity) hlow 2] :
      (9 / 16 : ℝ) * ‖pLp‖ ^ 2 ≤ ‖p₀Lp‖ ^ 2),
      (by linarith [pow_le_pow_left₀ (norm_nonneg _) hhigh 2] :
      ‖p₀Lp‖ ^ 2 ≤ (25 / 16 : ℝ) * ‖pLp‖ ^ 2)⟩
  · have h1 : (n : ℝ) ≤ (n : ℝ) + 1 := by linarith
    calc δ / (2 * Real.pi * ((n : ℝ) + 1)) ≤ δ / (2 * Real.pi * (n : ℝ)) :=
          div_le_div_of_nonneg_left hδ_pos.le (by positivity) (by gcongr)
      _ = r / (2 * Real.pi) := by dsimp only [r]; ring
      _ ≤ Metric.sphericalDist (x i) (x j) := hsep i j hij
  · have hne : (Finset.univ.image x).Nonempty :=
      ⟨x ⟨0, hl_pos⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    rw [meshNorm_le_iff hne]
    intro u
    obtain ⟨k, huk⟩ := hW_cov u
    exact ⟨x k, Finset.mem_image_of_mem _ (Finset.mem_univ k),
      (hW_sub k u huk).trans_eq (by dsimp only [r]; ring)⟩
  · have hr_pow : ((n : ℝ) / δ) ^ d = r ^ (-((d : ℝ))) := by
      rw [Real.rpow_neg hr_pos.le, Real.rpow_natCast]
      dsimp only [r]; rw [div_pow, div_pow, inv_div]
    rw [hr_pow]; exact hl_lo
  · have hr_pow : ((n : ℝ) / δ) ^ d = r ^ (-((d : ℝ))) := by
      rw [Real.rpow_neg hr_pos.le, Real.rpow_natCast]
      dsimp only [r]; rw [div_pow, div_pow, inv_div]
    rw [hr_pow]; exact hl_hi

/-- Quantitative unconditional existence of MZ layers on `𝕊^d` (`d ≥ 2`, `n ≥ 1`): gives `A = 9/16`,
`B = 25/16`, uniform separation, mesh norm `≤ η / n` (`η < π / 2`), and cardinality `l_n ≍ n^d`. -/
theorem exists_mzLayer_card_asymptotic {d : ℕ} (hd : 2 ≤ d) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∃ ε > 0, ∃ η : ℝ, 0 < η ∧ η < Real.pi / 2 ∧
      ∀ {n : ℕ}, 1 ≤ n →
        ∃ l : ℕ, 1 ≤ l ∧ ∃ x : Fin l → Sphere d, ∃ τ : Fin l → ℝ,
          IsMZLayer d n l x τ (9 / 16) (25 / 16) ∧
          (∀ i j, i ≠ j → ε / ((n : ℝ) + 1) ≤ Metric.sphericalDist (x i) (x j)) ∧
          meshNorm (Finset.univ.image x) ≤ η / (n : ℝ) ∧
          c₁ * (n : ℝ) ^ d ≤ (l : ℝ) ∧ (l : ℝ) ≤ c₂ * (n : ℝ) ^ d := by
  obtain ⟨δ, hδ_pos, hδ_le, c₁, hc₁, c₂, hc₂, hcore⟩ :=
    exists_mzLayer_card_asymptotic_core hd
  refine ⟨c₁ * δ⁻¹ ^ d, by positivity, c₂ * δ⁻¹ ^ d, by positivity,
    δ / (2 * Real.pi), by positivity, δ / 2, by positivity, by linarith [Real.two_le_pi],
    fun {n} hn ↦ ?_⟩
  obtain ⟨l, hl_pos, x, τ, hmz, hsep, hmesh, hl_lo, hl_hi⟩ := hcore hn
  refine ⟨l, hl_pos, x, τ, hmz, fun i j hij ↦ ?_, hmesh, ?_, ?_⟩
  · exact (by rw [div_div, mul_assoc] : δ / (2 * Real.pi) / ((n : ℝ) + 1) =
      δ / (2 * Real.pi * ((n : ℝ) + 1))) ▸ hsep i j hij
  · calc c₁ * δ⁻¹ ^ d * (n : ℝ) ^ d = c₁ * ((n : ℝ) / δ) ^ d := by
          rw [div_eq_mul_inv, mul_pow]; ring
      _ ≤ (l : ℝ) := hl_lo
  · calc (l : ℝ) ≤ c₂ * ((n : ℝ) / δ) ^ d := hl_hi
      _ = c₂ * δ⁻¹ ^ d * (n : ℝ) ^ d := by rw [div_eq_mul_inv, mul_pow]; ring

private structure MZLayerChoice (d n : ℕ) (c₁ c₂ ε η : ℝ) where
  l : ℕ
  l_pos : 1 ≤ l
  pts : Fin l → Sphere d
  weights : Fin l → ℝ
  isMZ : 1 ≤ n → IsMZLayer d n l pts weights (9 / 16) (25 / 16)
  sep : 1 ≤ n → ∀ i j, i ≠ j → ε / ((n : ℝ) + 1) ≤ Metric.sphericalDist (pts i) (pts j)
  mesh : 1 ≤ n → meshNorm (Finset.univ.image pts) ≤ η / (n : ℝ)
  card_lo : 1 ≤ n → c₁ * (n : ℝ) ^ d ≤ (l : ℝ)
  card_hi : 1 ≤ n → (l : ℝ) ≤ c₂ * (n : ℝ) ^ d

/-- Unconditional existence of an MZ family `F : MZFamily d` (`d ≥ 2`) with uniform separation,
mesh norm `≤ η / n` (`η < π / 2`), and layer cardinality `l_n ≍ n^d` (`main.tex:283-285, 430`). -/
theorem exists_mzFamily_card_asymptotic {d : ℕ} (hd : 2 ≤ d) :
    ∃ F : MZFamily d, ∃ c₁ > 0, ∃ c₂ > 0,
      IsUniformlySeparated F.pts ∧
      (∃ η : ℝ, 0 < η ∧ η < Real.pi / 2 ∧
        ∀ {n : ℕ}, 1 ≤ n → meshNorm (Finset.univ.image (F.pts n)) ≤ η / (n : ℝ)) ∧
      ∀ {n : ℕ}, 1 ≤ n →
        1 ≤ F.l n ∧ c₁ * (n : ℝ) ^ d ≤ (F.l n : ℝ) ∧ (F.l n : ℝ) ≤ c₂ * (n : ℝ) ^ d := by
  classical
  obtain ⟨c₁, hc₁, c₂, hc₂, ε, hε, η, hη_pos, hη_lt, hlayer⟩ :=
    exists_mzLayer_card_asymptotic hd
  have hex (n : ℕ) : Nonempty (MZLayerChoice d n c₁ c₂ ε η) := by
    by_cases hn : 1 ≤ n
    · obtain ⟨l, hl, x, τ, hmz, hsep, hmesh, hlo, hhi⟩ := hlayer hn
      exact ⟨⟨l, hl, x, τ, fun _ ↦ hmz, fun _ ↦ hsep, fun _ ↦ hmesh, fun _ ↦ hlo, fun _ ↦ hhi⟩⟩
    · exact ⟨⟨1, le_rfl, fun _ ↦ baseSpherePt d, fun _ ↦ 1, fun h ↦ absurd h hn,
        fun h ↦ absurd h hn, fun h ↦ absurd h hn, fun h ↦ absurd h hn, fun h ↦ absurd h hn⟩⟩
  let D (n : ℕ) := Classical.choice (hex n)
  let F : MZFamily d :=
    { l := fun n ↦ (D n).l
      pts := fun n ↦ (D n).pts
      weights := fun n ↦ (D n).weights
      lower := 9 / 16
      upper := 25 / 16
      isLayer := fun {n} hn ↦ (D n).isMZ hn }
  exact ⟨F, c₁, hc₁, c₂, hc₂, ⟨ε, hε, fun {n} hn i j hij ↦ (D n).sep hn i j hij⟩,
    ⟨η, hη_pos, hη_lt, fun {n} hn ↦ (D n).mesh hn⟩,
    fun {n} hn ↦ ⟨(D n).l_pos, (D n).card_lo hn, (D n).card_hi hn⟩⟩

/-- Unconditional existence of a uniformly separated MZ family on `𝕊^d` (`d ≥ 2`). -/
theorem exists_mzFamily {d : ℕ} (hd : 2 ≤ d) : ∃ F : MZFamily d, IsUniformlySeparated F.pts :=
  let ⟨F, _, _, _, _, hsep, _⟩ := exists_mzFamily_card_asymptotic hd
  ⟨F, hsep⟩

end Papers.arxiv_2101_03658

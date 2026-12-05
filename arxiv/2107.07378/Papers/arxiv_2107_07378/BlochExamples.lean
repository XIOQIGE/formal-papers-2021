module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lena Funcke, Tobias Hartung, Karl Jansen,
   Stefan Kühn, Manuel Schneider, Paolo Stornati, "Best-approximation error for parametric
   quantum circuits", arXiv:2107.07378, https://arxiv.org/abs/2107.07378, DOI:
   https://doi.org/10.1109/ICWS53863.2021.00096. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_07378.BestApproximation
public import Papers.arxiv_2107_07378.InductiveMMEC

import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Bloch-Sphere Examples and Practical Subspace Lower Bounds

Formalization of Sections 5, 6, and 7 of Lena Funcke, Tobias Hartung, Karl Jansen,
Stefan Kühn, Manuel Schneider, and Paolo Stornati, *"Best-approximation error for parametric
quantum circuits"* (`arXiv:2107.07378`), from `main.tex`.

## Main definitions

- `fullBlochCircuit`, `fullBlochSphereMap`: maximally expressive Bloch-sphere circuit
  $R_Z(\theta_2) R_Y(\theta_1) |0\rangle$ (Section 5, Eq. (16)).
- `greatCircleCircuit`, `greatCircleSphereMap`, `realBasisState`: non-maximally expressive
  great-circle circuit $R_Y(\theta)|0\rangle$ and real subspace embedding (Section 6, Eq. (19)).
- `greatCirclePolePos`, `greatCirclePoleNeg`: orthogonal poles $\pm i|1\rangle$ on the Bloch
  sphere.

## Main results

- `fullBlochCircuit_eq_phase_blochKet`, `blochVector_fullBlochCircuit`,
  `fullBlochSphereMap_surjective`, `bestApproxError_fullBlochSphereMap`: Section 5 full Bloch
  sphere surjectivity, double-cover symmetry, and $\alpha_C = 0$.
- `distToImage_greatCircleSphereMap`, `bestApproxError_greatCircleSphereMap`,
  `greatCircle_voronoi_lune_max_eq_pi_div_two`, `greatCircle_equidistant_gaps`,
  `greatCircle_epsDense_gt_pi_div_two_counterexample`: Section 6 exact distance
  $d_{\mathcal{M}}(x) = \arcsin |x_1|$, $\alpha_C = \pi / 2$ (Eqs. (20)–(27)), Voronoi lune
  estimate for $\varepsilon \le \pi / 2$ (including $k \ge 3$ equidistant samples), and the
  counterexample for $\pi / 2 < \varepsilon < \pi$.
- `bestApproxError_ge_pi_div_two_of_range_subset_proper_submodule`,
  `sup_infDist_ge_pi_div_two_of_finrank_span_lt`, `card_ge_finrank_of_span_eq_top`: Section 7
  subspace and sample-rank lower bounds ($\alpha_C \ge \pi / 2$ whenever samples fail to span).
-/

public section

namespace Papers.arxiv_2107_07378

open scoped RealInnerProductSpace
open Cslib.Quantum Matrix

private lemma inner_fin3' (x y : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ x y = x.ofLp 0 * y.ofLp 0 + x.ofLp 1 * y.ofLp 1 + x.ofLp 2 * y.ofLp 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

/-! ### Section 5: A full Bloch sphere example (Eqs. (15)–(18)) -/

/-- Full Bloch-sphere single-qubit circuit `C(θ₁, θ₂) = R_Z(θ₂) R_Y(θ₁) |0⟩`
(Section 5, Eq. (16)). -/
noncomputable def fullBlochCircuit (θ₁ θ₂ : ℝ) : Qubits 1 :=
  unitaryEquiv (rotZ θ₂ * rotY θ₁) ket0

/-- Section 5, Eq. (16):
`R_Z(θ₂) R_Y(θ₁) |0⟩ = e^{-i θ₂ / 2} (cos(θ₁/2)|0⟩ + e^{iθ₂} sin(θ₁/2)|1⟩)`. -/
theorem fullBlochCircuit_eq_phase_blochKet (θ₁ θ₂ : ℝ) :
    fullBlochCircuit θ₁ θ₂ =
      Complex.exp (-(Complex.I * ((θ₂ / 2 : ℝ) : ℂ))) • blochKet θ₁ θ₂ := by
  unfold fullBlochCircuit
  rw [unitaryEquiv_mul]
  ext x
  simp only [unitaryEquiv_rotZ_ofLp, unitaryEquiv_rotY_ofLp, PiLp.smul_apply, smul_eq_mul]
  cases hx : x 0
  · have hx' : x = fun _ ↦ false := by ext i; fin_cases i; exact hx
    subst hx'
    simp [ket0_ofLp, blochKet_ofLp_false]
  · have hx' : x = fun _ ↦ true := by ext i; fin_cases i; exact hx
    subst hx'
    have hphase : Complex.exp (Complex.I * ((θ₂ : ℂ) / 2)) =
        Complex.exp (-(Complex.I * ((θ₂ : ℂ) / 2))) *
          Complex.exp (Complex.I * (θ₂ : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      ring
    simp only [↓reduceIte, Bool.true_eq_false, Bool.not_true, ket0_ofLp, blochKet_ofLp_true,
      mul_zero, mul_one, zero_add, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_sin]
    rw [hphase, mul_assoc]

/-- Section 5, Eq. (17): the Bloch vector of `R_Z(θ₂) R_Y(θ₁) |0⟩` is
`(sin θ₁ cos θ₂, sin θ₁ sin θ₂, cos θ₁)`. -/
theorem blochVector_fullBlochCircuit (θ₁ θ₂ : ℝ) :
    blochVector (fullBlochCircuit θ₁ θ₂) = blochCoord θ₁ θ₂ := by
  rw [fullBlochCircuit_eq_phase_blochKet]
  have hph : -(Complex.I * ((θ₂ / 2 : ℝ) : ℂ)) = Complex.I * ((-(θ₂ / 2) : ℝ) : ℂ) := by
    push_cast; ring
  rw [hph, blochVector_smul_phase, blochVector_blochKet]

/-- Double-cover symmetry on `[0, 2π] × [0, 2π]` (Section 5, line 266):
`(2π - θ₁, θ₂ + π)` maps to the same Bloch sphere point as `(θ₁, θ₂)`. -/
theorem fullBloch_doubleCover (θ₁ θ₂ : ℝ) :
    blochSpherePoint (2 * Real.pi - θ₁) (θ₂ + Real.pi) = blochSpherePoint θ₁ θ₂ := by
  ext i
  fin_cases i
  · simp [Real.sin_two_pi_sub, Real.cos_add_pi]
  · simp [Real.sin_two_pi_sub, Real.sin_add_pi]
  · simp [Real.cos_two_pi_sub]

/-- Restricted Bloch-sphere map on the compact parameter domain `[0, π] × [0, 2π]`
(Section 5, lines 259 & 266). -/
noncomputable def fullBlochSphereMap
    (p : Set.Icc (0 : ℝ) Real.pi × Set.Icc (0 : ℝ) (2 * Real.pi)) :
    OrthodromicSphere (EuclideanSpace ℝ (Fin 3)) :=
  blochSpherePoint p.1.1 p.2.1

/-- Section 5 (lines 266–274): `fullBlochSphereMap` is surjective onto the Bloch sphere `S²`. -/
theorem fullBlochSphereMap_surjective : Function.Surjective fullBlochSphereMap := by
  intro x
  set a := x.val.ofLp 0
  set b := x.val.ofLp 1
  set c := x.val.ofLp 2
  have hsq : a ^ 2 + b ^ 2 + c ^ 2 = 1 := by
    have h2 : ‖x.val‖ ^ 2 = 1 := by rw [x.norm_eq_one]; norm_num
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h2
    simpa only [Real.norm_eq_abs, sq_abs] using h2
  have hc1 : -1 ≤ c := by nlinarith
  have hc2 : c ≤ 1 := by nlinarith
  set Θ := Real.arccos c
  have hΘ_mem : Θ ∈ Set.Icc (0 : ℝ) Real.pi := ⟨Real.arccos_nonneg c, Real.arccos_le_pi c⟩
  have hcosΘ : Real.cos Θ = c := Real.cos_arccos hc1 hc2
  have hsinΘ : Real.sin Θ = Real.sqrt (1 - c ^ 2) := Real.sin_arccos c
  have hr_sq : Real.sin Θ ^ 2 = a ^ 2 + b ^ 2 := by
    rw [hsinΘ, Real.sq_sqrt (by nlinarith)]; linarith
  by_cases hsin0 : Real.sin Θ = 0
  · have hab : a = 0 ∧ b = 0 := by
      have : a ^ 2 + b ^ 2 = 0 := by rw [← hr_sq, hsin0]; norm_num
      exact ⟨by nlinarith, by nlinarith⟩
    refine ⟨(⟨Θ, hΘ_mem⟩, ⟨0, ⟨le_rfl, by positivity⟩⟩), ?_⟩
    ext i
    unfold fullBlochSphereMap
    rw [blochSpherePoint_val]
    fin_cases i
    · change (blochCoord Θ 0).ofLp 0 = a
      simp [hsin0, hab.1]
    · change (blochCoord Θ 0).ofLp 1 = b
      simp [hsin0, hab.2]
    · change (blochCoord Θ 0).ofLp 2 = c
      simp [hcosΘ]
  · set z : ℂ := ⟨a / Real.sin Θ, b / Real.sin Θ⟩
    have hz_norm : ‖z‖ = 1 := by
      have hnsq : ‖z‖ ^ 2 = 1 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        dsimp only [z]
        field_simp [hsin0]
        linarith [hr_sq]
      nlinarith [norm_nonneg z]
    have hz_ne : z ≠ 0 := by intro h; rw [h, norm_zero] at hz_norm; norm_num at hz_norm
    set α := z.arg
    set Φ := if 0 ≤ α then α else α + 2 * Real.pi
    have hΦ_mem : Φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
      dsimp only [Φ]
      split_ifs with hα
      · exact ⟨hα, (Complex.arg_le_pi z).trans (by linarith [Real.pi_pos])⟩
      · exact ⟨by linarith [Complex.neg_pi_lt_arg z], by linarith [Real.pi_pos]⟩
    have hcosΦ : Real.cos Φ = a / Real.sin Θ := by
      have h1 : Real.cos Φ = Real.cos α := by
        dsimp only [Φ]; split_ifs <;> simp [Real.cos_add_two_pi]
      rw [h1, Complex.cos_arg hz_ne, hz_norm, div_one]
    have hsinΦ : Real.sin Φ = b / Real.sin Θ := by
      have h1 : Real.sin Φ = Real.sin α := by
        dsimp only [Φ]; split_ifs <;> simp [Real.sin_add_two_pi]
      rw [h1, Complex.sin_arg, hz_norm, div_one]
    refine ⟨(⟨Θ, hΘ_mem⟩, ⟨Φ, hΦ_mem⟩), ?_⟩
    ext i
    unfold fullBlochSphereMap
    rw [blochSpherePoint_val]
    fin_cases i
    · change (blochCoord Θ Φ).ofLp 0 = a
      rw [blochCoord_ofLp_zero, hcosΦ, mul_div_cancel₀ _ hsin0]
    · change (blochCoord Θ Φ).ofLp 1 = b
      rw [blochCoord_ofLp_one, hsinΦ, mul_div_cancel₀ _ hsin0]
    · change (blochCoord Θ Φ).ofLp 2 = c
      rw [blochCoord_ofLp_two, hcosΘ]

/-- Section 5 (line 253): the maximally expressive Bloch-sphere circuit has `α_C = 0`. -/
theorem bestApproxError_fullBlochSphereMap :
    bestApproxError fullBlochSphereMap = 0 := by
  have : Nonempty (OrthodromicSphere (EuclideanSpace ℝ (Fin 3))) := ⟨blochSpherePoint 0 0⟩
  have : Nonempty (Set.Icc (0 : ℝ) Real.pi × Set.Icc (0 : ℝ) (2 * Real.pi)) :=
    ⟨(⟨0, ⟨le_rfl, Real.pi_pos.le⟩⟩, ⟨0, ⟨le_rfl, by positivity⟩⟩)⟩
  rw [bestApproxError_eq_zero_iff_dense OrthodromicSphere.isBounded_univ]
  rw [DenseRange, fullBlochSphereMap_surjective.range_eq]
  exact dense_univ

/-! ### Section 6: A first non-maximally expressive example (Eqs. (19)–(27)) -/

/-- Non-maximally expressive single-qubit circuit `C(θ) = R_Y(θ) |0⟩` (Section 6, Eq. (19)). -/
noncomputable def greatCircleCircuit (θ : ℝ) : Qubits 1 :=
  unitaryEquiv (rotY θ) ket0

/-- Section 6, Eq. (19): `R_Y(θ)|0⟩ = cos(θ/2)|0⟩ + sin(θ/2)|1⟩`. -/
theorem greatCircleCircuit_eq (θ : ℝ) :
    greatCircleCircuit θ = (Real.cos (θ / 2) : ℂ) • ket0 + (Real.sin (θ / 2) : ℂ) • ket1 := by
  ext x
  unfold greatCircleCircuit
  rw [unitaryEquiv_rotY_ofLp]
  cases hx : x 0 <;> simp [hx]

/-- The Bloch vector of `R_Y(θ)|0⟩` traces the `x-z` great circle `(sin θ, 0, cos θ)`. -/
theorem blochVector_greatCircleCircuit (θ : ℝ) :
    blochVector (greatCircleCircuit θ) = blochCoord θ 0 := by
  have h : greatCircleCircuit θ = blochKet θ 0 := by
    ext x
    rw [greatCircleCircuit_eq]
    cases hx : x 0
    · have hx' : x = fun _ ↦ false := by ext i; fin_cases i; exact hx
      subst hx'; simp [blochKet_ofLp_false]
    · have hx' : x = fun _ ↦ true := by ext i; fin_cases i; exact hx
      subst hx'; simp [blochKet_ofLp_true]
  rw [h, blochVector_blochKet]

/-- Great-circle curve on `OrthodromicSphere (EuclideanSpace ℝ (Fin 3))`:
`θ ↦ (sin θ, 0, cos θ)` (Section 6). -/
noncomputable def greatCircleSphereMap (θ : ℝ) : OrthodromicSphere (EuclideanSpace ℝ (Fin 3)) :=
  blochSpherePoint θ 0

/-- Isometric embedding of `ℝ³` into `Qubits 1` using the real basis `{|0⟩, |1⟩, i|1⟩}`
(Section 6, line 288). -/
noncomputable def realBasisState : EuclideanSpace ℝ (Fin 3) →ₗᵢ[ℝ] Qubits 1 where
  toFun v := (v.ofLp 0 : ℂ) • ket0 + ((v.ofLp 1 : ℂ) + Complex.I * (v.ofLp 2 : ℂ)) • ket1
  map_add' u v := by
    ext x; cases hx : x 0
    · simp [hx]
    · simp [hx]; ring
  map_smul' r v := by
    ext x; cases hx : x 0
    · simp [hx]
    · simp [hx]; ring
  norm_map' v := by
    change ‖(v.ofLp 0 : ℂ) • ket0 +
        ((v.ofLp 1 : ℂ) + Complex.I * (v.ofLp 2 : ℂ)) • ket1‖ = ‖v‖
    have hsq : ‖(v.ofLp 0 : ℂ) • ket0 +
        ((v.ofLp 1 : ℂ) + Complex.I * (v.ofLp 2 : ℂ)) • ket1‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      have hcard : (Finset.univ : Finset (Fin 1 → Bool)) =
          {fun _ ↦ false, fun _ ↦ true} := by
        ext x
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        cases h : x 0
        · left; ext i; fin_cases i; exact h
        · right; ext i; fin_cases i; exact h
      have hne : (fun _ : Fin 1 ↦ false) ≠ (fun _ : Fin 1 ↦ true) := by
        intro h; exact Bool.false_ne_true (congrFun h 0)
      rw [hcard, Finset.sum_pair hne]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ket0_ofLp, ket1_ofLp,
        ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, mul_one, mul_zero, add_zero, zero_add]
      have h1 : ‖(v.ofLp 0 : ℂ)‖ ^ 2 = (v.ofLp 0) ^ 2 := by
        rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
      have h2 : ‖(v.ofLp 1 : ℂ) + Complex.I * (v.ofLp 2 : ℂ)‖ ^ 2 =
          (v.ofLp 1) ^ 2 + (v.ofLp 2) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp; ring
      rw [h1, h2]
      simp only [Real.norm_eq_abs, sq_abs]
      ring
    nlinarith [norm_nonneg ((v.ofLp 0 : ℂ) • ket0 +
        ((v.ofLp 1 : ℂ) + Complex.I * (v.ofLp 2 : ℂ)) • ket1), norm_nonneg v]

theorem realBasisState_greatCircle (θ : ℝ) :
    realBasisState (WithLp.toLp 2 ![Real.cos (θ / 2), Real.sin (θ / 2), 0]) =
      greatCircleCircuit θ := by
  rw [greatCircleCircuit_eq]
  ext x
  cases hx : x 0 <;> simp [realBasisState, hx]

theorem realBasisState_pole_pos :
    realBasisState (WithLp.toLp 2 ![0, 0, 1]) = Complex.I • ket1 := by
  ext x; cases hx : x 0 <;> simp [realBasisState, hx]

/-- Exact orthodromic distance from any point `x ∈ S²` to the great-circle image `M`:
`d_M(x) = arcsin |x₁|` (Section 6). -/
theorem distToImage_greatCircleSphereMap (x : OrthodromicSphere (EuclideanSpace ℝ (Fin 3))) :
    distToImage greatCircleSphereMap x = Real.arcsin |x.val.ofLp 1| := by
  set a := x.val.ofLp 0
  set b := x.val.ofLp 1
  set c := x.val.ofLp 2
  have hsq : a ^ 2 + b ^ 2 + c ^ 2 = 1 := by
    have h2 : ‖x.val‖ ^ 2 = 1 := by rw [x.norm_eq_one]; norm_num
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h2
    simpa only [Real.norm_eq_abs, sq_abs] using h2
  set r := Real.sqrt (1 - b ^ 2)
  have hr_sq : r ^ 2 = a ^ 2 + c ^ 2 := by
    rw [Real.sq_sqrt (by nlinarith)]; linarith
  have harccos_r : Real.arccos r = Real.arcsin |b| := by
    have has_nn : 0 ≤ Real.arcsin |b| := Real.arcsin_nonneg.mpr (abs_nonneg b)
    have has_le : Real.arcsin |b| ≤ Real.pi :=
      (Real.arcsin_le_pi_div_two |b|).trans (by linarith [Real.pi_pos])
    have hcos : Real.cos (Real.arcsin |b|) = r := by rw [Real.cos_arcsin, sq_abs]
    rw [← hcos, Real.arccos_cos has_nn has_le]
  have hinner : ∀ θ : ℝ, inner ℝ x.val (greatCircleSphereMap θ).val =
      a * Real.sin θ + c * Real.cos θ := by
    intro θ
    rw [inner_fin3']
    simp only [greatCircleSphereMap, blochSpherePoint_val, blochCoord_ofLp_zero,
      blochCoord_ofLp_one, blochCoord_ofLp_two, Real.cos_zero, Real.sin_zero, mul_one, mul_zero]
    ring
  refine le_antisymm ?_ ?_
  · by_cases hr0 : r = 0
    · have ha0 : a = 0 := by
        have : a ^ 2 + c ^ 2 = 0 := by rw [← hr_sq, hr0]; norm_num
        nlinarith
      have hc0 : c = 0 := by
        have : a ^ 2 + c ^ 2 = 0 := by rw [← hr_sq, hr0]; norm_num
        nlinarith
      calc distToImage greatCircleSphereMap x
          ≤ dist x (greatCircleSphereMap 0) := distToImage_le _ _ 0
        _ = Real.arccos r := by
            rw [OrthodromicSphere.dist_eq_arccos, hinner 0, ha0, hc0, hr0]; simp
        _ = Real.arcsin |b| := harccos_r
    · set z : ℂ := ⟨c / r, a / r⟩
      have hz_norm : ‖z‖ = 1 := by
        have hnsq : ‖z‖ ^ 2 = 1 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          dsimp only [z]; field_simp [hr0]; linarith [hr_sq]
        nlinarith [norm_nonneg z]
      have hz_ne : z ≠ 0 := by intro h; rw [h, norm_zero] at hz_norm; norm_num at hz_norm
      have hval : a * Real.sin z.arg + c * Real.cos z.arg = r := by
        rw [Complex.sin_arg, Complex.cos_arg hz_ne, hz_norm, div_one, div_one]
        dsimp only [z]
        field_simp [hr0]
        linarith [hr_sq]
      calc distToImage greatCircleSphereMap x
          ≤ dist x (greatCircleSphereMap z.arg) := distToImage_le _ _ z.arg
        _ = Real.arccos r := by rw [OrthodromicSphere.dist_eq_arccos, hinner z.arg, hval]
        _ = Real.arcsin |b| := harccos_r
  · refine le_distToImage fun θ ↦ ?_
    rw [OrthodromicSphere.dist_eq_arccos, hinner θ, ← harccos_r]
    refine Real.arccos_le_arccos ?_
    have hcs : (a * Real.sin θ + c * Real.cos θ) ^ 2 ≤ r ^ 2 := by
      have hsc := Real.sin_sq_add_cos_sq θ
      have hdiff : (a ^ 2 + c ^ 2) * (Real.sin θ ^ 2 + Real.cos θ ^ 2) -
          (a * Real.sin θ + c * Real.cos θ) ^ 2 = (a * Real.cos θ - c * Real.sin θ) ^ 2 := by
        ring
      have hnn : 0 ≤ (a * Real.cos θ - c * Real.sin θ) ^ 2 := sq_nonneg _
      rw [hr_sq]; nlinarith
    nlinarith [Real.sqrt_nonneg (1 - b ^ 2)]

/-- Positive `y`-axis pole `(0, 1, 0)` on the Bloch sphere, corresponding to `i|1⟩` in Section 6. -/
noncomputable def greatCirclePolePos : OrthodromicSphere (EuclideanSpace ℝ (Fin 3)) :=
  blochSpherePoint (Real.pi / 2) (Real.pi / 2)

/-- Negative `y`-axis pole `(0, -1, 0)` on the Bloch sphere, corresponding to `-i|1⟩` in
Section 6. -/
noncomputable def greatCirclePoleNeg : OrthodromicSphere (EuclideanSpace ℝ (Fin 3)) :=
  blochSpherePoint (Real.pi / 2) (3 * Real.pi / 2)

@[simp]
theorem dist_greatCircle_polePos (θ : ℝ) :
    dist (greatCircleSphereMap θ) greatCirclePolePos = Real.pi / 2 := by
  refine OrthodromicSphere.dist_eq_pi_div_two_of_inner_eq_zero ?_
  rw [inner_fin3']
  simp [greatCircleSphereMap, greatCirclePolePos, Real.cos_pi_div_two]

@[simp]
theorem dist_greatCircle_poleNeg (θ : ℝ) :
    dist (greatCircleSphereMap θ) greatCirclePoleNeg = Real.pi / 2 := by
  refine OrthodromicSphere.dist_eq_pi_div_two_of_inner_eq_zero ?_
  rw [inner_fin3']
  simp [greatCircleSphereMap, greatCirclePoleNeg, Real.cos_pi_div_two,
    show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi]

/-- Section 6, Eq. (20) & Eq. (27): the worst-case best-approximation error of the great-circle
circuit `R_Y(θ)|0⟩` on the Bloch sphere is `α_C = π / 2`, attained at the poles `±i|1⟩`. -/
theorem bestApproxError_greatCircleSphereMap :
    bestApproxError greatCircleSphereMap = Real.pi / 2 := by
  have : Nonempty (OrthodromicSphere (EuclideanSpace ℝ (Fin 3))) := ⟨greatCirclePolePos⟩
  refine le_antisymm ?_ ?_
  · refine bestApproxError_le fun x ↦ ?_
    rw [distToImage_greatCircleSphereMap]
    exact Real.arcsin_le_pi_div_two _
  · have hpole : distToImage greatCircleSphereMap greatCirclePolePos = Real.pi / 2 := by
      rw [distToImage_greatCircleSphereMap]
      simp [greatCirclePolePos]
    exact hpole ▸ distToImage_le_bestApproxError OrthodromicSphere.isBounded_univ
      greatCircleSphereMap greatCirclePolePos

/-- Orthodromic distance between two points on the great circle is `arccos (cos (α - β))`. -/
theorem dist_greatCircleSphereMap (α β : ℝ) :
    dist (greatCircleSphereMap α) (greatCircleSphereMap β) = Real.arccos (Real.cos (α - β)) := by
  rw [OrthodromicSphere.dist_eq_arccos, inner_fin3']
  simp only [greatCircleSphereMap, blochSpherePoint_val, blochCoord_ofLp_zero,
    blochCoord_ofLp_one, blochCoord_ofLp_two, Real.cos_zero, Real.sin_zero, mul_one, mul_zero,
    add_zero]
  rw [Real.cos_sub]
  ring_nf

/-- When `|α - β| ≤ π`, the orthodromic distance on the great circle equals `|α - β|`. -/
theorem dist_greatCircleSphereMap_eq_abs {α β : ℝ} (h : |α - β| ≤ Real.pi) :
    dist (greatCircleSphereMap α) (greatCircleSphereMap β) = |α - β| := by
  rw [dist_greatCircleSphereMap, ← Real.cos_abs, Real.arccos_cos (abs_nonneg _) h]

/-- Section 6, Eqs. (23), (25)–(27): for any ordered sample angles
`0 ≤ θ₀ < θ₁ < … < θ_{k-1} < 2π` (`k ≥ 2`) whose circular consecutive gaps are all `≤ π`
(which holds iff the samples are `ε`-dense on the great circle with `ε ≤ π / 2`), the 4-point
Voronoi lune vertex set `{±pole, mid_left, mid_right}` of every cell satisfies
`max_{v ∈ V_j} d(C(θ_j), v) = π / 2`. -/
theorem greatCircle_voronoi_lune_max_eq_pi_div_two {k : ℕ} (hk : 2 ≤ k)
    (θ : Fin k → ℝ) (h0 : 0 ≤ θ ⟨0, by omega⟩)
    (hmono : StrictMono θ) (hlast : θ ⟨k - 1, by omega⟩ < 2 * Real.pi)
    (hgap : ∀ j : Fin k, ∀ hj : j.1 + 1 < k, θ ⟨j.1 + 1, hj⟩ - θ j ≤ Real.pi)
    (hwrap : 2 * Real.pi + θ ⟨0, by omega⟩ - θ ⟨k - 1, by omega⟩ ≤ Real.pi) :
    ∀ j : Fin k,
      let midLeft : ℝ :=
        if hj : 0 < j.1 then (θ ⟨j.1 - 1, by omega⟩ + θ j) / 2
        else (2 * Real.pi + θ ⟨0, by omega⟩ + θ ⟨k - 1, by omega⟩) / 2
      let midRight : ℝ :=
        if hj : j.1 + 1 < k then (θ j + θ ⟨j.1 + 1, hj⟩) / 2
        else (2 * Real.pi + θ ⟨0, by omega⟩ + θ ⟨k - 1, by omega⟩) / 2
      let Vj : Finset (OrthodromicSphere (EuclideanSpace ℝ (Fin 3))) :=
        let := Classical.decEq (OrthodromicSphere (EuclideanSpace ℝ (Fin 3)))
        {greatCirclePolePos, greatCirclePoleNeg,
          greatCircleSphereMap midLeft, greatCircleSphereMap midRight}
      Vj.sup' (by
        let := Classical.decEq (OrthodromicSphere (EuclideanSpace ℝ (Fin 3)))
        exact ⟨greatCirclePolePos, by simp [Vj]⟩)
        (fun v ↦ dist (greatCircleSphereMap (θ j)) v) = Real.pi / 2 := by
  intro j
  classical
  dsimp only
  set midLeft : ℝ :=
    if hj : 0 < j.1 then (θ ⟨j.1 - 1, by omega⟩ + θ j) / 2
    else (2 * Real.pi + θ ⟨0, by omega⟩ + θ ⟨k - 1, by omega⟩) / 2
  set midRight : ℝ :=
    if hj : j.1 + 1 < k then (θ j + θ ⟨j.1 + 1, hj⟩) / 2
    else (2 * Real.pi + θ ⟨0, by omega⟩ + θ ⟨k - 1, by omega⟩) / 2
  have hwrap_pos : 0 ≤ 2 * Real.pi + θ ⟨0, by omega⟩ - θ ⟨k - 1, by omega⟩ := by linarith
  have hleft_le :
      dist (greatCircleSphereMap (θ j)) (greatCircleSphereMap midLeft) ≤ Real.pi / 2 := by
    dsimp only [midLeft]
    split_ifs with hj
    · have hlt : θ ⟨j.1 - 1, by omega⟩ < θ j := hmono (by change j.1 - 1 < j.1; omega)
      have hstep : θ j - θ ⟨j.1 - 1, by omega⟩ ≤ Real.pi := by
        have h := hgap ⟨j.1 - 1, by omega⟩ (by dsimp only; omega)
        have hidx : (⟨(j.1 - 1) + 1, by omega⟩ : Fin k) = j := by ext; dsimp; omega
        rwa [hidx] at h
      rw [dist_greatCircleSphereMap_eq_abs]
      · rw [abs_of_nonneg (by linarith)]; linarith
      · rw [abs_of_nonneg (by linarith)]; linarith
    · have hj0 : j = ⟨0, by omega⟩ := by ext; dsimp; omega
      have hθj : θ j = θ ⟨0, by omega⟩ := congrArg θ hj0
      rw [hθj, dist_greatCircleSphereMap]
      have hdiff : θ ⟨0, by omega⟩ - (2 * Real.pi + θ ⟨0, by omega⟩ + θ ⟨k - 1, by omega⟩) / 2 =
          (2 * Real.pi + θ ⟨0, by omega⟩ - θ ⟨k - 1, by omega⟩) / 2 - 2 * Real.pi := by ring
      rw [hdiff, Real.cos_sub_two_pi, Real.arccos_cos (by linarith) (by linarith)]
      linarith
  have hright_le :
      dist (greatCircleSphereMap (θ j)) (greatCircleSphereMap midRight) ≤ Real.pi / 2 := by
    dsimp only [midRight]
    split_ifs with hj
    · have hlt : θ j < θ ⟨j.1 + 1, hj⟩ := hmono (by change j.1 < j.1 + 1; omega)
      have hstep := hgap j hj
      rw [dist_greatCircleSphereMap_eq_abs]
      · rw [abs_of_nonpos (by linarith)]; linarith
      · rw [abs_of_nonpos (by linarith)]; linarith
    · have hjk : j = ⟨k - 1, by omega⟩ := by ext; dsimp; omega
      have hθj : θ j = θ ⟨k - 1, by omega⟩ := congrArg θ hjk
      rw [hθj, dist_greatCircleSphereMap]
      have hdiff : θ ⟨k - 1, by omega⟩ -
          (2 * Real.pi + θ ⟨0, by omega⟩ + θ ⟨k - 1, by omega⟩) / 2 =
          -((2 * Real.pi + θ ⟨0, by omega⟩ - θ ⟨k - 1, by omega⟩) / 2) := by ring
      rw [hdiff, Real.cos_neg, Real.arccos_cos (by linarith) (by linarith)]
      linarith
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun v hv ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact (dist_greatCircle_polePos (θ j)).le
    · exact (dist_greatCircle_poleNeg (θ j)).le
    · exact hleft_le
    · exact hright_le
  · have hpos_mem : greatCirclePolePos ∈ ({greatCirclePolePos, greatCirclePoleNeg,
        greatCircleSphereMap midLeft, greatCircleSphereMap midRight} : Finset _) := by simp
    exact (dist_greatCircle_polePos (θ j)).symm.le.trans
      (Finset.le_sup' (fun v ↦ dist (greatCircleSphereMap (θ j)) v) hpos_mem)

/-- Section 6 (line 308): `k ≥ 3` equidistant points `θ_j = 2π j / k` satisfy the gap hypothesis
of `greatCircle_voronoi_lune_max_eq_pi_div_two`, giving exact Voronoi estimate `π / 2`. -/
theorem greatCircle_equidistant_gaps {k : ℕ} (hk : 3 ≤ k) :
    let θ : Fin k → ℝ := fun j ↦ 2 * Real.pi * (j.1 : ℝ) / (k : ℝ)
    0 ≤ θ ⟨0, by omega⟩ ∧ StrictMono θ ∧ θ ⟨k - 1, by omega⟩ < 2 * Real.pi ∧
    (∀ j : Fin k, ∀ hj : j.1 + 1 < k, θ ⟨j.1 + 1, hj⟩ - θ j ≤ Real.pi) ∧
    2 * Real.pi + θ ⟨0, by omega⟩ - θ ⟨k - 1, by omega⟩ ≤ Real.pi := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  refine ⟨by simp, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    dsimp only
    exact div_lt_div_of_pos_right
      (mul_lt_mul_of_pos_left (by exact_mod_cast hab) (by positivity)) hk_pos
  · dsimp only
    have hlt : ((k - 1 : ℕ) : ℝ) < (k : ℝ) := by exact_mod_cast (show k - 1 < k by omega)
    rw [div_lt_iff₀ hk_pos]
    nlinarith [Real.pi_pos]
  · intro j hj
    dsimp only
    have hsub : 2 * Real.pi * ((j.1 + 1 : ℕ) : ℝ) / (k : ℝ) -
        2 * Real.pi * (j.1 : ℝ) / (k : ℝ) = 2 * Real.pi / (k : ℝ) := by
      push_cast; ring
    rw [hsub, div_le_iff₀ hk_pos]
    nlinarith [Real.pi_pos]
  · dsimp only
    have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hsub : 2 * Real.pi + 2 * Real.pi * ((0 : ℕ) : ℝ) / (k : ℝ) -
        2 * Real.pi * ((k - 1 : ℕ) : ℝ) / (k : ℝ) = 2 * Real.pi / (k : ℝ) := by
      rw [hcast]; field_simp; ring
    rw [hsub, div_le_iff₀ hk_pos]
    nlinarith [Real.pi_pos]

/-- Counterexample (Section 6, line 308 vs Eqs. (25)–(26)): requiring only `ε < π`
is insufficient for `max_{v ∈ V_{C(θ_1)}} d(C(θ_1), v) = π / 2`; the sharp threshold is `ε ≤ π / 2`.
For `θ = ![0, π / 4, π / 2]`, the sample set `D = {C(0), C(π / 4), C(π / 2)}` is `(4π / 5)`-dense
on the great circle (`4π / 5 < π`), yet the wraparound midpoint `m = C((2π + 0 + π / 2) / 2)`
satisfies `d(C(0), m) = 3π / 4 > π / 2`. -/
theorem greatCircle_epsDense_gt_pi_div_two_counterexample :
    let θ : Fin 3 → ℝ := ![0, Real.pi / 4, Real.pi / 2]
    let D : Set (OrthodromicSphere (EuclideanSpace ℝ (Fin 3))) :=
      Set.range (fun j : Fin 3 ↦ greatCircleSphereMap (θ j))
    let mid : OrthodromicSphere (EuclideanSpace ℝ (Fin 3)) :=
      greatCircleSphereMap ((2 * Real.pi + θ 0 + θ 2) / 2)
    IsEpsDense greatCircleSphereMap D (4 * Real.pi / 5) ∧
      4 * Real.pi / 5 < Real.pi ∧
      dist (greatCircleSphereMap (θ 0)) mid = 3 * Real.pi / 4 ∧
      Real.pi / 2 < dist (greatCircleSphereMap (θ 0)) mid := by
  set θ : Fin 3 → ℝ := ![0, Real.pi / 4, Real.pi / 2]
  set D : Set (OrthodromicSphere (EuclideanSpace ℝ (Fin 3))) :=
    Set.range (fun j : Fin 3 ↦ greatCircleSphereMap (θ j))
  set mid : OrthodromicSphere (EuclideanSpace ℝ (Fin 3)) :=
    greatCircleSphereMap ((2 * Real.pi + θ 0 + θ 2) / 2)
  have hmid : dist (greatCircleSphereMap (θ 0)) mid = 3 * Real.pi / 4 := by
    have hθ0 : θ 0 = 0 := rfl
    have hθ2 : θ 2 = Real.pi / 2 := rfl
    rw [dist_greatCircleSphereMap, hθ0, hθ2]
    have harg : 0 - (2 * Real.pi + 0 + Real.pi / 2) / 2 =
        3 * Real.pi / 4 - 2 * Real.pi := by ring
    rw [harg, Real.cos_sub_two_pi, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
  have hbound : ∀ φ : ℝ, Metric.infDist (greatCircleSphereMap φ) D ≤ 3 * Real.pi / 4 := by
    intro φ
    have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
    set n : ℤ := ⌊φ / (2 * Real.pi)⌋
    set t : ℝ := φ - (n : ℝ) * (2 * Real.pi)
    have ht0 : 0 ≤ t := by
      have hfl : (n : ℝ) ≤ φ / (2 * Real.pi) := Int.floor_le _
      have := mul_le_mul_of_nonneg_right hfl h2pi_pos.le
      rw [div_mul_cancel₀ _ h2pi_pos.ne'] at this
      linarith
    have ht2pi : t < 2 * Real.pi := by
      have hfl : φ / (2 * Real.pi) < (n : ℝ) + 1 := Int.lt_floor_add_one _
      have := mul_lt_mul_of_pos_right hfl h2pi_pos
      rw [div_mul_cancel₀ _ h2pi_pos.ne'] at this
      linarith
    have hsame : greatCircleSphereMap φ = greatCircleSphereMap t := by
      have hφ : φ = t + (n : ℝ) * (2 * Real.pi) := by dsimp only [t]; ring
      ext i
      unfold greatCircleSphereMap
      rw [blochSpherePoint_val, blochSpherePoint_val]
      fin_cases i
      · change (blochCoord φ 0).ofLp 0 = (blochCoord t 0).ofLp 0
        rw [blochCoord_ofLp_zero, blochCoord_ofLp_zero, hφ, Real.sin_add_int_mul_two_pi]
      · change (blochCoord φ 0).ofLp 1 = (blochCoord t 0).ofLp 1
        rw [blochCoord_ofLp_one, blochCoord_ofLp_one]
        simp
      · change (blochCoord φ 0).ofLp 2 = (blochCoord t 0).ofLp 2
        rw [blochCoord_ofLp_two, blochCoord_ofLp_two, hφ, Real.cos_add_int_mul_two_pi]
    rw [hsame]
    by_cases h1 : t ≤ 5 * Real.pi / 4
    · have hmem2 : greatCircleSphereMap (θ 2) ∈ D := ⟨(2 : Fin 3), rfl⟩
      refine (Metric.infDist_le_dist_of_mem hmem2).trans ?_
      have hθ2 : θ 2 = Real.pi / 2 := rfl
      rw [hθ2, dist_greatCircleSphereMap_eq_abs]
      · exact abs_le.mpr ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      · exact abs_le.mpr ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    · push Not at h1
      have hmem0 : greatCircleSphereMap (θ 0) ∈ D := ⟨(0 : Fin 3), rfl⟩
      refine (Metric.infDist_le_dist_of_mem hmem0).trans ?_
      have hθ0 : θ 0 = 0 := rfl
      rw [hθ0, dist_greatCircleSphereMap]
      have harg : t - 0 = 2 * Real.pi - (2 * Real.pi - t) := by ring
      rw [harg, Real.cos_two_pi_sub, Real.arccos_cos (by linarith) (by linarith)]
      linarith
  have hdense : IsEpsDense greatCircleSphereMap D (4 * Real.pi / 5) := by
    refine IsEpsDense.intro ?_ ?_
    · rintro _ ⟨j, rfl⟩; exact ⟨θ j, rfl⟩
    · exact (ciSup_le hbound).trans_lt (by linarith [Real.pi_pos])
  exact ⟨hdense, by linarith [Real.pi_pos], hmid, by rw [hmid]; linarith [Real.pi_pos]⟩

/-! ### Section 7: Practical remarks — subspace and sample-rank lower bounds (lines 335–347) -/

/-- Section 7 (lines 336 & 338): if the image of a circuit `C : P → OrthodromicSphere E` lies
inside a proper subspace `W ⊊ E` of a finite-dimensional real inner product space `E`, then there
exists a normal pole `p ∈ S` orthogonal to `W` with `d_M(p) = π / 2`, hence `α_C ≥ π / 2`. -/
theorem bestApproxError_ge_pi_div_two_of_range_subset_proper_submodule
    {P E : Type*} [Nonempty P] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (C : P → OrthodromicSphere E) (W : Submodule ℝ E)
    (hW : W ≠ ⊤) (hsub : ∀ θ : P, (C θ).val ∈ W) :
    ∃ p : OrthodromicSphere E,
      (∀ w ∈ W, inner ℝ w p.val = 0) ∧
      distToImage C p = Real.pi / 2 ∧
      Real.pi / 2 ≤ bestApproxError C := by
  have : W.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace W
  have hne_bot : Wᗮ ≠ ⊥ := by
    rwa [ne_eq, Submodule.orthogonal_eq_bot_iff]
  rcases Submodule.exists_mem_ne_zero_of_ne_bot hne_bot with ⟨u, huW, hu0⟩
  have hnorm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
  let p : OrthodromicSphere E :=
    ⟨(‖u‖⁻¹ : ℝ) • u, by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le),
      inv_mul_cancel₀ hnorm_pos.ne']⟩
  have hp_orth : ∀ w ∈ W, inner ℝ w p.val = 0 := by
    intro w hw
    have hu_orth : inner ℝ w u = 0 := (Submodule.mem_orthogonal W u).mp huW w hw
    change inner ℝ w ((‖u‖⁻¹ : ℝ) • u) = 0
    rw [real_inner_smul_right, hu_orth, mul_zero]
  have hp_dist : distToImage C p = Real.pi / 2 := by
    refine le_antisymm ?_ ?_
    · obtain ⟨θ₀⟩ := ‹Nonempty P›
      calc distToImage C p ≤ dist p (C θ₀) := distToImage_le C p θ₀
        _ = Real.pi / 2 := by
            rw [dist_comm]
            exact OrthodromicSphere.dist_eq_pi_div_two_of_inner_eq_zero
              (hp_orth _ (hsub θ₀))
    · refine le_distToImage fun θ ↦ ?_
      rw [dist_comm]
      exact (OrthodromicSphere.dist_eq_pi_div_two_of_inner_eq_zero (hp_orth _ (hsub θ))).ge
  exact ⟨p, hp_orth, hp_dist, hp_dist ▸ distToImage_le_bestApproxError
    OrthodromicSphere.isBounded_univ C p⟩

/-- Section 7 (line 338): if `k` sample points on `OrthodromicSphere E` span a subspace of
dimension `< dim_ℝ E`, then `sup_{x ∈ S} inf_{1 ≤ j ≤ k} d(x, C(θ_j)) ≥ π / 2`. -/
theorem sup_infDist_ge_pi_div_two_of_finrank_span_lt
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {k : ℕ} (hk : 0 < k) (samples : Fin k → OrthodromicSphere E)
    (hrk : Module.finrank ℝ (Submodule.span ℝ (Set.range fun i ↦ (samples i).val)) <
      Module.finrank ℝ E) :
    Real.pi / 2 ≤ ⨆ x : OrthodromicSphere E, Metric.infDist x (Set.range samples) := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  set W : Submodule ℝ E := Submodule.span ℝ (Set.range fun i ↦ (samples i).val)
  have hW : W ≠ ⊤ := by
    intro htop
    rw [htop, finrank_top] at hrk
    exact lt_irrefl _ hrk
  rcases bestApproxError_ge_pi_div_two_of_range_subset_proper_submodule samples W hW
    (fun i ↦ Submodule.subset_span ⟨i, rfl⟩) with ⟨_, _, _, hge⟩
  rwa [← bestApproxError_eq_iSup_infDist samples]

/-- Section 7 (line 338): at least `dim_ℝ E` sample points are needed to achieve full rank. -/
theorem card_ge_finrank_of_span_eq_top
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {k : ℕ} (samples : Fin k → OrthodromicSphere E)
    (hfull : Submodule.span ℝ (Set.range fun i ↦ (samples i).val) = ⊤) :
    Module.finrank ℝ E ≤ k := by
  classical
  set S : Finset E := Finset.univ.image (fun i ↦ (samples i).val)
  have hS : (S : Set E) = Set.range fun i ↦ (samples i).val := by
    ext x; simp [S]
  have hle : Module.finrank ℝ (Submodule.span ℝ (S : Set E)) ≤ S.card := by
    simpa using finrank_span_le_card (R := ℝ) (S : Set E)
  have hcard : S.card ≤ k := by
    calc S.card ≤ (Finset.univ : Finset (Fin k)).card :=
          Finset.card_image_le (f := fun i : Fin k ↦ (samples i).val)
      _ = k := by simp
  rw [hS, hfull, finrank_top] at hle
  omega

/-- Section 7 (lines 340–346): recall of global-phase augmentation (Eq. (28)) and `[0, 4π]`
periodicity of involutive rotation gates `R_G(θ) = exp(-i (θ/2) G)`. -/
theorem section7_phase_and_periodicity_summary {Q : ℕ} (U U_init : unitaryGroup (Fin Q → Bool) ℂ)
    (q : Fin Q) (φ : ℝ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : Matrix ι ι ℂ} (hG2 : G * G = 1) (θ : ℝ) :
    phaseAugmentedCircuit U U_init q φ =
        Complex.exp (-(Complex.I * ((φ / 2 : ℝ) : ℂ))) •
          unitaryEquiv U (unitaryEquiv U_init (zeroState Q)) ∧
      rotGateMat G (θ + 2 * Real.pi) = -rotGateMat G θ ∧
      rotGateMat G (θ + 4 * Real.pi) = rotGateMat G θ :=
  ⟨phaseAugmentedCircuit_eq U U_init q φ,
    rotGateMat_add_two_pi hG2 θ,
    rotGateMat_add_four_pi hG2 θ⟩

end Papers.arxiv_2107_07378

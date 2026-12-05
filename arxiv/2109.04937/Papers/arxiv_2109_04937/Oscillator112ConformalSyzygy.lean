module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jose F. Carinena, Manuel F. Ranada, Mariano
   Santander, "Superintegrability of 3-dimensional Hamiltonian systems with conformally
   Euclidean metrics. Oscillator-related and Kepler-related systems", arXiv:2109.04937v1,
   https://arxiv.org/abs/2109.04937. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_04937.Oscillator112Conformal

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.LinearAlgebra.Matrix.Determinant.Misc
import Mathlib.Order.Interval.Set.Infinite
import Papers.arxiv_2109_04937.Oscillator112EuclideanSuperint
import TauCeti.Geometry.Manifold.DifferentialForm.Opens

/-!
# Integrability and Functional Dependence of `K_{5λ}` for the Conformal 1:1:2 Oscillator

Formalization under standard Lean axioms of the Liouville complete integrability and functional
dependence of $K_{5\lambda}$ from Section 3.2 of J. F. Cariñena, M. F. Rañada, and M. Santander,
*Superintegrability of 3-dimensional Hamiltonian systems with conformally Euclidean metrics.
Oscillator-related and Kepler-related systems* (`arXiv:2109.04937v1`):

- Functional independence $dK_{1\lambda} \wedge dK_{2\lambda} \wedge dK_{3\lambda} \neq 0$ and
  complete Liouville integrability of $(K_{1\lambda}, K_{2\lambda}, K_{3\lambda})$ on
  `anisoPhaseDomain lam`.
- Exact algebraic syzygy expressing $(k_{5,\lambda,\mathrm{raw}})^2$ as a polynomial in
  $(K_{1\lambda}, K_{2\lambda}, K_{3\lambda}, K_4)$, density of
  $\{k_{5,\lambda,\mathrm{raw}} \neq 0\}$, and the exterior identity
  $dK_{1\lambda} \wedge dK_{2\lambda} \wedge dK_{3\lambda} \wedge dK_4 \wedge dK_{5\lambda} = 0$
  everywhere on `anisoPhaseDomain lam`.

## Main declarations

- **Complete integrability of `(K_{1λ}, K_{2λ}, K_{3λ})`**: `wedge_k123Lam_ne_zero`,
  `dense_setOf_isRegularPoint_k123Lam`, `isIntegrableSystem_k123Lam`.
- **Syzygy & functional dependence of `K_{5λ}`**: `k5RawLam_eq_reduced`, `k5RawLam_sq_syzygy`,
  `dense_k5RawLam_ne_zero`, `wedge_k1234_k5RawLam_eq_zero`, `wedge_k1234_k5Lam_eq_zero`.
-/

public section

open Filter Function Module Set TopologicalSpace
open scoped ContDiff Manifold RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2109_04937

/-! ### 1. Complete Liouville Integrability of `(K_{1λ}, K_{2λ}, K_{3λ})` -/

section IntegrableK123Lam

private lemma coprod_innerSL_p3 (a b : E3) (col : Fin 3) :
    ((innerSL ℝ a).coprod (innerSL ℝ b)) (0, e3 col) = b col := by simp

private lemma exists_det_ne_zero_k123Lam (lam k₁ k₂ k₃ k₄ : ℝ) :
    let s : ℝ := (|lam| + 7)⁻¹
    let zt : Phase3 := (!₂[s, s, s], !₂[1, 1, 1])
    zt ∈ anisoOctant lam (fun _ ↦ true) ∧
      Matrix.det (fun r col : Fin 3 ↦ fderiv ℝ (k123Lam lam k₁ k₂ k₃ k₄) zt (0, e3 col) r) ≠ 0 := by
  intro s zt
  have hs_pos : 0 < s := inv_pos.2 (by positivity)
  have hF : anisoF zt.1 = 6 * s ^ 2 := by simp [anisoF_def, zt]; ring
  have hD_pos : 0 < anisoDenom lam zt.1 := by
    rw [anisoDenom_def, hF]
    have h1 : lam * (6 * s ^ 2) ≤ |lam| * (6 * s ^ 2) :=
      mul_le_mul_of_nonneg_right (le_abs_self lam) (by positivity)
    have hden_pos : 0 < |lam| + 7 := by positivity
    have h2 : |lam| * (6 * s ^ 2) < 1 := by
      have hsq : 0 < (|lam| + 7) ^ 2 := sq_pos_of_pos hden_pos
      have hrew : |lam| * (6 * s ^ 2) = (6 * |lam|) * ((|lam| + 7) ^ 2)⁻¹ := by
        simp only [s, inv_pow]; ring
      rw [hrew, mul_inv_lt_iff₀ hsq]
      nlinarith [abs_nonneg lam]
    linarith
  have hzt_oct : zt ∈ anisoOctant lam (fun _ ↦ true) := by
    rw [mem_anisoOctant_iff]; refine ⟨fun i ↦ ?_, hD_pos⟩; fin_cases i <;> simpa [zt] using hs_pos
  have hzt_dom : zt ∈ anisoPhaseDomain lam := anisoOctant_subset_anisoPhaseDomain lam _ hzt_oct
  have h0 : (fun y ↦ k123Lam lam k₁ k₂ k₃ k₄ y 0) = k1Lam lam k₁ k₂ k₃ k₄ :=
    funext fun y ↦ by simp [k123Lam_def]
  have h1 : (fun y ↦ k123Lam lam k₁ k₂ k₃ k₄ y 1) = k2Lam lam k₁ k₂ k₃ k₄ :=
    funext fun y ↦ by simp [k123Lam_def]
  have h2 : (fun y ↦ k123Lam lam k₁ k₂ k₃ k₄ y 2) = k3Lam lam k₁ k₂ k₃ k₄ :=
    funext fun y ↦ by simp [k123Lam_def]
  have hdiff : ∀ r : Fin 3,
      DifferentiableAt ℝ (fun y ↦ k123Lam lam k₁ k₂ k₃ k₄ y r) zt := fun r ↦ by
    fin_cases r
    · exact h0 ▸ (hasFDerivAt_k1Lam lam k₁ k₂ k₃ k₄ hzt_dom).differentiableAt
    · exact h1 ▸ (hasFDerivAt_k2Lam lam k₁ k₂ k₃ k₄ hzt_dom).differentiableAt
    · exact h2 ▸ (hasFDerivAt_k3Lam lam k₁ k₂ k₃ k₄ hzt_dom).differentiableAt
  let a : ℝ := 2 * lam * s ^ 2 * anisoMu lam zt.1
  have hmat : (fun r col : Fin 3 ↦ fderiv ℝ (k123Lam lam k₁ k₂ k₃ k₄) zt (0, e3 col) r) =
      !![2 + a, a, a; a, 2 + a, a; 4 * a, 4 * a, 2 + 4 * a] := by
    ext r col; rw [fderiv_pi hdiff, ContinuousLinearMap.pi_apply]
    fin_cases r
    · change fderiv ℝ (fun y ↦ k123Lam lam k₁ k₂ k₃ k₄ y 0) zt (0, e3 col) = _
      rw [h0, (hasFDerivAt_k1Lam lam k₁ k₂ k₃ k₄ hzt_dom).fderiv, coprod_innerSL_p3]
      fin_cases col <;> simp [zt, a]
    · change fderiv ℝ (fun y ↦ k123Lam lam k₁ k₂ k₃ k₄ y 1) zt (0, e3 col) = _
      rw [h1, (hasFDerivAt_k2Lam lam k₁ k₂ k₃ k₄ hzt_dom).fderiv, coprod_innerSL_p3]
      fin_cases col <;> simp [zt, a]
    · change fderiv ℝ (fun y ↦ k123Lam lam k₁ k₂ k₃ k₄ y 2) zt (0, e3 col) = _
      rw [h2, (hasFDerivAt_k3Lam lam k₁ k₂ k₃ k₄ hzt_dom).fderiv, coprod_innerSL_p3]
      fin_cases col <;> simp [zt, a] <;> ring
  have hdet_a : (!![2 + a, a, a; a, 2 + a, a; 4 * a, 4 * a, 2 + 4 * a] :
      Matrix (Fin 3) (Fin 3) ℝ).det = 8 + 24 * a := by
    simp [Matrix.det_fin_three]; ring
  have hdet_eq : 8 + 24 * a = 8 / anisoDenom lam zt.1 := by
    have hD_ne : anisoDenom lam zt.1 ≠ 0 := hD_pos.ne'
    have hD_eq : anisoDenom lam zt.1 = 1 - 6 * lam * s ^ 2 := by rw [anisoDenom_def, hF]; ring
    simp only [a, anisoMu_def]; field_simp [hD_ne]; rw [hD_eq]; ring
  exact ⟨hzt_oct, by rw [hmat, hdet_a, hdet_eq]; exact div_ne_zero (by norm_num) hD_pos.ne'⟩

/-- Functional independence `dK_{1λ} ∧ dK_{2λ} ∧ dK_{3λ} ≠ 0` on `anisoPhaseDomain lam`
(`main.tex:686`). -/
theorem wedge_k123Lam_ne_zero (lam k₁ k₂ k₃ k₄ : ℝ) :
    Dynamics.wedgeOneForms (I := 𝓘(ℝ, Phase3)) (M := anisoPhaseDomain lam) 3
      (fun i : Fin 3 ↦ TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction 𝓘(ℝ, Phase3)
        (fun u : anisoPhaseDomain lam ↦ k123LamOn lam k₁ k₂ k₃ k₄ u i))) ≠ 0 := by
  obtain ⟨hzt_oct, hdet⟩ := exists_det_ne_zero_k123Lam lam k₁ k₂ k₃ k₄
  let s : ℝ := (|lam| + 7)⁻¹
  let zt : anisoPhaseDomain lam :=
    ⟨(!₂[s, s, s], !₂[1, 1, 1]), anisoOctant_subset_anisoPhaseDomain lam _ hzt_oct⟩
  have hdiff : DifferentiableAt ℝ (k123Lam lam k₁ k₂ k₃ k₄) zt.1 := by
    refine differentiableAt_pi.2 fun r ↦ ?_
    fin_cases r
    · exact (funext fun y ↦ by simp [k123Lam_def] :
        (fun y ↦ k123Lam lam k₁ k₂ k₃ k₄ y 0) = k1Lam lam k₁ k₂ k₃ k₄) ▸
        (hasFDerivAt_k1Lam lam k₁ k₂ k₃ k₄ zt.2).differentiableAt
    · exact (funext fun y ↦ by simp [k123Lam_def] :
        (fun y ↦ k123Lam lam k₁ k₂ k₃ k₄ y 1) = k2Lam lam k₁ k₂ k₃ k₄) ▸
        (hasFDerivAt_k2Lam lam k₁ k₂ k₃ k₄ zt.2).differentiableAt
    · exact (funext fun y ↦ by simp [k123Lam_def] :
        (fun y ↦ k123Lam lam k₁ k₂ k₃ k₄ y 2) = k3Lam lam k₁ k₂ k₃ k₄) ▸
        (hasFDerivAt_k3Lam lam k₁ k₂ k₃ k₄ zt.2).differentiableAt
  intro h0
  simp_rw [k123LamOn_apply] at h0
  exact wedgeOneForms_ne_zero_of_exists_det_ne_zero zt (fun j ↦ (0, e3 j)) hdiff hdet
    (congrFun h0 zt)

/-- Dense regular locus of `(K_{1λ}, K_{2λ}, K_{3λ})` on `anisoPhaseDomain lam`. -/
theorem dense_setOf_isRegularPoint_k123Lam (lam k₁ k₂ k₃ k₄ : ℝ) :
    Dense {u : anisoPhaseDomain lam | TauCeti.IsRegularPoint 𝓘(ℝ, Phase3) 𝓘(ℝ, Fin 3 → ℝ)
      (k123LamOn lam k₁ k₂ k₃ k₄) u} := by
  have hcd : ContDiffOn ℝ ω (k123Lam lam k₁ k₂ k₃ k₄) (anisoPhaseDomain lam) := by
    refine contDiffOn_pi.2 fun i ↦ ?_
    fin_cases i
    · exact (funext fun y ↦ by simp [k123Lam_def] :
        (fun y ↦ k123Lam lam k₁ k₂ k₃ k₄ y 0) = k1Lam lam k₁ k₂ k₃ k₄) ▸
        contDiffOn_k1Lam lam k₁ k₂ k₃ k₄
    · exact (funext fun y ↦ by simp [k123Lam_def] :
        (fun y ↦ k123Lam lam k₁ k₂ k₃ k₄ y 1) = k2Lam lam k₁ k₂ k₃ k₄) ▸
        contDiffOn_k2Lam lam k₁ k₂ k₃ k₄
    · exact (funext fun y ↦ by simp [k123Lam_def] :
        (fun y ↦ k123Lam lam k₁ k₂ k₃ k₄ y 2) = k3Lam lam k₁ k₂ k₃ k₄) ▸
        contDiffOn_k3Lam lam k₁ k₂ k₃ k₄
  let w : Fin 3 → Phase3 := fun j ↦ (0, e3 j)
  refine Dynamics.dense_setOf_isRegularPoint_of_analytic (anisoPhaseDomain lam)
    (k123Lam lam k₁ k₂ k₃ k₄) hcd (k123LamOn lam k₁ k₂ k₃ k₄)
    (fun _ ↦ funext fun _ ↦ k123LamOn_apply lam k₁ k₂ k₃ k₄ _ _) w
    (anisoOctant lam) (isOpen_anisoOctant lam) (isPreconnected_anisoOctant lam)
    (anisoOctant_subset_anisoPhaseDomain lam) (anisoPhaseDomain_subset_iUnion lam) ?_
  obtain ⟨hzt_oct, hdet⟩ := exists_det_ne_zero_k123Lam lam k₁ k₂ k₃ k₄
  have hdet_all := signReflect_fderiv_det_ne_zero (P := fun q ↦ 0 < anisoDenom lam q)
    (k123Lam lam k₁ k₂ k₃ k₄) hcd
    (fun b ↦ by rw [← anisoOctant_def]; exact anisoOctant_subset_anisoPhaseDomain lam b)
    (fun b z hz ↦ by simpa [anisoDenom_signReflect] using (mem_octantPhaseSet_iff.1 hz).2)
    (fun _ _ ↦ 1) (fun _ _ ↦ one_ne_zero)
    (fun b u r ↦ by rw [one_mul, k123Lam_signReflect])
    w (fun b col ↦ signCoord b col) (fun b col ↦ signReflect_snd_e3 b col)
    (fun b col ↦ signCoord_ne_zero b col)
    (by rw [← anisoOctant_def]; exact hzt_oct) hdet
  exact fun b ↦ by rw [anisoOctant_def]; exact hdet_all b

/-- `(K_{1λ}, K_{2λ}, K_{3λ})` forms a completely integrable system on `anisoPhaseDomain lam`. -/
theorem isIntegrableSystem_k123Lam (lam k₁ k₂ k₃ k₄ : ℝ) :
    (Dynamics.stdSymplecticFormOn E3 (anisoPhaseDomain lam)).IsIntegrableSystem
      (k123LamOn lam k₁ k₂ k₃ k₄) where
  contMDiff := by
    refine contMDiff_pi_module_iff.2 fun i ↦ ?_
    fin_cases i
    · exact (funext fun y : anisoPhaseDomain lam ↦ by
        simp [k123LamOn_apply, k123Lam_def] :
        (fun y : anisoPhaseDomain lam ↦ k123LamOn lam k₁ k₂ k₃ k₄ y 0) =
          fun y ↦ k1Lam lam k₁ k₂ k₃ k₄ y.1) ▸
        contMDiff_on_open (contDiffOn_k1Lam lam k₁ k₂ k₃ k₄)
    · exact (funext fun y : anisoPhaseDomain lam ↦ by
        simp [k123LamOn_apply, k123Lam_def] :
        (fun y : anisoPhaseDomain lam ↦ k123LamOn lam k₁ k₂ k₃ k₄ y 1) =
          fun y ↦ k2Lam lam k₁ k₂ k₃ k₄ y.1) ▸
        contMDiff_on_open (contDiffOn_k2Lam lam k₁ k₂ k₃ k₄)
    · exact (funext fun y : anisoPhaseDomain lam ↦ by
        simp [k123LamOn_apply, k123Lam_def] :
        (fun y : anisoPhaseDomain lam ↦ k123LamOn lam k₁ k₂ k₃ k₄ y 2) =
          fun y ↦ k3Lam lam k₁ k₂ k₃ k₄ y.1) ▸
        contMDiff_on_open (contDiffOn_k3Lam lam k₁ k₂ k₃ k₄)
  poissonBracket_eq_zero := poissonBracket_k123Lam lam k₁ k₂ k₃ k₄
  dense_setOf_isRegularPoint := dense_setOf_isRegularPoint_k123Lam lam k₁ k₂ k₃ k₄
  two_mul_card_eq_finrank := by simp

end IntegrableK123Lam

/-! ### 2. Exact Algebraic Syzygy and Functional Dependence of `K_{5λ}` -/

section FunctionalDependenceK5Lam

/-- Cancellation of `(z, p_z)` in `k5RawLam` whenever `z ≠ 0`:
`k5RawLam = 4 (k₁ + λ H_μ) x y (x p_y - y p_x) - y p_y K_{1λ} + x p_x K_{2λ}`. -/
theorem k5RawLam_eq_reduced (lam k₁ k₂ k₃ k₄ : ℝ) {u : Phase3} (hz : u.1 2 ≠ 0) :
    k5RawLam lam k₁ k₂ k₃ k₄ u =
      4 * (k₁ + lam * ham112Mu lam k₁ k₂ k₃ k₄ u) * u.1 0 * u.1 1 *
          (u.1 0 * u.2 1 - u.1 1 * u.2 0) -
        u.1 1 * u.2 1 * k1Lam lam k₁ k₂ k₃ k₄ u +
        u.1 0 * u.2 0 * k2Lam lam k₁ k₂ k₃ k₄ u := by
  simp only [k5RawLam_def, kRL1Mu_def, kRL2Mu_def, k1Lam_def, k2Lam_def, kRL1_def, kRL2_def,
    k1Euc_def, k2Euc_def]
  field_simp [hz]; ring

/-- Exact polynomial syzygy relating `k5RawLam²` to `(K_{1λ}, K_{2λ}, K_{3λ}, K₄)` on
`anisoPhaseDomain lam`:
`(k5RawLam)² = K_{1λ} K_{2λ} K₄ - 2 k₃ K_{1λ}² - 2 k₂ K_{2λ}²`
`- (2 k₁ + λ (K_{1λ} + K_{2λ} + K_{3λ})) (K₄² - 16 k₂ k₃)`. -/
theorem k5RawLam_sq_syzygy (lam k₁ k₂ k₃ k₄ : ℝ) {u : Phase3} (hu : u ∈ anisoPhaseDomain lam) :
    k5RawLam lam k₁ k₂ k₃ k₄ u ^ 2 =
      k1Lam lam k₁ k₂ k₃ k₄ u * k2Lam lam k₁ k₂ k₃ k₄ u * k4Aniso k₂ k₃ u -
        2 * k₃ * k1Lam lam k₁ k₂ k₃ k₄ u ^ 2 - 2 * k₂ * k2Lam lam k₁ k₂ k₃ k₄ u ^ 2 -
        (2 * k₁ + lam * (k1Lam lam k₁ k₂ k₃ k₄ u + k2Lam lam k₁ k₂ k₃ k₄ u +
          k3Lam lam k₁ k₂ k₃ k₄ u)) * (k4Aniso k₂ k₃ u ^ 2 - 16 * k₂ * k₃) := by
  have hx := anisoPhaseDomain_coord_ne_zero hu 0
  have hy := anisoPhaseDomain_coord_ne_zero hu 1
  have hz := anisoPhaseDomain_coord_ne_zero hu 2
  have hD := anisoPhaseDomain_denom_ne_zero hu
  rw [k5RawLam_eq_reduced lam k₁ k₂ k₃ k₄ hz, k1Lam_add_k2Lam_add_k3Lam lam k₁ k₂ k₃ k₄ hD]
  simp only [k1Lam_def, k2Lam_def, k1Euc_def, k2Euc_def, k4Aniso_def, kj3_def]
  field_simp [hx, hy]; ring

/-- The locus `{u ∈ anisoPhaseDomain lam | k5RawLam u ≠ 0}` is dense in `anisoPhaseDomain lam`. -/
theorem dense_k5RawLam_ne_zero (lam k₁ k₂ k₃ k₄ : ℝ) :
    Dense {u : anisoPhaseDomain lam | k5RawLam lam k₁ k₂ k₃ k₄ u.1 ≠ 0} := by
  rw [Metric.dense_iff]
  intro u ε hε
  let q := u.1.1; let p := u.1.2
  have hx : q 0 ≠ 0 := anisoPhaseDomain_coord_ne_zero u.2 0
  have hy : q 1 ≠ 0 := anisoPhaseDomain_coord_ne_zero u.2 1
  have hz : q 2 ≠ 0 := anisoPhaseDomain_coord_ne_zero u.2 2
  have hD : anisoDenom lam q ≠ 0 := anisoPhaseDomain_denom_ne_zero u.2
  by_cases hlam : lam = 0
  · subst hlam
    have hEq : ∀ y : Phase3, k5RawLam 0 k₁ k₂ k₃ k₄ y = k5RawEuc k₁ k₂ k₃ y := fun y ↦ by
      simp [k5RawLam_def, kRL1Mu_def, kRL2Mu_def, k5RawEuc_def]
    let uE : octantPhaseDomain := ⟨u.1, anisoPhaseDomain_subset_octantPhaseDomain 0 u.2⟩
    have hmem := Metric.dense_iff.1 (dense_k5RawEuc_ne_zero k₁ k₂ k₃) uE ε hε
    obtain ⟨y, hy_dist, hy_ne⟩ := hmem
    refine ⟨⟨y.1, (mem_anisoPhaseDomain_iff 0 y.1).2
      ⟨octantPhaseDomain_coord_ne_zero y.2 0, octantPhaseDomain_coord_ne_zero y.2 1,
        octantPhaseDomain_coord_ne_zero y.2 2, by simp⟩⟩, hy_dist, ?_⟩
    simpa [hEq] using hy_ne
  · let v : E3 := !₂[q 0, 0, 0]
    let D : ℝ := anisoDenom lam q
    let A0 : ℝ := 2 * lam * hamK234 k₁ k₂ k₃ k₄ u.1 + 2 * D * k₁
    let B0 : ℝ := D * k1Euc k₁ k₂ u.1 + 2 * lam * q 0 ^ 2 * hamK234 k₁ k₂ k₃ k₄ u.1
    let C0 : ℝ := D * k2Euc k₁ k₃ u.1 + 2 * lam * q 1 ^ 2 * hamK234 k₁ k₂ k₃ k₄ u.1
    let pA : Polynomial ℝ :=
      Polynomial.C A0 + Polynomial.C (2 * lam * p 0 * q 0) * Polynomial.X +
        Polynomial.C (lam * q 0 ^ 2) * Polynomial.X ^ 2
    let pB : Polynomial ℝ :=
      Polynomial.C B0 + Polynomial.C (2 * (D + lam * q 0 ^ 2) * p 0 * q 0) * Polynomial.X +
        Polynomial.C ((D + lam * q 0 ^ 2) * q 0 ^ 2) * Polynomial.X ^ 2
    let pC : Polynomial ℝ :=
      Polynomial.C C0 + Polynomial.C (2 * lam * q 1 ^ 2 * p 0 * q 0) * Polynomial.X +
        Polynomial.C (lam * q 1 ^ 2 * q 0 ^ 2) * Polynomial.X ^ 2
    let pL : Polynomial ℝ :=
      Polynomial.C (q 0 * p 1 - q 1 * p 0) - Polynomial.C (q 1 * q 0) * Polynomial.X
    let pXpx : Polynomial ℝ := Polynomial.C (q 0 * p 0) + Polynomial.C (q 0 ^ 2) * Polynomial.X
    let P : Polynomial ℝ :=
      Polynomial.C (2 * q 0 * q 1) * pA * pL - Polynomial.C (q 1 * p 1) * pB + pXpx * pC
    have hP_ne : P ≠ 0 := by
      intro h0
      have hc3 : P.coeff 3 = -(lam * q 0 ^ 4 * q 1 ^ 2) := by
        have hP_exp : P =
            Polynomial.C (2 * q 0 * q 1 * A0 * (q 0 * p 1 - q 1 * p 0) - q 1 * p 1 * B0 +
              q 0 * p 0 * C0) +
            Polynomial.C (2 * q 0 * q 1 * (2 * lam * p 0 * q 0 * (q 0 * p 1 - q 1 * p 0) -
                A0 * (q 1 * q 0)) - q 1 * p 1 * (2 * (D + lam * q 0 ^ 2) * p 0 * q 0) +
              (q 0 * p 0 * (2 * lam * q 1 ^ 2 * p 0 * q 0) + q 0 ^ 2 * C0)) * Polynomial.X +
            Polynomial.C (2 * q 0 * q 1 * (lam * q 0 ^ 2 * (q 0 * p 1 - q 1 * p 0) -
                2 * lam * p 0 * q 0 * (q 1 * q 0)) - q 1 * p 1 * ((D + lam * q 0 ^ 2) * q 0 ^ 2) +
              (q 0 * p 0 * (lam * q 1 ^ 2 * q 0 ^ 2) +
                q 0 ^ 2 * (2 * lam * q 1 ^ 2 * p 0 * q 0))) * Polynomial.X ^ 2 +
            Polynomial.C (-(lam * q 0 ^ 4 * q 1 ^ 2)) * Polynomial.X ^ 3 := by
          simp only [P, pA, pB, pC, pL, pXpx, map_add, map_sub, map_mul, map_neg, map_pow,
            map_ofNat]; ring
        rw [hP_exp]
        simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X,
          Polynomial.coeff_C_mul_X_pow]
        norm_num
      have hzero : P.coeff 3 = 0 := by rw [h0, Polynomial.coeff_zero]
      rw [hc3] at hzero
      exact absurd (neg_eq_zero.1 hzero)
        (mul_ne_zero (mul_ne_zero hlam (pow_ne_zero 4 hx)) (pow_ne_zero 2 hy))
    have hδ_pos : 0 < ε / (‖v‖ + 1) := div_pos hε (by positivity)
    obtain ⟨s, hs_mem, hs_not⟩ :=
      (Set.Ioo_infinite hδ_pos).exists_notMem_finset P.roots.toFinset
    have hs_eval : Polynomial.eval s P ≠ 0 :=
      (Polynomial.mem_roots hP_ne).not.1 (by simpa using hs_not)
    let y : anisoPhaseDomain lam := ⟨(q, p + s • v), (mem_anisoPhaseDomain_iff lam _).2
      ((mem_anisoPhaseDomain_iff lam u.1).1 u.2)⟩
    refine ⟨y, ?_, ?_⟩
    · change dist y.1 u.1 < ε
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_eq_norm, add_sub_cancel_left,
        norm_smul, Real.norm_of_nonneg hs_mem.1.le]
      have hlt : s * ‖v‖ < (ε / (‖v‖ + 1)) * (‖v‖ + 1) := by
        nlinarith [hs_mem.1, hs_mem.2, norm_nonneg v]
      rwa [div_mul_cancel₀ ε (by positivity)] at hlt
    · have hval : D * k5RawLam lam k₁ k₂ k₃ k₄ y.1 = Polynomial.eval s P := by
        rw [k5RawLam_eq_reduced lam k₁ k₂ k₃ k₄ (u := y.1) hz]
        have hH : hamK234 k₁ k₂ k₃ k₄ y.1 =
            hamK234 k₁ k₂ k₃ k₄ u.1 + s * p 0 * q 0 + (1 / 2 : ℝ) * s ^ 2 * q 0 ^ 2 := by
          simp only [y, v, hamK234_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
            Matrix.head_cons, q, p]; ring
        have hK1 : k1Euc k₁ k₂ y.1 =
            k1Euc k₁ k₂ u.1 + 2 * s * p 0 * q 0 + s ^ 2 * q 0 ^ 2 := by
          simp only [y, v, k1Euc_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            Matrix.cons_val_zero, q, p]; ring
        have hK2 : k2Euc k₁ k₃ y.1 = k2Euc k₁ k₃ u.1 := by
          simp only [y, v, k2Euc_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            Matrix.cons_val_one, Matrix.cons_val_zero, q, p]; ring
        simp only [k1Lam_def, k2Lam_def, ham112Mu_eq_mul_hamK234, anisoMu_def, hH, hK1, hK2]
        simp only [P, pA, pB, pC, pL, pXpx, A0, B0, C0, D, y, v,
          Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X, Polynomial.eval_pow, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          Matrix.cons_val_zero, Matrix.cons_val_one, q, p]
        have hD' : anisoDenom lam u.1.1 ≠ 0 := hD
        field_simp [hD']; ring
      intro hk0
      rw [hk0, mul_zero] at hval
      exact hs_eval hval.symm

private lemma continuous_finset_sum_conf {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_finset_prod_conf {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Functional dependence `dK_{1λ} ∧ dK_{2λ} ∧ dK_{3λ} ∧ dK₄ ∧ d(k5RawLam) = 0` everywhere on
`anisoPhaseDomain lam`. -/
theorem wedge_k1234_k5RawLam_eq_zero (lam k₁ k₂ k₃ k₄ : ℝ) (u : anisoPhaseDomain lam) :
    Dynamics.wedgeOneForms (I := 𝓘(ℝ, Phase3)) (M := anisoPhaseDomain lam) 5
      (fun i : Fin 5 ↦ TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction 𝓘(ℝ, Phase3)
        (fun y : anisoPhaseDomain lam ↦
          ![k1Lam lam k₁ k₂ k₃ k₄ y.1, k2Lam lam k₁ k₂ k₃ k₄ y.1, k3Lam lam k₁ k₂ k₃ k₄ y.1,
            k4Aniso k₂ k₃ y.1, k5RawLam lam k₁ k₂ k₃ k₄ y.1] i))) u = 0 := by
  let F₀ : Phase3 → Fin 5 → ℝ := fun y i ↦
    ![k1Lam lam k₁ k₂ k₃ k₄ y, k2Lam lam k₁ k₂ k₃ k₄ y, k3Lam lam k₁ k₂ k₃ k₄ y,
      k4Aniso k₂ k₃ y, k5RawLam lam k₁ k₂ k₃ k₄ y] i
  have hF₀_cd : ContDiffOn ℝ ω F₀ (anisoPhaseDomain lam) := by
    refine contDiffOn_pi.2 fun i ↦ ?_
    fin_cases i
    · exact contDiffOn_k1Lam lam k₁ k₂ k₃ k₄
    · exact contDiffOn_k2Lam lam k₁ k₂ k₃ k₄
    · exact contDiffOn_k3Lam lam k₁ k₂ k₃ k₄
    · exact (contDiffOn_k4Aniso k₂ k₃).mono (anisoPhaseDomain_subset_octantPhaseDomain lam)
    · exact contDiffOn_k5RawLam lam k₁ k₂ k₃ k₄
  have hdiff : ∀ y ∈ anisoPhaseDomain lam, ∀ i : Fin 5,
      DifferentiableAt ℝ (fun x ↦ F₀ x i) y := fun y hy i ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) i).differentiableAt.comp y
      (((hF₀_cd.of_le (le_top : (∞ : WithTop ℕ∞) ≤ ω)).contDiffAt
        ((anisoPhaseDomain lam).isOpen.mem_nhds hy)).differentiableAt (by simp))
  apply DFunLike.coe_injective; funext v
  change (Dynamics.wedgeOneForms (I := 𝓘(ℝ, Phase3)) (M := anisoPhaseDomain lam) 5 _ u) v = 0
  rw [Dynamics.wedgeOneForms_apply_eq_det]
  let w : Fin 5 → Phase3 := fun j ↦
    TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Phase3)) u (v j)
  have hentry : ∀ (y : anisoPhaseDomain lam) (i : Fin 5) (vv : TangentSpace 𝓘(ℝ, Phase3) y),
      TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction 𝓘(ℝ, Phase3)
        (fun x : anisoPhaseDomain lam ↦ F₀ x.1 i)) y ![vv] =
        fderiv ℝ (fun x ↦ F₀ x i) y.1
          (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Phase3)) y vv) := by
    intro y i vv
    rw [TauCeti.mextDeriv_ofFunction_apply]
    have hfun : (fun x : anisoPhaseDomain lam ↦ F₀ x.1 i) = (fun x ↦ F₀ x i) ∘ Subtype.val := rfl
    rw [hfun, mfderiv_comp y (hdiff y.1 y.2 i).mdifferentiableAt
      ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)),
      TauCeti.Manifold.mfderiv_subtype_val, mfderiv_eq_fderiv]; rfl
  change Matrix.det (fun i j : Fin 5 ↦
    TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction 𝓘(ℝ, Phase3)
      (fun x : anisoPhaseDomain lam ↦ F₀ x.1 i)) u ![v j]) = 0
  simp_rw [hentry u]
  let g : anisoPhaseDomain lam → ℝ :=
    fun y ↦ Matrix.det (fun i j : Fin 5 ↦ fderiv ℝ (fun x ↦ F₀ x i) y.1 (w j))
  change g u = 0
  have hg_cont : Continuous g := by
    have hfd_cont : ContinuousOn (fderiv ℝ F₀) (anisoPhaseDomain lam) :=
      (hF₀_cd.fderiv_of_isOpen (anisoPhaseDomain lam).isOpen (m := 0) (by simp)).continuousOn
    have hent_cont : ∀ i j : Fin 5,
        Continuous (fun y : anisoPhaseDomain lam ↦ fderiv ℝ (fun x ↦ F₀ x i) y.1 (w j)) := by
      intro i j
      have hcomp : Continuous (fun y : anisoPhaseDomain lam ↦ fderiv ℝ F₀ y.1 (w j) i) := by
        let L : (Phase3 →L[ℝ] (Fin 5 → ℝ)) →L[ℝ] ℝ :=
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) i).comp
            (ContinuousLinearMap.apply ℝ (Fin 5 → ℝ) (w j))
        exact L.continuous.comp (hfd_cont.comp_continuous continuous_subtype_val fun y ↦ y.2)
      refine hcomp.congr fun y ↦ ?_
      rw [fderiv_pi (hdiff y.1 y.2), ContinuousLinearMap.pi_apply]
    have hg_eq : g = fun y ↦ ∑ σ : Equiv.Perm (Fin 5),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin 5, fderiv ℝ (fun x ↦ F₀ x (σ i)) y.1 (w i) := by
      ext y; exact Matrix.det_apply' (Matrix.of fun i j ↦ fderiv ℝ (fun x ↦ F₀ x i) y.1 (w j))
    rw [hg_eq]
    exact continuous_finset_sum_conf Finset.univ _ fun σ _ ↦
      continuous_const.mul (continuous_finset_prod_conf Finset.univ _ fun i _ ↦ hent_cont (σ i) i)
  have hg_zero_dense : ∀ y : anisoPhaseDomain lam, k5RawLam lam k₁ k₂ k₃ k₄ y.1 ≠ 0 → g y = 0 := by
    intro y hy5
    have hsyz_ev : (fun x : Phase3 ↦ k5RawLam lam k₁ k₂ k₃ k₄ x ^ 2) =ᶠ[𝓝 y.1]
        (fun x : Phase3 ↦
          k1Lam lam k₁ k₂ k₃ k₄ x * k2Lam lam k₁ k₂ k₃ k₄ x * k4Aniso k₂ k₃ x -
            2 * k₃ * k1Lam lam k₁ k₂ k₃ k₄ x ^ 2 - 2 * k₂ * k2Lam lam k₁ k₂ k₃ k₄ x ^ 2 -
            (2 * k₁ + lam * (k1Lam lam k₁ k₂ k₃ k₄ x + k2Lam lam k₁ k₂ k₃ k₄ x +
              k3Lam lam k₁ k₂ k₃ k₄ x)) * (k4Aniso k₂ k₃ x ^ 2 - 16 * k₂ * k₃)) := by
      filter_upwards [(anisoPhaseDomain lam).isOpen.mem_nhds y.2] with x hx
      exact k5RawLam_sq_syzygy lam k₁ k₂ k₃ k₄ hx
    have hd0 : DifferentiableAt ℝ (k1Lam lam k₁ k₂ k₃ k₄) y.1 := hdiff y.1 y.2 0
    have hd1 : DifferentiableAt ℝ (k2Lam lam k₁ k₂ k₃ k₄) y.1 := hdiff y.1 y.2 1
    have hd2 : DifferentiableAt ℝ (k3Lam lam k₁ k₂ k₃ k₄) y.1 := hdiff y.1 y.2 2
    have hd3 : DifferentiableAt ℝ (k4Aniso k₂ k₃) y.1 := hdiff y.1 y.2 3
    have hd4 : DifferentiableAt ℝ (k5RawLam lam k₁ k₂ k₃ k₄) y.1 := hdiff y.1 y.2 4
    have hL : HasFDerivAt (fun x ↦ k5RawLam lam k₁ k₂ k₃ k₄ x ^ 2)
        ((2 * k5RawLam lam k₁ k₂ k₃ k₄ y.1) • fderiv ℝ (k5RawLam lam k₁ k₂ k₃ k₄) y.1) y.1 :=
      (hd4.hasFDerivAt.pow 2).congr_fderiv (ContinuousLinearMap.ext fun ξ ↦ by simp [smul_eq_mul])
    let K1v := k1Lam lam k₁ k₂ k₃ k₄ y.1; let K2v := k2Lam lam k₁ k₂ k₃ k₄ y.1
    let K3v := k3Lam lam k₁ k₂ k₃ k₄ y.1; let K4v := k4Aniso k₂ k₃ y.1
    let a0 : ℝ := K2v * K4v - 4 * k₃ * K1v - lam * (K4v ^ 2 - 16 * k₂ * k₃)
    let a1 : ℝ := K1v * K4v - 4 * k₂ * K2v - lam * (K4v ^ 2 - 16 * k₂ * k₃)
    let a2 : ℝ := -(lam * (K4v ^ 2 - 16 * k₂ * k₃))
    let a3 : ℝ := K1v * K2v - 2 * (2 * k₁ + lam * (K1v + K2v + K3v)) * K4v
    have hR : HasFDerivAt (fun x : Phase3 ↦
        k1Lam lam k₁ k₂ k₃ k₄ x * k2Lam lam k₁ k₂ k₃ k₄ x * k4Aniso k₂ k₃ x -
          2 * k₃ * k1Lam lam k₁ k₂ k₃ k₄ x ^ 2 - 2 * k₂ * k2Lam lam k₁ k₂ k₃ k₄ x ^ 2 -
          (2 * k₁ + lam * (k1Lam lam k₁ k₂ k₃ k₄ x + k2Lam lam k₁ k₂ k₃ k₄ x +
            k3Lam lam k₁ k₂ k₃ k₄ x)) * (k4Aniso k₂ k₃ x ^ 2 - 16 * k₂ * k₃))
        (a0 • fderiv ℝ (k1Lam lam k₁ k₂ k₃ k₄) y.1 + a1 • fderiv ℝ (k2Lam lam k₁ k₂ k₃ k₄) y.1 +
          a2 • fderiv ℝ (k3Lam lam k₁ k₂ k₃ k₄) y.1 + a3 • fderiv ℝ (k4Aniso k₂ k₃) y.1) y.1 := by
      have ht1 := (hd0.hasFDerivAt.mul hd1.hasFDerivAt).mul hd3.hasFDerivAt
      have ht2 := (hd0.hasFDerivAt.pow 2).const_mul (2 * k₃)
      have ht3 := (hd1.hasFDerivAt.pow 2).const_mul (2 * k₂)
      have hfac := ((hd0.hasFDerivAt.add hd1.hasFDerivAt).add hd2.hasFDerivAt).const_mul lam
      have ht4 := (hfac.const_add (2 * k₁)).mul ((hd3.hasFDerivAt.pow 2).sub_const (16 * k₂ * k₃))
      refine (((ht1.sub ht2).sub ht3).sub ht4).congr_fderiv (ContinuousLinearMap.ext fun ξ ↦ ?_)
      simp only [a0, a1, a2, a3, K1v, K2v, K3v, K4v, add_apply, sub_apply, smul_apply,
        Pi.mul_apply, Pi.add_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]; ring
    have heq_fd := (hL.congr_of_eventuallyEq hsyz_ev.symm).unique hR
    let c : Fin 4 → ℝ :=
      ![a0 / (2 * k5RawLam lam k₁ k₂ k₃ k₄ y.1), a1 / (2 * k5RawLam lam k₁ k₂ k₃ k₄ y.1),
        a2 / (2 * k5RawLam lam k₁ k₂ k₃ k₄ y.1), a3 / (2 * k5RawLam lam k₁ k₂ k₃ k₄ y.1)]
    let α : Fin 5 → TauCeti.RoughForm 𝓘(ℝ, Phase3) (anisoPhaseDomain lam) ℝ 1 :=
      fun i ↦ TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction 𝓘(ℝ, Phase3)
        (fun x : anisoPhaseDomain lam ↦ F₀ x.1 i))
    have hα_lin : α (Fin.last 4) y = ∑ i : Fin 4, c i • α i.castSucc y := by
      apply DFunLike.coe_injective; funext vv
      have hvv : vv = ![vv 0] := by ext j; rw [Subsingleton.elim j 0]; rfl
      rw [hvv, Fin.sum_univ_four]
      simp only [α, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
        smul_eq_mul, hentry y]
      let ξ : Phase3 := TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Phase3)) y (vv 0)
      have hpt := DFunLike.congr_fun heq_fd ξ
      simp only [add_apply, smul_apply, smul_eq_mul] at hpt
      have h2ne : 2 * k5RawLam lam k₁ k₂ k₃ k₄ y.1 ≠ 0 := mul_ne_zero two_ne_zero hy5
      change fderiv ℝ (k5RawLam lam k₁ k₂ k₃ k₄) y.1 ξ =
        a0 / (2 * k5RawLam lam k₁ k₂ k₃ k₄ y.1) * fderiv ℝ (k1Lam lam k₁ k₂ k₃ k₄) y.1 ξ +
          a1 / (2 * k5RawLam lam k₁ k₂ k₃ k₄ y.1) * fderiv ℝ (k2Lam lam k₁ k₂ k₃ k₄) y.1 ξ +
          a2 / (2 * k5RawLam lam k₁ k₂ k₃ k₄ y.1) * fderiv ℝ (k3Lam lam k₁ k₂ k₃ k₄) y.1 ξ +
          a3 / (2 * k5RawLam lam k₁ k₂ k₃ k₄ y.1) * fderiv ℝ (k4Aniso k₂ k₃) y.1 ξ
      field_simp [h2ne]; linarith
    have hwedge0 := Dynamics.wedgeOneForms_eq_zero_of_last_eq_sum 4 α y c hα_lin
    let vy : Fin 5 → TangentSpace 𝓘(ℝ, Phase3) y := fun j ↦
      (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Phase3)) y).symm (w j)
    have hval := DFunLike.congr_fun hwedge0 vy
    rw [Dynamics.wedgeOneForms_apply_eq_det] at hval
    have hmat : (fun i j : Fin 5 ↦ α i y ![vy j]) =
        fun i j : Fin 5 ↦ fderiv ℝ (fun x ↦ F₀ x i) y.1 (w j) := by
      ext i j; simp only [α, vy, hentry y]
      exact congrArg (fderiv ℝ (fun x ↦ F₀ x i) y.1)
        ((TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Phase3)) y).apply_symm_apply (w j))
    simpa [g, hmat] using hval
  have huniv : Set.univ ⊆ {y : anisoPhaseDomain lam | g y = 0} := by
    rw [← (dense_k5RawLam_ne_zero lam k₁ k₂ k₃ k₄).closure_eq]
    exact closure_minimal hg_zero_dense (isClosed_eq hg_cont continuous_const)
  exact huniv (Set.mem_univ u)

/-- Functional dependence `dK_{1λ} ∧ dK_{2λ} ∧ dK_{3λ} ∧ dK₄ ∧ dK_{5λ} = 0` everywhere on
`anisoPhaseDomain lam` (`main.tex:763`). -/
theorem wedge_k1234_k5Lam_eq_zero (lam k₁ k₂ k₃ k₄ : ℝ) (u : anisoPhaseDomain lam) :
    Dynamics.wedgeOneForms (I := 𝓘(ℝ, Phase3)) (M := anisoPhaseDomain lam) 5
      (fun i : Fin 5 ↦ TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction 𝓘(ℝ, Phase3)
        (fun y : anisoPhaseDomain lam ↦
          ![k1Lam lam k₁ k₂ k₃ k₄ y.1, k2Lam lam k₁ k₂ k₃ k₄ y.1, k3Lam lam k₁ k₂ k₃ k₄ y.1,
            k4Aniso k₂ k₃ y.1, k5Lam lam k₁ k₂ k₃ k₄ y.1] i))) u = 0 := by
  have hraw := wedge_k1234_k5RawLam_eq_zero lam k₁ k₂ k₃ k₄ u
  apply DFunLike.coe_injective; funext v
  have hval := DFunLike.congr_fun hraw v
  change (Dynamics.wedgeOneForms (I := 𝓘(ℝ, Phase3)) (M := anisoPhaseDomain lam) 5 _ u) v = 0
  rw [Dynamics.wedgeOneForms_apply_eq_det] at hval ⊢
  let A : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of fun i j ↦
    TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction 𝓘(ℝ, Phase3)
      (fun y : anisoPhaseDomain lam ↦
        ![k1Lam lam k₁ k₂ k₃ k₄ y.1, k2Lam lam k₁ k₂ k₃ k₄ y.1, k3Lam lam k₁ k₂ k₃ k₄ y.1,
          k4Aniso k₂ k₃ y.1, k5RawLam lam k₁ k₂ k₃ k₄ y.1] i)) u ![v j]
  let r : Fin 5 → ℝ := ![1, 1, 1, 1, Real.sqrt (2 * k₄)]
  have hmat : (fun i j : Fin 5 ↦
      TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction 𝓘(ℝ, Phase3)
        (fun y : anisoPhaseDomain lam ↦
          ![k1Lam lam k₁ k₂ k₃ k₄ y.1, k2Lam lam k₁ k₂ k₃ k₄ y.1, k3Lam lam k₁ k₂ k₃ k₄ y.1,
            k4Aniso k₂ k₃ y.1, k5Lam lam k₁ k₂ k₃ k₄ y.1] i)) u ![v j]) =
      Matrix.of fun i j ↦ r i * 1 * A i j := by
    ext i j
    fin_cases i
    · simp [r, A]
    · simp [r, A]
    · simp [r, A]
    · simp [r, A]
    · change TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction 𝓘(ℝ, Phase3)
          (fun y : anisoPhaseDomain lam ↦ k5Lam lam k₁ k₂ k₃ k₄ y.1)) u ![v j] =
        Real.sqrt (2 * k₄) * 1 *
          TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction 𝓘(ℝ, Phase3)
            (fun y : anisoPhaseDomain lam ↦ k5RawLam lam k₁ k₂ k₃ k₄ y.1)) u ![v j]
      have hd_raw : DifferentiableAt ℝ (k5RawLam lam k₁ k₂ k₃ k₄) u.1 :=
        (((contDiffOn_k5RawLam lam k₁ k₂ k₃ k₄).of_le (le_top : (∞ : WithTop ℕ∞) ≤ ω)).contDiffAt
          ((anisoPhaseDomain lam).isOpen.mem_nhds u.2)).differentiableAt (by simp)
      have hfd_lam : HasFDerivAt (k5Lam lam k₁ k₂ k₃ k₄)
          (Real.sqrt (2 * k₄) • fderiv ℝ (k5RawLam lam k₁ k₂ k₃ k₄) u.1) u.1 := by
        rw [show k5Lam lam k₁ k₂ k₃ k₄ =
            fun y ↦ Real.sqrt (2 * k₄) * k5RawLam lam k₁ k₂ k₃ k₄ y from
          funext (k5Lam_def lam k₁ k₂ k₃ k₄)]
        exact hd_raw.hasFDerivAt.const_mul (Real.sqrt (2 * k₄))
      have hsub : MDifferentiableAt 𝓘(ℝ, Phase3) 𝓘(ℝ, Phase3)
          (Subtype.val : anisoPhaseDomain lam → Phase3) u :=
        (contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)
      rw [mul_one, TauCeti.mextDeriv_ofFunction_apply, TauCeti.mextDeriv_ofFunction_apply]
      have h1 : (fun y : anisoPhaseDomain lam ↦ k5Lam lam k₁ k₂ k₃ k₄ y.1) =
          k5Lam lam k₁ k₂ k₃ k₄ ∘ Subtype.val := rfl
      have h2 : (fun y : anisoPhaseDomain lam ↦ k5RawLam lam k₁ k₂ k₃ k₄ y.1) =
          k5RawLam lam k₁ k₂ k₃ k₄ ∘ Subtype.val := rfl
      rw [h1, h2, mfderiv_comp u hfd_lam.differentiableAt.mdifferentiableAt hsub,
        mfderiv_comp u hd_raw.mdifferentiableAt hsub, TauCeti.Manifold.mfderiv_subtype_val,
        mfderiv_eq_fderiv, mfderiv_eq_fderiv, hfd_lam.fderiv]; rfl
  rw [hmat, det_mul_row_col r (fun _ ↦ 1) A]
  have hAdet : A.det = 0 := hval
  rw [hAdet, mul_zero]

end FunctionalDependenceK5Lam

end Papers.arxiv_2109_04937

end

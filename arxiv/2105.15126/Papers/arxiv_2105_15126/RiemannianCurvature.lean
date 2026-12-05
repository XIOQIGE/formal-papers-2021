module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. -F. Pommaret, "How Many Structure
   Constants Do Exist in Riemannian Geometry", arXiv:2105.15126 (v1),
   https://arxiv.org/abs/2105.15126. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.GeometricStructures.SpencerDelta
public import PaperLib.Geometry.GeometricStructures.ProlongedSymbol
public import Papers.arxiv_2105_15126.RiemannianStructure

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Riemannian Curvature, Medolaghi Operators, and Spencer Exactness

This module formalizes the linearized Medolaghi operators, coordinate curvature tensors, affine
Spencer exactness, and curvature Lie derivatives of Section 3 of J.-F. Pommaret, *How Many
Structure Constants Do Exist in Riemannian Geometry* (`arXiv:2105.15126v1`):

1. **Killing and connection Medolaghi operators**: `killingMedolaghi`,
   `killingMedolaghi_euclidMetric2_entries`, the 2D linearized Riemann compatibility condition
   `riemPartial_linearized_cc` and `killingMedolaghi_euclidMetric2_cc`, symbol bridge to
   `LinearMap.planarKillingSymbol`, `connMedolaghi`, `sum_connMedolaghi_trace`, and the 2D
   determinant Medolaghi identity `det_killingMedolaghi_identity`.
2. **Coordinate Riemann, Ricci, and skew-Ricci tensors**: `coordRiemann`, `coordRicci`,
   `coordSkewRicci`, `coordRiemann_bianchi1`, `coordSkewRicci_eq_trace_and_curl`, and the
   non-metric symmetric 2D connection `nonMetricConn2D` with non-symmetric Ricci tensor.
3. **Lemma 3.1 (affine Spencer sequence and Vessiot flatness)**: `lemma3_1_affine_spencer`
   (including injectivity of $\delta_{3,1}$, exactness at $T^* \otimes S_2 T^* \otimes T$ and
   $\Lambda^2 T^* \otimes T^* \otimes T$, the snake-chase isomorphism
   $F_1 \simeq \delta(T^* \otimes S_2 T^* \otimes T)$, and $\dim F_1 = 4$ for $n = 2$) and
   `lemma3_1_vessiot_flatness`.
4. **Linearized curvature Lie derivatives**: `riemannLieDeriv`, `ricciLieDeriv`,
   `skewRicciLieDeriv`, `sum_riemannLieDeriv_eq_ricciLieDeriv`,
   `skewRicciLieDeriv_eq_ricciLieDeriv_sub`, and `curl_sum_connMedolaghi_eq_skewRicciLieDeriv`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2105_15126

open Filter Set Topology
open scoped Matrix

private lemma contDiffAt_coord {n : ℕ} {k : WithTop ℕ∞} {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {x : Fin n → ℝ} (hf : ContDiffAt ℝ k f x) (j : Fin n) :
    ContDiffAt ℝ k (fun y ↦ f y j) x :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j).contDiff.contDiffAt.comp x hf

/-! ### 1. Killing and connection Medolaghi operators, Riemann CC, and determinant identity -/

/-- First-order Killing Medolaghi operator
$\Omega_{ij} = \sum_r (\omega_{rj}\partial_i\xi^r + \omega_{ir}\partial_j\xi^r +
\xi^r\partial_r\omega_{ij})$. -/
noncomputable def killingMedolaghi {n : ℕ} (ω : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (ξ : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) (i j : Fin n) : ℝ :=
  ∑ r, (ω x r j * riemPartial i (fun y ↦ ξ y r) x +
    ω x i r * riemPartial j (fun y ↦ ξ y r) x +
    ξ x r * riemPartial r (fun y ↦ ω y i j) x)

/-- Definitional unfolding of `killingMedolaghi`. -/
theorem killingMedolaghi_def {n : ℕ} (ω : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) :
    killingMedolaghi ω = fun ξ x i j ↦
      ∑ r, (ω x r j * riemPartial i (fun y ↦ ξ y r) x +
        ω x i r * riemPartial j (fun y ↦ ξ y r) x +
        ξ x r * riemPartial r (fun y ↦ ω y i j) x) := by rfl

/-- Pointwise evaluation of `killingMedolaghi`. -/
@[simp] theorem killingMedolaghi_apply {n : ℕ} (ω : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (ξ : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) (i j : Fin n) :
    killingMedolaghi ω ξ x i j =
      ∑ r, (ω x r j * riemPartial i (fun y ↦ ξ y r) x +
        ω x i r * riemPartial j (fun y ↦ ξ y r) x +
        ξ x r * riemPartial r (fun y ↦ ω y i j) x) := by rfl

/-- Flat 2D Euclidean Killing equations $\Omega_{11} = 2\xi^1_1$,
$\Omega_{12} = \xi^1_2 + \xi^2_1$, $\Omega_{22} = 2\xi^2_2$. -/
theorem killingMedolaghi_euclidMetric2_entries (ξ : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (x : Fin 2 → ℝ) :
    killingMedolaghi (fun _ ↦ euclidMetric2) ξ x 0 0 =
        2 * riemPartial 0 (fun y ↦ ξ y 0) x ∧
      killingMedolaghi (fun _ ↦ euclidMetric2) ξ x 0 1 =
        riemPartial 0 (fun y ↦ ξ y 1) x + riemPartial 1 (fun y ↦ ξ y 0) x ∧
      killingMedolaghi (fun _ ↦ euclidMetric2) ξ x 1 1 =
        2 * riemPartial 1 (fun y ↦ ξ y 1) x := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [killingMedolaghi_apply, Fin.sum_univ_two, two_mul, add_comm]

/-- Linearized second-order Riemann compatibility identity for scalar components:
$\partial_1\partial_1(2\partial_2 v) + \partial_2\partial_2(2\partial_1 u) -
2\partial_1\partial_2(\partial_1 v + \partial_2 u) = 0$. -/
theorem riemPartial_linearized_cc {u v : (Fin 2 → ℝ) → ℝ} {x : Fin 2 → ℝ}
    (hu : ContDiffAt ℝ 3 u x) (hv : ContDiffAt ℝ 3 v x) :
    riemPartial 0 (riemPartial 0 (fun y ↦ 2 * riemPartial 1 v y)) x +
      riemPartial 1 (riemPartial 1 (fun y ↦ 2 * riemPartial 0 u y)) x -
      2 * riemPartial 0 (riemPartial 1
        (fun y ↦ riemPartial 0 v y + riemPartial 1 u y)) x = 0 := by
  have hu1 : ∀ i, ContDiffAt ℝ 2 (riemPartial i u) x := fun i ↦
    contDiffAt_riemPartial i hu (by norm_num)
  have hv1 : ∀ i, ContDiffAt ℝ 2 (riemPartial i v) x := fun i ↦
    contDiffAt_riemPartial i hv (by norm_num)
  have hun : ∀ i, ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (riemPartial i u) y := fun i ↦
    ((hu1 i).eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by norm_num)
  have hvn : ∀ i, ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (riemPartial i v) y := fun i ↦
    ((hv1 i).eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by norm_num)
  have hu2 : ∀ i j, DifferentiableAt ℝ (riemPartial j (riemPartial i u)) x := fun i j ↦
    (contDiffAt_riemPartial j (hu1 i) (by norm_num)).differentiableAt one_ne_zero
  have hv2 : ∀ i j, DifferentiableAt ℝ (riemPartial j (riemPartial i v)) x := fun i j ↦
    (contDiffAt_riemPartial j (hv1 i) (by norm_num)).differentiableAt one_ne_zero
  have hv_swap : riemPartial 0 (riemPartial 1 (riemPartial 0 v)) x =
      riemPartial 0 (riemPartial 0 (riemPartial 1 v)) x :=
    riemPartial_congr_nhds 0
      ((hv.eventually (by simp)).mono fun y hy ↦ riemPartial_comm 1 0 (hy.of_le (by norm_num)))
  rw [riemPartial_congr_nhds 0 ((hvn 1).mono fun y hy ↦ riemPartial_const_mul 0 2 hy),
    riemPartial_congr_nhds 1 ((hun 0).mono fun y hy ↦ riemPartial_const_mul 1 2 hy),
    riemPartial_congr_nhds 0
      (((hvn 0).and (hun 1)).mono fun y hy ↦ riemPartial_add 1 hy.1 hy.2),
    riemPartial_const_mul 0 2 (hv2 1 0), riemPartial_const_mul 1 2 (hu2 0 1),
    riemPartial_add 0 (hv2 0 1) (hu2 1 1), hv_swap, riemPartial_comm3 0 1 1 hu]; ring

/-- Linearized Riemann compatibility condition for the flat 2D Killing operator:
$\partial_1\partial_1\Omega_{22} + \partial_2\partial_2\Omega_{11} -
2\partial_1\partial_2\Omega_{12} = 0$. -/
theorem killingMedolaghi_euclidMetric2_cc {ξ : (Fin 2 → ℝ) → (Fin 2 → ℝ)} {x : Fin 2 → ℝ}
    (hξ : ContDiffAt ℝ 3 ξ x) :
    riemPartial 0 (riemPartial 0
        (fun y ↦ killingMedolaghi (fun _ ↦ euclidMetric2) ξ y 1 1)) x +
      riemPartial 1 (riemPartial 1
        (fun y ↦ killingMedolaghi (fun _ ↦ euclidMetric2) ξ y 0 0)) x -
      2 * riemPartial 0 (riemPartial 1
        (fun y ↦ killingMedolaghi (fun _ ↦ euclidMetric2) ξ y 0 1)) x = 0 := by
  have h11 : (fun y ↦ killingMedolaghi (fun _ ↦ euclidMetric2) ξ y 1 1) =
      fun y ↦ 2 * riemPartial 1 (fun z ↦ ξ z 1) y :=
    funext fun y ↦ (killingMedolaghi_euclidMetric2_entries ξ y).2.2
  have h00 : (fun y ↦ killingMedolaghi (fun _ ↦ euclidMetric2) ξ y 0 0) =
      fun y ↦ 2 * riemPartial 0 (fun z ↦ ξ z 0) y :=
    funext fun y ↦ (killingMedolaghi_euclidMetric2_entries ξ y).1
  have h01 : (fun y ↦ killingMedolaghi (fun _ ↦ euclidMetric2) ξ y 0 1) =
      fun y ↦ riemPartial 0 (fun z ↦ ξ z 1) y + riemPartial 1 (fun z ↦ ξ z 0) y :=
    funext fun y ↦ (killingMedolaghi_euclidMetric2_entries ξ y).2.1
  rw [h11, h00, h01]
  exact riemPartial_linearized_cc (contDiffAt_coord hξ 0) (contDiffAt_coord hξ 1)

/-- Symbol identification and Spencer prolongation properties of the planar Killing symbol:
$g_2 = 0$ and $\dim F_2 = 1$ via `LinearMap.planarKillingSymbol`. -/
theorem planarKillingSymbol_spencer_properties :
    LinearMap.ker (LinearMap.prolongSymbol2 LinearMap.planarKillingSymbol) = ⊥ ∧
    Module.finrank ℝ
      (MultilinearMap.symmetricSubmodule ℝ (Fin 2) (Fin 2 → ℝ) (Fin 3 → ℝ) ⧸
        LinearMap.range (LinearMap.prolongSymbol3 LinearMap.planarKillingSymbol)) = 1 :=
  ⟨LinearMap.ker_prolongSymbol2_planarKillingSymbol,
    LinearMap.finrank_quotient_prolongSymbol3_planarKillingSymbol⟩

/-- Pointwise symbol match between `LinearMap.planarKillingSymbol` and `killingMedolaghi` for the
flat 2D Euclidean metric. -/
theorem planarKillingSymbol_eq_killingMedolaghi {ξ : (Fin 2 → ℝ) → (Fin 2 → ℝ)} {x : Fin 2 → ℝ}
    (hξ : DifferentiableAt ℝ ξ x) :
    LinearMap.planarKillingSymbol (fderiv ℝ ξ x).toLinearMap =
      ![(1 / 2 : ℝ) * killingMedolaghi (fun _ ↦ euclidMetric2) ξ x 0 0,
        (1 / 2 : ℝ) * killingMedolaghi (fun _ ↦ euclidMetric2) ξ x 1 1,
        killingMedolaghi (fun _ ↦ euclidMetric2) ξ x 0 1] := by
  have he := killingMedolaghi_euclidMetric2_entries ξ x
  have hcomp : ∀ i k : Fin 2, fderiv ℝ ξ x (Pi.single i 1) k =
      riemPartial i (fun y ↦ ξ y k) x := fun i k ↦ by
    rw [← jacobianMat_apply_eq_fderiv hξ k i, jacobianMat_apply]
  ext m; fin_cases m
  · simp only [LinearMap.planarKillingSymbol_apply, ContinuousLinearMap.coe_coe, hcomp, he.1]
    dsimp; ring
  · simp only [LinearMap.planarKillingSymbol_apply, ContinuousLinearMap.coe_coe, hcomp, he.2.2]
    dsimp; ring
  · simp only [LinearMap.planarKillingSymbol_apply, ContinuousLinearMap.coe_coe, hcomp, he.2.1]
    dsimp

/-- Second-order connection Medolaghi operator $\Gamma^k_{ij} = \mathcal{L}(\xi)\gamma^k_{ij}$. -/
noncomputable def connMedolaghi {n : ℕ}
    (γ : (Fin n → ℝ) → Fin n → Fin n → Fin n → ℝ)
    (ξ : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) (k i j : Fin n) : ℝ :=
  riemPartial i (riemPartial j (fun y ↦ ξ y k)) x +
    ∑ r, (γ x k r j * riemPartial i (fun y ↦ ξ y r) x +
      γ x k i r * riemPartial j (fun y ↦ ξ y r) x -
      γ x r i j * riemPartial r (fun y ↦ ξ y k) x +
      ξ x r * riemPartial r (fun y ↦ γ y k i j) x)

/-- Definitional unfolding of `connMedolaghi`. -/
theorem connMedolaghi_def {n : ℕ} (γ : (Fin n → ℝ) → Fin n → Fin n → Fin n → ℝ) :
    connMedolaghi γ = fun ξ x k i j ↦
      riemPartial i (riemPartial j (fun y ↦ ξ y k)) x +
        ∑ r, (γ x k r j * riemPartial i (fun y ↦ ξ y r) x +
          γ x k i r * riemPartial j (fun y ↦ ξ y r) x -
          γ x r i j * riemPartial r (fun y ↦ ξ y k) x +
          ξ x r * riemPartial r (fun y ↦ γ y k i j) x) := by rfl

/-- Pointwise evaluation of `connMedolaghi`. -/
@[simp] theorem connMedolaghi_apply {n : ℕ}
    (γ : (Fin n → ℝ) → Fin n → Fin n → Fin n → ℝ)
    (ξ : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) (k i j : Fin n) :
    connMedolaghi γ ξ x k i j =
      riemPartial i (riemPartial j (fun y ↦ ξ y k)) x +
        ∑ r, (γ x k r j * riemPartial i (fun y ↦ ξ y r) x +
          γ x k i r * riemPartial j (fun y ↦ ξ y r) x -
          γ x r i j * riemPartial r (fun y ↦ ξ y k) x +
          ξ x r * riemPartial r (fun y ↦ γ y k i j) x) := by rfl

/-- Contracted trace formula for the connection Medolaghi operator:
$\Gamma^r_{ri} = \partial_r\partial_i\xi^r + \gamma^s_{sr}\partial_i\xi^r +
\xi^r\partial_r(\gamma^s_{si})$. -/
theorem sum_connMedolaghi_trace {n : ℕ}
    {γ : (Fin n → ℝ) → Fin n → Fin n → Fin n → ℝ} {ξ : (Fin n → ℝ) → (Fin n → ℝ)}
    {x : Fin n → ℝ} (i : Fin n) (hγ : ∀ s, DifferentiableAt ℝ (fun y ↦ γ y s s i) x) :
    ∑ r, connMedolaghi γ ξ x r r i =
      ∑ r, riemPartial r (riemPartial i (fun y ↦ ξ y r)) x +
      ∑ r, (∑ s, γ x s s r) * riemPartial i (fun y ↦ ξ y r) x +
      ∑ r, ξ x r * riemPartial r (fun y ↦ ∑ s, γ y s s i) x := by
  simp only [connMedolaghi_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hcancel :
      ∑ k, ∑ r, γ x k r i * riemPartial k (fun y ↦ ξ y r) x =
        ∑ k, ∑ r, γ x r k i * riemPartial r (fun y ↦ ξ y k) x := Finset.sum_comm
  have hmid :
      ∑ k, ∑ r, γ x k k r * riemPartial i (fun y ↦ ξ y r) x =
        ∑ r, (∑ s, γ x s s r) * riemPartial i (fun y ↦ ξ y r) x := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun r _ ↦ (Finset.sum_mul ..).symm
  have htail :
      ∑ k, ∑ r, ξ x r * riemPartial r (fun y ↦ γ y k k i) x =
        ∑ r, ξ x r * riemPartial r (fun y ↦ ∑ s, γ y s s i) x := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← Finset.mul_sum, riemPartial_sum Finset.univ r fun s _ ↦ hγ s]
  linarith

/-- 2D metric determinant Medolaghi identity:
$2\det(\omega)(\xi^1_1 + \xi^2_2) + \xi^r\partial_r\det(\omega) =
\omega_{22}\Omega_{11} + \omega_{11}\Omega_{22} - 2\omega_{12}\Omega_{12}$. -/
theorem det_killingMedolaghi_identity {ω : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ}
    (ξ : (Fin 2 → ℝ) → (Fin 2 → ℝ)) {x : Fin 2 → ℝ}
    (hsymm : ∀ᶠ y in 𝓝 x, (ω y).IsSymm)
    (hdiff : ∀ a b, DifferentiableAt ℝ (fun y ↦ ω y a b) x) :
    2 * (ω x).det * (riemPartial 0 (fun y ↦ ξ y 0) x + riemPartial 1 (fun y ↦ ξ y 1) x) +
        ∑ r : Fin 2, ξ x r * riemPartial r (fun y ↦ (ω y).det) x =
      ω x 1 1 * killingMedolaghi ω ξ x 0 0 + ω x 0 0 * killingMedolaghi ω ξ x 1 1 -
        2 * ω x 0 1 * killingMedolaghi ω ξ x 0 1 := by
  have h01 : ω x 1 0 = ω x 0 1 := hsymm.self_of_nhds.apply 0 1
  have h01d : ∀ r : Fin 2,
      riemPartial r (fun y ↦ ω y 1 0) x = riemPartial r (fun y ↦ ω y 0 1) x := fun r ↦
    riemPartial_congr_nhds r (hsymm.mono fun y hy ↦ hy.apply 0 1)
  have hd0 := riemPartial_det_dim2 hdiff 0
  have hd1 := riemPartial_det_dim2 hdiff 1
  simp only [Fin.sum_univ_two]
  rw [hd0, hd1]
  simp only [killingMedolaghi_apply, Fin.sum_univ_two, Matrix.det_fin_two, h01, h01d]
  ring

/-- Vanishing of the Killing Medolaghi operator $\Omega_{ij} = 0$ implies the determinant
Medolaghi equation $2\det(\omega)(\xi^1_1 + \xi^2_2) + \xi^r\partial_r\det(\omega) = 0$. -/
theorem det_killingMedolaghi_eq_zero {ω : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ}
    {ξ : (Fin 2 → ℝ) → (Fin 2 → ℝ)} {x : Fin 2 → ℝ}
    (hsymm : ∀ᶠ y in 𝓝 x, (ω y).IsSymm)
    (hdiff : ∀ a b, DifferentiableAt ℝ (fun y ↦ ω y a b) x)
    (hΩ : ∀ i j, killingMedolaghi ω ξ x i j = 0) :
    2 * (ω x).det * (riemPartial 0 (fun y ↦ ξ y 0) x + riemPartial 1 (fun y ↦ ξ y 1) x) +
      ∑ r : Fin 2, ξ x r * riemPartial r (fun y ↦ (ω y).det) x = 0 := by
  rw [det_killingMedolaghi_identity ξ hsymm hdiff, hΩ 0 0, hΩ 1 1, hΩ 0 1]; ring

/-! ### 2. Coordinate Riemann, Ricci, skew-Ricci, Bianchi, and non-metric example -/

/-- Coordinate Riemann curvature tensor
$\rho^k_{l,ij} = \partial_i\gamma^k_{lj} - \partial_j\gamma^k_{li} +
\sum_r (\gamma^r_{lj}\gamma^k_{ri} - \gamma^r_{li}\gamma^k_{rj})$. -/
noncomputable def coordRiemann {n : ℕ} (γ : (Fin n → ℝ) → Fin n → Fin n → Fin n → ℝ)
    (x : Fin n → ℝ) (k l i j : Fin n) : ℝ :=
  riemPartial i (fun y ↦ γ y k l j) x - riemPartial j (fun y ↦ γ y k l i) x +
    ∑ r, (γ x r l j * γ x k r i - γ x r l i * γ x k r j)

/-- Definitional unfolding of `coordRiemann`. -/
theorem coordRiemann_def {n : ℕ} (γ : (Fin n → ℝ) → Fin n → Fin n → Fin n → ℝ) :
    coordRiemann γ = fun x k l i j ↦
      riemPartial i (fun y ↦ γ y k l j) x - riemPartial j (fun y ↦ γ y k l i) x +
        ∑ r, (γ x r l j * γ x k r i - γ x r l i * γ x k r j) := by rfl

/-- Pointwise evaluation of `coordRiemann`. -/
@[simp] theorem coordRiemann_apply {n : ℕ} (γ : (Fin n → ℝ) → Fin n → Fin n → Fin n → ℝ)
    (x : Fin n → ℝ) (k l i j : Fin n) :
    coordRiemann γ x k l i j =
      riemPartial i (fun y ↦ γ y k l j) x - riemPartial j (fun y ↦ γ y k l i) x +
        ∑ r, (γ x r l j * γ x k r i - γ x r l i * γ x k r j) := by rfl

/-- Antisymmetry $\rho^k_{l,ji} = -\rho^k_{l,ij}$. -/
theorem coordRiemann_skew {n : ℕ} (γ : (Fin n → ℝ) → Fin n → Fin n → Fin n → ℝ)
    (x : Fin n → ℝ) (k l i j : Fin n) :
    coordRiemann γ x k l j i = -coordRiemann γ x k l i j := by
  simp only [coordRiemann_apply]
  have hsum : ∑ r, (γ x r l i * γ x k r j - γ x r l j * γ x k r i) =
      -(∑ r, (γ x r l j * γ x k r i - γ x r l i * γ x k r j)) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ by ring
  rw [hsum]; ring

/-- Diagonal vanishing $\rho^k_{l,ii} = 0$. -/
theorem coordRiemann_self {n : ℕ} (γ : (Fin n → ℝ) → Fin n → Fin n → Fin n → ℝ)
    (x : Fin n → ℝ) (k l i : Fin n) :
    coordRiemann γ x k l i i = 0 := by
  simp [coordRiemann_apply]

/-- Coordinate Ricci tensor $\rho_{ij} = \sum_r \rho^r_{i,rj}$. -/
noncomputable def coordRicci {n : ℕ} (γ : (Fin n → ℝ) → Fin n → Fin n → Fin n → ℝ)
    (x : Fin n → ℝ) (i j : Fin n) : ℝ :=
  ∑ r, coordRiemann γ x r i r j

/-- Definitional unfolding of `coordRicci`. -/
theorem coordRicci_def {n : ℕ} (γ : (Fin n → ℝ) → Fin n → Fin n → Fin n → ℝ) :
    coordRicci γ = fun x i j ↦ ∑ r, coordRiemann γ x r i r j := by rfl

/-- Pointwise evaluation of `coordRicci`. -/
@[simp] theorem coordRicci_apply {n : ℕ} (γ : (Fin n → ℝ) → Fin n → Fin n → Fin n → ℝ)
    (x : Fin n → ℝ) (i j : Fin n) :
    coordRicci γ x i j = ∑ r, coordRiemann γ x r i r j := by rfl

/-- Coordinate skew-Ricci tensor $\varphi_{ij} = \rho_{ij} - \rho_{ji}$. -/
noncomputable def coordSkewRicci {n : ℕ} (γ : (Fin n → ℝ) → Fin n → Fin n → Fin n → ℝ)
    (x : Fin n → ℝ) (i j : Fin n) : ℝ :=
  coordRicci γ x i j - coordRicci γ x j i

/-- Definitional unfolding of `coordSkewRicci`. -/
theorem coordSkewRicci_def {n : ℕ} (γ : (Fin n → ℝ) → Fin n → Fin n → Fin n → ℝ) :
    coordSkewRicci γ = fun x i j ↦ coordRicci γ x i j - coordRicci γ x j i := by rfl

/-- Pointwise evaluation of `coordSkewRicci`. -/
@[simp] theorem coordSkewRicci_apply {n : ℕ} (γ : (Fin n → ℝ) → Fin n → Fin n → Fin n → ℝ)
    (x : Fin n → ℝ) (i j : Fin n) :
    coordSkewRicci γ x i j = coordRicci γ x i j - coordRicci γ x j i := by rfl

/-- First algebraic Bianchi identity for a connection symmetric on a neighborhood of `x`. -/
theorem coordRiemann_bianchi1 {n : ℕ} {γ : (Fin n → ℝ) → Fin n → Fin n → Fin n → ℝ}
    {x : Fin n → ℝ} (hsymm : ∀ᶠ y in 𝓝 x, ∀ k a b, γ y k a b = γ y k b a)
    (k l i j : Fin n) :
    coordRiemann γ x k l i j + coordRiemann γ x k i j l + coordRiemann γ x k j l i = 0 := by
  have hx := hsymm.self_of_nhds
  have hd : ∀ a b c : Fin n,
      riemPartial a (fun y ↦ γ y k b c) x = riemPartial a (fun y ↦ γ y k c b) x := fun a b c ↦
    riemPartial_congr_nhds a (hsymm.mono fun y hy ↦ hy k b c)
  have hq :
      (∑ r, (γ x r l j * γ x k r i - γ x r l i * γ x k r j)) +
      (∑ r, (γ x r i l * γ x k r j - γ x r i j * γ x k r l)) +
      (∑ r, (γ x r j i * γ x k r l - γ x r j l * γ x k r i)) = 0 := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun r _ ↦ by rw [hx r i l, hx r j i, hx r j l]; ring
  simp only [coordRiemann_apply]
  rw [hd i l j, hd j l i, hd l i j]
  linarith

/-- Exact skew-Ricci identity $\varphi_{ij} = \rho^r_{r,ij} = \partial_i\gamma^r_{rj} -
\partial_j\gamma^r_{ri}$ for a symmetric connection. -/
theorem coordSkewRicci_eq_trace_and_curl {n : ℕ}
    {γ : (Fin n → ℝ) → Fin n → Fin n → Fin n → ℝ} {x : Fin n → ℝ}
    (hsymm : ∀ᶠ y in 𝓝 x, ∀ k a b, γ y k a b = γ y k b a)
    (hdiff : ∀ r s, DifferentiableAt ℝ (fun y ↦ γ y r r s) x) (i j : Fin n) :
    coordSkewRicci γ x i j = ∑ r, coordRiemann γ x r r i j ∧
    ∑ r, coordRiemann γ x r r i j =
      riemPartial i (fun y ↦ ∑ r, γ y r r j) x - riemPartial j (fun y ↦ ∑ r, γ y r r i) x := by
  constructor
  · rw [coordSkewRicci_apply, coordRicci_apply, coordRicci_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hb := coordRiemann_bianchi1 hsymm r i r j
    rw [coordRiemann_skew γ x r r i j, coordRiemann_skew γ x r j r i] at hb
    linarith
  · simp only [coordRiemann_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hswap : ∑ k, ∑ r, γ x r k j * γ x k r i = ∑ k, ∑ r, γ x r k i * γ x k r j := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
    rw [hswap, sub_self, add_zero, riemPartial_sum Finset.univ i fun r _ ↦ hdiff r j,
      riemPartial_sum Finset.univ j fun r _ ↦ hdiff r i]

/-- A smooth symmetric non-metric connection on $\mathbb{R}^2$ with $\gamma^0_{01} =
\gamma^0_{10} = x_0$ and all other components zero. -/
def nonMetricConn2D (x : Fin 2 → ℝ) (k i j : Fin 2) : ℝ :=
  if k = 0 ∧ ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)) then x 0 else 0

/-- Definitional unfolding of `nonMetricConn2D`. -/
theorem nonMetricConn2D_def :
    nonMetricConn2D = fun (x : Fin 2 → ℝ) (k i j : Fin 2) ↦
      if k = 0 ∧ ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)) then x 0 else 0 := by rfl

/-- Pointwise evaluation of `nonMetricConn2D`. -/
@[simp] theorem nonMetricConn2D_apply (x : Fin 2 → ℝ) (k i j : Fin 2) :
    nonMetricConn2D x k i j =
      if k = 0 ∧ ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)) then x 0 else 0 := by rfl

/-- The symmetric connection `nonMetricConn2D` has a non-symmetric Ricci tensor
($\rho_{01} - \rho_{10} = 1 \neq 0$). -/
theorem nonMetricConn2D_ricci_nonsymm (x : Fin 2 → ℝ) :
    (∀ y k i j, nonMetricConn2D y k i j = nonMetricConn2D y k j i) ∧
    coordSkewRicci nonMetricConn2D x 0 1 = 1 ∧
    coordRicci nonMetricConn2D x 0 1 ≠ coordRicci nonMetricConn2D x 1 0 := by
  have hsymm : ∀ y k i j, nonMetricConn2D y k i j = nonMetricConn2D y k j i := fun y k i j ↦ by
    fin_cases k <;> fin_cases i <;> fin_cases j <;> simp [nonMetricConn2D_apply]
  have hdiff : ∀ r s : Fin 2, DifferentiableAt ℝ (fun y ↦ nonMetricConn2D y r r s) x := by
    intro r s; fin_cases r <;> fin_cases s <;> simp only [nonMetricConn2D_apply]
    · exact differentiableAt_const 0
    · change DifferentiableAt ℝ (fun y : Fin 2 → ℝ ↦ if True then y 0 else 0) x
      simp only [↓reduceIte]
      exact (ContinuousLinearMap.proj
        (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (0 : Fin 2)).differentiableAt
    · exact differentiableAt_const 0
    · exact differentiableAt_const 0
  have htr0 : (fun y ↦ ∑ r : Fin 2, nonMetricConn2D y r r 0) = fun _ ↦ 0 :=
    funext fun y ↦ by simp [nonMetricConn2D_apply]
  have htr1 : (fun y ↦ ∑ r : Fin 2, nonMetricConn2D y r r 1) = fun y ↦ y 0 :=
    funext fun y ↦ by simp [nonMetricConn2D_apply]
  have hskew : coordSkewRicci nonMetricConn2D x 0 1 = 1 := by
    have h := coordSkewRicci_eq_trace_and_curl (Filter.Eventually.of_forall hsymm) hdiff 0 1
    rw [h.1, h.2, htr1, htr0, riemPartial_proj, riemPartial_const]; simp
  refine ⟨hsymm, hskew, fun heq ↦ ?_⟩
  rw [coordSkewRicci_apply, heq, sub_self] at hskew; norm_num at hskew

/-! ### 3. Lemma 3.1: Affine Spencer exactness, snake chase, and Vessiot flatness -/

/-- **Lemma 3.1 (dimensions, Spencer exactness, and snake chase)**: the affine group has
dimension $n(n+1)$, the affine connection space $S_2 T^* \otimes T$ has dimension
$n \binom{n+1}{2}$, the degree-3 Spencer complex
$0 \to S_3 T^* \otimes T \xrightarrow{\delta_{3,1}} T^* \otimes S_2 T^* \otimes T
\xrightarrow{\delta_{3,2}} \Lambda^2 T^* \otimes T^* \otimes T
\xrightarrow{\delta_{3,3}} \Lambda^3 T^* \otimes T \to 0$ is exact, the snake chase yields
$\mathrm{im}\,\delta_{3,2} \simeq \ker\delta_{3,3} = F_1$, and for $n = 2$, $\dim F_1 = 4$. -/
theorem lemma3_1_affine_spencer (n : ℕ) :
    Module.finrank ℝ (Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ)) = n * (n + 1) ∧
    Module.finrank ℝ (MultilinearMap.symmetricSubmodule ℝ (Fin 2) (Fin n → ℝ) (Fin n → ℝ)) =
      n * Nat.choose (n + 1) 2 ∧
    Function.Injective (MultilinearMap.spencerDelta31 ℝ (Fin n → ℝ) (Fin n → ℝ)) ∧
    LinearMap.range (MultilinearMap.spencerDelta31 ℝ (Fin n → ℝ) (Fin n → ℝ)) =
      LinearMap.ker (MultilinearMap.spencerDelta32 ℝ (Fin n → ℝ) (Fin n → ℝ)) ∧
    Function.Surjective (MultilinearMap.spencerDelta33 ℝ (Fin n → ℝ) (Fin n → ℝ)) ∧
    LinearMap.range (MultilinearMap.spencerDelta32 ℝ (Fin n → ℝ) (Fin n → ℝ)) =
      LinearMap.ker (MultilinearMap.spencerDelta33 ℝ (Fin n → ℝ) (Fin n → ℝ)) ∧
    Nonempty
      (LinearMap.range (MultilinearMap.spencerDelta32 ℝ (Fin n → ℝ) (Fin n → ℝ)) ≃ₗ[ℝ]
        MultilinearMap.algCurvatureSubmodule ℝ (Fin n → ℝ) (Fin n → ℝ)) ∧
    Module.finrank ℝ (MultilinearMap.algCurvatureSubmodule ℝ (Fin 2 → ℝ) (Fin 2 → ℝ)) = 4 := by
  refine ⟨?_, ?_,
    MultilinearMap.spencerDelta31_injective ℝ (Fin n → ℝ) (Fin n → ℝ),
    MultilinearMap.range_spencerDelta31_eq_ker_spencerDelta32 ℝ (Fin n → ℝ) (Fin n → ℝ),
    MultilinearMap.spencerDelta33_surjective ℝ (Fin n → ℝ) (Fin n → ℝ),
    MultilinearMap.range_spencerDelta32_eq_ker_spencerDelta33 ℝ (Fin n → ℝ) (Fin n → ℝ),
    ⟨MultilinearMap.algCurvatureEquivRangeDelta ℝ (Fin n → ℝ) (Fin n → ℝ)⟩, ?_⟩
  · rw [Module.finrank_prod, Module.finrank_matrix, Module.finrank_fin_fun,
      Module.finrank_self, Fintype.card_fin]; ring
  · rw [MultilinearMap.finrank_symmetricSubmodule_finTwo, Module.finrank_fin_fun, mul_comm]
  · exact MultilinearMap.finrank_algCurvatureSubmodule_of_finrank_eq_two
      ℝ (Fin 2 → ℝ) (Fin 2 → ℝ) (Module.finrank_fin_fun ℝ) (Module.finrank_fin_fun ℝ)

/-- **Lemma 3.1 (Vessiot flatness of the affine differential invariants)**: if $y$ is $C^3$ near
`x` with invertible Jacobian $J(y)(x)$ and $\Phi^k_{ij}$ satisfies $y^k_r \Phi^r_{ij} = y^k_{ij}$
near `x`, then $\Phi$ is symmetric in $(i, j)$ at `x` and has vanishing Riemann curvature tensor
$\rho^k_{l,ij}(\Phi)(x) = 0$. -/
theorem lemma3_1_vessiot_flatness {n : ℕ} {y : (Fin n → ℝ) → (Fin n → ℝ)}
    {Φ : (Fin n → ℝ) → Fin n → Fin n → Fin n → ℝ} {x : Fin n → ℝ}
    (hy : ContDiffAt ℝ 3 y x) (hdet : (jacobianMat y x).det ≠ 0)
    (hΦ_diff : ∀ k i j, DifferentiableAt ℝ (fun z ↦ Φ z k i j) x)
    (hΦ_eq : ∀ᶠ z in 𝓝 x, ∀ k i j,
      ∑ r, riemPartial r (fun w ↦ y w k) z * Φ z r i j =
        riemPartial i (riemPartial j (fun w ↦ y w k)) z) :
    (∀ k i j, Φ x k i j = Φ x k j i) ∧
    (∀ k l i j, coordRiemann Φ x k l i j = 0) := by
  have hyk : ∀ k : Fin n, ContDiffAt ℝ 3 (fun w ↦ y w k) x := fun k ↦ contDiffAt_coord hy k
  have hy1d : ∀ k r : Fin n, DifferentiableAt ℝ (riemPartial r (fun w ↦ y w k)) x := fun k r ↦
    (contDiffAt_riemPartial (m := 2) r (hyk k) (by norm_num)).differentiableAt (by norm_num)
  have hmul_zero : ∀ v : Fin n → ℝ,
      (∀ k, ∑ r, riemPartial r (fun w ↦ y w k) x * v r = 0) → ∀ k, v k = 0 := fun v hv ↦ by
    have hmv : (jacobianMat y x).mulVec v = 0 := by
      ext k; simpa [Matrix.mulVec, dotProduct] using hv k
    have hinv := congrArg (jacobianMat y x)⁻¹.mulVec hmv
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet),
      Matrix.one_mulVec, Matrix.mulVec_zero] at hinv
    exact congrFun hinv
  have hsymm : ∀ k i j, Φ x k i j = Φ x k j i := fun k i j ↦ sub_eq_zero.mp <|
    hmul_zero (fun r ↦ Φ x r i j - Φ x r j i) (fun m ↦ by
      simp_rw [mul_sub, Finset.sum_sub_distrib, hΦ_eq.self_of_nhds m]
      rw [riemPartial_comm i j ((hyk m).of_le (by norm_num)), sub_self]) k
  refine ⟨hsymm, fun k l i j ↦ ?_⟩
  have hstep : ∀ m a b c : Fin n,
      ∑ s, riemPartial s (fun w ↦ y w m) x *
        (riemPartial a (fun z ↦ Φ z s b c) x + ∑ r, Φ x r b c * Φ x s r a) =
      riemPartial a (riemPartial b (riemPartial c (fun w ↦ y w m))) x := fun m a b c ↦ by
    have hd_lhs := riemPartial_congr_nhds a (hΦ_eq.mono fun z hz ↦ hz m b c)
    rw [riemPartial_sum Finset.univ a
      (f := fun r z ↦ riemPartial r (fun w ↦ y w m) z * Φ z r b c)
      fun r _ ↦ (hy1d m r).fun_mul (hΦ_diff r b c)] at hd_lhs
    have hexp : ∑ r, riemPartial a (fun z ↦ riemPartial r (fun w ↦ y w m) z * Φ z r b c) x =
        ∑ r, ((∑ s, riemPartial s (fun w ↦ y w m) x * Φ x s a r) * Φ x r b c +
          riemPartial r (fun w ↦ y w m) x * riemPartial a (fun z ↦ Φ z r b c) x) :=
      Finset.sum_congr rfl fun r _ ↦ by
        rw [riemPartial_mul a (hy1d m r) (hΦ_diff r b c), hΦ_eq.self_of_nhds m a r]
    rw [hexp, Finset.sum_add_distrib] at hd_lhs; rw [← hd_lhs]
    have hrearr :
        ∑ r, (∑ s, riemPartial s (fun w ↦ y w m) x * Φ x s a r) * Φ x r b c =
        ∑ s, riemPartial s (fun w ↦ y w m) x * ∑ r, Φ x r b c * Φ x s r a := by
      simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ by rw [hsymm s a r]; ring
    rw [hrearr, add_comm, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ ↦ by ring
  refine hmul_zero (fun s ↦ coordRiemann Φ x s l i j) (fun m ↦ ?_) k
  have hsub : ∑ s, riemPartial s (fun w ↦ y w m) x * coordRiemann Φ x s l i j =
      (∑ s, riemPartial s (fun w ↦ y w m) x *
        (riemPartial i (fun z ↦ Φ z s l j) x + ∑ r, Φ x r l j * Φ x s r i)) -
      (∑ s, riemPartial s (fun w ↦ y w m) x *
        (riemPartial j (fun z ↦ Φ z s l i) x + ∑ r, Φ x r l i * Φ x s r j)) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun s _ ↦ by
      simp only [coordRiemann_apply, Finset.sum_sub_distrib]; ring
  rw [hsub, hstep m i l j, hstep m j l i, riemPartial_comm3 i l j (hyk m), sub_self]

/-! ### 4. Linearized curvature Lie derivatives -/

/-- Linearized Riemann curvature Lie derivative $R^k_{l,ij} = \mathcal{L}(\xi)\rho^k_{l,ij}$. -/
noncomputable def riemannLieDeriv {n : ℕ}
    (γ : (Fin n → ℝ) → Fin n → Fin n → Fin n → ℝ)
    (ξ : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) (k l i j : Fin n) : ℝ :=
  ∑ r, (-coordRiemann γ x r l i j * riemPartial r (fun y ↦ ξ y k) x +
    coordRiemann γ x k r i j * riemPartial l (fun y ↦ ξ y r) x +
    coordRiemann γ x k l r j * riemPartial i (fun y ↦ ξ y r) x +
    coordRiemann γ x k l i r * riemPartial j (fun y ↦ ξ y r) x +
    ξ x r * riemPartial r (fun y ↦ coordRiemann γ y k l i j) x)

/-- Definitional unfolding of `riemannLieDeriv`. -/
theorem riemannLieDeriv_def {n : ℕ} (γ : (Fin n → ℝ) → Fin n → Fin n → Fin n → ℝ) :
    riemannLieDeriv γ = fun ξ x k l i j ↦
      ∑ r, (-coordRiemann γ x r l i j * riemPartial r (fun y ↦ ξ y k) x +
        coordRiemann γ x k r i j * riemPartial l (fun y ↦ ξ y r) x +
        coordRiemann γ x k l r j * riemPartial i (fun y ↦ ξ y r) x +
        coordRiemann γ x k l i r * riemPartial j (fun y ↦ ξ y r) x +
        ξ x r * riemPartial r (fun y ↦ coordRiemann γ y k l i j) x) := by rfl

/-- Pointwise evaluation of `riemannLieDeriv`. -/
@[simp] theorem riemannLieDeriv_apply {n : ℕ}
    (γ : (Fin n → ℝ) → Fin n → Fin n → Fin n → ℝ)
    (ξ : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) (k l i j : Fin n) :
    riemannLieDeriv γ ξ x k l i j =
      ∑ r, (-coordRiemann γ x r l i j * riemPartial r (fun y ↦ ξ y k) x +
        coordRiemann γ x k r i j * riemPartial l (fun y ↦ ξ y r) x +
        coordRiemann γ x k l r j * riemPartial i (fun y ↦ ξ y r) x +
        coordRiemann γ x k l i r * riemPartial j (fun y ↦ ξ y r) x +
        ξ x r * riemPartial r (fun y ↦ coordRiemann γ y k l i j) x) := by rfl

/-- Linearized Ricci tensor Lie derivative $R_{ij} = \mathcal{L}(\xi)\rho_{ij}$. -/
noncomputable def ricciLieDeriv {n : ℕ}
    (γ : (Fin n → ℝ) → Fin n → Fin n → Fin n → ℝ)
    (ξ : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) (i j : Fin n) : ℝ :=
  ∑ r, (coordRicci γ x r j * riemPartial i (fun y ↦ ξ y r) x +
    coordRicci γ x i r * riemPartial j (fun y ↦ ξ y r) x +
    ξ x r * riemPartial r (fun y ↦ coordRicci γ y i j) x)

/-- Definitional unfolding of `ricciLieDeriv`. -/
theorem ricciLieDeriv_def {n : ℕ} (γ : (Fin n → ℝ) → Fin n → Fin n → Fin n → ℝ) :
    ricciLieDeriv γ = fun ξ x i j ↦
      ∑ r, (coordRicci γ x r j * riemPartial i (fun y ↦ ξ y r) x +
        coordRicci γ x i r * riemPartial j (fun y ↦ ξ y r) x +
        ξ x r * riemPartial r (fun y ↦ coordRicci γ y i j) x) := by rfl

/-- Pointwise evaluation of `ricciLieDeriv`. -/
@[simp] theorem ricciLieDeriv_apply {n : ℕ}
    (γ : (Fin n → ℝ) → Fin n → Fin n → Fin n → ℝ)
    (ξ : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) (i j : Fin n) :
    ricciLieDeriv γ ξ x i j =
      ∑ r, (coordRicci γ x r j * riemPartial i (fun y ↦ ξ y r) x +
        coordRicci γ x i r * riemPartial j (fun y ↦ ξ y r) x +
        ξ x r * riemPartial r (fun y ↦ coordRicci γ y i j) x) := by rfl

/-- Linearized skew-Ricci Lie derivative $F_{ij} = \mathcal{L}(\xi)\varphi_{ij}$. -/
noncomputable def skewRicciLieDeriv {n : ℕ}
    (γ : (Fin n → ℝ) → Fin n → Fin n → Fin n → ℝ)
    (ξ : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) (i j : Fin n) : ℝ :=
  ∑ r, (coordSkewRicci γ x r j * riemPartial i (fun y ↦ ξ y r) x +
    coordSkewRicci γ x i r * riemPartial j (fun y ↦ ξ y r) x +
    ξ x r * riemPartial r (fun y ↦ coordSkewRicci γ y i j) x)

/-- Definitional unfolding of `skewRicciLieDeriv`. -/
theorem skewRicciLieDeriv_def {n : ℕ} (γ : (Fin n → ℝ) → Fin n → Fin n → Fin n → ℝ) :
    skewRicciLieDeriv γ = fun ξ x i j ↦
      ∑ r, (coordSkewRicci γ x r j * riemPartial i (fun y ↦ ξ y r) x +
        coordSkewRicci γ x i r * riemPartial j (fun y ↦ ξ y r) x +
        ξ x r * riemPartial r (fun y ↦ coordSkewRicci γ y i j) x) := by rfl

/-- Pointwise evaluation of `skewRicciLieDeriv`. -/
@[simp] theorem skewRicciLieDeriv_apply {n : ℕ}
    (γ : (Fin n → ℝ) → Fin n → Fin n → Fin n → ℝ)
    (ξ : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) (i j : Fin n) :
    skewRicciLieDeriv γ ξ x i j =
      ∑ r, (coordSkewRicci γ x r j * riemPartial i (fun y ↦ ξ y r) x +
        coordSkewRicci γ x i r * riemPartial j (fun y ↦ ξ y r) x +
        ξ x r * riemPartial r (fun y ↦ coordSkewRicci γ y i j) x) := by rfl

/-- Contraction identity $\sum_r R^r_{i,rj} = R_{ij}$. -/
theorem sum_riemannLieDeriv_eq_ricciLieDeriv {n : ℕ}
    {γ : (Fin n → ℝ) → Fin n → Fin n → Fin n → ℝ} (ξ : (Fin n → ℝ) → (Fin n → ℝ))
    {x : Fin n → ℝ} (i j : Fin n)
    (hdiff : ∀ k, DifferentiableAt ℝ (fun y ↦ coordRiemann γ y k i k j) x) :
    ∑ k, riemannLieDeriv γ ξ x k i k j = ricciLieDeriv γ ξ x i j := by
  simp only [riemannLieDeriv_apply, ricciLieDeriv_apply, Finset.sum_add_distrib]
  have hcancel :
      ∑ k, ∑ r, -(coordRiemann γ x r i k j * riemPartial r (fun y ↦ ξ y k) x) +
        ∑ k, ∑ r, coordRiemann γ x k i r j * riemPartial k (fun y ↦ ξ y r) x = 0 := by
    have hsw : ∑ k, ∑ r, coordRiemann γ x k i r j * riemPartial k (fun y ↦ ξ y r) x =
        ∑ k, ∑ r, coordRiemann γ x r i k j * riemPartial r (fun y ↦ ξ y k) x := Finset.sum_comm
    rw [hsw]; simp only [Finset.sum_neg_distrib, neg_add_cancel]
  have h1 : ∑ k, ∑ r, coordRiemann γ x k r k j * riemPartial i (fun y ↦ ξ y r) x =
      ∑ r, coordRicci γ x r j * riemPartial i (fun y ↦ ξ y r) x := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun r _ ↦ by
      rw [← Finset.sum_mul, coordRicci_apply]
  have h2 : ∑ k, ∑ r, coordRiemann γ x k i k r * riemPartial j (fun y ↦ ξ y r) x =
      ∑ r, coordRicci γ x i r * riemPartial j (fun y ↦ ξ y r) x := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun r _ ↦ by
      rw [← Finset.sum_mul, coordRicci_apply]
  have h3 : ∑ k, ∑ r, ξ x r * riemPartial r (fun y ↦ coordRiemann γ y k i k j) x =
      ∑ r, ξ x r * riemPartial r (fun y ↦ coordRicci γ y i j) x := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hsum : (fun y ↦ ∑ k, coordRiemann γ y k i k j) = fun y ↦ coordRicci γ y i j :=
      funext fun y ↦ (coordRicci_apply γ y i j).symm
    rw [← Finset.mul_sum, ← riemPartial_sum Finset.univ r fun k _ ↦ hdiff k, hsum]
  simp only [neg_mul] at hcancel ⊢; linarith

/-- Skew-symmetry identity $F_{ij} = R_{ij} - R_{ji}$ expressing the linearized skew-Ricci Lie
derivative as the antisymmetric part of the linearized Ricci Lie derivative. -/
theorem skewRicciLieDeriv_eq_ricciLieDeriv_sub {n : ℕ}
    {γ : (Fin n → ℝ) → Fin n → Fin n → Fin n → ℝ} (ξ : (Fin n → ℝ) → (Fin n → ℝ))
    {x : Fin n → ℝ} (i j : Fin n)
    (hij : DifferentiableAt ℝ (fun y ↦ coordRicci γ y i j) x)
    (hji : DifferentiableAt ℝ (fun y ↦ coordRicci γ y j i) x) :
    skewRicciLieDeriv γ ξ x i j = ricciLieDeriv γ ξ x i j - ricciLieDeriv γ ξ x j i := by
  simp only [skewRicciLieDeriv_apply, ricciLieDeriv_apply, coordSkewRicci_apply,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [riemPartial_sub r hij hji]; ring

/-- Trace Palatini prolongation identity: for $C^3$ vector field $\xi$ and $C^2$ symmetric
connection $\gamma$, $\partial_i \Gamma^r_{rj} - \partial_j \Gamma^r_{ri} = F_{ij}$. -/
theorem curl_sum_connMedolaghi_eq_skewRicciLieDeriv {n : ℕ}
    {γ : (Fin n → ℝ) → Fin n → Fin n → Fin n → ℝ} {ξ : (Fin n → ℝ) → (Fin n → ℝ)}
    {x : Fin n → ℝ} (hξ : ContDiffAt ℝ 3 ξ x)
    (hγ_symm : ∀ᶠ y in 𝓝 x, ∀ k a b, γ y k a b = γ y k b a)
    (hγ_diff : ∀ k l m, ContDiffAt ℝ 2 (fun y ↦ γ y k l m) x) (i j : Fin n) :
    riemPartial i (fun y ↦ ∑ r, connMedolaghi γ ξ y r r j) x -
      riemPartial j (fun y ↦ ∑ r, connMedolaghi γ ξ y r r i) x =
    skewRicciLieDeriv γ ξ x i j := by
  let A : Fin n → (Fin n → ℝ) → ℝ := fun a y ↦ ∑ s, γ y s s a
  have hA_c2 : ∀ a, ContDiffAt ℝ 2 (A a) x := fun a ↦ ContDiffAt.sum fun s _ ↦ hγ_diff s s a
  have hA_d : ∀ a, DifferentiableAt ℝ (A a) x := fun a ↦ (hA_c2 a).differentiableAt (by norm_num)
  have hA_d1 : ∀ a b, DifferentiableAt ℝ (riemPartial b (A a)) x := fun a b ↦
    (contDiffAt_riemPartial (m := 1) b (hA_c2 a) (by norm_num)).differentiableAt one_ne_zero
  have hξc : ∀ k, ContDiffAt ℝ 3 (fun y ↦ ξ y k) x := fun k ↦ contDiffAt_coord hξ k
  have hξ_d : ∀ k, DifferentiableAt ℝ (fun y ↦ ξ y k) x := fun k ↦
    (hξc k).differentiableAt (by norm_num)
  have hξ_c2 : ∀ k a, ContDiffAt ℝ 2 (riemPartial a (fun y ↦ ξ y k)) x := fun k a ↦
    contDiffAt_riemPartial a (hξc k) (by norm_num)
  have hξ_d1 : ∀ k a, DifferentiableAt ℝ (riemPartial a (fun y ↦ ξ y k)) x := fun k a ↦
    (hξ_c2 k a).differentiableAt (by norm_num)
  have hξ_d2 : ∀ k a b, DifferentiableAt ℝ (riemPartial b (riemPartial a (fun y ↦ ξ y k))) x :=
    fun k a b ↦
      (contDiffAt_riemPartial (m := 1) b (hξ_c2 k a) (by norm_num)).differentiableAt one_ne_zero
  have hγ_dn : ∀ s a, ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun z ↦ γ z s s a) y := fun s a ↦
    ((hγ_diff s s a).eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by norm_num)
  have htr : ∀ a, (fun y ↦ ∑ r, connMedolaghi γ ξ y r r a) =ᶠ[𝓝 x]
      fun y ↦ (∑ r, riemPartial r (riemPartial a (fun z ↦ ξ z r)) y) +
        (∑ r, A r y * riemPartial a (fun z ↦ ξ z r) y) +
        (∑ r, ξ y r * riemPartial r (A a) y) := fun a ↦
    (Filter.eventually_all.mpr fun s ↦ hγ_dn s a).mono fun y hy ↦ sum_connMedolaghi_trace a hy
  have hφ_eq : ∀ a b, (fun y ↦ coordSkewRicci γ y a b) =ᶠ[𝓝 x]
      fun y ↦ riemPartial a (A b) y - riemPartial b (A a) y := fun a b ↦
    ((eventually_eventually_nhds.mpr hγ_symm).and
      (Filter.eventually_all.mpr fun r ↦ Filter.eventually_all.mpr fun s ↦ hγ_dn r s)).mono
      fun y hy ↦ by
        dsimp only; have h := coordSkewRicci_eq_trace_and_curl hy.1 hy.2 a b; exact h.1.trans h.2
  have hpart : ∀ a b,
      riemPartial a (fun y ↦ ∑ r, connMedolaghi γ ξ y r r b) x =
        (∑ r, riemPartial a (riemPartial r (riemPartial b (fun z ↦ ξ z r))) x) +
        (∑ r, (riemPartial a (A r) x * riemPartial b (fun z ↦ ξ z r) x +
          A r x * riemPartial a (riemPartial b (fun z ↦ ξ z r)) x)) +
        (∑ r, (riemPartial a (fun z ↦ ξ z r) x * riemPartial r (A b) x +
          ξ x r * riemPartial a (riemPartial r (A b)) x)) := fun a b ↦ by
    have hd1 : DifferentiableAt ℝ
        (fun y ↦ ∑ r, riemPartial r (riemPartial b (fun z ↦ ξ z r)) y) x :=
      DifferentiableAt.fun_sum fun r _ ↦ hξ_d2 r b r
    have hd2 : DifferentiableAt ℝ (fun y ↦ ∑ r, A r y * riemPartial b (fun z ↦ ξ z r) y) x :=
      DifferentiableAt.fun_sum fun r _ ↦ (hA_d r).fun_mul (hξ_d1 r b)
    have hd3 : DifferentiableAt ℝ (fun y ↦ ∑ r, ξ y r * riemPartial r (A b) y) x :=
      DifferentiableAt.fun_sum fun r _ ↦ (hξ_d r).fun_mul (hA_d1 b r)
    rw [riemPartial_congr_nhds a (htr b), riemPartial_add a (hd1.fun_add hd2) hd3,
      riemPartial_add a hd1 hd2,
      riemPartial_sum Finset.univ a
        (f := fun r y ↦ riemPartial r (riemPartial b (fun z ↦ ξ z r)) y)
        fun r _ ↦ hξ_d2 r b r,
      riemPartial_sum Finset.univ a
        (f := fun r y ↦ A r y * riemPartial b (fun z ↦ ξ z r) y)
        fun r _ ↦ (hA_d r).fun_mul (hξ_d1 r b),
      riemPartial_sum Finset.univ a
        (f := fun r y ↦ ξ y r * riemPartial r (A b) y)
        fun r _ ↦ (hξ_d r).fun_mul (hA_d1 b r)]
    congr 1
    · congr 1; exact Finset.sum_congr rfl fun r _ ↦ riemPartial_mul a (hA_d r) (hξ_d1 r b)
    · exact Finset.sum_congr rfl fun r _ ↦ riemPartial_mul a (hξ_d r) (hA_d1 b r)
  rw [hpart i j, hpart j i, skewRicciLieDeriv_apply]
  have hsum3 : ∑ r, riemPartial i (riemPartial r (riemPartial j (fun z ↦ ξ z r))) x =
      ∑ r, riemPartial j (riemPartial r (riemPartial i (fun z ↦ ξ z r))) x :=
    Finset.sum_congr rfl fun r _ ↦ riemPartial_comm3 i r j (hξc r)
  have hAc : ∀ r,
      riemPartial i (riemPartial r (A j)) x - riemPartial j (riemPartial r (A i)) x =
        riemPartial r (fun y ↦ coordSkewRicci γ y i j) x := fun r ↦ by
    rw [riemPartial_congr_nhds r (hφ_eq i j), riemPartial_sub r (hA_d1 j i) (hA_d1 i j),
      riemPartial_comm i r (hA_c2 j), riemPartial_comm j r (hA_c2 i)]
  have hmain :
      ((∑ r, (riemPartial i (A r) x * riemPartial j (fun z ↦ ξ z r) x +
          A r x * riemPartial i (riemPartial j (fun z ↦ ξ z r)) x)) +
        ∑ r, (riemPartial i (fun z ↦ ξ z r) x * riemPartial r (A j) x +
          ξ x r * riemPartial i (riemPartial r (A j)) x)) -
      ((∑ r, (riemPartial j (A r) x * riemPartial i (fun z ↦ ξ z r) x +
          A r x * riemPartial j (riemPartial i (fun z ↦ ξ z r)) x)) +
        ∑ r, (riemPartial j (fun z ↦ ξ z r) x * riemPartial r (A i) x +
          ξ x r * riemPartial j (riemPartial r (A i)) x)) =
      ∑ r, (coordSkewRicci γ x r j * riemPartial i (fun y ↦ ξ y r) x +
        coordSkewRicci γ x i r * riemPartial j (fun y ↦ ξ y r) x +
        ξ x r * riemPartial r (fun y ↦ coordSkewRicci γ y i j) x) := by
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hφ1 : coordSkewRicci γ x r j = riemPartial r (A j) x - riemPartial j (A r) x :=
      (hφ_eq r j).self_of_nhds
    have hφ2 : coordSkewRicci γ x i r = riemPartial i (A r) x - riemPartial r (A i) x :=
      (hφ_eq i r).self_of_nhds
    rw [riemPartial_comm i j ((hξc r).of_le (by norm_num)), hφ1, hφ2, ← hAc r]; ring
  linarith

end Papers.arxiv_2105_15126

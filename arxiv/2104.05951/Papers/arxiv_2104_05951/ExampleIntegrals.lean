module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. R. W. Quispel, D. I. McLaren, C.
   Evripidou, "Deducing properties of ODEs from their discretization", arXiv:2104.05951 (v1),
   https://arxiv.org/abs/2104.05951. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_05951.ExampleDarboux

/-!
# Exponential Trajectory Ratios, Rational First Integrals, and Functional Independence

Formalization under standard Lean axioms of the invariant Darboux hyperplanes, exponential
trajectory ratio laws (Eqs. 15–17), rational first integrals `firstIntegral1` and
`firstIntegral2` (Eqs. 18–19), Goriely power-product representation (`darbouxZPowProd`), and
functional independence off the equilibrium and Darboux hyperplanes for the 3D benchmark ODE of
G. R. W. Quispel, D. I. McLaren, and C. Evripidou (`arXiv:2104.05951v1`).

## Main declarations

- **Invariant Darboux hyperplanes and exponential trajectory ratios**:
  `darbouxP1_ne_zero_iff`–`darbouxP4_ne_zero_iff`,
  `darbouxP1_ne_zero_iff_zero`–`darbouxP4_ne_zero_iff_zero`, and
  `darbouxP1_div_darbouxP2_trajectory`–`darbouxP1_div_darbouxP4_trajectory` along integral curves
  `IsIntegralCurveOn γ (fun _ ↦ exampleOde) J`.
- **Rational first integrals and Goriely power products**: `firstIntegral1`, `firstIntegral2`,
  `exampleDarbouxTuple`, `exampleCofactorTuple`, `firstIntegral1_eq_darbouxZPowProd`,
  `darbouxZPowCofactor_firstIntegral1`, `firstIntegral2_eq_darbouxZPowProd`,
  `darbouxZPowCofactor_firstIntegral2`, `isContinuousDarbouxOn_firstIntegral1`,
  `isContinuousDarbouxOn_firstIntegral2`, `firstIntegral1_trajectory_eq`, and
  `firstIntegral2_trajectory_eq`.
- **Functional independence**: `crossProduct_fderiv_firstIntegrals`,
  `linearIndependent_fderiv_firstIntegrals`, and `integrability_witness_exampleOde`.

## Source correspondence

- `main.tex` (`arXiv:2104.05951v1`):
  - Section 4, Eqs. (15)–(19) (lines 188–199).

## Formalization notes

None.
-/

public section

open Set
open scoped BigOperators Topology

namespace Papers.arxiv_2104_05951

noncomputable section

/-! ### 1. Invariant Hyperplanes and Exponential Trajectory Ratios -/

section ExponentialTrajectoryRatios

private lemma darboux_ne_zero_iff_of_cont {p cbar : (Fin 3 → ℝ) → ℝ}
    (hp : IsContinuousDarbouxOn exampleOde Set.univ p cbar) (hc : Continuous cbar)
    {J : Set ℝ} (hJ : J.OrdConnected) {γ : ℝ → (Fin 3 → ℝ)}
    (hγ : IsIntegralCurveOn γ (fun _ ↦ exampleOde) J) {t₀ t : ℝ}
    (ht₀ : t₀ ∈ J) (ht : t ∈ J) : p (γ t) ≠ 0 ↔ p (γ t₀) ≠ 0 :=
  hp.ne_zero_iff hJ (hc.comp_continuousOn fun s hs ↦ (hγ s hs).continuousWithinAt)
    hγ (fun _ _ ↦ Set.mem_univ _) ht₀ ht

/-- Two-time nonvanishing equivalence for `darbouxP1` along any integral curve on `J`. -/
theorem darbouxP1_ne_zero_iff {J : Set ℝ} (hJ : J.OrdConnected) {γ : ℝ → (Fin 3 → ℝ)}
    (hγ : IsIntegralCurveOn γ (fun _ ↦ exampleOde) J) {t₀ t : ℝ}
    (ht₀ : t₀ ∈ J) (ht : t ∈ J) : darbouxP1 (γ t) ≠ 0 ↔ darbouxP1 (γ t₀) ≠ 0 :=
  darboux_ne_zero_iff_of_cont isContinuousDarbouxOn_darbouxP1 continuous_contCofactor1 hJ hγ ht₀ ht

/-- Two-time nonvanishing equivalence for `darbouxP2` along any integral curve on `J`. -/
theorem darbouxP2_ne_zero_iff {J : Set ℝ} (hJ : J.OrdConnected) {γ : ℝ → (Fin 3 → ℝ)}
    (hγ : IsIntegralCurveOn γ (fun _ ↦ exampleOde) J) {t₀ t : ℝ}
    (ht₀ : t₀ ∈ J) (ht : t ∈ J) : darbouxP2 (γ t) ≠ 0 ↔ darbouxP2 (γ t₀) ≠ 0 :=
  darboux_ne_zero_iff_of_cont isContinuousDarbouxOn_darbouxP2 continuous_contCofactor2 hJ hγ ht₀ ht

/-- Two-time nonvanishing equivalence for `darbouxP3` along any integral curve on `J`. -/
theorem darbouxP3_ne_zero_iff {J : Set ℝ} (hJ : J.OrdConnected) {γ : ℝ → (Fin 3 → ℝ)}
    (hγ : IsIntegralCurveOn γ (fun _ ↦ exampleOde) J) {t₀ t : ℝ}
    (ht₀ : t₀ ∈ J) (ht : t ∈ J) : darbouxP3 (γ t) ≠ 0 ↔ darbouxP3 (γ t₀) ≠ 0 :=
  darboux_ne_zero_iff_of_cont isContinuousDarbouxOn_darbouxP3 continuous_contCofactor3 hJ hγ ht₀ ht

/-- Two-time nonvanishing equivalence for `darbouxP4` along any integral curve on `J`. -/
theorem darbouxP4_ne_zero_iff {J : Set ℝ} (hJ : J.OrdConnected) {γ : ℝ → (Fin 3 → ℝ)}
    (hγ : IsIntegralCurveOn γ (fun _ ↦ exampleOde) J) {t₀ t : ℝ}
    (ht₀ : t₀ ∈ J) (ht : t ∈ J) : darbouxP4 (γ t) ≠ 0 ↔ darbouxP4 (γ t₀) ≠ 0 :=
  darboux_ne_zero_iff_of_cont isContinuousDarbouxOn_darbouxP4 continuous_contCofactor4 hJ hγ ht₀ ht

/-- Initial-time nonvanishing propagation `darbouxP1 (γ t) ≠ 0 ↔ darbouxP1 (γ 0) ≠ 0`. -/
theorem darbouxP1_ne_zero_iff_zero {J : Set ℝ} (hJ : J.OrdConnected) {γ : ℝ → (Fin 3 → ℝ)}
    (hγ : IsIntegralCurveOn γ (fun _ ↦ exampleOde) J) (h0 : (0 : ℝ) ∈ J)
    {t : ℝ} (ht : t ∈ J) : darbouxP1 (γ t) ≠ 0 ↔ darbouxP1 (γ 0) ≠ 0 :=
  darbouxP1_ne_zero_iff hJ hγ h0 ht

/-- Initial-time nonvanishing propagation `darbouxP2 (γ t) ≠ 0 ↔ darbouxP2 (γ 0) ≠ 0`. -/
theorem darbouxP2_ne_zero_iff_zero {J : Set ℝ} (hJ : J.OrdConnected) {γ : ℝ → (Fin 3 → ℝ)}
    (hγ : IsIntegralCurveOn γ (fun _ ↦ exampleOde) J) (h0 : (0 : ℝ) ∈ J)
    {t : ℝ} (ht : t ∈ J) : darbouxP2 (γ t) ≠ 0 ↔ darbouxP2 (γ 0) ≠ 0 :=
  darbouxP2_ne_zero_iff hJ hγ h0 ht

/-- Initial-time nonvanishing propagation `darbouxP3 (γ t) ≠ 0 ↔ darbouxP3 (γ 0) ≠ 0`. -/
theorem darbouxP3_ne_zero_iff_zero {J : Set ℝ} (hJ : J.OrdConnected) {γ : ℝ → (Fin 3 → ℝ)}
    (hγ : IsIntegralCurveOn γ (fun _ ↦ exampleOde) J) (h0 : (0 : ℝ) ∈ J)
    {t : ℝ} (ht : t ∈ J) : darbouxP3 (γ t) ≠ 0 ↔ darbouxP3 (γ 0) ≠ 0 :=
  darbouxP3_ne_zero_iff hJ hγ h0 ht

/-- Initial-time nonvanishing propagation `darbouxP4 (γ t) ≠ 0 ↔ darbouxP4 (γ 0) ≠ 0`. -/
theorem darbouxP4_ne_zero_iff_zero {J : Set ℝ} (hJ : J.OrdConnected) {γ : ℝ → (Fin 3 → ℝ)}
    (hγ : IsIntegralCurveOn γ (fun _ ↦ exampleOde) J) (h0 : (0 : ℝ) ∈ J)
    {t : ℝ} (ht : t ∈ J) : darbouxP4 (γ t) ≠ 0 ↔ darbouxP4 (γ 0) ≠ 0 :=
  darbouxP4_ne_zero_iff hJ hγ h0 ht

private lemma fderiv_div_apply {A B : (Fin 3 → ℝ) → ℝ} {A' B' : (Fin 3 → ℝ) →L[ℝ] ℝ}
    {u : Fin 3 → ℝ} (hA : HasFDerivAt A A' u) (hB : HasFDerivAt B B' u) (hB0 : B u ≠ 0)
    (w : Fin 3 → ℝ) :
    fderiv ℝ (fun v ↦ A v / B v) u w = (A' w * B u - A u * B' w) / (B u ^ 2) := by
  have hq : DifferentiableAt ℝ (fun v ↦ A v / B v) u := by
    convert hA.differentiableAt.mul ((differentiableAt_inv hB0).comp u hB.differentiableAt) using 1
    ext v; exact div_eq_mul_inv (A v) (B v)
  have hev : (fun v ↦ (A v / B v) * B v) =ᶠ[𝓝 u] A := by
    filter_upwards [hB.continuousAt.eventually_ne hB0] with v hv using div_mul_cancel₀ (A v) hv
  have hprod : HasFDerivAt A
      ((A u / B u) • B' + B u • fderiv ℝ (fun v ↦ A v / B v) u) u := by
    refine ((hq.hasFDerivAt.mul hB).congr_of_eventuallyEq hev.symm).congr_fderiv ?_
    ext z; simp
  have heq := DFunLike.congr_fun (hprod.unique hA) w
  simp only [add_apply, smul_apply, smul_eq_mul] at heq
  field_simp [hB0] at heq ⊢; linarith

private lemma isContinuousDarbouxOn_div {f : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {p₁ p₂ c₁ c₂ : (Fin 3 → ℝ) → ℝ}
    (hp₁ : IsContinuousDarbouxOn f Set.univ p₁ c₁)
    (hp₂ : IsContinuousDarbouxOn f Set.univ p₂ c₂) :
    IsContinuousDarbouxOn f { u | p₂ u ≠ 0 } (fun u ↦ p₁ u / p₂ u)
      (fun u ↦ c₁ u - c₂ u) := by
  refine isContinuousDarbouxOn_iff.mpr fun u (hu : p₂ u ≠ 0) ↦ ?_
  obtain ⟨hd₁, hl₁⟩ := isContinuousDarbouxOn_iff.mp hp₁ u (Set.mem_univ u)
  obtain ⟨hd₂, hl₂⟩ := isContinuousDarbouxOn_iff.mp hp₂ u (Set.mem_univ u)
  have hq : DifferentiableAt ℝ (fun v ↦ p₁ v / p₂ v) u := by
    convert hd₁.mul ((differentiableAt_inv hu).comp u hd₂) using 1
    ext v; exact div_eq_mul_inv (p₁ v) (p₂ v)
  refine ⟨hq, ?_⟩
  rw [lieDeriv_apply, fderiv_div_apply hd₁.hasFDerivAt hd₂.hasFDerivAt hu (f u),
    ← lieDeriv_apply, ← lieDeriv_apply, hl₁, hl₂]
  field_simp [hu]

/-- Exponential trajectory ratio law for `darbouxP1 / darbouxP2` requiring only
`darbouxP2 (γ 0) ≠ 0`. -/
theorem darbouxP1_div_darbouxP2_trajectory {J : Set ℝ} (hJ : J.OrdConnected)
    {γ : ℝ → (Fin 3 → ℝ)} (hγ : IsIntegralCurveOn γ (fun _ ↦ exampleOde) J)
    (h0 : (0 : ℝ) ∈ J) {t : ℝ} (ht : t ∈ J) (hP2 : darbouxP2 (γ 0) ≠ 0) :
    darbouxP1 (γ t) / darbouxP2 (γ t) =
      (darbouxP1 (γ 0) / darbouxP2 (γ 0)) * Real.exp (3 * t) :=
  (isContinuousDarbouxOn_div isContinuousDarbouxOn_darbouxP1
    isContinuousDarbouxOn_darbouxP2).eq_mul_exp_const
    hJ (fun u _ ↦ contCofactor1_sub_contCofactor2 u) hγ
    (fun _ hs ↦ (darbouxP2_ne_zero_iff_zero hJ hγ h0 hs).mpr hP2) h0 ht

/-- Exponential trajectory ratio law for `darbouxP1 / darbouxP3` requiring only
`darbouxP3 (γ 0) ≠ 0`. -/
theorem darbouxP1_div_darbouxP3_trajectory {J : Set ℝ} (hJ : J.OrdConnected)
    {γ : ℝ → (Fin 3 → ℝ)} (hγ : IsIntegralCurveOn γ (fun _ ↦ exampleOde) J)
    (h0 : (0 : ℝ) ∈ J) {t : ℝ} (ht : t ∈ J) (hP3 : darbouxP3 (γ 0) ≠ 0) :
    darbouxP1 (γ t) / darbouxP3 (γ t) =
      (darbouxP1 (γ 0) / darbouxP3 (γ 0)) * Real.exp t := by
  simpa only [one_mul] using
    (isContinuousDarbouxOn_div isContinuousDarbouxOn_darbouxP1
      isContinuousDarbouxOn_darbouxP3).eq_mul_exp_const
      hJ (fun u _ ↦ contCofactor1_sub_contCofactor3 u) hγ
      (fun _ hs ↦ (darbouxP3_ne_zero_iff_zero hJ hγ h0 hs).mpr hP3) h0 ht

/-- Exponential trajectory ratio law for `darbouxP1 / darbouxP4` requiring only
`darbouxP4 (γ 0) ≠ 0`. -/
theorem darbouxP1_div_darbouxP4_trajectory {J : Set ℝ} (hJ : J.OrdConnected)
    {γ : ℝ → (Fin 3 → ℝ)} (hγ : IsIntegralCurveOn γ (fun _ ↦ exampleOde) J)
    (h0 : (0 : ℝ) ∈ J) {t : ℝ} (ht : t ∈ J) (hP4 : darbouxP4 (γ 0) ≠ 0) :
    darbouxP1 (γ t) / darbouxP4 (γ t) =
      (darbouxP1 (γ 0) / darbouxP4 (γ 0)) * Real.exp (2 * t) :=
  (isContinuousDarbouxOn_div isContinuousDarbouxOn_darbouxP1
    isContinuousDarbouxOn_darbouxP4).eq_mul_exp_const
    hJ (fun u _ ↦ contCofactor1_sub_contCofactor4 u) hγ
    (fun _ hs ↦ (darbouxP4_ne_zero_iff_zero hJ hγ h0 hs).mpr hP4) h0 ht

end ExponentialTrajectoryRatios

/-! ### 2. Rational First Integrals and Functional Independence -/

section FirstIntegralsAndIndependence

/-- First rational first integral `P₃² / (P₁ P₄)` of `exampleOde`. -/
@[expose] def firstIntegral1 (u : Fin 3 → ℝ) : ℝ :=
  darbouxP3 u ^ 2 / (darbouxP1 u * darbouxP4 u)
lemma firstIntegral1_def :
    firstIntegral1 = fun u ↦ darbouxP3 u ^ 2 / (darbouxP1 u * darbouxP4 u) := rfl
@[simp, grind =] lemma firstIntegral1_apply (u : Fin 3 → ℝ) :
    firstIntegral1 u = darbouxP3 u ^ 2 / (darbouxP1 u * darbouxP4 u) := rfl

/-- Explicit coordinate formula `y² / ((z - y - 3) (x + y + z - 1))` for `firstIntegral1`. -/
theorem firstIntegral1_eq_coord (u : Fin 3 → ℝ) :
    firstIntegral1 u = u 1 ^ 2 / ((u 2 - u 1 - 3) * (u 0 + u 1 + u 2 - 1)) := rfl

/-- Second rational first integral `(P₃ P₄) / (P₁ P₂)` of `exampleOde`. -/
@[expose] def firstIntegral2 (u : Fin 3 → ℝ) : ℝ :=
  (darbouxP3 u * darbouxP4 u) / (darbouxP1 u * darbouxP2 u)
lemma firstIntegral2_def :
    firstIntegral2 = fun u ↦ (darbouxP3 u * darbouxP4 u) / (darbouxP1 u * darbouxP2 u) := rfl
@[simp, grind =] lemma firstIntegral2_apply (u : Fin 3 → ℝ) :
    firstIntegral2 u = (darbouxP3 u * darbouxP4 u) / (darbouxP1 u * darbouxP2 u) := rfl

/-- Explicit coordinate formula `(y (x + y + z - 1)) / ((z - y - 3) (2z + y))` for
`firstIntegral2`. -/
theorem firstIntegral2_eq_coord (u : Fin 3 → ℝ) :
    firstIntegral2 u = (u 1 * (u 0 + u 1 + u 2 - 1)) / ((u 2 - u 1 - 3) * (2 * u 2 + u 1)) := rfl

/-- Four-tuple `![darbouxP1, darbouxP2, darbouxP3, darbouxP4]` of affine Darboux functions. -/
@[expose] def exampleDarbouxTuple : Fin 4 → (Fin 3 → ℝ) → ℝ :=
  ![darbouxP1, darbouxP2, darbouxP3, darbouxP4]
lemma exampleDarbouxTuple_def :
    exampleDarbouxTuple = ![darbouxP1, darbouxP2, darbouxP3, darbouxP4] := rfl
@[simp, grind =] lemma exampleDarbouxTuple_apply (i : Fin 4) :
    exampleDarbouxTuple i = (![darbouxP1, darbouxP2, darbouxP3, darbouxP4] : Fin 4 → _) i := rfl

/-- Four-tuple `![contCofactor1, contCofactor2, contCofactor3, contCofactor4]` of continuous
cofactor functions. -/
@[expose] def exampleCofactorTuple : Fin 4 → (Fin 3 → ℝ) → ℝ :=
  ![contCofactor1, contCofactor2, contCofactor3, contCofactor4]
lemma exampleCofactorTuple_def :
    exampleCofactorTuple = ![contCofactor1, contCofactor2, contCofactor3, contCofactor4] := rfl
@[simp, grind =] lemma exampleCofactorTuple_apply (i : Fin 4) :
    exampleCofactorTuple i =
      (![contCofactor1, contCofactor2, contCofactor3, contCofactor4] : Fin 4 → _) i := rfl

/-- Representation of `firstIntegral1` via Goriely's `darbouxZPowProd` with `![-1, 0, 2, -1]`. -/
theorem firstIntegral1_eq_darbouxZPowProd (u : Fin 3 → ℝ) :
    firstIntegral1 u = darbouxZPowProd exampleDarbouxTuple ![-1, 0, 2, -1] u := by
  simp [Fin.prod_univ_four, div_eq_mul_inv]; ring

/-- Vanishing of `darbouxZPowCofactor` for the exponent vector `![-1, 0, 2, -1]`. -/
theorem darbouxZPowCofactor_firstIntegral1 (u : Fin 3 → ℝ) :
    darbouxZPowCofactor exampleCofactorTuple ![-1, 0, 2, -1] u = 0 := by
  simp [Fin.sum_univ_four]; ring

/-- Representation of `firstIntegral2` via Goriely's `darbouxZPowProd` with `![-1, -1, 1, 1]`. -/
theorem firstIntegral2_eq_darbouxZPowProd (u : Fin 3 → ℝ) :
    firstIntegral2 u = darbouxZPowProd exampleDarbouxTuple ![-1, -1, 1, 1] u := by
  simp [Fin.prod_univ_four, div_eq_mul_inv]; ring

/-- Vanishing of `darbouxZPowCofactor` for the exponent vector `![-1, -1, 1, 1]`. -/
theorem darbouxZPowCofactor_firstIntegral2 (u : Fin 3 → ℝ) :
    darbouxZPowCofactor exampleCofactorTuple ![-1, -1, 1, 1] u = 0 := by
  simp [Fin.sum_univ_four]; ring

private lemma isContinuousDarbouxOn_mul_univ {f : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {p₁ p₂ c₁ c₂ : (Fin 3 → ℝ) → ℝ}
    (h₁ : IsContinuousDarbouxOn f Set.univ p₁ c₁)
    (h₂ : IsContinuousDarbouxOn f Set.univ p₂ c₂) :
    IsContinuousDarbouxOn f Set.univ (fun u ↦ p₁ u * p₂ u) (fun u ↦ c₁ u + c₂ u) := by
  refine isContinuousDarbouxOn_iff.mpr fun u hu ↦ ?_
  obtain ⟨hd₁, hl₁⟩ := isContinuousDarbouxOn_iff.mp h₁ u hu
  obtain ⟨hd₂, hl₂⟩ := isContinuousDarbouxOn_iff.mp h₂ u hu
  exact ⟨hd₁.mul hd₂, by rw [lieDeriv_mul f _ _ u hd₁ hd₂, hl₁, hl₂]; ring⟩

/-- Continuous Darboux property of `firstIntegral1` with zero cofactor on
`{ u | darbouxP1 u ≠ 0 ∧ darbouxP4 u ≠ 0 }`. -/
theorem isContinuousDarbouxOn_firstIntegral1 :
    IsContinuousDarbouxOn exampleOde { u | darbouxP1 u ≠ 0 ∧ darbouxP4 u ≠ 0 }
      firstIntegral1 (fun _ ↦ 0) := by
  have hnum : IsContinuousDarbouxOn exampleOde Set.univ (fun u ↦ darbouxP3 u ^ 2)
      (fun u ↦ contCofactor3 u + contCofactor3 u) := by
    convert isContinuousDarbouxOn_mul_univ isContinuousDarbouxOn_darbouxP3
      isContinuousDarbouxOn_darbouxP3 using 2
    exact sq _
  have hquot := isContinuousDarbouxOn_div hnum
    (isContinuousDarbouxOn_mul_univ isContinuousDarbouxOn_darbouxP1 isContinuousDarbouxOn_darbouxP4)
  refine isContinuousDarbouxOn_iff.mpr fun u ⟨hP1, hP4⟩ ↦ ?_
  obtain ⟨hd, hl⟩ := isContinuousDarbouxOn_iff.mp hquot u (mul_ne_zero hP1 hP4)
  have hzero : (contCofactor3 u + contCofactor3 u) - (contCofactor1 u + contCofactor4 u) = 0 := by
    simp only [contCofactor1_apply, contCofactor3_apply, contCofactor4_apply]; ring
  exact ⟨hd, by simpa only [firstIntegral1_def, hzero, zero_mul] using hl⟩

/-- Differentiability of `firstIntegral1` when `darbouxP1 u ≠ 0` and `darbouxP4 u ≠ 0`. -/
theorem differentiableAt_firstIntegral1 {u : Fin 3 → ℝ}
    (hP1 : darbouxP1 u ≠ 0) (hP4 : darbouxP4 u ≠ 0) : DifferentiableAt ℝ firstIntegral1 u :=
  (isContinuousDarbouxOn_iff.mp isContinuousDarbouxOn_firstIntegral1 u ⟨hP1, hP4⟩).1

/-- Zero Lie derivative of `firstIntegral1` when `darbouxP1 u ≠ 0` and `darbouxP4 u ≠ 0`. -/
theorem lieDeriv_firstIntegral1 {u : Fin 3 → ℝ}
    (hP1 : darbouxP1 u ≠ 0) (hP4 : darbouxP4 u ≠ 0) : lieDeriv exampleOde firstIntegral1 u = 0 := by
  simpa only [zero_mul] using
    (isContinuousDarbouxOn_iff.mp isContinuousDarbouxOn_firstIntegral1 u ⟨hP1, hP4⟩).2

/-- Continuous Darboux property of `firstIntegral2` with zero cofactor on
`{ u | darbouxP1 u ≠ 0 ∧ darbouxP2 u ≠ 0 }`. -/
theorem isContinuousDarbouxOn_firstIntegral2 :
    IsContinuousDarbouxOn exampleOde { u | darbouxP1 u ≠ 0 ∧ darbouxP2 u ≠ 0 }
      firstIntegral2 (fun _ ↦ 0) := by
  have hquot := isContinuousDarbouxOn_div
    (isContinuousDarbouxOn_mul_univ isContinuousDarbouxOn_darbouxP3 isContinuousDarbouxOn_darbouxP4)
    (isContinuousDarbouxOn_mul_univ isContinuousDarbouxOn_darbouxP1 isContinuousDarbouxOn_darbouxP2)
  refine isContinuousDarbouxOn_iff.mpr fun u ⟨hP1, hP2⟩ ↦ ?_
  obtain ⟨hd, hl⟩ := isContinuousDarbouxOn_iff.mp hquot u (mul_ne_zero hP1 hP2)
  have hzero : (contCofactor3 u + contCofactor4 u) - (contCofactor1 u + contCofactor2 u) = 0 := by
    simp only [contCofactor1_apply, contCofactor2_apply, contCofactor3_apply, contCofactor4_apply]
    ring
  exact ⟨hd, by simpa only [firstIntegral2_def, hzero, zero_mul] using hl⟩

/-- Differentiability of `firstIntegral2` when `darbouxP1 u ≠ 0` and `darbouxP2 u ≠ 0`. -/
theorem differentiableAt_firstIntegral2 {u : Fin 3 → ℝ}
    (hP1 : darbouxP1 u ≠ 0) (hP2 : darbouxP2 u ≠ 0) : DifferentiableAt ℝ firstIntegral2 u :=
  (isContinuousDarbouxOn_iff.mp isContinuousDarbouxOn_firstIntegral2 u ⟨hP1, hP2⟩).1

/-- Zero Lie derivative of `firstIntegral2` when `darbouxP1 u ≠ 0` and `darbouxP2 u ≠ 0`. -/
theorem lieDeriv_firstIntegral2 {u : Fin 3 → ℝ}
    (hP1 : darbouxP1 u ≠ 0) (hP2 : darbouxP2 u ≠ 0) : lieDeriv exampleOde firstIntegral2 u = 0 := by
  simpa only [zero_mul] using
    (isContinuousDarbouxOn_iff.mp isContinuousDarbouxOn_firstIntegral2 u ⟨hP1, hP2⟩).2

/-- Conservation of `firstIntegral1` along any integral curve on `J` when `darbouxP1 (γ t₀) ≠ 0`
and `darbouxP4 (γ t₀) ≠ 0`. -/
theorem firstIntegral1_trajectory_eq {J : Set ℝ} (hJ : J.OrdConnected) {γ : ℝ → (Fin 3 → ℝ)}
    (hγ : IsIntegralCurveOn γ (fun _ ↦ exampleOde) J) {t₀ t : ℝ}
    (ht₀ : t₀ ∈ J) (ht : t ∈ J) (hP1 : darbouxP1 (γ t₀) ≠ 0) (hP4 : darbouxP4 (γ t₀) ≠ 0) :
    firstIntegral1 (γ t) = firstIntegral1 (γ t₀) :=
  isContinuousDarbouxOn_firstIntegral1.first_integral hJ (fun _ _ ↦ rfl) hγ
    (fun _ hs ↦ ⟨(darbouxP1_ne_zero_iff hJ hγ ht₀ hs).mpr hP1,
      (darbouxP4_ne_zero_iff hJ hγ ht₀ hs).mpr hP4⟩)
    ht₀ ht

/-- Conservation of `firstIntegral2` along any integral curve on `J` when `darbouxP1 (γ t₀) ≠ 0`
and `darbouxP2 (γ t₀) ≠ 0`. -/
theorem firstIntegral2_trajectory_eq {J : Set ℝ} (hJ : J.OrdConnected) {γ : ℝ → (Fin 3 → ℝ)}
    (hγ : IsIntegralCurveOn γ (fun _ ↦ exampleOde) J) {t₀ t : ℝ}
    (ht₀ : t₀ ∈ J) (ht : t ∈ J) (hP1 : darbouxP1 (γ t₀) ≠ 0) (hP2 : darbouxP2 (γ t₀) ≠ 0) :
    firstIntegral2 (γ t) = firstIntegral2 (γ t₀) :=
  isContinuousDarbouxOn_firstIntegral2.first_integral hJ (fun _ _ ↦ rfl) hγ
    (fun _ hs ↦ ⟨(darbouxP1_ne_zero_iff hJ hγ ht₀ hs).mpr hP1,
      (darbouxP2_ne_zero_iff hJ hγ ht₀ hs).mpr hP2⟩)
    ht₀ ht

private lemma hasFDerivAt_darbouxP1 (u : Fin 3 → ℝ) :
    HasFDerivAt darbouxP1
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2 -
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1) u :=
  (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2 -
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1).hasFDerivAt (x := u)).sub
    (hasFDerivAt_const (3 : ℝ) u)).congr_fderiv (sub_zero _)

private lemma hasFDerivAt_darbouxP2 (u : Fin 3 → ℝ) :
    HasFDerivAt darbouxP2
      ((2 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2 +
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1) u :=
  ((2 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2 +
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1).hasFDerivAt (x := u)

private lemma hasFDerivAt_darbouxP3 (u : Fin 3 → ℝ) :
    HasFDerivAt darbouxP3 (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1) u :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1).hasFDerivAt (x := u)

private lemma hasFDerivAt_darbouxP4 (u : Fin 3 → ℝ) :
    HasFDerivAt darbouxP4
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0 +
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1 +
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2) u :=
  (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0 +
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1 +
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2).hasFDerivAt (x := u)).sub
    (hasFDerivAt_const (1 : ℝ) u)).congr_fderiv (sub_zero _)

private lemma fderiv_firstIntegral1_apply {u : Fin 3 → ℝ}
    (hP1 : darbouxP1 u ≠ 0) (hP4 : darbouxP4 u ≠ 0) (w : Fin 3 → ℝ) :
    fderiv ℝ firstIntegral1 u w =
      ((2 * darbouxP3 u * w 1) * (darbouxP1 u * darbouxP4 u) -
        darbouxP3 u ^ 2 *
          (darbouxP1 u * (w 0 + w 1 + w 2) + darbouxP4 u * (w 2 - w 1))) /
        (darbouxP1 u * darbouxP4 u) ^ 2 := by
  have hnum : HasFDerivAt (fun v ↦ darbouxP3 v ^ 2)
      ((darbouxP3 u + darbouxP3 u) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1) u := by
    convert (hasFDerivAt_darbouxP3 u).mul (hasFDerivAt_darbouxP3 u) using 1
    · ext v; exact sq (darbouxP3 v)
    · ext z; simp [add_mul]
  change fderiv ℝ (fun v ↦ darbouxP3 v ^ 2 / ((darbouxP1 * darbouxP4) v)) u w = _
  rw [fderiv_div_apply hnum ((hasFDerivAt_darbouxP1 u).mul (hasFDerivAt_darbouxP4 u))
    (mul_ne_zero hP1 hP4) w]
  congr 1
  simp only [Pi.mul_apply, add_apply, sub_apply, smul_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul]; ring

private lemma fderiv_firstIntegral2_apply {u : Fin 3 → ℝ}
    (hP1 : darbouxP1 u ≠ 0) (hP2 : darbouxP2 u ≠ 0) (w : Fin 3 → ℝ) :
    fderiv ℝ firstIntegral2 u w =
      ((darbouxP3 u * (w 0 + w 1 + w 2) + darbouxP4 u * w 1) *
          (darbouxP1 u * darbouxP2 u) -
        (darbouxP3 u * darbouxP4 u) *
          (darbouxP1 u * (2 * w 2 + w 1) + darbouxP2 u * (w 2 - w 1))) /
        (darbouxP1 u * darbouxP2 u) ^ 2 := by
  change fderiv ℝ (fun v ↦ ((darbouxP3 * darbouxP4) v) / ((darbouxP1 * darbouxP2) v)) u w = _
  rw [fderiv_div_apply ((hasFDerivAt_darbouxP3 u).mul (hasFDerivAt_darbouxP4 u))
    ((hasFDerivAt_darbouxP1 u).mul (hasFDerivAt_darbouxP2 u)) (mul_ne_zero hP1 hP2) w]
  congr 1

/-- Three-dimensional Jacobi cross-product identity: wherever all four Darboux polynomials are
nonzero, the cross product of the coordinate gradients of `firstIntegral1` and `firstIntegral2` is
a nonvanishing scalar multiple of `exampleOde u`. -/
theorem crossProduct_fderiv_firstIntegrals {u : Fin 3 → ℝ}
    (hP1 : darbouxP1 u ≠ 0) (hP2 : darbouxP2 u ≠ 0)
    (hP3 : darbouxP3 u ≠ 0) (hP4 : darbouxP4 u ≠ 0) :
    let g₁ : Fin 3 → ℝ := fun i ↦ fderiv ℝ firstIntegral1 u (Pi.single i 1)
    let g₂ : Fin 3 → ℝ := fun i ↦ fderiv ℝ firstIntegral2 u (Pi.single i 1)
    ![g₁ 1 * g₂ 2 - g₁ 2 * g₂ 1, g₁ 2 * g₂ 0 - g₁ 0 * g₂ 2, g₁ 0 * g₂ 1 - g₁ 1 * g₂ 0] =
      ((-6 * darbouxP3 u ^ 2) /
        (darbouxP1 u ^ 3 * darbouxP2 u ^ 2 * darbouxP4 u)) • exampleOde u := by
  intro g₁ g₂; ext k
  fin_cases k <;>
    dsimp only [g₁, g₂] <;>
    simp [-darbouxP1_apply, -darbouxP2_apply, -darbouxP3_apply, -darbouxP4_apply,
      fderiv_firstIntegral1_apply hP1 hP4, fderiv_firstIntegral2_apply hP1 hP2] <;>
    field_simp [hP1, hP2, hP3, hP4] <;>
    simp only [darbouxP1_apply, darbouxP2_apply, darbouxP3_apply, darbouxP4_apply] <;>
    ring

/-- Functional independence of `firstIntegral1` and `firstIntegral2`: at every non-equilibrium
state `u` (`exampleOde u ≠ 0`) off the four invariant Darboux hyperplanes, the Fréchet
differentials `fderiv ℝ firstIntegral1 u` and `fderiv ℝ firstIntegral2 u` are `ℝ`-linearly
independent. -/
theorem linearIndependent_fderiv_firstIntegrals {u : Fin 3 → ℝ}
    (hP1 : darbouxP1 u ≠ 0) (hP2 : darbouxP2 u ≠ 0)
    (hP3 : darbouxP3 u ≠ 0) (hP4 : darbouxP4 u ≠ 0) (hf : exampleOde u ≠ 0) :
    LinearIndependent ℝ ![fderiv ℝ firstIntegral1 u, fderiv ℝ firstIntegral2 u] := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  rw [Fin.sum_univ_two] at hc; simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hc
  let g₁ : Fin 3 → ℝ := fun i ↦ fderiv ℝ firstIntegral1 u (Pi.single i 1)
  let g₂ : Fin 3 → ℝ := fun i ↦ fderiv ℝ firstIntegral2 u (Pi.single i 1)
  have hlin : ∀ i : Fin 3, c 0 * g₁ i + c 1 * g₂ i = 0 := fun i ↦ by
    simpa only [add_apply, smul_apply, zero_apply, smul_eq_mul, g₁, g₂] using
      DFunLike.congr_fun hc (Pi.single i 1)
  have h0 := hlin 0; have h1 := hlin 1; have h2 := hlin 2
  set cross : Fin 3 → ℝ :=
    ![g₁ 1 * g₂ 2 - g₁ 2 * g₂ 1, g₁ 2 * g₂ 0 - g₁ 0 * g₂ 2, g₁ 0 * g₂ 1 - g₁ 1 * g₂ 0]
  have hcoeff_ne :
      (-6 * darbouxP3 u ^ 2) / (darbouxP1 u ^ 3 * darbouxP2 u ^ 2 * darbouxP4 u) ≠ 0 :=
    div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hP3))
      (mul_ne_zero (mul_ne_zero (pow_ne_zero 3 hP1) (pow_ne_zero 2 hP2)) hP4)
  have hcross_ne : cross ≠ 0 := by
    rw [show cross = ((-6 * darbouxP3 u ^ 2) /
        (darbouxP1 u ^ 3 * darbouxP2 u ^ 2 * darbouxP4 u)) • exampleOde u from
      crossProduct_fderiv_firstIntegrals hP1 hP2 hP3 hP4]
    exact smul_ne_zero hcoeff_ne hf
  have hc0_smul : c 0 • cross = 0 := by
    ext k; fin_cases k <;> dsimp [cross]
    · linear_combination g₂ 2 * h1 - g₂ 1 * h2
    · linear_combination g₂ 0 * h2 - g₂ 2 * h0
    · linear_combination g₂ 1 * h0 - g₂ 0 * h1
  have hc1_smul : c 1 • cross = 0 := by
    ext k; fin_cases k <;> dsimp [cross]
    · linear_combination g₁ 1 * h2 - g₁ 2 * h1
    · linear_combination g₁ 2 * h0 - g₁ 0 * h2
    · linear_combination g₁ 0 * h1 - g₁ 1 * h0
  intro j; fin_cases j
  · exact (smul_eq_zero.mp hc0_smul).resolve_right hcross_ne
  · exact (smul_eq_zero.mp hc1_smul).resolve_right hcross_ne

/-- Non-vacuity witness for functional independence at `![2, -1, 1]`. -/
theorem integrability_witness_exampleOde :
    let u : Fin 3 → ℝ := ![2, -1, 1]
    darbouxP1 u ≠ 0 ∧ darbouxP2 u ≠ 0 ∧ darbouxP3 u ≠ 0 ∧ darbouxP4 u ≠ 0 ∧
      exampleOde u ≠ 0 ∧
      LinearIndependent ℝ ![fderiv ℝ firstIntegral1 u, fderiv ℝ firstIntegral2 u] := by
  intro u
  have hP1 : darbouxP1 u ≠ 0 := by norm_num [u]
  have hP2 : darbouxP2 u ≠ 0 := by norm_num [u]
  have hP3 : darbouxP3 u ≠ 0 := by norm_num [u]
  have hP4 : darbouxP4 u ≠ 0 := by norm_num [u]
  have hf : exampleOde u ≠ 0 := fun h0 ↦ by
    have h2 : exampleOde u 2 = 0 := congrFun h0 2; norm_num [u] at h2
  exact ⟨hP1, hP2, hP3, hP4, hf, linearIndependent_fderiv_firstIntegrals hP1 hP2 hP3 hP4 hf⟩

end FirstIntegralsAndIndependence

end

end Papers.arxiv_2104_05951

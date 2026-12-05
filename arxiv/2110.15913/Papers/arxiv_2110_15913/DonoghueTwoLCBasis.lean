module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fritz Gesztesy, Mateusz Piorkowski,
   Jonathan Stanfill, "The Jacobi operator and its Donoghue $m$-functions", arXiv:2110.15913,
   https://arxiv.org/abs/2110.15913, DOI: https://doi.org/10.1007/978-3-031-38020-4_7. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_15913.AbstractDonoghue
public import Papers.arxiv_2110_15913.SelfAdjointExtensions

import Mathlib.Analysis.InnerProductSpace.LinearMap

/-!
# Two-Limit-Circle Fundamental Solutions and Deficiency Orthonormal Bases

This module formalizes the first part of Section 3 (`\lb{s4}`, lines 754–839 of
`main.tex`) under standard Lean axioms:
* **Hypothesis 3.1 (`\lb{h4.1}`, `(3.1)`)**: constructive existence and uniqueness of the
  Dirichlet-normalized fundamental solutions `u_1(z, ·), u_2(z, ·) ∈ dom(T_max)` for every
  `z ∈ ρ(T_{0,0})` satisfying `T_max u_j(z) = z • u_j(z)` with
  `ũ_1(z, a) = 0, ũ_1(z, b) = 1` and `ũ_2(z, a) = 1, ũ_2(z, b) = 0`.
* **Conjugation symmetry (`(813)`)** and **Wronskian identities (`(818)`–`(819)`, `(3.7)`)**:
  `conj(u_j(z)) = u_j(conj z)`, `W(u_1(z), u_2(z))(a) = -ũ_1'(z, a)`,
  `W(u_1(z), u_2(z))(b) = ũ_2'(z, b)`, and `ũ_2'(z, b) = -ũ_1'(z, a)`.
* **Green's inner-product formulas** for all pairs `(u_j(ζ), u_k(z))` (`j, k ∈ {1, 2}`), strict
  positivity of the Gram–Schmidt normalization radicands in `(835)`–`(837)`, and the orthonormal
  deficiency bases `{v_1(±i, ·), v_2(±i, ·)}` (`(3.8)`–`(3.11)`) of `𝒩_{±i}`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open Complex Filter Function MeasureTheory Set
open scoped ComplexConjugate ENNReal InnerProductSpace LinearPMap NNReal Topology

namespace Papers.arxiv_2110_15913

section TwoLimitCircleBasis

variable {a b : EReal} {p q r : ℝ → ℝ}

private lemma inner_self_eq_ofReal_norm_sq' {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℂ H] (x : H) : ⟪x, x⟫_ℂ = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
  rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
  rfl

private lemma conj_mem_resolventSet_sa {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    {z : ℂ} (hz : z ∈ A.resolventSet) : conj z ∈ A.resolventSet := by
  by_cases him : z.im = 0
  · rwa [Complex.conj_eq_iff_im.mpr him]
  · exact hA.mem_resolventSet_of_im_ne_zero (by simpa using him)

private lemma coe_slMaxConj_twoLC (h : Hypothesis2_1 a b p q r) (f : (slMaxOp h).domain) :
    ((slMaxConj h f : (slMaxOp h).domain) : SLHilbert a b r) = conjLp (f : SLHilbert a b r) := by
  refine Lp.ext ?_
  have h0 := (slMaxRep_conj h f).1
  have hae : (fun t ↦ conj (slMaxRep0 h f t)) =ᵐ[slMeasure a b r]
      ((slMaxConj h f : (slMaxOp h).domain) : SLHilbert a b r) := by
    have hsub : (fun t ↦ conj (slMaxRep0 h f t)) =ᵐ[slMeasure a b r]
        slMaxRep0 h (slMaxConj h f) := by
      rw [ae_slMeasure_eq h]
      exact (ae_restrict_mem (MeasurableSet.openInterval a b)).mono fun t ht ↦ (h0 ht).symm
    exact hsub.trans (slMaxRep0_ae_eq h (slMaxConj h f))
  have hae_r : (fun t ↦ conj (slMaxRep0 h f t)) =ᵐ[slMeasure a b r]
      (conjLp (f : SLHilbert a b r) : ℝ → ℂ) := by
    filter_upwards [slMaxRep0_ae_eq h f, coeFn_conjLp (f : SLHilbert a b r)] with t ht1 ht2
    rw [ht1, ht2]
  exact hae.symm.trans hae_r

private lemma conjLp_smul_twoLC (c : ℂ) (x : SLHilbert a b r) :
    conjLp (c • x) = conj c • conjLp x := by
  refine Lp.ext ?_
  filter_upwards [coeFn_conjLp (c • x), coeFn_conjLp x, Lp.coeFn_smul c x,
    Lp.coeFn_smul (conj c) (conjLp x)] with t h1 h2 h3 h4
  rw [h1, h4, Pi.smul_apply, smul_eq_mul, h2, h3, Pi.smul_apply, smul_eq_mul, map_mul]

/-! ### 1. Constructive Solutions `u_1(z, ·)` and `u_2(z, ·)` (`Hypothesis 3.1`, `(3.1)`) -/

/-- Constructive solution `u_1(z, ·) ∈ dom(T_max)` in the two-limit-circle setting
(`Hypothesis 3.1`, `\lb{h4.1}`, `(3.1)`), satisfying `T_max u_1(z) = z • u_1(z)` with
`ũ_1(z, a) = 0` and `ũ_1(z, b) = 1` for `z ∈ ρ(T_{0,0})`. -/
def slTwoLCU1 (h : Hypothesis2_1 a b p q r) (v₁ v₂ : (slMaxOp h).domain) (z : ℂ) :
    (slMaxOp h).domain :=
  let _ := Classical.propDecidable (IsSLBoundaryFrame h v₁ v₂)
  let _ := Classical.propDecidable (z ∈ (slSepExt h v₁ v₂ 0 0).resolventSet)
  if hv : IsSLBoundaryFrame h v₁ v₂ then
    if hz : z ∈ (slSepExt h v₁ v₂ 0 0).resolventSet then
      let e₁ : (slMaxOp h).domain := Classical.choose (surjective_bcVal_four hv 0 0 1 0)
      let r₁ : SLHilbert a b r :=
        (slSepExt h v₁ v₂ 0 0).resolvent z (slMaxOp h e₁ - z • (e₁ : SLHilbert a b r))
      e₁ + ⟨r₁, slSepExt_domain_le h v₁ v₂ 0 0
        ((slSepExt h v₁ v₂ 0 0).resolvent_mem_domain hz _)⟩
    else 0
  else 0

/-- Constructive solution `u_2(z, ·) ∈ dom(T_max)` in the two-limit-circle setting
(`Hypothesis 3.1`, `\lb{h4.1}`, `(3.1)`), satisfying `T_max u_2(z) = z • u_2(z)` with
`ũ_2(z, a) = 1` and `ũ_2(z, b) = 0` for `z ∈ ρ(T_{0,0})`. -/
def slTwoLCU2 (h : Hypothesis2_1 a b p q r) (v₁ v₂ : (slMaxOp h).domain) (z : ℂ) :
    (slMaxOp h).domain :=
  let _ := Classical.propDecidable (IsSLBoundaryFrame h v₁ v₂)
  let _ := Classical.propDecidable (z ∈ (slSepExt h v₁ v₂ 0 0).resolventSet)
  if hv : IsSLBoundaryFrame h v₁ v₂ then
    if hz : z ∈ (slSepExt h v₁ v₂ 0 0).resolventSet then
      let e₂ : (slMaxOp h).domain := Classical.choose (surjective_bcVal_four hv 1 0 0 0)
      let r₂ : SLHilbert a b r :=
        (slSepExt h v₁ v₂ 0 0).resolvent z (slMaxOp h e₂ - z • (e₂ : SLHilbert a b r))
      e₂ + ⟨r₂, slSepExt_domain_le h v₁ v₂ 0 0
        ((slSepExt h v₁ v₂ 0 0).resolvent_mem_domain hz _)⟩
    else 0
  else 0

/-- Generalized boundary derivative `ũ_1'(z, a) = bcVal2Left h v₁ (u_1(z))`. -/
def slTwoLCU1PrimeA (h : Hypothesis2_1 a b p q r) (v₁ v₂ : (slMaxOp h).domain) (z : ℂ) : ℂ :=
  bcVal2Left h v₁ (slTwoLCU1 h v₁ v₂ z)

/-- Generalized boundary derivative `ũ_1'(z, b) = bcVal2Right h v₁ (u_1(z))`. -/
def slTwoLCU1PrimeB (h : Hypothesis2_1 a b p q r) (v₁ v₂ : (slMaxOp h).domain) (z : ℂ) : ℂ :=
  bcVal2Right h v₁ (slTwoLCU1 h v₁ v₂ z)

/-- Generalized boundary derivative `ũ_2'(z, a) = bcVal2Left h v₁ (u_2(z))`. -/
def slTwoLCU2PrimeA (h : Hypothesis2_1 a b p q r) (v₁ v₂ : (slMaxOp h).domain) (z : ℂ) : ℂ :=
  bcVal2Left h v₁ (slTwoLCU2 h v₁ v₂ z)

/-- Generalized boundary derivative `ũ_2'(z, b) = bcVal2Right h v₁ (u_2(z))`. -/
def slTwoLCU2PrimeB (h : Hypothesis2_1 a b p q r) (v₁ v₂ : (slMaxOp h).domain) (z : ℂ) : ℂ :=
  bcVal2Right h v₁ (slTwoLCU2 h v₁ v₂ z)

/-- Definitional unfolding of `slTwoLCU1PrimeA`. -/
theorem slTwoLCU1PrimeA_def (h : Hypothesis2_1 a b p q r) (v₁ v₂ : (slMaxOp h).domain) (z : ℂ) :
    slTwoLCU1PrimeA h v₁ v₂ z = bcVal2Left h v₁ (slTwoLCU1 h v₁ v₂ z) := rfl

/-- Definitional unfolding of `slTwoLCU1PrimeB`. -/
theorem slTwoLCU1PrimeB_def (h : Hypothesis2_1 a b p q r) (v₁ v₂ : (slMaxOp h).domain) (z : ℂ) :
    slTwoLCU1PrimeB h v₁ v₂ z = bcVal2Right h v₁ (slTwoLCU1 h v₁ v₂ z) := rfl

/-- Definitional unfolding of `slTwoLCU2PrimeA`. -/
theorem slTwoLCU2PrimeA_def (h : Hypothesis2_1 a b p q r) (v₁ v₂ : (slMaxOp h).domain) (z : ℂ) :
    slTwoLCU2PrimeA h v₁ v₂ z = bcVal2Left h v₁ (slTwoLCU2 h v₁ v₂ z) := rfl

/-- Definitional unfolding of `slTwoLCU2PrimeB`. -/
theorem slTwoLCU2PrimeB_def (h : Hypothesis2_1 a b p q r) (v₁ v₂ : (slMaxOp h).domain) (z : ℂ) :
    slTwoLCU2PrimeB h v₁ v₂ z = bcVal2Right h v₁ (slTwoLCU2 h v₁ v₂ z) := rfl

/-- For `z ∈ ρ(T_{0,0})`, `u_1(z)` satisfies `T_max u_1(z) = z • u_1(z)`. -/
theorem slMaxOp_slTwoLCU1 {h : Hypothesis2_1 a b p q r} {v₁ v₂ : (slMaxOp h).domain}
    (hv : IsSLBoundaryFrame h v₁ v₂) {z : ℂ} (hz : z ∈ (slSepExt h v₁ v₂ 0 0).resolventSet) :
    slMaxOp h (slTwoLCU1 h v₁ v₂ z) = z • (slTwoLCU1 h v₁ v₂ z : SLHilbert a b r) := by
  classical
  let T₀ := slSepExt h v₁ v₂ 0 0
  let e₁ : (slMaxOp h).domain := Classical.choose (surjective_bcVal_four hv 0 0 1 0)
  let f_z : SLHilbert a b r := slMaxOp h e₁ - z • (e₁ : SLHilbert a b r)
  let r_dom : T₀.domain := ⟨T₀.resolvent z f_z, T₀.resolvent_mem_domain hz f_z⟩
  have hr_eq : T₀ r_dom = z • (r_dom : SLHilbert a b r) - f_z :=
    sub_eq_zero.mp (by rw [← T₀.smul_sub_apply_resolvent hz f_z]; abel)
  have hT₀_max : T₀ r_dom = slMaxOp h ⟨r_dom.1, slSepExt_domain_le h v₁ v₂ 0 0 r_dom.2⟩ :=
    slSepExt_apply_eq h v₁ v₂ 0 0 r_dom
  have hu : slTwoLCU1 h v₁ v₂ z =
      e₁ + ⟨r_dom.1, slSepExt_domain_le h v₁ v₂ 0 0 r_dom.2⟩ := by
    simp only [slTwoLCU1, hv, hz, ↓reduceDIte, e₁, r_dom, f_z, T₀]
  rw [hu, LinearPMap.map_add, ← hT₀_max, hr_eq]
  change slMaxOp h e₁ + (z • (r_dom : SLHilbert a b r) - f_z) =
    z • ((e₁ : SLHilbert a b r) + (r_dom : SLHilbert a b r))
  dsimp only [f_z]
  rw [smul_add]
  abel

/-- Boundary values `(3.1)` for `u_1(z)`: `ũ_1(z, a) = 0` and `ũ_1(z, b) = 1`. -/
theorem bcVal_slTwoLCU1 {h : Hypothesis2_1 a b p q r} {v₁ v₂ : (slMaxOp h).domain}
    (hv : IsSLBoundaryFrame h v₁ v₂) {z : ℂ} (hz : z ∈ (slSepExt h v₁ v₂ 0 0).resolventSet) :
    bcVal1Left h v₂ (slTwoLCU1 h v₁ v₂ z) = 0 ∧
      bcVal1Right h v₂ (slTwoLCU1 h v₁ v₂ z) = 1 := by
  classical
  let T₀ := slSepExt h v₁ v₂ 0 0
  let e₁ : (slMaxOp h).domain := Classical.choose (surjective_bcVal_four hv 0 0 1 0)
  have he₁ := Classical.choose_spec (surjective_bcVal_four hv 0 0 1 0)
  let f_z : SLHilbert a b r := slMaxOp h e₁ - z • (e₁ : SLHilbert a b r)
  have hr_mem : T₀.resolvent z f_z ∈ T₀.domain := T₀.resolvent_mem_domain hz f_z
  let r_max : (slMaxOp h).domain := ⟨T₀.resolvent z f_z, slSepExt_domain_le h v₁ v₂ 0 0 hr_mem⟩
  obtain ⟨hrL, hrR⟩ := (mem_slSepExt_zero_domain_of_mem h v₁ v₂ r_max).mp hr_mem
  have hu : slTwoLCU1 h v₁ v₂ z = e₁ + r_max := by
    simp only [slTwoLCU1, hv, hz, ↓reduceDIte, e₁, r_max, f_z, T₀]
  rw [hu, bcVal1Left_add, bcVal1Right_add, he₁.1, he₁.2.2.1, hrL, hrR, add_zero, add_zero]
  exact ⟨rfl, rfl⟩

/-- For `z ∈ ρ(T_{0,0})`, `u_2(z)` satisfies `T_max u_2(z) = z • u_2(z)`. -/
theorem slMaxOp_slTwoLCU2 {h : Hypothesis2_1 a b p q r} {v₁ v₂ : (slMaxOp h).domain}
    (hv : IsSLBoundaryFrame h v₁ v₂) {z : ℂ} (hz : z ∈ (slSepExt h v₁ v₂ 0 0).resolventSet) :
    slMaxOp h (slTwoLCU2 h v₁ v₂ z) = z • (slTwoLCU2 h v₁ v₂ z : SLHilbert a b r) := by
  classical
  let T₀ := slSepExt h v₁ v₂ 0 0
  let e₂ : (slMaxOp h).domain := Classical.choose (surjective_bcVal_four hv 1 0 0 0)
  let f_z : SLHilbert a b r := slMaxOp h e₂ - z • (e₂ : SLHilbert a b r)
  let r_dom : T₀.domain := ⟨T₀.resolvent z f_z, T₀.resolvent_mem_domain hz f_z⟩
  have hr_eq : T₀ r_dom = z • (r_dom : SLHilbert a b r) - f_z :=
    sub_eq_zero.mp (by rw [← T₀.smul_sub_apply_resolvent hz f_z]; abel)
  have hT₀_max : T₀ r_dom = slMaxOp h ⟨r_dom.1, slSepExt_domain_le h v₁ v₂ 0 0 r_dom.2⟩ :=
    slSepExt_apply_eq h v₁ v₂ 0 0 r_dom
  have hu : slTwoLCU2 h v₁ v₂ z =
      e₂ + ⟨r_dom.1, slSepExt_domain_le h v₁ v₂ 0 0 r_dom.2⟩ := by
    simp only [slTwoLCU2, hv, hz, ↓reduceDIte, e₂, r_dom, f_z, T₀]
  rw [hu, LinearPMap.map_add, ← hT₀_max, hr_eq]
  change slMaxOp h e₂ + (z • (r_dom : SLHilbert a b r) - f_z) =
    z • ((e₂ : SLHilbert a b r) + (r_dom : SLHilbert a b r))
  dsimp only [f_z]
  rw [smul_add]
  abel

/-- Boundary values `(3.1)` for `u_2(z)`: `ũ_2(z, a) = 1` and `ũ_2(z, b) = 0`. -/
theorem bcVal_slTwoLCU2 {h : Hypothesis2_1 a b p q r} {v₁ v₂ : (slMaxOp h).domain}
    (hv : IsSLBoundaryFrame h v₁ v₂) {z : ℂ} (hz : z ∈ (slSepExt h v₁ v₂ 0 0).resolventSet) :
    bcVal1Left h v₂ (slTwoLCU2 h v₁ v₂ z) = 1 ∧
      bcVal1Right h v₂ (slTwoLCU2 h v₁ v₂ z) = 0 := by
  classical
  let T₀ := slSepExt h v₁ v₂ 0 0
  let e₂ : (slMaxOp h).domain := Classical.choose (surjective_bcVal_four hv 1 0 0 0)
  have he₂ := Classical.choose_spec (surjective_bcVal_four hv 1 0 0 0)
  let f_z : SLHilbert a b r := slMaxOp h e₂ - z • (e₂ : SLHilbert a b r)
  have hr_mem : T₀.resolvent z f_z ∈ T₀.domain := T₀.resolvent_mem_domain hz f_z
  let r_max : (slMaxOp h).domain := ⟨T₀.resolvent z f_z, slSepExt_domain_le h v₁ v₂ 0 0 hr_mem⟩
  obtain ⟨hrL, hrR⟩ := (mem_slSepExt_zero_domain_of_mem h v₁ v₂ r_max).mp hr_mem
  have hu : slTwoLCU2 h v₁ v₂ z = e₂ + r_max := by
    simp only [slTwoLCU2, hv, hz, ↓reduceDIte, e₂, r_max, f_z, T₀]
  rw [hu, bcVal1Left_add, bcVal1Right_add, he₂.1, he₂.2.2.1, hrL, hrR, add_zero, add_zero]
  exact ⟨rfl, rfl⟩

/-- Uniqueness of `u_1(z, ·)` in Hypothesis 3.1 (`\lb{h4.1}`, `(3.1)`). -/
theorem eq_slTwoLCU1_of_slMaxOp_eq {h : Hypothesis2_1 a b p q r} {v₁ v₂ : (slMaxOp h).domain}
    (hv : IsSLBoundaryFrame h v₁ v₂) {z : ℂ} (hz : z ∈ (slSepExt h v₁ v₂ 0 0).resolventSet)
    {u : (slMaxOp h).domain} (hu_op : slMaxOp h u = z • (u : SLHilbert a b r))
    (huL : bcVal1Left h v₂ u = 0) (huR : bcVal1Right h v₂ u = 1) :
    u = slTwoLCU1 h v₁ v₂ z := by
  let T₀ := slSepExt h v₁ v₂ 0 0
  let d : (slMaxOp h).domain := u - slTwoLCU1 h v₁ v₂ z
  obtain ⟨h1L, h1R⟩ := bcVal_slTwoLCU1 hv hz
  have hd_mem : (d : SLHilbert a b r) ∈ T₀.domain :=
    (mem_slSepExt_zero_domain_of_mem h v₁ v₂ d).mpr <| by
      rw [bcVal1Left_sub, bcVal1Right_sub, huL, huR, h1L, h1R, sub_self, sub_self]
      exact ⟨rfl, rfl⟩
  have hd_op : T₀ ⟨d.1, hd_mem⟩ = z • (d : SLHilbert a b r) := by
    rw [slSepExt_apply_eq h v₁ v₂ 0 0 ⟨d.1, hd_mem⟩]
    change slMaxOp h (u - slTwoLCU1 h v₁ v₂ z) =
      z • ((u : SLHilbert a b r) - (slTwoLCU1 h v₁ v₂ z : SLHilbert a b r))
    rw [LinearPMap.map_sub, hu_op, slMaxOp_slTwoLCU1 hv hz, smul_sub]
  have hd0 : (d : SLHilbert a b r) = 0 :=
    congrArg Subtype.val (T₀.eq_zero_of_apply_eq_smul hz ⟨d.1, hd_mem⟩ hd_op)
  exact sub_eq_zero.mp (Subtype.ext hd0)

/-- Uniqueness of `u_2(z, ·)` in Hypothesis 3.1 (`\lb{h4.1}`, `(3.1)`). -/
theorem eq_slTwoLCU2_of_slMaxOp_eq {h : Hypothesis2_1 a b p q r} {v₁ v₂ : (slMaxOp h).domain}
    (hv : IsSLBoundaryFrame h v₁ v₂) {z : ℂ} (hz : z ∈ (slSepExt h v₁ v₂ 0 0).resolventSet)
    {u : (slMaxOp h).domain} (hu_op : slMaxOp h u = z • (u : SLHilbert a b r))
    (huL : bcVal1Left h v₂ u = 1) (huR : bcVal1Right h v₂ u = 0) :
    u = slTwoLCU2 h v₁ v₂ z := by
  let T₀ := slSepExt h v₁ v₂ 0 0
  let d : (slMaxOp h).domain := u - slTwoLCU2 h v₁ v₂ z
  obtain ⟨h2L, h2R⟩ := bcVal_slTwoLCU2 hv hz
  have hd_mem : (d : SLHilbert a b r) ∈ T₀.domain :=
    (mem_slSepExt_zero_domain_of_mem h v₁ v₂ d).mpr <| by
      rw [bcVal1Left_sub, bcVal1Right_sub, huL, huR, h2L, h2R, sub_self, sub_self]
      exact ⟨rfl, rfl⟩
  have hd_op : T₀ ⟨d.1, hd_mem⟩ = z • (d : SLHilbert a b r) := by
    rw [slSepExt_apply_eq h v₁ v₂ 0 0 ⟨d.1, hd_mem⟩]
    change slMaxOp h (u - slTwoLCU2 h v₁ v₂ z) =
      z • ((u : SLHilbert a b r) - (slTwoLCU2 h v₁ v₂ z : SLHilbert a b r))
    rw [LinearPMap.map_sub, hu_op, slMaxOp_slTwoLCU2 hv hz, smul_sub]
  have hd0 : (d : SLHilbert a b r) = 0 :=
    congrArg Subtype.val (T₀.eq_zero_of_apply_eq_smul hz ⟨d.1, hd_mem⟩ hd_op)
  exact sub_eq_zero.mp (Subtype.ext hd0)

/-- Existence and uniqueness of `u_1(z, ·)` and `u_2(z, ·)` mirroring Hypothesis 3.1 (`\lb{h4.1}`).
-/
theorem existsUnique_slTwoLCU1_and_U2 {h : Hypothesis2_1 a b p q r} {v₁ v₂ : (slMaxOp h).domain}
    (hv : IsSLBoundaryFrame h v₁ v₂) {z : ℂ} (hz : z ∈ (slSepExt h v₁ v₂ 0 0).resolventSet) :
    (∃! u : (slMaxOp h).domain, slMaxOp h u = z • (u : SLHilbert a b r) ∧
        bcVal1Left h v₂ u = 0 ∧ bcVal1Right h v₂ u = 1) ∧
      (∃! u : (slMaxOp h).domain, slMaxOp h u = z • (u : SLHilbert a b r) ∧
        bcVal1Left h v₂ u = 1 ∧ bcVal1Right h v₂ u = 0) :=
  ⟨⟨slTwoLCU1 h v₁ v₂ z, ⟨slMaxOp_slTwoLCU1 hv hz, bcVal_slTwoLCU1 hv hz⟩,
      fun _ ⟨hop, hL, hR⟩ ↦ eq_slTwoLCU1_of_slMaxOp_eq hv hz hop hL hR⟩,
    ⟨slTwoLCU2 h v₁ v₂ z, ⟨slMaxOp_slTwoLCU2 hv hz, bcVal_slTwoLCU2 hv hz⟩,
      fun _ ⟨hop, hL, hR⟩ ↦ eq_slTwoLCU2_of_slMaxOp_eq hv hz hop hL hR⟩⟩

/-! ### 2. Conjugation Symmetry (`(813)`), Wronskians (`(818)`–`(819)`, `(3.7)`), and Green's Law -/

/-- **Conjugation symmetry (`(813)`)** for `u_1(z, ·)`: `conj (u_1(z)) = u_1(conj z)`. -/
theorem slMaxConj_slTwoLCU1 {h : Hypothesis2_1 a b p q r} {v₁ v₂ : (slMaxOp h).domain}
    (hv : IsRealSLBoundaryFrame h v₁ v₂) {z : ℂ} (hz : z ∈ (slSepExt h v₁ v₂ 0 0).resolventSet) :
    slMaxConj h (slTwoLCU1 h v₁ v₂ z) = slTwoLCU1 h v₁ v₂ (conj z) := by
  have hcz : conj z ∈ (slSepExt h v₁ v₂ 0 0).resolventSet :=
    conj_mem_resolventSet_sa (isSelfAdjoint_slSepExt hv.1 0 0) hz
  obtain ⟨h1L, h1R⟩ := bcVal_slTwoLCU1 hv.1 hz
  refine eq_slTwoLCU1_of_slMaxOp_eq hv.1 hcz ?_ ?_ ?_
  · rw [(slMaxRep_conj h _).2.2, slMaxOp_slTwoLCU1 hv.1 hz, conjLp_smul_twoLC, coe_slMaxConj_twoLC]
  · rw [bcVal1Left_slMaxConj hv.2.2, h1L, map_zero]
  · rw [bcVal1Right_slMaxConj hv.2.2, h1R, map_one]

/-- **Conjugation symmetry (`(813)`)** for `u_2(z, ·)`: `conj (u_2(z)) = u_2(conj z)`. -/
theorem slMaxConj_slTwoLCU2 {h : Hypothesis2_1 a b p q r} {v₁ v₂ : (slMaxOp h).domain}
    (hv : IsRealSLBoundaryFrame h v₁ v₂) {z : ℂ} (hz : z ∈ (slSepExt h v₁ v₂ 0 0).resolventSet) :
    slMaxConj h (slTwoLCU2 h v₁ v₂ z) = slTwoLCU2 h v₁ v₂ (conj z) := by
  have hcz : conj z ∈ (slSepExt h v₁ v₂ 0 0).resolventSet :=
    conj_mem_resolventSet_sa (isSelfAdjoint_slSepExt hv.1 0 0) hz
  obtain ⟨h2L, h2R⟩ := bcVal_slTwoLCU2 hv.1 hz
  refine eq_slTwoLCU2_of_slMaxOp_eq hv.1 hcz ?_ ?_ ?_
  · rw [(slMaxRep_conj h _).2.2, slMaxOp_slTwoLCU2 hv.1 hz, conjLp_smul_twoLC, coe_slMaxConj_twoLC]
  · rw [bcVal1Left_slMaxConj hv.2.2, h2L, map_one]
  · rw [bcVal1Right_slMaxConj hv.2.2, h2R, map_zero]

/-- Schwarz reflection symmetries for `ũ_1'(z, a)`, `ũ_1'(z, b)`, `ũ_2'(z, a)`, `ũ_2'(z, b)`. -/
theorem slTwoLCUPrime_conj {h : Hypothesis2_1 a b p q r} {v₁ v₂ : (slMaxOp h).domain}
    (hv : IsRealSLBoundaryFrame h v₁ v₂) {z : ℂ} (hz : z ∈ (slSepExt h v₁ v₂ 0 0).resolventSet) :
    slTwoLCU1PrimeA h v₁ v₂ (conj z) = conj (slTwoLCU1PrimeA h v₁ v₂ z) ∧
      slTwoLCU1PrimeB h v₁ v₂ (conj z) = conj (slTwoLCU1PrimeB h v₁ v₂ z) ∧
      slTwoLCU2PrimeA h v₁ v₂ (conj z) = conj (slTwoLCU2PrimeA h v₁ v₂ z) ∧
      slTwoLCU2PrimeB h v₁ v₂ (conj z) = conj (slTwoLCU2PrimeB h v₁ v₂ z) :=
  ⟨by rw [slTwoLCU1PrimeA_def, ← slMaxConj_slTwoLCU1 hv hz, bcVal2Left_slMaxConj hv.2.1]; rfl,
    by rw [slTwoLCU1PrimeB_def, ← slMaxConj_slTwoLCU1 hv hz, bcVal2Right_slMaxConj hv.2.1]; rfl,
    by rw [slTwoLCU2PrimeA_def, ← slMaxConj_slTwoLCU2 hv hz, bcVal2Left_slMaxConj hv.2.1]; rfl,
    by rw [slTwoLCU2PrimeB_def, ← slMaxConj_slTwoLCU2 hv hz, bcVal2Right_slMaxConj hv.2.1]; rfl⟩

/-- **Wronskian evaluations (`(818)`–`(819)`) and constancy identity (`(3.7)`)**: for every
`z ∈ ρ(T_{0,0})`, `W(u_1(z), u_2(z))(a) = -ũ_1'(z, a)`, `W(u_1(z), u_2(z))(b) = ũ_2'(z, b)`, and
`ũ_2'(z, b) = -ũ_1'(z, a)`. -/
theorem wronskian_and_prime_rel_slTwoLC {h : Hypothesis2_1 a b p q r} {v₁ v₂ : (slMaxOp h).domain}
    (hv : IsRealSLBoundaryFrame h v₁ v₂) {z : ℂ} (hz : z ∈ (slSepExt h v₁ v₂ 0 0).resolventSet) :
    wronskianLeft h (slTwoLCU1 h v₁ v₂ z) (slTwoLCU2 h v₁ v₂ z) = -slTwoLCU1PrimeA h v₁ v₂ z ∧
      wronskianRight h (slTwoLCU1 h v₁ v₂ z) (slTwoLCU2 h v₁ v₂ z) = slTwoLCU2PrimeB h v₁ v₂ z ∧
      slTwoLCU2PrimeB h v₁ v₂ z = -slTwoLCU1PrimeA h v₁ v₂ z := by
  have hcz : conj z ∈ (slSepExt h v₁ v₂ 0 0).resolventSet :=
    conj_mem_resolventSet_sa (isSelfAdjoint_slSepExt hv.1 0 0) hz
  have hc_u1 : slMaxConj h (slTwoLCU1 h v₁ v₂ (conj z)) = slTwoLCU1 h v₁ v₂ z := by
    rw [slMaxConj_slTwoLCU1 hv hcz, Complex.conj_conj]
  obtain ⟨h1L_cz, h1R_cz⟩ := bcVal_slTwoLCU1 hv.1 hcz
  obtain ⟨h2L_z, h2R_z⟩ := bcVal_slTwoLCU2 hv.1 hz
  have hwL : wronskianLeft h (slTwoLCU1 h v₁ v₂ z) (slTwoLCU2 h v₁ v₂ z) =
      -slTwoLCU1PrimeA h v₁ v₂ z := by
    rw [← hc_u1, ← wronskianConjLeft_eq, wronskianConjLeft_eq_bcVal hv.1,
      h1L_cz, h2L_z, map_zero, zero_mul, zero_sub, mul_one,
      ← slTwoLCU1PrimeA_def, (slTwoLCUPrime_conj hv hz).1, Complex.conj_conj]
  have hwR : wronskianRight h (slTwoLCU1 h v₁ v₂ z) (slTwoLCU2 h v₁ v₂ z) =
      slTwoLCU2PrimeB h v₁ v₂ z := by
    rw [← hc_u1, ← wronskianConjRight_eq, wronskianConjRight_eq_bcVal hv.1,
      h1R_cz, h2R_z, map_one, one_mul, mul_zero, sub_zero, ← slTwoLCU2PrimeB_def]
  have hgr := slMaxOp_green_formula h (slTwoLCU1 h v₁ v₂ (conj z)) (slTwoLCU2 h v₁ v₂ z)
  rw [slMaxOp_slTwoLCU1 hv.1 hcz, slMaxOp_slTwoLCU2 hv.1 hz, inner_smul_left, Complex.conj_conj,
    inner_smul_right, sub_self, wronskianConjRight_eq, wronskianConjLeft_eq, hc_u1, hwR, hwL] at hgr
  exact ⟨hwL, hwR, by linear_combination -hgr⟩

/-- Green's inner-product identities for all four pairs `(u_j(ζ), u_k(z))` (`ζ, z ∈ ρ(T_{0,0})`).
-/
theorem mul_inner_slTwoLC_eq {h : Hypothesis2_1 a b p q r} {v₁ v₂ : (slMaxOp h).domain}
    (hv : IsRealSLBoundaryFrame h v₁ v₂) {ζ z : ℂ}
    (hζ : ζ ∈ (slSepExt h v₁ v₂ 0 0).resolventSet)
    (hz : z ∈ (slSepExt h v₁ v₂ 0 0).resolventSet) :
    (z - conj ζ) * ⟪(slTwoLCU1 h v₁ v₂ ζ : SLHilbert a b r),
        (slTwoLCU1 h v₁ v₂ z : SLHilbert a b r)⟫_ℂ =
      slTwoLCU1PrimeB h v₁ v₂ (conj ζ) - slTwoLCU1PrimeB h v₁ v₂ z ∧
    (z - conj ζ) * ⟪(slTwoLCU1 h v₁ v₂ ζ : SLHilbert a b r),
        (slTwoLCU2 h v₁ v₂ z : SLHilbert a b r)⟫_ℂ =
      -slTwoLCU1PrimeA h v₁ v₂ (conj ζ) - slTwoLCU2PrimeB h v₁ v₂ z ∧
    (z - conj ζ) * ⟪(slTwoLCU2 h v₁ v₂ ζ : SLHilbert a b r),
        (slTwoLCU1 h v₁ v₂ z : SLHilbert a b r)⟫_ℂ =
      slTwoLCU1PrimeA h v₁ v₂ z + slTwoLCU2PrimeB h v₁ v₂ (conj ζ) ∧
    (z - conj ζ) * ⟪(slTwoLCU2 h v₁ v₂ ζ : SLHilbert a b r),
        (slTwoLCU2 h v₁ v₂ z : SLHilbert a b r)⟫_ℂ =
      slTwoLCU2PrimeA h v₁ v₂ z - slTwoLCU2PrimeA h v₁ v₂ (conj ζ) := by
  obtain ⟨h1L_ζ, h1R_ζ⟩ := bcVal_slTwoLCU1 hv.1 hζ
  obtain ⟨h1L_z, h1R_z⟩ := bcVal_slTwoLCU1 hv.1 hz
  obtain ⟨h2L_ζ, h2R_ζ⟩ := bcVal_slTwoLCU2 hv.1 hζ
  obtain ⟨h2L_z, h2R_z⟩ := bcVal_slTwoLCU2 hv.1 hz
  obtain ⟨hc1A, hc1B, hc2A, hc2B⟩ := slTwoLCUPrime_conj hv hζ
  have h11 := slMaxOp_green_formula h (slTwoLCU1 h v₁ v₂ ζ) (slTwoLCU1 h v₁ v₂ z)
  have h12 := slMaxOp_green_formula h (slTwoLCU1 h v₁ v₂ ζ) (slTwoLCU2 h v₁ v₂ z)
  have h21 := slMaxOp_green_formula h (slTwoLCU2 h v₁ v₂ ζ) (slTwoLCU1 h v₁ v₂ z)
  have h22 := slMaxOp_green_formula h (slTwoLCU2 h v₁ v₂ ζ) (slTwoLCU2 h v₁ v₂ z)
  rw [slMaxOp_slTwoLCU1 hv.1 hζ, slMaxOp_slTwoLCU1 hv.1 hz, inner_smul_left, inner_smul_right,
    wronskianConjRight_eq_bcVal hv.1, wronskianConjLeft_eq_bcVal hv.1,
    h1L_ζ, h1R_ζ, h1L_z, h1R_z, ← slTwoLCU1PrimeB_def, ← slTwoLCU1PrimeB_def, ← hc1B] at h11
  rw [slMaxOp_slTwoLCU1 hv.1 hζ, slMaxOp_slTwoLCU2 hv.1 hz, inner_smul_left, inner_smul_right,
    wronskianConjRight_eq_bcVal hv.1, wronskianConjLeft_eq_bcVal hv.1,
    h1L_ζ, h1R_ζ, h2L_z, h2R_z, ← slTwoLCU1PrimeA_def, ← slTwoLCU2PrimeB_def, ← hc1A] at h12
  rw [slMaxOp_slTwoLCU2 hv.1 hζ, slMaxOp_slTwoLCU1 hv.1 hz, inner_smul_left, inner_smul_right,
    wronskianConjRight_eq_bcVal hv.1, wronskianConjLeft_eq_bcVal hv.1,
    h2L_ζ, h2R_ζ, h1L_z, h1R_z, ← slTwoLCU1PrimeA_def, ← slTwoLCU2PrimeB_def, ← hc2B] at h21
  rw [slMaxOp_slTwoLCU2 hv.1 hζ, slMaxOp_slTwoLCU2 hv.1 hz, inner_smul_left, inner_smul_right,
    wronskianConjRight_eq_bcVal hv.1, wronskianConjLeft_eq_bcVal hv.1,
    h2L_ζ, h2R_ζ, h2L_z, h2R_z, ← slTwoLCU2PrimeA_def, ← slTwoLCU2PrimeA_def, ← hc2A] at h22
  simp only [map_zero, map_one, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero,
    zero_sub] at h11 h12 h21 h22
  exact ⟨by linear_combination -h11, by linear_combination -h12,
    by linear_combination -h21, by linear_combination -h22⟩

/-! ### 3. Orthonormal Basis `{v_1(±i, ·), v_2(±i, ·)}` of `𝒩_{±i}` (`(3.8)`–`(3.11)`) -/

/-- Projection ratio `Im(ũ_2'(i, b)) / Im(ũ_1'(i, b))` appearing in `(831)` and `(3.11)`. -/
def slTwoLCProjRatio (h : Hypothesis2_1 a b p q r) (v₁ v₂ : (slMaxOp h).domain) : ℝ :=
  (slTwoLCU2PrimeB h v₁ v₂ I).im / (slTwoLCU1PrimeB h v₁ v₂ I).im

/-- Normalization scalar `c_1(z) = ‖u_1(z, ·)‖_{L²}⁻¹` (`(835)` at `z = ±i`). -/
def slTwoLCC1 (h : Hypothesis2_1 a b p q r) (v₁ v₂ : (slMaxOp h).domain) (z : ℂ) : ℝ :=
  ‖(slTwoLCU1 h v₁ v₂ z : SLHilbert a b r)‖⁻¹

/-- Unnormalized Gram–Schmidt vector `u_2(z, ·) - (Im(ũ_2'(i, b)) / Im(ũ_1'(i, b))) u_1(z, ·)`. -/
def slTwoLCOrthU2 (h : Hypothesis2_1 a b p q r) (v₁ v₂ : (slMaxOp h).domain) (z : ℂ) :
    (slMaxOp h).domain :=
  slTwoLCU2 h v₁ v₂ z - ((slTwoLCProjRatio h v₁ v₂ : ℝ) : ℂ) • slTwoLCU1 h v₁ v₂ z

/-- Definitional unfolding of `slTwoLCOrthU2`. -/
theorem slTwoLCOrthU2_def (h : Hypothesis2_1 a b p q r) (v₁ v₂ : (slMaxOp h).domain) (z : ℂ) :
    slTwoLCOrthU2 h v₁ v₂ z =
      slTwoLCU2 h v₁ v₂ z - ((slTwoLCProjRatio h v₁ v₂ : ℝ) : ℂ) • slTwoLCU1 h v₁ v₂ z := rfl

/-- Normalization scalar `c_2(z) = ‖u_2(z, ·) - ratio • u_1(z, ·)‖_{L²}⁻¹` (`(3.11)` at `z = ±i`).
-/
def slTwoLCC2 (h : Hypothesis2_1 a b p q r) (v₁ v₂ : (slMaxOp h).domain) (z : ℂ) : ℝ :=
  ‖(slTwoLCOrthU2 h v₁ v₂ z : SLHilbert a b r)‖⁻¹

/-- First normalized vector `v_1(z, ·) = c_1(z) u_1(z, ·)` (`(3.8)` at `z = ±i`). -/
def slTwoLCV1 (h : Hypothesis2_1 a b p q r) (v₁ v₂ : (slMaxOp h).domain) (z : ℂ) :
    (slMaxOp h).domain :=
  ((slTwoLCC1 h v₁ v₂ z : ℝ) : ℂ) • slTwoLCU1 h v₁ v₂ z

/-- Definitional unfolding of `slTwoLCV1`. -/
theorem slTwoLCV1_def (h : Hypothesis2_1 a b p q r) (v₁ v₂ : (slMaxOp h).domain) (z : ℂ) :
    slTwoLCV1 h v₁ v₂ z = ((slTwoLCC1 h v₁ v₂ z : ℝ) : ℂ) • slTwoLCU1 h v₁ v₂ z := rfl

/-- Second normalized vector `v_2(z, ·) = c_2(z) (u_2(z, ·) - ratio • u_1(z, ·))` (`(830)`–`(831)`
at `z = ±i`). -/
def slTwoLCV2 (h : Hypothesis2_1 a b p q r) (v₁ v₂ : (slMaxOp h).domain) (z : ℂ) :
    (slMaxOp h).domain :=
  ((slTwoLCC2 h v₁ v₂ z : ℝ) : ℂ) • slTwoLCOrthU2 h v₁ v₂ z

/-- Definitional unfolding of `slTwoLCV2`. -/
theorem slTwoLCV2_def (h : Hypothesis2_1 a b p q r) (v₁ v₂ : (slMaxOp h).domain) (z : ℂ) :
    slTwoLCV2 h v₁ v₂ z = ((slTwoLCC2 h v₁ v₂ z : ℝ) : ℂ) • slTwoLCOrthU2 h v₁ v₂ z := rfl

/-- Exact `L²` norm/inner-product evaluations at `z = ±i` and `(835)`–`(837)` formulas for
`c_1(±i)` and `c_2(±i)`. -/
theorem norm_and_c_identities_slTwoLC {h : Hypothesis2_1 a b p q r} {v₁ v₂ : (slMaxOp h).domain}
    (hv : IsRealSLBoundaryFrame h v₁ v₂) :
    ‖(slTwoLCU1 h v₁ v₂ I : SLHilbert a b r)‖ ^ 2 = -(slTwoLCU1PrimeB h v₁ v₂ I).im ∧
    ‖(slTwoLCU1 h v₁ v₂ (-I) : SLHilbert a b r)‖ ^ 2 = (slTwoLCU1PrimeB h v₁ v₂ (-I)).im ∧
    (slTwoLCU1PrimeB h v₁ v₂ I).im < 0 ∧
    ⟪(slTwoLCU1 h v₁ v₂ I : SLHilbert a b r), (slTwoLCU2 h v₁ v₂ I : SLHilbert a b r)⟫_ℂ =
      -((slTwoLCU2PrimeB h v₁ v₂ I).im : ℂ) ∧
    ⟪(slTwoLCU1 h v₁ v₂ (-I) : SLHilbert a b r), (slTwoLCU2 h v₁ v₂ (-I) : SLHilbert a b r)⟫_ℂ =
      -((slTwoLCU2PrimeB h v₁ v₂ I).im : ℂ) ∧
    ‖(slTwoLCU2 h v₁ v₂ I : SLHilbert a b r)‖ ^ 2 = (slTwoLCU2PrimeA h v₁ v₂ I).im ∧
    ‖(slTwoLCOrthU2 h v₁ v₂ I : SLHilbert a b r)‖ ^ 2 =
      (slTwoLCU2PrimeA h v₁ v₂ I).im +
        (slTwoLCU2PrimeB h v₁ v₂ I).im ^ 2 / (slTwoLCU1PrimeB h v₁ v₂ I).im ∧
    ‖(slTwoLCOrthU2 h v₁ v₂ (-I) : SLHilbert a b r)‖ ^ 2 =
      -(slTwoLCU2PrimeA h v₁ v₂ (-I)).im -
        (slTwoLCU2PrimeB h v₁ v₂ (-I)).im ^ 2 / (slTwoLCU1PrimeB h v₁ v₂ (-I)).im ∧
    slTwoLCC1 h v₁ v₂ I = Real.sqrt (-(slTwoLCU1PrimeB h v₁ v₂ I).im)⁻¹ ∧
    slTwoLCC1 h v₁ v₂ (-I) = Real.sqrt ((slTwoLCU1PrimeB h v₁ v₂ (-I)).im)⁻¹ ∧
    slTwoLCC1 h v₁ v₂ (-I) = slTwoLCC1 h v₁ v₂ I ∧
    0 < slTwoLCC1 h v₁ v₂ I ∧
    slTwoLCC2 h v₁ v₂ I = Real.sqrt ((slTwoLCU2PrimeA h v₁ v₂ I).im +
      (slTwoLCU2PrimeB h v₁ v₂ I).im ^ 2 / (slTwoLCU1PrimeB h v₁ v₂ I).im)⁻¹ ∧
    slTwoLCC2 h v₁ v₂ (-I) = slTwoLCC2 h v₁ v₂ I ∧
    0 < slTwoLCC2 h v₁ v₂ I := by
  have hsa := isSelfAdjoint_slSepExt hv.1 0 0
  have hI : I ∈ (slSepExt h v₁ v₂ 0 0).resolventSet := hsa.mem_resolventSet_of_im_ne_zero (by simp)
  have hmI : (-I : ℂ) ∈ (slSepExt h v₁ v₂ 0 0).resolventSet :=
    hsa.mem_resolventSet_of_im_ne_zero (by simp)
  obtain ⟨g11, g12, _, g22⟩ := mul_inner_slTwoLC_eq hv hI hI
  obtain ⟨gm11, gm12, _, gm22⟩ := mul_inner_slTwoLC_eq hv hmI hmI
  obtain ⟨hc1A, hc1B, hc2A, hc2B⟩ := slTwoLCUPrime_conj hv hI
  simp only [Complex.conj_I, map_neg, neg_neg, sub_neg_eq_add] at g11 g12 g22 gm11 gm12 gm22
  simp only [Complex.conj_I] at hc1A hc1B hc2A hc2B
  have h2I_ne : (2 * I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  have hsub_im (w : ℂ) : w - conj w = (2 * I) * (w.im : ℂ) := by
    apply Complex.ext <;> simp; ring
  have hnorm_u1I : ‖(slTwoLCU1 h v₁ v₂ I : SLHilbert a b r)‖ ^ 2 =
      -(slTwoLCU1PrimeB h v₁ v₂ I).im := by
    rw [inner_self_eq_ofReal_norm_sq', hc1B] at g11
    have h1 : (2 * I) * ((‖(slTwoLCU1 h v₁ v₂ I : SLHilbert a b r)‖ ^ 2 : ℝ) : ℂ) =
        (2 * I) * (((-(slTwoLCU1PrimeB h v₁ v₂ I).im : ℝ)) : ℂ) := by
      have hs := hsub_im (slTwoLCU1PrimeB h v₁ v₂ I)
      rw [Complex.ofReal_neg]
      linear_combination g11 - hs
    exact Complex.ofReal_injective (mul_left_cancel₀ h2I_ne h1)
  have hu1_ne : (slTwoLCU1 h v₁ v₂ I : SLHilbert a b r) ≠ 0 := by
    intro h0
    have h0' : slTwoLCU1 h v₁ v₂ I = 0 := Subtype.ext h0
    have hbc := (bcVal_slTwoLCU1 hv.1 hI).2
    rw [h0', bcVal1Right_zero] at hbc
    exact zero_ne_one hbc
  have him1B_neg : (slTwoLCU1PrimeB h v₁ v₂ I).im < 0 := by
    have hp : 0 < ‖(slTwoLCU1 h v₁ v₂ I : SLHilbert a b r)‖ ^ 2 :=
      sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hu1_ne)
    linarith
  have hnorm_u1mI_raw : ‖(slTwoLCU1 h v₁ v₂ (-I) : SLHilbert a b r)‖ ^ 2 =
      -(slTwoLCU1PrimeB h v₁ v₂ I).im := by
    rw [inner_self_eq_ofReal_norm_sq', hc1B] at gm11
    have h1 : (2 * I) * ((‖(slTwoLCU1 h v₁ v₂ (-I) : SLHilbert a b r)‖ ^ 2 : ℝ) : ℂ) =
        (2 * I) * (((-(slTwoLCU1PrimeB h v₁ v₂ I).im : ℝ)) : ℂ) := by
      have hs := hsub_im (slTwoLCU1PrimeB h v₁ v₂ I)
      rw [Complex.ofReal_neg]
      linear_combination -gm11 - hs
    exact Complex.ofReal_injective (mul_left_cancel₀ h2I_ne h1)
  have hnorm_u1_eq : ‖(slTwoLCU1 h v₁ v₂ (-I) : SLHilbert a b r)‖ =
      ‖(slTwoLCU1 h v₁ v₂ I : SLHilbert a b r)‖ := by
    have hsq : ‖(slTwoLCU1 h v₁ v₂ (-I) : SLHilbert a b r)‖ ^ 2 =
        ‖(slTwoLCU1 h v₁ v₂ I : SLHilbert a b r)‖ ^ 2 := hnorm_u1mI_raw.trans hnorm_u1I.symm
    nlinarith [norm_nonneg (slTwoLCU1 h v₁ v₂ (-I) : SLHilbert a b r),
      norm_nonneg (slTwoLCU1 h v₁ v₂ I : SLHilbert a b r)]
  have hnorm_u1mI : ‖(slTwoLCU1 h v₁ v₂ (-I) : SLHilbert a b r)‖ ^ 2 =
      (slTwoLCU1PrimeB h v₁ v₂ (-I)).im := by
    rw [hnorm_u1mI_raw, hc1B, Complex.conj_im]
  have hin12_I : ⟪(slTwoLCU1 h v₁ v₂ I : SLHilbert a b r),
      (slTwoLCU2 h v₁ v₂ I : SLHilbert a b r)⟫_ℂ = -((slTwoLCU2PrimeB h v₁ v₂ I).im : ℂ) := by
    have hrel := (wronskian_and_prime_rel_slTwoLC hv hmI).2.2
    have hneg_a : -slTwoLCU1PrimeA h v₁ v₂ (-I) = conj (slTwoLCU2PrimeB h v₁ v₂ I) := by
      rw [← hc2B, hrel]
    rw [hneg_a] at g12
    apply mul_left_cancel₀ h2I_ne
    have hs := hsub_im (slTwoLCU2PrimeB h v₁ v₂ I)
    linear_combination g12 - hs
  have hin12_mI : ⟪(slTwoLCU1 h v₁ v₂ (-I) : SLHilbert a b r),
      (slTwoLCU2 h v₁ v₂ (-I) : SLHilbert a b r)⟫_ℂ = -((slTwoLCU2PrimeB h v₁ v₂ I).im : ℂ) := by
    have hrel := (wronskian_and_prime_rel_slTwoLC hv hI).2.2
    have hneg_a : -slTwoLCU1PrimeA h v₁ v₂ I = slTwoLCU2PrimeB h v₁ v₂ I := hrel.symm
    rw [hneg_a, hc2B] at gm12
    apply mul_left_cancel₀ h2I_ne
    have hs := hsub_im (slTwoLCU2PrimeB h v₁ v₂ I)
    linear_combination -gm12 - hs
  have hnorm_u2I : ‖(slTwoLCU2 h v₁ v₂ I : SLHilbert a b r)‖ ^ 2 =
      (slTwoLCU2PrimeA h v₁ v₂ I).im := by
    rw [inner_self_eq_ofReal_norm_sq', hc2A] at g22
    have h1 : (2 * I) * ((‖(slTwoLCU2 h v₁ v₂ I : SLHilbert a b r)‖ ^ 2 : ℝ) : ℂ) =
        (2 * I) * ((slTwoLCU2PrimeA h v₁ v₂ I).im : ℂ) := by
      have hs := hsub_im (slTwoLCU2PrimeA h v₁ v₂ I)
      linear_combination g22 + hs
    exact Complex.ofReal_injective (mul_left_cancel₀ h2I_ne h1)
  have hnorm_u2mI : ‖(slTwoLCU2 h v₁ v₂ (-I) : SLHilbert a b r)‖ ^ 2 =
      (slTwoLCU2PrimeA h v₁ v₂ I).im := by
    rw [inner_self_eq_ofReal_norm_sq', hc2A] at gm22
    have h1 : (2 * I) * ((‖(slTwoLCU2 h v₁ v₂ (-I) : SLHilbert a b r)‖ ^ 2 : ℝ) : ℂ) =
        (2 * I) * ((slTwoLCU2PrimeA h v₁ v₂ I).im : ℂ) := by
      have hs := hsub_im (slTwoLCU2PrimeA h v₁ v₂ I)
      linear_combination -gm22 + hs
    exact Complex.ofReal_injective (mul_left_cancel₀ h2I_ne h1)
  have orth_norm_sq_at (z : ℂ)
      (hnu1 : ‖(slTwoLCU1 h v₁ v₂ z : SLHilbert a b r)‖ ^ 2 = -(slTwoLCU1PrimeB h v₁ v₂ I).im)
      (hnu2 : ‖(slTwoLCU2 h v₁ v₂ z : SLHilbert a b r)‖ ^ 2 = (slTwoLCU2PrimeA h v₁ v₂ I).im)
      (hin12 : ⟪(slTwoLCU1 h v₁ v₂ z : SLHilbert a b r),
        (slTwoLCU2 h v₁ v₂ z : SLHilbert a b r)⟫_ℂ = -((slTwoLCU2PrimeB h v₁ v₂ I).im : ℂ)) :
      ‖(slTwoLCOrthU2 h v₁ v₂ z : SLHilbert a b r)‖ ^ 2 =
        (slTwoLCU2PrimeA h v₁ v₂ I).im +
          (slTwoLCU2PrimeB h v₁ v₂ I).im ^ 2 / (slTwoLCU1PrimeB h v₁ v₂ I).im := by
    have horth_z : ⟪(slTwoLCU1 h v₁ v₂ z : SLHilbert a b r),
        (slTwoLCOrthU2 h v₁ v₂ z : SLHilbert a b r)⟫_ℂ = 0 := by
      change ⟪(slTwoLCU1 h v₁ v₂ z : SLHilbert a b r),
        (slTwoLCU2 h v₁ v₂ z : SLHilbert a b r) -
          ((slTwoLCProjRatio h v₁ v₂ : ℝ) : ℂ) • (slTwoLCU1 h v₁ v₂ z : SLHilbert a b r)⟫_ℂ = 0
      rw [inner_sub_right, inner_smul_right, hin12, inner_self_eq_ofReal_norm_sq', hnu1,
        slTwoLCProjRatio]
      have hne : ((slTwoLCU1PrimeB h v₁ v₂ I).im : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr him1B_neg.ne
      push_cast; field_simp [hne]; ring
    let wz : SLHilbert a b r := slTwoLCOrthU2 h v₁ v₂ z
    let u1z : SLHilbert a b r := slTwoLCU1 h v₁ v₂ z
    let u2z : SLHilbert a b r := slTwoLCU2 h v₁ v₂ z
    let ρ : ℝ := slTwoLCProjRatio h v₁ v₂
    have hu2_split : u2z = wz + (ρ : ℂ) • u1z := by
      change u2z = (u2z - (ρ : ℂ) • u1z) + (ρ : ℂ) • u1z; abel
    have hpyth : ⟪u2z, u2z⟫_ℂ = ⟪wz, wz⟫_ℂ + ((ρ ^ 2 : ℝ) : ℂ) * ⟪u1z, u1z⟫_ℂ := by
      have hw1 : ⟪wz, u1z⟫_ℂ = 0 := by rw [← inner_conj_symm, horth_z, map_zero]
      rw [hu2_split, inner_add_left, inner_add_right, inner_add_right, inner_smul_left,
        inner_smul_right, inner_smul_left, inner_smul_right, horth_z, hw1]
      simp only [Complex.conj_ofReal, mul_zero, add_zero, zero_add]
      push_cast; ring
    rw [inner_self_eq_ofReal_norm_sq', inner_self_eq_ofReal_norm_sq',
      inner_self_eq_ofReal_norm_sq', hnu2, hnu1,
      ← Complex.ofReal_mul, ← Complex.ofReal_add] at hpyth
    have hreal : (slTwoLCU2PrimeA h v₁ v₂ I).im =
        ‖wz‖ ^ 2 + ρ ^ 2 * (-(slTwoLCU1PrimeB h v₁ v₂ I).im) :=
      Complex.ofReal_injective hpyth
    have hρ_sq : ρ ^ 2 * (-(slTwoLCU1PrimeB h v₁ v₂ I).im) =
        -((slTwoLCU2PrimeB h v₁ v₂ I).im ^ 2 / (slTwoLCU1PrimeB h v₁ v₂ I).im) := by
      dsimp only [ρ, slTwoLCProjRatio]
      field_simp [him1B_neg.ne]
    linarith
  have hnorm_orthI := orth_norm_sq_at I hnorm_u1I hnorm_u2I hin12_I
  have hnorm_orthmI_raw := orth_norm_sq_at (-I) hnorm_u1mI_raw hnorm_u2mI hin12_mI
  have hnorm_orth_eq : ‖(slTwoLCOrthU2 h v₁ v₂ (-I) : SLHilbert a b r)‖ =
      ‖(slTwoLCOrthU2 h v₁ v₂ I : SLHilbert a b r)‖ := by
    have hsq := hnorm_orthmI_raw.trans hnorm_orthI.symm
    nlinarith [norm_nonneg (slTwoLCOrthU2 h v₁ v₂ (-I) : SLHilbert a b r),
      norm_nonneg (slTwoLCOrthU2 h v₁ v₂ I : SLHilbert a b r)]
  have hnorm_orthmI : ‖(slTwoLCOrthU2 h v₁ v₂ (-I) : SLHilbert a b r)‖ ^ 2 =
      -(slTwoLCU2PrimeA h v₁ v₂ (-I)).im -
        (slTwoLCU2PrimeB h v₁ v₂ (-I)).im ^ 2 / (slTwoLCU1PrimeB h v₁ v₂ (-I)).im := by
    rw [hnorm_orthmI_raw, hc2A, hc2B, hc1B, Complex.conj_im, Complex.conj_im, Complex.conj_im]
    field_simp [him1B_neg.ne]
    ring
  have horth_ne : (slTwoLCOrthU2 h v₁ v₂ I : SLHilbert a b r) ≠ 0 := by
    intro h0
    have h0' : slTwoLCOrthU2 h v₁ v₂ I = 0 := Subtype.ext h0
    have hbcL : bcVal1Left h v₂ (slTwoLCOrthU2 h v₁ v₂ I) = 1 := by
      rw [slTwoLCOrthU2, bcVal1Left_sub, bcVal1Left_smul, (bcVal_slTwoLCU2 hv.1 hI).1,
        (bcVal_slTwoLCU1 hv.1 hI).1, mul_zero, sub_zero]
    rw [h0', bcVal1Left_zero] at hbcL
    exact zero_ne_one hbcL
  have hc1_I : slTwoLCC1 h v₁ v₂ I = Real.sqrt (-(slTwoLCU1PrimeB h v₁ v₂ I).im)⁻¹ := by
    rw [slTwoLCC1, ← Real.sqrt_sq (norm_nonneg _), hnorm_u1I, Real.sqrt_inv]
  have hc1_eq : slTwoLCC1 h v₁ v₂ (-I) = slTwoLCC1 h v₁ v₂ I := by
    rw [slTwoLCC1, slTwoLCC1, hnorm_u1_eq]
  have hc1_mI : slTwoLCC1 h v₁ v₂ (-I) = Real.sqrt ((slTwoLCU1PrimeB h v₁ v₂ (-I)).im)⁻¹ := by
    rw [slTwoLCC1, ← Real.sqrt_sq (norm_nonneg _), hnorm_u1mI, Real.sqrt_inv]
  have hc1_pos : 0 < slTwoLCC1 h v₁ v₂ I :=
    inv_pos.mpr (norm_pos_iff.mpr hu1_ne)
  have hc2_I : slTwoLCC2 h v₁ v₂ I = Real.sqrt ((slTwoLCU2PrimeA h v₁ v₂ I).im +
      (slTwoLCU2PrimeB h v₁ v₂ I).im ^ 2 / (slTwoLCU1PrimeB h v₁ v₂ I).im)⁻¹ := by
    rw [slTwoLCC2, ← Real.sqrt_sq (norm_nonneg _), hnorm_orthI, Real.sqrt_inv]
  have hc2_eq : slTwoLCC2 h v₁ v₂ (-I) = slTwoLCC2 h v₁ v₂ I := by
    rw [slTwoLCC2, slTwoLCC2, hnorm_orth_eq]
  have hc2_pos : 0 < slTwoLCC2 h v₁ v₂ I :=
    inv_pos.mpr (norm_pos_iff.mpr horth_ne)
  exact ⟨hnorm_u1I, hnorm_u1mI, him1B_neg, hin12_I, hin12_mI, hnorm_u2I, hnorm_orthI,
    hnorm_orthmI, hc1_I, hc1_mI, hc1_eq, hc1_pos, hc2_I, hc2_eq, hc2_pos⟩

/-- Membership of `u_1(z, ·)` and `u_2(z, ·)` in `(slMinOp h).deficiencySubspace z` for
`z ∈ ρ(T_{0,0})`, and basis decomposition `u = ũ(b) • u_1(z) + ũ(a) • u_2(z)` of every element of
`(slMinOp h).deficiencySubspace z`. -/
theorem mem_and_decomp_deficiencySubspace_slTwoLC {h : Hypothesis2_1 a b p q r}
    {v₁ v₂ : (slMaxOp h).domain} (hv : IsSLBoundaryFrame h v₁ v₂) {z : ℂ}
    (hz : z ∈ (slSepExt h v₁ v₂ 0 0).resolventSet) :
    (slTwoLCU1 h v₁ v₂ z : SLHilbert a b r) ∈ (slMinOp h).deficiencySubspace z ∧
    (slTwoLCU2 h v₁ v₂ z : SLHilbert a b r) ∈ (slMinOp h).deficiencySubspace z ∧
    ∀ {u : SLHilbert a b r}, u ∈ (slMinOp h).deficiencySubspace z →
      ∃ c₁ c₂ : ℂ, u = c₁ • (slTwoLCU1 h v₁ v₂ z : SLHilbert a b r) +
        c₂ • (slTwoLCU2 h v₁ v₂ z : SLHilbert a b r) := by
  have mem_def (w : (slMaxOp h).domain) (hw : slMaxOp h w = z • (w : SLHilbert a b r)) :
      (w : SLHilbert a b r) ∈ (slMinOp h).deficiencySubspace z := by
    rw [LinearPMap.mem_deficiencySubspace_iff]
    have hadj : (w : SLHilbert a b r) ∈ (slMinOp h)†.domain := (adjoint_slMinOp h).symm ▸ w.2
    exact ⟨hadj, ((LinearPMap.ext_iff.mp (adjoint_slMinOp h)).2
      (x := (w : SLHilbert a b r)) (hf := hadj) (hg := w.2)).trans hw⟩
  refine ⟨mem_def _ (slMaxOp_slTwoLCU1 hv hz), mem_def _ (slMaxOp_slTwoLCU2 hv hz),
    fun {u} hu ↦ ?_⟩
  obtain ⟨hu_adj, hTu⟩ := (LinearPMap.mem_deficiencySubspace_iff _ z u).mp hu
  have hu_max : u ∈ (slMaxOp h).domain := adjoint_slMinOp h ▸ hu_adj
  let u_m : (slMaxOp h).domain := ⟨u, hu_max⟩
  have hu_op : slMaxOp h u_m = z • u :=
    ((LinearPMap.ext_iff.mp (adjoint_slMinOp h)).2
      (x := u) (hf := hu_adj) (hg := hu_max)).symm.trans hTu
  let c₁ := bcVal1Right h v₂ u_m
  let c₂ := bcVal1Left h v₂ u_m
  let T₀ := slSepExt h v₁ v₂ 0 0
  let d : (slMaxOp h).domain := u_m - (c₁ • slTwoLCU1 h v₁ v₂ z + c₂ • slTwoLCU2 h v₁ v₂ z)
  obtain ⟨h1L, h1R⟩ := bcVal_slTwoLCU1 hv hz
  obtain ⟨h2L, h2R⟩ := bcVal_slTwoLCU2 hv hz
  have hd_mem : (d : SLHilbert a b r) ∈ T₀.domain :=
    (mem_slSepExt_zero_domain_of_mem h v₁ v₂ d).mpr <| by
      simp only [d, bcVal1Left_sub, bcVal1Left_add, bcVal1Left_smul,
        bcVal1Right_sub, bcVal1Right_add, bcVal1Right_smul, h1L, h1R, h2L, h2R, c₁, c₂]
      exact ⟨by ring, by ring⟩
  have hd_op : T₀ ⟨d.1, hd_mem⟩ = z • (d : SLHilbert a b r) := by
    rw [slSepExt_apply_eq h v₁ v₂ 0 0 ⟨d.1, hd_mem⟩]
    change slMaxOp h (u_m - (c₁ • slTwoLCU1 h v₁ v₂ z + c₂ • slTwoLCU2 h v₁ v₂ z)) =
      z • (u - (c₁ • (slTwoLCU1 h v₁ v₂ z : SLHilbert a b r) +
        c₂ • (slTwoLCU2 h v₁ v₂ z : SLHilbert a b r)))
    rw [LinearPMap.map_sub, LinearPMap.map_add, LinearPMap.map_smul, LinearPMap.map_smul,
      hu_op, slMaxOp_slTwoLCU1 hv hz, slMaxOp_slTwoLCU2 hv hz, smul_sub, smul_add,
      smul_comm z c₁, smul_comm z c₂]
  have hd_zero := T₀.eq_zero_of_apply_eq_smul hz ⟨d.1, hd_mem⟩ hd_op
  exact ⟨c₁, c₂, sub_eq_zero.mp (congrArg Subtype.val hd_zero)⟩

/-- Canonical deficiency-subspace elements `v_1(i, ·), v_2(i, ·) ∈ 𝒩_i`. -/
def slTwoLCBasisPlus {h : Hypothesis2_1 a b p q r} {v₁ v₂ : (slMaxOp h).domain}
    (hv : IsRealSLBoundaryFrame h v₁ v₂) : Fin 2 → (slMinOp h).deficiencyPlus :=
  have hI : I ∈ (slSepExt h v₁ v₂ 0 0).resolventSet :=
    (isSelfAdjoint_slSepExt hv.1 0 0).mem_resolventSet_of_im_ne_zero (by simp)
  have hm := mem_and_decomp_deficiencySubspace_slTwoLC hv.1 hI
  ![⟨(slTwoLCV1 h v₁ v₂ I : SLHilbert a b r), Submodule.smul_mem _ _ hm.1⟩,
    ⟨(slTwoLCV2 h v₁ v₂ I : SLHilbert a b r),
      Submodule.smul_mem _ _ (Submodule.sub_mem _ hm.2.1 (Submodule.smul_mem _ _ hm.1))⟩]

/-- Canonical deficiency-subspace elements `v_1(-i, ·), v_2(-i, ·) ∈ 𝒩_{-i}`. -/
def slTwoLCBasisMinus {h : Hypothesis2_1 a b p q r} {v₁ v₂ : (slMaxOp h).domain}
    (hv : IsRealSLBoundaryFrame h v₁ v₂) : Fin 2 → (slMinOp h).deficiencyMinus :=
  have hmI : (-I : ℂ) ∈ (slSepExt h v₁ v₂ 0 0).resolventSet :=
    (isSelfAdjoint_slSepExt hv.1 0 0).mem_resolventSet_of_im_ne_zero (by simp)
  have hm := mem_and_decomp_deficiencySubspace_slTwoLC hv.1 hmI
  ![⟨(slTwoLCV1 h v₁ v₂ (-I) : SLHilbert a b r), Submodule.smul_mem _ _ hm.1⟩,
    ⟨(slTwoLCV2 h v₁ v₂ (-I) : SLHilbert a b r),
      Submodule.smul_mem _ _ (Submodule.sub_mem _ hm.2.1 (Submodule.smul_mem _ _ hm.1))⟩]

@[simp] theorem coe_slTwoLCBasisPlus_zero {h : Hypothesis2_1 a b p q r}
    {v₁ v₂ : (slMaxOp h).domain} (hv : IsRealSLBoundaryFrame h v₁ v₂) :
    (slTwoLCBasisPlus hv 0 : SLHilbert a b r) = (slTwoLCV1 h v₁ v₂ I : SLHilbert a b r) := rfl

@[simp] theorem coe_slTwoLCBasisPlus_one {h : Hypothesis2_1 a b p q r}
    {v₁ v₂ : (slMaxOp h).domain} (hv : IsRealSLBoundaryFrame h v₁ v₂) :
    (slTwoLCBasisPlus hv 1 : SLHilbert a b r) = (slTwoLCV2 h v₁ v₂ I : SLHilbert a b r) := rfl

@[simp] theorem coe_slTwoLCBasisMinus_zero {h : Hypothesis2_1 a b p q r}
    {v₁ v₂ : (slMaxOp h).domain} (hv : IsRealSLBoundaryFrame h v₁ v₂) :
    (slTwoLCBasisMinus hv 0 : SLHilbert a b r) = (slTwoLCV1 h v₁ v₂ (-I) : SLHilbert a b r) := rfl

@[simp] theorem coe_slTwoLCBasisMinus_one {h : Hypothesis2_1 a b p q r}
    {v₁ v₂ : (slMaxOp h).domain} (hv : IsRealSLBoundaryFrame h v₁ v₂) :
    (slTwoLCBasisMinus hv 1 : SLHilbert a b r) = (slTwoLCV2 h v₁ v₂ (-I) : SLHilbert a b r) := rfl

/-- Orthonormality and Parseval spanning of `{v_1(i, ·), v_2(i, ·)}` on `𝒩_i` and of
`{v_1(-i, ·), v_2(-i, ·)}` on `𝒩_{-i}` (`(3.8)`–`(3.11)`). -/
theorem orthonormal_and_parseval_slTwoLCBasis {h : Hypothesis2_1 a b p q r}
    {v₁ v₂ : (slMaxOp h).domain} (hv : IsRealSLBoundaryFrame h v₁ v₂) :
    Orthonormal ℂ (slTwoLCBasisPlus hv) ∧
    (∀ η : (slMinOp h).deficiencyPlus,
      η = ∑ j : Fin 2, ⟪slTwoLCBasisPlus hv j, η⟫_ℂ • slTwoLCBasisPlus hv j) ∧
    Orthonormal ℂ (slTwoLCBasisMinus hv) ∧
    (∀ η : (slMinOp h).deficiencyMinus,
      η = ∑ j : Fin 2, ⟪slTwoLCBasisMinus hv j, η⟫_ℂ • slTwoLCBasisMinus hv j) := by
  have hid := norm_and_c_identities_slTwoLC hv
  obtain ⟨hnu1I, _, him1B_neg, hin12I, hin12mI, _, _, _, _, _, hc1_eq, hc1_pos, _,
    hc2_eq, hc2_pos⟩ := hid
  have hc1_ne : slTwoLCC1 h v₁ v₂ I ≠ 0 := hc1_pos.ne'
  have hc2_ne : slTwoLCC2 h v₁ v₂ I ≠ 0 := hc2_pos.ne'
  have horth_vec (z : ℂ)
      (hnu1 : ‖(slTwoLCU1 h v₁ v₂ z : SLHilbert a b r)‖ = (slTwoLCC1 h v₁ v₂ z)⁻¹)
      (hnw : ‖(slTwoLCOrthU2 h v₁ v₂ z : SLHilbert a b r)‖ = (slTwoLCC2 h v₁ v₂ z)⁻¹)
      (hc1z_pos : 0 < slTwoLCC1 h v₁ v₂ z) (hc2z_pos : 0 < slTwoLCC2 h v₁ v₂ z)
      (hin12 : ⟪(slTwoLCU1 h v₁ v₂ z : SLHilbert a b r),
        (slTwoLCU2 h v₁ v₂ z : SLHilbert a b r)⟫_ℂ = -((slTwoLCU2PrimeB h v₁ v₂ I).im : ℂ))
      (hnu1_sq : ‖(slTwoLCU1 h v₁ v₂ z : SLHilbert a b r)‖ ^ 2 =
        -(slTwoLCU1PrimeB h v₁ v₂ I).im) :
      ‖(slTwoLCV1 h v₁ v₂ z : SLHilbert a b r)‖ = 1 ∧
      ‖(slTwoLCV2 h v₁ v₂ z : SLHilbert a b r)‖ = 1 ∧
      ⟪(slTwoLCV1 h v₁ v₂ z : SLHilbert a b r),
        (slTwoLCV2 h v₁ v₂ z : SLHilbert a b r)⟫_ℂ = 0 := by
    have hn1 : ‖(slTwoLCV1 h v₁ v₂ z : SLHilbert a b r)‖ = 1 := by
      change ‖((slTwoLCC1 h v₁ v₂ z : ℝ) : ℂ) • (slTwoLCU1 h v₁ v₂ z : SLHilbert a b r)‖ = 1
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hc1z_pos.le, hnu1,
        mul_inv_cancel₀ hc1z_pos.ne']
    have hn2 : ‖(slTwoLCV2 h v₁ v₂ z : SLHilbert a b r)‖ = 1 := by
      change ‖((slTwoLCC2 h v₁ v₂ z : ℝ) : ℂ) • (slTwoLCOrthU2 h v₁ v₂ z : SLHilbert a b r)‖ = 1
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hc2z_pos.le, hnw,
        mul_inv_cancel₀ hc2z_pos.ne']
    have hin : ⟪(slTwoLCV1 h v₁ v₂ z : SLHilbert a b r),
        (slTwoLCV2 h v₁ v₂ z : SLHilbert a b r)⟫_ℂ = 0 := by
      change ⟪((slTwoLCC1 h v₁ v₂ z : ℝ) : ℂ) • (slTwoLCU1 h v₁ v₂ z : SLHilbert a b r),
        ((slTwoLCC2 h v₁ v₂ z : ℝ) : ℂ) •
          ((slTwoLCU2 h v₁ v₂ z : SLHilbert a b r) -
            ((slTwoLCProjRatio h v₁ v₂ : ℝ) : ℂ) • (slTwoLCU1 h v₁ v₂ z : SLHilbert a b r))⟫_ℂ = 0
      rw [inner_smul_left, inner_smul_right, inner_sub_right, inner_smul_right, hin12,
        inner_self_eq_ofReal_norm_sq', hnu1_sq, slTwoLCProjRatio]
      have hne : ((slTwoLCU1PrimeB h v₁ v₂ I).im : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr him1B_neg.ne
      push_cast; field_simp [hne]; ring
    exact ⟨hn1, hn2, hin⟩
  obtain ⟨hn1P, hn2P, hinP⟩ := horth_vec I
    (by rw [slTwoLCC1, inv_inv]) (by rw [slTwoLCC2, inv_inv]) hc1_pos hc2_pos hin12I hnu1I
  have hnu1mI_sq : ‖(slTwoLCU1 h v₁ v₂ (-I) : SLHilbert a b r)‖ ^ 2 =
      -(slTwoLCU1PrimeB h v₁ v₂ I).im := by
    have h1 : ‖(slTwoLCU1 h v₁ v₂ (-I) : SLHilbert a b r)‖ =
        ‖(slTwoLCU1 h v₁ v₂ I : SLHilbert a b r)‖ := by
      have hc := inv_inj.mp (by rw [← slTwoLCC1, ← slTwoLCC1, hc1_eq] :
        ‖(slTwoLCU1 h v₁ v₂ (-I) : SLHilbert a b r)‖⁻¹ =
          ‖(slTwoLCU1 h v₁ v₂ I : SLHilbert a b r)‖⁻¹)
      exact hc
    rw [h1, hnu1I]
  obtain ⟨hn1M, hn2M, hinM⟩ := horth_vec (-I)
    (by rw [slTwoLCC1, inv_inv]) (by rw [slTwoLCC2, inv_inv])
    (hc1_eq ▸ hc1_pos) (hc2_eq ▸ hc2_pos) hin12mI hnu1mI_sq
  have horthP : Orthonormal ℂ (slTwoLCBasisPlus hv) := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one,
      ↓reduceIte, Fin.zero_eq_one_iff, Fin.one_eq_zero_iff, Nat.succ_ne_self,
      Submodule.coe_inner, coe_slTwoLCBasisPlus_zero, coe_slTwoLCBasisPlus_one]
    · rw [inner_self_eq_ofReal_norm_sq', hn1P]; norm_num
    · exact hinP
    · rw [← inner_conj_symm, hinP, map_zero]
    · rw [inner_self_eq_ofReal_norm_sq', hn2P]; norm_num
  have horthM : Orthonormal ℂ (slTwoLCBasisMinus hv) := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one,
      ↓reduceIte, Fin.zero_eq_one_iff, Fin.one_eq_zero_iff, Nat.succ_ne_self,
      Submodule.coe_inner, coe_slTwoLCBasisMinus_zero, coe_slTwoLCBasisMinus_one]
    · rw [inner_self_eq_ofReal_norm_sq', hn1M]; norm_num
    · exact hinM
    · rw [← inner_conj_symm, hinM, map_zero]
    · rw [inner_self_eq_ofReal_norm_sq', hn2M]; norm_num
  have parseval_of {z : ℂ} (hz : z ∈ (slSepExt h v₁ v₂ 0 0).resolventSet)
      {bVec : Fin 2 → (slMinOp h).deficiencySubspace z}
      (hb : Orthonormal ℂ bVec)
      (hb0 : (bVec 0 : SLHilbert a b r) = (slTwoLCV1 h v₁ v₂ z : SLHilbert a b r))
      (hb1 : (bVec 1 : SLHilbert a b r) = (slTwoLCV2 h v₁ v₂ z : SLHilbert a b r))
      (hc1z : slTwoLCC1 h v₁ v₂ z ≠ 0) (hc2z : slTwoLCC2 h v₁ v₂ z ≠ 0)
      (η : (slMinOp h).deficiencySubspace z) :
      η = ∑ j : Fin 2, ⟪bVec j, η⟫_ℂ • bVec j := by
    obtain ⟨α₁, α₂, hη⟩ := (mem_and_decomp_deficiencySubspace_slTwoLC hv.1 hz).2.2 η.2
    have hcc1 : ((slTwoLCC1 h v₁ v₂ z : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc1z
    have hcc2 : ((slTwoLCC2 h v₁ v₂ z : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc2z
    have hu1_eq : (slTwoLCU1 h v₁ v₂ z : SLHilbert a b r) =
        ((slTwoLCC1 h v₁ v₂ z : ℝ) : ℂ)⁻¹ • (bVec 0 : SLHilbert a b r) := by
      rw [hb0]; change _ = _ • (((slTwoLCC1 h v₁ v₂ z : ℝ) : ℂ) • _)
      rw [smul_smul, inv_mul_cancel₀ hcc1, one_smul]
    have hu2_eq : (slTwoLCU2 h v₁ v₂ z : SLHilbert a b r) =
        ((slTwoLCC2 h v₁ v₂ z : ℝ) : ℂ)⁻¹ • (bVec 1 : SLHilbert a b r) +
          (((slTwoLCProjRatio h v₁ v₂ : ℝ) : ℂ) * ((slTwoLCC1 h v₁ v₂ z : ℝ) : ℂ)⁻¹) •
            (bVec 0 : SLHilbert a b r) := by
      rw [hb1, hb0]
      change (slTwoLCU2 h v₁ v₂ z : SLHilbert a b r) =
        ((slTwoLCC2 h v₁ v₂ z : ℝ) : ℂ)⁻¹ •
          (((slTwoLCC2 h v₁ v₂ z : ℝ) : ℂ) •
            ((slTwoLCU2 h v₁ v₂ z : SLHilbert a b r) -
              ((slTwoLCProjRatio h v₁ v₂ : ℝ) : ℂ) • (slTwoLCU1 h v₁ v₂ z : SLHilbert a b r))) +
        (((slTwoLCProjRatio h v₁ v₂ : ℝ) : ℂ) * ((slTwoLCC1 h v₁ v₂ z : ℝ) : ℂ)⁻¹) •
          (((slTwoLCC1 h v₁ v₂ z : ℝ) : ℂ) • (slTwoLCU1 h v₁ v₂ z : SLHilbert a b r))
      rw [smul_smul, inv_mul_cancel₀ hcc2, one_smul, smul_smul, mul_assoc, inv_mul_cancel₀ hcc1,
        mul_one]
      abel
    let β₀ : ℂ := α₁ * ((slTwoLCC1 h v₁ v₂ z : ℝ) : ℂ)⁻¹ +
      α₂ * (((slTwoLCProjRatio h v₁ v₂ : ℝ) : ℂ) * ((slTwoLCC1 h v₁ v₂ z : ℝ) : ℂ)⁻¹)
    let β₁ : ℂ := α₂ * ((slTwoLCC2 h v₁ v₂ z : ℝ) : ℂ)⁻¹
    have hη_sub : η = β₀ • bVec 0 + β₁ • bVec 1 := by
      refine Subtype.ext ?_
      change (η : SLHilbert a b r) = β₀ • (bVec 0 : SLHilbert a b r) +
        β₁ • (bVec 1 : SLHilbert a b r)
      rw [hη, hu1_eq, hu2_eq]
      dsimp only [β₀, β₁]
      module
    have horth_ij := orthonormal_iff_ite.mp hb
    rw [Fin.sum_univ_two, hη_sub]
    simp only [inner_add_right, inner_smul_right, horth_ij, Fin.isValue, ↓reduceIte,
      Fin.zero_eq_one_iff, Fin.one_eq_zero_iff, Nat.succ_ne_self, mul_one, mul_zero, add_zero,
      zero_add]
  have hI_res : I ∈ (slSepExt h v₁ v₂ 0 0).resolventSet :=
    (isSelfAdjoint_slSepExt hv.1 0 0).mem_resolventSet_of_im_ne_zero (by simp)
  have hmI_res : (-I : ℂ) ∈ (slSepExt h v₁ v₂ 0 0).resolventSet :=
    (isSelfAdjoint_slSepExt hv.1 0 0).mem_resolventSet_of_im_ne_zero (by simp)
  exact ⟨horthP, parseval_of hI_res horthP rfl rfl hc1_ne hc2_ne,
    horthM, parseval_of hmI_res horthM rfl rfl (hc1_eq ▸ hc1_ne) (hc2_eq ▸ hc2_ne)⟩

end TwoLimitCircleBasis

end Papers.arxiv_2110_15913

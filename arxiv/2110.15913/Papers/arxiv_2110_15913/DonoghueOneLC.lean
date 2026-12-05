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
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent

/-!
# Donoghue $m$-Functions: One Limit-Circle Endpoint

This module formalizes Section 4 (`\lb{s3}`, lines 953–1002 of
`main.tex`) under standard Lean axioms:
* Constructive existence, uniqueness, and conjugation symmetry (`(985)`) of the Weyl–Titchmarsh
  solution `ψ(z, ·) ∈ dom(T_max)` satisfying `T_max ψ(z) = z • ψ(z)` and `ψ̃(z, a) = 1` for every
  `z ∈ ρ(T_0)` (`Hypothesis 4.1`, `\lb{h3.1}`).
* Green's formula identity `(z - conj ζ) ⟪ψ(ζ), ψ(z)⟫ = m_0(z) - m_0(conj ζ)` for
  `m_0(z) := ψ̃'(z, a)`, strict positivity `(m_0(i)).im = ‖ψ(i)‖² > 0`, and identification of the
  one-dimensional deficiency subspace `𝒩_i = ℂ ∙ ψ(i)`.
* **Theorem 4.2 (`\lb{t3.2}`)**: evaluation `M_{T_γ, 𝒩_i}^{Do}(±i) = ±i I_{𝒩_i}`, exact Dirichlet
  formula `M_{T_0, 𝒩_i}^{Do}(z) = (-i + (m_0(z) - m_0(-i)) / Im(m_0(i))) I_{𝒩_i}`, nonvanishing of
  `cot(γ) + m_0(z)` for `γ ∈ (0, π)` and `z ∈ ℂ \ ℝ`, and the **repaired** general extension
  formula restoring the normalization factor `[Im(m_0(i))]⁻¹ = ‖ψ(i)‖⁻²` in the rank-one term
  (together with its closed-form scalar representation on `𝒩_i`).
* Exact characterization and disproof of the unnormalized rank-one formula printed in
  `main.tex` lines 997–999 whenever `Im(m_0(i)) ≠ 1` and `m_0(z) ∉ {m_0(i), m_0(-i)}`, together
  with nonnegativity-based nonconstancy `m_0(-1 + i) ≠ m_0(±i)` and frame-rescaling counterexample
  generation on every nonnegative Hypothesis 4.1 realization.

## Formalization notes

In Theorem 4.2 (`\lb{t3.2}`, lines 997–999 of `main.tex`, and repeated in `(5.19)`), the
displayed rank-one perturbation term
`(i - z) ((ψ̃'(z, a) - ψ̃'(-i, a)) / (cot γ + ψ̃'(z, a))) (ψ(conj z, ·), ·)_{L²} ψ(i, ·)|_{𝒩_i}`
omits the normalization factor `[Im(ψ̃'(i, a))]⁻¹ = ‖ψ(i, ·)‖_{L²}⁻²` arising from the orthogonal
projection `P_{𝒩_i} f = ‖ψ(i)‖⁻² (ψ(i), f)_{L²} ψ(i)` onto `𝒩_i = span{ψ(i)}`. See
`README.md#formalization-notes` and `donoghueMDeficiency_slOneLCExt_eq_unnormalized_iff` /
`exists_rescaled_frame_donoghueMDeficiency_ne_unnormalized` below.
-/

@[expose] public section

noncomputable section

open Complex Filter Function MeasureTheory Set
open scoped ComplexConjugate ENNReal InnerProductSpace LinearPMap NNReal Topology

namespace Papers.arxiv_2110_15913

section OneLimitCircleDonoghue

variable {a b : EReal} {p q r : ℝ → ℝ}

private lemma inner_self_eq_ofReal_norm_sq {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℂ H] (x : H) : ⟪x, x⟫_ℂ = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
  rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
  rfl

private lemma conj_mem_resolventSet_of_isSelfAdjoint {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    {z : ℂ} (hz : z ∈ A.resolventSet) : conj z ∈ A.resolventSet := by
  by_cases him : z.im = 0
  · rwa [Complex.conj_eq_iff_im.mpr him]
  · exact hA.mem_resolventSet_of_im_ne_zero (by simpa using him)

private lemma resolvent_eq_of_smul_sub_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {A : H →ₗ.[ℂ] H} {z : ℂ}
    (hz : z ∈ A.resolventSet) {y : H} (w : A.domain) (hw : z • (w : H) - A w = y) :
    A.resolvent z y = (w : H) := by
  let r₀ : A.domain := ⟨A.resolvent z y, A.resolvent_mem_domain hz y⟩
  have hr₀ : A r₀ = z • (r₀ : H) - y :=
    sub_eq_zero.mp (by rw [← A.smul_sub_apply_resolvent hz y]; abel)
  have hw' : A w = z • (w : H) - y := sub_eq_zero.mp (by rw [← hw]; abel)
  have hdiff : A (r₀ - w) = z • ((r₀ - w : A.domain) : H) := by
    have hcoe : ((r₀ - w : A.domain) : H) = (r₀ : H) - (w : H) := rfl
    rw [LinearPMap.map_sub, hr₀, hw', hcoe, smul_sub]
    abel
  have hzero := A.eq_zero_of_apply_eq_smul hz (r₀ - w) hdiff
  exact sub_eq_zero.mp (congrArg Subtype.val hzero)

private lemma coe_slMaxConj_eq (h : Hypothesis2_1 a b p q r) (f : (slMaxOp h).domain) :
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

private lemma conjLp_smul_eq (c : ℂ) (x : SLHilbert a b r) :
    conjLp (c • x) = conj c • conjLp x := by
  refine Lp.ext ?_
  filter_upwards [coeFn_conjLp (c • x), coeFn_conjLp x, Lp.coeFn_smul c x,
    Lp.coeFn_smul (conj c) (conjLp x)] with t h1 h2 h3 h4
  rw [h1, h4, Pi.smul_apply, smul_eq_mul, h2, h3, Pi.smul_apply, smul_eq_mul, map_mul]

private lemma realLeftFrame_bcVal {h : Hypothesis2_1 a b p q r} {v₁ v₂ : (slMaxOp h).domain}
    (hv : IsRealSLLeftBoundaryFrame h v₁ v₂) :
    bcVal1Left h v₂ v₁ = 1 ∧ bcVal2Left h v₁ v₁ = 0 ∧
      bcVal1Left h v₂ v₂ = 0 ∧ bcVal2Left h v₁ v₂ = 1 := by
  have := rightFilter_neBot h.lt
  have hswap : ∀ f g : (slMaxOp h).domain, wronskianLeft h g f = -wronskianLeft h f g :=
    fun f g ↦ tendsto_nhds_unique (tendsto_wronskianLeft h g f)
      ((tendsto_wronskianLeft h f g).neg.congr'
        (Eventually.of_forall fun t ↦ (slWronskian_swap _ _ _ _ t).symm))
  have hw12 : wronskianLeft h v₁ v₂ = 1 := by
    have h1 := hv.1.1; rwa [wronskianConjLeft_eq, hv.2.1] at h1
  have hw11 : wronskianLeft h v₁ v₁ = 0 := by
    have h1 := hv.1.2.1; rwa [wronskianConjLeft_eq, hv.2.1] at h1
  have hw22 : wronskianLeft h v₂ v₂ = 0 := by
    have h1 := hv.1.2.2; rwa [wronskianConjLeft_eq, hv.2.2] at h1
  exact ⟨by rw [bcVal1Left_def, hswap v₁ v₂, neg_neg, hw12],
    by rw [bcVal2Left_def, hw11],
    by rw [bcVal1Left_def, hw22, neg_zero],
    by rw [bcVal2Left_def, hw12]⟩

/-- Constructive Weyl–Titchmarsh solution `ψ(z, ·) ∈ dom(T_max)` in the one-limit-circle setting
(`Hypothesis 4.1`, `\lb{h3.1}`), defined for `z ∈ ρ(T_0)` via the resolvent of
`T_0 = slOneLCExt h v₁ v₂ 0` applied to `(T_max - z) v₁`. -/
def slOneLCWeylSol (h : Hypothesis2_1 a b p q r) (v₁ v₂ : (slMaxOp h).domain) (z : ℂ) :
    (slMaxOp h).domain :=
  let _ := Classical.propDecidable (z ∈ (slOneLCExt h v₁ v₂ 0).resolventSet)
  if hz : z ∈ (slOneLCExt h v₁ v₂ 0).resolventSet then
    let r_z : SLHilbert a b r :=
      (slOneLCExt h v₁ v₂ 0).resolvent z (slMaxOp h v₁ - z • (v₁ : SLHilbert a b r))
    v₁ + ⟨r_z, slOneLCExt_domain_le h v₁ v₂ 0
      ((slOneLCExt h v₁ v₂ 0).resolvent_mem_domain hz _)⟩
  else 0

/-- Definitional unfolding of `slOneLCWeylSol`. -/
theorem slOneLCWeylSol_def (h : Hypothesis2_1 a b p q r) (v₁ v₂ : (slMaxOp h).domain) (z : ℂ) :
    slOneLCWeylSol h v₁ v₂ z =
      (let _ := Classical.propDecidable (z ∈ (slOneLCExt h v₁ v₂ 0).resolventSet)
       if hz : z ∈ (slOneLCExt h v₁ v₂ 0).resolventSet then
         let r_z : SLHilbert a b r :=
           (slOneLCExt h v₁ v₂ 0).resolvent z (slMaxOp h v₁ - z • (v₁ : SLHilbert a b r))
         v₁ + ⟨r_z, slOneLCExt_domain_le h v₁ v₂ 0
           ((slOneLCExt h v₁ v₂ 0).resolvent_mem_domain hz _)⟩
       else 0) := rfl

/-- Weyl–Titchmarsh $m$-function `m_0(z) = ψ̃'(z, a)` associated with `T_0` and the boundary frame
`(v₁, v₂)`. -/
def slOneLCWeylM (h : Hypothesis2_1 a b p q r) (v₁ v₂ : (slMaxOp h).domain) (z : ℂ) : ℂ :=
  bcVal2Left h v₁ (slOneLCWeylSol h v₁ v₂ z)

/-- Definitional unfolding of `slOneLCWeylM`. -/
theorem slOneLCWeylM_def (h : Hypothesis2_1 a b p q r) (v₁ v₂ : (slMaxOp h).domain) (z : ℂ) :
    slOneLCWeylM h v₁ v₂ z = bcVal2Left h v₁ (slOneLCWeylSol h v₁ v₂ z) := rfl

/-- For `z ∈ ρ(T_0)`, `ψ(z)` solves `T_max ψ(z) = z • ψ(z)`. -/
theorem slMaxOp_slOneLCWeylSol (h : Hypothesis2_1 a b p q r) (v₁ v₂ : (slMaxOp h).domain)
    {z : ℂ} (hz : z ∈ (slOneLCExt h v₁ v₂ 0).resolventSet) :
    slMaxOp h (slOneLCWeylSol h v₁ v₂ z) =
      z • (slOneLCWeylSol h v₁ v₂ z : SLHilbert a b r) := by
  classical
  let T₀ := slOneLCExt h v₁ v₂ 0
  let f_z : SLHilbert a b r := slMaxOp h v₁ - z • (v₁ : SLHilbert a b r)
  let r_dom : T₀.domain := ⟨T₀.resolvent z f_z, T₀.resolvent_mem_domain hz f_z⟩
  have hr_eq : T₀ r_dom = z • (r_dom : SLHilbert a b r) - f_z :=
    sub_eq_zero.mp (by rw [← T₀.smul_sub_apply_resolvent hz f_z]; abel)
  have hT₀_max : T₀ r_dom = slMaxOp h ⟨r_dom.1, slOneLCExt_domain_le h v₁ v₂ 0 r_dom.2⟩ :=
    slOneLCExt_apply_eq h v₁ v₂ 0 r_dom
  have hψ : slOneLCWeylSol h v₁ v₂ z =
      v₁ + ⟨r_dom.1, slOneLCExt_domain_le h v₁ v₂ 0 r_dom.2⟩ := by
    simp only [slOneLCWeylSol, hz, ↓reduceDIte, r_dom, f_z, T₀]
  rw [hψ, LinearPMap.map_add, ← hT₀_max, hr_eq]
  change slMaxOp h v₁ + (z • (r_dom : SLHilbert a b r) - f_z) =
    z • ((v₁ : SLHilbert a b r) + (r_dom : SLHilbert a b r))
  dsimp only [f_z]
  rw [smul_add]
  abel

/-- For `z ∈ ρ(T_0)`, `ψ(z)` satisfies the normalized Dirichlet boundary value `ψ̃(z, a) = 1`. -/
theorem bcVal1Left_slOneLCWeylSol {h : Hypothesis2_1 a b p q r} {v₁ v₂ : (slMaxOp h).domain}
    (hv : IsRealSLLeftBoundaryFrame h v₁ v₂) {z : ℂ}
    (hz : z ∈ (slOneLCExt h v₁ v₂ 0).resolventSet) :
    bcVal1Left h v₂ (slOneLCWeylSol h v₁ v₂ z) = 1 := by
  classical
  let T₀ := slOneLCExt h v₁ v₂ 0
  let f_z : SLHilbert a b r := slMaxOp h v₁ - z • (v₁ : SLHilbert a b r)
  have hr_mem : T₀.resolvent z f_z ∈ T₀.domain := T₀.resolvent_mem_domain hz f_z
  let r_max : (slMaxOp h).domain := ⟨T₀.resolvent z f_z, slOneLCExt_domain_le h v₁ v₂ 0 hr_mem⟩
  have hr_bc : bcVal1Left h v₂ r_max = 0 :=
    (mem_slOneLCExt_zero_domain_of_mem h v₁ v₂ r_max).mp hr_mem
  have hψ : slOneLCWeylSol h v₁ v₂ z = v₁ + r_max := by
    simp only [slOneLCWeylSol, hz, ↓reduceDIte, r_max, f_z, T₀]
  rw [hψ, bcVal1Left_add, (realLeftFrame_bcVal hv).1, hr_bc, add_zero]

/-- Uniqueness in `Hypothesis 4.1` (`\lb{h3.1}`): for `z ∈ ρ(T_0)`, `slOneLCWeylSol h v₁ v₂ z` is
the unique `u ∈ dom(T_max)` solving `T_max u = z • u` with `ũ(a) = 1`. -/
theorem eq_slOneLCWeylSol_of_slMaxOp_eq {h : Hypothesis2_1 a b p q r} {v₁ v₂ : (slMaxOp h).domain}
    (hv : IsRealSLLeftBoundaryFrame h v₁ v₂) {z : ℂ}
    (hz : z ∈ (slOneLCExt h v₁ v₂ 0).resolventSet) {u : (slMaxOp h).domain}
    (hu_op : slMaxOp h u = z • (u : SLHilbert a b r)) (hu_bc : bcVal1Left h v₂ u = 1) :
    u = slOneLCWeylSol h v₁ v₂ z := by
  let T₀ := slOneLCExt h v₁ v₂ 0
  let d : (slMaxOp h).domain := u - slOneLCWeylSol h v₁ v₂ z
  have hd_mem : (d : SLHilbert a b r) ∈ T₀.domain :=
    (mem_slOneLCExt_zero_domain_of_mem h v₁ v₂ d).mpr <| by
      rw [bcVal1Left_sub, hu_bc, bcVal1Left_slOneLCWeylSol hv hz, sub_self]
  have hd_op : T₀ ⟨d.1, hd_mem⟩ = z • (d : SLHilbert a b r) := by
    rw [slOneLCExt_apply_eq h v₁ v₂ 0 ⟨d.1, hd_mem⟩]
    change slMaxOp h (u - slOneLCWeylSol h v₁ v₂ z) =
      z • ((u : SLHilbert a b r) - (slOneLCWeylSol h v₁ v₂ z : SLHilbert a b r))
    rw [LinearPMap.map_sub, hu_op, slMaxOp_slOneLCWeylSol h v₁ v₂ hz, smul_sub]
  have hd0 : (d : SLHilbert a b r) = 0 :=
    congrArg Subtype.val (T₀.eq_zero_of_apply_eq_smul hz ⟨d.1, hd_mem⟩ hd_op)
  exact sub_eq_zero.mp (Subtype.ext hd0)

/-- Existence and uniqueness statement directly mirroring Hypothesis 4.1 (`\lb{h3.1}`). -/
theorem existsUnique_slOneLCWeylSol {h : Hypothesis2_1 a b p q r} {v₁ v₂ : (slMaxOp h).domain}
    (hv : IsRealSLLeftBoundaryFrame h v₁ v₂) {z : ℂ}
    (hz : z ∈ (slOneLCExt h v₁ v₂ 0).resolventSet) :
    ∃! u : (slMaxOp h).domain,
      slMaxOp h u = z • (u : SLHilbert a b r) ∧ bcVal1Left h v₂ u = 1 :=
  ⟨slOneLCWeylSol h v₁ v₂ z,
    ⟨slMaxOp_slOneLCWeylSol h v₁ v₂ hz, bcVal1Left_slOneLCWeylSol hv hz⟩,
    fun _ ⟨hu_op, hu_bc⟩ ↦ eq_slOneLCWeylSol_of_slMaxOp_eq hv hz hu_op hu_bc⟩

/-- **Conjugation symmetry (`(985)`)**: for `z ∈ ρ(T_0)`, `conj (ψ(z, ·)) = ψ(conj z, ·)`. -/
theorem slMaxConj_slOneLCWeylSol {h : Hypothesis2_1 a b p q r}
    (hLP : IsLimitPointAtRight a b p q r) {v₁ v₂ : (slMaxOp h).domain}
    (hv : IsRealSLLeftBoundaryFrame h v₁ v₂) {z : ℂ}
    (hz : z ∈ (slOneLCExt h v₁ v₂ 0).resolventSet) :
    slMaxConj h (slOneLCWeylSol h v₁ v₂ z) = slOneLCWeylSol h v₁ v₂ (conj z) := by
  have hcz : conj z ∈ (slOneLCExt h v₁ v₂ 0).resolventSet :=
    conj_mem_resolventSet_of_isSelfAdjoint (isSelfAdjoint_slOneLCExt hLP hv.1 0) hz
  refine eq_slOneLCWeylSol_of_slMaxOp_eq hv hcz ?_ ?_
  · rw [(slMaxRep_conj h _).2.2, slMaxOp_slOneLCWeylSol h v₁ v₂ hz, conjLp_smul_eq,
      coe_slMaxConj_eq]
  · rw [bcVal1Left_slMaxConj hv.2.2, bcVal1Left_slOneLCWeylSol hv hz, map_one]

/-- Schwarz reflection symmetry `m_0(conj z) = conj (m_0(z))` for `z ∈ ρ(T_0)`. -/
theorem slOneLCWeylM_conj {h : Hypothesis2_1 a b p q r}
    (hLP : IsLimitPointAtRight a b p q r) {v₁ v₂ : (slMaxOp h).domain}
    (hv : IsRealSLLeftBoundaryFrame h v₁ v₂) {z : ℂ}
    (hz : z ∈ (slOneLCExt h v₁ v₂ 0).resolventSet) :
    slOneLCWeylM h v₁ v₂ (conj z) = conj (slOneLCWeylM h v₁ v₂ z) := by
  rw [slOneLCWeylM_def, ← slMaxConj_slOneLCWeylSol hLP hv hz, bcVal2Left_slMaxConj hv.2.1,
    slOneLCWeylM_def]

/-- Green's identity for two Weyl solutions: for `ζ, z ∈ ρ(T_0)`,
`(z - conj ζ) * ⟪ψ(ζ), ψ(z)⟫_{L²} = m_0(z) - m_0(conj ζ)`. -/
theorem mul_inner_slOneLCWeylSol_eq_sub {h : Hypothesis2_1 a b p q r}
    (hLP : IsLimitPointAtRight a b p q r) {v₁ v₂ : (slMaxOp h).domain}
    (hv : IsRealSLLeftBoundaryFrame h v₁ v₂) {ζ z : ℂ}
    (hζ : ζ ∈ (slOneLCExt h v₁ v₂ 0).resolventSet)
    (hz : z ∈ (slOneLCExt h v₁ v₂ 0).resolventSet) :
    (z - conj ζ) *
        ⟪(slOneLCWeylSol h v₁ v₂ ζ : SLHilbert a b r),
          (slOneLCWeylSol h v₁ v₂ z : SLHilbert a b r)⟫_ℂ =
      slOneLCWeylM h v₁ v₂ z - slOneLCWeylM h v₁ v₂ (conj ζ) := by
  have hgr := slMaxOp_green_formula h (slOneLCWeylSol h v₁ v₂ ζ) (slOneLCWeylSol h v₁ v₂ z)
  rw [slMaxOp_slOneLCWeylSol h v₁ v₂ hζ, slMaxOp_slOneLCWeylSol h v₁ v₂ hz,
    inner_smul_left, inner_smul_right,
    wronskianConjRight_eq_zero_of_isLimitPointAtRight h hLP, zero_sub,
    wronskianConjLeft_eq_bcVal_of_leftFrame hv.1,
    bcVal1Left_slOneLCWeylSol hv hζ, bcVal1Left_slOneLCWeylSol hv hz,
    map_one, one_mul, mul_one, ← slOneLCWeylM_def, ← slOneLCWeylM_def,
    ← slOneLCWeylM_conj hLP hv hζ] at hgr
  linear_combination -hgr

/-- `L²`-norm squared of `ψ(i, ·)` equals `Im(m_0(i))`, and `Im(m_0(i)) > 0`. -/
theorem norm_sq_slOneLCWeylSol_I_and_im_pos {h : Hypothesis2_1 a b p q r}
    (hLP : IsLimitPointAtRight a b p q r) {v₁ v₂ : (slMaxOp h).domain}
    (hv : IsRealSLLeftBoundaryFrame h v₁ v₂) :
    ‖(slOneLCWeylSol h v₁ v₂ I : SLHilbert a b r)‖ ^ 2 = (slOneLCWeylM h v₁ v₂ I).im ∧
      0 < (slOneLCWeylM h v₁ v₂ I).im := by
  have hI : I ∈ (slOneLCExt h v₁ v₂ 0).resolventSet :=
    (isSelfAdjoint_slOneLCExt hLP hv.1 0).mem_resolventSet_of_im_ne_zero (by simp)
  have hid := mul_inner_slOneLCWeylSol_eq_sub hLP hv hI hI
  rw [slOneLCWeylM_conj hLP hv hI, Complex.conj_I, sub_neg_eq_add,
    inner_self_eq_norm_sq_to_K] at hid
  set m := slOneLCWeylM h v₁ v₂ I
  have hsub : m - conj m = (2 * I) * (m.im : ℂ) := by
    apply Complex.ext <;> simp; ring
  have htwoI : (I + I : ℂ) = 2 * I := by ring
  rw [htwoI, hsub] at hid
  have h2I_ne : (2 * I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  have heq_c : ((‖(slOneLCWeylSol h v₁ v₂ I : SLHilbert a b r)‖ ^ 2 : ℝ) : ℂ) = (m.im : ℂ) := by
    apply mul_left_cancel₀ h2I_ne
    rw [Complex.ofReal_pow]
    linear_combination hid
  have hnorm_eq : ‖(slOneLCWeylSol h v₁ v₂ I : SLHilbert a b r)‖ ^ 2 = m.im :=
    Complex.ofReal_injective heq_c
  have hne : (slOneLCWeylSol h v₁ v₂ I : SLHilbert a b r) ≠ 0 := by
    intro h0
    have h0' : slOneLCWeylSol h v₁ v₂ I = 0 := Subtype.ext h0
    have hbc := bcVal1Left_slOneLCWeylSol hv hI
    rw [h0', bcVal1Left_zero] at hbc
    exact zero_ne_one hbc
  exact ⟨hnorm_eq, hnorm_eq ▸ sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hne)⟩

/-- Membership `(ψ(z) : L²) ∈ (slMinOp h).deficiencySubspace z` for `z ∈ ρ(T_0)`. -/
theorem slOneLCWeylSol_mem_deficiencySubspace (h : Hypothesis2_1 a b p q r)
    (v₁ v₂ : (slMaxOp h).domain) {z : ℂ} (hz : z ∈ (slOneLCExt h v₁ v₂ 0).resolventSet) :
    (slOneLCWeylSol h v₁ v₂ z : SLHilbert a b r) ∈ (slMinOp h).deficiencySubspace z := by
  let ψ := slOneLCWeylSol h v₁ v₂ z
  rw [LinearPMap.mem_deficiencySubspace_iff]
  have hadj : (ψ : SLHilbert a b r) ∈ (slMinOp h)†.domain := (adjoint_slMinOp h).symm ▸ ψ.2
  refine ⟨hadj, ?_⟩
  have heq := (LinearPMap.ext_iff.mp (adjoint_slMinOp h)).2
    (x := (ψ : SLHilbert a b r)) (hf := hadj) (hg := ψ.2)
  exact heq.trans (slMaxOp_slOneLCWeylSol h v₁ v₂ hz)

/-- The canonical vector `ψ(i, ·)` viewed as an element of `𝒩_i = (slMinOp h).deficiencyPlus`. -/
def slOneLCDeficiencyGen {h : Hypothesis2_1 a b p q r}
    (hLP : IsLimitPointAtRight a b p q r) {v₁ v₂ : (slMaxOp h).domain}
    (hv : IsRealSLLeftBoundaryFrame h v₁ v₂) : (slMinOp h).deficiencyPlus :=
  ⟨(slOneLCWeylSol h v₁ v₂ I : SLHilbert a b r),
    slOneLCWeylSol_mem_deficiencySubspace h v₁ v₂
      ((isSelfAdjoint_slOneLCExt hLP hv.1 0).mem_resolventSet_of_im_ne_zero (by simp))⟩

/-- Ambient coercion of `slOneLCDeficiencyGen`. -/
@[simp]
theorem coe_slOneLCDeficiencyGen {h : Hypothesis2_1 a b p q r}
    (hLP : IsLimitPointAtRight a b p q r) {v₁ v₂ : (slMaxOp h).domain}
    (hv : IsRealSLLeftBoundaryFrame h v₁ v₂) :
    (slOneLCDeficiencyGen hLP hv : SLHilbert a b r) =
      (slOneLCWeylSol h v₁ v₂ I : SLHilbert a b r) := rfl

/-- Every vector in `(slMinOp h).deficiencySubspace z` (`z ∈ ρ(T_0)`) is a scalar multiple of
`ψ(z, ·)`, with coefficient `ũ(a)`. -/
theorem eq_smul_slOneLCWeylSol_of_mem_deficiencySubspace {h : Hypothesis2_1 a b p q r}
    {v₁ v₂ : (slMaxOp h).domain} (hv : IsRealSLLeftBoundaryFrame h v₁ v₂) {z : ℂ}
    (hz : z ∈ (slOneLCExt h v₁ v₂ 0).resolventSet) {u : SLHilbert a b r}
    (hu : u ∈ (slMinOp h).deficiencySubspace z) :
    ∃ c : ℂ, u = c • (slOneLCWeylSol h v₁ v₂ z : SLHilbert a b r) := by
  obtain ⟨hu_adj, hTu⟩ := (LinearPMap.mem_deficiencySubspace_iff _ z u).mp hu
  have hu_max : u ∈ (slMaxOp h).domain := adjoint_slMinOp h ▸ hu_adj
  let u_m : (slMaxOp h).domain := ⟨u, hu_max⟩
  have hu_op : slMaxOp h u_m = z • u :=
    ((LinearPMap.ext_iff.mp (adjoint_slMinOp h)).2
      (x := u) (hf := hu_adj) (hg := hu_max)).symm.trans hTu
  let c := bcVal1Left h v₂ u_m
  let T₀ := slOneLCExt h v₁ v₂ 0
  let d : (slMaxOp h).domain := u_m - c • slOneLCWeylSol h v₁ v₂ z
  have hd_mem : (d : SLHilbert a b r) ∈ T₀.domain :=
    (mem_slOneLCExt_zero_domain_of_mem h v₁ v₂ d).mpr <| by
      rw [bcVal1Left_sub, bcVal1Left_smul, bcVal1Left_slOneLCWeylSol hv hz, mul_one, sub_self]
  have hd_op : T₀ ⟨d.1, hd_mem⟩ = z • (d : SLHilbert a b r) := by
    rw [slOneLCExt_apply_eq h v₁ v₂ 0 ⟨d.1, hd_mem⟩]
    change slMaxOp h (u_m - c • slOneLCWeylSol h v₁ v₂ z) =
      z • (u - c • (slOneLCWeylSol h v₁ v₂ z : SLHilbert a b r))
    rw [LinearPMap.map_sub, LinearPMap.map_smul, hu_op, slMaxOp_slOneLCWeylSol h v₁ v₂ hz,
      smul_sub, smul_comm]
  have hd_zero := T₀.eq_zero_of_apply_eq_smul hz ⟨d.1, hd_mem⟩ hd_op
  exact ⟨c, sub_eq_zero.mp (congrArg Subtype.val hd_zero)⟩

/-- `𝒩_i = (slMinOp h).deficiencyPlus` is spanned over `ℂ` by `ψ(i, ·)`. -/
theorem deficiencyPlus_slMinOp_eq_span_slOneLCWeylSol {h : Hypothesis2_1 a b p q r}
    (hLP : IsLimitPointAtRight a b p q r) {v₁ v₂ : (slMaxOp h).domain}
    (hv : IsRealSLLeftBoundaryFrame h v₁ v₂) :
    (slMinOp h).deficiencyPlus =
      Submodule.span ℂ {(slOneLCWeylSol h v₁ v₂ I : SLHilbert a b r)} := by
  have hI : I ∈ (slOneLCExt h v₁ v₂ 0).resolventSet :=
    (isSelfAdjoint_slOneLCExt hLP hv.1 0).mem_resolventSet_of_im_ne_zero (by simp)
  refine le_antisymm (fun u hu ↦ ?_) ?_
  · obtain ⟨c, rfl⟩ := eq_smul_slOneLCWeylSol_of_mem_deficiencySubspace hv hI hu
    exact Submodule.mem_span_singleton.mpr ⟨c, rfl⟩
  · rw [Submodule.span_singleton_le_iff_mem]
    exact slOneLCWeylSol_mem_deficiencySubspace h v₁ v₂ hI

/-- Continuous rank-one operator `(u, ·)_{L²} w|_{𝒩_i} ∈ ℬ(𝒩_i)` on `(slMinOp h).deficiencyPlus`. -/
def slDeficiencyRankOne (h : Hypothesis2_1 a b p q r) (u : SLHilbert a b r)
    (w : (slMinOp h).deficiencyPlus) :
    (slMinOp h).deficiencyPlus →L[ℂ] (slMinOp h).deficiencyPlus :=
  let _ : CompleteSpace (slMinOp h).deficiencyPlus :=
    completeSpace_deficiencyPlus (dense_slMinOp_domain h)
  ((innerSL ℂ u).comp (slMinOp h).deficiencyPlus.subtypeL).smulRight w

/-- Definitional unfolding of `slDeficiencyRankOne`. -/
theorem slDeficiencyRankOne_def (h : Hypothesis2_1 a b p q r) (u : SLHilbert a b r)
    (w : (slMinOp h).deficiencyPlus) :
    slDeficiencyRankOne h u w =
      (let _ : CompleteSpace (slMinOp h).deficiencyPlus :=
         completeSpace_deficiencyPlus (dense_slMinOp_domain h)
       ((innerSL ℂ u).comp (slMinOp h).deficiencyPlus.subtypeL).smulRight w) := by rfl

/-- Pointwise evaluation of `slDeficiencyRankOne`: `(u, ξ)_{L²} • w`. -/
@[simp, grind =]
theorem slDeficiencyRankOne_apply (h : Hypothesis2_1 a b p q r) (u : SLHilbert a b r)
    (w ξ : (slMinOp h).deficiencyPlus) :
    slDeficiencyRankOne h u w ξ = ⟪u, (ξ : SLHilbert a b r)⟫_ℂ • w := by rfl

private lemma resolvent_slOneLCExt_zero_apply_weylSol_I {h : Hypothesis2_1 a b p q r}
    (hLP : IsLimitPointAtRight a b p q r) {v₁ v₂ : (slMaxOp h).domain}
    (hv : IsRealSLLeftBoundaryFrame h v₁ v₂) {z : ℂ} (hz : z.im ≠ 0) (hzI : z ≠ I) :
    (slOneLCExt h v₁ v₂ 0).resolvent z (slOneLCWeylSol h v₁ v₂ I : SLHilbert a b r) =
      (z - I)⁻¹ • ((slOneLCWeylSol h v₁ v₂ I : SLHilbert a b r) -
        (slOneLCWeylSol h v₁ v₂ z : SLHilbert a b r)) := by
  let T₀ := slOneLCExt h v₁ v₂ 0
  have hT₀_sa := isSelfAdjoint_slOneLCExt hLP hv.1 0
  have hz_res : z ∈ T₀.resolventSet := hT₀_sa.mem_resolventSet_of_im_ne_zero hz
  have hI_res : I ∈ T₀.resolventSet := hT₀_sa.mem_resolventSet_of_im_ne_zero (by simp)
  let ψI := slOneLCWeylSol h v₁ v₂ I
  let ψz := slOneLCWeylSol h v₁ v₂ z
  let w_max : (slMaxOp h).domain := (z - I)⁻¹ • (ψI - ψz)
  have hw_dom : (w_max : SLHilbert a b r) ∈ T₀.domain :=
    (mem_slOneLCExt_zero_domain_of_mem h v₁ v₂ w_max).mpr <| by
      rw [bcVal1Left_smul, bcVal1Left_sub, bcVal1Left_slOneLCWeylSol hv hI_res,
        bcVal1Left_slOneLCWeylSol hv hz_res, sub_self, mul_zero]
  refine resolvent_eq_of_smul_sub_eq hz_res ⟨w_max.1, hw_dom⟩ ?_
  rw [slOneLCExt_apply_eq h v₁ v₂ 0 ⟨w_max.1, hw_dom⟩]
  change z • ((z - I)⁻¹ • ((ψI : SLHilbert a b r) - (ψz : SLHilbert a b r))) -
    slMaxOp h ((z - I)⁻¹ • (ψI - ψz)) = (ψI : SLHilbert a b r)
  rw [LinearPMap.map_smul, LinearPMap.map_sub, slMaxOp_slOneLCWeylSol h v₁ v₂ hI_res,
    slMaxOp_slOneLCWeylSol h v₁ v₂ hz_res]
  have hsub_ne : z - I ≠ 0 := sub_ne_zero.mpr hzI
  have hcomb : z • ((z - I)⁻¹ • ((ψI : SLHilbert a b r) - (ψz : SLHilbert a b r))) -
      (z - I)⁻¹ • (I • (ψI : SLHilbert a b r) - z • (ψz : SLHilbert a b r)) =
      ((z - I) * (z - I)⁻¹) • (ψI : SLHilbert a b r) := by module
  rw [hcomb, mul_inv_cancel₀ hsub_ne, one_smul]

/-- **Theorem 4.2 (`\lb{t3.2}`, evaluations at `±i`)**: for every `γ : ℝ`,
`M_{T_γ, 𝒩_i}^{Do}(i) = i I_{𝒩_i}` and `M_{T_γ, 𝒩_i}^{Do}(-i) = -i I_{𝒩_i}`. -/
theorem donoghueMDeficiency_slOneLCExt_I_and_neg_I (h : Hypothesis2_1 a b p q r)
    (v₁ v₂ : (slMaxOp h).domain) (γ : ℝ) :
    donoghueMDeficiency (slOneLCExt h v₁ v₂ γ) (slMinOp h) (dense_slMinOp_domain h) I =
      I • ContinuousLinearMap.id ℂ (slMinOp h).deficiencyPlus ∧
    donoghueMDeficiency (slOneLCExt h v₁ v₂ γ) (slMinOp h) (dense_slMinOp_domain h) (-I) =
      (-I) • ContinuousLinearMap.id ℂ (slMinOp h).deficiencyPlus := by
  let _ : CompleteSpace (slMinOp h).deficiencyPlus :=
    completeSpace_deficiencyPlus (dense_slMinOp_domain h)
  exact ⟨donoghueM_I _ _, donoghueM_neg_I _ _⟩

private lemma slOneLC_resolvent_and_im_ne_zero {h : Hypothesis2_1 a b p q r}
    (hLP : IsLimitPointAtRight a b p q r) {v₁ v₂ : (slMaxOp h).domain}
    (hv : IsRealSLLeftBoundaryFrame h v₁ v₂) {z : ℂ} (hz : z.im ≠ 0) :
    IsSelfAdjoint (slOneLCExt h v₁ v₂ 0) ∧
    I ∈ (slOneLCExt h v₁ v₂ 0).resolventSet ∧
    z ∈ (slOneLCExt h v₁ v₂ 0).resolventSet ∧
    ‖(slOneLCWeylSol h v₁ v₂ I : SLHilbert a b r)‖ ^ 2 = (slOneLCWeylM h v₁ v₂ I).im ∧
    ((slOneLCWeylM h v₁ v₂ I).im : ℂ) ≠ 0 := by
  have hT₀_sa := isSelfAdjoint_slOneLCExt hLP hv.1 0
  obtain ⟨hnorm_sq, him_pos⟩ := norm_sq_slOneLCWeylSol_I_and_im_pos hLP hv
  exact ⟨hT₀_sa, hT₀_sa.mem_resolventSet_of_im_ne_zero (by simp),
    hT₀_sa.mem_resolventSet_of_im_ne_zero hz, hnorm_sq,
    Complex.ofReal_ne_zero.mpr him_pos.ne'⟩

/-- **Theorem 4.2 (`\lb{t3.2}`, Dirichlet extension `T_0`)**: for every `z ∈ ℂ \ ℝ`,
`M_{T_0, 𝒩_i}^{Do}(z) = (-i + (m_0(z) - m_0(-i)) / Im(m_0(i))) • I_{𝒩_i}`. -/
theorem donoghueMDeficiency_slOneLCExt_zero {h : Hypothesis2_1 a b p q r}
    (hLP : IsLimitPointAtRight a b p q r) {v₁ v₂ : (slMaxOp h).domain}
    (hv : IsRealSLLeftBoundaryFrame h v₁ v₂) {z : ℂ} (hz : z.im ≠ 0) :
    donoghueMDeficiency (slOneLCExt h v₁ v₂ 0) (slMinOp h) (dense_slMinOp_domain h) z =
      (-I + (slOneLCWeylM h v₁ v₂ z - slOneLCWeylM h v₁ v₂ (-I)) /
        ((slOneLCWeylM h v₁ v₂ I).im : ℂ)) •
        ContinuousLinearMap.id ℂ (slMinOp h).deficiencyPlus := by
  let _ : CompleteSpace (slMinOp h).deficiencyPlus :=
    completeSpace_deficiencyPlus (dense_slMinOp_domain h)
  obtain ⟨_, hI_res, hz_res, hnorm_sq, him_ne⟩ := slOneLC_resolvent_and_im_ne_zero hLP hv hz
  by_cases hzI : z = I
  · subst hzI
    rw [(donoghueMDeficiency_slOneLCExt_I_and_neg_I h v₁ v₂ 0).1]
    congr 1
    have hm_neg : slOneLCWeylM h v₁ v₂ (-I) = conj (slOneLCWeylM h v₁ v₂ I) := by
      simpa using slOneLCWeylM_conj hLP hv hI_res
    rw [hm_neg]
    set m := slOneLCWeylM h v₁ v₂ I
    have hsub : m - conj m = 2 * I * (m.im : ℂ) := by apply Complex.ext <;> simp; ring
    rw [hsub]
    field_simp [him_ne]
    ring
  · refine ContinuousLinearMap.ext fun η ↦ ext_inner_left ℂ fun ξ ↦ ?_
    obtain ⟨cξ, hcξ⟩ := eq_smul_slOneLCWeylSol_of_mem_deficiencySubspace hv hI_res ξ.2
    obtain ⟨cη, hcη⟩ := eq_smul_slOneLCWeylSol_of_mem_deficiencySubspace hv hI_res η.2
    rw [donoghueMDeficiency_def, inner_donoghueM_apply, _root_.smul_apply,
      ContinuousLinearMap.id_apply, inner_smul_right]
    change z * ⟪(ξ : SLHilbert a b r), (η : SLHilbert a b r)⟫_ℂ -
        (z ^ 2 + 1) * ⟪(ξ : SLHilbert a b r),
          (slOneLCExt h v₁ v₂ 0).resolvent z (η : SLHilbert a b r)⟫_ℂ =
      (-I + (slOneLCWeylM h v₁ v₂ z - slOneLCWeylM h v₁ v₂ (-I)) /
        ((slOneLCWeylM h v₁ v₂ I).im : ℂ)) * ⟪(ξ : SLHilbert a b r), (η : SLHilbert a b r)⟫_ℂ
    rw [hcξ, hcη, map_smul,
      resolvent_slOneLCExt_zero_apply_weylSol_I hLP hv hz hzI]
    simp only [inner_smul_left, inner_smul_right, inner_sub_right,
      inner_self_eq_ofReal_norm_sq, hnorm_sq]
    have hgreen : (z + I) *
        ⟪(slOneLCWeylSol h v₁ v₂ I : SLHilbert a b r),
          (slOneLCWeylSol h v₁ v₂ z : SLHilbert a b r)⟫_ℂ =
        slOneLCWeylM h v₁ v₂ z - slOneLCWeylM h v₁ v₂ (-I) := by
      simpa [Complex.conj_I, sub_neg_eq_add] using
        mul_inner_slOneLCWeylSol_eq_sub hLP hv hI_res hz_res
    have hzI_ne : z - I ≠ 0 := sub_ne_zero.mpr hzI
    have hz_fac : (z ^ 2 + 1) * (z - I)⁻¹ = z + I := by
      have h1 : z ^ 2 + 1 = (z + I) * (z - I) := by linear_combination Complex.I_sq
      rw [h1, mul_inv_cancel_right₀ hzI_ne]
    have hterm : (z ^ 2 + 1) * (cη * ((z - I)⁻¹ *
          (conj cξ * ((slOneLCWeylM h v₁ v₂ I).im : ℂ) -
            conj cξ * ⟪(slOneLCWeylSol h v₁ v₂ I : SLHilbert a b r),
              (slOneLCWeylSol h v₁ v₂ z : SLHilbert a b r)⟫_ℂ))) =
        cη * conj cξ * (((z + I) * ((slOneLCWeylM h v₁ v₂ I).im : ℂ)) -
          (slOneLCWeylM h v₁ v₂ z - slOneLCWeylM h v₁ v₂ (-I))) := by
      linear_combination
        cη * conj cξ * (((slOneLCWeylM h v₁ v₂ I).im : ℂ) -
          ⟪(slOneLCWeylSol h v₁ v₂ I : SLHilbert a b r),
            (slOneLCWeylSol h v₁ v₂ z : SLHilbert a b r)⟫_ℂ) * hz_fac -
          cη * conj cξ * hgreen
    rw [hterm]
    field_simp [him_ne]
    ring

/-- Nonvanishing of `cot(γ) + m_0(z)` for `γ ∈ (0, π)` and `z ∈ ℂ \ ℝ`. -/
theorem cot_add_slOneLCWeylM_ne_zero {h : Hypothesis2_1 a b p q r}
    (hLP : IsLimitPointAtRight a b p q r) {v₁ v₂ : (slMaxOp h).domain}
    (hv : IsRealSLLeftBoundaryFrame h v₁ v₂) {γ : ℝ} (hγ : γ ∈ Set.Ioo 0 Real.pi)
    {z : ℂ} (hz : z.im ≠ 0) :
    (Real.cot γ : ℂ) + slOneLCWeylM h v₁ v₂ z ≠ 0 := by
  intro hvan
  have hsin_pos : 0 < Real.sin γ := Real.sin_pos_of_pos_of_lt_pi hγ.1 hγ.2
  have hsin_ne : (Real.sin γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin_pos.ne'
  have hz_res₀ : z ∈ (slOneLCExt h v₁ v₂ 0).resolventSet :=
    (isSelfAdjoint_slOneLCExt hLP hv.1 0).mem_resolventSet_of_im_ne_zero hz
  have hz_resγ : z ∈ (slOneLCExt h v₁ v₂ γ).resolventSet :=
    (isSelfAdjoint_slOneLCExt hLP hv.1 γ).mem_resolventSet_of_im_ne_zero hz
  let ψz := slOneLCWeylSol h v₁ v₂ z
  have hbc_γ : (ψz : SLHilbert a b r) ∈ (slOneLCExt h v₁ v₂ γ).domain := by
    rw [mem_slOneLCExt_domain_of_mem, bcVal1Left_slOneLCWeylSol hv hz_res₀, mul_one,
      ← slOneLCWeylM_def]
    rw [Real.cot_eq_cos_div_sin, Complex.ofReal_div] at hvan
    have hm := congrArg ((Real.sin γ : ℂ) * ·) hvan
    rw [mul_add, mul_div_cancel₀ _ hsin_ne, mul_zero] at hm
    exact hm
  have hTγ_eq : slOneLCExt h v₁ v₂ γ ⟨ψz.1, hbc_γ⟩ = z • (ψz : SLHilbert a b r) :=
    (slOneLCExt_apply_eq h v₁ v₂ γ ⟨ψz.1, hbc_γ⟩).trans (slMaxOp_slOneLCWeylSol h v₁ v₂ hz_res₀)
  have hzero := (slOneLCExt h v₁ v₂ γ).eq_zero_of_apply_eq_smul hz_resγ ⟨ψz.1, hbc_γ⟩ hTγ_eq
  have hψz_val : (ψz : SLHilbert a b r) = 0 := congrArg Subtype.val hzero
  have hψz0 : slOneLCWeylSol h v₁ v₂ z = 0 := Subtype.ext hψz_val
  have hbc1 := bcVal1Left_slOneLCWeylSol hv hz_res₀
  rw [hψz0, bcVal1Left_zero] at hbc1
  exact zero_ne_one hbc1

/-- Kreĭn resolvent formula relating `(z I - T_γ)⁻¹` and `(z I - T_0)⁻¹` for `γ ∈ (0, π)` and
`z ∈ ℂ \ ℝ`. -/
theorem resolvent_slOneLCExt_eq_add_rankOne {h : Hypothesis2_1 a b p q r}
    (hLP : IsLimitPointAtRight a b p q r) {v₁ v₂ : (slMaxOp h).domain}
    (hv : IsRealSLLeftBoundaryFrame h v₁ v₂) {γ : ℝ} (hγ : γ ∈ Set.Ioo 0 Real.pi)
    {z : ℂ} (hz : z.im ≠ 0) (y : SLHilbert a b r) :
    (slOneLCExt h v₁ v₂ γ).resolvent z y =
      (slOneLCExt h v₁ v₂ 0).resolvent z y +
        (⟪(slOneLCWeylSol h v₁ v₂ (conj z) : SLHilbert a b r), y⟫_ℂ /
          ((Real.cot γ : ℂ) + slOneLCWeylM h v₁ v₂ z)) •
          (slOneLCWeylSol h v₁ v₂ z : SLHilbert a b r) := by
  let T₀ := slOneLCExt h v₁ v₂ 0
  let Tγ := slOneLCExt h v₁ v₂ γ
  have hz₀ : z ∈ T₀.resolventSet :=
    (isSelfAdjoint_slOneLCExt hLP hv.1 0).mem_resolventSet_of_im_ne_zero hz
  have hcz₀ : conj z ∈ T₀.resolventSet :=
    conj_mem_resolventSet_of_isSelfAdjoint (isSelfAdjoint_slOneLCExt hLP hv.1 0) hz₀
  have hzγ : z ∈ Tγ.resolventSet :=
    (isSelfAdjoint_slOneLCExt hLP hv.1 γ).mem_resolventSet_of_im_ne_zero hz
  let r₀_dom : T₀.domain := ⟨T₀.resolvent z y, T₀.resolvent_mem_domain hz₀ y⟩
  let r₀ : (slMaxOp h).domain := ⟨r₀_dom.1, slOneLCExt_domain_le h v₁ v₂ 0 r₀_dom.2⟩
  have hr₀_bc1 : bcVal1Left h v₂ r₀ = 0 :=
    (mem_slOneLCExt_zero_domain_of_mem h v₁ v₂ r₀).mp r₀_dom.2
  have hr₀_op : slMaxOp h r₀ = z • (r₀ : SLHilbert a b r) - y := by
    have h1 := T₀.smul_sub_apply_resolvent hz₀ y
    rw [slOneLCExt_apply_eq h v₁ v₂ 0 r₀_dom] at h1
    exact sub_eq_zero.mp (by rw [← h1]; abel)
  have hr₀_bc2 : bcVal2Left h v₁ r₀ =
      -⟪(slOneLCWeylSol h v₁ v₂ (conj z) : SLHilbert a b r), y⟫_ℂ := by
    have hgr := slMaxOp_green_formula h (slOneLCWeylSol h v₁ v₂ (conj z)) r₀
    rw [slMaxOp_slOneLCWeylSol h v₁ v₂ hcz₀, hr₀_op, inner_smul_left, Complex.conj_conj,
      inner_sub_right, inner_smul_right,
      wronskianConjRight_eq_zero_of_isLimitPointAtRight h hLP, zero_sub,
      wronskianConjLeft_eq_bcVal_of_leftFrame hv.1,
      bcVal1Left_slOneLCWeylSol hv hcz₀, hr₀_bc1, map_one, one_mul, mul_zero, sub_zero] at hgr
    linear_combination hgr
  let c : ℂ := ⟪(slOneLCWeylSol h v₁ v₂ (conj z) : SLHilbert a b r), y⟫_ℂ /
    ((Real.cot γ : ℂ) + slOneLCWeylM h v₁ v₂ z)
  let w_max : (slMaxOp h).domain := r₀ + c • slOneLCWeylSol h v₁ v₂ z
  have hsin_ne : (Real.sin γ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sin_pos_of_pos_of_lt_pi hγ.1 hγ.2).ne'
  have hden_ne : (Real.cot γ : ℂ) + slOneLCWeylM h v₁ v₂ z ≠ 0 :=
    cot_add_slOneLCWeylM_ne_zero hLP hv hγ hz
  have hw_dom : (w_max : SLHilbert a b r) ∈ Tγ.domain := by
    rw [mem_slOneLCExt_domain_of_mem]
    simp only [w_max, bcVal1Left_add, bcVal1Left_smul, bcVal2Left_add, bcVal2Left_smul,
      hr₀_bc1, hr₀_bc2, bcVal1Left_slOneLCWeylSol hv hz₀, ← slOneLCWeylM_def, zero_add, mul_one]
    have hcot : (Real.cos γ : ℂ) = (Real.sin γ : ℂ) * (Real.cot γ : ℂ) := by
      rw [Real.cot_eq_cos_div_sin, Complex.ofReal_div, mul_div_cancel₀ _ hsin_ne]
    rw [hcot]
    dsimp only [c]
    field_simp [hden_ne]
    ring
  refine resolvent_eq_of_smul_sub_eq hzγ ⟨w_max.1, hw_dom⟩ ?_
  rw [slOneLCExt_apply_eq h v₁ v₂ γ ⟨w_max.1, hw_dom⟩]
  change z • ((r₀ : SLHilbert a b r) + c • (slOneLCWeylSol h v₁ v₂ z : SLHilbert a b r)) -
    slMaxOp h (r₀ + c • slOneLCWeylSol h v₁ v₂ z) = y
  rw [LinearPMap.map_add, LinearPMap.map_smul, hr₀_op, slMaxOp_slOneLCWeylSol h v₁ v₂ hz₀,
    smul_add, smul_comm c z]
  abel

/-- **Theorem 4.2 (`\lb{t3.2}`, repaired general extension formula for `γ ∈ (0, π)`)**: for every
`γ ∈ (0, π)` and `z ∈ ℂ \ ℝ`, `M_{T_γ, 𝒩_i}^{Do}(z)` equals `M_{T_0, 𝒩_i}^{Do}(z)` plus the
normalized rank-one perturbation
`((i - z) * (m_0(z) - m_0(-i)) / (Im(m_0(i)) * (cot γ + m_0(z)))) (ψ(conj z), ·)_{L²} ψ(i)|_{𝒩_i}`.
-/
theorem donoghueMDeficiency_slOneLCExt_repaired {h : Hypothesis2_1 a b p q r}
    (hLP : IsLimitPointAtRight a b p q r) {v₁ v₂ : (slMaxOp h).domain}
    (hv : IsRealSLLeftBoundaryFrame h v₁ v₂) {γ : ℝ} (hγ : γ ∈ Set.Ioo 0 Real.pi)
    {z : ℂ} (hz : z.im ≠ 0) :
    donoghueMDeficiency (slOneLCExt h v₁ v₂ γ) (slMinOp h) (dense_slMinOp_domain h) z =
      donoghueMDeficiency (slOneLCExt h v₁ v₂ 0) (slMinOp h) (dense_slMinOp_domain h) z +
        (((I - z) * (slOneLCWeylM h v₁ v₂ z - slOneLCWeylM h v₁ v₂ (-I))) /
          (((slOneLCWeylM h v₁ v₂ I).im : ℂ) *
            ((Real.cot γ : ℂ) + slOneLCWeylM h v₁ v₂ z))) •
          slDeficiencyRankOne h (slOneLCWeylSol h v₁ v₂ (conj z) : SLHilbert a b r)
            (slOneLCDeficiencyGen hLP hv) := by
  let _ : CompleteSpace (slMinOp h).deficiencyPlus :=
    completeSpace_deficiencyPlus (dense_slMinOp_domain h)
  obtain ⟨_, hI_res, hz_res, hnorm_sq, him_ne⟩ := slOneLC_resolvent_and_im_ne_zero hLP hv hz
  have hden_ne : (Real.cot γ : ℂ) + slOneLCWeylM h v₁ v₂ z ≠ 0 :=
    cot_add_slOneLCWeylM_ne_zero hLP hv hγ hz
  refine ContinuousLinearMap.ext fun η ↦ ext_inner_left ℂ fun ξ ↦ ?_
  obtain ⟨cξ, hcξ⟩ := eq_smul_slOneLCWeylSol_of_mem_deficiencySubspace hv hI_res ξ.2
  rw [_root_.add_apply, _root_.smul_apply,
    inner_add_right, inner_smul_right,
    donoghueMDeficiency_def, donoghueMDeficiency_def,
    inner_donoghueM_apply, inner_donoghueM_apply,
    resolvent_slOneLCExt_eq_add_rankOne hLP hv hγ hz (η : SLHilbert a b r),
    inner_add_right, inner_smul_right, slDeficiencyRankOne_apply]
  change z * ⟪(ξ : SLHilbert a b r), (η : SLHilbert a b r)⟫_ℂ -
      (z ^ 2 + 1) * (⟪(ξ : SLHilbert a b r),
          (slOneLCExt h v₁ v₂ 0).resolvent z (η : SLHilbert a b r)⟫_ℂ +
        (⟪(slOneLCWeylSol h v₁ v₂ (conj z) : SLHilbert a b r), (η : SLHilbert a b r)⟫_ℂ /
          ((Real.cot γ : ℂ) + slOneLCWeylM h v₁ v₂ z)) *
          ⟪(ξ : SLHilbert a b r), (slOneLCWeylSol h v₁ v₂ z : SLHilbert a b r)⟫_ℂ) =
    (z * ⟪(ξ : SLHilbert a b r), (η : SLHilbert a b r)⟫_ℂ -
      (z ^ 2 + 1) * ⟪(ξ : SLHilbert a b r),
        (slOneLCExt h v₁ v₂ 0).resolvent z (η : SLHilbert a b r)⟫_ℂ) +
      (((I - z) * (slOneLCWeylM h v₁ v₂ z - slOneLCWeylM h v₁ v₂ (-I))) /
        (((slOneLCWeylM h v₁ v₂ I).im : ℂ) *
          ((Real.cot γ : ℂ) + slOneLCWeylM h v₁ v₂ z))) *
        ⟪(ξ : SLHilbert a b r),
          ⟪(slOneLCWeylSol h v₁ v₂ (conj z) : SLHilbert a b r), (η : SLHilbert a b r)⟫_ℂ •
            (slOneLCWeylSol h v₁ v₂ I : SLHilbert a b r)⟫_ℂ
  simp only [inner_smul_right, hcξ, inner_smul_left, inner_self_eq_ofReal_norm_sq, hnorm_sq]
  have hgreen : (z + I) *
      ⟪(slOneLCWeylSol h v₁ v₂ I : SLHilbert a b r),
        (slOneLCWeylSol h v₁ v₂ z : SLHilbert a b r)⟫_ℂ =
      slOneLCWeylM h v₁ v₂ z - slOneLCWeylM h v₁ v₂ (-I) := by
    simpa [Complex.conj_I, sub_neg_eq_add] using
      mul_inner_slOneLCWeylSol_eq_sub hLP hv hI_res hz_res
  have hz_fac : -(z ^ 2 + 1) = (I - z) * (z + I) := by
    calc -(z ^ 2 + 1) = I ^ 2 - z ^ 2 := by rw [Complex.I_sq]; ring
      _ = (I - z) * (z + I) := by ring
  rw [mul_add, sub_add_eq_sub_sub, sub_eq_add_neg]
  congr 1
  field_simp [him_ne, hden_ne]
  linear_combination
    conj cξ * ⟪(slOneLCWeylSol h v₁ v₂ (conj z) : SLHilbert a b r), (η : SLHilbert a b r)⟫_ℂ *
      (⟪(slOneLCWeylSol h v₁ v₂ I : SLHilbert a b r),
          (slOneLCWeylSol h v₁ v₂ z : SLHilbert a b r)⟫_ℂ * hz_fac +
        (I - z) * hgreen)

/-- Closed-form scalar representation of `M_{T_γ, 𝒩_i}^{Do}(z)` on the one-dimensional subspace
`𝒩_i` for `γ ∈ (0, π)` and `z ∈ ℂ \ ℝ`:
`(-i + (m_0(z) - m_0(-i)) (cot γ + m_0(i)) / (Im(m_0(i)) (cot γ + m_0(z)))) • I_{𝒩_i}`.
-/
theorem donoghueMDeficiency_slOneLCExt_eq_smul_id {h : Hypothesis2_1 a b p q r}
    (hLP : IsLimitPointAtRight a b p q r) {v₁ v₂ : (slMaxOp h).domain}
    (hv : IsRealSLLeftBoundaryFrame h v₁ v₂) {γ : ℝ} (hγ : γ ∈ Set.Ioo 0 Real.pi)
    {z : ℂ} (hz : z.im ≠ 0) :
    donoghueMDeficiency (slOneLCExt h v₁ v₂ γ) (slMinOp h) (dense_slMinOp_domain h) z =
      (-I + ((slOneLCWeylM h v₁ v₂ z - slOneLCWeylM h v₁ v₂ (-I)) *
          ((Real.cot γ : ℂ) + slOneLCWeylM h v₁ v₂ I)) /
        (((slOneLCWeylM h v₁ v₂ I).im : ℂ) *
          ((Real.cot γ : ℂ) + slOneLCWeylM h v₁ v₂ z))) •
        ContinuousLinearMap.id ℂ (slMinOp h).deficiencyPlus := by
  obtain ⟨hT₀_sa, hI_res, hz_res, _, him_ne⟩ := slOneLC_resolvent_and_im_ne_zero hLP hv hz
  have hcz_res : conj z ∈ (slOneLCExt h v₁ v₂ 0).resolventSet :=
    conj_mem_resolventSet_of_isSelfAdjoint hT₀_sa hz_res
  have hden_ne : (Real.cot γ : ℂ) + slOneLCWeylM h v₁ v₂ z ≠ 0 :=
    cot_add_slOneLCWeylM_ne_zero hLP hv hγ hz
  have hgreen_cz : (I - z) *
      ⟪(slOneLCWeylSol h v₁ v₂ (conj z) : SLHilbert a b r),
        (slOneLCWeylSol h v₁ v₂ I : SLHilbert a b r)⟫_ℂ =
      slOneLCWeylM h v₁ v₂ I - slOneLCWeylM h v₁ v₂ z := by
    simpa [Complex.conj_conj] using mul_inner_slOneLCWeylSol_eq_sub hLP hv hcz_res hI_res
  rw [donoghueMDeficiency_slOneLCExt_repaired hLP hv hγ hz,
    donoghueMDeficiency_slOneLCExt_zero hLP hv hz]
  refine ContinuousLinearMap.ext fun η ↦ ?_
  obtain ⟨cη, hcη⟩ := eq_smul_slOneLCWeylSol_of_mem_deficiencySubspace hv hI_res η.2
  have hη_eq : η = cη • slOneLCDeficiencyGen hLP hv := Subtype.ext hcη
  rw [hη_eq, map_smul, map_smul]
  congr 1
  rw [_root_.add_apply, _root_.smul_apply, _root_.smul_apply, _root_.smul_apply,
    ContinuousLinearMap.id_apply, slDeficiencyRankOne_apply, coe_slOneLCDeficiencyGen,
    smul_smul, ← add_smul]
  congr 1
  field_simp [him_ne, hden_ne]
  linear_combination (slOneLCWeylM h v₁ v₂ z - slOneLCWeylM h v₁ v₂ (-I)) * hgreen_cz

/-! ### Discrepancy Analysis and Disproof of the Unnormalized Formula in Theorem 4.2 -/

/-- The unnormalized operator-valued expression literally printed on the right-hand side of
`main.tex` lines 997–999 (omitting `[Im(m_0(i))]⁻¹ = ‖ψ(i)‖_{L²}⁻²` on the rank-one term). -/
def slOneLCUnnormalizedDonoghueRHS {h : Hypothesis2_1 a b p q r}
    (hLP : IsLimitPointAtRight a b p q r) {v₁ v₂ : (slMaxOp h).domain}
    (hv : IsRealSLLeftBoundaryFrame h v₁ v₂) (γ : ℝ) (z : ℂ) :
    (slMinOp h).deficiencyPlus →L[ℂ] (slMinOp h).deficiencyPlus :=
  donoghueMDeficiency (slOneLCExt h v₁ v₂ 0) (slMinOp h) (dense_slMinOp_domain h) z +
    (((I - z) * (slOneLCWeylM h v₁ v₂ z - slOneLCWeylM h v₁ v₂ (-I))) /
      ((Real.cot γ : ℂ) + slOneLCWeylM h v₁ v₂ z)) •
      slDeficiencyRankOne h (slOneLCWeylSol h v₁ v₂ (conj z) : SLHilbert a b r)
        (slOneLCDeficiencyGen hLP hv)

/-- **Exact Discrepancy Characterization for Theorem 4.2**: for `γ ∈ (0, π)` and `z ∈ ℂ \ ℝ`,
`M_{T_γ, 𝒩_i}^{Do}(z)` coincides with the unnormalized expression in `main.tex` lines 997–999 if
and only if `Im(m_0(i)) = 1`, `m_0(z) = m_0(-i)`, or `m_0(z) = m_0(i)`. -/
theorem donoghueMDeficiency_slOneLCExt_eq_unnormalized_iff {h : Hypothesis2_1 a b p q r}
    (hLP : IsLimitPointAtRight a b p q r) {v₁ v₂ : (slMaxOp h).domain}
    (hv : IsRealSLLeftBoundaryFrame h v₁ v₂) {γ : ℝ} (hγ : γ ∈ Set.Ioo 0 Real.pi)
    {z : ℂ} (hz : z.im ≠ 0) :
    donoghueMDeficiency (slOneLCExt h v₁ v₂ γ) (slMinOp h) (dense_slMinOp_domain h) z =
      slOneLCUnnormalizedDonoghueRHS hLP hv γ z ↔
      (slOneLCWeylM h v₁ v₂ I).im = 1 ∨
        slOneLCWeylM h v₁ v₂ z = slOneLCWeylM h v₁ v₂ (-I) ∨
        slOneLCWeylM h v₁ v₂ z = slOneLCWeylM h v₁ v₂ I := by
  obtain ⟨hT₀_sa, hI_res, hz_res, _, him_ne⟩ := slOneLC_resolvent_and_im_ne_zero hLP hv hz
  have hcz_res : conj z ∈ (slOneLCExt h v₁ v₂ 0).resolventSet :=
    conj_mem_resolventSet_of_isSelfAdjoint hT₀_sa hz_res
  have hden_ne : (Real.cot γ : ℂ) + slOneLCWeylM h v₁ v₂ z ≠ 0 :=
    cot_add_slOneLCWeylM_ne_zero hLP hv hγ hz
  have hgreen_cz : (I - z) *
      ⟪(slOneLCWeylSol h v₁ v₂ (conj z) : SLHilbert a b r),
        (slOneLCWeylSol h v₁ v₂ I : SLHilbert a b r)⟫_ℂ =
      slOneLCWeylM h v₁ v₂ I - slOneLCWeylM h v₁ v₂ z := by
    simpa [Complex.conj_conj] using mul_inner_slOneLCWeylSol_eq_sub hLP hv hcz_res hI_res
  have hψ_ne : slOneLCDeficiencyGen hLP hv ≠ 0 := by
    intro h0
    have hbc := bcVal1Left_slOneLCWeylSol hv hI_res
    have h0_val : (slOneLCWeylSol h v₁ v₂ I : SLHilbert a b r) = 0 := congrArg Subtype.val h0
    have h0' : slOneLCWeylSol h v₁ v₂ I = 0 := Subtype.ext h0_val
    rw [h0', bcVal1Left_zero] at hbc
    exact zero_ne_one hbc
  rw [donoghueMDeficiency_slOneLCExt_repaired hLP hv hγ hz, slOneLCUnnormalizedDonoghueRHS]
  constructor
  · intro heq
    have hev := congrArg (fun L ↦ L (slOneLCDeficiencyGen hLP hv)) heq
    simp only [_root_.add_apply, _root_.smul_apply,
      slDeficiencyRankOne_apply, coe_slOneLCDeficiencyGen, smul_smul, add_right_inj] at hev
    have hsc : (((I - z) * (slOneLCWeylM h v₁ v₂ z - slOneLCWeylM h v₁ v₂ (-I))) /
          (((slOneLCWeylM h v₁ v₂ I).im : ℂ) *
            ((Real.cot γ : ℂ) + slOneLCWeylM h v₁ v₂ z))) *
          ⟪(slOneLCWeylSol h v₁ v₂ (conj z) : SLHilbert a b r),
            (slOneLCWeylSol h v₁ v₂ I : SLHilbert a b r)⟫_ℂ =
        (((I - z) * (slOneLCWeylM h v₁ v₂ z - slOneLCWeylM h v₁ v₂ (-I))) /
          ((Real.cot γ : ℂ) + slOneLCWeylM h v₁ v₂ z)) *
          ⟪(slOneLCWeylSol h v₁ v₂ (conj z) : SLHilbert a b r),
            (slOneLCWeylSol h v₁ v₂ I : SLHilbert a b r)⟫_ℂ := by
      have hsub := sub_eq_zero.mpr hev
      rw [← sub_smul] at hsub
      exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hψ_ne)
    have hprod : (1 - ((slOneLCWeylM h v₁ v₂ I).im : ℂ)) *
        (slOneLCWeylM h v₁ v₂ z - slOneLCWeylM h v₁ v₂ (-I)) *
        (slOneLCWeylM h v₁ v₂ I - slOneLCWeylM h v₁ v₂ z) = 0 := by
      have h1 : (((I - z) * (slOneLCWeylM h v₁ v₂ z - slOneLCWeylM h v₁ v₂ (-I))) /
            (((slOneLCWeylM h v₁ v₂ I).im : ℂ) *
              ((Real.cot γ : ℂ) + slOneLCWeylM h v₁ v₂ z)) -
          ((I - z) * (slOneLCWeylM h v₁ v₂ z - slOneLCWeylM h v₁ v₂ (-I))) /
            ((Real.cot γ : ℂ) + slOneLCWeylM h v₁ v₂ z)) *
          ⟪(slOneLCWeylSol h v₁ v₂ (conj z) : SLHilbert a b r),
            (slOneLCWeylSol h v₁ v₂ I : SLHilbert a b r)⟫_ℂ = 0 := by
        rw [sub_mul, hsc, sub_self]
      have h2 := congrArg (((slOneLCWeylM h v₁ v₂ I).im : ℂ) *
        ((Real.cot γ : ℂ) + slOneLCWeylM h v₁ v₂ z) * ·) h1
      rw [mul_zero] at h2
      have h3 : (1 - ((slOneLCWeylM h v₁ v₂ I).im : ℂ)) *
          (slOneLCWeylM h v₁ v₂ z - slOneLCWeylM h v₁ v₂ (-I)) *
          ((I - z) * ⟪(slOneLCWeylSol h v₁ v₂ (conj z) : SLHilbert a b r),
            (slOneLCWeylSol h v₁ v₂ I : SLHilbert a b r)⟫_ℂ) = 0 := by
        field_simp [him_ne, hden_ne] at h2
        linear_combination h2
      rwa [hgreen_cz] at h3
    rcases mul_eq_zero.mp hprod with hab | hc
    · rcases mul_eq_zero.mp hab with ha | hb
      · left
        exact Complex.ofReal_injective (sub_eq_zero.mp ha).symm
      · right; left
        exact sub_eq_zero.mp hb
    · right; right
      exact (sub_eq_zero.mp hc).symm
  · intro hcond
    congr 1
    refine ContinuousLinearMap.ext fun η ↦ ?_
    obtain ⟨cη, hcη⟩ := eq_smul_slOneLCWeylSol_of_mem_deficiencySubspace hv hI_res η.2
    have hη_eq : η = cη • slOneLCDeficiencyGen hLP hv := Subtype.ext hcη
    rw [hη_eq, map_smul, map_smul]
    congr 1
    rw [_root_.smul_apply, _root_.smul_apply, slDeficiencyRankOne_apply, coe_slOneLCDeficiencyGen,
      smul_smul, smul_smul]
    congr 1
    rcases hcond with him1 | hm_neg | hm_pos
    · rw [him1, Complex.ofReal_one, one_mul]
    · simp [hm_neg]
    · have h0 : (I - z) *
          ⟪(slOneLCWeylSol h v₁ v₂ (conj z) : SLHilbert a b r),
            (slOneLCWeylSol h v₁ v₂ I : SLHilbert a b r)⟫_ℂ = 0 := by
        rw [hgreen_cz, hm_pos, sub_self]
      field_simp [him_ne, hden_ne]
      linear_combination
        (slOneLCWeylM h v₁ v₂ z - slOneLCWeylM h v₁ v₂ (-I)) *
          (1 - ((slOneLCWeylM h v₁ v₂ I).im : ℂ)) * h0

/-- For every nonreal `z` in the open upper half-plane (`0 < z.im`), `0 < Im(m_0(z))` and hence
`m_0(z) ≠ m_0(-i)`. -/
theorem slOneLCWeylM_im_pos_and_ne_neg_I {h : Hypothesis2_1 a b p q r}
    (hLP : IsLimitPointAtRight a b p q r) {v₁ v₂ : (slMaxOp h).domain}
    (hv : IsRealSLLeftBoundaryFrame h v₁ v₂) {z : ℂ} (hz : 0 < z.im) :
    0 < (slOneLCWeylM h v₁ v₂ z).im ∧
      slOneLCWeylM h v₁ v₂ z ≠ slOneLCWeylM h v₁ v₂ (-I) := by
  have hT₀_sa := isSelfAdjoint_slOneLCExt hLP hv.1 0
  have hz_res : z ∈ (slOneLCExt h v₁ v₂ 0).resolventSet :=
    hT₀_sa.mem_resolventSet_of_im_ne_zero hz.ne'
  have hI_res : I ∈ (slOneLCExt h v₁ v₂ 0).resolventSet :=
    hT₀_sa.mem_resolventSet_of_im_ne_zero (by simp)
  have hid := mul_inner_slOneLCWeylSol_eq_sub hLP hv hz_res hz_res
  rw [slOneLCWeylM_conj hLP hv hz_res, inner_self_eq_ofReal_norm_sq] at hid
  have him_eq := congrArg Complex.im hid
  have h1 : (z - conj z) = 2 * I * (z.im : ℂ) := by apply Complex.ext <;> simp; ring
  have h2 : slOneLCWeylM h v₁ v₂ z - conj (slOneLCWeylM h v₁ v₂ z) =
      2 * I * ((slOneLCWeylM h v₁ v₂ z).im : ℂ) := by apply Complex.ext <;> simp; ring
  rw [h1, h2, mul_assoc, ← Complex.ofReal_mul] at him_eq
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, add_zero, zero_add, mul_one] at him_eq
  norm_num at him_eq
  have hψ_ne : (slOneLCWeylSol h v₁ v₂ z : SLHilbert a b r) ≠ 0 := by
    intro h0
    have h0' : slOneLCWeylSol h v₁ v₂ z = 0 := Subtype.ext h0
    have hbc := bcVal1Left_slOneLCWeylSol hv hz_res
    rw [h0', bcVal1Left_zero] at hbc
    exact zero_ne_one hbc
  have hm_pos : 0 < (slOneLCWeylM h v₁ v₂ z).im := by
    have hprod_pos : 0 < 2 * (z.im * ‖(slOneLCWeylSol h v₁ v₂ z : SLHilbert a b r)‖ ^ 2) :=
      mul_pos zero_lt_two (mul_pos hz (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hψ_ne)))
    linarith
  refine ⟨hm_pos, fun heq ↦ ?_⟩
  have hm_neg : (slOneLCWeylM h v₁ v₂ (-I)).im = -(slOneLCWeylM h v₁ v₂ I).im := by
    have hc : slOneLCWeylM h v₁ v₂ (-I) = conj (slOneLCWeylM h v₁ v₂ I) := by
      simpa using slOneLCWeylM_conj hLP hv hI_res
    rw [hc, Complex.conj_im]
  have himI_pos := (norm_sq_slOneLCWeylSol_I_and_im_pos hLP hv).2
  have him_eq' := congrArg Complex.im heq
  linarith

/-- Whenever `T_0` is nonnegative (`(slOneLCExt h v₁ v₂ 0).IsNonnegative`, e.g., whenever
`T_min ≥ 0` and `(v₁, v₂)` is a principal boundary frame so `T_0 = T_F ≥ 0`), the Weyl
$m$-function at `z = -1 + i` satisfies `m_0(-1 + i) ≠ m_0(i)` and `m_0(-1 + i) ≠ m_0(-i)`. -/
theorem slOneLCWeylM_neg_one_add_I_ne_I_of_isNonnegative {h : Hypothesis2_1 a b p q r}
    (hLP : IsLimitPointAtRight a b p q r) {v₁ v₂ : (slMaxOp h).domain}
    (hv : IsRealSLLeftBoundaryFrame h v₁ v₂)
    (hpos : (slOneLCExt h v₁ v₂ 0).IsNonnegative) :
    slOneLCWeylM h v₁ v₂ (-1 + I) ≠ slOneLCWeylM h v₁ v₂ I ∧
      slOneLCWeylM h v₁ v₂ (-1 + I) ≠ slOneLCWeylM h v₁ v₂ (-I) := by
  have hz_im : 0 < (-1 + I : ℂ).im := by simp
  refine ⟨fun hm_eq ↦ ?_, (slOneLCWeylM_im_pos_and_ne_neg_I hLP hv hz_im).2⟩
  let _ : CompleteSpace (slMinOp h).deficiencyPlus :=
    completeSpace_deficiencyPlus (dense_slMinOp_domain h)
  let T₀ := slOneLCExt h v₁ v₂ 0
  have hT₀_sa := isSelfAdjoint_slOneLCExt hLP hv.1 0
  have hI_res : I ∈ T₀.resolventSet := hT₀_sa.mem_resolventSet_of_im_ne_zero (by simp)
  have hz_res : (-1 + I : ℂ) ∈ T₀.resolventSet :=
    hT₀_sa.mem_resolventSet_of_im_ne_zero hz_im.ne'
  obtain ⟨hnorm_sq, him_pos⟩ := norm_sq_slOneLCWeylSol_I_and_im_pos hLP hv
  have him_ne : ((slOneLCWeylM h v₁ v₂ I).im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr him_pos.ne'
  let ξ := slOneLCDeficiencyGen hLP hv
  let x : SLHilbert a b r := (ξ : SLHilbert a b r)
  have hx_eq : x = (slOneLCWeylSol h v₁ v₂ I : SLHilbert a b r) := rfl
  have hx_norm_pos : 0 < ‖x‖ ^ 2 := by rw [hx_eq]; linarith
  have hM_eq : donoghueMDeficiency T₀ (slMinOp h) (dense_slMinOp_domain h) (-1 + I) ξ = I • ξ := by
    rw [donoghueMDeficiency_slOneLCExt_zero hLP hv hz_im.ne', _root_.smul_apply,
      ContinuousLinearMap.id_apply, hm_eq]
    congr 1
    have hm_neg : slOneLCWeylM h v₁ v₂ (-I) = conj (slOneLCWeylM h v₁ v₂ I) := by
      simpa using slOneLCWeylM_conj hLP hv hI_res
    rw [hm_neg]
    set m := slOneLCWeylM h v₁ v₂ I
    have hsub : m - conj m = 2 * I * (m.im : ℂ) := by apply Complex.ext <;> simp; ring
    rw [hsub]; field_simp [him_ne]; ring
  let r_dom : T₀.domain := ⟨T₀.resolvent (-1 + I) x, T₀.resolvent_mem_domain hz_res x⟩
  have hinner_M : ⟪ξ, donoghueMDeficiency T₀ (slMinOp h) (dense_slMinOp_domain h) (-1 + I) ξ⟫_ℂ =
      I * ((‖x‖ ^ 2 : ℝ) : ℂ) := by
    rw [hM_eq, inner_smul_right, Submodule.coe_inner, inner_self_eq_ofReal_norm_sq]
  rw [donoghueMDeficiency_def, inner_donoghueM_apply, inner_self_eq_ofReal_norm_sq] at hinner_M
  have hz_sq : ((-1 + I : ℂ) ^ 2 + 1) = 1 - 2 * I := by
    calc (-1 + I : ℂ) ^ 2 + 1 = 2 - 2 * I + I ^ 2 := by ring
      _ = 1 - 2 * I := by rw [Complex.I_sq]; ring
  have h5_xr : (5 : ℂ) * ⟪x, (r_dom : SLHilbert a b r)⟫_ℂ =
      (-1 - 2 * I) * ((‖x‖ ^ 2 : ℝ) : ℂ) := by
    change (-1 + I) * ((‖x‖ ^ 2 : ℝ) : ℂ) - ((-1 + I) ^ 2 + 1) *
        ⟪x, (r_dom : SLHilbert a b r)⟫_ℂ = I * ((‖x‖ ^ 2 : ℝ) : ℂ) at hinner_M
    rw [hz_sq] at hinner_M
    have h1 : (1 - 2 * I) * ⟪x, (r_dom : SLHilbert a b r)⟫_ℂ = -((‖x‖ ^ 2 : ℝ) : ℂ) := by
      linear_combination -hinner_M
    calc (5 : ℂ) * ⟪x, (r_dom : SLHilbert a b r)⟫_ℂ
        = (1 - 4 * I ^ 2) * ⟪x, (r_dom : SLHilbert a b r)⟫_ℂ := by rw [Complex.I_sq]; norm_num
      _ = (1 + 2 * I) * ((1 - 2 * I) * ⟪x, (r_dom : SLHilbert a b r)⟫_ℂ) := by ring
      _ = (-1 - 2 * I) * ((‖x‖ ^ 2 : ℝ) : ℂ) := by rw [h1]; ring
  have hr_eq : (-1 + I : ℂ) • (r_dom : SLHilbert a b r) - T₀ r_dom = x :=
    T₀.smul_sub_apply_resolvent hz_res x
  have hsym_r : ⟪T₀ r_dom, (r_dom : SLHilbert a b r)⟫_ℂ =
      ⟪(r_dom : SLHilbert a b r), T₀ r_dom⟫_ℂ := hT₀_sa.isFormalAdjoint r_dom r_dom
  have hq_im : (⟪(r_dom : SLHilbert a b r), T₀ r_dom⟫_ℂ).im = 0 := by
    have hc : conj ⟪(r_dom : SLHilbert a b r), T₀ r_dom⟫_ℂ =
        ⟪(r_dom : SLHilbert a b r), T₀ r_dom⟫_ℂ := by
      rw [inner_conj_symm, hsym_r]
    exact Complex.conj_eq_iff_im.mp hc
  have hq_nn : 0 ≤ (⟪(r_dom : SLHilbert a b r), T₀ r_dom⟫_ℂ).re := by
    simpa [RCLike.re_to_complex] using hpos.re_inner_nonneg r_dom
  have hxr_expand : ⟪x, (r_dom : SLHilbert a b r)⟫_ℂ =
      (-1 - I) * ((‖(r_dom : SLHilbert a b r)‖ ^ 2 : ℝ) : ℂ) -
        ⟪(r_dom : SLHilbert a b r), T₀ r_dom⟫_ℂ := by
    conv_lhs => rw [← hr_eq]
    rw [inner_sub_left, inner_smul_left, hsym_r, inner_self_eq_ofReal_norm_sq]
    have hconj : conj (-1 + I : ℂ) = -1 - I := by simp [sub_eq_add_neg]
    rw [hconj]
  rw [hxr_expand] at h5_xr
  have him5 := congrArg Complex.im h5_xr
  have hre5 := congrArg Complex.re h5_xr
  simp only [Complex.mul_im, Complex.mul_re, Complex.sub_im, Complex.sub_re, Complex.neg_re,
    Complex.neg_im, Complex.one_re, Complex.one_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, hq_im] at him5 hre5
  norm_num at him5 hre5
  linarith

/-- Rescaling a real left boundary frame `(v₁, v₂)` by `(c⁻¹ • v₁, c • v₂)` (`c > 0`) preserves
`IsRealSLLeftBoundaryFrame`, preserves `T_0`, and scales `m_0(z)` by `c⁻²`. -/
theorem isRealSLLeftBoundaryFrame_and_weylM_smul {h : Hypothesis2_1 a b p q r}
    {v₁ v₂ : (slMaxOp h).domain} (hv : IsRealSLLeftBoundaryFrame h v₁ v₂)
    {c : ℝ} (hc : c ≠ 0) :
    let v₁' : (slMaxOp h).domain := ((c⁻¹ : ℝ) : ℂ) • v₁
    let v₂' : (slMaxOp h).domain := (c : ℂ) • v₂
    IsRealSLLeftBoundaryFrame h v₁' v₂' ∧
      slOneLCExt h v₁' v₂' 0 = slOneLCExt h v₁ v₂ 0 ∧
      ∀ {z : ℂ}, z ∈ (slOneLCExt h v₁ v₂ 0).resolventSet →
        slOneLCWeylM h v₁' v₂' z = ((c ^ 2)⁻¹ : ℝ) * slOneLCWeylM h v₁ v₂ z := by
  intro v₁' v₂'
  have hcc : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  have hsmul_conj (k : ℝ) (v : (slMaxOp h).domain) (hv_c : slMaxConj h v = v) :
      slMaxConj h ((k : ℂ) • v) = (k : ℂ) • v := by
    refine Subtype.ext ?_
    rw [coe_slMaxConj_eq, SetLike.val_smul, conjLp_smul_eq, Complex.conj_ofReal,
      ← coe_slMaxConj_eq, hv_c]
  have hv₁'_c : slMaxConj h v₁' = v₁' := hsmul_conj c⁻¹ v₁ hv.2.1
  have hv₂'_c : slMaxConj h v₂' = v₂' := hsmul_conj c v₂ hv.2.2
  have hwL_smul_left (k : ℝ) (u g : (slMaxOp h).domain) :
      wronskianLeft h ((k : ℂ) • u) g = (k : ℂ) * wronskianLeft h u g := by
    have := rightFilter_neBot h.lt
    obtain ⟨x₀, hx₀⟩ := nonempty_openInterval h.lt
    refine tendsto_nhds_unique (tendsto_wronskianLeft h ((k : ℂ) • u) g)
      (((tendsto_wronskianLeft h u g).const_mul (k : ℂ)).congr' ?_)
    filter_upwards [openInterval_mem_rightFilter hx₀.1] with t ht
    have htab : t ∈ openInterval a b := ⟨ht.1, ht.2.trans hx₀.2⟩
    simp only [slWronskian_apply, (slMaxRep_smul h (k : ℂ) u).1 htab,
      (slMaxRep_smul h (k : ℂ) u).2 htab]
    ring
  have hwL_smul_right (k : ℝ) (u g : (slMaxOp h).domain) :
      wronskianLeft h u ((k : ℂ) • g) = (k : ℂ) * wronskianLeft h u g := by
    have h1 := bcVal2Left_smul h u (k : ℂ) g
    simpa only [bcVal2Left_def] using h1
  have hv'_frame : IsRealSLLeftBoundaryFrame h v₁' v₂' := by
    refine ⟨⟨?_, ?_, ?_⟩, hv₁'_c, hv₂'_c⟩
    · rw [wronskianConjLeft_eq, hv₁'_c, hwL_smul_left, hwL_smul_right,
        ← hv.2.1, ← wronskianConjLeft_eq, hv.1.1, mul_one, Complex.ofReal_inv,
        inv_mul_cancel₀ hcc]
    · rw [wronskianConjLeft_eq, hv₁'_c, hwL_smul_left, hwL_smul_right]
      nth_rw 1 [← hv.2.1]
      rw [← wronskianConjLeft_eq, hv.1.2.1, mul_zero, mul_zero]
    · rw [wronskianConjLeft_eq, hv₂'_c, hwL_smul_left, hwL_smul_right]
      nth_rw 1 [← hv.2.2]
      rw [← wronskianConjLeft_eq, hv.1.2.2, mul_zero, mul_zero]
  have hT₀_eq : slOneLCExt h v₁' v₂' 0 = slOneLCExt h v₁ v₂ 0 := by
    have hdom : (slOneLCExt h v₁' v₂' 0).domain = (slOneLCExt h v₁ v₂ 0).domain := by
      ext g
      simp only [mem_slOneLCExt_zero_domain_iff, bcVal1Left_def, v₂', hwL_smul_left,
        neg_eq_zero, mul_eq_zero, hcc, false_or]
    exact LinearPMap.ext hdom fun g hg₁ hg₂ ↦
      (slOneLCExt_apply_eq h v₁' v₂' 0 ⟨g, hg₁⟩).trans
        (slOneLCExt_apply_eq h v₁ v₂ 0 ⟨g, hg₂⟩).symm
  refine ⟨hv'_frame, hT₀_eq, fun {z} hz ↦ ?_⟩
  have hz' : z ∈ (slOneLCExt h v₁' v₂' 0).resolventSet := hT₀_eq.symm ▸ hz
  have hψ_eq : slOneLCWeylSol h v₁' v₂' z = ((c⁻¹ : ℝ) : ℂ) • slOneLCWeylSol h v₁ v₂ z := by
    symm
    refine eq_slOneLCWeylSol_of_slMaxOp_eq hv'_frame hz' ?_ ?_
    · rw [LinearPMap.map_smul, slMaxOp_slOneLCWeylSol h v₁ v₂ hz]
      change ((c⁻¹ : ℝ) : ℂ) • (z • (slOneLCWeylSol h v₁ v₂ z : SLHilbert a b r)) =
        z • (((c⁻¹ : ℝ) : ℂ) • (slOneLCWeylSol h v₁ v₂ z : SLHilbert a b r))
      rw [smul_comm]
    · rw [bcVal1Left_smul, bcVal1Left_def, hwL_smul_left, ← mul_neg, ← bcVal1Left_def,
        bcVal1Left_slOneLCWeylSol hv hz, mul_one, Complex.ofReal_inv, inv_mul_cancel₀ hcc]
  rw [slOneLCWeylM_def, hψ_eq, bcVal2Left_smul, bcVal2Left_def, hwL_smul_left, ← bcVal2Left_def,
    ← slOneLCWeylM_def, ← mul_assoc]
  congr 1
  push_cast
  ring

/-- **Counterexample Generation for the Unnormalized Theorem 4.2 Formula**: on *every* Hypothesis
4.1 realization whose Dirichlet extension `T_0` is nonnegative
(`(slOneLCExt h v₁ v₂ 0).IsNonnegative`), there exists a real left-endpoint boundary frame
`(v₁', v₂')` (equal to `(v₁, v₂)` whenever `Im(m_0(i)) ≠ 1`, or `((1/2) • v₁, 2 • v₂)` when
`Im(m_0(i)) = 1`) such that for every `γ ∈ (0, π)`, at `z = -1 + i ∈ ℂ \ ℝ \ {±i}` the actual
Donoghue $m$-operator `M_{T_γ, 𝒩_i}^{Do}(-1 + i)` strictly differs from the unnormalized
expression in `main.tex` lines 997–999. -/
theorem exists_rescaled_frame_donoghueMDeficiency_ne_unnormalized {h : Hypothesis2_1 a b p q r}
    (hLP : IsLimitPointAtRight a b p q r) {v₁ v₂ : (slMaxOp h).domain}
    (hv : IsRealSLLeftBoundaryFrame h v₁ v₂)
    (hpos : (slOneLCExt h v₁ v₂ 0).IsNonnegative) :
    ∃ (v₁' v₂' : (slMaxOp h).domain) (hv' : IsRealSLLeftBoundaryFrame h v₁' v₂'),
      slOneLCExt h v₁' v₂' 0 = slOneLCExt h v₁ v₂ 0 ∧
      ∀ {γ : ℝ}, γ ∈ Set.Ioo 0 Real.pi →
        donoghueMDeficiency (slOneLCExt h v₁' v₂' γ) (slMinOp h) (dense_slMinOp_domain h)
            (-1 + I) ≠
          slOneLCUnnormalizedDonoghueRHS hLP hv' γ (-1 + I) := by
  classical
  let c : ℝ := if (slOneLCWeylM h v₁ v₂ I).im = 1 then 2 else 1
  have hc : c ≠ 0 := by dsimp [c]; split_ifs <;> norm_num
  obtain ⟨hv', hT₀_eq, hm_scale⟩ := isRealSLLeftBoundaryFrame_and_weylM_smul hv hc
  let v₁' : (slMaxOp h).domain := ((c⁻¹ : ℝ) : ℂ) • v₁
  let v₂' : (slMaxOp h).domain := (c : ℂ) • v₂
  have hI_res : I ∈ (slOneLCExt h v₁ v₂ 0).resolventSet :=
    (isSelfAdjoint_slOneLCExt hLP hv.1 0).mem_resolventSet_of_im_ne_zero (by simp)
  have him_ne1 : (slOneLCWeylM h v₁' v₂' I).im ≠ 1 := by
    have hmI := congrArg Complex.im (hm_scale hI_res)
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at hmI
    rw [hmI]
    dsimp only [c]
    split_ifs with h1
    · rw [h1]; norm_num
    · simpa using h1
  refine ⟨v₁', v₂', hv', hT₀_eq, fun {γ} hγ heq ↦ ?_⟩
  have hpos' : (slOneLCExt h v₁' v₂' 0).IsNonnegative := hT₀_eq.symm ▸ hpos
  obtain ⟨hneI, hneNegI⟩ := slOneLCWeylM_neg_one_add_I_ne_I_of_isNonnegative hLP hv' hpos'
  have hz_im : (-1 + I : ℂ).im ≠ 0 := by simp
  rcases (donoghueMDeficiency_slOneLCExt_eq_unnormalized_iff hLP hv' hγ hz_im).mp heq with
    h1 | h2 | h3
  · exact him_ne1 h1
  · exact hneNegI h2
  · exact hneI h3

end OneLimitCircleDonoghue

end Papers.arxiv_2110_15913

end

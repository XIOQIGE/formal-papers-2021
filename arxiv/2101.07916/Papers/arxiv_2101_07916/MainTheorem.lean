module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Nunes da Silva, Keti Tenenblat,
   "Soliton Solutions to the Curve Shortening Flow on the 2-dimensional hyperbolic plane",
   arXiv:2101.07916, https://arxiv.org/abs/2101.07916. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_07916.AsymptoticInjectivity
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Maps.Basic

/-!
# Global Soliton Extension, Theorem `c2t2`, and Joint Non-Vacuity Witness

This module completes the formalization of `arXiv:2101.07916v2` by proving global extension of
arc-length CSF solitons (`exists_global_soliton_extension`), constructing the explicit 2-parameter
family of non-trivial solitons for any `v ∈ Minkowski3 \ {0}` (`theorem_c2t2_two_param_family`),
proving universal global extendability, closed topological embeddedness in both `Hyp2` and
`TauCeti.Mostow.HypSpace 1`, and asymptotic curvature limits in `{-1, 0, 1}`
(`theorem_c2t2_universal_global_embedded`, `theorem_c2t2`), and instantiating a genuine Section 4
Figure 7 joint non-vacuity witness (`joint_nonvacuity_example`). It also re-exports
`lemma_coro1_ode`, `lemma_coro1_soliton`, `lemma_coro1_soliton_hypSpace`, and
`closedEmbedding_of_global_soliton` from `AsymptoticInjectivity`.

## Main declarations

- `Papers.«arxiv-2101.07916».exists_global_soliton_extension`: global extension on `ℝ` of any
  arc-length CSF soliton defined on a nonempty open convex interval `I`.
- `Papers.«arxiv-2101.07916».theorem_c2t2_two_param_family`,
  `Papers.«arxiv-2101.07916».theorem_c2t2_universal_global_embedded`,
  `Papers.«arxiv-2101.07916».theorem_c2t2`: 2-parameter non-constant-curvature soliton family for
  every `v ≠ 0`, global extension, closed embeddedness in `Hyp2` and `TauCeti.Mostow.HypSpace 1`,
  and asymptotic curvature limits in `{-1, 0, 1}`.
- `Papers.«arxiv-2101.07916».joint_nonvacuity_example`: non-constant-curvature Figure 7 soliton on
  `Hyp2` witnessing joint satisfiability of Theorems `c2t1` and `c2t2` and Lemma `coro1`.

## Source correspondence

- `soliton_v2.tex` (`arXiv:2101.07916v2`), Section 2 (Theorem 2.3 at L165–L168), Section 3
  (Lemma 3.20 at L831–L842 and Proof of Theorem 2.3 at L851–L887), and Section 4 (Figure 5
  initial data at L978–L986).
-/

open MeasureTheory Set Filter Topology
open scoped ContDiff InnerProductSpace Manifold

namespace Papers.arxiv_2101_07916

open TauCeti

public noncomputable section

/-! ### 1. Global Soliton Extension -/

private lemma lorentzDet_sq_cases (A : TauCeti.Mostow.LorentzGroup 1) :
    lorentzDet A.toLinearEquiv.toLinearMap = 1 ∨
      lorentzDet A.toLinearEquiv.toLinearMap = -1 :=
  sq_eq_one_iff.mp (lorentzDet_sq_eq_one A.map_lorentzForm)

private lemma not_isTrivial_tau_zero_of_ne {a : ℝ} (ha : 0 < a) {ψ : ℝ → ℝ × ℝ × ℝ}
    (hψ : IsMaximalSolitonODESol a ψ univ) (h0 : ψ 0 ∈ invariantH ∪ invariantC ∪ invariantS)
    (hne0 : (ψ 0).2.1 ≠ 0) (hne1 : (ψ 0).2.1 ≠ 1) (hnem1 : (ψ 0).2.1 ≠ -1) :
    ¬ IsTrivialSolitonODESol ψ univ := by
  intro htriv
  obtain ⟨b, hb⟩ := (isTrivialSolitonODESol_def ψ univ).mp htriv
  rcases (lemma_l1_trivial_iff ha hψ h0).mp hb with
    ⟨_, _, ⟨rfl, hpos | hneg⟩ | ⟨hb_pm, _, hlin⟩⟩
  · exact hne0 (by simp [hpos 0])
  · exact hne0 (by simp [hneg 0])
  · have hτ0 : (ψ 0).2.1 = b := congrArg (fun q : ℝ × ℝ × ℝ ↦ q.2.1) (hlin 0)
    rcases hb_pm with rfl | rfl
    · exact hne1 hτ0
    · exact hnem1 hτ0

private lemma isArcLengthCurve_shift {X : ℝ → Hyp2} {I : Set ℝ}
    (hX : IsArcLengthCurve X I) (s₀ : ℝ) :
    let Y := fun s ↦ X (s + s₀)
    let J := (· + s₀) ⁻¹' I
    IsArcLengthCurve Y J ∧
      (∀ s ∈ J, tangentVec Y s = tangentVec X (s + s₀)) ∧
      (∀ s ∈ J, normalVec Y s = normalVec X (s + s₀)) ∧
      (∀ s ∈ J, geodesicCurv Y s = geodesicCurv X (s + s₀)) := by
  intro Y J
  have hJo : IsOpen J := hX.isOpen.preimage (continuous_id.add continuous_const)
  have hJc : Convex ℝ J := fun x hx y hy a b ha hb hab ↦ by
    change (a * x + b * y) + s₀ ∈ I
    rw [show (a * x + b * y) + s₀ = a * (x + s₀) + b * (y + s₀) by
      linear_combination -s₀ * hab]
    exact hX.convex hx hy ha hb hab
  have hJne : J.Nonempty :=
    let ⟨t, ht⟩ := hX.nonempty; ⟨t - s₀, by change (t - s₀) + s₀ ∈ I; simpa⟩
  have hYc2 : ContDiffOn ℝ 2 (fun s ↦ (Y s : Minkowski3)) J :=
    hX.contDiffOn.comp (contDiff_id.add contDiff_const).contDiffOn fun _ h ↦ h
  have hT : ∀ s ∈ J, tangentVec Y s = tangentVec X (s + s₀) := fun s hs ↦ by
    rw [tangentVec_def]
    have hd := (hX.hasDerivAt_val hs).scomp s ((hasDerivAt_id' s).add_const s₀)
    rw [one_smul] at hd
    exact hd.deriv
  have hYarc : IsArcLengthCurve Y J :=
    (isArcLengthCurve_def Y J).mpr ⟨hJo, hJc, hJne, hYc2, fun s hs ↦ by
      rw [← tangentVec_def, hT s hs]; exact hX.lorentzForm_tangentVec_self hs⟩
  have hN : ∀ s ∈ J, normalVec Y s = normalVec X (s + s₀) := fun s hs ↦ by
    rw [normalVec_def, normalVec_def, hT s hs]
  have hk : ∀ s ∈ J, geodesicCurv Y s = geodesicCurv X (s + s₀) := fun s hs ↦ by
    have hev : tangentVec Y =ᶠ[𝓝 s] fun r ↦ tangentVec X (r + s₀) :=
      Filter.mem_of_superset (hJo.mem_nhds hs) fun r hr ↦ hT r hr
    have hdT : HasDerivAt (tangentVec Y) (deriv (tangentVec X) (s + s₀)) s :=
      ((hX.hasDerivAt_tangentVec hs).scomp s ((hasDerivAt_id' s).add_const s₀)).congr_deriv
        (one_smul ℝ _) |>.congr_of_eventuallyEq hev
    rw [geodesicCurv_def, hdT.deriv, hN s hs, geodesicCurv_def]
  exact ⟨hYarc, hT, hN, hk⟩

/-- Global extension of any arc-length CSF soliton `X : I → Hyp2` (`I` open convex nonempty) to
a global arc-length CSF soliton `X_glob : ℝ → Hyp2` agreeing with `X` on `I` and satisfying
`geodesicCurv X_glob s = ⟨tangentVec X_glob s, v⟩_L` for a nonzero vector `v`. -/
theorem exists_global_soliton_extension {X : ℝ → Hyp2} {I : Set ℝ}
    (hX : IsArcLengthCurve X I) (hsol : IsCSFSoliton X I) :
    ∃ (X_glob : ℝ → Hyp2) (v : Minkowski3),
      v ≠ 0 ∧
      IsArcLengthCurve X_glob univ ∧
      IsCSFSoliton X_glob univ ∧
      (∀ s : ℝ, geodesicCurv X_glob s = TauCeti.lorentzForm (tangentVec X_glob s) v) ∧
      EqOn X_glob X I ∧
      (I = univ → X_glob = X) := by
  obtain ⟨s₀, hs₀⟩ := hX.nonempty
  obtain ⟨v, hv_ne, hv⟩ := (soliton_iff_exists_vec hX).mp hsol
  obtain ⟨hXs_arc, hTs, _, hks⟩ := isArcLengthCurve_shift hX s₀
  let X_sh := fun s ↦ X (s + s₀)
  let J_sh := (· + s₀) ⁻¹' I
  have h0J : (0 : ℝ) ∈ J_sh := by change 0 + s₀ ∈ I; simpa using hs₀
  obtain ⟨A, a, i, ha, hAv⟩ := exists_lorentzGroup_canonVec_of_ne_zero hv_ne
  let d := lorentzDet A.toLinearEquiv.toLinearMap
  have hd_sq : d = 1 ∨ d = -1 := lorentzDet_sq_cases A
  obtain ⟨hY_arc, hTY, _, hkY⟩ := hXs_arc.comp_lorentzGroup_gen A
  let Y := fun s ↦ hyperboloidMapLorentz A (X_sh s)
  let ψ₀ := frameProjCurve Y (canonVec i)
  have hk_Y : ∀ s ∈ J_sh, geodesicCurv Y s = a * (ψ₀ s).2.1 := fun s hs ↦ by
    dsimp [ψ₀, Y, X_sh]
    rw [frameProjCurve_snd_fst, ← smul_eq_mul, ← map_smul, ← hAv, hTY s hs,
      map_smul, smul_eq_mul, A.map_lorentzForm, hTs s hs, hv (s + s₀) hs, hkY s hs, hks s hs]
  have hψ₀_sol : IsSolitonODESol a ψ₀ J_sh := ((prop_p1_iff hY_arc h0J a i).mp hk_Y).1
  have hψ₀_set : ψ₀ 0 ∈ invariantSet i := frameProjCurve_canonVec_mem_invariantSet hY_arc h0J i
  have hψ₀_union : ψ₀ 0 ∈ invariantH ∪ invariantC ∪ invariantS := by
    fin_cases i
    · exact Or.inl (Or.inl (invariantSet_zero ▸ hψ₀_set))
    · exact Or.inl (Or.inr (invariantSet_one ▸ hψ₀_set))
    · exact Or.inr (invariantSet_two ▸ hψ₀_set)
  obtain ⟨K, ψ_max, hψ_max0, hmax, _⟩ := exists_isMaximalSolitonODESol a (ψ₀ 0)
  have hK_univ : K = univ := by
    rcases hψ₀_union with hHC | hS
    · exact lemma_lb8_global ha hmax (hψ_max0.symm ▸ hHC)
    · exact lemma_ld7_global ha hmax (hψ_max0.symm ▸ hS)
  subst hK_univ
  have hmax_parts := (isMaximalSolitonODESol_def a ψ_max univ).mp hmax
  have hEq_ψ : EqOn ψ₀ ψ_max J_sh := (hmax_parts.2 J_sh ψ₀ hψ₀_sol hψ_max0.symm).2
  obtain ⟨Y_glob, hYg_arc, _, hkYg, hprojYg, _⟩ :=
    prop_p2_exists_curve ha hmax_parts.1 i (hψ_max0.symm ▸ hψ₀_set)
  have hk_match : ∀ s ∈ J_sh, geodesicCurv Y s = geodesicCurv Y_glob s := fun s hs ↦ by
    rw [hk_Y s hs, hkYg s (mem_univ s), hEq_ψ hs]
  have hYg_arc_J : IsArcLengthCurve Y_glob J_sh :=
    (isArcLengthCurve_def Y_glob J_sh).mpr ⟨hY_arc.isOpen, hY_arc.convex, ⟨0, h0J⟩,
      hYg_arc.contDiffOn.mono (subset_univ _),
      fun s _ ↦ by rw [← tangentVec_def]; exact hYg_arc.lorentzForm_tangentVec_self (mem_univ s)⟩
  obtain ⟨B, hdetB, hB_eq⟩ :=
    exists_lorentzGroup_det_one_of_geodesicCurv_eq hYg_arc_J hY_arc h0J hk_match
  let Z := fun s ↦ hyperboloidMapLorentz B (Y_glob s)
  obtain ⟨hZ_arc, hTZ, hNZ, hkZ⟩ := hYg_arc.comp_lorentzGroup B hdetB
  have hZ_eq_Y : EqOn Z Y J_sh := fun s hs ↦ (hB_eq s hs).symm
  have hB_canon : B (canonVec i) = canonVec i := by
    have hZ0 : (Z 0 : Minkowski3) = (Y 0 : Minkowski3) :=
      congrArg Subtype.val (hZ_eq_Y h0J)
    have hTZ0 : tangentVec Z 0 = tangentVec Y 0 := by
      have hev : (fun r ↦ (Z r : Minkowski3)) =ᶠ[𝓝 0] fun r ↦ (Y r : Minkowski3) :=
        Filter.mem_of_superset (hY_arc.isOpen.mem_nhds h0J) fun r hr ↦
          congrArg Subtype.val (hZ_eq_Y hr)
      rw [tangentVec_def, tangentVec_def, hev.deriv_eq]
    have hNZ0 : normalVec Z 0 = normalVec Y 0 := by
      rw [normalVec_def, normalVec_def, hZ0, hTZ0]
    have hdec_Yg := decompose_vec_along_curve hYg_arc (mem_univ 0) (canonVec i)
    have hdec_Y := decompose_vec_along_curve hY_arc h0J (canonVec i)
    have hproj0 : frameProjCurve Y_glob (canonVec i) 0 = ψ₀ 0 :=
      (hprojYg 0 (mem_univ 0)).trans hψ_max0
    rw [hproj0] at hdec_Yg
    conv_lhs => rw [hdec_Yg]
    rw [← TauCeti.Mostow.LorentzGroup.coe_toContinuousLinearEquiv B]
    simp only [map_add, map_smul, TauCeti.Mostow.LorentzGroup.coe_toContinuousLinearEquiv]
    rw [← coe_hyperboloidMapLorentz B (Y_glob 0),
      show hyperboloidMapLorentz B (Y_glob 0) = Z 0 from rfl,
      hZ0, ← hTZ 0 (mem_univ 0), hTZ0, ← hNZ 0 (mem_univ 0), hNZ0, ← hdec_Y]
  have hZ_proj : ∀ s : ℝ, frameProjCurve Z (canonVec i) s = ψ_max s := fun s ↦ by
    rw [frameProjCurve_def, show (Z s : Minkowski3) = B (Y_glob s : Minkowski3) from
        coe_hyperboloidMapLorentz B (Y_glob s), hTZ s (mem_univ s), hNZ s (mem_univ s)]
    conv_lhs =>
      arg 1; rw [← hB_canon, B.map_lorentzForm]
    conv_lhs =>
      arg 2; arg 1; rw [← hB_canon, B.map_lorentzForm]
    conv_lhs =>
      arg 2; arg 2; rw [← hB_canon, B.map_lorentzForm]
    rw [← frameProjCurve_def]
    exact hprojYg s (mem_univ s)
  let X_sh_glob : ℝ → Hyp2 := fun s ↦ hyperboloidMapLorentz A⁻¹ (Z s)
  obtain ⟨hXg_sh_arc, hTXg_sh, _, hkXg_sh⟩ := hZ_arc.comp_lorentzGroup_gen A⁻¹
  rw [lorentzDet_inv] at hkXg_sh
  let X_glob : ℝ → Hyp2 := fun s ↦ X_sh_glob (s + -s₀)
  obtain ⟨hXg_arc, hTXg, _, hkXg⟩ := isArcLengthCurve_shift hXg_sh_arc (-s₀)
  rw [preimage_univ] at hXg_arc hTXg hkXg
  have hXg_curv : ∀ s : ℝ, geodesicCurv X_glob s = TauCeti.lorentzForm (tangentVec X_glob s) v :=
    fun s ↦ by
      rw [hkXg s (mem_univ s), hkXg_sh (s + -s₀) (mem_univ _), hkZ (s + -s₀) (mem_univ _),
        hkYg (s + -s₀) (mem_univ _), ← hZ_proj (s + -s₀), frameProjCurve_snd_fst,
        hTXg s (mem_univ s), hTXg_sh (s + -s₀) (mem_univ _)]
      have hrhs : TauCeti.lorentzForm (A⁻¹ (tangentVec Z (s + -s₀))) v =
          TauCeti.lorentzForm (tangentVec Z (s + -s₀)) (A v) := by
        rw [← TauCeti.Mostow.LorentzGroup.map_lorentzForm A (A⁻¹ (tangentVec Z (s + -s₀))) v,
          TauCeti.Mostow.LorentzGroup.apply_inv_apply]
      have hdsq1 : d * d = 1 := by rcases hd_sq with h | h <;> simp [h]
      have hAv' : A v = (d * a) • canonVec i := by
        calc A v = d • (d • A v) := by rw [smul_smul, hdsq1, one_smul]
          _ = d • (a • canonVec i) := by rw [hAv]
          _ = (d * a) • canonVec i := by rw [smul_smul]
      rw [hrhs, hAv', map_smul, smul_eq_mul, mul_assoc]
  have hXg_sol : IsCSFSoliton X_glob univ :=
    (soliton_iff_exists_vec hXg_arc).mpr ⟨v, hv_ne, fun s _ ↦ (hXg_curv s).symm⟩
  have hXg_on_I : EqOn X_glob X I := fun s hs ↦ by
    have hmem : s + -s₀ ∈ J_sh := by change (s + -s₀) + s₀ ∈ I; simpa using hs
    have hZ_s := hZ_eq_Y hmem
    dsimp [X_glob, X_sh_glob]
    rw [hZ_s]
    apply Subtype.ext
    rw [coe_hyperboloidMapLorentz, coe_hyperboloidMapLorentz,
      TauCeti.Mostow.LorentzGroup.inv_apply_apply]
    simp [X_sh]
  exact ⟨X_glob, v, hv_ne, hXg_arc, hXg_sol, hXg_curv, hXg_on_I,
    fun hIu ↦ funext fun s ↦ hXg_on_I (hIu ▸ mem_univ s)⟩

/-! ### 2. Two-Parameter Non-Trivial Family and Headline Theorem `c2t2` -/

private lemma isEmbedding_of_continuous_leftInv {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y} {g : Y → X}
    (hf : Continuous f) (hgf : ∀ x, g (f x) = x) (hg : ∀ x, ContinuousAt g (f x)) :
    Topology.IsEmbedding f := by
  refine Topology.IsEmbedding.mk (Topology.isInducing_iff_nhds.mpr fun x ↦ ?_)
    fun x₁ x₂ h ↦ by rw [← hgf x₁, ← hgf x₂, h]
  refine le_antisymm hf.continuousAt.tendsto.le_comap fun U hU ↦ ?_
  refine mem_comap.mpr ⟨g ⁻¹' U, (hg x).preimage_mem_nhds (by rwa [hgf x]), fun y hy ↦ ?_⟩
  simp only [mem_preimage, hgf y] at hy
  exact hy

private def canonInitFamily (i : Fin 3) (p : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  match i with
  | 0 => (Real.sqrt (1 + p.1 ^ 2 + p.2 ^ 2), p.1, p.2)
  | 1 => (Real.sqrt (p.1 ^ 2 + Real.exp p.2 ^ 2), p.1, Real.exp p.2)
  | 2 =>
    let τ := 1 / 4 + 1 / (2 * (1 + Real.exp (-p.2)))
    (p.1, τ, Real.sqrt (1 + p.1 ^ 2 - τ ^ 2))

private lemma canonInitFamily_mem (i : Fin 3) (p : ℝ × ℝ) :
    canonInitFamily i p ∈ invariantSet i := by
  fin_cases i
  · change canonInitFamily 0 p ∈ invariantSet 0
    rw [invariantSet_zero, mem_invariantH_iff]
    dsimp [canonInitFamily]
    have hpos : 0 < 1 + p.1 ^ 2 + p.2 ^ 2 := by positivity
    rw [Real.sq_sqrt hpos.le]
    exact ⟨by ring, Real.sqrt_pos.mpr hpos⟩
  · change canonInitFamily 1 p ∈ invariantSet 1
    rw [invariantSet_one, mem_invariantC_iff]
    dsimp [canonInitFamily]
    have hexp : 0 < Real.exp p.2 := Real.exp_pos p.2
    have hpos : 0 < p.1 ^ 2 + Real.exp p.2 ^ 2 := by positivity
    refine ⟨fun h0 ↦ ?_, ?_, Real.sqrt_pos.mpr hpos⟩
    · have := congrArg (fun q : ℝ × ℝ × ℝ ↦ q.2.2) h0
      dsimp at this
      linarith
    · rw [Real.sq_sqrt hpos.le]; ring
  · change canonInitFamily 2 p ∈ invariantSet 2
    rw [invariantSet_two, mem_invariantS_iff]
    dsimp [canonInitFamily]
    set τ := 1 / 4 + 1 / (2 * (1 + Real.exp (-p.2)))
    have hexp : 0 < Real.exp (-p.2) := Real.exp_pos (-p.2)
    have hτ1 : 1 / 4 < τ := by
      dsimp [τ]; linarith [show 0 < 1 / (2 * (1 + Real.exp (-p.2))) by positivity]
    have hτ2 : τ < 3 / 4 := by
      have hlt : 1 / (2 * (1 + Real.exp (-p.2))) < 1 / 2 := by
        rw [div_lt_div_iff₀ (by positivity) two_pos]; linarith
      dsimp [τ]; linarith
    have hrad : 0 < 1 + p.1 ^ 2 - τ ^ 2 := by
      have hτsq : τ ^ 2 < 9 / 16 := by nlinarith
      nlinarith [sq_nonneg p.1]
    rw [Real.sq_sqrt hrad.le]; ring

private lemma canonInitFamily_nontrivial_bounds (p : ℝ × ℝ) :
    (canonInitFamily 2 p).2.1 ≠ 0 ∧
      (canonInitFamily 2 p).2.1 ≠ 1 ∧ (canonInitFamily 2 p).2.1 ≠ -1 := by
  dsimp [canonInitFamily]
  set τ := 1 / 4 + 1 / (2 * (1 + Real.exp (-p.2)))
  have hexp : 0 < Real.exp (-p.2) := Real.exp_pos (-p.2)
  have hτ1 : 1 / 4 < τ := by
    dsimp [τ]; linarith [show 0 < 1 / (2 * (1 + Real.exp (-p.2))) by positivity]
  have hτ2 : τ < 3 / 4 := by
    have hlt : 1 / (2 * (1 + Real.exp (-p.2))) < 1 / 2 := by
      rw [div_lt_div_iff₀ (by positivity) two_pos]; linarith
    dsimp [τ]; linarith
  exact ⟨by linarith, by linarith, by linarith⟩

private lemma canonInitFamily_isEmbedding (i : Fin 3) :
    Topology.IsEmbedding (canonInitFamily i) := by
  fin_cases i
  · refine isEmbedding_of_continuous_leftInv (g := fun q : ℝ × ℝ × ℝ ↦ (q.2.1, q.2.2)) ?_
      (fun _ ↦ rfl) (fun _ ↦ ((continuous_fst.comp continuous_snd).prodMk
        (continuous_snd.comp continuous_snd)).continuousAt)
    dsimp [canonInitFamily]
    exact (Real.continuous_sqrt.comp ((continuous_const.add (continuous_fst.pow 2)).add
      (continuous_snd.pow 2))).prodMk (continuous_fst.prodMk continuous_snd)
  · refine isEmbedding_of_continuous_leftInv
        (g := fun q : ℝ × ℝ × ℝ ↦ (q.2.1, Real.log q.2.2)) ?_ (fun p ↦ ?_) (fun p ↦ ?_)
    · dsimp [canonInitFamily]
      exact (Real.continuous_sqrt.comp ((continuous_fst.pow 2).add
        ((Real.continuous_exp.comp continuous_snd).pow 2))).prodMk
        (continuous_fst.prodMk (Real.continuous_exp.comp continuous_snd))
    · simp [canonInitFamily, Real.log_exp]
    · have hlog : ContinuousAt (fun q : ℝ × ℝ × ℝ ↦ Real.log q.2.2) (canonInitFamily 1 p) := by
        have h1 : ContinuousAt Real.log ((canonInitFamily 1 p).2.2) :=
          Real.continuousAt_log (by dsimp [canonInitFamily]; exact (Real.exp_pos p.2).ne')
        exact (h1.comp (continuous_snd.continuousAt (x := (canonInitFamily 1 p).2))).comp
          (continuous_snd.continuousAt (x := canonInitFamily 1 p))
      exact (continuous_fst.comp continuous_snd).continuousAt.prodMk hlog
  · refine isEmbedding_of_continuous_leftInv
        (g := fun q : ℝ × ℝ × ℝ ↦ (q.1, -Real.log (1 / (2 * (q.2.1 - 1 / 4)) - 1)))
        ?_ (fun p ↦ ?_) (fun p ↦ ?_)
    · dsimp [canonInitFamily]
      have hτ_cont : Continuous fun p : ℝ × ℝ ↦ 1 / 4 + 1 / (2 * (1 + Real.exp (-p.2))) :=
        continuous_const.add (continuous_const.div
          (continuous_const.mul
            (continuous_const.add (Real.continuous_exp.comp continuous_snd.neg)))
          fun p ↦ by positivity)
      exact continuous_fst.prodMk (hτ_cont.prodMk (Real.continuous_sqrt.comp
        ((continuous_const.add (continuous_fst.pow 2)).sub (hτ_cont.pow 2))))
    · dsimp [canonInitFamily]
      have hexp : 0 < Real.exp (-p.2) := Real.exp_pos (-p.2)
      have h1 : 1 / (2 * (1 / 4 + 1 / (2 * (1 + Real.exp (-p.2))) - 1 / 4)) - 1 =
          Real.exp (-p.2) := by
        field_simp; ring
      rw [h1, Real.log_exp, neg_neg]
    · dsimp [canonInitFamily]
      set τ := 1 / 4 + 1 / (2 * (1 + Real.exp (-p.2)))
      have hexp : 0 < Real.exp (-p.2) := Real.exp_pos (-p.2)
      have hτ1 : 0 < τ - 1 / 4 := by
        dsimp [τ]; rw [add_sub_cancel_left]; positivity
      have hden : 2 * (τ - 1 / 4) ≠ 0 := by positivity
      have harg : 1 / (2 * (τ - 1 / 4)) - 1 = Real.exp (-p.2) := by
        dsimp [τ]; field_simp; ring
      have hinner : ContinuousAt (fun q : ℝ × ℝ × ℝ ↦ 1 / (2 * (q.2.1 - 1 / 4)) - 1)
          (p.1, τ, Real.sqrt (1 + p.1 ^ 2 - τ ^ 2)) :=
        (continuousAt_const.div (continuousAt_const.mul
          ((continuous_fst.comp continuous_snd).continuousAt.sub continuousAt_const))
          hden).sub continuousAt_const
      refine (continuous_fst.continuousAt).prodMk ?_
      exact ((Real.continuousAt_log (harg.symm ▸ hexp.ne')).comp hinner).neg

/-- **Theorem `c2t2` (2-parameter family, `soliton_v2.tex`, L166–L168, L851–L887)**:
for any nonzero vector `v ∈ Minkowski3 \ {0}`, there exists an explicit 2-parameter family
`fam : ℝ × ℝ → ℝ → Hyp2` of non-constant-curvature global arc-length CSF solitons satisfying
`geodesicCurv (fam p) s = ⟨tangentVec (fam p) s, v⟩_L`, closed topological embeddedness in both
`Hyp2` and `TauCeti.Mostow.HypSpace 1`, asymptotic curvature limits in `{-1, 0, 1}`, and a
topological embedding `p ↦ frameProjCurve (fam p) v 0` of initial frame invariants into `ℝ³`. -/
theorem theorem_c2t2_two_param_family {v : Minkowski3} (hv : v ≠ 0) :
    ∃ fam : ℝ × ℝ → ℝ → Hyp2,
      Topology.IsEmbedding (fun p ↦ frameProjCurve (fam p) v 0) ∧
      Function.Injective fam ∧
      ∀ p : ℝ × ℝ,
        IsArcLengthCurve (fam p) univ ∧
        IsCSFSoliton (fam p) univ ∧
        (∀ s : ℝ, geodesicCurv (fam p) s = TauCeti.lorentzForm (tangentVec (fam p) s) v) ∧
        (¬ ∃ c : ℝ, ∀ s : ℝ, geodesicCurv (fam p) s = c) ∧
        Topology.IsClosedEmbedding (fam p) ∧
        Topology.IsClosedEmbedding (fun s ↦ hyp2EquivHypSpace (fam p s)) ∧
        (∃ c_neg ∈ ({-1, 0, 1} : Set ℝ), Tendsto (geodesicCurv (fam p)) atBot (𝓝 c_neg)) ∧
        (∃ c_pos ∈ ({-1, 0, 1} : Set ℝ), Tendsto (geodesicCurv (fam p)) atTop (𝓝 c_pos)) := by
  obtain ⟨A, a, i, ha, hAv⟩ := exists_lorentzGroup_canonVec_of_ne_zero hv
  let d := lorentzDet A.toLinearEquiv.toLinearMap
  have hd_sq : d = 1 ∨ d = -1 := lorentzDet_sq_cases A
  have hd_ne : d ≠ 0 := by rcases hd_sq with h | h <;> simp [h]
  have hdsq1 : d * d = 1 := by rcases hd_sq with h | h <;> simp [h]
  have hAv' : A v = (d * a) • canonVec i := by
    calc A v = d • (d • A v) := by rw [smul_smul, hdsq1, one_smul]
      _ = d • (a • canonVec i) := by rw [hAv]
      _ = (d * a) • canonVec i := by rw [smul_smul]
  have hsol_ex : ∀ p : ℝ × ℝ, ∃ (ψ : ℝ → ℝ × ℝ × ℝ) (Y : ℝ → Hyp2),
      ψ 0 = canonInitFamily i p ∧
      IsMaximalSolitonODESol a ψ univ ∧
      IsArcLengthCurve Y univ ∧
      (∀ s : ℝ, geodesicCurv Y s = a * (ψ s).2.1) ∧
      (∀ s : ℝ, frameProjCurve Y (canonVec i) s = ψ s) := by
    intro p
    obtain ⟨I, ψ, hψ0, hmax, _⟩ := exists_isMaximalSolitonODESol a (canonInitFamily i p)
    have hmem := canonInitFamily_mem i p
    have hI : I = univ := by
      fin_cases i
      · exact lemma_lb8_global ha hmax (Or.inl (hψ0.symm ▸ invariantSet_zero ▸ hmem))
      · exact lemma_lb8_global ha hmax (Or.inr (hψ0.symm ▸ invariantSet_one ▸ hmem))
      · exact lemma_ld7_global ha hmax (hψ0.symm ▸ invariantSet_two ▸ hmem)
    subst hI
    have hsol := ((isMaximalSolitonODESol_def a ψ univ).mp hmax).1
    obtain ⟨Y, hY_arc, _, hkY, hprojY, _⟩ :=
      prop_p2_exists_curve ha hsol i (hψ0.symm ▸ hmem)
    exact ⟨ψ, Y, hψ0, hmax, hY_arc, fun s ↦ hkY s (mem_univ s), fun s ↦ hprojY s (mem_univ s)⟩
  choose ψ_of Y_of hψ_of_0 hmax_of hY_arc_of hk_Y_of hproj_Y_of using hsol_ex
  let fam : ℝ × ℝ → ℝ → Hyp2 := fun p s ↦ hyperboloidMapLorentz A⁻¹ (Y_of p s)
  have hcomp_of : ∀ p : ℝ × ℝ,
      IsArcLengthCurve (fam p) univ ∧
      (∀ s : ℝ, tangentVec (fam p) s = A⁻¹ (tangentVec (Y_of p) s)) ∧
      (∀ s : ℝ, normalVec (fam p) s = d • A⁻¹ (normalVec (Y_of p) s)) ∧
      (∀ s : ℝ, geodesicCurv (fam p) s = d * geodesicCurv (Y_of p) s) := fun p ↦ by
    have h := (hY_arc_of p).comp_lorentzGroup_gen A⁻¹
    rw [lorentzDet_inv] at h
    exact ⟨h.1, fun s ↦ h.2.1 s (mem_univ s), fun s ↦ h.2.2.1 s (mem_univ s),
      fun s ↦ h.2.2.2 s (mem_univ s)⟩
  have hcurv_v : ∀ p : ℝ × ℝ, ∀ s : ℝ,
      geodesicCurv (fam p) s = TauCeti.lorentzForm (tangentVec (fam p) s) v := fun p s ↦ by
    rw [(hcomp_of p).2.2.2 s, hk_Y_of p s, ← hproj_Y_of p s, frameProjCurve_snd_fst,
      (hcomp_of p).2.1 s]
    have hrhs : TauCeti.lorentzForm (A⁻¹ (tangentVec (Y_of p) s)) v =
        TauCeti.lorentzForm (tangentVec (Y_of p) s) (A v) := by
      rw [← TauCeti.Mostow.LorentzGroup.map_lorentzForm A (A⁻¹ (tangentVec (Y_of p) s)) v,
        TauCeti.Mostow.LorentzGroup.apply_inv_apply]
    rw [hrhs, hAv', map_smul, smul_eq_mul, mul_assoc]
  let scale : ℝ × ℝ × ℝ ≃ₜ ℝ × ℝ × ℝ :=
    { toFun := fun q ↦ (d * a * q.1, d * a * q.2.1, a * q.2.2)
      invFun := fun q ↦ (q.1 / (d * a), q.2.1 / (d * a), q.2.2 / a)
      left_inv := fun q ↦ by ext <;> field_simp [hd_ne, ha.ne']
      right_inv := fun q ↦ by ext <;> field_simp [hd_ne, ha.ne']
      continuous_toFun := (continuous_const.mul continuous_fst).prodMk
        ((continuous_const.mul (continuous_fst.comp continuous_snd)).prodMk
          (continuous_const.mul (continuous_snd.comp continuous_snd)))
      continuous_invFun := (continuous_fst.div_const (d * a)).prodMk
        (((continuous_fst.comp continuous_snd).div_const (d * a)).prodMk
          ((continuous_snd.comp continuous_snd).div_const a)) }
  have hproj_eq : (fun p : ℝ × ℝ ↦ frameProjCurve (fam p) v 0) =
      scale ∘ canonInitFamily i := by
    funext p
    have hcomp := hcomp_of p
    have h1 : (frameProjCurve (fam p) v 0).1 = d * a * (canonInitFamily i p).1 := by
      rw [frameProjCurve_fst]
      change TauCeti.lorentzForm (hyperboloidMapLorentz A⁻¹ (Y_of p 0) : Minkowski3) v = _
      rw [coe_hyperboloidMapLorentz, ← TauCeti.Mostow.LorentzGroup.map_lorentzForm A,
        TauCeti.Mostow.LorentzGroup.apply_inv_apply, hAv', map_smul, smul_eq_mul,
        ← frameProjCurve_fst, hproj_Y_of p 0, hψ_of_0 p]
    have h2 : (frameProjCurve (fam p) v 0).2.1 = d * a * (canonInitFamily i p).2.1 := by
      rw [frameProjCurve_snd_fst, hcomp.2.1 0,
        ← TauCeti.Mostow.LorentzGroup.map_lorentzForm A,
        TauCeti.Mostow.LorentzGroup.apply_inv_apply, hAv', map_smul, smul_eq_mul,
        ← frameProjCurve_snd_fst, hproj_Y_of p 0, hψ_of_0 p]
    have h3 : (frameProjCurve (fam p) v 0).2.2 = a * (canonInitFamily i p).2.2 := by
      rw [frameProjCurve_snd_snd, hcomp.2.2.1 0, map_smul, smul_apply, smul_eq_mul,
        ← TauCeti.Mostow.LorentzGroup.map_lorentzForm A,
        TauCeti.Mostow.LorentzGroup.apply_inv_apply, hAv', map_smul, smul_eq_mul,
        ← frameProjCurve_snd_snd, hproj_Y_of p 0, hψ_of_0 p]
      calc d * (d * a * (canonInitFamily i p).2.2)
          = (d * d) * (a * (canonInitFamily i p).2.2) := by ring
        _ = a * (canonInitFamily i p).2.2 := by rw [hdsq1, one_mul]
    exact Prod.ext h1 (Prod.ext h2 h3)
  have hemb : Topology.IsEmbedding (fun p ↦ frameProjCurve (fam p) v 0) := by
    rw [hproj_eq]
    exact scale.isEmbedding.comp (canonInitFamily_isEmbedding i)
  have hinj_fam : Function.Injective fam := fun p₁ p₂ hp ↦
    hemb.injective (show frameProjCurve (fam p₁) v 0 = frameProjCurve (fam p₂) v 0 by rw [hp])
  refine ⟨fam, hemb, hinj_fam, fun p ↦ ?_⟩
  have hcomp := hcomp_of p
  have harc := hcomp.1
  have hsol : IsCSFSoliton (fam p) univ :=
    (soliton_iff_exists_vec harc).mpr ⟨v, hv, fun s _ ↦ (hcurv_v p s).symm⟩
  have hnonconst : ¬ ∃ c : ℝ, ∀ s : ℝ, geodesicCurv (fam p) s = c := by
    rintro ⟨c, hc⟩
    have htriv : IsTrivialSolitonODESol (ψ_of p) univ :=
      (isTrivialSolitonODESol_def (ψ_of p) univ).mpr ⟨d * c / a, fun s _ ↦ by
        have h1 := hc s
        rw [hcomp.2.2.2 s, hk_Y_of p s] at h1
        have h2 := congrArg (· * d) h1
        have hmul : d * (a * (ψ_of p s).2.1) * d = a * (ψ_of p s).2.1 := by
          calc d * (a * (ψ_of p s).2.1) * d = (d * d) * (a * (ψ_of p s).2.1) := by ring
            _ = a * (ψ_of p s).2.1 := by rw [hdsq1, one_mul]
        rw [hmul, mul_comm c d] at h2
        rw [show (ψ_of p s).2.1 = (d * c) / a from (eq_div_iff ha.ne').mpr (by linarith)]⟩
    have hmem := canonInitFamily_mem i p
    fin_cases i
    · exact not_isTrivialSolitonODESol_of_mem_HC ha (hmax_of p)
        (Or.inl (hψ_of_0 p ▸ invariantSet_zero ▸ hmem)) htriv
    · exact not_isTrivialSolitonODESol_of_mem_HC ha (hmax_of p)
        (Or.inr (hψ_of_0 p ▸ invariantSet_one ▸ hmem)) htriv
    · have h0S : ψ_of p 0 ∈ invariantH ∪ invariantC ∪ invariantS :=
        Or.inr (hψ_of_0 p ▸ invariantSet_two ▸ hmem)
      have hb := canonInitFamily_nontrivial_bounds p
      have hψ0_eq : ψ_of p 0 = canonInitFamily 2 p := hψ_of_0 p
      rw [← hψ0_eq] at hb
      exact not_isTrivial_tau_zero_of_ne ha (hmax_of p) h0S hb.1 hb.2.1 hb.2.2 htriv
  obtain ⟨hce_hyp, hce_man⟩ := closedEmbedding_of_global_soliton harc hsol
  obtain ⟨hlim_neg, hlim_pos⟩ := lemma_coro1_soliton harc hsol
  exact ⟨harc, hsol, hcurv_v p, hnonconst, hce_hyp, hce_man, hlim_neg, hlim_pos⟩

/-- **Theorem `c2t2` (universal global extension and closed embeddedness,
`soliton_v2.tex`, L166–L168, L875–L887)**:
every regular arc-length CSF soliton `X : I → Hyp2` on a nonempty open convex interval `I` extends
to a global arc-length CSF soliton `X_glob : ℝ → Hyp2` agreeing with `X` on `I` (with
`X_glob = X` when `I = univ`), is a closed topological embedding into both `Hyp2` and
`TauCeti.Mostow.HypSpace 1`, and has geodesic curvature converging to constants in `{-1, 0, 1}` at
both ends in both `geodesicCurv` and `TauCeti.Manifold.geodesicCurvature`. -/
theorem theorem_c2t2_universal_global_embedded {X : ℝ → Hyp2} {I : Set ℝ}
    (hX : IsArcLengthCurve X I) (hsol : IsCSFSoliton X I) :
    ∃ X_glob : ℝ → Hyp2,
      IsArcLengthCurve X_glob univ ∧
      IsCSFSoliton X_glob univ ∧
      EqOn X_glob X I ∧
      (I = univ → X_glob = X) ∧
      Topology.IsClosedEmbedding X_glob ∧
      Topology.IsClosedEmbedding (fun s ↦ hyp2EquivHypSpace (X_glob s)) ∧
      (∃ c_neg ∈ ({-1, 0, 1} : Set ℝ), Tendsto (geodesicCurv X_glob) atBot (𝓝 c_neg)) ∧
      (∃ c_pos ∈ ({-1, 0, 1} : Set ℝ), Tendsto (geodesicCurv X_glob) atTop (𝓝 c_pos)) ∧
      (∃ c_neg ∈ ({-1, 0, 1} : Set ℝ),
        Tendsto (fun s ↦ TauCeti.Manifold.geodesicCurvature (I := 𝓡 2)
          (fun r ↦ hyp2EquivHypSpace (X_glob r)) (hypSpaceNormal X_glob) s) atBot (𝓝 c_neg)) ∧
      (∃ c_pos ∈ ({-1, 0, 1} : Set ℝ),
        Tendsto (fun s ↦ TauCeti.Manifold.geodesicCurvature (I := 𝓡 2)
          (fun r ↦ hyp2EquivHypSpace (X_glob r)) (hypSpaceNormal X_glob) s) atTop (𝓝 c_pos)) := by
  obtain ⟨X_glob, _, _, hXg_arc, hXg_sol, _, hEq, hUniv⟩ :=
    exists_global_soliton_extension hX hsol
  obtain ⟨hce_hyp, hce_man⟩ := closedEmbedding_of_global_soliton hXg_arc hXg_sol
  obtain ⟨hlim_neg, hlim_pos⟩ := lemma_coro1_soliton hXg_arc hXg_sol
  obtain ⟨hman_neg, hman_pos⟩ := lemma_coro1_soliton_hypSpace hXg_arc hXg_sol
  exact ⟨X_glob, hXg_arc, hXg_sol, hEq, hUniv, hce_hyp, hce_man,
    hlim_neg, hlim_pos, hman_neg, hman_pos⟩

/-- **Theorem `c2t2` (da Silva & Tenenblat, 2021, `soliton_v2.tex`, L166–L168)**:
combines the 2-parameter non-constant-curvature soliton family for every `v ≠ 0` with universal
global extendability, closed topological embeddedness in `Hyp2` and `TauCeti.Mostow.HypSpace 1`,
and asymptotic geodesic curvature limits in `{-1, 0, 1}` at both ends. -/
theorem theorem_c2t2 :
    (∀ {v : Minkowski3}, v ≠ 0 →
      ∃ fam : ℝ × ℝ → ℝ → Hyp2,
        Topology.IsEmbedding (fun p ↦ frameProjCurve (fam p) v 0) ∧
        Function.Injective fam ∧
        ∀ p : ℝ × ℝ,
          IsArcLengthCurve (fam p) univ ∧
          IsCSFSoliton (fam p) univ ∧
          (∀ s : ℝ, geodesicCurv (fam p) s = TauCeti.lorentzForm (tangentVec (fam p) s) v) ∧
          (¬ ∃ c : ℝ, ∀ s : ℝ, geodesicCurv (fam p) s = c) ∧
          Topology.IsClosedEmbedding (fam p) ∧
          Topology.IsClosedEmbedding (fun s ↦ hyp2EquivHypSpace (fam p s)) ∧
          (∃ c_neg ∈ ({-1, 0, 1} : Set ℝ), Tendsto (geodesicCurv (fam p)) atBot (𝓝 c_neg)) ∧
          (∃ c_pos ∈ ({-1, 0, 1} : Set ℝ), Tendsto (geodesicCurv (fam p)) atTop (𝓝 c_pos))) ∧
    (∀ {X : ℝ → Hyp2} {I : Set ℝ}, IsArcLengthCurve X I → IsCSFSoliton X I →
      ∃ X_glob : ℝ → Hyp2,
        IsArcLengthCurve X_glob univ ∧
        IsCSFSoliton X_glob univ ∧
        EqOn X_glob X I ∧
        (I = univ → X_glob = X) ∧
        Topology.IsClosedEmbedding X_glob ∧
        Topology.IsClosedEmbedding (fun s ↦ hyp2EquivHypSpace (X_glob s)) ∧
        (∃ c_neg ∈ ({-1, 0, 1} : Set ℝ), Tendsto (geodesicCurv X_glob) atBot (𝓝 c_neg)) ∧
        (∃ c_pos ∈ ({-1, 0, 1} : Set ℝ), Tendsto (geodesicCurv X_glob) atTop (𝓝 c_pos)) ∧
        (∃ c_neg ∈ ({-1, 0, 1} : Set ℝ),
          Tendsto (fun s ↦ TauCeti.Manifold.geodesicCurvature (I := 𝓡 2)
            (fun r ↦ hyp2EquivHypSpace (X_glob r)) (hypSpaceNormal X_glob) s)
            atBot (𝓝 c_neg)) ∧
        (∃ c_pos ∈ ({-1, 0, 1} : Set ℝ),
          Tendsto (fun s ↦ TauCeti.Manifold.geodesicCurvature (I := 𝓡 2)
            (fun r ↦ hyp2EquivHypSpace (X_glob r)) (hypSpaceNormal X_glob) s)
            atTop (𝓝 c_pos))) :=
  ⟨fun hv ↦ theorem_c2t2_two_param_family hv,
    fun hX hsol ↦ theorem_c2t2_universal_global_embedded hX hsol⟩

/-! ### 3. Joint Non-Vacuity Witness (Section 4 Figure 7 Soliton) -/

private lemma mkFrame_pair {p : Hyp2} {t : Minkowski3}
    (htt : TauCeti.lorentzForm t t = 1) (hpt : TauCeti.lorentzForm (p : Minkowski3) t = 0)
    (u v : Minkowski3) :
    let n := TauCeti.Hyperboloid.lorentzCross (p : Minkowski3) t
    TauCeti.lorentzForm (u.1 • (p : Minkowski3) + u.2 0 • t + u.2 1 • n)
      (v.1 • (p : Minkowski3) + v.2 0 • t + v.2 1 • n) = TauCeti.lorentzForm u v := by
  intro n
  have hpp := TauCeti.Hyperboloid.lorentzForm_self_eq_neg_one p
  have hnn : TauCeti.lorentzForm n n = 1 := by
    dsimp [n]; rw [TauCeti.Hyperboloid.lorentzForm_lorentzCross_self, hpt, hpp, htt]; ring
  have hpn : TauCeti.lorentzForm (p : Minkowski3) n = 0 :=
    TauCeti.Hyperboloid.lorentzForm_left_lorentzCross _ _
  have htn : TauCeti.lorentzForm t n = 0 := TauCeti.Hyperboloid.lorentzForm_right_lorentzCross _ _
  have htp : TauCeti.lorentzForm t (p : Minkowski3) = 0 := by rw [TauCeti.lorentzForm_comm, hpt]
  have hnp : TauCeti.lorentzForm n (p : Minkowski3) = 0 := by rw [TauCeti.lorentzForm_comm, hpn]
  have hnt : TauCeti.lorentzForm n t = 0 := by rw [TauCeti.lorentzForm_comm, htn]
  rw [lorentzForm_minkowski3 u v, map_add, map_add, map_smul, map_smul, map_smul]
  simp only [add_apply, smul_apply, map_add, map_smul, smul_eq_mul,
    hpp, htt, hnn, hpt, htp, hpn, hnp, htn, hnt]
  ring

private def mkFrameLorentz (p : Hyp2) (t : Minkowski3) (htt : TauCeti.lorentzForm t t = 1)
    (hpt : TauCeti.lorentzForm (p : Minkowski3) t = 0) : TauCeti.Mostow.LorentzGroup 1 where
  toLinearEquiv :=
    { toFun := fun u ↦ u.1 • (p : Minkowski3) + u.2 0 • t +
        u.2 1 • TauCeti.Hyperboloid.lorentzCross (p : Minkowski3) t
      invFun := fun z ↦ mkMinkowski3 (-TauCeti.lorentzForm z (p : Minkowski3))
        (TauCeti.lorentzForm z t)
        (TauCeti.lorentzForm z (TauCeti.Hyperboloid.lorentzCross (p : Minkowski3) t))
      left_inv := fun u ↦ by
        have h0 := mkFrame_pair htt hpt u (mkMinkowski3 1 0 0)
        have h1 := mkFrame_pair htt hpt u (mkMinkowski3 0 1 0)
        have h2 := mkFrame_pair htt hpt u (mkMinkowski3 0 0 1)
        dsimp only at h0 h1 h2; rw [lorentzForm_minkowski3 u] at h0 h1 h2
        simp only [mkMinkowski3_fst, mkMinkowski3_snd_zero, mkMinkowski3_snd_one,
          one_smul, zero_smul, add_zero, zero_add, mul_one, mul_zero] at h0 h1 h2
        exact minkowski3_ext (by simp only [mkMinkowski3_fst]; linarith)
          (by simp only [mkMinkowski3_snd_zero]; linarith)
          (by simp only [mkMinkowski3_snd_one]; linarith)
      right_inv := fun z ↦
        (decompose_lorentz_frame
          (TauCeti.Hyperboloid.lorentzForm_self_eq_neg_one p) htt hpt z).symm
      map_add' := fun u v ↦ by simp only [Prod.fst_add, Prod.snd_add, PiLp.add_apply]; module
      map_smul' := fun c u ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, PiLp.smul_apply, smul_eq_mul,
          RingHom.id_apply]; module }
  map_lorentzForm' u v := mkFrame_pair htt hpt u v
  time_pos' := by
    change 0 < ((1 : ℝ) • (p : Minkowski3) + ((0 : EuclideanSpace ℝ (Fin 2)) 0) • t +
      ((0 : EuclideanSpace ℝ (Fin 2)) 1) •
        TauCeti.Hyperboloid.lorentzCross (p : Minkowski3) t).1
    simpa using (TauCeti.mem_hyperboloid.mp p.2).1

private lemma mkFrameLorentz_apply (p : Hyp2) (t : Minkowski3)
    (htt : TauCeti.lorentzForm t t = 1) (hpt : TauCeti.lorentzForm (p : Minkowski3) t = 0)
    (u : Minkowski3) :
    mkFrameLorentz p t htt hpt u = u.1 • (p : Minkowski3) + u.2 0 • t +
      u.2 1 • TauCeti.Hyperboloid.lorentzCross (p : Minkowski3) t := by rfl

private lemma lorentzDet_mkFrameLorentz (p : Hyp2) (t : Minkowski3)
    (htt : TauCeti.lorentzForm t t = 1) (hpt : TauCeti.lorentzForm (p : Minkowski3) t = 0) :
    lorentzDet (mkFrameLorentz p t htt hpt).toLinearEquiv.toLinearMap = 1 := by
  let n := TauCeti.Hyperboloid.lorentzCross (p : Minkowski3) t
  have hpp := TauCeti.Hyperboloid.lorentzForm_self_eq_neg_one p
  have htr : (toMatrix3 (mkFrameLorentz p t htt hpt).toLinearEquiv.toLinearMap).transpose =
      Matrix.of ![toFin3 (p : Minkowski3), toFin3 t, toFin3 n] := by
    ext i j; rw [Matrix.transpose_apply, toMatrix3_def, Matrix.of_apply, Matrix.of_apply]
    fin_cases i <;> simp [mkFrameLorentz_apply, n]
  rw [lorentzDet_def, ← Matrix.det_transpose, htr, ← lorentzForm_lorentzCross_eq_det]
  change TauCeti.lorentzForm n n = 1; dsimp [n]
  rw [TauCeti.Hyperboloid.lorentzForm_lorentzCross_self, hpt, hpp, htt]; ring

/-- Joint non-vacuity witness instantiating Theorem `c2t1` (`soliton_iff_exists_vec`), Lemma
`coro1`, and Theorem `c2t2` simultaneously on the genuine non-constant-curvature Section 4 Figure 7
soliton (`X(0) = χ(0, 0)`, `T(0) = (0, -1/√2, 1/√2)`, `v = canonVec3 = (0, 0, 1)`). -/
theorem joint_nonvacuity_example :
    ∃ X : ℝ → Hyp2,
      X 0 = hyp2GraphChart 0 0 ∧
      tangentVec X 0 = mkMinkowski3 0 (-(1 / Real.sqrt 2)) (1 / Real.sqrt 2) ∧
      IsArcLengthCurve X univ ∧
      IsCSFSoliton X univ ∧
      (∀ s : ℝ, TauCeti.lorentzForm (tangentVec X s) canonVec3 = geodesicCurv X s) ∧
      geodesicCurv X 0 = 1 / Real.sqrt 2 ∧
      (¬ ∃ c : ℝ, ∀ s : ℝ, geodesicCurv X s = c) ∧
      Topology.IsClosedEmbedding X ∧
      Topology.IsClosedEmbedding (fun s ↦ hyp2EquivHypSpace (X s)) ∧
      (∃ c_neg ∈ ({-1, 0, 1} : Set ℝ), Tendsto (geodesicCurv X) atBot (𝓝 c_neg)) ∧
      (∃ c_pos ∈ ({-1, 0, 1} : Set ℝ), Tendsto (geodesicCurv X) atTop (𝓝 c_pos)) ∧
      (∃ c_neg ∈ ({-1, 0, 1} : Set ℝ),
        Tendsto (fun s ↦ TauCeti.Manifold.geodesicCurvature (I := 𝓡 2)
          (fun r ↦ hyp2EquivHypSpace (X r)) (hypSpaceNormal X) s) atBot (𝓝 c_neg)) ∧
      (∃ c_pos ∈ ({-1, 0, 1} : Set ℝ),
        Tendsto (fun s ↦ TauCeti.Manifold.geodesicCurvature (I := 𝓡 2)
          (fun r ↦ hyp2EquivHypSpace (X r)) (hypSpaceNormal X) s) atTop (𝓝 c_pos)) := by
  have h2sq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2ne : Real.sqrt 2 ≠ 0 := by positivity
  let p₀ : ℝ × ℝ × ℝ := (0, 1 / Real.sqrt 2, -(1 / Real.sqrt 2))
  have hp₀_S : p₀ ∈ invariantS := by
    rw [mem_invariantS_iff]
    dsimp [p₀]
    field_simp [h2ne]
    nlinarith [h2sq]
  obtain ⟨I, ψ, hψ0, hmax, _⟩ := exists_isMaximalSolitonODESol 1 p₀
  have hI : I = univ := lemma_ld7_global zero_lt_one hmax (hψ0.symm ▸ hp₀_S)
  subst hI
  have hsol_ψ := ((isMaximalSolitonODESol_def 1 ψ univ).mp hmax).1
  obtain ⟨Y, hY_arc, _, hkY, hprojY, _⟩ :=
    prop_p2_exists_curve zero_lt_one hsol_ψ 2 (by simpa [hψ0] using hp₀_S)
  let X₀ : Hyp2 := hyp2GraphChart 0 0
  let T₀ : Minkowski3 := mkMinkowski3 0 (-(1 / Real.sqrt 2)) (1 / Real.sqrt 2)
  have hT₀_unit : TauCeti.lorentzForm T₀ T₀ = 1 := by
    dsimp [T₀]; rw [lorentzForm_mkMinkowski3]; field_simp [h2ne]; nlinarith [h2sq]
  have hX₀T₀ : TauCeti.lorentzForm (X₀ : Minkowski3) T₀ = 0 := by
    have hX₀_val : (X₀ : Minkowski3) = mkMinkowski3 1 0 0 := by
      dsimp [X₀]; rw [coe_hyp2GraphChart]; simp
    rw [hX₀_val]; dsimp [T₀]; rw [lorentzForm_mkMinkowski3]; ring
  let AY := mkFrameLorentz (Y 0) (tangentVec Y 0)
    (hY_arc.lorentzForm_tangentVec_self (mem_univ 0))
    (hY_arc.lorentzForm_self_tangentVec (mem_univ 0))
  let AX := mkFrameLorentz X₀ T₀ hT₀_unit hX₀T₀
  let B := AX * AY⁻¹
  have hdetB : lorentzDet B.toLinearEquiv.toLinearMap = 1 := by
    dsimp [B]
    rw [lorentzDet_mul, lorentzDet_inv, lorentzDet_mkFrameLorentz, lorentzDet_mkFrameLorentz,
      mul_one]
  let X : ℝ → Hyp2 := fun s ↦ hyperboloidMapLorentz B (Y s)
  obtain ⟨hX_arc, hTX, _, hkX⟩ := hY_arc.comp_lorentzGroup B hdetB
  have hAY0 : AY (mkMinkowski3 1 0 0) = (Y 0 : Minkowski3) := by simp [AY, mkFrameLorentz_apply]
  have hAY1 : AY (mkMinkowski3 0 1 0) = tangentVec Y 0 := by simp [AY, mkFrameLorentz_apply]
  have hAY2 : AY (mkMinkowski3 0 0 1) = normalVec Y 0 := by
    simp [AY, mkFrameLorentz_apply, normalVec_def]
  have hAX0 : AX (mkMinkowski3 1 0 0) = (X₀ : Minkowski3) := by simp [AX, mkFrameLorentz_apply]
  have hAX1 : AX (mkMinkowski3 0 1 0) = T₀ := by simp [AX, mkFrameLorentz_apply]
  have hN₀ : TauCeti.Hyperboloid.lorentzCross (X₀ : Minkowski3) T₀ =
      mkMinkowski3 0 (-(1 / Real.sqrt 2)) (-(1 / Real.sqrt 2)) := by
    have hX₀_val : (X₀ : Minkowski3) = mkMinkowski3 1 0 0 := by
      dsimp [X₀]; rw [coe_hyp2GraphChart]; simp
    rw [hX₀_val]; dsimp [T₀]; rw [lorentzCross_eq_mkMinkowski3]
    apply minkowski3_ext <;> simp
  have hAX2 : AX (mkMinkowski3 0 0 1) =
      mkMinkowski3 0 (-(1 / Real.sqrt 2)) (-(1 / Real.sqrt 2)) := by
    simp [AX, mkFrameLorentz_apply, hN₀]
  have hB_c3 : B canonVec3 = canonVec3 := by
    have hdec_Y := decompose_vec_along_curve hY_arc (mem_univ 0) canonVec3
    have hproj0 : frameProjCurve Y canonVec3 0 = p₀ := by
      simpa [canonVec_two] using (hprojY 0 (mem_univ 0)).trans hψ0
    rw [hproj0] at hdec_Y
    conv_lhs => rw [hdec_Y]
    rw [← TauCeti.Mostow.LorentzGroup.coe_toContinuousLinearEquiv B]
    simp only [map_add, map_smul, TauCeti.Mostow.LorentzGroup.coe_toContinuousLinearEquiv]
    have hBY : B (Y 0 : Minkowski3) = (X₀ : Minkowski3) := by
      change AX (AY⁻¹ (Y 0 : Minkowski3)) = _
      rw [← hAY0, TauCeti.Mostow.LorentzGroup.inv_apply_apply, hAX0]
    have hBT : B (tangentVec Y 0) = T₀ := by
      change AX (AY⁻¹ (tangentVec Y 0)) = _
      rw [← hAY1, TauCeti.Mostow.LorentzGroup.inv_apply_apply, hAX1]
    have hBN : B (normalVec Y 0) =
        mkMinkowski3 0 (-(1 / Real.sqrt 2)) (-(1 / Real.sqrt 2)) := by
      change AX (AY⁻¹ (normalVec Y 0)) = _
      rw [← hAY2, TauCeti.Mostow.LorentzGroup.inv_apply_apply, hAX2]
    rw [hBY, hBT, hBN]
    have hX₀_val : (X₀ : Minkowski3) = mkMinkowski3 1 0 0 := by
      dsimp [X₀]; rw [coe_hyp2GraphChart]; simp
    rw [hX₀_val]
    dsimp [p₀, T₀]
    rw [canonVec3_def]
    apply minkowski3_ext <;> simp
    field_simp [h2ne]; linarith [h2sq]
  have hX0_eq : X 0 = X₀ := Subtype.ext (by
    dsimp [X]; rw [coe_hyperboloidMapLorentz]
    change AX (AY⁻¹ (Y 0 : Minkowski3)) = _
    rw [← hAY0, TauCeti.Mostow.LorentzGroup.inv_apply_apply, hAX0])
  have hTX0_eq : tangentVec X 0 = T₀ := by
    rw [hTX 0 (mem_univ 0)]
    change AX (AY⁻¹ (tangentVec Y 0)) = _
    rw [← hAY1, TauCeti.Mostow.LorentzGroup.inv_apply_apply, hAX1]
  have hcurv_eq : ∀ s : ℝ, TauCeti.lorentzForm (tangentVec X s) canonVec3 = geodesicCurv X s :=
    fun s ↦ by
      rw [hkX s (mem_univ s), hkY s (mem_univ s), one_mul, hTX s (mem_univ s),
        ← hB_c3, B.map_lorentzForm, ← canonVec_two, ← frameProjCurve_snd_fst,
        hprojY s (mem_univ s)]
  have hX_sol : IsCSFSoliton X univ :=
    (soliton_iff_exists_vec hX_arc).mpr ⟨canonVec3, canonVec_two ▸ canonVec_ne_zero 2,
      fun s _ ↦ hcurv_eq s⟩
  have hfig := section4_fig7_initial_cond
  have hk0_eq : geodesicCurv X 0 = 1 / Real.sqrt 2 := by
    rw [← hcurv_eq 0, hTX0_eq, canonVec3_def]
    dsimp [T₀]
    rw [← hfig.2.1]
    exact hfig.2.2.1
  have hnonconst : ¬ ∃ c : ℝ, ∀ s : ℝ, geodesicCurv X s = c := by
    rintro ⟨c, hc⟩
    have htriv : IsTrivialSolitonODESol ψ univ :=
      (isTrivialSolitonODESol_def ψ univ).mpr ⟨c, fun s _ ↦ by
        have h1 := hc s
        rw [hkX s (mem_univ s), hkY s (mem_univ s), one_mul] at h1
        exact h1⟩
    have hτ0 : (ψ 0).2.1 = 1 / Real.sqrt 2 := by rw [hψ0]
    exact not_isTrivial_tau_zero_of_ne zero_lt_one hmax (Or.inr (hψ0.symm ▸ hp₀_S))
      (by rw [hτ0]; positivity)
      (by rw [hτ0, ← hfig.2.2.1]; exact hfig.2.2.2.1)
      (by rw [hτ0, ← hfig.2.2.1]; exact hfig.2.2.2.2) htriv
  obtain ⟨hce_hyp, hce_man⟩ := closedEmbedding_of_global_soliton hX_arc hX_sol
  obtain ⟨hlim_neg, hlim_pos⟩ := lemma_coro1_soliton hX_arc hX_sol
  obtain ⟨hman_neg, hman_pos⟩ := lemma_coro1_soliton_hypSpace hX_arc hX_sol
  exact ⟨X, hX0_eq, hTX0_eq, hX_arc, hX_sol, hcurv_eq, hk0_eq, hnonconst,
    hce_hyp, hce_man, hlim_neg, hlim_pos, hman_neg, hman_pos⟩

end

end Papers.arxiv_2101_07916

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Penghui Zhang, Zhiqing Han, "Normalized
   ground states for Kirchhoff equations in R3 with a critical nonlinearity", arXiv:2103.07174,
   https://arxiv.org/abs/2103.07174, DOI: https://doi.org/10.1063/5.0067520. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_07174.DilationSymmetry
public import Papers.arxiv_2103_07174.SymmetryReduction

import PaperLib.Analysis.CalculusOfVariations.MountainPass
import PaperLib.Analysis.Variational.Ekeland
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Ekeland Path-Space Minimax, Pohozaev–Palais–Smale Sequence, and Lagrange Rule

Establishes the strict endpoint energy gap below the mountain-pass level $\gamma_c$, the
quantitative Ekeland variational principle on the auxiliary path classes $\widetilde{\Gamma}_c$
and $\widetilde{\Gamma}_{c,r}$ (Proposition 3.4) via partition-of-unity tent
pseudogradients and Pythagorean $L^2$-sphere retraction, the existence of Pohozaev–Palais–Smale
sequences on $S(c)$ and $S_r(c)$ (Proposition 3.5), and the Hilbert-space Lagrange
multiplier rule (Eq. (4.1)).

## Main declarations

* `sInf_setB_le_mountainPassLevel`, `sSup_setA_lt_mountainPassLevel`,
  `auxMountainPassPaths_endpoints_lt_mountainPassLevel`: separating-sphere bound
  $\sup_{A_c} E < \inf_{B_c} E \le \gamma_c$ and endpoint gap along $\widetilde{\Gamma}_c$.
* `pro_3_4`, `radial_pro_3_4`: quantitative Ekeland approximate critical points on
  $S(c) \times \mathbb{R}$ and $S_r(c) \times \mathbb{R}$ (Proposition 3.4).
* `pro_PPS`, `radial_pro_PPS`: Pohozaev–Palais–Smale sequences on $S(c)$ and $S_r(c)$ at level
  $\gamma_c$ (Proposition 3.5).
* `lagrange_multiplier_fderiv`, `lagrange_multiplier_rule`: constrained Lagrange multiplier rule
  $E'(v_n) - \lambda_n \Psi'(v_n) \to 0$ in $H^{-1}$ (Eq. (4.1)).

## Source correspondence

Corresponds to:
* Proposition 3.4 (`pro_3_4`, `radial_pro_3_4`)
* Proposition 3.5 (`pro_PPS`, `radial_pro_PPS`)
* Eq. (4.1) (`lagrange_multiplier_fderiv`, `lagrange_multiplier_rule`)
-/

public section

noncomputable section

namespace Papers.arxiv_2103_07174

open Bornology Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal Topology

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

private lemma productH_ext {z w : ProductH} (hf : z.fst = w.fst) (hs : z.snd = w.snd) :
    z = w := by
  rw [← WithLp.toLp_ofLp 2 z, ← WithLp.toLp_ofLp 2 w]
  exact congrArg (WithLp.toLp 2) (Prod.ext hf hs)

private lemma continuous_toLp_prod {X : Type*} [TopologicalSpace X] {f : X → H1R3} {g : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x ↦ WithLp.toLp 2 (f x, g x)) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ H1R3 ℝ).symm.continuous.comp (hf.prodMk hg)

private lemma continuous_clm_eval {X : Type*} [TopologicalSpace X]
    {L : X → ProductH →L[ℝ] ℝ} {v : X → ProductH} (hL : Continuous L) (hv : Continuous v) :
    Continuous (fun x ↦ L x (v x)) :=
  isBoundedBilinearMap_apply.continuous.comp (hL.prodMk hv)

private lemma continuous_sum_finset {X E : Type*} [TopologicalSpace X] [TopologicalSpace E]
    [AddCommMonoid E] [ContinuousAdd E] (s : Finset (Icc (0 : ℝ) 1))
    {f : Icc (0 : ℝ) 1 → X → E} (hf : ∀ u ∈ s, Continuous (f u)) :
    Continuous (fun x ↦ ∑ u ∈ s, f u x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using continuous_const
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun u hu ↦ hf u (Finset.mem_insert_of_mem hu))

private lemma mul_le_mul_of_eq_zero {t x y : ℝ} (ht : t = 0) : t * x ≤ y * t := by
  rw [ht, zero_mul, mul_zero]

private lemma norm_smul_le_mul_of_eq_zero {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    {t c : ℝ} {x : E} (ht : t = 0) : ‖t • x‖ ≤ c * t := by
  rw [ht, zero_smul, norm_zero, mul_zero]

/-! ### Endpoint gap below $\gamma_c$ -/

section EndpointGap

private lemma exists_mem_setB_on_path {a b p c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hp14 : 14 / 3 ≤ p) (hp6 : p < 6) (hc : 0 < c)
    {h : C(Icc (0 : ℝ) 1, H1R3)} (hh : h ∈ mountainPassPaths a b p c (barrierK a b p c)) :
    ∃ t : Icc (0 : ℝ) 1, h t ∈ setB c (barrierK a b p c) := by
  set K := barrierK a b p c
  have hK_pos := barrierK_pos (b := b) (c := c) ha hp14
  rw [mountainPassPaths_def] at hh
  let t₀ : Icc (0 : ℝ) 1 := ⟨0, by norm_num, by norm_num⟩
  let t₁ : Icc (0 : ℝ) 1 := ⟨1, by norm_num, by norm_num⟩
  have hg0 : gradNormSq (h t₀) ≤ 2 * K :=
    (mem_setA_iff.mp hh.2.1).2.trans (by linarith only [hK_pos])
  have h1_sub := mem_sublevelSet_iff.mp hh.2.2
  have hg1 : 2 * K ≤ gradNormSq (h t₁) := by
    by_contra hlt
    have hpos := ((barrierK_spec ha hb hp14 hp6 hc).1 (h t₁) h1_sub.1 (not_le.mp hlt).le).2
    linarith only [hpos, h1_sub.2]
  have hcont : Continuous (fun t : Icc (0 : ℝ) 1 ↦ gradNormSq (h t)) :=
    continuous_gradNormSq.comp h.continuous
  obtain ⟨t, _, ht⟩ := isPreconnected_univ.intermediate_value (mem_univ t₀) (mem_univ t₁)
    hcont.continuousOn ⟨hg0, hg1⟩
  exact ⟨t, mem_setB_iff.mpr ⟨hh.1 t, ht⟩⟩

/-- Every mountain-pass path crosses $B_c$, so $\inf_{B_c} E \le \gamma_c$. -/
theorem sInf_setB_le_mountainPassLevel {a b p c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hp14 : 14 / 3 ≤ p) (hp6 : p < 6) (hc : 0 < c) :
    sInf (kirchhoffEnergy a b p '' setB c (barrierK a b p c)) ≤
      mountainPassLevel a b p c (barrierK a b p c) := by
  have hp2 : 2 ≤ p := by linarith only [hp14]
  have hK_pos := barrierK_pos (b := b) (c := c) ha hp14
  have hbddB := (barrierK_spec ha hb hp14 hp6 hc).2.2.2.1
  rw [mountainPassLevel_def]
  refine le_csInf (Set.Nonempty.image _ (nonempty_mountainPassPaths ha hb hp14 hp6 hc hK_pos)) ?_
  rintro _ ⟨h, hh, rfl⟩
  obtain ⟨t, ht⟩ := exists_mem_setB_on_path ha hb hp14 hp6 hc hh
  exact (csInf_le hbddB ⟨h t, ht, rfl⟩).trans
    (le_csSup (bddAbove_range_energy_path hp2 hp6.le h) ⟨t, rfl⟩)

/-- Strict mountain-pass barrier gap $\sup_{A_c} E < \gamma_c$. -/
theorem sSup_setA_lt_mountainPassLevel {a b p c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hp14 : 14 / 3 ≤ p) (hp6 : p < 6) (hc : 0 < c) :
    sSup (kirchhoffEnergy a b p '' setA c (barrierK a b p c)) <
      mountainPassLevel a b p c (barrierK a b p c) :=
  (barrierK_spec ha hb hp14 hp6 hc).2.2.2.2.2.trans_le
    (sInf_setB_le_mountainPassLevel ha hb hp14 hp6 hc)

/-- Strict endpoint energy gap below $\gamma_c$ along every auxiliary mountain-pass path
$h \in \widetilde{\Gamma}_c$. -/
theorem auxMountainPassPaths_endpoints_lt_mountainPassLevel {a b p c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hp14 : 14 / 3 ≤ p) (hp6 : p < 6) (hc : 0 < c)
    {h : C(Icc (0 : ℝ) 1, ProductH)}
    (hh : h ∈ auxMountainPassPaths a b p c (barrierK a b p c)) :
    auxiliaryFunctionalI a b p (h ⟨0, by norm_num, by norm_num⟩) ≤
      sSup (kirchhoffEnergy a b p '' setA c (barrierK a b p c)) ∧
    auxiliaryFunctionalI a b p (h ⟨0, by norm_num, by norm_num⟩) <
      mountainPassLevel a b p c (barrierK a b p c) ∧
    auxiliaryFunctionalI a b p (h ⟨1, by norm_num, by norm_num⟩) ≤ 0 ∧
    auxiliaryFunctionalI a b p (h ⟨1, by norm_num, by norm_num⟩) <
      mountainPassLevel a b p c (barrierK a b p c) := by
  have hp0 : p ≠ 0 := by linarith only [hp14]
  have hspec := barrierK_spec ha hb hp14 hp6 hc
  have hgap := sSup_setA_lt_mountainPassLevel ha hb hp14 hp6 hc
  rw [auxMountainPassPaths_def] at hh
  let t₀ : Icc (0 : ℝ) 1 := ⟨0, by norm_num, by norm_num⟩
  let t₁ : Icc (0 : ℝ) 1 := ⟨1, by norm_num, by norm_num⟩
  have hI0 : auxiliaryFunctionalI a b p (h t₀) = kirchhoffEnergy a b p (h t₀).fst := by
    rw [auxiliaryFunctionalI_eq_kirchhoffEnergy_fiberMap a b hp0, hh.2.2.1, fiberMap_zero_s]
  have hI1 : auxiliaryFunctionalI a b p (h t₁) = kirchhoffEnergy a b p (h t₁).fst := by
    rw [auxiliaryFunctionalI_eq_kirchhoffEnergy_fiberMap a b hp0, hh.2.2.2.2, fiberMap_zero_s]
  have h0_le : auxiliaryFunctionalI a b p (h t₀) ≤
      sSup (kirchhoffEnergy a b p '' setA c (barrierK a b p c)) := by
    rw [hI0]; exact le_csSup hspec.2.2.1 ⟨(h t₀).fst, hh.2.1, rfl⟩
  have h1_le : auxiliaryFunctionalI a b p (h t₁) ≤ 0 := by
    rw [hI1]; exact (mem_sublevelSet_iff.mp hh.2.2.2.1).2
  exact ⟨h0_le, h0_le.trans_lt hgap, h1_le, h1_le.trans_lt (hspec.2.2.2.2.1.trans hgap)⟩

private lemma boundary_le_sSup_setA {a b p c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hp14 : 14 / 3 ≤ p) (hp6 : p < 6) (hc : 0 < c)
    {h : C(Icc (0 : ℝ) 1, ProductH)}
    (hh : h ∈ auxMountainPassPaths a b p c (barrierK a b p c))
    {τ : Icc (0 : ℝ) 1} (hτ : τ ∈ TauCeti.mountainPassBoundary) :
    auxiliaryFunctionalI a b p (h τ) ≤
      sSup (kirchhoffEnergy a b p '' setA c (barrierK a b p c)) := by
  have hend := auxMountainPassPaths_endpoints_lt_mountainPassLevel ha hb hp14 hp6 hc hh
  have hpos := (barrierK_spec ha hb hp14 hp6 hc).2.2.2.2.1
  rcases TauCeti.mem_mountainPassBoundary_iff.mp hτ with h0 | h1
  · have hteq : τ = ⟨0, by norm_num, by norm_num⟩ := Subtype.ext h0
    rw [hteq]; exact hend.1
  · have hteq : τ = ⟨1, by norm_num, by norm_num⟩ := Subtype.ext h1
    rw [hteq]; exact hend.2.2.1.trans hpos.le

end EndpointGap

/-! ### Quantitative Ekeland principle on $\widetilde{\Gamma}_c$ and $\widetilde{\Gamma}_{c,r}$ -/

section EkelandMinimax

private def subAuxMountainPassPaths (a b p c K : ℝ) (W : ClosedSubmodule ℝ H1R3) :
    Set C(Icc (0 : ℝ) 1, ProductH) :=
  {h ∈ auxMountainPassPaths a b p c K | ∀ t, (h t).fst ∈ W}

private lemma isClosed_subAuxMountainPassPaths {a b p c K : ℝ} (hp2 : 2 ≤ p) (hp6 : p ≤ 6)
    (W : ClosedSubmodule ℝ H1R3) : IsClosed (subAuxMountainPassPaths a b p c K W) := by
  have hcFst (t : Icc (0 : ℝ) 1) : Continuous (fun h : C(Icc (0 : ℝ) 1, ProductH) ↦ (h t).fst) :=
    (WithLp.fstL 2 ℝ H1R3 ℝ).continuous.comp (continuous_eval_const t)
  have hcSnd (t : Icc (0 : ℝ) 1) : Continuous (fun h : C(Icc (0 : ℝ) 1, ProductH) ↦ (h t).snd) :=
    (WithLp.sndL 2 ℝ H1R3 ℝ).continuous.comp (continuous_eval_const t)
  have hsub_closed : IsClosed (sublevelSet a b p c 0) := by
    rw [sublevelSet_def]
    exact (isClosed_massSphereS c).inter
      (isClosed_le (continuous_kirchhoffEnergy hp2 hp6) continuous_const)
  have heq : subAuxMountainPassPaths a b p c K W =
      ((⋂ t : Icc (0 : ℝ) 1, {h | (h t).fst ∈ massSphereS c}) ∩
        ({h | (h ⟨0, by norm_num, by norm_num⟩).fst ∈ setA c K} ∩
          ({h | (h ⟨0, by norm_num, by norm_num⟩).snd = 0} ∩
            ({h | (h ⟨1, by norm_num, by norm_num⟩).fst ∈ sublevelSet a b p c 0} ∩
              {h | (h ⟨1, by norm_num, by norm_num⟩).snd = 0})))) ∩
      (⋂ t : Icc (0 : ℝ) 1, {h | (h t).fst ∈ (W : Set H1R3)}) := by
    ext h
    simp only [subAuxMountainPassPaths, auxMountainPassPaths_def, Set.mem_ofPred,
      mem_inter_iff, mem_iInter, SetLike.mem_coe]
  rw [heq]
  exact ((isClosed_iInter fun t ↦ (isClosed_massSphereS c).preimage (hcFst t)).inter
    (((isClosed_setA c K).preimage (hcFst _)).inter
      ((isClosed_eq (hcSnd _) continuous_const).inter
        ((hsub_closed.preimage (hcFst _)).inter (isClosed_eq (hcSnd _) continuous_const))))).inter
    (isClosed_iInter fun t ↦ W.isClosed.preimage (hcFst t))

private def projAuxTangent (c : ℝ) (u : H1R3) (v : ProductH) : ProductH :=
  WithLp.toLp 2
    (v.fst - (⟪TauCeti.W1p.value u.1, TauCeti.W1p.value v.fst.1⟫_ℝ / c ^ 2) • u, v.snd)

private lemma projAuxTangent_mem {c : ℝ} (hc : 0 < c) {u : H1R3} (hu : u ∈ massSphereS c)
    (v : ProductH) : projAuxTangent c u v ∈ auxTangentSpace u := by
  rw [mem_auxTangentSpace_iff, mem_tangentSpace_iff]
  change ⟪TauCeti.W1p.value u.1,
    TauCeti.W1p.value
      (v.fst - (⟪TauCeti.W1p.value u.1, TauCeti.W1p.value v.fst.1⟫_ℝ / c ^ 2) • u).1⟫_ℝ = 0
  rw [Submodule.coe_sub, TauCeti.W1p.value_sub, inner_sub_right, Submodule.coe_smul,
    TauCeti.W1p.value_smul, inner_smul_right, real_inner_self_eq_norm_sq, ← l2NormSq_def,
    mem_massSphereS_iff_l2NormSq.mp hu, div_mul_cancel₀ _ (pow_ne_zero 2 hc.ne'), sub_self]

private lemma projAuxTangent_fst_mem (c : ℝ) {W : ClosedSubmodule ℝ H1R3} {u : H1R3} (hu : u ∈ W)
    {v : ProductH} (hv : v.fst ∈ W) : (projAuxTangent c u v).fst ∈ W := by
  change v.fst - _ • u ∈ W.toSubmodule
  exact W.toSubmodule.sub_mem hv (W.toSubmodule.smul_mem _ hu)

private lemma projAuxTangent_eq_self (c : ℝ) {u : H1R3} {v : ProductH}
    (hv : v ∈ auxTangentSpace u) : projAuxTangent c u v = v := by
  have h0 : ⟪TauCeti.W1p.value u.1, TauCeti.W1p.value v.fst.1⟫_ℝ = 0 :=
    mem_tangentSpace_iff.mp (mem_auxTangentSpace_iff.mp hv)
  rw [projAuxTangent, h0, zero_div, zero_smul, sub_zero]
  exact WithLp.toLp_ofLp 2 v

private lemma continuous_projAuxTangent (c : ℝ) (h₀ : C(Icc (0 : ℝ) 1, ProductH)) (v : ProductH) :
    Continuous (fun τ : Icc (0 : ℝ) 1 ↦ projAuxTangent c (h₀ τ).fst v) := by
  have hu : Continuous (fun τ : Icc (0 : ℝ) 1 ↦ (h₀ τ).fst) :=
    (WithLp.fstL 2 ℝ H1R3 ℝ).continuous.comp h₀.continuous
  have hinn0 : Continuous (fun τ : Icc (0 : ℝ) 1 ↦
      ⟪TauCeti.W1p.value (h₀ τ).fst.1, TauCeti.W1p.value v.fst.1⟫_ℝ) := by
    have heq : (fun τ : Icc (0 : ℝ) 1 ↦
        ⟪TauCeti.W1p.value (h₀ τ).fst.1, TauCeti.W1p.value v.fst.1⟫_ℝ) =
        fun τ ↦ ⟪TauCeti.W1p.value v.fst.1, TauCeti.W1p.value (h₀ τ).fst.1⟫_ℝ :=
      funext fun _ ↦ real_inner_comm _ _
    rw [heq]; exact (continuous_inner_value v.fst).comp hu
  exact continuous_toLp_prod
    ((continuous_const (y := v.fst)).sub ((hinn0.div_const (c ^ 2)).smul hu))
    (continuous_const (y := v.snd))

private lemma exists_unit_sub_lt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℝ) (T : Submodule ℝ E) (m : ℝ) {z : E} (hz_T : z ∈ T)
    (hz_lt : m * ‖z‖ < |L z|) :
    ∃ v ∈ T, ‖v‖ ≤ 1 ∧ L v < -m := by
  have hz_ne : z ≠ 0 := by
    rintro rfl; simp only [norm_zero, mul_zero, map_zero, abs_zero, lt_self_iff_false] at hz_lt
  have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
  let sgn : ℝ := if 0 ≤ L z then -‖z‖⁻¹ else ‖z‖⁻¹
  refine ⟨sgn • z, T.smul_mem sgn hz_T, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs]
    have habs : |sgn| = ‖z‖⁻¹ := by
      dsimp only [sgn]; split_ifs <;> simp only [abs_neg, abs_of_pos (inv_pos.mpr hnorm_pos)]
    rw [habs, inv_mul_cancel₀ hnorm_pos.ne']
  · rw [L.map_smul, smul_eq_mul]
    dsimp only [sgn]
    split_ifs with hnn
    · rw [abs_of_nonneg hnn] at hz_lt
      have hdiv : m < ‖z‖⁻¹ * L z := by rwa [← div_eq_inv_mul, lt_div_iff₀ hnorm_pos]
      linarith only [hdiv]
    · push Not at hnn
      rw [abs_of_neg hnn] at hz_lt
      have hdiv : m < ‖z‖⁻¹ * (-L z) := by rwa [← div_eq_inv_mul, lt_div_iff₀ hnorm_pos]
      linarith only [hdiv]

private lemma exists_abstract_tent_pseudogradient {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {δ : ℝ} (hδ : 0 < δ)
    {L : Icc (0 : ℝ) 1 → E →L[ℝ] ℝ} (hL_cont : Continuous L)
    {T_sub : Icc (0 : ℝ) 1 → Submodule ℝ E}
    {P_map : Icc (0 : ℝ) 1 → E → E} (hP_cont : ∀ w, Continuous (fun τ ↦ P_map τ w))
    (hP_self : ∀ τ v, v ∈ T_sub τ → P_map τ v = v)
    {A : Set (Icc (0 : ℝ) 1)} (hA : IsCompact A)
    (hdisj : Disjoint A TauCeti.mountainPassBoundary)
    (hP_mem : ∀ u ∈ A, ∀ τ v, v ∈ T_sub u → P_map τ v ∈ T_sub τ)
    (hgrad : ∀ τ ∈ A, ∃ z ∈ T_sub τ, (2 * δ) * ‖z‖ < |L τ z|) :
    ∃ Z : C(Icc (0 : ℝ) 1, E),
      (∀ τ ∈ TauCeti.mountainPassBoundary, Z τ = 0) ∧
      (∀ τ, Z τ ∈ T_sub τ) ∧
      (∀ τ, ‖Z τ‖ ≤ 9 / 8) ∧
      (∀ τ, L τ (Z τ) ≤ 0) ∧
      (∀ τ ∈ A, L τ (Z τ) ≤ -(7 / 4) * δ) := by
  classical
  have hlocal (u : Icc (0 : ℝ) 1) : ∃ (v : E) (r : ℝ), 0 < r ∧
      (u ∈ A → v ∈ T_sub u ∧
        Metric.ball u r ⊆ TauCeti.mountainPassBoundaryᶜ ∧
        ∀ τ ∈ Metric.ball u r, ‖P_map τ v‖ ≤ 9 / 8 ∧
          L τ (P_map τ v) < -(7 / 4) * δ) := by
    by_cases hu : u ∈ A
    · obtain ⟨z, hz_T, hz_lt⟩ := hgrad u hu
      obtain ⟨v, hv_T, hv_norm, hv_lt⟩ := exists_unit_sub_lt (L u) (T_sub u) (2 * δ) hz_T hz_lt
      obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ :=
        Metric.isOpen_iff.mp TauCeti.isClosed_mountainPassBoundary.isOpen_compl u
          (Disjoint.subset_compl_right hdisj hu)
      have hV_self : P_map u v = v := hP_self u v hv_T
      have hopen_norm : IsOpen {τ : Icc (0 : ℝ) 1 | ‖P_map τ v‖ < 9 / 8} :=
        isOpen_lt (hP_cont v).norm continuous_const
      obtain ⟨r₂, hr₂_pos, hr₂_lt⟩ := Metric.isOpen_iff.mp hopen_norm u
        (by change ‖P_map u v‖ < 9 / 8; rw [hV_self]; linarith only [hv_norm])
      have hopen_der : IsOpen {τ : Icc (0 : ℝ) 1 | L τ (P_map τ v) < -(7 / 4) * δ} :=
        isOpen_lt (isBoundedBilinearMap_apply.continuous.comp (hL_cont.prodMk (hP_cont v)))
          continuous_const
      obtain ⟨r₃, hr₃_pos, hr₃_lt⟩ := Metric.isOpen_iff.mp hopen_der u
        (by change L u (P_map u v) < -(7 / 4) * δ; rw [hV_self]; linarith only [hv_lt, hδ])
      refine ⟨v, min (min r₁ r₂) r₃, lt_min (lt_min hr₁_pos hr₂_pos) hr₃_pos, fun _ ↦
        ⟨hv_T, (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _))).trans hr₁_sub,
          fun τ hτ ↦ ⟨(hr₂_lt (Metric.ball_subset_ball ((min_le_left _ _).trans
            (min_le_right _ _)) hτ)).le,
            hr₃_lt (Metric.ball_subset_ball (min_le_right _ _) hτ)⟩⟩⟩
    · exact ⟨0, 1, one_pos, fun h ↦ (hu h).elim⟩
  let v : Icc (0 : ℝ) 1 → E := fun u ↦ (hlocal u).choose
  let r : Icc (0 : ℝ) 1 → ℝ := fun u ↦ (hlocal u).choose_spec.choose
  have hr_pos : ∀ u, 0 < r u := fun u ↦ (hlocal u).choose_spec.choose_spec.1
  have hball : ∀ u, u ∈ A → v u ∈ T_sub u ∧
      Metric.ball u (r u) ⊆ TauCeti.mountainPassBoundaryᶜ ∧
      ∀ τ ∈ Metric.ball u (r u), ‖P_map τ (v u)‖ ≤ 9 / 8 ∧ L τ (P_map τ (v u)) < -(7 / 4) * δ :=
    fun u ↦ (hlocal u).choose_spec.choose_spec.2
  obtain ⟨b_set, hbA, hb_fin, hA_sub⟩ := hA.elim_finite_subcover_image
    (fun _ _ ↦ Metric.isOpen_ball)
    fun u hu ↦ mem_biUnion hu (Metric.mem_ball_self (half_pos (hr_pos u)))
  let s : Finset (Icc (0 : ℝ) 1) := hb_fin.toFinset
  have hs_mem : ∀ u, u ∈ s ↔ u ∈ b_set := fun _ ↦ hb_fin.mem_toFinset
  let S : Icc (0 : ℝ) 1 → ℝ := fun τ ↦ ∑ u ∈ s, TauCeti.tentFunction u (r u) τ
  have hS_cont : Continuous S := continuous_sum_finset s fun u _ ↦ (TauCeti.tentFunction u (r u)).2
  have hS_nn (τ : Icc (0 : ℝ) 1) : 0 ≤ S τ :=
    Finset.sum_nonneg fun u _ ↦ TauCeti.tentFunction_nonneg u (r u) τ
  let D : Icc (0 : ℝ) 1 → ℝ := fun τ ↦ max (1 / 2 : ℝ) (S τ)
  have hD_pos (τ : Icc (0 : ℝ) 1) : 0 < D τ :=
    lt_of_lt_of_le (by norm_num) (le_max_left (1 / 2 : ℝ) (S τ))
  have hnum_cont : Continuous (fun τ : Icc (0 : ℝ) 1 ↦
      ∑ u ∈ s, TauCeti.tentFunction u (r u) τ • P_map τ (v u)) :=
    continuous_sum_finset s fun u _ ↦ (TauCeti.tentFunction u (r u)).2.smul (hP_cont (v u))
  have hD_cont : Continuous D := (continuous_const (y := (1 / 2 : ℝ))).max hS_cont
  let Z : C(Icc (0 : ℝ) 1, E) := ⟨fun τ ↦
    (D τ)⁻¹ • ∑ u ∈ s, TauCeti.tentFunction u (r u) τ • P_map τ (v u),
    (hD_cont.inv₀ fun τ ↦ (hD_pos τ).ne').smul hnum_cont⟩
  have hZ_apply (τ : Icc (0 : ℝ) 1) :
      Z τ = (D τ)⁻¹ • ∑ u ∈ s, TauCeti.tentFunction u (r u) τ • P_map τ (v u) := rfl
  have hGZ (τ : Icc (0 : ℝ) 1) : L τ (Z τ) ≤ (-(7 / 4) * δ) * ((D τ)⁻¹ * S τ) := by
    rw [hZ_apply τ, (L τ).map_smul, map_sum, smul_eq_mul]
    have hsum : ∑ u ∈ s, L τ (TauCeti.tentFunction u (r u) τ • P_map τ (v u)) ≤
        (-(7 / 4) * δ) * S τ := by
      dsimp only [S]; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun u hu ↦ ?_
      rw [(L τ).map_smul, smul_eq_mul]
      have huA : u ∈ A := hbA ((hs_mem u).mp hu)
      by_cases hdist : dist τ u < r u
      · have hlt := ((hball u huA).2.2 τ (Metric.mem_ball.mpr hdist)).2
        have htnn := TauCeti.tentFunction_nonneg u (r u) τ
        exact (mul_le_mul_of_nonneg_left hlt.le htnn).trans_eq (mul_comm _ _)
      · exact mul_le_mul_of_eq_zero
          (TauCeti.tentFunction_eq_zero_of_le_dist (hr_pos u) (not_lt.mp hdist))
    exact (mul_le_mul_of_nonneg_left hsum (inv_pos.mpr (hD_pos τ)).le).trans_eq
      (by rw [← mul_assoc, mul_comm (D τ)⁻¹, mul_assoc])
  refine ⟨Z, ?_, ?_, ?_, ?_, ?_⟩
  · intro τ hτ
    rw [hZ_apply τ]
    have hsum0 : ∑ u ∈ s, TauCeti.tentFunction u (r u) τ • P_map τ (v u) = 0 :=
      Finset.sum_eq_zero fun u hu ↦ by
        have huA : u ∈ A := hbA ((hs_mem u).mp hu)
        have hnb : τ ∉ Metric.ball u (r u) := fun hm ↦ (hball u huA).2.1 hm hτ
        exact smul_eq_zero_of_left
          (TauCeti.tentFunction_eq_zero_of_le_dist (hr_pos u)
            (not_lt.mp (Metric.mem_ball.not.mp hnb))) _
    rw [hsum0, smul_zero]
  · intro τ
    rw [hZ_apply τ]
    exact (T_sub τ).smul_mem (D τ)⁻¹ (Submodule.sum_mem _ fun u hu ↦
      (T_sub τ).smul_mem _ (hP_mem u (hbA ((hs_mem u).mp hu)) τ (v u)
        (hball u (hbA ((hs_mem u).mp hu))).1))
  · intro τ
    have hinv_pos : 0 < (D τ)⁻¹ := inv_pos.mpr (hD_pos τ)
    rw [hZ_apply τ, norm_smul, Real.norm_eq_abs, abs_of_pos hinv_pos]
    have hsum_norm : ‖∑ u ∈ s, TauCeti.tentFunction u (r u) τ • P_map τ (v u)‖ ≤
        (9 / 8) * S τ := by
      dsimp only [S]; rw [Finset.mul_sum]
      refine (norm_sum_le s _).trans (Finset.sum_le_sum fun u hu ↦ ?_)
      have huA : u ∈ A := hbA ((hs_mem u).mp hu)
      by_cases hdist : dist τ u < r u
      · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (TauCeti.tentFunction_nonneg u (r u) τ),
          mul_comm (9 / 8)]
        exact mul_le_mul_of_nonneg_left
          ((hball u huA).2.2 τ (Metric.mem_ball.mpr hdist)).1
          (TauCeti.tentFunction_nonneg u (r u) τ)
      · exact norm_smul_le_mul_of_eq_zero
          (TauCeti.tentFunction_eq_zero_of_le_dist (hr_pos u) (not_lt.mp hdist))
    have hSD : S τ ≤ D τ := le_max_right (1 / 2) (S τ)
    calc (D τ)⁻¹ * ‖∑ u ∈ s, TauCeti.tentFunction u (r u) τ • P_map τ (v u)‖
        ≤ (D τ)⁻¹ * ((9 / 8) * D τ) :=
          mul_le_mul_of_nonneg_left (hsum_norm.trans (by linarith only [hSD])) hinv_pos.le
      _ = 9 / 8 := by rw [← mul_assoc, mul_comm (D τ)⁻¹, mul_assoc,
          inv_mul_cancel₀ (hD_pos τ).ne', mul_one]
  · intro τ
    have hprod_nn : 0 ≤ (D τ)⁻¹ * S τ := mul_nonneg (inv_pos.mpr (hD_pos τ)).le (hS_nn τ)
    exact (hGZ τ).trans (mul_nonpos_of_nonpos_of_nonneg (by linarith only [hδ]) hprod_nn)
  · intro τ hτ
    obtain ⟨u₀, hu₀_mem⟩ := mem_iUnion.mp (hA_sub hτ)
    obtain ⟨hu₀_b, hu₀_ball⟩ := mem_iUnion.mp hu₀_mem
    have hhalf : 1 / 2 ≤ S τ :=
      (TauCeti.one_half_le_tentFunction_of_dist_lt (hr_pos u₀)
        (Metric.mem_ball.mp hu₀_ball)).trans
        (Finset.single_le_sum (fun u _ ↦ TauCeti.tentFunction_nonneg u (r u) τ)
          ((hs_mem u₀).mpr hu₀_b))
    have hcancel : (D τ)⁻¹ * S τ = 1 := by
      dsimp only [D]; rw [max_eq_right hhalf]
      exact inv_mul_cancel₀ (by linarith only [hhalf])
    simpa only [hcancel, mul_one] using hGZ τ

private def auxTangentInterSubmodule (u : H1R3) (W : ClosedSubmodule ℝ H1R3) :
    Submodule ℝ ProductH :=
  auxTangentSpace u ⊓ W.toSubmodule.comap (WithLp.fstL 2 ℝ H1R3 ℝ).toLinearMap

private lemma mem_auxTangentInterSubmodule_iff {u : H1R3} {W : ClosedSubmodule ℝ H1R3}
    {z : ProductH} :
    z ∈ auxTangentInterSubmodule u W ↔ z ∈ auxTangentSpace u ∧ z.fst ∈ W :=
  Iff.rfl

private lemma exists_tangent_tent_pseudogradient {a b p c δ : ℝ} (hp2 : 2 < p) (hp6 : p ≤ 6)
    (hc : 0 < c) (hδ : 0 < δ) {W : ClosedSubmodule ℝ H1R3}
    {h₀ : C(Icc (0 : ℝ) 1, ProductH)}
    (hh₀_sph : ∀ τ, (h₀ τ).fst ∈ massSphereS c) (hh₀_W : ∀ τ, (h₀ τ).fst ∈ W)
    {A : Set (Icc (0 : ℝ) 1)} (hA : IsCompact A)
    (hdisj : Disjoint A TauCeti.mountainPassBoundary)
    (hgrad : ∀ τ ∈ A, ∃ z ∈ auxTangentSpace (h₀ τ).fst, z.fst ∈ W ∧
      (2 * δ) * ‖z‖ < |auxiliaryFunctionalIDeriv a b p (h₀ τ) z|) :
    ∃ Z : C(Icc (0 : ℝ) 1, ProductH),
      (∀ τ ∈ TauCeti.mountainPassBoundary, Z τ = 0) ∧
      (∀ τ, Z τ ∈ auxTangentSpace (h₀ τ).fst ∧ (Z τ).fst ∈ W) ∧
      (∀ τ, ‖Z τ‖ ≤ 9 / 8) ∧
      (∀ τ, auxiliaryFunctionalIDeriv a b p (h₀ τ) (Z τ) ≤ 0) ∧
      (∀ τ ∈ A, auxiliaryFunctionalIDeriv a b p (h₀ τ) (Z τ) ≤ -(7 / 4) * δ) := by
  have hdf_cont : Continuous (auxiliaryFunctionalIDeriv a b p) := by
    rw [show auxiliaryFunctionalIDeriv a b p = fderiv ℝ (auxiliaryFunctionalI a b p) from
      funext fun z ↦ (hasFDerivAt_auxiliaryFunctionalI hp2 hp6 a b z).fderiv.symm]
    exact (contDiff_auxiliaryFunctionalI hp2 hp6 a b).continuous_fderiv one_ne_zero
  exact exists_abstract_tent_pseudogradient hδ (hdf_cont.comp h₀.continuous)
    (T_sub := fun τ ↦ auxTangentInterSubmodule (h₀ τ).fst W)
    (P_map := fun τ w ↦ projAuxTangent c (h₀ τ).fst w)
    (fun w ↦ continuous_projAuxTangent c h₀ w)
    (fun τ v hv ↦ projAuxTangent_eq_self c hv.1)
    hA hdisj
    (fun u _ τ v hv ↦ ⟨projAuxTangent_mem hc (hh₀_sph τ) v,
      projAuxTangent_fst_mem c (hh₀_W τ) hv.2⟩)
    (fun τ hτ ↦ by
      obtain ⟨z, hz1, hz2, hz3⟩ := hgrad τ hτ
      exact ⟨z, ⟨hz1, hz2⟩, hz3⟩)

private lemma sq_div_sqrt_mul_self {c A : ℝ} (hA : 0 < A) : (c / √A) ^ 2 * A = c ^ 2 := by
  rw [div_pow, Real.sq_sqrt hA.le, div_mul_cancel₀ _ hA.ne']

private def retractScale (c t : ℝ) (z₁ : H1R3) : ℝ :=
  c / √(c ^ 2 + t ^ 2 * l2NormSq z₁)

private lemma retractScale_sq_mul {c : ℝ} (hc : 0 < c) (t : ℝ) (z₁ : H1R3) :
    (retractScale c t z₁) ^ 2 * (c ^ 2 + t ^ 2 * l2NormSq z₁) = c ^ 2 :=
  sq_div_sqrt_mul_self (add_pos_of_pos_of_nonneg (sq_pos_of_pos hc)
    (mul_nonneg (sq_nonneg t) (l2NormSq_nonneg z₁)))

private def retractSlope (c t : ℝ) (z₁ : H1R3) : ℝ :=
  -(t * l2NormSq z₁) /
    (√(c ^ 2 + t ^ 2 * l2NormSq z₁) * (√(c ^ 2 + t ^ 2 * l2NormSq z₁) + c))

private def retractDir (c : ℝ) (h₀ Z : C(Icc (0 : ℝ) 1, ProductH))
    (t : ℝ) (τ : Icc (0 : ℝ) 1) : ProductH :=
  WithLp.toLp 2 (retractSlope c t (Z τ).fst • (h₀ τ).fst +
    retractScale c t (Z τ).fst • (Z τ).fst, (Z τ).snd)

private def retractPath {c : ℝ} (hc : 0 < c) (h₀ Z : C(Icc (0 : ℝ) 1, ProductH)) (t : ℝ) :
    C(Icc (0 : ℝ) 1, ProductH) where
  toFun τ := WithLp.toLp 2 (retractScale c t (Z τ).fst • ((h₀ τ).fst + t • (Z τ).fst),
    (h₀ τ).snd + t * (Z τ).snd)
  continuous_toFun := by
    have hZ₁ : Continuous (fun τ : Icc (0 : ℝ) 1 ↦ (Z τ).fst) :=
      (WithLp.fstL 2 ℝ H1R3 ℝ).continuous.comp Z.continuous
    have hZ₂ : Continuous (fun τ : Icc (0 : ℝ) 1 ↦ (Z τ).snd) :=
      (WithLp.sndL 2 ℝ H1R3 ℝ).continuous.comp Z.continuous
    have hh₁ : Continuous (fun τ : Icc (0 : ℝ) 1 ↦ (h₀ τ).fst) :=
      (WithLp.fstL 2 ℝ H1R3 ℝ).continuous.comp h₀.continuous
    have hh₂ : Continuous (fun τ : Icc (0 : ℝ) 1 ↦ (h₀ τ).snd) :=
      (WithLp.sndL 2 ℝ H1R3 ℝ).continuous.comp h₀.continuous
    have hrad_pos : ∀ τ, 0 < √(c ^ 2 + t ^ 2 * l2NormSq (Z τ).fst) := fun τ ↦
      Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_pos hc)
        (mul_nonneg (sq_nonneg t) (l2NormSq_nonneg _)))
    have hscale : Continuous (fun τ : Icc (0 : ℝ) 1 ↦ retractScale c t (Z τ).fst) :=
      (continuous_const (y := c)).div (((continuous_const (y := c ^ 2)).add
        ((continuous_const (y := t ^ 2)).mul (continuous_l2NormSq.comp hZ₁))).sqrt)
        fun τ ↦ (hrad_pos τ).ne'
    exact continuous_toLp_prod
      (hscale.smul (hh₁.add ((continuous_const (y := t)).smul hZ₁)))
      (hh₂.add ((continuous_const (y := t)).mul hZ₂))

private lemma one_add_mul_retractSlope {c : ℝ} (hc : 0 < c) (t : ℝ) (z₁ : H1R3) :
    1 + t * retractSlope c t z₁ = retractScale c t z₁ := by
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = l2NormSq z₁ := ⟨_, rfl⟩
  have hA_nn : 0 ≤ A := hA ▸ l2NormSq_nonneg z₁
  change 1 + t * (-(t * l2NormSq z₁) / (√(c ^ 2 + t ^ 2 * l2NormSq z₁) *
      (√(c ^ 2 + t ^ 2 * l2NormSq z₁) + c))) = c / √(c ^ 2 + t ^ 2 * l2NormSq z₁)
  rw [← hA]
  set R := √(c ^ 2 + t ^ 2 * A)
  have hrad_pos : 0 < c ^ 2 + t ^ 2 * A :=
    add_pos_of_pos_of_nonneg (sq_pos_of_pos hc) (mul_nonneg (sq_nonneg t) hA_nn)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr hrad_pos
  have hR_sq : R ^ 2 = c ^ 2 + t ^ 2 * A := Real.sq_sqrt hrad_pos.le
  have hden_ne : (R * (R + c)) ≠ 0 := (mul_pos hR_pos (add_pos hR_pos hc)).ne'
  refine mul_right_cancel₀ hden_ne ?_
  calc (1 + t * (-(t * A) / (R * (R + c)))) * (R * (R + c))
      = R * (R + c) + t * (-(t * A)) := by
          rw [add_mul, one_mul, mul_div_assoc', div_mul_cancel₀ _ hden_ne]
    _ = R ^ 2 + c * R - t ^ 2 * A := by ring
    _ = c * (R + c) := by rw [hR_sq]; ring
    _ = (c / R) * (R * (R + c)) := by field_simp [hR_pos.ne']

private lemma retractPath_eq_add_smul_retractDir {c : ℝ} (hc : 0 < c)
    (h₀ Z : C(Icc (0 : ℝ) 1, ProductH)) (t : ℝ) (τ : Icc (0 : ℝ) 1) :
    retractPath hc h₀ Z t τ = h₀ τ + t • retractDir c h₀ Z t τ := by
  refine productH_ext ?_ rfl
  change retractScale c t (Z τ).fst • ((h₀ τ).fst + t • (Z τ).fst) =
    (h₀ τ).fst + t • (retractSlope c t (Z τ).fst • (h₀ τ).fst +
      retractScale c t (Z τ).fst • (Z τ).fst)
  rw [← one_add_mul_retractSlope hc t (Z τ).fst]
  module

private lemma retractDir_zero {c : ℝ} (hc : 0 < c) (h₀ Z : C(Icc (0 : ℝ) 1, ProductH))
    (τ : Icc (0 : ℝ) 1) : retractDir c h₀ Z 0 τ = Z τ := by
  have hslope0 : retractSlope c 0 (Z τ).fst = 0 := by
    change -(0 * l2NormSq (Z τ).fst) / _ = 0
    rw [zero_mul, neg_zero, zero_div]
  have hscale0 : retractScale c 0 (Z τ).fst = 1 := by
    change c / √(c ^ 2 + 0 ^ 2 * l2NormSq (Z τ).fst) = 1
    rw [zero_pow two_ne_zero, zero_mul, add_zero, Real.sqrt_sq hc.le, div_self hc.ne']
  refine productH_ext ?_ rfl
  change retractSlope c 0 (Z τ).fst • (h₀ τ).fst +
    retractScale c 0 (Z τ).fst • (Z τ).fst = (Z τ).fst
  rw [hslope0, hscale0]; module

private lemma continuous_retractDir {c : ℝ} (hc : 0 < c) (h₀ Z : C(Icc (0 : ℝ) 1, ProductH)) :
    Continuous (fun p : ℝ × Icc (0 : ℝ) 1 ↦ retractDir c h₀ Z p.1 p.2) := by
  have hZ₁ : Continuous (fun p : ℝ × Icc (0 : ℝ) 1 ↦ (Z p.2).fst) :=
    (WithLp.fstL 2 ℝ H1R3 ℝ).continuous.comp (Z.continuous.comp continuous_snd)
  have hZ₂ : Continuous (fun p : ℝ × Icc (0 : ℝ) 1 ↦ (Z p.2).snd) :=
    (WithLp.sndL 2 ℝ H1R3 ℝ).continuous.comp (Z.continuous.comp continuous_snd)
  have hh₁ : Continuous (fun p : ℝ × Icc (0 : ℝ) 1 ↦ (h₀ p.2).fst) :=
    (WithLp.fstL 2 ℝ H1R3 ℝ).continuous.comp (h₀.continuous.comp continuous_snd)
  have hl2 : Continuous (fun p : ℝ × Icc (0 : ℝ) 1 ↦ l2NormSq (Z p.2).fst) :=
    continuous_l2NormSq.comp hZ₁
  have hR : Continuous (fun p : ℝ × Icc (0 : ℝ) 1 ↦ √(c ^ 2 + p.1 ^ 2 * l2NormSq (Z p.2).fst)) :=
    ((continuous_const (y := c ^ 2)).add ((continuous_fst.pow 2).mul hl2)).sqrt
  have hR_pos : ∀ p : ℝ × Icc (0 : ℝ) 1, 0 < √(c ^ 2 + p.1 ^ 2 * l2NormSq (Z p.2).fst) :=
    fun p ↦ Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_pos hc)
      (mul_nonneg (sq_nonneg _) (l2NormSq_nonneg _)))
  have hscale : Continuous (fun p : ℝ × Icc (0 : ℝ) 1 ↦ retractScale c p.1 (Z p.2).fst) :=
    (continuous_const (y := c)).div hR fun p ↦ (hR_pos p).ne'
  have hslope : Continuous (fun p : ℝ × Icc (0 : ℝ) 1 ↦ retractSlope c p.1 (Z p.2).fst) :=
    (continuous_fst.mul hl2).neg.div (hR.mul (hR.add (continuous_const (y := c))))
      fun p ↦ (mul_pos (hR_pos p) (add_pos (hR_pos p) hc)).ne'
  exact continuous_toLp_prod ((hslope.smul hh₁).add (hscale.smul hZ₁)) hZ₂

private lemma l2NormSq_add_smul_of_tangent {c : ℝ} (u z₁ : H1R3) (hu : u ∈ massSphereS c)
    (hz₁ : z₁ ∈ tangentSpace u) (t : ℝ) :
    l2NormSq (u + t • z₁) = c ^ 2 + t ^ 2 * l2NormSq z₁ := by
  rw [l2NormSq_def, Submodule.coe_add, TauCeti.W1p.value_add, Submodule.coe_smul,
    TauCeti.W1p.value_smul, norm_add_sq_real, inner_smul_right, mem_tangentSpace_iff.mp hz₁,
    mul_zero, mul_zero, add_zero, ← l2NormSq_def, mem_massSphereS_iff_l2NormSq.mp hu,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, ← l2NormSq_def]

private lemma retractPath_mem_subAuxMountainPassPaths {a b p c K : ℝ} (hc : 0 < c)
    {W : ClosedSubmodule ℝ H1R3} {h₀ Z : C(Icc (0 : ℝ) 1, ProductH)}
    (hh₀ : h₀ ∈ subAuxMountainPassPaths a b p c K W)
    (hZ_bdry : ∀ τ ∈ TauCeti.mountainPassBoundary, Z τ = 0)
    (hZ_tan : ∀ τ, Z τ ∈ auxTangentSpace (h₀ τ).fst ∧ (Z τ).fst ∈ W) (t : ℝ) :
    retractPath hc h₀ Z t ∈ subAuxMountainPassPaths a b p c K W := by
  obtain ⟨hh₀_aux, hh₀_W⟩ := hh₀
  rw [auxMountainPassPaths_def] at hh₀_aux
  have hbdry_eq : ∀ τ ∈ TauCeti.mountainPassBoundary, retractPath hc h₀ Z t τ = h₀ τ := by
    intro τ hτ
    have hZ0 := hZ_bdry τ hτ
    have hf0 : (Z τ).fst = 0 := by rw [hZ0]; rfl
    have hs0 : (Z τ).snd = 0 := by rw [hZ0]; rfl
    have hsc1 : retractScale c t (Z τ).fst = 1 := by
      change c / √(c ^ 2 + t ^ 2 * l2NormSq (Z τ).fst) = 1
      rw [hf0, l2NormSq_zero, mul_zero, add_zero, Real.sqrt_sq hc.le, div_self hc.ne']
    refine productH_ext ?_ ?_
    · change retractScale c t (Z τ).fst • ((h₀ τ).fst + t • (Z τ).fst) = (h₀ τ).fst
      rw [hsc1, hf0]; module
    · change (h₀ τ).snd + t * (Z τ).snd = (h₀ τ).snd
      rw [hs0, mul_zero, add_zero]
  refine ⟨?_, fun τ ↦ ?_⟩
  · rw [auxMountainPassPaths_def]
    refine ⟨fun τ ↦ ?_, ?_, ?_, ?_, ?_⟩
    · rw [mem_massSphereS_iff_l2NormSq]
      change l2NormSq (retractScale c t (Z τ).fst • ((h₀ τ).fst + t • (Z τ).fst)) = c ^ 2
      have hpyth := l2NormSq_add_smul_of_tangent (h₀ τ).fst (Z τ).fst (hh₀_aux.1 τ)
        (mem_auxTangentSpace_iff.mp (hZ_tan τ).1) t
      exact (l2NormSq_smul _ _).trans
        ((congrArg ((retractScale c t (Z τ).fst) ^ 2 * ·) hpyth).trans
          (retractScale_sq_mul hc t (Z τ).fst))
    · rw [hbdry_eq _ (Or.inl rfl)]; exact hh₀_aux.2.1
    · rw [hbdry_eq _ (Or.inl rfl)]; exact hh₀_aux.2.2.1
    · rw [hbdry_eq _ (Or.inr rfl)]; exact hh₀_aux.2.2.2.1
    · rw [hbdry_eq _ (Or.inr rfl)]; exact hh₀_aux.2.2.2.2
  · change retractScale c t (Z τ).fst • ((h₀ τ).fst + t • (Z τ).fst) ∈ W
    rw [← ClosedSubmodule.mem_toSubmodule_iff]
    exact W.toSubmodule.smul_mem _ (W.toSubmodule.add_mem (hh₀_W τ)
      (W.toSubmodule.smul_mem t (hZ_tan τ).2))

private lemma continuous_clm_eval_gen {X E : Type*} [TopologicalSpace X]
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {L : X → E →L[ℝ] ℝ} {v : X → E} (hL : Continuous L) (hv : Continuous v) :
    Continuous (fun x ↦ L x (v x)) :=
  isBoundedBilinearMap_apply.continuous.comp (hL.prodMk hv)

private lemma exists_abstract_retractPath_step {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {φ : E → ℝ} {φ' : E → E →L[ℝ] ℝ} (hφ_cont : Continuous φ)
    (hφ_fderiv : ∀ z, HasFDerivAt φ (φ' z) z) (hφ'_cont : Continuous φ')
    {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) {h₀ Z : C(Icc (0 : ℝ) 1, E)}
    {R : ℝ → C(Icc (0 : ℝ) 1, E)} {V : ℝ → Icc (0 : ℝ) 1 → E}
    (hR_eq : ∀ t τ, R t τ = h₀ τ + t • V t τ)
    (hV_cont : Continuous (fun p : ℝ × Icc (0 : ℝ) 1 ↦ V p.1 p.2))
    (hV_zero : ∀ τ, V 0 τ = Z τ)
    (hZ_norm : ∀ τ, ‖Z τ‖ ≤ 9 / 8)
    (hZ_desc : ∀ τ, φ' (h₀ τ) (Z τ) ≤ 0)
    (hZ_steep : ∀ τ, TauCeti.pathSupremum φ h₀ - η ≤ φ (h₀ τ) →
      φ' (h₀ τ) (Z τ) ≤ -(7 / 4) * δ) :
    ∃ t > 0, dist (R t) h₀ ≤ (5 / 4) * t ∧
      TauCeti.pathSupremum φ (R t) ≤ TauCeti.pathSupremum φ h₀ - (3 / 2) * δ * t := by
  have : Nonempty (Icc (0 : ℝ) 1) := ⟨⟨0, by norm_num, by norm_num⟩⟩
  let N_fn : ℝ → Icc (0 : ℝ) 1 → ℝ := fun t τ ↦ ‖V t τ‖
  have hN_cont : Continuous ↿N_fn := hV_cont.norm
  let g_norm : ℝ → ℝ := fun t ↦ sSup (N_fn t '' univ)
  have hg_zero : g_norm 0 ≤ 9 / 8 := by
    refine csSup_le (univ_nonempty.image _) ?_
    rintro _ ⟨τ, _, rfl⟩
    dsimp only [N_fn]; rw [hV_zero τ]; exact hZ_norm τ
  obtain ⟨r₁, hr₁_pos, hr₁_lt⟩ := Metric.eventually_nhds_iff.mp <|
    ((isCompact_univ.continuous_sSup hN_cont : Continuous g_norm).tendsto 0).eventually
      (gt_mem_nhds (hg_zero.trans_lt (by norm_num : (9 / 8 : ℝ) < 5 / 4)))
  have hP_ne : Nonempty (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) :=
    ⟨(⟨0, by norm_num, by norm_num⟩, ⟨0, by norm_num, by norm_num⟩)⟩
  let F : ℝ → Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 → ℝ := fun t q ↦
    φ' (h₀ q.1 + (t * (q.2 : ℝ)) • V t q.1) (V t q.1) - φ' (h₀ q.1) (Z q.1)
  have hF_cont : Continuous ↿F := by
    have hπ₁ : Continuous (fun x : ℝ × (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) ↦ x.2.1) :=
      continuous_fst.comp continuous_snd
    have hπ : Continuous (fun x : ℝ × (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) ↦ (x.1, x.2.1)) :=
      continuous_fst.prodMk hπ₁
    have hπ₂ : Continuous (fun x : ℝ × (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) ↦ (x.1 * (x.2.2 : ℝ))) :=
      continuous_fst.mul (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))
    have hVq : Continuous (fun x : ℝ × (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) ↦ V x.1 x.2.1) :=
      hV_cont.comp hπ
    have hh₀q : Continuous (fun x : ℝ × (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) ↦ h₀ x.2.1) :=
      h₀.continuous.comp hπ₁
    have hpt : Continuous (fun x : ℝ × (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) ↦
        h₀ x.2.1 + (x.1 * (x.2.2 : ℝ)) • V x.1 x.2.1) := hh₀q.add (hπ₂.smul hVq)
    exact (continuous_clm_eval_gen (hφ'_cont.comp hpt) hVq).sub
      (continuous_clm_eval_gen (hφ'_cont.comp hh₀q) (Z.continuous.comp hπ₁))
  let ω : ℝ → ℝ := fun t ↦ sSup (F t '' univ)
  have hω_zero : ω 0 = 0 := by
    have hF0 (q : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) : F 0 q = 0 := by
      dsimp only [F]
      rw [zero_mul, zero_smul, add_zero, hV_zero q.1, sub_self]
    have himg : F 0 '' univ = {0} := by
      ext y; simp only [mem_image, mem_univ, true_and, mem_singleton_iff, hF0]
      exact ⟨fun ⟨_, hy⟩ ↦ hy.symm, fun hy ↦ ⟨hP_ne.some, hy.symm⟩⟩
    dsimp only [ω]; rw [himg, csSup_singleton]
  obtain ⟨r₂, hr₂_pos, hr₂_lt⟩ := Metric.eventually_nhds_iff.mp <|
    ((isCompact_univ.continuous_sSup hF_cont : Continuous ω).tendsto 0).eventually
      (gt_mem_nhds (by rw [hω_zero]; positivity : ω 0 < (1 / 4) * δ))
  let t : ℝ := min (min (r₁ / 2) (r₂ / 2)) (η / (2 * δ))
  have ht_pos : 0 < t :=
    lt_min (lt_min (half_pos hr₁_pos) (half_pos hr₂_pos)) (div_pos hη (by positivity))
  have hgt : g_norm t < 5 / 4 := hr₁_lt <| by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
    exact ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hr₁_pos)
  have hωt : ω t < (1 / 4) * δ := hr₂_lt <| by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
    exact ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hr₂_pos)
  have hdist_le : dist (R t) h₀ ≤ (5 / 4) * t := by
    refine (ContinuousMap.dist_le (by positivity)).mpr fun τ ↦ ?_
    rw [dist_eq_norm, hR_eq t τ, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos ht_pos, mul_comm t]
    have hle_sup : ‖V t τ‖ ≤ g_norm t :=
      le_csSup (isCompact_univ.image (hN_cont.comp (Continuous.prodMk_right t))).bddAbove
        (mem_image_of_mem (N_fn t) (mem_univ τ))
    exact mul_le_mul_of_nonneg_right (hle_sup.trans hgt.le) ht_pos.le
  have hFt_le (τ : Icc (0 : ℝ) 1) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      φ' (h₀ τ + (t * s) • V t τ) (V t τ) ≤ φ' (h₀ τ) (Z τ) + (1 / 4) * δ := by
    let s_icc : Icc (0 : ℝ) 1 := ⟨s, hs⟩
    have hle : F t (τ, s_icc) ≤ ω t :=
      le_csSup (isCompact_univ.image (f := F t)
        (hF_cont.comp (Continuous.prodMk_right t))).bddAbove
        (mem_image_of_mem (F t) (mem_univ (τ, s_icc)))
    have hlt := hle.trans_lt hωt
    dsimp only [F, s_icc] at hlt; linarith only [hlt]
  refine ⟨t, ht_pos, hdist_le, (TauCeti.pathSupremum_le_iff hφ_cont).mpr fun τ ↦ ?_⟩
  have hγ_deriv (s : ℝ) :
      HasDerivAt (φ ∘ fun s : ℝ ↦ h₀ τ + (t * s) • V t τ)
        (t * φ' (h₀ τ + (t * s) • V t τ) (V t τ)) s := by
    have hlin : HasDerivAt (fun s : ℝ ↦ h₀ τ + (t * s) • V t τ) (t • V t τ) s := by
      simpa only [mul_one] using
        (((hasDerivAt_id' s).const_mul t).smul_const (V t τ)).const_add (h₀ τ)
    have hcomp := (hφ_fderiv _).comp_hasDerivAt s hlin
    rwa [(φ' _).map_smul, smul_eq_mul] at hcomp
  obtain ⟨s₀, hs₀, hslope⟩ := exists_hasDerivAt_eq_slope
    (φ ∘ fun s : ℝ ↦ h₀ τ + (t * s) • V t τ)
    (fun s ↦ t * φ' (h₀ τ + (t * s) • V t τ) (V t τ)) zero_lt_one
    (fun s _ ↦ (hγ_deriv s).continuousAt.continuousWithinAt) (fun s _ ↦ hγ_deriv s)
  have hstep : φ (R t τ) ≤ φ (h₀ τ) + t * (φ' (h₀ τ) (Z τ) + (1 / 4) * δ) := by
    have hslope' : φ (R t τ) - φ (h₀ τ) = t * φ' (h₀ τ + (t * s₀) • V t τ) (V t τ) := by
      simpa only [Function.comp_apply, mul_one, mul_zero, zero_smul, add_zero, sub_zero, div_one,
        ← hR_eq t τ] using hslope.symm
    have hmul := mul_le_mul_of_nonneg_left (hFt_le τ s₀ (Ioo_subset_Icc_self hs₀)) ht_pos.le
    linarith only [hslope', hmul]
  by_cases hnear : TauCeti.pathSupremum φ h₀ - η ≤ φ (h₀ τ)
  · have hst_t := mul_le_mul_of_nonneg_left (hZ_steep τ hnear) ht_pos.le
    have hle_sup := TauCeti.le_pathSupremum hφ_cont h₀ τ
    have hlin : t * (φ' (h₀ τ) (Z τ) + (1 / 4) * δ) ≤ -(3 / 2) * δ * t := by
      rw [mul_add]; linarith only [hst_t, show t * (-(7 / 4) * δ) + t * ((1 / 4) * δ) =
        -(3 / 2) * δ * t by ring]
    linarith only [hstep, hlin, hle_sup]
  · push Not at hnear
    have ht_eta : t * (2 * δ) ≤ η := by
      have hle : t ≤ η / (2 * δ) := min_le_right _ _
      rwa [le_div_iff₀ (by positivity : 0 < 2 * δ)] at hle
    have hdesc_t := mul_nonpos_of_nonneg_of_nonpos ht_pos.le (hZ_desc τ)
    have hlin : t * (φ' (h₀ τ) (Z τ) + (1 / 4) * δ) ≤ t * (2 * δ) - (3 / 2) * δ * t := by
      rw [mul_add]; linarith only [hdesc_t, show t * ((1 / 4) * δ) ≤
        t * (2 * δ) - (3 / 2) * δ * t by linarith only [mul_pos ht_pos hδ]]
    linarith only [hstep, hnear, ht_eta, hlin]

private lemma exists_retractPath_step {a b p c δ η : ℝ} (hp2 : 2 < p) (hp6 : p ≤ 6)
    (hc : 0 < c) (hδ : 0 < δ) (hη : 0 < η) {h₀ Z : C(Icc (0 : ℝ) 1, ProductH)}
    (hZ_norm : ∀ τ, ‖Z τ‖ ≤ 9 / 8)
    (hZ_desc : ∀ τ, auxiliaryFunctionalIDeriv a b p (h₀ τ) (Z τ) ≤ 0)
    (hZ_steep : ∀ τ, TauCeti.pathSupremum (auxiliaryFunctionalI a b p) h₀ - η ≤
      auxiliaryFunctionalI a b p (h₀ τ) →
      auxiliaryFunctionalIDeriv a b p (h₀ τ) (Z τ) ≤ -(7 / 4) * δ) :
    ∃ t > 0, dist (retractPath hc h₀ Z t) h₀ ≤ (5 / 4) * t ∧
      TauCeti.pathSupremum (auxiliaryFunctionalI a b p) (retractPath hc h₀ Z t) ≤
        TauCeti.pathSupremum (auxiliaryFunctionalI a b p) h₀ - (3 / 2) * δ * t := by
  have hdf_cont : Continuous (auxiliaryFunctionalIDeriv a b p) := by
    rw [show auxiliaryFunctionalIDeriv a b p = fderiv ℝ (auxiliaryFunctionalI a b p) from
      funext fun z ↦ (hasFDerivAt_auxiliaryFunctionalI hp2 hp6 a b z).fderiv.symm]
    exact (contDiff_auxiliaryFunctionalI hp2 hp6 a b).continuous_fderiv one_ne_zero
  exact exists_abstract_retractPath_step (continuous_auxiliaryFunctionalI hp2.le hp6)
    (hasFDerivAt_auxiliaryFunctionalI hp2 hp6 a b) hdf_cont hδ hη
    (retractPath_eq_add_smul_retractDir hc h₀ Z) (continuous_retractDir hc h₀ Z)
    (retractDir_zero hc h₀ Z) hZ_norm hZ_desc hZ_steep

private lemma one_div_nat_div_one_div_sqrt {n : ℕ} (hn : 1 ≤ n) :
    (1 / (n : ℝ)) / (1 / √(n : ℝ)) = 1 / √(n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  have hsqrt_ne : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
  nth_rw 1 [← Real.mul_self_sqrt hn_pos.le]
  field_simp [hsqrt_ne]

private lemma exists_ekeland_point_single {a b p c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hp14 : 14 / 3 ≤ p) (hp6 : p < 6) (hc : 0 < c) {W : ClosedSubmodule ℝ H1R3}
    (hγ_eq : sInf (TauCeti.pathSupremum (auxiliaryFunctionalI a b p) ''
      subAuxMountainPassPaths a b p c (barrierK a b p c) W) =
      mountainPassLevel a b p c (barrierK a b p c))
    {n : ℕ} (hn : 1 ≤ n) {gn : C(Icc (0 : ℝ) 1, ProductH)}
    (hgn_mem : gn ∈ subAuxMountainPassPaths a b p c (barrierK a b p c) W)
    (hgn_sup : sSup (range (fun t ↦ auxiliaryFunctionalI a b p (gn t))) ≤
      mountainPassLevel a b p c (barrierK a b p c) + 1 / (n : ℝ)) :
    ∃ (un : H1R3) (sn : ℝ),
      un ∈ massSphereS c ∧ un ∈ W ∧
      auxiliaryFunctionalI a b p (WithLp.toLp 2 (un, sn)) ∈
        Icc (mountainPassLevel a b p c (barrierK a b p c) - 1 / (n : ℝ))
            (mountainPassLevel a b p c (barrierK a b p c) + 1 / (n : ℝ)) ∧
      sInf (range (fun t ↦ ‖WithLp.toLp 2 (un, sn) - gn t‖)) ≤ 1 / √(n : ℝ) ∧
      ∀ z ∈ auxTangentSpace un, z.fst ∈ W →
        |auxiliaryFunctionalIDeriv a b p (WithLp.toLp 2 (un, sn)) z| ≤
          (2 / √(n : ℝ)) * ‖z‖ := by
  have hp2 : 2 < p := by linarith only [hp14]
  have hI_cont : Continuous (auxiliaryFunctionalI a b p) :=
    continuous_auxiliaryFunctionalI hp2.le hp6.le
  have hΦ_cont : Continuous (TauCeti.pathSupremum (K := Icc (0 : ℝ) 1)
      (auxiliaryFunctionalI a b p)) :=
    TauCeti.continuous_pathSupremum (K := Icc (0 : ℝ) 1) hI_cont
  have hbdd : BddBelow (TauCeti.pathSupremum (auxiliaryFunctionalI a b p) ''
      subAuxMountainPassPaths a b p c (barrierK a b p c) W) :=
    (bddBelow_auxMountainPassPaths hp2.le hp6.le).mono (image_mono fun _ hh ↦ hh.1)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  have hδ_pos : 0 < 1 / √(n : ℝ) := div_pos one_pos (Real.sqrt_pos.mpr hn_pos)
  have hgn_Φ : TauCeti.pathSupremum (auxiliaryFunctionalI a b p) gn ≤
      sInf (TauCeti.pathSupremum (auxiliaryFunctionalI a b p) ''
        subAuxMountainPassPaths a b p c (barrierK a b p c) W) + 1 / (n : ℝ) := by
    rw [hγ_eq]; exact hgn_sup
  refine (TauCeti.ekeland_on_isClosed
    (isClosed_subAuxMountainPassPaths (a := a) (b := b) (c := c) (K := barrierK a b p c)
      hp2.le hp6.le W)
    (hΦ_cont.lowerSemicontinuous.lowerSemicontinuousOn _) hbdd
    (div_pos one_pos hn_pos) hδ_pos hgn_mem hgn_Φ).elim fun hn_path hhn_all ↦ ?_
  have hhn_mem := hhn_all.1
  have hhn_le := hhn_all.2.1
  have hhn_dist := hhn_all.2.2.1
  have hhn_ek := hhn_all.2.2.2
  rw [one_div_nat_div_one_div_sqrt hn] at hhn_le
  have hhn_sph : ∀ τ, (hn_path τ).fst ∈ massSphereS c := by
    have hh := hhn_mem.1; rw [auxMountainPassPaths_def] at hh; exact hh.1
  have hγ_le_Φ : mountainPassLevel a b p c (barrierK a b p c) ≤
      TauCeti.pathSupremum (auxiliaryFunctionalI a b p) hn_path := by
    rw [← hγ_eq]
    exact csInf_le hbdd (mem_image_of_mem _ hhn_mem)
  have hΦ_le_upper : TauCeti.pathSupremum (auxiliaryFunctionalI a b p) hn_path ≤
      mountainPassLevel a b p c (barrierK a b p c) + 1 / (n : ℝ) := by
    have hnn := mul_nonneg hδ_pos.le (dist_nonneg (x := hn_path) (y := gn))
    have hgn_sup' : TauCeti.pathSupremum (auxiliaryFunctionalI a b p) gn ≤
        mountainPassLevel a b p c (barrierK a b p c) + 1 / (n : ℝ) := hgn_sup
    linarith only [hhn_le, hnn, hgn_sup']
  by_contra hno
  have hno_pt : ∀ τ : Icc (0 : ℝ) 1,
      mountainPassLevel a b p c (barrierK a b p c) - 1 / (n : ℝ) ≤
        auxiliaryFunctionalI a b p (hn_path τ) →
      ∃ z ∈ auxTangentSpace (hn_path τ).fst, z.fst ∈ W ∧
        (2 * (1 / √(n : ℝ))) * ‖z‖ < |auxiliaryFunctionalIDeriv a b p (hn_path τ) z| := by
    intro τ hlow
    have hhigh : auxiliaryFunctionalI a b p (hn_path τ) ≤
        mountainPassLevel a b p c (barrierK a b p c) + 1 / (n : ℝ) :=
      (TauCeti.le_pathSupremum hI_cont hn_path τ).trans hΦ_le_upper
    have hsInf_dist : sInf (range (fun t ↦ ‖hn_path τ - gn t‖)) ≤ 1 / √(n : ℝ) := by
      have h1 : sInf (range (fun t ↦ ‖hn_path τ - gn t‖)) ≤ ‖hn_path τ - gn τ‖ :=
        csInf_le ⟨0, by rintro _ ⟨t, rfl⟩; exact norm_nonneg _⟩ ⟨τ, rfl⟩
      have h2 : ‖hn_path τ - gn τ‖ ≤ dist hn_path gn := by
        rw [← dist_eq_norm]; exact ContinuousMap.dist_apply_le_dist τ
      exact h1.trans (h2.trans hhn_dist)
    have heq_lp : WithLp.toLp 2 ((hn_path τ).fst, (hn_path τ).snd) = hn_path τ :=
      WithLp.toLp_ofLp 2 (hn_path τ)
    by_contra hpt
    refine hno ⟨(hn_path τ).fst, (hn_path τ).snd, hhn_sph τ, hhn_mem.2 τ,
      (congrArg (fun w ↦ auxiliaryFunctionalI a b p w ∈ _) heq_lp).mpr ⟨hlow, hhigh⟩,
      (congrArg (fun w ↦ sInf (range (fun t ↦ ‖w - gn t‖)) ≤ _) heq_lp).mpr hsInf_dist,
      fun z hz hW ↦ ?_⟩
    by_contra hgt
    have hgt' : (2 / √(n : ℝ)) * ‖z‖ < |auxiliaryFunctionalIDeriv a b p (hn_path τ) z| :=
      (not_le.mp hgt).trans_eq
        (congrArg (fun w ↦ |auxiliaryFunctionalIDeriv a b p w z|) heq_lp)
    rw [div_eq_mul_one_div 2] at hgt'
    exact hpt ⟨z, hz, hW, hgt'⟩
  refine (fun (gap : ℝ) (hgap_def : gap = mountainPassLevel a b p c (barrierK a b p c) -
      sSup (kirchhoffEnergy a b p '' setA c (barrierK a b p c))) ↦ ?_) _ rfl
  have hgap_pos : 0 < gap := by
    rw [hgap_def]; exact sub_pos.mpr (sSup_setA_lt_mountainPassLevel ha hb hp14 hp6 hc)
  refine (fun (η : ℝ) (hη_def : η = min (1 / (n : ℝ)) (gap / 2)) ↦ ?_) _ rfl
  have hη_pos : 0 < η := by
    rw [hη_def]; exact lt_min (div_pos one_pos hn_pos) (half_pos hgap_pos)
  let A : Set (Icc (0 : ℝ) 1) :=
    {τ : Icc (0 : ℝ) 1 |
      TauCeti.pathSupremum (auxiliaryFunctionalI a b p) hn_path - η ≤
        auxiliaryFunctionalI a b p (hn_path τ)}
  have hA_closed : IsClosed A :=
    isClosed_le continuous_const (hI_cont.comp hn_path.continuous)
  have hA_disj : Disjoint A TauCeti.mountainPassBoundary := by
    rw [disjoint_left]; intro τ hτA hτB
    have hbd := boundary_le_sSup_setA ha hb hp14 hp6 hc hhn_mem.1 hτB
    have hη_gap : η ≤ gap / 2 := by rw [hη_def]; exact min_le_right _ _
    have hlow : TauCeti.pathSupremum (auxiliaryFunctionalI a b p) hn_path - η ≤
        auxiliaryFunctionalI a b p (hn_path τ) := hτA
    linarith only [hbd, hη_gap, hlow, hγ_le_Φ, hgap_def, hgap_pos]
  have hA_grad : ∀ τ ∈ A, ∃ z ∈ auxTangentSpace (hn_path τ).fst, z.fst ∈ W ∧
      (2 * (1 / √(n : ℝ))) * ‖z‖ < |auxiliaryFunctionalIDeriv a b p (hn_path τ) z| :=
    fun τ hτ ↦ hno_pt τ (by
      have hη_n : η ≤ 1 / (n : ℝ) := by rw [hη_def]; exact min_le_left _ _
      have hlow : TauCeti.pathSupremum (auxiliaryFunctionalI a b p) hn_path - η ≤
          auxiliaryFunctionalI a b p (hn_path τ) := hτ
      linarith only [hη_n, hlow, hγ_le_Φ])
  refine (exists_tangent_tent_pseudogradient hp2 hp6.le hc hδ_pos hhn_sph hhn_mem.2
    hA_closed.isCompact hA_disj hA_grad).elim fun Z hZ_all ↦ ?_
  refine (exists_retractPath_step hp2 hp6.le hc hδ_pos hη_pos hZ_all.2.2.1
    hZ_all.2.2.2.1 hZ_all.2.2.2.2).elim fun t ht_all ↦ ?_
  have ht_pos := ht_all.1
  have ht_dist := ht_all.2.1
  have ht_Φ := ht_all.2.2
  have hret_mem := retractPath_mem_subAuxMountainPassPaths hc hhn_mem hZ_all.1 hZ_all.2.1 t
  have hδt_pos : 0 < (1 / √(n : ℝ)) * t := mul_pos hδ_pos ht_pos
  have hret_ne : retractPath hc hn_path Z t ≠ hn_path := by
    intro heq
    have hlt : TauCeti.pathSupremum (auxiliaryFunctionalI a b p) (retractPath hc hn_path Z t) <
        TauCeti.pathSupremum (auxiliaryFunctionalI a b p) hn_path := by
      linarith only [ht_Φ, hδt_pos]
    exact hlt.ne (congrArg (TauCeti.pathSupremum (auxiliaryFunctionalI a b p)) heq)
  have hek := hhn_ek (retractPath hc hn_path Z t) hret_mem hret_ne
  rw [one_div_nat_div_one_div_sqrt hn] at hek
  have hmul_dist := mul_le_mul_of_nonneg_left ht_dist hδ_pos.le
  linarith only [hek, ht_Φ, hmul_dist, hδt_pos]

/-- Quantitative Ekeland variational principle on $\widetilde{\Gamma}_c$
(Proposition 3.4): every sequence $g_n \in \widetilde{\Gamma}_c$ with
$\max_{[0, 1]} I(g_n) \le \widetilde{\gamma}_c + \frac{1}{n}$ ($n \ge 1$) admits
$(u_n, s_n) \in S(c) \times \mathbb{R}$ within distance $\frac{1}{\sqrt{n}}$ of $g_n([0, 1])$
having $I(u_n, s_n) \in [\gamma_c - \frac{1}{n}, \gamma_c + \frac{1}{n}]$ and
$|I'(u_n, s_n) z| \le \frac{2}{\sqrt{n}} \|z\|$ on $\widetilde{T}_{(u_n, s_n)}$. -/
theorem pro_3_4 {a b p c : ℝ} (ha : 0 < a) (hb : 0 < b) (hp14 : 14 / 3 ≤ p) (hp6 : p < 6)
    (hc : 0 < c) {g : ℕ → C(Icc (0 : ℝ) 1, ProductH)}
    (hg_mem : ∀ n : ℕ, 1 ≤ n → g n ∈ auxMountainPassPaths a b p c (barrierK a b p c))
    (hg_sup : ∀ n : ℕ, 1 ≤ n → sSup (range (fun t ↦ auxiliaryFunctionalI a b p (g n t))) ≤
      auxMountainPassLevel a b p c (barrierK a b p c) + 1 / (n : ℝ)) :
    ∃ (u : ℕ → H1R3) (s : ℕ → ℝ),
      (∀ n, u n ∈ massSphereS c) ∧
      ∀ n : ℕ, 1 ≤ n →
        auxiliaryFunctionalI a b p (WithLp.toLp 2 (u n, s n)) ∈
          Icc (mountainPassLevel a b p c (barrierK a b p c) - 1 / (n : ℝ))
              (mountainPassLevel a b p c (barrierK a b p c) + 1 / (n : ℝ)) ∧
        sInf (range (fun t ↦ ‖WithLp.toLp 2 (u n, s n) - g n t‖)) ≤ 1 / √(n : ℝ) ∧
        ∀ z ∈ auxTangentSpace (u n),
          |auxiliaryFunctionalIDeriv a b p (WithLp.toLp 2 (u n, s n)) z| ≤
            (2 / √(n : ℝ)) * ‖z‖ := by
  have hp0 : p ≠ 0 := by linarith only [hp14]
  have htop_eq : subAuxMountainPassPaths a b p c (barrierK a b p c) ⊤ =
      auxMountainPassPaths a b p c (barrierK a b p c) := by
    ext h; exact ⟨fun hh ↦ hh.1, fun hh ↦ ⟨hh, fun _ ↦ ClosedSubmodule.mem_top⟩⟩
  have hγ_eq : sInf (TauCeti.pathSupremum (auxiliaryFunctionalI a b p) ''
      subAuxMountainPassPaths a b p c (barrierK a b p c) ⊤) =
      mountainPassLevel a b p c (barrierK a b p c) := by
    rw [htop_eq, ← pro_3_3 hp0, auxMountainPassLevel_def]; rfl
  refine (exists_mem_radialMassSphere hc).elim fun u₀ hu₀ ↦ ?_
  have hu₀_sph : u₀ ∈ massSphereS c := (mem_radialMassSphere_iff.mp hu₀).1
  have hall (n : ℕ) : ∃ (un : H1R3) (sn : ℝ), un ∈ massSphereS c ∧
      (1 ≤ n →
        auxiliaryFunctionalI a b p (WithLp.toLp 2 (un, sn)) ∈
          Icc (mountainPassLevel a b p c (barrierK a b p c) - 1 / (n : ℝ))
              (mountainPassLevel a b p c (barrierK a b p c) + 1 / (n : ℝ)) ∧
        sInf (range (fun t ↦ ‖WithLp.toLp 2 (un, sn) - g n t‖)) ≤ 1 / √(n : ℝ) ∧
        ∀ z ∈ auxTangentSpace un,
          |auxiliaryFunctionalIDeriv a b p (WithLp.toLp 2 (un, sn)) z| ≤
            (2 / √(n : ℝ)) * ‖z‖) := by
    by_cases hn : 1 ≤ n
    · refine (exists_ekeland_point_single ha hb hp14 hp6 hc hγ_eq hn
        (by rw [htop_eq]; exact hg_mem n hn)
        (by rw [← pro_3_3 hp0]; exact hg_sup n hn)).elim fun un hex_sn ↦
        hex_sn.elim fun sn hunsn ↦ ?_
      exact ⟨un, sn, hunsn.1, fun _ ↦ ⟨hunsn.2.2.1, hunsn.2.2.2.1,
        fun z hz ↦ hunsn.2.2.2.2 z hz ClosedSubmodule.mem_top⟩⟩
    · exact ⟨u₀, 0, hu₀_sph, fun h ↦ (hn h).elim⟩
  exact ⟨fun n ↦ (hall n).choose, fun n ↦ (hall n).choose_spec.choose,
    fun n ↦ (hall n).choose_spec.choose_spec.1, fun n ↦ (hall n).choose_spec.choose_spec.2⟩

/-- Radial counterpart of Proposition 3.4 on $\widetilde{\Gamma}_{c,r}$, upgrading the
tangent derivative bound to the full tangent space $\widetilde{T}_{(u_n, s_n)}$ via $O(3)$
orthogonal projection (`abs_auxiliaryFunctionalIDeriv_le_of_radial`). -/
theorem radial_pro_3_4 {a b p c : ℝ} (ha : 0 < a) (hb : 0 < b) (hp14 : 14 / 3 ≤ p)
    (hp6 : p < 6) (hc : 0 < c) {g : ℕ → C(Icc (0 : ℝ) 1, ProductH)}
    (hg_mem : ∀ n : ℕ, 1 ≤ n → g n ∈ radialAuxMountainPassPaths a b p c (barrierK a b p c))
    (hg_sup : ∀ n : ℕ, 1 ≤ n → sSup (range (fun t ↦ auxiliaryFunctionalI a b p (g n t))) ≤
      radialAuxMountainPassLevel a b p c (barrierK a b p c) + 1 / (n : ℝ)) :
    ∃ (u : ℕ → H1R3) (s : ℕ → ℝ),
      (∀ n, u n ∈ radialMassSphere c) ∧
      ∀ n : ℕ, 1 ≤ n →
        auxiliaryFunctionalI a b p (WithLp.toLp 2 (u n, s n)) ∈
          Icc (mountainPassLevel a b p c (barrierK a b p c) - 1 / (n : ℝ))
              (mountainPassLevel a b p c (barrierK a b p c) + 1 / (n : ℝ)) ∧
        sInf (range (fun t ↦ ‖WithLp.toLp 2 (u n, s n) - g n t‖)) ≤ 1 / √(n : ℝ) ∧
        ∀ z ∈ auxTangentSpace (u n),
          |auxiliaryFunctionalIDeriv a b p (WithLp.toLp 2 (u n, s n)) z| ≤
            (2 / √(n : ℝ)) * ‖z‖ := by
  have hp0 : p ≠ 0 := by linarith only [hp14]
  have hp2 : 2 < p := by linarith only [hp14]
  have hrad_eq : subAuxMountainPassPaths a b p c (barrierK a b p c) radialSubmodule =
      radialAuxMountainPassPaths a b p c (barrierK a b p c) := by
    ext h; rw [radialAuxMountainPassPaths_def]
    exact ⟨fun hh ↦ ⟨hh.1, fun t ↦ mem_radialSubmodule_iff.mp (hh.2 t)⟩,
      fun hh ↦ ⟨hh.1, fun t ↦ mem_radialSubmodule_iff.mpr (hh.2 t)⟩⟩
  have hlevel_eq : radialAuxMountainPassLevel a b p c (barrierK a b p c) =
      mountainPassLevel a b p c (barrierK a b p c) :=
    (radial_pro_3_3 hp0).trans (lemma_gammac_mc ha hb hp14 hp6 hc).2.1.symm
  have hγ_eq : sInf (TauCeti.pathSupremum (auxiliaryFunctionalI a b p) ''
      subAuxMountainPassPaths a b p c (barrierK a b p c) radialSubmodule) =
      mountainPassLevel a b p c (barrierK a b p c) := by
    rw [hrad_eq, ← hlevel_eq, radialAuxMountainPassLevel_def]; rfl
  refine (exists_mem_radialMassSphere hc).elim fun u₀ hu₀ ↦ ?_
  have hall (n : ℕ) : ∃ (un : H1R3) (sn : ℝ), un ∈ radialMassSphere c ∧
      (1 ≤ n →
        auxiliaryFunctionalI a b p (WithLp.toLp 2 (un, sn)) ∈
          Icc (mountainPassLevel a b p c (barrierK a b p c) - 1 / (n : ℝ))
              (mountainPassLevel a b p c (barrierK a b p c) + 1 / (n : ℝ)) ∧
        sInf (range (fun t ↦ ‖WithLp.toLp 2 (un, sn) - g n t‖)) ≤ 1 / √(n : ℝ) ∧
        ∀ z ∈ auxTangentSpace un,
          |auxiliaryFunctionalIDeriv a b p (WithLp.toLp 2 (un, sn)) z| ≤
            (2 / √(n : ℝ)) * ‖z‖) := by
    by_cases hn : 1 ≤ n
    · refine (exists_ekeland_point_single ha hb hp14 hp6 hc hγ_eq hn
        (by rw [hrad_eq]; exact hg_mem n hn)
        (by rw [← hlevel_eq]; exact hg_sup n hn)).elim fun un hex_sn ↦
        hex_sn.elim fun sn hunsn ↦ ?_
      have hun_full : ∀ z ∈ auxTangentSpace un,
          |auxiliaryFunctionalIDeriv a b p (WithLp.toLp 2 (un, sn)) z| ≤
            (2 / √(n : ℝ)) * ‖z‖ := fun z hz ↦
        abs_auxiliaryFunctionalIDeriv_le_of_radial hp2 hp6.le (by positivity) hunsn.2.1 sn
          (fun w hw ↦ hunsn.2.2.2.2 w hw.1 (mem_auxRadialSubmodule_iff.mp hw.2)) hz
      exact ⟨un, sn, mem_radialMassSphere_iff.mpr
        ⟨hunsn.1, mem_radialSubmodule_iff.mp hunsn.2.1⟩,
        fun _ ↦ ⟨hunsn.2.2.1, hunsn.2.2.2.1, hun_full⟩⟩
    · exact ⟨u₀, 0, hu₀, fun h ↦ (hn h).elim⟩
  exact ⟨fun n ↦ (hall n).choose, fun n ↦ (hall n).choose_spec.choose,
    fun n ↦ (hall n).choose_spec.choose_spec.1, fun n ↦ (hall n).choose_spec.choose_spec.2⟩

end EkelandMinimax

/-! ### Pohozaev–Palais–Smale sequences (Proposition 3.5) -/

section PohozaevPalaisSmale

private lemma tendsto_one_div_sqrt_add_one :
    Tendsto (fun n : ℕ ↦ 1 / √((n : ℝ) + 1)) atTop (𝓝 0) := by
  have hatTop : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hsqrt : Tendsto (fun n : ℕ ↦ √((n : ℝ) + 1)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hatTop
  simpa only [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp hsqrt

private lemma sSup_unit_tangent_le_of_bound {a b p ε : ℝ} (hε : 0 ≤ ε) {v : H1R3}
    (hbd : ∀ h ∈ tangentSpace v, |kirchhoffEnergyDeriv a b p v h| ≤ ε * ‖h‖) :
    0 ≤ sSup ((fun h ↦ |kirchhoffEnergyDeriv a b p v h|) ''
      {h ∈ tangentSpace v | ‖h‖ ≤ 1}) ∧
    sSup ((fun h ↦ |kirchhoffEnergyDeriv a b p v h|) ''
      {h ∈ tangentSpace v | ‖h‖ ≤ 1}) ≤ ε := by
  let S := (fun h ↦ |kirchhoffEnergyDeriv a b p v h|) '' {h ∈ tangentSpace v | ‖h‖ ≤ 1}
  have h0_mem : (0 : ℝ) ∈ S :=
    ⟨0, ⟨(tangentSpace v).zero_mem, by rw [norm_zero]; exact zero_le_one⟩,
      by dsimp only; rw [(kirchhoffEnergyDeriv a b p v).map_zero, abs_zero]⟩
  have hub : ∀ y ∈ S, y ≤ ε := by
    rintro _ ⟨h, ⟨hh_tan, hh_norm⟩, rfl⟩
    exact (hbd h hh_tan).trans (mul_le_of_le_one_right hε hh_norm)
  exact ⟨le_csSup ⟨ε, hub⟩ h0_mem, csSup_le ⟨0, h0_mem⟩ hub⟩

private lemma norm_zero_one_productH :
    ‖(WithLp.toLp 2 ((0 : H1R3), (1 : ℝ)) : ProductH)‖ = 1 := by
  have hsq := WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 ((0 : H1R3), (1 : ℝ)) : ProductH)
  rw [WithLp.toLp_fst, WithLp.toLp_snd, norm_zero, norm_one] at hsq
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by linarith only [hsq])

private lemma norm_invFiberMap_zero_productH (h : H1R3) (s : ℝ) :
    ‖(WithLp.toLp 2 (invFiberMap h s, (0 : ℝ)) : ProductH)‖ ≤
      √(max 1 (Real.exp (-2 * s))) * ‖h‖ := by
  have hsq := WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 (invFiberMap h s, (0 : ℝ)) : ProductH)
  rw [WithLp.toLp_fst, WithLp.toLp_snd, norm_zero, zero_pow two_ne_zero, add_zero] at hsq
  have hinv := norm_invFiberMap_sq_le h s
  rw [← hsq] at hinv
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    (hinv.trans_eq (by rw [mul_pow, Real.sq_sqrt (by positivity)]))

private lemma pps_from_zero_snd_lifts {a b p c : ℝ} (hp14 : 14 / 3 ≤ p)
    {g : ℕ → C(Icc (0 : ℝ) 1, ProductH)} (hg_snd : ∀ n t, (g n t).snd = 0)
    {u : ℕ → H1R3} {s : ℕ → ℝ} (hu_sph : ∀ n, u n ∈ massSphereS c)
    (hspec : ∀ n : ℕ, 1 ≤ n →
      auxiliaryFunctionalI a b p (WithLp.toLp 2 (u n, s n)) ∈
        Icc (mountainPassLevel a b p c (barrierK a b p c) - 1 / (n : ℝ))
            (mountainPassLevel a b p c (barrierK a b p c) + 1 / (n : ℝ)) ∧
      sInf (range (fun t ↦ ‖WithLp.toLp 2 (u n, s n) - g n t‖)) ≤ 1 / √(n : ℝ) ∧
      ∀ z ∈ auxTangentSpace (u n),
        |auxiliaryFunctionalIDeriv a b p (WithLp.toLp 2 (u n, s n)) z| ≤
          (2 / √(n : ℝ)) * ‖z‖)
    {v : ℕ → H1R3} (hv_def : ∀ n, v n = fiberMap (u (n + 1)) (s (n + 1))) :
    (∀ n, v n ∈ massSphereS c) ∧
    Tendsto (fun n ↦ kirchhoffEnergy a b p (v n)) atTop
      (𝓝 (mountainPassLevel a b p c (barrierK a b p c))) ∧
    Tendsto (fun n ↦ kirchhoffP a b p (v n)) atTop (𝓝 0) ∧
    Tendsto (fun n ↦ sSup ((fun h ↦ |kirchhoffEnergyDeriv a b p (v n) h|) ''
      {h ∈ tangentSpace (v n) | ‖h‖ ≤ 1})) atTop (𝓝 0) ∧
    ∃ ε : ℕ → ℝ, (∀ n, 0 ≤ ε n) ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ n, ∀ h ∈ tangentSpace (v n),
        |kirchhoffEnergyDeriv a b p (v n) h| ≤ ε n * ‖h‖ := by
  have hp0 : p ≠ 0 := by linarith only [hp14]
  set γ := mountainPassLevel a b p c (barrierK a b p c)
  have hv_sph : ∀ n, v n ∈ massSphereS c := fun n ↦ by
    rw [hv_def n]; exact fiberMap_mem_massSphereS_iff.mpr (hu_sph (n + 1))
  have hinv_lim : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hsqrt_inv := tendsto_one_div_sqrt_add_one
  have h2sqrt_inv : Tendsto (fun n : ℕ ↦ 2 / √((n : ℝ) + 1)) atTop (𝓝 0) := by
    simpa only [mul_zero, mul_one_div] using hsqrt_inv.const_mul (2 : ℝ)
  have hE_lim : Tendsto (fun n ↦ kirchhoffEnergy a b p (v n)) atTop (𝓝 γ) := by
    refine tendsto_iff_dist_tendsto_zero.mpr
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hinv_lim
        (fun _ ↦ dist_nonneg) fun n ↦ ?_)
    have hI_mem := (hspec (n + 1) (Nat.le_add_left 1 n)).1
    rw [Nat.cast_add, Nat.cast_one] at hI_mem
    have hEq : kirchhoffEnergy a b p (v n) =
        auxiliaryFunctionalI a b p (WithLp.toLp 2 (u (n + 1), s (n + 1))) := by
      rw [hv_def n]
      exact (auxiliaryFunctionalI_eq_kirchhoffEnergy_fiberMap a b hp0
        (WithLp.toLp 2 (u (n + 1), s (n + 1)))).symm
    rw [Real.dist_eq, hEq, abs_sub_le_iff]
    exact ⟨by linarith only [hI_mem.2], by linarith only [hI_mem.1]⟩
  have hs_lim : Tendsto (fun n ↦ s (n + 1)) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsqrt_inv
        (fun _ ↦ norm_nonneg _) fun n ↦ ?_)
    have hdist_le := (hspec (n + 1) (Nat.le_add_left 1 n)).2.1
    rw [Nat.cast_add, Nat.cast_one] at hdist_le
    refine (le_csInf (range_nonempty _) ?_).trans hdist_le
    rintro _ ⟨t, rfl⟩
    have hsnd_eq : (WithLp.toLp 2 (u (n + 1), s (n + 1)) - g (n + 1) t).snd = s (n + 1) := by
      change s (n + 1) - (g (n + 1) t).snd = s (n + 1)
      rw [hg_snd, sub_zero]
    have hsq := WithLp.prod_norm_sq_eq_of_L2
      (WithLp.toLp 2 (u (n + 1), s (n + 1)) - g (n + 1) t)
    rw [hsnd_eq] at hsq
    have hfst_nn := sq_nonneg ‖(WithLp.toLp 2 (u (n + 1), s (n + 1)) - g (n + 1) t).fst‖
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith only [hsq, hfst_nn])
  have hP_lim : Tendsto (fun n ↦ kirchhoffP a b p (v n)) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2sqrt_inv
        (fun _ ↦ norm_nonneg _) fun n ↦ ?_)
    have hder := (hspec (n + 1) (Nat.le_add_left 1 n)).2.2
    have htan0 : (WithLp.toLp 2 ((0 : H1R3), (1 : ℝ)) : ProductH) ∈
        auxTangentSpace (u (n + 1)) :=
      mem_auxTangentSpace_iff.mpr (tangentSpace (u (n + 1))).zero_mem
    rw [Real.norm_eq_abs, hv_def n,
      ← auxiliaryFunctionalIDeriv_zero_one a b hp0 (u (n + 1)) (s (n + 1))]
    refine (hder (WithLp.toLp 2 ((0 : H1R3), (1 : ℝ))) htan0).trans_eq ?_
    rw [Nat.cast_add, Nat.cast_one, norm_zero_one_productH, mul_one]
  refine (fun (ε : ℕ → ℝ) (hε_def : ∀ n,
      ε n = (2 / √((n : ℝ) + 1)) * √(max 1 (Real.exp (-2 * s (n + 1))))) ↦ ?_)
    _ (fun _ ↦ rfl)
  have hε_nn : ∀ n, 0 ≤ ε n := fun n ↦ by rw [hε_def n]; positivity
  have hε_lim : Tendsto ε atTop (𝓝 0) := by
    have hmul : Tendsto (fun n ↦ -2 * s (n + 1)) atTop (𝓝 0) := by
      simpa only [mul_zero] using hs_lim.const_mul (-2 : ℝ)
    have hexp : Tendsto (fun n ↦ Real.exp (-2 * s (n + 1))) atTop (𝓝 1) := by
      simpa only [Function.comp_def, Real.exp_zero] using (Real.continuous_exp.tendsto 0).comp hmul
    have hmax : Tendsto (fun n ↦ max (1 : ℝ) (Real.exp (-2 * s (n + 1)))) atTop (𝓝 1) := by
      simpa only [max_self] using (tendsto_const_nhds (x := (1 : ℝ))).max hexp
    have hmax_lim : Tendsto (fun n ↦ √(max 1 (Real.exp (-2 * s (n + 1))))) atTop (𝓝 1) := by
      simpa only [Function.comp_def, Real.sqrt_one] using
        (Real.continuous_sqrt.tendsto 1).comp hmax
    rw [show ε = fun n : ℕ ↦ (2 / √((n : ℝ) + 1)) * √(max 1 (Real.exp (-2 * s (n + 1)))) from
      funext hε_def]
    simpa only [zero_mul] using h2sqrt_inv.mul hmax_lim
  have htan_bd : ∀ n, ∀ h ∈ tangentSpace (v n),
      |kirchhoffEnergyDeriv a b p (v n) h| ≤ ε n * ‖h‖ := by
    intro n h hh
    have hder := (hspec (n + 1) (Nat.le_add_left 1 n)).2.2
    have hh' : h ∈ tangentSpace (fiberMap (u (n + 1)) (s (n + 1))) := by rwa [← hv_def n]
    have hz_tan : (WithLp.toLp 2 (invFiberMap h (s (n + 1)), (0 : ℝ)) : ProductH) ∈
        auxTangentSpace (u (n + 1)) :=
      mem_auxTangentSpace_iff.mpr (invFiberMap_mem_tangentSpace_iff.mpr hh')
    rw [hv_def n, ← auxiliaryFunctionalIDeriv_invFiberMap_zero a b p (u (n + 1)) h (s (n + 1))]
    refine (hder (WithLp.toLp 2 (invFiberMap h (s (n + 1)), (0 : ℝ))) hz_tan).trans ?_
    rw [Nat.cast_add, Nat.cast_one, hε_def n, mul_assoc]
    exact mul_le_mul_of_nonneg_left (norm_invFiberMap_zero_productH h (s (n + 1))) (by positivity)
  have hsSup_lim : Tendsto (fun n ↦ sSup ((fun h ↦ |kirchhoffEnergyDeriv a b p (v n) h|) ''
      {h ∈ tangentSpace (v n) | ‖h‖ ≤ 1})) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hε_lim
      (fun n ↦ (sSup_unit_tangent_le_of_bound (hε_nn n) (htan_bd n)).1)
      (fun n ↦ (sSup_unit_tangent_le_of_bound (hε_nn n) (htan_bd n)).2)
  exact ⟨hv_sph, hE_lim, hP_lim, hsSup_lim, ε, hε_nn, hε_lim, htan_bd⟩

private def zeroSndLift (h : C(Icc (0 : ℝ) 1, H1R3)) : C(Icc (0 : ℝ) 1, ProductH) where
  toFun t := WithLp.toLp 2 (h t, (0 : ℝ))
  continuous_toFun := continuous_toLp_prod h.continuous (continuous_const (y := (0 : ℝ)))

private lemma zeroSndLift_mem_aux {a b p c K : ℝ} {h : C(Icc (0 : ℝ) 1, H1R3)}
    (hh : h ∈ mountainPassPaths a b p c K) :
    zeroSndLift h ∈ auxMountainPassPaths a b p c K := by
  rw [mountainPassPaths_def] at hh; rw [auxMountainPassPaths_def]
  exact ⟨fun t ↦ hh.1 t, hh.2.1, rfl, hh.2.2, rfl⟩

private lemma zeroSndLift_sup_eq {a b p : ℝ} (hp : p ≠ 0) (h : C(Icc (0 : ℝ) 1, H1R3)) :
    sSup (range (fun t ↦ auxiliaryFunctionalI a b p (zeroSndLift h t))) =
      sSup (range (fun t ↦ kirchhoffEnergy a b p (h t))) := by
  refine congrArg (fun f ↦ sSup (range f)) (funext fun t ↦ ?_)
  change auxiliaryFunctionalI a b p (WithLp.toLp 2 (h t, (0 : ℝ))) = _
  rw [auxiliaryFunctionalI_eq_kirchhoffEnergy_fiberMap a b hp, WithLp.toLp_fst, WithLp.toLp_snd,
    fiberMap_zero_s]

/-- Existence of a Pohozaev–Palais–Smale sequence on $S(c)$ at level $\gamma_c$
(Proposition 3.5). -/
theorem pro_PPS {a b p c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hp14 : 14 / 3 ≤ p) (hp6 : p < 6) (hc : 0 < c) :
    ∃ v : ℕ → H1R3,
      (∀ n, v n ∈ massSphereS c) ∧
      Tendsto (fun n ↦ kirchhoffEnergy a b p (v n)) atTop
        (𝓝 (mountainPassLevel a b p c (barrierK a b p c))) ∧
      Tendsto (fun n ↦ kirchhoffP a b p (v n)) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ sSup ((fun h ↦ |kirchhoffEnergyDeriv a b p (v n) h|) ''
        {h ∈ tangentSpace (v n) | ‖h‖ ≤ 1})) atTop (𝓝 0) := by
  have hp0 : p ≠ 0 := by linarith only [hp14]
  set K := barrierK a b p c
  have hK_pos := barrierK_pos (b := b) (c := c) ha hp14
  refine (nonempty_mountainPassPaths ha hb hp14 hp6 hc hK_pos).elim fun h_def hh_def ↦ ?_
  have hex (n : ℕ) : ∃ h ∈ mountainPassPaths a b p c K,
      1 ≤ n → sSup (range (fun t ↦ kirchhoffEnergy a b p (h t))) ≤
        mountainPassLevel a b p c K + 1 / (n : ℝ) := by
    by_cases hn : 1 ≤ n
    · have hn_pos : (0 : ℝ) < 1 / (n : ℝ) :=
        div_pos one_pos (by exact_mod_cast (Nat.pos_of_ne_zero (by omega)))
      have hlt_inf : sInf ((fun h : C(Icc (0 : ℝ) 1, H1R3) ↦
          sSup (range (fun t ↦ kirchhoffEnergy a b p (h t)))) ''
          mountainPassPaths a b p c K) < mountainPassLevel a b p c K + 1 / (n : ℝ) := by
        rw [← mountainPassLevel_def]; exact lt_add_of_pos_right _ hn_pos
      refine (exists_lt_of_csInf_lt (Set.Nonempty.image _ ⟨h_def, hh_def⟩) hlt_inf).elim
        fun y hy ↦ hy.1.elim fun h hh ↦ ?_
      exact ⟨h, hh.1, fun _ ↦ (hh.2.trans_lt hy.2).le⟩
    · exact ⟨h_def, hh_def, fun h ↦ (hn h).elim⟩
  refine (fun (h_seq : ℕ → C(Icc (0 : ℝ) 1, H1R3))
      (hh_mem : ∀ n, h_seq n ∈ mountainPassPaths a b p c K)
      (hh_sup : ∀ n, 1 ≤ n → sSup (range (fun t ↦ kirchhoffEnergy a b p (h_seq n t))) ≤
        mountainPassLevel a b p c K + 1 / (n : ℝ)) ↦ ?_)
    (fun n ↦ (hex n).choose) (fun n ↦ (hex n).choose_spec.1) (fun n ↦ (hex n).choose_spec.2)
  refine (pro_3_4 ha hb hp14 hp6 hc (g := fun n ↦ zeroSndLift (h_seq n))
    (fun n _ ↦ zeroSndLift_mem_aux (hh_mem n))
    (fun n hn ↦ by rw [zeroSndLift_sup_eq hp0, pro_3_3 hp0]; exact hh_sup n hn)).elim
    fun u hex_s ↦ hex_s.elim fun s hus ↦ ?_
  refine (fun (v : ℕ → H1R3) (hv_def : ∀ n, v n = fiberMap (u (n + 1)) (s (n + 1))) ↦ ?_)
    _ (fun _ ↦ rfl)
  have hpps := pps_from_zero_snd_lifts hp14 (g := fun n ↦ zeroSndLift (h_seq n))
    (fun _ _ ↦ rfl) hus.1 hus.2 hv_def
  exact ⟨v, hpps.1, hpps.2.1, hpps.2.2.1, hpps.2.2.2.1⟩

/-- Existence of a radial Pohozaev–Palais–Smale sequence $v_n \in S_r(c)$ at level $\gamma_c$
with an explicit quantitative tangent-derivative rate $\varepsilon_n \to 0$
(radial counterpart of Proposition 3.5). -/
theorem radial_pro_PPS {a b p c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hp14 : 14 / 3 ≤ p) (hp6 : p < 6) (hc : 0 < c) :
    ∃ v : ℕ → H1R3,
      (∀ n, v n ∈ radialMassSphere c) ∧
      Tendsto (fun n ↦ kirchhoffEnergy a b p (v n)) atTop
        (𝓝 (mountainPassLevel a b p c (barrierK a b p c))) ∧
      Tendsto (fun n ↦ kirchhoffP a b p (v n)) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ sSup ((fun h ↦ |kirchhoffEnergyDeriv a b p (v n) h|) ''
        {h ∈ tangentSpace (v n) | ‖h‖ ≤ 1})) atTop (𝓝 0) ∧
      ∃ ε : ℕ → ℝ, (∀ n, 0 ≤ ε n) ∧ Tendsto ε atTop (𝓝 0) ∧
        ∀ n, ∀ h ∈ tangentSpace (v n),
          |kirchhoffEnergyDeriv a b p (v n) h| ≤ ε n * ‖h‖ := by
  have hp0 : p ≠ 0 := by linarith only [hp14]
  set K := barrierK a b p c
  have hK_pos := barrierK_pos (b := b) (c := c) ha hp14
  refine (nonempty_radialMountainPassPaths ha hb hp14 hp6 hc hK_pos).elim fun h_def hh_def ↦ ?_
  have hex (n : ℕ) : ∃ h ∈ radialMountainPassPaths a b p c K,
      1 ≤ n → sSup (range (fun t ↦ kirchhoffEnergy a b p (h t))) ≤
        radialMountainPassLevel a b p c K + 1 / (n : ℝ) := by
    by_cases hn : 1 ≤ n
    · have hn_pos : (0 : ℝ) < 1 / (n : ℝ) :=
        div_pos one_pos (by exact_mod_cast (Nat.pos_of_ne_zero (by omega)))
      have hlt_inf : sInf ((fun h : C(Icc (0 : ℝ) 1, H1R3) ↦
          sSup (range (fun t ↦ kirchhoffEnergy a b p (h t)))) ''
          radialMountainPassPaths a b p c K) < radialMountainPassLevel a b p c K + 1 / (n : ℝ) := by
        rw [← radialMountainPassLevel_def]; exact lt_add_of_pos_right _ hn_pos
      refine (exists_lt_of_csInf_lt (Set.Nonempty.image _ ⟨h_def, hh_def⟩) hlt_inf).elim
        fun y hy ↦ hy.1.elim fun h hh ↦ ?_
      exact ⟨h, hh.1, fun _ ↦ (hh.2.trans_lt hy.2).le⟩
    · exact ⟨h_def, hh_def, fun h ↦ (hn h).elim⟩
  refine (fun (h_seq : ℕ → C(Icc (0 : ℝ) 1, H1R3))
      (hh_mem : ∀ n, h_seq n ∈ radialMountainPassPaths a b p c K)
      (hh_sup : ∀ n, 1 ≤ n → sSup (range (fun t ↦ kirchhoffEnergy a b p (h_seq n t))) ≤
        radialMountainPassLevel a b p c K + 1 / (n : ℝ)) ↦ ?_)
    (fun n ↦ (hex n).choose) (fun n ↦ (hex n).choose_spec.1) (fun n ↦ (hex n).choose_spec.2)
  have hg_rad : ∀ n : ℕ, 1 ≤ n →
      zeroSndLift (h_seq n) ∈ radialAuxMountainPassPaths a b p c K := fun n _ ↦ by
    have hh := hh_mem n
    rw [radialMountainPassPaths_def] at hh
    rw [radialAuxMountainPassPaths_def]
    exact ⟨zeroSndLift_mem_aux hh.1, fun t ↦ hh.2 t⟩
  refine (radial_pro_3_4 ha hb hp14 hp6 hc (g := fun n ↦ zeroSndLift (h_seq n)) hg_rad
    (fun n hn ↦ by rw [zeroSndLift_sup_eq hp0, radial_pro_3_3 hp0]; exact hh_sup n hn)).elim
    fun u hex_s ↦ hex_s.elim fun s hus ↦ ?_
  have hu_sph : ∀ n, u n ∈ massSphereS c := fun n ↦ (mem_radialMassSphere_iff.mp (hus.1 n)).1
  refine (fun (v : ℕ → H1R3) (hv_def : ∀ n, v n = fiberMap (u (n + 1)) (s (n + 1))) ↦ ?_)
    _ (fun _ ↦ rfl)
  have hpps := pps_from_zero_snd_lifts hp14 (g := fun n ↦ zeroSndLift (h_seq n))
    (fun _ _ ↦ rfl) hu_sph hus.2 hv_def
  refine ⟨v, fun n ↦ ?_, hpps.2.1, hpps.2.2.1, hpps.2.2.2.1, hpps.2.2.2.2⟩
  refine mem_radialMassSphere_iff.mpr ⟨hpps.1 n, ?_⟩
  rw [hv_def n]
  exact fiberMap_isRadial_iff.mpr (mem_radialMassSphere_iff.mp (hus.1 (n + 1))).2

end PohozaevPalaisSmale

/-! ### Hilbert-space Lagrange multiplier rule (Eq. (4.1)) -/

section LagrangeMultiplier

private lemma opNorm_sub_riesz_proj_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (L M : H →L[ℝ] ℝ) {c ε : ℝ} (hc : 0 < c)
    (hε : 0 ≤ ε) {v : H} (hv : M v = c ^ 2) (htan : ∀ h : H, M h = 0 → |L h| ≤ ε * ‖h‖) :
    ∃ lam : ℝ, ‖L - lam • M‖ ≤ ε := by
  let ψ : H := (InnerProductSpace.toDual ℝ H).symm M
  have hψ : ∀ w : H, ⟪ψ, w⟫_ℝ = M w := fun _ ↦ InnerProductSpace.toDual_symm_apply
  have hψ_ne : ψ ≠ 0 := by
    intro h0
    have hz : M v = 0 := (hψ v).symm.trans (by rw [h0, inner_zero_left])
    exact (pow_ne_zero 2 hc.ne') (hv.symm.trans hz)
  have hsq_pos : 0 < ‖ψ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hψ_ne)
  refine ⟨L ψ / ‖ψ‖ ^ 2, ContinuousLinearMap.opNorm_le_bound _ hε fun w ↦ ?_⟩
  let α : ℝ := ⟪ψ, w⟫_ℝ / ‖ψ‖ ^ 2
  let h : H := w - α • ψ
  have hh_orth : ⟪ψ, h⟫_ℝ = 0 := by
    dsimp only [h, α]
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ hsq_pos.ne', sub_self]
  have hh_M : M h = 0 := (hψ h).symm.trans hh_orth
  have hh_norm : ‖h‖ ≤ ‖w‖ := by
    have hw_eq : w = h + α • ψ := by dsimp only [h]; rw [sub_add_cancel]
    have hw_sq : ‖w‖ ^ 2 = ‖h‖ ^ 2 + ‖α • ψ‖ ^ 2 := by
      rw [hw_eq, norm_add_sq_real, real_inner_smul_right, real_inner_comm, hh_orth, mul_zero,
        mul_zero, add_zero]
    have hnn := sq_nonneg ‖α • ψ‖
    exact (sq_le_sq₀ (norm_nonneg h) (norm_nonneg w)).mp (by linarith only [hw_sq, hnn])
  have hLh : L h = L w - α * L ψ := by
    dsimp only [h]; rw [L.map_sub, L.map_smul, smul_eq_mul]
  have heval : (L - (L ψ / ‖ψ‖ ^ 2) • M) w = L h := by
    change L w - (L ψ / ‖ψ‖ ^ 2) * M w = L h
    rw [hLh, ← hψ w]; dsimp only [α]; ring
  rw [heval, Real.norm_eq_abs]
  exact (htan h hh_M).trans (mul_le_mul_of_nonneg_left hh_norm hε)

/-- Constrained Hilbert-space Lagrange multiplier rule along the mass sphere $S(c)$ ($c > 0$) for
any functional $\varphi : H^1(\mathbb{R}^3) \to \mathbb{R}$. -/
theorem lagrange_multiplier_fderiv {c : ℝ} (hc : 0 < c) {φ : H1R3 → ℝ}
    {v : ℕ → H1R3} (hv : ∀ n, v n ∈ massSphereS c)
    {ε : ℕ → ℝ} (hε_nn : ∀ n, 0 ≤ ε n) (hε_lim : Tendsto ε atTop (𝓝 0))
    (htan : ∀ n, ∀ h ∈ tangentSpace (v n), |fderiv ℝ φ (v n) h| ≤ ε n * ‖h‖) :
    ∃ lam : ℕ → ℝ,
      Tendsto (fun n ↦ ‖fderiv ℝ φ (v n) - lam n • fderiv ℝ massFunctional (v n)‖)
        atTop (𝓝 0) := by
  have hall (n : ℕ) : ∃ lam : ℝ,
      ‖fderiv ℝ φ (v n) - lam • fderiv ℝ massFunctional (v n)‖ ≤ ε n := by
    rw [(hasFDerivAt_massFunctional (v n)).fderiv]
    refine opNorm_sub_riesz_proj_le (fderiv ℝ φ (v n)) (massFunctionalDeriv (v n))
      hc (hε_nn n) (v := v n) ?_ fun h hh ↦
        htan n h (mem_tangentSpace_iff_massFunctionalDeriv.mpr hh)
    rw [massFunctionalDeriv_apply, real_inner_self_eq_norm_sq, ← l2NormSq_def,
      mem_massSphereS_iff_l2NormSq.mp (hv n)]
  exact ⟨fun n ↦ (hall n).choose,
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hε_lim
      (fun _ ↦ norm_nonneg _) fun n ↦ (hall n).choose_spec⟩

/-- Lagrange multiplier rule on $S(c)$ (Eq. (4.1), `main.tex:577-580`): if
$v_n \in S(c)$ satisfies $|E'(v_n) h| \le \varepsilon_n \|h\|$ for all $h \in T_{v_n}$ with
$\varepsilon_n \to 0$, then there exists $\lambda_n \in \mathbb{R}$ with
$\|E'(v_n) - \lambda_n \Psi'(v_n)\|_{H^{-1}} \to 0$. -/
theorem lagrange_multiplier_rule {a b p c : ℝ} (hp2 : 2 < p) (hp6 : p ≤ 6) (hc : 0 < c)
    {v : ℕ → H1R3} (hv : ∀ n, v n ∈ massSphereS c)
    {ε : ℕ → ℝ} (hε_nn : ∀ n, 0 ≤ ε n) (hε_lim : Tendsto ε atTop (𝓝 0))
    (htan : ∀ n, ∀ h ∈ tangentSpace (v n), |kirchhoffEnergyDeriv a b p (v n) h| ≤ ε n * ‖h‖) :
    ∃ lam : ℕ → ℝ,
      Tendsto (fun n ↦ ‖kirchhoffEnergyDeriv a b p (v n) -
        lam n • massFunctionalDeriv (v n)‖) atTop (𝓝 0) := by
  have hE_eq : ∀ n, fderiv ℝ (kirchhoffEnergy a b p) (v n) = kirchhoffEnergyDeriv a b p (v n) :=
    fun n ↦ (hasFDerivAt_kirchhoffEnergy hp2 hp6 a b (v n)).fderiv
  have hM_eq : ∀ n, fderiv ℝ massFunctional (v n) = massFunctionalDeriv (v n) :=
    fun n ↦ (hasFDerivAt_massFunctional (v n)).fderiv
  obtain ⟨lam, hlam⟩ := lagrange_multiplier_fderiv hc (φ := kirchhoffEnergy a b p) hv hε_nn hε_lim
    fun n h hh ↦ by rw [hE_eq n]; exact htan n h hh
  refine ⟨lam, ?_⟩
  simpa only [hE_eq, hM_eq] using hlam

end LagrangeMultiplier

end Papers.arxiv_2103_07174

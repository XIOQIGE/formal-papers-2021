module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin Eilertsen, Marc R. Roussel, Santiago
   Schnell, Sebastian Walcher, "On the quasi-steady-state approximation in an open
   Michaelis--Menten reaction mechanism", arXiv:2101.05532, https://arxiv.org/abs/2101.05532,
   DOI: https://doi.org/10.3934/math.2021398. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2101_05532.PoincareCharts
public import Papers.arxiv_2101_05532.Qualitative

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Fin.VecNotation
import Papers.arxiv_2101_05532.ChartInstability
import Papers.arxiv_2101_05532.ChartStability
import Papers.arxiv_2101_05532.ChartU1NormalForm
import TauCeti.Analysis.ODE.ScalarLinear

/-!
# Chart $U_1$ Equilibria $P_1$ and $P_3$ on the Poincaré Sphere

Complete stability and center-manifold tangency classification of the equatorial equilibria $P_1$
(subcritical degenerate saddle vs. supercritical degenerate attracting node) and $P_3$ (repelling
node with $-P_3$ attracting) in chart $U_1$ and on `poincareSphere` (`arXiv:2101.05532v1`,
Appendix B, Lemma ``).

## Main declarations

* `Papers.arxiv_2101_05532.ReactionRates.sphereField_equator_arc_tendsto_equatorP1`,
  `not_isSphereStableOn_upper_equatorP1_of_subcritical`, `tendsto_poincareU1_tangent_atBot`,
  `isLocallyAsymptoticallyStable_poincareU1Field_zero_of_supercritical`,
  `isSphereAsymptoticallyStableOn_equatorP1_of_supercritical`,
  `exists_nhds_poincareU1_supercritical_tangent`.
* `Papers.arxiv_2101_05532.ReactionRates.hasFDerivAt_poincareU1Field_neg_one`,
  `isLocallyAsymptoticallyStable_neg_poincareU1Field_neg_one`,
  `isSphereAsymptoticallyStableOn_neg_equatorP3`, `not_isSphereStableOn_equatorP3`,
  `isSphereAsymptoticallyStableOn_antipode_P3`.

## Source correspondence

* `openMM1.tex` Appendix B, Lemma `` (lines 947--993).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2101_05532

open Asymptotics Filter Function Matrix Metric ODE Set Topology
open scoped NNReal RealInnerProductSpace

namespace ReactionRates

/-- For $k_1 > 0$, every global trajectory of `sphereField` starting on the open equatorial arc
$\{X \in S^2 \mid X_3 = 0,\; X_1 > 0,\; X_2 > -X_1\}$ stays on the equator and converges to
`equatorP1` as $t \to +\infty$. -/
theorem sphereField_equator_arc_tendsto_equatorP1 (r : ReactionRates) (hk1 : 0 < r.k1)
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : ∀ t : ℝ, HasDerivAt γ (r.sphereField (γ t)) t)
    (hS0 : γ 0 ∈ poincareSphere) (h2_0 : γ 0 2 = 0) (h0_pos : 0 < γ 0 0)
    (harc : -γ 0 0 < γ 0 1) :
    (∀ t : ℝ, γ t 2 = 0) ∧ Tendsto γ atTop (𝓝 equatorP1) := by
  have hS : ∀ t : ℝ, γ t ∈ poincareSphere := fun t ↦ sphere_mem_of_deriv r hγ hS0 t
  have h2 : ∀ t : ℝ, γ t 2 = 0 := fun t ↦
    (r.sphereField_sol_equator_sign convex_univ.ordConnected
      (fun s _ ↦ (hγ s).hasDerivWithinAt) (mem_univ 0) (mem_univ t)).1 h2_0
  have hcγ : Continuous γ := continuous_iff_continuousAt.mpr fun t ↦ (hγ t).continuousAt
  have hsum_pos : ∀ t ≥ 0, 0 < γ t 0 + γ t 1 := fun t ht ↦ by
    by_contra hnot; push Not at hnot
    let B := Ici (0 : ℝ) ∩ {s | γ s 0 + γ s 1 ≤ 0}
    have hB_cl : IsClosed B := isClosed_Ici.inter (isClosed_le
      (((EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.comp
        hcγ).add ((EuclideanSpace.proj (1 : Fin 3) :
          EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.comp hcγ)) continuous_const)
    obtain ⟨t₁, ht₁B, ht₁_pos, hlt⟩ := first_hit_closed_Icc (T := t) (B := Icc 0 t ∩ B)
      (isClosed_Icc.inter hB_cl) inter_subset_left
      (fun h ↦ by have h0 : γ 0 0 + γ 0 1 ≤ 0 := h.2.2; linarith)
      ⟨t, ⟨ht, le_rfl⟩, ht, hnot⟩
    have hsum0 : γ t₁ 0 + γ t₁ 1 = 0 := by
      refine le_antisymm ht₁B.2.2 ?_
      exact ge_of_tendsto ((((EuclideanSpace.proj (0 : Fin 3) :
          EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.comp hcγ).add
          ((EuclideanSpace.proj (1 : Fin 3) :
            EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.comp hcγ)).continuousAt.mono_left
          (nhdsWithin_le_nhds (s := Iio t₁)))
        (eventually_nhdsWithin_iff.mpr <| Filter.eventually_of_mem (Ioi_mem_nhds ht₁_pos)
          fun s hs1 (hs2 : s < t₁) ↦ le_of_not_gt fun hlt' ↦ hlt s ⟨hs1.le, hs2⟩
            ⟨⟨hs1.le, hs2.le.trans ht₁B.1.2⟩, hs1.le, hlt'.le⟩)
    have hX1 : γ t₁ 1 = -γ t₁ 0 := by linarith
    have hn := mem_poincareSphere_iff.mp (hS t₁)
    rw [h2 t₁, hX1] at hn
    have hsq : γ t₁ 0 ^ 2 = 1 / 2 := by linarith
    have heq : γ t₁ = equatorP3 ∨ γ t₁ = -equatorP3 := by
      have hrt : γ t₁ 0 = 1 / Real.sqrt 2 ∨ γ t₁ 0 = -(1 / Real.sqrt 2) :=
        eq_or_eq_neg_of_sq_eq_sq _ _ (by rw [hsq, div_pow, one_pow, Real.sq_sqrt (by norm_num)])
      rcases hrt with h | h
      · exact Or.inl (by ext i; fin_cases i <;> simp [h, hX1, h2 t₁])
      · exact Or.inr (by ext i; fin_cases i <;> simp [h, hX1, h2 t₁])
    have hconst : ∀ s, γ s = γ t₁ := fun s ↦ by
      have hf : r.sphereField (γ t₁) = 0 :=
        (r.sphereField_equator_equilibria_iff hk1.ne' (hS t₁) (h2 t₁)).mpr <| by
          rcases heq with h | h <;> [exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))));
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))]
      have hd1 : ∀ u, HasDerivAt (fun τ ↦ γ (τ + t₁)) (r.sphereField (γ (u + t₁))) u := fun u ↦
        ((hγ (u + t₁)).scomp u ((hasDerivAt_id u).add_const t₁)).congr_deriv (by simp)
      have hd2 : ∀ u, HasDerivAt (fun _ : ℝ ↦ γ t₁) (r.sphereField (γ t₁)) u := fun u ↦ by
        rw [hf]; exact hasDerivAt_const u (γ t₁)
      have huniq := (r.existsUnique_globalSolution_sphereField (γ t₁)).choose_spec.2.2.2
      have h1 := huniq (fun τ ↦ γ (τ + t₁)) (by simp) hd1
      have h2' := huniq (fun _ ↦ γ t₁) rfl hd2
      have := congrFun (h1.trans h2'.symm) (s - t₁); simpa [sub_add_cancel] using this
    have := hconst 0; rw [this] at harc; linarith
  have h0_ge : ∀ t ≥ 0, 0 < γ t 0 := fun t ht ↦ by
    by_contra hnot; push Not at hnot
    obtain ⟨t₁, ht₁B, ht₁_pos, hlt⟩ := first_hit_closed_Icc
      (isClosed_Icc.inter ((isClosed_le ((EuclideanSpace.proj (0 : Fin 3) :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.comp hcγ) continuous_const)))
      inter_subset_left (fun h ↦ by linarith [show γ 0 0 ≤ 0 from h.2]) ⟨t, ⟨ht, le_rfl⟩, hnot⟩
    have ht1_0 : γ t₁ 0 = 0 := le_antisymm ht₁B.2 <| by
      exact ge_of_tendsto (((EuclideanSpace.proj (0 : Fin 3) :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.comp hcγ).continuousAt.mono_left
        (nhdsWithin_le_nhds (s := Iio t₁)))
        (eventually_nhdsWithin_iff.mpr <| Filter.eventually_of_mem (Ioi_mem_nhds ht₁_pos)
          fun s hs1 (hs2 : s < t₁) ↦ le_of_not_gt fun hlt' ↦ hlt s ⟨hs1.le, hs2⟩
            ⟨⟨hs1.le, hs2.le.trans ht₁B.1.2⟩, hlt'.le⟩)
    have h1_pos : 0 < γ t₁ 1 := by linarith [hsum_pos t₁ ht₁B.1.1]
    have hd0 : HasDerivAt (fun s ↦ γ s 0) (r.k1 * γ t₁ 1 ^ 3 * 0) t₁ := by
      have hc := (EuclideanSpace.proj (0 : Fin 3) :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t₁ (hγ t₁)
      refine hc.congr_deriv ?_
      simp [sphereField_apply_zero, homogSDot_apply, homogCDot_apply, ht1_0, h2 t₁]
    have hn := mem_poincareSphere_iff.mp (hS t₁)
    rw [ht1_0, h2 t₁, zero_pow two_ne_zero, zero_add, add_zero] at hn
    have h1_eq : γ t₁ 1 = 1 := by nlinarith
    have hXeq : γ t₁ = equatorP2 := by ext i; fin_cases i <;> simp [ht1_0, h1_eq, h2 t₁]
    have hf : r.sphereField (γ t₁) = 0 := hXeq ▸
      (r.sphereField_equator_equilibria_iff hk1.ne' equatorP2_mem_poincareSphere
        equatorP2_two).mpr (Or.inr (Or.inr (Or.inl rfl)))
    have hd1 : ∀ u, HasDerivAt (fun τ ↦ γ (τ + t₁)) (r.sphereField (γ (u + t₁))) u := fun u ↦
      ((hγ (u + t₁)).scomp u ((hasDerivAt_id u).add_const t₁)).congr_deriv (by simp)
    have hd2 : ∀ u, HasDerivAt (fun _ : ℝ ↦ γ t₁) (r.sphereField (γ t₁)) u := fun u ↦ by
      rw [hf]; exact hasDerivAt_const u (γ t₁)
    have huniq := (r.existsUnique_globalSolution_sphereField (γ t₁)).choose_spec.2.2.2
    have h1 := huniq (fun τ ↦ γ (τ + t₁)) (by simp) hd1
    have h2' := huniq (fun _ ↦ γ t₁) rfl hd2
    have h0_eq : γ 0 = γ t₁ := by simpa using congrFun (h1.trans h2'.symm) (-t₁)
    exact absurd (h0_eq ▸ h0_pos) (by rw [ht1_0]; exact lt_irrefl 0)
  have hU1_lt : ∀ t ≥ 0, -1 < (projChartU1 (γ t)).1 := fun t ht ↦ by
    rw [projChartU1_fst, lt_div_iff₀ (h0_ge t ht)]; linarith [hsum_pos t ht]
  let x₂ : ℝ → ℝ := fun t ↦ γ t 1 / γ t 0
  have hx2_eq : ∀ t, x₂ t = (projChartU1 (γ t)).1 := fun t ↦ (projChartU1_fst (γ t)).symm
  have hx2_d : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt x₂ (-r.k1 * γ t 0 * (1 + x₂ t) * x₂ t) (Ici 0) t := fun t ht ↦ by
    have hconj := r.hasDerivWithinAt_projChartU1_of_sphereField (J := Ici 0)
      (fun s _ ↦ hS s) (fun s hs ↦ (h0_ge s hs).ne') (fun s _ ↦ (hγ s).hasDerivWithinAt) ht
    have h1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t hconj
    refine (h1.congr (fun s _ ↦ (projChartU1_fst (γ s)).symm)
      (projChartU1_fst (γ t)).symm).congr_deriv ?_
    rw [ContinuousLinearMap.coe_fst', Prod.smul_fst, smul_eq_mul, poincareU1Field_fst,
      projChartU1_fst, projChartU1_snd, h2 t]
    dsimp only [x₂]; ring
  have hx2_sq_d : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt (fun s ↦ x₂ s ^ 2) (-2 * r.k1 * γ t 0 * (1 + x₂ t) * x₂ t ^ 2)
        (Ici 0) t := fun t ht ↦
    ((hx2_d t ht).pow 2).congr_deriv (by ring)
  have hx2_sq_anti : AntitoneOn (fun t ↦ x₂ t ^ 2) (Ici 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (fun t ht ↦ (hx2_sq_d t ht).continuousWithinAt)
      (fun t ht ↦ (hx2_sq_d t (interior_subset ht)).mono interior_subset) fun t ht ↦ by
        have ht0 : 0 ≤ t := interior_subset ht
        have hpos1 : 0 < 1 + x₂ t := by linarith [hx2_eq t ▸ hU1_lt t ht0]
        have hpos_prod : 0 ≤ 2 * r.k1 * γ t 0 * (1 + x₂ t) * x₂ t ^ 2 :=
          mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hk1.le)
            (h0_ge t ht0).le) hpos1.le) (sq_nonneg _)
        linarith
  have h1_sq : ∀ t ≥ 0, γ t 0 ^ 2 * (1 + x₂ t ^ 2) = 1 := fun t ht ↦ by
    have hn := mem_poincareSphere_iff.mp (hS t)
    rw [h2 t, zero_pow two_ne_zero, add_zero] at hn
    have hmul : γ t 1 = x₂ t * γ t 0 := (div_mul_cancel₀ _ (h0_ge t ht).ne').symm
    rw [hmul] at hn; linarith
  let c₀ : ℝ := 1 / Real.sqrt (1 + x₂ 0 ^ 2)
  have hc₀ : 0 < c₀ := div_pos one_pos (Real.sqrt_pos.mpr (by positivity))
  have hc₀_le : ∀ t ≥ 0, c₀ ≤ γ t 0 := fun t ht ↦ by
    have hsq_le : x₂ t ^ 2 ≤ x₂ 0 ^ 2 := hx2_sq_anti (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
    have hden : 1 + x₂ t ^ 2 ≤ 1 + x₂ 0 ^ 2 := by linarith
    have hid1 : γ t 0 ^ 2 = 1 / (1 + x₂ t ^ 2) := eq_one_div_of_mul_eq_one_left (h1_sq t ht)
    have hid0 : c₀ ^ 2 = 1 / (1 + x₂ 0 ^ 2) := by
      dsimp [c₀]; rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
    have hinv : c₀ ^ 2 ≤ γ t 0 ^ 2 := by
      rw [hid1, hid0]; exact one_div_le_one_div_of_le (by positivity) hden
    rwa [← abs_of_pos hc₀, ← abs_of_pos (h0_ge t ht), ← sq_le_sq]
  let m₀ : ℝ := min 1 (1 + x₂ 0)
  have hm₀ : 0 < m₀ := lt_min one_pos (by linarith [hx2_eq 0 ▸ hU1_lt 0 le_rfl])
  have hm₀_le : ∀ t ≥ 0, m₀ ≤ 1 + x₂ t := fun t ht ↦ by
    have hsq_le : x₂ t ^ 2 ≤ x₂ 0 ^ 2 := hx2_sq_anti (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
    rcases le_or_gt 0 (x₂ 0) with hx0 | hx0
    · have hx2_cont : ContinuousOn x₂ (Ici 0) := fun s hs ↦ (hx2_d s hs).continuousWithinAt
      have hg_cont : ContinuousOn (fun s ↦ -r.k1 * γ s 0 * (1 + x₂ s)) (Ici 0) :=
        ((continuousOn_const.mul ((EuclideanSpace.proj (0 : Fin 3) :
          EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.comp_continuousOn
          hcγ.continuousOn)).mul (continuousOn_const.add hx2_cont))
      have heq := TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul ordConnected_Ici
        hg_cont (fun s hs ↦ by simpa only [smul_eq_mul] using (hx2_d s hs).congr_deriv (by ring))
        (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht)
      have hx_nn : 0 ≤ x₂ t := by rw [heq, smul_eq_mul]; exact mul_nonneg (Real.exp_pos _).le hx0
      exact (min_le_left _ _).trans (by linarith)
    · have habs : |x₂ t| ≤ |x₂ 0| := sq_le_sq.mp hsq_le
      rw [abs_of_neg hx0] at habs
      exact (min_le_right _ _).trans (by linarith [(abs_le.mp habs).1])
  have hx2_tend : Tendsto x₂ atTop (𝓝 0) :=
    tendsto_zero_of_sq_deriv_damped (T₀ := 0) (α := 2 * r.k1 * c₀ * m₀) (by positivity)
      hx2_sq_d (fun t ht ↦ by
        have hm1 : 2 * r.k1 * c₀ * m₀ ≤ 2 * r.k1 * γ t 0 * (1 + x₂ t) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hc₀_le t ht) (by positivity))
            (hm₀_le t ht) hm₀.le (mul_nonneg (by positivity) (h0_ge t ht).le)
        have hm2 := mul_le_mul_of_nonneg_right hm1 (sq_nonneg (x₂ t))
        rw [add_zero]; linarith)
      tendsto_const_nhds
  have hγ0_lim : Tendsto (fun t ↦ γ t 0) atTop (𝓝 1) := by
    have hlim : Tendsto (fun t ↦ 1 / Real.sqrt (1 + x₂ t ^ 2)) atTop (𝓝 1) := by
      have hs := (Real.continuous_sqrt.tendsto 1).comp
        (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (hx2_tend.pow 2))
      simpa [one_div, Real.sqrt_one] using hs.inv₀ (by norm_num [Real.sqrt_one])
    refine hlim.congr' (eventually_ge_atTop 0 |>.mono fun t ht ↦ ?_)
    have hsq := Real.sq_sqrt (by positivity : 0 ≤ 1 + x₂ t ^ 2)
    have hmul : (γ t 0 * Real.sqrt (1 + x₂ t ^ 2)) ^ 2 = 1 := by
      rw [mul_pow, hsq]; exact h1_sq t ht
    have hpos_p : 0 < γ t 0 * Real.sqrt (1 + x₂ t ^ 2) :=
      mul_pos (h0_ge t ht) (Real.sqrt_pos.mpr (by positivity))
    have hpeq : γ t 0 * Real.sqrt (1 + x₂ t ^ 2) = 1 := by nlinarith
    exact (eq_div_of_mul_eq (Real.sqrt_pos.mpr (by positivity)).ne' hpeq).symm
  have hγ1_lim : Tendsto (fun t ↦ γ t 1) atTop (𝓝 0) := by
    have hmul := hx2_tend.mul hγ0_lim
    rw [zero_mul] at hmul
    exact hmul.congr' (eventually_ge_atTop 0 |>.mono fun t ht ↦
      div_mul_cancel₀ _ (h0_ge t ht).ne')
  refine ⟨h2, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq : Tendsto (fun t ↦ (γ t 0 - 1) ^ 2 + γ t 1 ^ 2 + γ t 2 ^ 2) atTop (𝓝 0) := by
    simpa [h2] using ((hγ0_lim.sub_const 1).pow 2).add (hγ1_lim.pow 2)
  have hrt := (Real.continuous_sqrt.tendsto 0).comp hsq
  rw [Real.sqrt_zero] at hrt
  refine hrt.congr fun t ↦ ?_
  rw [EuclideanSpace.norm_eq]
  simp only [Function.comp_apply, PiLp.sub_apply, Real.norm_eq_abs, sq_abs, Fin.sum_univ_three,
    equatorP1_zero, equatorP1_one, equatorP1_two, sub_zero]

/-- Under nonnegative generic rates in the subcritical regime ($k_0 < k_2 e_T$), `equatorP1` is
not stable even when restricted to the closed upper hemisphere $S^2 \cap \{X_3 \ge 0\}$. -/
theorem not_isSphereStableOn_upper_equatorP1_of_subcritical {r : ReactionRates}
    (hr : r.IsNonneg) (hgen : r.IsGeneric) (hsub : r.k0 < r.k2 * r.eT) :
    ¬ IsSphereStableOn r.sphereField (poincareSphere ∩ {X | 0 ≤ X 2}) equatorP1 := by
  have hk1 := k1_pos_of_nonneg_generic hr hgen
  have hμ : 0 < r.k2 * r.eT - r.k0 := sub_pos.mpr hsub
  exact (r.u1_chetaev_unstable hk1 hμ (m := 1) (Or.inl rfl) (s := -1) (Or.inr rfl)
    (Or.inl ⟨rfl, by ring⟩) (sgn := 1) (Or.inl rfl) (by norm_num)
    (poincareSphere ∩ {X | 0 ≤ X 2})
    (fun z hz ↦ ⟨liftChartU1_mem_poincareSphere _, by
      simp only [mem_ofPred_eq, liftChartU1_two, one_mul]
      exact div_nonneg hz.le (Real.sqrt_nonneg _)⟩)
    (fun γ hγ hγ0 t ↦ sphere_mem_of_deriv r hγ hγ0.1 t)).2

/-- Under nonnegative generic rates in the subcritical regime ($k_0 < k_2 e_T$), `equatorP1` is
not stable on `poincareSphere` for `sphereField`. -/
theorem not_isSphereStableOn_equatorP1_of_subcritical {r : ReactionRates}
    (hr : r.IsNonneg) (hgen : r.IsGeneric) (hsub : r.k0 < r.k2 * r.eT) :
    ¬ IsSphereStableOn r.sphereField poincareSphere equatorP1 := fun hstab ↦ by
  rw [isSphereStableOn_def] at hstab
  exact not_isSphereStableOn_upper_equatorP1_of_subcritical hr hgen hsub (by
    rw [isSphereStableOn_def]
    refine ⟨⟨equatorP1_mem_poincareSphere, by simp⟩, hstab.2.1, fun ε hε ↦ ?_⟩
    obtain ⟨δ, hδ, hstay⟩ := hstab.2.2 ε hε
    exact ⟨δ, hδ, fun γ hγ hγ0 h0 t ht ↦ hstay γ hγ hγ0.1 h0 t ht⟩)

/-- Under nonnegative generic rates in the subcritical regime ($k_0 < k_2 e_T$), `equatorP1` is
not Lyapunov stable for `sphereField`. -/
theorem not_isLyapunovStable_sphereField_equatorP1_of_subcritical {r : ReactionRates}
    (hr : r.IsNonneg) (hgen : r.IsGeneric) (hsub : r.k0 < r.k2 * r.eT) :
    ¬ ODE.IsLyapunovStable r.sphereField equatorP1 :=
  not_isLyapunovStable_of_not_isSphereStableOn equatorP1_mem_poincareSphere
    ((r.sphereField_equator_equilibria_iff (isGeneric_iff.mp hgen).1
      equatorP1_mem_poincareSphere equatorP1_two).mpr (Or.inl rfl))
    (not_isSphereStableOn_equatorP1_of_subcritical hr hgen hsub)

/-- Under nonnegative generic rates in the subcritical regime ($k_0 < k_2 e_T$), $(0, 0)$ is not
Lyapunov stable for `poincareU1Field`. -/
theorem not_isLyapunovStable_poincareU1Field_zero_of_subcritical {r : ReactionRates}
    (hr : r.IsNonneg) (hgen : r.IsGeneric) (hsub : r.k0 < r.k2 * r.eT) :
    ¬ ODE.IsLyapunovStable r.poincareU1Field (0, 0) :=
  (r.u1_chetaev_unstable (k1_pos_of_nonneg_generic hr hgen) (sub_pos.mpr hsub) (m := 1)
    (Or.inl rfl) (s := -1) (Or.inr rfl) (Or.inl ⟨rfl, by ring⟩) (sgn := 1) (Or.inl rfl)
    (by norm_num) poincareSphere (fun _ _ ↦ liftChartU1_mem_poincareSphere _)
    (fun γ hγ hγ0 t ↦ sphere_mem_of_deriv r hγ hγ0 t)).1

/-- For $k_1 > 0$, every backward trajectory $u$ of `poincareU1Field` on $(-\infty, 0]$ off the
equator ($u_2(0) \neq 0$) converging to $(0, 0)$ as $t \to -\infty$ approaches $(0, 0)$ tangent to
$x_2 - e_T x_3 = 0$, i.e., $(u_1(t) - e_T u_2(t)) / u_2(t) \to 0$ as $t \to -\infty$. -/
theorem tendsto_poincareU1_tangent_atBot (r : ReactionRates) (hk1 : 0 < r.k1)
    {u : ℝ → ℝ × ℝ}
    (hu : ∀ t ∈ Iic (0 : ℝ), HasDerivWithinAt u (r.poincareU1Field (u t)) (Iic 0) t)
    (h2_0 : (u 0).2 ≠ 0) (htend : Tendsto u atBot (𝓝 (0, 0))) :
    Tendsto (fun t ↦ ((u t).1 - r.eT * (u t).2) / (u t).2) atBot (𝓝 0) := by
  have hz_ne : ∀ t ≤ (0 : ℝ), (u t).2 ≠ 0 := fun t ht hz0 ↦ h2_0 <|
    (snd_sign_preserve_of_factored (convex_Iic 0).ordConnected (f := r.poincareU1Field)
      (g := fun x ↦ -(r.k1 * x.1 - r.k1 * r.eT * x.2 + r.km1 * x.1 * x.2 + r.k0 * x.2 ^ 2))
      (by fun_prop) (fun x ↦ by simp; ring) hu ht (show (0 : ℝ) ∈ Iic 0 from le_rfl)).1 hz0
  let v : ℝ → ℝ × ℝ := fun s ↦ u (-s)
  have hv_tend : Tendsto v atTop (𝓝 (0, 0)) := htend.comp tendsto_neg_atTop_atBot
  have hv_d : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt v (-r.poincareU1Field (v s)) (Ici 0) s :=
    fun s (hs : 0 ≤ s) ↦ (((hu (-s) (neg_nonpos.mpr hs)).scomp s
      (hasDerivAt_neg s).hasDerivWithinAt
      (fun τ (hτ : τ ∈ Ici 0) ↦ show -τ ∈ Iic 0 from neg_nonpos.mpr hτ)).congr_deriv
      (by simp [v]))
  obtain ⟨M, hM1, hM⟩ := exists_abs_le_on_unit (P := fun z ↦
    |r.u1R1 z| + |r.u1R2 z| + |r.u1R3 z| + |r.k1 + r.km1 * z| +
      |(r.k2 * r.eT - r.k0) * z - r.k2 * r.u1A * z ^ 2 + r.km1 * r.u1B * z ^ 3|)
    (by simp only [u1R1_def, u1R2_def, u1R3_def]; fun_prop)
  have hw0 : Tendsto (fun s ↦ r.u1W3 (v s)) atTop (𝓝 0) :=
    ((r.continuous_u1W3.tendsto (0, 0)).comp hv_tend).trans_eq (by simp [u1W3_def])
  have hz0 : Tendsto (fun s ↦ (v s).2) atTop (𝓝 0) :=
    ((continuous_snd.tendsto (0, 0)).comp hv_tend).trans_eq (by simp)
  have hq0 : Tendsto (fun s ↦ r.u1W3 (v s) / (v s).2) atTop (𝓝 0) :=
    tendsto_quotient_of_backward_cone (M := M) hk1 hM1
      (fun s hs ↦ hz_ne (-s) (neg_nonpos.mpr hs)) hw0 hz0
      (fun s hs ↦ (r.hasFDerivAt_u1W3 (v s)).comp_hasDerivWithinAt s (hv_d s hs))
      (fun s hs ↦ (hv_d s hs).snd) (k := 2) le_rfl
      (fun s _ hz1 ↦ by
        have hMz := (le_abs_self _).trans (hM (v s).2 hz1)
        have h1nn := abs_nonneg (r.u1R1 (v s).2)
        have h2nn := abs_nonneg (r.u1R2 (v s).2)
        have h3nn := abs_nonneg (r.u1R3 (v s).2)
        have h4nn := abs_nonneg (r.k1 + r.km1 * (v s).2)
        have h5nn := abs_nonneg ((r.k2 * r.eT - r.k0) * (v s).2 -
          r.k2 * r.u1A * (v s).2 ^ 2 + r.km1 * r.u1B * (v s).2 ^ 3)
        have hR1 : |r.u1R1 (v s).2| ≤ M := by linarith
        have hR2 : |r.u1R2 (v s).2| ≤ M := by linarith
        have hR3 : |r.u1R3 (v s).2| ≤ M := by linarith
        have hneg : r.u1W3FDeriv (v s) (-r.poincareU1Field (v s)) =
            -r.u1W3FDeriv (v s) (r.poincareU1Field (v s)) := map_neg _ _
        rw [hneg]; have hb := r.u1_hw_bound hk1 (v s) hz1 hR1 hR2 hR3 (m := 1) (by omega)
        rw [← abs_neg] at hb; convert hb using 2; ring)
      (fun s _ hz1 ↦ by
        have hMz := (le_abs_self _).trans (hM (v s).2 hz1)
        have h1nn := abs_nonneg (r.u1R1 (v s).2)
        have h2nn := abs_nonneg (r.u1R2 (v s).2)
        have h3nn := abs_nonneg (r.u1R3 (v s).2)
        have h4nn := abs_nonneg (r.k1 + r.km1 * (v s).2)
        have h5nn := abs_nonneg ((r.k2 * r.eT - r.k0) * (v s).2 -
          r.k2 * r.u1A * (v s).2 ^ 2 + r.km1 * r.u1B * (v s).2 ^ 3)
        have hLin : |r.k1 + r.km1 * (v s).2| ≤ M := by linarith
        have hQuad : |(r.k2 * r.eT - r.k0) * (v s).2 - r.k2 * r.u1A * (v s).2 ^ 2 +
            r.km1 * r.u1B * (v s).2 ^ 3| ≤ M := by linarith
        have h2 : (-r.poincareU1Field (v s)).2 =
            (r.k1 + r.km1 * (v s).2) * (r.u1W3 (v s) * (v s).2) -
              ((r.k2 * r.eT - r.k0) * (v s).2 - r.k2 * r.u1A * (v s).2 ^ 2 +
                r.km1 * r.u1B * (v s).2 ^ 3) * (v s).2 ^ 2 := by
          rw [Prod.snd_neg, (r.u1_normal_identities hk1.ne' (v s)).1]; ring
        rw [h2, sub_eq_add_neg, ← neg_mul]
        have htri := abs_pair_le (M := M) (a := r.k1 + r.km1 * (v s).2)
          (b := -((r.k2 * r.eT - r.k0) * (v s).2 - r.k2 * r.u1A * (v s).2 ^ 2 +
            r.km1 * r.u1B * (v s).2 ^ 3))
          (x := r.u1W3 (v s) * (v s).2) (y := (v s).2 ^ 2) hLin
          (by rw [abs_neg]; exact hQuad)
        simp only [abs_mul, abs_pow] at htri
        refine htri.trans_eq ?_
        ring)
  have hqb : Tendsto (fun t ↦ r.u1W3 (u t) / (u t).2) atBot (𝓝 0) :=
    (hq0.comp tendsto_neg_atBot_atTop).congr fun t ↦ by simp [v]
  have hu2 : Tendsto (fun t ↦ (u t).2) atBot (𝓝 0) :=
    ((continuous_snd.tendsto (0, 0)).comp htend).trans_eq (by simp)
  have hdiff : Tendsto (fun t ↦ r.u1W3 (u t) / (u t).2 - r.u1A * (u t).2 -
      r.u1B * (u t).2 ^ 2) atBot (𝓝 0) := by
    simpa using ((hqb.sub (hu2.const_mul r.u1A)).sub ((hu2.pow 2).const_mul r.u1B))
  refine hdiff.congr' (Filter.eventually_of_mem (Iic_mem_atBot 0) fun t ht ↦ ?_)
  have hne := hz_ne t ht
  dsimp only; rw [u1W3_def]; field_simp [hne]; ring

/-- Under nonnegative generic rates in the supercritical regime ($k_2 e_T < k_0$), $(0, 0)$ is
locally asymptotically stable for `poincareU1Field`. -/
theorem isLocallyAsymptoticallyStable_poincareU1Field_zero_of_supercritical {r : ReactionRates}
    (hr : r.IsNonneg) (hgen : r.IsGeneric) (hsup : r.k2 * r.eT < r.k0) :
    ODE.IsLocallyAsymptoticallyStable r.poincareU1Field (0, 0) := by
  have hk1 := k1_pos_of_nonneg_generic hr hgen
  have hμ : 0 < -(r.k2 * r.eT - r.k0) := by linarith
  obtain ⟨κ, r₀, hκ, hr₀, _, hb⟩ := r.u1_lyap_bound hk1 hμ (m := 1) (Or.inl rfl) (s := 1)
    (Or.inl rfl) (Or.inl ⟨rfl, by ring⟩)
  refine isLocallyAsymptoticallyStable_zero_of_lyapunov
    (by ext <;> simp [poincareU1Field_fst, poincareU1Field_snd])
    (V := fun u ↦ (1 / 2) * r.u1W3 u ^ 2 + (κ / 2) * u.2 ^ 2)
    (D := fun u ↦ (r.k1 / 4) * r.u1W3 u ^ 2 + (κ * -(r.k2 * r.eT - r.k0) / 2) * u.2 ^ 4)
    (by simp [u1W3_def]) (by have := r.continuous_u1W3; fun_prop)
    (fun u ↦ by simpa using r.hasFDerivAt_u1Lyap (1 / 2) (κ / 2) 2 u)
    (by have := r.continuous_u1W3; fun_prop) (fun _ ↦ by positivity) hr₀
    (fun u hu _ ↦ r.u1Lyap_pos (by positivity) (by positivity) (by decide) hu (Or.inl (by decide)))
    (fun u hu _ ↦ r.u1Lyap_pos (by positivity) (by positivity) (by decide) hu (Or.inl (by decide)))
    (fun u hu ↦ by
      have hbu := (abs_le.mp (hb u hu)).2
      simp only [add_apply, smul_apply, ContinuousLinearMap.coe_snd', smul_eq_mul,
        one_mul] at hbu ⊢
      nlinarith [hbu])

/-- Under nonnegative generic rates in the supercritical regime ($k_2 e_T < k_0$), `equatorP1` is
locally asymptotically stable on `poincareSphere` for `sphereField`. -/
theorem isSphereAsymptoticallyStableOn_equatorP1_of_supercritical {r : ReactionRates}
    (hr : r.IsNonneg) (hgen : r.IsGeneric) (hsup : r.k2 * r.eT < r.k0) :
    IsSphereAsymptoticallyStableOn r.sphereField poincareSphere equatorP1 :=
  r.u1_sphere_asymptoticallyStableOn (k1_pos_of_nonneg_generic hr hgen)
    (show 0 < -(r.k2 * r.eT - r.k0) by linarith) (m := 1) (Or.inl rfl) (Or.inl ⟨rfl, by ring⟩)
    equatorP1_mem_poincareSphere isClosed_univ (fun γ hγ hγ0 t ↦ sphere_mem_of_deriv r hγ hγ0 t)
    (fun _ _ _ _ _ _ ↦ mem_univ _) (fun _ _ ↦ Or.inl (by decide))

/-- For $k_1 > 0$, every global forward trajectory $u$ of `poincareU1Field` off the equator
($u_2(0) \neq 0$) converging to $(0, 0)$ as $t \to +\infty$ approaches $(0, 0)$ tangent to
$x_2 - e_T x_3 = 0$. -/
theorem tendsto_poincareU1_tangent_atTop (r : ReactionRates) (hk1 : 0 < r.k1)
    {u : ℝ → ℝ × ℝ}
    (hu : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt u (r.poincareU1Field (u t)) (Ici 0) t)
    (h2_0 : (u 0).2 ≠ 0) (htend : Tendsto u atTop (𝓝 (0, 0))) :
    Tendsto (fun t ↦ ((u t).1 - r.eT * (u t).2) / (u t).2) atTop (𝓝 0) := by
  have hz_ne : ∀ t ≥ (0 : ℝ), (u t).2 ≠ 0 := fun t ht hz0 ↦ h2_0 <|
    (snd_sign_preserve_of_factored (convex_Ici 0).ordConnected (f := r.poincareU1Field)
      (g := fun x ↦ -(r.k1 * x.1 - r.k1 * r.eT * x.2 + r.km1 * x.1 * x.2 + r.k0 * x.2 ^ 2))
      (by fun_prop) (fun x ↦ by simp; ring) hu ht (show (0 : ℝ) ∈ Ici 0 from le_rfl)).1 hz0
  let S₁ : ℝ → ℝ := fun z ↦
    r.u1R2 z - (r.k2 * r.eT - r.k0) * z + r.k2 * r.u1A * z ^ 2 - r.km1 * r.u1B * z ^ 3
  obtain ⟨M, hM1, hM⟩ := exists_abs_le_on_unit (P := fun z ↦ |S₁ z| + |r.u1R3 z|)
    (by dsimp only [S₁]; simp only [u1R2_def, u1R3_def]; fun_prop)
  have hz0 : Tendsto (fun t ↦ (u t).2) atTop (𝓝 0) :=
    ((continuous_snd.tendsto (0, 0)).comp htend).trans_eq (by simp)
  have hq0 : Tendsto (fun t ↦ r.u1W3 (u t) / (u t).2) atTop (𝓝 0) :=
    tendsto_quotient_of_damped_deriv (M := M) (k := 2) hk1 hM1 hz_ne hz0
      (fun t ht ↦ (r.hasFDerivAt_u1W3 (u t)).comp_hasDerivWithinAt t (hu t ht))
      (fun t ht ↦ (hu t ht).snd) (by omega) (fun t _ hz1 ↦ by
        have hMz := (le_abs_self _).trans (hM (u t).2 hz1)
        have hS1 : |S₁ (u t).2| ≤ M := by linarith [abs_nonneg (r.u1R3 (u t).2)]
        have hR3 : |r.u1R3 (u t).2| ≤ M := by linarith [abs_nonneg (S₁ (u t).2)]
        obtain ⟨hz_id, hw_id⟩ := r.u1_normal_identities hk1.ne' (u t)
        rw [hw_id, hz_id]
        have heq : (u t).2 * (-r.k1 * r.u1W3 (u t) + r.u1W3 (u t) ^ 2 * r.u1R1 (u t).2 +
            r.u1W3 (u t) * (u t).2 * r.u1R2 (u t).2 + (u t).2 ^ 4 * r.u1R3 (u t).2) -
            r.u1W3 (u t) * ((r.k2 * r.eT - r.k0) * (u t).2 ^ 3 - r.k2 * r.u1A * (u t).2 ^ 4 +
              r.km1 * r.u1B * (u t).2 ^ 5 - r.u1W3 (u t) * (u t).2 * (r.k1 + r.km1 * (u t).2)) +
            r.k1 * r.u1W3 (u t) * (u t).2 =
            S₁ (u t).2 * ((u t).2 ^ 2 * r.u1W3 (u t)) + r.u1R3 (u t).2 * (u t).2 ^ 5 := by
          dsimp only [S₁]; rw [u1R1_def]; ring
        rw [heq]
        have htri := abs_pair_le (a := S₁ (u t).2) (b := r.u1R3 (u t).2)
          (x := (u t).2 ^ 2 * r.u1W3 (u t)) (y := (u t).2 ^ 5) hS1 hR3
        simp only [abs_mul, abs_pow] at htri
        have h5 : |(u t).2| ^ 5 ≤ |(u t).2| ^ 4 :=
          pow_le_pow_of_le_one (abs_nonneg _) hz1 (by omega)
        rw [show (2 : ℕ) + 2 = 4 by rfl]
        have hm5 := mul_le_mul_of_nonneg_left h5 (zero_le_one.trans hM1)
        linarith [htri, hm5])
  have hu2 : Tendsto (fun t ↦ (u t).2) atTop (𝓝 0) := hz0
  have hdiff : Tendsto (fun t ↦ r.u1W3 (u t) / (u t).2 - r.u1A * (u t).2 -
      r.u1B * (u t).2 ^ 2) atTop (𝓝 0) := by
    simpa using ((hq0.sub (hu2.const_mul r.u1A)).sub ((hu2.pow 2).const_mul r.u1B))
  refine hdiff.congr' (Filter.eventually_of_mem (Ici_mem_atTop 0) fun t ht ↦ ?_)
  have hne := hz_ne t ht; dsimp only; rw [u1W3_def]; field_simp [hne]; ring

/-- In the supercritical regime under nonnegative generic rates, there exists $\delta > 0$ such
that every forward solution of `poincareU1Field` starting in $B_\delta(0) \cap \{x_3 \neq 0\}$
converges to $(0, 0)$ tangent to $x_2 - e_T x_3 = 0$. -/
theorem exists_nhds_poincareU1_supercritical_tangent {r : ReactionRates}
    (hr : r.IsNonneg) (hgen : r.IsGeneric) (hsup : r.k2 * r.eT < r.k0) :
    ∃ δ > 0, ∀ u : ℝ → ℝ × ℝ, ODE.IsGlobalForwardODESol r.poincareU1Field univ (u 0) u →
      ‖u 0‖ < δ → (u 0).2 ≠ 0 →
      Tendsto u atTop (𝓝 (0, 0)) ∧
        Tendsto (fun t ↦ ((u t).1 - r.eT * (u t).2) / (u t).2) atTop (𝓝 0) := by
  obtain ⟨_, δ, hδ, hattr⟩ := ODE.isLocallyAsymptoticallyStable_iff.mp
    (isLocallyAsymptoticallyStable_poincareU1Field_zero_of_supercritical hr hgen hsup)
  refine ⟨δ, hδ, fun u hu hu0 hz0 ↦ ?_⟩
  have htend := hattr u hu (by rw [show (0, 0) = (0 : ℝ × ℝ) from rfl, sub_zero]; exact hu0)
  exact ⟨htend, r.tendsto_poincareU1_tangent_atTop (k1_pos_of_nonneg_generic hr hgen)
    (fun t ht ↦ hu.hasDerivWithinAt ht) hz0 htend⟩

/-- The Fréchet derivative of `poincareU1Field` at $(-1, 0)$ has matrix
$\begin{bmatrix} k_1 & k_2 \\ 0 & k_1 \end{bmatrix}$. -/
theorem hasFDerivAt_poincareU1Field_neg_one (r : ReactionRates) :
    HasFDerivAt r.poincareU1Field
      (ODE.prodMatrixCLM (Matrix.of ![![r.k1, r.k2], ![0, r.k1]])) (-1, 0) :=
  (r.hasFDerivAt_poincareU1Field_at (-1, 0)).congr_fderiv
    (ContinuousLinearMap.ext fun ⟨v₁, v₂⟩ ↦ Prod.ext
      (by simp [ODE.prodMatrixCLM_apply]; ring) (by simp [ODE.prodMatrixCLM_apply]))

/-- Under nonnegative generic rates ($k_1 > 0$), $(-1, 0)$ is locally asymptotically stable for
$-$ `poincareU1Field` (repelling node for `poincareU1Field`). -/
theorem isLocallyAsymptoticallyStable_neg_poincareU1Field_neg_one {r : ReactionRates}
    (hr : r.IsNonneg) (hgen : r.IsGeneric) :
    ODE.IsLocallyAsymptoticallyStable (fun x ↦ -r.poincareU1Field x) (-1, 0) := by
  have hk1 := k1_pos_of_nonneg_generic hr hgen
  have hf' : HasFDerivAt (fun x ↦ -r.poincareU1Field x)
      (ODE.prodMatrixCLM (Matrix.of ![![-r.k1, -r.k2], ![0, -r.k1]])) (-1, 0) :=
    (r.hasFDerivAt_poincareU1Field_neg_one.neg).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨v₁, v₂⟩ ↦ Prod.ext
        (by simp [ODE.prodMatrixCLM_apply]; ring) (by simp [ODE.prodMatrixCLM_apply]))
  exact ODE.isLocallyAsymptoticallyStable_of_hasFDerivAt_hurwitz
    (by ext <;> simp [poincareU1Field_fst, poincareU1Field_snd]) hf'
    (by norm_num [Matrix.trace_fin_two]; linarith)
    (by norm_num [Matrix.det_fin_two]; positivity)

/-- Under nonnegative generic rates ($k_1 > 0$), $(-1, 0)$ is not Lyapunov stable for
`poincareU1Field`. -/
theorem not_isLyapunovStable_poincareU1Field_neg_one {r : ReactionRates}
    (hr : r.IsNonneg) (hgen : r.IsGeneric) :
    ¬ ODE.IsLyapunovStable r.poincareU1Field (-1, 0) :=
  not_isLyapunovStable_of_neg_locallyAsymptoticallyStable r.locallyLipschitzOn_poincareU1Field
    (isLocallyAsymptoticallyStable_neg_poincareU1Field_neg_one hr hgen)

/-- Under nonnegative generic rates ($k_1 > 0$), `equatorP3` is locally asymptotically stable on
`poincareSphere` for $-$`sphereField` (repelling node on `poincareSphere`). -/
theorem isSphereAsymptoticallyStableOn_neg_equatorP3 {r : ReactionRates}
    (hr : r.IsNonneg) (hgen : r.IsGeneric) :
    IsSphereAsymptoticallyStableOn (fun X ↦ -r.sphereField X) poincareSphere equatorP3 := by
  have hk1 := k1_pos_of_nonneg_generic hr hgen
  let a : ℝ := 1; let b : ℝ := (r.k2 / r.k1) ^ 2 + 1
  have ha : 0 < a := one_pos; have hb : 0 < b := by positivity
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![-r.k1, -r.k2], ![0, -r.k1]]
  let f : ℝ × ℝ → ℝ × ℝ := fun u ↦ -r.poincareU1Field ((-1, 0) + u)
  have hf0 : f 0 = 0 := by ext <;> simp [f, poincareU1Field_fst, poincareU1Field_snd]
  have hf' : HasFDerivAt f (ODE.prodMatrixCLM M) 0 := by
    have h0 : HasFDerivAt (fun u : ℝ × ℝ ↦ (-1, 0) + u)
        (ContinuousLinearMap.id ℝ (ℝ × ℝ)) (0 : ℝ × ℝ) :=
      (hasFDerivAt_id (0 : ℝ × ℝ)).const_add (-1, 0)
    have hneg : HasFDerivAt (-r.poincareU1Field)
        (-(ODE.prodMatrixCLM (Matrix.of ![![r.k1, r.k2], ![0, r.k1]])))
        ((-1, 0) + (0 : ℝ × ℝ)) := by
      simpa only [add_zero] using r.hasFDerivAt_poincareU1Field_neg_one.neg
    have h1 := (hneg.comp (0 : ℝ × ℝ) h0).congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)
    refine h1.congr_fderiv (ContinuousLinearMap.ext fun ⟨v₁, v₂⟩ ↦ Prod.ext
      (by simp [M, ODE.prodMatrixCLM_apply]; ring) (by simp [M, ODE.prodMatrixCLM_apply]))
  let ε₀ : ℝ := r.k1 / 4
  have hε₀ : 0 < ε₀ := by positivity
  let C : ℝ := 2 * max a b
  have hC : 0 < C := by positivity
  obtain ⟨r₀, hr₀, hball⟩ := Metric.eventually_nhds_iff.mp
    ((Asymptotics.isLittleO_iff.mp hf'.isLittleO) (div_pos hε₀ hC))
  have hV_dec : ∀ u : ℝ × ℝ, ‖u‖ ≤ r₀ / 2 →
      2 * a * u.1 * (f u).1 + 2 * b * u.2 * (f u).2 ≤
        -(r.k1 / 4) * (u.1 ^ 2 + u.2 ^ 2) := fun u hu ↦ by
    have hrem : ‖f u - ODE.prodMatrixCLM M u‖ ≤ (ε₀ / C) * ‖u‖ := by
      simpa only [hf0, sub_zero] using hball (y := u) (by
        rw [dist_zero_right]; exact hu.trans_lt (half_lt_self hr₀))
    let e := f u - ODE.prodMatrixCLM M u
    have he1 : |e.1| ≤ (ε₀ / C) * ‖u‖ := (le_max_left _ _).trans hrem
    have he2 : |e.2| ≤ (ε₀ / C) * ‖u‖ := (le_max_right _ _).trans hrem
    have hu1 : |u.1| ≤ ‖u‖ := le_max_left _ _
    have hu2 : |u.2| ≤ ‖u‖ := le_max_right _ _
    have hq1 : |2 * a * u.1 * e.1| ≤ ε₀ * ‖u‖ ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * a)]
      calc 2 * a * |u.1| * |e.1| ≤ C * ‖u‖ * ((ε₀ / C) * ‖u‖) :=
            mul_le_mul (mul_le_mul (by dsimp only [C]; linarith [le_max_left a b]) hu1
              (abs_nonneg _) (by positivity)) he1 (abs_nonneg _) (by positivity)
        _ = ε₀ * ‖u‖ ^ 2 := by field_simp [hC.ne']
    have hq2 : |2 * b * u.2 * e.2| ≤ ε₀ * ‖u‖ ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * b)]
      calc 2 * b * |u.2| * |e.2| ≤ C * ‖u‖ * ((ε₀ / C) * ‖u‖) :=
            mul_le_mul (mul_le_mul (by dsimp only [C]; linarith [le_max_right a b]) hu2
              (abs_nonneg _) (by positivity)) he2 (abs_nonneg _) (by positivity)
        _ = ε₀ * ‖u‖ ^ 2 := by field_simp [hC.ne']
    have hnorm_sq : ‖u‖ ^ 2 ≤ u.1 ^ 2 + u.2 ^ 2 := by
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
      rcases max_cases |u.1| |u.2| with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;>
        nlinarith [sq_abs u.1, sq_abs u.2, sq_nonneg u.1, sq_nonneg u.2]
    have hcross : |2 * r.k2 * u.1 * u.2| ≤ r.k1 * u.1 ^ 2 + (r.k2 ^ 2 / r.k1) * u.2 ^ 2 := by
      have hid : r.k1 * u.1 ^ 2 + (r.k2 ^ 2 / r.k1) * u.2 ^ 2 - |2 * r.k2 * u.1 * u.2| =
          (Real.sqrt r.k1 * |u.1| - (|r.k2| / Real.sqrt r.k1) * |u.2|) ^ 2 := by
        rw [sub_sq, mul_pow, mul_pow, div_pow, Real.sq_sqrt hk1.le, sq_abs, sq_abs, sq_abs]
        have hmul : 2 * (Real.sqrt r.k1 * |u.1|) * ((|r.k2| / Real.sqrt r.k1) * |u.2|) =
            |2 * r.k2 * u.1 * u.2| := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos (a := 2) two_pos]
          field_simp [(Real.sqrt_pos.mpr hk1).ne']
        rw [hmul]; ring
      linarith [hid ▸ sq_nonneg (Real.sqrt r.k1 * |u.1| - (|r.k2| / Real.sqrt r.k1) * |u.2|)]
    have hquad_b : 2 * b * r.k1 - r.k2 ^ 2 / r.k1 ≥ r.k1 := by
      dsimp only [b]; field_simp [hk1.ne']; nlinarith [sq_nonneg r.k2, sq_nonneg r.k1]
    have hq_b2 : r.k1 * u.2 ^ 2 ≤ 2 * b * r.k1 * u.2 ^ 2 - (r.k2 ^ 2 / r.k1) * u.2 ^ 2 := by
      linear_combination mul_le_mul_of_nonneg_right hquad_b (sq_nonneg u.2)
    have hεu : ε₀ * ‖u‖ ^ 2 ≤ (r.k1 / 4) * (u.1 ^ 2 + u.2 ^ 2) :=
      mul_le_mul_of_nonneg_left hnorm_sq hε₀.le
    have hf1_eq : (f u).1 = -r.k1 * u.1 - r.k2 * u.2 + e.1 := by
      dsimp only [e]; simp [M, ODE.prodMatrixCLM_apply]; ring
    have hf2_eq : (f u).2 = -r.k1 * u.2 + e.2 := by
      dsimp only [e]; simp [M, ODE.prodMatrixCLM_apply]
    rw [hf1_eq, hf2_eq]
    have hlin : 2 * a * u.1 * (-r.k1 * u.1 - r.k2 * u.2 + e.1) +
        2 * b * u.2 * (-r.k1 * u.2 + e.2) =
        -2 * r.k1 * u.1 ^ 2 - (2 * r.k2 * u.1 * u.2) - 2 * b * r.k1 * u.2 ^ 2 +
          (2 * a * u.1 * e.1) + (2 * b * u.2 * e.2) := by dsimp only [a]; ring
    rw [hlin]
    dsimp only [a, ε₀] at hq1 hq2 hεu
    linarith [(abs_le.mp hq1).2, (abs_le.mp hq2).2, (abs_le.mp hcross).1, hq_b2, hεu,
      mul_nonneg hk1.le (add_nonneg (sq_nonneg u.1) (sq_nonneg u.2))]
  have hFP3 : -r.sphereField equatorP3 = 0 := neg_eq_zero.mpr <|
    (r.sphereField_equator_equilibria_iff hk1.ne' equatorP3_mem_poincareSphere equatorP3_two).mpr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  refine isSphereAsymptoticallyStableOn_of_chart_lyapunov (proj := projChartU1)
    (lift := liftChartU1) (coord := 0) (u₀ := (-1, 0)) (S := univ) (f := f)
    equatorP3_mem_poincareSphere hFP3 liftChartU1_neg_one_eq_equatorP3
    (by simp [equatorP3_def]) contDiff_liftChartU1.continuous
    (fun _ ↦ continuousAt_projChartU1)
    (by ext <;> simp [projChartU1_fst, projChartU1_snd])
    (fun _ ↦ liftChartU1_projChartU1) isClosed_univ
    (fun γ hγ hγ0 t ↦ sphere_mem_of_neg_deriv r hγ hγ0 t) (fun _ _ _ _ _ _ ↦ mem_univ _)
    (fun hS hpos hγ t ht ↦ by
      have hc := (hasDerivWithinAt_projChartU1_of_neg_sphereField r hS hpos hγ ht).sub_const (-1, 0)
      refine hc.congr_deriv ?_; simp [f])
    (V := fun u ↦ a * u.1 ^ 2 + b * u.2 ^ 2)
    (V' := fun u ↦ (2 * a * u.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (2 * b * u.2) • ContinuousLinearMap.snd ℝ ℝ ℝ)
    (D := fun u ↦ (r.k1 / 4) * (u.1 ^ 2 + u.2 ^ 2))
    (by simp) (by fun_prop)
    (fun u ↦ ((((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.pow 2).const_mul a).fun_add
      (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.pow 2).const_mul b)).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨v₁, v₂⟩ ↦ by simp; ring))
    (by fun_prop) (fun _ ↦ by positivity) (half_pos hr₀)
    (fun u _ hu _ ↦ by
      rcases ne_or_eq u.1 0 with h1 | h1
      · exact add_pos_of_pos_of_nonneg (mul_pos ha (sq_pos_of_ne_zero h1)) (by positivity)
      · have h2 : u.2 ≠ 0 := fun h2 ↦ hu (Prod.ext h1 h2)
        exact add_pos_of_nonneg_of_pos (by positivity) (mul_pos hb (sq_pos_of_ne_zero h2)))
    (fun u _ hu _ ↦ by
      rcases ne_or_eq u.1 0 with h1 | h1
      · exact mul_pos (by positivity)
          (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h1) (sq_nonneg _))
      · have h2 : u.2 ≠ 0 := fun h2 ↦ hu (Prod.ext h1 h2)
        exact mul_pos (by positivity)
          (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h2)))
    (fun u _ hu ↦ by simpa using hV_dec u hu)

/-- Under nonnegative generic rates ($k_1 > 0$), `equatorP3` is not stable on `poincareSphere`
for `sphereField`. -/
theorem not_isSphereStableOn_equatorP3 {r : ReactionRates}
    (hr : r.IsNonneg) (hgen : r.IsGeneric) :
    ¬ IsSphereStableOn r.sphereField poincareSphere equatorP3 := by
  refine not_isSphereStableOn_of_neg_asymptoticallyStableOn r
    (isSphereAsymptoticallyStableOn_neg_equatorP3 hr hgen)
    (fun γ hγ hγ0 t ↦ sphere_mem_of_deriv r hγ hγ0 t) fun δ hδ ↦ ?_
  obtain ⟨η, hη, hl⟩ := Metric.continuous_iff.mp contDiff_liftChartU1.continuous (-1, 0) δ hδ
  let u : ℝ × ℝ := (-1, η / 2)
  refine ⟨liftChartU1 u, liftChartU1_mem_poincareSphere u, fun heq ↦ ?_, ?_⟩
  · have h := congrArg projChartU1 heq
    rw [projChartU1_liftChartU1, ← liftChartU1_neg_one_eq_equatorP3, projChartU1_liftChartU1] at h
    have h2 := congrArg Prod.snd h; dsimp only [u] at h2; linarith
  · rw [← liftChartU1_neg_one_eq_equatorP3, ← dist_eq_norm]
    refine hl u ?_
    rw [dist_eq_norm, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    dsimp only [u]
    rw [Prod.fst_sub, Prod.snd_sub, sub_self, abs_zero, sub_zero, abs_div, abs_two,
      abs_of_pos hη]
    exact max_lt hη (half_lt_self hη)

/-- Under nonnegative generic rates, the antipode `-equatorP3` is locally asymptotically stable on
`poincareSphere` for `sphereField`. -/
theorem isSphereAsymptoticallyStableOn_antipode_P3 {r : ReactionRates}
    (hr : r.IsNonneg) (hgen : r.IsGeneric) :
    IsSphereAsymptoticallyStableOn r.sphereField poincareSphere (-equatorP3) :=
  isSphereAsymptoticallyStableOn_antipode_of_neg r
    (isSphereAsymptoticallyStableOn_neg_equatorP3 hr hgen)


end ReactionRates

end Papers.arxiv_2101_05532

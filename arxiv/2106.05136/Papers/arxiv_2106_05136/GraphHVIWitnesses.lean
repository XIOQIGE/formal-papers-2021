module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nouhayla Ait Oussaid, Khalid Akhlil,
   Sultana Ben Aadi, Mourad El Ouali, Anand Srivastav, "Hemivariational Inequalities on Graphs",
   arXiv:2106.05136, https://arxiv.org/abs/2106.05136. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_05136.EllipticGraphHVI
public import Papers.arxiv_2106_05136.ParabolicGraphHVI

/-!
# Joint Non-Vacuity Witnesses for the Elliptic and Parabolic Graph HVI Theorems

This module instantiates the main existence and uniqueness theorems of Sections 4 and 5
(`existsUnique_ellipticWeakSol`, `existsUnique_ellipticWeakSol_of_inv`, `exists_parabolicWeakSol`,
`exists_parabolicWeakSol_of_inv`, `exists_parabolicWeakSol_of_timeGraphW0`, and
`exists_parabolicWeakSol_of_timeGraphW0_inv`) on a concrete non-degenerate connected symmetric
two-vertex graph with nonsmooth elliptic potential `j_ell(s) = (1 / 10) * |s|`, time-dependent
nonconvex nonsmooth parabolic potential `j_para(t, s) = (1 / 10) * t * |s| - (1 / 10) * |s - 1|`
on `(0, 1)`, nonzero initial datum `φ₀`, and nonzero source `f`.

## Main declarations

- `Papers.arxiv_2106_05136.witnessGraph`, `Papers.arxiv_2106_05136.witnessGamma`,
  `Papers.arxiv_2106_05136.witnessKappa`: concrete connected symmetric weighted digraph on
  `Fin 2` with nontrivial edges, `HasGraphWeightBounds`, `HasGraphWeightBoundsInv`, and
  `IsCompactSobolevTail`.
- `Papers.arxiv_2106_05136.witnessEllipticJ`,
  `Papers.arxiv_2106_05136.witnessParabolicJ`, `Papers.arxiv_2106_05136.witnessPhi0`,
  `Papers.arxiv_2106_05136.witnessEllipticF`, `Papers.arxiv_2106_05136.witnessParabolicF0`:
  nonsmooth convex elliptic potential, nonconvex nonsmooth time-dependent parabolic potential,
  nonzero initial datum, and nonzero elliptic and parabolic sources.
- `Papers.arxiv_2106_05136.joint_witness_elliptic_and_parabolic`: simultaneous non-vacuity
  witness proving that all hypotheses of Theorems 4.2, 4.3, and 5.3 (both literal `(G_2)` and
  ratio-inverted forms) are jointly inhabited on non-degenerate objects.

## Source correspondence

- Theorems 4.2, 4.3, and 5.3 (`main.tex`, lines 495–500, 581–584, 664–666):
  `joint_witness_elliptic_and_parabolic`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2106_05136

section GraphAndWeights

/-- Connected symmetric two-vertex graph on `Fin 2` with edges `(0, 1)` and `(1, 0)` and
unit weights `ρ ≡ 1`, `μ ≡ 1`. -/
def witnessGraph : WeightedDigraph (Fin 2) where
  edgeSet := {p : Fin 2 × Fin 2 | p.1 ≠ p.2}
  ρ _ := 1
  μ _ := 1
  ρ_pos _ := zero_lt_one
  μ_pos _ := zero_lt_one
  ρ_symm _ _ := rfl

/-- Local finiteness of `witnessGraph`. -/
instance instFactWitnessGraphLocallyFinite : Fact witnessGraph.IsLocallyFinite :=
  ⟨⟨fun _ ↦ Summable.of_finite, fun _ ↦ Summable.of_finite⟩⟩

/-- Symmetric edge weights `γ ≡ 4` on `witnessGraph`. -/
def witnessGamma : witnessGraph.edgeSet → ℝ := fun _ ↦ 4

/-- Constant vertex potential `κ ≡ 2` on `witnessGraph`. -/
def witnessKappa : Fin 2 → ℝ := fun _ ↦ 2

/-- Symmetry of `witnessGraph.edgeSet`. -/
theorem witnessGraph_isSymmetricEdges : witnessGraph.IsSymmetricEdges :=
  fun _ _ ↦ ne_comm

/-- Strong connectedness of `witnessGraph`. -/
theorem witnessGraph_isConnected : witnessGraph.IsConnected :=
  ⟨⟨0⟩, fun v w ↦ by
    by_cases h : v = w
    · subst h; exact ⟨.nil⟩
    · exact ⟨.single h⟩⟩

/-- Finite total vertex measure of `witnessGraph`. -/
theorem witnessGraph_hasFiniteVertexMeasure : witnessGraph.HasFiniteVertexMeasure :=
  Summable.of_finite

/-- Total vertex measure `∑' v, witnessGraph.μ v = 2`. -/
theorem witnessGraph_mu_tsum : (∑' v : Fin 2, witnessGraph.μ v) = 2 := by
  rw [tsum_fintype, Fin.sum_univ_two]
  change (1 : ℝ) + 1 = 2
  norm_num

/-- Compact Sobolev tail condition `IsCompactSobolevTail witnessGraph 2`. -/
theorem witnessGraph_isCompactSobolevTail : IsCompactSobolevTail witnessGraph 2 :=
  isCompactSobolevTail_of_volRho_finite witnessGraph_isConnected Summable.of_finite
    fun _ _ _ ↦ Set.toFinite _

/-- `witnessGamma` and `witnessKappa` satisfy `HasGraphWeightBounds` with constants
`(4, 4, 1/2, 1/2)`. -/
theorem witnessGraph_hasGraphWeightBounds :
    HasGraphWeightBounds witnessGraph witnessGamma witnessKappa 4 4 (1 / 2) (1 / 2) :=
  (hasGraphWeightBounds_def witnessGraph witnessGamma witnessKappa 4 4 (1 / 2) (1 / 2)).mpr
    ⟨by norm_num, by norm_num,
      fun _ ↦ ⟨by change (4 : ℝ) * 1 ≤ 4; norm_num, by change (4 : ℝ) ≤ 4 * 1; norm_num⟩,
      by norm_num, by norm_num,
      fun _ ↦ ⟨by change (1 / 2 : ℝ) * 2 ≤ 1; norm_num, by change (1 : ℝ) ≤ (1 / 2) * 2; norm_num⟩⟩

/-- `witnessGamma` and `witnessKappa` satisfy `HasGraphWeightBoundsInv` with constants
`(4, 4, 2, 2)`. -/
theorem witnessGraph_hasGraphWeightBoundsInv :
    HasGraphWeightBoundsInv witnessGraph witnessGamma witnessKappa 4 4 2 2 :=
  (hasGraphWeightBoundsInv_def witnessGraph witnessGamma witnessKappa 4 4 2 2).mpr
    ⟨by norm_num, by norm_num,
      fun _ ↦ ⟨by change (4 : ℝ) * 1 ≤ 4; norm_num, by change (4 : ℝ) ≤ 4 * 1; norm_num⟩,
      by norm_num, by norm_num,
      fun _ ↦ ⟨by change (2 : ℝ) * 1 ≤ 2; norm_num, by change (2 : ℝ) ≤ 2 * 1; norm_num⟩⟩

/-- Exact formula `alphaJ witnessGraph α_j = 2 * α_j`. -/
theorem alphaJ_witnessGraph (α_j : ℝ) : alphaJ witnessGraph α_j = 2 * α_j := by
  rw [alphaJ_def, witnessGraph_mu_tsum, max_eq_left (by norm_num : (1 : ℝ) ≤ 2)]
  have h4 : Real.sqrt (2 * 2) = 2 := by
    rw [show (2 * 2 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h4]

end GraphAndWeights

section NonsmoothPotentials

private lemma hasSublinearClarkeGrowth_of_lipschitzWith {g : ℝ → ℝ} {K : ℝ≥0} {α : ℝ}
    (hα : 0 < α) (hKα : (K : ℝ) ≤ α) (hg : LipschitzWith K g) :
    HasSublinearClarkeGrowth g α := by
  refine (hasSublinearClarkeGrowth_def g α).mpr
    ⟨hα, fun x ↦ ⟨K, univ, Filter.univ_mem, fun a _ b _ ↦ hg a b⟩, fun s ζ hζ ↦ ?_⟩
  have hbd (d : ℝ) : |TauCeti.clarkeDirDeriv g s d| ≤ (K : ℝ) * |d| := by
    simpa only [Real.norm_eq_abs] using
      TauCeti.abs_clarkeDirDeriv_le_of_lipschitzOnWith Filter.univ_mem hg.lipschitzOnWith d
  have h1 : ζ 1 ≤ K := (hζ 1).trans ((le_abs_self _).trans
    (by simpa only [abs_one, mul_one] using hbd 1))
  have h2 : -(ζ 1) ≤ K := by
    have hneg := (hζ (-1)).trans ((le_abs_self _).trans
      (by simpa only [abs_neg, abs_one, mul_one] using hbd (-1)))
    have hs : ζ (-1) = -(ζ 1) := by rw [← neg_one_smul ℝ (1 : ℝ), ζ.map_smul]; ring
    linarith
  have hα_bd : (K : ℝ) ≤ α * (1 + |s|) :=
    hKα.trans (le_mul_of_one_le_right hα.le (by linarith [abs_nonneg s]))
  exact (abs_le.mpr ⟨by linarith, h1⟩).trans hα_bd

/-- Nonsmooth convex elliptic potential `j_ell(s) = (1 / 10) * |s|`. -/
def witnessEllipticJ (s : ℝ) : ℝ := (1 / 10 : ℝ) * |s|

/-- `witnessEllipticJ` is not differentiable at `0`. -/
theorem not_differentiableAt_witnessEllipticJ_zero :
    ¬ DifferentiableAt ℝ witnessEllipticJ 0 := by
  intro hd
  have h1 : Tendsto (fun t : ℝ ↦ (witnessEllipticJ t - witnessEllipticJ 0) / t)
      (𝓝[≠] 0) (𝓝 (deriv witnessEllipticJ 0)) := by
    exact (hasDerivAt_iff_tendsto_slope.mp hd.hasDerivAt).congr fun t ↦ by
      simp [slope_def_field]
  have hr : Tendsto (fun t : ℝ ↦ (witnessEllipticJ t - witnessEllipticJ 0) / t)
      (𝓝[>] 0) (𝓝 (1 / 10 : ℝ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t (ht : 0 < t)
    dsimp [witnessEllipticJ]
    rw [abs_zero, mul_zero, sub_zero, abs_of_pos ht, mul_div_cancel_right₀ _ ht.ne']
  have hl : Tendsto (fun t : ℝ ↦ (witnessEllipticJ t - witnessEllipticJ 0) / t)
      (𝓝[<] 0) (𝓝 (-(1 / 10 : ℝ))) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin (s := Iio (0 : ℝ))] with t (ht : t < 0)
    dsimp [witnessEllipticJ]
    rw [abs_zero, mul_zero, sub_zero, abs_of_neg ht]
    field_simp [ht.ne]
  have hdr : deriv witnessEllipticJ 0 = 1 / 10 :=
    tendsto_nhds_unique (h1.mono_left (nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx)) hr
  have hdl : deriv witnessEllipticJ 0 = -(1 / 10) :=
    tendsto_nhds_unique (h1.mono_left (nhdsWithin_mono 0 fun _ hx ↦ ne_of_lt hx)) hl
  linarith

/-- `witnessEllipticJ` satisfies `HasSublinearClarkeGrowth witnessEllipticJ (1 / 10)`. -/
theorem hasSublinearClarkeGrowth_witnessEllipticJ :
    HasSublinearClarkeGrowth witnessEllipticJ (1 / 10) := by
  refine hasSublinearClarkeGrowth_of_lipschitzWith (K := ⟨1 / 10, by norm_num⟩)
    (by norm_num) le_rfl ?_
  refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
  rw [Real.dist_eq, Real.dist_eq, witnessEllipticJ, witnessEllipticJ, ← mul_sub, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10)]
  exact mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub a b) (by norm_num)

/-- `witnessEllipticJ` satisfies `HasMonotoneClarkeGrowth witnessEllipticJ (1 / 10)`. -/
theorem hasMonotoneClarkeGrowth_witnessEllipticJ :
    HasMonotoneClarkeGrowth witnessEllipticJ (1 / 10) := by
  have hlip := ((hasSublinearClarkeGrowth_def witnessEllipticJ (1 / 10)).mp
    hasSublinearClarkeGrowth_witnessEllipticJ).2.1
  have hconv : ConvexOn ℝ univ witnessEllipticJ := by
    refine ⟨convex_univ, fun a _ b _ s t hs ht _ ↦ ?_⟩
    dsimp [witnessEllipticJ, smul_eq_mul]
    calc (1 / 10 : ℝ) * |s * a + t * b|
        ≤ (1 / 10 : ℝ) * (|s * a| + |t * b|) :=
          mul_le_mul_of_nonneg_left (abs_add_le _ _) (by norm_num)
      _ = s * ((1 / 10 : ℝ) * |a|) + t * ((1 / 10 : ℝ) * |b|) := by
          rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg ht]; ring
  refine (hasMonotoneClarkeGrowth_def witnessEllipticJ (1 / 10)).mpr ⟨by norm_num, fun s t ↦ ?_⟩
  obtain ⟨⟨ζ, hζ, hζ_eq⟩, -⟩ :=
    isGreatest_eval_clarkeSubdiff_of_locallyLipschitz hlip s (t - s)
  obtain ⟨⟨ξ, hξ, hξ_eq⟩, -⟩ :=
    isGreatest_eval_clarkeSubdiff_of_locallyLipschitz hlip t (s - t)
  rw [clarkeSubdiff_eq_convexSubdiff_of_convex hlip hconv, mem_convexSubdiff_iff] at hζ hξ
  simp only [ne_eq, EReal.coe_ne_bot, EReal.coe_ne_top, not_false_eq_true, true_and,
    ← EReal.coe_add, EReal.coe_le_coe_iff] at hζ hξ
  have hs1 := hζ t
  have hs2 := hξ s
  have hnonpos : TauCeti.clarkeDirDeriv witnessEllipticJ s (t - s) +
      TauCeti.clarkeDirDeriv witnessEllipticJ t (s - t) ≤ 0 := by
    rw [← hζ_eq, ← hξ_eq]; linarith
  exact hnonpos.trans (mul_nonneg (by norm_num) (sq_nonneg _))

/-- Time-dependent nonconvex nonsmooth parabolic potential
`j_para(t, s) = (1 / 10) * t * |s| - (1 / 10) * |s - 1|`. -/
def witnessParabolicJ (t s : ℝ) : ℝ :=
  (1 / 10 : ℝ) * t * |s| - (1 / 10 : ℝ) * |s - 1|

/-- `witnessParabolicJ t` is strictly nonconvex for every `t : ℝ`. -/
theorem not_convexOn_witnessParabolicJ (t : ℝ) :
    ¬ ConvexOn ℝ univ (witnessParabolicJ t) := by
  intro hconv
  have h2 := hconv.2 (mem_univ (0 : ℝ)) (mem_univ (2 : ℝ))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  dsimp [witnessParabolicJ, smul_eq_mul] at h2
  have hval : (1 / 2 : ℝ) * 0 + (1 / 2 : ℝ) * 2 = 1 := by norm_num
  rw [hval] at h2
  have ha0 : |(0 : ℝ)| = 0 := abs_zero
  have ha01 : |(0 - 1 : ℝ)| = 1 := by norm_num
  have ha2 : |(2 : ℝ)| = 2 := by norm_num
  have ha21 : |(2 - 1 : ℝ)| = 1 := by norm_num
  have ha1 : |(1 : ℝ)| = 1 := abs_one
  have ha11 : |(1 - 1 : ℝ)| = 0 := by norm_num
  rw [ha0, ha01, ha2, ha21, ha1, ha11] at h2
  linarith

/-- `witnessParabolicJ t` is not differentiable at `0` for any `t ∈ Set.Ioo 0 1`. -/
theorem not_differentiableAt_witnessParabolicJ_zero {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    ¬ DifferentiableAt ℝ (witnessParabolicJ t) 0 := by
  intro hd
  have h1 : Tendsto (fun s : ℝ ↦ (witnessParabolicJ t s - witnessParabolicJ t 0) / s)
      (𝓝[≠] 0) (𝓝 (deriv (witnessParabolicJ t) 0)) := by
    exact (hasDerivAt_iff_tendsto_slope.mp hd.hasDerivAt).congr fun s ↦ by
      simp [slope_def_field]
  have hr : Tendsto (fun s : ℝ ↦ (witnessParabolicJ t s - witnessParabolicJ t 0) / s)
      (𝓝[>] 0) (𝓝 ((1 / 10 : ℝ) * (t + 1))) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s ⟨hs0, hs1⟩
    dsimp [witnessParabolicJ]
    rw [abs_zero, mul_zero, show |(0 - 1 : ℝ)| = 1 by norm_num, abs_of_pos hs0,
      abs_of_neg (by linarith : s - 1 < 0)]
    field_simp [hs0.ne']; ring
  have hl : Tendsto (fun s : ℝ ↦ (witnessParabolicJ t s - witnessParabolicJ t 0) / s)
      (𝓝[<] 0) (𝓝 ((1 / 10 : ℝ) * (-t + 1))) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin (s := Iio (0 : ℝ))] with s (hs0 : s < 0)
    dsimp [witnessParabolicJ]
    rw [abs_zero, mul_zero, show |(0 - 1 : ℝ)| = 1 by norm_num, abs_of_neg hs0,
      abs_of_neg (by linarith : s - 1 < 0)]
    field_simp [hs0.ne]; ring
  have hdr : deriv (witnessParabolicJ t) 0 = (1 / 10 : ℝ) * (t + 1) :=
    tendsto_nhds_unique (h1.mono_left (nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx)) hr
  have hdl : deriv (witnessParabolicJ t) 0 = (1 / 10 : ℝ) * (-t + 1) :=
    tendsto_nhds_unique (h1.mono_left (nhdsWithin_mono 0 fun _ hx ↦ ne_of_lt hx)) hl
  linarith [ht.1]

/-- `witnessParabolicJ` satisfies `HasTimeSublinearClarkeGrowth 1 witnessParabolicJ (1 / 5)`. -/
theorem hasTimeSublinearClarkeGrowth_witnessParabolicJ :
    HasTimeSublinearClarkeGrowth 1 witnessParabolicJ (1 / 5) := by
  refine (hasTimeSublinearClarkeGrowth_def 1 witnessParabolicJ (1 / 5)).mpr
    ⟨by norm_num, ?_, ?_, ?_⟩
  · intro r
    exact (((continuous_const.mul continuous_id).mul continuous_const).sub
      continuous_const).measurable
  · have heq : (fun t : ℝ ↦ witnessParabolicJ t 0) = fun _ ↦ -(1 / 10 : ℝ) := by
      ext t; dsimp [witnessParabolicJ]; norm_num
    rw [heq]
    exact integrableOn_const (hs := measure_Ioo_lt_top.ne)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hlip : LipschitzWith ⟨1 / 5, by norm_num⟩ (witnessParabolicJ t) := by
      refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
      rw [Real.dist_eq, Real.dist_eq]
      dsimp [witnessParabolicJ]
      have hsub : ((1 / 10 : ℝ) * t * |a| - (1 / 10 : ℝ) * |a - 1|) -
          ((1 / 10 : ℝ) * t * |b| - (1 / 10 : ℝ) * |b - 1|) =
          (1 / 10 : ℝ) * t * (|a| - |b|) - (1 / 10 : ℝ) * (|a - 1| - |b - 1|) := by ring
      rw [hsub]
      calc |(1 / 10 : ℝ) * t * (|a| - |b|) - (1 / 10 : ℝ) * (|a - 1| - |b - 1|)|
          ≤ |(1 / 10 : ℝ) * t * (|a| - |b|)| + |(1 / 10 : ℝ) * (|a - 1| - |b - 1|)| :=
            abs_sub _ _
        _ = (1 / 10 : ℝ) * t * |(|a| - |b|)| + (1 / 10 : ℝ) * |(|a - 1| - |b - 1|)| := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10),
              abs_of_pos ht.1]
        _ ≤ (1 / 10 : ℝ) * 1 * |a - b| + (1 / 10 : ℝ) * |(a - 1) - (b - 1)| := by
            refine add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left ht.2.le (by norm_num))
              (abs_abs_sub_abs_le_abs_sub a b) (abs_nonneg _) (by norm_num))
              (mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub _ _) (by norm_num))
        _ = ((⟨1 / 5, by norm_num⟩ : ℝ≥0) : ℝ) * |a - b| := by
            rw [sub_sub_sub_cancel_right]; push_cast; ring
    have hg := ((hasSublinearClarkeGrowth_def (witnessParabolicJ t) (1 / 5)).mp
      (hasSublinearClarkeGrowth_of_lipschitzWith (K := ⟨1 / 5, by norm_num⟩)
        (by norm_num) le_rfl hlip)).2
    exact hg

end NonsmoothPotentials

section NonzeroDataAndJointWitness

/-- Nonzero initial datum `φ₀ ∈ GraphW0 witnessGraph` supported at vertex `0` with value `1`. -/
def witnessPhi0 : GraphW0 witnessGraph :=
  finsuppToW0 witnessGraph (Finsupp.single 0 1)

/-- Nonzero elliptic source functional `f_ell ∈ StrongDual ℝ (GraphW0 witnessGraph)`. -/
def witnessEllipticF : StrongDual ℝ (GraphW0 witnessGraph) :=
  (w0ToVertexL2 witnessGraph).gelfandDual (w0ToVertexL2 witnessGraph witnessPhi0)

/-- Nonzero parabolic source trajectory `f₀ ∈ TimeGraphW0 witnessGraph 1`. -/
def witnessParabolicF0 : TimeGraphW0 witnessGraph 1 :=
  constTimeGraphW0 witnessGraph 1 witnessPhi0

/-- `witnessPhi0` is nonzero. -/
theorem witnessPhi0_ne_zero : witnessPhi0 ≠ 0 := by
  intro h0
  have h1 : witnessPhi0.1 0 = (0 : GraphW0 witnessGraph).1 0 :=
    congrArg (fun u : GraphW0 witnessGraph ↦ u.1 0) h0
  have hv1 : witnessPhi0.1 0 = 1 := by simp [witnessPhi0]
  have hv0 : (0 : GraphW0 witnessGraph).1 0 = 0 := by
    rw [← graphW1p0ToVertexLp_apply, (w0ToVertexL2 witnessGraph).map_zero, WeightedLp.zero_apply]
  linarith

/-- `witnessEllipticF` is nonzero. -/
theorem witnessEllipticF_ne_zero : witnessEllipticF ≠ 0 := by
  intro h0
  have h1 : witnessEllipticF witnessPhi0 = 0 := by simp [h0]
  have hv0 : witnessPhi0.1 0 = 1 := by simp [witnessPhi0]
  have hv1 : witnessPhi0.1 1 = 0 := by simp [witnessPhi0]
  have hval : witnessEllipticF witnessPhi0 = 1 := by
    dsimp [witnessEllipticF]
    rw [ContinuousLinearMap.gelfandDual_apply, weightedL2_inner_eq, tsum_fintype,
      Fin.sum_univ_two]
    change witnessGraph.μ 0 * (w0ToVertexL2 witnessGraph witnessPhi0 0) *
        (w0ToVertexL2 witnessGraph witnessPhi0 0) +
      witnessGraph.μ 1 * (w0ToVertexL2 witnessGraph witnessPhi0 1) *
        (w0ToVertexL2 witnessGraph witnessPhi0 1) = 1
    rw [graphW1p0ToVertexLp_apply, graphW1p0ToVertexLp_apply, hv0, hv1]
    change (1 : ℝ) * 1 * 1 + 1 * 0 * 0 = 1
    norm_num
  linarith

/-- `witnessParabolicF0` is nonzero. -/
theorem witnessParabolicF0_ne_zero : witnessParabolicF0 ≠ 0 := by
  intro h0
  have hn : ‖witnessParabolicF0‖ = 0 := by simp [h0]
  rw [witnessParabolicF0, norm_constTimeGraphW0 (G := witnessGraph) (T := 1) zero_le_one
    witnessPhi0, Real.sqrt_one, one_mul] at hn
  exact witnessPhi0_ne_zero (norm_eq_zero.mp hn)

/-- `timePivotDual witnessGraph 1 witnessParabolicF0` is nonzero. -/
theorem timePivotDual_witnessParabolicF0_ne_zero :
    timePivotDual witnessGraph 1 witnessParabolicF0 ≠ 0 := by
  intro h0
  have h1 : timePivotDual witnessGraph 1 witnessParabolicF0 witnessParabolicF0 = 0 := by
    simp [h0]
  rw [timePivotDual_apply (G := witnessGraph) zero_le_one witnessParabolicF0 witnessParabolicF0]
    at h1
  have hv0 : witnessPhi0.1 0 = 1 := by simp [witnessPhi0]
  have hv1 : witnessPhi0.1 1 = 0 := by simp [witnessPhi0]
  have hcongr : (∫ t in (0 : ℝ)..1,
      ∑' v : Fin 2, witnessGraph.μ v * (witnessParabolicF0 t).1 v * (witnessParabolicF0 t).1 v) =
      ∫ _ in (0 : ℝ)..1, (1 : ℝ) := by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [constTimeGraphW0_ae witnessGraph 1 witnessPhi0] with t ht
    have htv : witnessParabolicF0 t = witnessPhi0 := ht
    rw [htv, tsum_fintype, Fin.sum_univ_two, hv0, hv1]
    change (1 : ℝ) * 1 * 1 + 1 * 0 * 0 = 1
    norm_num
  rw [hcongr, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at h1
  linarith

/-- Joint non-vacuity witness instantiating the elliptic existence-and-uniqueness and parabolic
existence statements under `HasGraphWeightBoundsInv` on `witnessGraph` with nonsmooth convex
elliptic potential `witnessEllipticJ`, time-dependent nonconvex nonsmooth parabolic potential
`witnessParabolicJ`, nonzero initial datum `witnessPhi0`, nonzero elliptic source
`witnessEllipticF`, and nonzero parabolic source `witnessParabolicF0`. -/
theorem joint_witness_elliptic_and_parabolic :
    witnessGraph.IsConnected ∧
      witnessGraph.IsSymmetricEdges ∧
      witnessGraph.HasFiniteVertexMeasure ∧
      IsCompactSobolevTail witnessGraph 2 ∧
      ¬ DifferentiableAt ℝ witnessEllipticJ 0 ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) 1,
        ¬ ConvexOn ℝ univ (witnessParabolicJ t) ∧ ¬ DifferentiableAt ℝ (witnessParabolicJ t) 0) ∧
      witnessPhi0 ≠ 0 ∧
      witnessEllipticF ≠ 0 ∧
      witnessParabolicF0 ≠ 0 ∧
      timePivotDual witnessGraph 1 witnessParabolicF0 ≠ 0 ∧
      (∃! φ : GraphW0 witnessGraph,
        IsEllipticWeakSol witnessGamma witnessKappa witnessEllipticJ witnessEllipticF φ) ∧
      (∃ φ : TimeGraphM0 witnessGraph 1,
        IsParabolicWeakSol zero_lt_one witnessGamma witnessKappa witnessParabolicJ
          witnessPhi0 (timePivotDual witnessGraph 1 witnessParabolicF0) φ) := by
  have hell_small : max (1 / 10 : ℝ) (1 / 10) < min ((4 : ℝ) / 2) 2 := by norm_num
  have hpara_small : alphaJ witnessGraph (1 / 5) < min ((4 : ℝ) / 2) 2 := by
    rw [alphaJ_witnessGraph]; norm_num
  refine ⟨witnessGraph_isConnected, witnessGraph_isSymmetricEdges,
    witnessGraph_hasFiniteVertexMeasure, witnessGraph_isCompactSobolevTail,
    not_differentiableAt_witnessEllipticJ_zero,
    fun t ht ↦ ⟨not_convexOn_witnessParabolicJ t, not_differentiableAt_witnessParabolicJ_zero ht⟩,
    witnessPhi0_ne_zero, witnessEllipticF_ne_zero, witnessParabolicF0_ne_zero,
    timePivotDual_witnessParabolicF0_ne_zero, ?_, ?_⟩
  · exact existsUnique_ellipticWeakSol_of_inv witnessGraph_hasFiniteVertexMeasure
      witnessGraph_isCompactSobolevTail hasSublinearClarkeGrowth_witnessEllipticJ
      hasMonotoneClarkeGrowth_witnessEllipticJ witnessGraph_hasGraphWeightBoundsInv
      hell_small witnessEllipticF
  · exact exists_parabolicWeakSol_of_timeGraphW0_inv witnessGraph_hasFiniteVertexMeasure
      witnessGraph_isCompactSobolevTail zero_lt_one hasTimeSublinearClarkeGrowth_witnessParabolicJ
      witnessGraph_hasGraphWeightBoundsInv hpara_small witnessPhi0 witnessParabolicF0

/-- Joint non-vacuity witness instantiating the sharp elliptic existence-and-uniqueness and
parabolic existence theorems under literal `HasGraphWeightBounds` on `witnessGraph`. -/
theorem joint_witness_elliptic_and_parabolic_bounds :
    (∃! φ : GraphW0 witnessGraph,
        IsEllipticWeakSol witnessGamma witnessKappa witnessEllipticJ witnessEllipticF φ) ∧
      (∃ φ : TimeGraphM0 witnessGraph 1,
        IsParabolicWeakSol zero_lt_one witnessGamma witnessKappa witnessParabolicJ
          witnessPhi0 (timePivotDual witnessGraph 1 witnessParabolicF0) φ) := by
  have hell_small : max (1 / 10 : ℝ) (1 / 10) < min ((4 : ℝ) / 2) (1 / 2 : ℝ)⁻¹ := by norm_num
  have hpara_small : alphaJ witnessGraph (1 / 5) < min ((4 : ℝ) / 2) (1 / 2 : ℝ)⁻¹ := by
    rw [alphaJ_witnessGraph]; norm_num
  exact ⟨existsUnique_ellipticWeakSol witnessGraph_hasFiniteVertexMeasure
      witnessGraph_isCompactSobolevTail hasSublinearClarkeGrowth_witnessEllipticJ
      hasMonotoneClarkeGrowth_witnessEllipticJ witnessGraph_hasGraphWeightBounds
      hell_small witnessEllipticF,
    exists_parabolicWeakSol_of_timeGraphW0 witnessGraph_hasFiniteVertexMeasure
      witnessGraph_isCompactSobolevTail zero_lt_one hasTimeSublinearClarkeGrowth_witnessParabolicJ
      witnessGraph_hasGraphWeightBounds hpara_small witnessPhi0 witnessParabolicF0⟩

end NonzeroDataAndJointWitness

end Papers.arxiv_2106_05136

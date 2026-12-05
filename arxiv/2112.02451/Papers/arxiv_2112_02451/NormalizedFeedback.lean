module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Horacio Leyva, B. Aguirre-Hernández, Jesús
   F. Espinoza, "Stabilization of affine systems with polytopic control value sets",
   arXiv:2112.02451 (arXiv:2112.02451v2), https://arxiv.org/abs/2112.02451. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2112_02451.ControlValueSets
public import Papers.arxiv_2112_02451.HyperboxStabilization

/-!
# Normalized Feedback Control Synthesis for General Control Value Sets

This module formalizes under standard Lean axioms the control-value-set inclusion transfer,
radial gauge normalization of the decentralized hyperbox controller, closed-loop global asymptotic
stabilization of the drift-scaled affine system, the instability-scaling tradeoff, and the
high-gain boundary convergence limit from Horacio Leyva, Baltazar Aguirre-Hernández, and Jesús F.
Espinoza, *Stabilization of affine systems with polytopic control value sets*
(`arXiv:2112.02451v2`):

1. **Hyperbox bridge and control-value-set inclusion transfer**: exact affine minimization over
   `hyperbox rNeg rPos`, scalar characterization of `IsCLF` on `hyperbox rNeg rPos`, equivalence
   between `HasSCP` for `hyperboxGauge rNeg rPos` and `HasHyperboxSmallControl`, infimum
   monotonicity $\inf_{u \in H} \dot{V} \le \inf_{u \in U_\varphi} \dot{V}$ when
   `cvsSublevel φ ⊆ hyperbox rNeg rPos`, and transfer of both `IsCLF` and `HasSCP` from
   `(cvsSublevel φ, φ)` to `(hyperbox rNeg rPos, hyperboxGauge rNeg rPos)`.
2. **Normalized feedback controller `normalizedFeedback`**: the explicit continuous state-feedback
   law $w_\varphi^\varepsilon(x) = \mathrm{gaugeNormalize}\,\varphi\,(u^\varepsilon(x))$ valued in
   `cvsSublevel φ`, its piecewise and unified `max`-rescaled formulas, coordinatewise expressions
   in terms of `leyvaRho` and `leyvaOptimalVertex`, vanishing at the origin, admissibility in
   `admissibleControls (cvsSublevel φ) n`, and global continuity on $\mathbb{R}^n$.
3. **Closed-loop global asymptotic stabilization and drift-scaling tradeoff**: strict off-origin
   Lie derivative decrease along `scaledAffineSystemField k f G (normalizedFeedback ... x) x` for
   all $k \ge M := \sup_{u \in H} \varphi(u) \ge 1$, global forward Cauchy–Peano trajectory
   existence and global asymptotic stability (`proposition_1_admissible_and_gas`), direct synthesis
   from CLF and SCP on `(cvsSublevel φ, φ)` (`proposition_1_of_cvs_clf_scp`), and the scaled
   instability tradeoff for arbitrary $k \ge M$ (`remark_2_scaled_instability_tradeoff`), together
   with a self-contained planar cross-polytope stabilization witness (`M = 2`).
4. **Boundary inheritance and high-gain boundary convergence**: frontier membership of
   `leyvaOptimalVertex` on `hyperbox rNeg rPos` when $\beta(x) \neq 0$, preservation of frontier
   attainment from $\partial H$ to $\partial U_\varphi$ under `normalizedFeedback`, and high-gain
   convergence $\lim_{\varepsilon \to +\infty} w_\varphi^\varepsilon(x) =
   \varphi(\overline{\omega}(\beta(x)))^{-1} \overline{\omega}(\beta(x)) \in \partial U_\varphi$.

## Main declarations

* `Papers.arxiv_2112_02451.sInf_hyperbox_eq_sub_leyvaBetaR`,
  `Papers.arxiv_2112_02451.isCLF_hyperbox_iff`,
  `Papers.arxiv_2112_02451.hasSCP_hyperboxGauge_iff_hasHyperboxSmallControl`,
  `Papers.arxiv_2112_02451.sInf_hyperbox_le_sInf_cvsSublevel`,
  `Papers.arxiv_2112_02451.isCLF_hyperbox_of_cvsSublevel_subset`,
  `Papers.arxiv_2112_02451.hasSCP_hyperboxGauge_of_cvsSublevel_subset`,
  `Papers.arxiv_2112_02451.hasHyperboxSmallControl_of_cvsSublevel_subset`.
* `Papers.arxiv_2112_02451.normalizedFeedback`,
  `Papers.arxiv_2112_02451.normalizedFeedback_of_le_one`,
  `Papers.arxiv_2112_02451.normalizedFeedback_of_ge_one`,
  `Papers.arxiv_2112_02451.normalizedFeedback_eq_inv_max_smul`,
  `Papers.arxiv_2112_02451.normalizedFeedback_apply`,
  `Papers.arxiv_2112_02451.normalizedFeedback_zero`,
  `Papers.arxiv_2112_02451.normalizedFeedback_mem_cvsSublevel`,
  `Papers.arxiv_2112_02451.normalizedFeedback_mem_admissibleControls`.
* `Papers.arxiv_2112_02451.lieDeriv_scaledAffineSystemField_normalizedFeedback_neg`,
  `Papers.arxiv_2112_02451.proposition_1_admissible_and_gas`,
  `Papers.arxiv_2112_02451.proposition_1_of_cvs_clf_scp`,
  `Papers.arxiv_2112_02451.remark_2_scaled_instability_tradeoff`,
  `Papers.arxiv_2112_02451.weightedL1_diamond_stabilization_witness`.
* `Papers.arxiv_2112_02451.leyvaOptimalVertex_mem_frontier_hyperbox`,
  `Papers.arxiv_2112_02451.normalizedFeedback_mem_frontier_of_mem_frontier`,
  `Papers.arxiv_2112_02451.tendsto_normalizedFeedback_atTop_mem_frontier`,
  `Papers.arxiv_2112_02451.tendsto_normalizedFeedback_atTop_of_forall_ne_zero`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2112.02451v2`):
- Section 2.2, lines 210–215: `sInf_hyperbox_eq_sub_leyvaBetaR`, `isCLF_hyperbox_iff`,
  `hasSCP_hyperboxGauge_iff_hasHyperboxSmallControl`, `sInf_hyperbox_le_sInf_cvsSublevel`,
  `isCLF_hyperbox_of_cvsSublevel_subset`, `hasSCP_hyperboxGauge_of_cvsSublevel_subset`,
  `hasHyperboxSmallControl_of_cvsSublevel_subset`.
- Section 3, `\label{equation:M_affine_system}` and
  `\label{equation:M_feedback}`, lines 266–322: `normalizedFeedback`,
  `normalizedFeedback_of_le_one`, `normalizedFeedback_of_ge_one`,
  `normalizedFeedback_eq_inv_max_smul`, `normalizedFeedback_apply_of_le_one`,
  `normalizedFeedback_apply_of_ge_one`, `normalizedFeedback_apply`, `normalizedFeedback_zero`,
  `normalizedFeedback_mem_cvsSublevel`, `normalizedFeedback_mem_admissibleControls`,
  `lieDeriv_scaledAffineSystemField_normalizedFeedback_neg`, `proposition_1_admissible_and_gas`,
  `proposition_1_of_cvs_clf_scp`.
- Section 3, lines 324–336, and Section 5, line 636:
  `leyvaOptimalVertex_mem_frontier_hyperbox`,
  `normalizedFeedback_mem_frontier_of_mem_frontier`,
  `tendsto_normalizedFeedback_atTop_mem_frontier`,
  `tendsto_normalizedFeedback_atTop_of_forall_ne_zero`,
  `remark_2_scaled_instability_tradeoff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2112_02451

open Filter Function Metric Set
open scoped RealInnerProductSpace Topology

/-! ### 1. Hyperbox Bridge and Control-Value-Set Inclusion Transfer -/

section HyperboxTransfer

/-- Exact affine minimization formula over `hyperbox rNeg rPos`: for nonnegative directional
semi-radii, $\inf_{u \in H} (a + \langle b, u \rangle_{\mathbb{R}}) = a - |\beta| r$. -/
theorem sInf_hyperbox_eq_sub_leyvaBetaR {m : ℕ} {rNeg rPos : Fin m → ℝ}
    (hrNeg : ∀ i, 0 ≤ rNeg i) (hrPos : ∀ i, 0 ≤ rPos i)
    (a : ℝ) (b : EuclideanSpace ℝ (Fin m)) :
    sInf ((fun u ↦ a + ⟪b, u⟫) '' hyperbox rNeg rPos) =
      a - leyvaBetaR rNeg rPos b := by
  rw [hyperbox_def]
  exact sInf_box_eq_sub_leyvaBetaR hrNeg hrPos a b

/-- Equivalence between `IsCLF` on `hyperbox rNeg rPos` and the explicit scalar inequality
$a(x) - |\beta(x)| r < 0$ for every nonzero state $x \neq 0$. -/
theorem isCLF_hyperbox_iff {n m : ℕ} {rNeg rPos : Fin m → ℝ}
    (hrNeg : ∀ i, 0 ≤ rNeg i) (hrPos : ∀ i, 0 ≤ rPos i)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {G : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {V : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsCLF f G (hyperbox rNeg rPos) V ↔
      ∀ x ≠ 0, driftLieDeriv f V x - leyvaBetaR rNeg rPos (inputLieDeriv G V x) < 0 := by
  rw [hyperbox_def]
  exact isCLF_box_iff hrNeg hrPos

/-- For positive directional semi-radii, `HasSCP` with respect to `hyperboxGauge rNeg rPos` is
equivalent to `HasHyperboxSmallControl rNeg rPos`. -/
theorem hasSCP_hyperboxGauge_iff_hasHyperboxSmallControl {n m : ℕ} {rNeg rPos : Fin m → ℝ}
    (hrNeg : ∀ i, 0 < rNeg i) (hrPos : ∀ i, 0 < rPos i)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {G : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {V : EuclideanSpace ℝ (Fin n) → ℝ} :
    HasSCP f G (hyperboxGauge rNeg rPos) V ↔ HasHyperboxSmallControl rNeg rPos f G V := by
  have hH_gauge : Convex.IsGauge (hyperboxGauge rNeg rPos) := isGauge_hyperboxGauge hrNeg hrPos
  have hpos_hom : ∀ c > (0 : ℝ), ∀ u,
      hyperboxGauge rNeg rPos (c • u) = c * hyperboxGauge rNeg rPos u :=
    fun c hc u ↦ Convex.isPositivelyHomogeneous_iff.mp hH_gauge.posHom u hc.le
  have hsub_eq : cvsSublevel (hyperboxGauge rNeg rPos) = hyperbox rNeg rPos :=
    cvsSublevel_hyperboxGauge_eq hrNeg hrPos
  constructor
  · refine hasHyperboxSmallControl_of_hasSCP hpos_hom fun u hu ↦ ?_
    have hmem : u ∈ cvsSublevel (hyperboxGauge rNeg rPos) := mem_cvsSublevel_iff.mpr hu
    rw [hsub_eq, mem_hyperbox_iff] at hmem
    exact hmem
  · refine hasSCP_of_hasHyperboxSmallControl (fun i ↦ (hrNeg i).le) (fun i ↦ (hrPos i).le)
      zero_lt_one hpos_hom fun u hu ↦ ?_
    have hmem : u ∈ hyperbox rNeg rPos := mem_hyperbox_iff.mpr hu
    rw [← hsub_eq, mem_cvsSublevel_iff] at hmem
    exact hmem

/-- Monotonicity of minimum closed-loop Lie derivatives under control-value-set inclusion: if `φ`
is a gauge with `cvsSublevel φ ⊆ hyperbox rNeg rPos`, then
$\inf_{u \in H} (a(x) + \langle \beta(x), u \rangle_{\mathbb{R}}) \le
\inf_{u \in U_\varphi} (a(x) + \langle \beta(x), u \rangle_{\mathbb{R}})$. -/
theorem sInf_hyperbox_le_sInf_cvsSublevel {n m : ℕ} {rNeg rPos : Fin m → ℝ}
    {φ : EuclideanSpace ℝ (Fin m) → ℝ}
    (hφ : Convex.IsGauge φ) (hsub : cvsSublevel φ ⊆ hyperbox rNeg rPos)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (G : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (V : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    sInf ((fun u ↦ driftLieDeriv f V x + ⟪inputLieDeriv G V x, u⟫) '' hyperbox rNeg rPos) ≤
      sInf ((fun u ↦ driftLieDeriv f V x + ⟪inputLieDeriv G V x, u⟫) '' cvsSublevel φ) := by
  have hcont : Continuous (fun u : EuclideanSpace ℝ (Fin m) ↦
      driftLieDeriv f V x + ⟪inputLieDeriv G V x, u⟫) :=
    continuous_const.add (continuous_const.inner continuous_id)
  exact csInf_le_csInf ((isCompact_hyperbox rNeg rPos).image hcont).bddBelow
    ((cvsSublevel_nonempty hφ).image _) (Set.image_mono hsub)

/-- Transfer of the `IsCLF` property from `cvsSublevel φ` to any enclosing `hyperbox rNeg rPos`. -/
theorem isCLF_hyperbox_of_cvsSublevel_subset {n m : ℕ} {rNeg rPos : Fin m → ℝ}
    {φ : EuclideanSpace ℝ (Fin m) → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {G : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hsub : cvsSublevel φ ⊆ hyperbox rNeg rPos)
    (hclf : IsCLF f G (cvsSublevel φ) V) :
    IsCLF f G (hyperbox rNeg rPos) V :=
  hclf.mono hsub

/-- Transfer of `HasSCP` from a gauge `φ` to `hyperboxGauge rNeg rPos` whenever
`cvsSublevel φ ⊆ hyperbox rNeg rPos` and the hyperbox semi-radii are positive. -/
theorem hasSCP_hyperboxGauge_of_cvsSublevel_subset {n m : ℕ} {rNeg rPos : Fin m → ℝ}
    {φ : EuclideanSpace ℝ (Fin m) → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {G : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hrNeg : ∀ i, 0 < rNeg i) (hrPos : ∀ i, 0 < rPos i)
    (hφ : Convex.IsGauge φ) (hsub : cvsSublevel φ ⊆ hyperbox rNeg rPos)
    (hscp : HasSCP f G φ V) :
    HasSCP f G (hyperboxGauge rNeg rPos) V := by
  have hsub' : cvsSublevel φ ⊆ cvsSublevel (hyperboxGauge rNeg rPos) := by
    rwa [cvsSublevel_hyperboxGauge_eq hrNeg hrPos]
  exact hscp.mono_gauge (le_of_cvsSublevel_subset hφ (isGauge_hyperboxGauge hrNeg hrPos) hsub')

/-- Transfer of `HasSCP` on `(cvsSublevel φ, φ)` to `HasHyperboxSmallControl rNeg rPos` whenever
`cvsSublevel φ ⊆ hyperbox rNeg rPos`. -/
theorem hasHyperboxSmallControl_of_cvsSublevel_subset {n m : ℕ} {rNeg rPos : Fin m → ℝ}
    {φ : EuclideanSpace ℝ (Fin m) → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {G : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : Convex.IsGauge φ) (hsub : cvsSublevel φ ⊆ hyperbox rNeg rPos)
    (hscp : HasSCP f G φ V) :
    HasHyperboxSmallControl rNeg rPos f G V :=
  hasHyperboxSmallControl_of_hasSCP
    (fun c hc u ↦ Convex.isPositivelyHomogeneous_iff.mp hφ.posHom u (t := c) hc.le)
    (fun u hu ↦ (mem_hyperbox_iff (u := u)).mp (hsub (mem_cvsSublevel_iff.mpr hu)))
    hscp

end HyperboxTransfer

/-! ### 2. Normalized Feedback Control Law -/

section NormalizedFeedbackLaw

/-- Normalized continuous feedback controller $w_\varphi^\varepsilon(x)$ taking values in
`cvsSublevel φ`, obtained by applying radial gauge normalization `gaugeNormalize φ` to the
decentralized hyperbox controller `leyvaHyperboxControl rNeg rPos f G V ε x`. -/
noncomputable def normalizedFeedback {n m : ℕ} (rNeg rPos : Fin m → ℝ)
    (φ : EuclideanSpace ℝ (Fin m) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (G : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (V : EuclideanSpace ℝ (Fin n) → ℝ) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin m) :=
  gaugeNormalize φ (leyvaHyperboxControl rNeg rPos f G V ε x)

/-- Definitional expansion of `normalizedFeedback`. -/
theorem normalizedFeedback_def {n m : ℕ} (rNeg rPos : Fin m → ℝ)
    (φ : EuclideanSpace ℝ (Fin m) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (G : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (V : EuclideanSpace ℝ (Fin n) → ℝ) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    normalizedFeedback rNeg rPos φ f G V ε x =
      gaugeNormalize φ (leyvaHyperboxControl rNeg rPos f G V ε x) := rfl

/-- When `φ (leyvaHyperboxControl rNeg rPos f G V ε x) ≤ 1`, `normalizedFeedback` leaves
`leyvaHyperboxControl` unchanged. -/
theorem normalizedFeedback_of_le_one {n m : ℕ} {rNeg rPos : Fin m → ℝ}
    {φ : EuclideanSpace ℝ (Fin m) → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {G : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {V : EuclideanSpace ℝ (Fin n) → ℝ} {ε : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (h : φ (leyvaHyperboxControl rNeg rPos f G V ε x) ≤ 1) :
    normalizedFeedback rNeg rPos φ f G V ε x = leyvaHyperboxControl rNeg rPos f G V ε x := by
  rw [normalizedFeedback_def, gaugeNormalize_of_le_one h]

/-- When `1 ≤ φ (leyvaHyperboxControl rNeg rPos f G V ε x)`, `normalizedFeedback` radially rescales
`leyvaHyperboxControl` by `(φ (leyvaHyperboxControl rNeg rPos f G V ε x))⁻¹`. -/
theorem normalizedFeedback_of_ge_one {n m : ℕ} {rNeg rPos : Fin m → ℝ}
    {φ : EuclideanSpace ℝ (Fin m) → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {G : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {V : EuclideanSpace ℝ (Fin n) → ℝ} {ε : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (h : 1 ≤ φ (leyvaHyperboxControl rNeg rPos f G V ε x)) :
    normalizedFeedback rNeg rPos φ f G V ε x =
      (φ (leyvaHyperboxControl rNeg rPos f G V ε x))⁻¹ •
        leyvaHyperboxControl rNeg rPos f G V ε x := by
  rw [normalizedFeedback_def, gaugeNormalize_of_ge_one h]

/-- Unified branch-free formula expressing `normalizedFeedback` as scalar multiplication by
`(max 1 (φ (leyvaHyperboxControl rNeg rPos f G V ε x)))⁻¹`. -/
theorem normalizedFeedback_eq_inv_max_smul {n m : ℕ} (rNeg rPos : Fin m → ℝ)
    (φ : EuclideanSpace ℝ (Fin m) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (G : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (V : EuclideanSpace ℝ (Fin n) → ℝ) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    normalizedFeedback rNeg rPos φ f G V ε x =
      (max 1 (φ (leyvaHyperboxControl rNeg rPos f G V ε x)))⁻¹ •
        leyvaHyperboxControl rNeg rPos f G V ε x := by
  rw [normalizedFeedback_def, gaugeNormalize_eq_inv_max_smul]

/-- Coordinatewise evaluation of `normalizedFeedback` in terms of `leyvaRho` and
`leyvaOptimalVertex`. -/
@[simp, grind =]
theorem normalizedFeedback_apply {n m : ℕ} (rNeg rPos : Fin m → ℝ)
    (φ : EuclideanSpace ℝ (Fin m) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (G : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (V : EuclideanSpace ℝ (Fin n) → ℝ) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    normalizedFeedback rNeg rPos φ f G V ε x i =
      (max 1 (φ (leyvaHyperboxControl rNeg rPos f G V ε x)))⁻¹ *
        leyvaRho m ε (driftLieDeriv f V x) (leyvaBetaR rNeg rPos (inputLieDeriv G V x))
          (leyvaCoordTerm rNeg rPos (inputLieDeriv G V x) i) *
        leyvaOptimalVertex rNeg rPos (inputLieDeriv G V x) i := by
  rw [normalizedFeedback_eq_inv_max_smul, PiLp.smul_apply, smul_eq_mul,
    leyvaHyperboxControl_apply, ← mul_assoc]

/-- Coordinatewise formula for `normalizedFeedback` on the unscaled region
`φ (leyvaHyperboxControl rNeg rPos f G V ε x) ≤ 1`. -/
theorem normalizedFeedback_apply_of_le_one {n m : ℕ} {rNeg rPos : Fin m → ℝ}
    {φ : EuclideanSpace ℝ (Fin m) → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {G : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {V : EuclideanSpace ℝ (Fin n) → ℝ} {ε : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (h : φ (leyvaHyperboxControl rNeg rPos f G V ε x) ≤ 1) (i : Fin m) :
    normalizedFeedback rNeg rPos φ f G V ε x i =
      leyvaRho m ε (driftLieDeriv f V x) (leyvaBetaR rNeg rPos (inputLieDeriv G V x))
        (leyvaCoordTerm rNeg rPos (inputLieDeriv G V x) i) *
        leyvaOptimalVertex rNeg rPos (inputLieDeriv G V x) i := by
  rw [normalizedFeedback_of_le_one h, leyvaHyperboxControl_apply]

/-- Coordinatewise formula for `normalizedFeedback` on the radially normalized region
`1 ≤ φ (leyvaHyperboxControl rNeg rPos f G V ε x)`. -/
theorem normalizedFeedback_apply_of_ge_one {n m : ℕ} {rNeg rPos : Fin m → ℝ}
    {φ : EuclideanSpace ℝ (Fin m) → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {G : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {V : EuclideanSpace ℝ (Fin n) → ℝ} {ε : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (h : 1 ≤ φ (leyvaHyperboxControl rNeg rPos f G V ε x)) (i : Fin m) :
    normalizedFeedback rNeg rPos φ f G V ε x i =
      (φ (leyvaHyperboxControl rNeg rPos f G V ε x))⁻¹ *
        leyvaRho m ε (driftLieDeriv f V x) (leyvaBetaR rNeg rPos (inputLieDeriv G V x))
          (leyvaCoordTerm rNeg rPos (inputLieDeriv G V x) i) *
        leyvaOptimalVertex rNeg rPos (inputLieDeriv G V x) i := by
  rw [normalizedFeedback_of_ge_one h, PiLp.smul_apply, smul_eq_mul,
    leyvaHyperboxControl_apply, ← mul_assoc]

/-- Vanishing of `normalizedFeedback` at the origin whenever `φ` is a gauge and `V` is
differentiable at `0` with `V 0 = 0` and `0 ≤ V` everywhere. -/
theorem normalizedFeedback_zero {n m : ℕ} (rNeg rPos : Fin m → ℝ)
    {φ : EuclideanSpace ℝ (Fin m) → ℝ} (hφ : Convex.IsGauge φ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (G : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {V : EuclideanSpace ℝ (Fin n) → ℝ} (ε : ℝ)
    (hV : DifferentiableAt ℝ V 0) (hV0 : V 0 = 0) (hVnn : ∀ x, 0 ≤ V x) :
    normalizedFeedback rNeg rPos φ f G V ε 0 = 0 := by
  rw [normalizedFeedback_def, leyvaHyperboxControl_zero rNeg rPos f G ε hV hV0 hVnn,
    gaugeNormalize_zero hφ]

/-- For any gauge `φ`, `normalizedFeedback rNeg rPos φ f G V ε x` belongs to `cvsSublevel φ` at
every state `x`. -/
theorem normalizedFeedback_mem_cvsSublevel {n m : ℕ} (rNeg rPos : Fin m → ℝ)
    {φ : EuclideanSpace ℝ (Fin m) → ℝ} (hφ : Convex.IsGauge φ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (G : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (V : EuclideanSpace ℝ (Fin n) → ℝ) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    normalizedFeedback rNeg rPos φ f G V ε x ∈ cvsSublevel φ := by
  rw [normalizedFeedback_def]
  exact gaugeNormalize_mem_cvsSublevel hφ (leyvaHyperboxControl rNeg rPos f G V ε x)

/-- Admissibility of `normalizedFeedback` in `admissibleControls (cvsSublevel φ) n` under
continuity of `f` and `G i`, $C^1$ regularity and nonnegativity of `V` with `V 0 = 0`, `IsCLF` on
`hyperbox rNeg rPos`, and `HasSCP` for `hyperboxGauge rNeg rPos`. -/
theorem normalizedFeedback_mem_admissibleControls {n m : ℕ} {rNeg rPos : Fin m → ℝ}
    (hrNeg : ∀ i, 0 < rNeg i) (hrPos : ∀ i, 0 < rPos i)
    {φ : EuclideanSpace ℝ (Fin m) → ℝ} (hφ : Convex.IsGauge φ)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {G : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {V : EuclideanSpace ℝ (Fin n) → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hf : Continuous f) (hG : ∀ i, Continuous (G i))
    (hV : ContDiff ℝ 1 V) (hV0 : V 0 = 0) (hVnn : ∀ x, 0 ≤ V x)
    (hclf : IsCLF f G (hyperbox rNeg rPos) V)
    (hscp : HasSCP f G (hyperboxGauge rNeg rPos) V) :
    normalizedFeedback rNeg rPos φ f G V ε ∈ admissibleControls (cvsSublevel φ) n := by
  have hclf_scalar : ∀ x ≠ 0,
      driftLieDeriv f V x - leyvaBetaR rNeg rPos (inputLieDeriv G V x) < 0 :=
    (isCLF_hyperbox_iff (fun i ↦ (hrNeg i).le) (fun i ↦ (hrPos i).le)).mp hclf
  have hscp_box : HasHyperboxSmallControl rNeg rPos f G V :=
    (hasSCP_hyperboxGauge_iff_hasHyperboxSmallControl hrNeg hrPos).mp hscp
  have hu_cont : Continuous (leyvaHyperboxControl rNeg rPos f G V ε) :=
    continuous_leyvaHyperboxControl hrNeg hrPos hε hf hG hV hV0 hVnn hclf_scalar hscp_box
  change (fun x ↦ gaugeNormalize φ (leyvaHyperboxControl rNeg rPos f G V ε x)) ∈
    admissibleControls (cvsSublevel φ) n
  exact comp_gaugeNormalize_mem_admissibleControls hφ hu_cont

end NormalizedFeedbackLaw

/-! ### 3. Closed-Loop Global Asymptotic Stabilization and Drift-Scaling Tradeoff -/

section StabilizationAndTradeoff

/-- Pointwise strict Lyapunov decrease of `normalizedFeedback` along the `k`-drift-scaled affine
system for every scaling factor $k \ge M := \sup_{u \in H} \varphi(u)$ and nonzero state $x \neq 0$.
-/
theorem lieDeriv_scaledAffineSystemField_normalizedFeedback_neg {n m : ℕ} [NeZero m]
    {rNeg rPos : Fin m → ℝ}
    (hrNeg : ∀ i, 0 < rNeg i) (hrPos : ∀ i, 0 < rPos i)
    {φ : EuclideanSpace ℝ (Fin m) → ℝ} (hφ : Convex.IsGauge φ)
    (hcomp : IsCompact (cvsSublevel φ)) (hsub : cvsSublevel φ ⊆ hyperbox rNeg rPos)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {G : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {V : EuclideanSpace ℝ (Fin n) → ℝ} {ε k : ℝ} (hε : 0 < ε)
    (hclf : IsCLF f G (hyperbox rNeg rPos) V)
    (hk : hyperboxMaxGauge rNeg rPos φ ≤ k)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    k⁻¹ * driftLieDeriv f V x +
        ⟪inputLieDeriv G V x, normalizedFeedback rNeg rPos φ f G V ε x⟫ < 0 ∧
      Dynamics.lieDeriv
        (fun y ↦ scaledAffineSystemField k f G (normalizedFeedback rNeg rPos φ f G V ε y) y)
        V x < 0 := by
  have h1M : 1 ≤ hyperboxMaxGauge rNeg rPos φ :=
    one_le_hyperboxMaxGauge hrNeg hrPos hφ hcomp hsub
  have h1k : 1 ≤ k := h1M.trans hk
  have hk_pos : 0 < k := lt_of_lt_of_le zero_lt_one h1k
  have hclf_scalar : ∀ z ≠ 0,
      driftLieDeriv f V z - leyvaBetaR rNeg rPos (inputLieDeriv G V z) < 0 :=
    (isCLF_hyperbox_iff (fun i ↦ (hrNeg i).le) (fun i ↦ (hrPos i).le)).mp hclf
  have ha_le_S : driftLieDeriv f V x ≤ leyvaBetaR rNeg rPos (inputLieDeriv G V x) := by
    linarith [hclf_scalar x hx]
  let u := leyvaHyperboxControl rNeg rPos f G V ε x
  obtain ⟨_, hu_coords, hinner⟩ := leyvaHyperboxControl_bounds_of_le hrNeg hrPos hε ha_le_S
  have hu_mem : u ∈ hyperbox rNeg rPos := mem_hyperbox_iff.mpr hu_coords
  have hφu_le_M : φ u ≤ hyperboxMaxGauge rNeg rPos φ :=
    (le_hyperboxMaxGauge_of_mem_hyperbox hrNeg hrPos hφ hu_mem).2
  let s : ℝ := max 1 (φ u)
  have hs1 : 1 ≤ s := le_max_left 1 (φ u)
  have hsk : s ≤ k := max_le h1k (hφu_le_M.trans hk)
  have hdec : driftLieDeriv f V x + ⟪inputLieDeriv G V x, u⟫ < 0 :=
    lieDeriv_leyvaHyperboxControl_neg hrNeg hrPos hε hclf_scalar hx
  have hscaled_neg : k⁻¹ * driftLieDeriv f V x +
      ⟪inputLieDeriv G V x, normalizedFeedback rNeg rPos φ f G V ε x⟫ < 0 := by
    rw [normalizedFeedback_eq_inv_max_smul]
    exact scaled_drift_inner_neg_of_neg hk_pos hs1 hsk hdec hinner
  refine ⟨hscaled_neg, ?_⟩
  rw [lieDeriv_scaledAffineSystemField]
  exact hscaled_neg

/-- **Drift-Scaled Instability Tradeoff**: for any compact gauge control value set
`cvsSublevel φ ⊆ hyperbox rNeg rPos` (`m ≥ 1`), proper $C^1$ Lyapunov function `V` satisfying
`IsCLF` and `HasSCP` on `(hyperbox rNeg rPos, hyperboxGauge rNeg rPos)`, and drift-scaling factor
`k ≥ hyperboxMaxGauge rNeg rPos φ`, the feedback `w = normalizedFeedback rNeg rPos φ f G V ε`
satisfies $k^{-1} a(x) + \langle \beta(x), w(x) \rangle_{\mathbb{R}} < 0$ for all $x \neq 0$ and
globally asymptotically stabilizes $\dot{x} = k^{-1} f(x) + G(x) w(x)$ on $\mathbb{R}^n$ with
global forward ODE solutions from every initial state. -/
theorem remark_2_scaled_instability_tradeoff {n m : ℕ} [NeZero m]
    {rNeg rPos : Fin m → ℝ}
    (hrNeg : ∀ i, 0 < rNeg i) (hrPos : ∀ i, 0 < rPos i)
    {φ : EuclideanSpace ℝ (Fin m) → ℝ} (hφ : Convex.IsGauge φ)
    (hcomp : IsCompact (cvsSublevel φ)) (hsub : cvsSublevel φ ⊆ hyperbox rNeg rPos)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {G : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {V : EuclideanSpace ℝ (Fin n) → ℝ} {ε k : ℝ} (hε : 0 < ε)
    (hf : Continuous f) (hf0 : f 0 = 0) (hG : ∀ i, Continuous (G i))
    (hV : IsProperLyapunov V)
    (hclf : IsCLF f G (hyperbox rNeg rPos) V)
    (hscp : HasSCP f G (hyperboxGauge rNeg rPos) V)
    (hk : hyperboxMaxGauge rNeg rPos φ ≤ k) :
    let w := normalizedFeedback rNeg rPos φ f G V ε
    let F_k := fun x ↦ scaledAffineSystemField k f G (w x) x
    (∀ x ≠ 0, k⁻¹ * driftLieDeriv f V x + ⟪inputLieDeriv G V x, w x⟫ < 0) ∧
    (∀ x₀ : EuclideanSpace ℝ (Fin n),
      ∃ x : ℝ → EuclideanSpace ℝ (Fin n), ODE.IsGlobalForwardODESol F_k Set.univ x₀ x) ∧
    ODE.IsGloballyAsymptoticallyStableIn F_k Set.univ 0 := by
  intro w F_k
  have hw_adm : w ∈ admissibleControls (cvsSublevel φ) n :=
    normalizedFeedback_mem_admissibleControls hrNeg hrPos hφ hε hf hG
      hV.contDiff hV.map_zero hV.nonneg hclf hscp
  have hw0 : w 0 = 0 :=
    normalizedFeedback_zero rNeg rPos hφ f G ε (hV.differentiable 0) hV.map_zero hV.nonneg
  have hF_cont : Continuous F_k :=
    continuous_scaledAffineSystemField k hf hG (mem_admissibleControls_iff.mp hw_adm).1
  have hF0 : F_k 0 = 0 := by
    dsimp [F_k]
    rw [hw0, scaledAffineSystemField_zero_control, hf0, smul_zero]
  have hboth := fun (x : EuclideanSpace ℝ (Fin n)) (hx : x ≠ 0) ↦
    lieDeriv_scaledAffineSystemField_normalizedFeedback_neg hrNeg hrPos hφ hcomp hsub hε hclf hk hx
  obtain ⟨hex, hgas⟩ :=
    globalAsymptoticallyStable_of_properLyapunov hF_cont hF0 hV (fun x hx ↦ (hboth x hx).2)
  exact ⟨fun x hx ↦ (hboth x hx).1, hex, hgas⟩

/-- **Admissibility and Global Asymptotic Stabilization via Radial Gauge Normalization**: if
`cvsSublevel φ` is a compact gauge control value set (`m ≥ 1`) contained in `hyperbox rNeg rPos`
and `V` is a proper $C^1$ Lyapunov function satisfying `IsCLF` and `HasSCP` with respect to
`(hyperbox rNeg rPos, hyperboxGauge rNeg rPos)`, then for every $\varepsilon > 0$ the feedback
`w = normalizedFeedback rNeg rPos φ f G V ε` belongs to `admissibleControls (cvsSublevel φ) n`,
vanishes at `0`, satisfies `1 ≤ M` for `M = hyperboxMaxGauge rNeg rPos φ`, makes the closed-loop
Lie derivative strictly negative off `0`, and globally asymptotically stabilizes
$\dot{x} = M^{-1} f(x) + G(x) w(x)$ on $\mathbb{R}^n$ with global forward trajectories from every
initial state. -/
theorem proposition_1_admissible_and_gas {n m : ℕ} [NeZero m]
    {rNeg rPos : Fin m → ℝ}
    (hrNeg : ∀ i, 0 < rNeg i) (hrPos : ∀ i, 0 < rPos i)
    {φ : EuclideanSpace ℝ (Fin m) → ℝ} (hφ : Convex.IsGauge φ)
    (hcomp : IsCompact (cvsSublevel φ)) (hsub : cvsSublevel φ ⊆ hyperbox rNeg rPos)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {G : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {V : EuclideanSpace ℝ (Fin n) → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hf : Continuous f) (hf0 : f 0 = 0) (hG : ∀ i, Continuous (G i))
    (hV : IsProperLyapunov V)
    (hclf : IsCLF f G (hyperbox rNeg rPos) V)
    (hscp : HasSCP f G (hyperboxGauge rNeg rPos) V) :
    let M := hyperboxMaxGauge rNeg rPos φ
    let w := normalizedFeedback rNeg rPos φ f G V ε
    let F_cl := fun x ↦ scaledAffineSystemField M f G (w x) x
    w ∈ admissibleControls (cvsSublevel φ) n ∧
    w 0 = 0 ∧
    1 ≤ M ∧
    (∀ x ≠ 0, Dynamics.lieDeriv F_cl V x < 0) ∧
    (∀ x₀ : EuclideanSpace ℝ (Fin n),
      ∃ x : ℝ → EuclideanSpace ℝ (Fin n), ODE.IsGlobalForwardODESol F_cl Set.univ x₀ x) ∧
    ODE.IsGloballyAsymptoticallyStableIn F_cl Set.univ 0 := by
  intro M w F_cl
  have hw_adm : w ∈ admissibleControls (cvsSublevel φ) n :=
    normalizedFeedback_mem_admissibleControls hrNeg hrPos hφ hε hf hG
      hV.contDiff hV.map_zero hV.nonneg hclf hscp
  have hw0 : w 0 = 0 :=
    normalizedFeedback_zero rNeg rPos hφ f G ε (hV.differentiable 0) hV.map_zero hV.nonneg
  have h1M : 1 ≤ M := one_le_hyperboxMaxGauge hrNeg hrPos hφ hcomp hsub
  have hF_dec : ∀ x ≠ 0, Dynamics.lieDeriv F_cl V x < 0 := fun x hx ↦
    (lieDeriv_scaledAffineSystemField_normalizedFeedback_neg (x := x)
      hrNeg hrPos hφ hcomp hsub hε hclf le_rfl hx).2
  obtain ⟨_, hex, hgas⟩ :=
    remark_2_scaled_instability_tradeoff hrNeg hrPos hφ hcomp hsub hε hf hf0 hG hV hclf hscp le_rfl
  exact ⟨hw_adm, hw0, h1M, hF_dec, hex, hgas⟩

/-- Direct global asymptotic stabilization corollary when `IsCLF` and `HasSCP` are assumed directly
on the target control value set `(cvsSublevel φ, φ)` inside `hyperbox rNeg rPos`. -/
theorem proposition_1_of_cvs_clf_scp {n m : ℕ} [NeZero m]
    {rNeg rPos : Fin m → ℝ}
    (hrNeg : ∀ i, 0 < rNeg i) (hrPos : ∀ i, 0 < rPos i)
    {φ : EuclideanSpace ℝ (Fin m) → ℝ} (hφ : Convex.IsGauge φ)
    (hcomp : IsCompact (cvsSublevel φ)) (hsub : cvsSublevel φ ⊆ hyperbox rNeg rPos)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {G : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {V : EuclideanSpace ℝ (Fin n) → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hf : Continuous f) (hf0 : f 0 = 0) (hG : ∀ i, Continuous (G i))
    (hV : IsProperLyapunov V)
    (hclf : IsCLF f G (cvsSublevel φ) V)
    (hscp : HasSCP f G φ V) :
    let M := hyperboxMaxGauge rNeg rPos φ
    let w := normalizedFeedback rNeg rPos φ f G V ε
    let F_cl := fun x ↦ scaledAffineSystemField M f G (w x) x
    w ∈ admissibleControls (cvsSublevel φ) n ∧
    w 0 = 0 ∧
    1 ≤ M ∧
    (∀ x ≠ 0, Dynamics.lieDeriv F_cl V x < 0) ∧
    (∀ x₀ : EuclideanSpace ℝ (Fin n),
      ∃ x : ℝ → EuclideanSpace ℝ (Fin n), ODE.IsGlobalForwardODESol F_cl Set.univ x₀ x) ∧
    ODE.IsGloballyAsymptoticallyStableIn F_cl Set.univ 0 :=
  proposition_1_admissible_and_gas hrNeg hrPos hφ hcomp hsub hε hf hf0 hG hV
    (isCLF_hyperbox_of_cvsSublevel_subset hsub hclf)
    (hasSCP_hyperboxGauge_of_cvsSublevel_subset hrNeg hrPos hφ hsub hscp)

/-! ### 4. Boundary Inheritance and High-Gain Boundary Convergence -/

/-- Whenever `b ≠ 0` and directional semi-radii are nonnegative, `leyvaOptimalVertex rNeg rPos b`
lies on the topological frontier of `hyperbox rNeg rPos`. -/
theorem leyvaOptimalVertex_mem_frontier_hyperbox {m : ℕ} {rNeg rPos : Fin m → ℝ}
    (hrNeg : ∀ i, 0 ≤ rNeg i) (hrPos : ∀ i, 0 ≤ rPos i)
    {b : EuclideanSpace ℝ (Fin m)} (hb : b ≠ 0) :
    leyvaOptimalVertex rNeg rPos b ∈ frontier (hyperbox rNeg rPos) := by
  rw [(isCompact_hyperbox rNeg rPos).isClosed.frontier_eq]
  exact ⟨mem_hyperbox_iff.mpr (leyvaOptimalVertex_mem_box hrNeg hrPos b),
    by rw [hyperbox_def]; exact leyvaOptimalVertex_not_mem_interior_box b hb⟩

/-- Boundary-value inheritance: if `cvsSublevel φ ⊆ hyperbox rNeg rPos` and
`leyvaHyperboxControl rNeg rPos f G V ε x` lies on `frontier (hyperbox rNeg rPos)`, then
`normalizedFeedback rNeg rPos φ f G V ε x` lies on `frontier (cvsSublevel φ)` with unit gauge
value. -/
theorem normalizedFeedback_mem_frontier_of_mem_frontier {n m : ℕ} {rNeg rPos : Fin m → ℝ}
    {φ : EuclideanSpace ℝ (Fin m) → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {G : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {V : EuclideanSpace ℝ (Fin n) → ℝ} {ε : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hφ : Convex.IsGauge φ) (hsub : cvsSublevel φ ⊆ hyperbox rNeg rPos)
    (hu : leyvaHyperboxControl rNeg rPos f G V ε x ∈ frontier (hyperbox rNeg rPos)) :
    normalizedFeedback rNeg rPos φ f G V ε x ∈ frontier (cvsSublevel φ) ∧
      φ (normalizedFeedback rNeg rPos φ f G V ε x) = 1 := by
  have h1 : 1 ≤ φ (leyvaHyperboxControl rNeg rPos f G V ε x) :=
    one_le_of_mem_frontier_of_cvsSublevel_subset hφ hsub hu
  obtain ⟨hval, hfr⟩ := apply_gaugeNormalize_of_one_le hφ h1
  rw [← normalizedFeedback_def] at hval hfr
  exact ⟨hfr, hval⟩

/-- **High-Gain Boundary Limit**: at any state `x` with `inputLieDeriv G V x ≠ 0`, the optimal
hyperbox vertex `ω = leyvaOptimalVertex rNeg rPos (inputLieDeriv G V x)` satisfies `1 ≤ φ ω`, and
as $\varepsilon \to +\infty$, `normalizedFeedback rNeg rPos φ f G V ε x` converges to the boundary
point `(φ ω)⁻¹ • ω ∈ frontier (cvsSublevel φ)` satisfying `φ ((φ ω)⁻¹ • ω) = 1`. -/
theorem tendsto_normalizedFeedback_atTop_mem_frontier {n m : ℕ} {rNeg rPos : Fin m → ℝ}
    (hrNeg : ∀ i, 0 < rNeg i) (hrPos : ∀ i, 0 < rPos i)
    {φ : EuclideanSpace ℝ (Fin m) → ℝ}
    (hφ : Convex.IsGauge φ) (hsub : cvsSublevel φ ⊆ hyperbox rNeg rPos)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (G : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (V : EuclideanSpace ℝ (Fin n) → ℝ) {x : EuclideanSpace ℝ (Fin n)}
    (hb : inputLieDeriv G V x ≠ 0) :
    let ω := leyvaOptimalVertex rNeg rPos (inputLieDeriv G V x)
    1 ≤ φ ω ∧
    Tendsto (fun ε ↦ normalizedFeedback rNeg rPos φ f G V ε x) atTop (𝓝 ((φ ω)⁻¹ • ω)) ∧
    (φ ω)⁻¹ • ω ∈ frontier (cvsSublevel φ) ∧
    φ ((φ ω)⁻¹ • ω) = 1 := by
  intro ω
  have hω_fr : ω ∈ frontier (hyperbox rNeg rPos) :=
    leyvaOptimalVertex_mem_frontier_hyperbox (fun i ↦ (hrNeg i).le) (fun i ↦ (hrPos i).le) hb
  have h1_φω : 1 ≤ φ ω := one_le_of_mem_frontier_of_cvsSublevel_subset hφ hsub hω_fr
  have hgn_ω : gaugeNormalize φ ω = (φ ω)⁻¹ • ω := gaugeNormalize_of_ge_one h1_φω
  obtain ⟨hval, hfr⟩ := apply_gaugeNormalize_of_one_le hφ h1_φω
  rw [hgn_ω] at hval hfr
  have htend : Tendsto (fun ε ↦ normalizedFeedback rNeg rPos φ f G V ε x) atTop
      (𝓝 ((φ ω)⁻¹ • ω)) := by
    have hcomp_tend :
        Tendsto (fun ε ↦ gaugeNormalize φ (leyvaHyperboxControl rNeg rPos f G V ε x))
          atTop (𝓝 (gaugeNormalize φ ω)) :=
      (continuous_gaugeNormalize hφ).continuousAt.tendsto.comp
        (tendsto_leyvaHyperboxControl_atTop hrNeg hrPos f G V x)
    rwa [hgn_ω] at hcomp_tend
  exact ⟨h1_φω, htend, hfr, hval⟩

/-- Specialization of `tendsto_normalizedFeedback_atTop_mem_frontier` when every input Lie
derivative coordinate `inputLieDeriv G V x i` is nonzero (`m ≥ 1`). -/
theorem tendsto_normalizedFeedback_atTop_of_forall_ne_zero {n m : ℕ} [NeZero m]
    {rNeg rPos : Fin m → ℝ}
    (hrNeg : ∀ i, 0 < rNeg i) (hrPos : ∀ i, 0 < rPos i)
    {φ : EuclideanSpace ℝ (Fin m) → ℝ}
    (hφ : Convex.IsGauge φ) (hsub : cvsSublevel φ ⊆ hyperbox rNeg rPos)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (G : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (V : EuclideanSpace ℝ (Fin n) → ℝ) {x : EuclideanSpace ℝ (Fin n)}
    (hb : ∀ i, inputLieDeriv G V x i ≠ 0) :
    let ω := leyvaOptimalVertex rNeg rPos (inputLieDeriv G V x)
    1 ≤ φ ω ∧
    Tendsto (fun ε ↦ normalizedFeedback rNeg rPos φ f G V ε x) atTop (𝓝 ((φ ω)⁻¹ • ω)) ∧
    (φ ω)⁻¹ • ω ∈ frontier (cvsSublevel φ) ∧
    φ ((φ ω)⁻¹ • ω) = 1 := by
  have hb_ne : inputLieDeriv G V x ≠ 0 := fun h ↦ hb 0 (by rw [h, PiLp.zero_apply])
  exact tendsto_normalizedFeedback_atTop_mem_frontier hrNeg hrPos hφ hsub f G V hb_ne

/-! ### 5. Non-Vacuity Witness on the Planar Cross-Polytope Control Value Set -/

private noncomputable def saturatingUnstableDrift (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  (4 * (1 + ‖x‖))⁻¹ • x

private noncomputable def unitBasisInputs (i : Fin 2) :
    EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  Function.const (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace.single i (1 : ℝ))

private lemma diamond_vertex_choice (x : EuclideanSpace ℝ (Fin 2)) :
    ∃ v : EuclideanSpace ℝ (Fin 2),
      weightedL1Gauge ![1, 1] v ≤ 1 ∧ ⟪x, v⟫ = -max |x 0| |x 1| := by
  have hφ_eval : ∀ u : EuclideanSpace ℝ (Fin 2), weightedL1Gauge ![1, 1] u = |u 0| + |u 1| :=
    fun u ↦ by rw [weightedL1Gauge_apply, Fin.sum_univ_two]; simp
  by_cases hcmp : |x 1| ≤ |x 0|
  · let sgn : ℝ := if 0 ≤ x 0 then -1 else 1
    let v : EuclideanSpace ℝ (Fin 2) := sgn • EuclideanSpace.single 0 (1 : ℝ)
    refine ⟨v, ?_, ?_⟩
    · rw [hφ_eval v]
      rcases le_or_gt 0 (x 0) with hx0 | hx0
      · simp [v, sgn, hx0]
      · have hnot : ¬ 0 ≤ x 0 := not_le.mpr hx0
        simp [v, sgn, hnot]
    · rw [PiLp.inner_apply, Fin.sum_univ_two, max_eq_left hcmp]
      rcases le_or_gt 0 (x 0) with hx0 | hx0
      · simp [v, sgn, hx0, abs_of_nonneg hx0]
      · have hnot : ¬ 0 ≤ x 0 := not_le.mpr hx0
        simp [v, sgn, hnot, abs_of_neg hx0]
  · have hcmp' : |x 0| ≤ |x 1| := le_of_not_ge hcmp
    let sgn : ℝ := if 0 ≤ x 1 then -1 else 1
    let v : EuclideanSpace ℝ (Fin 2) := sgn • EuclideanSpace.single 1 (1 : ℝ)
    refine ⟨v, ?_, ?_⟩
    · rw [hφ_eval v]
      rcases le_or_gt 0 (x 1) with hx1 | hx1
      · simp [v, sgn, hx1]
      · have hnot : ¬ 0 ≤ x 1 := not_le.mpr hx1
        simp [v, sgn, hnot]
    · rw [PiLp.inner_apply, Fin.sum_univ_two, max_eq_right hcmp']
      rcases le_or_gt 0 (x 1) with hx1 | hx1
      · simp [v, sgn, hx1, abs_of_nonneg hx1]
      · have hnot : ¬ 0 ≤ x 1 := not_le.mpr hx1
        simp [v, sgn, hnot, abs_of_neg hx1]

private lemma max_abs_pos_of_ne_zero {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    0 < max |x 0| |x 1| := by
  by_contra hle
  have h0 : x 0 = 0 := abs_eq_zero.mp (by linarith [abs_nonneg (x 0), le_max_left |x 0| |x 1|])
  have h1 : x 1 = 0 := abs_eq_zero.mp (by linarith [abs_nonneg (x 1), le_max_right |x 0| |x 1|])
  apply hx
  ext i
  fin_cases i <;> simp [h0, h1]

/-- Concrete intended-domain non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` for the polytopic
$\ell^1$ cross-polytope `cvsSublevel (weightedL1Gauge ![1, 1])` inside the unit square
`hyperbox ![1, 1] ![1, 1]`: the maximum gauge bound is `M = 2 > 1` (strictly smaller than the box),
an open-loop globally unstable nonlinear affine system satisfies `IsCLF` and `HasSCP` directly on
`(cvsSublevel φ, φ)`, and `normalizedFeedback` yields global asymptotic stabilization for every
gain $\varepsilon > 0$ and drift-scaling factor $k \ge 2$. -/
theorem weightedL1_diamond_stabilization_witness (ε k : ℝ) (hε : 0 < ε) (hk : 2 ≤ k) :
    let L : Fin 2 → ℝ := ![1, 1]
    let r : Fin 2 → ℝ := ![1, 1]
    let φ := weightedL1Gauge L
    ∃ (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (G : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
      let w := normalizedFeedback r r φ f G quadraticLyapunov ε
      let F_M := fun x ↦ scaledAffineSystemField (hyperboxMaxGauge r r φ) f G (w x) x
      let F_k := fun x ↦ scaledAffineSystemField k f G (w x) x
      cvsSublevel φ ⊆ hyperbox r r ∧
      hyperboxMaxGauge r r φ = 2 ∧
      (∀ x ≠ 0, 0 < driftLieDeriv f quadraticLyapunov x) ∧
      IsCLF f G (cvsSublevel φ) quadraticLyapunov ∧
      HasSCP f G φ quadraticLyapunov ∧
      w ∈ admissibleControls (cvsSublevel φ) 2 ∧
      w 0 = 0 ∧
      ODE.IsGloballyAsymptoticallyStableIn F_M Set.univ 0 ∧
      ODE.IsGloballyAsymptoticallyStableIn F_k Set.univ 0 := by
  intro L r φ
  have hL : ∀ i, 0 < L i := fun i ↦ by fin_cases i <;> simp [L]
  have hr_one : ∀ i, r i = 1 := fun i ↦ by fin_cases i <;> simp [r]
  have hr : ∀ i, 0 < r i := fun i ↦ by rw [hr_one i]; exact zero_lt_one
  have hφ_gauge : Convex.IsGauge φ := isGauge_weightedL1Gauge hL
  have hφ_comp : IsCompact (cvsSublevel φ) := isCompact_cvsSublevel_weightedL1Gauge hL
  have hφ_eval : ∀ u : EuclideanSpace ℝ (Fin 2), φ u = |u 0| + |u 1| := fun u ↦ by
    dsimp only [φ]
    rw [weightedL1Gauge_apply, Fin.sum_univ_two]
    simp [L]
  have hsub : cvsSublevel φ ⊆ hyperbox r r := fun u hu ↦ by
    rw [mem_cvsSublevel_iff, hφ_eval u] at hu
    rw [mem_hyperbox_iff]
    intro i
    rw [hr_one i]
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one] <;>
      exact abs_le.mp (by linarith [abs_nonneg (u 0), abs_nonneg (u 1)])
  have hM_eq : hyperboxMaxGauge r r φ = 2 := by
    let c : EuclideanSpace ℝ (Fin 2) :=
      EuclideanSpace.single 0 (1 : ℝ) + EuclideanSpace.single 1 (1 : ℝ)
    have hc_box : c ∈ hyperbox r r := by
      rw [mem_hyperbox_iff]; intro i; fin_cases i <;> simp [c, r]
    have hφc : φ c = 2 := by rw [hφ_eval c]; norm_num [c]
    refine le_antisymm ?_ ?_
    · obtain ⟨u_max, hu_mem, _, heq⟩ := exists_isMaxOn_hyperbox_eq_hyperboxMaxGauge hr hr hφ_gauge
      rw [← heq, hφ_eval u_max]
      rw [mem_hyperbox_iff] at hu_mem
      have h0 : |u_max 0| ≤ 1 := abs_le.mpr (by simpa [r] using hu_mem 0)
      have h1 : |u_max 1| ≤ 1 := abs_le.mpr (by simpa [r] using hu_mem 1)
      linarith
    · have hle := (le_hyperboxMaxGauge_of_mem_hyperbox hr hr hφ_gauge hc_box).2
      linarith
  refine ⟨saturatingUnstableDrift, unitBasisInputs, ?_⟩
  dsimp only
  have hf_cont : Continuous saturatingUnstableDrift :=
    ((continuous_const.mul (continuous_const.add continuous_norm)).inv₀
      fun x ↦ (by positivity : 0 < 4 * (1 + ‖x‖)).ne').smul continuous_id
  have hf0 : saturatingUnstableDrift 0 = 0 := by simp [saturatingUnstableDrift]
  have hG_cont : ∀ i, Continuous (unitBasisInputs i) := fun i ↦ by
    change Continuous (Function.const _ (EuclideanSpace.single i (1 : ℝ)))
    exact continuous_const
  have ha_eq : ∀ x : EuclideanSpace ℝ (Fin 2),
      driftLieDeriv saturatingUnstableDrift quadraticLyapunov x =
        ‖x‖ ^ 2 / (4 * (1 + ‖x‖)) := fun x ↦ by
    rw [driftLieDeriv_quadraticLyapunov, saturatingUnstableDrift, real_inner_smul_right,
      real_inner_self_eq_norm_sq, div_eq_inv_mul]
  have hb_eq : ∀ x : EuclideanSpace ℝ (Fin 2),
      inputLieDeriv unitBasisInputs quadraticLyapunov x = x := fun x ↦ by
    ext i
    rw [inputLieDeriv_quadraticLyapunov_apply, unitBasisInputs, Function.const_apply,
      PiLp.inner_apply, Fin.sum_univ_two]
    fin_cases i <;> simp
  have ha_pos : ∀ x ≠ (0 : EuclideanSpace ℝ (Fin 2)),
      0 < driftLieDeriv saturatingUnstableDrift quadraticLyapunov x := fun x hx ↦ by
    rw [ha_eq x]
    have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
    positivity
  have hnorm_le_two_max : ∀ x : EuclideanSpace ℝ (Fin 2),
      ‖x‖ ^ 2 ≤ 2 * ‖x‖ * max |x 0| |x 1| := fun x ↦ by
    have hm_nn : 0 ≤ max |x 0| |x 1| := le_trans (abs_nonneg _) (le_max_left _ _)
    have h0_le : |x 0| ≤ max |x 0| |x 1| := le_max_left _ _
    have h1_le : |x 1| ≤ max |x 0| |x 1| := le_max_right _ _
    have hm_le_norm : max |x 0| |x 1| ≤ ‖x‖ := by
      refine max_le ?_ ?_
      · simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 0
      · simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 1
    have hsq_le : ‖x‖ ^ 2 ≤ 2 * (max |x 0| |x 1|) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs]
      nlinarith [sq_abs (x 0), sq_abs (x 1), h0_le, h1_le, abs_nonneg (x 0), abs_nonneg (x 1)]
    nlinarith
  have hclf : IsCLF saturatingUnstableDrift unitBasisInputs (cvsSublevel φ) quadraticLyapunov := by
    rw [isCLF_iff]
    intro x hx
    obtain ⟨v, hvφ, hinner⟩ := diamond_vertex_choice x
    refine ⟨v, mem_cvsSublevel_iff.mpr hvφ, ?_⟩
    rw [ha_eq x, hb_eq x, hinner]
    have hmax_pos : 0 < max |x 0| |x 1| := max_abs_pos_of_ne_zero hx
    have hdiv_lt : ‖x‖ ^ 2 / (4 * (1 + ‖x‖)) < max |x 0| |x 1| := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith [hnorm_le_two_max x, norm_nonneg x]
    linarith
  have hscp : HasSCP saturatingUnstableDrift unitBasisInputs φ quadraticLyapunov := by
    rw [hasSCP_iff]
    intro η hη
    refine ⟨η, hη, fun x hx0 hxd ↦ ?_⟩
    obtain ⟨v, hvφ, hinner⟩ := diamond_vertex_choice x
    refine ⟨(η / 2) • v, ?_, ?_⟩
    · rw [Convex.isPositivelyHomogeneous_iff.mp hφ_gauge.posHom v (half_pos hη).le]
      nlinarith
    · rw [ha_eq x, hb_eq x, real_inner_smul_right, hinner]
      have hmax_pos : 0 < max |x 0| |x 1| := max_abs_pos_of_ne_zero (norm_pos_iff.mp hx0)
      have hdiv_lt : ‖x‖ ^ 2 / (4 * (1 + ‖x‖)) < (η / 2) * max |x 0| |x 1| := by
        rw [div_lt_iff₀ (by positivity)]
        nlinarith [hnorm_le_two_max x, norm_nonneg x]
      linarith
  obtain ⟨hw_adm, hw0, _, _, _, hgas_M⟩ :=
    proposition_1_of_cvs_clf_scp hr hr hφ_gauge hφ_comp hsub hε hf_cont hf0 hG_cont
      (isProperLyapunov_quadraticLyapunov 2) hclf hscp
  have hk_M : hyperboxMaxGauge r r φ ≤ k := hM_eq.trans_le hk
  obtain ⟨_, _, hgas_k⟩ :=
    remark_2_scaled_instability_tradeoff hr hr hφ_gauge hφ_comp hsub hε hf_cont hf0 hG_cont
      (isProperLyapunov_quadraticLyapunov 2)
      (isCLF_hyperbox_of_cvsSublevel_subset hsub hclf)
      (hasSCP_hyperboxGauge_of_cvsSublevel_subset hr hr hφ_gauge hsub hscp) hk_M
  exact ⟨hsub, hM_eq, ha_pos, hclf, hscp, hw_adm, hw0, hgas_M, hgas_k⟩

end StabilizationAndTradeoff

end Papers.arxiv_2112_02451

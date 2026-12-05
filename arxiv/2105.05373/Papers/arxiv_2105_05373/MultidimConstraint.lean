module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yue You, Mark van der Laan, Philip Collender, Qu Cheng, Alan Hubbard, Nicholas P Jewell,
Zhiyue Tom Hu, Robin Mejia, Justin Remais, "Estimation of population size based on capture
recapture designs and evaluation of the estimation reliability", arXiv:2105.05373 (v1),
https://arxiv.org/abs/2105.05373. Original paper copyright (c) 2021 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.Statistics.Semiparametric.CanonicalGradient.Basic
public import Papers.arxiv_2105_05373.IndependenceModel

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Multidimensional Constraint Tangent Space, Projection Formula, and Mutual Independence

This module formalizes Appendix Section `` (lines 1397–1411 of
`main.tex`), characterizing the tangent space $T(P)$, orthogonal
projection $\Pi_T$, and canonical gradient under a $d$-dimensional constraint $\Phi(P) = 0$ on a
model ${\cal M}_1$, together with the Section 2.3 mutual-independence separation:

- The constrained tangent subspace
  `constrainedTangentSpace T₁ D := T₁ ⊓ (Submodule.span ℝ (Set.range D))ᗮ`,
  representing $\{S \in T_1(P) : S \perp D^*_\Phi(P)_j\ \forall j\}$.
- Proof that every score $S$ of a DQM path lying in ${\cal M} = \{Q \in {\cal M}_1 : \Phi(Q) = 0\}$
  through $P$ is orthogonal to every component of $D^*_\Phi(P)$, so
  `semiparametricTangentSpace {Q ∈ M₁ | Φ Q = 0} P ≤ constrainedTangentSpace T₁ D`.
- The explicit Gram-matrix projection formula onto `Submodule.span ℝ (Set.range D)` whenever
  the covariance matrix $\Sigma = E_P[D^*_\Phi(P) D^*_\Phi(P)^\top] = \mathrm{l2CovMatrix}\,P\,D$
  is positive definite (Appendix A.3 line 1410).
- Proof that `starProjection` onto `constrainedTangentSpace T₁ D` equals
  `T₁.starProjection S - spanProjection P D (T₁.starProjection S)` (repairing the omitted
  subscript `1` on $\Pi_{T_1}$ in Appendix A.3 line 1407) and the resulting canonical-gradient
  projection theorem `canonicalGradient_constrained_eq`.
- Specialization to the mutual-independence model ${\cal M}^F_{III}$ (Section 2.3 lines 263–270)
  where all $K$ binary capture indicators are mutually independent, together with Bernstein's
  $K = 3$ XOR counterexample showing pairwise independence does not imply mutual independence.

## Main declarations

- `Papers.arxiv_2105_05373.constrainedTangentSpace`: the subspace
  $\{S \in T_1 : \forall j, \langle S, D_j \rangle = 0\}$ in `Lp ℝ 2 P`.
- `Papers.arxiv_2105_05373.semiparametricTangentSpace_constrained_le`: every DQM score of the
  constrained model $\{Q \in {\cal M}_1 : \Phi(Q) = 0\}$ lies in
  `constrainedTangentSpace (semiparametricTangentSpace M₁ P) D`.
- `Papers.arxiv_2105_05373.spanProjection`,
  `Papers.arxiv_2105_05373.spanProjection_eq_starProjection`,
  `Papers.arxiv_2105_05373.starProjection_constrainedTangentSpace`,
  `Papers.arxiv_2105_05373.spanProjection_starProjection_constrained_eq_zero`,
  `Papers.arxiv_2105_05373.canonicalGradient_constrained_eq`:
  Gram-inverse projection, repaired Appendix A.3 $\Pi_T(S) = \Pi_{T_1}(S) - \Pi_D(\Pi_{T_1}(S))$,
  and canonical gradient projection formula.
- `Papers.arxiv_2105_05373.IsMutualIndepDist`,
  `Papers.arxiv_2105_05373.fullTarget_of_isMutualIndepDist`,
  `Papers.arxiv_2105_05373.exists_pairwiseIndep_not_mutualIndep_three`:
  the mutually independent $K$-sample Bernoulli model ${\cal M}^F_{III}$ and Bernstein's $K = 3$
  separation counterexample.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2105.05373v1`):
- Section 2.3 (lines 263–270): `IsMutualIndepDist`, `fullTarget_of_isMutualIndepDist`,
  `exists_pairwiseIndep_not_mutualIndep_three`.
- Section 2.5 (lines 385–388) and Appendix A.3 (lines 1397–1411, Lemma):
  `constrainedTangentSpace`, `semiparametricTangentSpace_constrained_le`,
  `spanProjection`, `spanProjection_eq_starProjection`,
  `starProjection_constrainedTangentSpace`, `canonicalGradient_constrained_eq`.

## Formalization Notes

1. In Appendix A.3 (line 1407), the projection formula prints
   $\Pi_T(S) = \Pi_T(S) - \Pi_{D^*_\Phi}(\Pi_T(S))$, dropping the subscript `1` on both
   right-hand occurrences of $\Pi_{T_1}$. Since $T \perp D^*_\Phi$,
   $\Pi_{D^*_\Phi}(\Pi_T(S)) = 0$ identically; the true orthogonal projection onto
   $T = T_1 \cap (\mathrm{span}\,D^*_\Phi)^\perp$ is
   $\Pi_T(S) = \Pi_{T_1}(S) - \Pi_{D^*_\Phi}(\Pi_{T_1}(S))$
   (`starProjection_constrainedTangentSpace`,
   `spanProjection_starProjection_constrained_eq_zero`).
2. In Section 2.3 (lines 265–269), the paper writes that mutual independence of
   $(B^*(1), \dots, B^*(K))$ can be defined by the $K(K-1)/2$ pairwise independence constraints
   $\Phi_{III}(P^*) = 0$. For $K \ge 3$, pairwise independence is strictly weaker than mutual
   independence (`exists_pairwiseIndep_not_mutualIndep_three`).
See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2105_05373

open scoped BigOperators InnerProductSpace Topology
open Filter Finset MeasureTheory

section ConstrainedTangentBasic

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {ι : Type*}

/-- The constrained tangent subspace $T = \{S \in T_1 : S \perp D_j\ \forall j \in \iota\}$
of a closed subspace $T_1 \subseteq L^2(P)$ cut out by orthogonality to a family
$D : \iota \to L^2(P)$ (Appendix A.3 line 1404). -/
noncomputable def constrainedTangentSpace {P : Measure 𝒳}
    (T₁ : Submodule ℝ (Lp ℝ 2 P)) (D : ι → Lp ℝ 2 P) : Submodule ℝ (Lp ℝ 2 P) :=
  T₁ ⊓ (Submodule.span ℝ (Set.range D))ᗮ

/-- Definitional unfolding of `constrainedTangentSpace`. -/
lemma constrainedTangentSpace_def {P : Measure 𝒳}
    (T₁ : Submodule ℝ (Lp ℝ 2 P)) (D : ι → Lp ℝ 2 P) :
    constrainedTangentSpace T₁ D = T₁ ⊓ (Submodule.span ℝ (Set.range D))ᗮ := rfl

/-- Membership characterization for `constrainedTangentSpace`: $S \in T$ iff $S \in T_1$ and
$\langle S, D_j \rangle = 0$ for every $j \in \iota$. -/
@[simp, grind =]
theorem mem_constrainedTangentSpace_iff {P : Measure 𝒳}
    {T₁ : Submodule ℝ (Lp ℝ 2 P)} {D : ι → Lp ℝ 2 P} {S : Lp ℝ 2 P} :
    S ∈ constrainedTangentSpace T₁ D ↔ S ∈ T₁ ∧ ∀ j : ι, ⟪S, D j⟫_ℝ = 0 := by
  rw [constrainedTangentSpace_def, Submodule.mem_inf, Submodule.mem_orthogonal]
  constructor
  · rintro ⟨hT₁, horth⟩
    exact ⟨hT₁, fun j ↦ by rw [real_inner_comm]; exact horth (D j) (Submodule.subset_span ⟨j, rfl⟩)⟩
  · rintro ⟨hT₁, horth⟩
    refine ⟨hT₁, fun u hu ↦ ?_⟩
    refine Submodule.span_induction (p := fun u _ ↦ ⟪u, S⟫_ℝ = 0) ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨j, rfl⟩
      rw [real_inner_comm]
      exact horth j
    · simp
    · intro x y _ _ hx hy; rw [inner_add_left, hx, hy, add_zero]
    · intro c x _ hx; rw [inner_smul_left, hx, mul_zero]

/-- If $T_1$ is closed in $L^2(P)$, then `constrainedTangentSpace T₁ D` is closed in $L^2(P)$. -/
theorem isClosed_constrainedTangentSpace {P : Measure 𝒳}
    {T₁ : Submodule ℝ (Lp ℝ 2 P)} (hT₁ : IsClosed (T₁ : Set (Lp ℝ 2 P))) (D : ι → Lp ℝ 2 P) :
    IsClosed (constrainedTangentSpace T₁ D : Set (Lp ℝ 2 P)) :=
  hT₁.inter (Submodule.isClosed_orthogonal _)

/-- Completeness of `constrainedTangentSpace T₁ D` when $T_1$ is complete. -/
instance instCompleteSpaceConstrainedTangentSpace {P : Measure 𝒳}
    {T₁ : Submodule ℝ (Lp ℝ 2 P)} [CompleteSpace T₁] (D : ι → Lp ℝ 2 P) :
    CompleteSpace (constrainedTangentSpace T₁ D) :=
  (isClosed_constrainedTangentSpace (completeSpace_coe_iff_isComplete.mp inferInstance).isClosed
    D).completeSpace_coe

/-- Orthogonal projection instance on `constrainedTangentSpace T₁ D` when $T_1$ is complete. -/
instance instHasOrthogonalProjectionConstrainedTangentSpace {P : Measure 𝒳}
    {T₁ : Submodule ℝ (Lp ℝ 2 P)} [CompleteSpace T₁] (D : ι → Lp ℝ 2 P) :
    (constrainedTangentSpace T₁ D).HasOrthogonalProjection :=
  inferInstance

/-- Scoped orthogonal projection instance for the finite-dimensional span of a finite family in
$L^2(P)$. -/
scoped instance instHasOrthogonalProjectionSpanRange {P : Measure 𝒳} [Finite ι]
    (D : ι → Lp ℝ 2 P) :
    (Submodule.span ℝ (Set.range D)).HasOrthogonalProjection := by
  have : FiniteDimensional ℝ (Submodule.span ℝ (Set.range D)) :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_range D)
  infer_instance

end ConstrainedTangentBasic

section ConstrainedTangentInclusion

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {ι : Type*} [Fintype ι]

/-- **Tangent-space inclusion for constrained semiparametric models** (Appendix A.3):
if $\Phi : \mathrm{Measure}\,\mathcal{X} \to \mathrm{EuclideanSpace}\,\mathbb{R}\,\iota$ is
pathwise differentiable at $P \in {\cal M}_1$ relative to ${\cal M}_1$ with canonical gradient
$D : \iota \to L^2(P)$ and $\Phi(P) = 0$, then the semiparametric tangent space of the constrained
submodel ${\cal M} = \{Q \in {\cal M}_1 : \Phi(Q) = 0\}$ at $P$ is contained in
`constrainedTangentSpace (semiparametricTangentSpace M₁ P) D`. -/
theorem semiparametricTangentSpace_constrained_le
    {M₁ : Set (Measure 𝒳)} {Φ : Measure 𝒳 → EuclideanSpace ℝ ι}
    {P : Measure 𝒳} [IsProbabilityMeasure P] {D : ι → Lp ℝ 2 P}
    (hP : Φ P = 0) (hD : IsCanonicalGradientAt M₁ Φ P D) :
    semiparametricTangentSpace {Q ∈ M₁ | Φ Q = 0} P ≤
      constrainedTangentSpace (semiparametricTangentSpace M₁ P) D := by
  have hclosed :
      IsClosed (constrainedTangentSpace (semiparametricTangentSpace M₁ P) D : Set (Lp ℝ 2 P)) :=
    isClosed_constrainedTangentSpace (isClosed_semiparametricTangentSpace M₁ P) D
  rw [semiparametricTangentSpace_def]
  refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) hclosed
  rintro g hg
  obtain ⟨P_path, hmem, hdqm⟩ := mem_tangentSet_iff.mp hg
  have hM₁_path : HasModelDQMScoreAt M₁ P_path P g :=
    ⟨hmem.mono fun _ h ↦ h.1, hdqm⟩
  have hgT₁ : g ∈ semiparametricTangentSpace M₁ P :=
    mem_semiparametricTangentSpace_of_mem_tangentSet hM₁_path.mem_tangentSet
  rw [SetLike.mem_coe, mem_constrainedTangentSpace_iff]
  refine ⟨hgT₁, fun j ↦ ?_⟩
  have hderiv := hD.isGradientAt.2 P_path g hM₁_path
  have hzero_tendsto :
      Tendsto (fun t : ℝ ↦ t⁻¹ • (Φ (P_path t) - Φ P)) (𝓝[≠] 0) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [nhdsWithin_le_nhds hmem] with t ht
    simp [ht.2, hP]
  have hlim_eq :
      gradientOperator P (semiparametricTangentSpace M₁ P) D ⟨g, hgT₁⟩ = 0 :=
    tendsto_nhds_unique hderiv hzero_tendsto
  have hj := congrArg (fun v : EuclideanSpace ℝ ι ↦ v.ofLp j) hlim_eq
  rw [gradientOperator_apply_apply, PiLp.zero_apply, real_inner_comm] at hj
  exact hj

end ConstrainedTangentInclusion

section ConstrainedTangentProjection

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The explicit Gram-matrix orthogonal projection formula onto $\mathrm{span}(D)$
(Appendix A.3 line 1410):
$\Pi_D(S) = E(S D^\top) E(D D^\top)^{-1} D =
\sum_{i, j} \langle S, D_j \rangle (E[D D^\top]^{-1})_{j, i} D_i$. -/
noncomputable def spanProjection (P : Measure 𝒳) (D : ι → Lp ℝ 2 P) (S : Lp ℝ 2 P) : Lp ℝ 2 P :=
  ∑ i : ι, (∑ j : ι, ⟪S, D j⟫_ℝ * (l2CovMatrix P D)⁻¹ j i) • D i

/-- Definitional unfolding of `spanProjection`. -/
lemma spanProjection_def (P : Measure 𝒳) (D : ι → Lp ℝ 2 P) (S : Lp ℝ 2 P) :
    spanProjection P D S =
      ∑ i : ι, (∑ j : ι, ⟪S, D j⟫_ℝ * (l2CovMatrix P D)⁻¹ j i) • D i := rfl

/-- `spanProjection P D S` always lies in `Submodule.span ℝ (Set.range D)`. -/
theorem spanProjection_mem_span (P : Measure 𝒳) (D : ι → Lp ℝ 2 P) (S : Lp ℝ 2 P) :
    spanProjection P D S ∈ Submodule.span ℝ (Set.range D) := by
  rw [spanProjection_def]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- **Gram-inverse orthogonal projection theorem** (Appendix A.3 line 1410):
when the covariance matrix $E_P[D D^\top] = \mathrm{l2CovMatrix}\,P\,D$ is positive definite
(equivalently $D_1, \dots, D_d$ are linearly independent in $L^2(P)$), `spanProjection P D S`
coincides with the Hilbert orthogonal projection
`(Submodule.span ℝ (Set.range D)).starProjection S`. -/
theorem spanProjection_eq_starProjection (P : Measure 𝒳) {D : ι → Lp ℝ 2 P}
    (hpos : (l2CovMatrix P D).PosDef) (S : Lp ℝ 2 P) :
    spanProjection P D S = (Submodule.span ℝ (Set.range D)).starProjection S := by
  have hinv_mul : (l2CovMatrix P D)⁻¹ * l2CovMatrix P D = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hpos.det_pos.ne')
  have hmem := spanProjection_mem_span P D S
  have horth : S - spanProjection P D S ∈ (Submodule.span ℝ (Set.range D))ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    refine Submodule.span_induction (p := fun u _ ↦ ⟪u, S - spanProjection P D S⟫_ℝ = 0)
      ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨k, rfl⟩
      rw [real_inner_comm, inner_sub_left, spanProjection_def, sum_inner]
      have hcalc :
          ∑ i : ι, ⟪(∑ j : ι, ⟪S, D j⟫_ℝ * (l2CovMatrix P D)⁻¹ j i) • D i, D k⟫_ℝ =
            ⟪S, D k⟫_ℝ := by
        simp_rw [inner_smul_left, RCLike.conj_to_real, Finset.sum_mul]
        rw [Finset.sum_comm]
        have hinner : ∀ j : ι,
            ∑ i : ι, ⟪S, D j⟫_ℝ * (l2CovMatrix P D)⁻¹ j i * ⟪D i, D k⟫_ℝ =
              ⟪S, D j⟫_ℝ * ((l2CovMatrix P D)⁻¹ * l2CovMatrix P D) j k := fun j ↦ by
          rw [Matrix.mul_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [l2CovMatrix_apply]
          ring
        simp_rw [hinner, hinv_mul, Matrix.one_apply, mul_ite, mul_one, mul_zero]
        simp
      rw [hcalc, sub_self]
    · simp
    · intro x y _ _ hx hy; rw [inner_add_left, hx, hy, add_zero]
    · intro c x _ hx; rw [inner_smul_left, hx, mul_zero]
  exact (Submodule.eq_starProjection_of_mem_orthogonal' hmem horth
    (add_sub_cancel (spanProjection P D S) S).symm).symm

/-- **Projection onto a constrained tangent space** (Appendix A.3 line 1407, repaired):
if $T_1 \subseteq L^2(P)$ is a complete subspace containing every component $D_j$ and
`l2CovMatrix P D` is positive definite, then the orthogonal projection onto
$T = \{S \in T_1 : S \perp D\}$ is given by
$\Pi_T(S) = \Pi_{T_1}(S) - \Pi_D(\Pi_{T_1}(S))$. -/
theorem starProjection_constrainedTangentSpace (P : Measure 𝒳)
    (T₁ : Submodule ℝ (Lp ℝ 2 P)) [CompleteSpace T₁] {D : ι → Lp ℝ 2 P}
    (hD_mem : ∀ j : ι, D j ∈ T₁) (hpos : (l2CovMatrix P D).PosDef) (S : Lp ℝ 2 P) :
    (constrainedTangentSpace T₁ D).starProjection S =
      T₁.starProjection S - spanProjection P D (T₁.starProjection S) := by
  let S₁ : Lp ℝ 2 P := T₁.starProjection S
  let v : Lp ℝ 2 P := S₁ - spanProjection P D S₁
  have hspan_le : Submodule.span ℝ (Set.range D) ≤ T₁ :=
    Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact hD_mem j)
  have hproj_eq : spanProjection P D S₁ = (Submodule.span ℝ (Set.range D)).starProjection S₁ :=
    spanProjection_eq_starProjection P hpos S₁
  have hv_mem : v ∈ constrainedTangentSpace T₁ D := by
    rw [constrainedTangentSpace_def, Submodule.mem_inf]
    refine ⟨Submodule.sub_mem _ (Submodule.starProjection_apply_mem T₁ S)
      (hspan_le (spanProjection_mem_span P D S₁)), ?_⟩
    change S₁ - spanProjection P D S₁ ∈ (Submodule.span ℝ (Set.range D))ᗮ
    rw [hproj_eq]
    exact Submodule.sub_starProjection_mem_orthogonal S₁
  have hrem_orth : S - v ∈ (constrainedTangentSpace T₁ D)ᗮ := by
    have hsplit : S - v = (S - S₁) + spanProjection P D S₁ := by
      simp only [v]; abel
    rw [hsplit]
    refine Submodule.add_mem _ ?_ ?_
    · exact Submodule.orthogonal_le inf_le_left (Submodule.sub_starProjection_mem_orthogonal S)
    · exact Submodule.orthogonal_le inf_le_right
        (Submodule.le_orthogonal_orthogonal _ (spanProjection_mem_span P D S₁))
  exact Submodule.eq_starProjection_of_mem_orthogonal' hv_mem hrem_orth
    (add_sub_cancel v S).symm

/-- For every $S \in L^2(P)$, projecting onto $T$ and then applying `spanProjection P D` yields
zero identically (since $T \perp D$); hence the typographical formula
$\Pi_T(S) = \Pi_T(S) - \Pi_D(\Pi_T(S))$ in Appendix A.3 line 1407 reduces to the tautology
$\Pi_T(S) = \Pi_T(S) - 0$, whereas the true formula uses $\Pi_{T_1}$ on the right-hand side. -/
theorem spanProjection_starProjection_constrained_eq_zero (P : Measure 𝒳)
    (T₁ : Submodule ℝ (Lp ℝ 2 P)) [CompleteSpace T₁] {D : ι → Lp ℝ 2 P} (S : Lp ℝ 2 P) :
    spanProjection P D ((constrainedTangentSpace T₁ D).starProjection S) = 0 := by
  have hmem := Submodule.starProjection_apply_mem (constrainedTangentSpace T₁ D) S
  have horth := (mem_constrainedTangentSpace_iff.mp hmem).2
  rw [spanProjection_def]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hzero : ∑ j : ι, ⟪(constrainedTangentSpace T₁ D).starProjection S, D j⟫_ℝ *
      (l2CovMatrix P D)⁻¹ j i = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by rw [horth j, zero_mul]
  rw [hzero, zero_smul]

/-- **Constrained canonical gradient projection formula** (Appendix A.3): when the constrained
model ${\cal M} = \{Q \in {\cal M}_1 : \Phi(Q) = 0\}$ attains the full constrained tangent space
`constrainedTangentSpace (semiparametricTangentSpace M₁ P) DΦ` with positive-definite covariance
`l2CovMatrix P DΦ`, the canonical gradient of any ${\cal M}_1$-pathwise-differentiable functional
$\psi$ at $P$ relative to ${\cal M}$ equals
$D^*_{\mathcal{M}_1, i} - \Pi_{D_\Phi}(D^*_{\mathcal{M}_1, i})$. -/
theorem canonicalGradient_constrained_eq
    {M₁ : Set (Measure 𝒳)} {Φ : Measure 𝒳 → EuclideanSpace ℝ ι}
    {P : Measure 𝒳} [IsProbabilityMeasure P] {DΦ : ι → Lp ℝ 2 P}
    (hDΦ : IsCanonicalGradientAt M₁ Φ P DΦ)
    (hpos : (l2CovMatrix P DΦ).PosDef)
    (htan : semiparametricTangentSpace {Q ∈ M₁ | Φ Q = 0} P =
      constrainedTangentSpace (semiparametricTangentSpace M₁ P) DΦ)
    {ι' : Type*} [Fintype ι'] {ψ : Measure 𝒳 → EuclideanSpace ℝ ι'}
    (hψ : IsPathwiseDifferentiableAt M₁ ψ P) (i : ι') :
    canonicalGradient {Q ∈ M₁ | Φ Q = 0} ψ P i =
      canonicalGradient M₁ ψ P i - spanProjection P DΦ (canonicalGradient M₁ ψ P i) := by
  rw [hψ.canonicalGradient_mono_apply (M₁ := {Q ∈ M₁ | Φ Q = 0}) (fun _ h ↦ h.1) i]
  have hproj_congr :
      (semiparametricTangentSpace {Q ∈ M₁ | Φ Q = 0} P).starProjection
          (canonicalGradient M₁ ψ P i) =
        (constrainedTangentSpace (semiparametricTangentSpace M₁ P) DΦ).starProjection
          (canonicalGradient M₁ ψ P i) := by
    refine (Submodule.eq_starProjection_of_mem_orthogonal' ?_ ?_ (add_sub_cancel _ _).symm).symm
    · rw [← htan]; exact Submodule.starProjection_apply_mem _ _
    · rw [← htan]; exact Submodule.sub_starProjection_mem_orthogonal _
  rw [hproj_congr,
    starProjection_constrainedTangentSpace P (semiparametricTangentSpace M₁ P) hDΦ.1 hpos]
  have hmem : canonicalGradient M₁ ψ P i ∈ semiparametricTangentSpace M₁ P :=
    hψ.isCanonicalGradientAt_canonicalGradient.1 i
  rw [Submodule.starProjection_eq_self_iff.mpr hmem]

end ConstrainedTangentProjection

section MutualIndependenceModel

/-- A full-data distribution $P^*$ on `CaptureHistory K` satisfies the mutual-independence model
${\cal M}^F_{III}$ (Section 2.3 lines 264–270) if it is a valid full-data distribution factoring
as the product of its $K$ Bernoulli coordinate marginals:
$P^*(b) = \prod_{k=1}^K P^*(B^*(k) = b(k))$. -/
def IsMutualIndepDist {K : ℕ} (Pstar : CaptureHistory K → ℝ) : Prop :=
  IsFullDist Pstar ∧
    ∀ b : CaptureHistory K,
      Pstar b = ∏ k : Fin K,
        if b k = false then fullZeroProb k Pstar else 1 - fullZeroProb k Pstar

/-- Definitional unfolding of `IsMutualIndepDist`. -/
lemma isMutualIndepDist_def {K : ℕ} (Pstar : CaptureHistory K → ℝ) :
    IsMutualIndepDist Pstar =
      (IsFullDist Pstar ∧
        ∀ b : CaptureHistory K,
          Pstar b = ∏ k : Fin K,
            if b k = false then fullZeroProb k Pstar else 1 - fullZeroProb k Pstar) := rfl

/-- Under the mutual-independence model ${\cal M}^F_{III}$, the capture probability equals
$\Psi^F(P^*) = 1 - \prod_{k=1}^K P^*(B^*(k) = 0)$. -/
theorem fullTarget_of_isMutualIndepDist {K : ℕ} {Pstar : CaptureHistory K → ℝ}
    (hM : IsMutualIndepDist Pstar) :
    fullTarget Pstar = 1 - ∏ k : Fin K, fullZeroProb k Pstar := by
  rw [fullTarget_def, hM.2 (zeroHistory K)]
  simp only [zeroHistory_apply, ite_true]

/-- Bernstein's XOR distribution on $K = 3$ samples ($1/4$ mass on each of the four even-parity
histories `(0,0,0), (0,1,1), (1,0,1), (1,1,0)`): every pair of samples is independent
($\Phi_{II, j_1, j_2}(P^*) = 0$ for all $j_1 \neq j_2$), yet $(B^*(1), B^*(2), B^*(3))$ are NOT
mutually independent ($P^*(0,0,0) = 1/4 \neq 1/8 = \prod_k P^*(B^*(k)=0)$). This witnesses the
strict gap in Section 2.3 lines 265–269 between pairwise independence $\Phi_{III}(P^*) = 0$ and
full mutual independence for $K \ge 3$. -/
noncomputable def bernsteinXorDist : CaptureHistory 3 → ℝ := fun b ↦
  if captureCount b = 0 ∨ captureCount b = 2 then 1 / 4 else 0

/-- Bernstein's XOR distribution is a valid full-data distribution satisfying all three pairwise
independence constraints (`indepConstraint j₁ j₂ = 0` for all $j_1 \neq j_2$) while failing
`IsMutualIndepDist`. -/
theorem exists_pairwiseIndep_not_mutualIndep_three :
    IsFullDist bernsteinXorDist ∧
    (∀ j₁ j₂ : Fin 3, j₁ ≠ j₂ →
      fullZeroPairProb j₁ j₂ bernsteinXorDist =
        fullZeroProb j₁ bernsteinXorDist * fullZeroProb j₂ bernsteinXorDist) ∧
    ¬ IsMutualIndepDist bernsteinXorDist := by
  have heval : ∀ b0 b1 b2 : Bool,
      bernsteinXorDist ![b0, b1, b2] =
        if (b0 = false ∧ b1 = false ∧ b2 = false) ∨
           (b0 = false ∧ b1 = true ∧ b2 = true) ∨
           (b0 = true ∧ b1 = false ∧ b2 = true) ∨
           (b0 = true ∧ b1 = true ∧ b2 = false) then (1 / 4 : ℝ) else 0 := by
    intro b0 b1 b2
    simp only [bernsteinXorDist]
    refine if_congr ?_ rfl rfl
    cases b0 <;> cases b1 <;> cases b2 <;> decide
  have hprob : ProbabilityTheory.IsProbDist bernsteinXorDist := by
    refine ⟨fun b ↦ ?_, ?_⟩
    · simp only [bernsteinXorDist]; split_ifs <;> norm_num
    · rw [sum_captureHistory_three]
      simp only [heval]
      norm_num
  have h0_val : bernsteinXorDist (zeroHistory 3) = 1 / 4 := by
    have hz : zeroHistory 3 = ![false, false, false] := by ext i; fin_cases i <;> rfl
    rw [hz, heval]
    norm_num
  have hfull : IsFullDist bernsteinXorDist :=
    ⟨hprob, by rw [h0_val]; norm_num, by rw [h0_val]; norm_num⟩
  have hmarg : ∀ j : Fin 3, fullZeroProb j bernsteinXorDist = 1 / 2 := by
    intro j
    rw [fullZeroProb_def, sum_captureHistory_three]
    fin_cases j <;> simp only [heval] <;> norm_num
  have hpair : ∀ j₁ j₂ : Fin 3, j₁ ≠ j₂ →
      fullZeroPairProb j₁ j₂ bernsteinXorDist =
        fullZeroProb j₁ bernsteinXorDist * fullZeroProb j₂ bernsteinXorDist := by
    intro j₁ j₂ hne
    rw [hmarg j₁, hmarg j₂, fullZeroPairProb_def, sum_captureHistory_three]
    fin_cases j₁ <;> fin_cases j₂
    all_goals first
      | exact absurd rfl hne
      | (simp only [heval]; norm_num)
  refine ⟨hfull, hpair, ?_⟩
  intro hmut
  have htarget := fullTarget_of_isMutualIndepDist hmut
  rw [fullTarget_def, h0_val] at htarget
  simp_rw [hmarg, Fin.prod_univ_three] at htarget
  norm_num at htarget

end MutualIndependenceModel

end Papers.arxiv_2105_05373

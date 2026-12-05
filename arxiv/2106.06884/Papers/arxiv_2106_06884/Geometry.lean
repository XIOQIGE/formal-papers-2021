module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yusef Maleki, "Stereographic Geometry of
   Coherence and Which-path Information", arXiv:2106.06884 (v1),
   https://arxiv.org/abs/2106.06884, DOI: https://doi.org/10.1364/OL.44.005513. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_06884.BlochBall

/-!
# Stereographic Hopf-Fibration Geometry of Quantum Complementarity

Synthesis module re-exporting `Papers.arxiv_2106_06884.BlochBall` (and transitively
`Observables`, `StereographicHopf`, and `ComplementaritySubspaces`) and packaging the full
Hopf-fibration complementarity correspondence $S^7 \xrightarrow{\mathcal{P}} \tilde{\mathbb{H}}
\xrightarrow{\mathcal{Q}} S^4 \to B^3$ (`stereographic_complementarity_geometry`) under standard
Lean axioms.
-/

public section

namespace Papers.arxiv_2106_06884

open scoped OnePoint

/-- Unified geometric correspondence for any pure two-qubit state `ψ ∈ S⁷`:
1. Conservation on $S^4$ and $B^3$: $V(\psi)^2 + D(\psi)^2 + C(\psi)^2 = 1$ and
   $\lVert \mathrm{blochBallVec}\,\psi \rVert^2 = V(\psi)^2 + D(\psi)^2 = 1 - C(\psi)^2 \le 1$;
2. Reduced photon purity law: $V(\psi)^2 + D(\psi)^2 = 2\,\mathrm{Tr}(\rho_{\mathrm{ph}}(\psi)^2)
   - 1$;
3. Product-state boundary correspondence: `isProductState ψ ↔ stereoProj ψ ∈ Set.range
   coeComplexOnePoint ↔ blochBallVec ψ ∈ Metric.sphere 0 1`;
4. Maximal-entanglement center correspondence: `concurrence ψ = 1 ↔ blochBallVec ψ = 0`. -/
theorem stereographic_complementarity_geometry
    {ψ : EuclideanSpace ℂ (Fin 2 × Fin 2)}
    (hψ : ψ ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin 2 × Fin 2)) 1) :
    (visibility ψ ^ 2 + predictability ψ ^ 2 + concurrence ψ ^ 2 = 1 ∧
      ‖blochBallVec ψ‖ ^ 2 = 1 - concurrence ψ ^ 2 ∧
      blochBallVec ψ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
    (visibility ψ ^ 2 + predictability ψ ^ 2 = 2 * (rhoPhoton ψ).purity - 1) ∧
    ((isProductState ψ ↔ stereoProj ψ ∈ Set.range coeComplexOnePoint) ∧
      (isProductState ψ ↔ blochBallVec ψ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) ∧
    (concurrence ψ = 1 ↔ blochBallVec ψ = 0) := by
  refine ⟨⟨duality_entanglement_from_sphere4 ⟨ψ, hψ⟩,
      norm_sq_blochBallVec_eq_one_sub_concurrence_sq hψ, blochBallVec_mem_closedBall hψ⟩,
    ?_, ⟨isProductState_iff_stereoProj_mem_complex ψ, (blochBallVec_mem_sphere_iff hψ).symm⟩,
    (blochBallVec_eq_zero_iff hψ).symm⟩
  rw [visibility_eq_matrixVisibility_rhoPhoton, predictability_eq_matrixPredictability_rhoPhoton]
  exact matrixVisibility_sq_add_matrixPredictability_sq (isDensityMatrix_rhoPhoton hψ)

/-- Explicit non-vacuity witness on $S^7$ for `stereographic_complementarity_geometry`. -/
theorem stereographic_complementarity_geometry_nonempty :
    ∃ ψ : EuclideanSpace ℂ (Fin 2 × Fin 2),
      ψ ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin 2 × Fin 2)) 1 := by
  have hv : (!₂[1, 0] : EuclideanSpace ℂ (Fin 2)) ∈
      Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 :=
    mem_sphere_zero_iff_norm.mpr (norm_of_sq_eq_one (by rw [norm_fin2_sq]; simp))
  exact ⟨tensorVec !₂[1, 0] !₂[1, 0], mem_sphere_tensorVec hv hv⟩

/-- Unified surjectivity and realizability across the complementarity tower
$S^7 \xrightarrow{\mathcal{P}} \tilde{\mathbb{H}} \xrightarrow{\mathcal{Q}} S^4 \to B^3$:
surjectivity onto $\tilde{\mathbb{H}}$, $S^4$, the Bloch ball $B^3$, and every concentric
concurrence shell $\lVert r \rVert^2 = 1 - C^2$ ($0 \le C \le 1$). -/
theorem stereographic_complementarity_realizability :
    Function.Surjective stereoProjSphere ∧
      Function.Surjective stereoSphere4 ∧
      (∀ r ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1,
        ∃ ψ ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin 2 × Fin 2)) 1, blochBallVec ψ = r) ∧
      (∀ C ∈ Set.Icc (0 : ℝ) 1, ∀ r : EuclideanSpace ℝ (Fin 3), ‖r‖ ^ 2 = 1 - C ^ 2 →
        ∃ ψ ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin 2 × Fin 2)) 1,
          blochBallVec ψ = r ∧ concurrence ψ = C) :=
  ⟨surjective_stereoProjSphere, surjective_stereoSphere4, surjective_blochBallVec,
    fun _ hC _ hr ↦ exists_state_of_blochBallVec_and_concurrence hC.1 hC.2 hr⟩

end Papers.arxiv_2106_06884

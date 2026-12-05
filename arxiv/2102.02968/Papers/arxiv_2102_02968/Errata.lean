module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hussein A. Ammar, Raviraj Adve, Shahram
   Shahbazpanahi, Gary Boudreau, Kothapalli Srinivas, "Resource Allocation and Scheduling in
   Non-coherent User-centric Cell-free MIMO", arXiv:2102.02968 (v1),
   https://arxiv.org/abs/2102.02968. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_02968.ResourceAllocation
public import Papers.arxiv_2102_02968.ChannelAndClustering

import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Joint Non-Vacuity Witness and Statement Discrepancy Counterexamples (`arXiv:2102.02968v1`)

This module provides concrete, non-degenerate finite-dimensional witnesses and formal
counterexamples for the four mathematical statement discrepancies documented in
`Papers/arxiv_2102_02968/README.md` (`## Formalization Notes`) against
`main.tex` (`arXiv:2102.02968v1`):

1. **`joint_system_nonvacuity_witness`**: an explicit `2`-RRH, `2`-user, `2`-antenna network with
   overlapping clusters (`C 0 = {0}`, `C 1 = {0, 1}`), pilot reuse (`τp = 1 < 2`), distinct
   large-scale fadings `β`, positive-definite LMMSE error covariances `Θ ≤ D`, feasible nonzero
   beamformers `w`, exact `f4Obj = f1Obj = wsrP2` attainment, and a strict one-step fixed-weight BCD
   improvement step over `w = 0`.
2. **`erratum1_printed_beamformer_counterexample`**: falsifies the missing-hat expression
   `optBeamformerPrinted` in `\eqref{eq:beamformer_opt_2}` (`main.tex:713`) using `hTrue ≠ hHat`,
   showing both `wOpt` and `wPrinted` are `(P2)`-feasible with dual-feasible, complementary-slack
   multipliers `μ = lam = 0`, while `wPrinted` differs from `wOpt`, fails KKT stationarity, and
   gives strictly lower `f4Lagrangian` and `f4Obj` values than the global maximizer `wOpt`.
3. **`erratum2_simultaneous_tightness_counterexample`**: falsifies the claim (`main.tex:715`) that
   `\eqref{eq:TotalUtilityProblem_w_indc1}` and `\eqref{eq:TotalUtilityProblem_w_powerBudget}`
   cannot be simultaneously tight so one multiplier must vanish, exhibiting a `(P2)` system whose
   unique-norm-profile global maximizer achieves equality in both constraints and has unique KKT
   multipliers `μ 0 = 1 > 0` and `lam 0 = 1 > 0`.
4. **`erratum3_dynamic_alpha_nonmonotonicity_counterexample`**: falsifies the claim
   (`main.tex:186, 890, 1033`) that Algorithm 1 guarantees non-decreasing WSR across iterations
   including dynamic `\alpha` reweighting (`\eqref{eq:weightsUpdate}`), exhibiting a KKT-optimal
   iterate `(w₁, α₀)` whose updated weights `α₁` make `w₁` infeasible and force a strict WSR drop
   for every `(α₁, p)`-feasible beamformer `w₂`.
5. **`erratum4_wmmse_complexity_bound_counterexample`**: falsifies the printed total complexity
   bound `\mathcal{O}(M^3 |\mathcal{B}|^2 + M^4 |\mathcal{B}| + |\mathcal{U}| C_{\mathrm{avg}})`
   (`main.tex:821`) for the WMMSE beamforming term `|\mathcal{U}_s|^2 M^2 + |\mathcal{U}_s| M^3`
   under `|\mathcal{U}_s| \le M |\mathcal{B}|`, exhibiting a family of `(P1)`-feasible networks
   where `|\mathcal{U}_s|^2 M^2 = M^4 |\mathcal{B}|^2` outgrows any constant multiple of the
   printed bound.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2102.02968v1`), lines
186, 713, 715, 821, 890, and 1033.
-/

public section

namespace Papers.arxiv_2102_02968

open PaperLib
open scoped InnerProductSpace Matrix ComplexOrder MatrixOrder

section Helpers

private lemma inv_diagonal_fin {M : ℕ} {d : Fin M → ℂ} (hd : ∀ i, d i ≠ 0) :
    (Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun i ↦ (d i)⁻¹) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [mul_inv_cancel₀ (hd i)]
  · simp [hij]

private lemma ofReal_sqrt_mul_ofReal_sqrt {x : ℝ} (hx : 0 ≤ x) :
    ((Real.sqrt x : ℝ) : ℂ) * ((Real.sqrt x : ℝ) : ℂ) = (x : ℂ) := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt hx]

private lemma hasFDerivAt_const_add_iff_local {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (c : ℝ) (x : E) :
    HasFDerivAt (fun z ↦ f z + c) (0 : E →L[ℝ] ℝ) x ↔ HasFDerivAt f (0 : E →L[ℝ] ℝ) x := by
  constructor
  · intro h
    have hsub := h.sub (hasFDerivAt_const c x)
    rw [sub_zero] at hsub
    convert hsub using 1
    ext y
    simp only [Pi.sub_apply, add_sub_cancel_right]
  · intro h
    exact h.add_const c

private lemma hasFDerivAt_f4Lagrangian_coord_zero_iff_eq {B U : Type*} [Fintype B] [Fintype U]
    [DecidableEq B] [DecidableEq U] {M : ℕ} (E : B → Finset U)
    (hHat : B → U → EuclideanSpace ℂ (Fin M)) (Θ : B → U → Matrix (Fin M) (Fin M) ℂ)
    (σZSq : ℝ) (δ : U → ℝ) (α : B → U → ℝ) (p : ℝ) (w : B → U → EuclideanSpace ℂ (Fin M))
    (γ : U → ℝ) (β : B → U → ℂ) (μ lam : B → ℝ)
    (hΘ : ∀ r' u', (Θ r' u').IsHermitian) {r : B} {u : U} (hu : u ∈ E r) (z : Fin M → ℂ) :
    HasFDerivAt
        (fun z' : Fin M → ℂ ↦
          f4Lagrangian E hHat Θ σZSq δ α p
            (Function.update w r (Function.update (w r) u (WithLp.toLp 2 z'))) γ β μ lam)
        (0 : (Fin M → ℂ) →L[ℝ] ℝ) z ↔
      beamformerMatrix E hHat Θ α μ lam β r u *ᵥ z =
        ((Real.sqrt (δ u * (1 + γ u)) : ℂ) * star (β r u)) • (hHat r u).ofLp := by
  let b : B → U → Fin M → ℂ := fun r' u' ↦
    ((Real.sqrt (δ u' * (1 + γ u')) : ℂ) * star (β r' u')) • (hHat r' u').ofLp
  let term : B → U → EuclideanSpace ℂ (Fin M) → ℝ := fun r' u' v ↦
    2 * RCLike.re (star v.ofLp ⬝ᵥ b r' u') -
      Matrix.hermQuadForm (beamformerMatrix E hHat Θ α μ lam β r' u') v.ofLp
  let c : ℝ := (∑ u' : U, δ u' * (Real.log (1 + γ u') - γ u')) -
    σZSq * (∑ r' : B, ∑ u' ∈ E r', ‖β r' u'‖ ^ 2) +
    p * (∑ r' : B, μ r') + (M : ℝ) * (∑ r' : B, lam r') +
    ((∑ r' ∈ Finset.univ.erase r, ∑ u' ∈ E r', term r' u' (w r' u')) +
      ∑ u' ∈ (E r).erase u, term r u' (w r u'))
  have hfn :
      (fun z' : Fin M → ℂ ↦
        f4Lagrangian E hHat Θ σZSq δ α p
          (Function.update w r (Function.update (w r) u (WithLp.toLp 2 z'))) γ β μ lam) =
        fun z' : Fin M → ℂ ↦
          (2 * RCLike.re (star z' ⬝ᵥ b r u) -
            Matrix.hermQuadForm (beamformerMatrix E hHat Θ α μ lam β r u) z') + c := by
    ext z'
    rw [f4Lagrangian_eq_const_add_sum_quad]
    have hsplit :
        ∑ r' : B, ∑ u' ∈ E r',
            term r' u' (Function.update w r (Function.update (w r) u (WithLp.toLp 2 z')) r' u') =
          (2 * RCLike.re (star z' ⬝ᵥ b r u) -
            Matrix.hermQuadForm (beamformerMatrix E hHat Θ α μ lam β r u) z') +
            ((∑ r' ∈ Finset.univ.erase r, ∑ u' ∈ E r', term r' u' (w r' u')) +
              ∑ u' ∈ (E r).erase u, term r u' (w r u')) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r), Function.update_self,
        ← Finset.add_sum_erase (E r) _ hu, Function.update_self]
      have hrest :
          ∑ r' ∈ Finset.univ.erase r, ∑ u' ∈ E r',
              term r' u'
                (Function.update w r (Function.update (w r) u (WithLp.toLp 2 z')) r' u') =
            ∑ r' ∈ Finset.univ.erase r, ∑ u' ∈ E r', term r' u' (w r' u') :=
        Finset.sum_congr rfl fun r' hr' ↦ Finset.sum_congr rfl fun u' _ ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hr')]
      have hcur :
          ∑ u' ∈ (E r).erase u, term r u' (Function.update (w r) u (WithLp.toLp 2 z') u') =
            ∑ u' ∈ (E r).erase u, term r u' (w r u') :=
        Finset.sum_congr rfl fun u' hu' ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hu')]
      rw [hrest, hcur]
      dsimp only [term]
      ring
    change _ + ∑ r' : B, ∑ u' ∈ E r',
        term r' u' (Function.update w r (Function.update (w r) u (WithLp.toLp 2 z')) r' u') =
      _ + c
    rw [hsplit]
    dsimp only [c]
    ring
  rw [hfn, hasFDerivAt_const_add_iff_local]
  have hQ := isHermitian_beamformerMatrix E hHat Θ α μ lam β r u hΘ
  constructor
  · intro h0
    have heq := h0.unique (Matrix.hasFDerivAt_two_re_dot_sub_hermQuadForm hQ (b r u) z)
    have hzero : b r u - beamformerMatrix E hHat Θ α μ lam β r u *ᵥ z = 0 :=
      (Matrix.hermQuadLinearCLM_eq_zero_iff _).1 heq.symm
    exact (sub_eq_zero.1 hzero).symm
  · intro hmul
    have hderiv := Matrix.hasFDerivAt_two_re_dot_sub_hermQuadForm hQ (b r u) z
    have h0 : Matrix.hermQuadLinearCLM (0 : Fin M → ℂ) = (0 : (Fin M → ℂ) →L[ℝ] ℝ) := by
      ext h
      simp only [Matrix.hermQuadLinearCLM_apply, dotProduct_zero, map_zero, mul_zero, zero_apply]
    rwa [hmul, sub_self, h0] at hderiv

private lemma inner_fin2 (a b : EuclideanSpace ℂ (Fin 2)) :
    ⟪a, b⟫_ℂ = star (a 0) * b 0 + star (a 1) * b 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp only [Pi.star_apply]
  ring

private lemma inner_fin1 (a b : EuclideanSpace ℂ (Fin 1)) :
    ⟪a, b⟫_ℂ = star (a 0) * b 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_one]
  simp only [Pi.star_apply]
  ring

private lemma norm_sq_fin2 (a : EuclideanSpace ℂ (Fin 2)) :
    ‖a‖ ^ 2 = ‖a 0‖ ^ 2 + ‖a 1‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]

private lemma norm_sq_fin1 (a : EuclideanSpace ℂ (Fin 1)) :
    ‖a‖ ^ 2 = ‖a 0‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]

private lemma log_one_add_two_mul_le {x : ℝ} (hx : 0 ≤ x) :
    Real.log (1 + 2 * x) ≤ Real.log 2 + (x - 1 / 2) := by
  have h1 : 0 < 1 + 2 * x := by linarith
  have h2 : (0 : ℝ) < 2 := by norm_num
  have hdiv : 0 < (1 + 2 * x) / 2 := div_pos h1 h2
  have hlog := Real.log_le_sub_one_of_pos hdiv
  rw [Real.log_div h1.ne' h2.ne'] at hlog
  linarith

private lemma log_one_add_two_mul_lt {x : ℝ} (hx : 0 ≤ x) (hne : x ≠ 1 / 2) :
    Real.log (1 + 2 * x) < Real.log 2 + (x - 1 / 2) := by
  have h1 : 0 < 1 + 2 * x := by linarith
  have h2 : (0 : ℝ) < 2 := by norm_num
  have hdiv : 0 < (1 + 2 * x) / 2 := div_pos h1 h2
  have hne1 : (1 + 2 * x) / 2 ≠ 1 := fun h ↦ hne (by linarith)
  have hlog := Real.log_lt_sub_one_of_pos hdiv hne1
  rw [Real.log_div h1.ne' h2.ne'] at hlog
  linarith

private lemma hermQuadForm_largeScaleMat {M : ℕ} (c : ℝ) (v : EuclideanSpace ℂ (Fin M)) :
    Matrix.hermQuadForm (largeScaleMat M c) v.ofLp = c * ‖v‖ ^ 2 := by
  rw [largeScaleMat_eq_smul_one, Matrix.hermQuadForm_def, Matrix.smul_mulVec, dotProduct_smul,
    smul_eq_mul, RCLike.re_to_complex, Complex.re_ofReal_mul]
  change c * Matrix.hermQuadForm (1 : Matrix (Fin M) (Fin M) ℂ) v.ofLp = c * ‖v‖ ^ 2
  rw [Matrix.hermQuadForm_one, ← EuclideanSpace.norm_sq_eq]

end Helpers

section JointWitness

/-- Concrete `2`-RRH, `2`-user, `2`-antenna joint intended-domain non-vacuity witness with
overlapping serving clusters, pilot contamination (`τp = 1 < 2`), distinct large-scale fadings `β`,
positive-definite LMMSE estimation error covariances `Θ ≤ D`, feasible nonzero beamformers `w`,
exact `f4Obj = f1Obj = wsrP2` attainment, and a strict one-step fixed-weight BCD improvement step
over `w = 0`. -/
theorem joint_system_nonvacuity_witness :
    let ψ : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1
    let L : ℝ → ℝ := fun t ↦ t⁻¹
    let d : Fin 2 → Fin 2 → ℝ := ![![1, 1 / 2], ![2, 1 / 3]]
    let ρ : ℝ := 1
    let β : Fin 2 → Fin 2 → ℝ := fun r u ↦ ψ r u * L (d r u)
    let C := servingCluster ψ L d ρ
    let E := servedUsers C
    let pilotOf : Fin 2 → Fin 1 := fun _ ↦ 0
    let pPilot : ℝ := 1
    let σZSq : ℝ := 1
    let p : ℝ := 2
    let δ : Fin 2 → ℝ := ![1, 2]
    let α : Fin 2 → Fin 2 → ℝ := ![![1, 2], ![1, 1]]
    let D : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun r u ↦ largeScaleMat 2 (β r u)
    let Ψ := lmmseEstCov D (coPilotUsers pilotOf) pPilot σZSq
    let Θ := lmmseErrCov D (coPilotUsers pilotOf) pPilot σZSq
    let hHat : Fin 2 → Fin 2 → EuclideanSpace ℂ (Fin 2) :=
      ![![WithLp.toLp 2 ![4, 0], WithLp.toLp 2 ![0, 4]],
        ![WithLp.toLp 2 ![4, 0], WithLp.toLp 2 ![0, 4]]]
    let w : Fin 2 → Fin 2 → EuclideanSpace ℂ (Fin 2) :=
      ![![WithLp.toLp 2 ![1 / 4, 0], WithLp.toLp 2 ![0, 1 / 4]],
        ![0, WithLp.toLp 2 ![0, 1 / 4]]]
    let γ := sinrP2 C E hHat Θ σZSq w
    let optB := optBeta E hHat Θ σZSq δ w γ
    let wNext := optBeamformer E hHat Θ δ α (fun _ ↦ 0) (fun _ ↦ 0) γ optB
    (∀ u, (C u).Nonempty) ∧
      (∀ r u, u ∈ E r ↔ r ∈ C u) ∧
      (∀ r u r' u', (r, u) ≠ (r', u') → β r u ≠ β r' u') ∧
      (∀ r u, (Θ r u).PosDef ∧ Θ r u ≤ D r u) ∧
      (∀ r u, (Ψ r u).PosSemidef ∧ Ψ r u ≤ D r u) ∧
      IsFeasibleP2 E α p w ∧
      (∀ u, 0 < sigPower C hHat w u) ∧
      0 < wsrP2 C E hHat Θ σZSq δ w ∧
      f4Obj E hHat Θ σZSq δ w γ optB = f1Obj C E hHat Θ σZSq δ w γ ∧
      f1Obj C E hHat Θ σZSq δ w γ = wsrP2 C E hHat Θ σZSq δ w ∧
      IsBCDFixedWeightStep C E hHat Θ σZSq δ α p w wNext ∧
      wsrP2 C E hHat Θ σZSq δ 0 < wsrP2 C E hHat Θ σZSq δ w ∧
      wsrP2 C E hHat Θ σZSq δ w < wsrP2 C E hHat Θ σZSq δ wNext := by
  intro ψ L d ρ β C E pilotOf pPilot σZSq p δ α D Ψ Θ hHat w γ optB wNext
  have hβ_pos : ∀ r u, 0 < β r u := fun r u ↦ by
    fin_cases r <;> fin_cases u <;> dsimp only <;> simp [β, ψ, L, d]
  have hβ_nn : ∀ r u, 0 ≤ β r u := fun r u ↦ (hβ_pos r u).le
  have hβ_dist : ∀ r u r' u', (r, u) ≠ (r', u') → β r u ≠ β r' u' := by
    intro r u r' u' hne
    fin_cases r <;> fin_cases u <;> fin_cases r' <;> fin_cases u' <;>
      dsimp only at * <;> simp_all [β, ψ, L, d] <;> norm_num
  have hC_ne : ∀ u, (C u).Nonempty := fun u ↦ servingCluster_nonempty ψ L d ρ u
  have hCE : ∀ r u, u ∈ E r ↔ r ∈ C u := fun r u ↦ mem_servedUsers_iff C r u
  have hC0 : C 0 = {0} := by
    dsimp only [C]
    rw [servingCluster_def]
    have hstrong : (Finset.univ.filter fun r : Fin 2 ↦ ρ ≤ ψ r 0 * L (d r 0)).Nonempty := by
      refine ⟨0, Finset.mem_filter.2 ⟨Finset.mem_univ 0, ?_⟩⟩
      simp [ρ, ψ, L, d]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hstrong h)]
    ext r
    fin_cases r <;> dsimp only <;> simp [ρ, ψ, L, d]; norm_num
  have hC1 : C 1 = Finset.univ := by
    dsimp only [C]
    rw [servingCluster_def]
    have hstrong : (Finset.univ.filter fun r : Fin 2 ↦ ρ ≤ ψ r 1 * L (d r 1)).Nonempty := by
      refine ⟨0, Finset.mem_filter.2 ⟨Finset.mem_univ 0, ?_⟩⟩
      simp [ρ, ψ, L, d]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hstrong h)]
    ext r
    fin_cases r <;> dsimp only <;> simp [ρ, ψ, L, d]
  have hE0 : E 0 = Finset.univ := by
    ext u
    rw [hCE]
    fin_cases u <;> dsimp only <;> simp [hC0, hC1]
  have hE1 : E 1 = {1} := by
    ext u
    rw [hCE]
    fin_cases u <;> dsimp only <;> simp [hC0, hC1]
  have hp_pos : (0 : ℝ) < pPilot := by norm_num
  have hσ_pos : (0 : ℝ) < σZSq := by norm_num
  have hΘ_prop : ∀ r u, (Θ r u).PosDef ∧ Θ r u ≤ D r u := fun r u ↦
    ⟨posDef_lmmseErrCov_largeScale 2 β (coPilotUsers pilotOf) hp_pos hσ_pos r u
        (self_mem_coPilotUsers pilotOf u) (hβ_nn r) (hβ_pos r u),
      lmmseErrCov_le_largeScaleMat 2 β (coPilotUsers pilotOf) hp_pos hσ_pos r u (hβ_nn r)⟩
  have hΨ_prop : ∀ r u, (Ψ r u).PosSemidef ∧ Ψ r u ≤ D r u := fun r u ↦
    ⟨posSemidef_lmmseEstCov_largeScale 2 β (coPilotUsers pilotOf) hp_pos hσ_pos r u (hβ_nn r),
      lmmseEstCov_le_largeScaleMat 2 β (coPilotUsers pilotOf) hp_pos hσ_pos r u
        (self_mem_coPilotUsers pilotOf u) (hβ_nn r)⟩
  have hΘ_psd : ∀ r u, (Θ r u).PosSemidef := fun r u ↦ (hΘ_prop r u).1.posSemidef
  have hΘ_val : ∀ r u, Θ r u = largeScaleMat 2
      (β r u - β r u ^ 2 / ((∑ u' ∈ coPilotUsers pilotOf u, β r u') + σZSq / pPilot)) :=
    fun r u ↦ lmmseErrCov_largeScale 2 β (coPilotUsers pilotOf) hp_pos hσ_pos r u (hβ_nn r)
  have hco : ∀ u : Fin 2, coPilotUsers pilotOf u = Finset.univ := fun u ↦ by
    ext u'
    simp [mem_coPilotUsers_iff, pilotOf]
  have hΘ00 : Θ 0 0 = largeScaleMat 2 (3 / 4) := by
    rw [hΘ_val 0 0, hco 0, Fin.sum_univ_two]
    simp [β, ψ, L, d, σZSq, pPilot]; norm_num
  have hΘ01 : Θ 0 1 = largeScaleMat 2 1 := by
    rw [hΘ_val 0 1, hco 1, Fin.sum_univ_two]
    simp [β, ψ, L, d, σZSq, pPilot]; norm_num
  have hΘ10 : Θ 1 0 = largeScaleMat 2 (4 / 9) := by
    rw [hΘ_val 1 0, hco 0, Fin.sum_univ_two]
    simp [β, ψ, L, d, σZSq, pPilot]; norm_num
  have hΘ11 : Θ 1 1 = largeScaleMat 2 1 := by
    rw [hΘ_val 1 1, hco 1, Fin.sum_univ_two]
    simp [β, ψ, L, d, σZSq, pPilot]; norm_num
  have hwnorm00 : ‖w 0 0‖ ^ 2 = 1 / 16 := by
    rw [norm_sq_fin2]; simp [w]; norm_num
  have hwnorm01 : ‖w 0 1‖ ^ 2 = 1 / 16 := by
    rw [norm_sq_fin2]; simp [w]; norm_num
  have hwnorm11 : ‖w 1 1‖ ^ 2 = 1 / 16 := by
    rw [norm_sq_fin2]; simp [w]; norm_num
  have hw_feas : IsFeasibleP2 E α p w := by
    rw [isFeasibleP2_iff]
    refine ⟨?_, ?_⟩ <;> rw [Fin.forall_fin_two]
    · constructor
      · rw [hE0, Fin.sum_univ_two, hwnorm00, hwnorm01]
        simp only [α, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
      · rw [hE1, Finset.sum_singleton, hwnorm11]
        simp only [α, Matrix.cons_val_one]; norm_num
    · constructor
      · rw [hE0, Fin.sum_univ_two, hwnorm00, hwnorm01]; norm_num [p]
      · rw [hE1, Finset.sum_singleton, hwnorm11]; norm_num [p]
  have hw_hq : ∀ r u (v : EuclideanSpace ℂ (Fin 2)),
      Matrix.hermQuadForm (Θ r u) v.ofLp =
        (if r = 0 then (if u = 0 then 3 / 4 else 1) else (if u = 0 then 4 / 9 else 1)) *
          ‖v‖ ^ 2 := by
    intro r u v
    revert r u
    rw [Fin.forall_fin_two]
    constructor <;> rw [Fin.forall_fin_two] <;> constructor
    · rw [hΘ00, hermQuadForm_largeScaleMat]; simp
    · rw [hΘ01, hermQuadForm_largeScaleMat]; simp
    · rw [hΘ10, hermQuadForm_largeScaleMat]; simp
    · rw [hΘ11, hermQuadForm_largeScaleMat]; simp
  have hsig_w0 : sigPower C hHat w 0 = 1 := by
    rw [sigPower_def, hC0, Finset.sum_singleton, inner_fin2]
    simp [hHat, w]
  have hsig_w1 : sigPower C hHat w 1 = 2 := by
    rw [sigPower_def, hC1, Fin.sum_univ_two, inner_fin2, inner_fin2]
    simp [hHat, w]; norm_num
  have hsig_pos : ∀ u, 0 < sigPower C hHat w u := by
    rw [Fin.forall_fin_two]
    exact ⟨by rw [hsig_w0]; norm_num, by rw [hsig_w1]; norm_num⟩
  have hdenB_w0 : denomB E hHat Θ σZSq w 0 = 323 / 288 := by
    rw [denomB_def]
    simp_rw [Fin.sum_univ_two, hE0, hE1]
    rw [show (Finset.univ : Finset (Fin 2)).erase 0 = {1} by decide,
      show ({1} : Finset (Fin 2)).erase 0 = {1} by decide,
      Finset.sum_singleton, Finset.sum_singleton, Fin.sum_univ_two, Finset.sum_singleton,
      hw_hq, hw_hq, hw_hq, hwnorm00, hwnorm01, hwnorm11, inner_fin2, inner_fin2]
    simp [hHat, w, σZSq]; norm_num
  have hdenB_w1 : denomB E hHat Θ σZSq w 1 = 19 / 16 := by
    rw [denomB_def]
    simp_rw [Fin.sum_univ_two, hE0, hE1]
    rw [show (Finset.univ : Finset (Fin 2)).erase 1 = {0} by decide,
      show ({1} : Finset (Fin 2)).erase 1 = ∅ by decide,
      Finset.sum_singleton, Finset.sum_empty, add_zero, Fin.sum_univ_two, Finset.sum_singleton,
      hw_hq, hw_hq, hw_hq, hwnorm00, hwnorm01, hwnorm11, inner_fin2]
    simp [hHat, w, σZSq]; norm_num
  have hγ0 : γ 0 = 288 / 323 := by
    dsimp only [γ]; rw [sinrP2_def, hsig_w0, hdenB_w0]; norm_num
  have hγ1 : γ 1 = 32 / 19 := by
    dsimp only [γ]; rw [sinrP2_def, hsig_w1, hdenB_w1]; norm_num
  have htd0 : totalDenom E hHat Θ σZSq w 0 = 611 / 288 := by
    rw [← sigPower_add_denomB_eq_totalDenom C E hCE, hsig_w0, hdenB_w0]; norm_num
  have htd1 : totalDenom E hHat Θ σZSq w 1 = 51 / 16 := by
    rw [← sigPower_add_denomB_eq_totalDenom C E hCE, hsig_w1, hdenB_w1]; norm_num
  have hδ_pos : ∀ u, 0 < δ u := fun u ↦ by fin_cases u <;> simp [δ]
  have hδ_nn : ∀ u, 0 ≤ δ u := fun u ↦ (hδ_pos u).le
  have hwsr_pos : 0 < wsrP2 C E hHat Θ σZSq δ w := by
    rw [wsrP2_def, Fin.sum_univ_two]
    have h0 : 0 < δ 0 * Real.log (1 + sinrP2 C E hHat Θ σZSq w 0) :=
      mul_pos (hδ_pos 0) (Real.log_pos (by change 1 < 1 + γ 0; rw [hγ0]; norm_num))
    have h1 : 0 < δ 1 * Real.log (1 + sinrP2 C E hHat Θ σZSq w 1) :=
      mul_pos (hδ_pos 1) (Real.log_pos (by change 1 < 1 + γ 1; rw [hγ1]; norm_num))
    linarith
  have hf1_eq_wsr : f1Obj C E hHat Θ σZSq δ w γ = wsrP2 C E hHat Θ σZSq δ w :=
    f1Obj_sinrP2 C E hCE hHat Θ hΘ_psd hσ_pos δ w
  have hf4_eq_f1 : f4Obj E hHat Θ σZSq δ w γ optB = f1Obj C E hHat Θ σZSq δ w γ := by
    refine f4Obj_optBeta C E hCE hHat Θ hΘ_psd hσ_pos hδ_nn w fun u ↦ ?_
    have hnn := sinrP2_nonneg C E hHat Θ hΘ_psd hσ_pos w u
    linarith
  have hwsr_zero : wsrP2 C E hHat Θ σZSq δ 0 = 0 := by
    rw [wsrP2_def]
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    have hs0 : sinrP2 C E hHat Θ σZSq 0 u = 0 := by
      rw [sinrP2_def, sigPower_def]; simp [inner_zero_right]
    rw [hs0, add_zero, Real.log_one, mul_zero]
  have hβnorm00 : ‖optB 0 0‖ ^ 2 = 82944 / 197353 := by
    dsimp only [optB]
    rw [optBeta_def, htd0]
    have hin : ⟪w 0 0, hHat 0 0⟫_ℂ = 1 := by rw [inner_fin2]; simp [w, hHat]
    have hnn : 0 ≤ δ 0 * (1 + γ 0) := by rw [hγ0]; simp [δ]; norm_num
    rw [hin, mul_one, norm_div, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (by norm_num),
      div_pow, Real.sq_sqrt hnn, hγ0]
    simp [δ]; norm_num
  have hβnorm01 : ‖optB 0 1‖ ^ 2 = 512 / 969 := by
    dsimp only [optB]
    rw [optBeta_def, htd1]
    have hin : ⟪w 0 1, hHat 0 1⟫_ℂ = 1 := by rw [inner_fin2]; simp [w, hHat]
    have hnn : 0 ≤ δ 1 * (1 + γ 1) := by rw [hγ1]; simp [δ]; norm_num
    rw [hin, mul_one, norm_div, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (by norm_num),
      div_pow, Real.sq_sqrt hnn, hγ1]
    simp [δ]; norm_num
  have hβnorm11 : ‖optB 1 1‖ ^ 2 = 512 / 969 := by
    dsimp only [optB]
    rw [optBeta_def, htd1]
    have hin : ⟪w 1 1, hHat 1 1⟫_ℂ = 1 := by rw [inner_fin2]; simp [w, hHat]
    have hnn : 0 ≤ δ 1 * (1 + γ 1) := by rw [hγ1]; simp [δ]; norm_num
    rw [hin, mul_one, norm_div, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (by norm_num),
      div_pow, Real.sq_sqrt hnn, hγ1]
    simp [δ]; norm_num
  have hQ00 : ∀ u : Fin 2, beamformerMatrix E hHat Θ α (fun _ ↦ 0) (fun _ ↦ 0) optB 0 u =
      Matrix.diagonal ![((1389312 / 197353 + 1024 / 969 : ℝ) : ℂ),
        ((62208 / 197353 + 17408 / 969 : ℝ) : ℂ)] := by
    intro u
    rw [beamformerMatrix_def, zero_mul, add_zero, Complex.ofReal_zero, zero_smul, add_zero,
      Fin.sum_univ_two, hE0, hE1, Fin.sum_univ_two, Finset.sum_singleton]
    simp_rw [← Complex.ofReal_pow]
    rw [hβnorm00, hβnorm01, hβnorm11, hΘ00, hΘ01]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply]
    fin_cases i <;> fin_cases j <;> simp [hHat] <;> norm_num
  have hQ11 : beamformerMatrix E hHat Θ α (fun _ ↦ 0) (fun _ ↦ 0) optB 1 1 =
      Matrix.diagonal ![((1363968 / 197353 + 1024 / 969 : ℝ) : ℂ),
        ((36864 / 197353 + 17408 / 969 : ℝ) : ℂ)] := by
    rw [beamformerMatrix_def, zero_mul, add_zero, Complex.ofReal_zero, zero_smul, add_zero,
      Fin.sum_univ_two, hE0, hE1, Fin.sum_univ_two, Finset.sum_singleton]
    simp_rw [← Complex.ofReal_pow]
    rw [hβnorm00, hβnorm01, hβnorm11, hΘ10, hΘ11]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply]
    fin_cases i <;> fin_cases j <;> simp [hHat] <;> norm_num
  have hQ_pd : ∀ r : Fin 2, ∀ u ∈ E r,
      (beamformerMatrix E hHat Θ α (fun _ ↦ 0) (fun _ ↦ 0) optB r u).PosDef := by
    rw [Fin.forall_fin_two]
    constructor
    · intro u _
      rw [hQ00 u]
      refine Matrix.PosDef.diagonal fun i ↦ ?_
      fin_cases i <;> exact Complex.zero_lt_real.mpr (by norm_num)
    · intro u hu
      rw [hE1, Finset.mem_singleton] at hu
      subst hu
      rw [hQ11]
      refine Matrix.PosDef.diagonal fun i ↦ ?_
      fin_cases i <;> exact Complex.zero_lt_real.mpr (by norm_num)
  let x00 : ℝ := (1152 / 323) / (1389312 / 197353 + 1024 / 969)
  let x01 : ℝ := (128 / 19) / (62208 / 197353 + 17408 / 969)
  let x11 : ℝ := (128 / 19) / (36864 / 197353 + 17408 / 969)
  have hwNext00 : wNext 0 0 = WithLp.toLp 2 ![(x00 : ℂ), 0] := by
    dsimp only [wNext]
    rw [optBeamformer_def, hQ00 0, inv_diagonal_fin (fun i ↦ by
      fin_cases i <;> exact Complex.ofReal_ne_zero.mpr (by norm_num))]
    dsimp only [optB]
    rw [optBeta_def, htd0]
    have hin : ⟪w 0 0, hHat 0 0⟫_ℂ = 1 := by rw [inner_fin2]; simp [w, hHat]
    have hnn : 0 ≤ δ 0 * (1 + γ 0) := by rw [hγ0]; simp [δ]; norm_num
    rw [hin, mul_one, star_div₀, Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal,
      ← mul_div_assoc, ofReal_sqrt_mul_ofReal_sqrt hnn, hγ0]
    ext i
    fin_cases i <;> simp [hHat, δ, x00, Matrix.mulVec_diagonal]; norm_num
  have hwNext01 : wNext 0 1 = WithLp.toLp 2 ![0, (x01 : ℂ)] := by
    dsimp only [wNext]
    rw [optBeamformer_def, hQ00 1, inv_diagonal_fin (fun i ↦ by
      fin_cases i <;> exact Complex.ofReal_ne_zero.mpr (by norm_num))]
    dsimp only [optB]
    rw [optBeta_def, htd1]
    have hin : ⟪w 0 1, hHat 0 1⟫_ℂ = 1 := by rw [inner_fin2]; simp [w, hHat]
    have hnn : 0 ≤ δ 1 * (1 + γ 1) := by rw [hγ1]; simp [δ]; norm_num
    rw [hin, mul_one, star_div₀, Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal,
      ← mul_div_assoc, ofReal_sqrt_mul_ofReal_sqrt hnn, hγ1]
    ext i
    fin_cases i <;> simp [hHat, δ, x01, Matrix.mulVec_diagonal]; norm_num
  have hwNext11 : wNext 1 1 = WithLp.toLp 2 ![0, (x11 : ℂ)] := by
    dsimp only [wNext]
    rw [optBeamformer_def, hQ11, inv_diagonal_fin (fun i ↦ by
      fin_cases i <;> exact Complex.ofReal_ne_zero.mpr (by norm_num))]
    dsimp only [optB]
    rw [optBeta_def, htd1]
    have hin : ⟪w 1 1, hHat 1 1⟫_ℂ = 1 := by rw [inner_fin2]; simp [w, hHat]
    have hnn : 0 ≤ δ 1 * (1 + γ 1) := by rw [hγ1]; simp [δ]; norm_num
    rw [hin, mul_one, star_div₀, Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal,
      ← mul_div_assoc, ofReal_sqrt_mul_ofReal_sqrt hnn, hγ1]
    ext i
    fin_cases i <;> simp [hHat, δ, x11, Matrix.mulVec_diagonal]; norm_num
  have hwn_norm00 : ‖wNext 0 0‖ ^ 2 = x00 ^ 2 := by
    rw [hwNext00, norm_sq_fin2]; simp [Complex.norm_real, sq_abs]
  have hwn_norm01 : ‖wNext 0 1‖ ^ 2 = x01 ^ 2 := by
    rw [hwNext01, norm_sq_fin2]; simp [Complex.norm_real, sq_abs]
  have hwn_norm11 : ‖wNext 1 1‖ ^ 2 = x11 ^ 2 := by
    rw [hwNext11, norm_sq_fin2]; simp [Complex.norm_real, sq_abs]
  have hwNext_feas : IsFeasibleP2 E α p wNext := by
    rw [isFeasibleP2_iff]
    refine ⟨?_, ?_⟩ <;> rw [Fin.forall_fin_two]
    · constructor
      · rw [hE0, Fin.sum_univ_two, hwn_norm00, hwn_norm01]
        simp only [α, Matrix.cons_val_zero, Matrix.cons_val_one]
        norm_num [x00, x01]
      · rw [hE1, Finset.sum_singleton, hwn_norm11]
        simp only [α, Matrix.cons_val_one]
        norm_num [x11]
    · constructor
      · rw [hE0, Fin.sum_univ_two, hwn_norm00, hwn_norm01]
        norm_num [p, x00, x01]
      · rw [hE1, Finset.sum_singleton, hwn_norm11]
        norm_num [p, x11]
  have hbcd : IsBCDFixedWeightStep C E hHat Θ σZSq δ α p w wNext :=
    isBCDFixedWeightStep_of_kkt_optBeamformer C E hHat Θ σZSq δ α p w wNext
      (fun _ ↦ 0) (fun _ ↦ 0) hwNext_feas (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
      (fun _ ↦ zero_mul _) (fun _ ↦ zero_mul _) hQ_pd (fun _ _ _ ↦ rfl)
  have hsig_wn0 : sigPower C hHat wNext 0 = 16 * x00 ^ 2 := by
    rw [sigPower_def, hC0, Finset.sum_singleton, inner_fin2, hwNext00]
    simp only [hHat, Matrix.cons_val_zero, WithLp.ofLp_toLp, Complex.star_def]
    norm_num [Complex.norm_real]
  have hsig_wn1 : sigPower C hHat wNext 1 = 16 * x01 ^ 2 + 16 * x11 ^ 2 := by
    rw [sigPower_def, hC1, Fin.sum_univ_two, inner_fin2, inner_fin2, hwNext01, hwNext11]
    simp only [hHat, Matrix.cons_val_zero, Matrix.cons_val_one, WithLp.ofLp_toLp, Complex.star_def]
    norm_num [Complex.norm_real]
  have hdenB_wn0 : denomB E hHat Θ σZSq wNext 0 =
      3 / 4 * x00 ^ 2 + 3 / 4 * x01 ^ 2 + 4 / 9 * x11 ^ 2 + 1 := by
    rw [denomB_def]
    simp_rw [Fin.sum_univ_two, hE0, hE1]
    rw [show (Finset.univ : Finset (Fin 2)).erase 0 = {1} by decide,
      show ({1} : Finset (Fin 2)).erase 0 = {1} by decide,
      Finset.sum_singleton, Finset.sum_singleton, Fin.sum_univ_two, Finset.sum_singleton,
      hw_hq, hw_hq, hw_hq, hwn_norm00, hwn_norm01, hwn_norm11, inner_fin2, inner_fin2,
      hwNext01, hwNext11]
    simp [hHat, σZSq]
  have hdenB_wn1 : denomB E hHat Θ σZSq wNext 1 = x00 ^ 2 + x01 ^ 2 + x11 ^ 2 + 1 := by
    rw [denomB_def]
    simp_rw [Fin.sum_univ_two, hE0, hE1]
    rw [show (Finset.univ : Finset (Fin 2)).erase 1 = {0} by decide,
      show ({1} : Finset (Fin 2)).erase 1 = ∅ by decide,
      Finset.sum_singleton, Finset.sum_empty, add_zero, Fin.sum_univ_two, Finset.sum_singleton,
      hw_hq, hw_hq, hw_hq, hwn_norm00, hwn_norm01, hwn_norm11, inner_fin2, hwNext00]
    simp [hHat, σZSq]
  have hsinr_lt0 : sinrP2 C E hHat Θ σZSq w 0 < sinrP2 C E hHat Θ σZSq wNext 0 := by
    change γ 0 < sinrP2 C E hHat Θ σZSq wNext 0
    rw [hγ0, sinrP2_def, hsig_wn0, hdenB_wn0]
    norm_num [x00, x01, x11]
  have hsinr_lt1 : sinrP2 C E hHat Θ σZSq w 1 < sinrP2 C E hHat Θ σZSq wNext 1 := by
    change γ 1 < sinrP2 C E hHat Θ σZSq wNext 1
    rw [hγ1, sinrP2_def, hsig_wn1, hdenB_wn1]
    norm_num [x00, x01, x11]
  have hwsr_lt : wsrP2 C E hHat Θ σZSq δ w < wsrP2 C E hHat Θ σZSq δ wNext := by
    rw [wsrP2_def, wsrP2_def, Fin.sum_univ_two, Fin.sum_univ_two]
    have h0nn : 0 ≤ sinrP2 C E hHat Θ σZSq w 0 := sinrP2_nonneg C E hHat Θ hΘ_psd hσ_pos w 0
    have h1nn : 0 ≤ sinrP2 C E hHat Θ σZSq w 1 := sinrP2_nonneg C E hHat Θ hΘ_psd hσ_pos w 1
    have hl0 : δ 0 * Real.log (1 + sinrP2 C E hHat Θ σZSq w 0) <
        δ 0 * Real.log (1 + sinrP2 C E hHat Θ σZSq wNext 0) :=
      mul_lt_mul_of_pos_left (Real.log_lt_log (by linarith) (by linarith)) (hδ_pos 0)
    have hl1 : δ 1 * Real.log (1 + sinrP2 C E hHat Θ σZSq w 1) <
        δ 1 * Real.log (1 + sinrP2 C E hHat Θ σZSq wNext 1) :=
      mul_lt_mul_of_pos_left (Real.log_lt_log (by linarith) (by linarith)) (hδ_pos 1)
    linarith
  exact ⟨hC_ne, hCE, hβ_dist, hΘ_prop, hΨ_prop, hw_feas, hsig_pos, hwsr_pos, hf4_eq_f1,
    hf1_eq_wsr, hbcd, hwsr_zero.symm ▸ hwsr_pos, hwsr_lt⟩

end JointWitness

section ErrataCounterexamples

/-- Counterexample to the printed missing-hat beamformer expression `\eqref{eq:beamformer_opt_2}`:
using the true channel `hTrue` instead of the channel estimate `hHat` in `optBeamformerPrinted`
yields a `(P2)`-feasible beamformer `wPrinted ≠ wOpt` that fails KKT stationarity and gives
strictly smaller `f4Lagrangian` and `f4Obj` values than the globally optimal KKT solution `wOpt`
with dual-feasible, complementary-slack multipliers `μ = lam = 0`. -/
theorem erratum1_printed_beamformer_counterexample :
    let C : Fin 1 → Finset (Fin 1) := fun _ ↦ {0}
    let E : Fin 1 → Finset (Fin 1) := servedUsers C
    let p : ℝ := 2
    let σZSq : ℝ := 1
    let δ : Fin 1 → ℝ := fun _ ↦ 1
    let α : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1
    let μ : Fin 1 → ℝ := fun _ ↦ 0
    let lam : Fin 1 → ℝ := fun _ ↦ 0
    let Θ : Fin 1 → Fin 1 → Matrix (Fin 2) (Fin 2) ℂ := fun _ _ ↦ 1
    let hHat : Fin 1 → Fin 1 → EuclideanSpace ℂ (Fin 2) := fun _ _ ↦ WithLp.toLp 2 ![1, 0]
    let hTrue : Fin 1 → Fin 1 → EuclideanSpace ℂ (Fin 2) := fun _ _ ↦ WithLp.toLp 2 ![0, 1]
    let γ : Fin 1 → ℝ := fun _ ↦ 1
    let β : Fin 1 → Fin 1 → ℂ := fun _ _ ↦ 1
    let wOpt := optBeamformer E hHat Θ δ α μ lam γ β
    let wPrinted := optBeamformerPrinted E hHat hTrue Θ δ α μ lam γ β
    (∀ r u, (Θ r u).PosDef) ∧
      hTrue - hHat ≠ 0 ∧
      wPrinted ≠ wOpt ∧
      (IsFeasibleP2 E α p wOpt ∧ IsFeasibleP2 E α p wPrinted) ∧
      (∀ r, 0 ≤ μ r ∧ 0 ≤ lam r) ∧
      (∀ r, μ r * ((∑ u ∈ E r, ‖wOpt r u‖ ^ 2) - p) = 0 ∧
        lam r * ((∑ u ∈ E r, α r u * ‖wOpt r u‖ ^ 2) - (2 : ℝ)) = 0) ∧
      HasFDerivAt
        (fun z : Fin 2 → ℂ ↦
          f4Lagrangian E hHat Θ σZSq δ α p
            (Function.update wOpt 0 (Function.update (wOpt 0) 0 (WithLp.toLp 2 z))) γ β μ lam)
        (0 : (Fin 2 → ℂ) →L[ℝ] ℝ) (wOpt 0 0).ofLp ∧
      ¬ HasFDerivAt
        (fun z : Fin 2 → ℂ ↦
          f4Lagrangian E hHat Θ σZSq δ α p
            (Function.update wPrinted 0 (Function.update (wPrinted 0) 0 (WithLp.toLp 2 z)))
            γ β μ lam)
        (0 : (Fin 2 → ℂ) →L[ℝ] ℝ) (wPrinted 0 0).ofLp ∧
      (∀ w', f4Lagrangian E hHat Θ σZSq δ α p w' γ β μ lam ≤
        f4Lagrangian E hHat Θ σZSq δ α p wOpt γ β μ lam) ∧
      (∀ w', IsFeasibleP2 E α p w' →
        f4Obj E hHat Θ σZSq δ w' γ β ≤ f4Obj E hHat Θ σZSq δ wOpt γ β) ∧
      f4Lagrangian E hHat Θ σZSq δ α p wPrinted γ β μ lam <
        f4Lagrangian E hHat Θ σZSq δ α p wOpt γ β μ lam ∧
      f4Obj E hHat Θ σZSq δ wPrinted γ β < f4Obj E hHat Θ σZSq δ wOpt γ β := by
  intro C E p σZSq δ α μ lam Θ hHat hTrue γ β wOpt wPrinted
  have hΘ_pd : ∀ r u, (Θ r u).PosDef := fun _ _ ↦ Matrix.PosDef.one
  have hE0 : E 0 = {0} := by
    ext u
    rw [mem_servedUsers_iff, Fin.eq_zero u]
  have he_ne : hTrue - hHat ≠ 0 := by
    intro h0
    have h00 := congrArg (fun f ↦ (f 0 0) 0) h0
    simp [hTrue, hHat] at h00
  have hQ : beamformerMatrix E hHat Θ α μ lam β 0 0 =
      Matrix.diagonal ![(2 : ℂ), (1 : ℂ)] := by
    rw [beamformerMatrix_def, Fin.sum_univ_one, hE0, Finset.sum_singleton]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.vecMulVec_apply]
    fin_cases i <;> fin_cases j <;> simp [hHat, Θ, β, μ, lam, α]; norm_num
  have hQ_pd : ∀ r : Fin 1, ∀ u ∈ E r, (beamformerMatrix E hHat Θ α μ lam β r u).PosDef := by
    intro r u _
    rw [Fin.eq_zero r, Fin.eq_zero u, hQ]
    refine Matrix.PosDef.diagonal fun i ↦ ?_
    fin_cases i <;> exact Complex.zero_lt_real.mpr (by norm_num)
  have hQinv : (beamformerMatrix E hHat Θ α μ lam β 0 0)⁻¹ =
      Matrix.diagonal ![(2 : ℂ)⁻¹, (1 : ℂ)⁻¹] := by
    rw [hQ, inv_diagonal_fin (fun i ↦ by fin_cases i <;> norm_num)]
    congr 1; ext i; fin_cases i <;> rfl
  have hwOpt00 : wOpt 0 0 = WithLp.toLp 2 ![((Real.sqrt 2 / 2 : ℝ) : ℂ), 0] := by
    dsimp only [wOpt]
    rw [optBeamformer_def, hQinv]
    ext i
    fin_cases i <;>
      simp [hHat, δ, γ, β, Matrix.mulVec_diagonal, one_add_one_eq_two, div_eq_mul_inv]
  have hwPrinted00 : wPrinted 0 0 = WithLp.toLp 2 ![0, ((Real.sqrt 2 : ℝ) : ℂ)] := by
    dsimp only [wPrinted]
    rw [optBeamformerPrinted_def, hQinv]
    ext i
    fin_cases i <;> simp [hTrue, δ, γ, β, Matrix.mulVec_diagonal]; norm_num
  have hne : wPrinted ≠ wOpt := by
    intro h
    have h0 := congrArg (fun f ↦ ((f 0 0) 0).re) h
    rw [hwPrinted00, hwOpt00] at h0
    simp at h0
    linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
  have h2sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hnormOpt : ‖wOpt 0 0‖ ^ 2 = 1 / 2 := by
    rw [hwOpt00, norm_sq_fin2]
    simp [Complex.norm_real, div_pow, h2sq]
    norm_num
  have hnormPrinted : ‖wPrinted 0 0‖ ^ 2 = 2 := by
    rw [hwPrinted00, norm_sq_fin2]
    simp [Complex.norm_real, h2sq]
  have hwOpt_feas : IsFeasibleP2 E α p wOpt := by
    rw [isFeasibleP2_iff]
    refine ⟨fun r ↦ ?_, fun r ↦ ?_⟩ <;> rw [Fin.eq_zero r, hE0, Finset.sum_singleton]
    · rw [hnormOpt]; simp [α]; norm_num
    · rw [hnormOpt]; norm_num [p]
  have hwPrinted_feas : IsFeasibleP2 E α p wPrinted := by
    rw [isFeasibleP2_iff]
    refine ⟨fun r ↦ ?_, fun r ↦ ?_⟩ <;> rw [Fin.eq_zero r, hE0, Finset.sum_singleton]
    · rw [hnormPrinted]; simp [α]
    · rw [hnormPrinted]
  have hdual_nn : ∀ r, 0 ≤ μ r ∧ 0 ≤ lam r := fun _ ↦ ⟨le_rfl, le_rfl⟩
  have hcs : ∀ r, μ r * ((∑ u ∈ E r, ‖wOpt r u‖ ^ 2) - p) = 0 ∧
      lam r * ((∑ u ∈ E r, α r u * ‖wOpt r u‖ ^ 2) - (2 : ℝ)) = 0 :=
    fun _ ↦ ⟨zero_mul _, zero_mul _⟩
  have hmem0 : (0 : Fin 1) ∈ E 0 := by rw [hE0]; exact Finset.mem_singleton_self 0
  have hfderiv_opt :
      HasFDerivAt
        (fun z : Fin 2 → ℂ ↦
          f4Lagrangian E hHat Θ σZSq δ α p
            (Function.update wOpt 0 (Function.update (wOpt 0) 0 (WithLp.toLp 2 z))) γ β μ lam)
        (0 : (Fin 2 → ℂ) →L[ℝ] ℝ) (wOpt 0 0).ofLp := by
    rw [hasFDerivAt_f4Lagrangian_coord_zero_iff E hHat Θ σZSq δ α p wOpt γ β μ lam hmem0
      (hQ_pd 0 0 hmem0), WithLp.toLp_ofLp]
  have hfderiv_printed :
      ¬ HasFDerivAt
        (fun z : Fin 2 → ℂ ↦
          f4Lagrangian E hHat Θ σZSq δ α p
            (Function.update wPrinted 0 (Function.update (wPrinted 0) 0 (WithLp.toLp 2 z)))
            γ β μ lam)
        (0 : (Fin 2 → ℂ) →L[ℝ] ℝ) (wPrinted 0 0).ofLp := by
    rw [hasFDerivAt_f4Lagrangian_coord_zero_iff E hHat Θ σZSq δ α p wPrinted γ β μ lam hmem0
      (hQ_pd 0 0 hmem0), WithLp.toLp_ofLp]
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ (v 0).re) h
    change ((wPrinted 0 0) 0).re = ((wOpt 0 0) 0).re at h0
    rw [hwPrinted00, hwOpt00] at h0
    simp at h0
    linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
  have hlag_max : ∀ w',
      f4Lagrangian E hHat Θ σZSq δ α p w' γ β μ lam ≤
        f4Lagrangian E hHat Θ σZSq δ α p wOpt γ β μ lam :=
    fun w' ↦ f4Lagrangian_le_optBeamformer E hHat Θ σZSq δ α p w' γ β μ lam hQ_pd
  have hf4_max : ∀ w', IsFeasibleP2 E α p w' →
      f4Obj E hHat Θ σZSq δ w' γ β ≤ f4Obj E hHat Θ σZSq δ wOpt γ β :=
    fun w' hw' ↦ f4Obj_le_of_kkt_optBeamformer E hHat Θ σZSq δ α p wOpt γ β μ lam
      (fun r ↦ (hdual_nn r).1) (fun r ↦ (hdual_nn r).2)
      (fun r ↦ (hcs r).1) (fun r ↦ (hcs r).2) hQ_pd (fun _ _ _ ↦ rfl) hw'
  have hlag_lt :
      f4Lagrangian E hHat Θ σZSq δ α p wPrinted γ β μ lam <
        f4Lagrangian E hHat Θ σZSq δ α p wOpt γ β μ lam := by
    refine lt_of_le_of_ne (hlag_max wPrinted) ?_
    dsimp only [wOpt]
    rw [ne_eq,
      f4Lagrangian_eq_optBeamformer_iff E hHat Θ σZSq δ α p wPrinted γ β μ lam hQ_pd]
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ (v 0).re) (h 0 0 hmem0)
    change ((wPrinted 0 0) 0).re = ((wOpt 0 0) 0).re at h0
    rw [hwPrinted00, hwOpt00] at h0
    simp at h0
    linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
  have hf4_lt : f4Obj E hHat Θ σZSq δ wPrinted γ β < f4Obj E hHat Θ σZSq δ wOpt γ β := by
    simpa [f4Lagrangian_def, μ, lam] using hlag_lt
  exact ⟨hΘ_pd, he_ne, hne, ⟨hwOpt_feas, hwPrinted_feas⟩, hdual_nn, hcs, hfderiv_opt,
    hfderiv_printed, hlag_max, hf4_max, hlag_lt, hf4_lt⟩

/-- **Erratum 2 counterexample** (`main.tex:715`): exhibits a `(P2)` system where the capacity
constraint `\eqref{eq:TotalUtilityProblem_w_indc1}` and the power budget
`\eqref{eq:TotalUtilityProblem_w_powerBudget}` are simultaneously tight at the global maximizer
`wStar`, every global maximizer has the same norm profile and hence has both constraints
simultaneously tight, `wStar` is KKT-stationary with strictly positive multipliers `μ 0 = 1 > 0`
and `lam 0 = 1 > 0`, and no multipliers with `μ 0 = 0 ∨ lam 0 = 0` satisfy KKT stationarity. -/
theorem erratum2_simultaneous_tightness_counterexample :
    let C : Fin 2 → Finset (Fin 1) := fun _ ↦ {0}
    let E : Fin 1 → Finset (Fin 2) := servedUsers C
    let α : Fin 1 → Fin 2 → ℝ := fun _ ↦ ![1, 3]
    let p : ℝ := 1
    let σZSq : ℝ := 1
    let Θ : Fin 1 → Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := 0
    let δ : Fin 2 → ℝ := ![2, 4]
    let hHat : Fin 1 → Fin 2 → EuclideanSpace ℂ (Fin 2) :=
      fun _ ↦ ![WithLp.toLp 2 ![((Real.sqrt 2 : ℝ) : ℂ), 0],
        WithLp.toLp 2 ![0, ((Real.sqrt 2 : ℝ) : ℂ)]]
    let wStar : Fin 1 → Fin 2 → EuclideanSpace ℂ (Fin 2) :=
      fun _ ↦ ![WithLp.toLp 2 ![((1 / Real.sqrt 2 : ℝ) : ℂ), 0],
        WithLp.toLp 2 ![0, ((1 / Real.sqrt 2 : ℝ) : ℂ)]]
    let γStar := sinrP2 C E hHat Θ σZSq wStar
    let βStar := optBeta E hHat Θ σZSq δ wStar γStar
    let μStar : Fin 1 → ℝ := fun _ ↦ 1
    let lamStar : Fin 1 → ℝ := fun _ ↦ 1
    IsFeasibleP2 E α p wStar ∧
      (∑ u ∈ E 0, α 0 u * ‖wStar 0 u‖ ^ 2 = (2 : ℝ)) ∧
      (∑ u ∈ E 0, ‖wStar 0 u‖ ^ 2 = p) ∧
      (∀ w', IsFeasibleP2 E α p w' →
        wsrP2 C E hHat Θ σZSq δ w' ≤ wsrP2 C E hHat Θ σZSq δ wStar) ∧
      (∀ w', IsFeasibleP2 E α p w' → (‖w' 0 0‖ ^ 2 ≠ 1 / 2 ∨ ‖w' 0 1‖ ^ 2 ≠ 1 / 2) →
        wsrP2 C E hHat Θ σZSq δ w' < wsrP2 C E hHat Θ σZSq δ wStar) ∧
      (0 < μStar 0 ∧ 0 < lamStar 0) ∧
      (∀ r u, wStar r u = optBeamformer E hHat Θ δ α μStar lamStar γStar βStar r u) ∧
      (∀ u ∈ E 0, HasFDerivAt
        (fun z : Fin 2 → ℂ ↦
          f4Lagrangian E hHat Θ σZSq δ α p
            (Function.update wStar 0 (Function.update (wStar 0) u (WithLp.toLp 2 z)))
            γStar βStar μStar lamStar)
        (0 : (Fin 2 → ℂ) →L[ℝ] ℝ) (wStar 0 u).ofLp) ∧
      (∀ w', f4Lagrangian E hHat Θ σZSq δ α p w' γStar βStar μStar lamStar ≤
        f4Lagrangian E hHat Θ σZSq δ α p wStar γStar βStar μStar lamStar) ∧
      (∀ μ lam : Fin 1 → ℝ,
        (∀ u ∈ E 0, HasFDerivAt
          (fun z : Fin 2 → ℂ ↦
            f4Lagrangian E hHat Θ σZSq δ α p
              (Function.update wStar 0 (Function.update (wStar 0) u (WithLp.toLp 2 z)))
              γStar βStar μ lam)
          (0 : (Fin 2 → ℂ) →L[ℝ] ℝ) (wStar 0 u).ofLp) →
        μ 0 = 1 ∧ lam 0 = 1) := by
  intro C E α p σZSq Θ δ hHat wStar γStar βStar μStar lamStar
  have hE0 : E 0 = Finset.univ := by
    ext u; rw [mem_servedUsers_iff]; simp [C]
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr h2pos
  have hsq2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt h2pos.le
  have hwnorm0 : ‖wStar 0 0‖ ^ 2 = 1 / 2 := by
    rw [norm_sq_fin2]
    simp [wStar, Complex.norm_real, hsq2_sq]
  have hwnorm1 : ‖wStar 0 1‖ ^ 2 = 1 / 2 := by
    rw [norm_sq_fin2]
    simp [wStar, Complex.norm_real, hsq2_sq]
  have htight_cap : ∑ u ∈ E 0, α 0 u * ‖wStar 0 u‖ ^ 2 = (2 : ℝ) := by
    rw [hE0, Fin.sum_univ_two, hwnorm0, hwnorm1]
    simp only [α, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  have htight_pow : ∑ u ∈ E 0, ‖wStar 0 u‖ ^ 2 = p := by
    rw [hE0, Fin.sum_univ_two, hwnorm0, hwnorm1]; norm_num [p]
  have hw_feas : IsFeasibleP2 E α p wStar := by
    rw [isFeasibleP2_iff]
    exact ⟨fun r ↦ by rw [Fin.eq_zero r]; exact htight_cap.le,
      fun r ↦ by rw [Fin.eq_zero r]; exact htight_pow.le⟩
  have hin00 : ⟪hHat 0 0, wStar 0 0⟫_ℂ = 1 := by
    rw [inner_fin2]
    simp [hHat, wStar]
  have hin11 : ⟪hHat 0 1, wStar 0 1⟫_ℂ = 1 := by
    rw [inner_fin2]
    simp [hHat, wStar]
  have hin01 : ⟪hHat 0 0, wStar 0 1⟫_ℂ = 0 := by rw [inner_fin2]; simp [hHat, wStar]
  have hin10 : ⟪hHat 0 1, wStar 0 0⟫_ℂ = 0 := by rw [inner_fin2]; simp [hHat, wStar]
  have hγ0 : γStar 0 = 1 := by
    dsimp only [γStar]
    rw [sinrP2_def, sigPower_def, denomB_def, Fin.sum_univ_one, hE0,
      show (Finset.univ : Finset (Fin 2)).erase 0 = {1} by decide]
    simp [C, hin00, hin01, Θ, σZSq]
  have hγ1 : γStar 1 = 1 := by
    dsimp only [γStar]
    rw [sinrP2_def, sigPower_def, denomB_def, Fin.sum_univ_one, hE0,
      show (Finset.univ : Finset (Fin 2)).erase 1 = {0} by decide]
    simp [C, hin11, hin10, Θ, σZSq]
  have hwsr_star : wsrP2 C E hHat Θ σZSq δ wStar = 6 * Real.log 2 := by
    rw [wsrP2_def, Fin.sum_univ_two]
    change δ 0 * Real.log (1 + γStar 0) + δ 1 * Real.log (1 + γStar 1) = 6 * Real.log 2
    rw [hγ0, hγ1, one_add_one_eq_two]
    simp only [δ, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hwsr_le_of_feas : ∀ w', IsFeasibleP2 E α p w' →
      wsrP2 C E hHat Θ σZSq δ w' ≤ 6 * Real.log 2 ∧
        ((‖w' 0 0‖ ^ 2 ≠ 1 / 2 ∨ ‖w' 0 1‖ ^ 2 ≠ 1 / 2) →
          wsrP2 C E hHat Θ σZSq δ w' < 6 * Real.log 2) := by
    intro w' hw'
    rw [isFeasibleP2_iff] at hw'
    have hcap : ‖w' 0 0‖ ^ 2 + 3 * ‖w' 0 1‖ ^ 2 ≤ 2 := by
      have h := hw'.1 0
      rw [hE0, Fin.sum_univ_two] at h
      simpa [α] using h
    have hpow : ‖w' 0 0‖ ^ 2 + ‖w' 0 1‖ ^ 2 ≤ 1 := by
      have h := hw'.2 0
      rw [hE0, Fin.sum_univ_two] at h
      simpa [p] using h
    have hcomb : ‖w' 0 0‖ ^ 2 + 2 * ‖w' 0 1‖ ^ 2 ≤ 3 / 2 := by linarith
    have hsig0 : sigPower C hHat w' 0 ≤ 2 * ‖w' 0 0‖ ^ 2 := by
      rw [sigPower_def, Finset.sum_singleton, inner_fin2, norm_sq_fin2]
      simp [hHat, Complex.norm_real, mul_pow, sq_abs, hsq2_sq]
    have hsig1 : sigPower C hHat w' 1 ≤ 2 * ‖w' 0 1‖ ^ 2 := by
      rw [sigPower_def, Finset.sum_singleton, inner_fin2, norm_sq_fin2]
      simp [hHat, Complex.norm_real, mul_pow, sq_abs, hsq2_sq]
    have hden0 : 1 ≤ denomB E hHat Θ σZSq w' 0 := by
      rw [denomB_def, Fin.sum_univ_one, hE0,
        show (Finset.univ : Finset (Fin 2)).erase 0 = {1} by decide]
      simp only [Finset.sum_singleton, Θ, Pi.zero_apply, Matrix.hermQuadForm_zero,
        Finset.sum_const_zero, add_zero, σZSq]
      linarith [sq_nonneg ‖⟪hHat 0 0, w' 0 1⟫_ℂ‖]
    have hden1 : 1 ≤ denomB E hHat Θ σZSq w' 1 := by
      rw [denomB_def, Fin.sum_univ_one, hE0,
        show (Finset.univ : Finset (Fin 2)).erase 1 = {0} by decide]
      simp only [Finset.sum_singleton, Θ, Pi.zero_apply, Matrix.hermQuadForm_zero,
        Finset.sum_const_zero, add_zero, σZSq]
      linarith [sq_nonneg ‖⟪hHat 0 1, w' 0 0⟫_ℂ‖]
    have hsinr0 : sinrP2 C E hHat Θ σZSq w' 0 ≤ 2 * ‖w' 0 0‖ ^ 2 := by
      rw [sinrP2_def]
      exact div_le_of_le_mul₀ (by positivity) (by positivity)
        (le_trans hsig0 (le_mul_of_one_le_right (by positivity) hden0))
    have hsinr1 : sinrP2 C E hHat Θ σZSq w' 1 ≤ 2 * ‖w' 0 1‖ ^ 2 := by
      rw [sinrP2_def]
      exact div_le_of_le_mul₀ (by positivity) (by positivity)
        (le_trans hsig1 (le_mul_of_one_le_right (by positivity) hden1))
    have hΘ_psd : ∀ r u, (Θ r u).PosSemidef := fun _ _ ↦ Matrix.PosSemidef.zero
    have hnn0 : 0 ≤ sinrP2 C E hHat Θ σZSq w' 0 :=
      sinrP2_nonneg C E hHat Θ hΘ_psd (by norm_num [σZSq]) w' 0
    have hnn1 : 0 ≤ sinrP2 C E hHat Θ σZSq w' 1 :=
      sinrP2_nonneg C E hHat Θ hΘ_psd (by norm_num [σZSq]) w' 1
    have hlog0 : Real.log (1 + sinrP2 C E hHat Θ σZSq w' 0) ≤
        Real.log (1 + 2 * ‖w' 0 0‖ ^ 2) :=
      Real.log_le_log (by linarith) (by linarith)
    have hlog1 : Real.log (1 + sinrP2 C E hHat Θ σZSq w' 1) ≤
        Real.log (1 + 2 * ‖w' 0 1‖ ^ 2) :=
      Real.log_le_log (by linarith) (by linarith)
    have hwsr_eq : wsrP2 C E hHat Θ σZSq δ w' =
        2 * Real.log (1 + sinrP2 C E hHat Θ σZSq w' 0) +
          4 * Real.log (1 + sinrP2 C E hHat Θ σZSq w' 1) := by
      rw [wsrP2_def, Fin.sum_univ_two]; simp [δ]
    have hb0 := log_one_add_two_mul_le (sq_nonneg ‖w' 0 0‖)
    have hb1 := log_one_add_two_mul_le (sq_nonneg ‖w' 0 1‖)
    refine ⟨by linarith, fun hne ↦ ?_⟩
    rcases hne with hne0 | hne1
    · have hlt0 := log_one_add_two_mul_lt (sq_nonneg ‖w' 0 0‖) hne0
      linarith
    · have hlt1 := log_one_add_two_mul_lt (sq_nonneg ‖w' 0 1‖) hne1
      linarith
  have htdStar : ∀ u, totalDenom E hHat Θ σZSq wStar u = 2 := by
    rw [Fin.forall_fin_two]
    constructor <;>
      rw [← sigPower_add_denomB_eq_totalDenom C E (fun r u ↦ mem_servedUsers_iff C r u),
        sigPower_def, denomB_def, Fin.sum_univ_one, hE0]
    · rw [show (Finset.univ : Finset (Fin 2)).erase 0 = {1} by decide]
      simp [C, hin00, hin01, Θ, σZSq]; norm_num
    · rw [show (Finset.univ : Finset (Fin 2)).erase 1 = {0} by decide]
      simp [C, hin11, hin10, Θ, σZSq]; norm_num
  have hβStar0 : βStar 0 0 = 1 := by
    dsimp only [βStar]
    rw [optBeta_def, htdStar 0, hγ0, show ⟪wStar 0 0, hHat 0 0⟫_ℂ = 1 from by
      rw [← inner_conj_symm, hin00, map_one]]
    simp only [δ, Matrix.cons_val_zero, mul_one]
    rw [show (2 : ℝ) * (1 + 1) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have hβStar1 : βStar 0 1 = (Real.sqrt 2 : ℂ) := by
    dsimp only [βStar]
    rw [optBeta_def, htdStar 1, hγ1, show ⟪wStar 0 1, hHat 0 1⟫_ℂ = 1 from by
      rw [← inner_conj_symm, hin11, map_one]]
    simp only [δ, Matrix.cons_val_one, Matrix.cons_val_zero, mul_one]
    have hsq8 : Real.sqrt (4 * (1 + 1)) = 2 * Real.sqrt 2 := by
      rw [show (4 : ℝ) * (1 + 1) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
    rw [hsq8]
    push_cast
    ring
  have hQgen : ∀ (μ lam : Fin 1 → ℝ) (u : Fin 2),
      beamformerMatrix E hHat Θ α μ lam βStar 0 u =
        Matrix.diagonal ![((2 + μ 0 + lam 0 * α 0 u : ℝ) : ℂ),
          ((4 + μ 0 + lam 0 * α 0 u : ℝ) : ℂ)] := by
    intro μ lam u
    rw [beamformerMatrix_def, Fin.sum_univ_one, hE0, Fin.sum_univ_two]
    simp_rw [← Complex.ofReal_pow]
    rw [hβStar0, hβStar1]
    have hnormB0 : ‖(1 : ℂ)‖ ^ 2 = 1 := by norm_num
    have hnormB1 : ‖(Real.sqrt 2 : ℂ)‖ ^ 2 = 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, hsq2_sq]
    rw [hnormB0, hnormB1]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply]
    fin_cases i <;> fin_cases j <;>
      simp [hHat, Θ, ofReal_sqrt_mul_ofReal_sqrt h2pos.le] <;> ring
  have hΘ_herm : ∀ r u, (Θ r u).IsHermitian := fun _ _ ↦ Matrix.isHermitian_zero
  have hstation_iff : ∀ μ lam : Fin 1 → ℝ,
      (∀ u ∈ E 0, HasFDerivAt
        (fun z : Fin 2 → ℂ ↦
          f4Lagrangian E hHat Θ σZSq δ α p
            (Function.update wStar 0 (Function.update (wStar 0) u (WithLp.toLp 2 z)))
            γStar βStar μ lam)
        (0 : (Fin 2 → ℂ) →L[ℝ] ℝ) (wStar 0 u).ofLp) ↔
      μ 0 = 1 ∧ lam 0 = 1 := by
    intro μ lam
    rw [hE0]
    simp only [Finset.mem_univ, forall_true_left, Fin.forall_fin_two]
    rw [hasFDerivAt_f4Lagrangian_coord_zero_iff_eq E hHat Θ σZSq δ α p wStar γStar βStar μ lam
        hΘ_herm (by simp [hE0]),
      hasFDerivAt_f4Lagrangian_coord_zero_iff_eq E hHat Θ σZSq δ α p wStar γStar βStar μ lam
        hΘ_herm (by simp [hE0]),
      hQgen μ lam 0, hQgen μ lam 1]
    have h0_eq :
        (Matrix.diagonal ![((2 + μ 0 + lam 0 * α 0 0 : ℝ) : ℂ),
            ((4 + μ 0 + lam 0 * α 0 0 : ℝ) : ℂ)] *ᵥ (wStar 0 0).ofLp =
          ((Real.sqrt (δ 0 * (1 + γStar 0)) : ℂ) * star (βStar 0 0)) • (hHat 0 0).ofLp) ↔
        μ 0 + lam 0 = 2 := by
      rw [hβStar0, hγ0, show Real.sqrt (δ 0 * (1 + 1)) = 2 by
        simp [δ]; norm_num]
      constructor
      · intro h
        have hc := congrArg (fun v ↦ v 0) h
        simp only [Matrix.mulVec_diagonal, wStar, hHat, α, Matrix.cons_val_zero,
          WithLp.ofLp_toLp, star_one, mul_one, Pi.smul_apply, smul_eq_mul] at hc
        have hc' := congrArg Complex.re hc
        simp only [← Complex.ofReal_mul, Complex.ofReal_re] at hc'
        have hmul_eq : (2 + μ 0 + lam 0) * (1 / Real.sqrt 2) = 2 * Real.sqrt 2 := hc'
        have hmul_sq : ((2 + μ 0 + lam 0) * (1 / Real.sqrt 2)) * Real.sqrt 2 =
            (2 * Real.sqrt 2) * Real.sqrt 2 := congrArg (· * Real.sqrt 2) hmul_eq
        rw [mul_assoc, one_div, inv_mul_cancel₀ hsq2_pos.ne', mul_one, mul_assoc,
          ← sq, hsq2_sq] at hmul_sq
        linarith
      · intro heq
        rw [funext_iff, Fin.forall_fin_two]
        constructor
        · simp only [Matrix.mulVec_diagonal, wStar, hHat, α, Matrix.cons_val_zero,
            WithLp.ofLp_toLp, star_one, mul_one, Pi.smul_apply, smul_eq_mul]
          rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
          congr 1
          rw [show 2 + μ 0 + lam 0 = 4 by linarith]
          field_simp [hsq2_pos.ne']
          rw [hsq2_sq]
          ring
        · simp [wStar, hHat, Matrix.mulVec_diagonal]
    have h1_eq :
        (Matrix.diagonal ![((2 + μ 0 + lam 0 * α 0 1 : ℝ) : ℂ),
            ((4 + μ 0 + lam 0 * α 0 1 : ℝ) : ℂ)] *ᵥ (wStar 0 1).ofLp =
          ((Real.sqrt (δ 1 * (1 + γStar 1)) : ℂ) * star (βStar 0 1)) • (hHat 0 1).ofLp) ↔
        μ 0 + 3 * lam 0 = 4 := by
      rw [hβStar1, hγ1, show Real.sqrt (δ 1 * (1 + 1)) = 2 * Real.sqrt 2 by
        have h8 : δ 1 * (1 + 1) = 2 ^ 2 * 2 := by simp [δ]; norm_num
        rw [h8, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]]
      constructor
      · intro h
        have hc := congrArg (fun v ↦ v 1) h
        simp only [Matrix.mulVec_diagonal, wStar, hHat, α, Matrix.cons_val_one,
          Matrix.cons_val_zero, WithLp.ofLp_toLp, Complex.star_def, Complex.conj_ofReal,
          Pi.smul_apply, smul_eq_mul] at hc
        have hc' := congrArg Complex.re hc
        simp only [← Complex.ofReal_mul, Complex.ofReal_re] at hc'
        have hmul_eq : (4 + μ 0 + lam 0 * 3) * (1 / Real.sqrt 2) =
            2 * Real.sqrt 2 * Real.sqrt 2 * Real.sqrt 2 := hc'
        have hmul_sq : ((4 + μ 0 + lam 0 * 3) * (1 / Real.sqrt 2)) * Real.sqrt 2 =
            (2 * Real.sqrt 2 * Real.sqrt 2 * Real.sqrt 2) * Real.sqrt 2 :=
          congrArg (· * Real.sqrt 2) hmul_eq
        rw [mul_assoc, one_div, inv_mul_cancel₀ hsq2_pos.ne', mul_one] at hmul_sq
        have hrhs : 2 * Real.sqrt 2 * Real.sqrt 2 * Real.sqrt 2 * Real.sqrt 2 =
            2 * (Real.sqrt 2 ^ 2) * (Real.sqrt 2 ^ 2) := by ring
        rw [hrhs, hsq2_sq] at hmul_sq
        linarith
      · intro heq
        rw [funext_iff, Fin.forall_fin_two]
        constructor
        · simp [wStar, hHat, Matrix.mulVec_diagonal]
        · simp only [Matrix.mulVec_diagonal, wStar, hHat, α, Matrix.cons_val_one,
            Matrix.cons_val_zero, WithLp.ofLp_toLp, Complex.star_def, Complex.conj_ofReal,
            Pi.smul_apply, smul_eq_mul]
          simp only [← Complex.ofReal_mul]
          congr 1
          rw [show 4 + μ 0 + lam 0 * 3 = 8 by linarith]
          field_simp [hsq2_pos.ne']
          ring_nf
          rw [show Real.sqrt 2 ^ 4 = (Real.sqrt 2 ^ 2) ^ 2 by ring, hsq2_sq]
          norm_num
    rw [h0_eq, h1_eq]
    constructor
    · rintro ⟨ha, hb⟩; exact ⟨by linarith, by linarith⟩
    · rintro ⟨hμ, hlam⟩; exact ⟨by linarith, by linarith⟩
  have hQ_star_pd : ∀ r : Fin 1, ∀ u ∈ E r,
      (beamformerMatrix E hHat Θ α μStar lamStar βStar r u).PosDef := fun r u _ ↦ by
    rw [Fin.eq_zero r]
    exact posDef_beamformerMatrix E hHat Θ α μStar lamStar βStar 0 u
      (fun _ _ ↦ Matrix.PosSemidef.zero)
      (by fin_cases u <;> simp [μStar, lamStar, α]; norm_num)
  have hwopt_star : ∀ r u,
      wStar r u = optBeamformer E hHat Θ δ α μStar lamStar γStar βStar r u := by
    intro r u
    rw [Fin.eq_zero r]
    have hmem : u ∈ E 0 := by rw [hE0]; exact Finset.mem_univ u
    have hf := (hstation_iff μStar lamStar).2 ⟨rfl, rfl⟩ u hmem
    rw [hasFDerivAt_f4Lagrangian_coord_zero_iff E hHat Θ σZSq δ α p wStar γStar βStar
      μStar lamStar hmem (hQ_star_pd 0 u hmem), WithLp.toLp_ofLp] at hf
    exact hf
  exact ⟨hw_feas, htight_cap, htight_pow,
    fun w' hw' ↦ (hwsr_star ▸ (hwsr_le_of_feas w' hw').1),
    fun w' hw' hne ↦ (hwsr_star ▸ (hwsr_le_of_feas w' hw').2 hne),
    ⟨by norm_num [μStar], by norm_num [lamStar]⟩,
    hwopt_star,
    (hstation_iff μStar lamStar).2 ⟨rfl, rfl⟩,
    fun w' ↦ by
      rw [f4Lagrangian_eq_optBeamformer_iff E hHat Θ σZSq δ α p wStar γStar βStar
        μStar lamStar hQ_star_pd |>.2 (fun r u _ ↦ hwopt_star r u)]
      exact f4Lagrangian_le_optBeamformer E hHat Θ σZSq δ α p w' γStar βStar
        μStar lamStar hQ_star_pd,
    fun μ lam hstat ↦ (hstation_iff μ lam).1 hstat⟩

/-- **Erratum 3 counterexample** (`main.tex:186, 890, 1033`): exhibits a `(P2)` iterate `(w₁, α₀)`
that is feasible and KKT-optimal for fixed `(α₀, p)` (`IsBCDFixedWeightStep ... w₁ w₁`), yet
applying the regularized weight update `α₁ := updateWeights ε w₁` (`\eqref{eq:weightsUpdate}`) makes
`w₁` infeasible for `(α₁, p)` and forces every `(α₁, p)`-feasible beamformer `w₂` to suffer a
strict decrease in `wsrP2` (`wsrP2 ... w₂ < wsrP2 ... w₁`). -/
theorem erratum3_dynamic_alpha_nonmonotonicity_counterexample :
    let C : Fin 2 → Finset (Fin 1) := fun _ ↦ {0}
    let E : Fin 1 → Finset (Fin 2) := servedUsers C
    let p : ℝ := 2
    let ε : ℝ := 1 / 10
    let σZSq : ℝ := 100
    let Θ : Fin 1 → Fin 2 → Matrix (Fin 1) (Fin 1) ℂ := 0
    let hHat : Fin 1 → Fin 2 → EuclideanSpace ℂ (Fin 1) := fun _ _ ↦ WithLp.toLp 2 ![1]
    let δ : Fin 2 → ℝ := ![1, 1]
    let α₀ : Fin 1 → Fin 2 → ℝ := fun _ ↦ ![1 / 2, 1 / 2]
    let w₁ : Fin 1 → Fin 2 → EuclideanSpace ℂ (Fin 1) :=
      fun _ ↦ ![WithLp.toLp 2 ![1], WithLp.toLp 2 ![1]]
    let γ₁ := sinrP2 C E hHat Θ σZSq w₁
    let β₁ := optBeta E hHat Θ σZSq δ w₁ γ₁
    let μ : Fin 1 → ℝ := fun _ ↦ 100 / (101 * 102)
    let lam : Fin 1 → ℝ := fun _ ↦ 0
    let α₁ := updateWeights ε w₁
    IsFeasibleP2 E α₀ p w₁ ∧
      (0 < μ 0 ∧ lam 0 = 0) ∧
      (∀ r u, w₁ r u = optBeamformer E hHat Θ δ α₀ μ lam γ₁ β₁ r u) ∧
      (∀ w', IsFeasibleP2 E α₀ p w' →
        f4Obj E hHat Θ σZSq δ w' γ₁ β₁ ≤ f4Obj E hHat Θ σZSq δ w₁ γ₁ β₁) ∧
      IsBCDFixedWeightStep C E hHat Θ σZSq δ α₀ p w₁ w₁ ∧
      (∀ u, α₁ 0 u = 10 / 11) ∧
      ¬ IsFeasibleP2 E α₁ p w₁ ∧
      (11 / 1000 : ℝ) < 1 / 51 ∧
      (1 / 51 : ℝ) ≤ wsrP2 C E hHat Θ σZSq δ w₁ ∧
      (∀ w₂, IsFeasibleP2 E α₁ p w₂ →
        wsrP2 C E hHat Θ σZSq δ w₂ ≤ 11 / 1000 ∧
          wsrP2 C E hHat Θ σZSq δ w₂ < wsrP2 C E hHat Θ σZSq δ w₁) := by
  intro C E p ε σZSq Θ hHat δ α₀ w₁ γ₁ β₁ μ lam α₁
  have hE0 : E 0 = Finset.univ := by
    ext u; rw [mem_servedUsers_iff]; simp [C]
  have hw₁_val : ∀ r u, w₁ r u = WithLp.toLp 2 ![1] := fun r u ↦ by
    rw [Fin.eq_zero r]
    revert u; rw [Fin.forall_fin_two]; exact ⟨rfl, rfl⟩
  have hwnorm : ∀ u, ‖w₁ 0 u‖ ^ 2 = 1 := fun u ↦ by
    rw [hw₁_val 0 u, norm_sq_fin1]; simp
  have hw₁_feas : IsFeasibleP2 E α₀ p w₁ := by
    rw [isFeasibleP2_iff]
    refine ⟨fun r ↦ ?_, fun r ↦ ?_⟩ <;> rw [Fin.eq_zero r, hE0, Fin.sum_univ_two,
      hwnorm 0, hwnorm 1]
    · simp [α₀]; norm_num
    · norm_num [p]
  have hin1 : ∀ r u u', ⟪hHat r u, w₁ r u'⟫_ℂ = 1 := fun r u u' ↦ by
    rw [inner_fin1, hw₁_val r u']; simp [hHat]
  have hγ₁_val : ∀ u, γ₁ u = 1 / 101 := by
    rw [Fin.forall_fin_two]
    constructor <;> dsimp only [γ₁] <;>
      rw [sinrP2_def, sigPower_def, denomB_def, Fin.sum_univ_one, hE0]
    · rw [show (Finset.univ : Finset (Fin 2)).erase 0 = {1} by decide]
      simp [C, hin1, Θ, σZSq]; norm_num
    · rw [show (Finset.univ : Finset (Fin 2)).erase 1 = {0} by decide]
      simp [C, hin1, Θ, σZSq]; norm_num
  have htd₁_val : ∀ u, totalDenom E hHat Θ σZSq w₁ u = 102 := by
    rw [Fin.forall_fin_two]
    constructor <;>
      rw [← sigPower_add_denomB_eq_totalDenom C E (fun r u ↦ mem_servedUsers_iff C r u),
        sigPower_def, denomB_def, Fin.sum_univ_one, hE0]
    · rw [show (Finset.univ : Finset (Fin 2)).erase 0 = {1} by decide]
      simp [C, hin1, Θ, σZSq]; norm_num
    · rw [show (Finset.univ : Finset (Fin 2)).erase 1 = {0} by decide]
      simp [C, hin1, Θ, σZSq]; norm_num
  have hβ₁_norm : ∀ u, ‖β₁ 0 u‖ ^ 2 = 1 / (101 * 102) := fun u ↦ by
    dsimp only [β₁]
    rw [optBeta_def, htd₁_val u, hγ₁_val u, show ⟪w₁ 0 u, hHat 0 u⟫_ℂ = 1 from by
      rw [← inner_conj_symm, hin1 0 u u, map_one]]
    have hδu : δ u = 1 := by revert u; rw [Fin.forall_fin_two]; simp [δ]
    have hnn : 0 ≤ δ u * (1 + 1 / 101) := by rw [hδu]; norm_num
    rw [mul_one, norm_div, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (by norm_num),
      div_pow, Real.sq_sqrt hnn, hδu]
    norm_num
  have hQ_val : ∀ u, beamformerMatrix E hHat Θ α₀ μ lam β₁ 0 u =
      Matrix.diagonal (fun _ : Fin 1 ↦ ((1 / 101 : ℝ) : ℂ)) := fun u ↦ by
    rw [beamformerMatrix_def, Fin.sum_univ_one, hE0, Fin.sum_univ_two]
    simp_rw [← Complex.ofReal_pow]
    rw [hβ₁_norm 0, hβ₁_norm 1]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply]
    rw [Fin.eq_zero i, Fin.eq_zero j]
    simp [hHat, Θ, μ, lam, α₀]; norm_num
  have hQ_pd : ∀ r : Fin 1, ∀ u ∈ E r,
      (beamformerMatrix E hHat Θ α₀ μ lam β₁ r u).PosDef := fun r u _ ↦ by
    rw [Fin.eq_zero r]
    exact posDef_beamformerMatrix E hHat Θ α₀ μ lam β₁ 0 u
      (fun _ _ ↦ Matrix.PosSemidef.zero) (by simp [μ, lam])
  have hw₁_opt : ∀ r u, w₁ r u = optBeamformer E hHat Θ δ α₀ μ lam γ₁ β₁ r u := fun r u ↦ by
    rw [Fin.eq_zero r, optBeamformer_def, hQ_val u,
      inv_diagonal_fin (fun _ ↦ Complex.ofReal_ne_zero.mpr (by norm_num))]
    dsimp only [β₁]
    rw [optBeta_def, htd₁_val u, hγ₁_val u, show ⟪w₁ 0 u, hHat 0 u⟫_ℂ = 1 from by
      rw [← inner_conj_symm, hin1 0 u u, map_one]]
    have hδu : δ u = 1 := by revert u; rw [Fin.forall_fin_two]; simp [δ]
    have hnn : 0 ≤ δ u * (1 + 1 / 101) := by rw [hδu]; norm_num
    rw [mul_one, star_div₀, Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal,
      mul_div_assoc', ofReal_sqrt_mul_ofReal_sqrt hnn, hδu, hw₁_val 0 u]
    ext i
    rw [Fin.eq_zero i]
    simp [hHat]; norm_num
  have hf4_max : ∀ w', IsFeasibleP2 E α₀ p w' →
      f4Obj E hHat Θ σZSq δ w' γ₁ β₁ ≤ f4Obj E hHat Θ σZSq δ w₁ γ₁ β₁ :=
    fun w' hw' ↦ f4Obj_le_of_kkt_optBeamformer E hHat Θ σZSq δ α₀ p w₁ γ₁ β₁ μ lam
      (fun _ ↦ by simp [μ]; norm_num) (fun _ ↦ by simp [lam])
      (fun r ↦ by rw [Fin.eq_zero r, hE0, Fin.sum_univ_two, hwnorm 0, hwnorm 1]; norm_num [p])
      (fun r ↦ by rw [Fin.eq_zero r]; simp [lam]) hQ_pd (fun r u _ ↦ hw₁_opt r u) hw'
  have hbcd : IsBCDFixedWeightStep C E hHat Θ σZSq δ α₀ p w₁ w₁ :=
    isBCDFixedWeightStep_of_kkt_optBeamformer C E hHat Θ σZSq δ α₀ p w₁ w₁ μ lam hw₁_feas
      (fun _ ↦ by simp [μ]; norm_num) (fun _ ↦ by simp [lam])
      (fun r ↦ by rw [Fin.eq_zero r, hE0, Fin.sum_univ_two, hwnorm 0, hwnorm 1]; norm_num [p])
      (fun r ↦ by rw [Fin.eq_zero r]; simp [lam]) hQ_pd (fun r u _ ↦ hw₁_opt r u)
  have hα₁_val : ∀ u, α₁ 0 u = 10 / 11 := fun u ↦ by
    dsimp only [α₁]
    rw [updateWeights_def, hwnorm u]
    norm_num [ε]
  have hw₁_not_feas : ¬ IsFeasibleP2 E α₁ p w₁ := by
    rw [isFeasibleP2_iff]
    intro h
    have hc := h.1 0
    rw [hE0, Fin.sum_univ_two, hα₁_val 0, hα₁_val 1, hwnorm 0, hwnorm 1] at hc
    norm_num at hc
  have hwsr₁ : wsrP2 C E hHat Θ σZSq δ w₁ = 2 * Real.log (102 / 101) := by
    rw [wsrP2_def, Fin.sum_univ_two]
    change δ 0 * Real.log (1 + γ₁ 0) + δ 1 * Real.log (1 + γ₁ 1) = 2 * Real.log (102 / 101)
    rw [hγ₁_val 0, hγ₁_val 1]
    simp only [δ, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num; ring
  have hwsr₁_ge : (1 / 51 : ℝ) ≤ wsrP2 C E hHat Θ σZSq δ w₁ := by
    rw [hwsr₁]
    have hlog := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 102 / 101)
    norm_num at hlog
    linarith
  have hw₂_le : ∀ w₂, IsFeasibleP2 E α₁ p w₂ →
      wsrP2 C E hHat Θ σZSq δ w₂ ≤ 11 / 1000 ∧
        wsrP2 C E hHat Θ σZSq δ w₂ < wsrP2 C E hHat Θ σZSq δ w₁ := by
    intro w₂ hw₂
    rw [isFeasibleP2_iff] at hw₂
    have hcap := hw₂.1 0
    rw [hE0, Fin.sum_univ_two, hα₁_val 0, hα₁_val 1] at hcap
    have hnorm_sum : ‖w₂ 0 0‖ ^ 2 + ‖w₂ 0 1‖ ^ 2 ≤ 11 / 10 := by linarith
    have hsig : ∀ u, sigPower C hHat w₂ u ≤ ‖w₂ 0 u‖ ^ 2 := fun u ↦ by
      rw [sigPower_def, Finset.sum_singleton, inner_fin1, norm_sq_fin1]
      simp [hHat]
    have hden : ∀ u, 100 ≤ denomB E hHat Θ σZSq w₂ u := fun u ↦ by
      rw [denomB_def, Fin.sum_univ_one, hE0]
      simp only [Θ, Pi.zero_apply, Matrix.hermQuadForm_zero, Finset.sum_const_zero, add_zero,
        σZSq]
      linarith [Finset.sum_nonneg (fun u' (_ : u' ∈ Finset.univ.erase u) ↦
        sq_nonneg ‖⟪hHat 0 u, w₂ 0 u'⟫_ℂ‖)]
    have hsinr : ∀ u, sinrP2 C E hHat Θ σZSq w₂ u ≤ ‖w₂ 0 u‖ ^ 2 / 100 := fun u ↦ by
      rw [sinrP2_def]
      exact (div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) (hden u)).trans'
        (div_le_div_of_nonneg_right (hsig u) (by
          have := hden u; linarith))
    have hlog : ∀ u, Real.log (1 + sinrP2 C E hHat Θ σZSq w₂ u) ≤ ‖w₂ 0 u‖ ^ 2 / 100 :=
      fun u ↦ by
        have hnn : 0 ≤ sinrP2 C E hHat Θ σZSq w₂ u :=
          sinrP2_nonneg C E hHat Θ (fun _ _ ↦ Matrix.PosSemidef.zero) (by norm_num [σZSq]) w₂ u
        have hl := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + sinrP2 C E hHat Θ σZSq w₂ u)
        linarith [hsinr u]
    have hbound : wsrP2 C E hHat Θ σZSq δ w₂ ≤ 11 / 1000 := by
      rw [wsrP2_def, Fin.sum_univ_two]
      simp only [δ, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
      linarith [hlog 0, hlog 1]
    exact ⟨hbound, by linarith⟩
  exact ⟨hw₁_feas, ⟨by norm_num [μ], rfl⟩, hw₁_opt, hf4_max, hbcd, hα₁_val,
    hw₁_not_feas, by norm_num, hwsr₁_ge, hw₂_le⟩

/-- Counterexample to the printed total complexity bound
`\mathcal{O}(M^3 |\mathcal{B}|^2 + M^4 |\mathcal{B}| + |\mathcal{U}| C_{\mathrm{avg}})` for
the WMMSE beamforming complexity `|\mathcal{U}_s|^2 M^2 + |\mathcal{U}_s| M^3` under
`|\mathcal{U}_s| \le M |\mathcal{B}|`: for every constant `C : ℝ`, there exists a genuine
`(P1)`-feasible cell-free network with `M = |\mathcal{B}| = n`, `|\mathcal{U}| = |\mathcal{U}_s|
= n^2 = M |\mathcal{B}|`, and `C_{\mathrm{avg}} = 1` where the WMMSE beamforming term strictly
exceeds `C` times the printed bound. -/
theorem erratum4_wmmse_complexity_bound_counterexample :
    ∀ C : ℝ, ∃ (n : ℕ), 0 < n ∧
      let M : ℕ := n
      let B := Fin n
      let U := Fin n × Fin n
      let serving : U → Finset B := fun u ↦ {u.1}
      let E : B → Finset U := servedUsers serving
      let s : B → U → ℝ := fun r u ↦ if u ∈ E r then 1 else 0
      let w : B → U → EuclideanSpace ℂ (Fin M) := fun r u ↦
        if u ∈ E r then
          WithLp.toLp 2 (fun i : Fin M ↦ if i.1 = 0 then ((Real.sqrt (1 / (n : ℝ)) : ℝ) : ℂ) else 0)
        else 0
      let p : ℝ := 1
      let cAvg : ℝ := (∑ u : U, ((serving u).card : ℝ)) / (Fintype.card U : ℝ)
      let usCard : ℕ := Fintype.card U
      IsFeasibleP1 E p s w ∧
        (∀ r u, (w r u = 0 → s r u = 0) ∧ (w r u ≠ 0 → s r u = 1)) ∧
        (∀ u : U, ∃ r : B, u ∈ E r ∧ s r u = 1) ∧
        cAvg = 1 ∧
        (usCard : ℝ) = (M : ℝ) * (Fintype.card B : ℝ) ∧
        C * ((M : ℝ) ^ 3 * (Fintype.card B : ℝ) ^ 2 +
              (M : ℝ) ^ 4 * (Fintype.card B : ℝ) +
              (Fintype.card U : ℝ) * cAvg) <
          (usCard : ℝ) ^ 2 * (M : ℝ) ^ 2 + (usCard : ℝ) * (M : ℝ) ^ 3 := by
  intro C
  let n : ℕ := Nat.floor (3 * max C 1) + 1
  have hn_pos : 0 < n := Nat.succ_pos _
  refine ⟨n, hn_pos, ?_⟩
  extract_lets M B U serving E s w p cAvg usCard
  have hmemE : ∀ (r : B) (u : U), u ∈ E r ↔ u.1 = r := fun r u ↦ by
    dsimp only [E]
    rw [mem_servedUsers_iff]
    simp only [serving, Finset.mem_singleton, eq_comm]
  have hE_eq : ∀ r : B, E r = Finset.univ.image (fun j : Fin n ↦ (r, j)) := fun r ↦ by
    ext ⟨r', j⟩
    rw [hmemE, Finset.mem_image]
    constructor
    · intro h
      exact ⟨j, Finset.mem_univ j, Prod.ext h.symm rfl⟩
    · rintro ⟨_, _, h⟩
      exact (Prod.mk.inj h).1.symm
  have hE_card : ∀ r : B, (E r).card = n := fun r ↦ by
    rw [hE_eq r, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2),
      Finset.card_univ, Fintype.card_fin]
  have hnR_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hw_norm_sq : ∀ (r : B) (u : U), u ∈ E r → ‖w r u‖ ^ 2 = 1 / (n : ℝ) := fun r u hu ↦ by
    have h0 : (⟨0, hn_pos⟩ : Fin M) ∈ (Finset.univ : Finset (Fin M)) := Finset.mem_univ _
    have hsum : ∑ i : Fin M,
        ‖(if i.1 = 0 then ((Real.sqrt (1 / (n : ℝ)) : ℝ) : ℂ) else 0)‖ ^ 2 = 1 / (n : ℝ) := by
      rw [Finset.sum_eq_single (⟨0, hn_pos⟩ : Fin M)]
      · simp [Complex.norm_real]
      · intro i _ hi
        have hi0 : i.1 ≠ 0 := fun h ↦ hi (Fin.ext h)
        simp [hi0]
      · intro h; exact absurd h0 h
    rw [EuclideanSpace.norm_sq_eq]
    simp only [w, ite_eq_left_iff.mpr (fun h ↦ absurd hu h), WithLp.ofLp_toLp]
    exact hsum
  have hw_ne_zero : ∀ (r : B) (u : U), u ∈ E r → w r u ≠ 0 := fun r u hu h0 ↦ by
    have hsq := hw_norm_sq r u hu
    rw [h0, norm_zero, zero_pow (by norm_num)] at hsq
    have hpos : (0 : ℝ) < 1 / (n : ℝ) := div_pos one_pos hnR_pos
    linarith
  have hind : ∀ r u, (w r u = 0 → s r u = 0) ∧ (w r u ≠ 0 → s r u = 1) := fun r u ↦ by
    by_cases hu : u ∈ E r
    · exact ⟨fun h0 ↦ absurd h0 (hw_ne_zero r u hu), fun _ ↦ by simp [s, hu]⟩
    · exact ⟨fun _ ↦ by simp [s, hu], fun hne ↦ absurd (by simp [w, hu]) hne⟩
  have hfeas : IsFeasibleP1 E p s w := by
    rw [isFeasibleP1_iff]
    refine ⟨fun r ↦ ?_, fun r ↦ ?_, fun r u hu ↦ Or.inr (by simp [s, hu])⟩
    · have hsum : ∑ u ∈ E r, s r u = ((E r).card : ℝ) := by
        calc ∑ u ∈ E r, s r u = ∑ _u ∈ E r, (1 : ℝ) :=
              Finset.sum_congr rfl fun u hu ↦ by simp [s, hu]
          _ = ((E r).card : ℝ) := by simp
      rw [hsum, hE_card r]
    · have hsum : ∑ u ∈ E r, ‖w r u‖ ^ 2 = p := by
        calc ∑ u ∈ E r, ‖w r u‖ ^ 2
            = ∑ _u ∈ E r, (1 / (n : ℝ)) := Finset.sum_congr rfl fun u hu ↦ hw_norm_sq r u hu
          _ = ((E r).card : ℝ) * (1 / (n : ℝ)) := by simp
          _ = (n : ℝ) * (1 / (n : ℝ)) := by rw [hE_card r]
          _ = p := by dsimp only [p]; field_simp [hnR_pos.ne']
      exact hsum.le
  have hserved : ∀ u : U, ∃ r : B, u ∈ E r ∧ s r u = 1 := fun u ↦
    ⟨u.1, (hmemE u.1 u).2 rfl, by simp [s, (hmemE u.1 u).2 rfl]⟩
  have hcardB : Fintype.card B = n := Fintype.card_fin n
  have hcardU : Fintype.card U = n * n := by
    simp only [U, Fintype.card_prod, Fintype.card_fin]
  have hcardU_pos : (0 : ℝ) < (Fintype.card U : ℝ) := by
    rw [hcardU]
    push_cast
    positivity
  have hcAvg : cAvg = 1 := by
    dsimp only [cAvg]
    have hnum : ∑ u : U, ((serving u).card : ℝ) = (Fintype.card U : ℝ) := by
      simp [serving]
    rw [hnum, div_self hcardU_pos.ne']
  have hus : (usCard : ℝ) = (M : ℝ) * (Fintype.card B : ℝ) := by
    simp [usCard, M, hcardU, hcardB]
  have hineq :
      C * ((M : ℝ) ^ 3 * (Fintype.card B : ℝ) ^ 2 +
            (M : ℝ) ^ 4 * (Fintype.card B : ℝ) +
            (Fintype.card U : ℝ) * cAvg) <
        (usCard : ℝ) ^ 2 * (M : ℝ) ^ 2 + (usCard : ℝ) * (M : ℝ) ^ 3 := by
    rw [hcAvg, hus, hcardB]
    dsimp only [M]
    set x : ℝ := (n : ℝ)
    have hx_ge1 : (1 : ℝ) ≤ x := Nat.one_le_cast.mpr hn_pos
    have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx_ge1
    have hx_gt : 3 * max C 1 < x := by
      have hlt := Nat.lt_floor_add_one (3 * max C 1)
      simpa [x, n, Nat.cast_add, Nat.cast_one] using hlt
    have hsq_le : x ^ 2 ≤ x ^ 5 := by
      have h1 : (1 : ℝ) ≤ x ^ 3 := one_le_pow₀ hx_ge1
      nlinarith [sq_nonneg x]
    have hpoly_nn : 0 ≤ 2 * x ^ 5 + x ^ 2 := by positivity
    have hpoly_le : 2 * x ^ 5 + x ^ 2 ≤ 3 * x ^ 5 := by linarith
    have hmax_pos : 0 < max C 1 := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
    have hx5_pos : 0 < x ^ 5 := pow_pos hx_pos 5
    have h1 : C * (2 * x ^ 5 + x ^ 2) ≤ max C 1 * (2 * x ^ 5 + x ^ 2) :=
      mul_le_mul_of_nonneg_right (le_max_left C 1) hpoly_nn
    have h2 : max C 1 * (2 * x ^ 5 + x ^ 2) ≤ max C 1 * (3 * x ^ 5) :=
      mul_le_mul_of_nonneg_left hpoly_le hmax_pos.le
    have h3 : (3 * max C 1) * x ^ 5 < x * x ^ 5 :=
      mul_lt_mul_of_pos_right hx_gt hx5_pos
    calc C * (x ^ 3 * x ^ 2 + x ^ 4 * x + x * x * 1)
        = C * (2 * x ^ 5 + x ^ 2) := by ring
      _ ≤ max C 1 * (2 * x ^ 5 + x ^ 2) := h1
      _ ≤ max C 1 * (3 * x ^ 5) := h2
      _ = (3 * max C 1) * x ^ 5 := by ring
      _ < x * x ^ 5 := h3
      _ < (x * x) ^ 2 * x ^ 2 + x * x * x ^ 3 := by nlinarith
  exact ⟨hfeas, hind, hserved, hcAvg, hus, hineq⟩

end ErrataCounterexamples

end Papers.arxiv_2102_02968

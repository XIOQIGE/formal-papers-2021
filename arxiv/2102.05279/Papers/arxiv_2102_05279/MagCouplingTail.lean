module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Heejune Kim, "Cutoff phenomenon of the Glauber dynamics for the Ising model on complete
multipartite graphs in the high temperature regime", arXiv:2102.05279,
https://arxiv.org/abs/2102.05279. Original paper copyright (c) 2021 Heejune Kim, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Papers.arxiv_2102_05279.MagCouplingHitting
public import Papers.arxiv_2102_05279.SpectralPerturb

import TauCeti.Probability.Kernel.IonescuTulcea.Traj

/-!
# Two-Phase Magnetization Coupling Tail Bound

This module completes Section 4 (`\thlabel{magcoupling}`) of Heejune Kim, *Cutoff phenomenon of the
Glauber dynamics for the Ising model on complete multipartite graphs in the high temperature regime*
(`arXiv:2102.05279`), combining the Phase-1 `modMonotoneMatrix` burn-in (`t₁` steps) and Phase-2
`magCouplingMatrix` (`u₁ + t₃` steps) into the two-phase matrix and path-space law
`magCoupleTwoPhaseLaw`, and proving the uniform magnetization coalescing tail bound
`exists_magCoupling_tail_canonicalSizes`.

## Main declarations

- **Two-phase matrix bound**: `sum_magCoupleTwoPhaseMatrix_mag_ne_le`.
- **Two-phase path-space coupling**: `magCoupleTwoPhaseKernelStep`, `magCoupleTwoPhaseLaw`,
  `magCoupleTwoPhaseLaw_marginals`, `magCoupleTwoPhaseLaw_eval_add`, `prob_tauMag_gt_le`.
- **Canonical-sizes `\thlabel{magcoupling}`**: `minProp_eq_partPropMin`,
  `minPerronVec_eq_perronLeftMin`, `tendsto_minProp`, `tendsto_minPerronVec`, `tendsto_magStepVar`,
  `exists_magCoupling_tail_canonicalSizes`.

## Source correspondence

In `main.tex` (`arXiv:2102.05279`), Section `\label{section4}`,
Lemma `\thlabel{magcoupling}`:
- Finite-`n` matrix and path-space magnetization discrepancy tail bounds:
  `sum_magCoupleTwoPhaseMatrix_mag_ne_le`, `magCoupleTwoPhaseLaw`, `magCoupleTwoPhaseLaw_marginals`,
  `prob_tauMag_gt_le`.
- Asymptotic uniform bound on `canonicalSizes`: `exists_magCoupling_tail_canonicalSizes`.

## Source notes

None.
-/

public section

namespace Papers.arxiv_2102_05279

open Filter Finset Matrix MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped BigOperators ENNReal NNReal Topology

/-! ### 1. Finite-`n` matrix two-phase magnetization discrepancy bound -/

section CombinedTwoPhaseMatrix

/-- **Finite-`n` matrix discrepancy bound for the two-phase coupling**: after `t₁ ≥ cutoffTime`
steps of `modMonotoneMatrix` and `u₁ + t₃` steps of `magCouplingMatrix`, the probability that
magnetizations still disagree is bounded by `4 √n / (magStepVar * √u₁) + g^{t₃} / minPerronVec`.
-/
theorem sum_magCoupleTwoPhaseMatrix_mag_ne_le {m : ℕ} {sizes : Fin m → ℕ}
    (hm : 0 < m) (hpos : ∀ i, 0 < sizes i) {β : ℝ} (hβ : 0 ≤ β)
    (hυ : 0 < upsilon (partProp sizes) β) (σ σ' : Config sizes) {t₁ u₁ : ℕ}
    (ht₁ : cutoffTime (partProp sizes) β (totalVertices sizes) ≤ (t₁ : ℝ))
    (hu₁ : 16 / (3 * magStepVar hm (partProp sizes) β ^ 2) < (u₁ : ℝ)) (t₃ : ℕ) :
    ∑ q ∈ Finset.univ.filter (fun q : Config sizes × Config sizes ↦
        configToMagState sizes q.1 ≠ configToMagState sizes q.2),
      magCoupleTwoPhaseMatrix sizes β t₁ (u₁ + t₃) (σ, σ') q ≤
        4 * Real.sqrt (totalVertices sizes : ℝ) /
            (magStepVar hm (partProp sizes) β * Real.sqrt (u₁ : ℝ)) +
          perronEigenvalue (partProp sizes) (totalVertices sizes) β ^ t₃ /
            minPerronVec hm (partProp sizes) := by
  have hn := totalVertices_pos hm hpos
  have hn_pos : (0 : ℝ) < (totalVertices sizes : ℝ) := Nat.cast_pos.mpr hn
  have hp : ∀ i, 0 < partProp sizes i := fun i ↦ partProp_pos (hpos i)
  have hσ_pos : 0 < magStepVar hm (partProp sizes) β := magStepVar_pos hm hp β
  have hu₁_pos : 0 < (u₁ : ℝ) := lt_of_le_of_lt (by positivity) hu₁
  have hP₁ := (isStochasticMatrix_modMonotoneMatrix hn β).pow t₁
  let F : Finset (Config sizes × Config sizes) := Finset.univ.filter fun q ↦
    configToMagState sizes q.1 ≠ configToMagState sizes q.2
  have hsplit : ∑ q ∈ F, magCoupleTwoPhaseMatrix sizes β t₁ (u₁ + t₃) (σ, σ') q =
      ∑ r : Config sizes × Config sizes, (modMonotoneMatrix sizes β ^ t₁) (σ, σ') r *
        ∑ q ∈ F, (magCouplingMatrix sizes β ^ (u₁ + t₃)) r q := by
    simp_rw [magCoupleTwoPhaseMatrix_apply, Matrix.mul_apply, Finset.mul_sum]
    exact Finset.sum_comm
  have hphase1 : vecExpect ((modMonotoneMatrix sizes β ^ t₁) (σ, σ'))
        (fun r ↦ weightedMagDiffY sizes r.1 r.2) ≤
      Real.sqrt (totalVertices sizes : ℝ) := by
    calc vecExpect ((modMonotoneMatrix sizes β ^ t₁) (σ, σ'))
          (fun r ↦ weightedMagDiffY sizes r.1 r.2)
        ≤ perronEigenvalue (partProp sizes) (totalVertices sizes) β ^ t₁ *
            weightedMagDiffY sizes σ σ' :=
          vecExpect_pow_modMonotoneMatrix_weightedMagDiffY_le hm hpos hβ t₁ σ σ'
      _ ≤ (1 / Real.sqrt (totalVertices sizes : ℝ)) * (totalVertices sizes : ℝ) :=
          mul_le_mul (pow_perronEigenvalue_le_inv_sqrt_of_cutoffTime_le hn hβ hυ ht₁)
            (weightedMagDiffY_le_totalVertices hm hpos σ σ') (weightedMagDiffY_nonneg hpos σ σ')
            (by positivity)
      _ = Real.sqrt (totalVertices sizes : ℝ) := by
          have hsq : Real.sqrt (totalVertices sizes : ℝ) *
              Real.sqrt (totalVertices sizes : ℝ) = (totalVertices sizes : ℝ) :=
            Real.mul_self_sqrt hn_pos.le
          have hsn0 : Real.sqrt (totalVertices sizes : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
          calc (1 / Real.sqrt (totalVertices sizes : ℝ)) * (totalVertices sizes : ℝ)
              = (1 / Real.sqrt (totalVertices sizes : ℝ)) *
                  (Real.sqrt (totalVertices sizes : ℝ) * Real.sqrt (totalVertices sizes : ℝ)) := by
                rw [hsq]
            _ = Real.sqrt (totalVertices sizes : ℝ) := by field_simp [hsn0]
  have h4 : 0 ≤ 4 / (magStepVar hm (partProp sizes) β * Real.sqrt (u₁ : ℝ)) := by positivity
  rw [hsplit]
  calc ∑ r : Config sizes × Config sizes, (modMonotoneMatrix sizes β ^ t₁) (σ, σ') r *
          ∑ q ∈ F, (magCouplingMatrix sizes β ^ (u₁ + t₃)) r q
      ≤ ∑ r : Config sizes × Config sizes, (modMonotoneMatrix sizes β ^ t₁) (σ, σ') r *
          (4 * weightedMagDiffY sizes r.1 r.2 /
              (magStepVar hm (partProp sizes) β * Real.sqrt (u₁ : ℝ)) +
            perronEigenvalue (partProp sizes) (totalVertices sizes) β ^ t₃ /
              minPerronVec hm (partProp sizes)) :=
        Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left
          (sum_pow_magCouplingMatrix_mag_ne_le hm hpos hβ hυ r.1 r.2 hu₁ t₃)
          (hP₁.nonneg _ r)
    _ = (4 / (magStepVar hm (partProp sizes) β * Real.sqrt (u₁ : ℝ))) *
            vecExpect ((modMonotoneMatrix sizes β ^ t₁) (σ, σ'))
              (fun r ↦ weightedMagDiffY sizes r.1 r.2) +
          (∑ r : Config sizes × Config sizes, (modMonotoneMatrix sizes β ^ t₁) (σ, σ') r) *
            (perronEigenvalue (partProp sizes) (totalVertices sizes) β ^ t₃ /
              minPerronVec hm (partProp sizes)) := by
        simp_rw [mul_add, Finset.sum_add_distrib, vecExpect_apply, Finset.mul_sum, ← Finset.sum_mul]
        congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ (4 / (magStepVar hm (partProp sizes) β * Real.sqrt (u₁ : ℝ))) *
            Real.sqrt (totalVertices sizes : ℝ) +
          1 * (perronEigenvalue (partProp sizes) (totalVertices sizes) β ^ t₃ /
            minPerronVec hm (partProp sizes)) := by
        rw [hP₁.row_sum (σ, σ')]
        exact add_le_add (mul_le_mul_of_nonneg_left hphase1 h4) le_rfl
    _ = 4 * Real.sqrt (totalVertices sizes : ℝ) /
            (magStepVar hm (partProp sizes) β * Real.sqrt (u₁ : ℝ)) +
          perronEigenvalue (partProp sizes) (totalVertices sizes) β ^ t₃ /
            minPerronVec hm (partProp sizes) := by ring

end CombinedTwoPhaseMatrix

/-! ### 2. Two-phase path-space law, marginals, and finite-`n` `τ_mag` bound -/

section TwoPhasePathLaw

/-- One-step inhomogeneous Ionescu–Tulcea kernel switching from `modMonotoneKernel` (`n < t₁`)
to `magCouplingKernel` (`t₁ ≤ n`). -/
noncomputable def magCoupleTwoPhaseKernelStep {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) (β : ℝ) (t₁ : ℕ) (n : ℕ) :
    Kernel ((_ : ↥(Finset.Iic n)) → Config sizes × Config sizes)
      (Config sizes × Config sizes) :=
  if n < t₁ then
    (modMonotoneKernel hn β).comap (fun u ↦ u ⟨n, Finset.mem_Iic.2 le_rfl⟩)
      (measurable_pi_apply _)
  else
    (magCouplingKernel hn β).comap (fun u ↦ u ⟨n, Finset.mem_Iic.2 le_rfl⟩)
      (measurable_pi_apply _)

theorem magCoupleTwoPhaseKernelStep_def {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) (β : ℝ) (t₁ : ℕ) (n : ℕ) :
    magCoupleTwoPhaseKernelStep hn β t₁ n =
      if n < t₁ then
        (modMonotoneKernel hn β).comap (fun u ↦ u ⟨n, Finset.mem_Iic.2 le_rfl⟩)
          (measurable_pi_apply _)
      else
        (magCouplingKernel hn β).comap (fun u ↦ u ⟨n, Finset.mem_Iic.2 le_rfl⟩)
          (measurable_pi_apply _) := by rfl

instance instIsMarkovKernelMagCoupleTwoPhaseKernelStep {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) (β : ℝ) (t₁ : ℕ) (n : ℕ) :
    IsMarkovKernel (magCoupleTwoPhaseKernelStep hn β t₁ n) := by
  rw [magCoupleTwoPhaseKernelStep_def]; split_ifs <;> infer_instance

/-- Path-space probability law on `ℕ → Config sizes × Config sizes` of the two-phase
magnetization coupling started at `(σ, σ')`. -/
noncomputable def magCoupleTwoPhaseLaw {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) (β : ℝ) (t₁ : ℕ) (σ σ' : Config sizes) :
    Measure (ℕ → Config sizes × Config sizes) :=
  Kernel.trajMeasure (X := fun _ ↦ Config sizes × Config sizes)
    (Measure.dirac (σ, σ')) (magCoupleTwoPhaseKernelStep hn β t₁)

theorem magCoupleTwoPhaseLaw_def {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) (β : ℝ) (t₁ : ℕ) (σ σ' : Config sizes) :
    magCoupleTwoPhaseLaw hn β t₁ σ σ' =
      Kernel.trajMeasure (X := fun _ ↦ Config sizes × Config sizes)
        (Measure.dirac (σ, σ')) (magCoupleTwoPhaseKernelStep hn β t₁) := by rfl

instance instIsProbabilityMeasureMagCoupleTwoPhaseLaw {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) (β : ℝ) (t₁ : ℕ) (σ σ' : Config sizes) :
    IsProbabilityMeasure (magCoupleTwoPhaseLaw hn β t₁ σ σ') := by
  rw [magCoupleTwoPhaseLaw_def, Kernel.trajMeasure]
  infer_instance

private lemma kernel_map_fst_eq_glauber {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) (β : ℝ)
    (M : Matrix (Config sizes × Config sizes) (Config sizes × Config sizes) ℝ)
    (hM : IsStochasticMatrix M)
    (κ : Kernel (Config sizes × Config sizes) (Config sizes × Config sizes))
    (hκ : ∀ p q, κ p {q} = ENNReal.ofReal (M p q))
    (hsum : ∀ σ σ' τ, ∑ τ' : Config sizes, M (σ, σ') (τ, τ') = glauberMatrix sizes β σ τ)
    (p : Config sizes × Config sizes) : (κ p).map Prod.fst = glauberKernel hn β p.1 := by
  refine Measure.ext_of_singleton fun τ ↦ ?_
  rw [glauberKernel_apply_singleton, Measure.map_apply (measurable_of_finite _)
    (measurableSet_singleton τ), show Prod.fst ⁻¹' {τ} =
      ⋃ τ' : Config sizes, ({(τ, τ')} : Set _) by ext q; simp [Prod.ext_iff, eq_comm],
    measure_iUnion (fun _ _ hne ↦ Set.disjoint_singleton.mpr (by simp [hne]))
      fun _ ↦ measurableSet_singleton _, tsum_fintype]
  simp_rw [hκ]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun τ' _ ↦ hM.nonneg p (τ, τ')), hsum]

private lemma kernel_map_snd_eq_glauber {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) (β : ℝ)
    (M : Matrix (Config sizes × Config sizes) (Config sizes × Config sizes) ℝ)
    (hM : IsStochasticMatrix M)
    (κ : Kernel (Config sizes × Config sizes) (Config sizes × Config sizes))
    (hκ : ∀ p q, κ p {q} = ENNReal.ofReal (M p q))
    (hsum : ∀ σ σ' τ', ∑ τ : Config sizes, M (σ, σ') (τ, τ') = glauberMatrix sizes β σ' τ')
    (p : Config sizes × Config sizes) : (κ p).map Prod.snd = glauberKernel hn β p.2 := by
  refine Measure.ext_of_singleton fun τ' ↦ ?_
  rw [glauberKernel_apply_singleton, Measure.map_apply (measurable_of_finite _)
    (measurableSet_singleton τ'), show Prod.snd ⁻¹' {τ'} =
      ⋃ τ : Config sizes, ({(τ, τ')} : Set _) by ext q; simp [Prod.ext_iff, eq_comm],
    measure_iUnion (fun _ _ hne ↦ Set.disjoint_singleton.mpr (by simp [hne]))
      fun _ ↦ measurableSet_singleton _, tsum_fintype]
  simp_rw [hκ]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun τ _ ↦ hM.nonneg p (τ, τ')), hsum]

private lemma magCoupleTwoPhaseLaw_map_eval_zero {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) (β : ℝ) (t₁ : ℕ) (σ σ' : Config sizes) :
    (magCoupleTwoPhaseLaw hn β t₁ σ σ').map (fun ω ↦ ω 0) = Measure.dirac (σ, σ') := by
  have hcomp : (fun ω : ℕ → Config sizes × Config sizes ↦ ω 0) =
      (fun u : ((_ : ↥(Finset.Iic (0 : ℕ))) → Config sizes × Config sizes) ↦
        u ⟨0, Finset.mem_Iic.2 le_rfl⟩) ∘ Preorder.frestrictLe 0 := rfl
  have hid : (fun u : ((_ : ↥(Finset.Iic (0 : ℕ))) → Config sizes × Config sizes) ↦
        u ⟨0, Finset.mem_Iic.2 le_rfl⟩) ∘
      (MeasurableEquiv.piUnique fun _ : ↥(Finset.Iic (0 : ℕ)) ↦
        Config sizes × Config sizes).symm = id := by
    funext a; simp [MeasurableEquiv.piUnique, Equiv.piUnique, uniqueElim_const]
  have hfrestrict : (magCoupleTwoPhaseLaw hn β t₁ σ σ').map (Preorder.frestrictLe 0) =
      (Measure.dirac (σ, σ')).map (MeasurableEquiv.piUnique
        fun _ : ↥(Finset.Iic (0 : ℕ)) ↦ Config sizes × Config sizes).symm := by
    rw [magCoupleTwoPhaseLaw_def, Kernel.trajMeasure,
      Measure.map_comp _ _ (Preorder.measurable_frestrictLe _),
      Kernel.traj_map_frestrictLe, Kernel.partialTraj_self, Measure.id_comp]
  calc (magCoupleTwoPhaseLaw hn β t₁ σ σ').map (fun ω ↦ ω 0)
      = (magCoupleTwoPhaseLaw hn β t₁ σ σ').map
          ((fun u : ((_ : ↥(Finset.Iic (0 : ℕ))) → Config sizes × Config sizes) ↦
            u ⟨0, Finset.mem_Iic.2 le_rfl⟩) ∘ Preorder.frestrictLe 0) := by rw [hcomp]
    _ = ((magCoupleTwoPhaseLaw hn β t₁ σ σ').map (Preorder.frestrictLe 0)).map
          (fun u : ((_ : ↥(Finset.Iic (0 : ℕ))) → Config sizes × Config sizes) ↦
            u ⟨0, Finset.mem_Iic.2 le_rfl⟩) :=
        (Measure.map_map (measurable_pi_apply _) (Preorder.measurable_frestrictLe 0)).symm
    _ = Measure.dirac (σ, σ') := by
        rw [hfrestrict, Measure.map_map (by fun_prop) (MeasurableEquiv.measurable _), hid,
          Measure.map_id]

private lemma magCoupleTwoPhaseLaw_marginal_of_proj {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) (β : ℝ) (t₁ : ℕ) (σ σ' : Config sizes)
    (proj : Config sizes × Config sizes → Config sizes)
    (hmod : ∀ p, (modMonotoneKernel hn β p).map proj = glauberKernel hn β (proj p))
    (hmag : ∀ p, (magCouplingKernel hn β p).map proj = glauberKernel hn β (proj p)) :
    (magCoupleTwoPhaseLaw hn β t₁ σ σ').map (fun ω n ↦ proj (ω n)) =
      markovChainLaw (Measure.dirac (proj (σ, σ'))) (glauberKernel hn β) := by
  let P := magCoupleTwoPhaseLaw hn β t₁ σ σ'
  let π : (ℕ → Config sizes × Config sizes) → (ℕ → Config sizes) := fun ω n ↦ proj (ω n)
  have hπ : Measurable π := by fun_prop
  refine Measure.eq_markovChainLaw (Measure.dirac (proj (σ, σ'))) (glauberKernel hn β) ?_ fun n ↦ ?_
  · rw [Measure.map_map (measurable_pi_apply 0) hπ]
    change (P.map (proj ∘ fun ω ↦ ω 0)) = Measure.dirac (proj (σ, σ'))
    rw [← Measure.map_map (μ := P) (measurable_of_finite _) (measurable_pi_apply 0),
      magCoupleTwoPhaseLaw_map_eval_zero, Measure.map_dirac (σ, σ')]
  · let f : ((_ : ↥(Finset.Iic n)) → Config sizes × Config sizes) → Fin (n + 1) → Config sizes :=
      fun u i ↦ proj (u ⟨i.1, Finset.mem_Iic.2 (Nat.lt_succ_iff.1 i.2)⟩)
    have hf : Measurable f := by fun_prop
    have hproj_meas : Measurable proj := measurable_of_finite _
    have hlast : Measurable fun w : Fin (n + 1) → Config sizes ↦ w (Fin.last n) :=
      measurable_pi_apply (Fin.last n)
    have hjoint_traj : (P.map (Preorder.frestrictLe n)) ⊗ₘ magCoupleTwoPhaseKernelStep hn β t₁ n =
        P.map (fun x ↦ (Preorder.frestrictLe n x, x (n + 1))) := by
      dsimp only [P]; rw [magCoupleTwoPhaseLaw_def]
      exact Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure_of_sFinite n
    have hjoint_lhs : (P.map π).map (fun x ↦ ((fun i : Fin (n + 1) ↦ x i.1), x (n + 1))) =
        ((P.map (Preorder.frestrictLe n)) ⊗ₘ magCoupleTwoPhaseKernelStep hn β t₁ n).map
          (Prod.map f proj) := by
      rw [hjoint_traj, Measure.map_map (by fun_prop) hπ,
        Measure.map_map (hf.prodMap hproj_meas) (by fun_prop)]
      rfl
    have hpref_eq : (P.map π).map (fun x (i : Fin (n + 1)) ↦ x i.1) =
        (P.map (Preorder.frestrictLe n)).map f := by
      rw [Measure.map_map (by fun_prop) hπ, Measure.map_map hf (Preorder.measurable_frestrictLe n)]
      rfl
    rw [hjoint_lhs, hpref_eq]
    refine Measure.ext_prod fun {A B} hA hB ↦ ?_
    have hpre_prod : Prod.map f proj ⁻¹' (A ×ˢ B) = (f ⁻¹' A) ×ˢ (proj ⁻¹' B) := by
      ext ⟨u, v⟩; simp
    rw [Measure.map_apply (hf.prodMap hproj_meas) (hA.prod hB), hpre_prod,
      Measure.compProd_apply_prod (hA.preimage hf) (hB.preimage hproj_meas),
      Measure.compProd_apply_prod hA hB,
      setLIntegral_map hA (Kernel.measurable_coe _ hB) hf]
    refine setLIntegral_congr_fun (hA.preimage hf) fun u _ ↦ ?_
    have hstep_map : (magCoupleTwoPhaseKernelStep hn β t₁ n u).map proj =
        glauberKernel hn β (f u (Fin.last n)) := by
      rw [magCoupleTwoPhaseKernelStep_def]; split_ifs
      · rw [Kernel.comap_apply]; exact hmod _
      · rw [Kernel.comap_apply]; exact hmag _
    rw [← Measure.map_apply hproj_meas hB, hstep_map, Kernel.comap_apply]

/-- **Exact Glauber marginals for `magCoupleTwoPhaseLaw`**. -/
theorem magCoupleTwoPhaseLaw_marginals {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) (β : ℝ) (t₁ : ℕ) (σ σ' : Config sizes) :
    (magCoupleTwoPhaseLaw hn β t₁ σ σ').map (fun ω n ↦ (ω n).1) =
        markovChainLaw (Measure.dirac σ) (glauberKernel hn β) ∧
      (magCoupleTwoPhaseLaw hn β t₁ σ σ').map (fun ω n ↦ (ω n).2) =
        markovChainLaw (Measure.dirac σ') (glauberKernel hn β) :=
  ⟨magCoupleTwoPhaseLaw_marginal_of_proj hn β t₁ σ σ' Prod.fst
      (kernel_map_fst_eq_glauber hn β _ (isStochasticMatrix_modMonotoneMatrix hn β) _
        (modMonotoneKernel_apply_singleton hn β) (sum_modMonotoneMatrix_snd_eq_glauberMatrix hn β))
      (kernel_map_fst_eq_glauber hn β _ (isStochasticMatrix_magCouplingMatrix hn β) _
        (magCouplingKernel_apply_singleton hn β) (sum_magCouplingMatrix_snd_eq_glauberMatrix hn β)),
    magCoupleTwoPhaseLaw_marginal_of_proj hn β t₁ σ σ' Prod.snd
      (kernel_map_snd_eq_glauber hn β _ (isStochasticMatrix_modMonotoneMatrix hn β) _
        (modMonotoneKernel_apply_singleton hn β) (sum_modMonotoneMatrix_fst_eq_glauberMatrix hn β))
      (kernel_map_snd_eq_glauber hn β _ (isStochasticMatrix_magCouplingMatrix hn β) _
        (magCouplingKernel_apply_singleton hn β) (sum_magCouplingMatrix_fst_eq_glauberMatrix hn β))⟩

private lemma magCoupleTwoPhaseLaw_map_eval_succ_of_eq {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) (β : ℝ) (t₁ n : ℕ) (σ σ' : Config sizes)
    (κ : Kernel (Config sizes × Config sizes) (Config sizes × Config sizes)) [IsMarkovKernel κ]
    (hstep : magCoupleTwoPhaseKernelStep hn β t₁ n =
      κ.comap (fun u : ((_ : ↥(Finset.Iic n)) → Config sizes × Config sizes) ↦
        u ⟨n, Finset.mem_Iic.2 le_rfl⟩) (measurable_pi_apply _)) :
    (magCoupleTwoPhaseLaw hn β t₁ σ σ').map (fun ω ↦ ω (n + 1)) =
      κ ∘ₘ ((magCoupleTwoPhaseLaw hn β t₁ σ σ').map fun ω ↦ ω n) := by
  let P := magCoupleTwoPhaseLaw hn β t₁ σ σ'
  let evalN : ((_ : ↥(Finset.Iic n)) → Config sizes × Config sizes) →
      Config sizes × Config sizes := fun u ↦ u ⟨n, Finset.mem_Iic.2 le_rfl⟩
  have hevalN : Measurable evalN := measurable_pi_apply _
  have hjoint : (P.map (Preorder.frestrictLe n)) ⊗ₘ magCoupleTwoPhaseKernelStep hn β t₁ n =
      P.map (fun ω ↦ (Preorder.frestrictLe n ω, ω (n + 1))) := by
    dsimp only [P]; rw [magCoupleTwoPhaseLaw_def]
    exact Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure_of_sFinite n
  have hmap_pair : P.map (fun ω ↦ (ω n, ω (n + 1))) = (P.map fun ω ↦ ω n) ⊗ₘ κ := by
    calc P.map (fun ω ↦ (ω n, ω (n + 1)))
        = (P.map (fun ω ↦ (Preorder.frestrictLe n ω, ω (n + 1)))).map
            (Prod.map evalN id) := by
          rw [Measure.map_map (hevalN.prodMap measurable_id) (by fun_prop)]; rfl
      _ = ((P.map (Preorder.frestrictLe n)) ⊗ₘ (κ.comap evalN hevalN)).map
            (Prod.map evalN id) := by rw [← hjoint, hstep]
      _ = ((P.map (Preorder.frestrictLe n)).map evalN) ⊗ₘ κ :=
          Measure.map_prodMap_compProd_comap _ _ hevalN
      _ = (P.map fun ω ↦ ω n) ⊗ₘ κ := by
          rw [Measure.map_map hevalN (Preorder.measurable_frestrictLe n)]; rfl
  change P.map (fun ω ↦ ω (n + 1)) = ((P.map fun ω ↦ ω n).bind ⇑κ)
  rw [← Measure.snd_compProd, ← hmap_pair, Measure.snd_map_prodMk₀]
  exacts [(measurable_pi_apply n).aemeasurable, (measurable_pi_apply (n + 1)).aemeasurable]

private lemma magCoupleTwoPhaseLaw_map_eval {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) (β : ℝ) (t₁ n : ℕ) (σ σ' : Config sizes)
    (q : Config sizes × Config sizes) :
    (magCoupleTwoPhaseLaw hn β t₁ σ σ').map (fun ω ↦ ω n) {q} =
      ENNReal.ofReal
        ((if n ≤ t₁ then modMonotoneMatrix sizes β ^ n
          else modMonotoneMatrix sizes β ^ t₁ * magCouplingMatrix sizes β ^ (n - t₁))
            (σ, σ') q) := by
  induction n generalizing q with
  | zero =>
    rw [magCoupleTwoPhaseLaw_map_eval_zero, Measure.dirac_apply' _ (measurableSet_singleton q)]
    simp only [Nat.zero_le, ↓reduceIte, pow_zero]
    by_cases hq : q = (σ, σ')
    · subst hq; simp
    · simp [hq, Matrix.one_apply_ne (Ne.symm hq)]
  | succ n ih =>
    by_cases hlt : n < t₁
    · have hsucc : (magCoupleTwoPhaseLaw hn β t₁ σ σ').map (fun ω ↦ ω (n + 1)) =
          modMonotoneKernel hn β ∘ₘ ((magCoupleTwoPhaseLaw hn β t₁ σ σ').map fun ω ↦ ω n) :=
        magCoupleTwoPhaseLaw_map_eval_succ_of_eq hn β t₁ n σ σ' (modMonotoneKernel hn β) (by
          rw [magCoupleTwoPhaseKernelStep_def, ite_eq_left_iff.mpr (fun h ↦ (h hlt).elim)])
      rw [hsucc, Measure.bind_apply (measurableSet_singleton q) (Kernel.aemeasurable _),
        lintegral_fintype]
      simp_rw [ih, ite_eq_left_iff.mpr (fun (h : ¬ n ≤ t₁) ↦ (h hlt.le).elim),
        ite_eq_left_iff.mpr (fun (h : ¬ n + 1 ≤ t₁) ↦ (h hlt).elim)]
      have hnn : ∀ p, 0 ≤ (modMonotoneMatrix sizes β ^ n) (σ, σ') p *
          modMonotoneMatrix sizes β p q := fun p ↦
        mul_nonneg (((isStochasticMatrix_modMonotoneMatrix hn β).pow n).nonneg _ p)
          ((isStochasticMatrix_modMonotoneMatrix hn β).nonneg p q)
      have hsum_eq : (∑ p : Config sizes × Config sizes,
            ENNReal.ofReal (modMonotoneMatrix sizes β p q) *
              ENNReal.ofReal ((modMonotoneMatrix sizes β ^ n) (σ, σ') p)) =
          ENNReal.ofReal ((modMonotoneMatrix sizes β ^ (n + 1)) (σ, σ') q) := by
        rw [pow_succ, Matrix.mul_apply, ENNReal.ofReal_sum_of_nonneg (fun p _ ↦ hnn p)]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [mul_comm, ← ENNReal.ofReal_mul
          (((isStochasticMatrix_modMonotoneMatrix hn β).pow n).nonneg _ p)]
      simpa only [modMonotoneKernel_apply_singleton] using hsum_eq
    · have hsucc : (magCoupleTwoPhaseLaw hn β t₁ σ σ').map (fun ω ↦ ω (n + 1)) =
          magCouplingKernel hn β ∘ₘ ((magCoupleTwoPhaseLaw hn β t₁ σ σ').map fun ω ↦ ω n) :=
        magCoupleTwoPhaseLaw_map_eval_succ_of_eq hn β t₁ n σ σ' (magCouplingKernel hn β) (by
          rw [magCoupleTwoPhaseKernelStep_def, ite_eq_right_iff.mpr (fun h ↦ (hlt h).elim)])
      have hnot1 : ¬ n + 1 ≤ t₁ := by omega
      have hge : t₁ ≤ n := not_lt.mp hlt
      rw [hsucc, Measure.bind_apply (measurableSet_singleton q) (Kernel.aemeasurable _),
        lintegral_fintype]
      simp_rw [ih, ite_eq_right_iff.mpr (fun h ↦ (hnot1 h).elim)]
      rcases eq_or_lt_of_le hge with h_eq | hgt
      · have hle_n : n ≤ t₁ := h_eq.ge
        rw [ite_eq_left_iff.mpr (fun (h : ¬ n ≤ t₁) ↦ (h hle_n).elim), h_eq,
          Nat.add_sub_cancel_left, pow_one]
        have hnn : ∀ p, 0 ≤ (modMonotoneMatrix sizes β ^ n) (σ, σ') p *
            magCouplingMatrix sizes β p q := fun p ↦
          mul_nonneg (((isStochasticMatrix_modMonotoneMatrix hn β).pow n).nonneg _ p)
            ((isStochasticMatrix_magCouplingMatrix hn β).nonneg p q)
        have hsum_eq : (∑ p : Config sizes × Config sizes,
              ENNReal.ofReal (magCouplingMatrix sizes β p q) *
                ENNReal.ofReal ((modMonotoneMatrix sizes β ^ n) (σ, σ') p)) =
            ENNReal.ofReal
              ((modMonotoneMatrix sizes β ^ n * magCouplingMatrix sizes β) (σ, σ') q) := by
          rw [Matrix.mul_apply, ENNReal.ofReal_sum_of_nonneg (fun p _ ↦ hnn p)]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [mul_comm, ← ENNReal.ofReal_mul
            (((isStochasticMatrix_modMonotoneMatrix hn β).pow n).nonneg _ p)]
        simpa only [magCouplingKernel_apply_singleton] using hsum_eq
      · have hnot0 : ¬ n ≤ t₁ := by omega
        have hsub : n + 1 - t₁ = (n - t₁) + 1 := by omega
        simp only [hnot0, ↓reduceIte, hsub]
        let A := modMonotoneMatrix sizes β ^ t₁ * magCouplingMatrix sizes β ^ (n - t₁)
        have hA := ((isStochasticMatrix_modMonotoneMatrix hn β).pow t₁).mul
          ((isStochasticMatrix_magCouplingMatrix hn β).pow (n - t₁))
        have hnn : ∀ p, 0 ≤ A (σ, σ') p * magCouplingMatrix sizes β p q := fun p ↦
          mul_nonneg (hA.nonneg _ p) ((isStochasticMatrix_magCouplingMatrix hn β).nonneg p q)
        have hsum_eq : (∑ p : Config sizes × Config sizes,
              ENNReal.ofReal (magCouplingMatrix sizes β p q) * ENNReal.ofReal (A (σ, σ') p)) =
            ENNReal.ofReal
              ((modMonotoneMatrix sizes β ^ t₁ *
                magCouplingMatrix sizes β ^ ((n - t₁) + 1)) (σ, σ') q) := by
          rw [pow_succ, ← Matrix.mul_assoc]
          change _ = ENNReal.ofReal ((A * magCouplingMatrix sizes β) (σ, σ') q)
          rw [Matrix.mul_apply, ENNReal.ofReal_sum_of_nonneg (fun p _ ↦ hnn p)]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [mul_comm, ← ENNReal.ofReal_mul (hA.nonneg _ p)]
        simpa only [magCouplingKernel_apply_singleton] using hsum_eq

/-- Time-`(t₁ + t₂)` marginal mass under `magCoupleTwoPhaseLaw` equals
`magCoupleTwoPhaseMatrix sizes β t₁ t₂`. -/
theorem magCoupleTwoPhaseLaw_eval_add {m : ℕ} {sizes : Fin m → ℕ}
    (hn : 0 < totalVertices sizes) (β : ℝ) (t₁ t₂ : ℕ) (σ σ' : Config sizes)
    (q : Config sizes × Config sizes) :
    (magCoupleTwoPhaseLaw hn β t₁ σ σ').map (fun ω ↦ ω (t₁ + t₂)) {q} =
      ENNReal.ofReal (magCoupleTwoPhaseMatrix sizes β t₁ t₂ (σ, σ') q) := by
  rw [magCoupleTwoPhaseLaw_map_eval]
  by_cases hle : t₁ + t₂ ≤ t₁
  · have ht2 : t₂ = 0 := by omega
    subst ht2; simp [magCoupleTwoPhaseMatrix_apply]
  · simp [hle, magCoupleTwoPhaseMatrix_apply]

/-- **Path-space finite-`n` magnetization coalescing tail bound**: for
`τ_mag = min {t ≥ 0 : configToMagState (ω t).1 = configToMagState (ω t).2}` under
`magCoupleTwoPhaseLaw hn β t₁ σ σ'`, if `t₁ ≥ cutoffTime` and `16 / (3 * magStepVar ^ 2) < u₁`,
then `ℙ(t₁ + u₁ + t₃ < τ_mag) ≤ 4 √n / (magStepVar * √u₁) + g^{t₃} / minPerronVec`. -/
theorem prob_tauMag_gt_le {m : ℕ} {sizes : Fin m → ℕ}
    (hm : 0 < m) (hpos : ∀ i, 0 < sizes i) {β : ℝ} (hβ : 0 ≤ β)
    (hυ : 0 < upsilon (partProp sizes) β) (σ σ' : Config sizes) {t₁ u₁ : ℕ}
    (ht₁ : cutoffTime (partProp sizes) β (totalVertices sizes) ≤ (t₁ : ℝ))
    (hu₁ : 16 / (3 * magStepVar hm (partProp sizes) β ^ 2) < (u₁ : ℝ)) (t₃ : ℕ) :
    (magCoupleTwoPhaseLaw (totalVertices_pos hm hpos) β t₁ σ σ').real
        {ω | ((t₁ + (u₁ + t₃) : ℕ) : WithTop ℕ) <
          hittingAfter (fun t ω ↦
            decide (configToMagState sizes (ω t).1 = configToMagState sizes (ω t).2))
            {true} 0 ω} ≤
      4 * Real.sqrt (totalVertices sizes : ℝ) /
          (magStepVar hm (partProp sizes) β * Real.sqrt (u₁ : ℝ)) +
        perronEigenvalue (partProp sizes) (totalVertices sizes) β ^ t₃ /
          minPerronVec hm (partProp sizes) := by
  classical
  have hn := totalVertices_pos hm hpos
  let F : Finset (Config sizes × Config sizes) := Finset.univ.filter fun q ↦
    configToMagState sizes q.1 ≠ configToMagState sizes q.2
  have hsub : {ω : ℕ → Config sizes × Config sizes |
        ((t₁ + (u₁ + t₃) : ℕ) : WithTop ℕ) <
          hittingAfter (fun t ω ↦
            decide (configToMagState sizes (ω t).1 = configToMagState sizes (ω t).2))
            {true} 0 ω} ⊆
      (fun ω ↦ ω (t₁ + (u₁ + t₃))) ⁻¹' (F : Set _) := by
    intro ω hlt
    simp only [Set.mem_preimage, Finset.mem_coe, F, Finset.mem_filter, Finset.mem_univ, true_and]
    intro heq
    have hle := hittingAfter_le_of_mem
      (u := fun t (ω : ℕ → Config sizes × Config sizes) ↦
        decide (configToMagState sizes (ω t).1 = configToMagState sizes (ω t).2))
      (s := {true}) (n := 0) (ω := ω) (i := t₁ + (u₁ + t₃)) (Nat.zero_le _)
      (by simpa [Set.mem_singleton_iff, decide_eq_true_eq] using heq)
    exact (not_le_of_gt hlt) hle
  calc (magCoupleTwoPhaseLaw hn β t₁ σ σ').real _
      ≤ (magCoupleTwoPhaseLaw hn β t₁ σ σ').real
          ((fun ω ↦ ω (t₁ + (u₁ + t₃))) ⁻¹' (F : Set _)) :=
        measureReal_mono hsub
    _ = ∑ q ∈ F, magCoupleTwoPhaseMatrix sizes β t₁ (u₁ + t₃) (σ, σ') q := by
        have hset : (F : Set (Config sizes × Config sizes)) = ⋃ q ∈ F, ({q} : Set _) := by
          ext q; simp
        rw [Measure.real_def, ← Measure.map_apply (measurable_pi_apply _) .of_discrete, hset,
          measure_biUnion_finset (fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne)
            (fun _ _ ↦ measurableSet_singleton _),
          ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [magCoupleTwoPhaseLaw_eval_add, ENNReal.toReal_ofReal
          ((isStochasticMatrix_magCoupleTwoPhaseMatrix hn β t₁ (u₁ + t₃)).nonneg _ q)]
    _ ≤ _ := sum_magCoupleTwoPhaseMatrix_mag_ne_le hm hpos hβ hυ σ σ' ht₁ hu₁ t₃

end TwoPhasePathLaw

/-! ### 3. Continuity on `canonicalSizes` and Lemma `\thlabel{magcoupling}` -/

section CanonicalSizesMagCouplingTail

theorem minProp_eq_partPropMin {m : ℕ} (hm : 0 < m) (p : Fin m → ℝ) :
    minProp hm p = partPropMin hm p := by
  refine le_antisymm ?_ ?_
  · rw [partPropMin_def]; exact Finset.le_inf' _ _ fun i _ ↦ minProp_le hm p i
  · rw [le_minProp_iff]; intro i; exact partPropMin_le hm p i

theorem minPerronVec_eq_perronLeftMin {m : ℕ} (hm : 0 < m) (p : Fin m → ℝ) :
    minPerronVec hm p = perronLeftMin hm p := by
  rw [minPerronVec_def, minProp_eq_partPropMin, partPropMin_def, perronLeftMin_def]

/-- Continuity of `minProp` along any family `q` converging coordinatewise to `p`. -/
theorem tendsto_minProp {α : Type*} {l : Filter α} {m : ℕ} (hm : 0 < m)
    {p : Fin m → ℝ} {q : α → Fin m → ℝ}
    (hq : ∀ i, Tendsto (fun r ↦ q r i) l (𝓝 (p i))) :
    Tendsto (fun r ↦ minProp hm (q r)) l (𝓝 (minProp hm p)) := by
  simp_rw [minProp_eq_partPropMin]; exact tendsto_partPropMin hm hq

/-- Continuity of `minPerronVec` along any family `q` converging to a strictly positive `p`. -/
theorem tendsto_minPerronVec {α : Type*} {l : Filter α} {m : ℕ} (hm : 0 < m)
    {p : Fin m → ℝ} {q : α → Fin m → ℝ} (hp : ∀ i, 0 < p i)
    (hq : ∀ i, Tendsto (fun r ↦ q r i) l (𝓝 (p i))) :
    Tendsto (fun r ↦ minPerronVec hm (q r)) l (𝓝 (minPerronVec hm p)) := by
  simp_rw [minPerronVec_eq_perronLeftMin]; exact tendsto_perronLeftMin hm hp hq

/-- Continuity of `magStepVar` along any family `q` converging to a strictly positive `p`. -/
theorem tendsto_magStepVar {α : Type*} {l : Filter α} {m : ℕ} (hm : 0 < m)
    {p : Fin m → ℝ} {q : α → Fin m → ℝ} (hp : ∀ i, 0 < p i)
    (hq : ∀ i, Tendsto (fun r ↦ q r i) l (𝓝 (p i))) (β : ℝ) :
    Tendsto (fun r ↦ magStepVar hm (q r) β) l (𝓝 (magStepVar hm p β)) := by
  have hmin := tendsto_minProp hm hq
  have hamin := tendsto_minPerronVec hm hp hq
  have hrminus_cont : Continuous (rMinus β) := by
    have hfn : rMinus β = fun x ↦ Real.exp (-(β * x)) / (Real.exp (β * x) + Real.exp (-(β * x))) :=
      funext fun x ↦ rMinus_eq_exp_div β x
    rw [hfn]
    refine Continuous.div (by fun_prop) (by fun_prop) fun x ↦
      (add_pos (Real.exp_pos _) (Real.exp_pos _)).ne'
  have hr : Tendsto (fun r ↦ rMinus β (1 - minProp hm (q r))) l
      (𝓝 (rMinus β (1 - minProp hm p))) :=
    hrminus_cont.continuousAt.tendsto.comp (tendsto_const_nhds.sub hmin)
  simp_rw [magStepVar_def]
  exact ((hmin.sqrt.mul hr).mul hamin)

/-- **Lemma `\thlabel{magcoupling}` (`arXiv:2102.05279`)**: for `0 < m`, strictly positive block
proportions `p` summing to `1`, and high temperature `0 ≤ β` (`0 < upsilon p β`), there exist
constants `C > 0` and `γ₀ > 0` (independent of `n, σ, σ'`) such that for every `γ ≥ γ₀`,
eventually in `n : ℕ`, there exist `t₁, t₂ : ℕ` with `t₁ + t₂ = ⌊cutoffTime p β n + γ * n⌋₊`
such that uniformly over all initial pairs `(σ, σ')` on `canonicalSizes p n`, both the two-phase
matrix magnetization-disagreement probability and the path-space stopping-time tail
`ℙ(t₁ + t₂ < τ_mag)` are at most `C / √γ`. -/
theorem exists_magCoupling_tail_canonicalSizes {m : ℕ} (hm : 0 < m)
    {p : Fin m → ℝ} (hp : ∀ i, 0 < p i) (hp_sum : ∑ i : Fin m, p i = 1)
    {β : ℝ} (hβ : 0 ≤ β) (hυ : 0 < upsilon p β) :
    ∃ C > 0, ∃ γ₀ > 0, ∀ γ ≥ γ₀, ∀ᶠ n : ℕ in atTop,
      (∀ i : Fin m, 0 < canonicalSizes p n i) ∧
      ∃ t₁ t₂ : ℕ, t₁ + t₂ = ⌊cutoffTime p β n + γ * (n : ℝ)⌋₊ ∧
        ∀ σ σ' : Config (canonicalSizes p n),
          (∑ q ∈ Finset.univ.filter (fun q : Config (canonicalSizes p n) ×
              Config (canonicalSizes p n) ↦
                configToMagState (canonicalSizes p n) q.1 ≠
                  configToMagState (canonicalSizes p n) q.2),
            magCoupleTwoPhaseMatrix (canonicalSizes p n) β t₁ t₂ (σ, σ') q ≤
              C / Real.sqrt γ) ∧
          ∀ (hn_pos : 0 < totalVertices (canonicalSizes p n)),
            (magCoupleTwoPhaseLaw hn_pos β t₁ σ σ').real
                {ω | ((t₁ + t₂ : ℕ) : WithTop ℕ) <
                  hittingAfter (fun t ω ↦
                    decide (configToMagState (canonicalSizes p n) (ω t).1 =
                      configToMagState (canonicalSizes p n) (ω t).2)) {true} 0 ω} ≤
              C / Real.sqrt γ := by
  have hp_nn : ∀ i, 0 ≤ p i := fun i ↦ (hp i).le
  let σ₀ : ℝ := magStepVar hm p β
  let a₀ : ℝ := minPerronVec hm p
  let υ₀ : ℝ := upsilon p β
  have hσ₀ : 0 < σ₀ := magStepVar_pos hm hp β
  have ha₀ : 0 < a₀ := minPerronVec_pos hm hp
  have hυ₀ : 0 < υ₀ := hυ
  let C : ℝ := 8 * Real.sqrt 6 / σ₀ + 24 / (a₀ * υ₀)
  have hC_pos : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC_pos, 1, zero_lt_one, fun γ hγ ↦ ?_⟩
  have hγ_pos : 0 < γ := lt_of_lt_of_le zero_lt_one hγ
  have hsqrtγ_pos : 0 < Real.sqrt γ := Real.sqrt_pos.mpr hγ_pos
  have hp_tend := fun i ↦ tendsto_partProp_canonicalSizes hp_nn hp_sum i
  have hev_σ : ∀ᶠ n : ℕ in atTop, σ₀ / 2 ≤ magStepVar hm (partProp (canonicalSizes p n)) β :=
    (tendsto_magStepVar hm hp hp_tend β).eventually (Ici_mem_nhds (half_lt_self hσ₀))
  have hev_a : ∀ᶠ n : ℕ in atTop, a₀ / 2 ≤ minPerronVec hm (partProp (canonicalSizes p n)) :=
    (tendsto_minPerronVec hm hp hp_tend).eventually (Ici_mem_nhds (half_lt_self ha₀))
  have hev_υ : ∀ᶠ n : ℕ in atTop, υ₀ / 2 ≤ upsilon (partProp (canonicalSizes p n)) β :=
    (tendsto_upsilon hp hp_tend β).eventually (Ici_mem_nhds (half_lt_self hυ₀))
  obtain ⟨C_log, hC_log_nn, hev_cut⟩ :=
    eventually_abs_cutoffTime_canonicalSizes_sub_le hm hp hp_sum hυ
  have hlog_div : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hev_log : ∀ᶠ n : ℕ in atTop,
      C_log * Real.log (n : ℝ) + 3 ≤ (γ / 3) * (n : ℝ) := by
    have hev_small : ∀ᶠ n : ℕ in atTop, Real.log (n : ℝ) / (n : ℝ) ≤ γ / (6 * (C_log + 1)) :=
      hlog_div.eventually (Iic_mem_nhds (by positivity))
    obtain ⟨N₁, hN₁⟩ := exists_nat_ge (18 / γ)
    filter_upwards [eventually_ge_atTop (max N₁ 1), hev_small] with n hn_ge hsmall
    have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn_ge
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hN1_le : 18 / γ ≤ (n : ℝ) :=
      hN₁.trans (Nat.cast_le.mpr (le_trans (le_max_left _ _) hn_ge))
    have h3_le : (3 : ℝ) ≤ (γ / 6) * (n : ℝ) := by
      have := (div_le_iff₀ hγ_pos).mp hN1_le; linarith
    have hC_pos1 : 0 < C_log + 1 := by linarith
    have hlog_mul : Real.log (n : ℝ) ≤ (γ / (6 * (C_log + 1))) * (n : ℝ) :=
      (div_le_iff₀ hn_pos).mp hsmall
    have hC_log_mul : C_log * Real.log (n : ℝ) ≤ (γ / 6) * (n : ℝ) := by
      calc C_log * Real.log (n : ℝ)
          ≤ C_log * ((γ / (6 * (C_log + 1))) * (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hlog_mul hC_log_nn
        _ = (C_log / (C_log + 1)) * ((γ / 6) * (n : ℝ)) := by field_simp
        _ ≤ 1 * ((γ / 6) * (n : ℝ)) := by
            refine mul_le_mul_of_nonneg_right ((div_le_one hC_pos1).mpr (by linarith)) ?_
            positivity
        _ = (γ / 6) * (n : ℝ) := one_mul _
    linarith
  have hev_u1_lb : ∀ᶠ n : ℕ in atTop,
      max (16 / (3 * (σ₀ / 2) ^ 2) + 1) 6 ≤ (γ / 6) * (n : ℝ) := by
    obtain ⟨N₂, hN₂⟩ := exists_nat_ge ((max (16 / (3 * (σ₀ / 2) ^ 2) + 1) 6) / (γ / 6))
    filter_upwards [eventually_ge_atTop N₂] with n hn
    have hn_cast : (N₂ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    exact ((div_le_iff₀ (show 0 < γ / 6 by positivity)).mp (hN₂.trans hn_cast)).trans_eq
      (mul_comm _ _)
  filter_upwards [eventually_ge_atTop 1, eventually_canonicalSizes_pos hp hp_sum,
    hev_σ, hev_a, hev_υ, hev_cut, hev_log, hev_u1_lb] with
    n hn1 hpos_n hσ_n ha_n hυ_n hcut_n hlog_n hu1_lb
  have htot_eq : totalVertices (canonicalSizes p n) = n :=
    totalVertices_canonicalSizes hm hp_nn hp_sum n
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hυ_n_pos : 0 < upsilon (partProp (canonicalSizes p n)) β :=
    lt_of_lt_of_le (half_pos hυ₀) hυ_n
  have hσ_n_pos : 0 < magStepVar hm (partProp (canonicalSizes p n)) β :=
    lt_of_lt_of_le (half_pos hσ₀) hσ_n
  let sizes_n := canonicalSizes p n
  let T : ℕ := ⌊cutoffTime p β n + γ * (n : ℝ)⌋₊
  let t₁ : ℕ := ⌈cutoffTime (partProp sizes_n) β n⌉₊
  let u₁ : ℕ := ⌊(γ / 3) * (n : ℝ)⌋₊
  have hcut_nn : 0 ≤ cutoffTime p β n := by
    rw [cutoffTime_def]
    have : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
    positivity
  have ht1_ge : cutoffTime (partProp sizes_n) β (totalVertices sizes_n) ≤ (t₁ : ℝ) := by
    rw [htot_eq]; exact Nat.le_ceil _
  have ht1_lt : (t₁ : ℝ) < cutoffTime p β n + (γ / 3) * (n : ℝ) - 2 := by
    have hceil : (t₁ : ℝ) < max (cutoffTime (partProp sizes_n) β n) 0 + 1 := by
      by_cases hcn : 0 ≤ cutoffTime (partProp sizes_n) β n
      · rw [max_eq_left hcn]; exact Nat.ceil_lt_add_one hcn
      · have h0 : t₁ = 0 := Nat.ceil_eq_zero.mpr (le_of_not_ge hcn)
        rw [h0, Nat.cast_zero, max_eq_right (le_of_not_ge hcn), zero_add]; exact zero_lt_one
    have hle_max : max (cutoffTime (partProp sizes_n) β n) 0 ≤
        cutoffTime p β n + C_log * Real.log (n : ℝ) := by
      refine max_le ?_ (add_nonneg hcut_nn (mul_nonneg hC_log_nn
        (Real.log_nonneg (by exact_mod_cast hn1))))
      linarith [(abs_le.mp hcut_n).2]
    linarith
  have hu1_gt : (γ / 3) * (n : ℝ) - 1 < (u₁ : ℝ) := by
    linarith [Nat.lt_floor_add_one ((γ / 3) * (n : ℝ))]
  have hu1_le : (u₁ : ℝ) ≤ (γ / 3) * (n : ℝ) := Nat.floor_le (by positivity)
  have hT_gt : cutoffTime p β n + γ * (n : ℝ) - 1 < (T : ℝ) := by
    linarith [Nat.lt_floor_add_one (cutoffTime p β n + γ * (n : ℝ))]
  have ht1_u1_lt_T : (t₁ : ℝ) + (u₁ : ℝ) + (γ / 6) * (n : ℝ) ≤ (T : ℝ) := by
    have h6 : 6 ≤ (γ / 6) * (n : ℝ) := le_trans (le_max_right _ _) hu1_lb
    linarith
  have ht1_u1_nat : t₁ + u₁ ≤ T := by
    have : ((t₁ + u₁ : ℕ) : ℝ) ≤ (T : ℝ) := by
      push_cast; linarith [show 0 ≤ (γ / 6) * (n : ℝ) by positivity]
    exact_mod_cast this
  let t₂ : ℕ := T - t₁
  let t₃ : ℕ := t₂ - u₁
  have ht12_eq : t₁ + t₂ = T := Nat.add_sub_of_le (le_trans (Nat.le_add_right t₁ u₁) ht1_u1_nat)
  have hu1t3_eq : u₁ + t₃ = t₂ := by omega
  have ht3_ge : (γ / 6) * (n : ℝ) ≤ (t₃ : ℝ) := by
    have hcast : ((t₁ + u₁ + t₃ : ℕ) : ℝ) = (T : ℝ) :=
      congrArg Nat.cast (by omega : t₁ + u₁ + t₃ = T)
    push_cast at hcast; linarith
  have hu1_ge : (γ / 6) * (n : ℝ) ≤ (u₁ : ℝ) := by
    have h6 : 6 ≤ (γ / 6) * (n : ℝ) := le_trans (le_max_right _ _) hu1_lb
    linarith
  have hu1_cond : 16 / (3 * magStepVar hm (partProp sizes_n) β ^ 2) < (u₁ : ℝ) := by
    have h1 : 16 / (3 * (σ₀ / 2) ^ 2) < (γ / 6) * (n : ℝ) := by
      linarith [le_trans (le_max_left _ _) hu1_lb]
    have h2 : 16 / (3 * magStepVar hm (partProp sizes_n) β ^ 2) ≤ 16 / (3 * (σ₀ / 2) ^ 2) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (half_pos hσ₀).le hσ_n 2) (by norm_num))
    linarith
  have hterm1 : 4 * Real.sqrt (totalVertices sizes_n : ℝ) /
        (magStepVar hm (partProp sizes_n) β * Real.sqrt (u₁ : ℝ)) ≤
      (8 * Real.sqrt 6 / σ₀) / Real.sqrt γ := by
    rw [htot_eq]
    have hsqrt_u1 : Real.sqrt (γ / 6) * Real.sqrt (n : ℝ) ≤ Real.sqrt (u₁ : ℝ) := by
      rw [← Real.sqrt_mul (by positivity)]; exact Real.sqrt_le_sqrt hu1_ge
    have hsqrt_6 : Real.sqrt (γ / 6) = Real.sqrt γ / Real.sqrt 6 := Real.sqrt_div hγ_pos.le 6
    have hden_lb : (σ₀ / 2) * (Real.sqrt γ / Real.sqrt 6 * Real.sqrt (n : ℝ)) ≤
        magStepVar hm (partProp sizes_n) β * Real.sqrt (u₁ : ℝ) := by
      rw [← hsqrt_6]; exact mul_le_mul hσ_n hsqrt_u1 (by positivity) hσ_n_pos.le
    have hsn0 : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
    have hs6 : Real.sqrt 6 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hden_lb_pos : 0 < (σ₀ / 2) * (Real.sqrt γ / Real.sqrt 6 * Real.sqrt (n : ℝ)) := by
      positivity
    calc 4 * Real.sqrt (n : ℝ) / (magStepVar hm (partProp sizes_n) β * Real.sqrt (u₁ : ℝ))
        ≤ 4 * Real.sqrt (n : ℝ) /
            ((σ₀ / 2) * (Real.sqrt γ / Real.sqrt 6 * Real.sqrt (n : ℝ))) :=
          div_le_div_of_nonneg_left (by positivity) hden_lb_pos hden_lb
      _ = (8 * Real.sqrt 6 / σ₀) / Real.sqrt γ := by
          field_simp [hsn0, hs6, hσ₀.ne', hsqrtγ_pos.ne']; ring
  have hterm2 : perronEigenvalue (partProp sizes_n) (totalVertices sizes_n) β ^ t₃ /
        minPerronVec hm (partProp sizes_n) ≤
      (24 / (a₀ * υ₀)) / Real.sqrt γ := by
    rw [htot_eq]
    have hg_nn_n : 0 ≤ perronEigenvalue (partProp sizes_n) n β :=
      perronEigenvalue_nonneg _ hn1 hβ
    have hexp1 : perronEigenvalue (partProp sizes_n) n β ^ t₃ ≤
        Real.exp (-(t₃ : ℝ) * upsilon (partProp sizes_n) β / (n : ℝ)) := by
      calc perronEigenvalue (partProp sizes_n) n β ^ t₃
          ≤ Real.exp (-upsilon (partProp sizes_n) β / (n : ℝ)) ^ t₃ :=
            pow_le_pow_left₀ hg_nn_n (perronEigenvalue_le_exp _ n β) t₃
        _ = Real.exp (-(t₃ : ℝ) * upsilon (partProp sizes_n) β / (n : ℝ)) := by
            rw [← Real.exp_nat_mul]; congr 1; ring
    have harg : (υ₀ / 12) * γ ≤ (t₃ : ℝ) * upsilon (partProp sizes_n) β / (n : ℝ) := by
      have hprod : (γ / 6) * (n : ℝ) * (υ₀ / 2) ≤ (t₃ : ℝ) * upsilon (partProp sizes_n) β :=
        mul_le_mul ht3_ge hυ_n (by positivity) (Nat.cast_nonneg _)
      rw [le_div_iff₀ hn_pos]; linarith
    have hexp2 : Real.exp (-(t₃ : ℝ) * upsilon (partProp sizes_n) β / (n : ℝ)) ≤
        Real.exp (-((υ₀ / 12) * γ)) := by
      apply Real.exp_le_exp.mpr
      rw [show -(t₃ : ℝ) * upsilon (partProp sizes_n) β / (n : ℝ) =
        -((t₃ : ℝ) * upsilon (partProp sizes_n) β / (n : ℝ)) by ring]
      exact neg_le_neg harg
    have hexp3 : Real.exp (-((υ₀ / 12) * γ)) ≤ 1 / ((υ₀ / 12) * γ) := by
      have hadd := Real.add_one_le_exp ((υ₀ / 12) * γ)
      have hx_pos : 0 < (υ₀ / 12) * γ := by positivity
      rw [Real.exp_neg, one_div]; exact inv_anti₀ hx_pos (by linarith)
    have hsqrt_le_γ : Real.sqrt γ ≤ γ := by
      have h1_le : 1 ≤ Real.sqrt γ := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hγ
      calc Real.sqrt γ = Real.sqrt γ * 1 := (mul_one _).symm
        _ ≤ Real.sqrt γ * Real.sqrt γ := mul_le_mul_of_nonneg_left h1_le hsqrtγ_pos.le
        _ = γ := Real.mul_self_sqrt hγ_pos.le
    have hexp4 : 1 / ((υ₀ / 12) * γ) ≤ (12 / υ₀) / Real.sqrt γ := by
      calc 1 / ((υ₀ / 12) * γ)
          ≤ 1 / ((υ₀ / 12) * Real.sqrt γ) :=
            one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hsqrt_le_γ
              (by positivity))
        _ = (12 / υ₀) / Real.sqrt γ := by field_simp [hυ₀.ne', hsqrtγ_pos.ne']
    calc perronEigenvalue (partProp sizes_n) n β ^ t₃ / minPerronVec hm (partProp sizes_n)
        ≤ ((12 / υ₀) / Real.sqrt γ) / (a₀ / 2) :=
          div_le_div₀ (by positivity) (hexp1.trans (hexp2.trans (hexp3.trans hexp4)))
            (half_pos ha₀) ha_n
      _ = (24 / (a₀ * υ₀)) / Real.sqrt γ := by
          field_simp [ha₀.ne', hυ₀.ne', hsqrtγ_pos.ne']; ring
  have hC_split : (8 * Real.sqrt 6 / σ₀) / Real.sqrt γ + (24 / (a₀ * υ₀)) / Real.sqrt γ =
      C / Real.sqrt γ := by dsimp only [C]; rw [add_div]
  refine ⟨hpos_n, t₁, t₂, ht12_eq, fun σ σ' ↦ ⟨?_, fun hn_p ↦ ?_⟩⟩
  · rw [← hu1t3_eq]
    exact (sum_magCoupleTwoPhaseMatrix_mag_ne_le hm hpos_n hβ hυ_n_pos σ σ'
      ht1_ge hu1_cond t₃).trans ((add_le_add hterm1 hterm2).trans_eq hC_split)
  · rw [← hu1t3_eq]
    exact (prob_tauMag_gt_le hm hpos_n hβ hυ_n_pos σ σ' ht1_ge hu1_cond t₃).trans
      ((add_le_add hterm1 hterm2).trans_eq hC_split)

end CanonicalSizesMagCouplingTail

end Papers.arxiv_2102_05279

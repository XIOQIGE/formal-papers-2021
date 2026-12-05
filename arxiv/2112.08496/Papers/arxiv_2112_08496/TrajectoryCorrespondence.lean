module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Amir Shakouri and Nima Assadian, "A Framework for Prescribed-Time Control Design via Time-Scale
Transformation", arXiv:2112.08496 (v1), https://arxiv.org/abs/2112.08496, published in IEEE
Control Systems Letters (2021), https://doi.org/10.1109/LCSYS.2021.3136757. Original paper
copyright (c) 2021 IEEE / Amir Shakouri and Nima Assadian, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2112_08496.StateTransformation

/-!
# Closed-Loop Trajectory Correspondence Between Prescribed and Infinite Time

This module constructs the constructive bijection between closed-loop trajectories of the
normal-form prescribed-time control system (`\eqref{eq:1}`) on $[t_0, t_0 + \tau)$ and closed-loop
trajectories of the associated infinite-time system (`\eqref{eq:th:1-4}`) on $[t_0, \infty)$.

## Main declarations

- `Papers.arxiv_2112_08496.exists_normalFormSolution_of_transformedSolution`: forward trajectory
  construction mapping any solution $\xi$ of `\eqref{eq:th:1-4}` under admissible disturbance
  $f_\mu \in \mathcal{F}(\xi_\mu, u_\mu, t_\mu)$ to a solution $x$ of `\eqref{eq:1}`
  under admissible $f' \in \mathcal{F}$.
- `Papers.arxiv_2112_08496.exists_transformedSolution_of_normalFormSolution`: backward trajectory
  construction mapping any solution $x$ of `\eqref{eq:1}` under admissible $f' \in \mathcal{F}$
  to a solution $\xi$ of `\eqref{eq:th:1-4}` under admissible
  $f_\mu \in \mathcal{F}(\xi_\mu, u_\mu, t_\mu)$.

## Source correspondence

Formalizes Section IV (`\eqref{eq:IV-10}`–`\eqref{eq:IV-11}`) of
`root.tex` (`arXiv:2112.08496v1`).

## Formalization Notes

None in this module (see `README.md#formalization-notes`).
-/

@[expose] public section

namespace Papers.arxiv_2112_08496

open Filter Finset Matrix Set
open scoped ContDiff Topology

/-! ### Closed-loop trajectory correspondence (`\eqref{eq:IV-10}`–`\eqref{eq:IV-11}`) -/

section TrajectoryBijection

/-- Forward trajectory construction: every solution $\xi$ of the transformed infinite-time system
`\eqref{eq:th:1-4}` on $[t_0, \infty)$ under admissible disturbance $f_\mu \in
\mathcal{F}(\xi_\mu, u_\mu, t_\mu)$ induces an admissible disturbance $f' \in \mathcal{F}$ and
a solution $x$ of the closed-loop normal-form system `\eqref{eq:1}` on $[t_0, t_0 + \tau)$ with
$x(t_0) = \mathfrak{B}_n[\mu(0)] \xi(t_0)$ and $x(\tilde{\mu}(t)) = \xi_\mu(\xi(t), t)$. -/
theorem exists_normalFormSolution_of_transformedSolution {n : ℕ} (hn : 0 < n)
    (sys : NormalFormSystem n) (t₀ : ℝ) (ht₀ : 0 ≤ t₀) {τ : ℝ} (pair : TimeScalePair n τ)
    (π₀ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (fμ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (hfμ : ∀ ξ t, t ∈ Set.Ici t₀ →
      fμ ξ t ∈ sys.F (associatedState n pair.μ t₀ ξ t)
        (associatedControl sys.g pair.μ π₀ t₀ ξ t) (pair.μ (t - t₀) + t₀))
    (ξ : ℝ → EuclideanSpace ℝ (Fin n))
    (hξ : IsTransformedSolution hn pair.μ π₀ fμ t₀ ξ (Set.Ici t₀)) :
    ∃ (f' : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → ℝ)
      (hf' : ∀ x u s, 0 ≤ s → f' x u s ∈ sys.F x u s)
      (x : ℝ → EuclideanSpace ℝ (Fin n)),
      x t₀ = associatedState n pair.μ t₀ (ξ t₀) t₀ ∧
      IsNormalFormSolution hn (sys.withDynamics f' hf')
        (fun s ↦ timeScaleController sys.g (fun _ ↦ pair.κ) π₀ t₀ (x s) s τ)
        x (Set.Ico t₀ (t₀ + τ)) ∧
      (∀ t ∈ Set.Ici t₀, x (shiftedForward pair.μ t₀ t) = associatedState n pair.μ t₀ (ξ t) t) ∧
      (∀ t ∈ Set.Ici t₀,
        timeScaleController sys.g (fun _ ↦ pair.κ) π₀ t₀
          (x (shiftedForward pair.μ t₀ t)) (shiftedForward pair.μ t₀ t) τ =
        associatedControl sys.g pair.μ π₀ t₀ (ξ t) t) := by
  let f' : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → ℝ := fun x' u' s ↦
    if hs : s ∈ Set.Ico t₀ (t₀ + τ) then
      let t := shiftedInverse pair.κ t₀ s
      if hx_eq : x' = associatedState n pair.μ t₀ (ξ t) t ∧
          u' = associatedControl sys.g pair.μ π₀ t₀ (ξ t) t then
        fμ (ξ t) t
      else
        sys.f x' u' s
    else
      sys.f x' u' s
  have hf' : ∀ x' u' s, 0 ≤ s → f' x' u' s ∈ sys.F x' u' s := by
    intro x' u' s hs0
    dsimp only [f']
    split_ifs with hs hx_eq
    · set t : ℝ := shiftedInverse pair.κ t₀ s
      rw [hx_eq.1, hx_eq.2]
      have ht : t ∈ Set.Ici t₀ := shiftedInverse_mapsTo hn pair.isClassK_κ t₀ hs
      have hmem := hfμ (ξ t) t ht
      have hs_eq : pair.μ (t - t₀) + t₀ = s :=
        shiftedForward_comp_shiftedInverse pair t₀ s hs
      rwa [hs_eq] at hmem
    · exact sys.f_mem_F x' u' s hs0
    · exact sys.f_mem_F x' u' s hs0
  let dξ : ℝ → ℝ := fun t ↦
    (derivWithinSeq pair.μ (Set.Ici 0) (t - t₀) 1) ^ n * fμ (ξ t) t + π₀ (ξ t) t
  have hξ_chain : IsIntegratorChain hn ξ dξ (Set.Ici t₀) :=
    (isTransformedSolution_iff_isIntegratorChain hn pair.μ π₀ fμ t₀ ξ (Set.Ici t₀)).mp hξ
  let dχ : ℝ → ℝ := fun s ↦
    let t := shiftedInverse pair.κ t₀ s
    (derivWithin pair.μ (Set.Ici 0) (t - t₀))⁻¹ ^ n * dξ t +
      @inner ℝ _ _ (bellTransformVec n (derivWithinSeq pair.μ (Set.Ici 0) (t - t₀))) (ξ t)
  have hbuilder := timeScale_chain_builder hn (uniqueDiffOn_Ico t₀ (t₀ + τ)) (uniqueDiffOn_Ici t₀)
    (contDiffOn_shiftedInverse pair.isClassK_κ t₀) (shiftedInverse_mapsTo hn pair.isClassK_κ t₀)
    hξ_chain dχ (fun s hs ↦ by
      set t : ℝ := shiftedInverse pair.κ t₀ s
      have ht : t ∈ Set.Ici t₀ := shiftedInverse_mapsTo hn pair.isClassK_κ t₀ hs
      have hs_sub : s - t₀ = pair.μ (t - t₀) := by
        have hcomp := shiftedForward_comp_shiftedInverse pair t₀ s hs
        rw [shiftedForward_def] at hcomp
        linarith
      have hs_mem : s - t₀ ∈ Set.Ico 0 τ := ⟨sub_nonneg.mpr hs.1, by linarith [hs.2]⟩
      dsimp only [dχ]
      rw [add_comm, bellTransformVec_inner_eq_sum_Icc hn]
      congr 1
      · rw [derivWithin_shiftedInverse pair.κ t₀ τ hs, hs_sub,
          derivWithin_pair_inv_one hn pair (sub_nonneg.mpr ht), mul_comm]
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.mem_Icc] at hj
        have hj_lt : j < n := by omega
        rw [dite_eq_left hj_lt,
          iteratedDerivWithin_eq_of_integratorChain hn (uniqueDiffOn_Ici t₀) hξ_chain j hj_lt t ht]
        congr 1
        refine Combinatorics.incompleteBellPoly_congr fun m hm1 hmn ↦ ?_
        rw [derivWithinSeq_def, iteratedDerivWithin_shiftedInverse hm1 pair.κ t₀ τ hs,
          iteratedDerivWithin_timeScalePair_forward pair hs_mem m hm1 hmn, hs_sub,
          pair.κ_comp_μ (t - t₀) (sub_nonneg.mpr ht)])
  set x : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦
    (WithLp.equiv 2 (Fin n → ℝ)).symm fun i : Fin n ↦
      iteratedDerivWithin i.1 (fun u ↦ ξ (shiftedInverse pair.κ t₀ u) ⟨0, hn⟩)
        (Set.Ico t₀ (t₀ + τ)) s
  have hx_chain : IsIntegratorChain hn x dχ (Set.Ico t₀ (t₀ + τ)) := hbuilder.1
  have hcouple_inv : ∀ s ∈ Set.Ico t₀ (t₀ + τ),
      ξ (shiftedInverse pair.κ t₀ s) ⟨0, hn⟩ = x s ⟨0, hn⟩ :=
    fun s hs ↦ (hbuilder.2 s hs).symm
  have hcouple : ∀ t ∈ Set.Ici t₀,
      x (shiftedForward pair.μ t₀ t) ⟨0, hn⟩ = ξ t ⟨0, hn⟩ :=
    (coupling_iff_inv hn pair t₀ ξ x).mpr hcouple_inv
  have hstate : ∀ t ∈ Set.Ici t₀,
      x (shiftedForward pair.μ t₀ t) = associatedState n pair.μ t₀ (ξ t) t :=
    state_eq_associatedState hn pair t₀ hξ_chain hx_chain hcouple
  have hctrl : ∀ t ∈ Set.Ici t₀,
      timeScaleController sys.g (fun _ ↦ pair.κ) π₀ t₀
        (x (shiftedForward pair.μ t₀ t)) (shiftedForward pair.μ t₀ t) τ =
      associatedControl sys.g pair.μ π₀ t₀ (ξ t) t := by
    intro t ht
    rw [hstate t ht]
    exact timeScaleController_eq_associatedControl hn pair sys.g π₀ t₀ (ξ t) ht
  have ht₀_mem : t₀ ∈ Set.Ici t₀ := self_mem_Ici
  have hμ_t₀ : shiftedForward pair.μ t₀ t₀ = t₀ := by
    rw [shiftedForward_def, sub_self, pair.isClassM_μ.2.2.2.1, zero_add]
  refine ⟨f', hf', x, ?_, ?_, hstate, hctrl⟩
  · have h0 := hstate t₀ ht₀_mem
    rwa [hμ_t₀] at h0
  · rw [isNormalFormSolution_iff_isIntegratorChain]
    refine (isIntegratorChain_def hn x _ (Set.Ico t₀ (t₀ + τ))).mpr ⟨?_, fun s hs ↦ ?_⟩
    · exact (isIntegratorChain_def hn x dχ (Set.Ico t₀ (t₀ + τ))).mp hx_chain |>.1
    · have htop := (isIntegratorChain_def hn x dχ (Set.Ico t₀ (t₀ + τ))).mp hx_chain |>.2 s hs
      set t : ℝ := shiftedInverse pair.κ t₀ s
      have ht : t ∈ Set.Ici t₀ := shiftedInverse_mapsTo hn pair.isClassK_κ t₀ hs
      have hs_eq : shiftedForward pair.μ t₀ t = s :=
        shiftedForward_comp_shiftedInverse pair t₀ s hs
      have hx_eq : x s = associatedState n pair.μ t₀ (ξ t) t := by
        simpa [hs_eq] using hstate t ht
      have hu_eq : timeScaleController sys.g (fun _ ↦ pair.κ) π₀ t₀ (x s) s τ =
          associatedControl sys.g pair.μ π₀ t₀ (ξ t) t := by
        simpa [hs_eq] using hctrl t ht
      have hf'_val : f' (x s) (timeScaleController sys.g (fun _ ↦ pair.κ) π₀ t₀ (x s) s τ) s =
          fμ (ξ t) t := by
        dsimp only [f']
        split_ifs with h2
        · rfl
        · exact False.elim (h2 ⟨hx_eq, hu_eq⟩)
      have hs0 : 0 ≤ s := ht₀.trans hs.1
      have hg_ne : sys.g (x s) s ≠ 0 := sys.gain_ne_zero (x s) s hs0
      have hμ_pos : 0 < derivWithin pair.μ (Set.Ici 0) (t - t₀) :=
        (isClassM_def n τ pair.μ).mp pair.isClassM_μ |>.2.2.1 (t - t₀) (sub_nonneg.mpr ht)
      have hμ_ne : derivWithin pair.μ (Set.Ici 0) (t - t₀) ≠ 0 := hμ_pos.ne'
      have hs_sub : pair.μ (t - t₀) + t₀ = s := hs_eq
      have hd_eq :
          dχ s =
            (sys.withDynamics f' hf').f (x s)
              (timeScaleController sys.g (fun _ ↦ pair.κ) π₀ t₀ (x s) s τ) s +
            (sys.withDynamics f' hf').g (x s) s *
              timeScaleController sys.g (fun _ ↦ pair.κ) π₀ t₀ (x s) s τ := by
        rw [NormalFormSystem.withDynamics_f, NormalFormSystem.withDynamics_g, hf'_val, hu_eq,
          associatedControl_def, hx_eq, hs_sub,
          mul_inv_cancel_left₀ (by simpa [hx_eq, hs_sub] using hg_ne)]
        change (derivWithin pair.μ (Set.Ici 0) (t - t₀))⁻¹ ^ n *
            ((derivWithinSeq pair.μ (Set.Ici 0) (t - t₀) 1) ^ n * fμ (ξ t) t + π₀ (ξ t) t) +
            @inner ℝ _ _
              (bellTransformVec n (derivWithinSeq pair.μ (Set.Ici 0) (t - t₀))) (ξ t) =
          fμ (ξ t) t + (π₀ (ξ t) t / (derivWithinSeq pair.μ (Set.Ici 0) (t - t₀) 1) ^ n +
            @inner ℝ _ _
              (bellTransformVec n (derivWithinSeq pair.μ (Set.Ici 0) (t - t₀))) (ξ t))
        rw [derivWithinSeq_def, iteratedDerivWithin_one]
        simp only [inv_pow]
        field_simp
        ring
      rwa [hd_eq] at htop

/-- Backward trajectory construction: every solution $x$ of the closed-loop normal-form system
`\eqref{eq:1}` on $[t_0, t_0 + \tau)$ under admissible disturbance $f' \in \mathcal{F}$ induces
an admissible disturbance $f_\mu \in \mathcal{F}(\xi_\mu, u_\mu, t_\mu)$ and a solution $\xi$ of
the transformed infinite-time system `\eqref{eq:th:1-4}` on $[t_0, \infty)$ with
$\xi(t_0) = \mathfrak{B}_n[\kappa(0)] x(t_0)$ and $x(\tilde{\mu}(t)) = \xi_\mu(\xi(t), t)$. -/
theorem exists_transformedSolution_of_normalFormSolution {n : ℕ} (hn : 0 < n)
    (sys : NormalFormSystem n) (t₀ : ℝ) (ht₀ : 0 ≤ t₀) {τ : ℝ} (pair : TimeScalePair n τ)
    (π₀ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (f' : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → ℝ)
    (hf' : ∀ x u s, 0 ≤ s → f' x u s ∈ sys.F x u s)
    (x : ℝ → EuclideanSpace ℝ (Fin n))
    (hx : IsNormalFormSolution hn (sys.withDynamics f' hf')
      (fun s ↦ timeScaleController sys.g (fun _ ↦ pair.κ) π₀ t₀ (x s) s τ)
      x (Set.Ico t₀ (t₀ + τ))) :
    ∃ (fμ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ),
      (∀ ξ t, t ∈ Set.Ici t₀ →
        fμ ξ t ∈ sys.F (associatedState n pair.μ t₀ ξ t)
          (associatedControl sys.g pair.μ π₀ t₀ ξ t) (pair.μ (t - t₀) + t₀)) ∧
      ∃ (ξ : ℝ → EuclideanSpace ℝ (Fin n)),
      ξ t₀ = transformedState n pair.κ t₀ τ (x t₀) t₀ ∧
      IsTransformedSolution hn pair.μ π₀ fμ t₀ ξ (Set.Ici t₀) ∧
      (∀ t ∈ Set.Ici t₀, x (shiftedForward pair.μ t₀ t) = associatedState n pair.μ t₀ (ξ t) t) ∧
      (∀ t ∈ Set.Ici t₀,
        timeScaleController sys.g (fun _ ↦ pair.κ) π₀ t₀
          (x (shiftedForward pair.μ t₀ t)) (shiftedForward pair.μ t₀ t) τ =
        associatedControl sys.g pair.μ π₀ t₀ (ξ t) t) := by
  let fμ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun ξ' t ↦
    f' (associatedState n pair.μ t₀ ξ' t) (associatedControl sys.g pair.μ π₀ t₀ ξ' t)
      (pair.μ (t - t₀) + t₀)
  have hfμ : ∀ ξ' t, t ∈ Set.Ici t₀ →
      fμ ξ' t ∈ sys.F (associatedState n pair.μ t₀ ξ' t)
        (associatedControl sys.g pair.μ π₀ t₀ ξ' t) (pair.μ (t - t₀) + t₀) := by
    intro ξ' t ht
    have htμ : 0 ≤ pair.μ (t - t₀) + t₀ :=
      ht₀.trans (shiftedForward_mapsTo pair.isClassM_μ t₀ ht).1
    exact hf' _ _ _ htμ
  let dχ : ℝ → ℝ := fun s ↦
    f' (x s) (timeScaleController sys.g (fun _ ↦ pair.κ) π₀ t₀ (x s) s τ) s +
      sys.g (x s) s * timeScaleController sys.g (fun _ ↦ pair.κ) π₀ t₀ (x s) s τ
  have hx_chain : IsIntegratorChain hn x dχ (Set.Ico t₀ (t₀ + τ)) := by
    have h := (isNormalFormSolution_iff_isIntegratorChain hn (sys.withDynamics f' hf') _ x
      (Set.Ico t₀ (t₀ + τ))).mp hx
    simpa [dχ] using h
  let dξ : ℝ → ℝ := fun t ↦
    let s := shiftedForward pair.μ t₀ t
    (derivWithin pair.κ (Set.Ico 0 τ) (s - t₀))⁻¹ ^ n * dχ s +
      @inner ℝ _ _ (bellTransformVec n (derivWithinSeq pair.κ (Set.Ico 0 τ) (s - t₀))) (x s)
  have hbuilder := timeScale_chain_builder hn (uniqueDiffOn_Ici t₀) (uniqueDiffOn_Ico t₀ (t₀ + τ))
    (contDiffOn_shiftedForward pair.isClassM_μ t₀) (shiftedForward_mapsTo pair.isClassM_μ t₀)
    hx_chain dξ (fun t ht ↦ by
      set s : ℝ := shiftedForward pair.μ t₀ t
      have hs_sub : s - t₀ = pair.μ (t - t₀) := by
        dsimp only [s]
        rw [shiftedForward_def, add_sub_cancel_right]
      dsimp only [dξ]
      rw [add_comm, bellTransformVec_inner_eq_sum_Icc hn]
      congr 1
      · rw [derivWithin_shiftedForward pair.μ t₀ ht, hs_sub,
          derivWithin_pair_forward_one hn pair (sub_nonneg.mpr ht), mul_comm]
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.mem_Icc] at hj
        have hj_lt : j < n := by omega
        rw [dite_eq_left hj_lt,
          iteratedDerivWithin_eq_of_integratorChain hn (uniqueDiffOn_Ico t₀ (t₀ + τ)) hx_chain j
            hj_lt s (shiftedForward_mapsTo pair.isClassM_μ t₀ ht)]
        congr 1
        refine Combinatorics.incompleteBellPoly_congr fun m hm1 hmn ↦ ?_
        rw [derivWithinSeq_def, iteratedDerivWithin_shiftedForward hm1 pair.μ t₀ ht,
          iteratedDerivWithin_timeScalePair_inv pair (sub_nonneg.mpr ht) m hm1 hmn, ← hs_sub])
  set ξ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦
    (WithLp.equiv 2 (Fin n → ℝ)).symm fun i : Fin n ↦
      iteratedDerivWithin i.1 (fun u ↦ x (shiftedForward pair.μ t₀ u) ⟨0, hn⟩)
        (Set.Ici t₀) t
  have hξ_chain : IsIntegratorChain hn ξ dξ (Set.Ici t₀) := hbuilder.1
  have hcouple : ∀ t ∈ Set.Ici t₀,
      x (shiftedForward pair.μ t₀ t) ⟨0, hn⟩ = ξ t ⟨0, hn⟩ :=
    fun t ht ↦ (hbuilder.2 t ht).symm
  have hstate_ξ : ∀ t ∈ Set.Ici t₀,
      ξ t = transformedState n pair.κ t₀ τ (x (shiftedForward pair.μ t₀ t))
        (shiftedForward pair.μ t₀ t) :=
    state_eq_transformedState hn pair t₀ hξ_chain hx_chain hcouple
  have hstate_x : ∀ t ∈ Set.Ici t₀,
      x (shiftedForward pair.μ t₀ t) = associatedState n pair.μ t₀ (ξ t) t :=
    state_eq_associatedState hn pair t₀ hξ_chain hx_chain hcouple
  have hctrl : ∀ t ∈ Set.Ici t₀,
      timeScaleController sys.g (fun _ ↦ pair.κ) π₀ t₀
        (x (shiftedForward pair.μ t₀ t)) (shiftedForward pair.μ t₀ t) τ =
      associatedControl sys.g pair.μ π₀ t₀ (ξ t) t := by
    intro t ht
    rw [hstate_x t ht]
    exact timeScaleController_eq_associatedControl hn pair sys.g π₀ t₀ (ξ t) ht
  have ht₀_mem : t₀ ∈ Set.Ici t₀ := self_mem_Ici
  have hμ_t₀ : shiftedForward pair.μ t₀ t₀ = t₀ := by
    rw [shiftedForward_def, sub_self, pair.isClassM_μ.2.2.2.1, zero_add]
  refine ⟨fμ, hfμ, ξ, ?_, ?_, hstate_x, hctrl⟩
  · have h0 := hstate_ξ t₀ ht₀_mem
    rwa [hμ_t₀] at h0
  · rw [isTransformedSolution_iff_isIntegratorChain]
    refine (isIntegratorChain_def hn ξ _ (Set.Ici t₀)).mpr ⟨?_, fun t ht ↦ ?_⟩
    · exact (isIntegratorChain_def hn ξ dξ (Set.Ici t₀)).mp hξ_chain |>.1
    · have htop := (isIntegratorChain_def hn ξ dξ (Set.Ici t₀)).mp hξ_chain |>.2 t ht
      set s : ℝ := shiftedForward pair.μ t₀ t
      have hs : s ∈ Set.Ico t₀ (t₀ + τ) := shiftedForward_mapsTo pair.isClassM_μ t₀ ht
      have hs_sub : s - t₀ = pair.μ (t - t₀) := by
        dsimp only [s]
        rw [shiftedForward_def, add_sub_cancel_right]
      have hs0 : 0 ≤ s := ht₀.trans hs.1
      have hg_ne : sys.g (x s) s ≠ 0 := sys.gain_ne_zero (x s) s hs0
      have hμ_pos : 0 < derivWithin pair.μ (Set.Ici 0) (t - t₀) :=
        (isClassM_def n τ pair.μ).mp pair.isClassM_μ |>.2.2.1 (t - t₀) (sub_nonneg.mpr ht)
      have hμ_ne : derivWithin pair.μ (Set.Ici 0) (t - t₀) ≠ 0 := hμ_pos.ne'
      have hk_inv : (derivWithin pair.κ (Set.Ico 0 τ) (s - t₀))⁻¹ =
          derivWithin pair.μ (Set.Ici 0) (t - t₀) := by
        rw [hs_sub, derivWithin_pair_forward_one hn pair (sub_nonneg.mpr ht)]
      have hinner := bellTransformVec_inner_eq hn pair t₀ (ξ t) ht
      rw [← hstate_x t ht, ← hs_sub] at hinner
      have hinner_κ :
          @inner ℝ _ _
              (bellTransformVec n (derivWithinSeq pair.κ (Set.Ico 0 τ) (s - t₀))) (x s) =
            -(derivWithin pair.μ (Set.Ici 0) (t - t₀)) ^ n *
              @inner ℝ _ _
                (bellTransformVec n (derivWithinSeq pair.μ (Set.Ici 0) (t - t₀))) (ξ t) := by
        linarith
      have hctrl_val :
          timeScaleController sys.g (fun _ ↦ pair.κ) π₀ t₀ (x s) s τ =
            (sys.g (x s) s)⁻¹ *
              (π₀ (ξ t) t / (derivWithin pair.μ (Set.Ici 0) (t - t₀)) ^ n +
                @inner ℝ _ _
                  (bellTransformVec n (derivWithinSeq pair.μ (Set.Ici 0) (t - t₀))) (ξ t)) := by
        have hc := hctrl t ht
        dsimp only [s]
        rw [hc, associatedControl_def, ← hstate_x t ht, derivWithinSeq_def, iteratedDerivWithin_one]
        rfl
      have hfμ_val :
          fμ (ξ t) t =
            f' (x s) (timeScaleController sys.g (fun _ ↦ pair.κ) π₀ t₀ (x s) s τ) s := by
        dsimp only [fμ]
        have hs_eq : pair.μ (t - t₀) + t₀ = s := rfl
        rw [hs_eq, ← hstate_x t ht, ← hctrl t ht]
      have hdχ_s :
          dχ s =
            f' (x s) (timeScaleController sys.g (fun _ ↦ pair.κ) π₀ t₀ (x s) s τ) s +
              sys.g (x s) s *
                timeScaleController sys.g (fun _ ↦ pair.κ) π₀ t₀ (x s) s τ :=
        rfl
      have hdξ_t :
          dξ t =
            (derivWithin pair.κ (Set.Ico 0 τ) (s - t₀))⁻¹ ^ n * dχ s +
              @inner ℝ _ _
                (bellTransformVec n (derivWithinSeq pair.κ (Set.Ico 0 τ) (s - t₀))) (x s) :=
        rfl
      have hd_eq :
          dξ t =
            (derivWithinSeq pair.μ (Set.Ici 0) (t - t₀) 1) ^ n * fμ (ξ t) t + π₀ (ξ t) t := by
        rw [hdξ_t, hdχ_s, hk_inv, hinner_κ, ← hfμ_val, hctrl_val, derivWithinSeq_def,
          iteratedDerivWithin_one]
        field_simp
        ring
      rwa [hd_eq] at htop

end TrajectoryBijection

end Papers.arxiv_2112_08496

end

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

public import Papers.arxiv_2112_08496.IntegratorChains

/-!
# State-Space Transformation and Controller Equivalence (`Lemma 4`)

This module proves Lemma 4, the component top-derivative identities
`\eqref{eq:IV-8a}`–`\eqref{eq:IV-8p}`, pointwise mutual invertibility of the Bell state
transformations $\mathfrak{B}_n[\mu(\Delta t)]$ and $\mathfrak{B}_n[\kappa(\Delta s)]$,
and pointwise equality of $\pi(x, t, \tau)$ and $u_\mu(\xi, t)$.

## Main declarations

- `Papers.arxiv_2112_08496.bellTransformLowerVec_eq_matrix_entry`: row-entry relation for
  $\mathfrak{b}_{n-1}[s]$ (`\eqref{eq:III-5}`).
- `Papers.arxiv_2112_08496.coupling_iff_inv`: coupling equivalence between $\xi_1$ and
  $\chi_1$.
- `Papers.arxiv_2112_08496.state_eq_transformedState` and
  `Papers.arxiv_2112_08496.state_eq_associatedState`: Lemma 4 (`\label{lemma:3}`,
  `\eqref{eq:lem:3-1a}`–`\eqref{eq:lem:3-1b}`), expressing
  $\xi(t) = \mathfrak{B}_n[\kappa(\Delta \tilde{\mu})] \chi(\tilde{\mu})$ and
  $\chi(\tilde{\mu}) = \mathfrak{B}_n[\mu(\Delta t)] \xi(t)$.
- `Papers.arxiv_2112_08496.topDeriv_xi_eq_transformed`,
  `Papers.arxiv_2112_08496.topDeriv_chi_eq_associated`, and
  `Papers.arxiv_2112_08496.bellTransformVec_inner_eq`: component top-derivative identities
  `\eqref{eq:IV-8a}`–`\eqref{eq:IV-8p}`.
- `Papers.arxiv_2112_08496.associatedState_transformedState`,
  `Papers.arxiv_2112_08496.transformedState_associatedState`, and
  `Papers.arxiv_2112_08496.timeScaleController_eq_associatedControl`: pointwise invertibility of
  $\mathfrak{B}_n$ and equivalence between $\pi(x, t, \tau)$ and $u_\mu(\xi, t)$.

## Source correspondence

Formalizes Section II.C (`\eqref{eq:III-5}`) and Section IV (`\label{lemma:3}`,
`\eqref{eq:lem:3-1a}`–`\eqref{eq:IV-8p}`) of `root.tex`
(`arXiv:2112.08496v1`).

## Formalization Notes

None in this module (see `README.md#formalization-notes`).
-/

@[expose] public section

namespace Papers.arxiv_2112_08496

open Filter Finset Matrix Set
open scoped ContDiff Topology

/-! ### Lemma 4 and component derivative identities (`Section IV`) -/

section TransformationIdentities

private lemma invDerivCoeff_one_eq (s : ℕ → ℝ) (hs1 : s 1 ≠ 0) :
    invDerivCoeff 1 s = (s 1)⁻¹ :=
  (invDerivCoeff_recurrence s hs1).1

/-- First-derivative inverse identity for a `TimeScalePair`:
$\dot{\kappa}(\mu(\Delta t)) = \dot{\mu}(\Delta t)^{-1}$ for $\Delta t \ge 0$. -/
theorem derivWithin_pair_inv_one {n : ℕ} (hn : 0 < n) {τ : ℝ} (pair : TimeScalePair n τ)
    {Δt : ℝ} (hΔt : Δt ∈ Set.Ici 0) :
    derivWithin pair.κ (Set.Ico 0 τ) (pair.μ Δt) = (derivWithin pair.μ (Set.Ici 0) Δt)⁻¹ := by
  have hμ_pos : 0 < derivWithin pair.μ (Set.Ici 0) Δt :=
    (isClassM_def n τ pair.μ).mp pair.isClassM_μ |>.2.2.1 Δt hΔt
  have hμ_mem : pair.μ Δt ∈ Set.Ico 0 τ :=
    (isClassM_def n τ pair.μ).mp pair.isClassM_μ |>.2.2.2.2.1 Δt hΔt
  have hk1 := iteratedDerivWithin_timeScalePair_forward pair hμ_mem 1 le_rfl hn
  rw [iteratedDerivWithin_one, pair.κ_comp_μ Δt hΔt] at hk1
  have hs1 : derivWithinSeq pair.μ (Set.Ici 0) Δt 1 ≠ 0 := by
    rw [derivWithinSeq_def, iteratedDerivWithin_one]
    exact hμ_pos.ne'
  rw [invDerivCoeff_one_eq _ hs1, derivWithinSeq_def, iteratedDerivWithin_one] at hk1
  exact hk1

/-- First-derivative forward identity for a `TimeScalePair`:
$\dot{\mu}(\Delta t) = \dot{\kappa}(\mu(\Delta t))^{-1}$ for $\Delta t \ge 0$. -/
theorem derivWithin_pair_forward_one {n : ℕ} (hn : 0 < n) {τ : ℝ}
    (pair : TimeScalePair n τ) {Δt : ℝ} (hΔt : Δt ∈ Set.Ici 0) :
    derivWithin pair.μ (Set.Ici 0) Δt = (derivWithin pair.κ (Set.Ico 0 τ) (pair.μ Δt))⁻¹ := by
  rw [derivWithin_pair_inv_one hn pair hΔt, inv_inv]

/-- Row-entry formula for $\mathfrak{b}_{n-1}[s]$ (`\eqref{eq:III-5}`): for $n \ge 1$ and
$j < n - 1$, $\mathfrak{b}_{n-1}[s]_j = \mathfrak{B}_n[s]_{n-1, j}$. -/
theorem bellTransformLowerVec_eq_matrix_entry {n : ℕ} (hn : 0 < n) (s : ℕ → ℝ)
    (j : Fin (n - 1)) :
    bellTransformLowerVec n s j =
      bellTransformMatrix n s ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
        ⟨j.1, by have hj := j.isLt; omega⟩ := by
  have hj : j.1 < n - 1 := j.isLt
  rw [bellTransformLowerVec_def, bellTransformVec_apply, bellTransformMatrix_apply]
  dsimp only
  rw [ite_eq_left (by omega)]

/-- Coupling equivalence `\eqref{eq:IV-4}` ↔ `\eqref{eq:IV-5}` between $\xi_1$ on $[t_0, \infty)$
and $\chi_1$ on $[t_0, t_0 + \tau)$. -/
theorem coupling_iff_inv {n : ℕ} (hn : 0 < n) {τ : ℝ} (pair : TimeScalePair n τ) (t₀ : ℝ)
    (ξ χ : ℝ → EuclideanSpace ℝ (Fin n)) :
    (∀ t ∈ Set.Ici t₀, χ (shiftedForward pair.μ t₀ t) ⟨0, hn⟩ = ξ t ⟨0, hn⟩) ↔
      (∀ s ∈ Set.Ico t₀ (t₀ + τ), ξ (shiftedInverse pair.κ t₀ s) ⟨0, hn⟩ = χ s ⟨0, hn⟩) := by
  constructor
  · intro h s hs
    have h1 := h (shiftedInverse pair.κ t₀ s) (shiftedInverse_mapsTo hn pair.isClassK_κ t₀ hs)
    rw [shiftedForward_comp_shiftedInverse pair t₀ s hs] at h1
    exact h1.symm
  · intro h t ht
    have h1 := h (shiftedForward pair.μ t₀ t) (shiftedForward_mapsTo pair.isClassM_μ t₀ ht)
    rw [shiftedInverse_comp_shiftedForward pair t₀ t ht] at h1
    exact h1.symm

private lemma bellTransformMatrix_mul_eq_coord {n : ℕ} (hn : 0 < n) (seq : ℕ → ℝ)
    (w : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    ((WithLp.equiv 2 (Fin n → ℝ)).symm (bellTransformMatrix n seq *ᵥ w.ofLp)) i =
      if i.1 = 0 then w ⟨0, hn⟩
      else ∑ j ∈ (Finset.univ : Finset (Fin n)).filter (fun j ↦ 1 ≤ j.1 ∧ j.1 ≤ i.1),
        Combinatorics.incompleteBellPoly i.1 j.1 (fun m ↦ invDerivCoeff m seq) * w j := by
  change (bellTransformMatrix n seq *ᵥ w.ofLp) i = _
  rw [Matrix.mulVec, dotProduct]
  split_ifs with hi0
  · rw [Finset.sum_eq_single ⟨0, hn⟩]
    · simp [bellTransformMatrix_apply, hi0]
    · intro j _ hj_ne
      have hj_gt : ¬ (j.1 ≤ i.1) := by
        intro hle
        apply hj_ne
        ext
        exact le_antisymm (hle.trans hi0.le) (Nat.zero_le j.1)
      rw [bellTransformMatrix_apply, ite_eq_right hj_gt, zero_mul]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ _))
  · rw [← Finset.sum_filter_of_ne (p := fun j : Fin n ↦ 1 ≤ j.1 ∧ j.1 ≤ i.1)]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj' := (Finset.mem_filter.mp hj).2
      rw [bellTransformMatrix_apply, ite_eq_left hj'.2]
    · intro j _ hj_ne
      rw [bellTransformMatrix_apply] at hj_ne
      rcases eq_or_lt_of_le (Nat.zero_le j.1) with hj0 | hj1
      · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ i.1)
        have hbell :
            Combinatorics.incompleteBellPoly i.1 j.1 (fun m ↦ invDerivCoeff m seq) = 0 := by
          rw [← hj0, hm, Combinatorics.incompleteBellPoly_succ_zero]
        rw [ite_eq_left (by omega), hbell, zero_mul] at hj_ne
        exact False.elim (hj_ne rfl)
      · by_cases hji : j.1 ≤ i.1
        · exact ⟨hj1, hji⟩
        · rw [ite_eq_right hji, zero_mul] at hj_ne
          exact False.elim (hj_ne rfl)

/-- Lemma 4, equation `\eqref{eq:lem:3-1a}`: for coupled integrator chains
$\xi$ on $[t_0, \infty)$ and $\chi$ on $[t_0, t_0 + \tau)$ with $\chi_1(\tilde{\mu}(t)) = \xi_1(t)$,
$$\xi(t) = \mathfrak{B}_n[\kappa(\Delta \tilde{\mu})] \chi(\tilde{\mu}).$$ -/
theorem state_eq_transformedState {n : ℕ} (hn : 0 < n) {τ : ℝ} (pair : TimeScalePair n τ)
    (t₀ : ℝ) {ξ χ : ℝ → EuclideanSpace ℝ (Fin n)} {dξ dχ : ℝ → ℝ}
    (hξ : IsIntegratorChain hn ξ dξ (Set.Ici t₀))
    (hχ : IsIntegratorChain hn χ dχ (Set.Ico t₀ (t₀ + τ)))
    (hcouple : ∀ t ∈ Set.Ici t₀, χ (shiftedForward pair.μ t₀ t) ⟨0, hn⟩ = ξ t ⟨0, hn⟩) :
    ∀ t ∈ Set.Ici t₀,
      ξ t = transformedState n pair.κ t₀ τ (χ (shiftedForward pair.μ t₀ t))
        (shiftedForward pair.μ t₀ t) := by
  intro t ht
  set s : ℝ := shiftedForward pair.μ t₀ t
  have hs : s ∈ Set.Ico t₀ (t₀ + τ) := shiftedForward_mapsTo pair.isClassM_μ t₀ ht
  have hs_sub : s - t₀ = pair.μ (t - t₀) := by
    dsimp only [s]
    rw [shiftedForward_def, add_sub_cancel_right]
  ext i
  rw [transformedState_def, bellTransformMatrix_mul_eq_coord hn]
  split_ifs with hi0
  · obtain rfl : i = ⟨0, hn⟩ := Fin.ext hi0
    exact (hcouple t ht).symm
  · have hi_pos : 1 ≤ i.1 := Nat.pos_of_ne_zero hi0
    have hi_lt : i.1 < n := i.isLt
    rw [← iteratedDerivWithin_eq_of_integratorChain hn (uniqueDiffOn_Ici t₀) hξ i.1 hi_lt t ht]
    have hcongr :
        EqOn (fun u ↦ ξ u ⟨0, hn⟩)
          ((fun y ↦ χ y ⟨0, hn⟩) ∘ shiftedForward pair.μ t₀) (Set.Ici t₀) :=
      fun u hu ↦ (hcouple u hu).symm
    rw [iteratedDerivWithin_congr hcongr ht]
    have hχ_cd : ContDiffWithinAt ℝ (i.1 : ℕ∞ω) (fun y ↦ χ y ⟨0, hn⟩) (Set.Ico t₀ (t₀ + τ)) s :=
      ((contDiffOn_pred_of_integratorChain hn (uniqueDiffOn_Ico t₀ (t₀ + τ)) hχ).of_le
        (by exact_mod_cast (by omega : i.1 ≤ n - 1))) s hs
    have hμ_cd : ContDiffWithinAt ℝ (i.1 : ℕ∞ω) (shiftedForward pair.μ t₀) (Set.Ici t₀) t :=
      ((contDiffOn_shiftedForward pair.isClassM_μ t₀).of_le
        (by exact_mod_cast (by omega : i.1 ≤ n))) t ht
    rw [iteratedDerivWithin_comp_bellPoly (s₁ := fun y ↦ χ y ⟨0, hn⟩)
      (s₂ := shiftedForward pair.μ t₀) hi_pos hχ_cd hμ_cd (uniqueDiffOn_Ico t₀ (t₀ + τ))
      (uniqueDiffOn_Ici t₀) ht (shiftedForward_mapsTo pair.isClassM_μ t₀) le_rfl]
    refine (Finset.sum_bij (s := Finset.Icc 1 i.1)
      (fun j hj ↦ ⟨j, by have h := (Finset.mem_Icc.mp hj).2; omega⟩)
      (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Icc.mp hj⟩)
      (fun j₁ _ j₂ _ h ↦ Fin.mk.inj h)
      (fun j hj ↦ ⟨j.1, Finset.mem_Icc.mpr (Finset.mem_filter.mp hj).2, Fin.ext rfl⟩)
      (fun j hj ↦ ?_))
    rw [Finset.mem_Icc] at hj
    have hj_lt : j < n := by omega
    rw [iteratedDerivWithin_eq_of_integratorChain hn (uniqueDiffOn_Ico t₀ (t₀ + τ)) hχ j hj_lt s hs,
      mul_comm]
    congr 1
    refine Combinatorics.incompleteBellPoly_congr fun m hm1 hmi ↦ ?_
    rw [derivWithinSeq_def, iteratedDerivWithin_shiftedForward hm1 pair.μ t₀ ht,
      iteratedDerivWithin_timeScalePair_inv pair (sub_nonneg.mpr ht) m hm1 (by omega), ← hs_sub]

/-- Lemma 4, equation `\eqref{eq:lem:3-1b}`: for coupled integrator chains
$\xi$ on $[t_0, \infty)$ and $\chi$ on $[t_0, t_0 + \tau)$ with $\chi_1(\tilde{\mu}(t)) = \xi_1(t)$,
$$\chi(\tilde{\mu}(t)) = \mathfrak{B}_n[\mu(\Delta t)] \xi(t).$$ -/
theorem state_eq_associatedState {n : ℕ} (hn : 0 < n) {τ : ℝ} (pair : TimeScalePair n τ)
    (t₀ : ℝ) {ξ χ : ℝ → EuclideanSpace ℝ (Fin n)} {dξ dχ : ℝ → ℝ}
    (hξ : IsIntegratorChain hn ξ dξ (Set.Ici t₀))
    (hχ : IsIntegratorChain hn χ dχ (Set.Ico t₀ (t₀ + τ)))
    (hcouple : ∀ t ∈ Set.Ici t₀, χ (shiftedForward pair.μ t₀ t) ⟨0, hn⟩ = ξ t ⟨0, hn⟩) :
    ∀ t ∈ Set.Ici t₀,
      χ (shiftedForward pair.μ t₀ t) = associatedState n pair.μ t₀ (ξ t) t := by
  have hcouple_inv := (coupling_iff_inv hn pair t₀ ξ χ).mp hcouple
  intro t ht
  set s : ℝ := shiftedForward pair.μ t₀ t
  have hs : s ∈ Set.Ico t₀ (t₀ + τ) := shiftedForward_mapsTo pair.isClassM_μ t₀ ht
  have ht_eq : shiftedInverse pair.κ t₀ s = t :=
    shiftedInverse_comp_shiftedForward pair t₀ t ht
  have hs_sub : s - t₀ = pair.μ (t - t₀) := by
    dsimp only [s]
    rw [shiftedForward_def, add_sub_cancel_right]
  have hs_mem : s - t₀ ∈ Set.Ico 0 τ := ⟨sub_nonneg.mpr hs.1, by linarith [hs.2]⟩
  ext i
  rw [associatedState_def, bellTransformMatrix_mul_eq_coord hn]
  split_ifs with hi0
  · obtain rfl : i = ⟨0, hn⟩ := Fin.ext hi0
    exact hcouple t ht
  · have hi_pos : 1 ≤ i.1 := Nat.pos_of_ne_zero hi0
    have hi_lt : i.1 < n := i.isLt
    rw [← iteratedDerivWithin_eq_of_integratorChain hn (uniqueDiffOn_Ico t₀ (t₀ + τ))
      hχ i.1 hi_lt s hs]
    have hcongr :
        EqOn (fun y ↦ χ y ⟨0, hn⟩)
          ((fun u ↦ ξ u ⟨0, hn⟩) ∘ shiftedInverse pair.κ t₀) (Set.Ico t₀ (t₀ + τ)) :=
      fun y hy ↦ (hcouple_inv y hy).symm
    rw [iteratedDerivWithin_congr hcongr hs]
    have hξ_cd : ContDiffWithinAt ℝ (i.1 : ℕ∞ω) (fun u ↦ ξ u ⟨0, hn⟩) (Set.Ici t₀) t :=
      ((contDiffOn_pred_of_integratorChain hn (uniqueDiffOn_Ici t₀) hξ).of_le
        (by exact_mod_cast (by omega : i.1 ≤ n - 1))) t ht
    have hκ_cd : ContDiffWithinAt ℝ (i.1 : ℕ∞ω) (shiftedInverse pair.κ t₀)
        (Set.Ico t₀ (t₀ + τ)) s :=
      ((contDiffOn_shiftedInverse pair.isClassK_κ t₀).of_le
        (by exact_mod_cast (by omega : i.1 ≤ n))) s hs
    rw [← ht_eq] at hξ_cd
    rw [iteratedDerivWithin_comp_bellPoly (s₁ := fun u ↦ ξ u ⟨0, hn⟩)
      (s₂ := shiftedInverse pair.κ t₀) hi_pos hξ_cd hκ_cd (uniqueDiffOn_Ici t₀)
      (uniqueDiffOn_Ico t₀ (t₀ + τ)) hs (shiftedInverse_mapsTo hn pair.isClassK_κ t₀) le_rfl,
      ht_eq]
    refine (Finset.sum_bij (s := Finset.Icc 1 i.1)
      (fun j hj ↦ ⟨j, by have h := (Finset.mem_Icc.mp hj).2; omega⟩)
      (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Icc.mp hj⟩)
      (fun j₁ _ j₂ _ h ↦ Fin.mk.inj h)
      (fun j hj ↦ ⟨j.1, Finset.mem_Icc.mpr (Finset.mem_filter.mp hj).2, Fin.ext rfl⟩)
      (fun j hj ↦ ?_))
    rw [Finset.mem_Icc] at hj
    have hj_lt : j < n := by omega
    rw [iteratedDerivWithin_eq_of_integratorChain hn (uniqueDiffOn_Ici t₀) hξ j hj_lt t ht,
      mul_comm]
    congr 1
    refine Combinatorics.incompleteBellPoly_congr fun m hm1 hmi ↦ ?_
    rw [derivWithinSeq_def, iteratedDerivWithin_shiftedInverse hm1 pair.κ t₀ τ hs,
      iteratedDerivWithin_timeScalePair_forward pair hs_mem m hm1 (by omega), hs_sub,
      pair.κ_comp_μ (t - t₀) (sub_nonneg.mpr ht)]

/-- Inner-product expansion of `bellTransformVec n seq` with a vector $w \in \mathbb{R}^n$ over
$1 \le j \le n - 1$. -/
theorem bellTransformVec_inner_eq_sum_Icc {n : ℕ} (hn : 0 < n) (seq : ℕ → ℝ)
    (w : EuclideanSpace ℝ (Fin n)) :
    @inner ℝ _ _ (bellTransformVec n seq) w =
      ∑ j ∈ Finset.Icc 1 (n - 1),
        (if hj : j < n then w ⟨j, hj⟩ else 0) *
          Combinatorics.incompleteBellPoly n j (fun m ↦ invDerivCoeff m seq) := by
  have hfilter :
      @inner ℝ _ _ (bellTransformVec n seq) w =
        ∑ j ∈ (Finset.univ : Finset (Fin n)).filter (fun j ↦ 1 ≤ j.1 ∧ j.1 ≤ n - 1),
          w j * Combinatorics.incompleteBellPoly n j.1 (fun m ↦ invDerivCoeff m seq) := by
    rw [PiLp.inner_apply, ← Finset.sum_filter_of_ne (p := fun j : Fin n ↦ 1 ≤ j.1 ∧ j.1 ≤ n - 1)]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [RCLike.inner_apply, conj_trivial, bellTransformVec_apply]
    · intro j _ hj_ne
      rw [RCLike.inner_apply, conj_trivial, bellTransformVec_apply] at hj_ne
      rcases eq_or_lt_of_le (Nat.zero_le j.1) with hj0 | hj1
      · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hn
        have hbell : Combinatorics.incompleteBellPoly n j.1 (fun m ↦ invDerivCoeff m seq) = 0 := by
          rw [← hj0, hm, Combinatorics.incompleteBellPoly_succ_zero]
        rw [hbell, mul_zero] at hj_ne
        exact False.elim (hj_ne rfl)
      · have hj_lt : j.1 < n := j.isLt
        exact ⟨hj1, by omega⟩
  rw [hfilter]
  refine (Finset.sum_bij (s := Finset.Icc 1 (n - 1))
    (fun j hj ↦ ⟨j, by have h := (Finset.mem_Icc.mp hj).2; omega⟩)
    (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Icc.mp hj⟩)
    (fun j₁ _ j₂ _ h ↦ Fin.mk.inj h)
    (fun j hj ↦ ⟨j.1, Finset.mem_Icc.mpr (Finset.mem_filter.mp hj).2, Fin.ext rfl⟩)
    (fun j hj ↦ ?_)).symm
  have hj' := (Finset.mem_Icc.mp hj).2
  have hj_lt : j < n := by omega
  rw [dite_eq_left hj_lt]

/-- Component top-derivative identity `\eqref{eq:IV-8a}`: for coupled integrator chains $\xi$ on
$[t_0, \infty)$ and $\chi$ on $[t_0, t_0 + \tau)$,
$$d_\xi(t) = \frac{1}{\dot{\kappa}(\Delta \tilde{\mu})^n} d_\chi(\tilde{\mu}) +
  \mathfrak{b}_n[\kappa(\Delta \tilde{\mu})]^T \chi(\tilde{\mu}).$$ -/
theorem topDeriv_xi_eq_transformed {n : ℕ} (hn : 0 < n) {τ : ℝ} (pair : TimeScalePair n τ)
    (t₀ : ℝ) {ξ χ : ℝ → EuclideanSpace ℝ (Fin n)} {dξ dχ : ℝ → ℝ}
    (hξ : IsIntegratorChain hn ξ dξ (Set.Ici t₀))
    (hχ : IsIntegratorChain hn χ dχ (Set.Ico t₀ (t₀ + τ)))
    (hcouple : ∀ t ∈ Set.Ici t₀, χ (shiftedForward pair.μ t₀ t) ⟨0, hn⟩ = ξ t ⟨0, hn⟩) :
    ∀ t ∈ Set.Ici t₀,
      let s := shiftedForward pair.μ t₀ t
      dξ t =
        (derivWithin pair.κ (Set.Ico 0 τ) (s - t₀))⁻¹ ^ n * dχ s +
          @inner ℝ _ _ (bellTransformVec n (derivWithinSeq pair.κ (Set.Ico 0 τ) (s - t₀)))
            (χ s) := by
  intro t ht s
  have hs : s ∈ Set.Ico t₀ (t₀ + τ) := shiftedForward_mapsTo pair.isClassM_μ t₀ ht
  have hs_sub : s - t₀ = pair.μ (t - t₀) := by
    dsimp only [s]
    rw [shiftedForward_def, add_sub_cancel_right]
  rw [← iteratedDerivWithin_top_of_integratorChain hn (uniqueDiffOn_Ici t₀) hξ t ht]
  have hcongr :
      EqOn (fun u ↦ ξ u ⟨0, hn⟩)
        ((fun y ↦ χ y ⟨0, hn⟩) ∘ shiftedForward pair.μ t₀) (Set.Ici t₀) :=
    fun u hu ↦ (hcouple u hu).symm
  rw [iteratedDerivWithin_congr hcongr ht]
  have hχ_cd : ContDiffOn ℝ (n - 1 : ℕ) (fun y ↦ χ y ⟨0, hn⟩) (Set.Ico t₀ (t₀ + τ)) :=
    contDiffOn_pred_of_integratorChain hn (uniqueDiffOn_Ico t₀ (t₀ + τ)) hχ
  have hχ_top :
      HasDerivWithinAt (iteratedDerivWithin (n - 1) (fun y ↦ χ y ⟨0, hn⟩) (Set.Ico t₀ (t₀ + τ)))
        (dχ s) (Set.Ico t₀ (t₀ + τ)) s :=
    hasDerivWithinAt_top_of_integratorChain hn (uniqueDiffOn_Ico t₀ (t₀ + τ)) hχ s hs
  rw [iteratedDerivWithin_comp_bellPoly_of_hasDerivWithinAt (s₁ := fun y ↦ χ y ⟨0, hn⟩)
    (s₂ := shiftedForward pair.μ t₀) hn (uniqueDiffOn_Ici t₀)
    (uniqueDiffOn_Ico t₀ (t₀ + τ)) hχ_cd (contDiffOn_shiftedForward pair.isClassM_μ t₀)
    ht (shiftedForward_mapsTo pair.isClassM_μ t₀) hχ_top]
  rw [add_comm, bellTransformVec_inner_eq_sum_Icc hn]
  congr 1
  · rw [derivWithin_shiftedForward pair.μ t₀ ht, hs_sub,
      derivWithin_pair_forward_one hn pair (sub_nonneg.mpr ht), mul_comm]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    have hj_lt : j < n := by omega
    rw [dite_eq_left hj_lt,
      iteratedDerivWithin_eq_of_integratorChain hn (uniqueDiffOn_Ico t₀ (t₀ + τ)) hχ j hj_lt s hs]
    congr 1
    refine Combinatorics.incompleteBellPoly_congr fun m hm1 hmn ↦ ?_
    rw [derivWithinSeq_def, iteratedDerivWithin_shiftedForward hm1 pair.μ t₀ ht,
      iteratedDerivWithin_timeScalePair_inv pair (sub_nonneg.mpr ht) m hm1 hmn, ← hs_sub]

/-- Component top-derivative identity `\eqref{eq:IV-8b}`: for coupled integrator chains $\xi$ on
$[t_0, \infty)$ and $\chi$ on $[t_0, t_0 + \tau)$,
$$d_\chi(\tilde{\mu}) = \frac{1}{\dot{\mu}(\Delta t)^n} d_\xi(t) +
  \mathfrak{b}_n[\mu(\Delta t)]^T \xi(t).$$ -/
theorem topDeriv_chi_eq_associated {n : ℕ} (hn : 0 < n) {τ : ℝ} (pair : TimeScalePair n τ)
    (t₀ : ℝ) {ξ χ : ℝ → EuclideanSpace ℝ (Fin n)} {dξ dχ : ℝ → ℝ}
    (hξ : IsIntegratorChain hn ξ dξ (Set.Ici t₀))
    (hχ : IsIntegratorChain hn χ dχ (Set.Ico t₀ (t₀ + τ)))
    (hcouple : ∀ t ∈ Set.Ici t₀, χ (shiftedForward pair.μ t₀ t) ⟨0, hn⟩ = ξ t ⟨0, hn⟩) :
    ∀ t ∈ Set.Ici t₀,
      let s := shiftedForward pair.μ t₀ t
      dχ s =
        (derivWithin pair.μ (Set.Ici 0) (t - t₀))⁻¹ ^ n * dξ t +
          @inner ℝ _ _ (bellTransformVec n (derivWithinSeq pair.μ (Set.Ici 0) (t - t₀))) (ξ t) := by
  have hcouple_inv := (coupling_iff_inv hn pair t₀ ξ χ).mp hcouple
  intro t ht s
  have hs : s ∈ Set.Ico t₀ (t₀ + τ) := shiftedForward_mapsTo pair.isClassM_μ t₀ ht
  have ht_eq : shiftedInverse pair.κ t₀ s = t :=
    shiftedInverse_comp_shiftedForward pair t₀ t ht
  have hs_sub : s - t₀ = pair.μ (t - t₀) := by
    dsimp only [s]
    rw [shiftedForward_def, add_sub_cancel_right]
  have hs_mem : s - t₀ ∈ Set.Ico 0 τ := ⟨sub_nonneg.mpr hs.1, by linarith [hs.2]⟩
  rw [← iteratedDerivWithin_top_of_integratorChain hn (uniqueDiffOn_Ico t₀ (t₀ + τ)) hχ s hs]
  have hcongr :
      EqOn (fun y ↦ χ y ⟨0, hn⟩)
        ((fun u ↦ ξ u ⟨0, hn⟩) ∘ shiftedInverse pair.κ t₀) (Set.Ico t₀ (t₀ + τ)) :=
    fun y hy ↦ (hcouple_inv y hy).symm
  rw [iteratedDerivWithin_congr hcongr hs]
  have hξ_cd : ContDiffOn ℝ (n - 1 : ℕ) (fun u ↦ ξ u ⟨0, hn⟩) (Set.Ici t₀) :=
    contDiffOn_pred_of_integratorChain hn (uniqueDiffOn_Ici t₀) hξ
  have hξ_top :
      HasDerivWithinAt (iteratedDerivWithin (n - 1) (fun u ↦ ξ u ⟨0, hn⟩) (Set.Ici t₀))
        (dξ t) (Set.Ici t₀) t :=
    hasDerivWithinAt_top_of_integratorChain hn (uniqueDiffOn_Ici t₀) hξ t ht
  rw [← ht_eq] at hξ_top
  rw [iteratedDerivWithin_comp_bellPoly_of_hasDerivWithinAt (s₁ := fun u ↦ ξ u ⟨0, hn⟩)
    (s₂ := shiftedInverse pair.κ t₀) hn (uniqueDiffOn_Ico t₀ (t₀ + τ))
    (uniqueDiffOn_Ici t₀) hξ_cd (contDiffOn_shiftedInverse pair.isClassK_κ t₀)
    hs (shiftedInverse_mapsTo hn pair.isClassK_κ t₀) hξ_top, ht_eq]
  rw [add_comm, bellTransformVec_inner_eq_sum_Icc hn]
  congr 1
  · rw [derivWithin_shiftedInverse pair.κ t₀ τ hs, hs_sub,
      derivWithin_pair_inv_one hn pair (sub_nonneg.mpr ht), mul_comm]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    have hj_lt : j < n := by omega
    rw [dite_eq_left hj_lt,
      iteratedDerivWithin_eq_of_integratorChain hn (uniqueDiffOn_Ici t₀) hξ j hj_lt t ht]
    congr 1
    refine Combinatorics.incompleteBellPoly_congr fun m hm1 hmn ↦ ?_
    rw [derivWithinSeq_def, iteratedDerivWithin_shiftedInverse hm1 pair.κ t₀ τ hs,
      iteratedDerivWithin_timeScalePair_forward pair hs_mem m hm1 hmn, hs_sub,
      pair.κ_comp_μ (t - t₀) (sub_nonneg.mpr ht)]

/-- Pushforward of an integrator chain along a $C^n$ time-scale map $\varphi : I_1 \to I_2$. -/
theorem timeScale_chain_builder {n : ℕ} (hn : 0 < n) {I₁ I₂ : Set ℝ}
    (hI₁ : UniqueDiffOn ℝ I₁) (hI₂ : UniqueDiffOn ℝ I₂)
    {φ : ℝ → ℝ} (hφ_cd : ContDiffOn ℝ n φ I₁) (hφ_map : MapsTo φ I₁ I₂)
    {y : ℝ → EuclideanSpace ℝ (Fin n)} {dy : ℝ → ℝ} (hy : IsIntegratorChain hn y dy I₂)
    (d_out : ℝ → ℝ)
    (hd_out : ∀ t ∈ I₁,
      (∑ j ∈ Finset.Icc 1 (n - 1),
        iteratedDerivWithin j (fun u ↦ y u ⟨0, hn⟩) I₂ (φ t) *
          Combinatorics.incompleteBellPoly n j (derivWithinSeq φ I₁ t)) +
        dy (φ t) * (derivWithin φ I₁ t) ^ n = d_out t) :
    let x : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦
      (WithLp.equiv 2 (Fin n → ℝ)).symm fun i : Fin n ↦
        iteratedDerivWithin i.1 (fun u ↦ y (φ u) ⟨0, hn⟩) I₁ t
    IsIntegratorChain hn x d_out I₁ ∧ ∀ t ∈ I₁, x t ⟨0, hn⟩ = y (φ t) ⟨0, hn⟩ := by
  intro x
  let y₀ : ℝ → ℝ := fun u ↦ y u ⟨0, hn⟩
  let x₀ : ℝ → ℝ := fun t ↦ y (φ t) ⟨0, hn⟩
  have hy₀_cd : ContDiffOn ℝ (n - 1 : ℕ) y₀ I₂ :=
    contDiffOn_pred_of_integratorChain hn hI₂ hy
  have hx₀_cd : ContDiffOn ℝ (n - 1 : ℕ) x₀ I₁ :=
    hy₀_cd.comp (hφ_cd.of_le (by exact_mod_cast Nat.sub_le n 1)) hφ_map
  refine ⟨?_, fun t _ ↦ by simp [x]⟩
  rw [isIntegratorChain_def]
  refine ⟨fun t ht i ↦ ?_, fun t ht ↦ ?_⟩
  · simpa [x, x₀] using hasDerivWithinAt_iteratedDerivWithin_of_lt hI₁ hx₀_cd i.2 ht
  · have hcongr :
        EqOn (iteratedDerivWithin (n - 1) x₀ I₁)
          (fun t ↦ x t ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) I₁ := by
      intro t _
      simp [x, x₀]
    have hy₀_top := hasDerivWithinAt_top_of_integratorChain hn hI₂ hy (φ t) (hφ_map ht)
    have hcomp_deriv := iteratedDerivWithin_comp_bellPoly_of_hasDerivWithinAt (s₁ := y₀) (s₂ := φ)
      hn hI₁ hI₂ hy₀_cd hφ_cd ht hφ_map hy₀_top
    change iteratedDerivWithin n x₀ I₁ t = _ at hcomp_deriv
    rw [hd_out t ht] at hcomp_deriv
    have hdiff_t : DifferentiableWithinAt ℝ (iteratedDerivWithin (n - 1) x₀ I₁) I₁ t := by
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn) with rfl | hn2
      · simp only [Nat.sub_self, iteratedDerivWithin_zero]
        have hy_d : HasDerivWithinAt y₀ (dy (φ t)) I₂ (φ t) := by
          simpa [y₀] using hy₀_top
        have hφ_cd1 : ContDiffOn ℝ 1 φ I₁ := hφ_cd.of_le le_rfl
        have hφ_d := ((hφ_cd1.differentiableOn one_ne_zero) t ht).hasDerivWithinAt
        exact (hy_d.comp t hφ_d hφ_map).differentiableWithinAt
      · have hn1_pos : 1 ≤ n - 1 := by omega
        have hφ_cd1 : ContDiffOn ℝ 1 φ I₁ :=
          hφ_cd.of_le (by exact_mod_cast (by omega : 1 ≤ n))
        have hφ_d : HasDerivWithinAt φ (derivWithin φ I₁ t) I₁ t :=
          ((hφ_cd1.differentiableOn one_ne_zero) t ht).hasDerivWithinAt
        have hexp :
            EqOn (iteratedDerivWithin (n - 1) x₀ I₁)
              (fun u ↦ ∑ j ∈ Finset.Icc 1 (n - 1),
                iteratedDerivWithin j y₀ I₂ (φ u) *
                  Combinatorics.incompleteBellPoly (n - 1) j (derivWithinSeq φ I₁ u)) I₁ := by
          intro u hu
          exact iteratedDerivWithin_comp_bellPoly (s₁ := y₀) (s₂ := φ) hn1_pos
            (hy₀_cd (φ u) (hφ_map hu))
            ((hφ_cd.of_le (by exact_mod_cast Nat.sub_le n 1)) u hu)
            hI₂ hI₁ hu hφ_map le_rfl
        have hsum_diff :
            DifferentiableWithinAt ℝ
              (fun u ↦ ∑ j ∈ Finset.Icc 1 (n - 1),
                iteratedDerivWithin j y₀ I₂ (φ u) *
                  Combinatorics.incompleteBellPoly (n - 1) j (derivWithinSeq φ I₁ u)) I₁ t := by
          have hterm : ∀ j ∈ Finset.Icc 1 (n - 1),
              DifferentiableWithinAt ℝ
                (fun u ↦ iteratedDerivWithin j y₀ I₂ (φ u) *
                  Combinatorics.incompleteBellPoly (n - 1) j (derivWithinSeq φ I₁ u)) I₁ t := by
            intro j hj
            rw [Finset.mem_Icc] at hj
            have hd₁ : DifferentiableWithinAt ℝ (fun u ↦ iteratedDerivWithin j y₀ I₂ (φ u))
                I₁ t := by
              rcases lt_or_eq_of_le hj.2 with hj_lt | rfl
              · have hd_y := hasDerivWithinAt_iteratedDerivWithin_of_lt hI₂ hy₀_cd hj_lt
                  (hφ_map ht)
                exact (hd_y.comp t hφ_d hφ_map).differentiableWithinAt
              · exact (hy₀_top.comp t hφ_d hφ_map).differentiableWithinAt
            have hd₂ : DifferentiableWithinAt ℝ
                (fun u ↦ Combinatorics.incompleteBellPoly (n - 1) j (derivWithinSeq φ I₁ u))
                I₁ t := by
              obtain ⟨k, hk_eq⟩ := Nat.exists_eq_add_of_le' hn2
              have hk1 : n - 1 = k + 1 := by omega
              have hk2 : n = k + 2 := by omega
              rw [hk1]
              rw [hk2] at hφ_cd
              exact differentiableWithinAt_incompleteBellPoly_derivWithinSeq ht hI₁ hφ_cd
            exact (hd₁.hasDerivWithinAt.mul hd₂.hasDerivWithinAt).differentiableWithinAt
          exact (HasDerivWithinAt.fun_sum
            (A := fun (j : ℕ) u ↦ iteratedDerivWithin j y₀ I₂ (φ u) *
              Combinatorics.incompleteBellPoly (n - 1) j (derivWithinSeq φ I₁ u))
            (A' := fun j ↦ derivWithin
              (fun u ↦ iteratedDerivWithin j y₀ I₂ (φ u) *
                Combinatorics.incompleteBellPoly (n - 1) j (derivWithinSeq φ I₁ u)) I₁ t)
            fun j hj ↦ (hterm j hj).hasDerivWithinAt).differentiableWithinAt
        exact hsum_diff.congr hexp (hexp ht)
    have hn_succ : (n - 1) + 1 = n := Nat.sub_add_cancel hn
    have hd_eq : derivWithin (iteratedDerivWithin (n - 1) x₀ I₁) I₁ t = d_out t := by
      rw [← iteratedDerivWithin_succ, hn_succ]
      exact hcomp_deriv
    have hd_t := hdiff_t.hasDerivWithinAt
    rw [hd_eq] at hd_t
    exact hd_t.congr hcongr (hcongr ht)

private lemma pushforward_taylorJet_forward {n : ℕ} (hn : 0 < n) {τ : ℝ}
    (pair : TimeScalePair n τ) (t₀ t_ref : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    let ξ : ℝ → EuclideanSpace ℝ (Fin n) := taylorJetTrajectory n t_ref v
    let χ : ℝ → EuclideanSpace ℝ (Fin n) := fun y ↦
      (WithLp.equiv 2 (Fin n → ℝ)).symm fun i : Fin n ↦
        iteratedDerivWithin i.1 (fun u ↦ ξ (shiftedInverse pair.κ t₀ u) ⟨0, hn⟩)
          (Set.Ico t₀ (t₀ + τ)) y
    (∃ dχ, IsIntegratorChain hn χ dχ (Set.Ico t₀ (t₀ + τ))) ∧
    (∀ u ∈ Set.Ici t₀, χ (shiftedForward pair.μ t₀ u) ⟨0, hn⟩ = ξ u ⟨0, hn⟩) := by
  intro ξ χ
  have hξ_chain : IsIntegratorChain hn ξ (fun _ ↦ 0) (Set.Ici t₀) :=
    isIntegratorChain_taylorJetTrajectory_on hn t_ref v (Set.Ici t₀)
  let dχ : ℝ → ℝ := fun y ↦
    ∑ j ∈ Finset.Icc 1 (n - 1),
      iteratedDerivWithin j (fun u ↦ ξ u ⟨0, hn⟩) (Set.Ici t₀) (shiftedInverse pair.κ t₀ y) *
        Combinatorics.incompleteBellPoly n j (derivWithinSeq (shiftedInverse pair.κ t₀)
          (Set.Ico t₀ (t₀ + τ)) y)
  have hb := timeScale_chain_builder hn (uniqueDiffOn_Ico t₀ (t₀ + τ)) (uniqueDiffOn_Ici t₀)
    (contDiffOn_shiftedInverse pair.isClassK_κ t₀) (shiftedInverse_mapsTo hn pair.isClassK_κ t₀)
    hξ_chain dχ (fun y _ ↦ by simp [dχ])
  refine ⟨⟨dχ, hb.1⟩, fun u hu ↦ ?_⟩
  have hmem := shiftedForward_mapsTo pair.isClassM_μ t₀ hu
  rw [hb.2 (shiftedForward pair.μ t₀ u) hmem,
    shiftedInverse_comp_shiftedForward pair t₀ u hu]

/-- Left inverse property of the state transformation: for every $v \in \mathbb{R}^n$ and
$t \in [t_0, \infty)$,
$$\mathfrak{B}_n[\kappa(\Delta \tilde{\mu})] \mathfrak{B}_n[\mu(\Delta t)] v = v.$$ -/
theorem transformedState_associatedState {n : ℕ} (hn : 0 < n) {τ : ℝ} (pair : TimeScalePair n τ)
    (t₀ : ℝ) (v : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : t ∈ Set.Ici t₀) :
    transformedState n pair.κ t₀ τ (associatedState n pair.μ t₀ v t)
      (shiftedForward pair.μ t₀ t) = v := by
  have hξ_chain := isIntegratorChain_taylorJetTrajectory_on hn t v (Set.Ici t₀)
  obtain ⟨⟨dχ, hχ_chain⟩, hcouple⟩ := pushforward_taylorJet_forward hn pair t₀ t v
  have h1 := state_eq_transformedState hn pair t₀ hξ_chain hχ_chain hcouple t ht
  have h2 := state_eq_associatedState hn pair t₀ hξ_chain hχ_chain hcouple t ht
  rw [h2, taylorJetTrajectory_self] at h1
  exact h1.symm

/-- Right inverse property of the state transformation: for every $w \in \mathbb{R}^n$ and
$s \in [t_0, t_0 + \tau)$,
$$\mathfrak{B}_n[\mu(\Delta \tilde{\kappa})] \mathfrak{B}_n[\kappa(\Delta s)] w = w.$$ -/
theorem associatedState_transformedState {n : ℕ} (hn : 0 < n) {τ : ℝ} (pair : TimeScalePair n τ)
    (t₀ : ℝ) (w : EuclideanSpace ℝ (Fin n)) {s : ℝ} (hs : s ∈ Set.Ico t₀ (t₀ + τ)) :
    associatedState n pair.μ t₀ (transformedState n pair.κ t₀ τ w s)
      (shiftedInverse pair.κ t₀ s) = w := by
  set t : ℝ := shiftedInverse pair.κ t₀ s
  have ht : t ∈ Set.Ici t₀ := shiftedInverse_mapsTo hn pair.isClassK_κ t₀ hs
  let χ : ℝ → EuclideanSpace ℝ (Fin n) := taylorJetTrajectory n s w
  have hχ_chain : IsIntegratorChain hn χ (fun _ ↦ 0) (Set.Ico t₀ (t₀ + τ)) :=
    isIntegratorChain_taylorJetTrajectory_on hn s w (Set.Ico t₀ (t₀ + τ))
  let dξ : ℝ → ℝ := fun u ↦
    ∑ j ∈ Finset.Icc 1 (n - 1),
      iteratedDerivWithin j (fun y ↦ χ y ⟨0, hn⟩) (Set.Ico t₀ (t₀ + τ))
          (shiftedForward pair.μ t₀ u) *
        Combinatorics.incompleteBellPoly n j (derivWithinSeq (shiftedForward pair.μ t₀)
          (Set.Ici t₀) u)
  have hb := timeScale_chain_builder hn (uniqueDiffOn_Ici t₀) (uniqueDiffOn_Ico t₀ (t₀ + τ))
    (contDiffOn_shiftedForward pair.isClassM_μ t₀) (shiftedForward_mapsTo pair.isClassM_μ t₀)
    hχ_chain dξ (fun u _ ↦ by simp [dξ])
  set ξ : ℝ → EuclideanSpace ℝ (Fin n) := fun u ↦
    (WithLp.equiv 2 (Fin n → ℝ)).symm fun i : Fin n ↦
      iteratedDerivWithin i.1 (fun y ↦ χ (shiftedForward pair.μ t₀ y) ⟨0, hn⟩)
        (Set.Ici t₀) u
  have hcouple : ∀ u ∈ Set.Ici t₀, χ (shiftedForward pair.μ t₀ u) ⟨0, hn⟩ = ξ u ⟨0, hn⟩ :=
    fun u hu ↦ (hb.2 u hu).symm
  have h1 := state_eq_transformedState hn pair t₀ hb.1 hχ_chain hcouple t ht
  have h2 := state_eq_associatedState hn pair t₀ hb.1 hχ_chain hcouple t ht
  have hs_eq : shiftedForward pair.μ t₀ t = s :=
    shiftedForward_comp_shiftedInverse pair t₀ s hs
  dsimp only [χ] at h1 h2
  rw [hs_eq, taylorJetTrajectory_self] at h1 h2
  rw [h1] at h2
  exact h2.symm

/-- Pointwise Bell-vector inner-product identity `\eqref{eq:IV-8p}`: for every $v \in \mathbb{R}^n$
and $t \in [t_0, \infty)$,
$$\dot{\mu}(\Delta t)^n \, \mathfrak{b}_n[\mu(\Delta t)]^T v =
  -\mathfrak{b}_n[\kappa(\mu(\Delta t))]^T \big(\mathfrak{B}_n[\mu(\Delta t)] v\big).$$ -/
theorem bellTransformVec_inner_eq {n : ℕ} (hn : 0 < n) {τ : ℝ} (pair : TimeScalePair n τ)
    (t₀ : ℝ) (v : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : t ∈ Set.Ici t₀) :
    (derivWithin pair.μ (Set.Ici 0) (t - t₀)) ^ n *
        @inner ℝ _ _ (bellTransformVec n (derivWithinSeq pair.μ (Set.Ici 0) (t - t₀))) v =
      -@inner ℝ _ _ (bellTransformVec n (derivWithinSeq pair.κ (Set.Ico 0 τ) (pair.μ (t - t₀))))
        (associatedState n pair.μ t₀ v t) := by
  have hξ_chain := isIntegratorChain_taylorJetTrajectory_on hn t v (Set.Ici t₀)
  obtain ⟨⟨dχ, hχ_chain⟩, hcouple⟩ := pushforward_taylorJet_forward hn pair t₀ t v
  have hstate := state_eq_associatedState hn pair t₀ hξ_chain hχ_chain hcouple t ht
  have ha := topDeriv_xi_eq_transformed hn pair t₀ hξ_chain hχ_chain hcouple t ht
  have hb := topDeriv_chi_eq_associated hn pair t₀ hξ_chain hχ_chain hcouple t ht
  dsimp only at ha hb
  set s : ℝ := shiftedForward pair.μ t₀ t
  have hs_sub : s - t₀ = pair.μ (t - t₀) := by
    dsimp only [s]
    rw [shiftedForward_def, add_sub_cancel_right]
  rw [hs_sub, hstate, taylorJetTrajectory_self] at ha
  rw [taylorJetTrajectory_self] at hb
  simp only [mul_zero, zero_add] at ha hb
  rw [← derivWithin_pair_forward_one hn pair (sub_nonneg.mpr ht), hb] at ha
  linarith

/-- Pointwise equivalence between the prescribed-time feedback controller $\pi(x, s, \tau)$
(`\eqref{eq:th:1-1}`) and the associated control input $u_\mu(\xi, t)$ (`\eqref{eq:th:1-7}`):
for every $v \in \mathbb{R}^n$ and $t \in [t_0, \infty)$ with $s = \tilde{\mu}(t)$,
$$\pi\big(\mathfrak{B}_n[\mu(\Delta t)] v,\, \tilde{\mu}(t),\, \tau\big) = u_\mu(v, t).$$ -/
theorem timeScaleController_eq_associatedControl {n : ℕ} (hn : 0 < n) {τ : ℝ}
    (pair : TimeScalePair n τ) (g : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (π₀ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (t₀ : ℝ)
    (v : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : t ∈ Set.Ici t₀) :
    let s := shiftedForward pair.μ t₀ t
    timeScaleController g (fun _ ↦ pair.κ) π₀ t₀ (associatedState n pair.μ t₀ v t) s τ =
      associatedControl g pair.μ π₀ t₀ v t := by
  intro s
  have hs_sub : s - t₀ = pair.μ (t - t₀) := by
    dsimp only [s]
    rw [shiftedForward_def, add_sub_cancel_right]
  have ht_eq : pair.κ (s - t₀) + t₀ = t := by
    rw [hs_sub, pair.κ_comp_μ (t - t₀) (sub_nonneg.mpr ht), sub_add_cancel]
  have hxκ : transformedState n pair.κ t₀ τ (associatedState n pair.μ t₀ v t) s = v :=
    transformedState_associatedState hn pair t₀ v ht
  rw [timeScaleController_def, associatedControl_def, hxκ, ht_eq, ← hs_sub]
  have hμ_pos : 0 < derivWithin pair.μ (Set.Ici 0) (t - t₀) :=
    (isClassM_def n τ pair.μ).mp pair.isClassM_μ |>.2.2.1 (t - t₀) (sub_nonneg.mpr ht)
  have hμ_ne : derivWithin pair.μ (Set.Ici 0) (t - t₀) ≠ 0 := hμ_pos.ne'
  have hinner := bellTransformVec_inner_eq hn pair t₀ v ht
  rw [← hs_sub] at hinner
  have hseq_κ : derivWithinSeq pair.κ (Set.Ico 0 τ) (s - t₀) 1 =
      (derivWithin pair.μ (Set.Ici 0) (t - t₀))⁻¹ := by
    rw [derivWithinSeq_def, iteratedDerivWithin_one, hs_sub,
      derivWithin_pair_inv_one hn pair (sub_nonneg.mpr ht)]
  have hseq_μ : derivWithinSeq pair.μ (Set.Ici 0) (t - t₀) 1 =
      derivWithin pair.μ (Set.Ici 0) (t - t₀) := by
    rw [derivWithinSeq_def, iteratedDerivWithin_one]
  rw [hseq_κ, hseq_μ]
  have hinner' :
      @inner ℝ _ _
          (bellTransformVec n (derivWithinSeq pair.κ (Set.Ico 0 τ) (s - t₀)))
          (associatedState n pair.μ t₀ v t) =
        -(derivWithin pair.μ (Set.Ici 0) (t - t₀)) ^ n *
          @inner ℝ _ _
            (bellTransformVec n (derivWithinSeq pair.μ (Set.Ici 0) (t - t₀))) v := by
    linarith
  rw [sub_add_cancel, hinner']
  simp only [inv_pow]
  field_simp
  rw [sub_neg_eq_add]

end TransformationIdentities

end Papers.arxiv_2112_08496

end

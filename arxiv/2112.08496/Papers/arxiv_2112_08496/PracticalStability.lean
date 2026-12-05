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

public import Papers.arxiv_2112_08496.StabilityResults

/-!
# Practical Prescribed-Time Attractivity and Stability (`Corollary 3`, Items 2–3)

This module formalizes the transformed and uniform practical prescribed-time attractivity/stability
predicates together with items 2 and 3 of Corollary 3 (`\label{corollary:1}`, `\eqref{eq:cor:1-1}`)
of Section III of Shakouri and Assadian (`arXiv:2112.08496v1`).

## Main declarations

- `Papers.arxiv_2112_08496.IsTransformedPracticallyPrescribedTimeAttractive`,
  `Papers.arxiv_2112_08496.IsTransformedPracticallyPrescribedTimeStableAt`,
  `Papers.arxiv_2112_08496.IsTimeScaleUniformlyPracticallyPrescribedTimeStable`, and
  `Papers.arxiv_2112_08496.IsTransformedUniformlyPracticallyPrescribedTimeStable`: transformed
  and uniform practical prescribed-time attractivity/stability predicates requiring left-limit
  existence.
- `Papers.arxiv_2112_08496.corollary3_item2_attractive`: global practical prescribed-time
  attractivity equivalence (`\eqref{eq:cor:1-1}`).
- `Papers.arxiv_2112_08496.corollary3_item3_stable_at` and
  `Papers.arxiv_2112_08496.corollary3_item3_uniformlyStable`: global (uniform) practical
  prescribed-time stability equivalences.

## Source correspondence

Formalizes Section III (`\label{corollary:1}`, items 2–3, `\eqref{eq:cor:1-1}`) of
`root.tex` (`arXiv:2112.08496v1`).

## Formalization Notes

Item 3 inherits the Lyapunov stability repair from item 1 (`StabilityResults.lean`,
`README.md#formalization-notes`).
-/

@[expose] public section

namespace Papers.arxiv_2112_08496

open Filter Finset Matrix Set
open scoped Topology

section PracticalStabilityAndAttractivity

/-- Transformed practical prescribed-time attractivity (`\eqref{eq:cor:1-1}`): for every
$\tau \in \mathcal{T}$ and solution $\xi$ of `(14)` on $[t_0, \infty)$, the limit
$\lim_{t \to \infty} \|\mathfrak{B}_n[\mu(\Delta t)]\xi(t)\|$ exists and is $\le \varsigma$. -/
def IsTransformedPracticallyPrescribedTimeAttractive {n : ℕ} (hn : 0 < n)
    (sys : NormalFormSystem n) (μ : ℝ → ℝ → ℝ)
    (π₀ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (t₀ : ℝ) (T : Set ℝ) (ς : ℝ) : Prop :=
  ∀ τ ∈ T, ∀ fμ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ,
    (∀ ξ' t, t ∈ Set.Ici t₀ →
      fμ ξ' t ∈ sys.F (associatedState n (μ τ) t₀ ξ' t)
        (associatedControl sys.g (μ τ) π₀ t₀ ξ' t) (μ τ (t - t₀) + t₀)) →
    ∀ ξ : ℝ → EuclideanSpace ℝ (Fin n),
      IsTransformedSolution hn (μ τ) π₀ fμ t₀ ξ (Set.Ici t₀) →
      ∃ l : ℝ, l ≤ ς ∧
        Tendsto (fun t ↦ ‖associatedState n (μ τ) t₀ (ξ t) t‖) atTop (nhds l)

/-- Transformed practical prescribed-time stability at fixed $t_0$. -/
def IsTransformedPracticallyPrescribedTimeStableAt {n : ℕ} (hn : 0 < n)
    (sys : NormalFormSystem n) (μ : ℝ → ℝ → ℝ)
    (π₀ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (t₀ : ℝ) (T : Set ℝ) (ς : ℝ) : Prop :=
  IsTransformedAssociatedStateStableAt hn sys μ π₀ t₀ T ∧
  IsTransformedPracticallyPrescribedTimeAttractive hn sys μ π₀ t₀ T ς

/-- Uniform time-scale practical prescribed-time stability across all $t_0 \ge 0$. -/
def IsTimeScaleUniformlyPracticallyPrescribedTimeStable {n : ℕ} (hn : 0 < n)
    (sys : NormalFormSystem n) (κ : ℝ → ℝ → ℝ)
    (π₀ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (T : Set ℝ) (ς : ℝ) : Prop :=
  IsTimeScaleUniformlyLyapunovStable hn sys κ π₀ T ∧
  ∀ t₀ : ℝ, 0 ≤ t₀ →
    IsPracticallyPrescribedTimeAttractive hn sys t₀ (timeScaleController sys.g κ π₀ t₀) T ς

/-- Uniform transformed practical prescribed-time stability. -/
def IsTransformedUniformlyPracticallyPrescribedTimeStable {n : ℕ} (hn : 0 < n)
    (sys : NormalFormSystem n) (μ : ℝ → ℝ → ℝ)
    (π₀ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (T : Set ℝ) (ς : ℝ) : Prop :=
  IsTransformedUniformlyAssociatedStateStable hn sys μ π₀ T ∧
  ∀ t₀ : ℝ, 0 ≤ t₀ → IsTransformedPracticallyPrescribedTimeAttractive hn sys μ π₀ t₀ T ς

theorem isTransformedPracticallyPrescribedTimeAttractive_def {n : ℕ} (hn : 0 < n)
    (sys : NormalFormSystem n) (μ : ℝ → ℝ → ℝ)
    (π₀ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (t₀ : ℝ) (T : Set ℝ) (ς : ℝ) :
    IsTransformedPracticallyPrescribedTimeAttractive hn sys μ π₀ t₀ T ς ↔
      ∀ τ ∈ T, ∀ fμ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ,
        (∀ ξ' t, t ∈ Set.Ici t₀ →
          fμ ξ' t ∈ sys.F (associatedState n (μ τ) t₀ ξ' t)
            (associatedControl sys.g (μ τ) π₀ t₀ ξ' t) (μ τ (t - t₀) + t₀)) →
        ∀ ξ : ℝ → EuclideanSpace ℝ (Fin n),
          IsTransformedSolution hn (μ τ) π₀ fμ t₀ ξ (Set.Ici t₀) →
          ∃ l : ℝ, l ≤ ς ∧
            Tendsto (fun t ↦ ‖associatedState n (μ τ) t₀ (ξ t) t‖) atTop (nhds l) :=
  Iff.rfl

theorem isTransformedPracticallyPrescribedTimeStableAt_def {n : ℕ} (hn : 0 < n)
    (sys : NormalFormSystem n) (μ : ℝ → ℝ → ℝ)
    (π₀ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (t₀ : ℝ) (T : Set ℝ) (ς : ℝ) :
    IsTransformedPracticallyPrescribedTimeStableAt hn sys μ π₀ t₀ T ς ↔
      IsTransformedAssociatedStateStableAt hn sys μ π₀ t₀ T ∧
      IsTransformedPracticallyPrescribedTimeAttractive hn sys μ π₀ t₀ T ς :=
  Iff.rfl

theorem isTimeScaleUniformlyPracticallyPrescribedTimeStable_def {n : ℕ} (hn : 0 < n)
    (sys : NormalFormSystem n) (κ : ℝ → ℝ → ℝ)
    (π₀ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (T : Set ℝ) (ς : ℝ) :
    IsTimeScaleUniformlyPracticallyPrescribedTimeStable hn sys κ π₀ T ς ↔
      IsTimeScaleUniformlyLyapunovStable hn sys κ π₀ T ∧
      ∀ t₀ : ℝ, 0 ≤ t₀ →
        IsPracticallyPrescribedTimeAttractive hn sys t₀ (timeScaleController sys.g κ π₀ t₀) T ς :=
  Iff.rfl

theorem isTransformedUniformlyPracticallyPrescribedTimeStable_def {n : ℕ} (hn : 0 < n)
    (sys : NormalFormSystem n) (μ : ℝ → ℝ → ℝ)
    (π₀ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (T : Set ℝ) (ς : ℝ) :
    IsTransformedUniformlyPracticallyPrescribedTimeStable hn sys μ π₀ T ς ↔
      IsTransformedUniformlyAssociatedStateStable hn sys μ π₀ T ∧
      ∀ t₀ : ℝ, 0 ≤ t₀ → IsTransformedPracticallyPrescribedTimeAttractive hn sys μ π₀ t₀ T ς :=
  Iff.rfl

private lemma tendsto_norm_left_of_transformed {n : ℕ} (hn : 0 < n) (t₀ : ℝ) {T : Set ℝ}
    {μ κ : ℝ → ℝ → ℝ}
    (hμ : ∀ τ ∈ T, IsClassM n τ (μ τ))
    (hκ : ∀ τ ∈ T, IsClassK n τ (κ τ))
    (hκμ : ∀ τ ∈ T, ∀ t ∈ Set.Ici 0, κ τ (μ τ t) = t)
    (hμκ : ∀ τ ∈ T, ∀ s ∈ Set.Ico 0 τ, μ τ (κ τ s) = s)
    {τ : ℝ} (hτ : τ ∈ T)
    {x ξ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hstate : ∀ t ∈ Set.Ici t₀,
      x (shiftedForward (μ τ) t₀ t) = associatedState n (μ τ) t₀ (ξ t) t)
    {l : ℝ} (hl : Tendsto (fun t ↦ ‖associatedState n (μ τ) t₀ (ξ t) t‖) atTop (nhds l)) :
    Tendsto (fun s ↦ ‖x s‖) (nhdsWithin (t₀ + τ) (Set.Iio (t₀ + τ))) (nhds l) := by
  have hτ_pos : 0 < τ := (hκ τ hτ).1
  have hginv_tendsto :
      Tendsto (shiftedInverse (κ τ) t₀) (nhdsWithin (t₀ + τ) (Set.Iio (t₀ + τ))) atTop := by
    have hsub :
        Tendsto (fun s : ℝ ↦ s - t₀) (nhdsWithin (t₀ + τ) (Set.Iio (t₀ + τ)))
          (nhdsWithin τ (Set.Iio τ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hcont : ContinuousAt (fun s : ℝ ↦ s - t₀) (t₀ + τ) :=
          continuousAt_id.sub continuousAt_const
        have htend : Tendsto (fun s : ℝ ↦ s - t₀) (nhds (t₀ + τ)) (nhds τ) := by
          simpa using hcont.tendsto
        exact htend.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with s hs
        change s - t₀ < τ
        linarith [hs.out]
    have hcomp : Tendsto (fun s : ℝ ↦ κ τ (s - t₀))
        (nhdsWithin (t₀ + τ) (Set.Iio (t₀ + τ))) atTop :=
      (hκ τ hτ).2.2.2.2.comp hsub
    exact tendsto_atTop_add_const_right (nhdsWithin (t₀ + τ) (Set.Iio (t₀ + τ))) t₀ hcomp
  refine (hl.comp hginv_tendsto).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (by linarith : t₀ < t₀ + τ)] with s hs
  have hs_ico : s ∈ Set.Ico t₀ (t₀ + τ) := ⟨hs.1.le, hs.2⟩
  have ht_ici : shiftedInverse (κ τ) t₀ s ∈ Set.Ici t₀ :=
    shiftedInverse_mapsTo hn (hκ τ hτ) t₀ hs_ico
  have hst := hstate (shiftedInverse (κ τ) t₀ s) ht_ici
  have hfc := shiftedForward_comp_shiftedInverse_family hμ hκ hκμ hμκ hτ t₀ s hs_ico
  rw [hfc] at hst
  change ‖associatedState n (μ τ) t₀ (ξ (shiftedInverse (κ τ) t₀ s))
    (shiftedInverse (κ τ) t₀ s)‖ = ‖x s‖
  rw [hst]

private lemma tendsto_norm_transformed_of_left {n : ℕ} (t₀ : ℝ) {T : Set ℝ}
    {μ : ℝ → ℝ → ℝ} (hμ : ∀ τ ∈ T, IsClassM n τ (μ τ))
    {τ : ℝ} (hτ : τ ∈ T)
    {x ξ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hstate : ∀ t ∈ Set.Ici t₀,
      x (shiftedForward (μ τ) t₀ t) = associatedState n (μ τ) t₀ (ξ t) t)
    {l : ℝ}
    (hl : Tendsto (fun s ↦ ‖x s‖) (nhdsWithin (t₀ + τ) (Set.Iio (t₀ + τ))) (nhds l)) :
    Tendsto (fun t ↦ ‖associatedState n (μ τ) t₀ (ξ t) t‖) atTop (nhds l) := by
  have hgfwd_tendsto :
      Tendsto (shiftedForward (μ τ) t₀) atTop (nhdsWithin (t₀ + τ) (Set.Iio (t₀ + τ))) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hsub : Tendsto (fun t : ℝ ↦ t - t₀) atTop atTop :=
        tendsto_atTop_add_const_right atTop (-t₀) tendsto_id
      have hcomp : Tendsto (fun t : ℝ ↦ μ τ (t - t₀)) atTop (nhds τ) :=
        (hμ τ hτ).2.2.2.2.2.comp hsub
      change Tendsto (fun t : ℝ ↦ μ τ (t - t₀) + t₀) atTop (nhds (t₀ + τ))
      simpa [add_comm] using hcomp.add_const t₀
    · filter_upwards [eventually_ge_atTop t₀] with t ht
      exact (shiftedForward_mapsTo (hμ τ hτ) t₀ ht).2
  refine (hl.comp hgfwd_tendsto).congr' ?_
  filter_upwards [eventually_ge_atTop t₀] with t ht
  change ‖x (shiftedForward (μ τ) t₀ t)‖ = ‖associatedState n (μ τ) t₀ (ξ t) t‖
  rw [hstate t ht]

/-- **Corollary 3, item 2** (`\label{corollary:1}`, `\eqref{eq:cor:1-1}`):
for any initial time $t_0 \ge 0$ and error level $\varsigma \ge 0$, the closed-loop system `(1)` is
globally practically prescribed-time attractive with error $\varsigma$ at every
$\tau \in \mathcal{T}$ if and only if every trajectory $\xi$ of the transformed system `(14)`
admits a limit $\lim_{t \to \infty} \|\mathfrak{B}_n[\mu(\Delta t)]\xi(t)\| \le \varsigma$. -/
theorem corollary3_item2_attractive {n : ℕ} (hn : 0 < n)
    (sys : NormalFormSystem n) (t₀ : ℝ) (ht₀ : 0 ≤ t₀) (T : Set ℝ)
    (μ κ : ℝ → ℝ → ℝ)
    (hμ : ∀ τ ∈ T, IsClassM n τ (μ τ))
    (hκ : ∀ τ ∈ T, IsClassK n τ (κ τ))
    (hκμ : ∀ τ ∈ T, ∀ t ∈ Set.Ici 0, κ τ (μ τ t) = t)
    (hμκ : ∀ τ ∈ T, ∀ s ∈ Set.Ico 0 τ, μ τ (κ τ s) = s)
    (π₀ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (ς : ℝ) :
    IsPracticallyPrescribedTimeAttractive hn sys t₀ (timeScaleController sys.g κ π₀ t₀) T ς ↔
      IsTransformedPracticallyPrescribedTimeAttractive hn sys μ π₀ t₀ T ς := by
  rw [isPracticallyPrescribedTimeAttractive_def,
    isTransformedPracticallyPrescribedTimeAttractive_def]
  constructor
  · intro hAttr τ hτ fμ hfμ ξ hξ
    obtain ⟨f', hf', x, _, hx_sol, hstate, _⟩ :=
      exists_normalForm_of_transformed_family hn sys t₀ ht₀ hμ hκ hκμ hμκ hτ π₀ fμ hfμ ξ hξ
    obtain ⟨l, hl_le, hl⟩ := hAttr τ hτ f' hf' x hx_sol
    exact ⟨l, hl_le, tendsto_norm_transformed_of_left t₀ hμ hτ hstate hl⟩
  · intro hAttr τ hτ f' hf' x hx
    obtain ⟨fμ, hfμ, ξ, _, hξ_sol, hstate, _⟩ :=
      exists_transformed_of_normalForm_family hn sys t₀ ht₀ hμ hκ hκμ hμκ hτ π₀ f' hf' x hx
    obtain ⟨l, hl_le, hl⟩ := hAttr τ hτ fμ hfμ ξ hξ_sol
    exact ⟨l, hl_le, tendsto_norm_left_of_transformed hn t₀ hμ hκ hκμ hμκ hτ hstate hl⟩

/-- **Corollary 3, item 3 (fixed $t_0$)**:
the closed-loop system `(1)` is globally practically prescribed-time stable at $t_0$ if and only if
the transformed associated state is globally Lyapunov stable with respect to $\xi(t_0)$ and the
transformed system is globally practically prescribed-time attractive. -/
theorem corollary3_item3_stable_at {n : ℕ} (hn : 0 < n)
    (sys : NormalFormSystem n) (t₀ : ℝ) (ht₀ : 0 ≤ t₀) (T : Set ℝ)
    (μ κ : ℝ → ℝ → ℝ)
    (hμ : ∀ τ ∈ T, IsClassM n τ (μ τ))
    (hκ : ∀ τ ∈ T, IsClassK n τ (κ τ))
    (hκμ : ∀ τ ∈ T, ∀ t ∈ Set.Ici 0, κ τ (μ τ t) = t)
    (hμκ : ∀ τ ∈ T, ∀ s ∈ Set.Ico 0 τ, μ τ (κ τ s) = s)
    (π₀ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (ς : ℝ) :
    IsPracticallyPrescribedTimeStableAt hn sys t₀ (timeScaleController sys.g κ π₀ t₀) T ς ↔
      IsTransformedPracticallyPrescribedTimeStableAt hn sys μ π₀ t₀ T ς := by
  rw [isPracticallyPrescribedTimeStableAt_def, isTransformedPracticallyPrescribedTimeStableAt_def]
  exact and_congr
    (corollary3_item1_exact_iff_at hn sys t₀ ht₀ T μ κ hμ hκ hκμ hμκ π₀)
    (corollary3_item2_attractive hn sys t₀ ht₀ T μ κ hμ hκ hκμ hμκ π₀ ς)

/-- **Corollary 3, item 3 (uniform in $t_0 \ge 0$)**:
the closed-loop system `(1)` is globally uniformly practically prescribed-time stable if and only
if the transformed associated state is globally uniformly Lyapunov stable with respect to
$\xi(t_0)$ and the transformed system is globally practically prescribed-time attractive for all
$t_0 \ge 0$. -/
theorem corollary3_item3_uniformlyStable {n : ℕ} (hn : 0 < n)
    (sys : NormalFormSystem n) (T : Set ℝ)
    (μ κ : ℝ → ℝ → ℝ)
    (hμ : ∀ τ ∈ T, IsClassM n τ (μ τ))
    (hκ : ∀ τ ∈ T, IsClassK n τ (κ τ))
    (hκμ : ∀ τ ∈ T, ∀ t ∈ Set.Ici 0, κ τ (μ τ t) = t)
    (hμκ : ∀ τ ∈ T, ∀ s ∈ Set.Ico 0 τ, μ τ (κ τ s) = s)
    (π₀ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (ς : ℝ) :
    IsTimeScaleUniformlyPracticallyPrescribedTimeStable hn sys κ π₀ T ς ↔
      IsTransformedUniformlyPracticallyPrescribedTimeStable hn sys μ π₀ T ς := by
  rw [isTimeScaleUniformlyPracticallyPrescribedTimeStable_def,
    isTransformedUniformlyPracticallyPrescribedTimeStable_def]
  exact and_congr
    (corollary3_item1_exact_iff_uniform hn sys T μ κ hμ hκ hκμ hμκ π₀)
    (forall₂_congr fun t₀ ht₀ ↦
      corollary3_item2_attractive hn sys t₀ ht₀ T μ κ hμ hκ hκμ hμκ π₀ ς)

end PracticalStabilityAndAttractivity

end Papers.arxiv_2112_08496

end

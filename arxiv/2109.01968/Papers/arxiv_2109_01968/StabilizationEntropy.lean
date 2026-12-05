module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Nicolas Garcia, Christoph Kawan, and Serdar Yüksel,
"Ergodicity of Controlled Stochastic Nonlinear Systems under Information Constraints:
Refined Bounds via Splitting", arXiv:2109.01968 (v1), https://arxiv.org/abs/2109.01968.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2109_01968.AsymptoticErgodicity
public import Papers.arxiv_2109_01968.Defs

/-!
# Spanning Control Sets, Stabilization Entropy, and the Channel Capacity Upper Bound

This module formalizes finite-horizon $(T, D, E, F, \rho, R)$-spanning open-loop control sets on a
coordinate subset $p \subseteq \{0, \dots, N - 1\}$, minimal spanning cardinalities, the
split-state $(D, E, F, \rho, R)$-stabilization entropy, the $\varepsilon$-perturbed occupation-rate
family $R_\varepsilon$, and the fundamental inequality bounding stabilization entropy by the
noiseless channel capacity $C = \log_2 |\mathcal{M}|$ whenever a causal coding--control policy
renders the closed-loop state process asymptotically mean stationary (AMS) ergodic
(`arXiv:2109.01968v1`, Section IV-A).

## Main declarations

- **Spanning control sets**:
  - `IsSpanningControlSet`: $(T, D, E, F, \rho, R)$-spanning property for a set $S$ of length-$T$
    control sequences with respect to coordinate projections `coordProj p` and `coordProj pᶜ`.
  - `isSpanningControlSet_iff`, `isSpanningControlSet_iff_indicator_sum`: definitional and
    `{0, 1}`-indicator Cesàro sum characterizations of spanning control sets.
  - `IsSpanningControlSet.mono`, `IsSpanningControlSet.mono_rate`,
    `IsSpanningControlSet.nonempty`: monotonicity in the control set and rate thresholds, and
    nonemptiness when $\rho < 1$.
- **Minimal spanning cardinality and stabilization entropy**:
  - `minSpanningCard`, `minSpanningCard_eq_top_iff`, `minSpanningCard_ne_top_iff`,
    `minSpanningCard_le_card`, `exists_finset_spanning_eq_minSpanningCard`,
    `one_le_minSpanningCard`: smallest cardinality $s(T, D, E, F, \rho, R)$ in $\mathbb{N}_\infty$
    of a finite spanning control set.
  - `enatLog2`, `enatLog2_top`, `enatLog2_natCast_of_pos`, `enatLog2_mono`: extended binary
    logarithm $\mathbb{N}_\infty \to \overline{\mathbb{R}}$.
  - `stabilizationEntropy`, `stabilizationEntropy_nonneg`, `minSpanningCard_eventually_ne_top`,
    `coe_le_stabilizationEntropy_of_eventually_le`: stabilization entropy
    $h(D, E, F, \rho, R) = \limsup_{T \to \infty} \frac{1}{T} \log_2 s(T, D, E, F, \rho, R)$ in
    $\overline{\mathbb{R}}$, nonnegativity for $\rho < 1$, and asymptotic lower-bound transfer.
- **Perturbed occupation-rate family and capacity upper bound**:
  - `epsRateFamily`, `epsRateFamily_mono`, `one_sub_epsRateFamily_le`,
    `sub_le_one_sub_epsRateFamily`, `abs_sub_one_sub_epsRateFamily_le`,
    `exists_pos_epsRateFamily_valid`: the $\varepsilon$-rate family $R_\varepsilon$ associated with
    product occupation weights $\kappa_{j,k,l} = Q_0(\psi_p^{-1}(D_j \times E_k)) \nu(F_l)$ and
    its small-$\varepsilon$ well-definedness and total-defect bounds.
  - `stabilizationEntropy_le_channelCapacity_of_ae_tendsto`: modular capacity bound
    $h(D, E, F, \rho, R_\varepsilon) \le C$ from almost-sure joint occupation convergence.
  - `stabilizationEntropy_epsRateFamily_le_channelCapacity_of_pos`,
    `stabilizationEntropy_epsRateFamily_le_channelCapacity`: closed-loop AMS ergodic stabilization
    entropy bound $h(D, E, F, \rho, R_\varepsilon) \le C$.

## Source correspondence

Corresponds to `GKYJournal2021.tex` (`arXiv:2109.01968v1`),
Section IV-A (lines 292--395):
- Definition 3 (`\label{spanningdef}`, lines 293--313): `IsSpanningControlSet`,
  `isSpanningControlSet_iff_indicator_sum`, `IsSpanningControlSet.mono`,
  `IsSpanningControlSet.nonempty`.
- Definition 4 (`\label{thm;defofsets}`, lines 317--323): `minSpanningCard`, `enatLog2`,
  `stabilizationEntropy`, `stabilizationEntropy_nonneg`.
- Lemma 1 (`\label{myNewLemma}`, Eq. `\label{eq_centbound}`, lines 327--395): `epsRateFamily`,
  `exists_pos_epsRateFamily_valid`, `stabilizationEntropy_le_channelCapacity_of_ae_tendsto`,
  `stabilizationEntropy_epsRateFamily_le_channelCapacity`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Finset Topology

namespace Papers.arxiv_2109_01968

/-! ### Extended real multiplication helper -/

section ERealHelpers

private lemma ereal_coe_mul_mono_of_nonneg {c : ℝ} (hc : 0 ≤ c) :
    Monotone (fun x : EReal ↦ (c : EReal) * x) := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · intro _ _ _; simp
  · intro x y hxy
    dsimp only
    induction x using EReal.rec with
    | bot => rw [EReal.coe_mul_bot_of_pos hc_pos]; exact bot_le
    | coe a =>
      induction y using EReal.rec with
      | bot => exact absurd hxy (not_le_of_gt (EReal.bot_lt_coe a))
      | coe b =>
        rw [← EReal.coe_mul, ← EReal.coe_mul, EReal.coe_le_coe_iff]
        exact mul_le_mul_of_nonneg_left (EReal.coe_le_coe_iff.mp hxy) hc
      | top => rw [EReal.coe_mul_top_of_pos hc_pos]; exact le_top
    | top => rw [top_le_iff.mp hxy]

end ERealHelpers

/-! ### Spanning open-loop control sets -/

section SpanningControlSets

/-- A set `S` of length-`T` open-loop control sequences is `(T, D, E, F, ρ, R)`-spanning on
coordinate subset `p` if there exists a measurable event `Ωtilde ⊆ Ω` with probability at least
`1 - ρ` on which every sample `ω ∈ Ωtilde` admits a control sequence `u ∈ S` whose open-loop
trajectory visits `D j × E k × F l` for at least a `(1 - R j k l)`-fraction of the horizon
`0, …, T - 1` for all `(j, k, l)`. -/
def IsSpanningControlSet {N N' d e f_card : ℕ} {Ω W : Type*} [MeasurableSpace Ω]
    (f : (Fin N → ℝ) × W → (Fin N → ℝ)) (B : Matrix (Fin N) (Fin N') ℝ) (p : Finset (Fin N))
    (x₀ : Ω → Fin N → ℝ) (w : ℕ → Ω → W) (P : Measure Ω) (T : ℕ)
    (D : Fin d → Set (Fin #p → ℝ)) (E : Fin e → Set (Fin #(pᶜ) → ℝ))
    (F : Fin f_card → Set W) (ρ : ℝ) (R : Fin d → Fin e → Fin f_card → ℝ)
    (S : Set (Fin T → Fin N' → ℝ)) : Prop :=
  ∃ Ωtilde : Set Ω, MeasurableSet Ωtilde ∧ 1 - ρ ≤ P.real Ωtilde ∧
    ∀ ω ∈ Ωtilde, ∃ u ∈ S, ∀ (j : Fin d) (k : Fin e) (l : Fin f_card),
      1 - R j k l ≤ (T : ℝ)⁻¹ *
        ((@Finset.filter (Fin T) (fun t : Fin T ↦
          let xt := openLoopState f B (x₀ ω) (extendControl u) (fun s ↦ w s ω) t
          coordProj p xt ∈ D j ∧ coordProj pᶜ xt ∈ E k ∧ w t ω ∈ F l)
          (Classical.decPred _) Finset.univ).card : ℝ)

lemma isSpanningControlSet_def {N N' d e f_card : ℕ} {Ω W : Type*} [MeasurableSpace Ω]
    (f : (Fin N → ℝ) × W → (Fin N → ℝ)) (B : Matrix (Fin N) (Fin N') ℝ) (p : Finset (Fin N))
    (x₀ : Ω → Fin N → ℝ) (w : ℕ → Ω → W) (P : Measure Ω) (T : ℕ)
    (D : Fin d → Set (Fin #p → ℝ)) (E : Fin e → Set (Fin #(pᶜ) → ℝ))
    (F : Fin f_card → Set W) (ρ : ℝ) (R : Fin d → Fin e → Fin f_card → ℝ)
    (S : Set (Fin T → Fin N' → ℝ)) :
    IsSpanningControlSet f B p x₀ w P T D E F ρ R S =
      (∃ Ωtilde : Set Ω, MeasurableSet Ωtilde ∧ 1 - ρ ≤ P.real Ωtilde ∧
        ∀ ω ∈ Ωtilde, ∃ u ∈ S, ∀ (j : Fin d) (k : Fin e) (l : Fin f_card),
          1 - R j k l ≤ (T : ℝ)⁻¹ *
            ((@Finset.filter (Fin T) (fun t : Fin T ↦
              let xt := openLoopState f B (x₀ ω) (extendControl u) (fun s ↦ w s ω) t
              coordProj p xt ∈ D j ∧ coordProj pᶜ xt ∈ E k ∧ w t ω ∈ F l)
              (Classical.decPred _) Finset.univ).card : ℝ)) := rfl

@[simp, grind =]
lemma isSpanningControlSet_iff {N N' d e f_card : ℕ} {Ω W : Type*} [MeasurableSpace Ω]
    {f : (Fin N → ℝ) × W → (Fin N → ℝ)} {B : Matrix (Fin N) (Fin N') ℝ} {p : Finset (Fin N)}
    {x₀ : Ω → Fin N → ℝ} {w : ℕ → Ω → W} {P : Measure Ω} {T : ℕ}
    {D : Fin d → Set (Fin #p → ℝ)} {E : Fin e → Set (Fin #(pᶜ) → ℝ)} {F : Fin f_card → Set W}
    {ρ : ℝ} {R : Fin d → Fin e → Fin f_card → ℝ} {S : Set (Fin T → Fin N' → ℝ)} :
    IsSpanningControlSet f B p x₀ w P T D E F ρ R S ↔
      ∃ Ωtilde : Set Ω, MeasurableSet Ωtilde ∧ 1 - ρ ≤ P.real Ωtilde ∧
        ∀ ω ∈ Ωtilde, ∃ u ∈ S, ∀ (j : Fin d) (k : Fin e) (l : Fin f_card),
          1 - R j k l ≤ (T : ℝ)⁻¹ *
            ((@Finset.filter (Fin T) (fun t : Fin T ↦
              let xt := openLoopState f B (x₀ ω) (extendControl u) (fun s ↦ w s ω) t
              coordProj p xt ∈ D j ∧ coordProj pᶜ xt ∈ E k ∧ w t ω ∈ F l)
              (Classical.decPred _) Finset.univ).card : ℝ) := Iff.rfl

/-- For any horizon `T`, initial state `z₀`, length-`T` control sequence `u`, and noise path `w`,
the cardinality of the set of times `t : Fin T` at which the split open-loop trajectory visits
`D_set × E_set × F_set` equals the sum over `Finset.range T` of the product of `{0, 1}`-indicators.
-/
theorem card_filter_openLoopState_eq_sum_indicator {N N' T : ℕ} {W : Type*}
    (f : (Fin N → ℝ) × W → (Fin N → ℝ)) (B : Matrix (Fin N) (Fin N') ℝ)
    (p : Finset (Fin N)) (z₀ : Fin N → ℝ) (u : Fin T → Fin N' → ℝ) (w : ℕ → W)
    (D_set : Set (Fin #p → ℝ)) (E_set : Set (Fin #(pᶜ) → ℝ)) (F_set : Set W) :
    ((@Finset.filter (Fin T) (fun t : Fin T ↦
        let xt := openLoopState f B z₀ (extendControl u) w t
        coordProj p xt ∈ D_set ∧ coordProj pᶜ xt ∈ E_set ∧ w t ∈ F_set)
        (Classical.decPred _) Finset.univ).card : ℝ) =
      ∑ t ∈ Finset.range T,
        ((coordSplitEquiv p) ⁻¹' (D_set ×ˢ E_set)).indicator (1 : (Fin N → ℝ) → ℝ)
          (openLoopState f B z₀ (extendControl u) w t) *
          F_set.indicator (1 : W → ℝ) (w t) := by
  classical
  rw [Finset.filter_congr_decidable, ← Fin.sum_univ_eq_sum_range]
  have hcard :
      ((Finset.univ.filter fun t : Fin T ↦
          let xt := openLoopState f B z₀ (extendControl u) w t
          coordProj p xt ∈ D_set ∧ coordProj pᶜ xt ∈ E_set ∧ w t ∈ F_set).card : ℝ) =
        ∑ t : Fin T,
          if (coordProj p (openLoopState f B z₀ (extendControl u) w t) ∈ D_set ∧
              coordProj pᶜ (openLoopState f B z₀ (extendControl u) w t) ∈ E_set ∧
              w t ∈ F_set) then (1 : ℝ) else 0 := by
    simp [Finset.sum_boole]
  rw [hcard]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  let xt := openLoopState f B z₀ (extendControl u) w t
  have hmem : xt ∈ (coordSplitEquiv p) ⁻¹' (D_set ×ˢ E_set) ↔
      coordProj p xt ∈ D_set ∧ coordProj pᶜ xt ∈ E_set := by
    rw [mem_preimage, coordSplitEquiv_apply, mem_prod]
  by_cases hDE : xt ∈ (coordSplitEquiv p) ⁻¹' (D_set ×ˢ E_set) <;> by_cases hF : w t ∈ F_set
  · have hDE' := hmem.mp hDE; simp [xt, hDE, hDE'.1, hDE'.2, hF]
  · have hDE' := hmem.mp hDE; simp [xt, hDE, hDE'.1, hDE'.2, hF]
  · have hDE' : ¬ (coordProj p xt ∈ D_set ∧ coordProj pᶜ xt ∈ E_set) := fun h ↦ hDE (hmem.mpr h)
    by_cases hD : coordProj p xt ∈ D_set
    · have hE : coordProj pᶜ xt ∉ E_set := fun hE ↦ hDE' ⟨hD, hE⟩
      simp [xt, hDE, hD, hE]
    · simp [xt, hDE, hD]
  · simp [xt, hDE, hF]

/-- Indicator-sum characterization of `IsSpanningControlSet`, expressing the empirical occupation
frequency on `{0, …, T - 1}` as a Cesàro average of `{0, 1}`-indicators. -/
theorem isSpanningControlSet_iff_indicator_sum {N N' d e f_card : ℕ} {Ω W : Type*}
    [MeasurableSpace Ω] {f : (Fin N → ℝ) × W → (Fin N → ℝ)} {B : Matrix (Fin N) (Fin N') ℝ}
    {p : Finset (Fin N)} {x₀ : Ω → Fin N → ℝ} {w : ℕ → Ω → W} {P : Measure Ω} {T : ℕ}
    {D : Fin d → Set (Fin #p → ℝ)} {E : Fin e → Set (Fin #(pᶜ) → ℝ)} {F : Fin f_card → Set W}
    {ρ : ℝ} {R : Fin d → Fin e → Fin f_card → ℝ} {S : Set (Fin T → Fin N' → ℝ)} :
    IsSpanningControlSet f B p x₀ w P T D E F ρ R S ↔
      ∃ Ωtilde : Set Ω, MeasurableSet Ωtilde ∧ 1 - ρ ≤ P.real Ωtilde ∧
        ∀ ω ∈ Ωtilde, ∃ u ∈ S, ∀ (j : Fin d) (k : Fin e) (l : Fin f_card),
          1 - R j k l ≤ (T : ℝ)⁻¹ *
            ∑ t ∈ Finset.range T,
              ((coordSplitEquiv p) ⁻¹' (D j ×ˢ E k)).indicator (1 : (Fin N → ℝ) → ℝ)
                (openLoopState f B (x₀ ω) (extendControl u) (fun s ↦ w s ω) t) *
                (F l).indicator (1 : W → ℝ) (w t ω) := by
  rw [isSpanningControlSet_iff]
  simp_rw [card_filter_openLoopState_eq_sum_indicator]

/-- Enlarging a spanning control set `S ⊆ S'` preserves `IsSpanningControlSet`. -/
theorem IsSpanningControlSet.mono {N N' d e f_card : ℕ} {Ω W : Type*} [MeasurableSpace Ω]
    {f : (Fin N → ℝ) × W → (Fin N → ℝ)} {B : Matrix (Fin N) (Fin N') ℝ} {p : Finset (Fin N)}
    {x₀ : Ω → Fin N → ℝ} {w : ℕ → Ω → W} {P : Measure Ω} {T : ℕ}
    {D : Fin d → Set (Fin #p → ℝ)} {E : Fin e → Set (Fin #(pᶜ) → ℝ)} {F : Fin f_card → Set W}
    {ρ : ℝ} {R : Fin d → Fin e → Fin f_card → ℝ} {S S' : Set (Fin T → Fin N' → ℝ)}
    (hS : IsSpanningControlSet f B p x₀ w P T D E F ρ R S) (hsub : S ⊆ S') :
    IsSpanningControlSet f B p x₀ w P T D E F ρ R S' := by
  rcases hS with ⟨Ωtilde, hmeas, hprob, hspan⟩
  refine ⟨Ωtilde, hmeas, hprob, fun ω hω ↦ ?_⟩
  rcases hspan ω hω with ⟨u, huS, hu⟩
  exact ⟨u, hsub huS, hu⟩

/-- Relaxing the defect thresholds pointwise (`R₁ j k l ≤ R₂ j k l`) preserves
`IsSpanningControlSet`. -/
theorem IsSpanningControlSet.mono_rate {N N' d e f_card : ℕ} {Ω W : Type*} [MeasurableSpace Ω]
    {f : (Fin N → ℝ) × W → (Fin N → ℝ)} {B : Matrix (Fin N) (Fin N') ℝ} {p : Finset (Fin N)}
    {x₀ : Ω → Fin N → ℝ} {w : ℕ → Ω → W} {P : Measure Ω} {T : ℕ}
    {D : Fin d → Set (Fin #p → ℝ)} {E : Fin e → Set (Fin #(pᶜ) → ℝ)} {F : Fin f_card → Set W}
    {ρ : ℝ} {R₁ R₂ : Fin d → Fin e → Fin f_card → ℝ} {S : Set (Fin T → Fin N' → ℝ)}
    (hS : IsSpanningControlSet f B p x₀ w P T D E F ρ R₁ S)
    (hR : ∀ j k l, R₁ j k l ≤ R₂ j k l) :
    IsSpanningControlSet f B p x₀ w P T D E F ρ R₂ S := by
  rcases hS with ⟨Ωtilde, hmeas, hprob, hspan⟩
  refine ⟨Ωtilde, hmeas, hprob, fun ω hω ↦ ?_⟩
  rcases hspan ω hω with ⟨u, huS, hu⟩
  exact ⟨u, huS, fun j k l ↦ (sub_le_sub_left (hR j k l) 1).trans (hu j k l)⟩

/-- Every `(T, D, E, F, ρ, R)`-spanning set with `ρ < 1` is nonempty. -/
theorem IsSpanningControlSet.nonempty {N N' d e f_card : ℕ} {Ω W : Type*} [MeasurableSpace Ω]
    {f : (Fin N → ℝ) × W → (Fin N → ℝ)} {B : Matrix (Fin N) (Fin N') ℝ} {p : Finset (Fin N)}
    {x₀ : Ω → Fin N → ℝ} {w : ℕ → Ω → W} {P : Measure Ω} {T : ℕ}
    {D : Fin d → Set (Fin #p → ℝ)} {E : Fin e → Set (Fin #(pᶜ) → ℝ)} {F : Fin f_card → Set W}
    {ρ : ℝ} {R : Fin d → Fin e → Fin f_card → ℝ} {S : Set (Fin T → Fin N' → ℝ)}
    (hρ : ρ < 1) (hS : IsSpanningControlSet f B p x₀ w P T D E F ρ R S) :
    S.Nonempty := by
  rcases hS with ⟨Ωtilde, _, hprob, hspan⟩
  have hpos : 0 < P.real Ωtilde := by linarith
  have hΩ_ne : Ωtilde.Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty.mp hemp, measureReal_empty] at hpos
    exact lt_irrefl 0 hpos
  rcases hΩ_ne with ⟨ω, hω⟩
  rcases hspan ω hω with ⟨u, huS, _⟩
  exact ⟨u, huS⟩

end SpanningControlSets

/-! ### Minimal spanning cardinality, extended binary logarithm, and stabilization entropy -/

section StabilizationEntropy

/-- Smallest cardinality in `ℕ∞` of a finite `(T, D, E, F, ρ, R)`-spanning control set on
coordinate subset `p`, equal to `⊤` when no finite spanning set exists. -/
noncomputable def minSpanningCard {N N' d e f_card : ℕ} {Ω W : Type*} [MeasurableSpace Ω]
    (f : (Fin N → ℝ) × W → (Fin N → ℝ)) (B : Matrix (Fin N) (Fin N') ℝ) (p : Finset (Fin N))
    (x₀ : Ω → Fin N → ℝ) (w : ℕ → Ω → W) (P : Measure Ω)
    (D : Fin d → Set (Fin #p → ℝ)) (E : Fin e → Set (Fin #(pᶜ) → ℝ))
    (F : Fin f_card → Set W) (ρ : ℝ) (R : Fin d → Fin e → Fin f_card → ℝ) (T : ℕ) : ℕ∞ :=
  sInf ((fun S : Finset (Fin T → Fin N' → ℝ) ↦ (S.card : ℕ∞)) ''
    {S : Finset (Fin T → Fin N' → ℝ) |
      IsSpanningControlSet f B p x₀ w P T D E F ρ R (S : Set (Fin T → Fin N' → ℝ))})

lemma minSpanningCard_def {N N' d e f_card : ℕ} {Ω W : Type*} [MeasurableSpace Ω]
    (f : (Fin N → ℝ) × W → (Fin N → ℝ)) (B : Matrix (Fin N) (Fin N') ℝ) (p : Finset (Fin N))
    (x₀ : Ω → Fin N → ℝ) (w : ℕ → Ω → W) (P : Measure Ω)
    (D : Fin d → Set (Fin #p → ℝ)) (E : Fin e → Set (Fin #(pᶜ) → ℝ))
    (F : Fin f_card → Set W) (ρ : ℝ) (R : Fin d → Fin e → Fin f_card → ℝ) (T : ℕ) :
    minSpanningCard f B p x₀ w P D E F ρ R T =
      sInf ((fun S : Finset (Fin T → Fin N' → ℝ) ↦ (S.card : ℕ∞)) ''
        {S : Finset (Fin T → Fin N' → ℝ) |
          IsSpanningControlSet f B p x₀ w P T D E F ρ R (S : Set (Fin T → Fin N' → ℝ))}) := rfl

/-- Any finite spanning `Finset` `S` upper-bounds `minSpanningCard` by `(S.card : ℕ∞)`. -/
theorem minSpanningCard_le_card {N N' d e f_card : ℕ} {Ω W : Type*} [MeasurableSpace Ω]
    {f : (Fin N → ℝ) × W → (Fin N → ℝ)} {B : Matrix (Fin N) (Fin N') ℝ} {p : Finset (Fin N)}
    {x₀ : Ω → Fin N → ℝ} {w : ℕ → Ω → W} {P : Measure Ω}
    {D : Fin d → Set (Fin #p → ℝ)} {E : Fin e → Set (Fin #(pᶜ) → ℝ)} {F : Fin f_card → Set W}
    {ρ : ℝ} {R : Fin d → Fin e → Fin f_card → ℝ} {T : ℕ} {S : Finset (Fin T → Fin N' → ℝ)}
    (hS : IsSpanningControlSet f B p x₀ w P T D E F ρ R (S : Set (Fin T → Fin N' → ℝ))) :
    minSpanningCard f B p x₀ w P D E F ρ R T ≤ (S.card : ℕ∞) :=
  sInf_le ⟨S, hS, rfl⟩

/-- `minSpanningCard` is antitone in the defect-rate family `R`. -/
theorem minSpanningCard_anti_rate {N N' d e f_card : ℕ} {Ω W : Type*} [MeasurableSpace Ω]
    {f : (Fin N → ℝ) × W → (Fin N → ℝ)} {B : Matrix (Fin N) (Fin N') ℝ} {p : Finset (Fin N)}
    {x₀ : Ω → Fin N → ℝ} {w : ℕ → Ω → W} {P : Measure Ω}
    {D : Fin d → Set (Fin #p → ℝ)} {E : Fin e → Set (Fin #(pᶜ) → ℝ)} {F : Fin f_card → Set W}
    {ρ : ℝ} {R₁ R₂ : Fin d → Fin e → Fin f_card → ℝ} {T : ℕ}
    (hR : ∀ j k l, R₁ j k l ≤ R₂ j k l) :
    minSpanningCard f B p x₀ w P D E F ρ R₂ T ≤ minSpanningCard f B p x₀ w P D E F ρ R₁ T := by
  refine sInf_le_sInf ?_
  rintro _ ⟨S, hS, rfl⟩
  exact ⟨S, hS.mono_rate hR, rfl⟩

/-- `minSpanningCard` equals `⊤` if and only if no finite `(T, D, E, F, ρ, R)`-spanning `Finset`
exists. -/
theorem minSpanningCard_eq_top_iff {N N' d e f_card : ℕ} {Ω W : Type*} [MeasurableSpace Ω]
    {f : (Fin N → ℝ) × W → (Fin N → ℝ)} {B : Matrix (Fin N) (Fin N') ℝ} {p : Finset (Fin N)}
    {x₀ : Ω → Fin N → ℝ} {w : ℕ → Ω → W} {P : Measure Ω}
    {D : Fin d → Set (Fin #p → ℝ)} {E : Fin e → Set (Fin #(pᶜ) → ℝ)} {F : Fin f_card → Set W}
    {ρ : ℝ} {R : Fin d → Fin e → Fin f_card → ℝ} {T : ℕ} :
    minSpanningCard f B p x₀ w P D E F ρ R T = ⊤ ↔
      ∀ S : Finset (Fin T → Fin N' → ℝ),
        ¬ IsSpanningControlSet f B p x₀ w P T D E F ρ R (S : Set (Fin T → Fin N' → ℝ)) := by
  rw [minSpanningCard_def, sInf_eq_top]
  constructor
  · intro h S hS
    exact ENat.natCast_ne_top S.card (h (S.card : ℕ∞) ⟨S, hS, rfl⟩)
  · rintro h _ ⟨S, hS, rfl⟩
    exact absurd hS (h S)

/-- `minSpanningCard` is finite (`≠ ⊤`) if and only if at least one finite
`(T, D, E, F, ρ, R)`-spanning `Finset` exists. -/
theorem minSpanningCard_ne_top_iff {N N' d e f_card : ℕ} {Ω W : Type*} [MeasurableSpace Ω]
    {f : (Fin N → ℝ) × W → (Fin N → ℝ)} {B : Matrix (Fin N) (Fin N') ℝ} {p : Finset (Fin N)}
    {x₀ : Ω → Fin N → ℝ} {w : ℕ → Ω → W} {P : Measure Ω}
    {D : Fin d → Set (Fin #p → ℝ)} {E : Fin e → Set (Fin #(pᶜ) → ℝ)} {F : Fin f_card → Set W}
    {ρ : ℝ} {R : Fin d → Fin e → Fin f_card → ℝ} {T : ℕ} :
    minSpanningCard f B p x₀ w P D E F ρ R T ≠ ⊤ ↔
      ∃ S : Finset (Fin T → Fin N' → ℝ),
        IsSpanningControlSet f B p x₀ w P T D E F ρ R (S : Set (Fin T → Fin N' → ℝ)) := by
  rw [ne_eq, minSpanningCard_eq_top_iff]; push Not; rfl

/-- Whenever `minSpanningCard` is finite (`≠ ⊤`), the infimum is attained by a finite spanning
`Finset` `S` with `(S.card : ℕ∞) = minSpanningCard`. -/
theorem exists_finset_spanning_eq_minSpanningCard {N N' d e f_card : ℕ} {Ω W : Type*}
    [MeasurableSpace Ω] {f : (Fin N → ℝ) × W → (Fin N → ℝ)} {B : Matrix (Fin N) (Fin N') ℝ}
    {p : Finset (Fin N)} {x₀ : Ω → Fin N → ℝ} {w : ℕ → Ω → W} {P : Measure Ω}
    {D : Fin d → Set (Fin #p → ℝ)} {E : Fin e → Set (Fin #(pᶜ) → ℝ)} {F : Fin f_card → Set W}
    {ρ : ℝ} {R : Fin d → Fin e → Fin f_card → ℝ} {T : ℕ}
    (hne : minSpanningCard f B p x₀ w P D E F ρ R T ≠ ⊤) :
    ∃ S : Finset (Fin T → Fin N' → ℝ),
      IsSpanningControlSet f B p x₀ w P T D E F ρ R (S : Set (Fin T → Fin N' → ℝ)) ∧
        (S.card : ℕ∞) = minSpanningCard f B p x₀ w P D E F ρ R T := by
  obtain ⟨S₀, hS₀⟩ := minSpanningCard_ne_top_iff.mp hne
  let img : Set ℕ∞ :=
    (fun S : Finset (Fin T → Fin N' → ℝ) ↦ (S.card : ℕ∞)) ''
      {S : Finset (Fin T → Fin N' → ℝ) |
        IsSpanningControlSet f B p x₀ w P T D E F ρ R (S : Set (Fin T → Fin N' → ℝ))}
  rcases csInf_mem (⟨(S₀.card : ℕ∞), S₀, hS₀, rfl⟩ : img.Nonempty) with ⟨S, hS, hcard⟩
  exact ⟨S, hS, hcard⟩

/-- Whenever `ρ < 1`, `1 ≤ minSpanningCard` holds at every horizon `T`. -/
theorem one_le_minSpanningCard {N N' d e f_card : ℕ} {Ω W : Type*} [MeasurableSpace Ω]
    {f : (Fin N → ℝ) × W → (Fin N → ℝ)} {B : Matrix (Fin N) (Fin N') ℝ} {p : Finset (Fin N)}
    {x₀ : Ω → Fin N → ℝ} {w : ℕ → Ω → W} {P : Measure Ω}
    {D : Fin d → Set (Fin #p → ℝ)} {E : Fin e → Set (Fin #(pᶜ) → ℝ)} {F : Fin f_card → Set W}
    {ρ : ℝ} {R : Fin d → Fin e → Fin f_card → ℝ} (hρ : ρ < 1) (T : ℕ) :
    1 ≤ minSpanningCard f B p x₀ w P D E F ρ R T := by
  rw [minSpanningCard_def]
  refine le_sInf ?_
  rintro _ ⟨S, hS, rfl⟩
  dsimp only
  exact_mod_cast Finset.one_le_card.mpr (Finset.coe_nonempty.mp (hS.nonempty hρ))

/-- Extended binary logarithm `ℕ∞ → EReal`, mapping `0 ↦ ⊥`, positive `k : ℕ` to `log₂ k`, and
`⊤ ↦ ⊤`. -/
noncomputable def enatLog2 (n : ℕ∞) : EReal :=
  ENat.recTopCoe ⊤ (fun k : ℕ ↦ if k = 0 then ⊥ else ((Real.logb 2 k : ℝ) : EReal)) n

lemma enatLog2_def (n : ℕ∞) :
    enatLog2 n =
      ENat.recTopCoe ⊤ (fun k : ℕ ↦ if k = 0 then ⊥ else ((Real.logb 2 k : ℝ) : EReal)) n := rfl

@[simp, grind =] lemma enatLog2_top : enatLog2 ⊤ = ⊤ := rfl

@[simp, grind =] lemma enatLog2_zero : enatLog2 0 = ⊥ := rfl

@[simp, grind =]
lemma enatLog2_one : enatLog2 1 = 0 := by
  change enatLog2 ((1 : ℕ) : ℕ∞) = 0
  simp [enatLog2]

lemma enatLog2_natCast (k : ℕ) :
    enatLog2 (k : ℕ∞) = if k = 0 then ⊥ else ((Real.logb 2 k : ℝ) : EReal) := rfl

/-- For any positive natural number `k > 0`, `enatLog2 k` is the coerced binary logarithm
`Real.logb 2 k`. -/
theorem enatLog2_natCast_of_pos {k : ℕ} (hk : 0 < k) :
    enatLog2 (k : ℕ∞) = ((Real.logb 2 k : ℝ) : EReal) := by
  rw [enatLog2_natCast, ite_eq_right hk.ne']

/-- `enatLog2` is monotone on `ℕ∞`. -/
theorem enatLog2_mono : Monotone enatLog2 := by
  intro m n hmn
  induction m using ENat.recTopCoe with
  | top => rw [top_le_iff.mp hmn]
  | coe j =>
    induction n using ENat.recTopCoe with
    | top => rw [enatLog2_top]; exact le_top
    | coe k =>
      have hjk : j ≤ k := Nat.cast_le.mp hmn
      by_cases hj : j = 0
      · rw [hj, Nat.cast_zero, enatLog2_zero]; exact bot_le
      · have hj_pos : 0 < j := Nat.pos_of_ne_zero hj
        have hk_pos : 0 < k := lt_of_lt_of_le hj_pos hjk
        rw [enatLog2_natCast_of_pos hj_pos, enatLog2_natCast_of_pos hk_pos, EReal.coe_le_coe_iff]
        exact Real.logb_le_logb_of_le (by norm_num) (by positivity) (by exact_mod_cast hjk)

/-- Split-state `(D, E, F, ρ, R)`-stabilization entropy on coordinate subset `p`, defined in
`EReal` as $\limsup_{T \to \infty} \frac{1}{T} \log_2 s(T, D, E, F, \rho, R)$. -/
noncomputable def stabilizationEntropy {N N' d e f_card : ℕ} {Ω W : Type*} [MeasurableSpace Ω]
    (f : (Fin N → ℝ) × W → (Fin N → ℝ)) (B : Matrix (Fin N) (Fin N') ℝ) (p : Finset (Fin N))
    (x₀ : Ω → Fin N → ℝ) (w : ℕ → Ω → W) (P : Measure Ω)
    (D : Fin d → Set (Fin #p → ℝ)) (E : Fin e → Set (Fin #(pᶜ) → ℝ))
    (F : Fin f_card → Set W) (ρ : ℝ) (R : Fin d → Fin e → Fin f_card → ℝ) : EReal :=
  Filter.limsup
    (fun T : ℕ ↦ ((T : ℝ)⁻¹ : EReal) * enatLog2 (minSpanningCard f B p x₀ w P D E F ρ R T))
    Filter.atTop

lemma stabilizationEntropy_def {N N' d e f_card : ℕ} {Ω W : Type*} [MeasurableSpace Ω]
    (f : (Fin N → ℝ) × W → (Fin N → ℝ)) (B : Matrix (Fin N) (Fin N') ℝ) (p : Finset (Fin N))
    (x₀ : Ω → Fin N → ℝ) (w : ℕ → Ω → W) (P : Measure Ω)
    (D : Fin d → Set (Fin #p → ℝ)) (E : Fin e → Set (Fin #(pᶜ) → ℝ))
    (F : Fin f_card → Set W) (ρ : ℝ) (R : Fin d → Fin e → Fin f_card → ℝ) :
    stabilizationEntropy f B p x₀ w P D E F ρ R =
      Filter.limsup
        (fun T : ℕ ↦ ((T : ℝ)⁻¹ : EReal) * enatLog2 (minSpanningCard f B p x₀ w P D E F ρ R T))
        Filter.atTop := rfl

/-- `stabilizationEntropy` is antitone in the defect-rate family `R`. -/
theorem stabilizationEntropy_anti_rate {N N' d e f_card : ℕ} {Ω W : Type*} [MeasurableSpace Ω]
    {f : (Fin N → ℝ) × W → (Fin N → ℝ)} {B : Matrix (Fin N) (Fin N') ℝ} {p : Finset (Fin N)}
    {x₀ : Ω → Fin N → ℝ} {w : ℕ → Ω → W} {P : Measure Ω}
    {D : Fin d → Set (Fin #p → ℝ)} {E : Fin e → Set (Fin #(pᶜ) → ℝ)} {F : Fin f_card → Set W}
    {ρ : ℝ} {R₁ R₂ : Fin d → Fin e → Fin f_card → ℝ} (hR : ∀ j k l, R₁ j k l ≤ R₂ j k l) :
    stabilizationEntropy f B p x₀ w P D E F ρ R₂ ≤
      stabilizationEntropy f B p x₀ w P D E F ρ R₁ := by
  rw [stabilizationEntropy_def, stabilizationEntropy_def]
  refine limsup_le_limsup (Eventually.of_forall fun T ↦ ?_)
  exact ereal_coe_mul_mono_of_nonneg (by positivity) (enatLog2_mono (minSpanningCard_anti_rate hR))

/-- Whenever `ρ < 1`, `stabilizationEntropy` is nonnegative. -/
theorem stabilizationEntropy_nonneg {N N' d e f_card : ℕ} {Ω W : Type*} [MeasurableSpace Ω]
    {f : (Fin N → ℝ) × W → (Fin N → ℝ)} {B : Matrix (Fin N) (Fin N') ℝ} {p : Finset (Fin N)}
    {x₀ : Ω → Fin N → ℝ} {w : ℕ → Ω → W} {P : Measure Ω}
    {D : Fin d → Set (Fin #p → ℝ)} {E : Fin e → Set (Fin #(pᶜ) → ℝ)} {F : Fin f_card → Set W}
    {ρ : ℝ} {R : Fin d → Fin e → Fin f_card → ℝ} (hρ : ρ < 1) :
    0 ≤ stabilizationEntropy f B p x₀ w P D E F ρ R := by
  rw [stabilizationEntropy_def]
  have h0 : (0 : EReal) = Filter.limsup (fun _ : ℕ ↦ (0 : EReal)) Filter.atTop :=
    (limsup_const 0).symm
  rw [h0]
  refine limsup_le_limsup (Eventually.of_forall fun T ↦ ?_)
  have hlog : (0 : EReal) ≤ enatLog2 (minSpanningCard f B p x₀ w P D E F ρ R T) := by
    rw [← enatLog2_one]
    exact enatLog2_mono (one_le_minSpanningCard hρ T)
  exact EReal.mul_nonneg (EReal.coe_nonneg.mpr (by positivity)) hlog

/-- Whenever `stabilizationEntropy` is strictly less than `⊤`, finite spanning control sets exist
(`minSpanningCard ≠ ⊤`) for all sufficiently large horizons `T`. -/
theorem minSpanningCard_eventually_ne_top {N N' d e f_card : ℕ} {Ω W : Type*} [MeasurableSpace Ω]
    {f : (Fin N → ℝ) × W → (Fin N → ℝ)} {B : Matrix (Fin N) (Fin N') ℝ} {p : Finset (Fin N)}
    {x₀ : Ω → Fin N → ℝ} {w : ℕ → Ω → W} {P : Measure Ω}
    {D : Fin d → Set (Fin #p → ℝ)} {E : Fin e → Set (Fin #(pᶜ) → ℝ)} {F : Fin f_card → Set W}
    {ρ : ℝ} {R : Fin d → Fin e → Fin f_card → ℝ}
    (hlt : stabilizationEntropy f B p x₀ w P D E F ρ R < ⊤) :
    ∀ᶠ T : ℕ in Filter.atTop, minSpanningCard f B p x₀ w P D E F ρ R T ≠ ⊤ := by
  rw [stabilizationEntropy_def] at hlt
  obtain ⟨b, hb, hb_top⟩ := exists_between hlt
  filter_upwards [eventually_lt_of_limsup_lt hb, eventually_ge_atTop 1] with T hT hT1 htop
  have hpos : 0 < (T : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hT1)
  rw [htop, enatLog2_top, ← EReal.coe_inv (T : ℝ), EReal.coe_mul_top_of_pos hpos] at hT
  exact not_top_lt (hT.trans hb_top)

/-- Asymptotic lower-bound transfer to `stabilizationEntropy`: if `ρ < 1`, `a T → L` in `ℝ`, and
eventually in `T` every finite `(T, D, E, F, ρ, R)`-spanning `Finset` `S` satisfies
`a T ≤ T⁻¹ * log₂ |S|`, then `(L : EReal) ≤ stabilizationEntropy`. -/
theorem coe_le_stabilizationEntropy_of_eventually_le {N N' d e f_card : ℕ} {Ω W : Type*}
    [MeasurableSpace Ω] {f : (Fin N → ℝ) × W → (Fin N → ℝ)} {B : Matrix (Fin N) (Fin N') ℝ}
    {p : Finset (Fin N)} {x₀ : Ω → Fin N → ℝ} {w : ℕ → Ω → W} {P : Measure Ω}
    {D : Fin d → Set (Fin #p → ℝ)} {E : Fin e → Set (Fin #(pᶜ) → ℝ)} {F : Fin f_card → Set W}
    {ρ : ℝ} {R : Fin d → Fin e → Fin f_card → ℝ} {a : ℕ → ℝ} {L : ℝ}
    (hρ : ρ < 1) (ha : Tendsto a atTop (𝓝 L))
    (hbound : ∀ᶠ T : ℕ in atTop, ∀ S : Finset (Fin T → Fin N' → ℝ),
      IsSpanningControlSet f B p x₀ w P T D E F ρ R (S : Set (Fin T → Fin N' → ℝ)) →
        a T ≤ (T : ℝ)⁻¹ * Real.logb 2 S.card) :
    (L : EReal) ≤ stabilizationEntropy f B p x₀ w P D E F ρ R := by
  rw [stabilizationEntropy_def, le_limsup_iff']
  have hev : ∀ᶠ T : ℕ in atTop,
      (a T : EReal) ≤
        ((T : ℝ)⁻¹ : EReal) * enatLog2 (minSpanningCard f B p x₀ w P D E F ρ R T) := by
    filter_upwards [hbound, eventually_ge_atTop 1] with T hT hT1
    by_cases htop : minSpanningCard f B p x₀ w P D E F ρ R T = ⊤
    · have hpos : 0 < (T : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hT1)
      rw [htop, enatLog2_top, ← EReal.coe_inv (T : ℝ), EReal.coe_mul_top_of_pos hpos]
      exact le_top
    · obtain ⟨S, hS, hcard⟩ := exists_finset_spanning_eq_minSpanningCard htop
      have hScard_pos : 0 < S.card :=
        Finset.card_pos.mpr (Finset.coe_nonempty.mp (hS.nonempty hρ))
      rw [← hcard, enatLog2_natCast_of_pos hScard_pos, ← EReal.coe_inv (T : ℝ), ← EReal.coe_mul,
        EReal.coe_le_coe_iff]
      exact hT S hS
  intro y hy
  induction y using EReal.rec with
  | bot => exact Frequently.of_forall fun _ ↦ bot_le
  | coe r =>
    have hra : ∀ᶠ T : ℕ in atTop, r < a T :=
      (tendsto_order.mp ha).1 r (EReal.coe_lt_coe_iff.mp hy)
    refine Eventually.frequently ?_
    filter_upwards [hra, hev] with T hrT haT
    exact (EReal.coe_le_coe_iff.mpr hrT.le).trans haT
  | top => exact absurd hy not_top_lt

end StabilizationEntropy

/-! ### Perturbed rate family $R_\varepsilon$ and well-definedness -/

section EpsRateFamily

/-- Perturbed occupation-defect rate family $R_\varepsilon$ associated with state marginal `Q₀`,
noise marginal `ν`, coordinate subset `p`, and measurable families `D`, `E`, `F`. Setting
$\kappa_{j,k,l} = Q_0(\psi_p^{-1}(D_j \times E_k)) \nu(F_l)$, the rate equals
$(1 + \varepsilon)(1 - \kappa_{j,k,l})$ when $\kappa_{j,k,l} \in (0, 1)$, `1` when
$\kappa_{j,k,l} = 0$, and `ε` otherwise. -/
noncomputable def epsRateFamily {N d e f_card : ℕ} {W : Type*} [MeasurableSpace W]
    (Q₀ : Measure (Fin N → ℝ)) (ν : Measure W) (p : Finset (Fin N))
    (D : Fin d → Set (Fin #p → ℝ)) (E : Fin e → Set (Fin #(pᶜ) → ℝ))
    (F : Fin f_card → Set W) (ε : ℝ) (j : Fin d) (k : Fin e) (l : Fin f_card) : ℝ :=
  let κ := Q₀.real ((coordSplitEquiv p) ⁻¹' (D j ×ˢ E k)) * ν.real (F l)
  @ite ℝ (0 < κ ∧ κ < 1) (Classical.propDecidable _) ((1 + ε) * (1 - κ))
    (@ite ℝ (κ = 0) (Classical.propDecidable _) 1 ε)

lemma epsRateFamily_def {N d e f_card : ℕ} {W : Type*} [MeasurableSpace W]
    (Q₀ : Measure (Fin N → ℝ)) (ν : Measure W) (p : Finset (Fin N))
    (D : Fin d → Set (Fin #p → ℝ)) (E : Fin e → Set (Fin #(pᶜ) → ℝ))
    (F : Fin f_card → Set W) (ε : ℝ) (j : Fin d) (k : Fin e) (l : Fin f_card) :
    epsRateFamily Q₀ ν p D E F ε j k l =
      let κ := Q₀.real ((coordSplitEquiv p) ⁻¹' (D j ×ˢ E k)) * ν.real (F l)
      @ite ℝ (0 < κ ∧ κ < 1) (Classical.propDecidable _) ((1 + ε) * (1 - κ))
        (@ite ℝ (κ = 0) (Classical.propDecidable _) 1 ε) := rfl

/-- Evaluation of `epsRateFamily` when the product occupation weight lies strictly in `(0, 1)`. -/
theorem epsRateFamily_of_mem_Ioo {N d e f_card : ℕ} {W : Type*} [MeasurableSpace W]
    {Q₀ : Measure (Fin N → ℝ)} {ν : Measure W} {p : Finset (Fin N)}
    {D : Fin d → Set (Fin #p → ℝ)} {E : Fin e → Set (Fin #(pᶜ) → ℝ)} {F : Fin f_card → Set W}
    (ε : ℝ) {j : Fin d} {k : Fin e} {l : Fin f_card}
    (hκ : Q₀.real ((coordSplitEquiv p) ⁻¹' (D j ×ˢ E k)) * ν.real (F l) ∈ Set.Ioo (0 : ℝ) 1) :
    epsRateFamily Q₀ ν p D E F ε j k l =
      (1 + ε) * (1 - Q₀.real ((coordSplitEquiv p) ⁻¹' (D j ×ˢ E k)) * ν.real (F l)) := by
  rw [epsRateFamily_def]; dsimp only; exact ite_eq_left hκ

/-- Evaluation of `epsRateFamily` when the product occupation weight vanishes. -/
theorem epsRateFamily_of_eq_zero {N d e f_card : ℕ} {W : Type*} [MeasurableSpace W]
    {Q₀ : Measure (Fin N → ℝ)} {ν : Measure W} {p : Finset (Fin N)}
    {D : Fin d → Set (Fin #p → ℝ)} {E : Fin e → Set (Fin #(pᶜ) → ℝ)} {F : Fin f_card → Set W}
    (ε : ℝ) {j : Fin d} {k : Fin e} {l : Fin f_card}
    (hκ : Q₀.real ((coordSplitEquiv p) ⁻¹' (D j ×ˢ E k)) * ν.real (F l) = 0) :
    epsRateFamily Q₀ ν p D E F ε j k l = 1 := by
  rw [epsRateFamily_def]; dsimp only; rw [ite_eq_right (fun h ↦ h.1.ne' hκ), ite_eq_left hκ]

/-- Evaluation of `epsRateFamily` when the product occupation weight equals `1`. -/
theorem epsRateFamily_of_eq_one {N d e f_card : ℕ} {W : Type*} [MeasurableSpace W]
    {Q₀ : Measure (Fin N → ℝ)} {ν : Measure W} {p : Finset (Fin N)}
    {D : Fin d → Set (Fin #p → ℝ)} {E : Fin e → Set (Fin #(pᶜ) → ℝ)} {F : Fin f_card → Set W}
    (ε : ℝ) {j : Fin d} {k : Fin e} {l : Fin f_card}
    (hκ : Q₀.real ((coordSplitEquiv p) ⁻¹' (D j ×ˢ E k)) * ν.real (F l) = 1) :
    epsRateFamily Q₀ ν p D E F ε j k l = ε := by
  rw [epsRateFamily_def]; dsimp only
  rw [ite_eq_right (fun h ↦ h.2.ne hκ), ite_eq_right (by linarith)]

/-- `epsRateFamily` is monotone in the perturbation parameter `ε`. -/
theorem epsRateFamily_mono {N d e f_card : ℕ} {W : Type*} [MeasurableSpace W]
    (Q₀ : Measure (Fin N → ℝ)) (ν : Measure W) (p : Finset (Fin N))
    (D : Fin d → Set (Fin #p → ℝ)) (E : Fin e → Set (Fin #(pᶜ) → ℝ))
    (F : Fin f_card → Set W) {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂)
    (j : Fin d) (k : Fin e) (l : Fin f_card) :
    epsRateFamily Q₀ ν p D E F ε₁ j k l ≤ epsRateFamily Q₀ ν p D E F ε₂ j k l := by
  rw [epsRateFamily_def, epsRateFamily_def]
  dsimp only
  split_ifs with h1 h2
  · exact mul_le_mul_of_nonneg_right (by linarith) (by linarith [h1.2])
  · exact le_rfl
  · exact hε

private lemma prod_measureReal_mem_Icc {N : ℕ} {W : Type*} [MeasurableSpace W]
    (Q₀ : Measure (Fin N → ℝ)) [IsProbabilityMeasure Q₀]
    (ν : Measure W) [IsProbabilityMeasure ν] (p : Finset (Fin N))
    (D_set : Set (Fin #p → ℝ)) (E_set : Set (Fin #(pᶜ) → ℝ)) (F_set : Set W) :
    Q₀.real ((coordSplitEquiv p) ⁻¹' (D_set ×ˢ E_set)) * ν.real F_set ∈ Set.Icc (0 : ℝ) 1 := by
  have hQ0 : 0 ≤ Q₀.real ((coordSplitEquiv p) ⁻¹' (D_set ×ˢ E_set)) := measureReal_nonneg
  have hQ1 : Q₀.real ((coordSplitEquiv p) ⁻¹' (D_set ×ˢ E_set)) ≤ 1 :=
    (measureReal_mono (subset_univ _)).trans probReal_univ.le
  have hν0 : 0 ≤ ν.real F_set := measureReal_nonneg
  have hν1 : ν.real F_set ≤ 1 := (measureReal_mono (subset_univ _)).trans probReal_univ.le
  exact ⟨mul_nonneg hQ0 hν0, (mul_le_mul hQ1 hν1 hν0 zero_le_one).trans_eq (one_mul 1)⟩

/-- For probability measures `Q₀` and `ν` and any `ε ≥ 0`, `1 - epsRateFamily` never exceeds the
product occupation weight $\kappa_{j,k,l} = Q_0(\psi_p^{-1}(D_j \times E_k)) \nu(F_l)$. -/
theorem one_sub_epsRateFamily_le {N d e f_card : ℕ} {W : Type*} [MeasurableSpace W]
    (Q₀ : Measure (Fin N → ℝ)) [IsProbabilityMeasure Q₀]
    (ν : Measure W) [IsProbabilityMeasure ν] (p : Finset (Fin N))
    (D : Fin d → Set (Fin #p → ℝ)) (E : Fin e → Set (Fin #(pᶜ) → ℝ))
    (F : Fin f_card → Set W) {ε : ℝ} (hε : 0 ≤ ε) (j : Fin d) (k : Fin e) (l : Fin f_card) :
    1 - epsRateFamily Q₀ ν p D E F ε j k l ≤
      Q₀.real ((coordSplitEquiv p) ⁻¹' (D j ×ˢ E k)) * ν.real (F l) := by
  have hκ := prod_measureReal_mem_Icc Q₀ ν p (D j) (E k) (F l)
  rw [epsRateFamily_def]
  dsimp only
  split_ifs with h1 h2
  · have hnonneg := mul_nonneg hε (sub_nonneg.mpr h1.2.le)
    linarith
  · linarith [hκ.1]
  · have hpos := lt_of_le_of_ne hκ.1 (Ne.symm h2)
    have hnlt : ¬ Q₀.real ((coordSplitEquiv p) ⁻¹' (D j ×ˢ E k)) * ν.real (F l) < 1 :=
      fun hlt ↦ h1 ⟨hpos, hlt⟩
    linarith [hκ.2]

/-- For probability measures `Q₀` and `ν` and any `ε ≥ 0`, `1 - epsRateFamily` is at least
$\kappa_{j,k,l} - \varepsilon$. -/
theorem sub_le_one_sub_epsRateFamily {N d e f_card : ℕ} {W : Type*} [MeasurableSpace W]
    (Q₀ : Measure (Fin N → ℝ)) [IsProbabilityMeasure Q₀]
    (ν : Measure W) [IsProbabilityMeasure ν] (p : Finset (Fin N))
    (D : Fin d → Set (Fin #p → ℝ)) (E : Fin e → Set (Fin #(pᶜ) → ℝ))
    (F : Fin f_card → Set W) {ε : ℝ} (hε : 0 ≤ ε) (j : Fin d) (k : Fin e) (l : Fin f_card) :
    Q₀.real ((coordSplitEquiv p) ⁻¹' (D j ×ˢ E k)) * ν.real (F l) - ε ≤
      1 - epsRateFamily Q₀ ν p D E F ε j k l := by
  have hκ := prod_measureReal_mem_Icc Q₀ ν p (D j) (E k) (F l)
  rw [epsRateFamily_def]
  dsimp only
  split_ifs with h1 h2
  · have hle := mul_le_mul_of_nonneg_left (by linarith [h1.1] :
      1 - Q₀.real ((coordSplitEquiv p) ⁻¹' (D j ×ˢ E k)) * ν.real (F l) ≤ 1) hε
    linarith
  · linarith
  · have hpos := lt_of_le_of_ne hκ.1 (Ne.symm h2)
    have hnlt : ¬ Q₀.real ((coordSplitEquiv p) ⁻¹' (D j ×ˢ E k)) * ν.real (F l) < 1 :=
      fun hlt ↦ h1 ⟨hpos, hlt⟩
    linarith [hκ.2]

/-- Uniform `O(ε)` approximation of the product occupation weight by `1 - epsRateFamily`. -/
theorem abs_sub_one_sub_epsRateFamily_le {N d e f_card : ℕ} {W : Type*} [MeasurableSpace W]
    (Q₀ : Measure (Fin N → ℝ)) [IsProbabilityMeasure Q₀]
    (ν : Measure W) [IsProbabilityMeasure ν] (p : Finset (Fin N))
    (D : Fin d → Set (Fin #p → ℝ)) (E : Fin e → Set (Fin #(pᶜ) → ℝ))
    (F : Fin f_card → Set W) {ε : ℝ} (hε : 0 ≤ ε) (j : Fin d) (k : Fin e) (l : Fin f_card) :
    |Q₀.real ((coordSplitEquiv p) ⁻¹' (D j ×ˢ E k)) * ν.real (F l) -
        (1 - epsRateFamily Q₀ ν p D E F ε j k l)| ≤ ε := by
  have h1 := one_sub_epsRateFamily_le Q₀ ν p D E F hε j k l
  have h2 := sub_le_one_sub_epsRateFamily Q₀ ν p D E F hε j k l
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

private lemma sum_measureReal_disjoint_fin {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] {m : ℕ} {A : Fin m → Set α}
    (hA_meas : ∀ i, MeasurableSet (A i)) (hA_disj : Pairwise (Disjoint on A)) :
    ∑ i : Fin m, μ.real (A i) = μ.real (⋃ i : Fin m, A i) := by
  have hiUnion : μ (⋃ i : Fin m, A i) = ∑ i : Fin m, μ (A i) := by
    rw [measure_iUnion hA_disj hA_meas, tsum_fintype]
  simp only [measureReal_def, hiUnion]
  exact (ENNReal.toReal_sum fun i _ ↦ measure_ne_top μ (A i)).symm

private lemma sum_prod_measureReal_disjoint {N d e f_card : ℕ} {W : Type*} [MeasurableSpace W]
    (Q₀ : Measure (Fin N → ℝ)) [IsFiniteMeasure Q₀]
    (ν : Measure W) [IsFiniteMeasure ν] (p : Finset (Fin N))
    {D : Fin d → Set (Fin #p → ℝ)} {E : Fin e → Set (Fin #(pᶜ) → ℝ)} {F : Fin f_card → Set W}
    (hD_meas : ∀ j, MeasurableSet (D j)) (hD_disj : Pairwise (Disjoint on D))
    (hE_meas : ∀ k, MeasurableSet (E k)) (hE_disj : Pairwise (Disjoint on E))
    (hF_meas : ∀ l, MeasurableSet (F l)) (hF_disj : Pairwise (Disjoint on F)) :
    (∑ j : Fin d, ∑ k : Fin e, ∑ l : Fin f_card,
        Q₀.real ((coordSplitEquiv p) ⁻¹' (D j ×ˢ E k)) * ν.real (F l)) =
      Q₀.real ((coordSplitEquiv p) ⁻¹' ((⋃ j, D j) ×ˢ (⋃ k, E k))) * ν.real (⋃ l, F l) := by
  have hF_sum : ∑ l : Fin f_card, ν.real (F l) = ν.real (⋃ l, F l) :=
    sum_measureReal_disjoint_fin ν hF_meas hF_disj
  let G : Fin d × Fin e → Set (Fin N → ℝ) := fun jk ↦ (coordSplitEquiv p) ⁻¹' (D jk.1 ×ˢ E jk.2)
  have hG_meas : ∀ jk, MeasurableSet (G jk) := fun jk ↦
    ((hD_meas jk.1).prod (hE_meas jk.2)).preimage (coordSplitEquiv p).continuous.measurable
  have hG_disj : Pairwise (Disjoint on G) := by
    intro jk₁ jk₂ hne
    rw [Function.onFun, Set.disjoint_iff]
    intro z ⟨hz₁, hz₂⟩
    rw [mem_preimage, coordSplitEquiv_apply, mem_prod] at hz₁ hz₂
    by_cases hj : jk₁.1 = jk₂.1
    · exact Set.disjoint_left.mp (hE_disj fun hk ↦ hne (Prod.ext hj hk)) hz₁.2 hz₂.2
    · exact Set.disjoint_left.mp (hD_disj hj) hz₁.1 hz₂.1
  have hG_union : (⋃ jk : Fin d × Fin e, G jk) =
      (coordSplitEquiv p) ⁻¹' ((⋃ j, D j) ×ˢ (⋃ k, E k)) := by
    ext z
    simp only [G, mem_iUnion, mem_preimage, coordSplitEquiv_apply, mem_prod, Prod.exists]
    exact ⟨fun ⟨j, k, hj, hk⟩ ↦ ⟨⟨j, hj⟩, ⟨k, hk⟩⟩, fun ⟨⟨j, hj⟩, ⟨k, hk⟩⟩ ↦ ⟨j, k, hj, hk⟩⟩
  have hG_sum : ∑ j : Fin d, ∑ k : Fin e, Q₀.real (G (j, k)) =
      Q₀.real ((coordSplitEquiv p) ⁻¹' ((⋃ j, D j) ×ˢ (⋃ k, E k))) := by
    rw [← Fintype.sum_prod_type' (fun j k ↦ Q₀.real (G (j, k))), ← hG_union]
    have hiU : Q₀ (⋃ jk : Fin d × Fin e, G jk) = ∑ jk : Fin d × Fin e, Q₀ (G jk) := by
      rw [measure_iUnion hG_disj hG_meas, tsum_fintype]
    simp only [measureReal_def, hiU]
    exact (ENNReal.toReal_sum fun jk _ ↦ measure_ne_top Q₀ (G jk)).symm
  calc (∑ j : Fin d, ∑ k : Fin e, ∑ l : Fin f_card,
          Q₀.real ((coordSplitEquiv p) ⁻¹' (D j ×ˢ E k)) * ν.real (F l))
      = ∑ j : Fin d, ∑ k : Fin e, Q₀.real (G (j, k)) * ∑ l : Fin f_card, ν.real (F l) := by
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← Finset.mul_sum]
    _ = (∑ j : Fin d, ∑ k : Fin e, Q₀.real (G (j, k))) * ν.real (⋃ l, F l) := by
        rw [hF_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_mul]
    _ = Q₀.real ((coordSplitEquiv p) ⁻¹' ((⋃ j, D j) ×ˢ (⋃ k, E k))) * ν.real (⋃ l, F l) := by
        rw [hG_sum]

/-- **Small-$\varepsilon$ well-definedness and total-defect bound for `epsRateFamily`**: for
probability measures `Q₀` and `ν` and pairwise disjoint measurable families `D`, `E`, `F`, there
exists `ε₀ > 0` such that for all `ε ∈ (0, ε₀)`:
1. every rate entry lies in `[0, 1]`,
2. the total occupation lower bound $\sum_{j,k,l} (1 - r_{j,k,l})$ lies in `[0, 1]`,
3. $1 - r_{j,k,l} \in (0, 1)$ whenever $\kappa_{j,k,l} \in (0, 1)$, and
4. the total defect $r = 1 - \sum_{j,k,l} (1 - r_{j,k,l})$ satisfies
   $r \le 1 - Q_0(\psi_p^{-1}((\bigcup_j D_j) \times (\bigcup_k E_k))) \nu(\bigcup_l F_l) +
   d e f \varepsilon$. -/
theorem exists_pos_epsRateFamily_valid {N d e f_card : ℕ} {W : Type*} [MeasurableSpace W]
    (Q₀ : Measure (Fin N → ℝ)) [IsProbabilityMeasure Q₀]
    (ν : Measure W) [IsProbabilityMeasure ν] (p : Finset (Fin N))
    {D : Fin d → Set (Fin #p → ℝ)} {E : Fin e → Set (Fin #(pᶜ) → ℝ)} {F : Fin f_card → Set W}
    (hD_meas : ∀ j, MeasurableSet (D j)) (hD_disj : Pairwise (Disjoint on D))
    (hE_meas : ∀ k, MeasurableSet (E k)) (hE_disj : Pairwise (Disjoint on E))
    (hF_meas : ∀ l, MeasurableSet (F l)) (hF_disj : Pairwise (Disjoint on F)) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Set.Ioo 0 ε₀,
      (∀ j k l, epsRateFamily Q₀ ν p D E F ε j k l ∈ Set.Icc (0 : ℝ) 1) ∧
        (∑ j, ∑ k, ∑ l, (1 - epsRateFamily Q₀ ν p D E F ε j k l)) ∈ Set.Icc (0 : ℝ) 1 ∧
        (∀ j k l,
          Q₀.real ((coordSplitEquiv p) ⁻¹' (D j ×ˢ E k)) * ν.real (F l) ∈ Set.Ioo (0 : ℝ) 1 →
            1 - epsRateFamily Q₀ ν p D E F ε j k l ∈ Set.Ioo (0 : ℝ) 1) ∧
        1 - (∑ j, ∑ k, ∑ l, (1 - epsRateFamily Q₀ ν p D E F ε j k l)) ≤
          1 - Q₀.real ((coordSplitEquiv p) ⁻¹' ((⋃ j, D j) ×ˢ (⋃ k, E k))) * ν.real (⋃ l, F l) +
            (d * e * f_card : ℝ) * ε := by
  classical
  let κ : Fin d × Fin e × Fin f_card → ℝ :=
    fun x ↦ Q₀.real ((coordSplitEquiv p) ⁻¹' (D x.1 ×ˢ E x.2.1)) * ν.real (F x.2.2)
  let S_pos : Finset (Fin d × Fin e × Fin f_card) :=
    Finset.univ.filter fun x ↦ 0 < κ x ∧ κ x < 1
  let ε₀ : ℝ :=
    if hne : S_pos.Nonempty then min 1 (S_pos.inf' hne fun x ↦ κ x / (1 - κ x)) else 1
  have hε₀_pos : 0 < ε₀ := by
    dsimp only [ε₀]
    split_ifs with hne
    · refine lt_min zero_lt_one ((Finset.lt_inf'_iff hne).mpr fun x hx ↦ ?_)
      have hx' : 0 < κ x ∧ κ x < 1 := (Finset.mem_filter.mp hx).2
      exact div_pos hx'.1 (by linarith [hx'.2])
    · exact zero_lt_one
  have hε₀_le_one : ε₀ ≤ 1 := by
    dsimp only [ε₀]; split_ifs with hne; exacts [min_le_left _ _, le_rfl]
  have hε₀_le_ratio : ∀ x ∈ S_pos, ε₀ ≤ κ x / (1 - κ x) := by
    intro x hx
    have hne : S_pos.Nonempty := ⟨x, hx⟩
    dsimp only [ε₀]; rw [dite_eq_left hne]
    exact (min_le_right _ _).trans (Finset.inf'_le (fun y ↦ κ y / (1 - κ y)) hx)
  refine ⟨ε₀, hε₀_pos, fun ε hε ↦ ?_⟩
  have hε_pos : 0 < ε := hε.1
  have hε_lt_one : ε < 1 := hε.2.trans_le hε₀_le_one
  have hIoo : ∀ j k l,
      Q₀.real ((coordSplitEquiv p) ⁻¹' (D j ×ˢ E k)) * ν.real (F l) ∈ Set.Ioo (0 : ℝ) 1 →
        1 - epsRateFamily Q₀ ν p D E F ε j k l ∈ Set.Ioo (0 : ℝ) 1 := by
    intro j k l hmem
    rw [epsRateFamily_of_mem_Ioo ε hmem]
    have hx_mem : (j, k, l) ∈ S_pos := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩
    have hε_lt_div : ε < κ (j, k, l) / (1 - κ (j, k, l)) :=
      hε.2.trans_le (hε₀_le_ratio (j, k, l) hx_mem)
    have h1sub_pos : 0 < 1 - κ (j, k, l) := by
      change 0 < 1 - Q₀.real ((coordSplitEquiv p) ⁻¹' (D j ×ˢ E k)) * ν.real (F l)
      linarith [hmem.2]
    have hmul_lt := (lt_div_iff₀ h1sub_pos).mp hε_lt_div
    have hmul_pos := mul_pos (by linarith : 0 < 1 + ε) h1sub_pos
    change 1 - (1 + ε) * (1 - κ (j, k, l)) ∈ Set.Ioo (0 : ℝ) 1
    exact ⟨by linarith, by linarith⟩
  have hentry_Icc : ∀ j k l, epsRateFamily Q₀ ν p D E F ε j k l ∈ Set.Icc (0 : ℝ) 1 := by
    intro j k l
    have hκ_Icc := prod_measureReal_mem_Icc Q₀ ν p (D j) (E k) (F l)
    by_cases hmem : κ (j, k, l) ∈ Set.Ioo (0 : ℝ) 1
    · have hsub := hIoo j k l hmem
      exact ⟨by linarith [hsub.2], by linarith [hsub.1]⟩
    · by_cases h0 : κ (j, k, l) = 0
      · rw [epsRateFamily_of_eq_zero ε h0]; exact ⟨zero_le_one, le_rfl⟩
      · have h1 : κ (j, k, l) = 1 := by
          have hpos : 0 < κ (j, k, l) := lt_of_le_of_ne hκ_Icc.1 (Ne.symm h0)
          have hnlt : ¬ κ (j, k, l) < 1 := fun hlt ↦ hmem ⟨hpos, hlt⟩
          linarith [hκ_Icc.2]
        rw [epsRateFamily_of_eq_one ε h1]; exact ⟨hε_pos.le, hε_lt_one.le⟩
  have hsum_κ :=
    sum_prod_measureReal_disjoint Q₀ ν p hD_meas hD_disj hE_meas hE_disj hF_meas hF_disj
  have hK_Icc := prod_measureReal_mem_Icc Q₀ ν p (⋃ j, D j) (⋃ k, E k) (⋃ l, F l)
  have hsum_nonneg : 0 ≤ ∑ j, ∑ k, ∑ l, (1 - epsRateFamily Q₀ ν p D E F ε j k l) :=
    Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun l _ ↦
      sub_nonneg.mpr (hentry_Icc j k l).2
  have hsum_le_K :
      (∑ j, ∑ k, ∑ l, (1 - epsRateFamily Q₀ ν p D E F ε j k l)) ≤
        Q₀.real ((coordSplitEquiv p) ⁻¹' ((⋃ j, D j) ×ˢ (⋃ k, E k))) * ν.real (⋃ l, F l) := by
    rw [← hsum_κ]
    refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun l _ ↦ ?_
    exact one_sub_epsRateFamily_le Q₀ ν p D E F hε_pos.le j k l
  have hdefect :
      1 - (∑ j, ∑ k, ∑ l, (1 - epsRateFamily Q₀ ν p D E F ε j k l)) ≤
        1 - Q₀.real ((coordSplitEquiv p) ⁻¹' ((⋃ j, D j) ×ˢ (⋃ k, E k))) * ν.real (⋃ l, F l) +
          (d * e * f_card : ℝ) * ε := by
    have hdiff :
        Q₀.real ((coordSplitEquiv p) ⁻¹' ((⋃ j, D j) ×ˢ (⋃ k, E k))) * ν.real (⋃ l, F l) -
            (∑ j, ∑ k, ∑ l, (1 - epsRateFamily Q₀ ν p D E F ε j k l)) ≤
          ∑ _j : Fin d, ∑ _k : Fin e, ∑ _l : Fin f_card, ε := by
      rw [← hsum_κ, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun l _ ↦ ?_
      linarith [sub_le_one_sub_epsRateFamily Q₀ ν p D E F hε_pos.le j k l]
    have hconst : (∑ _j : Fin d, ∑ _k : Fin e, ∑ _l : Fin f_card, ε) =
        (d * e * f_card : ℝ) * ε := by
      simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    linarith
  exact ⟨hentry_Icc, ⟨hsum_nonneg, hsum_le_K.trans hK_Icc.2⟩, hIoo, hdefect⟩

end EpsRateFamily

/-! ### Stabilization entropy upper bound via channel capacity -/

section CapacityBound

private lemma one_sub_epsRateFamily_le_of_abs_sub_lt {N d e f_card : ℕ} {W : Type*}
    [MeasurableSpace W] (Q₀ : Measure (Fin N → ℝ)) [IsProbabilityMeasure Q₀]
    (ν : Measure W) [IsProbabilityMeasure ν] (p : Finset (Fin N))
    (D : Fin d → Set (Fin #p → ℝ)) (E : Fin e → Set (Fin #(pᶜ) → ℝ))
    (F : Fin f_card → Set W) (ε : ℝ) {a : ℝ} (ha : 0 ≤ a)
    {j : Fin d} {k : Fin e} {l : Fin f_card}
    (hclose :
      |a - Q₀.real ((coordSplitEquiv p) ⁻¹' (D j ×ˢ E k)) * ν.real (F l)| <
        @ite ℝ (0 < Q₀.real ((coordSplitEquiv p) ⁻¹' (D j ×ˢ E k)) * ν.real (F l) ∧
            Q₀.real ((coordSplitEquiv p) ⁻¹' (D j ×ˢ E k)) * ν.real (F l) < 1)
          (Classical.propDecidable _)
          (ε * (1 - Q₀.real ((coordSplitEquiv p) ⁻¹' (D j ×ˢ E k)) * ν.real (F l))) ε) :
    1 - epsRateFamily Q₀ ν p D E F ε j k l ≤ a := by
  let κ := Q₀.real ((coordSplitEquiv p) ⁻¹' (D j ×ˢ E k)) * ν.real (F l)
  have hκ_Icc : κ ∈ Set.Icc (0 : ℝ) 1 := prod_measureReal_mem_Icc Q₀ ν p (D j) (E k) (F l)
  have hlow := (abs_lt.mp hclose).1
  split_ifs at hlow with hmem
  · rw [epsRateFamily_of_mem_Ioo ε hmem]
    change 1 - (1 + ε) * (1 - κ) ≤ a
    change -(ε * (1 - κ)) < a - κ at hlow
    linarith
  · by_cases h0 : κ = 0
    · rw [epsRateFamily_of_eq_zero ε h0, sub_self]; exact ha
    · have h1 : κ = 1 := by
        have hpos : 0 < κ := lt_of_le_of_ne hκ_Icc.1 (Ne.symm h0)
        have hnlt : ¬ κ < 1 := fun hlt ↦ hmem ⟨hpos, hlt⟩
        linarith [hκ_Icc.2]
      rw [epsRateFamily_of_eq_one ε h1]
      change -ε < a - κ at hlow
      linarith

/-- **Modular stabilization entropy upper bound**: if a causal coding--control policy `γ` over a
finite channel alphabet `𝓜` generates a closed-loop trajectory whose joint state--noise empirical
occupation frequencies in `(coordSplitEquiv p) ⁻¹' (D j ×ˢ E k)` and `F l` converge almost surely
to `Q₀.real ((coordSplitEquiv p) ⁻¹' (D j ×ˢ E k)) * ν.real (F l)` for all `(j, k, l)`, then for
every `ρ ∈ (0, 1)` and every `ε > 0`, the stabilization entropy at rate family `epsRateFamily` is
at most `channelCapacity 𝓜`. -/
theorem stabilizationEntropy_le_channelCapacity_of_ae_tendsto {N N' d e f_card : ℕ}
    {Ω W 𝓜 : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace W] [Fintype 𝓜]
    {f : (Fin N → ℝ) × W → (Fin N → ℝ)} (B : Matrix (Fin N) (Fin N') ℝ)
    (γ : CodingControlPolicy N N' 𝓜) (p : Finset (Fin N))
    {x₀ : Ω → Fin N → ℝ} {w : ℕ → Ω → W}
    (Q₀ : Measure (Fin N → ℝ)) [IsProbabilityMeasure Q₀]
    (ν : Measure W) [IsProbabilityMeasure ν]
    {D : Fin d → Set (Fin #p → ℝ)} {E : Fin e → Set (Fin #(pᶜ) → ℝ)}
    {F : Fin f_card → Set W} {ρ ε : ℝ}
    (hf : Measurable f) (hx₀ : Measurable x₀) (hw : ∀ t, Measurable (w t))
    (hD_meas : ∀ j, MeasurableSet (D j)) (hE_meas : ∀ k, MeasurableSet (E k))
    (hF_meas : ∀ l, MeasurableSet (F l)) (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 < ε)
    (hconv : ∀ (j : Fin d) (k : Fin e) (l : Fin f_card),
      ∀ᵐ ω ∂P,
        Tendsto
          (fun T : ℕ ↦
            (T : ℝ)⁻¹ *
              ∑ t ∈ Finset.range T,
                ((coordSplitEquiv p) ⁻¹' (D j ×ˢ E k)).indicator (1 : (Fin N → ℝ) → ℝ)
                  (closedLoopState f B γ (x₀ ω) (fun r ↦ w r ω) t) *
                  (F l).indicator (1 : W → ℝ) (w t ω))
          atTop
          (𝓝 (Q₀.real ((coordSplitEquiv p) ⁻¹' (D j ×ˢ E k)) * ν.real (F l)))) :
    stabilizationEntropy f B p x₀ w P D E F ρ (epsRateFamily Q₀ ν p D E F ε) ≤
      (channelCapacity 𝓜 : EReal) := by
  let κ : Fin d → Fin e → Fin f_card → ℝ :=
    fun j k l ↦ Q₀.real ((coordSplitEquiv p) ⁻¹' (D j ×ˢ E k)) * ν.real (F l)
  let δ : Fin d → Fin e → Fin f_card → ℝ := fun j k l ↦
    @ite ℝ (0 < κ j k l ∧ κ j k l < 1) (Classical.propDecidable _) (ε * (1 - κ j k l)) ε
  have hδ_pos : ∀ j k l, 0 < δ j k l := by
    intro j k l; dsimp only [δ]; split_ifs with h
    · exact mul_pos hε (by linarith [h.2])
    · exact hε
  let avg : ℕ → Fin d → Fin e → Fin f_card → Ω → ℝ := fun T j k l ω ↦
    (T : ℝ)⁻¹ *
      ∑ t ∈ Finset.range T,
        ((coordSplitEquiv p) ⁻¹' (D j ×ˢ E k)).indicator (1 : (Fin N → ℝ) → ℝ)
          (closedLoopState f B γ (x₀ ω) (fun r ↦ w r ω) t) *
          (F l).indicator (1 : W → ℝ) (w t ω)
  have havg_meas : ∀ T j k l, Measurable (avg T j k l) := by
    intro T j k l
    have hDE_meas : MeasurableSet ((coordSplitEquiv p) ⁻¹' (D j ×ˢ E k)) :=
      ((hD_meas j).prod (hE_meas k)).preimage (coordSplitEquiv p).continuous.measurable
    refine measurable_const.mul (Finset.measurable_sum (Finset.range T) fun t _ ↦ ?_)
    exact ((measurable_const.indicator hDE_meas).comp
      (measurable_closedLoopState B γ hf hx₀ hw t)).mul
      ((measurable_const.indicator (hF_meas l)).comp (hw t))
  let E_ev : ℕ → Set Ω := fun J ↦
    {ω : Ω | ∀ T ≥ J, ∀ (j : Fin d) (k : Fin e) (l : Fin f_card),
      |avg T j k l ω - κ j k l| < δ j k l}
  have hE_meas : ∀ J, MeasurableSet (E_ev J) := by
    intro J
    have heq : E_ev J =
        ⋂ (T : ℕ) (_ : T ≥ J) (j : Fin d) (k : Fin e) (l : Fin f_card),
          (fun ω ↦ |avg T j k l ω - κ j k l|) ⁻¹' Set.Iio (δ j k l) := by
      ext ω; simp [E_ev]
    rw [heq]
    refine MeasurableSet.iInter fun T ↦ MeasurableSet.iInter fun _ ↦
      MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun l ↦ ?_
    exact isOpen_Iio.measurableSet.preimage
      (continuous_abs.measurable.comp ((havg_meas T j k l).sub measurable_const))
  have hE_mono : Monotone E_ev := fun _ _ hJ _ hω T hT j k l ↦ hω T (hJ.trans hT) j k l
  have hconv_all : ∀ᵐ ω ∂P, ∀ j k l, Tendsto (fun T ↦ avg T j k l ω) atTop (𝓝 (κ j k l)) :=
    ae_all_iff.mpr fun j ↦ ae_all_iff.mpr fun k ↦ ae_all_iff.mpr fun l ↦ hconv j k l
  have hUnion_ae : ∀ᵐ ω ∂P, ω ∈ ⋃ J : ℕ, E_ev J := by
    filter_upwards [hconv_all] with ω hω
    have hev : ∀ᶠ T : ℕ in atTop, ∀ (j : Fin d) (k : Fin e) (l : Fin f_card),
        |avg T j k l ω - κ j k l| < δ j k l := by
      rw [eventually_all]; intro j; rw [eventually_all]; intro k; rw [eventually_all]; intro l
      refine eventually_atTop.mpr ?_
      simpa only [Real.dist_eq] using Metric.tendsto_atTop.mp (hω j k l) (δ j k l) (hδ_pos j k l)
    obtain ⟨J, hJ⟩ := eventually_atTop.mp hev
    exact mem_iUnion.mpr ⟨J, hJ⟩
  have hUnion_prob : P (⋃ J : ℕ, E_ev J) = 1 :=
    (mem_ae_iff_prob_eq_one (MeasurableSet.iUnion hE_meas)).mp hUnion_ae
  have htendsto_real : Tendsto (fun J ↦ P.real (E_ev J)) atTop (𝓝 1) := by
    have htendsto_ennreal : Tendsto (fun J ↦ P (E_ev J)) atTop (𝓝 1) := by
      rw [← hUnion_prob]; exact tendsto_measure_iUnion_atTop hE_mono
    simpa only [Function.comp_def, measureReal_def, ENNReal.toReal_one] using
      (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp htendsto_ennreal
  have hev_prob : ∀ᶠ T : ℕ in atTop, 1 - ρ ≤ P.real (E_ev T) := by
    filter_upwards [(tendsto_order.mp htendsto_real).1 (1 - ρ) (by linarith [hρ.1])] with T hT
    exact hT.le
  have hnonempty_M : Nonempty 𝓜 := γ.nonempty_alphabet
  rw [stabilizationEntropy_def]
  refine limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [hev_prob, eventually_ge_atTop 1] with T hprobT hT1
  obtain ⟨codebook, hcard_le, hmem_code⟩ := exists_finset_closedLoopControl_prefix f B γ T
  have hspan : IsSpanningControlSet f B p x₀ w P T D E F ρ (epsRateFamily Q₀ ν p D E F ε)
      (codebook : Set (Fin T → Fin N' → ℝ)) := by
    rw [isSpanningControlSet_iff_indicator_sum]
    refine ⟨E_ev T, hE_meas T, hprobT, fun ω hω ↦ ?_⟩
    let u : Fin T → Fin N' → ℝ :=
      fun s : Fin T ↦ closedLoopControl f B γ (x₀ ω) (fun r ↦ w r ω) s
    refine ⟨u, Finset.mem_coe.mpr (hmem_code (x₀ ω) (fun r ↦ w r ω)), fun j k l ↦ ?_⟩
    have havg_eq :
        (T : ℝ)⁻¹ *
            ∑ t ∈ Finset.range T,
              ((coordSplitEquiv p) ⁻¹' (D j ×ˢ E k)).indicator (1 : (Fin N → ℝ) → ℝ)
                (openLoopState f B (x₀ ω) (extendControl u) (fun s ↦ w s ω) t) *
                (F l).indicator (1 : W → ℝ) (w t ω) = avg T j k l ω := by
      dsimp only [avg]; congr 1
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      rw [closedLoopState_eq_openLoopState_extendControl f B γ (x₀ ω) (fun r ↦ w r ω)
        (Nat.le_of_lt (Finset.mem_range.mp ht))]
    rw [havg_eq]
    have havg_nonneg : 0 ≤ avg T j k l ω :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun t _ ↦
        mul_nonneg (indicator_nonneg (fun _ _ ↦ zero_le_one) _)
          (indicator_nonneg (fun _ _ ↦ zero_le_one) _))
    exact one_sub_epsRateFamily_le_of_abs_sub_lt Q₀ ν p D E F ε havg_nonneg (hω T le_rfl j k l)
  have hmin_le : minSpanningCard f B p x₀ w P D E F ρ (epsRateFamily Q₀ ν p D E F ε) T ≤
      ((Fintype.card 𝓜 ^ T : ℕ) : ℕ∞) :=
    (minSpanningCard_le_card hspan).trans (by exact_mod_cast hcard_le)
  have hlog_le :
      enatLog2 (minSpanningCard f B p x₀ w P D E F ρ (epsRateFamily Q₀ ν p D E F ε) T) ≤
        (((T : ℝ) * channelCapacity 𝓜 : ℝ) : EReal) := by
    calc enatLog2 (minSpanningCard f B p x₀ w P D E F ρ (epsRateFamily Q₀ ν p D E F ε) T)
        ≤ enatLog2 ((Fintype.card 𝓜 ^ T : ℕ) : ℕ∞) := enatLog2_mono hmin_le
      _ = ((Real.logb 2 ((Fintype.card 𝓜 ^ T : ℕ) : ℝ) : ℝ) : EReal) :=
          enatLog2_natCast_of_pos (Nat.pow_pos Fintype.card_pos)
      _ = (((T : ℝ) * channelCapacity 𝓜 : ℝ) : EReal) := by
          rw [Nat.cast_pow, Real.logb_pow, ← channelCapacity_def]
  have hT_ne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hT1)
  calc ((T : ℝ)⁻¹ : EReal) *
          enatLog2 (minSpanningCard f B p x₀ w P D E F ρ (epsRateFamily Q₀ ν p D E F ε) T)
      ≤ ((T : ℝ)⁻¹ : EReal) * (((T : ℝ) * channelCapacity 𝓜 : ℝ) : EReal) :=
        ereal_coe_mul_mono_of_nonneg (by positivity) hlog_le
    _ = (((T : ℝ)⁻¹ * ((T : ℝ) * channelCapacity 𝓜) : ℝ) : EReal) := by
        rw [← EReal.coe_inv (T : ℝ), ← EReal.coe_mul]
    _ = (channelCapacity 𝓜 : EReal) := by rw [inv_mul_cancel_left₀ hT_ne]

/-- **Closed-loop AMS ergodic stabilization entropy bound for arbitrary $\varepsilon > 0$**: if a
causal coding--control policy `γ` over a noiseless channel with finite alphabet `𝓜` renders the
closed-loop state process driven by i.i.d. noise `w` (independent of `x₀`) AMS ergodic with
asymptotic mean `Q`, then for any measurable families `D`, `E`, `F`, any `ρ ∈ (0, 1)`, and any
`ε > 0`, the stabilization entropy at `epsRateFamily (coordMarginal Q) ν p D E F ε` is bounded
above by `channelCapacity 𝓜`. -/
theorem stabilizationEntropy_epsRateFamily_le_channelCapacity_of_pos
    {N N' d e f_card : ℕ} {Ω W 𝓜 : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [MeasurableSpace W] [Fintype 𝓜]
    {f : (Fin N → ℝ) × W → (Fin N → ℝ)} (B : Matrix (Fin N) (Fin N') ℝ)
    (γ : CodingControlPolicy N N' 𝓜) (p : Finset (Fin N))
    {x₀ : Ω → Fin N → ℝ} {w : ℕ → Ω → W} {ν : Measure W} {Q : Measure (ℕ → Fin N → ℝ)}
    {D : Fin d → Set (Fin #p → ℝ)} {E : Fin e → Set (Fin #(pᶜ) → ℝ)}
    {F : Fin f_card → Set W} {ρ ε : ℝ}
    (hf : Measurable f) (hx₀ : Measurable x₀) (hw : ∀ t, Measurable (w t))
    (hind_w : iIndepFun w P) (hν : ∀ t, P.map (w t) = ν)
    (hind_x₀ : IndepFun x₀ (fun ω t ↦ w t ω) P)
    (hAMS : IsAMSErgodicWith
      (TauCeti.Probability.pathLaw P
        (fun t ω ↦ closedLoopState f B γ (x₀ ω) (fun r ↦ w r ω) t)) Q)
    (hD_meas : ∀ j, MeasurableSet (D j)) (hE_meas : ∀ k, MeasurableSet (E k))
    (hF_meas : ∀ l, MeasurableSet (F l)) (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 < ε) :
    stabilizationEntropy f B p x₀ w P D E F ρ
        (epsRateFamily (coordMarginal Q) ν p D E F ε) ≤
      (channelCapacity 𝓜 : EReal) := by
  have hQ_prob : IsProbabilityMeasure Q :=
    ((isAMSErgodicWith_iff _ _).mp hAMS).1.isProbabilityMeasure
  have hν_prob : IsProbabilityMeasure ν :=
    ⟨by rw [← hν 0, Measure.map_apply (hw 0) MeasurableSet.univ, preimage_univ]; exact measure_univ⟩
  have hX_meas : ∀ t, Measurable (fun ω ↦ closedLoopState f B γ (x₀ ω) (fun r ↦ w r ω) t) :=
    measurable_closedLoopState B γ hf hx₀ hw
  have hind_step := indepFun_closedLoopState_noise B γ hf hx₀ hw hind_w hind_x₀
  refine stabilizationEntropy_le_channelCapacity_of_ae_tendsto B γ p (coordMarginal Q) ν
    hf hx₀ hw hD_meas hE_meas hF_meas hρ hε (fun j k l ↦ ?_)
  have hDE_meas : MeasurableSet ((coordSplitEquiv p) ⁻¹' (D j ×ˢ E k)) :=
    ((hD_meas j).prod (hE_meas k)).preimage (coordSplitEquiv p).continuous.measurable
  exact joint_state_noise_indicator_tendsto hX_meas hw hAMS hν hind_step hDE_meas (hF_meas l)

/-- **Stabilization entropy upper bound via channel capacity**: under the closed-loop system with
measurable plant `f`, measurable initial state `x₀` independent of the i.i.d. noise process `w`
with marginal `ν`, and a causal coding--control policy `γ` over a finite alphabet `𝓜` rendering the
state process AMS ergodic with asymptotic mean `Q`, for any pairwise disjoint measurable families
`D`, `E`, `F` and any `ρ ∈ (0, 1)`, there exists `ε₀ > 0` such that for all `ε ∈ (0, ε₀)`, the
rate family `epsRateFamily (coordMarginal Q) ν p D E F ε` is valid and its stabilization entropy is
at most `channelCapacity 𝓜`. -/
theorem stabilizationEntropy_epsRateFamily_le_channelCapacity
    {N N' d e f_card : ℕ} {Ω W 𝓜 : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [MeasurableSpace W] [Fintype 𝓜]
    {f : (Fin N → ℝ) × W → (Fin N → ℝ)} (B : Matrix (Fin N) (Fin N') ℝ)
    (γ : CodingControlPolicy N N' 𝓜) (p : Finset (Fin N))
    {x₀ : Ω → Fin N → ℝ} {w : ℕ → Ω → W} {ν : Measure W} {Q : Measure (ℕ → Fin N → ℝ)}
    {D : Fin d → Set (Fin #p → ℝ)} {E : Fin e → Set (Fin #(pᶜ) → ℝ)}
    {F : Fin f_card → Set W} {ρ : ℝ}
    (hf : Measurable f) (hx₀ : Measurable x₀) (hw : ∀ t, Measurable (w t))
    (hind_w : iIndepFun w P) (hν : ∀ t, P.map (w t) = ν)
    (hind_x₀ : IndepFun x₀ (fun ω t ↦ w t ω) P)
    (hAMS : IsAMSErgodicWith
      (TauCeti.Probability.pathLaw P
        (fun t ω ↦ closedLoopState f B γ (x₀ ω) (fun r ↦ w r ω) t)) Q)
    (hD_meas : ∀ j, MeasurableSet (D j)) (hD_disj : Pairwise (Disjoint on D))
    (hE_meas : ∀ k, MeasurableSet (E k)) (hE_disj : Pairwise (Disjoint on E))
    (hF_meas : ∀ l, MeasurableSet (F l)) (hF_disj : Pairwise (Disjoint on F))
    (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Set.Ioo 0 ε₀,
      (∀ j k l, epsRateFamily (coordMarginal Q) ν p D E F ε j k l ∈ Set.Icc (0 : ℝ) 1) ∧
        (∑ j, ∑ k, ∑ l, (1 - epsRateFamily (coordMarginal Q) ν p D E F ε j k l)) ∈
          Set.Icc (0 : ℝ) 1 ∧
        (∀ j k l,
          (coordMarginal Q).real ((coordSplitEquiv p) ⁻¹' (D j ×ˢ E k)) * ν.real (F l) ∈
              Set.Ioo (0 : ℝ) 1 →
            1 - epsRateFamily (coordMarginal Q) ν p D E F ε j k l ∈ Set.Ioo (0 : ℝ) 1) ∧
        1 - (∑ j, ∑ k, ∑ l, (1 - epsRateFamily (coordMarginal Q) ν p D E F ε j k l)) ≤
          1 - (coordMarginal Q).real ((coordSplitEquiv p) ⁻¹' ((⋃ j, D j) ×ˢ (⋃ k, E k))) *
            ν.real (⋃ l, F l) + (d * e * f_card : ℝ) * ε ∧
        stabilizationEntropy f B p x₀ w P D E F ρ
            (epsRateFamily (coordMarginal Q) ν p D E F ε) ≤
          (channelCapacity 𝓜 : EReal) := by
  have hQ_prob : IsProbabilityMeasure Q :=
    ((isAMSErgodicWith_iff _ _).mp hAMS).1.isProbabilityMeasure
  have hν_prob : IsProbabilityMeasure ν :=
    ⟨by rw [← hν 0, Measure.map_apply (hw 0) MeasurableSet.univ, preimage_univ]; exact measure_univ⟩
  obtain ⟨ε₀, hε₀_pos, hvalid⟩ := exists_pos_epsRateFamily_valid (coordMarginal Q) ν p
    hD_meas hD_disj hE_meas hE_disj hF_meas hF_disj
  refine ⟨ε₀, hε₀_pos, fun ε hε ↦ ?_⟩
  rcases hvalid ε hε with ⟨h1, h2, h3, h4⟩
  refine ⟨h1, h2, h3, h4, ?_⟩
  exact stabilizationEntropy_epsRateFamily_le_channelCapacity_of_pos B γ p
    hf hx₀ hw hind_w hν hind_x₀ hAMS hD_meas hE_meas hF_meas hρ hε.1

end CapacityBound

end Papers.arxiv_2109_01968

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Volker Mayer, Mariusz Urbański, "The exact
   value of Hausdorff dimension of escaping sets of class $${\mathcal {B}}$$ meromorphic
   functions", arXiv:2103.02254, https://arxiv.org/abs/2103.02254, DOI:
   https://doi.org/10.1007/s00039-021-00582-4. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Meromorphic.BaranskiSchubert
public import Papers.arxiv_2103_02254.FiniteOrderExamples
public import Papers.arxiv_2103_02254.LowerBound
public import Papers.arxiv_2103_02254.UpperBound

/-!
# Main Hausdorff Dimension Theorems and Divergence Gap Remarks (`arXiv:2103.02254`)

Formalization of the main theorems in Section 1 (`Theorem 1.3` / `\label{theo main}` and
`Corollary 1.4`) and the Section 7.1 `Remark 7.5` strict inequality (`\dim_H(\mathcal{I}_R(f)) >
\delta(f)` under divergence at $t = \delta(f)$) for Volker Mayer and Mariusz Urbański, *The exact
value of Hausdorff dimension of escaping sets of class $\mathcal{B}$ meromorphic functions*
(`arXiv:2103.02254`, `main.tex`).

## Main declarations

* `Papers.«arxiv-2103.02254».theorem1_3`,
  `Papers.«arxiv-2103.02254».theorem1_3_uniform`:
  exact Hausdorff dimension formula
  $\dim_{\mathrm{H}}(\mathcal{I}(f)) = \lim_{R \to \infty} \dim_{\mathrm{H}}(\mathcal{I}_R(f)) =
  \delta(f)$ (`\label{theo main}`).
* `Papers.«arxiv-2103.02254».corollary1_4_cofinite`,
  `Papers.«arxiv-2103.02254».corollary1_4`:
  full finite-order escaping-dimension dichotomy (`Corollary 1.4`):
  $\dim_{\mathrm{H}}(\mathcal{I}(f)) = 2$ when $\infty \in \mathrm{AV}(f)$ (via
  Barański–Schubert) and $\delta(f)$ otherwise.
* `Papers.«arxiv-2103.02254».remark7_5_case1`,
  `Papers.«arxiv-2103.02254».remark7_5_case2`:
  Section 7.1 `Remark 7.5` strict inequality
  $\delta(f) < \dim_{\mathrm{H}}(\mathcal{I}_R(f))$ for all $R \in \mathbb{R}$ together with
  $\lim_{R \to \infty} \dim_{\mathrm{H}}(\mathcal{I}_R(f)) = \delta(f)$ in both lattice
  examples (`Theorem 7.1` Cases (1) and (2)).

## Source correspondence

* Section 1, `\label{theo main}` (`Theorem 1.3`, `main.tex:520-527`): `theorem1_3`,
  `theorem1_3_uniform`.
* Section 1, `Corollary 1.4` (`main.tex:534-543`): `corollary1_4_cofinite`, `corollary1_4`.
* Section 7.1, `Remark 7.5` (`main.tex:1562-1567`): `remark7_5_case1`, `remark7_5_case2`.

## Formalization notes

None in this module; see `Remark35Erratum.lean` and `ConeDesingularization.lean` for the
compiled statement discrepancies in `Remark 3.5` and `Section 5.2` (`M = 1` cone convexity).
-/

public section

namespace Papers.arxiv_2103_02254

open Dynamics Filter Metric OnePoint Set Topology ValueDistribution
open scoped ENNReal

section MainResults

/-- **Theorem 1.3 (`\label{theo main}`, cofinite pole-multiplicity form).** Let $f \in \mathcal{B}$
be meromorphic on $\mathbb{C}$ such that $\infty$ is not a meromorphic asymptotic value and at most
finitely many poles have multiplicity strictly greater than $B$. Then
$$\dim_{\mathrm{H}}(\mathcal{I}(f)) =
  \lim_{R \to \infty} \dim_{\mathrm{H}}(\mathcal{I}_R(f)) =
  \inf_{R \in \mathbb{R}} \dim_{\mathrm{H}}(\mathcal{I}_R(f)) =
  \mathrm{ENNReal.ofReal}(\delta(f)).$$ -/
theorem theorem1_3 {f : ℂ → ℂ} (hfB : InClassB f)
    (hno_av : ¬ IsMeromorphicAsymptoticValue f (∞ : OnePoint ℂ)) {B : ℕ}
    (hB : {a ∈ meromorphicPoles f | B < poleMultiplicity f a}.Finite) :
    dimH (meromorphicEscapingSet f) = ENNReal.ofReal (poleSeriesCriticalExponent f) ∧
    Tendsto (fun R : ℝ ↦ dimH (meromorphicEventuallyLargeSet f R)) atTop
      (𝓝 (ENNReal.ofReal (poleSeriesCriticalExponent f))) ∧
    (⨅ R : ℝ, dimH (meromorphicEventuallyLargeSet f R)) =
      ENNReal.ofReal (poleSeriesCriticalExponent f) := by
  obtain ⟨L, hL_tendsto, hI_le_L, hL_le_δ⟩ := proposition3_4 hfB hno_av hB
  have hδ_le_I :
      ENNReal.ofReal (poleSeriesCriticalExponent f) ≤ dimH (meromorphicEscapingSet f) := by
    by_cases hinf : (meromorphicPoles f).Infinite
    · exact le_dimH_meromorphicEscapingSet_of_infinite_poles hfB hinf hB
    · have hfin : (meromorphicPoles f).Finite := Set.not_infinite.mp hinf
      have hcrit_le0 : poleSeriesCriticalExponent f ≤ 0 := by
        rw [poleSeriesCriticalExponent_def, poleSeriesCriticalExponentOn_def]
        have hsum0 :
            poleSeriesSummable f (meromorphicPoles f) (maxPoleMultiplicityLimsup f) 0 := by
          rw [poleSeriesSummable_iff]
          have : Finite ↥(meromorphicPoles f \ {0}) :=
            (hfin.subset Set.sdiff_subset).to_subtype
          exact Summable.of_finite
        by_cases hbdd : BddBelow {t : ℝ |
            poleSeriesSummable f (meromorphicPoles f) (maxPoleMultiplicityLimsup f) t}
        · exact csInf_le hbdd hsum0
        · rw [Real.sInf_of_not_bddBelow hbdd]
      rw [ENNReal.ofReal_of_nonpos hcrit_le0]
      exact zero_le
  have hI_eq : dimH (meromorphicEscapingSet f) =
      ENNReal.ofReal (poleSeriesCriticalExponent f) :=
    le_antisymm (hI_le_L.trans hL_le_δ) hδ_le_I
  have hL_eq : L = ENNReal.ofReal (poleSeriesCriticalExponent f) :=
    le_antisymm hL_le_δ (hδ_le_I.trans hI_le_L)
  have hiInf_eq : (⨅ R : ℝ, dimH (meromorphicEventuallyLargeSet f R)) =
      ENNReal.ofReal (poleSeriesCriticalExponent f) :=
    (tendsto_nhds_unique (tendsto_dimH_meromorphicEventuallyLargeSet f) hL_tendsto).trans hL_eq
  exact ⟨hI_eq, hL_eq ▸ hL_tendsto, hiInf_eq⟩

/-- **Theorem 1.3 (`\label{theo main}`, uniform pole-multiplicity form).** Under a global bound
`∀ a ∈ meromorphicPoles f, poleMultiplicity f a ≤ B`, the escaping Hausdorff dimension and eventual
dimension both equal `ENNReal.ofReal (poleSeriesCriticalExponent f)`. -/
theorem theorem1_3_uniform {f : ℂ → ℂ} (hfB : InClassB f)
    (hno_av : ¬ IsMeromorphicAsymptoticValue f (∞ : OnePoint ℂ)) {B : ℕ}
    (hB : ∀ a ∈ meromorphicPoles f, poleMultiplicity f a ≤ B) :
    dimH (meromorphicEscapingSet f) = ENNReal.ofReal (poleSeriesCriticalExponent f) ∧
    Tendsto (fun R : ℝ ↦ dimH (meromorphicEventuallyLargeSet f R)) atTop
      (𝓝 (ENNReal.ofReal (poleSeriesCriticalExponent f))) ∧
    (⨅ R : ℝ, dimH (meromorphicEventuallyLargeSet f R)) =
      ENNReal.ofReal (poleSeriesCriticalExponent f) :=
  theorem1_3 hfB hno_av (finite_gt_of_forall_poleMultiplicity_le hB)

/-- **Corollary 1.4 (`main.tex:534–543`, cofinite pole-multiplicity form).** For any
transcendental meromorphic function $f \in \mathcal{B}$ of finite Nevanlinna order with cofinitely
bounded pole multiplicities, $\dim_{\mathrm{H}}(\mathcal{I}(f)) = 2$ if $\infty$ is a meromorphic
asymptotic value of $f$, and
$\dim_{\mathrm{H}}(\mathcal{I}(f)) = \mathrm{ENNReal.ofReal}(\delta(f))$ otherwise. -/
theorem corollary1_4_cofinite {f : ℂ → ℂ}
    (hf_tr : ValueDistribution.IsTranscendental f)
    (hf_ord : ValueDistribution.IsFiniteNevanlinnaOrder f)
    (hfB : InClassB f) {B : ℕ}
    (hB : {a ∈ meromorphicPoles f | B < poleMultiplicity f a}.Finite) :
    (IsMeromorphicAsymptoticValue f (∞ : OnePoint ℂ) →
      dimH (meromorphicEscapingSet f) = 2) ∧
    (¬ IsMeromorphicAsymptoticValue f (∞ : OnePoint ℂ) →
      dimH (meromorphicEscapingSet f) = ENNReal.ofReal (poleSeriesCriticalExponent f)) :=
  ⟨fun hav ↦ dimH_meromorphicEscapingSet_eq_two_of_asymptoticValue_infty f hf_tr hf_ord hfB hav,
   fun hno_av ↦ (theorem1_3 hfB hno_av hB).1⟩

/-- **Corollary 1.4 (`main.tex:534–543`, uniform pole-multiplicity form).** For any transcendental
meromorphic function $f \in \mathcal{B}$ of finite Nevanlinna order with uniformly bounded pole
multiplicities, $\dim_{\mathrm{H}}(\mathcal{I}(f)) = 2$ if $\infty \in \mathrm{AV}(f)$ and
$\dim_{\mathrm{H}}(\mathcal{I}(f)) = \mathrm{ENNReal.ofReal}(\delta(f))$ otherwise. -/
theorem corollary1_4 {f : ℂ → ℂ}
    (hf_tr : ValueDistribution.IsTranscendental f)
    (hf_ord : ValueDistribution.IsFiniteNevanlinnaOrder f)
    (hfB : InClassB f) {B : ℕ}
    (hB : ∀ a ∈ meromorphicPoles f, poleMultiplicity f a ≤ B) :
    (IsMeromorphicAsymptoticValue f (∞ : OnePoint ℂ) →
      dimH (meromorphicEscapingSet f) = 2) ∧
    (¬ IsMeromorphicAsymptoticValue f (∞ : OnePoint ℂ) →
      dimH (meromorphicEscapingSet f) = ENNReal.ofReal (poleSeriesCriticalExponent f)) :=
  corollary1_4_cofinite hf_tr hf_ord hfB (finite_gt_of_forall_poleMultiplicity_le hB)

private lemma remark7_5_aux {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M) {α : ℝ} (hα : 2 / (M : ℝ) < α)
    {b : ℤ × ℤ → ℝ} (hb : ∀ p ∈ latticeIndexSet N, 0 < b p ∧ b p ≤ ‖latticePole p‖ ^ (-α))
    (h37 : ∑' p : latticeIndexSet N, ‖latticePole p.1‖ ^ (-(α * (M : ℝ))) ≤
      (2 : ℝ)⁻¹ ^ (M + 1)) :
    let f := latticePoleSeries N M b
    (∀ R : ℝ, ¬ poleSeriesSummable f (meromorphicPoles f) (maxPoleMultiplicityLimsup f)
      (poleSeriesCriticalExponent f) →
      ENNReal.ofReal (poleSeriesCriticalExponent f) <
        dimH (meromorphicEventuallyLargeSet f R)) ∧
    Tendsto (fun R : ℝ ↦ dimH (meromorphicEventuallyLargeSet f R)) atTop
      (𝓝 (ENNReal.ofReal (poleSeriesCriticalExponent f))) := by
  intro f
  obtain ⟨_, _, hfB, _, hno_av, hpoles, hmult, _⟩ := theorem7_1 hN hM hα hb h37
  have hinf : (meromorphicPoles f).Infinite :=
    hpoles ▸ (latticeIndexSet_infinite N).image latticePole_injective.injOn
  have hB : {a ∈ meromorphicPoles f | M < poleMultiplicity f a}.Finite :=
    finite_gt_of_forall_poleMultiplicity_le fun a ha ↦ by
      rw [hpoles] at ha
      obtain ⟨p, hp, rfl⟩ := ha
      exact (hmult p hp).1.le
  refine ⟨fun R hdiv ↦ lt_dimH_meromorphicEventuallyLargeSet_of_divergent_at_criticalExponent
    hfB hinf hB hdiv R, (theorem1_3 hfB hno_av hB).2.1⟩

/-- **Remark 7.5 (`main.tex:1562–1567`), Case (1).** For the algebraic-decay lattice example
`b p = ‖latticePole p‖ ^ (-α)` (`α > 2 / M`), the pole series diverges at the critical exponent
$\delta = 2 / (\alpha + 1 + 1 / M)$, so $\dim_{\mathrm{H}}(\mathcal{I}_R(f)) > \delta$ for every
$R \in \mathbb{R}$, even though $\lim_{R \to \infty} \dim_{\mathrm{H}}(\mathcal{I}_R(f)) =
\delta$. -/
theorem remark7_5_case1 {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M) {α : ℝ} (hα : 2 / (M : ℝ) < α)
    {b : ℤ × ℤ → ℝ} (hb_eq : ∀ p ∈ latticeIndexSet N, b p = ‖latticePole p‖ ^ (-α))
    (h37 : ∑' p : latticeIndexSet N, ‖latticePole p.1‖ ^ (-(α * (M : ℝ))) ≤
      (2 : ℝ)⁻¹ ^ (M + 1)) :
    let f := latticePoleSeries N M b
    ¬ poleSeriesSummable f (meromorphicPoles f) (maxPoleMultiplicityLimsup f)
      (poleSeriesCriticalExponent f) ∧
    (∀ R : ℝ, ENNReal.ofReal (2 / (α + 1 + 1 / (M : ℝ))) <
      dimH (meromorphicEventuallyLargeSet f R)) ∧
    Tendsto (fun R : ℝ ↦ dimH (meromorphicEventuallyLargeSet f R)) atTop
      (𝓝 (ENNReal.ofReal (2 / (α + 1 + 1 / (M : ℝ))))) := by
  have hb : ∀ p ∈ latticeIndexSet N, 0 < b p ∧ b p ≤ ‖latticePole p‖ ^ (-α) := fun p hp ↦ by
    rw [hb_eq p hp]
    exact ⟨Real.rpow_pos_of_pos (zero_lt_one.trans (one_lt_norm_latticePole hN hp)) _, le_rfl⟩
  have hdiv := not_poleSeriesSummable_lattice_case1 hN hM hα hb_eq
  have hcrit := poleSeriesCriticalExponent_lattice_case1 hN hM hα hb_eq
  obtain ⟨hlt, htend⟩ := remark7_5_aux hN hM hα hb h37
  refine ⟨hdiv, fun R ↦ ?_, ?_⟩
  · simpa only [hcrit] using hlt R hdiv
  · simpa only [hcrit] using htend

/-- **Remark 7.5 (`main.tex:1562–1567`), Case (2).** For the exponential-decay lattice example
`b p = Real.exp (-‖latticePole p‖)` satisfying `b p ≤ ‖latticePole p‖ ^ (-α)`, the pole series
diverges at $\delta = 0$, so $\dim_{\mathrm{H}}(\mathcal{I}_R(f)) > 0$ for every $R \in \mathbb{R}$,
while $\lim_{R \to \infty} \dim_{\mathrm{H}}(\mathcal{I}_R(f)) = 0$. -/
theorem remark7_5_case2 {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M) {α : ℝ} (hα : 2 / (M : ℝ) < α)
    {b : ℤ × ℤ → ℝ} (hb_eq : ∀ p ∈ latticeIndexSet N, b p = Real.exp (-‖latticePole p‖))
    (hb_le : ∀ p ∈ latticeIndexSet N, b p ≤ ‖latticePole p‖ ^ (-α))
    (h37 : ∑' p : latticeIndexSet N, ‖latticePole p.1‖ ^ (-(α * (M : ℝ))) ≤
      (2 : ℝ)⁻¹ ^ (M + 1)) :
    let f := latticePoleSeries N M b
    ¬ poleSeriesSummable f (meromorphicPoles f) (maxPoleMultiplicityLimsup f)
      (poleSeriesCriticalExponent f) ∧
    (∀ R : ℝ, 0 < dimH (meromorphicEventuallyLargeSet f R)) ∧
    Tendsto (fun R : ℝ ↦ dimH (meromorphicEventuallyLargeSet f R)) atTop (𝓝 0) := by
  have hb : ∀ p ∈ latticeIndexSet N, 0 < b p ∧ b p ≤ ‖latticePole p‖ ^ (-α) := fun p hp ↦
    ⟨hb_eq p hp ▸ Real.exp_pos _, hb_le p hp⟩
  have hdiv := not_poleSeriesSummable_lattice_case2 hN hM hα hb_eq hb_le
  have hcrit := poleSeriesCriticalExponent_lattice_case2 hN hM hα hb_eq hb_le
  obtain ⟨hlt, htend⟩ := remark7_5_aux hN hM hα hb h37
  refine ⟨hdiv, fun R ↦ ?_, ?_⟩
  · simpa only [hcrit, ENNReal.ofReal_zero] using hlt R hdiv
  · simpa only [hcrit, ENNReal.ofReal_zero] using htend

end MainResults

end Papers.arxiv_2103_02254

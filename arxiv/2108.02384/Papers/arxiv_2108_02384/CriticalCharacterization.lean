module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shiquan Ren, Chong Wang, Chengyuan Wu, and
Jie Wu, "On The Discrete Morse Functions for Hypergraphs", arXiv:2108.02384 (v1),
https://arxiv.org/abs/2108.02384. Original paper copyright (c) 2021 Shiquan Ren, Chong Wang,
Chengyuan Wu, and Jie Wu, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2108_02384.ConditionCExtension

/-!
# Chain-Level Critical Hyperedge Characterizations and Condition (C) Equality

This module formalizes Section 5.2 of Ren, Wang, Wu, and Wu (`arXiv:2108.02384v1`): chain-level
characterizations of critical hyperedges $M(f, \mathcal{H})$ and the critical-set difference
$M(f, \mathcal{H}) \setminus (M(\overline{f}, \Delta\mathcal{H}) \cap \mathcal{H})$ via the induced
linear map $R(\mathrm{grad}\,f)$, and the equality
$M(g, \mathcal{H}) = M(f, \mathcal{H}) = M(\overline{f}, \Delta\mathcal{H}) \cap \mathcal{H}$ under
Condition (C), together with a non-simplicial joint witness on `Fin 4`.

## Main declarations

- **Chain-level gradient API**: `FinHypergraph.MapsCellToPlusMinus`,
  `FinHypergraph.InGradientImage`, `FinHypergraph.GradientVanishesAt`,
  `FinHypergraph.gradientLinearMap_comp_eq_zero_of_upperComplex`,
  `FinHypergraph.criticalSet_eq_not_inGradientImage_and_vanishes`,
  `FinHypergraph.encard_mapsCellToPlusMinus_le_one`,
  `FinHypergraph.gradientLinearMap_lower_middle_upper_comm`.
- **Critical hyperedge comparison**: `FinHypergraph.mem_criticalSet_diff_upperComplex_iff`,
  `FinHypergraph.criticalSet_eq_upperComplex_inter_of_gradientLinearMap_eq`,
  `FinHypergraph.SatisfiesConditionC.criticalSet_eq_of_upperComplex_morse`,
  `FinHypergraph.SatisfiesConditionC.exists_upperComplex_morse_criticalSet_eq`,
  `FinHypergraph.higherSkeletonFin4`, `FinHypergraph.higherSkeletonMorseFun`,
  `FinHypergraph.higherSkeletonFin4_joint_witness`.

## Source correspondence

Coverage of Section 5.2 (`lines 1921–2191`, `\label{pr-5}`, `\label{co-4.a}`, `\label{eq-4.s}`,
`\label{co-4.aa}`, `\label{co-4.bb}`) of `main.tex`
(`arXiv:2108.02384v1`):
- `FinHypergraph.MapsCellToPlusMinus`, `FinHypergraph.InGradientImage`,
  `FinHypergraph.GradientVanishesAt`,
  `FinHypergraph.gradientLinearMap_comp_eq_zero_of_upperComplex`,
  `FinHypergraph.gradientLinearMap_comp_eq_zero_of_upperComplex_eqOn`,
  `FinHypergraph.criticalSet_eq_not_inGradientImage_and_vanishes`,
  `FinHypergraph.criticalSet_eq_not_inGradientImage_and_vanishes_of_upperComplex_eqOn`,
  `FinHypergraph.encard_mapsCellToPlusMinus_le_one`,
  `FinHypergraph.ncard_mapsCellToPlusMinus_le_one`,
  `FinHypergraph.encard_orderedCell_gradientLinearMap_eq_pm_le_one`,
  `FinHypergraph.gradientLinearMap_lower_middle_upper_comm`,
  `FinHypergraph.gradientLinearMap_lower_middle_upper_comm_eqOn`,
  `FinHypergraph.mem_criticalSet_diff_upperComplex_iff`,
  `FinHypergraph.criticalSet_eq_upperComplex_inter_of_gradientLinearMap_eq`,
  `FinHypergraph.SatisfiesConditionC.criticalSet_eq_of_upperComplex_morse`,
  `FinHypergraph.SatisfiesConditionC.exists_upperComplex_morse_criticalSet_eq`.

-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2108_02384

universe u v

namespace FinHypergraph
section CriticalHyperedgeCharacterization
variable {V : Type u} [LinearOrder V]

private lemma not_apply_eq_zero_of_eq_pm_single {R : Type v} [Ring R] [Nontrivial R]
    {ι : Type*} {x : ι →₀ R} {c : ι} (hx : x c = 0)
    (h : x = Finsupp.single c 1 ∨ x = -Finsupp.single c 1) : False := by
  rcases h with h1 | h1
  · rw [h1, Finsupp.single_eq_same] at hx; exact one_ne_zero hx
  · rw [h1, Finsupp.coe_neg, Pi.neg_apply, Finsupp.single_eq_same, neg_eq_zero] at hx
    exact one_ne_zero hx

/-- Chain-level predicate expressing $R(W)(\tau) = \pm \sigma$ for hyperedges $\tau, \sigma$. -/
def MapsCellToPlusMinus (H : FinHypergraph V) (R : Type v) [Ring R]
    (W : Set (Finset V × Finset V)) (τ σ : Finset V) : Prop :=
  ∃ (n : ℕ) (cτ : H.OrderedCell n) (cσ : H.OrderedCell (n + 1)), cτ.1.1 = τ ∧ cσ.1.1 = σ ∧
    (H.gradientLinearMap R W n (Finsupp.single cτ 1) = Finsupp.single cσ 1 ∨
      H.gradientLinearMap R W n (Finsupp.single cτ 1) = -Finsupp.single cσ 1)
theorem mapsCellToPlusMinus_def (H : FinHypergraph V) (R : Type v) [Ring R]
    (W : Set (Finset V × Finset V)) (τ σ : Finset V) :
    H.MapsCellToPlusMinus R W τ σ ↔
      ∃ (n : ℕ) (cτ : H.OrderedCell n) (cσ : H.OrderedCell (n + 1)), cτ.1.1 = τ ∧ cσ.1.1 = σ ∧
        (H.gradientLinearMap R W n (Finsupp.single cτ 1) = Finsupp.single cσ 1 ∨
          H.gradientLinearMap R W n (Finsupp.single cτ 1) = -Finsupp.single cσ 1) := Iff.rfl
/-- Over a nontrivial ring $R$, for a discrete Morse function $f$ on $\mathcal{H}$,
$R(\mathrm{grad}\,f)(\tau) = \pm\sigma$ iff $(\tau, \sigma) \in \mathrm{grad}\,f$. -/
theorem mapsCellToPlusMinus_gradField_iff {H : FinHypergraph V} (R : Type v) [Ring R]
    [Nontrivial R] {f : Finset V → ℝ} (hf : H.IsDiscreteMorse f) {τ σ : Finset V} :
    H.MapsCellToPlusMinus R (H.gradField f) τ σ ↔ (τ, σ) ∈ H.gradField f := by
  rw [mapsCellToPlusMinus_def]; constructor
  · rintro ⟨n, cτ, cσ, rfl, rfl, hpm⟩; by_contra hnot
    by_cases hex : ∃ β : H.OrderedCell (n + 1), (cτ.1.1, β.1.1) ∈ H.gradField f
    · obtain ⟨β, hβ⟩ := hex; have hne : cσ ≠ β := fun h ↦ hnot (h ▸ hβ)
      rw [hf.gradientLinearMap_gradField_single_of_mem R hβ] at hpm
      exact not_apply_eq_zero_of_eq_pm_single (by simp [Finsupp.single_eq_of_ne hne]) hpm
    · push Not at hex; rw [IsDiscreteMorse.gradientLinearMap_gradField_single_eq_zero R hex] at hpm
      exact not_apply_eq_zero_of_eq_pm_single rfl hpm
  · intro hmem; obtain ⟨hτH, hσH, hsub, hcard, -⟩ := mem_gradField_iff.mp hmem
    dsimp only at hτH hσH hsub hcard
    have hpos : 0 < τ.card := Finset.card_pos.mpr (H.nonempty_of_mem hτH)
    let n : ℕ := τ.card - 1
    let cτ : H.OrderedCell n := ⟨⟨τ, hτH⟩, show τ.card = n + 1 by omega⟩
    let cσ : H.OrderedCell (n + 1) := ⟨⟨σ, hσH⟩, show σ.card = n + 1 + 1 by omega⟩
    refine ⟨n, cτ, cσ, rfl, rfl, ?_⟩
    rw [hf.gradientLinearMap_gradField_single_of_mem R (α := cτ) (β := cσ) hmem]
    rcases incidence_eq_one_or_neg_one_of_subset R (β := cσ) (α := cτ) hsub with h1 | h1
    · right; rw [h1, neg_one_smul]
    · left; rw [h1, neg_neg, one_smul]
/-- Chain-level predicate expressing that the basis generator of $\sigma$ lies in
$\mathrm{Im}(R(W))$. -/
def InGradientImage (H : FinHypergraph V) (R : Type v) [Ring R]
    (W : Set (Finset V × Finset V)) (σ : Finset V) : Prop :=
  ∃ (n : ℕ) (cσ : H.OrderedCell (n + 1)),
    cσ.1.1 = σ ∧ Finsupp.single cσ (1 : R) ∈ LinearMap.range (H.gradientLinearMap R W n)
theorem inGradientImage_def (H : FinHypergraph V) (R : Type v) [Ring R]
    (W : Set (Finset V × Finset V)) (σ : Finset V) :
    H.InGradientImage R W σ ↔ ∃ (n : ℕ) (cσ : H.OrderedCell (n + 1)),
      cσ.1.1 = σ ∧ Finsupp.single cσ (1 : R) ∈ LinearMap.range (H.gradientLinearMap R W n) :=
  Iff.rfl
/-- Over a nontrivial ring $R$, for a discrete Morse function $f$ on $\mathcal{H}$,
$\sigma \in \mathrm{Im}(R(\mathrm{grad}\,f))$ iff $(\tau, \sigma) \in \mathrm{grad}\,f$ for some
$\tau \in \mathcal{H}$. -/
theorem inGradientImage_gradField_iff {H : FinHypergraph V} (R : Type v) [Ring R] [Nontrivial R]
    {f : Finset V → ℝ} (hf : H.IsDiscreteMorse f) {σ : Finset V} :
    H.InGradientImage R (H.gradField f) σ ↔ ∃ τ ∈ H, (τ, σ) ∈ H.gradField f := by
  rw [inGradientImage_def]; constructor
  · rintro ⟨n, cσ, rfl, x, hx⟩; by_contra hno; push Not at hno
    have hcoord_zero : ∀ y : H.Chain R n, (H.gradientLinearMap R (H.gradField f) n y) cσ = 0 := by
      intro y
      refine Finsupp.induction_linear y (by simp) (fun y₁ y₂ h₁ h₂ ↦ by simp [h₁, h₂]) fun cτ r ↦ ?_
      rw [← mul_one r, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, Finsupp.smul_apply]
      by_cases hex : ∃ β : H.OrderedCell (n + 1), (cτ.1.1, β.1.1) ∈ H.gradField f
      · obtain ⟨β, hβ⟩ := hex; have hne : cσ ≠ β := fun h ↦ hno cτ.1.1 cτ.1.2 (h ▸ hβ)
        rw [hf.gradientLinearMap_gradField_single_of_mem R hβ, Finsupp.smul_apply,
          Finsupp.single_eq_of_ne hne, smul_zero, smul_zero]
      · push Not at hex
        rw [IsDiscreteMorse.gradientLinearMap_gradField_single_eq_zero R hex, Finsupp.coe_zero,
          Pi.zero_apply, smul_zero]
    have h1 := hcoord_zero x; rw [hx, Finsupp.single_eq_same] at h1; exact one_ne_zero h1
  · rintro ⟨τ, -, hmem⟩
    obtain ⟨n, cτ, cσ, -, rfl, hpm⟩ := (mapsCellToPlusMinus_def H R (H.gradField f) τ σ).mp
      ((mapsCellToPlusMinus_gradField_iff R hf).mpr hmem)
    rcases hpm with h1 | h1
    · exact ⟨n, cσ, rfl, Finsupp.single cτ 1, h1⟩
    · exact ⟨n, cσ, rfl, -Finsupp.single cτ 1, by rw [map_neg, h1, neg_neg]⟩
/-- Chain-level predicate expressing $R(W)(\sigma) = 0$ on every cell representation of $\sigma$. -/
def GradientVanishesAt (H : FinHypergraph V) (R : Type v) [Ring R]
    (W : Set (Finset V × Finset V)) (σ : Finset V) : Prop :=
  ∀ (n : ℕ) (cσ : H.OrderedCell n),
    cσ.1.1 = σ → H.gradientLinearMap R W n (Finsupp.single cσ 1) = 0
theorem gradientVanishesAt_def (H : FinHypergraph V) (R : Type v) [Ring R]
    (W : Set (Finset V × Finset V)) (σ : Finset V) :
    H.GradientVanishesAt R W σ ↔ ∀ (n : ℕ) (cσ : H.OrderedCell n),
      cσ.1.1 = σ → H.gradientLinearMap R W n (Finsupp.single cσ 1) = 0 := Iff.rfl
/-- Over a nontrivial ring $R$, for a discrete Morse function $f$ on $\mathcal{H}$,
$R(\mathrm{grad}\,f)(\sigma) = 0$ iff $(\sigma, \eta) \notin \mathrm{grad}\,f$ for all
$\eta \in \mathcal{H}$. -/
theorem gradientVanishesAt_gradField_iff {H : FinHypergraph V} (R : Type v) [Ring R]
    [Nontrivial R] {f : Finset V → ℝ} (hf : H.IsDiscreteMorse f) {σ : Finset V} :
    H.GradientVanishesAt R (H.gradField f) σ ↔ ∀ η ∈ H, (σ, η) ∉ H.gradField f := by
  rw [gradientVanishesAt_def]; constructor
  · intro hvan η _ hmem
    obtain ⟨n, cσ, cη, rfl, -, hpm⟩ := (mapsCellToPlusMinus_def H R (H.gradField f) σ η).mp
      ((mapsCellToPlusMinus_gradField_iff R hf).mpr hmem)
    rw [hvan n cσ rfl] at hpm; exact not_apply_eq_zero_of_eq_pm_single rfl hpm
  · intro hno n cσ hcσ
    exact IsDiscreteMorse.gradientLinearMap_gradField_single_eq_zero R fun β hβ ↦
      hno β.1.1 β.1.2 (hcσ ▸ hβ)
/-- If $f$ agrees on $\mathcal{H}$ with a discrete Morse function $\overline{f}$ on
$\Delta\mathcal{H}$, then $R(\mathrm{grad}\,f) \circ R(\mathrm{grad}\,f) = 0$ in every degree. -/
theorem gradientLinearMap_comp_eq_zero_of_upperComplex_eqOn {H : FinHypergraph V}
    {fBar f : Finset V → ℝ} (hfBar : H.upperComplex.IsDiscreteMorse fBar)
    (hf : ∀ ⦃σ : Finset V⦄, σ ∈ H → f σ = fBar σ) (R : Type v) [Ring R] (n : ℕ) :
    (H.gradientLinearMap R (H.gradField f) (n + 1)).comp
      (H.gradientLinearMap R (H.gradField f) n) = 0 := by
  have hfH : H.IsDiscreteMorse f := isDiscreteMorse_of_upperComplex_eqOn hfBar hf
  refine Finsupp.lhom_ext' fun γ ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply, LinearMap.zero_apply]
  by_cases hex : ∃ α : H.OrderedCell (n + 1), (γ.1.1, α.1.1) ∈ H.gradField f
  · obtain ⟨α, hα⟩ := hex; rw [hfH.gradientLinearMap_gradField_single_of_mem R hα, map_smul]
    have hno : ∀ β : H.OrderedCell (n + 2), (α.1.1, β.1.1) ∉ H.gradField f := fun β hβ ↦ by
      rw [gradField_congr hf, mem_gradField_iff] at hα hβ
      exact not_upperViolations_and_lowerViolations_upperComplex hfBar
        (H.self_le_upperComplex α.1.2) ⟨⟨β.1.1, H.self_le_upperComplex hβ.2.1, hβ.2.2⟩,
          ⟨γ.1.1, H.self_le_upperComplex hα.1, hα.2.2.1, hα.2.2.2.1.symm, hα.2.2.2.2⟩⟩
    rw [IsDiscreteMorse.gradientLinearMap_gradField_single_eq_zero R hno, smul_zero]
  · push Not at hex
    rw [IsDiscreteMorse.gradientLinearMap_gradField_single_eq_zero R hex, map_zero]
/-- For any discrete Morse function $\overline{f}$ on $\Delta\mathcal{H}$,
$R(\mathrm{grad}\,\overline{f}) \circ R(\mathrm{grad}\,\overline{f}) = 0$ on $\mathcal{H}$. -/
theorem gradientLinearMap_comp_eq_zero_of_upperComplex {H : FinHypergraph V} {fBar : Finset V → ℝ}
    (hfBar : H.upperComplex.IsDiscreteMorse fBar) (R : Type v) [Ring R] (n : ℕ) :
    (H.gradientLinearMap R (H.gradField fBar) (n + 1)).comp
      (H.gradientLinearMap R (H.gradField fBar) n) = 0 :=
  gradientLinearMap_comp_eq_zero_of_upperComplex_eqOn hfBar (fun _ _ ↦ rfl) R n
/-- Over a nontrivial ring $R$, for any discrete Morse function $f$ on $\mathcal{H}$,
$M(f, \mathcal{H}) = \{\sigma \in \mathcal{H} \mid \sigma \notin \mathrm{Im}(R(\mathrm{grad}\,f))
\land R(\mathrm{grad}\,f)(\sigma) = 0\}$. -/
theorem criticalSet_eq_not_inGradientImage_and_vanishes {H : FinHypergraph V} {f : Finset V → ℝ}
    (hf : H.IsDiscreteMorse f) (R : Type v) [Ring R] [Nontrivial R] :
    H.criticalSet f = {σ ∈ (H : Set (Finset V)) |
      ¬ H.InGradientImage R (H.gradField f) σ ∧ H.GradientVanishesAt R (H.gradField f) σ} := by
  ext σ
  simp only [mem_criticalSet_iff_forall_notMem_gradField, Set.mem_ofPred_eq, SetLike.mem_coe,
    inGradientImage_gradField_iff R hf, gradientVanishesAt_gradField_iff R hf]
  exact and_congr_right fun _ ↦
    ⟨fun ⟨hnoη, hnoτ⟩ ↦ ⟨fun ⟨τ, _, hτ⟩ ↦ hnoτ τ hτ, fun η _ ↦ hnoη η⟩,
      fun ⟨hnoτ, hnoη⟩ ↦ ⟨fun η hη ↦ hnoη η (mem_gradField_iff.mp hη).2.1 hη,
        fun τ hτ ↦ hnoτ ⟨τ, (mem_gradField_iff.mp hτ).1, hτ⟩⟩⟩
/-- Specialization of `criticalSet_eq_not_inGradientImage_and_vanishes` to $f$ agreeing with
$\overline{f}$ on $\mathcal{H}$. -/
theorem criticalSet_eq_not_inGradientImage_and_vanishes_of_upperComplex_eqOn {H : FinHypergraph V}
    {fBar f : Finset V → ℝ} (hfBar : H.upperComplex.IsDiscreteMorse fBar)
    (hf : ∀ ⦃σ : Finset V⦄, σ ∈ H → f σ = fBar σ) (R : Type v) [Ring R] [Nontrivial R] :
    H.criticalSet f = {σ ∈ (H : Set (Finset V)) |
      ¬ H.InGradientImage R (H.gradField f) σ ∧ H.GradientVanishesAt R (H.gradField f) σ} :=
  criticalSet_eq_not_inGradientImage_and_vanishes (isDiscreteMorse_of_upperComplex_eqOn hfBar hf) R
/-- Specialization of `criticalSet_eq_not_inGradientImage_and_vanishes` to $\overline{f}$ on
$\mathcal{H}$. -/
theorem criticalSet_eq_not_inGradientImage_and_vanishes_of_upperComplex {H : FinHypergraph V}
    {fBar : Finset V → ℝ} (hfBar : H.upperComplex.IsDiscreteMorse fBar) (R : Type v) [Ring R]
    [Nontrivial R] :
    H.criticalSet fBar = {σ ∈ (H : Set (Finset V)) |
      ¬ H.InGradientImage R (H.gradField fBar) σ ∧
        H.GradientVanishesAt R (H.gradField fBar) σ} :=
  criticalSet_eq_not_inGradientImage_and_vanishes (isDiscreteMorse_of_upperComplex hfBar) R
/-- Over a nontrivial ring $R$, for any discrete Morse function $f$ on $\mathcal{H}$ and
$n$-hyperedge $\alpha$ of $\mathcal{H}$, at most one codimension-one $\gamma \in \mathcal{H}$
satisfies $R(\mathrm{grad}\,f)(\gamma) = \pm\alpha$. -/
theorem encard_mapsCellToPlusMinus_le_one {H : FinHypergraph V} {f : Finset V → ℝ}
    (hf : H.IsDiscreteMorse f) (R : Type v) [Ring R] [Nontrivial R] {n : ℕ} {α : Finset V}
    (hα : H.IsNHyperedge n α) :
    ({γ : Finset V |
        γ ∈ H ∧ γ.card + 1 = α.card ∧ H.MapsCellToPlusMinus R (H.gradField f) γ α}).encard ≤ 1 := by
  refine (Set.encard_le_encard fun γ hγ ↦ ?_).trans (hf (isNHyperedge_iff.mp hα).1).2
  obtain ⟨hγH, hcard, hpm⟩ := hγ; have hmem := (mapsCellToPlusMinus_gradField_iff R hf).mp hpm
  rw [mem_gradField_iff] at hmem
  exact mem_lowerViolations_iff.mpr ⟨hγH, hmem.2.2.1, hcard, hmem.2.2.2.2⟩
/-- Explicit-restriction form of `encard_mapsCellToPlusMinus_le_one` for $f$ agreeing with
$\overline{f}$. -/
theorem encard_mapsCellToPlusMinus_le_one_of_upperComplex_eqOn {H : FinHypergraph V}
    {fBar f : Finset V → ℝ} (hfBar : H.upperComplex.IsDiscreteMorse fBar)
    (hf : ∀ ⦃σ : Finset V⦄, σ ∈ H → f σ = fBar σ) (R : Type v) [Ring R] [Nontrivial R] {n : ℕ}
    {α : Finset V} (hα : H.IsNHyperedge n α) :
    ({γ : Finset V |
        γ ∈ H ∧ γ.card + 1 = α.card ∧ H.MapsCellToPlusMinus R (H.gradField f) γ α}).encard ≤ 1 :=
  encard_mapsCellToPlusMinus_le_one (isDiscreteMorse_of_upperComplex_eqOn hfBar hf) R hα
/-- Finite-vertex `Set.ncard` form of `encard_mapsCellToPlusMinus_le_one`. -/
theorem ncard_mapsCellToPlusMinus_le_one [Finite V] {H : FinHypergraph V} {f : Finset V → ℝ}
    (hf : H.IsDiscreteMorse f) (R : Type v) [Ring R] [Nontrivial R] {n : ℕ} {α : Finset V}
    (hα : H.IsNHyperedge n α) :
    ({γ : Finset V |
        γ ∈ H ∧ γ.card + 1 = α.card ∧ H.MapsCellToPlusMinus R (H.gradField f) γ α}).ncard ≤ 1 := by
  cases nonempty_fintype V; have h := encard_mapsCellToPlusMinus_le_one hf R hα
  rwa [← (Set.toFinite _).cast_ncard_eq, Nat.cast_le_one] at h
/-- Bundled-cell form: for any $(n+1)$-cell `cα` of $\mathcal{H}$ and discrete Morse function $f$,
at most one $n$-cell $\gamma$ satisfies $R(\mathrm{grad}\,f)(\gamma) = \pm c_\alpha$. -/
theorem encard_orderedCell_gradientLinearMap_eq_pm_le_one {H : FinHypergraph V} {f : Finset V → ℝ}
    (hf : H.IsDiscreteMorse f) (R : Type v) [Ring R] [Nontrivial R] {n : ℕ}
    (cα : H.OrderedCell (n + 1)) :
    ({γ : H.OrderedCell n |
        H.gradientLinearMap R (H.gradField f) n (Finsupp.single γ 1) = Finsupp.single cα 1 ∨
          H.gradientLinearMap R (H.gradField f) n (Finsupp.single γ 1) =
            -Finsupp.single cα 1}).encard ≤ 1 := by
  rw [Set.encard_le_one_iff_subsingleton]; intro γ₁ hγ₁ γ₂ hγ₂
  have hm₁ := (mapsCellToPlusMinus_gradField_iff R hf).mp ⟨n, γ₁, cα, rfl, rfl, hγ₁⟩
  have hm₂ := (mapsCellToPlusMinus_gradField_iff R hf).mp ⟨n, γ₂, cα, rfl, rfl, hγ₂⟩
  exact OrderedCell.ext
    (congrArg Prod.fst (hf.isDiscreteGradientField_gradField.eq_of_snd_eq hm₁ hm₂ rfl))

/-- Commutativity of both chain restriction-projection squares across $\delta\mathcal{H} \subseteq
\mathcal{H} \subseteq \Delta\mathcal{H}$ for $f$ and $\underline{f}$ agreeing with
$\overline{f}$. -/
theorem gradientLinearMap_lower_middle_upper_comm_eqOn {H : FinHypergraph V}
    {fBar f fLow : Finset V → ℝ} (hfBar : H.upperComplex.IsDiscreteMorse fBar)
    (hf : ∀ ⦃σ : Finset V⦄, σ ∈ H → f σ = fBar σ)
    (hfLow : ∀ ⦃σ : Finset V⦄, σ ∈ H.lowerComplex → fLow σ = fBar σ) (R : Type v) [Ring R]
    (n : ℕ) :
    ((H.lowerComplex : FinHypergraph V).gradientLinearMap R (H.lowerComplex.gradField fLow) n =
      (chainProj H (H.lowerComplex : FinHypergraph V) R (n + 1)).comp
        ((H.gradientLinearMap R (H.gradField f) n).comp (chainIncl H.lowerComplex_le_self R n))) ∧
    (H.gradientLinearMap R (H.gradField f) n =
      (chainProj (H.upperComplex : FinHypergraph V) H R (n + 1)).comp
        (((H.upperComplex : FinHypergraph V).gradientLinearMap R
            (H.upperComplex.gradField fBar) n).comp (chainIncl H.self_le_upperComplex R n))) := by
  have hfH : H.IsDiscreteMorse f := isDiscreteMorse_of_upperComplex_eqOn hfBar hf
  have hfK : (H.upperComplex : FinHypergraph V).IsDiscreteMorse fBar :=
    isDiscreteMorse_toFinHypergraph_iff.mpr hfBar
  have hlow_eq : ∀ ⦃σ : Finset V⦄, σ ∈ (H.lowerComplex : FinHypergraph V) → fLow σ = f σ :=
    fun σ hσ ↦ (hfLow hσ).trans (hf (H.lowerComplex_le_self hσ)).symm
  refine ⟨?_, ?_⟩ <;> rw [← gradField_toFinHypergraph]
  · exact gradientLinearMap_gradField_restrict_eqOn H.lowerComplex_le_self hfH hlow_eq R n
  · exact gradientLinearMap_gradField_restrict_eqOn H.self_le_upperComplex hfK hf R n
/-- Commutativity of both chain restriction-projection squares across $\delta\mathcal{H} \subseteq
\mathcal{H} \subseteq \Delta\mathcal{H}$ for an ambient discrete Morse function $\overline{f}$ on
$\Delta\mathcal{H}$. -/
theorem gradientLinearMap_lower_middle_upper_comm {H : FinHypergraph V} {fBar : Finset V → ℝ}
    (hfBar : H.upperComplex.IsDiscreteMorse fBar) (R : Type v) [Ring R] (n : ℕ) :
    ((H.lowerComplex : FinHypergraph V).gradientLinearMap R (H.lowerComplex.gradField fBar) n =
      (chainProj H (H.lowerComplex : FinHypergraph V) R (n + 1)).comp
        ((H.gradientLinearMap R (H.gradField fBar) n).comp
          (chainIncl H.lowerComplex_le_self R n))) ∧
    (H.gradientLinearMap R (H.gradField fBar) n =
      (chainProj (H.upperComplex : FinHypergraph V) H R (n + 1)).comp
        (((H.upperComplex : FinHypergraph V).gradientLinearMap R
            (H.upperComplex.gradField fBar) n).comp (chainIncl H.self_le_upperComplex R n))) :=
  gradientLinearMap_lower_middle_upper_comm_eqOn hfBar (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) R n

/-- Exact three-case characterization of hyperedges $\sigma \in \mathcal{H}$ belonging to
$M(f, \mathcal{H}) \setminus (M(\overline{f}, \Delta\mathcal{H}) \cap \mathcal{H})$ in terms of the
induced linear map $R(\mathrm{grad}\,\overline{f})$ on $\Delta\mathcal{H}$. -/
theorem mem_criticalSet_diff_upperComplex_iff {H : FinHypergraph V} {fBar f : Finset V → ℝ}
    (hfBar : H.upperComplex.IsDiscreteMorse fBar)
    (hf : ∀ ⦃ρ : Finset V⦄, ρ ∈ H → f ρ = fBar ρ) (R : Type v) [Ring R] [Nontrivial R]
    {σ : Finset V} (hσ : σ ∈ H) :
    σ ∈ H.criticalSet f \ (H.upperComplex.criticalSimplices fBar ∩ (H : Set (Finset V))) ↔
      ((∃ η ∈ (H.upperComplex : Set (Finset V)) \ (H : Set (Finset V)),
          (H.upperComplex : FinHypergraph V).MapsCellToPlusMinus R
            ((H.upperComplex : FinHypergraph V).gradField fBar) σ η) ∧
        ∀ τ ∈ H.upperComplex,
          ¬ (H.upperComplex : FinHypergraph V).MapsCellToPlusMinus R
            ((H.upperComplex : FinHypergraph V).gradField fBar) τ σ) ∨
      ((∃ η ∈ (H.upperComplex : Set (Finset V)) \ (H : Set (Finset V)),
          (H.upperComplex : FinHypergraph V).MapsCellToPlusMinus R
            ((H.upperComplex : FinHypergraph V).gradField fBar) σ η) ∧
        (∃ τ ∈ (H.upperComplex : Set (Finset V)) \ (H : Set (Finset V)),
          (H.upperComplex : FinHypergraph V).MapsCellToPlusMinus R
            ((H.upperComplex : FinHypergraph V).gradField fBar) τ σ)) ∨
      ((H.upperComplex : FinHypergraph V).GradientVanishesAt R
          ((H.upperComplex : FinHypergraph V).gradField fBar) σ ∧
        (∃ τ ∈ (H.upperComplex : Set (Finset V)) \ (H : Set (Finset V)),
          (H.upperComplex : FinHypergraph V).MapsCellToPlusMinus R
            ((H.upperComplex : FinHypergraph V).gradField fBar) τ σ)) := by
  have hfK : (H.upperComplex : FinHypergraph V).IsDiscreteMorse fBar :=
    isDiscreteMorse_toFinHypergraph_iff.mpr hfBar
  have hpair := hfBar.isCodimOnePairing_gradField
  rw [PreAbstractSimplicialComplex.isCodimOnePairing_def] at hpair
  have hσK : σ ∈ H.upperComplex := H.self_le_upperComplex hσ
  simp only [mapsCellToPlusMinus_gradField_iff R hfK, gradientVanishesAt_gradField_iff R hfK]
  simp only [gradField_toFinHypergraph, mem_ofPreComplex]
  rw [criticalSet_congr hf, Set.mem_sdiff, Set.mem_inter_iff, SetLike.mem_coe,
    mem_criticalSet_iff_forall_notMem_gradField,
    PreAbstractSimplicialComplex.mem_criticalSimplices_iff_forall_notMem_gradField]
  constructor
  · rintro ⟨⟨-, hnoH_up, hnoH_low⟩, hnotK⟩
    have hnoH_up' : ∀ η ∈ H, (σ, η) ∉ H.upperComplex.gradField fBar := fun η hη hmem ↦
      hnoH_up η ⟨hσ, hη, (PreAbstractSimplicialComplex.mem_gradField_iff.mp hmem).2.2⟩
    have hnoH_low' : ∀ τ ∈ H, (τ, σ) ∉ H.upperComplex.gradField fBar := fun τ hτ hmem ↦
      hnoH_low τ ⟨hτ, hσ, (PreAbstractSimplicialComplex.mem_gradField_iff.mp hmem).2.2⟩
    by_cases hup : ∃ η, (σ, η) ∈ H.upperComplex.gradField fBar
    · obtain ⟨η, hη⟩ := hup
      have hηdiff : η ∈ (H.upperComplex : Set (Finset V)) \ (H : Set (Finset V)) :=
        ⟨(hpair.1 _ hη).2.1, fun hηH ↦ hnoH_up' η hηH hη⟩
      by_cases hlow : ∃ τ ∈ H.upperComplex, (τ, σ) ∈ H.upperComplex.gradField fBar
      · obtain ⟨τ, hτK, hτ⟩ := hlow
        exact Or.inr (Or.inl ⟨⟨η, hηdiff, hη⟩, ⟨τ, ⟨hτK, fun hτH ↦ hnoH_low' τ hτH hτ⟩, hτ⟩⟩)
      · push Not at hlow; exact Or.inl ⟨⟨η, hηdiff, hη⟩, hlow⟩
    · push Not at hup
      have hlow : ∃ τ, (τ, σ) ∈ H.upperComplex.gradField fBar := by
        by_contra hlow; push Not at hlow; exact hnotK ⟨⟨hσK, hup, hlow⟩, hσ⟩
      obtain ⟨τ, hτ⟩ := hlow
      exact Or.inr (Or.inr ⟨fun η _ ↦ hup η,
        ⟨τ, ⟨(hpair.1 _ hτ).1, fun hτH ↦ hnoH_low' τ hτH hτ⟩, hτ⟩⟩)
  · have hup_imp : (∃ η ∈ (H.upperComplex : Set (Finset V)) \ (H : Set (Finset V)),
        (σ, η) ∈ H.upperComplex.gradField fBar) → ∀ β, (σ, β) ∉ H.gradField fBar := by
      rintro ⟨η, ⟨-, hηnotH⟩, hση⟩ β hσβ
      have hσβK : (σ, β) ∈ H.upperComplex.gradField fBar := by
        rw [← gradField_toFinHypergraph]; exact gradField_mono H.self_le_upperComplex fBar hσβ
      have heq : β = η := congrArg Prod.snd (hpair.2 _ hσβK _ hση (Or.inl rfl))
      exact hηnotH (heq ▸ (mem_gradField_iff.mp hσβ).2.1)
    have hlow_imp : (∃ τ ∈ (H.upperComplex : Set (Finset V)) \ (H : Set (Finset V)),
        (τ, σ) ∈ H.upperComplex.gradField fBar) → ∀ γ, (γ, σ) ∉ H.gradField fBar := by
      rintro ⟨τ, ⟨-, hτnotH⟩, hτσ⟩ γ hγσ
      have hγσK : (γ, σ) ∈ H.upperComplex.gradField fBar := by
        rw [← gradField_toFinHypergraph]; exact gradField_mono H.self_le_upperComplex fBar hγσ
      have heq : γ = τ := congrArg Prod.fst (hpair.2 _ hγσK _ hτσ (Or.inr (Or.inr (Or.inr rfl))))
      exact hτnotH (heq ▸ (mem_gradField_iff.mp hγσ).1)
    rintro (⟨⟨η, hηdiff, hση⟩, hno_low⟩ | ⟨⟨η, hηdiff, hση⟩, hlow⟩ | ⟨hno_up, ⟨τ, hτdiff, hτσ⟩⟩)
    · refine ⟨⟨hσ, hup_imp ⟨η, hηdiff, hση⟩, fun γ hγσ ↦ hno_low γ (H.self_le_upperComplex
        (mem_gradField_iff.mp hγσ).1) ?_⟩, fun ⟨⟨_, hnoη, _⟩, _⟩ ↦ hnoη η hση⟩
      rw [← gradField_toFinHypergraph]; exact gradField_mono H.self_le_upperComplex fBar hγσ
    · exact ⟨⟨hσ, hup_imp ⟨η, hηdiff, hση⟩, hlow_imp hlow⟩, fun ⟨⟨_, hnoη, _⟩, _⟩ ↦ hnoη η hση⟩
    · refine ⟨⟨hσ, fun β hσβ ↦ hno_up β (H.self_le_upperComplex
        (mem_gradField_iff.mp hσβ).2.1) ?_, hlow_imp ⟨τ, hτdiff, hτσ⟩⟩,
        fun ⟨⟨_, _, hnoτ⟩, _⟩ ↦ hnoτ τ hτσ⟩
      rw [← gradField_toFinHypergraph]; exact gradField_mono H.self_le_upperComplex fBar hσβ
/-- If $R(\mathrm{grad}\,\overline{f})$ agrees with $R(\mathrm{grad}\,f)$ along
`chainIncl H.self_le_upperComplex` and vanishes on all simplices of
$\Delta\mathcal{H} \setminus \mathcal{H}$, then
$M(f, \mathcal{H}) = M(\overline{f}, \Delta\mathcal{H}) \cap \mathcal{H}$. -/
theorem criticalSet_eq_upperComplex_inter_of_gradientLinearMap_eq {H : FinHypergraph V}
    {fBar f : Finset V → ℝ} (hfBar : H.upperComplex.IsDiscreteMorse fBar)
    (hf : ∀ ⦃σ : Finset V⦄, σ ∈ H → f σ = fBar σ) (R : Type v) [Ring R] [Nontrivial R]
    (hagree : ∀ n : ℕ,
      ((H.upperComplex : FinHypergraph V).gradientLinearMap R
          ((H.upperComplex : FinHypergraph V).gradField fBar) n).comp
        (chainIncl H.self_le_upperComplex R n) =
      (chainIncl H.self_le_upperComplex R (n + 1)).comp
        (H.gradientLinearMap R (H.gradField f) n))
    (hvanish : ∀ σ ∈ (H.upperComplex : Set (Finset V)) \ (H : Set (Finset V)),
      (H.upperComplex : FinHypergraph V).GradientVanishesAt R
        ((H.upperComplex : FinHypergraph V).gradField fBar) σ) :
    H.criticalSet f = H.upperComplex.criticalSimplices fBar ∩ (H : Set (Finset V)) := by
  have hfK : (H.upperComplex : FinHypergraph V).IsDiscreteMorse fBar :=
    isDiscreteMorse_toFinHypergraph_iff.mpr hfBar
  have hfH : H.IsDiscreteMorse f := isDiscreteMorse_of_upperComplex_eqOn hfBar hf
  refine Set.Subset.antisymm (fun σ hcrit ↦ ?_)
    (upperComplex_criticalSimplices_inter_subset_of_eqOn hf (fun _ _ ↦ rfl)).1
  have hσ : σ ∈ H := criticalSet_subset H f hcrit; by_contra hnot
  have hno_from_outside : ¬ ∃ τ ∈ (H.upperComplex : Set (Finset V)) \ (H : Set (Finset V)),
      (H.upperComplex : FinHypergraph V).MapsCellToPlusMinus R
        ((H.upperComplex : FinHypergraph V).gradField fBar) τ σ := fun ⟨τ, hτdiff, hτσ⟩ ↦
    (gradientVanishesAt_gradField_iff R hfK).mp (hvanish τ hτdiff) σ
      (H.self_le_upperComplex hσ) ((mapsCellToPlusMinus_gradField_iff R hfK).mp hτσ)
  have hno_to_outside : ¬ ∃ η ∈ (H.upperComplex : Set (Finset V)) \ (H : Set (Finset V)),
      (H.upperComplex : FinHypergraph V).MapsCellToPlusMinus R
        ((H.upperComplex : FinHypergraph V).gradField fBar) σ η := by
    rintro ⟨η, -, hση⟩
    obtain ⟨n, cσK, cηK, hcσ, -, hpm⟩ := (mapsCellToPlusMinus_def
      (H.upperComplex : FinHypergraph V) R ((H.upperComplex : FinHypergraph V).gradField fBar)
      σ η).mp hση
    let cσH : H.OrderedCell n := ⟨⟨σ, hσ⟩, hcσ ▸ cσK.2⟩
    have hmap : OrderedCell.mapOfLE H.self_le_upperComplex cσH = cσK := OrderedCell.ext hcσ.symm
    have hcrit_eq := criticalSet_eq_not_inGradientImage_and_vanishes hfH R
    have hvanH : H.GradientVanishesAt R (H.gradField f) σ := (hcrit_eq ▸ hcrit).2.2
    have hzeroK : (H.upperComplex : FinHypergraph V).gradientLinearMap R
        ((H.upperComplex : FinHypergraph V).gradField fBar) n (Finsupp.single cσK 1) = 0 := by
      rw [← hmap, ← chainIncl_single H.self_le_upperComplex R n cσH 1, ← LinearMap.comp_apply,
        hagree n, LinearMap.comp_apply, hvanH n cσH rfl, map_zero]
    rw [hzeroK] at hpm; exact not_apply_eq_zero_of_eq_pm_single rfl hpm
  rcases (mem_criticalSet_diff_upperComplex_iff hfBar hf R hσ).mp ⟨hcrit, hnot⟩ with
    ⟨hup, -⟩ | ⟨hup, -⟩ | ⟨-, hlow⟩ <;>
    [exact hno_to_outside hup; exact hno_to_outside hup; exact hno_from_outside hlow]

end CriticalHyperedgeCharacterization
section ConditionCCriticalComparison
variable {V : Type u}

/-- Whenever $\overline{f}$ on $\Delta\mathcal{H}$ has the same gradient field on $\mathcal{H}$ as
$g$ and `H.upperComplex.gradField fBar` has no pairs outside $\mathcal{H}$, any $f$ agreeing with
$\overline{f}$ on $\mathcal{H}$ satisfies
$M(g, \mathcal{H}) = M(f, \mathcal{H}) = M(\overline{f}, \Delta\mathcal{H}) \cap \mathcal{H}$. -/
theorem SatisfiesConditionC.criticalSet_eq_of_upperComplex_morse {H : FinHypergraph V}
    {g fBar f : Finset V → ℝ} (hgrad : H.gradField fBar = H.gradField g)
    (hsupp : ∀ p ∈ H.upperComplex.gradField fBar, p.1 ∈ H ∧ p.2 ∈ H)
    (hf : ∀ ⦃σ : Finset V⦄, σ ∈ H → f σ = fBar σ) :
    H.criticalSet g = H.criticalSet f ∧
      H.criticalSet f = H.upperComplex.criticalSimplices fBar ∩ (H : Set (Finset V)) := by
  have hcf : H.criticalSet f = H.criticalSet fBar := criticalSet_congr hf
  refine ⟨(criticalSet_eq_of_gradField_eq hgrad.symm).trans hcf.symm, ?_⟩; rw [hcf]
  refine Set.Subset.antisymm (fun α hcrit ↦ ?_)
    (upperComplex_criticalSimplices_inter_subset H fBar).1
  obtain ⟨hαH, hno_up, hno_low⟩ := mem_criticalSet_iff_forall_notMem_gradField.mp hcrit
  have heq := upperComplex_gradField_eq_gradField_of_forall_mem hsupp
  exact ⟨PreAbstractSimplicialComplex.mem_criticalSimplices_iff_forall_notMem_gradField.mpr
    ⟨H.self_le_upperComplex hαH, heq ▸ hno_up, heq ▸ hno_low⟩, hαH⟩
/-- Under Condition (C) when $\Delta\mathcal{H}$ has finitely many faces, any discrete Morse
function $g$ on $\mathcal{H}$ admits a discrete Morse function $\overline{f}$ on $\Delta\mathcal{H}$
realizing $\mathrm{grad}\,g$ with $M(g, \mathcal{H}) = M(\overline{f}, \mathcal{H}) =
M(\overline{f}, \Delta\mathcal{H}) \cap \mathcal{H}$. -/
theorem SatisfiesConditionC.exists_upperComplex_morse_criticalSet_eq_of_finite
    {H : FinHypergraph V} (hC : H.SatisfiesConditionC) (hfin : H.upperComplex.faces.Finite)
    {g : Finset V → ℝ} (hg : H.IsDiscreteMorse g) :
    ∃ fBar : Finset V → ℝ, H.upperComplex.IsDiscreteMorse fBar ∧ H.gradField fBar = H.gradField g ∧
      (∀ p ∈ H.upperComplex.gradField fBar, p.1 ∈ H ∧ p.2 ∈ H) ∧
      H.criticalSet g = H.criticalSet fBar ∧
      H.criticalSet fBar = H.upperComplex.criticalSimplices fBar ∩ (H : Set (Finset V)) := by
  obtain ⟨fBar, hfBar, hgrad, hsupp⟩ :=
    hC.exists_upperComplex_morse_same_gradField_of_finite hfin hg
  obtain ⟨hc1, hc2⟩ :=
    SatisfiesConditionC.criticalSet_eq_of_upperComplex_morse hgrad hsupp (fun _ _ ↦ rfl)
  exact ⟨fBar, hfBar, hgrad, hsupp, hc1, hc2⟩
/-- Over finite `V`, under Condition (C), any discrete Morse function $g$ on $\mathcal{H}$ admits a
discrete Morse function $\overline{f}$ on $\Delta\mathcal{H}$ realizing $\mathrm{grad}\,g$ with
$M(g, \mathcal{H}) = M(\overline{f}, \mathcal{H}) =
M(\overline{f}, \Delta\mathcal{H}) \cap \mathcal{H}$. -/
theorem SatisfiesConditionC.exists_upperComplex_morse_criticalSet_eq [Finite V]
    {H : FinHypergraph V} (hC : H.SatisfiesConditionC) {g : Finset V → ℝ}
    (hg : H.IsDiscreteMorse g) :
    ∃ fBar : Finset V → ℝ, H.upperComplex.IsDiscreteMorse fBar ∧ H.gradField fBar = H.gradField g ∧
      (∀ p ∈ H.upperComplex.gradField fBar, p.1 ∈ H ∧ p.2 ∈ H) ∧
      H.criticalSet g = H.criticalSet fBar ∧
      H.criticalSet fBar = H.upperComplex.criticalSimplices fBar ∩ (H : Set (Finset V)) := by
  cases nonempty_fintype V
  exact hC.exists_upperComplex_morse_criticalSet_eq_of_finite (Set.toFinite _) hg

end ConditionCCriticalComparison
section IntendedDomainWitness

/-- Non-simplicial hypergraph on `Fin 4` of all subsets of cardinality at least $2$ ($6$ edges, $4$
triangles, $1$ tetrahedron, and no vertices). -/
def higherSkeletonFin4 : FinHypergraph (Fin 4) where
  edges := {σ : Finset (Fin 4) | 2 ≤ σ.card}
  nonempty_of_mem _ hσ := Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_two hσ)
theorem higherSkeletonFin4_def : higherSkeletonFin4 =
    ⟨{σ : Finset (Fin 4) | 2 ≤ σ.card},
      fun _ hσ ↦ Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_two hσ)⟩ := rfl
@[simp, grind =] theorem mem_higherSkeletonFin4_iff {σ : Finset (Fin 4)} :
    σ ∈ higherSkeletonFin4 ↔ 2 ≤ σ.card := Iff.rfl
/-- `higherSkeletonFin4` is not a simplicial complex, with strict inclusions
$\delta\mathcal{H} = \bot < \mathcal{H} < \top = \Delta\mathcal{H}$. -/
theorem not_isSimplicialComplex_higherSkeletonFin4 :
    ¬ higherSkeletonFin4.IsSimplicialComplex ∧
    (higherSkeletonFin4.lowerComplex : FinHypergraph (Fin 4)) = ⊥ ∧
    (⊥ : FinHypergraph (Fin 4)) < higherSkeletonFin4 ∧
    higherSkeletonFin4 < (⊤ : FinHypergraph (Fin 4)) ∧
    (higherSkeletonFin4.upperComplex : FinHypergraph (Fin 4)) = ⊤ := by
  refine ⟨fun hsimp ↦ ?_, le_antisymm (fun σ hσ ↦ ?_) bot_le, lt_of_le_of_ne bot_le fun h ↦ ?_,
    lt_of_le_of_ne le_top fun h ↦ ?_, le_antisymm le_top fun τ hτ ↦ ?_⟩
  · have h0 : ({0} : Finset (Fin 4)) ∈ higherSkeletonFin4 := isSimplicialComplex_iff.mp hsimp
      (σ := {0, 1}) (mem_higherSkeletonFin4_iff.mpr (by decide)) (by decide) (by decide)
    rw [mem_higherSkeletonFin4_iff] at h0; exact absurd h0 (by decide)
  · obtain ⟨v, hv⟩ := (higherSkeletonFin4.lowerComplex.isRelLowerSet_faces hσ).1
    have hv_mem : ({v} : Finset (Fin 4)) ∈ higherSkeletonFin4 :=
      higherSkeletonFin4.lowerComplex_le_self ((higherSkeletonFin4.lowerComplex.isRelLowerSet_faces
        hσ).2 (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v))
    rw [mem_higherSkeletonFin4_iff, Finset.card_singleton] at hv_mem; omega
  · have h01 : ({0, 1} : Finset (Fin 4)) ∈ higherSkeletonFin4 :=
      mem_higherSkeletonFin4_iff.mpr (by decide)
    rw [← h] at h01; exact notMem_bot _ h01
  · have h0 : ({0} : Finset (Fin 4)) ∈ (⊤ : FinHypergraph (Fin 4)) :=
      mem_top_iff.mpr (Finset.singleton_nonempty 0)
    rw [← h, mem_higherSkeletonFin4_iff] at h0; exact absurd h0 (by decide)
  · rw [mem_ofPreComplex, mem_upperComplex_iff]
    exact ⟨Finset.univ, mem_higherSkeletonFin4_iff.mpr (by decide),
      mem_simplexComplex_iff.mpr ⟨hτ, Finset.subset_univ τ⟩⟩
/-- `higherSkeletonFin4` satisfies Condition (C) non-vacuously, containing the $3$-step chain
$\{0, 1\} \subseteq \{0, 1, 2\} \subseteq \{0, 1, 2, 3\}$. -/
theorem satisfiesConditionC_higherSkeletonFin4 :
    higherSkeletonFin4.SatisfiesConditionC ∧ ∃ β α γ : Finset (Fin 4),
      higherSkeletonFin4.IsNHyperedge 3 β ∧ higherSkeletonFin4.IsNHyperedge 2 α ∧
      higherSkeletonFin4.IsNHyperedge 1 γ ∧ γ ⊆ α ∧ α ⊆ β := by
  refine ⟨satisfiesConditionC_iff.mpr fun β α γ _ _ hγ hγα hαβ hγc _ ↦ ?_,
    ⟨{0, 1, 2, 3}, {0, 1, 2}, {0, 1}, by
      simp only [isNHyperedge_iff, mem_higherSkeletonFin4_iff]; decide⟩⟩
  have hsdiff : 0 < (β \ α).card := by rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hαβ]; omega
  obtain ⟨y, hy⟩ := Finset.card_pos.mp hsdiff; obtain ⟨hyβ, hyα⟩ := Finset.mem_sdiff.mp hy
  have hcard_ins : (insert y γ).card = α.card := by
    rw [Finset.card_insert_of_notMem fun h ↦ hyα (hγα h), hγc]
  rw [mem_higherSkeletonFin4_iff] at hγ
  exact ⟨insert y γ, mem_higherSkeletonFin4_iff.mpr (by omega),
    fun h ↦ hyα (h ▸ Finset.mem_insert_self y γ), Finset.subset_insert y γ,
    Finset.insert_subset_iff.mpr ⟨hyβ, hγα.trans hαβ⟩, hcard_ins⟩

/-- Discrete Morse function on `higherSkeletonFin4` pairing $\{0, 1\}$ with $\{0, 1, 2\}$. -/
def higherSkeletonMorseFun (σ : Finset (Fin 4)) : ℝ :=
  if σ = {0, 1} then 3 else if σ.card = 2 then 2
  else if σ = {0, 1, 2} then 3 else if σ.card = 3 then 4 else 5
theorem higherSkeletonMorseFun_def (σ : Finset (Fin 4)) :
    higherSkeletonMorseFun σ = if σ = {0, 1} then 3 else if σ.card = 2 then 2
      else if σ = {0, 1, 2} then 3 else if σ.card = 3 then 4 else 5 := rfl
@[simp, grind =] theorem higherSkeletonMorseFun_apply (σ : Finset (Fin 4)) :
    higherSkeletonMorseFun σ = if σ = {0, 1} then 3 else if σ.card = 2 then 2
      else if σ = {0, 1, 2} then 3 else if σ.card = 3 then 4 else 5 := rfl
/-- On `higherSkeletonFin4`, `gradField higherSkeletonMorseFun` is
$\{(\{0, 1\}, \{0, 1, 2\})\}$. -/
theorem gradField_higherSkeletonFin4 :
    higherSkeletonFin4.gradField higherSkeletonMorseFun = {({0, 1}, {0, 1, 2})} := by
  ext ⟨α, β⟩
  simp only [mem_gradField_iff, mem_higherSkeletonFin4_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  have hc01 : ({0, 1} : Finset (Fin 4)).card = 2 := by decide
  have hc012 : ({0, 1, 2} : Finset (Fin 4)).card = 3 := by decide
  constructor
  · rintro ⟨hα2, -, -, hβc, hle⟩
    have hβle4 : β.card ≤ 4 := (Finset.card_le_univ β).trans_eq (by decide)
    rcases (by omega : α.card = 2 ∨ α.card = 3) with hα2' | hα3'
    · by_cases hα01 : α = {0, 1}
      · refine ⟨hα01, ?_⟩; by_contra hβne012
        rw [higherSkeletonMorseFun_apply β, ite_eq_right (by rintro rfl; omega),
          ite_eq_right (by omega), ite_eq_right hβne012, ite_eq_left (by omega), hα01,
          higherSkeletonMorseFun_apply {0, 1}, ite_eq_left rfl] at hle; norm_num at hle
      · rw [higherSkeletonMorseFun_apply β, ite_eq_right (by rintro rfl; omega),
          ite_eq_right (by omega), higherSkeletonMorseFun_apply α,
          ite_eq_right hα01, ite_eq_left hα2'] at hle; split_ifs at hle <;> norm_num at hle
    · rw [higherSkeletonMorseFun_apply β, ite_eq_right (by rintro rfl; omega),
        ite_eq_right (by omega), ite_eq_right (by rintro rfl; omega), ite_eq_right (by omega),
        higherSkeletonMorseFun_apply α, ite_eq_right (by rintro rfl; omega),
        ite_eq_right (by omega), ite_eq_left hα3'] at hle; split_ifs at hle <;> norm_num at hle
  · rintro ⟨rfl, rfl⟩; refine ⟨by decide, by decide, by decide, by decide, ?_⟩
    rw [higherSkeletonMorseFun_apply {0, 1, 2}, ite_eq_right (by decide), ite_eq_right (by decide),
      ite_eq_left rfl, higherSkeletonMorseFun_apply {0, 1}, ite_eq_left rfl]
/-- `higherSkeletonMorseFun` is a discrete Morse function on `higherSkeletonFin4` with nonempty
gradient field. -/
theorem isDiscreteMorse_higherSkeletonFin4 :
    higherSkeletonFin4.IsDiscreteMorse higherSkeletonMorseFun ∧
    (higherSkeletonFin4.gradField higherSkeletonMorseFun).Nonempty := by
  refine ⟨isDiscreteMorse_iff_subsingleton.mpr fun α hα ↦ ⟨fun β₁ hβ₁ β₂ hβ₂ ↦ ?_,
      fun γ₁ hγ₁ γ₂ hγ₂ ↦ ?_⟩,
    ⟨({0, 1}, {0, 1, 2}), by rw [gradField_higherSkeletonFin4]; exact Set.mem_singleton _⟩⟩
  · have hp₁ : (α, β₁) ∈ higherSkeletonFin4.gradField higherSkeletonMorseFun := ⟨hα, hβ₁.1, hβ₁.2⟩
    have hp₂ : (α, β₂) ∈ higherSkeletonFin4.gradField higherSkeletonMorseFun := ⟨hα, hβ₂.1, hβ₂.2⟩
    rw [gradField_higherSkeletonFin4, Set.mem_singleton_iff] at hp₁ hp₂
    exact (congrArg Prod.snd hp₁).trans (congrArg Prod.snd hp₂).symm
  · have hp₁ : (γ₁, α) ∈ higherSkeletonFin4.gradField higherSkeletonMorseFun :=
      ⟨hγ₁.1, hα, hγ₁.2.1, hγ₁.2.2.1.symm, hγ₁.2.2.2⟩
    have hp₂ : (γ₂, α) ∈ higherSkeletonFin4.gradField higherSkeletonMorseFun :=
      ⟨hγ₂.1, hα, hγ₂.2.1, hγ₂.2.2.1.symm, hγ₂.2.2.2⟩
    rw [gradField_higherSkeletonFin4, Set.mem_singleton_iff] at hp₁ hp₂
    exact (congrArg Prod.fst hp₁).trans (congrArg Prod.fst hp₂).symm
/-- Joint non-vacuity witness on `Fin 4`: `higherSkeletonFin4` is a genuine non-simplicial
hypergraph satisfying Condition (C) with $3$-step hyperedge chains and a discrete Morse function
having a nonempty gradient field, simultaneously instantiating the associated-complex Morse
realization and critical-set equality theorems. -/
theorem higherSkeletonFin4_joint_witness :
    ¬ higherSkeletonFin4.IsSimplicialComplex ∧ higherSkeletonFin4.SatisfiesConditionC ∧
    (∃ β α γ : Finset (Fin 4),
      higherSkeletonFin4.IsNHyperedge 3 β ∧ higherSkeletonFin4.IsNHyperedge 2 α ∧
      higherSkeletonFin4.IsNHyperedge 1 γ ∧ γ ⊆ α ∧ α ⊆ β) ∧
    higherSkeletonFin4.IsDiscreteMorse higherSkeletonMorseFun ∧
    (higherSkeletonFin4.gradField higherSkeletonMorseFun).Nonempty ∧
    ∃ fBar : Finset (Fin 4) → ℝ, higherSkeletonFin4.upperComplex.IsDiscreteMorse fBar ∧
      higherSkeletonFin4.gradField fBar =
        higherSkeletonFin4.gradField higherSkeletonMorseFun ∧
      (∀ p ∈ higherSkeletonFin4.upperComplex.gradField fBar,
        p.1 ∈ higherSkeletonFin4 ∧ p.2 ∈ higherSkeletonFin4) ∧
      higherSkeletonFin4.criticalSet higherSkeletonMorseFun =
        higherSkeletonFin4.criticalSet fBar ∧
      higherSkeletonFin4.criticalSet fBar =
        higherSkeletonFin4.upperComplex.criticalSimplices fBar ∩
          (higherSkeletonFin4 : Set (Finset (Fin 4))) :=
  ⟨not_isSimplicialComplex_higherSkeletonFin4.1, satisfiesConditionC_higherSkeletonFin4.1,
    satisfiesConditionC_higherSkeletonFin4.2, isDiscreteMorse_higherSkeletonFin4.1,
    isDiscreteMorse_higherSkeletonFin4.2,
    satisfiesConditionC_higherSkeletonFin4.1.exists_upperComplex_morse_criticalSet_eq
      isDiscreteMorse_higherSkeletonFin4.1⟩

end IntendedDomainWitness

end FinHypergraph

end Papers.arxiv_2108_02384

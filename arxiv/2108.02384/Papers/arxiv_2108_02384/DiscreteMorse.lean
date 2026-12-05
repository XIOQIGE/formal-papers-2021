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

public import PaperLib.AlgebraicTopology.SimplicialComplex.DiscreteMorseFunction
public import Papers.arxiv_2108_02384.HypergraphComplexes

/-!
# Discrete Morse Functions on Hypergraphs and Critical Hyperedges

This module formalizes Section 3 of Ren, Wang, Wu, and Wu (`arXiv:2108.02384v1`): discrete Morse
functions on hypergraphs (`FinHypergraph V`), restriction stability along hypergraph inclusions and
between $\delta\mathcal{H} \subseteq \mathcal{H} \subseteq \Delta\mathcal{H}$, critical hyperedges
$M(f, \mathcal{H})$, obstructions to extending a discrete Morse function from $\mathcal{H}$ to
$\Delta\mathcal{H}$, Condition (C), and concrete counterexample hypergraphs on `Fin 3`.

## Main declarations

- **Discrete Morse functions**: `FinHypergraph.upperViolations`, `FinHypergraph.lowerViolations`,
  `FinHypergraph.IsDiscreteMorse`, `FinHypergraph.isDiscreteMorse_toFinHypergraph_iff`,
  `FinHypergraph.IsDiscreteMorse.mono`, `FinHypergraph.isDiscreteMorse_of_upperComplex`,
  `FinHypergraph.IsDiscreteMorse.lowerComplex`, `FinHypergraph.exists_compatible_discreteMorse`.
- **Critical hyperedges**: `FinHypergraph.IsCritical`, `FinHypergraph.criticalSet`,
  `FinHypergraph.notMem_criticalSet_iff_of_mem`, `FinHypergraph.criticalSet_inter_subset`,
  `FinHypergraph.upperComplex_criticalSimplices_inter_subset`.
- **Extensions, Condition (C), and examples**:
  `FinHypergraph.not_exists_upperComplex_extension_of_upper_and_lower`,
  `FinHypergraph.example315Hypergraph`, `FinHypergraph.SatisfiesConditionC`,
  `FinHypergraph.SatisfiesConditionC.not_upperViolations_and_lowerViolations_nonempty`,
  `FinHypergraph.example317Hypergraph`, `FinHypergraph.example317RepairedHypergraph`,
  `FinHypergraph.not_exists_upperComplex_extension_example317`.

## Source correspondence

Coverage of Section 3 (`lines 963–1279`) of `main.tex`
(`arXiv:2108.02384v1`):
- Discrete Morse functions (`lines 975–1041`, `\label{def1}`, `\label{lem1}`, `\label{pr1}`,
  `\label{cor1}`): `FinHypergraph.upperViolations`, `FinHypergraph.lowerViolations`,
  `FinHypergraph.IsDiscreteMorse`, `FinHypergraph.isDiscreteMorse_toFinHypergraph_iff`,
  `FinHypergraph.IsDiscreteMorse.mono`, `FinHypergraph.IsDiscreteMorse.restrict_eqOn`,
  `FinHypergraph.isDiscreteMorse_of_upperComplex`,
  `FinHypergraph.isDiscreteMorse_of_upperComplex_eqOn`,
  `FinHypergraph.IsDiscreteMorse.lowerComplex`, `FinHypergraph.IsDiscreteMorse.lowerComplex_eqOn`,
  `FinHypergraph.exists_compatible_discreteMorse`.
- Critical hyperedges (`lines 1056–1142`, `\label{def2}`, `\label{def222}`, `\label{le-ab}`,
  `\label{lem2}`, `\label{pr-1.88}`): `FinHypergraph.IsCritical`, `FinHypergraph.criticalSet`,
  `FinHypergraph.notMem_criticalSet_iff_of_mem`,
  `FinHypergraph.notMem_criticalSet_of_upper_or_lower`,
  `FinHypergraph.criticalSet_inter_subset`, `FinHypergraph.criticalSet_inter_subset_of_eqOn`,
  `FinHypergraph.upperComplex_criticalSimplices_inter_subset`,
  `FinHypergraph.upperComplex_criticalSimplices_inter_subset_of_eqOn`.
- Extensions, Condition (C), and examples (`lines 1147–1270`, `\label{le-rev999}`,
  `\label{le-rev731}`, `\label{pr-rev012}`, `\label{ex-2.a}`, `\label{le-2.a}`, `\label{ex-a.a}`,
  `line 1252`):
  `FinHypergraph.IsSimplicialComplex.not_upperViolations_and_lowerViolations_nonempty`,
  `FinHypergraph.not_upperViolations_and_lowerViolations_upperComplex`,
  `FinHypergraph.not_exists_upperComplex_extension_of_upper_and_lower`,
  `FinHypergraph.example315Hypergraph`, `FinHypergraph.example315Fun`,
  `FinHypergraph.isDiscreteMorse_example315`, `FinHypergraph.notMem_criticalSet_example315`,
  `FinHypergraph.upper_and_lower_nonempty_example315`,
  `FinHypergraph.not_exists_upperComplex_extension_example315`,
  `FinHypergraph.SatisfiesConditionC`, `FinHypergraph.satisfiesConditionC_iff`,
  `FinHypergraph.SatisfiesConditionC.not_upperViolations_and_lowerViolations_nonempty`,
  `FinHypergraph.example317Hypergraph`, `FinHypergraph.example317Fun`,
  `FinHypergraph.isDiscreteMorse_example317`, `FinHypergraph.criticalSet_example317`,
  `FinHypergraph.forall_not_upper_and_lower_example317`,
  `FinHypergraph.satisfiesConditionC_example317`, `FinHypergraph.example317RepairedHypergraph`,
  `FinHypergraph.not_satisfiesConditionC_example317Repaired`,
  `FinHypergraph.isDiscreteMorse_example317Repaired_cardMorseFun`,
  `FinHypergraph.forall_not_upper_and_lower_example317Repaired`,
  `FinHypergraph.not_exists_upperComplex_extension_example317`.

## Formalization Notes

In `arXiv:2108.02384v1` (`\label{ex-a.a}`, `main.tex` line 1248),
$\mathcal{H} = \{\{v_0\}, \{v_1\}, \{v_2\}, \{v_0, v_1, v_2\}\}$ is stated not to satisfy
Condition (C); having no $1$-hyperedge, it satisfies Condition (C) vacuously
(`FinHypergraph.satisfiesConditionC_example317`). Adjoining $\{v_0, v_1\}$ yields
`FinHypergraph.example317RepairedHypergraph`, which fails Condition (C) while admitting the
cardinality discrete Morse function with no simultaneous upper and lower violations
(`FinHypergraph.not_satisfiesConditionC_example317Repaired`,
`FinHypergraph.forall_not_upper_and_lower_example317Repaired`). The non-extension proposition
(`main.tex` line 1252) holds verbatim
(`FinHypergraph.not_exists_upperComplex_extension_example317`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2108_02384

universe u

namespace FinHypergraph

section DiscreteMorseFunctions
variable {V : Type u}

/-- Codimension-one coface hyperedges $\beta \in \mathcal{H}$ of $\alpha$ (`\alpha \subseteq \beta`,
`\lvert\beta\rvert = \lvert\alpha\rvert + 1`) satisfying $f(\beta) \le f(\alpha)$. -/
def upperViolations (H : FinHypergraph V) (f : Finset V → ℝ) (α : Finset V) : Set (Finset V) :=
  {β | β ∈ H ∧ α ⊆ β ∧ β.card = α.card + 1 ∧ f β ≤ f α}
theorem upperViolations_def (H : FinHypergraph V) (f : Finset V → ℝ) (α : Finset V) :
    H.upperViolations f α = {β | β ∈ H ∧ α ⊆ β ∧ β.card = α.card + 1 ∧ f β ≤ f α} := rfl
@[simp, grind =] theorem mem_upperViolations_iff {H : FinHypergraph V} {f : Finset V → ℝ}
    {α β : Finset V} :
    β ∈ H.upperViolations f α ↔ β ∈ H ∧ α ⊆ β ∧ β.card = α.card + 1 ∧ f β ≤ f α := Iff.rfl
@[simp] theorem upperViolations_toFinHypergraph (K : PreAbstractSimplicialComplex V)
    (f : Finset V → ℝ) (α : Finset V) :
    (K : FinHypergraph V).upperViolations f α = K.upperViolations f α := by
  ext β; simp only [mem_upperViolations_iff, mem_ofPreComplex,
    PreAbstractSimplicialComplex.mem_upperViolations_iff]
/-- Monotonicity of `upperViolations` in the ambient hypergraph. -/
theorem upperViolations_mono {H' H : FinHypergraph V} (h : H' ≤ H) (f : Finset V → ℝ)
    (α : Finset V) : H'.upperViolations f α ⊆ H.upperViolations f α := fun _ hβ ↦ ⟨h hβ.1, hβ.2⟩
/-- Congruence of `upperViolations` at $\alpha \in \mathcal{H}$ under equality on $\mathcal{H}$. -/
theorem upperViolations_congr {H : FinHypergraph V} {f g : Finset V → ℝ} {α : Finset V}
    (hα : α ∈ H) (hfg : ∀ ⦃σ : Finset V⦄, σ ∈ H → f σ = g σ) :
    H.upperViolations f α = H.upperViolations g α := by
  ext β; simp only [mem_upperViolations_iff]
  exact and_congr_right fun hβ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ by
    rw [hfg hβ, hfg hα]

/-- Codimension-one sub-hyperedges $\gamma \in \mathcal{H}$ of $\alpha$ (`\gamma \subseteq \alpha`,
`\lvert\gamma\rvert + 1 = \lvert\alpha\rvert`) satisfying $f(\alpha) \le f(\gamma)$. -/
def lowerViolations (H : FinHypergraph V) (f : Finset V → ℝ) (α : Finset V) : Set (Finset V) :=
  {γ | γ ∈ H ∧ γ ⊆ α ∧ γ.card + 1 = α.card ∧ f α ≤ f γ}
theorem lowerViolations_def (H : FinHypergraph V) (f : Finset V → ℝ) (α : Finset V) :
    H.lowerViolations f α = {γ | γ ∈ H ∧ γ ⊆ α ∧ γ.card + 1 = α.card ∧ f α ≤ f γ} := rfl
@[simp, grind =] theorem mem_lowerViolations_iff {H : FinHypergraph V} {f : Finset V → ℝ}
    {α γ : Finset V} :
    γ ∈ H.lowerViolations f α ↔ γ ∈ H ∧ γ ⊆ α ∧ γ.card + 1 = α.card ∧ f α ≤ f γ := Iff.rfl
@[simp] theorem lowerViolations_toFinHypergraph (K : PreAbstractSimplicialComplex V)
    (f : Finset V → ℝ) (α : Finset V) :
    (K : FinHypergraph V).lowerViolations f α = K.lowerViolations f α := by
  ext γ; simp only [mem_lowerViolations_iff, mem_ofPreComplex,
    PreAbstractSimplicialComplex.mem_lowerViolations_iff]
/-- Monotonicity of `lowerViolations` in the ambient hypergraph. -/
theorem lowerViolations_mono {H' H : FinHypergraph V} (h : H' ≤ H) (f : Finset V → ℝ)
    (α : Finset V) : H'.lowerViolations f α ⊆ H.lowerViolations f α := fun _ hγ ↦ ⟨h hγ.1, hγ.2⟩
/-- Congruence of `lowerViolations` at $\alpha \in \mathcal{H}$ under equality on $\mathcal{H}$. -/
theorem lowerViolations_congr {H : FinHypergraph V} {f g : Finset V → ℝ} {α : Finset V}
    (hα : α ∈ H) (hfg : ∀ ⦃σ : Finset V⦄, σ ∈ H → f σ = g σ) :
    H.lowerViolations f α = H.lowerViolations g α := by
  ext γ; simp only [mem_lowerViolations_iff]
  exact and_congr_right fun hγ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ by
    rw [hfg hα, hfg hγ]

/-- $f$ is a *discrete Morse function* on $\mathcal{H}$ if at every $\alpha \in \mathcal{H}$, both
`H.upperViolations f α` and `H.lowerViolations f α` have extended cardinality at most $1$. -/
def IsDiscreteMorse (H : FinHypergraph V) (f : Finset V → ℝ) : Prop :=
  ∀ ⦃α : Finset V⦄, α ∈ H →
    (H.upperViolations f α).encard ≤ 1 ∧ (H.lowerViolations f α).encard ≤ 1
theorem isDiscreteMorse_def (H : FinHypergraph V) (f : Finset V → ℝ) :
    H.IsDiscreteMorse f ↔ ∀ ⦃α : Finset V⦄, α ∈ H →
      (H.upperViolations f α).encard ≤ 1 ∧ (H.lowerViolations f α).encard ≤ 1 := Iff.rfl
/-- Subsingleton characterization of `FinHypergraph.IsDiscreteMorse`. -/
theorem isDiscreteMorse_iff_subsingleton {H : FinHypergraph V} {f : Finset V → ℝ} :
    H.IsDiscreteMorse f ↔ ∀ ⦃α : Finset V⦄, α ∈ H →
      (H.upperViolations f α).Subsingleton ∧ (H.lowerViolations f α).Subsingleton := by
  simp only [isDiscreteMorse_def, Set.encard_le_one_iff_subsingleton]
/-- On finite `V`, `IsDiscreteMorse` is equivalent to `Set.ncard ≤ 1` violation bounds. -/
theorem isDiscreteMorse_iff_ncard [Finite V] {H : FinHypergraph V} {f : Finset V → ℝ} :
    H.IsDiscreteMorse f ↔ ∀ ⦃α : Finset V⦄, α ∈ H →
      (H.upperViolations f α).ncard ≤ 1 ∧ (H.lowerViolations f α).ncard ≤ 1 := by
  cases nonempty_fintype V; refine forall₂_congr fun α _ ↦ ?_
  rw [← (Set.toFinite (H.upperViolations f α)).cast_ncard_eq,
    ← (Set.toFinite (H.lowerViolations f α)).cast_ncard_eq]
  norm_cast
@[simp] theorem isDiscreteMorse_toFinHypergraph_iff {K : PreAbstractSimplicialComplex V}
    {f : Finset V → ℝ} : (K : FinHypergraph V).IsDiscreteMorse f ↔ K.IsDiscreteMorse f := by
  simp only [isDiscreteMorse_def, PreAbstractSimplicialComplex.isDiscreteMorse_def,
    mem_ofPreComplex, upperViolations_toFinHypergraph, lowerViolations_toFinHypergraph]
/-- Congruence of `IsDiscreteMorse` for functions agreeing on all hyperedges of $\mathcal{H}$. -/
theorem IsDiscreteMorse.congr {H : FinHypergraph V} {f g : Finset V → ℝ}
    (hf : H.IsDiscreteMorse f) (hfg : ∀ ⦃σ : Finset V⦄, σ ∈ H → f σ = g σ) :
    H.IsDiscreteMorse g := fun α hα ↦ by
  rw [← upperViolations_congr hα hfg, ← lowerViolations_congr hα hfg]; exact hf hα

@[simp] theorem upperViolations_cardMorseFun (H : FinHypergraph V) (α : Finset V) :
    H.upperViolations (PreAbstractSimplicialComplex.cardMorseFun V) α = ∅ := by
  ext β; simp only [mem_upperViolations_iff, PreAbstractSimplicialComplex.cardMorseFun_apply,
    Set.mem_empty_iff_false, iff_false]
  rintro ⟨-, -, hcard, hle⟩; exact not_lt_of_ge hle (by exact_mod_cast (by omega : α.card < β.card))
@[simp] theorem lowerViolations_cardMorseFun (H : FinHypergraph V) (α : Finset V) :
    H.lowerViolations (PreAbstractSimplicialComplex.cardMorseFun V) α = ∅ := by
  ext γ; simp only [mem_lowerViolations_iff, PreAbstractSimplicialComplex.cardMorseFun_apply,
    Set.mem_empty_iff_false, iff_false]
  rintro ⟨-, -, hcard, hle⟩; exact not_lt_of_ge hle (by exact_mod_cast (by omega : γ.card < α.card))
/-- The cardinality function $\sigma \mapsto \lvert\sigma\rvert$ is a discrete Morse function on
every hypergraph $\mathcal{H}$. -/
theorem isDiscreteMorse_cardMorseFun (H : FinHypergraph V) :
    H.IsDiscreteMorse (PreAbstractSimplicialComplex.cardMorseFun V) := fun _ _ ↦ by simp

/-- Monotonicity of `IsDiscreteMorse` along hypergraph inclusions $\mathcal{H}' \le \mathcal{H}$. -/
theorem IsDiscreteMorse.mono {H' H : FinHypergraph V} (h : H' ≤ H) {f : Finset V → ℝ}
    (hf : H.IsDiscreteMorse f) : H'.IsDiscreteMorse f := fun α hα ↦
  ⟨(Set.encard_le_encard (upperViolations_mono h f α)).trans (hf (h hα)).1,
    (Set.encard_le_encard (lowerViolations_mono h f α)).trans (hf (h hα)).2⟩
/-- Any $f'$ agreeing on $\mathcal{H}' \le \mathcal{H}$ with a discrete Morse function $f$ on
$\mathcal{H}$ is a discrete Morse function on $\mathcal{H}'$. -/
theorem IsDiscreteMorse.restrict_eqOn {H' H : FinHypergraph V} (h : H' ≤ H)
    {f f' : Finset V → ℝ} (hf : H.IsDiscreteMorse f)
    (hff' : ∀ ⦃σ : Finset V⦄, σ ∈ H' → f' σ = f σ) : H'.IsDiscreteMorse f' :=
  (hf.mono h).congr fun _ hσ ↦ (hff' hσ).symm

/-- Restricting a discrete Morse function on $\Delta\mathcal{H}$ to $\mathcal{H}$. -/
theorem isDiscreteMorse_of_upperComplex {H : FinHypergraph V} {fBar : Finset V → ℝ}
    (hfBar : H.upperComplex.IsDiscreteMorse fBar) : H.IsDiscreteMorse fBar :=
  (isDiscreteMorse_toFinHypergraph_iff.mpr hfBar).mono H.self_le_upperComplex
/-- Explicit-restriction form of `isDiscreteMorse_of_upperComplex`. -/
theorem isDiscreteMorse_of_upperComplex_eqOn {H : FinHypergraph V} {fBar f : Finset V → ℝ}
    (hfBar : H.upperComplex.IsDiscreteMorse fBar)
    (hf : ∀ ⦃σ : Finset V⦄, σ ∈ H → f σ = fBar σ) : H.IsDiscreteMorse f :=
  (isDiscreteMorse_toFinHypergraph_iff.mpr hfBar).restrict_eqOn H.self_le_upperComplex hf
/-- Restricting a discrete Morse function on $\mathcal{H}$ to $\delta\mathcal{H}$. -/
theorem IsDiscreteMorse.lowerComplex {H : FinHypergraph V} {f : Finset V → ℝ}
    (hf : H.IsDiscreteMorse f) : H.lowerComplex.IsDiscreteMorse f :=
  isDiscreteMorse_toFinHypergraph_iff.mp (hf.mono H.lowerComplex_le_self)
/-- Explicit-restriction form of `IsDiscreteMorse.lowerComplex`. -/
theorem IsDiscreteMorse.lowerComplex_eqOn {H : FinHypergraph V} {f fLow : Finset V → ℝ}
    (hf : H.IsDiscreteMorse f)
    (hfLow : ∀ ⦃σ : Finset V⦄, σ ∈ H.lowerComplex → fLow σ = f σ) :
    H.lowerComplex.IsDiscreteMorse fLow :=
  isDiscreteMorse_toFinHypergraph_iff.mp (hf.restrict_eqOn H.lowerComplex_le_self hfLow)

/-- Every hypergraph $\mathcal{H}$ admits compatible discrete Morse functions on
$\Delta\mathcal{H}$, $\mathcal{H}$, and $\delta\mathcal{H}$. -/
theorem exists_compatible_discreteMorse (H : FinHypergraph V) :
    ∃ (fBar f fLow : Finset V → ℝ),
      H.upperComplex.IsDiscreteMorse fBar ∧ H.IsDiscreteMorse f ∧
      H.lowerComplex.IsDiscreteMorse fLow ∧ (∀ σ ∈ H, f σ = fBar σ) ∧
      (∀ σ ∈ H.lowerComplex, fLow σ = f σ ∧ fLow σ = fBar σ) :=
  ⟨PreAbstractSimplicialComplex.cardMorseFun V, PreAbstractSimplicialComplex.cardMorseFun V,
    PreAbstractSimplicialComplex.cardMorseFun V, H.upperComplex.isDiscreteMorse_cardMorseFun,
    H.isDiscreteMorse_cardMorseFun, H.lowerComplex.isDiscreteMorse_cardMorseFun,
    fun _ _ ↦ rfl, fun _ _ ↦ ⟨rfl, rfl⟩⟩

end DiscreteMorseFunctions

section CriticalHyperedges
variable {V : Type u}

/-- $\alpha \in \mathcal{H}$ is *critical* for $f$ if both violation sets have `encard = 0`. -/
def IsCritical (H : FinHypergraph V) (f : Finset V → ℝ) (α : Finset V) : Prop :=
  α ∈ H ∧ (H.upperViolations f α).encard = 0 ∧ (H.lowerViolations f α).encard = 0
theorem isCritical_def (H : FinHypergraph V) (f : Finset V → ℝ) (α : Finset V) :
    H.IsCritical f α ↔
      α ∈ H ∧ (H.upperViolations f α).encard = 0 ∧ (H.lowerViolations f α).encard = 0 := Iff.rfl
/-- Empty-violation characterization of `FinHypergraph.IsCritical`. -/
@[grind =] theorem isCritical_iff_empty {H : FinHypergraph V} {f : Finset V → ℝ} {α : Finset V} :
    H.IsCritical f α ↔ α ∈ H ∧ H.upperViolations f α = ∅ ∧ H.lowerViolations f α = ∅ := by
  simp only [isCritical_def, Set.encard_eq_zero]
/-- On finite `V`, `IsCritical` is equivalent to vanishing `Set.ncard` violation counts. -/
theorem isCritical_iff_ncard [Finite V] {H : FinHypergraph V} {f : Finset V → ℝ} {α : Finset V} :
    H.IsCritical f α ↔
      α ∈ H ∧ (H.upperViolations f α).ncard = 0 ∧ (H.lowerViolations f α).ncard = 0 := by
  cases nonempty_fintype V
  simp only [isCritical_iff_empty, Set.ncard_eq_zero (s := H.upperViolations f α) (Set.toFinite _),
    Set.ncard_eq_zero (s := H.lowerViolations f α) (Set.toFinite _)]
@[simp] theorem isCritical_toFinHypergraph_iff {K : PreAbstractSimplicialComplex V}
    {f : Finset V → ℝ} {α : Finset V} :
    (K : FinHypergraph V).IsCritical f α ↔ K.IsCriticalSimplex f α := by
  simp only [isCritical_def, PreAbstractSimplicialComplex.isCriticalSimplex_def,
    mem_ofPreComplex, upperViolations_toFinHypergraph, lowerViolations_toFinHypergraph]

/-- The set $M(f, \mathcal{H})$ of critical hyperedges of $\mathcal{H}$ with respect to $f$. -/
def criticalSet (H : FinHypergraph V) (f : Finset V → ℝ) : Set (Finset V) := {α | H.IsCritical f α}
theorem criticalSet_def (H : FinHypergraph V) (f : Finset V → ℝ) :
    H.criticalSet f = {α | H.IsCritical f α} := rfl
@[simp, grind =] theorem mem_criticalSet_iff {H : FinHypergraph V} {f : Finset V → ℝ}
    {α : Finset V} : α ∈ H.criticalSet f ↔ H.IsCritical f α := Iff.rfl
@[simp] theorem criticalSet_toFinHypergraph (K : PreAbstractSimplicialComplex V)
    (f : Finset V → ℝ) : (K : FinHypergraph V).criticalSet f = K.criticalSimplices f := by
  ext α; simp only [mem_criticalSet_iff, isCritical_toFinHypergraph_iff,
    PreAbstractSimplicialComplex.mem_criticalSimplices_iff]
/-- Congruence of `criticalSet` for functions agreeing on $\mathcal{H}$. -/
theorem criticalSet_congr {H : FinHypergraph V} {f g : Finset V → ℝ}
    (hfg : ∀ ⦃σ : Finset V⦄, σ ∈ H → f σ = g σ) : H.criticalSet f = H.criticalSet g := by
  ext α; simp only [mem_criticalSet_iff, isCritical_iff_empty]
  exact and_congr_right fun hα ↦ by
    rw [upperViolations_congr hα hfg, lowerViolations_congr hα hfg]
/-- Every critical hyperedge of $\mathcal{H}$ belongs to $\mathcal{H}$. -/
theorem criticalSet_subset (H : FinHypergraph V) (f : Finset V → ℝ) :
    H.criticalSet f ⊆ (H : Set (Finset V)) := fun _ hα ↦ hα.1
@[simp] theorem criticalSet_cardMorseFun (H : FinHypergraph V) :
    H.criticalSet (PreAbstractSimplicialComplex.cardMorseFun V) = (H : Set (Finset V)) := by
  ext α; simp [isCritical_iff_empty, SetLike.mem_coe]

/-- $\alpha \in \mathcal{H}$ is non-critical iff an upper or lower violation set is nonempty. -/
theorem notMem_criticalSet_iff_of_mem {H : FinHypergraph V} {f : Finset V → ℝ} {α : Finset V}
    (hα : α ∈ H) : α ∉ H.criticalSet f ↔
      (H.upperViolations f α).Nonempty ∨ (H.lowerViolations f α).Nonempty := by
  rw [mem_criticalSet_iff, isCritical_iff_empty]
  simp only [hα, true_and, not_and_or, Set.nonempty_iff_ne_empty]
/-- Any upper or lower violation at $\alpha$ excludes $\alpha$ from `H.criticalSet f`. -/
theorem notMem_criticalSet_of_upper_or_lower {H : FinHypergraph V} {f : Finset V → ℝ}
    {α : Finset V} (h : (H.upperViolations f α).Nonempty ∨ (H.lowerViolations f α).Nonempty) :
    α ∉ H.criticalSet f := by
  rw [mem_criticalSet_iff, isCritical_iff_empty]; rintro ⟨-, hup, hlow⟩
  rcases h with ⟨_, hβ⟩ | ⟨_, hγ⟩ <;> [exact (hup ▸ hβ).elim; exact (hlow ▸ hγ).elim]

/-- $M(f, \mathcal{H}) \cap \mathcal{H}' \subseteq M(f, \mathcal{H}')$ for
$\mathcal{H}' \le \mathcal{H}$. -/
theorem criticalSet_inter_subset {H' H : FinHypergraph V} (h : H' ≤ H) (f : Finset V → ℝ) :
    H.criticalSet f ∩ (H' : Set (Finset V)) ⊆ H'.criticalSet f := by
  rintro α ⟨hcrit, hαH'⟩; rw [mem_criticalSet_iff, isCritical_iff_empty] at hcrit ⊢
  exact ⟨hαH', Set.eq_empty_of_subset (upperViolations_mono h f α) hcrit.2.1,
    Set.eq_empty_of_subset (lowerViolations_mono h f α) hcrit.2.2⟩
/-- Explicit-restriction form of `criticalSet_inter_subset`. -/
theorem criticalSet_inter_subset_of_eqOn {H' H : FinHypergraph V} (h : H' ≤ H)
    {f f' : Finset V → ℝ} (hff' : ∀ ⦃σ : Finset V⦄, σ ∈ H' → f' σ = f σ) :
    H.criticalSet f ∩ (H' : Set (Finset V)) ⊆ H'.criticalSet f' := by
  rw [criticalSet_congr fun _ hσ ↦ hff' hσ]; exact criticalSet_inter_subset h f

/-- Critical-set restriction inclusions across $\delta\mathcal{H} \subseteq \mathcal{H} \subseteq
\Delta\mathcal{H}$ for an ambient function $\overline{f}$. -/
theorem upperComplex_criticalSimplices_inter_subset (H : FinHypergraph V) (fBar : Finset V → ℝ) :
    (H.upperComplex.criticalSimplices fBar ∩ (H : Set (Finset V)) ⊆ H.criticalSet fBar) ∧
    (H.upperComplex.criticalSimplices fBar ∩ (H.lowerComplex : Set (Finset V)) ⊆
      H.lowerComplex.criticalSimplices fBar) ∧
    (H.criticalSet fBar ∩ (H.lowerComplex : Set (Finset V)) ⊆
      H.lowerComplex.criticalSimplices fBar) :=
  ⟨by simpa only [criticalSet_toFinHypergraph] using
      criticalSet_inter_subset H.self_le_upperComplex fBar,
    PreAbstractSimplicialComplex.criticalSimplices_inter_subset H.lowerComplex_le_upperComplex fBar,
    by simpa only [criticalSet_toFinHypergraph, coe_ofPreComplex]
      using criticalSet_inter_subset H.lowerComplex_le_self fBar⟩
/-- Critical-set restriction inclusions for $f = \overline{f}|_{\mathcal{H}}$ and
$\underline{f} = \overline{f}|_{\delta\mathcal{H}}$. -/
theorem upperComplex_criticalSimplices_inter_subset_of_eqOn {H : FinHypergraph V}
    {fBar f fLow : Finset V → ℝ} (hf : ∀ ⦃σ : Finset V⦄, σ ∈ H → f σ = fBar σ)
    (hfLow : ∀ ⦃σ : Finset V⦄, σ ∈ H.lowerComplex → fLow σ = fBar σ) :
    (H.upperComplex.criticalSimplices fBar ∩ (H : Set (Finset V)) ⊆ H.criticalSet f) ∧
    (H.upperComplex.criticalSimplices fBar ∩ (H.lowerComplex : Set (Finset V)) ⊆
      H.lowerComplex.criticalSimplices fLow) ∧
    (H.criticalSet f ∩ (H.lowerComplex : Set (Finset V)) ⊆
      H.lowerComplex.criticalSimplices fLow) := by
  have hlow : H.lowerComplex.criticalSimplices fLow = H.lowerComplex.criticalSimplices fBar := by
    rw [← criticalSet_toFinHypergraph, ← criticalSet_toFinHypergraph]; exact criticalSet_congr hfLow
  rw [criticalSet_congr hf, hlow]; exact upperComplex_criticalSimplices_inter_subset H fBar

end CriticalHyperedges

section ExtensionsAndConditionC
variable {V : Type u}

/-- On a simplicial complex (`IsSimplicialComplex`), no $\alpha \in \mathcal{H}$ has both an upper
and a lower Morse violation. -/
theorem IsSimplicialComplex.not_upperViolations_and_lowerViolations_nonempty
    {H : FinHypergraph V} (hH : H.IsSimplicialComplex) {g : Finset V → ℝ}
    (hg : H.IsDiscreteMorse g) {α : Finset V} (hα : α ∈ H) :
    ¬ ((H.upperViolations g α).Nonempty ∧ (H.lowerViolations g α).Nonempty) := by
  let K := hH.toPreAbstractSimplicialComplex
  have hK : (K : FinHypergraph V) = H := rfl
  rw [← hK, upperViolations_toFinHypergraph, lowerViolations_toFinHypergraph]
  exact PreAbstractSimplicialComplex.not_upperViolations_and_lowerViolations_nonempty
    (isDiscreteMorse_toFinHypergraph_iff.mp (hK ▸ hg)) hα

/-- For any discrete Morse function $\overline{f}$ on $\Delta\mathcal{H}$ and $\alpha \in
\Delta\mathcal{H}$, upper and lower violations cannot both occur. -/
theorem not_upperViolations_and_lowerViolations_upperComplex {H : FinHypergraph V}
    {fBar : Finset V → ℝ} (hfBar : H.upperComplex.IsDiscreteMorse fBar) {α : Finset V}
    (hα : α ∈ H.upperComplex) :
    ¬ ((H.upperComplex.upperViolations fBar α).Nonempty ∧
      (H.upperComplex.lowerViolations fBar α).Nonempty) :=
  PreAbstractSimplicialComplex.not_upperViolations_and_lowerViolations_nonempty hfBar hα

/-- Obstruction to extending $f$ from $\mathcal{H}$ to a discrete Morse function on
$\Delta\mathcal{H}$ when $\alpha \in \mathcal{H}$ has both an upper and a lower violation. -/
theorem not_exists_upperComplex_extension_of_upper_and_lower {H : FinHypergraph V}
    {f : Finset V → ℝ} {α : Finset V} (hα : α ∈ H)
    (hA : (H.upperViolations f α).Nonempty) (hB : (H.lowerViolations f α).Nonempty) :
    ¬ ∃ fBar : Finset V → ℝ, H.upperComplex.IsDiscreteMorse fBar ∧ ∀ σ ∈ H, fBar σ = f σ := by
  rintro ⟨fBar, hfBar, hext⟩
  obtain ⟨β, hβH, hαβ, hβcard, hfβα⟩ := hA; obtain ⟨γ, hγH, hγα, hγcard, hfαγ⟩ := hB
  apply not_upperViolations_and_lowerViolations_upperComplex hfBar (H.self_le_upperComplex hα)
  exact ⟨⟨β, H.self_le_upperComplex hβH, hαβ, hβcard, by rw [hext β hβH, hext α hα]; exact hfβα⟩,
    ⟨γ, H.self_le_upperComplex hγH, hγα, hγcard, by rw [hext α hα, hext γ hγH]; exact hfαγ⟩⟩

/-- Concrete flag hypergraph $\{\{0\}, \{0, 1\}, \{0, 1, 2\}\}$ on `Fin 3`. -/
def example315Hypergraph : FinHypergraph (Fin 3) := ofFinset {{0}, {0, 1}, {0, 1, 2}} (by decide)
theorem example315Hypergraph_def :
    example315Hypergraph = ofFinset {{0}, {0, 1}, {0, 1, 2}} (by decide) := rfl
@[simp, grind =] theorem mem_example315Hypergraph_iff {σ : Finset (Fin 3)} :
    σ ∈ example315Hypergraph ↔ σ = {0} ∨ σ = {0, 1} ∨ σ = {0, 1, 2} := by
  rw [example315Hypergraph_def, mem_ofFinset_iff]; simp

/-- Decreasing function on `example315Hypergraph` ($2$ on $\{0\}$, $1$ on $\{0, 1\}$, $0$ else). -/
def example315Fun (σ : Finset (Fin 3)) : ℝ := if σ = {0} then 2 else if σ = {0, 1} then 1 else 0
theorem example315Fun_def (σ : Finset (Fin 3)) :
    example315Fun σ = if σ = {0} then 2 else if σ = {0, 1} then 1 else 0 := rfl
@[simp] theorem example315Fun_v0 : example315Fun {0} = 2 := by rw [example315Fun_def]; simp
@[simp] theorem example315Fun_v01 : example315Fun {0, 1} = 1 := by
  rw [example315Fun_def, ite_eq_right (by decide), ite_eq_left rfl]
@[simp] theorem example315Fun_v012 : example315Fun {0, 1, 2} = 0 := by
  rw [example315Fun_def, ite_eq_right (by decide), ite_eq_right (by decide)]

/-- `example315Fun` is a discrete Morse function on `example315Hypergraph`. -/
theorem isDiscreteMorse_example315 : example315Hypergraph.IsDiscreteMorse example315Fun := by
  rw [isDiscreteMorse_iff_subsingleton]; intro α hα
  refine ⟨fun β₁ hβ₁ β₂ hβ₂ ↦ ?_, fun γ₁ hγ₁ γ₂ hγ₂ ↦ ?_⟩
  · obtain ⟨h1, -, hc1, -⟩ := hβ₁; obtain ⟨h2, -, hc2, -⟩ := hβ₂
    rw [mem_example315Hypergraph_iff] at hα h1 h2; revert α β₁ β₂; decide
  · obtain ⟨h1, -, hc1, -⟩ := hγ₁; obtain ⟨h2, -, hc2, -⟩ := hγ₂
    rw [mem_example315Hypergraph_iff] at hα h1 h2; revert α γ₁ γ₂; decide

/-- On `example315Hypergraph`, $\{0, 1\}$ admits both an upper violation ($\{0, 1, 2\}$) and a
lower violation ($\{0\}$) under `example315Fun`. -/
theorem upper_and_lower_nonempty_example315 :
    (example315Hypergraph.upperViolations example315Fun {0, 1}).Nonempty ∧
    (example315Hypergraph.lowerViolations example315Fun {0, 1}).Nonempty :=
  ⟨⟨{0, 1, 2}, by
      rw [mem_upperViolations_iff, mem_example315Hypergraph_iff, example315Fun_v012,
        example315Fun_v01]
      exact ⟨Or.inr (Or.inr rfl), by decide, by decide, by norm_num⟩⟩,
    ⟨{0}, by
      rw [mem_lowerViolations_iff, mem_example315Hypergraph_iff, example315Fun_v01,
        example315Fun_v0]
      exact ⟨Or.inl rfl, by decide, by decide, by norm_num⟩⟩⟩

/-- The hyperedge $\{0, 1\}$ is not critical in `example315Hypergraph` for `example315Fun`. -/
theorem notMem_criticalSet_example315 :
    ({0, 1} : Finset (Fin 3)) ∉ example315Hypergraph.criticalSet example315Fun :=
  notMem_criticalSet_of_upper_or_lower (Or.inl upper_and_lower_nonempty_example315.1)

/-- `example315Fun` admits no extension to a discrete Morse function on
`example315Hypergraph.upperComplex`. -/
theorem not_exists_upperComplex_extension_example315 :
    ¬ ∃ fBar : Finset (Fin 3) → ℝ,
      example315Hypergraph.upperComplex.IsDiscreteMorse fBar ∧
      ∀ σ ∈ example315Hypergraph, fBar σ = example315Fun σ :=
  not_exists_upperComplex_extension_of_upper_and_lower
    (mem_example315Hypergraph_iff.mpr (Or.inr (Or.inl rfl)))
    upper_and_lower_nonempty_example315.1 upper_and_lower_nonempty_example315.2

/-- *Condition (C)* (the diamond property on codimension-one chains): for every $n \ge 1$ and any
chain $\gamma^{(n-1)} \subseteq \alpha^{(n)} \subseteq \beta^{(n+1)}$ of hyperedges in
$\mathcal{H}$, there exists an $n$-hyperedge $\alpha' \in \mathcal{H}$ distinct from $\alpha$ with
$\gamma \subseteq \alpha' \subseteq \beta$. -/
def SatisfiesConditionC (H : FinHypergraph V) : Prop :=
  ∀ ⦃n : ℕ⦄, 1 ≤ n → ∀ ⦃β α γ : Finset V⦄,
    H.IsNHyperedge (n + 1) β → H.IsNHyperedge n α → H.IsNHyperedge (n - 1) γ →
      γ ⊆ α → α ⊆ β → ∃ α' : Finset V, H.IsNHyperedge n α' ∧ α' ≠ α ∧ γ ⊆ α' ∧ α' ⊆ β
theorem satisfiesConditionC_def (H : FinHypergraph V) :
    H.SatisfiesConditionC ↔
      ∀ ⦃n : ℕ⦄, 1 ≤ n → ∀ ⦃β α γ : Finset V⦄,
        H.IsNHyperedge (n + 1) β → H.IsNHyperedge n α → H.IsNHyperedge (n - 1) γ →
          γ ⊆ α → α ⊆ β → ∃ α' : Finset V, H.IsNHyperedge n α' ∧ α' ≠ α ∧ γ ⊆ α' ∧ α' ⊆ β :=
  Iff.rfl

/-- Dimension-index-free characterization of `FinHypergraph.SatisfiesConditionC` directly in terms
of finite-set cardinalities. -/
theorem satisfiesConditionC_iff {H : FinHypergraph V} :
    H.SatisfiesConditionC ↔
      ∀ ⦃β α γ : Finset V⦄, β ∈ H → α ∈ H → γ ∈ H → γ ⊆ α → α ⊆ β →
        γ.card + 1 = α.card → β.card = α.card + 1 →
          ∃ α' ∈ H, α' ≠ α ∧ γ ⊆ α' ∧ α' ⊆ β ∧ α'.card = α.card := by
  rw [satisfiesConditionC_def]; constructor
  · intro hC β α γ hβ hα hγ hγα hαβ hγc hβc
    have hγpos : 1 ≤ γ.card := Finset.card_pos.mpr (H.nonempty_of_mem hγ)
    obtain ⟨α', hα'N, hne, hsub1, hsub2⟩ := hC hγpos
      (isNHyperedge_iff.mpr ⟨hβ, by omega⟩) (isNHyperedge_iff.mpr ⟨hα, hγc.symm⟩)
      (isNHyperedge_iff.mpr ⟨hγ, by omega⟩) hγα hαβ
    rw [isNHyperedge_iff] at hα'N; exact ⟨α', hα'N.1, hne, hsub1, hsub2, hα'N.2.trans hγc⟩
  · intro h n hn β α γ hβN hαN hγN hγα hαβ
    rw [isNHyperedge_iff] at hβN hαN hγN
    obtain ⟨α', hα'H, hne, hsub1, hsub2, hcard⟩ :=
      h hβN.1 hαN.1 hγN.1 hγα hαβ (by omega) (by omega)
    exact ⟨α', isNHyperedge_iff.mpr ⟨hα'H, hcard.trans hαN.2⟩, hne, hsub1, hsub2⟩

/-- Every downward-closed hypergraph (`IsSimplicialComplex`) satisfies Condition (C). -/
theorem IsSimplicialComplex.satisfiesConditionC {H : FinHypergraph V}
    (hH : H.IsSimplicialComplex) : H.SatisfiesConditionC := by
  classical
  rw [satisfiesConditionC_iff]; intro β α γ hβ _ _ hγα hαβ hγc hβc
  have hsdiff : 0 < (β \ α).card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hαβ]; omega
  obtain ⟨y, hy⟩ := Finset.card_pos.mp hsdiff
  obtain ⟨hyβ, hyα⟩ := Finset.mem_sdiff.mp hy
  refine ⟨insert y γ,
    hH hβ (Finset.insert_subset_iff.mpr ⟨hyβ, hγα.trans hαβ⟩) (Finset.insert_nonempty y γ),
    fun h ↦ hyα (h ▸ Finset.mem_insert_self y γ), Finset.subset_insert y γ,
    Finset.insert_subset_iff.mpr ⟨hyβ, hγα.trans hαβ⟩, ?_⟩
  rw [Finset.card_insert_of_notMem fun h ↦ hyα (hγα h), hγc]
@[simp] theorem satisfiesConditionC_toFinHypergraph (K : PreAbstractSimplicialComplex V) :
    (K : FinHypergraph V).SatisfiesConditionC :=
  (isSimplicialComplex_ofPreComplex K).satisfiesConditionC

/-- Under Condition (C), for any discrete Morse function $f$ on $\mathcal{H}$ and any hyperedge
$\alpha \in \mathcal{H}$, `H.upperViolations f α` and `H.lowerViolations f α` cannot both be
nonempty. -/
theorem SatisfiesConditionC.not_upperViolations_and_lowerViolations_nonempty
    {H : FinHypergraph V} (hC : H.SatisfiesConditionC) {f : Finset V → ℝ}
    (hf : H.IsDiscreteMorse f) {α : Finset V} (hα : α ∈ H) :
    ¬ ((H.upperViolations f α).Nonempty ∧ (H.lowerViolations f α).Nonempty) := by
  rintro ⟨⟨β, hβ⟩, ⟨γ, hγ⟩⟩
  obtain ⟨hβH, hαβ, hβc, hfβα⟩ := mem_upperViolations_iff.mp hβ
  obtain ⟨hγH, hγα, hγc, hfαγ⟩ := mem_lowerViolations_iff.mp hγ
  obtain ⟨α', hα'H, hne, hγα', hα'β, hα'c⟩ :=
    satisfiesConditionC_iff.mp hC hβH hα hγH hγα hαβ hγc hβc
  have hsub := isDiscreteMorse_iff_subsingleton.mp hf
  have hlt1 : f γ < f α' := by
    by_contra hle
    exact hne ((hsub hγH).1
      ⟨hα'H, hγα', hα'c.trans hγc.symm, not_lt.mp hle⟩ ⟨hα, hγα, hγc.symm, hfαγ⟩)
  have hlt2 : f α' < f β := by
    by_contra hle
    exact hne ((hsub hβH).2
      ⟨hα'H, hα'β, by omega, not_lt.mp hle⟩ ⟨hα, hαβ, hβc.symm, hfβα⟩)
  exact lt_irrefl (f α) ((hfαγ.trans_lt hlt1).trans (hlt2.trans_le hfβα))

/-- Concrete hypergraph $\{\{0\}, \{1\}, \{2\}, \{0, 1, 2\}\}$ on `Fin 3` having three vertices and
one $2$-hyperedge, with no $1$-hyperedges. -/
def example317Hypergraph : FinHypergraph (Fin 3) :=
  ofFinset {{0}, {1}, {2}, {0, 1, 2}} (by decide)
theorem example317Hypergraph_def :
    example317Hypergraph = ofFinset {{0}, {1}, {2}, {0, 1, 2}} (by decide) := rfl
@[simp, grind =] theorem mem_example317Hypergraph_iff {σ : Finset (Fin 3)} :
    σ ∈ example317Hypergraph ↔ σ = {0} ∨ σ = {1} ∨ σ = {2} ∨ σ = {0, 1, 2} := by
  rw [example317Hypergraph_def, mem_ofFinset_iff]; simp

/-- Function on `Finset (Fin 3)` assigning $2$ to singletons and $0$ to all other finite sets. -/
def example317Fun (σ : Finset (Fin 3)) : ℝ := if σ.card = 1 then 2 else 0
theorem example317Fun_def (σ : Finset (Fin 3)) :
    example317Fun σ = if σ.card = 1 then 2 else 0 := rfl
@[simp, grind =] theorem example317Fun_apply (σ : Finset (Fin 3)) :
    example317Fun σ = if σ.card = 1 then 2 else 0 := rfl

private lemma no_codim_one_pair_example317 {σ τ : Finset (Fin 3)}
    (hσ : σ ∈ example317Hypergraph) (hτ : τ ∈ example317Hypergraph)
    (hcard : τ.card = σ.card + 1) : False := by
  rw [mem_example317Hypergraph_iff] at hσ hτ; revert σ τ; decide

/-- Every hyperedge of `example317Hypergraph` is critical for `example317Fun`. -/
theorem criticalSet_example317 :
    example317Hypergraph.criticalSet example317Fun =
      (example317Hypergraph : Set (Finset (Fin 3))) := by
  refine Set.Subset.antisymm (criticalSet_subset _ _) fun α hα ↦ ?_
  rw [mem_criticalSet_iff, isCritical_iff_empty]
  exact ⟨hα, Set.eq_empty_iff_forall_notMem.mpr fun _ hβ ↦
      no_codim_one_pair_example317 hα hβ.1 hβ.2.2.1,
    Set.eq_empty_iff_forall_notMem.mpr fun _ hγ ↦
      no_codim_one_pair_example317 hγ.1 hα hγ.2.2.1.symm⟩

/-- `example317Fun` is a discrete Morse function on `example317Hypergraph`. -/
theorem isDiscreteMorse_example317 : example317Hypergraph.IsDiscreteMorse example317Fun := by
  intro α hα
  have hcrit : α ∈ example317Hypergraph.criticalSet example317Fun := by
    rw [criticalSet_example317]; exact hα
  rw [mem_criticalSet_iff, isCritical_def] at hcrit
  rw [hcrit.2.1, hcrit.2.2]; exact ⟨zero_le, zero_le⟩

/-- For every $\alpha \in \text{example317Hypergraph}$, the upper and lower violation sets under
`example317Fun` do not both hold. -/
theorem forall_not_upper_and_lower_example317 :
    ∀ α ∈ example317Hypergraph,
      ¬ ((example317Hypergraph.upperViolations example317Fun α).Nonempty ∧
        (example317Hypergraph.lowerViolations example317Fun α).Nonempty) :=
  fun _ hα ⟨⟨_, hβ⟩, _⟩ ↦ no_codim_one_pair_example317 hα hβ.1 hβ.2.2.1

/-- `example317Hypergraph` satisfies Condition (C) vacuously because it contains no $1$-hyperedge
of cardinality $2$. -/
theorem satisfiesConditionC_example317 : example317Hypergraph.SatisfiesConditionC := by
  rw [satisfiesConditionC_iff]; intro β α _ hβ hα _ _ _ _ hβc
  exact (no_codim_one_pair_example317 hα hβ hβc).elim

/-- Repaired hypergraph $\{\{0\}, \{1\}, \{2\}, \{0, 1\}, \{0, 1, 2\}\}$ on `Fin 3`. -/
def example317RepairedHypergraph : FinHypergraph (Fin 3) :=
  ofFinset {{0}, {1}, {2}, {0, 1}, {0, 1, 2}} (by decide)
theorem example317RepairedHypergraph_def :
    example317RepairedHypergraph = ofFinset {{0}, {1}, {2}, {0, 1}, {0, 1, 2}} (by decide) := rfl
@[simp, grind =] theorem mem_example317RepairedHypergraph_iff {σ : Finset (Fin 3)} :
    σ ∈ example317RepairedHypergraph ↔
      σ = {0} ∨ σ = {1} ∨ σ = {2} ∨ σ = {0, 1} ∨ σ = {0, 1, 2} := by
  rw [example317RepairedHypergraph_def, mem_ofFinset_iff]; simp

/-- `example317RepairedHypergraph` fails Condition (C) at $\{0\} \subseteq \{0, 1\} \subseteq
\{0, 1, 2\}$. -/
theorem not_satisfiesConditionC_example317Repaired :
    ¬ example317RepairedHypergraph.SatisfiesConditionC := by
  rw [satisfiesConditionC_iff]; intro hC
  obtain ⟨α', hα'H, hne, -, -, hcard⟩ := hC (β := {0, 1, 2}) (α := {0, 1}) (γ := {0})
    (by simp) (by simp) (by simp) (by decide) (by decide) (by decide) (by decide)
  rw [mem_example317RepairedHypergraph_iff] at hα'H; revert α'; decide

/-- `cardMorseFun (Fin 3)` is a discrete Morse function on `example317RepairedHypergraph`. -/
theorem isDiscreteMorse_example317Repaired_cardMorseFun :
    example317RepairedHypergraph.IsDiscreteMorse
      (PreAbstractSimplicialComplex.cardMorseFun (Fin 3)) :=
  example317RepairedHypergraph.isDiscreteMorse_cardMorseFun

/-- On `example317RepairedHypergraph`, `cardMorseFun (Fin 3)` has no simultaneous upper and lower
violations despite Condition (C) failing. -/
theorem forall_not_upper_and_lower_example317Repaired :
    ∀ α ∈ example317RepairedHypergraph,
      ¬ ((example317RepairedHypergraph.upperViolations
          (PreAbstractSimplicialComplex.cardMorseFun (Fin 3)) α).Nonempty ∧
        (example317RepairedHypergraph.lowerViolations
          (PreAbstractSimplicialComplex.cardMorseFun (Fin 3)) α).Nonempty) := fun _ _ ↦ by simp

/-- `example317Fun` admits no extension to a discrete Morse function on
`example317Hypergraph.upperComplex`. -/
theorem not_exists_upperComplex_extension_example317 :
    ¬ ∃ fBar : Finset (Fin 3) → ℝ,
      example317Hypergraph.upperComplex.IsDiscreteMorse fBar ∧
      ∀ σ ∈ example317Hypergraph, fBar σ = example317Fun σ := by
  rintro ⟨fBar, hfBar, hext⟩
  let K := example317Hypergraph.upperComplex
  have hsub := PreAbstractSimplicialComplex.isDiscreteMorse_iff_subsingleton.mp hfBar
  have hmemK : ∀ τ : Finset (Fin 3), τ.Nonempty → τ ∈ K := fun τ hτ ↦
    mem_upperComplex_iff.mpr ⟨{0, 1, 2}, by simp,
      mem_simplexComplex_iff.mpr ⟨hτ, by revert τ; decide⟩⟩
  have hfval : ∀ v : Fin 3, fBar {v} = 2 := fun v ↦ by
    have hv : ({v} : Finset (Fin 3)) ∈ example317Hypergraph := by fin_cases v <;> simp
    rw [hext {v} hv, example317Fun_apply, ite_eq_left (Finset.card_singleton v)]
  have hf012 : fBar {0, 1, 2} = 0 := by
    rw [hext {0, 1, 2} (by simp), example317Fun_apply, ite_eq_right (by decide)]
  by_cases hle01 : 0 ≤ fBar {0, 1}
  · have hlt12 : fBar {1, 2} < 0 := by
      by_contra hle12
      exact absurd ((hsub (hmemK {0, 1, 2} (by decide))).2
        ⟨hmemK {0, 1} (by decide), by decide, by decide, hf012.trans_le hle01⟩
        ⟨hmemK {1, 2} (by decide), by decide, by decide, hf012.trans_le (not_lt.mp hle12)⟩)
        (by decide)
    exact absurd ((hsub (hmemK {1, 2} (by decide))).2
      ⟨hmemK {1} (by decide), by decide, by decide, hlt12.le.trans (by rw [hfval 1]; norm_num)⟩
      ⟨hmemK {2} (by decide), by decide, by decide, hlt12.le.trans (by rw [hfval 2]; norm_num)⟩)
      (by decide)
  · have hlt01 : fBar {0, 1} < 0 := not_le.mp hle01
    exact absurd ((hsub (hmemK {0, 1} (by decide))).2
      ⟨hmemK {0} (by decide), by decide, by decide, hlt01.le.trans (by rw [hfval 0]; norm_num)⟩
      ⟨hmemK {1} (by decide), by decide, by decide, hlt01.le.trans (by rw [hfval 1]; norm_num)⟩)
      (by decide)

end ExtensionsAndConditionC

end FinHypergraph

end Papers.arxiv_2108_02384

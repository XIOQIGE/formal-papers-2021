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

public import Papers.arxiv_2108_02384.GradientFields

/-!
# Restriction and Associated-Complex Extension of Discrete Morse Gradients

This module formalizes Section 5.1 of Ren, Wang, Wu, and Wu (`arXiv:2108.02384v1`): restriction of
chain-level discrete gradient linear maps along hypergraph embeddings, and extension of discrete
gradient vector fields of discrete Morse functions under Condition (C) to discrete Morse functions
on the associated simplicial complex $\Delta\mathcal{H}$, together with the cyclic-triangle
realizability counterexample for proper discrete gradient vector fields lacking global Forman path
acyclicity.

## Main declarations

- **Restrictions and gradient equality**: `FinHypergraph.gradField_congr`,
  `FinHypergraph.gradField_inter_of_le`,
  `FinHypergraph.mem_criticalSet_iff_forall_notMem_gradField`,
  `FinHypergraph.criticalSet_eq_of_gradField_eq`,
  `FinHypergraph.gradientLinearMap_gradField_restrict`,
  `FinHypergraph.gradientLinearMap_gradField_restrict_eqOn`.
- **Condition (C) extensions to $\Delta\mathcal{H}$**:
  `FinHypergraph.upperComplex_gradField_eq_gradField_of_forall_mem`,
  `FinHypergraph.SatisfiesConditionC.exists_upperComplex_morse_same_gradField_of_finite`,
  `FinHypergraph.SatisfiesConditionC.exists_upperComplex_morse_same_gradField`,
  `FinHypergraph.gradientLinearMap_upperComplex_gradField_comp_chainIncl`,
  `FinHypergraph.gradientLinearMap_upperComplex_gradField_single_of_notMem`,
  `FinHypergraph.SatisfiesConditionC.exists_upperComplex_morse_chain_extension`.
- **Proper-vs-Forman realizability counterexample**:
  `FinHypergraph.isProperGradientField_of_isCodimOnePairing`,
  `FinHypergraph.isProperGradientField_cyclicTrianglePairing_not_exists_morse`.

## Source correspondence

Coverage of Section 5.1 (`lines 1694–1899`, `\label{le-4.x}`, `\label{eq-4.81}`, `\label{pr-9.1}`,
`line 1879`) of `main.tex` (`arXiv:2108.02384v1`):
- `FinHypergraph.gradField_congr`, `FinHypergraph.gradField_inter_of_le`,
  `FinHypergraph.gradientLinearMap_gradField_restrict`,
  `FinHypergraph.gradientLinearMap_gradField_restrict_eqOn`,
  `FinHypergraph.SatisfiesConditionC.exists_upperComplex_morse_same_gradField_of_finite`,
  `FinHypergraph.SatisfiesConditionC.exists_upperComplex_morse_same_gradField`,
  `FinHypergraph.gradientLinearMap_upperComplex_gradField_comp_chainIncl`,
  `FinHypergraph.gradientLinearMap_upperComplex_gradField_single_of_notMem`,
  `FinHypergraph.SatisfiesConditionC.exists_upperComplex_morse_chain_extension`,
  `FinHypergraph.isProperGradientField_cyclicTrianglePairing_not_exists_morse`.

## Formalization Notes

In `arXiv:2108.02384v1` (`\label{pr-9.1}`, `main.tex` line 1879), the proof invokes Forman's
realization theorem (Forman 2002, Theorem 3.5) on a proper discrete gradient vector field on
$\Delta\mathcal{H}$ in the sense of `\label{def-a9}` and `\label{def-17rev}`. Because
`\label{def-a9}` (`main.tex` line 1297) requires both $(\alpha_i, \beta_i) \in \mathbb{V}$ and
$(\alpha_{i+1}, \beta_i) \in \mathbb{V}$ along closed paths, Forman's cyclic $3$-pair matching on
the hollow triangle over `Fin 3` satisfies `FinHypergraph.IsProperGradientField` without admitting
any discrete Morse function
(`FinHypergraph.isProperGradientField_cyclicTrianglePairing_not_exists_morse`). The statement of
`\label{pr-9.1}` nevertheless holds as stated on finite complexes because under Condition (C) the
gradient field $\mathrm{grad}\,g$ satisfies Forman's full path acyclicity on $\Delta\mathcal{H}$
(`FinHypergraph.SatisfiesConditionC.isFormanGradientField_upperComplex_gradField`), yielding
`FinHypergraph.SatisfiesConditionC.exists_upperComplex_morse_same_gradField`.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2108_02384

universe u v

namespace FinHypergraph
section RestrictionsAndExtensions
variable {V : Type u}

/-- Congruence of `gradField` for functions agreeing on all hyperedges of $\mathcal{H}$. -/
theorem gradField_congr {H : FinHypergraph V} {f g : Finset V → ℝ}
    (hfg : ∀ ⦃σ : Finset V⦄, σ ∈ H → f σ = g σ) : H.gradField f = H.gradField g := by
  ext ⟨α, β⟩; simp only [mem_gradField_iff]
  exact and_congr_right fun hα ↦ and_congr_right fun hβ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ by rw [hfg hβ, hfg hα]
/-- Restricting `H.gradField f` to $\mathcal{H}' \le \mathcal{H}$ gives `H'.gradField f`. -/
theorem gradField_inter_of_le {H' H : FinHypergraph V} (h : H' ≤ H) (f : Finset V → ℝ) :
    H.gradField f ∩ ((H' : Set (Finset V)) ×ˢ (H' : Set (Finset V))) = H'.gradField f := by
  ext ⟨α, β⟩; simp only [Set.mem_inter_iff, mem_gradField_iff, Set.mem_prod, SetLike.mem_coe]
  exact ⟨fun ⟨⟨_, _, hsub, hcard, hle⟩, hα', hβ'⟩ ↦ ⟨hα', hβ', hsub, hcard, hle⟩,
    fun ⟨hα', hβ', hsub, hcard, hle⟩ ↦ ⟨⟨h hα', h hβ', hsub, hcard, hle⟩, hα', hβ'⟩⟩
/-- $\alpha \in \mathcal{H}$ is critical for $f$ iff it belongs to no pair of `H.gradField f`. -/
theorem mem_criticalSet_iff_forall_notMem_gradField {H : FinHypergraph V} {f : Finset V → ℝ}
    {α : Finset V} : α ∈ H.criticalSet f ↔
      α ∈ H ∧ (∀ β, (α, β) ∉ H.gradField f) ∧ (∀ γ, (γ, α) ∉ H.gradField f) := by
  rw [mem_criticalSet_iff, isCritical_iff_empty]; refine and_congr_right fun hα ↦ ?_
  simp only [Set.eq_empty_iff_forall_notMem, mem_upperViolations_iff, mem_lowerViolations_iff,
    mem_gradField_iff]
  exact ⟨fun ⟨hup, hlow⟩ ↦ ⟨fun β hβ ↦ hup β ⟨hβ.2.1, hβ.2.2⟩,
      fun γ hγ ↦ hlow γ ⟨hγ.1, hγ.2.2.1, hγ.2.2.2.1.symm, hγ.2.2.2.2⟩⟩,
    fun ⟨hup, hlow⟩ ↦ ⟨fun β hβ ↦ hup β ⟨hα, hβ.1, hβ.2⟩,
      fun γ hγ ↦ hlow γ ⟨hγ.1, hα, hγ.2.1, hγ.2.2.1.symm, hγ.2.2.2⟩⟩⟩
/-- Two functions on $\mathcal{H}$ with equal `gradField` have equal `criticalSet`. -/
theorem criticalSet_eq_of_gradField_eq {H : FinHypergraph V} {f g : Finset V → ℝ}
    (hfg : H.gradField f = H.gradField g) : H.criticalSet f = H.criticalSet g := by
  ext α; simp only [mem_criticalSet_iff_forall_notMem_gradField, hfg]

section ChainRestriction
variable [LinearOrder V]

/-- For $\mathcal{H}' \le \mathcal{H}$ and a discrete Morse function $f$ on $\mathcal{H}$,
$R(\mathrm{grad}(f|_{\mathcal{H}'})) = \pi(\mathcal{H}, \mathcal{H}') \circ R(\mathrm{grad}\,f)
\circ \iota$. -/
theorem gradientLinearMap_gradField_restrict {H' H : FinHypergraph V} (h : H' ≤ H)
    {f : Finset V → ℝ} (hf : H.IsDiscreteMorse f) (R : Type v) [Ring R] (n : ℕ) :
    H'.gradientLinearMap R (H'.gradField f) n = (chainProj H H' R (n + 1)).comp
      ((H.gradientLinearMap R (H.gradField f) n).comp (chainIncl h R n)) := by
  refine Finsupp.lhom_ext' fun α ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply, chainIncl_single]
  have hf' : H'.IsDiscreteMorse f := hf.mono h
  by_cases hex : ∃ β : H.OrderedCell (n + 1),
      ((OrderedCell.mapOfLE h α).1.1, β.1.1) ∈ H.gradField f
  · obtain ⟨β, hβ⟩ := hex; rw [hf.gradientLinearMap_gradField_single_of_mem R hβ, map_smul]
    by_cases hβH' : β.1.1 ∈ H'
    · let β' : H'.OrderedCell (n + 1) := ⟨⟨β.1.1, hβH'⟩, β.2⟩
      have hβeq : OrderedCell.mapOfLE h β' = β := OrderedCell.ext rfl
      have hmem' : (α.1.1, β'.1.1) ∈ H'.gradField f := by
        rw [mem_gradField_iff] at hβ ⊢; exact ⟨α.1.2, hβH', hβ.2.2⟩
      rw [chainProj_single_of_mem R (n + 1) β hβH' 1,
        hf'.gradientLinearMap_gradField_single_of_mem R hmem']
      change (-incidence R β' α) • Finsupp.single β' 1 =
        (-incidence R β (OrderedCell.mapOfLE h α)) • Finsupp.single β' 1
      rw [← hβeq, incidence_mapOfLE]
    · rw [chainProj_single_of_notMem R (n + 1) β hβH' 1, smul_zero]
      refine IsDiscreteMorse.gradientLinearMap_gradField_single_eq_zero R fun γ hγ ↦ hβH' ?_
      have hγH : ((OrderedCell.mapOfLE h α).1.1, γ.1.1) ∈ H.gradField f := gradField_mono h f hγ
      rw [mem_gradField_iff] at hβ hγH
      have heq : γ.1.1 = β.1.1 := (isDiscreteMorse_iff_subsingleton.mp hf hβ.1).1
        ⟨hγH.2.1, hγH.2.2.1, hγH.2.2.2.1, hγH.2.2.2.2⟩
        ⟨hβ.2.1, hβ.2.2.1, hβ.2.2.2.1, hβ.2.2.2.2⟩
      exact heq ▸ γ.1.2
  · push Not at hex
    have hex' : ∀ β' : H'.OrderedCell (n + 1), (α.1.1, β'.1.1) ∉ H'.gradField f :=
      fun β' hβ' ↦ hex (OrderedCell.mapOfLE h β') (gradField_mono h f hβ')
    rw [IsDiscreteMorse.gradientLinearMap_gradField_single_eq_zero R hex',
      IsDiscreteMorse.gradientLinearMap_gradField_single_eq_zero R hex, map_zero]
/-- Explicit-restriction form of `gradientLinearMap_gradField_restrict` for `eqOn`. -/
theorem gradientLinearMap_gradField_restrict_eqOn {H' H : FinHypergraph V} (h : H' ≤ H)
    {f f' : Finset V → ℝ} (hf : H.IsDiscreteMorse f)
    (hff' : ∀ ⦃σ : Finset V⦄, σ ∈ H' → f' σ = f σ) (R : Type v) [Ring R] (n : ℕ) :
    H'.gradientLinearMap R (H'.gradField f') n = (chainProj H H' R (n + 1)).comp
      ((H.gradientLinearMap R (H.gradField f) n).comp (chainIncl h R n)) := by
  rw [gradField_congr hff']; exact gradientLinearMap_gradField_restrict h hf R n
end ChainRestriction

/-- If every pair in `H.upperComplex.gradField fBar` lies in $\mathcal{H}$, it equals
`H.gradField fBar`. -/
theorem upperComplex_gradField_eq_gradField_of_forall_mem {H : FinHypergraph V}
    {fBar : Finset V → ℝ} (hsupp : ∀ p ∈ H.upperComplex.gradField fBar, p.1 ∈ H ∧ p.2 ∈ H) :
    H.upperComplex.gradField fBar = H.gradField fBar := by
  rw [← gradField_toFinHypergraph]
  refine Set.Subset.antisymm (fun p hp ↦ ?_) (gradField_mono H.self_le_upperComplex fBar)
  obtain ⟨hp1, hp2⟩ := hsupp p (gradField_toFinHypergraph H.upperComplex fBar ▸ hp)
  rw [mem_gradField_iff] at hp ⊢; exact ⟨hp1, hp2, hp.2.2⟩
/-- Under Condition (C) when $\Delta\mathcal{H}$ has finitely many faces, any discrete Morse
function $g$ on $\mathcal{H}$ admits a discrete Morse function $\overline{f}$ on $\Delta\mathcal{H}$
matching $\mathrm{grad}\,g$ on $\mathcal{H}$ with no pairs outside $\mathcal{H}$. -/
theorem SatisfiesConditionC.exists_upperComplex_morse_same_gradField_of_finite
    {H : FinHypergraph V} (hC : H.SatisfiesConditionC) (hfin : H.upperComplex.faces.Finite)
    {g : Finset V → ℝ} (hg : H.IsDiscreteMorse g) :
    ∃ fBar : Finset V → ℝ, H.upperComplex.IsDiscreteMorse fBar ∧ H.gradField fBar = H.gradField g ∧
      (∀ p ∈ H.upperComplex.gradField fBar, p.1 ∈ H ∧ p.2 ∈ H) := by
  obtain ⟨fBar, hfBar, hgrad⟩ :=
    (PreAbstractSimplicialComplex.exists_isDiscreteMorse_gradField_eq_iff_of_finite hfin
      (H.gradField g)).mpr (hC.isFormanGradientField_upperComplex_gradField hg)
  have hsupp : ∀ p ∈ H.upperComplex.gradField fBar, p.1 ∈ H ∧ p.2 ∈ H := fun p hp ↦ by
    rw [hgrad, mem_gradField_iff] at hp; exact ⟨hp.1, hp.2.1⟩
  exact ⟨fBar, hfBar, (upperComplex_gradField_eq_gradField_of_forall_mem hsupp).symm.trans hgrad,
    hsupp⟩
/-- Over finite `V`, under Condition (C), any discrete Morse function $g$ on $\mathcal{H}$ admits a
discrete Morse function $\overline{f}$ on $\Delta\mathcal{H}$ matching $\mathrm{grad}\,g$ on
$\mathcal{H}$ with no pairs outside $\mathcal{H}$. -/
theorem SatisfiesConditionC.exists_upperComplex_morse_same_gradField [Finite V]
    {H : FinHypergraph V} (hC : H.SatisfiesConditionC) {g : Finset V → ℝ}
    (hg : H.IsDiscreteMorse g) :
    ∃ fBar : Finset V → ℝ, H.upperComplex.IsDiscreteMorse fBar ∧ H.gradField fBar = H.gradField g ∧
      (∀ p ∈ H.upperComplex.gradField fBar, p.1 ∈ H ∧ p.2 ∈ H) := by
  cases nonempty_fintype V
  exact hC.exists_upperComplex_morse_same_gradField_of_finite (Set.toFinite _) hg

section UpperComplexChainExtension
variable [LinearOrder V]

/-- When `H.upperComplex.gradField fBar` lies in $\mathcal{H}$ and $f$ agrees with $\overline{f}$ on
$\mathcal{H}$, $R(\mathrm{grad}\,\overline{f})$ commutes with `chainIncl H.self_le_upperComplex`. -/
theorem gradientLinearMap_upperComplex_gradField_comp_chainIncl {H : FinHypergraph V}
    {fBar f : Finset V → ℝ} (hfBar : H.upperComplex.IsDiscreteMorse fBar)
    (hf : ∀ ⦃σ : Finset V⦄, σ ∈ H → f σ = fBar σ)
    (hsupp : ∀ p ∈ H.upperComplex.gradField fBar, p.1 ∈ H ∧ p.2 ∈ H) (R : Type v) [Ring R]
    (n : ℕ) :
    ((H.upperComplex : FinHypergraph V).gradientLinearMap R
        (H.upperComplex.gradField fBar) n).comp (chainIncl H.self_le_upperComplex R n) =
      (chainIncl H.self_le_upperComplex R (n + 1)).comp
        (H.gradientLinearMap R (H.gradField f) n) := by
  have heq : H.upperComplex.gradField fBar = H.gradField f :=
    (upperComplex_gradField_eq_gradField_of_forall_mem hsupp).trans (gradField_congr hf).symm
  have hpropK := isProperGradientField_of_isFormanGradientField
    hfBar.isFormanGradientField_gradField
  rw [heq] at hpropK ⊢
  refine gradientLinearMap_upperComplex_comp_chainIncl ⟨⟨fun p hp ↦ ?_, hpropK.1.2⟩, hpropK.2⟩ R n
  obtain ⟨h1, h2, h3, h4, -⟩ := mem_gradField_iff.mp hp; exact ⟨h1, h2, h3, h4⟩
/-- When `H.upperComplex.gradField fBar` lies in $\mathcal{H}$, $R(\mathrm{grad}\,\overline{f})$
vanishes on every basis simplex of $\Delta\mathcal{H} \setminus \mathcal{H}$. -/
theorem gradientLinearMap_upperComplex_gradField_single_of_notMem {H : FinHypergraph V}
    {fBar : Finset V → ℝ} (hsupp : ∀ p ∈ H.upperComplex.gradField fBar, p.1 ∈ H ∧ p.2 ∈ H)
    (R : Type v) [Ring R] {n : ℕ} (c : (H.upperComplex : FinHypergraph V).OrderedCell n)
    (hc : c.1.1 ∉ H) (r : R) :
    (H.upperComplex : FinHypergraph V).gradientLinearMap R (H.upperComplex.gradField fBar) n
      (Finsupp.single c r) = 0 :=
  gradientLinearMap_single_eq_zero_of_forall_notMem R (fun _ hmem ↦ hc (hsupp _ hmem).1) r
/-- Under Condition (C) on finite linearly ordered `V`, any discrete Morse function $g$ on
$\mathcal{H}$ admits a discrete Morse function $\overline{f}$ on $\Delta\mathcal{H}$ whose chain map
restricts to $R(\mathrm{grad}\,g)$ on $R(\mathcal{H})_*$ and vanishes outside $\mathcal{H}$. -/
theorem SatisfiesConditionC.exists_upperComplex_morse_chain_extension [Finite V]
    {H : FinHypergraph V} (hC : H.SatisfiesConditionC) {g : Finset V → ℝ}
    (hg : H.IsDiscreteMorse g) (R : Type v) [Ring R] :
    ∃ fBar : Finset V → ℝ, H.upperComplex.IsDiscreteMorse fBar ∧ H.gradField fBar = H.gradField g ∧
      (∀ p ∈ H.upperComplex.gradField fBar, p.1 ∈ H ∧ p.2 ∈ H) ∧
      (∀ n : ℕ, ((H.upperComplex : FinHypergraph V).gradientLinearMap R
            (H.upperComplex.gradField fBar) n).comp (chainIncl H.self_le_upperComplex R n) =
          (chainIncl H.self_le_upperComplex R (n + 1)).comp
            (H.gradientLinearMap R (H.gradField g) n)) ∧
      (∀ (n : ℕ) (c : (H.upperComplex : FinHypergraph V).OrderedCell n) (r : R), c.1.1 ∉ H →
        (H.upperComplex : FinHypergraph V).gradientLinearMap R (H.upperComplex.gradField fBar) n
          (Finsupp.single c r) = 0) := by
  obtain ⟨fBar, hfBar, hgrad, hsupp⟩ := hC.exists_upperComplex_morse_same_gradField hg
  refine ⟨fBar, hfBar, hgrad, hsupp, fun n ↦ ?_,
    fun _ c r hc ↦ gradientLinearMap_upperComplex_gradField_single_of_notMem hsupp R c hc r⟩
  rw [← hgrad]
  exact gradientLinearMap_upperComplex_gradField_comp_chainIncl hfBar (fun _ _ ↦ rfl) hsupp R n
end UpperComplexChainExtension

/-- Every codimension-one pairing $W$ on $K$ is proper on `(K : FinHypergraph V)`. -/
theorem isProperGradientField_of_isCodimOnePairing
    {K : PreAbstractSimplicialComplex V} {W : Set (Finset V × Finset V)}
    (hW : K.IsCodimOnePairing W) : (K : FinHypergraph V).IsProperGradientField W := by
  rw [PreAbstractSimplicialComplex.isCodimOnePairing_def] at hW
  refine ⟨⟨fun p hp ↦ hW.1 p hp, fun ⟨_, _, _, _, _, hstep⟩ ↦ ?_⟩, hW.2⟩
  obtain ⟨-, -, -, h1, h2, hne⟩ := hstep 0
  exact hne (congrArg Prod.fst (hW.2 _ h1 _ h2 (Or.inr (Or.inr (Or.inr rfl)))))
/-- Forman's cyclic $3$-pair matching on `hollowTriangle` over `Fin 3` satisfies
`IsProperGradientField`, yet admits no discrete Morse function on `hollowTriangle` realizing it. -/
theorem isProperGradientField_cyclicTrianglePairing_not_exists_morse :
    (PreAbstractSimplicialComplex.hollowTriangle : FinHypergraph (Fin 3)).IsProperGradientField
      PreAbstractSimplicialComplex.cyclicTrianglePairing ∧
    ¬ ∃ fBar : Finset (Fin 3) → ℝ,
      PreAbstractSimplicialComplex.hollowTriangle.IsDiscreteMorse fBar ∧
      PreAbstractSimplicialComplex.hollowTriangle.gradField fBar =
        PreAbstractSimplicialComplex.cyclicTrianglePairing :=
  ⟨isProperGradientField_of_isCodimOnePairing
      PreAbstractSimplicialComplex.isCodimOnePairing_cyclicTrianglePairing,
    PreAbstractSimplicialComplex.not_exists_isDiscreteMorse_gradField_eq_cyclicTrianglePairing⟩

end RestrictionsAndExtensions
end FinHypergraph

end Papers.arxiv_2108_02384

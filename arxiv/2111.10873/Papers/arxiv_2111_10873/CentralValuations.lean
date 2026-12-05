module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaodong Jia, Michael Mislove, Vladimir
   Zamdzhiev, "The Central Valuations Monad", arXiv:2111.10873,
   https://arxiv.org/abs/2111.10873, DOI: https://doi.org/10.4230/LIPIcs.CALCO.2021.18. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_10873.ProductFubini

/-!
# Central Valuations $\mathcal{Z}D$, Simple and Minimal Valuations, and Kleisli Closure

This module formalizes Definition 1, the valuation hierarchy
$\mathcal{S}D \subseteq \mathcal{M}D \subseteq \mathcal{Z}D \subseteq \mathcal{V}D$, and the
Kleisli closure of central valuations from Section 1 and Section 2 of Xiaodong Jia, Michael
Mislove, and Vladimir Zamdzhiev, *The Central Valuations Monad* (`arXiv:2111.10873v1`, CALCO 2021):

- **Definition 1** (`IsCentralValuation`, `centralValuations`, `CentralValuation`): a
  subprobability valuation $\nu \in \mathcal{V}D$ on a dcpo $D$ is *central* if for every dcpo $E$,
  every valuation $\mu \in \mathcal{V}E$, and every Scott-continuous function
  $h : D \times E \to [0, 1]$,
  $$\int_{x \in D} \int_{y \in E} h(x, y)\, d\mu\, d\nu =
    \int_{y \in E} \int_{x \in D} h(x, y)\, d\nu\, d\mu.$$
- **Sub-dcpo structure and hierarchy** (Section 1, line 138; Section 2, lines 155–156, 176–177):
  Dirac valuations (`isCentralValuation_unit`) and simple valuations $\mathcal{S}D$
  (`simpleValuationOfFinset`, `IsSimpleValuation`, `simpleValuations`,
  `isCentralValuation_of_isSimpleValuation`) are central, $\mathcal{Z}D$ is closed under directed
  suprema (`isCentralValuation_of_isLUB`, `CentralValuation.instIsDirectedComplete`), and
  $\mathcal{S}D \subseteq \mathcal{M}D \subseteq \mathcal{Z}D \subseteq \mathcal{V}D$
  (`simpleValuations_subset_minimalValuations`, `minimalValuations_subset_centralValuations`).
- **Kleisli closure (Theorem 2, lines 162–170)** (`centralUnit`, `isCentralValuation_kleisli`,
  `centralKleisli`, `centralMap`, `centralKleisli_centralUnit_right`,
  `centralKleisli_centralUnit_left`, `centralKleisli_comp`): the unit $\eta_D$, Kleisli extension
  $f^\dagger$, and functorial action $\mathcal{V}(g)$ (co)restrict to $\mathcal{Z}$.

## Main declarations

- `Papers.arxiv_2111_10873.IsCentralValuation`, `Papers.arxiv_2111_10873.centralValuations`,
  `Papers.arxiv_2111_10873.CentralValuation`: Definition 1 ($\mathcal{Z}D$).
- `Papers.arxiv_2111_10873.simpleValuationOfFinset`,
  `Papers.arxiv_2111_10873.simpleValuations`, `Papers.arxiv_2111_10873.minimalValuations`,
  `Papers.arxiv_2111_10873.simpleValuations_subset_minimalValuations`,
  `Papers.arxiv_2111_10873.minimalValuations_subset_centralValuations`: simple and minimal
  valuations and the inclusion hierarchy $\mathcal{S}D \subseteq \mathcal{M}D \subseteq
  \mathcal{Z}D$.
- `Papers.arxiv_2111_10873.centralUnit`, `Papers.arxiv_2111_10873.isCentralValuation_kleisli`,
  `Papers.arxiv_2111_10873.centralKleisli`, `Papers.arxiv_2111_10873.centralMap`: (co)restricted
  monad operations and Kleisli laws on $\mathcal{Z}$.

## Source correspondence

- `Cental-valuations.tex`:
  - Section 1, line 138: simple valuations $\mathcal{S}D$ and minimal valuations $\mathcal{M}D$.
  - Section 2, Definition 1, lines 149–153: central valuations $\mathcal{Z}D$.
  - Section 2, lines 155–156: $\mathcal{S}D \subseteq \mathcal{Z}D$ and directed-supremum closure
    of $\mathcal{Z}D$.
  - Section 2, Theorem 2, lines 158–170: (co)restriction of unit and Kleisli extension to
    $\mathcal{Z}$.
  - Section 2, lines 176–177: $\mathcal{S}D \subseteq \mathcal{M}D \subseteq \mathcal{Z}D \subseteq
    \mathcal{V}D$.

## Formalization Notes

None.
-/

@[expose] public section

open Set Filter TopologicalSpace MeasureTheory
open scoped Topology unitInterval

namespace Papers.arxiv_2111_10873

universe u v w

/-! ### Separate vs. Joint Scott-Continuity on Product Preorders -/

section ProductScottContinuity

variable {C : Type u} {E : Type v} {P : Type w} [Preorder C] [Preorder E] [Preorder P]

/-- For fixed `x : C`, the section `y ↦ (x, y)` is Scott-continuous from `E` to `C × E`. -/
theorem scottContinuous_prodMk_left (x : C) :
    ScottContinuous (fun y : E ↦ (x, y)) := by
  intro S hSne _ a halub
  refine ⟨?_, fun b hb ↦ ⟨?_, halub.2 fun s hs ↦ (hb ⟨s, hs, rfl⟩).2⟩⟩
  · rintro _ ⟨s, hsS, rfl⟩
    exact ⟨le_rfl, halub.1 hsS⟩
  · obtain ⟨s₀, hs₀⟩ := hSne
    exact (hb ⟨s₀, hs₀, rfl⟩).1

/-- For fixed `y : E`, the section `x ↦ (x, y)` is Scott-continuous from `C` to `C × E`. -/
theorem scottContinuous_prodMk_right (y : E) :
    ScottContinuous (fun x : C ↦ (x, y)) := by
  intro S hSne _ a halub
  refine ⟨?_, fun b hb ↦ ⟨halub.2 fun s hs ↦ (hb ⟨s, hs, rfl⟩).1, ?_⟩⟩
  · rintro _ ⟨s, hsS, rfl⟩
    exact ⟨halub.1 hsS, le_rfl⟩
  · obtain ⟨s₀, hs₀⟩ := hSne
    exact (hb ⟨s₀, hs₀, rfl⟩).2

/-- A function `H : C × E → P` into a preorder `P` that is Scott-continuous in each argument
separately is jointly Scott-continuous on `C × E`. -/
theorem scottContinuous_prod_of_scottContinuous_sep {H : C × E → P}
    (h1 : ∀ y : E, ScottContinuous (fun t : C ↦ H (t, y)))
    (h2 : ∀ t : C, ScottContinuous (fun y : E ↦ H (t, y))) :
    ScottContinuous H := by
  have hmono : Monotone H := by
    rintro ⟨t₁, y₁⟩ ⟨t₂, y₂⟩ ⟨ht, hy⟩
    exact ((h2 t₁).monotone hy).trans ((h1 y₂).monotone ht)
  intro S hSne hSdir p₀ hp₀
  refine ⟨?_, ?_⟩
  · rintro _ ⟨p, hpS, rfl⟩
    exact hmono (hp₀.1 hpS)
  · intro b hb
    have hS1_ne : (Prod.fst '' S).Nonempty := hSne.image Prod.fst
    have hS2_ne : (Prod.snd '' S).Nonempty := hSne.image Prod.snd
    have hS1_dir : DirectedOn (· ≤ ·) (Prod.fst '' S) := by
      rintro _ ⟨p₁, hp₁, rfl⟩ _ ⟨p₂, hp₂, rfl⟩
      obtain ⟨p₃, hp₃, h₁₃, h₂₃⟩ := hSdir p₁ hp₁ p₂ hp₂
      exact ⟨p₃.1, ⟨p₃, hp₃, rfl⟩, h₁₃.1, h₂₃.1⟩
    have hS2_dir : DirectedOn (· ≤ ·) (Prod.snd '' S) := by
      rintro _ ⟨p₁, hp₁, rfl⟩ _ ⟨p₂, hp₂, rfl⟩
      obtain ⟨p₃, hp₃, h₁₃, h₂₃⟩ := hSdir p₁ hp₁ p₂ hp₂
      exact ⟨p₃.2, ⟨p₃, hp₃, rfl⟩, h₁₃.2, h₂₃.2⟩
    have hS1_lub : IsLUB (Prod.fst '' S) p₀.1 := by
      refine ⟨?_, ?_⟩
      · rintro _ ⟨p, hpS, rfl⟩
        exact (hp₀.1 hpS).1
      · intro c hc
        have hub : (c, p₀.2) ∈ upperBounds S := fun p hpS ↦
          ⟨hc ⟨p, hpS, rfl⟩, (hp₀.1 hpS).2⟩
        exact (hp₀.2 hub).1
    have hS2_lub : IsLUB (Prod.snd '' S) p₀.2 := by
      refine ⟨?_, ?_⟩
      · rintro _ ⟨p, hpS, rfl⟩
        exact (hp₀.1 hpS).2
      · intro d hd
        have hub : (p₀.1, d) ∈ upperBounds S := fun p hpS ↦
          ⟨(hp₀.1 hpS).1, hd ⟨p, hpS, rfl⟩⟩
        exact (hp₀.2 hub).2
    have hstep1 : ∀ p₁ ∈ S, H (p₁.1, p₀.2) ≤ b := by
      intro p₁ hp₁
      have hlub2 := h2 p₁.1 hS2_ne hS2_dir hS2_lub
      refine hlub2.2 ?_
      rintro _ ⟨_, ⟨p₂, hp₂, rfl⟩, rfl⟩
      obtain ⟨p₃, hp₃, h₁₃, h₂₃⟩ := hSdir p₁ hp₁ p₂ hp₂
      have hle : (p₁.1, p₂.2) ≤ p₃ := ⟨h₁₃.1, h₂₃.2⟩
      exact (hmono hle).trans (hb ⟨p₃, hp₃, rfl⟩)
    have hlub1 := h1 p₀.2 hS1_ne hS1_dir hS1_lub
    refine hlub1.2 ?_
    rintro _ ⟨_, ⟨p₁, hp₁, rfl⟩, rfl⟩
    exact hstep1 p₁ hp₁

end ProductScottContinuity

/-! ### Definition 1: Central Valuations and Sub-DCPO Structure -/

section CentralValuationsDef

/-- **Definition 1** (Section 2, lines 149–153): A subprobability valuation $\nu \in \mathcal{V}D$
on a dcpo $D$ is called a *central valuation* if for any dcpo $E$, any valuation
$\mu \in \mathcal{V}E$, and any Scott-continuous function $h : D \times E \to [0, 1]$,
$$\int_{x \in D} \int_{y \in E} h(x, y)\, d\mu\, d\nu =
  \int_{y \in E} \int_{x \in D} h(x, y)\, d\nu\, d\mu.$$ -/
def IsCentralValuation {D : Type u} [Preorder D] (ν : DcpoValuation D) : Prop :=
  ∀ (E : Type u) [PartialOrder E] [Order.IsDirectedComplete E]
    (μ : DcpoValuation E) {h : D × E → I},
    ScottContinuous h →
    dcpoIntegral ν (fun x : D ↦ dcpoIntegral μ (fun y : E ↦ h (x, y))) =
      dcpoIntegral μ (fun y : E ↦ dcpoIntegral ν (fun x : D ↦ h (x, y)))

/-- The set $\mathcal{Z}D$ of all central valuations on a dcpo $D$ (Definition 1, line 152). -/
def centralValuations (D : Type u) [Preorder D] : Set (DcpoValuation D) :=
  {ν : DcpoValuation D | IsCentralValuation ν}

/-- The type $\mathcal{Z}D$ of central valuations on a dcpo $D$, equipped with the induced
stochastic order from $\mathcal{V}D$. -/
abbrev CentralValuation (D : Type u) [Preorder D] : Type u :=
  {ν : DcpoValuation D // IsCentralValuation ν}

@[simp]
theorem mem_centralValuations_iff {D : Type u} [Preorder D] (ν : DcpoValuation D) :
    ν ∈ centralValuations D ↔ IsCentralValuation ν :=
  Iff.rfl

/-- The zero valuation `⊥` is a central valuation. -/
theorem isCentralValuation_bot (D : Type u) [Preorder D] :
    IsCentralValuation (⊥ : DcpoValuation D) := by
  intro E _ _ μ h _
  rw [dcpoIntegral_def, dcpoIntegral_def, choquetIntegral_bot_left]
  have hzero :
      ((fun y : E ↦ dcpoIntegral (⊥ : DcpoValuation D) (fun x : D ↦ h (x, y))) ∘
        Topology.WithScott.ofScott) = fun _ ↦ 0 := by
    ext y
    simp [dcpoIntegral_def]
  rw [hzero, choquetIntegral_zero]

/-- Every Dirac valuation $\eta_D(x) = \delta_x$ is a central valuation (Theorem 2, line 162). -/
theorem isCentralValuation_unit (D : Type u) [Preorder D] (x : D) :
    IsCentralValuation (unit D x) := by
  intro E _ _ μ h hh
  have hx : ScottContinuous (fun d : D ↦ dcpoIntegral μ (fun y : E ↦ h (d, y))) :=
    scottContinuous_dcpoIntegral_fst μ hh
  rw [dcpoIntegral_unit hx x]
  refine congrArg (dcpoIntegral μ) (funext fun y ↦ ?_)
  have hy : ScottContinuous (fun d : D ↦ h (d, y)) :=
    (scottContinuous_prodMk_right y).comp hh
  exact (dcpoIntegral_unit hy x).symm

/-- Central valuations are closed under directed suprema in the stochastic order (Section 2,
line 155). -/
theorem isCentralValuation_of_isLUB {D : Type u} [Preorder D] {S : Set (DcpoValuation D)}
    (hSne : S.Nonempty) (hSdir : DirectedOn (· ≤ ·) S)
    (hS : ∀ ν ∈ S, IsCentralValuation ν) {ν₀ : DcpoValuation D} (hν₀ : IsLUB S ν₀) :
    IsCentralValuation ν₀ := by
  intro E _ _ μ h hh
  have hlub_left :
      IsLUB
        ((fun ν : DcpoValuation D ↦
            dcpoIntegral ν (fun x : D ↦ dcpoIntegral μ (fun y : E ↦ h (x, y)))) '' S)
        (dcpoIntegral ν₀ (fun x : D ↦ dcpoIntegral μ (fun y : E ↦ h (x, y)))) :=
    scottContinuous_dcpoIntegral_left _ hSne hSdir hν₀
  have hH_lsc : ∀ ν ∈ S, ScottContinuous (fun y : E ↦ dcpoIntegral ν (fun x : D ↦ h (x, y))) :=
    fun ν _ ↦ scottContinuous_dcpoIntegral_snd ν hh
  have hH_lub :
      ∀ y : E,
        IsLUB ((fun ν : DcpoValuation D ↦ dcpoIntegral ν (fun x : D ↦ h (x, y))) '' S)
          (dcpoIntegral ν₀ (fun x : D ↦ h (x, y))) :=
    fun y ↦ scottContinuous_dcpoIntegral_left (fun x : D ↦ h (x, y)) hSne hSdir hν₀
  have hlub_right :
      IsLUB
        ((fun ν : DcpoValuation D ↦
            dcpoIntegral μ (fun y : E ↦ dcpoIntegral ν (fun x : D ↦ h (x, y)))) '' S)
        (dcpoIntegral μ (fun y : E ↦ dcpoIntegral ν₀ (fun x : D ↦ h (x, y)))) :=
    (isLUB_dcpoIntegral_of_directed (α := DcpoValuation D) (S := S) (· ≤ ·) hSne hSdir
      (fun ν y ↦ dcpoIntegral ν (fun x : D ↦ h (x, y)))
      (fun _ _ _ _ hle _ ↦ dcpoIntegral_mono hle le_rfl)
      hH_lsc hH_lub μ).2
  have himg :
      ((fun ν : DcpoValuation D ↦
          dcpoIntegral ν (fun x : D ↦ dcpoIntegral μ (fun y : E ↦ h (x, y)))) '' S) =
      ((fun ν : DcpoValuation D ↦
          dcpoIntegral μ (fun y : E ↦ dcpoIntegral ν (fun x : D ↦ h (x, y)))) '' S) := by
    ext z
    simp only [mem_image]
    refine ⟨?_, ?_⟩
    · rintro ⟨ν, hνS, rfl⟩
      exact ⟨ν, hνS, (hS ν hνS E μ hh).symm⟩
    · rintro ⟨ν, hνS, rfl⟩
      exact ⟨ν, hνS, hS ν hνS E μ hh⟩
  rw [himg] at hlub_left
  exact hlub_left.unique hlub_right

namespace CentralValuation

variable {D : Type u} [Preorder D]

instance instOrderBot : OrderBot (CentralValuation D) where
  bot := ⟨⊥, isCentralValuation_bot D⟩
  bot_le ν := (bot_le : (⊥ : DcpoValuation D) ≤ ν.1)

/-- For each dcpo `D`, `CentralValuation D` ($\mathcal{Z}D$) is a directed-complete partial order
(sub-dcpo of $\mathcal{V}D$, Section 2, lines 155–156). -/
instance instIsDirectedComplete : Order.IsDirectedComplete (CentralValuation D) where
  exists_isLUB S hSne hSdir := by
    have hSne' : (Subtype.val '' S).Nonempty := hSne.image Subtype.val
    have hSdir' : DirectedOn (· ≤ ·) (Subtype.val '' S) := by
      rintro _ ⟨ν₁, h₁, rfl⟩ _ ⟨ν₂, h₂, rfl⟩
      obtain ⟨ν₃, h₃, hle₁, hle₂⟩ := hSdir ν₁ h₁ ν₂ h₂
      exact ⟨ν₃.1, ⟨ν₃, h₃, rfl⟩, hle₁, hle₂⟩
    let ν₀ : DcpoValuation D := Valuation.directedSupValuation (Subtype.val '' S) hSne' hSdir'
    have hν₀_lub : IsLUB (Subtype.val '' S) ν₀ :=
      Valuation.isLUB_directedSupValuation hSne' hSdir'
    have hν₀_central : IsCentralValuation ν₀ :=
      isCentralValuation_of_isLUB hSne' hSdir'
        (by rintro _ ⟨ν, _, rfl⟩; exact ν.2) hν₀_lub
    refine ⟨⟨ν₀, hν₀_central⟩, ⟨?_, ?_⟩⟩
    · intro ν hν
      exact hν₀_lub.1 ⟨ν, hν, rfl⟩
    · intro b hb
      exact hν₀_lub.2 (by rintro _ ⟨ν, hν, rfl⟩; exact hb hν)

/-- The inclusion $\mathcal{Z}D \hookrightarrow \mathcal{V}D$ is Scott-continuous. -/
theorem scottContinuous_coe :
    ScottContinuous (Subtype.val : CentralValuation D → DcpoValuation D) := by
  intro S hSne hSdir ν₀ hν₀
  have hSne' : (Subtype.val '' S).Nonempty := hSne.image Subtype.val
  have hSdir' : DirectedOn (· ≤ ·) (Subtype.val '' S) := by
    rintro _ ⟨ν₁, h₁, rfl⟩ _ ⟨ν₂, h₂, rfl⟩
    obtain ⟨ν₃, h₃, hle₁, hle₂⟩ := hSdir ν₁ h₁ ν₂ h₂
    exact ⟨ν₃.1, ⟨ν₃, h₃, rfl⟩, hle₁, hle₂⟩
  have h1 :
      IsLUB (Subtype.val '' S)
        (Valuation.directedSupValuation (Subtype.val '' S) hSne' hSdir') :=
    Valuation.isLUB_directedSupValuation hSne' hSdir'
  have hcentral :
      IsCentralValuation (Valuation.directedSupValuation (Subtype.val '' S) hSne' hSdir') :=
    isCentralValuation_of_isLUB hSne' hSdir' (by rintro _ ⟨ν, _, rfl⟩; exact ν.2) h1
  let supZ : CentralValuation D :=
    ⟨Valuation.directedSupValuation (Subtype.val '' S) hSne' hSdir', hcentral⟩
  have hsupZ : IsLUB S supZ :=
    ⟨fun ν hν ↦ h1.1 ⟨ν, hν, rfl⟩,
      fun b hb ↦ h1.2 (by rintro _ ⟨ν, hν, rfl⟩; exact hb hν)⟩
  have heq : ν₀ = supZ := hν₀.unique hsupZ
  rw [heq]
  exact h1

/-- A map `f : C → CentralValuation D` is Scott-continuous if and only if
`Subtype.val ∘ f : C → DcpoValuation D` is Scott-continuous (Theorem 2, line 164). -/
theorem scottContinuous_iff_coe {C : Type*} [Preorder C] {f : C → CentralValuation D} :
    ScottContinuous f ↔ ScottContinuous (fun x : C ↦ (f x : DcpoValuation D)) := by
  refine ⟨fun hf ↦ hf.comp scottContinuous_coe, fun hf S hSne hSdir x₀ hx₀ ↦ ?_⟩
  have hlub := hf hSne hSdir hx₀
  refine ⟨?_, ?_⟩
  · rintro _ ⟨x, hxS, rfl⟩
    exact hlub.1 ⟨x, hxS, rfl⟩
  · intro b hb
    exact hlub.2 (by rintro _ ⟨x, hxS, rfl⟩; exact hb ⟨x, hxS, rfl⟩)

end CentralValuation

end CentralValuationsDef

/-! ### Simple Valuations $\mathcal{S}D$, Minimal Valuations $\mathcal{M}D$, and the Hierarchy -/

section SimpleAndMinimalValuations

variable {D : Type u} [Preorder D]

/-- Simple subprobability valuation $\sum_{a \in A} r_a \delta_a \in \mathcal{V}D$ determined by a
finite subset `A : Finset D` and weights `r : D → unitInterval` with
`∑ a ∈ A, (r a : ℝ) ≤ 1` (Section 1, line 138). -/
noncomputable def simpleValuationOfFinset (A : Finset D) (r : D → I)
    (hr : ∑ a ∈ A, (r a : ℝ) ≤ 1) : DcpoValuation D where
  toFun U :=
    ⟨∑ a ∈ A, (r a : ℝ) * (unit D a U : ℝ),
      Finset.sum_nonneg fun a _ ↦ mul_nonneg (r a).2.1 ((unit D a).apply_nonneg U),
      (Finset.sum_le_sum fun a _ ↦
        mul_le_of_le_one_right (r a).2.1 ((unit D a).apply_le_one U)).trans hr⟩
  strict' := by
    ext
    simp
  modular' U V := by
    change (∑ a ∈ A, (r a : ℝ) * (unit D a U : ℝ)) +
        (∑ a ∈ A, (r a : ℝ) * (unit D a V : ℝ)) =
      (∑ a ∈ A, (r a : ℝ) * (unit D a (U ⊔ V) : ℝ)) +
        (∑ a ∈ A, (r a : ℝ) * (unit D a (U ⊓ V) : ℝ))
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hmod := (unit D a).modular U V
    linear_combination (r a : ℝ) * hmod
  scottContinuous' := by
    intro S hSne hSdir U₀ hU₀
    refine ⟨?_, ?_⟩
    · rintro _ ⟨U, hUS, rfl⟩
      rw [← Subtype.coe_le_coe]
      exact Finset.sum_le_sum fun a _ ↦
        mul_le_mul_of_nonneg_left ((unit D a).apply_mono (hU₀.1 hUS)) (r a).2.1
    · intro b hb
      rw [← Subtype.coe_le_coe]
      have hterm_lub :
          ∀ a ∈ A,
            IsLUB ((fun U : Opens (Topology.WithScott D) ↦ (r a : ℝ) * (unit D a U : ℝ)) '' S)
              ((r a : ℝ) * (unit D a U₀ : ℝ)) := by
        intro a _
        have ha_lub :
            IsLUB ((fun U : Opens (Topology.WithScott D) ↦ (unit D a U : ℝ)) '' S)
              (unit D a U₀ : ℝ) := by
          rw [hU₀.sSup_eq.symm]
          exact (unit D a).isLUB_real_image_of_directedOn hSne hSdir
        refine ⟨?_, ?_⟩
        · rintro _ ⟨U, hUS, rfl⟩
          exact mul_le_mul_of_nonneg_left (ha_lub.1 ⟨U, hUS, rfl⟩) (r a).2.1
        · intro c hc
          by_cases hra : (r a : ℝ) = 0
          · rw [hra, zero_mul]
            obtain ⟨U₁, hU₁⟩ := hSne
            have h0 : (0 : ℝ) = (r a : ℝ) * (unit D a U₁ : ℝ) := by rw [hra, zero_mul]
            rw [h0]
            exact hc ⟨U₁, hU₁, rfl⟩
          · have hrapos : 0 < (r a : ℝ) := lt_of_le_of_ne (r a).2.1 (Ne.symm hra)
            rw [← le_div_iff₀' hrapos]
            refine ha_lub.2 ?_
            rintro _ ⟨U, hUS, rfl⟩
            rw [le_div_iff₀' hrapos]
            exact hc ⟨U, hUS, rfl⟩
      have hsum_lub :=
        isLUB_finset_sum_of_directed (· ≤ ·) hSne hSdir A
          (fun U a ↦ (r a : ℝ) * (unit D a U : ℝ))
          (fun a _ _ _ _ _ hUV ↦
            mul_le_mul_of_nonneg_left ((unit D a).apply_mono hUV) (r a).2.1)
          (fun a ↦ (r a : ℝ) * (unit D a U₀ : ℝ))
          hterm_lub
      refine hsum_lub.2 ?_
      rintro _ ⟨U, hUS, rfl⟩
      exact Subtype.coe_le_coe.mpr (hb ⟨U, hUS, rfl⟩)

@[simp]
theorem coe_simpleValuationOfFinset_apply (A : Finset D) (r : D → I)
    (hr : ∑ a ∈ A, (r a : ℝ) ≤ 1) (U : Opens (Topology.WithScott D)) :
    (simpleValuationOfFinset A r hr U : ℝ) = ∑ a ∈ A, (r a : ℝ) * (unit D a U : ℝ) :=
  rfl

/-- Choquet integral against a simple valuation $\sum_{a \in A} r_a \delta_a$: for any
Scott-continuous map `g : D → unitInterval`,
$$\int_{x \in D} g(x)\, d\left(\sum_{a \in A} r_a \delta_a\right) = \sum_{a \in A} r_a g(a).$$ -/
theorem dcpoIntegral_simpleValuationOfFinset (A : Finset D) (r : D → I)
    (hr : ∑ a ∈ A, (r a : ℝ) ≤ 1) {g : D → I} (hg : ScottContinuous g) :
    (dcpoIntegral (simpleValuationOfFinset A r hr) g : ℝ) =
      ∑ a ∈ A, (r a : ℝ) * (g a : ℝ) := by
  classical
  induction A using Finset.induction with
  | empty =>
    rw [coe_dcpoIntegral]
    simp
  | insert a A ha ih =>
    have hrA : ∑ b ∈ A, (r b : ℝ) ≤ 1 := by
      have h1 : (r a : ℝ) + ∑ b ∈ A, (r b : ℝ) ≤ 1 := by
        simpa [Finset.sum_insert ha] using hr
      linarith [(r a).2.1]
    rw [Finset.sum_insert ha, ← ih hrA, coe_dcpoIntegral, coe_dcpoIntegral]
    have hfun :
        (fun t : ℝ ↦
          (simpleValuationOfFinset (insert a A) r hr
            (upperLevelOpen (g ∘ Topology.WithScott.ofScott) t) : ℝ)) =
        fun t : ℝ ↦
          (r a : ℝ) *
            (unit D a (upperLevelOpen (g ∘ Topology.WithScott.ofScott) t) : ℝ) +
          (simpleValuationOfFinset A r hrA
            (upperLevelOpen (g ∘ Topology.WithScott.ofScott) t) : ℝ) := by
      ext t
      exact Finset.sum_insert ha
    rw [hfun,
      intervalIntegral.integral_add
        ((intervalIntegrable_survival (unit D a)
          (g ∘ Topology.WithScott.ofScott) 0 1).const_mul (r a : ℝ))
        (intervalIntegrable_survival (simpleValuationOfFinset A r hrA)
          (g ∘ Topology.WithScott.ofScott) 0 1),
      intervalIntegral.integral_const_mul]
    have ha_int := congrArg (fun z : I ↦ (z : ℝ)) (dcpoIntegral_unit hg a)
    rw [coe_dcpoIntegral] at ha_int
    rw [ha_int]

/-- Every simple valuation `simpleValuationOfFinset A r hr` is a central valuation (Section 2,
line 155). -/
theorem isCentralValuation_simpleValuationOfFinset (A : Finset D) (r : D → I)
    (hr : ∑ a ∈ A, (r a : ℝ) ≤ 1) :
    IsCentralValuation (simpleValuationOfFinset A r hr) := by
  intro E _ _ μ h hh
  ext
  have hg_sc : ScottContinuous (fun x : D ↦ dcpoIntegral μ (fun y : E ↦ h (x, y))) :=
    scottContinuous_dcpoIntegral_fst μ hh
  rw [dcpoIntegral_simpleValuationOfFinset A r hr hg_sc]
  let term : D → E → I := fun a y ↦ r a * h (a, y)
  have hterm_sc : ∀ a ∈ A, ScottContinuous (term a) := by
    intro a _
    rw [scottContinuous_unitInterval_iff_lowerSemicontinuous,
      lowerSemicontinuous_iff_isOpen_preimage]
    intro t
    have ha_lsc :
        LowerSemicontinuous ((fun y : E ↦ h (a, y)) ∘ Topology.WithScott.ofScott) :=
      scottContinuous_unitInterval_iff_lowerSemicontinuous.mp
        ((scottContinuous_prodMk_left a).comp hh)
    by_cases hra : (r a : ℝ) = 0
    · have heq : (term a ∘ Topology.WithScott.ofScott) ⁻¹' Set.Ioi t = ∅ := by
        ext y
        simp only [mem_preimage, Function.comp_apply, mem_Ioi, ← Subtype.coe_lt_coe, term,
          Set.Icc.coe_mul, hra, zero_mul, mem_empty_iff_false, iff_false, not_lt]
        exact t.2.1
      rw [heq]
      exact isOpen_empty
    · have hrapos : 0 < (r a : ℝ) := lt_of_le_of_ne (r a).2.1 (Ne.symm hra)
      have heq :
          (term a ∘ Topology.WithScott.ofScott) ⁻¹' Set.Ioi t =
            {y : Topology.WithScott E |
              (t : ℝ) / (r a : ℝ) < (h (a, Topology.WithScott.ofScott y) : ℝ)} := by
        ext y
        simp only [mem_preimage, Function.comp_apply, mem_Ioi, ← Subtype.coe_lt_coe, term,
          Set.Icc.coe_mul, mem_ofPred_eq]
        exact (div_lt_iff₀' hrapos).symm
      rw [heq]
      exact isOpen_gt_real_of_lowerSemicontinuous ha_lsc ((t : ℝ) / (r a : ℝ))
  have hs_eq :
      ∀ y : E,
        (dcpoIntegral (simpleValuationOfFinset A r hr) (fun x : D ↦ h (x, y)) : ℝ) =
          ∑ a ∈ A, (term a y : ℝ) := by
    intro y
    have hy_sc : ScottContinuous (fun x : D ↦ h (x, y)) :=
      (scottContinuous_prodMk_right y).comp hh
    rw [dcpoIntegral_simpleValuationOfFinset A r hr hy_sc]
    rfl
  rw [dcpoIntegral_finset_sum μ A term hterm_sc hs_eq]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have ha_sc : ScottContinuous (fun y : E ↦ h (a, y)) :=
    (scottContinuous_prodMk_left a).comp hh
  exact (dcpoIntegral_smul μ (r a) ha_sc).symm

/-- Predicate characterizing simple valuations $\mathcal{S}D$ on a dcpo $D$ (Section 1,
line 138). -/
def IsSimpleValuation (ν : DcpoValuation D) : Prop :=
  ∃ (A : Finset D) (r : D → I) (hr : ∑ a ∈ A, (r a : ℝ) ≤ 1),
    ν = simpleValuationOfFinset A r hr

/-- The set $\mathcal{S}D$ of simple valuations on a dcpo $D$ (Section 1, line 138). -/
def simpleValuations (P : Type u) [Preorder P] : Set (DcpoValuation P) :=
  {ν : DcpoValuation P | IsSimpleValuation ν}

/-- Every simple valuation is a central valuation: $\mathcal{S}D \subseteq \mathcal{Z}D$
(Section 2, lines 155–156). -/
theorem isCentralValuation_of_isSimpleValuation {ν : DcpoValuation D}
    (hν : IsSimpleValuation ν) : IsCentralValuation ν := by
  rcases hν with ⟨A, r, hr, rfl⟩
  exact isCentralValuation_simpleValuationOfFinset A r hr

theorem simpleValuations_subset_centralValuations (P : Type u) [Preorder P] :
    simpleValuations P ⊆ centralValuations P :=
  fun _ hν ↦ isCentralValuation_of_isSimpleValuation hν

/-- A subset `S` of a dcpo `P` is a *sub-dcpo* if it is closed under directed suprema. -/
def IsSubDcpo {P : Type*} [Preorder P] (S : Set P) : Prop :=
  ∀ ⦃T : Set P⦄ ⦃u : P⦄, T ⊆ S → T.Nonempty → DirectedOn (· ≤ ·) T → IsLUB T u → u ∈ S

/-- For every dcpo `D`, $\mathcal{Z}D$ is a sub-dcpo of $\mathcal{V}D$
(Section 2, lines 155–156). -/
theorem isSubDcpo_centralValuations (P : Type u) [Preorder P] :
    IsSubDcpo (centralValuations P) :=
  fun _ _ hTS hTne hTdir hTu ↦ isCentralValuation_of_isLUB hTne hTdir (fun _ hν ↦ hTS hν) hTu

/-- The sub-dcpo $\mathcal{M}D$ of *minimal valuations* on a dcpo $D$, defined as the intersection
of all sub-dcpos of $\mathcal{V}D$ containing $\mathcal{S}D$ (Section 1, line 138). -/
def minimalValuations (P : Type u) [Preorder P] : Set (DcpoValuation P) :=
  ⋂₀ {S : Set (DcpoValuation P) | simpleValuations P ⊆ S ∧ IsSubDcpo S}

/-- $\mathcal{M}D$ is a sub-dcpo of $\mathcal{V}D$. -/
theorem isSubDcpo_minimalValuations (P : Type u) [Preorder P] :
    IsSubDcpo (minimalValuations P) := by
  intro T u hTS hTne hTdir hTu
  rw [minimalValuations, mem_sInter]
  rintro S ⟨hS_simple, hS_sub⟩
  exact hS_sub (fun _ hν ↦ mem_sInter.mp (hTS hν) S ⟨hS_simple, hS_sub⟩) hTne hTdir hTu

/-- Hierarchy inclusion $\mathcal{S}D \subseteq \mathcal{M}D$ (Section 1, line 138 and Section 2,
line 177). -/
theorem simpleValuations_subset_minimalValuations (P : Type u) [Preorder P] :
    simpleValuations P ⊆ minimalValuations P := by
  intro ν hν
  rw [minimalValuations, mem_sInter]
  rintro S ⟨hS_simple, _⟩
  exact hS_simple hν

/-- Hierarchy inclusion $\mathcal{M}D \subseteq \mathcal{Z}D$ (Section 2, line 177). -/
theorem minimalValuations_subset_centralValuations (P : Type u) [Preorder P] :
    minimalValuations P ⊆ centralValuations P := by
  intro ν hν
  exact mem_sInter.mp hν (centralValuations P)
    ⟨simpleValuations_subset_centralValuations P, isSubDcpo_centralValuations P⟩

end SimpleAndMinimalValuations

/-! ### Theorem 2 (Part 1): Unit, Kleisli Extension, and Functoriality on $\mathcal{Z}$ -/

section CentralKleisliOperations

variable {B C D : Type u} [Preorder B] [Preorder C] [Preorder D]

/-- The monad unit $\eta^{\mathcal{Z}}_D : D \to \mathcal{Z}D$ sending $x \in D$ to the Dirac
valuation $\delta_x$ (Theorem 2, line 162). -/
noncomputable def centralUnit (P : Type u) [Preorder P] (x : P) : CentralValuation P :=
  ⟨unit P x, isCentralValuation_unit P x⟩

@[simp]
theorem coe_centralUnit (P : Type u) [Preorder P] (x : P) :
    (centralUnit P x : DcpoValuation P) = unit P x :=
  rfl

/-- `centralUnit D : D → CentralValuation D` is Scott-continuous. -/
theorem scottContinuous_centralUnit (P : Type u) [Preorder P] :
    ScottContinuous (centralUnit P) :=
  CentralValuation.scottContinuous_iff_coe.mpr (scottContinuous_unit P)

/-- **Theorem 2 (Kleisli Closure of Central Valuations)** (Section 2, lines 164–170): if
$f : C \to \mathcal{V}D$ is Scott-continuous and $f(t) \in \mathcal{Z}D$ for every $t \in C$, then
for every central valuation $\mu \in \mathcal{Z}C$, the Kleisli extension $f^\dagger(\mu)$ is a
central valuation in $\mathcal{Z}D$. -/
theorem isCentralValuation_kleisli {f : C → DcpoValuation D} (hf : ScottContinuous f)
    (hf_central : ∀ t : C, IsCentralValuation (f t)) {μ : DcpoValuation C}
    (hμ_central : IsCentralValuation μ) :
    IsCentralValuation (kleisli f hf μ) := by
  intro F _ _ ν h hh
  have h_curry_y : ∀ y : F, ScottContinuous (fun x : D ↦ h (x, y)) :=
    fun y ↦ (scottContinuous_prodMk_right y).comp hh
  have h_curry_x : ScottContinuous (fun x : D ↦ dcpoIntegral ν (fun y : F ↦ h (x, y))) :=
    scottContinuous_dcpoIntegral_fst ν hh
  have hH_sc :
      ScottContinuous (fun p : C × F ↦ dcpoIntegral (f p.1) (fun x : D ↦ h (x, p.2))) :=
    scottContinuous_prod_of_scottContinuous_sep
      (fun y ↦ hf.comp (scottContinuous_dcpoIntegral_left (fun x : D ↦ h (x, y))))
      (fun t ↦ scottContinuous_dcpoIntegral_snd (f t) hh)
  have h1 :
      dcpoIntegral (kleisli f hf μ) (fun x : D ↦ dcpoIntegral ν (fun y : F ↦ h (x, y))) =
        dcpoIntegral μ
          (fun t : C ↦ dcpoIntegral (f t) (fun x : D ↦ dcpoIntegral ν (fun y : F ↦ h (x, y)))) :=
    dcpoIntegral_kleisli f hf μ h_curry_x
  have h2 :
      dcpoIntegral μ
        (fun t : C ↦ dcpoIntegral (f t) (fun x : D ↦ dcpoIntegral ν (fun y : F ↦ h (x, y)))) =
      dcpoIntegral μ
        (fun t : C ↦ dcpoIntegral ν (fun y : F ↦ dcpoIntegral (f t) (fun x : D ↦ h (x, y)))) :=
    congrArg (dcpoIntegral μ) (funext fun t ↦ hf_central t F ν hh)
  have h3 :
      dcpoIntegral μ
        (fun t : C ↦ dcpoIntegral ν (fun y : F ↦ dcpoIntegral (f t) (fun x : D ↦ h (x, y)))) =
      dcpoIntegral ν
        (fun y : F ↦ dcpoIntegral μ (fun t : C ↦ dcpoIntegral (f t) (fun x : D ↦ h (x, y)))) :=
    hμ_central F ν (h := fun p : C × F ↦ dcpoIntegral (f p.1) (fun x : D ↦ h (x, p.2))) hH_sc
  have h4 :
      dcpoIntegral ν
        (fun y : F ↦ dcpoIntegral μ (fun t : C ↦ dcpoIntegral (f t) (fun x : D ↦ h (x, y)))) =
      dcpoIntegral ν
        (fun y : F ↦ dcpoIntegral (kleisli f hf μ) (fun x : D ↦ h (x, y))) :=
    congrArg (dcpoIntegral ν)
      (funext fun y ↦ (dcpoIntegral_kleisli f hf μ (h_curry_y y)).symm)
  exact h1.trans (h2.trans (h3.trans h4))

/-- Kleisli extension $f^\dagger : \mathcal{Z}C \to \mathcal{Z}D$ on central valuations for a
Scott-continuous map $f : C \to \mathcal{Z}D$ (Theorem 2, lines 164–170). -/
noncomputable def centralKleisli (f : C → CentralValuation D) (hf : ScottContinuous f)
    (μ : CentralValuation C) : CentralValuation D :=
  ⟨kleisli (fun t ↦ (f t : DcpoValuation D))
      (CentralValuation.scottContinuous_iff_coe.mp hf) μ.1,
    isCentralValuation_kleisli (CentralValuation.scottContinuous_iff_coe.mp hf)
      (fun t ↦ (f t).2) μ.2⟩

@[simp]
theorem coe_centralKleisli (f : C → CentralValuation D) (hf : ScottContinuous f)
    (μ : CentralValuation C) :
    (centralKleisli f hf μ : DcpoValuation D) =
      kleisli (fun t ↦ (f t : DcpoValuation D))
        (CentralValuation.scottContinuous_iff_coe.mp hf) μ.1 :=
  rfl

/-- `centralKleisli f hf : CentralValuation C → CentralValuation D` is Scott-continuous. -/
theorem scottContinuous_centralKleisli (f : C → CentralValuation D) (hf : ScottContinuous f) :
    ScottContinuous (centralKleisli f hf) := by
  rw [CentralValuation.scottContinuous_iff_coe]
  exact CentralValuation.scottContinuous_coe.comp
    (scottContinuous_kleisli (fun t ↦ (f t : DcpoValuation D))
      (CentralValuation.scottContinuous_iff_coe.mp hf))

/-- Functorial action $\mathcal{Z}(g) : \mathcal{Z}C \to \mathcal{Z}D$ of a Scott-continuous map
$g : C \to D$, defined by $(\eta^{\mathcal{Z}}_D \circ g)^\dagger$. -/
noncomputable def centralMap (g : C → D) (hg : ScottContinuous g)
    (μ : CentralValuation C) : CentralValuation D :=
  centralKleisli (centralUnit D ∘ g) (hg.comp (scottContinuous_centralUnit D)) μ

@[simp]
theorem coe_centralMap (g : C → D) (hg : ScottContinuous g) (μ : CentralValuation C) :
    (centralMap g hg μ : DcpoValuation D) = map g hg μ.1 := by
  rw [centralMap, coe_centralKleisli, map_eq_kleisli_unit_comp g hg μ.1]
  rfl

/-- `centralMap g hg` is Scott-continuous. -/
theorem scottContinuous_centralMap (g : C → D) (hg : ScottContinuous g) :
    ScottContinuous (centralMap g hg) :=
  scottContinuous_centralKleisli (centralUnit D ∘ g) (hg.comp (scottContinuous_centralUnit D))

/-- Left unit law for $\mathcal{Z}$: $f^\dagger(\eta^{\mathcal{Z}}_C(x)) = f(x)$. -/
@[simp]
theorem centralKleisli_centralUnit_right (f : C → CentralValuation D) (hf : ScottContinuous f)
    (x : C) :
    centralKleisli f hf (centralUnit C x) = f x := by
  apply Subtype.ext
  exact kleisli_unit_right (fun t ↦ (f t : DcpoValuation D))
    (CentralValuation.scottContinuous_iff_coe.mp hf) x

/-- Right unit law for $\mathcal{Z}$: $(\eta^{\mathcal{Z}}_C)^\dagger(\mu) = \mu$. -/
@[simp]
theorem centralKleisli_centralUnit_left (μ : CentralValuation C) :
    centralKleisli (centralUnit C) (scottContinuous_centralUnit C) μ = μ := by
  apply Subtype.ext
  exact kleisli_unit_left μ.1

/-- Associativity law for $\mathcal{Z}$:
$(g^\dagger \circ f)^\dagger(\mu) = g^\dagger(f^\dagger(\mu))$. -/
theorem centralKleisli_comp {f : B → CentralValuation C} (hf : ScottContinuous f)
    {g : C → CentralValuation D} (hg : ScottContinuous g) (μ : CentralValuation B) :
    centralKleisli (centralKleisli g hg ∘ f) (hf.comp (scottContinuous_centralKleisli g hg)) μ =
      centralKleisli g hg (centralKleisli f hf μ) := by
  apply Subtype.ext
  exact kleisli_comp (CentralValuation.scottContinuous_iff_coe.mp hf)
    (CentralValuation.scottContinuous_iff_coe.mp hg) μ.1


end CentralKleisliOperations

end Papers.arxiv_2111_10873

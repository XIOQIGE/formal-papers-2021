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

public import Mathlib.Algebra.BigOperators.Finprod
public import Papers.arxiv_2108_02384.DiscreteMorse
public import TauCeti.AlgebraicTopology.SimplicialComplex.ChainComplex

/-!
# Discrete Gradient Vector Fields on Hypergraphs

This module formalizes Section 4 of Ren, Wang, Wu, and Wu (`arXiv:2108.02384v1`): hypergraph chain
modules $R(\mathcal{H})_n$ and incidence numbers $\langle\partial\beta, \alpha\rangle$, abstract,
semi-proper, and proper discrete gradient vector fields, the induced linear map $R(\mathbb{V})$,
the gradient field $\mathrm{grad}\,f$ of a discrete Morse function, and extensions to
$\Delta\mathcal{H}$.

## Main declarations

- **Hypergraph chains and incidence**: `FinHypergraph.OrderedCell`, `FinHypergraph.Chain`,
  `FinHypergraph.chainIncl`, `FinHypergraph.chainProj`, `FinHypergraph.incidence`.
- **Abstract, semi-proper, and proper gradient fields**: `FinHypergraph.IsDiscreteGradientField`,
  `FinHypergraph.IsSemiProperGradientField`, `FinHypergraph.IsProperGradientField`,
  `FinHypergraph.gradientLinearMap`, `FinHypergraph.isSemiProperGradientField_iff_comp_eq_zero`.
- **Morse gradients and extensions**: `FinHypergraph.gradField`,
  `FinHypergraph.SatisfiesConditionC.isProperGradientField_gradField`,
  `FinHypergraph.SatisfiesConditionC.isFormanGradientField_upperComplex_gradField`,
  `FinHypergraph.IsDiscreteGradientField.mono`, `FinHypergraph.IsProperGradientField.mono`,
  `FinHypergraph.IsProperGradientField.exists_upperComplex_extension`.

## Source correspondence

Coverage of Section 4 (`lines 1283–1680`) of `main.tex`
(`arXiv:2108.02384v1`):
- Hypergraph chains and incidence (`lines 591–595`, `lines 1326–1340`, `lines 1698–1708`):
  `FinHypergraph.OrderedCell`, `FinHypergraph.Chain`, `FinHypergraph.chainIncl`,
  `FinHypergraph.chainProj`, `FinHypergraph.incidence`.
- Abstract gradient fields and $R(\mathbb{V})$ (`lines 1290–1399`, `\label{def-a9}`,
  `\label{def-18rev}`, `\label{def-17rev}`, `line 1320`, `\label{def-lm}`, `\label{le-rev-xxx}`):
  `FinHypergraph.IsCodimOnePairSet`, `FinHypergraph.HasClosedGradientPath`,
  `FinHypergraph.IsDiscreteGradientField`, `FinHypergraph.IsSemiProperGradientField`,
  `FinHypergraph.isSemiProperGradientField_iff`, `FinHypergraph.IsProperGradientField`,
  `FinHypergraph.IsProperGradientField.isSemiProperGradientField`,
  `FinHypergraph.exists_isSemiProperGradientField_not_isProperGradientField`,
  `FinHypergraph.isProperGradientField_of_isFormanGradientField`,
  `FinHypergraph.gradientLinearMap`, `FinHypergraph.gradientLinearMap_single_of_unique`,
  `FinHypergraph.gradientLinearMap_single_eq_zero_of_forall_notMem`,
  `FinHypergraph.isSemiProperGradientField_iff_comp_eq_zero`.
- Gradients of discrete Morse functions (`lines 1404–1527`, `\label{def33333}`, `line 1415`,
  `\label{def3}`, `\label{ex-3.1}`, `line 1473`): `FinHypergraph.gradField`,
  `FinHypergraph.IsDiscreteMorse.isDiscreteGradientField_gradField`,
  `FinHypergraph.IsDiscreteMorse.gradientLinearMap_gradField_single_of_mem`,
  `FinHypergraph.IsDiscreteMorse.gradientLinearMap_gradField_single_eq_zero`,
  `FinHypergraph.gradientLinearMap_example315_v0`,
  `FinHypergraph.gradientLinearMap_example315_v01`,
  `FinHypergraph.gradientLinearMap_comp_example315_v0`,
  `FinHypergraph.gradientLinearMap_comp_example315_ne_zero`,
  `FinHypergraph.not_isSemiProperGradientField_example315`,
  `FinHypergraph.SatisfiesConditionC.isProperGradientField_gradField`,
  `FinHypergraph.SatisfiesConditionC.isFormanGradientField_upperComplex_gradField`.
- Extensions (`lines 1540–1679`, `\label{le-9.1}`, `\label{co-rev-543}`, `\label{co-9.1}`,
  `line 1670`): `FinHypergraph.IsDiscreteGradientField.mono`,
  `FinHypergraph.IsSemiProperGradientField.mono`, `FinHypergraph.IsProperGradientField.mono`,
  `FinHypergraph.IsProperGradientField.upperComplex`,
  `FinHypergraph.gradientLinearMap_upperComplex_comp_chainIncl`,
  `FinHypergraph.gradientLinearMap_upperComplex_single_of_notMem`,
  `FinHypergraph.IsProperGradientField.exists_upperComplex_extension`.

-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2108_02384

universe u v

namespace FinHypergraph

section ChainsAndIncidence

/-- The $n$-hyperedge cells of $\mathcal{H}$: bundled hyperedges of cardinality $n + 1$. -/
abbrev OrderedCell {V : Type u} (H : FinHypergraph V) (n : ℕ) : Type u :=
  {σ : TauCeti.SetLike.Face H // σ.1.card = n + 1}
/-- Two $n$-hyperedge cells with equal underlying vertex sets are equal. -/
@[ext] theorem OrderedCell.ext {V : Type u} {H : FinHypergraph V} {n : ℕ}
    {c d : H.OrderedCell n} (h : c.1.1 = d.1.1) : c = d := Subtype.ext (Subtype.ext h)

/-- Embed an $n$-hyperedge cell of $\mathcal{H}$ into the full simplicial complex $\top$ on $V$. -/
def OrderedCell.toTopCell {V : Type u} {H : FinHypergraph V} {n : ℕ} (c : H.OrderedCell n) :
    AbstractSimplicialComplex.RealizationCell (⊤ : AbstractSimplicialComplex V) n :=
  ⟨⟨c.1.1, TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr (H.nonempty_of_mem c.1.2)⟩, c.2⟩
theorem OrderedCell.toTopCell_def {V : Type u} {H : FinHypergraph V} {n : ℕ}
    (c : H.OrderedCell n) : c.toTopCell =
      ⟨⟨c.1.1, TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr (H.nonempty_of_mem c.1.2)⟩,
        c.2⟩ := rfl
@[simp] theorem OrderedCell.toTopCell_val {V : Type u} {H : FinHypergraph V} {n : ℕ}
    (c : H.OrderedCell n) : c.toTopCell.1.1 = c.1.1 := rfl
/-- `OrderedCell.toTopCell` is injective. -/
theorem OrderedCell.toTopCell_injective {V : Type u} {H : FinHypergraph V} {n : ℕ} :
    Function.Injective (OrderedCell.toTopCell (H := H) (n := n)) :=
  fun _ _ h ↦ OrderedCell.ext (congrArg (fun x ↦ x.1.1) h)

/-- Map $n$-hyperedge cells covariantly along an inclusion $\mathcal{H}' \le \mathcal{H}$. -/
def OrderedCell.mapOfLE {V : Type u} {H' H : FinHypergraph V} (h : H' ≤ H) {n : ℕ}
    (c : H'.OrderedCell n) : H.OrderedCell n := ⟨⟨c.1.1, h c.1.2⟩, c.2⟩
theorem OrderedCell.mapOfLE_def {V : Type u} {H' H : FinHypergraph V} (h : H' ≤ H) {n : ℕ}
    (c : H'.OrderedCell n) : OrderedCell.mapOfLE h c = ⟨⟨c.1.1, h c.1.2⟩, c.2⟩ := rfl
@[simp] theorem OrderedCell.mapOfLE_val {V : Type u} {H' H : FinHypergraph V} (h : H' ≤ H)
    {n : ℕ} (c : H'.OrderedCell n) : (OrderedCell.mapOfLE h c).1.1 = c.1.1 := rfl
/-- `OrderedCell.mapOfLE` is injective. -/
theorem OrderedCell.mapOfLE_injective {V : Type u} {H' H : FinHypergraph V} (h : H' ≤ H)
    {n : ℕ} : Function.Injective (OrderedCell.mapOfLE h (n := n)) :=
  fun _ _ heq ↦ OrderedCell.ext (congrArg (fun x ↦ x.1.1) heq)
@[simp] theorem OrderedCell.toTopCell_mapOfLE {V : Type u} {H' H : FinHypergraph V} (h : H' ≤ H)
    {n : ℕ} (c : H'.OrderedCell n) : (OrderedCell.mapOfLE h c).toTopCell = c.toTopCell := rfl
/-- Over a finite vertex type `V`, `H.OrderedCell n` is finite. -/
instance instFiniteOrderedCell {V : Type u} [Finite V] (H : FinHypergraph V) (n : ℕ) :
    Finite (H.OrderedCell n) := by cases nonempty_fintype V; infer_instance

/-- The free $R$-module $R(\mathcal{H})_n$ generated by the $n$-hyperedges of $\mathcal{H}$. -/
abbrev Chain {V : Type u} (H : FinHypergraph V) (R : Type v) [Semiring R] (n : ℕ) :
    Type (max u v) := H.OrderedCell n →₀ R

/-- Canonical $R$-linear chain inclusion $R(\mathcal{H}')_n \to R(\mathcal{H})_n$. -/
def chainIncl {V : Type u} {H' H : FinHypergraph V} (h : H' ≤ H) (R : Type v) [Semiring R]
    (n : ℕ) : H'.Chain R n →ₗ[R] H.Chain R n := Finsupp.lmapDomain R R (OrderedCell.mapOfLE h)
theorem chainIncl_def {V : Type u} {H' H : FinHypergraph V} (h : H' ≤ H) (R : Type v)
    [Semiring R] (n : ℕ) : chainIncl h R n = Finsupp.lmapDomain R R (OrderedCell.mapOfLE h) := rfl
/-- `chainIncl` is injective. -/
theorem chainIncl_injective {V : Type u} {H' H : FinHypergraph V} (h : H' ≤ H) (R : Type v)
    [Semiring R] (n : ℕ) : Function.Injective (chainIncl h R n) :=
  Finsupp.mapDomain_injective (OrderedCell.mapOfLE_injective h)
@[simp] theorem chainIncl_single {V : Type u} {H' H : FinHypergraph V} (h : H' ≤ H)
    (R : Type v) [Semiring R] (n : ℕ) (c : H'.OrderedCell n) (r : R) :
    chainIncl h R n (Finsupp.single c r) = Finsupp.single (OrderedCell.mapOfLE h c) r :=
  Finsupp.mapDomain_single

/-- Canonical $R$-linear projection $\pi(\mathcal{H}, \mathcal{H}') : R(\mathcal{H})_n \to
R(\mathcal{H}')_n$. -/
def chainProj {V : Type u} (H H' : FinHypergraph V) (R : Type v) [Semiring R] (n : ℕ) :
    H.Chain R n →ₗ[R] H'.Chain R n :=
  Finsupp.linearCombination R fun c : H.OrderedCell n ↦
    ∑ᶠ h : PLift (c.1.1 ∈ H'), Finsupp.single ⟨⟨c.1.1, h.down⟩, c.2⟩ (1 : R)
theorem chainProj_def {V : Type u} (H H' : FinHypergraph V) (R : Type v) [Semiring R] (n : ℕ) :
    chainProj H H' R n = Finsupp.linearCombination R fun c : H.OrderedCell n ↦
      ∑ᶠ h : PLift (c.1.1 ∈ H'), Finsupp.single ⟨⟨c.1.1, h.down⟩, c.2⟩ (1 : R) := rfl
/-- On a basis cell belonging to $\mathcal{H}'$, `chainProj` preserves the basis generator. -/
theorem chainProj_single_of_mem {V : Type u} {H H' : FinHypergraph V} (R : Type v) [Semiring R]
    (n : ℕ) (c : H.OrderedCell n) (hc : c.1.1 ∈ H') (r : R) :
    chainProj H H' R n (Finsupp.single c r) = Finsupp.single ⟨⟨c.1.1, hc⟩, c.2⟩ r := by
  rw [chainProj_def, Finsupp.linearCombination_single,
    finsum_eq_single _ ⟨hc⟩ (fun x hx ↦ (hx (Subsingleton.elim _ _)).elim),
    Finsupp.smul_single, smul_eq_mul, mul_one]
/-- On a basis cell not belonging to $\mathcal{H}'$, `chainProj` vanishes. -/
theorem chainProj_single_of_notMem {V : Type u} {H H' : FinHypergraph V} (R : Type v)
    [Semiring R] (n : ℕ) (c : H.OrderedCell n) (hc : c.1.1 ∉ H') (r : R) :
    chainProj H H' R n (Finsupp.single c r) = 0 := by
  rw [chainProj_def, Finsupp.linearCombination_single,
    finsum_eq_zero_of_forall_eq_zero (fun x ↦ (hc x.down).elim), smul_zero]
@[simp] theorem chainProj_comp_chainIncl {V : Type u} {H' H : FinHypergraph V} (h : H' ≤ H)
    (R : Type v) [Semiring R] (n : ℕ) :
    (chainProj H H' R n).comp (chainIncl h R n) = LinearMap.id := by
  refine Finsupp.lhom_ext fun c r ↦ ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, chainIncl_single, LinearMap.id_apply]
  exact chainProj_single_of_mem R n (OrderedCell.mapOfLE h c) c.1.2 r

section Incidence
variable {V : Type u} [LinearOrder V]

/-- Oriented simplicial incidence number $\langle\partial\beta, \alpha\rangle \in R$ between
$\beta^{(n+1)}$ and $\alpha^{(n)}$. -/
def incidence (R : Type v) [Ring R] {H : FinHypergraph V} {n : ℕ}
    (β : H.OrderedCell (n + 1)) (α : H.OrderedCell n) : R :=
  TauCeti.OrderedSimplicialChain.boundaryCell R β.toTopCell α.toTopCell
theorem incidence_def (R : Type v) [Ring R] {H : FinHypergraph V} {n : ℕ}
    (β : H.OrderedCell (n + 1)) (α : H.OrderedCell n) :
    incidence R β α = TauCeti.OrderedSimplicialChain.boundaryCell R β.toTopCell α.toTopCell := rfl
/-- If $\alpha \not\subseteq \beta$, their incidence number vanishes. -/
theorem incidence_eq_zero_of_not_subset (R : Type v) [Ring R] {H : FinHypergraph V} {n : ℕ}
    {β : H.OrderedCell (n + 1)} {α : H.OrderedCell n} (h : ¬ α.1.1 ⊆ β.1.1) :
    incidence R β α = 0 :=
  TauCeti.OrderedSimplicialChain.boundaryCell_apply_eq_zero_of_not_subset R β.toTopCell α.toTopCell
    h
/-- When $\alpha \subseteq \beta$, $\langle\partial\beta, \alpha\rangle \in \{1, -1\}$ in $R$. -/
theorem incidence_eq_one_or_neg_one_of_subset (R : Type v) [Ring R] {H : FinHypergraph V} {n : ℕ}
    {β : H.OrderedCell (n + 1)} {α : H.OrderedCell n} (h : α.1.1 ⊆ β.1.1) :
    incidence R β α = 1 ∨ incidence R β α = -1 := by
  obtain ⟨j, hj⟩ := (β.toTopCell.exists_face_eq_iff_subset α.toTopCell).mpr h
  rw [incidence_def, ← hj, TauCeti.OrderedSimplicialChain.boundaryCell_apply_face]
  exact neg_one_pow_eq_or R (j : ℕ)
/-- When $\alpha \subseteq \beta$, $\langle\partial\beta, \alpha\rangle^2 = 1$ in $R$. -/
theorem incidence_mul_self_of_subset (R : Type v) [Ring R] {H : FinHypergraph V} {n : ℕ}
    {β : H.OrderedCell (n + 1)} {α : H.OrderedCell n} (h : α.1.1 ⊆ β.1.1) :
    incidence R β α * incidence R β α = 1 := by
  rcases incidence_eq_one_or_neg_one_of_subset R h with h1 | h1 <;> simp [h1]
@[simp] theorem incidence_ne_zero_iff_subset (R : Type v) [Ring R] [Nontrivial R]
    {H : FinHypergraph V} {n : ℕ} (β : H.OrderedCell (n + 1)) (α : H.OrderedCell n) :
    incidence R β α ≠ 0 ↔ α.1.1 ⊆ β.1.1 :=
  TauCeti.OrderedSimplicialChain.boundaryCell_apply_ne_zero_iff R β.toTopCell α.toTopCell
@[simp] theorem incidence_mapOfLE (R : Type v) [Ring R] {H' H : FinHypergraph V} (h : H' ≤ H)
    {n : ℕ} (β : H'.OrderedCell (n + 1)) (α : H'.OrderedCell n) :
    incidence R (OrderedCell.mapOfLE h β) (OrderedCell.mapOfLE h α) = incidence R β α := rfl

end Incidence
end ChainsAndIncidence

section AbstractGradientFields
variable {V : Type u}

/-- $W$ consists of codimension-one hyperedge pairs of $\mathcal{H}$ if every $(\alpha, \beta) \in
W$ satisfies $\alpha, \beta \in \mathcal{H}$, $\alpha \subseteq \beta$, and $\lvert\beta\rvert =
\lvert\alpha\rvert + 1$. -/
def IsCodimOnePairSet (H : FinHypergraph V) (W : Set (Finset V × Finset V)) : Prop :=
  ∀ p ∈ W, p.1 ∈ H ∧ p.2 ∈ H ∧ p.1 ⊆ p.2 ∧ p.2.card = p.1.card + 1
theorem isCodimOnePairSet_def (H : FinHypergraph V) (W : Set (Finset V × Finset V)) :
    H.IsCodimOnePairSet W ↔ ∀ p ∈ W, p.1 ∈ H ∧ p.2 ∈ H ∧ p.1 ⊆ p.2 ∧ p.2.card = p.1.card + 1 :=
  Iff.rfl
/-- Monotonicity of `IsCodimOnePairSet` when enlarging the ambient hypergraph. -/
theorem IsCodimOnePairSet.mono {H' H : FinHypergraph V} (h : H' ≤ H)
    {W : Set (Finset V × Finset V)} (hW : H'.IsCodimOnePairSet W) : H.IsCodimOnePairSet W :=
  fun p hp ↦ ⟨h (hW p hp).1, h (hW p hp).2.1, (hW p hp).2.2⟩

/-- Existence of a nontrivial closed hypergraph $W$-path $\alpha_0^{(n)}, \beta_0^{(n+1)}, \dots,
\beta_r^{(n+1)}, \alpha_{r+1}^{(n)} = \alpha_0^{(n)}$ in $W$ with $\alpha_i \ne \alpha_{i+1}$. -/
def HasClosedGradientPath (W : Set (Finset V × Finset V)) : Prop :=
  ∃ (n r : ℕ) (α : Fin (r + 2) → Finset V) (β : Fin (r + 1) → Finset V),
    α 0 = α (Fin.last (r + 1)) ∧ ∀ i : Fin (r + 1),
      (α i.castSucc).card = n + 1 ∧ (α i.succ).card = n + 1 ∧ (β i).card = n + 2 ∧
      (α i.castSucc, β i) ∈ W ∧ (α i.succ, β i) ∈ W ∧ α i.castSucc ≠ α i.succ
theorem hasClosedGradientPath_def (W : Set (Finset V × Finset V)) :
    HasClosedGradientPath W ↔
      ∃ (n r : ℕ) (α : Fin (r + 2) → Finset V) (β : Fin (r + 1) → Finset V),
        α 0 = α (Fin.last (r + 1)) ∧ ∀ i : Fin (r + 1),
          (α i.castSucc).card = n + 1 ∧ (α i.succ).card = n + 1 ∧ (β i).card = n + 2 ∧
          (α i.castSucc, β i) ∈ W ∧ (α i.succ, β i) ∈ W ∧ α i.castSucc ≠ α i.succ := Iff.rfl

/-- An *(abstract) discrete gradient vector field* on $\mathcal{H}$ is a codimension-one pair set
$W$ on $\mathcal{H}$ admitting no nontrivial closed $W$-path. -/
def IsDiscreteGradientField (H : FinHypergraph V) (W : Set (Finset V × Finset V)) : Prop :=
  H.IsCodimOnePairSet W ∧ ¬ HasClosedGradientPath W
theorem isDiscreteGradientField_def (H : FinHypergraph V) (W : Set (Finset V × Finset V)) :
    H.IsDiscreteGradientField W ↔ H.IsCodimOnePairSet W ∧ ¬ HasClosedGradientPath W := Iff.rfl
/-- In any discrete gradient vector field $W$, each coface $\beta$ has at most one paired face. -/
theorem IsDiscreteGradientField.eq_of_snd_eq {H : FinHypergraph V}
    {W : Set (Finset V × Finset V)} (hW : H.IsDiscreteGradientField W)
    {p q : Finset V × Finset V} (hp : p ∈ W) (hq : q ∈ W) (h : p.2 = q.2) : p = q := by
  rcases p with ⟨α₁, β₀⟩; rcases q with ⟨α₂, β₂⟩; dsimp only at h; subst h; refine Prod.ext ?_ rfl
  by_contra hne
  have h1 := hW.1 (α₁, β₀) hp; have h2 := hW.1 (α₂, β₀) hq; dsimp only at h1 h2
  obtain ⟨hα₁H, -, -, hβc₁⟩ := h1; obtain ⟨-, -, -, hβc₂⟩ := h2
  have hpos : 0 < α₁.card := Finset.card_pos.mpr (H.nonempty_of_mem hα₁H)
  let n : ℕ := α₁.card - 1
  have hc₁ : α₁.card = n + 1 := by omega
  have hc₂ : α₂.card = n + 1 := by omega
  have hβc : β₀.card = n + 2 := by omega
  refine hW.2 ⟨n, 1, fun j ↦ if j = 1 then α₂ else α₁, fun _ ↦ β₀, rfl, fun i ↦ ?_⟩
  fin_cases i <;>
    [exact ⟨hc₁, hc₂, hβc, hp, hq, hne⟩; exact ⟨hc₂, hc₁, hβc, hq, hp, Ne.symm hne⟩]

/-- A discrete gradient vector field $W$ on $\mathcal{H}$ is *semi-proper* if no chain
$\gamma^{(n-1)} \subseteq \alpha^{(n)} \subseteq \beta^{(n+1)}$ ($n \ge 1$) has $(\gamma, \alpha),
(\alpha, \beta) \in W$. -/
def IsSemiProperGradientField (H : FinHypergraph V) (W : Set (Finset V × Finset V)) : Prop :=
  H.IsDiscreteGradientField W ∧ ¬ ∃ (n : ℕ), 1 ≤ n ∧ ∃ (γ α β : Finset V),
    H.IsNHyperedge (n - 1) γ ∧ H.IsNHyperedge n α ∧ H.IsNHyperedge (n + 1) β ∧
    γ ⊆ α ∧ α ⊆ β ∧ (γ, α) ∈ W ∧ (α, β) ∈ W
theorem isSemiProperGradientField_def (H : FinHypergraph V) (W : Set (Finset V × Finset V)) :
    H.IsSemiProperGradientField W ↔ H.IsDiscreteGradientField W ∧
      ¬ ∃ (n : ℕ), 1 ≤ n ∧ ∃ (γ α β : Finset V),
        H.IsNHyperedge (n - 1) γ ∧ H.IsNHyperedge n α ∧ H.IsNHyperedge (n + 1) β ∧
        γ ⊆ α ∧ α ⊆ β ∧ (γ, α) ∈ W ∧ (α, β) ∈ W := Iff.rfl
/-- Index-free characterization of `IsSemiProperGradientField`. -/
theorem isSemiProperGradientField_iff {H : FinHypergraph V} {W : Set (Finset V × Finset V)} :
    H.IsSemiProperGradientField W ↔
      H.IsDiscreteGradientField W ∧ ¬ ∃ γ α β : Finset V, (γ, α) ∈ W ∧ (α, β) ∈ W := by
  rw [isSemiProperGradientField_def]
  refine and_congr_right fun hW ↦ not_congr ⟨fun ⟨_, _, γ, α, β, _, _, _, _, _, h1, h2⟩ ↦
    ⟨γ, α, β, h1, h2⟩, fun ⟨γ, α, β, h1, h2⟩ ↦ ?_⟩
  have hp1 := hW.1 (γ, α) h1; have hp2 := hW.1 (α, β) h2; dsimp only at hp1 hp2
  obtain ⟨hγH, hαH, hγα, hαc⟩ := hp1; obtain ⟨-, hβH, hαβ, hβc⟩ := hp2
  have hpos : 1 ≤ γ.card := Finset.card_pos.mpr (H.nonempty_of_mem hγH)
  exact ⟨γ.card, hpos, γ, α, β, isNHyperedge_iff.mpr ⟨hγH, by omega⟩,
    isNHyperedge_iff.mpr ⟨hαH, hαc⟩, isNHyperedge_iff.mpr ⟨hβH, by omega⟩, hγα, hαβ, h1, h2⟩

/-- A discrete gradient vector field $W$ on $\mathcal{H}$ is *proper* if each hyperedge belongs to
at most one pair of $W$. -/
def IsProperGradientField (H : FinHypergraph V) (W : Set (Finset V × Finset V)) : Prop :=
  H.IsDiscreteGradientField W ∧
    ∀ p ∈ W, ∀ q ∈ W, (p.1 = q.1 ∨ p.1 = q.2 ∨ p.2 = q.1 ∨ p.2 = q.2) → p = q
theorem isProperGradientField_def (H : FinHypergraph V) (W : Set (Finset V × Finset V)) :
    H.IsProperGradientField W ↔ H.IsDiscreteGradientField W ∧
      ∀ p ∈ W, ∀ q ∈ W, (p.1 = q.1 ∨ p.1 = q.2 ∨ p.2 = q.1 ∨ p.2 = q.2) → p = q := Iff.rfl
/-- Every proper discrete gradient vector field is semi-proper. -/
theorem IsProperGradientField.isSemiProperGradientField {H : FinHypergraph V}
    {W : Set (Finset V × Finset V)} (hW : H.IsProperGradientField W) :
    H.IsSemiProperGradientField W := by
  rw [isSemiProperGradientField_iff]; refine ⟨hW.1, fun ⟨γ, α, β, h1, h2⟩ ↦ ?_⟩
  have hcard : α.card = γ.card + 1 := (hW.1.1 (γ, α) h1).2.2.2
  have hγeq : γ = α := congrArg Prod.fst (hW.2 (γ, α) h1 (α, β) h2 (Or.inr (Or.inr (Or.inl rfl))))
  subst hγeq; omega

/-- Concrete witness on `Fin 3` of a semi-proper discrete gradient vector field that is not
proper. -/
theorem exists_isSemiProperGradientField_not_isProperGradientField :
    ∃ (H : FinHypergraph (Fin 3)) (W : Set (Finset (Fin 3) × Finset (Fin 3))),
      H.IsSemiProperGradientField W ∧ ¬ H.IsProperGradientField W := by
  let H : FinHypergraph (Fin 3) := ofFinset {{0}, {0, 1}, {0, 2}} (by decide)
  let W : Set (Finset (Fin 3) × Finset (Fin 3)) := {({0}, {0, 1}), ({0}, {0, 2})}
  have hpair : H.IsCodimOnePairSet W := by
    rintro p (rfl | rfl) <;> simp only [H, mem_ofFinset_iff] <;> decide
  have hnopath : ¬ HasClosedGradientPath W := by
    rintro ⟨_, _, α, _, -, hstep⟩; obtain ⟨-, -, -, h1, h2, hne⟩ := hstep 0
    have hα0 : α 0 = {0} := by rcases h1 with h1 | h1 <;> exact congrArg Prod.fst h1
    have hα1 : α 1 = {0} := by rcases h2 with h2 | h2 <;> exact congrArg Prod.fst h2
    exact hne (hα0.trans hα1.symm)
  refine ⟨H, W, isSemiProperGradientField_iff.mpr ⟨⟨hpair, hnopath⟩, ?_⟩, fun hprop ↦
    absurd (hprop.2 ({0}, {0, 1}) (Or.inl rfl) ({0}, {0, 2}) (Or.inr rfl) (Or.inl rfl))
      (by decide)⟩
  rintro ⟨_, _, _, h1 | h1, h2 | h2⟩ <;>
    exact absurd ((congrArg Prod.snd h1).symm.trans (congrArg Prod.fst h2)) (by decide)

/-- Every Forman discrete gradient vector field on $K$ is proper on `(K : FinHypergraph V)`. -/
theorem isProperGradientField_of_isFormanGradientField
    {K : PreAbstractSimplicialComplex V} {W : Set (Finset V × Finset V)}
    (hW : K.IsFormanGradientField W) : (K : FinHypergraph V).IsProperGradientField W := by
  refine ⟨⟨fun p hp ↦ hW.1.1 p hp, fun ⟨_, _, _, _, _, hstep⟩ ↦ ?_⟩, hW.1.2⟩
  obtain ⟨-, -, -, h1, h2, hne⟩ := hstep 0
  exact hne (congrArg Prod.fst (hW.1.2 _ h1 _ h2 (Or.inr (Or.inr (Or.inr rfl)))))

section GradientLinearMap
variable [LinearOrder V]

/-- The $R$-linear map $R(W) : R(\mathcal{H})_n \to R(\mathcal{H})_{n+1}$ induced by $W$, sending
each basis cell $\alpha^{(n)}$ to $\sum_{(\alpha, \beta^{(n+1)}) \in W} -\langle\partial\beta,
\alpha\rangle\,\beta$. -/
def gradientLinearMap (H : FinHypergraph V) (R : Type v) [Ring R]
    (W : Set (Finset V × Finset V)) (n : ℕ) : H.Chain R n →ₗ[R] H.Chain R (n + 1) :=
  Finsupp.linearCombination R fun α : H.OrderedCell n ↦
    ∑ᶠ β ∈ {β : H.OrderedCell (n + 1) | (α.1.1, β.1.1) ∈ W},
      (-incidence R β α) • Finsupp.single β (1 : R)
theorem gradientLinearMap_def (H : FinHypergraph V) (R : Type v) [Ring R]
    (W : Set (Finset V × Finset V)) (n : ℕ) :
    H.gradientLinearMap R W n = Finsupp.linearCombination R fun α : H.OrderedCell n ↦
      ∑ᶠ β ∈ {β : H.OrderedCell (n + 1) | (α.1.1, β.1.1) ∈ W},
        (-incidence R β α) • Finsupp.single β (1 : R) := rfl
/-- Evaluation of `gradientLinearMap` on `Finsupp.single α 1`. -/
theorem gradientLinearMap_single_one (H : FinHypergraph V) (R : Type v) [Ring R]
    (W : Set (Finset V × Finset V)) (n : ℕ) (α : H.OrderedCell n) :
    H.gradientLinearMap R W n (Finsupp.single α 1) =
      ∑ᶠ β ∈ {β : H.OrderedCell (n + 1) | (α.1.1, β.1.1) ∈ W},
        (-incidence R β α) • Finsupp.single β (1 : R) := by
  rw [gradientLinearMap_def, Finsupp.linearCombination_single, one_smul]
/-- `gradientLinearMap` vanishes on `Finsupp.single α r` when no $(\alpha, \beta) \in W$ exists. -/
theorem gradientLinearMap_single_eq_zero_of_forall_notMem {H : FinHypergraph V} (R : Type v)
    [Ring R] {W : Set (Finset V × Finset V)} {n : ℕ} {α : H.OrderedCell n}
    (h : ∀ β : H.OrderedCell (n + 1), (α.1.1, β.1.1) ∉ W) (r : R) :
    H.gradientLinearMap R W n (Finsupp.single α r) = 0 := by
  have hS : {β : H.OrderedCell (n + 1) | (α.1.1, β.1.1) ∈ W} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr h
  rw [gradientLinearMap_def, Finsupp.linearCombination_single, hS, finsum_mem_empty, smul_zero]
/-- On a unique paired coface $\beta$, `gradientLinearMap` sends `Finsupp.single α 1` to
$-\langle\partial\beta, \alpha\rangle\,\beta$. -/
theorem gradientLinearMap_single_of_unique {H : FinHypergraph V} (R : Type v) [Ring R]
    {W : Set (Finset V × Finset V)} {n : ℕ} {α : H.OrderedCell n} {β : H.OrderedCell (n + 1)}
    (hmem : (α.1.1, β.1.1) ∈ W)
    (huniq : ∀ β' : H.OrderedCell (n + 1), (α.1.1, β'.1.1) ∈ W → β' = β) :
    H.gradientLinearMap R W n (Finsupp.single α 1) =
      (-incidence R β α) • Finsupp.single β (1 : R) := by
  have hS : {β' : H.OrderedCell (n + 1) | (α.1.1, β'.1.1) ∈ W} = {β} :=
    Set.ext fun β' ↦ ⟨huniq β', fun h ↦ h.symm ▸ hmem⟩
  rw [gradientLinearMap_single_one, hS, finsum_mem_singleton]

/-- On finite $V$ over a nontrivial ring $R$, a discrete gradient vector field $W$ on $\mathcal{H}$
is semi-proper iff $R(W) \circ R(W) = 0$ in every degree. -/
theorem isSemiProperGradientField_iff_comp_eq_zero [Finite V] (R : Type v) [Ring R] [Nontrivial R]
    {H : FinHypergraph V} {W : Set (Finset V × Finset V)} (hW : H.IsDiscreteGradientField W) :
    H.IsSemiProperGradientField W ↔
      ∀ n : ℕ, (H.gradientLinearMap R W (n + 1)).comp (H.gradientLinearMap R W n) = 0 := by
  rw [isSemiProperGradientField_iff]; refine ⟨fun ⟨_, hno⟩ n ↦ ?_, fun hcomp ↦ ⟨hW, ?_⟩⟩
  · refine Finsupp.lhom_ext' fun γ ↦ LinearMap.ext_ring ?_
    simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply,
      LinearMap.zero_apply, gradientLinearMap_single_one]
    have hfin := Set.toFinite {α : H.OrderedCell (n + 1) | (γ.1.1, α.1.1) ∈ W}
    rw [finsum_mem_eq_finite_toFinset_sum _ hfin, map_sum]
    refine Finset.sum_eq_zero fun α hα ↦ ?_
    rw [map_smul, gradientLinearMap_single_eq_zero_of_forall_notMem R
      (fun β hβ ↦ hno ⟨γ.1.1, α.1.1, β.1.1, hfin.mem_toFinset.mp hα, hβ⟩), smul_zero]
  · rintro ⟨γ₀, α₀, β₀, h1, h2⟩
    have hp1 := hW.1 (γ₀, α₀) h1; have hp2 := hW.1 (α₀, β₀) h2; dsimp only at hp1 hp2
    obtain ⟨hγH, hαH, hγα, hαc⟩ := hp1; obtain ⟨-, hβH, hαβ, hβc⟩ := hp2
    have hpos : 0 < γ₀.card := Finset.card_pos.mpr (H.nonempty_of_mem hγH)
    let n : ℕ := γ₀.card - 1
    let γ : H.OrderedCell n := ⟨⟨γ₀, hγH⟩, show γ₀.card = n + 1 by omega⟩
    let α : H.OrderedCell (n + 1) := ⟨⟨α₀, hαH⟩, show α₀.card = n + 1 + 1 by omega⟩
    let β : H.OrderedCell (n + 2) := ⟨⟨β₀, hβH⟩, show β₀.card = n + 2 + 1 by omega⟩
    have hzero :
        ((H.gradientLinearMap R W (n + 1)) (H.gradientLinearMap R W n (Finsupp.single γ 1))) β =
          0 := by
      change ((H.gradientLinearMap R W (n + 1)).comp (H.gradientLinearMap R W n)
        (Finsupp.single γ 1)) β = 0; rw [hcomp n]; rfl
    have hfin₁ := Set.toFinite {α' : H.OrderedCell (n + 1) | (γ.1.1, α'.1.1) ∈ W}
    rw [gradientLinearMap_single_one, finsum_mem_eq_finite_toFinset_sum _ hfin₁, map_sum,
      Finsupp.finsetSum_apply, Finset.sum_eq_single α (fun α' _ hne ↦ ?_)
        (fun hnot ↦ (hnot (hfin₁.mem_toFinset.mpr h1)).elim)] at hzero
    · have hfin₂ := Set.toFinite {β' : H.OrderedCell (n + 2) | (α.1.1, β'.1.1) ∈ W}
      rw [map_smul, Finsupp.smul_apply, smul_eq_mul, gradientLinearMap_single_one,
        finsum_mem_eq_finite_toFinset_sum _ hfin₂, Finsupp.finsetSum_apply,
        Finset.sum_eq_single β
          (fun β' _ hne ↦ by simp [Finsupp.single_eq_of_ne hne.symm])
          (fun hnot ↦ (hnot (hfin₂.mem_toFinset.mpr h2)).elim)] at hzero
      simp only [Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one,
        neg_mul_neg] at hzero
      rcases incidence_eq_one_or_neg_one_of_subset R (α := γ) (β := α) hγα with hγ1 | hγ1 <;>
        rcases incidence_eq_one_or_neg_one_of_subset R (α := α) (β := β) hαβ with hα1 | hα1 <;>
        simp [hγ1, hα1] at hzero
    · have hfin₂ := Set.toFinite {β' : H.OrderedCell (n + 2) | (α'.1.1, β'.1.1) ∈ W}
      rw [map_smul, Finsupp.smul_apply, smul_eq_mul, gradientLinearMap_single_one,
        finsum_mem_eq_finite_toFinset_sum _ hfin₂, Finsupp.finsetSum_apply,
        Finset.sum_eq_zero fun β' hβ' ↦ ?_, mul_zero]
      have hβne : β ≠ β' := by
        rintro rfl
        exact hne (OrderedCell.ext
          (congrArg Prod.fst (hW.eq_of_snd_eq (hfin₂.mem_toFinset.mp hβ') h2 rfl)))
      simp [Finsupp.single_eq_of_ne hβne]
end GradientLinearMap
end AbstractGradientFields

section MorseGradientFields
variable {V : Type u}

/-- The *discrete gradient vector field* $\mathrm{grad}\,f$ of $f$ on $\mathcal{H}$. -/
def gradField (H : FinHypergraph V) (f : Finset V → ℝ) : Set (Finset V × Finset V) :=
  {p | p.1 ∈ H ∧ p.2 ∈ H ∧ p.1 ⊆ p.2 ∧ p.2.card = p.1.card + 1 ∧ f p.2 ≤ f p.1}
theorem gradField_def (H : FinHypergraph V) (f : Finset V → ℝ) : H.gradField f =
    {p | p.1 ∈ H ∧ p.2 ∈ H ∧ p.1 ⊆ p.2 ∧ p.2.card = p.1.card + 1 ∧ f p.2 ≤ f p.1} := rfl
@[simp, grind =] theorem mem_gradField_iff {H : FinHypergraph V} {f : Finset V → ℝ}
    {p : Finset V × Finset V} : p ∈ H.gradField f ↔
      p.1 ∈ H ∧ p.2 ∈ H ∧ p.1 ⊆ p.2 ∧ p.2.card = p.1.card + 1 ∧ f p.2 ≤ f p.1 := Iff.rfl
@[simp] theorem gradField_toFinHypergraph (K : PreAbstractSimplicialComplex V)
    (f : Finset V → ℝ) : (K : FinHypergraph V).gradField f = K.gradField f := by
  ext ⟨α, β⟩; simp only [mem_gradField_iff, mem_ofPreComplex,
    PreAbstractSimplicialComplex.mem_gradField_iff]
/-- Monotonicity of `gradField` in the ambient hypergraph. -/
theorem gradField_mono {H' H : FinHypergraph V} (h : H' ≤ H) (f : Finset V → ℝ) :
    H'.gradField f ⊆ H.gradField f := fun _ hp ↦ ⟨h hp.1, h hp.2.1, hp.2.2⟩

/-- For any discrete Morse function $f$ on $\mathcal{H}$, `H.gradField f` is a discrete gradient
vector field on $\mathcal{H}$. -/
theorem IsDiscreteMorse.isDiscreteGradientField_gradField {H : FinHypergraph V}
    {f : Finset V → ℝ} (hf : H.IsDiscreteMorse f) :
    H.IsDiscreteGradientField (H.gradField f) := by
  refine ⟨fun p hp ↦ ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1⟩, fun ⟨_, _, _, _, _, hstep⟩ ↦ ?_⟩
  obtain ⟨-, -, -, h1, h2, hne⟩ := hstep 0; rw [mem_gradField_iff] at h1 h2
  exact hne ((isDiscreteMorse_iff_subsingleton.mp hf h1.2.1).2
    ⟨h1.1, h1.2.2.1, h1.2.2.2.1.symm, h1.2.2.2.2⟩ ⟨h2.1, h2.2.2.1, h2.2.2.2.1.symm, h2.2.2.2.2⟩)

/-- For a discrete Morse function $f$ on $\mathcal{H}$ and $(\alpha, \beta) \in \mathrm{grad}\,f$,
$R(\mathrm{grad}\,f)(\alpha) = -\langle\partial\beta, \alpha\rangle\,\beta$. -/
theorem IsDiscreteMorse.gradientLinearMap_gradField_single_of_mem [LinearOrder V]
    {H : FinHypergraph V} {f : Finset V → ℝ} (hf : H.IsDiscreteMorse f) (R : Type v) [Ring R]
    {n : ℕ} {α : H.OrderedCell n} {β : H.OrderedCell (n + 1)}
    (hmem : (α.1.1, β.1.1) ∈ H.gradField f) :
    H.gradientLinearMap R (H.gradField f) n (Finsupp.single α 1) =
      (-incidence R β α) • Finsupp.single β (1 : R) := by
  refine gradientLinearMap_single_of_unique R hmem fun β' hβ' ↦ OrderedCell.ext ?_
  rw [mem_gradField_iff] at hmem hβ'
  exact (isDiscreteMorse_iff_subsingleton.mp hf α.1.2).1
    ⟨hβ'.2.1, hβ'.2.2.1, hβ'.2.2.2.1, hβ'.2.2.2.2⟩
    ⟨hmem.2.1, hmem.2.2.1, hmem.2.2.2.1, hmem.2.2.2.2⟩

/-- If no $\beta$ satisfies $(\alpha, \beta) \in \mathrm{grad}\,f$, then
$R(\mathrm{grad}\,f)(\alpha) = 0$. -/
theorem IsDiscreteMorse.gradientLinearMap_gradField_single_eq_zero [LinearOrder V]
    {H : FinHypergraph V} {f : Finset V → ℝ} (R : Type v) [Ring R]
    {n : ℕ} {α : H.OrderedCell n}
    (hno : ∀ β : H.OrderedCell (n + 1), (α.1.1, β.1.1) ∉ H.gradField f) :
    H.gradientLinearMap R (H.gradField f) n (Finsupp.single α 1) = 0 :=
  gradientLinearMap_single_eq_zero_of_forall_notMem R hno 1

/-- The $0$-hyperedge cell $\{0\}$ of `example315Hypergraph`. -/
def example315Cell0 : example315Hypergraph.OrderedCell 0 :=
  ⟨⟨{0}, mem_example315Hypergraph_iff.mpr (Or.inl rfl)⟩, by decide⟩
/-- The $1$-hyperedge cell $\{0, 1\}$ of `example315Hypergraph`. -/
def example315Cell01 : example315Hypergraph.OrderedCell 1 :=
  ⟨⟨{0, 1}, mem_example315Hypergraph_iff.mpr (Or.inr (Or.inl rfl))⟩, by decide⟩
/-- The $2$-hyperedge cell $\{0, 1, 2\}$ of `example315Hypergraph`. -/
def example315Cell012 : example315Hypergraph.OrderedCell 2 :=
  ⟨⟨{0, 1, 2}, mem_example315Hypergraph_iff.mpr (Or.inr (Or.inr rfl))⟩, by decide⟩

/-- On `example315Hypergraph`, $R(\mathrm{grad}\,f)(\{0\}) = \{0, 1\}$. -/
theorem gradientLinearMap_example315_v0 (R : Type v) [Ring R] :
    example315Hypergraph.gradientLinearMap R (example315Hypergraph.gradField example315Fun) 0
      (Finsupp.single example315Cell0 1) = Finsupp.single example315Cell01 1 := by
  have hmem : (example315Cell0.1.1, example315Cell01.1.1) ∈
      example315Hypergraph.gradField example315Fun :=
    ⟨example315Cell0.1.2, example315Cell01.1.2, by decide, by decide,
      show example315Fun {0, 1} ≤ example315Fun {0} by norm_num⟩
  rw [isDiscreteMorse_example315.gradientLinearMap_gradField_single_of_mem R hmem]
  have hface : example315Cell01.toTopCell.face (Fin.last 1) = example315Cell0.toTopCell := by
    rw [show example315Cell01.toTopCell = example315Cell0.toTopCell.cone 1 (by decide)
      (TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr (Finset.insert_nonempty _ _)) from
      AbstractSimplicialComplex.RealizationCell.ext
        (by rw [AbstractSimplicialComplex.RealizationCell.cone_val]; decide),
      AbstractSimplicialComplex.RealizationCell.face_cone_last]
  rw [incidence_def, ← hface, TauCeti.OrderedSimplicialChain.boundaryCell_apply_face]; simp

/-- On `example315Hypergraph`, $R(\mathrm{grad}\,f)(\{0, 1\}) = -\{0, 1, 2\}$. -/
theorem gradientLinearMap_example315_v01 (R : Type v) [Ring R] :
    example315Hypergraph.gradientLinearMap R (example315Hypergraph.gradField example315Fun) 1
      (Finsupp.single example315Cell01 1) = -Finsupp.single example315Cell012 1 := by
  have hmem : (example315Cell01.1.1, example315Cell012.1.1) ∈
      example315Hypergraph.gradField example315Fun :=
    ⟨example315Cell01.1.2, example315Cell012.1.2, by decide, by decide,
      show example315Fun {0, 1, 2} ≤ example315Fun {0, 1} by norm_num⟩
  rw [isDiscreteMorse_example315.gradientLinearMap_gradField_single_of_mem R hmem]
  have hface : example315Cell012.toTopCell.face (Fin.last 2) = example315Cell01.toTopCell := by
    rw [show example315Cell012.toTopCell = example315Cell01.toTopCell.cone 2 (by decide)
      (TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr (Finset.insert_nonempty _ _)) from
      AbstractSimplicialComplex.RealizationCell.ext
        (by rw [AbstractSimplicialComplex.RealizationCell.cone_val]; decide),
      AbstractSimplicialComplex.RealizationCell.face_cone_last]
  rw [incidence_def, ← hface, TauCeti.OrderedSimplicialChain.boundaryCell_apply_face]; simp

/-- On `example315Hypergraph`, $(R(\mathrm{grad}\,f) \circ R(\mathrm{grad}\,f))(\{0\}) =
-\{0, 1, 2\}$. -/
theorem gradientLinearMap_comp_example315_v0 (R : Type v) [Ring R] :
    ((example315Hypergraph.gradientLinearMap R
        (example315Hypergraph.gradField example315Fun) 1).comp
      (example315Hypergraph.gradientLinearMap R
        (example315Hypergraph.gradField example315Fun) 0))
      (Finsupp.single example315Cell0 1) = -Finsupp.single example315Cell012 1 := by
  rw [LinearMap.comp_apply, gradientLinearMap_example315_v0, gradientLinearMap_example315_v01]

/-- Over a nontrivial ring $R$, $R(\mathrm{grad}\,f) \circ R(\mathrm{grad}\,f) \ne 0$ on
`example315Hypergraph`. -/
theorem gradientLinearMap_comp_example315_ne_zero (R : Type v) [Ring R] [Nontrivial R] :
    (example315Hypergraph.gradientLinearMap R
        (example315Hypergraph.gradField example315Fun) 1).comp
      (example315Hypergraph.gradientLinearMap R
        (example315Hypergraph.gradField example315Fun) 0) ≠ 0 := fun hzero ↦ by
  have h := congrArg (fun φ ↦ φ (Finsupp.single example315Cell0 1) example315Cell012) hzero
  simp only [gradientLinearMap_comp_example315_v0, Finsupp.coe_neg, Pi.neg_apply,
    Finsupp.single_eq_same, LinearMap.zero_apply, Finsupp.coe_zero, Pi.zero_apply,
    neg_eq_zero, one_ne_zero] at h

/-- `example315Hypergraph.gradField example315Fun` is not semi-proper. -/
theorem not_isSemiProperGradientField_example315 :
    ¬ example315Hypergraph.IsSemiProperGradientField
        (example315Hypergraph.gradField example315Fun) := by
  rw [isSemiProperGradientField_iff_comp_eq_zero ℤ
    isDiscreteMorse_example315.isDiscreteGradientField_gradField]
  exact fun h ↦ gradientLinearMap_comp_example315_ne_zero ℤ (h 0)

/-- Under Condition (C), $\mathrm{grad}\,f$ of a discrete Morse function $f$ on $\mathcal{H}$ is
proper. -/
theorem SatisfiesConditionC.isProperGradientField_gradField {H : FinHypergraph V}
    (hC : H.SatisfiesConditionC) {f : Finset V → ℝ} (hf : H.IsDiscreteMorse f) :
    H.IsProperGradientField (H.gradField f) := by
  have hsub := isDiscreteMorse_iff_subsingleton.mp hf
  refine ⟨hf.isDiscreteGradientField_gradField, ?_⟩
  rintro ⟨α₁, β₁⟩ hp ⟨α₂, β₂⟩ hq (h11 | h12 | h21 | h22) <;> rw [mem_gradField_iff] at hp hq
  · dsimp only at h11; subst h11; exact Prod.ext rfl ((hsub hp.1).1
      ⟨hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2⟩ ⟨hq.2.1, hq.2.2.1, hq.2.2.2.1, hq.2.2.2.2⟩)
  · dsimp only at h12; subst h12; exact (hC.not_upperViolations_and_lowerViolations_nonempty hf hp.1
      ⟨⟨β₁, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2⟩,
       ⟨α₂, hq.1, hq.2.2.1, hq.2.2.2.1.symm, hq.2.2.2.2⟩⟩).elim
  · dsimp only at h21; subst h21
    exact (hC.not_upperViolations_and_lowerViolations_nonempty hf hp.2.1
      ⟨⟨β₂, hq.2.1, hq.2.2.1, hq.2.2.2.1, hq.2.2.2.2⟩,
       ⟨α₁, hp.1, hp.2.2.1, hp.2.2.2.1.symm, hp.2.2.2.2⟩⟩).elim
  · exact hf.isDiscreteGradientField_gradField.eq_of_snd_eq hp hq h22

/-- Under Condition (C), `H.gradField f` of a discrete Morse function $f$ on $\mathcal{H}$ is a
Forman discrete gradient vector field on $\Delta\mathcal{H}$. -/
theorem SatisfiesConditionC.isFormanGradientField_upperComplex_gradField {H : FinHypergraph V}
    (hC : H.SatisfiesConditionC) {f : Finset V → ℝ} (hf : H.IsDiscreteMorse f) :
    H.upperComplex.IsFormanGradientField (H.gradField f) := by
  have hprop := hC.isProperGradientField_gradField hf
  have hsub := isDiscreteMorse_iff_subsingleton.mp hf
  refine ⟨⟨fun p hp ↦ ⟨H.self_le_upperComplex (hprop.1.1 p hp).1,
      H.self_le_upperComplex (hprop.1.1 p hp).2.1, (hprop.1.1 p hp).2.2⟩, hprop.2⟩, ?_⟩
  rintro ⟨r, α, β, hclosed, hstep⟩
  have hαH : ∀ j : Fin (r + 2), α j ∈ H :=
    Fin.lastCases (hclosed ▸ (mem_gradField_iff.mp (hstep 0).1).1)
      fun i ↦ (mem_gradField_iff.mp (hstep i).1).1
  have hdec : ∀ i : Fin (r + 1), f (α i.succ) < f (α i.castSucc) := fun i ↦ by
    obtain ⟨hw, -, hsub_i, hcard_i, hne_i⟩ := hstep i; rw [mem_gradField_iff] at hw
    have hlt : f (α i.succ) < f (β i) := by
      by_contra hle
      exact hne_i ((hsub hw.2.1).2 ⟨hw.1, hw.2.2.1, hw.2.2.2.1.symm, hw.2.2.2.2⟩
        ⟨hαH i.succ, hsub_i, hcard_i.symm, not_lt.mp hle⟩)
    exact hlt.trans_le hw.2.2.2.2
  have hlt_zero : ∀ k : Fin (r + 2), k ≠ 0 → f (α k) < f (α 0) :=
    Fin.induction (fun h ↦ (h rfl).elim) fun i ih _ ↦ by
      by_cases hi : i = 0 <;>
        [exact hi ▸ hdec 0; exact (hdec i).trans (ih (Fin.castSucc_ne_zero_iff.mpr hi))]
  exact lt_irrefl (f (α 0)) (hclosed ▸ hlt_zero (Fin.last (r + 1)) (Fin.last_pos.ne'))

end MorseGradientFields

section ExtensionsAndRestrictions
variable {V : Type u}

/-- Monotonicity of `IsDiscreteGradientField` along $\mathcal{H}' \le \mathcal{H}$. -/
theorem IsDiscreteGradientField.mono {H' H : FinHypergraph V} (h : H' ≤ H)
    {W : Set (Finset V × Finset V)} (hW : H'.IsDiscreteGradientField W) :
    H.IsDiscreteGradientField W := ⟨hW.1.mono h, hW.2⟩
/-- Monotonicity of `IsSemiProperGradientField` along $\mathcal{H}' \le \mathcal{H}$. -/
theorem IsSemiProperGradientField.mono {H' H : FinHypergraph V} (h : H' ≤ H)
    {W : Set (Finset V × Finset V)} (hW : H'.IsSemiProperGradientField W) :
    H.IsSemiProperGradientField W := by
  rw [isSemiProperGradientField_iff] at hW ⊢; exact ⟨hW.1.mono h, hW.2⟩
/-- Monotonicity of `IsProperGradientField` along $\mathcal{H}' \le \mathcal{H}$. -/
theorem IsProperGradientField.mono {H' H : FinHypergraph V} (h : H' ≤ H)
    {W : Set (Finset V × Finset V)} (hW : H'.IsProperGradientField W) :
    H.IsProperGradientField W := ⟨hW.1.mono h, hW.2⟩
/-- Any proper discrete gradient vector field on $\mathcal{H}$ is proper on $\Delta\mathcal{H}$. -/
theorem IsProperGradientField.upperComplex {H : FinHypergraph V}
    {W : Set (Finset V × Finset V)} (hW : H.IsProperGradientField W) :
    (H.upperComplex : FinHypergraph V).IsProperGradientField W :=
  hW.mono H.self_le_upperComplex

/-- Chain-level naturality $R(W)|_{R_*(\mathcal{H}')} = R(W)$ for a proper discrete gradient vector
field $W$ on $\mathcal{H}' \le \mathcal{H}$. -/
theorem IsProperGradientField.gradientLinearMap_comp_chainIncl [LinearOrder V]
    {H' H : FinHypergraph V} (h : H' ≤ H) {W : Set (Finset V × Finset V)}
    (hW : H'.IsProperGradientField W) (R : Type v) [Ring R] (n : ℕ) :
    (H.gradientLinearMap R W n).comp (chainIncl h R n) =
      (chainIncl h R (n + 1)).comp (H'.gradientLinearMap R W n) := by
  refine Finsupp.lhom_ext' fun c ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply, chainIncl_single]
  by_cases hex : ∃ β : H'.OrderedCell (n + 1), (c.1.1, β.1.1) ∈ W
  · obtain ⟨β, hβ⟩ := hex
    have huniq' : ∀ β' : H'.OrderedCell (n + 1), (c.1.1, β'.1.1) ∈ W → β' = β :=
      fun β' hβ' ↦ OrderedCell.ext (congrArg Prod.snd (hW.2 _ hβ' _ hβ (Or.inl rfl)))
    have huniq : ∀ β' : H.OrderedCell (n + 1),
        ((OrderedCell.mapOfLE h c).1.1, β'.1.1) ∈ W → β' = OrderedCell.mapOfLE h β :=
      fun β' hβ' ↦ OrderedCell.ext (congrArg Prod.snd (hW.2 _ hβ' _ hβ (Or.inl rfl)))
    rw [gradientLinearMap_single_of_unique R hβ huniq',
      gradientLinearMap_single_of_unique R (α := OrderedCell.mapOfLE h c)
        (β := OrderedCell.mapOfLE h β) hβ huniq,
      map_smul, chainIncl_single, incidence_mapOfLE]
  · push Not at hex
    have hexH : ∀ β' : H.OrderedCell (n + 1), ((OrderedCell.mapOfLE h c).1.1, β'.1.1) ∉ W :=
      fun β' hβ' ↦ hex ⟨⟨β'.1.1, (hW.1.1 _ hβ').2.1⟩, β'.2⟩ hβ'
    rw [gradientLinearMap_single_eq_zero_of_forall_notMem R hex 1, map_zero,
      gradientLinearMap_single_eq_zero_of_forall_notMem R hexH 1]

/-- Chain-level restriction $R(W)|_{R_*(\mathcal{H})} = R(W)$ along $\mathcal{H} \subseteq
\Delta\mathcal{H}$ for a proper gradient field $W$ on $\mathcal{H}$. -/
theorem gradientLinearMap_upperComplex_comp_chainIncl [LinearOrder V] {H : FinHypergraph V}
    {W : Set (Finset V × Finset V)} (hW : H.IsProperGradientField W)
    (R : Type v) [Ring R] (n : ℕ) :
    ((H.upperComplex : FinHypergraph V).gradientLinearMap R W n).comp
      (chainIncl H.self_le_upperComplex R n) =
      (chainIncl H.self_le_upperComplex R (n + 1)).comp (H.gradientLinearMap R W n) :=
  hW.gradientLinearMap_comp_chainIncl H.self_le_upperComplex R n

/-- Chain-level vanishing $R(W)|_{R_*(\Delta\mathcal{H} \setminus \mathcal{H})} = 0$ outside
$\mathcal{H}$ for a proper gradient field $W$ on $\mathcal{H}$. -/
theorem gradientLinearMap_upperComplex_single_of_notMem [LinearOrder V] {H : FinHypergraph V}
    {W : Set (Finset V × Finset V)} (hW : H.IsProperGradientField W)
    (R : Type v) [Ring R] {n : ℕ} (c : (H.upperComplex : FinHypergraph V).OrderedCell n)
    (hc : c.1.1 ∉ H) (r : R) :
    (H.upperComplex : FinHypergraph V).gradientLinearMap R W n (Finsupp.single c r) = 0 :=
  gradientLinearMap_single_eq_zero_of_forall_notMem R (fun _ hmem ↦ hc (hW.1.1 _ hmem).1) r

/-- Every proper discrete gradient vector field $W$ on $\mathcal{H}$ extends to a proper discrete
gradient vector field $\overline{W}$ on $\Delta\mathcal{H}$ with $\overline{W}|_{\mathcal{H}} = W$,
$R(\overline{W})|_{R_*(\mathcal{H})} = R(W)$, and
$R(\overline{W})|_{R_*(\Delta\mathcal{H} \setminus \mathcal{H})} = 0$. -/
theorem IsProperGradientField.exists_upperComplex_extension [LinearOrder V]
    {H : FinHypergraph V} {W : Set (Finset V × Finset V)} (hW : H.IsProperGradientField W)
    (R : Type v) [Ring R] :
    ∃ WBar : Set (Finset V × Finset V),
      (H.upperComplex : FinHypergraph V).IsProperGradientField WBar ∧
      WBar ∩ ((H : Set (Finset V)) ×ˢ (H : Set (Finset V))) = W ∧
      (∀ n : ℕ, ((H.upperComplex : FinHypergraph V).gradientLinearMap R WBar n).comp
          (chainIncl H.self_le_upperComplex R n) =
        (chainIncl H.self_le_upperComplex R (n + 1)).comp (H.gradientLinearMap R W n)) ∧
      (∀ (n : ℕ) (c : (H.upperComplex : FinHypergraph V).OrderedCell n) (r : R), c.1.1 ∉ H →
        (H.upperComplex : FinHypergraph V).gradientLinearMap R WBar n (Finsupp.single c r) = 0) :=
  ⟨W, hW.upperComplex, Set.inter_eq_left.mpr fun p hp ↦ ⟨(hW.1.1 p hp).1, (hW.1.1 p hp).2.1⟩,
    gradientLinearMap_upperComplex_comp_chainIncl hW R,
    fun _ c r hc ↦ gradientLinearMap_upperComplex_single_of_notMem hW R c hc r⟩

end ExtensionsAndRestrictions
end FinHypergraph

end Papers.arxiv_2108_02384

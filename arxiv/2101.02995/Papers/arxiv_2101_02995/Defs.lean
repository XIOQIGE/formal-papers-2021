module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bethany Austhof, Patrick Bennett, and Nick
   Christo, "The Set of Ratios of Derangements to Permutations in Digraphs is Dense in $[0,1/2]$",
   arXiv:2101.02995 (arXiv:2101.02995v1), https://arxiv.org/abs/2101.02995, published in The
   Electronic Journal of Combinatorics (2022), DOI: https://doi.org/10.37236/10293.
   Original paper copyright (c) 2021-2022 Bethany Austhof, Patrick Bennett, Nick Christo, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5,
   Disclaimer of Warranties and Limitation of Liability).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors or copyright holders is implied.
   See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Derangements.Basic
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Digraph Permutations, Derangements, and Directed Cycle Boundary Ratios

Core definitions and boundary cases for digraph permutations and derangements from
`01_05_21.tex` (`arXiv:2101.02995v1`), including loop-stripping
invariance, isomorphism invariance, the set of realized derangement-to-permutation ratios on
nonempty finite digraphs, and the endpoint ratios $0$ and $1/2$ witnessed by the 1-vertex empty
digraph and directed cycles of length $\ell \ge 2$.

## Main declarations

- `Papers.«arxiv-2101.02995».IsPerm`, `Papers.«arxiv-2101.02995».IsDerangement`,
  `Papers.«arxiv-2101.02995».permCount`, `Papers.«arxiv-2101.02995».derangementCount`,
  `Papers.«arxiv-2101.02995».derangementPermRatio`, `Papers.«arxiv-2101.02995».permFinset`,
  `Papers.«arxiv-2101.02995».derangementFinset`,
  `Papers.«arxiv-2101.02995».permCount_eq_of_iso`,
  `Papers.«arxiv-2101.02995».derangementCount_eq_of_iso`,
  `Papers.«arxiv-2101.02995».derangementPermRatio_eq_of_iso`,
  `Papers.«arxiv-2101.02995».isPerm_loopless_iff`,
  `Papers.«arxiv-2101.02995».isDerangement_loopless_iff`,
  `Papers.«arxiv-2101.02995».permCount_loopless`,
  `Papers.«arxiv-2101.02995».derangementCount_loopless`,
  `Papers.«arxiv-2101.02995».derangementPermRatio_loopless`,
  `Papers.«arxiv-2101.02995».derangementPermRatioSet`,
  `Papers.«arxiv-2101.02995».mem_derangementPermRatioSet_of_finite`,
  `Papers.«arxiv-2101.02995».mem_derangementPermRatioSet_iff_loopless`.
- `Papers.«arxiv-2101.02995».nextPart`, `Papers.«arxiv-2101.02995».nextPartEquiv`,
  `Papers.«arxiv-2101.02995».zero_mem_derangementPermRatioSet`,
  `Papers.«arxiv-2101.02995».cycleDigraph`,
  `Papers.«arxiv-2101.02995».isLoopless_cycleDigraph`,
  `Papers.«arxiv-2101.02995».derangementCount_cycleDigraph`,
  `Papers.«arxiv-2101.02995».permCount_cycleDigraph`,
  `Papers.«arxiv-2101.02995».derangementPermRatio_cycleDigraph`,
  `Papers.«arxiv-2101.02995».half_mem_derangementPermRatioSet`,
  `Papers.«arxiv-2101.02995».cycleDigraph_three_witness`.

## Source correspondence

- `01_05_21.tex` (`arXiv:2101.02995v1`):
  - Abstract and Introduction (lines 273–285): `IsPerm`, `IsDerangement`, `derangementPermRatio`,
    `derangementPermRatioSet`.
  - Section 2.1 (line 292): `derangementCount_bot_fin_one`, `permCount_bot_fin_one`,
    `zero_mem_derangementPermRatioSet`, `cycleDigraph`, `derangementCount_cycleDigraph`,
    `permCount_cycleDigraph`, `derangementPermRatio_cycleDigraph`,
    `half_mem_derangementPermRatioSet`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2101_02995

section DigraphPermutations

variable {V W : Type*}

/-- A bijection `f` is a permutation in `G` if for every `v`, `f v = v` or `G.Adj v (f v)`. -/
def IsPerm (G : Digraph V) (f : Equiv.Perm V) : Prop :=
  ∀ v : V, f v = v ∨ G.Adj v (f v)

/-- Definitional unfolding of `IsPerm`. -/
lemma isPerm_def (G : Digraph V) (f : Equiv.Perm V) :
    IsPerm G f = ∀ v : V, f v = v ∨ G.Adj v (f v) := rfl

/-- Characterization of `IsPerm`. -/
theorem isPerm_iff {G : Digraph V} {f : Equiv.Perm V} :
    IsPerm G f ↔ ∀ v : V, f v = v ∨ G.Adj v (f v) := Iff.rfl

/-- The identity bijection is a permutation in every digraph. -/
@[simp]
theorem isPerm_one (G : Digraph V) : IsPerm G 1 := fun _ ↦ Or.inl rfl

/-- Permutations in a digraph are monotone under spanning subdigraph inclusion. -/
theorem IsPerm.mono {G H : Digraph V} {f : Equiv.Perm V} (h : G ≤ H) (hf : IsPerm G f) :
    IsPerm H f := fun v ↦ (hf v).elim Or.inl fun hadj ↦ Or.inr (h hadj)

/-- A bijection `f` is a derangement in `G` if it is a permutation in `G` with no fixed points. -/
def IsDerangement (G : Digraph V) (f : Equiv.Perm V) : Prop :=
  IsPerm G f ∧ ∀ v : V, f v ≠ v

/-- Definitional unfolding of `IsDerangement`. -/
lemma isDerangement_def (G : Digraph V) (f : Equiv.Perm V) :
    IsDerangement G f = (IsPerm G f ∧ ∀ v : V, f v ≠ v) := rfl

/-- A bijection is a derangement in `G` iff every vertex maps along an arc to another vertex. -/
theorem isDerangement_iff_forall {G : Digraph V} {f : Equiv.Perm V} :
    IsDerangement G f ↔ ∀ v, f v ≠ v ∧ G.Adj v (f v) :=
  ⟨fun ⟨hp, hne⟩ v ↦ ⟨hne v, (hp v).resolve_left (hne v)⟩,
   fun h ↦ ⟨fun v ↦ Or.inr (h v).2, fun v ↦ (h v).1⟩⟩

/-- A bijection is a derangement in `G` iff it is a permutation in `G` in `derangements V`. -/
theorem isDerangement_iff_mem_derangements {G : Digraph V} {f : Equiv.Perm V} :
    IsDerangement G f ↔ IsPerm G f ∧ f ∈ derangements V := Iff.rfl

/-- Every derangement in `G` is a permutation in `G`. -/
theorem IsDerangement.isPerm {G : Digraph V} {f : Equiv.Perm V} (hf : IsDerangement G f) :
    IsPerm G f := hf.1

/-- Derangements in a digraph are monotone under spanning subdigraph inclusion. -/
theorem IsDerangement.mono {G H : Digraph V} {f : Equiv.Perm V} (h : G ≤ H)
    (hf : IsDerangement G f) : IsDerangement H f := ⟨hf.isPerm.mono h, hf.2⟩

/-- The number of permutations in a digraph `G`. -/
noncomputable def permCount (G : Digraph V) : ℕ :=
  Nat.card {f : Equiv.Perm V // IsPerm G f}

/-- Definitional unfolding of `permCount`. -/
lemma permCount_def (G : Digraph V) :
    permCount G = Nat.card {f : Equiv.Perm V // IsPerm G f} := rfl

/-- The number of derangements in a digraph `G`. -/
noncomputable def derangementCount (G : Digraph V) : ℕ :=
  Nat.card {f : Equiv.Perm V // IsDerangement G f}

/-- Definitional unfolding of `derangementCount`. -/
lemma derangementCount_def (G : Digraph V) :
    derangementCount G = Nat.card {f : Equiv.Perm V // IsDerangement G f} := rfl

/-- The ratio `(d / p)_G` of derangements to permutations in a digraph `G`. -/
noncomputable def derangementPermRatio (G : Digraph V) : ℝ :=
  (derangementCount G : ℝ) / (permCount G : ℝ)

/-- Definitional unfolding of `derangementPermRatio`. -/
lemma derangementPermRatio_def (G : Digraph V) :
    derangementPermRatio G = (derangementCount G : ℝ) / (permCount G : ℝ) := rfl

/-- Every digraph on a finite vertex type has at least one permutation (the identity). -/
theorem permCount_pos [Finite V] (G : Digraph V) : 0 < permCount G := by
  have : Nonempty {f : Equiv.Perm V // IsPerm G f} := ⟨⟨1, isPerm_one G⟩⟩
  exact Nat.card_pos

/-- Every derangement in `G` is a permutation in `G`, so `derangementCount G ≤ permCount G`. -/
theorem derangementCount_le_permCount [Finite V] (G : Digraph V) :
    derangementCount G ≤ permCount G :=
  Nat.card_le_card_of_injective (fun f ↦ ⟨f.1, f.2.isPerm⟩)
    fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)

/-- The derangement-to-permutation ratio of any digraph is nonnegative. -/
theorem derangementPermRatio_nonneg (G : Digraph V) : 0 ≤ derangementPermRatio G := by
  rw [derangementPermRatio_def]; positivity

/-- The derangement-to-permutation ratio of any finite digraph is at most `1`. -/
theorem derangementPermRatio_le_one [Finite V] (G : Digraph V) :
    derangementPermRatio G ≤ 1 := by
  rw [derangementPermRatio_def, div_le_one (Nat.cast_pos.mpr (permCount_pos G))]
  exact Nat.cast_le.mpr (derangementCount_le_permCount G)

section FinsetHelpers

variable [Fintype V] [DecidableEq V]

/-- The finite set of permutations in a finite digraph `G`. -/
noncomputable def permFinset (G : Digraph V) : Finset (Equiv.Perm V) := by
  classical exact Finset.univ.filter (IsPerm G)

/-- Definitional unfolding of `permFinset`. -/
lemma permFinset_def (G : Digraph V) :
    permFinset G = by classical exact Finset.univ.filter (IsPerm G) := rfl

/-- Membership in `permFinset G` characterizes `IsPerm G`. -/
@[simp]
theorem mem_permFinset_iff {G : Digraph V} {f : Equiv.Perm V} :
    f ∈ permFinset G ↔ IsPerm G f := by classical simp [permFinset]

/-- The finite set of derangements in a finite digraph `G`. -/
noncomputable def derangementFinset (G : Digraph V) : Finset (Equiv.Perm V) := by
  classical exact Finset.univ.filter (IsDerangement G)

/-- Definitional unfolding of `derangementFinset`. -/
lemma derangementFinset_def (G : Digraph V) :
    derangementFinset G = by classical exact Finset.univ.filter (IsDerangement G) := rfl

/-- Membership in `derangementFinset G` characterizes `IsDerangement G`. -/
@[simp]
theorem mem_derangementFinset_iff {G : Digraph V} {f : Equiv.Perm V} :
    f ∈ derangementFinset G ↔ IsDerangement G f := by classical simp [derangementFinset]

/-- On a finite vertex type, `permCount G` equals `(permFinset G).card`. -/
theorem permCount_eq_card_permFinset (G : Digraph V) : permCount G = (permFinset G).card :=
  Nat.subtype_card (permFinset G) fun _ ↦ mem_permFinset_iff

/-- On a finite vertex type, `derangementCount G` equals `(derangementFinset G).card`. -/
theorem derangementCount_eq_card_derangementFinset (G : Digraph V) :
    derangementCount G = (derangementFinset G).card :=
  Nat.subtype_card (derangementFinset G) fun _ ↦ mem_derangementFinset_iff

end FinsetHelpers

private theorem isPerm_permCongr_iff {e : V ≃ W} {G : Digraph V} {H : Digraph W}
    (hGH : ∀ u v, H.Adj (e u) (e v) ↔ G.Adj u v) {f : Equiv.Perm V} :
    IsPerm H (e.permCongr f) ↔ IsPerm G f := by
  refine ⟨fun hf v ↦ ?_, fun hf w ↦ ?_⟩
  · have hv := hf (e v)
    simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply] at hv
    exact hv.elim (fun h ↦ Or.inl (e.injective h)) fun h ↦ Or.inr ((hGH v (f v)).mp h)
  · rcases hf (e.symm w) with heq | hadj
    · left; simp only [Equiv.permCongr_apply, heq, Equiv.apply_symm_apply]
    · right
      have hadj' := (hGH (e.symm w) (f (e.symm w))).mpr hadj
      simpa only [Equiv.permCongr_apply, Equiv.apply_symm_apply] using hadj'

/-- Digraph isomorphism invariance of `permCount`. -/
theorem permCount_eq_of_equiv (e : V ≃ W) {G : Digraph V} {H : Digraph W}
    (hGH : ∀ u v, H.Adj (e u) (e v) ↔ G.Adj u v) : permCount G = permCount H :=
  Nat.card_congr (Equiv.subtypeEquiv e.permCongr fun _ ↦ (isPerm_permCongr_iff hGH).symm)

/-- Digraph isomorphism invariance of `derangementCount`. -/
theorem derangementCount_eq_of_equiv (e : V ≃ W) {G : Digraph V} {H : Digraph W}
    (hGH : ∀ u v, H.Adj (e u) (e v) ↔ G.Adj u v) :
    derangementCount G = derangementCount H := by
  refine Nat.card_congr (Equiv.subtypeEquiv e.permCongr fun f ↦ ?_)
  have hfix : (∀ w : W, e.permCongr f w ≠ w) ↔ (∀ v : V, f v ≠ v) :=
    ⟨fun h v heq ↦ h (e v) (by simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply, heq]),
     fun h w heq ↦ h (e.symm w) (e.injective (by
       simpa only [Equiv.permCongr_apply, Equiv.apply_symm_apply] using heq))⟩
  exact (and_congr (isPerm_permCongr_iff hGH) hfix).symm

/-- Digraph isomorphism invariance of `derangementPermRatio`. -/
theorem derangementPermRatio_eq_of_equiv (e : V ≃ W) {G : Digraph V} {H : Digraph W}
    (hGH : ∀ u v, H.Adj (e u) (e v) ↔ G.Adj u v) :
    derangementPermRatio G = derangementPermRatio H := by
  rw [derangementPermRatio_def, derangementPermRatio_def,
    permCount_eq_of_equiv e hGH, derangementCount_eq_of_equiv e hGH]

/-- Digraph isomorphism invariance of `permCount` via `Digraph.Iso`. -/
theorem permCount_eq_of_iso {G : Digraph V} {H : Digraph W} (φ : G.Iso H) :
    permCount G = permCount H :=
  permCount_eq_of_equiv φ.toEquiv fun _ _ ↦ φ.map_rel_iff

/-- Digraph isomorphism invariance of `derangementCount` via `Digraph.Iso`. -/
theorem derangementCount_eq_of_iso {G : Digraph V} {H : Digraph W} (φ : G.Iso H) :
    derangementCount G = derangementCount H :=
  derangementCount_eq_of_equiv φ.toEquiv fun _ _ ↦ φ.map_rel_iff

/-- Digraph isomorphism invariance of `derangementPermRatio` via `Digraph.Iso`. -/
theorem derangementPermRatio_eq_of_iso {G : Digraph V} {H : Digraph W} (φ : G.Iso H) :
    derangementPermRatio G = derangementPermRatio H :=
  derangementPermRatio_eq_of_equiv φ.toEquiv fun _ _ ↦ φ.map_rel_iff

/-- Two digraphs with identical off-diagonal adjacencies have the same permutations. -/
theorem isPerm_iff_of_adj_ne {G H : Digraph V} (h : ∀ u v, u ≠ v → (H.Adj u v ↔ G.Adj u v))
    (f : Equiv.Perm V) : IsPerm H f ↔ IsPerm G f := by
  constructor <;> intro hf v
  · rcases hf v with heq | hadj
    · exact Or.inl heq
    · by_cases hfv : f v = v
      · exact Or.inl hfv
      · exact Or.inr ((h v (f v) (Ne.symm hfv)).mp hadj)
  · rcases hf v with heq | hadj
    · exact Or.inl heq
    · by_cases hfv : f v = v
      · exact Or.inl hfv
      · exact Or.inr ((h v (f v) (Ne.symm hfv)).mpr hadj)

/-- Two digraphs with identical off-diagonal adjacencies have the same derangements. -/
theorem isDerangement_iff_of_adj_ne {G H : Digraph V}
    (h : ∀ u v, u ≠ v → (H.Adj u v ↔ G.Adj u v)) (f : Equiv.Perm V) :
    IsDerangement H f ↔ IsDerangement G f :=
  and_congr (isPerm_iff_of_adj_ne h f) Iff.rfl

/-- Two digraphs with identical off-diagonal adjacencies have the same `permCount`. -/
theorem permCount_eq_of_adj_ne {G H : Digraph V}
    (h : ∀ u v, u ≠ v → (H.Adj u v ↔ G.Adj u v)) : permCount H = permCount G :=
  Nat.card_congr (Equiv.subtypeEquivRight (isPerm_iff_of_adj_ne h))

/-- Two digraphs with identical off-diagonal adjacencies have the same `derangementCount`. -/
theorem derangementCount_eq_of_adj_ne {G H : Digraph V}
    (h : ∀ u v, u ≠ v → (H.Adj u v ↔ G.Adj u v)) :
    derangementCount H = derangementCount G :=
  Nat.card_congr (Equiv.subtypeEquivRight (isDerangement_iff_of_adj_ne h))

/-- Two digraphs with identical off-diagonal adjacencies have the same `derangementPermRatio`. -/
theorem derangementPermRatio_eq_of_adj_ne {G H : Digraph V}
    (h : ∀ u v, u ≠ v → (H.Adj u v ↔ G.Adj u v)) :
    derangementPermRatio H = derangementPermRatio G := by
  rw [derangementPermRatio_def, derangementPermRatio_def,
    permCount_eq_of_adj_ne h, derangementCount_eq_of_adj_ne h]

/-- Stripping self-loops via `Digraph.loopless` preserves `IsPerm`. -/
@[simp]
theorem isPerm_loopless_iff (G : Digraph V) (f : Equiv.Perm V) :
    IsPerm G.loopless f ↔ IsPerm G f :=
  isPerm_iff_of_adj_ne (fun _ _ hne ↦ by simp [hne]) f

/-- Stripping self-loops via `Digraph.loopless` preserves `IsDerangement`. -/
@[simp]
theorem isDerangement_loopless_iff (G : Digraph V) (f : Equiv.Perm V) :
    IsDerangement G.loopless f ↔ IsDerangement G f :=
  isDerangement_iff_of_adj_ne (fun _ _ hne ↦ by simp [hne]) f

/-- Stripping self-loops via `Digraph.loopless` preserves `permCount`. -/
@[simp]
theorem permCount_loopless (G : Digraph V) : permCount G.loopless = permCount G :=
  permCount_eq_of_adj_ne fun _ _ hne ↦ by simp [hne]

/-- Stripping self-loops via `Digraph.loopless` preserves `derangementCount`. -/
@[simp]
theorem derangementCount_loopless (G : Digraph V) :
    derangementCount G.loopless = derangementCount G :=
  derangementCount_eq_of_adj_ne fun _ _ hne ↦ by simp [hne]

/-- Stripping self-loops via `Digraph.loopless` preserves `derangementPermRatio`. -/
@[simp]
theorem derangementPermRatio_loopless (G : Digraph V) :
    derangementPermRatio G.loopless = derangementPermRatio G :=
  derangementPermRatio_eq_of_adj_ne fun _ _ hne ↦ by simp [hne]

/-- The set of all derangement-to-permutation ratios realized by nonempty finite digraphs. -/
def derangementPermRatioSet : Set ℝ :=
  {q : ℝ | ∃ (n : ℕ) (G : Digraph (Fin n)), 0 < n ∧ derangementPermRatio G = q}

/-- Definitional unfolding of `derangementPermRatioSet`. -/
lemma derangementPermRatioSet_def :
    derangementPermRatioSet =
      {q : ℝ | ∃ (n : ℕ) (G : Digraph (Fin n)), 0 < n ∧ derangementPermRatio G = q} := rfl

/-- Membership in `derangementPermRatioSet`. -/
@[simp]
theorem mem_derangementPermRatioSet_iff {q : ℝ} :
    q ∈ derangementPermRatioSet ↔
      ∃ (n : ℕ) (G : Digraph (Fin n)), 0 < n ∧ derangementPermRatio G = q := Iff.rfl

/-- Every nonempty finite digraph has its ratio in `derangementPermRatioSet`. -/
theorem mem_derangementPermRatioSet_of_finite [Finite V] [Nonempty V] (G : Digraph V) :
    derangementPermRatio G ∈ derangementPermRatioSet := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin V
  have hn : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := Nat.eq_zero_of_not_pos h0
    subst hn0
    exact Fin.elim0 (e (Classical.arbitrary V))
  refine ⟨n, ⟨fun u v ↦ G.Adj (e.symm u) (e.symm v)⟩, hn, ?_⟩
  exact (derangementPermRatio_eq_of_equiv e fun u v ↦ by simp only [Equiv.symm_apply_apply]).symm

/-- Every ratio in `derangementPermRatioSet` is realized by a nonempty loopless finite digraph. -/
theorem mem_derangementPermRatioSet_iff_loopless {q : ℝ} :
    q ∈ derangementPermRatioSet ↔
      ∃ (n : ℕ) (G : Digraph (Fin n)),
        0 < n ∧ G.IsLoopless ∧ derangementPermRatio G = q :=
  ⟨fun ⟨n, G, hn, hq⟩ ↦ ⟨n, G.loopless, hn, Digraph.isLoopless_loopless G,
      hq ▸ derangementPermRatio_loopless G⟩,
   fun ⟨n, G, hn, _, hq⟩ ↦ ⟨n, G, hn, hq⟩⟩

end DigraphPermutations

section CycleBoundary

/-- Successor vertex on a directed `ℓ`-cycle, mapping `j` to `(j + 1) mod ℓ`. -/
def nextPart (ℓ : ℕ) (j : Fin ℓ) : Fin ℓ :=
  ⟨(j.val + 1) % ℓ, Nat.mod_lt _ j.pos⟩

/-- Definitional unfolding of `nextPart`. -/
lemma nextPart_def (ℓ : ℕ) (j : Fin ℓ) :
    nextPart ℓ j = ⟨(j.val + 1) % ℓ, Nat.mod_lt _ j.pos⟩ := rfl

/-- Value of `nextPart ℓ j` in `ℕ`. -/
@[simp]
theorem nextPart_val (ℓ : ℕ) (j : Fin ℓ) : (nextPart ℓ j).val = (j.val + 1) % ℓ := rfl

/-- For `2 ≤ ℓ`, `nextPart ℓ` has no fixed points. -/
theorem nextPart_ne_self {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (j : Fin ℓ) : nextPart ℓ j ≠ j := by
  intro heq
  have hval := congrArg Fin.val heq
  simp only [nextPart_val] at hval
  by_cases hj : j.val + 1 < ℓ
  · rw [Nat.mod_eq_of_lt hj] at hval; omega
  · have hj_eq : j.val + 1 = ℓ := by omega
    rw [hj_eq, Nat.mod_self] at hval; omega

/-- `nextPart ℓ` as a permutation of `Fin ℓ`. -/
def nextPartEquiv (ℓ : ℕ) : Equiv.Perm (Fin ℓ) where
  toFun := nextPart ℓ
  invFun j := ⟨(j.val + (ℓ - 1)) % ℓ, Nat.mod_lt _ j.pos⟩
  left_inv j := by
    ext
    have hpos : 0 < ℓ := j.pos
    have hj : j.val < ℓ := j.isLt
    simp only [nextPart_val, Nat.mod_add_mod]
    have hsum : j.val + 1 + (ℓ - 1) = j.val + ℓ := by omega
    rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
  right_inv j := by
    ext
    have hpos : 0 < ℓ := j.pos
    have hj : j.val < ℓ := j.isLt
    simp only [nextPart_val, Nat.mod_add_mod]
    have hsum : j.val + (ℓ - 1) + 1 = j.val + ℓ := by omega
    rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hj]

/-- Applying `nextPartEquiv ℓ` evaluates to `nextPart ℓ`. -/
@[simp]
theorem nextPartEquiv_apply (ℓ : ℕ) (j : Fin ℓ) : nextPartEquiv ℓ j = nextPart ℓ j := rfl

/-- Value of `(nextPartEquiv ℓ).symm j` in `ℕ`. -/
@[simp]
theorem nextPartEquiv_symm_apply_val (ℓ : ℕ) (j : Fin ℓ) :
    ((nextPartEquiv ℓ).symm j).val = (j.val + (ℓ - 1)) % ℓ := rfl

/-- `nextPart ℓ` is injective. -/
theorem nextPart_injective (ℓ : ℕ) : Function.Injective (nextPart ℓ) :=
  (nextPartEquiv ℓ).injective

/-- `nextPart ℓ` is bijective. -/
theorem nextPart_bijective (ℓ : ℕ) : Function.Bijective (nextPart ℓ) :=
  (nextPartEquiv ℓ).bijective

/-- Applying `nextPart ℓ` after `(nextPartEquiv ℓ).symm` is the identity. -/
theorem nextPart_symm_apply (ℓ : ℕ) (c : Fin ℓ) :
    nextPart ℓ ((nextPartEquiv ℓ).symm c) = c :=
  (nextPartEquiv ℓ).apply_symm_apply c

private theorem iterate_nextPart_zero_val {ℓ : ℕ} (hℓ : 0 < ℓ) (n : ℕ) :
    ((nextPart ℓ)^[n] ⟨0, hℓ⟩).val = n % ℓ := by
  induction n with
  | zero => simp [Nat.zero_mod]
  | succ n ih => rw [Function.iterate_succ_apply', nextPart_val, ih, Nat.mod_add_mod]

/-- Iterating `nextPart ℓ` `c.val` times from `0` reaches `c`. -/
theorem iterate_nextPart_zero {ℓ : ℕ} (c : Fin ℓ) :
    (nextPart ℓ)^[c.val] ⟨0, c.pos⟩ = c := by
  ext; rw [iterate_nextPart_zero_val c.pos c.val, Nat.mod_eq_of_lt c.isLt]

/-- The empty digraph on one vertex has zero derangements. -/
theorem derangementCount_bot_fin_one : derangementCount (⊥ : Digraph (Fin 1)) = 0 := by
  rw [derangementCount_def, Nat.card_eq_zero]
  exact Or.inl ⟨fun ⟨f, hf⟩ ↦ hf.2 0 (Subsingleton.elim (f 0) 0)⟩

/-- The empty digraph on one vertex has exactly one permutation. -/
theorem permCount_bot_fin_one : permCount (⊥ : Digraph (Fin 1)) = 1 := by
  rw [permCount_def]
  exact Nat.card_eq_of_equiv_fin
    ⟨fun _ ↦ 0, fun _ ↦ ⟨1, isPerm_one _⟩, fun ⟨f, _⟩ ↦ Subtype.ext (Subsingleton.elim 1 f),
      fun _ ↦ Subsingleton.elim _ _⟩

/-- The empty digraph on one vertex witnesses `0 ∈ derangementPermRatioSet`. -/
theorem zero_mem_derangementPermRatioSet : (0 : ℝ) ∈ derangementPermRatioSet := by
  refine ⟨1, ⊥, Nat.zero_lt_one, ?_⟩
  rw [derangementPermRatio_def, derangementCount_bot_fin_one, Nat.cast_zero, zero_div]

/-- The directed cycle of length `ℓ` on `Fin ℓ`, with arcs `u → (u + 1) mod ℓ`. -/
def cycleDigraph (ℓ : ℕ) : Digraph (Fin ℓ) where
  Adj u v := v.val = (u.val + 1) % ℓ

/-- Definitional unfolding of `cycleDigraph`. -/
lemma cycleDigraph_def (ℓ : ℕ) :
    cycleDigraph ℓ = ⟨fun u v ↦ v.val = (u.val + 1) % ℓ⟩ := rfl

/-- Adjacency in `cycleDigraph ℓ`. -/
@[simp, grind =]
theorem cycleDigraph_adj (ℓ : ℕ) (u v : Fin ℓ) :
    (cycleDigraph ℓ).Adj u v ↔ v.val = (u.val + 1) % ℓ := Iff.rfl

/-- Adjacency in `cycleDigraph ℓ` in terms of `nextPart`. -/
theorem cycleDigraph_adj_iff_nextPart (ℓ : ℕ) (u v : Fin ℓ) :
    (cycleDigraph ℓ).Adj u v ↔ v = nextPart ℓ u := by
  rw [cycleDigraph_adj, Fin.ext_iff, nextPart_val]

/-- For `2 ≤ ℓ`, `cycleDigraph ℓ` is loopless. -/
theorem isLoopless_cycleDigraph {ℓ : ℕ} (hℓ : 2 ≤ ℓ) : (cycleDigraph ℓ).IsLoopless := by
  intro v hadj
  rw [cycleDigraph_adj_iff_nextPart] at hadj
  exact nextPart_ne_self hℓ v hadj.symm

private theorem cycleDigraph_isPerm_nextPartEquiv (ℓ : ℕ) :
    IsPerm (cycleDigraph ℓ) (nextPartEquiv ℓ) :=
  fun v ↦ Or.inr ((cycleDigraph_adj_iff_nextPart ℓ v (nextPart ℓ v)).mpr rfl)

private theorem cycleDigraph_isDerangement_nextPartEquiv {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    IsDerangement (cycleDigraph ℓ) (nextPartEquiv ℓ) :=
  ⟨cycleDigraph_isPerm_nextPartEquiv ℓ, fun v ↦ nextPart_ne_self hℓ v⟩

private theorem cycleDigraph_isPerm_cases {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {f : Equiv.Perm (Fin ℓ)}
    (hf : IsPerm (cycleDigraph ℓ) f) : f = 1 ∨ f = nextPartEquiv ℓ := by
  by_cases hfix : ∃ u : Fin ℓ, f u = u
  · left
    obtain ⟨u, hu⟩ := hfix
    have hstep : ∀ v : Fin ℓ, f v = v → f (nextPart ℓ v) = nextPart ℓ v := by
      intro v hv
      obtain ⟨w, hw⟩ := f.surjective (nextPart ℓ v)
      rcases hf w with hw_fix | hw_adj
      · have hw_eq : w = nextPart ℓ v := hw_fix.symm.trans hw
        rw [← hw_eq, hw_fix]
      · rw [cycleDigraph_adj_iff_nextPart] at hw_adj
        have hwv : w = v := nextPart_injective ℓ (hw_adj.symm.trans hw)
        rw [hwv, hv] at hw
        exact False.elim (nextPart_ne_self hℓ v hw.symm)
    have hall : ∀ n : ℕ, f ((nextPart ℓ)^[n] u) = (nextPart ℓ)^[n] u := by
      intro n
      induction n with
      | zero => simpa using hu
      | succ n ih => rw [Function.iterate_succ_apply']; exact hstep _ ih
    have h0 : f ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
      have hiter : ∀ m : ℕ, ((nextPart ℓ)^[m] u).val = (u.val + m) % ℓ := by
        intro m
        induction m with
        | zero => simp [Nat.mod_eq_of_lt u.isLt]
        | succ m ihm =>
          rw [Function.iterate_succ_apply', nextPart_val, ihm, Nat.mod_add_mod, Nat.add_assoc]
      have hreach : (nextPart ℓ)^[ℓ - u.val] u = ⟨0, by omega⟩ := by
        ext; rw [hiter]; have hsum : u.val + (ℓ - u.val) = ℓ := by omega
        rw [hsum, Nat.mod_self]
      rw [← hreach]; exact hall (ℓ - u.val)
    have hzero_iter : ∀ m : ℕ,
        f ((nextPart ℓ)^[m] ⟨0, by omega⟩) = (nextPart ℓ)^[m] ⟨0, by omega⟩ := by
      intro m
      induction m with
      | zero => simpa using h0
      | succ m ihm => rw [Function.iterate_succ_apply']; exact hstep _ ihm
    exact Equiv.ext fun v ↦ by simpa [iterate_nextPart_zero v] using hzero_iter v.val
  · right
    push Not at hfix
    refine Equiv.ext fun v ↦ ?_
    rw [nextPartEquiv_apply, ← cycleDigraph_adj_iff_nextPart]
    exact (hf v).resolve_left (hfix v)

/-- For `2 ≤ ℓ`, `cycleDigraph ℓ` has a unique derangement. -/
theorem derangementCount_cycleDigraph {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    derangementCount (cycleDigraph ℓ) = 1 := by
  rw [derangementCount_def]
  refine Nat.card_eq_of_equiv_fin ⟨fun _ ↦ 0,
    fun _ ↦ ⟨nextPartEquiv ℓ, cycleDigraph_isDerangement_nextPartEquiv hℓ⟩, ?_,
    fun _ ↦ Subsingleton.elim _ _⟩
  rintro ⟨f, hf⟩
  ext1
  rcases cycleDigraph_isPerm_cases hℓ hf.isPerm with rfl | rfl
  · exact False.elim (hf.2 ⟨0, by omega⟩ rfl)
  · rfl

/-- For `2 ≤ ℓ`, `cycleDigraph ℓ` has exactly `2` permutations. -/
theorem permCount_cycleDigraph {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    permCount (cycleDigraph ℓ) = 2 := by
  rw [permCount_def]
  refine Nat.card_eq_of_equiv_fin ?_
  have hne : (nextPartEquiv ℓ : Equiv.Perm (Fin ℓ)) ≠ 1 := by
    intro heq
    exact nextPart_ne_self hℓ ⟨0, by omega⟩ (by simpa using DFunLike.congr_fun heq ⟨0, by omega⟩)
  refine ⟨fun ⟨f, _⟩ ↦ by classical exact if f = 1 then 0 else 1,
    fun i ↦ if i = 0 then ⟨1, isPerm_one (cycleDigraph ℓ)⟩
      else ⟨nextPartEquiv ℓ, cycleDigraph_isPerm_nextPartEquiv ℓ⟩, ?_, ?_⟩
  · rintro ⟨f, hf⟩
    rcases cycleDigraph_isPerm_cases hℓ hf with rfl | rfl <;> simp [hne]
  · intro i
    fin_cases i <;> simp [hne]

/-- For `2 ≤ ℓ`, the derangement-to-permutation ratio of `cycleDigraph ℓ` is `1 / 2`. -/
theorem derangementPermRatio_cycleDigraph {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    derangementPermRatio (cycleDigraph ℓ) = 1 / 2 := by
  rw [derangementPermRatio_def, derangementCount_cycleDigraph hℓ, permCount_cycleDigraph hℓ]
  norm_num

/-- The directed 2-cycle witnesses `1 / 2 ∈ derangementPermRatioSet`. -/
theorem half_mem_derangementPermRatioSet : (1 / 2 : ℝ) ∈ derangementPermRatioSet :=
  ⟨2, cycleDigraph 2, Nat.zero_lt_two, derangementPermRatio_cycleDigraph le_rfl⟩

/-- Non-vacuity witness on `Fin 3`: `cycleDigraph 3` is loopless with `1` derangement,
`2` permutations, and ratio `1 / 2`. -/
theorem cycleDigraph_three_witness :
    (cycleDigraph 3).IsLoopless ∧ derangementCount (cycleDigraph 3) = 1 ∧
      permCount (cycleDigraph 3) = 2 ∧ derangementPermRatio (cycleDigraph 3) = 1 / 2 :=
  ⟨isLoopless_cycleDigraph (by decide), derangementCount_cycleDigraph (by decide),
    permCount_cycleDigraph (by decide), derangementPermRatio_cycleDigraph (by decide)⟩

end CycleBoundary

end Papers.arxiv_2101_02995

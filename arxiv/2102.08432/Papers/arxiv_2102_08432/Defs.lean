module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shinya Fujita, Sergey Kitaev, Shizuka Sato,
   Li-Da Tong, "On properly ordered coloring of vertices in a vertex-weighted graph",
   arXiv:2102.08432, https://arxiv.org/abs/2102.08432, DOI:
   https://doi.org/10.1007/s11083-021-09554-7. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.DirectedPathCycle
public import PaperLib.Combinatorics.SimpleGraph.AcyclicOrientation
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Paths

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.Order

/-!
# Properly Ordered Colorings: Core Definitions and Basic API

This module establishes the foundational definitions and API for properly ordered colorings (POCs)
of vertex-weighted simple graphs from Fujita–Kitaev–Sato–Tong (`arXiv:2102.08432`), built directly
on canonical `SimpleGraph`, `SimpleGraph.Coloring`, `SimpleGraph.Walk.IsPath`, `Digraph`,
`Digraph.IsDirectedPath`, `Digraph.IsOrientationOf`, `Digraph.IsAcyclic`, and
`TauCeti.ArrowWalk` carriers.

## Main declarations

- `IsPOC`, `POCColorable`, `chiPOC`: properly ordered colorings of `(G, w)` and the POC
  chromatic number $\chi_{POC}(G, w)$.
- `maxPOCColors`, `chiPOCBound`: the maximum POC chromatic number $f(G)$ over all weightings and
  the bounded-weight invariant $\chi_{POC}(G; t)$.
- `longestPathOrder`: the maximum number of vertices $\ell(G)$ of a simple path in `G`.
- `IsGoodAcyclicOrientation`, `longestDirectedPathOrder`, `minGoodDirectedPathOrder`:
  weight-compatible acyclic orientations, longest directed path order $\ell'(D)$ (via
  `Digraph.IsDirectedPath`), and $\ell'(G, w)$.

## Source correspondence

- `main.tex`:
  - Section 1 (Definition of POC, $\chi_{POC}(G, w)$, $f(G)$, $\ell(G)$, $\chi_{POC}(G; t)$,
    good acyclic orientations, $\ell'(D)$, $\ell'(G, w)$, and weight-compression reduction).

## Formalization Notes

None in this core definitions module.
-/

public section

open Finset Function

namespace Papers.arxiv_2102_08432

section POC

variable {V α β : Type*}

/-- A vertex coloring `c : V → β` is a *properly ordered coloring* (POC) of the vertex-weighted
simple graph `(G, w)` if every edge `uv` satisfies `c(v) < c(u)` when `w(v) < w(u)` and
`c(u) ≠ c(v)` when `w(u) = w(v)`. -/
def IsPOC [LT α] [LT β] (G : SimpleGraph V) (w : V → α) (c : V → β) : Prop :=
  ∀ ⦃u v : V⦄, G.Adj u v → (w v < w u → c v < c u) ∧ (w u = w v → c u ≠ c v)

/-- Definitional unfolding of `IsPOC`. -/
lemma isPOC_def [LT α] [LT β] (G : SimpleGraph V) (w : V → α) (c : V → β) :
    IsPOC G w c =
      ∀ ⦃u v : V⦄, G.Adj u v → (w v < w u → c v < c u) ∧ (w u = w v → c u ≠ c v) := by rfl

@[simp, grind =]
theorem isPOC_iff [LT α] [LT β] {G : SimpleGraph V} {w : V → α} {c : V → β} :
    IsPOC G w c ↔ ∀ ⦃u v : V⦄, G.Adj u v → (w v < w u → c v < c u) ∧ (w u = w v → c u ≠ c v) := by
  rfl

/-- Alternative symmetric characterization of `IsPOC`: proper coloring plus strict monotonicity
along strictly weight-increasing edges. -/
theorem isPOC_iff_proper_and_lt [LinearOrder α] [Preorder β] {G : SimpleGraph V}
    {w : V → α} {c : V → β} :
    IsPOC G w c ↔
      (∀ ⦃u v : V⦄, G.Adj u v → c u ≠ c v) ∧
        ∀ ⦃u v : V⦄, G.Adj u v → w u < w v → c u < c v := by
  rw [isPOC_iff]
  refine ⟨fun h ↦ ⟨fun u v huv ↦ ?_, fun u v huv hlt ↦ (h huv.symm).1 hlt⟩,
    fun ⟨hne, hlt⟩ u v huv ↦ ⟨fun hw ↦ hlt huv.symm hw, fun _ ↦ hne huv⟩⟩
  rcases lt_trichotomy (w u) (w v) with h1 | h2 | h3
  · exact ne_of_lt ((h huv.symm).1 h1)
  · exact (h huv).2 h2
  · exact ne_of_gt ((h huv).1 h3)

/-- Under a POC, any adjacent pair with `w u < w v` satisfies `c u < c v`. -/
theorem IsPOC.lt_of_adj [LT α] [LT β] {G : SimpleGraph V} {w : V → α} {c : V → β}
    (hc : IsPOC G w c) {u v : V} (huv : G.Adj u v) (hw : w u < w v) : c u < c v :=
  (isPOC_iff.mp hc huv.symm).1 hw

/-- Under a POC, any adjacent pair receives distinct colors. -/
theorem IsPOC.ne_of_adj [LinearOrder α] [Preorder β] {G : SimpleGraph V} {w : V → α} {c : V → β}
    (hc : IsPOC G w c) {u v : V} (huv : G.Adj u v) : c u ≠ c v :=
  (isPOC_iff_proper_and_lt.mp hc).1 huv

/-- Every POC on `(G, w)` defines a proper graph coloring of `G`. -/
def IsPOC.toColoring [LinearOrder α] [Preorder β] {G : SimpleGraph V} {w : V → α} {c : V → β}
    (hc : IsPOC G w c) : G.Coloring β :=
  SimpleGraph.Coloring.mk c fun huv ↦ hc.ne_of_adj huv

@[simp]
theorem IsPOC.toColoring_apply [LinearOrder α] [Preorder β] {G : SimpleGraph V} {w : V → α}
    {c : V → β} (hc : IsPOC G w c) (v : V) : hc.toColoring v = c v := by rfl

/-- On an edgeless graph `⊥`, every coloring is a POC. -/
theorem isPOC_bot [LT α] [LT β] (w : V → α) (c : V → β) : IsPOC (⊥ : SimpleGraph V) w c :=
  isPOC_iff.mpr fun _ _ h ↦ h.elim

/-- Subgraph monotonicity for POCs: if `G ≤ H` then any POC on `(H, w)` is a POC on `(G, w)`. -/
theorem IsPOC.mono [LT α] [LT β] {G H : SimpleGraph V} (hle : G ≤ H) {w : V → α} {c : V → β}
    (hc : IsPOC H w c) : IsPOC G w c :=
  isPOC_iff.mpr fun _ _ huv ↦ isPOC_iff.mp hc (hle huv)

/-- Pulling back a POC along a simple-graph homomorphism `φ : G →g H`. -/
theorem IsPOC.comp_hom [LT α] [LT β] {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G →g H) {w : W → α} {c : W → β} (hc : IsPOC H w c) :
    IsPOC G (w ∘ φ) (c ∘ φ) :=
  isPOC_iff.mpr fun _ _ huv ↦ isPOC_iff.mp hc (φ.map_adj huv)

/-- Monotone post-composition of weights and colors preserves `IsPOC` when weight strictness is
reflected and color strictness is preserved. -/
theorem IsPOC.comp_strictMono {α' β' : Type*} [LinearOrder α] [LinearOrder α']
    [LinearOrder β] [Preorder β'] {G : SimpleGraph V} {w : V → α} {c : V → β}
    (hc : IsPOC G w c) {f : α → α'} (hf : StrictMono f) {g : β → β'} (hg : StrictMono g) :
    IsPOC G (f ∘ w) (g ∘ c) := by
  rw [isPOC_iff_proper_and_lt]
  exact ⟨fun _ _ huv heq ↦ hc.ne_of_adj huv (hg.injective heq),
    fun _ _ huv hlt ↦ hg (hc.lt_of_adj huv (hf.lt_iff_lt.mp hlt))⟩

/-- Post-composing a weight function with a strictly monotone map preserves `IsPOC` exactly. -/
theorem isPOC_comp_strictMono_iff {α' : Type*} [LinearOrder α] [LinearOrder α'] [LT β]
    {G : SimpleGraph V} {w : V → α} {c : V → β} {f : α → α'} (hf : StrictMono f) :
    IsPOC G (f ∘ w) c ↔ IsPOC G w c := by
  simp only [isPOC_iff, Function.comp_apply, hf.lt_iff_lt, hf.injective.eq_iff]

/-- On a constant weight function, a POC is simply a proper vertex coloring. -/
theorem isPOC_const_iff [LinearOrder α] [Preorder β] {G : SimpleGraph V} (a : α) {c : V → β} :
    IsPOC G (fun _ ↦ a) c ↔ ∀ ⦃u v : V⦄, G.Adj u v → c u ≠ c v := by
  rw [isPOC_iff_proper_and_lt]
  simp

/-- `POCColorable G w θ` asserts that `(G, w)` admits a POC using at most `θ` colors (`Fin θ`). -/
def POCColorable [LT α] (G : SimpleGraph V) (w : V → α) (θ : ℕ) : Prop :=
  ∃ c : V → Fin θ, IsPOC G w c

/-- Definitional unfolding of `POCColorable`. -/
lemma pocColorable_def [LT α] (G : SimpleGraph V) (w : V → α) (θ : ℕ) :
    POCColorable G w θ = ∃ c : V → Fin θ, IsPOC G w c := by rfl

@[simp, grind =]
theorem pocColorable_iff [LT α] {G : SimpleGraph V} {w : V → α} {θ : ℕ} :
    POCColorable G w θ ↔ ∃ c : V → Fin θ, IsPOC G w c := by rfl

/-- Increasing the color palette preserves `POCColorable`. -/
theorem POCColorable.mono [LT α] {G : SimpleGraph V} {w : V → α} {θ θ' : ℕ}
    (h : POCColorable G w θ) (hle : θ ≤ θ') : POCColorable G w θ' := by
  obtain ⟨c, hc⟩ := pocColorable_iff.mp h
  refine pocColorable_iff.mpr ⟨fun v ↦ Fin.castLE hle (c v), isPOC_iff.mpr fun u v huv ↦ ?_⟩
  have h1 := isPOC_iff.mp hc huv
  refine ⟨fun hw ↦ ?_, fun hw heq ↦ h1.2 hw (Fin.ext (by simpa using congrArg Fin.val heq))⟩
  exact h1.1 hw

/-- Empty vertex types are `0`-POC-colorable. -/
theorem pocColorable_of_isEmpty [LT α] [IsEmpty V] (G : SimpleGraph V) (w : V → α) (θ : ℕ) :
    POCColorable G w θ :=
  pocColorable_iff.mpr ⟨isEmptyElim, isPOC_iff.mpr fun u ↦ isEmptyElim u⟩

/-- Nonempty vertex types are not `0`-POC-colorable. -/
theorem not_pocColorable_zero_of_nonempty [LT α] [Nonempty V] (G : SimpleGraph V) (w : V → α) :
    ¬ POCColorable G w 0 := by
  rw [pocColorable_iff]
  exact fun ⟨c, _⟩ ↦ Fin.elim0 (c (Classical.arbitrary V))

/-- Every finite weighted graph is `|V|`-POC-colorable by sorting vertices in nondecreasing order
of weights. -/
theorem pocColorable_card [LinearOrder α] [Fintype V] (G : SimpleGraph V) (w : V → α) :
    POCColorable G w (Fintype.card V) := by
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let p : Equiv.Perm (Fin (Fintype.card V)) := Tuple.sort (fun i ↦ w (e.symm i))
  let σ : V ≃ Fin (Fintype.card V) := e.trans p.symm
  have hmono : ∀ ⦃u v : V⦄, w u < w v → σ u < σ v := by
    intro u v huv
    by_contra hle
    have hge : σ v ≤ σ u := not_lt.mp hle
    have hsort := Tuple.monotone_sort (fun i ↦ w (e.symm i)) hge
    have heq_u : e.symm (p (σ u)) = u := by simp [σ]
    have heq_v : e.symm (p (σ v)) = v := by simp [σ]
    rw [Function.comp_apply, Function.comp_apply, heq_u, heq_v] at hsort
    exact not_lt_of_ge hsort huv
  refine pocColorable_iff.mpr ⟨σ, ?_⟩
  rw [isPOC_iff_proper_and_lt]
  exact ⟨fun _ _ huv h ↦ huv.ne (σ.injective h), fun _ _ _ hw ↦ hmono hw⟩

/-- The POC chromatic number $\chi_{POC}(G, w)$: the smallest `θ` for which `(G, w)` admits a POC
into `Fin θ` (equivalently `{1, ..., θ}`). -/
noncomputable def chiPOC [LT α] (G : SimpleGraph V) (w : V → α) : ℕ :=
  sInf {θ : ℕ | POCColorable G w θ}

/-- Definitional unfolding of `chiPOC`. -/
lemma chiPOC_def [LT α] (G : SimpleGraph V) (w : V → α) :
    chiPOC G w = sInf {θ : ℕ | POCColorable G w θ} := by rfl

/-- If `(G, w)` is `θ`-POC-colorable, then `chiPOC G w ≤ θ`. -/
theorem chiPOC_le [LT α] {G : SimpleGraph V} {w : V → α} {θ : ℕ}
    (h : POCColorable G w θ) : chiPOC G w ≤ θ := by
  rw [chiPOC_def]
  exact Nat.sInf_le h

/-- On a finite vertex type, `(G, w)` is `chiPOC G w`-POC-colorable. -/
theorem pocColorable_chiPOC [LinearOrder α] [Finite V] (G : SimpleGraph V) (w : V → α) :
    POCColorable G w (chiPOC G w) := by
  let _ : Fintype V := Fintype.ofFinite V
  rw [chiPOC_def]
  exact Nat.sInf_mem (s := {θ : ℕ | POCColorable G w θ})
    ⟨Fintype.card V, pocColorable_card G w⟩

/-- `chiPOC G w ≤ θ` if and only if `POCColorable G w θ`. -/
theorem chiPOC_le_iff [LinearOrder α] [Finite V] {G : SimpleGraph V} {w : V → α} {θ : ℕ} :
    chiPOC G w ≤ θ ↔ POCColorable G w θ :=
  ⟨fun h ↦ (pocColorable_chiPOC G w).mono h, chiPOC_le⟩

/-- `k ≤ chiPOC G w` if and only if `(G, w)` is not `l`-POC-colorable for any `l < k`. -/
theorem le_chiPOC_iff [LinearOrder α] [Finite V] {G : SimpleGraph V} {w : V → α} {k : ℕ} :
    k ≤ chiPOC G w ↔ ∀ l < k, ¬ POCColorable G w l :=
  ⟨fun hk _ hl hcol ↦ absurd (chiPOC_le hcol) (not_le_of_gt (hl.trans_le hk)),
    fun h ↦ not_lt.mp fun hlt ↦ h _ hlt (pocColorable_chiPOC G w)⟩

/-- `chiPOC G w = 0` if and only if `V` is empty. -/
theorem chiPOC_eq_zero_iff [LinearOrder α] [Finite V] (G : SimpleGraph V) (w : V → α) :
    chiPOC G w = 0 ↔ IsEmpty V := by
  refine ⟨fun h0 ↦ ?_, fun _ ↦ Nat.eq_zero_of_le_zero
    (chiPOC_le (pocColorable_of_isEmpty G w 0))⟩
  by_contra hne
  have _ : Nonempty V := not_isEmpty_iff.mp hne
  exact not_pocColorable_zero_of_nonempty G w (h0 ▸ pocColorable_chiPOC G w)

/-- Every nonempty finite weighted graph satisfies `1 ≤ chiPOC G w`. -/
theorem one_le_chiPOC [LinearOrder α] [Finite V] [Nonempty V] (G : SimpleGraph V) (w : V → α) :
    1 ≤ chiPOC G w :=
  Nat.pos_of_ne_zero (mt (chiPOC_eq_zero_iff G w).mp (not_isEmpty_of_nonempty V))

/-- Every finite weighted graph satisfies `chiPOC G w ≤ Fintype.card V`. -/
theorem chiPOC_le_card [LinearOrder α] [Fintype V] (G : SimpleGraph V) (w : V → α) :
    chiPOC G w ≤ Fintype.card V :=
  chiPOC_le (pocColorable_card G w)

/-- The ordinary chromatic number bounds `chiPOC G w` from below. -/
theorem chromaticNumber_le_chiPOC [LinearOrder α] [Finite V] (G : SimpleGraph V) (w : V → α) :
    G.chromaticNumber ≤ (chiPOC G w : ℕ∞) := by
  obtain ⟨c, hc⟩ := pocColorable_iff.mp (pocColorable_chiPOC G w)
  have hle := hc.toColoring.colorable.chromaticNumber_le
  simpa only [Fintype.card_fin] using hle

/-- For a constant weight function on a finite graph, `chiPOC G w` equals `G.chromaticNumber`. -/
theorem chiPOC_eq_chromaticNumber_of_const [LinearOrder α] [Finite V] (G : SimpleGraph V)
    (a : α) : (chiPOC G (fun _ ↦ a) : ℕ∞) = G.chromaticNumber := by
  refine le_antisymm ?_ (chromaticNumber_le_chiPOC G _)
  have hne : G.chromaticNumber ≠ ⊤ := by
    let _ : Fintype V := Fintype.ofFinite V
    exact ne_top_of_le_ne_top (ENat.natCast_ne_top _) G.chromaticNumber_le_card
  obtain ⟨C⟩ := SimpleGraph.colorable_of_chromaticNumber_ne_top hne
  have hcol : POCColorable G (fun _ ↦ a) G.chromaticNumber.toNat :=
    pocColorable_iff.mpr ⟨C, (isPOC_const_iff a).mpr fun _ _ huv ↦ C.valid huv⟩
  calc
    (chiPOC G (fun _ ↦ a) : ℕ∞) ≤ (G.chromaticNumber.toNat : ℕ∞) :=
      Nat.cast_le.mpr (chiPOC_le hcol)
    _ = G.chromaticNumber := ENat.natCast_toNat hne

/-- Subgraph monotonicity for `chiPOC`. -/
theorem chiPOC_mono_graph [LinearOrder α] [Finite V] {G H : SimpleGraph V} (hle : G ≤ H)
    (w : V → α) : chiPOC G w ≤ chiPOC H w := by
  obtain ⟨c, hc⟩ := pocColorable_iff.mp (pocColorable_chiPOC H w)
  exact chiPOC_le (pocColorable_iff.mpr ⟨c, hc.mono hle⟩)

/-- Pullback bound for `chiPOC` along a graph homomorphism `φ : G →g H`. -/
theorem chiPOC_comp_hom_le [LinearOrder α] {W : Type*} [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (φ : G →g H) (w : W → α) :
    chiPOC G (w ∘ φ) ≤ chiPOC H w := by
  obtain ⟨c, hc⟩ := pocColorable_iff.mp (pocColorable_chiPOC H w)
  exact chiPOC_le (pocColorable_iff.mpr ⟨c ∘ φ, hc.comp_hom φ⟩)

/-- Strictly monotone re-indexing of weights preserves `chiPOC`. -/
@[simp]
theorem chiPOC_comp_strictMono {α' : Type*} [LinearOrder α] [LinearOrder α']
    (G : SimpleGraph V) (w : V → α) {f : α → α'} (hf : StrictMono f) :
    chiPOC G (f ∘ w) = chiPOC G w := by
  simp only [chiPOC_def, pocColorable_def, isPOC_comp_strictMono_iff hf]

/-- Any weight function `w : V → α` on a finite vertex type with `|(Set.range w)| ≤ t` compresses
to a surjective weight function `w' : V → Fin t'` with `t' ≤ t` and identical POC chromatic
number (the paper's standing reduction to `{1, ..., t'}`). -/
theorem exists_surj_fin_weight_of_ncard_le [LinearOrder α] [Finite V] (G : SimpleGraph V)
    (w : V → α) {t : ℕ} (ht : (Set.range w).ncard ≤ t) :
    ∃ (t' : ℕ) (w' : V → Fin t'), t' ≤ t ∧ Surjective w' ∧ chiPOC G w' = chiPOC G w ∧
      ∀ u v : V, (w' u < w' v ↔ w u < w v) ∧ (w' u = w' v ↔ w u = w v) := by
  let S := Set.range w
  have hfin : S.Finite := Set.finite_range w
  let _ : Fintype S := hfin.fintype
  let t' := Fintype.card S
  have ht'_eq : t' = S.ncard := by
    rw [Set.ncard_eq_toFinset_card S hfin]
    exact (Set.Finite.card_toFinset hfin).symm
  have hle : t' ≤ t := ht'_eq.symm ▸ ht
  let e : S ≃o Fin t' := (Fintype.orderIsoFinOfCardEq S rfl).symm
  let w' : V → Fin t' := fun v ↦ e ⟨w v, v, rfl⟩
  refine ⟨t', w', hle, ?_, ?_, fun u v ↦ ?_⟩
  · intro y
    obtain ⟨⟨a, v, rfl⟩, hv⟩ := e.surjective y
    exact ⟨v, hv⟩
  · have hstrict : ∀ u v : V, (w' u < w' v ↔ w u < w v) ∧ (w' u = w' v ↔ w u = w v) := fun u v ↦
      ⟨e.lt_iff_lt, e.injective.eq_iff.trans Subtype.ext_iff⟩
    simp only [chiPOC_def, pocColorable_def, isPOC_iff]
    congr 1; ext θ; constructor <;> rintro ⟨c, hc⟩ <;> refine ⟨c, fun u v huv ↦ ?_⟩
    · have h := hc huv
      exact ⟨fun hw ↦ h.1 ((hstrict v u).1.mpr hw), fun hw ↦ h.2 ((hstrict u v).2.mpr hw)⟩
    · have h := hc huv
      exact ⟨fun hw ↦ h.1 ((hstrict v u).1.mp hw), fun hw ↦ h.2 ((hstrict u v).2.mp hw)⟩
  · exact ⟨e.lt_iff_lt, e.injective.eq_iff.trans Subtype.ext_iff⟩

private lemma ncard_range_le_card [Fintype V] (w : V → α) :
    (Set.range w).ncard ≤ Fintype.card V := by
  rw [← Set.image_univ]
  calc
    (w '' Set.univ).ncard ≤ (Set.univ : Set V).ncard := Set.ncard_image_le (Set.toFinite _)
    _ = Fintype.card V := by rw [Set.ncard_univ, Nat.card_eq_fintype_card]

/-- Any weight function `w : V → α` on a finite vertex type compresses to a weight function into
`Fin |V|` with identical POC chromatic number. -/
theorem exists_fin_card_weight [LinearOrder α] [Fintype V] (G : SimpleGraph V) (w : V → α) :
    ∃ w' : V → Fin (Fintype.card V), chiPOC G w' = chiPOC G w := by
  obtain ⟨t', w', ht', -, heq, -⟩ :=
    exists_surj_fin_weight_of_ncard_le G w (ncard_range_le_card w)
  refine ⟨Fin.castLE ht' ∘ w', ?_⟩
  have hstrict : StrictMono (Fin.castLE ht') := fun _ _ h ↦ h
  rw [chiPOC_comp_strictMono G w' hstrict, heq]

/-- Any weight function `w : V → α` on a finite vertex type embeds order-preservingly into `ℕ`
with identical POC chromatic number. -/
theorem exists_nat_weight [LinearOrder α] [Finite V] (G : SimpleGraph V) (w : V → α) :
    ∃ w' : V → ℕ, chiPOC G w' = chiPOC G w := by
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨w', heq⟩ := exists_fin_card_weight G w
  refine ⟨fun v ↦ (w' v).val + 1, ?_⟩
  have hstrict : StrictMono (fun x : Fin (Fintype.card V) ↦ x.val + 1) :=
    fun _ _ h ↦ Nat.add_lt_add_right h 1
  exact (chiPOC_comp_strictMono G w' hstrict).trans heq

end POC

section GraphInvariants

variable {V : Type*}

/-- The maximum POC chromatic number $f(G)$ over all weight functions on a finite graph `G`. -/
noncomputable def maxPOCColors (G : SimpleGraph V) : ℕ :=
  sSup {k : ℕ | ∃ w : V → ℕ, chiPOC G w = k}

/-- Definitional unfolding of `maxPOCColors`. -/
lemma maxPOCColors_def (G : SimpleGraph V) :
    maxPOCColors G = sSup {k : ℕ | ∃ w : V → ℕ, chiPOC G w = k} := by rfl

private lemma bddAbove_maxPOCColors_set [Finite V] (G : SimpleGraph V) :
    BddAbove {k : ℕ | ∃ w : V → ℕ, chiPOC G w = k} := by
  let _ : Fintype V := Fintype.ofFinite V
  exact ⟨Fintype.card V, fun _ ⟨_, hw⟩ ↦ hw ▸ chiPOC_le_card G _⟩

/-- Every linearly ordered weight function satisfies `chiPOC G w ≤ maxPOCColors G`. -/
theorem chiPOC_le_maxPOCColors {α : Type*} [LinearOrder α] [Finite V] (G : SimpleGraph V)
    (w : V → α) : chiPOC G w ≤ maxPOCColors G := by
  obtain ⟨w', hw'⟩ := exists_nat_weight G w
  rw [← hw', maxPOCColors_def]
  exact le_csSup (bddAbove_maxPOCColors_set G) ⟨w', rfl⟩

/-- `maxPOCColors G` is attained by some `ℕ`-valued weight function. -/
theorem exists_weight_eq_maxPOCColors [Finite V] (G : SimpleGraph V) :
    ∃ w : V → ℕ, chiPOC G w = maxPOCColors G := by
  rw [maxPOCColors_def]
  exact Nat.sSup_mem (s := {k : ℕ | ∃ w : V → ℕ, chiPOC G w = k})
    ⟨chiPOC G (fun _ ↦ 0), fun _ ↦ 0, rfl⟩ (bddAbove_maxPOCColors_set G)

/-- The bounded-weight POC chromatic invariant $\chi_{POC}(G; t)$: the maximum of `chiPOC G w`
over all weightings taking values in `Fin t` (equivalently `{1, ..., t}`). -/
noncomputable def chiPOCBound (G : SimpleGraph V) (t : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ w : V → Fin t, chiPOC G w = k}

/-- Definitional unfolding of `chiPOCBound`. -/
lemma chiPOCBound_def (G : SimpleGraph V) (t : ℕ) :
    chiPOCBound G t = sSup {k : ℕ | ∃ w : V → Fin t, chiPOC G w = k} := by rfl

private lemma bddAbove_chiPOCBound_set [Finite V] (G : SimpleGraph V) (t : ℕ) :
    BddAbove {k : ℕ | ∃ w : V → Fin t, chiPOC G w = k} := by
  let _ : Fintype V := Fintype.ofFinite V
  exact ⟨Fintype.card V, fun _ ⟨_, hw⟩ ↦ hw ▸ chiPOC_le_card G _⟩

/-- Any weighting `w : V → Fin t` satisfies `chiPOC G w ≤ chiPOCBound G t`. -/
theorem chiPOC_le_chiPOCBound [Finite V] (G : SimpleGraph V) {t : ℕ} (w : V → Fin t) :
    chiPOC G w ≤ chiPOCBound G t := by
  rw [chiPOCBound_def]
  exact le_csSup (bddAbove_chiPOCBound_set G t) ⟨w, rfl⟩

/-- Any linearly ordered weighting `w : V → α` using at most `t` distinct values satisfies
`chiPOC G w ≤ chiPOCBound G t`. -/
theorem chiPOC_le_chiPOCBound_of_ncard_le {α : Type*} [LinearOrder α] [Finite V]
    (G : SimpleGraph V) (w : V → α) {t : ℕ} (ht : (Set.range w).ncard ≤ t) :
    chiPOC G w ≤ chiPOCBound G t := by
  obtain ⟨t', w', hle, -, heq, -⟩ := exists_surj_fin_weight_of_ncard_le G w ht
  have hstrict : StrictMono (Fin.castLE hle) := fun _ _ h ↦ h
  rw [← heq, ← chiPOC_comp_strictMono G w' hstrict]
  exact chiPOC_le_chiPOCBound G (Fin.castLE hle ∘ w')

/-- For `1 ≤ t`, `chiPOCBound G t` is attained by some `w : V → Fin t`. -/
theorem exists_weight_eq_chiPOCBound [Finite V] (G : SimpleGraph V) {t : ℕ} (ht : 1 ≤ t) :
    ∃ w : V → Fin t, chiPOC G w = chiPOCBound G t := by
  rw [chiPOCBound_def]
  exact Nat.sSup_mem (s := {k : ℕ | ∃ w : V → Fin t, chiPOC G w = k})
    ⟨chiPOC G (fun _ ↦ (⟨0, ht⟩ : Fin t)), fun _ ↦ (⟨0, ht⟩ : Fin t), rfl⟩
    (bddAbove_chiPOCBound_set G t)

/-- Equivalence between `chiPOCBound G t` (using codomain `Fin t`) and the supremum over all
weight functions `w : V → ℕ` taking at most `t` distinct values (`(Set.range w).ncard ≤ t`). -/
theorem chiPOCBound_eq_sSup_ncard_le [Finite V] (G : SimpleGraph V) (t : ℕ) :
    chiPOCBound G t = sSup {k : ℕ | ∃ w : V → ℕ, (Set.range w).ncard ≤ t ∧ chiPOC G w = k} := by
  rcases eq_or_ne t 0 with rfl | ht0
  · by_cases hem : IsEmpty V
    · have h1 : {k : ℕ | ∃ w : V → Fin 0, chiPOC G w = k} = {0} := by
        ext k
        simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
        exact ⟨fun ⟨w, hw⟩ ↦ hw ▸ (chiPOC_eq_zero_iff G w).mpr hem,
          fun hk ↦ ⟨isEmptyElim, by rw [hk, (chiPOC_eq_zero_iff G _).mpr hem]⟩⟩
      have h2 : {k : ℕ | ∃ w : V → ℕ, (Set.range w).ncard ≤ 0 ∧ chiPOC G w = k} = {0} := by
        ext k
        simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
        refine ⟨fun ⟨w, _, hw⟩ ↦ hw ▸ (chiPOC_eq_zero_iff G w).mpr hem, ?_⟩
        rintro rfl
        exact ⟨isEmptyElim, by simp [Set.range_eq_empty], (chiPOC_eq_zero_iff G _).mpr hem⟩
      rw [chiPOCBound_def, h1, h2]
    · have _ : Nonempty V := not_isEmpty_iff.mp hem
      have h1 : {k : ℕ | ∃ w : V → Fin 0, chiPOC G w = k} = ∅ := by
        ext k; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
        exact fun w _ ↦ Fin.elim0 (w (Classical.arbitrary V))
      have h2 : {k : ℕ | ∃ w : V → ℕ, (Set.range w).ncard ≤ 0 ∧ chiPOC G w = k} = ∅ := by
        ext k
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
        intro w hle
        exfalso
        have hpos : 0 < (Set.range w).ncard :=
          (Set.ncard_pos (Set.finite_range w)).mpr ⟨w (Classical.arbitrary V), Set.mem_range_self _⟩
        omega
      rw [chiPOCBound_def, h1, h2]
  · refine le_antisymm ?_ ?_
    · obtain ⟨w, hw⟩ := exists_weight_eq_chiPOCBound G (Nat.pos_of_ne_zero ht0)
      rw [← hw]
      let _ : Fintype V := Fintype.ofFinite V
      have hcard : (Set.range (fun v ↦ (w v).val + 1)).ncard ≤ t := by
        have hsub : Set.range (fun v ↦ (w v).val + 1) ⊆ Set.range (fun i : Fin t ↦ i.val + 1) :=
          fun _ ⟨v, hv⟩ ↦ ⟨w v, hv⟩
        calc
          (Set.range (fun v ↦ (w v).val + 1)).ncard ≤
              (Set.range (fun i : Fin t ↦ i.val + 1)).ncard :=
            Set.ncard_le_ncard hsub (Set.finite_range _)
          _ ≤ Fintype.card (Fin t) := ncard_range_le_card _
          _ = t := Fintype.card_fin t
      have hstrict : StrictMono (fun i : Fin t ↦ i.val + 1) :=
        fun _ _ h ↦ Nat.add_lt_add_right h 1
      refine le_csSup ?_ ⟨fun v ↦ (w v).val + 1, hcard, chiPOC_comp_strictMono G w hstrict⟩
      exact ⟨Fintype.card V, fun _ ⟨_, _, hw'⟩ ↦ hw' ▸ chiPOC_le_card G _⟩
    · refine csSup_le' ?_
      rintro k ⟨w, hle, rfl⟩
      exact chiPOC_le_chiPOCBound_of_ncard_le G w hle

/-- On an empty vertex type, `chiPOCBound G t = 0`. -/
@[simp]
theorem chiPOCBound_of_isEmpty [Finite V] [IsEmpty V] (G : SimpleGraph V) (t : ℕ) :
    chiPOCBound G t = 0 := by
  have h1 : {k : ℕ | ∃ w : V → Fin t, chiPOC G w = k} = {0} := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun ⟨w, hw⟩ ↦ hw ▸ (chiPOC_eq_zero_iff G w).mpr inferInstance,
      fun hk ↦ ⟨isEmptyElim, by rw [hk, (chiPOC_eq_zero_iff G _).mpr inferInstance]⟩⟩
  rw [chiPOCBound_def, h1, csSup_singleton]

/-- Monotonicity of $\chi_{POC}(G; t)$ in `t`. -/
theorem chiPOCBound_mono [Finite V] (G : SimpleGraph V) {t t' : ℕ} (hle : t ≤ t') :
    chiPOCBound G t ≤ chiPOCBound G t' := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · by_cases hem : IsEmpty V
    · simp
    · rw [chiPOCBound_eq_sSup_ncard_le G 0]
      have _ : Nonempty V := not_isEmpty_iff.mp hem
      have h0 : {k : ℕ | ∃ w : V → ℕ, (Set.range w).ncard ≤ 0 ∧ chiPOC G w = k} = ∅ := by
        ext k
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
        intro w hcard
        have hpos : 0 < (Set.range w).ncard :=
          (Set.ncard_pos (Set.finite_range w)).mpr ⟨w (Classical.arbitrary V), Set.mem_range_self _⟩
        omega
      rw [h0, csSup_empty]; exact Nat.zero_le _
  · obtain ⟨w, hw⟩ := exists_weight_eq_chiPOCBound G ht
    have hstrict : StrictMono (Fin.castLE hle) := fun _ _ h ↦ h
    rw [← hw, ← chiPOC_comp_strictMono G w hstrict]
    exact chiPOC_le_chiPOCBound G (Fin.castLE hle ∘ w)

/-- For any `t`, `chiPOCBound G t ≤ maxPOCColors G`. -/
theorem chiPOCBound_le_maxPOCColors [Finite V] (G : SimpleGraph V) (t : ℕ) :
    chiPOCBound G t ≤ maxPOCColors G := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · by_cases hem : IsEmpty V
    · simp
    · rw [chiPOCBound_eq_sSup_ncard_le G 0]
      have _ : Nonempty V := not_isEmpty_iff.mp hem
      have h0 : {k : ℕ | ∃ w : V → ℕ, (Set.range w).ncard ≤ 0 ∧ chiPOC G w = k} = ∅ := by
        ext k
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
        intro w hcard
        have hpos : 0 < (Set.range w).ncard :=
          (Set.ncard_pos (Set.finite_range w)).mpr ⟨w (Classical.arbitrary V), Set.mem_range_self _⟩
        omega
      rw [h0, csSup_empty]; exact Nat.zero_le _
  · obtain ⟨w, hw⟩ := exists_weight_eq_chiPOCBound G ht
    exact hw ▸ chiPOC_le_maxPOCColors G w

/-- `chiPOCBound G t ≤ Fintype.card V`. -/
theorem chiPOCBound_le_card [Fintype V] (G : SimpleGraph V) (t : ℕ) :
    chiPOCBound G t ≤ Fintype.card V :=
  (chiPOCBound_le_maxPOCColors G t).trans <| by
    obtain ⟨w, hw⟩ := exists_weight_eq_maxPOCColors G
    exact hw ▸ chiPOC_le_card G w

/-- The number of vertices $\ell(G)$ of a longest simple path in a finite graph `G` (`0` when `V`
is empty). -/
noncomputable def longestPathOrder (G : SimpleGraph V) : ℕ :=
  sSup {n : ℕ | ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ p.support.length = n}

/-- Definitional unfolding of `longestPathOrder`. -/
lemma longestPathOrder_def (G : SimpleGraph V) :
    longestPathOrder G =
      sSup {n : ℕ | ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ p.support.length = n} := by rfl

private lemma bddAbove_longestPathOrder_set [Finite V] (G : SimpleGraph V) :
    BddAbove {n : ℕ | ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ p.support.length = n} := by
  let _ : Fintype V := Fintype.ofFinite V
  refine ⟨Fintype.card V, ?_⟩
  rintro n ⟨u, v, p, hp, rfl⟩
  exact hp.support_nodup.length_le_card

/-- Every simple path in `G` has at most `longestPathOrder G` vertices. -/
theorem walk_support_length_le_longestPathOrder [Finite V] {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} (hp : p.IsPath) : p.support.length ≤ longestPathOrder G := by
  rw [longestPathOrder_def]
  exact le_csSup (bddAbove_longestPathOrder_set G) ⟨u, v, p, hp, rfl⟩

/-- On a nonempty finite graph, `longestPathOrder G` is attained by a simple path. -/
theorem exists_path_eq_longestPathOrder [Finite V] [Nonempty V] (G : SimpleGraph V) :
    ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ p.support.length = longestPathOrder G := by
  rw [longestPathOrder_def]
  exact Nat.sSup_mem
    (s := {n : ℕ | ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ p.support.length = n})
    ⟨1, Classical.arbitrary V, Classical.arbitrary V, .nil, .nil, rfl⟩
    (bddAbove_longestPathOrder_set G)

/-- On an empty vertex type, `longestPathOrder G = 0`. -/
@[simp]
theorem longestPathOrder_of_isEmpty [IsEmpty V] (G : SimpleGraph V) :
    longestPathOrder G = 0 := by
  have h0 : {n : ℕ | ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ p.support.length = n} = ∅ := by
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
    exact fun u ↦ isEmptyElim u
  rw [longestPathOrder_def, h0, csSup_empty, Nat.bot_eq_zero]

/-- On a nonempty finite graph, `1 ≤ longestPathOrder G`. -/
theorem one_le_longestPathOrder [Finite V] [Nonempty V] (G : SimpleGraph V) :
    1 ≤ longestPathOrder G := by
  simpa using walk_support_length_le_longestPathOrder
    (p := (.nil : G.Walk (Classical.arbitrary V) _)) .nil

/-- `longestPathOrder G ≤ Fintype.card V`. -/
theorem longestPathOrder_le_card [Fintype V] (G : SimpleGraph V) :
    longestPathOrder G ≤ Fintype.card V := by
  by_cases hem : IsEmpty V
  · simp
  · have _ : Nonempty V := not_isEmpty_iff.mp hem
    obtain ⟨u, v, p, hp, hlen⟩ := exists_path_eq_longestPathOrder G
    exact hlen ▸ hp.support_nodup.length_le_card

end GraphInvariants

section DirectedOrientations

variable {V α : Type*}

/-- Equivalence between `Digraph.IsDirectedPath` and simple `TauCeti.ArrowWalk`s in `D`. -/
theorem isDirectedPath_iff_exists_arrowWalk {D : Digraph V} {P : List V} :
    D.IsDirectedPath P ↔
      ∃ (u v : V) (p : TauCeti.ArrowWalk D.AdjHom u v), p.IsPath ∧ p.vertices = P := by
  rw [Digraph.isDirectedPath_iff]
  constructor
  · rintro ⟨hne, hnd, hch⟩
    cases P with
    | nil => exact (hne rfl).elim
    | cons u ts =>
      have hu : (u :: ts).head? = some u := rfl
      have hv : (u :: ts).getLast? = some ((u :: ts).getLast hne) :=
        List.getLast?_eq_some_getLast hne
      let p := (D.arrowWalkEquiv u ((u :: ts).getLast hne)).symm ⟨u :: ts, hch, hu, hv⟩
      have hverts : p.vertices = u :: ts := D.vertices_arrowWalkEquiv_symm_apply _
      have hpnd : p.vertices.Nodup := by rw [hverts]; exact hnd
      refine ⟨u, (u :: ts).getLast hne, p, (TauCeti.ArrowWalk.isPath_def p).mpr hpnd, hverts⟩
  · rintro ⟨u, v, p, hp, rfl⟩
    refine ⟨?_, (TauCeti.ArrowWalk.isPath_def p).mp hp, D.isChain_vertices p⟩
    have hhead : p.vertices.head? = some u := @Quiver.Path.vertices_head? V ⟨D.AdjHom⟩ u v p
    intro hnil
    rw [hnil] at hhead
    simp at hhead

/-- A digraph `D` is a *good acyclic orientation* of `(G, w)` if `D` is an acyclic orientation of
`G` and every arc `(u, v)` of `D` satisfies `w(u) ≥ w(v)`. -/
def IsGoodAcyclicOrientation [LE α] (G : SimpleGraph V) (w : V → α) (D : Digraph V) : Prop :=
  D.IsOrientationOf G ∧ D.IsAcyclic ∧ ∀ ⦃u v : V⦄, D.Adj u v → w v ≤ w u

/-- Definitional unfolding of `IsGoodAcyclicOrientation`. -/
lemma isGoodAcyclicOrientation_def [LE α] (G : SimpleGraph V) (w : V → α) (D : Digraph V) :
    IsGoodAcyclicOrientation G w D =
      (D.IsOrientationOf G ∧ D.IsAcyclic ∧ ∀ ⦃u v : V⦄, D.Adj u v → w v ≤ w u) := by rfl

@[simp, grind =]
theorem isGoodAcyclicOrientation_iff {G : SimpleGraph V} [LE α] {w : V → α} {D : Digraph V} :
    IsGoodAcyclicOrientation G w D ↔
      D.IsOrientationOf G ∧ D.IsAcyclic ∧ ∀ ⦃u v : V⦄, D.Adj u v → w v ≤ w u := by rfl

/-- The number of vertices $\ell'(D)$ of a longest directed path in a finite digraph `D` (`0` when
`V` is empty). -/
noncomputable def longestDirectedPathOrder (D : Digraph V) : ℕ :=
  sSup {n : ℕ | ∃ P : List V, D.IsDirectedPath P ∧ P.length = n}

/-- Definitional unfolding of `longestDirectedPathOrder`. -/
lemma longestDirectedPathOrder_def (D : Digraph V) :
    longestDirectedPathOrder D =
      sSup {n : ℕ | ∃ P : List V, D.IsDirectedPath P ∧ P.length = n} := by rfl

private lemma bddAbove_longestDirectedPathOrder_set [Finite V] (D : Digraph V) :
    BddAbove {n : ℕ | ∃ P : List V, D.IsDirectedPath P ∧ P.length = n} := by
  let _ : Fintype V := Fintype.ofFinite V
  refine ⟨Fintype.card V, ?_⟩
  rintro n ⟨P, hP, rfl⟩
  exact hP.nodup.length_le_card

/-- Every directed path in `D` has at most `longestDirectedPathOrder D` vertices. -/
theorem directedPath_length_le_longestDirectedPathOrder [Finite V] {D : Digraph V} {P : List V}
    (hP : D.IsDirectedPath P) : P.length ≤ longestDirectedPathOrder D := by
  rw [longestDirectedPathOrder_def]
  exact le_csSup (bddAbove_longestDirectedPathOrder_set D) ⟨P, hP, rfl⟩

/-- On a nonempty finite digraph, `longestDirectedPathOrder D` is attained by a directed path. -/
theorem exists_directedPath_eq_longestDirectedPathOrder [Finite V] [Nonempty V] (D : Digraph V) :
    ∃ P : List V, D.IsDirectedPath P ∧ P.length = longestDirectedPathOrder D := by
  rw [longestDirectedPathOrder_def]
  exact Nat.sSup_mem
    (s := {n : ℕ | ∃ P : List V, D.IsDirectedPath P ∧ P.length = n})
    ⟨1, [Classical.arbitrary V], D.isDirectedPath_singleton _, rfl⟩
    (bddAbove_longestDirectedPathOrder_set D)

/-- On an empty vertex type, `longestDirectedPathOrder D = 0`. -/
@[simp]
theorem longestDirectedPathOrder_of_isEmpty [IsEmpty V] (D : Digraph V) :
    longestDirectedPathOrder D = 0 := by
  have h0 : {n : ℕ | ∃ P : List V, D.IsDirectedPath P ∧ P.length = n} = ∅ := by
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro P hP
    cases P with
    | nil => exact (hP.ne_nil rfl).elim
    | cons v _ => exact isEmptyElim v
  rw [longestDirectedPathOrder_def, h0, csSup_empty, Nat.bot_eq_zero]

/-- Every finite weighted graph `(G, w)` admits at least one good acyclic orientation, obtained by
directing strictly weight-decreasing edges from larger to smaller weight and breaking weight ties
along a well-ordering of `V`. -/
theorem exists_isGoodAcyclicOrientation [LinearOrder α] (G : SimpleGraph V) (w : V → α) :
    ∃ D : Digraph V, IsGoodAcyclicOrientation G w D := by
  let r : V → V → Prop := fun u v ↦ w v < w u ∨ (w u = w v ∧ WellOrderingRel v u)
  have hrel_irrefl : ∀ v, ¬ r v v := by
    rintro v (hlt | ⟨-, hwo⟩)
    · exact lt_irrefl _ hlt
    · exact irrefl_of WellOrderingRel v hwo
  have hrel_trans : ∀ u v z, r u v → r v z → r u z := by
    intro u v z huv hvz
    rcases huv with h1 | ⟨heq1, hwo1⟩ <;> rcases hvz with h2 | ⟨heq2, hwo2⟩
    · exact .inl (h2.trans h1)
    · exact .inl (heq2 ▸ h1)
    · exact .inl (heq1.symm ▸ h2)
    · exact .inr ⟨heq1.trans heq2, trans_of WellOrderingRel hwo2 hwo1⟩
  let D : Digraph V := ⟨fun u v ↦ G.Adj u v ∧ r u v⟩
  refine ⟨D, isGoodAcyclicOrientation_iff.mpr ⟨?_, ?_, fun _ _ hadj ↦ ?_⟩⟩
  · rw [Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse]
    refine ⟨?_, ?_⟩
    · ext u v
      simp only [Digraph.inf_adj, Digraph.reverse_adj, Digraph.bot_adj, iff_false]
      rintro ⟨h1, h2⟩
      exact hrel_irrefl u (hrel_trans u v u h1.2 h2.2)
    · ext u v
      simp only [Digraph.sup_adj, Digraph.reverse_adj, SimpleGraph.toDigraph_adj, D]
      refine ⟨fun h ↦ h.elim (fun h1 ↦ h1.1) (fun h2 ↦ h2.1.symm), fun huv ↦ ?_⟩
      rcases lt_trichotomy (w v) (w u) with hlt | heq | hgt
      · exact .inl ⟨huv, .inl hlt⟩
      · rcases trichotomous_of WellOrderingRel v u with hwo | rfl | hwo'
        · exact .inl ⟨huv, .inr ⟨heq.symm, hwo⟩⟩
        · exact (huv.ne rfl).elim
        · exact .inr ⟨huv.symm, .inr ⟨heq, hwo'⟩⟩
      · exact .inr ⟨huv.symm, .inl hgt⟩
  · intro v hvv
    have htrans : ∀ {x y : V}, Relation.TransGen D.Adj x y → r x y := by
      intro x y hxy
      induction hxy with
      | single h => exact h.2
      | tail _ h ih => exact hrel_trans _ _ _ ih h.2
    exact hrel_irrefl v (htrans hvv)
  · rcases hadj.2 with hlt | ⟨heq, -⟩
    · exact hlt.le
    · exact heq.ge

/-- The minimum longest directed path order $\ell'(G, w)$ over all good acyclic orientations of
`(G, w)`. -/
noncomputable def minGoodDirectedPathOrder [LE α] (G : SimpleGraph V) (w : V → α) : ℕ :=
  sInf {n : ℕ | ∃ D : Digraph V, IsGoodAcyclicOrientation G w D ∧ longestDirectedPathOrder D = n}

/-- Definitional unfolding of `minGoodDirectedPathOrder`. -/
lemma minGoodDirectedPathOrder_def [LE α] (G : SimpleGraph V) (w : V → α) :
    minGoodDirectedPathOrder G w =
      sInf {n : ℕ | ∃ D : Digraph V, IsGoodAcyclicOrientation G w D ∧
        longestDirectedPathOrder D = n} := by rfl

/-- Any good acyclic orientation `D` satisfies
`minGoodDirectedPathOrder G w ≤ longestDirectedPathOrder D`. -/
theorem minGoodDirectedPathOrder_le [LE α] {G : SimpleGraph V} {w : V → α}
    {D : Digraph V} (hD : IsGoodAcyclicOrientation G w D) :
    minGoodDirectedPathOrder G w ≤ longestDirectedPathOrder D := by
  rw [minGoodDirectedPathOrder_def]
  exact Nat.sInf_le ⟨D, hD, rfl⟩

/-- On any weighted graph, `minGoodDirectedPathOrder G w` is attained by a good acyclic
orientation. -/
theorem exists_goodAcyclicOrientation_eq_minGoodDirectedPathOrder [LinearOrder α]
    (G : SimpleGraph V) (w : V → α) :
    ∃ D : Digraph V, IsGoodAcyclicOrientation G w D ∧
      longestDirectedPathOrder D = minGoodDirectedPathOrder G w := by
  obtain ⟨D, hD⟩ := exists_isGoodAcyclicOrientation G w
  rw [minGoodDirectedPathOrder_def]
  exact Nat.sInf_mem (s := {n : ℕ | ∃ D : Digraph V, IsGoodAcyclicOrientation G w D ∧
    longestDirectedPathOrder D = n}) ⟨longestDirectedPathOrder D, D, hD, rfl⟩

/-- `k ≤ minGoodDirectedPathOrder G w` iff every good acyclic orientation has a directed path of
at least `k` vertices. -/
theorem le_minGoodDirectedPathOrder_iff [LinearOrder α] {G : SimpleGraph V}
    {w : V → α} {k : ℕ} :
    k ≤ minGoodDirectedPathOrder G w ↔
      ∀ D : Digraph V, IsGoodAcyclicOrientation G w D → k ≤ longestDirectedPathOrder D :=
  ⟨fun hk D hD ↦ hk.trans (minGoodDirectedPathOrder_le hD), fun h ↦ by
    obtain ⟨D, hD, heq⟩ := exists_goodAcyclicOrientation_eq_minGoodDirectedPathOrder G w
    exact heq ▸ h D hD⟩

end DirectedOrientations

end Papers.arxiv_2102_08432

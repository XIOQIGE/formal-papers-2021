module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saeid Alikhani, Mohammad Hadi Shekarriz,
   "The number of distinguishing colorings of a Cartesian product graph", arXiv:2108.00635,
   https://arxiv.org/abs/2108.00635, DOI: https://doi.org/10.2989/16073606.2023.2274580.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_00635.Holographic

import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Binary-Product Holographic Necessity Counterexamples and Concrete Examples

Formalization under standard Lean axioms of the `Fin 2` Cartesian product quotient adapters,
necessity counterexamples refuting the literal formulation of Section 3 (`arXiv:2108.00635`),
and concrete grid examples on $P_4 \square P_5$ and $P_5 \square P_6$.

## Main declarations

In `Papers.arxiv_2108_00635`:
- `finTwoVert`, `finTwoGraph`, `finTwoQuotientZeroIso`, `finTwoQuotientOneIso`.
- `symmetricEquivCounterexampleColoring`, `not_literal_alphaEquiv_necessity`,
  `uncoordinatedEquivCounterexampleColoring`, `not_literal_holographic_necessity`.
- `idNotEnoughColoring`, `idNotEnough_rows_zero_three_id_equiv`, `idNotEnough_properties`,
  `allRedundantColoring`, `allRedundant_properties`, `distExColoring`, `distEx_properties`.

## Source correspondence

Corresponds to `arXiv:2108.00635` (`main.tex`, Section 3
`\label{Lem-Sec}`, lines 260–370): Lemma 3.1 necessity counterexamples (lines
260–273), Example 3.1 (`\label{IdNotEnough}` / Figure 1 `\label{id}`, lines 286–310), Example 3.2
(`\label{AllRedundant}` / Figure 2 `\label{all}`, lines 313–342), and Example 3.3
(`\label{dist-ex}` / Figure 3 `\label{dist-ex-fig}`, lines 344–369).

## Formalization Notes

1. **Section 3, Lemma 3.1 (`\label{AUL2}`, lines 250, 254, 256, 260–273)**: Literal symmetric
   $\alpha$-equivalence necessity fails on $P_4 \square C_3$ (`not_literal_alphaEquiv_necessity`),
   and literal un-coordinated holographic equivalence necessity fails on $P_5 \square P_5$
   (`not_literal_holographic_necessity`).
2. **Section 3, Example 3.1 (`\label{IdNotEnough}`, lines 286–288)**: For Figure 1 (`\label{id}`,
   red at $(1, 1)$ and $(2, 3)$ in $0$-based coordinates), rows $0$ and $3$ are monochromatic
   black and hence $\mathrm{id}$-equivalent (`idNotEnough_rows_zero_three_id_equiv`), while item
   (ii) restricted to $\alpha = \mathrm{id}$ holds on both factors (`idNotEnough_properties`).
-/

@[expose] public section

open SimpleGraph

namespace Papers.arxiv_2108_00635

/-! ### 1. Binary-Product Quotient Adapters -/

section BinaryAdapters

universe u

/-- Dependent vertex-type family on `Fin 2` pairing `V` (at `0`) and `W` (at `1`). -/
abbrev finTwoVert (V W : Type u) : Fin 2 → Type u | 0 => V | 1 => W

/-- Dependent graph family on `Fin 2` pairing `G` (at `0`) and `H` (at `1`). -/
abbrev finTwoGraph {V W : Type u} (G : SimpleGraph V) (H : SimpleGraph W) :
    ∀ i : Fin 2, SimpleGraph (finTwoVert V W i) | 0 => G | 1 => H

private lemma fin_two_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  rcases i with ⟨n, hi⟩
  match n, hi with | 0, _ => exact Or.inl rfl | 1, _ => exact Or.inr rfl | _ + 2, _ => omega

/-- Canonical isomorphism `quotientGraph (finTwoGraph G H) 0 ≃g H` for a `Fin 2`-indexed pair. -/
def finTwoQuotientZeroIso {V W : Type u} (G : SimpleGraph V) (H : SimpleGraph W) :
    quotientGraph (finTwoGraph G H) 0 ≃g H where
  toFun y := y ⟨1, by decide⟩
  invFun w r := cast (congrArg (finTwoVert V W) (Fin.ext (by
    have := r.1.isLt; have : r.1.1 ≠ 0 := fun h ↦ r.2 (Fin.ext h); omega) : r.1 = 1)).symm w
  left_inv y := funext fun ⟨j, hj⟩ ↦ by
    rcases fin_two_cases j with rfl | rfl
    · exact absurd rfl hj
    · exact cast_eq (rfl : W = W) _
  right_inv _ := cast_eq (rfl : W = W) _
  map_rel_iff' {y₁ y₂} := by
    simp only [quotientGraph_adj]
    refine ⟨fun hadj ↦ ⟨⟨1, by decide⟩, hadj, ?_⟩, ?_⟩
    · rintro ⟨r, hr⟩ hk
      rcases fin_two_cases r with h | h
      · exact absurd h hr
      · exact absurd (Subtype.ext h) hk
    · rintro ⟨⟨r, hr⟩, hj, _⟩
      rcases fin_two_cases r with h | h
      · exact absurd h hr
      · subst h; exact hj

@[simp, grind =] theorem finTwoQuotientZeroIso_apply {V W : Type u} (G : SimpleGraph V)
    (H : SimpleGraph W) (y : ∀ r : {r : Fin 2 // r ≠ 0}, finTwoVert V W r.1) :
    finTwoQuotientZeroIso G H y = y ⟨1, by decide⟩ := rfl

@[simp, grind =] theorem finTwoQuotientZeroIso_symm_apply {V W : Type u} (G : SimpleGraph V)
    (H : SimpleGraph W) (w : W) (h : (1 : Fin 2) ≠ 0) :
    (finTwoQuotientZeroIso G H).symm w ⟨1, h⟩ = w := cast_eq (rfl : W = W) w

/-- Canonical isomorphism `quotientGraph (finTwoGraph G H) 1 ≃g G` for a `Fin 2`-indexed pair. -/
def finTwoQuotientOneIso {V W : Type u} (G : SimpleGraph V) (H : SimpleGraph W) :
    quotientGraph (finTwoGraph G H) 1 ≃g G where
  toFun y := y ⟨0, by decide⟩
  invFun v r := cast (congrArg (finTwoVert V W) (Fin.ext (by
    have := r.1.isLt; have : r.1.1 ≠ 1 := fun h ↦ r.2 (Fin.ext h); omega) : r.1 = 0)).symm v
  left_inv y := funext fun ⟨j, hj⟩ ↦ by
    rcases fin_two_cases j with rfl | rfl
    · exact cast_eq (rfl : V = V) _
    · exact absurd rfl hj
  right_inv _ := cast_eq (rfl : V = V) _
  map_rel_iff' {y₁ y₂} := by
    simp only [quotientGraph_adj]
    refine ⟨fun hadj ↦ ⟨⟨0, by decide⟩, hadj, ?_⟩, ?_⟩
    · rintro ⟨r, hr⟩ hk
      rcases fin_two_cases r with h | h
      · exact absurd (Subtype.ext h) hk
      · exact absurd h hr
    · rintro ⟨⟨r, hr⟩, hj, _⟩
      rcases fin_two_cases r with h | h
      · subst h; exact hj
      · exact absurd h hr

@[simp, grind =] theorem finTwoQuotientOneIso_apply {V W : Type u} (G : SimpleGraph V)
    (H : SimpleGraph W) (y : ∀ r : {r : Fin 2 // r ≠ 1}, finTwoVert V W r.1) :
    finTwoQuotientOneIso G H y = y ⟨0, by decide⟩ := rfl

@[simp, grind =] theorem finTwoQuotientOneIso_symm_apply {V W : Type u} (G : SimpleGraph V)
    (H : SimpleGraph W) (v : V) (h : (0 : Fin 2) ≠ 1) :
    (finTwoQuotientOneIso G H).symm v ⟨0, h⟩ = v := cast_eq (rfl : V = V) v

private lemma finTwoGraph_connected {V W : Type u} {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.Connected) (hH : H.Connected) : ∀ i : Fin 2, (finTwoGraph G H i).Connected
  | 0 => hG | 1 => hH

private lemma finTwoGraph_isCartesianPrime {V W : Type u} {G : SimpleGraph V} {H : SimpleGraph W}
    (hpG : IsCartesianPrime G) (hpH : IsCartesianPrime H) :
    ∀ i : Fin 2, IsCartesianPrime (finTwoGraph G H i) | 0 => hpG | 1 => hpH

private lemma isDistinguishingVertexColoring_finTwo_of_binary {V W K : Type u}
    {G : SimpleGraph V} {H : SimpleGraph W} {c : V × W → K}
    (hc : (G □ H).IsDistinguishingVertexColoring c) :
    (SimpleGraph.piBoxProd (finTwoGraph G H)).IsDistinguishingVertexColoring
      (fun x ↦ c (x 0, x 1)) := by
  have hc' := (TotalColoring.isDistinguishing_ofVertexColoring_iff _ c).mpr hc
  have hpull : (TotalColoring.ofVertexColoring (G □ H) c).pullback
      (piBoxProdFinTwoIso (finTwoGraph G H)).toHom =
      TotalColoring.ofVertexColoring (SimpleGraph.piBoxProd (finTwoGraph G H))
        (fun x ↦ c (x 0, x 1)) := by ext; rfl
  exact (TotalColoring.isDistinguishing_ofVertexColoring_iff _ _).mp
    (hpull ▸ (TotalColoring.Iso.isDistinguishing_pullback_iff
      (piBoxProdFinTwoIso (finTwoGraph G H)) _).mpr hc')

private lemma isDistinguishingVertexColoring_finTwo_of_factors {V W K : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} (hG : G.Connected) (hpG : IsCartesianPrime G)
    (hH : H.Connected) (hpH : IsCartesianPrime H) (hiso : IsEmpty (G ≃g H)) {c : V × W → K}
    (hbreak : ∀ (α : G ≃g G) (β : H ≃g H),
      (∀ (u : V) (w : W), c (α u, β w) = c (u, w)) → α = 1 ∧ β = 1) :
    (G □ H).IsDistinguishingVertexColoring c := by
  intro φ hφ; obtain ⟨α, β, rfl⟩ := aut_boxProd_of_isEmpty_iso hG hpG hH hpH hiso φ
  obtain ⟨rfl, rfl⟩ := hbreak α β fun u w ↦ by
    simpa [Iso.boxProdCongr_apply] using congrFun hφ (u, w)
  rfl

private lemma not_areHolographicEquiv_of_card_ne {m n : ℕ} (G : SimpleGraph (Fin m))
    (H : SimpleGraph (Fin n)) (hmn : m ≠ n) {K_V K_E : Type*}
    (f : TotalColoring (SimpleGraph.piBoxProd (finTwoGraph G H)) K_V K_E)
    {i j : Fin 2} (hji : j ≠ i) : ¬ AreHolographicEquiv f i j := by
  intro ⟨β, _⟩
  rcases fin_two_cases i with rfl | rfl <;> rcases fin_two_cases j with rfl | rfl
  · exact absurd rfl hji
  · exact hmn (by simpa using Fintype.card_congr β.toEquiv)
  · exact hmn.symm (by simpa using Fintype.card_congr β.toEquiv)
  · exact absurd rfl hji

private lemma pathGraphRevIso_symm_apply {n : ℕ} (x : Fin n) :
    (TauCeti.pathGraphRevIso n).symm x = x.rev :=
  ((TauCeti.pathGraphRevIso n).eq_symm_apply.mpr
    (by rw [TauCeti.pathGraphRevIso_apply, Fin.rev_rev])).symm

private lemma finTwo_zero_layer_contra {m n : ℕ} {G : SimpleGraph (Fin m)} {H : SimpleGraph (Fin n)}
    (c : (∀ i : Fin 2, finTwoVert (Fin m) (Fin n) i) → Bool) (u u' : Fin m) (w : Fin n)
    (hα : IsAlphaEquivLayer
      (TotalColoring.ofVertexColoring (SimpleGraph.piBoxProd (finTwoGraph G H)) c) 0 1 u u')
    (hne : c (insertQuotientCoord (i := 0) u' ((finTwoQuotientZeroIso G H).symm w)) ≠
      c (insertQuotientCoord (i := 0) u ((finTwoQuotientZeroIso G H).symm w))) : False := by
  rw [isAlphaEquivLayer_ofVertexColoring_iff] at hα
  rcases hα with h | h <;> exact hne (h ((finTwoQuotientZeroIso G H).symm w))

private lemma finTwo_one_layer_contra {m n : ℕ} {G : SimpleGraph (Fin m)} {H : SimpleGraph (Fin n)}
    (c : (∀ i : Fin 2, finTwoVert (Fin m) (Fin n) i) → Bool) (u u' : Fin n) (v : Fin m)
    (hα : IsAlphaEquivLayer
      (TotalColoring.ofVertexColoring (SimpleGraph.piBoxProd (finTwoGraph G H)) c) 1 1 u u')
    (hne : c (insertQuotientCoord (i := 1) u' ((finTwoQuotientOneIso G H).symm v)) ≠
      c (insertQuotientCoord (i := 1) u ((finTwoQuotientOneIso G H).symm v))) : False := by
  rw [isAlphaEquivLayer_ofVertexColoring_iff] at hα
  rcases hα with h | h <;> exact hne (h ((finTwoQuotientOneIso G H).symm v))

end BinaryAdapters

/-! ### 2. Necessity Counterexamples for Literal Holographic Conditions -/

section NecessityCounterexamples

/-- Explicit vertex `Bool`-coloring on `P_4 □ C_3` with fiber rows `(true, false, false)`,
`(true, true, false)`, `(true, false, true)`, `(false, true, false)` used to refute necessity of
literal symmetric $\alpha$-equivalence. -/
def symmetricEquivCounterexampleColoring (x : ∀ i : Fin 2, finTwoVert (Fin 4) (Fin 3) i) :
    Bool :=
  ![![true, false, false], ![true, true, false], ![true, false, true], ![false, true, false]]
    (x 0) (x 1)

private lemma symm_ex_bin_dist :
    (SimpleGraph.pathGraph 4 □ SimpleGraph.cycleGraph 3).IsDistinguishingVertexColoring
      (fun p : Fin 4 × Fin 3 ↦
        ![![true, false, false], ![true, true, false], ![true, false, true],
          ![false, true, false]] p.1 p.2) := by
  refine isDistinguishingVertexColoring_finTwo_of_factors
    (connected_pathGraph.mpr (by decide)) (isCartesianPrime_pathGraph (by decide))
    connected_cycleGraph_add_one (isCartesianPrime_cycleGraph (by decide) (by decide))
    ⟨fun (e : SimpleGraph.pathGraph 4 ≃g SimpleGraph.cycleGraph 3) ↦ by
      have h := Fintype.card_congr e.toEquiv; simp at h⟩ ?_
  intro α β hpres
  rcases aut_pathGraph_eq_one_or_rev (by decide : 2 ≤ 4) α with rfl | rfl
  · refine ⟨rfl, ?_⟩
    rcases aut_cycleGraph_eq_rot_or_refl (by decide : 3 ≤ 3) β with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · have ha : a = 0 := by
        have h1 := hpres 0 1; have h2 := hpres 0 2
        simp only [cycleGraphRotIso_apply] at h1 h2
        fin_cases a
        · rfl
        · exact absurd h2 (by decide)
        · exact absurd h1 (by decide)
      subst ha; ext x; simp
    · exfalso; have h1 := hpres 1 1; have h2 := hpres 0 0; have h3 := hpres 1 0
      simp only [cycleGraphReflIso_apply] at h1 h2 h3
      fin_cases a
      · exact absurd h1 (by decide)
      · exact absurd h2 (by decide)
      · exact absurd h3 (by decide)
  · exfalso
    rcases aut_cycleGraph_eq_rot_or_refl (by decide : 3 ≤ 3) β with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · have h0 := hpres 0 1; have h1 := hpres 1 0; have h2 := hpres 0 0
      simp only [TauCeti.pathGraphRevIso_apply, cycleGraphRotIso_apply] at h0 h1 h2
      fin_cases a
      · exact absurd h0 (by decide)
      · exact absurd h1 (by decide)
      · exact absurd h2 (by decide)
    · have h0 := hpres 0 0; have h1 := hpres 1 2; have h2 := hpres 0 1
      simp only [TauCeti.pathGraphRevIso_apply, cycleGraphReflIso_apply] at h0 h1 h2
      fin_cases a
      · exact absurd h0 (by decide)
      · exact absurd h1 (by decide)
      · exact absurd h2 (by decide)

/-- **Necessity disproof for literal symmetric $\alpha$-equivalence**: on $P_4 \square C_3$,
`symmetricEquivCounterexampleColoring` is distinguishing with non-holographic factors, yet
symmetric $\alpha$-equivalence holds for all vertices and edges at `i = 0`, 1-step rotation `α`,
and reversal `β`. -/
theorem not_literal_alphaEquiv_necessity :
    let G := finTwoGraph (SimpleGraph.pathGraph 4) (SimpleGraph.cycleGraph 3)
    let f := TotalColoring.ofVertexColoring (SimpleGraph.piBoxProd G)
      symmetricEquivCounterexampleColoring
    let α : quotientGraph G 0 ≃g quotientGraph G 0 :=
      ((finTwoQuotientZeroIso (SimpleGraph.pathGraph 4) (SimpleGraph.cycleGraph 3)).trans
        (cycleGraphRotIso 3 1)).trans
        (finTwoQuotientZeroIso (SimpleGraph.pathGraph 4) (SimpleGraph.cycleGraph 3)).symm
    let β : G 0 ≃g G 0 := TauCeti.pathGraphRevIso 4
    (∀ i, (G i).Connected) ∧ (∀ i, IsCartesianPrime (G i)) ∧ f.IsDistinguishing ∧
    (∀ i j : Fin 2, j ≠ i → ¬ AreHolographicEquiv f i j) ∧ β ≠ 1 ∧
    (∀ v : Fin 4, IsAlphaEquivLayer f 0 α v (β v)) ∧
    (∀ e : (G 0).edgeSet, IsAlphaEquivEdge f 0 α e (β.toHom.mapEdgeSet e)) := by
  intro G f α β
  refine ⟨finTwoGraph_connected (connected_pathGraph.mpr (by decide)) connected_cycleGraph_add_one,
    finTwoGraph_isCartesianPrime (isCartesianPrime_pathGraph (by decide))
      (isCartesianPrime_cycleGraph (by decide) (by decide)),
    (TotalColoring.isDistinguishing_ofVertexColoring_iff _ _).mpr
      (isDistinguishingVertexColoring_finTwo_of_binary symm_ex_bin_dist),
    fun i j hji ↦ not_areHolographicEquiv_of_card_ne _ _ (by decide) f hji,
    pathGraphRevIso_ne_one (by decide : 2 ≤ 4), fun v ↦ ?_,
    fun _ ↦ isAlphaEquivEdge_ofVertexColoring _ _ _ _ _⟩
  rw [isAlphaEquivLayer_ofVertexColoring_iff]
  have hβ : ∀ u : Fin 4, β u = u.rev := fun u ↦ TauCeti.pathGraphRevIso_apply u
  have heval : ∀ (u : Fin 4) (y : ∀ r : {r : Fin 2 // r ≠ 0}, finTwoVert (Fin 4) (Fin 3) r.1),
      symmetricEquivCounterexampleColoring (insertQuotientCoord u y) =
      ![![true, false, false], ![true, true, false], ![true, false, true], ![false, true, false]]
        u (y ⟨1, by decide⟩) := fun u y ↦ by
    simp only [symmetricEquivCounterexampleColoring, insertQuotientCoord_self,
      insertQuotientCoord_ne _ _ (by decide : (1 : Fin 2) ≠ 0)]
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hfwd : ∀ y : ∀ r : {r : Fin 2 // r ≠ 0}, finTwoVert (Fin 4) (Fin 3) r.1,
      α y ⟨1, h10⟩ = y ⟨1, h10⟩ + 1 := fun y ↦ by
    change (finTwoQuotientZeroIso (SimpleGraph.pathGraph 4) (SimpleGraph.cycleGraph 3)).symm
      ((cycleGraphRotIso 3 1) (finTwoQuotientZeroIso (SimpleGraph.pathGraph 4)
        (SimpleGraph.cycleGraph 3) y)) ⟨1, h10⟩ = y ⟨1, h10⟩ + 1
    rw [finTwoQuotientZeroIso_symm_apply, finTwoQuotientZeroIso_apply, cycleGraphRotIso_apply,
      add_comm]
  have hbwd : ∀ y : ∀ r : {r : Fin 2 // r ≠ 0}, finTwoVert (Fin 4) (Fin 3) r.1,
      α.symm y ⟨1, h10⟩ = y ⟨1, h10⟩ - 1 := fun y ↦ by
    change (finTwoQuotientZeroIso (SimpleGraph.pathGraph 4) (SimpleGraph.cycleGraph 3)).symm
      ((cycleGraphRotIso 3 1).symm (finTwoQuotientZeroIso (SimpleGraph.pathGraph 4)
        (SimpleGraph.cycleGraph 3) y)) ⟨1, h10⟩ = y ⟨1, h10⟩ - 1
    rw [finTwoQuotientZeroIso_symm_apply, finTwoQuotientZeroIso_apply, cycleGraphRotIso_symm_apply]
  have hrows_shift : ∀ (k : Fin 3),
      (![![true, false, false], ![true, true, false], ![true, false, true],
          ![false, true, false]] (3 : Fin 4) (k + 1) =
        ![![true, false, false], ![true, true, false], ![true, false, true],
          ![false, true, false]] (0 : Fin 4) k) ∧
      (![![true, false, false], ![true, true, false], ![true, false, true],
          ![false, true, false]] (2 : Fin 4) (k - 1) =
        ![![true, false, false], ![true, true, false], ![true, false, true],
          ![false, true, false]] (1 : Fin 4) k) ∧
      (![![true, false, false], ![true, true, false], ![true, false, true],
          ![false, true, false]] (1 : Fin 4) (k + 1) =
        ![![true, false, false], ![true, true, false], ![true, false, true],
          ![false, true, false]] (2 : Fin 4) k) ∧
      (![![true, false, false], ![true, true, false], ![true, false, true],
          ![false, true, false]] (0 : Fin 4) (k - 1) =
        ![![true, false, false], ![true, true, false], ![true, false, true],
          ![false, true, false]] (3 : Fin 4) k) := by decide
  fin_cases v
  · left; intro y; rw [heval, heval, hβ, hfwd]; exact (hrows_shift _).1
  · right; intro y; rw [heval, heval, hβ, hbwd]; exact (hrows_shift _).2.1
  · left; intro y; rw [heval, heval, hβ, hfwd]; exact (hrows_shift _).2.2.1
  · right; intro y; rw [heval, heval, hβ, hbwd]; exact (hrows_shift _).2.2.2

/-- Explicit vertex `Bool`-coloring on `P_5 □ P_5` (red on `(0, 1), (3, 0), (1, 4), (4, 3),
(1, 2), (2, 1)`) used to refute necessity of literal un-coordinated holographic equivalence. -/
def uncoordinatedEquivCounterexampleColoring
    (x : ∀ i : Fin 2, finTwoVert (Fin 5) (Fin 5) i) : Bool :=
  (x 0 = 0 ∧ x 1 = 1) ∨ (x 0 = 3 ∧ x 1 = 0) ∨ (x 0 = 1 ∧ x 1 = 4) ∨
    (x 0 = 4 ∧ x 1 = 3) ∨ (x 0 = 1 ∧ x 1 = 2) ∨ (x 0 = 2 ∧ x 1 = 1)

private def uncoordBin (p : Fin 5 × Fin 5) : Bool :=
  (p.1 = 0 ∧ p.2 = 1) ∨ (p.1 = 3 ∧ p.2 = 0) ∨ (p.1 = 1 ∧ p.2 = 4) ∨
    (p.1 = 4 ∧ p.2 = 3) ∨ (p.1 = 1 ∧ p.2 = 2) ∨ (p.1 = 2 ∧ p.2 = 1)

private lemma uncoord_dist :
    (SimpleGraph.pathGraph 5 □ SimpleGraph.pathGraph 5).IsDistinguishingVertexColoring
      uncoordBin := by
  intro φ hφ
  rcases aut_boxProd_self (connected_pathGraph.mpr (by decide))
      (isCartesianPrime_pathGraph (by decide)) φ with
    ⟨α, β, rfl⟩ | ⟨α, β, rfl⟩
  · have hpres : ∀ u w : Fin 5, uncoordBin (α u, β w) = uncoordBin (u, w) :=
      fun u w ↦ by simpa [Iso.boxProdCongr_apply] using congrFun hφ (u, w)
    rcases aut_pathGraph_eq_one_or_rev (by decide : 2 ≤ 5) α with rfl | rfl <;>
      rcases aut_pathGraph_eq_one_or_rev (by decide : 2 ≤ 5) β with rfl | rfl
    · rfl
    · exact absurd (by simpa [TauCeti.pathGraphRevIso_apply] using hpres 0 1) (by decide)
    · exact absurd (by simpa [TauCeti.pathGraphRevIso_apply] using hpres 0 1) (by decide)
    · exact absurd (by simpa [TauCeti.pathGraphRevIso_apply] using hpres 1 2) (by decide)
  · exfalso
    have hpres : ∀ u w : Fin 5, uncoordBin (α w, β u) = uncoordBin (u, w) :=
      fun u w ↦ by simpa [boxProdComm_apply, Iso.boxProdCongr_apply] using congrFun hφ (u, w)
    rcases aut_pathGraph_eq_one_or_rev (by decide : 2 ≤ 5) α with rfl | rfl <;>
      rcases aut_pathGraph_eq_one_or_rev (by decide : 2 ≤ 5) β with rfl | rfl
    · exact absurd (hpres 3 0) (by decide)
    · exact absurd (by simpa [TauCeti.pathGraphRevIso_apply] using hpres 1 2) (by decide)
    · exact absurd (by simpa [TauCeti.pathGraphRevIso_apply] using hpres 2 1) (by decide)
    · exact absurd (by simpa [TauCeti.pathGraphRevIso_apply] using hpres 1 2) (by decide)

/-- **Necessity disproof for literal un-coordinated holographic equivalence**: on $P_5 \square P_5$,
`uncoordinatedEquivCounterexampleColoring` is distinguishing, yet factors `0` and `1` are literally
holographically equivalent via the identity on $P_5$. -/
theorem not_literal_holographic_necessity :
    let G := finTwoGraph (SimpleGraph.pathGraph 5) (SimpleGraph.pathGraph 5)
    let f := TotalColoring.ofVertexColoring (SimpleGraph.piBoxProd G)
      uncoordinatedEquivCounterexampleColoring
    (∀ i, (G i).Connected) ∧ (∀ i, IsCartesianPrime (G i)) ∧
    f.IsDistinguishing ∧ AreHolographicEquiv f 0 1 := by
  intro G f
  have hdist : f.IsDistinguishing := by
    change (TotalColoring.ofVertexColoring (SimpleGraph.piBoxProd G)
      (fun x ↦ uncoordBin (x 0, x 1))).IsDistinguishing
    exact (TotalColoring.isDistinguishing_ofVertexColoring_iff _ _).mpr
      (isDistinguishingVertexColoring_finTwo_of_binary uncoord_dist)
  refine ⟨finTwoGraph_connected (connected_pathGraph.mpr (by decide))
      (connected_pathGraph.mpr (by decide)),
    finTwoGraph_isCartesianPrime (isCartesianPrime_pathGraph (by decide))
      (isCartesianPrime_pathGraph (by decide)), hdist, ?_⟩
  rw [areHolographicEquiv_ofVertexColoring_iff]
  let β : G 0 ≃g G 1 := SimpleGraph.Iso.refl
  refine ⟨β, fun u ↦ ?_⟩
  let q0 := finTwoQuotientZeroIso (SimpleGraph.pathGraph 5) (SimpleGraph.pathGraph 5)
  let q1 := finTwoQuotientOneIso (SimpleGraph.pathGraph 5) (SimpleGraph.pathGraph 5)
  let fiberMap : (SimpleGraph.pathGraph 5 ≃g SimpleGraph.pathGraph 5) →
      (quotientLayer G 0 u ≃g quotientLayer G 1 (β u)) := fun γ ↦
    quotientLayerLiftBetween G u (β u) ((q0.trans γ).trans q1.symm)
  have hfiber : ∀ (γ : SimpleGraph.pathGraph 5 ≃g SimpleGraph.pathGraph 5),
      (∀ k : Fin 5, uncoordBin (γ k, u) = uncoordBin (u, k)) →
      ∀ x : quotientLayerSet 0 u,
        uncoordinatedEquivCounterexampleColoring (fiberMap γ x).1 =
          uncoordinatedEquivCounterexampleColoring x.1 := fun γ hγ x ↦ by
    have h0 : (fiberMap γ x).1 0 = γ (x.1 1) := by
      change insertQuotientCoord (β u) (q1.symm (γ (q0 fun r ↦ x.1 r.1))) 0 = γ (x.1 1)
      rw [insertQuotientCoord_ne _ _ (by decide : (0 : Fin 2) ≠ 1), finTwoQuotientOneIso_symm_apply,
        finTwoQuotientZeroIso_apply]
    have h1 : (fiberMap γ x).1 1 = u := by
      simp [fiberMap, quotientLayerLiftBetween_apply, β]
    change uncoordBin ((fiberMap γ x).1 0, (fiberMap γ x).1 1) = uncoordBin (x.1 0, x.1 1)
    rw [h0, h1, mem_quotientLayerSet_iff.mp x.2]; exact hγ (x.1 1)
  fin_cases u
  · exact ⟨fiberMap (TauCeti.pathGraphRevIso 5), hfiber _ fun k ↦ by
      simp only [TauCeti.pathGraphRevIso_apply]; fin_cases k <;> decide⟩
  · exact ⟨fiberMap (TauCeti.pathGraphRevIso 5), hfiber _ fun k ↦ by
      simp only [TauCeti.pathGraphRevIso_apply]; fin_cases k <;> decide⟩
  · exact ⟨fiberMap 1, hfiber _ fun k ↦ by fin_cases k <;> decide⟩
  · exact ⟨fiberMap (TauCeti.pathGraphRevIso 5), hfiber _ fun k ↦ by
      simp only [TauCeti.pathGraphRevIso_apply]; fin_cases k <;> decide⟩
  · exact ⟨fiberMap (TauCeti.pathGraphRevIso 5), hfiber _ fun k ↦ by
      simp only [TauCeti.pathGraphRevIso_apply]; fin_cases k <;> decide⟩

end NecessityCounterexamples

/-! ### 3. Concrete Holographic Examples -/

section ConcreteExamples

/-- Vertex `Bool`-coloring of $P_4 \square P_5$ coloring `(1, 1)` and `(2, 3)` red (`true`). -/
def idNotEnoughColoring (x : ∀ i : Fin 2, finTwoVert (Fin 4) (Fin 5) i) : Bool :=
  (x 0 = 1 ∧ x 1 = 1) ∨ (x 0 = 2 ∧ x 1 = 3)

private def idNotEnoughBin (p : Fin 4 × Fin 5) : Bool := (p.1 = 1 ∧ p.2 = 1) ∨ (p.1 = 2 ∧ p.2 = 3)

/-- Rows `0` and `3` of `idNotEnoughColoring` are both black and hence `1`-equivalent. -/
theorem idNotEnough_rows_zero_three_id_equiv :
    let G := finTwoGraph (SimpleGraph.pathGraph 4) (SimpleGraph.pathGraph 5)
    let f := TotalColoring.ofVertexColoring (SimpleGraph.piBoxProd G) idNotEnoughColoring
    IsDirectedAlphaEquivLayer f 0 1 (0 : Fin 4) (3 : Fin 4) := by
  intro G f; rw [isDirectedAlphaEquivLayer_ofVertexColoring_iff]; intro y
  simp only [idNotEnoughColoring, insertQuotientCoord_self,
    insertQuotientCoord_ne _ _ (by decide : (1 : Fin 2) ≠ 0)]; simp

/-- Properties of `idNotEnoughColoring` on $P_4 \square P_5$: non-distinguishing, non-holographic
factors, yet holographic condition (ii) holds on both factors when restricted to `α = 1`. -/
theorem idNotEnough_properties :
    let G := finTwoGraph (SimpleGraph.pathGraph 4) (SimpleGraph.pathGraph 5)
    let f := TotalColoring.ofVertexColoring (SimpleGraph.piBoxProd G) idNotEnoughColoring
    ¬ (SimpleGraph.piBoxProd G).IsDistinguishingVertexColoring idNotEnoughColoring ∧
    (∀ i j : Fin 2, j ≠ i → ¬ AreHolographicEquiv f i j) ∧
    (∀ (i : Fin 2) (β : G i ≃g G i), β ≠ 1 →
      ∃ v : finTwoVert (Fin 4) (Fin 5) i, ¬ IsAlphaEquivLayer f i 1 v (β v)) := by
  intro G f
  refine ⟨fun hdist ↦ ?_,
    fun i j hji ↦ not_areHolographicEquiv_of_card_ne _ _ (by decide) f hji,
    fun i β hβ ↦ ?_⟩
  · let φ : SimpleGraph.piBoxProd G ≃g SimpleGraph.piBoxProd G :=
      ((piBoxProdFinTwoIso G).trans
        (Iso.boxProdCongr (TauCeti.pathGraphRevIso 4) (TauCeti.pathGraphRevIso 5))).trans
        (piBoxProdFinTwoIso G).symm
    have hpres : idNotEnoughColoring ∘ φ = idNotEnoughColoring := funext fun x ↦ by
      have hx0 : φ x 0 = (TauCeti.pathGraphRevIso 4) (x 0) := rfl
      have hx1 : φ x 1 = (TauCeti.pathGraphRevIso 5) (x 1) := rfl
      change idNotEnoughBin (φ x 0, φ x 1) = idNotEnoughBin (x 0, x 1)
      rw [hx0, hx1, TauCeti.pathGraphRevIso_apply, TauCeti.pathGraphRevIso_apply]
      generalize x 0 = a; generalize x 1 = b; fin_cases a <;> fin_cases b <;> decide
    have h0 := congr_fun (DFunLike.congr_fun (hdist φ hpres) ((piBoxProdFinTwoIso G).symm (0, 0))) 0
    change (TauCeti.pathGraphRevIso 4) 0 = 0 at h0
    rw [TauCeti.pathGraphRevIso_apply] at h0; exact absurd h0 (by decide)
  · rcases fin_two_cases i with rfl | rfl
    · rcases aut_pathGraph_eq_one_or_rev (by decide : 2 ≤ 4) β with rfl | rfl
      · exact absurd rfl hβ
      · refine ⟨(1 : Fin 4), fun h ↦ finTwo_zero_layer_contra (G := SimpleGraph.pathGraph 4)
          (H := SimpleGraph.pathGraph 5) idNotEnoughColoring 1 2 (1 : Fin 5) ?_ ?_⟩
        · dsimp only [f] at h; rwa [show (TauCeti.pathGraphRevIso 4) 1 = (2 : Fin 4) from by
            rw [TauCeti.pathGraphRevIso_apply]; decide] at h
        · simp only [idNotEnoughColoring, insertQuotientCoord_self,
            insertQuotientCoord_ne _ _ (by decide : (1 : Fin 2) ≠ 0),
            finTwoQuotientZeroIso_symm_apply]; decide
    · rcases aut_pathGraph_eq_one_or_rev (by decide : 2 ≤ 5) β with rfl | rfl
      · exact absurd rfl hβ
      · refine ⟨(1 : Fin 5), fun h ↦ finTwo_one_layer_contra (G := SimpleGraph.pathGraph 4)
          (H := SimpleGraph.pathGraph 5) idNotEnoughColoring 1 3 (1 : Fin 4) ?_ ?_⟩
        · dsimp only [f] at h; rwa [show (TauCeti.pathGraphRevIso 5) 1 = (3 : Fin 5) from by
            rw [TauCeti.pathGraphRevIso_apply]; decide] at h
        · simp only [idNotEnoughColoring, insertQuotientCoord_self,
            insertQuotientCoord_ne _ _ (by decide : (0 : Fin 2) ≠ 1),
            finTwoQuotientOneIso_symm_apply]; decide

/-- Vertex `Bool`-coloring of $P_5 \square P_6$ coloring `(1, 1)`, `(1, 2)`, `(1, 3)`, `(3, 4)`. -/
def allRedundantColoring (x : ∀ i : Fin 2, finTwoVert (Fin 5) (Fin 6) i) : Bool :=
  (x 0 = 1 ∧ x 1 = 1) ∨ (x 0 = 1 ∧ x 1 = 2) ∨ (x 0 = 1 ∧ x 1 = 3) ∨ (x 0 = 3 ∧ x 1 = 4)

private def allRedundantBin (p : Fin 5 × Fin 6) : Bool :=
  (p.1 = 1 ∧ p.2 = 1) ∨ (p.1 = 1 ∧ p.2 = 2) ∨ (p.1 = 1 ∧ p.2 = 3) ∨ (p.1 = 3 ∧ p.2 = 4)

private lemma allRedundant_dist :
    (SimpleGraph.pathGraph 5 □ SimpleGraph.pathGraph 6).IsDistinguishingVertexColoring
      allRedundantBin := by
  refine isDistinguishingVertexColoring_finTwo_of_factors
    (connected_pathGraph.mpr (by decide)) (isCartesianPrime_pathGraph (by decide))
    (connected_pathGraph.mpr (by decide)) (isCartesianPrime_pathGraph (by decide))
    (isEmpty_iso_pathGraph_of_ne (by decide)) ?_
  intro α β hpres
  rcases aut_pathGraph_eq_one_or_rev (by decide : 2 ≤ 5) α with rfl | rfl <;>
    rcases aut_pathGraph_eq_one_or_rev (by decide : 2 ≤ 6) β with rfl | rfl
  · exact ⟨rfl, rfl⟩
  · exact absurd (by simpa [TauCeti.pathGraphRevIso_apply] using hpres 3 4) (by decide)
  · exact absurd (by simpa [TauCeti.pathGraphRevIso_apply] using hpres 1 1) (by decide)
  · exact absurd (by simpa [TauCeti.pathGraphRevIso_apply] using hpres 1 2) (by decide)

/-- Properties of `allRedundantColoring` on $P_5 \square P_6$: distinguishing, yet for `i = 1` and
`β = TauCeti.pathGraphRevIso 6 ≠ 1`, every column layer is color-preservingly isomorphic to its
image layer for a column-dependent quotient automorphism. -/
theorem allRedundant_properties :
    let G := finTwoGraph (SimpleGraph.pathGraph 5) (SimpleGraph.pathGraph 6)
    let f := TotalColoring.ofVertexColoring (SimpleGraph.piBoxProd G) allRedundantColoring
    let β : G 1 ≃g G 1 := TauCeti.pathGraphRevIso 6
    (SimpleGraph.piBoxProd G).IsDistinguishingVertexColoring allRedundantColoring ∧ β ≠ 1 ∧
    (∀ c : Fin 6, ∃ φ : quotientLayer G 1 c ≃g quotientLayer G 1 (β c),
      (inducedQuotientLayerColoring f 1 c).IsoPreserves
        (inducedQuotientLayerColoring f 1 (β c)) φ) := by
  intro G f β
  have hdist : (SimpleGraph.piBoxProd G).IsDistinguishingVertexColoring allRedundantColoring := by
    change (SimpleGraph.piBoxProd G).IsDistinguishingVertexColoring
      (fun x ↦ allRedundantBin (x 0, x 1))
    exact isDistinguishingVertexColoring_finTwo_of_binary allRedundant_dist
  refine ⟨hdist, pathGraphRevIso_ne_one (by decide : 2 ≤ 6), fun c ↦ ?_⟩
  let q1 := finTwoQuotientOneIso (SimpleGraph.pathGraph 5) (SimpleGraph.pathGraph 6)
  let lift : (SimpleGraph.pathGraph 5 ≃g SimpleGraph.pathGraph 5) →
      (quotientLayer G 1 c ≃g quotientLayer G 1 (β c)) := fun γ ↦
    quotientLayerLift G 1 c (β c) ((q1.trans γ).trans q1.symm)
  have hβc : ∀ k : Fin 6, β k = k.rev := fun k ↦ TauCeti.pathGraphRevIso_apply k
  have hpres_of : ∀ (γ : SimpleGraph.pathGraph 5 ≃g SimpleGraph.pathGraph 5),
      (∀ r : Fin 5, allRedundantBin (γ r, β c) = allRedundantBin (r, c)) →
      (inducedQuotientLayerColoring f 1 c).IsoPreserves
        (inducedQuotientLayerColoring f 1 (β c)) (lift γ) := fun γ hγ ↦ by
    refine ⟨fun x ↦ ?_, fun _ ↦ rfl⟩
    have h0 : (lift γ x).1 0 = γ (x.1 0) := by
      change insertQuotientCoord (β c) (q1.symm (γ (q1 fun j ↦ x.1 j.1))) 0 = γ (x.1 0)
      rw [insertQuotientCoord_ne _ _ (by decide : (0 : Fin 2) ≠ 1), finTwoQuotientOneIso_symm_apply,
        finTwoQuotientOneIso_apply]
    have h1 : (lift γ x).1 1 = β c := by simp [lift, quotientLayerLift_apply]
    change allRedundantBin ((lift γ x).1 0, (lift γ x).1 1) = allRedundantBin (x.1 0, x.1 1)
    rw [h0, h1, mem_quotientLayerSet_iff.mp x.2]; exact hγ (x.1 0)
  fin_cases c
  · exact ⟨lift 1, hpres_of 1 fun r ↦ by simp only [hβc]; fin_cases r <;> decide⟩
  · exact ⟨lift (TauCeti.pathGraphRevIso 5), hpres_of (TauCeti.pathGraphRevIso 5) fun r ↦ by
      simp only [hβc, TauCeti.pathGraphRevIso_apply]; fin_cases r <;> decide⟩
  · exact ⟨lift 1, hpres_of 1 fun r ↦ by simp only [hβc]; fin_cases r <;> decide⟩
  · exact ⟨lift 1, hpres_of 1 fun r ↦ by simp only [hβc]; fin_cases r <;> decide⟩
  · exact ⟨lift (TauCeti.pathGraphRevIso 5), hpres_of (TauCeti.pathGraphRevIso 5) fun r ↦ by
      simp only [hβc, TauCeti.pathGraphRevIso_apply]; fin_cases r <;> decide⟩
  · exact ⟨lift 1, hpres_of 1 fun r ↦ by simp only [hβc]; fin_cases r <;> decide⟩

/-- Vertex `Bool`-coloring of $P_4 \square P_5$ coloring `(1, 1)`, `(1, 2)`, and `(2, 3)`. -/
def distExColoring (x : ∀ i : Fin 2, finTwoVert (Fin 4) (Fin 5) i) : Bool :=
  (x 0 = 1 ∧ x 1 = 1) ∨ (x 0 = 1 ∧ x 1 = 2) ∨ (x 0 = 2 ∧ x 1 = 3)

private def distExBin (p : Fin 4 × Fin 5) : Bool :=
  (p.1 = 1 ∧ p.2 = 1) ∨ (p.1 = 1 ∧ p.2 = 2) ∨ (p.1 = 2 ∧ p.2 = 3)

private lemma distEx_dist :
    (SimpleGraph.pathGraph 4 □ SimpleGraph.pathGraph 5).IsDistinguishingVertexColoring
      distExBin := by
  refine isDistinguishingVertexColoring_finTwo_of_factors
    (connected_pathGraph.mpr (by decide)) (isCartesianPrime_pathGraph (by decide))
    (connected_pathGraph.mpr (by decide)) (isCartesianPrime_pathGraph (by decide))
    (isEmpty_iso_pathGraph_of_ne (by decide)) ?_
  intro α β hpres
  rcases aut_pathGraph_eq_one_or_rev (by decide : 2 ≤ 4) α with rfl | rfl <;>
    rcases aut_pathGraph_eq_one_or_rev (by decide : 2 ≤ 5) β with rfl | rfl
  · exact ⟨rfl, rfl⟩
  · exact absurd (by simpa [TauCeti.pathGraphRevIso_apply] using hpres 1 1) (by decide)
  · exact absurd (by simpa [TauCeti.pathGraphRevIso_apply] using hpres 1 2) (by decide)
  · exact absurd (by simpa [TauCeti.pathGraphRevIso_apply] using hpres 1 2) (by decide)

private lemma quotient_conj_eq {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (q : G ≃g H) (α : G ≃g G) (γ : H ≃g H) (h : (q.symm.trans α).trans q = γ) :
    α = (q.trans γ).trans q.symm := by subst h; ext x; simp

/-- Properties of `distExColoring` on $P_4 \square P_5$: distinguishing, non-holographic
factors, holographic condition (ii) holds on both factors for all `(α, β)` with `β ≠ 1`, and
column `2` is not `γ`-equivalent to itself for `γ` lifted from `TauCeti.pathGraphRevIso 4`. -/
theorem distEx_properties :
    let G := finTwoGraph (SimpleGraph.pathGraph 4) (SimpleGraph.pathGraph 5)
    let f := TotalColoring.ofVertexColoring (SimpleGraph.piBoxProd G) distExColoring
    let γ : quotientGraph G 1 ≃g quotientGraph G 1 :=
      ((finTwoQuotientOneIso (SimpleGraph.pathGraph 4) (SimpleGraph.pathGraph 5)).trans
        (TauCeti.pathGraphRevIso 4)).trans
        (finTwoQuotientOneIso (SimpleGraph.pathGraph 4) (SimpleGraph.pathGraph 5)).symm
    let σ : G 1 ≃g G 1 := TauCeti.pathGraphRevIso 5
    (SimpleGraph.piBoxProd G).IsDistinguishingVertexColoring distExColoring ∧
    (∀ i j : Fin 2, j ≠ i → ¬ AreHolographicEquiv f i j) ∧
    (∀ (i : Fin 2) (α : quotientGraph G i ≃g quotientGraph G i) (β : G i ≃g G i), β ≠ 1 →
      ∃ v : finTwoVert (Fin 4) (Fin 5) i, ¬ IsAlphaEquivLayer f i α v (β v)) ∧
    ¬ IsAlphaEquivLayer f 1 γ (2 : Fin 5) (σ (2 : Fin 5)) := by
  intro G f γ σ
  have hdist : (SimpleGraph.piBoxProd G).IsDistinguishingVertexColoring distExColoring := by
    change (SimpleGraph.piBoxProd G).IsDistinguishingVertexColoring (fun x ↦ distExBin (x 0, x 1))
    exact isDistinguishingVertexColoring_finTwo_of_binary distEx_dist
  have hrev4 : ∀ x : Fin 4, (TauCeti.pathGraphRevIso 4) x = x.rev :=
    fun x ↦ TauCeti.pathGraphRevIso_apply x
  have hrev5 : ∀ x : Fin 5, (TauCeti.pathGraphRevIso 5) x = x.rev :=
    fun x ↦ TauCeti.pathGraphRevIso_apply x
  let q0 := finTwoQuotientZeroIso (SimpleGraph.pathGraph 4) (SimpleGraph.pathGraph 5)
  let q1 := finTwoQuotientOneIso (SimpleGraph.pathGraph 4) (SimpleGraph.pathGraph 5)
  have hcol2 : ¬ IsAlphaEquivLayer f 1 γ (2 : Fin 5) (σ (2 : Fin 5)) := by
    dsimp only [f]; rw [isAlphaEquivLayer_ofVertexColoring_iff]; intro h
    have hσ2 : σ (2 : Fin 5) = (2 : Fin 5) := by
      change (TauCeti.pathGraphRevIso 5) 2 = 2; simp [hrev5]
    let y0 := q1.symm (1 : Fin 4)
    have hγy0 : γ y0 = q1.symm (2 : Fin 4) := by
      ext ⟨r, hr⟩; rcases fin_two_cases r with rfl | rfl
      · change q1.symm ((TauCeti.pathGraphRevIso 4) (q1 y0)) ⟨0, hr⟩ = q1.symm 2 ⟨0, hr⟩
        rw [finTwoQuotientOneIso_symm_apply, finTwoQuotientOneIso_symm_apply,
          RelIso.apply_symm_apply, hrev4]
        rfl
      · exact absurd rfl hr
    have hγy0s : γ.symm y0 = q1.symm (2 : Fin 4) := by
      ext ⟨r, hr⟩; rcases fin_two_cases r with rfl | rfl
      · change q1.symm ((TauCeti.pathGraphRevIso 4).symm (q1 y0)) ⟨0, hr⟩ = q1.symm 2 ⟨0, hr⟩
        rw [finTwoQuotientOneIso_symm_apply, finTwoQuotientOneIso_symm_apply,
          RelIso.apply_symm_apply, pathGraphRevIso_symm_apply]
        rfl
      · exact absurd rfl hr
    have hxy : distExColoring (insertQuotientCoord (2 : Fin 5) (q1.symm 2)) =
        distExColoring (insertQuotientCoord (2 : Fin 5) y0) := by
      rcases h with hdir | hsym
      · have hw := hdir y0; rwa [hσ2, hγy0] at hw
      · have hw := hsym y0; rwa [hσ2, hγy0s] at hw
    simp only [distExColoring, y0, q1, insertQuotientCoord_self,
      insertQuotientCoord_ne _ _ (by decide : (0 : Fin 2) ≠ 1),
      finTwoQuotientOneIso_symm_apply] at hxy
    revert hxy; decide
  refine ⟨hdist, fun i j hji ↦ not_areHolographicEquiv_of_card_ne _ _ (by decide) f hji,
    fun i α β hβ ↦ ?_, hcol2⟩
  rcases fin_two_cases i with rfl | rfl
  · rcases aut_pathGraph_eq_one_or_rev (by decide : 2 ≤ 4) β with rfl | rfl
    · exact absurd rfl hβ
    · rcases aut_pathGraph_eq_one_or_rev (by decide : 2 ≤ 5) ((q0.symm.trans α).trans q0) with
        hα₀ | hα₀
      · have hα1 : α = 1 := (quotient_conj_eq q0 α 1 hα₀).trans (by ext y ⟨r, hr⟩; simp)
        subst hα1; refine ⟨(1 : Fin 4), fun h ↦ finTwo_zero_layer_contra
          (G := SimpleGraph.pathGraph 4) (H := SimpleGraph.pathGraph 5)
          distExColoring 1 2 (1 : Fin 5) ?_ ?_⟩
        · dsimp only [f] at h; rwa [show (TauCeti.pathGraphRevIso 4) 1 = (2 : Fin 4) from by
            rw [hrev4]; decide] at h
        · simp only [distExColoring, insertQuotientCoord_self,
            insertQuotientCoord_ne _ _ (by decide : (1 : Fin 2) ≠ 0),
            finTwoQuotientZeroIso_symm_apply]; decide
      · obtain rfl := quotient_conj_eq q0 α (TauCeti.pathGraphRevIso 5) hα₀
        refine ⟨(1 : Fin 4), fun h ↦ ?_⟩
        dsimp only [f] at h; rw [isAlphaEquivLayer_ofVertexColoring_iff] at h
        let α' := (q0.trans (TauCeti.pathGraphRevIso 5)).trans q0.symm
        let y2 := q0.symm (2 : Fin 5)
        have hα'2 : α' y2 = y2 := by
          ext ⟨r, hr⟩; rcases fin_two_cases r with rfl | rfl
          · exact absurd rfl hr
          · simp [α', y2, q0, hrev5]
        have hα'2s : α'.symm y2 = y2 := by
          ext ⟨r, hr⟩; rcases fin_two_cases r with rfl | rfl
          · exact absurd rfl hr
          · simp [α', y2, q0, pathGraphRevIso_symm_apply]
        have hw : distExColoring (insertQuotientCoord (2 : Fin 4) y2) =
            distExColoring (insertQuotientCoord (1 : Fin 4) y2) := by
          rcases h with hdir | hsym
          · have h1 := hdir y2
            rwa [show (TauCeti.pathGraphRevIso 4) 1 = (2 : Fin 4) from by rw [hrev4]; decide,
              show (q0.trans (TauCeti.pathGraphRevIso 5)).trans q0.symm = α' from rfl, hα'2] at h1
          · have h1 := hsym y2
            rwa [show (TauCeti.pathGraphRevIso 4) 1 = (2 : Fin 4) from by rw [hrev4]; decide,
              show (q0.trans (TauCeti.pathGraphRevIso 5)).trans q0.symm = α' from rfl, hα'2s] at h1
        simp only [distExColoring, y2, q0, insertQuotientCoord_self,
          insertQuotientCoord_ne _ _ (by decide : (1 : Fin 2) ≠ 0),
          finTwoQuotientZeroIso_symm_apply] at hw
        revert hw; decide
  · rcases aut_pathGraph_eq_one_or_rev (by decide : 2 ≤ 5) β with rfl | rfl
    · exact absurd rfl hβ
    · rcases aut_pathGraph_eq_one_or_rev (by decide : 2 ≤ 4) ((q1.symm.trans α).trans q1) with
        hα₁ | hα₁
      · have hα1 : α = 1 := (quotient_conj_eq q1 α 1 hα₁).trans (by ext y ⟨r, hr⟩; simp)
        subst hα1; refine ⟨(1 : Fin 5), fun h ↦ finTwo_one_layer_contra
          (G := SimpleGraph.pathGraph 4) (H := SimpleGraph.pathGraph 5)
          distExColoring 1 3 (1 : Fin 4) ?_ ?_⟩
        · dsimp only [f] at h; rwa [show (TauCeti.pathGraphRevIso 5) 1 = (3 : Fin 5) from by
            rw [hrev5]; decide] at h
        · simp only [distExColoring, insertQuotientCoord_self,
            insertQuotientCoord_ne _ _ (by decide : (0 : Fin 2) ≠ 1),
            finTwoQuotientOneIso_symm_apply]; decide
      · obtain rfl := quotient_conj_eq q1 α (TauCeti.pathGraphRevIso 4) hα₁
        exact ⟨(2 : Fin 5), hcol2⟩

end ConcreteExamples

end Papers.arxiv_2108_00635

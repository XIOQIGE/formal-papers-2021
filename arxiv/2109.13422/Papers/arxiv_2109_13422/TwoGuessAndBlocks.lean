module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Bradshaw, "Hat guessing number and
   guaranteed subgraphs", arXiv:2109.13422, https://arxiv.org/abs/2109.13422. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2109.13422/README.md.
-/

public import PaperLib.Combinatorics.CactusGraph.Attach
public import PaperLib.Combinatorics.SimpleGraph.HatGuessing
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Combinatorics.SimpleGraph.Copy

import PaperLib.Probability.Combinatorics.LovaszLocalLemma
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.UniformOn
import TauCeti.Combinatorics.SimpleGraph.Connectivity.BlockCut.Forest

/-!
# Modified Two-Guess Hat Game and Block Decomposition Bounds

This module formalizes the two-guess hat guessing game, variable hat-color list invariance, the
cut-vertex and block-decomposition bounds for the ordinary hat guessing number, and the resulting
cactus-graph bound under standard Lean axioms.

## Main declarations

- **Modified two-guess hat game**: `TwoHatStrategy`, `TwoHatStrategy.eval`,
  `TwoHatStrategy.IsWinning`, `HasTwoWinningStrategy`, `twoHatGuessingNumber`,
  `twoHatGuessingNumber_of_isEmpty`, `twoHatGuessingNumber_le_two_mul_card`,
  `bddAbove_hasTwoWinningStrategy`, `hasTwoWinningStrategy_iff_pos_le`,
  `twoHatGuessingNumber_pos`, `hatGuessingNumber_le_twoHatGuessingNumber`,
  `twoHatGuessingNumber_congr`, `twoHatGuessingNumber_le_of_copy`,
  `twoHatGuessingNumber_le_of_isContained`, `twoHatGuessingNumber_lt_iff_forall_strategy`.
- **Variable color lists and cardinality invariance**: `AdversaryWinsLists`,
  `AdversaryWinsTwoLists`, `adversaryWinsLists_iff_of_card_eq`,
  `adversaryWinsTwoLists_iff_of_card_eq`.
- **Single-vertex two-color list reduction**: `adversaryWinsLists_of_two_le_and_add_one_le`,
  `adversaryWinsLists_of_two_and_twoHatGuessingNumber_add_one`.
- **Subgraph union at a single shared vertex and block reduction**:
  `hatGuessingNumber_le_of_subgraph_union_inter_singleton`,
  `hatGuessingNumber_le_of_subgraph_union_cutVertex`,
  `hatGuessingNumber_le_of_forall_isBlock`.
- **Local-lemma degree bound, cycles, and cactus graphs**:
  `twoHatGuessingNumber_lt_two_mul_exp_mul_of_forall_ncard_neighborSet_lt`,
  `twoHatGuessingNumber_cycleGraph_le_sixteen`, `hatGuessingNumber_le_sixteen_of_isCactus`,
  `twoTriangleCactus_witness`.

## Source correspondence

Corresponds to Section 3 and Subsection 3.1 of
`Hats_forbiddden_tree.tex`:
- Section 3 introductory definitions (lines 153–155): `TwoHatStrategy`, `twoHatGuessingNumber`,
  `AdversaryWinsLists`, `AdversaryWinsTwoLists`, `adversaryWinsLists_iff_of_card_eq`,
  `adversaryWinsTwoLists_iff_of_card_eq`.
- Lemma 3.1 (`\label{lem:2}`, lines 160–169): `adversaryWinsLists_of_two_le_and_add_one_le`,
  `adversaryWinsLists_of_two_and_twoHatGuessingNumber_add_one`.
- Lemma 3.2 (`\label{lem:rus}`, lines 170–189):
  `hatGuessingNumber_le_of_subgraph_union_inter_singleton`,
  `hatGuessingNumber_le_of_subgraph_union_cutVertex`.
- Lemma 3.3 (`\label{lem:blocks}`, lines 192–200): `hatGuessingNumber_le_of_forall_isBlock`.
- Cactus-graph application (line 202):
  `twoHatGuessingNumber_lt_two_mul_exp_mul_of_forall_ncard_neighborSet_lt`,
  `twoHatGuessingNumber_cycleGraph_le_sixteen`, `hatGuessingNumber_le_sixteen_of_isCactus`,
  `twoTriangleCactus_witness`.

## Formalization notes

None.
-/

@[expose] public section

open scoped Finset SimpleGraph ENNReal

namespace Papers.arxiv_2109_13422

/-! ### 1. Modified Two-Guess Hat Game and $\mathrm{HG}_2(G)$ -/

/-- A deterministic guessing strategy on `G` with color type `α` in the modified hat-guessing game
in which each player makes two guesses based only on the colors of `G.neighborSet u`. -/
@[ext]
structure TwoHatStrategy {V : Type*} (G : SimpleGraph V) (α : Type*) where
  /-- Local two-guess function at vertex `u`, depending only on the colors of `G.neighborSet u`. -/
  guess : ∀ u : V, (G.neighborSet u → α) → Fin 2 → α

/-- Evaluate two-guess strategy `S` at vertex `u` on a hat assignment `c : V → α`. -/
def TwoHatStrategy.eval {V α : Type*} {G : SimpleGraph V} (S : TwoHatStrategy G α)
    (c : V → α) (u : V) : Fin 2 → α :=
  S.guess u (fun w ↦ c w.1)

/-- Definitional expansion of `TwoHatStrategy.eval`. -/
theorem TwoHatStrategy.eval_def {V α : Type*} {G : SimpleGraph V} (S : TwoHatStrategy G α)
    (c : V → α) (u : V) :
    S.eval c u = S.guess u (fun w ↦ c w.1) := rfl

@[simp, grind =]
theorem TwoHatStrategy.eval_mk {V α : Type*} {G : SimpleGraph V}
    (g : ∀ u : V, (G.neighborSet u → α) → Fin 2 → α) (c : V → α) (u : V) :
    (TwoHatStrategy.mk (G := G) g).eval c u = g u (fun w ↦ c w.1) := rfl

/-- Evaluation of a two-guess strategy at `u` depends only on the coloring on `G.neighborSet u`. -/
theorem TwoHatStrategy.eval_eq_of_eqOn_neighborSet {V α : Type*} {G : SimpleGraph V}
    (S : TwoHatStrategy G α) {c₁ c₂ : V → α} {u : V} (h : ∀ w : V, G.Adj u w → c₁ w = c₂ w) :
    S.eval c₁ u = S.eval c₂ u := by
  rw [TwoHatStrategy.eval_def, TwoHatStrategy.eval_def]
  congr 1; funext w; exact h w.1 w.2

/-- A two-guess strategy `S` is winning if for every hat assignment `c : V → α`, at least one
vertex makes at least one correct guess among its two guesses. -/
def TwoHatStrategy.IsWinning {V α : Type*} {G : SimpleGraph V} (S : TwoHatStrategy G α) : Prop :=
  ∀ c : V → α, ∃ (u : V) (i : Fin 2), S.eval c u i = c u

/-- Definitional expansion of `TwoHatStrategy.IsWinning`. -/
theorem TwoHatStrategy.isWinning_def {V α : Type*} {G : SimpleGraph V}
    (S : TwoHatStrategy G α) :
    S.IsWinning = ∀ c : V → α, ∃ (u : V) (i : Fin 2), S.eval c u i = c u := rfl

@[simp, grind =]
theorem TwoHatStrategy.isWinning_iff {V α : Type*} {G : SimpleGraph V}
    {S : TwoHatStrategy G α} :
    S.IsWinning ↔ ∀ c : V → α, ∃ (u : V) (i : Fin 2), S.eval c u i = c u := Iff.rfl

/-- `G` admits a winning `q`-color strategy in the two-guess hat game (with `0 < q`). -/
def HasTwoWinningStrategy {V : Type*} (G : SimpleGraph V) (q : ℕ) : Prop :=
  0 < q ∧ ∃ S : TwoHatStrategy G (Fin q), S.IsWinning

/-- Definitional expansion of `HasTwoWinningStrategy`. -/
theorem hasTwoWinningStrategy_def {V : Type*} (G : SimpleGraph V) (q : ℕ) :
    HasTwoWinningStrategy G q = (0 < q ∧ ∃ S : TwoHatStrategy G (Fin q), S.IsWinning) := rfl

@[simp, grind =]
theorem hasTwoWinningStrategy_iff {V : Type*} {G : SimpleGraph V} {q : ℕ} :
    HasTwoWinningStrategy G q ↔ 0 < q ∧ ∃ S : TwoHatStrategy G (Fin q), S.IsWinning := Iff.rfl

/-- The two-guess hat guessing number $\mathrm{HG}_2(G)$. -/
noncomputable def twoHatGuessingNumber {V : Type*} (G : SimpleGraph V) : ℕ :=
  sSup {q : ℕ | HasTwoWinningStrategy G q}

/-- Definitional expansion of `twoHatGuessingNumber`. -/
theorem twoHatGuessingNumber_def {V : Type*} (G : SimpleGraph V) :
    twoHatGuessingNumber G = sSup {q : ℕ | HasTwoWinningStrategy G q} := rfl

private lemma nonempty_of_twoHatIsWinning {V α : Type*} {G : SimpleGraph V}
    {S : TwoHatStrategy G α} (h : S.IsWinning) (a : α) : Nonempty V :=
  let ⟨u, _, _⟩ := h (fun _ ↦ a); ⟨u⟩

private lemma hasTwoWinningStrategy_mono_le_colors {V : Type*} {G : SimpleGraph V} {q₁ q₂ : ℕ}
    (hq₁ : 0 < q₁) (hle : q₁ ≤ q₂) (h : HasTwoWinningStrategy G q₂) :
    HasTwoWinningStrategy G q₁ := by
  obtain ⟨_, S, hS⟩ := h
  let ι : Fin q₁ → Fin q₂ := Fin.castLE hle
  let r : Fin q₂ → Fin q₁ := fun x ↦ if hx : x.1 < q₁ then ⟨x.1, hx⟩ else ⟨0, hq₁⟩
  have hr : ∀ y : Fin q₁, r (ι y) = y := fun y ↦ by simp [r, ι, y.isLt]
  refine ⟨hq₁, ⟨fun u σ i ↦ r (S.guess u (fun w ↦ ι (σ w)) i)⟩, fun c ↦ ?_⟩
  obtain ⟨u, i, hui⟩ := hS (fun v ↦ ι (c v))
  refine ⟨u, i, ?_⟩
  simp only [TwoHatStrategy.eval_mk]
  change r (S.eval (fun v ↦ ι (c v)) u i) = c u
  rw [hui, hr]

private lemma hasTwoWinningStrategy_one_of_nonempty {V : Type*} (G : SimpleGraph V) [Nonempty V] :
    HasTwoWinningStrategy G 1 :=
  ⟨zero_lt_one, ⟨fun _ _ _ ↦ 0⟩, fun c ↦
    ⟨Classical.arbitrary V, 0, Subsingleton.elim _ (c (Classical.arbitrary V))⟩⟩

private lemma hasTwoWinningStrategy_of_copy {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : H.Copy G) {q : ℕ} (h : HasTwoWinningStrategy H q) : HasTwoWinningStrategy G q := by
  classical
  obtain ⟨hq, S, hS⟩ := h
  let S' : TwoHatStrategy G (Fin q) :=
    ⟨fun v σ i ↦
      if hv : ∃ w : W, f w = v then
        S.guess hv.choose
          (fun z ↦ σ ⟨f z.1, by
            have hadj : G.Adj (f hv.choose) (f z.1) := f.toHom.map_adj z.2
            rwa [hv.choose_spec] at hadj⟩) i
      else ⟨0, hq⟩⟩
  refine ⟨hq, S', fun c ↦ ?_⟩
  obtain ⟨w, i, hwi⟩ := hS (fun x ↦ c (f x))
  have hv : ∃ w' : W, f w' = f w := ⟨w, rfl⟩
  have hchoose : hv.choose = w := f.injective hv.choose_spec
  refine ⟨f w, i, ?_⟩
  rw [TwoHatStrategy.eval_mk]
  simp only [hv, ↓reduceDIte]
  have hguess : ∀ (x y : W), x = y →
      S.guess x (fun z : H.neighborSet x ↦ c (f z.1)) i =
        S.guess y (fun z : H.neighborSet y ↦ c (f z.1)) i := by
    intro x y hxy; subst hxy; rfl
  rw [hguess hv.choose w hchoose]
  exact hwi

/-- On an empty vertex type, `twoHatGuessingNumber` equals `0`. -/
@[simp]
theorem twoHatGuessingNumber_of_isEmpty {V : Type*} (G : SimpleGraph V) [IsEmpty V] :
    twoHatGuessingNumber G = 0 := by
  have hempty : {q : ℕ | HasTwoWinningStrategy G q} = ∅ :=
    Set.eq_empty_of_forall_notMem fun q ⟨hq, _, hS⟩ ↦
      isEmptyElim (nonempty_of_twoHatIsWinning hS ⟨0, hq⟩).some
  rw [twoHatGuessingNumber_def, hempty]
  simp

private lemma hasTwoWinningStrategy_le_two_mul_card {V : Type*} [Fintype V] {G : SimpleGraph V}
    {q : ℕ} (h : HasTwoWinningStrategy G q) : q ≤ 2 * Fintype.card V := by
  classical
  obtain ⟨hq, S, hS⟩ := h
  have _ : Nonempty V := nonempty_of_twoHatIsWinning hS ⟨0, hq⟩
  have hV_pos : 0 < Fintype.card V := Fintype.card_pos
  have hfib : ∀ p : V × Fin 2,
      #{c : V → Fin q | S.eval c p.1 p.2 = c p.1} = q ^ (Fintype.card V - 1) := by
    rintro ⟨u, i⟩
    let V' := {w : V // w ≠ u}
    let e : {c : V → Fin q // S.eval c u i = c u} ≃ (V' → Fin q) :=
      { toFun := fun c w ↦ c.1 w.1
        invFun := fun g ↦
          ⟨fun v ↦ if hv : v = u then S.guess u (fun x ↦ g ⟨x.1, (G.ne_of_adj x.2).symm⟩) i
            else g ⟨v, hv⟩, by
            have hne : ∀ x : G.neighborSet u, x.1 ≠ u := fun x ↦ (G.ne_of_adj x.2).symm
            simp [TwoHatStrategy.eval_def, hne]⟩
        left_inv := fun ⟨c, hc⟩ ↦ by
          ext1; funext v
          by_cases hv : v = u
          · subst hv; simp only [TwoHatStrategy.eval_def] at hc; simpa using hc
          · simp [hv]
        right_inv := fun g ↦ by ext ⟨w, hw⟩; simp [hw] }
    have hcard_eq : Fintype.card {c : V → Fin q // S.eval c u i = c u} =
        #{c : V → Fin q | S.eval c u i = c u} := by simp [Fintype.card_subtype]
    rw [← hcard_eq, Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin]
    congr 1; simp [V']
  have hcover : (Finset.univ : Finset (V → Fin q)) ⊆
      (Finset.univ : Finset (V × Fin 2)).biUnion fun p ↦
        Finset.univ.filter fun c : V → Fin q ↦ S.eval c p.1 p.2 = c p.1 := by
    intro c _
    obtain ⟨u, i, hui⟩ := hS c
    exact Finset.mem_biUnion.mpr
      ⟨(u, i), Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ c, hui⟩⟩
  have hle : q ^ Fintype.card V ≤ (2 * Fintype.card V) * q ^ (Fintype.card V - 1) := by
    calc q ^ Fintype.card V = #(Finset.univ : Finset (V → Fin q)) := by simp
      _ ≤ #((Finset.univ : Finset (V × Fin 2)).biUnion fun p ↦
            Finset.univ.filter fun c : V → Fin q ↦ S.eval c p.1 p.2 = c p.1) :=
          Finset.card_le_card hcover
      _ ≤ ∑ p : V × Fin 2, #{c : V → Fin q | S.eval c p.1 p.2 = c p.1} := Finset.card_biUnion_le
      _ = ∑ _p : V × Fin 2, q ^ (Fintype.card V - 1) := Finset.sum_congr rfl fun p _ ↦ hfib p
      _ = (2 * Fintype.card V) * q ^ (Fintype.card V - 1) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
              smul_eq_mul, mul_comm (Fintype.card V) 2]
  have hpow : q ^ Fintype.card V = q * q ^ (Fintype.card V - 1) := by
    conv_lhs => rw [show Fintype.card V = (Fintype.card V - 1) + 1 by omega, pow_succ']
  rw [hpow] at hle
  exact Nat.le_of_mul_le_mul_right hle (Nat.pow_pos hq)

/-- For any finite graph `G`, `twoHatGuessingNumber G ≤ 2 * Fintype.card V`. -/
theorem twoHatGuessingNumber_le_two_mul_card {V : Type*} [Fintype V] (G : SimpleGraph V) :
    twoHatGuessingNumber G ≤ 2 * Fintype.card V :=
  csSup_le' fun _ hq ↦ hasTwoWinningStrategy_le_two_mul_card hq

/-- On a finite vertex type, `{q | HasTwoWinningStrategy G q}` is bounded above. -/
theorem bddAbove_hasTwoWinningStrategy {V : Type*} [Finite V] (G : SimpleGraph V) :
    BddAbove {q : ℕ | HasTwoWinningStrategy G q} := by
  cases nonempty_fintype V
  exact ⟨2 * Fintype.card V, fun _ hq ↦ hasTwoWinningStrategy_le_two_mul_card hq⟩

/-- On a finite graph, `HasTwoWinningStrategy G q` holds iff
`0 < q ∧ q ≤ twoHatGuessingNumber G`. -/
theorem hasTwoWinningStrategy_iff_pos_le {V : Type*} [Finite V] {G : SimpleGraph V} {q : ℕ} :
    HasTwoWinningStrategy G q ↔ 0 < q ∧ q ≤ twoHatGuessingNumber G := by
  refine ⟨fun hq ↦ ⟨hq.1, le_csSup (bddAbove_hasTwoWinningStrategy G) hq⟩,
    fun ⟨hqpos, hqle⟩ ↦ ?_⟩
  have _ : Nonempty V := by
    by_contra hemp
    have : IsEmpty V := not_nonempty_iff.mp hemp
    have h0 := twoHatGuessingNumber_of_isEmpty G
    omega
  have hmem : twoHatGuessingNumber G ∈ {m : ℕ | HasTwoWinningStrategy G m} :=
    Nat.sSup_mem ⟨1, hasTwoWinningStrategy_one_of_nonempty G⟩ (bddAbove_hasTwoWinningStrategy G)
  exact hasTwoWinningStrategy_mono_le_colors hqpos hqle hmem

/-- On a nonempty finite graph, `0 < twoHatGuessingNumber G`. -/
theorem twoHatGuessingNumber_pos {V : Type*} [Finite V] [Nonempty V] (G : SimpleGraph V) :
    0 < twoHatGuessingNumber G :=
  (hasTwoWinningStrategy_iff_pos_le.mp (hasTwoWinningStrategy_one_of_nonempty G)).2

/-- On a finite graph, the single-guess hat guessing number never exceeds the two-guess hat
guessing number. -/
theorem hatGuessingNumber_le_twoHatGuessingNumber {V : Type*} [Finite V] (G : SimpleGraph V) :
    G.hatGuessingNumber ≤ twoHatGuessingNumber G := by
  rw [SimpleGraph.hatGuessingNumber_def]
  refine csSup_le' fun q hq ↦ ?_
  have hq' : G.HasWinningStrategy q := hq
  rw [SimpleGraph.hasWinningStrategy_iff] at hq'
  obtain ⟨hqpos, S, hS⟩ := hq'
  rw [SimpleGraph.HatStrategy.isWinning_iff] at hS
  refine le_csSup (bddAbove_hasTwoWinningStrategy G)
    ⟨hqpos, ⟨fun u σ _ ↦ S.guess u σ⟩, fun c ↦ ?_⟩
  obtain ⟨u, hu⟩ := hS c
  exact ⟨u, 0, by simpa [SimpleGraph.HatStrategy.eval_def] using hu⟩

/-- Graph isomorphisms preserve `twoHatGuessingNumber`. -/
theorem twoHatGuessingNumber_congr {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : twoHatGuessingNumber G = twoHatGuessingNumber H := by
  rw [twoHatGuessingNumber_def, twoHatGuessingNumber_def]
  congr 1; ext q
  exact ⟨hasTwoWinningStrategy_of_copy e.toCopy, hasTwoWinningStrategy_of_copy e.symm.toCopy⟩

/-- Monotonicity of `twoHatGuessingNumber` along subgraph copies into a finite graph. -/
theorem twoHatGuessingNumber_le_of_copy {V W : Type*} [Finite V] {G : SimpleGraph V}
    {H : SimpleGraph W} (f : H.Copy G) : twoHatGuessingNumber H ≤ twoHatGuessingNumber G :=
  csSup_le' fun _ hq ↦
    le_csSup (bddAbove_hasTwoWinningStrategy G) (hasTwoWinningStrategy_of_copy f hq)

/-- Monotonicity of `twoHatGuessingNumber` under subgraph containment `H ⊑ G` into a finite
graph. -/
theorem twoHatGuessingNumber_le_of_isContained {V W : Type*} [Finite V]
    {G : SimpleGraph V} {H : SimpleGraph W} (h : H ⊑ G) :
    twoHatGuessingNumber H ≤ twoHatGuessingNumber G :=
  let ⟨f⟩ := h; twoHatGuessingNumber_le_of_copy f

/-- Characterization of `twoHatGuessingNumber G < q` (`0 < q`) by the existence of a defeating
hat assignment against every two-guess strategy. -/
theorem twoHatGuessingNumber_lt_iff_forall_strategy {V : Type*} [Finite V] {G : SimpleGraph V}
    {q : ℕ} (hq : 0 < q) :
    twoHatGuessingNumber G < q ↔
      ∀ S : TwoHatStrategy G (Fin q),
        ∃ φ : V → Fin q, ∀ (v : V) (i : Fin 2), S.eval φ v i ≠ φ v := by
  have h1 : (twoHatGuessingNumber G < q) ↔ ¬ HasTwoWinningStrategy G q := by
    rw [hasTwoWinningStrategy_iff_pos_le]
    omega
  rw [h1, hasTwoWinningStrategy_iff]
  simp only [hq, true_and, TwoHatStrategy.isWinning_iff]
  push Not
  rfl

/-! ### 2. Variable Color Lists and Cardinality Invariance -/

/-- The adversary has a winning hat assignment on `G` from vertex color lists `L : V → Finset α`
in the ordinary single-guess game. -/
def AdversaryWinsLists {V α : Type*} (G : SimpleGraph V) (L : V → Finset α) : Prop :=
  ∀ S : G.HatStrategy α, ∃ c : V → α, (∀ u, c u ∈ L u) ∧ ∀ u, S.eval c u ≠ c u

/-- Definitional expansion of `AdversaryWinsLists`. -/
theorem adversaryWinsLists_def {V α : Type*} (G : SimpleGraph V) (L : V → Finset α) :
    AdversaryWinsLists G L =
      ∀ S : G.HatStrategy α, ∃ c : V → α, (∀ u, c u ∈ L u) ∧ ∀ u, S.eval c u ≠ c u := rfl

@[simp, grind =]
theorem adversaryWinsLists_iff {V α : Type*} {G : SimpleGraph V} {L : V → Finset α} :
    AdversaryWinsLists G L ↔
      ∀ S : G.HatStrategy α, ∃ c : V → α, (∀ u, c u ∈ L u) ∧ ∀ u, S.eval c u ≠ c u := Iff.rfl

/-- The adversary has a winning hat assignment on `G` from vertex color lists `L : V → Finset α`
in the modified two-guess game. -/
def AdversaryWinsTwoLists {V α : Type*} (G : SimpleGraph V) (L : V → Finset α) : Prop :=
  ∀ S : TwoHatStrategy G α,
    ∃ c : V → α, (∀ u, c u ∈ L u) ∧ ∀ (u : V) (i : Fin 2), S.eval c u i ≠ c u

/-- Definitional expansion of `AdversaryWinsTwoLists`. -/
theorem adversaryWinsTwoLists_def {V α : Type*} (G : SimpleGraph V) (L : V → Finset α) :
    AdversaryWinsTwoLists G L =
      ∀ S : TwoHatStrategy G α,
        ∃ c : V → α, (∀ u, c u ∈ L u) ∧ ∀ (u : V) (i : Fin 2), S.eval c u i ≠ c u := rfl

@[simp, grind =]
theorem adversaryWinsTwoLists_iff {V α : Type*} {G : SimpleGraph V} {L : V → Finset α} :
    AdversaryWinsTwoLists G L ↔
      ∀ S : TwoHatStrategy G α,
        ∃ c : V → α, (∀ u, c u ∈ L u) ∧ ∀ (u : V) (i : Fin 2), S.eval c u i ≠ c u := Iff.rfl

private lemma adversaryWinsLists_of_card_eq {V α : Type*} {G : SimpleGraph V}
    {L₁ L₂ : V → Finset α} (hcard : ∀ u : V, (L₁ u).card = (L₂ u).card)
    (h₁ : AdversaryWinsLists G L₁) : AdversaryWinsLists G L₂ := by
  classical
  by_cases hne : Nonempty α
  · obtain ⟨a₀⟩ := hne
    let e : ∀ u : V, ↥(L₁ u) ≃ ↥(L₂ u) := fun u ↦ Finset.equivOfCardEq (hcard u)
    let fwd : V → α → α := fun u a ↦ if ha : a ∈ L₁ u then (e u ⟨a, ha⟩).1 else a₀
    let bwd : V → α → α := fun u b ↦ if hb : b ∈ L₂ u then ((e u).symm ⟨b, hb⟩).1 else a₀
    intro S₂
    let S₁ : G.HatStrategy α := ⟨fun u σ ↦ bwd u (S₂.guess u (fun w ↦ fwd w.1 (σ w)))⟩
    obtain ⟨c₁, hc₁_mem, hc₁_miss⟩ := h₁ S₁
    refine ⟨fun u ↦ fwd u (c₁ u), fun u ↦ ?_, fun u heq ↦ hc₁_miss u ?_⟩
    · simp only [fwd, hc₁_mem u, ↓reduceDIte]; exact (e u ⟨c₁ u, hc₁_mem u⟩).2
    · rw [SimpleGraph.HatStrategy.eval_mk]
      change bwd u (S₂.eval (fun v ↦ fwd v (c₁ v)) u) = c₁ u
      rw [heq]
      have hmem₂ : fwd u (c₁ u) ∈ L₂ u := by
        simp only [fwd, hc₁_mem u, ↓reduceDIte]; exact (e u ⟨c₁ u, hc₁_mem u⟩).2
      simp only [bwd, hmem₂, ↓reduceDIte]
      have hval : (⟨fwd u (c₁ u), hmem₂⟩ : ↥(L₂ u)) = e u ⟨c₁ u, hc₁_mem u⟩ :=
        Subtype.ext (by simp [fwd, hc₁_mem u])
      rw [hval, Equiv.symm_apply_apply]
  · have _ : IsEmpty α := not_nonempty_iff.mp hne
    have hL : L₁ = L₂ := funext fun u ↦ Subsingleton.elim (L₁ u) (L₂ u)
    exact hL ▸ h₁

/-- Whether the adversary wins the single-guess hat game with vertex color lists depends only on
the cardinality of the list at each vertex. -/
theorem adversaryWinsLists_iff_of_card_eq {V α : Type*} {G : SimpleGraph V}
    {L₁ L₂ : V → Finset α} (hcard : ∀ u : V, (L₁ u).card = (L₂ u).card) :
    AdversaryWinsLists G L₁ ↔ AdversaryWinsLists G L₂ :=
  ⟨adversaryWinsLists_of_card_eq hcard, adversaryWinsLists_of_card_eq fun u ↦ (hcard u).symm⟩

private lemma adversaryWinsTwoLists_of_card_eq {V α : Type*} {G : SimpleGraph V}
    {L₁ L₂ : V → Finset α} (hcard : ∀ u : V, (L₁ u).card = (L₂ u).card)
    (h₁ : AdversaryWinsTwoLists G L₁) : AdversaryWinsTwoLists G L₂ := by
  classical
  by_cases hne : Nonempty α
  · obtain ⟨a₀⟩ := hne
    let e : ∀ u : V, ↥(L₁ u) ≃ ↥(L₂ u) := fun u ↦ Finset.equivOfCardEq (hcard u)
    let fwd : V → α → α := fun u a ↦ if ha : a ∈ L₁ u then (e u ⟨a, ha⟩).1 else a₀
    let bwd : V → α → α := fun u b ↦ if hb : b ∈ L₂ u then ((e u).symm ⟨b, hb⟩).1 else a₀
    intro S₂
    let S₁ : TwoHatStrategy G α :=
      ⟨fun u σ i ↦ bwd u (S₂.guess u (fun w ↦ fwd w.1 (σ w)) i)⟩
    obtain ⟨c₁, hc₁_mem, hc₁_miss⟩ := h₁ S₁
    refine ⟨fun u ↦ fwd u (c₁ u), fun u ↦ ?_, fun u i heq ↦ hc₁_miss u i ?_⟩
    · simp only [fwd, hc₁_mem u, ↓reduceDIte]; exact (e u ⟨c₁ u, hc₁_mem u⟩).2
    · rw [TwoHatStrategy.eval_mk]
      change bwd u (S₂.eval (fun v ↦ fwd v (c₁ v)) u i) = c₁ u
      rw [heq]
      have hmem₂ : fwd u (c₁ u) ∈ L₂ u := by
        simp only [fwd, hc₁_mem u, ↓reduceDIte]; exact (e u ⟨c₁ u, hc₁_mem u⟩).2
      simp only [bwd, hmem₂, ↓reduceDIte]
      have hval : (⟨fwd u (c₁ u), hmem₂⟩ : ↥(L₂ u)) = e u ⟨c₁ u, hc₁_mem u⟩ :=
        Subtype.ext (by simp [fwd, hc₁_mem u])
      rw [hval, Equiv.symm_apply_apply]
  · have _ : IsEmpty α := not_nonempty_iff.mp hne
    have hL : L₁ = L₂ := funext fun u ↦ Subsingleton.elim (L₁ u) (L₂ u)
    exact hL ▸ h₁

/-- Whether the adversary wins the two-guess hat game with vertex color lists depends only on
the cardinality of the list at each vertex. -/
theorem adversaryWinsTwoLists_iff_of_card_eq {V α : Type*} {G : SimpleGraph V}
    {L₁ L₂ : V → Finset α} (hcard : ∀ u : V, (L₁ u).card = (L₂ u).card) :
    AdversaryWinsTwoLists G L₁ ↔ AdversaryWinsTwoLists G L₂ :=
  ⟨adversaryWinsTwoLists_of_card_eq hcard,
    adversaryWinsTwoLists_of_card_eq fun u ↦ (hcard u).symm⟩

/-! ### 3. Single-Vertex Two-Color List Reduction -/

/-- If `twoHatGuessingNumber G ≤ ℓ`, vertex `v` has at least `2` available colors, and every other
vertex has at least `ℓ + 1` available colors, then the adversary wins the single-guess hat game on
`G` with color lists `L`. -/
theorem adversaryWinsLists_of_two_le_and_add_one_le {V α : Type*} [Finite V] (G : SimpleGraph V)
    (v : V) (L : V → Finset α) {ℓ : ℕ} (hℓ : twoHatGuessingNumber G ≤ ℓ)
    (hv : 2 ≤ (L v).card) (hu : ∀ u : V, u ≠ v → ℓ + 1 ≤ (L u).card) :
    AdversaryWinsLists G L := by
  classical
  intro S
  obtain ⟨γ₀, hγ₀, γ₁, hγ₁, hγne⟩ := Finset.one_lt_card.mp hv
  let γ : Fin 2 → α := fun i ↦ if i = 0 then γ₀ else γ₁
  have hγ_mem : ∀ i : Fin 2, γ i ∈ L v := fun i ↦ by fin_cases i <;> simp [γ, hγ₀, hγ₁]
  let W := {u : V // u ≠ v}
  let H : SimpleGraph W := G.induce {u : V | u ≠ v}
  have hH_lt : twoHatGuessingNumber H < ℓ + 1 :=
    Nat.lt_succ_of_le ((twoHatGuessingNumber_le_of_copy (SimpleGraph.Copy.induce G _)).trans hℓ)
  have hsub : ∀ w : W, ∃ L' : Finset α, L' ⊆ L w.1 ∧ L'.card = ℓ + 1 :=
    fun w ↦ Finset.exists_subset_card_eq (hu w.1 w.2)
  let ι : ∀ w : W, Fin (ℓ + 1) ↪ α := fun w ↦
    ((Finset.equivFinOfCardEq (hsub w).choose_spec.2).symm.toEmbedding).trans
      (Function.Embedding.subtype _)
  have hι_mem : ∀ (w : W) (k : Fin (ℓ + 1)), ι w k ∈ L w.1 := fun w k ↦
    (hsub w).choose_spec.1 ((Finset.equivFinOfCardEq (hsub w).choose_spec.2).symm k).2
  let extNbr (w : W) (σ : H.neighborSet w → Fin (ℓ + 1)) (i : Fin 2) :
      G.neighborSet w.1 → α :=
    fun x ↦ if hxv : x.1 = v then γ i else ι ⟨x.1, hxv⟩ (σ ⟨⟨x.1, hxv⟩, x.2⟩)
  let S_H : TwoHatStrategy H (Fin (ℓ + 1)) :=
    ⟨fun w σ i ↦
      if h : ∃ k : Fin (ℓ + 1), ι w k = S.guess w.1 (extNbr w σ i) then h.choose else 0⟩
  obtain ⟨φ, hφ⟩ :=
    (twoHatGuessingNumber_lt_iff_forall_strategy (Nat.succ_pos ℓ)).mp hH_lt S_H
  let bad_v : α :=
    S.guess v (fun x ↦ ι ⟨x.1, (G.ne_of_adj x.2).symm⟩ (φ ⟨x.1, (G.ne_of_adj x.2).symm⟩))
  let i₀ : Fin 2 := if γ 0 = bad_v then 1 else 0
  have hi₀ : γ i₀ ≠ bad_v := by
    by_cases h0 : γ 0 = bad_v
    · simp only [i₀, h0, ↓reduceIte]; exact fun h1 ↦ hγne (h0.trans h1.symm)
    · simp [i₀, h0]
  let c : V → α := fun u ↦ if huv : u = v then γ i₀ else ι ⟨u, huv⟩ (φ ⟨u, huv⟩)
  refine ⟨c, fun u ↦ ?_, fun u ↦ ?_⟩
  · by_cases huv : u = v
    · subst huv; simpa [c] using hγ_mem i₀
    · simpa [c, huv] using hι_mem ⟨u, huv⟩ (φ ⟨u, huv⟩)
  · by_cases huv : u = v
    · subst huv
      have heval : S.eval c u = bad_v := by
        rw [SimpleGraph.HatStrategy.eval_def]
        congr 1; funext x
        have hne : x.1 ≠ u := (G.ne_of_adj x.2).symm
        simp [c, hne]
      rw [heval]; simp only [c, ↓reduceDIte]; exact hi₀.symm
    · let w : W := ⟨u, huv⟩
      have heval : S.eval c u = S.guess w.1 (extNbr w (fun z ↦ φ z.1) i₀) := by
        rw [SimpleGraph.HatStrategy.eval_def]
      intro heq
      rw [heval] at heq
      have hcu : c u = ι w (φ w) := by simp only [c, huv, ↓reduceDIte]; rfl
      rw [hcu] at heq
      have hex : ∃ k : Fin (ℓ + 1), ι w k = S.guess w.1 (extNbr w (fun z ↦ φ z.1) i₀) :=
        ⟨φ w, heq.symm⟩
      have heval_H : S_H.eval φ w i₀ = φ w := by
        rw [TwoHatStrategy.eval_mk]
        simp only [hex, ↓reduceDIte]
        exact (ι w).injective (hex.choose_spec.trans heq)
      exact hφ w i₀ heval_H

/-- Special case of the two-color single-vertex list reduction when `v` has exactly `2` colors and
every other vertex has `twoHatGuessingNumber G + 1` colors. -/
theorem adversaryWinsLists_of_two_and_twoHatGuessingNumber_add_one {V α : Type*} [Finite V]
    (G : SimpleGraph V) (v : V) (L : V → Finset α) (hv : (L v).card = 2)
    (hu : ∀ u : V, u ≠ v → (L u).card = twoHatGuessingNumber G + 1) :
    AdversaryWinsLists G L :=
  adversaryWinsLists_of_two_le_and_add_one_le G v L le_rfl hv.ge fun u hne ↦ (hu u hne).ge

/-! ### 4. Subgraph Union at a Shared Vertex and Block Decomposition -/

private lemma hatGuessingNumber_le_of_subgraph_union_aux {V : Type*} [Finite V]
    {G : SimpleGraph V} (G₁ G₂ : G.Subgraph) {v : V} {ℓ : ℕ} (hℓ_pos : 0 < ℓ)
    (hunion : G₁ ⊔ G₂ = ⊤) (hinter : G₁.verts ∩ G₂.verts = {v})
    (h₁ : G₁.coe.hatGuessingNumber ≤ ℓ) (h₂ : twoHatGuessingNumber G₂.coe ≤ ℓ) :
    G.hatGuessingNumber ≤ ℓ := by
  classical
  have htwo_colors : 2 ≤ ℓ + 1 := Nat.succ_le_succ hℓ_pos
  have hv_inter : v ∈ G₁.verts ∩ G₂.verts := hinter ▸ Set.mem_singleton v
  have hv₁ : v ∈ G₁.verts := hv_inter.1
  have hv₂ : v ∈ G₂.verts := hv_inter.2
  have hverts : ∀ u : V, u ∈ G₁.verts ∨ u ∈ G₂.verts := fun u ↦ by
    have hmem : u ∈ (G₁ ⊔ G₂).verts := by rw [hunion]; trivial
    exact hmem
  have hadj_sup : ∀ {x y : V}, G.Adj x y → G₁.Adj x y ∨ G₂.Adj x y := fun {x y} hadj ↦ by
    have hsup : (G₁ ⊔ G₂).Adj x y := by rw [hunion]; exact hadj
    exact hsup
  have hadj_G₁_of_ne : ∀ {x y : V}, x ∈ G₁.verts → x ≠ v → G.Adj x y → G₁.Adj x y := by
    intro x y hx₁ hxv hadj
    refine (hadj_sup hadj).resolve_right fun hadj₂ ↦ hxv ?_
    have hx_inter : x ∈ G₁.verts ∩ G₂.verts := ⟨hx₁, G₂.edge_vert hadj₂⟩
    rwa [hinter, Set.mem_singleton_iff] at hx_inter
  have hadj_G₂_of_ne : ∀ {z y : V}, z ∈ G₂.verts → z ≠ v → G.Adj z y → G₂.Adj z y := by
    intro z y hz₂ hzv hadj
    refine (hadj_sup hadj).resolve_left fun hadj₁ ↦ hzv ?_
    have hz_inter : z ∈ G₁.verts ∩ G₂.verts := ⟨G₁.edge_vert hadj₁, hz₂⟩
    rwa [hinter, Set.mem_singleton_iff] at hz_inter
  by_contra! hgt
  have hwinG : G.HasWinningStrategy (ℓ + 1) :=
    SimpleGraph.hasWinningStrategy_iff_pos_le.mpr
      ⟨Nat.lt_of_lt_of_le (by omega) htwo_colors, hgt⟩
  rw [SimpleGraph.hasWinningStrategy_iff] at hwinG
  obtain ⟨_, S, hS⟩ := hwinG
  rw [SimpleGraph.HatStrategy.isWinning_iff] at hS
  let v₁ : G₁.verts := ⟨v, hv₁⟩
  let v₂ : G₂.verts := ⟨v, hv₂⟩
  let liftNbr₁ (x : G₁.verts) (hx : x ≠ v₁) (σ₁ : G₁.coe.neighborSet x → Fin (ℓ + 1)) :
      G.neighborSet x.1 → Fin (ℓ + 1) :=
    fun y ↦
      have hadj₁ : G₁.Adj x.1 y.1 := hadj_G₁_of_ne x.2 (fun h ↦ hx (Subtype.ext h)) y.2
      σ₁ ⟨⟨y.1, G₁.edge_vert hadj₁.symm⟩, hadj₁⟩
  let K : Set (G₁.verts → Fin (ℓ + 1)) :=
    {φ | ∀ (x : G₁.verts) (hx : x ≠ v₁),
      S.guess x.1 (liftNbr₁ x hx (fun w ↦ φ w.1)) ≠ φ x}
  let res_v₁ (φ : G₁.verts → Fin (ℓ + 1)) : G₁.coe.neighborSet v₁ → Fin (ℓ + 1) :=
    fun w ↦ φ w.1
  have hex_pair : ∃ φ₁ φ₂ : G₁.verts → Fin (ℓ + 1),
      φ₁ ∈ K ∧ φ₂ ∈ K ∧ res_v₁ φ₁ = res_v₁ φ₂ ∧ φ₁ v₁ ≠ φ₂ v₁ := by
    by_contra hno
    push Not at hno
    let S₁ : G₁.coe.HatStrategy (Fin (ℓ + 1)) :=
      ⟨fun x σ₁ ↦
        if hx : x = v₁ then
          let α' : G₁.coe.neighborSet v₁ → Fin (ℓ + 1) := fun w ↦ σ₁ ⟨w.1, hx.symm ▸ w.2⟩
          if hA : ∃ ψ : G₁.verts → Fin (ℓ + 1), ψ ∈ K ∧ res_v₁ ψ = α' then hA.choose v₁ else 0
        else S.guess x.1 (liftNbr₁ x hx σ₁)⟩
    have hS₁_win : S₁.IsWinning := by
      rw [SimpleGraph.HatStrategy.isWinning_iff]
      intro φ
      by_cases hφK : φ ∈ K
      · refine ⟨v₁, ?_⟩
        have hA : ∃ ψ : G₁.verts → Fin (ℓ + 1), ψ ∈ K ∧ res_v₁ ψ = res_v₁ φ := ⟨φ, hφK, rfl⟩
        rw [SimpleGraph.HatStrategy.eval_mk]
        simp only [↓reduceDIte]
        split_ifs with hA'
        · exact hno hA'.choose φ hA'.choose_spec.1 hφK hA'.choose_spec.2
        · exact (hA' hA).elim
      · simp only [K, Set.mem_ofPred_eq] at hφK
        push Not at hφK
        obtain ⟨x, hx, hxeq⟩ := hφK
        refine ⟨x, ?_⟩
        rw [SimpleGraph.HatStrategy.eval_mk]
        simpa [hx] using hxeq
    have hwin₁ : G₁.coe.HasWinningStrategy (ℓ + 1) :=
      SimpleGraph.hasWinningStrategy_iff.mpr ⟨Nat.succ_pos ℓ, S₁, hS₁_win⟩
    have hle₁ := (SimpleGraph.hasWinningStrategy_iff_pos_le.mp hwin₁).2
    omega
  obtain ⟨φ₁, φ₂, hφ₁K, hφ₂K, hres_eq, hne_v⟩ := hex_pair
  let liftNbr₂ (z : G₂.verts) (hz : z ≠ v₂) (σ₂ : G₂.coe.neighborSet z → Fin (ℓ + 1)) :
      G.neighborSet z.1 → Fin (ℓ + 1) :=
    fun y ↦
      have hadj₂ : G₂.Adj z.1 y.1 := hadj_G₂_of_ne z.2 (fun h ↦ hz (Subtype.ext h)) y.2
      σ₂ ⟨⟨y.1, G₂.edge_vert hadj₂.symm⟩, hadj₂⟩
  let liftNbr_v (σ₂ : G₂.coe.neighborSet v₂ → Fin (ℓ + 1)) :
      G.neighborSet v → Fin (ℓ + 1) :=
    fun y ↦
      if hy₁ : G₁.Adj v y.1 then φ₁ ⟨y.1, G₁.edge_vert hy₁.symm⟩
      else
        have hy₂ : G₂.Adj v y.1 := (hadj_sup y.2).resolve_left hy₁
        σ₂ ⟨⟨y.1, G₂.edge_vert hy₂.symm⟩, hy₂⟩
  let S₂ : G₂.coe.HatStrategy (Fin (ℓ + 1)) :=
    ⟨fun z σ₂ ↦
      if hz : z = v₂ then S.guess v (liftNbr_v fun w ↦ σ₂ ⟨w.1, hz.symm ▸ w.2⟩)
      else S.guess z.1 (liftNbr₂ z hz σ₂)⟩
  let L₂ : G₂.verts → Finset (Fin (ℓ + 1)) :=
    fun z ↦ if z = v₂ then {φ₁ v₁, φ₂ v₁} else Finset.univ
  have hL₂_v : 2 ≤ (L₂ v₂).card := by
    simp only [L₂, ↓reduceIte, Finset.card_pair hne_v, le_rfl]
  have hL₂_u : ∀ z : G₂.verts, z ≠ v₂ → ℓ + 1 ≤ (L₂ z).card := fun z hz ↦ by
    simp [L₂, hz]
  obtain ⟨ψ, hψ_mem, hψ_miss⟩ :=
    adversaryWinsLists_of_two_le_and_add_one_le G₂.coe v₂ L₂ h₂ hL₂_v hL₂_u S₂
  have hψ_v : ψ v₂ = φ₁ v₁ ∨ ψ v₂ = φ₂ v₁ := by
    have hm := hψ_mem v₂
    simpa [L₂] using hm
  let φ_star : G₁.verts → Fin (ℓ + 1) := if ψ v₂ = φ₁ v₁ then φ₁ else φ₂
  have hφ_star_K : φ_star ∈ K := by
    by_cases h : ψ v₂ = φ₁ v₁ <;> simp [φ_star, h, hφ₁K, hφ₂K]
  have hφ_star_res : res_v₁ φ_star = res_v₁ φ₁ := by
    by_cases h : ψ v₂ = φ₁ v₁ <;> simp [φ_star, h, hres_eq.symm]
  have hφ_star_v : φ_star v₁ = ψ v₂ := by
    rcases hψ_v with h | h
    · simp [φ_star, h]
    · dsimp only [φ_star]
      split_ifs with h1
      · exact h1.symm
      · exact h.symm
  let c : V → Fin (ℓ + 1) :=
    fun u ↦ if hu₁ : u ∈ G₁.verts then φ_star ⟨u, hu₁⟩ else ψ ⟨u, (hverts u).resolve_left hu₁⟩
  have hc_G₁ : ∀ x : G₁.verts, c x.1 = φ_star x := fun x ↦ by simp [c, x.2]
  have hc_G₂ : ∀ z : G₂.verts, c z.1 = ψ z := fun z ↦ by
    by_cases hz₁ : z.1 ∈ G₁.verts
    · have hzv : z.1 = v := by
        have hmem : z.1 ∈ G₁.verts ∩ G₂.verts := ⟨hz₁, z.2⟩
        rwa [hinter, Set.mem_singleton_iff] at hmem
      have hx_eq : (⟨z.1, hz₁⟩ : G₁.verts) = v₁ := Subtype.ext hzv
      have hz_eq : z = v₂ := Subtype.ext hzv
      rw [hc_G₁ ⟨z.1, hz₁⟩, hx_eq, hz_eq, hφ_star_v]
    · simp [c, hz₁]
  obtain ⟨u, hu_win⟩ := hS c
  by_cases huv : u = v
  · subst huv
    have heval_v : S.eval c u = S₂.eval ψ v₂ := by
      rw [SimpleGraph.HatStrategy.eval_def, SimpleGraph.HatStrategy.eval_mk]
      simp only [↓reduceDIte]
      congr 1; funext y
      by_cases hy₁ : G₁.Adj u y.1
      · have hy_mem₁ : y.1 ∈ G₁.verts := G₁.edge_vert hy₁.symm
        have hres_y : φ_star ⟨y.1, hy_mem₁⟩ = φ₁ ⟨y.1, hy_mem₁⟩ :=
          congrFun hφ_star_res ⟨⟨y.1, hy_mem₁⟩, hy₁⟩
        simp [liftNbr_v, hy₁, hc_G₁ ⟨y.1, hy_mem₁⟩, hres_y]
      · have hy₂ : G₂.Adj u y.1 := (hadj_sup y.2).resolve_left hy₁
        simp [liftNbr_v, hy₁, hc_G₂ ⟨y.1, G₂.edge_vert hy₂.symm⟩]
    exact hψ_miss v₂ (heval_v.symm.trans (hu_win.trans (hc_G₂ v₂)))
  · rcases hverts u with hu₁ | hu₂
    · let x : G₁.verts := ⟨u, hu₁⟩
      have hx : x ≠ v₁ := fun h ↦ huv (congrArg Subtype.val h)
      have heval_x : S.eval c u = S.guess x.1 (liftNbr₁ x hx (fun w ↦ φ_star w.1)) := by
        rw [SimpleGraph.HatStrategy.eval_def]
        congr 1; funext y
        have hadj₁ : G₁.Adj u y.1 := hadj_G₁_of_ne hu₁ huv y.2
        exact hc_G₁ ⟨y.1, G₁.edge_vert hadj₁.symm⟩
      exact hφ_star_K x hx (heval_x.symm.trans (hu_win.trans (hc_G₁ x)))
    · let z : G₂.verts := ⟨u, hu₂⟩
      have hz : z ≠ v₂ := fun h ↦ huv (congrArg Subtype.val h)
      have heval_z : S.eval c u = S₂.eval ψ z := by
        rw [SimpleGraph.HatStrategy.eval_def, SimpleGraph.HatStrategy.eval_mk]
        simp only [hz, ↓reduceDIte]
        congr 1; funext y
        have hadj₂ : G₂.Adj u y.1 := hadj_G₂_of_ne hu₂ huv y.2
        exact hc_G₂ ⟨y.1, G₂.edge_vert hadj₂.symm⟩
      exact hψ_miss z (heval_z.symm.trans (hu_win.trans (hc_G₂ z)))

/-- If `G = G₁ ⊔ G₂` and `G₁.verts ∩ G₂.verts = {v}`, with `G₁.coe.hatGuessingNumber ≤ ℓ` and
`twoHatGuessingNumber G₂.coe ≤ ℓ`, then `G.hatGuessingNumber ≤ ℓ`. -/
theorem hatGuessingNumber_le_of_subgraph_union_inter_singleton {V : Type*} [Finite V]
    {G : SimpleGraph V} (G₁ G₂ : G.Subgraph) {v : V} {ℓ : ℕ}
    (hunion : G₁ ⊔ G₂ = ⊤) (hinter : G₁.verts ∩ G₂.verts = {v})
    (h₁ : G₁.coe.hatGuessingNumber ≤ ℓ) (h₂ : twoHatGuessingNumber G₂.coe ≤ ℓ) :
    G.hatGuessingNumber ≤ ℓ := by
  have hv₁ : v ∈ G₁.verts := (hinter ▸ Set.mem_singleton v : v ∈ G₁.verts ∩ G₂.verts).1
  have _ : Nonempty G₁.verts := ⟨⟨v, hv₁⟩⟩
  have hℓ_pos : 0 < ℓ := (SimpleGraph.hatGuessingNumber_pos G₁.coe).trans_le h₁
  exact hatGuessingNumber_le_of_subgraph_union_aux G₁ G₂ hℓ_pos hunion hinter h₁ h₂

/-- Cut-vertex formulation of the subgraph union bound: if `v` is a cut-vertex of `G`,
`G₁ ⊔ G₂ = ⊤`, `G₁.verts ∩ G₂.verts = {v}`, `G₁.coe.hatGuessingNumber ≤ ℓ`, and
`twoHatGuessingNumber G₂.coe ≤ ℓ`, then `G.hatGuessingNumber ≤ ℓ`. -/
theorem hatGuessingNumber_le_of_subgraph_union_cutVertex {V : Type*} [Finite V]
    {G : SimpleGraph V} (G₁ G₂ : G.Subgraph) {v : V} {ℓ : ℕ}
    (hv : G.IsCutVertex v) (hunion : G₁ ⊔ G₂ = ⊤) (hinter : G₁.verts ∩ G₂.verts = {v})
    (h₁ : G₁.coe.hatGuessingNumber ≤ ℓ) (h₂ : twoHatGuessingNumber G₂.coe ≤ ℓ) :
    G.hatGuessingNumber ≤ ℓ := by
  have hex_adj : ∃ w : V, G.Adj v w := by
    by_contra! hno
    exact hv.not_isIsolated hno
  obtain ⟨w, hadj⟩ := hex_adj
  have hsup : (G₁ ⊔ G₂).Adj v w := by rw [hunion]; exact hadj
  have hℓ_pos : 0 < ℓ := by
    rcases hsup with hadj₁ | hadj₂
    · have _ : Nonempty G₁.verts := ⟨⟨v, G₁.edge_vert hadj₁⟩⟩
      exact (SimpleGraph.hatGuessingNumber_pos G₁.coe).trans_le h₁
    · have _ : Nonempty G₂.verts := ⟨⟨v, G₂.edge_vert hadj₂⟩⟩
      exact (twoHatGuessingNumber_pos G₂.coe).trans_le h₂
  exact hatGuessingNumber_le_of_subgraph_union_aux G₁ G₂ hℓ_pos hunion hinter h₁ h₂

private lemma hatGuessingNumber_le_of_forall_connectedComponent {V : Type*} [Finite V]
    {G : SimpleGraph V} {ℓ : ℕ}
    (hC : ∀ C : G.ConnectedComponent, (G.induce C.supp).hatGuessingNumber ≤ ℓ) :
    G.hatGuessingNumber ≤ ℓ := by
  classical
  rw [SimpleGraph.hatGuessingNumber_def]
  refine csSup_le' fun q hq ↦ ?_
  have hq' : G.HasWinningStrategy q := hq
  rw [SimpleGraph.hasWinningStrategy_iff] at hq'
  obtain ⟨hqpos, S, hS⟩ := hq'
  rw [SimpleGraph.HatStrategy.isWinning_iff] at hS
  have hcomp_adj : ∀ (C : G.ConnectedComponent) (u : C.supp) (w : G.neighborSet u.1),
      w.1 ∈ C.supp := fun C u w ↦ by
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff]
    exact (SimpleGraph.ConnectedComponent.sound w.2.symm.reachable).trans
      ((SimpleGraph.ConnectedComponent.mem_supp_iff C u.1).mp u.2)
  let S_comp (C : G.ConnectedComponent) : (G.induce C.supp).HatStrategy (Fin q) :=
    ⟨fun u σ ↦ S.guess u.1 (fun w ↦ σ ⟨⟨w.1, hcomp_adj C u w⟩, w.2⟩)⟩
  by_cases hex : ∃ C : G.ConnectedComponent, (S_comp C).IsWinning
  · obtain ⟨C, hwinC⟩ := hex
    have hhasC : (G.induce C.supp).HasWinningStrategy q :=
      SimpleGraph.hasWinningStrategy_iff.mpr ⟨hqpos, S_comp C, hwinC⟩
    exact (SimpleGraph.hasWinningStrategy_iff_pos_le.mp hhasC).2.trans (hC C)
  · exfalso
    push Not at hex
    have hdefeat : ∀ C : G.ConnectedComponent,
        ∃ φ : C.supp → Fin q, ∀ u : C.supp, (S_comp C).eval φ u ≠ φ u := fun C ↦ by
      have hn := hex C
      rw [SimpleGraph.HatStrategy.isWinning_iff] at hn
      push Not at hn
      exact hn
    let c : V → Fin q := fun v ↦
      (hdefeat (G.connectedComponentMk v)).choose
        ⟨v, (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr rfl⟩
    obtain ⟨u, hu⟩ := hS c
    let C := G.connectedComponentMk u
    let uC : C.supp := ⟨u, (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr rfl⟩
    have hchoose_eq : ∀ (C₁ C₂ : G.ConnectedComponent) (hC_eq : C₁ = C₂) (x : V)
        (hx₁ : x ∈ C₁.supp) (hx₂ : x ∈ C₂.supp),
        (hdefeat C₁).choose ⟨x, hx₁⟩ = (hdefeat C₂).choose ⟨x, hx₂⟩ := by
      intro C₁ C₂ hC_eq x hx₁ hx₂
      subst hC_eq
      rfl
    have heval : S.eval c u = (S_comp C).eval (hdefeat C).choose uC := by
      rw [SimpleGraph.HatStrategy.eval_def, SimpleGraph.HatStrategy.eval_mk]
      congr 1; funext w
      have hCw : G.connectedComponentMk w.1 = C :=
        (SimpleGraph.ConnectedComponent.mem_supp_iff C w.1).mp (hcomp_adj C uC w)
      exact hchoose_eq (G.connectedComponentMk w.1) C hCw w.1 _ _
    exact (hdefeat C).choose_spec uC (heval.symm.trans hu)

private def induceInduceIso {V : Type*} (G : SimpleGraph V) (U : Set V) (D : Set U) :
    (G.induce U).induce D ≃g G.induce (Subtype.val '' D) where
  toFun x := ⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩
  invFun y := ⟨⟨y.1, by obtain ⟨z, _, hzy⟩ := y.2; exact hzy ▸ z.2⟩, by
    obtain ⟨z, hzD, hzy⟩ := y.2
    exact (Subtype.ext hzy : z = ⟨y.1, hzy ▸ z.2⟩) ▸ hzD⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

private lemma twoHatGuessingNumber_induce_le_of_forall_isBlock {V : Type*} [Finite V]
    {G : SimpleGraph V} {ℓ : ℕ}
    (hB : ∀ B : Set V, G.IsBlock B → twoHatGuessingNumber (G.induce B) ≤ ℓ)
    (U : Set V) (D : Set U) (hD : (G.induce U).IsBlock D) :
    twoHatGuessingNumber ((G.induce U).induce D) ≤ ℓ := by
  let D' : Set V := Subtype.val '' D
  let e := induceInduceIso G U D
  have hconn : (G.induce D').Connected := e.connected_iff.mp hD.connected
  have hcut : ∀ y : D', ¬ (G.induce D').IsCutVertex y := fun y ↦ by
    obtain ⟨x, rfl⟩ := e.surjective y
    rw [e.isCutVertex_iff]
    exact hD.not_isCutVertex x
  obtain ⟨B, hB_block, hDB⟩ := SimpleGraph.exists_isBlock_superset hconn hcut
  let emb : G.induce D' ↪g G.induce B :=
    { toFun := fun y ↦ ⟨y.1, hDB y.2⟩
      inj' := fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
      map_rel_iff' := Iff.rfl }
  calc twoHatGuessingNumber ((G.induce U).induce D)
      = twoHatGuessingNumber (G.induce D') := twoHatGuessingNumber_congr e
    _ ≤ twoHatGuessingNumber (G.induce B) := twoHatGuessingNumber_le_of_copy emb.toCopy
    _ ≤ ℓ := hB B hB_block

private lemma exists_terminal_block {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) {v₀ : V} (hv₀ : G.IsCutVertex v₀) :
    ∃ (B : Set V) (c : V), G.IsBlock B ∧ G.IsCutVertex c ∧ c ∈ B ∧
      ∀ w ∈ B, G.IsCutVertex w → w = c := by
  classical
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite G.BlockCutVertex
  have hTree : G.blockCutGraph.IsTree := G.blockCutGraph_isTree_iff.mpr hconn
  let r : G.BlockCutVertex := .inr ⟨v₀, hv₀⟩
  let pathTo (x : G.BlockCutVertex) := (hTree.existsUnique_path r x).choose
  have hpathTo (x : G.BlockCutVertex) : (pathTo x).IsPath :=
    (hTree.existsUnique_path r x).choose_spec.1
  have hpathTo_uniq (x : G.BlockCutVertex) (q : G.blockCutGraph.Walk r x) (hq : q.IsPath) :
      q = pathTo x :=
    (hTree.existsUnique_path r x).choose_spec.2 q hq
  obtain ⟨z, _, hz_max⟩ :=
    Finset.exists_max_image (Finset.univ : Finset G.BlockCutVertex)
      (fun x ↦ (pathTo x).length) ⟨r, Finset.mem_univ r⟩
  obtain ⟨B₀, _, hB₀, _, _, hv₀B₀, _⟩ := hv₀.exists_isBlock_ne
  have hadj_r : G.blockCutGraph.Adj r (.inl ⟨B₀, hB₀⟩) :=
    (G.blockCutGraph_adj_cutVertex_block ⟨v₀, hv₀⟩ ⟨B₀, hB₀⟩).mpr hv₀B₀
  have hpath_B₀ : hadj_r.toWalk = pathTo (.inl ⟨B₀, hB₀⟩) :=
    hpathTo_uniq _ hadj_r.toWalk (SimpleGraph.Walk.IsPath.of_adj hadj_r)
  have hlen_pos : 1 ≤ (pathTo z).length := by
    have h1 : (pathTo (.inl ⟨B₀, hB₀⟩)).length = 1 := by rw [← hpath_B₀]; simp
    simpa [h1] using hz_max (.inl ⟨B₀, hB₀⟩) (Finset.mem_univ _)
  have hp_not_nil : ¬ (pathTo z).Nil :=
    SimpleGraph.Walk.not_nil_iff_lt_length.mpr (by omega)
  have hadj_pen : G.blockCutGraph.Adj z (pathTo z).penultimate :=
    ((pathTo z).adj_penultimate hp_not_nil).symm
  have huniq_nbr : ∀ w : G.BlockCutVertex, G.blockCutGraph.Adj z w →
      w = (pathTo z).penultimate := by
    intro w hadj_zw
    have hw_supp : w ∈ (pathTo z).support := by
      by_contra hnot
      have hcat_path : ((pathTo z).concat hadj_zw).IsPath :=
        (hpathTo z).concat hnot hadj_zw
      have hcat_eq := hpathTo_uniq w ((pathTo z).concat hadj_zw) hcat_path
      have hle := hz_max w (Finset.mem_univ w)
      rw [← hcat_eq, SimpleGraph.Walk.length_concat] at hle
      omega
    exact hTree.isAcyclic.eq_penultimate_of_adj_end (hpathTo z) hadj_zw hw_supp
  rcases z with B | u
  · rcases hpen : (pathTo (.inl B)).penultimate with C | c
    · rw [hpen] at hadj_pen
      exact (G.not_blockCutGraph_adj_block_block B C hadj_pen).elim
    · rw [hpen] at hadj_pen huniq_nbr
      refine ⟨B.1, c.1, B.2, c.2, (G.blockCutGraph_adj_block_cutVertex B c).mp hadj_pen,
        fun w hwB hw_cut ↦ ?_⟩
      have hadj_w : G.blockCutGraph.Adj (.inl B) (.inr ⟨w, hw_cut⟩) :=
        (G.blockCutGraph_adj_block_cutVertex B ⟨w, hw_cut⟩).mpr hwB
      have heq := Sum.inr.inj (huniq_nbr (.inr ⟨w, hw_cut⟩) hadj_w)
      exact congrArg Subtype.val heq
  · exfalso
    obtain ⟨B₁, B₂, hB₁, hB₂, hne12, hu₁, hu₂⟩ := u.2.exists_isBlock_ne
    have h1 := huniq_nbr (.inl ⟨B₁, hB₁⟩)
      ((G.blockCutGraph_adj_cutVertex_block u ⟨B₁, hB₁⟩).mpr hu₁)
    have h2 := huniq_nbr (.inl ⟨B₂, hB₂⟩)
      ((G.blockCutGraph_adj_cutVertex_block u ⟨B₂, hB₂⟩).mpr hu₂)
    exact hne12 (congrArg Subtype.val (Sum.inl.inj (h1.trans h2.symm)))

private def inducedSubgraphOfSet {V : Type*} (G : SimpleGraph V) (s : Set V) : G.Subgraph where
  verts := s
  Adj x y := x ∈ s ∧ y ∈ s ∧ G.Adj x y
  adj_sub h := h.2.2
  edge_vert h := h.1
  symm := ⟨fun _ _ ⟨hx, hy, hadj⟩ ↦ ⟨hy, hx, hadj.symm⟩⟩

private def inducedSubgraphOfSetCoeIso {V : Type*} (G : SimpleGraph V) (s : Set V) :
    (inducedSubgraphOfSet G s).coe ≃g G.induce s where
  toFun := id
  invFun := id
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' {a b} :=
    ⟨fun h ↦ ⟨a.2, b.2, h⟩, fun h ↦ h.2.2⟩

private lemma hatGuessingNumber_le_of_forall_isBlock_card :
    ∀ (n : ℕ) {W : Type*} [Fintype W] (H : SimpleGraph W) {ℓ : ℕ},
      Fintype.card W = n →
      (∀ B : Set W, H.IsBlock B → twoHatGuessingNumber (H.induce B) ≤ ℓ) →
      H.hatGuessingNumber ≤ ℓ := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W _ H ℓ hcard hBH
    classical
    rcases isEmpty_or_nonempty W with hemp | hneW
    · simp
    · by_cases hconn : H.Connected
      · by_cases hex_cut : ∃ v₀ : W, H.IsCutVertex v₀
        · obtain ⟨v₀, hv₀⟩ := hex_cut
          obtain ⟨B, c, hB_blk, hc_cut, hcB, huniq_cut⟩ := exists_terminal_block hconn hv₀
          obtain ⟨b, hbB, hadj_cb⟩ :=
            hB_blk.exists_adj_of_not_isIsolated_mem hc_cut.not_isIsolated hcB
          have hbc : b ≠ c := (H.ne_of_adj hadj_cb).symm
          let V₁ : Set W := Bᶜ ∪ {c}
          let G₁ : H.Subgraph := inducedSubgraphOfSet H V₁
          let G₂ : H.Subgraph := inducedSubgraphOfSet H B
          have hb_not_V₁ : b ∉ V₁ := by simp [V₁, hbB, hbc]
          have hcard_lt : Fintype.card V₁ < n := by
            rw [← hcard]
            refine Fintype.card_lt_of_injective_not_surjective Subtype.val Subtype.val_injective
              fun hsurj ↦ ?_
            obtain ⟨z, hzb⟩ := hsurj b
            exact hb_not_V₁ (hzb ▸ z.2)
          have hinter : G₁.verts ∩ G₂.verts = {c} := by
            ext x
            simp only [G₁, G₂, inducedSubgraphOfSet, V₁, Set.mem_inter_iff, Set.mem_union,
              Set.mem_compl_iff, Set.mem_singleton_iff]
            exact ⟨fun ⟨h1, h2⟩ ↦ h1.resolve_left (not_not.mpr h2),
              fun hxc ↦ ⟨Or.inr hxc, hxc ▸ hcB⟩⟩
          have hunion : G₁ ⊔ G₂ = ⊤ := by
            ext x y
            · simp only [SimpleGraph.Subgraph.verts_sup, SimpleGraph.Subgraph.verts_top, G₁, G₂,
                inducedSubgraphOfSet, V₁, Set.mem_union, Set.mem_compl_iff,
                Set.mem_singleton_iff, Set.mem_univ, iff_true]
              exact (em (x ∈ B)).symm.imp_left Or.inl
            · simp only [SimpleGraph.Subgraph.sup_adj, SimpleGraph.Subgraph.top_adj, G₁, G₂,
                inducedSubgraphOfSet, V₁]
              refine ⟨fun h ↦ h.elim (fun h1 ↦ h1.2.2) (fun h2 ↦ h2.2.2), fun hadj ↦ ?_⟩
              by_cases hxB : x ∈ B <;> by_cases hyB : y ∈ B
              · exact Or.inr ⟨hxB, hyB, hadj⟩
              · obtain ⟨D, hD, hxyD⟩ := hadj.exists_isBlock_superset_pair
                have hBD : B ≠ D := fun heq ↦ hyB (heq ▸ hxyD (by simp))
                have hx_cut : H.IsCutVertex x :=
                  hB_blk.isCutVertex_of_ne hD hBD hxB (hxyD (by simp))
                have hxc : x = c := huniq_cut x hxB hx_cut
                exact Or.inl ⟨Or.inr hxc, Or.inl hyB, hadj⟩
              · obtain ⟨D, hD, hxyD⟩ := hadj.exists_isBlock_superset_pair
                have hBD : B ≠ D := fun heq ↦ hxB (heq ▸ hxyD (by simp))
                have hy_cut : H.IsCutVertex y :=
                  hB_blk.isCutVertex_of_ne hD hBD hyB (hxyD (by simp))
                have hyc : y = c := huniq_cut y hyB hy_cut
                exact Or.inl ⟨Or.inl hxB, Or.inr hyc, hadj⟩
              · exact Or.inl ⟨Or.inl hxB, Or.inl hyB, hadj⟩
          have hIH₁ : (H.induce V₁).hatGuessingNumber ≤ ℓ :=
            ih (Fintype.card V₁) hcard_lt (H.induce V₁) rfl
              (twoHatGuessingNumber_induce_le_of_forall_isBlock hBH V₁)
          have h₁ : G₁.coe.hatGuessingNumber ≤ ℓ :=
            (SimpleGraph.Iso.hatGuessingNumber_eq (inducedSubgraphOfSetCoeIso H V₁)).trans_le
              hIH₁
          have h₂ : twoHatGuessingNumber G₂.coe ≤ ℓ :=
            (twoHatGuessingNumber_congr (inducedSubgraphOfSetCoeIso H B)).trans_le (hBH B hB_blk)
          exact hatGuessingNumber_le_of_subgraph_union_cutVertex G₁ G₂ hc_cut hunion hinter h₁ h₂
        · push Not at hex_cut
          have hUniv : H.IsBlock Set.univ :=
            SimpleGraph.isBlock_univ_of_forall_not_isCutVertex hconn hex_cut
          calc H.hatGuessingNumber
              ≤ twoHatGuessingNumber H := hatGuessingNumber_le_twoHatGuessingNumber H
            _ = twoHatGuessingNumber (H.induce Set.univ) :=
                (twoHatGuessingNumber_congr H.induceUnivIso).symm
            _ ≤ ℓ := hBH Set.univ hUniv
      · refine hatGuessingNumber_le_of_forall_connectedComponent fun C ↦ ?_
        have hnot_all : ∃ w : W, w ∉ C.supp := by
          by_contra hall
          push Not at hall
          refine hconn ⟨fun x y ↦ ?_⟩
          have hxC := (SimpleGraph.ConnectedComponent.mem_supp_iff C x).mp (hall x)
          have hyC := (SimpleGraph.ConnectedComponent.mem_supp_iff C y).mp (hall y)
          exact SimpleGraph.ConnectedComponent.exact (hxC.trans hyC.symm)
        obtain ⟨w, hwC⟩ := hnot_all
        have hcard_lt : Fintype.card C.supp < n := by
          rw [← hcard]
          refine Fintype.card_lt_of_injective_not_surjective Subtype.val Subtype.val_injective
            fun hsurj ↦ ?_
          obtain ⟨z, hzw⟩ := hsurj w
          exact hwC (hzw ▸ z.2)
        exact ih (Fintype.card C.supp) hcard_lt (H.induce C.supp) rfl
          (twoHatGuessingNumber_induce_le_of_forall_isBlock hBH C.supp)

/-- If every block `B` of a finite graph `G` satisfies
`twoHatGuessingNumber (G.induce B) ≤ ℓ`, then `G.hatGuessingNumber ≤ ℓ`. -/
theorem hatGuessingNumber_le_of_forall_isBlock {V : Type*} [Finite V] {G : SimpleGraph V} {ℓ : ℕ}
    (hB : ∀ B : Set V, G.IsBlock B → twoHatGuessingNumber (G.induce B) ≤ ℓ) :
    G.hatGuessingNumber ≤ ℓ := by
  cases nonempty_fintype V
  exact hatGuessingNumber_le_of_forall_isBlock_card (Fintype.card V) G rfl hB

/-! ### 5. Lovász Local Lemma Degree Bound, Cycles, and Cactus Graphs -/

private def normalizeTwoStrategy {V : Type*} {G : SimpleGraph V} {q : ℕ} (hq : 2 ≤ q)
    (S : TwoHatStrategy G (Fin q)) : TwoHatStrategy G (Fin q) where
  guess v σ i :=
    let g₀ := S.guess v σ 0
    let g₁ := S.guess v σ 1
    let alt : Fin q := if h : g₀.1 + 1 < q then ⟨g₀.1 + 1, h⟩ else ⟨0, by omega⟩
    if i = 0 then g₀ else if g₁ = g₀ then alt else g₁

private lemma normalizeTwoStrategy_ne {V : Type*} {G : SimpleGraph V} {q : ℕ} (hq : 2 ≤ q)
    (S : TwoHatStrategy G (Fin q)) (v : V) (σ : G.neighborSet v → Fin q) :
    (normalizeTwoStrategy hq S).guess v σ 0 ≠ (normalizeTwoStrategy hq S).guess v σ 1 := by
  simp only [normalizeTwoStrategy, ↓reduceIte, Fin.one_eq_zero_iff, Nat.succ_succ_ne_one]
  by_cases heq : S.guess v σ 1 = S.guess v σ 0
  · simp only [heq, ↓reduceIte]
    by_cases hlt : (S.guess v σ 0).1 + 1 < q
    · simp only [hlt, ↓reduceDIte]
      intro hval
      have hv := congrArg Fin.val hval
      dsimp at hv; omega
    · simp only [hlt, ↓reduceDIte]
      intro hval
      have hv := congrArg Fin.val hval
      dsimp at hv
      have := (S.guess v σ 0).isLt
      omega
  · simp only [heq, ↓reduceIte]
    exact Ne.symm heq

private lemma normalizeTwoStrategy_subset_win {V : Type*} {G : SimpleGraph V} {q : ℕ}
    (hq : 2 ≤ q) (S : TwoHatStrategy G (Fin q)) (ω : V → Fin q) (v : V) :
    (∃ i : Fin 2, S.eval ω v i = ω v) →
      ∃ i : Fin 2, (normalizeTwoStrategy hq S).eval ω v i = ω v := by
  rintro ⟨i, hi⟩
  rw [TwoHatStrategy.eval_def] at hi
  fin_cases i
  · exact ⟨0, by simpa [TwoHatStrategy.eval_def, normalizeTwoStrategy] using hi⟩
  · by_cases heq : S.guess v (fun w ↦ ω w.1) 1 = S.guess v (fun w ↦ ω w.1) 0
    · exact ⟨0, by simpa [TwoHatStrategy.eval_def, normalizeTwoStrategy, heq] using hi⟩
    · exact ⟨1, by simpa [TwoHatStrategy.eval_def, normalizeTwoStrategy, heq] using hi⟩

/-- For any finite graph `G` and integer `t ≥ 1`, if `(G.neighborSet v).ncard < t` for every
vertex `v`, then `(twoHatGuessingNumber G : ℝ) < 2 * Real.exp 1 * t`. -/
theorem twoHatGuessingNumber_lt_two_mul_exp_mul_of_forall_ncard_neighborSet_lt {V : Type*}
    [Finite V] {G : SimpleGraph V} {t : ℕ} (ht : 1 ≤ t)
    (hdeg : ∀ v : V, (G.neighborSet v).ncard < t) :
    (twoHatGuessingNumber G : ℝ) < 2 * Real.exp 1 * t := by
  rcases isEmpty_or_nonempty V with hemp | hneV
  · rw [twoHatGuessingNumber_of_isEmpty, Nat.cast_zero]
    have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
    positivity
  · cases nonempty_fintype V
    classical
    by_contra! hge
    let q := twoHatGuessingNumber G
    have hq_real_gt : (4 : ℝ) < q := by
      have hexp : (2 : ℝ) < Real.exp 1 := Real.exp_one_gt_two
      have ht1 : (1 : ℝ) ≤ t := Nat.one_le_cast.mpr ht
      nlinarith
    have hq2 : 2 ≤ q := by
      have : 4 < q := by exact_mod_cast hq_real_gt
      omega
    have hq0 : 0 < q := by omega
    obtain ⟨_, S, hS⟩ := hasTwoWinningStrategy_iff_pos_le.mpr ⟨hq0, le_rfl⟩
    let S' := normalizeTwoStrategy hq2 S
    let Ω := V → Fin q
    let _ : Nonempty (Fin q) := ⟨⟨0, hq0⟩⟩
    let P : MeasureTheory.Measure Ω := ProbabilityTheory.uniformOn (Set.univ : Set Ω)
    let A' : V → Set Ω := fun v ↦ {ω : Ω | ∃ i : Fin 2, S'.eval ω v i = ω v}
    let D : Digraph V := G.toDigraph
    let proj (v : V) (ω : Ω) : {w : V // w ≠ v} → Fin q := fun w ↦ ω w.1
    have hsplit (v : V) (T : Set ({w : V // w ≠ v} → Fin q)) :
        P (A' v ∩ proj v ⁻¹' T) = ((2 : ℝ≥0∞) / q) * P (proj v ⁻¹' T) := by
      let V' := {w : V // w ≠ v}
      let T_fin : Finset (V' → Fin q) := T.toFinset
      let splitEquiv : Ω ≃ (V' → Fin q) × Fin q :=
        { toFun := fun ω ↦ (proj v ω, ω v)
          invFun := fun p u ↦ if huv : u = v then p.2 else p.1 ⟨u, huv⟩
          left_inv := fun ω ↦ by ext u; by_cases huv : u = v <;> simp [proj, huv]
          right_inv := fun ⟨g, a⟩ ↦ Prod.ext (funext fun x ↦ by simp [proj, x.2]) (by simp) }
      have hcard_Ω : Fintype.card Ω = Fintype.card (V' → Fin q) * q := by
        rw [Fintype.card_congr splitEquiv, Fintype.card_prod, Fintype.card_fin]
      let pre_fin : Finset Ω := (proj v ⁻¹' T).toFinset
      have hpre_coe : (pre_fin : Set Ω) = proj v ⁻¹' T := Set.coe_toFinset _
      have hcard_pre : pre_fin.card = T_fin.card * q := by
        let sig_pre : Finset (Σ _ : V' → Fin q, Fin q) := T_fin.sigma fun _ ↦ Finset.univ
        have hsig_pre : sig_pre.card = T_fin.card * q := by
          simp [sig_pre, Finset.card_sigma]
        rw [← hsig_pre]
        refine Finset.card_bij (fun ω _ ↦ ⟨proj v ω, ω v⟩) (fun ω hω ↦ ?_)
          (fun ω₁ _ ω₂ _ heq ↦ ?_) (fun ⟨g, a⟩ hga ↦ ?_)
        · simp only [pre_fin, Set.mem_toFinset, Set.mem_preimage] at hω
          simp [sig_pre, T_fin, hω]
        · apply splitEquiv.injective
          exact Prod.ext (congrArg Sigma.fst heq) (eq_of_heq (Sigma.mk.inj heq).2)
        · simp only [sig_pre, Finset.mem_sigma, T_fin, Set.mem_toFinset, Finset.mem_univ,
            and_true] at hga
          let ω := splitEquiv.symm (g, a)
          have hfst : proj v ω = g := congrArg Prod.fst (splitEquiv.apply_symm_apply (g, a))
          have hsnd : ω v = a := congrArg Prod.snd (splitEquiv.apply_symm_apply (g, a))
          refine ⟨ω, ?_, Sigma.ext hfst (heq_of_eq hsnd)⟩
          simp [pre_fin, hfst, hga]
      let inter_fin : Finset Ω := (A' v ∩ proj v ⁻¹' T).toFinset
      have hinter_coe : (inter_fin : Set Ω) = A' v ∩ proj v ⁻¹' T := Set.coe_toFinset _
      let pairAt (g : V' → Fin q) : Finset (Fin q) :=
        {S'.guess v (fun x ↦ g ⟨x.1, (G.ne_of_adj x.2).symm⟩) 0,
         S'.guess v (fun x ↦ g ⟨x.1, (G.ne_of_adj x.2).symm⟩) 1}
      have hpair_card : ∀ g : V' → Fin q, (pairAt g).card = 2 := fun g ↦
        Finset.card_pair (normalizeTwoStrategy_ne hq2 S v _)
      have hcard_inter : inter_fin.card = T_fin.card * 2 := by
        let sig : Finset (Σ _ : V' → Fin q, Fin q) := T_fin.sigma pairAt
        have hsig_card : sig.card = T_fin.card * 2 := by
          simp [sig, Finset.card_sigma, hpair_card]
        rw [← hsig_card]
        refine Finset.card_bij (fun ω _ ↦ ⟨proj v ω, ω v⟩) (fun ω hω ↦ ?_)
          (fun ω₁ _ ω₂ _ heq ↦ ?_) (fun ⟨g, a⟩ hga ↦ ?_)
        · simp only [inter_fin, Set.mem_toFinset, Set.mem_inter_iff, A', Set.mem_ofPred_eq,
            Set.mem_preimage] at hω
          simp only [sig, Finset.mem_sigma, T_fin, Set.mem_toFinset]
          refine ⟨hω.2, ?_⟩
          obtain ⟨i, hi⟩ := hω.1
          rw [TwoHatStrategy.eval_def] at hi
          fin_cases i
          · exact Finset.mem_insert.mpr (Or.inl hi.symm)
          · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr hi.symm))
        · apply splitEquiv.injective
          exact Prod.ext (congrArg Sigma.fst heq) (eq_of_heq (Sigma.mk.inj heq).2)
        · simp only [sig, Finset.mem_sigma, T_fin, Set.mem_toFinset] at hga
          let ω := splitEquiv.symm (g, a)
          have hfst : proj v ω = g := congrArg Prod.fst (splitEquiv.apply_symm_apply (g, a))
          have hsnd : ω v = a := congrArg Prod.snd (splitEquiv.apply_symm_apply (g, a))
          refine ⟨ω, ?_, Sigma.ext hfst (heq_of_eq hsnd)⟩
          simp only [inter_fin, Set.mem_toFinset, Set.mem_inter_iff, A', Set.mem_ofPred_eq,
            Set.mem_preimage, hfst, hsnd]
          refine ⟨?_, hga.1⟩
          have heval_g : ∀ i : Fin 2,
              S'.eval ω v i = S'.guess v (fun x ↦ g ⟨x.1, (G.ne_of_adj x.2).symm⟩) i := by
            intro i
            rw [TwoHatStrategy.eval_def]
            congr 1; funext x
            exact congrFun hfst ⟨x.1, (G.ne_of_adj x.2).symm⟩
          rcases Finset.mem_insert.mp hga.2 with ha0 | ha1
          · exact ⟨0, (heval_g 0).trans ha0.symm⟩
          · exact ⟨1, (heval_g 1).trans (Finset.mem_singleton.mp ha1).symm⟩
      have hP_fin : ∀ F : Finset Ω, P (F : Set Ω) = (F.card : ℝ≥0∞) / Fintype.card Ω := by
        intro F
        have huniv : (Set.univ : Set Ω) = ((Finset.univ : Finset Ω) : Set Ω) := by simp
        change ProbabilityTheory.uniformOn (Set.univ : Set Ω) (F : Set Ω) = _
        rw [huniv, ProbabilityTheory.uniformOn_apply_finset, Finset.univ_inter, Finset.card_univ]
      rw [← hinter_coe, ← hpre_coe, hP_fin inter_fin, hP_fin pre_fin, hcard_inter, hcard_pre,
        hcard_Ω]
      have hq_ne_zero : (q : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hq_ne_top : (q : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
      push_cast
      rw [ENNReal.mul_div_mul_right _ _ hq_ne_zero hq_ne_top, div_eq_mul_inv, div_eq_mul_inv,
        div_eq_mul_inv, ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
          (Or.inl (ENNReal.natCast_ne_top _))]
      ring
    have hPA' : ∀ v : V, P (A' v) = (2 : ℝ≥0∞) / q := fun v ↦ by
      have h := hsplit v Set.univ
      simp only [Set.preimage_univ, Set.inter_univ, MeasureTheory.measure_univ, mul_one] at h
      exact h
    have hD_dep : ProbabilityTheory.IsEventDependencyDigraph D A' P := by
      rw [ProbabilityTheory.isEventDependencyDigraph_iff]
      refine ⟨fun v ↦ (Set.toFinite _).measurableSet, fun v ↦ ?_⟩
      let p₁ : Set (Set Ω) := {A' v}
      let p₂ : Set (Set Ω) := Set.range (Set.preimage (proj v))
      have hp₁ : IsPiSystem p₁ := by rintro _ rfl _ rfl _; rw [Set.inter_self]; rfl
      have hp₂ : IsPiSystem p₂ := by rintro _ ⟨T₁, rfl⟩ _ ⟨T₂, rfl⟩ _; exact ⟨T₁ ∩ T₂, rfl⟩
      have hind_sets : ProbabilityTheory.IndepSets p₁ p₂ P := by
        rw [ProbabilityTheory.IndepSets_iff]
        rintro _ _ rfl ⟨T, rfl⟩
        rw [hsplit v T, hPA' v]
      have hind_gen : ProbabilityTheory.Indep
          (MeasurableSpace.generateFrom p₁) (MeasurableSpace.generateFrom p₂) P :=
        hind_sets.indep' (fun _ _ ↦ (Set.toFinite _).measurableSet)
          (fun _ _ ↦ (Set.toFinite _).measurableSet) hp₁ hp₂
      refine ProbabilityTheory.indep_of_indep_of_le_right hind_gen
        (MeasurableSpace.generateFrom_mono ?_)
      rintro _ ⟨u, ⟨huv, hnadj⟩, rfl⟩
      let extZero (g : {w : V // w ≠ v} → Fin q) : Ω :=
        fun x ↦ if hxv : x = v then ⟨0, hq0⟩ else g ⟨x, hxv⟩
      refine ⟨extZero ⁻¹' (A' u), ?_⟩
      ext ω
      simp only [Set.mem_preimage, A', Set.mem_ofPred_eq]
      have heval_eq : S'.eval (extZero (proj v ω)) u = S'.eval ω u :=
        S'.eval_eq_of_eqOn_neighborSet fun w hadj_uw ↦ by
          have hwv : w ≠ v := fun h ↦ hnadj (G.adj_symm (h ▸ hadj_uw))
          simp [extZero, proj, hwv]
      have hu_eq : extZero (proj v ω) u = ω u := by simp [extZero, proj, huv]
      rw [heval_eq, hu_eq]
    have hp_bound : ∀ v ∈ (Finset.univ : Finset V), P.real (A' v) ≤ 2 / (q : ℝ) := by
      intro v _
      rw [MeasureTheory.measureReal_def, hPA' v, ENNReal.toReal_div, ENNReal.toReal_ofNat,
        ENNReal.toReal_natCast]
    have hdeg_bound : ∀ v ∈ (Finset.univ : Finset V),
        (D.outNeighborFinsetIn Finset.univ v).card ≤ t - 1 := by
      intro v _
      have heq : D.outNeighborFinsetIn Finset.univ v = G.neighborFinset v := by
        ext u
        rw [Digraph.mem_outNeighborFinsetIn, SimpleGraph.mem_neighborFinset]
        exact ⟨fun h ↦ h.2.2, fun hadj ↦ ⟨Finset.mem_univ u, (G.ne_of_adj hadj).symm, hadj⟩⟩
      rw [heq]
      have hcard_n : (G.neighborFinset v).card = (G.neighborSet v).ncard := by
        rw [G.card_neighborFinset_eq_degree, ← G.card_neighborSet_eq_degree,
          ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
      have hlt := hdeg v
      omega
    have hcrit : Real.exp 1 * (2 / (q : ℝ)) * ((t - 1 : ℕ) + 1 : ℝ) ≤ 1 := by
      have ht_cast : ((t - 1 : ℕ) : ℝ) + 1 = (t : ℝ) := by exact_mod_cast Nat.sub_add_cancel ht
      rw [ht_cast]
      have hq_pos_real : (0 : ℝ) < q := Nat.cast_pos.mpr hq0
      calc Real.exp 1 * (2 / (q : ℝ)) * (t : ℝ)
          = (2 * Real.exp 1 * (t : ℝ)) / (q : ℝ) := by ring
        _ ≤ 1 := (div_le_one hq_pos_real).mpr hge
    obtain ⟨ω, hω⟩ :=
      ProbabilityTheory.exists_forall_notMem_of_symmetric_lovasz_local_lemma
        hD_dep hp_bound hdeg_bound hcrit
    obtain ⟨v, i, hvi⟩ := hS ω
    exact hω v (Finset.mem_univ v) (normalizeTwoStrategy_subset_win hq2 S ω v ⟨i, hvi⟩)

/-- Every cycle graph `SimpleGraph.cycleGraph n` satisfies
`twoHatGuessingNumber (SimpleGraph.cycleGraph n) ≤ 16`. -/
theorem twoHatGuessingNumber_cycleGraph_le_sixteen (n : ℕ) :
    twoHatGuessingNumber (SimpleGraph.cycleGraph n) ≤ 16 := by
  match n with
  | 0 => simp
  | 1 =>
    exact (twoHatGuessingNumber_le_two_mul_card (SimpleGraph.cycleGraph 1)).trans (by simp)
  | m + 2 =>
    have hdeg : ∀ v : Fin (m + 2), ((SimpleGraph.cycleGraph (m + 2)).neighborSet v).ncard < 3 := by
      intro v
      rw [SimpleGraph.cycleGraph_neighborSet]
      exact Nat.lt_succ_of_le ((Set.ncard_insert_le _ _).trans (by simp))
    have hlt := twoHatGuessingNumber_lt_two_mul_exp_mul_of_forall_ncard_neighborSet_lt
      (G := SimpleGraph.cycleGraph (m + 2)) (t := 3) (by omega) hdeg
    have hexp := Real.exp_one_lt_d9
    have h3 : ((3 : ℕ) : ℝ) = 3 := by norm_num
    rw [h3] at hlt
    have hlt17 : (twoHatGuessingNumber (SimpleGraph.cycleGraph (m + 2)) : ℝ) < 17 := by linarith
    have hlt17_nat : twoHatGuessingNumber (SimpleGraph.cycleGraph (m + 2)) < 17 := by
      exact_mod_cast hlt17
    omega

/-- Every finite cactus graph `G` satisfies `G.hatGuessingNumber ≤ 16`. -/
theorem hatGuessingNumber_le_sixteen_of_isCactus {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsCactus) : G.hatGuessingNumber ≤ 16 := by
  refine hatGuessingNumber_le_of_forall_isBlock fun B hB ↦ ?_
  rcases (SimpleGraph.isCactus_iff.mp hG).2 B hB with hsub | hedge | hcyc
  · let _ := Fintype.ofFinite B
    have hcard : Fintype.card B ≤ 1 := by
      have : Subsingleton B := (Set.subsingleton_coe B).mpr hsub
      exact Fintype.card_le_one_iff_subsingleton.mpr inferInstance
    calc twoHatGuessingNumber (G.induce B) ≤ 2 * Fintype.card B :=
          twoHatGuessingNumber_le_two_mul_card _
      _ ≤ 2 * 1 := Nat.mul_le_mul_left 2 hcard
      _ ≤ 16 := by omega
  · let _ := Fintype.ofFinite B
    have hcard : Fintype.card B = 2 := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq,
        (SimpleGraph.isEdgeBlock_iff.mp hedge).2]
    calc twoHatGuessingNumber (G.induce B) ≤ 2 * Fintype.card B :=
          twoHatGuessingNumber_le_two_mul_card _
      _ = 4 := by rw [hcard]
      _ ≤ 16 := by omega
  · obtain ⟨_, i, _, ⟨e⟩⟩ := SimpleGraph.isCycleBlock_iff.mp hcyc
    rw [twoHatGuessingNumber_congr e]
    exact twoHatGuessingNumber_cycleGraph_le_sixteen i

/-- Concrete non-degenerate witness on the two-triangle cactus graph
`SimpleGraph.twoTriangleCactus` on `Fin 3 ⊕ Fin 2`: it is connected, has cut-vertex `Sum.inl 0`,
is not `2`-vertex-connected, has `2` blocks, and satisfies `hatGuessingNumber ≤ 16`. -/
theorem twoTriangleCactus_witness :
    SimpleGraph.twoTriangleCactus.Connected ∧
    SimpleGraph.twoTriangleCactus.IsCutVertex (Sum.inl 0) ∧
    ¬ SimpleGraph.twoTriangleCactus.IsVertexConnected 2 ∧
    SimpleGraph.twoTriangleCactus.blockCount = 2 ∧
    SimpleGraph.twoTriangleCactus.hatGuessingNumber ≤ 16 := by
  have hcac := SimpleGraph.isCactus_twoTriangleCactus
  have hcut : SimpleGraph.twoTriangleCactus.IsCutVertex (Sum.inl 0) :=
    (SimpleGraph.isCutVertex_twoTriangleCactus_iff (Sum.inl 0)).mpr rfl
  refine ⟨(SimpleGraph.isCactus_iff.mp hcac).1, hcut, fun h2 ↦ ?_,
    SimpleGraph.blockCount_twoTriangleCactus,
    hatGuessingNumber_le_sixteen_of_isCactus hcac⟩
  exact (SimpleGraph.isVertexConnected_two_iff.mp h2).2.2 (Sum.inl 0) hcut

end Papers.arxiv_2109_13422

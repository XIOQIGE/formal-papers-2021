module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radu Curticapean, Mingji Xia,
   "Parameterizing the Permanent: Hardness for $K_8$-minor-free graphs", arXiv:2108.12879,
   https://arxiv.org/abs/2108.12879. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_12879.Defs
public import Papers.arxiv_2108_12879.WheelPlanarity

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Set.Card
import PaperLib.Combinatorics.StructuralDecomposition.PlanarColoring

/-!
# Simple Ring Blowups, Complications, and Complication-Free Bound (Lemmas 13 & 16)

This module formalizes the outer endpoints of Section 4 of Curticapean and Xia (`per-hadw.tex`):

* **Lemma 13** (`lemma_makeSimple`): for every finite ring blowup `G`, there exists a finite simple
  ring blowup `Q` with `η(G) ≤ η(Q)`.
* **Definition 14** (`HasTypeAComplication`, `HasTypeBComplication`, `IsComplicationFree`,
  `IsTriangulatedSimpleRing`): type-a complications (non-consecutive outer-face chords), type-b
  complications (inner vertices with `≥ 3` outer-face neighbors), and triangulated simple rings.
* **Lemma 16** (`lemma_complicationFree`): for every finite triangulated, complication-free simple
  ring `(Z_hat, B)`, the blowup `Z = blowupGraph Z_hat {v | v ∈ B}` satisfies `η(Z) ≤ 7`.
-/

public section

namespace Papers.arxiv_2108_12879

open SimpleGraph

universe u

/-! ### 1. Basic Hadwiger Bounds and Small Simple Ring Witnesses -/

section BasicHadwiger

/-- Any finite graph on `n` vertices has Hadwiger number at most `n`. -/
theorem hadwigerNum_le_card {V : Type*} [Finite V] (G : SimpleGraph V) :
    hadwiger G ≤ Nat.card V := by
  classical
  have : Fintype V := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card]
  by_contra hlt
  have hge : Fintype.card V + 1 ≤ hadwiger G := by omega
  rw [le_hadwiger_iff] at hge
  obtain ⟨B, hB⟩ := hge
  have hpick : ∀ i : Fin (Fintype.card V + 1), ∃ v : V, v ∈ B i := fun i ↦ hB.nonempty i
  let f : Fin (Fintype.card V + 1) → V := fun i ↦ Classical.choose (hpick i)
  have hfinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    have hi : f i ∈ B i := Classical.choose_spec (hpick i)
    have hj : f j ∈ B j := Classical.choose_spec (hpick j)
    rw [← hij] at hj
    exact Set.disjoint_left.mp (hB.disjoint hne) hi hj
  have := Fintype.card_le_of_injective f hfinj
  rw [Fintype.card_fin] at this
  omega

/-- Cardinality of `BlowupVert {v | v ∈ B}` for a `Nodup` list `B : List V`: equals
`|V \ B| + 2 * B.length`. -/
theorem natCard_blowupVert {V : Type*} [Finite V] (B : List V) (hnd : B.Nodup) :
    Nat.card (BlowupVert {v : V | v ∈ B}) = Nat.card {v : V // v ∉ B} + 2 * B.length := by
  classical
  have : Fintype V := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have hB : Fintype.card {v : V // v ∈ ({w : V | w ∈ B} : Set V)} = B.length := by
    have heq : (Finset.univ.filter (fun v : V ↦ v ∈ ({w : V | w ∈ B} : Set V))) = B.toFinset := by
      ext v; simp
    rw [Fintype.card_subtype, heq, List.toFinset_card_of_nodup hnd]
  have hB' : Fintype.card {v : V // v ∈ B} = B.length := by
    have heq : (Finset.univ.filter (fun v : V ↦ v ∈ B)) = B.toFinset := by
      ext v; simp
    rw [Fintype.card_subtype, heq, List.toFinset_card_of_nodup hnd]
  have hcompl : Fintype.card V = Fintype.card {v : V // v ∉ B} + Fintype.card {v : V // v ∈ B} := by
    have := Fintype.card_subtype_compl (fun v : V ↦ v ∈ B)
    have hle : Fintype.card {v : V // v ∈ B} ≤ Fintype.card V := Fintype.card_subtype_le _
    omega
  rw [Fintype.card_sum, hB]
  omega

/-- Every graph on at most `4` vertices is Wagner-planar (no `K_5` or `K_{3,3}` minor). -/
theorem isWagnerPlanar_of_natCard_le_four {V : Type*} [Finite V] (G : SimpleGraph V)
    (hcard : Nat.card V ≤ 4) : G.IsWagnerPlanar := by
  rw [isWagnerPlanar_iff]
  constructor
  · intro h5
    have hle : 5 ≤ hadwiger G := by
      rw [le_hadwiger_iff]; exact h5
    have := hadwigerNum_le_card G
    omega
  · intro h33
    classical
    have : Fintype V := Fintype.ofFinite V
    obtain ⟨B, hB⟩ := h33
    let f : Fin 3 ⊕ Fin 3 → V := fun i ↦ Classical.choose (hB.nonempty i)
    have hfinj : Function.Injective f := fun i j hij ↦ by
      by_contra hne
      have hi : f i ∈ B i := Classical.choose_spec (hB.nonempty i)
      have hj : f j ∈ B j := Classical.choose_spec (hB.nonempty j)
      rw [← hij] at hj
      exact Set.disjoint_left.mp (hB.disjoint hne) hi hj
    have := Fintype.card_le_of_injective f hfinj
    rw [Fintype.card_sum, Fintype.card_fin, ← Nat.card_eq_fintype_card] at this
    omega

/-- Concrete simple ring blowup on `4` vertices isomorphic to `K_4`, witnessing `η ≥ 4` (base case
`t ≤ 4` of Lemma 13). -/
private theorem exists_simpleRingBlowup_K4 :
    ∃ (W : Type u) (_ : Finite W) (Q : SimpleGraph W),
      IsSimpleRingBlowup Q ∧ 4 ≤ hadwiger Q := by
  let W₀ := ULift.{u} (Fin 2)
  let Q_hat : SimpleGraph W₀ := ⊤
  let B : List W₀ := [ULift.up 0, ULift.up 1]
  have hnd : B.Nodup := by
    simp only [B, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
      not_false_eq_true, and_true]
    intro h; cases h
  have hcardW : Nat.card (Option W₀) ≤ 4 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_ulift, Fintype.card_fin]
    omega
  have hplane : IsOuterPlaneGraph Q_hat B :=
    (isOuterPlaneGraph_iff_wagner _ _).mpr ⟨hnd, isWagnerPlanar_of_natCard_le_four _ hcardW⟩
  have hemp : {v : W₀ | v ∉ B} = ∅ := by
    ext ⟨v⟩
    fin_cases v <;> simp [B]
  have hsr : IsSimpleRing Q_hat B := by
    refine ⟨hplane, ?_, ?_⟩
    · rw [hemp]; exact Set.pairwise_empty _
    · have : IsEmpty {v : W₀ // v ∉ B} := ⟨fun ⟨⟨v⟩, hv⟩ ↦ by fin_cases v <;> simp [B] at hv⟩
      have : Fintype {v : W₀ // v ∉ B} := Fintype.ofIsEmpty
      rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero]
      omega
  let Q := blowupGraph Q_hat {w | w ∈ B}
  have hQ_sr : IsSimpleRingBlowup Q := ⟨W₀, inferInstance, Q_hat, B, hsr, ⟨Copy.id Q⟩⟩
  -- `Q` is complete on `4` vertices (`BlowupVert {w | w ∈ B}` has card 4, every distinct pair adj).
  have hQ_top : Q = ⊤ := by
    ext x y
    simp only [Q, blowupGraph_adj, top_adj]
    constructor
    · exact And.left
    · intro hne
      refine ⟨hne, ?_⟩
      by_cases hp : blowupProj x = blowupProj y
      · exact Or.inl hp
      · exact Or.inr hp
  have hcardQ : Nat.card (BlowupVert {w : W₀ | w ∈ B}) = 4 := by
    rw [natCard_blowupVert B hnd]
    have : IsEmpty {v : W₀ // v ∉ B} := ⟨fun ⟨⟨v⟩, hv⟩ ↦ by fin_cases v <;> simp [B] at hv⟩
    have : Fintype {v : W₀ // v ∉ B} := Fintype.ofIsEmpty
    rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero]
    simp [B]
  have hK4 : IsMinor (completeGraph (Fin 4)) Q := by
    classical
    have : Fintype (BlowupVert {w : W₀ | w ∈ B}) := Fintype.ofFinite _
    have hfc : Fintype.card (BlowupVert {w : W₀ | w ∈ B}) = 4 := by
      rwa [← Nat.card_eq_fintype_card]
    let e : Fin 4 ≃ BlowupVert {w : W₀ | w ∈ B} := (Fintype.equivFinOfCardEq hfc).symm
    have hcopy : (completeGraph (Fin 4)).Copy Q :=
      ⟨⟨e, fun {a b} hab ↦ by rw [hQ_top]; exact e.injective.ne hab⟩, e.injective⟩
    exact hcopy.isMinor
  have hhadw : 4 ≤ hadwiger Q := by
    rw [le_hadwiger_iff]; exact hK4
  exact ⟨BlowupVert {w | w ∈ B}, inferInstance, Q, hQ_sr, hhadw⟩

end BasicHadwiger

/-! ### 2. Lemma 13 (`lem: make-simple`) -/

section LemmaThirteen

/-- Projection of a connected set in `blowupGraph G_hat O` is connected in `G_hat`. -/
private lemma blowupProj_image_connected {W : Type*} {G_hat : SimpleGraph W} {O : Set W}
    {S : Set (BlowupVert O)} (hconn : ((blowupGraph G_hat O).induce S).Connected) :
    (G_hat.induce (blowupProj '' S)).Connected := by
  have hne : Nonempty (blowupProj '' S) := by
    obtain ⟨⟨x, hx⟩⟩ := hconn.nonempty
    exact ⟨⟨blowupProj x, x, hx, rfl⟩⟩
  have hwalk : ∀ {a b : S}, ((blowupGraph G_hat O).induce S).Walk a b →
      (G_hat.induce (blowupProj '' S)).Reachable
        ⟨blowupProj a.1, a.1, a.2, rfl⟩ ⟨blowupProj b.1, b.1, b.2, rfl⟩ := by
    intro a b p
    induction p with
    | nil => exact Reachable.refl _
    | @cons u v w huv _ ih =>
      have hstep : (G_hat.induce (blowupProj '' S)).Reachable
          ⟨blowupProj u.1, u.1, u.2, rfl⟩ ⟨blowupProj v.1, v.1, v.2, rfl⟩ := by
        rcases huv.2 with heq | hadj
        · have : (⟨blowupProj u.1, u.1, u.2, rfl⟩ : blowupProj '' S) =
              ⟨blowupProj v.1, v.1, v.2, rfl⟩ := Subtype.ext heq
          rw [this]
        · exact SimpleGraph.Adj.reachable hadj
      exact hstep.trans ih
  refine ⟨fun ⟨u, x, hx, hxu⟩ ⟨v, y, hy, hyv⟩ ↦ ?_⟩
  subst hxu; subst hyv
  obtain ⟨p⟩ := hconn.preconnected ⟨x, hx⟩ ⟨y, hy⟩
  exact hwalk p

/-- **Lemma 13** (`lem: make-simple` in `per-hadw.tex`): for every finite ring blowup `G`, there
exists a finite simple ring blowup `Q` with `η(G) ≤ η(Q)`. -/
theorem lemma_makeSimple {V : Type u} [Finite V] (G : SimpleGraph V) (hG : IsRingBlowup G) :
    ∃ (W : Type u) (_ : Finite W) (Q : SimpleGraph W),
      IsSimpleRingBlowup Q ∧ hadwiger G ≤ hadwiger Q := by
  classical
  set t := hadwiger G
  by_cases ht4 : t ≤ 4
  · obtain ⟨W, hfin, Q, hsr, h4⟩ := exists_simpleRingBlowup_K4.{u}
    exact ⟨W, hfin, Q, hsr, ht4.trans h4⟩
  · have ht5 : 5 ≤ t := by omega
    obtain ⟨W₀, hfin₀, G_hat, B, hplane, ⟨f⟩⟩ := hG
    have : Fintype W₀ := Fintype.ofFinite W₀
    set O : Set W₀ := {w | w ∈ B}
    have hKt_G : IsMinor (completeGraph (Fin t)) G := by
      rw [← le_hadwiger_iff]
    have hKt_bl : IsMinor (completeGraph (Fin t)) (blowupGraph G_hat O) :=
      hKt_G.trans f.isMinor
    obtain ⟨S, hS⟩ := hKt_bl
    -- Partition branch indices `Fin t` into interior-only (`IntIdx`) and blowup-containing.
    let IntIdx : Set (Fin t) := {i : Fin t | ∀ x ∈ S i, ¬ IsBlowupVert x}
    -- Step 1: At most 3 branch sets are interior-only (else 4 interior-only + 1 other give a
    -- `K_5`-minor in `wheelExtend G_hat B`, contradicting planarity).
    have hInt_le3 : Fintype.card IntIdx ≤ 3 := by
      by_contra hgt
      have hge4 : 4 ≤ Fintype.card IntIdx := by omega
      -- Pick 4 distinct indices in `IntIdx` via `Fintype.equivFin`.
      let eInt := (Fintype.equivFin IntIdx).symm
      let idx4 : Fin 4 → Fin t := fun a ↦ (eInt ⟨a.1, by omega⟩).1
      have hidx4_mem : ∀ a : Fin 4, idx4 a ∈ IntIdx := fun a ↦ (eInt ⟨a.1, by omega⟩).2
      have hidx4_inj : Function.Injective idx4 := fun a b h ↦ by
        have h1 : eInt ⟨a.1, by omega⟩ = eInt ⟨b.1, by omega⟩ := Subtype.ext h
        have h2 := eInt.injective h1
        exact Fin.ext (by simpa using congrArg Fin.val h2)
      -- Pick a 5th index `i4 : Fin t` outside `Set.range idx4` (since `t ≥ 5`).
      have hex5 : ∃ i4 : Fin t, ∀ a : Fin 4, idx4 a ≠ i4 := by
        by_contra hall
        push Not at hall
        have hsurj : Function.Surjective idx4 := hall
        have := Fintype.card_le_of_surjective idx4 hsurj
        rw [Fintype.card_fin, Fintype.card_fin] at this
        omega
      obtain ⟨i4, hi4⟩ := hex5
      let idx5 : Fin 5 → Fin t := fun a ↦
        if h : a.1 < 4 then idx4 ⟨a.1, h⟩ else i4
      have hidx5_inj : Function.Injective idx5 := by
        intro a b hab
        dsimp only [idx5] at hab
        split_ifs at hab with ha hb hb
        · exact Fin.ext (by simpa using congrArg Fin.val (hidx4_inj hab))
        · exact (hi4 ⟨a.1, ha⟩ hab).elim
        · exact (hi4 ⟨b.1, hb⟩ hab.symm).elim
        · exact Fin.ext (by omega)
      -- Define a `K_5`-minor model in `wheelExtend G_hat B` via `some '' (blowupProj '' S (idx5
      -- a))`.
      let M5 : Fin 5 → Set (Option W₀) := fun a ↦ some '' (blowupProj '' S (idx5 a))
      have hM5 : IsMinorModel (completeGraph (Fin 5)) (wheelExtend G_hat B) M5 := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro a
          obtain ⟨x, hx⟩ := hS.nonempty (idx5 a)
          exact ⟨some (blowupProj x), blowupProj x, ⟨x, hx, rfl⟩, rfl⟩
        · intro a
          have hconnG := blowupProj_image_connected (hS.connected (idx5 a))
          have hne : Nonempty (M5 a) := by
            obtain ⟨x, hx⟩ := hS.nonempty (idx5 a)
            exact ⟨⟨some (blowupProj x), blowupProj x, ⟨x, hx, rfl⟩, rfl⟩⟩
          have hwalk5 : ∀ {u v : blowupProj '' S (idx5 a)},
              (G_hat.induce (blowupProj '' S (idx5 a))).Walk u v →
              ((wheelExtend G_hat B).induce (M5 a)).Reachable
                ⟨some u.1, u.1, u.2, rfl⟩ ⟨some v.1, v.1, v.2, rfl⟩ := by
            intro u v p
            induction p with
            | nil => exact Reachable.refl _
            | @cons x y z hxy _ ih =>
              have hstep : ((wheelExtend G_hat B).induce (M5 a)).Adj
                  ⟨some x.1, x.1, x.2, rfl⟩ ⟨some y.1, y.1, y.2, rfl⟩ :=
                ⟨G_hat.ne_of_adj hxy, Or.inl hxy⟩
              exact hstep.reachable.trans ih
          refine ⟨fun ⟨_, u, hu, rfl⟩ ⟨_, v, hv, rfl⟩ ↦ ?_⟩
          obtain ⟨p⟩ := hconnG.preconnected ⟨u, hu⟩ ⟨v, hv⟩
          exact hwalk5 p
        · intro a b hab
          rw [Set.disjoint_left]
          rintro _ ⟨w, ⟨x, hx, rfl⟩, rfl⟩ ⟨w', ⟨y, hy, hw'⟩, hopt⟩
          have hweq : blowupProj x = blowupProj y := (Option.some.inj hopt).symm.trans hw'.symm
          -- At least one of `a, b` is `< 4`, so its vertex is non-blowup, forcing `x = y`!
          have hxy : x = y := by
            by_cases ha : a.1 < 4
            · have hnb : blowupProj x ∉ O := hidx4_mem ⟨a.1, ha⟩ x (by simpa [idx5, ha] using hx)
              exact blowupProj_injective_of_notMem hnb hweq
            · have hb : b.1 < 4 := by
                by_contra hnb'; exact hab (Fin.ext (by omega))
              have hnb : blowupProj y ∉ O := hidx4_mem ⟨b.1, hb⟩ y (by simpa [idx5, hb] using hy)
              exact (blowupProj_injective_of_notMem hnb hweq.symm).symm
          subst hxy
          exact Set.disjoint_left.mp (hS.disjoint (hidx5_inj.ne hab)) hx hy
        · intro a b hab
          obtain ⟨x, hx, y, hy, hxy⟩ := hS.2.2.2 (hidx5_inj.ne hab)
          refine ⟨some (blowupProj x), ⟨blowupProj x, ⟨x, hx, rfl⟩, rfl⟩,
                  some (blowupProj y), ⟨blowupProj y, ⟨y, hy, rfl⟩, rfl⟩, ?_⟩
          rcases hxy.2 with heq | hadj
          · exfalso
            have hxy_eq : x = y := by
              by_cases ha : a.1 < 4
              · exact blowupProj_injective_of_notMem
                  (hidx4_mem ⟨a.1, ha⟩ x (by simpa [idx5, ha] using hx)) heq
              · have hb : b.1 < 4 := by
                  by_contra hnb'; exact hab (Fin.ext (by omega))
                exact (blowupProj_injective_of_notMem
                  (hidx4_mem ⟨b.1, hb⟩ y (by simpa [idx5, hb] using hy)) heq.symm).symm
            exact hxy.1 hxy_eq
          · exact ⟨G_hat.ne_of_adj hadj, Or.inl hadj⟩
      have hW := (isOuterPlaneGraph_iff_wagner _ _).mp hplane |>.2
      exact hW.1 ⟨M5, hM5⟩
    -- Step 2: For every non-interior branch set `S i` (`i ∉ IntIdx`), partition its interior
    -- vertices into connected components of `(blowupGraph G_hat O).induce {x ∈ S i | ¬ IsBlowupVert
    -- x}`
    -- and assign each component `C` to a blowup vertex `z ∈ S i` adjacent to `C`!
    -- Even simpler: for each `i ∉ IntIdx` and each interior vertex `x ∈ S i` (`¬ IsBlowupVert x`),
    -- assign `x` by its connected component in `S_int i := {y ∈ S i | ¬ IsBlowupVert y}`!
    let S_int (i : Fin t) : Set (BlowupVert O) := {x | x ∈ S i ∧ ¬ IsBlowupVert x}
    -- For every `i ∉ IntIdx` and every connected component `c` of `(blowupGraph G_hat O).induce
    -- (S_int i)`,
    -- there exists a blowup vertex `z ∈ S i` (`IsBlowupVert z`) adjacent in `blowupGraph G_hat O`
    -- to some vertex in `c`.
    have hcomp_nbr : ∀ (i : Fin t) (_hi : i ∉ IntIdx)
        (c : ((blowupGraph G_hat O).induce (S_int i)).ConnectedComponent),
        ∃ (z : BlowupVert O), z ∈ S i ∧ IsBlowupVert z ∧
          ∃ x : S_int i, ((blowupGraph G_hat O).induce (S_int i)).connectedComponentMk x = c ∧
            (blowupGraph G_hat O).Adj x.1 z := by
      intro i hi c
      -- Since `i ∉ IntIdx`, there is some blowup vertex `z₀ ∈ S i`.
      have hex_bl : ∃ z₀ ∈ S i, IsBlowupVert z₀ := by
        by_contra hall; push Not at hall; exact hi hall
      obtain ⟨z₀, hz₀_S, hz₀_bl⟩ := hex_bl
      obtain ⟨x₀, hx₀c⟩ := c.exists_rep
      -- Take a walk in `(blowupGraph G_hat O).induce (S i)` from `x₀` to `z₀`.
      obtain ⟨p⟩ := (hS.connected i).preconnected ⟨x₀.1, x₀.2.1⟩ ⟨z₀, hz₀_S⟩
      -- Walk along `p` to find the first step exiting `S_int i`!
      have hfirst : ∀ {a b : S i} (q : ((blowupGraph G_hat O).induce (S i)).Walk a b)
          (ha : ¬ IsBlowupVert a.1), IsBlowupVert b.1 →
          ∃ (x : S_int i) (z : BlowupVert O), z ∈ S i ∧ IsBlowupVert z ∧
            ((blowupGraph G_hat O).induce (S_int i)).Reachable ⟨a.1, a.2, ha⟩ x ∧
            (blowupGraph G_hat O).Adj x.1 z := by
        intro a b q
        induction q with
        | nil => intro ha hb; exact (ha hb).elim
        | @cons a₁ a₂ b' h12 q' ih =>
          intro ha₁ hb'
          by_cases ha₂ : IsBlowupVert a₂.1
          · exact ⟨⟨a₁.1, a₁.2, ha₁⟩, a₂.1, a₂.2, ha₂, Reachable.refl _, h12⟩
          · obtain ⟨x, z, hzS, hzbl, hreach, hadj⟩ := ih ha₂ hb'
            have hstep : ((blowupGraph G_hat O).induce (S_int i)).Adj
                ⟨a₁.1, a₁.2, ha₁⟩ ⟨a₂.1, a₂.2, ha₂⟩ := h12
            exact ⟨x, z, hzS, hzbl, hstep.reachable.trans hreach, hadj⟩
      obtain ⟨x, z, hzS, hzbl, hreach, hadj⟩ := hfirst p x₀.2.2 hz₀_bl
      refine ⟨z, hzS, hzbl, x, ?_, hadj⟩
      rw [← hx₀c]
      exact (ConnectedComponent.eq.mpr hreach).symm
    -- Choose one anchor blowup vertex `anchor i hi c ∈ S i` for each interior component.
    let anchor (i : Fin t) (hi : i ∉ IntIdx)
        (c : ((blowupGraph G_hat O).induce (S_int i)).ConnectedComponent) : BlowupVert O :=
      Classical.choose (hcomp_nbr i hi c)
    have hanchor_spec : ∀ (i : Fin t) (hi : i ∉ IntIdx)
        (c : ((blowupGraph G_hat O).induce (S_int i)).ConnectedComponent),
        anchor i hi c ∈ S i ∧ IsBlowupVert (anchor i hi c) ∧
          ∃ x : S_int i,
            ((blowupGraph G_hat O).induce (S_int i)).connectedComponentMk x = c ∧
            (blowupGraph G_hat O).Adj x.1 (anchor i hi c) :=
      fun i hi c ↦ Classical.choose_spec (hcomp_nbr i hi c)
    -- Define the vertex type `U := ULift.{u} (IntIdx ⊕ Fin B.length)` of the simple ring `Q_hat`.
    let U := ULift.{u} (IntIdx ⊕ Fin B.length)
    let B' : List U := List.ofFn fun j : Fin B.length ↦ ULift.up (Sum.inr j)
    -- Define the minor model `Φ : U → Set W₀` in `G_hat`!
    let Φ : U → Set W₀ := fun u ↦ match u.down with
      | .inl i => blowupProj '' S i.1
      | .inr j =>
          {B[j]} ∪ {w : W₀ | ∃ (i : Fin t) (hi : i ∉ IntIdx) (x : S_int i),
            blowupProj x.1 = w ∧
            blowupProj (anchor i hi
              (((blowupGraph G_hat O).induce (S_int i)).connectedComponentMk x)) = B[j]}
    -- Define `Q_hat : SimpleGraph U` by adjacency between `Φ`-branch sets in `G_hat`.
    let Q_hat : SimpleGraph U :=
      { Adj := fun u v ↦ u ≠ v ∧ ∃ a ∈ Φ u, ∃ b ∈ Φ v, G_hat.Adj a b
        symm := ⟨fun _ _ ⟨hne, a, ha, b, hb, hab⟩ ↦ ⟨hne.symm, b, hb, a, ha, hab.symm⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
    -- Prove `IsMinorModel Q_hat G_hat Φ`!
    have hΦ_model : IsMinorModel Q_hat G_hat Φ := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · -- Nonempty
        rintro ⟨i | j⟩
        · obtain ⟨x, hx⟩ := hS.nonempty i.1
          exact ⟨blowupProj x, x, hx, rfl⟩
        · exact ⟨B[j], Or.inl rfl⟩
      · -- Connected
        rintro ⟨i | j⟩
        · exact blowupProj_image_connected (hS.connected i.1)
        · -- Every vertex in `Φ (ULift.up (Sum.inr j))` reaches `B[j]` inside that set!
          have hbj_mem : B[j] ∈ Φ (ULift.up (Sum.inr j)) := Or.inl rfl
          have hreach_bj : ∀ v : Φ (ULift.up (Sum.inr j)),
              (G_hat.induce (Φ (ULift.up (Sum.inr j)))).Reachable v ⟨B[j], hbj_mem⟩ := by
            rintro ⟨w, hw⟩
            rcases hw with rfl | ⟨i, hi, x, rfl, hanc⟩
            · exact Reachable.refl _
            · set c := ((blowupGraph G_hat O).induce (S_int i)).connectedComponentMk x
              obtain ⟨_, _, x', hx'c, hadj'⟩ := hanchor_spec i hi c
              have hreach_x : ((blowupGraph G_hat O).induce (S_int i)).Reachable x x' :=
                ConnectedComponent.eq.mp hx'c.symm
              obtain ⟨q⟩ := hreach_x
              have hwalk_in : ∀ {a b : S_int i}
                  (q : ((blowupGraph G_hat O).induce (S_int i)).Walk a b)
                  (hac : ((blowupGraph G_hat O).induce (S_int i)).connectedComponentMk a = c),
                  (G_hat.induce (Φ (ULift.up (Sum.inr j)))).Reachable
                    ⟨blowupProj a.1, Or.inr ⟨i, hi, a, rfl, by
                      change blowupProj (anchor i hi
                        (((blowupGraph G_hat O).induce (S_int i)).connectedComponentMk a)) = B[j]
                      rwa [hac]⟩⟩
                    ⟨blowupProj b.1, Or.inr ⟨i, hi, b, rfl, by
                      have hbc : ((blowupGraph G_hat O).induce (S_int i)).connectedComponentMk b =
                        c :=
                        (ConnectedComponent.eq.mpr ⟨q⟩).symm.trans hac
                      change blowupProj (anchor i hi
                        (((blowupGraph G_hat O).induce (S_int i)).connectedComponentMk b)) = B[j]
                      rwa [hbc]⟩⟩ := by
                intro a b q
                induction q with
                | nil => intro _; exact Reachable.refl _
                | @cons a₁ a₂ b' h12 q' ih =>
                  intro ha₁c
                  have ha₂c : ((blowupGraph G_hat O).induce (S_int i)).connectedComponentMk a₂ =
                    c :=
                    (ConnectedComponent.eq.mpr h12.reachable).symm.trans ha₁c
                  have hstep : (G_hat.induce (Φ (ULift.up (Sum.inr j)))).Reachable
                      ⟨blowupProj a₁.1, Or.inr ⟨i, hi, a₁, rfl, by rwa [ha₁c]⟩⟩
                      ⟨blowupProj a₂.1, Or.inr ⟨i, hi, a₂, rfl, by rwa [ha₂c]⟩⟩ := by
                    rcases h12.2 with heq | hadj
                    · have hsubeq : (⟨blowupProj a₁.1,
                          Or.inr ⟨i, hi, a₁, rfl, by rwa [ha₁c]⟩⟩ : Φ (ULift.up (Sum.inr j))) =
                          ⟨blowupProj a₂.1, Or.inr ⟨i, hi, a₂, rfl, by rwa [ha₂c]⟩⟩ :=
                        Subtype.ext heq
                      rw [hsubeq]
                    · exact SimpleGraph.Adj.reachable hadj
                  exact hstep.trans (ih ha₂c)
              have h1 := hwalk_in q rfl
              have hlast : G_hat.Adj (blowupProj x'.1) B[j] := by
                rcases hadj'.2 with heq | hadj
                · exfalso
                  have hnb : blowupProj x'.1 ∉ B := x'.2.2
                  exact hnb (heq ▸ (hanchor_spec i hi c).2.1)
                · rwa [← hanc]
              exact h1.trans (SimpleGraph.Adj.reachable hlast)
          have : Nonempty (Φ (ULift.up (Sum.inr j))) := ⟨⟨B[j], hbj_mem⟩⟩
          exact ⟨fun u v ↦ (hreach_bj u).trans (hreach_bj v).symm⟩
      · -- Pairwise disjoint
        rintro ⟨a⟩ ⟨b⟩ hab
        rw [Set.disjoint_left]
        intro w hwa hwb
        rcases a with i₁ | j₁ <;> rcases b with i₂ | j₂
        · rcases hwa with ⟨x, hx, rfl⟩
          rcases hwb with ⟨y, hy, hyeq⟩
          have hxy : x = y := blowupProj_injective_of_notMem (i₁.2 x hx) hyeq.symm
          subst hxy
          have hi : i₁.1 ≠ i₂.1 :=
            fun h ↦ hab (congrArg ULift.up (congrArg Sum.inl (Subtype.ext h)))
          exact Set.disjoint_left.mp (hS.disjoint hi) hx hy
        · rcases hwa with ⟨x, hx, rfl⟩
          rcases hwb with hbj | ⟨i₂, hi₂, y, hyw, _⟩
          · have hnb : blowupProj x ∉ B := i₁.2 x hx
            exact hnb ((Set.mem_singleton_iff.mp hbj) ▸ List.getElem_mem j₂.2)
          · have hxy : x = y.1 := blowupProj_injective_of_notMem (i₁.2 x hx) hyw.symm
            have hne : i₁.1 ≠ i₂ := fun h ↦ hi₂ (h ▸ i₁.2)
            exact Set.disjoint_left.mp (hS.disjoint hne) hx (hxy ▸ y.2.1)
        · rcases hwb with ⟨x, hx, rfl⟩
          rcases hwa with hbj | ⟨i₁, hi₁, y, hyw, _⟩
          · have hnb : blowupProj x ∉ B := i₂.2 x hx
            exact hnb ((Set.mem_singleton_iff.mp hbj) ▸ List.getElem_mem j₁.2)
          · have hxy : x = y.1 := blowupProj_injective_of_notMem (i₂.2 x hx) hyw.symm
            have hne : i₂.1 ≠ i₁ := fun h ↦ hi₁ (h ▸ i₂.2)
            exact Set.disjoint_left.mp (hS.disjoint hne) hx (hxy ▸ y.2.1)
        · have hjne : j₁ ≠ j₂ := fun h ↦ hab (congrArg ULift.up (congrArg Sum.inr h))
          rcases hwa with h1 | ⟨i₁, hi₁, x₁, hx₁, ha₁⟩ <;> rcases hwb with h2 | ⟨i₂, hi₂, x₂, hx₂,
            ha₂⟩
          · have hBeq : B[j₁] = B[j₂] := h1.symm.trans h2
            exact hjne (Fin.ext ((List.Nodup.getElem_inj_iff hplane.1).mp hBeq))
          · have hnb : blowupProj x₂.1 ∉ B := x₂.2.2
            exact hnb (hx₂ ▸ h1 ▸ List.getElem_mem j₁.2)
          · have hnb : blowupProj x₁.1 ∉ B := x₁.2.2
            exact hnb (hx₁ ▸ h2 ▸ List.getElem_mem j₂.2)
          · have hx_eq : x₁.1 = x₂.1 :=
              blowupProj_injective_of_notMem x₁.2.2 (hx₁.trans hx₂.symm)
            have hi_eq : i₁ = i₂ := by
              by_contra hne
              exact Set.disjoint_left.mp (hS.disjoint hne) x₁.2.1 (hx_eq ▸ x₂.2.1)
            subst hi_eq
            have hx_sub : x₁ = x₂ := Subtype.ext hx_eq
            subst hx_sub
            have hBeq : B[j₁] = B[j₂] := ha₁.symm.trans ha₂
            exact hjne (Fin.ext ((List.Nodup.getElem_inj_iff hplane.1).mp hBeq))
      · -- Adjacency
        intro u v huv
        exact huv.2
    -- Prove `IsOuterPlaneGraph Q_hat B'` using `IsOuterPlaneGraph.of_boundary_minor`!
    have hnd' : B'.Nodup := by
      rw [List.nodup_ofFn]
      intro a b h
      injection h with h'
      exact Sum.inr.inj h'
    have hB'_len : B'.length = B.length := List.length_ofFn
    let emb : Fin B'.length → Fin B.length := Fin.cast hB'_len
    have hemb : StrictMono emb := fun a b hab ↦ hab
    have hQ_plane : IsOuterPlaneGraph Q_hat B' := by
      refine hplane.of_boundary_minor hnd' Φ hΦ_model emb hemb ?_ ?_
      · intro i
        have hBi : B'[i] = ULift.up (Sum.inr (emb i)) := by
          simp [B', emb, Fin.cast]
        rw [hBi]
        exact Or.inl rfl
      · rintro ⟨i | j'⟩ j hmem
        · exfalso
          rcases hmem with ⟨x, hx, hxe⟩
          have hnb : blowupProj x ∉ B := i.2 x hx
          exact hnb (hxe ▸ List.getElem_mem j.2)
        · rcases hmem with hBeq | ⟨_, _, x, hxe, _⟩
          · have hj : j' = j := Fin.ext ((List.Nodup.getElem_inj_iff hplane.1).mp hBeq.symm)
            subst hj
            refine ⟨Fin.cast hB'_len.symm j', by simp [emb], ?_⟩
            simp [B', Fin.cast]
          · exfalso
            have hnb : blowupProj x.1 ∉ B := x.2.2
            exact hnb (hxe ▸ List.getElem_mem j.2)
    -- Prove `IsSimpleRing Q_hat B'`: inner set is `ULift.up (.inl i)` (`|IntIdx| ≤ 3`), a clique!
    have hnotMemB' : ∀ u : U, u ∉ B' ↔ ∃ i : IntIdx, u = ULift.up (.inl i) := by
      rintro ⟨i | j⟩
      · constructor
        · intro _; exact ⟨i, rfl⟩
        · intro _ hmem
          simp only [B', List.mem_ofFn] at hmem
          obtain ⟨x, hx⟩ := hmem
          cases hx
      · constructor
        · intro hnot
          exfalso
          exact hnot (by simp [B'])
        · rintro ⟨i, h⟩; cases h
    have hQ_sr : IsSimpleRing Q_hat B' := by
      refine ⟨hQ_plane, ?_, ?_⟩
      · -- Inner vertices form a clique in `Q_hat`.
        intro u hu v hv huv
        obtain ⟨i₁, rfl⟩ := (hnotMemB' u).mp hu
        obtain ⟨i₂, rfl⟩ := (hnotMemB' v).mp hv
        have hi : i₁.1 ≠ i₂.1 := fun h ↦ huv (congrArg ULift.up (congrArg Sum.inl (Subtype.ext h)))
        obtain ⟨x, hx, y, hy, hxy⟩ := hS.2.2.2 hi
        refine ⟨huv, blowupProj x, ⟨x, hx, rfl⟩, blowupProj y, ⟨y, hy, rfl⟩, ?_⟩
        rcases hxy.2 with heq | hadj
        · exfalso; exact hxy.1 (blowupProj_injective_of_notMem (i₁.2 x hx) heq)
        · exact hadj
      · -- Cardinality of inner vertices `≤ 3`.
        let eIn : {u : U // u ∉ B'} ≃ IntIdx :=
          { toFun := fun ⟨u, hu⟩ ↦ match u with
              | ⟨.inl i⟩ => i
              | ⟨.inr j⟩ => False.elim (((hnotMemB' _).mp hu).elim fun _ h ↦ by cases h)
            invFun := fun i ↦ ⟨ULift.up (.inl i), (hnotMemB' _).mpr ⟨i, rfl⟩⟩
            left_inv := by
              rintro ⟨⟨i | j⟩, hu⟩
              · rfl
              · exact False.elim (((hnotMemB' _).mp hu).elim fun _ h ↦ by cases h)
            right_inv := fun _ ↦ rfl }
        rw [Nat.card_congr eIn, Nat.card_eq_fintype_card]
        exact hInt_le3
    -- Step 3: Lift the `K_t` minor model `S` into `Q := blowupGraph Q_hat {u | u ∈ B'}`!
    let Q := blowupGraph Q_hat {u | u ∈ B'}
    -- Helper: map any blowup vertex `x : BlowupVert O` (with `IsBlowupVert x`) to a blowup vertex
    -- of `Q`.
    have hidxB : ∀ w : W₀, w ∈ B → ∃ j : Fin B.length, B[j] = w := fun w hw ↦ by
      obtain ⟨j, hj, hEq⟩ := List.getElem_of_mem hw
      exact ⟨⟨j, hj⟩, hEq⟩
    let toQVert (x : BlowupVert O) (hx : IsBlowupVert x) : BlowupVert {u : U | u ∈ B'} :=
      let j : Fin B.length := Classical.choose (hidxB (blowupProj x) hx)
      match x with
      | .inl _ => .inl (ULift.up (.inr j))
      | .inr _ => .inr ⟨ULift.up (.inr j), by simp [B']⟩
    have htoQVert_proj : ∀ x hx,
        ∃ j : Fin B.length, B[j] = blowupProj x ∧
          blowupProj (toQVert x hx) = ULift.up (.inr j) := fun x hx ↦ by
      let j : Fin B.length := Classical.choose (hidxB (blowupProj x) hx)
      refine ⟨j, Classical.choose_spec (hidxB (blowupProj x) hx), ?_⟩
      cases x <;> rfl
    have htoQVert_inj : ∀ x hx y hy, toQVert x hx = toQVert y hy → x = y := by
      intro x hx y hy heq
      obtain ⟨jx, hBx, hpx⟩ := htoQVert_proj x hx
      obtain ⟨jy, hBy, hpy⟩ := htoQVert_proj y hy
      have hj : jx = jy := by
        have h := hpx.symm.trans ((congrArg blowupProj heq).trans hpy)
        injection h with h'
        exact Sum.inr.inj h'
      have hproj_eq : blowupProj x = blowupProj y := hBx.symm.trans (hj ▸ hBy)
      cases x with
      | inl a =>
        cases y with
        | inl b => exact congrArg Sum.inl hproj_eq
        | inr b => simp [toQVert] at heq
      | inr a =>
        cases y with
        | inl b => simp [toQVert] at heq
        | inr b => exact congrArg Sum.inr (Subtype.ext hproj_eq)
    -- Map EVERY vertex `x ∈ S i` to a representative vertex `rep i x` in `BlowupVert {u | u ∈ B'}`:
    -- * if `i ∈ IntIdx`: `.inl (ULift.up (.inl ⟨i, hi⟩))`
    -- * if `i ∉ IntIdx` and `IsBlowupVert x`: `toQVert x hx`
    -- * if `i ∉ IntIdx` and `¬ IsBlowupVert x`: `toQVert (anchor i hi c) _`!
    let rep (i : Fin t) (x : BlowupVert O) (hx : x ∈ S i) : BlowupVert {u : U | u ∈ B'} :=
      if hi : i ∈ IntIdx then .inl (ULift.up (.inl ⟨i, hi⟩))
      else if hbl : IsBlowupVert x then toQVert x hbl
      else
        let c := ((blowupGraph G_hat O).induce (S_int i)).connectedComponentMk ⟨x, hx, hbl⟩
        toQVert (anchor i hi c) (hanchor_spec i hi c).2.1
    -- Key property 1: `blowupProj x ∈ Φ (blowupProj (rep i x hx))`!
    have hrep_mem_Φ : ∀ (i : Fin t) (x : BlowupVert O) (hx : x ∈ S i),
        blowupProj x ∈ Φ (blowupProj (rep i x hx)) := by
      intro i x hx
      dsimp only [rep]
      split_ifs with hi hbl
      · exact ⟨x, hx, rfl⟩
      · obtain ⟨j, hBj, hpj⟩ := htoQVert_proj x hbl
        rw [hpj]
        exact Or.inl hBj.symm
      · set c := ((blowupGraph G_hat O).induce (S_int i)).connectedComponentMk ⟨x, hx, hbl⟩
        obtain ⟨j, hBj, hpj⟩ := htoQVert_proj (anchor i hi c) (hanchor_spec i hi c).2.1
        rw [hpj]
        exact Or.inr ⟨i, hi, ⟨x, hx, hbl⟩, rfl, hBj.symm⟩
    -- Key property 2: for `i ≠ j`, `rep i x hx ≠ rep j y hy`!
    have hrep_ne : ∀ {i j : Fin t} (_hij : i ≠ j) {x y} (hx : x ∈ S i) (hy : y ∈ S j),
        rep i x hx ≠ rep j y hy := by
      intro i j hij x y hx hy heq
      have htoQ_ne_inl : ∀ {z hz} {k : IntIdx},
          toQVert z hz ≠ Sum.inl (ULift.up (Sum.inl k)) := by
        intro z hz k h
        have hp := (htoQVert_proj z hz).choose_spec.2
        have h1 : blowupProj (toQVert z hz) = ULift.up (Sum.inl k) := congrArg blowupProj h
        rw [hp] at h1
        cases h1
      by_cases hi : i ∈ IntIdx <;> by_cases hj : j ∈ IntIdx
      · simp only [rep, hi, hj, ↓reduceDIte] at heq
        injection heq with h1
        injection h1 with h2
        injection h2 with h3
        exact hij (congrArg Subtype.val h3)
      · simp only [rep, hi, hj, ↓reduceDIte] at heq
        split_ifs at heq with hby
        · exact htoQ_ne_inl heq.symm
        · exact htoQ_ne_inl heq.symm
      · simp only [rep, hi, hj, ↓reduceDIte] at heq
        split_ifs at heq with hbx
        · exact htoQ_ne_inl heq
        · exact htoQ_ne_inl heq
      · simp only [rep, hi, hj, ↓reduceDIte] at heq
        split_ifs at heq with hbx hby hby
        · have hxy := htoQVert_inj _ _ _ _ heq
          exact Set.disjoint_left.mp (hS.disjoint hij) hx (hxy ▸ hy)
        · have hxy := htoQVert_inj _ _ _ _ heq
          exact Set.disjoint_left.mp (hS.disjoint hij) hx (hxy ▸ (hanchor_spec j hj _).1)
        · have hxy := htoQVert_inj _ _ _ _ heq
          exact Set.disjoint_left.mp (hS.disjoint hij) (hanchor_spec i hi _).1 (hxy ▸ hy)
        · have hxy := htoQVert_inj _ _ _ _ heq
          exact Set.disjoint_left.mp (hS.disjoint hij) (hanchor_spec i hi _).1
            (hxy ▸ (hanchor_spec j hj _).1)
    -- Key property 3: any edge `x ~ y` in `blowupGraph G_hat O` maps `rep i x hx` and `rep j y hy`
    -- to equal or adjacent vertices in `Q`!
    have hrep_adj : ∀ {i j : Fin t} {x y} (hx : x ∈ S i) (hy : y ∈ S j),
        (blowupGraph G_hat O).Adj x y →
        rep i x hx = rep j y hy ∨ Q.Adj (rep i x hx) (rep j y hy) := by
      intro i j x y hx hy hxy
      by_cases heq : rep i x hx = rep j y hy
      · exact Or.inl heq
      · right
        refine ⟨heq, ?_⟩
        by_cases hpeq : blowupProj (rep i x hx) = blowupProj (rep j y hy)
        · exact Or.inl hpeq
        · right
          refine ⟨hpeq, blowupProj x, hrep_mem_Φ i x hx, blowupProj y, hrep_mem_Φ j y hy, ?_⟩
          rcases hxy.2 with hpxy | hadj
          · exfalso
            have hdisj := hΦ_model.disjoint hpeq
            exact Set.disjoint_left.mp hdisj (hrep_mem_Φ i x hx) (hpxy ▸ hrep_mem_Φ j y hy)
          · exact hadj
    -- Define the `K_t` minor model `T : Fin t → Set (BlowupVert {u | u ∈ B'})` in `Q`!
    let T : Fin t → Set (BlowupVert {u : U | u ∈ B'}) := fun i ↦
      {v | ∃ x, ∃ hx : x ∈ S i, rep i x hx = v}
    have hT : IsMinorModel (completeGraph (Fin t)) Q T := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro i
        obtain ⟨x, hx⟩ := hS.nonempty i
        exact ⟨rep i x hx, x, hx, rfl⟩
      · intro i
        have : Nonempty (T i) := by
          obtain ⟨x, hx⟩ := hS.nonempty i
          exact ⟨⟨rep i x hx, x, hx, rfl⟩⟩
        have hwalk : ∀ {u v : S i}, ((blowupGraph G_hat O).induce (S i)).Walk u v →
            (Q.induce (T i)).Reachable
              ⟨rep i u.1 u.2, u.1, u.2, rfl⟩ ⟨rep i v.1 v.2, v.1, v.2, rfl⟩ := by
          intro u v p
          induction p with
          | nil => exact Reachable.refl _
          | @cons a b c hab _ ih =>
            have hstep : (Q.induce (T i)).Reachable
                ⟨rep i a.1 a.2, a.1, a.2, rfl⟩ ⟨rep i b.1 b.2, b.1, b.2, rfl⟩ := by
              rcases hrep_adj a.2 b.2 hab with heq | hadj
              · have : (⟨rep i a.1 a.2, a.1, a.2, rfl⟩ : T i) =
                    ⟨rep i b.1 b.2, b.1, b.2, rfl⟩ := Subtype.ext heq
                rw [this]
              · exact SimpleGraph.Adj.reachable hadj
            exact hstep.trans ih
        refine ⟨fun ⟨_, x, hx, rfl⟩ ⟨_, y, hy, rfl⟩ ↦ ?_⟩
        obtain ⟨p⟩ := (hS.connected i).preconnected ⟨x, hx⟩ ⟨y, hy⟩
        exact hwalk p
      · intro i j hij
        rw [Set.disjoint_left]
        rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hEq⟩
        exact hrep_ne hij hx hy hEq.symm
      · intro i j hij
        obtain ⟨x, hx, y, hy, hxy⟩ := hS.2.2.2 hij
        refine ⟨rep i x hx, ⟨x, hx, rfl⟩, rep j y hy, ⟨y, hy, rfl⟩, ?_⟩
        exact (hrep_adj hx hy hxy).resolve_left (hrep_ne hij hx hy)
    have hQ_sr_bl : IsSimpleRingBlowup Q := ⟨U, inferInstance, Q_hat, B', hQ_sr, ⟨Copy.id Q⟩⟩
    have hQ_hadw : t ≤ hadwiger Q := by
      rw [le_hadwiger_iff]
      exact ⟨T, hT⟩
    exact ⟨BlowupVert {u | u ∈ B'}, inferInstance, Q, hQ_sr_bl, hQ_hadw⟩

end LemmaThirteen

/-! ### 3. Definition 14 (Complications & Triangulated Simple Rings) and Lemma 16 -/

section ComplicationsAndLemmaSixteen

variable {V : Type*}

/-- **Definition 14(a)** (`per-hadw.tex`): a simple ring `(Q_hat, B)` has a **type-a complication**
if there is an edge between two vertices `u, v ∈ B` that are not consecutive in `B`. -/
@[expose]
def HasTypeAComplication (Q_hat : SimpleGraph V) (B : List V) : Prop :=
  ∃ u ∈ B, ∃ v ∈ B, Q_hat.Adj u v ∧ ¬ CyclicAdjacent B u v

/-- **Definition 14(b)** (`per-hadw.tex`): a simple ring `(Q_hat, B)` has a **type-b complication**
if some inner vertex `w ∉ B` has at least `3` neighbors in `B`. -/
@[expose]
def HasTypeBComplication (Q_hat : SimpleGraph V) (B : List V) : Prop :=
  ∃ w : V, w ∉ B ∧ 3 ≤ Nat.card {o : V // o ∈ B ∧ Q_hat.Adj w o}

/-- A simple ring `(Q_hat, B)` is **complication-free** if it has neither type-a nor type-b
complications. -/
@[expose]
def IsComplicationFree (Q_hat : SimpleGraph V) (B : List V) : Prop :=
  ¬ HasTypeAComplication Q_hat B ∧ ¬ HasTypeBComplication Q_hat B

/-- A **triangulated simple ring** (`per-hadw.tex`, Section 4): a simple ring `(Q_hat, B)` whose
every inner face is a triangle. When `|B| ≥ 3`, this is equivalent by Euler's formula to the wheel
extension `wheelExtend Q_hat B` attaining the maximal planar edge count `3(|V| + 1) - 6`. -/
@[expose]
def IsTriangulatedSimpleRing (Q_hat : SimpleGraph V) (B : List V) : Prop :=
  IsSimpleRing Q_hat B ∧
    (3 ≤ B.length → (wheelExtend Q_hat B).edgeSet.ncard + 6 = 3 * (Nat.card V + 1))

/-- Counting edges of `wheelExtend Z_hat B` when `Z_hat` is complication-free and `3 ≤ B.length`:
at most `2 * |B| + 2 * |W| + |W| * (|W| - 1) / 2` edges. -/
private lemma wheelExtend_edge_upper_of_complicationFree [Finite V]
    {Z_hat : SimpleGraph V} {B : List V} (hnd : B.Nodup) (_hB3 : 3 ≤ B.length)
    (hcf : IsComplicationFree Z_hat B) :
    (wheelExtend Z_hat B).edgeSet.ncard ≤
      2 * B.length + 2 * Nat.card {v : V // v ∉ B} +
        Nat.card {v : V // v ∉ B} * (Nat.card {v : V // v ∉ B} - 1) / 2 := by
  classical
  have : Fintype V := Fintype.ofFinite V
  set W : Finset V := Finset.univ.filter fun v : V ↦ v ∉ B
  have hWcard : W.card = Nat.card {v : V // v ∉ B} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  -- Partition `(wheelExtend Z_hat B).edgeFinset` into 4 sets:
  -- `E₁`: `{none, some b}` (`b ∈ B`), card = `B.length`.
  -- `E₂`: `{some b₁, some b₂}` (`b₁, b₂ ∈ B`, cyclic adjacent), card ≤ `B.length`.
  -- `E₃`: `{some w, some b}` (`w ∈ W, b ∈ B`, `Z_hat.Adj w b`), card ≤ `2 * W.card`.
  -- `E₄`: `{some w₁, some w₂}` (`w₁, w₂ ∈ W`, `w₁ ≠ w₂`), card ≤ `W.card * (W.card - 1) / 2`.
  let E₁ : Finset (Sym2 (Option V)) := B.toFinset.image fun b ↦ s(none, some b)
  let E₂ : Finset (Sym2 (Option V)) :=
    (Finset.univ : Finset (Fin B.length)).image fun i ↦
      s(some B[i], some (B[(i.1 + 1) % B.length]'(Nat.mod_lt _ (Fin.pos i))))
  let E₃ : Finset (Sym2 (Option V)) :=
    W.biUnion fun w ↦ (B.toFinset.filter fun b ↦ Z_hat.Adj w b).image fun b ↦ s(some w, some b)
  let E₄ : Finset (Sym2 (Option V)) :=
    (W.offDiag).image fun p ↦ s(some p.1, some p.2)
  have hsub : (wheelExtend Z_hat B).edgeFinset ⊆ E₁ ∪ E₂ ∪ E₃ ∪ E₄ := by
    intro e he
    rw [mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ x y =>
      rw [mem_edgeSet] at he
      rcases x with _ | u <;> rcases y with _ | v
      · exact he.elim
      · simp only [wheelExtend_adj_none_some] at he
        refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ ?_))
        exact Finset.mem_image.mpr ⟨v, List.mem_toFinset.mpr he, rfl⟩
      · simp only [wheelExtend_adj_some_none] at he
        refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ ?_))
        exact Finset.mem_image.mpr ⟨u, List.mem_toFinset.mpr he, Sym2.eq_swap⟩
      · simp only [wheelExtend_adj_some_some] at he
        by_cases hu : u ∈ B <;> by_cases hv : v ∈ B
        · -- Both in `B`: since no type-a complications, must be `CyclicAdjacent B u v`!
          have hcyc : CyclicAdjacent B u v := by
            rcases he.2 with hadj | hcyc
            · by_contra hnc
              exact hcf.1 ⟨u, hu, v, hv, hadj, hnc⟩
            · exact hcyc
          obtain ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hcyc
          · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ ?_))
            exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
          · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ ?_))
            exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, Sym2.eq_swap⟩
        · -- `u ∈ B, v ∉ B`
          have hadj : Z_hat.Adj v u := by
            rcases he.2 with h | ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
            · exact h.symm
            · exact (hv (List.getElem_mem _)).elim
            · exact (hv (List.getElem_mem _)).elim
          refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
          rw [Finset.mem_biUnion]
          refine ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩,
            Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hu, hadj⟩,
              Sym2.eq_swap⟩⟩
        · -- `u ∉ B, v ∈ B`
          have hadj : Z_hat.Adj u v := by
            rcases he.2 with h | ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
            · exact h
            · exact (hu (List.getElem_mem _)).elim
            · exact (hu (List.getElem_mem _)).elim
          refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
          rw [Finset.mem_biUnion]
          refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩,
            Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hv, hadj⟩, rfl⟩⟩
        · -- Both in `W`
          refine Finset.mem_union_right _ ?_
          exact Finset.mem_image.mpr ⟨(u, v),
            Finset.mem_offDiag.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, he.1⟩, rfl⟩
  have hc1 : E₁.card ≤ B.length :=
    (Finset.card_image_le).trans (by rw [List.toFinset_card_of_nodup hnd])
  have hc2 : E₂.card ≤ B.length :=
    (Finset.card_image_le).trans (by simp)
  have hc3 : E₃.card ≤ 2 * W.card := by
    calc E₃.card
        ≤ ∑ w ∈ W, ((B.toFinset.filter fun b ↦ Z_hat.Adj w b).image fun b ↦ s(some w,
          some b)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ w ∈ W, (B.toFinset.filter fun b ↦ Z_hat.Adj w b).card :=
          Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le
      _ ≤ ∑ _w ∈ W, 2 := by
          refine Finset.sum_le_sum fun w hw ↦ ?_
          have hw_not : w ∉ B := (Finset.mem_filter.mp hw).2
          have hle2 : Nat.card {o : V // o ∈ B ∧ Z_hat.Adj w o} ≤ 2 := by
            by_contra hgt
            exact hcf.2 ⟨w, hw_not, by omega⟩
          rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hle2
          have heq : B.toFinset.filter (fun b ↦ Z_hat.Adj w b) =
              Finset.univ.filter (fun o : V ↦ o ∈ B ∧ Z_hat.Adj w o) := by
            ext o; simp
          rw [heq]; exact hle2
      _ = 2 * W.card := by simp [mul_comm]
  have hc4 : E₄.card ≤ W.card * (W.card - 1) / 2 := by
    -- `2 * E₄.card ≤ W.offDiag.card = W.card * (W.card - 1)` since each unordered pair has 2
    -- preimages!
    have h2 : 2 * E₄.card ≤ W.offDiag.card := by
      have hfib : W.offDiag.card = ∑ e ∈ E₄, (W.offDiag.filter fun p ↦ s(some p.1, some p.2) =
        e).card := by
        rw [← Finset.card_biUnion]
        · congr 1
          ext p
          simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_offDiag]
          constructor
          · intro hp
            exact ⟨s(some p.1, some p.2),
              Finset.mem_image.mpr ⟨p, Finset.mem_offDiag.mpr hp, rfl⟩, hp, rfl⟩
          · rintro ⟨_, _, hp, _⟩; exact hp
        · intro e₁ _ e₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          exact hne ((Finset.mem_filter.mp hp1).2.symm.trans (Finset.mem_filter.mp hp2).2)
      rw [hfib]
      calc 2 * E₄.card = ∑ _e ∈ E₄, 2 := by simp [mul_comm]
        _ ≤ ∑ e ∈ E₄, (W.offDiag.filter fun p ↦ s(some p.1, some p.2) = e).card := by
            refine Finset.sum_le_sum fun e he ↦ ?_
            obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp he
            have hba : (b, a) ∈ W.offDiag := by
              rw [Finset.mem_offDiag] at hab ⊢
              exact ⟨hab.2.1, hab.1, hab.2.2.symm⟩
            have hne : (a, b) ≠ (b, a) := fun h ↦ (Finset.mem_offDiag.mp hab).2.2 (Prod.mk.inj h).1
            have hsub2 : {(a, b), (b, a)} ⊆ W.offDiag.filter fun p ↦ s(some p.1, some p.2) =
              s(some a, some b) := by
              intro p hp
              rcases Finset.mem_insert.mp hp with rfl | hp2
              · exact Finset.mem_filter.mpr ⟨hab, rfl⟩
              · rw [Finset.mem_singleton.mp hp2]
                exact Finset.mem_filter.mpr ⟨hba, Sym2.eq_swap⟩
            calc 2 = ({(a, b), (b, a)} : Finset (V × V)).card :=
                  (Finset.card_pair hne).symm
              _ ≤ _ := Finset.card_le_card hsub2
    have hoff : W.offDiag.card = W.card * (W.card - 1) := by
      rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, mul_one]
    omega
  have hnc : (wheelExtend Z_hat B).edgeSet.ncard = (wheelExtend Z_hat B).edgeFinset.card := by
    rw [← Set.ncard_coe_finset]; congr 1; ext e; simp
  rw [hnc, ← hWcard]
  calc (wheelExtend Z_hat B).edgeFinset.card
      ≤ (E₁ ∪ E₂ ∪ E₃ ∪ E₄).card := Finset.card_le_card hsub
    _ ≤ (E₁ ∪ E₂ ∪ E₃).card + E₄.card := Finset.card_union_le _ _
    _ ≤ (E₁ ∪ E₂).card + E₃.card + E₄.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ ≤ E₁.card + E₂.card + E₃.card + E₄.card :=
        Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _
    _ ≤ 2 * B.length + 2 * W.card + W.card * (W.card - 1) / 2 := by omega

/-- **Lemma 16** (`lem: complication-free` in `per-hadw.tex`): for any finite triangulated and
complication-free simple ring `(Z_hat, B)`, its blowup `Z = blowupGraph Z_hat {v | v ∈ B}`
satisfies `η(Z) ≤ 7`. -/
theorem lemma_complicationFree [Finite V] (Z_hat : SimpleGraph V) (B : List V)
    (htri : IsTriangulatedSimpleRing Z_hat B) (hcf : IsComplicationFree Z_hat B) :
    hadwiger (blowupGraph Z_hat {v | v ∈ B}) ≤ 7 := by
  classical
  have : Fintype V := Fintype.ofFinite V
  set k := B.length
  set w := Nat.card {v : V // v ∉ B}
  have hnd : B.Nodup := htri.1.1.1
  have hw3 : w ≤ 3 := htri.1.2.2
  -- If `k ≤ 2`, the blowup has at most `3 + 4 = 7` vertices!
  by_cases hk2 : k ≤ 2
  · calc hadwiger (blowupGraph Z_hat {v | v ∈ B})
        ≤ Nat.card (BlowupVert {v | v ∈ B}) := hadwigerNum_le_card _
      _ = w + 2 * k := natCard_blowupVert B hnd
      _ ≤ 7 := by omega
  · have hk3 : 3 ≤ k := by omega
    -- Use Euler's exact edge count for triangulated simple ring + complication-free upper bound.
    have heuler := htri.2 hk3
    have hupper := wheelExtend_edge_upper_of_complicationFree hnd hk3 hcf
    have hVcard : Nat.card V = w + k := by
      have hB : Fintype.card {v : V // v ∈ B} = k := by
        have heq : Finset.univ.filter (fun v : V ↦ v ∈ B) = B.toFinset := by ext v; simp
        rw [Fintype.card_subtype, heq, List.toFinset_card_of_nodup hnd]
      rw [Nat.card_eq_fintype_card, show w =
        Fintype.card {v : V // v ∉ B} from Nat.card_eq_fintype_card]
      have hcompl := Fintype.card_subtype_compl (fun v : V ↦ v ∈ B)
      have hle : Fintype.card {v : V // v ∈ B} ≤ Fintype.card V := Fintype.card_subtype_le _
      omega
    -- Combine: `3 * (w + k + 1) - 6 ≤ 2 * k + 2 * w + w * (w - 1) / 2`,
    -- forcing `k = 3` and `w ∈ {0, 3}`!
    have hkw : (k = 3 ∧ w = 0) ∨ (k = 3 ∧ w = 3) := by
      have hupper' : (wheelExtend Z_hat B).edgeSet.ncard ≤ 2 * k + 2 * w + w * (w - 1) / 2 :=
        hupper
      have hbound : 3 * (w + k + 1) ≤ 2 * k + 2 * w + w * (w - 1) / 2 + 6 := by omega
      have hcases : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 := by omega
      rcases hcases with hw0 | hw1 | hw2 | hw3'
      · rw [hw0] at hbound; left; exact ⟨by omega, hw0⟩
      · rw [hw1] at hbound; omega
      · rw [hw2] at hbound; omega
      · rw [hw3'] at hbound; right; exact ⟨by omega, hw3'⟩
    rcases hkw with ⟨hk_eq, hw_eq⟩ | ⟨hk_eq, hw_eq⟩
    · -- `k = 3, w = 0`: `|V(blowup)| = 6 ≤ 7`!
      calc hadwiger (blowupGraph Z_hat {v | v ∈ B})
          ≤ Nat.card (BlowupVert {v | v ∈ B}) := hadwigerNum_le_card _
        _ = w + 2 * k := natCard_blowupVert B hnd
        _ ≤ 7 := by omega
    · -- `k = 3, w = 3`: `|V(blowup)| = 9`, and every `x ∈ W` has `≤ 2` neighbors in `B`,
      -- hence is non-adjacent to at least one `b* ∈ B` (so non-adjacent to both clones of `b*`).
      rw [hadwigerNum_le_seven_iff_not_isMinor_K8]
      rintro ⟨S, hS⟩
      set Z := blowupGraph Z_hat {v | v ∈ B}
      have hcardZ : Fintype.card (BlowupVert {v | v ∈ B}) = 9 := by
        rw [← Nat.card_eq_fintype_card, natCard_blowupVert B hnd]
        change w + 2 * k = 9
        omega
      -- Convert branch sets to `Finset`s: `∑ i : Fin 8, (S i).toFinset.card ≤ 9`, each `≥ 1`.
      let Sf : Fin 8 → Finset (BlowupVert {v | v ∈ B}) := fun i ↦ (S i).toFinset
      have hSf_pos : ∀ i : Fin 8, 1 ≤ (Sf i).card := fun i ↦ by
        obtain ⟨x, hx⟩ := hS.nonempty i
        exact Finset.one_le_card.mpr ⟨x, Set.mem_toFinset.mpr hx⟩
      have hSf_disj : Pairwise fun i j ↦ Disjoint (Sf i) (Sf j) := fun i j hij ↦ by
        dsimp only
        rw [Finset.disjoint_left]
        intro x hxi hxj
        exact Set.disjoint_left.mp (hS.disjoint hij) (Set.mem_toFinset.mp hxi)
          (Set.mem_toFinset.mp hxj)
      -- Let `Singletons` be the vertices lying in a singleton branch set `{x} = Sf i`.
      let Singletons : Finset (BlowupVert {v | v ∈ B}) :=
        Finset.univ.filter fun x ↦ ∃ i : Fin 8, Sf i = {x}
      -- Show `(Finset.univ \ Singletons).card ≤ 2`!
      have hnonSing_le2 : (Finset.univ \ Singletons).card ≤ 2 := by
        let bigIdx : Finset (Fin 8) := Finset.univ.filter fun i ↦ 2 ≤ (Sf i).card
        let singIdx : Finset (Fin 8) := Finset.univ.filter fun i ↦ (Sf i).card = 1
        have hdisj_idx : Disjoint singIdx bigIdx := Finset.disjoint_left.mpr fun i h1 h2 ↦ by
          have := (Finset.mem_filter.mp h1).2
          have := (Finset.mem_filter.mp h2).2
          omega
        have hunion_idx : singIdx ∪ bigIdx = Finset.univ := by
          ext i
          simp only [Finset.mem_union, singIdx, bigIdx, Finset.mem_filter, Finset.mem_univ,
            true_and, iff_true]
          have := hSf_pos i
          omega
        have hsum_card : (∑ i : Fin 8, (Sf i).card) ≤ 9 := by
          rw [← Finset.card_biUnion (fun i _ j _ hij ↦ hSf_disj hij)]
          calc (Finset.univ.biUnion Sf).card ≤ Fintype.card (BlowupVert {v | v ∈ B}) :=
                Finset.card_le_univ _
            _ = 9 := hcardZ
        have hbig_le1 : bigIdx.card ≤ 1 := by
          have hsum_ge : singIdx.card + 2 * bigIdx.card ≤ ∑ i : Fin 8, (Sf i).card := by
            rw [← hunion_idx, Finset.sum_union hdisj_idx]
            have h1 : singIdx.card = ∑ i ∈ singIdx, (Sf i).card := by
              calc singIdx.card = ∑ _i ∈ singIdx, 1 := by simp
                _ = ∑ i ∈ singIdx, (Sf i).card :=
                    Finset.sum_congr rfl fun i hi ↦ (Finset.mem_filter.mp hi).2.symm
            have h2 : 2 * bigIdx.card ≤ ∑ i ∈ bigIdx, (Sf i).card := by
              calc 2 * bigIdx.card = ∑ _i ∈ bigIdx, 2 := by simp [mul_comm]
                _ ≤ ∑ i ∈ bigIdx, (Sf i).card :=
                    Finset.sum_le_sum fun i hi ↦ (Finset.mem_filter.mp hi).2
            omega
          have htot : singIdx.card + bigIdx.card = 8 := by
            rw [← Finset.card_union_of_disjoint hdisj_idx, hunion_idx, Finset.card_univ,
              Fintype.card_fin]
          omega
        -- Each `i ∈ singIdx` yields a distinct element of `Singletons`, so `singIdx.card ≤
        -- Singletons.card`!
        have hsing_le : singIdx.card ≤ Singletons.card := by
          let pick : Fin 8 → BlowupVert {v | v ∈ B} := fun i ↦ Classical.choose (hS.nonempty i)
          have hpick_mem : ∀ i ∈ singIdx, pick i ∈ Singletons := by
            intro i hi
            have h1 : (Sf i).card = 1 := (Finset.mem_filter.mp hi).2
            obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h1
            have hpx : pick i = x := by
              have : pick i ∈ Sf i := Set.mem_toFinset.mpr (Classical.choose_spec (hS.nonempty i))
              rw [hx, Finset.mem_singleton] at this
              exact this
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, by rwa [hpx]⟩
          have hpick_inj : Set.InjOn pick singIdx := by
            intro i _ j _ h
            by_contra hne
            have hi : pick i ∈ S i := Classical.choose_spec (hS.nonempty i)
            have hj : pick j ∈ S j := Classical.choose_spec (hS.nonempty j)
            rw [← h] at hj
            exact Set.disjoint_left.mp (hS.disjoint hne) hi hj
          calc singIdx.card = (singIdx.image pick).card :=
                (Finset.card_image_of_injOn hpick_inj).symm
            _ ≤ Singletons.card :=
                Finset.card_le_card (Finset.image_subset_iff.mpr hpick_mem)
        have htot : singIdx.card + bigIdx.card = 8 := by
          rw [← Finset.card_union_of_disjoint hdisj_idx, hunion_idx, Finset.card_univ,
            Fintype.card_fin]
        have h7 : 7 ≤ Singletons.card := by omega
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcardZ]
        omega
      -- Since `|W| = 3 > 2`, some `w₀ ∈ W` has `.inl w₀ ∈ Singletons`!
      let Winl : Finset (BlowupVert {v | v ∈ B}) :=
        (Finset.univ.filter fun v : V ↦ v ∉ B).image Sum.inl
      have hWinl_card : Winl.card = 3 := by
        rw [Finset.card_image_of_injective _ Sum.inl_injective, ← Fintype.card_subtype,
          ← Nat.card_eq_fintype_card]
        exact hw_eq
      have hex_w : ∃ x ∈ Winl, x ∈ Singletons := by
        by_contra hall
        push Not at hall
        have hsub : Winl ⊆ Finset.univ \ Singletons := fun x hx ↦
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hall x hx⟩
        have := Finset.card_le_card hsub
        omega
      obtain ⟨_, hxW, hxSing⟩ := hex_w
      obtain ⟨w₀, hw₀, rfl⟩ := Finset.mem_image.mp hxW
      have hw₀_notB : w₀ ∉ B := (Finset.mem_filter.mp hw₀).2
      obtain ⟨i₀, hi₀⟩ := (Finset.mem_filter.mp hxSing).2
      -- Since `Z_hat` has no type-b complications, `w₀` has `≤ 2` neighbors in `B`; since `|B| =
      -- 3`,
      -- there exists `b* ∈ B` with `¬ Z_hat.Adj w₀ b*`.
      have hex_b : ∃ b : V, b ∈ B ∧ ¬ Z_hat.Adj w₀ b := by
        by_contra hall
        push Not at hall
        have h3 : 3 ≤ Nat.card {o : V // o ∈ B ∧ Z_hat.Adj w₀ o} := by
          rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
          have heq : Finset.univ.filter (fun o : V ↦ o ∈ B ∧ Z_hat.Adj w₀ o) = B.toFinset := by
            ext o; simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset]
            exact ⟨And.left, fun ho ↦ ⟨ho, hall o ho⟩⟩
          rw [heq, List.toFinset_card_of_nodup hnd]
          omega
        exact hcf.2 ⟨w₀, hw₀_notB, h3⟩
      obtain ⟨b, hbB, hnadj⟩ := hex_b
      let x₁ : BlowupVert {v | v ∈ B} := .inl b
      let x₂ : BlowupVert {v | v ∈ B} := .inr ⟨b, hbB⟩
      have hx₁_ne_x₂ : x₁ ≠ x₂ := by simp [x₁, x₂]
      have hnadj₁ : ¬ Z.Adj (.inl w₀) x₁ := by
        rintro ⟨-, heq | hadj⟩
        · simp only [x₁, blowupProj_inl] at heq; exact hw₀_notB (heq ▸ hbB)
        · exact hnadj hadj
      have hnadj₂ : ¬ Z.Adj (.inl w₀) x₂ := by
        rintro ⟨-, heq | hadj⟩
        · simp only [x₂, blowupProj_inl, blowupProj_inr] at heq; exact hw₀_notB (heq ▸ hbB)
        · exact hnadj hadj
      -- Neither `x₁` nor `x₂` can be in `Singletons`!
      have hx₁_notSing : x₁ ∉ Singletons := by
        intro hmem
        obtain ⟨j, hj⟩ := (Finset.mem_filter.mp hmem).2
        have hne : i₀ ≠ j := by
          rintro rfl
          have h1 : x₁ ∈ Sf i₀ := by rw [hj]; exact Finset.mem_singleton_self _
          rw [hi₀, Finset.mem_singleton] at h1
          dsimp only [x₁] at h1
          injection h1 with hwb
          exact hw₀_notB (hwb ▸ hbB)
        obtain ⟨a, ha, c, hc, hac⟩ := hS.2.2.2 hne
        have ha' : a = .inl w₀ := by
          have : a ∈ Sf i₀ := Set.mem_toFinset.mpr ha
          rwa [hi₀, Finset.mem_singleton] at this
        have hc' : c = x₁ := by
          have : c ∈ Sf j := Set.mem_toFinset.mpr hc
          rwa [hj, Finset.mem_singleton] at this
        subst ha'; subst hc'
        exact hnadj₁ hac
      have hx₂_notSing : x₂ ∉ Singletons := by
        intro hmem
        obtain ⟨j, hj⟩ := (Finset.mem_filter.mp hmem).2
        have hne : i₀ ≠ j := by
          rintro rfl
          have h1 : x₂ ∈ Sf i₀ := by rw [hj]; exact Finset.mem_singleton_self _
          rw [hi₀, Finset.mem_singleton] at h1
          dsimp only [x₂] at h1
          cases h1
        obtain ⟨a, ha, c, hc, hac⟩ := hS.2.2.2 hne
        have ha' : a = .inl w₀ := by
          have : a ∈ Sf i₀ := Set.mem_toFinset.mpr ha
          rwa [hi₀, Finset.mem_singleton] at this
        have hc' : c = x₂ := by
          have : c ∈ Sf j := Set.mem_toFinset.mpr hc
          rwa [hj, Finset.mem_singleton] at this
        subst ha'; subst hc'
        exact hnadj₂ hac
      -- Therefore `Finset.univ \ Singletons = {x₁, x₂}` (since its card is `≤ 2` and it contains
      -- `{x₁, x₂}`)!
      have hcompl_eq : Finset.univ \ Singletons = {x₁, x₂} := by
        have hsub : ({x₁, x₂} : Finset _) ⊆ Finset.univ \ Singletons := by
          intro y hy
          rcases Finset.mem_insert.mp hy with rfl | hy2
          · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx₁_notSing⟩
          · rw [Finset.mem_singleton.mp hy2]
            exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx₂_notSing⟩
        have hcard2 : ({x₁, x₂} : Finset _).card = 2 := Finset.card_pair hx₁_ne_x₂
        exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
      -- Thus `Singletons.card = 7`, so there are at most `7` singleton branch sets; since there are
      -- `8` branch sets total, some branch set `Sf j₀` is NOT a singleton — hence `Sf j₀ ⊆ {x₁,
      -- x₂}`!
      have hsing_card : Singletons.card = 7 := by
        have := Finset.card_sdiff_of_subset (Finset.subset_univ Singletons)
        rw [hcompl_eq, Finset.card_pair hx₁_ne_x₂, Finset.card_univ, hcardZ] at this
        omega
      have hex_nonSing : ∃ j₀ : Fin 8, ¬ ∃ y, Sf j₀ = {y} := by
        by_contra hall
        push Not at hall
        let f : Fin 8 → BlowupVert {v | v ∈ B} := fun j ↦ Classical.choose (hall j)
        have hf_mem : ∀ j, f j ∈ Singletons := fun j ↦
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, Classical.choose_spec (hall j)⟩
        have hf_inj : Function.Injective f := fun j₁ j₂ h ↦ by
          by_contra hne
          have h1 : f j₁ ∈ Sf j₁ := by
            rw [Classical.choose_spec (hall j₁)]; exact Finset.mem_singleton_self _
          have h2 : f j₁ ∈ Sf j₂ := by
            rw [h, Classical.choose_spec (hall j₂)]; exact Finset.mem_singleton_self _
          exact Finset.disjoint_left.mp (hSf_disj hne) h1 h2
        have h8 : 8 ≤ Singletons.card := by
          calc 8 = (Finset.univ.image f).card := by
                rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
            _ ≤ Singletons.card :=
              Finset.card_le_card (Finset.image_subset_iff.mpr fun j _ ↦ hf_mem j)
        omega
      obtain ⟨j₀, hj₀⟩ := hex_nonSing
      -- Every `y ∈ Sf j₀` cannot be in `Singletons` (else `Sf j₀` meets a singleton branch set `Sf
      -- j`, forcing `j₀ = j` and `Sf j₀ = {y}`, contradicting `hj₀`), so `Sf j₀ ⊆ {x₁, x₂}`!
      have hSfj₀_sub : Sf j₀ ⊆ {x₁, x₂} := by
        intro y hy
        have hnot : y ∉ Singletons := by
          intro hys
          obtain ⟨j, hj⟩ := (Finset.mem_filter.mp hys).2
          have hj_eq : j₀ = j := by
            by_contra hne
            exact Finset.disjoint_left.mp (hSf_disj hne) hy
              (by rw [hj]; exact Finset.mem_singleton_self _)
          subst hj_eq
          exact hj₀ ⟨y, hj⟩
        have : y ∈ Finset.univ \ Singletons := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩
        rwa [hcompl_eq] at this
      have hi₀_ne_j₀ : i₀ ≠ j₀ := fun h ↦ hj₀ ⟨.inl w₀, h ▸ hi₀⟩
      obtain ⟨a, ha, c, hc, hac⟩ := hS.2.2.2 hi₀_ne_j₀
      have ha' : a = .inl w₀ := by
        have : a ∈ Sf i₀ := Set.mem_toFinset.mpr ha
        rwa [hi₀, Finset.mem_singleton] at this
      have hc' : c = x₁ ∨ c = x₂ := by
        have : c ∈ ({x₁, x₂} : Finset _) := hSfj₀_sub (Set.mem_toFinset.mpr hc)
        simpa using this
      subst ha'
      rcases hc' with rfl | rfl
      · exact hnadj₁ hac
      · exact hnadj₂ hac

end ComplicationsAndLemmaSixteen

end Papers.arxiv_2108_12879

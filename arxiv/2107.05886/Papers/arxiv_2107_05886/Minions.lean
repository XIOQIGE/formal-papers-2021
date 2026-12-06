module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Albert Atserias, Víctor Dalmau, "Promise
   Constraint Satisfaction and Width", arXiv:2107.05886, https://arxiv.org/abs/2107.05886.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_05886.Defs

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Minions, Free Structures, and Majority Width-3

Formalizes the algebraic and local-consistency preliminaries of Albert Atserias and Víctor Dalmau,
*Promise Constraint Satisfaction and Width* (`arXiv:2107.05886`, Sections 2–3.1):

* **Example 1 (`ex:WNU`)**: WNU operations in a minion `M` correspond bijectively to reflexive
  tuples in `F(1-IN-m-SAT; M)`.
* **Observation 1 (`obs:homtofree`)**: `A → F(A; M)` for every finite nonempty structure `A` and
  minion `M`.
* **Observation 2 (`obs:freeminorhom`)**: existence of a minion homomorphism
  `M → Pol(A, F(A; M))`.
* **Local consistency basics**: `I → S ⇒ I ≤_k S`, width-`n` trivial upper bound, restriction and
  extension helpers.
* **Majority width-3 theorem** (covering **Example 2 (`ex:majority`)** and the list-coloring step
  in Section 5): every finite relational structure of maximum arity `≤ 2` admitting a majority
  polymorphism has width `3`; in particular `K_2` has width `3`.
-/

public section

namespace Papers.arxiv_2107_05886

open Filter Topology

/-! ### Example 1 (`ex:WNU`): WNUs and Reflexive Tuples in Free Structures -/

/-- The indicator tuple `t_k : Fin m → Bool` that is `true` only at position `k`. -/
def oneHotTuple (m : ℕ) (k : Fin m) : Fin m → Bool :=
  Function.update (fun _ ↦ false) k true

theorem oneHotTuple_mem_wnuTestStruct {m : ℕ} (k : Fin m) :
    oneHotTuple m k ∈ (wnuTestStruct m).rel () := by
  rw [mem_exactlyStruct_rel]
  have hfilt : (Finset.univ.filter fun i : Fin m ↦ oneHotTuple m k i = true) = {k} := by
    ext i
    rw [Finset.mem_filter, Finset.mem_singleton]
    simp only [Finset.mem_univ, true_and, oneHotTuple]
    by_cases hik : i = k
    · subst hik; simp
    · simp [hik]
  rw [hfilt, Finset.card_singleton]

/-- Canonical equivalence between `Fin m` and the tuples of `1-IN-m-SAT`. -/
noncomputable def wnuTestTupleEquiv (m : ℕ) : Fin m ≃ (wnuTestStruct m).rel () := by
  classical
  refine
    { toFun := fun k ↦ ⟨oneHotTuple m k, oneHotTuple_mem_wnuTestStruct k⟩
      invFun := fun t ↦ by
        have hpos : 0 < (Finset.univ.filter fun i : Fin m ↦ t.1 i = true).card := by
          have ht := t.2
          rw [mem_exactlyStruct_rel] at ht
          omega
        exact (Finset.card_pos.mp hpos).choose
      left_inv := fun k ↦ by
        have hpos : 0 < (Finset.univ.filter fun i : Fin m ↦ oneHotTuple m k i = true).card := by
          have ht := oneHotTuple_mem_wnuTestStruct k
          rw [mem_exactlyStruct_rel] at ht
          omega
        change (Finset.card_pos.mp hpos).choose = k
        have hspec := (Finset.mem_filter.mp (Finset.card_pos.mp hpos).choose_spec).2
        by_contra hne
        have hval : oneHotTuple m k (Finset.card_pos.mp hpos).choose = false := by
          change Function.update (fun _ ↦ false) k true (Finset.card_pos.mp hpos).choose = false
          rw [Function.update_of_ne hne]
        rw [hval] at hspec
        cases hspec
      right_inv := fun t ↦ by
        ext i
        have ht : (Finset.univ.filter fun j : Fin m ↦ t.1 j = true).card = 1 := t.2
        rcases Finset.card_eq_one.mp ht with ⟨k, hk⟩
        have hpos : 0 < (Finset.univ.filter fun j : Fin m ↦ t.1 j = true).card := by omega
        have hch : (Finset.card_pos.mp hpos).choose = k :=
          Finset.mem_singleton.mp (hk ▸ (Finset.card_pos.mp hpos).choose_spec)
        change oneHotTuple m (Finset.card_pos.mp hpos).choose i = t.1 i
        rw [hch]
        simp only [oneHotTuple]
        by_cases hik : i = k
        · subst hik
          rw [Function.update_self]
          have hmem : i ∈ Finset.univ.filter fun j : Fin m ↦ t.1 j = true := by
            rw [hk]; exact Finset.mem_singleton_self i
          exact ((Finset.mem_filter.mp hmem).2).symm
        · rw [Function.update_of_ne hik]
          cases hti : t.1 i with
          | false => rfl
          | true =>
            have hmem : i ∈ Finset.univ.filter fun j : Fin m ↦ t.1 j = true :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ i, hti⟩
            rw [hk, Finset.mem_singleton] at hmem
            exact False.elim (hik hmem) }

/-- **Example 1 (`ex:WNU`, `main.tex:584-610`)**: For any integer `m ≥ 1` (in particular `m ≥ 3`)
and any minion `M`, the free structure `F(1-IN-m-SAT; M)` is reflexive if and only if `M` contains
an `m`-ary WNU operation. -/
theorem wnu_iff_freeStructure_reflexive {m : ℕ} (hm : 0 < m) {A' B' : Type*} (M : Minion A' B') :
    (freeStructure (wnuTestStruct m) M).IsReflexive ↔
      ∃ g : M.ops m hm, IsWNU g.1 := by
  classical
  let eD : Bool ≃ Fin (Fintype.card Bool) := Fintype.equivFin Bool
  let eR : (wnuTestStruct m).rel () ≃ Fin (Fintype.card ((wnuTestStruct m).rel ())) :=
    Fintype.equivFin ((wnuTestStruct m).rel ())
  let τ : Fin m ≃ (wnuTestStruct m).rel () := wnuTestTupleEquiv m
  have hcard : Fintype.card ((wnuTestStruct m).rel ()) = m := by
    simpa using Fintype.card_congr τ.symm
  constructor
  · rintro ⟨f, hf⟩
    have hf0 := hf ()
    rw [mem_freeStructure_rel] at hf0
    rcases hf0 with ⟨hmR, g, hg⟩
    let π : Fin (Fintype.card ((wnuTestStruct m).rel ())) → Fin m := fun j ↦ τ.symm (eR.symm j)
    refine ⟨⟨minor g.1 π, M.minor_mem hmR hm g.2 π⟩, ?_⟩
    intro x y i₁ i₂
    let u : Fin (Fintype.card Bool) → A' := fun b ↦ if eD.symm b = false then x else y
    have eval_eq : ∀ i : Fin m,
        minor g.1 π (Function.update (fun _ ↦ x) i y) = f.1 u := by
      intro i
      have hgi := congrFun (hg i) u
      rw [hgi]
      change g.1 (fun j ↦ Function.update (fun _ ↦ x) i y (π j)) =
        g.1 (fun j ↦ u (eD ((eR.symm j).1 i)))
      refine congrArg g.1 (funext fun j ↦ ?_)
      have hτ : (eR.symm j).1 = oneHotTuple m (π j) := by
        have := congrArg Subtype.val (τ.apply_symm_apply (eR.symm j))
        simpa [τ, wnuTestTupleEquiv, π] using this.symm
      rw [hτ]
      simp only [u, eD.symm_apply_apply, oneHotTuple]
      by_cases hji : π j = i
      · subst hji; simp
      · have hij : i ≠ π j := Ne.symm hji
        simp [Function.update_of_ne hji, Function.update_of_ne hij]
    dsimp only
    rw [eval_eq i₁, eval_eq i₂]
  · rintro ⟨g, hwnu⟩
    let mR := Fintype.card ((wnuTestStruct m).rel ())
    have hmR : 0 < mR := by omega
    let σ : Fin m → Fin mR := fun k ↦ eR (τ k)
    let g0 : M.ops mR hmR := ⟨minor g.1 σ, M.minor_mem hm hmR g.2 σ⟩
    let i0 : Fin m := ⟨0, hm⟩
    let f0 : M.ops (Fintype.card Bool) Fintype.card_pos :=
      ⟨minor g0.1 (fun j ↦ eD ((eR.symm j).1 i0)),
        M.minor_mem hmR Fintype.card_pos g0.2 _⟩
    refine ⟨f0, fun ⟨⟩ ↦ ?_⟩
    rw [mem_freeStructure_rel]
    refine ⟨hmR, g0, fun i ↦ ?_⟩
    ext u
    have harg : ∀ (idx : Fin m),
        (fun k : Fin m ↦ u (eD ((eR.symm (σ k)).1 idx))) =
          Function.update (fun _ ↦ u (eD false)) idx (u (eD true)) := by
      intro idx
      ext k
      have hτ : (eR.symm (σ k)).1 = oneHotTuple m k := by
        simp [σ, τ, wnuTestTupleEquiv]
      rw [hτ]
      simp only [oneHotTuple]
      by_cases hki : k = idx
      · subst hki; simp
      · have hik : idx ≠ k := Ne.symm hki
        simp [Function.update_of_ne hki, Function.update_of_ne hik]
    change g.1 (fun k ↦ u (eD ((eR.symm (σ k)).1 i0))) =
      g.1 (fun k ↦ u (eD ((eR.symm (σ k)).1 i)))
    rw [harg i0, harg i]
    exact hwnu (u (eD false)) (u (eD true)) i0 i

/-! ### Observation 1 (`obs:homtofree`) and Observation 2 (`obs:freeminorhom`) -/

/-- **Observation 1 (`obs:homtofree`, `main.tex:612-636`)**: For every finite nonempty `σ`-structure
`SA` and every minion `M`, there exists a homomorphism `SA → F(SA; M)`. -/
theorem hom_to_freeStructure {σ : RelSignature} {D A' B' : Type*}
    [Fintype D] [Nonempty D] (SA : RelStructure σ D) (M : Minion A' B') :
    HasHom SA (freeStructure SA M) := by
  classical
  rcases M.nonempty with ⟨k, hk, g0, hg0⟩
  let g1 : M.ops 1 Nat.one_pos :=
    ⟨minor g0 (fun _ ↦ (0 : Fin 1)), M.minor_mem hk Nat.one_pos hg0 _⟩
  let eD : D ≃ Fin (Fintype.card D) := Fintype.equivFin D
  let φ : D → M.ops (Fintype.card D) Fintype.card_pos :=
    fun d ↦ ⟨minor g1.1 (fun _ ↦ eD d), M.minor_mem Nat.one_pos Fintype.card_pos g1.2 _⟩
  refine ⟨⟨φ, fun R t ht ↦ ?_⟩⟩
  rw [mem_freeStructure_rel]
  let eR := Fintype.equivFin (SA.rel R)
  have hm : 0 < Fintype.card (SA.rel R) := by
    have : Nonempty (SA.rel R) := ⟨⟨t, ht⟩⟩
    exact Fintype.card_pos
  let idx : Fin (Fintype.card (SA.rel R)) := eR ⟨t, ht⟩
  let gm : M.ops (Fintype.card (SA.rel R)) hm :=
    ⟨minor g1.1 (fun _ ↦ idx), M.minor_mem Nat.one_pos hm g1.2 _⟩
  refine ⟨hm, gm, fun i ↦ ?_⟩
  ext x
  change g1.1 (fun _ ↦ x (eD (t i))) = g1.1 (fun _ ↦ x (eD ((eR.symm (eR ⟨t, ht⟩)).1 i)))
  refine congrArg g1.1 (funext fun _ ↦ ?_)
  rw [eR.symm_apply_apply]

/-- **Observation 2 (`obs:freeminorhom`, `main.tex:659-677`)**: For every minion `M` and every
finite nonempty structure `SA`, there exists a minion homomorphism `M → Pol(SA, F(SA; M))`. -/
theorem exists_minionHom_to_pol_freeStructure {σ : RelSignature} {D A' B' : Type*}
    [Fintype D] [Nonempty D] (SA : RelStructure σ D) (M : Minion A' B') :
    Nonempty (MinionHom M (polMinion SA (freeStructure SA M) (hom_to_freeStructure SA M))) := by
  classical
  let eD : D ≃ Fin (Fintype.card D) := Fintype.equivFin D
  let ξFun : ∀ {m : ℕ} (hm : 0 < m),
      M.ops m hm → (polMinion SA (freeStructure SA M) (hom_to_freeStructure SA M)).ops m hm :=
    fun {m} hm g ↦
      ⟨fun a : Fin m → D ↦
          ⟨minor g.1 (eD ∘ a), M.minor_mem hm Fintype.card_pos g.2 (eD ∘ a)⟩,
        fun R a ha ↦ by
          rw [mem_freeStructure_rel]
          let eR := Fintype.equivFin (SA.rel R)
          have hcardR : 0 < Fintype.card (SA.rel R) := by
            have : Nonempty (SA.rel R) := ⟨⟨a ⟨0, hm⟩, ha ⟨0, hm⟩⟩⟩
            exact Fintype.card_pos
          let ρ : Fin m → Fin (Fintype.card (SA.rel R)) := fun j ↦ eR ⟨a j, ha j⟩
          let g' : M.ops (Fintype.card (SA.rel R)) hcardR :=
            ⟨minor g.1 ρ, M.minor_mem hm hcardR g.2 ρ⟩
          refine ⟨hcardR, g', fun i ↦ ?_⟩
          ext x
          change g.1 (fun j ↦ x (eD (a j i))) =
            g.1 (fun j ↦ x (eD ((eR.symm (eR ⟨a j, ha j⟩)).1 i)))
          refine congrArg g.1 (funext fun j ↦ ?_)
          rw [eR.symm_apply_apply]⟩
  refine ⟨⟨ξFun, fun hm hn g π ↦ ?_⟩⟩
  ext a x
  rfl

/-! ### Local Consistency Helpers -/

/-- If `I → S`, then `I ≤_k S` for every `k` (Section 3.1, `main.tex:714-717`). -/
theorem HasHom.kConsistent {σ : RelSignature} {V D : Type*} [Fintype V]
    {I : RelStructure σ V} {S : RelStructure σ D} (h : HasHom I S) (k : ℕ) :
    KConsistent I S k := by
  classical
  rcases h with ⟨f⟩
  let H : Set (V → Option D) :=
    {g | (partialDom g).card ≤ k ∧ ∀ x a, g x = some a → f x = a}
  refine ⟨H, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun _ ↦ none, ?_, ?_⟩
    · simp
    · intro _ _ h; cases h
  · rintro g ⟨_, hg⟩ R t s ht hts
    have hft : f.toFun ∘ t = s := by
      ext i
      exact hg (t i) (s i) (hts i)
    rw [← hft]
    exact f.map_rel R t ht
  · rintro g ⟨hcard, hg⟩ X
    refine ⟨?_, ?_⟩
    · exact le_trans (Finset.card_le_card fun _ hx ↦ (mem_partialDom_restrictPartial.mp hx).2) hcard
    · exact fun x a hxa ↦ hg x a (restrictPartial_eq_some_iff.mp hxa).2
  · rintro g ⟨_, hg⟩ hcard x hx
    refine ⟨f x, ?_, ?_⟩
    · have hdom : partialDom (updatePartial g x (f x)) = insert x (partialDom g) := by
        ext y
        simp only [mem_partialDom, Finset.mem_insert]
        by_cases hyx : y = x
        · subst hyx; simp
        · simp [updatePartial_of_ne g hyx, hyx]
      rw [hdom, Finset.card_insert_of_notMem]
      · omega
      · rw [mem_partialDom, hx]; simp
    · intro y a hya
      by_cases hyx : y = x
      · subst hyx
        simp only [updatePartial_self, Option.some.injEq] at hya
        exact hya
      · rw [updatePartial_of_ne g hyx] at hya
        exact hg y a hya

/-- Extending a partial map in a `k`-strategy over any finite set `X` with `|dom(h) ∪ X| ≤ k`. -/
theorem IsKStrategy.extend_finset {σ : RelSignature} {V D : Type*} [Fintype V] [DecidableEq V]
    {I : RelStructure σ V} {S : RelStructure σ D} {k : ℕ} {H : Set (V → Option D)}
    (hH : IsKStrategy I S k H) {h : V → Option D} (hh : h ∈ H)
    (X : Finset V) (hcard : (partialDom h ∪ X).card ≤ k) :
    ∃ h' ∈ H, ExtendsPartial h h' ∧ partialDom h' = partialDom h ∪ X := by
  classical
  induction X using Finset.induction_on generalizing h with
  | empty =>
    exact ⟨h, hh, fun _ _ hx ↦ hx, by simp⟩
  | @insert x s hxs ih =>
    have hsub : partialDom h ∪ s ⊆ partialDom h ∪ insert x s :=
      Finset.union_subset_union_right (Finset.subset_insert x s)
    obtain ⟨h1, hh1, hext1, hdom1⟩ := ih hh ((Finset.card_le_card hsub).trans hcard)
    by_cases hx : x ∈ partialDom h1
    · refine ⟨h1, hh1, hext1, ?_⟩
      rw [hdom1] at hx ⊢
      ext y
      simp only [Finset.mem_union, Finset.mem_insert] at hx ⊢
      constructor
      · rintro (h1 | h2)
        · exact Or.inl h1
        · exact Or.inr (Or.inr h2)
      · rintro (h1 | rfl | h2)
        · exact Or.inl h1
        · exact hx
        · exact Or.inr h2
    · have hxnone : h1 x = none := by
        rw [mem_partialDom] at hx
        cases h1x : h1 x with
        | none => rfl
        | some a => simp [h1x] at hx
      have hlt : (partialDom h1).card < k := by
        have hss : partialDom h1 ⊂ partialDom h ∪ insert x s := by
          rw [hdom1]
          refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub, ?_⟩
          intro heq
          have : x ∈ partialDom h ∪ s :=
            heq ▸ Finset.mem_union_right _ (Finset.mem_insert_self _ _)
          exact hx (hdom1 ▸ this)
        exact lt_of_lt_of_le (Finset.card_lt_card hss) hcard
      obtain ⟨a, ha⟩ := hH.extend_mem h1 hh1 hlt x hxnone
      refine ⟨updatePartial h1 x a, ha, ?_, ?_⟩
      · intro y b hyb
        have h1y := hext1 y b hyb
        by_cases hyx : y = x
        · subst hyx; rw [hxnone] at h1y; cases h1y
        · rw [updatePartial_of_ne h1 hyx]; exact h1y
      · ext y
        simp only [mem_partialDom, Finset.mem_union, Finset.mem_insert]
        by_cases hyx : y = x
        · subst hyx; simp
        · rw [updatePartial_of_ne h1 hyx]
          have h1y : (h1 y).isSome ↔ y ∈ partialDom h ∪ s := by
            rw [← mem_partialDom, hdom1]
          rw [h1y, Finset.mem_union]
          simp [hyx, mem_partialDom]

/-- The empty partial map belongs to every `k`-strategy. -/
theorem IsKStrategy.empty_mem {σ : RelSignature} {V D : Type*} [Fintype V]
    {I : RelStructure σ V} {S : RelStructure σ D} {k : ℕ} {H : Set (V → Option D)}
    (hH : IsKStrategy I S k H) : (fun _ : V ↦ (none : Option D)) ∈ H := by
  classical
  rcases hH.nonempty with ⟨h, hh⟩
  rw [← restrictPartial_empty h]
  exact hH.restrict_mem h hh ∅

/-- If `I ≤_k S` and `|V| ≤ k`, then `I → S`. -/
theorem KConsistent.hasHom_of_card_le {σ : RelSignature} {V D : Type*} [Fintype V]
    {I : RelStructure σ V} {S : RelStructure σ D} {k : ℕ}
    (hcons : KConsistent I S k) (hcard : Fintype.card V ≤ k) : HasHom I S := by
  classical
  rcases hcons with ⟨H, hH⟩
  have hemp := hH.empty_mem
  obtain ⟨h, hh, _, hdom⟩ := hH.extend_finset hemp Finset.univ (by simpa using hcard)
  have htot : ∀ x : V, ∃ a : D, h x = some a := fun x ↦ by
    have hx : x ∈ partialDom h := by rw [hdom]; simp
    rw [mem_partialDom] at hx
    exact Option.isSome_iff_exists.mp hx
  choose f hf using htot
  refine ⟨⟨f, fun R t ht ↦ ?_⟩⟩
  exact hH.isPartialHom h hh R t (f ∘ t) ht (fun i ↦ hf (t i))

/-- Every PCSP template `(S, T)` with `S → T` is solvable in width `k(n) = n`
(Section 3.1, `main.tex:745-746`). -/
theorem hasWidth_id {σ : RelSignature} {D₁ D₂ : Type*}
    {S : RelStructure σ D₁} {T : RelStructure σ D₂} (hST : HasHom S T) :
    HasWidth S T _root_.id := by
  intro n I hcons
  exact (hcons.hasHom_of_card_le (by simp)).trans hST

/-- `k`-consistency passes to induced substructures. -/
theorem KConsistent.induce {σ : RelSignature} {V D : Type*} [Fintype V]
    {I : RelStructure σ V} {S : RelStructure σ D} {k : ℕ}
    (hcons : KConsistent I S k) (X : Set V) [Fintype X] :
    KConsistent (I.induce X) S k := by
  classical
  rcases hcons with ⟨H, hH⟩
  let lift : (X → Option D) → (V → Option D) :=
    fun g v ↦ if hv : v ∈ X then g ⟨v, hv⟩ else none
  let H' : Set (X → Option D) := {g | lift g ∈ H}
  have hcard_lift : ∀ g : X → Option D, (partialDom (lift g)).card = (partialDom g).card := by
    intro g
    refine Finset.card_bij (fun (v : V) (hv : v ∈ partialDom (lift g)) ↦
        ⟨v, by
          rw [mem_partialDom] at hv
          by_contra hnv
          simp [lift, hnv] at hv⟩) ?_ ?_ ?_
    · intro v hv
      rw [mem_partialDom] at hv ⊢
      have hvX : v ∈ X := by
        by_contra hnv; simp [lift, hnv] at hv
      simpa [lift, hvX] using hv
    · intro _ _ _ _ h; exact congrArg Subtype.val h
    · intro ⟨v, hvX⟩ hv
      refine ⟨v, ?_, rfl⟩
      rw [mem_partialDom] at hv ⊢
      simpa [lift, hvX] using hv
  refine ⟨H', ?_, ?_, ?_, ?_⟩
  · refine ⟨fun _ ↦ none, ?_⟩
    have heq : lift (fun _ ↦ none) = fun _ ↦ none := by ext v; simp [lift]
    rw [Set.mem_ofPred_eq, heq]
    exact hH.empty_mem
  · intro g hg R t s ht hts
    exact hH.isPartialHom (lift g) hg R (Subtype.val ∘ t) s ht fun i ↦ by
      simpa [lift, (t i).2] using hts i
  · intro g hg Y
    have heq : lift (restrictPartial g Y) = restrictPartial (lift g) (Subtype.val '' Y) := by
      funext v
      by_cases hv : v ∈ X
      · by_cases hvY : (⟨v, hv⟩ : X) ∈ Y
        · have hmem : v ∈ Subtype.val '' Y := ⟨⟨v, hv⟩, hvY, rfl⟩
          rw [restrictPartial_of_mem _ hmem]
          simp only [lift, hv, dite_true, restrictPartial_of_mem _ hvY]
        · have hnot : v ∉ Subtype.val '' Y := by
            rintro ⟨⟨w, hw⟩, hwY, rfl⟩; exact hvY hwY
          rw [restrictPartial_of_notMem _ hnot]
          simp only [lift, hv, dite_true, restrictPartial_of_notMem _ hvY]
      · have hnot : v ∉ Subtype.val '' Y := by
          rintro ⟨⟨w, hw⟩, _, rfl⟩; exact hv hw
        rw [restrictPartial_of_notMem _ hnot]
        simp [lift, hv]
    rw [Set.mem_ofPred_eq, heq]
    exact hH.restrict_mem (lift g) hg (Subtype.val '' Y)
  · intro g hg hcard x hx
    have hcard' : (partialDom (lift g)).card < k := by rw [hcard_lift]; exact hcard
    have hx' : lift g x.1 = none := by simpa [lift, x.2] using hx
    obtain ⟨a, ha⟩ := hH.extend_mem (lift g) hg hcard' x.1 hx'
    refine ⟨a, ?_⟩
    have hupd : lift (updatePartial g x a) = updatePartial (lift g) x.1 a := by
      ext v
      by_cases hvx : v = x.1
      · subst hvx; simp [lift, x.2]
      · rw [updatePartial_of_ne _ hvx]
        simp only [lift]
        split_ifs with hvX
        · have hne : (⟨v, hvX⟩ : X) ≠ x := fun h ↦ hvx (congrArg Subtype.val h)
          rw [updatePartial_of_ne _ hne]
        · rfl
    rw [Set.mem_ofPred_eq, hupd]
    exact ha

/-! ### Majority Polymorphism Implies Width 3 (Baker-Pixley / Example 2) -/

/-- Coordinatewise application of a ternary operation `φ` to three partial maps sharing the same
domain. -/
private def majorityPartial {V D : Type*} (φ : (Fin 3 → D) → D)
    (h₁ h₂ h₃ : V → Option D) : V → Option D :=
  fun x ↦
    match h₁ x, h₂ x, h₃ x with
    | some a₁, some a₂, some a₃ => some (φ ![a₁, a₂, a₃])
    | _, _, _ => none

private theorem partialDom_majorityPartial {V D : Type*} [Fintype V]
    (φ : (Fin 3 → D) → D) {h₁ h₂ h₃ : V → Option D}
    (h12 : partialDom h₁ = partialDom h₂) (h23 : partialDom h₂ = partialDom h₃) :
    partialDom (majorityPartial φ h₁ h₂ h₃) = partialDom h₁ := by
  ext x
  simp only [mem_partialDom, majorityPartial]
  have hx2 : (h₁ x).isSome ↔ (h₂ x).isSome := by
    rw [← mem_partialDom, h12, mem_partialDom]
  have hx3 : (h₂ x).isSome ↔ (h₃ x).isSome := by
    rw [← mem_partialDom, h23, mem_partialDom]
  cases ha₁ : h₁ x <;> cases ha₂ : h₂ x <;> cases ha₃ : h₃ x <;>
    simp_all

/-- Any finite relational structure with relations of arity at most `2` that admits a majority
polymorphism has width `3`. -/
theorem hasWidth_three_of_majority {σ : RelSignature} {D : Type*}
    (S : RelStructure σ D) (harity : ∀ R : σ.Sym, σ.arity R ≤ 2)
    (φ : (Fin 3 → D) → D) (hmaj : IsMajority φ) (hpol : IsPCSPPolymorphism S S φ) :
    HasWidth S S (fun _ ↦ 3) := by
  classical
  intro n I hcons
  -- Take the maximal 3-strategy `Hstar` (union of all 3-strategies on `I` and `S`).
  let Hstar : Set (Fin n → Option D) := {h | ∃ H, IsKStrategy I S 3 H ∧ h ∈ H}
  have hStar : IsKStrategy I S 3 Hstar := by
    rcases hcons with ⟨H0, hH0⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rcases hH0.nonempty with ⟨h, hh⟩
      exact ⟨h, H0, hH0, hh⟩
    · rintro h ⟨H, hH, hh⟩
      exact hH.isPartialHom h hh
    · rintro h ⟨H, hH, hh⟩ X
      exact ⟨H, hH, hH.restrict_mem h hh X⟩
    · rintro h ⟨H, hH, hh⟩ hcard x hx
      obtain ⟨a, ha⟩ := hH.extend_mem h hh hcard x hx
      exact ⟨a, H, hH, ha⟩
  -- Closure of `Hstar` under coordinatewise `φ` on same-domain triples.
  have hStar_maj : ∀ {h₁ h₂ h₃ : Fin n → Option D},
      h₁ ∈ Hstar → h₂ ∈ Hstar → h₃ ∈ Hstar →
      partialDom h₁ = partialDom h₂ → partialDom h₂ = partialDom h₃ →
      majorityPartial φ h₁ h₂ h₃ ∈ Hstar := by
    let H' : Set (Fin n → Option D) :=
      {h | ∃ h₁ h₂ h₃, h₁ ∈ Hstar ∧ h₂ ∈ Hstar ∧ h₃ ∈ Hstar ∧
        partialDom h₁ = partialDom h₂ ∧ partialDom h₂ = partialDom h₃ ∧
        h = majorityPartial φ h₁ h₂ h₃}
    have hH' : IsKStrategy I S 3 H' := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · rcases hStar.nonempty with ⟨h, hh⟩
        exact ⟨majorityPartial φ h h h, h, h, h, hh, hh, hh, rfl, rfl, rfl⟩
      · rintro _ ⟨h₁, h₂, h₃, hh₁, hh₂, hh₃, h12, h23, rfl⟩ R t s ht hts
        have hget : ∀ i : Fin (σ.arity R), ∃ a₁ a₂ a₃ : D,
            h₁ (t i) = some a₁ ∧ h₂ (t i) = some a₂ ∧ h₃ (t i) = some a₃ ∧
            φ ![a₁, a₂, a₃] = s i := by
          intro i
          have hi := hts i
          simp only [majorityPartial] at hi
          cases ha₁ : h₁ (t i) with
          | none => simp [ha₁] at hi
          | some a₁ =>
            cases ha₂ : h₂ (t i) with
            | none => simp [ha₁, ha₂] at hi
            | some a₂ =>
              cases ha₃ : h₃ (t i) with
              | none => simp [ha₁, ha₂, ha₃] at hi
              | some a₃ =>
                simp only [ha₁, ha₂, ha₃, Option.some.injEq] at hi
                exact ⟨a₁, a₂, a₃, rfl, rfl, rfl, hi⟩
        choose a₁ a₂ a₃ ha₁ ha₂ ha₃ hφs using hget
        have h1R : a₁ ∈ S.rel R := hStar.isPartialHom h₁ hh₁ R t a₁ ht ha₁
        have h2R : a₂ ∈ S.rel R := hStar.isPartialHom h₂ hh₂ R t a₂ ht ha₂
        have h3R : a₃ ∈ S.rel R := hStar.isPartialHom h₃ hh₃ R t a₃ ht ha₃
        have hp := hpol R ![a₁, a₂, a₃] (fun j ↦ by fin_cases j <;> assumption)
        convert hp using 1
        ext i
        rw [← hφs i]
        congr 1
        ext j
        fin_cases j <;> rfl
      · rintro _ ⟨h₁, h₂, h₃, hh₁, hh₂, hh₃, h12, h23, rfl⟩ X
        refine ⟨restrictPartial h₁ X, restrictPartial h₂ X, restrictPartial h₃ X,
          hStar.restrict_mem h₁ hh₁ X, hStar.restrict_mem h₂ hh₂ X,
          hStar.restrict_mem h₃ hh₃ X, ?_, ?_, ?_⟩
        · ext x
          rw [mem_partialDom_restrictPartial, mem_partialDom_restrictPartial, h12]
        · ext x
          rw [mem_partialDom_restrictPartial, mem_partialDom_restrictPartial, h23]
        · funext x
          by_cases hx : x ∈ X
          · simp only [restrictPartial_of_mem _ hx, majorityPartial]
          · simp only [restrictPartial_of_notMem _ hx, majorityPartial]
      · rintro _ ⟨h₁, h₂, h₃, hh₁, hh₂, hh₃, h12, h23, rfl⟩ hcard x hx
        have hdom : partialDom (majorityPartial φ h₁ h₂ h₃) = partialDom h₁ :=
          partialDom_majorityPartial φ h12 h23
        rw [hdom] at hcard
        have hx1 : h₁ x = none := by
          have : x ∉ partialDom h₁ := by
            rw [← hdom, mem_partialDom, hx]; simp
          rw [mem_partialDom] at this
          cases h1x : h₁ x with
          | none => rfl
          | some a => simp [h1x] at this
        have hx2 : h₂ x = none := by
          have : x ∉ partialDom h₂ := by
            rw [← h12, mem_partialDom, hx1]; simp
          rw [mem_partialDom] at this
          cases h2x : h₂ x with
          | none => rfl
          | some a => simp [h2x] at this
        have hx3 : h₃ x = none := by
          have : x ∉ partialDom h₃ := by
            rw [← h23, ← h12, mem_partialDom, hx1]; simp
          rw [mem_partialDom] at this
          cases h3x : h₃ x with
          | none => rfl
          | some a => simp [h3x] at this
        obtain ⟨a₁, ha₁⟩ := hStar.extend_mem h₁ hh₁ hcard x hx1
        obtain ⟨a₂, ha₂⟩ := hStar.extend_mem h₂ hh₂ (h12 ▸ hcard) x hx2
        obtain ⟨a₃, ha₃⟩ := hStar.extend_mem h₃ hh₃ (h23 ▸ h12 ▸ hcard) x hx3
        refine ⟨φ ![a₁, a₂, a₃],
          updatePartial h₁ x a₁, updatePartial h₂ x a₂, updatePartial h₃ x a₃,
          ha₁, ha₂, ha₃, ?_, ?_, ?_⟩
        · ext y
          by_cases hyx : y = x
          · subst hyx; simp [mem_partialDom]
          · rw [mem_partialDom, mem_partialDom, updatePartial_of_ne _ hyx,
              updatePartial_of_ne _ hyx, ← mem_partialDom, ← mem_partialDom, h12]
        · ext y
          by_cases hyx : y = x
          · subst hyx; simp [mem_partialDom]
          · rw [mem_partialDom, mem_partialDom, updatePartial_of_ne _ hyx,
              updatePartial_of_ne _ hyx, ← mem_partialDom, ← mem_partialDom, h23]
        · ext y
          by_cases hyx : y = x
          · subst hyx; simp [majorityPartial]
          · simp [majorityPartial, updatePartial_of_ne _ hyx]
    intro h₁ h₂ h₃ hh₁ hh₂ hh₃ h12 h23
    exact ⟨H', hH', h₁, h₂, h₃, hh₁, hh₂, hh₃, h12, h23, rfl⟩
  let singMap (u : Fin n) (a : D) : Fin n → Option D :=
    updatePartial (fun _ ↦ none) u a
  let pairMap (u : Fin n) (a : D) (v : Fin n) (b : D) : Fin n → Option D :=
    updatePartial (singMap u a) v b
  have hsing_dom : ∀ u a, partialDom (singMap u a) = {u} := fun u a ↦ by
    ext x
    simp only [mem_partialDom, singMap, Finset.mem_singleton]
    by_cases hxu : x = u
    · subst hxu; simp
    · simp [updatePartial_of_ne _ hxu, hxu]
  have hpair_dom : ∀ {u v : Fin n} (_ : u ≠ v) (a b : D),
      partialDom (pairMap u a v b) = {u, v} := fun {u v} _ a b ↦ by
    ext x
    simp only [mem_partialDom, pairMap, singMap, Finset.mem_insert, Finset.mem_singleton]
    by_cases hxv : x = v
    · subst hxv; simp
    · rw [updatePartial_of_ne _ hxv]
      by_cases hxu : x = u
      · subst hxu; simp
      · simp [updatePartial_of_ne _ hxu, hxu, hxv]
  have hpair_symm : ∀ {u v : Fin n} (huv : u ≠ v) (a b : D),
      pairMap u a v b = pairMap v b u a := fun {u v} huv a b ↦ by
    ext x
    by_cases hxu : x = u
    · subst hxu; simp [pairMap, singMap, updatePartial_of_ne _ huv]
    · by_cases hxv : x = v
      · subst hxv; simp [pairMap, singMap, updatePartial_of_ne _ huv.symm]
      · simp [pairMap, singMap, updatePartial_of_ne _ hxu, updatePartial_of_ne _ hxv]
  -- Helly-style extension lemma using majority.
  have hextend : ∀ (Y : Finset (Fin n)) (w : Fin n), w ∉ Y →
      ∀ (g : Fin n → D),
        (∀ y ∈ Y, singMap y (g y) ∈ Hstar) →
        (∀ y₁ ∈ Y, ∀ y₂ ∈ Y, y₁ ≠ y₂ → pairMap y₁ (g y₁) y₂ (g y₂) ∈ Hstar) →
        ∃ c : D, singMap w c ∈ Hstar ∧ ∀ y ∈ Y, pairMap y (g y) w c ∈ Hstar := by
    intro Y
    induction Y using Finset.strongInduction with
    | H Y ih =>
      intro w hw g hsing hpair
      by_cases hle2 : Y.card ≤ 2
      · -- Obtain `h ∈ Hstar` with `dom(h) = Y` matching `g` on `Y`.
        have hY : ∃ h ∈ Hstar, partialDom h = Y ∧ ∀ y ∈ Y, h y = some (g y) := by
          rcases Nat.le_succ_iff.mp hle2 with hle1 | h2
          · rcases Nat.le_succ_iff.mp hle1 with h0 | h1
            · have hY0 : Y = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h0)
              subst hY0
              exact ⟨fun _ ↦ none, hStar.empty_mem, by simp, by simp⟩
            · rcases Finset.card_eq_one.mp h1 with ⟨y₁, rfl⟩
              refine ⟨singMap y₁ (g y₁), hsing y₁ (Finset.mem_singleton_self _), hsing_dom _ _, ?_⟩
              intro y hy
              rw [Finset.mem_singleton.mp hy]
              simp [singMap]
          · rcases Finset.card_eq_two.mp h2 with ⟨y₁, y₂, h12, rfl⟩
            refine ⟨pairMap y₁ (g y₁) y₂ (g y₂),
              hpair y₁ (by simp) y₂ (by simp) h12, hpair_dom h12 _ _, ?_⟩
            intro y hy
            rcases Finset.mem_insert.mp hy with rfl | hy2
            · simp [pairMap, singMap, updatePartial_of_ne _ h12]
            · rw [Finset.mem_singleton.mp hy2]; simp [pairMap]
        obtain ⟨h, hh, hdomh, hvalh⟩ := hY
        have hlt3 : (partialDom h).card < 3 := by rw [hdomh]; omega
        have hwnone : h w = none := by
          have : w ∉ partialDom h := by rw [hdomh]; exact hw
          rw [mem_partialDom] at this
          cases hwx : h w with
          | none => rfl
          | some a => simp [hwx] at this
        obtain ⟨c, hc⟩ := hStar.extend_mem h hh hlt3 w hwnone
        refine ⟨c, ?_, ?_⟩
        · have hres := hStar.restrict_mem (updatePartial h w c) hc {w}
          convert hres using 1
          funext x
          by_cases hxw : x = w
          · subst hxw
            rw [restrictPartial_of_mem _ (Set.mem_singleton _)]
            simp [singMap]
          · rw [restrictPartial_of_notMem _ (Set.mem_singleton_iff.not.mpr hxw)]
            simp [singMap, updatePartial_of_ne _ hxw]
        · intro y hy
          have hyw : y ≠ w := fun h ↦ hw (h ▸ hy)
          have hres := hStar.restrict_mem (updatePartial h w c) hc {y, w}
          convert hres using 1
          funext x
          by_cases hxw : x = w
          · subst hxw
            rw [restrictPartial_of_mem _ (by simp)]
            simp [pairMap]
          · by_cases hxy : x = y
            · subst hxy
              rw [restrictPartial_of_mem _ (by simp)]
              simp [pairMap, singMap, updatePartial_of_ne _ hyw, hvalh x hy]
            · rw [restrictPartial_of_notMem _ (by simp [hxy, hxw])]
              simp [pairMap, singMap, updatePartial_of_ne _ hxw, updatePartial_of_ne _ hxy]
      · -- `Y.card ≥ 3`: pick 3 distinct elements `y₁, y₂, y₃ ∈ Y` and combine via `φ`.
        obtain ⟨y₁, hy₁⟩ := Finset.card_pos.mp (by omega : 0 < Y.card)
        obtain ⟨y₂, hy₂⟩ := Finset.card_pos.mp
          (by rw [Finset.card_erase_of_mem hy₁]; omega : 0 < (Y.erase y₁).card)
        obtain ⟨y₃, hy₃⟩ := Finset.card_pos.mp
          (by rw [Finset.card_erase_of_mem hy₂, Finset.card_erase_of_mem hy₁]; omega :
            0 < ((Y.erase y₁).erase y₂).card)
        have h12 : y₂ ≠ y₁ := (Finset.mem_erase.mp hy₂).1
        have hy₂Y : y₂ ∈ Y := (Finset.mem_erase.mp hy₂).2
        have h32 : y₃ ≠ y₂ := (Finset.mem_erase.mp hy₃).1
        have h31 : y₃ ≠ y₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hy₃).2).1
        have hy₃Y : y₃ ∈ Y := (Finset.mem_erase.mp (Finset.mem_erase.mp hy₃).2).2
        have sub_call : ∀ y₀ ∈ Y,
            ∃ c : D, singMap w c ∈ Hstar ∧ ∀ y ∈ Y.erase y₀, pairMap y (g y) w c ∈ Hstar := by
          intro y₀ hy₀
          exact ih (Y.erase y₀) (Finset.erase_ssubset hy₀) w
            (fun h ↦ hw (Finset.mem_of_mem_erase h)) g
            (fun y hy ↦ hsing y (Finset.mem_of_mem_erase hy))
            (fun u hu v hv huv ↦ hpair u (Finset.mem_of_mem_erase hu) v
              (Finset.mem_of_mem_erase hv) huv)
        obtain ⟨c₁, hc₁s, hc₁⟩ := sub_call y₁ hy₁
        obtain ⟨c₂, hc₂s, hc₂⟩ := sub_call y₂ hy₂Y
        obtain ⟨c₃, hc₃s, hc₃⟩ := sub_call y₃ hy₃Y
        refine ⟨φ ![c₁, c₂, c₃], ?_, ?_⟩
        · have hmajS := hStar_maj hc₁s hc₂s hc₃s
            (by rw [hsing_dom, hsing_dom]) (by rw [hsing_dom, hsing_dom])
          convert hmajS using 1
          ext x
          by_cases hxw : x = w
          · subst hxw; simp [singMap, majorityPartial]
          · simp [singMap, majorityPartial, updatePartial_of_ne _ hxw]
        · intro y hy
          have hyw : y ≠ w := fun h ↦ hw (h ▸ hy)
          have hpair_of_three : ∀ (a₁ a₂ a₃ : D),
              pairMap y a₁ w c₁ ∈ Hstar → pairMap y a₂ w c₂ ∈ Hstar →
              pairMap y a₃ w c₃ ∈ Hstar → φ ![a₁, a₂, a₃] = g y →
              pairMap y (g y) w (φ ![c₁, c₂, c₃]) ∈ Hstar := by
            intro a₁ a₂ a₃ hp₁ hp₂ hp₃ hφa
            have hm := hStar_maj hp₁ hp₂ hp₃
              (by rw [hpair_dom hyw, hpair_dom hyw]) (by rw [hpair_dom hyw, hpair_dom hyw])
            convert hm using 1
            ext x
            by_cases hxw : x = w
            · subst hxw; simp [pairMap, majorityPartial]
            · by_cases hxy : x = y
              · subst hxy
                simp [pairMap, singMap, majorityPartial, updatePartial_of_ne _ hyw, hφa]
              · simp [pairMap, singMap, majorityPartial, updatePartial_of_ne _ hxw,
                  updatePartial_of_ne _ hxy]
          have hext_sing : ∀ {c : D}, singMap w c ∈ Hstar → ∃ b : D, pairMap y b w c ∈ Hstar := by
            intro c hc
            have hlt : (partialDom (singMap w c)).card < 3 := by rw [hsing_dom]; simp
            have hnone : singMap w c y = none := by simp [singMap, updatePartial_of_ne _ hyw]
            obtain ⟨b, hb⟩ := hStar.extend_mem (singMap w c) hc hlt y hnone
            refine ⟨b, ?_⟩
            convert hb using 1
            ext x
            by_cases hxw : x = w
            · subst hxw; simp [pairMap, singMap, updatePartial_of_ne _ hyw.symm]
            · by_cases hxy : x = y
              · subst hxy; simp [pairMap, singMap, updatePartial_of_ne _ hyw]
              · simp [pairMap, singMap, updatePartial_of_ne _ hxw, updatePartial_of_ne _ hxy]
          by_cases hyeq1 : y = y₁
          · subst hyeq1
            obtain ⟨b₁, hb₁⟩ := hext_sing hc₁s
            exact hpair_of_three b₁ (g y) (g y) hb₁
              (hc₂ y (Finset.mem_erase.mpr ⟨h12.symm, hy₁⟩))
              (hc₃ y (Finset.mem_erase.mpr ⟨h31.symm, hy₁⟩))
              (hmaj (g y) b₁).1
          · by_cases hyeq2 : y = y₂
            · subst hyeq2
              obtain ⟨b₂, hb₂⟩ := hext_sing hc₂s
              exact hpair_of_three (g y) b₂ (g y)
                (hc₁ y (Finset.mem_erase.mpr ⟨h12, hy₂Y⟩))
                hb₂
                (hc₃ y (Finset.mem_erase.mpr ⟨h32.symm, hy₂Y⟩))
                (hmaj (g y) b₂).2.1
            · by_cases hyeq3 : y = y₃
              · subst hyeq3
                obtain ⟨b₃, hb₃⟩ := hext_sing hc₃s
                exact hpair_of_three (g y) (g y) b₃
                  (hc₁ y (Finset.mem_erase.mpr ⟨h31, hy₃Y⟩))
                  (hc₂ y (Finset.mem_erase.mpr ⟨h32, hy₃Y⟩))
                  hb₃
                  (hmaj (g y) b₃).2.2
              · exact hpair_of_three (g y) (g y) (g y)
                  (hc₁ y (Finset.mem_erase.mpr ⟨hyeq1, hy⟩))
                  (hc₂ y (Finset.mem_erase.mpr ⟨hyeq2, hy⟩))
                  (hc₃ y (Finset.mem_erase.mpr ⟨hyeq3, hy⟩))
                  (hmaj (g y) (g y)).1
  -- Build a total map on `Finset.univ` by induction on `X : Finset (Fin n)`.
  have hbuild : ∀ X : Finset (Fin n),
      ∃ g : Fin n → D,
        (∀ y ∈ X, singMap y (g y) ∈ Hstar) ∧
        (∀ y₁ ∈ X, ∀ y₂ ∈ X, y₁ ≠ y₂ → pairMap y₁ (g y₁) y₂ (g y₂) ∈ Hstar) := by
    intro X
    induction X using Finset.induction_on with
    | empty =>
      rcases eq_or_ne n 0 with rfl | hn0
      · exact ⟨fun x ↦ Fin.elim0 x, by simp, by simp⟩
      · have hemp := hStar.empty_mem
        have hlt : (partialDom (fun _ : Fin n ↦ (none : Option D))).card < 3 := by
          simp
        obtain ⟨d0, _⟩ := hStar.extend_mem _ hemp hlt ⟨0, Nat.pos_of_ne_zero hn0⟩ rfl
        exact ⟨fun _ ↦ d0, by simp, by simp⟩
    | @insert w Y hw ih =>
      obtain ⟨g, hsing, hpair⟩ := ih
      obtain ⟨c, hcw, hcY⟩ := hextend Y w hw g hsing hpair
      refine ⟨Function.update g w c, ?_, ?_⟩
      · intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hyY
        · simpa using hcw
        · have hyw : y ≠ w := fun h ↦ hw (h ▸ hyY)
          simpa [Function.update_of_ne hyw] using hsing y hyY
      · intro y₁ hy₁ y₂ hy₂ hne
        rcases Finset.mem_insert.mp hy₁ with rfl | hy₁Y <;>
          rcases Finset.mem_insert.mp hy₂ with rfl | hy₂Y
        · exact False.elim (hne rfl)
        · have h2w : y₂ ≠ y₁ := hne.symm
          rw [Function.update_self, Function.update_of_ne h2w, hpair_symm hne]
          exact hcY y₂ hy₂Y
        · have h1w : y₁ ≠ y₂ := hne
          rw [Function.update_of_ne h1w, Function.update_self]
          exact hcY y₁ hy₁Y
        · have h1w : y₁ ≠ w := fun h ↦ hw (h ▸ hy₁Y)
          have h2w : y₂ ≠ w := fun h ↦ hw (h ▸ hy₂Y)
          rw [Function.update_of_ne h1w, Function.update_of_ne h2w]
          exact hpair y₁ hy₁Y y₂ hy₂Y hne
  obtain ⟨g, hsing, hpair⟩ := hbuild Finset.univ
  refine ⟨⟨g, fun R t ht ↦ ?_⟩⟩
  have hr := harity R
  rcases (show σ.arity R = 0 ∨ σ.arity R = 1 ∨ σ.arity R = 2 by omega) with hR | hR | hR
  · -- Arity 0: empty partial map preserves every nullary tuple.
    have h0 := hStar.isPartialHom (fun _ ↦ none) hStar.empty_mem R t (g ∘ t) ht
    exact h0 fun i ↦ Fin.elim0 (hR ▸ i)
  · -- Arity 1: singleton partial map preserves `t`.
    let i0 : Fin (σ.arity R) := ⟨0, by omega⟩
    have h1 := hStar.isPartialHom (singMap (t i0) (g (t i0))) (hsing (t i0) (Finset.mem_univ _))
      R t (g ∘ t) ht
    refine h1 fun i ↦ ?_
    have hi : i = i0 := Fin.ext (by omega)
    subst hi
    simp [singMap]
  · -- Arity 2: either `t 0 = t 1` (singleton map) or `t 0 ≠ t 1` (pair map).
    let i0 : Fin (σ.arity R) := ⟨0, by omega⟩
    let i1 : Fin (σ.arity R) := ⟨1, by omega⟩
    by_cases heq : t i0 = t i1
    · refine hStar.isPartialHom (singMap (t i0) (g (t i0))) (hsing (t i0) (Finset.mem_univ _))
        R t (g ∘ t) ht fun i ↦ ?_
      have hi : i = i0 ∨ i = i1 := by
        have hlt := i.2
        rcases (show i.1 = 0 ∨ i.1 = 1 by omega) with h | h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Fin.ext h)
      rcases hi with rfl | rfl
      · simp [singMap]
      · rw [heq]; simp [singMap]
    · refine hStar.isPartialHom (pairMap (t i0) (g (t i0)) (t i1) (g (t i1)))
        (hpair (t i0) (Finset.mem_univ _) (t i1) (Finset.mem_univ _) heq)
        R t (g ∘ t) ht fun i ↦ ?_
      have hi : i = i0 ∨ i = i1 := by
        have hlt := i.2
        rcases (show i.1 = 0 ∨ i.1 = 1 by omega) with h | h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Fin.ext h)
      rcases hi with rfl | rfl
      · simp [pairMap, singMap, updatePartial_of_ne _ heq]
      · simp [pairMap]

/-- **Example 2 (`ex:majority`, `main.tex:771-797`)**: The complete graph `K_2` admits a majority
polymorphism and therefore has width `3`. -/
theorem completeGraphTwo_hasWidth_three :
    HasWidth (completeGraphStruct 2) (completeGraphStruct 2) (fun _ ↦ 3) := by
  let maj : (Fin 3 → Fin 2) → Fin 2 := fun a ↦ if a 0 = a 1 then a 0 else a 2
  refine hasWidth_three_of_majority (completeGraphStruct 2) (fun _ ↦ le_rfl) maj ?_ ?_
  · intro x y
    refine ⟨?_, ?_, ?_⟩
    · simp only [maj, Matrix.cons_val_zero, Matrix.cons_val_one]
      split_ifs with h <;> simp [h]
    · simp only [maj, Matrix.cons_val_zero, Matrix.cons_val_one]
      split_ifs with h <;> simp [h]
    · simp [maj]
  · intro ⟨⟩ a ha
    rw [mem_completeGraphStruct_rel]
    have h0 := mem_completeGraphStruct_rel.mp (ha 0)
    have h1 := mem_completeGraphStruct_rel.mp (ha 1)
    have h2 := mem_completeGraphStruct_rel.mp (ha 2)
    have hfin2 : ∀ u v : Fin 2, u ≠ v → (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) := by decide
    simp only [maj]
    rcases hfin2 _ _ h0 with ⟨h00, h01⟩ | ⟨h00, h01⟩ <;>
      rcases hfin2 _ _ h1 with ⟨h10, h11⟩ | ⟨h10, h11⟩ <;>
      rcases hfin2 _ _ h2 with ⟨h20, h21⟩ | ⟨h20, h21⟩ <;>
      simp [h00, h01, h10, h11, h20, h21]

end Papers.arxiv_2107_05886

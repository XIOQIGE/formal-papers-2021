module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Hofman, Jakub Różycki, "Linear
   equations for unordered data vectors in $[D]^k\to{}Z^d$", arXiv:2109.03025,
   https://arxiv.org/abs/2109.03025, DOI: https://doi.org/10.46298/lmcs-18(4:11)2022. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_03025.Raising
import Mathlib.Tactic.IntervalCases

/-!
# Inductive Construction of Simple Families and Theorem 3.4 (Sections 9–10)

This module completes Sections 9 and 10 of Hofman–Różycki (`arXiv:2109.03025`):

- **Lemma 9.6 (`lem:induction base`)**: base case `k = 1` of the simple-hypergraph construction.
- **Lemma 9.7 (`lem:induction step one`)**: inductive step for `m ≥ 1`.
- **Lemma 9.8 (`lem:induction step two`)**: inductive step for `m = 0`.
- **Lemma 9.3 (`lem:simple graphs`)** & **Theorem 9.1 (`th:simple graphs`)**: existence of a
  simple family `𝒮 ⊆ ℤ-Sums(Eq(ℋ))` for any family `ℋ` of `k`-hypergraphs (`k ≥ 1`).
- **Theorem 3.4 (`thm:core`)**: `H ∈ ℤ-Sums(Eq(ℋ)) ↔ LocallyZSum ℋ H` for every `k ≥ 1`.
- Data-vector corollary `dataVec_zSum_iff_locallyZSum`.
-/

namespace Papers.arxiv_2109_03025

public section

namespace Hypergraph

variable {D : Type*} {k d : ℕ}

/-! ### Lemma 9.6 (`lem:induction base`): base case `k = 1` -/

/-- **Lemma 9.6 (`lem:induction base`)**: For every `1`-hypergraph `G`, `m ≤ 1`, and
`X ⊆ G.verts` with `|X| = m`, there exists an `(m, Λ_X(G))`-simple `1`-hypergraph `S` in
`ℤ-Sums(Eq({G}))`. -/
theorem lem_induction_base [DecidableEq D] [Infinite D] (G : Hypergraph D 1 d)
    {m : ℕ} (hm : m ≤ 1) {X : Finset D} (hXV : X ⊆ G.verts) (hXc : X.card = m) :
    ∃ S : Hypergraph D 1 d, IsSimple m (G.subWeight X) S ∧ InZSums (eqClass {G}) S := by
  interval_cases m
  · -- Case `m = 0`: `X = ∅`.
    have hXe : X = ∅ := Finset.card_eq_zero.mp hXc
    subst hXe
    obtain ⟨α', hα'⟩ := Infinite.exists_notMem_finset G.verts
    let H : Hypergraph D 1 d := G - ∑ b ∈ G.verts, (G - G.swap b α')
    have hHin : InZSums (eqClass {G}) H := by
      refine sub_inZSums (mem_inZSums (subset_eqClass {G} rfl)) (sum_inZSums fun b _ => ?_)
      exact sub_inZSums (mem_inZSums (subset_eqClass {G} rfl))
        (mem_inZSums (swap_mem_eqClass (subset_eqClass {G} rfl) b α'))
    have hsum_weight : ∀ (s : Finset D) (f : D → Hypergraph D 1 d) (e : Finset D),
        (∑ b ∈ s, f b).weight e = ∑ b ∈ s, (f b).weight e := by
      intro s f e
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => simp [Finset.sum_insert ha, ih]
    have hG_sub0 : G.subWeight ∅ = ∑ b ∈ G.verts, G.weight {b} := by
      rw [subWeight_eq]
      symm
      refine Finset.sum_bij (fun b _ => {b}) ?_ ?_ ?_ ?_
      · intro b hb
        simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.empty_subset, and_true,
          Finset.card_singleton, Finset.singleton_subset_iff]
        exact hb
      · intro _ _ _ _ h; exact Finset.singleton_injective h
      · intro e he
        simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.empty_subset, and_true] at he
        rcases Finset.card_eq_one.mp he.2 with ⟨b, rfl⟩
        exact ⟨b, he.1 (Finset.mem_singleton_self b), rfl⟩
      · intro _ _; rfl
    have hα'0 : G.weight {α'} = 0 := G.weight_eq_zero_of_not_subset (by simp [hα'])
    have hHw : ∀ e : Finset D, H.weight e = if e = {α'} then G.subWeight ∅ else 0 := by
      intro e
      by_cases hc : e.card = 1
      · rcases Finset.card_eq_one.mp hc with ⟨x, rfl⟩
        have hterm : ∀ b ∈ G.verts,
            (G - G.swap b α').weight {x} =
              (if x = b then G.weight {b} else 0) - (if x = α' then G.weight {b} else 0) := by
          intro b hb
          have hbne : b ≠ α' := fun h => hα' (h ▸ hb)
          simp only [sub_weight, swap_weight, Finset.map_singleton,
            Equiv.toEmbedding_apply]
          by_cases hxb : x = b
          · subst hxb
            rw [Equiv.swap_apply_left, hα'0]
            simp [hbne]
          · by_cases hxα : x = α'
            · subst hxα
              rw [Equiv.swap_apply_right, hα'0]
              simp [hbne.symm]
            · rw [Equiv.swap_apply_of_ne_of_ne hxb hxα]
              simp [hxb, hxα]
        change (G - ∑ b ∈ G.verts, (G - G.swap b α')).weight {x} = _
        rw [sub_weight, hsum_weight, Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
        by_cases hxα : x = α'
        · rw [hxα]
          have hfirst : ∑ b ∈ G.verts, (if α' = b then G.weight {b} else 0) = 0 := by
            refine Finset.sum_eq_zero fun b hb => ?_
            have : α' ≠ b := fun h => hα' (h ▸ hb)
            simp [this]
          simp [hα'0, hfirst, hG_sub0]
        · have hfirst : ∑ b ∈ G.verts, (if x = b then G.weight {b} else 0) = G.weight {x} := by
            by_cases hxG : x ∈ G.verts
            · rw [Finset.sum_eq_single x]
              · simp
              · intro b _ hbx; simp [hbx.symm]
              · intro h; exact absurd hxG h
            · rw [G.weight_eq_zero_of_not_subset (by simp [hxG])]
              refine Finset.sum_eq_zero fun b hb => ?_
              have : x ≠ b := fun h => hxG (h ▸ hb)
              simp [this]
          simp [hxα, hfirst]
      · have hne : e ≠ {α'} := fun h => hc (by simp [h])
        rw [ite_eq_right hne]
        exact H.weight_eq_zero_of_card_ne hc
    let S : Hypergraph D 1 d :=
      { verts := {α'}
        weight := H.weight
        weight_eq_zero := fun e he => by
          rw [hHw e]
          split_ifs with heq
          · exfalso
            rcases he with hcard | hsub
            · exact hcard (by simp [heq])
            · exact hsub (by simp [heq])
          · rfl }
    refine ⟨S, ⟨Nat.zero_le 1, Fin.elim0, Fin.elim0, {α'}, fun i => i.elim0, fun i => i.elim0,
      by simp, by simp, by simp, by simp [S], by simp, ?_, ?_, ?_⟩,
      inZSums_of_weight_eq hHin rfl⟩
    · intro c
      have htr : simpleTransversal (Fin.elim0 : Fin 0 → D) Fin.elim0 c = ∅ := by
        ext z; simp [simpleTransversal_eq]
      rw [htr]
      have hS0 : S.subWeight ∅ = G.subWeight ∅ := by
        rw [subWeight_eq]
        have hf : (S.verts.powersetCard 1).filter (fun e => ∅ ⊆ e) = {{α'}} := by
          ext e
          simp only [S, Finset.mem_filter, Finset.mem_powersetCard, Finset.empty_subset,
            and_true, Finset.mem_singleton]
          constructor
          · rintro ⟨hsub, hc⟩
            rcases Finset.card_eq_one.mp hc with ⟨x, rfl⟩
            simp only [Finset.singleton_subset_iff, Finset.mem_singleton] at hsub
            simp [hsub]
          · rintro rfl; simp
        rw [hf, Finset.sum_singleton]
        change H.weight {α'} = G.subWeight ∅
        simp [hHw]
      simpa using hS0
    · intro Y _ hYc hnot
      exfalso
      apply hnot Fin.elim0
      have hYe : Y = ∅ := Finset.card_eq_zero.mp hYc
      ext z; simp [hYe, simpleTransversal_eq]
    · intro _ _ hlt; omega
  · -- Case `m = 1`: `X = {α}` with `α ∈ G.verts`.
    rcases Finset.card_eq_one.mp hXc with ⟨α, rfl⟩
    have hαG : α ∈ G.verts := hXV (Finset.mem_singleton_self α)
    obtain ⟨α', hα'⟩ := Infinite.exists_notMem_finset G.verts
    have hne : α ≠ α' := fun h => hα' (h ▸ hαG)
    let H : Hypergraph D 1 d := G - G.swap α α'
    have hHin : InZSums (eqClass {G}) H :=
      sub_inZSums (mem_inZSums (subset_eqClass {G} rfl))
        (mem_inZSums (swap_mem_eqClass (subset_eqClass {G} rfl) α α'))
    have hα'0 : G.weight {α'} = 0 := G.weight_eq_zero_of_not_subset (by simp [hα'])
    have hHw : ∀ e : Finset D, H.weight e =
        if e = {α} then G.weight {α}
        else if e = {α'} then -G.weight {α}
        else 0 := by
      intro e
      by_cases hc : e.card = 1
      · rcases Finset.card_eq_one.mp hc with ⟨x, rfl⟩
        simp only [H, sub_weight, swap_weight, Finset.map_singleton, Equiv.toEmbedding_apply]
        by_cases hxα : x = α
        · subst hxα
          rw [Equiv.swap_apply_left, hα'0]
          simp
        · by_cases hxα' : x = α'
          · subst hxα'
            rw [Equiv.swap_apply_right, hα'0]
            simp [hne.symm]
          · rw [Equiv.swap_apply_of_ne_of_ne hxα hxα']
            simp [hxα, hxα']
      · have h1 : e ≠ {α} := fun h => hc (by simp [h])
        have h2 : e ≠ {α'} := fun h => hc (by simp [h])
        rw [ite_eq_right h1, ite_eq_right h2]
        exact H.weight_eq_zero_of_card_ne hc
    let S : Hypergraph D 1 d :=
      { verts := {α, α'}
        weight := H.weight
        weight_eq_zero := fun e he => by
          rw [hHw e]
          split_ifs with h1 h2
          · exfalso
            rcases he with hcard | hsub
            · exact hcard (by simp [h1])
            · exact hsub (by simp [h1])
          · exfalso
            rcases he with hcard | hsub
            · exact hcard (by simp [h2])
            · exact hsub (by simp [h2])
          · rfl }
    have hGsub : G.subWeight {α} = G.weight {α} := subWeight_of_card_eq G (Finset.card_singleton α)
    let αS : Fin 1 → D := fun _ => α
    let βS : Fin 1 → D := fun _ => α'
    have himgA : Finset.univ.image αS = {α} := by ext z; simp [αS]
    have himgB : Finset.univ.image βS = {α'} := by ext z; simp [βS]
    refine ⟨S, ⟨le_rfl, αS, βS, ∅, fun i j _ => Subsingleton.elim i j,
      fun i j _ => Subsingleton.elim i j, by rw [himgA, himgB]; simp [hne], by simp, by simp,
      by rw [himgA, himgB]; ext z; simp [S], by simp, ?_, ?_, ?_⟩,
      inZSums_of_weight_eq hHin rfl⟩
    · intro c
      have htr : simpleTransversal αS βS c = {if c 0 then α' else α} := by
        ext z
        simp only [simpleTransversal_eq, αS, βS, Finset.mem_image, Finset.mem_univ, true_and,
          Finset.mem_singleton]
        constructor
        · rintro ⟨i, rfl⟩; rw [Subsingleton.elim i 0]
        · rintro rfl; exact ⟨0, rfl⟩
      rw [htr, subWeight_of_card_eq S (Finset.card_singleton _), hGsub]
      change H.weight {if c 0 then α' else α} = _
      cases hc0 : c 0
      · have hfilt : (Finset.univ.filter (fun i : Fin 1 => c i = true)) = ∅ := by
          ext i; simp [Subsingleton.elim i 0, hc0]
        rw [hfilt]
        simp [hHw]
      · have hfilt : (Finset.univ.filter (fun i : Fin 1 => c i = true)) = {0} := by
          ext i; simp [Subsingleton.elim i 0, hc0]
        rw [hfilt]
        simp [hHw, hne.symm]
    · intro Y hY hYc hnot
      rcases Finset.card_eq_one.mp hYc with ⟨x, rfl⟩
      have hx : x = α ∨ x = α' := by
        simpa [S] using hY (Finset.mem_singleton_self x)
      exfalso
      rcases hx with rfl | rfl
      · apply hnot (fun _ => false)
        ext z; simp [simpleTransversal_eq, αS]
      · apply hnot (fun _ => true)
        ext z; simp [simpleTransversal_eq, βS]
    · intro Y _ hYlt
      have hYe : Y = ∅ := Finset.card_eq_zero.mp (by omega)
      subst hYe
      rw [subWeight_eq]
      have hf : (S.verts.powersetCard 1).filter (fun e => ∅ ⊆ e) = {{α}, {α'}} := by
        ext e
        simp only [S, Finset.mem_filter, Finset.mem_powersetCard, Finset.empty_subset, and_true,
          Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hsub, hc⟩
          rcases Finset.card_eq_one.mp hc with ⟨x, rfl⟩
          have hx := hsub (Finset.mem_singleton_self x)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> simp
        · rintro (rfl | rfl) <;> simp
      rw [hf, Finset.sum_pair (by intro h; exact hne (Finset.singleton_injective h))]
      change H.weight {α} + H.weight {α'} = 0
      simp [hHw, hne.symm]

/-! ### Lemmas 9.7, 9.8, 9.3, and Theorem 9.1 -/

/-- **Lemma 9.7 (`lem:induction step one`)**: Assuming the simple-graph construction holds for
arity `k ≥ 1`, for every `(k + 1)`-hypergraph `G`, every `1 ≤ m ≤ k + 1`, and every
`X ⊆ G.verts` with `|X| = m`, there exists an `(m, Λ_X(G))`-simple `(k + 1)`-hypergraph `S` in
`ℤ-Sums(Eq({G}))`. -/
theorem lem_induction_step_one [DecidableEq D] [Infinite D]
    (ih : ∀ (G' : Hypergraph D k d) {l : ℕ}, l ≤ k → ∀ {Y : Finset D}, Y ⊆ G'.verts →
      Y.card = l → ∃ S : Hypergraph D k d, IsSimple l (G'.subWeight Y) S ∧
        InZSums (eqClass {G'}) S)
    (G : Hypergraph D (k + 1) d) {m : ℕ} (hm1 : 1 ≤ m) (hmk : m ≤ k + 1)
    {X : Finset D} (hXV : X ⊆ G.verts) (hXc : X.card = m) :
    ∃ S : Hypergraph D (k + 1) d, IsSimple m (G.subWeight X) S ∧ InZSums (eqClass {G}) S := by
  obtain ⟨α, hαX⟩ := Finset.card_pos.mp (by omega : 0 < X.card)
  let X' : Finset D := X.erase α
  have hX'sub : X' ⊆ (G.cutOne α).verts := by
    intro x hx
    exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, hXV (Finset.mem_erase.mp hx).2⟩
  have hX'card : X'.card = m - 1 := by rw [Finset.card_erase_of_mem hαX, hXc]
  obtain ⟨S', hS'simp, hS'in⟩ := ih (G.cutOne α) (by omega) hX'sub hX'card
  have hw : (G.cutOne α).subWeight X' = G.subWeight X := by
    rw [cutOne_subWeight G (Finset.notMem_erase α X), Finset.insert_erase hαX]
  rw [hw] at hS'simp
  obtain ⟨u, hu⟩ := Infinite.exists_notMem_finset S'.verts
  obtain ⟨v, hv⟩ := Infinite.exists_notMem_finset (insert u S'.verts)
  have huv : u ≠ v := fun h => hv (h ▸ Finset.mem_insert_self u S'.verts)
  have hvS : v ∉ S'.verts := fun h => hv (Finset.mem_insert_of_mem h)
  obtain ⟨hTsimp, hTin⟩ := lem_simple_graph_raising hS'simp hS'in hu hvS huv
  have hmeq : m - 1 + 1 = m := by omega
  rw [hmeq] at hTsimp
  exact ⟨S'.enrichOne u - S'.enrichOne v, hTsimp, hTin⟩

/-- Helper: if `S₁.IsEquivalent S₂`, then `S₁.nonIsolated.card = S₂.nonIsolated.card`. -/
private lemma nonIsolated_card_eq_of_isEquivalent [DecidableEq D] {S₁ S₂ : Hypergraph D k d}
    (h : S₁.IsEquivalent S₂) : S₁.nonIsolated.card = S₂.nonIsolated.card := by
  rcases h with ⟨φ, _⟩
  have hcard : Fintype.card ↥S₁.nonIsolated = Fintype.card ↥S₂.nonIsolated := Fintype.card_congr φ
  simpa only [Fintype.card_coe] using hcard

/-- **Lemma 9.8 (`lem:induction step two`)**: Assuming the simple-graph construction holds for
arity `k ≥ 1`, for every `(k + 1)`-hypergraph `G`, there exists a `(0, Λ_∅(G))`-simple
`(k + 1)`-hypergraph `S` in `ℤ-Sums(Eq({G}))`. -/
theorem lem_induction_step_two [DecidableEq D] [Infinite D] (hk : 1 ≤ k)
    (ih : ∀ (G' : Hypergraph D k d) {l : ℕ}, l ≤ k → ∀ {Y : Finset D}, Y ⊆ G'.verts →
      Y.card = l → ∃ S : Hypergraph D k d, IsSimple l (G'.subWeight Y) S ∧
        InZSums (eqClass {G'}) S)
    (G : Hypergraph D (k + 1) d) :
    ∃ S : Hypergraph D (k + 1) d, IsSimple 0 (G.subWeight ∅) S ∧ InZSums (eqClass {G}) S := by
  suffices hrec : ∀ N : ℕ, ∀ F : Hypergraph D (k + 1) d,
      F.verts.card ≤ N → InZSums (eqClass {G}) F →
      ∃ S : Hypergraph D (k + 1) d, IsSimple 0 (F.subWeight ∅) S ∧ InZSums (eqClass {G}) S by
    exact hrec G.verts.card G le_rfl (mem_inZSums (subset_eqClass {G} rfl))
  intro N
  induction N with
  | zero =>
    intro F hFcard hFin
    obtain ⟨V, hFV, hVcard⟩ := exists_superset_card F.verts (2 * k + 1)
    let S : Hypergraph D (k + 1) d := F.padVerts V hFV
    have hVeq : V.card = 2 * k + 1 := by rw [hVcard]; omega
    refine ⟨S, ⟨Nat.zero_le _, Fin.elim0, Fin.elim0, V, fun i => i.elim0, fun i => i.elim0,
      by simp, by simp, by simp, by simp [S], by simp [hVeq]; omega, ?_, ?_, ?_⟩,
      inZSums_of_weight_eq hFin rfl⟩
    · intro c
      have htr : simpleTransversal (Fin.elim0 : Fin 0 → D) Fin.elim0 c = ∅ := by
        ext z; simp [simpleTransversal_eq]
      rw [htr, subWeight_eq_of_weight_eq (padVerts_weight F V hFV) ∅]
      simp
    · intro Y _ hYc hnot
      exfalso; apply hnot Fin.elim0
      have hYe : Y = ∅ := Finset.card_eq_zero.mp hYc
      ext z; simp [hYe, simpleTransversal_eq]
    · intro _ _ hlt; omega
  | succ N ihN =>
    intro F hFcard hFin
    by_cases hsmall : F.verts.card ≤ 2 * k + 1
    · obtain ⟨V, hFV, hVcard⟩ := exists_superset_card F.verts (2 * k + 1)
      let S : Hypergraph D (k + 1) d := F.padVerts V hFV
      have hVeq : V.card = 2 * k + 1 := by rw [hVcard]; omega
      refine ⟨S, ⟨Nat.zero_le _, Fin.elim0, Fin.elim0, V, fun i => i.elim0, fun i => i.elim0,
        by simp, by simp, by simp, by simp [S], by simp [hVeq]; omega, ?_, ?_, ?_⟩,
        inZSums_of_weight_eq hFin rfl⟩
      · intro c
        have htr : simpleTransversal (Fin.elim0 : Fin 0 → D) Fin.elim0 c = ∅ := by
          ext z; simp [simpleTransversal_eq]
        rw [htr, subWeight_eq_of_weight_eq (padVerts_weight F V hFV) ∅]
        simp
      · intro Y _ hYc hnot
        exfalso; apply hnot Fin.elim0
        have hYe : Y = ∅ := Finset.card_eq_zero.mp hYc
        ext z; simp [hYe, simpleTransversal_eq]
      · intro _ _ hlt; omega
    · obtain ⟨α, hαF⟩ := Finset.card_pos.mp (by omega : 0 < F.verts.card)
      let Fcut : Hypergraph D k d := F.cutOne α
      have hFcut_card : 2 * k + 1 ≤ Fcut.verts.card := by
        simp only [Fcut, cutOne_verts, Finset.card_erase_of_mem hαF]; omega
      let 𝒮 : Set (Hypergraph D k d) :=
        {S | (∃ l ≤ k, ∃ a, IsSimple l a S) ∧ InZSums (eqClass {Fcut}) S}
      have h𝒮_simp : IsSimplification 𝒮 {Fcut} := by
        intro l hl g hg
        have hgen : ∀ w ∈ levelWeights ({Fcut} : Set (Hypergraph D k d)) l,
            ∃ S : Hypergraph D k d, IsSimple l w S ∧ InZSums (eqClass {Fcut}) S := by
          rintro w ⟨K, hK, Y, hYK, hYc, rfl⟩
          rw [Set.mem_singleton_iff] at hK; subst hK
          exact ih Fcut hl hYK hYc
        obtain ⟨S, hSsimp, hSin⟩ := exists_isSimple_of_mem_zSums hl hgen hg
        exact ⟨S, ⟨⟨l, hl, g, hSsimp⟩, hSin⟩, hSsimp⟩
      have h𝒮_self : IsSelfSimplified 𝒮 := by
        intro l hl g hg
        have hsub : levelWeights 𝒮 l ⊆
            zSums (levelWeights ({Fcut} : Set (Hypergraph D k d)) l) := by
          rintro w ⟨S, hS, Y, hYS, hYc, rfl⟩
          have hloc := locallyZSum_of_inZSums hS.2 Y hYS (hYc ▸ hl)
          simpa [levelWeights_eq, hYc] using hloc
        have h1 := zSums_mono hsub
        rw [zSums_zSums] at h1
        exact h𝒮_simp l hl g (h1 hg)
      have hsupp : SupportsFor Fcut.verts Fcut 𝒮 :=
        (th_expressibility_with_simple hk ⟨h𝒮_self, h𝒮_simp⟩).2 (by omega)
      rcases hsupp with ⟨l, hl, hl_sum⟩
      have hβ_ex : ∀ p : {p // p ∈ l}, ∃ b ∈ Fcut.verts, b ∉ p.1.2.nonIsolated := by
        intro ⟨p, hp⟩
        rcases (hl p hp).1 with ⟨S₀, ⟨⟨m₀, _, a₀, hS₀simp⟩, _⟩, hEq⟩
        have hcard_ni : p.2.nonIsolated.card ≤ 2 * k := by
          rw [nonIsolated_card_eq_of_isEquivalent hEq]
          exact (Finset.card_le_card (nonIsolated_subset_verts S₀)).trans
            (isSimple_verts_card_le hk hS₀simp)
        have hsub_ni : p.2.nonIsolated ⊆ Fcut.verts :=
          (nonIsolated_subset_verts p.2).trans (hl p hp).2
        have hdiff_pos : 0 < (Fcut.verts \ p.2.nonIsolated).card := by
          rw [Finset.card_sdiff_of_subset hsub_ni]; omega
        obtain ⟨b, hb⟩ := Finset.card_pos.mp hdiff_pos
        exact ⟨b, (Finset.mem_sdiff.mp hb).1, (Finset.mem_sdiff.mp hb).2⟩
      choose β hβ_mem hβ_not using hβ_ex
      let term : {p // p ∈ l} → Hypergraph D (k + 1) d := fun p =>
        p.1.1 • (p.1.2.stripIsolated.enrichOne α - p.1.2.stripIsolated.enrichOne (β p))
      let K : Hypergraph D (k + 1) d := (l.attach.map term).sum
      have hKinF : InZSums (eqClass {F}) K := by
        have hterm_in : ∀ p : {p // p ∈ l}, InZSums (eqClass {F}) (term p) := by
          intro p
          apply smul_inZSums p.1.1
          have hp_in_Fcut : InZSums (eqClass {Fcut}) p.1.2.stripIsolated := by
            have h1 : InZSums (eqClass 𝒮) p.1.2.stripIsolated :=
              inZSums_of_weight_eq (mem_inZSums (hl p.1 p.2).1) rfl
            exact lem_sumofupto (ℱ := 𝒮) (fun S hS => hS.2) h1
          have hαnot : α ∉ p.1.2.stripIsolated.verts := fun h =>
            (Finset.mem_erase.mp ((hl p.1 p.2).2 (nonIsolated_subset_verts p.1.2 h))).1 rfl
          have hβne : α ≠ β p := fun h =>
            (Finset.mem_erase.mp (hβ_mem p)).1 h.symm
          exact lem_simple_graph_raising_inZSums hp_in_Fcut hαnot (hβ_not p) hβne
        have hsum_in : ∀ m : List {p // p ∈ l}, InZSums (eqClass {F}) (m.map term).sum := by
          intro m
          induction m with
          | nil => simpa using zero_inZSums _
          | cons a as ih' =>
            simp only [List.map_cons, List.sum_cons]
            exact add_inZSums (hterm_in a) ih'
        exact hsum_in l.attach
      have hKinG : InZSums (eqClass {G}) K :=
        lem_sumofupto (fun H hH => by rw [Set.mem_singleton_iff] at hH; exact hH ▸ hFin) hKinF
      have hKverts : K.verts ⊆ F.verts := by
        have hterm_v : ∀ p : {p // p ∈ l}, (term p).verts ⊆ F.verts := by
          intro p x hx
          simp only [term, smul_verts, sub_verts, enrichOne_verts, stripIsolated_verts,
            Finset.mem_union, Finset.mem_insert] at hx
          rcases hx with (rfl | hx) | (rfl | hx)
          · exact hαF
          · exact Finset.erase_subset α F.verts
              ((hl p.1 p.2).2 (nonIsolated_subset_verts p.1.2 hx))
          · exact Finset.erase_subset α F.verts (hβ_mem p)
          · exact Finset.erase_subset α F.verts
              ((hl p.1 p.2).2 (nonIsolated_subset_verts p.1.2 hx))
        have hlist_v : ∀ m : List {p // p ∈ l}, (m.map term).sum.verts ⊆ F.verts := by
          intro m
          induction m with
          | nil => simp
          | cons a as ih' =>
            simp only [List.map_cons, List.sum_cons, add_verts]
            exact Finset.union_subset (hterm_v a) ih'
        exact hlist_v l.attach
      have hK0 : K.subWeight ∅ = 0 := by
        have hterm_0 : ∀ p : {p // p ∈ l}, (term p).subWeight ∅ = 0 := by
          intro p
          have hαnot : α ∉ p.1.2.stripIsolated.verts := fun h =>
            (Finset.mem_erase.mp ((hl p.1 p.2).2 (nonIsolated_subset_verts p.1.2 h))).1 rfl
          have hβne : α ≠ β p := fun h => (Finset.mem_erase.mp (hβ_mem p)).1 h.symm
          simp only [term, subWeight_smul, enrichOne_sub_subWeight hαnot (hβ_not p) hβne,
            Finset.notMem_empty, ↓reduceIte]
          ext j; simp
        have hlist_0 : ∀ m : List {p // p ∈ l}, (m.map term).sum.subWeight ∅ = 0 := by
          intro m
          induction m with
          | nil => simp [subWeight_zero]
          | cons a as ih' =>
            simp only [List.map_cons, List.sum_cons, subWeight_add, hterm_0 a, ih', add_zero]
        exact hlist_0 l.attach
      have hKα : ∀ e : Finset D, α ∈ e → K.weight e = F.weight e := by
        intro e hαe
        have hterm_α : ∀ p : {p // p ∈ l},
            (term p).weight e = p.1.1 • p.1.2.weight (e.erase α) := by
          intro p
          have hαnot : α ∉ p.1.2.stripIsolated.verts := fun h =>
            (Finset.mem_erase.mp ((hl p.1 p.2).2 (nonIsolated_subset_verts p.1.2 h))).1 rfl
          have hβne : α ≠ β p := fun h => (Finset.mem_erase.mp (hβ_mem p)).1 h.symm
          have h2nd : (p.1.2.stripIsolated.enrichOne (β p)).weight e = 0 := by
            rw [enrichOne_weight]
            split_ifs with hβe
            · exact p.1.2.stripIsolated.weight_eq_zero_of_not_subset
                fun h => hαnot (h (Finset.mem_erase.mpr ⟨hβne, hαe⟩))
            · rfl
          change p.1.1 • ((p.1.2.stripIsolated.enrichOne α).weight e -
            (p.1.2.stripIsolated.enrichOne (β p)).weight e) = _
          rw [h2nd, sub_zero, enrichOne_weight, ite_eq_left hαe]
          rfl
        have hsum_α : ∀ m : List {p // p ∈ l},
            (m.map term).sum.weight e =
              (m.map (fun p : {p // p ∈ l} => p.1.1 • p.1.2)).sum.weight (e.erase α) := by
          intro m
          induction m with
          | nil => simp
          | cons a as ih' =>
            simp only [List.map_cons, List.sum_cons, add_weight, hterm_α a, ih', smul_weight]
        rw [hsum_α l.attach]
        have hmap_eq : (l.attach.map (fun p : {p // p ∈ l} => p.1.1 • p.1.2)) =
            l.map (fun p : ℤ × Hypergraph D k d => p.1 • p.2) := by
          conv_rhs => rw [← List.attach_map_val (l := l)]
        rw [hmap_eq, congrFun hl_sum (e.erase α)]
        simp [Fcut, cutOne_weight, Finset.insert_erase hαe]
      let F' : Hypergraph D (k + 1) d :=
        { verts := F.verts.erase α
          weight := (F - K).weight
          weight_eq_zero := fun e he => by
            rcases he with hcard | hsub
            · exact (F - K).weight_eq_zero_of_card_ne hcard
            · by_cases hαe : α ∈ e
              · simp [sub_weight, hKα e hαe]
              · apply (F - K).weight_eq_zero_of_not_subset
                intro hsubFK
                apply hsub
                intro x hx
                have hxne : x ≠ α := fun h => hαe (h ▸ hx)
                have hxF : x ∈ F.verts :=
                  (Finset.union_subset Finset.Subset.rfl hKverts) (hsubFK hx)
                exact Finset.mem_erase.mpr ⟨hxne, hxF⟩ }
      have hF'card : F'.verts.card ≤ N := by
        simp only [F', Finset.card_erase_of_mem hαF]; omega
      have hF'in : InZSums (eqClass {G}) F' :=
        inZSums_of_weight_eq (sub_inZSums hFin hKinG) rfl
      have hF'0 : F'.subWeight ∅ = F.subWeight ∅ := by
        have hF'w : F'.weight = (F - K).weight := rfl
        rw [subWeight_eq_of_weight_eq hF'w ∅, subWeight_sub, hK0, sub_zero]
      obtain ⟨S, hSsimp, hSin⟩ := ihN F' hF'card hF'in
      rw [hF'0] at hSsimp
      exact ⟨S, hSsimp, hSin⟩

/-- **Lemma 9.3 (`lem:simple graphs`)**: For every `k ≥ 1`, every `k`-hypergraph `G`, every
`m ≤ k`, and every `X ⊆ G.verts` with `|X| = m`, there exists an `(m, Λ_X(G))`-simple
`k`-hypergraph `S` in `ℤ-Sums(Eq({G}))`. -/
theorem lem_simple_graphs [DecidableEq D] [Infinite D] (hk : 1 ≤ k) :
    ∀ (G : Hypergraph D k d) {m : ℕ}, m ≤ k → ∀ {X : Finset D}, X ⊆ G.verts → X.card = m →
      ∃ S : Hypergraph D k d, IsSimple m (G.subWeight X) S ∧ InZSums (eqClass {G}) S := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  clear hk
  induction k' with
  | zero =>
    intro G m hm X hXV hXc
    exact lem_induction_base G hm hXV hXc
  | succ k' ih =>
    intro G m hm X hXV hXc
    by_cases hm0 : m = 0
    · subst hm0
      have hXe : X = ∅ := Finset.card_eq_zero.mp hXc
      subst hXe
      exact lem_induction_step_two (Nat.succ_pos k') ih G
    · exact lem_induction_step_one ih G (by omega) hm hXV hXc

/-- **Theorem 9.1 (`th:simple graphs`)**: For every `k ≥ 1` and every family `ℋ` of
`k`-hypergraphs, there exists a simple family `𝒮` for `ℋ` such that `𝒮 ⊆ ℤ-Sums(Eq(ℋ))`. -/
theorem th_simple_graphs [DecidableEq D] [Infinite D] (hk : 1 ≤ k)
    (ℋ : Set (Hypergraph D k d)) :
    ∃ 𝒮 : Set (Hypergraph D k d),
      IsSimpleFamilyFor 𝒮 ℋ ∧ ∀ S ∈ 𝒮, InZSums (eqClass ℋ) S := by
  let 𝒮 : Set (Hypergraph D k d) :=
    {S | (∃ m ≤ k, ∃ a, IsSimple m a S) ∧ InZSums (eqClass ℋ) S}
  have hsimp : IsSimplification 𝒮 ℋ := by
    intro m hm g hg
    have hgen : ∀ w ∈ levelWeights ℋ m,
        ∃ S : Hypergraph D k d, IsSimple m w S ∧ InZSums (eqClass ℋ) S := by
      rintro w ⟨G, hG, X, hXG, hXc, rfl⟩
      obtain ⟨S, hSsimp, hSin⟩ := lem_simple_graphs hk G hm hXG hXc
      exact ⟨S, hSsimp, inZSums_mono (eqClass_mono (Set.singleton_subset_iff.mpr hG)) hSin⟩
    obtain ⟨S, hSsimp, hSin⟩ := exists_isSimple_of_mem_zSums hm hgen hg
    exact ⟨S, ⟨⟨m, hm, g, hSsimp⟩, hSin⟩, hSsimp⟩
  have hself : IsSelfSimplified 𝒮 := by
    intro m hm g hg
    have hsub : levelWeights 𝒮 m ⊆ zSums (levelWeights ℋ m) := by
      rintro w ⟨S, hS, X, hXS, hXc, rfl⟩
      have hloc := locallyZSum_of_inZSums hS.2 X hXS (hXc ▸ hm)
      simpa [levelWeights_eq, hXc] using hloc
    have h1 := zSums_mono hsub
    rw [zSums_zSums] at h1
    exact hsimp m hm g (h1 hg)
  exact ⟨𝒮, ⟨hself, hsimp⟩, fun _ hS => hS.2⟩

/-! ### Theorem 3.4 (`thm:core`) and the data-vector characterization (Section 10) -/

/-- **Theorem 3.4 (`thm:core`)**: Let `k ≥ 1`, let `ℋ` be a family of `k`-hypergraphs over an
infinite domain `D`, and let `H` be a `k`-hypergraph. Then `H ∈ ℤ-Sums(Eq(ℋ))` if and only if
for every subset `X ⊆ V(H)` of size `|X| ≤ k`,
`Λ_X(H) ∈ ℤ-Sums({Λ_{X'}(G) | G ∈ ℋ, X' ⊆ V(G), |X'| = |X|})`. -/
theorem thm_core [DecidableEq D] [Infinite D] (hk : 1 ≤ k)
    (ℋ : Set (Hypergraph D k d)) (H : Hypergraph D k d) :
    InZSums (eqClass ℋ) H ↔ LocallyZSum ℋ H := by
  constructor
  · exact locallyZSum_of_inZSums
  · intro hloc
    obtain ⟨𝒮, h𝒮ℋ, h𝒮in⟩ := th_simple_graphs hk ℋ
    have h𝒮H : IsSimpleFamilyFor 𝒮 {H} := by
      refine ⟨h𝒮ℋ.1, fun m hm g hg => ?_⟩
      have hsub : levelWeights ({H} : Set (Hypergraph D k d)) m ⊆ zSums (levelWeights ℋ m) := by
        rintro w ⟨K, hK, X, hXK, hXc, rfl⟩
        rw [Set.mem_singleton_iff] at hK; subst hK
        have := hloc X hXK (hXc ▸ hm)
        simpa [levelWeights_eq, hXc] using this
      have h1 := zSums_mono hsub
      rw [zSums_zSums] at h1
      exact h𝒮ℋ.2 m hm g (h1 hg)
    have hHin𝒮 : InZSums (eqClass 𝒮) H := (th_expressibility_with_simple hk h𝒮H).1
    exact lem_sumofupto h𝒮in hHin𝒮

/-- Data-vector form of Theorem 3.4: for `k ≥ 1`, a data vector `v : [D]^k →₀ ℤ^d` lies in
`ℤ-Sums(Perm(I))` if and only if `ofDataVec v` satisfies the local `ℤ`-sum condition relative
to `ofDataVec '' I`. -/
theorem dataVec_zSum_iff_locallyZSum [DecidableEq D] [Infinite D] (hk : 1 ≤ k)
    (I : Set (DataVec D k d)) (v : DataVec D k d) :
    v ∈ zSums (DataVec.permClosure I) ↔ LocallyZSum (ofDataVec '' I) (ofDataVec v) :=
  (dataVec_mem_zSums_perm_iff_inZSums).trans (thm_core hk (ofDataVec '' I) (ofDataVec v))

end Hypergraph

end

end Papers.arxiv_2109_03025

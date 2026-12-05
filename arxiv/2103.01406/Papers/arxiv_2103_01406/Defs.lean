module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Haythorpe, Alex Newcombe, "The
   Secure Domination Number of Cartesian Products of Small Graphs with Paths and Cycles",
   arXiv:2103.01406, https://arxiv.org/abs/2103.01406. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_01406.Structural

/-!
# Cut Lemmas, Forbidden Patterns, and Upper-Bound Constructions

Möbius-ladder block trimming, cycle/twist cut lemmas, forbidden column patterns, and explicit
upper-bound constructions for secure domination on $P_2 \mathbin{\square} P_n$,
$P_2 \mathbin{\square} C_n$, $M_{2n}$, $P_3 \mathbin{\square} P_n$, and
$P_3 \mathbin{\square} C_n$, re-exporting `Papers.«arxiv-2103.01406».Structural` and formalized in
Lean with standard Lean axioms.

## Main declarations

- **Trimming, cuts, and forbidden patterns**: `mobius_trim_block`, `cycle_cut_same_col`,
  `mobius_cut_twist`, `not_pattern_1010_pathGraph_two`.
- **Upper bounds**: `boxProd_pathGraph_sum_le`,
  `secureDominationNumber_pathGraph_two_boxProd_pathGraph_le`,
  `secureDominationNumber_pathGraph_two_boxProd_cycleGraph_le`,
  `secureDominationNumber_mobiusLadder_le`,
  `secureDominationNumber_pathGraph_three_boxProd_pathGraph_le`,
  `secureDominationNumber_pathGraph_three_boxProd_cycleGraph_le`.

## Source correspondence

- Section 2 (`\label{sec-notation}`): `\label{cor-trim}`, `\label{example}`.
- Section 3 (`\label{sec-upperbounds}`): unlabelled upper-bound theorem on lines 185–190.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2103_01406

open SimpleGraph

/-! ### 4b. Möbius Trimming, Cycle/Twist Cuts, and Forbidden Patterns -/

section ColumnCountingAndBlocks
variable {V : Type*}

private def induceCongrIso' {α : Type*} {G : SimpleGraph α} {s t : Set α} (h : s = t) :
    G.induce s ≃g G.induce t := h ▸ Iso.refl

private def mobiusInduceComplPrefixIso {k l : ℕ} (hl : 1 ≤ l) (hlk : l ≤ k) :
    (mobiusLadder k).induce {x : Fin 2 × Fin k | ¬ x.2.val < l} ≃g
      pathGraph 2 □ pathGraph (k - l) where
  toFun x := (x.1.1, ⟨x.1.2.val - l, by have := x.1.2.isLt; have := x.2; dsimp at this; omega⟩)
  invFun y := ⟨(y.1, ⟨y.2.val + l, by omega⟩), by dsimp; omega⟩
  left_inv := fun ⟨⟨_, _⟩, hc⟩ ↦ by dsimp at hc ⊢; ext <;> [rfl; (dsimp only; omega)]
  right_inv := fun ⟨_, _⟩ ↦ by ext <;> [rfl; (dsimp only; omega)]
  map_rel_iff' := by
    rintro ⟨⟨r₁, c₁⟩, hc₁⟩ ⟨⟨r₂, c₂⟩, hc₂⟩; dsimp at hc₁ hc₂
    simp only [Equiv.coe_fn_mk, boxProd_adj, pathGraph_adj, comap_adj,
      Function.Embedding.coe_subtype, mobiusLadder_adj, Fin.ext_iff]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rcases h with ⟨hp, _⟩ | ⟨_, hr⟩ <;>
        [exact Or.inl (Or.inl ⟨hp, by omega⟩); exact Or.inl (Or.inr ⟨by omega, hr⟩)]
    · rcases h with (⟨hp, _⟩ | ⟨_, hr⟩) | ⟨_, _, _⟩ <;>
        [exact Or.inl ⟨hp, by omega⟩; exact Or.inr ⟨by omega, hr⟩; omega]

private lemma colType_map_mobiusShiftIso_symm {k : ℕ} (hk : 2 ≤ k)
    (S : Finset (Fin 2 × Fin k)) (j : Fin k) :
    colType (S.map (mobiusShiftIso k).symm.toEquiv.toEmbedding) j =
      colType S ⟨(j.val + 1) % k, Nat.mod_lt _ (by omega)⟩ := by
  have hj := j.isLt; by_cases hlt : j.val + 1 < k
  · rw [colType_def, colType_def]; congr 1; ext r; simp only [mem_colFinset, Finset.mem_map]
    refine ⟨fun ⟨x, hxS, hx⟩ ↦ ?_,
      fun hr ↦ ⟨(r, ⟨(j.val + 1) % k, Nat.mod_lt _ (by omega)⟩), hr, ?_⟩⟩
    · have hx' : x = mobiusShiftIso k (r, j) := (mobiusShiftIso k).symm.toEquiv.eq_symm_apply.mpr hx
      rw [mobiusShiftIso_apply_of_lt hk r j hlt] at hx'
      simpa [Nat.mod_eq_of_lt hlt, ← hx'] using hxS
    · apply (mobiusShiftIso k).injective; change mobiusShiftIso k ((mobiusShiftIso k).symm _) = _
      rw [RelIso.apply_symm_apply, mobiusShiftIso_apply_of_lt hk r j hlt]
      ext <;> [rfl; (dsimp only; rw [Nat.mod_eq_of_lt hlt])]
  · have hj_last : j.val + 1 = k := by omega
    refine Finset.card_bij (fun r _ ↦ r.rev) (fun r hr ↦ ?_)
      (fun _ _ _ _ h ↦ Fin.rev_inj.mp h) (fun r hr ↦ ⟨r.rev, ?_, Fin.rev_rev r⟩)
    · rw [mem_colFinset, Finset.mem_map] at hr; obtain ⟨x, hxS, hx⟩ := hr
      have hx' : x = mobiusShiftIso k (r, j) := (mobiusShiftIso k).symm.toEquiv.eq_symm_apply.mpr hx
      rw [mobiusShiftIso_apply_of_last hk r j hj_last] at hx'; rw [mem_colFinset]
      simpa [hj_last, Nat.mod_self, ← hx'] using hxS
    · rw [mem_colFinset] at hr ⊢
      refine Finset.mem_map.mpr ⟨(r, ⟨(j.val + 1) % k, Nat.mod_lt _ (by omega)⟩), hr, ?_⟩
      apply (mobiusShiftIso k).injective; change mobiusShiftIso k ((mobiusShiftIso k).symm _) = _
      rw [RelIso.apply_symm_apply, mobiusShiftIso_apply_of_last hk r.rev j hj_last, Fin.rev_rev]
      ext <;> [rfl; (dsimp only; rw [hj_last, Nat.mod_self])]

private lemma exists_shifted_mobius_finset {k : ℕ} (hk : 2 ≤ k) (s : ℕ)
    {S : Finset (Fin 2 × Fin k)}
    (hS : IsSecureDominatingSet (mobiusLadder k) (S : Set (Fin 2 × Fin k))) :
    ∃ S' : Finset (Fin 2 × Fin k),
      IsSecureDominatingSet (mobiusLadder k) (S' : Set (Fin 2 × Fin k)) ∧ S'.card = S.card ∧
      ∀ j : Fin k, colType S' j = colType S ⟨(s + j.val) % k, Nat.mod_lt _ (by omega)⟩ := by
  induction s with
  | zero => exact ⟨S, hS, rfl, fun j ↦ by congr 1; ext; simp [Nat.mod_eq_of_lt j.isLt]⟩
  | succ s ih =>
    obtain ⟨S₁, hS₁, hcard₁, hcol₁⟩ := ih
    let S₂ := S₁.map (mobiusShiftIso k).symm.toEquiv.toEmbedding
    refine ⟨S₂, by simpa [S₂, Finset.coe_map] using (Iso.isSecureDominatingSet_image_iff
        (mobiusShiftIso k).symm (S₁ : Set (Fin 2 × Fin k))).mpr hS₁,
      by rw [Finset.card_map, hcard₁], fun j ↦ ?_⟩
    rw [colType_map_mobiusShiftIso_symm hk S₁ j, hcol₁]; congr 1; ext; dsimp only
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show s + (j.val + 1) = s + 1 + j.val by omega]

theorem mobius_trim_block {k l : ℕ} (hk : 2 ≤ k) (hl : 1 ≤ l) (hlk : l ≤ k) (s : ℕ)
    {S : Finset (Fin 2 × Fin k)}
    (hS : IsSecureDominatingSet (mobiusLadder k) (S : Set (Fin 2 × Fin k)))
    (hs0 : colType S ⟨s % k, Nat.mod_lt _ (by omega)⟩ = 0)
    (hsl0 : colType S ⟨(s + l - 1) % k, Nat.mod_lt _ (by omega)⟩ = 0) :
    secureDominationNumber (pathGraph 2 □ pathGraph (k - l)) +
      ∑ j : Fin l, colType S ⟨(s + j.val) % k, Nat.mod_lt _ (by omega)⟩ ≤ S.card := by
  obtain ⟨S', hS', hcardS', hcolS'⟩ := exists_shifted_mobius_finset hk s hS
  let U : Finset (Fin 2 × Fin k) := Finset.univ.filter fun x ↦ x.2.val < l
  have hU : ∀ x ∈ U, ∀ y ∉ U, (mobiusLadder k).Adj x y → x ∉ S' := by
    intro x hx y hy hadj; simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    rcases mobiusLadder_adj.mp hadj with (⟨_, heq⟩ | ⟨hp, _⟩) | ⟨_, _, _⟩
    · exact absurd (heq ▸ hx) hy
    · rw [pathGraph_adj] at hp
      have h0 : colType S' ⟨l - 1, by omega⟩ = 0 := by
        rw [hcolS']; simpa [show s + (l - 1) = s + l - 1 by omega] using hsl0
      rw [← (Fin.ext (by dsimp; omega) : x.2 = ⟨l - 1, by omega⟩)] at h0
      exact (colType_eq_zero_iff S' x.2).mp h0 x.1
    · have := y.2.isLt
      have h0 : colType S' ⟨0, by omega⟩ = 0 := by rw [hcolS', add_zero]; exact hs0
      rw [← (Fin.ext (by dsimp; omega) : x.2 = ⟨0, by omega⟩)] at h0
      exact (colType_eq_zero_iff S' x.2).mp h0 x.1
  have htrim := secureDominationNumber_induce_compl_add_card_le (U := U) hS' hU
  rw [Iso.secureDominationNumber_eq ((induceCongrIso' (by ext x; simp [U])).trans
    (mobiusInduceComplPrefixIso hl hlk)), hcardS'] at htrim
  have hcard : (U ∩ S').card =
      ∑ j : Fin l, colType S ⟨(s + j.val) % k, Nat.mod_lt _ (by omega)⟩ := by
    rw [show U ∩ S' = S'.filter (fun x ↦ x.2.val < l) by ext x; simp [U, and_comm],
      card_filter_snd_eq_sum_colType S' (fun c ↦ c.val < l)]
    exact (Finset.sum_bij (fun (j : Fin l) _ ↦ (⟨j.val, by omega⟩ : Fin k))
      (fun j _ ↦ by simp [j.isLt]) (fun _ _ _ _ h ↦ by simpa [Fin.ext_iff] using h)
      (fun i hi ↦ ⟨⟨i.val, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, rfl⟩)
      (fun j _ ↦ (hcolS' ⟨j.val, by omega⟩).symm)).symm
  rwa [hcard] at htrim

/-- Cutting between two adjacent copies with equal `S`-slices in `G □ cycleGraph k` (`4 ≤ k`). -/
theorem cycle_cut_same_col [Fintype V] [DecidableEq V] {G : SimpleGraph V} {k : ℕ}
    (hk : 4 ≤ k) {S : Finset (V × Fin k)}
    (hS : IsSecureDominatingSet (G □ cycleGraph k) (S : Set (V × Fin k))) (i : Fin k)
    (hsame : colFinset S i = colFinset S ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩) :
    secureDominationNumber (G □ pathGraph k) ≤ S.card := by
  have hk_pos : 0 < k := by omega
  let rot := boxProdCongr (Iso.refl : G ≃g G) (cycleRotIso k (i.val + 1)).symm
  let S' : Finset (V × Fin k) := S.map rot.toEquiv.toEmbedding
  have hS' : IsSecureDominatingSet (G □ cycleGraph k) (S' : Set (V × Fin k)) := by
    simpa [S', Finset.coe_map] using
      (Iso.isSecureDominatingSet_image_iff rot (S : Set (V × Fin k))).mpr hS
  have hrot_symm : ∀ (u : V) (j : Fin k),
      rot.symm (u, j) = (u, ⟨(j.val + (i.val + 1)) % k, Nat.mod_lt _ hk_pos⟩) := fun u j ↦ by
    ext <;> [rfl; (change (cycleRotIso k (i.val + 1) j).val = _; rw [cycleRotIso_val hk_pos])]
  have hmemS' : ∀ (u : V) (j : Fin k),
      (u, j) ∈ S' ↔ (u, ⟨(j.val + (i.val + 1)) % k, Nat.mod_lt _ hk_pos⟩) ∈ S := fun u j ↦ by
    simp only [S', Finset.mem_map]
    refine ⟨fun ⟨x, hxS, hx⟩ ↦ ?_, fun h ↦ ⟨rot.symm (u, j), by rwa [hrot_symm], by simp⟩⟩
    have hx' : x = rot.symm (u, j) := rot.toEquiv.eq_symm_apply.mpr hx
    rwa [← hrot_symm, ← hx']
  have hwrap : ∀ u : V, (u, ⟨0, hk_pos⟩) ∈ S' ↔ (u, ⟨k - 1, by omega⟩) ∈ S' := fun u ↦ by
    rw [hmemS', hmemS', zero_add]
    have hlast : (⟨(k - 1 + (i.val + 1)) % k, Nat.mod_lt _ hk_pos⟩ : Fin k) = i := by
      ext; dsimp only; rw [show k - 1 + (i.val + 1) = i.val + 1 * k by omega,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt]
    rw [hlast]; exact (mem_colFinset S _ u).symm.trans (by rw [← hsame]; exact mem_colFinset S i u)
  let E := (G □ cycleGraph k).edgeSet \ (G □ pathGraph k).edgeSet
  have hdel_eq : (G □ cycleGraph k).deleteEdges E = G □ pathGraph k :=
    deleteEdges_sdiff_eq_of_le (boxProd_mono le_rfl pathGraph_le_cycleGraph)
  have hsec : IsSecureDominatingSet ((G □ cycleGraph k).deleteEdges E)
      (S' : Set (V × Fin k)) := by
    refine hS'.deleteEdges_of_iff_and_no_common ?_ ?_
    · rintro ⟨u₁, c₁⟩ ⟨u₂, c₂⟩ hadj he; have := c₁.isLt; have := c₂.isLt
      simp only [E, Set.mem_sdiff, mem_edgeSet, boxProd_adj, pathGraph_adj] at he
      rcases hadj with ⟨hG, heq⟩ | ⟨hc, hr⟩
      · exact absurd (Or.inl ⟨hG, heq⟩) he.2
      · dsimp only at hr hc he; subst hr; rw [cycleGraph_adj_val_iff (by omega)] at hc
        have : ¬ (c₁.val + 1 = c₂.val ∨ c₂.val + 1 = c₁.val) := fun hp ↦ he.2 (Or.inr ⟨hp, rfl⟩)
        rcases (show c₁.val = 0 ∧ c₂.val = k - 1 ∨ c₁.val = k - 1 ∧ c₂.val = 0 by omega) with
          ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩ <;>
        [exact (Fin.ext hc1 : c₁ = ⟨0, hk_pos⟩) ▸ (Fin.ext hc2 : c₂ = ⟨k - 1, by omega⟩) ▸ hwrap u₁;
         exact (Fin.ext hc1 : c₁ = ⟨k - 1, by omega⟩) ▸ (Fin.ext hc2 : c₂ = ⟨0, hk_pos⟩) ▸
           (hwrap u₁).symm]
    · rintro ⟨u₁, c₁⟩ ⟨u₂, c₂⟩ hadj he _ ⟨⟨u₃, c₃⟩, _, hadj1, hadj2⟩
      have := c₁.isLt; have := c₂.isLt; have := c₃.isLt
      simp only [E, Set.mem_sdiff, mem_edgeSet, boxProd_adj, pathGraph_adj] at he
      have hr : u₁ = u₂ ∧ (c₁.val = 0 ∧ c₂.val = k - 1 ∨ c₁.val = k - 1 ∧ c₂.val = 0) := by
        rcases hadj with ⟨hG, heq⟩ | ⟨hc, hr⟩
        · exact absurd (Or.inl ⟨hG, heq⟩) he.2
        · dsimp only at hr hc he; rw [cycleGraph_adj_val_iff (by omega)] at hc
          have : ¬ (c₁.val + 1 = c₂.val ∨ c₂.val + 1 = c₁.val) := fun hp ↦ he.2 (Or.inr ⟨hp, hr⟩)
          exact ⟨hr, by omega⟩
      obtain ⟨rfl, _⟩ := hr
      rcases boxProd_adj.mp hadj1 with ⟨hG1, heq1⟩ | ⟨hc_1, hr1⟩ <;>
        rcases boxProd_adj.mp hadj2 with ⟨hG2, heq2⟩ | ⟨hc_2, hr2⟩ <;> dsimp only at *
      · rw [← heq2] at heq1; subst heq1; omega
      · subst hr2; exact G.ne_of_adj hG1 rfl
      · subst hr1; exact G.ne_of_adj hG2 rfl
      · rw [cycleGraph_adj_val_iff (by omega)] at hc_1 hc_2; omega
  rw [hdel_eq] at hsec
  exact (secureDominationNumber_le_of_isSecureDominatingSet hsec).trans_eq (Finset.card_map _)

/-- Cutting the twist in `mobiusLadder k` (`4 ≤ k`) when `(r, 0) ∈ S ↔ (r.rev, k - 1) ∈ S`. -/
theorem mobius_cut_twist {k : ℕ} (hk : 4 ≤ k) {S : Finset (Fin 2 × Fin k)}
    (hS : IsSecureDominatingSet (mobiusLadder k) (S : Set (Fin 2 × Fin k)))
    (htwist : ∀ r : Fin 2, (r, ⟨0, by omega⟩) ∈ S ↔ (r.rev, ⟨k - 1, by omega⟩) ∈ S) :
    secureDominationNumber (pathGraph 2 □ pathGraph k) ≤ S.card := by
  let E := (mobiusLadder k).edgeSet \ (pathGraph 2 □ pathGraph k).edgeSet
  have hdel_eq : (mobiusLadder k).deleteEdges E = pathGraph 2 □ pathGraph k :=
    deleteEdges_sdiff_eq_of_le (pathGraph_boxProd_le_mobiusLadder k)
  have hsec : IsSecureDominatingSet ((mobiusLadder k).deleteEdges E)
      (S : Set (Fin 2 × Fin k)) := by
    refine hS.deleteEdges_of_iff_and_no_common ?_ ?_
    · rintro ⟨r₁, c₁⟩ ⟨r₂, c₂⟩ hadj he; simp only [E, Set.mem_sdiff, mem_edgeSet] at he
      rcases mobiusLadder_adj.mp hadj with hp | ⟨_, hne, htw⟩
      · exact absurd hp he.2
      · dsimp only at hne htw
        have hne' : r₁.val ≠ r₂.val := fun h ↦ hne (Fin.ext h)
        have hr_rev : r₂ = r₁.rev := by
          have := r₁.isLt; have := r₂.isLt; ext; simp only [Fin.val_rev]; omega
        rw [hr_rev]
        rcases htw with ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩
        · rw [(Fin.ext hc1 : c₁ = ⟨0, by omega⟩), (Fin.ext hc2 : c₂ = ⟨k - 1, by omega⟩)]
          exact htwist r₁
        · rw [(Fin.ext hc1 : c₁ = ⟨k - 1, by omega⟩), (Fin.ext hc2 : c₂ = ⟨0, by omega⟩)]
          simpa [Fin.rev_rev] using (htwist r₁.rev).symm
    · rintro ⟨r₁, c₁⟩ ⟨r₂, c₂⟩ hadj he _ ⟨⟨r₃, c₃⟩, _, hadj1, hadj2⟩
      simp only [E, Set.mem_sdiff, mem_edgeSet] at he
      rcases mobiusLadder_adj.mp hadj with hp | ⟨_, hne, htw⟩
      · exact absurd hp he.2
      · dsimp only at hne htw
        have := r₁.isLt; have := r₂.isLt; have := r₃.isLt
        have := c₁.isLt; have := c₂.isLt; have := c₃.isLt
        simp only [mobiusLadder_adj, boxProd_adj, pathGraph_adj, Fin.ext_iff] at hadj1 hadj2 hne
        omega
  rw [hdel_eq] at hsec; exact secureDominationNumber_le_of_isSecureDominatingSet hsec

/-- Forbidden `1010` pattern on `pathGraph 2 □ pathGraph n`. -/
theorem not_pattern_1010_pathGraph_two {n c : ℕ} (hc : c + 3 < n)
    {S : Finset (Fin 2 × Fin n)}
    (hS : IsSecureDominatingSet (pathGraph 2 □ pathGraph n) (S : Set (Fin 2 × Fin n))) :
    ¬ (colType S ⟨c, by omega⟩ = 1 ∧ colType S ⟨c + 1, by omega⟩ = 0 ∧
        colType S ⟨c + 2, by omega⟩ = 1 ∧ colType S ⟨c + 3, by omega⟩ = 0) := by
  rintro ⟨ht0, ht1, ht2, ht3⟩
  let c0 : Fin n := ⟨c, by omega⟩; let c1 : Fin n := ⟨c + 1, by omega⟩
  let c2 : Fin n := ⟨c + 2, by omega⟩; let c3 : Fin n := ⟨c + 3, by omega⟩
  obtain ⟨r, hr0⟩ := Finset.card_eq_one.mp ht0
  have hr_rev_not : (r.rev, c0) ∉ S := fun h ↦ by
    have hmem := (mem_colFinset S c0 r.rev).mpr h
    rw [hr0, Finset.mem_singleton, Fin.ext_iff, Fin.val_rev] at hmem; have := r.isLt; omega
  have hc1_empty := (colType_eq_zero_iff S c1).mp ht1
  have hc3_empty := (colType_eq_zero_iff S c3).mp ht3
  have honly_c1 : ∀ u : Fin 2 × Fin n,
      u ∈ S → (pathGraph 2 □ pathGraph n).Adj (r.rev, c1) u → u = (r.rev, c2) := by
    rintro ⟨ru, cu⟩ huS hadj; have := r.isLt; have := ru.isLt
    simp only [boxProd_adj, pathGraph_adj, Fin.ext_iff, Fin.val_rev, c1] at hadj
    rcases hadj with ⟨_, hcu⟩ | ⟨hcu2 | hcu0, _⟩
    · exact absurd ((Fin.ext hcu : c1 = cu) ▸ huS) (hc1_empty ru)
    · exact Prod.ext (Fin.ext (by simp only [Fin.val_rev]; omega)) (Fin.ext (by dsimp [c2]; omega))
    · have hcu' : cu = c0 := Fin.ext (by dsimp [c0]; omega)
      have hru' : ru = r.rev := Fin.ext (by simp only [Fin.val_rev]; omega)
      subst hcu' hru'; exact absurd huS hr_rev_not
  obtain ⟨u, huS, hadj_c1⟩ := hS.isDominatingSet (r.rev, c1) (hc1_empty r.rev)
  have hr_rev_c2 : (r.rev, c2) ∈ S := honly_c1 u huS hadj_c1 ▸ huS
  obtain ⟨r', hr'2⟩ := Finset.card_eq_one.mp ht2
  have hr'eq : r' = r.rev := by
    have := (mem_colFinset S c2 r.rev).mpr hr_rev_c2
    rwa [hr'2, Finset.mem_singleton, eq_comm] at this
  subst hr'eq
  have hr_c2_not : (r, c2) ∉ S := fun h ↦ by
    have hmem := (mem_colFinset S c2 r).mpr h
    rw [hr'2, Finset.mem_singleton, Fin.ext_iff, Fin.val_rev] at hmem; have := r.isLt; omega
  obtain ⟨w, hwS, hvw, hdom_move⟩ :=
    (isSecureDominatingSet_iff_forall_notMem _ _).mp hS (r.rev, c1) (hc1_empty r.rev)
  have hw_eq := honly_c1 w hwS hvw; subst hw_eq
  obtain ⟨⟨rz, cz⟩, hz_mem, hz_adj⟩ := hdom_move (r, c2) (by simp [hr_c2_not, c1, c2, Fin.ext_iff])
  have := r.isLt; have := rz.isLt
  simp only [boxProd_adj, pathGraph_adj, Fin.ext_iff, c2] at hz_adj
  rcases hz_mem with ⟨hzS, hzne⟩ | hzeq
  · rcases hz_adj with ⟨_, hcz⟩ | ⟨hcz3 | hcz1, _⟩
    · exact hzne (Prod.ext (Fin.ext (by simp only [Fin.val_rev]; omega)) (Fin.ext hcz.symm))
    · exact hc3_empty rz ((Fin.ext (by dsimp [c3]; omega) : cz = c3) ▸ hzS)
    · exact hc1_empty rz ((Fin.ext (by dsimp [c1]; omega) : cz = c1) ▸ hzS)
  · simp only [Set.mem_singleton_iff, Prod.mk.injEq, Fin.ext_iff, Fin.val_rev, c1] at hzeq; omega

end ColumnCountingAndBlocks

/-! ### 5. Explicit Upper-Bound Constructions -/

section UpperBounds

private instance instDecidableRelBoxProdAdj {V W : Type*} [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj] :
    DecidableRel (G □ H).Adj :=
  fun x y ↦ decidable_of_iff' (G.Adj x.1 y.1 ∧ x.2 = y.2 ∨ H.Adj x.2 y.2 ∧ x.1 = y.1) Iff.rfl

private def IsStronglySecure {W : Type*} (G₂ : SimpleGraph W) (S₂ : Finset W) : Prop :=
  ∀ v, v ∉ S₂ → ∃ w ∈ S₂, G₂.Adj v w ∧
    ∀ z, z ∉ S₂ → z ≠ v → G₂.Adj z w → ∃ u ∈ S₂, u ≠ w ∧ G₂.Adj z u

private lemma isSecureDominatingSet_preimage_of_cover {V W : Type*}
    {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    {S₂ : Finset W} (hS₂ : IsStronglySecure G₂ S₂) (f : V → W)
    (hom : ∀ {x y}, G₁.Adj x y → G₂.Adj (f x) (f y))
    (hlift : ∀ x y₂, G₂.Adj (f x) y₂ → ∃ y₁, G₁.Adj x y₁ ∧ f y₁ = y₂)
    (hinj : ∀ {w v z}, G₁.Adj v w → G₁.Adj z w → f z = f v → z = v) :
    IsSecureDominatingSet G₁ (f ⁻¹' (S₂ : Set W)) := by
  refine isSecureDominatingSet_of_local fun v hv ↦ ?_
  obtain ⟨w₂, hw₂, hvw₂, hz₂⟩ := hS₂ (f v) hv
  obtain ⟨w₁, hvw₁, hfw⟩ := hlift v w₂ hvw₂
  refine ⟨w₁, by change f w₁ ∈ S₂; rwa [hfw], hvw₁, fun z hzS hzv hzw₁ ↦ Or.inr ?_⟩
  obtain ⟨u₂, hu₂, huw₂, hzu₂⟩ :=
    hz₂ (f z) hzS (fun h ↦ hzv (hinj hvw₁ hzw₁ h)) (hfw ▸ hom hzw₁)
  obtain ⟨u₁, hzu₁, hfu⟩ := hlift z u₂ hzu₂
  exact ⟨u₁, by change f u₁ ∈ S₂; rwa [hfu], fun h ↦ huw₂ (by rw [← hfu, h, hfw]), hzu₁⟩

lemma cycleGraph_adj_mod_iff {q : ℕ} (hq : 3 ≤ q) (i j : Fin q) :
    (cycleGraph q).Adj i j ↔ (i.val + 1) % q = j.val ∨ (j.val + 1) % q = i.val := by
  have := i.isLt; have := j.isLt; rw [cycleGraph_adj_val_iff hq]
  by_cases h1 : i.val + 1 < q <;> by_cases h2 : j.val + 1 < q
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]; omega
  · rw [Nat.mod_eq_of_lt h1, show j.val + 1 = q by omega, Nat.mod_self]; omega
  · rw [show i.val + 1 = q by omega, Nat.mod_self, Nat.mod_eq_of_lt h2]; omega
  · rw [show i.val + 1 = q by omega, show j.val + 1 = q by omega, Nat.mod_self]; omega

private lemma mod_mul_mod (a m k : ℕ) : a % (m * k) % k = a % k := by
  conv_rhs => rw [← Nat.div_add_mod' a (m * k), show a / (m * k) * (m * k) + a % (m * k) =
    a % (m * k) + (a / (m * k) * m) * k by ring, Nat.add_mul_mod_self_right]

private lemma add_one_mod_inj {k x y : ℕ} (hx : x < k) (hy : y < k)
    (h : (x + 1) % k = (y + 1) % k) : x = y := by
  by_cases h1 : x + 1 < k <;> by_cases h2 : y + 1 < k
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h; omega
  · rw [Nat.mod_eq_of_lt h1, show y + 1 = k by omega, Nat.mod_self] at h; omega
  · rw [show x + 1 = k by omega, Nat.mod_self, Nat.mod_eq_of_lt h2] at h; omega
  · omega

private def finMulEquiv {m k : ℕ} (hk0 : 0 < k) : Fin m × Fin k ≃ Fin (m * k) where
  toFun p := ⟨p.1.val * k + p.2.val, by have := p.1.isLt; have := p.2.isLt; nlinarith⟩
  invFun i := (⟨i.val / k, Nat.div_lt_of_lt_mul (by have := i.isLt; nlinarith)⟩,
    ⟨i.val % k, Nat.mod_lt _ hk0⟩)
  left_inv := fun ⟨q, c⟩ ↦ by
    ext <;> dsimp only
    · rw [add_comm, Nat.add_mul_div_right _ _ hk0,
        Nat.div_eq_zero_iff.mpr (Or.inr c.isLt), zero_add]
    · rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt c.isLt]
  right_inv i := Fin.ext (Nat.div_add_mod' i.val k)

private lemma cycle_cover_hom {m k : ℕ} (hk : 3 ≤ k) (hm : 1 ≤ m) {c₁ c₂ : Fin (m * k)}
    (hc : (cycleGraph (m * k)).Adj c₁ c₂) :
    (cycleGraph k).Adj ⟨c₁.val % k, Nat.mod_lt _ (by omega)⟩
      ⟨c₂.val % k, Nat.mod_lt _ (by omega)⟩ := by
  rw [cycleGraph_adj_mod_iff (by nlinarith)] at hc; rw [cycleGraph_adj_mod_iff hk]; dsimp only
  rcases hc with h | h <;> [left; right] <;> rw [Nat.mod_add_mod, ← mod_mul_mod (_ + 1) m k, h]

private lemma cycle_cover_lift {m k : ℕ} (hk : 3 ≤ k) (hm : 1 ≤ m) (c : Fin (m * k)) (c₂ : Fin k)
    (hc : (cycleGraph k).Adj ⟨c.val % k, Nat.mod_lt _ (by omega)⟩ c₂) :
    ∃ c₁ : Fin (m * k), (cycleGraph (m * k)).Adj c c₁ ∧ c₁.val % k = c₂.val := by
  have hn3 : 3 ≤ m * k := by nlinarith
  rw [cycleGraph_adj_mod_iff hk] at hc; dsimp only at hc; rcases hc with hc | hc
  · exact ⟨⟨(c.val + 1) % (m * k), Nat.mod_lt _ (by omega)⟩,
      (cycleGraph_adj_mod_iff hn3 _ _).mpr (Or.inl rfl),
      by dsimp; rw [mod_mul_mod, ← Nat.mod_add_mod]; exact hc⟩
  · let c₁ : Fin (m * k) := ⟨(c.val + (m * k - 1)) % (m * k), Nat.mod_lt _ (by omega)⟩
    have hc₁ : (c₁.val + 1) % (m * k) = c.val := by
      dsimp [c₁]; rw [Nat.mod_add_mod, show c.val + (m * k - 1) + 1 = c.val + 1 * (m * k) by omega,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt c.isLt]
    refine ⟨c₁, (cycleGraph_adj_mod_iff hn3 _ _).mpr (Or.inr hc₁),
      add_one_mod_inj (Nat.mod_lt _ (by omega)) c₂.isLt ?_⟩
    rw [Nat.mod_add_mod, ← mod_mul_mod (c₁.val + 1) m k, hc₁, hc]

private lemma boxProd_cycleGraph_cover_le {d k m n : ℕ} (hk : 3 ≤ k) (hm : 1 ≤ m)
    (hnm : n = m * k) (G : SimpleGraph (Fin d))
    (S₂ : Finset (Fin d × Fin k)) (hS₂ : IsStronglySecure (G □ cycleGraph k) S₂) :
    secureDominationNumber (G □ cycleGraph n) ≤ m * S₂.card := by
  subst hnm; have hn3 : 3 ≤ m * k := by nlinarith
  have hk0 : 0 < k := by omega
  let f : Fin d × Fin (m * k) → Fin d × Fin k := fun x ↦ (x.1, ⟨x.2.val % k, Nat.mod_lt _ hk0⟩)
  have hsec := isSecureDominatingSet_preimage_of_cover hS₂ f
    (fun {x y} hadj ↦ (boxProd_adj.mp hadj).elim
      (fun ⟨hG, heq⟩ ↦ boxProd_adj.mpr (Or.inl ⟨hG, by simp [f, heq]⟩))
      fun ⟨hc, hr⟩ ↦ boxProd_adj.mpr (Or.inr ⟨cycle_cover_hom hk hm hc, hr⟩))
    (fun ⟨r, c⟩ ⟨r₂, c₂⟩ hadj ↦ (boxProd_adj.mp hadj).elim
      (fun ⟨hG, heq⟩ ↦ ⟨(r₂, c), boxProd_adj.mpr (Or.inl ⟨hG, rfl⟩), Prod.ext rfl heq⟩)
      fun ⟨hc, hr⟩ ↦ by
        dsimp [f] at hc hr; subst hr
        obtain ⟨c₁, hc₁, hmod₁⟩ := cycle_cover_lift hk hm c c₂ hc
        exact ⟨(r, c₁), boxProd_adj.mpr (Or.inr ⟨hc₁, rfl⟩), Prod.ext rfl (Fin.ext hmod₁)⟩)
    (fun {w v z} hvw hzw hfz ↦ by
      rcases w with ⟨rw, cw⟩; rcases v with ⟨rv, cv⟩; rcases z with ⟨rz, cz⟩
      have hrzv : rz = rv := congrArg Prod.fst hfz
      have hczv : cz.val % k = cv.val % k := by simpa [f, Fin.ext_iff] using congrArg Prod.snd hfz
      subst hrzv
      rcases boxProd_adj.mp hvw with ⟨_, rfl⟩ | ⟨hcv, _⟩ <;>
        rcases boxProd_adj.mp hzw with ⟨_, heq⟩ | ⟨hcz, _⟩
      · exact Prod.ext rfl heq
      · exfalso; dsimp only at hcz; have h := cycle_cover_hom hk hm hcz
        have h' : (⟨cz.val % k, Nat.mod_lt _ hk0⟩ : Fin k) = ⟨cv.val % k, Nat.mod_lt _ hk0⟩ :=
          Fin.ext hczv
        rw [h'] at h; exact (cycleGraph k).irrefl h
      · exfalso; dsimp only at hcv heq; subst heq; have h := cycle_cover_hom hk hm hcv
        have h' : (⟨cv.val % k, Nat.mod_lt _ hk0⟩ : Fin k) = ⟨cz.val % k, Nat.mod_lt _ hk0⟩ :=
          Fin.ext hczv.symm
        rw [h'] at h; exact (cycleGraph k).irrefl h
      · dsimp only at hcv hcz; refine congrArg₂ Prod.mk rfl (Fin.ext ?_)
        have hno2 : ∀ a : ℕ, a < k → (a + 2) % k ≠ a := fun a _ h2 ↦ by
          by_cases hlt2 : a + 2 < k
          · rw [Nat.mod_eq_of_lt hlt2] at h2; omega
          · rw [show a + 2 = (a + 2 - k) + 1 * k by omega, Nat.add_mul_mod_self_right,
              Nat.mod_eq_of_lt (by omega)] at h2; omega
        rw [cycleGraph_adj_mod_iff hn3] at hcv hcz
        rcases hcv with h1 | h1 <;> rcases hcz with h2 | h2
        · exact add_one_mod_inj cz.isLt cv.isLt (h2.trans h1.symm)
        · exfalso
          have e1 : (cv.val % k + 1) % k = cw.val % k := by
            rw [Nat.mod_add_mod, ← mod_mul_mod (cv.val + 1) m k, h1]
          have e2 : (cw.val % k + 1) % k = cv.val % k := by
            rw [Nat.mod_add_mod, ← mod_mul_mod (cw.val + 1) m k, h2, hczv]
          rw [← e1, Nat.mod_add_mod, show cv.val % k + 1 + 1 = cv.val % k + 2 by omega] at e2
          exact hno2 (cv.val % k) (Nat.mod_lt _ hk0) e2
        · exfalso
          have e1 : (cw.val % k + 1) % k = cv.val % k := by
            rw [Nat.mod_add_mod, ← mod_mul_mod (cw.val + 1) m k, h1]
          have e2 : (cv.val % k + 1) % k = cw.val % k := by
            rw [← hczv, Nat.mod_add_mod, ← mod_mul_mod (cz.val + 1) m k, h2]
          rw [← e2, Nat.mod_add_mod, show cv.val % k + 1 + 1 = cv.val % k + 2 by omega] at e1
          exact hno2 (cv.val % k) (Nat.mod_lt _ hk0) e1
        · exact h2.symm.trans h1)
  let e : Fin m × (Fin d × Fin k) ≃ Fin d × Fin (m * k) :=
    (Equiv.prodAssoc (Fin m) (Fin d) (Fin k)).symm.trans
      (((Equiv.prodComm (Fin m) (Fin d)).prodCongr (Equiv.refl (Fin k))).trans
        ((Equiv.prodAssoc (Fin d) (Fin m) (Fin k)).trans
          ((Equiv.refl (Fin d)).prodCongr (finMulEquiv hk0))))
  let S₁ : Finset (Fin d × Fin (m * k)) :=
    ((Finset.univ : Finset (Fin m)) ×ˢ S₂).map e.toEmbedding
  have hcoe : (S₁ : Set (Fin d × Fin (m * k))) = f ⁻¹' (S₂ : Set (Fin d × Fin k)) := by
    ext ⟨r, i⟩
    have : e.symm (r, i) =
        (⟨i.val / k, Nat.div_lt_of_lt_mul (by have := i.isLt; nlinarith)⟩, f (r, i)) := rfl
    simp [S₁, this]
  rw [← hcoe] at hsec
  exact (secureDominationNumber_le_of_isSecureDominatingSet hsec).trans_eq (by simp [S₁])

/-- Upper bound for `pathGraph 2 □ cycleGraph n` when `n ≡ 0 (mod 8)`. -/
theorem secureDominationNumber_pathGraph_two_boxProd_cycleGraph_le_of_mod_eight_eq_zero {n : ℕ}
    (hmod : n % 8 = 0) :
    secureDominationNumber (pathGraph 2 □ cycleGraph n) ≤ 3 * n / 4 := by
  by_cases hn0 : n = 0
  · subst hn0; have : IsEmpty (Fin 2 × Fin 0) := ⟨fun x ↦ x.2.elim0⟩; simp
  · let S₈ : Finset (Fin 2 × Fin 8) := {(0, 1), (1, 2), (0, 4), (1, 4), (0, 6), (1, 7)}
    have h := boxProd_cycleGraph_cover_le (n := n) (m := n / 8) (by omega) (by omega) (by omega)
      (pathGraph 2) S₈ (by unfold IsStronglySecure; decide)
    rw [(by decide : S₈.card = 6)] at h; omega

/-- Upper bound for the Möbius ladder $M_{2n}$ when `n ≡ 4 (mod 8)`. -/
theorem secureDominationNumber_mobiusLadder_le_of_mod_eight_eq_four {n : ℕ} (hmod : n % 8 = 4) :
    secureDominationNumber (mobiusLadder n) ≤ 3 * n / 4 := by
  let m := n / 8; have hn : n = 8 * m + 4 := by omega
  have h2n : 2 * n = (2 * m + 1) * 8 := by omega
  have h2n0 : 0 < 2 * n := by omega
  have hmod2n : ∀ a : ℕ, a % (2 * n) % 8 = a % 8 := fun a ↦ by rw [h2n, mod_mul_mod]
  have hmodn8 : ∀ a : ℕ, (a + n) % 8 = (a % 8 + 4) % 8 := fun a ↦ by
    rw [hn, show a + (8 * m + 4) = a + 4 + m * 8 by ring, Nat.add_mul_mod_self_right,
      Nat.mod_add_mod]
  rw [Iso.secureDominationNumber_eq (mobiusLadderCycleIso (by omega : 2 ≤ n))]
  let S₀ : Finset (Fin 8) := {1, 3, 6}
  have hS₀ : IsStronglySecure (mobiusLadderCycle 4) S₀ := by unfold IsStronglySecure; decide
  let f : Fin (2 * n) → Fin 8 := fun u ↦ ⟨u.val % 8, Nat.mod_lt _ (by omega)⟩
  have hsec := isSecureDominatingSet_preimage_of_cover hS₀ f
    (fun {u v} hadj ↦ by
      rw [mobiusLadderCycle_adj] at hadj ⊢; rcases hadj with hc | ⟨_, hch⟩
      · left; rw [cycleGraph_adj_mod_iff (by omega)] at hc
        rw [cycleGraph_adj_mod_iff (by omega)]; dsimp [f]
        rcases hc with h | h <;> [left; right] <;> rw [Nat.mod_add_mod, ← hmod2n (_ + 1), h]
      · right; refine ⟨by omega, ?_⟩; dsimp [f]; rw [← hch, hmod2n, hmodn8])
    (fun u y₂ hadj ↦ by
      rw [mobiusLadderCycle_adj, cycleGraph_adj_mod_iff (by omega)] at hadj; dsimp [f] at hadj
      rcases hadj with (hc | hc) | ⟨_, hch⟩
      · refine ⟨⟨(u.val + 1) % (2 * n), Nat.mod_lt _ h2n0⟩,
          Or.inl ((cycleGraph_adj_mod_iff (by omega) _ _).mpr (Or.inl rfl)), Fin.ext ?_⟩
        dsimp [f]; rw [hmod2n, ← Nat.mod_add_mod]; exact hc
      · let u₁ : Fin (2 * n) := ⟨(u.val + (2 * n - 1)) % (2 * n), Nat.mod_lt _ h2n0⟩
        have hu₁ : (u₁.val + 1) % (2 * n) = u.val := by
          dsimp [u₁]; rw [Nat.mod_add_mod, show u.val + (2 * n - 1) + 1 = u.val + 1 * (2 * n)
            by omega, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt u.isLt]
        refine ⟨u₁, Or.inl ((cycleGraph_adj_mod_iff (by omega) _ _).mpr (Or.inr hu₁)),
          Fin.ext (add_one_mod_inj (Nat.mod_lt _ (by omega)) y₂.isLt ?_)⟩
        dsimp [f]; rw [Nat.mod_add_mod, ← hmod2n (u₁.val + 1), hu₁, hc]
      · refine ⟨⟨(u.val + n) % (2 * n), Nat.mod_lt _ h2n0⟩, Or.inr ⟨by omega, rfl⟩, Fin.ext ?_⟩
        dsimp [f]; rw [hmod2n, hmodn8]; exact hch)
    (fun {w v z} hvw hzw hfz ↦ by
      have hdist : ∀ r : Fin 8, (r.val + 1) % 8 ≠ (r.val + 7) % 8 ∧
          (r.val + 1) % 8 ≠ (r.val + 4) % 8 ∧ (r.val + 7) % 8 ≠ (r.val + 4) % 8 := by decide
      have hmod8 : ∀ x : Fin (2 * n), (mobiusLadderCycle n).Adj x w →
          (x.val = (w.val + 1) % (2 * n) ∧ x.val % 8 = ((f w).val + 1) % 8) ∨
          (x.val = (w.val + (2 * n - 1)) % (2 * n) ∧ x.val % 8 = ((f w).val + 7) % 8) ∨
          (x.val = (w.val + n) % (2 * n) ∧ x.val % 8 = ((f w).val + 4) % 8) := fun x hx ↦ by
        have hsym := (mobiusLadderCycle n).adj_symm hx
        rw [mobiusLadderCycle_adj, cycleGraph_adj_mod_iff (by omega)] at hsym
        rcases hsym with (h1 | h1) | ⟨_, hch⟩
        · refine Or.inl ⟨h1.symm, ?_⟩; dsimp [f]; rw [← h1, hmod2n, Nat.mod_add_mod]
        · have hx_eq : x.val = (w.val + (2 * n - 1)) % (2 * n) :=
            add_one_mod_inj x.isLt (Nat.mod_lt _ h2n0) (by
              rw [h1, Nat.mod_add_mod, show w.val + (2 * n - 1) + 1 = w.val + 1 * (2 * n) by omega,
                Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt w.isLt])
          refine Or.inr (Or.inl ⟨hx_eq, ?_⟩); dsimp [f]; rw [hx_eq, hmod2n,
            show w.val + (2 * n - 1) = w.val + 7 + 2 * m * 8 by omega,
            Nat.add_mul_mod_self_right, Nat.mod_add_mod]
        · refine Or.inr (Or.inr ⟨hch.symm, ?_⟩); dsimp [f]; rw [← hch, hmod2n, hmodn8]
      have hz8 : z.val % 8 = v.val % 8 := congrArg Fin.val hfz; have hd := hdist (f w)
      rcases hmod8 v hvw with ⟨hv1, hv2⟩ | ⟨hv1, hv2⟩ | ⟨hv1, hv2⟩ <;>
        rcases hmod8 z hzw with ⟨hz1, hz2⟩ | ⟨hz1, hz2⟩ | ⟨hz1, hz2⟩ <;>
        first | exact Fin.ext (hz1.trans hv1.symm) | omega)
  let e : Fin (2 * m + 1) × Fin 8 ≃ Fin (2 * n) :=
    (finMulEquiv (m := 2 * m + 1) (by omega : 0 < 8)).trans (finCongr h2n.symm)
  let S₁ : Finset (Fin (2 * n)) := ((Finset.univ : Finset (Fin (2 * m + 1))) ×ˢ S₀).map
    e.toEmbedding
  have hcoe : (S₁ : Set (Fin (2 * n))) = f ⁻¹' (S₀ : Set (Fin 8)) := by
    ext u
    have : e.symm u = (⟨u.val / 8, by have := u.isLt; omega⟩, f u) := rfl
    simp [S₁, this]
  rw [← hcoe] at hsec
  have hcard : S₁.card = (2 * m + 1) * 3 := by
    have hS₀_card : S₀.card = 3 := by decide
    simp [S₁, hS₀_card]
  exact (secureDominationNumber_le_of_isSecureDominatingSet hsec).trans (by omega)

/-- Subadditivity of $\gamma_s(G \mathbin{\square} P_{a + b})$ via spanning disjoint sum. -/
theorem boxProd_pathGraph_sum_le {V : Type*} [Fintype V] (G : SimpleGraph V) (a b : ℕ) :
    secureDominationNumber (G □ pathGraph (a + b)) ≤
      secureDominationNumber (G □ pathGraph a) + secureDominationNumber (G □ pathGraph b) := by
  let e : (V × Fin a) ⊕ (V × Fin b) ≃ V × Fin (a + b) :=
    { toFun := fun
        | .inl (u, i) => (u, ⟨i.val, by omega⟩)
        | .inr (u, j) => (u, ⟨a + j.val, by omega⟩)
      invFun := fun (u, c) ↦
        if hlt : c.val < a then .inl (u, ⟨c.val, hlt⟩) else .inr (u, ⟨c.val - a, by omega⟩)
      left_inv := by
        rintro (⟨u, i⟩ | ⟨u, j⟩) <;> [simp [i.isLt];
          (simp only [show ¬ a + j.val < a by omega, dite_false, Sum.inr.injEq, Prod.mk.injEq,
            true_and]; ext; dsimp only; omega)]
      right_inv := fun ⟨_, c⟩ ↦ by
        by_cases hlt : c.val < a <;> [simp [hlt]; (simp only [hlt, dite_false]; ext <;>
          [rfl; (dsimp only; omega)])] }
  have hle : (G □ pathGraph a) ⊕g (G □ pathGraph b) ≤ (G □ pathGraph (a + b)).comap e := by
    rintro (⟨u₁, i₁⟩ | ⟨u₁, j₁⟩) (⟨u₂, i₂⟩ | ⟨u₂, j₂⟩) h
    · simpa [e, boxProd_adj, pathGraph_adj, Fin.ext_iff] using h
    · simp at h
    · simp at h
    · simp only [sum_adj_inr, boxProd_adj, pathGraph_adj, Fin.ext_iff] at h
      simp only [comap_adj, e, Equiv.coe_fn_mk, boxProd_adj, pathGraph_adj, Fin.ext_iff]
      exact h.imp (fun ⟨hG, heq⟩ ↦ ⟨hG, by omega⟩) fun ⟨hp, hr⟩ ↦ ⟨by omega, hr⟩
  exact ((Iso.secureDominationNumber_eq (⟨e, Iff.rfl⟩ :
    (G □ pathGraph (a + b)).comap e ≃g G □ pathGraph (a + b))).symm.trans_le
    (secureDominationNumber_anti hle)).trans_eq (secureDominationNumber_sum _ _)

private abbrev rowP2 (c : ℕ) : ℕ := ((c + 1) / 4 + (c + 1)) % 2

private lemma p2_path_four_mul_add_one_le (q : ℕ) :
    secureDominationNumber (pathGraph 2 □ pathGraph (4 * q + 1)) ≤ 3 * q + 1 := by
  let S : Finset (Fin 2 × Fin (4 * q + 1)) :=
    Finset.univ.filter fun x ↦ x.2.val % 4 ≠ 2 ∧ x.1.val = rowP2 x.2.val
  have hsec : IsSecureDominatingSet (pathGraph 2 □ pathGraph (4 * q + 1))
      (S : Set (Fin 2 × Fin (4 * q + 1))) := by
    refine isSecureDominatingSet_of_local fun ⟨r, c⟩ hv ↦ ?_
    have hr := r.isLt; have hc := c.isLt
    simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_univ, true_and, rowP2] at hv
    let t := c.val / 4
    rcases (show c.val % 4 = 0 ∨ c.val % 4 = 1 ∨ c.val % 4 = 2 ∨ c.val % 4 = 3 by omega) with
      hm | hm | hm | hm
    · have hne : r.val ≠ (t + 1) % 2 := fun h ↦ hv ⟨by omega, by omega⟩
      refine ⟨(⟨(t + 1) % 2, by omega⟩, c), by simp [S, rowP2, t]; omega,
        Or.inl ⟨by simp [pathGraph_adj]; omega, rfl⟩, fun ⟨rz, cz⟩ _ hzv hzw ↦ Or.inr ?_⟩
      have := rz.isLt; have := cz.isLt
      rw [boxProd_adj] at hzw; dsimp only at hzw; simp only [pathGraph_adj, Fin.ext_iff] at hzw
      rcases hzw with ⟨hrz, hcz⟩ | ⟨hcz, hrz⟩
      · exact absurd (congrArg₂ Prod.mk (Fin.ext (by omega)) (Fin.ext hcz)) hzv
      · exact ⟨(⟨t % 2, by omega⟩, cz), by simp [S, rowP2]; omega,
          by intro h; simp [Fin.ext_iff] at h; omega, Or.inl ⟨by simp [pathGraph_adj]; omega, rfl⟩⟩
    · have hne : r.val ≠ t % 2 := fun h ↦ hv ⟨by omega, by omega⟩
      refine ⟨(⟨(t + 1) % 2, by omega⟩, ⟨4 * t, by omega⟩), by simp [S, rowP2, t]; omega,
        Or.inr ⟨by simp [pathGraph_adj]; omega, Fin.ext (by dsimp; omega)⟩,
        fun ⟨rz, cz⟩ _ hzv hzw ↦ Or.inr ?_⟩
      have := rz.isLt; have := cz.isLt
      rw [boxProd_adj] at hzw; dsimp only at hzw; simp only [pathGraph_adj, Fin.ext_iff] at hzw
      rcases hzw with ⟨hrz, hcz⟩ | ⟨hcz | hcz, hrz⟩
      · exact ⟨(⟨t % 2, by omega⟩, c), by simp [S, rowP2]; omega,
          by intro h; simp [Fin.ext_iff] at h; omega,
          Or.inr ⟨by simp [pathGraph_adj]; omega, Fin.ext (by dsimp at *; omega)⟩⟩
      · exact ⟨(⟨t % 2, by omega⟩, cz), by simp [S, rowP2]; omega,
          by intro h; simp [Fin.ext_iff] at h; omega, Or.inl ⟨by simp [pathGraph_adj]; omega, rfl⟩⟩
      · exact absurd (congrArg₂ Prod.mk (Fin.ext (by omega)) (Fin.ext (by omega))) hzv
    · by_cases hrt : r.val = t % 2
      · refine ⟨(r, ⟨4 * t + 1, by omega⟩), by simp [S, rowP2, hrt]; omega,
          Or.inr ⟨by simp [pathGraph_adj]; omega, rfl⟩, fun ⟨rz, cz⟩ _ hzv hzw ↦ Or.inr ?_⟩
        have := rz.isLt; have := cz.isLt
        rw [boxProd_adj] at hzw; dsimp only at hzw; simp only [pathGraph_adj, Fin.ext_iff] at hzw
        refine ⟨(⟨(t + 1) % 2, by omega⟩, ⟨4 * t, by omega⟩), by simp [S, rowP2]; omega,
          by intro h; simp [Fin.ext_iff] at h, ?_⟩
        rcases hzw with ⟨hrz, hcz⟩ | ⟨hcz | hcz, hrz⟩
        · exact Or.inr ⟨by simp [pathGraph_adj]; omega, Fin.ext (by dsimp; omega)⟩
        · exact Or.inl ⟨by simp [pathGraph_adj]; omega, Fin.ext (by dsimp; omega)⟩
        · exact absurd (congrArg₂ Prod.mk (Fin.ext hrz) (Fin.ext (by omega))) hzv
      · refine ⟨(r, ⟨4 * t + 3, by omega⟩), by simp [S, rowP2]; omega,
          Or.inr ⟨by simp [pathGraph_adj]; omega, rfl⟩, fun ⟨rz, cz⟩ _ hzv hzw ↦ Or.inr ?_⟩
        have := rz.isLt; have := cz.isLt
        rw [boxProd_adj] at hzw; dsimp only at hzw; simp only [pathGraph_adj, Fin.ext_iff] at hzw
        refine ⟨(⟨t % 2, by omega⟩, ⟨4 * t + 4, by omega⟩), by simp [S, rowP2]; omega,
          by intro h; simp [Fin.ext_iff] at h, ?_⟩
        rcases hzw with ⟨hrz, hcz⟩ | ⟨hcz | hcz, hrz⟩
        · exact Or.inr ⟨by simp [pathGraph_adj]; omega, Fin.ext (by dsimp; omega)⟩
        · exact absurd (congrArg₂ Prod.mk (Fin.ext hrz) (Fin.ext (by omega))) hzv
        · exact Or.inl ⟨by simp [pathGraph_adj]; omega, Fin.ext (by dsimp; omega)⟩
    · have hne : r.val ≠ (t + 1) % 2 := fun h ↦ hv ⟨by omega, by omega⟩
      refine ⟨(⟨t % 2, by omega⟩, ⟨4 * t + 4, by omega⟩), by simp [S, rowP2]; omega,
        Or.inr ⟨by simp [pathGraph_adj]; omega, Fin.ext (by dsimp; omega)⟩,
        fun ⟨rz, cz⟩ _ hzv hzw ↦ Or.inr ?_⟩
      have := rz.isLt; have := cz.isLt
      rw [boxProd_adj] at hzw; dsimp only at hzw; simp only [pathGraph_adj, Fin.ext_iff] at hzw
      rcases hzw with ⟨hrz, hcz⟩ | ⟨hcz | hcz, hrz⟩
      · exact ⟨(⟨(t + 1) % 2, by omega⟩, c), by simp [S, rowP2]; omega,
          by intro h; simp [Fin.ext_iff] at h; omega,
          Or.inr ⟨by simp [pathGraph_adj]; omega, Fin.ext (by dsimp at *; omega)⟩⟩
      · exact absurd (congrArg₂ Prod.mk (Fin.ext (by omega)) (Fin.ext (by omega))) hzv
      · exact ⟨(⟨(t + 1) % 2, by omega⟩, cz), by simp [S, rowP2]; omega,
          by intro h; simp [Fin.ext_iff] at h; omega, Or.inl ⟨by simp [pathGraph_adj]; omega, rfl⟩⟩
  have hcol : ∀ i : Fin (4 * q + 1), colType S i = if i.val % 4 = 2 then 0 else 1 := fun i ↦ by
    split_ifs with h2
    · rw [colType_eq_zero_iff]; intro v; simp [S, h2]
    · rw [colType_def, show colFinset S i = {⟨rowP2 i.val, Nat.mod_lt _ (by omega)⟩}
        by ext v; have := v.isLt; simp [mem_colFinset, S, h2, Fin.ext_iff], Finset.card_singleton]
  have hcard : S.card = 3 * q + 1 := by
    rw [← sum_colType_eq_card S, Finset.sum_congr rfl fun i _ ↦ hcol i,
      Fin.sum_univ_eq_sum_range (fun j ↦ if j % 4 = 2 then 0 else 1) (4 * q + 1)]
    clear * -; induction q with
    | zero => decide
    | succ k ih =>
      rw [show 4 * (k + 1) + 1 = (4 * k + 1) + 4 by ring,
        Finset.sum_range_add _ (4 * k + 1) 4, ih]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]; split_ifs <;> omega
  exact (secureDominationNumber_le_of_isSecureDominatingSet hsec).trans_eq hcard

/-- Upper bound $\gamma_s(P_2 \mathbin{\square} P_n) \le \lceil (3n + 1)/4 \rceil$ for `2 ≤ n`. -/
theorem secureDominationNumber_pathGraph_two_boxProd_pathGraph_le {n : ℕ} (hn : 2 ≤ n) :
    secureDominationNumber (pathGraph 2 □ pathGraph n) ≤ ⌈(3 * (n : ℚ) + 1) / 4⌉₊ := by
  rw [ceil_three_mul_add_one_div_four]
  induction n using Nat.strongRecOn with
  | ind m ih =>
    by_cases hm6 : m ≤ 6
    · rcases (show m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 by omega) with rfl | rfl | rfl | rfl | rfl
      · exact secureDominationNumber_le_of_isSecureDominatingSet (S := {(0, 0), (1, 1)}) (by decide)
      · exact secureDominationNumber_le_of_isSecureDominatingSet
          (S := {(0, 0), (1, 1), (0, 2)}) (by decide)
      · exact secureDominationNumber_le_of_isSecureDominatingSet
          (S := {(0, 0), (1, 1), (0, 2), (1, 3)}) (by decide)
      · exact p2_path_four_mul_add_one_le 1
      · exact secureDominationNumber_le_of_isSecureDominatingSet
          (S := {(0, 0), (1, 1), (0, 2), (1, 4), (0, 5)}) (by decide)
    · by_cases hmod1 : m % 4 = 1
      · rw [show m = 4 * (m / 4) + 1 by omega]
        exact (p2_path_four_mul_add_one_le (m / 4)).trans (by omega)
      · obtain ⟨d, rfl⟩ : ∃ d, m = d + 5 := ⟨m - 5, by omega⟩
        have h5 : secureDominationNumber (pathGraph 2 □ pathGraph 5) ≤ 4 :=
          p2_path_four_mul_add_one_le 1
        have hrem := ih d (by omega) (by omega)
        have hsp : secureDominationNumber (pathGraph 2 □ pathGraph (d + 5)) ≤
            secureDominationNumber (pathGraph 2 □ pathGraph 5) +
              secureDominationNumber (pathGraph 2 □ pathGraph d) := by
          conv_lhs => rw [add_comm]
          exact boxProd_pathGraph_sum_le (pathGraph 2) 5 d
        rcases (show d % 4 = 0 ∨ d % 4 = 1 ∨ d % 4 = 2 ∨ d % 4 = 3 by omega) with
          _ | _ | _ | _ <;> omega

/-- Combined upper bound for `pathGraph 2 □ cycleGraph n` across all `n : ℕ`. -/
theorem secureDominationNumber_pathGraph_two_boxProd_cycleGraph_le (n : ℕ) :
    secureDominationNumber (pathGraph 2 □ cycleGraph n) ≤
      if n % 8 = 0 then 3 * n / 4 else ⌈(3 * (n : ℚ) + 1) / 4⌉₊ := by
  split_ifs with hmod
  · exact secureDominationNumber_pathGraph_two_boxProd_cycleGraph_le_of_mod_eight_eq_zero hmod
  · by_cases hn2 : 2 ≤ n
    · exact (secureDominationNumber_boxProd_cycleGraph_le_pathGraph _ _).trans
        (secureDominationNumber_pathGraph_two_boxProd_pathGraph_le hn2)
    · obtain rfl : n = 1 := by omega
      rw [ceil_three_mul_add_one_div_four]
      exact secureDominationNumber_le_of_isSecureDominatingSet (S := {(0, 0)}) (by decide)

/-- Combined upper bound for the Möbius ladder $M_{2n}$ across all `n : ℕ`. -/
theorem secureDominationNumber_mobiusLadder_le (n : ℕ) :
    secureDominationNumber (mobiusLadder n) ≤
      if n % 8 = 4 then 3 * n / 4 else ⌈(3 * (n : ℚ) + 1) / 4⌉₊ := by
  split_ifs with hmod
  · exact secureDominationNumber_mobiusLadder_le_of_mod_eight_eq_four hmod
  · by_cases hn2 : 2 ≤ n
    · exact (secureDominationNumber_mobiusLadder_le_boxProd_pathGraph n).trans
        (secureDominationNumber_pathGraph_two_boxProd_pathGraph_le hn2)
    · rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
      · have : IsEmpty (Fin 2 × Fin 0) := ⟨fun x ↦ x.2.elim0⟩; simp
      · rw [ceil_three_mul_add_one_div_four]
        exact secureDominationNumber_le_of_isSecureDominatingSet (S := {(0, 0)}) (by decide)

/-- Upper bound $\gamma_s(P_3 \mathbin{\square} P_n) \le n + 2$ for `2 ≤ n`. -/
theorem secureDominationNumber_pathGraph_three_boxProd_pathGraph_le {n : ℕ} (hn : 2 ≤ n) :
    secureDominationNumber (pathGraph 3 □ pathGraph n) ≤ n + 2 := by
  let S : Finset (Fin 3 × Fin n) := Finset.univ.filter fun x ↦
    x.1.val = x.2.val % 3 ∨ (x.2.val = 0 ∧ x.1.val = 2) ∨ (x.2.val = n - 1 ∧ x.1.val = n % 3)
  have hmid : ∀ (k : ℕ) (hk : k < n), k % 3 = 1 → ∀ v : Fin 3 × Fin n,
      (pathGraph 3 □ pathGraph n).Adj v (1, ⟨k, hk⟩) →
      ∃ w ∈ S, (pathGraph 3 □ pathGraph n).Adj v w ∧
        ∀ z, z ∉ (S : Set (Fin 3 × Fin n)) → z ≠ v → (pathGraph 3 □ pathGraph n).Adj z w →
          (pathGraph 3 □ pathGraph n).Adj z v ∨ ∃ u ∈ (S : Set (Fin 3 × Fin n)), u ≠ w ∧
            (pathGraph 3 □ pathGraph n).Adj z u := fun k hk hk1 v hvw ↦ by
    refine ⟨(1, ⟨k, hk⟩), by simp [S, hk1], hvw, fun ⟨rz, cz⟩ hzS _ hzw ↦ Or.inr ?_⟩
    have := rz.isLt; have := cz.isLt
    simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_univ, true_and] at hzS
    rw [boxProd_adj] at hzw; dsimp only at hzw; simp only [pathGraph_adj, Fin.ext_iff] at hzw
    by_cases hleft : (cz.val = k ∧ rz.val = 0) ∨ (cz.val + 1 = k ∧ rz.val = 1)
    · exact ⟨(0, ⟨k - 1, by omega⟩), by simp [S]; omega, by intro h; simp [Fin.ext_iff] at h,
        by simp only [boxProd_adj, pathGraph_adj, Fin.ext_iff, Fin.val_zero]; omega⟩
    · have hkn : k + 1 < n := by
        by_contra hge; rcases hzw with ⟨hrz, hcz⟩ | ⟨hcz, hrz⟩ <;>
          [exact hzS (Or.inr (Or.inr ⟨by omega, by omega⟩)); omega]
      refine ⟨(2, ⟨k + 1, hkn⟩), by simp [S]; omega, by intro h; simp [Fin.ext_iff] at h, ?_⟩
      simp only [boxProd_adj, pathGraph_adj, Fin.ext_iff]
      rcases hzw with ⟨hrz, hcz⟩ | ⟨hcz, hrz⟩ <;>
        [exact Or.inr ⟨by omega, by dsimp; omega⟩; exact Or.inl ⟨by dsimp; omega, by omega⟩]
  have hsec : IsSecureDominatingSet (pathGraph 3 □ pathGraph n) (S : Set (Fin 3 × Fin n)) := by
    refine isSecureDominatingSet_of_local fun ⟨r, c⟩ hv ↦ ?_
    have hr := r.isLt; have hc := c.isLt
    simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    by_cases hc1 : c.val % 3 = 1
    · exact hmid c.val hc hc1 (r, c) (Or.inl ⟨by simp [pathGraph_adj]; omega, rfl⟩)
    · rcases (show r.val = 0 ∨ r.val = 1 ∨ r.val = 2 by omega) with hr0 | hr1 | hr2
      · have hc2 : c.val % 3 = 2 := by omega
        have hlt : c.val + 1 < n := by
          by_contra hge; exact hv (Or.inr (Or.inr ⟨by omega, by omega⟩))
        refine ⟨(0, ⟨c.val + 1, hlt⟩), by simp [S]; omega,
          Or.inr ⟨by simp [pathGraph_adj], Fin.ext hr0⟩, fun ⟨rz, cz⟩ hzS hzv hzw ↦ Or.inr ?_⟩
        have := rz.isLt; have := cz.isLt
        simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_univ, true_and] at hzS
        rw [boxProd_adj] at hzw; dsimp only at hzw
        simp only [pathGraph_adj, Fin.ext_iff, Fin.val_zero] at hzw
        have hlt2 : c.val + 2 < n := by
          by_contra hge; rcases hzw with ⟨hrz, hcz⟩ | ⟨hcz | hcz, hrz⟩
          · exact hzS (Or.inr (Or.inr ⟨by omega, by omega⟩))
          · exact hzv (congrArg₂ Prod.mk (Fin.ext (hrz.trans hr0.symm)) (Fin.ext (by omega)))
          · omega
        refine ⟨(1, ⟨c.val + 2, hlt2⟩), by simp [S]; omega,
          by intro h; simp [Fin.ext_iff] at h, ?_⟩
        simp only [boxProd_adj, pathGraph_adj, Fin.ext_iff, Fin.val_one]
        rcases hzw with ⟨_, _⟩ | ⟨hcz | _, hrz⟩ <;> [omega;
          exact absurd (congrArg₂ Prod.mk (Fin.ext (hrz.trans hr0.symm)) (Fin.ext (by omega))) hzv;
          omega]
      · by_cases hc0 : c.val % 3 = 0
        · have hlt : c.val + 1 < n := by
            by_contra hge; exact hv (Or.inr (Or.inr ⟨by omega, by omega⟩))
          exact hmid (c.val + 1) hlt (by omega) (r, c)
            (Or.inr ⟨by simp [pathGraph_adj], Fin.ext hr1⟩)
        · exact hmid (c.val - 1) (by omega) (by omega) (r, c)
            (Or.inr ⟨by simp [pathGraph_adj]; omega, Fin.ext hr1⟩)
      · have hc0 : c.val % 3 = 0 := by omega
        have hc_ge : 3 ≤ c.val := by by_contra hlt; exact hv (Or.inr (Or.inl ⟨by omega, hr2⟩))
        refine ⟨(2, ⟨c.val - 1, by omega⟩), by simp [S]; omega,
          Or.inr ⟨by simp [pathGraph_adj]; omega, Fin.ext hr2⟩,
          fun ⟨rz, cz⟩ _ hzv hzw ↦ Or.inr ?_⟩
        have := rz.isLt; have := cz.isLt
        rw [boxProd_adj] at hzw; dsimp only at hzw; simp only [pathGraph_adj, Fin.ext_iff] at hzw
        refine ⟨(1, ⟨c.val - 2, by omega⟩), by simp [S]; omega,
          by intro h; simp [Fin.ext_iff] at h, ?_⟩
        simp only [boxProd_adj, pathGraph_adj, Fin.ext_iff, Fin.val_one]
        rcases hzw with ⟨hrz, hcz⟩ | ⟨hcz | hcz, hrz⟩
        · dsimp at hrz; omega
        · dsimp at hrz; omega
        · exact absurd (congrArg₂ Prod.mk
            (Fin.ext ((by dsimp at hrz; omega : rz.val = 2).trans hr2.symm))
            (Fin.ext (by omega))) hzv
  have hcol : ∀ i : Fin n, colType S i =
      1 + (if i.val = 0 then 1 else 0) + (if i.val = n - 1 then 1 else 0) := fun i ↦ by
    have hi := i.isLt; by_cases h0 : i.val = 0
    · have heq : colFinset S i = {0, 2} := by
        ext r; have := r.isLt
        simp only [mem_colFinset, S, Finset.mem_filter, Finset.mem_univ, true_and, h0,
          Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.val_zero, Fin.val_two]; omega
      rw [colType_def, heq, (by decide : ({0, 2} : Finset (Fin 3)).card = 2)]
      simp [h0, show ¬ (0 = n - 1) by omega]
    · by_cases hn1 : i.val = n - 1
      · have hn0 : n - 1 ≠ 0 := by omega
        have heq : colFinset S i = {⟨(n - 1) % 3, by omega⟩, ⟨n % 3, by omega⟩} := by
          ext r; have := r.isLt; simp [mem_colFinset, S, hn1, hn0, Fin.ext_iff]
        rw [colType_def, heq, Finset.card_pair (by simp [Fin.ext_iff]; omega)]; simp [hn1, hn0]
      · have heq : colFinset S i = {⟨i.val % 3, by omega⟩} := by
          ext r; have := r.isLt; simp [mem_colFinset, S, h0, hn1, Fin.ext_iff]
        rw [colType_def, heq, Finset.card_singleton]; simp [h0, hn1]
  have hcard : S.card = n + 2 := by
    rw [← sum_colType_eq_card S, Finset.sum_congr rfl fun i _ ↦ hcol i,
      Fin.sum_univ_eq_sum_range
        (fun j ↦ 1 + (if j = 0 then 1 else 0) + (if j = n - 1 then 1 else 0)) n,
      Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      smul_eq_mul, mul_one, Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp [show 0 < n by omega, show n - 1 < n by omega]
  exact (secureDominationNumber_le_of_isSecureDominatingSet hsec).trans_eq hcard

/-- Upper bound $\gamma_s(P_3 \mathbin{\square} C_n) \le 3 \lceil n / 3 \rceil$ for `3 ≤ n`. -/
theorem secureDominationNumber_pathGraph_three_boxProd_cycleGraph_le {n : ℕ} (hn : 3 ≤ n) :
    secureDominationNumber (pathGraph 3 □ cycleGraph n) ≤ 3 * ⌈(n : ℚ) / 3⌉₊ := by
  rw [ceil_div_three]
  rcases (show n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 by omega) with hm0 | hm1 | hm2
  · let S₃ : Finset (Fin 3 × Fin 3) := {(0, 0), (1, 1), (2, 2)}
    have h := boxProd_cycleGraph_cover_le (n := n) (m := n / 3) (by omega) (by omega) (by omega)
      (pathGraph 3) S₃ (by unfold IsStronglySecure; decide)
    rw [(by decide : S₃.card = 3)] at h; omega
  · exact ((secureDominationNumber_boxProd_cycleGraph_le_pathGraph _ _).trans
      (secureDominationNumber_pathGraph_three_boxProd_pathGraph_le (by omega))).trans (by omega)
  · have hn5 : 5 ≤ n := by omega
    let S : Finset (Fin 3 × Fin n) := Finset.univ.filter fun x ↦
      x.1.val = x.2.val % 3 ∨ (x.2.val = n - 1 ∧ x.1.val = 2)
    have hmid : ∀ (k : ℕ) (hk : k < n), k % 3 = 1 → ∀ v : Fin 3 × Fin n,
        (pathGraph 3 □ cycleGraph n).Adj v (1, ⟨k, hk⟩) →
        ∃ w ∈ S, (pathGraph 3 □ cycleGraph n).Adj v w ∧
          ∀ z, z ∉ (S : Set (Fin 3 × Fin n)) → z ≠ v → (pathGraph 3 □ cycleGraph n).Adj z w →
            (pathGraph 3 □ cycleGraph n).Adj z v ∨ ∃ u ∈ (S : Set (Fin 3 × Fin n)), u ≠ w ∧
              (pathGraph 3 □ cycleGraph n).Adj z u := fun k hk hk1 v hvw ↦ by
      refine ⟨(1, ⟨k, hk⟩), by simp [S, hk1], hvw, fun ⟨rz, cz⟩ hzS _ hzw ↦ Or.inr ?_⟩
      have := rz.isLt; have := cz.isLt
      simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_univ, true_and] at hzS
      rw [boxProd_adj, pathGraph_adj, cycleGraph_adj_val_iff hn] at hzw
      simp only [Fin.ext_iff, Fin.val_one] at hzw
      rcases hzw with ⟨hrz, hcz⟩ | ⟨hcz, hrz⟩
      · by_cases hrz0 : rz.val = 0
        · exact ⟨(0, ⟨k - 1, by omega⟩), by simp [S]; omega, by simp [Fin.ext_iff],
            Or.inr ⟨(cycleGraph_adj_val_iff hn _ _).mpr (by dsimp; omega), Fin.ext hrz0⟩⟩
        · have hkn : k + 1 < n := by by_contra hge; exact hzS (Or.inr ⟨by omega, by omega⟩)
          exact ⟨(2, ⟨k + 1, hkn⟩), by simp [S]; omega, by simp [Fin.ext_iff], Or.inr
            ⟨(cycleGraph_adj_val_iff hn _ _).mpr (by dsimp; omega), Fin.ext (by dsimp; omega)⟩⟩
      · by_cases hc1 : cz.val + 1 = k
        · exact ⟨(0, ⟨k - 1, by omega⟩), by simp [S]; omega, by simp [Fin.ext_iff],
            Or.inl ⟨by simp [pathGraph_adj]; omega, Fin.ext (by dsimp; omega)⟩⟩
        · by_cases hkn : k + 1 < n
          · exact ⟨(2, ⟨k + 1, hkn⟩), by simp [S]; omega, by simp [Fin.ext_iff],
              Or.inl ⟨by simp [pathGraph_adj]; omega, Fin.ext (by dsimp at *; omega)⟩⟩
          · exact ⟨(0, ⟨0, by omega⟩), by simp [S], by intro h; simp [Fin.ext_iff] at h,
              Or.inl ⟨by simp [pathGraph_adj]; omega, Fin.ext (by dsimp at *; omega)⟩⟩
    have hsec : IsSecureDominatingSet (pathGraph 3 □ cycleGraph n) (S : Set (Fin 3 × Fin n)) := by
      refine isSecureDominatingSet_of_local fun ⟨r, c⟩ hv ↦ ?_
      have hr := r.isLt; have hc := c.isLt
      simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      by_cases hc1 : c.val % 3 = 1
      · exact hmid c.val hc hc1 (r, c) (Or.inl ⟨by simp [pathGraph_adj]; omega, rfl⟩)
      · rcases (show r.val = 0 ∨ r.val = 1 ∨ r.val = 2 by omega) with hr0 | hr1 | hr2
        · have hc2 : c.val % 3 = 2 := by omega
          have hlt2 : c.val + 2 < n := by omega
          refine ⟨(0, ⟨c.val + 1, by omega⟩), by simp [S]; omega,
            Or.inr ⟨(cycleGraph_adj_val_iff hn _ _).mpr (by dsimp; omega), Fin.ext hr0⟩,
            fun ⟨rz, cz⟩ _ hzv hzw ↦ Or.inr ?_⟩
          have := rz.isLt; have := cz.isLt
          rw [boxProd_adj, pathGraph_adj, cycleGraph_adj_val_iff hn] at hzw
          simp only [Fin.ext_iff, Fin.val_zero] at hzw
          refine ⟨(1, ⟨c.val + 2, hlt2⟩), by simp [S]; omega,
            by intro h; simp [Fin.ext_iff] at h, ?_⟩
          rw [boxProd_adj, pathGraph_adj, cycleGraph_adj_val_iff hn]
          simp only [Fin.ext_iff, Fin.val_one]
          by_cases hczc : cz.val = c.val ∧ rz.val = 0
          · exact absurd (Prod.ext (Fin.ext (hczc.2.trans hr0.symm)) (Fin.ext hczc.1)) hzv
          · dsimp at hzw ⊢; omega
        · by_cases hc0 : c.val % 3 = 0
          · exact hmid (c.val + 1) (by omega) (by omega) (r, c)
              (Or.inr ⟨(cycleGraph_adj_val_iff hn _ _).mpr (by dsimp; omega), Fin.ext hr1⟩)
          · exact hmid (c.val - 1) (by omega) (by omega) (r, c)
              (Or.inr ⟨(cycleGraph_adj_val_iff hn _ _).mpr (by dsimp; omega), Fin.ext hr1⟩)
        · have hc0 : c.val % 3 = 0 := by omega
          by_cases hc_zero : c.val = 0
          · refine ⟨(2, ⟨n - 1, by omega⟩), by simp [S],
              Or.inr ⟨(cycleGraph_adj_val_iff hn _ _).mpr (by dsimp; omega), Fin.ext hr2⟩,
              fun ⟨rz, cz⟩ hzS hzv hzw ↦ Or.inr ?_⟩
            have := rz.isLt; have := cz.isLt
            simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_univ, true_and] at hzS
            rw [boxProd_adj, pathGraph_adj, cycleGraph_adj_val_iff hn] at hzw
            simp only [Fin.ext_iff] at hzw; dsimp at hzw
            by_cases h1 : cz.val = n - 1
            · exact absurd (Or.inl (by omega)) hzS
            · by_cases h2 : cz.val = 0 ∧ rz.val = 2
              · exact absurd (Prod.ext (Fin.ext (h2.2.trans hr2.symm))
                  (Fin.ext (h2.1.trans hc_zero.symm))) hzv
              · exact ⟨(2, ⟨n - 3, by omega⟩), by simp [S]; omega,
                  by intro h; simp [Fin.ext_iff] at h; omega, Or.inr
                    ⟨(cycleGraph_adj_val_iff hn _ _).mpr (by dsimp; omega),
                      Fin.ext (by dsimp; omega)⟩⟩
          · refine ⟨(2, ⟨c.val - 1, by omega⟩), by simp [S]; omega,
              Or.inr ⟨(cycleGraph_adj_val_iff hn _ _).mpr (by dsimp; omega), Fin.ext hr2⟩,
              fun ⟨rz, cz⟩ _ hzv hzw ↦ Or.inr ?_⟩
            have := rz.isLt; have := cz.isLt
            rw [boxProd_adj, pathGraph_adj, cycleGraph_adj_val_iff hn] at hzw
            simp only [Fin.ext_iff] at hzw; dsimp at hzw
            by_cases hzv' : cz.val = c.val ∧ rz.val = 2
            · exact absurd (Prod.ext (Fin.ext (hzv'.2.trans hr2.symm)) (Fin.ext hzv'.1)) hzv
            · refine ⟨(1, ⟨c.val - 2, by omega⟩), by simp [S]; omega,
                by intro h; simp [Fin.ext_iff] at h, ?_⟩
              rw [boxProd_adj, pathGraph_adj, cycleGraph_adj_val_iff hn]
              simp only [Fin.ext_iff, Fin.val_one]; dsimp; omega
    have hcol : ∀ i : Fin n, colType S i = 1 + (if i.val = n - 1 then 1 else 0) := fun i ↦ by
      have := i.isLt; by_cases hn1 : i.val = n - 1
      · have heq : colFinset S i = {1, 2} := by
          ext r; have := r.isLt
          simp only [mem_colFinset, S, Finset.mem_filter, Finset.mem_univ, true_and, hn1,
            Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.val_one, Fin.val_two]; omega
        rw [colType_def, heq, (by decide : ({1, 2} : Finset (Fin 3)).card = 2)]; simp [hn1]
      · have heq : colFinset S i = {⟨i.val % 3, by omega⟩} := by
          ext r; have := r.isLt; simp [mem_colFinset, S, hn1, Fin.ext_iff]
        rw [colType_def, heq, Finset.card_singleton]; simp [hn1]
    have hcard : S.card = n + 1 := by
      rw [← sum_colType_eq_card S, Finset.sum_congr rfl fun i _ ↦ hcol i,
        Fin.sum_univ_eq_sum_range (fun j ↦ 1 + (if j = n - 1 then 1 else 0)) n,
        Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one,
        Finset.sum_ite_eq']
      simp [show n - 1 < n by omega]
    exact ((secureDominationNumber_le_of_isSecureDominatingSet hsec).trans_eq hcard).trans
      (by omega)

end UpperBounds

end Papers.arxiv_2103_01406

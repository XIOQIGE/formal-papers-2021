module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhenhua Lyu, "A note on extremal digraphs
   containing at most $t$ walks of length $k$ with the same endpoints", arXiv:2106.00212,
   https://arxiv.org/abs/2106.00212, DOI: https://doi.org/10.1007/s00373-021-02449-9. Original
   paper copyright (c) 2022 Zhenhua Lyu, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_00212.CycleWalkBounds

/-!
# Cycle–Tournament Walk Multiplicities (`arXiv:2106.00212`)

This module formalizes Lemma `\ref{le13}` (both its sharpened `2 * aHalf t` threshold and the
paper's `2 * aHalf t + 1` threshold) showing that a directed cycle completely joined to a disjoint
sufficiently large tournament produces at least `t + 1` equal-length walks between common endpoints.

## Main declarations

- `not_isWalkFamilyFree_of_indexedCycle_joined_tournament`: sharpened Lemma `\ref{le13}` showing
  that a directed cycle `C` completely joined to a disjoint tournament `T` of order
  `≥ 2 * aHalf t` is not `\mathscr{F}_{k, t+1}`-free for `k ≥ max (t + 1) (3 * Nat.clog 2 (t + 1))`
- `not_isWalkFamilyFree_of_indexedCycle_joined_tournament_paper`: Lemma `\ref{le13}` at the exact
  threshold `2 * aHalf t + 1` (``)

## Source correspondence

- `main.tex`:
  - Section 2 (``, lines 159–170):
    `not_isWalkFamilyFree_of_indexedCycle_joined_tournament`,
    `not_isWalkFamilyFree_of_indexedCycle_joined_tournament_paper`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2106_00212

open Finset Function Digraph

section Helpers
variable {V : Type*}

/-- Two distinct length-`k` vertex sequences with the same endpoints refute
`IsWalkFamilyFree D k 2`. -/
lemma two_walks_of_seq {D : Digraph V} {k : ℕ} (u v : V)
    (w₀ w₁ : Fin (k + 1) → V) (hne : w₀ ≠ w₁)
    (h₀ : w₀ 0 = u ∧ w₀ (Fin.last k) = v ∧ ∀ i : Fin k, D.Adj (w₀ i.castSucc) (w₀ i.succ))
    (h₁ : w₁ 0 = u ∧ w₁ (Fin.last k) = v ∧ ∀ i : Fin k, D.Adj (w₁ i.castSucc) (w₁ i.succ)) :
    ¬ IsWalkFamilyFree D k 2 := by
  rw [isWalkFamilyFree_iff_not_exists_fin_seq]
  push Not
  refine ⟨u, v, fun j ↦ if j = 0 then w₀ else w₁, fun a b hab ↦ ?_, fun j ↦ ?_⟩
  · fin_cases a <;> fin_cases b
    · rfl
    · exact absurd hab hne
    · exact absurd hab.symm hne
    · rfl
  · fin_cases j <;> assumption

private lemma le_choose_two_of_two_mul {a b : ℕ} (h : 2 * a ≤ b * (b - 1)) : a ≤ b.choose 2 := by
  rw [Nat.choose_two_right]
  exact (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr (by linarith)

private lemma le_pred_choose_two_add_pred {a c : ℕ} (ha : 2 ≤ a) (h : 2 * c ≤ a * (a - 1)) :
    c ≤ (a - 1).choose 2 + (a - 1) := by
  rw [Nat.choose_two_right]
  have hdvd : 2 ∣ (a - 1) * (a - 1 - 1) := (Nat.even_mul_pred_self (a - 1)).two_dvd
  have hdiv := Nat.div_mul_cancel hdvd
  have h1 : 1 ≤ a := by omega
  have h2 : 1 ≤ a - 1 := by omega
  have hring : (a - 1) * (a - 1 - 1) + 2 * (a - 1) = a * (a - 1) := by
    zify [h1, h2]; ring
  omega

/-- A non-transitive tournament induced on a finset `T` contains a directed `3`-cycle in `T`. -/
lemma exists_threeCycle_in_finset_of_not_isTrans {D : Digraph V} (T : Finset V)
    (hT : (D.induce (T : Set V)).IsTournament)
    (hnot : ¬ IsTrans (↥(T : Set V)) (D.induce (T : Set V)).Adj) :
    ∃ C₁ : D.IndexedCycle 3, ∀ j : Fin 3, C₁.vertex j ∈ T := by
  have hnot_tri : ¬ ∀ u v w : ↥(T : Set V),
      (D.induce (T : Set V)).Adj u v → (D.induce (T : Set V)).Adj v w →
        (D.induce (T : Set V)).Adj u w := fun h ↦ hnot ⟨h⟩
  push Not at hnot_tri
  obtain ⟨u, v, w, huv, hvw, hnuw⟩ := hnot_tri
  have huv_ne : u ≠ v := hT.isLoopless.ne_of_adj huv
  have hvw_ne : v ≠ w := hT.isLoopless.ne_of_adj hvw
  have huw_ne : u ≠ w := fun heq ↦ hT.isOriented.not_adj_symm huv (heq ▸ hvw)
  have hwu : (D.induce (T : Set V)).Adj w u := (hT.adj_or_adj huw_ne).resolve_left hnuw
  let C₁ : D.IndexedCycle 3 :=
    ⟨fun j ↦ match j with | 0 => u.1 | 1 => v.1 | 2 => w.1,
      fun a b h ↦ by fin_cases a <;> fin_cases b <;> simp_all,
      fun j ↦ by
        fin_cases j <;> [exact induce_adj.mp huv; exact induce_adj.mp hvw; exact induce_adj.mp hwu]⟩
  refine ⟨C₁, fun j ↦ ?_⟩
  fin_cases j <;> [exact u.2; exact v.2; exact w.2]

private lemma exists_sink_in_finset {D : Digraph V} (T : Finset V)
    (hT : (D.induce (T : Set V)).IsTournament)
    (htrans : IsTrans (↥(T : Set V)) (D.induce (T : Set V)).Adj)
    {S : Finset V} (hST : S ⊆ T) (hSne : S.Nonempty) :
    ∃ z ∈ S, ∀ x ∈ S, x ≠ z → D.Adj x z := by
  have hacycT : (D.induce (T : Set V)).IsAcyclic :=
    hT.isTrans_iff_irrefl_transGen.mp htrans
  let ι : (D.induce (S : Set V)).Hom (D.induce (T : Set V)) :=
    ⟨fun x ↦ ⟨x.1, hST x.2⟩, fun {a b} h ↦ by
      have hadj : D.Adj a.1 b.1 := (induce_adj (D := D) (S := (S : Set V))).mp h
      exact (induce_adj (D := D) (S := (T : Set V))).mpr hadj⟩
  have hacycS : (D.induce (S : Set V)).IsAcyclic := ι.isAcyclic_of_codomain hacycT
  have : Nonempty S := ⟨⟨hSne.choose, hSne.choose_spec⟩⟩
  obtain ⟨z, hz⟩ := hacycS.exists_isSink
  refine ⟨z.1, z.2, fun x hx hne ↦ ?_⟩
  have hn : ¬ (D.induce (T : Set V)).Adj ⟨z.1, hST z.2⟩ ⟨x, hST hx⟩ := fun hzx ↦
    hz ⟨x, hx⟩ ((induce_adj (D := D) (S := (S : Set V))).mpr
      ((induce_adj (D := D) (S := (T : Set V))).mp hzx))
  have hne' : (⟨z.1, hST z.2⟩ : ↥(T : Set V)) ≠ ⟨x, hST hx⟩ :=
    fun h ↦ hne (congrArg Subtype.val h).symm
  exact (induce_adj (D := D) (S := (T : Set V))).mp ((hT.adj_or_adj hne').resolve_left hn)

private lemma pickOrderedPair_exists {D : Digraph V} {T S : Finset V}
    (hT : (D.induce (T : Set V)).IsTournament) (hST : S ⊆ T) (P : S.powersetCard 2) :
    ∃ p : V × V, D.Adj p.1 p.2 ∧ ∀ x : V, x ∈ P.1 ↔ x = p.1 ∨ x = p.2 := by
  classical
  have hP := Finset.mem_powersetCard.mp P.2
  obtain ⟨a, b, hab, heq⟩ := Finset.card_eq_two.mp hP.2
  have ha : a ∈ T := hST (hP.1 (by simp [heq]))
  have hb : b ∈ T := hST (hP.1 (by simp [heq]))
  have hne' : (⟨a, ha⟩ : ↥(T : Set V)) ≠ ⟨b, hb⟩ := fun h ↦ hab (congrArg Subtype.val h)
  rcases hT.adj_or_adj hne' with h | h
  · exact ⟨(a, b), induce_adj.mp h, fun x ↦ by simp [heq]⟩
  · exact ⟨(b, a), induce_adj.mp h, fun x ↦ by simp [heq, or_comm]⟩

private noncomputable def pickOrderedPair {D : Digraph V} {T S : Finset V}
    (hT : (D.induce (T : Set V)).IsTournament) (hST : S ⊆ T) (P : S.powersetCard 2) : V × V :=
  Classical.choose (pickOrderedPair_exists hT hST P)

private lemma pickOrderedPair_spec {D : Digraph V} {T S : Finset V}
    (hT : (D.induce (T : Set V)).IsTournament) (hST : S ⊆ T) (P : S.powersetCard 2) :
    D.Adj (pickOrderedPair hT hST P).1 (pickOrderedPair hT hST P).2 ∧
      ∀ x : V, x ∈ P.1 ↔ x = (pickOrderedPair hT hST P).1 ∨ x = (pickOrderedPair hT hST P).2 :=
  Classical.choose_spec (pickOrderedPair_exists hT hST P)

private lemma pickOrderedPair_inj {D : Digraph V} {T S : Finset V}
    (hT : (D.induce (T : Set V)).IsTournament) (hST : S ⊆ T) :
    Function.Injective (pickOrderedPair hT hST) := by
  intro P₁ P₂ h
  have h1 := (pickOrderedPair_spec hT hST P₁).2
  have h2 := (pickOrderedPair_spec hT hST P₂).2
  apply Subtype.ext
  ext x
  rw [h1 x, h2 x, h]

private lemma exists_threeCycle_all_out {D : Digraph V} {m k t : ℕ} (hm : 1 ≤ m)
    (C : D.IndexedCycle m) (T : Finset V) (hdisj : ∀ i : Fin m, C.vertex i ∉ T)
    (C₁ : D.IndexedCycle 3) (hC₁T : ∀ j : Fin 3, C₁.vertex j ∈ T)
    (hjoin : ∀ (i : Fin m) (x : V), x ∈ T → D.Adj (C.vertex i) x ∨ D.Adj x (C.vertex i))
    (hk : 3 * Nat.clog 2 (t + 1) ≤ k) (hfree : IsWalkFamilyFree D k (t + 1))
    {i₀ : Fin m} {j₀ : Fin 3} (hadj₀ : D.Adj (C.vertex i₀) (C₁.vertex j₀)) :
    ∀ (i : Fin m) (j : Fin 3), D.Adj (C.vertex i) (C₁.vertex j) := by
  have hstep_j : ∀ j : Fin 3, D.Adj (C.vertex i₀) (C₁.vertex j) →
      D.Adj (C.vertex i₀) (C₁.vertex ⟨(j.val + 1) % 3, Nat.mod_lt _ (by decide)⟩) := by
    intro j hij
    let j1 : Fin 3 := ⟨(j.val + 1) % 3, Nat.mod_lt _ (by decide)⟩
    rcases hjoin i₀ (C₁.vertex j1) (hC₁T j1) with h | hback
    · exact h
    · exfalso
      have hne01 : C.vertex i₀ ≠ C₁.vertex j := fun heq ↦ hdisj i₀ (heq ▸ hC₁T j)
      have hne02 : C.vertex i₀ ≠ C₁.vertex j1 := fun heq ↦ hdisj i₀ (heq ▸ hC₁T j1)
      have hne12 : C₁.vertex j ≠ C₁.vertex j1 := C₁.injective.ne (by fin_cases j <;> decide)
      let C' : D.IndexedCycle 3 :=
        ⟨fun r ↦ match r with | 0 => C.vertex i₀ | 1 => C₁.vertex j | 2 => C₁.vertex j1,
          fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all [hne12.symm],
          fun r ↦ by fin_cases r <;> [exact hij; exact C₁.adj_step j; exact hback]⟩
      have hneC : IndexedCycle.toDigraph C' ≠ IndexedCycle.toDigraph C₁ := by
        intro heq
        have ha : (IndexedCycle.toDigraph C').Adj (C.vertex i₀) (C₁.vertex j) := ⟨0, rfl, rfl⟩
        rw [heq] at ha
        obtain ⟨r, hr, -⟩ := ha
        exact hdisj i₀ (hr ▸ hC₁T r)
      exact absurd hfree (not_isWalkFamilyFree_of_joint_indexedCycle (by decide) (by decide) C' C₁
        hneC ⟨1, j, rfl⟩ (by simpa [show Nat.lcm 3 3 = 3 by decide] using hk))
  have hrow0 : ∀ j : Fin 3, D.Adj (C.vertex i₀) (C₁.vertex j) := by
    have h1 := hstep_j j₀ hadj₀
    have h2 := hstep_j ⟨(j₀.val + 1) % 3, Nat.mod_lt _ (by decide)⟩ h1
    intro j; fin_cases j₀ <;> fin_cases j <;> assumption
  have hstep_walk : ∀ r : ℕ, r ≤ m →
      ∀ j : Fin 3, D.Adj (IndexedCycle.walkVertex C i₀ (m - r)) (C₁.vertex j) := by
    intro r hr
    induction r with
    | zero =>
      intro j
      have hm0 : IndexedCycle.walkVertex C i₀ m = C.vertex i₀ := by
        have h := IndexedCycle.walkVertex_mul C i₀ 1
        rwa [one_mul] at h
      change D.Adj (IndexedCycle.walkVertex C i₀ m) (C₁.vertex j)
      rw [hm0]
      exact hrow0 j
    | succ r ih =>
      rcases eq_or_lt_of_le hm with rfl | hm2
      · intro j; have hr0 : r = 0 := by omega
        subst hr0
        rw [Nat.sub_self, IndexedCycle.walkVertex_zero C]
        exact hrow0 j
      · intro j
        have hih := ih (by omega)
        have hlt : m - (r + 1) + 1 = m - r := by omega
        let idx : Fin m := ⟨(i₀.val + (m - (r + 1))) % m, Nat.mod_lt _ hm⟩
        let idx1 : Fin m := ⟨(idx.val + 1) % m, Nat.mod_lt _ hm⟩
        have hidx_eq : C.vertex idx = IndexedCycle.walkVertex C i₀ (m - (r + 1)) := rfl
        have hidx1_eq : C.vertex idx1 = IndexedCycle.walkVertex C i₀ (m - r) := by
          apply congrArg C.vertex; apply Fin.ext
          change ((i₀.val + (m - (r + 1))) % m + 1) % m = (i₀.val + (m - r)) % m
          rw [Nat.mod_add_mod, show i₀.val + (m - (r + 1)) + 1 = i₀.val + (m - r) by omega]
        rw [← hidx_eq]
        rcases hjoin idx (C₁.vertex j) (hC₁T j) with h | hback
        · exact h
        · exfalso
          have hi_ne : idx ≠ idx1 := by
            intro h
            have hval := congrArg Fin.val h
            have hilt := idx.isLt
            by_cases hlast : idx.val + 1 < m
            · change idx.val = (idx.val + 1) % m at hval
              rw [Nat.mod_eq_of_lt hlast] at hval; omega
            · change idx.val = (idx.val + 1) % m at hval
              rw [show idx.val + 1 = m by omega, Nat.mod_self] at hval; omega
          have hne_01 : C.vertex idx ≠ C.vertex idx1 := C.injective.ne hi_ne
          have hne_02 : C.vertex idx ≠ C₁.vertex j := fun heq ↦ hdisj idx (heq ▸ hC₁T j)
          have hne_12 : C.vertex idx1 ≠ C₁.vertex j := fun heq ↦ hdisj idx1 (heq ▸ hC₁T j)
          let C' : D.IndexedCycle 3 :=
            ⟨fun s ↦ match s with | 0 => C.vertex idx | 1 => C.vertex idx1 | 2 => C₁.vertex j,
              fun a b hab ↦ by
                fin_cases a <;> fin_cases b
                all_goals first | rfl | exact absurd hab hne_01 | exact absurd hab hne_02 |
                  exact absurd hab hne_12 | exact absurd hab.symm hne_01 |
                  exact absurd hab.symm hne_02 | exact absurd hab.symm hne_12,
              fun s ↦ by
                fin_cases s
                · exact C.adj_step idx
                · rw [hidx1_eq]; exact hih j
                · exact hback⟩
          have hneC : IndexedCycle.toDigraph C' ≠ IndexedCycle.toDigraph C₁ := by
            intro heq
            have ha : (IndexedCycle.toDigraph C').Adj (C.vertex idx) (C.vertex idx1) :=
              ⟨0, rfl, rfl⟩
            rw [heq] at ha
            obtain ⟨s, hs, -⟩ := ha
            exact hdisj idx (hs ▸ hC₁T s)
          exact absurd hfree (not_isWalkFamilyFree_of_joint_indexedCycle (by decide) (by decide)
            C' C₁ hneC ⟨2, j, rfl⟩ (by simpa [show Nat.lcm 3 3 = 3 by decide] using hk))
  intro i j
  let r := (i₀.val + m - i.val) % m
  have hr_le : r ≤ m := (Nat.mod_lt _ hm).le
  have hwalk := hstep_walk r hr_le j
  have heq : IndexedCycle.walkVertex C i₀ (m - r) = C.vertex i := by
    by_cases hr0 : r = 0
    · rw [hr0, Nat.sub_zero]
      have hdvd : m ∣ (i₀.val + m - i.val) := Nat.dvd_of_mod_eq_zero hr0
      have hi₀ := i₀.isLt; have hii := i.isLt
      have hidx : i = i₀ := Fin.ext (by
        rcases le_or_gt i.val i₀.val with hle | hgt
        · have hdvd' : m ∣ i₀.val - i.val := by
            rw [show i₀.val + m - i.val = (i₀.val - i.val) + m by omega] at hdvd
            exact (Nat.dvd_add_self_right).mp hdvd
          have hzero := Nat.eq_zero_of_dvd_of_lt hdvd' (by omega)
          omega
        · have hzero := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
          omega)
      subst hidx
      simpa using IndexedCycle.walkVertex_mul C i 1
    · apply congrArg C.vertex; apply Fin.ext
      have hi₀ := i₀.isLt; have hii := i.isLt
      change (i₀.val + (m - r)) % m = i.val
      dsimp only [r] at hr0 ⊢
      by_cases hle : i.val ≤ i₀.val
      · have hsub : (i₀.val + m - i.val) % m = i₀.val - i.val := by
          rw [show i₀.val + m - i.val = (i₀.val - i.val) + m by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        rw [hsub, show i₀.val + (m - (i₀.val - i.val)) = i.val + m by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hii]
      · have hsub : (i₀.val + m - i.val) % m = i₀.val + m - i.val :=
          Nat.mod_eq_of_lt (by omega)
        rw [hsub, show i₀.val + (m - (i₀.val + m - i.val)) = i.val by omega,
          Nat.mod_eq_of_lt hii]
  rwa [heq] at hwalk

private lemma not_isWalkFamilyFree_non_trans_all_out {D : Digraph V} {m k t : ℕ} (_hm : 1 ≤ m)
    (C : D.IndexedCycle m) (T : Finset V) (hdisj : ∀ i : Fin m, C.vertex i ∉ T)
    (C₁ : D.IndexedCycle 3) (hC₁T : ∀ j : Fin 3, C₁.vertex j ∈ T)
    (hall : ∀ (i : Fin m) (j : Fin 3), D.Adj (C.vertex i) (C₁.vertex j))
    (i₀ : Fin m) (hk_t : t + 1 ≤ k) : ¬ IsWalkFamilyFree D k (t + 1) := by
  let vEnd := C₁.vertex 0
  let seq : Fin (t + 1) → Fin (k + 1) → V := fun b idx ↦
    if idx.val ≤ b.val then IndexedCycle.walkVertex C i₀ idx.val
    else IndexedCycle.walkVertexBack C₁ 0 (k - (b.val + 1)) (idx.val - (b.val + 1))
  rw [isWalkFamilyFree_iff_not_exists_fin_seq]
  push Not
  refine ⟨C.vertex i₀, vEnd, seq, fun b₁ b₂ heq ↦ ?_, fun b ↦ ⟨?_, ?_, fun idx ↦ ?_⟩⟩
  · by_contra hbne
    wlog hlt : b₁.val < b₂.val generalizing b₁ b₂
    · exact this b₂ b₁ heq.symm (Ne.symm hbne) (lt_of_le_of_ne (Nat.le_of_not_gt hlt)
        (fun h ↦ hbne (Fin.ext h.symm)))
    have hpos : b₁.val + 1 < k + 1 := by omega
    have hval := congrFun heq ⟨b₁.val + 1, hpos⟩
    simp only [seq, show ¬ b₁.val + 1 ≤ b₁.val by omega, ↓reduceIte,
      show b₁.val + 1 ≤ b₂.val by omega] at hval
    have hmemT : IndexedCycle.walkVertexBack C₁ 0 (k - (b₁.val + 1))
        (b₁.val + 1 - (b₁.val + 1)) ∈ T :=
      hC₁T _
    rw [hval] at hmemT
    obtain ⟨i, hi⟩ := IndexedCycle.walkVertex_mem_range C i₀ (b₁.val + 1)
    exact absurd (hi ▸ hmemT) (hdisj i)
  · simp [seq]
  · have hnot : ¬ k ≤ b.val := by omega
    simp only [seq, Fin.val_last, hnot, ↓reduceIte]
    exact IndexedCycle.walkVertexBack_self C₁ 0 (k - (b.val + 1))
  · change D.Adj (seq b ⟨idx.val, by omega⟩) (seq b ⟨idx.val + 1, by omega⟩)
    by_cases h1 : idx.val + 1 ≤ b.val
    · have h0 : idx.val ≤ b.val := by omega
      simp only [seq, h0, h1, ↓reduceIte]
      exact IndexedCycle.adj_walkVertex C i₀ _
    · by_cases h0 : idx.val ≤ b.val
      · have heq : idx.val = b.val := by omega
        simp only [seq, heq, le_rfl, show ¬ b.val + 1 ≤ b.val by omega, ↓reduceIte,
          Nat.sub_self]
        obtain ⟨i, hi⟩ := IndexedCycle.walkVertex_mem_range C i₀ b.val
        rw [← hi]
        exact hall i _
      · simp only [seq, h0, h1, ↓reduceIte]
        have hsub : idx.val + 1 - (b.val + 1) = idx.val - (b.val + 1) + 1 := by omega
        rw [hsub]
        exact IndexedCycle.adj_walkVertexBack C₁ 0 (k - (b.val + 1)) _

private lemma not_isWalkFamilyFree_trans_out_ge {D : Digraph V} {m k t : ℕ}
    (ht : 1 ≤ t) (C : D.IndexedCycle m) (T : Finset V)
    (hT : (D.induce (T : Set V)).IsTournament)
    (htrans : IsTrans (↥(T : Set V)) (D.induce (T : Set V)).Adj)
    (i : Fin m) (S : Finset V) (hST : S ⊆ T) (hS_card : aHalf t + 1 ≤ #S)
    (hS_adj : ∀ x ∈ S, D.Adj (C.vertex i) x) (hk3 : 3 ≤ k) :
    ¬ IsWalkFamilyFree D k (t + 1) := by
  classical
  have hSne : S.Nonempty := Finset.card_pos.mp (by have := three_le_aHalf ht; omega)
  obtain ⟨z, hzS, hz_sink⟩ := exists_sink_in_finset T hT htrans hST hSne
  let S' := S.erase z
  have hS'T : S' ⊆ T := (Finset.erase_subset z S).trans hST
  have hS'_card : aHalf t ≤ #S' := by
    have : #S' + 1 = #S := Finset.card_erase_add_one hzS
    omega
  have hchoose : t + 1 ≤ (#S').choose 2 := by
    have hbase : t + 1 ≤ (aHalf t).choose 2 :=
      le_choose_two_of_two_mul (two_mul_add_one_le_aHalf_mul_pred t)
    exact hbase.trans (Nat.choose_le_choose 2 hS'_card)
  let P_set := S'.powersetCard 2
  have hcard_P : t + 1 ≤ #P_set := by rwa [Finset.card_powersetCard]
  let embFin : Fin (t + 1) ↪ P_set := by
    let e := (Fintype.equivFin P_set).symm
    have hfin : t + 1 ≤ Fintype.card P_set := by simpa [Fintype.card_coe] using hcard_P
    exact ⟨fun r ↦ e ⟨r.val, r.isLt.trans_le hfin⟩, fun r₁ r₂ h ↦
      Fin.ext (congrArg (@Fin.val (Fintype.card P_set)) (e.injective h))⟩
  let tail3 (p : V × V) (idx : ℕ) : V :=
    if idx = k - 2 then p.1 else if idx = k - 1 then p.2 else z
  let vStart := IndexedCycle.walkVertexBack C i (k - 3) 0
  let seq : Fin (t + 1) → Fin (k + 1) → V := fun r idx ↦
    if idx.val ≤ k - 3 then IndexedCycle.walkVertexBack C i (k - 3) idx.val
    else tail3 (pickOrderedPair hT hS'T (embFin r)) idx.val
  rw [isWalkFamilyFree_iff_not_exists_fin_seq]
  push Not
  refine ⟨vStart, z, seq, fun r₁ r₂ heq ↦ ?_, fun r ↦ ⟨?_, ?_, fun idx ↦ ?_⟩⟩
  · have h2 := congrFun heq ⟨k - 2, by omega⟩
    have h1 := congrFun heq ⟨k - 1, by omega⟩
    have hnot2 : ¬ k - 2 ≤ k - 3 := by omega
    have hnot1 : ¬ k - 1 ≤ k - 3 := by omega
    simp only [seq, hnot2, hnot1, ↓reduceIte, tail3, show k - 1 ≠ k - 2 by omega] at h2 h1
    exact embFin.injective (pickOrderedPair_inj hT hS'T (Prod.ext h2 h1))
  · simp [seq, vStart]
  · simp [seq, tail3, show ¬ k ≤ k - 3 by omega, show k ≠ k - 2 by omega, show k ≠ k - 1 by omega]
  · change D.Adj (seq r ⟨idx.val, by omega⟩) (seq r ⟨idx.val + 1, by omega⟩)
    have hpair := pickOrderedPair_spec hT hS'T (embFin r)
    have hP_sub := (Finset.mem_powersetCard.mp (embFin r).2).1
    have hp1_mem : (pickOrderedPair hT hS'T (embFin r)).1 ∈ S' :=
      hP_sub ((hpair.2 _).mpr (.inl rfl))
    have hp2_mem : (pickOrderedPair hT hS'T (embFin r)).2 ∈ S' :=
      hP_sub ((hpair.2 _).mpr (.inr rfl))
    by_cases hle3 : idx.val + 1 ≤ k - 3
    · simp only [seq, show idx.val ≤ k - 3 by omega, hle3, ↓reduceIte]
      exact IndexedCycle.adj_walkVertexBack C i (k - 3) idx.val
    · by_cases hlt3 : idx.val ≤ k - 3
      · have heq3 : idx.val = k - 3 := by omega
        dsimp only [seq]
        rw [ite_eq_left (by omega), ite_eq_right (by omega), heq3,
          IndexedCycle.walkVertexBack_self C]
        dsimp only [tail3]
        rw [ite_eq_left (by omega)]
        exact hS_adj _ (Finset.mem_of_mem_erase hp1_mem)
      · by_cases heq2 : idx.val = k - 2
        · dsimp only [seq]
          rw [ite_eq_right (by omega), ite_eq_right (by omega)]
          dsimp only [tail3]
          rw [ite_eq_left heq2, ite_eq_right (by omega), ite_eq_left (by omega)]
          exact hpair.1
        · have heq1 : idx.val = k - 1 := by omega
          dsimp only [seq]
          rw [ite_eq_right (by omega), ite_eq_right (by omega)]
          dsimp only [tail3]
          rw [ite_eq_right heq2, ite_eq_left heq1, ite_eq_right (by omega), ite_eq_right (by omega)]
          exact hz_sink _ (Finset.mem_of_mem_erase hp2_mem) (Finset.ne_of_mem_erase hp2_mem)

private lemma not_isWalkFamilyFree_trans_branch {D : Digraph V} {m k t : ℕ} (hm : 1 ≤ m)
    (ht : 1 ≤ t) (C : D.IndexedCycle m) (T : Finset V)
    (hdisj : ∀ i : Fin m, C.vertex i ∉ T)
    (hT : (D.induce (T : Set V)).IsTournament)
    (htrans : IsTrans (↥(T : Set V)) (D.induce (T : Set V)).Adj)
    (hjoin : ∀ (i : Fin m) (x : V), x ∈ T → D.Adj (C.vertex i) x ∨ D.Adj x (C.vertex i))
    (hcard : 2 * aHalf t ≤ #T)
    (hk : max (t + 1) (3 * Nat.clog 2 (t + 1)) ≤ k) :
    ¬ IsWalkFamilyFree D k (t + 1) := by
  classical
  have ha3 : 3 ≤ aHalf t := three_le_aHalf ht
  have hk3 : 3 ≤ k := by
    have hclog : 1 ≤ Nat.clog 2 (t + 1) := Nat.clog_pos (by decide) (by omega)
    omega
  have ha_pred : 2 * (t + 1) ≤ aHalf t * (aHalf t - 1) := two_mul_add_one_le_aHalf_mul_pred t
  have hT_rev : (D.reverse.induce (T : Set V)).IsTournament := by
    rw [← reverse_induce]; exact isTournament_reverse_iff.mpr hT
  have htrans_rev : IsTrans (↥(T : Set V)) (D.reverse.induce (T : Set V)).Adj :=
    ⟨fun a b c hab hbc ↦ by
      rw [← reverse_induce, reverse_adj] at hab hbc ⊢
      exact htrans.trans c b a hbc hab⟩
  let i₀ : Fin m := ⟨0, hm⟩
  let i₁ : Fin m := ⟨1 % m, Nat.mod_lt _ hm⟩
  let S₀_out := T.filter fun x ↦ D.Adj (C.vertex i₀) x
  let S₀_in := T.filter fun x ↦ D.Adj x (C.vertex i₀)
  let S₁_out := T.filter fun x ↦ D.Adj (C.vertex i₁) x
  let S₁_in := T.filter fun x ↦ D.Adj x (C.vertex i₁)
  by_cases h0_out : aHalf t + 1 ≤ #S₀_out
  · exact not_isWalkFamilyFree_trans_out_ge ht C T hT htrans i₀ S₀_out
      (Finset.filter_subset _ T) h0_out (fun x hx ↦ (Finset.mem_filter.mp hx).2) hk3
  · by_cases h0_in : aHalf t + 1 ≤ #S₀_in
    · rw [← isWalkFamilyFree_reverse_iff]
      exact not_isWalkFamilyFree_trans_out_ge ht (IndexedCycle.reverse C) T hT_rev htrans_rev
        i₀.rev S₀_in
        (Finset.filter_subset _ T) h0_in (fun x hx ↦ by
          rw [IndexedCycle.reverse_vertex C, Fin.rev_rev, reverse_adj]
          exact (Finset.mem_filter.mp hx).2) hk3
    · by_cases h1_out : aHalf t + 1 ≤ #S₁_out
      · exact not_isWalkFamilyFree_trans_out_ge ht C T hT htrans i₁ S₁_out
          (Finset.filter_subset _ T) h1_out (fun x hx ↦ (Finset.mem_filter.mp hx).2) hk3
      · by_cases h1_in : aHalf t + 1 ≤ #S₁_in
        · rw [← isWalkFamilyFree_reverse_iff]
          exact not_isWalkFamilyFree_trans_out_ge ht (IndexedCycle.reverse C) T hT_rev htrans_rev
            i₁.rev S₁_in
            (Finset.filter_subset _ T) h1_in (fun x hx ↦ by
              rw [IndexedCycle.reverse_vertex C, Fin.rev_rev, reverse_adj]
              exact (Finset.mem_filter.mp hx).2) hk3
        · have h0_ge : aHalf t ≤ #S₀_out := by
            have hT_sub : T ⊆ S₀_out ∪ S₀_in := fun x hx ↦ by
              simp only [S₀_out, S₀_in, mem_union, mem_filter, hx, true_and]
              exact hjoin i₀ x hx
            have hle := (Finset.card_le_card hT_sub).trans (Finset.card_union_le S₀_out S₀_in)
            omega
          have h1_ge : aHalf t ≤ #S₁_out := by
            have hT_sub : T ⊆ S₁_out ∪ S₁_in := fun x hx ↦ by
              simp only [S₁_out, S₁_in, mem_union, mem_filter, hx, true_and]
              exact hjoin i₁ x hx
            have hle := (Finset.card_le_card hT_sub).trans (Finset.card_union_le S₁_out S₁_in)
            omega
          have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
          obtain ⟨z, hzT, hz_sink⟩ := exists_sink_in_finset T hT htrans Subset.rfl hTne
          let S₀ := S₀_out.erase z
          let S₁ := S₁_out.erase z
          have hS₀T : S₀ ⊆ T := (Finset.erase_subset z S₀_out).trans (Finset.filter_subset _ T)
          have hS₀_card : aHalf t - 1 ≤ #S₀ :=
            le_trans (by omega) (Finset.pred_card_le_card_erase (a := z) (s := S₀_out))
          have hS₁_card : aHalf t - 1 ≤ #S₁ :=
            le_trans (by omega) (Finset.pred_card_le_card_erase (a := z) (s := S₁_out))
          let TypeA := S₀.powersetCard 2
          let TypeB := S₁
          have hsum_card : t + 1 ≤ Fintype.card (TypeA ⊕ TypeB) := by
            rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe, Finset.card_powersetCard]
            change t + 1 ≤ (#S₀).choose 2 + #S₁
            have hc1 : (aHalf t - 1).choose 2 ≤ (#S₀).choose 2 := Nat.choose_le_choose 2 hS₀_card
            have hc2 := le_pred_choose_two_add_pred (by omega) ha_pred
            omega
          let embSum : Fin (t + 1) ↪ TypeA ⊕ TypeB := by
            let e := (Fintype.equivFin (TypeA ⊕ TypeB)).symm
            exact ⟨fun r ↦ e ⟨r.val, r.isLt.trans_le hsum_card⟩, fun r₁ r₂ h ↦
              Fin.ext (congrArg (@Fin.val (Fintype.card (TypeA ⊕ TypeB))) (e.injective h))⟩
          let tailVal (w_emb : TypeA ⊕ TypeB) (idx : ℕ) : V :=
            match w_emb with
            | Sum.inl P =>
              if idx = k - 2 then (pickOrderedPair hT hS₀T P).1
              else if idx = k - 1 then (pickOrderedPair hT hS₀T P).2
              else z
            | Sum.inr x =>
              if idx = k - 2 then C.vertex i₁
              else if idx = k - 1 then x.1
              else z
          let vStart := IndexedCycle.walkVertexBack C i₀ (k - 3) 0
          let seq : Fin (t + 1) → Fin (k + 1) → V := fun r idx ↦
            if idx.val ≤ k - 3 then IndexedCycle.walkVertexBack C i₀ (k - 3) idx.val
            else tailVal (embSum r) idx.val
          rw [isWalkFamilyFree_iff_not_exists_fin_seq]
          push Not
          refine ⟨vStart, z, seq, fun r₁ r₂ heq ↦ ?_, fun r ↦ ⟨?_, ?_, fun idx ↦ ?_⟩⟩
          · have h2 := congrFun heq ⟨k - 2, by omega⟩
            have h1 := congrFun heq ⟨k - 1, by omega⟩
            have hnot2 : ¬ k - 2 ≤ k - 3 := by omega
            have hnot1 : ¬ k - 1 ≤ k - 3 := by omega
            simp only [seq, hnot2, hnot1, ↓reduceIte] at h2 h1
            apply embSum.injective
            cases he1 : embSum r₁ with
            | inl P₁ =>
              cases he2 : embSum r₂ with
              | inl P₂ =>
                rw [he1, he2] at h2 h1
                simp only [tailVal, ↓reduceIte, show k - 1 ≠ k - 2 by omega] at h2 h1
                exact congrArg Sum.inl (pickOrderedPair_inj hT hS₀T (Prod.ext h2 h1))
              | inr x₂ =>
                rw [he1, he2] at h2
                simp only [tailVal, ↓reduceIte] at h2
                have hp1T : (pickOrderedPair hT hS₀T P₁).1 ∈ T :=
                  hS₀T ((Finset.mem_powersetCard.mp P₁.2).1
                    (((pickOrderedPair_spec hT hS₀T P₁).2 _).mpr (.inl rfl)))
                exact absurd (h2 ▸ hp1T) (hdisj i₁)
            | inr x₁ =>
              cases he2 : embSum r₂ with
              | inl P₂ =>
                rw [he1, he2] at h2
                simp only [tailVal, ↓reduceIte] at h2
                have hp2T : (pickOrderedPair hT hS₀T P₂).1 ∈ T :=
                  hS₀T ((Finset.mem_powersetCard.mp P₂.2).1
                    (((pickOrderedPair_spec hT hS₀T P₂).2 _).mpr (.inl rfl)))
                exact absurd (h2.symm ▸ hp2T) (hdisj i₁)
              | inr x₂ =>
                rw [he1, he2] at h1
                simp only [tailVal, show k - 1 ≠ k - 2 by omega, ↓reduceIte] at h1
                exact congrArg Sum.inr (Subtype.ext h1)
          · simp [seq, vStart]
          · have hnot3 : ¬ k ≤ k - 3 := by omega
            cases he : embSum r <;> simp [seq, hnot3, tailVal, he, show k ≠ k - 2 by omega,
              show k ≠ k - 1 by omega]
          · change D.Adj (seq r ⟨idx.val, by omega⟩) (seq r ⟨idx.val + 1, by omega⟩)
            by_cases hle3 : idx.val + 1 ≤ k - 3
            · have hle0 : idx.val ≤ k - 3 := by omega
              simp only [seq, hle0, hle3, ↓reduceIte]
              exact IndexedCycle.adj_walkVertexBack C i₀ (k - 3) idx.val
            · cases he : embSum r with
              | inl P =>
                have hpair := pickOrderedPair_spec hT hS₀T P
                have hP_sub := (Finset.mem_powersetCard.mp P.2).1
                have hp1_mem : (pickOrderedPair hT hS₀T P).1 ∈ S₀ :=
                  hP_sub ((hpair.2 _).mpr (.inl rfl))
                have hp2_mem : (pickOrderedPair hT hS₀T P).2 ∈ S₀ :=
                  hP_sub ((hpair.2 _).mpr (.inr rfl))
                have hp1_out : (pickOrderedPair hT hS₀T P).1 ∈ S₀_out :=
                  Finset.mem_of_mem_erase hp1_mem
                have hp2_T : (pickOrderedPair hT hS₀T P).2 ∈ T := hS₀T hp2_mem
                have hp2_ne : (pickOrderedPair hT hS₀T P).2 ≠ z :=
                  Finset.ne_of_mem_erase hp2_mem
                by_cases hlt3 : idx.val ≤ k - 3
                · have heq3 : idx.val = k - 3 := by omega
                  dsimp only [seq]
                  rw [ite_eq_left hlt3, ite_eq_right hle3, he, heq3,
                    IndexedCycle.walkVertexBack_self C]
                  dsimp only [tailVal]
                  rw [ite_eq_left (by omega)]
                  exact (Finset.mem_filter.mp hp1_out).2
                · by_cases heq2 : idx.val = k - 2
                  · dsimp only [seq]
                    rw [ite_eq_right hlt3, ite_eq_right hle3, he]
                    dsimp only [tailVal]
                    rw [ite_eq_left heq2, ite_eq_right (by omega), ite_eq_left (by omega)]
                    exact hpair.1
                  · have heq1 : idx.val = k - 1 := by omega
                    dsimp only [seq]
                    rw [ite_eq_right hlt3, ite_eq_right hle3, he]
                    dsimp only [tailVal]
                    rw [ite_eq_right heq2, ite_eq_left heq1, ite_eq_right (by omega),
                      ite_eq_right (by omega)]
                    exact hz_sink _ hp2_T hp2_ne
              | inr x =>
                have hx_out : x.1 ∈ S₁_out := Finset.mem_of_mem_erase x.2
                have hx_T : x.1 ∈ T := (Finset.mem_filter.mp hx_out).1
                have hx_ne : x.1 ≠ z := Finset.ne_of_mem_erase x.2
                by_cases hlt3 : idx.val ≤ k - 3
                · have heq3 : idx.val = k - 3 := by omega
                  dsimp only [seq]
                  rw [ite_eq_left hlt3, ite_eq_right hle3, he, heq3,
                    IndexedCycle.walkVertexBack_self C]
                  dsimp only [tailVal]
                  rw [ite_eq_left (by omega)]
                  exact C.adj_step i₀
                · by_cases heq2 : idx.val = k - 2
                  · dsimp only [seq]
                    rw [ite_eq_right hlt3, ite_eq_right hle3, he]
                    dsimp only [tailVal]
                    rw [ite_eq_left heq2, ite_eq_right (by omega), ite_eq_left (by omega)]
                    exact (Finset.mem_filter.mp hx_out).2
                  · have heq1 : idx.val = k - 1 := by omega
                    dsimp only [seq]
                    rw [ite_eq_right hlt3, ite_eq_right hle3, he]
                    dsimp only [tailVal]
                    rw [ite_eq_right heq2, ite_eq_left heq1, ite_eq_right (by omega),
                      ite_eq_right (by omega)]
                    exact hz_sink _ hx_T hx_ne

end Helpers

section Lemma13
variable {V : Type*}

/-- If a directed cycle `C` (`1 ≤ m`) and a tournament `T` of cardinality at least `2 * aHalf t`
are vertex-disjoint in `D` with at least one arc between every vertex of `C` and every vertex of
`T`, then `D` is not `\mathscr{F}_{k, t+1}`-free for all
`k ≥ max (t + 1) (3 * Nat.clog 2 (t + 1))`. -/
theorem not_isWalkFamilyFree_of_indexedCycle_joined_tournament {D : Digraph V}
    {m k t : ℕ} (hm : 1 ≤ m) (ht : 1 ≤ t) (C : D.IndexedCycle m) (T : Finset V)
    (hdisj : ∀ i : Fin m, C.vertex i ∉ T)
    (hT : (D.induce (T : Set V)).IsTournament)
    (hjoin : ∀ (i : Fin m) (x : V), x ∈ T → D.Adj (C.vertex i) x ∨ D.Adj x (C.vertex i))
    (hcard : 2 * aHalf t ≤ #T)
    (hk : max (t + 1) (3 * Nat.clog 2 (t + 1)) ≤ k) :
    ¬ IsWalkFamilyFree D k (t + 1) := by
  by_cases htrans : IsTrans (↥(T : Set V)) (D.induce (T : Set V)).Adj
  · exact not_isWalkFamilyFree_trans_branch hm ht C T hdisj hT htrans hjoin hcard hk
  · intro hfree
    obtain ⟨C₁, hC₁T⟩ := exists_threeCycle_in_finset_of_not_isTrans T hT htrans
    have hk_t : t + 1 ≤ k := le_trans (le_max_left _ _) hk
    have hk_3 : 3 * Nat.clog 2 (t + 1) ≤ k := le_trans (le_max_right _ _) hk
    let i₀ : Fin m := ⟨0, hm⟩
    rcases hjoin i₀ (C₁.vertex 0) (hC₁T 0) with hadj | hback
    · have hall := exists_threeCycle_all_out hm C T hdisj C₁ hC₁T hjoin hk_3 hfree hadj
      exact not_isWalkFamilyFree_non_trans_all_out hm C T hdisj C₁ hC₁T hall i₀ hk_t hfree
    · rw [← isWalkFamilyFree_reverse_iff] at hfree
      have hjoin_rev : ∀ (i : Fin m) (x : V), x ∈ T →
          D.reverse.Adj ((IndexedCycle.reverse C).vertex i) x ∨
            D.reverse.Adj x ((IndexedCycle.reverse C).vertex i) :=
        fun i x hx ↦ by simpa [or_comm] using hjoin i.rev x hx
      have hadj_rev :
          D.reverse.Adj ((IndexedCycle.reverse C).vertex i₀.rev)
            ((IndexedCycle.reverse C₁).vertex (0 : Fin 3).rev) := by
        simpa using hback
      have hall := exists_threeCycle_all_out hm (IndexedCycle.reverse C) T (fun i ↦ hdisj i.rev)
        (IndexedCycle.reverse C₁)
        (fun j ↦ hC₁T j.rev) hjoin_rev hk_3 hfree hadj_rev
      exact not_isWalkFamilyFree_non_trans_all_out hm (IndexedCycle.reverse C) T
        (fun i ↦ hdisj i.rev)
        (IndexedCycle.reverse C₁) (fun j ↦ hC₁T j.rev) hall i₀.rev hk_t hfree

/-- Disjoint cycle-joined-to-tournament walk obstruction under the cardinality threshold
`2 * aHalf t + 1 ≤ #T`. -/
theorem not_isWalkFamilyFree_of_indexedCycle_joined_tournament_paper {D : Digraph V}
    {m k t : ℕ} (hm : 1 ≤ m) (ht : 1 ≤ t) (C : D.IndexedCycle m) (T : Finset V)
    (hdisj : ∀ i : Fin m, C.vertex i ∉ T)
    (hT : (D.induce (T : Set V)).IsTournament)
    (hjoin : ∀ (i : Fin m) (x : V), x ∈ T → D.Adj (C.vertex i) x ∨ D.Adj x (C.vertex i))
    (hcard : 2 * aHalf t + 1 ≤ #T)
    (hk : max (t + 1) (3 * Nat.clog 2 (t + 1)) ≤ k) :
    ¬ IsWalkFamilyFree D k (t + 1) :=
  not_isWalkFamilyFree_of_indexedCycle_joined_tournament hm ht C T hdisj hT hjoin (by omega) hk

end Lemma13

end Papers.arxiv_2106_00212

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rebekah Herrman, Stephen G. Z. Smith, "On
   the length of L-Grundy sequences", arXiv:2108.12264, https://arxiv.org/abs/2108.12264.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GrundyDomination.LGrundy
public import PaperLib.Combinatorics.GrundyDomination.Basic

/-!
# Families of Full-Order L-Grundy Graphs and Full-Order Total Grundy Graphs

Formalization of the first half of Section 3.3 of Rebekah Herrman and Stephen G. Z. Smith,
*On the length of L-Grundy sequences* (`arXiv:2108.12264v1`,
`main.tex`), covering leaf-attachment constructions producing
full-order L-Grundy graphs and the Brešar–Henning–Rall (2016) characterization of graphs whose
total Grundy domination number equals their order.

## Main declarations

- **Leaf attachment outside an L-Grundy sequence**:
  `Papers.arxiv_2108_12264.attachLeavesOutside`,
  `Papers.arxiv_2108_12264.attachLeavesOutside_def`,
  `Papers.arxiv_2108_12264.attachLeavesOutside_adj_inl_inl`,
  `Papers.arxiv_2108_12264.attachLeavesOutside_adj_inl_inr`,
  `Papers.arxiv_2108_12264.attachLeavesOutside_adj_inr_inl`,
  `Papers.arxiv_2108_12264.attachLeavesOutside_adj_inr_inr`,
  `Papers.arxiv_2108_12264.lGrundyDominationNumber_attachLeavesOutside`,
  `Papers.arxiv_2108_12264.exists_graph_lGrundyDominationNumber_eq_two_mul_sub`.
- **Characterization of $\gamma_{\mathrm{gr}}^t(G) = |V(G)|$** (Brešar–Henning–Rall 2016):
  `Papers.arxiv_2108_12264.totalGrundyDominationNumber_eq_card_iff`.
- **Full-order remark**:
  `Papers.arxiv_2108_12264.lGrundyDominationNumber_eq_card_of_totalGrundyDominationNumber_eq_card`
- **Degree-two leaf attachment**:
  `Papers.arxiv_2108_12264.attachLeafAtTwoLeDegree`,
  `Papers.arxiv_2108_12264.attachLeafAtTwoLeDegree_def`,
  `Papers.arxiv_2108_12264.attachLeafAtTwoLeDegree_adj_inl_inl`,
  `Papers.arxiv_2108_12264.attachLeafAtTwoLeDegree_adj_inl_inr`,
  `Papers.arxiv_2108_12264.attachLeafAtTwoLeDegree_adj_inr_inl`,
  `Papers.arxiv_2108_12264.attachLeafAtTwoLeDegree_adj_inr_inr`,
  `Papers.arxiv_2108_12264.lGrundyDominationNumber_attachLeafAtTwoLeDegree`.

## Source correspondence

`main.tex` (`arXiv:2108.12264v1`, Section 3.3):
- `` (`main.tex:332-340`): `attachLeavesOutside`,
  `lGrundyDominationNumber_attachLeavesOutside`,
  `exists_graph_lGrundyDominationNumber_eq_two_mul_sub`;
- `` (`main.tex:346-348`, Brešar–Henning–Rall 2016):
  `totalGrundyDominationNumber_eq_card_iff`;
- Remark (`main.tex:350`):
  `lGrundyDominationNumber_eq_card_of_totalGrundyDominationNumber_eq_card`,
  `attachLeafAtTwoLeDegree`, `lGrundyDominationNumber_attachLeafAtTwoLeDegree`.

## Formalization Notes

- In `` (`main.tex:347`), the printed text reads "$y_j$ adjacent to $x_j$
  means $i \ge j$", which is a typographical slip for "$y_i$ adjacent to $x_j$ implies
  $i \ge j$" (the characterization of Brešar–Henning–Rall 2016). The theorem
  `totalGrundyDominationNumber_eq_card_iff` formalizes the corrected condition
  `G.Adj (y i) (x j) → j.1 ≤ i.1`.
-/

public section

namespace Papers.arxiv_2108_12264

open SimpleGraph

/-! ### 1. Extending an L-Grundy Sequence by Attaching Pendant Leaves -/

section LeafAttachmentHelper

private lemma isLGrundySeq_attachLeaves {V W : Type*} {G : SimpleGraph V}
    {G' : SimpleGraph (V ⊕ W)} (ι : W → V) (hι : Function.Injective ι)
    (hadjLL : ∀ a b : V, G'.Adj (.inl a) (.inl b) ↔ G.Adj a b)
    (hadjLR : ∀ a : V, ∀ w : W, G'.Adj (.inl a) (.inr w) ↔ a = ι w)
    (hadjRR : ∀ w₁ w₂ : W, ¬ G'.Adj (.inr w₁) (.inr w₂))
    {S : List V} (hS : G.IsLGrundySeq S) (hdisj : ∀ v ∈ S, ∀ w : W, v ≠ ι w)
    {L : List W} (hL : L.Nodup) :
    G'.IsLGrundySeq (S.map Sum.inl ++ L.map Sum.inr ++ L.map (fun w ↦ Sum.inl (ι w))) := by
  let A : List (V ⊕ W) := S.map Sum.inl
  let B : List (V ⊕ W) := L.map Sum.inr
  let C : List (V ⊕ W) := L.map (fun w ↦ Sum.inl (ι w))
  let T : List (V ⊕ W) := A ++ B ++ C
  have hnod : T.Nodup := by
    refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨hS.nodup.map Sum.inl_injective,
      hL.map Sum.inr_injective, ?_⟩, hL.map (Sum.inl_injective.comp hι), ?_⟩
    · intro x hx y hy hxy
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hy
      exact Sum.inl_ne_inr hxy
    · intro x hx y hy hxy
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hy
      simp only [List.mem_append, A, B, List.mem_map] at hx
      rcases hx with ⟨v, hv, rfl⟩ | ⟨w', _, h⟩
      · exact hdisj v hv w (Sum.inl.inj hxy)
      · exact Sum.inr_ne_inl (h.trans hxy)
  refine ⟨hnod, fun i ↦ ?_⟩
  by_cases hiA : i.1 < A.length
  · have hiS : i.1 < S.length := by simpa [A] using hiA
    have hiAB : i.1 < (A ++ B).length := lt_of_lt_of_le hiA (by simp)
    have hTi : T[i] = .inl (S[i.1]'hiS) := by
      dsimp only [T]
      rw [Fin.getElem_fin, List.getElem_append_left hiAB, List.getElem_append_left hiA]
      simp [A]
    obtain ⟨w, hw⟩ := hS.2 ⟨i.1, hiS⟩
    rw [mem_lGrundyFootprint_iff] at hw
    refine ⟨.inl w, (mem_lGrundyFootprint_iff G' T i (.inl w)).mpr ⟨?_, fun j hj hmem ↦ ?_⟩⟩
    · rw [mem_closedNeighborSet, hTi]
      rcases hw.1 with hEq | hAdj
      · exact Or.inl (congrArg Sum.inl hEq)
      · exact Or.inr ((hadjLL _ _).mpr hAdj)
    · have hjA : j.1 < A.length := lt_trans hj hiA
      have hjS : j.1 < S.length := by simpa [A] using hjA
      have hjAB : j.1 < (A ++ B).length := lt_of_lt_of_le hjA (by simp)
      have hTj : T[j] = .inl (S[j.1]'hjS) := by
        dsimp only [T]
        rw [Fin.getElem_fin, List.getElem_append_left hjAB, List.getElem_append_left hjA]
        simp [A]
      rw [mem_neighborSet, hTj, hadjLL] at hmem
      exact hw.2 ⟨j.1, hjS⟩ hj hmem
  · by_cases hiAB : i.1 < (A ++ B).length
    · let m : ℕ := i.1 - A.length
      have hm : m < L.length := by
        simp only [List.length_append, B, List.length_map] at hiAB
        omega
      let w₀ : W := L[m]'hm
      have hTi : T[i] = .inr w₀ := by
        dsimp only [T]
        rw [Fin.getElem_fin, List.getElem_append_left hiAB,
          List.getElem_append_right (Nat.le_of_not_lt hiA)]
        simp [B, m, w₀]
      refine ⟨.inr w₀, (mem_lGrundyFootprint_iff G' T i (.inr w₀)).mpr ⟨?_, fun j hj hmem ↦ ?_⟩⟩
      · rw [mem_closedNeighborSet, hTi]
        exact Or.inl rfl
      · have hjAB : j.1 < (A ++ B).length := lt_trans hj hiAB
        dsimp only [T] at hmem
        rw [mem_neighborSet, Fin.getElem_fin, List.getElem_append_left hjAB] at hmem
        by_cases hjA : j.1 < A.length
        · have hjS : j.1 < S.length := by simpa [A] using hjA
          rw [List.getElem_append_left hjA] at hmem
          have hAj : (A[j.1]'hjA) = .inl (S[j.1]'hjS) := by simp [A]
          rw [hAj, hadjLR] at hmem
          exact hdisj _ (List.getElem_mem _) w₀ hmem
        · have hjB : j.1 - A.length < B.length := by
            simp only [List.length_append] at hjAB
            omega
          have hjL : j.1 - A.length < L.length := by simpa [B] using hjB
          rw [List.getElem_append_right (Nat.le_of_not_lt hjA)] at hmem
          have hBj : (B[j.1 - A.length]'hjB) = .inr (L[j.1 - A.length]'hjL) := by simp [B]
          rw [hBj] at hmem
          exact hadjRR _ _ hmem
    · let m : ℕ := i.1 - (A ++ B).length
      have hm : m < L.length := by
        have hAB : (A ++ B).length = S.length + L.length := by
          simp [A, B, List.length_append, List.length_map]
        have hiT : i.1 < S.length + (L.length + L.length) := by
          simpa [T, A, B, C, List.length_append, List.length_map] using i.2
        omega
      let w₀ : W := L[m]'hm
      have hTi : T[i] = .inl (ι w₀) := by
        dsimp only [T]
        rw [Fin.getElem_fin, List.getElem_append_right (Nat.le_of_not_lt hiAB)]
        simp [C, m, w₀]
      refine ⟨.inr w₀, (mem_lGrundyFootprint_iff G' T i (.inr w₀)).mpr ⟨?_, fun j hj hmem ↦ ?_⟩⟩
      · rw [mem_closedNeighborSet, hTi]
        exact Or.inr ((hadjLR (ι w₀) w₀).mpr rfl)
      · rw [mem_neighborSet] at hmem
        by_cases hjA : j.1 < A.length
        · have hjS : j.1 < S.length := by simpa [A] using hjA
          have hjAB : j.1 < (A ++ B).length := lt_of_lt_of_le hjA (by simp)
          have hTj : T[j] = .inl (S[j.1]'hjS) := by
            dsimp only [T]
            rw [Fin.getElem_fin, List.getElem_append_left hjAB, List.getElem_append_left hjA]
            simp [A]
          rw [hTj, hadjLR] at hmem
          exact hdisj _ (List.getElem_mem _) w₀ hmem
        · by_cases hjAB : j.1 < (A ++ B).length
          · have hjB : j.1 - A.length < B.length := by
              simp only [List.length_append] at hjAB
              omega
            have hjL : j.1 - A.length < L.length := by simpa [B] using hjB
            have hTj : T[j] = .inr (L[j.1 - A.length]'hjL) := by
              dsimp only [T]
              rw [Fin.getElem_fin, List.getElem_append_left hjAB,
                List.getElem_append_right (Nat.le_of_not_lt hjA)]
              simp [B]
            rw [hTj] at hmem
            exact hadjRR _ _ hmem
          · let r : ℕ := j.1 - (A ++ B).length
            have hr : r < L.length := by
              have hji : j.1 < i.1 := hj
              omega
            have hrm : r < m := by
              have hji : j.1 < i.1 := hj
              omega
            have hTj : T[j] = .inl (ι (L[r]'hr)) := by
              dsimp only [T]
              rw [Fin.getElem_fin, List.getElem_append_right (Nat.le_of_not_lt hjAB)]
              simp [C, r]
            rw [hTj, hadjLR] at hmem
            have hEq : L[r]'hr = L[m]'hm := hι hmem
            have hIdx :=
              List.nodup_iff_injective_getElem.mp hL (a₁ := ⟨r, hr⟩) (a₂ := ⟨m, hm⟩) hEq
            exact absurd (congrArg Fin.val hIdx) (Nat.ne_of_lt hrm)

end LeafAttachmentHelper

/-! ### 2. Attaching Leaves Outside an L-Grundy Sequence -/

section AddingMultipleVertices

variable {V : Type*}

/-- Attach a pendant leaf `.inr u` to every vertex `u ∉ S` of `G`. -/
@[expose] def attachLeavesOutside (G : SimpleGraph V) (S : List V) :
    SimpleGraph (V ⊕ {v : V // v ∉ S}) where
  Adj x y := match x, y with
    | .inl a, .inl b => G.Adj a b
    | .inl a, .inr u => a = u.1
    | .inr u, .inl a => a = u.1
    | .inr _, .inr _ => False
  symm := ⟨by
    rintro (a | u) (b | v) h
    · exact h.symm
    · exact h
    · exact h
    · exact h⟩
  loopless := ⟨by
    rintro (a | u) h
    · exact G.loopless.irrefl a h
    · exact h⟩

lemma attachLeavesOutside_def (G : SimpleGraph V) (S : List V)
    (x y : V ⊕ {v : V // v ∉ S}) :
    (attachLeavesOutside G S).Adj x y = match x, y with
      | .inl a, .inl b => G.Adj a b
      | .inl a, .inr u => a = u.1
      | .inr u, .inl a => a = u.1
      | .inr _, .inr _ => False := rfl

@[simp, grind =] lemma attachLeavesOutside_adj_inl_inl (G : SimpleGraph V) (S : List V)
    (a b : V) : (attachLeavesOutside G S).Adj (.inl a) (.inl b) ↔ G.Adj a b := Iff.rfl

@[simp, grind =] lemma attachLeavesOutside_adj_inl_inr (G : SimpleGraph V) (S : List V)
    (a : V) (u : {v : V // v ∉ S}) :
    (attachLeavesOutside G S).Adj (.inl a) (.inr u) ↔ a = u.1 := Iff.rfl

@[simp, grind =] lemma attachLeavesOutside_adj_inr_inl (G : SimpleGraph V) (S : List V)
    (u : {v : V // v ∉ S}) (a : V) :
    (attachLeavesOutside G S).Adj (.inr u) (.inl a) ↔ a = u.1 := Iff.rfl

@[simp, grind =] lemma attachLeavesOutside_adj_inr_inr (G : SimpleGraph V) (S : List V)
    (u v : {v : V // v ∉ S}) :
    (attachLeavesOutside G S).Adj (.inr u) (.inr v) ↔ False := Iff.rfl

/-- Attaching a pendant leaf to each vertex outside an L-Grundy sequence `S` yields a graph of
order `2 * Nat.card V - S.length` whose L-Grundy domination number equals its order. -/
theorem lGrundyDominationNumber_attachLeavesOutside [Finite V] {G : SimpleGraph V}
    {S : List V} (hS : G.IsLGrundySeq S) :
    (attachLeavesOutside G S).lGrundyDominationNumber = 2 * Nat.card V - S.length := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hV : Nat.card V = Fintype.card V := Nat.card_eq_fintype_card
  have hOutCard : Fintype.card {v : V // v ∉ S} = Nat.card V - S.length := by
    rw [Fintype.card_of_subtype S.toFinsetᶜ (fun x ↦ by simp),
      Finset.card_compl, List.toFinset_card_of_nodup hS.nodup, hV]
  have hSlen : S.length ≤ Nat.card V := hS.length_le_natCard
  have hTotalCard : Nat.card (V ⊕ {v : V // v ∉ S}) = 2 * Nat.card V - S.length := by
    rw [Nat.card_eq_fintype_card, Fintype.card_sum, hOutCard, hV]
    omega
  refine le_antisymm ((attachLeavesOutside G S).lGrundyDominationNumber_le_natCard.trans_eq
    hTotalCard) ?_
  let L : List {v : V // v ∉ S} := (Finset.univ : Finset {v : V // v ∉ S}).toList
  have hseq := isLGrundySeq_attachLeaves (G := G) (G' := attachLeavesOutside G S)
    Subtype.val Subtype.val_injective (attachLeavesOutside_adj_inl_inl G S)
    (attachLeavesOutside_adj_inl_inr G S) (fun _ _ h ↦ h) hS
    (fun v hv w hvw ↦ w.2 (hvw ▸ hv)) (L := L) (Finset.nodup_toList _)
  have hlen : (S.map Sum.inl ++ L.map Sum.inr ++ L.map (fun w ↦ Sum.inl (Subtype.val w))).length =
      2 * Nat.card V - S.length := by
    have hL : L.length = Nat.card V - S.length := by simpa [L] using hOutCard
    simp only [List.length_append, List.length_map, hL]
    omega
  exact hlen ▸ hseq.length_le_lGrundyDominationNumber

/-- If a finite graph `G` has $\gamma_{\mathrm{gr}}^L(G) = k < |V(G)|$, then there exists a graph
on `2 * Nat.card V - k` vertices whose L-Grundy domination number equals its order. -/
theorem exists_graph_lGrundyDominationNumber_eq_two_mul_sub [Finite V] (G : SimpleGraph V)
    {k : ℕ} (hk : G.lGrundyDominationNumber = k) (hlt : k < Nat.card V) :
    ∃ G' : SimpleGraph (Fin (2 * Nat.card V - k)),
      G'.lGrundyDominationNumber = 2 * Nat.card V - k := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hV : Nat.card V = Fintype.card V := Nat.card_eq_fintype_card
  obtain ⟨S, hS, hSlen⟩ := G.exists_isLGrundySeq_length_eq
  have hSk : S.length = k := hSlen.trans hk
  have hOutCard : Fintype.card {v : V // v ∉ S} = Nat.card V - k := by
    rw [Fintype.card_of_subtype S.toFinsetᶜ (fun x ↦ by simp),
      Finset.card_compl, List.toFinset_card_of_nodup hS.nodup, ← hV, hSk]
  have hcard : Fintype.card (V ⊕ {v : V // v ∉ S}) = 2 * Nat.card V - k := by
    rw [Fintype.card_sum, hOutCard, hV]
    have hkle : k ≤ Fintype.card V := Nat.le_of_lt (hV ▸ hlt)
    omega
  let e : (V ⊕ {v : V // v ∉ S}) ≃ Fin (2 * Nat.card V - k) := Fintype.equivFinOfCardEq hcard
  let G' : SimpleGraph (Fin (2 * Nat.card V - k)) := (attachLeavesOutside G S).comap e.symm
  let iso : attachLeavesOutside G S ≃g G' :=
    ⟨e, fun {a b} ↦ by simp only [G', comap_adj, Equiv.symm_apply_apply]⟩
  refine ⟨G', ?_⟩
  rw [← iso.lGrundyDominationNumber_eq, lGrundyDominationNumber_attachLeavesOutside hS, hSk]

end AddingMultipleVertices

/-! ### 3. Characterization of Full-Order Total Grundy Graphs -/

section TotalCharacterization

variable {V : Type*}

/-- **Brešar–Henning–Rall (2016) characterization of full-order total Grundy graphs**:
$\gamma_{\mathrm{gr}}^t(G) = |V(G)|$ if and only if $|V(G)| = 2k$ and the vertices can be
partitioned and indexed as $x_0, \ldots, x_{k-1}, y_0, \ldots, y_{k-1}$ such that $x_i$ is
adjacent to $y_i$, $\{x_0, \ldots, x_{k-1}\}$ is independent, and $y_i$ adjacent to $x_j$
implies $j \le i$. -/
theorem totalGrundyDominationNumber_eq_card_iff [Fintype V] (G : SimpleGraph V) :
    G.totalGrundyDominationNumber = Fintype.card V ↔
      ∃ (k : ℕ), Fintype.card V = 2 * k ∧ ∃ (x y : Fin k → V),
        Function.Injective (Sum.elim x y) ∧
        (∀ i : Fin k, G.Adj (x i) (y i)) ∧
        (∀ i j : Fin k, ¬ G.Adj (x i) (x j)) ∧
        (∀ i j : Fin k, G.Adj (y i) (x j) → j.1 ≤ i.1) := by
  classical
  constructor
  · intro htot
    let n : ℕ := Fintype.card V
    obtain ⟨S, hS, hSlen⟩ := G.exists_isTotalGrundySeq_length_eq
    have hn : S.length = n := hSlen.trans htot
    let idx : Fin n → Fin S.length := fun i ↦ ⟨i.1, lt_of_lt_of_eq i.2 hn.symm⟩
    let s : Fin n → V := fun i ↦ S[idx i]
    have hs_inj : Function.Injective s := fun i j hij ↦ by
      have hidx := List.nodup_iff_injective_getElem.mp hS.nodup
        (a₁ := idx i) (a₂ := idx j) hij
      exact Fin.ext (by simpa [idx] using congrArg Fin.val hidx)
    let e : Fin n ≃ V :=
      Equiv.ofBijective s ((Fintype.bijective_iff_injective_and_card s).mpr ⟨hs_inj, by simp [n]⟩)
    have he_apply : ∀ i : Fin n, e i = S[idx i] := fun _ ↦ rfl
    have hfoot : ∀ i : Fin n, ∃ w : V, w ∈ G.totalGrundyFootprint S (idx i) :=
      fun i ↦ hS (idx i)
    let w : Fin n → V := fun i ↦ (hfoot i).choose
    have hw_spec : ∀ i : Fin n, w i ∈ G.totalGrundyFootprint S (idx i) :=
      fun i ↦ (hfoot i).choose_spec
    have hw_adj : ∀ i : Fin n, G.Adj (e i) (w i) := fun i ↦ by
      have hm := ((mem_totalGrundyFootprint_iff G S (idx i) (w i)).mp (hw_spec i)).1
      simpa [mem_neighborSet, he_apply] using hm
    have hw_not : ∀ i j : Fin n, j < i → ¬ G.Adj (e j) (w i) := fun i j hij h ↦ by
      have hm := ((mem_totalGrundyFootprint_iff G S (idx i) (w i)).mp (hw_spec i)).2 (idx j) hij
      apply hm
      simpa [mem_neighborSet, he_apply] using h
    have hw_inj : Function.Injective w := fun i j hweq ↦ by
      rcases lt_trichotomy i j with hij | rfl | hji
      · exact False.elim (hw_not j i hij (hweq ▸ hw_adj i))
      · rfl
      · exact False.elim (hw_not i j hji (hweq.symm ▸ hw_adj j))
    let wEquiv : Fin n ≃ V :=
      Equiv.ofBijective w ((Fintype.bijective_iff_injective_and_card w).mpr ⟨hw_inj, by simp [n]⟩)
    let π : Equiv.Perm (Fin n) := wEquiv.trans e.symm
    have heπ : ∀ i : Fin n, e (π i) = w i := fun i ↦ by simp [π, wEquiv]
    have hπ_ne : ∀ i : Fin n, π i ≠ i := fun i hi ↦ by
      have hadj : G.Adj (e i) (e (π i)) := heπ i ▸ hw_adj i
      rw [hi] at hadj
      exact G.loopless.irrefl (e i) hadj
    have h_key : ∀ a b : Fin n, G.Adj (e a) (w b) → b ≤ a := fun a b hab ↦
      not_lt.mp fun hlt ↦ hw_not b a hlt hab
    have h_key_perm : ∀ a b : Fin n, G.Adj (e a) (e b) → π.symm b ≤ a := fun a b hab ↦ by
      rw [← π.apply_symm_apply b, heπ] at hab
      exact h_key a (π.symm b) hab
    have h_invol_aux : ∀ (m : ℕ) (hm : m < n), π (π ⟨m, hm⟩) = ⟨m, hm⟩ := by
      intro m
      induction m using Nat.strong_induction_on with
      | ind m ih =>
        intro hm
        let i : Fin n := ⟨m, hm⟩
        let t : Fin n := π.symm i
        have hπt : π t = i := π.apply_symm_apply i
        have hti : t ≠ i := fun h ↦ hπ_ne t (hπt.trans h.symm)
        rcases lt_or_gt_of_ne hti with ht_lt | hi_lt
        · have hIH := ih t.1 ht_lt t.2
          have h1 : π (π t) = t := by simpa using hIH
          rw [hπt] at h1
          rw [h1, hπt]
        · have hadj : G.Adj (e i) (e t) := by
            have hts : G.Adj (e t) (w t) := hw_adj t
            rw [← heπ t, hπt] at hts
            exact hts.symm
          have hk_le : π.symm t ≤ i := h_key_perm i t hadj
          let r : Fin n := π.symm t
          have hπr : π r = t := π.apply_symm_apply t
          have hr_eq : r = i := by
            by_contra hr_ne
            have hr_lt : r < i := lt_of_le_of_ne hk_le hr_ne
            have hIH := ih r.1 hr_lt r.2
            have h1 : π (π r) = r := by simpa using hIH
            rw [hπr, hπt] at h1
            exact hr_ne h1.symm
          have hπi : π i = t := hr_eq ▸ hπr
          rw [hπi, hπt]
    have h_invol : ∀ i : Fin n, π (π i) = i := fun ⟨m, hm⟩ ↦ h_invol_aux m hm
    let B : Finset (Fin n) := Finset.univ.filter fun b : Fin n ↦ π b < b
    let A : Finset (Fin n) := Finset.univ.filter fun a : Fin n ↦ a < π a
    have hA_card : A.card = B.card := by
      refine (Finset.card_bij (fun b _ ↦ π b) (fun b hb ↦ ?_) (fun b₁ _ b₂ _ h ↦ π.injective h)
        (fun a ha ↦ ?_)).symm
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, B, A] at hb ⊢
        simpa [h_invol b] using hb
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, A] at ha
        refine ⟨π a, ?_, h_invol a⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, B]
        simpa [h_invol a] using ha
    have hAB_disj : Disjoint A B := Finset.disjoint_left.mpr fun z hzA hzB ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, A, B] at hzA hzB
      exact lt_asymm hzA hzB
    have hAB_univ : A ∪ B = Finset.univ := by
      ext z
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, A, B]
      exact lt_or_gt_of_ne (hπ_ne z).symm
    let k : ℕ := B.card
    have hcard2k : Fintype.card V = 2 * k := by
      change n = 2 * k
      calc
        n = (Finset.univ : Finset (Fin n)).card := (Fintype.card_fin n).symm
        _ = (A ∪ B).card := by rw [hAB_univ]
        _ = A.card + B.card := Finset.card_union_of_disjoint hAB_disj
        _ = 2 * k := by omega
    let bEmb : Fin k ↪o Fin n := B.orderEmbOfFin rfl
    have hbEmb_mem : ∀ i : Fin k, π (bEmb i) < bEmb i := fun i ↦
      (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem B rfl i)).2
    let x : Fin k → V := fun i ↦ e (π (bEmb i))
    let y : Fin k → V := fun i ↦ e (bEmb i)
    refine ⟨k, hcard2k, x, y, ?_, ?_, ?_, ?_⟩
    · rintro (i | i) (j | j) hij
      · exact congrArg Sum.inl (bEmb.injective (π.injective (e.injective hij)))
      · exfalso
        have hπeq : π (bEmb i) = bEmb j := e.injective hij
        have hlt1 : π (bEmb j) < bEmb j := hbEmb_mem j
        have hlt2 : bEmb j < π (bEmb j) := by
          rw [← hπeq, h_invol]
          exact hbEmb_mem i
        exact lt_asymm hlt1 hlt2
      · exfalso
        have hπeq : bEmb i = π (bEmb j) := e.injective hij
        have hlt1 : π (bEmb i) < bEmb i := hbEmb_mem i
        have hlt2 : bEmb i < π (bEmb i) := by
          rw [hπeq, h_invol]
          exact hbEmb_mem j
        exact lt_asymm hlt1 hlt2
      · exact congrArg Sum.inr (bEmb.injective (e.injective hij))
    · intro i
      have hadj : G.Adj (e (bEmb i)) (w (bEmb i)) := hw_adj (bEmb i)
      rw [← heπ (bEmb i)] at hadj
      exact hadj.symm
    · intro i j hadj
      have hadj1 : G.Adj (e (π (bEmb i))) (w (bEmb j)) := by simpa [x, heπ] using hadj
      have hadj2 : G.Adj (e (π (bEmb j))) (w (bEmb i)) := by simpa [x, heπ] using hadj.symm
      have h1 : bEmb j < bEmb i := lt_of_le_of_lt (h_key _ _ hadj1) (hbEmb_mem i)
      have h2 : bEmb i < bEmb j := lt_of_le_of_lt (h_key _ _ hadj2) (hbEmb_mem j)
      exact lt_asymm h1 h2
    · intro i j hadj
      have hadj' : G.Adj (e (bEmb i)) (w (bEmb j)) := by simpa [y, x, heπ] using hadj
      exact bEmb.le_iff_le.mp (h_key _ _ hadj')
  · rintro ⟨k, hcard, x, y, _, hxy, hxx, hyx⟩
    let X : List V := (List.finRange k).reverse.map x
    let Y : List V := (List.finRange k).map y
    let S : List V := X ++ Y
    have hXlen : X.length = k := by simp [X]
    have hYlen : Y.length = k := by simp [Y]
    have hSlen : S.length = 2 * k := by simp [S, hXlen, hYlen]; omega
    have hS : G.IsTotalGrundySeq S := fun i ↦ by
      by_cases hi : i.1 < k
      · have hiX : i.1 < X.length := hXlen ▸ hi
        let r : Fin k := ⟨k - 1 - i.1, by omega⟩
        have hSi : S[i] = x r := by
          dsimp only [S]
          rw [Fin.getElem_fin, List.getElem_append_left hiX]
          simp [X, List.getElem_reverse, r]
        refine ⟨y r, (mem_totalGrundyFootprint_iff G S i (y r)).mpr ⟨?_, fun j hj hmem ↦ ?_⟩⟩
        · rw [mem_neighborSet, hSi]
          exact hxy r
        · have hjX : j.1 < X.length := hXlen ▸ lt_trans hj hi
          let s : Fin k := ⟨k - 1 - j.1, by omega⟩
          have hSj : S[j] = x s := by
            dsimp only [S]
            rw [Fin.getElem_fin, List.getElem_append_left hjX]
            simp [X, List.getElem_reverse, s]
          rw [mem_neighborSet, hSj] at hmem
          have hrs : s.1 ≤ r.1 := hyx r s hmem.symm
          have hji : j.1 < i.1 := hj
          dsimp [r, s] at hrs
          omega
      · have hiX : ¬ i.1 < X.length := hXlen ▸ hi
        let r : Fin k := ⟨i.1 - k, by have := i.2; omega⟩
        have hSi : S[i] = y r := by
          dsimp only [S]
          rw [Fin.getElem_fin, List.getElem_append_right (Nat.le_of_not_lt hiX)]
          simp [Y, hXlen, r]
        refine ⟨x r, (mem_totalGrundyFootprint_iff G S i (x r)).mpr ⟨?_, fun j hj hmem ↦ ?_⟩⟩
        · rw [mem_neighborSet, hSi]
          exact (hxy r).symm
        · by_cases hjX : j.1 < X.length
          · have hjk : j.1 < k := hXlen ▸ hjX
            let s : Fin k := ⟨k - 1 - j.1, by omega⟩
            have hSj : S[j] = x s := by
              dsimp only [S]
              rw [Fin.getElem_fin, List.getElem_append_left hjX]
              simp [X, List.getElem_reverse, s]
            rw [mem_neighborSet, hSj] at hmem
            exact hxx s r hmem
          · have hjk : k ≤ j.1 := Nat.le_of_not_lt (hXlen ▸ hjX)
            let s : Fin k := ⟨j.1 - k, by have := j.2; omega⟩
            have hSj : S[j] = y s := by
              dsimp only [S]
              rw [Fin.getElem_fin, List.getElem_append_right (Nat.le_of_not_lt hjX)]
              simp [Y, hXlen, s]
            rw [mem_neighborSet, hSj] at hmem
            have hrs : r.1 ≤ s.1 := hyx s r hmem
            have hji : j.1 < i.1 := hj
            dsimp [r, s] at hrs
            omega
    exact le_antisymm
      (G.totalGrundyDominationNumber_le_natCard.trans_eq Nat.card_eq_fintype_card)
      (by simpa [hSlen, hcard] using hS.length_le_totalGrundyDominationNumber)

end TotalCharacterization

/-! ### 4. Full-Order L-Grundy Graphs via Degree-At-Least-Two Leaf Attachment -/

section DegreeTwoLeaves

variable {V : Type*}

/-- Every finite graph with $\gamma_{\mathrm{gr}}^t(G) = |V(G)|$ also satisfies
$\gamma_{\mathrm{gr}}^L(G) = |V(G)|$. -/
theorem lGrundyDominationNumber_eq_card_of_totalGrundyDominationNumber_eq_card
    [Fintype V] (G : SimpleGraph V) (h : G.totalGrundyDominationNumber = Fintype.card V) :
    G.lGrundyDominationNumber = Fintype.card V :=
  le_antisymm G.lGrundyDominationNumber_le_card
    (h ▸ G.totalGrundyDominationNumber_le_lGrundyDominationNumber)

/-- Attach a pendant leaf `.inr u` to every vertex `u` of `G` with degree at least `2`. -/
@[expose] def attachLeafAtTwoLeDegree [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    SimpleGraph (V ⊕ {v : V // 2 ≤ G.degree v}) where
  Adj x y := match x, y with
    | .inl a, .inl b => G.Adj a b
    | .inl a, .inr u => a = u.1
    | .inr u, .inl a => a = u.1
    | .inr _, .inr _ => False
  symm := ⟨by
    rintro (a | u) (b | v) h
    · exact h.symm
    · exact h
    · exact h
    · exact h⟩
  loopless := ⟨by
    rintro (a | u) h
    · exact G.loopless.irrefl a h
    · exact h⟩

lemma attachLeafAtTwoLeDegree_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x y : V ⊕ {v : V // 2 ≤ G.degree v}) :
    (attachLeafAtTwoLeDegree G).Adj x y = match x, y with
      | .inl a, .inl b => G.Adj a b
      | .inl a, .inr u => a = u.1
      | .inr u, .inl a => a = u.1
      | .inr _, .inr _ => False := rfl

@[simp, grind =] lemma attachLeafAtTwoLeDegree_adj_inl_inl [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (a b : V) :
    (attachLeafAtTwoLeDegree G).Adj (.inl a) (.inl b) ↔ G.Adj a b := Iff.rfl

@[simp, grind =] lemma attachLeafAtTwoLeDegree_adj_inl_inr [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (a : V) (u : {v : V // 2 ≤ G.degree v}) :
    (attachLeafAtTwoLeDegree G).Adj (.inl a) (.inr u) ↔ a = u.1 := Iff.rfl

@[simp, grind =] lemma attachLeafAtTwoLeDegree_adj_inr_inl [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u : {v : V // 2 ≤ G.degree v}) (a : V) :
    (attachLeafAtTwoLeDegree G).Adj (.inr u) (.inl a) ↔ a = u.1 := Iff.rfl

@[simp, grind =] lemma attachLeafAtTwoLeDegree_adj_inr_inr [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u v : {v : V // 2 ≤ G.degree v}) :
    (attachLeafAtTwoLeDegree G).Adj (.inr u) (.inr v) ↔ False := Iff.rfl

private lemma isAcyclic_induce_degree_le_one [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (G.induce {v : V | G.degree v ≤ 1}).IsAcyclic := by
  intro v c hc
  have hsnd : (G.induce {v : V | G.degree v ≤ 1}).Adj v c.snd := c.adj_snd hc.not_nil
  have hpen : (G.induce {v : V | G.degree v ≤ 1}).Adj v c.penultimate :=
    (c.adj_penultimate hc.not_nil).symm
  have hsnd_mem : c.snd.1 ∈ G.neighborFinset v.1 := (G.mem_neighborFinset v.1 c.snd.1).mpr hsnd
  have hpen_mem : c.penultimate.1 ∈ G.neighborFinset v.1 :=
    (G.mem_neighborFinset v.1 c.penultimate.1).mpr hpen
  have hv : G.degree v.1 ≤ 1 := v.2
  have hdeg : (G.neighborFinset v.1).card ≤ 1 := by
    rwa [G.card_neighborFinset_eq_degree]
  have heq : c.snd = c.penultimate :=
    Subtype.ext (Finset.card_le_one.mp hdeg _ hsnd_mem _ hpen_mem)
  exact hc.snd_ne_penultimate heq

/-- Attaching a pendant leaf to every vertex of `G` with degree at least `2` produces a graph
whose L-Grundy domination number equals its order. -/
theorem lGrundyDominationNumber_attachLeafAtTwoLeDegree [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (attachLeafAtTwoLeDegree G).lGrundyDominationNumber =
      Fintype.card (V ⊕ {v : V // 2 ≤ G.degree v}) := by
  classical
  let U : Set V := {v : V | G.degree v ≤ 1}
  have hAcyc : (G.induce U).IsAcyclic := isAcyclic_induce_degree_le_one G
  have hFull : (G.induce U).lGrundyDominationNumber = Nat.card U :=
    hAcyc.lGrundyDominationNumber_eq_natCard
  obtain ⟨S₀, hS₀, hS₀len⟩ := (G.induce U).exists_isLGrundySeq_length_eq
  let S : List V := S₀.map Subtype.val
  have hS : G.IsLGrundySeq S := hS₀.map_coe_of_induce
  have hdisj : ∀ v ∈ S, ∀ w : {v : V // 2 ≤ G.degree v}, v ≠ w.1 := by
    intro v hv w heq
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hv
    have hu : G.degree u.1 ≤ 1 := u.2
    have hw : 2 ≤ G.degree w.1 := w.2
    rw [heq] at hu
    omega
  let L : List {v : V // 2 ≤ G.degree v} :=
    (Finset.univ : Finset {v : V // 2 ≤ G.degree v}).toList
  have hseq := isLGrundySeq_attachLeaves (G := G) (G' := attachLeafAtTwoLeDegree G)
    Subtype.val Subtype.val_injective (attachLeafAtTwoLeDegree_adj_inl_inl G)
    (attachLeafAtTwoLeDegree_adj_inl_inr G) (fun _ _ h ↦ h) hS hdisj (L := L)
    (Finset.nodup_toList _)
  let eSplit : U ⊕ {v : V // 2 ≤ G.degree v} ≃ V :=
    { toFun := Sum.elim Subtype.val Subtype.val
      invFun := fun v ↦ if h : G.degree v ≤ 1 then .inl ⟨v, h⟩ else .inr ⟨v, by omega⟩
      left_inv := by
        rintro (⟨v, hv⟩ | ⟨v, hv⟩) <;> dsimp <;> split_ifs with h
        · rfl
        · have : G.degree v ≤ 1 := hv; omega
        · have : 2 ≤ G.degree v := hv; omega
        · rfl
      right_inv := fun v ↦ by
        dsimp
        split_ifs <;> rfl }
  have hsum : Fintype.card U + Fintype.card {v : V // 2 ≤ G.degree v} = Fintype.card V := by
    rw [← Fintype.card_sum]
    exact Fintype.card_congr eSplit
  have hlen : (S.map Sum.inl ++ L.map Sum.inr ++ L.map (fun w ↦ Sum.inl (Subtype.val w))).length =
      Fintype.card (V ⊕ {v : V // 2 ≤ G.degree v}) := by
    have hSlen : S.length = Fintype.card U := by
      simpa [S, hFull, Nat.card_eq_fintype_card] using hS₀len
    have hLlen : L.length = Fintype.card {v : V // 2 ≤ G.degree v} := by simp [L]
    simp only [List.length_append, List.length_map, hSlen, hLlen, Fintype.card_sum]
    omega
  exact le_antisymm (attachLeafAtTwoLeDegree G).lGrundyDominationNumber_le_card
    (hlen ▸ hseq.length_le_lGrundyDominationNumber)

end DegreeTwoLeaves

end Papers.arxiv_2108_12264

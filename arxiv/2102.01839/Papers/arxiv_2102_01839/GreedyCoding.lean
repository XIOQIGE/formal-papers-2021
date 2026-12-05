module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reyna Hulett, Shubham Chandak, Mary
   Wootters, "On Coding for an Abstracted Nanopore Channel for DNA Storage", arXiv:2102.01839
   (v1), https://arxiv.org/abs/2102.01839. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_01839.Defs
public import Papers.arxiv_2102_01839.CapacityBounds
public import Papers.arxiv_2102_01839.BlockCoding
public import Papers.arxiv_2102_01839.GreedyAnalysis

/-!
# Section 5.2: Constructive Trie Implementation of "Greedy" Encoding (`arXiv:2102.01839v1`)

This module formalizes Lemma 6(3) and the worked example (`writeup.tex:442, 454-457`) of
*On Coding for an Abstracted Nanopore Channel for DNA Storage* (`arXiv:2102.01839v1`):

* **Constructive 4-ary Tries (`DNATrie`)** with tracked insertion, subtree navigation, and
  backtrack-free path extraction (`DNATrie.insert`, `DNATrie.mem`, `DNATrie.subtree`,
  `DNATrie.extractPath`).
* **`GreedyTrieScheme` and `buildGreedyTrieScheme`**: constructs `trie0` (for `f⁻¹(0)`),
  `trie1` (for `f⁻¹(1)`), and leaf pointers `leafPtr0`, `leafPtr1` in at most `3 * k * 4 ^ k`
  steps (`O(k 4^k)`).
* **Linear-Time Greedy Encoder and Decoder**: computable `greedyEncodeWithSteps` / `greedyEncode`
  and `greedyDecodeWithSteps` / `greedyDecode` with exact round-trip recovery, linear step bounds,
  and combined specification `greedy_trie_scheme_spec`.
* **Worked Example (`writeup.tex:457`)**: `k = 6, ℓ = 4` achieves rate `1 / 2` with probability at
  least `1 - 1 / 128` for both arbitrary and balanced binary mappings.
-/

public section

namespace Papers.arxiv_2102_01839

open Filter Topology Finset

/-!
## Lemma 6(3): Constructive Tries with Leaf Pointers and Linear-Time Coding (`writeup.tex:442, 454`)
-/

/-- Computable 4-ary trie over DNA nucleotide sequences `{A, C, G, T}*` (`writeup.tex:454`). -/
inductive DNATrie : Type
  | empty : DNATrie
  | leaf : DNATrie
  | branch (cA cC cG cT : DNATrie) : DNATrie
  deriving DecidableEq, Repr

/-- Inserts a DNA base list `bs` into a `DNATrie`, returning the updated trie and exact step count
`bs.length`. -/
def DNATrie.insert : List DNABase → DNATrie → DNATrie × ℕ
  | [], _ => (.leaf, 0)
  | x :: xs, t =>
      let (cA, cC, cG, cT) := match t with
        | .branch cA cC cG cT => (cA, cC, cG, cT)
        | _ => (.empty, .empty, .empty, .empty)
      match x with
      | .A => let r := DNATrie.insert xs cA; (.branch r.1 cC cG cT, r.2 + 1)
      | .C => let r := DNATrie.insert xs cC; (.branch cA r.1 cG cT, r.2 + 1)
      | .G => let r := DNATrie.insert xs cG; (.branch cA cC r.1 cT, r.2 + 1)
      | .T => let r := DNATrie.insert xs cT; (.branch cA cC cG r.1, r.2 + 1)

/-- Tests membership of a DNA base list `bs` in a `DNATrie`. -/
def DNATrie.mem : List DNABase → DNATrie → Bool
  | [], .leaf => true
  | [], _ => false
  | x :: xs, .branch cA cC cG cT =>
      match x with
      | .A => DNATrie.mem xs cA
      | .C => DNATrie.mem xs cC
      | .G => DNATrie.mem xs cG
      | .T => DNATrie.mem xs cT
  | _ :: _, _ => false

/-- Navigates down prefix `ps` in a `DNATrie`, returning the internal node subtree at `ps`
(or `none` if absent) and the exact number of navigation steps (`≤ ps.length`). -/
def DNATrie.subtree : List DNABase → DNATrie → Option DNATrie × ℕ
  | [], .empty => (none, 0)
  | [], t => (some t, 0)
  | x :: xs, .branch cA cC cG cT =>
      let child := match x with
        | .A => cA
        | .C => cC
        | .G => cG
        | .T => cT
      let r := DNATrie.subtree xs child
      (r.1, r.2 + 1)
  | _ :: _, _ => (none, 0)

/-- Follows the first non-empty branch down `d` levels in a `DNATrie` with zero backtracking,
returning a valid length-`d` path to a leaf and the number of steps (`≤ d`). -/
def DNATrie.extractPath : ℕ → DNATrie → Option (List DNABase) × ℕ
  | 0, .leaf => (some [], 0)
  | 0, _ => (none, 0)
  | d + 1, .branch cA cC cG cT =>
      if cA ≠ .empty then
        let r := DNATrie.extractPath d cA
        (r.1.map (.A :: ·), r.2 + 1)
      else if cC ≠ .empty then
        let r := DNATrie.extractPath d cC
        (r.1.map (.C :: ·), r.2 + 1)
      else if cG ≠ .empty then
        let r := DNATrie.extractPath d cG
        (r.1.map (.G :: ·), r.2 + 1)
      else if cT ≠ .empty then
        let r := DNATrie.extractPath d cT
        (r.1.map (.T :: ·), r.2 + 1)
      else
        (none, 0)
  | _ + 1, _ => (none, 0)

@[simp]
theorem DNATrie.insert_steps : ∀ (bs : List DNABase) (t : DNATrie),
    (DNATrie.insert bs t).2 = bs.length
  | [], _ => rfl
  | x :: xs, t => by
      cases t <;> cases x <;> simp [DNATrie.insert, DNATrie.insert_steps xs]

@[simp]
theorem DNATrie.mem_empty : ∀ (bs : List DNABase), DNATrie.mem bs .empty = false
  | [] => rfl
  | _ :: _ => rfl

theorem DNATrie.mem_insert_iff : ∀ (bs₁ bs₂ : List DNABase) (t : DNATrie),
    bs₁.length = bs₂.length →
    (DNATrie.mem bs₁ (DNATrie.insert bs₂ t).1 = true ↔
      bs₁ = bs₂ ∨ DNATrie.mem bs₁ t = true)
  | [], [], t, _ => by simp [DNATrie.insert, DNATrie.mem]
  | _ :: _, [], _, h => by simp at h
  | [], _ :: _, _, h => by simp at h
  | x₁ :: xs₁, x₂ :: xs₂, t, hlen => by
      have hxs : xs₁.length = xs₂.length := by simpa using hlen
      cases t with
      | empty =>
          cases x₁ <;> cases x₂ <;>
            simp [DNATrie.insert, DNATrie.mem, DNATrie.mem_insert_iff xs₁ xs₂ .empty hxs]
      | leaf =>
          cases x₁ <;> cases x₂ <;>
            simp [DNATrie.insert, DNATrie.mem, DNATrie.mem_insert_iff xs₁ xs₂ .empty hxs]
      | branch cA cC cG cT =>
          cases x₁ <;> cases x₂ <;>
            simp [DNATrie.insert, DNATrie.mem, DNATrie.mem_insert_iff xs₁ xs₂ _ hxs]

theorem DNATrie.subtree_steps_le : ∀ (ps : List DNABase) (t : DNATrie),
    (DNATrie.subtree ps t).2 ≤ ps.length
  | [], .empty => le_rfl
  | [], .leaf => le_rfl
  | [], .branch _ _ _ _ => le_rfl
  | _ :: _, .empty => Nat.zero_le _
  | _ :: _, .leaf => Nat.zero_le _
  | x :: xs, .branch cA cC cG cT => by
      cases x <;> simpa [DNATrie.subtree] using Nat.succ_le_succ (DNATrie.subtree_steps_le xs _)

theorem DNATrie.mem_append_iff_subtree : ∀ (ps ss : List DNABase) (t : DNATrie),
    DNATrie.mem (ps ++ ss) t = true ↔
      ∃ sub, (DNATrie.subtree ps t).1 = some sub ∧ DNATrie.mem ss sub = true
  | [], ss, t => by
      cases t with
      | empty => simp [DNATrie.subtree, DNATrie.mem_empty]
      | leaf => simp [DNATrie.subtree]
      | branch cA cC cG cT => simp [DNATrie.subtree]
  | x :: ps, ss, t => by
      cases t with
      | empty => simp [DNATrie.subtree]
      | leaf => simp [DNATrie.subtree, DNATrie.mem]
      | branch cA cC cG cT =>
          cases x <;>
            simpa [DNATrie.subtree, DNATrie.mem] using DNATrie.mem_append_iff_subtree ps ss _

theorem DNATrie.extractPath_steps_le : ∀ (d : ℕ) (t : DNATrie),
    (DNATrie.extractPath d t).2 ≤ d
  | 0, .leaf => le_rfl
  | 0, .empty => le_rfl
  | 0, .branch _ _ _ _ => le_rfl
  | _ + 1, .empty => Nat.zero_le _
  | _ + 1, .leaf => Nat.zero_le _
  | d + 1, .branch cA cC cG cT => by
      dsimp [DNATrie.extractPath]
      by_cases hA : cA = .empty
      · simp only [hA, not_true_eq_false, ↓reduceIte]
        by_cases hC : cC = .empty
        · simp only [hC, not_true_eq_false, ↓reduceIte]
          by_cases hG : cG = .empty
          · simp only [hG, not_true_eq_false, ↓reduceIte]
            by_cases hT : cT = .empty
            · simp only [hT, not_true_eq_false, ↓reduceIte]
              exact Nat.zero_le _
            · simp only [hT, not_false_eq_true, ↓reduceIte]
              exact Nat.succ_le_succ (DNATrie.extractPath_steps_le d cT)
          · simp only [hG, not_false_eq_true, ↓reduceIte]
            exact Nat.succ_le_succ (DNATrie.extractPath_steps_le d cG)
        · simp only [hC, not_false_eq_true, ↓reduceIte]
          exact Nat.succ_le_succ (DNATrie.extractPath_steps_le d cC)
      · simp only [hA, not_false_eq_true, ↓reduceIte]
        exact Nat.succ_le_succ (DNATrie.extractPath_steps_le d cA)

theorem DNATrie.extractPath_sound : ∀ (d : ℕ) (t : DNATrie) (bs : List DNABase),
    (DNATrie.extractPath d t).1 = some bs →
    bs.length = d ∧ DNATrie.mem bs t = true
  | 0, .leaf, bs, h => by
      simp only [DNATrie.extractPath, Option.some.injEq] at h
      subst h
      exact ⟨rfl, rfl⟩
  | 0, .empty, _, h => by simp [DNATrie.extractPath] at h
  | 0, .branch _ _ _ _, _, h => by simp [DNATrie.extractPath] at h
  | _ + 1, .empty, _, h => by simp [DNATrie.extractPath] at h
  | _ + 1, .leaf, _, h => by simp [DNATrie.extractPath] at h
  | d + 1, .branch cA cC cG cT, bs, h => by
      dsimp [DNATrie.extractPath] at h
      by_cases hA : cA = .empty
      · simp only [hA, not_true_eq_false, ↓reduceIte] at h
        by_cases hC : cC = .empty
        · simp only [hC, not_true_eq_false, ↓reduceIte] at h
          by_cases hG : cG = .empty
          · simp only [hG, not_true_eq_false, ↓reduceIte] at h
            by_cases hT : cT = .empty
            · simp only [hT, not_true_eq_false, ↓reduceIte] at h
              simp at h
            · simp only [hT, not_false_eq_true, ↓reduceIte] at h
              rcases Option.map_eq_some_iff.mp h with ⟨bs', hbs', rfl⟩
              rcases DNATrie.extractPath_sound d cT bs' hbs' with ⟨hlen, hmem⟩
              exact ⟨by simp [hlen], hmem⟩
          · simp only [hG, not_false_eq_true, ↓reduceIte] at h
            rcases Option.map_eq_some_iff.mp h with ⟨bs', hbs', rfl⟩
            rcases DNATrie.extractPath_sound d cG bs' hbs' with ⟨hlen, hmem⟩
            exact ⟨by simp [hlen], hmem⟩
        · simp only [hC, not_false_eq_true, ↓reduceIte] at h
          rcases Option.map_eq_some_iff.mp h with ⟨bs', hbs', rfl⟩
          rcases DNATrie.extractPath_sound d cC bs' hbs' with ⟨hlen, hmem⟩
          exact ⟨by simp [hlen], hmem⟩
      · simp only [hA, not_false_eq_true, ↓reduceIte] at h
        rcases Option.map_eq_some_iff.mp h with ⟨bs', hbs', rfl⟩
        rcases DNATrie.extractPath_sound d cA bs' hbs' with ⟨hlen, hmem⟩
        exact ⟨by simp [hlen], hmem⟩

private def DNATrie.IsWellFormed : ℕ → DNATrie → Prop
  | 0, t => t = .empty ∨ t = .leaf
  | d + 1, t =>
      t = .empty ∨ ∃ cA cC cG cT,
        t = .branch cA cC cG cT ∧
        (cA ≠ .empty ∨ cC ≠ .empty ∨ cG ≠ .empty ∨ cT ≠ .empty) ∧
        DNATrie.IsWellFormed d cA ∧ DNATrie.IsWellFormed d cC ∧
        DNATrie.IsWellFormed d cG ∧ DNATrie.IsWellFormed d cT

private theorem DNATrie.isWellFormed_empty (d : ℕ) : DNATrie.IsWellFormed d .empty := by
  cases d <;> exact Or.inl rfl

private theorem DNATrie.isWellFormed_insert : ∀ (bs : List DNABase) (t : DNATrie),
    DNATrie.IsWellFormed bs.length t →
    DNATrie.IsWellFormed bs.length (DNATrie.insert bs t).1 ∧
      (DNATrie.insert bs t).1 ≠ .empty
  | [], _, _ => ⟨Or.inr rfl, by simp [DNATrie.insert]⟩
  | x :: xs, t, hwf => by
      have hch : ∀ (cA cC cG cT : DNATrie),
          DNATrie.IsWellFormed xs.length cA → DNATrie.IsWellFormed xs.length cC →
          DNATrie.IsWellFormed xs.length cG → DNATrie.IsWellFormed xs.length cT →
          DNATrie.IsWellFormed (xs.length + 1)
            (DNATrie.insert (x :: xs) (.branch cA cC cG cT)).1 ∧
            (DNATrie.insert (x :: xs) (.branch cA cC cG cT)).1 ≠ .empty := by
        intro cA cC cG cT hA hC hG hT
        cases x with
        | A =>
            have hr := DNATrie.isWellFormed_insert xs cA hA
            exact ⟨Or.inr ⟨_, cC, cG, cT, rfl, Or.inl hr.2, hr.1, hC, hG, hT⟩, by
              simp [DNATrie.insert]⟩
        | C =>
            have hr := DNATrie.isWellFormed_insert xs cC hC
            exact ⟨Or.inr ⟨cA, _, cG, cT, rfl, Or.inr (Or.inl hr.2), hA, hr.1, hG, hT⟩, by
              simp [DNATrie.insert]⟩
        | G =>
            have hr := DNATrie.isWellFormed_insert xs cG hG
            exact ⟨Or.inr ⟨cA, cC, _, cT, rfl, Or.inr (Or.inr (Or.inl hr.2)), hA, hC, hr.1, hT⟩,
              by simp [DNATrie.insert]⟩
        | T =>
            have hr := DNATrie.isWellFormed_insert xs cT hT
            exact ⟨Or.inr ⟨cA, cC, cG, _, rfl, Or.inr (Or.inr (Or.inr hr.2)), hA, hC, hG, hr.1⟩,
              by simp [DNATrie.insert]⟩
      rcases hwf with rfl | ⟨cA, cC, cG, cT, rfl, _, hA, hC, hG, hT⟩
      · have hemp := DNATrie.isWellFormed_empty xs.length
        simpa [DNATrie.insert] using hch .empty .empty .empty .empty hemp hemp hemp hemp
      · exact hch cA cC cG cT hA hC hG hT

private theorem DNATrie.isWellFormed_subtree : ∀ (ps : List DNABase) (d : ℕ) (t sub : DNATrie),
    DNATrie.IsWellFormed (ps.length + d) t →
    (DNATrie.subtree ps t).1 = some sub →
    DNATrie.IsWellFormed d sub ∧ sub ≠ .empty
  | [], d, t, sub, hwf, hsub => by
      cases t with
      | empty => simp [DNATrie.subtree] at hsub
      | leaf =>
          simp only [DNATrie.subtree, Option.some.injEq] at hsub
          subst hsub
          exact ⟨by simpa using hwf, by simp⟩
      | branch cA cC cG cT =>
          simp only [DNATrie.subtree, Option.some.injEq] at hsub
          subst hsub
          exact ⟨by simpa using hwf, by simp⟩
  | x :: ps, d, t, sub, hwf, hsub => by
      have hlen : (x :: ps).length + d = (ps.length + d) + 1 := by simp; omega
      rw [hlen] at hwf
      rcases hwf with rfl | ⟨cA, cC, cG, cT, rfl, _, hA, hC, hG, hT⟩
      · simp [DNATrie.subtree] at hsub
      · cases x
        · exact DNATrie.isWellFormed_subtree ps d cA sub hA hsub
        · exact DNATrie.isWellFormed_subtree ps d cC sub hC hsub
        · exact DNATrie.isWellFormed_subtree ps d cG sub hG hsub
        · exact DNATrie.isWellFormed_subtree ps d cT sub hT hsub

private theorem DNATrie.extractPath_complete : ∀ (d : ℕ) (t : DNATrie),
    DNATrie.IsWellFormed d t → t ≠ .empty →
    ∃ bs, (DNATrie.extractPath d t).1 = some bs ∧ bs.length = d ∧ DNATrie.mem bs t = true
  | 0, t, hwf, hne => by
      rcases hwf with rfl | rfl
      · exact (hne rfl).elim
      · exact ⟨[], rfl, rfl, rfl⟩
  | d + 1, t, hwf, hne => by
      rcases hwf with rfl | ⟨cA, cC, cG, cT, rfl, hsome, hA, hC, hG, hT⟩
      · exact (hne rfl).elim
      · dsimp [DNATrie.extractPath]
        by_cases h1 : cA = .empty
        · simp only [h1, not_true_eq_false, ↓reduceIte]
          by_cases h2 : cC = .empty
          · simp only [h2, not_true_eq_false, ↓reduceIte]
            by_cases h3 : cG = .empty
            · simp only [h3, not_true_eq_false, ↓reduceIte]
              have h4 : cT ≠ .empty := by
                rcases hsome with h | h | h | h
                · exact (h h1).elim
                · exact (h h2).elim
                · exact (h h3).elim
                · exact h
              simp only [h4, not_false_eq_true, ↓reduceIte]
              rcases DNATrie.extractPath_complete d cT hT h4 with ⟨bs, hbs, hlen, hmem⟩
              exact ⟨.T :: bs, by simp [hbs], by simp [hlen], hmem⟩
            · simp only [h3, not_false_eq_true, ↓reduceIte]
              rcases DNATrie.extractPath_complete d cG hG h3 with ⟨bs, hbs, hlen, hmem⟩
              exact ⟨.G :: bs, by simp [hbs], by simp [hlen], hmem⟩
          · simp only [h2, not_false_eq_true, ↓reduceIte]
            rcases DNATrie.extractPath_complete d cC hC h2 with ⟨bs, hbs, hlen, hmem⟩
            exact ⟨.C :: bs, by simp [hbs], by simp [hlen], hmem⟩
        · simp only [h1, not_false_eq_true, ↓reduceIte]
          rcases DNATrie.extractPath_complete d cA hA h1 with ⟨bs, hbs, hlen, hmem⟩
          exact ⟨.A :: bs, by simp [hbs], by simp [hlen], hmem⟩

/-- **Constructive Greedy Trie Scheme (`writeup.tex:454`)**:
Stores `trie0` (for `f⁻¹(0)`), `trie1` (for `f⁻¹(1)`), leaf pointers `leafPtr0` and `leafPtr1`
mapping each leaf `w = s_0 ⋯ s_{k-1}` to the internal node `s_{k-ℓ} ⋯ s_{k-1}` in `trie0` and
`trie1`, and the total `preprocessSteps` taken to build both tries and all leaf pointers. -/
structure GreedyTrieScheme {k ℓ : ℕ} (f : KMer k → Fin 2) (hℓ : ℓ ≤ k) where
  /-- Trie storing all `k`-mers in `f⁻¹(0)`. -/
  trie0 : DNATrie
  /-- Trie storing all `k`-mers in `f⁻¹(1)`. -/
  trie1 : DNATrie
  /-- Leaf pointer from `w = s_0 ⋯ s_{k-1}` to internal node `s_{k-ℓ} ⋯ s_{k-1}` in `trie0`. -/
  leafPtr0 : KMer k → Option DNATrie
  /-- Leaf pointer from `w = s_0 ⋯ s_{k-1}` to internal node `s_{k-ℓ} ⋯ s_{k-1}` in `trie1`. -/
  leafPtr1 : KMer k → Option DNATrie
  /-- Accumulated preprocessing steps for trie construction and leaf-pointer computation. -/
  preprocessSteps : ℕ

private theorem fin2_eq_one_of_ne_zero (x : Fin 2) (h : x ≠ 0) : x = 1 := by
  fin_cases x <;> first | contradiction | rfl

private def insertTriePairStep {k : ℕ} (f : KMer k → Fin 2)
    (acc : DNATrie × DNATrie × ℕ) (w : KMer k) : DNATrie × DNATrie × ℕ :=
  let bs := List.ofFn w
  if f w = 0 then
    let r := acc.1.insert bs
    (r.1, acc.2.1, acc.2.2 + r.2)
  else
    let r := acc.2.1.insert bs
    (acc.1, r.1, acc.2.2 + r.2)

private theorem foldl_insertTriePairStep {k : ℕ} (f : KMer k → Fin 2) :
    ∀ (L : List (KMer k)) (t0 t1 : DNATrie) (n : ℕ),
      DNATrie.IsWellFormed k t0 → DNATrie.IsWellFormed k t1 →
      let res := L.foldl (insertTriePairStep f) (t0, t1, n)
      DNATrie.IsWellFormed k res.1 ∧
      DNATrie.IsWellFormed k res.2.1 ∧
      res.2.2 = n + L.length * k ∧
      (∀ w : KMer k, res.1.mem (List.ofFn w) = true ↔
        (w ∈ L ∧ f w = 0) ∨ t0.mem (List.ofFn w) = true) ∧
      (∀ w : KMer k, res.2.1.mem (List.ofFn w) = true ↔
        (w ∈ L ∧ f w = 1) ∨ t1.mem (List.ofFn w) = true)
  | [], t0, t1, n, h0, h1 => ⟨h0, h1, by simp, by simp, by simp⟩
  | u :: us, t0, t1, n, h0, h1 => by
      dsimp only [List.foldl_cons, insertTriePairStep]
      split_ifs with hfu
      · have hwf0 : DNATrie.IsWellFormed k (t0.insert (List.ofFn u)).1 := by
          have h := (DNATrie.isWellFormed_insert (List.ofFn u) t0 (by simpa using h0)).1
          simpa using h
        have ih := foldl_insertTriePairStep f us (t0.insert (List.ofFn u)).1 t1
          (n + (t0.insert (List.ofFn u)).2) hwf0 h1
        refine ⟨ih.1, ih.2.1, ?_, ?_, ?_⟩
        · rw [ih.2.2.1, DNATrie.insert_steps, List.length_ofFn, List.length_cons]
          ring
        · intro w
          rw [ih.2.2.2.1 w, DNATrie.mem_insert_iff _ _ _ (by simp)]
          constructor
          · rintro (⟨hw, hf0⟩ | hEq | hmem)
            · exact Or.inl ⟨List.mem_cons_of_mem _ hw, hf0⟩
            · have hwu : w = u := List.ofFn_injective hEq
              exact Or.inl ⟨hwu ▸ List.mem_cons_self, hwu ▸ hfu⟩
            · exact Or.inr hmem
          · rintro (⟨hw, hf0⟩ | hmem)
            · rcases List.mem_cons.mp hw with rfl | hw'
              · exact Or.inr (Or.inl rfl)
              · exact Or.inl ⟨hw', hf0⟩
            · exact Or.inr (Or.inr hmem)
        · intro w
          rw [ih.2.2.2.2 w]
          constructor
          · rintro (⟨hw, hf1⟩ | hmem)
            · exact Or.inl ⟨List.mem_cons_of_mem _ hw, hf1⟩
            · exact Or.inr hmem
          · rintro (⟨hw, hf1⟩ | hmem)
            · rcases List.mem_cons.mp hw with rfl | hw'
              · rw [hfu] at hf1
                exact (Fin.zero_ne_one hf1).elim
              · exact Or.inl ⟨hw', hf1⟩
            · exact Or.inr hmem
      · have hfu1 : f u = 1 := fin2_eq_one_of_ne_zero (f u) hfu
        have hwf1 : DNATrie.IsWellFormed k (t1.insert (List.ofFn u)).1 := by
          have h := (DNATrie.isWellFormed_insert (List.ofFn u) t1 (by simpa using h1)).1
          simpa using h
        have ih := foldl_insertTriePairStep f us t0 (t1.insert (List.ofFn u)).1
          (n + (t1.insert (List.ofFn u)).2) h0 hwf1
        refine ⟨ih.1, ih.2.1, ?_, ?_, ?_⟩
        · rw [ih.2.2.1, DNATrie.insert_steps, List.length_ofFn, List.length_cons]
          ring
        · intro w
          rw [ih.2.2.2.1 w]
          constructor
          · rintro (⟨hw, hf0⟩ | hmem)
            · exact Or.inl ⟨List.mem_cons_of_mem _ hw, hf0⟩
            · exact Or.inr hmem
          · rintro (⟨hw, hf0⟩ | hmem)
            · rcases List.mem_cons.mp hw with rfl | hw'
              · exact (hfu hf0).elim
              · exact Or.inl ⟨hw', hf0⟩
            · exact Or.inr hmem
        · intro w
          rw [ih.2.2.2.2 w, DNATrie.mem_insert_iff _ _ _ (by simp)]
          constructor
          · rintro (⟨hw, hf1⟩ | hEq | hmem)
            · exact Or.inl ⟨List.mem_cons_of_mem _ hw, hf1⟩
            · have hwu : w = u := List.ofFn_injective hEq
              exact Or.inl ⟨hwu ▸ List.mem_cons_self, hwu ▸ hfu1⟩
            · exact Or.inr hmem
          · rintro (⟨hw, hf1⟩ | hmem)
            · rcases List.mem_cons.mp hw with rfl | hw'
              · exact Or.inr (Or.inl rfl)
              · exact Or.inl ⟨hw', hf1⟩
            · exact Or.inr (Or.inr hmem)

private def buildLeafPtrsStep {k ℓ : ℕ} (hℓ : ℓ ≤ k) (t0 t1 : DNATrie)
    (acc : (KMer k → Option DNATrie) × (KMer k → Option DNATrie) × ℕ)
    (w : KMer k) : (KMer k → Option DNATrie) × (KMer k → Option DNATrie) × ℕ :=
  let suf := List.ofFn (suffixPrefix hℓ w)
  let r0 := t0.subtree suf
  let r1 := t1.subtree suf
  (fun u => if u = w then r0.1 else acc.1 u,
   fun u => if u = w then r1.1 else acc.2.1 u,
   acc.2.2 + r0.2 + r1.2)

private theorem foldl_buildLeafPtrsStep {k ℓ : ℕ} (hℓ : ℓ ≤ k) (t0 t1 : DNATrie) :
    ∀ (L : List (KMer k)) (p0 p1 : KMer k → Option DNATrie) (n : ℕ),
      let res := L.foldl (buildLeafPtrsStep hℓ t0 t1) (p0, p1, n)
      res.2.2 ≤ n + L.length * (2 * ℓ) ∧
      (∀ u ∈ L, res.1 u = (t0.subtree (List.ofFn (suffixPrefix hℓ u))).1 ∧
        res.2.1 u = (t1.subtree (List.ofFn (suffixPrefix hℓ u))).1)
  | [], p0, p1, n => ⟨by simp, by simp⟩
  | w :: ws, p0, p1, n => by
      let suf := List.ofFn (suffixPrefix hℓ w)
      let p0' : KMer k → Option DNATrie := fun u => if u = w then (t0.subtree suf).1 else p0 u
      let p1' : KMer k → Option DNATrie := fun u => if u = w then (t1.subtree suf).1 else p1 u
      let n' := n + (t0.subtree suf).2 + (t1.subtree suf).2
      have ih := foldl_buildLeafPtrsStep hℓ t0 t1 ws p0' p1' n'
      have hnotmem : ∀ (M : List (KMer k)) (q0 q1 : KMer k → Option DNATrie) (m : ℕ) (u : KMer k),
          u ∉ M →
          (M.foldl (buildLeafPtrsStep hℓ t0 t1) (q0, q1, m)).1 u = q0 u ∧
          (M.foldl (buildLeafPtrsStep hℓ t0 t1) (q0, q1, m)).2.1 u = q1 u := by
        intro M
        induction M with
        | nil => intro q0 q1 m u _; exact ⟨rfl, rfl⟩
        | cons x xs ihM =>
            intro q0 q1 m u hu
            have hux : u ≠ x := fun h => hu (h ▸ List.mem_cons_self)
            have huxs : u ∉ xs := fun h => hu (List.mem_cons_of_mem _ h)
            have hrec := ihM
              (buildLeafPtrsStep hℓ t0 t1 (q0, q1, m) x).1
              (buildLeafPtrsStep hℓ t0 t1 (q0, q1, m) x).2.1
              (buildLeafPtrsStep hℓ t0 t1 (q0, q1, m) x).2.2 u huxs
            simpa [List.foldl_cons, buildLeafPtrsStep, hux] using hrec
      refine ⟨?_, ?_⟩
      · have hr0 : (t0.subtree suf).2 ≤ ℓ := by
          simpa [suf] using DNATrie.subtree_steps_le suf t0
        have hr1 : (t1.subtree suf).2 ≤ ℓ := by
          simpa [suf] using DNATrie.subtree_steps_le suf t1
        have hstep : (w :: ws).foldl (buildLeafPtrsStep hℓ t0 t1) (p0, p1, n) =
            ws.foldl (buildLeafPtrsStep hℓ t0 t1) (p0', p1', n') := rfl
        rw [hstep, List.length_cons]
        have hle := ih.1
        dsimp [n'] at hle
        linarith
      · intro u hu
        have hstep : (w :: ws).foldl (buildLeafPtrsStep hℓ t0 t1) (p0, p1, n) =
            ws.foldl (buildLeafPtrsStep hℓ t0 t1) (p0', p1', n') := rfl
        rw [hstep]
        by_cases huws : u ∈ ws
        · exact ih.2 u huws
        · rcases List.mem_cons.mp hu with rfl | hmem
          · have hstay := hnotmem ws p0' p1' n' u huws
            simpa [p0', p1', suf] using hstay
          · exact (huws hmem).elim

/-- **Lemma 6(3) Constructive Trie Preprocessing (`writeup.tex:442, 454`)**:
Builds `trie0` (for `f⁻¹(0)`), `trie1` (for `f⁻¹(1)`), and both leaf pointers `leafPtr0`, `leafPtr1`
for every `k`-mer in `allStrands k`, tracking all preprocessing steps in `preprocessSteps`. -/
def buildGreedyTrieScheme {k ℓ : ℕ} (f : KMer k → Fin 2) (hℓ : ℓ ≤ k) :
    GreedyTrieScheme f hℓ :=
  let tries := (allStrands k).foldl (insertTriePairStep f) (.empty, .empty, 0)
  let ptrs := (allStrands k).foldl (buildLeafPtrsStep hℓ tries.1 tries.2.1)
    (fun _ => none, fun _ => none, tries.2.2)
  ⟨tries.1, tries.2.1, ptrs.1, ptrs.2.1, ptrs.2.2⟩

/-- **Lemma 6(3) Preprocessing Complexity (`writeup.tex:442, 454`)**:
Constructing `trie0`, `trie1`, and all leaf pointers takes at most `3 * k * 4 ^ k` steps
(`O(k 4^k)`). -/
theorem buildGreedyTrieScheme_preprocessSteps_le {k ℓ : ℕ} (f : KMer k → Fin 2) (hℓ : ℓ ≤ k) :
    (buildGreedyTrieScheme f hℓ).preprocessSteps ≤ 3 * k * 4 ^ k := by
  let tries := (allStrands k).foldl (insertTriePairStep f) (.empty, .empty, 0)
  have htries := foldl_insertTriePairStep f (allStrands k) .empty .empty 0
    (DNATrie.isWellFormed_empty k) (DNATrie.isWellFormed_empty k)
  have hptrs := foldl_buildLeafPtrsStep hℓ tries.1 tries.2.1 (allStrands k)
    (fun _ => none) (fun _ => none) tries.2.2
  have hstep1 : tries.2.2 = 4 ^ k * k := by
    simpa [tries, length_allStrands] using htries.2.2.1
  have hstep2 : (buildGreedyTrieScheme f hℓ).preprocessSteps ≤ tries.2.2 + 4 ^ k * (2 * ℓ) := by
    simpa [buildGreedyTrieScheme, tries, length_allStrands] using hptrs.1
  have h2ℓ : 4 ^ k * (2 * ℓ) ≤ 4 ^ k * (2 * k) :=
    Nat.mul_le_mul_left (4 ^ k) (by omega)
  calc (buildGreedyTrieScheme f hℓ).preprocessSteps
      ≤ 4 ^ k * k + 4 ^ k * (2 * ℓ) := by rw [← hstep1]; exact hstep2
    _ ≤ 4 ^ k * k + 4 ^ k * (2 * k) := Nat.add_le_add_left h2ℓ _
    _ = 3 * k * 4 ^ k := by ring

theorem buildGreedyTrieScheme_mem_trie0 {k ℓ : ℕ} (f : KMer k → Fin 2) (hℓ : ℓ ≤ k)
    (w : KMer k) :
    (buildGreedyTrieScheme f hℓ).trie0.mem (List.ofFn w) = true ↔ f w = 0 := by
  have htries := foldl_insertTriePairStep f (allStrands k) .empty .empty 0
    (DNATrie.isWellFormed_empty k) (DNATrie.isWellFormed_empty k)
  simpa [buildGreedyTrieScheme, mem_allStrands, DNATrie.mem_empty] using htries.2.2.2.1 w

theorem buildGreedyTrieScheme_mem_trie1 {k ℓ : ℕ} (f : KMer k → Fin 2) (hℓ : ℓ ≤ k)
    (w : KMer k) :
    (buildGreedyTrieScheme f hℓ).trie1.mem (List.ofFn w) = true ↔ f w = 1 := by
  have htries := foldl_insertTriePairStep f (allStrands k) .empty .empty 0
    (DNATrie.isWellFormed_empty k) (DNATrie.isWellFormed_empty k)
  simpa [buildGreedyTrieScheme, mem_allStrands, DNATrie.mem_empty] using htries.2.2.2.2 w

theorem buildGreedyTrieScheme_leafPtr0 {k ℓ : ℕ} (f : KMer k → Fin 2) (hℓ : ℓ ≤ k)
    (w : KMer k) :
    (buildGreedyTrieScheme f hℓ).leafPtr0 w =
      ((buildGreedyTrieScheme f hℓ).trie0.subtree (List.ofFn (suffixPrefix hℓ w))).1 := by
  let tries := (allStrands k).foldl (insertTriePairStep f) (.empty, .empty, 0)
  have hptrs := foldl_buildLeafPtrsStep hℓ tries.1 tries.2.1 (allStrands k)
    (fun _ => none) (fun _ => none) tries.2.2
  exact (hptrs.2 w (mem_allStrands w)).1

theorem buildGreedyTrieScheme_leafPtr1 {k ℓ : ℕ} (f : KMer k → Fin 2) (hℓ : ℓ ≤ k)
    (w : KMer k) :
    (buildGreedyTrieScheme f hℓ).leafPtr1 w =
      ((buildGreedyTrieScheme f hℓ).trie1.subtree (List.ofFn (suffixPrefix hℓ w))).1 := by
  let tries := (allStrands k).foldl (insertTriePairStep f) (.empty, .empty, 0)
  have hptrs := foldl_buildLeafPtrsStep hℓ tries.1 tries.2.1 (allStrands k)
    (fun _ => none) (fun _ => none) tries.2.2
  exact (hptrs.2 w (mem_allStrands w)).2

private def listToKMer (d : ℕ) (bs : List DNABase) : KMer d :=
  fun i => bs.getD i.1 .A

private theorem list_ofFn_listToKMer {d : ℕ} {bs : List DNABase} (h : bs.length = d) :
    List.ofFn (listToKMer d bs) = bs := by
  refine List.ext_getElem (by simp [h]) fun i hi _ => ?_
  simp only [List.getElem_ofFn, listToKMer, List.getD_eq_getElem?_getD]
  rw [List.getElem?_eq_getElem (by omega), Option.getD_some]

private theorem list_ofFn_concatPrefixSuffix {k ℓ : ℕ} (hℓ : ℓ ≤ k)
    (p : KMer ℓ) (s : KMer (k - ℓ)) :
    List.ofFn (concatPrefixSuffix hℓ p s) = List.ofFn p ++ List.ofFn s := by
  refine List.ext_getElem (by simp; omega) fun i hi _ => ?_
  simp only [List.getElem_ofFn, concatPrefixSuffix_apply]
  by_cases hlt : i < ℓ
  · simp only [hlt, ↓reduceDIte]
    rw [List.getElem_append_left (by simp [hlt]), List.getElem_ofFn]
  · simp only [hlt, ↓reduceDIte]
    rw [List.getElem_append_right (by simp; omega)]
    simp only [List.length_ofFn, List.getElem_ofFn]

private def greedyEncodeAux {k ℓ : ℕ} {f : KMer k → Fin 2} {hℓ : ℓ ≤ k}
    (scheme : GreedyTrieScheme f hℓ) :
    {M : ℕ} → (Fin (M + 1) → Fin 2) → Strand (k + M * (k - ℓ)) × KMer k × ℕ
  | 0, msg =>
      let t := if msg 0 = 0 then scheme.trie0 else scheme.trie1
      let r := t.extractPath k
      let w : KMer k := match r.1 with
        | some bs => listToKMer k bs
        | none => fun _ => .A
      (fun idx => w ⟨idx.1, by omega⟩, w, r.2)
  | M + 1, msg =>
      let prev := greedyEncodeAux scheme (fun r : Fin (M + 1) => msg ⟨r.1, by omega⟩)
      let prevStrand := prev.1
      let curLeaf := prev.2.1
      let prevSteps := prev.2.2
      let nextBit := msg ⟨M + 1, by omega⟩
      let ptr := if nextBit = 0 then scheme.leafPtr0 curLeaf else scheme.leafPtr1 curLeaf
      let r := match ptr with
        | some sub => sub.extractPath (k - ℓ)
        | none => (none, 0)
      let suf : KMer (k - ℓ) := match r.1 with
        | some bs => listToKMer (k - ℓ) bs
        | none => fun _ => .A
      let newLeaf : KMer k := concatPrefixSuffix hℓ (suffixPrefix hℓ curLeaf) suf
      let newStrand : Strand (k + (M + 1) * (k - ℓ)) := fun idx =>
        if hlt : idx.1 < k + M * (k - ℓ) then
          prevStrand ⟨idx.1, hlt⟩
        else
          suf ⟨idx.1 - (k + M * (k - ℓ)), by
            have hmul : (M + 1) * (k - ℓ) = M * (k - ℓ) + (k - ℓ) := Nat.succ_mul M (k - ℓ)
            omega⟩
      (newStrand, newLeaf, prevSteps + 1 + r.2)

/-- **Computable Step-Counted Greedy Encoder (`writeup.tex:433, 454`)**:
Builds `scheme := buildGreedyTrieScheme f hℓ`, walks `k` steps in `trie0`/`trie1` for the first
bit, and for each subsequent bit follows the precomputed leaf pointer `leafPtr0`/`leafPtr1` and
extracts a length-`(k - ℓ)` suffix in at most `k - ℓ + 1` steps. -/
def greedyEncodeWithSteps {k ℓ : ℕ} (f : KMer k → Fin 2) (hℓ : ℓ ≤ k)
    {M : ℕ} (msg : Fin (M + 1) → Fin 2) : Strand (k + M * (k - ℓ)) × ℕ :=
  let res := greedyEncodeAux (buildGreedyTrieScheme f hℓ) msg
  (res.1, res.2.2)

/-- **Computable Greedy Encoder (`writeup.tex:433, 454`)**:
Encodes an `(M + 1)`-bit message `msg` into a DNA strand of length `k + M * (k - ℓ)` using the
constructive trie with leaf pointers `buildGreedyTrieScheme f hℓ`. -/
def greedyEncode {k ℓ : ℕ} (f : KMer k → Fin 2) (hℓ : ℓ ≤ k)
    {M : ℕ} (msg : Fin (M + 1) → Fin 2) : Strand (k + M * (k - ℓ)) :=
  (greedyEncodeWithSteps f hℓ msg).1

private theorem greedyEncodeAux_steps_le {k ℓ : ℕ} {f : KMer k → Fin 2} {hℓ : ℓ ≤ k}
    (scheme : GreedyTrieScheme f hℓ) :
    ∀ {M : ℕ} (msg : Fin (M + 1) → Fin 2),
      (greedyEncodeAux scheme msg).2.2 ≤ k + M * (k - ℓ) + M
  | 0, msg => by
      dsimp [greedyEncodeAux]
      simpa using DNATrie.extractPath_steps_le k (if msg 0 = 0 then scheme.trie0 else scheme.trie1)
  | M + 1, msg => by
      dsimp [greedyEncodeAux]
      have ih := greedyEncodeAux_steps_le scheme (fun r : Fin (M + 1) => msg ⟨r.1, by omega⟩)
      set ptr := if msg ⟨M + 1, by omega⟩ = 0 then
          scheme.leafPtr0 (greedyEncodeAux scheme (fun r : Fin (M + 1) => msg ⟨r.1, by omega⟩)).2.1
        else
          scheme.leafPtr1 (greedyEncodeAux scheme (fun r : Fin (M + 1) => msg ⟨r.1, by omega⟩)).2.1
      have hptr_le : (match ptr with | some sub => sub.extractPath (k - ℓ) | none => (none, 0)).2 ≤
          k - ℓ := by
        cases ptr with
        | none => exact Nat.zero_le _
        | some sub => exact DNATrie.extractPath_steps_le (k - ℓ) sub
      have hmul : (M + 1) * (k - ℓ) = M * (k - ℓ) + (k - ℓ) := Nat.succ_mul M (k - ℓ)
      omega

/-- **Lemma 6(3) Linear Encoding Steps (`writeup.tex:442, 454`)**:
`greedyEncodeWithSteps` takes at most `k + M * (k - ℓ) + M` steps. -/
theorem greedyEncodeWithSteps_steps_le {k ℓ M : ℕ} (f : KMer k → Fin 2) (hℓ : ℓ ≤ k)
    (msg : Fin (M + 1) → Fin 2) :
    (greedyEncodeWithSteps f hℓ msg).2 ≤ k + M * (k - ℓ) + M :=
  greedyEncodeAux_steps_le (buildGreedyTrieScheme f hℓ) msg

/-- For `ℓ < k`, `greedyEncodeWithSteps` takes at most `2 * (k + M * (k - ℓ))` steps
(strictly linear in the encoded DNA strand length `k + M * (k - ℓ)`). -/
theorem greedyEncodeWithSteps_steps_linear {k ℓ M : ℕ} (f : KMer k → Fin 2) (hℓk : ℓ < k)
    (msg : Fin (M + 1) → Fin 2) :
    (greedyEncodeWithSteps f hℓk.le msg).2 ≤ 2 * (k + M * (k - ℓ)) := by
  have h1 := greedyEncodeWithSteps_steps_le f hℓk.le msg
  have hM : M ≤ M * (k - ℓ) := Nat.le_mul_of_pos_right M (by omega)
  omega

private theorem greedyEncodeAux_invariant {k ℓ : ℕ} {f : KMer k → Fin 2} {hℓ : ℓ ≤ k}
    (hf : IsGreedyCompatible f ℓ hℓ) :
    ∀ {M : ℕ} (msg : Fin (M + 1) → Fin 2),
      let res := greedyEncodeAux (buildGreedyTrieScheme f hℓ) msg
      (∀ j : Fin k, res.1 ⟨M * (k - ℓ) + j.1, by omega⟩ = res.2.1 j) ∧
      (∀ r : Fin (M + 1),
        f (fun j : Fin k => res.1 ⟨r.1 * (k - ℓ) + j.1, by
          have hr : r.1 * (k - ℓ) ≤ M * (k - ℓ) :=
            Nat.mul_le_mul_right (k - ℓ) (Nat.le_of_lt_succ r.2)
          omega⟩) = msg r)
  | 0, msg => by
      let scheme := buildGreedyTrieScheme f hℓ
      have htries := foldl_insertTriePairStep f (allStrands k) .empty .empty 0
        (DNATrie.isWellFormed_empty k) (DNATrie.isWellFormed_empty k)
      have hwf0 : DNATrie.IsWellFormed k scheme.trie0 := htries.1
      have hwf1 : DNATrie.IsWellFormed k scheme.trie1 := htries.2.1
      let t := if msg 0 = 0 then scheme.trie0 else scheme.trie1
      have hwft : DNATrie.IsWellFormed k t := by
        dsimp [t]; split_ifs <;> assumption
      have ht_ne : t ≠ .empty := by
        rcases (isGreedyCompatible_iff f ℓ hℓ).mp hf (fun _ => .A) (msg 0) with ⟨w₀, _, hw₀⟩
        intro hemp
        have hmem : t.mem (List.ofFn w₀) = true := by
          dsimp [t]
          split_ifs with h0
          · rw [buildGreedyTrieScheme_mem_trie0, hw₀, h0]
          · rw [buildGreedyTrieScheme_mem_trie1, hw₀, fin2_eq_one_of_ne_zero (msg 0) h0]
        rw [hemp, DNATrie.mem_empty] at hmem
        cases hmem
      rcases DNATrie.extractPath_complete k t hwft ht_ne with ⟨bs, hbs, hlen, hmem⟩
      have hw_eq : (greedyEncodeAux scheme msg).2.1 = listToKMer k bs := by
        dsimp [greedyEncodeAux]
        change (match (t.extractPath k).1 with | some b => listToKMer k b | none => fun _ => .A) =
          listToKMer k bs
        rw [hbs]
      have hfw : f (listToKMer k bs) = msg 0 := by
        have hmem' : t.mem (List.ofFn (listToKMer k bs)) = true := by
          rw [list_ofFn_listToKMer hlen]
          exact hmem
        dsimp [t] at hmem'
        split_ifs at hmem' with h0
        · rw [buildGreedyTrieScheme_mem_trie0] at hmem'
          rw [hmem', h0]
        · rw [buildGreedyTrieScheme_mem_trie1] at hmem'
          rw [hmem', fin2_eq_one_of_ne_zero (msg 0) h0]
      refine ⟨fun j => by simp [greedyEncodeAux], fun r => ?_⟩
      have hr0 : r = 0 := Fin.ext (by omega)
      subst hr0
      have hwin : (fun j : Fin k => (greedyEncodeAux scheme msg).1 ⟨0 * (k - ℓ) + j.1, by omega⟩) =
          listToKMer k bs := by
        funext j
        simpa [greedyEncodeAux] using congrFun hw_eq j
      change f (fun j : Fin k => (greedyEncodeAux scheme msg).1 ⟨0 * (k - ℓ) + j.1, by omega⟩) =
        msg 0
      rw [hwin, hfw]
  | M + 1, msg => by
      let scheme := buildGreedyTrieScheme f hℓ
      let msgPrev : Fin (M + 1) → Fin 2 := fun i => msg ⟨i.1, by omega⟩
      have ih := greedyEncodeAux_invariant hf msgPrev
      let prev := greedyEncodeAux scheme msgPrev
      let curLeaf := prev.2.1
      let nextBit := msg ⟨M + 1, by omega⟩
      let p := suffixPrefix hℓ curLeaf
      let t := if nextBit = 0 then scheme.trie0 else scheme.trie1
      have htries := foldl_insertTriePairStep f (allStrands k) .empty .empty 0
        (DNATrie.isWellFormed_empty k) (DNATrie.isWellFormed_empty k)
      have hwft : DNATrie.IsWellFormed k t := by
        dsimp [t]; split_ifs
        · exact htries.1
        · exact htries.2.1
      have hptr_eq : (if nextBit = 0 then scheme.leafPtr0 curLeaf else scheme.leafPtr1 curLeaf) =
          (t.subtree (List.ofFn p)).1 := by
        dsimp [t, p]
        split_ifs
        · exact buildGreedyTrieScheme_leafPtr0 f hℓ curLeaf
        · exact buildGreedyTrieScheme_leafPtr1 f hℓ curLeaf
      rcases (isGreedyCompatible_iff f ℓ hℓ).mp hf p nextBit with ⟨w₀, hw₀p, hw₀f⟩
      let s₀ : KMer (k - ℓ) := prefixCylinderEquiv hℓ p ⟨w₀, hw₀p⟩
      have hw₀_eq : concatPrefixSuffix hℓ p s₀ = w₀ := by
        rw [← prefixCylinderEquiv_symm_val hℓ p s₀]
        exact congrArg Subtype.val ((prefixCylinderEquiv hℓ p).left_inv ⟨w₀, hw₀p⟩)
      have ht_mem₀ : t.mem (List.ofFn p ++ List.ofFn s₀) = true := by
        rw [← list_ofFn_concatPrefixSuffix hℓ p s₀, hw₀_eq]
        dsimp [t]
        split_ifs with h0
        · rw [buildGreedyTrieScheme_mem_trie0, hw₀f, h0]
        · rw [buildGreedyTrieScheme_mem_trie1, hw₀f, fin2_eq_one_of_ne_zero nextBit h0]
      rcases (DNATrie.mem_append_iff_subtree (List.ofFn p) (List.ofFn s₀) t).mp ht_mem₀ with
        ⟨sub, hsub, _⟩
      have hwf_sub : DNATrie.IsWellFormed (k - ℓ) sub ∧ sub ≠ .empty := by
        apply DNATrie.isWellFormed_subtree (List.ofFn p) (k - ℓ) t sub _ hsub
        have hlen_sum : (List.ofFn p).length + (k - ℓ) = k := by simp; omega
        rw [hlen_sum]
        exact hwft
      rcases DNATrie.extractPath_complete (k - ℓ) sub hwf_sub.1 hwf_sub.2 with
        ⟨bs, hbs, hlen_bs, hmem_bs⟩
      let suf : KMer (k - ℓ) := listToKMer (k - ℓ) bs
      let newLeaf : KMer k := concatPrefixSuffix hℓ p suf
      have hnewLeaf_eq : (greedyEncodeAux scheme msg).2.1 = newLeaf := by
        dsimp [greedyEncodeAux]
        change concatPrefixSuffix hℓ p
          (match (match (if nextBit = 0 then scheme.leafPtr0 curLeaf else scheme.leafPtr1 curLeaf)
            with | some sub => sub.extractPath (k - ℓ) | none => (none, 0)).1 with
            | some b => listToKMer (k - ℓ) b | none => fun _ => .A) = newLeaf
        rw [hptr_eq, hsub, hbs]
      have hf_newLeaf : f newLeaf = nextBit := by
        have hmem_new : t.mem (List.ofFn newLeaf) = true := by
          rw [list_ofFn_concatPrefixSuffix hℓ p suf, list_ofFn_listToKMer hlen_bs]
          exact (DNATrie.mem_append_iff_subtree (List.ofFn p) bs t).mpr ⟨sub, hsub, hmem_bs⟩
        dsimp [t] at hmem_new
        split_ifs at hmem_new with h0
        · rw [buildGreedyTrieScheme_mem_trie0] at hmem_new
          rw [hmem_new, h0]
        · rw [buildGreedyTrieScheme_mem_trie1] at hmem_new
          rw [hmem_new, fin2_eq_one_of_ne_zero nextBit h0]
      have hmul : (M + 1) * (k - ℓ) = M * (k - ℓ) + (k - ℓ) := Nat.succ_mul M (k - ℓ)
      have hlast : ∀ j : Fin k,
          (greedyEncodeAux scheme msg).1 ⟨(M + 1) * (k - ℓ) + j.1, by omega⟩ =
            (greedyEncodeAux scheme msg).2.1 j := by
        intro j
        rw [hnewLeaf_eq]
        by_cases hj : j.1 < ℓ
        · have hlt : (M + 1) * (k - ℓ) + j.1 < k + M * (k - ℓ) := by omega
          simp only [greedyEncodeAux, hlt, ↓reduceDIte]
          have hidx : (⟨(M + 1) * (k - ℓ) + j.1, hlt⟩ : Fin (k + M * (k - ℓ))) =
              ⟨M * (k - ℓ) + (k - ℓ + j.1), by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hidx, ih.1 ⟨k - ℓ + j.1, by omega⟩]
          simp [newLeaf, concatPrefixSuffix_apply, hj, p, suffixPrefix_apply, curLeaf, prev, scheme]
        · have hnotlt : ¬ ((M + 1) * (k - ℓ) + j.1 < k + M * (k - ℓ)) := by omega
          dsimp [greedyEncodeAux]
          simp only [hnotlt, ↓reduceDIte]
          change (match (match (if nextBit = 0 then scheme.leafPtr0 curLeaf
            else scheme.leafPtr1 curLeaf) with
            | some sub => sub.extractPath (k - ℓ) | none => (none, 0)).1 with
            | some b => listToKMer (k - ℓ) b | none => fun _ => .A)
            ⟨(M + 1) * (k - ℓ) + j.1 - (k + M * (k - ℓ)), by omega⟩ = newLeaf j
          rw [hptr_eq, hsub, hbs]
          simp only [newLeaf, concatPrefixSuffix_apply, hj, ↓reduceDIte, suf]
          congr 1
          ext
          dsimp
          omega
      refine ⟨hlast, fun r => ?_⟩
      by_cases hr : r.1 < M + 1
      · have hwin : (fun j : Fin k => (greedyEncodeAux scheme msg).1 ⟨r.1 * (k - ℓ) + j.1, by
            have hle : r.1 * (k - ℓ) ≤ (M + 1) * (k - ℓ) :=
              Nat.mul_le_mul_right (k - ℓ) (Nat.le_of_lt_succ r.2)
            omega⟩) =
            (fun j : Fin k => prev.1 ⟨r.1 * (k - ℓ) + j.1, by
              have hle : r.1 * (k - ℓ) ≤ M * (k - ℓ) :=
                Nat.mul_le_mul_right (k - ℓ) (Nat.le_of_lt_succ hr)
              omega⟩) := by
          funext j
          have hlt : r.1 * (k - ℓ) + j.1 < k + M * (k - ℓ) := by
            have hle : r.1 * (k - ℓ) ≤ M * (k - ℓ) :=
              Nat.mul_le_mul_right (k - ℓ) (Nat.le_of_lt_succ hr)
            omega
          simp only [greedyEncodeAux, hlt, ↓reduceDIte, prev, msgPrev]
        rw [hwin]
        exact ih.2 ⟨r.1, hr⟩
      · have hr_eq : r.1 = M + 1 := by omega
        have hwin : (fun j : Fin k => (greedyEncodeAux scheme msg).1 ⟨r.1 * (k - ℓ) + j.1, by
            have hle : r.1 * (k - ℓ) ≤ (M + 1) * (k - ℓ) :=
              Nat.mul_le_mul_right (k - ℓ) (Nat.le_of_lt_succ r.2)
            omega⟩) = newLeaf := by
          funext j
          have hidx : (⟨r.1 * (k - ℓ) + j.1, by
              have hle : r.1 * (k - ℓ) ≤ (M + 1) * (k - ℓ) :=
                Nat.mul_le_mul_right (k - ℓ) (Nat.le_of_lt_succ r.2)
              omega⟩ : Fin (k + (M + 1) * (k - ℓ))) =
              ⟨(M + 1) * (k - ℓ) + j.1, by omega⟩ := Fin.ext (by dsimp; rw [hr_eq])
          rw [hidx, hlast j, hnewLeaf_eq]
        rw [hwin, hf_newLeaf]
        exact congrArg msg (Fin.ext hr_eq.symm)

private def greedyDecodeLoop {k ℓ M : ℕ} (c : Readout 2 (k + M * (k - ℓ) - k + 1)) :
    (m : ℕ) → m ≤ M + 1 → (Fin m → Fin 2) × ℕ
  | 0, _ => (fun r => Fin.elim0 r, 0)
  | m + 1, hm =>
      let prev := greedyDecodeLoop c m (by omega)
      let bit := c ⟨m * (k - ℓ), by
        have hr : m * (k - ℓ) ≤ M * (k - ℓ) := Nat.mul_le_mul_right (k - ℓ) (by omega)
        omega⟩
      let out : Fin (m + 1) → Fin 2 := fun r =>
        if hlt : r.1 < m then prev.1 ⟨r.1, hlt⟩ else bit
      (out, prev.2 + 1)

private theorem greedyDecodeLoop_steps {k ℓ M : ℕ} (c : Readout 2 (k + M * (k - ℓ) - k + 1)) :
    ∀ (m : ℕ) (hm : m ≤ M + 1), (greedyDecodeLoop c m hm).2 = m
  | 0, _ => rfl
  | m + 1, hm => by simp [greedyDecodeLoop, greedyDecodeLoop_steps c m (by omega)]

private theorem greedyDecodeLoop_apply {k ℓ M : ℕ} (c : Readout 2 (k + M * (k - ℓ) - k + 1)) :
    ∀ (m : ℕ) (hm : m ≤ M + 1) (r : Fin m),
      (greedyDecodeLoop c m hm).1 r = c ⟨r.1 * (k - ℓ), by
        have hr : r.1 * (k - ℓ) ≤ M * (k - ℓ) :=
          Nat.mul_le_mul_right (k - ℓ) (by omega)
        omega⟩
  | 0, _, r => Fin.elim0 r
  | m + 1, hm, r => by
      by_cases hlt : r.1 < m
      · simp only [greedyDecodeLoop, hlt, ↓reduceDIte]
        exact greedyDecodeLoop_apply c m (by omega) ⟨r.1, hlt⟩
      · have hr_eq : r.1 = m := by omega
        simp only [greedyDecodeLoop, hlt, ↓reduceDIte]
        congr 1
        exact Fin.ext (by dsimp; rw [hr_eq])

/-- **Computable Step-Counted Greedy Decoder (`writeup.tex:433, 454`)**:
Extracts every `(k - ℓ)`-th current reading from a length-`(k + M * (k - ℓ) - k + 1)` readout,
accumulating `M + 1` extraction steps. -/
def greedyDecodeWithSteps {k ℓ M : ℕ} (c : Readout 2 (k + M * (k - ℓ) - k + 1)) :
    (Fin (M + 1) → Fin 2) × ℕ :=
  greedyDecodeLoop c (M + 1) le_rfl

/-- **Computable Greedy Decoder (`writeup.tex:433, 454`)**:
Decodes a greedy-encoded current readout by extracting every `(k - ℓ)`-th reading. -/
def greedyDecode {k ℓ M : ℕ} (c : Readout 2 (k + M * (k - ℓ) - k + 1)) :
    Fin (M + 1) → Fin 2 :=
  (greedyDecodeWithSteps c).1

@[simp]
theorem greedyDecodeWithSteps_steps {k ℓ M : ℕ} (c : Readout 2 (k + M * (k - ℓ) - k + 1)) :
    (greedyDecodeWithSteps c).2 = M + 1 :=
  greedyDecodeLoop_steps c (M + 1) le_rfl

/-- For `ℓ < k`, `greedyDecodeWithSteps` performs `M + 1 ≤ k + M * (k - ℓ)` steps (linear in the
DNA strand length). -/
theorem greedyDecodeWithSteps_steps_linear {k ℓ M : ℕ} (hℓk : ℓ < k)
    (c : Readout 2 (k + M * (k - ℓ) - k + 1)) :
    (greedyDecodeWithSteps c).2 ≤ k + M * (k - ℓ) := by
  rw [greedyDecodeWithSteps_steps]
  have hM : M ≤ M * (k - ℓ) := Nat.le_mul_of_pos_right M (by omega)
  omega

/-- **Exact Round-Trip Greedy Recovery (`writeup.tex:433, 454`)**:
Under `hf : IsGreedyCompatible f ℓ hℓ`, computable encoding with `greedyEncodeWithSteps` and
passing through `feval f` is inverted exactly by `greedyDecodeWithSteps`. -/
theorem greedyDecodeWithSteps_feval_greedyEncodeWithSteps {k ℓ M : ℕ} {f : KMer k → Fin 2}
    {hℓ : ℓ ≤ k} (hf : IsGreedyCompatible f ℓ hℓ) (msg : Fin (M + 1) → Fin 2)
    (hlen : k ≤ k + M * (k - ℓ) := Nat.le_add_right k (M * (k - ℓ))) :
    (greedyDecodeWithSteps (feval f hlen (greedyEncodeWithSteps f hℓ msg).1)).1 = msg := by
  funext r
  rw [greedyDecodeWithSteps, greedyDecodeLoop_apply]
  simp only [feval_apply, greedyEncodeWithSteps]
  have hsw : slidingWindow hlen (greedyEncodeAux (buildGreedyTrieScheme f hℓ) msg).1
      ⟨r.1 * (k - ℓ), by
        have hr : r.1 * (k - ℓ) ≤ M * (k - ℓ) :=
          Nat.mul_le_mul_right (k - ℓ) (by omega)
        omega⟩ =
      fun j : Fin k => (greedyEncodeAux (buildGreedyTrieScheme f hℓ) msg).1
        ⟨r.1 * (k - ℓ) + j.1, by
          have hr : r.1 * (k - ℓ) ≤ M * (k - ℓ) :=
            Nat.mul_le_mul_right (k - ℓ) (Nat.le_of_lt_succ r.2)
          omega⟩ := by
    funext j
    exact slidingWindow_apply hlen _ _ j
  rw [hsw]
  exact (greedyEncodeAux_invariant hf msg).2 r

theorem greedyDecode_feval_greedyEncode {k ℓ M : ℕ} {f : KMer k → Fin 2} {hℓ : ℓ ≤ k}
    (hf : IsGreedyCompatible f ℓ hℓ) (msg : Fin (M + 1) → Fin 2)
    (hlen : k ≤ k + M * (k - ℓ) := Nat.le_add_right k (M * (k - ℓ))) :
    greedyDecode (feval f hlen (greedyEncode f hℓ msg)) = msg :=
  greedyDecodeWithSteps_feval_greedyEncodeWithSteps hf msg hlen

/-- The greedy encoding map `msg ↦ feval f hlen (greedyEncode f hℓ msg)` is injective on
`Fin (M + 1) → Fin 2`. -/
theorem injective_feval_greedyEncode {k ℓ M : ℕ} {f : KMer k → Fin 2} {hℓ : ℓ ≤ k}
    (hf : IsGreedyCompatible f ℓ hℓ)
    (hlen : k ≤ k + M * (k - ℓ) := Nat.le_add_right k (M * (k - ℓ))) :
    Function.Injective (fun msg : Fin (M + 1) → Fin 2 =>
      feval f hlen (greedyEncode f hℓ msg)) :=
  Function.LeftInverse.injective (fun msg => greedyDecode_feval_greedyEncode hf msg hlen)

/-- **Lemma 6(3) Combined Specification (`writeup.tex:442, 454`)**:
For any greedy-compatible mapping `f : KMer k → Fin 2` with `ℓ < k`, the constructive trie scheme
`buildGreedyTrieScheme f hℓk.le` achieves:
1. Preprocessing steps `≤ 3 * k * 4 ^ k` (`O(k 4^k)`),
2. Exact computable round-trip recovery for every `(M + 1)`-bit message `msg`,
3. Linear encoding steps `≤ 2 * (k + M * (k - ℓ))` and linear decoding steps
   `= M + 1 ≤ k + M * (k - ℓ)` in the DNA strand length `k + M * (k - ℓ)`. -/
theorem greedy_trie_scheme_spec {k ℓ : ℕ} {f : KMer k → Fin 2} (hℓk : ℓ < k)
    (hf : IsGreedyCompatible f ℓ hℓk.le) :
    (buildGreedyTrieScheme f hℓk.le).preprocessSteps ≤ 3 * k * 4 ^ k ∧
    ∀ (M : ℕ) (msg : Fin (M + 1) → Fin 2),
      let hlen : k ≤ k + M * (k - ℓ) := Nat.le_add_right k (M * (k - ℓ))
      let enc := greedyEncodeWithSteps f hℓk.le msg
      let dec := greedyDecodeWithSteps (feval f hlen enc.1)
      dec.1 = msg ∧
      enc.2 ≤ 2 * (k + M * (k - ℓ)) ∧
      dec.2 ≤ k + M * (k - ℓ) := by
  refine ⟨buildGreedyTrieScheme_preprocessSteps_le f hℓk.le, fun M msg => ?_⟩
  exact ⟨greedyDecodeWithSteps_feval_greedyEncodeWithSteps hf msg _,
    greedyEncodeWithSteps_steps_linear f hℓk msg,
    greedyDecodeWithSteps_steps_linear hℓk _⟩

/-!
## Worked Example (`writeup.tex:457`)
-/

/-- For `k = 6` and `ℓ = 4`, the greedy coding rate is `1 / (6 - 4) = 1 / 2` (compared to the
trivial non-overlapping rate `1 / 6`, `writeup.tex:457`). -/
theorem worked_example_greedy_rate :
    (1 : ℝ) / ((6 - 4 : ℕ) : ℝ) = (1 / 2 : ℝ) := by
  norm_num

/-- For `k = 6` and `ℓ = 4`, the Lemma 6 probability bound evaluates to
`1 - 4^4 · 2 · (1 / 2)^{4^{6 - 4}} = 1 - 1 / 128` (`writeup.tex:457`). -/
theorem worked_example_greedy_prob :
    1 - (4 : ℝ) ^ (4 : ℕ) * 2 * (1 / 2 : ℝ) ^ (4 ^ (6 - 4)) = 1 - (1 / 128 : ℝ) := by
  norm_num

/-- Specializing Lemma 6 (`greedyCompatible_probability_ge`) to `k = 6, ℓ = 4` confirms that at
least a `1 - 1 / 128` fraction of all mappings `f : KMer 6 → Fin 2` admit the rate-`1 / 2` greedy
coding scheme (`writeup.tex:457`). -/
theorem worked_example_greedy_bound :
    1 - (1 / 128 : ℝ) ≤
      ((Finset.univ.filter (fun f : KMer 6 → Fin 2 =>
        IsGreedyCompatible f 4 (by decide))).card : ℝ) /
        (Fintype.card (KMer 6 → Fin 2) : ℝ) := by
  rw [← worked_example_greedy_prob]
  exact greedyCompatible_probability_ge (k := 6) (ℓ := 4) (by decide)

/-- Specializing the balanced Lemma 6 bound (`greedyCompatible_probability_balanced_ge`) to
`k = 6, ℓ = 4` confirms that at least a `1 - 1 / 128` fraction of balanced mappings
`f : KMer 6 → Fin 2` admit the rate-`1 / 2` greedy coding scheme (`writeup.tex:448, 457`). -/
theorem worked_example_greedy_bound_balanced :
    1 - (1 / 128 : ℝ) ≤
      (((balancedBinaryMaps 6).filter (fun f =>
        IsGreedyCompatible f 4 (by decide))).card : ℝ) /
        ((balancedBinaryMaps 6).card : ℝ) := by
  rw [← worked_example_greedy_prob]
  exact greedyCompatible_probability_balanced_ge (k := 6) (ℓ := 4) (by decide) (by decide)

end Papers.arxiv_2102_01839

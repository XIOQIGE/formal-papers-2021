module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ismaël Jecker, "A Ramsey Theorem for Finite
   Monoids", arXiv:2101.05895, https://arxiv.org/abs/2101.05895. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling
public import Papers.arxiv_2101_05895.GeneralBound
public import Papers.arxiv_2101_05895.GreenRelations

import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Ramsey.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Basic

/-!
# Known Upper Bounds for the Ramsey Function (Appendix A)

Formalization of Appendix A (`subsec:comparison`, `main.tex:2921–3075`) of Ismaël Jecker's
*A Ramsey Theorem for Finite Monoids* (`arXiv:2101.05895`):

- **Multicolor Ramsey's Theorem & Equation (`eq:RamNum`)** (`main.tex:2927–2961`):
  builds multicolor Ramsey numbers `multicolorRamseyNumber c k` from the 2-color Ramsey theorem in
  `CslibFrontier.Foundations.Combinatorics.SimpleGraph.Ramsey.Basic`, and proves
  `R_M(k) ≤ N_{|M|}(k + 1) - 1` for all `k ≥ 2`.
- **Ramsey Factorisation Trees, Simon's Factorisation Forest Theorem & Equation (`eq:FacFor`)**
  (`main.tex:2989–3034`): defines `FactorizationTree` and `FactorizationTree.IsRamsey`, proves
  unconditionally (under standard Lean axioms) that every finite monoid admits a uniform height
  bound `factorizationForestHeight M` (`F(M)`), and proves `R_M(k) ≤ (k + 1)^{F(M)} + 1` for all
  `k ∈ ℕ`.
-/

public section

namespace Papers.arxiv_2101_05895

section MulticolorRamsey

/-- Every `c`-edge-coloring of the complete graph on `Fin N` contains a monochromatic clique of
size `k`. -/
def HasMonoClique (c k N : ℕ) : Prop :=
  ∀ col : SimpleGraph.TopEdgeLabeling (Fin N) (Fin c),
    ∃ a : Fin c, ∃ s : Finset (Fin N), (col.labelGraph a).IsNClique k s

/-- Multicolor Ramsey's Theorem (`main.tex:2935`): for every `c ≥ 1` and `k ∈ ℕ`, there exists
`N ∈ ℕ` such that every `c`-edge-coloring of `K_N` has a monochromatic `k`-clique. -/
theorem exists_hasMonoClique : ∀ (c : ℕ), 1 ≤ c → ∀ k : ℕ, ∃ N : ℕ, HasMonoClique c k N
  | 0, hc, _ => by omega
  | 1, _, k => by
    refine ⟨k, fun col ↦ ⟨0, Finset.univ, ?_, by simp⟩⟩
    intro x _ y _ hxy
    rw [SimpleGraph.TopEdgeLabeling.labelGraph_adj]
    exact ⟨hxy, Subsingleton.elim _ _⟩
  | c + 2, _, k => by
    obtain ⟨M, hM⟩ := exists_hasMonoClique (c + 1) (by omega) k
    set N := SimpleGraph.ramseyNumber k M
    refine ⟨N, fun col ↦ ?_⟩
    have hcard : SimpleGraph.ramseyNumber k M ≤ Fintype.card (Fin N) := by simp [N]
    rcases SimpleGraph.exists_isNClique_or_isNIndepSet (col.labelGraph 0) hcard with
      ⟨s, hs⟩ | ⟨s, hs⟩
    · exact ⟨0, s, hs⟩
    · -- `s` is an independent set of size `M` in color `0`, so all edges on `s` have color `≠ 0`.
      set emb : Fin M ↪o Fin N := s.orderEmbOfFin hs.card_eq
      have hemb_mem : ∀ x : Fin M, emb x ∈ s := fun x ↦
        Finset.orderEmbOfFin_mem s hs.card_eq x
      have hne_zero : ∀ {x y : Fin M} (hxy : x ≠ y),
          col.get (emb x) (emb y) (fun h ↦ hxy (emb.injective h)) ≠ 0 := by
        intro x y hxy h0
        have hadj : (col.labelGraph 0).Adj (emb x) (emb y) := by
          rw [SimpleGraph.TopEdgeLabeling.labelGraph_adj]
          exact ⟨fun h ↦ hxy (emb.injective h), h0⟩
        exact hs.isIndepSet (hemb_mem x) (hemb_mem y) (fun h ↦ hxy (emb.injective h)) hadj
      let col' : SimpleGraph.TopEdgeLabeling (Fin M) (Fin (c + 1)) :=
        SimpleGraph.EdgeLabeling.mk
          (fun x y hxy ↦ (col.get (emb x) (emb y) (fun h ↦ hxy (emb.injective h))).pred
            (hne_zero hxy))
          (fun x y hxy ↦ by
            congr 1
            exact (SimpleGraph.EdgeLabeling.get_comm (C := col) (emb y) (emb x)
              (fun h ↦ hxy (emb.injective h))).symm)
      obtain ⟨a, t, ht⟩ := hM col'
      refine ⟨a.succ, t.map emb.toEmbedding, ?_, ?_⟩
      · intro u hu v hv huv
        obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hu
        obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hv
        have hxy : x ≠ y := fun h ↦ huv (congrArg emb h)
        have hadj' : (col'.labelGraph a).Adj x y := ht.isClique hx hy hxy
        rw [SimpleGraph.TopEdgeLabeling.labelGraph_adj] at hadj' ⊢
        refine ⟨huv, ?_⟩
        have hpred : (col.get (emb x) (emb y) huv).pred (hne_zero hxy) = a := hadj'.2
        have hsucc := congrArg Fin.succ hpred
        simpa [Fin.succ_pred] using hsucc
      · rw [Finset.card_map, ht.card_eq]

/-- The multicolor Ramsey number `N_c(k)` (`main.tex:2929`): the least `N ∈ ℕ` such that every
`c`-edge-coloring of `K_N` contains a monochromatic `k`-clique. -/
noncomputable def multicolorRamseyNumber (c k : ℕ) : ℕ :=
  sInf { N : ℕ | HasMonoClique c k N }

/-- `multicolorRamseyNumber c k` is the least `N` satisfying `HasMonoClique c k N` for `c ≥ 1`. -/
theorem isLeast_multicolorRamseyNumber {c : ℕ} (hc : 1 ≤ c) (k : ℕ) :
    IsLeast { N : ℕ | HasMonoClique c k N } (multicolorRamseyNumber c k) :=
  ⟨Nat.sInf_mem (exists_hasMonoClique c hc k), fun _ h ↦ Nat.sInf_le h⟩

/-- `k ≤ N_c(k)` for `c ≥ 1`. -/
theorem le_multicolorRamseyNumber {c : ℕ} (hc : 1 ≤ c) (k : ℕ) :
    k ≤ multicolorRamseyNumber c k := by
  have hmem := (isLeast_multicolorRamseyNumber hc k).1
  let constCol : SimpleGraph.TopEdgeLabeling (Fin (multicolorRamseyNumber c k)) (Fin c) :=
    SimpleGraph.EdgeLabeling.mk (fun _ _ _ ↦ ⟨0, hc⟩) (fun _ _ _ ↦ rfl)
  obtain ⟨_, s, hs⟩ := hmem constCol
  have hle : s.card ≤ multicolorRamseyNumber c k := by
    simpa using Finset.card_le_univ s
  rwa [hs.card_eq] at hle

/-- **Equation (`eq:RamNum`)** (Appendix A, `main.tex:2941–2961`): for every finite monoid `M` and
every `k ≥ 2`, `R_M(k) ≤ N_{|M|}(k + 1) - 1`. -/
theorem ramseyFun_le_multicolorRamseyNumber (M : Type*) [Monoid M] [Finite M]
    {k : ℕ} (hk : 2 ≤ k) :
    ramseyFun M k ≤ multicolorRamseyNumber (Nat.card M) (k + 1) - 1 := by
  classical
  have := Fintype.ofFinite M
  have hcard_pos : 1 ≤ Nat.card M := Nat.card_pos_iff.mpr ⟨⟨1⟩, inferInstance⟩
  set N := multicolorRamseyNumber (Nat.card M) (k + 1)
  have hN_ge : k + 1 ≤ N := le_multicolorRamseyNumber hcard_pos (k + 1)
  obtain ⟨e₀⟩ := Fintype.truncEquivFin M
  let e : M ≃ Fin (Nat.card M) := e₀.trans (finCongr Nat.card_eq_fintype_card.symm)
  apply ramseyFun_le
  intro u hu
  let col : SimpleGraph.TopEdgeLabeling (Fin N) (Fin (Nat.card M)) :=
    SimpleGraph.EdgeLabeling.mk
      (fun i j _ ↦ e (wordSlice u (min i.val j.val) (max i.val j.val)).prod)
      (fun i j _ ↦ by rw [min_comm, max_comm])
  obtain ⟨c, s, hs⟩ := (isLeast_multicolorRamseyNumber hcard_pos (k + 1)).1 col
  set m : M := e.symm c
  set emb : Fin (k + 1) ↪o Fin N := s.orderEmbOfFin hs.card_eq
  let pos : Fin (k + 1) → ℕ := fun i ↦ (emb i).val
  have hpos_strict : StrictMono pos := fun a b hab ↦ emb.strictMono hab
  have hpos_le : ∀ i : Fin (k + 1), pos i ≤ u.length := fun i ↦ by
    have hlt : (emb i).val < N := (emb i).isLt
    change (emb i).val ≤ u.length
    omega
  have hpair_prod : ∀ {a b : Fin (k + 1)}, a < b → (wordSlice u (pos a) (pos b)).prod = m := by
    intro a b hab
    have hne : emb a ≠ emb b := ne_of_lt (emb.strictMono hab)
    have hadj : (col.labelGraph c).Adj (emb a) (emb b) :=
      hs.isClique (Finset.orderEmbOfFin_mem s hs.card_eq a)
        (Finset.orderEmbOfFin_mem s hs.card_eq b) hne
    rw [SimpleGraph.TopEdgeLabeling.labelGraph_adj] at hadj
    have hcol : e (wordSlice u (min (pos a) (pos b)) (max (pos a) (pos b))).prod = c := hadj.2
    have hlt_pos : pos a < pos b := hpos_strict hab
    rw [min_eq_left hlt_pos.le, max_eq_right hlt_pos.le] at hcol
    simpa [m] using congrArg e.symm hcol
  have hm_idem : IsIdempotentElem m := by
    rw [isIdempotentElem_iff]
    set i0 : Fin (k + 1) := ⟨0, by omega⟩
    set i1 : Fin (k + 1) := ⟨1, by omega⟩
    set i2 : Fin (k + 1) := ⟨2, by omega⟩
    have h01 : i0 < i1 := Fin.mk_lt_mk.mpr (by omega)
    have h12 : i1 < i2 := Fin.mk_lt_mk.mpr (by omega)
    have h02 : i0 < i2 := Fin.mk_lt_mk.mpr (by omega)
    calc
      m * m = (wordSlice u (pos i0) (pos i1)).prod * (wordSlice u (pos i1) (pos i2)).prod := by
        rw [hpair_prod h01, hpair_prod h12]
      _ = (wordSlice u (pos i0) (pos i2)).prod :=
        wordSlice_prod_mul u (hpos_strict h01).le (hpos_strict h12).le
      _ = m := hpair_prod h02
  exact HasRamseyDecomp.of_decomp {
    prefixWord := u.take (pos 0)
    factors := fun i ↦ wordSlice u (pos i.castSucc) (pos i.succ)
    suffixWord := u.drop (pos (Fin.last k))
    idem := m
    isIdempotent := hm_idem
    factors_ne_nil := fun i ↦
      wordSlice_ne_nil (hpos_strict Fin.castSucc_lt_succ) (hpos_le i.succ)
    factors_prod := fun i ↦ hpair_prod Fin.castSucc_lt_succ
    eq_append := eq_append_wordSlice_of_monotone u pos hpos_strict.monotone }

end MulticolorRamsey

section FactorizationForest

/-- A rooted ordered tree whose leaves are letters in `M` (Appendix A, `main.tex:2990–3004`). -/
inductive FactorizationTree (M : Type*) : Type _
  /-- A leaf labelled by a single letter `a ∈ M`. -/
  | leaf (a : M) : FactorizationTree M
  /-- An internal branching node with an ordered list of child trees. -/
  | branch (children : List (FactorizationTree M)) : FactorizationTree M

/-- The word labelling the root of a factorisation tree (concatenation of leaves). -/
def FactorizationTree.word {M : Type*} : FactorizationTree M → List M
  | .leaf a => [a]
  | .branch children => (children.map FactorizationTree.word).flatten

/-- The word labelling a leaf is the singleton `[a]`. -/
@[simp]
theorem FactorizationTree.word_leaf {M : Type*} (a : M) :
    (FactorizationTree.leaf a).word = [a] := by
  rw [FactorizationTree.word]

/-- The word labelling a branching node is the concatenation of its children's words. -/
@[simp]
theorem FactorizationTree.word_branch {M : Type*} (children : List (FactorizationTree M)) :
    (FactorizationTree.branch children).word =
      (children.map FactorizationTree.word).flatten := by
  rw [FactorizationTree.word]

/-- Maximum element of a list of natural numbers (`0` if empty). -/
private def listMax : List ℕ → ℕ
  | [] => 0
  | a :: t => max a (listMax t)

private lemma le_listMax {a : ℕ} : ∀ {L : List ℕ}, a ∈ L → a ≤ listMax L
  | [], h => by cases h
  | b :: t, h => by
    simp only [List.mem_cons] at h
    rcases h with rfl | ht
    · exact le_max_left a (listMax t)
    · exact le_trans (le_listMax ht) (le_max_right b (listMax t))

private lemma listMax_le {m : ℕ} : ∀ {L : List ℕ}, (∀ a ∈ L, a ≤ m) → listMax L ≤ m
  | [], _ => Nat.zero_le m
  | b :: _, h =>
    max_le (h b (List.mem_cons_self ..)) (listMax_le fun a ha ↦ h a (List.mem_cons_of_mem b ha))

private lemma listMax_eq_foldr : ∀ L : List ℕ, listMax L = L.foldr max 0
  | [] => rfl
  | a :: t => by simp [listMax, listMax_eq_foldr t]

/-- The height of a factorisation tree (leaves have height `0`). -/
def FactorizationTree.height {M : Type*} : FactorizationTree M → ℕ
  | .leaf _ => 0
  | .branch children => listMax (children.map FactorizationTree.height) + 1

/-- Height of a leaf is `0`. -/
@[simp]
theorem FactorizationTree.height_leaf {M : Type*} (a : M) :
    (FactorizationTree.leaf a).height = 0 := by
  rw [FactorizationTree.height]

/-- Height of a branching node is one plus the maximum height of its children. -/
@[simp]
theorem FactorizationTree.height_branch {M : Type*} (children : List (FactorizationTree M)) :
    (FactorizationTree.branch children).height =
      (children.map FactorizationTree.height).foldr max 0 + 1 := by
  rw [FactorizationTree.height, listMax_eq_foldr]

/-- A factorisation tree is a *Ramsey factorisation tree* (`main.tex:2990–3004`) if every internal
branching has `d ≥ 2` children `c_0, c_1, …, c_{d-1}` such that the `d - 2` middle children
`c_1, …, c_{d-2}` all reduce to the same idempotent element `e ∈ M` (so `d = 2` is an arbitrary
binary split and `d ≥ k + 2` yields a Ramsey `k`-decomposition). -/
def FactorizationTree.IsRamsey {M : Type*} [Monoid M] : FactorizationTree M → Prop
  | .leaf _ => True
  | .branch children =>
      2 ≤ children.length ∧
      (∀ c ∈ children, c.IsRamsey) ∧
      ∃ e : M, IsIdempotentElem e ∧
        ∀ (i : ℕ) (hi : 1 ≤ i ∧ i + 1 < children.length),
          (children[i]'(by omega)).word.prod = e

/-- Every leaf is a Ramsey factorisation tree. -/
@[simp]
theorem FactorizationTree.isRamsey_leaf {M : Type*} [Monoid M] (a : M) :
    (FactorizationTree.leaf a).IsRamsey := by
  rw [FactorizationTree.IsRamsey]
  trivial

/-- Characterization of `IsRamsey` for a branching node. -/
theorem FactorizationTree.isRamsey_branch_iff {M : Type*} [Monoid M]
    (children : List (FactorizationTree M)) :
    (FactorizationTree.branch children).IsRamsey ↔
      2 ≤ children.length ∧
      (∀ c ∈ children, c.IsRamsey) ∧
      ∃ e : M, IsIdempotentElem e ∧
        ∀ (i : ℕ) (hi : 1 ≤ i ∧ i + 1 < children.length),
          (children[i]'(by omega)).word.prod = e := by
  rw [FactorizationTree.IsRamsey]

/-- Every Ramsey factorisation tree is labelled by a non-empty word. -/
theorem FactorizationTree.word_ne_nil {M : Type*} [Monoid M] :
    ∀ {T : FactorizationTree M}, T.IsRamsey → T.word ≠ []
  | .leaf a, _ => by rw [word_leaf]; exact List.cons_ne_nil a []
  | .branch children, hram => by
    obtain ⟨hlen, hch, _⟩ := (isRamsey_branch_iff children).mp hram
    rw [word_branch]
    cases children with
    | nil => simp at hlen
    | cons c cs =>
      rw [List.map_cons, List.flatten_cons]
      intro hnil
      exact word_ne_nil (hch c (List.mem_cons_self ..)) (List.append_eq_nil_iff.mp hnil).1

/-- Binary branching node helper. -/
private def FactorizationTree.bin {M : Type*} (T₁ T₂ : FactorizationTree M) :
    FactorizationTree M :=
  .branch [T₁, T₂]

private lemma FactorizationTree.isRamsey_bin {M : Type*} [Monoid M]
    {T₁ T₂ : FactorizationTree M} (h₁ : T₁.IsRamsey) (h₂ : T₂.IsRamsey) :
    (FactorizationTree.bin T₁ T₂).IsRamsey := by
  rw [FactorizationTree.bin, FactorizationTree.isRamsey_branch_iff]
  refine ⟨by simp, ?_, ⟨1, IsIdempotentElem.one, fun i hi ↦ by simp at hi; omega⟩⟩
  intro c hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl <;> assumption

private lemma FactorizationTree.word_bin {M : Type*} (T₁ T₂ : FactorizationTree M) :
    (FactorizationTree.bin T₁ T₂).word = T₁.word ++ T₂.word := by
  simp [FactorizationTree.bin]

private lemma FactorizationTree.height_bin {M : Type*} (T₁ T₂ : FactorizationTree M) :
    (FactorizationTree.bin T₁ T₂).height = max T₁.height T₂.height + 1 := by
  simp [FactorizationTree.bin]

/-- For any Ramsey factorisation tree `T` and `k ∈ ℕ`, either `T.word.length ≤ (k + 1) ^ T.height`
or `T.word` admits a Ramsey `k`-decomposition. -/
private lemma word_length_le_or_hasRamseyDecomp {M : Type*} [Monoid M] (k : ℕ) :
    ∀ {T : FactorizationTree M}, T.IsRamsey →
      T.word.length ≤ (k + 1) ^ T.height ∨ HasRamseyDecomp k T.word
  | .leaf a, _ => Or.inl (by simp)
  | .branch children, hram => by
    obtain ⟨hlen, hch, hramsey⟩ := (FactorizationTree.isRamsey_branch_iff children).mp hram
    by_cases hdeg : k + 2 ≤ children.length
    · right
      obtain ⟨e, he_idem, he_mid⟩ := hramsey
      have h0_lt : 0 < children.length := by omega
      have hsplit : children =
          [children[0]'h0_lt] ++
          List.ofFn (fun i : Fin k ↦ children[i.val + 1]'(by omega)) ++
          children.drop (k + 1) := by
        apply List.ext_getElem
        · simp only [List.length_append, List.length_singleton, List.length_ofFn, List.length_drop]
          omega
        · intro idx h1 h2
          by_cases hidx0 : idx = 0
          · subst hidx0; simp
          · by_cases hidxk : idx < k + 1
            · rw [List.getElem_append_left (by simp; omega),
                List.getElem_append_right (by simp; omega)]
              simp only [List.length_singleton, List.getElem_ofFn]
              congr 1
              omega
            · rw [List.getElem_append_right (by simp; omega)]
              simp only [List.length_append, List.length_singleton, List.length_ofFn,
                List.getElem_drop]
              congr 1
              omega
      refine HasRamseyDecomp.of_decomp {
        prefixWord := (children[0]'h0_lt).word
        factors := fun i ↦ (children[i.val + 1]'(by omega)).word
        suffixWord := ((children.drop (k + 1)).map FactorizationTree.word).flatten
        idem := e
        isIdempotent := he_idem
        factors_ne_nil := fun i ↦
          FactorizationTree.word_ne_nil (hch _ (List.getElem_mem (by omega)))
        factors_prod := fun i ↦ he_mid (i.val + 1) ⟨by omega, by omega⟩
        eq_append := ?_ }
      rw [FactorizationTree.word_branch]
      conv_lhs => rw [hsplit]
      simp only [List.map_append, List.map_singleton, List.map_ofFn, List.flatten_append,
        List.flatten_singleton, Function.comp_def]
    · have hdeg_le : children.length ≤ k + 1 := by omega
      by_cases hex : ∃ c ∈ children, HasRamseyDecomp k c.word
      · right
        obtain ⟨c, hc_mem, hc_dec⟩ := hex
        obtain ⟨L₁, L₂, hL⟩ := List.append_of_mem hc_mem
        rw [FactorizationTree.word_branch, hL, List.map_append, List.map_cons,
          List.flatten_append, List.flatten_cons]
        have h' := hc_dec.append_left_right (L₁.map FactorizationTree.word).flatten
          (L₂.map FactorizationTree.word).flatten
        simpa [List.append_assoc] using h'
      · left
        push Not at hex
        have hall_le : ∀ c ∈ children, c.word.length ≤ (k + 1) ^ c.height := by
          intro c hc
          rcases word_length_le_or_hasRamseyDecomp k (hch c hc) with hle | hdec
          · exact hle
          · exact absurd hdec (hex c hc)
        set H := listMax (children.map FactorizationTree.height)
        have hheight_eq : (FactorizationTree.branch children).height = H + 1 := by
          rw [FactorizationTree.height]
        rw [FactorizationTree.word_branch, hheight_eq, List.length_flatten, List.map_map]
        have hsum_le : ∀ L : List (FactorizationTree M),
            (∀ c ∈ L, c.word.length ≤ (k + 1) ^ H) →
            (L.map (List.length ∘ FactorizationTree.word)).sum ≤ L.length * (k + 1) ^ H := by
          intro L
          induction L with
          | nil => intro _; simp
          | cons c cs ih =>
            intro hL
            rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
            have h1 : c.word.length ≤ (k + 1) ^ H := hL c (List.mem_cons_self ..)
            have h2 := ih (fun x hx ↦ hL x (List.mem_cons_of_mem c hx))
            simp only [Function.comp_apply]
            omega
        have hbound_each : ∀ c ∈ children, c.word.length ≤ (k + 1) ^ H := by
          intro c hc
          have hcH : c.height ≤ H := le_listMax (List.mem_map.mpr ⟨c, hc, rfl⟩)
          exact le_trans (hall_le c hc) (Nat.pow_le_pow_right (Nat.succ_pos k) hcH)
        calc
          (children.map (List.length ∘ FactorizationTree.word)).sum
              ≤ children.length * (k + 1) ^ H := hsum_le children hbound_each
          _ ≤ (k + 1) * (k + 1) ^ H := Nat.mul_le_mul_right _ hdeg_le
          _ = (k + 1) ^ (H + 1) := (pow_succ' (k + 1) H).symm

/-- Any uniform height bound `H` for Ramsey factorisation trees of `M` implies
`R_M(k) ≤ (k + 1)^H + 1` (`main.tex:3023–3034`). -/
theorem ramseyFun_le_of_factorizationForest_bound {M : Type*} [Monoid M] {H : ℕ}
    (hH : ∀ u : List M, u ≠ [] →
      ∃ T : FactorizationTree M, T.IsRamsey ∧ T.word = u ∧ T.height ≤ H)
    (k : ℕ) : ramseyFun M k ≤ (k + 1) ^ H + 1 := by
  apply ramseyFun_le
  intro u hu
  have hu_ne : u ≠ [] := by
    rw [← List.length_pos_iff, hu]
    omega
  obtain ⟨T, hTram, hTw, hTh⟩ := hH u hu_ne
  rcases word_length_le_or_hasRamseyDecomp k hTram with hle | hdec
  · exfalso
    have hpow_le : (k + 1) ^ T.height ≤ (k + 1) ^ H := Nat.pow_le_pow_right (Nat.succ_pos k) hTh
    rw [hTw, hu] at hle
    omega
  · rwa [hTw] at hdec

/-! ### Unconditional proof of Simon's Factorisation Forest Theorem -/

/-- Left multiplication by `a` is injective on any `ℛ`-class when `a * x ~_𝒟 x` (Green's Lemma). -/
private lemma mul_left_inj_of_greenREquiv {M : Type*} [Monoid M] [Finite M] {a x y : M}
    (hD : GreenDEquiv (a * x) x) (hR : GreenREquiv x y) (heq : a * x = a * y) : x = y := by
  have hL : GreenLEquiv (a * x) x :=
    greenLEquiv_of_greenDEquiv_of_greenLLE hD (greenLLE_iff.mpr ⟨a, rfl⟩)
  obtain ⟨c, hc⟩ := greenLLE_iff.mp (greenLEquiv_iff.mp hL).2
  obtain ⟨d, hd⟩ := greenRLE_iff.mp (greenREquiv_iff.mp hR).2
  calc
    x = c * (a * x) := hc.symm
    _ = c * (a * y) := by rw [heq]
    _ = c * (a * (x * d)) := by rw [← hd]
    _ = (c * (a * x)) * d := by simp only [mul_assoc]
    _ = x * d := by rw [hc]
    _ = y := hd

/-- Smooth words in a single `𝒟`-class `J`: every letter and the whole product lie in `J`. -/
private def IsSmooth {M : Type*} [Monoid M] (J : DClass M) (u : List M) : Prop :=
  u ≠ [] ∧ (∀ a ∈ u, dClassOf a = J) ∧ dClassOf u.prod = J

private lemma isSmooth_factor {M : Type*} [Monoid M] {J : DClass M} {u p v q : List M}
    (hu : IsSmooth J u) (h : u = p ++ v ++ q) (hv : v ≠ []) : IsSmooth J v := by
  have hmem : ∀ a ∈ v, dClassOf a = J := fun a ha ↦ hu.2.1 a (by rw [h]; simp [ha])
  obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil hv
  have hprod_le : dClassOf (a :: t).prod ≤ J := by
    rw [← hmem a (List.mem_cons_self ..), List.prod_cons, dClassOf_le_iff]
    exact greenDLE_mul_right a t.prod
  have hprod_ge : J ≤ dClassOf (a :: t).prod := by
    rw [← hu.2.2, h, List.prod_append, List.prod_append, dClassOf_le_iff]
    exact greenDLE_iff.mpr ⟨p.prod, q.prod, rfl⟩
  exact ⟨List.cons_ne_nil a t, hmem, le_antisymm hprod_le hprod_ge⟩

/-- Transition labels `(π(u[0, i]), u[i])` at interior positions `1 ≤ i < u.length`. -/
private def interiorLabels {M : Type*} [Monoid M] [DecidableEq M] (u : List M) : Finset (M × M) :=
  (Finset.univ.filter fun i : Fin u.length ↦ 0 < i.val).image
    fun i : Fin u.length ↦ ((u.take i.val).prod, u[i.val])

private lemma smooth_factor_idempotent {M : Type*} [Monoid M] [Finite M] {J : DClass M}
    {u : List M} (hu : IsSmooth J u) {i j : ℕ} (hi : 0 < i) (hij : i < j) (hj : j < u.length)
    (hp : (u.take i).prod = (u.take j).prod) :
    IsIdempotentElem (wordSlice u i j).prod ∧
    GreenLEquiv (wordSlice u i j).prod (u.take i).prod ∧
    GreenREquiv (wordSlice u i j).prod (u[i]'(by omega)) := by
  have hpi_smooth : IsSmooth J (u.take i) :=
    isSmooth_factor hu (p := []) (q := u.drop i) (by simp)
      (by rw [← List.length_pos_iff, List.length_take]; omega)
  have hfac_smooth : IsSmooth J (wordSlice u i j) :=
    isSmooth_factor hu (p := u.take i) (q := u.drop j)
      (by rw [take_append_wordSlice u hij.le, List.take_append_drop])
      (wordSlice_ne_nil hij hj.le)
  have hmul : (u.take i).prod * (wordSlice u i j).prod = (u.take i).prod := by
    rw [← List.prod_append, take_append_wordSlice u hij.le, hp]
  have hD_pf : GreenDEquiv (u.take i).prod (wordSlice u i j).prod :=
    dClassOf_eq_iff.mp (hpi_smooth.2.2.trans hfac_smooth.2.2.symm)
  have hL_pf : GreenLEquiv (u.take i).prod (wordSlice u i j).prod :=
    greenLEquiv_of_greenDEquiv_of_greenLLE hD_pf (greenLLE_iff.mpr ⟨(u.take i).prod, hmul⟩)
  obtain ⟨c, hc⟩ := greenLLE_iff.mp (greenLEquiv_iff.mp hL_pf).2
  have hidem : IsIdempotentElem (wordSlice u i j).prod := by
    rw [isIdempotentElem_iff]
    calc
      (wordSlice u i j).prod * (wordSlice u i j).prod
          = c * (u.take i).prod * (wordSlice u i j).prod := by rw [hc]
      _ = c * ((u.take i).prod * (wordSlice u i j).prod) := mul_assoc _ _ _
      _ = c * (u.take i).prod := by rw [hmul]
      _ = (wordSlice u i j).prod := hc
  have hfirst : wordSlice u i j = u[i]'(by omega) :: wordSlice u (i + 1) j := by
    have h1 := wordSlice_append_wordSlice u (i := i) (j := i + 1) (k := j) (by omega) hij
    rw [← h1, wordSlice_succ_singleton u (by omega), List.singleton_append]
  have hR_fa : GreenRLE (wordSlice u i j).prod (u[i]'(by omega)) :=
    greenRLE_iff.mpr ⟨(wordSlice u (i + 1) j).prod, by rw [hfirst, List.prod_cons]⟩
  have hD_fa : GreenDEquiv (wordSlice u i j).prod (u[i]'(by omega)) :=
    dClassOf_eq_iff.mp (hfac_smooth.2.2.trans (hu.2.1 _ (List.getElem_mem (by omega))).symm)
  have hL_symm : GreenLEquiv (wordSlice u i j).prod (u.take i).prod :=
    greenLEquiv_iff.mpr ⟨(greenLEquiv_iff.mp hL_pf).2, (greenLEquiv_iff.mp hL_pf).1⟩
  exact ⟨hidem, hL_symm, greenREquiv_of_greenDEquiv_of_greenRLE hD_fa hR_fa⟩

private lemma card_interiorLabels_lt_of_avoid {M : Type*} [Monoid M] [Finite M] [DecidableEq M]
    {J : DClass M} {u : List M} (hu : IsSmooth J u) {s t : ℕ}
    (hs : 0 < s) (hst : s < t) (ht : t ≤ u.length)
    {lbl : M × M} (hlbl_mem : lbl ∈ interiorLabels u)
    (hlbl_avoid : ∀ r : ℕ, (hr1 : s < r) → (hr2 : r < t) →
      ((u.take r).prod, u[r]'(by omega)) ≠ lbl) :
    (interiorLabels (wordSlice u s t)).card < (interiorLabels u).card := by
  set v := wordSlice u s t
  have hv_len : v.length = t - s := wordSlice_length hst.le ht
  have hv_smooth : IsSmooth J v :=
    isSmooth_factor hu (p := u.take s) (q := u.drop t)
      (by rw [take_append_wordSlice u hst.le, List.take_append_drop])
      (wordSlice_ne_nil hst ht)
  set pref := (u.take s).prod
  let φ : M × M → M × M := fun p ↦ (pref * p.1, p.2)
  have hv_take_eq : ∀ k : ℕ, k ≤ v.length → v.take k = wordSlice u s (s + k) := by
    intro k hk
    have hsk_le : s + k ≤ t := by omega
    have h1 := wordSlice_append_wordSlice u (i := s) (j := s + k) (k := t) (by omega) hsk_le
    have hlen1 : (wordSlice u s (s + k)).length = k := by
      rw [wordSlice_length (by omega) (le_trans hsk_le ht)]; omega
    change (wordSlice u s t).take k = _
    rw [← h1, List.take_left' hlen1]
  have hmaps : ∀ q ∈ interiorLabels v, φ q ∈ (interiorLabels u).erase lbl := by
    intro q hq
    obtain ⟨idx, hidx_filt, rfl⟩ := Finset.mem_image.mp hq
    have hidx_pos : 0 < idx.val := (Finset.mem_filter.mp hidx_filt).2
    have hidx_lt_ts : idx.val < t - s := by rw [← hv_len]; exact idx.isLt
    have hr_lt_t : s + idx.val < t := by omega
    have hr_lt_u : s + idx.val < u.length := lt_of_lt_of_le hr_lt_t ht
    have hprod_eq : pref * (v.take idx.val).prod = (u.take (s + idx.val)).prod := by
      rw [hv_take_eq idx.val idx.isLt.le, ← List.prod_append, take_append_wordSlice u (by omega)]
    have hget_eq : v[idx.val] = u[s + idx.val]'hr_lt_u :=
      wordSlice_getElem u idx.isLt hr_lt_u
    rw [Finset.mem_erase]
    refine ⟨?_, ?_⟩
    · change (pref * (v.take idx.val).prod, v[idx.val]) ≠ lbl
      rw [hprod_eq, hget_eq]
      exact hlbl_avoid (s + idx.val) (by omega) hr_lt_t
    · rw [interiorLabels, Finset.mem_image]
      refine ⟨⟨s + idx.val, hr_lt_u⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.add_pos_left hs idx.val⟩, ?_⟩
      exact Prod.ext hprod_eq.symm hget_eq.symm
  have hinj : Set.InjOn φ (interiorLabels v : Set (M × M)) := by
    intro q₁ hq₁ q₂ hq₂ hφeq
    obtain ⟨idx₁, hidx₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hq₁)
    obtain ⟨idx₂, hidx₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hq₂)
    have hpos₁ : 0 < idx₁.val := (Finset.mem_filter.mp hidx₁).2
    have hpos₂ : 0 < idx₂.val := (Finset.mem_filter.mp hidx₂).2
    have h1_smooth : IsSmooth J (v.take idx₁.val) :=
      isSmooth_factor hv_smooth (p := []) (q := v.drop idx₁.val) (by simp)
        (by rw [← List.length_pos_iff, List.length_take]; omega)
    have hv0_lt : 0 < v.length := by omega
    have hR_take : ∀ (k : ℕ), 0 < k → k ≤ v.length →
        GreenREquiv (v.take k).prod (v[0]'hv0_lt) := by
      intro k hk1 hk2
      have hcons : v.take k = v[0]'hv0_lt :: wordSlice v 1 k := by
        have h1 := wordSlice_append_wordSlice v (i := 0) (j := 1) (k := k) (by omega) hk1
        rw [wordSlice_zero_left v k, wordSlice_succ_singleton v hv0_lt, List.singleton_append] at h1
        exact h1.symm
      have hRle : GreenRLE (v.take k).prod (v[0]'hv0_lt) :=
        greenRLE_iff.mpr ⟨(wordSlice v 1 k).prod, by rw [hcons, List.prod_cons]⟩
      have hk_smooth : IsSmooth J (v.take k) :=
        isSmooth_factor hv_smooth (p := []) (q := v.drop k) (by simp)
          (by rw [← List.length_pos_iff, List.length_take]; omega)
      have hD_kv0 : GreenDEquiv (v.take k).prod (v[0]'hv0_lt) :=
        dClassOf_eq_iff.mp (hk_smooth.2.2.trans (hv_smooth.2.1 _ (List.getElem_mem hv0_lt)).symm)
      exact greenREquiv_of_greenDEquiv_of_greenRLE hD_kv0 hRle
    have hR1 := hR_take idx₁.val hpos₁ idx₁.isLt.le
    have hR2 := hR_take idx₂.val hpos₂ idx₂.isLt.le
    have hR12 : GreenREquiv (v.take idx₁.val).prod (v.take idx₂.val).prod :=
      greenREquiv_iff.mpr
        ⟨greenRLE_trans (greenREquiv_iff.mp hR1).1 (greenREquiv_iff.mp hR2).2,
         greenRLE_trans (greenREquiv_iff.mp hR2).1 (greenREquiv_iff.mp hR1).2⟩
    have hpref_mul_smooth : dClassOf (pref * (v.take idx₁.val).prod) = J := by
      rw [hv_take_eq idx₁.val idx₁.isLt.le, ← List.prod_append, take_append_wordSlice u (by omega)]
      have hle_u : s + idx₁.val ≤ u.length := by omega
      exact (isSmooth_factor hu (p := []) (q := u.drop (s + idx₁.val)) (by simp)
        (by rw [← List.length_pos_iff, List.length_take]; omega)).2.2
    have hD_prod : GreenDEquiv (pref * (v.take idx₁.val).prod) (v.take idx₁.val).prod :=
      dClassOf_eq_iff.mp (hpref_mul_smooth.trans h1_smooth.2.2.symm)
    have hfst : pref * (v.take idx₁.val).prod = pref * (v.take idx₂.val).prod :=
      congrArg Prod.fst hφeq
    have hsnd : v[idx₁.val] = v[idx₂.val] := congrArg Prod.snd hφeq
    exact Prod.ext (mul_left_inj_of_greenREquiv hD_prod hR12 hfst) hsnd
  have hcard_le : (interiorLabels v).card ≤ ((interiorLabels u).erase lbl).card := by
    rw [← Finset.card_image_of_injOn hinj]
    exact Finset.card_le_card (Finset.image_subset_iff.mpr hmaps)
  exact lt_of_le_of_lt hcard_le (Finset.card_erase_lt_of_mem hlbl_mem)

/-- Every `J`-smooth word `u` with at most `K` interior labels admits a Ramsey factorisation tree
of height at most `2 * K`. -/
private lemma exists_tree_of_isSmooth {M : Type*} [Monoid M] [Finite M] [DecidableEq M]
    (J : DClass M) :
    ∀ (K : ℕ) (u : List M), IsSmooth J u → (interiorLabels u).card ≤ K →
      ∃ T : FactorizationTree M, T.IsRamsey ∧ T.word = u ∧ T.height ≤ 2 * K
  | 0, u, hu, hK => by
    have hlen1 : u.length = 1 := by
      have hpos : 0 < u.length := List.length_pos_iff.mpr hu.1
      by_contra hne
      have h2 : 1 < u.length := by omega
      have hmem : ((u.take 1).prod, u[1]'h2) ∈ interiorLabels u := by
        rw [interiorLabels, Finset.mem_image]
        exact ⟨⟨1, h2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.one_pos⟩, rfl⟩
      have hcard_pos : 0 < (interiorLabels u).card := Finset.card_pos.mpr ⟨_, hmem⟩
      omega
    obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil hu.1
    have ht : t = [] :=
      List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hlen1; omega)
    subst ht
    exact ⟨.leaf a, FactorizationTree.isRamsey_leaf a, FactorizationTree.word_leaf a, by simp⟩
  | K + 1, u, hu, hK => by
    by_cases hlen1 : u.length ≤ 1
    · obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil hu.1
      have ht : t = [] :=
        List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hlen1; omega)
      subst ht
      exact ⟨.leaf a, FactorizationTree.isRamsey_leaf a, FactorizationTree.word_leaf a, by simp⟩
    · have h2 : 1 < u.length := by omega
      set lbl : M × M := ((u.take 1).prod, u[1]'h2)
      have hlbl_mem : lbl ∈ interiorLabels u := by
        rw [interiorLabels, Finset.mem_image]
        exact ⟨⟨1, h2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.one_pos⟩, rfl⟩
      set occs : Finset (Fin u.length) :=
        Finset.univ.filter fun i : Fin u.length ↦ 0 < i.val ∧ ((u.take i.val).prod, u[i.val]) = lbl
      have h1_mem : (⟨1, h2⟩ : Fin u.length) ∈ occs := by
        simp [occs, lbl]
      have hoccs_pos : 0 < occs.card := Finset.card_pos.mpr ⟨_, h1_mem⟩
      set emb : Fin occs.card ↪o Fin u.length := occs.orderEmbOfFin rfl
      have hemb_mem : ∀ j : Fin occs.card, emb j ∈ occs := fun j ↦
        Finset.orderEmbOfFin_mem occs rfl j
      have hemb_pos : ∀ j : Fin occs.card, 0 < (emb j).val := fun j ↦
        (Finset.mem_filter.mp (hemb_mem j)).2.1
      have hemb_lbl : ∀ j : Fin occs.card,
          ((u.take (emb j).val).prod, u[(emb j).val]) = lbl := fun j ↦
        (Finset.mem_filter.mp (hemb_mem j)).2.2
      have hemb_mem_range : ∀ x : Fin u.length, x ∈ occs → ∃ q : Fin occs.card, emb q = x := by
        intro x hx
        have hmem_set : x ∈ (occs : Set (Fin u.length)) := Finset.mem_coe.mpr hx
        rw [← Finset.range_orderEmbOfFin occs rfl] at hmem_set
        exact hmem_set
      have h1_eq : emb ⟨0, hoccs_pos⟩ = ⟨1, h2⟩ := by
        apply le_antisymm
        · obtain ⟨j, hj⟩ := hemb_mem_range ⟨1, h2⟩ h1_mem
          rw [← hj]
          exact emb.monotone (Fin.mk_le_mk.mpr (Nat.zero_le j.val))
        · exact hemb_pos ⟨0, hoccs_pos⟩
      have hsub_tree : ∀ s t : ℕ, 0 < s → s < t → (ht : t ≤ u.length) →
          (∀ r : ℕ, (hr1 : s < r) → (hr2 : r < t) → ((u.take r).prod, u[r]'(by omega)) ≠ lbl) →
          ∃ T : FactorizationTree M,
            T.IsRamsey ∧ T.word = wordSlice u s t ∧ T.height ≤ 2 * K + 1 := by
        intro s t hs hst ht havoid
        by_cases hst1 : t = s + 1
        · subst hst1
          exact ⟨.leaf (u[s]'(by omega)), FactorizationTree.isRamsey_leaf _,
            (FactorizationTree.word_leaf _).trans (wordSlice_succ_singleton u (by omega)).symm,
            by simp⟩
        · have hs1_lt : s + 1 < t := by omega
          have htail_smooth : IsSmooth J (wordSlice u (s + 1) t) :=
            isSmooth_factor hu (p := u.take (s + 1)) (q := u.drop t)
              (by rw [take_append_wordSlice u (by omega), List.take_append_drop])
              (wordSlice_ne_nil hs1_lt ht)
          have htail_card : (interiorLabels (wordSlice u (s + 1) t)).card ≤ K := by
            have hlt := card_interiorLabels_lt_of_avoid hu (by omega) hs1_lt ht hlbl_mem
              (fun r hr1 hr2 ↦ havoid r (by omega) hr2)
            omega
          obtain ⟨Ttail, hTtail_r, hTtail_w, hTtail_h⟩ :=
            exists_tree_of_isSmooth J K (wordSlice u (s + 1) t) htail_smooth htail_card
          refine ⟨FactorizationTree.bin (.leaf (u[s]'(by omega))) Ttail,
            FactorizationTree.isRamsey_bin (FactorizationTree.isRamsey_leaf _) hTtail_r, ?_, ?_⟩
          · rw [FactorizationTree.word_bin, FactorizationTree.word_leaf, hTtail_w]
            have h1 := wordSlice_append_wordSlice u (i := s) (j := s + 1) (k := t)
              (by omega) hs1_lt.le
            rw [← h1, wordSlice_succ_singleton u (by omega)]
          · rw [FactorizationTree.height_bin, FactorizationTree.height_leaf]
            omega
      have havoid_between : ∀ (j : Fin (occs.card - 1)) (r : ℕ),
          (emb ⟨j.val, by omega⟩).val < r → (hr2 : r < (emb ⟨j.val + 1, by omega⟩).val) →
          ((u.take r).prod, u[r]'(by have := (emb ⟨j.val + 1, by omega⟩).isLt; omega)) ≠ lbl := by
        intro j r hr1 hr2 hEq
        have hr_lt : r < u.length := lt_trans hr2 (emb ⟨j.val + 1, by omega⟩).isLt
        have hr_mem : (⟨r, hr_lt⟩ : Fin u.length) ∈ occs :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_trans (hemb_pos _) hr1, hEq⟩
        obtain ⟨q, hq⟩ := hemb_mem_range ⟨r, hr_lt⟩ hr_mem
        have hq1 : (⟨j.val, by omega⟩ : Fin occs.card) < q :=
          emb.lt_iff_lt.mp (by rw [hq]; exact hr1)
        have hq2 : q < ⟨j.val + 1, by omega⟩ :=
          emb.lt_iff_lt.mp (by rw [hq]; exact hr2)
        have h1 : j.val < q.val := hq1
        have h2 : q.val < j.val + 1 := hq2
        omega
      have havoid_after : ∀ (r : ℕ),
          (emb ⟨occs.card - 1, by omega⟩).val < r → (hr : r < u.length) →
          ((u.take r).prod, u[r]'hr) ≠ lbl := by
        intro r hr1 hr hEq
        have hr_mem : (⟨r, hr⟩ : Fin u.length) ∈ occs :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_trans (hemb_pos _) hr1, hEq⟩
        obtain ⟨q, hq⟩ := hemb_mem_range ⟨r, hr⟩ hr_mem
        have hq_gt : (⟨occs.card - 1, by omega⟩ : Fin occs.card) < q :=
          emb.lt_iff_lt.mp (by rw [hq]; exact hr1)
        have h1 : occs.card - 1 < q.val := hq_gt
        have h2 := q.isLt
        omega
      have hmid_ex : ∀ j : Fin (occs.card - 1),
          ∃ T : FactorizationTree M,
            T.IsRamsey ∧
            T.word = wordSlice u (emb ⟨j.val, by omega⟩).val (emb ⟨j.val + 1, by omega⟩).val ∧
            T.height ≤ 2 * K + 1 := fun j ↦
        hsub_tree (emb ⟨j.val, by omega⟩).val (emb ⟨j.val + 1, by omega⟩).val
          (hemb_pos _) (emb.strictMono (Fin.mk_lt_mk.mpr (by omega)))
          (emb ⟨j.val + 1, by omega⟩).isLt.le (havoid_between j)
      let midTree : Fin (occs.card - 1) → FactorizationTree M := fun j ↦ (hmid_ex j).choose
      have hmid_spec : ∀ j : Fin (occs.card - 1),
          (midTree j).IsRamsey ∧
          (midTree j).word = wordSlice u (emb ⟨j.val, by omega⟩).val
            (emb ⟨j.val + 1, by omega⟩).val ∧ (midTree j).height ≤ 2 * K + 1 := fun j ↦
        (hmid_ex j).choose_spec
      set lastPos := (emb ⟨occs.card - 1, by omega⟩).val
      have hlast_pos : 0 < lastPos := hemb_pos _
      have hlast_lt : lastPos < u.length := (emb ⟨occs.card - 1, by omega⟩).isLt
      obtain ⟨Tsuf, hTsuf_r, hTsuf_w, hTsuf_h⟩ :=
        hsub_tree lastPos u.length hlast_pos hlast_lt le_rfl
          (fun r hr1 hr2 ↦ havoid_after r hr1 hr2)
      let children : List (FactorizationTree M) :=
        .leaf (u[0]'(by omega)) :: (List.ofFn midTree ++ [Tsuf])
      have hlen_ch : 2 ≤ children.length := by
        simp only [children, List.length_cons, List.length_append, List.length_ofFn,
          List.length_nil]
        omega
      have hch_ramsey : ∀ c ∈ children, c.IsRamsey := by
        intro c hc
        simp only [children, List.mem_cons, List.mem_append, List.mem_ofFn,
          List.not_mem_nil, or_false] at hc
        rcases hc with rfl | ⟨j, rfl⟩ | rfl
        · exact FactorizationTree.isRamsey_leaf _
        · exact (hmid_spec j).1
        · exact hTsuf_r
      have hramsey : ∃ e : M, IsIdempotentElem e ∧
          ∀ (i : ℕ) (hi : 1 ≤ i ∧ i + 1 < children.length),
            (children[i]'(by omega)).word.prod = e := by
        by_cases hcard1 : occs.card ≤ 1
        · refine ⟨1, IsIdempotentElem.one, fun i hi ↦ ?_⟩
          simp only [children, List.length_cons, List.length_append, List.length_ofFn,
            List.length_nil] at hi
          omega
        · have hmid_pos : 0 < occs.card - 1 := by omega
          set j0 : Fin (occs.card - 1) := ⟨0, hmid_pos⟩
          set e := (midTree j0).word.prod
          have hprop : ∀ j : Fin (occs.card - 1),
              IsIdempotentElem (midTree j).word.prod ∧
              GreenLEquiv (midTree j).word.prod lbl.1 ∧
              GreenREquiv (midTree j).word.prod lbl.2 := by
            intro j
            rw [(hmid_spec j).2.1]
            have hp1 := congrArg Prod.fst (hemb_lbl ⟨j.val, by omega⟩)
            have hp2 := congrArg Prod.fst (hemb_lbl ⟨j.val + 1, by omega⟩)
            have ha1 := congrArg Prod.snd (hemb_lbl ⟨j.val, by omega⟩)
            have hsm := smooth_factor_idempotent hu (hemb_pos ⟨j.val, by omega⟩)
              (emb.strictMono (Fin.mk_lt_mk.mpr (by omega)))
              (emb ⟨j.val + 1, by omega⟩).isLt (hp1.trans hp2.symm)
            exact ⟨hsm.1, hp1 ▸ hsm.2.1, ha1 ▸ hsm.2.2⟩
          refine ⟨e, (hprop j0).1, fun i hi ↦ ?_⟩
          have hi_lt : i - 1 < occs.card - 1 := by
            simp only [children, List.length_cons, List.length_append, List.length_ofFn,
              List.length_nil] at hi
            omega
          have hch_i : children[i]'(by omega) = midTree ⟨i - 1, hi_lt⟩ := by
            obtain ⟨i', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
            simp only [children, List.getElem_cons_succ]
            rw [List.getElem_append_left (by simp; omega), List.getElem_ofFn]
          rw [hch_i]
          have hj := hprop ⟨i - 1, hi_lt⟩
          have hj0 := hprop j0
          have hL12 : GreenLLE (midTree ⟨i - 1, hi_lt⟩).word.prod e :=
            greenLLE_trans (greenLEquiv_iff.mp hj.2.1).1 (greenLEquiv_iff.mp hj0.2.1).2
          have hL21 : GreenLLE e (midTree ⟨i - 1, hi_lt⟩).word.prod :=
            greenLLE_trans (greenLEquiv_iff.mp hj0.2.1).1 (greenLEquiv_iff.mp hj.2.1).2
          have hR12 : GreenRLE (midTree ⟨i - 1, hi_lt⟩).word.prod e :=
            greenRLE_trans (greenREquiv_iff.mp hj.2.2).1 (greenREquiv_iff.mp hj0.2.2).2
          have hR21 : GreenRLE e (midTree ⟨i - 1, hi_lt⟩).word.prod :=
            greenRLE_trans (greenREquiv_iff.mp hj0.2.2).1 (greenREquiv_iff.mp hj.2.2).2
          obtain ⟨s1, hs1⟩ := greenLLE_iff.mp hL12
          obtain ⟨t1, ht1⟩ := greenRLE_iff.mp hR12
          obtain ⟨s2, hs2⟩ := greenLLE_iff.mp hL21
          obtain ⟨t2, ht2⟩ := greenRLE_iff.mp hR21
          have hH : GreenHEquiv (midTree ⟨i - 1, hi_lt⟩).word.prod e :=
            greenHEquiv_iff.mpr ⟨greenHLE_iff.mpr ⟨s1, t1, hs1, ht1⟩,
              greenHLE_iff.mpr ⟨s2, t2, hs2, ht2⟩⟩
          exact eq_of_isIdempotentElem_of_greenHEquiv hj.1 hj0.1 hH
      refine ⟨.branch children,
        (FactorizationTree.isRamsey_branch_iff children).mpr ⟨hlen_ch, hch_ramsey, hramsey⟩, ?_, ?_⟩
      · rw [FactorizationTree.word_branch]
        simp only [children, List.map_cons, List.map_nil, List.map_append, List.map_ofFn,
          FactorizationTree.word_leaf, List.flatten_cons, List.flatten_nil, List.flatten_append,
          List.append_nil, hTsuf_w]
        have hmid_flat :
            (List.ofFn (FactorizationTree.word ∘ midTree)).flatten =
              wordSlice u 1 lastPos := by
          have hfun : FactorizationTree.word ∘ midTree =
              fun j : Fin (occs.card - 1) ↦
                wordSlice u (emb ⟨j.val, by omega⟩).val (emb ⟨j.val + 1, by omega⟩).val :=
            funext fun j ↦ (hmid_spec j).2.1
          rw [hfun]
          have hmono : Monotone (fun j : Fin ((occs.card - 1) + 1) ↦
              (emb ⟨j.val, by omega⟩).val) := fun a b hab ↦
            emb.monotone (Fin.mk_le_mk.mpr hab)
          have hflat := wordSlice_eq_flatten_of_monotone u (occs.card - 1)
            (fun j : Fin ((occs.card - 1) + 1) ↦ (emb ⟨j.val, by omega⟩).val) hmono
          have h0_eq : (emb ⟨0, by omega⟩).val = 1 := congrArg Fin.val h1_eq
          have hlast_eq : (emb ⟨(Fin.last (occs.card - 1)).val, by omega⟩).val = lastPos := rfl
          simpa [h0_eq, hlast_eq] using hflat
        rw [hmid_flat]
        have hhead : [u[0]'(by omega)] = u.take 1 := by
          rw [← wordSlice_zero_left, wordSlice_succ_singleton u (by omega)]
        rw [hhead, ← List.append_assoc, take_append_wordSlice u hlast_pos,
          wordSlice_length_right, List.take_append_drop]
      · rw [FactorizationTree.height]
        have hmax_le : listMax (children.map FactorizationTree.height) ≤ 2 * K + 1 := by
          apply listMax_le
          intro h hh
          obtain ⟨T, hT_mem, rfl⟩ := List.mem_map.mp hh
          simp only [children, List.mem_cons, List.mem_append, List.mem_ofFn,
            List.not_mem_nil, or_false] at hT_mem
          rcases hT_mem with rfl | ⟨j, rfl⟩ | rfl
          · simp
          · exact (hmid_spec j).2.2
          · exact hTsuf_h
        omega

/-- Substituting leaf values `[b_1.prod, …, b_m.prod]` in a Ramsey factorisation tree by trees
for the blocks `b_1, …, b_m` preserves `IsRamsey` and adds at most `H₀` to the height. -/
private lemma substitute_tree {M : Type*} [Monoid M] {H₀ : ℕ} :
    ∀ {T : FactorizationTree M}, T.IsRamsey →
      ∀ (blocks : List (List M)),
        T.word = blocks.map List.prod →
        (∀ b ∈ blocks, ∃ S : FactorizationTree M, S.IsRamsey ∧ S.word = b ∧ S.height ≤ H₀) →
        ∃ T' : FactorizationTree M,
          T'.IsRamsey ∧ T'.word = blocks.flatten ∧ T'.height ≤ T.height + H₀
  | .leaf a, _, blocks, hTw, hblocks => by
    have hlen1 : blocks.length = 1 := by
      have := congrArg List.length hTw
      simpa using this.symm
    cases blocks with
    | nil => simp at hlen1
    | cons b bs =>
      have hbs : bs = [] :=
        List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hlen1; omega)
      subst hbs
      obtain ⟨S, hSr, hSw, hSh⟩ := hblocks b (List.mem_cons_self ..)
      exact ⟨S, hSr, by simpa using hSw, by simpa [FactorizationTree.height_leaf] using hSh⟩
  | .branch children, hram, blocks, hTw, hblocks => by
    obtain ⟨hlen, hch, hramsey⟩ := (FactorizationTree.isRamsey_branch_iff children).mp hram
    rw [FactorizationTree.word_branch] at hTw
    have hsplit : ∀ (cs : List (FactorizationTree M)) (bs : List (List M)),
        (cs.map FactorizationTree.word).flatten = bs.map List.prod →
        (∀ b ∈ bs, ∃ S : FactorizationTree M, S.IsRamsey ∧ S.word = b ∧ S.height ≤ H₀) →
        (∀ c ∈ cs, ∀ bs' : List (List M), c.word = bs'.map List.prod →
          (∀ b ∈ bs', ∃ S : FactorizationTree M, S.IsRamsey ∧ S.word = b ∧ S.height ≤ H₀) →
          ∃ c' : FactorizationTree M,
            c'.IsRamsey ∧ c'.word = bs'.flatten ∧ c'.height ≤ c.height + H₀) →
        ∃ cs' : List (FactorizationTree M),
          cs'.length = cs.length ∧
          (∀ c' ∈ cs', c'.IsRamsey) ∧
          (cs'.map FactorizationTree.word).flatten = bs.flatten ∧
          (∀ (i : ℕ) (h1 : i < cs'.length) (h2 : i < cs.length),
            (cs'[i]'h1).word.prod = (cs[i]'h2).word.prod ∧
            (cs'[i]'h1).height ≤ (cs[i]'h2).height + H₀) := by
      intro cs
      induction cs with
      | nil =>
        intro bs hbs _ _
        have hbs_nil : bs = [] := by
          cases bs with
          | nil => rfl
          | cons b t => simp at hbs
        subst hbs_nil
        exact ⟨[], rfl, (fun _ h ↦ by cases h), rfl, (fun _ h1 _ ↦ by simp at h1)⟩
      | cons c cs ih =>
        intro bs hbs hb_all hrec
        rw [List.map_cons, List.flatten_cons] at hbs
        set k := c.word.length
        have htake_eq : (bs.take k).map List.prod = c.word := by
          rw [List.map_take, ← hbs, List.take_left]
        have hdrop_eq : (bs.drop k).map List.prod = (cs.map FactorizationTree.word).flatten := by
          rw [List.map_drop, ← hbs, List.drop_left]
        obtain ⟨c', hc'r, hc'w, hc'h⟩ := hrec c (List.mem_cons_self ..) (bs.take k) htake_eq.symm
          (fun b hb ↦ hb_all b (List.mem_of_mem_take hb))
        obtain ⟨cs', hlen', hcs'r, hflat', hidx'⟩ := ih (bs.drop k) hdrop_eq.symm
          (fun b hb ↦ hb_all b (List.mem_of_mem_drop hb))
          (fun x hx ↦ hrec x (List.mem_cons_of_mem c hx))
        refine ⟨c' :: cs', by simp [hlen'], ?_, ?_, ?_⟩
        · intro x hx
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hx'
          · exact hc'r
          · exact hcs'r x hx'
        · rw [List.map_cons, List.flatten_cons, hc'w, hflat', ← List.flatten_append,
            List.take_append_drop]
        · intro i h1 h2
          cases i with
          | zero =>
            simp only [List.getElem_cons_zero]
            refine ⟨?_, hc'h⟩
            rw [hc'w, List.prod_flatten, htake_eq]
          | succ j =>
            simp only [List.getElem_cons_succ]
            exact hidx' j (by simp at h1; omega) (by simp at h2; omega)
    obtain ⟨cs', hlen', hcs'r, hflat', hidx'⟩ := hsplit children blocks hTw hblocks
      (fun c hc bs' hbs' hb' ↦ substitute_tree (hch c hc) bs' hbs' hb')
    obtain ⟨e, he_idem, he_mid⟩ := hramsey
    refine ⟨.branch cs', (FactorizationTree.isRamsey_branch_iff cs').mpr
      ⟨by omega, hcs'r, ⟨e, he_idem, fun i hi ↦ ?_⟩⟩, ?_, ?_⟩
    · have h1 := (hidx' i (by omega) (by omega)).1
      rw [h1]
      exact he_mid i ⟨hi.1, by omega⟩
    · rw [FactorizationTree.word_branch, hflat']
    · rw [FactorizationTree.height, FactorizationTree.height]
      have hmax : listMax (cs'.map FactorizationTree.height) ≤
          listMax (children.map FactorizationTree.height) + H₀ := by
        apply listMax_le
        intro h hh
        obtain ⟨T', hT'_mem, rfl⟩ := List.mem_map.mp hh
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hT'_mem
        have hi2 : i < children.length := by omega
        have hle1 := (hidx' i hi hi2).2
        have hle2 : (children[i]'hi2).height ≤
            listMax (children.map FactorizationTree.height) :=
          le_listMax (List.mem_map.mpr ⟨children[i]'hi2, List.getElem_mem hi2, rfl⟩)
        omega
      omega

/-- Greedy decomposition of a non-empty word `u` with `dClassOf u.prod = J` into blocks
`b_1, …, b_m` with `dClassOf b_r.prod = J` plus an optional trailing remainder `rem` with
`J < dClassOf rem.prod`. -/
private lemma greedy_J_blocks {M : Type*} [Monoid M] (J : DClass M) :
    ∀ (u : List M), u ≠ [] → dClassOf u.prod = J →
      ∃ (blocks : List (List M)) (rem : List M),
        u = blocks.flatten ++ rem ∧
        blocks ≠ [] ∧
        (∀ b ∈ blocks, b ≠ [] ∧ dClassOf b.prod = J ∧
          (b.length = 1 ∨
            ∃ b' : List M, ∃ a : M, b = b' ++ [a] ∧ b' ≠ [] ∧ J < dClassOf b'.prod)) ∧
        (rem = [] ∨ J < dClassOf rem.prod) := by
  intro u
  induction hlen : u.length using Nat.strong_induction_on generalizing u with
  | ind n ih =>
    intro hu_ne hu_J
    have hex : ∃ p : ℕ, 1 ≤ p ∧ p ≤ u.length ∧ dClassOf (u.take p).prod = J :=
      ⟨u.length, List.length_pos_iff.mpr hu_ne, le_rfl, by simpa using hu_J⟩
    classical
    set p := Nat.find hex
    have hp := Nat.find_spec hex
    set b₁ := u.take p
    set rest := u.drop p
    have hb₁_ne : b₁ ≠ [] := by
      rw [← List.length_pos_iff, List.length_take]; omega
    have hb₁_prop : b₁.length = 1 ∨
        ∃ b' : List M, ∃ a : M, b₁ = b' ++ [a] ∧ b' ≠ [] ∧ J < dClassOf b'.prod := by
      by_cases hp1 : p = 1
      · left; rw [List.length_take]; omega
      · right
        have hp_lt : p - 1 < u.length := by omega
        refine ⟨u.take (p - 1), u[p - 1]'hp_lt, ?_, ?_, ?_⟩
        · have hsucc : p = (p - 1) + 1 := by omega
          dsimp only [b₁]
          conv_lhs => rw [hsucc]
          rw [List.take_add_one]
          simp [List.getElem?_eq_getElem hp_lt]
        · rw [← List.length_pos_iff, List.length_take]; omega
        · have hle : J ≤ dClassOf (u.take (p - 1)).prod := by
            have hsplit : u = u.take (p - 1) ++ u.drop (p - 1) :=
              (List.take_append_drop (p - 1) u).symm
            rw [← hu_J]
            conv_lhs => rw [hsplit, List.prod_append]
            rw [dClassOf_le_iff]
            exact greenDLE_mul_right _ _
          refine lt_of_le_of_ne hle ?_
          intro heq
          have hmin := Nat.find_min hex (m := p - 1) (by omega)
          exact hmin ⟨by omega, by omega, heq.symm⟩
    by_cases hrest_nil : rest = []
    · refine ⟨[b₁], [], ?_, List.cons_ne_nil _ _, ?_, Or.inl rfl⟩
      · rw [List.flatten_singleton, List.append_nil]
        simpa [b₁, rest, hrest_nil] using (List.take_append_drop p u).symm
      · intro b hb
        simp only [List.mem_singleton] at hb
        subst hb
        exact ⟨hb₁_ne, hp.2.2, hb₁_prop⟩
    · have hrest_ge : J ≤ dClassOf rest.prod := by
        have hsplit : u = u.take p ++ rest := (List.take_append_drop p u).symm
        rw [← hu_J]
        conv_lhs => rw [hsplit, List.prod_append]
        rw [dClassOf_le_iff]
        exact greenDLE_mul_left _ _
      by_cases hrest_J : dClassOf rest.prod = J
      · have hrest_lt : rest.length < n := by
          rw [List.length_drop]; omega
        obtain ⟨bs, rem, hrest_eq, hbs_ne, hbs_prop, hrem_prop⟩ :=
          ih rest.length hrest_lt rest rfl hrest_nil hrest_J
        refine ⟨b₁ :: bs, rem, ?_, List.cons_ne_nil _ _, ?_, hrem_prop⟩
        · rw [List.flatten_cons, List.append_assoc, ← hrest_eq, List.take_append_drop]
        · intro b hb
          simp only [List.mem_cons] at hb
          rcases hb with rfl | hb_mem
          · exact ⟨hb₁_ne, hp.2.2, hb₁_prop⟩
          · exact hbs_prop b hb_mem
      · refine ⟨[b₁], rest, ?_, List.cons_ne_nil _ _, ?_,
          Or.inr (lt_of_le_of_ne hrest_ge (Ne.symm hrest_J))⟩
        · simp [b₁, rest]
        · intro b hb
          simp only [List.mem_singleton] at hb
          subst hb
          exact ⟨hb₁_ne, hp.2.2, hb₁_prop⟩

/-- Induction on the number of `𝒟`-classes strictly above `dClassOf u.prod`. -/
private lemma exists_tree_of_above_card {M : Type*} [Monoid M] [Finite M]
    [Fintype (DClass M)] [DecidableRel (α := DClass M) (· < ·)] :
    ∀ (d : ℕ) (u : List M), u ≠ [] →
      (Finset.univ.filter fun D : DClass M ↦ dClassOf u.prod < D).card ≤ d →
      ∃ T : FactorizationTree M,
        T.IsRamsey ∧ T.word = u ∧ T.height ≤ (d + 1) * (2 * Nat.card M ^ 2 + 3) := by
  classical
  have := Fintype.ofFinite M
  intro d
  induction d with
  | zero =>
    intro u hu hd
    set J := dClassOf u.prod
    have hall_J : ∀ a ∈ u, dClassOf a = J := by
      intro a ha
      obtain ⟨p, q, rfl⟩ := List.append_of_mem ha
      have hle : J ≤ dClassOf a := by
        dsimp only [J]
        rw [List.prod_append, List.prod_cons, dClassOf_le_iff]
        exact greenDLE_iff.mpr ⟨p.prod, q.prod, by simp only [mul_assoc]⟩
      by_contra hne
      have hlt : J < dClassOf a := lt_of_le_of_ne hle (Ne.symm hne)
      have hpos : 0 < (Finset.univ.filter fun D : DClass M ↦ J < D).card :=
        Finset.card_pos.mpr ⟨dClassOf a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩⟩
      omega
    have hsm : IsSmooth J u := ⟨hu, hall_J, rfl⟩
    have hcard_lbl : (interiorLabels u).card ≤ Nat.card M ^ 2 := by
      have hle := Finset.card_le_univ (interiorLabels u)
      rw [Fintype.card_prod, ← Nat.card_eq_fintype_card, ← sq] at hle
      exact hle
    obtain ⟨T, hTr, hTw, hTh⟩ := exists_tree_of_isSmooth J (Nat.card M ^ 2) u hsm hcard_lbl
    exact ⟨T, hTr, hTw, by omega⟩
  | succ d ih =>
    intro u hu hd
    set J := dClassOf u.prod
    set Hprev := (d + 1) * (2 * Nat.card M ^ 2 + 3)
    have hstrict_tree : ∀ v : List M, v ≠ [] → J < dClassOf v.prod →
        ∃ T : FactorizationTree M, T.IsRamsey ∧ T.word = v ∧ T.height ≤ Hprev := by
      intro v hv hJv
      have hsub : (Finset.univ.filter fun D : DClass M ↦ dClassOf v.prod < D) ⊂
          (Finset.univ.filter fun D : DClass M ↦ J < D) := by
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨dClassOf v.prod, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hJv⟩, by simp⟩
        · intro D hD
          rw [Finset.mem_filter] at hD ⊢
          exact ⟨Finset.mem_univ _, lt_trans hJv hD.2⟩
      have hlt_card : (Finset.univ.filter fun D : DClass M ↦ dClassOf v.prod < D).card ≤ d := by
        have := Finset.card_lt_card hsub
        omega
      exact ih v hv hlt_card
    obtain ⟨blocks, rem, hu_eq, hbs_ne, hbs_prop, hrem_prop⟩ := greedy_J_blocks J u hu rfl
    have hblock_tree : ∀ b ∈ blocks,
        ∃ S : FactorizationTree M, S.IsRamsey ∧ S.word = b ∧ S.height ≤ Hprev + 1 := by
      intro b hb
      obtain ⟨hb_ne, _, hb_cases⟩ := hbs_prop b hb
      rcases hb_cases with hlen1 | ⟨b', a, rfl, hb'_ne, hb'_gt⟩
      · obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil hb_ne
        have ht : t = [] :=
          List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hlen1; omega)
        subst ht
        exact ⟨.leaf a, FactorizationTree.isRamsey_leaf a, FactorizationTree.word_leaf a, by simp⟩
      · obtain ⟨Tb', hTb'_r, hTb'_w, hTb'_h⟩ := hstrict_tree b' hb'_ne hb'_gt
        refine ⟨FactorizationTree.bin Tb' (.leaf a),
          FactorizationTree.isRamsey_bin hTb'_r (FactorizationTree.isRamsey_leaf a), ?_, ?_⟩
        · rw [FactorizationTree.word_bin, hTb'_w, FactorizationTree.word_leaf]
        · rw [FactorizationTree.height_bin, FactorizationTree.height_leaf]
          omega
    set w := blocks.map List.prod
    have hw_ne : w ≠ [] := by simp [w, hbs_ne]
    have hw_mem : ∀ a ∈ w, dClassOf a = J := by
      intro a ha
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
      exact (hbs_prop b hb).2.1
    have hw_prod : dClassOf w.prod = J := by
      obtain ⟨b, bs, hb_eq⟩ := List.exists_cons_of_ne_nil hbs_ne
      have hle : dClassOf w.prod ≤ J := by
        dsimp only [w]
        rw [hb_eq, List.map_cons, List.prod_cons, ← (hbs_prop b (by simp [hb_eq])).2.1,
          dClassOf_le_iff]
        exact greenDLE_mul_right _ _
      have hge : J ≤ dClassOf w.prod := by
        dsimp only [J, w]
        rw [hu_eq, List.prod_append, List.prod_flatten, dClassOf_le_iff]
        exact greenDLE_mul_right _ _
      exact le_antisymm hle hge
    have hw_smooth : IsSmooth J w := ⟨hw_ne, hw_mem, hw_prod⟩
    have hw_card : (interiorLabels w).card ≤ Nat.card M ^ 2 := by
      have hle := Finset.card_le_univ (interiorLabels w)
      rw [Fintype.card_prod, ← Nat.card_eq_fintype_card, ← sq] at hle
      exact hle
    obtain ⟨Tw, hTw_r, hTw_w, hTw_h⟩ :=
      exists_tree_of_isSmooth J (Nat.card M ^ 2) w hw_smooth hw_card
    obtain ⟨Tflat, hTflat_r, hTflat_w, hTflat_h⟩ :=
      substitute_tree (H₀ := Hprev + 1) hTw_r blocks hTw_w hblock_tree
    by_cases hrem_nil : rem = []
    · subst hrem_nil
      refine ⟨Tflat, hTflat_r, by simpa [hu_eq] using hTflat_w, ?_⟩
      have : (d + 1 + 1) * (2 * Nat.card M ^ 2 + 3) = Hprev + (2 * Nat.card M ^ 2 + 3) := by
        dsimp only [Hprev]; rw [Nat.succ_mul]
      omega
    · have hrem_gt : J < dClassOf rem.prod := by
        rcases hrem_prop with hnil | hgt
        · exact absurd hnil hrem_nil
        · exact hgt
      obtain ⟨Trem, hTrem_r, hTrem_w, hTrem_h⟩ := hstrict_tree rem hrem_nil hrem_gt
      refine ⟨FactorizationTree.bin Tflat Trem,
        FactorizationTree.isRamsey_bin hTflat_r hTrem_r, ?_, ?_⟩
      · rw [FactorizationTree.word_bin, hTflat_w, hTrem_w, ← hu_eq]
      · rw [FactorizationTree.height_bin]
        have : (d + 1 + 1) * (2 * Nat.card M ^ 2 + 3) = Hprev + (2 * Nat.card M ^ 2 + 3) := by
          dsimp only [Hprev]; rw [Nat.succ_mul]
        omega

/-- **Simon's Factorisation Forest Theorem** (`main.tex:3005–3012`): for every finite monoid `M`,
there exists a uniform height bound `H ∈ ℕ` such that every non-empty word `u : List M` admits a
Ramsey factorisation tree of height at most `H`. -/
theorem exists_factorizationForest_bound (M : Type*) [Monoid M] [Finite M] :
    ∃ H : ℕ, ∀ u : List M, u ≠ [] →
      ∃ T : FactorizationTree M, T.IsRamsey ∧ T.word = u ∧ T.height ≤ H := by
  classical
  have := Fintype.ofFinite (DClass M)
  refine ⟨(Fintype.card (DClass M) + 1) * (2 * Nat.card M ^ 2 + 3), fun u hu ↦ ?_⟩
  exact exists_tree_of_above_card (Fintype.card (DClass M)) u hu
    (Finset.card_le_univ _)

/-- The minimal factorisation forest height `F(M)` of a finite monoid `M` (`main.tex:3007`). -/
noncomputable def factorizationForestHeight (M : Type*) [Monoid M] : ℕ :=
  sInf { H : ℕ | ∀ u : List M, u ≠ [] →
    ∃ T : FactorizationTree M, T.IsRamsey ∧ T.word = u ∧ T.height ≤ H }

/-- `factorizationForestHeight M` is the least height bound for Ramsey factorisation trees. -/
theorem isLeast_factorizationForestHeight (M : Type*) [Monoid M] [Finite M] :
    IsLeast { H : ℕ | ∀ u : List M, u ≠ [] →
      ∃ T : FactorizationTree M, T.IsRamsey ∧ T.word = u ∧ T.height ≤ H }
      (factorizationForestHeight M) :=
  ⟨Nat.sInf_mem (exists_factorizationForest_bound M), fun _ h ↦ Nat.sInf_le h⟩

/-- **Equation (`eq:FacFor`)** (Appendix A, `main.tex:3019–3034`): for every finite monoid `M` and
every `k ∈ ℕ`, `R_M(k) ≤ (k + 1) ^ F(M) + 1`. -/
theorem ramseyFun_le_factorizationForestHeight (M : Type*) [Monoid M] [Finite M] (k : ℕ) :
    ramseyFun M k ≤ (k + 1) ^ factorizationForestHeight M + 1 :=
  ramseyFun_le_of_factorizationForest_bound (isLeast_factorizationForestHeight M).1 k

end FactorizationForest

end Papers.arxiv_2101_05895

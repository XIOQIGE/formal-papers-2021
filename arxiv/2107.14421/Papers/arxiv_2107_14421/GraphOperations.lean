module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yueheng Zhang, "On the principal
   eigenvector of a graph", arXiv:2107.14421, https://arxiv.org/abs/2107.14421. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_14421.Defs
public import PaperLib.Combinatorics.SimpleGraph.Lollipop

/-!
# Graph Operations and Structural Properties for Principal Eigenvector Ratios

This module establishes basic structural properties of kite graphs, single-edge additions and
deletions, growth-rate bounds, pendant paths, and `ε`-expanders defined in
`Papers.arxiv_2107_14421.Defs`, including the canonical isomorphism between `kiteGraph r s`
and `SimpleGraph.lollipopGraph s (r - 1)`.
-/

public section

namespace Papers.arxiv_2107_14421

open Finset

/-! ### 1. Kite graphs -/

section KiteGraph

/-- Vertex count of `kiteGraph r s`: for `1 ≤ s`, it has `r + s - 1` vertices. -/
theorem card_kiteGraph_vertices (r s : ℕ) (hs : 1 ≤ s) :
    Fintype.card (Fin r ⊕ Fin (s - 1)) = r + s - 1 := by
  simp only [Fintype.card_sum, Fintype.card_fin]
  omega

private def kitePathHom (r s : ℕ) : SimpleGraph.pathGraph r →g kiteGraph r s where
  toFun := Sum.inl
  map_rel' h := (kiteGraph_adj_inl_inl _ _).mpr h

/-- For `1 ≤ r` and `1 ≤ s`, the kite graph `kiteGraph r s` is connected. -/
theorem connected_kiteGraph {r s : ℕ} (hr : 1 ≤ r) (_hs : 1 ≤ s) :
    (kiteGraph r s).Connected := by
  let anchor : Fin r := ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩
  have hAnchor : anchor.val + 1 = r := Nat.sub_add_cancel hr
  have hPre : (kiteGraph r s).Preconnected := by
    intro u v
    have hReach (x : Fin r ⊕ Fin (s - 1)) :
        (kiteGraph r s).Reachable (Sum.inl anchor) x := by
      cases x with
      | inl a =>
        exact (SimpleGraph.preconnected_pathGraph r anchor a).map (kitePathHom r s)
      | inr b =>
        exact SimpleGraph.Adj.reachable ((kiteGraph_adj_inl_inr anchor b).mpr hAnchor)
    exact (hReach u).symm.trans (hReach v)
  have : Nonempty (Fin r ⊕ Fin (s - 1)) := ⟨Sum.inl anchor⟩
  exact ⟨hPre⟩

/-- For `1 ≤ r` and `1 ≤ s`, `kiteGraph r s` has `(r - 1) + s.choose 2` edges. -/
theorem card_edgeFinset_kiteGraph {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s)
    [Fintype (kiteGraph r s).edgeSet] :
    #(kiteGraph r s).edgeFinset = (r - 1) + s.choose 2 := by
  classical
  let f : Fin (r - 1) ⊕ Fin (s - 1) ⊕ (⊤ : SimpleGraph (Fin (s - 1))).edgeFinset →
      Sym2 (Fin r ⊕ Fin (s - 1)) := fun
    | .inl i => s(Sum.inl ⟨i.val, by omega⟩, Sum.inl ⟨i.val + 1, by omega⟩)
    | .inr (.inl b) => s(Sum.inl ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩, Sum.inr b)
    | .inr (.inr e) => e.1.map Sum.inr
  have hf_inj : Function.Injective f := by
    rintro (i₁ | b₁ | ⟨e₁, he₁⟩) (i₂ | b₂ | ⟨e₂, he₂⟩) h
    · simp only [f, Sym2.eq_iff, Sum.inl.injEq, Fin.ext_iff] at h
      rcases h with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact congrArg Sum.inl (Fin.ext h1)
      · omega
    · simp [f] at h
    · obtain ⟨a, b⟩ := e₂; simp [f] at h
    · simp [f] at h
    · have hb : b₁ = b₂ := by simpa [f] using h
      subst hb; rfl
    · obtain ⟨a, b⟩ := e₂; simp [f] at h
    · obtain ⟨a, b⟩ := e₁; simp [f] at h
    · obtain ⟨a, b⟩ := e₁; simp [f] at h
    · obtain ⟨a₁, b₁⟩ := e₁
      obtain ⟨a₂, b₂⟩ := e₂
      have heq : s(a₁, b₁) = s(a₂, b₂) := by
        simp only [f, Sym2.map_mk, Sym2.eq_iff, Sum.inr.injEq] at h
        simpa [Sym2.eq_iff] using h
      exact congrArg (Sum.inr ∘ Sum.inr) (Subtype.ext heq)
  have hf_img : Finset.univ.image f = (kiteGraph r s).edgeFinset := by
    ext e
    simp only [Finset.mem_image, Finset.mem_univ, true_and, SimpleGraph.mem_edgeFinset]
    constructor
    · rintro ⟨x, rfl⟩
      rcases x with i | b | ⟨e', he'⟩
      · change (kiteGraph r s).Adj (Sum.inl ⟨i.val, _⟩) (Sum.inl ⟨i.val + 1, _⟩)
        rw [kiteGraph_adj_inl_inl, SimpleGraph.pathGraph_adj]
        exact Or.inl rfl
      · change (kiteGraph r s).Adj (Sum.inl ⟨r - 1, _⟩) (Sum.inr b)
        rw [kiteGraph_adj_inl_inr]
        exact Nat.sub_add_cancel hr
      · obtain ⟨a, b⟩ := e'
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.top_adj] at he'
        exact (kiteGraph_adj_inr_inr a b).mpr he'
    · intro he
      obtain ⟨x, y⟩ := e
      rw [SimpleGraph.mem_edgeSet] at he
      rcases x with a | a <;> rcases y with b | b
      · rw [kiteGraph_adj_inl_inl, SimpleGraph.pathGraph_adj] at he
        rcases he with hab | hba
        · exact ⟨Sum.inl ⟨a.val, by omega⟩, by simp [f, hab]⟩
        · exact ⟨Sum.inl ⟨b.val, by omega⟩, by simp [f, hba]⟩
      · rw [kiteGraph_adj_inl_inr] at he
        exact ⟨Sum.inr (Sum.inl b), by simp [f, Fin.ext_iff]; omega⟩
      · rw [kiteGraph_adj_inr_inl] at he
        exact ⟨Sum.inr (Sum.inl a), by simp [f, Fin.ext_iff]; omega⟩
      · rw [kiteGraph_adj_inr_inr] at he
        exact ⟨Sum.inr (Sum.inr ⟨s(a, b), by simp [he]⟩), by simp [f]⟩
  have hCard : #(kiteGraph r s).edgeFinset = (r - 1) + ((s - 1) + (s - 1).choose 2) := by
    have heq := Finset.card_image_of_injective Finset.univ hf_inj
    rw [hf_img, Finset.card_univ, Fintype.card_sum, Fintype.card_sum,
      Fintype.card_fin, Fintype.card_fin, Fintype.card_coe,
      SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin] at heq
    exact heq
  have hChoose : (s - 1) + (s - 1).choose 2 = s.choose 2 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hs
    simp [Nat.choose_succ_left]
  rw [hCard, hChoose]

private def natDist (a b : ℕ) : ℕ := (a - b) + (b - a)

private lemma natDist_self (a : ℕ) : natDist a a = 0 := by simp [natDist]

private lemma natDist_comm (a b : ℕ) : natDist a b = natDist b a := by simp only [natDist]; omega

private lemma natDist_triangle (a b c : ℕ) : natDist a c ≤ natDist a b + natDist b c := by
  simp only [natDist]; omega

private lemma natDist_eq_sub_of_le {a b : ℕ} (h : a ≤ b) : natDist a b = b - a := by
  simp only [natDist]; omega

private lemma natDist_zero_left (a : ℕ) : natDist 0 a = a := by simp [natDist]

private def kiteLevel (r s : ℕ) : Fin r ⊕ Fin (s - 1) → ℕ
  | .inl a => a.val
  | .inr _ => r

private lemma kiteLevel_adj_dist_le {r s : ℕ} {x y : Fin r ⊕ Fin (s - 1)}
    (h : (kiteGraph r s).Adj x y) :
    natDist (kiteLevel r s x) (kiteLevel r s y) ≤ 1 := by
  rcases x with a | a <;> rcases y with b | b
  · rw [kiteGraph_adj_inl_inl, SimpleGraph.pathGraph_adj] at h
    simp only [kiteLevel, natDist]
    omega
  · rw [kiteGraph_adj_inl_inr] at h
    simp only [kiteLevel, natDist]
    omega
  · rw [kiteGraph_adj_inr_inl] at h
    simp only [kiteLevel, natDist]
    omega
  · simp [kiteLevel, natDist_self]

private lemma kiteLevel_dist_le_walk_length {r s : ℕ} {x y : Fin r ⊕ Fin (s - 1)}
    (w : (kiteGraph r s).Walk x y) :
    natDist (kiteLevel r s x) (kiteLevel r s y) ≤ w.length := by
  induction w with
  | nil => simp [natDist_self]
  | cons hadj _ ih =>
    have hstep := (natDist_triangle _ _ _).trans
      (Nat.add_le_add (kiteLevel_adj_dist_le hadj) ih)
    simpa only [SimpleGraph.Walk.length_cons] using by omega

private lemma pathGraph_edist_le_dist {r : ℕ} (a b : Fin r) :
    (SimpleGraph.pathGraph r).edist a b ≤ (natDist a.val b.val : ℕ∞) := by
  suffices h : ∀ (d : ℕ) (x y : Fin r), x.val ≤ y.val → y.val - x.val = d →
      (SimpleGraph.pathGraph r).edist x y ≤ (d : ℕ∞) by
    rcases le_total a.val b.val with hab | hba
    · rw [natDist_eq_sub_of_le hab]
      exact h (b.val - a.val) a b hab rfl
    · rw [SimpleGraph.edist_comm, natDist_comm, natDist_eq_sub_of_le hba]
      exact h (a.val - b.val) b a hba rfl
  intro d
  induction d with
  | zero =>
    intro x y hxy hd
    have heq : x = y := Fin.ext (by omega)
    subst heq
    simp
  | succ d ih =>
    intro x y hxy hd
    let x' : Fin r := ⟨x.val + 1, by omega⟩
    have hadj : (SimpleGraph.pathGraph r).Adj x x' := by
      rw [SimpleGraph.pathGraph_adj]
      exact Or.inl rfl
    have hx' : (SimpleGraph.pathGraph r).edist x x' ≤ 1 :=
      SimpleGraph.edist_le hadj.toWalk
    have htail : (SimpleGraph.pathGraph r).edist x' y ≤ d :=
      ih x' y (by dsimp [x']; omega) (by dsimp [x']; omega)
    calc (SimpleGraph.pathGraph r).edist x y
        ≤ (SimpleGraph.pathGraph r).edist x x' + (SimpleGraph.pathGraph r).edist x' y :=
          SimpleGraph.edist_triangle
      _ ≤ 1 + (d : ℕ∞) := add_le_add hx' htail
      _ = ((d + 1 : ℕ) : ℕ∞) := by push_cast; ring

private lemma kiteGraph_edist_inl_inl_le {r s : ℕ} (a b : Fin r) :
    (kiteGraph r s).edist (Sum.inl a) (Sum.inl b) ≤ (natDist a.val b.val : ℕ∞) := by
  calc (kiteGraph r s).edist (Sum.inl a) (Sum.inl b)
      ≤ (SimpleGraph.pathGraph r).edist a b := (kitePathHom r s).edist_le a b
    _ ≤ (natDist a.val b.val : ℕ∞) := pathGraph_edist_le_dist a b

/-- For `1 ≤ r` and `2 ≤ s`, the diameter of `kiteGraph r s` equals `r`. -/
theorem diam_kiteGraph {r s : ℕ} (hr : 1 ≤ r) (hs : 2 ≤ s) :
    (kiteGraph r s).diam = r := by
  have hUpper : (kiteGraph r s).ediam ≤ (r : ℕ∞) := by
    refine SimpleGraph.ediam_le_of_edist_le fun x y ↦ ?_
    let anchor : Fin r := ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩
    have hInl (a : Fin r) : (kiteGraph r s).edist (Sum.inl a) (Sum.inl anchor) ≤
        ((r - 1 - a.val : ℕ) : ℕ∞) := by
      have ha := kiteGraph_edist_inl_inl_le (s := s) a anchor
      rwa [natDist_eq_sub_of_le (by dsimp [anchor]; omega)] at ha
    have hInr (b : Fin (s - 1)) : (kiteGraph r s).edist (Sum.inl anchor) (Sum.inr b) ≤ 1 :=
      SimpleGraph.edist_le ((kiteGraph_adj_inl_inr anchor b).mpr (Nat.sub_add_cancel hr)).toWalk
    rcases x with a | a <;> rcases y with b | b
    · have hab := kiteGraph_edist_inl_inl_le (s := s) a b
      have hdist : natDist a.val b.val ≤ r := by simp only [natDist]; omega
      exact hab.trans (Nat.cast_le.mpr hdist)
    · calc (kiteGraph r s).edist (Sum.inl a) (Sum.inr b)
          ≤ (kiteGraph r s).edist (Sum.inl a) (Sum.inl anchor) +
              (kiteGraph r s).edist (Sum.inl anchor) (Sum.inr b) :=
            SimpleGraph.edist_triangle
        _ ≤ ((r - 1 - a.val : ℕ) : ℕ∞) + 1 := add_le_add (hInl a) (hInr b)
        _ ≤ (r : ℕ∞) := by norm_cast; omega
    · rw [SimpleGraph.edist_comm]
      calc (kiteGraph r s).edist (Sum.inl b) (Sum.inr a)
          ≤ (kiteGraph r s).edist (Sum.inl b) (Sum.inl anchor) +
              (kiteGraph r s).edist (Sum.inl anchor) (Sum.inr a) :=
            SimpleGraph.edist_triangle
        _ ≤ ((r - 1 - b.val : ℕ) : ℕ∞) + 1 := add_le_add (hInl b) (hInr a)
        _ ≤ (r : ℕ∞) := by norm_cast; omega
    · by_cases hab : a = b
      · subst hab; simp
      · have hadj : (kiteGraph r s).Adj (Sum.inr a) (Sum.inr b) :=
          (kiteGraph_adj_inr_inr a b).mpr hab
        exact (SimpleGraph.edist_le hadj.toWalk).trans (by norm_cast)
  have hLower : (r : ℕ∞) ≤ (kiteGraph r s).ediam := by
    let u : Fin r ⊕ Fin (s - 1) := Sum.inl ⟨0, hr⟩
    let v : Fin r ⊕ Fin (s - 1) := Sum.inr ⟨0, by omega⟩
    have huv : (r : ℕ∞) ≤ (kiteGraph r s).edist u v := by
      rw [SimpleGraph.edist_eq_sInf, le_sInf_iff]
      rintro _ ⟨w, rfl⟩
      exact Nat.cast_le.mpr (by simpa [u, v, kiteLevel, natDist_zero_left] using
        kiteLevel_dist_le_walk_length w)
    exact huv.trans SimpleGraph.edist_le_ediam
  have hediam : (kiteGraph r s).ediam = r := le_antisymm hUpper hLower
  simp [SimpleGraph.diam, hediam]

/-- For `1 ≤ r`, `kiteGraph r 1` is isomorphic to `pathGraph r` and has diameter `r - 1`. -/
theorem diam_kiteGraph_one {r : ℕ} (hr : 1 ≤ r) :
    (kiteGraph r 1).diam = r - 1 := by
  have hUpper : (kiteGraph r 1).ediam ≤ ((r - 1 : ℕ) : ℕ∞) := by
    refine SimpleGraph.ediam_le_of_edist_le fun x y ↦ ?_
    rcases x with a | a <;> rcases y with b | b
    · have hab := kiteGraph_edist_inl_inl_le (s := 1) a b
      have hdist : natDist a.val b.val ≤ r - 1 := by
        simp only [natDist]; omega
      exact hab.trans (Nat.cast_le.mpr hdist)
    · exact Fin.elim0 b
    · exact Fin.elim0 a
    · exact Fin.elim0 a
  have hLower : ((r - 1 : ℕ) : ℕ∞) ≤ (kiteGraph r 1).ediam := by
    let u : Fin r ⊕ Fin (1 - 1) := Sum.inl ⟨0, hr⟩
    let v : Fin r ⊕ Fin (1 - 1) := Sum.inl ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩
    have huv : ((r - 1 : ℕ) : ℕ∞) ≤ (kiteGraph r 1).edist u v := by
      rw [SimpleGraph.edist_eq_sInf, le_sInf_iff]
      rintro _ ⟨w, rfl⟩
      exact Nat.cast_le.mpr (by simpa [u, v, kiteLevel, natDist_zero_left] using
        kiteLevel_dist_le_walk_length w)
    exact huv.trans SimpleGraph.edist_le_ediam
  have hediam : (kiteGraph r 1).ediam = ((r - 1 : ℕ) : ℕ∞) := le_antisymm hUpper hLower
  rw [SimpleGraph.diam, hediam, ENat.toNat_natCast]

private def kiteToLollipopFun {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) :
    Fin r ⊕ Fin (s - 1) → Fin s ⊕ Fin (r - 1)
  | .inl a =>
    if ha : a.val < r - 1 then .inr ⟨r - 2 - a.val, by omega⟩
    else .inl ⟨s - 1, by omega⟩
  | .inr b => .inl ⟨b.val, by omega⟩

private def lollipopToKiteFun {r s : ℕ} (hr : 1 ≤ r) (_hs : 1 ≤ s) :
    Fin s ⊕ Fin (r - 1) → Fin r ⊕ Fin (s - 1)
  | .inl c =>
    if hc : c.val < s - 1 then .inr ⟨c.val, hc⟩
    else .inl ⟨r - 1, by omega⟩
  | .inr i => .inl ⟨r - 2 - i.val, by omega⟩

/-- Canonical graph isomorphism between `kiteGraph r s` and `SimpleGraph.lollipopGraph s (r - 1)`
for `1 ≤ r` and `1 ≤ s`. -/
def kiteGraphIsoLollipopGraph {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) :
    kiteGraph r s ≃g SimpleGraph.lollipopGraph s (r - 1) where
  toFun := kiteToLollipopFun hr hs
  invFun := lollipopToKiteFun hr hs
  left_inv x := by
    rcases x with a | b
    · simp only [kiteToLollipopFun]
      split_ifs with ha
      · simp only [lollipopToKiteFun]
        exact congrArg Sum.inl (Fin.ext (by dsimp only; omega))
      · simp only [lollipopToKiteFun, Nat.lt_irrefl, ↓reduceDIte]
        exact congrArg Sum.inl (Fin.ext (by dsimp only; omega))
    · have hb : b.val < s - 1 := b.isLt
      simp only [kiteToLollipopFun, lollipopToKiteFun, hb, ↓reduceDIte]
  right_inv y := by
    rcases y with c | i
    · simp only [lollipopToKiteFun]
      split_ifs with hc
      · simp only [kiteToLollipopFun]
      · simp only [kiteToLollipopFun, Nat.lt_irrefl, ↓reduceDIte]
        exact congrArg Sum.inl (Fin.ext (by dsimp only; omega))
    · have hi : r - 2 - i.val < r - 1 := by omega
      simp only [lollipopToKiteFun, kiteToLollipopFun, hi, ↓reduceDIte]
      exact congrArg Sum.inr (Fin.ext (by dsimp only; omega))
  map_rel_iff' {x y} := by
    change (SimpleGraph.lollipopGraph s (r - 1)).Adj
      (kiteToLollipopFun hr hs x) (kiteToLollipopFun hr hs y) ↔ (kiteGraph r s).Adj x y
    rcases x with a | a <;> rcases y with b | b
    · have ha_lt : a.val < r := a.isLt
      have hb_lt : b.val < r := b.isLt
      simp only [kiteToLollipopFun]
      split_ifs with ha hb hb'
      · simp only [SimpleGraph.lollipopGraph_adj_inr_inr, SimpleGraph.pathGraph_adj,
          kiteGraph_adj_inl_inl]; omega
      · simp only [SimpleGraph.lollipopGraph_adj_inr_inl, kiteGraph_adj_inl_inl,
          SimpleGraph.pathGraph_adj]; omega
      · simp only [SimpleGraph.lollipopGraph_adj_inl_inr, kiteGraph_adj_inl_inl,
          SimpleGraph.pathGraph_adj]; omega
      · simp only [SimpleGraph.lollipopGraph_adj_inl_inl, ne_eq, not_true_eq_false, false_iff,
          kiteGraph_adj_inl_inl, SimpleGraph.pathGraph_adj]; omega
    · have hb : b.val < s - 1 := b.isLt
      simp only [kiteToLollipopFun]
      split_ifs with ha
      · simp only [SimpleGraph.lollipopGraph_adj_inr_inl, kiteGraph_adj_inl_inr]; omega
      · simp only [SimpleGraph.lollipopGraph_adj_inl_inl, ne_eq, Fin.ext_iff,
          kiteGraph_adj_inl_inr]; omega
    · have ha : a.val < s - 1 := a.isLt
      simp only [kiteToLollipopFun]
      split_ifs with hb
      · simp only [SimpleGraph.lollipopGraph_adj_inl_inr, kiteGraph_adj_inr_inl]; omega
      · simp only [SimpleGraph.lollipopGraph_adj_inl_inl, ne_eq, Fin.ext_iff,
          kiteGraph_adj_inr_inl]; omega
    · simp only [kiteToLollipopFun, SimpleGraph.lollipopGraph_adj_inl_inl, ne_eq, Fin.ext_iff,
        kiteGraph_adj_inr_inr]

end KiteGraph

/-! ### 2. Single-edge addition -/

section AddEdge

/-- `addEdge G u v` is symmetric in `u` and `v`. -/
theorem addEdge_comm {V : Type*} (G : SimpleGraph V) (u v : V) :
    addEdge G u v = addEdge G v u := by
  simp only [addEdge_def, Sym2.eq_swap]

/-- `G` is a subgraph of `addEdge G u v`. -/
theorem le_addEdge {V : Type*} (G : SimpleGraph V) (u v : V) :
    G ≤ addEdge G u v := by
  rw [addEdge_def]
  exact le_sup_left

/-- Adding a non-edge between distinct vertices produces a strictly larger graph. -/
theorem lt_addEdge {V : Type*} {G : SimpleGraph V} {u v : V}
    (huv : u ≠ v) (hn : ¬ G.Adj u v) :
    G < addEdge G u v := by
  refine lt_of_le_of_ne (le_addEdge G u v) fun h ↦ hn ?_
  have hadj : (addEdge G u v).Adj u v :=
    addEdge_adj.mpr (Or.inr ⟨huv, Or.inl ⟨rfl, rfl⟩⟩)
  rwa [← h] at hadj

/-- Adding an edge preserves connectedness. -/
theorem Connected.addEdge {V : Type*} {G : SimpleGraph V}
    (hG : G.Connected) (u v : V) :
    (addEdge G u v).Connected :=
  hG.mono (le_addEdge G u v)

/-- Adding one edge increases each vertex's degree by at most `1`. -/
theorem degree_addEdge_le {V : Type*} (G : SimpleGraph V) (u v x : V)
    [Fintype (G.neighborSet x)] [Fintype ((addEdge G u v).neighborSet x)] :
    (addEdge G u v).degree x ≤ G.degree x + 1 := by
  classical
  let s : Finset V :=
    if x = u then insert v (G.neighborFinset x)
    else if x = v then insert u (G.neighborFinset x)
    else G.neighborFinset x
  have hSub : (addEdge G u v).neighborFinset x ⊆ s := by
    intro y hy
    rw [SimpleGraph.mem_neighborFinset, addEdge_adj] at hy
    rcases hy with hadj | ⟨huv, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · dsimp [s]
      split_ifs <;> simp [hadj]
    · dsimp [s]
      split_ifs <;> simp_all
    · dsimp [s]
      split_ifs <;> simp_all
  have hCard : s.card ≤ G.degree x + 1 := by
    dsimp [s]
    split_ifs
    · exact (Finset.card_insert_le _ _).trans (by simp)
    · exact (Finset.card_insert_le _ _).trans (by simp)
    · simp
  exact (Finset.card_le_card hSub).trans hCard

/-- Adding one edge increases the maximum degree by at most `1`. -/
theorem maxDegree_addEdge_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u v : V) [DecidableRel (addEdge G u v).Adj] :
    (addEdge G u v).maxDegree ≤ G.maxDegree + 1 := by
  refine SimpleGraph.maxDegree_le_of_forall_degree_le _ _ fun x ↦ ?_
  exact (degree_addEdge_le G u v x).trans (Nat.add_le_add_right (G.degree_le_maxDegree x) 1)

end AddEdge

/-! ### 3. Single-edge deletion -/

section DelEdge

/-- `delEdge G u v` is symmetric in `u` and `v`. -/
theorem delEdge_comm {V : Type*} (G : SimpleGraph V) (u v : V) :
    delEdge G u v = delEdge G v u := by
  simp only [delEdge_def, Sym2.eq_swap]

/-- `delEdge G u v` is a subgraph of `G`. -/
theorem delEdge_le {V : Type*} (G : SimpleGraph V) (u v : V) :
    delEdge G u v ≤ G := by
  rw [delEdge_def]
  exact SimpleGraph.deleteEdges_le _

/-- Deleting an existing edge produces a strictly smaller subgraph. -/
theorem delEdge_lt {V : Type*} {G : SimpleGraph V} {u v : V} (huv : G.Adj u v) :
    delEdge G u v < G := by
  refine lt_of_le_of_ne (delEdge_le G u v) fun h ↦ ?_
  have hadj : (delEdge G u v).Adj u v := h.symm ▸ huv
  exact (delEdge_adj.mp hadj).2 rfl

/-- Deleting one edge does not increase any vertex's degree. -/
theorem degree_delEdge_le {V : Type*} (G : SimpleGraph V) (u v x : V)
    [Fintype (G.neighborSet x)] [Fintype ((delEdge G u v).neighborSet x)] :
    (delEdge G u v).degree x ≤ G.degree x :=
  SimpleGraph.degree_le_of_le (delEdge_le G u v)

/-- Deleting an edge `{u, v}` does not change the degree of vertices distinct from `u` and `v`. -/
theorem degree_delEdge_of_ne {V : Type*} (G : SimpleGraph V) {u v x : V}
    (hxu : x ≠ u) (hxv : x ≠ v)
    [Fintype (G.neighborSet x)] [Fintype ((delEdge G u v).neighborSet x)] :
    (delEdge G u v).degree x = G.degree x := by
  rw [← SimpleGraph.ncard_neighborSet, ← SimpleGraph.ncard_neighborSet]
  congr 1
  ext y
  simp only [SimpleGraph.mem_neighborSet, delEdge_adj, ne_eq, Sym2.eq_iff, not_or]
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_, ?_⟩⟩
  · rintro ⟨rfl, _⟩; exact hxu rfl
  · rintro ⟨rfl, _⟩; exact hxv rfl

/-- Deleting an existing edge `{u, v}` decreases the degree of `u` by `1`. -/
theorem degree_delEdge_left {V : Type*} (G : SimpleGraph V) {u v : V} (huv : G.Adj u v)
    [Fintype (G.neighborSet u)] [Fintype ((delEdge G u v).neighborSet u)] :
    (delEdge G u v).degree u = G.degree u - 1 := by
  have hSet : (delEdge G u v).neighborSet u = G.neighborSet u \ {v} := by
    ext y
    simp only [SimpleGraph.mem_neighborSet, Set.mem_sdiff, Set.mem_singleton_iff,
      delEdge_adj, ne_eq]
    constructor
    · rintro ⟨hy, hne⟩
      exact ⟨hy, fun h ↦ hne (h ▸ rfl)⟩
    · rintro ⟨hy, hne⟩
      refine ⟨hy, fun h ↦ ?_⟩
      rw [Sym2.eq_iff] at h
      rcases h with ⟨_, hy'⟩ | ⟨huv', _⟩
      · exact hne hy'
      · exact huv.ne huv'
  rw [← SimpleGraph.ncard_neighborSet, ← SimpleGraph.ncard_neighborSet, hSet]
  exact Set.ncard_sdiff_singleton_of_mem ((G.mem_neighborSet u v).mpr huv)

/-- Deleting an existing edge `{u, v}` decreases the degree of `v` by `1`. -/
theorem degree_delEdge_right {V : Type*} (G : SimpleGraph V) {u v : V} (huv : G.Adj u v)
    [Fintype (G.neighborSet v)] [Fintype ((delEdge G u v).neighborSet v)] :
    (delEdge G u v).degree v = G.degree v - 1 := by
  have : Fintype ((delEdge G v u).neighborSet v) := by
    rw [← delEdge_comm]
    infer_instance
  rw [← SimpleGraph.ncard_neighborSet, ← SimpleGraph.ncard_neighborSet, delEdge_comm]
  have h := degree_delEdge_left G huv.symm
  rwa [← SimpleGraph.ncard_neighborSet, ← SimpleGraph.ncard_neighborSet] at h

/-- Deleting one edge does not increase the maximum degree. -/
theorem maxDegree_delEdge_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u v : V) [DecidableRel (delEdge G u v).Adj] :
    (delEdge G u v).maxDegree ≤ G.maxDegree := by
  refine SimpleGraph.maxDegree_le_of_forall_degree_le _ _ fun x ↦ ?_
  exact (degree_delEdge_le G u v x).trans (G.degree_le_maxDegree x)

end DelEdge

/-! ### 4. Asymptotic growth-rate bounds -/

section GrowthRates

/-- Monotonicity of polynomial boundedness under eventual pointwise domination. -/
theorem IsPolyBoundedSeq.of_eventually_le {n : ℕ → ℕ} {γ₁ γ₂ : ℕ → ℝ} {N₀ : ℕ}
    (hle : ∀ i, N₀ ≤ i → γ₁ i ≤ γ₂ i) (h : IsPolyBoundedSeq n γ₂) :
    IsPolyBoundedSeq n γ₁ := by
  obtain ⟨c, N₁, hc⟩ := (isPolyBoundedSeq_iff n γ₂).mp h
  rw [isPolyBoundedSeq_iff]
  refine ⟨c, max N₀ N₁, fun i hi ↦ ?_⟩
  exact (hle i (le_trans (le_max_left _ _) hi)).trans_lt (hc i (le_trans (le_max_right _ _) hi))

end GrowthRates

/-! ### 5. Pendant paths -/

section PendantPath

/-- A pendant path has length at least `1`. -/
theorem IsPendantPath.one_le {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {p : ℕ → V} {k : ℕ} (h : IsPendantPath G p k) : 1 ≤ k :=
  ((isPendantPath_iff G p k).mp h).1

/-- The vertices of a pendant path are pairwise distinct on `Finset.range k`. -/
theorem IsPendantPath.injOn {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {p : ℕ → V} {k : ℕ} (h : IsPendantPath G p k) : Set.InjOn p (Finset.range k) := by
  simpa only [Finset.coe_range] using ((isPendantPath_iff G p k).mp h).2.1

/-- Consecutive vertices along a pendant path are adjacent. -/
theorem IsPendantPath.adj_succ {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {p : ℕ → V} {k : ℕ} (h : IsPendantPath G p k) {j : ℕ} (hj : j + 1 < k) :
    G.Adj (p j) (p (j + 1)) :=
  ((isPendantPath_iff G p k).mp h).2.2.1 j hj

/-- When `2 ≤ k`, the initial vertex `p 0` of a pendant path has degree `1`. -/
theorem IsPendantPath.degree_zero {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {p : ℕ → V} {k : ℕ} (h : IsPendantPath G p k) (hk : 2 ≤ k) :
    G.degree (p 0) = 1 :=
  ((isPendantPath_iff G p k).mp h).2.2.2.1 hk

/-- Interior vertices of a pendant path have degree `2`. -/
theorem IsPendantPath.degree_interior {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {p : ℕ → V} {k : ℕ} (h : IsPendantPath G p k) {j : ℕ} (hj0 : 0 < j) (hj1 : j + 1 < k) :
    G.degree (p j) = 2 :=
  ((isPendantPath_iff G p k).mp h).2.2.2.2 j hj0 hj1

/-- When `2 ≤ k`, the unique neighbor of `p 0` in `G` is `p 1`. -/
theorem IsPendantPath.neighborFinset_zero {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {p : ℕ → V} {k : ℕ} (h : IsPendantPath G p k) (hk : 2 ≤ k) :
    G.neighborFinset (p 0) = {p 1} := by
  refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
  · intro x hx
    rw [Finset.mem_singleton] at hx
    subst hx
    exact (G.mem_neighborFinset (p 0) (p 1)).mpr (h.adj_succ hk)
  · rw [SimpleGraph.card_neighborFinset_eq_degree, h.degree_zero hk, Finset.card_singleton]

/-- For an interior vertex `p j` (`0 < j`, `j + 1 < k`), its neighbors in `G` are precisely
`p (j - 1)` and `p (j + 1)`. -/
theorem IsPendantPath.neighborFinset_interior {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [G.LocallyFinite] {p : ℕ → V} {k : ℕ} (h : IsPendantPath G p k)
    {j : ℕ} (hj0 : 0 < j) (hj1 : j + 1 < k) :
    G.neighborFinset (p j) = {p (j - 1), p (j + 1)} := by
  have hadjL : G.Adj (p j) (p (j - 1)) := by
    have hprev := h.adj_succ (j := j - 1) (by omega)
    rw [Nat.sub_add_cancel hj0] at hprev
    exact hprev.symm
  have hadjR : G.Adj (p j) (p (j + 1)) := h.adj_succ hj1
  have hne : p (j - 1) ≠ p (j + 1) := by
    intro heq
    have hinj := h.injOn (by simp; omega) (by simp; omega) heq
    omega
  refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
  · intro x hx
    rw [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact (G.mem_neighborFinset _ _).mpr hadjL
    · exact (G.mem_neighborFinset _ _).mpr hadjR
  · rw [SimpleGraph.card_neighborFinset_eq_degree, h.degree_interior hj0 hj1,
      Finset.card_pair hne]

/-- Two pendant-path vertices `p a` and `p b` (`a, b < k`) are adjacent in `G` if and only if
`|a - b| = 1`, showing that `{p 0, ..., p (k - 1)}` induces a path without chords. -/
theorem IsPendantPath.adj_iff {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {p : ℕ → V} {k : ℕ} (h : IsPendantPath G p k) {a b : ℕ} (ha : a < k) (hb : b < k) :
    G.Adj (p a) (p b) ↔ a + 1 = b ∨ b + 1 = a := by
  classical
  constructor
  · suffices hlt : ∀ {u v : ℕ}, u < k → v < k → u < v → G.Adj (p u) (p v) → u + 1 = v by
      intro hadj
      rcases lt_trichotomy a b with hab | rfl | hba
      · exact Or.inl (hlt ha hb hab hadj)
      · exact False.elim (G.loopless.irrefl _ hadj)
      · exact Or.inr (hlt hb ha hba hadj.symm)
    intro u v hu hv huv hadj
    by_cases hu0 : u = 0
    · subst hu0
      have hk : 2 ≤ k := by omega
      have hmem : p v ∈ G.neighborFinset (p 0) := (G.mem_neighborFinset _ _).mpr hadj
      rw [h.neighborFinset_zero hk, Finset.mem_singleton] at hmem
      have hEq := h.injOn (by simp; omega) (by simp; omega) hmem
      omega
    · have hu_pos : 0 < u := Nat.pos_of_ne_zero hu0
      have hu1 : u + 1 < k := by omega
      have hmem : p v ∈ G.neighborFinset (p u) := (G.mem_neighborFinset _ _).mpr hadj
      rw [h.neighborFinset_interior hu_pos hu1, Finset.mem_insert,
        Finset.mem_singleton] at hmem
      rcases hmem with heq | heq
      · have hEq := h.injOn (by simp; omega) (by simp; omega) heq
        omega
      · have hEq := h.injOn (by simp; omega) (by simp; omega) heq
        omega
  · rintro (rfl | rfl)
    · exact h.adj_succ hb
    · exact (h.adj_succ ha).symm

/-- The induced subgraph on the vertices of a pendant path of length `k` is isomorphic to
`SimpleGraph.pathGraph k`. -/
noncomputable def IsPendantPath.induceIsoPathGraph {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] {p : ℕ → V} {k : ℕ} (h : IsPendantPath G p k) :
    SimpleGraph.pathGraph k ≃g G.induce (p '' Set.Iio k) where
  toFun a := ⟨p a.val, a.val, a.isLt, rfl⟩
  invFun v := ⟨Classical.choose v.2, (Classical.choose_spec v.2).1⟩
  left_inv a := by
    ext
    exact ((isPendantPath_iff G p k).mp h).2.1
      (Classical.choose_spec (⟨p a.val, a.val, a.isLt, rfl⟩ : ↥(p '' Set.Iio k)).2).1
      a.isLt
      (Classical.choose_spec (⟨p a.val, a.val, a.isLt, rfl⟩ : ↥(p '' Set.Iio k)).2).2
  right_inv v := by
    ext
    exact (Classical.choose_spec v.2).2
  map_rel_iff' {a b} := by
    simp only [SimpleGraph.induce_adj, SimpleGraph.pathGraph_adj]
    exact h.adj_iff a.isLt b.isLt

/-- In `kiteGraph r s` (`1 ≤ r`), the path vertices `Fin r` form a pendant path of length `r`. -/
theorem isPendantPath_kiteGraph {r s : ℕ} (hr : 1 ≤ r) :
    IsPendantPath (kiteGraph r s)
      (fun j ↦ if hj : j < r then Sum.inl ⟨j, hj⟩ else Sum.inl ⟨0, hr⟩) r := by
  classical
  let p : ℕ → Fin r ⊕ Fin (s - 1) :=
    fun j ↦ if hj : j < r then Sum.inl ⟨j, hj⟩ else Sum.inl ⟨0, hr⟩
  change IsPendantPath (kiteGraph r s) p r
  rw [isPendantPath_iff]
  have hp {j : ℕ} (hj : j < r) : p j = Sum.inl ⟨j, hj⟩ := by
    dsimp only [p]
    split_ifs
    rfl
  refine ⟨hr, ?_, ?_, ?_, ?_⟩
  · intro a ha b hb hab
    simp only [Set.mem_Iio] at ha hb
    rw [hp ha, hp hb] at hab
    simpa only [Sum.inl.injEq, Fin.ext_iff] using hab
  · intro j hj
    rw [hp (Nat.lt_of_succ_lt hj), hp hj, kiteGraph_adj_inl_inl, SimpleGraph.pathGraph_adj]
    exact Or.inl rfl
  · intro hr2
    have hnb : (kiteGraph r s).neighborFinset (p 0) = {p 1} := by
      ext y
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton, hp hr, hp hr2]
      rcases y with b | b
      · simp only [kiteGraph_adj_inl_inl, SimpleGraph.pathGraph_adj, Sum.inl.injEq,
          Fin.ext_iff]
        omega
      · simp only [kiteGraph_adj_inl_inr, reduceCtorEq, iff_false]
        omega
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, Finset.card_singleton]
  · intro j hj0 hj1
    have hjr : j < r := Nat.lt_of_succ_lt hj1
    have hnb : (kiteGraph r s).neighborFinset (p j) = {p (j - 1), p (j + 1)} := by
      ext y
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton,
        hp hjr, hp (show j - 1 < r by omega), hp hj1]
      rcases y with b | b
      · simp only [kiteGraph_adj_inl_inl, SimpleGraph.pathGraph_adj, Sum.inl.injEq,
          Fin.ext_iff]
        omega
      · simp only [kiteGraph_adj_inl_inr, reduceCtorEq, or_self, iff_false]
        omega
    have hne : p (j - 1) ≠ p (j + 1) := by
      rw [hp (show j - 1 < r by omega), hp hj1]
      simp only [ne_eq, Sum.inl.injEq, Fin.ext_iff]
      omega
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, Finset.card_pair hne]

end PendantPath

/-! ### 6. Multiplicative spectral-gap expanders -/

section Expander

/-- Positivity of the expansion parameter `ε`. -/
theorem IsEpsilonExpander.eps_pos {V : Type*} [Fintype V] {G : SimpleGraph V} {d : ℕ} {ε : ℝ}
    (h : IsEpsilonExpander G d ε) : 0 < ε := by
  rw [isEpsilonExpander_def] at h; exact h.1

/-- Upper bound `ε < 1` on the expansion parameter. -/
theorem IsEpsilonExpander.eps_lt_one {V : Type*} [Fintype V] {G : SimpleGraph V}
    {d : ℕ} {ε : ℝ} (h : IsEpsilonExpander G d ε) : ε < 1 := by
  rw [isEpsilonExpander_def] at h; exact h.2.1

/-- An `ε`-expander of parameter `d` is `d`-regular. -/
theorem IsEpsilonExpander.isRegularOfDegree {V : Type*} [Fintype V] {G : SimpleGraph V}
    [G.LocallyFinite] {d : ℕ} {ε : ℝ} (h : IsEpsilonExpander G d ε) :
    G.IsRegularOfDegree d :=
  (isEpsilonExpander_iff G d ε).mp h |>.2.2.1

/-- Lower bound on algebraic connectivity of an `ε`-expander. -/
theorem IsEpsilonExpander.algebraicConnectivity_ge {V : Type*} [Fintype V]
    {G : SimpleGraph V} {d : ℕ} {ε : ℝ} (h : IsEpsilonExpander G d ε) :
    ε * (d : ℝ) ≤ G.algebraicConnectivity := by
  rw [isEpsilonExpander_def] at h; exact h.2.2.2

/-- An `ε`-expander with positive degree `0 < d` has strictly positive algebraic
connectivity. -/
theorem IsEpsilonExpander.algebraicConnectivity_pos {V : Type*} [Fintype V]
    {G : SimpleGraph V} {d : ℕ} {ε : ℝ} (h : IsEpsilonExpander G d ε) (hd : 0 < d) :
    0 < G.algebraicConnectivity :=
  lt_of_lt_of_le (mul_pos h.eps_pos (Nat.cast_pos.mpr hd)) h.algebraicConnectivity_ge

/-- An `ε`-expander with positive degree `0 < d` has a nontrivial vertex set. -/
theorem IsEpsilonExpander.nontrivial {V : Type*} [Fintype V] {G : SimpleGraph V}
    {d : ℕ} {ε : ℝ} (h : IsEpsilonExpander G d ε) (hd : 0 < d) :
    Nontrivial V := by
  rw [← not_subsingleton_iff_nontrivial]
  intro _
  have hzero := SimpleGraph.algebraicConnectivity_of_subsingleton G
  have hpos := h.algebraicConnectivity_pos hd
  linarith

/-- An `ε`-expander with positive degree `0 < d` is connected. -/
theorem IsEpsilonExpander.connected {V : Type*} [Fintype V] {G : SimpleGraph V}
    {d : ℕ} {ε : ℝ} (h : IsEpsilonExpander G d ε) (hd : 0 < d) :
    G.Connected := by
  have : Nontrivial V := h.nontrivial hd
  exact (SimpleGraph.algebraicConnectivity_pos_iff_connected G).mp
    (h.algebraicConnectivity_pos hd)

end Expander

end Papers.arxiv_2107_14421

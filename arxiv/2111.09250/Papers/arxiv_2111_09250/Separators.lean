module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Jones, Aaron Potechin, Goutham
   Rajendran, Madhur Tulsiani, Jeff Xu, "Sum-of-Squares Lower Bounds for Sparse Independent
   Set", arXiv:2111.09250, https://arxiv.org/abs/2111.09250. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Papers.arxiv_2111_09250.RibbonsAndShapes
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.Menger

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# Vertex Separators, LMVS/RMVS Uniqueness, and Shape Separator Bounds

Section 5.2 (`norm-bounds-and-factoring.tex:212-239`) and separator edge lower bounds from
Section 6 (`psdness.tex:128-145, 1623-1629`, `well-conditioned-L.tex:78`) of `arXiv:2111.09250`:

- `IsVertexSep`, `mvsCard`, `IsMinVertexSep`, `mvsCard_eq_menger`: set-to-set vertex separators
  and Menger duality via `TauCeti.Combinatorics.SimpleGraph.Connectivity.Menger`.
- `reachableAvoiding`, `leftFrontier`, `rightFrontier`, `isVertexSep_leftFrontier`,
  `card_leftFrontier_ge_mvsCard`: reachability avoiding a separator and the frontier sets `L_S`,
  `R_S` (`appendix-norm-bounds.tex:64-65`, `psdness.tex:1623, 1706`).
- `mvs_pushLeft_isMVS`, `mvs_pushRight_isMVS`, `IsLeftmostMVS`, `IsRightmostMVS`,
  `exists_unique_lmvs`, `exists_unique_rmvs`, `lmvs`, `rmvs`: submodularity and unique existence
  of the leftmost and rightmost minimum vertex separators (`norm-bounds-and-factoring.tex:212-218`).
- `Shape.IsLeft`, `Shape.IsMiddle`, `Shape.IsRight`, `leftShape_ambiguous_counterexample`:
  canonical left/middle/right shapes (`norm-bounds-and-factoring.tex:220-239`).
- `middle_shape_edge_lower_bound` (`psdness.tex:128-145`) and `left_shape_edge_lower_bound`
  (`well-conditioned-L.tex:78`).
-/

public section

namespace Papers.arxiv_2111_09250

open Finset SimpleGraph

/-! ### Set-to-set vertex separators, Menger duality, and frontiers `L_S`, `R_S` -/

section Separators

variable {V : Type*}

/-- A vertex set `S` is a vertex separator between `A` and `B` in `G` iff every walk from a vertex
of `A` to a vertex of `B` meets `S` (`norm-bounds-and-factoring.tex:14-16`). -/
@[expose]
def IsVertexSep (G : SimpleGraph V) (A B S : Finset V) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, ∀ w : G.Walk a b, ∃ v ∈ w.support, v ∈ S

/-- `A` itself is always a vertex separator between `A` and `B`. -/
theorem isVertexSep_left (G : SimpleGraph V) (A B : Finset V) : IsVertexSep G A B A :=
  fun a ha _ _ w ↦ ⟨a, w.start_mem_support, ha⟩

/-- `B` itself is always a vertex separator between `A` and `B`. -/
theorem isVertexSep_right (G : SimpleGraph V) (A B : Finset V) : IsVertexSep G A B B :=
  fun _ _ b hb w ↦ ⟨b, w.end_mem_support, hb⟩

/-- Symmetry of vertex separators: `S` separates `A` from `B` iff `S` separates `B` from `A`. -/
theorem isVertexSep_comm {G : SimpleGraph V} {A B S : Finset V} :
    IsVertexSep G A B S ↔ IsVertexSep G B A S := by
  constructor
  · intro h b hb a ha w
    obtain ⟨v, hv, hvS⟩ := h a ha b hb w.reverse
    exact ⟨v, by simpa [SimpleGraph.Walk.support_reverse] using hv, hvS⟩
  · intro h a ha b hb w
    obtain ⟨v, hv, hvS⟩ := h b hb a ha w.reverse
    exact ⟨v, by simpa [SimpleGraph.Walk.support_reverse] using hv, hvS⟩

/-- Every separator between `A` and `B` contains `A ∩ B`. -/
theorem inter_subset_of_isVertexSep [DecidableEq V] {G : SimpleGraph V} {A B S : Finset V}
    (hS : IsVertexSep G A B S) : A ∩ B ⊆ S := by
  intro v hv
  obtain ⟨hvA, hvB⟩ := Finset.mem_inter.mp hv
  obtain ⟨x, hx, hxS⟩ := hS v hvA v hvB SimpleGraph.Walk.nil
  have : x = v := by simpa using hx
  rwa [← this]

/-- Monotonicity of `IsVertexSep` under adding vertices to `S`. -/
theorem isVertexSep_mono {G : SimpleGraph V} {A B S S' : Finset V}
    (hS : IsVertexSep G A B S) (hsub : S ⊆ S') : IsVertexSep G A B S' :=
  fun a ha b hb w ↦ let ⟨v, hv, hvS⟩ := hS a ha b hb w; ⟨v, hv, hsub hvS⟩

/-- Helper: given any walk `w` from `a` to `b` whose support meets `S`, there is a first vertex
`s ∈ S` along `w` such that the prefix `a ↝ s` has all earlier vertices outside `S`. -/
theorem walk_first_hit {G : SimpleGraph V} {S : Finset V} {a b : V} (w : G.Walk a b)
    (hhit : ∃ v ∈ w.support, v ∈ S) :
    ∃ s ∈ S, ∃ (p : G.Walk a s) (q : G.Walk s b),
      (∀ x ∈ p.support, x ≠ s → x ∉ S) ∧ (∀ x ∈ p.support, x ∈ w.support) ∧
      (∀ x ∈ q.support, x ∈ w.support) := by
  induction w with
  | @nil u =>
    obtain ⟨v, hv, hvS⟩ := hhit
    have hvEq : v = u := by simpa using hv
    subst hvEq
    exact ⟨v, hvS, SimpleGraph.Walk.nil, SimpleGraph.Walk.nil,
      fun x hx hne ↦ (hne (by simpa using hx)).elim, fun _ hx ↦ hx, fun _ hx ↦ hx⟩
  | @cons a b c hab w' ih =>
    by_cases haS : a ∈ S
    · exact ⟨a, haS, SimpleGraph.Walk.nil, SimpleGraph.Walk.cons hab w',
        fun x hx hne ↦ (hne (by simpa using hx)).elim,
        fun x hx ↦ by simp [show x = a by simpa using hx],
        fun _ hx ↦ hx⟩
    · have hhit' : ∃ v ∈ w'.support, v ∈ S := by
        obtain ⟨v, hv, hvS⟩ := hhit
        rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hv
        rcases hv with rfl | hv
        · exact (haS hvS).elim
        · exact ⟨v, hv, hvS⟩
      obtain ⟨s, hsS, p, q, hp_av, hp_sub, hq_sub⟩ := ih hhit'
      refine ⟨s, hsS, SimpleGraph.Walk.cons hab p, q, ?_, ?_, ?_⟩
      · intro x hx hne
        rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact haS
        · exact hp_av x hx hne
      · intro x hx
        rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hx ⊢
        rcases hx with rfl | hx
        · exact Or.inl rfl
        · exact Or.inr (hp_sub x hx)
      · intro x hx
        rw [SimpleGraph.Walk.support_cons, List.mem_cons]
        exact Or.inr (hq_sub x hx)

/-- Left frontier `L_S` of a separator `S` relative to `A` (`appendix-norm-bounds.tex:64`):
vertices `s ∈ S` reachable from `A` by a walk whose vertices other than `s` lie outside `S`. -/
noncomputable def leftFrontier (G : SimpleGraph V) (A S : Finset V) : Finset V := by
  classical
  exact S.filter fun s ↦ ∃ a ∈ A, ∃ w : G.Walk a s, ∀ x ∈ w.support, x ≠ s → x ∉ S

/-- Membership characterization for `leftFrontier`. -/
theorem mem_leftFrontier {G : SimpleGraph V} {A S : Finset V} {s : V} :
    s ∈ leftFrontier G A S ↔
      s ∈ S ∧ ∃ a ∈ A, ∃ w : G.Walk a s, ∀ x ∈ w.support, x ≠ s → x ∉ S := by
  classical
  simp [leftFrontier]

/-- Right frontier `R_S` of a separator `S` relative to `B` (`appendix-norm-bounds.tex:65`). -/
noncomputable def rightFrontier (G : SimpleGraph V) (B S : Finset V) : Finset V :=
  leftFrontier G B S

/-- `leftFrontier G A S ⊆ S`. -/
theorem leftFrontier_subset (G : SimpleGraph V) (A S : Finset V) :
    leftFrontier G A S ⊆ S := by
  classical
  exact Finset.filter_subset _ _

/-- **Claim (`psdness.tex:1623`, `psdness.tex:1706`)**: if `S` is a vertex separator between `A`
and `B`, then `leftFrontier G A S` is also a vertex separator between `A` and `B`. -/
theorem isVertexSep_leftFrontier {G : SimpleGraph V} {A B S : Finset V}
    (hS : IsVertexSep G A B S) : IsVertexSep G A B (leftFrontier G A S) := by
  classical
  intro a ha b hb w
  obtain ⟨s, hsS, p, _, hp_av, hp_sub, _⟩ := walk_first_hit w (hS a ha b hb w)
  refine ⟨s, hp_sub s p.end_mem_support, ?_⟩
  simp only [leftFrontier, Finset.mem_filter]
  exact ⟨hsS, a, ha, p, hp_av⟩

/-- Symmetrically, `rightFrontier G B S` is also a vertex separator between `A` and `B`. -/
theorem isVertexSep_rightFrontier {G : SimpleGraph V} {A B S : Finset V}
    (hS : IsVertexSep G A B S) : IsVertexSep G A B (rightFrontier G B S) :=
  isVertexSep_comm.mp (isVertexSep_leftFrontier (isVertexSep_comm.mp hS))

/-- Existence of a minimum-size vertex separator cardinality. -/
private lemma exists_sep_card (G : SimpleGraph V) (A B : Finset V) :
    ∃ k : ℕ, ∃ S : Finset V, IsVertexSep G A B S ∧ S.card = k :=
  ⟨A.card, A, isVertexSep_left G A B, rfl⟩

/-- Cardinality of a minimum vertex separator between `A` and `B` in `G`. -/
noncomputable def mvsCard (G : SimpleGraph V) (A B : Finset V) : ℕ := by
  classical
  exact Nat.find (exists_sep_card G A B)

/-- A vertex set `S` is a minimum vertex separator (MVS) between `A` and `B` iff it is a separator
of minimum possible size `mvsCard G A B` (`norm-bounds-and-factoring.tex:213`). -/
@[expose]
def IsMinVertexSep (G : SimpleGraph V) (A B S : Finset V) : Prop :=
  IsVertexSep G A B S ∧ S.card = mvsCard G A B

/-- Characterization of `IsMinVertexSep`. -/
theorem isMinVertexSep_iff (G : SimpleGraph V) (A B S : Finset V) :
    IsMinVertexSep G A B S ↔ IsVertexSep G A B S ∧ S.card = mvsCard G A B := Iff.rfl

/-- Every separator has size at least `mvsCard G A B`. -/
theorem mvsCard_le_card {G : SimpleGraph V} {A B S : Finset V} (hS : IsVertexSep G A B S) :
    mvsCard G A B ≤ S.card := by
  classical
  exact Nat.find_min' (exists_sep_card G A B) ⟨S, hS, rfl⟩

/-- At least one minimum vertex separator exists. -/
theorem exists_mvs (G : SimpleGraph V) (A B : Finset V) :
    ∃ S : Finset V, IsMinVertexSep G A B S := by
  classical
  exact Nat.find_spec (exists_sep_card G A B)

/-- `mvsCard G A B = mvsCard G B A`. -/
theorem mvsCard_comm (G : SimpleGraph V) (A B : Finset V) :
    mvsCard G A B = mvsCard G B A := by
  apply le_antisymm
  · obtain ⟨S, hS, hSc⟩ := exists_mvs G B A
    exact (mvsCard_le_card (isVertexSep_comm.mp hS)).trans_eq hSc
  · obtain ⟨S, hS, hSc⟩ := exists_mvs G A B
    exact (mvsCard_le_card (isVertexSep_comm.mp hS)).trans_eq hSc

/-- `mvsCard G A B ≤ A.card` and `mvsCard G A B ≤ B.card`. -/
theorem mvsCard_le_left (G : SimpleGraph V) (A B : Finset V) : mvsCard G A B ≤ A.card :=
  mvsCard_le_card (isVertexSep_left G A B)

theorem mvsCard_le_right (G : SimpleGraph V) (A B : Finset V) : mvsCard G A B ≤ B.card :=
  mvsCard_le_card (isVertexSep_right G A B)

/-- Hence `|L_S| ≥ mvsCard G A B` and `|R_S| ≥ mvsCard G A B` for every separator `S`. -/
theorem card_leftFrontier_ge_mvsCard {G : SimpleGraph V} {A B S : Finset V}
    (hS : IsVertexSep G A B S) : mvsCard G A B ≤ (leftFrontier G A S).card :=
  mvsCard_le_card (isVertexSep_leftFrontier hS)

theorem card_rightFrontier_ge_mvsCard {G : SimpleGraph V} {A B S : Finset V}
    (hS : IsVertexSep G A B S) : mvsCard G A B ≤ (rightFrontier G B S).card :=
  mvsCard_le_card (isVertexSep_rightFrontier hS)

/-- **Menger duality for `mvsCard`**: there exist `k = mvsCard G A B` pairwise vertex-disjoint
paths from `A` to `B` whose internal vertices lie outside `A ∪ B`. -/
theorem mvsCard_eq_menger [Finite V] (G : SimpleGraph V) (A B : Finset V) :
    ∃ (a b : Fin (mvsCard G A B) → V) (P : ∀ i, G.Walk (a i) (b i)),
      (∀ i, a i ∈ A) ∧ (∀ i, b i ∈ B) ∧ (∀ i, (P i).IsPath) ∧
      (∀ i, ∀ v ∈ (P i).support, v ≠ a i → v ≠ b i → v ∉ A ∧ v ∉ B) ∧
      Pairwise fun i j ↦ (P i).support.Disjoint (P j).support := by
  classical
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨k, a, b, P, X, ha, hb, hP, hint, hdisj, hX, hk⟩ :=
    SimpleGraph.exists_paths_setSeparator_card_eq (G := G) A B
  have hle : mvsCard G A B ≤ k := hk ▸ mvsCard_le_card hX
  obtain ⟨S, hS, hSc⟩ := exists_mvs G A B
  have hge : k ≤ mvsCard G A B := by
    have := SimpleGraph.card_le_card_of_forall_exists_mem_support ha hb hdisj hS
    simpa [hSc] using this
  have heq : k = mvsCard G A B := le_antisymm hge hle
  subst heq
  exact ⟨a, b, P, ha, hb, hP, hint, hdisj⟩

section FiniteSeparators

variable [Fintype V]

/-- Vertices reachable from `A` in `G` by a walk avoiding `S`. -/
noncomputable def reachableAvoiding (G : SimpleGraph V) (A S : Finset V) : Finset V := by
  classical
  exact Finset.univ.filter fun v ↦
    ∃ a ∈ A, ∃ w : G.Walk a v, ∀ x ∈ w.support, x ∉ S

/-- Membership characterization for `reachableAvoiding`. -/
theorem mem_reachableAvoiding {G : SimpleGraph V} {A S : Finset V} {v : V} :
    v ∈ reachableAvoiding G A S ↔ ∃ a ∈ A, ∃ w : G.Walk a v, ∀ x ∈ w.support, x ∉ S := by
  classical
  simp [reachableAvoiding]

/-- Every vertex in `reachableAvoiding G A S` lies outside `S`. -/
theorem notMem_of_mem_reachableAvoiding {G : SimpleGraph V} {A S : Finset V} {v : V}
    (hv : v ∈ reachableAvoiding G A S) : v ∉ S := by
  obtain ⟨_, _, w, hw⟩ := mem_reachableAvoiding.mp hv
  exact hw v w.end_mem_support

/-- `A \ S ⊆ reachableAvoiding G A S`. -/
theorem sdiff_subset_reachableAvoiding [DecidableEq V] (G : SimpleGraph V) (A S : Finset V) :
    A \ S ⊆ reachableAvoiding G A S := by
  intro a ha
  rw [Finset.mem_sdiff] at ha
  exact mem_reachableAvoiding.mpr ⟨a, ha.1, SimpleGraph.Walk.nil, fun x hx ↦ by
    have hxa : x = a := by simpa using hx
    exact hxa ▸ ha.2⟩

/-- `reachableAvoiding G A S` is closed under adjacency outside `S`. -/
theorem mem_reachableAvoiding_of_adj {G : SimpleGraph V} {A S : Finset V} {u v : V}
    (hu : u ∈ reachableAvoiding G A S) (huv : G.Adj u v) (hvS : v ∉ S) :
    v ∈ reachableAvoiding G A S := by
  obtain ⟨a, ha, w, hw⟩ := mem_reachableAvoiding.mp hu
  refine mem_reachableAvoiding.mpr ⟨a, ha, w.concat huv, fun x hx ↦ ?_⟩
  rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hx
  rcases hx with hx | rfl
  · exact hw x hx
  · exact hvS

/-- If `S` separates `A` from `B`, then `reachableAvoiding G A S` is disjoint from `B`. -/
theorem disjoint_reachableAvoiding_of_isVertexSep {G : SimpleGraph V} {A B S : Finset V}
    (hS : IsVertexSep G A B S) : Disjoint (reachableAvoiding G A S) B := by
  rw [Finset.disjoint_left]
  intro b hbR hbB
  obtain ⟨a, ha, w, hw⟩ := mem_reachableAvoiding.mp hbR
  obtain ⟨x, hx, hxS⟩ := hS a ha b hbB w
  exact hw x hx hxS

/-! ### Submodularity and unique existence of LMVS and RMVS -/

section SubmodularPush

variable [DecidableEq V]

/-- Left push of two separators `S₁, S₂`:
`S_L = (S₁ ∩ reachableAvoiding G A S₂) ∪ (S₂ ∩ reachableAvoiding G A S₁) ∪ (S₁ ∩ S₂)`. -/
noncomputable def pushLeftSep (G : SimpleGraph V) (A S₁ S₂ : Finset V) : Finset V :=
  (S₁ ∩ reachableAvoiding G A S₂) ∪ (S₂ ∩ reachableAvoiding G A S₁) ∪ (S₁ ∩ S₂)

/-- Right push of two separators `S₁, S₂`:
`S_R = (S₁ \ reachableAvoiding G A S₂) ∪ (S₂ \ reachableAvoiding G A S₁)`. -/
noncomputable def pushRightSep (G : SimpleGraph V) (A S₁ S₂ : Finset V) : Finset V :=
  (S₁ \ reachableAvoiding G A S₂) ∪ (S₂ \ reachableAvoiding G A S₁)

/-- `pushLeftSep` and `pushRightSep` preserve total cardinality:
`|S_L| + |S_R| = |S₁| + |S₂|`. -/
theorem card_pushLeftSep_add_pushRightSep (G : SimpleGraph V) (A S₁ S₂ : Finset V) :
    (pushLeftSep G A S₁ S₂).card + (pushRightSep G A S₁ S₂).card = S₁.card + S₂.card := by
  have hunion : pushLeftSep G A S₁ S₂ ∪ pushRightSep G A S₁ S₂ = S₁ ∪ S₂ := by
    ext v
    simp only [pushLeftSep, pushRightSep, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have hinter : pushLeftSep G A S₁ S₂ ∩ pushRightSep G A S₁ S₂ = S₁ ∩ S₂ := by
    ext v
    simp only [pushLeftSep, pushRightSep, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro ⟨(⟨h1, hR2⟩ | ⟨h2, hR1⟩) | ⟨h1, h2⟩, ⟨h1', hnR2⟩ | ⟨h2', hnR1⟩⟩
      · exact (hnR2 hR2).elim
      · exact ⟨h1, h2'⟩
      · exact ⟨h1', h2⟩
      · exact (hnR1 hR1).elim
      · exact ⟨h1, h2⟩
      · exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨Or.inr ⟨h1, h2⟩, Or.inl ⟨h1, fun hR2 ↦ notMem_of_mem_reachableAvoiding hR2 h2⟩⟩
  rw [← Finset.card_union_add_card_inter, hunion, hinter, Finset.card_union_add_card_inter]

/-- `pushLeftSep G A S₁ S₂` is a vertex separator between `A` and `B`. -/
theorem isVertexSep_pushLeftSep {G : SimpleGraph V} {A B S₁ S₂ : Finset V}
    (hS₁ : IsVertexSep G A B S₁) (_hS₂ : IsVertexSep G A B S₂) :
    IsVertexSep G A B (pushLeftSep G A S₁ S₂) := by
  intro a ha b hb w
  have hhit : ∃ v ∈ w.support, v ∈ S₁ ∪ S₂ := by
    obtain ⟨v, hv, hv1⟩ := hS₁ a ha b hb w
    exact ⟨v, hv, Finset.mem_union_left _ hv1⟩
  obtain ⟨s, hsU, p, _, hp_av, hp_sub, _⟩ := walk_first_hit w hhit
  refine ⟨s, hp_sub s p.end_mem_support, ?_⟩
  simp only [pushLeftSep, Finset.mem_union, Finset.mem_inter]
  by_cases h1 : s ∈ S₁ <;> by_cases h2 : s ∈ S₂
  · exact Or.inr ⟨h1, h2⟩
  · refine Or.inl (Or.inl ⟨h1, mem_reachableAvoiding.mpr ⟨a, ha, p, fun x hx ↦ ?_⟩⟩)
    by_cases hxs : x = s
    · exact hxs ▸ h2
    · exact fun hx2 ↦ hp_av x hx hxs (Finset.mem_union_right _ hx2)
  · refine Or.inl (Or.inr ⟨h2, mem_reachableAvoiding.mpr ⟨a, ha, p, fun x hx ↦ ?_⟩⟩)
    by_cases hxs : x = s
    · exact hxs ▸ h1
    · exact fun hx1 ↦ hp_av x hx hxs (Finset.mem_union_left _ hx1)
  · exact (Finset.mem_union.mp hsU).elim (fun h ↦ (h1 h).elim) (fun h ↦ (h2 h).elim)

/-- `pushRightSep G A S₁ S₂` is a vertex separator between `A` and `B`. -/
theorem isVertexSep_pushRightSep {G : SimpleGraph V} {A B S₁ S₂ : Finset V}
    (hS₁ : IsVertexSep G A B S₁) (hS₂ : IsVertexSep G A B S₂) :
    IsVertexSep G A B (pushRightSep G A S₁ S₂) := by
  intro a ha b hb w
  have hhit : ∃ v ∈ w.reverse.support, v ∈ S₁ ∪ S₂ := by
    obtain ⟨v, hv, hv1⟩ := hS₁ a ha b hb w
    exact ⟨v, by simpa [SimpleGraph.Walk.support_reverse] using hv, Finset.mem_union_left _ hv1⟩
  obtain ⟨s, hsU, p, _, hp_av, hp_sub, _⟩ := walk_first_hit w.reverse hhit
  have hs_w : s ∈ w.support := by
    have := hp_sub s p.end_mem_support
    simpa [SimpleGraph.Walk.support_reverse] using this
  refine ⟨s, hs_w, ?_⟩
  simp only [pushRightSep, Finset.mem_union, Finset.mem_sdiff]
  rcases Finset.mem_union.mp hsU with hs1 | hs2
  · refine Or.inl ⟨hs1, fun hsR2 ↦ ?_⟩
    obtain ⟨a', ha', p', hp'⟩ := mem_reachableAvoiding.mp hsR2
    obtain ⟨x, hx, hx2⟩ := hS₂ a' ha' b hb (p'.append p.reverse)
    rw [SimpleGraph.Walk.support_append, List.mem_append] at hx
    rcases hx with hx1 | hx2'
    · exact hp' x hx1 hx2
    · have hx2'' : x ∈ p.reverse.support := List.mem_of_mem_tail hx2'
      rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hx2''
      by_cases hxs : x = s
      · exact notMem_of_mem_reachableAvoiding hsR2 (hxs ▸ hx2)
      · exact hp_av x hx2'' hxs (Finset.mem_union_right _ hx2)
  · refine Or.inr ⟨hs2, fun hsR1 ↦ ?_⟩
    obtain ⟨a', ha', p', hp'⟩ := mem_reachableAvoiding.mp hsR1
    obtain ⟨x, hx, hx1⟩ := hS₁ a' ha' b hb (p'.append p.reverse)
    rw [SimpleGraph.Walk.support_append, List.mem_append] at hx
    rcases hx with hx1' | hx2'
    · exact hp' x hx1' hx1
    · have hx2'' : x ∈ p.reverse.support := List.mem_of_mem_tail hx2'
      rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hx2''
      by_cases hxs : x = s
      · exact notMem_of_mem_reachableAvoiding hsR1 (hxs ▸ hx1)
      · exact hp_av x hx2'' hxs (Finset.mem_union_left _ hx1)

/-- If `S₁, S₂` are MVSs, then `pushLeftSep` and `pushRightSep` are both MVSs. -/
theorem mvs_pushLeft_isMVS {G : SimpleGraph V} {A B S₁ S₂ : Finset V}
    (h1 : IsMinVertexSep G A B S₁) (h2 : IsMinVertexSep G A B S₂) :
    IsMinVertexSep G A B (pushLeftSep G A S₁ S₂) := by
  have hLsep := isVertexSep_pushLeftSep h1.1 h2.1
  have hRsep := isVertexSep_pushRightSep h1.1 h2.1
  have hLge := mvsCard_le_card hLsep
  have hRge := mvsCard_le_card hRsep
  have hsum := card_pushLeftSep_add_pushRightSep G A S₁ S₂
  rw [h1.2, h2.2] at hsum
  exact ⟨hLsep, by omega⟩

theorem mvs_pushRight_isMVS {G : SimpleGraph V} {A B S₁ S₂ : Finset V}
    (h1 : IsMinVertexSep G A B S₁) (h2 : IsMinVertexSep G A B S₂) :
    IsMinVertexSep G A B (pushRightSep G A S₁ S₂) := by
  have hLsep := isVertexSep_pushLeftSep h1.1 h2.1
  have hRsep := isVertexSep_pushRightSep h1.1 h2.1
  have hLge := mvsCard_le_card hLsep
  have hRge := mvsCard_le_card hRsep
  have hsum := card_pushLeftSep_add_pushRightSep G A S₁ S₂
  rw [h1.2, h2.2] at hsum
  exact ⟨hRsep, by omega⟩

/-- `pushLeftSep` separates `A` from both `S₁` and `S₂`. -/
theorem pushLeftSep_separates_both (G : SimpleGraph V) (A S₁ S₂ : Finset V) :
    IsVertexSep G A S₁ (pushLeftSep G A S₁ S₂) ∧ IsVertexSep G A S₂ (pushLeftSep G A S₁ S₂) := by
  have haux : ∀ X Y : Finset V,
      IsVertexSep G A X (pushLeftSep G A X Y) := by
    intro X Y a ha x hx w
    have hhit : ∃ v ∈ w.support, v ∈ X ∪ Y :=
      ⟨x, w.end_mem_support, Finset.mem_union_left _ hx⟩
    obtain ⟨s, hsU, p, _, hp_av, hp_sub, _⟩ := walk_first_hit w hhit
    refine ⟨s, hp_sub s p.end_mem_support, ?_⟩
    simp only [pushLeftSep, Finset.mem_union, Finset.mem_inter]
    by_cases h1 : s ∈ X <;> by_cases h2 : s ∈ Y
    · exact Or.inr ⟨h1, h2⟩
    · refine Or.inl (Or.inl ⟨h1, mem_reachableAvoiding.mpr ⟨a, ha, p, fun z hz ↦ ?_⟩⟩)
      by_cases hzs : z = s
      · exact hzs ▸ h2
      · exact fun hz2 ↦ hp_av z hz hzs (Finset.mem_union_right _ hz2)
    · refine Or.inl (Or.inr ⟨h2, mem_reachableAvoiding.mpr ⟨a, ha, p, fun z hz ↦ ?_⟩⟩)
      by_cases hzs : z = s
      · exact hzs ▸ h1
      · exact fun hz1 ↦ hp_av z hz hzs (Finset.mem_union_left _ hz1)
    · exact (Finset.mem_union.mp hsU).elim (fun h ↦ (h1 h).elim) (fun h ↦ (h2 h).elim)
  refine ⟨haux S₁ S₂, ?_⟩
  have hcomm : pushLeftSep G A S₂ S₁ = pushLeftSep G A S₁ S₂ := by
    ext v; simp only [pushLeftSep, Finset.mem_union, Finset.mem_inter]; tauto
  rw [← hcomm]
  exact haux S₂ S₁

end SubmodularPush

end FiniteSeparators

/-- **Definition (`norm-bounds-and-factoring.tex:214-215`)**:
`S` is the leftmost minimum vertex separator (LMVS) between `A` and `B` iff `S` is an MVS and `S`
separates `A` from every MVS `S'`. -/
@[expose]
def IsLeftmostMVS (G : SimpleGraph V) (A B S : Finset V) : Prop :=
  IsMinVertexSep G A B S ∧ ∀ S' : Finset V, IsMinVertexSep G A B S' → IsVertexSep G A S' S

/-- Characterization of `IsLeftmostMVS`. -/
theorem isLeftmostMVS_iff (G : SimpleGraph V) (A B S : Finset V) :
    IsLeftmostMVS G A B S ↔
      IsMinVertexSep G A B S ∧ ∀ S' : Finset V, IsMinVertexSep G A B S' → IsVertexSep G A S' S :=
  Iff.rfl

/-- **Definition (`norm-bounds-and-factoring.tex:216`)**:
`S` is the rightmost minimum vertex separator (RMVS) between `A` and `B` iff `S` is the LMVS
between `B` and `A`. -/
@[expose]
def IsRightmostMVS (G : SimpleGraph V) (A B S : Finset V) : Prop :=
  IsLeftmostMVS G B A S

/-- Every vertex of an MVS `S` is reachable from `A` without passing through any other vertex of
`S` (i.e., `leftFrontier G A S = S`). -/
theorem leftFrontier_eq_self_of_isMVS {G : SimpleGraph V} {A B S : Finset V}
    (hS : IsMinVertexSep G A B S) : leftFrontier G A S = S := by
  have hsub := leftFrontier_subset G A S
  have hge := card_leftFrontier_ge_mvsCard hS.1
  exact Finset.eq_of_subset_of_card_le hsub (by rw [hS.2]; exact hge)

/-- Helper: `S₁ ⊆ S₂` whenever `S₁, S₂` are both leftmost MVSs. -/
private lemma subset_of_isLeftmostMVS {G : SimpleGraph V} {A B S₁ S₂ : Finset V}
    (h1 : IsLeftmostMVS G A B S₁) (h2 : IsLeftmostMVS G A B S₂) : S₁ ⊆ S₂ := by
  intro s hs1
  have hL := leftFrontier_eq_self_of_isMVS h1.1
  rw [← hL] at hs1
  classical
  simp only [leftFrontier, Finset.mem_filter] at hs1
  obtain ⟨hs1', a, ha, w, hw⟩ := hs1
  set w₀ := w.toPath.1
  have hw₀_path : w₀.IsPath := w.toPath.2
  have hw₀_av : ∀ x ∈ w₀.support, x ≠ s → x ∉ S₁ :=
    fun x hx hne ↦ hw x (SimpleGraph.Walk.support_toPath_subset_support w hx) hne
  obtain ⟨x, hx, hx2⟩ := h2.2 S₁ h1.1 a ha s hs1' w₀
  by_contra hsnot2
  have hxs : x ≠ s := fun h ↦ hsnot2 (h ▸ hx2)
  let p := w₀.takeUntil x hx
  have hp_sub : ∀ z ∈ p.support, z ∈ w₀.support :=
    fun z hz ↦ SimpleGraph.Walk.support_takeUntil_subset_support w₀ hx hz
  have hs_not_p : s ∉ p.support := by
    intro hsp
    have hnd : w₀.support.Nodup := hw₀_path.support_nodup
    have hsplit := SimpleGraph.Walk.take_spec w₀ hx
    have hsupp : w₀.support = p.support ++ (w₀.dropUntil x hx).support.tail := by
      have h1 := congrArg SimpleGraph.Walk.support hsplit
      rw [SimpleGraph.Walk.support_append] at h1
      exact h1.symm
    rw [hsupp] at hnd
    have hs_in_tail : s ∈ (w₀.dropUntil x hx).support.tail := by
      cases hd : w₀.dropUntil x hx with
      | nil => exact (hxs rfl).elim
      | cons _ w' =>
        simp only [SimpleGraph.Walk.support_cons, List.tail_cons]
        exact w'.end_mem_support
    exact (List.nodup_append.mp hnd).2.2 s hsp s hs_in_tail rfl
  obtain ⟨z, hz, hz1⟩ := h1.2 S₂ h2.1 a ha x hx2 p
  have hzs : z ≠ s := fun h ↦ hs_not_p (h ▸ hz)
  exact hw₀_av z (hp_sub z hz) hzs hz1

/-- **Uniqueness of the LMVS (`norm-bounds-and-factoring.tex:218`)**:
two leftmost MVSs between `A` and `B` are equal. -/
theorem eq_of_isLeftmostMVS {G : SimpleGraph V} {A B S₁ S₂ : Finset V}
    (h1 : IsLeftmostMVS G A B S₁) (h2 : IsLeftmostMVS G A B S₂) : S₁ = S₂ :=
  Finset.eq_of_subset_of_card_le (subset_of_isLeftmostMVS h1 h2) (by rw [h1.1.2, h2.1.2])

/-- **Existence and uniqueness of the LMVS (`norm-bounds-and-factoring.tex:218`)**:
between any `A, B ⊆ V`, there is a unique leftmost minimum vertex separator. -/
theorem exists_unique_lmvs [Finite V] (G : SimpleGraph V) (A B : Finset V) :
    ∃! S : Finset V, IsLeftmostMVS G A B S := by
  classical
  have : Fintype V := Fintype.ofFinite V
  -- Choose an MVS `S` minimizing `(reachableAvoiding G A S).card`
  let MVSs : Finset (Finset V) := Finset.univ.filter (IsMinVertexSep G A B)
  have hne : MVSs.Nonempty := by
    obtain ⟨S, hS⟩ := exists_mvs G A B
    exact ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS⟩⟩
  obtain ⟨S, hSM, hSmin⟩ :=
    Finset.exists_min_image MVSs (fun X ↦ (reachableAvoiding G A X).card) hne
  have hSmvs : IsMinVertexSep G A B S := (Finset.mem_filter.mp hSM).2
  have hSleft : IsLeftmostMVS G A B S := by
    refine ⟨hSmvs, fun S' hS' ↦ ?_⟩
    let SL := pushLeftSep G A S S'
    have hSLmvs : IsMinVertexSep G A B SL := mvs_pushLeft_isMVS hSmvs hS'
    have hSL_sub : reachableAvoiding G A SL ⊆ reachableAvoiding G A S := by
      intro v hv
      obtain ⟨a, ha, w, hw⟩ := mem_reachableAvoiding.mp hv
      refine mem_reachableAvoiding.mpr ⟨a, ha, w, fun x hx hxS ↦ ?_⟩
      -- If `w` hit `S`, then `pushLeftSep_separates_both` says `w` must hit `SL`!
      obtain ⟨y, hy, hySL⟩ := (pushLeftSep_separates_both G A S S').1 a ha x hxS
        (w.takeUntil x hx)
      exact hw y (SimpleGraph.Walk.support_takeUntil_subset_support w hx hy) hySL
    have hSL_eq_reach : reachableAvoiding G A SL = reachableAvoiding G A S := by
      apply Finset.eq_of_subset_of_card_le hSL_sub
      exact hSmin SL (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSLmvs⟩)
    -- Show `SL = S`: every `s ∈ S` is in `leftFrontier G A S`, so `s ∉ S \ SL`
    have hSL_eq : SL = S := by
      have hdisj : Disjoint SL (reachableAvoiding G A S) := by
        rw [← hSL_eq_reach, Finset.disjoint_left]
        exact fun x hxSL hxR ↦ notMem_of_mem_reachableAvoiding hxR hxSL
      have hsub : SL ⊆ S := by
        intro x hxSL
        have hx := hxSL
        simp only [SL, pushLeftSep, Finset.mem_union, Finset.mem_inter] at hx
        rcases hx with (⟨hxS, _⟩ | ⟨_, hxRS⟩) | ⟨hxS, _⟩
        · exact hxS
        · exact (Finset.disjoint_left.mp hdisj hxSL hxRS).elim
        · exact hxS
      exact Finset.eq_of_subset_of_card_le hsub (by rw [hSLmvs.2, hSmvs.2])
    rw [← hSL_eq]
    exact (pushLeftSep_separates_both G A S S').2
  refine ⟨S, hSleft, fun T hT ↦ ?_⟩
  exact Finset.eq_of_subset_of_card_le (subset_of_isLeftmostMVS hT hSleft)
    (by rw [hT.1.2, hSleft.1.2])

/-- **Existence and uniqueness of the RMVS (`norm-bounds-and-factoring.tex:218`)**. -/
theorem exists_unique_rmvs [Finite V] (G : SimpleGraph V) (A B : Finset V) :
    ∃! S : Finset V, IsRightmostMVS G A B S :=
  exists_unique_lmvs G B A

/-- The unique leftmost minimum vertex separator between `A` and `B` in `G`. -/
noncomputable def lmvs [Finite V] (G : SimpleGraph V) (A B : Finset V) : Finset V :=
  (exists_unique_lmvs G A B).choose

/-- Specification of `lmvs`. -/
theorem isLeftmostMVS_lmvs [Finite V] (G : SimpleGraph V) (A B : Finset V) :
    IsLeftmostMVS G A B (lmvs G A B) :=
  (exists_unique_lmvs G A B).choose_spec.1

/-- Uniqueness characterization of `lmvs`. -/
theorem eq_lmvs_of_isLeftmostMVS [Finite V] {G : SimpleGraph V} {A B S : Finset V}
    (hS : IsLeftmostMVS G A B S) : S = lmvs G A B :=
  (exists_unique_lmvs G A B).choose_spec.2 S hS

/-- The unique rightmost minimum vertex separator between `A` and `B` in `G`. -/
noncomputable def rmvs [Finite V] (G : SimpleGraph V) (A B : Finset V) : Finset V :=
  lmvs G B A

/-- Characterization of `rmvs` as `lmvs` with swapped endpoints. -/
@[simp]
theorem rmvs_eq_lmvs [Finite V] (G : SimpleGraph V) (A B : Finset V) :
    rmvs G A B = lmvs G B A := by
  simp [rmvs]

/-- Specification of `rmvs`. -/
theorem isRightmostMVS_rmvs [Finite V] (G : SimpleGraph V) (A B : Finset V) :
    IsRightmostMVS G A B (rmvs G A B) :=
  isLeftmostMVS_lmvs G B A

/-- Uniqueness characterization of `rmvs`. -/
theorem eq_rmvs_of_isRightmostMVS [Finite V] {G : SimpleGraph V} {A B S : Finset V}
    (hS : IsRightmostMVS G A B S) : S = rmvs G A B :=
  eq_lmvs_of_isLeftmostMVS hS

/-! ### Left, middle, and right shapes & ribbons (`norm-bounds-and-factoring.tex:220-270`) -/

section EdgesOutside

variable [Fintype V]

/-- Edges of a simple graph `G` with both endpoints inside `S` (as a finset of `Sym2 V`). -/
noncomputable def inducedEdges (G : SimpleGraph V) (S : Finset V) : Finset (Sym2 V) := by
  classical
  exact Finset.univ.filter fun e ↦ e ∈ G.edgeSet ∧ ∀ v ∈ e, v ∈ S

/-- Edges of a simple graph `G` with at least one endpoint outside `S` (as a finset of `Sym2 V`). -/
noncomputable def edgesOutside (G : SimpleGraph V) (S : Finset V) : Finset (Sym2 V) := by
  classical
  exact Finset.univ.filter fun e ↦ e ∈ G.edgeSet ∧ ¬ ∀ v ∈ e, v ∈ S

/-- Membership characterization for `edgesOutside`. -/
theorem mem_edgesOutside {G : SimpleGraph V} {S : Finset V} {e : Sym2 V} :
    e ∈ edgesOutside G S ↔ e ∈ G.edgeSet ∧ ¬ ∀ v ∈ e, v ∈ S := by
  classical
  simp [edgesOutside]

/-- **BFS edge lower bound**: if every vertex in `V \ S` is reachable from `S` in `G`, then
the number of edges of `G` with at least one endpoint outside `S` is at least `|V \ S|`. -/
theorem card_edges_outside_ge_card_compl [DecidableEq V] (G : SimpleGraph V) (S : Finset V)
    (hreach : ∀ v : V, v ∉ S → ∃ s ∈ S, G.Reachable v s) :
    (Finset.univ \ S).card ≤ (edgesOutside G S).card := by
  classical
  have hex : ∀ v : {v : V // v ∉ S}, ∃ k : ℕ, ∃ s ∈ S, ∃ w : G.Walk v.1 s, w.length = k := by
    intro v
    obtain ⟨s, hs, hr⟩ := hreach v.1 v.2
    exact hr.elim fun w ↦ ⟨w.length, s, hs, w, rfl⟩
  let distS : V → ℕ := fun v ↦ if hv : v ∉ S then Nat.find (hex ⟨v, hv⟩) else 0
  have hpar : ∀ v : {v : V // v ∉ S}, ∃ u : V, G.Adj v.1 u ∧ distS u < distS v.1 := by
    intro v
    obtain ⟨s, hs, w, hlen⟩ := Nat.find_spec (hex v)
    cases w with
    | nil => exact (v.2 hs).elim
    | @cons _ u _ hvu w' =>
      refine ⟨u, hvu, ?_⟩
      have hdv : distS v.1 = w'.length + 1 := by
        simp only [distS, v.2]
        simpa [SimpleGraph.Walk.length_cons] using hlen.symm
      by_cases huS : u ∈ S
      · have hdu : distS u = 0 := by simp [distS, huS]
        omega
      · have hdu_le : distS u ≤ w'.length := by
          simp only [distS, huS]
          exact Nat.find_min' (hex ⟨u, huS⟩) ⟨s, hs, w', rfl⟩
        omega
  choose par hpar_adj hpar_lt using hpar
  have hinj : Function.Injective (fun v : {v : V // v ∉ S} ↦ s(v.1, par v)) := by
    intro v₁ v₂ hEq
    rcases Sym2.eq_iff.mp hEq with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact Subtype.ext h1
    · exfalso
      have hlt1 := hpar_lt v₁
      have hlt2 := hpar_lt v₂
      rw [h1] at hlt1; rw [← h2] at hlt2
      omega
  have hmaps : ∀ v : {v : V // v ∉ S}, s(v.1, par v) ∈ edgesOutside G S := fun v ↦
    mem_edgesOutside.mpr ⟨hpar_adj v, fun hall ↦ v.2 (hall v.1 (Sym2.mem_mk_left _ _))⟩
  calc (Finset.univ \ S).card
      = Fintype.card {v : V // v ∉ S} := by
        rw [Fintype.card_subtype]
        congr 1; ext v; simp
    _ = (Finset.univ.image fun v : {v : V // v ∉ S} ↦ s(v.1, par v)).card := by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
    _ ≤ (edgesOutside G S).card := Finset.card_le_card fun e he ↦ by
        obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp he
        exact hmaps v

end EdgesOutside

end Separators

/-! ### Left, middle, and right shapes (`norm-bounds-and-factoring.tex:220-270`) -/

namespace Shape

/-- **Definition (`norm-bounds-and-factoring.tex:220-225, 249-250`)**:
a shape `σ` is a left shape iff it is proper, `σ.V` is the unique minimum vertex separator between
`σ.U` and `σ.V`, there are no edges with both endpoints in `σ.V`, and every vertex in `V(σ) \ V_σ`
is reachable from `σ.U` without passing through `σ.V`. -/
def IsLeft (σ : Shape) : Prop :=
  σ.IsProper ∧
  (∀ S : Finset (Fin σ.v), IsMinVertexSep σ.simpleGraph σ.U σ.V S ↔ S = σ.V) ∧
  (∀ e ∈ σ.E, ¬ ∀ x ∈ e.1, x ∈ σ.V) ∧
  (∀ x : Fin σ.v, x ∉ σ.V → x ∈ reachableAvoiding σ.simpleGraph σ.U σ.V)

/-- **Definition (`norm-bounds-and-factoring.tex:227-233`)**:
a shape `τ` is a middle shape iff `τ.U` is the LMVS and `τ.V` is the RMVS of `τ`. -/
def IsMiddle (τ : Shape) : Prop :=
  IsLeftmostMVS τ.simpleGraph τ.U τ.V τ.U ∧ IsRightmostMVS τ.simpleGraph τ.U τ.V τ.V

/-- **Definition (`norm-bounds-and-factoring.tex:235-237`)**:
a shape `σ'` is a right shape iff `σ'.transpose` is a left shape. -/
def IsRight (σ' : Shape) : Prop :=
  σ'.transpose.IsLeft

/-- **Clarification witness (`norm-bounds-and-factoring.tex:220-225 vs 249-250`)**:
if the left-shape definition required only unrestricted connectivity to `U_σ` (rather than
reachability avoiding `V_σ`), then a 2-vertex path `0 - 1` with `U = {0}, V = {0}` has `V = {0}`
as unique MVS, no edges inside `V`, and vertex `1` connected to `U = {0}` ONLY through `V = {0}`;
it would admit TWO distinct left-middle-right decompositions (`σ = path, τ = {0}` vs
`σ = {0}, τ = path`). Thus the avoid-`V_σ` clause from `norm-bounds-and-factoring.tex:249-250`
is necessary for uniqueness of `lem:shape-decomposition`. -/
theorem leftShape_ambiguous_counterexample :
    ∃ σ : Shape,
      σ.IsProper ∧
      (∀ S : Finset (Fin σ.v), IsMinVertexSep σ.simpleGraph σ.U σ.V S ↔ S = σ.V) ∧
      (∀ e ∈ σ.E, ¬ ∀ x ∈ e.1, x ∈ σ.V) ∧
      (∀ x : Fin σ.v, ∃ u ∈ σ.U, σ.simpleGraph.Reachable x u) ∧
      ¬ σ.IsLeft := by
  let e₀ : NonDiagEdge 2 := ⟨s(0, 1), by decide⟩
  let σ : Shape := ⟨2, {e₀}, {0}, {0}⟩
  refine ⟨σ, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Shape.isProper_iff, σ]
  · intro S
    have hVsep : IsVertexSep σ.simpleGraph σ.U σ.V {0} := isVertexSep_left _ _ _
    have hmvs1 : mvsCard σ.simpleGraph σ.U σ.V = 1 := by
      apply le_antisymm
      · exact (mvsCard_le_card hVsep).trans_eq (by simp)
      · obtain ⟨T, hT, hTc⟩ := exists_mvs σ.simpleGraph σ.U σ.V
        have h0T : (0 : Fin 2) ∈ T := by
          obtain ⟨x, hx, hxT⟩ := hT 0 (by simp [σ]) 0 (by simp [σ]) SimpleGraph.Walk.nil
          have : x = 0 := by simpa using hx
          rwa [← this]
        rw [← hTc]
        exact Finset.card_pos.mpr ⟨0, h0T⟩
    constructor
    · rintro ⟨hSsep, hSc⟩
      have h0S : (0 : Fin 2) ∈ S := by
        obtain ⟨x, hx, hxS⟩ := hSsep 0 (by simp [σ]) 0 (by simp [σ]) SimpleGraph.Walk.nil
        have : x = 0 := by simpa using hx
        rwa [← this]
      exact (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr h0S)
        (by rw [hSc, hmvs1, Finset.card_singleton])).symm
    · rintro rfl
      exact ⟨hVsep, by simp [σ, hmvs1]⟩
  · intro e he hall
    have heq : e = e₀ := by simpa [σ] using he
    subst heq
    have h1 : (1 : Fin 2) ∈ ({0} : Finset (Fin 2)) := hall 1 (Sym2.mem_mk_right 0 1)
    simp at h1
  · intro x
    refine ⟨0, by simp [σ], ?_⟩
    fin_cases x
    · exact SimpleGraph.Reachable.rfl
    · refine SimpleGraph.Adj.reachable ?_
      rw [Shape.simpleGraph_adj]
      refine ⟨by decide, ?_⟩
      change ⟨s(1, 0), _⟩ ∈ ({e₀} : Multiset (NonDiagEdge 2))
      rw [Multiset.mem_singleton]
      exact Subtype.ext Sym2.eq_swap
  · intro hL
    have h1 := hL.2.2.2 1 (by simp [σ])
    obtain ⟨u, hu, w, hw⟩ := mem_reachableAvoiding.mp h1
    have hu0 : u = 0 := by simpa [σ] using hu
    subst hu0
    exact hw 0 w.start_mem_support (by simp [σ])

/-- Helper: in a connected middle shape `τ`, every vertex is reachable from every vertex separator
`S` between `U_τ` and `V_τ`. -/
theorem middle_reachable_to_sep {τ : Shape} (hmid : τ.IsMiddle) (hconn : τ.IsConnectedToBoundary)
    {S : Finset (Fin τ.v)} (hS : IsVertexSep τ.simpleGraph τ.U τ.V S) (v : Fin τ.v) :
    ∃ s ∈ S, τ.simpleGraph.Reachable v s := by
  obtain ⟨b, hb, hvb⟩ := Shape.isConnectedToBoundary_iff.mp hconn v
  rcases Finset.mem_union.mp hb with hbU | hbV
  · -- `b ∈ τ.U`: `b` must reach `τ.V`, else `τ.U.erase b` would be a smaller separator
    have hreachV : ∃ w ∈ τ.V, τ.simpleGraph.Reachable b w := by
      by_contra hno
      push Not at hno
      have hsep : IsVertexSep τ.simpleGraph τ.U τ.V (τ.U.erase b) := by
        intro a ha c hc walk
        by_cases hab : a = b
        · subst hab; exact (hno c hc ⟨walk⟩).elim
        · exact ⟨a, walk.start_mem_support, Finset.mem_erase.mpr ⟨hab, ha⟩⟩
      have hle := mvsCard_le_card hsep
      have hUcard : τ.U.card = mvsCard τ.simpleGraph τ.U τ.V := hmid.1.1.2
      rw [Finset.card_erase_of_mem hbU] at hle
      have hpos : 0 < τ.U.card := Finset.card_pos.mpr ⟨b, hbU⟩
      omega
    obtain ⟨w, hwV, hbw⟩ := hreachV
    exact hbw.elim fun walk ↦
      let ⟨s, hs, hsS⟩ := hS b hbU w hwV walk
      ⟨s, hsS, hvb.trans ⟨walk.takeUntil s hs⟩⟩
  · -- Symmetric for `b ∈ τ.V`
    have hreachU : ∃ u ∈ τ.U, τ.simpleGraph.Reachable u b := by
      by_contra hno
      push Not at hno
      have hsep : IsVertexSep τ.simpleGraph τ.U τ.V (τ.V.erase b) := by
        intro a ha c hc walk
        by_cases hcb : c = b
        · subst hcb; exact (hno a ha ⟨walk⟩).elim
        · exact ⟨c, walk.end_mem_support, Finset.mem_erase.mpr ⟨hcb, hc⟩⟩
      have hle := mvsCard_le_card hsep
      have hVcard : τ.V.card = mvsCard τ.simpleGraph τ.U τ.V := by
        rw [mvsCard_comm]; exact hmid.2.1.2
      rw [Finset.card_erase_of_mem hbV] at hle
      have hpos : 0 < τ.V.card := Finset.card_pos.mpr ⟨b, hbV⟩
      omega
    obtain ⟨u, huU, hub⟩ := hreachU
    exact hub.elim fun walk ↦
      let ⟨s, hs, hsS⟩ := hS u huU b hbV walk
      ⟨s, hsS, hvb.trans ⟨(walk.dropUntil s hs).reverse⟩⟩

/-- **Lemma (`psdness.tex:128-145`)**:
for a proper middle shape `τ` in which every vertex is connected to `U_τ ∪ V_τ`, and any vertex
separator `S` of `τ`, the number of edges outside `S` is at least `|V(τ) \ S|`. -/
theorem middle_shape_edge_lower_bound {τ : Shape} (_hprop : τ.IsProper) (hmid : τ.IsMiddle)
    (hconn : τ.IsConnectedToBoundary) {S : Finset (Fin τ.v)}
    (hS : IsVertexSep τ.simpleGraph τ.U τ.V S) :
    (Finset.univ \ S).card ≤
      (τ.E.toFinset.filter fun e ↦ ¬ ∀ x ∈ e.1, x ∈ S).card := by
  classical
  have hbfs := card_edges_outside_ge_card_compl τ.simpleGraph S
    (fun v _ ↦ middle_reachable_to_sep hmid hconn hS v)
  refine hbfs.trans ?_
  -- Every edge in `τ.simpleGraph.edgeSet` comes from a unique `e ∈ τ.E.toFinset`
  have hsub : edgesOutside τ.simpleGraph S ⊆
      (τ.E.toFinset.filter fun e ↦ ¬ ∀ x ∈ e.1, x ∈ S).image Subtype.val := by
    intro e he
    obtain ⟨hedg, hnot⟩ := mem_edgesOutside.mp he
    induction e using Sym2.ind with
    | _ a b =>
      have hadj : τ.simpleGraph.Adj a b := hedg
      obtain ⟨hne, hmem⟩ := Shape.simpleGraph_adj.mp hadj
      refine Finset.mem_image.mpr ⟨⟨s(a, b), Sym2.mk_isDiag_iff.not.mpr hne⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Multiset.mem_toFinset]
      exact ⟨hmem, hnot⟩
  have h1 := Finset.card_le_card hsub
  exact h1.trans Finset.card_image_le

/-- **Claim (`psdness.tex:1623`)**: for a middle shape `τ` and any vertex separator `S`,
`|L_S| ≥ |U_τ|` and `|R_S| ≥ |V_τ|`. -/
theorem middle_shape_frontier_card_ge {τ : Shape} (hmid : τ.IsMiddle)
    {S : Finset (Fin τ.v)} (hS : IsVertexSep τ.simpleGraph τ.U τ.V S) :
    τ.U.card ≤ (leftFrontier τ.simpleGraph τ.U S).card ∧
      τ.V.card ≤ (rightFrontier τ.simpleGraph τ.V S).card := by
  have hU : τ.U.card = mvsCard τ.simpleGraph τ.U τ.V := hmid.1.1.2
  have hV : τ.V.card = mvsCard τ.simpleGraph τ.U τ.V := by
    rw [mvsCard_comm]; exact hmid.2.1.2
  exact ⟨hU ▸ card_leftFrontier_ge_mvsCard hS, hV ▸ card_rightFrontier_ge_mvsCard hS⟩

/-- **Observation (`well-conditioned-L.tex:78`)**:
for a left shape `σ` and any vertex separator `S` of `σ`,
`|E(σ) \ E(S)| + |U_σ| ≥ |V(σ) \ S| + |V_σ|`. -/
theorem left_shape_edge_lower_bound {σ : Shape} (hL : σ.IsLeft)
    {S : Finset (Fin σ.v)} (hS : IsVertexSep σ.simpleGraph σ.U σ.V S) :
    (Finset.univ \ S).card + σ.V.card ≤
      (σ.E.toFinset.filter fun e ↦ ¬ ∀ x ∈ e.1, x ∈ S).card + σ.U.card := by
  classical
  -- Every vertex `v ∈ V(σ) \ S` is reachable from `S ∪ U_σ` (using `S` for `v ∈ V_σ`, or `U_σ`
  -- for `v ∉ V_σ`). Moreover, each connected component of `σ \ S` not meeting `S` meets `U_σ \ S`,
  -- and there are at most `|U_σ| - |V_σ|` vertices in `U_σ` not connected to `S`!
  -- Clean direct count via `T = S ∪ (U_σ \ reach_to_S)`!
  -- Wait: even simpler! Every `u ∈ U_σ` on the `|V_σ|` Menger paths from `U_σ` to `V_σ` MUST reach
  -- `S` (since `S` cuts every path from `U_σ` to `V_σ`)!
  -- So at least `|V_σ|` vertices of `U_σ` reach `S`, leaving `≤ |U_σ| - |V_σ|` vertices of `U_σ`
  -- that do NOT reach `S`!
  -- Call `U_bad = {u ∈ U_σ | ¬ ∃ s ∈ S, Reachable u s}`: then `U_bad ⊆ U_σ`, `Disjoint U_bad S`,
  -- `|U_bad| ≤ |U_σ| - |V_σ|`, and EVERY vertex outside `S ∪ U_bad` reaches `S ∪ U_bad`!
  let reachS : Finset (Fin σ.v) := Finset.univ.filter fun v ↦ ∃ s ∈ S, σ.simpleGraph.Reachable v s
  let Ubad : Finset (Fin σ.v) := σ.U \ reachS
  have hdisj : Disjoint S Ubad := by
    rw [Finset.disjoint_left]
    intro s hsS hsU
    exact (Finset.mem_sdiff.mp hsU).2
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, s, hsS, SimpleGraph.Reachable.rfl⟩)
  -- Bound `|Ubad| + |V_σ| ≤ |U_σ|` using Menger's `|V_σ|` vertex-disjoint paths from `U_σ` to `V_σ`
  have hmvs : mvsCard σ.simpleGraph σ.U σ.V = σ.V.card := (hL.2.1 σ.V).mpr rfl |>.2.symm
  obtain ⟨a, b, P, ha, hb, _, _, hdisjP⟩ := mvsCard_eq_menger σ.simpleGraph σ.U σ.V
  have ha_reach : ∀ i, a i ∈ σ.U ∩ reachS := by
    intro i
    rw [Finset.mem_inter]
    refine ⟨ha i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    obtain ⟨s, hs, hsS⟩ := hS (a i) (ha i) (b i) (hb i) (P i)
    exact ⟨s, hsS, ⟨(P i).takeUntil s hs⟩⟩
  have ha_inj : Function.Injective a := by
    intro i j hEq
    by_contra hne
    have hj : a i ∈ (P j).support := by rw [hEq]; exact (P j).start_mem_support
    exact List.disjoint_left.mp (hdisjP hne) (P i).start_mem_support hj
  have hreach_ge : σ.V.card ≤ (σ.U ∩ reachS).card := by
    calc σ.V.card = Fintype.card (Fin (mvsCard σ.simpleGraph σ.U σ.V)) := by
          rw [Fintype.card_fin, hmvs]
      _ = (Finset.univ.image a).card := by
          rw [Finset.card_image_of_injective _ ha_inj, Finset.card_univ]
      _ ≤ (σ.U ∩ reachS).card := Finset.card_le_card fun x hx ↦ by
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
          exact ha_reach i
  have hUbad_le : Ubad.card + σ.V.card ≤ σ.U.card := by
    have hsplit : (σ.U ∩ reachS).card + Ubad.card = σ.U.card := by
      simp only [Ubad]; exact Finset.card_inter_add_card_sdiff σ.U reachS
    omega
  -- Every vertex `v ∉ S ∪ Ubad` reaches `S ∪ Ubad`:
  -- - if `v ∈ V_σ`: `v` is reachable from `U_σ` since `V_σ` is an MVS (`V_σ \ {v}` is not);
  --   so `v` reaches `u ∈ U_σ`, which is either in `Ubad` or reaches `S`;
  -- - if `v ∉ V_σ`: by `hL.2.2.2`, `v` reaches `u ∈ U_σ`, which is in `Ubad` or reaches `S`.
  have hall_reach : ∀ v : Fin σ.v, v ∉ S ∪ Ubad → ∃ t ∈ S ∪ Ubad, σ.simpleGraph.Reachable v t := by
    intro v _
    have hexU : ∃ u ∈ σ.U, σ.simpleGraph.Reachable v u := by
      by_cases hvV : v ∈ σ.V
      · have hV := leftFrontier_eq_self_of_isMVS ((hL.2.1 σ.V).mpr rfl)
        rw [← hV] at hvV
        simp only [leftFrontier, Finset.mem_filter] at hvV
        obtain ⟨_, u, hu, w, _⟩ := hvV
        exact ⟨u, hu, ⟨w.reverse⟩⟩
      · obtain ⟨u, hu, w, _⟩ := mem_reachableAvoiding.mp (hL.2.2.2 v hvV)
        exact ⟨u, hu, ⟨w.reverse⟩⟩
    obtain ⟨u, hu, hvu⟩ := hexU
    by_cases huR : u ∈ reachS
    · obtain ⟨s, hsS, hus⟩ := (Finset.mem_filter.mp huR).2
      exact ⟨s, Finset.mem_union_left _ hsS, hvu.trans hus⟩
    · exact ⟨u, Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hu, huR⟩), hvu⟩
  have hbfs := card_edges_outside_ge_card_compl σ.simpleGraph (S ∪ Ubad) hall_reach
  -- Every edge outside `S ∪ Ubad` is also outside `S`!
  have he_sub : edgesOutside σ.simpleGraph (S ∪ Ubad) ⊆
      (σ.E.toFinset.filter fun e ↦ ¬ ∀ x ∈ e.1, x ∈ S).image Subtype.val := by
    intro e he
    obtain ⟨hedg, hnot⟩ := mem_edgesOutside.mp he
    induction e using Sym2.ind with
    | _ x y =>
      obtain ⟨hne, hmem⟩ := Shape.simpleGraph_adj.mp hedg
      refine Finset.mem_image.mpr ⟨⟨s(x, y), Sym2.mk_isDiag_iff.not.mpr hne⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Multiset.mem_toFinset]
      exact ⟨hmem, fun hall ↦ hnot fun z hz ↦ Finset.mem_union_left _ (hall z hz)⟩
  have he_le : (Finset.univ \ (S ∪ Ubad)).card ≤
      (σ.E.toFinset.filter fun e ↦ ¬ ∀ x ∈ e.1, x ∈ S).card :=
    hbfs.trans ((Finset.card_le_card he_sub).trans Finset.card_image_le)
  have hcard_sdiff : (Finset.univ \ S).card = (Finset.univ \ (S ∪ Ubad)).card + Ubad.card := by
    have h1 : (Finset.univ \ S).card + S.card = σ.v := by
      have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
      simpa using this
    have h2 : (Finset.univ \ (S ∪ Ubad)).card + (S ∪ Ubad).card = σ.v := by
      have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (S ∪ Ubad))
      simpa using this
    rw [Finset.card_union_of_disjoint hdisj] at h2
    omega
  omega

end Shape


end Papers.arxiv_2111_09250

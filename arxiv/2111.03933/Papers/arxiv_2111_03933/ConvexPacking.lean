module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Daniel W. Cranston, Jiaxi Nie, Jacques Verstraëte, and Alexandra Wesolek, "On Asymptotic Packing
of Geometric Graphs", arXiv:2111.03933, https://arxiv.org/abs/2111.03933. Original paper copyright
(c) 2021 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2111_03933.ConvexGraph
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Topology.Defs.Filter
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# CGG Packings, Convex Edge Sets, Strong Packability, and Canonical Plane Hamiltonian CGGs

This module formalizes CGG packing numbers, convex-packability, convex edge sets and their
fundamental length-sum bound `∑_{e ∈ A} ℓ(e) ≤ n`, strong packability, reflections along an edge,
and the canonical plane Hamiltonian CGGs `C_k` and `Θ₁` through `Θ₅` from Sections 1.2, 2.1, and 4
of Cranston, Nie, Verstraëte, and Wesolek (*On Asymptotic Packing of Geometric Graphs*,
`arXiv:2111.03933`):

- **CGG packings and convex-packability**: `IsCGGPackingSize`, `cggPackingNum`, and
  `IsConvexPackable`.
- **Convex edge sets**: `IsConvexEdgeSet`, `isConvexEdgeSet_of_isExtremalPair`, and
  `sum_edgeCyclicLen_le_of_isConvexEdgeSet`.
- **Strong packability and reflection**: `IsPackableLengthSetCollection`, `IsStronglyPackable`,
  and `reflectAlongEdge`.
- **Canonical plane Hamiltonian CGGs**: `convexCycle`, `theta1`, `theta2`, `theta3`, `theta4`, and
  `theta5` together with edge counts, planarity, and convex edge set proofs.

## Main declarations

- `Papers.arxiv_2111_03933.IsCGGPackingSize`, `Papers.arxiv_2111_03933.cggPackingNum`,
  `Papers.arxiv_2111_03933.IsConvexPackable`.
- `Papers.arxiv_2111_03933.IsConvexEdgeSet`,
  `Papers.arxiv_2111_03933.sum_edgeCyclicLen_le_of_isConvexEdgeSet`.
- `Papers.arxiv_2111_03933.IsPackableLengthSetCollection`,
  `Papers.arxiv_2111_03933.IsStronglyPackable`,
  `Papers.arxiv_2111_03933.reflectAlongEdge`.
- `Papers.arxiv_2111_03933.convexCycle`, `Papers.arxiv_2111_03933.theta1`,
  `Papers.arxiv_2111_03933.theta2`, `Papers.arxiv_2111_03933.theta3`,
  `Papers.arxiv_2111_03933.theta4`, `Papers.arxiv_2111_03933.theta5`.

## Source correspondence

- Sections 1.2, 2.1 (`sec:notpackability`), and 4 (`def:length_sequence`, reflection along an
  edge) of `On_Asymptotic_Packing_of_Geometric_Graphs.tex`
  (`arXiv:2111.03933`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2111_03933

/-! ### CGG packings and convex-packability -/

/-- There exists a `G`-packing of size `k` in the complete CGG `K_n`. -/
def IsCGGPackingSize {m : ℕ} (G : SimpleGraph (Fin m)) (n k : ℕ) : Prop :=
  ∃ copies : Fin k → CGGCopy G n,
    Pairwise (fun i j ↦ Disjoint (copies i).edgeFinset (copies j).edgeFinset)

/-- The maximum number `p(n, G)` of edge-disjoint convex-isomorphic copies of `G` in `K_n`. -/
noncomputable def cggPackingNum {m : ℕ} (G : SimpleGraph (Fin m)) (n : ℕ) : ℕ :=
  sSup { k | IsCGGPackingSize G n k }

/-- A CGG `G` is convex-packable if it has at least one edge and asymptotically packs into `K_n`. -/
def IsConvexPackable {m : ℕ} (G : SimpleGraph (Fin m)) : Prop :=
  0 < cggEdgeCount G ∧
  Filter.Tendsto
    (fun n : ℕ ↦ ((cggPackingNum G n * cggEdgeCount G : ℕ) : ℝ) / ((Nat.choose n 2 : ℕ) : ℝ))
    Filter.atTop (nhds 1)

theorem IsConvexPackable_def {m : ℕ} (G : SimpleGraph (Fin m)) :
    IsConvexPackable G ↔
      0 < cggEdgeCount G ∧
      Filter.Tendsto
        (fun n : ℕ ↦
          ((cggPackingNum G n * cggEdgeCount G : ℕ) : ℝ) / ((Nat.choose n 2 : ℕ) : ℝ))
        Filter.atTop (nhds 1) :=
  Iff.rfl

theorem isCGGPackingSize_zero {m : ℕ} (G : SimpleGraph (Fin m)) (n : ℕ) :
    IsCGGPackingSize G n 0 :=
  ⟨Fin.elim0, fun i ↦ Fin.elim0 i⟩

theorem IsCGGPackingSize.mul_le {m n k : ℕ} {G : SimpleGraph (Fin m)}
    (hk : IsCGGPackingSize G n k) : k * cggEdgeCount G ≤ Nat.choose n 2 := by
  classical
  rcases hk with ⟨copies, hdisj⟩
  have hsub : Finset.univ.biUnion (fun i : Fin k ↦ (copies i).edgeFinset) ⊆
      (⊤ : SimpleGraph (Fin n)).edgeFinset := by
    intro e he
    rw [Finset.mem_biUnion] at he
    rcases he with ⟨i, _, hei⟩
    rw [SimpleGraph.mem_edgeFinset]
    induction e using Sym2.ind with
    | _ u v =>
      exact (copies i).not_isDiag_of_mem_edgeFinset hei
  have hcard_union :
      (Finset.univ.biUnion (fun i : Fin k ↦ (copies i).edgeFinset)).card =
        k * cggEdgeCount G := by
    rw [Finset.card_biUnion]
    · simp [CGGCopy.card_edgeFinset]
    · intro i _ j _ hij
      exact hdisj hij
  have htop : (⊤ : SimpleGraph (Fin n)).edgeFinset.card = Nat.choose n 2 := by
    rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
  calc
    k * cggEdgeCount G
      = (Finset.univ.biUnion (fun i : Fin k ↦ (copies i).edgeFinset)).card := hcard_union.symm
    _ ≤ (⊤ : SimpleGraph (Fin n)).edgeFinset.card := Finset.card_le_card hsub
    _ = Nat.choose n 2 := htop

/-- For a CGG with at least one edge, packing sizes in `K_n` are bounded above. -/
theorem bddAbove_isCGGPackingSize {m : ℕ} {G : SimpleGraph (Fin m)}
    (hG : 0 < cggEdgeCount G) (n : ℕ) : BddAbove { k | IsCGGPackingSize G n k } := by
  refine ⟨Nat.choose n 2, ?_⟩
  intro k hk
  have hle := hk.mul_le
  have hk1 : k ≤ k * cggEdgeCount G := Nat.le_mul_of_pos_right k hG
  exact le_trans hk1 hle

/-- For a CGG with at least one edge, `cggPackingNum G n` is attained by a packing. -/
theorem isCGGPackingSize_cggPackingNum {m : ℕ} {G : SimpleGraph (Fin m)}
    (hG : 0 < cggEdgeCount G) (n : ℕ) : IsCGGPackingSize G n (cggPackingNum G n) :=
  Nat.sSup_mem ⟨0, isCGGPackingSize_zero G n⟩ (bddAbove_isCGGPackingSize hG n)

/-- Any valid `G`-packing of size `k` gives a lower bound `k ≤ cggPackingNum G n`. -/
theorem le_cggPackingNum {m : ℕ} {G : SimpleGraph (Fin m)} (hG : 0 < cggEdgeCount G)
    {n k : ℕ} (hk : IsCGGPackingSize G n k) : k ≤ cggPackingNum G n :=
  le_csSup (bddAbove_isCGGPackingSize hG n) hk

/-- The total number of edges in an optimal `G`-packing of `K_n` is at most `C(n, 2)`. -/
theorem cggPackingNum_mul_le {m : ℕ} (G : SimpleGraph (Fin m)) (n : ℕ) :
    cggPackingNum G n * cggEdgeCount G ≤ Nat.choose n 2 := by
  rcases Nat.eq_zero_or_pos (cggEdgeCount G) with h0 | hpos
  · simp [h0]
  · exact (isCGGPackingSize_cggPackingNum hpos n).mul_le

theorem AreConvexIso.isCGGPackingSize_iff {m₁ m₂ : ℕ} {G₁ : SimpleGraph (Fin m₁)}
    {G₂ : SimpleGraph (Fin m₂)} (h : AreConvexIso G₁ G₂) (n k : ℕ) :
    IsCGGPackingSize G₁ n k ↔ IsCGGPackingSize G₂ n k := by
  rcases h with ⟨e⟩
  constructor
  · rintro ⟨copies, hdisj⟩
    refine ⟨fun i ↦ (copies i).ofConvexIso e.symm, ?_⟩
    intro i j hij
    simpa [CGGCopy.edgeFinset_ofConvexIso] using hdisj hij
  · rintro ⟨copies, hdisj⟩
    refine ⟨fun i ↦ (copies i).ofConvexIso e, ?_⟩
    intro i j hij
    simpa [CGGCopy.edgeFinset_ofConvexIso] using hdisj hij

theorem AreConvexIso.cggPackingNum_eq {m₁ m₂ : ℕ} {G₁ : SimpleGraph (Fin m₁)}
    {G₂ : SimpleGraph (Fin m₂)} (h : AreConvexIso G₁ G₂) (n : ℕ) :
    cggPackingNum G₁ n = cggPackingNum G₂ n := by
  unfold cggPackingNum
  congr 1
  ext k
  exact h.isCGGPackingSize_iff n k

/-- Convex-packability is invariant under convex isomorphism. -/
theorem AreConvexIso.isConvexPackable_iff {m₁ m₂ : ℕ} {G₁ : SimpleGraph (Fin m₁)}
    {G₂ : SimpleGraph (Fin m₂)} (h : AreConvexIso G₁ G₂) :
    IsConvexPackable G₁ ↔ IsConvexPackable G₂ := by
  unfold IsConvexPackable
  rw [h.cggEdgeCount_eq]
  simp only [h.cggPackingNum_eq]

/-! ### Convex sets of edges and the fundamental length-sum bound -/

/-- A set `A` of edges of a CGG `G` is convex if for each edge `e = {u, v} ∈ A`, all edges in `A`
lie in one of the two closed clockwise arcs bounded by `u` and `v`. -/
def IsConvexEdgeSet {m : ℕ} (G : SimpleGraph (Fin m)) (A : Finset (Sym2 (Fin m))) : Prop :=
  (∀ e ∈ A, e ∈ G.edgeSet) ∧
  ∀ e ∈ A, ∀ u v : Fin m, e = s(u, v) →
    (∀ f ∈ A, ∀ x y : Fin m, f = s(x, y) → InClosedCwArc u v x ∧ InClosedCwArc u v y) ∨
    (∀ f ∈ A, ∀ x y : Fin m, f = s(x, y) → InClosedCwArc v u x ∧ InClosedCwArc v u y)

/-- Any set of extremal edges of a CGG forms a convex edge set. -/
theorem isConvexEdgeSet_of_isExtremalPair {m : ℕ} {G : SimpleGraph (Fin m)}
    {A : Finset (Sym2 (Fin m))} (hAG : ∀ e ∈ A, e ∈ G.edgeSet)
    (hExt : ∀ e ∈ A, edgeCyclicLen e = 1) : IsConvexEdgeSet G A := by
  refine ⟨hAG, ?_⟩
  intro e he u v huv
  have hlen : cyclicLen u v = 1 := by
    have := hExt e he
    rwa [huv, edgeCyclicLen_mk] at this
  have hne : u ≠ v := cyclicLen_pos_iff.mp (by rw [hlen]; exact Nat.one_pos)
  rw [cyclicLen_def] at hlen
  rcases min_cases (cwDist u v) (cwDist v u) with ⟨hmin, _⟩ | ⟨hmin, _⟩
  · right
    intro f _ x y _
    rw [hmin] at hlen
    have hno : ∀ z : Fin m, InClosedCwArc v u z := by
      intro z
      rw [inClosedCwArc_iff_not_inOpenCwArc hne.symm]
      rintro ⟨h1, h2⟩; omega
    exact ⟨hno x, hno y⟩
  · left
    intro f _ x y _
    rw [hmin] at hlen
    have hno : ∀ z : Fin m, InClosedCwArc u v z := by
      intro z
      rw [inClosedCwArc_iff_not_inOpenCwArc hne]
      rintro ⟨h1, h2⟩; omega
    exact ⟨hno x, hno y⟩

private def stepSet {n : ℕ} (a b : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun t ↦ cwDist a t < cwDist a b)

private theorem card_stepSet {n : ℕ} (a b : Fin n) : (stepSet a b).card = cwDist a b := by
  have hlt : cwDist a b < n := cwDist_lt a b
  have hbij : (stepSet a b).card = (Finset.univ : Finset (Fin (cwDist a b))).card := by
    symm
    refine Finset.card_bij (fun i _ ↦ finShift i.val a) ?_ ?_ ?_
    · intro i _
      simp only [stepSet, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [cwDist_finShift_right, Nat.mod_eq_of_lt (lt_trans i.isLt hlt)]
      exact i.isLt
    · intro i _ j _ h
      have hd := congrArg (cwDist a) h
      rw [cwDist_finShift_right, cwDist_finShift_right,
        Nat.mod_eq_of_lt (lt_trans i.isLt hlt),
        Nat.mod_eq_of_lt (lt_trans j.isLt hlt)] at hd
      exact Fin.ext hd
    · intro t ht
      simp only [stepSet, Finset.mem_filter, Finset.mem_univ, true_and] at ht
      exact ⟨⟨cwDist a t, ht⟩, Finset.mem_univ _, finShift_cwDist a t⟩
  simpa using hbij

private theorem disjoint_stepSet_of_empty_arcs {n : ℕ} {a₁ b₁ a₂ b₂ : Fin n}
    (h1 : a₁ ≠ b₁) (h2 : a₂ ≠ b₂) (hne : s(a₁, b₁) ≠ s(a₂, b₂))
    (ha₂ : ¬ InOpenCwArc a₁ b₁ a₂) (hb₂ : ¬ InOpenCwArc a₁ b₁ b₂)
    (ha₁ : ¬ InOpenCwArc a₂ b₂ a₁) (hb₁ : ¬ InOpenCwArc a₂ b₂ b₁) :
    Disjoint (stepSet a₁ b₁) (stepSet a₂ b₂) := by
  rw [Finset.disjoint_left]
  intro t ht1 ht2
  simp only [stepSet, Finset.mem_filter, Finset.mem_univ, true_and] at ht1 ht2
  have hdb1_pos : 0 < cwDist a₁ b₁ := cwDist_pos_iff.mpr h1
  have hda2_or : cwDist a₁ a₂ = 0 ∨ cwDist a₁ b₁ ≤ cwDist a₁ a₂ := by
    rw [InOpenCwArc_def] at ha₂; omega
  have hdb2_or : cwDist a₁ b₂ = 0 ∨ cwDist a₁ b₁ ≤ cwDist a₁ b₂ := by
    rw [InOpenCwArc_def] at hb₂; omega
  have hda2_ne_db2 : cwDist a₁ a₂ ≠ cwDist a₁ b₂ := fun h ↦ h2 (cwDist_eq_cwDist_iff.mp h)
  have hcw_of_lt : ∀ x y : Fin n, cwDist a₁ x < cwDist a₁ y →
      cwDist y x = n - cwDist a₁ y + cwDist a₁ x := by
    intro x y hlt
    have hxy : x ≠ y := fun h ↦ lt_irrefl _ (h ▸ hlt)
    have hadd := cwDist_add_cwDist_of_le (le_of_lt hlt)
    have hsum := cwDist_add_cwDist_eq hxy
    have hlt_n := cwDist_lt a₁ y
    omega
  rcases hda2_or with hda2_zero | hda2_ge <;> rcases hdb2_or with hdb2_zero | hdb2_ge
  · omega
  · have ha_eq : a₁ = a₂ := cwDist_eq_zero_iff.mp hda2_zero
    subst ha_eq
    have hb_ne : b₁ ≠ b₂ := fun h ↦ hne (by rw [h])
    have hlt : cwDist a₁ b₁ < cwDist a₁ b₂ :=
      lt_of_le_of_ne hdb2_ge (fun h ↦ hb_ne (cwDist_eq_cwDist_iff.mp h))
    exact hb₁ ⟨hdb1_pos, hlt⟩
  · have hb_eq : a₁ = b₂ := cwDist_eq_zero_iff.mp hdb2_zero
    subst hb_eq
    have ha2_ne : a₁ ≠ a₂ := cwDist_pos_iff.mp (by omega)
    have hsum := cwDist_add_cwDist_eq ha2_ne
    have hcw_t := hcw_of_lt t a₂ (lt_of_lt_of_le ht1 hda2_ge)
    omega
  · rcases lt_or_gt_of_ne hda2_ne_db2 with hlt | hgt
    · have hadd := cwDist_add_cwDist_of_le (le_of_lt hlt)
      have hcw_t := hcw_of_lt t a₂ (lt_of_lt_of_le ht1 hda2_ge)
      have hlt_n := cwDist_lt a₁ b₂
      omega
    · have ha2_ne : a₁ ≠ a₂ := cwDist_pos_iff.mp (by omega)
      have hsum := cwDist_add_cwDist_eq ha2_ne
      have hcw_b2 := hcw_of_lt b₂ a₂ hgt
      have hlt_n := cwDist_lt a₁ a₂
      exact ha₁ ⟨by omega, by omega⟩

/-- Fundamental length-sum bound for convex edge sets: in any convex-isomorphic copy of `G` in
`K_n`, the sum of the cyclic lengths of edges in a convex edge set `A` is at most `n`. -/
theorem sum_edgeCyclicLen_le_of_isConvexEdgeSet {m n : ℕ} {G : SimpleGraph (Fin m)}
    {A : Finset (Sym2 (Fin m))} (hA : IsConvexEdgeSet G A) (c : CGGCopy G n) :
    ∑ e ∈ A, edgeCyclicLen (Sym2.map c.emb e) ≤ n := by
  classical
  obtain ⟨φ, hφ_cw, hφ_len⟩ :
      ∃ φ : Fin m → Fin n, IsCyclicCw φ ∧
        ∀ e : Sym2 (Fin m), edgeCyclicLen (Sym2.map φ e) = edgeCyclicLen (Sym2.map c.emb e) := by
    rcases c.cyclicMono with hcw | hccw
    · exact ⟨c.emb, hcw, fun _ ↦ rfl⟩
    · refine ⟨finReflect ∘ c.emb, (isCyclicCw_finReflect_comp_iff c.emb).mpr hccw, fun e ↦ ?_⟩
      induction e using Sym2.ind with
      | _ u v =>
        change cyclicLen (finReflect (c.emb u)) (finReflect (c.emb v)) =
          cyclicLen (c.emb u) (c.emb v)
        exact cyclicLen_finReflect _ _
  have hsum_eq :
      ∑ e ∈ A, edgeCyclicLen (Sym2.map c.emb e) =
        ∑ e ∈ A.image (Sym2.map φ), edgeCyclicLen e := by
    rw [Finset.sum_image (fun e₁ _ e₂ _ h ↦ Sym2.map.injective hφ_cw.1 h)]
    exact Finset.sum_congr rfl (fun e _ ↦ (hφ_len e).symm)
  rw [hsum_eq]
  set B : Finset (Sym2 (Fin n)) := A.image (Sym2.map φ)
  have hB_arc : ∀ e ∈ B, ∃ a b : Fin n,
      a ≠ b ∧ e = s(a, b) ∧ ∀ f ∈ B, ∀ x y : Fin n, f = s(x, y) →
        ¬ InOpenCwArc a b x ∧ ¬ InOpenCwArc a b y := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨e', he', rfl⟩
    induction e' using Sym2.ind with
    | _ u v =>
      have huv_adj : G.Adj u v := hA.1 s(u, v) he'
      have hne_φ : φ u ≠ φ v := fun h ↦ huv_adj.ne (hφ_cw.1 h)
      rcases hA.2 s(u, v) he' u v rfl with hside | hside
      · refine ⟨φ v, φ u, hne_φ.symm, Sym2.eq_swap, ?_⟩
        intro f hf x y hxy
        rcases Finset.mem_image.mp hf with ⟨f', hf', hmap⟩
        induction f' using Sym2.ind with
        | _ p q =>
          have ⟨hp, hq⟩ := hside s(p, q) hf' p q rfl
          have hp' : InClosedCwArc (φ u) (φ v) (φ p) := hφ_cw.inClosedCwArc hp
          have hq' : InClosedCwArc (φ u) (φ v) (φ q) := hφ_cw.inClosedCwArc hq
          change s(φ p, φ q) = f at hmap
          rw [hxy, Sym2.eq_iff] at hmap
          rcases hmap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨(inClosedCwArc_iff_not_inOpenCwArc hne_φ).mp hp',
              (inClosedCwArc_iff_not_inOpenCwArc hne_φ).mp hq'⟩
          · exact ⟨(inClosedCwArc_iff_not_inOpenCwArc hne_φ).mp hq',
              (inClosedCwArc_iff_not_inOpenCwArc hne_φ).mp hp'⟩
      · refine ⟨φ u, φ v, hne_φ, rfl, ?_⟩
        intro f hf x y hxy
        rcases Finset.mem_image.mp hf with ⟨f', hf', hmap⟩
        induction f' using Sym2.ind with
        | _ p q =>
          have ⟨hp, hq⟩ := hside s(p, q) hf' p q rfl
          have hp' : InClosedCwArc (φ v) (φ u) (φ p) := hφ_cw.inClosedCwArc hp
          have hq' : InClosedCwArc (φ v) (φ u) (φ q) := hφ_cw.inClosedCwArc hq
          change s(φ p, φ q) = f at hmap
          rw [hxy, Sym2.eq_iff] at hmap
          rcases hmap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨(inClosedCwArc_iff_not_inOpenCwArc hne_φ.symm).mp hp',
              (inClosedCwArc_iff_not_inOpenCwArc hne_φ.symm).mp hq'⟩
          · exact ⟨(inClosedCwArc_iff_not_inOpenCwArc hne_φ.symm).mp hq',
              (inClosedCwArc_iff_not_inOpenCwArc hne_φ.symm).mp hp'⟩
  let orient : ∀ e : B, { p : Fin n × Fin n //
      p.1 ≠ p.2 ∧ (e : Sym2 (Fin n)) = s(p.1, p.2) ∧
        ∀ f ∈ B, ∀ x y : Fin n, f = s(x, y) →
          ¬ InOpenCwArc p.1 p.2 x ∧ ¬ InOpenCwArc p.1 p.2 y } :=
    fun e ↦
      ⟨(Classical.choose (hB_arc e.1 e.2),
          Classical.choose (Classical.choose_spec (hB_arc e.1 e.2))),
        Classical.choose_spec (Classical.choose_spec (hB_arc e.1 e.2))⟩
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset B)
      (fun e : B ↦ stepSet (orient e).1.1 (orient e).1.2) := by
    intro e₁ _ e₂ _ hne
    have h1 := (orient e₁).2
    have h2 := (orient e₂).2
    have he_ne : s((orient e₁).1.1, (orient e₁).1.2) ≠ s((orient e₂).1.1, (orient e₂).1.2) := by
      rw [← h1.2.1, ← h2.2.1]
      exact fun h ↦ hne (Subtype.ext h)
    have h12 := h1.2.2 e₂.1 e₂.2 _ _ h2.2.1
    have h21 := h2.2.2 e₁.1 e₁.2 _ _ h1.2.1
    exact disjoint_stepSet_of_empty_arcs h1.1 h2.1 he_ne h12.1 h12.2 h21.1 h21.2
  calc
    ∑ e ∈ B, edgeCyclicLen e
      = ∑ e : B, edgeCyclicLen e.1 := (Finset.sum_coe_sort B edgeCyclicLen).symm
    _ ≤ ∑ e : B, (stepSet (orient e).1.1 (orient e).1.2).card := by
        refine Finset.sum_le_sum (fun e _ ↦ ?_)
        have hlen_e : edgeCyclicLen e.1 = cyclicLen (orient e).1.1 (orient e).1.2 := by
          conv_lhs => rw [(orient e).2.2.1]
          exact edgeCyclicLen_mk _ _
        rw [card_stepSet, hlen_e]
        exact cyclicLen_le_cwDist _ _
    _ = (Finset.univ.biUnion (fun e : B ↦ stepSet (orient e).1.1 (orient e).1.2)).card :=
        (Finset.card_biUnion (fun e₁ _ e₂ _ hne ↦ hdisj (Finset.mem_univ e₁)
          (Finset.mem_univ e₂) hne)).symm
    _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
    _ = n := Fintype.card_fin n

/-! ### Strong packability and reflection along an edge -/

/-- A collection `S` of subsets of `{1, ..., ⌊n/2⌋}` is a packable length-set collection of `G` in
`K_n` if its members are pairwise disjoint sets of size `e(G)`, each realized as the length set of
a convex-isomorphic copy of `G` in `K_n`. -/
def IsPackableLengthSetCollection {m : ℕ} (G : SimpleGraph (Fin m)) (n : ℕ)
    (S : Finset (Finset ℕ)) : Prop :=
  (∀ A ∈ S, A ⊆ Finset.Icc 1 (n / 2)) ∧
  (∀ A ∈ S, A.card = cggEdgeCount G) ∧
  (S : Set (Finset ℕ)).PairwiseDisjoint id ∧
  ∀ A ∈ S, ∃ c : CGGCopy G n, c.lengthSet = A

/-- A CGG `G` is strongly packable if `0 < e(G)` and there exists a sequence of packable length-set
collections covering `(1 - o(1)) n / 2` lengths as `n → ∞`. -/
def IsStronglyPackable {m : ℕ} (G : SimpleGraph (Fin m)) : Prop :=
  0 < cggEdgeCount G ∧
  ∃ S : ℕ → Finset (Finset ℕ),
    (∀ n, IsPackableLengthSetCollection G n (S n)) ∧
    Filter.Tendsto
      (fun n : ℕ ↦ (((S n).card * cggEdgeCount G : ℕ) : ℝ) / ((n : ℝ) / 2))
      Filter.atTop (nhds 1)

theorem isPackableLengthSetCollection_empty {m : ℕ} (G : SimpleGraph (Fin m)) (n : ℕ) :
    IsPackableLengthSetCollection G n ∅ :=
  ⟨by simp, by simp, by simp, by simp⟩

theorem isPackableLengthSetCollection_of_copies {m : ℕ} {G : SimpleGraph (Fin m)} {n : ℕ}
    {S : Finset (Finset ℕ)}
    (hcard : ∀ A ∈ S, A.card = cggEdgeCount G)
    (hdisj : (S : Set (Finset ℕ)).PairwiseDisjoint id)
    (hreal : ∀ A ∈ S, ∃ c : CGGCopy G n, c.lengthSet = A) :
    IsPackableLengthSetCollection G n S := by
  refine ⟨?_, hcard, hdisj, hreal⟩
  intro A hA
  rcases hreal A hA with ⟨c, rfl⟩
  exact c.lengthSet_subset_Icc

theorem AreConvexIso.isPackableLengthSetCollection_iff {m₁ m₂ : ℕ}
    {G₁ : SimpleGraph (Fin m₁)} {G₂ : SimpleGraph (Fin m₂)} (h : AreConvexIso G₁ G₂)
    (n : ℕ) (S : Finset (Finset ℕ)) :
    IsPackableLengthSetCollection G₁ n S ↔ IsPackableLengthSetCollection G₂ n S := by
  rcases h with ⟨e⟩
  unfold IsPackableLengthSetCollection
  rw [e.cggEdgeCount_eq]
  refine and_congr_right (fun _ ↦ and_congr_right (fun _ ↦ and_congr_right (fun _ ↦ ?_)))
  constructor
  · intro hr A hA
    rcases hr A hA with ⟨c, hc⟩
    exact ⟨c.ofConvexIso e.symm, by simpa using hc⟩
  · intro hr A hA
    rcases hr A hA with ⟨c, hc⟩
    exact ⟨c.ofConvexIso e, by simpa using hc⟩

/-- Strong packability is invariant under convex isomorphism. -/
theorem AreConvexIso.isStronglyPackable_iff {m₁ m₂ : ℕ} {G₁ : SimpleGraph (Fin m₁)}
    {G₂ : SimpleGraph (Fin m₂)} (h : AreConvexIso G₁ G₂) :
    IsStronglyPackable G₁ ↔ IsStronglyPackable G₂ := by
  unfold IsStronglyPackable
  rw [h.cggEdgeCount_eq]
  refine and_congr_right (fun _ ↦ ?_)
  constructor <;> rintro ⟨S, hS, ht⟩ <;> refine ⟨S, fun n ↦ ?_, ht⟩
  · exact (h.isPackableLengthSetCollection_iff n (S n)).mp (hS n)
  · exact (h.isPackableLengthSetCollection_iff n (S n)).mpr (hS n)

/-- The reflection of a CGG `G` on `Fin m` along the pair `{0, t}`: vertices `{0, ..., t}` are
reflected via `i ↦ t - i`, while edges with both endpoints outside `{1, ..., t - 1}` are kept
unchanged. -/
def reflectAlongEdge {m : ℕ} (G : SimpleGraph (Fin m)) (t : Fin m) : SimpleGraph (Fin m) where
  Adj i j :=
    (i.val ≤ t.val ∧ j.val ≤ t.val ∧
      G.Adj ⟨t.val - i.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩
            ⟨t.val - j.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩) ∨
    ((i.val = 0 ∨ t.val ≤ i.val) ∧ (j.val = 0 ∨ t.val ≤ j.val) ∧ G.Adj i j)
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨hi, hj, hadj⟩ | ⟨hi, hj, hadj⟩
    · exact Or.inl ⟨hj, hi, hadj.symm⟩
    · exact Or.inr ⟨hj, hi, hadj.symm⟩⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with ⟨_, _, hadj⟩ | ⟨_, _, hadj⟩
    · exact G.loopless.irrefl _ hadj
    · exact G.loopless.irrefl _ hadj⟩

theorem reflectAlongEdge_adj_iff {m : ℕ} (G : SimpleGraph (Fin m)) (t i j : Fin m) :
    (reflectAlongEdge G t).Adj i j ↔
      (i.val ≤ t.val ∧ j.val ≤ t.val ∧
        G.Adj ⟨t.val - i.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩
              ⟨t.val - j.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩) ∨
      ((i.val = 0 ∨ t.val ≤ i.val) ∧ (j.val = 0 ∨ t.val ≤ j.val) ∧ G.Adj i j) :=
  Iff.rfl

/-! ### Concrete canonical plane Hamiltonian CGGs (`C_k` and `Θ₁` through `Θ₅`) -/

/-- The convex plane `k`-cycle `C_k` (for `k ≥ 3`; empty graph for `k < 3`). -/
def convexCycle (k : ℕ) : SimpleGraph (Fin k) where
  Adj u v := 3 ≤ k ∧ u ≠ v ∧ IsExtremalPair u v
  symm := ⟨fun _ _ h ↦ ⟨h.1, h.2.1.symm, (isExtremalPair_comm _ _).mp h.2.2⟩⟩
  loopless := ⟨fun _ h ↦ h.2.1 rfl⟩

theorem convexCycle_adj_iff (k : ℕ) (u v : Fin k) :
    (convexCycle k).Adj u v ↔ 3 ≤ k ∧ u ≠ v ∧ IsExtremalPair u v :=
  Iff.rfl

/-- Every convex plane cycle `C_k` is a plane CGG. -/
theorem isPlaneCGG_convexCycle (k : ℕ) : IsPlaneCGG (convexCycle k) := by
  intro u v x y huv _
  exact not_cyclicCrosses_of_isExtremalPair huv.2.2 x y

/-- For `k ≥ 3`, the convex plane `k`-cycle has exactly `k` edges. -/
theorem cggEdgeCount_convexCycle {k : ℕ} (hk : 3 ≤ k) :
    cggEdgeCount (convexCycle k) = k := by
  classical
  rw [cggEdgeCount_eq_card_edgeFinset]
  let f : Fin k → Sym2 (Fin k) := fun i ↦ s(i, finShift 1 i)
  have hf_mem : ∀ i : Fin k, f i ∈ (convexCycle k).edgeFinset := by
    intro i
    rw [SimpleGraph.mem_edgeFinset]
    have hcw : cwDist i (finShift 1 i) = 1 := by
      rw [cwDist_finShift_right, Nat.mod_eq_of_lt (by omega)]
    have hne : i ≠ finShift 1 i := cwDist_pos_iff.mp (by rw [hcw]; exact Nat.one_pos)
    have hsum := cwDist_add_cwDist_eq hne
    refine ⟨hk, hne, ?_⟩
    change IsExtremalPair i (finShift 1 i)
    rw [IsExtremalPair_def, cyclicLen_def]
    omega
  have hf_inj : Function.Injective f := by
    intro i j hij
    rw [Sym2.eq_iff] at hij
    rcases hij with ⟨rfl, _⟩ | ⟨rfl, h2⟩
    · rfl
    · have hsh : finShift 2 j = j := by
        simpa [finShift_add] using h2
      have hcw := cwDist_finShift_right j 2
      have hmod : 2 % k = 2 := Nat.mod_eq_of_lt (by omega)
      rw [hsh, cwDist_self, hmod] at hcw
      omega
  have heq : (convexCycle k).edgeFinset = Finset.univ.image f := by
    ext e
    rw [Finset.mem_image]
    constructor
    · intro he
      rw [SimpleGraph.mem_edgeFinset] at he
      induction e using Sym2.ind with
      | _ u v =>
        have hlen : cyclicLen u v = 1 := he.2.2
        rw [cyclicLen_def] at hlen
        rcases min_cases (cwDist u v) (cwDist v u) with ⟨hmin, _⟩ | ⟨hmin, _⟩
        · rw [hmin] at hlen
          refine ⟨u, Finset.mem_univ _, ?_⟩
          have hv : finShift 1 u = v := by rw [← hlen, finShift_cwDist]
          simp [f, hv]
        · rw [hmin] at hlen
          refine ⟨v, Finset.mem_univ _, ?_⟩
          have hu : finShift 1 v = u := by rw [← hlen, finShift_cwDist]
          simp [f, hu, Sym2.eq_swap]
    · rintro ⟨i, _, rfl⟩
      exact hf_mem i
  rw [heq, Finset.card_image_of_injective _ hf_inj, Finset.card_fin]

/-- The edge set of `C_k` is a convex set of edges. -/
theorem isConvexEdgeSet_convexCycle {k : ℕ}
    (A : Finset (Sym2 (Fin k))) (hA : ∀ e ∈ A, e ∈ (convexCycle k).edgeSet) :
    IsConvexEdgeSet (convexCycle k) A := by
  refine isConvexEdgeSet_of_isExtremalPair hA ?_
  intro e he
  have hmem := hA e he
  induction e using Sym2.ind with
  | _ u v => exact hmem.2.2

/-- The chord set of `Θ₁` on `Fin 4`: `{0, 2}`. -/
def theta1Chords : Finset (Sym2 (Fin 4)) :=
  {s(0, 2)}

theorem theta1Chords_def : theta1Chords = {s(0, 2)} := rfl

/-- The chord set of `Θ₂` on `Fin 5`: `{0, 2}, {0, 3}`. -/
def theta2Chords : Finset (Sym2 (Fin 5)) :=
  {s(0, 2), s(0, 3)}

theorem theta2Chords_def : theta2Chords = {s(0, 2), s(0, 3)} := rfl

/-- The chord set of `Θ₃` on `Fin 6`: `{0, 2}, {2, 5}, {3, 5}`. -/
def theta3Chords : Finset (Sym2 (Fin 6)) :=
  {s(0, 2), s(2, 5), s(3, 5)}

theorem theta3Chords_def : theta3Chords = {s(0, 2), s(2, 5), s(3, 5)} := rfl

/-- The chord set of `Θ₄` on `Fin 6`: `{0, 2}, {0, 3}, {0, 4}`. -/
def theta4Chords : Finset (Sym2 (Fin 6)) :=
  {s(0, 2), s(0, 3), s(0, 4)}

theorem theta4Chords_def : theta4Chords = {s(0, 2), s(0, 3), s(0, 4)} := rfl

/-- The chord set of `Θ₅` on `Fin 6`: `{0, 2}, {2, 4}, {4, 0}`. -/
def theta5Chords : Finset (Sym2 (Fin 6)) :=
  {s(0, 2), s(2, 4), s(4, 0)}

theorem theta5Chords_def : theta5Chords = {s(0, 2), s(2, 4), s(4, 0)} := rfl

/-- `Θ₁`: the plane convex 4-cycle with chord `{0, 2}`. -/
def theta1 : SimpleGraph (Fin 4) :=
  convexCycle 4 ⊔ SimpleGraph.fromEdgeSet (theta1Chords : Set (Sym2 (Fin 4)))

theorem theta1_def :
    theta1 = convexCycle 4 ⊔ SimpleGraph.fromEdgeSet (theta1Chords : Set (Sym2 (Fin 4))) :=
  rfl

/-- `Θ₂`: the plane convex 5-cycle with chords `{0, 2}` and `{0, 3}`. -/
def theta2 : SimpleGraph (Fin 5) :=
  convexCycle 5 ⊔ SimpleGraph.fromEdgeSet (theta2Chords : Set (Sym2 (Fin 5)))

theorem theta2_def :
    theta2 = convexCycle 5 ⊔ SimpleGraph.fromEdgeSet (theta2Chords : Set (Sym2 (Fin 5))) :=
  rfl

/-- `Θ₃`: the plane convex 6-cycle with zigzag chords `{0, 2}`, `{2, 5}`, and `{3, 5}`. -/
def theta3 : SimpleGraph (Fin 6) :=
  convexCycle 6 ⊔ SimpleGraph.fromEdgeSet (theta3Chords : Set (Sym2 (Fin 6)))

theorem theta3_def :
    theta3 = convexCycle 6 ⊔ SimpleGraph.fromEdgeSet (theta3Chords : Set (Sym2 (Fin 6))) :=
  rfl

/-- `Θ₄`: the plane convex 6-cycle with fan chords `{0, 2}`, `{0, 3}`, and `{0, 4}`. -/
def theta4 : SimpleGraph (Fin 6) :=
  convexCycle 6 ⊔ SimpleGraph.fromEdgeSet (theta4Chords : Set (Sym2 (Fin 6)))

theorem theta4_def :
    theta4 = convexCycle 6 ⊔ SimpleGraph.fromEdgeSet (theta4Chords : Set (Sym2 (Fin 6))) :=
  rfl

/-- `Θ₅`: the plane convex 6-cycle with inscribed triangle chords `{0, 2}`, `{2, 4}`, `{4, 0}`. -/
def theta5 : SimpleGraph (Fin 6) :=
  convexCycle 6 ⊔ SimpleGraph.fromEdgeSet (theta5Chords : Set (Sym2 (Fin 6)))

theorem theta5_def :
    theta5 = convexCycle 6 ⊔ SimpleGraph.fromEdgeSet (theta5Chords : Set (Sym2 (Fin 6))) :=
  rfl

private theorem cggEdgeCount_convexCycle_sup_chords {k : ℕ} (hk : 3 ≤ k)
    (chords : Finset (Sym2 (Fin k)))
    (hnd : ∀ e ∈ chords, ¬ e.IsDiag)
    (hnonext : ∀ e ∈ chords, edgeCyclicLen e ≠ 1) :
    cggEdgeCount (convexCycle k ⊔ SimpleGraph.fromEdgeSet (chords : Set (Sym2 (Fin k)))) =
      k + chords.card := by
  classical
  set G := convexCycle k ⊔ SimpleGraph.fromEdgeSet (chords : Set (Sym2 (Fin k)))
  have hedge : G.edgeFinset = (convexCycle k).edgeFinset ∪ chords := by
    ext e
    simp only [G, SimpleGraph.mem_edgeFinset, Finset.mem_union, SimpleGraph.edgeSet_sup,
      Set.mem_union, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff, Finset.mem_coe]
    constructor
    · rintro (h | ⟨h, _⟩)
      · exact Or.inl h
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr ⟨h, hnd e h⟩
  have hdisj : Disjoint (convexCycle k).edgeFinset chords := by
    rw [Finset.disjoint_left]
    intro e he hc
    rw [SimpleGraph.mem_edgeFinset] at he
    have h1 : edgeCyclicLen e = 1 := by
      induction e using Sym2.ind with
      | _ u v => exact he.2.2
    exact hnonext e hc h1
  rw [cggEdgeCount_eq_card_edgeFinset]
  convert congrArg Finset.card hedge
  rw [Finset.card_union_of_disjoint hdisj]
  exact (congrArg (· + chords.card) (cggEdgeCount_convexCycle hk)).symm

private theorem isPlaneCGG_convexCycle_sup_chords {k : ℕ}
    (chords : Finset (Sym2 (Fin k)))
    (hchords : ∀ u v x y : Fin k, s(u, v) ∈ chords → s(x, y) ∈ chords →
      ¬ CyclicCrosses u v x y) :
    IsPlaneCGG (convexCycle k ⊔ SimpleGraph.fromEdgeSet (chords : Set (Sym2 (Fin k)))) := by
  intro u v x y huv hxy
  rcases huv with huv | ⟨huv, _⟩
  · exact not_cyclicCrosses_of_isExtremalPair huv.2.2 x y
  · rcases hxy with hxy | ⟨hxy, _⟩
    · intro hc
      exact not_cyclicCrosses_of_isExtremalPair hxy.2.2 u v ((cyclicCrosses_symm _ _ _ _).mp hc)
    · exact hchords u v x y huv hxy

private theorem not_cyclicCrosses_of_mem_shared_vertex {n : ℕ} {a b c d : Fin n}
    (h : a = c ∨ a = d ∨ b = c ∨ b = d) : ¬ CyclicCrosses a b c d := by
  intro hc
  rcases h with rfl | rfl | rfl | rfl
  · exact cyclicCrosses_ne_fst_fst hc rfl
  · exact cyclicCrosses_ne_fst_snd hc rfl
  · exact cyclicCrosses_ne_snd_fst hc rfl
  · exact cyclicCrosses_ne_snd_snd hc rfl

/-- `Θ₁` has `5` edges. -/
theorem cggEdgeCount_theta1 : cggEdgeCount theta1 = 5 := by
  rw [theta1, cggEdgeCount_convexCycle_sup_chords (by omega)]
  · rfl
  · decide
  · decide

/-- `Θ₂` has `7` edges. -/
theorem cggEdgeCount_theta2 : cggEdgeCount theta2 = 7 := by
  rw [theta2, cggEdgeCount_convexCycle_sup_chords (by omega)]
  · rfl
  · decide
  · decide

/-- `Θ₃` has `9` edges. -/
theorem cggEdgeCount_theta3 : cggEdgeCount theta3 = 9 := by
  rw [theta3, cggEdgeCount_convexCycle_sup_chords (by omega)]
  · rfl
  · decide
  · decide

/-- `Θ₄` has `9` edges. -/
theorem cggEdgeCount_theta4 : cggEdgeCount theta4 = 9 := by
  rw [theta4, cggEdgeCount_convexCycle_sup_chords (by omega)]
  · rfl
  · decide
  · decide

/-- `Θ₅` has `9` edges. -/
theorem cggEdgeCount_theta5 : cggEdgeCount theta5 = 9 := by
  rw [theta5, cggEdgeCount_convexCycle_sup_chords (by omega)]
  · rfl
  · decide
  · decide

/-- `Θ₁` is a plane CGG. -/
theorem isPlaneCGG_theta1 : IsPlaneCGG theta1 := by
  refine isPlaneCGG_convexCycle_sup_chords theta1Chords ?_
  intro u v x y huv hxy
  simp only [theta1Chords, Finset.mem_singleton, Sym2.eq_iff] at huv hxy
  rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    exact not_cyclicCrosses_of_mem_shared_vertex (by tauto)

/-- `Θ₂` is a plane CGG. -/
theorem isPlaneCGG_theta2 : IsPlaneCGG theta2 := by
  refine isPlaneCGG_convexCycle_sup_chords theta2Chords ?_
  intro u v x y huv hxy
  simp only [theta2Chords, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff] at huv hxy
  rcases huv with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
    rcases hxy with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
    exact not_cyclicCrosses_of_mem_shared_vertex (by tauto)

/-- `Θ₃` is a plane CGG. -/
theorem isPlaneCGG_theta3 : IsPlaneCGG theta3 := by
  refine isPlaneCGG_convexCycle_sup_chords theta3Chords ?_
  intro u v x y huv hxy
  have hdisj0235 : ¬ CyclicCrosses (0 : Fin 6) 2 3 5 := by
    rw [cyclicCrosses_iff_lt (by decide) (by decide)]
    decide
  simp only [theta3Chords, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff] at huv hxy
  rcases huv with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
      (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
    rcases hxy with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
      (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  all_goals first
    | exact not_cyclicCrosses_of_mem_shared_vertex (by tauto)
    | exact hdisj0235
    | exact fun h ↦ hdisj0235 ((cyclicCrosses_swap_right _ _ _ _).mp h)
    | exact fun h ↦ hdisj0235 ((cyclicCrosses_swap_left _ _ _ _).mp h)
    | exact fun h ↦ hdisj0235 ((cyclicCrosses_swap_left _ _ _ _).mp
        ((cyclicCrosses_swap_right _ _ _ _).mp h))

/-- `Θ₄` is a plane CGG. -/
theorem isPlaneCGG_theta4 : IsPlaneCGG theta4 := by
  refine isPlaneCGG_convexCycle_sup_chords theta4Chords ?_
  intro u v x y huv hxy
  simp only [theta4Chords, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff] at huv hxy
  rcases huv with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
      (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
    rcases hxy with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
      (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
    exact not_cyclicCrosses_of_mem_shared_vertex (by tauto)

/-- `Θ₅` is a plane CGG. -/
theorem isPlaneCGG_theta5 : IsPlaneCGG theta5 := by
  refine isPlaneCGG_convexCycle_sup_chords theta5Chords ?_
  intro u v x y huv hxy
  simp only [theta5Chords, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff] at huv hxy
  rcases huv with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
      (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
    rcases hxy with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
      (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
    exact not_cyclicCrosses_of_mem_shared_vertex (by tauto)

/-- The three chords `{0, 2}`, `{2, 4}`, `{4, 0}` of `Θ₅` form a convex set of edges. -/
theorem isConvexEdgeSet_theta5Chords : IsConvexEdgeSet theta5 theta5Chords := by
  refine ⟨?_, ?_⟩
  · intro e he
    rw [theta5, SimpleGraph.edgeSet_sup, SimpleGraph.edgeSet_fromEdgeSet]
    refine Or.inr ⟨he, ?_⟩
    revert e he
    decide
  · intro e he u v huv
    have hverts : ∀ f ∈ theta5Chords, ∀ x y : Fin 6, f = s(x, y) →
        (x = 0 ∨ x = 2 ∨ x = 4) ∧ (y = 0 ∨ y = 2 ∨ y = 4) := by
      intro f hf x y hxy
      simp only [theta5Chords, Finset.mem_insert, Finset.mem_singleton, hxy, Sym2.eq_iff] at hf
      rcases hf with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
        (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
    simp only [theta5Chords, Finset.mem_insert, Finset.mem_singleton, huv, Sym2.eq_iff] at he
    rcases he with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
      (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · right
      intro f hf x y hxy
      rcases hverts f hf x y hxy with ⟨hx, hy⟩
      refine ⟨?_, ?_⟩
      · rcases hx with rfl | rfl | rfl <;> rw [InClosedCwArc_def] <;> decide
      · rcases hy with rfl | rfl | rfl <;> rw [InClosedCwArc_def] <;> decide
    · left
      intro f hf x y hxy
      rcases hverts f hf x y hxy with ⟨hx, hy⟩
      refine ⟨?_, ?_⟩
      · rcases hx with rfl | rfl | rfl <;> rw [InClosedCwArc_def] <;> decide
      · rcases hy with rfl | rfl | rfl <;> rw [InClosedCwArc_def] <;> decide
    · right
      intro f hf x y hxy
      rcases hverts f hf x y hxy with ⟨hx, hy⟩
      refine ⟨?_, ?_⟩
      · rcases hx with rfl | rfl | rfl <;> rw [InClosedCwArc_def] <;> decide
      · rcases hy with rfl | rfl | rfl <;> rw [InClosedCwArc_def] <;> decide
    · left
      intro f hf x y hxy
      rcases hverts f hf x y hxy with ⟨hx, hy⟩
      refine ⟨?_, ?_⟩
      · rcases hx with rfl | rfl | rfl <;> rw [InClosedCwArc_def] <;> decide
      · rcases hy with rfl | rfl | rfl <;> rw [InClosedCwArc_def] <;> decide
    · right
      intro f hf x y hxy
      rcases hverts f hf x y hxy with ⟨hx, hy⟩
      refine ⟨?_, ?_⟩
      · rcases hx with rfl | rfl | rfl <;> rw [InClosedCwArc_def] <;> decide
      · rcases hy with rfl | rfl | rfl <;> rw [InClosedCwArc_def] <;> decide
    · left
      intro f hf x y hxy
      rcases hverts f hf x y hxy with ⟨hx, hy⟩
      refine ⟨?_, ?_⟩
      · rcases hx with rfl | rfl | rfl <;> rw [InClosedCwArc_def] <;> decide
      · rcases hy with rfl | rfl | rfl <;> rw [InClosedCwArc_def] <;> decide

/-- The outer 6-cycle edges of `Θ₅` form a convex set of edges. -/
theorem isConvexEdgeSet_theta5_outer :
    IsConvexEdgeSet theta5 (by classical exact (convexCycle 6).edgeFinset) := by
  classical
  refine isConvexEdgeSet_of_isExtremalPair ?_ ?_
  · intro e he
    rw [SimpleGraph.mem_edgeFinset] at he
    rw [theta5, SimpleGraph.edgeSet_sup]
    exact Or.inl he
  · intro e he
    rw [SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ u v => exact he.2.2

end Papers.arxiv_2111_03933

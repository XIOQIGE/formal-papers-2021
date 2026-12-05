module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kelly Guest, Andrew Johnson, Peter Johnson,
   William Jones, Yuki Takahashi, Zhichun (Joy) Zhang, "Graphs with prescribed radius, diameter,
   and center", arXiv:2111.00415 (v1), https://arxiv.org/abs/2111.00415. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.VertexSpan.Metric
public import Mathlib.Data.Rat.Floor
public import Papers.arxiv_2111_00415.StandardMethod

/-!
# Alternative Single-Center Families for Prescribed Radius, Diameter, and Center

This module formalizes under standard Lean axioms the two alternative single-center graph families
for radius $r \ge 2$ with diameters $r + 1$ and $r + \lceil r / 3 \rceil$, together with their
induced ray and outer-path embeddings, closed-form shortest-path distances, eccentricities,
radii, diameters, unique central vertices, and arbitrary-center realizations via central-vertex
replacement:

1. **Concentric four-cycles with radial paths (`fig4RadPlusOneGraph r`)**:
   central vertex `.inl ()` joined to an inner $4$-cycle (`m = 0`), four induced corner rays $P_r$
   (`fig4RadPlusOneRayEmb`), and an outer $4$-cycle (`m.val + 1 = r`), achieving radius $r$,
   diameter $r + 1$, and unique central vertex `.inl ()` for every $r \ge 2$.
2. **Symmetric triangular-grid hourglass (`fig4CeilThirdGraph r`)**:
   central vertex `.inl ()` joined to two triangular grids of $r$ layers whose outer layers embed
   induced paths $P_{r+1}$ (`fig4CeilThirdOuterEmb`) linked at their left and right endpoints,
   achieving radius $r$, diameter $r + \lceil r / 3 \rceil$, and unique central vertex `.inl ()`
   for every $r \ge 2$.

## Main declarations

* Concentric $C_4$ radial family (`d = r + 1`): `fig4RadPlusOneGraph`, `fig4RadPlusOneRayEmb`,
  `dist_fig4RadPlusOneGraph_inl_inr`, `dist_fig4RadPlusOneGraph_inr_inr`,
  `connected_fig4RadPlusOneGraph`, `eccent_fig4RadPlusOneGraph_inl`,
  `eccent_fig4RadPlusOneGraph_inr`, `toNat_radius_fig4RadPlusOneGraph`,
  `diam_fig4RadPlusOneGraph`, `center_fig4RadPlusOneGraph`, `fig4RadPlusOneGraph_spec`,
  `exists_fig4RadPlusOne_center_iso`.
* Triangular-grid hourglass family (`d = r + ⌈r / 3⌉`): `fig4CeilThirdGraph`,
  `fig4CeilThirdOuterEmb`, `dist_fig4CeilThirdGraph_inl_inr`, `dist_fig4CeilThirdGraph_inr_inr`,
  `connected_fig4CeilThirdGraph`, `eccent_fig4CeilThirdGraph_inl`,
  `le_eccent_fig4CeilThirdGraph_inr`, `nat_ceil_div_three`, `toNat_radius_fig4CeilThirdGraph`,
  `diam_fig4CeilThirdGraph_nat`, `diam_fig4CeilThirdGraph`, `center_fig4CeilThirdGraph`,
  `fig4CeilThirdGraph_spec`, `exists_fig4CeilThird_center_iso`.

## Source correspondence

Corresponds to `GraphsPrescribed.tex` (`arXiv:2111.00415v1`),
Section 2.3, lines 158--167 and `fig4.jpg`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2111_00415

/-! ### Shared walk-potential and `min` helpers -/

private theorem le_walk_len_of_step {V : Type*} {G : SimpleGraph V} (f : V → ℕ) {b : V}
    (hb : f b = 0) (hstep : ∀ {u v : V}, G.Adj u v → f u ≤ f v + 1) :
    ∀ {a : V} (p : G.Walk a b), f a ≤ p.length
  | _, .nil => by simp [hb]
  | _, .cons hadj q => by
    rw [SimpleGraph.Walk.length_cons]
    exact (hstep hadj).trans (Nat.add_le_add_right (le_walk_len_of_step f hb hstep q) 1)

private theorem le_dist_of_step {V : Type*} {G : SimpleGraph V} (f : V → ℕ) {b : V}
    (hb : f b = 0) (hstep : ∀ {u v : V}, G.Adj u v → f u ≤ f v + 1)
    {a : V} (hr : G.Reachable a b) : f a ≤ G.dist a b := by
  obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
  exact hp ▸ le_walk_len_of_step f hb hstep p

private theorem natCard_gt_one_of_nontrivial {V : Type*} [Finite V] [Nontrivial V] :
    1 < Nat.card V := by
  have := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card]
  exact Fintype.one_lt_card

private theorem min3_step_le {a₁ b₁ c₁ a₂ b₂ c₂ : ℕ}
    (ha : a₁ ≤ a₂ + 1) (hb : b₁ ≤ b₂ + 1) (hc : c₁ ≤ c₂ + 1) :
    min a₁ (min b₁ c₁) ≤ min a₂ (min b₂ c₂) + 1 := by
  omega

private theorem min4_step_le {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℕ}
    (ha : a₁ ≤ a₂ + 1) (hb : b₁ ≤ b₂ + 1) (hc : c₁ ≤ c₂ + 1) (hd : d₁ ≤ d₂ + 1) :
    min a₁ (min b₁ (min c₁ d₁)) ≤ min a₂ (min b₂ (min c₂ d₂)) + 1 := by
  omega

private theorem edist_pathGraph_eq_natDist {n : ℕ} (hn : 1 ≤ n) (i j : Fin n) :
    (SimpleGraph.pathGraph n).edist i j = Nat.dist i.val j.val := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [← (SimpleGraph.connected_pathGraph_add_one k i j).coe_dist_eq_edist,
    SimpleGraph.dist_pathGraph_eq_natDist]

/-! ### Concentric four-cycles with radial paths (`d = r + 1`) -/

/-- Single-center graph of radius `r` and diameter `r + 1` (`2 ≤ r`), consisting of a hub
`.inl ()` joined to the inner `4`-cycle `m.val = 0` of four radial paths `pathGraph r`, whose
outer endpoints `m.val + 1 = r` form a second concentric `4`-cycle. -/
def fig4RadPlusOneGraph (r : ℕ) : SimpleGraph (Unit ⊕ Fin 4 × Fin r) where
  Adj
    | .inl (), .inl () => False
    | .inl (), .inr (_, m) => m.val = 0
    | .inr (_, m), .inl () => m.val = 0
    | .inr (c₁, m₁), .inr (c₂, m₂) =>
        (c₁ = c₂ ∧ (SimpleGraph.pathGraph r).Adj m₁ m₂) ∨
          (m₁.val = 0 ∧ m₂.val = 0 ∧ (SimpleGraph.cycleGraph 4).Adj c₁ c₂) ∨
          (m₁.val + 1 = r ∧ m₂.val + 1 = r ∧ (SimpleGraph.cycleGraph 4).Adj c₁ c₂)
  symm := by
    refine ⟨fun a b hab ↦ ?_⟩
    cases a with
    | inl _ => cases b <;> exact hab
    | inr _ =>
      cases b with
      | inl _ => exact hab
      | inr _ =>
        rcases hab with ⟨hc, hp⟩ | ⟨h1, h2, hcyc⟩ | ⟨h1, h2, hcyc⟩
        · exact .inl ⟨hc.symm, hp.symm⟩
        · exact .inr (.inl ⟨h2, h1, hcyc.symm⟩)
        · exact .inr (.inr ⟨h2, h1, hcyc.symm⟩)
  loopless := by
    refine ⟨fun a ha ↦ ?_⟩
    cases a with
    | inl _ => exact ha
    | inr p =>
      rcases ha with ⟨_, hp⟩ | ⟨_, _, hcyc⟩ | ⟨_, _, hcyc⟩
      · exact (SimpleGraph.pathGraph r).loopless.irrefl p.2 hp
      · exact (SimpleGraph.cycleGraph 4).loopless.irrefl p.1 hcyc
      · exact (SimpleGraph.cycleGraph 4).loopless.irrefl p.1 hcyc

/-- Definitional characterization of adjacency in `fig4RadPlusOneGraph r`. -/
theorem fig4RadPlusOneGraph_def (r : ℕ) (a b : Unit ⊕ Fin 4 × Fin r) :
    (fig4RadPlusOneGraph r).Adj a b ↔
      match a, b with
      | .inl (), .inl () => False
      | .inl (), .inr (_, m) => m.val = 0
      | .inr (_, m), .inl () => m.val = 0
      | .inr (c₁, m₁), .inr (c₂, m₂) =>
          (c₁ = c₂ ∧ (SimpleGraph.pathGraph r).Adj m₁ m₂) ∨
            (m₁.val = 0 ∧ m₂.val = 0 ∧ (SimpleGraph.cycleGraph 4).Adj c₁ c₂) ∨
            (m₁.val + 1 = r ∧ m₂.val + 1 = r ∧ (SimpleGraph.cycleGraph 4).Adj c₁ c₂) := by
  rfl

/-- The hub `.inl ()` is not adjacent to itself in `fig4RadPlusOneGraph r`. -/
theorem fig4RadPlusOneGraph_adj_inl_inl (r : ℕ) :
    ¬ (fig4RadPlusOneGraph r).Adj (.inl ()) (.inl ()) := by
  exact (fig4RadPlusOneGraph r).loopless.irrefl (.inl ())

/-- Adjacency between `.inl ()` and `.inr (c, m)` in `fig4RadPlusOneGraph r`. -/
@[simp, grind =] theorem fig4RadPlusOneGraph_adj_inl_inr (r : ℕ) (c : Fin 4) (m : Fin r) :
    (fig4RadPlusOneGraph r).Adj (.inl ()) (.inr (c, m)) ↔ m.val = 0 := by
  rfl

/-- Adjacency between `.inr (c, m)` and `.inl ()` in `fig4RadPlusOneGraph r`. -/
@[simp, grind =] theorem fig4RadPlusOneGraph_adj_inr_inl (r : ℕ) (c : Fin 4) (m : Fin r) :
    (fig4RadPlusOneGraph r).Adj (.inr (c, m)) (.inl ()) ↔ m.val = 0 := by
  rfl

/-- Adjacency between `.inr (c₁, m₁)` and `.inr (c₂, m₂)` in `fig4RadPlusOneGraph r`. -/
@[simp, grind =] theorem fig4RadPlusOneGraph_adj_inr_inr (r : ℕ) (c₁ c₂ : Fin 4) (m₁ m₂ : Fin r) :
    (fig4RadPlusOneGraph r).Adj (.inr (c₁, m₁)) (.inr (c₂, m₂)) ↔
      (c₁ = c₂ ∧ (SimpleGraph.pathGraph r).Adj m₁ m₂) ∨
        (m₁.val = 0 ∧ m₂.val = 0 ∧ (SimpleGraph.cycleGraph 4).Adj c₁ c₂) ∨
        (m₁.val + 1 = r ∧ m₂.val + 1 = r ∧ (SimpleGraph.cycleGraph 4).Adj c₁ c₂) := by
  rfl

/-- Decidable adjacency on `fig4RadPlusOneGraph r`. -/
instance instDecidableRelFig4RadPlusOneGraphAdj (r : ℕ) :
    DecidableRel (fig4RadPlusOneGraph r).Adj
  | .inl (), .inl () => isFalse (fig4RadPlusOneGraph_adj_inl_inl r)
  | .inl (), .inr (c, m) =>
      decidable_of_iff (m.val = 0) (fig4RadPlusOneGraph_adj_inl_inr r c m).symm
  | .inr (c, m), .inl () =>
      decidable_of_iff (m.val = 0) (fig4RadPlusOneGraph_adj_inr_inl r c m).symm
  | .inr (c₁, m₁), .inr (c₂, m₂) =>
      decidable_of_iff
        ((c₁ = c₂ ∧ (SimpleGraph.pathGraph r).Adj m₁ m₂) ∨
          (m₁.val = 0 ∧ m₂.val = 0 ∧ (SimpleGraph.cycleGraph 4).Adj c₁ c₂) ∨
          (m₁.val + 1 = r ∧ m₂.val + 1 = r ∧ (SimpleGraph.cycleGraph 4).Adj c₁ c₂))
        (fig4RadPlusOneGraph_adj_inr_inr r c₁ c₂ m₁ m₂).symm

/-- Induced subgraph embedding of the `c`-th radial `pathGraph r` into `fig4RadPlusOneGraph r`. -/
def fig4RadPlusOneRayEmb (r : ℕ) (c : Fin 4) :
    SimpleGraph.pathGraph r ↪g fig4RadPlusOneGraph r where
  toFun m := .inr (c, m)
  inj' := fun _ _ h ↦ by injection h with hp; exact (Prod.mk.inj hp).2
  map_rel_iff' {m₁ m₂} := by
    change (fig4RadPlusOneGraph r).Adj (.inr (c, m₁)) (.inr (c, m₂)) ↔ _
    simp [fig4RadPlusOneGraph_adj_inr_inr]

/-- Evaluation of `fig4RadPlusOneRayEmb` on a path vertex `m`. -/
@[simp, grind =] theorem fig4RadPlusOneRayEmb_apply (r : ℕ) (c : Fin 4) (m : Fin r) :
    fig4RadPlusOneRayEmb r c m = .inr (c, m) := by
  rfl

private def fig4InnerCycleHom {r : ℕ} (hr : 1 ≤ r) :
    SimpleGraph.cycleGraph 4 →g fig4RadPlusOneGraph r where
  toFun c := .inr (c, ⟨0, hr⟩)
  map_rel' h := by rw [fig4RadPlusOneGraph_adj_inr_inr]; exact .inr (.inl ⟨rfl, rfl, h⟩)

private def fig4OuterCycleHom {r : ℕ} (hr : 1 ≤ r) :
    SimpleGraph.cycleGraph 4 →g fig4RadPlusOneGraph r where
  toFun c := .inr (c, ⟨r - 1, by omega⟩)
  map_rel' h := by
    rw [fig4RadPlusOneGraph_adj_inr_inr]
    exact .inr (.inr ⟨by dsimp; omega, by dsimp; omega, h⟩)

private def fig4RadPlusOneDist (r : ℕ) :
    (Unit ⊕ Fin 4 × Fin r) → (Unit ⊕ Fin 4 × Fin r) → ℕ
  | .inl (), .inl () => 0
  | .inl (), .inr (_, m) => m.val + 1
  | .inr (_, m), .inl () => m.val + 1
  | .inr (c₁, m₁), .inr (c₂, m₂) =>
      if c₁ = c₂ then Nat.dist m₁.val m₂.val
      else min (m₁.val + SimpleGraph.cycleDist 4 c₁ c₂ + m₂.val)
        ((r - 1 - m₁.val) + SimpleGraph.cycleDist 4 c₁ c₂ + (r - 1 - m₂.val))

private theorem cycleDist4_le_two (c₁ c₂ : Fin 4) : SimpleGraph.cycleDist 4 c₁ c₂ ≤ 2 := by
  revert c₁ c₂; decide

private theorem cycleDist4_pos_of_ne {c₁ c₂ : Fin 4} (hne : c₁ ≠ c₂) :
    1 ≤ SimpleGraph.cycleDist 4 c₁ c₂ := by
  revert c₁ c₂ hne; decide

private theorem cycleDist4_step_le {c₁ c₂ : Fin 4} (h : (SimpleGraph.cycleGraph 4).Adj c₁ c₂)
    (c₃ : Fin 4) : SimpleGraph.cycleDist 4 c₁ c₃ ≤ SimpleGraph.cycleDist 4 c₂ c₃ + 1 := by
  revert c₁ c₂ c₃ h; decide

private theorem cycleDist4_antipode (c : Fin 4) :
    c ≠ c + 2 ∧ SimpleGraph.cycleDist 4 c (c + 2) = 2 := by
  revert c; decide

private theorem fig4RadPlusOneDist_diag {r : ℕ} (a : Unit ⊕ Fin 4 × Fin r) :
    fig4RadPlusOneDist r a a = 0 := by
  rcases a with ⟨⟩ | ⟨c, m⟩ <;> simp [fig4RadPlusOneDist]

private theorem edist_fig4RadPlusOneGraph_le {r : ℕ} (hr : 2 ≤ r)
    (a b : Unit ⊕ Fin 4 × Fin r) :
    (fig4RadPlusOneGraph r).edist a b ≤ fig4RadPlusOneDist r a b := by
  have hr1 : 1 ≤ r := by omega
  let z0 : Fin r := ⟨0, hr1⟩
  let zr : Fin r := ⟨r - 1, by omega⟩
  have hray : ∀ (c : Fin 4) (m₁ m₂ : Fin r),
      (fig4RadPlusOneGraph r).edist (.inr (c, m₁)) (.inr (c, m₂)) ≤ Nat.dist m₁.val m₂.val :=
    fun c m₁ m₂ ↦ by
      have h := (fig4RadPlusOneRayEmb r c).toHom.edist_le m₁ m₂
      change (fig4RadPlusOneGraph r).edist (fig4RadPlusOneRayEmb r c m₁)
        (fig4RadPlusOneRayEmb r c m₂) ≤ (SimpleGraph.pathGraph r).edist m₁ m₂ at h
      rw [fig4RadPlusOneRayEmb_apply, fig4RadPlusOneRayEmb_apply,
        edist_pathGraph_eq_natDist hr1] at h
      exact h
  have hinner : ∀ c₁ c₂ : Fin 4,
      (fig4RadPlusOneGraph r).edist (.inr (c₁, z0)) (.inr (c₂, z0)) ≤
        SimpleGraph.cycleDist 4 c₁ c₂ := fun c₁ c₂ ↦ by
    have h := (fig4InnerCycleHom hr1).edist_le c₁ c₂
    rwa [SimpleGraph.edist_cycleGraph] at h
  have houter : ∀ c₁ c₂ : Fin 4,
      (fig4RadPlusOneGraph r).edist (.inr (c₁, zr)) (.inr (c₂, zr)) ≤
        SimpleGraph.cycleDist 4 c₁ c₂ := fun c₁ c₂ ↦ by
    have h := (fig4OuterCycleHom hr1).edist_le c₁ c₂
    rwa [SimpleGraph.edist_cycleGraph] at h
  have hhub : ∀ c : Fin 4, (fig4RadPlusOneGraph r).edist (.inl ()) (.inr (c, z0)) ≤ 1 :=
    fun c ↦ (SimpleGraph.edist_eq_one_iff_adj.mpr (by simp [z0])).le
  rcases a with ⟨⟩ | ⟨c₁, m₁⟩ <;> rcases b with ⟨⟩ | ⟨c₂, m₂⟩
  · simp [fig4RadPlusOneDist]
  · simp only [fig4RadPlusOneDist]; rw [Nat.add_comm, Nat.cast_add, Nat.cast_one]
    refine (SimpleGraph.edist_triangle (v := .inr (c₂, z0))).trans (add_le_add (hhub c₂) ?_)
    simpa [z0, Nat.dist_zero_left] using hray c₂ z0 m₂
  · simp only [fig4RadPlusOneDist, Nat.cast_add, Nat.cast_one]
    refine (SimpleGraph.edist_triangle (v := .inr (c₁, z0))).trans (add_le_add ?_ ?_)
    · simpa [z0, Nat.dist_zero_right] using hray c₁ m₁ z0
    · rw [SimpleGraph.edist_comm]; exact hhub c₁
  · simp only [fig4RadPlusOneDist]; split_ifs with hc
    · subst hc; exact hray c₁ m₁ m₂
    · rw [Nat.mono_cast.map_min]; refine le_min ?_ ?_
      · simp only [Nat.cast_add]
        refine (SimpleGraph.edist_triangle (v := .inr (c₂, z0))).trans (add_le_add ?_ ?_)
        · exact (SimpleGraph.edist_triangle (v := .inr (c₁, z0))).trans
            (add_le_add (by simpa [z0, Nat.dist_zero_right] using hray c₁ m₁ z0) (hinner c₁ c₂))
        · simpa [z0, Nat.dist_zero_left] using hray c₂ z0 m₂
      · simp only [Nat.cast_add]
        have hm₁ : Nat.dist m₁.val (r - 1) = r - 1 - m₁.val :=
          Nat.dist_eq_sub_of_le (by omega)
        have hm₂ : Nat.dist (r - 1) m₂.val = r - 1 - m₂.val :=
          (Nat.dist_comm _ _).trans (Nat.dist_eq_sub_of_le (by omega))
        refine (SimpleGraph.edist_triangle (v := .inr (c₂, zr))).trans (add_le_add ?_ ?_)
        · exact (SimpleGraph.edist_triangle (v := .inr (c₁, zr))).trans
            (add_le_add (by simpa [zr, hm₁] using hray c₁ m₁ zr) (houter c₁ c₂))
        · simpa [zr, hm₂] using hray c₂ zr m₂

private theorem dist_fig4RadPlusOneGraph_eq {r : ℕ} (hr : 2 ≤ r)
    (a b : Unit ⊕ Fin 4 × Fin r) :
    (fig4RadPlusOneGraph r).dist a b = fig4RadPlusOneDist r a b := by
  have hed := edist_fig4RadPlusOneGraph_le hr a b
  have hreach := SimpleGraph.reachable_of_edist_ne_top
    (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hed)
  refine le_antisymm (ENat.toNat_le_of_le_natCast hed) ?_
  refine le_dist_of_step (fun x ↦ fig4RadPlusOneDist r x b) (fig4RadPlusOneDist_diag b)
    (fun {u v} hadj ↦ ?_) hreach
  rcases u with ⟨⟩ | ⟨c₁, m₁⟩ <;> rcases v with ⟨⟩ | ⟨c₂, m₂⟩
  · exact (fig4RadPlusOneGraph_adj_inl_inl r hadj).elim
  · have hm₂ : m₂.val = 0 := (fig4RadPlusOneGraph_adj_inl_inr r c₂ m₂).mp hadj
    rcases b with ⟨⟩ | ⟨cb, mb⟩
    · simp [fig4RadPlusOneDist, hm₂]
    · have hmb := mb.isLt
      by_cases hc : c₂ = cb
      · simp only [fig4RadPlusOneDist, hm₂, hc, ↓reduceIte, Nat.dist]; omega
      · have hdpos := cycleDist4_pos_of_ne hc
        simp only [fig4RadPlusOneDist, hm₂, hc, ↓reduceIte]; omega
  · have hm₁ : m₁.val = 0 := (fig4RadPlusOneGraph_adj_inr_inl r c₁ m₁).mp hadj
    rcases b with ⟨⟩ | ⟨cb, mb⟩
    · simp [fig4RadPlusOneDist, hm₁]
    · by_cases hc : c₁ = cb
      · simp only [fig4RadPlusOneDist, hm₁, hc, ↓reduceIte, Nat.dist]; omega
      · have hdle := cycleDist4_le_two c₁ cb
        simp only [fig4RadPlusOneDist, hm₁, hc, ↓reduceIte]; omega
  · have hm₁lt := m₁.isLt; have hm₂lt := m₂.isLt
    rcases (fig4RadPlusOneGraph_adj_inr_inr r c₁ c₂ m₁ m₂).mp hadj with
      ⟨rfl, hp⟩ | ⟨hm₁, hm₂, hcyc⟩ | ⟨hm₁, hm₂, hcyc⟩
    · have hstep := SimpleGraph.pathGraph_adj.mp hp
      rcases b with ⟨⟩ | ⟨cb, mb⟩
      · simp only [fig4RadPlusOneDist]; omega
      · by_cases hc : c₁ = cb
        · simp only [fig4RadPlusOneDist, hc, ↓reduceIte, Nat.dist]; omega
        · simp only [fig4RadPlusOneDist, hc, ↓reduceIte]; omega
    · rcases b with ⟨⟩ | ⟨cb, mb⟩
      · simp [fig4RadPlusOneDist, hm₁, hm₂]
      · have hmb := mb.isLt
        have hd := cycleDist4_step_le hcyc cb
        have hd1 := cycleDist4_le_two c₁ cb
        have hd0 : SimpleGraph.cycleDist 4 cb cb = 0 := SimpleGraph.cycleDist_self cb
        by_cases hc1 : c₁ = cb <;> by_cases hc2 : c₂ = cb
        · subst hc1; simp only [fig4RadPlusOneDist, hc2, ↓reduceIte, hm₁, hm₂, Nat.dist]; omega
        · subst hc1
          simp only [fig4RadPlusOneDist, ↓reduceIte, hc2, hm₁, hm₂, Nat.dist]
          omega
        · subst hc2
          simp only [fig4RadPlusOneDist, hc1, ↓reduceIte, hm₁, hm₂, Nat.dist]
          omega
        · simp only [fig4RadPlusOneDist, hc1, hc2, ↓reduceIte, hm₁, hm₂]; omega
    · rcases b with ⟨⟩ | ⟨cb, mb⟩
      · simp only [fig4RadPlusOneDist]; omega
      · have hmb := mb.isLt
        have hd := cycleDist4_step_le hcyc cb
        have hd1 := cycleDist4_le_two c₁ cb
        have hd0 : SimpleGraph.cycleDist 4 cb cb = 0 := SimpleGraph.cycleDist_self cb
        by_cases hc1 : c₁ = cb <;> by_cases hc2 : c₂ = cb
        · subst hc1; simp only [fig4RadPlusOneDist, hc2, ↓reduceIte, Nat.dist]; omega
        · subst hc1
          simp only [fig4RadPlusOneDist, ↓reduceIte, hc2, Nat.dist]
          omega
        · subst hc2
          simp only [fig4RadPlusOneDist, hc1, ↓reduceIte, Nat.dist]
          omega
        · simp only [fig4RadPlusOneDist, hc1, hc2, ↓reduceIte]; omega

/-- Closed-form distance from `.inl ()` to `.inr (c, m)` in `fig4RadPlusOneGraph r` (`2 ≤ r`). -/
theorem dist_fig4RadPlusOneGraph_inl_inr {r : ℕ} (hr : 2 ≤ r) (c : Fin 4) (m : Fin r) :
    (fig4RadPlusOneGraph r).dist (.inl ()) (.inr (c, m)) = m.val + 1 :=
  dist_fig4RadPlusOneGraph_eq hr (.inl ()) (.inr (c, m))

/-- Closed-form distance from `.inr (c, m)` to `.inl ()` in `fig4RadPlusOneGraph r` (`2 ≤ r`). -/
theorem dist_fig4RadPlusOneGraph_inr_inl {r : ℕ} (hr : 2 ≤ r) (c : Fin 4) (m : Fin r) :
    (fig4RadPlusOneGraph r).dist (.inr (c, m)) (.inl ()) = m.val + 1 :=
  dist_fig4RadPlusOneGraph_eq hr (.inr (c, m)) (.inl ())

/-- Closed-form distance between two radial vertices in `fig4RadPlusOneGraph r` (`2 ≤ r`). -/
theorem dist_fig4RadPlusOneGraph_inr_inr {r : ℕ} (hr : 2 ≤ r) (c₁ c₂ : Fin 4) (m₁ m₂ : Fin r) :
    (fig4RadPlusOneGraph r).dist (.inr (c₁, m₁)) (.inr (c₂, m₂)) =
      if c₁ = c₂ then Nat.dist m₁.val m₂.val
      else min (m₁.val + SimpleGraph.cycleDist 4 c₁ c₂ + m₂.val)
        ((r - 1 - m₁.val) + SimpleGraph.cycleDist 4 c₁ c₂ + (r - 1 - m₂.val)) :=
  dist_fig4RadPlusOneGraph_eq hr (.inr (c₁, m₁)) (.inr (c₂, m₂))

/-- For `2 ≤ r`, `fig4RadPlusOneGraph r` is connected. -/
theorem connected_fig4RadPlusOneGraph {r : ℕ} (hr : 2 ≤ r) :
    (fig4RadPlusOneGraph r).Connected := by
  have : Nonempty (Unit ⊕ Fin 4 × Fin r) := ⟨.inl ()⟩
  exact ⟨fun a b ↦ SimpleGraph.reachable_of_edist_ne_top
    (ne_top_of_le_ne_top (ENat.natCast_ne_top _) (edist_fig4RadPlusOneGraph_le hr a b))⟩

/-- For `2 ≤ r`, the hub `.inl ()` of `fig4RadPlusOneGraph r` has eccentricity `r`. -/
theorem eccent_fig4RadPlusOneGraph_inl {r : ℕ} (hr : 2 ≤ r) :
    (fig4RadPlusOneGraph r).eccent (.inl ()) = r := by
  have hconn := connected_fig4RadPlusOneGraph hr
  refine le_antisymm (SimpleGraph.eccent_le_iff _ _ |>.mpr ?_) ?_
  · rintro (⟨⟩ | ⟨c, m⟩)
    · simp
    · rw [← (hconn _ _).coe_dist_eq_edist, dist_fig4RadPlusOneGraph_inl_inr hr, Nat.cast_le]
      exact m.isLt
  · let w : Unit ⊕ Fin 4 × Fin r := .inr (0, ⟨r - 1, by omega⟩)
    calc (r : ℕ∞) = ((fig4RadPlusOneGraph r).dist (.inl ()) w : ℕ∞) := by
          rw [dist_fig4RadPlusOneGraph_inl_inr hr, Nat.cast_inj]; dsimp [w]; omega
      _ = (fig4RadPlusOneGraph r).edist (.inl ()) w := (hconn _ _).coe_dist_eq_edist
      _ ≤ (fig4RadPlusOneGraph r).eccent (.inl ()) := (fig4RadPlusOneGraph r).edist_le_eccent

/-- For `2 ≤ r`, every radial vertex `.inr (c, m)` of `fig4RadPlusOneGraph r` has eccentricity
`r + 1`. -/
theorem eccent_fig4RadPlusOneGraph_inr {r : ℕ} (hr : 2 ≤ r) (c : Fin 4) (m : Fin r) :
    (fig4RadPlusOneGraph r).eccent (.inr (c, m)) = ((r + 1 : ℕ) : ℕ∞) := by
  have hconn := connected_fig4RadPlusOneGraph hr
  have hm := m.isLt
  refine le_antisymm (SimpleGraph.eccent_le_iff _ _ |>.mpr ?_) ?_
  · rintro (⟨⟩ | ⟨c₂, m₂⟩)
    · rw [← (hconn _ _).coe_dist_eq_edist, dist_fig4RadPlusOneGraph_inr_inl hr, Nat.cast_le]
      omega
    · rw [← (hconn _ _).coe_dist_eq_edist, dist_fig4RadPlusOneGraph_inr_inr hr, Nat.cast_le]
      have hm₂ := m₂.isLt
      have hd := cycleDist4_le_two c c₂
      by_cases hc : c = c₂
      · simp only [hc, ↓reduceIte, Nat.dist]; omega
      · simp only [hc, ↓reduceIte]; omega
  · let w : Unit ⊕ Fin 4 × Fin r := .inr (c + 2, ⟨r - 1 - m.val, by omega⟩)
    obtain ⟨hne, hd2⟩ := cycleDist4_antipode c
    calc ((r + 1 : ℕ) : ℕ∞) = ((fig4RadPlusOneGraph r).dist (.inr (c, m)) w : ℕ∞) := by
          rw [dist_fig4RadPlusOneGraph_inr_inr hr, Nat.cast_inj]
          dsimp only [w]
          simp only [hne, ↓reduceIte, hd2]; omega
      _ = (fig4RadPlusOneGraph r).edist (.inr (c, m)) w := (hconn _ _).coe_dist_eq_edist
      _ ≤ (fig4RadPlusOneGraph r).eccent (.inr (c, m)) := (fig4RadPlusOneGraph r).edist_le_eccent

/-- For `2 ≤ r`, `fig4RadPlusOneGraph r` has `ℕ`-valued radius `r`. -/
theorem toNat_radius_fig4RadPlusOneGraph {r : ℕ} (hr : 2 ≤ r) :
    (fig4RadPlusOneGraph r).radius.toNat = r := by
  have hrad : (fig4RadPlusOneGraph r).radius = r := by
    refine le_antisymm
      ((fig4RadPlusOneGraph r).radius_le_eccent.trans_eq (eccent_fig4RadPlusOneGraph_inl hr))
      (le_iInf ?_)
    rintro (⟨⟩ | ⟨c, m⟩)
    · exact (eccent_fig4RadPlusOneGraph_inl hr).ge
    · rw [eccent_fig4RadPlusOneGraph_inr hr, Nat.cast_le]; omega
  rw [hrad, ENat.toNat_natCast]

/-- For `2 ≤ r`, `fig4RadPlusOneGraph r` has diameter `r + 1`. -/
theorem diam_fig4RadPlusOneGraph {r : ℕ} (hr : 2 ≤ r) :
    (fig4RadPlusOneGraph r).diam = r + 1 := by
  have hed : (fig4RadPlusOneGraph r).ediam = ((r + 1 : ℕ) : ℕ∞) := by
    refine le_antisymm (iSup_le ?_) ?_
    · rintro (⟨⟩ | ⟨c, m⟩)
      · rw [eccent_fig4RadPlusOneGraph_inl hr, Nat.cast_le]; omega
      · exact (eccent_fig4RadPlusOneGraph_inr hr c m).le
    · exact (eccent_fig4RadPlusOneGraph_inr hr 0 ⟨0, by omega⟩).symm ▸
        (fig4RadPlusOneGraph r).eccent_le_ediam
  rw [SimpleGraph.diam, hed, ENat.toNat_natCast]

/-- For `2 ≤ r`, `.inl ()` is the unique central vertex of `fig4RadPlusOneGraph r`. -/
theorem center_fig4RadPlusOneGraph {r : ℕ} (hr : 2 ≤ r) :
    (fig4RadPlusOneGraph r).center = {.inl ()} := by
  have hrad : (fig4RadPlusOneGraph r).radius = r := by
    rw [← (connected_fig4RadPlusOneGraph hr).coe_toNat_radius,
      toNat_radius_fig4RadPlusOneGraph hr]
  ext a; rcases a with ⟨⟩ | ⟨c, m⟩
  · simp [SimpleGraph.mem_center_iff, eccent_fig4RadPlusOneGraph_inl hr, hrad]
  · simp only [SimpleGraph.mem_center_iff, eccent_fig4RadPlusOneGraph_inr hr, hrad, Nat.cast_inj,
      Set.mem_singleton_iff, reduceCtorEq, iff_false]
    omega

/-- Complete metric specification of `fig4RadPlusOneGraph r` for `2 ≤ r`. -/
theorem fig4RadPlusOneGraph_spec {r : ℕ} (hr : 2 ≤ r) :
    (fig4RadPlusOneGraph r).Connected ∧
      (fig4RadPlusOneGraph r).radius.toNat = r ∧
      (fig4RadPlusOneGraph r).diam = r + 1 ∧
      (fig4RadPlusOneGraph r).center = {.inl ()} :=
  ⟨connected_fig4RadPlusOneGraph hr, toNat_radius_fig4RadPlusOneGraph hr,
    diam_fig4RadPlusOneGraph hr, center_fig4RadPlusOneGraph hr⟩

/-- Replacing `.inl ()` in `fig4RadPlusOneGraph r` (`2 ≤ r`) with any nonempty graph `H` yields a
connected graph of radius `r`, diameter `r + 1`, and induced center isomorphic to `H`. -/
theorem exists_fig4RadPlusOne_center_iso {W : Type*} [Nonempty W] {r : ℕ} (hr : 2 ≤ r)
    (H : SimpleGraph W) :
    (replaceVertexWith (fig4RadPlusOneGraph r) (.inl ()) H).Connected ∧
      (replaceVertexWith (fig4RadPlusOneGraph r) (.inl ()) H).radius.toNat = r ∧
      (replaceVertexWith (fig4RadPlusOneGraph r) (.inl ()) H).diam = r + 1 ∧
      Nonempty ((replaceVertexWith (fig4RadPlusOneGraph r) (.inl ()) H).induce
        (replaceVertexWith (fig4RadPlusOneGraph r) (.inl ()) H).center ≃g H) := by
  have : Nontrivial (Unit ⊕ Fin 4 × Fin r) := ⟨.inl (), .inr (0, ⟨0, by omega⟩), by simp⟩
  have hcard : 1 < Nat.card (Unit ⊕ Fin 4 × Fin r) := natCard_gt_one_of_nontrivial
  obtain ⟨hconn, hrad, hdiam, hcent⟩ := fig4RadPlusOneGraph_spec hr
  obtain ⟨hcG, hrG, hdG, hiso⟩ := prop_one_replaceVertexWith hconn hcard (by omega) hcent H
  exact ⟨hcG, hrG.trans hrad, hdG.trans hdiam, hiso⟩

/-! ### Triangular-grid hourglass family (`d = r + ⌈r / 3⌉`) -/

/-- Single-center graph of radius `r` and diameter `r + ⌈(r : ℚ) / 3⌉₊` (`2 ≤ r`), consisting of a
hub `.inl ()` joined to two symmetric `r`-layer triangular grids (`Bool`) whose outer layers
(`k.val + 1 = r`) form `P_{r+1}` paths linked at their left (`j.val = 0`) and right (`j.val = r`)
endpoints. -/
def fig4CeilThirdGraph (r : ℕ) :
    SimpleGraph (Unit ⊕ Bool × (Σ k : Fin r, Fin (k.val + 2))) where
  Adj
    | .inl (), .inl () => False
    | .inl (), .inr (_, ⟨k, _⟩) => k.val = 0
    | .inr (_, ⟨k, _⟩), .inl () => k.val = 0
    | .inr (s₁, ⟨k₁, j₁⟩), .inr (s₂, ⟨k₂, j₂⟩) =>
        if s₁ = s₂ then
          (k₁ = k₂ ∧ Nat.dist j₁.val j₂.val = 1) ∨
            (k₁.val + 1 = k₂.val ∧ (j₂.val = j₁.val ∨ j₂.val = j₁.val + 1)) ∨
            (k₂.val + 1 = k₁.val ∧ (j₁.val = j₂.val ∨ j₁.val = j₂.val + 1))
        else
          k₁.val + 1 = r ∧ k₂.val + 1 = r ∧
            ((j₁.val = 0 ∧ j₂.val = 0) ∨ (j₁.val = r ∧ j₂.val = r))
  symm := by
    refine ⟨fun a b hab ↦ ?_⟩
    cases a with
    | inl _ => cases b <;> exact hab
    | inr p₁ =>
      cases b with
      | inl _ => exact hab
      | inr p₂ =>
        rcases p₁ with ⟨s₁, ⟨k₁, j₁⟩⟩; rcases p₂ with ⟨s₂, ⟨k₂, j₂⟩⟩
        dsimp only at hab ⊢
        by_cases hs : s₁ = s₂
        · simp only [hs, ↓reduceIte] at hab ⊢
          rcases hab with ⟨hk, hd⟩ | h12 | h21
          · exact .inl ⟨hk.symm, Nat.dist_comm j₂.val j₁.val ▸ hd⟩
          · exact .inr (.inr h12)
          · exact .inr (.inl h21)
        · have hs' : s₂ ≠ s₁ := Ne.symm hs
          simp only [hs, hs', ↓reduceIte] at hab ⊢
          rcases hab with ⟨hk₁, hk₂, ⟨hj₁, hj₂⟩ | ⟨hj₁, hj₂⟩⟩
          · exact ⟨hk₂, hk₁, .inl ⟨hj₂, hj₁⟩⟩
          · exact ⟨hk₂, hk₁, .inr ⟨hj₂, hj₁⟩⟩
  loopless := by
    refine ⟨fun a ha ↦ ?_⟩
    cases a with
    | inl _ => exact ha
    | inr p =>
      rcases p with ⟨s, ⟨k, j⟩⟩
      simp only [↓reduceIte] at ha
      rcases ha with ⟨_, hd⟩ | ⟨hk, _⟩ | ⟨hk, _⟩
      · rw [Nat.dist_self] at hd; exact Nat.zero_ne_one hd
      · omega
      · omega

/-- Definitional characterization of adjacency in `fig4CeilThirdGraph r`. -/
theorem fig4CeilThirdGraph_def (r : ℕ)
    (a b : Unit ⊕ Bool × (Σ k : Fin r, Fin (k.val + 2))) :
    (fig4CeilThirdGraph r).Adj a b ↔
      match a, b with
      | .inl (), .inl () => False
      | .inl (), .inr (_, ⟨k, _⟩) => k.val = 0
      | .inr (_, ⟨k, _⟩), .inl () => k.val = 0
      | .inr (s₁, ⟨k₁, j₁⟩), .inr (s₂, ⟨k₂, j₂⟩) =>
          if s₁ = s₂ then
            (k₁ = k₂ ∧ Nat.dist j₁.val j₂.val = 1) ∨
              (k₁.val + 1 = k₂.val ∧ (j₂.val = j₁.val ∨ j₂.val = j₁.val + 1)) ∨
              (k₂.val + 1 = k₁.val ∧ (j₁.val = j₂.val ∨ j₁.val = j₂.val + 1))
          else
            k₁.val + 1 = r ∧ k₂.val + 1 = r ∧
              ((j₁.val = 0 ∧ j₂.val = 0) ∨ (j₁.val = r ∧ j₂.val = r)) := by
  rfl

/-- The hub `.inl ()` is not adjacent to itself in `fig4CeilThirdGraph r`. -/
theorem fig4CeilThirdGraph_adj_inl_inl (r : ℕ) :
    ¬ (fig4CeilThirdGraph r).Adj (.inl ()) (.inl ()) := by
  exact (fig4CeilThirdGraph r).loopless.irrefl (.inl ())

/-- Adjacency between `.inl ()` and `.inr (s, p)` in `fig4CeilThirdGraph r`. -/
@[simp, grind =] theorem fig4CeilThirdGraph_adj_inl_inr (r : ℕ) (s : Bool)
    (p : Σ k : Fin r, Fin (k.val + 2)) :
    (fig4CeilThirdGraph r).Adj (.inl ()) (.inr (s, p)) ↔ p.1.val = 0 := by
  rcases p with ⟨k, j⟩; rfl

/-- Adjacency between `.inr (s, p)` and `.inl ()` in `fig4CeilThirdGraph r`. -/
@[simp, grind =] theorem fig4CeilThirdGraph_adj_inr_inl (r : ℕ) (s : Bool)
    (p : Σ k : Fin r, Fin (k.val + 2)) :
    (fig4CeilThirdGraph r).Adj (.inr (s, p)) (.inl ()) ↔ p.1.val = 0 := by
  rcases p with ⟨k, j⟩; rfl

/-- Adjacency between `.inr (s₁, p₁)` and `.inr (s₂, p₂)` in `fig4CeilThirdGraph r`. -/
@[simp, grind =] theorem fig4CeilThirdGraph_adj_inr_inr (r : ℕ) (s₁ s₂ : Bool)
    (p₁ p₂ : Σ k : Fin r, Fin (k.val + 2)) :
    (fig4CeilThirdGraph r).Adj (.inr (s₁, p₁)) (.inr (s₂, p₂)) ↔
      if s₁ = s₂ then
        (p₁.1 = p₂.1 ∧ Nat.dist p₁.2.val p₂.2.val = 1) ∨
          (p₁.1.val + 1 = p₂.1.val ∧ (p₂.2.val = p₁.2.val ∨ p₂.2.val = p₁.2.val + 1)) ∨
          (p₂.1.val + 1 = p₁.1.val ∧ (p₁.2.val = p₂.2.val ∨ p₁.2.val = p₂.2.val + 1))
      else
        p₁.1.val + 1 = r ∧ p₂.1.val + 1 = r ∧
          ((p₁.2.val = 0 ∧ p₂.2.val = 0) ∨ (p₁.2.val = r ∧ p₂.2.val = r)) := by
  rcases p₁ with ⟨k₁, j₁⟩; rcases p₂ with ⟨k₂, j₂⟩; rfl

/-- Decidable adjacency on `fig4CeilThirdGraph r`. -/
instance instDecidableRelFig4CeilThirdGraphAdj (r : ℕ) :
    DecidableRel (fig4CeilThirdGraph r).Adj
  | .inl (), .inl () => isFalse (fig4CeilThirdGraph_adj_inl_inl r)
  | .inl (), .inr (s, p) =>
      decidable_of_iff (p.1.val = 0) (fig4CeilThirdGraph_adj_inl_inr r s p).symm
  | .inr (s, p), .inl () =>
      decidable_of_iff (p.1.val = 0) (fig4CeilThirdGraph_adj_inr_inl r s p).symm
  | .inr (s₁, p₁), .inr (s₂, p₂) =>
      if hs : s₁ = s₂ then
        decidable_of_iff
          ((p₁.1 = p₂.1 ∧ Nat.dist p₁.2.val p₂.2.val = 1) ∨
            (p₁.1.val + 1 = p₂.1.val ∧ (p₂.2.val = p₁.2.val ∨ p₂.2.val = p₁.2.val + 1)) ∨
            (p₂.1.val + 1 = p₁.1.val ∧ (p₁.2.val = p₂.2.val ∨ p₁.2.val = p₂.2.val + 1)))
          (by simp [fig4CeilThirdGraph_adj_inr_inr, hs])
      else
        decidable_of_iff
          (p₁.1.val + 1 = r ∧ p₂.1.val + 1 = r ∧
            ((p₁.2.val = 0 ∧ p₂.2.val = 0) ∨ (p₁.2.val = r ∧ p₂.2.val = r)))
          (by simp [fig4CeilThirdGraph_adj_inr_inr, hs])

private theorem fig4CeilThirdGraph_adj_same {r : ℕ} {s : Bool}
    {p₁ p₂ : Σ k : Fin r, Fin (k.val + 2)} :
    (fig4CeilThirdGraph r).Adj (.inr (s, p₁)) (.inr (s, p₂)) ↔
      (p₁.1 = p₂.1 ∧ Nat.dist p₁.2.val p₂.2.val = 1) ∨
        (p₁.1.val + 1 = p₂.1.val ∧ (p₂.2.val = p₁.2.val ∨ p₂.2.val = p₁.2.val + 1)) ∨
        (p₂.1.val + 1 = p₁.1.val ∧ (p₁.2.val = p₂.2.val ∨ p₁.2.val = p₂.2.val + 1)) := by
  rw [fig4CeilThirdGraph_adj_inr_inr, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]

private theorem fig4CeilThirdGraph_adj_ne {r : ℕ} {s₁ s₂ : Bool} (hs : s₁ ≠ s₂)
    {p₁ p₂ : Σ k : Fin r, Fin (k.val + 2)} :
    (fig4CeilThirdGraph r).Adj (.inr (s₁, p₁)) (.inr (s₂, p₂)) ↔
      p₁.1.val + 1 = r ∧ p₂.1.val + 1 = r ∧
        ((p₁.2.val = 0 ∧ p₂.2.val = 0) ∨ (p₁.2.val = r ∧ p₂.2.val = r)) := by
  rw [fig4CeilThirdGraph_adj_inr_inr, ite_eq_right_iff.mpr (fun h ↦ (hs h).elim)]

private theorem sigma_fin_ext {r : ℕ} {p q : Σ k : Fin r, Fin (k.val + 2)}
    (hk : p.1.val = q.1.val) (hj : p.2.val = q.2.val) : p = q := by
  rcases p with ⟨k₁, j₁⟩; rcases q with ⟨k₂, j₂⟩
  obtain rfl : k₁ = k₂ := Fin.ext hk
  exact congrArg (Sigma.mk k₁) (Fin.ext hj)

/-- Induced subgraph embedding of `pathGraph (r + 1)` as the outer layer (`k.val + 1 = r`) on
side `s : Bool` (`false` for top, `true` for bottom) of `fig4CeilThirdGraph r`. -/
def fig4CeilThirdOuterEmb (s : Bool) {r : ℕ} (hr : 1 ≤ r) :
    SimpleGraph.pathGraph (r + 1) ↪g fig4CeilThirdGraph r where
  toFun m :=
    let k : Fin r := ⟨r - 1, by omega⟩
    .inr (s, ⟨k, ⟨m.val, by dsimp [k]; omega⟩⟩)
  inj' := fun m₁ m₂ h ↦ by
    injection h with hp
    have hsig := (Prod.mk.inj hp).2
    have hj := eq_of_heq (Sigma.mk.inj_iff.mp hsig).2
    exact Fin.ext (Fin.mk.inj hj)
  map_rel_iff' {m₁ m₂} := by
    let k : Fin r := ⟨r - 1, by omega⟩
    change (fig4CeilThirdGraph r).Adj (.inr (s, ⟨k, ⟨m₁.val, by dsimp [k]; omega⟩⟩))
      (.inr (s, ⟨k, ⟨m₂.val, by dsimp [k]; omega⟩⟩)) ↔ _
    rw [fig4CeilThirdGraph_adj_same, SimpleGraph.pathGraph_adj]
    dsimp only
    simp only [true_and, Nat.dist]
    omega

/-- Evaluation of `fig4CeilThirdOuterEmb` on a path vertex `m`. -/
@[simp, grind =] theorem fig4CeilThirdOuterEmb_apply (s : Bool) {r : ℕ} (hr : 1 ≤ r)
    (m : Fin (r + 1)) :
    fig4CeilThirdOuterEmb s hr m =
      .inr (s, ⟨⟨r - 1, by omega⟩, ⟨m.val, by dsimp; omega⟩⟩) := by
  rfl

private def fig4TriDist {r : ℕ} (p₁ p₂ : Σ k : Fin r, Fin (k.val + 2)) : ℕ :=
  max (Nat.dist (p₁.1.val + 1) (p₂.1.val + 1))
    (max (Nat.dist p₁.2.val p₂.2.val)
      (Nat.dist (p₁.1.val + 1 - p₁.2.val) (p₂.1.val + 1 - p₂.2.val)))

private def fig4CeilThirdDist (r : ℕ) :
    (Unit ⊕ Bool × (Σ k : Fin r, Fin (k.val + 2))) →
      (Unit ⊕ Bool × (Σ k : Fin r, Fin (k.val + 2))) → ℕ
  | .inl (), .inl () => 0
  | .inl (), .inr (_, p) => p.1.val + 1
  | .inr (_, p), .inl () => p.1.val + 1
  | .inr (s₁, p₁), .inr (s₂, p₂) =>
      let L₁ := p₁.1.val + 1
      let L₂ := p₂.1.val + 1
      let δ := if s₁ = s₂ then 0 else 1
      let viaHub := L₁ + L₂
      let viaLeft := (r - L₁ + p₁.2.val) + δ + (r - L₂ + p₂.2.val)
      let viaRight := (r - p₁.2.val) + δ + (r - p₂.2.val)
      if s₁ = s₂ then min (fig4TriDist p₁ p₂) (min viaHub (min viaLeft viaRight))
      else min viaHub (min viaLeft viaRight)

private theorem fig4CeilThirdDist_diag {r : ℕ}
    (a : Unit ⊕ Bool × (Σ k : Fin r, Fin (k.val + 2))) :
    fig4CeilThirdDist r a a = 0 := by
  rcases a with ⟨⟩ | ⟨s, p⟩
  · rfl
  · simp [fig4CeilThirdDist, fig4TriDist]

private theorem exists_tri_step {r : ℕ} (s : Bool)
    {p₁ p₂ : Σ k : Fin r, Fin (k.val + 2)} (hne : p₁ ≠ p₂) :
    ∃ q : Σ k : Fin r, Fin (k.val + 2),
      (fig4CeilThirdGraph r).Adj (.inr (s, p₁)) (.inr (s, q)) ∧
        fig4TriDist q p₂ + 1 = fig4TriDist p₁ p₂ := by
  rcases p₁ with ⟨k₁, j₁⟩; rcases p₂ with ⟨k₂, j₂⟩
  have hk₁ := k₁.isLt; have hj₁ := j₁.isLt; have hk₂ := k₂.isLt; have hj₂ := j₂.isLt
  have hne_coord : k₁.val ≠ k₂.val ∨ j₁.val ≠ j₂.val := by
    by_contra hc; push Not at hc
    exact hne (sigma_fin_ext hc.1 hc.2)
  let a₁ := j₁.val
  let b₁ := k₁.val + 1 - j₁.val
  let a₂ := j₂.val
  let b₂ := k₂.val + 1 - j₂.val
  have hab₁ : a₁ + b₁ = k₁.val + 1 := by omega
  have hab₂ : a₂ + b₂ = k₂.val + 1 := by omega
  have hne_ab : a₁ ≠ a₂ ∨ b₁ ≠ b₂ := by omega
  by_cases ha : a₁ < a₂
  · by_cases hb : b₁ > b₂
    · let q : Σ k : Fin r, Fin (k.val + 2) := ⟨k₁, ⟨j₁.val + 1, by omega⟩⟩
      refine ⟨q, ?_, ?_⟩
      · rw [fig4CeilThirdGraph_adj_same]; left; refine ⟨rfl, ?_⟩
        dsimp only [q]; simp only [Nat.dist]; omega
      · simp only [fig4TriDist, q]
        have hL : Nat.dist (k₁.val + 1) (k₂.val + 1) ≤ max (a₂ - a₁) (b₁ - b₂) - 1 := by
          simp only [Nat.dist, a₁, b₁, a₂, b₂]; omega
        have haq : Nat.dist (j₁.val + 1) j₂.val = a₂ - (a₁ + 1) := by
          simp only [Nat.dist, a₁, a₂]; omega
        have hbq :
            Nat.dist (k₁.val + 1 - (j₁.val + 1)) (k₂.val + 1 - j₂.val) = (b₁ - 1) - b₂ := by
          simp only [Nat.dist, b₁, b₂]; omega
        have hap : Nat.dist j₁.val j₂.val = a₂ - a₁ := by simp only [Nat.dist, a₁, a₂]; omega
        have hbp : Nat.dist (k₁.val + 1 - j₁.val) (k₂.val + 1 - j₂.val) = b₁ - b₂ := by
          simp only [Nat.dist, b₁, b₂]; omega
        rw [haq, hbq, hap, hbp]; omega
    · let k' : Fin r := ⟨k₁.val + 1, by omega⟩
      let q : Σ k : Fin r, Fin (k.val + 2) := ⟨k', ⟨j₁.val + 1, by dsimp [k']; omega⟩⟩
      refine ⟨q, ?_, ?_⟩
      · rw [fig4CeilThirdGraph_adj_same]; exact .inr (.inl ⟨rfl, .inr rfl⟩)
      · simp only [fig4TriDist, q, k']
        have hLq : Nat.dist (k₁.val + 1 + 1) (k₂.val + 1) = (a₂ + b₂) - (a₁ + b₁ + 1) := by
          simp only [Nat.dist, a₁, b₁, a₂, b₂]; omega
        have haq : Nat.dist (j₁.val + 1) j₂.val = a₂ - (a₁ + 1) := by
          simp only [Nat.dist, a₁, a₂]; omega
        have hbq : Nat.dist (k₁.val + 1 + 1 - (j₁.val + 1)) (k₂.val + 1 - j₂.val) = b₂ - b₁ := by
          simp only [Nat.dist, b₁, b₂]; omega
        have hLp : Nat.dist (k₁.val + 1) (k₂.val + 1) = (a₂ + b₂) - (a₁ + b₁) := by
          simp only [Nat.dist, a₁, b₁, a₂, b₂]; omega
        have hap : Nat.dist j₁.val j₂.val = a₂ - a₁ := by simp only [Nat.dist, a₁, a₂]; omega
        have hbp : Nat.dist (k₁.val + 1 - j₁.val) (k₂.val + 1 - j₂.val) = b₂ - b₁ := by
          simp only [Nat.dist, b₁, b₂]; omega
        rw [hLq, haq, hbq, hLp, hap, hbp]; omega
  · by_cases hb : b₁ < b₂
    · by_cases ha' : a₁ > a₂
      · let q : Σ k : Fin r, Fin (k.val + 2) := ⟨k₁, ⟨j₁.val - 1, by omega⟩⟩
        refine ⟨q, ?_, ?_⟩
        · rw [fig4CeilThirdGraph_adj_same]; left; refine ⟨rfl, ?_⟩
          dsimp only [q]; simp only [Nat.dist]; omega
        · simp only [fig4TriDist, q]
          have hL : Nat.dist (k₁.val + 1) (k₂.val + 1) ≤ max (a₁ - a₂) (b₂ - b₁) - 1 := by
            simp only [Nat.dist, a₁, b₁, a₂, b₂]; omega
          have haq : Nat.dist (j₁.val - 1) j₂.val = a₁ - 1 - a₂ := by
            simp only [Nat.dist, a₁, a₂]; omega
          have hbq :
              Nat.dist (k₁.val + 1 - (j₁.val - 1)) (k₂.val + 1 - j₂.val) = b₂ - (b₁ + 1) := by
            simp only [Nat.dist, b₁, b₂]; omega
          have hap : Nat.dist j₁.val j₂.val = a₁ - a₂ := by simp only [Nat.dist, a₁, a₂]; omega
          have hbp : Nat.dist (k₁.val + 1 - j₁.val) (k₂.val + 1 - j₂.val) = b₂ - b₁ := by
            simp only [Nat.dist, b₁, b₂]; omega
          rw [haq, hbq, hap, hbp]; omega
      · let k' : Fin r := ⟨k₁.val + 1, by omega⟩
        let q : Σ k : Fin r, Fin (k.val + 2) := ⟨k', ⟨j₁.val, by dsimp [k']; omega⟩⟩
        refine ⟨q, ?_, ?_⟩
        · rw [fig4CeilThirdGraph_adj_same]; exact .inr (.inl ⟨rfl, .inl rfl⟩)
        · simp only [fig4TriDist, q, k']
          have hLq : Nat.dist (k₁.val + 1 + 1) (k₂.val + 1) = (a₂ + b₂) - (a₁ + b₁ + 1) := by
            simp only [Nat.dist, a₁, b₁, a₂, b₂]; omega
          have haq : Nat.dist j₁.val j₂.val = 0 := by simp only [Nat.dist]; omega
          have hbq :
              Nat.dist (k₁.val + 1 + 1 - j₁.val) (k₂.val + 1 - j₂.val) = b₂ - (b₁ + 1) := by
            simp only [Nat.dist, b₁, b₂]; omega
          have hLp : Nat.dist (k₁.val + 1) (k₂.val + 1) = (a₂ + b₂) - (a₁ + b₁) := by
            simp only [Nat.dist, a₁, b₁, a₂, b₂]; omega
          have hbp : Nat.dist (k₁.val + 1 - j₁.val) (k₂.val + 1 - j₂.val) = b₂ - b₁ := by
            simp only [Nat.dist, b₁, b₂]; omega
          rw [hLq, haq, hbq, hLp, hbp]; omega
    · by_cases ha' : a₁ > a₂
      · have hk1_pos : 0 < k₁.val := by omega
        let k' : Fin r := ⟨k₁.val - 1, by omega⟩
        let q : Σ k : Fin r, Fin (k.val + 2) := ⟨k', ⟨j₁.val - 1, by dsimp [k']; omega⟩⟩
        refine ⟨q, ?_, ?_⟩
        · rw [fig4CeilThirdGraph_adj_same]
          exact .inr (.inr ⟨by dsimp [k', q]; omega, .inr (by dsimp [q]; omega)⟩)
        · simp only [fig4TriDist, q, k']
          have hLq : Nat.dist (k₁.val - 1 + 1) (k₂.val + 1) = (a₁ + b₁ - 1) - (a₂ + b₂) := by
            simp only [Nat.dist, a₁, b₁, a₂, b₂]; omega
          have haq : Nat.dist (j₁.val - 1) j₂.val = a₁ - 1 - a₂ := by
            simp only [Nat.dist, a₁, a₂]; omega
          have hbq :
              Nat.dist (k₁.val - 1 + 1 - (j₁.val - 1)) (k₂.val + 1 - j₂.val) = b₁ - b₂ := by
            simp only [Nat.dist, b₁, b₂]; omega
          have hLp : Nat.dist (k₁.val + 1) (k₂.val + 1) = (a₁ + b₁) - (a₂ + b₂) := by
            simp only [Nat.dist, a₁, b₁, a₂, b₂]; omega
          have hap : Nat.dist j₁.val j₂.val = a₁ - a₂ := by simp only [Nat.dist, a₁, a₂]; omega
          have hbp : Nat.dist (k₁.val + 1 - j₁.val) (k₂.val + 1 - j₂.val) = b₁ - b₂ := by
            simp only [Nat.dist, b₁, b₂]; omega
          rw [hLq, haq, hbq, hLp, hap, hbp]; omega
      · have hk1_pos : 0 < k₁.val := by omega
        let k' : Fin r := ⟨k₁.val - 1, by omega⟩
        let q : Σ k : Fin r, Fin (k.val + 2) := ⟨k', ⟨j₁.val, by dsimp [k']; omega⟩⟩
        refine ⟨q, ?_, ?_⟩
        · rw [fig4CeilThirdGraph_adj_same]
          exact .inr (.inr ⟨by dsimp [k', q]; omega, .inl rfl⟩)
        · simp only [fig4TriDist, q, k']
          have hLq : Nat.dist (k₁.val - 1 + 1) (k₂.val + 1) = (a₁ + b₁ - 1) - (a₂ + b₂) := by
            simp only [Nat.dist, a₁, b₁, a₂, b₂]; omega
          have haq : Nat.dist j₁.val j₂.val = 0 := by simp only [Nat.dist]; omega
          have hbq : Nat.dist (k₁.val - 1 + 1 - j₁.val) (k₂.val + 1 - j₂.val) = b₁ - 1 - b₂ := by
            simp only [Nat.dist, b₁, b₂]; omega
          have hLp : Nat.dist (k₁.val + 1) (k₂.val + 1) = (a₁ + b₁) - (a₂ + b₂) := by
            simp only [Nat.dist, a₁, b₁, a₂, b₂]; omega
          have hbp : Nat.dist (k₁.val + 1 - j₁.val) (k₂.val + 1 - j₂.val) = b₁ - b₂ := by
            simp only [Nat.dist, b₁, b₂]; omega
          rw [hLq, haq, hbq, hLp, hbp]; omega

private theorem edist_inr_inr_le_triDist_aux {r : ℕ} (s : Bool) :
    ∀ (d : ℕ) (p₁ p₂ : Σ k : Fin r, Fin (k.val + 2)),
      fig4TriDist p₁ p₂ = d →
        (fig4CeilThirdGraph r).edist (.inr (s, p₁)) (.inr (s, p₂)) ≤ d
  | 0, p₁, p₂, hd => by
    have hL : Nat.dist (p₁.1.val + 1) (p₂.1.val + 1) = 0 := by
      have : Nat.dist (p₁.1.val + 1) (p₂.1.val + 1) ≤ fig4TriDist p₁ p₂ := le_max_left _ _
      omega
    have ha : Nat.dist p₁.2.val p₂.2.val = 0 := by
      have : Nat.dist p₁.2.val p₂.2.val ≤ fig4TriDist p₁ p₂ :=
        (le_max_left _ _).trans (le_max_right _ _)
      omega
    simp only [Nat.dist] at hL ha
    have hp : p₁ = p₂ := sigma_fin_ext (by omega) (by omega)
    subst hp; simp
  | d + 1, p₁, p₂, hd => by
    have hne : p₁ ≠ p₂ := fun h ↦ by subst h; simp [fig4TriDist] at hd
    obtain ⟨q, hadj, hqd⟩ := exists_tri_step s hne
    have ih := edist_inr_inr_le_triDist_aux s d q p₂ (by omega)
    calc (fig4CeilThirdGraph r).edist (.inr (s, p₁)) (.inr (s, p₂))
        ≤ (fig4CeilThirdGraph r).edist (.inr (s, p₁)) (.inr (s, q)) +
            (fig4CeilThirdGraph r).edist (.inr (s, q)) (.inr (s, p₂)) :=
          SimpleGraph.edist_triangle
      _ ≤ 1 + (d : ℕ∞) := add_le_add (SimpleGraph.edist_eq_one_iff_adj.mpr hadj).le ih
      _ = ((d + 1 : ℕ) : ℕ∞) := by push_cast; rw [add_comm]

private theorem edist_inr_inr_le_triDist {r : ℕ} (s : Bool)
    (p₁ p₂ : Σ k : Fin r, Fin (k.val + 2)) :
    (fig4CeilThirdGraph r).edist (.inr (s, p₁)) (.inr (s, p₂)) ≤ fig4TriDist p₁ p₂ :=
  edist_inr_inr_le_triDist_aux s (fig4TriDist p₁ p₂) p₁ p₂ rfl

private theorem edist_hub_inr_le {r : ℕ} (hr : 1 ≤ r) (s : Bool)
    (p : Σ k : Fin r, Fin (k.val + 2)) :
    (fig4CeilThirdGraph r).edist (.inl ()) (.inr (s, p)) ≤ p.1.val + 1 := by
  have hj := p.2.isLt
  let k₀ : Fin r := ⟨0, hr⟩
  by_cases hj0 : p.2.val = 0
  · let p₀ : Σ k : Fin r, Fin (k.val + 2) := ⟨k₀, ⟨0, by dsimp [k₀]; omega⟩⟩
    have hadj : (fig4CeilThirdGraph r).Adj (.inl ()) (.inr (s, p₀)) := by
      rw [fig4CeilThirdGraph_adj_inl_inr]
    have htri : fig4TriDist p₀ p = p.1.val := by
      simp only [fig4TriDist, p₀, k₀, hj0]
      have h1 : Nat.dist 1 (p.1.val + 1) = p.1.val := by simp only [Nat.dist]; omega
      have h3 : Nat.dist (0 + 1 - 0) (p.1.val + 1 - 0) = p.1.val := by simp only [Nat.dist]; omega
      rw [h1, Nat.dist_self, h3]; omega
    calc (fig4CeilThirdGraph r).edist (.inl ()) (.inr (s, p))
        ≤ 1 + (fig4TriDist p₀ p : ℕ∞) :=
          (SimpleGraph.edist_triangle (v := .inr (s, p₀))).trans
            (add_le_add (SimpleGraph.edist_eq_one_iff_adj.mpr hadj).le
              (edist_inr_inr_le_triDist s p₀ p))
      _ = ((p.1.val + 1 : ℕ) : ℕ∞) := by rw [htri]; push_cast; rw [add_comm]
  · let p₀ : Σ k : Fin r, Fin (k.val + 2) := ⟨k₀, ⟨1, by dsimp [k₀]; omega⟩⟩
    have hadj : (fig4CeilThirdGraph r).Adj (.inl ()) (.inr (s, p₀)) := by
      rw [fig4CeilThirdGraph_adj_inl_inr]
    have htri : fig4TriDist p₀ p = p.1.val := by
      simp only [fig4TriDist, p₀, k₀]
      have h1 : Nat.dist 1 (p.1.val + 1) = p.1.val := by simp only [Nat.dist]; omega
      have h2 : Nat.dist 1 p.2.val = p.2.val - 1 := by simp only [Nat.dist]; omega
      have h3 : Nat.dist (0 + 1 - 1) (p.1.val + 1 - p.2.val) = p.1.val + 1 - p.2.val := by
        simp only [Nat.dist]; omega
      rw [h1, h2, h3]; omega
    calc (fig4CeilThirdGraph r).edist (.inl ()) (.inr (s, p))
        ≤ 1 + (fig4TriDist p₀ p : ℕ∞) :=
          (SimpleGraph.edist_triangle (v := .inr (s, p₀))).trans
            (add_le_add (SimpleGraph.edist_eq_one_iff_adj.mpr hadj).le
              (edist_inr_inr_le_triDist s p₀ p))
      _ = ((p.1.val + 1 : ℕ) : ℕ∞) := by rw [htri]; push_cast; rw [add_comm]

private theorem fig4TriDist_outerLeft {r : ℕ} (hr : 1 ≤ r)
    (p : Σ k : Fin r, Fin (k.val + 2)) :
    fig4TriDist p ⟨⟨r - 1, by omega⟩, ⟨0, by dsimp; omega⟩⟩ =
      r - (p.1.val + 1) + p.2.val := by
  have hk := p.1.isLt; have hj := p.2.isLt
  simp only [fig4TriDist]
  have h1 : Nat.dist (p.1.val + 1) (r - 1 + 1) = r - (p.1.val + 1) := by
    simp only [Nat.dist]; omega
  have h2 : Nat.dist p.2.val 0 = p.2.val := Nat.dist_zero_right _
  have h3 : Nat.dist (p.1.val + 1 - p.2.val) (r - 1 + 1 - 0) = r - (p.1.val + 1) + p.2.val := by
    simp only [Nat.dist]; omega
  rw [h1, h2, h3]; omega

private theorem fig4TriDist_outerRight {r : ℕ} (hr : 1 ≤ r)
    (p : Σ k : Fin r, Fin (k.val + 2)) :
    fig4TriDist p ⟨⟨r - 1, by omega⟩, ⟨r, by dsimp; omega⟩⟩ = r - p.2.val := by
  have hk := p.1.isLt; have hj := p.2.isLt
  simp only [fig4TriDist]
  have h1 : Nat.dist (p.1.val + 1) (r - 1 + 1) = r - (p.1.val + 1) := by
    simp only [Nat.dist]; omega
  have h2 : Nat.dist p.2.val r = r - p.2.val := by simp only [Nat.dist]; omega
  have h3 : Nat.dist (p.1.val + 1 - p.2.val) (r - 1 + 1 - r) = p.1.val + 1 - p.2.val := by
    have : r - 1 + 1 - r = 0 := by omega
    rw [this, Nat.dist_zero_right]
  rw [h1, h2, h3]; omega

private theorem fig4TriDist_comm {r : ℕ} (p₁ p₂ : Σ k : Fin r, Fin (k.val + 2)) :
    fig4TriDist p₁ p₂ = fig4TriDist p₂ p₁ := by
  simp only [fig4TriDist, Nat.dist_comm]

private theorem edist_fig4CeilThirdGraph_le {r : ℕ} (hr : 2 ≤ r)
    (a b : Unit ⊕ Bool × (Σ k : Fin r, Fin (k.val + 2))) :
    (fig4CeilThirdGraph r).edist a b ≤ fig4CeilThirdDist r a b := by
  have hr1 : 1 ≤ r := by omega
  let kL : Fin r := ⟨r - 1, by omega⟩
  let pL : Σ k : Fin r, Fin (k.val + 2) := ⟨kL, ⟨0, by dsimp [kL]; omega⟩⟩
  let pR : Σ k : Fin r, Fin (k.val + 2) := ⟨kL, ⟨r, by dsimp [kL]; omega⟩⟩
  have htoL : ∀ (s : Bool) (p : Σ k : Fin r, Fin (k.val + 2)),
      (fig4CeilThirdGraph r).edist (.inr (s, p)) (.inr (s, pL)) ≤
        ((r - (p.1.val + 1) + p.2.val : ℕ) : ℕ∞) := fun s p ↦
    (edist_inr_inr_le_triDist s p pL).trans_eq (congrArg Nat.cast (fig4TriDist_outerLeft hr1 p))
  have htoR : ∀ (s : Bool) (p : Σ k : Fin r, Fin (k.val + 2)),
      (fig4CeilThirdGraph r).edist (.inr (s, p)) (.inr (s, pR)) ≤
        ((r - p.2.val : ℕ) : ℕ∞) := fun s p ↦
    (edist_inr_inr_le_triDist s p pR).trans_eq (congrArg Nat.cast (fig4TriDist_outerRight hr1 p))
  rcases a with ⟨⟩ | ⟨s₁, p₁⟩ <;> rcases b with ⟨⟩ | ⟨s₂, p₂⟩
  · simp [fig4CeilThirdDist]
  · exact edist_hub_inr_le hr1 s₂ p₂
  · rw [SimpleGraph.edist_comm]; exact edist_hub_inr_le hr1 s₁ p₁
  · have hhub : (fig4CeilThirdGraph r).edist (.inr (s₁, p₁)) (.inr (s₂, p₂)) ≤
        (((p₁.1.val + 1) + (p₂.1.val + 1) : ℕ) : ℕ∞) := by
      simp only [Nat.cast_add]
      refine (SimpleGraph.edist_triangle (v := .inl ())).trans (add_le_add ?_ ?_)
      · rw [SimpleGraph.edist_comm]; exact edist_hub_inr_le hr1 s₁ p₁
      · exact edist_hub_inr_le hr1 s₂ p₂
    have hleft : (fig4CeilThirdGraph r).edist (.inr (s₁, p₁)) (.inr (s₂, p₂)) ≤
        (((r - (p₁.1.val + 1) + p₁.2.val) + (if s₁ = s₂ then 0 else 1) +
          (r - (p₂.1.val + 1) + p₂.2.val) : ℕ) : ℕ∞) := by
      simp only [Nat.cast_add]
      refine (SimpleGraph.edist_triangle (v := .inr (s₂, pL))).trans (add_le_add ?_ ?_)
      · refine (SimpleGraph.edist_triangle (v := .inr (s₁, pL))).trans
            (add_le_add (htoL s₁ p₁) ?_)
        by_cases hs : s₁ = s₂
        · subst hs; simp
        · rw [ite_eq_right_iff.mpr (fun h ↦ (hs h).elim)]
          refine (SimpleGraph.edist_eq_one_iff_adj.mpr ?_).le
          rw [fig4CeilThirdGraph_adj_ne hs]
          dsimp only [pL, kL]
          exact ⟨by omega, by omega, .inl ⟨rfl, rfl⟩⟩
      · rw [SimpleGraph.edist_comm]; exact htoL s₂ p₂
    have hright : (fig4CeilThirdGraph r).edist (.inr (s₁, p₁)) (.inr (s₂, p₂)) ≤
        (((r - p₁.2.val) + (if s₁ = s₂ then 0 else 1) + (r - p₂.2.val) : ℕ) : ℕ∞) := by
      simp only [Nat.cast_add]
      refine (SimpleGraph.edist_triangle (v := .inr (s₂, pR))).trans (add_le_add ?_ ?_)
      · refine (SimpleGraph.edist_triangle (v := .inr (s₁, pR))).trans
            (add_le_add (htoR s₁ p₁) ?_)
        by_cases hs : s₁ = s₂
        · subst hs; simp
        · rw [ite_eq_right_iff.mpr (fun h ↦ (hs h).elim)]
          refine (SimpleGraph.edist_eq_one_iff_adj.mpr ?_).le
          rw [fig4CeilThirdGraph_adj_ne hs]
          dsimp only [pR, kL]
          exact ⟨by omega, by omega, .inr ⟨rfl, rfl⟩⟩
      · rw [SimpleGraph.edist_comm]; exact htoR s₂ p₂
    simp only [fig4CeilThirdDist]
    by_cases hs : s₁ = s₂
    · subst hs
      simp only [↓reduceIte, Nat.mono_cast.map_min] at hleft hright ⊢
      exact le_min (edist_inr_inr_le_triDist s₁ p₁ p₂) (le_min hhub (le_min hleft hright))
    · simp only [hs, ↓reduceIte, Nat.mono_cast.map_min] at hleft hright ⊢
      exact le_min hhub (le_min hleft hright)

private theorem natDist_triangle_le_one {x y z : ℕ} (h : Nat.dist x y ≤ 1) :
    Nat.dist x z ≤ Nat.dist y z + 1 := by
  simp only [Nat.dist] at h ⊢; omega

private theorem tri_adj_coord_bounds {r : ℕ} {p₁ p₂ : Σ k : Fin r, Fin (k.val + 2)}
    (hadj : (p₁.1 = p₂.1 ∧ Nat.dist p₁.2.val p₂.2.val = 1) ∨
      (p₁.1.val + 1 = p₂.1.val ∧ (p₂.2.val = p₁.2.val ∨ p₂.2.val = p₁.2.val + 1)) ∨
      (p₂.1.val + 1 = p₁.1.val ∧ (p₁.2.val = p₂.2.val ∨ p₁.2.val = p₂.2.val + 1))) :
    Nat.dist (p₁.1.val + 1) (p₂.1.val + 1) ≤ 1 ∧
      Nat.dist p₁.2.val p₂.2.val ≤ 1 ∧
      Nat.dist (p₁.1.val + 1 - p₁.2.val) (p₂.1.val + 1 - p₂.2.val) ≤ 1 := by
  have hj₁ := p₁.2.isLt; have hj₂ := p₂.2.isLt
  rcases hadj with ⟨hk, hd⟩ | ⟨hk, hj⟩ | ⟨hk, hj⟩
  · have hkval : p₁.1.val = p₂.1.val := congrArg Fin.val hk
    simp only [Nat.dist] at hd ⊢; omega
  · simp only [Nat.dist]; omega
  · simp only [Nat.dist]; omega

private theorem fig4TriDist_step_le {r : ℕ} {p₁ p₂ : Σ k : Fin r, Fin (k.val + 2)}
    (hadj : (p₁.1 = p₂.1 ∧ Nat.dist p₁.2.val p₂.2.val = 1) ∨
      (p₁.1.val + 1 = p₂.1.val ∧ (p₂.2.val = p₁.2.val ∨ p₂.2.val = p₁.2.val + 1)) ∨
      (p₂.1.val + 1 = p₁.1.val ∧ (p₁.2.val = p₂.2.val ∨ p₁.2.val = p₂.2.val + 1)))
    (pb : Σ k : Fin r, Fin (k.val + 2)) :
    fig4TriDist p₁ pb ≤ fig4TriDist p₂ pb + 1 := by
  obtain ⟨hL, ha, hb⟩ := tri_adj_coord_bounds hadj
  have h1 := natDist_triangle_le_one (z := pb.1.val + 1) hL
  have h2 := natDist_triangle_le_one (z := pb.2.val) ha
  have h3 := natDist_triangle_le_one (z := pb.1.val + 1 - pb.2.val) hb
  simp only [fig4TriDist]
  omega

private theorem dist_fig4CeilThirdGraph_eq {r : ℕ} (hr : 2 ≤ r)
    (a b : Unit ⊕ Bool × (Σ k : Fin r, Fin (k.val + 2))) :
    (fig4CeilThirdGraph r).dist a b = fig4CeilThirdDist r a b := by
  have hr1 : 1 ≤ r := by omega
  have hed := edist_fig4CeilThirdGraph_le hr a b
  have hreach := SimpleGraph.reachable_of_edist_ne_top
    (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hed)
  refine le_antisymm (ENat.toNat_le_of_le_natCast hed) ?_
  refine le_dist_of_step (fun x ↦ fig4CeilThirdDist r x b) (fig4CeilThirdDist_diag b)
    (fun {u v} hadj ↦ ?_) hreach
  rcases u with ⟨⟩ | ⟨s₁, p₁⟩ <;> rcases v with ⟨⟩ | ⟨s₂, p₂⟩
  · exact (fig4CeilThirdGraph_adj_inl_inl r hadj).elim
  · have hk₂ : p₂.1.val = 0 := (fig4CeilThirdGraph_adj_inl_inr r s₂ p₂).mp hadj
    rcases b with ⟨⟩ | ⟨sb, pb⟩
    · simp [fig4CeilThirdDist, hk₂]
    · have hk_b := pb.1.isLt; have hj_b := pb.2.isLt; have hj₂ := p₂.2.isLt
      have htri : pb.1.val ≤ fig4TriDist p₂ pb := by
        have hL : pb.1.val = Nat.dist (p₂.1.val + 1) (pb.1.val + 1) := by
          simp only [hk₂, Nat.dist]; omega
        exact hL.le.trans (le_max_left _ _)
      by_cases hs : s₂ = sb <;> simp only [fig4CeilThirdDist, hs, ↓reduceIte, hk₂] <;> omega
  · have hk₁ : p₁.1.val = 0 := (fig4CeilThirdGraph_adj_inr_inl r s₁ p₁).mp hadj
    rcases b with ⟨⟩ | ⟨sb, pb⟩
    · simp [fig4CeilThirdDist, hk₁]
    · by_cases hs : s₁ = sb <;> simp only [fig4CeilThirdDist, hs, ↓reduceIte, hk₁] <;> omega
  · by_cases hs : s₁ = s₂
    · subst hs
      rw [fig4CeilThirdGraph_adj_same] at hadj
      obtain ⟨hL, ha, hb⟩ := tri_adj_coord_bounds hadj
      rcases b with ⟨⟩ | ⟨sb, pb⟩
      · simp only [fig4CeilThirdDist]
        simp only [Nat.dist] at hL; omega
      · have hk₁ := p₁.1.isLt; have hj₁ := p₁.2.isLt
        have hk₂ := p₂.1.isLt; have hj₂ := p₂.2.isLt
        have htri := fig4TriDist_step_le hadj pb
        have hhub : (p₁.1.val + 1) + (pb.1.val + 1) ≤ (p₂.1.val + 1) + (pb.1.val + 1) + 1 := by
          simp only [Nat.dist] at hL; omega
        have hleft : ∀ δ : ℕ,
            (r - (p₁.1.val + 1) + p₁.2.val) + δ + (r - (pb.1.val + 1) + pb.2.val) ≤
              (r - (p₂.1.val + 1) + p₂.2.val) + δ + (r - (pb.1.val + 1) + pb.2.val) + 1 := by
          intro δ; simp only [Nat.dist] at hb; omega
        have hright : ∀ δ : ℕ,
            (r - p₁.2.val) + δ + (r - pb.2.val) ≤
              (r - p₂.2.val) + δ + (r - pb.2.val) + 1 := by
          intro δ; simp only [Nat.dist] at ha; omega
        by_cases hsb : s₁ = sb
        · simp only [fig4CeilThirdDist, hsb, ↓reduceIte]
          exact min4_step_le htri hhub (hleft 0) (hright 0)
        · simp only [fig4CeilThirdDist, hsb, ↓reduceIte]
          exact min3_step_le hhub (hleft 1) (hright 1)
    · rw [fig4CeilThirdGraph_adj_ne hs] at hadj
      rcases hadj with ⟨hk₁, hk₂, hj⟩
      rcases b with ⟨⟩ | ⟨sb, pb⟩
      · simp only [fig4CeilThirdDist]; omega
      · have hk_b := pb.1.isLt; have hj_b := pb.2.isLt
        rcases hj with ⟨hj₁, hj₂⟩ | ⟨hj₁, hj₂⟩
        · have hp₂_eq : p₂ = ⟨⟨r - 1, by omega⟩, ⟨0, by dsimp; omega⟩⟩ :=
            sigma_fin_ext (by dsimp; omega) (by dsimp; omega)
          have htri2 : fig4TriDist p₂ pb = r - (pb.1.val + 1) + pb.2.val := by
            rw [fig4TriDist_comm, hp₂_eq, fig4TriDist_outerLeft hr1 pb]
          by_cases hs1 : s₁ = sb <;> by_cases hs2 : s₂ = sb
          · exact (hs (hs1.trans hs2.symm)).elim
          · simp only [fig4CeilThirdDist, hs1, hs2, ↓reduceIte, hk₁, hk₂, hj₁, hj₂]; omega
          · simp only [fig4CeilThirdDist, hs1, hs2, ↓reduceIte, hk₁, hk₂, hj₁, hj₂, htri2]; omega
          · cases s₁ <;> cases s₂ <;> cases sb <;> simp_all
        · have hp₂_eq : p₂ = ⟨⟨r - 1, by omega⟩, ⟨r, by dsimp; omega⟩⟩ :=
            sigma_fin_ext (by dsimp; omega) (by dsimp; omega)
          have htri2 : fig4TriDist p₂ pb = r - pb.2.val := by
            rw [fig4TriDist_comm, hp₂_eq, fig4TriDist_outerRight hr1 pb]
          by_cases hs1 : s₁ = sb <;> by_cases hs2 : s₂ = sb
          · exact (hs (hs1.trans hs2.symm)).elim
          · simp only [fig4CeilThirdDist, hs1, hs2, ↓reduceIte, hk₁, hk₂, hj₁, hj₂]; omega
          · simp only [fig4CeilThirdDist, hs1, hs2, ↓reduceIte, hk₁, hk₂, hj₁, hj₂, htri2]; omega
          · cases s₁ <;> cases s₂ <;> cases sb <;> simp_all

/-- Closed-form distance from `.inl ()` to `.inr (s, p)` in `fig4CeilThirdGraph r` (`2 ≤ r`). -/
theorem dist_fig4CeilThirdGraph_inl_inr {r : ℕ} (hr : 2 ≤ r) (s : Bool)
    (p : Σ k : Fin r, Fin (k.val + 2)) :
    (fig4CeilThirdGraph r).dist (.inl ()) (.inr (s, p)) = p.1.val + 1 :=
  dist_fig4CeilThirdGraph_eq hr (.inl ()) (.inr (s, p))

/-- Closed-form distance from `.inr (s, p)` to `.inl ()` in `fig4CeilThirdGraph r` (`2 ≤ r`). -/
theorem dist_fig4CeilThirdGraph_inr_inl {r : ℕ} (hr : 2 ≤ r) (s : Bool)
    (p : Σ k : Fin r, Fin (k.val + 2)) :
    (fig4CeilThirdGraph r).dist (.inr (s, p)) (.inl ()) = p.1.val + 1 :=
  dist_fig4CeilThirdGraph_eq hr (.inr (s, p)) (.inl ())

/-- Closed-form distance between `.inr (s₁, p₁)` and `.inr (s₂, p₂)` in `fig4CeilThirdGraph r`
(`2 ≤ r`). -/
theorem dist_fig4CeilThirdGraph_inr_inr {r : ℕ} (hr : 2 ≤ r) (s₁ s₂ : Bool)
    (p₁ p₂ : Σ k : Fin r, Fin (k.val + 2)) :
    (fig4CeilThirdGraph r).dist (.inr (s₁, p₁)) (.inr (s₂, p₂)) =
      let L₁ := p₁.1.val + 1
      let L₂ := p₂.1.val + 1
      let δ := if s₁ = s₂ then 0 else 1
      let triDist := max (Nat.dist L₁ L₂)
        (max (Nat.dist p₁.2.val p₂.2.val) (Nat.dist (L₁ - p₁.2.val) (L₂ - p₂.2.val)))
      let viaHub := L₁ + L₂
      let viaLeft := (r - L₁ + p₁.2.val) + δ + (r - L₂ + p₂.2.val)
      let viaRight := (r - p₁.2.val) + δ + (r - p₂.2.val)
      if s₁ = s₂ then min triDist (min viaHub (min viaLeft viaRight))
      else min viaHub (min viaLeft viaRight) :=
  dist_fig4CeilThirdGraph_eq hr (.inr (s₁, p₁)) (.inr (s₂, p₂))

/-- For `2 ≤ r`, `fig4CeilThirdGraph r` is connected. -/
theorem connected_fig4CeilThirdGraph {r : ℕ} (hr : 2 ≤ r) :
    (fig4CeilThirdGraph r).Connected := by
  have : Nonempty (Unit ⊕ Bool × (Σ k : Fin r, Fin (k.val + 2))) := ⟨.inl ()⟩
  exact ⟨fun a b ↦ SimpleGraph.reachable_of_edist_ne_top
    (ne_top_of_le_ne_top (ENat.natCast_ne_top _) (edist_fig4CeilThirdGraph_le hr a b))⟩

/-- For `2 ≤ r`, the hub `.inl ()` of `fig4CeilThirdGraph r` has eccentricity `r`. -/
theorem eccent_fig4CeilThirdGraph_inl {r : ℕ} (hr : 2 ≤ r) :
    (fig4CeilThirdGraph r).eccent (.inl ()) = r := by
  have hconn := connected_fig4CeilThirdGraph hr
  refine le_antisymm (SimpleGraph.eccent_le_iff _ _ |>.mpr ?_) ?_
  · rintro (⟨⟩ | ⟨s, p⟩)
    · simp
    · rw [← (hconn _ _).coe_dist_eq_edist, dist_fig4CeilThirdGraph_inl_inr hr, Nat.cast_le]
      exact p.1.isLt
  · let w : Unit ⊕ Bool × (Σ k : Fin r, Fin (k.val + 2)) :=
      .inr (false, ⟨⟨r - 1, by omega⟩, ⟨0, by dsimp; omega⟩⟩)
    calc (r : ℕ∞) = ((fig4CeilThirdGraph r).dist (.inl ()) w : ℕ∞) := by
          rw [dist_fig4CeilThirdGraph_inl_inr hr, Nat.cast_inj]; dsimp [w]; omega
      _ = (fig4CeilThirdGraph r).edist (.inl ()) w := (hconn _ _).coe_dist_eq_edist
      _ ≤ (fig4CeilThirdGraph r).eccent (.inl ()) := (fig4CeilThirdGraph r).edist_le_eccent

/-- For `2 ≤ r`, every non-hub vertex `.inr (s, p)` in `fig4CeilThirdGraph r` has eccentricity at
least `r + 1`. -/
theorem le_eccent_fig4CeilThirdGraph_inr {r : ℕ} (hr : 2 ≤ r) (s : Bool)
    (p : Σ k : Fin r, Fin (k.val + 2)) :
    ((r + 1 : ℕ) : ℕ∞) ≤ (fig4CeilThirdGraph r).eccent (.inr (s, p)) := by
  have hconn := connected_fig4CeilThirdGraph hr
  have hk := p.1.isLt; have hj := p.2.isLt
  let w : Unit ⊕ Bool × (Σ k : Fin r, Fin (k.val + 2)) :=
    .inr (!s, ⟨⟨r - 1, by omega⟩, ⟨(p.1.val + 1) - p.2.val, by dsimp; omega⟩⟩)
  have hsne : s ≠ !s := by cases s <;> decide
  calc ((r + 1 : ℕ) : ℕ∞) ≤ ((fig4CeilThirdGraph r).dist (.inr (s, p)) w : ℕ∞) := by
        rw [dist_fig4CeilThirdGraph_eq hr, Nat.cast_le]
        dsimp only [w]
        simp only [fig4CeilThirdDist, hsne, ↓reduceIte]; omega
    _ = (fig4CeilThirdGraph r).edist (.inr (s, p)) w := (hconn _ _).coe_dist_eq_edist
    _ ≤ (fig4CeilThirdGraph r).eccent (.inr (s, p)) := (fig4CeilThirdGraph r).edist_le_eccent

private theorem fig4CeilThirdDist_le_diam {r : ℕ}
    (a b : Unit ⊕ Bool × (Σ k : Fin r, Fin (k.val + 2))) :
    fig4CeilThirdDist r a b ≤ r + (r + 2) / 3 := by
  rcases a with ⟨⟩ | ⟨s₁, p₁⟩ <;> rcases b with ⟨⟩ | ⟨s₂, p₂⟩
  · simp [fig4CeilThirdDist]
  · have hk₂ := p₂.1.isLt; simp only [fig4CeilThirdDist]; omega
  · have hk₁ := p₁.1.isLt; simp only [fig4CeilThirdDist]; omega
  · have hk₁ := p₁.1.isLt; have hj₁ := p₁.2.isLt
    have hk₂ := p₂.1.isLt; have hj₂ := p₂.2.isLt
    by_cases hs : s₁ = s₂
    · simp only [fig4CeilThirdDist, hs, ↓reduceIte]
      have hmin : min (p₁.1.val + 1 + (p₂.1.val + 1))
          (min (r - (p₁.1.val + 1) + p₁.2.val + 0 + (r - (p₂.1.val + 1) + p₂.2.val))
            (r - p₁.2.val + 0 + (r - p₂.2.val))) ≤ r + (r + 2) / 3 := by omega
      exact (min_le_right _ _).trans hmin
    · simp only [fig4CeilThirdDist, hs, ↓reduceIte]; omega

private theorem exists_dist_eq_fig4CeilThird_diam {r : ℕ} (hr : 2 ≤ r) :
    ∃ a b : Unit ⊕ Bool × (Σ k : Fin r, Fin (k.val + 2)),
      (fig4CeilThirdGraph r).dist a b = r + (r + 2) / 3 := by
  let d := r + (r + 2) / 3
  let L₁ := d / 2
  let L₂ := d - L₁
  let Sj := 2 * r + 1 - d
  let j₁ := min L₁ Sj
  let j₂ := Sj - j₁
  have hL₁ : 1 ≤ L₁ ∧ L₁ ≤ r := by dsimp [L₁, d]; omega
  have hL₂ : 1 ≤ L₂ ∧ L₂ ≤ r := by dsimp [L₂, L₁, d]; omega
  have hj₁ : j₁ ≤ L₁ := min_le_left _ _
  have hj₂ : j₂ ≤ L₂ := by dsimp [j₂, j₁, Sj, L₂, L₁, d]; omega
  let u : Unit ⊕ Bool × (Σ k : Fin r, Fin (k.val + 2)) :=
    .inr (false, ⟨⟨L₁ - 1, by omega⟩, ⟨j₁, by dsimp; omega⟩⟩)
  let v : Unit ⊕ Bool × (Σ k : Fin r, Fin (k.val + 2)) :=
    .inr (true, ⟨⟨L₂ - 1, by omega⟩, ⟨j₂, by dsimp; omega⟩⟩)
  refine ⟨u, v, ?_⟩
  rw [dist_fig4CeilThirdGraph_eq hr]
  dsimp only [u, v]
  simp only [fig4CeilThirdDist, Bool.false_eq_true, ↓reduceIte]
  dsimp only [j₂, j₁, Sj, L₂, L₁, d]
  omega

/-- Ceiling division identity `⌈(r : ℚ) / 3⌉₊ = (r + 2) / 3` for all natural numbers `r`. -/
theorem nat_ceil_div_three (r : ℕ) : ⌈(r : ℚ) / 3⌉₊ = (r + 2) / 3 := by
  refine le_antisymm ?_ ?_
  · rw [Nat.ceil_le, div_le_iff₀ (by positivity : (0 : ℚ) < 3)]
    exact_mod_cast (show r ≤ (r + 2) / 3 * 3 by omega)
  · have hle : (r : ℚ) / 3 ≤ (⌈(r : ℚ) / 3⌉₊ : ℚ) := Nat.le_ceil _
    rw [div_le_iff₀ (by positivity : (0 : ℚ) < 3)] at hle
    have hnat : r ≤ ⌈(r : ℚ) / 3⌉₊ * 3 := by exact_mod_cast hle
    omega

/-- For `2 ≤ r`, `fig4CeilThirdGraph r` has `ℕ`-valued radius `r`. -/
theorem toNat_radius_fig4CeilThirdGraph {r : ℕ} (hr : 2 ≤ r) :
    (fig4CeilThirdGraph r).radius.toNat = r := by
  have hrad : (fig4CeilThirdGraph r).radius = r := by
    refine le_antisymm
      ((fig4CeilThirdGraph r).radius_le_eccent.trans_eq (eccent_fig4CeilThirdGraph_inl hr))
      (le_iInf ?_)
    rintro (⟨⟩ | ⟨s, p⟩)
    · exact (eccent_fig4CeilThirdGraph_inl hr).ge
    · exact (Nat.cast_le.mpr (by omega : r ≤ r + 1)).trans
        (le_eccent_fig4CeilThirdGraph_inr hr s p)
  rw [hrad, ENat.toNat_natCast]

/-- Natural-number division form of the diameter of `fig4CeilThirdGraph r` (`2 ≤ r`). -/
theorem diam_fig4CeilThirdGraph_nat {r : ℕ} (hr : 2 ≤ r) :
    (fig4CeilThirdGraph r).diam = r + (r + 2) / 3 := by
  have hconn := connected_fig4CeilThirdGraph hr
  have hed : (fig4CeilThirdGraph r).ediam = ((r + (r + 2) / 3 : ℕ) : ℕ∞) := by
    refine le_antisymm (iSup_le fun a ↦ SimpleGraph.eccent_le_iff _ _ |>.mpr fun b ↦ ?_) ?_
    · rw [← (hconn a b).coe_dist_eq_edist, dist_fig4CeilThirdGraph_eq hr, Nat.cast_le]
      exact fig4CeilThirdDist_le_diam a b
    · obtain ⟨u, v, huv⟩ := exists_dist_eq_fig4CeilThird_diam hr
      calc ((r + (r + 2) / 3 : ℕ) : ℕ∞)
          = ((fig4CeilThirdGraph r).dist u v : ℕ∞) := by rw [huv]
        _ = (fig4CeilThirdGraph r).edist u v := (hconn u v).coe_dist_eq_edist
        _ ≤ (fig4CeilThirdGraph r).eccent u := (fig4CeilThirdGraph r).edist_le_eccent
        _ ≤ (fig4CeilThirdGraph r).ediam := (fig4CeilThirdGraph r).eccent_le_ediam
  rw [SimpleGraph.diam, hed, ENat.toNat_natCast]

/-- For `2 ≤ r`, `fig4CeilThirdGraph r` has diameter `r + ⌈(r : ℚ) / 3⌉₊`. -/
theorem diam_fig4CeilThirdGraph {r : ℕ} (hr : 2 ≤ r) :
    (fig4CeilThirdGraph r).diam = r + ⌈(r : ℚ) / 3⌉₊ := by
  rw [nat_ceil_div_three, diam_fig4CeilThirdGraph_nat hr]

/-- For `2 ≤ r`, `.inl ()` is the unique central vertex of `fig4CeilThirdGraph r`. -/
theorem center_fig4CeilThirdGraph {r : ℕ} (hr : 2 ≤ r) :
    (fig4CeilThirdGraph r).center = {.inl ()} := by
  have hrad : (fig4CeilThirdGraph r).radius = r := by
    rw [← (connected_fig4CeilThirdGraph hr).coe_toNat_radius,
      toNat_radius_fig4CeilThirdGraph hr]
  ext a; rcases a with ⟨⟩ | ⟨s, p⟩
  · simp [SimpleGraph.mem_center_iff, eccent_fig4CeilThirdGraph_inl hr, hrad]
  · simp only [SimpleGraph.mem_center_iff, hrad, Set.mem_singleton_iff, reduceCtorEq, iff_false]
    intro heq
    have hlb := le_eccent_fig4CeilThirdGraph_inr hr s p
    rw [heq, Nat.cast_le] at hlb; omega

/-- Complete metric specification of `fig4CeilThirdGraph r` for `2 ≤ r`. -/
theorem fig4CeilThirdGraph_spec {r : ℕ} (hr : 2 ≤ r) :
    (fig4CeilThirdGraph r).Connected ∧
      (fig4CeilThirdGraph r).radius.toNat = r ∧
      (fig4CeilThirdGraph r).diam = r + ⌈(r : ℚ) / 3⌉₊ ∧
      (fig4CeilThirdGraph r).center = {.inl ()} :=
  ⟨connected_fig4CeilThirdGraph hr, toNat_radius_fig4CeilThirdGraph hr,
    diam_fig4CeilThirdGraph hr, center_fig4CeilThirdGraph hr⟩

/-- Replacing `.inl ()` in `fig4CeilThirdGraph r` (`2 ≤ r`) with any nonempty graph `H` yields a
connected graph of radius `r`, diameter `r + ⌈(r : ℚ) / 3⌉₊`, and induced center isomorphic to
`H`. -/
theorem exists_fig4CeilThird_center_iso {W : Type*} [Nonempty W] {r : ℕ} (hr : 2 ≤ r)
    (H : SimpleGraph W) :
    (replaceVertexWith (fig4CeilThirdGraph r) (.inl ()) H).Connected ∧
      (replaceVertexWith (fig4CeilThirdGraph r) (.inl ()) H).radius.toNat = r ∧
      (replaceVertexWith (fig4CeilThirdGraph r) (.inl ()) H).diam = r + ⌈(r : ℚ) / 3⌉₊ ∧
      Nonempty ((replaceVertexWith (fig4CeilThirdGraph r) (.inl ()) H).induce
        (replaceVertexWith (fig4CeilThirdGraph r) (.inl ()) H).center ≃g H) := by
  have : Nontrivial (Unit ⊕ Bool × (Σ k : Fin r, Fin (k.val + 2))) :=
    ⟨.inl (), .inr (false, ⟨⟨0, by omega⟩, ⟨0, by dsimp; omega⟩⟩), by simp⟩
  have hcard : 1 < Nat.card (Unit ⊕ Bool × (Σ k : Fin r, Fin (k.val + 2))) :=
    natCard_gt_one_of_nontrivial
  obtain ⟨hconn, hrad, hdiam, hcent⟩ := fig4CeilThirdGraph_spec hr
  obtain ⟨hcG, hrG, hdG, hiso⟩ := prop_one_replaceVertexWith hconn hcard (by omega) hcent H
  exact ⟨hcG, hrG.trans hrad, hdG.trans hdiam, hiso⟩

end Papers.arxiv_2111_00415

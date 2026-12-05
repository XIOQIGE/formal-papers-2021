module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: T K Jahfar, A V Chithra, "Construction of
   equienergetic and Randic' equienergetic graphs", arXiv:2105.06819,
   https://arxiv.org/abs/2105.06819. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_06819.Defs

/-!
# Bipartite Subdivision Blowup `S(G)_t^n`, Spectra, Energies, and Integrality

Formalizes Operation 3.2 and the `S(G)_t^n` results in Section 3 of T K Jahfar and A V Chithra,
*"Construction of equienergetic and Randić equienergetic graphs"* (`arXiv:2105.06819v1`):
1. Op 3.2 (`subdivisionBipartiteBlowup`, `S(G)_t^n`), counts/degrees, `S(G)_0^0 ≃g S(G)`,
   bipartiteness, connectedness, and Kronecker block matrices (`adjMatrix`, `randicMatrix`).
2. Adjacency eigenvector lift/spectrum (`thm_3_7`), energy (`cor_3_8`), `S(K_2)_1^2`,
   `S(K_{1,3})_1^1`, integrality for `t = n` (`cor_3_9`), and `S(K_{1,3})_n^n`.
3. Randić eigenvector lift, spectrum, charpoly, and `ε_R(S(G)_t^n) = ε_R(S(G))` (`thm_3_10`).

## Source correspondence (`subdivision_final.tex`, `arXiv:2105.06819v1`)

- Op 3.2 (``, L886–960) → `subdivisionBipartiteBlowup`,
  `card_verts_subdivisionBipartiteBlowup`, degrees/edges, isomorphisms, `isBipartite_*`,
  `Connected.subdivisionBipartiteBlowup*`, `adjMatrix_*`, `randicMatrix_*`.
- Thm 3.7 (``, L962–1062) & Cor 3.8 (L1078–1080) → `thm_3_7_*`, `cor_3_8_*`.
- Ex 3.2–3.3 (L1081–1112), Cor 3.9 & Ex 3.4 (L1124–1132) → `example_3_2_*`, `example_3_3_*`,
  `cor_3_9_*`, `example_3_4_*`.
- Thm 3.10 (``, L1167–1362) → `thm_3_10_*`, `charpoly_randicMatrix_*`.

## Formalization Notes

Display matrices in `subdivision_final.tex` (L930–960, L1215–1354) wrote `t D` / `2 n I_q` (and
`((n - 1) D)^(-1/2)`, `√t M`, `√n N`) instead of `(t + 1) D` / `2(n + 1) I_q` (and `√(t + 1) M`,
`√(n + 1) N`), and L1174 wrote `R(S(G)_t^n) V = γ_i V` for `R(S(G)) V = γ_i V`. Theorems hold
for all `n, t : ℕ` (`n + 1`, `t + 1` copies); connectedness requires `n = 0 ∨ Nontrivial V`.
-/

public section

namespace Papers.arxiv_2105_06819

open scoped Matrix Polynomial Kronecker

/-! ### 1. Operation 3.2: The Bipartite Subdivision Blowup `S(G)_t^n` -/

section Operation32

/-- **Operation 3.2**: bipartite subdivision blowup `S(G)_t^n`, with `n + 1` copies of `V` and
`t + 1` copies of `G.edgeSet`. -/
def subdivisionBipartiteBlowup {V : Type*} (G : SimpleGraph V) (n t : ℕ) :
    SimpleGraph ((Fin (n + 1) × V) ⊕ (Fin (t + 1) × G.edgeSet)) where
  Adj x y := match x, y with
    | .inl (_, v), .inr (_, e) => v ∈ (e : Sym2 V)
    | .inr (_, e), .inl (_, v) => v ∈ (e : Sym2 V)
    | .inl _, .inl _ | .inr _, .inr _ => False
  symm := ⟨by rintro (⟨_, _⟩ | ⟨_, _⟩) (⟨_, _⟩ | ⟨_, _⟩) h <;> exact h⟩
  loopless := ⟨by rintro (⟨_, _⟩ | ⟨_, _⟩) h <;> exact h⟩

/-- Definitional expansion of `subdivisionBipartiteBlowup`. -/
theorem subdivisionBipartiteBlowup_def {V : Type*} (G : SimpleGraph V) (n t : ℕ) :
    subdivisionBipartiteBlowup G n t =
      { Adj := fun x y ↦ match x, y with
          | .inl (_, v), .inr (_, e) => v ∈ (e : Sym2 V)
          | .inr (_, e), .inl (_, v) => v ∈ (e : Sym2 V)
          | .inl _, .inl _ | .inr _, .inr _ => False
        symm := ⟨by rintro (⟨_, _⟩ | ⟨_, _⟩) (⟨_, _⟩ | ⟨_, _⟩) h <;> exact h⟩
        loopless := ⟨by rintro (⟨_, _⟩ | ⟨_, _⟩) h <;> exact h⟩ } := by rfl

/-- No two original-vertex copies are adjacent in `subdivisionBipartiteBlowup G n t`. -/
@[simp, grind =] theorem subdivisionBipartiteBlowup_adj_inl_inl {V : Type*} (G : SimpleGraph V)
    (n t : ℕ) (a b : Fin (n + 1) × V) :
    (subdivisionBipartiteBlowup G n t).Adj (.inl a) (.inl b) ↔ False := by rfl

/-- No two subdivision-edge copies are adjacent in `subdivisionBipartiteBlowup G n t`. -/
@[simp, grind =] theorem subdivisionBipartiteBlowup_adj_inr_inr {V : Type*} (G : SimpleGraph V)
    (n t : ℕ) (a b : Fin (t + 1) × G.edgeSet) :
    (subdivisionBipartiteBlowup G n t).Adj (.inr a) (.inr b) ↔ False := by rfl

/-- Adjacency between `.inl (i, v)` and `.inr (j, e)` in `subdivisionBipartiteBlowup G n t`. -/
@[simp, grind =] theorem subdivisionBipartiteBlowup_adj_inl_inr {V : Type*} (G : SimpleGraph V)
    (n t : ℕ) (i : Fin (n + 1)) (v : V) (j : Fin (t + 1)) (e : G.edgeSet) :
    (subdivisionBipartiteBlowup G n t).Adj (.inl (i, v)) (.inr (j, e)) ↔
      v ∈ (e : Sym2 V) := by rfl

/-- Adjacency between `.inr (j, e)` and `.inl (i, v)` in `subdivisionBipartiteBlowup G n t`. -/
@[simp, grind =] theorem subdivisionBipartiteBlowup_adj_inr_inl {V : Type*} (G : SimpleGraph V)
    (n t : ℕ) (j : Fin (t + 1)) (e : G.edgeSet) (i : Fin (n + 1)) (v : V) :
    (subdivisionBipartiteBlowup G n t).Adj (.inr (j, e)) (.inl (i, v)) ↔
      v ∈ (e : Sym2 V) := by rfl

/-- Product-pair adjacency between `.inl a` and `.inr b`. -/
theorem subdivisionBipartiteBlowup_adj_inl_inr_prod {V : Type*} (G : SimpleGraph V) (n t : ℕ)
    (a : Fin (n + 1) × V) (b : Fin (t + 1) × G.edgeSet) :
    (subdivisionBipartiteBlowup G n t).Adj (.inl a) (.inr b) ↔ a.2 ∈ (b.2 : Sym2 V) := by rfl

/-- Product-pair adjacency between `.inr b` and `.inl a`. -/
theorem subdivisionBipartiteBlowup_adj_inr_inl_prod {V : Type*} (G : SimpleGraph V) (n t : ℕ)
    (b : Fin (t + 1) × G.edgeSet) (a : Fin (n + 1) × V) :
    (subdivisionBipartiteBlowup G n t).Adj (.inr b) (.inl a) ↔ a.2 ∈ (b.2 : Sym2 V) := by rfl

/-- Decidable adjacency in `subdivisionBipartiteBlowup G n t`. -/
instance instDecidableRelSubdivisionBipartiteBlowupAdj {V : Type*} (G : SimpleGraph V) (n t : ℕ)
    [DecidableEq V] : DecidableRel (subdivisionBipartiteBlowup G n t).Adj
  | .inl _, .inl _ => decidable_of_iff False (by simp)
  | .inr _, .inr _ => decidable_of_iff False (by simp)
  | .inl (_, v), .inr (_, e) => decidable_of_iff (v ∈ (e : Sym2 V)) (by simp)
  | .inr (_, e), .inl (_, v) => decidable_of_iff (v ∈ (e : Sym2 V)) (by simp)

/-- Vertex count of `S(G)_t^n`: `(n + 1) * |V| + (t + 1) * |E(G)|`. -/
theorem card_verts_subdivisionBipartiteBlowup {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (n t : ℕ) :
    Fintype.card ((Fin (n + 1) × V) ⊕ (Fin (t + 1) × G.edgeSet)) =
      (n + 1) * Fintype.card V + (t + 1) * G.edgeFinset.card := by
  simp [SimpleGraph.edgeFinset, Set.toFinset_card]

/-- Degree of `.inl (i, v)` in `subdivisionBipartiteBlowup G n t` is `(t + 1) * G.degree v`. -/
@[simp, grind =] theorem degree_subdivisionBipartiteBlowup_inl {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (n t : ℕ) (i : Fin (n + 1)) (v : V) :
    (subdivisionBipartiteBlowup G n t).degree (.inl (i, v)) = (t + 1) * G.degree v := by
  have h := (subdivisionBipartiteBlowup G n t).degree_eq_sum_if_adj (R := ℕ) (.inl (i, v))
  have hrow : ∑ e : G.edgeSet, (if v ∈ (e : Sym2 V) then 1 else 0) = G.degree v := by
    simpa only [SimpleGraph.vertexEdgeIncMatrix_apply, Nat.cast_id] using
      G.sum_vertexEdgeIncMatrix_row ℕ v
  simp only [Nat.cast_id, Fintype.sum_sum_type, subdivisionBipartiteBlowup_adj_inl_inl, ite_false,
    Finset.sum_const_zero, zero_add, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ,
    subdivisionBipartiteBlowup_adj_inl_inr, hrow, Fintype.card_fin, smul_eq_mul] at h; exact h

/-- Degree of `.inr (j, e)` in `subdivisionBipartiteBlowup G n t` is `2 * (n + 1)`. -/
@[simp, grind =] theorem degree_subdivisionBipartiteBlowup_inr {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (n t : ℕ) (j : Fin (t + 1))
    (e : G.edgeSet) :
    (subdivisionBipartiteBlowup G n t).degree (.inr (j, e)) = 2 * (n + 1) := by
  have h := (subdivisionBipartiteBlowup G n t).degree_eq_sum_if_adj (R := ℕ) (.inr (j, e))
  have hcol : ∑ v : V, (if v ∈ (e : Sym2 V) then 1 else 0) = 2 := by
    simpa only [SimpleGraph.vertexEdgeIncMatrix_apply, Nat.cast_id] using
      G.sum_vertexEdgeIncMatrix_col ℕ e
  simp only [Nat.cast_id, Fintype.sum_sum_type, subdivisionBipartiteBlowup_adj_inr_inr, ite_false,
    Finset.sum_const_zero, add_zero, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ,
    subdivisionBipartiteBlowup_adj_inr_inl, hcol, Fintype.card_fin, smul_eq_mul] at h; omega

/-- Edge count of `S(G)_t^n`: `2 * (n + 1) * (t + 1) * |E(G)|`. -/
@[simp, grind =] theorem card_edgeFinset_subdivisionBipartiteBlowup {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (n t : ℕ) :
    (subdivisionBipartiteBlowup G n t).edgeFinset.card =
      2 * (n + 1) * (t + 1) * G.edgeFinset.card := by
  have h1 := (subdivisionBipartiteBlowup G n t).sum_degrees_eq_twice_card_edges
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type] at h1
  simp only [degree_subdivisionBipartiteBlowup_inl, degree_subdivisionBipartiteBlowup_inr,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, ← Finset.mul_sum,
    G.sum_degrees_eq_twice_card_edges, show Fintype.card G.edgeSet = G.edgeFinset.card by
      simp [SimpleGraph.edgeFinset, Set.toFinset_card]] at h1
  exact Nat.eq_of_mul_eq_mul_left two_pos (by nlinarith)

/-- When `n = 0` and `t = 0`, `subdivisionBipartiteBlowup G 0 0 ≃g G.subdivisionGraph`. -/
def subdivisionBipartiteBlowupZeroZeroIso {V : Type*} (G : SimpleGraph V) :
    subdivisionBipartiteBlowup G 0 0 ≃g G.subdivisionGraph where
  toEquiv := Equiv.sumCongr (Equiv.uniqueProd V (Fin 1)) (Equiv.uniqueProd G.edgeSet (Fin 1))
  map_rel_iff' := by rintro (⟨i, v⟩ | ⟨j, e⟩) (⟨i', w⟩ | ⟨j', f⟩) <;> simp

/-- Action of `subdivisionBipartiteBlowupZeroZeroIso` on left vertices. -/
@[simp, grind =] theorem subdivisionBipartiteBlowupZeroZeroIso_apply_inl {V : Type*}
    (G : SimpleGraph V) (i : Fin 1) (v : V) :
    subdivisionBipartiteBlowupZeroZeroIso G (.inl (i, v)) = .inl v := by rfl

/-- Action of `subdivisionBipartiteBlowupZeroZeroIso` on right vertices. -/
@[simp, grind =] theorem subdivisionBipartiteBlowupZeroZeroIso_apply_inr {V : Type*}
    (G : SimpleGraph V) (j : Fin 1) (e : G.edgeSet) :
    subdivisionBipartiteBlowupZeroZeroIso G (.inr (j, e)) = .inr e := by rfl

/-- Inverse action of `subdivisionBipartiteBlowupZeroZeroIso` on left vertices. -/
@[simp, grind =] theorem subdivisionBipartiteBlowupZeroZeroIso_symm_apply_inl {V : Type*}
    (G : SimpleGraph V) (v : V) :
    (subdivisionBipartiteBlowupZeroZeroIso G).symm (.inl v) = .inl (0, v) := by rfl

/-- Inverse action of `subdivisionBipartiteBlowupZeroZeroIso` on right vertices. -/
@[simp, grind =] theorem subdivisionBipartiteBlowupZeroZeroIso_symm_apply_inr {V : Type*}
    (G : SimpleGraph V) (e : G.edgeSet) :
    (subdivisionBipartiteBlowupZeroZeroIso G).symm (.inr e) = .inr (0, e) := by rfl

private lemma map_mem_edgeSet {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) {s : Sym2 V} (hs : s ∈ G.edgeSet) : s.map φ ∈ H.edgeSet := by
  induction s using Sym2.ind with | _ a b => exact H.mem_edgeSet.mpr (φ.map_adj_iff.mpr hs)

/-- A graph isomorphism `G ≃g H` induces an isomorphism `S(G)_t^n ≃g S(H)_t^n`. -/
def Iso.subdivisionBipartiteBlowup {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (n t : ℕ) :
    subdivisionBipartiteBlowup G n t ≃g subdivisionBipartiteBlowup H n t where
  toEquiv := Equiv.sumCongr (Equiv.prodCongr (Equiv.refl (Fin (n + 1))) φ.toEquiv)
    (Equiv.prodCongr (Equiv.refl (Fin (t + 1)))
      { toFun := fun e ↦ ⟨e.1.map φ, map_mem_edgeSet φ e.2⟩
        invFun := fun e ↦ ⟨e.1.map φ.symm, map_mem_edgeSet φ.symm e.2⟩
        left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (by simp [Sym2.map_map])
        right_inv := fun ⟨_, _⟩ ↦ Subtype.ext (by simp [Sym2.map_map]) })
  map_rel_iff' := by
    rintro (⟨i, v⟩ | ⟨j, e, he⟩) (⟨i', w⟩ | ⟨j', f, hf⟩) <;>
      simp [Sym2.mem_map, φ.injective.eq_iff]

/-- Action of `Iso.subdivisionBipartiteBlowup` on left vertices. -/
@[simp, grind =] theorem Iso.subdivisionBipartiteBlowup_apply_inl {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) (n t : ℕ) (i : Fin (n + 1)) (v : V) :
    Iso.subdivisionBipartiteBlowup φ n t (.inl (i, v)) = .inl (i, φ v) := by rfl

/-- Inverse action of `Iso.subdivisionBipartiteBlowup` on left vertices. -/
@[simp, grind =] theorem Iso.subdivisionBipartiteBlowup_symm_apply_inl {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) (n t : ℕ) (i : Fin (n + 1)) (w : W) :
    (Iso.subdivisionBipartiteBlowup φ n t).symm (.inl (i, w)) = .inl (i, φ.symm w) := by rfl

/-- Action of `Iso.subdivisionBipartiteBlowup` on right vertices. -/
@[simp, grind =] theorem Iso.subdivisionBipartiteBlowup_apply_inr {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) (n t : ℕ) (j : Fin (t + 1))
    (e : G.edgeSet) :
    Iso.subdivisionBipartiteBlowup φ n t (.inr (j, e)) =
      .inr (j, ⟨(e : Sym2 V).map φ, by rcases e with ⟨s, hs⟩; induction s using Sym2.ind with
        | _ a b => exact H.mem_edgeSet.mpr (φ.map_adj_iff.mpr (G.mem_edgeSet.mp hs))⟩) := by rfl

/-- Inverse action of `Iso.subdivisionBipartiteBlowup` on right vertices. -/
@[simp, grind =] theorem Iso.subdivisionBipartiteBlowup_symm_apply_inr {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) (n t : ℕ) (j : Fin (t + 1))
    (e : H.edgeSet) :
    (Iso.subdivisionBipartiteBlowup φ n t).symm (.inr (j, e)) =
      .inr (j, ⟨(e : Sym2 W).map φ.symm, by rcases e with ⟨s, hs⟩; induction s using Sym2.ind with
        | _ a b => exact G.mem_edgeSet.mpr (φ.symm.map_adj_iff.mpr (H.mem_edgeSet.mp hs))⟩) := by
  rfl

/-- Every bipartite subdivision blowup `subdivisionBipartiteBlowup G n t` is bipartite. -/
theorem isBipartite_subdivisionBipartiteBlowup {V : Type*} (G : SimpleGraph V) (n t : ℕ) :
    (subdivisionBipartiteBlowup G n t).IsBipartite :=
  ⟨SimpleGraph.Coloring.mk (fun x ↦ Sum.casesOn x (fun _ ↦ (0 : Fin 2)) (fun _ ↦ 1)) (by
    rintro (⟨i, v⟩ | ⟨j, e⟩) (⟨i', w⟩ | ⟨j', f⟩) h <;> simp_all)⟩

private def liftWalkSubdivisionBipartiteBlowup {V : Type*} {G : SimpleGraph V} (n t : ℕ) :
    ∀ {u v : V}, G.Walk u v → (subdivisionBipartiteBlowup G n t).Walk (.inl (0, u)) (.inl (0, v))
  | _, _, .nil => .nil
  | u, _, .cons (v := w) huw p =>
    let e : G.edgeSet := ⟨s(u, w), G.mem_edgeSet.mpr huw⟩
    .cons ((subdivisionBipartiteBlowup_adj_inl_inr G n t 0 u 0 e).mpr (Sym2.mem_mk_left u w))
      (.cons ((subdivisionBipartiteBlowup_adj_inr_inl G n t 0 e 0 w).mpr (Sym2.mem_mk_right u w))
        (liftWalkSubdivisionBipartiteBlowup n t p))

private lemma walk_eq_of_no_adj {α : Type*} {H : SimpleGraph α} {u v : α}
    (hno : ∀ y, ¬ H.Adj u y) : H.Walk u v → u = v
  | .nil => rfl
  | .cons h _ => (hno _ h).elim

private lemma connected_subdivisionBipartiteBlowup_of_or {V : Type*} {G : SimpleGraph V}
    (hG : G.Connected) (n t : ℕ) (h : n = 0 ∨ Nontrivial V) :
    (subdivisionBipartiteBlowup G n t).Connected where
  nonempty := ⟨.inl (0, hG.nonempty.some)⟩
  preconnected := by
    have hcopy (i : Fin (n + 1)) (u : V) :
        (subdivisionBipartiteBlowup G n t).Reachable (.inl (i, u)) (.inl (0, u)) := by
      rcases h with rfl | _
      · rw [Fin.eq_zero i]
      · obtain ⟨x, hux⟩ := exists_ne u; obtain ⟨p⟩ := hG.preconnected u x
        cases p with
        | nil => exact (hux rfl).elim
        | @cons _ w _ huw _ =>
          let e : G.edgeSet := ⟨s(u, w), G.mem_edgeSet.mpr huw⟩
          exact (SimpleGraph.Adj.reachable
              ((subdivisionBipartiteBlowup_adj_inl_inr G n t i u 0 e).mpr (by simp [e]))).trans
            (SimpleGraph.Adj.reachable
              ((subdivisionBipartiteBlowup_adj_inr_inl G n t 0 e 0 u).mpr (by simp [e])))
    have hto : ∀ z, ∃ u : V, (subdivisionBipartiteBlowup G n t).Reachable z (.inl (0, u)) := by
      rintro (⟨i, u⟩ | ⟨j, ⟨e, he⟩⟩)
      · exact ⟨u, hcopy i u⟩
      · induction e using Sym2.ind with | _ a b => exact ⟨a, SimpleGraph.Adj.reachable (by simp)⟩
    intro x y; obtain ⟨u, hx⟩ := hto x; obtain ⟨v, hy⟩ := hto y
    exact (hx.trans
      (liftWalkSubdivisionBipartiteBlowup n t (hG.preconnected u v).some).reachable).trans hy.symm

/-- For `n = 0`, `subdivisionBipartiteBlowup G 0 t` preserves connectedness for all `G`. -/
theorem Connected.subdivisionBipartiteBlowup_zero {V : Type*} {G : SimpleGraph V}
    (hG : G.Connected) (t : ℕ) :
    (_root_.Papers.arxiv_2105_06819.subdivisionBipartiteBlowup G 0 t).Connected :=
  connected_subdivisionBipartiteBlowup_of_or hG 0 t (.inl rfl)

/-- For nontrivial connected `G` (`Nontrivial V`), `subdivisionBipartiteBlowup G n t` is
connected for all `n, t : ℕ`. -/
theorem Connected.subdivisionBipartiteBlowup {V : Type*} [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) (n t : ℕ) :
    (_root_.Papers.arxiv_2105_06819.subdivisionBipartiteBlowup G n t).Connected :=
  connected_subdivisionBipartiteBlowup_of_or hG n t (.inr inferInstance)

/-- Connectedness of `subdivisionBipartiteBlowup G n t` for connected `G` holds iff
`n = 0 ∨ Nontrivial V`. -/
theorem Connected.subdivisionBipartiteBlowup_iff {V : Type*} {G : SimpleGraph V}
    (hG : G.Connected) (n t : ℕ) :
    (_root_.Papers.arxiv_2105_06819.subdivisionBipartiteBlowup G n t).Connected ↔
      n = 0 ∨ Nontrivial V := by
  refine ⟨fun hconn ↦ ?_, connected_subdivisionBipartiteBlowup_of_or hG n t⟩
  by_contra hnot; push Not at hnot; rcases hnot with ⟨hn, _⟩; obtain ⟨v₀⟩ := hG.nonempty
  have hno : ∀ y, ¬ (_root_.Papers.arxiv_2105_06819.subdivisionBipartiteBlowup G n t).Adj
      (.inl (⟨0, Nat.succ_pos n⟩, v₀)) y := by
    rintro (⟨i, v⟩ | ⟨j, ⟨e, he⟩⟩)
    · simp
    · induction e using Sym2.ind with
      | _ a b => exact ((G.mem_edgeSet.mp he).ne (Subsingleton.elim a b)).elim
  have h01 : (0 : ℕ) = 1 := congrArg (fun x ↦ match x with | .inl p => p.1.1 | .inr _ => 0)
    (walk_eq_of_no_adj hno
      (hconn.preconnected (.inl (⟨0, Nat.succ_pos n⟩, v₀)) (.inl (⟨1, by omega⟩, v₀))).some)
  omega

/-- The adjacency matrix of `S(G)_t^n` is `bipartiteBlock (J_{(n+1)×(t+1)}(1) ⊗ₖ I(G))`. -/
theorem adjMatrix_subdivisionBipartiteBlowup {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (n t : ℕ) (R : Type*) [Semiring R] :
    (subdivisionBipartiteBlowup G n t).adjMatrix R =
      Matrix.bipartiteBlock
        (Matrix.constMatrix (Fin (n + 1)) (Fin (t + 1)) (1 : R) ⊗ₖ G.vertexEdgeIncMatrix R) := by
  ext (⟨i, v⟩ | ⟨j, e⟩) (⟨i', w⟩ | ⟨j', f⟩) <;>
    simp [SimpleGraph.adjMatrix_apply, SimpleGraph.vertexEdgeIncMatrix_apply]

private lemma randic_entry_subdivisionBipartiteBlowup (n t d : ℕ) :
    1 / Real.sqrt (((((t + 1) * d : ℕ) : ℝ)) * (((2 * (n + 1) : ℕ) : ℝ))) =
      (1 / Real.sqrt (((n + 1 : ℕ) * (t + 1 : ℕ) : ℕ) : ℝ)) *
        (1 / Real.sqrt (2 * (d : ℝ))) := by
  rw [show ((((t + 1) * d : ℕ) : ℝ)) * (((2 * (n + 1) : ℕ) : ℝ)) =
      (((n + 1 : ℕ) * (t + 1 : ℕ) : ℕ) : ℝ) * (2 * (d : ℝ)) by push_cast; ring,
    Real.sqrt_mul (Nat.cast_nonneg _)]; ring

/-- The Randić matrix of `S(G)_t^n` is
`bipartiteBlock (J_{(n+1)×(t+1)}(1 / √((n + 1) * (t + 1))) ⊗ₖ subdivisionRandicBlock G)`. -/
theorem randicMatrix_subdivisionBipartiteBlowup {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (n t : ℕ) :
    randicMatrix (subdivisionBipartiteBlowup G n t) =
      Matrix.bipartiteBlock (Matrix.constMatrix (Fin (n + 1)) (Fin (t + 1))
          (1 / Real.sqrt (((n + 1 : ℕ) * (t + 1 : ℕ) : ℕ) : ℝ)) ⊗ₖ subdivisionRandicBlock G) := by
  ext (⟨i, v⟩ | ⟨j, e⟩) (⟨i', w⟩ | ⟨j', f⟩) <;> simp only [randicMatrix_apply,
    subdivisionBipartiteBlowup_adj_inl_inl, subdivisionBipartiteBlowup_adj_inr_inr,
    subdivisionBipartiteBlowup_adj_inl_inr, subdivisionBipartiteBlowup_adj_inr_inl, ite_false,
    Matrix.bipartiteBlock_apply_inl_inl, Matrix.bipartiteBlock_apply_inr_inr,
    Matrix.bipartiteBlock_apply_inl_inr, Matrix.bipartiteBlock_apply_inr_inl,
    Matrix.kroneckerMap_apply, Matrix.constMatrix_apply, subdivisionRandicBlock_apply,
    degree_subdivisionBipartiteBlowup_inl, degree_subdivisionBipartiteBlowup_inr]
  · by_cases hv : v ∈ (f : Sym2 V)
    · simpa [hv] using randic_entry_subdivisionBipartiteBlowup n t (G.degree v)
    · simp [hv]
  · by_cases hw : w ∈ (e : Sym2 V)
    · simpa [hw, mul_comm] using randic_entry_subdivisionBipartiteBlowup n t (G.degree w)
    · simp [hw]

end Operation32

/-! ### 2. Adjacency Spectrum, Energy, and Integrality of `S(G)_t^n` (Thm 3.7, Cors 3.8–3.9) -/

section AdjacencySpectrumAndEnergy

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
private lemma sum_elim_bipartiteLift_ne_zero {α : Type*} (n t : ℕ) {c₁ c₂ : ℝ}
    (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) {x : V → ℝ} {y : α → ℝ} (hxy : Sum.elim x y ≠ 0) :
    (Sum.elim (fun p : Fin (n + 1) × V ↦ c₁ * x p.2)
      (fun q : Fin (t + 1) × α ↦ c₂ * y q.2)) ≠ 0 := by
  intro h0; apply hxy; ext (v | e)
  · exact (mul_eq_zero.mp (by simpa using congrFun h0 (.inl (0, v)))).resolve_left hc₁
  · exact (mul_eq_zero.mp (by simpa using congrFun h0 (.inr (0, e)))).resolve_left hc₂

omit [Fintype V] [DecidableEq V] in
private lemma bipartiteBlock_constMatrix_kronecker_mulVec {m k : Type*} [Fintype m] [Fintype k]
    (n t : ℕ) (c : ℝ) (B : Matrix m k ℝ) {x : m → ℝ} {y : k → ℝ} {lam : ℝ}
    (heig : Matrix.bipartiteBlock B *ᵥ Sum.elim x y = lam • Sum.elim x y) :
    Matrix.bipartiteBlock (Matrix.constMatrix (Fin (n + 1)) (Fin (t + 1)) c ⊗ₖ B) *ᵥ
        Sum.elim (fun p ↦ Real.sqrt (t + 1) * x p.2) (fun q ↦ Real.sqrt (n + 1) * y q.2) =
      (c * Real.sqrt (((t + 1 : ℕ) * (n + 1 : ℕ) : ℕ) : ℝ) * lam) •
        Sum.elim (fun p ↦ Real.sqrt (t + 1) * x p.2) (fun q ↦ Real.sqrt (n + 1) * y q.2) := by
  have ht : (0 : ℝ) ≤ t + 1 := by positivity
  have hn : (0 : ℝ) ≤ n + 1 := by positivity
  have hsum_v (v : m) : ∑ e : k, B v e * y e = lam * x v := by
    simpa [Matrix.bipartiteBlock_def, Matrix.fromBlocks_mulVec, Matrix.mulVec_zero, zero_add,
      Matrix.mulVec, dotProduct] using congrFun heig (.inl v)
  have hsum_e (e : k) : ∑ v : m, B v e * x v = lam * y e := by
    simpa [Matrix.bipartiteBlock_def, Matrix.fromBlocks_mulVec, Matrix.mulVec_zero, add_zero,
      Matrix.mulVec, dotProduct] using congrFun heig (.inr e)
  have hsqrt : Real.sqrt (((t + 1 : ℕ) * (n + 1 : ℕ) : ℕ) : ℝ) =
      Real.sqrt (t + 1) * Real.sqrt (n + 1) := by push_cast; exact Real.sqrt_mul ht (n + 1)
  ext (⟨i, v⟩ | ⟨j, e⟩) <;> rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type] <;>
    simp only [Fintype.sum_prod_type, Matrix.bipartiteBlock_apply_inl_inl,
      Matrix.bipartiteBlock_apply_inr_inr, Matrix.bipartiteBlock_apply_inl_inr,
      Matrix.bipartiteBlock_apply_inr_inl, Matrix.kroneckerMap_apply, Matrix.constMatrix_apply,
      zero_mul, Finset.sum_const_zero, zero_add, add_zero, Sum.elim_inl, Sum.elim_inr,
      Pi.smul_apply, smul_eq_mul]
  · rw [show ∑ e' : k, c * B v e' * (Real.sqrt (n + 1) * y e') =
        c * Real.sqrt (n + 1) * (lam * x v) by
      rw [← hsum_v v, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
      Nat.cast_one, hsqrt]; nth_rw 1 [← Real.mul_self_sqrt ht]; ring
  · rw [show ∑ v' : m, c * B v' e * (Real.sqrt (t + 1) * x v') =
        c * Real.sqrt (t + 1) * (lam * y e) by
      rw [← hsum_e e, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
      Nat.cast_one, hsqrt]; nth_rw 1 [← Real.mul_self_sqrt hn]; ring

/-- **Theorem 3.7 (eigenvector lift)**: if `(x, y)` is an eigenvector of `S(G)` with eigenvalue
`τ`, then `Z = (√(t + 1) x, …, √(n + 1) y, …)` is a nonzero eigenvector of `S(G)_t^n` with
eigenvalue `√((t + 1) * (n + 1)) * τ`. -/
theorem thm_3_7_eigenvector_subdivisionBipartiteBlowup (G : SimpleGraph V) [DecidableRel G.Adj]
    (n t : ℕ) {x : V → ℝ} {y : G.edgeSet → ℝ} {tau : ℝ} (hxy : Sum.elim x y ≠ 0)
    (heig : Sum.elim x y ∈ G.subdivisionGraph.eigenspace tau) :
    let Z : (Fin (n + 1) × V) ⊕ (Fin (t + 1) × G.edgeSet) → ℝ :=
      Sum.elim (fun p ↦ Real.sqrt (t + 1) * x p.2) (fun q ↦ Real.sqrt (n + 1) * y q.2)
    Z ≠ 0 ∧ Z ∈ (subdivisionBipartiteBlowup G n t).eigenspace
        (Real.sqrt (((t + 1 : ℕ) * (n + 1 : ℕ) : ℕ) : ℝ) * tau) := by
  refine ⟨sum_elim_bipartiteLift_ne_zero n t (Real.sqrt_pos.mpr (by positivity)).ne'
    (Real.sqrt_pos.mpr (by positivity)).ne' hxy, ?_⟩
  rw [SimpleGraph.mem_eigenspace_iff, G.adjMatrix_subdivisionGraph ℝ,
    ← Matrix.bipartiteBlock_def] at heig
  rw [SimpleGraph.mem_eigenspace_iff, adjMatrix_subdivisionBipartiteBlowup]
  simpa using bipartiteBlock_constMatrix_kronecker_mulVec n t 1 (G.vertexEdgeIncMatrix ℝ) heig

/-- **Theorem 3.7 (characteristic roots)**: roots of `((S(G)_t^n).adjMatrix ℝ).charpoly`. -/
theorem thm_3_7_roots_charpoly_subdivisionBipartiteBlowup (G : SimpleGraph V)
    [DecidableRel G.Adj] (n t : ℕ) :
    ((subdivisionBipartiteBlowup G n t).adjMatrix ℝ).charpoly.roots =
      Multiset.replicate ((n + 1) * Fintype.card V + (t + 1) * G.edgeFinset.card -
            2 * (G.vertexEdgeIncMatrix ℝ).rank) 0 +
        ((G.subdivisionGraph.adjMatrix ℝ).charpoly.roots.filter (· ≠ 0)).map
          (Real.sqrt (((t + 1 : ℕ) * (n + 1 : ℕ) : ℕ) : ℝ) * ·) := by
  rw [adjMatrix_subdivisionBipartiteBlowup,
    Matrix.roots_charpoly_bipartiteBlock_constMatrix_kronecker
      (α := Fin (n + 1)) (β := Fin (t + 1)) one_pos (G.vertexEdgeIncMatrix ℝ),
    Matrix.bipartiteBlock_def, G.adjMatrix_subdivisionGraph ℝ]
  simp [SimpleGraph.edgeFinset, Set.toFinset_card, Nat.mul_comm (n + 1) (t + 1)]

/-- **Theorem 3.7 (spectrum multiset)**: spectrum multiset of `S(G)_t^n`. -/
theorem thm_3_7_spectrumMultiset_subdivisionBipartiteBlowup (G : SimpleGraph V)
    [DecidableRel G.Adj] (n t : ℕ) :
    (subdivisionBipartiteBlowup G n t).spectrumMultiset =
      Multiset.replicate ((n + 1) * Fintype.card V + (t + 1) * G.edgeFinset.card -
            2 * (G.vertexEdgeIncMatrix ℝ).rank) 0 +
        (G.subdivisionGraph.spectrumMultiset.filter (· ≠ 0)).map
          (Real.sqrt (((t + 1 : ℕ) * (n + 1 : ℕ) : ℕ) : ℝ) * ·) := by
  simp only [SimpleGraph.spectrumMultiset_def]
  exact thm_3_7_roots_charpoly_subdivisionBipartiteBlowup G n t

private lemma charpoly_adjMatrix_eq_prod_spectrumMultiset {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] :
    (H.adjMatrix ℝ).charpoly =
      (H.spectrumMultiset.map fun r ↦ Polynomial.X - Polynomial.C r).prod := by
  rw [SimpleGraph.charpoly_adjMatrix_real_eq_prod,
    SimpleGraph.spectrumMultiset_eq_map_adjEigenvalues, Multiset.map_map,
    ← Finset.prod_eq_multiset_prod]; rfl

/-- Characteristic polynomial of `(subdivisionBipartiteBlowup G n t).adjMatrix ℝ`. -/
theorem charpoly_adjMatrix_subdivisionBipartiteBlowup_eq (G : SimpleGraph V)
    [DecidableRel G.Adj] (n t : ℕ) :
    ((subdivisionBipartiteBlowup G n t).adjMatrix ℝ).charpoly =
      Polynomial.X ^ ((n + 1) * Fintype.card V + (t + 1) * G.edgeFinset.card -
            2 * (G.vertexEdgeIncMatrix ℝ).rank) *
        ((G.subdivisionGraph.spectrumMultiset.filter (· ≠ 0)).map fun tau ↦ Polynomial.X -
            Polynomial.C (Real.sqrt (((t + 1 : ℕ) * (n + 1 : ℕ) : ℕ) : ℝ) * tau)).prod := by
  rw [charpoly_adjMatrix_eq_prod_spectrumMultiset,
    thm_3_7_spectrumMultiset_subdivisionBipartiteBlowup G n t, Multiset.map_add,
    Multiset.prod_add, Multiset.map_replicate, Multiset.prod_replicate, Multiset.map_map]; simp

/-- **Corollary 3.8**:
`(subdivisionBipartiteBlowup G n t).energy = √((t + 1) * (n + 1)) * G.subdivisionGraph.energy`. -/
theorem cor_3_8_energy_subdivisionBipartiteBlowup (G : SimpleGraph V) [DecidableRel G.Adj]
    (n t : ℕ) :
    (subdivisionBipartiteBlowup G n t).energy =
      Real.sqrt (((t + 1 : ℕ) * (n + 1 : ℕ) : ℕ) : ℝ) * G.subdivisionGraph.energy := by
  rw [SimpleGraph.energy_eq_charpolyEnergy, adjMatrix_subdivisionBipartiteBlowup,
    Matrix.charpolyEnergy_bipartiteBlock_constMatrix_kronecker
      (α := Fin (n + 1)) (β := Fin (t + 1)) zero_le_one (G.vertexEdgeIncMatrix ℝ),
    Matrix.bipartiteBlock_def, ← G.adjMatrix_subdivisionGraph ℝ,
    ← SimpleGraph.energy_eq_charpolyEnergy]; simp [Nat.mul_comm (n + 1) (t + 1)]

private lemma card_edgeFinset_completeGraph_fin_two :
    (SimpleGraph.completeGraph (Fin 2)).edgeFinset.card = 1 := by
  simpa [SimpleGraph.completeGraph_eq_top] using
    SimpleGraph.card_edgeFinset_top_eq_card_choose_two (V := Fin 2)

private lemma roots_charpoly_subdivisionGraph_completeGraph_fin_two :
    ((SimpleGraph.completeGraph (Fin 2)).subdivisionGraph.adjMatrix ℝ).charpoly.roots =
      ({(-Real.sqrt 2 : ℝ), 0, Real.sqrt 2} : Multiset ℝ) := by
  have hreg : (SimpleGraph.completeGraph (Fin 2)).IsRegularOfDegree 1 := by
    simpa using SimpleGraph.IsRegularOfDegree.top (V := Fin 2)
  have hid := hreg.X_pow_mul_charpoly_subdivisionGraph ℝ
  rw [show (SimpleGraph.completeGraph (Fin 2)).adjMatrix ℝ + ((1 : ℕ) : ℝ) • 1 =
      Matrix.of ![![1, 1], ![1, 1]] by ext i j; fin_cases i <;> fin_cases j <;> simp,
    show (Matrix.of ![![1, 1], ![1, 1]] : Matrix (Fin 2) (Fin 2) ℝ).charpoly =
      Polynomial.X ^ 2 - Polynomial.C 2 * Polynomial.X by
      rw [Matrix.charpoly, Matrix.det_fin_two]
      simp [Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_ne, map_ofNat]; ring,
    card_edgeFinset_completeGraph_fin_two, Fintype.card_fin] at hid
  have hcp : ((SimpleGraph.completeGraph (Fin 2)).subdivisionGraph.adjMatrix ℝ).charpoly =
      Polynomial.X * (Polynomial.X ^ 2 - 2) := by
    refine mul_left_cancel₀ (pow_ne_zero 2 (Polynomial.X_ne_zero (R := ℝ))) ?_
    rw [hid]; simp only [Polynomial.sub_comp, Polynomial.pow_comp, Polynomial.mul_comp,
      Polynomial.X_comp, Polynomial.C_comp]; rw [map_ofNat]; ring
  have hfac : (Polynomial.X : ℝ[X]) * (Polynomial.X ^ 2 - 2) =
      (({(-Real.sqrt 2 : ℝ), 0, Real.sqrt 2} : Multiset ℝ).map
        fun a ↦ Polynomial.X - Polynomial.C a).prod := by
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      Multiset.prod_cons, Multiset.prod_singleton, map_zero, map_neg, sub_zero]
    rw [← show (Polynomial.C (Real.sqrt 2) : ℝ[X]) ^ 2 = 2 by
      rw [← map_pow, Real.sq_sqrt (by norm_num), map_ofNat]]; ring
  rw [hcp, hfac, Polynomial.roots_multiset_prod_X_sub_C]

private lemma sqrt_six_mul_sqrt_two :
    Real.sqrt (((1 + 1 : ℕ) * (2 + 1 : ℕ) : ℕ) : ℝ) * Real.sqrt 2 = 2 * Real.sqrt 3 := by
  rw [← Real.sqrt_mul (Nat.cast_nonneg _), show (((1 + 1 : ℕ) * (2 + 1 : ℕ) : ℕ) : ℝ) * 2 =
    2 ^ 2 * 3 by norm_num, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]

/-- **Example 3.2 (spectrum)**: `S(K_2)_1^2` (`n = 2, t = 1`, 8 vertices) has adjacency spectrum
`{-2 * √3, 0^6, 2 * √3}`. -/
theorem example_3_2_spectrumMultiset_subdivisionBipartiteBlowup_K2 :
    (subdivisionBipartiteBlowup (SimpleGraph.completeGraph (Fin 2)) 2 1).spectrumMultiset =
      ({(-2 * Real.sqrt 3 : ℝ), 0, 0, 0, 0, 0, 0, 2 * Real.sqrt 3} : Multiset ℝ) := by
  have hrank : ((SimpleGraph.completeGraph (Fin 2)).vertexEdgeIncMatrix ℝ).rank = 1 := by
    simpa using
      (SimpleGraph.connected_top (V := Fin 2)).rank_vertexEdgeIncMatrix_real_of_isBipartite
        ⟨SimpleGraph.Coloring.mk id (fun h ↦ h)⟩
  rw [thm_3_7_spectrumMultiset_subdivisionBipartiteBlowup, Fintype.card_fin,
    card_edgeFinset_completeGraph_fin_two, hrank, SimpleGraph.spectrumMultiset_def,
    roots_charpoly_subdivisionGraph_completeGraph_fin_two,
    show (({(-Real.sqrt 2 : ℝ), 0, Real.sqrt 2} : Multiset ℝ).filter (· ≠ 0)) =
      ({(-Real.sqrt 2 : ℝ), Real.sqrt 2} : Multiset ℝ) by
      simp [Multiset.insert_eq_cons, (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, mul_neg,
    sqrt_six_mul_sqrt_two]
  ext x; simp only [Multiset.count_add, Multiset.count_replicate, Multiset.count_cons,
    Multiset.count_singleton]; grind

/-- **Example 3.2 (characteristic polynomial)**: `S(K_2)_1^2` has characteristic polynomial
`X ^ 6 * (X ^ 2 - 12)`. -/
theorem example_3_2_charpoly_subdivisionBipartiteBlowup_K2 :
    ((subdivisionBipartiteBlowup (SimpleGraph.completeGraph (Fin 2)) 2 1).adjMatrix ℝ).charpoly =
      Polynomial.X ^ 6 * (Polynomial.X ^ 2 - 12) := by
  rw [charpoly_adjMatrix_eq_prod_spectrumMultiset,
    example_3_2_spectrumMultiset_subdivisionBipartiteBlowup_K2]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.prod_cons, Multiset.prod_singleton, map_zero, sub_zero, neg_mul, map_neg]
  rw [← show (Polynomial.C (2 * Real.sqrt 3) : ℝ[X]) ^ 2 = 12 by
    rw [← map_pow, show (2 * Real.sqrt 3) ^ 2 = 12 by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num, map_ofNat]]; ring

/-- **Example 3.2 (energy)**: `ε(S(K_2)_1^2) = 4 * √3`. -/
theorem example_3_2_energy_subdivisionBipartiteBlowup_K2 :
    (subdivisionBipartiteBlowup (SimpleGraph.completeGraph (Fin 2)) 2 1).energy =
      4 * Real.sqrt 3 := by
  rw [cor_3_8_energy_subdivisionBipartiteBlowup,
    SimpleGraph.energy_subdivisionGraph_completeGraph_fin_two, mul_left_comm,
    sqrt_six_mul_sqrt_two]; ring

/-- **Example 3.2 (energy scaling form)**: `ε(S(K_2)_1^2) = √6 * ε(S(K_2))`. -/
theorem example_3_2_energy_subdivisionBipartiteBlowup_K2_eq_sqrt_six :
    (subdivisionBipartiteBlowup (SimpleGraph.completeGraph (Fin 2)) 2 1).energy =
      Real.sqrt 6 * (SimpleGraph.completeGraph (Fin 2)).subdivisionGraph.energy := by
  rw [cor_3_8_energy_subdivisionBipartiteBlowup]; norm_num

private lemma roots_charpoly_claw_subdivisionGraph :
    ((completeBipartiteGraph (Fin 1) (Fin 3)).subdivisionGraph.adjMatrix ℝ).charpoly.roots =
      ({(-2 : ℝ), -1, -1, 0, 1, 1, 2} : Multiset ℝ) := by
  have hfac : (Polynomial.X : ℝ[X]) * (Polynomial.X ^ 2 - 1) ^ 2 * (Polynomial.X ^ 2 - 4) =
      (({(-2 : ℝ), -1, -1, 0, 1, 1, 2} : Multiset ℝ).map
        fun a ↦ Polynomial.X - Polynomial.C a).prod := by
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      Multiset.prod_cons, Multiset.prod_singleton, map_zero, map_one, map_neg, map_ofNat]; ring
  rw [SimpleGraph.charpoly_subdivisionGraph_completeBipartiteGraph_one_three, hfac,
    Polynomial.roots_multiset_prod_X_sub_C]

/-- **Example 3.3 (spectrum)**: `S(K_{1,3})_1^1` (`n = 1, t = 1`, 14 vertices) has adjacency
spectrum `{-4, -2, -2, 0^8, 2, 2, 4}`. -/
theorem example_3_3_spectrumMultiset_subdivisionBipartiteBlowup_claw :
    (subdivisionBipartiteBlowup (completeBipartiteGraph (Fin 1) (Fin 3)) 1 1).spectrumMultiset =
      ({(-4 : ℝ), -2, -2, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 4} : Multiset ℝ) := by
  have hcard : (completeBipartiteGraph (Fin 1) (Fin 3)).edgeFinset.card = 3 := by
    rw [SimpleGraph.edgeFinset, ← ENat.natCast_inj]
    simpa [Set.encard_eq_coe_toFinset_card] using
      SimpleGraph.encard_edgeSet_completeBipartiteGraph (W₁ := Fin 1) (W₂ := Fin 3)
  have hto : ∀ x : Fin 1 ⊕ Fin 3, (completeBipartiteGraph (Fin 1) (Fin 3)).Reachable (.inl 0) x
    | .inl a => by rw [Fin.eq_zero a]
    | .inr j => SimpleGraph.Adj.reachable (by simp [completeBipartiteGraph])
  have hrank : ((completeBipartiteGraph (Fin 1) (Fin 3)).vertexEdgeIncMatrix ℝ).rank = 3 := by
    simpa using SimpleGraph.Connected.rank_vertexEdgeIncMatrix_real_of_isBipartite
      { preconnected := fun x y ↦ (hto x).symm.trans (hto y), nonempty := ⟨.inl 0⟩ }
      (SimpleGraph.IsBipartite.completeBipartiteGraph (Fin 1) (Fin 3))
  rw [thm_3_7_spectrumMultiset_subdivisionBipartiteBlowup, Fintype.card_sum, Fintype.card_fin,
    Fintype.card_fin, hcard, hrank, SimpleGraph.spectrumMultiset_def,
    roots_charpoly_claw_subdivisionGraph,
    show Real.sqrt (((1 + 1 : ℕ) * (1 + 1 : ℕ) : ℕ) : ℝ) = 2 by
      rw [show (((1 + 1 : ℕ) * (1 + 1 : ℕ) : ℕ) : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)],
    show (({(-2 : ℝ), -1, -1, 0, 1, 1, 2} : Multiset ℝ).filter (· ≠ 0)) =
      ({(-2 : ℝ), -1, -1, 1, 1, 2} : Multiset ℝ) by simp [Multiset.insert_eq_cons]]
  ext x; simp only [Multiset.count_add, Multiset.count_replicate, Multiset.insert_eq_cons,
    Multiset.map_cons, Multiset.map_singleton, Multiset.count_cons, Multiset.count_singleton]
  norm_num; grind

/-- **Example 3.3 (energy)**: `ε(S(K_{1,3})_1^1) = 2 * ε(S(K_{1,3}))`. -/
theorem example_3_3_energy_subdivisionBipartiteBlowup_claw :
    (subdivisionBipartiteBlowup (completeBipartiteGraph (Fin 1) (Fin 3)) 1 1).energy =
      2 * (completeBipartiteGraph (Fin 1) (Fin 3)).subdivisionGraph.energy := by
  rw [cor_3_8_energy_subdivisionBipartiteBlowup,
    show (((1 + 1 : ℕ) * (1 + 1 : ℕ) : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- **Corollary 3.9**: if `t = n` and `G.subdivisionGraph` is integral, then
`subdivisionBipartiteBlowup G n t` is integral. -/
theorem cor_3_9_isIntegral_subdivisionBipartiteBlowup {G : SimpleGraph V} [DecidableRel G.Adj]
    {n t : ℕ} (hnt : t = n) (hint : G.subdivisionGraph.IsIntegral) :
    (subdivisionBipartiteBlowup G n t).IsIntegral := by
  rw [hnt, SimpleGraph.isIntegral_iff] at *; intro r hr
  rw [thm_3_7_roots_charpoly_subdivisionBipartiteBlowup, Multiset.mem_add] at hr
  rcases hr with hr0 | hrmap
  · exact ⟨0, by simp [Multiset.eq_of_mem_replicate hr0]⟩
  · rcases Multiset.mem_map.mp hrmap with ⟨tau, htau, rfl⟩
    obtain ⟨z, hz⟩ := hint tau (Multiset.mem_filter.mp htau).1
    refine ⟨((n + 1 : ℕ) : ℤ) * z, ?_⟩
    rw [Nat.cast_mul, ← sq, Real.sqrt_sq (Nat.cast_nonneg _), hz]; push_cast; ring

/-- **Example 3.4**: for every `n : ℕ`, `S(K_{1,3})_n^n` is an integral graph. -/
theorem example_3_4_isIntegral_subdivisionBipartiteBlowup_claw (n : ℕ) :
    (subdivisionBipartiteBlowup (completeBipartiteGraph (Fin 1) (Fin 3)) n n).IsIntegral :=
  cor_3_9_isIntegral_subdivisionBipartiteBlowup rfl
    SimpleGraph.isIntegral_subdivisionGraph_completeBipartiteGraph_one_three

end AdjacencySpectrumAndEnergy

/-! ### 3. Randić Spectrum and Energy of `S(G)_t^n` (Theorem 3.10) -/

section RandicSpectrumAndEnergy

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
private lemma randic_blowup_scale (n t : ℕ) :
    1 / Real.sqrt (((n + 1 : ℕ) * (t + 1 : ℕ) : ℕ) : ℝ) *
      Real.sqrt ((Fintype.card (Fin (n + 1)) * Fintype.card (Fin (t + 1)) : ℕ) : ℝ) = 1 := by
  simp only [Fintype.card_fin]; exact one_div_mul_cancel (Real.sqrt_pos.mpr (by positivity)).ne'

/-- **Theorem 3.10 (Randić eigenvector lift)**: if `(x, y)` is a Randić eigenvector of `S(G)`
with eigenvalue `γ`, then `W = (√(t + 1) x, …, √(n + 1) y, …)` is a nonzero Randić eigenvector
of `S(G)_t^n` with the same eigenvalue `γ`. -/
theorem thm_3_10_randicEigenvector_subdivisionBipartiteBlowup (G : SimpleGraph V)
    [DecidableRel G.Adj] (n t : ℕ) {x : V → ℝ} {y : G.edgeSet → ℝ} {gamma : ℝ}
    (hxy : Sum.elim x y ≠ 0)
    (heig : randicMatrix G.subdivisionGraph *ᵥ Sum.elim x y = gamma • Sum.elim x y) :
    let W : (Fin (n + 1) × V) ⊕ (Fin (t + 1) × G.edgeSet) → ℝ :=
      Sum.elim (fun p ↦ Real.sqrt (t + 1) * x p.2) (fun q ↦ Real.sqrt (n + 1) * y q.2)
    W ≠ 0 ∧ randicMatrix (subdivisionBipartiteBlowup G n t) *ᵥ W = gamma • W := by
  refine ⟨sum_elim_bipartiteLift_ne_zero n t (Real.sqrt_pos.mpr (by positivity)).ne'
    (Real.sqrt_pos.mpr (by positivity)).ne' hxy, ?_⟩
  rw [randicMatrix_subdivisionBipartiteBlowup]; rw [randicMatrix_subdivisionGraph] at heig
  have h := bipartiteBlock_constMatrix_kronecker_mulVec n t
    (1 / Real.sqrt (((n + 1 : ℕ) * (t + 1 : ℕ) : ℕ) : ℝ)) (subdivisionRandicBlock G) heig
  rwa [show (1 / Real.sqrt (((n + 1 : ℕ) * (t + 1 : ℕ) : ℕ) : ℝ)) *
      Real.sqrt (((t + 1 : ℕ) * (n + 1 : ℕ) : ℕ) : ℝ) * gamma = gamma by
    rw [Nat.mul_comm (t + 1) (n + 1),
      one_div_mul_cancel (Real.sqrt_pos.mpr (by positivity)).ne', one_mul]] at h

/-- **Theorem 3.10 (Randić spectrum multiset)**: `randicSpectrumMultiset (S(G)_t^n)`. -/
theorem thm_3_10_randicSpectrumMultiset_subdivisionBipartiteBlowup (G : SimpleGraph V)
    [DecidableRel G.Adj] (n t : ℕ) :
    randicSpectrumMultiset (subdivisionBipartiteBlowup G n t) =
      Multiset.replicate ((n + 1) * Fintype.card V + (t + 1) * G.edgeFinset.card -
            2 * (G.vertexEdgeIncMatrix ℝ).rank) 0 +
        (randicSpectrumMultiset G.subdivisionGraph).filter (· ≠ 0) := by
  rw [randicSpectrumMultiset_def, randicSpectrumMultiset_def,
    randicMatrix_subdivisionBipartiteBlowup,
    Matrix.roots_charpoly_bipartiteBlock_constMatrix_kronecker
      (α := Fin (n + 1)) (β := Fin (t + 1)) (by positivity) (subdivisionRandicBlock G),
    randic_blowup_scale, rank_subdivisionRandicBlock, randicMatrix_subdivisionGraph]
  simp [SimpleGraph.edgeFinset, Set.toFinset_card]

/-- Characteristic polynomial of `randicMatrix (subdivisionBipartiteBlowup G n t)`. -/
theorem charpoly_randicMatrix_subdivisionBipartiteBlowup_eq (G : SimpleGraph V)
    [DecidableRel G.Adj] (n t : ℕ) :
    (randicMatrix (subdivisionBipartiteBlowup G n t)).charpoly =
      Polynomial.X ^ ((n + 1) * Fintype.card V + (t + 1) * G.edgeFinset.card -
            2 * (G.vertexEdgeIncMatrix ℝ).rank) *
        (((randicSpectrumMultiset G.subdivisionGraph).filter (· ≠ 0)).map
          fun r ↦ Polynomial.X - Polynomial.C r).prod := by
  rw [charpoly_randicMatrix_eq_prod,
    thm_3_10_randicSpectrumMultiset_subdivisionBipartiteBlowup G n t,
    Multiset.map_add, Multiset.prod_add, Multiset.map_replicate, Multiset.prod_replicate]; simp

/-- **Theorem 3.10 (Randić energy)**: for all `n, t : ℕ`,
`randicEnergy (subdivisionBipartiteBlowup G n t) = randicEnergy G.subdivisionGraph`. -/
theorem thm_3_10_randicEnergy_subdivisionBipartiteBlowup (G : SimpleGraph V)
    [DecidableRel G.Adj] (n t : ℕ) :
    randicEnergy (subdivisionBipartiteBlowup G n t) = randicEnergy G.subdivisionGraph := by
  rw [randicEnergy_eq_charpolyEnergy, randicMatrix_subdivisionBipartiteBlowup,
    Matrix.charpolyEnergy_bipartiteBlock_constMatrix_kronecker
      (α := Fin (n + 1)) (β := Fin (t + 1)) (by positivity) (subdivisionRandicBlock G),
    randic_blowup_scale, one_mul, ← randicMatrix_subdivisionGraph,
    ← randicEnergy_eq_charpolyEnergy]

end RandicSpectrumAndEnergy

end Papers.arxiv_2105_06819

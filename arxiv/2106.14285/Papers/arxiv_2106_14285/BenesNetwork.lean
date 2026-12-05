module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Prabhu, V. Manimozhi, M. Arulperumjothi,
   Sandi Klavžar, "Twin Vertices in Fault-Tolerant Metric Sets and Fault-Tolerant Metric
   Dimension of Multistage Interconnection Networks", arXiv:2106.14285,
   https://arxiv.org/abs/2106.14285. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.FaultTolerantMetric

/-!
# Fault-Tolerant Metric Dimension of Benes Networks

This module formalizes the $r$-dimensional Benes network $B(r)$ and determines its exact
fault-tolerant metric dimension $\beta'(B(r)) = 3 \cdot 2^r$ for all $r \ge 3$ in Lean with
standard axioms, following Prabhu, Manimozhi, Arulperumjothi, and Klavžar (`arXiv:2106.14285`).

## Main declarations

* `Papers.arxiv_2106_14285.benesBit`: the level-dependent bit index flipped along non-horizontal
  edges of $B(r)$, with reflection symmetry `benesBit_symm`.
* `Papers.arxiv_2106_14285.benesGraph`: the $r$-dimensional Benes network on
  `(Fin r → Bool) × Fin (2 * r + 1)`, with `@[simp]` adjacency characterization
  `benesGraph_adj`, vertex count `card_benesVertex`, connectedness `connected_benesGraph`, and
  vertical reflection automorphism `benesReflectIso`.
* `Papers.arxiv_2106_14285.benesBoundary`: the boundary set consisting of level-`0`, level-`r`,
  and level-`2 * r` vertices, with false-twin characterizations `isFalseTwin_benesGraph_zero`,
  `isFalseTwin_benesGraph_mid`, and `isFalseTwin_benesGraph_last`, inclusion
  `benesBoundary_subset_twinVertices`, and cardinality `ncard_benesBoundary`.
* Shortest-path distance bounds and exact formulas:
  `level_diff_le_dist_benesGraph`, `dist_zero_self_benesGraph`, `dist_last_self_benesGraph`,
  `eq_of_dist_zero_le_benesGraph`, `dist_zero_eq_of_eq_benesGraph`,
  `eq_of_dist_mid_le_benesGraph`, and `dist_mid_eq_of_eq_benesGraph`.
* `Papers.arxiv_2106_14285.isFaultTolerantMetricGenerator_benesBoundary`,
  `Papers.arxiv_2106_14285.benesGraph_faultTolerantMetricDim`, and the concrete non-vacuity
  witness `Papers.arxiv_2106_14285.benesGraph_three_witness`.

## Source correspondence

* Source `BBN-revised.tex` (``):
  * Definition of $B(r)$ and vertical reflection symmetry: `benesBit`, `benesBit_symm`,
    `benesGraph`, `benesGraph_adj`, `card_benesVertex`, `connected_benesGraph`, `benesReflectIso`.
  * Twin-vertex lower bound (`` and ``, first paragraph):
    `benesBoundary`, `isFalseTwin_benesGraph_zero`, `isFalseTwin_benesGraph_mid`,
    `isFalseTwin_benesGraph_last`, `benesBoundary_subset_twinVertices`, `ncard_benesBoundary`.
  * Shortest-path distance invariants and boundary resolving upper bound (``, second
    paragraph): `level_diff_le_dist_benesGraph`, `dist_zero_self_benesGraph`,
    `dist_last_self_benesGraph`, `eq_of_dist_zero_le_benesGraph`, `dist_zero_eq_of_eq_benesGraph`,
    `eq_of_dist_mid_le_benesGraph`, `dist_mid_eq_of_eq_benesGraph`,
    `isFaultTolerantMetricGenerator_benesBoundary`, `benesGraph_faultTolerantMetricDim`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2106_14285

/-! ### 1. Definition and Connectedness of Benes Networks -/

section BenesGraph

/-- Bit index flipped along non-horizontal edges between level `j` and level `j + 1` in the
`r`-dimensional Benes network `B(r)`. -/
def benesBit (r j : ℕ) : ℕ :=
  if j < r then j else 2 * r - 1 - j

/-- Definitional expansion of `benesBit`. -/
theorem benesBit_def (r j : ℕ) :
    benesBit r j = if j < r then j else 2 * r - 1 - j :=
  rfl

/-- Below the middle level `r`, `benesBit r j` equals `j`. -/
@[simp] theorem benesBit_of_lt {r j : ℕ} (h : j < r) :
    benesBit r j = j := by
  simp [benesBit, h]

/-- At or above the middle level `r`, `benesBit r j` equals `2 * r - 1 - j`. -/
@[simp] theorem benesBit_of_ge {r j : ℕ} (h : r ≤ j) :
    benesBit r j = 2 * r - 1 - j := by
  simp [benesBit, Nat.not_lt.mpr h]

/-- For every level `j < 2 * r`, `benesBit r j` is strictly less than `r`. -/
theorem benesBit_lt {r j : ℕ} (hj : j < 2 * r) :
    benesBit r j < r := by
  simp only [benesBit]
  split_ifs <;> omega

/-- Reflection symmetry of `benesBit`: for all `j < 2 * r`,
`benesBit r (2 * r - 1 - j) = benesBit r j`. -/
theorem benesBit_symm {r j : ℕ} (hj : j < 2 * r) :
    benesBit r (2 * r - 1 - j) = benesBit r j := by
  simp only [benesBit]
  split_ifs <;> omega

/-- The `r`-dimensional Benes network `B(r)` on vertex set `(Fin r → Bool) × Fin (2 * r + 1)`.
Two vertices `u` and `v` are adjacent iff their levels differ by `1` and their binary labels
either agree or differ solely at the bit indexed by `benesBit r m`, where `m` is the smaller
level. -/
def benesGraph (r : ℕ) : SimpleGraph ((Fin r → Bool) × Fin (2 * r + 1)) where
  Adj u v :=
    (v.2.val = u.2.val + 1 ∧
      (u.1 = v.1 ∨
        ∃ k : Fin r,
          k.val = benesBit r u.2.val ∧ v.1 = Function.update u.1 k (!u.1 k))) ∨
    (u.2.val = v.2.val + 1 ∧
      (v.1 = u.1 ∨
        ∃ k : Fin r,
          k.val = benesBit r v.2.val ∧ u.1 = Function.update v.1 k (!v.1 k)))
  symm := ⟨@fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun u h ↦ by rcases h with ⟨h1, -⟩ | ⟨h1, -⟩ <;> omega⟩

/-- Definitional expansion of `benesGraph`. -/
theorem benesGraph_def (r : ℕ) :
    benesGraph r =
      { Adj := fun u v ↦
          (v.2.val = u.2.val + 1 ∧
            (u.1 = v.1 ∨
              ∃ k : Fin r,
                k.val = benesBit r u.2.val ∧ v.1 = Function.update u.1 k (!u.1 k))) ∨
          (u.2.val = v.2.val + 1 ∧
            (v.1 = u.1 ∨
              ∃ k : Fin r,
                k.val = benesBit r v.2.val ∧ u.1 = Function.update v.1 k (!v.1 k)))
        symm := ⟨@fun _ _ h ↦ h.symm⟩
        loopless := ⟨fun u h ↦ by rcases h with ⟨h1, -⟩ | ⟨h1, -⟩ <;> omega⟩ } :=
  rfl

/-- Adjacency characterization in `benesGraph r`. -/
@[simp] theorem benesGraph_adj (r : ℕ) (u v : (Fin r → Bool) × Fin (2 * r + 1)) :
    (benesGraph r).Adj u v ↔
      (v.2.val = u.2.val + 1 ∧
        (u.1 = v.1 ∨
          ∃ k : Fin r,
            k.val = benesBit r u.2.val ∧ v.1 = Function.update u.1 k (!u.1 k))) ∨
      (u.2.val = v.2.val + 1 ∧
        (v.1 = u.1 ∨
          ∃ k : Fin r,
            k.val = benesBit r v.2.val ∧ u.1 = Function.update v.1 k (!v.1 k))) :=
  Iff.rfl

/-- The number of vertices of `benesGraph r` is `2 ^ r * (2 * r + 1)`. -/
theorem card_benesVertex (r : ℕ) :
    Fintype.card ((Fin r → Bool) × Fin (2 * r + 1)) = 2 ^ r * (2 * r + 1) := by
  simp

private def verticalWalkZero {r : ℕ} (s : Fin r → Bool) :
    ∀ (m : ℕ) (hm : m < 2 * r + 1),
      (benesGraph r).Walk (s, 0) (s, ⟨m, hm⟩)
  | 0, hm =>
    SimpleGraph.Walk.copy
      (.nil : (benesGraph r).Walk (s, 0) (s, 0))
      rfl (Prod.ext rfl (Fin.ext rfl))
  | m + 1, hm =>
    (verticalWalkZero s m (Nat.lt_of_succ_lt hm)).concat
      (by rw [benesGraph_adj]; exact Or.inl ⟨rfl, Or.inl rfl⟩)

private lemma length_verticalWalkZero {r : ℕ} (s : Fin r → Bool) (m : ℕ) (hm : m < 2 * r + 1) :
    (verticalWalkZero s m hm).length = m := by
  induction m with
  | zero => simp only [verticalWalkZero, SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_nil]
  | succ m ih => simp only [verticalWalkZero, SimpleGraph.Walk.length_concat, ih]

private def prefixUpdate {r : ℕ} (x s : Fin r → Bool) (m : ℕ) : Fin r → Bool :=
  fun k ↦ if k.val < m then s k else x k

private lemma adj_prefixUpdate {r : ℕ} (x s : Fin r → Bool) {m : ℕ} (hm : m < r) :
    (benesGraph r).Adj
      (prefixUpdate x s m, ⟨m, by omega⟩)
      (prefixUpdate x s (m + 1), ⟨m + 1, by omega⟩) := by
  rw [benesGraph_adj]
  refine Or.inl ⟨rfl, ?_⟩
  let k₀ : Fin r := ⟨m, hm⟩
  by_cases h : s k₀ = x k₀
  · left; ext k; simp only [prefixUpdate]
    by_cases hk : k = k₀
    · subst hk; simp [k₀, h]
    · have hne : k.val ≠ m := fun heq ↦ hk (Fin.ext heq)
      simp [show k.val < m + 1 ↔ k.val < m by omega]
  · right; refine ⟨k₀, ?_, ?_⟩
    · simp [k₀, benesBit_of_lt hm]
    · ext k; simp only [prefixUpdate, Function.update_apply]
      by_cases hk : k = k₀
      · subst hk
        simp only [k₀, Nat.lt_succ_self, ↓reduceIte]
        cases hs : s k₀ <;> cases hx : x k₀ <;> simp_all
      · have hne : k.val ≠ m := fun heq ↦ hk (Fin.ext heq)
        simp [hk, show k.val < m + 1 ↔ k.val < m by omega]

private def prefixWalk {r : ℕ} (x s : Fin r → Bool) :
    ∀ (m : ℕ) (hm : m < 2 * r + 1), m ≤ r →
      (benesGraph r).Walk (x, 0) (prefixUpdate x s m, ⟨m, hm⟩)
  | 0, hm, _ =>
    SimpleGraph.Walk.copy
      (.nil : (benesGraph r).Walk (x, 0) (x, 0))
      rfl (Prod.ext (funext fun k ↦ by simp [prefixUpdate]) (Fin.ext rfl))
  | m + 1, hm, hmr =>
    (prefixWalk x s m (Nat.lt_of_succ_lt hm) (Nat.le_of_succ_le hmr)).concat
      (adj_prefixUpdate x s (Nat.lt_of_succ_le hmr))

private lemma length_prefixWalk {r : ℕ} (x s : Fin r → Bool) (m : ℕ)
    (hm : m < 2 * r + 1) (hmr : m ≤ r) :
    (prefixWalk x s m hm hmr).length = m := by
  induction m with
  | zero => simp only [prefixWalk, SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_nil]
  | succ m ih => simp only [prefixWalk, SimpleGraph.Walk.length_concat, ih]

private lemma preconnected_benesGraph (r : ℕ) : (benesGraph r).Preconnected := by
  rintro ⟨s, i⟩ ⟨t, j⟩
  have h1 : (benesGraph r).Reachable (s, 0) (s, i) :=
    ⟨(verticalWalkZero s i.val i.isLt).copy rfl (Prod.ext rfl (Fin.ext rfl))⟩
  have h2 : (benesGraph r).Reachable (s, 0) (t, ⟨r, by omega⟩) :=
    ⟨(prefixWalk s t r (by omega) le_rfl).copy rfl
      (Prod.ext (funext fun k ↦ by simp [prefixUpdate, k.isLt]) (Fin.ext rfl))⟩
  have h3 : (benesGraph r).Reachable (t, 0) (t, ⟨r, by omega⟩) :=
    ⟨verticalWalkZero t r (by omega)⟩
  have h4 : (benesGraph r).Reachable (t, 0) (t, j) :=
    ⟨(verticalWalkZero t j.val j.isLt).copy rfl (Prod.ext rfl (Fin.ext rfl))⟩
  exact h1.symm.trans (h2.trans (h3.symm.trans h4))

/-- For `1 ≤ r`, the Benes network `benesGraph r` is connected. -/
theorem connected_benesGraph {r : ℕ} (hr : 1 ≤ r) : (benesGraph r).Connected :=
  { preconnected := preconnected_benesGraph r
    nonempty := ⟨(fun _ ↦ false,
      ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_trans hr (by omega))⟩)⟩ }

end BenesGraph

/-! ### 2. Vertical Reflection Symmetry -/

section ReflectionSymmetry

private lemma eq_update_not_iff {r : ℕ} (s t : Fin r → Bool) (k : Fin r) :
    s = Function.update t k (!t k) ↔ t = Function.update s k (!s k) := by
  constructor <;> rintro rfl <;> simp

private lemma adj_benesReflect {r : ℕ} {u v : (Fin r → Bool) × Fin (2 * r + 1)}
    (h : (benesGraph r).Adj u v) :
    (benesGraph r).Adj
      (u.1, ⟨2 * r - u.2.val, by omega⟩)
      (v.1, ⟨2 * r - v.2.val, by omega⟩) := by
  rw [benesGraph_adj] at h ⊢
  rcases h with ⟨hlev, hbit⟩ | ⟨hlev, hbit⟩
  · have hu_lt : u.2.val < 2 * r := by have := v.2.isLt; omega
    refine Or.inr ⟨by dsimp; omega, ?_⟩
    rcases hbit with hEq | ⟨k, hk, hUpd⟩
    · exact Or.inl hEq.symm
    · refine Or.inr ⟨k, ?_, (eq_update_not_iff v.1 u.1 k).mp hUpd⟩
      dsimp
      rw [show 2 * r - v.2.val = 2 * r - 1 - u.2.val by omega, benesBit_symm hu_lt, hk]
  · have hv_lt : v.2.val < 2 * r := by have := u.2.isLt; omega
    refine Or.inl ⟨by dsimp; omega, ?_⟩
    rcases hbit with hEq | ⟨k, hk, hUpd⟩
    · exact Or.inl hEq.symm
    · refine Or.inr ⟨k, ?_, (eq_update_not_iff u.1 v.1 k).mp hUpd⟩
      dsimp
      rw [show 2 * r - u.2.val = 2 * r - 1 - v.2.val by omega, benesBit_symm hv_lt, hk]

/-- Vertical reflection automorphism of `benesGraph r`, mapping `(s, j)` to
`(s, ⟨2 * r - j.val, _⟩)`. -/
def benesReflectIso (r : ℕ) : benesGraph r ≃g benesGraph r where
  toFun u := (u.1, ⟨2 * r - u.2.val, by omega⟩)
  invFun u := (u.1, ⟨2 * r - u.2.val, by omega⟩)
  left_inv u := Prod.ext rfl (Fin.ext (by dsimp; omega))
  right_inv u := Prod.ext rfl (Fin.ext (by dsimp; omega))
  map_rel_iff' {u v} := by
    change (benesGraph r).Adj
      (u.1, ⟨2 * r - u.2.val, by omega⟩)
      (v.1, ⟨2 * r - v.2.val, by omega⟩) ↔ (benesGraph r).Adj u v
    refine ⟨fun h ↦ ?_, adj_benesReflect⟩
    have h' := adj_benesReflect h
    have hu : (u.1, (⟨2 * r - (2 * r - u.2.val), by omega⟩ : Fin (2 * r + 1))) = u :=
      Prod.ext rfl (Fin.ext (by dsimp; omega))
    have hv : (v.1, (⟨2 * r - (2 * r - v.2.val), by omega⟩ : Fin (2 * r + 1))) = v :=
      Prod.ext rfl (Fin.ext (by dsimp; omega))
    rwa [hu, hv] at h'

/-- Evaluation of `benesReflectIso` on a vertex. -/
@[simp] theorem benesReflectIso_apply (r : ℕ) (u : (Fin r → Bool) × Fin (2 * r + 1)) :
    benesReflectIso r u = (u.1, ⟨2 * r - u.2.val, by omega⟩) :=
  rfl

/-- `benesReflectIso r` is self-inverse. -/
@[simp] theorem benesReflectIso_symm (r : ℕ) :
    (benesReflectIso r).symm = benesReflectIso r :=
  rfl

end ReflectionSymmetry

/-! ### 3. Twin Vertices and the Boundary Set -/

section TwinsAndBoundary

/-- The boundary set of `benesGraph r`, consisting of all level-`0`, level-`r`, and
level-`2 * r` vertices. -/
def benesBoundary (r : ℕ) : Set ((Fin r → Bool) × Fin (2 * r + 1)) :=
  {u | u.2.val = 0 ∨ u.2.val = r ∨ u.2.val = 2 * r}

/-- Definitional expansion of `benesBoundary`. -/
theorem benesBoundary_def (r : ℕ) :
    benesBoundary r = {u | u.2.val = 0 ∨ u.2.val = r ∨ u.2.val = 2 * r} :=
  rfl

/-- Membership characterization for `benesBoundary`. -/
@[simp, grind =] theorem mem_benesBoundary (r : ℕ) (u : (Fin r → Bool) × Fin (2 * r + 1)) :
    u ∈ benesBoundary r ↔ u.2.val = 0 ∨ u.2.val = r ∨ u.2.val = 2 * r :=
  Iff.rfl

/-- `benesReflectIso r` preserves membership in `benesBoundary r`. -/
theorem benesReflectIso_mem_benesBoundary (r : ℕ)
    (u : (Fin r → Bool) × Fin (2 * r + 1)) :
    benesReflectIso r u ∈ benesBoundary r ↔ u ∈ benesBoundary r := by
  simp only [mem_benesBoundary, benesReflectIso_apply]
  have hu : u.2.val ≤ 2 * r := Nat.le_of_lt_succ u.2.isLt
  omega

/-- At level `0`, `(s, 0)` and `(Function.update s ⟨0, hr⟩ (!s ⟨0, hr⟩), 0)` are false twins
in `benesGraph r` whenever `1 ≤ r`. -/
theorem isFalseTwin_benesGraph_zero {r : ℕ} (hr : 1 ≤ r) (s : Fin r → Bool) :
    (benesGraph r).IsFalseTwin (s, 0)
      (Function.update s ⟨0, hr⟩ (!s ⟨0, hr⟩), 0) := by
  let k₀ : Fin r := ⟨0, hr⟩
  set s' : Fin r → Bool := Function.update s k₀ (!s k₀) with hs'
  refine ⟨fun h ↦ ?_, Set.ext fun ⟨t, j⟩ ↦ ?_⟩
  · have h0 : s k₀ = s' k₀ := congrArg (fun u ↦ u.1 k₀) h
    rw [hs', Function.update_self] at h0
    cases hb : s k₀ <;> rw [hb] at h0 <;> exact Bool.noConfusion h0
  · simp only [SimpleGraph.mem_neighborSet, benesGraph_adj, Fin.val_zero, zero_add]
    have hfalse : ¬ (0 = j.val + 1) := by omega
    have hb0 : benesBit r 0 = 0 := benesBit_of_lt hr
    have hex1 : (∃ k : Fin r, k.val = benesBit r 0 ∧ t = Function.update s k (!s k)) ↔
        t = s' :=
      ⟨fun ⟨k, hk, ht⟩ ↦ by rwa [show k = k₀ from Fin.ext (hk.trans hb0), ← hs'] at ht,
        fun ht ↦ ⟨k₀, hb0.symm, ht.trans hs'⟩⟩
    have hex2 : (∃ k : Fin r, k.val = benesBit r 0 ∧ t = Function.update s' k (!s' k)) ↔
        t = s := by
      refine ⟨fun ⟨k, hk, ht⟩ ↦ ?_, fun ht ↦ ?_⟩
      · rw [show k = k₀ from Fin.ext (hk.trans hb0)] at ht
        simp only [hs', Function.update_self, Bool.not_not, Function.update_idem,
          Function.update_eq_self] at ht
        exact ht
      · refine ⟨k₀, hb0.symm, ?_⟩
        rw [ht, hs']
        simp
    simp only [hfalse, false_and, or_false, hex1, hex2]
    tauto

/-- At level `r`, `(s, ⟨r, _⟩)` and
`(Function.update s ⟨r - 1, _⟩ (!s ⟨r - 1, _⟩), ⟨r, _⟩)` are false twins in
`benesGraph r` whenever `1 ≤ r`. -/
theorem isFalseTwin_benesGraph_mid {r : ℕ} (hr : 1 ≤ r) (s : Fin r → Bool) :
    (benesGraph r).IsFalseTwin (s, ⟨r, by omega⟩)
      (Function.update s ⟨r - 1, Nat.sub_lt hr Nat.zero_lt_one⟩
        (!s ⟨r - 1, Nat.sub_lt hr Nat.zero_lt_one⟩), ⟨r, by omega⟩) := by
  let k₁ : Fin r := ⟨r - 1, Nat.sub_lt hr Nat.zero_lt_one⟩
  set s' : Fin r → Bool := Function.update s k₁ (!s k₁) with hs'
  refine ⟨fun h ↦ ?_, Set.ext fun ⟨t, j⟩ ↦ ?_⟩
  · have h1 : s k₁ = s' k₁ := congrArg (fun u ↦ u.1 k₁) h
    rw [hs', Function.update_self] at h1
    cases hb : s k₁ <;> rw [hb] at h1 <;> exact Bool.noConfusion h1
  · simp only [SimpleGraph.mem_neighborSet, benesGraph_adj]
    have hbr : benesBit r r = r - 1 := by
      rw [benesBit_of_ge le_rfl]
      omega
    have hex1_up :
        (∃ k : Fin r, k.val = benesBit r r ∧ t = Function.update s k (!s k)) ↔ t = s' :=
      ⟨fun ⟨k, hk, ht⟩ ↦ by rwa [show k = k₁ from Fin.ext (hk.trans hbr), ← hs'] at ht,
        fun ht ↦ ⟨k₁, hbr.symm, ht.trans hs'⟩⟩
    have hex2_up :
        (∃ k : Fin r, k.val = benesBit r r ∧ t = Function.update s' k (!s' k)) ↔ t = s := by
      refine ⟨fun ⟨k, hk, ht⟩ ↦ ?_, fun ht ↦ ?_⟩
      · rw [show k = k₁ from Fin.ext (hk.trans hbr)] at ht
        simp only [hs', Function.update_self, Bool.not_not, Function.update_idem,
          Function.update_eq_self] at ht
        exact ht
      · refine ⟨k₁, hbr.symm, ?_⟩
        rw [ht, hs']
        simp
    have heq : s = t ↔ t = s := eq_comm
    have heq' : s' = t ↔ t = s' := eq_comm
    rw [hex1_up, hex2_up]
    by_cases hj : r = j.val + 1
    · have hjk : j.val = r - 1 := Nat.eq_sub_of_add_eq hj.symm
      have hj_lt : j.val < r := Nat.lt_of_lt_of_eq (Nat.lt_succ_self j.val) hj.symm
      have hbj : benesBit r j.val = r - 1 := (benesBit_of_lt hj_lt).trans hjk
      have hex1_dn :
          (∃ k : Fin r, k.val = benesBit r j.val ∧ s = Function.update t k (!t k)) ↔ t = s' := by
        refine ⟨fun ⟨k, hk, hst⟩ ↦ ?_,
          fun ht ↦ ⟨k₁, hbj.symm, (eq_update_not_iff s t k₁).mpr (ht.trans hs')⟩⟩
        rw [show k = k₁ from Fin.ext (hk.trans hbj)] at hst
        exact ((eq_update_not_iff s t k₁).mp hst).trans hs'.symm
      have hex2_dn :
          (∃ k : Fin r, k.val = benesBit r j.val ∧ s' = Function.update t k (!t k)) ↔ t = s := by
        refine ⟨fun ⟨k, hk, hst⟩ ↦ ?_, fun ht ↦ ?_⟩
        · rw [show k = k₁ from Fin.ext (hk.trans hbj), eq_update_not_iff] at hst
          simp only [hs', Function.update_self, Bool.not_not, Function.update_idem,
            Function.update_eq_self] at hst
          exact hst
        · refine ⟨k₁, hbj.symm, ?_⟩
          rw [ht, hs']
      rw [hex1_dn, hex2_dn]
      simp only [hj, true_and]
      rw [heq, heq']
      tauto
    · simp only [hj, false_and, or_false]
      rw [heq, heq']
      tauto

/-- At level `2 * r`, `(s, Fin.last (2 * r))` and
`(Function.update s ⟨0, hr⟩ (!s ⟨0, hr⟩), Fin.last (2 * r))` are false twins in
`benesGraph r` whenever `1 ≤ r`. -/
theorem isFalseTwin_benesGraph_last {r : ℕ} (hr : 1 ≤ r) (s : Fin r → Bool) :
    (benesGraph r).IsFalseTwin (s, Fin.last (2 * r))
      (Function.update s ⟨0, hr⟩ (!s ⟨0, hr⟩), Fin.last (2 * r)) := by
  let s' : Fin r → Bool := Function.update s ⟨0, hr⟩ (!s ⟨0, hr⟩)
  have h0 : benesReflectIso r (s, 0) = (s, Fin.last (2 * r)) :=
    Prod.ext rfl (Fin.ext (by simp))
  have h1 : benesReflectIso r (s', 0) = (s', Fin.last (2 * r)) :=
    Prod.ext rfl (Fin.ext (by simp))
  rw [← h0, ← h1, (benesReflectIso r).isFalseTwin_iff]
  exact isFalseTwin_benesGraph_zero hr s

/-- Every vertex in `benesBoundary r` is a twin vertex of `benesGraph r` for `1 ≤ r`. -/
theorem benesBoundary_subset_twinVertices {r : ℕ} (hr : 1 ≤ r) :
    benesBoundary r ⊆ (benesGraph r).twinVertices := by
  rintro ⟨s, i⟩ (hi | hi | hi)
  · have hi0 : i = 0 := Fin.ext hi
    rw [hi0]
    exact ⟨_, Or.inl (isFalseTwin_benesGraph_zero hr s)⟩
  · have hir : i = ⟨r, by omega⟩ := Fin.ext hi
    rw [hir]
    exact ⟨_, Or.inl (isFalseTwin_benesGraph_mid hr s)⟩
  · have hil : i = Fin.last (2 * r) := Fin.ext hi
    rw [hil]
    exact ⟨_, Or.inl (isFalseTwin_benesGraph_last hr s)⟩

/-- For `1 ≤ r`, `benesBoundary r` has cardinality `3 * 2 ^ r`. -/
theorem ncard_benesBoundary {r : ℕ} (hr : 1 ≤ r) :
    (benesBoundary r).ncard = 3 * 2 ^ r := by
  let f₀ : (Fin r → Bool) → (Fin r → Bool) × Fin (2 * r + 1) := fun s ↦ (s, 0)
  let f₁ : (Fin r → Bool) → (Fin r → Bool) × Fin (2 * r + 1) := fun s ↦ (s, ⟨r, by omega⟩)
  let f₂ : (Fin r → Bool) → (Fin r → Bool) × Fin (2 * r + 1) := fun s ↦ (s, Fin.last (2 * r))
  have hf₀ : Function.Injective f₀ := fun s t h ↦ congrArg Prod.fst h
  have hf₁ : Function.Injective f₁ := fun s t h ↦ congrArg Prod.fst h
  have hf₂ : Function.Injective f₂ := fun s t h ↦ congrArg Prod.fst h
  have hunion : benesBoundary r =
      ((f₀ '' Set.univ) ∪ (f₁ '' Set.univ)) ∪ (f₂ '' Set.univ) := by
    ext ⟨s, i⟩
    simp only [mem_benesBoundary, Set.mem_union, Set.mem_image, Set.mem_univ, true_and,
      f₀, f₁, f₂, Prod.mk.injEq, Fin.ext_iff, Fin.val_zero, Fin.val_last]
    constructor
    · rintro (hi | hi | hi)
      · exact Or.inl (Or.inl ⟨s, rfl, hi.symm⟩)
      · exact Or.inl (Or.inr ⟨s, rfl, hi.symm⟩)
      · exact Or.inr ⟨s, rfl, hi.symm⟩
    · rintro ((⟨t, rfl, hi⟩ | ⟨t, rfl, hi⟩) | ⟨t, rfl, hi⟩)
      · exact Or.inl hi.symm
      · exact Or.inr (Or.inl hi.symm)
      · exact Or.inr (Or.inr hi.symm)
  have hdisj01 : Disjoint (f₀ '' Set.univ) (f₁ '' Set.univ) := by
    rw [Set.disjoint_left]
    rintro ⟨s, i⟩ ⟨t₀, -, h₀⟩ ⟨t₁, -, h₁⟩
    have hv₀ : i.val = 0 := congrArg (fun u ↦ u.2.val) h₀.symm
    have hv₁ : i.val = r := congrArg (fun u ↦ u.2.val) h₁.symm
    omega
  have hdisj012 : Disjoint ((f₀ '' Set.univ) ∪ (f₁ '' Set.univ)) (f₂ '' Set.univ) := by
    rw [Set.disjoint_left]
    rintro ⟨s, i⟩ (⟨t₀, -, h₀⟩ | ⟨t₁, -, h₁⟩) ⟨t₂, -, h₂⟩
    · have hv₀ : i.val = 0 := congrArg (fun u ↦ u.2.val) h₀.symm
      have hv₂ : i.val = 2 * r := congrArg (fun u ↦ u.2.val) h₂.symm
      omega
    · have hv₁ : i.val = r := congrArg (fun u ↦ u.2.val) h₁.symm
      have hv₂ : i.val = 2 * r := congrArg (fun u ↦ u.2.val) h₂.symm
      omega
  rw [hunion,
    Set.ncard_union_eq hdisj012 ((Set.toFinite _).union (Set.toFinite _)) (Set.toFinite _),
    Set.ncard_union_eq hdisj01 (Set.toFinite _) (Set.toFinite _),
    Set.ncard_image_of_injective Set.univ hf₀,
    Set.ncard_image_of_injective Set.univ hf₁,
    Set.ncard_image_of_injective Set.univ hf₂,
    Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin]
  ring

end TwinsAndBoundary

/-! ### 4. Shortest-Path Distance Lemmas on Benes Networks -/

section DistanceLemmas

private lemma walk_level_diff_le {r : ℕ} {u v : (Fin r → Bool) × Fin (2 * r + 1)}
    (p : (benesGraph r).Walk u v) :
    Int.natAbs ((u.2.val : ℤ) - v.2.val) ≤ p.length := by
  induction p with
  | nil => simp
  | @cons a b v hadj q ih =>
    have htri := Int.natAbs_sub_le ((a.2.val : ℤ) - b.2.val) ((v.2.val : ℤ) - b.2.val)
    have hsub : ((a.2.val : ℤ) - b.2.val) - ((v.2.val : ℤ) - b.2.val) =
        (a.2.val : ℤ) - v.2.val := by ring
    have hneg : ((v.2.val : ℤ) - b.2.val).natAbs = ((b.2.val : ℤ) - v.2.val).natAbs := by
      rw [← Int.natAbs_neg]; congr 1; ring
    rw [hsub, hneg] at htri
    rw [benesGraph_adj] at hadj
    have hab_diff : Int.natAbs ((a.2.val : ℤ) - b.2.val) = 1 := by
      rcases hadj with ⟨hab, -⟩ | ⟨hab, -⟩
      · simp [hab]
      · simp [hab]
    simp only [SimpleGraph.Walk.length_cons]
    omega

/-- The level difference between two vertices of `benesGraph r` is at most their
shortest-path distance whenever `1 ≤ r`. -/
theorem level_diff_le_dist_benesGraph {r : ℕ} (hr : 1 ≤ r)
    (u v : (Fin r → Bool) × Fin (2 * r + 1)) :
    Int.natAbs ((u.2.val : ℤ) - v.2.val) ≤ (benesGraph r).dist u v := by
  obtain ⟨p, hp⟩ := (connected_benesGraph hr).exists_walk_length_eq_dist u v
  rw [← hp]
  exact walk_level_diff_le p

/-- For every `s` and `i`, the distance in `benesGraph r` from `(s, 0)` to `(s, i)`
equals `i.val`. -/
theorem dist_zero_self_benesGraph {r : ℕ} (s : Fin r → Bool) (i : Fin (2 * r + 1)) :
    (benesGraph r).dist (s, 0) (s, i) = i.val := by
  let p : (benesGraph r).Walk (s, 0) (s, i) :=
    (verticalWalkZero s i.val i.isLt).copy rfl (Prod.ext rfl (Fin.ext rfl))
  have hle : (benesGraph r).dist (s, 0) (s, i) ≤ i.val :=
    (SimpleGraph.dist_le p).trans_eq
      ((SimpleGraph.Walk.length_copy _ _ _).trans (length_verticalWalkZero s i.val i.isLt))
  obtain ⟨q, hq⟩ := (preconnected_benesGraph r (s, 0) (s, i)).exists_walk_length_eq_dist
  have hge := walk_level_diff_le q
  simp only [Fin.val_zero, hq] at hge
  omega

/-- For every `s` and `i`, the distance in `benesGraph r` from `(s, Fin.last (2 * r))` to
`(s, i)` equals `2 * r - i.val`. -/
theorem dist_last_self_benesGraph {r : ℕ} (s : Fin r → Bool) (i : Fin (2 * r + 1)) :
    (benesGraph r).dist (s, Fin.last (2 * r)) (s, i) = 2 * r - i.val := by
  let i' : Fin (2 * r + 1) := ⟨2 * r - i.val, by omega⟩
  have h0 : benesReflectIso r (s, 0) = (s, Fin.last (2 * r)) :=
    Prod.ext rfl (Fin.ext (by simp))
  have hi : benesReflectIso r (s, i') = (s, i) :=
    Prod.ext rfl (Fin.ext (by simp only [benesReflectIso_apply, i']; omega))
  rw [← h0, ← hi, (benesReflectIso r).dist_eq]
  exact dist_zero_self_benesGraph s i'

private lemma walk_up_invariant {r : ℕ} {u v : (Fin r → Bool) × Fin (2 * r + 1)}
    (p : (benesGraph r).Walk u v) (hv : v.2.val ≤ r)
    (hlen : u.2.val + p.length ≤ v.2.val) :
    ∀ k : Fin r, v.2.val ≤ k.val → u.1 k = v.1 k := by
  induction p with
  | nil => intro _ _; rfl
  | @cons a b v hadj q ih =>
    have hq := walk_level_diff_le q
    rw [benesGraph_adj] at hadj
    rcases hadj with ⟨hab, hbit⟩ | ⟨hab, -⟩
    · have hb_le : b.2.val + q.length ≤ v.2.val := by
        simp only [SimpleGraph.Walk.length_cons] at hlen; omega
      intro k hk
      have ihk := ih hv hb_le k hk
      rcases hbit with hEq | ⟨k', hk', hUpd⟩
      · rw [hEq, ihk]
      · have ha_lt : a.2.val < r := by omega
        rw [benesBit_of_lt ha_lt] at hk'
        have hne : k ≠ k' := fun h ↦ by subst h; omega
        rw [← ihk, hUpd, Function.update_of_ne hne]
    · simp only [SimpleGraph.Walk.length_cons] at hlen
      omega

/-- If `i.val ≤ r` and the distance in `benesGraph r` from `(x, 0)` to `(s, i)` is at most
`i.val`, then `x` and `s` agree on all coordinates `k ≥ i.val`. -/
theorem eq_of_dist_zero_le_benesGraph {r : ℕ} {x s : Fin r → Bool} {i : Fin (2 * r + 1)}
    (hi : i.val ≤ r) (hdist : (benesGraph r).dist (x, 0) (s, i) ≤ i.val) :
    ∀ k : Fin r, i.val ≤ k.val → x k = s k := by
  obtain ⟨p, hp⟩ := (preconnected_benesGraph r (x, 0) (s, i)).exists_walk_length_eq_dist
  exact walk_up_invariant p hi (by simpa [hp] using hdist)

/-- If `i.val ≤ r` and `x` and `s` agree on all coordinates `k ≥ i.val`, then the distance in
`benesGraph r` from `(x, 0)` to `(s, i)` equals `i.val`. -/
theorem dist_zero_eq_of_eq_benesGraph {r : ℕ} {x s : Fin r → Bool} {i : Fin (2 * r + 1)}
    (hi : i.val ≤ r) (heq : ∀ k : Fin r, i.val ≤ k.val → x k = s k) :
    (benesGraph r).dist (x, 0) (s, i) = i.val := by
  have hprefix : prefixUpdate x s i.val = s := by
    ext k
    simp only [prefixUpdate]
    split_ifs with hk
    · rfl
    · exact heq k (by omega)
  let p : (benesGraph r).Walk (x, 0) (s, i) :=
    (prefixWalk x s i.val i.isLt hi).copy rfl (Prod.ext hprefix (Fin.ext rfl))
  have hle : (benesGraph r).dist (x, 0) (s, i) ≤ i.val :=
    (SimpleGraph.dist_le p).trans_eq
      ((SimpleGraph.Walk.length_copy _ _ _).trans (length_prefixWalk x s i.val i.isLt hi))
  obtain ⟨q, hq⟩ := (preconnected_benesGraph r (x, 0) (s, i)).exists_walk_length_eq_dist
  have hge := walk_level_diff_le q
  simp only [Fin.val_zero, hq] at hge
  omega

private lemma walk_down_invariant {r : ℕ} {u v : (Fin r → Bool) × Fin (2 * r + 1)}
    (p : (benesGraph r).Walk u v) (hu : u.2.val ≤ r)
    (hlen : v.2.val + p.length ≤ u.2.val) :
    ∀ k : Fin r, k.val < v.2.val → u.1 k = v.1 k := by
  induction p with
  | nil => intro _ _; rfl
  | @cons a b v hadj q ih =>
    have hq := walk_level_diff_le q
    rw [benesGraph_adj] at hadj
    rcases hadj with ⟨hab, -⟩ | ⟨hab, hbit⟩
    · simp only [SimpleGraph.Walk.length_cons] at hlen
      omega
    · have hb_le : v.2.val + q.length ≤ b.2.val := by
        simp only [SimpleGraph.Walk.length_cons] at hlen; omega
      intro k hk
      have ihk := ih (by omega) hb_le k hk
      rcases hbit with hEq | ⟨k', hk', hUpd⟩
      · rw [← hEq, ihk]
      · have hb_lt : b.2.val < r := by omega
        rw [benesBit_of_lt hb_lt] at hk'
        have hne : k ≠ k' := fun h ↦ by subst h; omega
        rw [← ihk, hUpd, Function.update_of_ne hne]

/-- If `i.val ≤ r` and the distance in `benesGraph r` from `(x, ⟨r, _⟩)` to `(s, i)` is at most
`r - i.val`, then `x` and `s` agree on all coordinates `k < i.val`. -/
theorem eq_of_dist_mid_le_benesGraph {r : ℕ} {x s : Fin r → Bool} {i : Fin (2 * r + 1)}
    (hi : i.val ≤ r) (hdist : (benesGraph r).dist (x, ⟨r, by omega⟩) (s, i) ≤ r - i.val) :
    ∀ k : Fin r, k.val < i.val → x k = s k := by
  obtain ⟨p, hp⟩ :=
    (preconnected_benesGraph r (x, ⟨r, by omega⟩) (s, i)).exists_walk_length_eq_dist
  exact walk_down_invariant p le_rfl (by dsimp at *; omega)

private def suffixUpdate {r : ℕ} (x s : Fin r → Bool) (m : ℕ) : Fin r → Bool :=
  fun k ↦ if k.val < m then x k else s k

private lemma adj_suffixUpdate {r : ℕ} (x s : Fin r → Bool) {m : ℕ} (hm : m < r) :
    (benesGraph r).Adj
      (suffixUpdate x s (m + 1), ⟨m + 1, by omega⟩)
      (suffixUpdate x s m, ⟨m, by omega⟩) := by
  rw [benesGraph_adj]
  refine Or.inr ⟨rfl, ?_⟩
  let k₀ : Fin r := ⟨m, hm⟩
  by_cases h : x k₀ = s k₀
  · left; ext k; simp only [suffixUpdate]
    by_cases hk : k = k₀
    · subst hk; simp [k₀, h]
    · have hne : k.val ≠ m := fun heq ↦ hk (Fin.ext heq)
      simp [show k.val < m + 1 ↔ k.val < m by omega]
  · right; refine ⟨k₀, ?_, ?_⟩
    · simp [k₀, benesBit_of_lt hm]
    · ext k; simp only [suffixUpdate, Function.update_apply]
      by_cases hk : k = k₀
      · subst hk
        simp only [k₀, Nat.lt_succ_self, ↓reduceIte]
        cases hx : x k₀ <;> cases hs : s k₀ <;> simp_all
      · have hne : k.val ≠ m := fun heq ↦ hk (Fin.ext heq)
        simp [hk, show k.val < m + 1 ↔ k.val < m by omega]

private def suffixWalk {r : ℕ} (x s : Fin r → Bool) (i : Fin (2 * r + 1))
    (hxs : ∀ k : Fin r, k.val < i.val → x k = s k) :
    ∀ (d : ℕ) (hd : i.val + d ≤ r),
      (benesGraph r).Walk (suffixUpdate x s (i.val + d), ⟨i.val + d, by omega⟩) (s, i)
  | 0, hd =>
    SimpleGraph.Walk.copy
      (.nil : (benesGraph r).Walk (s, i) (s, i))
      (Prod.ext
        (funext fun k ↦ by
          simp only [suffixUpdate, add_zero]
          split_ifs with hk
          · exact (hxs k hk).symm
          · rfl)
        (Fin.ext rfl))
      rfl
  | d + 1, hd =>
    SimpleGraph.Walk.cons
      (adj_suffixUpdate x s (by omega : i.val + d < r))
      (suffixWalk x s i hxs d (by omega))

private lemma length_suffixWalk {r : ℕ} (x s : Fin r → Bool) (i : Fin (2 * r + 1))
    (hxs : ∀ k : Fin r, k.val < i.val → x k = s k) (d : ℕ) (hd : i.val + d ≤ r) :
    (suffixWalk x s i hxs d hd).length = d := by
  induction d with
  | zero => simp only [suffixWalk, SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_nil]
  | succ d ih => simp only [suffixWalk, SimpleGraph.Walk.length_cons, ih]

/-- If `i.val ≤ r` and `x` and `s` agree on all coordinates `k < i.val`, then the distance in
`benesGraph r` from `(x, ⟨r, _⟩)` to `(s, i)` equals `r - i.val`. -/
theorem dist_mid_eq_of_eq_benesGraph {r : ℕ} {x s : Fin r → Bool} {i : Fin (2 * r + 1)}
    (hi : i.val ≤ r) (heq : ∀ k : Fin r, k.val < i.val → x k = s k) :
    (benesGraph r).dist (x, ⟨r, by omega⟩) (s, i) = r - i.val := by
  have hsum : i.val + (r - i.val) = r := Nat.add_sub_cancel' hi
  have hleft :
      (suffixUpdate x s (i.val + (r - i.val)),
        (⟨i.val + (r - i.val), by omega⟩ : Fin (2 * r + 1))) = (x, ⟨r, by omega⟩) := by
    ext k
    · simp [suffixUpdate, hsum, k.isLt]
    · exact hsum
  let p := (suffixWalk x s i heq (r - i.val) (Nat.le_of_eq hsum)).copy hleft rfl
  have hle : (benesGraph r).dist (x, ⟨r, by omega⟩) (s, i) ≤ r - i.val := by
    simpa [p, length_suffixWalk] using SimpleGraph.dist_le p
  obtain ⟨q, hq⟩ :=
    (preconnected_benesGraph r (x, ⟨r, by omega⟩) (s, i)).exists_walk_length_eq_dist
  have hge := walk_level_diff_le q
  dsimp at hge
  rw [hq] at hge
  omega

end DistanceLemmas

/-! ### 5. Fault-Tolerant Metric Dimension of Benes Networks -/

section FaultTolerantMetricDim

private lemma exists_two_dist_benesBoundary_of_mem {r : ℕ} (hr : 1 ≤ r)
    {u v : (Fin r → Bool) × Fin (2 * r + 1)} (huv : u ≠ v) (hu : u ∈ benesBoundary r) :
    ∃ w₁ ∈ benesBoundary r, ∃ w₂ ∈ benesBoundary r,
      w₁ ≠ w₂ ∧ (benesGraph r).dist w₁ u ≠ (benesGraph r).dist w₁ v ∧
        (benesGraph r).dist w₂ u ≠ (benesGraph r).dist w₂ v := by
  have hconn := connected_benesGraph hr
  by_cases hv : v ∈ benesBoundary r
  · exact ⟨u, hu, v, hv, huv,
      by rw [SimpleGraph.dist_self]; exact (hconn.pos_dist_of_ne huv).ne,
      by rw [SimpleGraph.dist_self]; exact (hconn.pos_dist_of_ne huv.symm).ne.symm⟩
  · rcases u with ⟨s, i⟩
    rcases v with ⟨t, j⟩
    simp only [mem_benesBoundary, not_or] at hu hv
    have hj_lt : j.val < 2 * r := by have := j.isLt; omega
    have hj_pos : 0 < j.val := Nat.pos_of_ne_zero hv.1
    rcases hu with hi0 | hir | hil
    · have hi_eq : i = 0 := Fin.ext hi0
      subst hi_eq
      refine ⟨(s, 0), by simp, (t, Fin.last (2 * r)), by simp, ?_, ?_, ?_⟩
      · intro h
        have h0 : (0 : ℕ) = 2 * r := congrArg (fun p ↦ p.2.val) h
        omega
      · rw [SimpleGraph.dist_self]
        exact (hconn.pos_dist_of_ne huv).ne
      · have h1 := level_diff_le_dist_benesGraph hr (t, Fin.last (2 * r)) (s, 0)
        have h2 := dist_last_self_benesGraph t j
        simp only [Fin.val_last, Fin.val_zero] at h1
        omega
    · have hi_eq : i = ⟨r, by omega⟩ := Fin.ext hir
      rw [hi_eq] at huv ⊢
      rcases lt_or_gt_of_ne hv.2.1 with hjr | hjr
      · refine ⟨(s, ⟨r, by omega⟩), by simp, (t, 0), by simp, ?_, ?_, ?_⟩
        · intro h
          have h0 : r = 0 := congrArg (fun p ↦ p.2.val) h
          omega
        · rw [SimpleGraph.dist_self]
          exact (hconn.pos_dist_of_ne huv).ne
        · have h1 := level_diff_le_dist_benesGraph hr (t, 0) (s, ⟨r, by omega⟩)
          have h2 := dist_zero_self_benesGraph t j
          dsimp at h1
          omega
      · refine ⟨(s, ⟨r, by omega⟩), by simp, (t, Fin.last (2 * r)), by simp, ?_, ?_, ?_⟩
        · intro h
          have h0 : r = 2 * r := congrArg (fun p ↦ p.2.val) h
          omega
        · rw [SimpleGraph.dist_self]
          exact (hconn.pos_dist_of_ne huv).ne
        · have h1 := level_diff_le_dist_benesGraph hr (t, Fin.last (2 * r)) (s, ⟨r, by omega⟩)
          have h2 := dist_last_self_benesGraph t j
          simp only [Fin.val_last] at h1
          omega
    · have hi_eq : i = Fin.last (2 * r) := Fin.ext hil
      rw [hi_eq] at huv ⊢
      refine ⟨(s, Fin.last (2 * r)), by simp, (t, 0), by simp, ?_, ?_, ?_⟩
      · intro h
        have h0 : 2 * r = 0 := congrArg (fun p ↦ p.2.val) h
        omega
      · rw [SimpleGraph.dist_self]
        exact (hconn.pos_dist_of_ne huv).ne
      · have h1 := level_diff_le_dist_benesGraph hr (t, 0) (s, Fin.last (2 * r))
        have h2 := dist_zero_self_benesGraph t j
        simp only [Fin.val_zero, Fin.val_last] at h1
        omega

private lemma exists_two_dist_benesBoundary_of_lt {r : ℕ} (hr : 1 ≤ r)
    {s t : Fin r → Bool} {i j : Fin (2 * r + 1)} (hij : i.val < j.val) :
    ∃ w₁ ∈ benesBoundary r, ∃ w₂ ∈ benesBoundary r,
      w₁ ≠ w₂ ∧
        (benesGraph r).dist w₁ (s, i) ≠ (benesGraph r).dist w₁ (t, j) ∧
        (benesGraph r).dist w₂ (s, i) ≠ (benesGraph r).dist w₂ (t, j) := by
  refine ⟨(s, 0), by simp, (t, Fin.last (2 * r)), by simp, ?_, ?_, ?_⟩
  · intro h
    have h0 : (0 : ℕ) = 2 * r := congrArg (fun p ↦ p.2.val) h
    omega
  · have h1 := dist_zero_self_benesGraph s i
    have h2 := level_diff_le_dist_benesGraph hr (s, 0) (t, j)
    simp only [Fin.val_zero] at h2
    omega
  · have hj_le : j.val ≤ 2 * r := Nat.le_of_lt_succ j.isLt
    have h1 := level_diff_le_dist_benesGraph hr (t, Fin.last (2 * r)) (s, i)
    have h2 := dist_last_self_benesGraph t j
    simp only [Fin.val_last] at h1
    omega

private lemma exists_two_dist_benesBoundary_of_eq_lt {r : ℕ} {s t : Fin r → Bool}
    {i : Fin (2 * r + 1)} (hst : s ≠ t) (hi : i.val ≤ r) :
    ∃ w₁ ∈ benesBoundary r, ∃ w₂ ∈ benesBoundary r,
      w₁ ≠ w₂ ∧
        (benesGraph r).dist w₁ (s, i) ≠ (benesGraph r).dist w₁ (t, i) ∧
        (benesGraph r).dist w₂ (s, i) ≠ (benesGraph r).dist w₂ (t, i) := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hst
  by_cases hik : i.val ≤ k.val
  · refine ⟨(s, 0), by simp, (t, 0), by simp, fun h ↦ hst (congrArg Prod.fst h), ?_, ?_⟩
    · have h1 := dist_zero_self_benesGraph s i
      intro heq
      have hle : (benesGraph r).dist (s, 0) (t, i) ≤ i.val := by rw [← heq, h1]
      exact hk (eq_of_dist_zero_le_benesGraph hi hle k hik)
    · have h2 := dist_zero_self_benesGraph t i
      intro heq
      have hle : (benesGraph r).dist (t, 0) (s, i) ≤ i.val := by rw [heq, h2]
      exact hk (eq_of_dist_zero_le_benesGraph hi hle k hik).symm
  · have hki : k.val < i.val := by omega
    refine ⟨(s, ⟨r, by omega⟩), by simp, (t, ⟨r, by omega⟩), by simp,
      fun h ↦ hst (congrArg Prod.fst h), ?_, ?_⟩
    · have h1 := dist_mid_eq_of_eq_benesGraph (r := r) (x := s) (s := s) hi (fun _ _ ↦ rfl)
      intro heq
      have hle : (benesGraph r).dist (s, ⟨r, by omega⟩) (t, i) ≤ r - i.val := by
        rw [← heq, h1]
      exact hk (eq_of_dist_mid_le_benesGraph hi hle k hki)
    · have h2 := dist_mid_eq_of_eq_benesGraph (r := r) (x := t) (s := t) hi (fun _ _ ↦ rfl)
      intro heq
      have hle : (benesGraph r).dist (t, ⟨r, by omega⟩) (s, i) ≤ r - i.val := by
        rw [heq, h2]
      exact hk (eq_of_dist_mid_le_benesGraph hi hle k hki).symm

private lemma exists_two_dist_benesBoundary_of_eq {r : ℕ} {s t : Fin r → Bool}
    {i : Fin (2 * r + 1)} (hst : s ≠ t) :
    ∃ w₁ ∈ benesBoundary r, ∃ w₂ ∈ benesBoundary r,
      w₁ ≠ w₂ ∧
        (benesGraph r).dist w₁ (s, i) ≠ (benesGraph r).dist w₁ (t, i) ∧
        (benesGraph r).dist w₂ (s, i) ≠ (benesGraph r).dist w₂ (t, i) := by
  by_cases hir : i.val ≤ r
  · exact exists_two_dist_benesBoundary_of_eq_lt hst hir
  · let i' : Fin (2 * r + 1) := ⟨2 * r - i.val, by omega⟩
    have hi' : i'.val ≤ r := by dsimp [i']; omega
    obtain ⟨w₁, hw₁, w₂, hw₂, hne, hd₁, hd₂⟩ :=
      exists_two_dist_benesBoundary_of_eq_lt hst hi'
    have hs_eq : benesReflectIso r (s, i') = (s, i) :=
      Prod.ext rfl (Fin.ext (by simp only [benesReflectIso_apply, i']; omega))
    have ht_eq : benesReflectIso r (t, i') = (t, i) :=
      Prod.ext rfl (Fin.ext (by simp only [benesReflectIso_apply, i']; omega))
    refine ⟨benesReflectIso r w₁, (benesReflectIso_mem_benesBoundary r w₁).mpr hw₁,
      benesReflectIso r w₂, (benesReflectIso_mem_benesBoundary r w₂).mpr hw₂,
      (benesReflectIso r).injective.ne hne, ?_, ?_⟩
    · rw [← hs_eq, ← ht_eq, (benesReflectIso r).dist_eq, (benesReflectIso r).dist_eq]
      exact hd₁
    · rw [← hs_eq, ← ht_eq, (benesReflectIso r).dist_eq, (benesReflectIso r).dist_eq]
      exact hd₂

/-- For `1 ≤ r`, the boundary set `benesBoundary r` is a fault-tolerant metric generator
of `benesGraph r`. -/
theorem isFaultTolerantMetricGenerator_benesBoundary {r : ℕ} (hr : 1 ≤ r) :
    (benesGraph r).IsFaultTolerantMetricGenerator (benesBoundary r) := by
  rw [(connected_benesGraph hr).isFaultTolerantMetricGenerator_iff_exists_two_dist]
  intro u v huv
  by_cases hu : u ∈ benesBoundary r
  · exact exists_two_dist_benesBoundary_of_mem hr huv hu
  · by_cases hv : v ∈ benesBoundary r
    · obtain ⟨w₁, hw₁, w₂, hw₂, hne, hd₁, hd₂⟩ :=
        exists_two_dist_benesBoundary_of_mem hr huv.symm hv
      exact ⟨w₁, hw₁, w₂, hw₂, hne, hd₁.symm, hd₂.symm⟩
    · rcases u with ⟨s, i⟩
      rcases v with ⟨t, j⟩
      rcases lt_trichotomy i.val j.val with hij | hij | hij
      · exact exists_two_dist_benesBoundary_of_lt hr hij
      · have hij' : i = j := Fin.ext hij
        subst hij'
        have hst : s ≠ t := fun h ↦ huv (by subst h; rfl)
        exact exists_two_dist_benesBoundary_of_eq hst
      · obtain ⟨w₁, hw₁, w₂, hw₂, hne, hd₁, hd₂⟩ :=
          exists_two_dist_benesBoundary_of_lt hr hij
        exact ⟨w₁, hw₁, w₂, hw₂, hne, hd₁.symm, hd₂.symm⟩

/-- For `3 ≤ r`, the fault-tolerant metric dimension of `benesGraph r` equals `3 * 2 ^ r`. -/
theorem benesGraph_faultTolerantMetricDim {r : ℕ} (hr : 3 ≤ r) :
    (benesGraph r).faultTolerantMetricDim = 3 * 2 ^ r := by
  have hr1 : 1 ≤ r := Nat.le_trans (by decide) hr
  apply le_antisymm
  · let B : Finset ((Fin r → Bool) × Fin (2 * r + 1)) :=
      (Set.toFinite (benesBoundary r)).toFinset
    have hcoe : (B : Set ((Fin r → Bool) × Fin (2 * r + 1))) = benesBoundary r :=
      Set.Finite.coe_toFinset _
    have hft : (benesGraph r).IsFaultTolerantMetricGenerator
        (B : Set ((Fin r → Bool) × Fin (2 * r + 1))) := by
      rw [hcoe]
      exact isFaultTolerantMetricGenerator_benesBoundary hr1
    have hle := SimpleGraph.faultTolerantMetricDim_le_of_isFaultTolerantMetricGenerator hft
    have hcard : B.card = 3 * 2 ^ r := by
      rw [← Set.ncard_coe_finset B, hcoe, ncard_benesBoundary hr1]
    exact hle.trans_eq hcard
  · have h1 : (benesBoundary r).ncard ≤ (benesGraph r).twinVertices.ncard :=
      Set.ncard_le_ncard (benesBoundary_subset_twinVertices hr1) (Set.toFinite _)
    have h2 : (benesGraph r).twinVertices.ncard ≤
        (benesGraph r).faultTolerantMetricDim :=
      SimpleGraph.ncard_twinVertices_le_faultTolerantMetricDim (benesGraph r)
    rw [ncard_benesBoundary hr1] at h1
    exact h1.trans h2

/-- Concrete non-vacuity witness on `benesGraph 3` (`B(3)`), realizing connectedness,
vertex count `56`, and fault-tolerant metric dimension `24`. -/
theorem benesGraph_three_witness :
    (benesGraph 3).Connected ∧
      Fintype.card ((Fin 3 → Bool) × Fin 7) = 56 ∧
      (benesGraph 3).faultTolerantMetricDim = 24 :=
  ⟨connected_benesGraph (by decide),
    (card_benesVertex 3).trans (by norm_num),
    (benesGraph_faultTolerantMetricDim (by decide)).trans (by norm_num)⟩

end FaultTolerantMetricDim

end Papers.arxiv_2106_14285

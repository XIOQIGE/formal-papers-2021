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
# Fault-Tolerant Metric Dimension of Butterfly Networks

This module formalizes the $r$-dimensional butterfly network $BF(r)$ and determines its exact
fault-tolerant metric dimension $\beta'(BF(r)) = 2^{r+1}$ for all $r \ge 3$ in Lean with standard
axioms, following Prabhu, Manimozhi, Arulperumjothi, and Klavžar (`arXiv:2106.14285`).

## Main declarations

* `Papers.arxiv_2106_14285.butterflyGraph`: the $r$-dimensional butterfly network on
  `(Fin r → Bool) × Fin (r + 1)`, with `@[simp]` adjacency characterization
  `butterflyGraph_adj`, vertex count `card_butterflyVertex`, and connectedness
  `connected_butterflyGraph`.
* `Papers.arxiv_2106_14285.butterflyBoundary`: the boundary set consisting of level-$0$ and
  level-$r$ vertices, with false-twin characterizations `isFalseTwin_butterflyGraph_zero` and
  `isFalseTwin_butterflyGraph_last`, inclusion `butterflyBoundary_subset_twinVertices`, and
  cardinality `ncard_butterflyBoundary`.
* Shortest-path distance bounds and exact formulas:
  `level_diff_le_dist_butterflyGraph`, `eq_of_dist_zero_le_butterflyGraph`,
  `dist_zero_eq_of_eq_butterflyGraph`, `eq_of_dist_last_le_butterflyGraph`, and
  `dist_last_eq_of_eq_butterflyGraph`.
* `Papers.arxiv_2106_14285.isFaultTolerantMetricGenerator_butterflyBoundary`,
  `Papers.arxiv_2106_14285.butterflyGraph_faultTolerantMetricDim`, and the concrete
  non-vacuity witness `Papers.arxiv_2106_14285.butterflyGraph_three_witness`.

## Source correspondence

* Source `BBN-revised.tex` (``):
  * Definition of $BF(r)$: `butterflyGraph`, `butterflyGraph_adj`, `card_butterflyVertex`,
    `connected_butterflyGraph`.
  * Twin-vertex lower bound (`` and ``, first
    paragraph): `butterflyBoundary`, `isFalseTwin_butterflyGraph_zero`,
    `isFalseTwin_butterflyGraph_last`, `butterflyBoundary_subset_twinVertices`,
    `ncard_butterflyBoundary`.
  * Shortest-path distance invariants and boundary resolving upper bound
    (``, second and third paragraphs):
    `level_diff_le_dist_butterflyGraph`, `eq_of_dist_zero_le_butterflyGraph`,
    `dist_zero_eq_of_eq_butterflyGraph`, `eq_of_dist_last_le_butterflyGraph`,
    `dist_last_eq_of_eq_butterflyGraph`, `isFaultTolerantMetricGenerator_butterflyBoundary`,
    `butterflyGraph_faultTolerantMetricDim`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2106_14285

/-! ### 1. Definition and Connectedness of Butterfly Networks -/

section ButterflyGraph

/-- The `r`-dimensional butterfly network `BF(r)` on vertex set `(Fin r → Bool) × Fin (r + 1)`.
Two vertices `u` and `v` are adjacent iff their levels differ by `1` and their binary labels
either agree or differ solely at the bit indexed by the smaller level. -/
def butterflyGraph (r : ℕ) : SimpleGraph ((Fin r → Bool) × Fin (r + 1)) where
  Adj u v :=
    (v.2.val = u.2.val + 1 ∧
      (u.1 = v.1 ∨ ∃ k : Fin r, k.val = u.2.val ∧ v.1 = Function.update u.1 k (!u.1 k))) ∨
    (u.2.val = v.2.val + 1 ∧
      (v.1 = u.1 ∨ ∃ k : Fin r, k.val = v.2.val ∧ u.1 = Function.update v.1 k (!v.1 k)))
  symm := ⟨@fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun u h ↦ by rcases h with ⟨h1, -⟩ | ⟨h1, -⟩ <;> omega⟩

/-- Definitional expansion of `butterflyGraph`. -/
theorem butterflyGraph_def (r : ℕ) :
    butterflyGraph r =
      { Adj := fun u v ↦
          (v.2.val = u.2.val + 1 ∧
            (u.1 = v.1 ∨ ∃ k : Fin r, k.val = u.2.val ∧ v.1 = Function.update u.1 k (!u.1 k))) ∨
          (u.2.val = v.2.val + 1 ∧
            (v.1 = u.1 ∨ ∃ k : Fin r, k.val = v.2.val ∧ u.1 = Function.update v.1 k (!v.1 k)))
        symm := ⟨@fun _ _ h ↦ h.symm⟩
        loopless := ⟨fun u h ↦ by rcases h with ⟨h1, -⟩ | ⟨h1, -⟩ <;> omega⟩ } :=
  rfl

/-- Adjacency characterization in `butterflyGraph r`. -/
@[simp] theorem butterflyGraph_adj (r : ℕ) (u v : (Fin r → Bool) × Fin (r + 1)) :
    (butterflyGraph r).Adj u v ↔
      (v.2.val = u.2.val + 1 ∧
        (u.1 = v.1 ∨ ∃ k : Fin r, k.val = u.2.val ∧ v.1 = Function.update u.1 k (!u.1 k))) ∨
      (u.2.val = v.2.val + 1 ∧
        (v.1 = u.1 ∨ ∃ k : Fin r, k.val = v.2.val ∧ u.1 = Function.update v.1 k (!v.1 k))) :=
  Iff.rfl

/-- The number of vertices of `butterflyGraph r` is `2 ^ r * (r + 1)`. -/
theorem card_butterflyVertex (r : ℕ) :
    Fintype.card ((Fin r → Bool) × Fin (r + 1)) = 2 ^ r * (r + 1) := by
  simp

private def verticalWalkUp {r : ℕ} (s : Fin r → Bool) :
    ∀ {a b : ℕ} (ha : a < r + 1) (hb : b < r + 1), a ≤ b →
      (butterflyGraph r).Walk (s, ⟨a, ha⟩) (s, ⟨b, hb⟩)
  | a, 0, ha, hb, hab => by
    obtain rfl : a = 0 := by omega
    exact .nil
  | a, b + 1, ha, hb, hab => by
    by_cases h : a = b + 1
    · subst h; exact .nil
    · have hab' : a ≤ b := by omega
      have hb' : b < r + 1 := by omega
      refine (verticalWalkUp s ha hb' hab').concat ?_
      rw [butterflyGraph_adj]
      exact Or.inl ⟨rfl, Or.inl rfl⟩

private def prefixUpdate {r : ℕ} (x s : Fin r → Bool) (m : ℕ) : Fin r → Bool :=
  fun k ↦ if k.val < m then s k else x k

private lemma adj_prefixUpdate {r : ℕ} (x s : Fin r → Bool) {m : ℕ} (hm : m < r) :
    (butterflyGraph r).Adj
      (prefixUpdate x s m, ⟨m, Nat.lt_succ_of_lt hm⟩)
      (prefixUpdate x s (m + 1), ⟨m + 1, Nat.succ_lt_succ hm⟩) := by
  rw [butterflyGraph_adj]
  refine Or.inl ⟨rfl, ?_⟩
  let k₀ : Fin r := ⟨m, hm⟩
  by_cases h : s k₀ = x k₀
  · left; ext k; simp only [prefixUpdate]
    by_cases hk : k = k₀
    · subst hk; simp [k₀, h]
    · have hne : k.val ≠ m := fun heq ↦ hk (Fin.ext heq)
      simp [show k.val < m + 1 ↔ k.val < m by omega]
  · right; refine ⟨k₀, rfl, ?_⟩
    ext k; simp only [prefixUpdate, Function.update_apply]
    by_cases hk : k = k₀
    · subst hk
      simp only [k₀, Nat.lt_succ_self, ↓reduceIte]
      cases hs : s k₀ <;> cases hx : x k₀ <;> simp_all
    · have hne : k.val ≠ m := fun heq ↦ hk (Fin.ext heq)
      simp [hk, show k.val < m + 1 ↔ k.val < m by omega]

private def prefixWalk {r : ℕ} (x s : Fin r → Bool) :
    ∀ (m : ℕ) (hm : m < r + 1),
      (butterflyGraph r).Walk (x, ⟨0, Nat.zero_lt_succ r⟩) (prefixUpdate x s m, ⟨m, hm⟩)
  | 0, hm =>
    SimpleGraph.Walk.copy
      (.nil : (butterflyGraph r).Walk (x, ⟨0, Nat.zero_lt_succ r⟩) (x, ⟨0, Nat.zero_lt_succ r⟩))
      rfl (Prod.ext (funext fun k ↦ by simp [prefixUpdate]) (Fin.ext rfl))
  | m + 1, hm =>
    (prefixWalk x s m (Nat.lt_of_succ_lt hm)).concat
      (adj_prefixUpdate x s (Nat.lt_of_succ_lt_succ hm))

private lemma length_prefixWalk {r : ℕ} (x s : Fin r → Bool) (m : ℕ) (hm : m < r + 1) :
    (prefixWalk x s m hm).length = m := by
  induction m with
  | zero => simp only [prefixWalk, SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_nil]
  | succ m ih => simp only [prefixWalk, SimpleGraph.Walk.length_concat, ih]

private lemma preconnected_butterflyGraph (r : ℕ) : (butterflyGraph r).Preconnected := by
  rintro ⟨s, i⟩ ⟨t, j⟩
  have h1 : (butterflyGraph r).Reachable (s, i) (s, ⟨r, Nat.lt_succ_self r⟩) :=
    ⟨verticalWalkUp s i.isLt (Nat.lt_succ_self r) (Nat.le_of_lt_succ i.isLt)⟩
  have h2 : (butterflyGraph r).Reachable
      (s, ⟨0, Nat.zero_lt_succ r⟩) (s, ⟨r, Nat.lt_succ_self r⟩) :=
    ⟨verticalWalkUp s (Nat.zero_lt_succ r) (Nat.lt_succ_self r) (Nat.zero_le r)⟩
  have h3 : (butterflyGraph r).Reachable
      (s, ⟨0, Nat.zero_lt_succ r⟩) (t, ⟨r, Nat.lt_succ_self r⟩) :=
    ⟨(prefixWalk s t r (Nat.lt_succ_self r)).copy rfl
      (Prod.ext (funext fun k ↦ by simp [prefixUpdate, k.isLt]) (Fin.ext rfl))⟩
  have h4 : (butterflyGraph r).Reachable (t, j) (t, ⟨r, Nat.lt_succ_self r⟩) :=
    ⟨verticalWalkUp t j.isLt (Nat.lt_succ_self r) (Nat.le_of_lt_succ j.isLt)⟩
  exact h1.trans (h2.symm.trans (h3.trans h4.symm))

/-- For `1 ≤ r`, the butterfly network `butterflyGraph r` is connected. -/
theorem connected_butterflyGraph {r : ℕ} (hr : 1 ≤ r) : (butterflyGraph r).Connected :=
  { preconnected := preconnected_butterflyGraph r
    nonempty := ⟨(fun _ ↦ false,
      ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_trans hr (Nat.le_succ r))⟩)⟩ }

end ButterflyGraph

/-! ### 2. Twin Vertices and the Boundary Set -/

section TwinsAndBoundary

/-- The boundary set of `butterflyGraph r`, consisting of all level-`0` and level-`r` vertices. -/
def butterflyBoundary (r : ℕ) : Set ((Fin r → Bool) × Fin (r + 1)) :=
  {u | u.2.val = 0 ∨ u.2.val = r}

/-- Definitional expansion of `butterflyBoundary`. -/
theorem butterflyBoundary_def (r : ℕ) :
    butterflyBoundary r = {u | u.2.val = 0 ∨ u.2.val = r} :=
  rfl

/-- Membership characterization for `butterflyBoundary`. -/
@[simp, grind =] theorem mem_butterflyBoundary (r : ℕ) (u : (Fin r → Bool) × Fin (r + 1)) :
    u ∈ butterflyBoundary r ↔ u.2.val = 0 ∨ u.2.val = r :=
  Iff.rfl

private lemma eq_update_not_iff {r : ℕ} (s t : Fin r → Bool) (k : Fin r) :
    s = Function.update t k (!t k) ↔ t = Function.update s k (!s k) := by
  constructor <;> rintro rfl <;> simp

/-- At level `0`, `(s, 0)` and `(Function.update s ⟨0, hr⟩ (!s ⟨0, hr⟩), 0)` are false twins
in `butterflyGraph r` whenever `1 ≤ r`. -/
theorem isFalseTwin_butterflyGraph_zero {r : ℕ} (hr : 1 ≤ r) (s : Fin r → Bool) :
    (butterflyGraph r).IsFalseTwin (s, 0)
      (Function.update s ⟨0, hr⟩ (!s ⟨0, hr⟩), 0) := by
  let k₀ : Fin r := ⟨0, hr⟩
  set s' : Fin r → Bool := Function.update s k₀ (!s k₀) with hs'
  refine ⟨fun h ↦ ?_, Set.ext fun ⟨t, j⟩ ↦ ?_⟩
  · have h0 : s k₀ = s' k₀ := congrArg (fun u ↦ u.1 k₀) h
    rw [hs', Function.update_self] at h0
    cases hb : s k₀ <;> rw [hb] at h0 <;> exact Bool.noConfusion h0
  · simp only [SimpleGraph.mem_neighborSet, butterflyGraph_adj, Fin.val_zero, zero_add]
    have hfalse : ¬ (0 = j.val + 1) := by omega
    have hex1 : (∃ k : Fin r, k.val = 0 ∧ t = Function.update s k (!s k)) ↔ t = s' :=
      ⟨fun ⟨k, hk, ht⟩ ↦ by rwa [show k = k₀ from Fin.ext hk, ← hs'] at ht,
        fun ht ↦ ⟨k₀, rfl, ht.trans hs'⟩⟩
    have hex2 : (∃ k : Fin r, k.val = 0 ∧ t = Function.update s' k (!s' k)) ↔ t = s := by
      refine ⟨fun ⟨k, hk, ht⟩ ↦ ?_, fun ht ↦ ?_⟩
      · rw [show k = k₀ from Fin.ext hk] at ht
        simp only [hs', Function.update_self, Bool.not_not, Function.update_idem,
          Function.update_eq_self] at ht
        exact ht
      · refine ⟨k₀, rfl, ?_⟩
        rw [ht, hs']
        simp
    simp only [hfalse, false_and, or_false, hex1, hex2]
    tauto

/-- At level `r`, `(s, Fin.last r)` and
`(Function.update s ⟨r - 1, _⟩ (!s ⟨r - 1, _⟩), Fin.last r)` are false twins in
`butterflyGraph r` whenever `1 ≤ r`. -/
theorem isFalseTwin_butterflyGraph_last {r : ℕ} (hr : 1 ≤ r) (s : Fin r → Bool) :
    (butterflyGraph r).IsFalseTwin (s, Fin.last r)
      (Function.update s ⟨r - 1, Nat.sub_lt hr Nat.zero_lt_one⟩
        (!s ⟨r - 1, Nat.sub_lt hr Nat.zero_lt_one⟩), Fin.last r) := by
  let k₁ : Fin r := ⟨r - 1, Nat.sub_lt hr Nat.zero_lt_one⟩
  set s' : Fin r → Bool := Function.update s k₁ (!s k₁) with hs'
  refine ⟨fun h ↦ ?_, Set.ext fun ⟨t, j⟩ ↦ ?_⟩
  · have h1 : s k₁ = s' k₁ := congrArg (fun u ↦ u.1 k₁) h
    rw [hs', Function.update_self] at h1
    cases hb : s k₁ <;> rw [hb] at h1 <;> exact Bool.noConfusion h1
  · simp only [SimpleGraph.mem_neighborSet, butterflyGraph_adj, Fin.val_last]
    have hfalse : ¬ (j.val = r + 1) := by have := j.isLt; omega
    simp only [hfalse, false_and, false_or]
    by_cases hj : r = j.val + 1
    · have hjk : j.val = r - 1 := by omega
      have hex1 : (∃ k : Fin r, k.val = j.val ∧ s = Function.update t k (!t k)) ↔ t = s' := by
        refine ⟨fun ⟨k, hk, hst⟩ ↦ ?_,
          fun ht ↦ ⟨k₁, hjk.symm, (eq_update_not_iff s t k₁).mpr (ht.trans hs')⟩⟩
        rw [show k = k₁ from Fin.ext (hk.trans hjk)] at hst
        exact ((eq_update_not_iff s t k₁).mp hst).trans hs'.symm
      have hex2 : (∃ k : Fin r, k.val = j.val ∧ s' = Function.update t k (!t k)) ↔ t = s := by
        refine ⟨fun ⟨k, hk, hst⟩ ↦ ?_, fun ht ↦ ?_⟩
        · rw [show k = k₁ from Fin.ext (hk.trans hjk), eq_update_not_iff] at hst
          simp only [hs', Function.update_self, Bool.not_not, Function.update_idem,
            Function.update_eq_self] at hst
          exact hst
        · refine ⟨k₁, hjk.symm, ?_⟩
          rw [ht, hs']
      simp only [hj, true_and, hex1, hex2]
      exact or_comm
    · simp only [hj, false_and]

/-- Every vertex in `butterflyBoundary r` is a twin vertex of `butterflyGraph r` for `1 ≤ r`. -/
theorem butterflyBoundary_subset_twinVertices {r : ℕ} (hr : 1 ≤ r) :
    butterflyBoundary r ⊆ (butterflyGraph r).twinVertices := by
  rintro ⟨s, i⟩ (hi | hi)
  · have hi0 : i = 0 := Fin.ext hi
    rw [hi0]
    exact ⟨_, Or.inl (isFalseTwin_butterflyGraph_zero hr s)⟩
  · have hir : i = Fin.last r := Fin.ext hi
    rw [hir]
    exact ⟨_, Or.inl (isFalseTwin_butterflyGraph_last hr s)⟩

/-- For `1 ≤ r`, `butterflyBoundary r` has cardinality `2 ^ (r + 1)`. -/
theorem ncard_butterflyBoundary {r : ℕ} (hr : 1 ≤ r) :
    (butterflyBoundary r).ncard = 2 ^ (r + 1) := by
  let f₀ : (Fin r → Bool) → (Fin r → Bool) × Fin (r + 1) := fun s ↦ (s, 0)
  let f₁ : (Fin r → Bool) → (Fin r → Bool) × Fin (r + 1) := fun s ↦ (s, Fin.last r)
  have hf₀ : Function.Injective f₀ := fun s t h ↦ congrArg Prod.fst h
  have hf₁ : Function.Injective f₁ := fun s t h ↦ congrArg Prod.fst h
  have hunion : butterflyBoundary r = (f₀ '' Set.univ) ∪ (f₁ '' Set.univ) := by
    ext ⟨s, i⟩
    simp only [mem_butterflyBoundary, Set.mem_union, Set.mem_image, Set.mem_univ, true_and,
      f₀, f₁, Prod.mk.injEq, Fin.ext_iff, Fin.val_zero, Fin.val_last]
    constructor
    · rintro (hi | hi)
      · exact Or.inl ⟨s, rfl, hi.symm⟩
      · exact Or.inr ⟨s, rfl, hi.symm⟩
    · rintro (⟨t, rfl, hi⟩ | ⟨t, rfl, hi⟩)
      · exact Or.inl hi.symm
      · exact Or.inr hi.symm
  have hdisj : Disjoint (f₀ '' Set.univ) (f₁ '' Set.univ) := by
    rw [Set.disjoint_left]
    rintro ⟨s, i⟩ ⟨t₀, -, h₀⟩ ⟨t₁, -, h₁⟩
    have hv₀ : i.val = 0 := congrArg (fun u ↦ u.2.val) h₀.symm
    have hv₁ : i.val = r := congrArg (fun u ↦ u.2.val) h₁.symm
    omega
  rw [hunion, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
    Set.ncard_image_of_injective Set.univ hf₀, Set.ncard_image_of_injective Set.univ hf₁,
    Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin]
  ring

end TwinsAndBoundary

/-! ### 3. Shortest-Path Distance Lemmas on Butterfly Networks -/

section DistanceLemmas

private lemma walk_level_diff_le {r : ℕ} {u v : (Fin r → Bool) × Fin (r + 1)}
    (p : (butterflyGraph r).Walk u v) :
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
    rw [butterflyGraph_adj] at hadj
    have hab_diff : Int.natAbs ((a.2.val : ℤ) - b.2.val) = 1 := by
      rcases hadj with ⟨hab, -⟩ | ⟨hab, -⟩
      · simp [hab]
      · simp [hab]
    simp only [SimpleGraph.Walk.length_cons]
    omega

/-- The level difference between two vertices of `butterflyGraph r` is at most their
shortest-path distance whenever `1 ≤ r`. -/
theorem level_diff_le_dist_butterflyGraph {r : ℕ} (hr : 1 ≤ r)
    (u v : (Fin r → Bool) × Fin (r + 1)) :
    Int.natAbs ((u.2.val : ℤ) - v.2.val) ≤ (butterflyGraph r).dist u v := by
  obtain ⟨p, hp⟩ := (connected_butterflyGraph hr).exists_walk_length_eq_dist u v
  rw [← hp]
  exact walk_level_diff_le p

private lemma walk_up_invariant {r : ℕ} {u v : (Fin r → Bool) × Fin (r + 1)}
    (p : (butterflyGraph r).Walk u v) (hlen : u.2.val + p.length ≤ v.2.val) :
    ∀ k : Fin r, v.2.val ≤ k.val → u.1 k = v.1 k := by
  induction p with
  | nil => intro _ _; rfl
  | @cons a b v hadj q ih =>
    have hq := walk_level_diff_le q
    rw [butterflyGraph_adj] at hadj
    rcases hadj with ⟨hab, hbit⟩ | ⟨hab, -⟩
    · have hb_le : b.2.val + q.length ≤ v.2.val := by
        simp only [SimpleGraph.Walk.length_cons] at hlen; omega
      intro k hk
      have ihk := ih hb_le k hk
      rcases hbit with hEq | ⟨k', hk', hUpd⟩
      · rw [hEq, ihk]
      · have hne : k ≠ k' := fun h ↦ by subst h; omega
        rw [← ihk, hUpd, Function.update_of_ne hne]
    · simp only [SimpleGraph.Walk.length_cons] at hlen
      omega

/-- If the distance in `butterflyGraph r` from `(x, 0)` to `(s, i)` is at most `i.val`, then
`x` and `s` agree on all coordinates `k ≥ i.val`. -/
theorem eq_of_dist_zero_le_butterflyGraph {r : ℕ} {x s : Fin r → Bool} {i : Fin (r + 1)}
    (hdist : (butterflyGraph r).dist (x, 0) (s, i) ≤ i.val) :
    ∀ k : Fin r, i.val ≤ k.val → x k = s k := by
  obtain ⟨p, hp⟩ := (preconnected_butterflyGraph r (x, 0) (s, i)).exists_walk_length_eq_dist
  exact walk_up_invariant p (by simpa [hp] using hdist)

/-- If `x` and `s` agree on all coordinates `k ≥ i.val`, then the distance in `butterflyGraph r`
from `(x, 0)` to `(s, i)` equals `i.val`. -/
theorem dist_zero_eq_of_eq_butterflyGraph {r : ℕ} {x s : Fin r → Bool} {i : Fin (r + 1)}
    (heq : ∀ k : Fin r, i.val ≤ k.val → x k = s k) :
    (butterflyGraph r).dist (x, 0) (s, i) = i.val := by
  have hprefix : prefixUpdate x s i.val = s := by
    ext k
    simp only [prefixUpdate]
    split_ifs with hk
    · rfl
    · exact heq k (by omega)
  let p : (butterflyGraph r).Walk (x, 0) (s, i) :=
    (prefixWalk x s i.val i.isLt).copy rfl (Prod.ext hprefix (Fin.ext rfl))
  have hle : (butterflyGraph r).dist (x, 0) (s, i) ≤ i.val :=
    (SimpleGraph.dist_le p).trans_eq
      ((SimpleGraph.Walk.length_copy _ _ _).trans (length_prefixWalk x s i.val i.isLt))
  obtain ⟨q, hq⟩ := (preconnected_butterflyGraph r (x, 0) (s, i)).exists_walk_length_eq_dist
  have hge := walk_level_diff_le q
  simp only [Fin.val_zero, hq] at hge
  omega

private lemma walk_down_invariant {r : ℕ} {u v : (Fin r → Bool) × Fin (r + 1)}
    (p : (butterflyGraph r).Walk u v) (hlen : v.2.val + p.length ≤ u.2.val) :
    ∀ k : Fin r, k.val < v.2.val → u.1 k = v.1 k := by
  induction p with
  | nil => intro _ _; rfl
  | @cons a b v hadj q ih =>
    have hq := walk_level_diff_le q
    rw [butterflyGraph_adj] at hadj
    rcases hadj with ⟨hab, -⟩ | ⟨hab, hbit⟩
    · simp only [SimpleGraph.Walk.length_cons] at hlen
      omega
    · have hb_le : v.2.val + q.length ≤ b.2.val := by
        simp only [SimpleGraph.Walk.length_cons] at hlen; omega
      intro k hk
      have ihk := ih hb_le k hk
      rcases hbit with hEq | ⟨k', hk', hUpd⟩
      · rw [← hEq, ihk]
      · have hne : k ≠ k' := fun h ↦ by subst h; omega
        rw [← ihk, hUpd, Function.update_of_ne hne]

/-- If the distance in `butterflyGraph r` from `(x, Fin.last r)` to `(s, i)` is at most
`r - i.val`, then `x` and `s` agree on all coordinates `k < i.val`. -/
theorem eq_of_dist_last_le_butterflyGraph {r : ℕ} {x s : Fin r → Bool} {i : Fin (r + 1)}
    (hdist : (butterflyGraph r).dist (x, Fin.last r) (s, i) ≤ r - i.val) :
    ∀ k : Fin r, k.val < i.val → x k = s k := by
  obtain ⟨p, hp⟩ :=
    (preconnected_butterflyGraph r (x, Fin.last r) (s, i)).exists_walk_length_eq_dist
  have hi : i.val ≤ r := Nat.le_of_lt_succ i.isLt
  exact walk_down_invariant p (by simp only [Fin.val_last]; omega)

private def suffixUpdate {r : ℕ} (x s : Fin r → Bool) (m : ℕ) : Fin r → Bool :=
  fun k ↦ if k.val < m then x k else s k

private lemma adj_suffixUpdate {r : ℕ} (x s : Fin r → Bool) {m : ℕ} (hm : m < r) :
    (butterflyGraph r).Adj
      (suffixUpdate x s (m + 1), ⟨m + 1, Nat.succ_lt_succ hm⟩)
      (suffixUpdate x s m, ⟨m, Nat.lt_succ_of_lt hm⟩) := by
  rw [butterflyGraph_adj]
  refine Or.inr ⟨rfl, ?_⟩
  let k₀ : Fin r := ⟨m, hm⟩
  by_cases h : x k₀ = s k₀
  · left; ext k; simp only [suffixUpdate]
    by_cases hk : k = k₀
    · subst hk; simp [k₀, h]
    · have hne : k.val ≠ m := fun heq ↦ hk (Fin.ext heq)
      simp [show k.val < m + 1 ↔ k.val < m by omega]
  · right; refine ⟨k₀, rfl, ?_⟩
    ext k; simp only [suffixUpdate, Function.update_apply]
    by_cases hk : k = k₀
    · subst hk
      simp only [k₀, Nat.lt_succ_self, ↓reduceIte]
      cases hx : x k₀ <;> cases hs : s k₀ <;> simp_all
    · have hne : k.val ≠ m := fun heq ↦ hk (Fin.ext heq)
      simp [hk, show k.val < m + 1 ↔ k.val < m by omega]

private def suffixWalk {r : ℕ} (x s : Fin r → Bool) (i : Fin (r + 1))
    (hxs : ∀ k : Fin r, k.val < i.val → x k = s k) :
    ∀ (d : ℕ) (hd : i.val + d < r + 1),
      (butterflyGraph r).Walk (suffixUpdate x s (i.val + d), ⟨i.val + d, hd⟩) (s, i)
  | 0, hd =>
    SimpleGraph.Walk.copy
      (.nil : (butterflyGraph r).Walk (s, i) (s, i))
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

private lemma length_suffixWalk {r : ℕ} (x s : Fin r → Bool) (i : Fin (r + 1))
    (hxs : ∀ k : Fin r, k.val < i.val → x k = s k) (d : ℕ) (hd : i.val + d < r + 1) :
    (suffixWalk x s i hxs d hd).length = d := by
  induction d with
  | zero => simp only [suffixWalk, SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_nil]
  | succ d ih => simp only [suffixWalk, SimpleGraph.Walk.length_cons, ih]

/-- If `x` and `s` agree on all coordinates `k < i.val`, then the distance in `butterflyGraph r`
from `(x, Fin.last r)` to `(s, i)` equals `r - i.val`. -/
theorem dist_last_eq_of_eq_butterflyGraph {r : ℕ} {x s : Fin r → Bool} {i : Fin (r + 1)}
    (heq : ∀ k : Fin r, k.val < i.val → x k = s k) :
    (butterflyGraph r).dist (x, Fin.last r) (s, i) = r - i.val := by
  have hi : i.val ≤ r := Nat.le_of_lt_succ i.isLt
  have hsum : i.val + (r - i.val) = r := Nat.add_sub_cancel' hi
  have hhd : i.val + (r - i.val) < r + 1 := by omega
  have hleft : (suffixUpdate x s (i.val + (r - i.val)), ⟨i.val + (r - i.val), hhd⟩) =
      (x, Fin.last r) := by
    ext k
    · simp [suffixUpdate, hsum, k.isLt]
    · exact hsum
  let p := (suffixWalk x s i heq (r - i.val) hhd).copy hleft rfl
  have hle : (butterflyGraph r).dist (x, Fin.last r) (s, i) ≤ r - i.val := by
    simpa [p, length_suffixWalk] using SimpleGraph.dist_le p
  obtain ⟨q, hq⟩ :=
    (preconnected_butterflyGraph r (x, Fin.last r) (s, i)).exists_walk_length_eq_dist
  have hge := walk_level_diff_le q
  simp only [Fin.val_last, hq] at hge
  omega

end DistanceLemmas

/-! ### 4. Fault-Tolerant Metric Dimension of Butterfly Networks -/

section FaultTolerantMetricDim

private lemma exists_two_dist_butterflyBoundary_of_mem {r : ℕ} (hr : 1 ≤ r)
    {u v : (Fin r → Bool) × Fin (r + 1)} (huv : u ≠ v) (hu : u ∈ butterflyBoundary r) :
    ∃ w₁ ∈ butterflyBoundary r, ∃ w₂ ∈ butterflyBoundary r,
      w₁ ≠ w₂ ∧ (butterflyGraph r).dist w₁ u ≠ (butterflyGraph r).dist w₁ v ∧
        (butterflyGraph r).dist w₂ u ≠ (butterflyGraph r).dist w₂ v := by
  have hconn := connected_butterflyGraph hr
  by_cases hv : v ∈ butterflyBoundary r
  · exact ⟨u, hu, v, hv, huv,
      by rw [SimpleGraph.dist_self]; exact (hconn.pos_dist_of_ne huv).ne,
      by rw [SimpleGraph.dist_self]; exact (hconn.pos_dist_of_ne huv.symm).ne.symm⟩
  · rcases u with ⟨s, i⟩
    rcases v with ⟨t, j⟩
    simp only [mem_butterflyBoundary, not_or] at hu hv
    have hj_lt : j.val < r := by have := j.isLt; omega
    have hj_pos : 0 < j.val := Nat.pos_of_ne_zero hv.1
    rcases hu with hi0 | hir
    · have hi_eq : i = 0 := Fin.ext hi0
      subst hi_eq
      refine ⟨(s, 0), by simp, (t, Fin.last r), by simp, ?_, ?_, ?_⟩
      · intro h
        have h0 : (0 : ℕ) = r := congrArg (fun p ↦ p.2.val) h
        omega
      · rw [SimpleGraph.dist_self]
        exact (hconn.pos_dist_of_ne huv).ne
      · have h1 := level_diff_le_dist_butterflyGraph hr (t, Fin.last r) (s, 0)
        have h2 := dist_last_eq_of_eq_butterflyGraph (r := r) (x := t) (s := t) (i := j)
          (fun _ _ ↦ rfl)
        simp only [Fin.val_last, Fin.val_zero] at h1
        omega
    · have hi_eq : i = Fin.last r := Fin.ext hir
      subst hi_eq
      refine ⟨(s, Fin.last r), by simp, (t, 0), by simp, ?_, ?_, ?_⟩
      · intro h
        have h0 : r = 0 := congrArg (fun p ↦ p.2.val) h
        omega
      · rw [SimpleGraph.dist_self]
        exact (hconn.pos_dist_of_ne huv).ne
      · have h1 := level_diff_le_dist_butterflyGraph hr (t, 0) (s, Fin.last r)
        have h2 := dist_zero_eq_of_eq_butterflyGraph (r := r) (x := t) (s := t) (i := j)
          (fun _ _ ↦ rfl)
        simp only [Fin.val_zero, Fin.val_last] at h1
        omega

private lemma exists_two_dist_butterflyBoundary_of_lt {r : ℕ} (hr : 1 ≤ r)
    {s t : Fin r → Bool} {i j : Fin (r + 1)} (hij : i.val < j.val) :
    ∃ w₁ ∈ butterflyBoundary r, ∃ w₂ ∈ butterflyBoundary r,
      w₁ ≠ w₂ ∧
        (butterflyGraph r).dist w₁ (s, i) ≠ (butterflyGraph r).dist w₁ (t, j) ∧
        (butterflyGraph r).dist w₂ (s, i) ≠ (butterflyGraph r).dist w₂ (t, j) := by
  refine ⟨(s, 0), by simp, (t, Fin.last r), by simp, ?_, ?_, ?_⟩
  · intro h
    have h0 : (0 : ℕ) = r := congrArg (fun p ↦ p.2.val) h
    omega
  · have h1 := dist_zero_eq_of_eq_butterflyGraph (r := r) (x := s) (s := s) (i := i)
      (fun _ _ ↦ rfl)
    have h2 := level_diff_le_dist_butterflyGraph hr (s, 0) (t, j)
    simp only [Fin.val_zero] at h2
    omega
  · have hi_lt : i.val < r := by have := j.isLt; omega
    have h1 := level_diff_le_dist_butterflyGraph hr (t, Fin.last r) (s, i)
    have h2 := dist_last_eq_of_eq_butterflyGraph (r := r) (x := t) (s := t) (i := j)
      (fun _ _ ↦ rfl)
    simp only [Fin.val_last] at h1
    omega

/-- For `1 ≤ r`, the boundary set `butterflyBoundary r` is a fault-tolerant metric generator
of `butterflyGraph r`. -/
theorem isFaultTolerantMetricGenerator_butterflyBoundary {r : ℕ} (hr : 1 ≤ r) :
    (butterflyGraph r).IsFaultTolerantMetricGenerator (butterflyBoundary r) := by
  rw [(connected_butterflyGraph hr).isFaultTolerantMetricGenerator_iff_exists_two_dist]
  intro u v huv
  by_cases hu : u ∈ butterflyBoundary r
  · exact exists_two_dist_butterflyBoundary_of_mem hr huv hu
  · by_cases hv : v ∈ butterflyBoundary r
    · obtain ⟨w₁, hw₁, w₂, hw₂, hne, hd₁, hd₂⟩ :=
        exists_two_dist_butterflyBoundary_of_mem hr huv.symm hv
      exact ⟨w₁, hw₁, w₂, hw₂, hne, hd₁.symm, hd₂.symm⟩
    · rcases u with ⟨s, i⟩
      rcases v with ⟨t, j⟩
      rcases lt_trichotomy i.val j.val with hij | hij | hij
      · exact exists_two_dist_butterflyBoundary_of_lt hr hij
      · have hij' : i = j := Fin.ext hij
        subst hij'
        have hst : s ≠ t := fun h ↦ huv (by subst h; rfl)
        obtain ⟨k, hk⟩ := Function.ne_iff.mp hst
        by_cases hik : i.val ≤ k.val
        · refine ⟨(s, 0), by simp, (t, 0), by simp, fun h ↦ hst (congrArg Prod.fst h), ?_, ?_⟩
          · have h1 := dist_zero_eq_of_eq_butterflyGraph (r := r) (x := s) (s := s) (i := i)
              (fun _ _ ↦ rfl)
            intro heq
            have hle : (butterflyGraph r).dist (s, 0) (t, i) ≤ i.val := by rw [← heq, h1]
            exact hk (eq_of_dist_zero_le_butterflyGraph hle k hik)
          · have h2 := dist_zero_eq_of_eq_butterflyGraph (r := r) (x := t) (s := t) (i := i)
              (fun _ _ ↦ rfl)
            intro heq
            have hle : (butterflyGraph r).dist (t, 0) (s, i) ≤ i.val := by rw [heq, h2]
            exact hk (eq_of_dist_zero_le_butterflyGraph hle k hik).symm
        · have hki : k.val < i.val := by omega
          refine ⟨(s, Fin.last r), by simp, (t, Fin.last r), by simp,
            fun h ↦ hst (congrArg Prod.fst h), ?_, ?_⟩
          · have h1 := dist_last_eq_of_eq_butterflyGraph (r := r) (x := s) (s := s) (i := i)
              (fun _ _ ↦ rfl)
            intro heq
            have hle : (butterflyGraph r).dist (s, Fin.last r) (t, i) ≤ r - i.val := by
              rw [← heq, h1]
            exact hk (eq_of_dist_last_le_butterflyGraph hle k hki)
          · have h2 := dist_last_eq_of_eq_butterflyGraph (r := r) (x := t) (s := t) (i := i)
              (fun _ _ ↦ rfl)
            intro heq
            have hle : (butterflyGraph r).dist (t, Fin.last r) (s, i) ≤ r - i.val := by
              rw [heq, h2]
            exact hk (eq_of_dist_last_le_butterflyGraph hle k hki).symm
      · obtain ⟨w₁, hw₁, w₂, hw₂, hne, hd₁, hd₂⟩ :=
          exists_two_dist_butterflyBoundary_of_lt hr hij
        exact ⟨w₁, hw₁, w₂, hw₂, hne, hd₁.symm, hd₂.symm⟩

/-- For `3 ≤ r`, the fault-tolerant metric dimension of `butterflyGraph r` equals `2 ^ (r + 1)`. -/
theorem butterflyGraph_faultTolerantMetricDim {r : ℕ} (hr : 3 ≤ r) :
    (butterflyGraph r).faultTolerantMetricDim = 2 ^ (r + 1) := by
  have hr1 : 1 ≤ r := Nat.le_trans (by decide) hr
  apply le_antisymm
  · let B : Finset ((Fin r → Bool) × Fin (r + 1)) :=
      (Set.toFinite (butterflyBoundary r)).toFinset
    have hcoe : (B : Set ((Fin r → Bool) × Fin (r + 1))) = butterflyBoundary r :=
      Set.Finite.coe_toFinset _
    have hft : (butterflyGraph r).IsFaultTolerantMetricGenerator
        (B : Set ((Fin r → Bool) × Fin (r + 1))) := by
      rw [hcoe]
      exact isFaultTolerantMetricGenerator_butterflyBoundary hr1
    have hle := SimpleGraph.faultTolerantMetricDim_le_of_isFaultTolerantMetricGenerator hft
    have hcard : B.card = 2 ^ (r + 1) := by
      rw [← Set.ncard_coe_finset B, hcoe, ncard_butterflyBoundary hr1]
    exact hle.trans_eq hcard
  · have h1 : (butterflyBoundary r).ncard ≤ (butterflyGraph r).twinVertices.ncard :=
      Set.ncard_le_ncard (butterflyBoundary_subset_twinVertices hr1) (Set.toFinite _)
    have h2 : (butterflyGraph r).twinVertices.ncard ≤
        (butterflyGraph r).faultTolerantMetricDim :=
      SimpleGraph.ncard_twinVertices_le_faultTolerantMetricDim (butterflyGraph r)
    rw [ncard_butterflyBoundary hr1] at h1
    exact h1.trans h2

/-- Concrete non-vacuity witness on `butterflyGraph 3` (`BF(3)`), realizing connectedness,
vertex count `32`, and fault-tolerant metric dimension `16`. -/
theorem butterflyGraph_three_witness :
    (butterflyGraph 3).Connected ∧
      Fintype.card ((Fin 3 → Bool) × Fin 4) = 32 ∧
      (butterflyGraph 3).faultTolerantMetricDim = 16 :=
  ⟨connected_butterflyGraph (by decide),
    (card_butterflyVertex 3).trans (by norm_num),
    (butterflyGraph_faultTolerantMetricDim (by decide)).trans (by norm_num)⟩

end FaultTolerantMetricDim

end Papers.arxiv_2106_14285

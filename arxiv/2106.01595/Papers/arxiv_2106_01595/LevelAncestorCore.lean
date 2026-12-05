module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akio Nishimoto, Noriki Fujisato, Yuto
   Nakashima, Shunsuke Inenaga, "Position Heaps for Cartesian-tree Matching on Strings and
   Tries", arXiv:2106.01595, https://arxiv.org/abs/2106.01595. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_01595.CountingSortEuler
public import Mathlib.Data.Nat.Log

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup

/-!
# Static `O(N)`-Space, `O(N)`-Build, `O(1)`-Query Level Ancestor Data Structure

Unconditional implementation and verification of the Bender–Farach-Colton (2004) static level
ancestor data structure on any rooted tree satisfying `ValidRootedTreeSlices`:

* `parentAnc parent d u`: the `d`-th ancestor of `u` via `parent`.
* Long-path decomposition & extended ladders (`≤ 2 * N` entries, `O(N)` build).
* Macro/micro decomposition with block size `B = max 1 (Nat.log 2 N / 4)`:
  jump nodes (`≤ N / (B + 1)` when `≥ 2`), jump-pointer table (`≤ 4 * N` entries, filled in `O(1)`
  per entry via extended ladders), and micro-tree shape lookup table (`≤ 2^(2B) * B^2 ≤ 4 * N`
  entries).
* `laQuery ds u d`: returns `(parentAnc parent d u, steps)` with `steps ≤ 12` (`O(1)`).

Used unconditionally by Lemma 8 (`TrieDefs.lean`), Theorem 3 (`TrieConstruction.lean`), and
Theorem 5 (`TrieMatching.lean`).
-/

namespace Papers.arxiv_2106_01595

public section

section LevelAncestor

/-! ### Ancestor Iteration & Arithmetic Bounds -/

/-- The `d`-th ancestor of node `u` following `parent` pointers (`d = 0` returns `u`). -/
def parentAnc (parent : List ℕ) : ℕ → ℕ → ℕ
  | 0, u => u
  | d + 1, u => parentAnc parent d (parent.getD u 0)

theorem parentAnc_zero (parent : List ℕ) (u : ℕ) : parentAnc parent 0 u = u := by rfl

theorem parentAnc_succ (parent : List ℕ) (d u : ℕ) :
    parentAnc parent (d + 1) u = parentAnc parent d (parent.getD u 0) := by rfl

theorem parentAnc_add (parent : List ℕ) (d1 : ℕ) :
    ∀ d2 u, parentAnc parent (d1 + d2) u = parentAnc parent d1 (parentAnc parent d2 u)
  | 0, u => rfl
  | d2 + 1, u => by
    rw [Nat.add_succ, parentAnc_succ, parentAnc_succ, parentAnc_add parent d1 d2]

theorem parentAnc_succ_right (parent : List ℕ) (d u : ℕ) :
    parentAnc parent (d + 1) u = parent.getD (parentAnc parent d u) 0 := by
  rw [Nat.add_comm, parentAnc_add]; rfl

theorem parentAnc_lt_and_depth {parent depth : List ℕ} {edges : List TreeEdge}
    {edgeStart : List ℕ} {N : ℕ}
    (ht : ValidRootedTreeSlices parent depth edges edgeStart N) :
    ∀ d u, u < N → d ≤ depth.getD u 0 →
      parentAnc parent d u < N ∧
      depth.getD (parentAnc parent d u) 0 = depth.getD u 0 - d ∧
      IsTreeAnc parent (parentAnc parent d u) u
  | 0, u, hu, _ => ⟨hu, by simp [parentAnc], IsTreeAnc.refl u⟩
  | d + 1, u, hu, hd => by
    have hu0 : u ≠ 0 := by intro h0; subst h0; have := ht.2.1; omega
    obtain ⟨hpN, hpd⟩ := ht.2.2.1 u hu hu0
    obtain ⟨h1, h2, h3⟩ := parentAnc_lt_and_depth ht d (parent.getD u 0) hpN (by omega)
    exact ⟨h1, by rw [parentAnc_succ, h2]; omega, IsTreeAnc.step hu0 h3⟩

theorem parentAnc_eq_zero_of_depth {parent depth : List ℕ} {edges : List TreeEdge}
    {edgeStart : List ℕ} {N : ℕ}
    (ht : ValidRootedTreeSlices parent depth edges edgeStart N)
    {u : ℕ} (hu : u < N) :
    parentAnc parent (depth.getD u 0) u = 0 := by
  obtain ⟨hN, hd, _⟩ := parentAnc_lt_and_depth ht (depth.getD u 0) u hu (le_refl _)
  by_contra h0
  have := (ht.2.2.1 _ hN h0).2
  omega

theorem parentAnc_eq_of_isTreeAnc {parent depth : List ℕ} {edges : List TreeEdge}
    {edgeStart : List ℕ} {N : ℕ}
    (ht : ValidRootedTreeSlices parent depth edges edgeStart N) :
    ∀ {u v}, v < N → IsTreeAnc parent u v →
      parentAnc parent (depth.getD v 0 - depth.getD u 0) v = u := by
  intro u v hv hanc
  induction hanc with
  | refl => simp [parentAnc]
  | @step w hw hpar ih =>
    obtain ⟨hpN, hpd⟩ := ht.2.2.1 w hv hw
    have hle := (depth_le_of_isTreeAnc ht hpN hpar).1
    have hsub : depth.getD w 0 - depth.getD u 0 =
        (depth.getD (parent.getD w 0) 0 - depth.getD u 0) + 1 := by omega
    rw [hsub, parentAnc_succ]
    exact ih hpN

private theorem sq_le_pow_two_mul : ∀ B : ℕ, B * B ≤ 2 ^ (2 * B)
  | 0 => by decide
  | 1 => by decide
  | B + 2 => by
    have ih := sq_le_pow_two_mul (B + 1)
    have h1 : (B + 2) * (B + 2) ≤ 4 * ((B + 1) * (B + 1)) := by
      simp only [Nat.mul_add, Nat.add_mul]; omega
    have h2 : 4 * 2 ^ (2 * (B + 1)) = 2 ^ (2 * (B + 2)) := by
      rw [show 2 * (B + 2) = 2 * (B + 1) + 2 by omega, Nat.pow_add, Nat.mul_comm 4]
    exact h1.trans ((Nat.mul_le_mul_left 4 ih).trans (le_of_eq h2))

theorem microTable_entries_le (N : ℕ) (hN : 1 ≤ N) :
    let B := max 1 (Nat.log 2 N / 4)
    2 ^ (2 * B) * (B * B) ≤ 4 * N := by
  dsimp only
  by_cases h16 : N < 16
  · have hlog : Nat.log 2 N < 4 := Nat.log_lt_of_lt_pow (by omega) (by omega : N < 2 ^ 4)
    have hdiv : Nat.log 2 N / 4 = 0 := Nat.div_eq_of_lt hlog
    rw [hdiv, max_eq_left (Nat.zero_le 1)]
    have h4 : 2 ^ (2 * 1) * (1 * 1) = 4 := by decide
    omega
  · have hlog : 4 ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by decide) (by omega : 2 ^ 4 ≤ N)
    have hdiv : 1 ≤ Nat.log 2 N / 4 := by omega
    rw [max_eq_right hdiv]
    set B := Nat.log 2 N / 4
    calc 2 ^ (2 * B) * (B * B)
        ≤ 2 ^ (2 * B) * 2 ^ (2 * B) := Nat.mul_le_mul_left _ (sq_le_pow_two_mul B)
      _ = 2 ^ (4 * B) := by rw [← Nat.pow_add, show 2 * B + 2 * B = 4 * B by omega]
      _ ≤ 2 ^ (Nat.log 2 N) := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ N := Nat.pow_log_le_self 2 (by omega)
      _ ≤ 4 * N := by omega

private theorem log_add_one_le_four_mul_succ (N : ℕ) :
    let B := max 1 (Nat.log 2 N / 4)
    Nat.log 2 N + 1 ≤ 4 * (B + 1) := by
  dsimp only
  have h1 : Nat.log 2 N / 4 ≤ max 1 (Nat.log 2 N / 4) := le_max_right _ _
  omega

private theorem log_add_one_le_four_mul (N : ℕ) (hN : 1 ≤ N) :
    Nat.log 2 N + 1 ≤ 4 * N := by
  have hlt : Nat.log 2 N < N := Nat.log_lt_self 2 (by omega)
  omega

/-! ### Phase 1: Bottom-Up Height, Heavy Child, and Extended Ladders -/

/-- Single bottom-up pass over `et.order.reverse` computing subtree `height` (≥ 1) and
`heavyChild` in `N` steps. -/
def computeHeightAux (parent : List ℕ) :
    List ℕ → List ℕ → List ℕ → ℕ → List ℕ × List ℕ × ℕ
  | [], ht, hc, st => (ht, hc, st)
  | v :: rest, ht, hc, st =>
    if v = 0 then
      computeHeightAux parent rest ht hc (st + 1)
    else
      let p := parent.getD v 0
      let hv := ht.getD v 0
      if ht.getD p 0 < hv + 1 then
        computeHeightAux parent rest (ht.set p (hv + 1)) (hc.set p v) (st + 1)
      else
        computeHeightAux parent rest ht hc (st + 1)

theorem computeHeightAux_spec {parent depth : List ℕ} {edges : List TreeEdge}
    {edgeStart : List ℕ} {N : ℕ}
    (ht : ValidRootedTreeSlices parent depth edges edgeStart N)
    {tin tout : List ℕ}
    (hanc : ∀ u < N, ∀ v < N,
      IsTreeAnc parent u v ↔ tin.getD u 0 ≤ tin.getD v 0 ∧ tin.getD v 0 < tout.getD u 0)
    (htin_rng : ∀ u < N, tin.getD u 0 < tout.getD u 0 ∧ tout.getD u 0 ≤ N) :
    ∀ (rem done : List ℕ) (hArr hcArr : List ℕ) (st : ℕ),
      (∀ v ∈ rem, v < N) →
      (∀ v ∈ done, v < N) →
      (∀ v ∈ rem, ∀ w ∈ done, tin.getD v 0 < tin.getD w 0) →
      rem.Pairwise (fun a b => tin.getD b 0 < tin.getD a 0) →
      hArr.length = N → hcArr.length = N →
      (∀ u < N, 1 ≤ hArr.getD u 0) →
      (∀ v ∈ done, v ≠ 0 → hArr.getD v 0 + 1 ≤ hArr.getD (parent.getD v 0) 0) →
      (∀ u < N, hArr.getD u 0 = 1 ∨
        (hcArr.getD u 0 ∈ done ∧ hcArr.getD u 0 ≠ 0 ∧ hcArr.getD u 0 < N ∧
         parent.getD (hcArr.getD u 0) 0 = u ∧
         hArr.getD u 0 = hArr.getD (hcArr.getD u 0) 0 + 1)) →
      let res := computeHeightAux parent rem hArr hcArr st
      res.1.length = N ∧ res.2.1.length = N ∧
      (∀ u < N, 1 ≤ res.1.getD u 0) ∧
      (∀ v ∈ done ++ rem, v ≠ 0 → res.1.getD v 0 + 1 ≤ res.1.getD (parent.getD v 0) 0) ∧
      (∀ u < N, res.1.getD u 0 = 1 ∨
        (res.2.1.getD u 0 ∈ done ++ rem ∧ res.2.1.getD u 0 ≠ 0 ∧ res.2.1.getD u 0 < N ∧
         parent.getD (res.2.1.getD u 0) 0 = u ∧
         res.1.getD u 0 = res.1.getD (res.2.1.getD u 0) 0 + 1)) ∧
      res.2.2 = st + rem.length
  | [], done, hArr, hcArr, st, _, _, _, _, hl, hcl, hge1, hmon, hhc => by
    simp only [computeHeightAux, List.append_nil, List.length_nil, Nat.add_zero]
    exact ⟨hl, hcl, hge1, hmon, hhc, trivial⟩
  | v :: rest, done, hArr, hcArr, st, hremN, hdoneN, hord, hpw, hl, hcl, hge1, hmon, hhc => by
    have hvN : v < N := hremN v List.mem_cons_self
    have hpw_h := (List.pairwise_cons.mp hpw).1
    have hpw_t := (List.pairwise_cons.mp hpw).2
    have hdone'_ord : ∀ w ∈ rest, ∀ x ∈ done ++ [v], tin.getD w 0 < tin.getD x 0 := by
      intro w hw x hx
      rw [List.mem_append, List.mem_singleton] at hx
      rcases hx with hxd | rfl
      · exact hord w (List.mem_cons_of_mem v hw) x hxd
      · exact hpw_h w hw
    have hdone'_N : ∀ x ∈ done ++ [v], x < N := by
      intro x hx; rw [List.mem_append, List.mem_singleton] at hx
      rcases hx with hxd | rfl
      · exact hdoneN x hxd
      · exact hvN
    have happ : done ++ (v :: rest) = (done ++ [v]) ++ rest := by simp [List.append_assoc]
    dsimp only [computeHeightAux]
    by_cases hv0 : v = 0
    · subst hv0
      simp only [↓reduceIte]
      have hih := computeHeightAux_spec ht hanc htin_rng rest (done ++ [0]) hArr hcArr (st + 1)
        (fun w hw => hremN w (List.mem_cons_of_mem 0 hw)) hdone'_N hdone'_ord hpw_t hl hcl hge1
        (fun x hx hx0 => by
          rw [List.mem_append, List.mem_singleton] at hx
          rcases hx with hxd | rfl
          · exact hmon x hxd hx0
          · exact absurd rfl hx0)
        (fun u hu => by
          rcases hhc u hu with h1 | ⟨h1, h2, h3, h4, h5⟩
          · exact Or.inl h1
          · exact Or.inr ⟨List.mem_append_left [0] h1, h2, h3, h4, h5⟩)
      rw [happ]; simp only [List.length_cons]
      exact ⟨hih.1, hih.2.1, hih.2.2.1, hih.2.2.2.1, hih.2.2.2.2.1, by omega⟩
    · simp only [hv0, ↓reduceIte]
      set p := parent.getD v 0
      obtain ⟨hpN, hpd⟩ := ht.2.2.1 v hvN hv0
      have hp_ne_v : p ≠ v := by
        intro heq; change parent.getD v 0 = v at heq; rw [heq] at hpd; omega
      have htin_pv : tin.getD p 0 < tin.getD v 0 := by
        have hpv := (hanc p hpN v hvN).mp (IsTreeAnc.step hv0 (IsTreeAnc.refl p))
        have hne_tin : tin.getD p 0 ≠ tin.getD v 0 := by
          intro heq
          have hr_v := (htin_rng v hvN).1
          have hv_anc_p := (hanc v hvN p hpN).mpr ⟨by omega, by omega⟩
          have := (depth_le_of_isTreeAnc ht hpN hv_anc_p).1; omega
        omega
      have hp_notin_done : p ∉ done := by
        intro hpd_m; have := hord v List.mem_cons_self p hpd_m; omega
      by_cases hlt : hArr.getD p 0 < hArr.getD v 0 + 1
      · simp only [hlt, ↓reduceIte]
        have hset_p : (hArr.set p (hArr.getD v 0 + 1)).getD p 0 = hArr.getD v 0 + 1 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega), Option.getD_some]
        have hset_ne : ∀ x, x ≠ p → (hArr.set p (hArr.getD v 0 + 1)).getD x 0 = hArr.getD x 0 := by
          intro x hx; rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hx),
            ← List.getD_eq_getElem?_getD]
        have hge_inc : ∀ x, hArr.getD x 0 ≤ (hArr.set p (hArr.getD v 0 + 1)).getD x 0 := by
          intro x; by_cases hx : x = p
          · subst hx; rw [hset_p]; omega
          · rw [hset_ne x hx]
        have hih := computeHeightAux_spec ht hanc htin_rng rest (done ++ [v])
          (hArr.set p (hArr.getD v 0 + 1)) (hcArr.set p v) (st + 1)
          (fun w hw => hremN w (List.mem_cons_of_mem v hw)) hdone'_N hdone'_ord hpw_t
          (by simp [hl]) (by simp [hcl])
          (fun u hu => (hge1 u hu).trans (hge_inc u))
          (fun x hx hx0 => by
            rw [List.mem_append, List.mem_singleton] at hx
            rcases hx with hxd | hxv
            · have hxp : x ≠ p := fun heq => hp_notin_done (heq ▸ hxd)
              rw [hset_ne x hxp]
              exact (hmon x hxd hx0).trans (hge_inc _)
            · rw [hxv]
              rw [hset_ne v (Ne.symm hp_ne_v), hset_p])
          (fun u hu => by
            by_cases hup : u = p
            · subst hup
              right
              have hhc_p : (hcArr.set p v).getD p 0 = v := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega), Option.getD_some]
              rw [hset_p, hhc_p, hset_ne v (Ne.symm hp_ne_v)]
              exact ⟨List.mem_append_right done (List.mem_singleton_self v), hv0, hvN, rfl, rfl⟩
            · have hhc_u : (hcArr.set p v).getD u 0 = hcArr.getD u 0 := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hup),
                  ← List.getD_eq_getElem?_getD]
              rw [hset_ne u hup, hhc_u]
              rcases hhc u hu with h1 | ⟨h1, h2, h3, h4, h5⟩
              · exact Or.inl h1
              · have hcp : hcArr.getD u 0 ≠ p := fun heq => hp_notin_done (heq ▸ h1)
                rw [hset_ne _ hcp]
                exact Or.inr ⟨List.mem_append_left [v] h1, h2, h3, h4, h5⟩)
        rw [happ]; simp only [List.length_cons]
        exact ⟨hih.1, hih.2.1, hih.2.2.1, hih.2.2.2.1, hih.2.2.2.2.1, by omega⟩
      · simp only [hlt, ↓reduceIte]
        have hih := computeHeightAux_spec ht hanc htin_rng rest (done ++ [v]) hArr hcArr (st + 1)
          (fun w hw => hremN w (List.mem_cons_of_mem v hw)) hdone'_N hdone'_ord hpw_t hl hcl hge1
          (fun x hx hx0 => by
            rw [List.mem_append, List.mem_singleton] at hx
            rcases hx with hxd | hxv
            · exact hmon x hxd hx0
            · rw [hxv]
              change ¬hArr.getD (parent.getD v 0) 0 < hArr.getD v 0 + 1 at hlt
              omega)
          (fun u hu => by
            rcases hhc u hu with h1 | ⟨h1, h2, h3, h4, h5⟩
            · exact Or.inl h1
            · exact Or.inr ⟨List.mem_append_left [v] h1, h2, h3, h4, h5⟩)
        rw [happ]; simp only [List.length_cons]
        exact ⟨hih.1, hih.2.1, hih.2.2.1, hih.2.2.2.1, hih.2.2.2.2.1, by omega⟩

/-- Collect `k` ancestors strictly above `u` in top-down order (`[parent^[k] u, ..., parent u]`). -/
def collectUpChain (parent : List ℕ) : ℕ → ℕ → List ℕ → List ℕ
  | 0, _, acc => acc
  | k + 1, u, acc =>
    let p := parent.getD u 0
    collectUpChain parent k p (p :: acc)

private theorem collectUpChain_spec (parent : List ℕ) :
    ∀ k u acc,
      (collectUpChain parent k u acc).length = k + acc.length ∧
      (∀ i < k, (collectUpChain parent k u acc).getD i 0 = parentAnc parent (k - i) u) ∧
      (∀ j < acc.length, (collectUpChain parent k u acc).getD (k + j) 0 = acc.getD j 0)
  | 0, _, acc =>
    ⟨by simp [collectUpChain], fun _ hi => by omega, fun j _ => by simp [collectUpChain]⟩
  | k + 1, u, acc => by
    obtain ⟨hl, h1, h2⟩ := collectUpChain_spec parent k (parent.getD u 0) (parent.getD u 0 :: acc)
    refine ⟨by simp only [collectUpChain, hl, List.length_cons]; omega, ?_, ?_⟩
    · intro i hi
      dsimp only [collectUpChain]
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | hi_eq
      · rw [h1 i hlt]
        have hsub : k + 1 - i = (k - i) + 1 := by omega
        rw [hsub, parentAnc_succ]
      · rw [hi_eq]
        have hsub : k + 1 - k = 1 := by omega
        rw [hsub, parentAnc_succ, parentAnc_zero]
        have := h2 0 (by simp)
        simpa using this
    · intro j hj
      dsimp only [collectUpChain]
      have := h2 (j + 1) (by simp [hj])
      have hidx : k + (j + 1) = k + 1 + j := by omega
      rw [hidx] at this
      rw [this]
      simp [List.getD_eq_getElem?_getD]

/-- Walk `len` nodes down a heavy path starting at `u` (`len ≥ 1` includes `u`). -/
def collectDownChain (hc : List ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | len + 1, u => u :: collectDownChain hc len (hc.getD u 0)

private theorem collectDownChain_spec {parent depth hArr hc : List ℕ}
    {edges : List TreeEdge} {edgeStart : List ℕ} {N : ℕ}
    (ht : ValidRootedTreeSlices parent depth edges edgeStart N)
    (hhc : ∀ u < N, hArr.getD u 0 = 1 ∨
      (hc.getD u 0 ≠ 0 ∧ hc.getD u 0 < N ∧ parent.getD (hc.getD u 0) 0 = u ∧
       hArr.getD u 0 = hArr.getD (hc.getD u 0) 0 + 1)) :
    ∀ len u, u < N → hArr.getD u 0 = len → 1 ≤ len →
      let ch := collectDownChain hc len u
      ch.length = len ∧
      ch.getD 0 0 = u ∧
      (∀ i < len,
        ch.getD i 0 < N ∧
        depth.getD (ch.getD i 0) 0 = depth.getD u 0 + i ∧
        hArr.getD (ch.getD i 0) 0 = len - i) ∧
      (∀ i, i + 1 < len →
        ch.getD (i + 1) 0 ≠ 0 ∧
        parent.getD (ch.getD (i + 1) 0) 0 = ch.getD i 0 ∧
        hc.getD (ch.getD i 0) 0 = ch.getD (i + 1) 0)
  | 0, _, _, _, h1 => by omega
  | 1, u, hu, hlen, _ => by
    have hch : collectDownChain hc 1 u = [u] := rfl
    dsimp only
    rw [hch]
    refine ⟨rfl, rfl, fun i hi => ?_, fun i hi => by omega⟩
    have hi0 : i = 0 := by omega
    rw [hi0]
    exact ⟨hu, by simp, by simpa [List.getD_eq_getElem?_getD] using hlen⟩
  | len + 2, u, hu, hlen, _ => by
    rcases hhc u hu with h1 | ⟨hc0, hcN, hcp, hch⟩
    · omega
    have hih := collectDownChain_spec ht hhc (len + 1) (hc.getD u 0) hcN (by omega) (by omega)
    dsimp only at hih ⊢
    obtain ⟨hl, h0, hnode, hstep⟩ := hih
    have hd_hc : depth.getD (hc.getD u 0) 0 = depth.getD u 0 + 1 := by
      have := (ht.2.2.1 _ hcN hc0).2; rwa [hcp] at this
    have hch : collectDownChain hc (len + 2) u = u :: collectDownChain hc (len + 1) (hc.getD u 0) :=
      rfl
    rw [hch]
    refine ⟨by rw [List.length_cons, hl], rfl, ?_, ?_⟩
    · intro i hi
      cases i with
      | zero => exact ⟨hu, by simp, by simpa [List.getD_eq_getElem?_getD] using hlen⟩
      | succ k =>
        have hk : k < len + 1 := by omega
        obtain ⟨n1, n2, n3⟩ := hnode k hk
        simp only [List.getD_cons_succ]
        exact ⟨n1, by omega, by omega⟩
    · intro i hi
      cases i with
      | zero =>
        simp only [List.getD_cons_zero, List.getD_cons_succ]
        rw [h0]
        exact ⟨hc0, hcp, rfl⟩
      | succ k =>
        simp only [List.getD_cons_succ]
        exact hstep k (by omega)

/-- Assign `(ladStart[x], ladTopDepth[x]) := (base, topD)` for every `x` in `downChain`. -/
def assignLadderAux (base topD : ℕ) :
    List ℕ → List ℕ → List ℕ → List ℕ × List ℕ
  | [], ls, ltd => (ls, ltd)
  | x :: rest, ls, ltd => assignLadderAux base topD rest (ls.set x base) (ltd.set x topD)

private theorem assignLadderAux_spec (base topD N : ℕ) :
    ∀ xs ls ltd, ls.length = N → ltd.length = N → (∀ x ∈ xs, x < N) →
      let res := assignLadderAux base topD xs ls ltd
      res.1.length = N ∧ res.2.length = N ∧
      (∀ x ∈ xs, res.1.getD x 0 = base ∧ res.2.getD x 0 = topD) ∧
      (∀ x, x ∉ xs → res.1.getD x 0 = ls.getD x 0 ∧ res.2.getD x 0 = ltd.getD x 0)
  | [], ls, ltd, h1, h2, _ =>
    ⟨h1, h2, fun _ h => by simp at h, fun _ _ => ⟨rfl, rfl⟩⟩
  | x :: rest, ls, ltd, h1, h2, hxs => by
    have hxN : x < N := hxs x List.mem_cons_self
    have ih := assignLadderAux_spec base topD N rest (ls.set x base) (ltd.set x topD)
      (by simp [h1]) (by simp [h2]) (fun y hy => hxs y (List.mem_cons_of_mem x hy))
    dsimp only [assignLadderAux] at ih ⊢
    refine ⟨ih.1, ih.2.1, fun y hy => ?_, fun y hy => ?_⟩
    · rw [List.mem_cons] at hy
      rcases hy with hyx | hyr
      · rw [hyx]
        by_cases hxr : x ∈ rest
        · exact ih.2.2.1 x hxr
        · obtain ⟨r1, r2⟩ := ih.2.2.2 x hxr
          have hs1 : (ls.set x base).getD x 0 = base := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega), Option.getD_some]
          have hs2 : (ltd.set x topD).getD x 0 = topD := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega), Option.getD_some]
          exact ⟨r1.trans hs1, r2.trans hs2⟩
      · exact ih.2.2.1 y hyr
    · rw [List.mem_cons, not_or] at hy
      obtain ⟨r1, r2⟩ := ih.2.2.2 y hy.2
      have hs1 : (ls.set x base).getD y 0 = ls.getD y 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hy.1),
          ← List.getD_eq_getElem?_getD]
      have hs2 : (ltd.set x topD).getD y 0 = ltd.getD y 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hy.1),
          ← List.getD_eq_getElem?_getD]
      exact ⟨r1.trans hs1, r2.trans hs2⟩

/-- Predicate testing whether `u` is the top vertex of a long path. -/
def isLongPathTop (parent hc : List ℕ) (u : ℕ) : Bool :=
  decide (u = 0 ∨ hc.getD (parent.getD u 0) 0 ≠ u)

/-- Build extended ladders for all long-path tops in `nodes`, returning
`(ladderNodes, ladStart, ladTopDepth, steps)`. -/
def buildLaddersAux (parent depth hArr hc : List ℕ) :
    List ℕ → List ℕ → List ℕ → List ℕ → ℕ → List ℕ × List ℕ × List ℕ × ℕ
  | [], ladNodes, ls, ltd, st => (ladNodes, ls, ltd, st)
  | t :: rest, ladNodes, ls, ltd, st =>
    if isLongPathTop parent hc t then
      let len := hArr.getD t 0
      let ext := min len (depth.getD t 0)
      let up := collectUpChain parent ext t []
      let down := collectDownChain hc len t
      let base := ladNodes.length
      let topD := depth.getD t 0 - ext
      let (ls', ltd') := assignLadderAux base topD down ls ltd
      buildLaddersAux parent depth hArr hc rest (ladNodes ++ up ++ down) ls' ltd'
        (st + ext + 2 * len + 1)
    else
      buildLaddersAux parent depth hArr hc rest ladNodes ls ltd (st + 1)

/-- Follow `parent` upward while `u` is a heavy child to find `u`'s unique long-path top. -/
def findLongPathTop (parent hc : List ℕ) : ℕ → ℕ → ℕ
  | 0, u => u
  | fuel + 1, u =>
    if isLongPathTop parent hc u then u
    else findLongPathTop parent hc fuel (parent.getD u 0)

private theorem findLongPathTop_of_mem_downChain {parent depth hArr hc : List ℕ}
    {edges : List TreeEdge} {edgeStart : List ℕ} {N : ℕ}
    (ht : ValidRootedTreeSlices parent depth edges edgeStart N)
    (hhc : ∀ u < N, hArr.getD u 0 = 1 ∨
      (hc.getD u 0 ≠ 0 ∧ hc.getD u 0 < N ∧ parent.getD (hc.getD u 0) 0 = u ∧
       hArr.getD u 0 = hArr.getD (hc.getD u 0) 0 + 1))
    {t : ℕ} (htN : t < N) (htop : isLongPathTop parent hc t = true) (h1 : 1 ≤ hArr.getD t 0) :
    let ch := collectDownChain hc (hArr.getD t 0) t
    ∀ i < hArr.getD t 0, ∀ fuel, i ≤ fuel →
      findLongPathTop parent hc fuel (ch.getD i 0) = t := by
  intro ch i hi
  have hsp := collectDownChain_spec ht hhc (hArr.getD t 0) t htN rfl h1
  dsimp only at hsp
  obtain ⟨_, h0, _, hstep⟩ := hsp
  induction i with
  | zero =>
    intro fuel _
    cases fuel with
    | zero => dsimp only [findLongPathTop, ch]; exact h0
    | succ f =>
      dsimp only [findLongPathTop, ch]
      rw [h0, htop]; rfl
  | succ k ih =>
    intro fuel hfuel
    cases fuel with
    | zero => omega
    | succ f =>
      obtain ⟨hneq0, hpar, hhc_k⟩ := hstep k hi
      have hnot_top : isLongPathTop parent hc (ch.getD (k + 1) 0) = false := by
        dsimp only [ch, isLongPathTop]
        rw [decide_eq_false_iff_not, not_or, not_not]
        exact ⟨hneq0, by rw [hpar, hhc_k]⟩
      dsimp only [findLongPathTop]
      rw [hnot_top]
      simp only [Bool.false_eq_true, ↓reduceIte]
      change findLongPathTop parent hc f
        (parent.getD ((collectDownChain hc (hArr.getD t 0) t).getD (k + 1) 0) 0) = t
      rw [hpar]
      exact ih (by omega) f (by omega)

theorem mem_downChain_of_findLongPathTop {parent depth hArr hc : List ℕ}
    {edges : List TreeEdge} {edgeStart : List ℕ} {N : ℕ}
    (ht : ValidRootedTreeSlices parent depth edges edgeStart N)
    (hmon : ∀ v < N, v ≠ 0 → hArr.getD v 0 + 1 ≤ hArr.getD (parent.getD v 0) 0)
    (hhc : ∀ u < N, hArr.getD u 0 = 1 ∨
      (hc.getD u 0 ≠ 0 ∧ hc.getD u 0 < N ∧ parent.getD (hc.getD u 0) 0 = u ∧
       hArr.getD u 0 = hArr.getD (hc.getD u 0) 0 + 1)) :
    ∀ fuel u, u < N → depth.getD u 0 ≤ fuel → 1 ≤ hArr.getD u 0 →
      let t := findLongPathTop parent hc fuel u
      t < N ∧ isLongPathTop parent hc t = true ∧
      u ∈ collectDownChain hc (hArr.getD t 0) t
  | 0, u, hu, hd, h1 => by
    have hu0 : u = 0 := by
      by_contra hne; have := (ht.2.2.1 u hu hne).2; omega
    subst hu0
    have htop : isLongPathTop parent hc 0 = true := by simp [isLongPathTop]
    dsimp only [findLongPathTop]
    refine ⟨hu, htop, ?_⟩
    have hsp := collectDownChain_spec ht hhc (hArr.getD 0 0) 0 hu rfl h1
    dsimp only at hsp
    have hlen_c := hsp.1
    rw [List.mem_iff_getElem]
    refine ⟨0, by omega, ?_⟩
    have h0 := hsp.2.1
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at h0
    exact h0
  | fuel + 1, u, hu, hd, h1 => by
    dsimp only [findLongPathTop]
    by_cases htop : isLongPathTop parent hc u = true
    · simp only [htop, ↓reduceIte]
      refine ⟨hu, trivial, ?_⟩
      have hsp := collectDownChain_spec ht hhc (hArr.getD u 0) u hu rfl h1
      dsimp only at hsp
      have hlen_c := hsp.1
      rw [List.mem_iff_getElem]
      refine ⟨0, by omega, ?_⟩
      have h0 := hsp.2.1
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at h0
      exact h0
    · have htop_f : isLongPathTop parent hc u = false := Bool.eq_false_iff.mpr htop
      simp only [htop_f, Bool.false_eq_true, ↓reduceIte]
      simp only [isLongPathTop, decide_eq_true_eq, not_or, not_not] at htop
      obtain ⟨hu0, hhc_p⟩ := htop
      obtain ⟨hpN, hpd⟩ := ht.2.2.1 u hu hu0
      have hhp_ge2 : 2 ≤ hArr.getD (parent.getD u 0) 0 := by
        have := hmon u hu hu0; omega
      obtain ⟨htN, httop, hp_mem⟩ :=
        mem_downChain_of_findLongPathTop ht hmon hhc fuel (parent.getD u 0) hpN (by omega)
          (by omega)
      refine ⟨htN, httop, ?_⟩
      set t := findLongPathTop parent hc fuel (parent.getD u 0)
      have ht1 : 1 ≤ hArr.getD t 0 := by
        have hlen_pos : 0 < (collectDownChain hc (hArr.getD t 0) t).length :=
          List.length_pos_of_mem hp_mem
        cases h0 : hArr.getD t 0 with
        | zero => rw [h0] at hlen_pos; simp [collectDownChain] at hlen_pos
        | succ _ => omega
      have hsp := collectDownChain_spec ht hhc (hArr.getD t 0) t htN rfl ht1
      dsimp only at hsp
      have hlen_c := hsp.1
      obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hp_mem
      have hidx' : idx < hArr.getD t 0 := by rw [← hlen_c]; exact hidx
      have hgetD : (collectDownChain hc (hArr.getD t 0) t).getD idx 0 = parent.getD u 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some, hget]
      have hht_p := (hsp.2.2.1 idx hidx').2.2
      rw [hgetD] at hht_p
      have hnext := (hsp.2.2.2 idx (by omega)).2.2
      rw [hgetD, hhc_p] at hnext
      rw [List.mem_iff_getElem]
      refine ⟨idx + 1, by omega, ?_⟩
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
        Option.getD_some] at hnext
      exact hnext.symm

/-- Ladder lookup: given `u` and upward distance `d`, return
`ladderNodes[ladStart[u] + (depth[u] - d - ladTopDepth[u])]`. -/
def ladderLookup (depth ladNodes ladStart ladTopDepth : List ℕ) (u d : ℕ) : ℕ :=
  ladNodes.getD (ladStart.getD u 0 + (depth.getD u 0 - d - ladTopDepth.getD u 0)) 0

theorem buildLaddersAux_spec {parent depth hArr hc : List ℕ}
    {edges : List TreeEdge} {edgeStart : List ℕ} {N : ℕ}
    (ht : ValidRootedTreeSlices parent depth edges edgeStart N)
    (hge1 : ∀ u < N, 1 ≤ hArr.getD u 0)
    (hmon : ∀ v < N, v ≠ 0 → hArr.getD v 0 + 1 ≤ hArr.getD (parent.getD v 0) 0)
    (hhc : ∀ u < N, hArr.getD u 0 = 1 ∨
      (hc.getD u 0 ≠ 0 ∧ hc.getD u 0 < N ∧ parent.getD (hc.getD u 0) 0 = u ∧
       hArr.getD u 0 = hArr.getD (hc.getD u 0) 0 + 1)) :
    ∀ (ts : List ℕ) (ladNodes ls ltd : List ℕ) (st : ℕ) (covered : List ℕ),
      ts.Nodup →
      (∀ t ∈ ts, t < N) →
      covered.Nodup →
      (∀ x ∈ covered, x < N) →
      (∀ t ∈ ts, isLongPathTop parent hc t = true →
        ∀ x ∈ collectDownChain hc (hArr.getD t 0) t, x ∉ covered) →
      ls.length = N → ltd.length = N →
      ladNodes.length ≤ 2 * covered.length →
      st ≤ 4 * covered.length + (N - ts.length) →
      (∀ x ∈ covered,
        (ltd.getD x 0 = 0 ∨ hArr.getD x 0 ≤ depth.getD x 0 - ltd.getD x 0) ∧
        ltd.getD x 0 ≤ depth.getD x 0 ∧
        ∀ d ≤ depth.getD x 0 - ltd.getD x 0,
          ls.getD x 0 + (depth.getD x 0 - d - ltd.getD x 0) < ladNodes.length ∧
          ladderLookup depth ladNodes ls ltd x d = parentAnc parent d x) →
      let res := buildLaddersAux parent depth hArr hc ts ladNodes ls ltd st
      let newCov := covered ++ (ts.filter (isLongPathTop parent hc)).flatMap
        (fun t => collectDownChain hc (hArr.getD t 0) t)
      res.2.1.length = N ∧ res.2.2.1.length = N ∧
      res.1.length ≤ 2 * newCov.length ∧
      newCov.Nodup ∧
      (∀ x ∈ newCov, x < N) ∧
      res.2.2.2 ≤ 4 * newCov.length + N ∧
      (∀ x ∈ newCov,
        (res.2.2.1.getD x 0 = 0 ∨ hArr.getD x 0 ≤ depth.getD x 0 - res.2.2.1.getD x 0) ∧
        res.2.2.1.getD x 0 ≤ depth.getD x 0 ∧
        ∀ d ≤ depth.getD x 0 - res.2.2.1.getD x 0,
          res.2.1.getD x 0 + (depth.getD x 0 - d - res.2.2.1.getD x 0) < res.1.length ∧
          ladderLookup depth res.1 res.2.1 res.2.2.1 x d = parentAnc parent d x)
  | [], ladNodes, ls, ltd, st, covered, _, _, hcov_nd, hcovN, _, hls, hltd, hlad, hst, hinv => by
    simp only [buildLaddersAux, List.filter_nil, List.flatMap_nil, List.append_nil, List.length_nil,
      Nat.sub_zero] at hst ⊢
    exact ⟨hls, hltd, hlad, hcov_nd, hcovN, hst, hinv⟩
  | t :: rest, ladNodes, ls, ltd, st, covered, hts_nd, htsN, hcov_nd, hcovN, hdisj,
      hls, hltd, hlad, hst, hinv => by
    have htN : t < N := htsN t List.mem_cons_self
    obtain ⟨ht_notin, hrest_nd⟩ := List.nodup_cons.mp hts_nd
    dsimp only [buildLaddersAux]
    by_cases htop : isLongPathTop parent hc t = true
    · simp only [htop, ↓reduceIte, List.filter_cons_of_pos htop, List.flatMap_cons]
      set len := hArr.getD t 0
      have hlen1 : 1 ≤ len := hge1 t htN
      set ext := min len (depth.getD t 0)
      set up := collectUpChain parent ext t []
      set down := collectDownChain hc len t
      set base := ladNodes.length
      set topD := depth.getD t 0 - ext
      have hup_sp := collectUpChain_spec parent ext t []
      obtain ⟨hup_l, hup_get, _⟩ := hup_sp
      have hdn_sp := collectDownChain_spec ht hhc len t htN rfl hlen1
      dsimp only at hdn_sp
      obtain ⟨hdn_l, hdn_0, hdn_node, hdn_step⟩ := hdn_sp
      change up.length = ext + [].length at hup_l
      change down.length = len at hdn_l
      change down.getD 0 0 = t at hdn_0
      change ∀ i < len, down.getD i 0 < N ∧ depth.getD (down.getD i 0) 0 = depth.getD t 0 + i ∧
        hArr.getD (down.getD i 0) 0 = len - i at hdn_node
      change ∀ i, i + 1 < len → down.getD (i + 1) 0 ≠ 0 ∧
        parent.getD (down.getD (i + 1) 0) 0 = down.getD i 0 ∧
        hc.getD (down.getD i 0) 0 = down.getD (i + 1) 0 at hdn_step
      -- `down` is Nodup (strictly increasing depths)
      have hdn_nd : down.Nodup := by
        rw [List.nodup_iff_injective_getElem]
        intro ⟨i, hi⟩ ⟨j, hj⟩ heq
        dsimp only at heq
        have hi' : i < len := by omega
        have hj' : j < len := by omega
        have hgi : down.getD i 0 = down[i] := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
        have hgj : down.getD j 0 = down[j] := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
        have hd1 := (hdn_node i hi').2.1
        have hd2 := (hdn_node j hj').2.1
        rw [hgi, heq, ← hgj] at hd1
        apply Fin.ext; change i = j; omega
      have hdn_N : ∀ x ∈ down, x < N := by
        intro x hx
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
        have := (hdn_node i (by omega)).1
        rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at this
      have hcov'_nd : (covered ++ down).Nodup :=
        List.nodup_append.mpr ⟨hcov_nd, hdn_nd, fun a ha b hb heq =>
          hdisj t List.mem_cons_self htop b hb (heq ▸ ha)⟩
      have hcov'_N : ∀ x ∈ covered ++ down, x < N := by
        intro x hx; rw [List.mem_append] at hx
        rcases hx with h | h
        · exact hcovN x h
        · exact hdn_N x h
      have hdisj' : ∀ t' ∈ rest, isLongPathTop parent hc t' = true →
          ∀ x ∈ collectDownChain hc (hArr.getD t' 0) t', x ∉ covered ++ down := by
        intro t' ht' ht'top x hx hmem
        rw [List.mem_append] at hmem
        rcases hmem with hc' | hd'
        · exact hdisj t' (List.mem_cons_of_mem t ht') ht'top x hx hc'
        · obtain ⟨i1, hi1, hget1⟩ := List.mem_iff_getElem.mp hx
          obtain ⟨i2, hi2, hget2⟩ := List.mem_iff_getElem.mp hd'
          have ht'N : t' < N := htsN t' (List.mem_cons_of_mem t ht')
          have hsp' := collectDownChain_spec ht hhc (hArr.getD t' 0) t' ht'N rfl (hge1 t' ht'N)
          dsimp only at hsp'
          have hsp'_l := hsp'.1
          have htop1 := findLongPathTop_of_mem_downChain ht hhc ht'N ht'top (hge1 t' ht'N)
            i1 (by omega) N (by
              have hxN := hdn_N x hd'
              have hd1 := (hsp'.2.2.1 i1 (by omega)).2.1
              have hdt := ht.2.2.2.1 x hxN
              have hget1' : (collectDownChain hc (hArr.getD t' 0) t').getD i1 0 = x := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1,
                  Option.getD_some, hget1]
              rw [hget1'] at hd1; omega)
          have htop2 := findLongPathTop_of_mem_downChain ht hhc htN htop hlen1
            i2 (by omega) N (by
              have hxN := hdn_N x hd'
              have hd2 := (hdn_node i2 (by omega)).2.1
              have hdt := ht.2.2.2.1 x hxN
              have hget2' : down.getD i2 0 = x := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2,
                  Option.getD_some, hget2]
              rw [hget2'] at hd2; omega)
          have heq1 : (collectDownChain hc (hArr.getD t' 0) t').getD i1 0 = x := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1, Option.getD_some, hget1]
          have heq2 : down.getD i2 0 = x := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2, Option.getD_some, hget2]
          rw [heq1] at htop1; rw [heq2] at htop2
          have hteq : t' = t := htop1.symm.trans htop2
          exact ht_notin (hteq ▸ ht')
      have hass := assignLadderAux_spec base topD N down ls ltd hls hltd hdn_N
      rcases haeq : assignLadderAux base topD down ls ltd with ⟨ls', ltd'⟩
      rw [haeq] at hass; dsimp only at hass ⊢
      obtain ⟨hls', hltd', hass_in, hass_out⟩ := hass
      set ladNodes' := ladNodes ++ up ++ down
      have hlad'_len : ladNodes'.length = base + ext + len := by
        simp only [ladNodes', base, List.length_append, hup_l, List.length_nil, Nat.add_zero, hdn_l]
      have hinv' : ∀ x ∈ covered ++ down,
          (ltd'.getD x 0 = 0 ∨ hArr.getD x 0 ≤ depth.getD x 0 - ltd'.getD x 0) ∧
          ltd'.getD x 0 ≤ depth.getD x 0 ∧
          ∀ d ≤ depth.getD x 0 - ltd'.getD x 0,
            ls'.getD x 0 + (depth.getD x 0 - d - ltd'.getD x 0) < ladNodes'.length ∧
            ladderLookup depth ladNodes' ls' ltd' x d = parentAnc parent d x := by
        intro x hx
        rw [List.mem_append] at hx
        rcases hx with hxc | hxd
        · have hx_notin : x ∉ down := fun hm => hdisj t List.mem_cons_self htop x hm hxc
          obtain ⟨h1, h2⟩ := hass_out x hx_notin
          obtain ⟨i1, i2, i3⟩ := hinv x hxc
          rw [h1, h2]
          refine ⟨i1, i2, fun d hd => ?_⟩
          obtain ⟨hlt_idx, hlu⟩ := i3 d hd
          refine ⟨by omega, ?_⟩
          unfold ladderLookup at hlu ⊢
          rw [h1, h2]
          have happ_left : ladNodes'.getD (ls.getD x 0 + (depth.getD x 0 - d - ltd.getD x 0)) 0 =
              ladNodes.getD (ls.getD x 0 + (depth.getD x 0 - d - ltd.getD x 0)) 0 := by
            set k := ls.getD x 0 + (depth.getD x 0 - d - ltd.getD x 0)
            rw [show ladNodes' = ladNodes ++ (up ++ down) by simp [ladNodes', List.append_assoc],
              List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
              List.getElem?_append_left hlt_idx]
          rw [happ_left, hlu]
        · obtain ⟨h1, h2⟩ := hass_in x hxd
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hxd
          have hi' : i < len := by omega
          have hgi : down.getD i 0 = down[i] := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
          obtain ⟨hxN, hxdep, hxht⟩ := hdn_node i hi'
          rw [hgi] at hxN hxdep hxht
          rw [h1, h2]
          refine ⟨by omega, by omega, fun d hd => ?_⟩
          have hpos_lt : depth.getD down[i] 0 - d - topD < ext + len := by omega
          refine ⟨by omega, ?_⟩
          unfold ladderLookup
          rw [h1, h2]
          -- Helper: for any `k ≤ i`, `parentAnc parent k down[i] = down.getD (i - k) 0`
          have hdown_anc : ∀ k ≤ i, parentAnc parent k down[i] = down.getD (i - k) 0 := by
            intro k hk
            induction k with
            | zero => rw [parentAnc_zero, Nat.sub_zero, hgi]
            | succ m ihm =>
              rw [parentAnc_succ_right, ihm (by omega)]
              have hm_step := (hdn_step (i - m - 1) (by omega)).2.1
              have hsub : i - m - 1 + 1 = i - m := by omega
              rw [hsub] at hm_step
              rw [hm_step, show i - (m + 1) = i - m - 1 by omega]
          rcases le_or_gt d i with hdi | hdi
          · -- Lands in `down` at index `i - d`
            have hidx_eq : base + (depth.getD down[i] 0 - d - topD) =
                (ladNodes ++ up).length + (i - d) := by
              rw [List.length_append, hup_l, List.length_nil, Nat.add_zero]; omega
            rw [show ladNodes' = (ladNodes ++ up) ++ down from rfl, hidx_eq,
              List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
              Nat.add_sub_cancel_left, ← List.getD_eq_getElem?_getD]
            exact (hdown_anc d hdi).symm
          · -- Lands in `up` at index `ext - (d - i)`
            have hidx_eq : base + (depth.getD down[i] 0 - d - topD) =
                ladNodes.length + (ext - (d - i)) := by omega
            have hlt_lu : ladNodes.length + (ext - (d - i)) < (ladNodes ++ up).length := by
              rw [List.length_append, hup_l, List.length_nil, Nat.add_zero]; omega
            rw [show ladNodes' = (ladNodes ++ up) ++ down from rfl, hidx_eq,
              List.getD_eq_getElem?_getD, List.getElem?_append_left hlt_lu,
              List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
              ← List.getD_eq_getElem?_getD, hup_get (ext - (d - i)) (by omega)]
            have hd_split : d = (d - i) + i := by omega
            have hsub2 : ext - (ext - (d - i)) = d - i := by omega
            rw [hsub2]
            conv_rhs => rw [hd_split, parentAnc_add, hdown_anc i (le_refl i)]
            rw [Nat.sub_self, hdn_0]
      have hts_le_N : (t :: rest).length ≤ N := by
        have hsub : (t :: rest).toFinset ⊆ Finset.range N := fun x hx => by
          rw [Finset.mem_range]; exact htsN x (List.mem_toFinset.mp hx)
        have hc := Finset.card_le_card hsub
        rwa [List.toFinset_card_of_nodup hts_nd, Finset.card_range] at hc
      have hih := buildLaddersAux_spec ht hge1 hmon hhc rest ladNodes' ls' ltd'
        (st + ext + 2 * len + 1) (covered ++ down) hrest_nd
        (fun x hx => htsN x (List.mem_cons_of_mem t hx)) hcov'_nd hcov'_N hdisj'
        hls' hltd' (by rw [hlad'_len, List.length_append, hdn_l]; omega)
        (by rw [List.length_append, hdn_l]; simp only [List.length_cons] at hst hts_le_N; omega)
        hinv'
      simpa only [List.append_assoc] using hih
    · have htop_f : isLongPathTop parent hc t = false := Bool.eq_false_iff.mpr htop
      simp only [htop_f, Bool.false_eq_true, ↓reduceIte]
      rw [List.filter_cons_of_neg htop]
      have hts_le_N : (t :: rest).length ≤ N := by
        have hsub : (t :: rest).toFinset ⊆ Finset.range N := fun x hx => by
          rw [Finset.mem_range]; exact htsN x (List.mem_toFinset.mp hx)
        have hc := Finset.card_le_card hsub
        rwa [List.toFinset_card_of_nodup hts_nd, Finset.card_range] at hc
      exact buildLaddersAux_spec ht hge1 hmon hhc rest ladNodes ls ltd (st + 1) covered hrest_nd
        (fun x hx => htsN x (List.mem_cons_of_mem t hx)) hcov_nd hcovN
        (fun t' ht' => hdisj t' (List.mem_cons_of_mem t ht')) hls hltd hlad
        (by simp only [List.length_cons] at hst hts_le_N; omega) hinv

/-! ### Phase 2: Macro/Micro Classification, Jump Nodes, and Jump Table -/

/-- Macro-node test: root `0` or subtree size strictly greater than `B`. -/
def isMacroNode (tin tout : List ℕ) (B u : ℕ) : Bool :=
  decide (u = 0 ∨ B < tout.getD u 0 - tin.getD u 0)

theorem isMacroNode_zero (tin tout : List ℕ) (B : ℕ) : isMacroNode tin tout B 0 = true := by
  simp [isMacroNode]

theorem isMacroNode_iff (tin tout : List ℕ) (B u : ℕ) :
    isMacroNode tin tout B u = true ↔ u = 0 ∨ B < tout.getD u 0 - tin.getD u 0 := by
  simp [isMacroNode]

/-- Single bottom-up sweep over `et.order.reverse` computing `macroJump` and `jumpNodes` in `N`
steps. -/
def computeMacroJumpAux (parent tin tout : List ℕ) (B : ℕ) :
    List ℕ → List Bool → List ℕ → List ℕ → ℕ → List ℕ × List ℕ × ℕ
  | [], _, mj, jns, st => (mj, jns, st)
  | u :: rest, hasMC, mj, jns, st =>
    if isMacroNode tin tout B u then
      let j := if hasMC.getD u false then mj.getD u 0 else u
      let jns' := if hasMC.getD u false then jns else u :: jns
      let mj1 := mj.set u j
      if u = 0 then
        computeMacroJumpAux parent tin tout B rest hasMC mj1 jns' (st + 1)
      else
        let p := parent.getD u 0
        computeMacroJumpAux parent tin tout B rest (hasMC.set p true) (mj1.set p j) jns' (st + 1)
    else
      computeMacroJumpAux parent tin tout B rest hasMC mj jns (st + 1)

/-- Macro nodes are upward-closed: every ancestor of a macro node is macro. -/
theorem isMacroNode_of_isTreeAnc {parent depth : List ℕ} {edges : List TreeEdge}
    {edgeStart : List ℕ} {N : ℕ}
    (ht : ValidRootedTreeSlices parent depth edges edgeStart N)
    {tin tout : List ℕ} (B : ℕ)
    (hanc : ∀ u < N, ∀ v < N,
      IsTreeAnc parent u v ↔ tin.getD u 0 ≤ tin.getD v 0 ∧ tin.getD v 0 < tout.getD u 0)
    (hsub_tout : ∀ u < N, ∀ v < N, IsTreeAnc parent u v → tout.getD v 0 ≤ tout.getD u 0) :
    ∀ {u v}, u < N → v < N → IsTreeAnc parent u v →
      isMacroNode tin tout B v = true → isMacroNode tin tout B u = true := by
  intro u v hu hv ha hvm
  simp only [isMacroNode, decide_eq_true_eq] at hvm ⊢
  by_cases hu0 : u = 0
  · exact Or.inl hu0
  · right
    rcases hvm with rfl | hvb
    · have := (depth_le_of_isTreeAnc ht hv ha).1
      have hd0 := ht.2.1
      have := (ht.2.2.1 u hu hu0).2; omega
    · have h1 := (hanc u hu v hv).mp ha
      have h2 := hsub_tout u hu v hv ha
      omega

theorem computeMacroJumpAux_spec {parent depth : List ℕ} {edges : List TreeEdge}
    {edgeStart : List ℕ} {N : ℕ}
    (ht : ValidRootedTreeSlices parent depth edges edgeStart N)
    {tin tout : List ℕ} (B : ℕ)
    (hanc : ∀ u < N, ∀ v < N,
      IsTreeAnc parent u v ↔ tin.getD u 0 ≤ tin.getD v 0 ∧ tin.getD v 0 < tout.getD u 0)
    (htin_rng : ∀ u < N, tin.getD u 0 < tout.getD u 0 ∧ tout.getD u 0 ≤ N)
    (htin_ord : ∀ u < N, ∀ v < N, tin.getD u 0 = tin.getD v 0 → u = v)
    (hsub_tout : ∀ u < N, ∀ v < N, IsTreeAnc parent u v → tout.getD v 0 ≤ tout.getD u 0) :
    ∀ (rem done : List ℕ) (hasMC : List Bool) (mj jns : List ℕ) (st : ℕ),
      (∀ v ∈ rem, v < N) →
      (∀ v ∈ done, v < N) →
      (∀ x < N, x ∈ done ++ rem) →
      (∀ v ∈ rem, ∀ w ∈ done, tin.getD v 0 < tin.getD w 0) →
      rem.Pairwise (fun a b => tin.getD b 0 < tin.getD a 0) →
      hasMC.length = N → mj.length = N →
      jns.Nodup →
      (∀ j ∈ jns, j ∈ done ∧ isMacroNode tin tout B j = true ∧
        ∀ w ∈ done, IsTreeAnc parent j w → isMacroNode tin tout B w = true → w = j) →
      (∀ u ∈ done, isMacroNode tin tout B u = true →
        mj.getD u 0 ∈ jns ∧ IsTreeAnc parent u (mj.getD u 0)) →
      (∀ u ∈ rem,
        (hasMC.getD u false = true → mj.getD u 0 ∈ jns ∧ IsTreeAnc parent u (mj.getD u 0)) ∧
        (hasMC.getD u false = false →
          ∀ c ∈ done, c ≠ 0 → parent.getD c 0 = u → isMacroNode tin tout B c = false)) →
      let res := computeMacroJumpAux parent tin tout B rem hasMC mj jns st
      res.1.length = N ∧ res.2.1.Nodup ∧
      (∀ j ∈ res.2.1, j ∈ done ++ rem ∧ isMacroNode tin tout B j = true ∧
        ∀ w ∈ done ++ rem, IsTreeAnc parent j w → isMacroNode tin tout B w = true → w = j) ∧
      (∀ u ∈ done ++ rem, isMacroNode tin tout B u = true →
        res.1.getD u 0 ∈ res.2.1 ∧ IsTreeAnc parent u (res.1.getD u 0)) ∧
      res.2.2 = st + rem.length
  | [], done, _, mj, jns, st, _, _, _, _, _, _, hmjl, hjnd, hjinv, hdone_inv, _ => by
    simp only [computeMacroJumpAux, List.append_nil, List.length_nil, Nat.add_zero]
    exact ⟨hmjl, hjnd, hjinv, hdone_inv, trivial⟩
  | u :: rest, done, hasMC, mj, jns, st, hremN, hdoneN, hcov, hord, hpw, hhml, hmjl, hjnd, hjinv,
      hdone_inv, hrem_inv => by
    have huN : u < N := hremN u List.mem_cons_self
    have hpw_h := (List.pairwise_cons.mp hpw).1
    have hpw_t := (List.pairwise_cons.mp hpw).2
    have hdone'_ord : ∀ w ∈ rest, ∀ x ∈ done ++ [u], tin.getD w 0 < tin.getD x 0 := by
      intro w hw x hx
      rw [List.mem_append, List.mem_singleton] at hx
      rcases hx with hxd | hxu
      · exact hord w (List.mem_cons_of_mem u hw) x hxd
      · rw [hxu]; exact hpw_h w hw
    have hdone'_N : ∀ x ∈ done ++ [u], x < N := by
      intro x hx; rw [List.mem_append, List.mem_singleton] at hx
      rcases hx with hxd | hxu
      · exact hdoneN x hxd
      · rw [hxu]; exact huN
    have hu_notin_done : u ∉ done := fun hm => by
      have := hord u List.mem_cons_self u hm; omega
    have happ : done ++ (u :: rest) = (done ++ [u]) ++ rest := by simp [List.append_assoc]
    have hcov' : ∀ x < N, x ∈ (done ++ [u]) ++ rest := fun x hx => happ ▸ hcov x hx
    dsimp only [computeMacroJumpAux]
    by_cases hmac : isMacroNode tin tout B u = true
    · simp only [hmac, ↓reduceIte]
      set j := if hasMC.getD u false then mj.getD u 0 else u
      set jns' := if hasMC.getD u false then jns else u :: jns
      set mj1 := mj.set u j
      have hj_in : j ∈ jns' := by
        cases hmc : hasMC.getD u false with
        | true =>
          simp only [j, jns', hmc, ↓reduceIte]
          exact ((hrem_inv u List.mem_cons_self).1 hmc).1
        | false =>
          simp only [j, jns', hmc, Bool.false_eq_true, ↓reduceIte]
          exact List.mem_cons_self
      have hj_anc : IsTreeAnc parent u j := by
        cases hmc : hasMC.getD u false with
        | true =>
          simp only [j, hmc, ↓reduceIte]
          exact ((hrem_inv u List.mem_cons_self).1 hmc).2
        | false =>
          simp only [j, hmc, Bool.false_eq_true, ↓reduceIte]
          exact IsTreeAnc.refl u
      have hjns_sub : ∀ x ∈ jns, x ∈ jns' := by
        intro x hx; cases hmc : hasMC.getD u false with
        | true => simp only [jns', hmc, ↓reduceIte]; exact hx
        | false =>
          simp only [jns', hmc, Bool.false_eq_true, ↓reduceIte]
          exact List.mem_cons_of_mem u hx
      have hjnd' : jns'.Nodup := by
        cases hmc : hasMC.getD u false with
        | true => simp only [jns', hmc, ↓reduceIte]; exact hjnd
        | false =>
          simp only [jns', hmc, Bool.false_eq_true, ↓reduceIte]
          exact List.nodup_cons.mpr ⟨fun hm => hu_notin_done (hjinv u hm).1, hjnd⟩
      have hjinv' : ∀ x ∈ jns', x ∈ done ++ [u] ∧ isMacroNode tin tout B x = true ∧
          ∀ w ∈ done ++ [u], IsTreeAnc parent x w → isMacroNode tin tout B w = true → w = x := by
        intro x hx
        have hcase : (x ∈ jns) ∨ (x = u ∧ hasMC.getD u false = false) := by
          cases hmc : hasMC.getD u false with
          | true => simp only [jns', hmc, ↓reduceIte] at hx; exact Or.inl hx
          | false =>
            simp only [jns', hmc, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at hx
            rcases hx with hxu | hxj
            · exact Or.inr ⟨hxu, rfl⟩
            · exact Or.inl hxj
        rcases hcase with hxj | ⟨hxu, hmc⟩
        · obtain ⟨hxd, hxmac, hxmax⟩ := hjinv x hxj
          refine ⟨List.mem_append_left [u] hxd, hxmac, fun w hw ha wmac => ?_⟩
          rw [List.mem_append, List.mem_singleton] at hw
          rcases hw with hwd | hwu
          · exact hxmax w hwd ha wmac
          · rw [hwu] at ha
            have htx : tin.getD u 0 < tin.getD x 0 := hord u List.mem_cons_self x hxd
            have hle := ((hanc x (hdoneN x hxd) u huN).mp ha).1
            omega
        · rw [hxu]
          refine ⟨List.mem_append_right done (List.mem_singleton_self u), hmac,
            fun w hw ha wmac => ?_⟩
          rw [List.mem_append, List.mem_singleton] at hw
          rcases hw with hwd | hwu
          · by_contra hwu_ne
            have hex_c : ∀ z, z < N → z ≠ u → IsTreeAnc parent u z →
                ∃ c, c < N ∧ c ≠ 0 ∧ parent.getD c 0 = u ∧ IsTreeAnc parent c z := by
              intro z hz hne hza
              induction hza with
              | refl => exact absurd rfl hne
              | @step z' hz' hp ihz =>
                by_cases hpu : parent.getD z' 0 = u
                · exact ⟨z', hz, hz', hpu, IsTreeAnc.refl z'⟩
                · obtain ⟨c, hc1, hc2, hc3, hc4⟩ := ihz (ht.2.2.1 z' hz hz').1 hpu
                  exact ⟨c, hc1, hc2, hc3, IsTreeAnc.step hz' hc4⟩
            obtain ⟨c, hcN, hc0, hcp, hca⟩ := hex_c w (hdoneN w hwd) hwu_ne ha
            have hc_mac : isMacroNode tin tout B c = true :=
              isMacroNode_of_isTreeAnc ht B hanc hsub_tout hcN (hdoneN w hwd) hca wmac
            have hc_tin : tin.getD u 0 < tin.getD c 0 := by
              have huc : IsTreeAnc parent u c := hcp ▸ IsTreeAnc.step hc0 (IsTreeAnc.refl _)
              have hle := ((hanc u huN c hcN).mp huc).1
              have hne_c : c ≠ u := by
                intro heq; rw [heq] at hcp hc0 hcN; have := (ht.2.2.1 u huN hc0).2
                rw [hcp] at this; omega
              have hne_t : tin.getD u 0 ≠ tin.getD c 0 :=
                fun h => hne_c (htin_ord u huN c hcN h).symm
              omega
            have hc_in_done : c ∈ done := by
              have hcm := hcov c hcN
              rw [List.mem_append, List.mem_cons] at hcm
              rcases hcm with hcd | hcu | hcr
              · exact hcd
              · rw [hcu] at hc_tin; omega
              · have := hpw_h c hcr; omega
            have hfalse := (hrem_inv u List.mem_cons_self).2 hmc c hc_in_done hc0 hcp
            exact absurd hc_mac (by simp [hfalse])
          · exact hwu
      by_cases hu0 : u = 0
      · simp only [hu0, ↓reduceIte]
        have hih := computeMacroJumpAux_spec ht B hanc htin_rng htin_ord hsub_tout rest
          (done ++ [u]) hasMC mj1 jns' (st + 1)
          (fun w hw => hremN w (List.mem_cons_of_mem u hw)) hdone'_N hcov' hdone'_ord hpw_t
          hhml (by simp [mj1, hmjl]) hjnd' hjinv'
          (fun x hx xmac => by
            rw [List.mem_append, List.mem_singleton] at hx
            rcases hx with hxd | hxu
            · have hxu : x ≠ u := fun heq => hu_notin_done (heq ▸ hxd)
              have hget : mj1.getD x 0 = mj.getD x 0 := by
                simp only [mj1, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hxu)]
              rw [hget]
              exact ⟨hjns_sub _ (hdone_inv x hxd xmac).1, (hdone_inv x hxd xmac).2⟩
            · rw [hxu]
              have hget : mj1.getD u 0 = j := by
                rw [show mj1 = mj.set u j from rfl, List.getD_eq_getElem?_getD,
                  List.getElem?_set_self (by omega), Option.getD_some]
              rw [hget]; exact ⟨hj_in, hj_anc⟩)
          (fun x hx => by
            have hxu : x ≠ u := fun heq => by
              have := hpw_h x hx; rw [heq] at this; omega
            have hget : mj1.getD x 0 = mj.getD x 0 := by
              simp only [mj1, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hxu)]
            obtain ⟨r1, r2⟩ := hrem_inv x (List.mem_cons_of_mem u hx)
            refine ⟨fun hmc => by rw [hget]; exact ⟨hjns_sub _ (r1 hmc).1, (r1 hmc).2⟩,
              fun hmc c hc hc0 hcp => ?_⟩
            rw [List.mem_append, List.mem_singleton] at hc
            rcases hc with hcd | hcu
            · exact r2 hmc c hcd hc0 hcp
            · rw [hcu] at hc0; exact absurd hu0 hc0)
        have happ0 : done ++ (0 :: rest) = (done ++ [u]) ++ rest := by rw [← hu0]; exact happ
        rw [happ0]; simp only [List.length_cons]
        exact ⟨hih.1, hih.2.1, hih.2.2.1, hih.2.2.2.1, by omega⟩
      · simp only [hu0, ↓reduceIte]
        set p := parent.getD u 0
        obtain ⟨hpN, hpd⟩ := ht.2.2.1 u huN hu0
        have hp_ne_u : p ≠ u := by
          intro heq; change parent.getD u 0 = u at heq; rw [heq] at hpd; omega
        have htin_pu : tin.getD p 0 < tin.getD u 0 := by
          have hpu := (hanc p hpN u huN).mp (IsTreeAnc.step hu0 (IsTreeAnc.refl p))
          have hne_t : tin.getD p 0 ≠ tin.getD u 0 := fun h => hp_ne_u (htin_ord p hpN u huN h)
          omega
        have hp_notin_done : p ∉ done := fun hm => by
          have := hord u List.mem_cons_self p hm; omega
        have hih := computeMacroJumpAux_spec ht B hanc htin_rng htin_ord hsub_tout rest
          (done ++ [u]) (hasMC.set p true) (mj1.set p j) jns' (st + 1)
          (fun w hw => hremN w (List.mem_cons_of_mem u hw)) hdone'_N hcov' hdone'_ord hpw_t
          (by simp [hhml]) (by simp [mj1, hmjl]) hjnd' hjinv'
          (fun x hx xmac => by
            rw [List.mem_append, List.mem_singleton] at hx
            rcases hx with hxd | hxu
            · have hxp : x ≠ p := fun heq => hp_notin_done (heq ▸ hxd)
              have hxu : x ≠ u := fun heq => hu_notin_done (heq ▸ hxd)
              have hget : (mj1.set p j).getD x 0 = mj.getD x 0 := by
                simp only [mj1, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hxp),
                  List.getElem?_set_ne (Ne.symm hxu)]
              rw [hget]
              exact ⟨hjns_sub _ (hdone_inv x hxd xmac).1, (hdone_inv x hxd xmac).2⟩
            · rw [hxu]
              have hget : (mj1.set p j).getD u 0 = j := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne hp_ne_u,
                  show mj1 = mj.set u j from rfl, List.getElem?_set_self (by omega),
                  Option.getD_some]
              rw [hget]; exact ⟨hj_in, hj_anc⟩)
          (fun x hx => by
            have hxu : x ≠ u := fun heq => by have := hpw_h x hx; rw [heq] at this; omega
            by_cases hxp : x = p
            · subst hxp
              have hset_t : (hasMC.set p true).getD p false = true := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega), Option.getD_some]
              have hset_j : (mj1.set p j).getD p 0 = j := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by simp [mj1]; omega),
                  Option.getD_some]
              refine ⟨fun _ => ?_, fun hf => Bool.noConfusion (hset_t.symm.trans hf)⟩
              rw [hset_j]
              exact ⟨hj_in, (IsTreeAnc.step hu0 (IsTreeAnc.refl p)).trans hj_anc⟩
            · have hget_mc : (hasMC.set p true).getD x false = hasMC.getD x false := by
                simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hxp)]
              have hget_mj : (mj1.set p j).getD x 0 = mj.getD x 0 := by
                simp only [mj1, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hxp),
                  List.getElem?_set_ne (Ne.symm hxu)]
              obtain ⟨r1, r2⟩ := hrem_inv x (List.mem_cons_of_mem u hx)
              rw [hget_mc, hget_mj]
              refine ⟨fun hmc => ⟨hjns_sub _ (r1 hmc).1, (r1 hmc).2⟩,
                fun hmc c hc hc0 hcp => ?_⟩
              rw [List.mem_append, List.mem_singleton] at hc
              rcases hc with hcd | rfl
              · exact r2 hmc c hcd hc0 hcp
              · exact absurd hcp.symm hxp)
        rw [happ]; simp only [List.length_cons]
        exact ⟨hih.1, hih.2.1, hih.2.2.1, hih.2.2.2.1, by omega⟩
    · simp only [hmac, Bool.false_eq_true, ↓reduceIte]
      have hih := computeMacroJumpAux_spec ht B hanc htin_rng htin_ord hsub_tout rest
        (done ++ [u]) hasMC mj jns (st + 1)
        (fun w hw => hremN w (List.mem_cons_of_mem u hw)) hdone'_N hcov' hdone'_ord hpw_t
        hhml hmjl hjnd
        (fun x hx => by
          obtain ⟨h1, h2, h3⟩ := hjinv x hx
          refine ⟨List.mem_append_left [u] h1, h2, fun w hw ha wmac => ?_⟩
          rw [List.mem_append, List.mem_singleton] at hw
          rcases hw with hwd | rfl
          · exact h3 w hwd ha wmac
          · exact absurd wmac (by simp [hmac]))
        (fun x hx xmac => by
          rw [List.mem_append, List.mem_singleton] at hx
          rcases hx with hxd | rfl
          · exact hdone_inv x hxd xmac
          · exact absurd xmac (by simp [hmac]))
        (fun x hx => by
          obtain ⟨r1, r2⟩ := hrem_inv x (List.mem_cons_of_mem u hx)
          refine ⟨r1, fun hmc c hc hc0 hcp => ?_⟩
          rw [List.mem_append, List.mem_singleton] at hc
          rcases hc with hcd | rfl
          · exact r2 hmc c hcd hc0 hcp
          · exact Bool.eq_false_iff.mpr hmac)
      rw [happ]; simp only [List.length_cons]
      exact ⟨hih.1, hih.2.1, hih.2.2.1, hih.2.2.2.1, by omega⟩

theorem height_parentAnc_ge {parent depth hArr : List ℕ}
    {edges : List TreeEdge} {edgeStart : List ℕ} {N : ℕ}
    (ht : ValidRootedTreeSlices parent depth edges edgeStart N)
    (hmon : ∀ v < N, v ≠ 0 → hArr.getD v 0 + 1 ≤ hArr.getD (parent.getD v 0) 0) :
    ∀ d u, u < N → d ≤ depth.getD u 0 →
      hArr.getD u 0 + d ≤ hArr.getD (parentAnc parent d u) 0
  | 0, _, _, _ => by simp [parentAnc]
  | d + 1, u, hu, hd => by
    have hu0 : u ≠ 0 := by intro h0; subst h0; have := ht.2.1; omega
    obtain ⟨hpN, hpd⟩ := ht.2.2.1 u hu hu0
    have h1 := hmon u hu hu0
    have ih := height_parentAnc_ge ht hmon d (parent.getD u 0) hpN (by omega)
    rw [parentAnc_succ]; omega

/-- Jump-node count bound: `jns.length * (Nat.log 2 N + 1) ≤ 4 * N` for all `N ≥ 1`. -/
theorem jumpNodes_table_bound {parent depth : List ℕ} {edges : List TreeEdge}
    {edgeStart : List ℕ} {N : ℕ}
    (ht : ValidRootedTreeSlices parent depth edges edgeStart N)
    {tin tout : List ℕ}
    (hanc : ∀ u < N, ∀ v < N,
      IsTreeAnc parent u v ↔ tin.getD u 0 ≤ tin.getD v 0 ∧ tin.getD v 0 < tout.getD u 0)
    (htin_rng : ∀ u < N, tin.getD u 0 < tout.getD u 0 ∧ tout.getD u 0 ≤ N)
    {jns : List ℕ} (hjnd : jns.Nodup)
    (hjinv : ∀ j ∈ jns, j < N ∧ isMacroNode tin tout (max 1 (Nat.log 2 N / 4)) j = true ∧
      ∀ w < N, IsTreeAnc parent j w →
        isMacroNode tin tout (max 1 (Nat.log 2 N / 4)) w = true → w = j) :
    jns.length * (Nat.log 2 N + 1) ≤ 4 * N := by
  have hN1 : 1 ≤ N := ht.1
  by_cases hle1 : jns.length ≤ 1
  · have h1 := log_add_one_le_four_mul N hN1
    have h2 : jns.length * (Nat.log 2 N + 1) ≤ 1 * (Nat.log 2 N + 1) :=
      Nat.mul_le_mul_right _ hle1
    omega
  · set B := max 1 (Nat.log 2 N / 4)
    have h0_not : 0 ∉ jns := by
      intro h0
      have hex : ∃ j ∈ jns, j ≠ 0 := by
        cases jns with
        | nil => simp at hle1
        | cons a rest =>
          cases rest with
          | nil => simp at hle1
          | cons b rest' =>
            by_cases ha : a = 0
            · have hb : b ≠ 0 := fun h => by
                have := (List.nodup_cons.mp hjnd).1; exact this (by simp [ha, h])
              exact ⟨b, List.mem_cons_of_mem a List.mem_cons_self, hb⟩
            · exact ⟨a, List.mem_cons_self, ha⟩
      obtain ⟨j, hj, hj0⟩ := hex
      have h0j :=
        root_isTreeAnc ht N j (hjinv j hj).1 (by have := ht.2.2.2.1 j (hjinv j hj).1; omega)
      exact hj0 ((hjinv 0 h0).2.2 j (hjinv j hj).1 h0j (hjinv j hj).2.1)
    have hsz : ∀ j ∈ jns, B + 1 ≤ tout.getD j 0 - tin.getD j 0 := by
      intro j hj
      have hj0 : j ≠ 0 := fun h => h0_not (h ▸ hj)
      have hm := (hjinv j hj).2.1
      simp only [isMacroNode, decide_eq_true_eq, hj0, false_or] at hm
      omega
    have hdisj : (jns.toFinset : Set ℕ).PairwiseDisjoint
        (fun j => Finset.Ico (tin.getD j 0) (tout.getD j 0)) := by
      intro j1 hj1 j2 hj2 hne
      rw [Finset.mem_coe, List.mem_toFinset] at hj1 hj2
      rw [Function.onFun, Finset.disjoint_left]
      intro t ht1 ht2
      rw [Finset.mem_Ico] at ht1 ht2
      rcases le_or_gt (tin.getD j1 0) (tin.getD j2 0) with hle | hlt
      · have hanc12 := (hanc j1 (hjinv j1 hj1).1 j2 (hjinv j2 hj2).1).mpr ⟨hle, by omega⟩
        exact hne ((hjinv j1 hj1).2.2 j2 (hjinv j2 hj2).1 hanc12 (hjinv j2 hj2).2.1).symm
      · have hanc21 := (hanc j2 (hjinv j2 hj2).1 j1 (hjinv j1 hj1).1).mpr ⟨by omega, by omega⟩
        exact hne ((hjinv j2 hj2).2.2 j1 (hjinv j1 hj1).1 hanc21 (hjinv j1 hj1).2.1)
    have hsub : jns.toFinset.biUnion (fun j => Finset.Ico (tin.getD j 0) (tout.getD j 0)) ⊆
        Finset.range N := by
      intro t ht_m
      rw [Finset.mem_biUnion] at ht_m
      obtain ⟨j, hj, ht_ico⟩ := ht_m
      rw [List.mem_toFinset] at hj
      rw [Finset.mem_Ico] at ht_ico
      rw [Finset.mem_range]
      have := (htin_rng j (hjinv j hj).1).2; omega
    have hcard_le : jns.length * (B + 1) ≤ N := by
      calc jns.length * (B + 1)
          = ∑ _j ∈ jns.toFinset, (B + 1) := by
            rw [Finset.sum_const_nat (fun _ _ => rfl), List.toFinset_card_of_nodup hjnd]
        _ ≤ ∑ j ∈ jns.toFinset, (Finset.Ico (tin.getD j 0) (tout.getD j 0)).card := by
            refine Finset.sum_le_sum fun j hj => ?_
            rw [Nat.card_Ico]; exact hsz j (List.mem_toFinset.mp hj)
        _ = (jns.toFinset.biUnion (fun j => Finset.Ico (tin.getD j 0) (tout.getD j 0))).card :=
            (Finset.card_biUnion hdisj).symm
        _ ≤ (Finset.range N).card := Finset.card_le_card hsub
        _ = N := Finset.card_range N
    have hlog := log_add_one_le_four_mul_succ N
    calc jns.length * (Nat.log 2 N + 1)
        ≤ jns.length * (4 * (B + 1)) := Nat.mul_le_mul_left _ hlog
      _ = 4 * (jns.length * (B + 1)) := by
        rw [← Nat.mul_assoc, Nat.mul_comm jns.length 4, Nat.mul_assoc]
      _ ≤ 4 * N := Nat.mul_le_mul_left 4 hcard_le

/-- Assign `jumpIdx[j] := idx` for the `idx`-th node `j` in `jns`. -/
def assignJumpIdxAux : List ℕ → ℕ → List ℕ → List ℕ
  | [], _, arr => arr
  | j :: rest, idx, arr => assignJumpIdxAux rest (idx + 1) (arr.set j idx)

theorem assignJumpIdxAux_spec (N : ℕ) :
    ∀ jns idx arr, jns.Nodup → (∀ j ∈ jns, j < N) → arr.length = N →
      (assignJumpIdxAux jns idx arr).length = N ∧
      (∀ k (hk : k < jns.length), (assignJumpIdxAux jns idx arr).getD jns[k] 0 = idx + k) ∧
      (∀ x, x ∉ jns → (assignJumpIdxAux jns idx arr).getD x 0 = arr.getD x 0)
  | [], _, arr, _, _, hl => ⟨hl, fun _ hk => by simp at hk, fun _ _ => rfl⟩
  | j :: rest, idx, arr, hnd, hlt, hl => by
    obtain ⟨hj_notin, hrest_nd⟩ := List.nodup_cons.mp hnd
    have hjN : j < N := hlt j List.mem_cons_self
    obtain ⟨hl', hget, hout⟩ := assignJumpIdxAux_spec N rest (idx + 1) (arr.set j idx) hrest_nd
      (fun x hx => hlt x (List.mem_cons_of_mem j hx)) (by simp [hl])
    refine ⟨hl', fun k hk => ?_, fun x hx => ?_⟩
    · cases k with
      | zero =>
        simp only [assignJumpIdxAux, List.getElem_cons_zero, Nat.add_zero]
        rw [hout j hj_notin, List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega),
          Option.getD_some]
      | succ k' =>
        simp only [assignJumpIdxAux, List.getElem_cons_succ]
        rw [hget k' (by simpa using hk)]; omega
    · rw [List.mem_cons, not_or] at hx
      simp only [assignJumpIdxAux]
      rw [hout x hx.2, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hx.1),
        ← List.getD_eq_getElem?_getD]

/-- Build one jump-pointer row `[parent^[2^0] j, parent^[2^1] j, ..., parent^[2^logN] j]`
using `O(1)` extended-ladder lookups (`logN + 1` steps). -/
def buildJumpRowAux (depth ladNodes ladStart ladTopDepth : List ℕ) :
    ℕ → ℕ → ℕ → List ℕ → List ℕ
  | 0, _, _, acc => acc.reverse
  | rem + 1, r, w, acc =>
    let nextW :=
      if 2 ^ r ≤ depth.getD w 0 then ladderLookup depth ladNodes ladStart ladTopDepth w (2 ^ r)
      else 0
    buildJumpRowAux depth ladNodes ladStart ladTopDepth rem (r + 1) nextW (nextW :: acc)

/-- Jump-pointer row of length `logN + 1` for jump node `j`. -/
def buildJumpRow (parent depth ladNodes ladStart ladTopDepth : List ℕ) (logN j : ℕ) : List ℕ :=
  let w0 := if 1 ≤ depth.getD j 0 then parent.getD j 0 else 0
  buildJumpRowAux depth ladNodes ladStart ladTopDepth logN 0 w0 [w0]

theorem buildJumpRowAux_spec {parent depth hArr ladNodes ladStart ladTopDepth : List ℕ}
    {edges : List TreeEdge} {edgeStart : List ℕ} {N : ℕ}
    (ht : ValidRootedTreeSlices parent depth edges edgeStart N)
    (hge1 : ∀ u < N, 1 ≤ hArr.getD u 0)
    (hmon : ∀ v < N, v ≠ 0 → hArr.getD v 0 + 1 ≤ hArr.getD (parent.getD v 0) 0)
    (hlad : ∀ x < N,
      (ladTopDepth.getD x 0 = 0 ∨ hArr.getD x 0 ≤ depth.getD x 0 - ladTopDepth.getD x 0) ∧
      ladTopDepth.getD x 0 ≤ depth.getD x 0 ∧
      ∀ d ≤ depth.getD x 0 - ladTopDepth.getD x 0,
        ladderLookup depth ladNodes ladStart ladTopDepth x d = parentAnc parent d x)
    {j : ℕ} (hjN : j < N) :
    ∀ rem r w acc,
      acc.length = r + 1 →
      (2 ^ r ≤ depth.getD j 0 → w = parentAnc parent (2 ^ r) j) →
      (∀ k ≤ r, 2 ^ k ≤ depth.getD j 0 → acc.reverse.getD k 0 = parentAnc parent (2 ^ k) j) →
      let row := buildJumpRowAux depth ladNodes ladStart ladTopDepth rem r w acc
      row.length = r + rem + 1 ∧
      (∀ k ≤ r + rem, 2 ^ k ≤ depth.getD j 0 → row.getD k 0 = parentAnc parent (2 ^ k) j)
  | 0, r, _, acc, hlen, _, hacc => ⟨by simp [buildJumpRowAux, hlen], hacc⟩
  | rem + 1, r, w, acc, hlen, hw, hacc => by
    dsimp only [buildJumpRowAux]
    set nextW := if 2 ^ r ≤ depth.getD w 0 then
      ladderLookup depth ladNodes ladStart ladTopDepth w (2 ^ r) else 0
    have hnextW : 2 ^ (r + 1) ≤ depth.getD j 0 → nextW = parentAnc parent (2 ^ (r + 1)) j := by
      intro hle
      have hle_r : 2 ^ r ≤ depth.getD j 0 := by
        have : 2 ^ r ≤ 2 ^ (r + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ r)
        omega
      have hw_eq := hw hle_r
      obtain ⟨hwN, hwd, _⟩ := parentAnc_lt_and_depth ht (2 ^ r) j hjN hle_r
      rw [← hw_eq] at hwN hwd
      have hpow2 : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by rw [Nat.pow_succ]; omega
      have hwr : 2 ^ r ≤ depth.getD w 0 := by omega
      simp only [nextW, hwr, ↓reduceIte]
      -- Height of `w = parentAnc (2^r) j` is ≥ `2^r + 1 > 2^r`!
      have hht_w : 2 ^ r + 1 ≤ hArr.getD w 0 := by
        rw [hw_eq]
        have := height_parentAnc_ge ht hmon (2 ^ r) j hjN hle_r
        have := hge1 j hjN
        omega
      obtain ⟨hl1, hl2, hl3⟩ := hlad w hwN
      have hd_ok : 2 ^ r ≤ depth.getD w 0 - ladTopDepth.getD w 0 := by
        rcases hl1 with h0 | hle_h <;> omega
      rw [hl3 (2 ^ r) hd_ok, hw_eq, ← parentAnc_add, hpow2]
    have hacc' : ∀ k ≤ r + 1, 2 ^ k ≤ depth.getD j 0 →
        (nextW :: acc).reverse.getD k 0 = parentAnc parent (2 ^ k) j := by
      intro k hk hle
      rw [List.reverse_cons]
      rcases Nat.lt_or_eq_of_le hk with hlt | rfl
      · rw [List.getD_eq_getElem?_getD,
          List.getElem?_append_left (by rw [List.length_reverse, hlen]; omega),
          ← List.getD_eq_getElem?_getD]
        exact hacc k (by omega) hle
      · rw [List.getD_eq_getElem?_getD,
          List.getElem?_append_right (by rw [List.length_reverse, hlen]),
          List.length_reverse, hlen, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
        exact hnextW hle
    have ih := buildJumpRowAux_spec ht hge1 hmon hlad hjN rem (r + 1) nextW (nextW :: acc)
      (by simp [hlen]) hnextW hacc'
    refine ⟨by omega, fun k hk hle => ih.2 k (by omega) hle⟩

theorem buildJumpRow_spec {parent depth hArr ladNodes ladStart ladTopDepth : List ℕ}
    {edges : List TreeEdge} {edgeStart : List ℕ} {N : ℕ}
    (ht : ValidRootedTreeSlices parent depth edges edgeStart N)
    (hge1 : ∀ u < N, 1 ≤ hArr.getD u 0)
    (hmon : ∀ v < N, v ≠ 0 → hArr.getD v 0 + 1 ≤ hArr.getD (parent.getD v 0) 0)
    (hlad : ∀ x < N,
      (ladTopDepth.getD x 0 = 0 ∨ hArr.getD x 0 ≤ depth.getD x 0 - ladTopDepth.getD x 0) ∧
      ladTopDepth.getD x 0 ≤ depth.getD x 0 ∧
      ∀ d ≤ depth.getD x 0 - ladTopDepth.getD x 0,
        ladderLookup depth ladNodes ladStart ladTopDepth x d = parentAnc parent d x)
    (logN : ℕ) {j : ℕ} (hjN : j < N) :
    let row := buildJumpRow parent depth ladNodes ladStart ladTopDepth logN j
    row.length = logN + 1 ∧
    (∀ k ≤ logN, 2 ^ k ≤ depth.getD j 0 → row.getD k 0 = parentAnc parent (2 ^ k) j) := by
  have hres := buildJumpRowAux_spec ht hge1 hmon hlad hjN logN 0
    (if 1 ≤ depth.getD j 0 then parent.getD j 0 else 0)
    [if 1 ≤ depth.getD j 0 then parent.getD j 0 else 0] rfl
    (fun hle => by simp only [Nat.pow_zero] at hle ⊢; simp only [hle, ↓reduceIte]; rfl)
    (fun k hk hle => by
      have hk0 : k = 0 := by omega
      subst hk0; simp only [Nat.pow_zero] at hle ⊢; simp only [hle, ↓reduceIte]; rfl)
  simpa [buildJumpRow] using hres

/-- Properties of `et.order.reverse` derived from `computeEulerTour_spec`. -/
theorem euler_reverse_props {parent depth : List ℕ} {edges : List TreeEdge}
    {edgeStart : List ℕ} {N : ℕ}
    (ht : ValidRootedTreeSlices parent depth edges edgeStart N) :
    let et := computeEulerTour edges edgeStart N
    (∀ u < N, ∀ v < N, et.tin.getD u 0 = et.tin.getD v 0 → u = v) ∧
    (∀ u < N, ∀ v < N, IsTreeAnc parent u v → et.tout.getD v 0 ≤ et.tout.getD u 0) ∧
    et.order.reverse.Pairwise (fun a b => et.tin.getD b 0 < et.tin.getD a 0) := by
  have he := computeEulerTour_spec ht
  rcases het : computeEulerTour edges edgeStart N with ⟨ord, tin, tout, st⟩
  rw [het] at he; dsimp only at he ⊢
  obtain ⟨hl, hnd, hmem, htl, hol, hrng, hidx, hanc, _⟩ := he
  have hinj : ∀ u < N, ∀ v < N, tin.getD u 0 = tin.getD v 0 → u = v := by
    intro u hu v hv heq
    have huv := (hanc u hu v hv).mpr ⟨by omega, by have := (hrng u hu).1; omega⟩
    have hvu := (hanc v hv u hu).mpr ⟨by omega, by have := (hrng v hv).1; omega⟩
    by_contra hne
    have h1 := (depth_le_of_isTreeAnc ht hv huv).2 hne
    have h2 := (depth_le_of_isTreeAnc ht hu hvu).2 (Ne.symm hne)
    omega
  have htout : ∀ u < N, ∀ v < N, IsTreeAnc parent u v → tout.getD v 0 ≤ tout.getD u 0 := by
    intro u hu v hv ha
    have hv_r := hrng v hv
    set t := tout.getD v 0 - 1
    have htN : t < N := by omega
    set w := ord.getD t 0
    have hwN : w < N := (hmem w).mp (by
      rw [show w = ord[t]'(by omega) by
        rw [show w = ord.getD t 0 from rfl, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by omega), Option.getD_some]]
      exact List.getElem_mem _)
    have htw : tin.getD w 0 = t := hidx t htN
    have hvw : IsTreeAnc parent v w := (hanc v hv w hwN).mpr ⟨by omega, by omega⟩
    have huw : IsTreeAnc parent u w := ha.trans hvw
    have hlt := ((hanc u hu w hwN).mp huw).2
    omega
  have hpw : ord.reverse.Pairwise (fun a b => tin.getD b 0 < tin.getD a 0) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    rw [List.length_reverse] at hi hj
    rw [List.getElem_reverse, List.getElem_reverse]
    have h1 : tin.getD ord[ord.length - 1 - i] 0 = ord.length - 1 - i := by
      set k := ord.length - 1 - i
      have hk_lt : k < ord.length := by omega
      have hord_k : ord.getD k 0 = ord[k]'hk_lt := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk_lt, Option.getD_some]
      rw [← hord_k]
      exact hidx k (by rw [← hl]; exact hk_lt)
    have h2 : tin.getD ord[ord.length - 1 - j] 0 = ord.length - 1 - j := by
      set k := ord.length - 1 - j
      have hk_lt : k < ord.length := by omega
      have hord_k : ord.getD k 0 = ord[k]'hk_lt := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk_lt, Option.getD_some]
      rw [← hord_k]
      exact hidx k (by rw [← hl]; exact hk_lt)
    rw [h1, h2]; omega
  exact ⟨hinj, htout, hpw⟩

end LevelAncestor

end

end Papers.arxiv_2106_01595

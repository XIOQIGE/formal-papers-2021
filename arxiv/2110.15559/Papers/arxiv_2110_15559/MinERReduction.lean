module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changyong Hu, Vijay K. Garg, "Minimal Envy
   Matchings in the Hospitals/Residents Problem with Lower Quotas", arXiv:2110.15559,
   https://arxiv.org/abs/2110.15559. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_15559.MinEPReduction

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Minimum-Envy-Resident HRLQ Reduction from CLIQUE (Section 4)

Combinatorial reduction from CLIQUE to Min-ER HRLQ and proofs of Lemmas 4–5 (`lem:yes-er`,
`lem:no-er`) in Section 4 of Changyong Hu and Vijay K. Garg, *"Minimal Envy Matchings in the
Hospitals/Residents Problem with Lower Quotas"* (`arXiv:2110.15559`, `main.tex:254-303`).

## Main definitions

- `Papers.arxiv_2110_15559.IsEdgeListClique`: `K`-clique predicate on a valid undirected edge
  list `(n, edges)`.
- `Papers.arxiv_2110_15559.erRawInstance`, `Papers.arxiv_2110_15559.erInstance`: the HRLQ
  instance constructed from `(n, edges, K)` with `t = n + 1`, residents `C ∪ F ∪ E'`, hospitals
  `V ∪ {x}`, quotas `[1, 1]` on `V`, and quota `[m * t, m * t]` on `x` (`main.tex:263-284`).

## Main results

- `Papers.arxiv_2110_15559.erRawInstance_isValid`: well-formedness of `erRawInstance`.
- `Papers.arxiv_2110_15559.lemma_yes_er`: **Lemma 4** (`lem:yes-er`, `main.tex:286-291`): if
  `(n, edges)` has a `K`-clique, then `erInstance` admits a feasible matching with at most
  `(m - Nat.choose K 2) * (n + 1) + n` envy-residents.
- `Papers.arxiv_2110_15559.lemma_no_er_int`, `Papers.arxiv_2110_15559.lemma_no_er`:
  **Lemma 5** (`lem:no-er`, `main.tex:293-300`): if `(n, edges)` has no `K`-clique, then every
  feasible matching of `erInstance` has at least `(m - Nat.choose K 2 + 1) * (n + 1)`
  envy-residents.
-/

public section

namespace Papers.arxiv_2110_15559

open Cslib.Algorithms.Lean.StableMatching

/-! ### 1. Cliques on Valid Undirected Edge Lists -/

/-- A subset `Vc ⊆ Fin n` is a clique of `(n, edges)` if every pair of distinct vertices `u < v`
in `Vc` appears as `(u.1, v.1) ∈ edges`. -/
@[expose] def IsEdgeListClique {n : ℕ} (edges : List (ℕ × ℕ)) (Vc : Finset (Fin n)) : Prop :=
  ∀ u ∈ Vc, ∀ v ∈ Vc, u.1 < v.1 → (u.1, v.1) ∈ edges

/-! ### 2. Index Layout and Preference Construction (`main.tex:263-284`) -/

/-- Multiplicity parameter `t = n + 1` (`main.tex:263`). -/
abbrev erCopyCount (n : ℕ) : ℕ := n + 1

/-- Exact arithmetic identity `erCopyCount n = n + 1`. -/
theorem erCopyCount_eq_succ (n : ℕ) : erCopyCount n = n + 1 := rfl

/-- Index of edge-copy resident `e^k_{i,j}` in `E'` (`e < m`, `k < t`). -/
abbrev erResE (n t e k : ℕ) : ℕ := n + e * t + k

/-- `erResE` is strictly less than `n + m * t` when `e < m` and `k < t`. -/
theorem erResE_lt {n t m e k : ℕ} (he : e < m) (hk : k < t) :
    erResE n t e k < n + m * t := by
  unfold erResE
  have h1 : (e + 1) * t ≤ m * t := Nat.mul_le_mul_right t (Nat.succ_le_of_lt he)
  nlinarith

/-- `erResE` is injective in `(e, k)` for `k < t`. -/
theorem erResE_inj {n t e₁ k₁ e₂ k₂ : ℕ} (hk₁ : k₁ < t) (hk₂ : k₂ < t)
    (h : erResE n t e₁ k₁ = erResE n t e₂ k₂) : e₁ = e₂ ∧ k₁ = k₂ := by
  unfold erResE at h
  have ht : 0 < t := by omega
  have hmul : e₁ * t + k₁ = e₂ * t + k₂ := by omega
  have he : e₁ = e₂ := by
    have hq := congrArg (· / t) hmul
    rw [Nat.mul_comm e₁ t, Nat.mul_comm e₂ t] at hq
    rw [Nat.mul_add_div ht, Nat.mul_add_div ht, Nat.div_eq_of_lt hk₁, Nat.div_eq_of_lt hk₂] at hq
    omega
  exact ⟨he, by rw [he] at hmul; omega⟩

/-- Residents in `E'` acceptable to vertex hospital `v` (`[[E'_v]]` in `main.tex:281, 284`). -/
@[expose] def erIncidentE (n : ℕ) (edges : List (ℕ × ℕ)) (t v : ℕ) : List ℕ :=
  edges.zipIdx.flatMap fun p ↦
    if p.1.1 = v ∨ p.1.2 = v then (List.range t).map (fun k ↦ erResE n t p.2 k) else []

/-- Preference list of vertex hospital `v`: `[[C]] [[E'_v]] [[F]]` (`main.tex:281`). -/
@[expose] def erHospPrefV (n : ℕ) (edges : List (ℕ × ℕ)) (K v : ℕ) : List ℕ :=
  List.range K ++ erIncidentE n edges (erCopyCount n) v ++ (List.range (n - K)).map (K + ·)

/-- All resident preference lists of the CLIQUE reduction (`main.tex:277-279`). -/
@[expose] def erResPrefs (n : ℕ) (edges : List (ℕ × ℕ)) : List (List ℕ) :=
  let t := erCopyCount n
  List.replicate n (List.range n) ++
    edges.flatMap fun edge ↦ List.replicate t [edge.1, edge.2, n]

/-- All hospital preference lists of the CLIQUE reduction (`main.tex:281-282`). -/
@[expose] def erHospPrefs (n : ℕ) (edges : List (ℕ × ℕ)) (K : ℕ) : List (List ℕ) :=
  let t := erCopyCount n
  (List.range n).map (erHospPrefV n edges K) ++ [(List.range (edges.length * t)).map (n + ·)]

/-- The raw HRLQ instance constructed from `(n, edges, K)` (`main.tex:263-284`). -/
@[expose] def erRawInstance (n : ℕ) (edges : List (ℕ × ℕ)) (K : ℕ) : RawHRLQInstance :=
  let t := erCopyCount n
  let mt := edges.length * t
  { numResidents := n + mt
    numHospitals := n + 1
    resPrefs := erResPrefs n edges
    hospPrefs := erHospPrefs n edges K
    lowers := List.replicate n 1 ++ [mt]
    uppers := List.replicate n 1 ++ [mt] }

/-! ### 3. List Indexing and Validity Helpers -/

private lemma length_flatMap_const_er {α β : Type*} (xs : List α) (f : α → List β) (c : ℕ)
    (h : ∀ x ∈ xs, (f x).length = c) : (xs.flatMap f).length = xs.length * c := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons,
      h x List.mem_cons_self, ih fun y hy ↦ h y (List.mem_cons_of_mem x hy)]
    ring

private lemma getElem_flatMap_const_er {α β : Type*} (xs : List α) (f : α → List β) (c : ℕ)
    (hf : ∀ x ∈ xs, (f x).length = c) (i j : ℕ) (hi : i < xs.length) (hj : j < c)
    (hlt : i * c + j < (xs.flatMap f).length) :
    (xs.flatMap f)[i * c + j]'hlt =
      (f (xs[i]'hi))[j]'(by rw [hf _ (List.getElem_mem hi)]; exact hj) := by
  induction xs generalizing i with
  | nil => exact absurd hi (Nat.not_lt_zero _)
  | cons x xs ih =>
    cases i with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.flatMap_cons, List.getElem_cons_zero]
      rw [List.getElem_append_left (by rw [hf x List.mem_cons_self]; exact hj)]
    | succ i =>
      simp only [List.flatMap_cons, List.getElem_cons_succ]
      have hfx : (f x).length = c := hf x List.mem_cons_self
      have hge : (f x).length ≤ (i + 1) * c + j := by rw [hfx]; nlinarith
      rw [List.getElem_append_right hge]
      have hidx : (i + 1) * c + j - (f x).length = i * c + j := by
        rw [hfx, Nat.add_mul, Nat.one_mul]; omega
      simp_rw [hidx]
      exact ih (fun y hy ↦ hf y (List.mem_cons_of_mem x hy)) i (Nat.lt_of_succ_lt_succ hi)
        (by rw [length_flatMap_const_er xs f c (fun y hy ↦ hf y (List.mem_cons_of_mem x hy))]
            have hi' : i < xs.length := Nat.lt_of_succ_lt_succ hi
            nlinarith)

private lemma length_erResPrefs (n : ℕ) (edges : List (ℕ × ℕ)) :
    (erResPrefs n edges).length = n + edges.length * erCopyCount n := by
  unfold erResPrefs
  rw [List.length_append, List.length_replicate,
    length_flatMap_const_er _ _ (erCopyCount n) (fun _ _ ↦ List.length_replicate)]

private lemma length_erHospPrefs (n : ℕ) (edges : List (ℕ × ℕ)) (K : ℕ) :
    (erHospPrefs n edges K).length = n + 1 := by
  unfold erHospPrefs
  simp

private lemma getElem_erResPrefs_lt {n : ℕ} {edges : List (ℕ × ℕ)} {r : ℕ} (hr : r < n)
    (hlt : r < (erResPrefs n edges).length) :
    (erResPrefs n edges)[r]'hlt = List.range n := by
  dsimp only [erResPrefs] at hlt ⊢
  rw [List.getElem_append_left (by simp [hr]), List.getElem_replicate]

private lemma getElem_erResPrefs_E {n : ℕ} {edges : List (ℕ × ℕ)} {e k : ℕ}
    (he : e < edges.length) (hk : k < erCopyCount n)
    (hlt : erResE n (erCopyCount n) e k < (erResPrefs n edges).length) :
    (erResPrefs n edges)[erResE n (erCopyCount n) e k]'hlt =
      [(edges[e]'he).1, (edges[e]'he).2, n] := by
  let t := erCopyCount n
  dsimp only [erResPrefs] at hlt ⊢
  have hge : (List.replicate n (List.range n)).length ≤ erResE n t e k := by
    simp only [List.length_replicate, erResE]; omega
  rw [List.getElem_append_right hge]
  have hsub : erResE n t e k - (List.replicate n (List.range n)).length = e * t + k := by
    simp only [erResE, List.length_replicate]
    omega
  simp_rw [hsub]
  rw [getElem_flatMap_const_er _ _ t (fun _ _ ↦ List.length_replicate) e k he hk,
    List.getElem_replicate]

private lemma getElem_erHospPrefs_V {n K : ℕ} {edges : List (ℕ × ℕ)} {v : ℕ} (hv : v < n)
    (hlt : v < (erHospPrefs n edges K).length) :
    (erHospPrefs n edges K)[v]'hlt = erHospPrefV n edges K v := by
  dsimp only [erHospPrefs] at hlt ⊢
  rw [List.getElem_append_left (by simp [hv])]
  simp [List.getElem_map, List.getElem_range]

private lemma getElem_erHospPrefs_x {n K : ℕ} {edges : List (ℕ × ℕ)}
    (hlt : n < (erHospPrefs n edges K).length) :
    (erHospPrefs n edges K)[n]'hlt = (List.range (edges.length * erCopyCount n)).map (n + ·) := by
  dsimp only [erHospPrefs] at hlt ⊢
  rw [List.getElem_append_right (by simp)]
  simp

private lemma decode_erResE {n t m r : ℕ} (ht : 0 < t) (hr_ge : n ≤ r) (hr_lt : r < n + m * t) :
    ∃ e k, e < m ∧ k < t ∧ r = erResE n t e k := by
  refine ⟨(r - n) / t, (r - n) % t, (Nat.div_lt_iff_lt_mul ht).2 (by omega), Nat.mod_lt _ ht, ?_⟩
  unfold erResE
  have := Nat.div_add_mod (r - n) t
  rw [Nat.mul_comm] at this
  omega

private lemma mem_erIncidentE_iff {n : ℕ} {edges : List (ℕ × ℕ)} {t v r : ℕ} :
    r ∈ erIncidentE n edges t v ↔
      ∃ (e : ℕ) (he : e < edges.length) (k : ℕ), k < t ∧
        ((edges[e]'he).1 = v ∨ (edges[e]'he).2 = v) ∧ r = erResE n t e k := by
  unfold erIncidentE
  simp only [List.mem_flatMap, List.mem_zipIdx_iff_getElem?]
  constructor
  · rintro ⟨⟨edge, e⟩, hget, hmem⟩
    have ⟨he, hedge⟩ := List.getElem?_eq_some_iff.1 hget
    dsimp only at he hedge hmem
    subst hedge
    split_ifs at hmem with hor
    · simp only [List.mem_map, List.mem_range] at hmem
      rcases hmem with ⟨k, hk, rfl⟩
      exact ⟨e, he, k, hk, hor, rfl⟩
    · simp at hmem
  · rintro ⟨e, he, k, hk, hor, rfl⟩
    refine ⟨(edges[e]'he, e), by simp [List.getElem?_eq_getElem he], ?_⟩
    simp only [hor, ↓reduceIte, List.mem_map, List.mem_range]
    exact ⟨k, hk, rfl⟩

private lemma erIncidentE_nodup (n : ℕ) (edges : List (ℕ × ℕ)) (t v : ℕ) :
    (erIncidentE n edges t v).Nodup := by
  unfold erIncidentE
  rw [List.nodup_flatMap]
  refine ⟨?_, ?_⟩
  · intro ⟨edge, e⟩ _
    split_ifs
    · refine List.nodup_range.map fun a b hab ↦ ?_
      unfold erResE at hab
      omega
    · exact List.nodup_nil
  · have hnodup_zip : edges.zipIdx.Nodup := by
      have hmap : edges.zipIdx.map Prod.snd = List.range edges.length := by
        refine List.ext_getElem (by simp) fun i h₁ h₂ ↦ by simp
      exact List.Nodup.of_map Prod.snd (hmap ▸ List.nodup_range)
    refine hnodup_zip.imp_of_mem ?_
    intro ⟨edge₁, e₁⟩ ⟨edge₂, e₂⟩ h₁ h₂ hne x hx₁ hx₂
    have he_ne : e₁ ≠ e₂ := by
      intro heq
      subst heq
      rw [List.mem_zipIdx_iff_getElem?] at h₁ h₂
      exact hne (Prod.ext (Option.some.inj (h₁.symm.trans h₂)) rfl)
    dsimp only at hx₁ hx₂
    split_ifs at hx₁ hx₂
    · simp only [List.mem_map, List.mem_range] at hx₁ hx₂
      rcases hx₁ with ⟨k₁, hk₁, rfl⟩
      rcases hx₂ with ⟨k₂, hk₂, hEq⟩
      exact he_ne (erResE_inj hk₂ hk₁ hEq).1.symm
    · simp at hx₂
    · simp at hx₁
    · simp at hx₁

private lemma idxOf_map_fin_val_er {N : ℕ} (xs : List (Fin N)) (x : Fin N) :
    (xs.map Fin.val).idxOf x.1 = xs.idxOf x := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.map_cons, List.idxOf_cons]
    by_cases h : y = x
    · subst h; simp
    · have h' : y.1 ≠ x.1 := fun heq ↦ h (Fin.ext heq)
      simp [beq_iff_eq, h, h', ih]

private lemma resRank_some_eq_raw_er {raw : RawHRLQInstance} (hv : raw.IsValid)
    (r : Fin raw.numResidents) (h : Fin raw.numHospitals) :
    (raw.toHRLQInstance hv).resRank r (some h) =
      (raw.resPrefs[r.1]'(by rw [hv.len_resPrefs]; exact r.2)).idxOf h.1 := by
  rw [ManyToOneInstance.resRank_some, ← idxOf_map_fin_val_er, raw.map_val_resPref hv r]

private lemma hospRank_eq_raw_er {raw : RawHRLQInstance} (hv : raw.IsValid)
    (h : Fin raw.numHospitals) (r : Fin raw.numResidents) :
    (raw.toHRLQInstance hv).hospRank h r =
      (raw.hospPrefs[h.1]'(by rw [hv.len_hospPrefs]; exact h.2)).idxOf r.1 := by
  rw [ManyToOneInstance.hospRank, ← idxOf_map_fin_val_er, raw.map_val_hospPref hv h]

/-- Validity of `erRawInstance n edges K` whenever `edges` is a valid undirected edge list on `n`
vertices and `K ≤ n`. -/
theorem erRawInstance_isValid {n K : ℕ} {edges : List (ℕ × ℕ)}
    (hedges : ValidUndirectedEdges n edges) (hK : K ≤ n) :
    (erRawInstance n edges K).IsValid := by
  let t := erCopyCount n
  let m := edges.length
  have ht_pos : 0 < t := by dsimp only [t, erCopyCount]; omega
  have hlenR : (erRawInstance n edges K).resPrefs.length = n + m * t := length_erResPrefs n edges
  have hlenH : (erRawInstance n edges K).hospPrefs.length = n + 1 := length_erHospPrefs n edges K
  have hlenL : (erRawInstance n edges K).lowers.length = n + 1 := by simp [erRawInstance]
  have hlenU : (erRawInstance n edges K).uppers.length = n + 1 := by simp [erRawInstance]
  refine
    { len_resPrefs := hlenR
      len_hospPrefs := hlenH
      len_lowers := hlenL
      len_uppers := hlenU
      resPrefs_lt := ?_
      hospPrefs_lt := ?_
      resPrefs_nodup := ?_
      hospPrefs_nodup := ?_
      mutual_accept := ?_
      lower_le_upper := ?_ }
  · intro r hr h hh
    have hr' : r < n + m * t := hr
    have hh' : h ∈ (erResPrefs n edges)[r]'(by rw [length_erResPrefs]; exact hr') := hh
    change h < n + 1
    by_cases hrn : r < n
    · rw [getElem_erResPrefs_lt hrn, List.mem_range] at hh'
      omega
    · obtain ⟨e, k, he, hk, rfl⟩ := decode_erResE ht_pos (by omega) hr'
      have hedge := hedges.2 (edges[e]'he) (List.getElem_mem he)
      rw [getElem_erResPrefs_E he hk] at hh'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hh'
      omega
  · intro h hh r hr
    have hh' : h < n + 1 := hh
    have hr' : r ∈ (erHospPrefs n edges K)[h]'(by rw [length_erHospPrefs]; exact hh') := hr
    change r < n + m * t
    by_cases hhn : h < n
    · rw [getElem_erHospPrefs_V hhn] at hr'
      unfold erHospPrefV at hr'
      simp only [List.mem_append, List.mem_range, List.mem_map] at hr'
      rcases hr' with (hC | hE) | ⟨f, hf, rfl⟩
      · omega
      · rw [mem_erIncidentE_iff] at hE
        rcases hE with ⟨e, he, k, hk, _, rfl⟩
        exact erResE_lt he hk
      · omega
    · have hh_eq : h = n := by omega
      subst hh_eq
      rw [getElem_erHospPrefs_x] at hr'
      simp only [List.mem_map, List.mem_range] at hr'
      rcases hr' with ⟨i, hi, rfl⟩
      dsimp only [m, t]
      omega
  · intro r hr
    have hr' : r < n + m * t := hr
    change ((erResPrefs n edges)[r]'(by rw [length_erResPrefs]; exact hr')).Nodup
    by_cases hrn : r < n
    · rw [getElem_erResPrefs_lt hrn]
      exact List.nodup_range
    · obtain ⟨e, k, he, hk, rfl⟩ := decode_erResE ht_pos (by omega) hr'
      have hedge := hedges.2 (edges[e]'he) (List.getElem_mem he)
      rw [getElem_erResPrefs_E he hk]
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, and_true, not_false_eq_true]
      omega
  · intro h hh
    have hh' : h < n + 1 := hh
    change ((erHospPrefs n edges K)[h]'(by rw [length_erHospPrefs]; exact hh')).Nodup
    by_cases hhn : h < n
    · rw [getElem_erHospPrefs_V hhn]
      unfold erHospPrefV
      rw [List.nodup_append, List.nodup_append]
      refine ⟨⟨List.nodup_range, erIncidentE_nodup n edges t h, ?_⟩, ?_, ?_⟩
      · intro x hx y hy hxy
        subst hxy
        rw [List.mem_range] at hx
        rw [mem_erIncidentE_iff] at hy
        rcases hy with ⟨_, _, _, _, _, hEq⟩
        unfold erResE at hEq; omega
      · exact List.nodup_range.map fun a b hab ↦ by omega
      · intro x hx y hy hxy
        subst hxy
        simp only [List.mem_map, List.mem_range] at hy
        rcases hy with ⟨f, hf, rfl⟩
        rw [List.mem_append] at hx
        rcases hx with hC | hE
        · rw [List.mem_range] at hC; omega
        · rw [mem_erIncidentE_iff] at hE
          rcases hE with ⟨_, _, _, _, _, hEq⟩
          unfold erResE at hEq; omega
    · have hh_eq : h = n := by omega
      subst hh_eq
      rw [getElem_erHospPrefs_x]
      exact List.nodup_range.map fun a b hab ↦ by omega
  · intro r hr h hh
    have hr' : r < n + m * t := hr
    have hh' : h < n + 1 := hh
    change (h ∈ (erResPrefs n edges)[r]'(by rw [length_erResPrefs]; exact hr')) ↔
      (r ∈ (erHospPrefs n edges K)[h]'(by rw [length_erHospPrefs]; exact hh'))
    by_cases hrn : r < n
    · by_cases hhn : h < n
      · rw [getElem_erResPrefs_lt hrn, getElem_erHospPrefs_V hhn]
        unfold erHospPrefV
        simp only [List.mem_range, List.mem_append, List.mem_map, hhn, true_iff]
        by_cases hrK : r < K
        · exact Or.inl (Or.inl hrK)
        · exact Or.inr ⟨r - K, by omega, by omega⟩
      · have hh_eq : h = n := by omega
        subst hh_eq
        rw [getElem_erResPrefs_lt hrn, getElem_erHospPrefs_x]
        simp only [List.mem_range, lt_self_iff_false, List.mem_map, false_iff, not_exists, not_and]
        intro i _ hEq
        omega
    · obtain ⟨e, k, he, hk, rfl⟩ := decode_erResE ht_pos (by omega) hr'
      by_cases hhn : h < n
      · rw [getElem_erResPrefs_E he hk, getElem_erHospPrefs_V hhn]
        unfold erHospPrefV
        have hnotC : erResE n t e k ∉ List.range K := by
          rw [List.mem_range]; unfold erResE; omega
        have hnotF : erResE n t e k ∉ (List.range (n - K)).map (K + ·) := by
          simp only [List.mem_map, List.mem_range]; rintro ⟨f, _, hEq⟩; unfold erResE at hEq; omega
        rw [List.mem_append, List.mem_append, or_iff_left hnotF, or_iff_right hnotC,
          mem_erIncidentE_iff]
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        constructor
        · intro hmem
          have hor : (edges[e]'he).1 = h ∨ (edges[e]'he).2 = h := by omega
          exact ⟨e, he, k, hk, hor, rfl⟩
        · rintro ⟨e', he', k', hk', hor, hEq⟩
          obtain ⟨rfl, rfl⟩ := erResE_inj hk hk' hEq
          omega
      · have hh_eq : h = n := by omega
        subst hh_eq
        rw [getElem_erResPrefs_E he hk, getElem_erHospPrefs_x]
        simp only [List.mem_cons, List.not_mem_nil, or_false, or_true, true_iff, List.mem_map,
          List.mem_range]
        refine ⟨e * t + k, ?_, by unfold erResE; omega⟩
        have h1 : (e + 1) * t ≤ m * t := Nat.mul_le_mul_right t (Nat.succ_le_of_lt he)
        dsimp only [m, t] at h1 hk ⊢
        nlinarith
  · intro h hh
    simp [erRawInstance]

/-- The HRLQ instance associated to `(n, edges, K)` in the CLIQUE reduction. -/
@[expose] def erInstance {n K : ℕ} {edges : List (ℕ × ℕ)}
    (hedges : ValidUndirectedEdges n edges) (hK : K ≤ n) :
    HRLQInstance (n + edges.length * erCopyCount n) (n + 1) :=
  (erRawInstance n edges K).toHRLQInstance (erRawInstance_isValid hedges hK)

/-! ### 4. Preference Rank Helpers and Feasible-Matching Structure -/

private lemma erInstance_resRank_some {n K : ℕ} {edges : List (ℕ × ℕ)}
    (hedges : ValidUndirectedEdges n edges) (hK : K ≤ n)
    (r : Fin (n + edges.length * erCopyCount n)) (h : Fin (n + 1)) :
    (erInstance hedges hK).resRank r (some h) =
      ((erResPrefs n edges)[r.1]'(by rw [length_erResPrefs]; exact r.2)).idxOf h.1 :=
  resRank_some_eq_raw_er (erRawInstance_isValid hedges hK) r h

private lemma erInstance_hospRank {n K : ℕ} {edges : List (ℕ × ℕ)}
    (hedges : ValidUndirectedEdges n edges) (hK : K ≤ n)
    (h : Fin (n + 1)) (r : Fin (n + edges.length * erCopyCount n)) :
    (erInstance hedges hK).hospRank h r =
      ((erHospPrefs n edges K)[h.1]'(by rw [length_erHospPrefs]; exact h.2)).idxOf r.1 :=
  hospRank_eq_raw_er (erRawInstance_isValid hedges hK) h r

private lemma erInstance_lower {n K : ℕ} {edges : List (ℕ × ℕ)}
    (hedges : ValidUndirectedEdges n edges) (hK : K ≤ n) (h : Fin (n + 1)) :
    (erInstance hedges hK).lower h =
      (List.replicate n 1 ++ [edges.length * erCopyCount n])[h.1]'(by simp; omega) :=
  RawHRLQInstance.toHRLQInstance_lower _ (erRawInstance_isValid hedges hK) h

private lemma erInstance_quota {n K : ℕ} {edges : List (ℕ × ℕ)}
    (hedges : ValidUndirectedEdges n edges) (hK : K ≤ n) (h : Fin (n + 1)) :
    (erInstance hedges hK).quota h =
      (List.replicate n 1 ++ [edges.length * erCopyCount n])[h.1]'(by simp; omega) :=
  RawHRLQInstance.toHRLQInstance_quota _ (erRawInstance_isValid hedges hK) h

private lemma erHospRank_C_lt_E {n K : ℕ} {edges : List (ℕ × ℕ)}
    (hedges : ValidUndirectedEdges n edges) (hK : K ≤ n)
    {v c e k : ℕ} (hv : v < n) (hc : c < K) (he : e < edges.length) (hk : k < erCopyCount n) :
    let I := erInstance hedges hK
    let t := erCopyCount n
    I.hospRank ⟨v, by omega⟩ ⟨c, by omega⟩ <
      I.hospRank ⟨v, by omega⟩ ⟨erResE n t e k, erResE_lt he hk⟩ := by
  dsimp only
  let t := erCopyCount n
  rw [erInstance_hospRank, erInstance_hospRank]
  rw [getElem_erHospPrefs_V hv]
  unfold erHospPrefV
  rw [List.append_assoc]
  have hc_mem : c ∈ List.range K := List.mem_range.2 hc
  have hE_not : erResE n t e k ∉ List.range K := by
    rw [List.mem_range]; unfold erResE; omega
  have h1 : (List.range K ++ (erIncidentE n edges t v ++ (List.range (n - K)).map (K +
    ·))).idxOf c <
      (List.range K).length := by
    rw [List.idxOf_append_of_mem hc_mem]
    exact List.idxOf_lt_length_of_mem hc_mem
  have h2 : (List.range K).length ≤
      (List.range K ++ (erIncidentE n edges t v ++ (List.range (n - K)).map (K + ·))).idxOf
        (erResE n t e k) := by
    rw [List.idxOf_append_of_notMem hE_not]
    omega
  dsimp only [t] at h1 h2 ⊢
  omega

private lemma erHospRank_E_lt_F {n K : ℕ} {edges : List (ℕ × ℕ)}
    (hedges : ValidUndirectedEdges n edges) (hK : K ≤ n)
    {v f e k : ℕ} (hv : v < n) (hf_lo : K ≤ f) (hf_hi : f < n)
    (he : e < edges.length) (hk : k < erCopyCount n)
    (hinc : erResE n (erCopyCount n) e k ∈ erIncidentE n edges (erCopyCount n) v) :
    let I := erInstance hedges hK
    let t := erCopyCount n
    I.hospRank ⟨v, by omega⟩ ⟨erResE n t e k, erResE_lt he hk⟩ <
      I.hospRank ⟨v, by omega⟩ ⟨f, by omega⟩ := by
  dsimp only
  let t := erCopyCount n
  rw [erInstance_hospRank, erInstance_hospRank]
  rw [getElem_erHospPrefs_V hv]
  unfold erHospPrefV
  have hE_mem : erResE n t e k ∈ List.range K ++ erIncidentE n edges t v :=
    List.mem_append_right _ hinc
  have hf_not : f ∉ List.range K ++ erIncidentE n edges t v := by
    rw [List.mem_append, not_or]
    refine ⟨by rw [List.mem_range]; omega, ?_⟩
    rw [mem_erIncidentE_iff]
    rintro ⟨_, _, _, _, _, hEq⟩; unfold erResE at hEq; omega
  have h1 : ((List.range K ++ erIncidentE n edges t v) ++ (List.range (n - K)).map (K + ·)).idxOf
      (erResE n t e k) < (List.range K ++ erIncidentE n edges t v).length := by
    rw [List.idxOf_append_of_mem hE_mem]
    exact List.idxOf_lt_length_of_mem hE_mem
  have h2 : (List.range K ++ erIncidentE n edges t v).length ≤
      ((List.range K ++ erIncidentE n edges t v) ++ (List.range (n - K)).map (K + ·)).idxOf f := by
    rw [List.idxOf_append_of_notMem hf_not]
    omega
  dsimp only [t] at h1 h2 ⊢
  omega

/-- Every feasible matching of `erInstance` matches all `E'` to `x` and forms a bijection between
`C ∪ F` and `V` (`main.tex:297`). -/
theorem erInstance_feasible_structure {n K : ℕ} {edges : List (ℕ × ℕ)}
    (hedges : ValidUndirectedEdges n edges) (hK : K ≤ n)
    {M : ManyToOneMatching (n + edges.length * erCopyCount n) (n + 1)}
    (hM : (erInstance hedges hK).IsFeasibleMatching M) :
    let t := erCopyCount n
    let mt := edges.length * t
    (∀ v (hv : v < n), (M.residents ⟨v, by omega⟩).card = 1) ∧
    (∀ r : Fin (n + mt), n ≤ r.1 → M.hospital r = some ⟨n, by omega⟩) ∧
    (∀ r : Fin (n + mt), r.1 < n → ∃ (v : ℕ) (_ : v < n), M.hospital r = some ⟨v, by omega⟩) := by
  dsimp only
  let I := erInstance hedges hK
  let t := erCopyCount n
  let m := edges.length
  let mt := m * t
  have hval := erRawInstance_isValid hedges hK
  have hx_card : (M.residents ⟨n, by omega⟩).card = mt := by
    have hlo := hM.lower_le_card ⟨n, by omega⟩
    have hhi := hM.card_le_upper ⟨n, by omega⟩
    rw [erInstance_lower] at hlo
    rw [erInstance_quota] at hhi
    simp only [List.getElem_append_right (by simp : (List.replicate n 1).length ≤ n),
      List.length_replicate, Nat.sub_self, List.getElem_singleton] at hlo hhi
    dsimp only [mt, m, t]
    omega
  have hv_card : ∀ v (hv : v < n), (M.residents ⟨v, by omega⟩).card = 1 := by
    intro v hv
    have hlo := hM.lower_le_card ⟨v, by omega⟩
    have hhi := hM.card_le_upper ⟨v, by omega⟩
    rw [erInstance_lower] at hlo
    rw [erInstance_quota] at hhi
    simp only [List.getElem_append_left (by simp [hv] : v < (List.replicate n 1).length),
      List.getElem_replicate] at hlo hhi
    omega
  -- Only residents `r ≥ n` find hospital `x = n` acceptable.
  let Eset : Finset (Fin (n + mt)) := Finset.univ.filter fun r ↦ n ≤ r.1
  have hEset_card : Eset.card = mt := by
    refine Eq.trans ?_ (Finset.card_range mt)
    refine Finset.card_bij (fun (r : Fin (n + mt)) _ ↦ r.1 - n) ?_ ?_ ?_
    · intro r hr
      simp only [Eset, Finset.mem_filter, Finset.mem_univ, true_and] at hr
      exact Finset.mem_range.2 (by omega)
    · intro r1 hr1 r2 hr2 h
      simp only [Eset, Finset.mem_filter, Finset.mem_univ, true_and] at hr1 hr2
      exact Fin.ext (by omega)
    · intro i hi
      have hi' := Finset.mem_range.1 hi
      exact ⟨⟨n + i, by omega⟩, by simp [Eset], by dsimp only; omega⟩
  have hx_sub : M.residents ⟨n, by omega⟩ ⊆ Eset := by
    intro r hr
    rw [ManyToOneMatching.mem_residents] at hr
    have hir := (I.isFeasibleMatching_iff.1 hM).1 r ⟨n, by omega⟩ hr
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    by_contra hlt
    push Not at hlt
    have hacc : n ∈ (erResPrefs n edges)[r.1]'(by rw [length_erResPrefs]; exact r.2) := by
      have hmap := (erRawInstance n edges K).map_val_resPref hval r
      change ((erInstance hedges hK).resPref r).map Fin.val =
        (erResPrefs n edges)[r.1]'(by rw [length_erResPrefs]; exact r.2) at hmap
      rw [← hmap]
      exact List.mem_map_of_mem hir.1
    rw [getElem_erResPrefs_lt hlt, List.mem_range] at hacc
    omega
  have hx_eq : M.residents ⟨n, by omega⟩ = Eset :=
    Finset.eq_of_subset_of_card_le hx_sub (by rw [hx_card, hEset_card])
  have hE_to_x : ∀ r : Fin (n + mt), n ≤ r.1 → M.hospital r = some ⟨n, by omega⟩ := by
    intro r hr
    have : r ∈ M.residents ⟨n, by omega⟩ := hx_eq ▸ Finset.mem_filter.2 ⟨Finset.mem_univ _, hr⟩
    exact ManyToOneMatching.mem_residents.1 this
  -- Every resident in `C ∪ F` (`r < n`) must be matched to some `v < n` since `∑ h, |M(h)| = n +
  -- mt`.
  have hmatched_all : M.matchedResidents = Finset.univ := by
    have hbi : M.matchedResidents = (Finset.univ : Finset (Fin (n + 1))).biUnion M.residents := by
      ext r
      simp only [ManyToOneMatching.mem_matchedResidents, Finset.mem_biUnion, Finset.mem_univ,
        true_and, ManyToOneMatching.mem_residents, Option.isSome_iff_exists]
    have hsum : M.matchedResidents.card = n + mt := by
      rw [hbi, Finset.card_biUnion]
      · rw [Fin.sum_univ_castSucc]
        have h1 : ∑ i : Fin n, (M.residents i.castSucc).card = n := by
          have : ∀ i : Fin n, (M.residents i.castSucc).card = 1 := fun i ↦ hv_card i.1 i.2
          simp [this]
        have h2 : (M.residents (Fin.last n)).card = mt := hx_card
        rw [h1, h2]
      · intro h₁ _ h₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro r hr₁ hr₂
        rw [ManyToOneMatching.mem_residents] at hr₁ hr₂
        exact hne (Option.some.inj (hr₁.symm.trans hr₂))
    exact Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simp [hsum, mt, m, t])
  refine ⟨hv_card, hE_to_x, ?_⟩
  intro r hrn
  have hsome : (M.hospital r).isSome :=
    ManyToOneMatching.mem_matchedResidents.1 (hmatched_all ▸ Finset.mem_univ r)
  obtain ⟨h, hMr⟩ := Option.isSome_iff_exists.1 hsome
  have hhn : h.1 < n := by
    by_contra hge
    have hh_eq : h = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by dsimp only; omega)
    rw [hh_eq] at hMr
    have hrE : r ∈ Eset := hx_eq ▸ ManyToOneMatching.mem_residents.2 hMr
    have := (Finset.mem_filter.1 hrE).2
    omega
  exact ⟨h.1, hhn, hMr⟩

/-! ### 5. Lemma 4 (`lem:yes-er`) and Lemma 5 (`lem:no-er`) -/

/-- **Lemma 4 (`lem:yes-er`, `main.tex:286-291`)**: If `(n, edges)` contains a `K`-clique (`K ≤ n`),
then `K.choose 2 ≤ edges.length` and `erInstance hedges hK` admits a feasible matching with at most
`(edges.length - K.choose 2) * (n + 1) + n` envy-residents. -/
theorem lemma_yes_er {n K : ℕ} {edges : List (ℕ × ℕ)}
    (hedges : ValidUndirectedEdges n edges) (hK : K ≤ n)
    (hclique : ∃ Vc : Finset (Fin n), IsEdgeListClique edges Vc ∧ Vc.card = K) :
    let I := erInstance hedges hK
    Nat.choose K 2 ≤ edges.length ∧
    ∃ M, I.IsFeasibleMatching M ∧
      I.envyResidentCount M ≤ (edges.length - Nat.choose K 2) * erCopyCount n + n := by
  classical
  dsimp only
  let I := erInstance hedges hK
  let t := erCopyCount n
  let m := edges.length
  let mt := m * t
  have ht_pos : 0 < t := by dsimp only [t, erCopyCount]; omega
  have hval := erRawInstance_isValid hedges hK
  rcases hclique with ⟨Vc, hVc_clq, hVc_card⟩
  -- Build a bijection `σ : Fin n ≃ Fin n` mapping `0 .. K - 1` onto `Vc` and `K .. n - 1` onto
  -- `Vcᶜ`.
  have hcard_C : Fintype.card {x : Fin n // x.1 < K} = K := by
    rw [Fintype.card_subtype]
    have hEq : (Finset.univ.filter fun x : Fin n ↦ x.1 < K) =
        (Finset.range K).attach.map ⟨fun ⟨i, hi⟩ ↦ ⟨i, by rw [Finset.mem_range] at hi; omega⟩,
          fun ⟨_, _⟩ ⟨_, _⟩ h ↦ Subtype.ext (congrArg Fin.val h)⟩ := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Finset.mem_attach,
        Subtype.exists, Finset.mem_range]
      exact ⟨fun hx ↦ ⟨x.1, hx, Fin.ext rfl⟩, fun ⟨_, hi, hEq⟩ ↦ hEq ▸ hi⟩
    rw [hEq, Finset.card_map, Finset.card_attach, Finset.card_range]
  have hcard_Vc : Fintype.card {v : Fin n // v ∈ Vc} = K := by rw [Fintype.card_coe, hVc_card]
  have hcard_F : Fintype.card {x : Fin n // ¬ x.1 < K} = n - K := by
    have := Fintype.card_subtype_compl (fun x : Fin n ↦ x.1 < K)
    rw [Fintype.card_fin, hcard_C] at this
    exact this
  have hcard_Vf : Fintype.card {v : Fin n // v ∉ Vc} = n - K := by
    have := Fintype.card_subtype_compl (fun v : Fin n ↦ v ∈ Vc)
    rw [Fintype.card_fin, hcard_Vc] at this
    exact this
  let eC : {x : Fin n // x.1 < K} ≃ {v : Fin n // v ∈ Vc} :=
    Fintype.equivOfCardEq (hcard_C.trans hcard_Vc.symm)
  let eF : {x : Fin n // ¬ x.1 < K} ≃ {v : Fin n // v ∉ Vc} :=
    Fintype.equivOfCardEq (hcard_F.trans hcard_Vf.symm)
  let σ : Fin n ≃ Fin n :=
    (Equiv.sumCompl (fun x : Fin n ↦ x.1 < K)).symm.trans
      ((Equiv.sumCongr eC eF).trans (Equiv.sumCompl (fun v : Fin n ↦ v ∈ Vc)))
  have hσ_mem : ∀ x : Fin n, σ x ∈ Vc ↔ x.1 < K := by
    intro x
    by_cases hx : x.1 < K
    · simp only [σ, Equiv.trans_apply,
        Equiv.sumCompl_symm_apply_of_pos (p := fun x : Fin n ↦ x.1 < K) hx,
        Equiv.sumCongr_apply, Sum.map_inl, Equiv.sumCompl_apply_inl, hx, iff_true]
      exact (eC ⟨x, hx⟩).2
    · simp only [σ, Equiv.trans_apply,
        Equiv.sumCompl_symm_apply_of_neg (p := fun x : Fin n ↦ x.1 < K) hx,
        Equiv.sumCongr_apply, Sum.map_inr, Equiv.sumCompl_apply_inr, hx, iff_false]
      exact (eF ⟨x, hx⟩).2
  -- Define the matching `M`: `r < n ↦ σ r`, `r ≥ n ↦ x`.
  let M : ManyToOneMatching (n + mt) (n + 1) :=
    ⟨fun r ↦ if hr : r.1 < n then some ⟨(σ ⟨r.1, hr⟩).1, by omega⟩ else some ⟨n, by omega⟩⟩
  -- Prove feasibility of `M`.
  have hir : I.IsIndividuallyRational M := by
    intro r h hMr
    have hacc : h.1 ∈ (erResPrefs n edges)[r.1]'(by rw [length_erResPrefs]; exact r.2) := by
      by_cases hrn : r.1 < n
      · simp only [M, hrn, ↓reduceDIte, Option.some.injEq] at hMr
        subst hMr
        rw [getElem_erResPrefs_lt hrn, List.mem_range]
        exact (σ ⟨r.1, hrn⟩).2
      · simp only [M, hrn, ↓reduceDIte, Option.some.injEq] at hMr
        subst hMr
        obtain ⟨e, k, he, hk, hr_eq⟩ := decode_erResE ht_pos (by omega) r.2
        simp_rw [hr_eq]
        rw [getElem_erResPrefs_E he hk]
        simp
    have hmem_res : h ∈ I.resPref r := by
      have hmap := (erRawInstance n edges K).map_val_resPref hval r
      change (I.resPref r).map Fin.val =
        (erResPrefs n edges)[r.1]'(by rw [length_erResPrefs]; exact r.2) at hmap
      rw [← hmap] at hacc
      rcases List.mem_map.1 hacc with ⟨h', hh', hEq⟩
      exact (Fin.ext hEq) ▸ hh'
    exact ⟨hmem_res, (I.mem_resPref_iff r h).1 hmem_res⟩
  have hcard_v : ∀ v (hv : v < n), (M.residents ⟨v, by omega⟩).card = 1 := by
    intro v hv
    let r_v : Fin (n + mt) := ⟨(σ.symm ⟨v, hv⟩).1, by omega⟩
    have hEq : M.residents ⟨v, by omega⟩ = {r_v} := by
      ext r
      simp only [ManyToOneMatching.mem_residents, Finset.mem_singleton, M]
      by_cases hrn : r.1 < n
      · simp only [hrn, ↓reduceDIte, Option.some.injEq]
        constructor
        · intro h1
          have h2 : σ ⟨r.1, hrn⟩ = ⟨v, hv⟩ := Fin.ext (by simpa using congrArg Fin.val h1)
          have h3 : (⟨r.1, hrn⟩ : Fin n) = σ.symm ⟨v, hv⟩ := (Equiv.eq_symm_apply σ).2 h2
          exact Fin.ext (by simpa [r_v] using congrArg Fin.val h3)
        · rintro rfl
          exact Fin.ext (by simp [r_v])
      · simp only [hrn, ↓reduceDIte, Option.some.injEq]
        constructor
        · intro h1; have := congrArg Fin.val h1; simp at this; omega
        · rintro rfl; simp [r_v] at hrn
    rw [hEq, Finset.card_singleton]
  have hcard_x : (M.residents ⟨n, by omega⟩).card = mt := by
    refine Eq.trans ?_ (Finset.card_range mt)
    refine Finset.card_bij (fun (r : Fin (n + mt)) _ ↦ r.1 - n) ?_ ?_ ?_
    · intro r hr
      rw [ManyToOneMatching.mem_residents] at hr
      by_cases hrn : r.1 < n
      · simp only [M, hrn, ↓reduceDIte, Option.some.injEq] at hr
        have hval := congrArg Fin.val hr
        dsimp only at hval
        have := (σ ⟨r.1, hrn⟩).2
        omega
      · exact Finset.mem_range.2 (by omega)
    · intro r1 hr1 r2 hr2 h
      rw [ManyToOneMatching.mem_residents] at hr1 hr2
      have hge1 : n ≤ r1.1 := by
        by_contra hlt; push Not at hlt
        simp only [M, hlt, ↓reduceDIte, Option.some.injEq] at hr1
        have hval := congrArg Fin.val hr1; dsimp only at hval
        have := (σ ⟨r1.1, hlt⟩).2; omega
      have hge2 : n ≤ r2.1 := by
        by_contra hlt; push Not at hlt
        simp only [M, hlt, ↓reduceDIte, Option.some.injEq] at hr2
        have hval := congrArg Fin.val hr2; dsimp only at hval
        have := (σ ⟨r2.1, hlt⟩).2; omega
      exact Fin.ext (by omega)
    · intro i hi
      have hi' := Finset.mem_range.1 hi
      refine ⟨⟨n + i, by omega⟩, ?_, by dsimp only; omega⟩
      rw [ManyToOneMatching.mem_residents]
      simp [M]
  have hfeas : I.IsFeasibleMatching M := by
    rw [I.isFeasibleMatching_iff]
    refine ⟨hir, fun h ↦ ?_⟩
    by_cases hhn : h.1 < n
    · have h1 := hcard_v h.1 hhn
      have hlo : I.lower h = 1 := by
        rw [erInstance_lower]
        simp [List.getElem_append_left, hhn]
      have hhi : I.quota h = 1 := by
        rw [erInstance_quota]
        simp [List.getElem_append_left, hhn]
      rw [h1, hlo, hhi]; exact ⟨le_rfl, le_rfl⟩
    · have hh_eq : h = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by dsimp only; omega)
      rw [hh_eq]
      have hlo : I.lower ⟨n, Nat.lt_succ_self n⟩ = mt := by
        rw [erInstance_lower]
        simp [mt, m, t]
      have hhi : I.quota ⟨n, Nat.lt_succ_self n⟩ = mt := by
        rw [erInstance_quota]
        simp [mt, m, t]
      rw [hcard_x, hlo, hhi]; exact ⟨le_rfl, le_rfl⟩
  -- Count edges inside the clique `Vc`: at least `Nat.choose K 2` indices `e < m`.
  let clqEdges : Finset (Fin m) := Finset.univ.filter fun e ↦
    let edge := edges[e.1]'e.2
    ∃ (hu : edge.1 < n) (hv : edge.2 < n), (⟨edge.1, hu⟩ : Fin n) ∈ Vc ∧ (⟨edge.2, hv⟩ : Fin n) ∈ Vc
  -- Map `Vc.powersetCard 2` injectively into `clqEdges`!
  have hpair_to_edge : ∀ s ∈ Vc.powersetCard 2,
      ∃ e : Fin m, e ∈ clqEdges ∧
        ({⟨(edges[e.1]'e.2).1, by have := hedges.2 _ (List.getElem_mem e.2); omega⟩,
          ⟨(edges[e.1]'e.2).2, (hedges.2 _ (List.getElem_mem e.2)).2⟩} : Finset (Fin n)) = s := by
    intro s hs
    rw [Finset.mem_powersetCard] at hs
    rcases Finset.card_eq_two.1 hs.2 with ⟨a, b, hab, rfl⟩
    have ha : a ∈ Vc := hs.1 (Finset.mem_insert_self a {b})
    have hb : b ∈ Vc := hs.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
    have hlt_or : a.1 < b.1 ∨ b.1 < a.1 := by
      have : a.1 ≠ b.1 := fun h ↦ hab (Fin.ext h)
      omega
    rcases hlt_or with hlt | hlt
    · have hmem : (a.1, b.1) ∈ edges := hVc_clq a ha b hb hlt
      obtain ⟨e, he, hedge⟩ := List.mem_iff_getElem.1 hmem
      refine ⟨⟨e, he⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · simp only [hedge]
        exact ⟨a.2, b.2, ha, hb⟩
      · simp [hedge]
    · have hmem : (b.1, a.1) ∈ edges := hVc_clq b hb a ha hlt
      obtain ⟨e, he, hedge⟩ := List.mem_iff_getElem.1 hmem
      refine ⟨⟨e, he⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · simp only [hedge]
        exact ⟨b.2, a.2, hb, ha⟩
      · simp [hedge, Finset.pair_comm]
  have hclq_ge : Nat.choose K 2 ≤ clqEdges.card := by
    let f : {s // s ∈ Vc.powersetCard 2} → Fin m := fun s ↦ (hpair_to_edge s.1 s.2).choose
    have hf_inj : Function.Injective f := by
      intro s₁ s₂ hEq
      have h1 := (hpair_to_edge s₁.1 s₁.2).choose_spec.2
      have h2 := (hpair_to_edge s₂.1 s₂.2).choose_spec.2
      have hEq' : (hpair_to_edge s₁.1 s₁.2).choose = (hpair_to_edge s₂.1 s₂.2).choose := hEq
      simp only [hEq'] at h1
      exact Subtype.ext (h1.symm.trans h2)
    have hf_mem : ∀ s, f s ∈ clqEdges := fun s ↦ (hpair_to_edge s.1 s.2).choose_spec.1
    have hcard_le : Fintype.card {s // s ∈ Vc.powersetCard 2} ≤ clqEdges.card := by
      have hsub : (Finset.univ.image f) ⊆ clqEdges := by
        intro e he
        rcases Finset.mem_image.1 he with ⟨s, _, rfl⟩
        exact hf_mem s
      calc Fintype.card {s // s ∈ Vc.powersetCard 2}
          = (Finset.univ.image f).card := by
            rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ]
        _ ≤ clqEdges.card := Finset.card_le_card hsub
    rw [Fintype.card_coe, Finset.card_powersetCard, hVc_card] at hcard_le
    exact hcard_le
  have hchoose_le_m : Nat.choose K 2 ≤ m :=
    hclq_ge.trans (by simpa using Finset.card_le_univ clqEdges)
  -- Every resident `erResE n t e k` for `e ∈ clqEdges` is NOT an envy-resident!
  let nonEnvySet : Finset (Fin (n + mt)) :=
    (clqEdges ×ˢ (Finset.univ : Finset (Fin t))).image fun p ↦
      ⟨erResE n t p.1.1 p.2.1, erResE_lt p.1.2 p.2.2⟩
  have hnonEnvy_card : nonEnvySet.card = clqEdges.card * t := by
    rw [Finset.card_image_of_injective, Finset.card_product, Finset.card_fin]
    intro p₁ p₂ hEq
    have hval' := congrArg Fin.val hEq
    simp only at hval'
    obtain ⟨he, hk⟩ := erResE_inj p₁.2.2 p₂.2.2 hval'
    exact Prod.ext (Fin.ext he) (Fin.ext hk)
  have hdisj : Disjoint (I.envyResidents M) nonEnvySet := by
    rw [Finset.disjoint_left]
    intro r hr_env hr_non
    rw [HRLQInstance.mem_envyResidents] at hr_env
    rcases Finset.mem_image.1 hr_non with ⟨⟨e, k⟩, hmem, rfl⟩
    rw [Finset.mem_product] at hmem
    rcases (Finset.mem_filter.1 hmem.1).2 with ⟨hu, hv', hu_Vc, hv_Vc⟩
    rcases hr_env with ⟨h, henv⟩
    -- Acceptable hospitals for `erResE n t e k` are `u`, `v`, and `x = n`.
    have hacc : h.1 ∈ (erResPrefs n edges)[erResE n t e.1 k.1]'(by
        rw [length_erResPrefs]; exact erResE_lt e.2 k.2) := by
      have hmap := (erRawInstance n edges K).map_val_resPref hval
        ⟨erResE n t e.1 k.1, erResE_lt e.2 k.2⟩
      change (I.resPref ⟨erResE n t e.1 k.1, erResE_lt e.2 k.2⟩).map Fin.val =
        (erResPrefs n edges)[erResE n t e.1 k.1]'(by
          rw [length_erResPrefs]; exact erResE_lt e.2 k.2) at hmap
      rw [← hmap]
      exact List.mem_map_of_mem henv.acceptable
    rw [getElem_erResPrefs_E e.2 k.2] at hacc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
    rcases hacc with hEq | hEq | hEq
    · -- `h = u ∈ Vc`: `u` is matched to `r_u = σ⁻¹ u < K`, which `u` prefers over `E'`!
      have hh_fin : h = ⟨(edges[e.1]'e.2).1, by omega⟩ := Fin.ext hEq
      rw [hh_fin] at henv
      let r_u : Fin (n + mt) := ⟨(σ.symm ⟨(edges[e.1]'e.2).1, hu⟩).1, by omega⟩
      have hMu : M.hospital r_u = some ⟨(edges[e.1]'e.2).1, by omega⟩ := by
        have hlt : r_u.1 < n := (σ.symm ⟨(edges[e.1]'e.2).1, hu⟩).2
        simp only [M, hlt, ↓reduceDIte, Option.some.injEq]
        exact Fin.ext (by simp [r_u])
      rcases henv.2 with ⟨r', hr', hlt_rk⟩
      have hr'_eq : r' = r_u := by
        by_contra hne
        have hsub : ({r', r_u} : Finset (Fin (n + mt))) ⊆
            M.residents ⟨(edges[e.1]'e.2).1, by omega⟩ := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact hr'
          · exact ManyToOneMatching.mem_residents.2 hMu
        have := Finset.card_le_card hsub
        rw [Finset.card_pair hne, hcard_v _ hu] at this
        omega
      rw [hr'_eq] at hlt_rk
      have hru_K : r_u.1 < K := (hσ_mem _).1 (by simpa [r_u] using hu_Vc)
      exact lt_asymm hlt_rk (erHospRank_C_lt_E hedges hK hu hru_K e.2 k.2)
    · -- `h = v ∈ Vc`: `v` is matched to `r_v = σ⁻¹ v < K`, which `v` prefers over `E'`!
      have hh_fin : h = ⟨(edges[e.1]'e.2).2, by omega⟩ := Fin.ext hEq
      rw [hh_fin] at henv
      let r_v : Fin (n + mt) := ⟨(σ.symm ⟨(edges[e.1]'e.2).2, hv'⟩).1, by omega⟩
      have hMv : M.hospital r_v = some ⟨(edges[e.1]'e.2).2, by omega⟩ := by
        have hlt : r_v.1 < n := (σ.symm ⟨(edges[e.1]'e.2).2, hv'⟩).2
        simp only [M, hlt, ↓reduceDIte, Option.some.injEq]
        exact Fin.ext (by simp [r_v])
      rcases henv.2 with ⟨r', hr', hlt_rk⟩
      have hr'_eq : r' = r_v := by
        by_contra hne
        have hsub : ({r', r_v} : Finset (Fin (n + mt))) ⊆
            M.residents ⟨(edges[e.1]'e.2).2, by omega⟩ := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact hr'
          · exact ManyToOneMatching.mem_residents.2 hMv
        have := Finset.card_le_card hsub
        rw [Finset.card_pair hne, hcard_v _ hv'] at this
        omega
      rw [hr'_eq] at hlt_rk
      have hrv_K : r_v.1 < K := (hσ_mem _).1 (by simpa [r_v] using hv_Vc)
      exact lt_asymm hlt_rk (erHospRank_C_lt_E hedges hK hv' hrv_K e.2 k.2)
    · -- `h = x = n`: `erResE n t e k` is ALREADY matched to `x`!
      have hh_fin : h = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hEq
      rw [hh_fin] at henv
      have hMx : M.hospital ⟨erResE n t e.1 k.1, erResE_lt e.2 k.2⟩ =
          some ⟨n, Nat.lt_succ_self n⟩ := by
        have hnot : ¬ erResE n t e.1 k.1 < n := by unfold erResE; omega
        simp [M, hnot]
      exact I.not_isEnvyPair_of_hospital_eq hMx henv
  -- Combine disjointness with total resident count `n + m * t`!
  have hsum_le : I.envyResidentCount M + nonEnvySet.card ≤ n + mt := by
    calc I.envyResidentCount M + nonEnvySet.card
        = (I.envyResidents M ∪ nonEnvySet).card := (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ (Finset.univ : Finset (Fin (n + mt))).card := Finset.card_le_card (Finset.subset_univ _)
      _ = n + mt := by simp
  refine ⟨hchoose_le_m, M, hfeas, ?_⟩
  rw [hnonEnvy_card] at hsum_le
  have hmul_le : Nat.choose K 2 * t ≤ clqEdges.card * t := Nat.mul_le_mul_right t hclq_ge
  have hsub_mul : (m - Nat.choose K 2) * t = mt - Nat.choose K 2 * t :=
    Nat.sub_mul m (Nat.choose K 2) t
  have hle_mt : Nat.choose K 2 * t ≤ mt := Nat.mul_le_mul_right t hchoose_le_m
  dsimp only [I, mt, m, t] at hsum_le hmul_le hsub_mul hle_mt ⊢
  omega

/-- **Lemma 5 (`lem:no-er`, integer form, `main.tex:293-300`)**: If `(n, edges)` has no `K`-clique
(`K ≤ n`), then every feasible matching of `erInstance hedges hK` has at least
`(m - Nat.choose K 2 + 1) * (n + 1)` envy-residents (stated over `ℤ`, so it holds unconditionally
even when `m < Nat.choose K 2`). -/
theorem lemma_no_er_int {n K : ℕ} {edges : List (ℕ × ℕ)}
    (hedges : ValidUndirectedEdges n edges) (hK : K ≤ n)
    (hno : ¬ ∃ Vc : Finset (Fin n), IsEdgeListClique edges Vc ∧ Vc.card = K) :
    let I := erInstance hedges hK
    ∀ M, I.IsFeasibleMatching M →
      ((edges.length : ℤ) - (Nat.choose K 2 : ℤ) + 1) * (erCopyCount n : ℤ) ≤
        (I.envyResidentCount M : ℤ) := by
  classical
  dsimp only
  let I := erInstance hedges hK
  let t := erCopyCount n
  let m := edges.length
  let mt := m * t
  have ht_pos : 0 < t := by dsimp only [t, erCopyCount]; omega
  have hval := erRawInstance_isValid hedges hK
  intro M hM
  have hstruct := erInstance_feasible_structure hedges hK hM
  -- Define `Vc ⊆ Fin n`: vertices matched to residents in `C` (`< K`).
  let Vc : Finset (Fin n) := Finset.univ.filter fun v ↦
    ∃ c : Fin (n + mt), c.1 < K ∧ M.hospital c = some ⟨v.1, by omega⟩
  -- Prove `Vc.card = K`: `M` restricts to a bijection between `C` (size `K`) and `Vc`.
  have hVc_card : Vc.card = K := by
    let Cset : Finset (Fin (n + mt)) := Finset.univ.filter fun c ↦ c.1 < K
    have hCset_card : Cset.card = K := by
      have hEq : Cset = (Finset.range K).attach.map
          ⟨fun ⟨i, hi⟩ ↦ ⟨i, by rw [Finset.mem_range] at hi; omega⟩,
           fun ⟨_, _⟩ ⟨_, _⟩ h ↦ Subtype.ext (congrArg Fin.val h)⟩ := by
        ext x
        simp only [Cset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Finset.mem_attach, Subtype.exists, Finset.mem_range]
        exact ⟨fun hx ↦ ⟨x.1, hx, Fin.ext rfl⟩, fun ⟨_, hi, hEq⟩ ↦ hEq ▸ hi⟩
      rw [hEq, Finset.card_map, Finset.card_attach, Finset.card_range]
    -- Map each `c ∈ Cset` to the unique `v : Fin n` with `M.hospital c = some v`.
    have hC_img : ∀ c ∈ Cset, ∃ v : Fin n, M.hospital c = some ⟨v.1, by omega⟩ := by
      intro c hc
      have hcn : c.1 < n := by have := (Finset.mem_filter.1 hc).2; omega
      obtain ⟨v, hv, hMc⟩ := hstruct.2.2 c hcn
      exact ⟨⟨v, hv⟩, hMc⟩
    let f : {c // c ∈ Cset} → Fin n := fun c ↦ (hC_img c.1 c.2).choose
    have hf_inj : Function.Injective f := by
      intro c₁ c₂ hEq
      have h1 := (hC_img c₁.1 c₁.2).choose_spec
      have h2 := (hC_img c₂.1 c₂.2).choose_spec
      change M.hospital c₁.1 = some ⟨(f c₁).1, _⟩ at h1
      change M.hospital c₂.1 = some ⟨(f c₂).1, _⟩ at h2
      have h1' : M.hospital c₁.1 = some ⟨(f c₂).1, by omega⟩ := by
        rw [h1]; congr 1; exact Fin.ext (by simpa using congrArg Fin.val hEq)
      by_contra hne
      have hne' : c₁.1 ≠ c₂.1 := fun h ↦ hne (Subtype.ext h)
      have hsub : ({c₁.1, c₂.1} : Finset (Fin (n + mt))) ⊆ M.residents ⟨(f c₂).1, by omega⟩ := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact ManyToOneMatching.mem_residents.2 h1'
        · exact ManyToOneMatching.mem_residents.2 h2
      have := Finset.card_le_card hsub
      rw [Finset.card_pair hne', hstruct.1 (f c₂).1 (f c₂).2] at this
      omega
    have hEq_Vc : Vc = Finset.univ.image f := by
      ext v
      simp only [Vc, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Subtype.exists]
      constructor
      · rintro ⟨c, hcK, hMc⟩
        have hc_mem : c ∈ Cset := Finset.mem_filter.2 ⟨Finset.mem_univ _, hcK⟩
        refine ⟨c, hc_mem, ?_⟩
        have hspec := (hC_img c hc_mem).choose_spec
        change M.hospital c = some ⟨(f ⟨c, hc_mem⟩).1, _⟩ at hspec
        exact Fin.ext (by simpa using congrArg Fin.val (Option.some.inj (hspec.symm.trans hMc)))
      · rintro ⟨c, hc_mem, rfl⟩
        exact ⟨c, (Finset.mem_filter.1 hc_mem).2, (hC_img c hc_mem).choose_spec⟩
    rw [hEq_Vc, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_coe,
      hCset_card]
  -- Since `Vc` has size `K` and there is no `K`-clique, `Vc` is not a clique.
  have hnot_clq : ¬ IsEdgeListClique edges Vc := fun hclq ↦ hno ⟨Vc, hclq, hVc_card⟩
  unfold IsEdgeListClique at hnot_clq
  push Not at hnot_clq
  rcases hnot_clq with ⟨a, ha_Vc, b, hb_Vc, hab_lt, hab_not⟩
  -- Edges with both endpoints in `Vc`.
  let goodEdges : Finset (Fin m) := Finset.univ.filter fun e ↦
    let edge := edges[e.1]'e.2
    ∃ (hu : edge.1 < n) (hv : edge.2 < n), (⟨edge.1, hu⟩ : Fin n) ∈ Vc ∧ (⟨edge.2, hv⟩ : Fin n) ∈ Vc
  -- Map `goodEdges` injectively into `Vc.powersetCard 2`, missing `{a, b}`!
  let edgePair : Fin m → Finset (Fin n) := fun e ↦
    {⟨(edges[e.1]'e.2).1, by have := hedges.2 _ (List.getElem_mem e.2); omega⟩,
     ⟨(edges[e.1]'e.2).2, (hedges.2 _ (List.getElem_mem e.2)).2⟩}
  have hedgePair_inj : Set.InjOn edgePair (goodEdges : Set (Fin m)) := by
    intro e₁ _ e₂ _ hEq
    have hlt₁ := (hedges.2 _ (List.getElem_mem e₁.2)).1
    have hlt₂ := (hedges.2 _ (List.getElem_mem e₂.2)).1
    have hpair_eq : (edges[e₁.1]'e₁.2) = (edges[e₂.1]'e₂.2) := by
      -- Two 2-element sets `{u₁, v₁} = {u₂, v₂}` with `u₁ < v₁` and `u₂ < v₂` have `u₁ = u₂ ∧ v₁ =
      -- v₂`!
      have h1 : (⟨(edges[e₁.1]'e₁.2).1, by
          have := hedges.2 _ (List.getElem_mem e₁.2); omega⟩ : Fin n) ∈
          edgePair e₂ := hEq ▸ Finset.mem_insert_self _ _
      have h2 : (⟨(edges[e₁.1]'e₁.2).2, (hedges.2 _ (List.getElem_mem e₁.2)).2⟩ : Fin n) ∈
          edgePair e₂ := hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      have h3 : (⟨(edges[e₂.1]'e₂.2).1, by
          have := hedges.2 _ (List.getElem_mem e₂.2); omega⟩ : Fin n) ∈
          edgePair e₁ := hEq.symm ▸ Finset.mem_insert_self _ _
      simp only [edgePair, Finset.mem_insert, Finset.mem_singleton, Fin.mk.injEq] at h1 h2 h3
      exact Prod.ext (by omega) (by omega)
    exact Fin.ext ((List.Nodup.getElem_inj_iff hedges.1).1 hpair_eq)
  have hgood_lt : goodEdges.card < Nat.choose K 2 := by
    have hsub : goodEdges.image edgePair ⊆ (Vc.powersetCard 2).erase {a, b} := by
      intro s hs
      rcases Finset.mem_image.1 hs with ⟨e, he_good, rfl⟩
      rcases (Finset.mem_filter.1 he_good).2 with ⟨hu, hv', hu_Vc, hv_Vc⟩
      have hlt_e := (hedges.2 _ (List.getElem_mem e.2)).1
      refine Finset.mem_erase.2 ⟨?_, Finset.mem_powersetCard.2 ⟨?_, ?_⟩⟩
      · intro hEq
        have ha_mem : a ∈ edgePair e := hEq.symm ▸ Finset.mem_insert_self a {b}
        have hb_mem : b ∈ edgePair e :=
          hEq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
        simp only [edgePair, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at ha_mem hb_mem
        have hpair : (edges[e.1]'e.2) = (a.1, b.1) := Prod.ext (by omega) (by omega)
        exact hab_not (hpair ▸ List.getElem_mem e.2)
      · intro x hx
        simp only [edgePair, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      · rw [Finset.card_pair]
        intro hEq
        have := congrArg Fin.val hEq
        simp at this
        omega
    have hab_mem : ({a, b} : Finset (Fin n)) ∈ Vc.powersetCard 2 := by
      rw [Finset.mem_powersetCard]
      refine ⟨fun x hx ↦ ?_, Finset.card_pair (fun h ↦ by have := congrArg Fin.val h; omega)⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    calc goodEdges.card = (goodEdges.image edgePair).card :=
          (Finset.card_image_of_injOn hedgePair_inj).symm
      _ ≤ ((Vc.powersetCard 2).erase {a, b}).card := Finset.card_le_card hsub
      _ < (Vc.powersetCard 2).card := Finset.card_erase_lt_of_mem hab_mem
      _ = Nat.choose K 2 := by rw [Finset.card_powersetCard, hVc_card]
  -- Every bad edge `e ∉ goodEdges` yields `t` envy-residents (`erResE n t e k`, `k < t`).
  let badEdges : Finset (Fin m) := Finset.univ \ goodEdges
  let badRes : Finset (Fin (n + mt)) :=
    (badEdges ×ˢ (Finset.univ : Finset (Fin t))).image fun p ↦
      ⟨erResE n t p.1.1 p.2.1, erResE_lt p.1.2 p.2.2⟩
  have hbadRes_sub : badRes ⊆ I.envyResidents M := by
    intro r hr
    rcases Finset.mem_image.1 hr with ⟨⟨e, k⟩, hmem, rfl⟩
    rw [Finset.mem_product, Finset.mem_sdiff] at hmem
    have hnot_good : e ∉ goodEdges := hmem.1.2
    have hlt_e := hedges.2 (edges[e.1]'e.2) (List.getElem_mem e.2)
    have hu_lt : (edges[e.1]'e.2).1 < n := by omega
    have hv_lt : (edges[e.1]'e.2).2 < n := hlt_e.2
    have hnot_both : ¬ ((⟨(edges[e.1]'e.2).1, hu_lt⟩ : Fin n) ∈ Vc ∧
        (⟨(edges[e.1]'e.2).2, hv_lt⟩ : Fin n) ∈ Vc) := by
      intro hboth
      exact hnot_good (Finset.mem_filter.2 ⟨Finset.mem_univ _, hu_lt, hv_lt, hboth⟩)
    rw [HRLQInstance.mem_envyResidents]
    -- Helper: if endpoint `w` of `edges[e]` is not in `Vc`, then `(erResE n t e k, w)` is an
    -- envy-pair!
    have hmake_envy : ∀ (w : ℕ) (hw_lt : w < n),
        (w = (edges[e.1]'e.2).1 ∨ w = (edges[e.1]'e.2).2) →
        (⟨w, hw_lt⟩ : Fin n) ∉ Vc →
        I.IsEnvyPair M ⟨erResE n t e.1 k.1, erResE_lt e.2 k.2⟩ ⟨w, by omega⟩ := by
      intro w hw_lt hw_end hw_not
      have hMx : M.hospital ⟨erResE n t e.1 k.1, erResE_lt e.2 k.2⟩ = some ⟨n, by omega⟩ :=
        hstruct.2.1 _ (by dsimp only; unfold erResE; omega)
      -- Unique resident `r_w` matched to hospital `w`: must satisfy `K ≤ r_w < n`!
      obtain ⟨r_w, hr_w⟩ := Finset.card_eq_one.1 (hstruct.1 w hw_lt)
      have hMr_w : M.hospital r_w = some ⟨w, by omega⟩ :=
        ManyToOneMatching.mem_residents.1 (hr_w ▸ Finset.mem_singleton_self r_w)
      have hrw_lt_n : r_w.1 < n := by
        by_contra hge
        have hEq := (hstruct.2.1 r_w (by omega)).symm.trans hMr_w
        have := congrArg Fin.val (Option.some.inj hEq)
        simp at this
        omega
      have hrw_ge_K : K ≤ r_w.1 := by
        by_contra hltK
        exact hw_not (Finset.mem_filter.2 ⟨Finset.mem_univ _, r_w, by omega, hMr_w⟩)
      have hinc : erResE n t e.1 k.1 ∈ erIncidentE n edges t w := by
        rw [mem_erIncidentE_iff]
        exact ⟨e.1, e.2, k.1, k.2, hw_end.imp Eq.symm Eq.symm, rfl⟩
      refine ⟨?_, r_w, ManyToOneMatching.mem_residents.2 hMr_w,
        erHospRank_E_lt_F hedges hK hw_lt hrw_ge_K hrw_lt_n e.2 k.2 hinc⟩
      rw [hMx, erInstance_resRank_some, erInstance_resRank_some]
      rw [getElem_erResPrefs_E e.2 k.2]
      have hne_un : (edges[e.1]'e.2).1 ≠ n := by omega
      have hne_vn : (edges[e.1]'e.2).2 ≠ n := by omega
      have hne_uv : (edges[e.1]'e.2).1 ≠ (edges[e.1]'e.2).2 := by omega
      have hrk_n : [(edges[e.1]'e.2).1, (edges[e.1]'e.2).2, n].idxOf n = 2 := by
        simp [hne_un, hne_vn]
      rw [hrk_n]
      rcases hw_end with rfl | rfl
      · simp
      · simp [hne_uv]
    by_cases hu_in : (⟨(edges[e.1]'e.2).1, hu_lt⟩ : Fin n) ∈ Vc
    · have hv_not : (⟨(edges[e.1]'e.2).2, hv_lt⟩ : Fin n) ∉ Vc := fun h ↦ hnot_both ⟨hu_in, h⟩
      exact ⟨⟨(edges[e.1]'e.2).2, by omega⟩, hmake_envy _ hv_lt (Or.inr rfl) hv_not⟩
    · exact ⟨⟨(edges[e.1]'e.2).1, by omega⟩, hmake_envy _ hu_lt (Or.inl rfl) hu_in⟩
  have hbadRes_card : badRes.card = (m - goodEdges.card) * t := by
    rw [Finset.card_image_of_injective, Finset.card_product, Finset.card_fin]
    · have hsub : goodEdges ⊆ Finset.univ := Finset.subset_univ _
      rw [Finset.card_sdiff_of_subset hsub, Finset.card_fin]
    · intro p₁ p₂ hEq
      have hval' := congrArg Fin.val hEq
      simp only at hval'
      obtain ⟨he, hk⟩ := erResE_inj p₁.2.2 p₂.2.2 hval'
      exact Prod.ext (Fin.ext he) (Fin.ext hk)
  have hge_nat : (m - goodEdges.card) * t ≤ I.envyResidentCount M := by
    rw [← hbadRes_card]
    exact Finset.card_le_card hbadRes_sub
  have hgood_le_m : goodEdges.card ≤ m := by
    simpa using Finset.card_le_univ goodEdges
  have h1 : ((m : ℤ) - (Nat.choose K 2 : ℤ) + 1) ≤ (m : ℤ) - (goodEdges.card : ℤ) := by omega
  have h2 : ((m : ℤ) - (goodEdges.card : ℤ)) * (t : ℤ) = (((m - goodEdges.card) * t : ℕ) : ℤ) := by
    push_cast [Nat.cast_sub hgood_le_m]; ring
  calc ((m : ℤ) - (Nat.choose K 2 : ℤ) + 1) * (t : ℤ)
      ≤ ((m : ℤ) - (goodEdges.card : ℤ)) * (t : ℤ) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = (((m - goodEdges.card) * t : ℕ) : ℤ) := h2
    _ ≤ (I.envyResidentCount M : ℤ) := Int.ofNat_le.2 hge_nat

/-- **Lemma 5 (`lem:no-er`, `ℕ` form, `main.tex:293-300`)**: When `Nat.choose K 2 ≤ edges.length`
and `(n, edges)` has no `K`-clique (`K ≤ n`), every feasible matching of `erInstance hedges hK`
has at least `(edges.length - Nat.choose K 2 + 1) * (n + 1)` envy-residents. -/
theorem lemma_no_er {n K : ℕ} {edges : List (ℕ × ℕ)}
    (hedges : ValidUndirectedEdges n edges) (hK : K ≤ n)
    (hm : Nat.choose K 2 ≤ edges.length)
    (hno : ¬ ∃ Vc : Finset (Fin n), IsEdgeListClique edges Vc ∧ Vc.card = K) :
    let I := erInstance hedges hK
    ∀ M, I.IsFeasibleMatching M →
      (edges.length - Nat.choose K 2 + 1) * erCopyCount n ≤ I.envyResidentCount M := by
  dsimp only
  intro M hM
  have hint := lemma_no_er_int hedges hK hno M hM
  have hcast : (((edges.length - Nat.choose K 2 + 1) * erCopyCount n : ℕ) : ℤ) =
      ((edges.length : ℤ) - (Nat.choose K 2 : ℤ) + 1) * (erCopyCount n : ℤ) := by
    push_cast [Nat.cast_sub hm]
    ring
  rw [← hcast] at hint
  exact Int.ofNat_le.1 hint

/-! ### 5. Polynomial-Time Construction of `erRawInstance` -/

section PolyTime

open Turing.MultiTapeTM ComputableInPolyTime

private lemma computableInPolyTime_erResPrefs :
    ComputableInPolyTime
      (fun p : (ℕ × List (ℕ × ℕ)) × ℕ ↦ erResPrefs p.1.1 p.1.2)
      (encPair (encPair encUnary (encList (encPair encUnary encUnary))) encUnary)
      (encList (encList encNat)) := by
  let encIn := encPair (encPair encUnary (encList (encPair encUnary encUnary))) encUnary
  have hn : ComputableInPolyTime (fun p : (ℕ × List (ℕ × ℕ)) × ℕ ↦ p.1.1) encIn encUnary := by
    fun_prop
  have hedges : ComputableInPolyTime (fun p : (ℕ × List (ℕ × ℕ)) × ℕ ↦ p.1.2)
      encIn (encList (encPair encUnary encUnary)) := by fun_prop
  have ht : ComputableInPolyTime (fun p : (ℕ × List (ℕ × ℕ)) × ℕ ↦ erCopyCount p.1.1)
      encIn encUnary :=
    unary_add.comp (hn.prod (const 1))
  have hrange_u : ComputableInPolyTime (fun p : (ℕ × List (ℕ × ℕ)) × ℕ ↦ List.range p.1.1)
      encIn (encList encUnary) := range.comp hn
  unfold erResPrefs
  have hrangeN : ComputableInPolyTime (fun p : (ℕ × List (ℕ × ℕ)) × ℕ ↦ List.range p.1.1)
      encIn (encList encNat) := by
    simpa only [Function.comp_def, List.map_id'] using
      mapWith (unary_to_binary.comp (snd encBool encUnary)) (const true) hrange_u
  have hrepCF : ComputableInPolyTime
      (fun p : (ℕ × List (ℕ × ℕ)) × ℕ ↦ List.replicate p.1.1 (List.range p.1.1))
      encIn (encList (encList encNat)) := by
    have heq : (fun p : (ℕ × List (ℕ × ℕ)) × ℕ ↦ List.replicate p.1.1 (List.range p.1.1)) =
        fun p ↦ (List.range p.1.1).map (fun _ ↦ List.range p.1.1) := funext fun p ↦ by
      simp [List.map_const']
    rw [heq]
    exact mapWith (fst (encList encNat) encUnary) hrangeN hrange_u
  have hE' : ComputableInPolyTime
      (fun p : (ℕ × List (ℕ × ℕ)) × ℕ ↦
        p.1.2.flatMap fun edge ↦ List.replicate (erCopyCount p.1.1) [edge.1, edge.2, p.1.1])
      encIn (encList (encList encNat)) := by
    have heq : (fun p : (ℕ × List (ℕ × ℕ)) × ℕ ↦
          p.1.2.flatMap fun edge ↦ List.replicate (erCopyCount p.1.1) [edge.1, edge.2, p.1.1]) =
        fun p ↦ p.1.2.flatMap fun edge ↦
          (List.range (erCopyCount p.1.1)).map (fun _ ↦ [edge.1, edge.2, p.1.1]) := funext fun p ↦
      List.flatMap_congr fun edge _ ↦ by simp [List.map_const']
    rw [heq]
    refine flatMapWithInput hedges ?_
    let encQ := encPair encIn (encPair encUnary encUnary)
    let Q := ((ℕ × List (ℕ × ℕ)) × ℕ) × (ℕ × ℕ)
    have h1 : ComputableInPolyTime (fun q : Q ↦ q.2.1) encQ encNat :=
      unary_to_binary.comp (by fun_prop)
    have h2 : ComputableInPolyTime (fun q : Q ↦ q.2.2) encQ encNat :=
      unary_to_binary.comp (by fun_prop)
    have h3 : ComputableInPolyTime (fun q : Q ↦ q.1.1.1) encQ encNat :=
      unary_to_binary.comp (hn.comp (fst _ _))
    have htriple : ComputableInPolyTime
        (fun q : Q ↦ [q.2.1, q.2.2, q.1.1.1]) encQ (encList encNat) :=
      (cons encNat).comp
        (h1.prod ((cons encNat).comp (h2.prod ((cons encNat).comp (h3.prod (const []))))))
    have hrtQ : ComputableInPolyTime (fun q : Q ↦ List.range (erCopyCount q.1.1.1))
        encQ (encList encUnary) := range.comp (ht.comp (fst _ _))
    exact mapWith (fst (encList encNat) encUnary) htriple hrtQ
  exact (listAppend (encList encNat)).comp (hrepCF.prod hE')

private lemma computableInPolyTime_erCopyCount :
    ComputableInPolyTime
      (fun p : (ℕ × List (ℕ × ℕ)) × ℕ ↦ erCopyCount p.1.1)
      (encPair (encPair encUnary (encList (encPair encUnary encUnary))) encUnary)
      encUnary := by
  let encIn := encPair (encPair encUnary (encList (encPair encUnary encUnary))) encUnary
  have hn : ComputableInPolyTime (fun p : (ℕ × List (ℕ × ℕ)) × ℕ ↦ p.1.1) encIn encUnary := by
    fun_prop
  exact unary_add.comp (hn.prod (const 1))

private lemma computableInPolyTime_erProdLen :
    ComputableInPolyTime
      (fun p : (ℕ × List (ℕ × ℕ)) × ℕ ↦ p.1.2.length * erCopyCount p.1.1)
      (encPair (encPair encUnary (encList (encPair encUnary encUnary))) encUnary)
      encUnary := by
  let encIn := encPair (encPair encUnary (encList (encPair encUnary encUnary))) encUnary
  have hedges : ComputableInPolyTime (fun p : (ℕ × List (ℕ × ℕ)) × ℕ ↦ p.1.2)
      encIn (encList (encPair encUnary encUnary)) := by fun_prop
  have hmE : ComputableInPolyTime (fun p : (ℕ × List (ℕ × ℕ)) × ℕ ↦ p.1.2.length) encIn encUnary :=
    (length_list (encPair encUnary encUnary)).comp hedges
  exact unary_mul.comp (hmE.prod computableInPolyTime_erCopyCount)

private lemma computableInPolyTime_erHospPrefs :
    ComputableInPolyTime
      (fun p : (ℕ × List (ℕ × ℕ)) × ℕ ↦ erHospPrefs p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary (encList (encPair encUnary encUnary))) encUnary)
      (encList (encList encNat)) := by
  let encIn := encPair (encPair encUnary (encList (encPair encUnary encUnary))) encUnary
  have hn : ComputableInPolyTime (fun p : (ℕ × List (ℕ × ℕ)) × ℕ ↦ p.1.1) encIn encUnary := by
    fun_prop
  have hedges : ComputableInPolyTime (fun p : (ℕ × List (ℕ × ℕ)) × ℕ ↦ p.1.2)
      encIn (encList (encPair encUnary encUnary)) := by fun_prop
  have hk : ComputableInPolyTime (fun p : (ℕ × List (ℕ × ℕ)) × ℕ ↦ p.2) encIn encUnary := by
    fun_prop
  have ht := computableInPolyTime_erCopyCount
  have hmt := computableInPolyTime_erProdLen
  have hrange_u : ComputableInPolyTime (fun p : (ℕ × List (ℕ × ℕ)) × ℕ ↦ List.range p.1.1)
      encIn (encList encUnary) := range.comp hn
  unfold erHospPrefs
  have hV : ComputableInPolyTime
      (fun p : (ℕ × List (ℕ × ℕ)) × ℕ ↦ (List.range p.1.1).map (erHospPrefV p.1.1 p.1.2 p.2))
      encIn (encList (encList encNat)) := by
    refine mapWith
      (f := fun p : ((ℕ × List (ℕ × ℕ)) × ℕ) × ℕ ↦ erHospPrefV p.1.1.1 p.1.1.2 p.1.2 p.2)
      ?_ id' hrange_u
    unfold erHospPrefV erIncidentE
    let encQ1 := encPair encIn encUnary
    have hn' : ComputableInPolyTime (fun p : ((ℕ × List (ℕ × ℕ)) × ℕ) × ℕ ↦ p.1.1.1)
        encQ1 encUnary := hn.comp (fst _ _)
    have ht' : ComputableInPolyTime (fun p : ((ℕ × List (ℕ × ℕ)) × ℕ) × ℕ ↦ erCopyCount p.1.1.1)
        encQ1 encUnary := ht.comp (fst _ _)
    have hk' : ComputableInPolyTime (fun p : ((ℕ × List (ℕ × ℕ)) × ℕ) × ℕ ↦ p.1.2)
        encQ1 encUnary := hk.comp (fst _ _)
    have hC : ComputableInPolyTime (fun p : ((ℕ × List (ℕ × ℕ)) × ℕ) × ℕ ↦ List.range p.1.2)
        encQ1 (encList encNat) := by
      simpa only [Function.comp_def, List.map_id'] using
        mapWith (unary_to_binary.comp (snd encBool encUnary)) (const true) (range.comp hk')
    have hF : ComputableInPolyTime
        (fun p : ((ℕ × List (ℕ × ℕ)) × ℕ) × ℕ ↦ (List.range (p.1.1.1 - p.1.2)).map (p.1.2 + ·))
        encQ1 (encList encNat) := by
      simpa only [Function.comp_def] using
        mapWith (unary_to_binary.comp unary_add) hk'
          (range.comp (unary_sub.comp (hn'.prod hk')))
    have hzip' : ComputableInPolyTime
        (fun p : ((ℕ × List (ℕ × ℕ)) × ℕ) × ℕ ↦ p.1.1.2.zipIdx)
        encQ1 (encList (encPair (encPair encUnary encUnary) encUnary)) :=
      ((zipIdx (encPair encUnary encUnary)).comp hedges).comp (fst _ _)
    have hEv : ComputableInPolyTime
        (fun p : ((ℕ × List (ℕ × ℕ)) × ℕ) × ℕ ↦
          p.1.1.2.zipIdx.flatMap fun q ↦
            if q.1.1 = p.2 ∨ q.1.2 = p.2 then
              (List.range (erCopyCount p.1.1.1)).map
                (fun k ↦ erResE p.1.1.1 (erCopyCount p.1.1.1) q.2 k)
            else [])
        encQ1 (encList encNat) := by
      refine flatMapWithInput hzip' ?_
      let encQ2 := encPair encQ1 (encPair (encPair encUnary encUnary) encUnary)
      let Q2 := (((ℕ × List (ℕ × ℕ)) × ℕ) × ℕ) × ((ℕ × ℕ) × ℕ)
      have hn2 : ComputableInPolyTime (fun q : Q2 ↦ q.1.1.1.1) encQ2 encUnary :=
        hn'.comp (fst _ _)
      have ht2 : ComputableInPolyTime (fun q : Q2 ↦ erCopyCount q.1.1.1.1) encQ2 encUnary :=
        ht'.comp (fst _ _)
      have he2 : ComputableInPolyTime (fun q : Q2 ↦ q.2.2) encQ2 encUnary := by fun_prop
      have hv2 : ComputableInPolyTime (fun q : Q2 ↦ q.1.2) encQ2 encUnary := by fun_prop
      have hu2 : ComputableInPolyTime (fun q : Q2 ↦ q.2.1.1) encQ2 encUnary := by fun_prop
      have hw2 : ComputableInPolyTime (fun q : Q2 ↦ q.2.1.2) encQ2 encUnary := by fun_prop
      have hrt2 : ComputableInPolyTime
          (fun q : Q2 ↦ List.range (erCopyCount q.1.1.1.1)) encQ2 (encList encUnary) :=
        range.comp ht2
      have hlist : ComputableInPolyTime
          (fun q : Q2 ↦
            (List.range (erCopyCount q.1.1.1.1)).map
              (fun k ↦ erResE q.1.1.1.1 (erCopyCount q.1.1.1.1) q.2.2 k))
          encQ2 (encList encNat) := by
        refine mapWith
          (f := fun z : ((ℕ × ℕ) × ℕ) × ℕ ↦ erResE z.1.1.1 z.1.1.2 z.1.2 z.2)
          (par := fun q ↦ ((q.1.1.1.1, erCopyCount q.1.1.1.1), q.2.2)) ?_
          ((hn2.prod ht2).prod he2) hrt2
        let encZ := encPair (encPair (encPair encUnary encUnary) encUnary) encUnary
        have hfn : ComputableInPolyTime (fun z : ((ℕ × ℕ) × ℕ) × ℕ ↦ z.1.1.1) encZ encUnary := by
          fun_prop
        have hft : ComputableInPolyTime (fun z : ((ℕ × ℕ) × ℕ) × ℕ ↦ z.1.1.2) encZ encUnary := by
          fun_prop
        have hfe : ComputableInPolyTime (fun z : ((ℕ × ℕ) × ℕ) × ℕ ↦ z.1.2) encZ encUnary := by
          fun_prop
        have hfk : ComputableInPolyTime (fun z : ((ℕ × ℕ) × ℕ) × ℕ ↦ z.2) encZ encUnary := by
          fun_prop
        exact unary_to_binary.comp (unary_add.comp
          ((unary_add.comp (hfn.prod (unary_mul.comp (hfe.prod hft)))).prod hfk))
      have hguard : ComputableInPolyTime
          (fun q : Q2 ↦ decide (q.2.1.1 = q.1.2 ∨ q.2.1.2 = q.1.2))
          encQ2 encBool := decide_or (hu2.decide_eq' hv2) (hw2.decide_eq' hv2)
      simpa only [Bool.decide_iff] using ite' hguard hlist (const [])
    exact (listAppend encNat).comp (((listAppend encNat).comp (hC.prod hEv)).prod hF)
  have hxPref : ComputableInPolyTime
      (fun p : (ℕ × List (ℕ × ℕ)) × ℕ ↦
        [(List.range (p.1.2.length * erCopyCount p.1.1)).map (p.1.1 + ·)])
      encIn (encList (encList encNat)) := by
    have hinner : ComputableInPolyTime
        (fun p : (ℕ × List (ℕ × ℕ)) × ℕ ↦
          (List.range (p.1.2.length * erCopyCount p.1.1)).map (p.1.1 + ·))
        encIn (encList encNat) := by
      simpa only [Function.comp_def] using
        mapWith (unary_to_binary.comp unary_add) hn (range.comp hmt)
    exact (cons (encList encNat)).comp (hinner.prod (const []))
  exact (listAppend (encList encNat)).comp (hV.prod hxPref)

private lemma computableInPolyTime_erQuotas :
    ComputableInPolyTime
      (fun p : (ℕ × List (ℕ × ℕ)) × ℕ ↦
        List.replicate p.1.1 1 ++ [p.1.2.length * erCopyCount p.1.1])
      (encPair (encPair encUnary (encList (encPair encUnary encUnary))) encUnary)
      (encList encNat) := by
  let encIn := encPair (encPair encUnary (encList (encPair encUnary encUnary))) encUnary
  have hn : ComputableInPolyTime (fun p : (ℕ × List (ℕ × ℕ)) × ℕ ↦ p.1.1) encIn encUnary := by
    fun_prop
  have hmt := computableInPolyTime_erProdLen
  have hrange_u : ComputableInPolyTime (fun p : (ℕ × List (ℕ × ℕ)) × ℕ ↦ List.range p.1.1)
      encIn (encList encUnary) := range.comp hn
  have hones : ComputableInPolyTime
      (fun p : (ℕ × List (ℕ × ℕ)) × ℕ ↦ List.replicate p.1.1 1) encIn (encList encNat) := by
    have heq : (fun p : (ℕ × List (ℕ × ℕ)) × ℕ ↦ List.replicate p.1.1 1) =
        fun p ↦ (List.range p.1.1).map (fun _ ↦ 1) := funext fun p ↦ by simp [List.map_const']
    rw [heq]
    exact mapWith (encP := encBool) (const 1) (const true) hrange_u
  have hmtB : ComputableInPolyTime
      (fun p : (ℕ × List (ℕ × ℕ)) × ℕ ↦ p.1.2.length * erCopyCount p.1.1) encIn encNat :=
    unary_to_binary.comp hmt
  have hlast : ComputableInPolyTime
      (fun p : (ℕ × List (ℕ × ℕ)) × ℕ ↦ [p.1.2.length * erCopyCount p.1.1])
      encIn (encList encNat) :=
    (cons encNat).comp (hmtB.prod (const []))
  exact (listAppend encNat).comp (hones.prod hlast)

/-- Polynomial-time computability of `erRawInstance` on unary-encoded `(n, edges, K)`. -/
theorem computableInPolyTime_erRawInstance :
    ComputableInPolyTime
      (fun p : (ℕ × List (ℕ × ℕ)) × ℕ ↦ erRawInstance p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary (encList (encPair encUnary encUnary))) encUnary)
      encRawHRLQInstance := by
  let encIn := encPair (encPair encUnary (encList (encPair encUnary encUnary))) encUnary
  have hn : ComputableInPolyTime (fun p : (ℕ × List (ℕ × ℕ)) × ℕ ↦ p.1.1) encIn encUnary := by
    fun_prop
  have hmt := computableInPolyTime_erProdLen
  have hnumR : ComputableInPolyTime
      (fun p : (ℕ × List (ℕ × ℕ)) × ℕ ↦ p.1.1 + p.1.2.length * erCopyCount p.1.1) encIn encNat :=
    unary_to_binary.comp (unary_add.comp (hn.prod hmt))
  have hnumH : ComputableInPolyTime
      (fun p : (ℕ × List (ℕ × ℕ)) × ℕ ↦ p.1.1 + 1) encIn encNat :=
    unary_to_binary.comp (unary_add.comp (hn.prod (const 1)))
  exact computableInPolyTime_rawHRLQInstance_mk hnumR hnumH computableInPolyTime_erResPrefs
    computableInPolyTime_erHospPrefs computableInPolyTime_erQuotas computableInPolyTime_erQuotas

end PolyTime

end Papers.arxiv_2110_15559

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

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import Papers.arxiv_2110_15559.Defs

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Minimum-Envy-Pair HRLQ Reduction from Vertex Cover (Section 3)

Combinatorial reduction from Vertex Cover to 0-1 Min-EP HRLQ and proofs of Lemmas 1–3
(`lem:perfect`, `lem:yes-ep`, `lem:no-ep`) in Section 3 of Changyong Hu and Vijay K. Garg,
*"Minimal Envy Matchings in the Hospitals/Residents Problem with Lower Quotas"*
(`arXiv:2110.15559`, `main.tex:123-240`).

## Main definitions

- `Papers.arxiv_2110_15559.ValidUndirectedEdges`: duplicate-free list of ordered edges
  `(i, j)` with `i < j < n`.
- `Papers.arxiv_2110_15559.epRawInstance`: raw 0-1 HRLQ instance constructed from `(n, edges, K)`
  with `l = n^2 + 1`, residents `C ∪ F ∪ S`, hospitals `V ∪ T`, and all quotas `[1, 1]`.
- `Papers.arxiv_2110_15559.epGadgetM0`, `Papers.arxiv_2110_15559.epGadgetM1`: the two canonical
  perfect matchings `M^{i,j}_0` and `M^{i,j}_1` on edge gadget `g_{i,j}` (`main.tex:183-188`).

## Main results

- `Papers.arxiv_2110_15559.epRawInstance_isValid`: well-formedness and 0-1 quota property of
  `epRawInstance`.
- `Papers.arxiv_2110_15559.lemma_perfect`: **Lemma 1** (`lem:perfect`, `main.tex:209-214`):
  `M^{i,j}_0` and `M^{i,j}_1` are the unique perfect matchings between `S^{i,j}` and `T^{i,j}`, and
  each admits a unique envy-pair in `S^{i,j} × T^{i,j}` (`(s^{i,j}_{1,1}, t^{i,j}_{0,2})` and
  `(s^{i,j}_{0,1}, t^{i,j}_{0,1})`, respectively).
- `Papers.arxiv_2110_15559.lemma_yes_ep`: **Lemma 2** (`lem:yes-ep`, `main.tex:218-225`): if the
  graph has a vertex cover of size at most `K`, then `I` admits a feasible matching with at most
  `n^2 + m` envy-pairs (and the same number of blocking pairs).
- `Papers.arxiv_2110_15559.lemma_no_ep`: **Lemma 3** (`lem:no-ep`, `main.tex:227-234`): if the
  graph has no vertex cover of size at most `K`, then every feasible matching of `I` has at least
  `n^2 + m + 1` envy-pairs.
-/

public section

namespace Papers.arxiv_2110_15559

open Cslib.Algorithms.Lean.StableMatching

/-! ### 1. Undirected Edge Lists and Vertex Covers -/

/-- A canonical undirected edge list on vertices `0, ..., n - 1`: duplicate-free pairs `(i, j)`
with `i < j < n`. -/
@[expose] def ValidUndirectedEdges (n : ℕ) (edges : List (ℕ × ℕ)) : Prop :=
  edges.Nodup ∧ ∀ e ∈ edges, e.1 < e.2 ∧ e.2 < n

/-- A vertex cover `Vc ⊆ Fin n` meets every edge in `edges`. -/
@[expose] def IsEdgeListCover {n : ℕ} (edges : List (ℕ × ℕ)) (Vc : Finset (Fin n)) : Prop :=
  ∀ e ∈ edges, ∃ (hu : e.1 < n) (hv : e.2 < n), (⟨e.1, hu⟩ : Fin n) ∈ Vc ∨ (⟨e.2, hv⟩ : Fin n) ∈ Vc

/-- If a valid edge list is nonempty, then `2 ≤ n` and hence `5 ≤ n^2 + 1`. -/
theorem two_le_of_validUndirectedEdges_pos {n : ℕ} {edges : List (ℕ × ℕ)}
    (he : ValidUndirectedEdges n edges) (hm : 0 < edges.length) : 2 ≤ n := by
  have hmem : edges[0]'hm ∈ edges := List.getElem_mem hm
  have := he.2 _ hmem
  omega

/-! ### 2. Index Layout and Preference Construction -/

/-- Gadget parameter `l = n^2 + 1` (`main.tex:132`). -/
abbrev epGadgetLen (n : ℕ) : ℕ := n * n + 1

/-- Index of resident `s^{e}_{b, a+1}` in `S` (`e < m`, `b ∈ {0, 1}`, `a < l`). -/
abbrev epResS (n l e b a : ℕ) : ℕ := n + (2 * e + b) * l + a

/-- Index of hospital `t^{e}_{b, a+1}` in `T` (`e < m`, `b ∈ {0, 1}`, `a < l`). -/
abbrev epHospT (n l e b a : ℕ) : ℕ := n + (2 * e + b) * l + a

/-- Exact arithmetic identity `epGadgetLen n = n * n + 1`. -/
theorem epGadgetLen_eq_sq_add_one (n : ℕ) : epGadgetLen n = n * n + 1 := rfl

/-- Exact arithmetic identity for gadget resident indices `epResS`. -/
theorem epResS_eq_add (n l e b a : ℕ) : epResS n l e b a = n + (2 * e + b) * l + a := rfl

/-- Exact arithmetic identity for gadget hospital indices `epHospT`. -/
theorem epHospT_eq_add (n l e b a : ℕ) : epHospT n l e b a = n + (2 * e + b) * l + a := rfl

/-- `epResS` is strictly less than `n + 2 * m * l` when `e < m`, `b < 2`, `a < l`. -/
theorem epResS_lt {n l m e b a : ℕ} (he : e < m) (hb : b < 2) (ha : a < l) :
    epResS n l e b a < n + 2 * m * l := by
  unfold epResS
  have h1 : 2 * e + b + 1 ≤ 2 * m := by omega
  have h2 : (2 * e + b + 1) * l ≤ 2 * m * l := Nat.mul_le_mul_right l h1
  nlinarith

/-- `epResS` is injective in `(e, b, a)` for `b < 2` and `a < l`. -/
theorem epResS_inj {n l e₁ b₁ a₁ e₂ b₂ a₂ : ℕ}
    (hb₁ : b₁ < 2) (hb₂ : b₂ < 2) (ha₁ : a₁ < l) (ha₂ : a₂ < l)
    (h : epResS n l e₁ b₁ a₁ = epResS n l e₂ b₂ a₂) :
    e₁ = e₂ ∧ b₁ = b₂ ∧ a₁ = a₂ := by
  unfold epResS at h
  have hmul : (2 * e₁ + b₁) * l + a₁ = (2 * e₂ + b₂) * l + a₂ := by omega
  have hl : 0 < l := by omega
  have hq : 2 * e₁ + b₁ = 2 * e₂ + b₂ := by
    have h1 := congrArg (· / l) hmul
    rw [Nat.mul_comm (2 * e₁ + b₁) l, Nat.mul_comm (2 * e₂ + b₂) l, Nat.mul_add_div hl,
      Nat.mul_add_div hl, Nat.div_eq_of_lt ha₁, Nat.div_eq_of_lt ha₂] at h1
    omega
  have hr : a₁ = a₂ := by
    rw [hq] at hmul
    omega
  exact ⟨by omega, by omega, hr⟩

/-- Preference list of resident `s^{e}_{0, a+1}` (`main.tex:150-154`). -/
@[expose] def epResPrefS0 (n l e u a : ℕ) : List ℕ :=
  if a = 0 then
    [epHospT n l e 0 0, u, epHospT n l e 1 0]
  else
    [epHospT n l e 0 a, u, epHospT n l e 0 ((a + 1) % l)]

/-- Preference list of resident `s^{e}_{1, a+1}` (`main.tex:155-159`). -/
@[expose] def epResPrefS1 (n l e v a : ℕ) : List ℕ :=
  if a = 0 then
    [epHospT n l e 0 1, v, epHospT n l e 1 1]
  else
    [epHospT n l e 1 a, v, epHospT n l e 1 ((a + 1) % l)]

/-- Preference list of hospital `t^{e}_{0, a+1}` (`main.tex:166-170`). -/
@[expose] def epHospPrefT0 (n l e a : ℕ) : List ℕ :=
  if a = 0 then
    [epResS n l e 0 0, epResS n l e 0 (l - 1)]
  else if a = 1 then
    [epResS n l e 1 0, epResS n l e 0 1]
  else
    [epResS n l e 0 (a - 1), epResS n l e 0 a]

/-- Preference list of hospital `t^{e}_{1, a+1}` (`main.tex:171-175`). -/
@[expose] def epHospPrefT1 (n l e a : ℕ) : List ℕ :=
  if a = 0 then
    [epResS n l e 0 0, epResS n l e 1 (l - 1)]
  else
    [epResS n l e 1 (a - 1), epResS n l e 1 a]

/-- Residents in `S` acceptable to vertex hospital `v` (`[[S_v]]` in `main.tex:165, 177`). -/
@[expose] def epIncidentS (n : ℕ) (edges : List (ℕ × ℕ)) (l v : ℕ) : List ℕ :=
  edges.zipIdx.flatMap fun p ↦
    (if p.1.1 = v then (List.range l).map (fun a ↦ epResS n l p.2 0 a) else []) ++
    (if p.1.2 = v then (List.range l).map (fun a ↦ epResS n l p.2 1 a) else [])

/-- Preference list of vertex hospital `v`: `[[C]] [[S_v]] [[F]]` (`main.tex:165`). -/
@[expose] def epHospPrefV (n : ℕ) (edges : List (ℕ × ℕ)) (K v : ℕ) : List ℕ :=
  List.range K ++ epIncidentS n edges (epGadgetLen n) v ++ (List.range (n - K)).map (K + ·)

/-- All resident preference lists of the Vertex Cover reduction (`main.tex:147-160`). -/
@[expose] def epResPrefs (n : ℕ) (edges : List (ℕ × ℕ)) : List (List ℕ) :=
  let l := epGadgetLen n
  List.replicate n (List.range n) ++
    edges.zipIdx.flatMap fun p ↦
      (List.range l).map (epResPrefS0 n l p.2 p.1.1) ++
      (List.range l).map (epResPrefS1 n l p.2 p.1.2)

/-- All hospital preference lists of the Vertex Cover reduction (`main.tex:164-176`). -/
@[expose] def epHospPrefs (n : ℕ) (edges : List (ℕ × ℕ)) (K : ℕ) : List (List ℕ) :=
  let l := epGadgetLen n
  (List.range n).map (epHospPrefV n edges K) ++
    (List.range edges.length).flatMap fun e ↦
      (List.range l).map (epHospPrefT0 n l e) ++
      (List.range l).map (epHospPrefT1 n l e)

/-- The raw 0-1 HRLQ instance constructed from `(n, edges, K)` (`main.tex:132-178`). -/
@[expose] def epRawInstance (n : ℕ) (edges : List (ℕ × ℕ)) (K : ℕ) : RawHRLQInstance :=
  let N := n + 2 * edges.length * epGadgetLen n
  { numResidents := N
    numHospitals := N
    resPrefs := epResPrefs n edges
    hospPrefs := epHospPrefs n edges K
    lowers := List.replicate N 1
    uppers := List.replicate N 1 }

/-! ### 3. List Indexing and Validity Helpers -/

lemma length_flatMap_const {α β : Type*} (xs : List α) (f : α → List β) (c : ℕ)
    (h : ∀ x ∈ xs, (f x).length = c) : (xs.flatMap f).length = xs.length * c := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons,
      h x List.mem_cons_self, ih fun y hy ↦ h y (List.mem_cons_of_mem x hy)]
    ring

/-- Internal helper `getElem_flatMap_const` for the split verification module. -/
lemma getElem_flatMap_const {α β : Type*} (xs : List α) (f : α → List β) (c : ℕ)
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
        (by rw [length_flatMap_const xs f c (fun y hy ↦ hf y (List.mem_cons_of_mem x hy))]
            have hi' : i < xs.length := Nat.lt_of_succ_lt_succ hi
            nlinarith)

/-- Internal helper `length_epResPrefs` for the split verification module. -/
lemma length_epResPrefs (n : ℕ) (edges : List (ℕ × ℕ)) :
    (epResPrefs n edges).length = n + 2 * edges.length * epGadgetLen n := by
  unfold epResPrefs
  rw [List.length_append, List.length_replicate,
    length_flatMap_const _ _ (2 * epGadgetLen n) (fun _ _ ↦ by simp; ring),
    List.length_zipIdx]
  ring

/-- Internal helper `length_epHospPrefs` for the split verification module. -/
lemma length_epHospPrefs (n : ℕ) (edges : List (ℕ × ℕ)) (K : ℕ) :
    (epHospPrefs n edges K).length = n + 2 * edges.length * epGadgetLen n := by
  unfold epHospPrefs
  rw [List.length_append, List.length_map, List.length_range,
    length_flatMap_const _ _ (2 * epGadgetLen n) (fun _ _ ↦ by simp; ring),
    List.length_range]
  ring

/-- Internal helper `getElem_epResPrefs_lt` for the split verification module. -/
lemma getElem_epResPrefs_lt {n : ℕ} {edges : List (ℕ × ℕ)} {r : ℕ} (hr : r < n)
    (hlt : r < (epResPrefs n edges).length) :
    (epResPrefs n edges)[r]'hlt = List.range n := by
  dsimp only [epResPrefs] at hlt ⊢
  rw [List.getElem_append_left (by simp [hr]), List.getElem_replicate]

/-- Internal helper `getElem_epResPrefs_S` for the split verification module. -/
lemma getElem_epResPrefs_S {n : ℕ} {edges : List (ℕ × ℕ)} {e b a : ℕ}
    (he : e < edges.length) (hb : b < 2) (ha : a < epGadgetLen n)
    (hlt : epResS n (epGadgetLen n) e b a < (epResPrefs n edges).length) :
    (epResPrefs n edges)[epResS n (epGadgetLen n) e b a]'hlt =
      if b = 0 then epResPrefS0 n (epGadgetLen n) e (edges[e]'he).1 a
      else epResPrefS1 n (epGadgetLen n) e (edges[e]'he).2 a := by
  dsimp only [epResPrefs] at hlt ⊢
  have hge : (List.replicate n (List.range n)).length ≤ epResS n (epGadgetLen n) e b a := by
    simp [epResS]; omega
  rw [List.getElem_append_right hge]
  have hsub : epResS n (epGadgetLen n) e b a - (List.replicate n (List.range n)).length =
      e * (2 * epGadgetLen n) + (b * epGadgetLen n + a) := by
    simp only [epResS, List.length_replicate]
    ring_nf
    omega
  simp_rw [hsub]
  have hbj : b * epGadgetLen n + a < 2 * epGadgetLen n := by nlinarith
  rw [getElem_flatMap_const _ _ (2 * epGadgetLen n) (fun _ _ ↦ by simp; ring) e
    (b * epGadgetLen n + a) (by simp [he]) hbj]
  simp only [List.getElem_zipIdx, Nat.zero_add]
  rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl
  · simp only [Nat.zero_mul, Nat.zero_add, ↓reduceIte]
    rw [List.getElem_append_left (by simp [ha])]
    simp [List.getElem_map, List.getElem_range]
  · simp only [Nat.one_mul, one_ne_zero, ↓reduceIte]
    rw [List.getElem_append_right (by simp)]
    simp [List.getElem_map, List.getElem_range]

/-- Internal helper `getElem_epHospPrefs_V` for the split verification module. -/
lemma getElem_epHospPrefs_V {n K : ℕ} {edges : List (ℕ × ℕ)} {v : ℕ} (hv : v < n)
    (hlt : v < (epHospPrefs n edges K).length) :
    (epHospPrefs n edges K)[v]'hlt = epHospPrefV n edges K v := by
  dsimp only [epHospPrefs] at hlt ⊢
  rw [List.getElem_append_left (by simp [hv])]
  simp [List.getElem_map, List.getElem_range]

/-- Internal helper `getElem_epHospPrefs_T` for the split verification module. -/
lemma getElem_epHospPrefs_T {n K : ℕ} {edges : List (ℕ × ℕ)} {e b a : ℕ}
    (he : e < edges.length) (hb : b < 2) (ha : a < epGadgetLen n)
    (hlt : epHospT n (epGadgetLen n) e b a < (epHospPrefs n edges K).length) :
    (epHospPrefs n edges K)[epHospT n (epGadgetLen n) e b a]'hlt =
      if b = 0 then epHospPrefT0 n (epGadgetLen n) e a
      else epHospPrefT1 n (epGadgetLen n) e a := by
  dsimp only [epHospPrefs] at hlt ⊢
  have hge : ((List.range n).map (epHospPrefV n edges K)).length ≤
      epHospT n (epGadgetLen n) e b a := by
    simp [epHospT]; omega
  rw [List.getElem_append_right hge]
  have hsub : epHospT n (epGadgetLen n) e b a -
      ((List.range n).map (epHospPrefV n edges K)).length =
      e * (2 * epGadgetLen n) + (b * epGadgetLen n + a) := by
    simp only [epHospT, List.length_map, List.length_range]
    ring_nf
    omega
  simp_rw [hsub]
  have hbj : b * epGadgetLen n + a < 2 * epGadgetLen n := by nlinarith
  rw [getElem_flatMap_const _ _ (2 * epGadgetLen n) (fun _ _ ↦ by simp; ring) e
    (b * epGadgetLen n + a) (by simp [he]) hbj]
  simp only [List.getElem_range]
  rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl
  · simp only [Nat.zero_mul, Nat.zero_add, ↓reduceIte]
    rw [List.getElem_append_left (by simp [ha])]
    simp [List.getElem_map, List.getElem_range]
  · simp only [Nat.one_mul, one_ne_zero, ↓reduceIte]
    rw [List.getElem_append_right (by simp)]
    simp [List.getElem_map, List.getElem_range]

/-- Internal helper `decode_ge_n` for the split verification module. -/
lemma decode_ge_n {n l m x : ℕ} (hl : 0 < l) (hx_ge : n ≤ x) (hx_lt : x < n + 2 * m * l) :
    ∃ e b a, e < m ∧ b < 2 ∧ a < l ∧ x = epResS n l e b a := by
  let q := (x - n) / l
  let a := (x - n) % l
  have ha : a < l := Nat.mod_lt _ hl
  have hq_lt : q < 2 * m := by
    rw [Nat.div_lt_iff_lt_mul hl]
    omega
  refine ⟨q / 2, q % 2, a, by omega, by omega, ha, ?_⟩
  unfold epResS
  have h1 : 2 * (q / 2) + q % 2 = q := by omega
  have h2 : q * l + a = x - n := by
    have hdiv := Nat.div_add_mod (x - n) l
    dsimp only [q, a]
    nlinarith
  rw [h1]
  omega

/-- Internal helper `mem_epIncidentS_iff` for the split verification module. -/
lemma mem_epIncidentS_iff {n : ℕ} {edges : List (ℕ × ℕ)} {l v r : ℕ} :
    r ∈ epIncidentS n edges l v ↔
      ∃ (e : ℕ) (he : e < edges.length), ∃ a < l,
        (((edges[e]'he).1 = v ∧ r = epResS n l e 0 a) ∨
         ((edges[e]'he).2 = v ∧ r = epResS n l e 1 a)) := by
  unfold epIncidentS
  simp only [List.mem_flatMap, List.mem_append, List.mem_zipIdx_iff_getElem?]
  constructor
  · rintro ⟨⟨edge, e⟩, hget, hmem⟩
    dsimp only at hget hmem
    obtain ⟨he_lt, hedge⟩ := List.getElem?_eq_some_iff.1 hget
    subst hedge
    rcases hmem with h0 | h1
    · split_ifs at h0 with h1v
      · simp only [List.mem_map, List.mem_range] at h0
        rcases h0 with ⟨a, ha, rfl⟩
        exact ⟨e, he_lt, a, ha, Or.inl ⟨h1v, rfl⟩⟩
      · simp at h0
    · split_ifs at h1 with h2v
      · simp only [List.mem_map, List.mem_range] at h1
        rcases h1 with ⟨a, ha, rfl⟩
        exact ⟨e, he_lt, a, ha, Or.inr ⟨h2v, rfl⟩⟩
      · simp at h1
  · rintro ⟨e, he, a, ha, ⟨h1v, rfl⟩ | ⟨h2v, rfl⟩⟩
    · refine ⟨(edges[e]'he, e), by simp [List.getElem?_eq_getElem he], Or.inl ?_⟩
      simp only [h1v, ↓reduceIte, List.mem_map, List.mem_range]
      exact ⟨a, ha, rfl⟩
    · refine ⟨(edges[e]'he, e), by simp [List.getElem?_eq_getElem he], Or.inr ?_⟩
      simp only [h2v, ↓reduceIte, List.mem_map, List.mem_range]
      exact ⟨a, ha, rfl⟩

/-- Internal helper `epIncidentS_nodup` for the split verification module. -/
lemma epIncidentS_nodup {n : ℕ} {edges : List (ℕ × ℕ)} (hv : ValidUndirectedEdges n edges)
    (l v : ℕ) : (epIncidentS n edges l v).Nodup := by
  unfold epIncidentS
  rw [List.nodup_flatMap]
  refine ⟨?_, ?_⟩
  · intro ⟨edge, e⟩ hp
    have hmem_e : edge ∈ edges := by
      rw [List.mem_zipIdx_iff_getElem?] at hp
      exact List.mem_of_getElem? hp
    have hlt : edge.1 < edge.2 := (hv.2 edge hmem_e).1
    rw [List.nodup_append]
    refine ⟨?_, ?_, ?_⟩
    · split_ifs
      · refine List.nodup_range.map ?_
        intro a₁ a₂ h
        dsimp only [epResS] at h
        omega
      · exact List.nodup_nil
    · split_ifs
      · refine List.nodup_range.map ?_
        intro a₁ a₂ h
        dsimp only [epResS] at h
        omega
      · exact List.nodup_nil
    · intro x hx₁ y hy₂
      split_ifs at hx₁ hy₂ with h1 h2
      · dsimp only at h1 h2; omega
      · simp at hy₂
      · simp at hx₁
      · simp at hx₁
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
      have := h₁.symm.trans h₂
      exact hne (Prod.ext (Option.some.inj this) rfl)
    have parse : ∀ {edge : ℕ × ℕ} {e : ℕ},
        x ∈ (if edge.1 = v then (List.range l).map (fun a ↦ epResS n l e 0 a) else []) ++
            (if edge.2 = v then (List.range l).map (fun a ↦ epResS n l e 1 a) else []) →
        ∃ b < 2, ∃ a < l, x = epResS n l e b a := by
      intro edge e hx
      rw [List.mem_append] at hx
      rcases hx with h0 | h1
      · split_ifs at h0
        · simp only [List.mem_map, List.mem_range] at h0
          rcases h0 with ⟨a, ha, rfl⟩
          exact ⟨0, by omega, a, ha, rfl⟩
        · simp at h0
      · split_ifs at h1
        · simp only [List.mem_map, List.mem_range] at h1
          rcases h1 with ⟨a, ha, rfl⟩
          exact ⟨1, by omega, a, ha, rfl⟩
        · simp at h1
    rcases parse hx₁ with ⟨b₁, hb₁, a₁, ha₁, hx1⟩
    rcases parse hx₂ with ⟨b₂, hb₂, a₂, ha₂, hx2⟩
    have := epResS_inj hb₁ hb₂ ha₁ ha₂ (hx1.symm.trans hx2)
    exact he_ne this.1

/-- Resident preference lists of `epRawInstance`. -/
theorem epRawInstance_resPrefs (n : ℕ) (edges : List (ℕ × ℕ)) (K : ℕ) :
    (epRawInstance n edges K).resPrefs = epResPrefs n edges := rfl

/-- Hospital preference lists of `epRawInstance`. -/
theorem epRawInstance_hospPrefs (n : ℕ) (edges : List (ℕ × ℕ)) (K : ℕ) :
    (epRawInstance n edges K).hospPrefs = epHospPrefs n edges K := rfl

/-- Mutual-acceptability verification for `epRawInstance`. -/
private lemma epRawInstance_mutual_accept {n K : ℕ} {edges : List (ℕ × ℕ)}
    (hedges : ValidUndirectedEdges n edges) (hK : K ≤ n) :
    ∀ r (hr : r < n + 2 * edges.length * epGadgetLen n)
      h (hh : h < n + 2 * edges.length * epGadgetLen n),
      h ∈ (epResPrefs n edges)[r]'(by rw [length_epResPrefs]; exact hr) ↔
        r ∈ (epHospPrefs n edges K)[h]'(by rw [length_epHospPrefs]; exact hh) := by
  have hl_pos : 0 < epGadgetLen n := by unfold epGadgetLen; omega
  intro r hr h hh
  by_cases hrn : r < n
  · by_cases hhn : h < n
    · simp only [getElem_epResPrefs_lt hrn, getElem_epHospPrefs_V hhn]
      unfold epHospPrefV
      simp only [List.mem_range, List.mem_append, List.mem_map, hhn, true_iff]
      by_cases hrK : r < K
      · exact Or.inl (Or.inl hrK)
      · exact Or.inr ⟨r - K, by omega, by omega⟩
    · rcases decode_ge_n hl_pos (by omega) hh with ⟨e, b, a, he, hb, ha, rfl⟩
      simp only [getElem_epResPrefs_lt hrn, getElem_epHospPrefs_T he hb ha]
      have hL : ¬ epResS n (epGadgetLen n) e b a ∈ List.range n := by
        rw [List.mem_range]; unfold epResS; omega
      have hR : ¬ r ∈ (if b = 0 then epHospPrefT0 n (epGadgetLen n) e a
          else epHospPrefT1 n (epGadgetLen n) e a) := by
        rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl
        · simp only [↓reduceIte, epHospPrefT0]
          split_ifs <;> simp only [List.mem_cons, List.not_mem_nil, or_false, epResS] <;> omega
        · simp only [one_ne_zero, ↓reduceIte, epHospPrefT1]
          split_ifs <;> simp only [List.mem_cons, List.not_mem_nil, or_false, epResS] <;> omega
      exact iff_of_false hL hR
  · rcases decode_ge_n hl_pos (by omega) hr with ⟨e, b, a, he, hb, ha, rfl⟩
    have hl5 : 5 ≤ epGadgetLen n := by
      have h2 : 2 ≤ n := two_le_of_validUndirectedEdges_pos hedges (by omega)
      unfold epGadgetLen; nlinarith
    by_cases hhn : h < n
    · simp only [getElem_epResPrefs_S he hb ha, getElem_epHospPrefs_V hhn]
      unfold epHospPrefV
      have hnotC : ¬ epResS n (epGadgetLen n) e b a ∈ List.range K := by
        rw [List.mem_range]; unfold epResS; omega
      have hnotF : ¬ epResS n (epGadgetLen n) e b a ∈ (List.range (n - K)).map (K + ·) := by
        simp only [List.mem_map, List.mem_range]; rintro ⟨f, hf, hEq⟩; unfold epResS at hEq; omega
      rw [List.mem_append, List.mem_append, or_iff_left hnotF, or_iff_right hnotC,
        mem_epIncidentS_iff]
      rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl
      · simp only [↓reduceIte, epResPrefS0]
        constructor
        · intro hmem
          have hEq : h = (edges[e]'he).1 := by
            split_ifs at hmem <;>
              simp only [List.mem_cons, List.not_mem_nil, or_false, epHospT] at hmem <;> omega
          exact ⟨e, he, a, ha, Or.inl ⟨hEq.symm, rfl⟩⟩
        · rintro ⟨e', he', a', ha', ⟨hv', hEq⟩ | ⟨_, hEq⟩⟩
          · obtain ⟨rfl, _, rfl⟩ := epResS_inj (by omega) (by omega) ha ha' hEq
            split_ifs <;> simp [hv']
          · obtain ⟨_, h01, _⟩ := epResS_inj (by omega) (by omega) ha ha' hEq
            omega
      · simp only [one_ne_zero, ↓reduceIte, epResPrefS1]
        constructor
        · intro hmem
          have hEq : h = (edges[e]'he).2 := by
            split_ifs at hmem <;>
              simp only [List.mem_cons, List.not_mem_nil, or_false, epHospT] at hmem <;> omega
          exact ⟨e, he, a, ha, Or.inr ⟨hEq.symm, rfl⟩⟩
        · rintro ⟨e', he', a', ha', ⟨_, hEq⟩ | ⟨hv', hEq⟩⟩
          · obtain ⟨_, h10, _⟩ := epResS_inj (by omega) (by omega) ha ha' hEq
            omega
          · obtain ⟨rfl, _, rfl⟩ := epResS_inj (by omega) (by omega) ha ha' hEq
            split_ifs <;> simp [hv']
    · rcases decode_ge_n hl_pos (by omega) hh with ⟨e', b', a', he', hb', ha', rfl⟩
      simp only [getElem_epResPrefs_S he hb ha, getElem_epHospPrefs_T he' hb' ha']
      have hhedge := hedges.2 (edges[e]'he) (List.getElem_mem he)
      have hEqT : ∀ y z : ℕ, y < 2 → z < epGadgetLen n →
          (epHospT n (epGadgetLen n) e' b' a' = epHospT n (epGadgetLen n) e y z ↔
            e' = e ∧ b' = y ∧ a' = z) :=
        fun y z hy hz ↦
          ⟨epResS_inj hb' hy ha' hz, fun ⟨h1, h2, h3⟩ ↦ by subst h1 h2 h3; rfl⟩
      have hEqS : ∀ y z : ℕ, y < 2 → z < epGadgetLen n →
          (epResS n (epGadgetLen n) e b a = epResS n (epGadgetLen n) e' y z ↔
            e = e' ∧ b = y ∧ a = z) :=
        fun y z hy hz ↦
          ⟨epResS_inj hb hy ha hz, fun ⟨h1, h2, h3⟩ ↦ by subst h1 h2 h3; rfl⟩
      have hne_u : epHospT n (epGadgetLen n) e' b' a' ≠ (edges[e]'he).1 := by
        unfold epHospT; omega
      have hne_v : epHospT n (epGadgetLen n) e' b' a' ≠ (edges[e]'he).2 := by
        unfold epHospT; omega
      rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl <;>
      rcases (show b' = 0 ∨ b' = 1 by omega) with rfl | rfl
      · simp only [↓reduceIte, epResPrefS0, epHospPrefT0]
        split_ifs with ha0 ha'0 ha'1 ha'0' ha'1' <;>
          simp only [List.mem_cons, List.not_mem_nil, or_false, hne_u, false_or]
        · rw [hEqT 0 0 (by omega) hl_pos, hEqT 1 0 (by omega) hl_pos,
            hEqS 0 0 (by omega) hl_pos, hEqS 0 (epGadgetLen n - 1) (by omega) (by omega)]
          omega
        · rw [hEqT 0 0 (by omega) hl_pos, hEqT 1 0 (by omega) hl_pos,
            hEqS 1 0 (by omega) hl_pos, hEqS 0 1 (by omega) (by omega)]
          omega
        · rw [hEqT 0 0 (by omega) hl_pos, hEqT 1 0 (by omega) hl_pos,
            hEqS 0 (a' - 1) (by omega) (by omega), hEqS 0 a' (by omega) ha']
          omega
        · rw [hEqT 0 a (by omega) ha,
            hEqT 0 ((a + 1) % epGadgetLen n) (by omega) (Nat.mod_lt _ hl_pos),
            hEqS 0 0 (by omega) hl_pos, hEqS 0 (epGadgetLen n - 1) (by omega) (by omega)]
          have hmod : (a + 1) % epGadgetLen n = 0 ↔ a = epGadgetLen n - 1 := by
            by_cases hal : a + 1 < epGadgetLen n
            · rw [Nat.mod_eq_of_lt hal]; omega
            · have hEq' : a + 1 = epGadgetLen n := by omega
              rw [hEq', Nat.mod_self]; omega
          omega
        · rw [hEqT 0 a (by omega) ha,
            hEqT 0 ((a + 1) % epGadgetLen n) (by omega) (Nat.mod_lt _ hl_pos),
            hEqS 1 0 (by omega) hl_pos, hEqS 0 1 (by omega) (by omega)]
          have hmod : (a + 1) % epGadgetLen n ≠ 1 := by
            by_cases hal : a + 1 < epGadgetLen n
            · rw [Nat.mod_eq_of_lt hal]; omega
            · have hEq' : a + 1 = epGadgetLen n := by omega
              rw [hEq', Nat.mod_self]; omega
          omega
        · rw [hEqT 0 a (by omega) ha,
            hEqT 0 ((a + 1) % epGadgetLen n) (by omega) (Nat.mod_lt _ hl_pos),
            hEqS 0 (a' - 1) (by omega) (by omega), hEqS 0 a' (by omega) ha']
          have hmod : a' = (a + 1) % epGadgetLen n ↔ a = a' - 1 := by
            by_cases hal : a + 1 < epGadgetLen n
            · rw [Nat.mod_eq_of_lt hal]; omega
            · have hEq' : a + 1 = epGadgetLen n := by omega
              rw [hEq', Nat.mod_self]; omega
          omega
      · simp only [↓reduceIte, one_ne_zero, epResPrefS0, epHospPrefT1]
        split_ifs with ha0 ha'0 ha'0' <;>
          simp only [List.mem_cons, List.not_mem_nil, or_false, hne_u, false_or]
        · rw [hEqT 0 0 (by omega) hl_pos, hEqT 1 0 (by omega) hl_pos,
            hEqS 0 0 (by omega) hl_pos, hEqS 1 (epGadgetLen n - 1) (by omega) (by omega)]
          omega
        · rw [hEqT 0 0 (by omega) hl_pos, hEqT 1 0 (by omega) hl_pos,
            hEqS 1 (a' - 1) (by omega) (by omega), hEqS 1 a' (by omega) ha']
          omega
        · rw [hEqT 0 a (by omega) ha,
            hEqT 0 ((a + 1) % epGadgetLen n) (by omega) (Nat.mod_lt _ hl_pos),
            hEqS 0 0 (by omega) hl_pos, hEqS 1 (epGadgetLen n - 1) (by omega) (by omega)]
          omega
        · rw [hEqT 0 a (by omega) ha,
            hEqT 0 ((a + 1) % epGadgetLen n) (by omega) (Nat.mod_lt _ hl_pos),
            hEqS 1 (a' - 1) (by omega) (by omega), hEqS 1 a' (by omega) ha']
          omega
      · simp only [one_ne_zero, ↓reduceIte, epResPrefS1, epHospPrefT0]
        split_ifs with ha0 ha'0 ha'1 ha'0' ha'1' <;>
          simp only [List.mem_cons, List.not_mem_nil, or_false, hne_v, false_or]
        · rw [hEqT 0 1 (by omega) (by omega), hEqT 1 1 (by omega) (by omega),
            hEqS 0 0 (by omega) hl_pos, hEqS 0 (epGadgetLen n - 1) (by omega) (by omega)]
          omega
        · rw [hEqT 0 1 (by omega) (by omega), hEqT 1 1 (by omega) (by omega),
            hEqS 1 0 (by omega) hl_pos, hEqS 0 1 (by omega) (by omega)]
          omega
        · rw [hEqT 0 1 (by omega) (by omega), hEqT 1 1 (by omega) (by omega),
            hEqS 0 (a' - 1) (by omega) (by omega), hEqS 0 a' (by omega) ha']
          omega
        · rw [hEqT 1 a (by omega) ha,
            hEqT 1 ((a + 1) % epGadgetLen n) (by omega) (Nat.mod_lt _ hl_pos),
            hEqS 0 0 (by omega) hl_pos, hEqS 0 (epGadgetLen n - 1) (by omega) (by omega)]
          omega
        · rw [hEqT 1 a (by omega) ha,
            hEqT 1 ((a + 1) % epGadgetLen n) (by omega) (Nat.mod_lt _ hl_pos),
            hEqS 1 0 (by omega) hl_pos, hEqS 0 1 (by omega) (by omega)]
          omega
        · rw [hEqT 1 a (by omega) ha,
            hEqT 1 ((a + 1) % epGadgetLen n) (by omega) (Nat.mod_lt _ hl_pos),
            hEqS 0 (a' - 1) (by omega) (by omega), hEqS 0 a' (by omega) ha']
          omega
      · simp only [one_ne_zero, ↓reduceIte, epResPrefS1, epHospPrefT1]
        split_ifs with ha0 ha'0 ha'0' <;>
          simp only [List.mem_cons, List.not_mem_nil, or_false, hne_v, false_or]
        · rw [hEqT 0 1 (by omega) (by omega), hEqT 1 1 (by omega) (by omega),
            hEqS 0 0 (by omega) hl_pos, hEqS 1 (epGadgetLen n - 1) (by omega) (by omega)]
          omega
        · rw [hEqT 0 1 (by omega) (by omega), hEqT 1 1 (by omega) (by omega),
            hEqS 1 (a' - 1) (by omega) (by omega), hEqS 1 a' (by omega) ha']
          omega
        · rw [hEqT 1 a (by omega) ha,
            hEqT 1 ((a + 1) % epGadgetLen n) (by omega) (Nat.mod_lt _ hl_pos),
            hEqS 0 0 (by omega) hl_pos, hEqS 1 (epGadgetLen n - 1) (by omega) (by omega)]
          have hmod : (a + 1) % epGadgetLen n = 0 ↔ a = epGadgetLen n - 1 := by
            by_cases hal : a + 1 < epGadgetLen n
            · rw [Nat.mod_eq_of_lt hal]; omega
            · have hEq' : a + 1 = epGadgetLen n := by omega
              rw [hEq', Nat.mod_self]; omega
          omega
        · rw [hEqT 1 a (by omega) ha,
            hEqT 1 ((a + 1) % epGadgetLen n) (by omega) (Nat.mod_lt _ hl_pos),
            hEqS 1 (a' - 1) (by omega) (by omega), hEqS 1 a' (by omega) ha']
          have hmod : a' = (a + 1) % epGadgetLen n ↔ a = a' - 1 := by
            by_cases hal : a + 1 < epGadgetLen n
            · rw [Nat.mod_eq_of_lt hal]; omega
            · have hEq' : a + 1 = epGadgetLen n := by omega
              rw [hEq', Nat.mod_self]; omega
          omega

/-- Validity of `epRawInstance n edges K` whenever `edges` is a valid undirected edge list on `n`
vertices and `K ≤ n`. -/
theorem epRawInstance_isValid {n K : ℕ} {edges : List (ℕ × ℕ)}
    (hedges : ValidUndirectedEdges n edges) (hK : K ≤ n) :
    (epRawInstance n edges K).IsValid := by
  dsimp only [epRawInstance]
  have hl_pos : 0 < epGadgetLen n := by unfold epGadgetLen; omega
  have hlenR : (epResPrefs n edges).length = n + 2 * edges.length * epGadgetLen n :=
    length_epResPrefs n edges
  have hlenH : (epHospPrefs n edges K).length = n + 2 * edges.length * epGadgetLen n :=
    length_epHospPrefs n edges K
  have hlenL : (List.replicate (n + 2 * edges.length * epGadgetLen n) 1).length =
      n + 2 * edges.length * epGadgetLen n := List.length_replicate
  have hlenU : (List.replicate (n + 2 * edges.length * epGadgetLen n) 1).length =
      n + 2 * edges.length * epGadgetLen n := List.length_replicate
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
    dsimp only at hr hh ⊢
    by_cases hrn : r < n
    · simp only [getElem_epResPrefs_lt hrn] at hh
      rw [List.mem_range] at hh
      omega
    · rcases decode_ge_n hl_pos (by omega) hr with ⟨e, b, a, he, hb, ha, rfl⟩
      have hedge := hedges.2 (edges[e]'he) (List.getElem_mem he)
      have hl5 : 5 ≤ epGadgetLen n := by
        have h2 : 2 ≤ n := two_le_of_validUndirectedEdges_pos hedges (by omega)
        unfold epGadgetLen; nlinarith
      simp only [getElem_epResPrefs_S he hb ha] at hh
      rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl
      · simp only [↓reduceIte, epResPrefS0] at hh
        split_ifs at hh with ha0
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
          rcases hh with rfl | rfl | rfl
          · exact epResS_lt he (by omega) hl_pos
          · omega
          · exact epResS_lt he (by omega) hl_pos
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
          rcases hh with rfl | rfl | rfl
          · exact epResS_lt he (by omega) ha
          · omega
          · exact epResS_lt he (by omega) (Nat.mod_lt _ hl_pos)
      · simp only [one_ne_zero, ↓reduceIte, epResPrefS1] at hh
        split_ifs at hh with ha0
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
          rcases hh with rfl | rfl | rfl
          · exact epResS_lt he (by omega) (by omega)
          · omega
          · exact epResS_lt he (by omega) (by omega)
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
          rcases hh with rfl | rfl | rfl
          · exact epResS_lt he (by omega) ha
          · omega
          · exact epResS_lt he (by omega) (Nat.mod_lt _ hl_pos)
  · intro h hh r hr
    dsimp only at hh hr ⊢
    by_cases hhn : h < n
    · simp only [getElem_epHospPrefs_V hhn] at hr
      unfold epHospPrefV at hr
      simp only [List.mem_append, List.mem_range, List.mem_map] at hr
      rcases hr with (hC | hS) | ⟨f, hf, rfl⟩
      · omega
      · rw [mem_epIncidentS_iff] at hS
        rcases hS with ⟨e, he, a, ha, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩
        · exact epResS_lt he (by omega) ha
        · exact epResS_lt he (by omega) ha
      · omega
    · rcases decode_ge_n hl_pos (by omega) hh with ⟨e, b, a, he, hb, ha, rfl⟩
      simp only [getElem_epHospPrefs_T he hb ha] at hr
      rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl
      · simp only [↓reduceIte, epHospPrefT0] at hr
        split_ifs at hr with ha0 ha1
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl
          · exact epResS_lt he (by omega) hl_pos
          · exact epResS_lt he (by omega) (by omega)
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl
          · exact epResS_lt he (by omega) hl_pos
          · exact epResS_lt he (by omega) (by omega)
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl
          · exact epResS_lt he (by omega) (by omega)
          · exact epResS_lt he (by omega) ha
      · simp only [one_ne_zero, ↓reduceIte, epHospPrefT1] at hr
        split_ifs at hr with ha0
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl
          · exact epResS_lt he (by omega) hl_pos
          · exact epResS_lt he (by omega) (by omega)
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl
          · exact epResS_lt he (by omega) (by omega)
          · exact epResS_lt he (by omega) ha
  · intro r hr
    dsimp only at hr ⊢
    by_cases hrn : r < n
    · simp only [getElem_epResPrefs_lt hrn]
      exact List.nodup_range
    · rcases decode_ge_n hl_pos (by omega) hr with ⟨e, b, a, he, hb, ha, rfl⟩
      have hedge := hedges.2 (edges[e]'he) (List.getElem_mem he)
      have hl5 : 5 ≤ epGadgetLen n := by
        have h2 : 2 ≤ n := two_le_of_validUndirectedEdges_pos hedges (by omega)
        unfold epGadgetLen; nlinarith
      rcases hedge with ⟨huv, hvn⟩
      simp only [getElem_epResPrefs_S he hb ha]
      rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl
      · simp only [↓reduceIte, epResPrefS0]
        split_ifs with ha0
        · have hstep : (2 * e + 0) * epGadgetLen n < (2 * e + 1) * epGadgetLen n := by nlinarith
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
            not_false_eq_true, List.nodup_nil, and_true, epHospT]
          exact ⟨⟨by omega, by omega⟩, by omega⟩
        · have hmod_ne : a ≠ (a + 1) % epGadgetLen n := by
            by_cases hal : a + 1 < epGadgetLen n
            · rw [Nat.mod_eq_of_lt hal]; omega
            · have : a + 1 = epGadgetLen n := by omega
              rw [this, Nat.mod_self]; omega
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
            not_false_eq_true, List.nodup_nil, and_true, epHospT]
          exact ⟨⟨by omega, by omega⟩, by omega⟩
      · simp only [one_ne_zero, ↓reduceIte, epResPrefS1]
        split_ifs with ha0
        · have hstep : (2 * e + 0) * epGadgetLen n < (2 * e + 1) * epGadgetLen n := by nlinarith
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
            not_false_eq_true, List.nodup_nil, and_true, epHospT]
          exact ⟨⟨by omega, by omega⟩, by omega⟩
        · have hmod_ne : a ≠ (a + 1) % epGadgetLen n := by
            by_cases hal : a + 1 < epGadgetLen n
            · rw [Nat.mod_eq_of_lt hal]; omega
            · have : a + 1 = epGadgetLen n := by omega
              rw [this, Nat.mod_self]; omega
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
            not_false_eq_true, List.nodup_nil, and_true, epHospT]
          exact ⟨⟨by omega, by omega⟩, by omega⟩
  · intro h hh
    dsimp only at hh ⊢
    by_cases hhn : h < n
    · simp only [getElem_epHospPrefs_V hhn]
      unfold epHospPrefV
      rw [List.nodup_append, List.nodup_append]
      refine ⟨⟨List.nodup_range, epIncidentS_nodup hedges (epGadgetLen n) h, ?_⟩, ?_, ?_⟩
      · intro x hx y hy hxy
        subst hxy
        rw [List.mem_range] at hx
        rw [mem_epIncidentS_iff] at hy
        rcases hy with ⟨_, _, _, _, ⟨_, hEq⟩ | ⟨_, hEq⟩⟩ <;> unfold epResS at hEq <;> omega
      · exact List.nodup_range.map fun a b hab ↦ by omega
      · intro x hx y hy hxy
        subst hxy
        simp only [List.mem_map, List.mem_range] at hy
        rcases hy with ⟨f, hf, rfl⟩
        rw [List.mem_append] at hx
        rcases hx with hC | hS
        · rw [List.mem_range] at hC; omega
        · rw [mem_epIncidentS_iff] at hS
          rcases hS with ⟨_, _, _, _, ⟨_, hEq⟩ | ⟨_, hEq⟩⟩ <;> unfold epResS at hEq <;> omega
    · rcases decode_ge_n hl_pos (by omega) hh with ⟨e, b, a, he, hb, ha, rfl⟩
      have hl5 : 5 ≤ epGadgetLen n := by
        have h2 : 2 ≤ n := two_le_of_validUndirectedEdges_pos hedges (by omega)
        unfold epGadgetLen; nlinarith
      simp only [getElem_epHospPrefs_T he hb ha]
      rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl
      · simp only [↓reduceIte, epHospPrefT0]
        split_ifs with ha0 ha1
        · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
            not_false_eq_true, List.nodup_nil, and_true, epResS]
          omega
        · have hstep : (2 * e + 0) * epGadgetLen n + 5 ≤ (2 * e + 1) * epGadgetLen n := by
            nlinarith
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
            not_false_eq_true, List.nodup_nil, and_true, epResS]
          omega
        · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
            not_false_eq_true, List.nodup_nil, and_true, epResS]
          omega
      · simp only [one_ne_zero, ↓reduceIte, epHospPrefT1]
        split_ifs with ha0
        · have hstep : (2 * e + 0) * epGadgetLen n < (2 * e + 1) * epGadgetLen n := by nlinarith
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
            not_false_eq_true, List.nodup_nil, and_true, epResS]
          omega
        · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
            not_false_eq_true, List.nodup_nil, and_true, epResS]
          omega
  · exact epRawInstance_mutual_accept hedges hK
  · intro h hh
    simp


/-- The HRLQ instance associated to `(n, edges, K)`. -/
@[expose] def epInstance {n K : ℕ} {edges : List (ℕ × ℕ)}
    (hedges : ValidUndirectedEdges n edges) (hK : K ≤ n) :
    HRLQInstance (n + 2 * edges.length * epGadgetLen n) (n + 2 * edges.length * epGadgetLen n) :=
  (epRawInstance n edges K).toHRLQInstance (epRawInstance_isValid hedges hK)

/-- Every hospital in `epInstance` has lower quota `1`. -/
theorem epInstance_lower {n K : ℕ} {edges : List (ℕ × ℕ)}
    (hedges : ValidUndirectedEdges n edges) (hK : K ≤ n)
    (h : Fin (n + 2 * edges.length * epGadgetLen n)) :
    (epInstance hedges hK).lower h = 1 :=
  List.getElem_replicate _

/-- Every hospital in `epInstance` has upper quota `1`. -/
theorem epInstance_quota {n K : ℕ} {edges : List (ℕ × ℕ)}
    (hedges : ValidUndirectedEdges n edges) (hK : K ≤ n)
    (h : Fin (n + 2 * edges.length * epGadgetLen n)) :
    (epInstance hedges hK).quota h = 1 :=
  List.getElem_replicate _

/-- Every hospital in `epInstance` has quota `[1, 1]`, so the instance satisfies the 0-1 quota
restriction (`main.tex:144`). -/
theorem epInstance_isZeroOneQuota {n K : ℕ} {edges : List (ℕ × ℕ)}
    (hedges : ValidUndirectedEdges n edges) (hK : K ≤ n) :
    (epInstance hedges hK).IsZeroOneQuota :=
  fun h ↦ Or.inr ⟨epInstance_lower hedges hK h, epInstance_quota hedges hK h⟩

/-- Preference list of `s^{e}_{0, 1}` (`a = 0`). -/
theorem epResPrefS0_zero (n l e u : ℕ) :
    epResPrefS0 n l e u 0 = [epHospT n l e 0 0, u, epHospT n l e 1 0] := rfl

/-- Preference list of `s^{e}_{0, a+1}` for `a ≠ 0`. -/
theorem epResPrefS0_ne_zero {n l e u a : ℕ} (ha : a ≠ 0) :
    epResPrefS0 n l e u a = [epHospT n l e 0 a, u, epHospT n l e 0 ((a + 1) % l)] := by
  simp [epResPrefS0, ha]

/-- Preference list of `s^{e}_{1, 1}` (`a = 0`). -/
theorem epResPrefS1_zero (n l e v : ℕ) :
    epResPrefS1 n l e v 0 = [epHospT n l e 0 1, v, epHospT n l e 1 1] := rfl

/-- Preference list of `s^{e}_{1, a+1}` for `a ≠ 0`. -/
theorem epResPrefS1_ne_zero {n l e v a : ℕ} (ha : a ≠ 0) :
    epResPrefS1 n l e v a = [epHospT n l e 1 a, v, epHospT n l e 1 ((a + 1) % l)] := by
  simp [epResPrefS1, ha]

/-- Preference list of `t^{e}_{0, 1}` (`a = 0`). -/
theorem epHospPrefT0_zero (n l e : ℕ) :
    epHospPrefT0 n l e 0 = [epResS n l e 0 0, epResS n l e 0 (l - 1)] := rfl

/-- Preference list of `t^{e}_{0, 2}` (`a = 1`). -/
theorem epHospPrefT0_one (n l e : ℕ) :
    epHospPrefT0 n l e 1 = [epResS n l e 1 0, epResS n l e 0 1] := rfl

/-- Preference list of `t^{e}_{0, a+1}` for `a ≠ 0` and `a ≠ 1`. -/
theorem epHospPrefT0_ge_two {n l e a : ℕ} (ha0 : a ≠ 0) (ha1 : a ≠ 1) :
    epHospPrefT0 n l e a = [epResS n l e 0 (a - 1), epResS n l e 0 a] := by
  simp [epHospPrefT0, ha0, ha1]

/-- Preference list of `t^{e}_{1, 1}` (`a = 0`). -/
theorem epHospPrefT1_zero (n l e : ℕ) :
    epHospPrefT1 n l e 0 = [epResS n l e 0 0, epResS n l e 1 (l - 1)] := rfl

/-- Preference list of `t^{e}_{1, a+1}` for `a ≠ 0`. -/
theorem epHospPrefT1_ne_zero {n l e a : ℕ} (ha : a ≠ 0) :
    epHospPrefT1 n l e a = [epResS n l e 1 (a - 1), epResS n l e 1 a] := by
  simp [epHospPrefT1, ha]

/-- Concatenation formula for a vertex hospital's preference list `[[C]] [[S_v]] [[F]]`. -/
theorem epHospPrefV_eq_append (n : ℕ) (edges : List (ℕ × ℕ)) (K v : ℕ) :
    epHospPrefV n edges K v =
      List.range K ++ epIncidentS n edges (epGadgetLen n) v ++ (List.range (n - K)).map (K + ·) :=
  rfl

/-! ### 4. Raw Rank Comparison Helpers -/

/-- Rank comparison helper on `RawHRLQInstance.toHRLQInstance`: `idxOf` commutes with `Fin.val`. -/
lemma idxOf_map_fin_val {N : ℕ} (xs : List (Fin N)) (x : Fin N) :
    (xs.map Fin.val).idxOf x.1 = xs.idxOf x := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.map_cons, List.idxOf_cons]
    by_cases h : y = x
    · subst h; simp
    · have h' : y.1 ≠ x.1 := fun heq ↦ h (Fin.ext heq)
      simp [beq_iff_eq, h, h', ih]

/-- Internal helper `resRank_some_eq_raw` for the split verification module. -/
lemma resRank_some_eq_raw {raw : RawHRLQInstance} (hv : raw.IsValid)
    (r : Fin raw.numResidents) (h : Fin raw.numHospitals) :
    (raw.toHRLQInstance hv).resRank r (some h) =
      (raw.resPrefs[r.1]'(by rw [hv.len_resPrefs]; exact r.2)).idxOf h.1 := by
  rw [ManyToOneInstance.resRank_some, ← idxOf_map_fin_val, raw.map_val_resPref hv r]

/-- Internal helper `hospRank_eq_raw` for the split verification module. -/
lemma hospRank_eq_raw {raw : RawHRLQInstance} (hv : raw.IsValid)
    (h : Fin raw.numHospitals) (r : Fin raw.numResidents) :
    (raw.toHRLQInstance hv).hospRank h r =
      (raw.hospPrefs[h.1]'(by rw [hv.len_hospPrefs]; exact h.2)).idxOf r.1 := by
  rw [ManyToOneInstance.hospRank, ← idxOf_map_fin_val, raw.map_val_hospPref hv h]

/-! ### 5. Polynomial-Time Construction of `epRawInstance` -/

section PolyTime

open Turing.MultiTapeTM ComputableInPolyTime

private lemma unary_nextMod_polyTime {α : Type} {encA : α ↪ List Bool}
    {fa fl : α → ℕ}
    (ha : ComputableInPolyTime fa encA encUnary)
    (hl : ComputableInPolyTime fl encA encUnary) :
    ComputableInPolyTime (fun x ↦ if fa x + 1 < fl x then fa x + 1 else 0) encA encUnary := by
  have ha1 : ComputableInPolyTime (fun x ↦ fa x + 1) encA encUnary :=
    unary_add.comp (ha.prod (const 1))
  simpa only [Bool.decide_iff] using ite' (unary_lt' ha1 hl) ha1 (const 0)

private lemma epResPrefS0_polyTime :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ ↦
        if p.2 = 0 then
          [epHospT p.1.1.1 p.1.1.2 p.1.2.2 0 0, p.1.2.1, epHospT p.1.1.1 p.1.1.2 p.1.2.2 1 0]
        else
          [epHospT p.1.1.1 p.1.1.2 p.1.2.2 0 p.2, p.1.2.1,
            epHospT p.1.1.1 p.1.1.2 p.1.2.2 0 (if p.2 + 1 < p.1.1.2 then p.2 + 1 else 0)])
      (encPair (encPair (encPair encUnary encUnary) (encPair encUnary encUnary)) encUnary)
      (encList encNat) := by
  let encIn := encPair (encPair (encPair encUnary encUnary) (encPair encUnary encUnary)) encUnary
  have hn : ComputableInPolyTime (fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ ↦ p.1.1.1) encIn encUnary := by
    fun_prop
  have hl : ComputableInPolyTime (fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ ↦ p.1.1.2) encIn encUnary := by
    fun_prop
  have hu : ComputableInPolyTime (fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ ↦ p.1.2.1) encIn encUnary := by
    fun_prop
  have he : ComputableInPolyTime (fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ ↦ p.1.2.2) encIn encUnary := by
    fun_prop
  have ha : ComputableInPolyTime (fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ ↦ p.2) encIn encUnary := by
    fun_prop
  have mkT (fb fa : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ → ℕ)
      (hfb : ComputableInPolyTime fb encIn encUnary)
      (hfa : ComputableInPolyTime fa encIn encUnary) :
      ComputableInPolyTime
        (fun p ↦ epHospT p.1.1.1 p.1.1.2 p.1.2.2 (fb p) (fa p)) encIn encNat := by
    have h2e : ComputableInPolyTime (fun p ↦ 2 * p.1.2.2) encIn encUnary :=
      unary_mul.comp ((const 2).prod he)
    have h2eb : ComputableInPolyTime (fun p ↦ 2 * p.1.2.2 + fb p) encIn encUnary :=
      unary_add.comp (h2e.prod hfb)
    have hmul : ComputableInPolyTime (fun p ↦ (2 * p.1.2.2 + fb p) * p.1.1.2) encIn encUnary :=
      unary_mul.comp (h2eb.prod hl)
    have hsum1 : ComputableInPolyTime (fun p ↦ p.1.1.1 + (2 * p.1.2.2 +
      fb p) * p.1.1.2) encIn encUnary :=
      unary_add.comp (hn.prod hmul)
    have hsum : ComputableInPolyTime (fun p ↦ p.1.1.1 + (2 * p.1.2.2 + fb p) * p.1.1.2 +
      fa p) encIn encUnary :=
      unary_add.comp (hsum1.prod hfa)
    exact unary_to_binary.comp hsum
  have hmk3 (f1 f2 f3 : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ → ℕ)
      (h1 : ComputableInPolyTime f1 encIn encNat) (h2 : ComputableInPolyTime f2 encIn encNat)
      (h3 : ComputableInPolyTime f3 encIn encNat) :
      ComputableInPolyTime (fun p ↦ [f1 p, f2 p, f3 p]) encIn (encList encNat) :=
    (cons encNat).comp
      (h1.prod ((cons encNat).comp (h2.prod ((cons encNat).comp (h3.prod (const []))))))
  have hc : ComputableInPolyTime (fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ ↦ decide (p.2 = 0))
      encIn encBool :=
    ha.decide_eq' (const 0)
  have hbr1 := hmk3 _ _ _ (mkT _ _ (const 0) (const 0)) (unary_to_binary.comp hu)
    (mkT _ _ (const 1) (const 0))
  have hbr2 := hmk3 _ _ _ (mkT _ _ (const 0) ha) (unary_to_binary.comp hu)
    (mkT _ _ (const 0) (unary_nextMod_polyTime ha hl))
  simpa only [Bool.decide_iff, Function.comp_def] using ite' hc hbr1 hbr2

private lemma epResPrefS1_polyTime :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ ↦
        if p.2 = 0 then
          [epHospT p.1.1.1 p.1.1.2 p.1.2.2 0 1, p.1.2.1, epHospT p.1.1.1 p.1.1.2 p.1.2.2 1 1]
        else
          [epHospT p.1.1.1 p.1.1.2 p.1.2.2 1 p.2, p.1.2.1,
            epHospT p.1.1.1 p.1.1.2 p.1.2.2 1 (if p.2 + 1 < p.1.1.2 then p.2 + 1 else 0)])
      (encPair (encPair (encPair encUnary encUnary) (encPair encUnary encUnary)) encUnary)
      (encList encNat) := by
  let encIn := encPair (encPair (encPair encUnary encUnary) (encPair encUnary encUnary)) encUnary
  have hn : ComputableInPolyTime (fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ ↦ p.1.1.1) encIn encUnary := by
    fun_prop
  have hl : ComputableInPolyTime (fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ ↦ p.1.1.2) encIn encUnary := by
    fun_prop
  have hv : ComputableInPolyTime (fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ ↦ p.1.2.1) encIn encUnary := by
    fun_prop
  have he : ComputableInPolyTime (fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ ↦ p.1.2.2) encIn encUnary := by
    fun_prop
  have ha : ComputableInPolyTime (fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ ↦ p.2) encIn encUnary := by
    fun_prop
  have mkT (fb fa : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ → ℕ)
      (hfb : ComputableInPolyTime fb encIn encUnary)
      (hfa : ComputableInPolyTime fa encIn encUnary) :
      ComputableInPolyTime
        (fun p ↦ epHospT p.1.1.1 p.1.1.2 p.1.2.2 (fb p) (fa p)) encIn encNat := by
    have h2e : ComputableInPolyTime (fun p ↦ 2 * p.1.2.2) encIn encUnary :=
      unary_mul.comp ((const 2).prod he)
    have h2eb : ComputableInPolyTime (fun p ↦ 2 * p.1.2.2 + fb p) encIn encUnary :=
      unary_add.comp (h2e.prod hfb)
    have hmul : ComputableInPolyTime (fun p ↦ (2 * p.1.2.2 + fb p) * p.1.1.2) encIn encUnary :=
      unary_mul.comp (h2eb.prod hl)
    have hsum1 : ComputableInPolyTime (fun p ↦ p.1.1.1 + (2 * p.1.2.2 +
      fb p) * p.1.1.2) encIn encUnary :=
      unary_add.comp (hn.prod hmul)
    have hsum : ComputableInPolyTime (fun p ↦ p.1.1.1 + (2 * p.1.2.2 + fb p) * p.1.1.2 +
      fa p) encIn encUnary :=
      unary_add.comp (hsum1.prod hfa)
    exact unary_to_binary.comp hsum
  have hmk3 (f1 f2 f3 : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ → ℕ)
      (h1 : ComputableInPolyTime f1 encIn encNat) (h2 : ComputableInPolyTime f2 encIn encNat)
      (h3 : ComputableInPolyTime f3 encIn encNat) :
      ComputableInPolyTime (fun p ↦ [f1 p, f2 p, f3 p]) encIn (encList encNat) :=
    (cons encNat).comp
      (h1.prod ((cons encNat).comp (h2.prod ((cons encNat).comp (h3.prod (const []))))))
  have hc : ComputableInPolyTime (fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ ↦ decide (p.2 = 0))
      encIn encBool :=
    ha.decide_eq' (const 0)
  have hbr1 := hmk3 _ _ _ (mkT _ _ (const 0) (const 1)) (unary_to_binary.comp hv)
    (mkT _ _ (const 1) (const 1))
  have hbr2 := hmk3 _ _ _ (mkT _ _ (const 1) ha) (unary_to_binary.comp hv)
    (mkT _ _ (const 1) (unary_nextMod_polyTime ha hl))
  simpa only [Bool.decide_iff, Function.comp_def] using ite' hc hbr1 hbr2

private lemma epHospPrefT0_polyTime :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × ℕ ↦ epHospPrefT0 p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary)
      (encList encNat) := by
  unfold epHospPrefT0
  let encIn := encPair (encPair (encPair encUnary encUnary) encUnary) encUnary
  have hn : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × ℕ ↦ p.1.1.1) encIn encUnary := by
    fun_prop
  have hl : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × ℕ ↦ p.1.1.2) encIn encUnary := by
    fun_prop
  have he : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × ℕ ↦ p.1.2) encIn encUnary := by fun_prop
  have ha : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × ℕ ↦ p.2) encIn encUnary := by fun_prop
  have mkS (fb fa : ((ℕ × ℕ) × ℕ) × ℕ → ℕ)
      (hfb : ComputableInPolyTime fb encIn encUnary)
      (hfa : ComputableInPolyTime fa encIn encUnary) :
      ComputableInPolyTime (fun p ↦ epResS p.1.1.1 p.1.1.2 p.1.2 (fb p) (fa p)) encIn encNat := by
    have h2e : ComputableInPolyTime (fun p ↦ 2 * p.1.2) encIn encUnary :=
      unary_mul.comp ((const 2).prod he)
    have h2eb : ComputableInPolyTime (fun p ↦ 2 * p.1.2 + fb p) encIn encUnary :=
      unary_add.comp (h2e.prod hfb)
    have hmul : ComputableInPolyTime (fun p ↦ (2 * p.1.2 + fb p) * p.1.1.2) encIn encUnary :=
      unary_mul.comp (h2eb.prod hl)
    have hsum1 : ComputableInPolyTime (fun p ↦ p.1.1.1 + (2 * p.1.2 + fb p) * p.1.1.2)
        encIn encUnary :=
      unary_add.comp (hn.prod hmul)
    have hsum : ComputableInPolyTime (fun p ↦ p.1.1.1 + (2 * p.1.2 + fb p) * p.1.1.2 +
      fa p) encIn encUnary :=
      unary_add.comp (hsum1.prod hfa)
    exact unary_to_binary.comp hsum
  have hmk2 (f1 f2 : ((ℕ × ℕ) × ℕ) × ℕ → ℕ)
      (h1 : ComputableInPolyTime f1 encIn encNat) (h2 : ComputableInPolyTime f2 encIn encNat) :
      ComputableInPolyTime (fun p ↦ [f1 p, f2 p]) encIn (encList encNat) :=
    (cons encNat).comp (h1.prod ((cons encNat).comp (h2.prod (const []))))
  have hc0 : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × ℕ ↦ decide (p.2 = 0))
      encIn encBool :=
    ha.decide_eq' (const 0)
  have hc1 : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × ℕ ↦ decide (p.2 = 1))
      encIn encBool :=
    ha.decide_eq' (const 1)
  have hbr0 := hmk2 _ _ (mkS _ _ (const 0) (const 0))
    (mkS _ _ (const 0) (unary_sub.comp (hl.prod (const 1))))
  have hbr1 := hmk2 _ _ (mkS _ _ (const 1) (const 0)) (mkS _ _ (const 0) (const 1))
  have hbr2 := hmk2 _ _ (mkS _ _ (const 0) (unary_sub.comp (ha.prod (const 1))))
    (mkS _ _ (const 0) ha)
  simpa only [Bool.decide_iff, Function.comp_def] using ite' hc0 hbr0 (ite' hc1 hbr1 hbr2)

private lemma epHospPrefT1_polyTime :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × ℕ ↦ epHospPrefT1 p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary)
      (encList encNat) := by
  unfold epHospPrefT1
  let encIn := encPair (encPair (encPair encUnary encUnary) encUnary) encUnary
  have hn : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × ℕ ↦ p.1.1.1) encIn encUnary := by
    fun_prop
  have hl : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × ℕ ↦ p.1.1.2) encIn encUnary := by
    fun_prop
  have he : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × ℕ ↦ p.1.2) encIn encUnary := by fun_prop
  have ha : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × ℕ ↦ p.2) encIn encUnary := by fun_prop
  have mkS (fb fa : ((ℕ × ℕ) × ℕ) × ℕ → ℕ)
      (hfb : ComputableInPolyTime fb encIn encUnary)
      (hfa : ComputableInPolyTime fa encIn encUnary) :
      ComputableInPolyTime (fun p ↦ epResS p.1.1.1 p.1.1.2 p.1.2 (fb p) (fa p)) encIn encNat := by
    have h2e : ComputableInPolyTime (fun p ↦ 2 * p.1.2) encIn encUnary :=
      unary_mul.comp ((const 2).prod he)
    have h2eb : ComputableInPolyTime (fun p ↦ 2 * p.1.2 + fb p) encIn encUnary :=
      unary_add.comp (h2e.prod hfb)
    have hmul : ComputableInPolyTime (fun p ↦ (2 * p.1.2 + fb p) * p.1.1.2) encIn encUnary :=
      unary_mul.comp (h2eb.prod hl)
    have hsum1 : ComputableInPolyTime (fun p ↦ p.1.1.1 + (2 * p.1.2 + fb p) * p.1.1.2)
        encIn encUnary :=
      unary_add.comp (hn.prod hmul)
    have hsum : ComputableInPolyTime (fun p ↦ p.1.1.1 + (2 * p.1.2 + fb p) * p.1.1.2 +
      fa p) encIn encUnary :=
      unary_add.comp (hsum1.prod hfa)
    exact unary_to_binary.comp hsum
  have hmk2 (f1 f2 : ((ℕ × ℕ) × ℕ) × ℕ → ℕ)
      (h1 : ComputableInPolyTime f1 encIn encNat) (h2 : ComputableInPolyTime f2 encIn encNat) :
      ComputableInPolyTime (fun p ↦ [f1 p, f2 p]) encIn (encList encNat) :=
    (cons encNat).comp (h1.prod ((cons encNat).comp (h2.prod (const []))))
  have hc0 : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × ℕ ↦ decide (p.2 = 0))
      encIn encBool :=
    ha.decide_eq' (const 0)
  have hbr0 := hmk2 _ _ (mkS _ _ (const 0) (const 0))
    (mkS _ _ (const 1) (unary_sub.comp (hl.prod (const 1))))
  have hbr1 := hmk2 _ _ (mkS _ _ (const 1) (unary_sub.comp (ha.prod (const 1))))
    (mkS _ _ (const 1) ha)
  simpa only [Bool.decide_iff, Function.comp_def] using ite' hc0 hbr0 hbr1

/-- Polynomial-time computability of `epRawInstance` on unary-encoded `(n, edges, K)`. -/
theorem computableInPolyTime_epRawInstance :
    ComputableInPolyTime
      (fun p : (ℕ × List (ℕ × ℕ)) × ℕ ↦ epRawInstance p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary (encList (encPair encUnary encUnary))) encUnary)
      encRawHRLQInstance := by
  let encIn := encPair (encPair encUnary (encList (encPair encUnary encUnary))) encUnary
  have hn : ComputableInPolyTime (fun p : (ℕ × List (ℕ × ℕ)) × ℕ ↦ p.1.1) encIn encUnary := by
    fun_prop
  have hedges : ComputableInPolyTime (fun p : (ℕ × List (ℕ × ℕ)) × ℕ ↦ p.1.2)
      encIn (encList (encPair encUnary encUnary)) := by fun_prop
  have hk : ComputableInPolyTime (fun p : (ℕ × List (ℕ × ℕ)) × ℕ ↦ p.2) encIn encUnary := by
    fun_prop
  have hm : ComputableInPolyTime (fun p : (ℕ × List (ℕ × ℕ)) × ℕ ↦ p.1.2.length) encIn encUnary :=
    (length_list (encPair encUnary encUnary)).comp hedges
  have hl : ComputableInPolyTime (fun p : (ℕ × List (ℕ × ℕ)) × ℕ ↦ epGadgetLen p.1.1)
      encIn encUnary :=
    unary_add.comp ((unary_mul.comp (hn.prod hn)).prod (const 1))
  have hN_u : ComputableInPolyTime
      (fun p : (ℕ × List (ℕ × ℕ)) × ℕ ↦ p.1.1 + 2 * p.1.2.length * epGadgetLen p.1.1)
      encIn encUnary :=
    unary_add.comp (hn.prod (unary_mul.comp ((unary_mul.comp ((const 2).prod hm)).prod hl)))
  have hN_b : ComputableInPolyTime
      (fun p : (ℕ × List (ℕ × ℕ)) × ℕ ↦ p.1.1 + 2 * p.1.2.length * epGadgetLen p.1.1)
      encIn encNat := unary_to_binary.comp hN_u
  have hones : ComputableInPolyTime
      (fun p : (ℕ × List (ℕ × ℕ)) × ℕ ↦
        List.replicate (p.1.1 + 2 * p.1.2.length * epGadgetLen p.1.1) 1)
      encIn (encList encNat) :=
    replicate hN_u (const 1)
  have hresPrefs : ComputableInPolyTime
      (fun p : (ℕ × List (ℕ × ℕ)) × ℕ ↦ epResPrefs p.1.1 p.1.2)
      encIn (encList (encList encNat)) := by
    unfold epResPrefs
    have hrangeN : ComputableInPolyTime (fun p : (ℕ × List (ℕ × ℕ)) × ℕ ↦ List.range p.1.1)
        encIn (encList encNat) := by
      simpa only [Function.comp_def, List.map_id'] using
        mapWith (unary_to_binary.comp (snd encBool encUnary)) (const true) (range.comp hn)
    have hrep : ComputableInPolyTime
        (fun p : (ℕ × List (ℕ × ℕ)) × ℕ ↦ List.replicate p.1.1 (List.range p.1.1))
        encIn (encList (encList encNat)) :=
      replicate hn hrangeN
    have hzip : ComputableInPolyTime (fun p : (ℕ × List (ℕ × ℕ)) × ℕ ↦ p.1.2.zipIdx)
        encIn (encList (encPair (encPair encUnary encUnary) encUnary)) :=
      (zipIdx (encPair encUnary encUnary)).comp hedges
    have hS : ComputableInPolyTime
        (fun p : (ℕ × List (ℕ × ℕ)) × ℕ ↦
          p.1.2.zipIdx.flatMap fun q ↦
            (List.range (epGadgetLen p.1.1)).map
              (epResPrefS0 p.1.1 (epGadgetLen p.1.1) q.2 q.1.1) ++
            (List.range (epGadgetLen p.1.1)).map
              (epResPrefS1 p.1.1 (epGadgetLen p.1.1) q.2 q.1.2))
        encIn (encList (encList encNat)) := by
      have hS_eq : (fun p : (ℕ × List (ℕ × ℕ)) × ℕ ↦
            p.1.2.zipIdx.flatMap fun q ↦
              (List.range (epGadgetLen p.1.1)).map
                (epResPrefS0 p.1.1 (epGadgetLen p.1.1) q.2 q.1.1) ++
              (List.range (epGadgetLen p.1.1)).map
                (epResPrefS1 p.1.1 (epGadgetLen p.1.1) q.2 q.1.2)) =
          fun p ↦ p.1.2.zipIdx.flatMap fun q ↦
            (List.range (epGadgetLen p.1.1)).map (fun a ↦
              if a = 0 then
                [epHospT p.1.1 (epGadgetLen p.1.1) q.2 0 0, q.1.1,
                  epHospT p.1.1 (epGadgetLen p.1.1) q.2 1 0]
              else
                [epHospT p.1.1 (epGadgetLen p.1.1) q.2 0 a, q.1.1,
                  epHospT p.1.1 (epGadgetLen p.1.1) q.2 0 (if a + 1 < epGadgetLen p.1.1 then a +
                    1 else 0)]) ++
            (List.range (epGadgetLen p.1.1)).map (fun a ↦
              if a = 0 then
                [epHospT p.1.1 (epGadgetLen p.1.1) q.2 0 1, q.1.2,
                  epHospT p.1.1 (epGadgetLen p.1.1) q.2 1 1]
              else
                [epHospT p.1.1 (epGadgetLen p.1.1) q.2 1 a, q.1.2,
                  epHospT p.1.1 (epGadgetLen p.1.1) q.2 1 (if a + 1 < epGadgetLen p.1.1 then a +
                    1 else 0)]) := by
        funext p
        refine List.flatMap_congr fun q _ ↦ congrArg₂ (· ++ ·) ?_ ?_
        · refine List.map_congr_left fun a ha ↦ ?_
          rw [List.mem_range] at ha
          unfold epResPrefS0
          split_ifs with h0 hlt
          · rfl
          · rw [Nat.mod_eq_of_lt hlt]
          · have hEq : a + 1 = epGadgetLen p.1.1 := by omega
            rw [hEq, Nat.mod_self]
        · refine List.map_congr_left fun a ha ↦ ?_
          rw [List.mem_range] at ha
          unfold epResPrefS1
          split_ifs with h0 hlt
          · rfl
          · rw [Nat.mod_eq_of_lt hlt]
          · have hEq : a + 1 = epGadgetLen p.1.1 := by omega
            rw [hEq, Nat.mod_self]
      rw [hS_eq]
      refine flatMapWithInput hzip ?_
      let encQ := encPair encIn (encPair (encPair encUnary encUnary) encUnary)
      have hn' : ComputableInPolyTime
          (fun q : ((ℕ × List (ℕ × ℕ)) × ℕ) × ((ℕ × ℕ) × ℕ) ↦ q.1.1.1) encQ encUnary :=
        hn.comp (fst _ _)
      have hl' : ComputableInPolyTime
          (fun q : ((ℕ × List (ℕ × ℕ)) × ℕ) × ((ℕ × ℕ) × ℕ) ↦ epGadgetLen q.1.1.1) encQ encUnary :=
        hl.comp (fst _ _)
      have hu' : ComputableInPolyTime
          (fun q : ((ℕ × List (ℕ × ℕ)) × ℕ) × ((ℕ × ℕ) × ℕ) ↦ q.2.1.1) encQ encUnary := by fun_prop
      have hv' : ComputableInPolyTime
          (fun q : ((ℕ × List (ℕ × ℕ)) × ℕ) × ((ℕ × ℕ) × ℕ) ↦ q.2.1.2) encQ encUnary := by fun_prop
      have he' : ComputableInPolyTime
          (fun q : ((ℕ × List (ℕ × ℕ)) × ℕ) × ((ℕ × ℕ) × ℕ) ↦ q.2.2) encQ encUnary := by fun_prop
      have hrl : ComputableInPolyTime
          (fun q : ((ℕ × List (ℕ × ℕ)) × ℕ) × ((ℕ × ℕ) × ℕ) ↦ List.range (epGadgetLen q.1.1.1))
          encQ (encList encUnary) := range.comp hl'
      have hpart0 := mapWith epResPrefS0_polyTime ((hn'.prod hl').prod (hu'.prod he')) hrl
      have hpart1 := mapWith epResPrefS1_polyTime ((hn'.prod hl').prod (hv'.prod he')) hrl
      exact (listAppend (encList encNat)).comp (hpart0.prod hpart1)
    exact (listAppend (encList encNat)).comp (hrep.prod hS)
  have hhospPrefs : ComputableInPolyTime
      (fun p : (ℕ × List (ℕ × ℕ)) × ℕ ↦ epHospPrefs p.1.1 p.1.2 p.2)
      encIn (encList (encList encNat)) := by
    unfold epHospPrefs
    have hV : ComputableInPolyTime
        (fun p : (ℕ × List (ℕ × ℕ)) × ℕ ↦ (List.range p.1.1).map (epHospPrefV p.1.1 p.1.2 p.2))
        encIn (encList (encList encNat)) := by
      have hrange_u : ComputableInPolyTime
          (fun p : (ℕ × List (ℕ × ℕ)) × ℕ ↦ List.range p.1.1) encIn (encList encUnary) :=
        range.comp hn
      refine mapWith
        (f := fun p : ((ℕ × List (ℕ × ℕ)) × ℕ) × ℕ ↦ epHospPrefV p.1.1.1 p.1.1.2 p.1.2 p.2)
        ?_ id' hrange_u
      unfold epHospPrefV epIncidentS
      have hn' : ComputableInPolyTime (fun p : ((ℕ × List (ℕ × ℕ)) × ℕ) × ℕ ↦ p.1.1.1)
          (encPair encIn encUnary) encUnary := hn.comp (fst _ _)
      have hl' : ComputableInPolyTime (fun p : ((ℕ × List (ℕ × ℕ)) × ℕ) × ℕ ↦ epGadgetLen p.1.1.1)
          (encPair encIn encUnary) encUnary := hl.comp (fst _ _)
      have hk' : ComputableInPolyTime (fun p : ((ℕ × List (ℕ × ℕ)) × ℕ) × ℕ ↦ p.1.2)
          (encPair encIn encUnary) encUnary := hk.comp (fst _ _)
      have hC : ComputableInPolyTime (fun p : ((ℕ × List (ℕ × ℕ)) × ℕ) × ℕ ↦ List.range p.1.2)
          (encPair encIn encUnary) (encList encNat) := by
        simpa only [Function.comp_def, List.map_id'] using
          mapWith (unary_to_binary.comp (snd encBool encUnary)) (const true) (range.comp hk')
      have hF : ComputableInPolyTime
          (fun p : ((ℕ × List (ℕ × ℕ)) × ℕ) × ℕ ↦ (List.range (p.1.1.1 - p.1.2)).map (p.1.2 + ·))
          (encPair encIn encUnary) (encList encNat) := by
        simpa only [Function.comp_def] using
          mapWith (unary_to_binary.comp unary_add) hk'
            (range.comp (unary_sub.comp (hn'.prod hk')))
      have hzip' : ComputableInPolyTime
          (fun p : ((ℕ × List (ℕ × ℕ)) × ℕ) × ℕ ↦ p.1.1.2.zipIdx)
          (encPair encIn encUnary) (encList (encPair (encPair encUnary encUnary) encUnary)) :=
        ((zipIdx (encPair encUnary encUnary)).comp hedges).comp (fst _ _)
      have hS_v : ComputableInPolyTime
          (fun p : ((ℕ × List (ℕ × ℕ)) × ℕ) × ℕ ↦
            p.1.1.2.zipIdx.flatMap fun q ↦
              (if q.1.1 = p.2 then
                (List.range (epGadgetLen p.1.1.1)).map
                  (fun a ↦ epResS p.1.1.1 (epGadgetLen p.1.1.1) q.2 0 a)
              else []) ++
              (if q.1.2 = p.2 then
                (List.range (epGadgetLen p.1.1.1)).map
                  (fun a ↦ epResS p.1.1.1 (epGadgetLen p.1.1.1) q.2 1 a)
              else []))
          (encPair encIn encUnary) (encList encNat) := by
        refine flatMapWithInput hzip' ?_
        let encQ2 := encPair (encPair encIn encUnary) (encPair (encPair encUnary encUnary) encUnary)
        have hn2 : ComputableInPolyTime
            (fun q : (((ℕ × List (ℕ × ℕ)) × ℕ) × ℕ) × ((ℕ × ℕ) × ℕ) ↦ q.1.1.1.1) encQ2 encUnary :=
          hn'.comp (fst _ _)
        have hl2 : ComputableInPolyTime
            (fun q : (((ℕ × List (ℕ × ℕ)) × ℕ) × ℕ) × ((ℕ × ℕ) × ℕ) ↦ epGadgetLen q.1.1.1.1)
            encQ2 encUnary :=
          hl'.comp (fst _ _)
        have he2 : ComputableInPolyTime
            (fun q : (((ℕ × List (ℕ × ℕ)) × ℕ) × ℕ) × ((ℕ × ℕ) × ℕ) ↦ q.2.2) encQ2 encUnary := by
          fun_prop
        have hv2 : ComputableInPolyTime
            (fun q : (((ℕ × List (ℕ × ℕ)) × ℕ) × ℕ) × ((ℕ × ℕ) × ℕ) ↦ q.1.2) encQ2 encUnary := by
          fun_prop
        have hu2 : ComputableInPolyTime
            (fun q : (((ℕ × List (ℕ × ℕ)) × ℕ) × ℕ) × ((ℕ × ℕ) × ℕ) ↦ q.2.1.1) encQ2 encUnary := by
          fun_prop
        have hw2 : ComputableInPolyTime
            (fun q : (((ℕ × List (ℕ × ℕ)) × ℕ) × ℕ) × ((ℕ × ℕ) × ℕ) ↦ q.2.1.2) encQ2 encUnary := by
          fun_prop
        have hrl2 : ComputableInPolyTime
            (fun q : (((ℕ × List (ℕ × ℕ)) × ℕ) × ℕ) × ((ℕ × ℕ) × ℕ) ↦
              List.range (epGadgetLen q.1.1.1.1))
            encQ2 (encList encUnary) :=
          range.comp hl2
        have mkList (b : ℕ) : ComputableInPolyTime
            (fun q : (((ℕ × List (ℕ × ℕ)) × ℕ) × ℕ) × ((ℕ × ℕ) × ℕ) ↦
              (List.range (epGadgetLen q.1.1.1.1)).map
                (fun a ↦ epResS q.1.1.1.1 (epGadgetLen q.1.1.1.1) q.2.2 b a))
            encQ2 (encList encNat) := by
          refine mapWith
            (f := fun z : ((ℕ × ℕ) × ℕ) × ℕ ↦ epResS z.1.1.1 z.1.1.2 z.1.2 b z.2)
            (par := fun q ↦ ((q.1.1.1.1, epGadgetLen q.1.1.1.1), q.2.2)) ?_
            ((hn2.prod hl2).prod he2) hrl2
          let encZ := encPair (encPair (encPair encUnary encUnary) encUnary) encUnary
          have hfn : ComputableInPolyTime (fun z : ((ℕ × ℕ) × ℕ) × ℕ ↦ z.1.1.1) encZ encUnary := by
            fun_prop
          have hfl : ComputableInPolyTime (fun z : ((ℕ × ℕ) × ℕ) × ℕ ↦ z.1.1.2) encZ encUnary := by
            fun_prop
          have hfe : ComputableInPolyTime (fun z : ((ℕ × ℕ) × ℕ) × ℕ ↦ z.1.2) encZ encUnary := by
            fun_prop
          have hfa : ComputableInPolyTime (fun z : ((ℕ × ℕ) × ℕ) × ℕ ↦ z.2) encZ encUnary := by
            fun_prop
          have h2eb := unary_add.comp ((unary_mul.comp ((const 2).prod hfe)).prod (const b))
          exact unary_to_binary.comp
            (unary_add.comp ((unary_add.comp (hfn.prod (unary_mul.comp (h2eb.prod hfl)))).prod hfa))
        have hb0 : ComputableInPolyTime
            (fun q : (((ℕ × List (ℕ × ℕ)) × ℕ) × ℕ) × ((ℕ × ℕ) × ℕ) ↦
              if q.2.1.1 = q.1.2 then
                (List.range (epGadgetLen q.1.1.1.1)).map
                  (fun a ↦ epResS q.1.1.1.1 (epGadgetLen q.1.1.1.1) q.2.2 0 a)
              else [])
            encQ2 (encList encNat) := by
          simpa only [Bool.decide_iff] using ite' (hu2.decide_eq' hv2) (mkList 0) (const [])
        have hb1 : ComputableInPolyTime
            (fun q : (((ℕ × List (ℕ × ℕ)) × ℕ) × ℕ) × ((ℕ × ℕ) × ℕ) ↦
              if q.2.1.2 = q.1.2 then
                (List.range (epGadgetLen q.1.1.1.1)).map
                  (fun a ↦ epResS q.1.1.1.1 (epGadgetLen q.1.1.1.1) q.2.2 1 a)
              else [])
            encQ2 (encList encNat) := by
          simpa only [Bool.decide_iff] using ite' (hw2.decide_eq' hv2) (mkList 1) (const [])
        exact (listAppend encNat).comp (hb0.prod hb1)
      exact (listAppend encNat).comp (((listAppend encNat).comp (hC.prod hS_v)).prod hF)
    have hT : ComputableInPolyTime
        (fun p : (ℕ × List (ℕ × ℕ)) × ℕ ↦
          (List.range p.1.2.length).flatMap fun e ↦
            (List.range (epGadgetLen p.1.1)).map (epHospPrefT0 p.1.1 (epGadgetLen p.1.1) e) ++
            (List.range (epGadgetLen p.1.1)).map (epHospPrefT1 p.1.1 (epGadgetLen p.1.1) e))
        encIn (encList (encList encNat)) := by
      have hrange_m : ComputableInPolyTime
          (fun p : (ℕ × List (ℕ × ℕ)) × ℕ ↦ List.range p.1.2.length) encIn (encList encUnary) :=
        range.comp hm
      refine flatMapWithInput hrange_m ?_
      let encQ3 := encPair encIn encUnary
      have hn' : ComputableInPolyTime
          (fun q : ((ℕ × List (ℕ × ℕ)) × ℕ) × ℕ ↦ q.1.1.1) encQ3 encUnary :=
        hn.comp (fst _ _)
      have hl' : ComputableInPolyTime
          (fun q : ((ℕ × List (ℕ × ℕ)) × ℕ) × ℕ ↦ epGadgetLen q.1.1.1) encQ3 encUnary :=
        hl.comp (fst _ _)
      have he' : ComputableInPolyTime
          (fun q : ((ℕ × List (ℕ × ℕ)) × ℕ) × ℕ ↦ q.2) encQ3 encUnary := by fun_prop
      have hrl : ComputableInPolyTime
          (fun q : ((ℕ × List (ℕ × ℕ)) × ℕ) × ℕ ↦ List.range (epGadgetLen q.1.1.1))
          encQ3 (encList encUnary) := range.comp hl'
      have h0 := mapWith epHospPrefT0_polyTime ((hn'.prod hl').prod he') hrl
      have h1 := mapWith epHospPrefT1_polyTime ((hn'.prod hl').prod he') hrl
      exact (listAppend (encList encNat)).comp (h0.prod h1)
    exact (listAppend (encList encNat)).comp (hV.prod hT)
  exact computableInPolyTime_rawHRLQInstance_mk hN_b hN_b hresPrefs hhospPrefs hones hones

end PolyTime

end Papers.arxiv_2110_15559

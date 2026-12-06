module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aya Bernstine, Yehonatan Mizrahi,
   "Efficiently Enumerating Scaled Copies of Point Set Patterns", arXiv:2112.14980v1,
   https://arxiv.org/abs/2112.14980. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_14980.Geometry
public import Papers.arxiv_2112_14980.WordRAM.SignedArith

/-!
# Point-Set Input Serialization and Enumerated-Copy Output Decoding

This module defines the deterministic Word-RAM input encoding for finite integer point sets
`P : List (Fin d → ℤ)` and the output decoding of streamed index batches into lists of finite
subsets of `EuclideanSpace ℝ (Fin d)`.

## Main definitions

* `encodePoints`: serializes `P : List (Fin d → ℤ)` as `[P.length, p₀(0), …, p₀(d-1), …]`
  using `Signed.encode` on every integer coordinate.
* `maxCoordMag`: maximum absolute value `|(p i)|` over all points `p ∈ P` and axes `i : Fin d`.
* `chunkList`: partitions a flat list of words into consecutive chunks of fixed size `k`.
* `decodePointTuple`, `decodeEnumeratedSets`: decodes streamed index batches into
  `List (Finset (EuclideanSpace ℝ (Fin d)))`.

## Main results

* `encodePoints_length`, `mem_init_encodePoints_len`, `mem_init_encodePoints_coord`,
  `inputFits_encodePoints`: exact `Memory.State.init` addressing and word-width bounds.
* `chunkList_append_of_dvd`, `decodeEnumeratedSets_cons`: structural lemmas for streamed batches.
-/

public section

namespace Papers.arxiv_2112_14980

open Cslib.DataStructure
open Cslib.WordRAM

/-! ### Input Point Serialization -/

/-- Serialize a single `d`-dimensional integer point into `d` `Signed.encode` words. -/
@[expose] def encodePoint {d : ℕ} (p : Fin d → ℤ) : List ℕ :=
  List.ofFn (fun i : Fin d ↦ Signed.encode (p i))

/-- Serialize `P : List (Fin d → ℤ)` as `P.length` followed by all `d * P.length` signed-encoded
coordinates in row-major order. -/
@[expose] def encodePoints {d : ℕ} (P : List (Fin d → ℤ)) : List ℕ :=
  P.length :: P.flatMap encodePoint

/-- Maximum coordinate magnitude `max_{p ∈ P, i : Fin d} |p i|`. -/
@[expose] def maxCoordMag {d : ℕ} (P : List (Fin d → ℤ)) : ℕ :=
  P.foldr (fun p acc ↦ max ((List.ofFn (fun i : Fin d ↦ (p i).natAbs)).foldr max 0) acc) 0

private theorem natAbs_le_foldr_max {l : List ℕ} {x : ℕ} (hx : x ∈ l) :
    x ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at hx
  | cons a t ih =>
    rcases List.mem_cons.mp hx with rfl | ht
    · exact le_max_left _ _
    · exact (ih ht).trans (le_max_right _ _)

theorem natAbs_coord_le_maxCoordMag {d : ℕ} {P : List (Fin d → ℤ)} {p : Fin d → ℤ}
    (hp : p ∈ P) (i : Fin d) : (p i).natAbs ≤ maxCoordMag P := by
  induction P with
  | nil => simp at hp
  | cons a t ih =>
    rcases List.mem_cons.mp hp with rfl | ht
    · unfold maxCoordMag
      simp only [List.foldr_cons]
      have hmem : (p i).natAbs ∈ List.ofFn (fun j : Fin d ↦ (p j).natAbs) := by
        rw [List.mem_ofFn]; exact ⟨i, rfl⟩
      exact (natAbs_le_foldr_max hmem).trans (le_max_left _ _)
    · unfold maxCoordMag
      simp only [List.foldr_cons]
      exact (ih ht).trans (le_max_right _ _)

theorem encodePoint_length {d : ℕ} (p : Fin d → ℤ) : (encodePoint p).length = d := by
  simp [encodePoint]

theorem flatMap_encodePoint_length {d : ℕ} (P : List (Fin d → ℤ)) :
    (P.flatMap encodePoint).length = P.length * d := by
  induction P with
  | nil => simp
  | cons a t ih =>
    simp only [List.flatMap_cons, List.length_append, encodePoint_length, ih, List.length_cons]
    ring

theorem encodePoints_length {d : ℕ} (P : List (Fin d → ℤ)) :
    (encodePoints P).length = P.length * d + 1 := by
  simp only [encodePoints, List.length_cons, flatMap_encodePoint_length]

private theorem flatMap_encodePoint_getElem {d : ℕ} (P : List (Fin d → ℤ))
    {i j : ℕ} (hi : i < P.length) (hj : j < d) :
    (P.flatMap encodePoint)[i * d + j]'(by rw [flatMap_encodePoint_length]; nlinarith) =
      Signed.encode (P[i] ⟨j, hj⟩) := by
  induction P generalizing i with
  | nil => simp at hi
  | cons a t ih =>
    cases i with
    | zero =>
      simp only [List.flatMap_cons, Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
      rw [List.getElem_append_left (by rw [encodePoint_length]; exact hj)]
      simp [encodePoint]
    | succ i =>
      simp only [List.flatMap_cons, List.getElem_cons_succ]
      have hlen : (encodePoint a).length = d := encodePoint_length a
      have hidx : d ≤ (i + 1) * d + j := by nlinarith
      rw [List.getElem_append_right (by omega)]
      have hsub : (i + 1) * d + j - (encodePoint a).length = i * d + j := by
        rw [hlen, Nat.succ_mul]; omega
      simp only [hsub]
      exact ih (by simp at hi; omega)

theorem mem_init_encodePoints_len {d : ℕ} (P : List (Fin d → ℤ)) :
    (Memory.State.init (encodePoints P)).mem 1 = P.length := by
  simp [Memory.State.init, Data.init, encodePoints]

theorem mem_init_encodePoints_coord {d : ℕ} (P : List (Fin d → ℤ))
    {i j : ℕ} (hi : i < P.length) (hj : j < d) :
    (Memory.State.init (encodePoints P)).mem (2 + (i * d + j)) =
      Signed.encode (P[i] ⟨j, hj⟩) := by
  have hlt : 1 + (i * d + j) < (encodePoints P).length := by
    rw [encodePoints_length]; nlinarith
  have hne : 2 + (i * d + j) ≠ 0 := by omega
  have hsub : 2 + (i * d + j) - 1 = (i * d + j) + 1 := by omega
  simp only [Memory.State.init, Data.init, hne, ↓reduceIte, hsub]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [encodePoints_length]; nlinarith)]
  simp only [Option.getD_some, encodePoints, List.getElem_cons_succ]
  exact flatMap_encodePoint_getElem P hi hj

theorem frontier_init_encodePoints {d : ℕ} (P : List (Fin d → ℤ)) :
    (Memory.State.init (encodePoints P)).frontier = P.length * d + 2 := by
  simp [Memory.State.init, encodePoints_length]

theorem inputFits_encodePoints {w d : ℕ} (P : List (Fin d → ℤ))
    (hlen : Fits w (P.length * d + 1)) (hn : Fits w P.length)
    (hmag : Fits w (2 * maxCoordMag P + 1)) :
    InputFits w (encodePoints P) := by
  refine ⟨by rw [encodePoints_length]; exact hlen, ?_⟩
  intro x hx
  simp only [encodePoints, List.mem_cons, List.mem_flatMap] at hx
  rcases hx with rfl | ⟨p, hp, hxp⟩
  · exact hn
  · simp only [encodePoint, List.mem_ofFn] at hxp
    obtain ⟨i, rfl⟩ := hxp
    have hle := natAbs_coord_le_maxCoordMag hp i
    exact hmag.of_le (by unfold Signed.encode; split_ifs <;> omega)

/-! ### Output Chunking and Decoding -/

/-- Partition `l` into consecutive blocks of length `k` (for `k ≥ 1`). -/
@[expose] def chunkList (k : ℕ) : List ℕ → List (List ℕ)
  | [] => []
  | x :: xs =>
    if k = 0 then []
    else (x :: xs).take k :: chunkList k ((x :: xs).drop k)
termination_by l => l.length
decreasing_by
  simp_wf
  omega

theorem chunkList_nil (k : ℕ) : chunkList k [] = [] := by
  unfold chunkList; rfl

theorem chunkList_take_drop {k : ℕ} (hk : 0 < k) {l : List ℕ} (hne : l ≠ []) :
    chunkList k l = l.take k :: chunkList k (l.drop k) := by
  cases l with
  | nil => exact (hne rfl).elim
  | cons x xs =>
    conv_lhs => unfold chunkList
    have hk0 : k ≠ 0 := by omega
    simp [hk0]

theorem chunkList_append_of_dvd {k : ℕ} (hk : 0 < k) {l₁ l₂ : List ℕ}
    (hdvd : k ∣ l₁.length) :
    chunkList k (l₁ ++ l₂) = chunkList k l₁ ++ chunkList k l₂ := by
  induction hlen : l₁.length using Nat.strong_induction_on generalizing l₁ with
  | _ n ih =>
    cases l₁ with
    | nil => simp [chunkList_nil]
    | cons x xs =>
      have hk_le : k ≤ (x :: xs).length := by
        obtain ⟨m, hm⟩ := hdvd
        cases m with
        | zero => simp at hm
        | succ m => rw [hm]; exact Nat.le_mul_of_pos_right k (Nat.succ_pos m)
      have hne1 : (x :: xs) ≠ [] := List.cons_ne_nil _ _
      have hne2 : (x :: xs) ++ l₂ ≠ [] := List.cons_ne_nil _ _
      rw [chunkList_take_drop hk hne2, chunkList_take_drop hk hne1]
      rw [List.take_append_of_le_length hk_le, List.drop_append_of_le_length hk_le]
      simp only [List.cons_append]
      congr 1
      have hdrop_len : ((x :: xs).drop k).length < n := by
        rw [List.length_drop, hlen]; omega
      have hdrop_dvd : k ∣ ((x :: xs).drop k).length := by
        rw [List.length_drop]
        obtain ⟨m, hm⟩ := hdvd
        rw [hm]
        exact ⟨m - 1, by cases m with | zero => simp at hm | succ m => simp [Nat.mul_succ]⟩
      exact ih _ hdrop_len hdrop_dvd rfl

/-- Decode a list of point indices into the finite subset of `ℝ ^ d` formed by the indexed points
of `P`. -/
@[expose] noncomputable def decodePointTuple {d : ℕ} (P : List (Fin d → ℤ)) (idxs : List ℕ) :
    Finset (EuclideanSpace ℝ (Fin d)) :=
  (idxs.filterMap (fun idx ↦ (P[idx]?).map embedInt)).toFinset

/-- Decode a stream of word batches (each a concatenation of `k`-index tuples) into a list of
finite point subsets of `ℝ ^ d`. -/
@[expose] noncomputable def decodeEnumeratedSets {d : ℕ} (k : ℕ) (P : List (Fin d → ℤ))
    (batches : List (List ℕ)) : List (Finset (EuclideanSpace ℝ (Fin d))) :=
  (chunkList k batches.flatten).map (decodePointTuple P)

theorem decodeEnumeratedSets_nil {d : ℕ} (k : ℕ) (P : List (Fin d → ℤ)) :
    decodeEnumeratedSets k P [] = [] := by
  simp [decodeEnumeratedSets, chunkList_nil]

theorem decodeEnumeratedSets_eq_map {d : ℕ} (k : ℕ) (P : List (Fin d → ℤ))
    (batches : List (List ℕ)) :
    decodeEnumeratedSets k P batches = (chunkList k batches.flatten).map (decodePointTuple P) := rfl

theorem decodeEnumeratedSets_cons {d : ℕ} {k : ℕ} (hk : 0 < k) (P : List (Fin d → ℤ))
    {b : List ℕ} {bs : List (List ℕ)} (hdvd : k ∣ b.length) :
    decodeEnumeratedSets k P (b :: bs) =
      (chunkList k b).map (decodePointTuple P) ++ decodeEnumeratedSets k P bs := by
  simp only [decodeEnumeratedSets, List.flatten_cons]
  rw [chunkList_append_of_dvd hk hdvd, List.map_append]

theorem decodePointTuple_of_lt {d : ℕ} (P : List (Fin d → ℤ)) {idxs : List ℕ}
    (hlt : ∀ i ∈ idxs, i < P.length) :
    decodePointTuple P idxs = (idxs.pmap (fun i hi ↦ embedInt P[i]) hlt).toFinset := by
  unfold decodePointTuple
  congr 1
  induction idxs with
  | nil => rfl
  | cons a t ih =>
    have ha : a < P.length := hlt a (by simp)
    have ht : ∀ i ∈ t, i < P.length := fun i hi ↦ hlt i (by simp [hi])
    simp [List.getElem?_eq_getElem ha, ih ht]

theorem decodePointTuple_four {d : ℕ} (P : List (Fin d → ℤ))
    {a b c e : ℕ} (ha : a < P.length) (hb : b < P.length) (hc : c < P.length) (he : e < P.length) :
    decodePointTuple P [a, b, c, e] =
      {embedInt P[a], embedInt P[b], embedInt P[c], embedInt P[e]} := by
  simp [decodePointTuple, List.getElem?_eq_getElem ha, List.getElem?_eq_getElem hb,
    List.getElem?_eq_getElem hc, List.getElem?_eq_getElem he]

end Papers.arxiv_2112_14980

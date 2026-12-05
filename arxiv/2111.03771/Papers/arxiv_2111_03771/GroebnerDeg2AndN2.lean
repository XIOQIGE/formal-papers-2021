module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mario DeFranco, "On the Jacobian Conjecture
   and ideal membership for degree $d$-linear maps", arXiv:2111.03771,
   https://arxiv.org/abs/2111.03771. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_03771.FernSymmetry
public import Mathlib.RingTheory.Ideal.Operations

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Certified Fern Ideal Membership for $n = 2$ ($d = 2, 3$) and $n = 3, d = 2$

This module formalizes the two-variable and degree-$2$ three-variable ideal-membership results in
Section 5 (``, `main.tex:440-473`) of Mario DeFranco, *"On the Jacobian
Conjecture and ideal membership for degree $d$-linear maps"* (`arXiv:2111.03771`), using standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Reusable orbit completeness and chunked certificate reflection**: exhaustive sorted-list
   enumeration for `Fin 2` and `IsFin3OrbitRep` keys (`allSortedFin2`, `allSortedFin3`,
   `allFin3OrbitReps`), linear-time sorted-subset checking (`sortedSubset`), $S_3$-orbit reduction
   excluding only the 6-element exceptional orbit
   (`rootLeafSum_fernTree_fin3_mem_jacobianIdeal_except`,
   `rootLeafSum_fernTree_fin3_mem_of_rep_cover`), and chunked polynomial sum certificates
   (`checkIdealChunk`, `checkIdealCertChunked`).
2. **Two-variable fern ideal membership (`n = 2`, `d = 2, 3`)**: every root-leaf labeling of
   `fernTree 2 2` and `fernTree 3 2` lies in `jacobianIdeal 2 2` and `jacobianIdeal 3 2`
   (`rootLeafSum_fernTree_n2_deg2_mem_jacobianIdeal`,
   `rootLeafSum_fernTree_n2_deg3_mem_jacobianIdeal`).
3. **Three-variable degree-$2$ member orbits**: every root-leaf labeling of `fernTree 2 3` outside
   the 6-element exceptional $S_3$-orbit lies in `jacobianIdeal 2 3`
   (`rootLeafSum_fernTree_n3_deg2_member_orbits`).
4. **Exceptional $d = 2$ sum, product, square, and radical membership**: `z₁ + z₂ ∈ J_{2,3}`,
   `z₁ * z₂ ∈ J_{2,3}`, `z₁ ^ 2 ∈ J_{2,3}`, and `z₁ ∈ (jacobianIdeal 2 3).radical`.

## Source correspondence

- `main.tex` (`main.tex:440-444, 452-473`).

## Formalization Notes

- `main.tex:442, 454, 464, 470` misprint $J_{1,2}$ and $J_{1,3}$ for $J_{d,2}$ and $J_{d,3}$,
  and `main.tex:458` lists two of the six conjugates in the exceptional $S_3$-orbit. The theorems
  below prove membership in the sharp ideals `jacobianIdeal d 2` and `jacobianIdeal 2 3`,
  excluding all six conjugates in the exceptional orbit.
-/

public section

namespace Papers.arxiv_2111_03771

/-! ### 1. Reusable Sorted Orbit Completeness and Chunked Certificates -/

section OrbitCompleteness

/-- Enumerate all nondecreasing lists of length `k` over `Fin 2` with entries `≥ lo`. -/
@[expose] def allSortedFin2From (lo : Fin 2) : ℕ → List (List (Fin 2))
  | 0 => [[]]
  | k + 1 =>
    ((List.finRange 2).filter (fun x ↦ decide (lo ≤ x))).flatMap fun x ↦
      (allSortedFin2From x k).map (x :: ·)

/-- Enumerate all nondecreasing lists of length `k` over `Fin 2`. -/
@[expose] def allSortedFin2 (k : ℕ) : List (List (Fin 2)) :=
  allSortedFin2From 0 k

private theorem mem_allSortedFin2From :
    ∀ (l : List (Fin 2)) (lo : Fin 2),
      l.Pairwise (· ≤ ·) → (∀ x ∈ l, lo ≤ x) → l ∈ allSortedFin2From lo l.length
  | [], _, _, _ => by simp [allSortedFin2From]
  | x :: xs, lo, hp, hlo => by
    rw [List.pairwise_cons] at hp
    have ih := mem_allSortedFin2From xs x hp.2 hp.1
    rw [List.length_cons, allSortedFin2From, List.mem_flatMap]
    refine ⟨x, ?_, List.mem_map.mpr ⟨xs, ih, rfl⟩⟩
    simp [List.mem_filter, hlo x (by simp)]

/-- Every nondecreasing `List (Fin 2)` of length `k` appears in `allSortedFin2 k`. -/
theorem mem_allSortedFin2 {k : ℕ} {l : List (Fin 2)} (hlen : l.length = k)
    (hp : l.Pairwise (· ≤ ·)) : l ∈ allSortedFin2 k := by
  subst hlen
  exact mem_allSortedFin2From l 0 hp fun x _ ↦ Fin.zero_le x

/-- All canonical sorted `(l₀, vn, l₁)` orbit representatives for `fernTree d 2`. -/
@[expose] def fin2CanonTargets (d : ℕ) : List (List (Fin 2) × Fin 2 × List (Fin 2)) :=
  (allSortedFin2 (d - 1)).flatMap fun l₀ ↦
    (allSortedFin2 d).filterMap fun l₂ ↦
      match l₂ with
      | [] => none
      | vn :: l₁ => some (l₀, vn, l₁)

private theorem mem_fin2CanonTargets {d : ℕ} (hd : 1 ≤ d)
    (t : Fin 2 → Fin (d - 1) → Fin 2) (vn : Fin 2)
    (h0 : (List.ofFn (t 0)).Pairwise (· ≤ ·))
    (h1 : (vn :: List.ofFn (t 1)).Pairwise (· ≤ ·)) :
    (List.ofFn (t 0), vn, List.ofFn (t 1)) ∈ fin2CanonTargets d := by
  have hm0 := mem_allSortedFin2 (k := d - 1) List.length_ofFn h0
  have hm1 := mem_allSortedFin2 (k := d) (by simp [List.length_ofFn]; omega) h1
  rw [fin2CanonTargets, List.mem_flatMap]
  refine ⟨List.ofFn (t 0), hm0, List.mem_filterMap.mpr ⟨vn :: List.ofFn (t 1), hm1, rfl⟩⟩

/-- Check completeness and ideal membership for a two-variable canonical certificate list. -/
@[expose] def checkFin2Certs (gens : Array SparsePoly) (d : ℕ)
    (certs : List (List (Fin 2) × Fin 2 × List (Fin 2) × ℤ × List (ℤ × ℕ × ℕ))) : Bool :=
  (certs.map (fun c ↦ (c.1, c.2.1, c.2.2.1)) == fin2CanonTargets d) &&
    checkIdealBatch gens
      (certs.map fun c ↦ (fernDoubleProdSparse 0 c.2.1 c.1 c.2.2.1, c.2.2.2.1, c.2.2.2.2))

/-- Certify `∀ μ, rootLeafSum (genericMatrix 2) (fernTree d 2) μ ∈ jacobianIdeal d 2` from a
single `checkFin2Certs` boolean check. -/
theorem rootLeafSum_fernTree_fin2_mem_of_checkFin2Certs {d : ℕ} (hd : 2 ≤ d) (hd10 : d ≤ 10)
    (hs : isStrictlySorted3 (degLinearJacPoly3 d) = true)
    (certs : List (List (Fin 2) × Fin 2 × List (Fin 2) × ℤ × List (ℤ × ℕ × ℕ)))
    (hchk : checkFin2Certs (dropRowCol2JacGens d) d certs = true)
    (μ : RootLeafLabeledTree (fernTree d 2) 2) :
    rootLeafSum (genericMatrix 2) (fernTree d 2) μ ∈ jacobianIdeal d 2 := by
  rw [checkFin2Certs, Bool.and_eq_true, beq_iff_eq] at hchk
  have hmem := mem_jacobianIdeal_two_of_checkIdealBatch hd hd10 hs _ hchk.2
  refine rootLeafSum_fernTree_fin2_mem_jacobianIdeal_of_canon (by omega) ?_ μ
  intro t vn h0 h1
  have htarget : (List.ofFn (t 0), vn, List.ofFn (t 1)) ∈
      certs.map fun c ↦ (c.1, c.2.1, c.2.2.1) := by
    rw [hchk.1]
    exact mem_fin2CanonTargets (by omega) t vn h0 h1
  rcases List.mem_map.mp htarget with ⟨c, hc, hceq⟩
  have hc1 : c.1 = List.ofFn (t 0) := congrArg Prod.fst hceq
  have hcvn : c.2.1 = vn := congrArg (fun p ↦ p.2.1) hceq
  have hc2 : c.2.2.1 = List.ofFn (t 1) := congrArg (fun p ↦ p.2.2) hceq
  have hitem := hmem (fernDoubleProdSparse 0 c.2.1 c.1 c.2.2.1, c.2.2.2.1, c.2.2.2.2)
    (List.mem_map.mpr ⟨c, hc, rfl⟩)
  dsimp only at hitem
  rw [hc1, hcvn, hc2, (projParam32_evalPoly_fernDoubleProdSparse (by omega) (by omega) 0 vn t).1]
    at hitem
  exact hitem

/-- Enumerate all nondecreasing lists of length `k` over `Fin 3` with entries `≥ lo`. -/
@[expose] def allSortedFin3From (lo : Fin 3) : ℕ → List (List (Fin 3))
  | 0 => [[]]
  | k + 1 =>
    ((List.finRange 3).filter (fun x ↦ decide (lo ≤ x))).flatMap fun x ↦
      (allSortedFin3From x k).map (x :: ·)

/-- Enumerate all nondecreasing lists of length `k` over `Fin 3`. -/
@[expose] def allSortedFin3 (k : ℕ) : List (List (Fin 3)) :=
  allSortedFin3From 0 k

private theorem mem_allSortedFin3From :
    ∀ (l : List (Fin 3)) (lo : Fin 3),
      l.Pairwise (· ≤ ·) → (∀ x ∈ l, lo ≤ x) → l ∈ allSortedFin3From lo l.length
  | [], _, _, _ => by simp [allSortedFin3From]
  | x :: xs, lo, hp, hlo => by
    rw [List.pairwise_cons] at hp
    have ih := mem_allSortedFin3From xs x hp.2 hp.1
    rw [List.length_cons, allSortedFin3From, List.mem_flatMap]
    refine ⟨x, ?_, List.mem_map.mpr ⟨xs, ih, rfl⟩⟩
    simp [List.mem_filter, hlo x (by simp)]

/-- Every nondecreasing `List (Fin 3)` of length `k` appears in `allSortedFin3 k`. -/
theorem mem_allSortedFin3 {k : ℕ} {l : List (Fin 3)} (hlen : l.length = k)
    (hp : l.Pairwise (· ≤ ·)) : l ∈ allSortedFin3 k := by
  subst hlen
  exact mem_allSortedFin3From l 0 hp fun x _ ↦ Fin.zero_le x

/-- Canonical key `(l₀, l₁, vn, l₂)` representing `(0, l₀, l₁, vn :: l₂)` on `fernTree d 3`. -/
abbrev Fin3Key : Type := List (Fin 3) × List (Fin 3) × Fin 3 × List (Fin 3)

/-- Boolean `(count 2, count 1)` lexicographic tie-breaker matching `IsFin3OrbitRep`. -/
@[expose] def isFin3RepLists (l₀ l₁ l₂ : List (Fin 3)) : Bool :=
  (l₀.count 2 < l₀.count 1) ||
    ((l₀.count 2 == l₀.count 1) &&
      ((l₁.count 2 < l₁.count 1) ||
        ((l₁.count 2 == l₁.count 1) && (l₂.count 2 ≤ l₂.count 1))))

private theorem isFin3RepLists_eq_true_of (l₀ l₁ l₂ : List (Fin 3))
    (h : l₀.count 2 ≤ l₀.count 1 ∧
      (l₀.count 2 = l₀.count 1 →
        l₁.count 2 ≤ l₁.count 1 ∧ (l₁.count 2 = l₁.count 1 → l₂.count 2 ≤ l₂.count 1))) :
    isFin3RepLists l₀ l₁ l₂ = true := by
  simp only [isFin3RepLists, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  omega

/-- All `S_3`-orbit representative keys for `fernTree d 3` satisfying `IsFin3OrbitRep`. -/
@[expose] def allFin3OrbitReps (d : ℕ) : List Fin3Key :=
  (allSortedFin3 (d - 1)).flatMap fun l₀ ↦
    (allSortedFin3 (d - 1)).flatMap fun l₁ ↦
      (allSortedFin3 d).filterMap fun l₂ ↦
        match l₂ with
        | [] => none
        | vn :: l₂t =>
          if isFin3RepLists l₀ l₁ (vn :: l₂t) then some (l₀, l₁, vn, l₂t) else none

/-- Every `(t, vn)` satisfying `IsFin3OrbitRep t vn` (`1 ≤ d`) appears in `allFin3OrbitReps d`. -/
theorem mem_allFin3OrbitReps {d : ℕ} (hd : 1 ≤ d) {t : Fin 3 → Fin (d - 1) → Fin 3} {vn : Fin 3}
    (hrep : IsFin3OrbitRep t vn) :
    (List.ofFn (t 0), List.ofFn (t 1), vn, List.ofFn (t 2)) ∈ allFin3OrbitReps d := by
  rw [isFin3OrbitRep_iff] at hrep
  rcases hrep with ⟨hp0, hp1, hp2, hcnt⟩
  have hm0 := mem_allSortedFin3 (k := d - 1) List.length_ofFn hp0
  have hm1 := mem_allSortedFin3 (k := d - 1) List.length_ofFn hp1
  have hm2 := mem_allSortedFin3 (k := d) (by simp [List.length_ofFn]; omega) hp2
  have hbool := isFin3RepLists_eq_true_of _ _ _ hcnt
  rw [allFin3OrbitReps, List.mem_flatMap]
  refine ⟨List.ofFn (t 0), hm0, List.mem_flatMap.mpr ⟨List.ofFn (t 1), hm1, ?_⟩⟩
  refine List.mem_filterMap.mpr ⟨vn :: List.ofFn (t 2), hm2, ?_⟩
  simp [hbool]

/-- Lexicographic comparison on `List (Fin 3)`. -/
@[expose] def ltFin3List : List (Fin 3) → List (Fin 3) → Bool
  | [], _ :: _ => true
  | x :: xs, y :: ys => if x < y then true else if y < x then false else ltFin3List xs ys
  | _, _ => false

/-- Lexicographic comparison on `Fin3Key`. -/
@[expose] def ltFin3Key (a b : Fin3Key) : Bool :=
  if a.1 != b.1 then ltFin3List a.1 b.1
  else if a.2.1 != b.2.1 then ltFin3List a.2.1 b.2.1
  else if a.2.2.1 != b.2.2.1 then a.2.2.1 < b.2.2.1
  else ltFin3List a.2.2.2 b.2.2.2

/-- Linear-time subset check on ordered lists (`xs ⊆ ys` whenever `sortedSubset lt xs ys = true`).
-/
@[expose] def sortedSubset {α : Type*} [BEq α] (lt : α → α → Bool) : List α → List α → Bool
  | [], _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys =>
    if x == y then sortedSubset lt xs ys
    else if lt y x then sortedSubset lt (x :: xs) ys
    else false

/-- Soundness of `sortedSubset`: `sortedSubset lt xs ys = true` implies `∀ x ∈ xs, x ∈ ys`. -/
theorem mem_of_sortedSubset {α : Type*} [BEq α] [LawfulBEq α] (lt : α → α → Bool) :
    ∀ {xs ys : List α}, sortedSubset lt xs ys = true → ∀ x ∈ xs, x ∈ ys
  | [], _, _, x, hx => absurd hx List.not_mem_nil
  | _ :: _, [], h, _, _ => by simp [sortedSubset] at h
  | x :: xs, y :: ys, h, z, hz => by
    rw [sortedSubset] at h
    split_ifs at h with hxy hlt
    · have heq : x = y := beq_iff_eq.mp hxy
      rcases List.mem_cons.mp hz with rfl | hzx
      · simp [heq]
      · exact List.mem_cons_of_mem y (mem_of_sortedSubset lt h z hzx)
    · exact List.mem_cons_of_mem y (mem_of_sortedSubset lt h z hz)

/-- Structurally-recursive sorted merge helper for `mergeSorted`. -/
@[expose] def mergeSortedWith {α : Type*} (le : α → α → Bool) (x : α) (xs : List α)
    (rec_xs : List α → List α) : List α → List α
  | [] => x :: xs
  | y :: ys => if le x y then x :: rec_xs (y :: ys) else y :: mergeSortedWith le x xs rec_xs ys

/-- Structurally-recursive merge of two ordered lists. -/
@[expose] def mergeSorted {α : Type*} (le : α → α → Bool) : List α → List α → List α
  | [], ys => ys
  | x :: xs, ys => mergeSortedWith le x xs (mergeSorted le xs) ys

private theorem mem_of_mem_mergeSortedWith {α : Type*} (le : α → α → Bool) (x : α) (xs : List α)
    (rec_xs : List α → List α)
    (hrec : ∀ {ws : List α} {z : α}, z ∈ rec_xs ws → z ∈ xs ∨ z ∈ ws) :
    ∀ {ys : List α} {z : α}, z ∈ mergeSortedWith le x xs rec_xs ys → z ∈ x :: xs ∨ z ∈ ys
  | [], z, hz => Or.inl hz
  | y :: ys, z, hz => by
    rw [mergeSortedWith] at hz
    split_ifs at hz
    · rcases List.mem_cons.mp hz with rfl | hrest
      · exact Or.inl (by simp)
      · rcases hrec hrest with h1 | h2
        · exact Or.inl (List.mem_cons_of_mem x h1)
        · exact Or.inr h2
    · rcases List.mem_cons.mp hz with rfl | hrest
      · exact Or.inr (by simp)
      · rcases mem_of_mem_mergeSortedWith le x xs rec_xs hrec hrest with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (List.mem_cons_of_mem y h2)

private theorem mem_of_mem_mergeSorted {α : Type*} (le : α → α → Bool) :
    ∀ {xs ys : List α} {z : α}, z ∈ mergeSorted le xs ys → z ∈ xs ∨ z ∈ ys
  | [], _, _, hz => Or.inr hz
  | x :: xs, ys, z, hz => by
    rw [mergeSorted] at hz
    exact mem_of_mem_mergeSortedWith le x xs (mergeSorted le xs)
      (fun h ↦ mem_of_mem_mergeSorted le h) hz

/-- One bottom-up pass merging adjacent pairs of lists. -/
@[expose] def mergePairs {α : Type*} (le : α → α → Bool) : List (List α) → List (List α)
  | a :: b :: rest => mergeSorted le a b :: mergePairs le rest
  | xss => xss

private theorem mem_of_mem_mergePairs {α : Type*} (le : α → α → Bool) :
    ∀ {xss : List (List α)} {l : List α} {z : α},
      l ∈ mergePairs le xss → z ∈ l → ∃ l' ∈ xss, z ∈ l'
  | [], _, _, hl, _ => by simp [mergePairs] at hl
  | [a], l, z, hl, hz => by
    simp only [mergePairs, List.mem_singleton] at hl
    exact ⟨a, by simp, hl ▸ hz⟩
  | a :: b :: rest, l, z, hl, hz => by
    rw [mergePairs] at hl
    rcases List.mem_cons.mp hl with rfl | hrest
    · rcases mem_of_mem_mergeSorted le hz with ha | hb
      · exact ⟨a, by simp, ha⟩
      · exact ⟨b, by simp, hb⟩
    · rcases mem_of_mem_mergePairs le hrest hz with ⟨l', hl', hzl⟩
      exact ⟨l', by simp [hl'], hzl⟩

/-- Repeatedly merge list pairs using structural fuel, terminating immediately on singletons. -/
@[expose] def mergeAllFuel {α : Type*} (le : α → α → Bool) : ℕ → List (List α) → List α
  | _, [] => []
  | _, [xs] => xs
  | 0, xss => xss.flatten
  | k + 1, xss => mergeAllFuel le k (mergePairs le xss)

private theorem mem_of_mem_mergeAllFuel {α : Type*} (le : α → α → Bool) :
    ∀ (k : ℕ) {xss : List (List α)} {z : α},
      z ∈ mergeAllFuel le k xss → ∃ l ∈ xss, z ∈ l
  | _, [], _, hz => by simp [mergeAllFuel] at hz
  | _, [xs], z, hz => ⟨xs, by simp, by simpa [mergeAllFuel] using hz⟩
  | 0, _ :: _ :: _, _, hz => by
    dsimp only [mergeAllFuel] at hz
    exact List.mem_flatten.mp hz
  | k + 1, _ :: _ :: _, z, hz => by
    dsimp only [mergeAllFuel] at hz
    rcases mem_of_mem_mergeAllFuel le k hz with ⟨l, hl, hzl⟩
    exact mem_of_mem_mergePairs le hl hzl

/-- Structurally-recursive `O(N log N)` list sort that reduces inside Lean's kernel. -/
@[expose] def fastSort {α : Type*} (le : α → α → Bool) (xs : List α) : List α :=
  mergeAllFuel le xs.length (xs.map ([·]))

/-- Every element of `fastSort le xs` belongs to `xs`. -/
theorem mem_of_mem_fastSort {α : Type*} (le : α → α → Bool) {xs : List α} {z : α}
    (hz : z ∈ fastSort le xs) : z ∈ xs := by
  rcases mem_of_mem_mergeAllFuel le xs.length hz with ⟨l, hl, hzl⟩
  rcases List.mem_map.mp hl with ⟨y, hy, rfl⟩
  simpa using (List.mem_singleton.mp hzl) ▸ hy

/-- Sparse polynomial `fernTripleProdSparse` attached to a `Fin3Key`. -/
@[expose] def fernTripleOfKey (k : Fin3Key) : SparsePoly :=
  fernTripleProdSparse 0 k.2.2.1 k.1 k.2.1 k.2.2.2

/-- Exceptional `(d - 1)`-tuple triple `(1, 2, 0)` on `fernTree d 3`. -/
@[expose] def fernExceptionalT1 (d : ℕ) : Fin 3 → Fin (d - 1) → Fin 3
  | 0, _ => 1
  | 1, _ => 2
  | 2, _ => 0

/-- First canonical exceptional root-leaf labeling `(0, [1]^*, [2]^*, (0, [0]^*))` on
`fernTree d 3`. -/
def fernExceptionalRep1 (d : ℕ) : RootLeafLabeledTree (fernTree d 3) 3 :=
  fernTupleRootLeaf d 3 0 (fernExceptionalT1 d) 0

/-- Definitional characterization of `fernExceptionalRep1`. -/
theorem fernExceptionalRep1_def (d : ℕ) :
    fernExceptionalRep1 d = fernTupleRootLeaf d 3 0 (fernExceptionalT1 d) 0 := by rfl

/-- Conjugated exceptional `(d - 1)`-tuple triple `(2, 1, 0)` on `fernTree d 3`. -/
@[expose] def fernExceptionalT2 (d : ℕ) : Fin 3 → Fin (d - 1) → Fin 3
  | 0, _ => 2
  | 1, _ => 1
  | 2, _ => 0

/-- Second canonical exceptional root-leaf labeling `(0, [2]^*, [1]^*, (0, [0]^*))` on
`fernTree d 3`. -/
def fernExceptionalRep2 (d : ℕ) : RootLeafLabeledTree (fernTree d 3) 3 :=
  fernTupleRootLeaf d 3 0 (fernExceptionalT2 d) 0

/-- Definitional characterization of `fernExceptionalRep2`. -/
theorem fernExceptionalRep2_def (d : ℕ) :
    fernExceptionalRep2 d = fernTupleRootLeaf d 3 0 (fernExceptionalT2 d) 0 := by rfl

/-- Canonical `Fin3Key` corresponding to `fernExceptionalRep1 d`. -/
@[expose] def fernExceptionalKey (d : ℕ) : Fin3Key :=
  (List.replicate (d - 1) 1, List.replicate (d - 1) 2, 0, List.replicate (d - 1) 0)

private def fernChild0Step {d k : ℕ} (w : LeafVertex (fernTree d k)) :
    LeafVertex (fernTree d (k + 1)) :=
  ⟨.child ⟨0, Nat.zero_lt_succ _⟩ w.1, w.2⟩

private theorem isLeaf_replicate_root_aux :
    ∀ (m : ℕ) (q : Fin m),
      (TreeVertex.rootVertex (List.replicate m (OrderedTree.node () []))[q.1]).isLeaf = true
  | _ + 1, ⟨0, _⟩ => rfl
  | m + 1, ⟨q + 1, hq⟩ => isLeaf_replicate_root_aux m ⟨q, Nat.lt_of_succ_lt_succ hq⟩

private def fernReplicateStep (d k : ℕ) (q : Fin (d - 1)) :
    LeafVertex (fernTree d (k + 1)) :=
  ⟨.child ⟨q.1 + 1, by simp only [List.length_cons, List.length_replicate]; omega⟩
    (TreeVertex.rootVertex _), by exact isLeaf_replicate_root_aux (d - 1) q⟩

private def restrictChild0 {d k m : ℕ}
    (μ : RootLeafLabeledTree (fernTree d (k + 1)) m) : RootLeafLabeledTree (fernTree d k) m
  | ⟨w, _hw⟩ =>
    if hleaf : w.isLeaf = true then
      μ ⟨(fernChild0Step ⟨w, hleaf⟩).1,
        TreeVertex.isRootOrLeaf_of_isLeaf (fernChild0Step ⟨w, hleaf⟩).2⟩
    else
      μ ⟨TreeVertex.rootVertex _, TreeVertex.isRootOrLeaf_rootVertex _⟩

private theorem treeVertex_eq_root_of_leaf {T : PlaneTree} (hT : T = .node () [])
    (w : TreeVertex T) : w = TreeVertex.rootVertex T := by
  subst hT
  cases w with
  | root => rfl
  | child i _ => exact Fin.elim0 i

private theorem fernTuple_ext_child0 {d k m : ℕ}
    (x₁ x₂ : Fin m) (t : Fin (k + 1) → Fin (d - 1) → Fin m) (vn : Fin m)
    (w : LeafVertex (fernTree d (k + 1))) :
    fernTupleRootLeaf d (k + 1) x₁ t vn ⟨w.1, TreeVertex.isRootOrLeaf_of_isLeaf w.2⟩ =
      fernTupleRootLeaf d (k + 1) x₂ t vn ⟨w.1, TreeVertex.isRootOrLeaf_of_isLeaf w.2⟩ := by
  rcases w with ⟨w, hw⟩
  cases w with
  | root => exact absurd hw Bool.false_ne_true
  | child idx _ => rcases idx with ⟨_ | _⟩ <;> rfl

private theorem fern_rootLeaf_cases (d k : ℕ) (v : RootLeafVertex (fernTree d (k + 1))) :
    v = ⟨TreeVertex.rootVertex (fernTree d (k + 1)), TreeVertex.isRootOrLeaf_rootVertex _⟩ ∨
    (∃ w : LeafVertex (fernTree d k),
      v = ⟨(fernChild0Step w).1, TreeVertex.isRootOrLeaf_of_isLeaf (fernChild0Step w).2⟩) ∨
    (∃ q : Fin (d - 1),
      v = ⟨(fernReplicateStep d k q).1,
        TreeVertex.isRootOrLeaf_of_isLeaf (fernReplicateStep d k q).2⟩) := by
  rcases v with ⟨v, hv⟩
  cases v with
  | root => exact Or.inl rfl
  | child idx w =>
    rcases idx with ⟨_ | q, hq⟩
    · exact Or.inr (Or.inl ⟨⟨w, hv⟩, rfl⟩)
    · simp only [List.length_cons, List.length_replicate, Nat.add_lt_add_iff_right] at hq
      refine Or.inr (Or.inr ⟨⟨q, hq⟩, Subtype.ext ?_⟩)
      have hT : (fernTree d k :: List.replicate (d - 1) (.node () []))[q + 1] = .node () [] := by
        simp
      have hw := treeVertex_eq_root_of_leaf hT w
      change TreeVertex.child ⟨q + 1, _⟩ w = TreeVertex.child ⟨q + 1, _⟩ (TreeVertex.rootVertex _)
      exact congrArg (TreeVertex.child ⟨q + 1, _⟩) hw

private theorem fernTree_eq_fernTupleRootLeaf_succ (d : ℕ) :
    ∀ (k : ℕ) {m : ℕ} (μ : RootLeafLabeledTree (fernTree d (k + 1)) m),
      ∃ r t vn, μ = fernTupleRootLeaf d (k + 1) r t vn
  | 0, _, μ => by
    let r := μ ⟨TreeVertex.rootVertex (fernTree d 1), TreeVertex.isRootOrLeaf_rootVertex _⟩
    let vnLeaf : LeafVertex (fernTree d 0) := ⟨TreeVertex.rootVertex (fernTree d 0), rfl⟩
    let vn := μ ⟨(fernChild0Step vnLeaf).1,
      TreeVertex.isRootOrLeaf_of_isLeaf (fernChild0Step vnLeaf).2⟩
    let t : Fin 1 → Fin (d - 1) → _ := fun _ q ↦
      μ ⟨(fernReplicateStep d 0 q).1,
        TreeVertex.isRootOrLeaf_of_isLeaf (fernReplicateStep d 0 q).2⟩
    refine ⟨r, t, vn, funext fun v ↦ ?_⟩
    rcases fern_rootLeaf_cases d 0 v with rfl | ⟨w, rfl⟩ | ⟨q, rfl⟩
    · rfl
    · have hw : w = vnLeaf := Subtype.ext (treeVertex_eq_root_of_leaf rfl w.1)
      rw [hw]; rfl
    · rfl
  | k + 1, _, μ => by
    obtain ⟨_, t₀, vn, hμ₀⟩ := fernTree_eq_fernTupleRootLeaf_succ d k (restrictChild0 μ)
    let r := μ ⟨TreeVertex.rootVertex (fernTree d (k + 2)), TreeVertex.isRootOrLeaf_rootVertex _⟩
    let t : Fin (k + 2) → Fin (d - 1) → _ := Fin.cons
      (fun q ↦ μ ⟨(fernReplicateStep d (k + 1) q).1,
        TreeVertex.isRootOrLeaf_of_isLeaf (fernReplicateStep d (k + 1) q).2⟩)
      t₀
    refine ⟨r, t, vn, funext fun v ↦ ?_⟩
    rcases fern_rootLeaf_cases d (k + 1) v with rfl | ⟨w, rfl⟩ | ⟨q, rfl⟩
    · rfl
    · have hval := congrFun hμ₀ ⟨w.1, TreeVertex.isRootOrLeaf_of_isLeaf w.2⟩
      have hleft : restrictChild0 μ ⟨w.1, TreeVertex.isRootOrLeaf_of_isLeaf w.2⟩ =
          μ ⟨(fernChild0Step w).1,
            TreeVertex.isRootOrLeaf_of_isLeaf (fernChild0Step w).2⟩ := by
        simp only [restrictChild0, w.2, ↓reduceDIte]
      rw [← hleft, hval]
      change fernTupleRootLeaf d (k + 1) _ _ vn ⟨w.1, TreeVertex.isRootOrLeaf_of_isLeaf w.2⟩ =
        fernTupleRootLeaf d (k + 1) vn (fun j ↦ t j.succ) vn
          ⟨w.1, TreeVertex.isRootOrLeaf_of_isLeaf w.2⟩
      have hts : (fun j : Fin (k + 1) ↦ t j.succ) = t₀ := by funext j; simp [t]
      rw [hts]
      exact fernTuple_ext_child0 _ _ _ _ w
    · change μ _ = t 0 q
      simp [t]

private theorem count_ofFn_eq_card {α : Type*} [DecidableEq α] (a : α) :
    ∀ {m : ℕ} (g : Fin m → α),
      (List.ofFn g).count a = (Finset.univ.filter fun i : Fin m ↦ g i = a).card
  | 0, _ => by simp
  | _ + 1, g => by
    rw [List.ofFn_succ, List.count_cons, count_ofFn_eq_card a (fun i ↦ g i.succ), Fin.univ_succ,
      Finset.filter_cons]
    by_cases h0 : g 0 = a <;> simp [h0, Finset.filter_map, Finset.card_map]

private theorem count_ofFn_comp_perm {α : Type*} [DecidableEq α] {k : ℕ}
    (f : Fin k → α) (π : Equiv.Perm (Fin k)) (a : α) :
    (List.ofFn (f ∘ π)).count a = (List.ofFn f).count a := by
  rw [count_ofFn_eq_card a (f ∘ π), count_ofFn_eq_card a f]
  exact Finset.card_bij (fun i _ ↦ π i) (fun i hi ↦ by simpa using hi)
    (fun _ _ _ _ h ↦ π.injective h)
    (fun j hj ↦ ⟨π.symm j, by simpa using hj, π.apply_symm_apply j⟩)

private theorem count_map_swap12 (l : List (Fin 3)) (a : Fin 3) :
    (l.map (Equiv.swap (1 : Fin 3) 2)).count a = l.count (Equiv.swap (1 : Fin 3) 2 a) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.count_cons, List.count_cons, ih]
    fin_cases x <;> fin_cases a <;> simp [Equiv.swap_apply_def]

private theorem monotone_iff_pairwise_ofFn {α : Type*} [Preorder α] {k : ℕ} (f : Fin k → α) :
    Monotone f ↔ (List.ofFn f).Pairwise (· ≤ ·) := by
  rw [List.pairwise_ofFn]
  exact ⟨fun hm _ _ hij ↦ hm hij.le,
    fun hlt _ _ hij ↦ (eq_or_lt_of_le hij).elim (fun h ↦ h ▸ le_rfl) (fun h ↦ hlt h)⟩

private theorem perm_fernTupleRootLeaf_fin3 {d : ℕ} :
    ∀ {n : ℕ} (σ : Equiv.Perm (Fin 3))
      (r : Fin 3) (t : Fin n → Fin (d - 1) → Fin 3) (vn : Fin 3),
      (fun v ↦ σ (fernTupleRootLeaf d n r t vn v)) =
        fernTupleRootLeaf d n (σ r) (fun k q ↦ σ (t k q)) (σ vn)
  | 0, _, _, _, _ => rfl
  | k + 1, σ, r, t, vn => by
    funext v
    rcases fern_rootLeaf_cases d k v with rfl | ⟨w, rfl⟩ | ⟨q, rfl⟩
    · rfl
    · exact congrFun (perm_fernTupleRootLeaf_fin3 σ vn (fun j ↦ t j.succ) vn)
        ⟨w.1, TreeVertex.isRootOrLeaf_of_isLeaf w.2⟩
    · rfl

private theorem eq_of_fernTupleRootLeaf_fin3 {d : ℕ}
    {r₁ r₂ : Fin 3} {t₁ t₂ : Fin 3 → Fin (d - 1) → Fin 3} {vn₁ vn₂ : Fin 3}
    (h : fernTupleRootLeaf d 3 r₁ t₁ vn₁ = fernTupleRootLeaf d 3 r₂ t₂ vn₂) :
    t₁ 0 = t₂ 0 ∧ t₁ 1 = t₂ 1 ∧ vn₁ = vn₂ ∧ t₁ 2 = t₂ 2 := by
  have h0 : ∀ q : Fin (d - 1), t₁ 0 q = t₂ 0 q := fun q ↦
    congrFun h ⟨(fernReplicateStep d 2 q).1,
      TreeVertex.isRootOrLeaf_of_isLeaf (fernReplicateStep d 2 q).2⟩
  have h1 : ∀ q : Fin (d - 1), t₁ 1 q = t₂ 1 q := fun q ↦
    congrFun h ⟨(fernChild0Step (fernReplicateStep d 1 q)).1,
      TreeVertex.isRootOrLeaf_of_isLeaf (fernChild0Step (fernReplicateStep d 1 q)).2⟩
  have hvnLeaf : LeafVertex (fernTree d 0) := ⟨TreeVertex.rootVertex (fernTree d 0), rfl⟩
  have hvn : vn₁ = vn₂ :=
    congrFun h ⟨(fernChild0Step (fernChild0Step (fernChild0Step hvnLeaf))).1,
      TreeVertex.isRootOrLeaf_of_isLeaf
        (fernChild0Step (fernChild0Step (fernChild0Step hvnLeaf))).2⟩
  have h2 : ∀ q : Fin (d - 1), t₁ 2 q = t₂ 2 q := fun q ↦
    congrFun h ⟨(fernChild0Step (fernChild0Step (fernReplicateStep d 0 q))).1,
      TreeVertex.isRootOrLeaf_of_isLeaf
        (fernChild0Step (fernChild0Step (fernReplicateStep d 0 q))).2⟩
  exact ⟨funext h0, funext h1, hvn, funext h2⟩

private theorem sort_fin3_block {d : ℕ} (hd : 1 ≤ d)
    (σ : Equiv.Perm (Fin 3)) (r : Fin 3) (t₀ : Fin 3 → Fin (d - 1) → Fin 3) (vn₀ : Fin 3)
    (hr : σ r = 0) :
    ∃ (t : Fin 3 → Fin (d - 1) → Fin 3) (vn : Fin 3),
      (List.ofFn (t 0)).Pairwise (· ≤ ·) ∧
      (List.ofFn (t 1)).Pairwise (· ≤ ·) ∧
      (vn :: List.ofFn (t 2)).Pairwise (· ≤ ·) ∧
      (∀ a : Fin 3, (List.ofFn (t 0)).count a = (List.ofFn (fun q ↦ σ (t₀ 0 q))).count a) ∧
      (∀ a : Fin 3, (List.ofFn (t 1)).count a = (List.ofFn (fun q ↦ σ (t₀ 1 q))).count a) ∧
      (∀ a : Fin 3, (vn :: List.ofFn (t 2)).count a =
        (σ vn₀ :: List.ofFn (fun q ↦ σ (t₀ 2 q))).count a) ∧
      (∀ c0 c1 c2 : Fin 3,
        List.ofFn (t 0) = List.replicate (d - 1) c0 →
        List.ofFn (t 1) = List.replicate (d - 1) c1 →
        vn = c2 →
        List.ofFn (t 2) = List.replicate (d - 1) c2 →
        (fun v ↦ σ (fernTupleRootLeaf d 3 r t₀ vn₀ v)) =
          fernTupleRootLeaf d 3 0 (fun k _ ↦ ![c0, c1, c2] k) c2) ∧
      permParamRing σ
        (rootLeafSum (genericMatrix 3) (fernTree d 3) (fernTupleRootLeaf d 3 r t₀ vn₀)) =
        rootLeafSum (genericMatrix 3) (fernTree d 3) (fernTupleRootLeaf d 3 0 t vn) := by
  let p : Fin d → Fin 3 := fun j ↦
    if hj : j.1 = 0 then σ vn₀ else σ (t₀ 2 ⟨j.1 - 1, by omega⟩)
  have hp0 : p ⟨0, hd⟩ = σ vn₀ := by simp [p]
  have hpt : (fun i : Fin (d - 1) ↦ p (i.succ.cast (by omega))) = fun q ↦ σ (t₀ 2 q) := by
    funext i; simp [p]
  let π := Tuple.sort p
  let t₁ : Fin 3 → Fin (d - 1) → Fin 3 :=
    Function.update (fun k q ↦ σ (t₀ k q)) 2 (fun i ↦ p (π (i.succ.cast (by omega))))
  let vn := p (π ⟨0, hd⟩)
  let σp : Fin 3 → Equiv.Perm (Fin (d - 1)) := fun j ↦
    if j = 2 then 1 else Tuple.sort (t₁ j)
  let t : Fin 3 → Fin (d - 1) → Fin 3 := fun j ↦ t₁ j ∘ σp j
  have ht0_eq : t 0 = (fun q ↦ σ (t₀ 0 q)) ∘ Tuple.sort (t₁ 0) := by
    simp [t, σp, t₁]
  have ht1_eq : t 1 = (fun q ↦ σ (t₀ 1 q)) ∘ Tuple.sort (t₁ 1) := by
    simp [t, σp, t₁]
  have ht2_eq : t 2 = fun i ↦ p (π (i.succ.cast (by omega))) := by
    simp [t, σp, t₁]
  have hmono : ∀ j : Fin 3, Monotone (t j) := fun j ↦ by
    fin_cases j
    · change Monotone (t 0); rw [ht0_eq]; exact Tuple.monotone_sort (t₁ 0)
    · change Monotone (t 1); rw [ht1_eq]; exact Tuple.monotone_sort (t₁ 1)
    · change Monotone (t 2); rw [ht2_eq]
      exact fun a b hab ↦ Tuple.monotone_sort p (Fin.le_def.mpr (Nat.succ_le_succ hab))
  have hvn_le : ∀ i : Fin (d - 1), vn ≤ t 2 i := fun i ↦ by
    rw [ht2_eq]; exact Tuple.monotone_sort p (Fin.mk_le_mk.mpr (Nat.zero_le _))
  have hpair2 : (vn :: List.ofFn (t 2)).Pairwise (· ≤ ·) := by
    rw [List.pairwise_cons]
    refine ⟨fun y hy ↦ ?_, (monotone_iff_pairwise_ofFn (t 2)).mp (hmono 2)⟩
    rcases List.mem_ofFn.mp hy with ⟨i, rfl⟩
    exact hvn_le i
  have hlast_cnt : ∀ a : Fin 3, (vn :: List.ofFn (t 2)).count a =
      (σ vn₀ :: List.ofFn (fun q ↦ σ (t₀ 2 q))).count a := fun a ↦ by
    obtain ⟨d', hd'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
    subst hd'
    rw [ht2_eq, ← hp0, ← hpt]
    change ((p ∘ π) 0 :: List.ofFn (fun i : Fin d' ↦ (p ∘ π) i.succ)).count a =
      (p 0 :: List.ofFn (fun i : Fin d' ↦ p i.succ)).count a
    rw [← List.ofFn_succ (f := p ∘ π), ← List.ofFn_succ (f := p)]
    exact count_ofFn_comp_perm p π a
  have hswap := rootLeafSum_fernTupleRootLeaf_swapLast hd (by omega : 1 ≤ 3) (genericMatrix 3)
    0 (fun k q ↦ σ (t₀ k q)) p π
  have hperm := rootLeafSum_fernTupleRootLeaf_perm hd (by omega : 1 ≤ 3) (genericMatrix 3)
    0 t₁ vn σp
  have hsum : permParamRing σ (rootLeafSum (genericMatrix 3) (fernTree d 3)
      (fernTupleRootLeaf d 3 r t₀ vn₀)) =
      rootLeafSum (genericMatrix 3) (fernTree d 3) (fernTupleRootLeaf d 3 0 t vn) := by
    rw [permParamRing_fernTupleRootLeaf, hr]
    have hupd : Function.update (fun k q ↦ σ (t₀ k q)) ⟨3 - 1, by omega⟩
        (fun i : Fin (d - 1) ↦ p (i.succ.cast (by omega))) = fun k q ↦ σ (t₀ k q) := by
      rw [show (⟨3 - 1, by omega⟩ : Fin 3) = 2 from rfl, hpt, Function.update_eq_self]
    change rootLeafSum (genericMatrix 3) (fernTree d 3)
        (fernTupleRootLeaf d 3 0 t₁ vn) =
      rootLeafSum (genericMatrix 3) (fernTree d 3)
        (fernTupleRootLeaf d 3 0 (Function.update (fun k q ↦ σ (t₀ k q)) ⟨3 - 1, by omega⟩
          (fun i : Fin (d - 1) ↦ p (i.succ.cast (by omega)))) (p ⟨0, hd⟩)) at hswap
    rw [hp0, hupd] at hswap
    rw [← hswap]
    exact hperm.symm
  refine ⟨t, vn, (monotone_iff_pairwise_ofFn _).mp (hmono 0),
    (monotone_iff_pairwise_ofFn _).mp (hmono 1), hpair2,
    fun a ↦ by rw [ht0_eq]; exact count_ofFn_comp_perm _ _ a,
    fun a ↦ by rw [ht1_eq]; exact count_ofFn_comp_perm _ _ a,
    hlast_cnt, ?_, hsum⟩
  intro c0 c1 c2 hk0 hk1 hvn hk2
  rw [← List.ofFn_const] at hk0 hk1 hk2
  have h0f : ∀ q : Fin (d - 1), σ (t₀ 0 q) = c0 := fun q ↦ by
    have ht0 := congrFun (List.ofFn_inj.mp hk0) ((Tuple.sort (t₁ 0)).symm q)
    simpa [ht0_eq] using ht0
  have h1f : ∀ q : Fin (d - 1), σ (t₀ 1 q) = c1 := fun q ↦ by
    have ht1 := congrFun (List.ofFn_inj.mp hk1) ((Tuple.sort (t₁ 1)).symm q)
    simpa [ht1_eq] using ht1
  have hpf : ∀ j : Fin d, p j = c2 := fun j ↦ by
    have h2f := congrFun (List.ofFn_inj.mp hk2)
    let j' := π.symm j
    have hπ : π j' = j := π.apply_symm_apply j
    by_cases hj0 : j'.1 = 0
    · rw [← hπ, show j' = ⟨0, hd⟩ from Fin.ext hj0]; exact hvn
    · let i : Fin (d - 1) := ⟨j'.1 - 1, by omega⟩
      have hi : i.succ.cast (by omega) = j' := Fin.ext (by simp [i]; omega)
      rw [← hπ, ← hi]; exact (congrFun ht2_eq i).symm.trans (h2f i)
  have hvn₀ : σ vn₀ = c2 := by rw [← hp0]; exact hpf ⟨0, hd⟩
  have h2f : ∀ q : Fin (d - 1), σ (t₀ 2 q) = c2 := fun q ↦
    (congrFun hpt q).symm.trans (hpf (q.succ.cast (by omega)))
  rw [perm_fernTupleRootLeaf_fin3, hr, hvn₀]
  congr 1
  funext k q
  fin_cases k
  · exact h0f q
  · exact h1f q
  · exact h2f q

/-- Reduce membership in `jacobianIdeal d 3` for all `μ` outside the 6-element exceptional
$S_3$-orbit to checking canonical representatives satisfying `IsFin3OrbitRep` other than
`fernExceptionalKey d`. -/
theorem rootLeafSum_fernTree_fin3_mem_jacobianIdeal_except {d : ℕ} (hd : 2 ≤ d)
    (hcanon : ∀ (t : Fin 3 → Fin (d - 1) → Fin 3) (vn : Fin 3),
      IsFin3OrbitRep t vn →
      (List.ofFn (t 0), List.ofFn (t 1), vn, List.ofFn (t 2)) ≠ fernExceptionalKey d →
      rootLeafSum (genericMatrix 3) (fernTree d 3) (fernTupleRootLeaf d 3 0 t vn) ∈
        jacobianIdeal d 3)
    (μ : RootLeafLabeledTree (fernTree d 3) 3)
    (hμ : ∀ σ : Equiv.Perm (Fin 3), μ ≠ fun v ↦ σ (fernExceptionalRep1 d v)) :
    rootLeafSum (genericMatrix 3) (fernTree d 3) μ ∈ jacobianIdeal d 3 := by
  obtain ⟨r₀, t₀, vn₀, rfl⟩ := fernTree_eq_fernTupleRootLeaf_succ d 2 μ
  let σ₁ : Equiv.Perm (Fin 3) := Equiv.swap 0 r₀
  have hσ₁r : σ₁ r₀ = 0 := Equiv.swap_apply_right 0 r₀
  obtain ⟨t₁, vn₁, hp10, hp11, hp12, _, _, _, hex1, hsum₁⟩ :=
    sort_fin3_block (by omega : 1 ≤ d) σ₁ r₀ t₀ vn₀ hσ₁r
  by_cases hrep : IsFin3OrbitRep t₁ vn₁
  · have hne : (List.ofFn (t₁ 0), List.ofFn (t₁ 1), vn₁, List.ofFn (t₁ 2)) ≠
        fernExceptionalKey d := by
      intro hkey
      apply hμ σ₁⁻¹
      have h0 := congrArg Prod.fst hkey
      have h1 := congrArg (fun x ↦ x.2.1) hkey
      have hvn := congrArg (fun x ↦ x.2.2.1) hkey
      have h2 := congrArg (fun x ↦ x.2.2.2) hkey
      have heq := hex1 1 2 0 h0 h1 hvn h2
      have ht : (fun k (_ : Fin (d - 1)) ↦ ![1, 2, 0] k) = fernExceptionalT1 d := by
        funext k q; fin_cases k <;> rfl
      funext v
      have hv := congrArg (⇑σ₁⁻¹) (congrFun heq v)
      rw [Equiv.Perm.inv_def, Equiv.symm_apply_apply] at hv
      rw [hv, fernExceptionalRep1_def, ht]
      rfl
    have hm := hcanon t₁ vn₁ hrep hne
    rw [← hsum₁, permParamRing_mem_jacobianIdeal_iff (by omega)] at hm
    exact hm
  · let σ₂ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
    have hσ₂0 : σ₂ 0 = 0 := by decide
    obtain ⟨t₂, vn₂, hp20, hp21, hp22, hc20, hc21, hc22, hex2, hsum₂⟩ :=
      sort_fin3_block (by omega : 1 ≤ d) σ₂ 0 t₁ vn₁ hσ₂0
    have hrep₂ : IsFin3OrbitRep t₂ vn₂ := by
      rw [isFin3OrbitRep_iff] at hrep ⊢
      refine ⟨hp20, hp21, hp22, ?_⟩
      dsimp only
      rw [hc20 2, hc20 1, hc21 2, hc21 1, hc22 2, hc22 1,
        List.ofFn_comp' (f := t₁ 0), count_map_swap12, count_map_swap12,
        List.ofFn_comp' (f := t₁ 1), count_map_swap12, count_map_swap12,
        show (σ₂ vn₁ :: List.ofFn fun q ↦ σ₂ (t₁ 2 q)) =
          (vn₁ :: List.ofFn (t₁ 2)).map σ₂ by simp [List.ofFn_comp'],
        count_map_swap12, count_map_swap12]
      have hfail : ¬ ((List.ofFn (t₁ 0)).count 2 ≤ (List.ofFn (t₁ 0)).count 1 ∧
          ((List.ofFn (t₁ 0)).count 2 = (List.ofFn (t₁ 0)).count 1 →
            (List.ofFn (t₁ 1)).count 2 ≤ (List.ofFn (t₁ 1)).count 1 ∧
              ((List.ofFn (t₁ 1)).count 2 = (List.ofFn (t₁ 1)).count 1 →
                (vn₁ :: List.ofFn (t₁ 2)).count 2 ≤ (vn₁ :: List.ofFn (t₁ 2)).count 1))) :=
        fun h ↦ hrep ⟨hp10, hp11, hp12, h⟩
      have hs21 : σ₂ 2 = 1 := Equiv.swap_apply_right 1 2
      have hs12 : σ₂ 1 = 2 := Equiv.swap_apply_left 1 2
      rw [hs21, hs12]
      omega
    have hne₂ : (List.ofFn (t₂ 0), List.ofFn (t₂ 1), vn₂, List.ofFn (t₂ 2)) ≠
        fernExceptionalKey d := by
      intro hkey
      apply hμ (σ₂ * σ₁)⁻¹
      have h0 := congrArg Prod.fst hkey
      have h1 := congrArg (fun x ↦ x.2.1) hkey
      have hvn := congrArg (fun x ↦ x.2.2.1) hkey
      have h2 := congrArg (fun x ↦ x.2.2.2) hkey
      have heq2 := hex2 1 2 0 h0 h1 hvn h2
      rw [perm_fernTupleRootLeaf_fin3] at heq2
      obtain ⟨e0, e1, evn, e2⟩ := eq_of_fernTupleRootLeaf_fin3 heq2
      have hσ₂inv0 : σ₂⁻¹ 0 = 0 := by decide
      have hσ₂inv1 : σ₂⁻¹ 1 = 2 := by decide
      have hσ₂inv2 : σ₂⁻¹ 2 = 1 := by decide
      have hk10 : List.ofFn (t₁ 0) = List.replicate (d - 1) 2 := by
        rw [← List.ofFn_const]; congr 1; funext q
        have hq : σ₂⁻¹ (σ₂ (t₁ 0 q)) = σ₂⁻¹ 1 := congrArg (⇑σ₂⁻¹) (congrFun e0 q)
        rw [hσ₂inv1] at hq
        simpa using hq
      have hk11 : List.ofFn (t₁ 1) = List.replicate (d - 1) 1 := by
        rw [← List.ofFn_const]; congr 1; funext q
        have hq : σ₂⁻¹ (σ₂ (t₁ 1 q)) = σ₂⁻¹ 2 := congrArg (⇑σ₂⁻¹) (congrFun e1 q)
        rw [hσ₂inv2] at hq
        simpa using hq
      have hvn1 : vn₁ = 0 := by
        have hq : σ₂⁻¹ (σ₂ vn₁) = σ₂⁻¹ 0 := congrArg (⇑σ₂⁻¹) evn
        rw [hσ₂inv0] at hq
        simpa using hq
      have hk12 : List.ofFn (t₁ 2) = List.replicate (d - 1) 0 := by
        rw [← List.ofFn_const]; congr 1; funext q
        have hq : σ₂⁻¹ (σ₂ (t₁ 2 q)) = σ₂⁻¹ 0 := congrArg (⇑σ₂⁻¹) (congrFun e2 q)
        rw [hσ₂inv0] at hq
        simpa using hq
      have heq1 := hex1 2 1 0 hk10 hk11 hvn1 hk12
      have hs21 : σ₂ 2 = 1 := Equiv.swap_apply_right 1 2
      have hs12 : σ₂ 1 = 2 := Equiv.swap_apply_left 1 2
      have ht : (fun k (_ : Fin (d - 1)) ↦ σ₂ (![2, 1, 0] k)) = fernExceptionalT1 d := by
        funext k q; fin_cases k <;> simp [fernExceptionalT1, hs21, hs12, hσ₂0]
      funext v
      have hv2 := congrArg (⇑σ₂) (congrFun heq1 v)
      calc fernTupleRootLeaf d 3 r₀ t₀ vn₀ v
          = (σ₂ * σ₁)⁻¹ ((σ₂ * σ₁) (fernTupleRootLeaf d 3 r₀ t₀ vn₀ v)) := by
            rw [Equiv.Perm.inv_def, Equiv.symm_apply_apply]
        _ = (σ₂ * σ₁)⁻¹ (σ₂ (fernTupleRootLeaf d 3 0 (fun k _ ↦ ![2, 1, 0] k) 0 v)) := by
            change (σ₂ * σ₁)⁻¹ (σ₂ (σ₁ _)) = _; rw [hv2]
        _ = (σ₂ * σ₁)⁻¹ (fernExceptionalRep1 d v) := by
            rw [fernExceptionalRep1_def]
            have hp := congrFun
              (perm_fernTupleRootLeaf_fin3 σ₂ 0 (fun k _ ↦ ![2, 1, 0] k) 0) v
            rw [hσ₂0, ht] at hp
            exact congrArg (⇑(σ₂ * σ₁)⁻¹) hp
    have hm := hcanon t₂ vn₂ hrep₂ hne₂
    rw [← hsum₂, permParamRing_mem_jacobianIdeal_iff (by omega), ← hsum₁,
      permParamRing_mem_jacobianIdeal_iff (by omega)] at hm
    exact hm

/-- Cover all non-exceptional `S_3`-orbits of `fernTree d 3` via `sortedSubset` against
`allFin3OrbitReps d`. -/
theorem rootLeafSum_fernTree_fin3_mem_of_rep_cover {d : ℕ} (hd : 2 ≤ d) (hd20 : d ≤ 20)
    (covered : List Fin3Key)
    (hcover : sortedSubset ltFin3Key
      ((allFin3OrbitReps d).filter (· != fernExceptionalKey d))
      (fastSort (fun a b ↦ !ltFin3Key b a) covered) = true)
    (hmem : ∀ k ∈ covered, evalPoly (fernTripleOfKey k) ∈ jacobianIdeal d 3)
    (μ : RootLeafLabeledTree (fernTree d 3) 3)
    (hμ : ∀ σ : Equiv.Perm (Fin 3), μ ≠ fun v ↦ σ (fernExceptionalRep1 d v)) :
    rootLeafSum (genericMatrix 3) (fernTree d 3) μ ∈ jacobianIdeal d 3 := by
  refine rootLeafSum_fernTree_fin3_mem_jacobianIdeal_except hd ?_ μ hμ
  intro t vn hrep hne
  let k : Fin3Key := (List.ofFn (t 0), List.ofFn (t 1), vn, List.ofFn (t 2))
  have hmem_filt : k ∈ (allFin3OrbitReps d).filter (· != fernExceptionalKey d) := by
    rw [List.mem_filter, bne_iff_ne]
    exact ⟨mem_allFin3OrbitReps (by omega) hrep, hne⟩
  have hmem_sort := mem_of_sortedSubset ltFin3Key hcover k hmem_filt
  have hmem_cov : k ∈ covered := mem_of_mem_fastSort _ hmem_sort
  have hk_mem := hmem k hmem_cov
  rwa [fernTripleOfKey, (evalPoly_fernTripleProdSparse (by omega) hd20 0 vn t).1] at hk_mem

/-- Cover all non-exceptional `S_3`-orbits of `fernTree d 3` via direct list equality against
`(allFin3OrbitReps d).filter (· != fernExceptionalKey d)`. -/
theorem rootLeafSum_fernTree_fin3_mem_of_exact_cover {d : ℕ} (hd : 2 ≤ d) (hd20 : d ≤ 20)
    (covered : List Fin3Key)
    (hcover : ((allFin3OrbitReps d).filter (· != fernExceptionalKey d) == covered) = true)
    (hmem : ∀ k ∈ covered, evalPoly (fernTripleOfKey k) ∈ jacobianIdeal d 3)
    (μ : RootLeafLabeledTree (fernTree d 3) 3)
    (hμ : ∀ σ : Equiv.Perm (Fin 3), μ ≠ fun v ↦ σ (fernExceptionalRep1 d v)) :
    rootLeafSum (genericMatrix 3) (fernTree d 3) μ ∈ jacobianIdeal d 3 := by
  refine rootLeafSum_fernTree_fin3_mem_jacobianIdeal_except hd ?_ μ hμ
  intro t vn hrep hne
  let k : Fin3Key := (List.ofFn (t 0), List.ofFn (t 1), vn, List.ofFn (t 2))
  have hmem_filt : k ∈ (allFin3OrbitReps d).filter (· != fernExceptionalKey d) := by
    rw [List.mem_filter, bne_iff_ne]
    exact ⟨mem_allFin3OrbitReps (by omega) hrep, hne⟩
  rw [beq_iff_eq.mp hcover] at hmem_filt
  have hk_mem := hmem k hmem_filt
  rwa [fernTripleOfKey, (evalPoly_fernTripleProdSparse (by omega) hd20 0 vn t).1] at hk_mem

/-- Verify `evalPoly (fernTripleOfKey k) ∈ jacobianIdeal d 3` for every `(k, scale, terms)` item
in a `checkIdealBatch` against a verified generator array `gens`. -/
theorem evalPoly_fernTripleOfKey_mem_of_checkIdealBatch {d : ℕ} (hd : 2 ≤ d) (hd10 : d ≤ 10)
    (hs : isStrictlySorted3 (degLinearJacPoly3 d) = true)
    (gens : Array SparsePoly)
    (hgens : (gens == ((jacGenList d).map Prod.snd).toArray) = true)
    (items : List (Fin3Key × ℤ × List (ℤ × ℕ × ℕ)))
    (hbatch : checkIdealBatch gens
      (items.map fun it ↦ (fernTripleOfKey it.1, it.2.1, it.2.2)) = true) :
    ∀ it ∈ items, evalPoly (fernTripleOfKey it.1) ∈ jacobianIdeal d 3 := by
  have heq : gens = ((jacGenList d).map Prod.snd).toArray := beq_iff_eq.mp hgens
  subst heq
  obtain ⟨hgm, hgb⟩ := jacGenList_spec hd hd10 hs
  have hmem := evalPoly_mem_of_checkIdealBatch ((jacGenList d).map Prod.snd).toArray
    (by simpa using hgm) (by simpa using hgb) _ hbatch
  intro it hit
  exact hmem (fernTripleOfKey it.1, it.2.1, it.2.2) (List.mem_map.mpr ⟨it, hit, rfl⟩)

/-- Verify one partial-sum chunk `sumPolys (ts.map ...) == psum` with digit bounds. -/
@[expose] def checkIdealChunk (gens : Array SparsePoly)
    (ts : List (ℤ × ℕ × ℕ)) (psum : SparsePoly) : Bool :=
  (ts.all fun cmg ↦ monMaxDigit cmg.2.1 31 && (cmg.2.2 < gens.size)) &&
  (sumPolys (ts.map fun cmg ↦ mulMonPoly cmg.1 cmg.2.1 gens[cmg.2.2]!) == psum)

private theorem ideal_list_sum_mem_chunk {R : Type*} [CommRing R] (I : Ideal R) :
    ∀ xs : List R, (∀ x ∈ xs, x ∈ I) → xs.sum ∈ I
  | [], _ => I.zero_mem
  | x :: xs, hx =>
    I.add_mem (hx x (by simp)) (ideal_list_sum_mem_chunk I xs fun y hy ↦ hx y (by simp [hy]))

/-- Soundness of `checkIdealChunk`: the partial sum `evalPoly psum` lies in `I`. -/
theorem evalPoly_mem_of_checkIdealChunk {I : Ideal (ParamRing 3)}
    (gens : Array SparsePoly) (hgens_mem : ∀ g ∈ gens.toList, evalPoly g ∈ I)
    (hgens_bd : ∀ g ∈ gens.toList, polyMaxDigit 31 g = true)
    (ts : List (ℤ × ℕ × ℕ)) (psum : SparsePoly)
    (hchk : checkIdealChunk gens ts psum = true) :
    evalPoly psum ∈ I := by
  rw [checkIdealChunk, Bool.and_eq_true, beq_iff_eq] at hchk
  rw [← hchk.2, evalPoly_sumPolys, List.map_map]
  refine ideal_list_sum_mem_chunk I _ fun p hp ↦ ?_
  rcases List.mem_map.mp hp with ⟨⟨c, m, gIdx⟩, hcmg, rfl⟩
  have h := (List.all_eq_true.mp hchk.1) (c, m, gIdx) hcmg
  rw [Bool.and_eq_true, decide_eq_true_eq] at h
  have hget_mem : gens[gIdx]! ∈ gens.toList := by
    rw [getElem!_pos gens gIdx h.2]
    exact Array.getElem_mem_toList h.2
  dsimp only [Function.comp_def]
  rw [evalPoly_mulMonPoly h.1 (hgens_bd _ hget_mem) (by omega)]
  exact Ideal.mul_mem_left I _ (hgens_mem _ hget_mem)

/-- Verify a large ideal-membership certificate split into partial-sum chunks. -/
@[expose] def checkIdealCertChunked (gens : Array SparsePoly) (target : SparsePoly)
    (scale : ℤ) (chunks : List (List (ℤ × ℕ × ℕ) × SparsePoly)) : Bool :=
  (scale != 0) &&
  (chunks.all fun ch ↦ checkIdealChunk gens ch.1 ch.2) &&
  (scalePoly scale target == sumPolys (chunks.map Prod.snd))

/-- Soundness of `checkIdealCertChunked`: `checkIdealCertChunked gens target scale chunks = true`
implies `evalPoly target ∈ I`. -/
theorem evalPoly_mem_of_checkIdealCertChunked {I : Ideal (ParamRing 3)}
    (gens : Array SparsePoly) (hgens_mem : ∀ g ∈ gens.toList, evalPoly g ∈ I)
    (hgens_bd : ∀ g ∈ gens.toList, polyMaxDigit 31 g = true)
    (target : SparsePoly) (scale : ℤ) (chunks : List (List (ℤ × ℕ × ℕ) × SparsePoly))
    (hcheck : checkIdealCertChunked gens target scale chunks = true) :
    evalPoly target ∈ I := by
  rw [checkIdealCertChunked, Bool.and_eq_true, Bool.and_eq_true] at hcheck
  have hscale0 : scale ≠ 0 := by simpa using hcheck.1.1
  have hchunks := List.all_eq_true.mp hcheck.1.2
  have heq : scalePoly scale target = sumPolys (chunks.map Prod.snd) := beq_iff_eq.mp hcheck.2
  have hsum_mem : ((chunks.map Prod.snd).map evalPoly).sum ∈ I := by
    refine ideal_list_sum_mem_chunk I _ fun p hp ↦ ?_
    rcases List.mem_map.mp hp with ⟨psum, hps, rfl⟩
    rcases List.mem_map.mp hps with ⟨ch, hch, rfl⟩
    exact evalPoly_mem_of_checkIdealChunk gens hgens_mem hgens_bd ch.1 ch.2 (hchunks ch hch)
  have hscaled_mem : MvPolynomial.C (scale : ℚ) * evalPoly target ∈ I := by
    rw [← evalPoly_scalePoly scale target, heq, evalPoly_sumPolys]
    exact hsum_mem
  have hq0 : (scale : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hscale0
  have hmul : MvPolynomial.C ((scale : ℚ)⁻¹) * (MvPolynomial.C (scale : ℚ) * evalPoly target) =
      evalPoly target := by
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hq0, map_one, one_mul]
  rw [← hmul]
  exact Ideal.mul_mem_left I _ hscaled_mem

end OrbitCompleteness

/-! ### 2. Two-Variable Ideal Membership (`n = 2`, `d = 2, 3`) -/

section TwoVariableMembership

private theorem jacGenList_sorted_2 : isStrictlySorted3 (degLinearJacPoly3 2) = true := by rfl
private theorem jacGenList_sorted_3 : isStrictlySorted3 (degLinearJacPoly3 3) = true := by rfl

private def certsN2D2 :
    List (List (Fin 2) × Fin 2 × List (Fin 2) × ℤ × List (ℤ × ℕ × ℕ)) :=
[
  ([0], 0, [0], 2, [(1, 0x1040000, 0), (-1, 0x2, 0), (-1, 0x80000, 2)]),
  ([0], 0, [1], 2, [(-1, 0x41, 0)]),
  ([0], 1, [1], 2, [(-1, 0x41, 2)]),
  ([1], 0, [0], 4, [(-2, 0x2000000, 0), (-2, 0x41, 0), (2, 0x1040000, 2), (-1, 0x0, 3)]),
  ([1], 0, [1], 2, [(-1, 0x80, 0)]),
  ([1], 1, [1], 2, [(-1, 0x80, 2)])]

private def certsN2D3 :
    List (List (Fin 2) × Fin 2 × List (Fin 2) × ℤ × List (ℤ × ℕ × ℕ)) :=
[
  ([0, 0], 0, [0, 0], 6, [(2, 0x1080000, 0), (-2, 0x3, 0), (-1, 0xc0000, 2)]),
  ([0, 0], 0, [0, 1], 3, [(-1, 0x42, 0)]),
  ([0, 0], 0, [1, 1], 6, [(-1, 0x42, 2)]),
  ([0, 0], 1, [1, 1], 6, [(-1, 0x3000000, 2), (-1, 0x81, 2), (2, 0x2040000, 4)]),
  ([0, 1], 0, [0, 0], 6, [(-2, 0x42, 0), (1, 0x1080000, 2), (-2, 0xc0000, 4)]),
  ([0, 1], 0, [0, 1], 3, [(-1, 0x81, 0)]),
  ([0, 1], 0, [1, 1], 6, [(-1, 0x81, 2)]),
  ([0, 1], 1, [1, 1], 3, [(-1, 0x81, 4)]),
  ([1, 1], 0, [0, 0], 18, [
    (-6, 0x3000000, 0), (18, 0x81, 0), (3, 0x2040000, 2), (-12, 0x42, 2), (-2, 0x0, 5)]),
  ([1, 1], 0, [0, 1], 3, [(-1, 0xc0, 0)]),
  ([1, 1], 0, [1, 1], 6, [(-1, 0xc0, 2)]),
  ([1, 1], 1, [1, 1], 3, [(-1, 0xc0, 4)])]

private theorem certsN2D2_ok : checkFin2Certs (dropRowCol2JacGens 2) 2 certsN2D2 = true := by
  decide +kernel

private theorem certsN2D3_ok : checkFin2Certs (dropRowCol2JacGens 3) 3 certsN2D3 = true := by
  decide +kernel

/-- At `n = 2`, `d = 2`, `rootLeafSum (genericMatrix 2) (fernTree 2 2) μ ∈ jacobianIdeal 2 2`
for every root-leaf labeling `μ` (`main.tex:440-444`). -/
theorem rootLeafSum_fernTree_n2_deg2_mem_jacobianIdeal
    (μ : RootLeafLabeledTree (fernTree 2 2) 2) :
    rootLeafSum (genericMatrix 2) (fernTree 2 2) μ ∈ jacobianIdeal 2 2 :=
  rootLeafSum_fernTree_fin2_mem_of_checkFin2Certs (by omega) (by omega)
    jacGenList_sorted_2 certsN2D2 certsN2D2_ok μ

/-- At `n = 2`, `d = 3`, `rootLeafSum (genericMatrix 2) (fernTree 3 2) μ ∈ jacobianIdeal 3 2`
for every root-leaf labeling `μ` (`main.tex:440-444`). -/
theorem rootLeafSum_fernTree_n2_deg3_mem_jacobianIdeal
    (μ : RootLeafLabeledTree (fernTree 3 2) 2) :
    rootLeafSum (genericMatrix 2) (fernTree 3 2) μ ∈ jacobianIdeal 3 2 :=
  rootLeafSum_fernTree_fin2_mem_of_checkFin2Certs (by omega) (by omega)
    jacGenList_sorted_3 certsN2D3 certsN2D3_ok μ

end TwoVariableMembership

/-! ### 3. Three-Variable Degree-2 Member Orbits (`n = 3`, `d = 2`) -/

section ThreeVariableDeg2Orbits

private def gens2Lit : Array SparsePoly :=
#[
  [(0x2, -2), (0x1040000, -2), (0x1001000000000, -2)],
  [
    (0x80041, -4), (0x1040002, 4), (0x2000001001, -4), (0x41040040000, -4),
    (0x1001000000002, 4), (0x1001001040000, 4)],
  [
    (0x2001041001, 8), (0x2040040041, -8), (0x41000081001, -8), (0x41040040002, 8),
    (0x1001000080041, 8), (0x1001001040002, -8)],
  [(0x41, -2), (0x2000000, -2), (0x1040000000000, -2)],
  [
    (0x80080, -4), (0x2000002, 4), (0x2000001040, -4), (0x41000001001, -4),
    (0x41041000000, -4), (0x80040040000, -4), (0x1001000000041, 4), (0x1001002000000, 4),
    (0x1040000000002, 4), (0x1040001040000, 4)],
  [
    (0x2001041040, 8), (0x2002001001, 8), (0x2040040080, -8), (0x2041000041, -8),
    (0x41000081040, -8), (0x41041000002, 8), (0x80000081001, -8), (0x80040040002, 8),
    (0x1001000080080, 8), (0x1001002000002, -8), (0x1040000080041, 8), (0x1040001040002, -8)],
  [
    (0x1040080, -4), (0x2000041, 4), (0x41000001040, -4), (0x80041000000, -4),
    (0x1040000000041, 4), (0x1040002000000, 4)],
  [
    (0x2002001040, 8), (0x2041000080, -8), (0x41002001001, 8), (0x41040040080, -8),
    (0x80000081040, -8), (0x80001041001, -8), (0x80040040041, 8), (0x80041000002, 8),
    (0x1001001040080, 8), (0x1001002000041, -8), (0x1040000080080, 8), (0x1040002000002, -8)],
  [
    (0x41002001040, 8), (0x41041000080, -8), (0x80001041040, -8), (0x80041000041, 8),
    (0x1040001040080, 8), (0x1040002000041, -8)],
  [(0x1001, -2), (0x41000000, -2), (0x2000000000000, -2)],
  [
    (0x81040, -4), (0x1041001, 4), (0x40040041, -4), (0x41000002, 4), (0x2000002000, -4),
    (0x41080000000, -4), (0x1001041000000, 4), (0x1040040040000, -4), (0x2000000000002, 4),
    (0x2000001040000, 4)],
  [
    (0x2001042000, 8), (0x2040041040, -8), (0x2041001001, 8), (0x2080000041, -8),
    (0x41000082000, -8), (0x41080000002, 8), (0x1001000081040, 8), (0x1001041000002, -8),
    (0x1040000081001, -8), (0x1040040040002, 8), (0x2000000080041, 8), (0x2000001040002, -8)],
  [
    (0x1041040, -4), (0x2001001, 4), (0x40040080, -4), (0x41000041, 4), (0x41000002000, -4),
    (0x80080000000, -4), (0x1001000001040, -4), (0x1040000001001, 4), (0x2000000000041, 4),
    (0x2000002000000, 4)],
  [
    (0x2002002000, 8), (0x2080000080, -8), (0x41040041040, -16), (0x41041001001, 16),
    (0x80000082000, -8), (0x80080000002, 8), (0x1001001041040, 16), (0x1001041000041, -16),
    (0x1040001041001, -16), (0x1040040040041, 16), (0x2000000080080, 8), (0x2000002000002, -8)],
  [
    (0x41002002000, 8), (0x41080000080, -8), (0x80001042000, -8), (0x80040041040, -8),
    (0x80041001001, 8), (0x80080000041, 8), (0x1001002001040, 8), (0x1001041000080, -8),
    (0x1040002001001, -8), (0x1040040040080, 8), (0x2000001040080, 8), (0x2000002000041, -8)],
  [
    (0x40041040, -4), (0x41001001, 4), (0x1001000002000, -4), (0x1040080000000, -4),
    (0x2000000001001, 4), (0x2000041000000, 4)],
  [
    (0x2041002000, 8), (0x2080001040, -8), (0x41040042000, -8), (0x41080001001, 8),
    (0x1001001042000, 8), (0x1001080000041, -8), (0x1040000082000, -8), (0x1040080000002, 8),
    (0x2000000081040, 8), (0x2000001041001, -8), (0x2000040040041, 8), (0x2000041000002, -8)],
  [
    (0x41041002000, 8), (0x41080001040, -8), (0x80040042000, -8), (0x80080001001, 8),
    (0x1001002002000, 8), (0x1001080000080, -8), (0x1040001042000, -8), (0x1040080000041, 8),
    (0x2000001041040, 8), (0x2000002001001, -8), (0x2000040040080, 8), (0x2000041000041, -8)],
  [
    (0x1001041002000, 8), (0x1001080001040, -8), (0x1040040042000, -8), (0x1040080001001, 8),
    (0x2000040041040, 8), (0x2000041001001, -8)]]

private theorem gens2Lit_eq :
    (gens2Lit == ((jacGenList 2).map Prod.snd).toArray) = true := by rfl

private def certsN3D2 : List (Fin3Key × ℤ × List (ℤ × ℕ × ℕ)) :=
[
  (([0], [0], 0, [0]), 4, [
    (-2, 0x4, 0), (-4, 0x80041, 0), (2, 0x1040002, 0), (-4, 0x2000001001, 0),
    (2, 0x1001000000002, 0), (1, 0x1040000, 1), (1, 0x1001000000000, 1),
    (-2, 0x2040040000, 3), (2, 0x1001000080000, 3), (2, 0x2001040000, 9),
    (-2, 0x41000080000, 9)]),
  (([0], [0], 0, [1]), 4, [
    (-2, 0x43, 0), (2, 0x3040000, 0), (-2, 0x41000001001, 0), (2, 0x1001000000041, 0),
    (2, 0x1001002000000, 0), (2, 0x1040001040000, 0), (2, 0x2041000000000, 0),
    (1, 0x2000000, 1), (1, 0x1040000000000, 1), (-2, 0x80041, 3), (-2, 0x2080000, 3),
    (-2, 0x2000001001, 3), (-2, 0x41040040000, 3), (-2, 0x1001001040000, 3),
    (-2, 0x2002000000000, 3)]),
  (([0], [0], 1, [1]), 4, [
    (-2, 0x82, 0), (2, 0x1040080, 0), (-2, 0x2000041, 0), (2, 0x4000000, 0),
    (2, 0x41000001040, 0), (-2, 0x80000001001, 0), (4, 0x1040002000000, 0),
    (2, 0x2080000000000, 0), (-2, 0x80080, 3), (-2, 0x3040000, 3), (-2, 0x2000001040, 3),
    (-2, 0x41000001001, 3), (-2, 0x80040040000, 3), (2, 0x1001000000041, 3),
    (-2, 0x1040001040000, 3), (-2, 0x2041000000000, 3), (1, 0x2000000, 4),
    (1, 0x1040000000000, 4), (-1, 0x1040000, 6), (-1, 0x1001000000000, 6),
    (-2, 0x41002000000, 9), (2, 0x80001040000, 9)]),
  (([0], [0], 1, [2]), 4, [
    (-2, 0x1042, 0), (-2, 0x1041040, 0), (-2, 0x41000041, 0), (-2, 0x43000000, 0),
    (-2, 0x1001000001040, 0), (-2, 0x1040000001001, 0), (-4, 0x1040041000000, 0),
    (-2, 0x3040000000000, 0), (-2, 0x1040, 1), (2, 0x81040, 3), (2, 0x42040000, 3),
    (2, 0x1040040040000, 3), (-1, 0x41000000, 4), (1, 0x40040000, 6), (2, 0x2000001040, 9),
    (2, 0x41041000000, 9), (2, 0x2041000000000, 9), (-1, 0x1040000000000, 10),
    (1, 0x41000000000, 15)]),
  (([0], [1], 0, [0]), 4, [
    (-2, 0x43, 0), (-2, 0x80080, 0), (-2, 0x2000001040, 0), (-2, 0x41000001001, 0),
    (2, 0x1001000000041, 0), (-1, 0x2000000, 1), (-1, 0x1040000000000, 1),
    (-2, 0x2041000000, 3), (2, 0x1040000080000, 3), (1, 0x1040000, 4),
    (1, 0x1001000000000, 4), (2, 0x2002000000, 9), (-2, 0x80000080000, 9)]),
  (([0], [1], 0, [1]), 4, [
    (-2, 0x82, 0), (-2, 0x1040080, 0), (-2, 0x41000001040, 0), (-2, 0x41000001001, 3),
    (-2, 0x41041000000, 3), (2, 0x1001000000041, 3), (2, 0x1040001040000, 3),
    (1, 0x1040000, 6), (1, 0x1001000000000, 6), (2, 0x41002000000, 9), (-2, 0x80001040000, 9)]),
  (([0], [1], 0, [2]), 4, [
    (-2, 0x1042, 0), (2, 0x1041040, 0), (4, 0x43000000, 0), (2, 0x1001000001040, 0),
    (6, 0x1040041000000, 0), (2, 0x2000002000000, 0), (4, 0x3040000000000, 0), (2, 0x1040, 1),
    (-2, 0x81040, 3), (2, 0x1041001, 3), (-2, 0x40040041, 3), (-2, 0x42040000, 3),
    (2, 0x1001000001001, 3), (2, 0x1001041000000, 3), (-2, 0x1040040040000, 3),
    (2, 0x3001000000000, 3), (2, 0x41000000, 4), (1, 0x2000000000000, 4), (-1, 0x40040000, 6),
    (-2, 0x80080, 9), (-2, 0x3040000, 9), (-4, 0x2000001040, 9), (-2, 0x41000001001, 9),
    (-4, 0x41041000000, 9), (-2, 0x80040040000, 9), (-2, 0x1001002000000, 9),
    (-6, 0x2041000000000, 9), (1, 0x1040000000000, 10), (-1, 0x41000000000, 15)]),
  (([0], [1], 1, [1]), 4, [
    (-2, 0xc1, 0), (-2, 0x2000080, 0), (-2, 0x1040000000080, 0), (-2, 0x41000001040, 3),
    (-2, 0x80000001001, 3), (-2, 0x80041000000, 3), (2, 0x1001000000080, 3),
    (2, 0x1040000000041, 3), (2, 0x1040002000000, 3), (1, 0x2000000, 6),
    (1, 0x1040000000000, 6)]),
  (([0], [1], 1, [2]), 4, [
    (-2, 0x1081, 0), (-2, 0x41000080, 0), (-2, 0x2000000000080, 0), (-2, 0x1040000001001, 3),
    (2, 0x2000000000041, 3), (1, 0x41000000, 6), (1, 0x2000000000000, 6),
    (-2, 0x41000001040, 9), (-2, 0x80041000000, 9), (2, 0x1001000000080, 9),
    (2, 0x1040002000000, 9)]),
  (([0], [1], 2, [2]), 4, [
    (-2, 0x2041, 0), (-2, 0x41001040, 0), (-2, 0x2000000001040, 0), (2, 0x40041040, 3),
    (2, 0x41001001, 3), (-2, 0x80000041, 3), (2, 0x82000000, 3), (2, 0x1001000002000, 3),
    (2, 0x1040080000000, 3), (2, 0x2000041000000, 3), (2, 0x4000000000000, 3),
    (-2, 0x40040080, 9), (-2, 0x43000000, 9), (-2, 0x41000002000, 9), (-2, 0x80080000000, 9),
    (-2, 0x1040041000000, 9), (-2, 0x3040000000000, 9), (1, 0x41000000, 12),
    (1, 0x2000000000000, 12), (-1, 0x2000000, 15), (-1, 0x1040000000000, 15)]),
  (([1], [0], 0, [0]), 4, [
    (-2, 0x43, 0), (-2, 0x80080, 0), (2, 0x1040041, 0), (2, 0x3040000, 0),
    (-2, 0x2000001040, 0), (2, 0x41041000000, 0), (2, 0x1001000000041, 0),
    (2, 0x1040001040000, 0), (2, 0x2041000000000, 0), (-1, 0x2000000, 1),
    (-1, 0x1040000000000, 1), (-2, 0x80041, 3), (-2, 0x2080000, 3), (-2, 0x2000001001, 3),
    (-2, 0x2041000000, 3), (-2, 0x41040040000, 3), (-2, 0x2002000000000, 3),
    (2, 0x1040000, 4), (1, 0x1001000000000, 4), (-2, 0x80000, 6), (2, 0x2002000000, 9),
    (-2, 0x41001040000, 9), (1, 0x41000000000, 10), (-1, 0x2000000000, 12)]),
  (([1], [0], 0, [1]), 4, [
    (-2, 0x82, 0), (-2, 0x1040080, 0), (-2, 0x41000001040, 0), (-1, 0x80, 1)]),
  (([1], [0], 0, [2]), 4, [
    (-2, 0x1042, 0), (-2, 0x40040080, 0), (-2, 0x1001000001040, 0), (-1, 0x1040, 1)]),
  (([1], [0], 1, [1]), 4, [
    (-2, 0xc1, 0), (-2, 0x2000080, 0), (-2, 0x1040000000080, 0), (2, 0x1040080, 3),
    (-2, 0x2000041, 3), (-2, 0x80000001001, 3), (-2, 0x1040002000000, 3),
    (-2, 0x2080000000000, 3), (-1, 0x80, 4), (-1, 0x2000000, 6), (-1, 0x1040000000000, 6),
    (2, 0x41000000080, 9), (2, 0x80002000000, 9), (2, 0x10c0000000000, 9)]),
  (([1], [0], 1, [2]), 4, [
    (-2, 0x1081, 0), (-2, 0x2001040, 0), (-2, 0x1040000001040, 0), (2, 0x1041040, 3),
    (-2, 0x41000041, 3), (-2, 0x1040000001001, 3), (-2, 0x1040041000000, 3),
    (-2, 0x3040000000000, 3), (-1, 0x1040, 4), (-1, 0x41000000, 6), (2, 0x41000001040, 9),
    (2, 0x80041000000, 9), (2, 0x2080000000000, 9), (-1, 0x1040000000000, 12),
    (1, 0x80000000000, 15)]),
  (([1], [0], 2, [2]), 4, [
    (-2, 0x2041, 0), (-2, 0x41001040, 0), (-2, 0x2000000001040, 0), (4, 0x40041040, 3),
    (-2, 0x80000041, 3), (2, 0x82000000, 3), (2, 0x1001000002000, 3), (2, 0x1040080000000, 3),
    (-2, 0x2000000001001, 3), (-2, 0x40040080, 9), (-2, 0x43000000, 9),
    (-2, 0x1040041000000, 9), (-1, 0x1040, 10), (-1, 0x2000000, 15), (-1, 0x1040000000000, 15)]),
  (([1], [1], 0, [0]), 4, [
    (-2, 0x82, 0), (-4, 0x1040080, 0), (-2, 0x4000000, 0), (-6, 0x41000001040, 0),
    (-2, 0x80041000000, 0), (2, 0x1001000000080, 0), (-2, 0x1040002000000, 0),
    (-2, 0x2080000000000, 0), (-1, 0x80, 1), (2, 0x1040041, 3), (2, 0x3040000, 3),
    (2, 0x2000001040, 3), (4, 0x41000001001, 3), (2, 0x41041000000, 3), (2, 0x80040040000, 3),
    (-2, 0x1001000000041, 3), (2, 0x1040001040000, 3), (4, 0x2041000000000, 3),
    (-1, 0x2000000, 4), (2, 0x1040000, 6), (-2, 0x2000000080, 9), (-2, 0x80001040000, 9),
    (-2, 0x1081000000000, 9), (-1, 0x80000000000, 10), (1, 0x41000000000, 12)]),
  (([1], [1], 0, [1]), 4, [
    (-2, 0xc1, 0), (-2, 0x2000080, 0), (-2, 0x80000001040, 0), (-2, 0x1040080, 3),
    (2, 0x2000041, 3), (-2, 0x41000001040, 3), (2, 0x80000001001, 3), (2, 0x1001000000080, 3),
    (2, 0x1040002000000, 3), (2, 0x2080000000000, 3), (1, 0x2000000, 6),
    (1, 0x1040000000000, 6), (-2, 0x41000000080, 9), (-2, 0x80002000000, 9),
    (-2, 0x10c0000000000, 9)]),
  (([1], [1], 0, [2]), 4, [
    (-2, 0x1081, 0), (-2, 0x41000080, 0), (-2, 0x1040000001040, 0), (-2, 0x40040080, 3),
    (2, 0x41000041, 3), (2, 0x1040000001001, 3), (2, 0x1040041000000, 3),
    (2, 0x3040000000000, 3), (1, 0x41000000, 6), (-2, 0x41000001040, 9),
    (-2, 0x80041000000, 9), (-2, 0x2080000000000, 9), (1, 0x1040000000000, 12),
    (-1, 0x80000000000, 15)]),
  (([1], [1], 1, [1]), 4, [
    (-2, 0xc1, 3), (-2, 0x2000080, 3), (-2, 0x80000001040, 3), (-1, 0x80, 6)]),
  (([1], [1], 1, [2]), 4, [
    (-2, 0x1081, 3), (-2, 0x41000080, 3), (-2, 0x1040000001040, 3), (-1, 0x1040, 6)]),
  (([1], [1], 2, [2]), 4, [
    (-2, 0x2041, 3), (-2, 0x80000080, 3), (-2, 0x2000000001040, 3), (-1, 0x1040, 12),
    (1, 0x80, 15)]),
  (([1], [2], 0, [1]), 4, [
    (-2, 0x1081, 0), (2, 0x2001040, 0), (-4, 0x41000080, 0), (-2, 0x2000000000080, 0),
    (-2, 0x1041040, 3), (2, 0x41000041, 3), (2, 0x1040000001001, 3), (2, 0x1040041000000, 3),
    (2, 0x3040000000000, 3), (1, 0x1040, 4), (1, 0x41000000, 6), (-4, 0x41000001040, 9),
    (-2, 0x80041000000, 9), (2, 0x1001000000080, 9), (-2, 0x2080000000000, 9), (-1, 0x80, 10),
    (1, 0x1040000000000, 12), (-1, 0x80000000000, 15)]),
  (([1], [2], 0, [2]), 4, [
    (-2, 0x2041, 0), (-2, 0x80000080, 0), (-2, 0x2000000001040, 0), (-4, 0x40041040, 3),
    (2, 0x80000041, 3), (-2, 0x82000000, 3), (-2, 0x1001000002000, 3),
    (-2, 0x1040080000000, 3), (2, 0x2000000001001, 3), (2, 0x1041040, 9), (2, 0x43000000, 9),
    (2, 0x1040041000000, 9), (1, 0x2000000, 15), (1, 0x1040000000000, 15)]),
  (([1], [2], 1, [1]), 4, [
    (-2, 0x1081, 3), (-2, 0x41000080, 3), (-2, 0x2000000000080, 3), (1, 0x1040, 6),
    (-2, 0x80000001040, 9), (2, 0x1040000000080, 9), (-1, 0x80, 12)]),
  (([1], [2], 1, [2]), 4, [
    (-2, 0x2041, 3), (-2, 0x41001040, 3), (-2, 0x2000000001040, 3), (2, 0x2001040, 9),
    (-2, 0x41000080, 9), (-1, 0x80, 15)]),
  (([1], [2], 2, [2]), 4, [
    (-2, 0x3001, 3), (-2, 0x41002000, 3), (-2, 0x2000000002000, 3), (2, 0x2002000, 9),
    (-2, 0x80000080, 9), (2, 0x1040000002000, 9), (-2, 0x2000000001040, 9), (-1, 0x1040, 15)])]

private theorem certsN3D2_batch_ok :
    checkIdealBatch gens2Lit
      (certsN3D2.map fun it ↦ (fernTripleOfKey it.1, it.2.1, it.2.2)) = true := by
  decide +kernel

private theorem certsN3D2_cover_ok :
    sortedSubset ltFin3Key
      ((allFin3OrbitReps 2).filter (· != fernExceptionalKey 2))
      (fastSort (fun a b ↦ !ltFin3Key b a) (certsN3D2.map Prod.fst)) = true := by
  decide +kernel

/-- Every non-exceptional canonical `S_3`-orbit representative `(t, vn)` at `n = 3, d = 2`
satisfies `rootLeafSum (genericMatrix 3) (fernTree 2 3) (fernTupleRootLeaf 2 3 0 t vn) ∈
jacobianIdeal 2 3`. -/
theorem rootLeafSum_fernTupleRootLeaf_n3_deg2_mem_of_rep
    (t : Fin 3 → Fin 1 → Fin 3) (vn : Fin 3) (hrep : IsFin3OrbitRep (d := 2) t vn)
    (hne : ¬ (t 0 0 = 1 ∧ t 1 0 = 2 ∧ vn = 0 ∧ t 2 0 = 0)) :
    rootLeafSum (genericMatrix 3) (fernTree 2 3) (fernTupleRootLeaf 2 3 0 t vn) ∈
      jacobianIdeal 2 3 := by
  let k : Fin3Key := (List.ofFn (t 0), List.ofFn (t 1), vn, List.ofFn (t 2))
  have hk_ne : k ≠ fernExceptionalKey 2 := by
    intro hk
    apply hne
    have hk0 : List.ofFn (t 0) = List.ofFn (fun _ : Fin 1 ↦ (1 : Fin 3)) := by
      rw [List.ofFn_const]; exact congrArg Prod.fst hk
    have hk1 : List.ofFn (t 1) = List.ofFn (fun _ : Fin 1 ↦ (2 : Fin 3)) := by
      rw [List.ofFn_const]; exact congrArg (fun x ↦ x.2.1) hk
    have hvn : vn = 0 := congrArg (fun x ↦ x.2.2.1) hk
    have hk2 : List.ofFn (t 2) = List.ofFn (fun _ : Fin 1 ↦ (0 : Fin 3)) := by
      rw [List.ofFn_const]; exact congrArg (fun x ↦ x.2.2.2) hk
    exact ⟨congrFun (List.ofFn_inj.mp hk0) 0, congrFun (List.ofFn_inj.mp hk1) 0, hvn,
      congrFun (List.ofFn_inj.mp hk2) 0⟩
  have hmem_filt : k ∈ (allFin3OrbitReps 2).filter (· != fernExceptionalKey 2) := by
    rw [List.mem_filter, bne_iff_ne]
    exact ⟨mem_allFin3OrbitReps (d := 2) (by omega) hrep, hk_ne⟩
  have hmem_cov : k ∈ certsN3D2.map Prod.fst :=
    mem_of_mem_fastSort _ (mem_of_sortedSubset ltFin3Key certsN3D2_cover_ok k hmem_filt)
  rcases List.mem_map.mp hmem_cov with ⟨it, hit, hiteq⟩
  have hbatch := evalPoly_fernTripleOfKey_mem_of_checkIdealBatch (d := 2) (by omega) (by omega)
    jacGenList_sorted_2 gens2Lit gens2Lit_eq certsN3D2 certsN3D2_batch_ok it hit
  rw [hiteq] at hbatch
  rwa [fernTripleOfKey, (evalPoly_fernTripleProdSparse (d := 2) (by omega) (by omega) 0 vn t).1]
    at hbatch

/-- At `n = 3, d = 2`, every root-leaf labeling `μ` outside the 6-element exceptional
$S_3$-orbit satisfies `rootLeafSum (genericMatrix 3) (fernTree 2 3) μ ∈ jacobianIdeal 2 3`
(`main.tex:452-461`). -/
theorem rootLeafSum_fernTree_n3_deg2_member_orbits
    (μ : RootLeafLabeledTree (fernTree 2 3) 3)
    (hμ : ∀ σ : Equiv.Perm (Fin 3), μ ≠ fun v ↦ σ (fernExceptionalRep1 2 v)) :
    rootLeafSum (genericMatrix 3) (fernTree 2 3) μ ∈ jacobianIdeal 2 3 := by
  refine rootLeafSum_fernTree_fin3_mem_of_rep_cover (d := 2) (by omega) (by omega)
    (certsN3D2.map Prod.fst) certsN3D2_cover_ok ?_ μ hμ
  intro k hk
  rcases List.mem_map.mp hk with ⟨it, hit, rfl⟩
  exact evalPoly_fernTripleOfKey_mem_of_checkIdealBatch (d := 2) (by omega) (by omega)
    jacGenList_sorted_2 gens2Lit gens2Lit_eq certsN3D2 certsN3D2_batch_ok it hit

end ThreeVariableDeg2Orbits

/-! ### 4. Exceptional Degree-2 Sum, Product, Square, and Radical (`n = 3`, `d = 2`) -/

section ExceptionalDeg2

private def z1SparseDeg2 : SparsePoly :=
  fernTripleProdSparse 0 0 [1] [2] [0]

private def z2SparseDeg2 : SparsePoly :=
  fernTripleProdSparse 0 0 [2] [1] [0]

private def certZ1PlusZ2Deg2 : List (ℤ × ℕ × ℕ) :=
[
    (-8, 0x1042, 0), (8, 0x43000000, 0), (-4, 0x80080000000, 0), (8, 0x1040041000000, 0),
    (12, 0x2000002000000, 0), (8, 0x3040000000000, 0), (4, 0x1040, 1), (-8, 0x81040, 3),
    (12, 0x1041001, 3), (-4, 0x40040041, 3), (-8, 0x2000002000, 3), (12, 0x1001000001001, 3),
    (12, 0x1001041000000, 3), (-8, 0x1040040040000, 3), (4, 0x3001000000000, 3),
    (2, 0x41000000, 4), (2, 0x2000000000000, 4), (-8, 0x80080, 9), (-8, 0x3040000, 9),
    (-8, 0x2000001040, 9), (-4, 0x41000001001, 9), (-8, 0x41041000000, 9),
    (-12, 0x1001002000000, 9), (-12, 0x2041000000000, 9), (2, 0x2000000, 10),
    (2, 0x1040000000000, 10), (-1, 0x0, 13)]

private def certZ1MulZ2ChunksDeg2 : List (List (ℤ × ℕ × ℕ) × SparsePoly) :=
[
    ([
      (-2, 0x2086, 0), (-4, 0x820c3, 0), (2, 0x10c20c1, 0), (-2, 0x2082082, 0),
      (2, 0x30c2080, 0), (-2, 0x400410c4, 0), (-2, 0x400c1101, 0), (-2, 0x410810c2, 0),
      (-2, 0x420c10c0, 0), (-4, 0x2000003083, 0), (2, 0x2001043081, 0), (-2, 0x20400420c1, 0),
      (-2, 0x2041002082, 0), (2, 0x2042042080, 0), (-2, 0x20800010c2, 0),
      (-2, 0x20810410c0, 0), (-2, 0x41000003044, 0), (-2, 0x41000083081, 0),
      (2, 0x41001043042, 0), (-2, 0x41002083040, 0), (-2, 0x41040042082, 0),
      (-2, 0x41041082080, 0), (-2, 0x41044042000, 0), (-2, 0x43000004041, 0),
      (-2, 0x43041003040, 0), (-2, 0x43080002080, 0), (-2, 0x80000083042, 0),
      (2, 0x800010c3040, 0), (-2, 0x800400c2080, 0), (2, 0x82040043040, 0),
      (2, 0x10010000820c1, 0), (-2, 0x1001001042082, 0), (2, 0x1001002082080, 0),
      (2, 0x1001005042000, 0), (2, 0x10010400410c2, 0), (2, 0x10010410810c0, 0),
      (2, 0x1003000003081, 0), (4, 0x1003002003040, 0), (-2, 0x1003041002080, 0),
      (2, 0x10030800010c0, 0)],
    [
      (0x2088, 4), (0x820c5, 8), (0x1042086, 4), (0x10c20c3, 4), (0x2082084, 4),
      (0x21020c1, -4), (0x4102080, -4), (0x400410c6, 4), (0x400c1103, 4), (0x410810c4, 8),
      (0x41101101, 4), (0x420c10c2, 8), (0x431010c0, 4), (0x2000003085, 8), (0x2001043083, 4),
      (0x2002083081, -4), (0x20400420c3, 4), (0x2041002084, 4), (0x20410820c1, 4),
      (0x2043082080, -4), (0x20800010c4, 4), (0x20810410c2, 8), (0x20820810c0, 4),
      (0x41000003046, 4), (0x41000083083, 4), (0x410010c3081, 4), (0x410030c3040, 4),
      (0x41040042084, 4), (0x41041082082, 8), (0x410420c2080, 4), (0x41044042002, 4),
      (0x41045082000, 4), (0x43000004043, 4), (0x43001044041, 4), (0x43041003042, 4),
      (0x43042043040, 4), (0x43080002082, 4), (0x43081042080, 4), (0x80000083044, 4),
      (0x80002103040, -4), (0x800400c2082, 4), (0x80041102080, 4), (0x82040043042, -4),
      (0x82041083040, -4), (0x1001000002086, 4), (0x10010000820c3, 4), (0x1001001042084, 4),
      (0x10010010c20c1, -8), (0x1001002082082, 4), (0x10010030c2080, -8),
      (0x1001005042002, -4), (0x1001006082000, -4), (0x10010400c1101, 4),
      (0x10010410810c2, -4), (0x1003000003083, 4), (0x1003001043081, -8),
      (0x1003002003042, -8), (0x1003003043040, -8), (0x10030400420c1, 4),
      (0x1003041002082, 8), (0x1042000003044, 4), (0x1042000083081, 4), (0x1042001043042, -4),
      (0x1042002083040, 4), (0x1042040042082, 4), (0x1042041082080, 4), (0x1042044042000, 4),
      (0x1044000004041, 4), (0x1044041003040, 4), (0x1044080002080, 4), (0x1081000083042, 4),
      (0x10810010c3040, -4), (0x10810400c2080, 4), (0x1083040043040, -4),
      (0x20020000820c1, -4), (0x2002001042082, 4), (0x2002002082080, -4),
      (0x2002005042000, -4), (0x20020400410c2, -4), (0x20020410810c0, -4),
      (0x2004000003081, -4), (0x2004002003040, -8), (0x2004041002080, 4), (0x20040800010c0, -4)]),
    ([
      (-2, 0x1040000082082, 0), (-2, 0x1042000003042, 0), (-4, 0x1042040042080, 0),
      (-2, 0x1042043002000, 0), (-4, 0x1081000083040, 0), (-2, 0x1081042042000, 0),
      (-2, 0x2002000002082, 0), (2, 0x2002001042080, 0), (2, 0x2002004002000, 0),
      (4, 0x2041000082080, 0), (2, 0x2041003042000, 0), (-2, 0x2082041002000, 0),
      (2, 0x3042002002000, 0), (-1, 0x41040042080, 1), (-1, 0x41043002000, 1),
      (1, 0x1001004002000, 1), (1, 0x10010400410c0, 1), (-1, 0x1042000003040, 1),
      (-1, 0x1081041002000, 1), (1, 0x2002000002080, 1), (1, 0x2041002002000, 1),
      (-2, 0x1020c1, 3), (-2, 0x2102080, 3), (-4, 0x2000083081, 3), (-2, 0x2041082080, 3),
      (-2, 0x20800810c0, 3), (-2, 0x4000004041, 3), (-2, 0x4041003040, 3),
      (2, 0x410010c3040, 3), (2, 0x410400c2080, 3), (2, 0x41043082000, 3),
      (2, 0x43041003001, 3), (-2, 0x80000103040, 3), (-2, 0x82040043001, 3),
      (-4, 0x10010010c2080, 3), (-2, 0x1001004082000, 3), (-4, 0x1003001043040, 3),
      (-4, 0x1003002003001, 3), (2, 0x1003041002041, 3), (-2, 0x1003043002000, 3)],
    [
      (0x102102, 4), (0x21020c1, 8), (0x4102080, 4), (0x20000830c2, 8), (0x2002083081, 8),
      (0x20410820c1, 4), (0x2043082080, 4), (0x2080081101, 4), (0x20820810c0, 4),
      (0x4000004082, 4), (0x4002004041, 4), (0x4041003081, 4), (0x4043003040, 4),
      (0x410010c3081, -4), (0x410030c3040, -4), (0x41041082082, -4), (0x410420c2080, -4),
      (0x41044042002, -4), (0x41045082000, -4), (0x43040043081, 4), (0x43041003042, -4),
      (0x80000103081, 4), (0x80002103040, 4), (0x82040043042, 4), (0x82042043001, 4),
      (0x82080082080, 4), (0x82083042000, 4), (0x10010010c20c1, 8), (0x10010030c2080, 8),
      (0x1001005042002, 4), (0x1001006082000, 4), (0x10010400c1101, -4), (0x10010410810c2, 4),
      (0x1003001043081, 8), (0x1003002003042, 8), (0x1003003043040, 8), (0x1003004003001, 4),
      (0x10030400420c1, -4), (0x1003041002082, -4), (0x1003045002000, 4),
      (0x1040000082084, 4), (0x10400001020c1, 4), (0x10400010c2082, 4), (0x1040002102080, 4),
      (0x1042000003044, 4), (0x1042000083081, 12), (0x1042040042082, 4), (0x1042041082080, 8),
      (0x1042044042000, -4), (0x1044000004041, 8), (0x1044041003040, 4), (0x1081000083042, 8),
      (0x10810010c3040, 4), (0x10810400c2080, -4), (0x1081041082041, 4), (0x1083040043040, 4),
      (0x10c0000103040, 4), (0x10c2040043001, 4), (0x10c2081042000, 4), (0x2002000002084, 4),
      (0x20020000820c1, -4), (0x2002001042082, 4), (0x2002002082080, -4),
      (0x20020400410c2, 4), (0x20020410810c0, 4), (0x2004000003081, -4),
      (0x2041000082082, -4), (0x2041002082041, -4), (0x2043001043040, 4),
      (0x2043002003001, 4), (0x2043040042080, 4), (0x2043041002041, -4), (0x2043043002000, 8),
      (0x2082000083040, 8), (0x3003000002082, 8), (0x3003004002000, -4),
      (0x3042000082080, -8), (0x3042003042000, -4), (0x3083041002000, 4), (0x4043002002000, -4)]),
    ([
      (2, 0x1042000083040, 3), (-2, 0x1042001043001, 3), (2, 0x1042040042041, 3),
      (-2, 0x1042042042000, 3), (2, 0x1081000083001, 3), (2, 0x1081041082000, 3),
      (-6, 0x2002000082080, 3), (2, 0x2002001042041, 3), (-2, 0x2002003042000, 3),
      (-6, 0x2004000003040, 3), (-2, 0x2041000082041, 3), (-4, 0x2043000003001, 3),
      (-2, 0x2043041002000, 3), (-2, 0x2082040042000, 3), (4, 0x3003000002041, 3),
      (-4, 0x3003002002000, 3), (-2, 0x3042001042000, 3), (2, 0x3081000082000, 3),
      (-4, 0x4043000002000, 3), (2, 0x4002003040, 9), (-2, 0x40800010c0, 9),
      (2, 0x43001043040, 9), (2, 0x43040042080, 9), (-2, 0x82000083040, 9),
      (2, 0x82042042000, 9), (2, 0x1003004002000, 9), (2, 0x1042000082080, 9),
      (2, 0x1042003042000, 9), (4, 0x1044000003040, 9), (-2, 0x1081002082000, 9),
      (2, 0x10c2040042000, 9), (6, 0x2043002002000, 9), (2, 0x2082001042000, 9),
      (-2, 0x20c1000082000, 9), (4, 0x3083000002000, 9)],
    [
      (0x4002004041, -4), (0x4043003040, -4), (0x40800020c1, 4), (0x40c10010c0, 4),
      (0x43001044041, -4), (0x43040043081, -4), (0x43042043040, -4), (0x43081042080, -4),
      (0x82000084041, 4), (0x82041083040, 4), (0x82042043001, -4), (0x82083042000, -4),
      (0x1003004003001, -4), (0x1003045002000, -4), (0x1042000083081, -8),
      (0x1042001043042, 4), (0x1042002083040, -4), (0x1042040042082, -4),
      (0x1042041082080, -4), (0x1044000004041, -8), (0x1044041003040, -8),
      (0x1081000083042, -4), (0x1081041082041, -4), (0x10c2040043001, -4),
      (0x10c2081042000, -4), (0x20020000820c1, 12), (0x2002001042082, -4),
      (0x2002002082080, 12), (0x2002005042000, 4), (0x2004000003081, 12),
      (0x2004002003040, 8), (0x20040800010c0, 4), (0x2041000082082, 4), (0x2041002082041, 4),
      (0x2043000003042, 8), (0x2043001043040, -4), (0x2043002003001, -4),
      (0x2043040042080, -4), (0x2043041002041, 4), (0x2043043002000, -8),
      (0x3003000002082, -8), (0x3003004002000, 4), (0x3042000082080, 8), (0x3042003042000, 4),
      (0x3044000003040, 4), (0x3083041002000, -4), (0x4043002002000, 4)])]

private theorem certZ1PlusZ2Deg2_ok :
    checkIdealCert gens2Lit (addPoly z1SparseDeg2 z2SparseDeg2) 8 certZ1PlusZ2Deg2 = true := by
  decide +kernel

private theorem certZ1MulZ2Deg2_ok :
    checkIdealCertChunked gens2Lit (mulPoly z1SparseDeg2 z2SparseDeg2) 4 certZ1MulZ2ChunksDeg2 =
      true := by
  decide +kernel

private theorem evalPoly_z1SparseDeg2 :
    evalPoly z1SparseDeg2 =
      rootLeafSum (genericMatrix 3) (fernTree 2 3) (fernExceptionalRep1 2) ∧
      polyMaxDigit 6 z1SparseDeg2 = true := by
  rw [fernExceptionalRep1_def]
  exact evalPoly_fernTripleProdSparse (d := 2) (by omega) (by omega) 0 0 (fernExceptionalT1 2)

private theorem evalPoly_z2SparseDeg2 :
    evalPoly z2SparseDeg2 =
      rootLeafSum (genericMatrix 3) (fernTree 2 3) (fernExceptionalRep2 2) ∧
      polyMaxDigit 6 z2SparseDeg2 = true := by
  rw [fernExceptionalRep2_def]
  exact evalPoly_fernTripleProdSparse (d := 2) (by omega) (by omega) 0 0 (fernExceptionalT2 2)

/-- At `n = 3, d = 2`, the sum `z₁ + z₂` of the two canonical exceptional fern elements belongs
to `jacobianIdeal 2 3` (`main.tex:464`). -/
theorem fernExceptionalSum_deg2_mem_jacobianIdeal :
    rootLeafSum (genericMatrix 3) (fernTree 2 3) (fernExceptionalRep1 2) +
      rootLeafSum (genericMatrix 3) (fernTree 2 3) (fernExceptionalRep2 2) ∈
      jacobianIdeal 2 3 := by
  have heq : gens2Lit = ((jacGenList 2).map Prod.snd).toArray := beq_iff_eq.mp gens2Lit_eq
  obtain ⟨hgm, hgb⟩ := jacGenList_spec (d := 2) (by omega) (by omega) jacGenList_sorted_2
  have hmem := evalPoly_mem_of_checkIdealCert gens2Lit (by simpa [heq] using hgm)
    (by simpa [heq] using hgb) (addPoly z1SparseDeg2 z2SparseDeg2) 8
    certZ1PlusZ2Deg2 certZ1PlusZ2Deg2_ok
  rwa [evalPoly_addPoly, evalPoly_z1SparseDeg2.1, evalPoly_z2SparseDeg2.1] at hmem

/-- At `n = 3, d = 2`, the product `z₁ * z₂` of the two canonical exceptional fern elements belongs
to `jacobianIdeal 2 3`. -/
theorem fernExceptionalMul_deg2_mem_jacobianIdeal :
    rootLeafSum (genericMatrix 3) (fernTree 2 3) (fernExceptionalRep1 2) *
      rootLeafSum (genericMatrix 3) (fernTree 2 3) (fernExceptionalRep2 2) ∈
      jacobianIdeal 2 3 := by
  have heq : gens2Lit = ((jacGenList 2).map Prod.snd).toArray := beq_iff_eq.mp gens2Lit_eq
  obtain ⟨hgm, hgb⟩ := jacGenList_spec (d := 2) (by omega) (by omega) jacGenList_sorted_2
  have hmem := evalPoly_mem_of_checkIdealCertChunked gens2Lit (by simpa [heq] using hgm)
    (by simpa [heq] using hgb) (mulPoly z1SparseDeg2 z2SparseDeg2) 4
    certZ1MulZ2ChunksDeg2 certZ1MulZ2Deg2_ok
  rwa [evalPoly_mulPoly evalPoly_z1SparseDeg2.2 evalPoly_z2SparseDeg2.2 (by omega),
    evalPoly_z1SparseDeg2.1, evalPoly_z2SparseDeg2.1] at hmem

/-- At `n = 3, d = 2`, `z₁ ^ 2 ∈ jacobianIdeal 2 3` and hence
`z₁ ∈ (jacobianIdeal 2 3).radical` (`main.tex:470`). -/
theorem fernExceptionalSq_deg2_mem_jacobianIdeal :
    (rootLeafSum (genericMatrix 3) (fernTree 2 3) (fernExceptionalRep1 2)) ^ 2 ∈
      jacobianIdeal 2 3 ∧
      rootLeafSum (genericMatrix 3) (fernTree 2 3) (fernExceptionalRep1 2) ∈
        (jacobianIdeal 2 3).radical := by
  set z₁ := rootLeafSum (genericMatrix 3) (fernTree 2 3) (fernExceptionalRep1 2)
  set z₂ := rootLeafSum (genericMatrix 3) (fernTree 2 3) (fernExceptionalRep2 2)
  have hsq : z₁ ^ 2 ∈ jacobianIdeal 2 3 := by
    have hmul : z₁ * (z₁ + z₂) ∈ jacobianIdeal 2 3 :=
      Ideal.mul_mem_left _ z₁ fernExceptionalSum_deg2_mem_jacobianIdeal
    have hsub := (jacobianIdeal 2 3).sub_mem hmul fernExceptionalMul_deg2_mem_jacobianIdeal
    have heq : z₁ * (z₁ + z₂) - z₁ * z₂ = z₁ ^ 2 := by ring
    rwa [heq] at hsub
  exact ⟨hsq, Ideal.mem_radical_iff.mpr ⟨2, hsq⟩⟩

end ExceptionalDeg2

end Papers.arxiv_2111_03771

end

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander van der Grinten, Eugenio
   Angriman, Maria Predari, Henning Meyerhenke, "New Approximation Algorithms for Forest
   Closeness Centrality -- for Individual Vertices and Vertex Groups", arXiv:2101.06192,
   https://arxiv.org/abs/2101.06192. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.Graph
public import CslibFrontier.Computability.Complexity.Problems.IndependentSet
public import CslibFrontier.Computability.Complexity.Problems.VertexCover

import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.VertexCover
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# 3-Regular Gadget Construction for NP-Hardness (Theorem 2)

This module constructs an explicit degree-counting-free transformation `cubicGraph` sending any
graph `G` with `n ≥ 2` distinct declared vertices to a 3-regular graph on `12n² + 4n` vertices
whose vertex covers of size `7n² + 3n - m` correspond bijectively (in existence) to independent
sets of size `m` in `G`.

## Main definitions

* `Papers.arxiv_2101_06192.idA`, `idP`, `idE0`, `idE1`, `idB`, `idQ`, `cubicNumVerts`:
  6-block vertex indexing for the `12n² + 4n` vertices.
* `Papers.arxiv_2101_06192.k4PlusEdges`, `hasOrigEdge`, `cubicPathEdges`, `cubicEndEdges`,
  `cubicCrossEdges`, `cubicGraph`: edge lists and assembled cubic graph.

## Main results

* `Papers.arxiv_2101_06192.cubicGraph_regular`: `(cubicGraph G).induced` is 3-regular for all
  `G` with at least 2 distinct declared vertices.
* `Papers.arxiv_2101_06192.cubicGraph_card_vertices`: the induced vertex count is `12n² + 4n`.
* `Papers.arxiv_2101_06192.cubicGraph_vc_iff`: `cubicGraph G` has a vertex cover of size
  `7n² + 3n - m` if and only if `G` has an independent set of size `m`.
-/

public section

namespace Papers.arxiv_2101_06192

open Cslib.Complexity

/-! ### 6-Block Cubic Graph Construction -/

/-- Block 0 (`A`-vertices on paths): `i * n + j` for `i, j < n`. -/
def idA (n i j : ℕ) : ℕ := i * n + j

/-- Equation lemma for `idA`. -/
theorem idA_eq (n i j : ℕ) : idA n i j = i * n + j := by rfl

/-- Block 1 (`P`-gadget vertices): `n² + 5(i n + j) + t` for `i, j < n`, `t < 5`. -/
def idP (n i j t : ℕ) : ℕ := n * n + 5 * (i * n + j) + t

/-- Equation lemma for `idP`. -/
theorem idP_eq (n i j t : ℕ) : idP n i j t = n * n + 5 * (i * n + j) + t := by rfl

/-- Block 2 (`E0`-endpoint gadget vertices): `6n² + 5i + t` for `i < n`, `t < 5`. -/
def idE0 (n i t : ℕ) : ℕ := 6 * n * n + 5 * i + t

/-- Equation lemma for `idE0`. -/
theorem idE0_eq (n i t : ℕ) : idE0 n i t = 6 * n * n + 5 * i + t := by rfl

/-- Block 3 (`E1`-endpoint gadget vertices): `6n² + 5n + 5i + t` for `i < n`, `t < 5`. -/
def idE1 (n i t : ℕ) : ℕ := 6 * n * n + 5 * n + 5 * i + t

/-- Equation lemma for `idE1`. -/
theorem idE1_eq (n i t : ℕ) : idE1 n i t = 6 * n * n + 5 * n + 5 * i + t := by rfl

/-- Block 4 (`B`-vertices on paths): `6n² + 10n + i(n - 1) + j` for `i < n`, `j < n - 1`. -/
def idB (n i j : ℕ) : ℕ := 6 * n * n + 10 * n + i * (n - 1) + j

/-- Equation lemma for `idB`. -/
theorem idB_eq (n i j : ℕ) : idB n i j = 6 * n * n + 10 * n + i * (n - 1) + j := by rfl

/-- Block 5 (`Q`-gadget vertices): `7n² + 9n + 5(i(n - 1) + j) + t` for `i < n`, `j < n - 1`,
`t < 5`. -/
def idQ (n i j t : ℕ) : ℕ := 7 * n * n + 9 * n + 5 * (i * (n - 1) + j) + t

/-- Equation lemma for `idQ`. -/
theorem idQ_eq (n i j t : ℕ) :
    idQ n i j t = 7 * n * n + 9 * n + 5 * (i * (n - 1) + j) + t := by rfl

/-- Total vertex count `12n² + 4n` of `cubicGraph` for an `n`-vertex input (`n ≥ 2`). -/
def cubicNumVerts (n : ℕ) : ℕ := 12 * n * n + 4 * n

/-- Equation lemma for `cubicNumVerts`. -/
theorem cubicNumVerts_eq (n : ℕ) : cubicNumVerts n = 12 * n * n + 4 * n := by rfl

/-- Internal edges of the 5-vertex `K₄⁺` pendant gadget on `{base, ..., base + 4}`:
`base` has internal degree 2, and `base + 1..4` have internal degree 3. -/
def k4PlusEdges (base : ℕ) : List (ℕ × ℕ) :=
  [(base, base + 1), (base, base + 2),
   (base + 1, base + 3), (base + 1, base + 4),
   (base + 2, base + 3), (base + 2, base + 4),
   (base + 3, base + 4)]

/-- Equation lemma for `k4PlusEdges`. -/
theorem k4PlusEdges_eq (base : ℕ) :
    k4PlusEdges base = [(base, base + 1), (base, base + 2), (base + 1, base + 3),
      (base + 1, base + 4), (base + 2, base + 3), (base + 2, base + 4),
      (base + 3, base + 4)] := by rfl

/-- Symmetric executable adjacency predicate on indices into `V = G.distinctVertices`. -/
def hasOrigEdge (G : Cslib.Complexity.Graph) (V : List ℕ) (i j : ℕ) : Bool :=
  decide (i ≠ j) && G.adjBool (V.getD i 0) (V.getD j 0)

/-- Equation lemma for `hasOrigEdge`. -/
theorem hasOrigEdge_eq (G : Cslib.Complexity.Graph) (V : List ℕ) (i j : ℕ) :
    hasOrigEdge G V i j = (decide (i ≠ j) && G.adjBool (V.getD i 0) (V.getD j 0)) := by rfl

/-- Path and `Q`-pendant edges of `cubicGraph`. -/
def cubicPathEdges (n : ℕ) : List (ℕ × ℕ) :=
  (List.range n).flatMap fun i ↦
    (List.range (n - 1)).flatMap fun j ↦
      [(idA n i j, idB n i j), (idB n i j, idA n i (j + 1)),
       (idB n i j, idQ n i j 0)] ++ k4PlusEdges (idQ n i j 0)

/-- Equation lemma for `cubicPathEdges`. -/
theorem cubicPathEdges_eq (n : ℕ) :
    cubicPathEdges n = (List.range n).flatMap fun i ↦ (List.range (n - 1)).flatMap fun j ↦
      [(idA n i j, idB n i j), (idB n i j, idA n i (j + 1)),
       (idB n i j, idQ n i j 0)] ++ k4PlusEdges (idQ n i j 0) := by rfl

/-- Endpoint `E0`/`E1` pendant edges of `cubicGraph`. -/
def cubicEndEdges (n : ℕ) : List (ℕ × ℕ) :=
  (List.range n).flatMap fun i ↦
    [(idA n i 0, idE0 n i 0), (idA n i (n - 1), idE1 n i 0)] ++
      k4PlusEdges (idE0 n i 0) ++ k4PlusEdges (idE1 n i 0)

/-- Equation lemma for `cubicEndEdges`. -/
theorem cubicEndEdges_eq (n : ℕ) :
    cubicEndEdges n = (List.range n).flatMap fun i ↦
      [(idA n i 0, idE0 n i 0), (idA n i (n - 1), idE1 n i 0)] ++
        k4PlusEdges (idE0 n i 0) ++ k4PlusEdges (idE1 n i 0) := by rfl

/-- Cross-edges (for original edges) and `P`-pendant edges of `cubicGraph`. -/
def cubicCrossEdges (G : Cslib.Complexity.Graph) (V : List ℕ) (n : ℕ) : List (ℕ × ℕ) :=
  (List.range n).flatMap fun i ↦
    (List.range n).flatMap fun j ↦
      (if hasOrigEdge G V i j then
        [(idA n i j, idA n j i), (idP n i j 0, idP n j i 0)]
      else
        [(idA n i j, idP n i j 0)]) ++ k4PlusEdges (idP n i j 0)

/-- Equation lemma for `cubicCrossEdges`. -/
theorem cubicCrossEdges_eq (G : Cslib.Complexity.Graph) (V : List ℕ) (n : ℕ) :
    cubicCrossEdges G V n = (List.range n).flatMap fun i ↦ (List.range n).flatMap fun j ↦
      (if hasOrigEdge G V i j then [(idA n i j, idA n j i), (idP n i j 0, idP n j i 0)]
      else [(idA n i j, idP n i j 0)]) ++ k4PlusEdges (idP n i j 0) := by rfl

/-- Construct the 3-regular graph associated with `G` on `12n² + 4n` vertices
(`n = G.distinctVertices.length`). -/
def cubicGraph (G : Cslib.Complexity.Graph) : Cslib.Complexity.Graph :=
  let V := G.distinctVertices
  let n := V.length
  ⟨List.range (cubicNumVerts n),
    cubicPathEdges n ++ cubicEndEdges n ++ cubicCrossEdges G V n⟩

/-- Equation lemma for `cubicGraph`. -/
theorem cubicGraph_eq (G : Cslib.Complexity.Graph) :
    cubicGraph G = ⟨List.range (cubicNumVerts G.distinctVertices.length),
      cubicPathEdges G.distinctVertices.length ++ cubicEndEdges G.distinctVertices.length ++
        cubicCrossEdges G G.distinctVertices G.distinctVertices.length⟩ := by rfl

/-! ### Structured Vertex Decoding and Exact 3-Regularity -/

private inductive CubicVert (n : ℕ) where
  | vA (i j : Fin n)
  | vP (i j : Fin n) (t : Fin 5)
  | vE0 (i : Fin n) (t : Fin 5)
  | vE1 (i : Fin n) (t : Fin 5)
  | vB (i : Fin n) (j : Fin (n - 1))
  | vQ (i : Fin n) (j : Fin (n - 1)) (t : Fin 5)
  deriving DecidableEq

private def encodeVert {n : ℕ} : CubicVert n → ℕ
  | .vA i j => idA n i.1 j.1
  | .vP i j t => idP n i.1 j.1 t.1
  | .vE0 i t => idE0 n i.1 t.1
  | .vE1 i t => idE1 n i.1 t.1
  | .vB i j => idB n i.1 j.1
  | .vQ i j t => idQ n i.1 j.1 t.1

private theorem mul_add_lt_mul {a b c d : ℕ} (ha : a < c) (hb : b < d) :
    a * d + b < c * d := by
  have h1 : (a + 1) * d ≤ c * d := Nat.mul_le_mul_right d ha
  nlinarith

private theorem mul_add_inj {d a₁ b₁ a₂ b₂ : ℕ} (hb₁ : b₁ < d) (hb₂ : b₂ < d)
    (h : a₁ * d + b₁ = a₂ * d + b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  have ha : a₁ = a₂ := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have : (a₁ + 1) * d ≤ a₂ * d := Nat.mul_le_mul_right d hlt
      nlinarith
    · have : (a₂ + 1) * d ≤ a₁ * d := Nat.mul_le_mul_right d hgt
      nlinarith
  subst ha
  exact ⟨rfl, by omega⟩

private theorem idA_lt {n i j : ℕ} (hi : i < n) (hj : j < n) : idA n i j < n * n :=
  mul_add_lt_mul hi hj

private theorem idP_bounds {n i j t : ℕ} (hi : i < n) (hj : j < n) (ht : t < 5) :
    n * n ≤ idP n i j t ∧ idP n i j t < 6 * n * n := by
  have h := mul_add_lt_mul hi hj
  unfold idP; constructor <;> nlinarith

private theorem idE0_bounds {n i t : ℕ} (hi : i < n) (ht : t < 5) :
    6 * n * n ≤ idE0 n i t ∧ idE0 n i t < 6 * n * n + 5 * n := by
  unfold idE0; constructor <;> nlinarith

private theorem idE1_bounds {n i t : ℕ} (hi : i < n) (ht : t < 5) :
    6 * n * n + 5 * n ≤ idE1 n i t ∧ idE1 n i t < 6 * n * n + 10 * n := by
  unfold idE1; constructor <;> nlinarith

private theorem idB_bounds {n i j : ℕ} (hn : 2 ≤ n) (hi : i < n) (hj : j < n - 1) :
    6 * n * n + 10 * n ≤ idB n i j ∧ idB n i j < 7 * n * n + 9 * n := by
  have h := mul_add_lt_mul hi hj
  have hmul : n * (n - 1) + n = n * n := by
    have : n - 1 + 1 = n := by omega
    nlinarith
  unfold idB; constructor <;> nlinarith

private theorem idQ_bounds {n i j t : ℕ} (hn : 2 ≤ n) (hi : i < n) (hj : j < n - 1) (ht : t < 5) :
    7 * n * n + 9 * n ≤ idQ n i j t ∧ idQ n i j t < cubicNumVerts n := by
  have h := mul_add_lt_mul hi hj
  have hmul : n * (n - 1) + n = n * n := by
    have : n - 1 + 1 = n := by omega
    nlinarith
  unfold idQ cubicNumVerts; constructor <;> nlinarith

private theorem encodeVert_lt {n : ℕ} (hn : 2 ≤ n) (x : CubicVert n) :
    encodeVert x < cubicNumVerts n := by
  cases x with
  | vA i j =>
      have := idA_lt i.2 j.2
      unfold encodeVert cubicNumVerts; nlinarith
  | vP i j t =>
      have := (idP_bounds i.2 j.2 t.2).2
      unfold encodeVert cubicNumVerts; nlinarith
  | vE0 i t =>
      have := (idE0_bounds i.2 t.2).2
      unfold encodeVert cubicNumVerts; nlinarith
  | vE1 i t =>
      have := (idE1_bounds i.2 t.2).2
      unfold encodeVert cubicNumVerts; nlinarith
  | vB i j =>
      have := (idB_bounds hn i.2 j.2).2
      unfold encodeVert cubicNumVerts; nlinarith
  | vQ i j t =>
      exact (idQ_bounds hn i.2 j.2 t.2).2

private theorem encodeVert_block {n : ℕ} (hn : 2 ≤ n) (x : CubicVert n) :
    match x with
    | .vA _ _ => encodeVert x < n * n
    | .vP _ _ _ => n * n ≤ encodeVert x ∧ encodeVert x < 6 * n * n
    | .vE0 _ _ => 6 * n * n ≤ encodeVert x ∧ encodeVert x < 6 * n * n + 5 * n
    | .vE1 _ _ => 6 * n * n + 5 * n ≤ encodeVert x ∧ encodeVert x < 6 * n * n + 10 * n
    | .vB _ _ => 6 * n * n + 10 * n ≤ encodeVert x ∧ encodeVert x < 7 * n * n + 9 * n
    | .vQ _ _ _ => 7 * n * n + 9 * n ≤ encodeVert x ∧ encodeVert x < cubicNumVerts n := by
  cases x with
  | vA i j => exact idA_lt i.2 j.2
  | vP i j t => exact idP_bounds i.2 j.2 t.2
  | vE0 i t => exact idE0_bounds i.2 t.2
  | vE1 i t => exact idE1_bounds i.2 t.2
  | vB i j => exact idB_bounds hn i.2 j.2
  | vQ i j t => exact idQ_bounds hn i.2 j.2 t.2

private theorem encodeVert_injective {n : ℕ} (hn : 2 ≤ n) :
    Function.Injective (encodeVert (n := n)) := by
  intro x y hxy
  have hx := encodeVert_block hn x
  have hy := encodeVert_block hn y
  cases x with
  | vA i₁ j₁ =>
      cases y with
      | vA i₂ j₂ =>
          simp only [encodeVert, idA] at hxy
          obtain ⟨hi, hj⟩ := mul_add_inj j₁.2 j₂.2 hxy
          rw [Fin.ext hi, Fin.ext hj]
      | _ => dsimp only at hx hy; nlinarith
  | vP i₁ j₁ t₁ =>
      cases y with
      | vP i₂ j₂ t₂ =>
          simp only [encodeVert, idP] at hxy
          have h1 : (i₁.1 * n + j₁.1) * 5 + t₁.1 = (i₂.1 * n + j₂.1) * 5 + t₂.1 := by omega
          obtain ⟨hq, ht⟩ := mul_add_inj t₁.2 t₂.2 h1
          obtain ⟨hi, hj⟩ := mul_add_inj j₁.2 j₂.2 hq
          rw [Fin.ext hi, Fin.ext hj, Fin.ext ht]
      | _ => dsimp only at hx hy; nlinarith
  | vE0 i₁ t₁ =>
      cases y with
      | vE0 i₂ t₂ =>
          simp only [encodeVert, idE0] at hxy
          have h1 : i₁.1 * 5 + t₁.1 = i₂.1 * 5 + t₂.1 := by omega
          obtain ⟨hi, ht⟩ := mul_add_inj t₁.2 t₂.2 h1
          rw [Fin.ext hi, Fin.ext ht]
      | _ => dsimp only at hx hy; nlinarith
  | vE1 i₁ t₁ =>
      cases y with
      | vE1 i₂ t₂ =>
          simp only [encodeVert, idE1] at hxy
          have h1 : i₁.1 * 5 + t₁.1 = i₂.1 * 5 + t₂.1 := by omega
          obtain ⟨hi, ht⟩ := mul_add_inj t₁.2 t₂.2 h1
          rw [Fin.ext hi, Fin.ext ht]
      | _ => dsimp only at hx hy; nlinarith
  | vB i₁ j₁ =>
      cases y with
      | vB i₂ j₂ =>
          simp only [encodeVert, idB] at hxy
          have h1 : i₁.1 * (n - 1) + j₁.1 = i₂.1 * (n - 1) + j₂.1 := by omega
          obtain ⟨hi, hj⟩ := mul_add_inj j₁.2 j₂.2 h1
          rw [Fin.ext hi, Fin.ext hj]
      | _ => dsimp only at hx hy; nlinarith
  | vQ i₁ j₁ t₁ =>
      cases y with
      | vQ i₂ j₂ t₂ =>
          simp only [encodeVert, idQ] at hxy
          have h1 : (i₁.1 * (n - 1) + j₁.1) * 5 + t₁.1 =
              (i₂.1 * (n - 1) + j₂.1) * 5 + t₂.1 := by omega
          obtain ⟨hq, ht⟩ := mul_add_inj t₁.2 t₂.2 h1
          obtain ⟨hi, hj⟩ := mul_add_inj j₁.2 j₂.2 hq
          rw [Fin.ext hi, Fin.ext hj, Fin.ext ht]
      | _ => dsimp only at hx hy; nlinarith

private theorem encodeVert_surjective {n : ℕ} (hn : 2 ≤ n) {v : ℕ} (hv : v < cubicNumVerts n) :
    ∃ x : CubicVert n, encodeVert x = v := by
  have hn_pos : 0 < n := by omega
  have hnm_pos : 0 < n - 1 := by omega
  have hmul : n * (n - 1) + n = n * n := by
    have : n - 1 + 1 = n := by omega
    nlinarith
  by_cases h0 : v < n * n
  · refine ⟨.vA ⟨v / n, Nat.div_lt_of_lt_mul (by nlinarith)⟩ ⟨v % n, Nat.mod_lt v hn_pos⟩, ?_⟩
    simp only [encodeVert, idA]
    have := Nat.div_add_mod v n
    nlinarith
  · by_cases h1 : v < 6 * n * n
    · let r := v - n * n
      have hrv : n * n + r = v := by omega
      have hr : r < 5 * (n * n) := by nlinarith
      let q := r / 5
      have hq : q < n * n := Nat.div_lt_of_lt_mul (by omega)
      refine ⟨.vP ⟨q / n, Nat.div_lt_of_lt_mul (by nlinarith)⟩ ⟨q % n, Nat.mod_lt q hn_pos⟩
        ⟨r % 5, Nat.mod_lt r (by decide)⟩, ?_⟩
      simp only [encodeVert, idP]
      have hdm1 : 5 * q + r % 5 = r := Nat.div_add_mod r 5
      have hdm2 : n * (q / n) + q % n = q := Nat.div_add_mod q n
      nlinarith
    · by_cases h2 : v < 6 * n * n + 5 * n
      · let r := v - 6 * n * n
        have hrv : 6 * n * n + r = v := by omega
        have hr : r < 5 * n := by omega
        refine ⟨.vE0 ⟨r / 5, Nat.div_lt_of_lt_mul (by omega)⟩
          ⟨r % 5, Nat.mod_lt r (by decide)⟩, ?_⟩
        simp only [encodeVert, idE0]
        have := Nat.div_add_mod r 5
        omega
      · by_cases h3 : v < 6 * n * n + 10 * n
        · let r := v - (6 * n * n + 5 * n)
          have hrv : 6 * n * n + 5 * n + r = v := by omega
          have hr : r < 5 * n := by omega
          refine ⟨.vE1 ⟨r / 5, Nat.div_lt_of_lt_mul (by omega)⟩
            ⟨r % 5, Nat.mod_lt r (by decide)⟩, ?_⟩
          simp only [encodeVert, idE1]
          have := Nat.div_add_mod r 5
          omega
        · by_cases h4 : v < 7 * n * n + 9 * n
          · let r := v - (6 * n * n + 10 * n)
            have hrv : 6 * n * n + 10 * n + r = v := by omega
            have hr : r < n * (n - 1) := by nlinarith
            refine ⟨.vB ⟨r / (n - 1), Nat.div_lt_of_lt_mul (by nlinarith)⟩
              ⟨r % (n - 1), Nat.mod_lt r hnm_pos⟩, ?_⟩
            simp only [encodeVert, idB]
            have := Nat.div_add_mod r (n - 1)
            nlinarith
          · let r := v - (7 * n * n + 9 * n)
            have hrv : 7 * n * n + 9 * n + r = v := by omega
            have hr : r < 5 * (n * (n - 1)) := by
              unfold cubicNumVerts at hv; nlinarith
            let q := r / 5
            have hq : q < n * (n - 1) := Nat.div_lt_of_lt_mul (by omega)
            refine ⟨.vQ ⟨q / (n - 1), Nat.div_lt_of_lt_mul (by nlinarith)⟩
              ⟨q % (n - 1), Nat.mod_lt q hnm_pos⟩ ⟨r % 5, Nat.mod_lt r (by decide)⟩, ?_⟩
            simp only [encodeVert, idQ]
            have hdm1 : 5 * q + r % 5 = r := Nat.div_add_mod r 5
            have hdm2 : (n - 1) * (q / (n - 1)) + q % (n - 1) = q := Nat.div_add_mod q (n - 1)
            nlinarith

private theorem hasOrigEdge_symm (G : Cslib.Complexity.Graph) (V : List ℕ) (i j : ℕ) :
    hasOrigEdge G V i j = hasOrigEdge G V j i := by
  apply Bool.eq_iff_iff.mpr
  simp only [hasOrigEdge, Bool.and_eq_true, decide_eq_true_eq, Graph.adjBool_eq_true_iff]
  exact ⟨fun ⟨hne, hadj⟩ ↦ ⟨hne.symm, hadj.symm⟩, fun ⟨hne, hadj⟩ ↦ ⟨hne.symm, hadj.symm⟩⟩

/-- The 3 neighbors of vertex `t : Fin 5` in a `K₄⁺` gadget with external neighbor `extNbr`. -/
private def k4PlusNbrs {α : Type*} [DecidableEq α] (mk : Fin 5 → α) (extNbr : α) :
    Fin 5 → Finset α
  | ⟨0, _⟩ => {extNbr, mk 1, mk 2}
  | ⟨1, _⟩ => {mk 0, mk 3, mk 4}
  | ⟨2, _⟩ => {mk 0, mk 3, mk 4}
  | ⟨3, _⟩ => {mk 1, mk 2, mk 4}
  | ⟨4, _⟩ => {mk 1, mk 2, mk 3}

private theorem card_k4PlusNbrs {α : Type*} [DecidableEq α] {mk : Fin 5 → α} {extNbr : α}
    (hinj : Function.Injective mk) (hext : ∀ t, mk t ≠ extNbr) (t : Fin 5) :
    (k4PlusNbrs mk extNbr t).card = 3 := by
  fin_cases t <;> simp only [k4PlusNbrs] <;>
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] <;>
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
  all_goals first
    | exact ⟨fun h ↦ hext _ h.symm, fun h ↦ hext _ h.symm⟩
    | exact fun h ↦ by have := hinj h; omega
    | exact ⟨fun h ↦ by have := hinj h; omega, fun h ↦ by have := hinj h; omega⟩

/-- Explicit 3-element neighbor set of every vertex in `cubicGraph G`
(`n = G.distinctVertices.length`, `2 ≤ n`). -/
private def cubicNbrs (G : Cslib.Complexity.Graph) (hn : 2 ≤ G.distinctVertices.length) :
    CubicVert G.distinctVertices.length → Finset (CubicVert G.distinctVertices.length)
  | .vA i j =>
      let n1 : CubicVert G.distinctVertices.length :=
        if hj0 : j.1 = 0 then .vE0 i 0 else .vB i ⟨j.1 - 1, by omega⟩
      let n2 : CubicVert G.distinctVertices.length :=
        if hjn : j.1 = G.distinctVertices.length - 1 then .vE1 i 0 else .vB i ⟨j.1, by omega⟩
      let n3 : CubicVert G.distinctVertices.length :=
        if hasOrigEdge G G.distinctVertices i.1 j.1 then .vA j i else .vP i j 0
      {n1, n2, n3}
  | .vP i j t =>
      let extNbr : CubicVert G.distinctVertices.length :=
        if hasOrigEdge G G.distinctVertices i.1 j.1 then .vP j i 0 else .vA i j
      k4PlusNbrs (.vP i j) extNbr t
  | .vE0 i t => k4PlusNbrs (.vE0 i) (.vA i ⟨0, by omega⟩) t
  | .vE1 i t => k4PlusNbrs (.vE1 i) (.vA i ⟨G.distinctVertices.length - 1, by omega⟩) t
  | .vB i j => {.vA i ⟨j.1, by omega⟩, .vA i ⟨j.1 + 1, by omega⟩, .vQ i j 0}
  | .vQ i j t => k4PlusNbrs (.vQ i j) (.vB i j) t

private theorem card_cubicNbrs (G : Cslib.Complexity.Graph)
    (hn : 2 ≤ G.distinctVertices.length) (x : CubicVert G.distinctVertices.length) :
    (cubicNbrs G hn x).card = 3 := by
  cases x with
  | vA i j =>
      dsimp only [cubicNbrs]
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp only [Finset.mem_singleton]; split_ifs <;> simp
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        refine ⟨?_, by split_ifs <;> simp⟩
        split_ifs
        · simp
        · simp
        · simp
        · simp only [CubicVert.vB.injEq, Fin.mk.injEq, not_and]; intro _; omega
  | vP i j t =>
      refine card_k4PlusNbrs (fun _ _ h ↦ by injection h) (fun _ ↦ ?_) t
      split_ifs with he
      · intro h; injection h with hi _ _
        simp only [hasOrigEdge, Bool.and_eq_true, decide_eq_true_eq] at he
        exact he.1 (congrArg Fin.val hi)
      · simp
  | vE0 i t => exact card_k4PlusNbrs (fun _ _ h ↦ by injection h) (fun _ ↦ by simp) t
  | vE1 i t => exact card_k4PlusNbrs (fun _ _ h ↦ by injection h) (fun _ ↦ by simp) t
  | vB i j =>
      dsimp only [cubicNbrs]
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or, CubicVert.vA.injEq,
          Fin.mk.injEq, reduceCtorEq, not_false_eq_true, and_true]
        intro ⟨_, h⟩; omega
  | vQ i j t => exact card_k4PlusNbrs (fun _ _ h ↦ by injection h) (fun _ ↦ by simp) t

private theorem cubicNbrs_symm (G : Cslib.Complexity.Graph)
    (hn : 2 ≤ G.distinctVertices.length) (x y : CubicVert G.distinctVertices.length) :
    y ∈ cubicNbrs G hn x → x ∈ cubicNbrs G hn y := by
  intro hy
  cases x with
  | vA i j =>
      dsimp only [cubicNbrs] at hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl
      · split_ifs with hj0
        · have hj : j = ⟨0, by omega⟩ := Fin.ext hj0
          rw [hj]; simp [cubicNbrs, k4PlusNbrs]
        · simp only [cubicNbrs, Finset.mem_insert, Finset.mem_singleton, CubicVert.vA.injEq,
            true_and]
          right; left
          exact Fin.ext (by dsimp only; omega)
      · split_ifs with hjn
        · simp only [cubicNbrs, k4PlusNbrs, Finset.mem_insert, Finset.mem_singleton,
            CubicVert.vA.injEq, true_and]
          left; exact Fin.ext hjn
        · simp [cubicNbrs]
      · split_ifs with he
        · have he' : hasOrigEdge G G.distinctVertices j.1 i.1 = true := by
            rw [hasOrigEdge_symm]; exact he
          simp [cubicNbrs, he']
        · simp [cubicNbrs, k4PlusNbrs, he]
  | vP i j t =>
      fin_cases t
      · dsimp only [cubicNbrs, k4PlusNbrs] at hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl
        · split_ifs with he
          · have he' : hasOrigEdge G G.distinctVertices j.1 i.1 = true := by
              rw [hasOrigEdge_symm]; exact he
            simp [cubicNbrs, k4PlusNbrs, he']
          · simp [cubicNbrs, he]
        · simp [cubicNbrs, k4PlusNbrs]
        · simp [cubicNbrs, k4PlusNbrs]
      · dsimp only [cubicNbrs, k4PlusNbrs] at hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl <;> simp [cubicNbrs, k4PlusNbrs]
      · dsimp only [cubicNbrs, k4PlusNbrs] at hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl <;> simp [cubicNbrs, k4PlusNbrs]
      · dsimp only [cubicNbrs, k4PlusNbrs] at hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl <;> simp [cubicNbrs, k4PlusNbrs]
      · dsimp only [cubicNbrs, k4PlusNbrs] at hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl <;> simp [cubicNbrs, k4PlusNbrs]
  | vE0 i t =>
      fin_cases t <;> dsimp only [cubicNbrs, k4PlusNbrs] at hy <;>
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy <;>
        rcases hy with rfl | rfl | rfl <;> simp [cubicNbrs, k4PlusNbrs]
  | vE1 i t =>
      fin_cases t <;> dsimp only [cubicNbrs, k4PlusNbrs] at hy <;>
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy <;>
        rcases hy with rfl | rfl | rfl <;> simp [cubicNbrs, k4PlusNbrs]
  | vB i j =>
      dsimp only [cubicNbrs] at hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl
      · dsimp only [cubicNbrs]
        have hjn : j.1 ≠ G.distinctVertices.length - 1 := by omega
        simp [hjn]
      · dsimp only [cubicNbrs]
        have hj0 : j.1 + 1 ≠ 0 := by omega
        simp only [hj0, ↓reduceDIte, Finset.mem_insert, Finset.mem_singleton]
        left
        simp
      · simp [cubicNbrs, k4PlusNbrs]
  | vQ i j t =>
      fin_cases t <;> dsimp only [cubicNbrs, k4PlusNbrs] at hy <;>
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy <;>
        rcases hy with rfl | rfl | rfl <;> simp [cubicNbrs, k4PlusNbrs]

private theorem cubicNbrs_irrefl (G : Cslib.Complexity.Graph)
    (hn : 2 ≤ G.distinctVertices.length) (x : CubicVert G.distinctVertices.length) :
    x ∉ cubicNbrs G hn x := by
  cases x with
  | vA i j =>
      dsimp only [cubicNbrs]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨?_, ?_, ?_⟩
      · split_ifs <;> simp
      · split_ifs <;> simp
      · split_ifs with he
        · simp only [CubicVert.vA.injEq, not_and]
          intro hji _
          have hne : i.1 ≠ j.1 := by
            simp only [hasOrigEdge, Bool.and_eq_true, decide_eq_true_eq] at he
            exact he.1
          exact hne (congrArg Fin.val hji)
        · simp
  | vP i j t =>
      fin_cases t <;> simp only [cubicNbrs, k4PlusNbrs, Finset.mem_insert, Finset.mem_singleton,
        not_or]
      · refine ⟨?_, by simp, by simp⟩
        split_ifs with he
        · simp only [CubicVert.vP.injEq, not_and]
          intro hji _ _
          have hne : i.1 ≠ j.1 := by
            simp only [hasOrigEdge, Bool.and_eq_true, decide_eq_true_eq] at he
            exact he.1
          exact hne (congrArg Fin.val hji)
        · simp
      · simp
      · simp
      · simp
      · simp
  | vE0 i t => fin_cases t <;> simp [cubicNbrs, k4PlusNbrs]
  | vE1 i t => fin_cases t <;> simp [cubicNbrs, k4PlusNbrs]
  | vB i j => simp [cubicNbrs]
  | vQ i j t => fin_cases t <;> simp [cubicNbrs, k4PlusNbrs]

private theorem mem_k4PlusEdges_of_pair {base : ℕ} (a b : Fin 5)
    (h : (a.1 = 0 ∧ (b.1 = 1 ∨ b.1 = 2)) ∨
         (a.1 = 1 ∧ (b.1 = 3 ∨ b.1 = 4)) ∨
         (a.1 = 2 ∧ (b.1 = 3 ∨ b.1 = 4)) ∨
         (a.1 = 3 ∧ b.1 = 4)) :
    (base + a.1, base + b.1) ∈ k4PlusEdges base := by
  simp only [k4PlusEdges, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
  fin_cases a <;> fin_cases b <;> simp at h ⊢

private theorem mem_cubicEdges_of_mem_k4PlusNbrs {n : ℕ} {G : Cslib.Complexity.Graph}
    {mk : Fin 5 → CubicVert n} {base : ℕ}
    (hinj : Function.Injective mk)
    (hbase : ∀ t : Fin 5, encodeVert (mk t) = base + t.1)
    (hk4 : ∀ e ∈ k4PlusEdges base, e ∈ (cubicGraph G).edges)
    {t s : Fin 5}
    (hs : mk s ∈ k4PlusNbrs mk (mk 0) t) (hts : s ≠ t)
    (h0 : ¬(t = 0 ∧ s = 0)) :
    (encodeVert (mk t), encodeVert (mk s)) ∈ (cubicGraph G).edges ∨
      (encodeVert (mk s), encodeVert (mk t)) ∈ (cubicGraph G).edges := by
  have hmem : ∀ p q : Fin 5,
      ((p.1 = 0 ∧ (q.1 = 1 ∨ q.1 = 2)) ∨
       (p.1 = 1 ∧ (q.1 = 3 ∨ q.1 = 4)) ∨
       (p.1 = 2 ∧ (q.1 = 3 ∨ q.1 = 4)) ∨
       (p.1 = 3 ∧ q.1 = 4)) →
      (encodeVert (mk p), encodeVert (mk q)) ∈ (cubicGraph G).edges := fun p q h ↦ by
    rw [hbase p, hbase q]
    exact hk4 _ (mem_k4PlusEdges_of_pair p q h)
  fin_cases t <;> fin_cases s <;>
    simp [k4PlusNbrs, hinj.eq_iff] at hs hts h0
  all_goals first
    | (left; exact hmem _ _ (by decide))
    | (right; exact hmem _ _ (by decide))

private theorem k4PlusEdges_sub_cubicEdges_Q (G : Cslib.Complexity.Graph)
    (i : Fin G.distinctVertices.length) (j : Fin (G.distinctVertices.length - 1)) :
    ∀ e ∈ k4PlusEdges (idQ G.distinctVertices.length i.1 j.1 0), e ∈ (cubicGraph G).edges :=
  fun _ he ↦ by
    simp only [cubicGraph, List.mem_append, cubicPathEdges, List.mem_flatMap, List.mem_range]
    exact Or.inl (Or.inl ⟨i.1, i.2, j.1, j.2, Or.inr he⟩)

private theorem k4PlusEdges_sub_cubicEdges_E0 (G : Cslib.Complexity.Graph)
    (i : Fin G.distinctVertices.length) :
    ∀ e ∈ k4PlusEdges (idE0 G.distinctVertices.length i.1 0), e ∈ (cubicGraph G).edges :=
  fun _ he ↦ by
    simp only [cubicGraph, List.mem_append, cubicEndEdges, List.mem_flatMap, List.mem_range]
    exact Or.inl (Or.inr ⟨i.1, i.2, Or.inl (Or.inr he)⟩)

private theorem k4PlusEdges_sub_cubicEdges_E1 (G : Cslib.Complexity.Graph)
    (i : Fin G.distinctVertices.length) :
    ∀ e ∈ k4PlusEdges (idE1 G.distinctVertices.length i.1 0), e ∈ (cubicGraph G).edges :=
  fun _ he ↦ by
    simp only [cubicGraph, List.mem_append, cubicEndEdges, List.mem_flatMap, List.mem_range]
    exact Or.inl (Or.inr ⟨i.1, i.2, Or.inr he⟩)

private theorem k4PlusEdges_sub_cubicEdges_P (G : Cslib.Complexity.Graph)
    (i j : Fin G.distinctVertices.length) :
    ∀ e ∈ k4PlusEdges (idP G.distinctVertices.length i.1 j.1 0), e ∈ (cubicGraph G).edges :=
  fun _ he ↦ by
    simp only [cubicGraph, List.mem_append, cubicCrossEdges, List.mem_flatMap, List.mem_range]
    exact Or.inr ⟨i.1, i.2, j.1, j.2, Or.inr he⟩

private theorem mem_cubicEdges_k4Plus_nonzero {G : Cslib.Complexity.Graph}
    {mk : Fin 5 → CubicVert G.distinctVertices.length}
    {extNbr : CubicVert G.distinctVertices.length}
    {base : ℕ}
    (hinj : Function.Injective mk)
    (hbase : ∀ t : Fin 5, encodeVert (mk t) = base + t.1)
    (hk4 : ∀ e ∈ k4PlusEdges base, e ∈ (cubicGraph G).edges)
    {t : Fin 5} (ht0 : t ≠ 0) {y : CubicVert G.distinctVertices.length}
    (hy : y ∈ k4PlusNbrs mk extNbr t) :
    (encodeVert (mk t), encodeVert y) ∈ (cubicGraph G).edges ∨
      (encodeVert y, encodeVert (mk t)) ∈ (cubicGraph G).edges := by
  have hmem : y ∈ k4PlusNbrs mk (mk 0) t := by
    fin_cases t
    · exact absurd rfl ht0
    all_goals simpa [k4PlusNbrs] using hy
  obtain ⟨s, rfl⟩ : ∃ s : Fin 5, y = mk s := by
    fin_cases t
    · exact absurd rfl ht0
    all_goals
      simp only [k4PlusNbrs, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl <;> exact ⟨_, rfl⟩
  have hst : s ≠ t := by
    rintro rfl
    fin_cases s
    · exact absurd rfl ht0
    all_goals simp [k4PlusNbrs, hinj.eq_iff] at hmem
  exact mem_cubicEdges_of_mem_k4PlusNbrs hinj hbase hk4 hmem hst (fun h ↦ ht0 h.1)

private theorem mem_cubicNbrs_imp_adj (G : Cslib.Complexity.Graph)
    (hn : 2 ≤ G.distinctVertices.length) {x y : CubicVert G.distinctVertices.length}
    (hy : y ∈ cubicNbrs G hn x) :
    (cubicGraph G).toSimpleGraph.Adj (encodeVert x) (encodeVert y) := by
  rw [Graph.toSimpleGraph_adj]
  refine ⟨fun heq ↦ cubicNbrs_irrefl G hn x (encodeVert_injective hn heq ▸ hy), ?_⟩
  cases x with
  | vA i j =>
      dsimp only [cubicNbrs] at hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl
      · split_ifs with hj0
        · left
          simp only [cubicGraph, List.mem_append, cubicEndEdges, List.mem_flatMap, List.mem_range]
          left; right
          exact ⟨i.1, i.2, Or.inl (Or.inl (by simp [encodeVert, hj0]))⟩
        · right
          simp only [cubicGraph, List.mem_append, cubicPathEdges, List.mem_flatMap, List.mem_range]
          left; left
          refine ⟨i.1, i.2, j.1 - 1, by omega, Or.inl ?_⟩
          have hj1 : j.1 - 1 + 1 = j.1 := by omega
          simp [encodeVert, hj1]
      · split_ifs with hjn
        · left
          simp only [cubicGraph, List.mem_append, cubicEndEdges, List.mem_flatMap, List.mem_range]
          left; right
          exact ⟨i.1, i.2, Or.inl (Or.inl (by simp [encodeVert, hjn]))⟩
        · left
          simp only [cubicGraph, List.mem_append, cubicPathEdges, List.mem_flatMap, List.mem_range]
          left; left
          exact ⟨i.1, i.2, j.1, by omega, Or.inl (by simp [encodeVert])⟩
      · left
        simp only [cubicGraph, List.mem_append, cubicCrossEdges, List.mem_flatMap, List.mem_range]
        right
        refine ⟨i.1, i.2, j.1, j.2, Or.inl ?_⟩
        split_ifs with he <;> simp [encodeVert]
  | vP i j t =>
      by_cases ht0 : t = 0
      · subst ht0
        dsimp only [cubicNbrs, k4PlusNbrs] at hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl
        · split_ifs with he
          · left
            simp only [cubicGraph, List.mem_append, cubicCrossEdges, List.mem_flatMap,
              List.mem_range]
            right
            exact ⟨i.1, i.2, j.1, j.2, Or.inl (by simp [encodeVert, he])⟩
          · right
            simp only [cubicGraph, List.mem_append, cubicCrossEdges, List.mem_flatMap,
              List.mem_range]
            right
            exact ⟨i.1, i.2, j.1, j.2, Or.inl (by simp [encodeVert, he])⟩
        · left
          exact k4PlusEdges_sub_cubicEdges_P G i j _ (by simp [encodeVert, idP, k4PlusEdges])
        · left
          exact k4PlusEdges_sub_cubicEdges_P G i j _ (by simp [encodeVert, idP, k4PlusEdges])
      · exact mem_cubicEdges_k4Plus_nonzero (fun _ _ h ↦ by injection h)
          (fun a ↦ by simp [encodeVert, idP]) (k4PlusEdges_sub_cubicEdges_P G i j) ht0 hy
  | vE0 i t =>
      by_cases ht0 : t = 0
      · subst ht0
        dsimp only [cubicNbrs, k4PlusNbrs] at hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl
        · right
          simp only [cubicGraph, List.mem_append, cubicEndEdges, List.mem_flatMap, List.mem_range]
          left; right
          exact ⟨i.1, i.2, Or.inl (Or.inl (by simp [encodeVert]))⟩
        · left
          exact k4PlusEdges_sub_cubicEdges_E0 G i _ (by simp [encodeVert, idE0, k4PlusEdges])
        · left
          exact k4PlusEdges_sub_cubicEdges_E0 G i _ (by simp [encodeVert, idE0, k4PlusEdges])
      · exact mem_cubicEdges_k4Plus_nonzero (fun _ _ h ↦ by injection h)
          (fun a ↦ by simp [encodeVert, idE0]) (k4PlusEdges_sub_cubicEdges_E0 G i) ht0 hy
  | vE1 i t =>
      by_cases ht0 : t = 0
      · subst ht0
        dsimp only [cubicNbrs, k4PlusNbrs] at hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl
        · right
          simp only [cubicGraph, List.mem_append, cubicEndEdges, List.mem_flatMap, List.mem_range]
          left; right
          exact ⟨i.1, i.2, Or.inl (Or.inl (by simp [encodeVert]))⟩
        · left
          exact k4PlusEdges_sub_cubicEdges_E1 G i _ (by simp [encodeVert, idE1, k4PlusEdges])
        · left
          exact k4PlusEdges_sub_cubicEdges_E1 G i _ (by simp [encodeVert, idE1, k4PlusEdges])
      · exact mem_cubicEdges_k4Plus_nonzero (fun _ _ h ↦ by injection h)
          (fun a ↦ by simp [encodeVert, idE1]) (k4PlusEdges_sub_cubicEdges_E1 G i) ht0 hy
  | vB i j =>
      dsimp only [cubicNbrs] at hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl
      · right
        simp only [cubicGraph, List.mem_append, cubicPathEdges, List.mem_flatMap, List.mem_range]
        left; left
        exact ⟨i.1, i.2, j.1, j.2, Or.inl (by simp [encodeVert])⟩
      · left
        simp only [cubicGraph, List.mem_append, cubicPathEdges, List.mem_flatMap, List.mem_range]
        left; left
        exact ⟨i.1, i.2, j.1, j.2, Or.inl (by simp [encodeVert])⟩
      · left
        simp only [cubicGraph, List.mem_append, cubicPathEdges, List.mem_flatMap, List.mem_range]
        left; left
        exact ⟨i.1, i.2, j.1, j.2, Or.inl (by simp [encodeVert])⟩
  | vQ i j t =>
      by_cases ht0 : t = 0
      · subst ht0
        dsimp only [cubicNbrs, k4PlusNbrs] at hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl
        · right
          simp only [cubicGraph, List.mem_append, cubicPathEdges, List.mem_flatMap, List.mem_range]
          left; left
          exact ⟨i.1, i.2, j.1, j.2, Or.inl (by simp [encodeVert])⟩
        · left
          exact k4PlusEdges_sub_cubicEdges_Q G i j _ (by simp [encodeVert, idQ, k4PlusEdges])
        · left
          exact k4PlusEdges_sub_cubicEdges_Q G i j _ (by simp [encodeVert, idQ, k4PlusEdges])
      · exact mem_cubicEdges_k4Plus_nonzero (fun _ _ h ↦ by injection h)
          (fun a ↦ by simp [encodeVert, idQ]) (k4PlusEdges_sub_cubicEdges_Q G i j) ht0 hy

private theorem mem_k4PlusEdges_imp_mem_k4PlusNbrs {n : ℕ} (hn : 2 ≤ n)
    {mk : Fin 5 → CubicVert n} {base : ℕ}
    (hbase : ∀ t : Fin 5, encodeVert (mk t) = base + t.1)
    {x y : CubicVert n} (he : (encodeVert x, encodeVert y) ∈ k4PlusEdges base)
    {extNbr : CubicVert n} :
    ∃ t s : Fin 5, x = mk t ∧ y = mk s ∧ mk s ∈ k4PlusNbrs mk extNbr t := by
  have hmk : ∀ (t s : Fin 5), some s ∈ k4PlusNbrs Option.some none t →
      encodeVert x = base + t.1 → encodeVert y = base + s.1 →
      ∃ t' s' : Fin 5, x = mk t' ∧ y = mk s' ∧ mk s' ∈ k4PlusNbrs mk extNbr t' := by
    intro t s hts hx hy
    refine ⟨t, s, encodeVert_injective hn (hx.trans (hbase t).symm),
      encodeVert_injective hn (hy.trans (hbase s).symm), ?_⟩
    fin_cases t <;> fin_cases s <;> simp_all [k4PlusNbrs]
  simp only [k4PlusEdges, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at he
  rcases he with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩
  · exact hmk 0 1 (by simp [k4PlusNbrs]) (by simpa using hx) hy
  · exact hmk 0 2 (by simp [k4PlusNbrs]) (by simpa using hx) hy
  · exact hmk 1 3 (by simp [k4PlusNbrs]) hx hy
  · exact hmk 1 4 (by simp [k4PlusNbrs]) hx hy
  · exact hmk 2 3 (by simp [k4PlusNbrs]) hx hy
  · exact hmk 2 4 (by simp [k4PlusNbrs]) hx hy
  · exact hmk 3 4 (by simp [k4PlusNbrs]) hx hy

private theorem mem_cubicEdges_imp_mem_cubicNbrs (G : Cslib.Complexity.Graph)
    (hn : 2 ≤ G.distinctVertices.length) {x y : CubicVert G.distinctVertices.length}
    (he : (encodeVert x, encodeVert y) ∈ (cubicGraph G).edges) :
    y ∈ cubicNbrs G hn x := by
  simp only [cubicGraph, List.mem_append] at he
  rcases he with (he | he) | he
  · -- cubicPathEdges
    simp only [cubicPathEdges, List.mem_flatMap, List.mem_range, List.mem_append] at he
    obtain ⟨i, hi, j, hj, hmem⟩ := he
    rcases hmem with hmem | hk4
    · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩
      · have hx' : x = .vA ⟨i, hi⟩ ⟨j, by omega⟩ := encodeVert_injective hn hx
        have hy' : y = .vB ⟨i, hi⟩ ⟨j, hj⟩ := encodeVert_injective hn hy
        rw [hx', hy']
        have hjn : j ≠ G.distinctVertices.length - 1 := by omega
        simp [cubicNbrs, hjn]
      · have hx' : x = .vB ⟨i, hi⟩ ⟨j, hj⟩ := encodeVert_injective hn hx
        have hy' : y = .vA ⟨i, hi⟩ ⟨j + 1, by omega⟩ := encodeVert_injective hn hy
        rw [hx', hy']
        simp [cubicNbrs]
      · have hx' : x = .vB ⟨i, hi⟩ ⟨j, hj⟩ := encodeVert_injective hn hx
        have hy' : y = .vQ ⟨i, hi⟩ ⟨j, hj⟩ 0 := encodeVert_injective hn hy
        rw [hx', hy']
        simp [cubicNbrs]
    · obtain ⟨t, s, rfl, rfl, hns⟩ := mem_k4PlusEdges_imp_mem_k4PlusNbrs hn
        (mk := .vQ ⟨i, hi⟩ ⟨j, hj⟩) (fun a ↦ by simp [encodeVert, idQ]) hk4
        (extNbr := .vB ⟨i, hi⟩ ⟨j, hj⟩)
      exact hns
  · -- cubicEndEdges
    simp only [cubicEndEdges, List.mem_flatMap, List.mem_range, List.mem_append] at he
    obtain ⟨i, hi, hmem⟩ := he
    rcases hmem with (hmem | hk4) | hk4
    · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · have hx' : x = .vA ⟨i, hi⟩ ⟨0, by omega⟩ := encodeVert_injective hn hx
        have hy' : y = .vE0 ⟨i, hi⟩ 0 := encodeVert_injective hn hy
        rw [hx', hy']
        simp [cubicNbrs]
      · have hx' : x = .vA ⟨i, hi⟩ ⟨G.distinctVertices.length - 1, by omega⟩ :=
          encodeVert_injective hn hx
        have hy' : y = .vE1 ⟨i, hi⟩ 0 := encodeVert_injective hn hy
        rw [hx', hy']
        simp [cubicNbrs]
    · obtain ⟨t, s, rfl, rfl, hns⟩ := mem_k4PlusEdges_imp_mem_k4PlusNbrs hn
        (mk := .vE0 ⟨i, hi⟩) (fun a ↦ by simp [encodeVert, idE0]) hk4
        (extNbr := .vA ⟨i, hi⟩ ⟨0, by omega⟩)
      exact hns
    · obtain ⟨t, s, rfl, rfl, hns⟩ := mem_k4PlusEdges_imp_mem_k4PlusNbrs hn
        (mk := .vE1 ⟨i, hi⟩) (fun a ↦ by simp [encodeVert, idE1]) hk4
        (extNbr := .vA ⟨i, hi⟩ ⟨G.distinctVertices.length - 1, by omega⟩)
      exact hns
  · -- cubicCrossEdges
    simp only [cubicCrossEdges, List.mem_flatMap, List.mem_range, List.mem_append] at he
    obtain ⟨i, hi, j, hj, hmem⟩ := he
    rcases hmem with hmem | hk4
    · split_ifs at hmem with horig
      · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
        rcases hmem with ⟨hx, hy⟩ | ⟨hx, hy⟩
        · have hx' : x = .vA ⟨i, hi⟩ ⟨j, hj⟩ := encodeVert_injective hn hx
          have hy' : y = .vA ⟨j, hj⟩ ⟨i, hi⟩ := encodeVert_injective hn hy
          rw [hx', hy']
          simp [cubicNbrs, horig]
        · have hx' : x = .vP ⟨i, hi⟩ ⟨j, hj⟩ 0 := encodeVert_injective hn hx
          have hy' : y = .vP ⟨j, hj⟩ ⟨i, hi⟩ 0 := encodeVert_injective hn hy
          rw [hx', hy']
          simp [cubicNbrs, k4PlusNbrs, horig]
      · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
        have hx' : x = .vA ⟨i, hi⟩ ⟨j, hj⟩ := encodeVert_injective hn hmem.1
        have hy' : y = .vP ⟨i, hi⟩ ⟨j, hj⟩ 0 := encodeVert_injective hn hmem.2
        rw [hx', hy']
        simp [cubicNbrs, horig]
    · obtain ⟨t, s, rfl, rfl, hns⟩ := mem_k4PlusEdges_imp_mem_k4PlusNbrs hn
        (mk := .vP ⟨i, hi⟩ ⟨j, hj⟩) (fun a ↦ by simp [encodeVert, idP]) hk4
        (extNbr := if hasOrigEdge G G.distinctVertices i j then .vP ⟨j, hj⟩ ⟨i, hi⟩ 0
          else .vA ⟨i, hi⟩ ⟨j, hj⟩)
      exact hns

private theorem cubicGraph_adj_iff (G : Cslib.Complexity.Graph)
    (hn : 2 ≤ G.distinctVertices.length) (x y : CubicVert G.distinctVertices.length) :
    (cubicGraph G).toSimpleGraph.Adj (encodeVert x) (encodeVert y) ↔ y ∈ cubicNbrs G hn x := by
  constructor
  · intro hadj
    rw [Graph.toSimpleGraph_adj] at hadj
    rcases hadj.2 with hxy | hyx
    · exact mem_cubicEdges_imp_mem_cubicNbrs G hn hxy
    · exact cubicNbrs_symm G hn y x (mem_cubicEdges_imp_mem_cubicNbrs G hn hyx)
  · exact mem_cubicNbrs_imp_adj G hn

private theorem mem_cubicGraph_vertices_iff (G : Cslib.Complexity.Graph) (v : ℕ) :
    v ∈ (cubicGraph G).vertices ↔ v < cubicNumVerts G.distinctVertices.length := by
  simp [cubicGraph]

private noncomputable def cubicVertEquiv (G : Cslib.Complexity.Graph)
    (hn : 2 ≤ G.distinctVertices.length) :
    CubicVert G.distinctVertices.length ≃ {v // v ∈ (cubicGraph G).vertices} :=
  Equiv.ofBijective
    (fun x ↦ ⟨encodeVert x, (mem_cubicGraph_vertices_iff G _).mpr (encodeVert_lt hn x)⟩)
    ⟨fun x y h ↦ encodeVert_injective hn (congrArg Subtype.val h),
     fun ⟨v, hv⟩ ↦ by
       obtain ⟨x, hx⟩ := encodeVert_surjective hn ((mem_cubicGraph_vertices_iff G v).mp hv)
       exact ⟨x, Subtype.ext hx⟩⟩

/-- Every vertex of `(cubicGraph G).induced` has degree exactly 3 whenever `G` has at least 2
distinct vertices. -/
theorem cubicGraph_regular (G : Cslib.Complexity.Graph)
    (hn : 2 ≤ G.distinctVertices.length)
    (v : {w // w ∈ (cubicGraph G).vertices}) :
    (cubicGraph G).induced.degree v = 3 := by
  classical
  let e := cubicVertEquiv G hn
  obtain ⟨x, rfl⟩ : ∃ x, e x = v := ⟨e.symm v, e.apply_symm_apply v⟩
  have hnbr : (cubicGraph G).induced.neighborFinset (e x) =
      (cubicNbrs G hn x).map e.toEmbedding := by
    ext w
    obtain ⟨y, rfl⟩ : ∃ y, e y = w := ⟨e.symm w, e.apply_symm_apply w⟩
    simp only [SimpleGraph.mem_neighborFinset, Graph.induced_adj, Finset.mem_map,
      Equiv.toEmbedding_apply, e.apply_eq_iff_eq, exists_eq_right]
    exact cubicGraph_adj_iff G hn x y
  rw [SimpleGraph.degree, hnbr, Finset.card_map, card_cubicNbrs G hn x]

/-- The induced graph of `cubicGraph G` has `12n² + 4n` vertices. -/
theorem cubicGraph_card_vertices (G : Cslib.Complexity.Graph) :
    Fintype.card {v // v ∈ (cubicGraph G).vertices} =
      cubicNumVerts G.distinctVertices.length := by
  rw [Graph.card_vertexSubtype]
  change (List.range (cubicNumVerts G.distinctVertices.length)).toFinset.card = _
  rw [List.toFinset_card_of_nodup List.nodup_range, List.length_range]

/-! ### Exact Independent Set and Vertex Cover Equivalence -/

private theorem card_inter_k4Plus_le_two {G : Cslib.Complexity.Graph}
    (hn : 2 ≤ G.distinctVertices.length)
    {S : Finset (CubicVert G.distinctVertices.length)}
    (hS : ∀ x ∈ S, ∀ y ∈ S, y ∉ cubicNbrs G hn x)
    {mk : Fin 5 → CubicVert G.distinctVertices.length}
    (h01 : mk 1 ∈ cubicNbrs G hn (mk 0))
    (h23 : mk 3 ∈ cubicNbrs G hn (mk 2))
    (h24 : mk 4 ∈ cubicNbrs G hn (mk 2))
    (h34 : mk 4 ∈ cubicNbrs G hn (mk 3)) :
    (S.filter (· ∈ Finset.univ.image mk)).card ≤ 2 := by
  classical
  let A : Finset (CubicVert G.distinctVertices.length) := {mk 0, mk 1}
  let B : Finset (CubicVert G.distinctVertices.length) := {mk 2, mk 3, mk 4}
  have hsub : S.filter (· ∈ Finset.univ.image mk) ⊆ (S ∩ A) ∪ (S ∩ B) := by
    intro x hx
    rw [Finset.mem_filter] at hx
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hx.2
    rw [Finset.mem_union, Finset.mem_inter, Finset.mem_inter]
    fin_cases t
    · exact Or.inl ⟨hx.1, by simp [A]⟩
    · exact Or.inl ⟨hx.1, by simp [A]⟩
    · exact Or.inr ⟨hx.1, by simp [B]⟩
    · exact Or.inr ⟨hx.1, by simp [B]⟩
    · exact Or.inr ⟨hx.1, by simp [B]⟩
  have hA : (S ∩ A).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro x hx y hy
    rw [Finset.mem_inter] at hx hy
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx.2 with rfl | rfl <;> rcases hy.2 with rfl | rfl
    · rfl
    · exact absurd h01 (hS _ hx.1 _ hy.1)
    · exact absurd h01 (hS _ hy.1 _ hx.1)
    · rfl
  have hB : (S ∩ B).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro x hx y hy
    rw [Finset.mem_inter] at hx hy
    simp only [B, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx.2 with rfl | rfl | rfl <;> rcases hy.2 with rfl | rfl | rfl
    · rfl
    · exact absurd h23 (hS _ hx.1 _ hy.1)
    · exact absurd h24 (hS _ hx.1 _ hy.1)
    · exact absurd h23 (hS _ hy.1 _ hx.1)
    · rfl
    · exact absurd h34 (hS _ hx.1 _ hy.1)
    · exact absurd h24 (hS _ hy.1 _ hx.1)
    · exact absurd h34 (hS _ hy.1 _ hx.1)
    · rfl
  calc (S.filter (· ∈ Finset.univ.image mk)).card
      ≤ ((S ∩ A) ∪ (S ∩ B)).card := Finset.card_le_card hsub
    _ ≤ (S ∩ A).card + (S ∩ B).card := Finset.card_union_le _ _
    _ ≤ 1 + 1 := Nat.add_le_add hA hB
    _ = 2 := rfl

private def pathVerts (n : ℕ) (i : Fin n) : Finset (CubicVert n) :=
  (Finset.univ.image (CubicVert.vA i)) ∪ (Finset.univ.image (CubicVert.vB i))

private theorem card_inter_path_le_and_eq {G : Cslib.Complexity.Graph}
    (hn : 2 ≤ G.distinctVertices.length)
    {S : Finset (CubicVert G.distinctVertices.length)}
    (hS : ∀ x ∈ S, ∀ y ∈ S, y ∉ cubicNbrs G hn x)
    (i : Fin G.distinctVertices.length) :
    (S ∩ pathVerts G.distinctVertices.length i).card ≤ G.distinctVertices.length ∧
      ((S ∩ pathVerts G.distinctVertices.length i).card = G.distinctVertices.length →
        ∀ j : Fin G.distinctVertices.length, CubicVert.vA i j ∈ S) := by
  classical
  let P0 : Finset (CubicVert G.distinctVertices.length) := {.vA i ⟨0, by omega⟩}
  let pair (j : Fin (G.distinctVertices.length - 1)) :
      Finset (CubicVert G.distinctVertices.length) :=
    {.vB i j, .vA i ⟨j.1 + 1, by omega⟩}
  have hcover : S ∩ pathVerts G.distinctVertices.length i =
      (S ∩ P0) ∪
        Finset.univ.biUnion (fun j : Fin (G.distinctVertices.length - 1) ↦ S ∩ pair j) := by
    ext x
    simp only [Finset.mem_inter, pathVerts, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
      true_and, Finset.mem_biUnion, P0, pair, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hxS, ⟨j, rfl⟩ | ⟨j, rfl⟩⟩
      · by_cases hj0 : j.1 = 0
        · left; exact ⟨hxS, congrArg (CubicVert.vA i) (Fin.ext hj0)⟩
        · right
          refine ⟨⟨j.1 - 1, by omega⟩, hxS, Or.inr ?_⟩
          apply congrArg (CubicVert.vA i)
          apply Fin.ext
          dsimp only
          omega
      · right; exact ⟨j, hxS, Or.inl rfl⟩
    · rintro (⟨hxS, rfl⟩ | ⟨j, hxS, rfl | rfl⟩)
      · exact ⟨hxS, Or.inl ⟨⟨0, by omega⟩, rfl⟩⟩
      · exact ⟨hxS, Or.inr ⟨j, rfl⟩⟩
      · exact ⟨hxS, Or.inl ⟨⟨j.1 + 1, by omega⟩, rfl⟩⟩
  have hP0_le : (S ∩ P0).card ≤ 1 := by
    calc (S ∩ P0).card ≤ P0.card := Finset.card_le_card Finset.inter_subset_right
      _ = 1 := Finset.card_singleton _
  have hpair_le : ∀ j : Fin (G.distinctVertices.length - 1), (S ∩ pair j).card ≤ 1 := fun j ↦ by
    rw [Finset.card_le_one]
    intro x hx y hy
    rw [Finset.mem_inter] at hx hy
    simp only [pair, Finset.mem_insert, Finset.mem_singleton] at hx hy
    have hadj : CubicVert.vA i ⟨j.1 + 1, by omega⟩ ∈ cubicNbrs G hn (.vB i j) := by
      simp [cubicNbrs]
    rcases hx.2 with rfl | rfl <;> rcases hy.2 with rfl | rfl
    · rfl
    · exact absurd hadj (hS _ hx.1 _ hy.1)
    · exact absurd hadj (hS _ hy.1 _ hx.1)
    · rfl
  have hsum_le : ∑ j : Fin (G.distinctVertices.length - 1), (S ∩ pair j).card ≤
      G.distinctVertices.length - 1 := by
    calc ∑ j : Fin (G.distinctVertices.length - 1), (S ∩ pair j).card
        ≤ ∑ _j : Fin (G.distinctVertices.length - 1), 1 := Finset.sum_le_sum fun j _ ↦ hpair_le j
      _ = G.distinctVertices.length - 1 := by simp
  have hcard_bound : (S ∩ pathVerts G.distinctVertices.length i).card ≤
      (S ∩ P0).card + ∑ j : Fin (G.distinctVertices.length - 1), (S ∩ pair j).card := by
    rw [hcover]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _)
  refine ⟨by omega, fun heq ↦ ?_⟩
  have hP0_eq : (S ∩ P0).card = 1 := by omega
  have hsum_eq : ∑ j : Fin (G.distinctVertices.length - 1), (S ∩ pair j).card =
      G.distinctVertices.length - 1 := by omega
  have hpair_eq : ∀ j : Fin (G.distinctVertices.length - 1), (S ∩ pair j).card = 1 := by
    intro j
    by_contra hne
    have hlt : (S ∩ pair j).card < 1 := Nat.lt_of_le_of_ne (hpair_le j) hne
    have hlt_sum : ∑ k : Fin (G.distinctVertices.length - 1), (S ∩ pair k).card <
        ∑ _k : Fin (G.distinctVertices.length - 1), 1 :=
      Finset.sum_lt_sum (fun k _ ↦ hpair_le k) ⟨j, Finset.mem_univ j, hlt⟩
    simp at hlt_sum
    omega
  have h0_mem : CubicVert.vA i ⟨0, by omega⟩ ∈ S := by
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (S ∩ P0).card)
    rw [Finset.mem_inter, Finset.mem_singleton] at hx
    exact hx.2 ▸ hx.1
  have hind : ∀ k : ℕ, (hk : k < G.distinctVertices.length) → CubicVert.vA i ⟨k, hk⟩ ∈ S := by
    intro k
    induction k with
    | zero => intro _; exact h0_mem
    | succ k ih =>
        intro hk
        have hk' : k < G.distinctVertices.length - 1 := by omega
        have hprev : CubicVert.vA i ⟨k, by omega⟩ ∈ S := ih (by omega)
        have hpos : 0 < (S ∩ pair ⟨k, hk'⟩).card := by rw [hpair_eq ⟨k, hk'⟩]; omega
        obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
        rw [Finset.mem_inter] at hx
        simp only [pair, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx.2 with rfl | rfl
        · have hadj : CubicVert.vA i ⟨k, by omega⟩ ∈ cubicNbrs G hn (.vB i ⟨k, hk'⟩) := by
            simp [cubicNbrs]
          exact absurd hadj (hS _ hx.1 _ hprev)
        · exact hx.1
  intro j
  exact hind j.1 j.2

private theorem cubicGraph_indep_backward (G : Cslib.Complexity.Graph)
    (hn : 2 ≤ G.distinctVertices.length) {m : ℕ}
    (h : (⟨cubicGraph G, 5 * G.distinctVertices.length * G.distinctVertices.length +
        G.distinctVertices.length + m⟩ : IndependentSetInstance) ∈
        Cslib.Complexity.IndependentSet) :
    (⟨G, m⟩ : IndependentSetInstance) ∈ Cslib.Complexity.IndependentSet := by
  classical
  let e := cubicVertEquiv G hn
  have he_adj : ∀ x y : CubicVert G.distinctVertices.length,
      (cubicGraph G).induced.Adj (e x) (e y) ↔ y ∈ cubicNbrs G hn x :=
    fun x y ↦ cubicGraph_adj_iff G hn x y
  rcases h with ⟨T, hTindep, hTcard⟩
  let S : Finset (CubicVert G.distinctVertices.length) := T.map e.symm.toEmbedding
  have hScard : S.card =
      5 * G.distinctVertices.length * G.distinctVertices.length +
        G.distinctVertices.length + m := by
    rw [Finset.card_map, hTcard]
  have hS : ∀ x ∈ S, ∀ y ∈ S, y ∉ cubicNbrs G hn x := by
    intro x hx y hy hnbr
    have hxT : e x ∈ T := by
      obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hx; simpa using hu
    have hyT : e y ∈ T := by
      obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hy; simpa using hv
    have hne : e x ≠ e y := fun h ↦ cubicNbrs_irrefl G hn x (e.injective h ▸ hnbr)
    exact hTindep hxT hyT hne ((he_adj x y).mpr hnbr)
  let sPath (i : Fin G.distinctVertices.length) := S ∩ pathVerts G.distinctVertices.length i
  let sP (p : Fin G.distinctVertices.length × Fin G.distinctVertices.length) :=
    S.filter (· ∈ Finset.univ.image (CubicVert.vP p.1 p.2))
  let sE0 (i : Fin G.distinctVertices.length) :=
    S.filter (· ∈ Finset.univ.image (CubicVert.vE0 i))
  let sE1 (i : Fin G.distinctVertices.length) :=
    S.filter (· ∈ Finset.univ.image (CubicVert.vE1 i))
  let sQ (p : Fin G.distinctVertices.length × Fin (G.distinctVertices.length - 1)) :=
    S.filter (· ∈ Finset.univ.image (CubicVert.vQ p.1 p.2))
  have hScover : S ⊆
      (Finset.univ.biUnion sPath) ∪
      ((Finset.univ.biUnion sP) ∪
       ((Finset.univ.biUnion sE0) ∪
        ((Finset.univ.biUnion sE1) ∪ (Finset.univ.biUnion sQ)))) := by
    intro x hx
    cases x with
    | vA i j =>
        apply Finset.mem_union_left
        exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
          Finset.mem_inter.mpr ⟨hx, Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)⟩⟩
    | vB i j =>
        apply Finset.mem_union_left
        exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
          Finset.mem_inter.mpr ⟨hx, Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)⟩⟩
    | vP i j t =>
        apply Finset.mem_union_right; apply Finset.mem_union_left
        exact Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨hx, Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩⟩⟩
    | vE0 i t =>
        apply Finset.mem_union_right; apply Finset.mem_union_right; apply Finset.mem_union_left
        exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨hx, Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩⟩⟩
    | vE1 i t =>
        apply Finset.mem_union_right; apply Finset.mem_union_right; apply Finset.mem_union_right
        apply Finset.mem_union_left
        exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨hx, Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩⟩⟩
    | vQ i j t =>
        apply Finset.mem_union_right; apply Finset.mem_union_right; apply Finset.mem_union_right
        apply Finset.mem_union_right
        exact Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨hx, Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩⟩⟩
  have hP_le : ∀ p, (sP p).card ≤ 2 := fun p ↦ card_inter_k4Plus_le_two hn hS
    (by simp [cubicNbrs, k4PlusNbrs]) (by simp [cubicNbrs, k4PlusNbrs])
    (by simp [cubicNbrs, k4PlusNbrs]) (by simp [cubicNbrs, k4PlusNbrs])
  have hE0_le : ∀ i, (sE0 i).card ≤ 2 := fun i ↦ card_inter_k4Plus_le_two hn hS
    (by simp [cubicNbrs, k4PlusNbrs]) (by simp [cubicNbrs, k4PlusNbrs])
    (by simp [cubicNbrs, k4PlusNbrs]) (by simp [cubicNbrs, k4PlusNbrs])
  have hE1_le : ∀ i, (sE1 i).card ≤ 2 := fun i ↦ card_inter_k4Plus_le_two hn hS
    (by simp [cubicNbrs, k4PlusNbrs]) (by simp [cubicNbrs, k4PlusNbrs])
    (by simp [cubicNbrs, k4PlusNbrs]) (by simp [cubicNbrs, k4PlusNbrs])
  have hQ_le : ∀ p, (sQ p).card ≤ 2 := fun p ↦ card_inter_k4Plus_le_two hn hS
    (by simp [cubicNbrs, k4PlusNbrs]) (by simp [cubicNbrs, k4PlusNbrs])
    (by simp [cubicNbrs, k4PlusNbrs]) (by simp [cubicNbrs, k4PlusNbrs])
  let I : Finset (Fin G.distinctVertices.length) :=
    Finset.univ.filter fun i ↦ (sPath i).card = G.distinctVertices.length
  have hPath_sum : ∑ i, (sPath i).card ≤
      G.distinctVertices.length * (G.distinctVertices.length - 1) + I.card := by
    have hterm : ∀ i, (sPath i).card ≤ (G.distinctVertices.length - 1) +
        if i ∈ I then 1 else 0 := fun i ↦ by
      have hi : (sPath i).card ≤ G.distinctVertices.length :=
        (card_inter_path_le_and_eq hn hS i).1
      by_cases hmem : i ∈ I
      · simp only [hmem, ↓reduceIte]; omega
      · have hne : (sPath i).card ≠ G.distinctVertices.length := by
          simpa only [I, Finset.mem_filter, Finset.mem_univ, true_and] using hmem
        simp only [hmem, ↓reduceIte]; omega
    exact (Finset.sum_le_sum fun i _ ↦ hterm i).trans (by rw [Finset.sum_add_distrib]; simp)
  have hsumP : ∑ p, (sP p).card ≤ 2 * (G.distinctVertices.length * G.distinctVertices.length) :=
    (Finset.sum_le_sum fun p _ ↦ hP_le p).trans (by simp; ring_nf; omega)
  have hsumE0 : ∑ i, (sE0 i).card ≤ 2 * G.distinctVertices.length :=
    (Finset.sum_le_sum fun i _ ↦ hE0_le i).trans (by simp; omega)
  have hsumE1 : ∑ i, (sE1 i).card ≤ 2 * G.distinctVertices.length :=
    (Finset.sum_le_sum fun i _ ↦ hE1_le i).trans (by simp; omega)
  have hsumQ : ∑ p, (sQ p).card ≤
      2 * (G.distinctVertices.length * (G.distinctVertices.length - 1)) :=
    (Finset.sum_le_sum fun p _ ↦ hQ_le p).trans (by simp; ring_nf; omega)
  have hS_le : S.card ≤ (∑ i, (sPath i).card) + (∑ p, (sP p).card) +
      (∑ i, (sE0 i).card) + (∑ i, (sE1 i).card) + (∑ p, (sQ p).card) := by
    have h1 := Finset.card_le_card hScover
    have h2 := Finset.card_union_le (Finset.univ.biUnion sPath)
      ((Finset.univ.biUnion sP) ∪ ((Finset.univ.biUnion sE0) ∪
        ((Finset.univ.biUnion sE1) ∪ (Finset.univ.biUnion sQ))))
    have h3 := Finset.card_union_le (Finset.univ.biUnion sP)
      ((Finset.univ.biUnion sE0) ∪ ((Finset.univ.biUnion sE1) ∪ (Finset.univ.biUnion sQ)))
    have h4 := Finset.card_union_le (Finset.univ.biUnion sE0)
      ((Finset.univ.biUnion sE1) ∪ (Finset.univ.biUnion sQ))
    have h5 := Finset.card_union_le (Finset.univ.biUnion sE1) (Finset.univ.biUnion sQ)
    have hb1 := Finset.card_biUnion_le (s := Finset.univ) (t := sPath)
    have hb2 := Finset.card_biUnion_le (s := Finset.univ) (t := sP)
    have hb3 := Finset.card_biUnion_le (s := Finset.univ) (t := sE0)
    have hb4 := Finset.card_biUnion_le (s := Finset.univ) (t := sE1)
    have hb5 := Finset.card_biUnion_le (s := Finset.univ) (t := sQ)
    omega
  have hmul : G.distinctVertices.length * (G.distinctVertices.length - 1) +
      G.distinctVertices.length = G.distinctVertices.length * G.distinctVertices.length := by
    have : G.distinctVertices.length - 1 + 1 = G.distinctVertices.length := by omega
    nlinarith
  have hm_le_I : m ≤ I.card := by nlinarith
  obtain ⟨I', hI'sub, hI'card⟩ := Finset.exists_subset_card_eq hm_le_I
  refine ⟨I'.map G.vertexEquiv.toEmbedding, ?_, by rw [Finset.card_map, hI'card]⟩
  intro u hu v hv huv hadj
  obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hu
  obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hv
  have hij : i ≠ j := fun h ↦ huv (by simp [h])
  have hiI : (sPath i).card = G.distinctVertices.length := (Finset.mem_filter.mp (hI'sub hi)).2
  have hjI : (sPath j).card = G.distinctVertices.length := (Finset.mem_filter.mp (hI'sub hj)).2
  have hvAij : CubicVert.vA i j ∈ S := (card_inter_path_le_and_eq hn hS i).2 hiI j
  have hvAji : CubicVert.vA j i ∈ S := (card_inter_path_le_and_eq hn hS j).2 hjI i
  have horig : hasOrigEdge G G.distinctVertices i.1 j.1 = true := by
    simp only [hasOrigEdge, Bool.and_eq_true, decide_eq_true_eq, Graph.adjBool_eq_true_iff]
    refine ⟨fun h ↦ hij (Fin.ext h), ?_⟩
    rw [← Graph.vertexEquiv_apply G i, ← Graph.vertexEquiv_apply G j]
    exact hadj
  have hnbr : CubicVert.vA j i ∈ cubicNbrs G hn (.vA i j) := by
    simp [cubicNbrs, horig]
  exact hS _ hvAij _ hvAji hnbr

private def forwardTag {n : ℕ} : CubicVert n → Fin 10
  | .vA _ _ => 0
  | .vB _ _ => 1
  | .vP _ _ t => if t = 1 then 2 else 3
  | .vE0 _ t => if t = 1 then 4 else 5
  | .vE1 _ t => if t = 1 then 6 else 7
  | .vQ _ _ t => if t = 1 then 8 else 9

private noncomputable def forwardBlock {n : ℕ} (I : Finset (Fin n)) :
    Fin 10 → Finset (CubicVert n)
  | 0 => (I ×ˢ Finset.univ).image fun p ↦ .vA p.1 p.2
  | 1 => ((Finset.univ \ I) ×ˢ Finset.univ).image fun p ↦ .vB p.1 p.2
  | 2 => (Finset.univ ×ˢ Finset.univ).image fun p ↦ .vP p.1 p.2 1
  | 3 => (Finset.univ ×ˢ Finset.univ).image fun p ↦ .vP p.1 p.2 2
  | 4 => Finset.univ.image fun i ↦ .vE0 i 1
  | 5 => Finset.univ.image fun i ↦ .vE0 i 2
  | 6 => Finset.univ.image fun i ↦ .vE1 i 1
  | 7 => Finset.univ.image fun i ↦ .vE1 i 2
  | 8 => (Finset.univ ×ˢ Finset.univ).image fun p ↦ .vQ p.1 p.2 1
  | 9 => (Finset.univ ×ˢ Finset.univ).image fun p ↦ .vQ p.1 p.2 2

private noncomputable def forwardSet {n : ℕ} (I : Finset (Fin n)) : Finset (CubicVert n) :=
  Finset.univ.biUnion (forwardBlock I)

private theorem forwardBlock_tag {n : ℕ} (I : Finset (Fin n)) (k : Fin 10)
    {x : CubicVert n} (hx : x ∈ forwardBlock I k) : forwardTag x = k := by
  classical
  fin_cases k <;> simp only [forwardBlock, Finset.mem_image] at hx <;>
    obtain ⟨_, _, rfl⟩ := hx <;> simp [forwardTag]

private theorem card_forwardSet {n : ℕ} (hn : 2 ≤ n) (I : Finset (Fin n)) :
    (forwardSet I).card = 5 * n * n + n + I.card := by
  classical
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin 10)) (forwardBlock I) := by
    intro k _ k' _ hne
    change Disjoint (forwardBlock I k) (forwardBlock I k')
    rw [Finset.disjoint_left]
    intro x hxk hxk'
    exact hne ((forwardBlock_tag I k hxk).symm.trans (forwardBlock_tag I k' hxk'))
  have hsum : (forwardSet I).card = ∑ k : Fin 10, (forwardBlock I k).card :=
    Finset.card_biUnion hdisj
  have hsum10 : ∀ f : Fin 10 → ℕ,
      ∑ k : Fin 10, f k = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := fun f ↦ by
    simp only [Fin.sum_univ_succ]
    change f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 + (f 9 + 0))))))))) = _
    omega
  have hc0 : (forwardBlock I 0).card = I.card * n := by
    rw [forwardBlock, Finset.card_image_of_injective _ (fun _ _ h ↦ by
      injection h with h1 h2; exact Prod.ext h1 h2)]; simp
  have hc1 : (forwardBlock I 1).card = (n - I.card) * (n - 1) := by
    rw [forwardBlock, Finset.card_image_of_injective _ (fun _ _ h ↦ by
      injection h with h1 h2; exact Prod.ext h1 h2), Finset.card_product,
      Finset.card_sdiff_of_subset (Finset.subset_univ I)]; simp
  have hc2 : (forwardBlock I 2).card = n * n := by
    rw [forwardBlock, Finset.card_image_of_injective _ (fun _ _ h ↦ by
      injection h with h1 h2; exact Prod.ext h1 h2)]; simp
  have hc3 : (forwardBlock I 3).card = n * n := by
    rw [forwardBlock, Finset.card_image_of_injective _ (fun _ _ h ↦ by
      injection h with h1 h2; exact Prod.ext h1 h2)]; simp
  have hc4 : (forwardBlock I 4).card = n := by
    rw [forwardBlock, Finset.card_image_of_injective _ (fun _ _ h ↦ by injection h)]; simp
  have hc5 : (forwardBlock I 5).card = n := by
    rw [forwardBlock, Finset.card_image_of_injective _ (fun _ _ h ↦ by injection h)]; simp
  have hc6 : (forwardBlock I 6).card = n := by
    rw [forwardBlock, Finset.card_image_of_injective _ (fun _ _ h ↦ by injection h)]; simp
  have hc7 : (forwardBlock I 7).card = n := by
    rw [forwardBlock, Finset.card_image_of_injective _ (fun _ _ h ↦ by injection h)]; simp
  have hc8 : (forwardBlock I 8).card = n * (n - 1) := by
    rw [forwardBlock, Finset.card_image_of_injective _ (fun a b h ↦ by
      injection h with h1 h2; exact Prod.ext h1 h2)]; simp
  have hc9 : (forwardBlock I 9).card = n * (n - 1) := by
    rw [forwardBlock, Finset.card_image_of_injective _ (fun a b h ↦ by
      injection h with h1 h2; exact Prod.ext h1 h2)]; simp
  rw [hsum, hsum10 (fun k ↦ (forwardBlock I k).card),
    hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9]
  have hIle : I.card ≤ n := (Finset.card_le_univ I).trans_eq (Fintype.card_fin n)
  have hmul : n * (n - 1) + n = n * n := by
    have : n - 1 + 1 = n := by omega
    nlinarith
  have hsub : (n - I.card) * (n - 1) + I.card * (n - 1) = n * (n - 1) := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hIle]
  have hmn : I.card * (n - 1) + I.card = I.card * n := by
    have : n - 1 + 1 = n := by omega
    nlinarith
  linarith

private theorem cubicGraph_indep_forward (G : Cslib.Complexity.Graph)
    (hn : 2 ≤ G.distinctVertices.length) {m : ℕ}
    (h : (⟨G, m⟩ : IndependentSetInstance) ∈ Cslib.Complexity.IndependentSet) :
    (⟨cubicGraph G, 5 * G.distinctVertices.length * G.distinctVertices.length +
        G.distinctVertices.length + m⟩ : IndependentSetInstance) ∈
        Cslib.Complexity.IndependentSet := by
  classical
  let e := cubicVertEquiv G hn
  have he_adj : ∀ x y : CubicVert G.distinctVertices.length,
      (cubicGraph G).induced.Adj (e x) (e y) ↔ y ∈ cubicNbrs G hn x :=
    fun x y ↦ cubicGraph_adj_iff G hn x y
  rcases h with ⟨U, hUindep, hUcard⟩
  let I : Finset (Fin G.distinctVertices.length) := U.map G.vertexEquiv.symm.toEmbedding
  have hIcard : I.card = m := by rw [Finset.card_map, hUcard]
  have hIindep : ∀ i ∈ I, ∀ j ∈ I, hasOrigEdge G G.distinctVertices i.1 j.1 = false := by
    intro i hi j hj
    rw [Bool.eq_false_iff]
    intro horig
    simp only [hasOrigEdge, Bool.and_eq_true, decide_eq_true_eq, Graph.adjBool_eq_true_iff] at horig
    have hiU : G.vertexEquiv i ∈ U := by
      obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hi; simpa using hu
    have hjU : G.vertexEquiv j ∈ U := by
      obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hj; simpa using hv
    have hne : G.vertexEquiv i ≠ G.vertexEquiv j := fun h ↦
      horig.1 (congrArg Fin.val (G.vertexEquiv.injective h))
    have hadj : G.induced.Adj (G.vertexEquiv i) (G.vertexEquiv j) := by
      rw [Graph.induced_adj, Graph.vertexEquiv_apply G i, Graph.vertexEquiv_apply G j]
      exact horig.2
    exact hUindep hiU hjU hne hadj
  let S : Finset (CubicVert G.distinctVertices.length) := forwardSet I
  have hmemS_cases : ∀ x ∈ S,
      (∃ i ∈ I, ∃ j, x = .vA i j) ∨ (∃ i ∉ I, ∃ j, x = .vB i j) ∨
      (∃ i j, x = .vP i j 1 ∨ x = .vP i j 2) ∨ (∃ i, x = .vE0 i 1 ∨ x = .vE0 i 2) ∨
      (∃ i, x = .vE1 i 1 ∨ x = .vE1 i 2) ∨ (∃ i j, x = .vQ i j 1 ∨ x = .vQ i j 2) := by
    intro x hx
    obtain ⟨k, _, hxk⟩ := Finset.mem_biUnion.mp hx
    fin_cases k <;>
      simp only [forwardBlock, Finset.mem_image, Finset.mem_product, Finset.mem_univ,
        Finset.mem_sdiff, true_and, and_true, Prod.exists] at hxk
    · obtain ⟨i, j, hi, rfl⟩ := hxk; exact Or.inl ⟨i, hi, j, rfl⟩
    · obtain ⟨i, j, hi, rfl⟩ := hxk; exact Or.inr (Or.inl ⟨i, hi, j, rfl⟩)
    · obtain ⟨i, j, rfl⟩ := hxk; exact Or.inr (Or.inr (Or.inl ⟨i, j, Or.inl rfl⟩))
    · obtain ⟨i, j, rfl⟩ := hxk; exact Or.inr (Or.inr (Or.inl ⟨i, j, Or.inr rfl⟩))
    · obtain ⟨i, rfl⟩ := hxk; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i, Or.inl rfl⟩)))
    · obtain ⟨i, rfl⟩ := hxk; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i, Or.inr rfl⟩)))
    · obtain ⟨i, rfl⟩ := hxk; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, Or.inl rfl⟩))))
    · obtain ⟨i, rfl⟩ := hxk; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, Or.inr rfl⟩))))
    · obtain ⟨i, j, rfl⟩ := hxk; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, j, Or.inl rfl⟩))))
    · obtain ⟨i, j, rfl⟩ := hxk; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, j, Or.inr rfl⟩))))
  have hmem_vA : ∀ i j, CubicVert.vA i j ∈ S → i ∈ I := fun i j h ↦ by
    obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp h
    have hk0 : k = 0 := (forwardBlock_tag I k hk).symm
    subst hk0
    simp only [forwardBlock, Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true,
      Prod.exists] at hk
    obtain ⟨i', _, hi', heq⟩ := hk
    injection heq with h1 _; exact h1 ▸ hi'
  have hmem_vB : ∀ i j, CubicVert.vB i j ∈ S → i ∉ I := fun i j h ↦ by
    obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp h
    have hk1 : k = 1 := (forwardBlock_tag I k hk).symm
    subst hk1
    simp only [forwardBlock, Finset.mem_image, Finset.mem_product, Finset.mem_univ,
      Finset.mem_sdiff, true_and, and_true, Prod.exists] at hk
    obtain ⟨i', _, hi', heq⟩ := hk
    injection heq with h1 _; exact h1 ▸ hi'
  have hnot_k4 : ∀ x ∈ S,
      (∀ i j, x ≠ .vP i j 0 ∧ x ≠ .vP i j 3 ∧ x ≠ .vP i j 4) ∧
      (∀ i, x ≠ .vE0 i 0 ∧ x ≠ .vE0 i 3 ∧ x ≠ .vE0 i 4) ∧
      (∀ i, x ≠ .vE1 i 0 ∧ x ≠ .vE1 i 3 ∧ x ≠ .vE1 i 4) ∧
      (∀ i j, x ≠ .vQ i j 0 ∧ x ≠ .vQ i j 3 ∧ x ≠ .vQ i j 4) := by
    intro x hx
    rcases hmemS_cases x hx with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, rfl | rfl⟩ |
        ⟨_, rfl | rfl⟩ | ⟨_, rfl | rfl⟩ | ⟨_, _, rfl | rfl⟩ <;> simp
  have hSindep : ∀ x ∈ S, ∀ y ∈ S, y ∉ cubicNbrs G hn x := by
    intro x hx y hy hnbr
    rcases hmemS_cases x hx with ⟨i, hi, j, rfl⟩ | ⟨i, hi, j, rfl⟩ | ⟨i, j, rfl | rfl⟩ |
        ⟨i, rfl | rfl⟩ | ⟨i, rfl | rfl⟩ | ⟨i, j, rfl | rfl⟩
    · dsimp only [cubicNbrs] at hnbr
      simp only [Finset.mem_insert, Finset.mem_singleton] at hnbr
      rcases hnbr with rfl | rfl | rfl
      · split_ifs at hy
        · exact (hnot_k4 _ hy).2.1 i |>.1 rfl
        · exact hmem_vB i _ hy hi
      · split_ifs at hy
        · exact (hnot_k4 _ hy).2.2.1 i |>.1 rfl
        · exact hmem_vB i _ hy hi
      · split_ifs at hy with horig
        · have hjI := hmem_vA j i hy
          have := hIindep i hi j hjI
          rw [this] at horig; simp at horig
        · exact (hnot_k4 _ hy).1 i j |>.1 rfl
    · dsimp only [cubicNbrs] at hnbr
      simp only [Finset.mem_insert, Finset.mem_singleton] at hnbr
      rcases hnbr with rfl | rfl | rfl
      · exact hi (hmem_vA i _ hy)
      · exact hi (hmem_vA i _ hy)
      · exact (hnot_k4 _ hy).2.2.2 i j |>.1 rfl
    · simp only [cubicNbrs, k4PlusNbrs, Finset.mem_insert, Finset.mem_singleton] at hnbr
      rcases hnbr with rfl | rfl | rfl <;> have := (hnot_k4 _ hy).1 i j <;> simp at this
    · simp only [cubicNbrs, k4PlusNbrs, Finset.mem_insert, Finset.mem_singleton] at hnbr
      rcases hnbr with rfl | rfl | rfl <;> have := (hnot_k4 _ hy).1 i j <;> simp at this
    · simp only [cubicNbrs, k4PlusNbrs, Finset.mem_insert, Finset.mem_singleton] at hnbr
      rcases hnbr with rfl | rfl | rfl <;> have := (hnot_k4 _ hy).2.1 i <;> simp at this
    · simp only [cubicNbrs, k4PlusNbrs, Finset.mem_insert, Finset.mem_singleton] at hnbr
      rcases hnbr with rfl | rfl | rfl <;> have := (hnot_k4 _ hy).2.1 i <;> simp at this
    · simp only [cubicNbrs, k4PlusNbrs, Finset.mem_insert, Finset.mem_singleton] at hnbr
      rcases hnbr with rfl | rfl | rfl <;> have := (hnot_k4 _ hy).2.2.1 i <;> simp at this
    · simp only [cubicNbrs, k4PlusNbrs, Finset.mem_insert, Finset.mem_singleton] at hnbr
      rcases hnbr with rfl | rfl | rfl <;> have := (hnot_k4 _ hy).2.2.1 i <;> simp at this
    · simp only [cubicNbrs, k4PlusNbrs, Finset.mem_insert, Finset.mem_singleton] at hnbr
      rcases hnbr with rfl | rfl | rfl <;> have := (hnot_k4 _ hy).2.2.2 i j <;> simp at this
    · simp only [cubicNbrs, k4PlusNbrs, Finset.mem_insert, Finset.mem_singleton] at hnbr
      rcases hnbr with rfl | rfl | rfl <;> have := (hnot_k4 _ hy).2.2.2 i j <;> simp at this
  have hScard : S.card =
      5 * G.distinctVertices.length * G.distinctVertices.length +
        G.distinctVertices.length + m := by
    rw [← hIcard]
    exact card_forwardSet hn I
  refine ⟨S.map e.toEmbedding, ?_, by rw [Finset.card_map, hScard]⟩
  intro u hu v hv _ hadj
  obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hu
  obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hv
  exact hSindep x hx y hy ((he_adj x y).mp hadj)

/-- `cubicGraph G` has a vertex cover of size `7n² + 3n - m` if and only if `G` has an
independent set of size `m` (`n = G.distinctVertices.length`, `2 ≤ n`, `m ≤ n`). -/
theorem cubicGraph_vc_iff (G : Cslib.Complexity.Graph)
    (hn : 2 ≤ G.distinctVertices.length) {m : ℕ} (hm : m ≤ G.distinctVertices.length) :
    let n := G.distinctVertices.length
    (⟨cubicGraph G, 7 * n * n + 3 * n - m⟩ : VertexCoverInstance) ∈
        Cslib.Complexity.VertexCover ↔
      (⟨G, m⟩ : IndependentSetInstance) ∈ Cslib.Complexity.IndependentSet := by
  let n := G.distinctVertices.length
  let N := cubicNumVerts n
  have hcard : (cubicGraph G).vertices.toFinset.card = N := by
    rw [← Graph.card_vertexSubtype, cubicGraph_card_vertices]
  have hle : 5 * n * n + n + m ≤ N := by
    dsimp only [N, cubicNumVerts]; nlinarith
  have hsub : N - (5 * n * n + n + m) = 7 * n * n + 3 * n - m := by
    dsimp only [N, cubicNumVerts]
    have hle7 : m ≤ 7 * n * n + 3 * n := by nlinarith
    have hadd : (7 * n * n + 3 * n - m) + (5 * n * n + n + m) = 12 * n * n + 4 * n := by
      have h1 : (7 * n * n + 3 * n - m) + m = 7 * n * n + 3 * n := Nat.sub_add_cancel hle7
      linarith
    exact Nat.sub_eq_of_eq_add hadd.symm
  have hvc := Cslib.Complexity.IndependentSet.toVertexCover_mem_iff
    ⟨cubicGraph G, 5 * n * n + n + m⟩
  simp only [Cslib.Complexity.IndependentSet.toVertexCover, hcard, hle, ↓reduceIte, hsub] at hvc
  exact hvc.trans ⟨cubicGraph_indep_backward G hn, cubicGraph_indep_forward G hn⟩

end Papers.arxiv_2101_06192

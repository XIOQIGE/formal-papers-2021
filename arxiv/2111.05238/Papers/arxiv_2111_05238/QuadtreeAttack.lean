module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deepak Kumaraswamy, Srinivas Vivek,
   "Cryptanalysis of the Privacy-Preserving Ride-Hailing Service TRACE", arXiv:2111.05238,
   https://arxiv.org/abs/2111.05238, DOI: https://doi.org/10.1007/978-3-030-92518-5. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Crypto.Protocols.PerfectSecrecy.Basic
public import Cslib.Probability.StatisticalDistance
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2111_05238.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.Determinant.FinFour

/-!
# Attack 1: RCs and RVs Recover the Secret Quadtree

Formalization of Section 3.1 of Kumaraswamy and Vivek (`arXiv:2111.05238`,
`main.tex:354–534`), refuting Claim 1 (`claim:rs-spatial`, `main.tex:132–135`).

## Main definitions

* `Papers.arxiv_2111_05238.QuadCoord`, `PairRow`: index types for the 8 unknown
  coordinates of a quadrant and the 28 linear equations (Eqs. (9)–(15)) for a pair.
* `Papers.arxiv_2111_05238.pairBlockLeft`, `pairBlockRight`, `pairMatrix`,
  `pairRhs`: the `28 × 16` pairwise linear system `P X = Q` (Eq. (16),
  `eq:px=q:pair`).
* `Papers.arxiv_2111_05238.threeNodeMatrix`, `threeNodeRhs`: the `84 × 24`
  3-node pairwise linear system (`main.tex:428`).
* `Papers.arxiv_2111_05238.fourNodeMatrix`, `fourNodeRhs`: the `168 × 32`
  4-node block linear system `P X = Q` (Eq. (17), `eq:px=q`).
* `Papers.arxiv_2111_05238.recoverFourNodes`, `recoverQuadtree`: Algorithm 1
  (`algo:rv-quadtree`, `main.tex:502–529`) recovering quadtree coordinates in
  batches of 4 nodes, plus `recoverSecretScalar` and `recoverMasks`.
* `Papers.arxiv_2111_05238.traceQuadtreeScheme`: Step 1 quadtree masking with
  shared `a_{jh}` modeled as a `Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme`.

## Main results

* `Papers.arxiv_2111_05238.en_sub_one`–`en_sub_six`: elimination of shared
  masks `a_{jh}` (Eqs. (3)–(8), `eq:en1`–`eq:en6`).
* `Papers.arxiv_2111_05238.lin_eq_one`–`lin_eq_seven`: the 7 linear modular
  equations eliminating `s, α` (Eqs. (9)–(15), `eq:lin-xy-1`–`eq:lin-xy-7`).
* `Papers.arxiv_2111_05238.pairSystem_holds`,
  `pairMatrix_rank_le_thirteen`, `pairSystem_not_unique`: exact proof that the
  `28 × 16` 2-node matrix ALWAYS has rank `≤ 13 < 16` (`main.tex:426`).
* `Papers.arxiv_2111_05238.threeNodeMatrix_rank_eq_23_of_children`: exact proof
  that for any 3 of 4 sibling subquadrants, the `84 × 24` matrix has rank `23 < 24`
  (`main.tex:428`).
* `Papers.arxiv_2111_05238.fourNodeSystem_holds`,
  `fourNodeMatrix_rank_eq_32_of_gridLayout`,
  `fourNodeMatrix_rank_eq_32_of_quadtreeChildren`,
  `fourNodeMatrix_rank_eq_32_nonRectangular_witness`: exact full rank `32` and
  unique recovery for all 4-child quadtree subdivisions as well as non-rectangular
  quadrilaterals (`main.tex:458–500`).
* `Papers.arxiv_2111_05238.recoverQuadtree_exact`,
  `claim1_refutation_dist_eq_one`, `claim1_refutation_not_perfectlySecret`: full
  recovery by Algorithm 1 and refutation of Claim 1 (`claim:rs-spatial`).
-/

public section

namespace Papers.arxiv_2111_05238

open Cslib.Crypto.Protocols.PerfectSecrecy
open Cslib.Probability.PMF
open scoped Matrix

/-! ### Mask Elimination: Eqs. (3)–(8) (`eq:en1`–`eq:en6`, `main.tex:364–371`) -/

/-- Eq. (3) (`eq:en1`): `EN_{1j1} - EN_{2j1} = s α (x_{N1j} - x_{N2j})` in `ZMod p`. -/
theorem en_sub_one {p : ℕ} (α s : ZMod p) (Q₁ Q₂ : Quadrant (ZMod p))
    (a : Fin 4 → Fin 6 → ZMod p) (j : Fin 4) :
    (maskQuadrant p α s Q₁ a j).e1 - (maskQuadrant p α s Q₂ a j).e1 =
      s * α * ((Q₁.vertex j).x - (Q₂.vertex j).x) := by
  simp only [maskQuadrant_e1]
  ring

/-- Eq. (4) (`eq:en2`): `EN_{1j2} - EN_{2j2} = s α (y_{N1j} - y_{N2j})` in `ZMod p`. -/
theorem en_sub_two {p : ℕ} (α s : ZMod p) (Q₁ Q₂ : Quadrant (ZMod p))
    (a : Fin 4 → Fin 6 → ZMod p) (j : Fin 4) :
    (maskQuadrant p α s Q₁ a j).e2 - (maskQuadrant p α s Q₂ a j).e2 =
      s * α * ((Q₁.vertex j).y - (Q₂.vertex j).y) := by
  simp only [maskQuadrant_e2]
  ring

/-- Eq. (5) (`eq:en3`): `EN_{1j3} - EN_{2j3} = s α (x_{N1j'} - x_{N2j'})` in `ZMod p`. -/
theorem en_sub_three {p : ℕ} (α s : ZMod p) (Q₁ Q₂ : Quadrant (ZMod p))
    (a : Fin 4 → Fin 6 → ZMod p) (j : Fin 4) :
    (maskQuadrant p α s Q₁ a j).e3 - (maskQuadrant p α s Q₂ a j).e3 =
      s * α * ((Q₁.vertex (j + 1)).x - (Q₂.vertex (j + 1)).x) := by
  simp only [maskQuadrant_e3]
  ring

/-- Eq. (6) (`eq:en4`): `EN_{1j4} - EN_{2j4} = s α (y_{N1j'} - y_{N2j'})` in `ZMod p`. -/
theorem en_sub_four {p : ℕ} (α s : ZMod p) (Q₁ Q₂ : Quadrant (ZMod p))
    (a : Fin 4 → Fin 6 → ZMod p) (j : Fin 4) :
    (maskQuadrant p α s Q₁ a j).e4 - (maskQuadrant p α s Q₂ a j).e4 =
      s * α * ((Q₁.vertex (j + 1)).y - (Q₂.vertex (j + 1)).y) := by
  simp only [maskQuadrant_e4]
  ring

/-- Eq. (7) (`eq:en5`):
`EN_{1j5} - EN_{2j5} = s α (x_{N1j} y_{N1j'} - x_{N2j} y_{N2j'})` in `ZMod p`. -/
theorem en_sub_five {p : ℕ} (α s : ZMod p) (Q₁ Q₂ : Quadrant (ZMod p))
    (a : Fin 4 → Fin 6 → ZMod p) (j : Fin 4) :
    (maskQuadrant p α s Q₁ a j).e5 - (maskQuadrant p α s Q₂ a j).e5 =
      s * α * ((Q₁.vertex j).x * (Q₁.vertex (j + 1)).y -
        (Q₂.vertex j).x * (Q₂.vertex (j + 1)).y) := by
  simp only [maskQuadrant_e5]
  ring

/-- Eq. (8) (`eq:en6`):
`EN_{1j6} - EN_{2j6} = s α (x_{N1j'} y_{N1j} - x_{N2j'} y_{N2j})` in `ZMod p`. -/
theorem en_sub_six {p : ℕ} (α s : ZMod p) (Q₁ Q₂ : Quadrant (ZMod p))
    (a : Fin 4 → Fin 6 → ZMod p) (j : Fin 4) :
    (maskQuadrant p α s Q₁ a j).e6 - (maskQuadrant p α s Q₂ a j).e6 =
      s * α * ((Q₁.vertex (j + 1)).x * (Q₁.vertex j).y -
        (Q₂.vertex (j + 1)).x * (Q₂.vertex j).y) := by
  simp only [maskQuadrant_e6]
  ring

/-! ### Linear Modular Equations: Eqs. (9)–(15) (`eq:lin-xy-1`–`eq:lin-xy-7`) -/

/-- Eq. (9) (`eq:lin-xy-1`, `main.tex:375–380`). -/
theorem lin_eq_one {p : ℕ} (α s : ZMod p) (Q₁ Q₂ : Quadrant (ZMod p))
    (a : Fin 4 → Fin 6 → ZMod p) (j : Fin 4) :
    let e₁ := maskQuadrant p α s Q₁ a j
    let e₂ := maskQuadrant p α s Q₂ a j
    (e₁.e1 - e₂.e1) * (Q₁.vertex (j + 1)).y + (e₁.e4 - e₂.e4) * (Q₂.vertex j).x =
      e₁.e5 - e₂.e5 := by
  dsimp only
  rw [en_sub_one, en_sub_four, en_sub_five]
  ring

/-- Eq. (10) (`eq:lin-xy-2`, `main.tex:383–388`). -/
theorem lin_eq_two {p : ℕ} (α s : ZMod p) (Q₁ Q₂ : Quadrant (ZMod p))
    (a : Fin 4 → Fin 6 → ZMod p) (j : Fin 4) :
    let e₁ := maskQuadrant p α s Q₁ a j
    let e₂ := maskQuadrant p α s Q₂ a j
    (e₁.e1 - e₂.e1) * (Q₂.vertex (j + 1)).y + (e₁.e4 - e₂.e4) * (Q₁.vertex j).x =
      e₁.e5 - e₂.e5 := by
  dsimp only
  rw [en_sub_one, en_sub_four, en_sub_five]
  ring

/-- Eq. (11) (`eq:lin-xy-3`, `main.tex:391–396`). -/
theorem lin_eq_three {p : ℕ} (α s : ZMod p) (Q₁ Q₂ : Quadrant (ZMod p))
    (a : Fin 4 → Fin 6 → ZMod p) (j : Fin 4) :
    let e₁ := maskQuadrant p α s Q₁ a j
    let e₂ := maskQuadrant p α s Q₂ a j
    (e₁.e2 - e₂.e2) * (Q₁.vertex (j + 1)).x + (e₁.e3 - e₂.e3) * (Q₂.vertex j).y =
      e₁.e6 - e₂.e6 := by
  dsimp only
  rw [en_sub_two, en_sub_three, en_sub_six]
  ring

/-- Eq. (12) (`eq:lin-xy-4`, `main.tex:399–404`). -/
theorem lin_eq_four {p : ℕ} (α s : ZMod p) (Q₁ Q₂ : Quadrant (ZMod p))
    (a : Fin 4 → Fin 6 → ZMod p) (j : Fin 4) :
    let e₁ := maskQuadrant p α s Q₁ a j
    let e₂ := maskQuadrant p α s Q₂ a j
    (e₁.e2 - e₂.e2) * (Q₂.vertex (j + 1)).x + (e₁.e3 - e₂.e3) * (Q₁.vertex j).y =
      e₁.e6 - e₂.e6 := by
  dsimp only
  rw [en_sub_two, en_sub_three, en_sub_six]
  ring

/-- Eq. (13) (`eq:lin-xy-5`, `main.tex:408–412`). -/
theorem lin_eq_five {p : ℕ} (α s : ZMod p) (Q₁ Q₂ : Quadrant (ZMod p))
    (a : Fin 4 → Fin 6 → ZMod p) (j : Fin 4) :
    let e₁ := maskQuadrant p α s Q₁ a j
    let e₂ := maskQuadrant p α s Q₂ a j
    (e₁.e2 - e₂.e2) * ((Q₁.vertex j).x - (Q₂.vertex j).x) -
      (e₁.e1 - e₂.e1) * ((Q₁.vertex j).y - (Q₂.vertex j).y) = 0 := by
  dsimp only
  rw [en_sub_one, en_sub_two]
  ring

/-- Eq. (14) (`eq:lin-xy-6`, `main.tex:416–417`). -/
theorem lin_eq_six {p : ℕ} (α s : ZMod p) (Q₁ Q₂ : Quadrant (ZMod p))
    (a : Fin 4 → Fin 6 → ZMod p) (j : Fin 4) :
    let e₁ := maskQuadrant p α s Q₁ a j
    let e₂ := maskQuadrant p α s Q₂ a j
    (e₁.e3 - e₂.e3) * ((Q₁.vertex j).y - (Q₂.vertex j).y) -
      (e₁.e2 - e₂.e2) * ((Q₁.vertex (j + 1)).x - (Q₂.vertex (j + 1)).x) = 0 := by
  dsimp only
  rw [en_sub_two, en_sub_three]
  ring

/-- Eq. (15) (`eq:lin-xy-7`, `main.tex:418–419`). -/
theorem lin_eq_seven {p : ℕ} (α s : ZMod p) (Q₁ Q₂ : Quadrant (ZMod p))
    (a : Fin 4 → Fin 6 → ZMod p) (j : Fin 4) :
    let e₁ := maskQuadrant p α s Q₁ a j
    let e₂ := maskQuadrant p α s Q₂ a j
    (e₁.e4 - e₂.e4) * ((Q₁.vertex (j + 1)).x - (Q₂.vertex (j + 1)).x) -
      (e₁.e3 - e₂.e3) * ((Q₁.vertex (j + 1)).y - (Q₂.vertex (j + 1)).y) = 0 := by
  dsimp only
  rw [en_sub_three, en_sub_four]
  ring

/-! ### Pairwise, 3-Node, and 4-Node Linear Systems (`eq:px=q:pair`, `eq:px=q`) -/

/-- Index type for the 8 unknown coordinates of a quadrant: `(j, false)` for
`x_{Nij}` and `(j, true)` for `y_{Nij}`. -/
abbrev QuadCoord := Fin 4 × Bool

/-- Index type for the 28 linear equations `(j, eqIdx)` (`j ∈ Fin 4`,
`eqIdx ∈ Fin 7`) associated with an ordered pair of quadrants. -/
abbrev PairRow := Fin 4 × Fin 7

/-- Pack a quadrant's 8 coordinates into a vector `QuadCoord → R`. -/
@[expose] def quadToVec {R : Type*} (Q : Quadrant R) : QuadCoord → R
  | (j, false) => (Q.vertex j).x
  | (j, true) => (Q.vertex j).y

/-- Unpack a coordinate vector `QuadCoord → R` back into a `Quadrant R`. -/
@[expose] def vecToQuad {R : Type*} (v : QuadCoord → R) : Quadrant R where
  vertex j := ⟨v (j, false), v (j, true)⟩

@[simp] theorem vecToQuad_quadToVec {R : Type*} (Q : Quadrant R) :
    vecToQuad (quadToVec Q) = Q := by
  ext j <;> rfl

@[simp] theorem quadToVec_vecToQuad {R : Type*} (v : QuadCoord → R) :
    quadToVec (vecToQuad v) = v := by
  funext ⟨j, b⟩
  cases b <;> rfl

/-- Pack `k` quadrants into a single vector `Fin k × QuadCoord → R`. -/
@[expose] def multiQuadToVec {k : ℕ} {R : Type*} (Qs : Quadtree k R) :
    Fin k × QuadCoord → R
  | (i, c) => quadToVec (Qs i) c

/-- Unpack a vector `Fin k × QuadCoord → R` into `k` quadrants. -/
@[expose] def vecToMultiQuad {k : ℕ} {R : Type*} (v : Fin k × QuadCoord → R) :
    Quadtree k R :=
  fun i ↦ vecToQuad (fun c ↦ v (i, c))

@[simp] theorem vecToMultiQuad_multiQuadToVec {k : ℕ} {R : Type*} (Qs : Quadtree k R) :
    vecToMultiQuad (multiQuadToVec Qs) = Qs := by
  funext i; exact vecToQuad_quadToVec (Qs i)

@[simp] theorem multiQuadToVec_vecToMultiQuad {k : ℕ} {R : Type*}
    (v : Fin k × QuadCoord → R) :
    multiQuadToVec (vecToMultiQuad v) = v := by
  funext ⟨i, j, b⟩
  cases b <;> rfl

/-- The `28 × 8` left block `P_{N₁ N₂}` acting on `X_{N₁}` in Eq. (16)
(`eq:px=q:pair`, `main.tex:432–457`). -/
@[expose] def pairBlockLeft {p : ℕ} (EN₁ EN₂ : Fin 4 → MaskedVertex p) :
    Matrix PairRow QuadCoord (ZMod p) :=
  fun (j, eq) c ↦
    let d1 := (EN₁ j).e1 - (EN₂ j).e1
    let d2 := (EN₁ j).e2 - (EN₂ j).e2
    let d3 := (EN₁ j).e3 - (EN₂ j).e3
    let d4 := (EN₁ j).e4 - (EN₂ j).e4
    match eq with
    | 0 => if c = (j + 1, true) then d1 else 0
    | 1 => if c = (j, false) then d4 else 0
    | 2 => if c = (j + 1, false) then d2 else 0
    | 3 => if c = (j, true) then d3 else 0
    | 4 => (if c = (j, false) then d2 else 0) - (if c = (j, true) then d1 else 0)
    | 5 => (if c = (j, true) then d3 else 0) - (if c = (j + 1, false) then d2 else 0)
    | 6 => (if c = (j + 1, false) then d4 else 0) - (if c = (j + 1, true) then d3 else 0)

/-- The `28 × 8` right block `P_{N₂ N₁}` acting on `X_{N₂}` in Eq. (16)
(`eq:px=q:pair`, `main.tex:432–457`). -/
@[expose] def pairBlockRight {p : ℕ} (EN₁ EN₂ : Fin 4 → MaskedVertex p) :
    Matrix PairRow QuadCoord (ZMod p) :=
  fun (j, eq) c ↦
    let d1 := (EN₁ j).e1 - (EN₂ j).e1
    let d2 := (EN₁ j).e2 - (EN₂ j).e2
    let d3 := (EN₁ j).e3 - (EN₂ j).e3
    let d4 := (EN₁ j).e4 - (EN₂ j).e4
    match eq with
    | 0 => if c = (j, false) then d4 else 0
    | 1 => if c = (j + 1, true) then d1 else 0
    | 2 => if c = (j, true) then d3 else 0
    | 3 => if c = (j + 1, false) then d2 else 0
    | 4 => (if c = (j, true) then d1 else 0) - (if c = (j, false) then d2 else 0)
    | 5 => (if c = (j + 1, false) then d2 else 0) - (if c = (j, true) then d3 else 0)
    | 6 => (if c = (j + 1, true) then d3 else 0) - (if c = (j + 1, false) then d4 else 0)

/-- Right-hand side vector `Q_{N₁ N₂}` (`28 × 1`) in Eq. (16). -/
@[expose] def pairRhs {p : ℕ} (EN₁ EN₂ : Fin 4 → MaskedVertex p) : PairRow → ZMod p
  | (j, 0) => (EN₁ j).e5 - (EN₂ j).e5
  | (j, 1) => (EN₁ j).e5 - (EN₂ j).e5
  | (j, 2) => (EN₁ j).e6 - (EN₂ j).e6
  | (j, 3) => (EN₁ j).e6 - (EN₂ j).e6
  | (_, 4) => 0
  | (_, 5) => 0
  | (_, 6) => 0

/-- The `28 × 16` matrix `[P_{N₁ N₂} | P_{N₂ N₁}]` of Eq. (16) (`eq:px=q:pair`). -/
@[expose] def pairMatrix {p : ℕ} (EN₁ EN₂ : Fin 4 → MaskedVertex p) :
    Matrix PairRow (Fin 2 × QuadCoord) (ZMod p) :=
  fun r (side, c) ↦
    match side with
    | 0 => pairBlockLeft EN₁ EN₂ r c
    | 1 => pairBlockRight EN₁ EN₂ r c

private lemma pairBlock_mulVec_add {p : ℕ} (EN₁ EN₂ : Fin 4 → MaskedVertex p)
    (v₁ v₂ : QuadCoord → ZMod p) (j : Fin 4) (eq : Fin 7) :
    (pairBlockLeft EN₁ EN₂ *ᵥ v₁ + pairBlockRight EN₁ EN₂ *ᵥ v₂) (j, eq) =
      let d1 := (EN₁ j).e1 - (EN₂ j).e1
      let d2 := (EN₁ j).e2 - (EN₂ j).e2
      let d3 := (EN₁ j).e3 - (EN₂ j).e3
      let d4 := (EN₁ j).e4 - (EN₂ j).e4
      match eq with
      | 0 => d1 * v₁ (j + 1, true) + d4 * v₂ (j, false)
      | 1 => d4 * v₁ (j, false) + d1 * v₂ (j + 1, true)
      | 2 => d2 * v₁ (j + 1, false) + d3 * v₂ (j, true)
      | 3 => d3 * v₁ (j, true) + d2 * v₂ (j + 1, false)
      | 4 => d2 * (v₁ (j, false) - v₂ (j, false)) - d1 * (v₁ (j, true) - v₂ (j, true))
      | 5 => d3 * (v₁ (j, true) - v₂ (j, true)) - d2 * (v₁ (j + 1, false) - v₂ (j + 1, false))
      | 6 => d4 * (v₁ (j + 1, false) - v₂ (j + 1, false)) -
               d3 * (v₁ (j + 1, true) - v₂ (j + 1, true)) := by
  fin_cases eq
  · simp only [Pi.add_apply, Matrix.mulVec, dotProduct, pairBlockLeft, pairBlockRight, ite_mul,
      zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  · simp only [Pi.add_apply, Matrix.mulVec, dotProduct, pairBlockLeft, pairBlockRight, ite_mul,
      zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  · simp only [Pi.add_apply, Matrix.mulVec, dotProduct, pairBlockLeft, pairBlockRight, ite_mul,
      zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  · simp only [Pi.add_apply, Matrix.mulVec, dotProduct, pairBlockLeft, pairBlockRight, ite_mul,
      zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  · simp only [Pi.add_apply, Matrix.mulVec, dotProduct, pairBlockLeft, pairBlockRight, sub_mul,
      ite_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  · simp only [Pi.add_apply, Matrix.mulVec, dotProduct, pairBlockLeft, pairBlockRight, sub_mul,
      ite_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  · simp only [Pi.add_apply, Matrix.mulVec, dotProduct, pairBlockLeft, pairBlockRight, sub_mul,
      ite_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring

private lemma pairMatrix_mulVec_eq {p : ℕ} (EN₁ EN₂ : Fin 4 → MaskedVertex p)
    (v : Fin 2 × QuadCoord → ZMod p) (r : PairRow) :
    (pairMatrix EN₁ EN₂ *ᵥ v) r =
      (pairBlockLeft EN₁ EN₂ *ᵥ (fun c ↦ v (0, c)) +
        pairBlockRight EN₁ EN₂ *ᵥ (fun c ↦ v (1, c))) r := by
  simp only [Matrix.mulVec, dotProduct, Pi.add_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
    pairMatrix]

/-- Correctness of the `28 × 16` pairwise linear system Eq. (16) (`eq:px=q:pair`):
for any two quadrants `Q₁, Q₂`, the true coordinate vector satisfies `P X = Q`. -/
theorem pairSystem_holds {p : ℕ} (α s : ZMod p) (Q₁ Q₂ : Quadrant (ZMod p))
    (a : Fin 4 → Fin 6 → ZMod p) :
    let EN₁ := maskQuadrant p α s Q₁ a
    let EN₂ := maskQuadrant p α s Q₂ a
    pairMatrix EN₁ EN₂ *ᵥ multiQuadToVec ![Q₁, Q₂] = pairRhs EN₁ EN₂ := by
  intro EN₁ EN₂
  funext ⟨j, eq⟩
  rw [pairMatrix_mulVec_eq, pairBlock_mulVec_add]
  fin_cases eq
  · simpa [pairRhs, multiQuadToVec, quadToVec] using lin_eq_one α s Q₁ Q₂ a j
  · simpa [pairRhs, multiQuadToVec, quadToVec, add_comm] using lin_eq_two α s Q₁ Q₂ a j
  · simpa [pairRhs, multiQuadToVec, quadToVec] using lin_eq_three α s Q₁ Q₂ a j
  · simpa [pairRhs, multiQuadToVec, quadToVec, add_comm] using lin_eq_four α s Q₁ Q₂ a j
  · simpa [pairRhs, multiQuadToVec, quadToVec] using lin_eq_five α s Q₁ Q₂ a j
  · simpa [pairRhs, multiQuadToVec, quadToVec] using lin_eq_six α s Q₁ Q₂ a j
  · simpa [pairRhs, multiQuadToVec, quadToVec] using lin_eq_seven α s Q₁ Q₂ a j

/-! ### Universal Rank Bound for 2-Node Systems: `rank(P) ≤ 13 < 16` (`main.tex:426`) -/

private def cyclicBlockMatrix {K : Type*} [Ring K] (a b c d : K) :
    Matrix (Fin 4) (Fin 4) K :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => a | 0, 1 => b
    | 1, 1 => c | 1, 2 => a
    | 2, 2 => d | 2, 3 => c
    | 3, 0 => d | 3, 3 => b
    | _, _ => 0

private lemma cyclicBlockMatrix_det {K : Type*} [CommRing K] (a b c d : K) :
    (cyclicBlockMatrix a b c d).det = 0 := by
  rw [Matrix.det_fin_four]
  simp only [cyclicBlockMatrix, Matrix.of_apply]
  ring

private lemma cyclicBlockMatrix_exists_ker {K : Type*} [Field K] (a b c d : K) :
    ∃ u : Fin 4 → K, u ≠ 0 ∧
      a * u 0 + b * u 1 = 0 ∧
      c * u 1 + a * u 2 = 0 ∧
      d * u 2 + c * u 3 = 0 ∧
      d * u 0 + b * u 3 = 0 := by
  obtain ⟨u, hu_ne, hu_zero⟩ :=
    Matrix.exists_mulVec_eq_zero_iff.mpr (cyclicBlockMatrix_det a b c d)
  refine ⟨u, hu_ne, ?_, ?_, ?_, ?_⟩
  · have h := congrFun hu_zero 0
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_four, cyclicBlockMatrix] using h
  · have h := congrFun hu_zero 1
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_four, cyclicBlockMatrix] using h
  · have h := congrFun hu_zero 2
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_four, cyclicBlockMatrix] using h
  · have h := congrFun hu_zero 3
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_four, cyclicBlockMatrix] using h

private def liftBlockA {K : Type*} [Zero K] (u : Fin 4 → K) : Fin 2 × QuadCoord → K
  | (_, (0, false)) => u 0
  | (_, (1, true)) => u 1
  | (_, (2, false)) => u 2
  | (_, (3, true)) => u 3
  | _ => 0

private def liftBlockB {K : Type*} [Zero K] (u : Fin 4 → K) : Fin 2 × QuadCoord → K
  | (_, (0, true)) => u 0
  | (_, (1, false)) => u 1
  | (_, (2, true)) => u 2
  | (_, (3, false)) => u 3
  | _ => 0

private def diffKerVec {K : Type*} [Ring K] (dx dy : Fin 4 → K) : Fin 2 × QuadCoord → K
  | (0, (j, false)) => dx j
  | (1, (j, true)) => -dy j
  | _ => 0

private lemma fin4_cases {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ j : Fin 4, P j
  | 0 => h0
  | 1 => h1
  | 2 => h2
  | 3 => h3

private lemma fin7_cases {P : Fin 7 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) (h6 : P 6) :
    ∀ eq : Fin 7, P eq
  | 0 => h0
  | 1 => h1
  | 2 => h2
  | 3 => h3
  | 4 => h4
  | 5 => h5
  | 6 => h6

/-- Exact algebraic proof of the paper's rank observation (`main.tex:426`): for
EVERY prime `p`, EVERY `α, s, a`, and ANY two quadrants `Q₁, Q₂`, the `28 × 16`
pairwise attack matrix has rank at most `13` (strictly less than `16`). -/
theorem pairMatrix_rank_le_thirteen {p : ℕ} [Fact (Nat.Prime p)] (α s : ZMod p)
    (Q₁ Q₂ : Quadrant (ZMod p)) (a : Fin 4 → Fin 6 → ZMod p) :
    (pairMatrix (maskQuadrant p α s Q₁ a) (maskQuadrant p α s Q₂ a)).rank ≤ 13 := by
  classical
  set EN₁ := maskQuadrant p α s Q₁ a
  set EN₂ := maskQuadrant p α s Q₂ a
  set M := pairMatrix EN₁ EN₂
  set dx : Fin 4 → ZMod p := fun j ↦ (EN₁ j).e1 - (EN₂ j).e1
  set dy : Fin 4 → ZMod p := fun j ↦ (EN₁ j).e2 - (EN₂ j).e2
  have hd3 : ∀ j : Fin 4, (EN₁ j).e3 - (EN₂ j).e3 = dx (j + 1) := by
    intro j; simp only [dx, EN₁, EN₂]; rw [en_sub_three, en_sub_one]
  have hd4 : ∀ j : Fin 4, (EN₁ j).e4 - (EN₂ j).e4 = dy (j + 1) := by
    intro j; simp only [dy, EN₁, EN₂]; rw [en_sub_four, en_sub_two]
  -- Case 1: all differences vanish, so M = 0 and rank M = 0 ≤ 13.
  by_cases hall : ∀ j : Fin 4, dx j = 0 ∧ dy j = 0
  · have hM0 : M = 0 := by
      ext ⟨j, eq⟩ ⟨side, c⟩
      have h1 : (EN₁ j).e1 - (EN₂ j).e1 = 0 := (hall j).1
      have h2 : (EN₁ j).e2 - (EN₂ j).e2 = 0 := (hall j).2
      have h3 : (EN₁ j).e3 - (EN₂ j).e3 = 0 := by rw [hd3, (hall (j + 1)).1]
      have h4 : (EN₁ j).e4 - (EN₂ j).e4 = 0 := by rw [hd4, (hall (j + 1)).2]
      fin_cases side <;> fin_cases eq <;>
        simp [M, pairMatrix, pairBlockLeft, pairBlockRight, h1, h2, h3, h4]
    rw [hM0, Matrix.rank_zero]
    omega
  -- Case 2: exhibit 3 linearly independent vectors in ker(M.mulVecLin).
  · push Not at hall
    obtain ⟨uA, huA_ne, hA0, hA1, hA2, hA3⟩ :=
      cyclicBlockMatrix_exists_ker (dy 1) (dx 0) (dx 2) (dy 3)
    obtain ⟨uB, huB_ne, hB0, hB1, hB2, hB3⟩ :=
      cyclicBlockMatrix_exists_ker (dx 1) (dy 0) (dy 2) (dx 3)
    set wA : Fin 2 × QuadCoord → ZMod p := liftBlockA uA
    set wB : Fin 2 × QuadCoord → ZMod p := liftBlockB uB
    set k₁ : Fin 2 × QuadCoord → ZMod p := diffKerVec dx dy
    have hwA_ker : M.mulVecLin wA = 0 := by
      funext ⟨j, eq⟩
      change (M *ᵥ wA) (j, eq) = 0
      rw [pairMatrix_mulVec_eq, pairBlock_mulVec_add]
      have h1 : ∀ k, (EN₁ k).e1 - (EN₂ k).e1 = dx k := fun _ ↦ rfl
      have h2 : ∀ k, (EN₁ k).e2 - (EN₂ k).e2 = dy k := fun _ ↦ rfl
      revert eq j
      refine fin4_cases ?_ ?_ ?_ ?_ <;> refine fin7_cases ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
        simp only [wA, liftBlockA, h1, h2, hd3, hd4, Fin.reduceAdd, mul_zero, add_zero,
          zero_add, sub_self] <;>
        first | exact hA0 | (rw [add_comm]; exact hA0)
              | exact hA1 | (rw [add_comm]; exact hA1)
              | exact hA2 | (rw [add_comm]; exact hA2)
              | exact hA3 | (rw [add_comm]; exact hA3)
    have hwB_ker : M.mulVecLin wB = 0 := by
      funext ⟨j, eq⟩
      change (M *ᵥ wB) (j, eq) = 0
      rw [pairMatrix_mulVec_eq, pairBlock_mulVec_add]
      have h1 : ∀ k, (EN₁ k).e1 - (EN₂ k).e1 = dx k := fun _ ↦ rfl
      have h2 : ∀ k, (EN₁ k).e2 - (EN₂ k).e2 = dy k := fun _ ↦ rfl
      revert eq j
      refine fin4_cases ?_ ?_ ?_ ?_ <;> refine fin7_cases ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
        simp only [wB, liftBlockB, h1, h2, hd3, hd4, Fin.reduceAdd, mul_zero, add_zero,
          zero_add, sub_self] <;>
        first | exact hB0 | (rw [add_comm]; exact hB0)
              | exact hB1 | (rw [add_comm]; exact hB1)
              | exact hB2 | (rw [add_comm]; exact hB2)
              | exact hB3 | (rw [add_comm]; exact hB3)
    have hk₁_ker : M.mulVecLin k₁ = 0 := by
      funext ⟨j, eq⟩
      change (M *ᵥ k₁) (j, eq) = 0
      rw [pairMatrix_mulVec_eq, pairBlock_mulVec_add]
      have h3 := hd3 j; have h4 := hd4 j
      fin_cases eq <;> simp [k₁, diffKerVec, dx, dy, h3, h4] <;> ring
    let vecs : Fin 3 → LinearMap.ker M.mulVecLin :=
      ![⟨wA, hwA_ker⟩, ⟨wB, hwB_ker⟩, ⟨k₁, hk₁_ker⟩]
    have hli : LinearIndependent (ZMod p) vecs := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hfun : g 0 • wA + g 1 • wB + g 2 • k₁ = 0 := by
        have hval := congrArg Subtype.val hg
        simpa [Fin.sum_univ_three, vecs, add_assoc] using hval
      -- Step 1: isolate g 2 by subtracting node 0 and node 1 (where wA, wB cancel).
      have hg2 : g 2 = 0 := by
        obtain ⟨j₀, hj₀⟩ := hall
        by_cases hdx : dx j₀ = 0
        · have hdy : dy j₀ ≠ 0 := hj₀ hdx
          have h0 := congrFun hfun (0, (j₀, true))
          have h1 := congrFun hfun (1, (j₀, true))
          have hdiff : (g 0 • wA + g 1 • wB + g 2 • k₁) (0, (j₀, true)) -
              (g 0 • wA + g 1 • wB + g 2 • k₁) (1, (j₀, true)) = 0 := by
            simp [h0, h1]
          have hAeq : wA (0, (j₀, true)) = wA (1, (j₀, true)) := by
            fin_cases j₀ <;> rfl
          have hBeq : wB (0, (j₀, true)) = wB (1, (j₀, true)) := by
            fin_cases j₀ <;> rfl
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hAeq, hBeq,
            k₁, diffKerVec] at hdiff
          have hmul : g 2 * dy j₀ = 0 := by linear_combination hdiff
          exact (mul_eq_zero.mp hmul).resolve_right hdy
        · have h0 := congrFun hfun (0, (j₀, false))
          have h1 := congrFun hfun (1, (j₀, false))
          have hdiff : (g 0 • wA + g 1 • wB + g 2 • k₁) (0, (j₀, false)) -
              (g 0 • wA + g 1 • wB + g 2 • k₁) (1, (j₀, false)) = 0 := by
            simp [h0, h1]
          have hAeq : wA (0, (j₀, false)) = wA (1, (j₀, false)) := by
            fin_cases j₀ <;> rfl
          have hBeq : wB (0, (j₀, false)) = wB (1, (j₀, false)) := by
            fin_cases j₀ <;> rfl
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hAeq, hBeq,
            k₁, diffKerVec] at hdiff
          have hmul : g 2 * dx j₀ = 0 := by linear_combination hdiff
          exact (mul_eq_zero.mp hmul).resolve_right hdx
      -- Step 2: isolate g 0 and g 1 using disjoint supports of wA and wB.
      have hg0 : g 0 = 0 := by
        have hne : ∃ i : Fin 4, uA i ≠ 0 := by
          by_contra h
          push Not at h
          exact huA_ne (funext h)
        obtain ⟨i, hi⟩ := hne
        fin_cases i
        · have h := congrFun hfun (0, (0, false))
          simp [hg2, wA, wB, liftBlockA, liftBlockB] at h
          exact h.resolve_right hi
        · have h := congrFun hfun (0, (1, true))
          simp [hg2, wA, wB, liftBlockA, liftBlockB] at h
          exact h.resolve_right hi
        · have h := congrFun hfun (0, (2, false))
          simp [hg2, wA, wB, liftBlockA, liftBlockB] at h
          exact h.resolve_right hi
        · have h := congrFun hfun (0, (3, true))
          simp [hg2, wA, wB, liftBlockA, liftBlockB] at h
          exact h.resolve_right hi
      have hg1 : g 1 = 0 := by
        have hne : ∃ i : Fin 4, uB i ≠ 0 := by
          by_contra h
          push Not at h
          exact huB_ne (funext h)
        obtain ⟨i, hi⟩ := hne
        fin_cases i
        · have h := congrFun hfun (0, (0, true))
          simp [hg2, wA, wB, liftBlockA, liftBlockB] at h
          exact h.resolve_right hi
        · have h := congrFun hfun (0, (1, false))
          simp [hg2, wA, wB, liftBlockA, liftBlockB] at h
          exact h.resolve_right hi
        · have h := congrFun hfun (0, (2, true))
          simp [hg2, wA, wB, liftBlockA, liftBlockB] at h
          exact h.resolve_right hi
        · have h := congrFun hfun (0, (3, false))
          simp [hg2, wA, wB, liftBlockA, liftBlockB] at h
          exact h.resolve_right hi
      intro i
      fin_cases i
      · exact hg0
      · exact hg1
      · exact hg2
    have hker_ge : 3 ≤ Module.finrank (ZMod p) (LinearMap.ker M.mulVecLin) := by
      have h := hli.fintype_card_le_finrank
      simpa using h
    have hrn := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
    have hdom : Module.finrank (ZMod p) (Fin 2 × QuadCoord → ZMod p) = 16 := by
      rw [Module.finrank_fintype_fun_eq_card]
      decide
    have hrank : M.rank = Module.finrank (ZMod p) (LinearMap.range M.mulVecLin) := rfl
    omega

/-- Corollary (`main.tex:426`): the `28 × 16` 2-node linear system never has a
unique solution. -/
theorem pairSystem_not_unique {p : ℕ} [Fact (Nat.Prime p)] (α s : ZMod p)
    (Q₁ Q₂ : Quadrant (ZMod p)) (a : Fin 4 → Fin 6 → ZMod p) :
    let EN₁ := maskQuadrant p α s Q₁ a
    let EN₂ := maskQuadrant p α s Q₂ a
    ∃ X' : Fin 2 × QuadCoord → ZMod p,
      X' ≠ multiQuadToVec ![Q₁, Q₂] ∧ pairMatrix EN₁ EN₂ *ᵥ X' = pairRhs EN₁ EN₂ := by
  intro EN₁ EN₂
  set M := pairMatrix EN₁ EN₂
  have hle : M.rank ≤ 13 := pairMatrix_rank_le_thirteen α s Q₁ Q₂ a
  have hrn := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  have hdom : Module.finrank (ZMod p) (Fin 2 × QuadCoord → ZMod p) = 16 := by
    rw [Module.finrank_fintype_fun_eq_card]; decide
  have hrank : M.rank = Module.finrank (ZMod p) (LinearMap.range M.mulVecLin) := rfl
  have hker_pos : 0 < Module.finrank (ZMod p) (LinearMap.ker M.mulVecLin) := by omega
  have hker_ne : LinearMap.ker M.mulVecLin ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hker_pos
    omega
  obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  refine ⟨multiQuadToVec ![Q₁, Q₂] + v, ?_, ?_⟩
  · intro h
    exact hv_ne (by simpa using h)
  · rw [Matrix.mulVec_add, pairSystem_holds α s Q₁ Q₂ a]
    have hv0 : M *ᵥ v = 0 := hv_mem
    rw [hv0, add_zero]

/-! ### 3-Node (`84 × 24`) and 4-Node (`168 × 32`) Pairwise Block Systems -/

/-- The 3 ordered pairs `(0, 1), (0, 2), (1, 2)` for the 3-node system
(`main.tex:428`). -/
@[expose] def threePairs : Fin 3 → Fin 3 × Fin 3
  | 0 => (0, 1)
  | 1 => (0, 2)
  | 2 => (1, 2)

/-- The `84 × 24` matrix for 3 quadrants (`main.tex:428`). -/
@[expose] def threeNodeMatrix {p : ℕ} (EN : Fin 3 → Fin 4 → MaskedVertex p) :
    Matrix (Fin 3 × PairRow) (Fin 3 × QuadCoord) (ZMod p) :=
  fun (pi, r) (node, c) ↦
    let (a, b) := threePairs pi
    if node = a then pairBlockLeft (EN a) (EN b) r c
    else if node = b then pairBlockRight (EN a) (EN b) r c
    else 0

/-- The `84 × 1` right-hand side vector for 3 quadrants. -/
@[expose] def threeNodeRhs {p : ℕ} (EN : Fin 3 → Fin 4 → MaskedVertex p) :
    Fin 3 × PairRow → ZMod p :=
  fun (pi, r) ↦
    let (a, b) := threePairs pi
    pairRhs (EN a) (EN b) r

/-- The 6 ordered pairs `(0,1), (0,2), (0,3), (1,2), (1,3), (2,3)` for the
4-node block matrix Eq. (17) (`eq:px=q`, `main.tex:462–493`). -/
@[expose] def fourPairs : Fin 6 → Fin 4 × Fin 4
  | 0 => (0, 1)
  | 1 => (0, 2)
  | 2 => (0, 3)
  | 3 => (1, 2)
  | 4 => (1, 3)
  | 5 => (2, 3)

/-- The `168 × 32` block matrix `P` of Eq. (17) (`eq:px=q`, `main.tex:462–493`). -/
@[expose] def fourNodeMatrix {p : ℕ} (EN : Fin 4 → Fin 4 → MaskedVertex p) :
    Matrix (Fin 6 × PairRow) (Fin 4 × QuadCoord) (ZMod p) :=
  fun (pi, r) (node, c) ↦
    let (a, b) := fourPairs pi
    if node = a then pairBlockLeft (EN a) (EN b) r c
    else if node = b then pairBlockRight (EN a) (EN b) r c
    else 0

/-- The `168 × 1` right-hand side vector `Q` of Eq. (17) (`eq:px=q`). -/
@[expose] def fourNodeRhs {p : ℕ} (EN : Fin 4 → Fin 4 → MaskedVertex p) :
    Fin 6 × PairRow → ZMod p :=
  fun (pi, r) ↦
    let (a, b) := fourPairs pi
    pairRhs (EN a) (EN b) r

private lemma threeNodeMatrix_mulVec_eq {p : ℕ} (EN : Fin 3 → Fin 4 → MaskedVertex p)
    (v : Fin 3 × QuadCoord → ZMod p) (pi : Fin 3) (r : PairRow) :
    (threeNodeMatrix EN *ᵥ v) (pi, r) =
      let (a, b) := threePairs pi
      (pairBlockLeft (EN a) (EN b) *ᵥ (fun c ↦ v (a, c)) +
        pairBlockRight (EN a) (EN b) *ᵥ (fun c ↦ v (b, c))) r := by
  fin_cases pi <;>
    simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three,
      threeNodeMatrix, threePairs]

private lemma fourNodeMatrix_mulVec_eq {p : ℕ} (EN : Fin 4 → Fin 4 → MaskedVertex p)
    (v : Fin 4 × QuadCoord → ZMod p) (pi : Fin 6) (r : PairRow) :
    (fourNodeMatrix EN *ᵥ v) (pi, r) =
      let (a, b) := fourPairs pi
      (pairBlockLeft (EN a) (EN b) *ᵥ (fun c ↦ v (a, c)) +
        pairBlockRight (EN a) (EN b) *ᵥ (fun c ↦ v (b, c))) r := by
  fin_cases pi <;>
    simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_four,
      fourNodeMatrix, fourPairs]

/-- Correctness of the `84 × 24` 3-node system (`main.tex:428`). -/
theorem threeNodeSystem_holds {p : ℕ} (α s : ZMod p) (Qs : Quadtree 3 (ZMod p))
    (a : Fin 4 → Fin 6 → ZMod p) :
    let EN := maskQuadtree p α s Qs a
    threeNodeMatrix EN *ᵥ multiQuadToVec Qs = threeNodeRhs EN := by
  intro EN
  funext ⟨pi, r⟩
  rw [threeNodeMatrix_mulVec_eq]
  have hpair := fun i₁ i₂ : Fin 3 ↦
    congrFun (pairSystem_holds α s (Qs i₁) (Qs i₂) a) r
  fin_cases pi
  · simpa [threePairs, threeNodeRhs, EN, maskQuadtree_node, pairMatrix_mulVec_eq,
      multiQuadToVec] using hpair 0 1
  · simpa [threePairs, threeNodeRhs, EN, maskQuadtree_node, pairMatrix_mulVec_eq,
      multiQuadToVec] using hpair 0 2
  · simpa [threePairs, threeNodeRhs, EN, maskQuadtree_node, pairMatrix_mulVec_eq,
      multiQuadToVec] using hpair 1 2

/-- Correctness of the `168 × 32` 4-node linear system Eq. (17) (`eq:px=q`): for
arbitrary 4 quadrants `Qs` (with no geometric assumptions), the true coordinate
vector satisfies `P X = Q`. -/
theorem fourNodeSystem_holds {p : ℕ} (α s : ZMod p) (Qs : Quadtree 4 (ZMod p))
    (a : Fin 4 → Fin 6 → ZMod p) :
    let EN := maskQuadtree p α s Qs a
    fourNodeMatrix EN *ᵥ multiQuadToVec Qs = fourNodeRhs EN := by
  intro EN
  funext ⟨pi, r⟩
  rw [fourNodeMatrix_mulVec_eq]
  have hpair := fun i₁ i₂ : Fin 4 ↦
    congrFun (pairSystem_holds α s (Qs i₁) (Qs i₂) a) r
  fin_cases pi
  · simpa [fourPairs, fourNodeRhs, EN, maskQuadtree_node, pairMatrix_mulVec_eq,
      multiQuadToVec] using hpair 0 1
  · simpa [fourPairs, fourNodeRhs, EN, maskQuadtree_node, pairMatrix_mulVec_eq,
      multiQuadToVec] using hpair 0 2
  · simpa [fourPairs, fourNodeRhs, EN, maskQuadtree_node, pairMatrix_mulVec_eq,
      multiQuadToVec] using hpair 0 3
  · simpa [fourPairs, fourNodeRhs, EN, maskQuadtree_node, pairMatrix_mulVec_eq,
      multiQuadToVec] using hpair 1 2
  · simpa [fourPairs, fourNodeRhs, EN, maskQuadtree_node, pairMatrix_mulVec_eq,
      multiQuadToVec] using hpair 1 3
  · simpa [fourPairs, fourNodeRhs, EN, maskQuadtree_node, pairMatrix_mulVec_eq,
      multiQuadToVec] using hpair 2 3

/-! ### Helper Elimination Lemmas for Aligned Pairs -/

private lemma ker_y_zero_of_horiz_pair {p : ℕ} [Fact (Nat.Prime p)] {α s : ZMod p}
    (hsα : s * α ≠ 0) {Q₁ Q₂ : Quadrant (ZMod p)} {a : Fin 4 → Fin 6 → ZMod p}
    (hy : ∀ j, (Q₁.vertex j).y = (Q₂.vertex j).y)
    (hx : ∀ j, (Q₁.vertex j).x ≠ (Q₂.vertex j).x)
    {v₁ v₂ : QuadCoord → ZMod p}
    (hker : ∀ r, (pairBlockLeft (maskQuadrant p α s Q₁ a) (maskQuadrant p α s Q₂ a) *ᵥ v₁ +
      pairBlockRight (maskQuadrant p α s Q₁ a) (maskQuadrant p α s Q₂ a) *ᵥ v₂) r = 0) :
    (∀ j, v₁ (j, true) = 0) ∧ (∀ j, v₂ (j, true) = 0) := by
  constructor
  · intro j
    have h0 := hker (j - 1, 0)
    rw [pairBlock_mulVec_add] at h0
    rw [en_sub_one, en_sub_four] at h0
    simp only [sub_add_cancel] at h0
    rw [hy j, sub_self, mul_zero, zero_mul, add_zero] at h0
    have hcoeff : s * α * ((Q₁.vertex (j - 1)).x - (Q₂.vertex (j - 1)).x) ≠ 0 :=
      mul_ne_zero hsα (sub_ne_zero.mpr (hx (j - 1)))
    exact (mul_eq_zero.mp h0).resolve_left hcoeff
  · intro j
    have h1 := hker (j - 1, 1)
    rw [pairBlock_mulVec_add] at h1
    rw [en_sub_one, en_sub_four] at h1
    simp only [sub_add_cancel] at h1
    rw [hy j, sub_self, mul_zero, zero_mul, zero_add] at h1
    have hcoeff : s * α * ((Q₁.vertex (j - 1)).x - (Q₂.vertex (j - 1)).x) ≠ 0 :=
      mul_ne_zero hsα (sub_ne_zero.mpr (hx (j - 1)))
    exact (mul_eq_zero.mp h1).resolve_left hcoeff

private lemma ker_x_zero_of_vert_pair {p : ℕ} [Fact (Nat.Prime p)] {α s : ZMod p}
    (hsα : s * α ≠ 0) {Q₁ Q₂ : Quadrant (ZMod p)} {a : Fin 4 → Fin 6 → ZMod p}
    (hx : ∀ j, (Q₁.vertex j).x = (Q₂.vertex j).x)
    (hy : ∀ j, (Q₁.vertex j).y ≠ (Q₂.vertex j).y)
    {v₁ v₂ : QuadCoord → ZMod p}
    (hker : ∀ r, (pairBlockLeft (maskQuadrant p α s Q₁ a) (maskQuadrant p α s Q₂ a) *ᵥ v₁ +
      pairBlockRight (maskQuadrant p α s Q₁ a) (maskQuadrant p α s Q₂ a) *ᵥ v₂) r = 0) :
    (∀ j, v₁ (j, false) = 0) ∧ (∀ j, v₂ (j, false) = 0) := by
  constructor
  · intro j
    have h2 := hker (j - 1, 2)
    rw [pairBlock_mulVec_add] at h2
    rw [en_sub_two, en_sub_three] at h2
    simp only [sub_add_cancel] at h2
    rw [hx j, sub_self, mul_zero, zero_mul, add_zero] at h2
    have hcoeff : s * α * ((Q₁.vertex (j - 1)).y - (Q₂.vertex (j - 1)).y) ≠ 0 :=
      mul_ne_zero hsα (sub_ne_zero.mpr (hy (j - 1)))
    exact (mul_eq_zero.mp h2).resolve_left hcoeff
  · intro j
    have h3 := hker (j - 1, 3)
    rw [pairBlock_mulVec_add] at h3
    rw [en_sub_two, en_sub_three] at h3
    simp only [sub_add_cancel] at h3
    rw [hx j, sub_self, mul_zero, zero_mul, zero_add] at h3
    have hcoeff : s * α * ((Q₁.vertex (j - 1)).y - (Q₂.vertex (j - 1)).y) ≠ 0 :=
      mul_ne_zero hsα (sub_ne_zero.mpr (hy (j - 1)))
    exact (mul_eq_zero.mp h3).resolve_left hcoeff

/-! ### Exact Rank 23 for 3 Quadtree Sibling Children (`main.tex:428`) -/

/-- Exact algebraic explanation of Section 3.1 (`main.tex:428`): for ANY 3 of the
4 sibling subquadrants of a split rectangle `[x₀, x₂] × [y₀, y₂]` (with nonzero
sub-intervals mod `p` and `s α ≠ 0`), the `84 × 24` matrix has exact rank `23 < 24`. -/
theorem threeNodeMatrix_rank_eq_23_of_children {p : ℕ} [Fact (Nat.Prime p)]
    {α s : ZMod p} (hsα : s * α ≠ 0) {x₀ x₁ x₂ y₀ y₁ y₂ : ZMod p}
    (hx01 : x₀ ≠ x₁) (hx12 : x₁ ≠ x₂) (hy01 : y₀ ≠ y₁) (hy12 : y₁ ≠ y₂)
    (a : Fin 4 → Fin 6 → ZMod p) :
    let kids := subdivideRect x₀ x₁ x₂ y₀ y₁ y₂
    let Qs : Quadtree 3 (ZMod p) := fun i ↦ kids i.castSucc
    (threeNodeMatrix (maskQuadtree p α s Qs a)).rank = 23 := by
  intro kids Qs
  set EN := maskQuadtree p α s Qs a
  set M := threeNodeMatrix EN
  let dx02 : Fin 4 → ZMod p := fun j ↦ ((Qs 0).vertex j).x - ((Qs 2).vertex j).x
  let dy02 : Fin 4 → ZMod p := fun j ↦ ((Qs 0).vertex j).y - ((Qs 2).vertex j).y
  let gen : Fin 3 × QuadCoord → ZMod p
    | (0, (j, false)) => dx02 j
    | (2, (j, true)) => -dy02 j
    | _ => 0
  have hdx02_ne : ∀ j : Fin 4, dx02 j ≠ 0 := by
    intro j; fin_cases j <;> simp [dx02, Qs, kids, sub_ne_zero, hx01, hx12]
  have hdy02_ne : ∀ j : Fin 4, dy02 j ≠ 0 := by
    intro j; fin_cases j <;> simp [dy02, Qs, kids, sub_ne_zero, hy01, hy12]
  have hgen_ker : M.mulVecLin gen = 0 := by
    funext ⟨pi, j, eq⟩
    change (M *ᵥ gen) (pi, (j, eq)) = 0
    rw [threeNodeMatrix_mulVec_eq]
    fin_cases pi
    · -- Pair (0, 1): same y, gen vanishes on node 1 and on y of node 0
      simp only [threePairs]
      rw [pairBlock_mulVec_add]
      have hy01' : ((Qs 0).vertex j).y = ((Qs 1).vertex j).y := by
        fin_cases j <;> rfl
      have hy01'' : ((Qs 0).vertex (j + 1)).y = ((Qs 1).vertex (j + 1)).y := by
        fin_cases j <;> rfl
      fin_cases eq <;>
        simp [EN, maskQuadtree_node, gen, en_sub_one, en_sub_two, en_sub_three, en_sub_four,
          hy01', hy01'']
    · -- Pair (0, 2): exact diffKerVec identity
      simp only [threePairs]
      rw [pairBlock_mulVec_add]
      fin_cases eq <;>
        simp [EN, maskQuadtree_node, gen, dx02, dy02, en_sub_one, en_sub_two, en_sub_three,
          en_sub_four] <;> ring
    · -- Pair (1, 2): same x, gen vanishes on node 1 and on x of node 2
      simp only [threePairs]
      rw [pairBlock_mulVec_add]
      have hx12' : ((Qs 1).vertex j).x = ((Qs 2).vertex j).x := by
        fin_cases j <;> rfl
      have hx12'' : ((Qs 1).vertex (j + 1)).x = ((Qs 2).vertex (j + 1)).x := by
        fin_cases j <;> rfl
      fin_cases eq <;>
        simp [EN, maskQuadtree_node, gen, en_sub_one, en_sub_two, en_sub_three, en_sub_four,
          hx12', hx12'']
  have hgen_ne : gen ≠ 0 := by
    intro h
    have h0 := congrFun h (0, (0, false))
    exact hdx02_ne 0 h0
  have hker_eq : LinearMap.ker M.mulVecLin = Submodule.span (ZMod p) {gen} := by
    apply le_antisymm
    · intro v hv
      have h01 : ∀ r, (pairBlockLeft (EN 0) (EN 1) *ᵥ (fun c ↦ v (0, c)) +
          pairBlockRight (EN 0) (EN 1) *ᵥ (fun c ↦ v (1, c))) r = 0 := fun r ↦ by
        have h := congrFun hv (0, r)
        simpa [M, threeNodeMatrix_mulVec_eq, threePairs] using h
      have h02 : ∀ r, (pairBlockLeft (EN 0) (EN 2) *ᵥ (fun c ↦ v (0, c)) +
          pairBlockRight (EN 0) (EN 2) *ᵥ (fun c ↦ v (2, c))) r = 0 := fun r ↦ by
        have h := congrFun hv (1, r)
        simpa [M, threeNodeMatrix_mulVec_eq, threePairs] using h
      have h12 : ∀ r, (pairBlockLeft (EN 1) (EN 2) *ᵥ (fun c ↦ v (1, c)) +
          pairBlockRight (EN 1) (EN 2) *ᵥ (fun c ↦ v (2, c))) r = 0 := fun r ↦ by
        have h := congrFun hv (2, r)
        simpa [M, threeNodeMatrix_mulVec_eq, threePairs] using h
      have ⟨hv0y, hv1y⟩ := ker_y_zero_of_horiz_pair hsα
        (by intro j; fin_cases j <;> rfl)
        (by intro j; fin_cases j <;> simp [Qs, kids, hx01, hx12]) h01
      have ⟨hv1x, hv2x⟩ := ker_x_zero_of_vert_pair hsα
        (by intro j; fin_cases j <;> rfl)
        (by intro j; fin_cases j <;> simp [Qs, kids, hy01, hy12]) h12
      -- Express all v (0, (j, false)) and v (2, (j, true)) in terms of c = v(0,(0,false)) / dx02 0
      set c : ZMod p := v (0, (0, false)) * (dx02 0)⁻¹
      have hrel_step : ∀ j : Fin 4,
          v (2, (j + 1, true)) * dx02 j + dy02 (j + 1) * v (0, (j, false)) = 0 := by
        intro j
        have h := h02 (j, 1)
        rw [pairBlock_mulVec_add] at h
        simp only [EN, maskQuadtree_node, en_sub_one, en_sub_four] at h
        have hmul : s * α * (dy02 (j + 1) * v (0, (j, false)) + dx02 j * v (2, (j + 1, true))) =
            0 := by
          simpa [dx02, dy02] using (by linear_combination h :
            s * α * ((((Qs 0).vertex (j + 1)).y - ((Qs 2).vertex (j + 1)).y) * v (0, (j, false)) +
              (((Qs 0).vertex j).x - ((Qs 2).vertex j).x) * v (2, (j + 1, true))) = 0)
        have hzero := (mul_eq_zero.mp hmul).resolve_left hsα
        linear_combination hzero
      have hrel_same : ∀ j : Fin 4,
          dy02 j * v (0, (j, false)) + dx02 j * v (2, (j, true)) = 0 := by
        intro j
        have h := h02 (j, 4)
        rw [pairBlock_mulVec_add] at h
        simp only [EN, maskQuadtree_node, en_sub_one, en_sub_two, hv0y j, hv2x j, sub_zero,
          zero_sub, mul_neg, sub_neg_eq_add] at h
        have hmul : s * α * (dy02 j * v (0, (j, false)) + dx02 j * v (2, (j, true))) = 0 := by
          simpa [dx02, dy02] using (by linear_combination h :
            s * α * ((((Qs 0).vertex j).y - ((Qs 2).vertex j).y) * v (0, (j, false)) +
              (((Qs 0).vertex j).x - ((Qs 2).vertex j).x) * v (2, (j, true))) = 0)
        exact (mul_eq_zero.mp hmul).resolve_left hsα
      have hx_prop : ∀ j : Fin 4, v (0, (j, false)) = c * dx02 j := by
        have h0 : v (0, (0, false)) = c * dx02 0 := by
          simp only [c, inv_mul_cancel_right₀ (hdx02_ne 0)]
        have hstep : ∀ j : Fin 4, v (0, (j, false)) = c * dx02 j →
            v (0, (j + 1, false)) = c * dx02 (j + 1) := by
          intro j hj
          have hs1 := hrel_step j
          rw [hj] at hs1
          have hy_val : v (2, (j + 1, true)) = -c * dy02 (j + 1) := by
            have hmul : dx02 j * (v (2, (j + 1, true)) + c * dy02 (j + 1)) = 0 := by
              linear_combination hs1
            have hz := (mul_eq_zero.mp hmul).resolve_left (hdx02_ne j)
            linear_combination hz
          have hs2 := hrel_same (j + 1)
          rw [hy_val] at hs2
          have hmul : dy02 (j + 1) * (v (0, (j + 1, false)) - c * dx02 (j + 1)) = 0 := by
            linear_combination hs2
          have hz := (mul_eq_zero.mp hmul).resolve_left (hdy02_ne (j + 1))
          linear_combination hz
        have h1 := hstep 0 h0
        have h2 := hstep 1 h1
        have h3 := hstep 2 h2
        intro j
        fin_cases j
        · exact h0
        · exact h1
        · exact h2
        · exact h3
      have hy_prop : ∀ j : Fin 4, v (2, (j, true)) = -c * dy02 j := by
        intro j
        have hs := hrel_same j
        rw [hx_prop j] at hs
        have hmul : dx02 j * (v (2, (j, true)) + c * dy02 j) = 0 := by linear_combination hs
        have hz := (mul_eq_zero.mp hmul).resolve_left (hdx02_ne j)
        linear_combination hz
      rw [Submodule.mem_span_singleton]
      refine ⟨c, ?_⟩
      funext ⟨i, j, b⟩
      fin_cases i <;> cases b
      · simpa [gen] using (hx_prop j).symm
      · simpa [gen] using (hv0y j).symm
      · simpa [gen] using (hv1x j).symm
      · simpa [gen] using (hv1y j).symm
      · simpa [gen] using (hv2x j).symm
      · change c * (-dy02 j) = v (2, (j, true))
        rw [hy_prop j]
        ring
    · rw [Submodule.span_singleton_le_iff_mem]
      exact hgen_ker
  have hker_dim : Module.finrank (ZMod p) (LinearMap.ker M.mulVecLin) = 1 := by
    rw [hker_eq, finrank_span_singleton hgen_ne]
  have hrn := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  have hdom : Module.finrank (ZMod p) (Fin 3 × QuadCoord → ZMod p) = 24 := by
    rw [Module.finrank_fintype_fun_eq_card]; decide
  have hrank : M.rank = Module.finrank (ZMod p) (LinearMap.range M.mulVecLin) := rfl
  omega

/-! ### Exact Full Rank 32 and Uniqueness for 4-Node Systems (`eq:px=q`) -/

/-- General full-rank uniqueness theorem for Eq. (17) (`eq:px=q`): whenever the
`168 × 32` matrix `P` has rank `32`, the true coordinate vector is the UNIQUE
solution to `P X = Q` over `ZMod p`. -/
theorem fourNodeSystem_unique_of_rank_32 {p : ℕ} [Fact (Nat.Prime p)] (α s : ZMod p)
    (Qs : Quadtree 4 (ZMod p)) (a : Fin 4 → Fin 6 → ZMod p)
    (hrank : (fourNodeMatrix (maskQuadtree p α s Qs a)).rank = 32)
    (X : Fin 4 × QuadCoord → ZMod p)
    (hX : fourNodeMatrix (maskQuadtree p α s Qs a) *ᵥ X =
      fourNodeRhs (maskQuadtree p α s Qs a)) :
    X = multiQuadToVec Qs := by
  set M := fourNodeMatrix (maskQuadtree p α s Qs a)
  have hsub : M.mulVecLin (X - multiQuadToVec Qs) = 0 := by
    change M *ᵥ (X - multiQuadToVec Qs) = 0
    rw [Matrix.mulVec_sub, hX, fourNodeSystem_holds α s Qs a, sub_self]
  have hrn := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  have hdom : Module.finrank (ZMod p) (Fin 4 × QuadCoord → ZMod p) = 32 := by
    rw [Module.finrank_fintype_fun_eq_card]; decide
  have hker0 : Module.finrank (ZMod p) (LinearMap.ker M.mulVecLin) = 0 := by
    have hr : M.rank = Module.finrank (ZMod p) (LinearMap.range M.mulVecLin) := rfl
    omega
  have hbot : LinearMap.ker M.mulVecLin = ⊥ :=
    Submodule.finrank_eq_zero.mp hker0
  have hmem : X - multiQuadToVec Qs ∈ LinearMap.ker M.mulVecLin := hsub
  rw [hbot, Submodule.mem_bot] at hmem
  exact sub_eq_zero.mp hmem

/-- Unified full-rank theorem: for ANY 4 quadrants (rectangular or non-rectangular)
arranged so that pairs `(0, 1)` and `(2, 3)` share `y`-coordinates with
everywhere-distinct `x`-coordinates, while pairs `(0, 3)` and `(1, 2)` share
`x`-coordinates with everywhere-distinct `y`-coordinates, the `168 × 32` matrix
`fourNodeMatrix` has exact rank `32` whenever `s α ≠ 0`. -/
theorem fourNodeMatrix_rank_eq_32_of_gridLayout {p : ℕ} [Fact (Nat.Prime p)]
    {α s : ZMod p} (hsα : s * α ≠ 0) (Qs : Quadtree 4 (ZMod p))
    (a : Fin 4 → Fin 6 → ZMod p)
    (hy01 : ∀ j, ((Qs 0).vertex j).y = ((Qs 1).vertex j).y)
    (hx01 : ∀ j, ((Qs 0).vertex j).x ≠ ((Qs 1).vertex j).x)
    (hy23 : ∀ j, ((Qs 2).vertex j).y = ((Qs 3).vertex j).y)
    (hx23 : ∀ j, ((Qs 2).vertex j).x ≠ ((Qs 3).vertex j).x)
    (hx03 : ∀ j, ((Qs 0).vertex j).x = ((Qs 3).vertex j).x)
    (hy03 : ∀ j, ((Qs 0).vertex j).y ≠ ((Qs 3).vertex j).y)
    (hx12 : ∀ j, ((Qs 1).vertex j).x = ((Qs 2).vertex j).x)
    (hy12 : ∀ j, ((Qs 1).vertex j).y ≠ ((Qs 2).vertex j).y) :
    (fourNodeMatrix (maskQuadtree p α s Qs a)).rank = 32 := by
  set EN := maskQuadtree p α s Qs a
  set M := fourNodeMatrix EN
  have hker_bot : LinearMap.ker M.mulVecLin = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro v hv
    have hpair : ∀ (pi : Fin 6) (r : PairRow),
        let (i₁, i₂) := fourPairs pi
        (pairBlockLeft (EN i₁) (EN i₂) *ᵥ (fun c ↦ v (i₁, c)) +
          pairBlockRight (EN i₁) (EN i₂) *ᵥ (fun c ↦ v (i₂, c))) r = 0 := by
      intro pi r
      have h := congrFun hv (pi, r)
      simpa [M, fourNodeMatrix_mulVec_eq] using h
    have ⟨hv0y, hv1y⟩ := ker_y_zero_of_horiz_pair hsα hy01 hx01 (hpair 0)
    have ⟨hv2y, hv3y⟩ := ker_y_zero_of_horiz_pair hsα hy23 hx23 (hpair 5)
    have ⟨hv0x, hv3x⟩ := ker_x_zero_of_vert_pair hsα hx03 hy03 (hpair 2)
    have ⟨hv1x, hv2x⟩ := ker_x_zero_of_vert_pair hsα hx12 hy12 (hpair 3)
    funext ⟨i, j, b⟩
    fin_cases i <;> cases b
    · exact hv0x j
    · exact hv0y j
    · exact hv1x j
    · exact hv1y j
    · exact hv2x j
    · exact hv2y j
    · exact hv3x j
    · exact hv3y j
  have hrn := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  have hdom : Module.finrank (ZMod p) (Fin 4 × QuadCoord → ZMod p) = 32 := by
    rw [Module.finrank_fintype_fun_eq_card]; decide
  have hrank : M.rank = Module.finrank (ZMod p) (LinearMap.range M.mulVecLin) := rfl
  rw [hker_bot, finrank_bot, add_zero] at hrn
  omega

/-- Exact full-rank theorem for any 4 sibling subquadrants of a quadtree split
`[x₀, x₂] × [y₀, y₂]` at `(x₁, y₁)` (`main.tex:458–495`): whenever `s α ≠ 0` and
the four sub-intervals are nonzero mod `p`, the `168 × 32` attack matrix has rank
`32` and `P X = Q` uniquely recovers all 32 secret coordinates. -/
theorem fourNodeMatrix_rank_eq_32_of_quadtreeChildren {p : ℕ} [Fact (Nat.Prime p)]
    {α s : ZMod p} (hsα : s * α ≠ 0) {x₀ x₁ x₂ y₀ y₁ y₂ : ZMod p}
    (hx01 : x₀ ≠ x₁) (hx12 : x₁ ≠ x₂) (hy01 : y₀ ≠ y₁) (hy12 : y₁ ≠ y₂)
    (a : Fin 4 → Fin 6 → ZMod p) :
    (fourNodeMatrix (maskQuadtree p α s (subdivideRect x₀ x₁ x₂ y₀ y₁ y₂) a)).rank = 32 := by
  refine fourNodeMatrix_rank_eq_32_of_gridLayout hsα (subdivideRect x₀ x₁ x₂ y₀ y₁ y₂) a ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_
  · intro j; fin_cases j <;> rfl
  · intro j; fin_cases j <;> simp [hx01, hx12]
  · intro j; fin_cases j <;> rfl
  · intro j; fin_cases j <;> simp [hx01.symm, hx12.symm]
  · intro j; fin_cases j <;> rfl
  · intro j; fin_cases j <;> simp [hy01, hy12]
  · intro j; fin_cases j <;> rfl
  · intro j; fin_cases j <;> simp [hy01, hy12]

/-- Witness for the geometric-independence remark (`main.tex:500`): the 4-node
attack attains full rank `32` even when none of the four quadrants are rectangles
or squares (using four translated right trapezoids over any prime `p` with
`3 ≠ 0 mod p` and `s α ≠ 0`). -/
theorem fourNodeMatrix_rank_eq_32_nonRectangular_witness {p : ℕ} [Fact (Nat.Prime p)]
    {α s : ZMod p} (hsα : s * α ≠ 0) (h3 : (3 : ZMod p) ≠ 0) (h21 : (2 : ZMod p) ≠ 1)
    (a : Fin 4 → Fin 6 → ZMod p) :
    let trap : ZMod p → ZMod p → Quadrant (ZMod p) := fun dx dy ↦
      ⟨![⟨dx, dy⟩, ⟨dx + 2, dy⟩, ⟨dx + 1, dy + 1⟩, ⟨dx, dy + 1⟩]⟩
    let Qs : Quadtree 4 (ZMod p) := ![trap 0 0, trap 3 0, trap 3 3, trap 0 3]
    (∀ i : Fin 4, ((Qs i).vertex 1).x ≠ ((Qs i).vertex 2).x) ∧
    (fourNodeMatrix (maskQuadtree p α s Qs a)).rank = 32 := by
  intro trap Qs
  refine ⟨?_, ?_⟩
  · intro i
    fin_cases i <;> simp [Qs, trap, h21]
  · refine fourNodeMatrix_rank_eq_32_of_gridLayout hsα Qs a ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro j; fin_cases j <;> rfl
    · intro j; fin_cases j <;> simp [Qs, trap, h3, h3.symm]
    · intro j; fin_cases j <;> rfl
    · intro j; fin_cases j <;> simp [Qs, trap, h3]
    · intro j; fin_cases j <;> rfl
    · intro j; fin_cases j <;> simp [Qs, trap, h3, h3.symm]
    · intro j; fin_cases j <;> rfl
    · intro j; fin_cases j <;> simp [Qs, trap, h3, h3.symm]

/-! ### Algorithm 1 (`algo:rv-quadtree`, `main.tex:502–529`) and Secret Recovery -/

/-- Single 4-node batch solver in Algorithm 1 (`main.tex:517–522`): given four
masked quadrants `EN`, returns the unique solution of `fourNodeMatrix EN *ᵥ X =
fourNodeRhs EN` if it exists, and `none` otherwise. -/
noncomputable def recoverFourNodes {p : ℕ} (EN : Fin 4 → Fin 4 → MaskedVertex p) :
    Option (Quadtree 4 (ZMod p)) :=
  by
    classical
    exact if h : ∃! X : Fin 4 × QuadCoord → ZMod p,
        fourNodeMatrix EN *ᵥ X = fourNodeRhs EN then
      some (vecToMultiQuad h.choose)
    else none

/-- Exact correctness of `recoverFourNodes` whenever the `168 × 32` matrix has
full rank `32`. -/
theorem recoverFourNodes_eq_some {p : ℕ} [Fact (Nat.Prime p)] (α s : ZMod p)
    (Qs : Quadtree 4 (ZMod p)) (a : Fin 4 → Fin 6 → ZMod p)
    (hrank : (fourNodeMatrix (maskQuadtree p α s Qs a)).rank = 32) :
    recoverFourNodes (maskQuadtree p α s Qs a) = some Qs := by
  classical
  have hex : ∃! X : Fin 4 × QuadCoord → ZMod p,
      fourNodeMatrix (maskQuadtree p α s Qs a) *ᵥ X =
        fourNodeRhs (maskQuadtree p α s Qs a) :=
    ⟨multiQuadToVec Qs, fourNodeSystem_holds α s Qs a,
      fun X hX ↦ fourNodeSystem_unique_of_rank_32 α s Qs a hrank X hX⟩
  simp only [recoverFourNodes, dite_eq_left_of_eq_true (eq_true hex)]
  congr 1
  have huniq : hex.choose = multiQuadToVec Qs :=
    hex.choose_spec.2 (multiQuadToVec Qs) (fourNodeSystem_holds α s Qs a) |>.symm
  rw [huniq, vecToMultiQuad_multiQuadToVec]

/-- Algorithm 1 (`algo:rv-quadtree`, `main.tex:502–529`): given a masked quadtree
`EN` of size `m` and a covering family of 4-node batches (`batch : Fin b → Fin 4 →
Fin m`, `hcover : ∀ i, ∃ k r, batch k r = i`), recover every node's vertices by
solving each batch's `168 × 32` linear system `P X = Q`. -/
noncomputable def recoverQuadtree {m b p : ℕ} (EN : Fin m → Fin 4 → MaskedVertex p)
    (batch : Fin b → Fin 4 → Fin m) (hcover : ∀ i : Fin m, ∃ k r, batch k r = i)
    (i : Fin m) : Option (Quadrant (ZMod p)) :=
  by
    classical
    let k := (hcover i).choose
    let r := (hcover i).choose_spec.choose
    exact (recoverFourNodes (fun t ↦ EN (batch k t))).map (fun Qs ↦ Qs r)

/-- Exact recovery guarantee for Algorithm 1 (`algo:rv-quadtree`): whenever every
4-node batch has full rank `32`, Algorithm 1 recovers every quadrant `N_i` mod `p`. -/
theorem recoverQuadtree_exact {m b p : ℕ} [Fact (Nat.Prime p)] (α s : ZMod p)
    (N : Quadtree m (ZMod p)) (a : Fin 4 → Fin 6 → ZMod p)
    (batch : Fin b → Fin 4 → Fin m) (hcover : ∀ i : Fin m, ∃ k r, batch k r = i)
    (hrank : ∀ k : Fin b,
      (fourNodeMatrix (maskQuadtree p α s (fun t ↦ N (batch k t)) a)).rank = 32)
    (i : Fin m) :
    recoverQuadtree (maskQuadtree p α s N a) batch hcover i = some (N i) := by
  classical
  simp only [recoverQuadtree]
  set k := (hcover i).choose
  set r := (hcover i).choose_spec.choose
  have hkr : batch k r = i := (hcover i).choose_spec.choose_spec
  have hsub : (fun t ↦ maskQuadtree p α s N a (batch k t)) =
      maskQuadtree p α s (fun t ↦ N (batch k t)) a := rfl
  rw [hsub, recoverFourNodes_eq_some α s (fun t ↦ N (batch k t)) a (hrank k)]
  simp [hkr]

/-- Exact integer recovery of `N_i` when all coordinates are strictly below `p`
(`main.tex:348`). -/
theorem recoverQuadtree_exact_nat {m b p : ℕ} [Fact (Nat.Prime p)] (α s : ZMod p)
    (N : Quadtree m ℕ) (hbound : ∀ i j, ((N i).vertex j).x < p ∧ ((N i).vertex j).y < p)
    (a : Fin 4 → Fin 6 → ZMod p)
    (batch : Fin b → Fin 4 → Fin m) (hcover : ∀ i : Fin m, ∃ k r, batch k r = i)
    (hrank : ∀ k : Fin b,
      (fourNodeMatrix (maskQuadtree p α s (fun t ↦ (N (batch k t)).map Nat.cast) a)).rank = 32)
    (i : Fin m) :
    (recoverQuadtree (maskQuadtree p α s (fun t ↦ (N t).map Nat.cast) a) batch hcover i).map
        (fun Q ↦ Q.map ZMod.val) = some (N i) := by
  rw [recoverQuadtree_exact α s (fun t ↦ (N t).map Nat.cast) a batch hcover hrank i]
  simp only [Option.map_some]
  congr 1
  ext j
  · simp only [Quadrant.map_vertex, Point.map_x, ZMod.val_natCast,
      Nat.mod_eq_of_lt (hbound i j).1]
  · simp only [Quadrant.map_vertex, Point.map_y, ZMod.val_natCast,
      Nat.mod_eq_of_lt (hbound i j).2]

/-- Once any two quadrants `Q₁, Q₂` with `x_{N1j} ≠ x_{N2j}` are recovered, the
adversary also recovers RS's secret scalar `s` (`main.tex:360`). -/
theorem recoverSecretScalar_eq {p : ℕ} [Fact (Nat.Prime p)] {α s : ZMod p} (hα : α ≠ 0)
    (Q₁ Q₂ : Quadrant (ZMod p)) (a : Fin 4 → Fin 6 → ZMod p) (j : Fin 4)
    (hx : (Q₁.vertex j).x ≠ (Q₂.vertex j).x) :
    ((maskQuadrant p α s Q₁ a j).e1 - (maskQuadrant p α s Q₂ a j).e1) *
      (α * ((Q₁.vertex j).x - (Q₂.vertex j).x))⁻¹ = s := by
  rw [en_sub_one]
  have hne : α * ((Q₁.vertex j).x - (Q₂.vertex j).x) ≠ 0 :=
    mul_ne_zero hα (sub_ne_zero.mpr hx)
  rw [mul_assoc s, mul_inv_cancel_right₀ hne]

/-- Once `s` and a single quadrant `Q₁` are recovered, the adversary recovers all
24 shared masks `a_{jh}` (`main.tex:360`). -/
theorem recoverMasks_eq {p : ℕ} [Fact (Nat.Prime p)] {α s : ZMod p} (hs : s ≠ 0)
    (Q₁ : Quadrant (ZMod p)) (a : Fin 4 → Fin 6 → ZMod p) (j : Fin 4) :
    let e := maskQuadrant p α s Q₁ a j
    let v := Q₁.vertex j
    let v' := Q₁.vertex (j + 1)
    s⁻¹ * e.e1 - v.x * α = a j 0 ∧
    s⁻¹ * e.e2 - v.y * α = a j 1 ∧
    s⁻¹ * e.e3 - v'.x * α = a j 2 ∧
    s⁻¹ * e.e4 - v'.y * α = a j 3 ∧
    s⁻¹ * e.e5 - v.x * v'.y * α = a j 4 ∧
    s⁻¹ * e.e6 - v'.x * v.y * α = a j 5 := by
  intro e v v'
  simp only [e, v, v', maskQuadrant_e1, maskQuadrant_e2, maskQuadrant_e3, maskQuadrant_e4,
    maskQuadrant_e5, maskQuadrant_e6]
  have hinv : s⁻¹ * s = 1 := inv_mul_cancel₀ hs
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [← mul_assoc, hinv, one_mul]; ring)

/-! ### Formal Refutation of Claim 1 (`claim:rs-spatial`, `main.tex:132–135`) -/

/-- Valid 4-child quadtree subdivisions over `ZMod p` (with nonzero sub-intervals). -/
@[ext]
structure ValidSubdivision (p : ℕ) where
  /-- Outer left `x₀`. -/
  x₀ : ZMod p
  /-- Split `x₁`. -/
  x₁ : ZMod p
  /-- Outer right `x₂`. -/
  x₂ : ZMod p
  /-- Outer bottom `y₀`. -/
  y₀ : ZMod p
  /-- Split `y₁`. -/
  y₁ : ZMod p
  /-- Outer top `y₂`. -/
  y₂ : ZMod p
  /-- Non-degenerate left width. -/
  hx01 : x₀ ≠ x₁
  /-- Non-degenerate right width. -/
  hx12 : x₁ ≠ x₂
  /-- Non-degenerate bottom height. -/
  hy01 : y₀ ≠ y₁
  /-- Non-degenerate top height. -/
  hy12 : y₁ ≠ y₂
deriving DecidableEq

/-- The 4-node quadtree associated with a `ValidSubdivision`. -/
@[expose] def ValidSubdivision.toQuadtree {p : ℕ} (S : ValidSubdivision p) :
    Quadtree 4 (ZMod p) :=
  subdivideRect S.x₀ S.x₁ S.x₂ S.y₀ S.y₁ S.y₂

/-- Different `ValidSubdivision` parameter tuples produce distinct 4-node
quadtrees. -/
theorem ValidSubdivision.toQuadtree_injective {p : ℕ} :
    Function.Injective (ValidSubdivision.toQuadtree (p := p)) := by
  intro S₁ S₂ h
  have h00 := congrArg (fun Qs : Quadtree 4 (ZMod p) ↦ (Qs 0).vertex 0) h
  have h02 := congrArg (fun Qs : Quadtree 4 (ZMod p) ↦ (Qs 0).vertex 2) h
  have h22 := congrArg (fun Qs : Quadtree 4 (ZMod p) ↦ (Qs 2).vertex 2) h
  simp only [ValidSubdivision.toQuadtree, subdivideRect_0, subdivideRect_2, axisRect_vertex_0,
    axisRect_vertex_2] at h00 h02 h22
  ext
  · exact congrArg Point.x h00
  · exact congrArg Point.x h02
  · exact congrArg Point.x h22
  · exact congrArg Point.y h00
  · exact congrArg Point.y h02
  · exact congrArg Point.y h22

/-- Step 1 of original TRACE (`main.tex:208–233`) modeled as a `Cslib`
private-key encryption scheme over 4-child quadtree subdivisions, with uniform
secret `s ∈ (ZMod p)ˣ` and arbitrary (even full-field uniform!) 24 shared masks
`a ∈ (Fin 4 → Fin 6 → ZMod p)`. -/
noncomputable def traceQuadtreeScheme (p : ℕ) [Fact (Nat.Prime p)] (α : ZMod p) (hα : α ≠ 0) :
    EncScheme (ValidSubdivision p) ((ZMod p)ˣ × (Fin 4 → Fin 6 → ZMod p))
      (Fin 4 → Fin 4 → MaskedVertex p) := by
  classical
  let enc : ((ZMod p)ˣ × (Fin 4 → Fin 6 → ZMod p)) → ValidSubdivision p →
      (Fin 4 → Fin 4 → MaskedVertex p) :=
    fun k S ↦ maskQuadtree p α (k.1 : ZMod p) S.toQuadtree k.2
  have hinj : ∀ k, Function.Injective (enc k) := by
    intro k S₁ S₂ heq
    have hsα : (k.1 : ZMod p) * α ≠ 0 := mul_ne_zero k.1.ne_zero hα
    have hrank₁ := fourNodeMatrix_rank_eq_32_of_quadtreeChildren hsα
      S₁.hx01 S₁.hx12 S₁.hy01 S₁.hy12 k.2
    have hrank₂ := fourNodeMatrix_rank_eq_32_of_quadtreeChildren hsα
      S₂.hx01 S₂.hx12 S₂.hy01 S₂.hy12 k.2
    have hrec₁ := recoverFourNodes_eq_some α (k.1 : ZMod p) S₁.toQuadtree k.2 hrank₁
    have hrec₂ := recoverFourNodes_eq_some α (k.1 : ZMod p) S₂.toQuadtree k.2 hrank₂
    have hqt : S₁.toQuadtree = S₂.toQuadtree := by
      have : some S₁.toQuadtree = some S₂.toQuadtree := by
        rw [← hrec₁, ← hrec₂]
        exact congrArg recoverFourNodes heq
      exact Option.some.inj this
    exact ValidSubdivision.toQuadtree_injective hqt
  -- Wait: if ValidSubdivision p is empty (e.g. p = 2? No, p = 2 has x₀=0, x₁=1, x₂=0!),
  -- ValidSubdivision p is ALWAYS nonempty!
  have hne : Nonempty (ValidSubdivision p) :=
    ⟨⟨0, 1, 0, 0, 1, 0, zero_ne_one, one_ne_zero, zero_ne_one, one_ne_zero⟩⟩
  exact EncScheme.ofPure
    (uniformOfFintype ((ZMod p)ˣ × (Fin 4 → Fin 6 → ZMod p)))
    enc
    (fun k c ↦ Function.invFun (enc k) c)
    (fun k ↦ Function.leftInverse_invFun (hinj k))

/-- Disjoint ciphertext supports for Claim 1 (`claim:rs-spatial`): any two
distinct 4-child quadtree subdivisions `S₁ ≠ S₂` have completely disjoint
ciphertext supports in `traceQuadtreeScheme`, even with uniform full-field shared
masks `a_{jh} ∈ ZMod p`. -/
theorem claim1_refutation_disjoint_support {p : ℕ} [Fact (Nat.Prime p)] {α : ZMod p}
    (hα : α ≠ 0) {S₁ S₂ : ValidSubdivision p} (hne : S₁ ≠ S₂) :
    Disjoint ((traceQuadtreeScheme p α hα).ciphertextDist S₁).support
      ((traceQuadtreeScheme p α hα).ciphertextDist S₂).support := by
  rw [Set.disjoint_left]
  intro c hc₁ hc₂
  change c ∈ (PMF.bind _ _).support at hc₁ hc₂
  rw [PMF.mem_support_bind_iff] at hc₁ hc₂
  obtain ⟨k₁, _, hk₁⟩ := hc₁
  obtain ⟨k₂, _, hk₂⟩ := hc₂
  change c ∈ (PMF.pure (maskQuadtree p α (k₁.1 : ZMod p) S₁.toQuadtree k₁.2)).support at hk₁
  change c ∈ (PMF.pure (maskQuadtree p α (k₂.1 : ZMod p) S₂.toQuadtree k₂.2)).support at hk₂
  rw [PMF.mem_support_pure_iff] at hk₁ hk₂
  have hrank₁ := fourNodeMatrix_rank_eq_32_of_quadtreeChildren
    (mul_ne_zero k₁.1.ne_zero hα) S₁.hx01 S₁.hx12 S₁.hy01 S₁.hy12 k₁.2
  have hrank₂ := fourNodeMatrix_rank_eq_32_of_quadtreeChildren
    (mul_ne_zero k₂.1.ne_zero hα) S₂.hx01 S₂.hx12 S₂.hy01 S₂.hy12 k₂.2
  have hrec₁ := recoverFourNodes_eq_some α (k₁.1 : ZMod p) S₁.toQuadtree k₁.2 hrank₁
  have hrec₂ := recoverFourNodes_eq_some α (k₂.1 : ZMod p) S₂.toQuadtree k₂.2 hrank₂
  rw [← hk₁] at hrec₁
  rw [← hk₂] at hrec₂
  have hqt : S₁.toQuadtree = S₂.toQuadtree := Option.some.inj (hrec₁.symm.trans hrec₂)
  exact hne (ValidSubdivision.toQuadtree_injective hqt)

/-- Maximal statistical distance `1` between any two distinct 4-child quadtree
subdivisions under original TRACE Step 1 masking (refuting Claim 1). -/
theorem claim1_refutation_dist_eq_one {p : ℕ} [Fact (Nat.Prime p)] {α : ZMod p}
    (hα : α ≠ 0) {S₁ S₂ : ValidSubdivision p} (hne : S₁ ≠ S₂) :
    dist ((traceQuadtreeScheme p α hα).ciphertextDist S₁)
      ((traceQuadtreeScheme p α hα).ciphertextDist S₂) = 1 :=
  dist_eq_one_of_disjoint_support (claim1_refutation_disjoint_support hα hne)

/-- Formal refutation of Claim 1 (`claim:rs-spatial`, `main.tex:132–135`):
original TRACE Step 1 quadtree masking is neither perfectly secret nor
ciphertext-indistinguishable for any prime `p` and nonzero `α`. -/
theorem claim1_refutation_not_perfectlySecret {p : ℕ} [Fact (Nat.Prime p)] {α : ZMod p}
    (hα : α ≠ 0) :
    ¬ (traceQuadtreeScheme p α hα).PerfectlySecret ∧
    ¬ (traceQuadtreeScheme p α hα).CiphertextIndist := by
  let S₁ : ValidSubdivision p :=
    ⟨0, 1, 0, 0, 1, 0, zero_ne_one, one_ne_zero, zero_ne_one, one_ne_zero⟩
  let S₂ : ValidSubdivision p :=
    ⟨1, 0, 1, 0, 1, 0, one_ne_zero, zero_ne_one, zero_ne_one, one_ne_zero⟩
  have hne : S₁ ≠ S₂ := by
    intro h
    have hx := congrArg ValidSubdivision.x₀ h
    exact zero_ne_one hx
  have hdist : dist ((traceQuadtreeScheme p α hα).ciphertextDist S₁)
      ((traceQuadtreeScheme p α hα).ciphertextDist S₂) = 1 :=
    claim1_refutation_dist_eq_one hα hne
  have hnci : ¬ (traceQuadtreeScheme p α hα).CiphertextIndist := by
    intro hci
    rw [hci S₁ S₂, dist_self] at hdist
    exact zero_ne_one hdist
  exact ⟨fun hps ↦ hnci ((EncScheme.perfectlySecret_iff_ciphertextIndist _).mp hps), hnci⟩

end Papers.arxiv_2111_05238

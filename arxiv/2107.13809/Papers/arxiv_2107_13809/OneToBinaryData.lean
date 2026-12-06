module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Barsukov, Mamadou Moustapha Kanté,
   "Generalisations of Matrix Partitions : Complexity and Obstructions", arXiv:2107.13809,
   https://arxiv.org/abs/2107.13809, DOI: https://doi.org/10.1016/j.tcs.2024.114652. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_13809.OneToBinary

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bulín-Style Tuple-Substitution Schemes and Proposition 5.9 (Section 5.3, Part 2)

This module formalizes the second half of Section 5.3 (`mpartition_arxiv.tex:734-826`) of Barsukov
and Kanté (`arXiv:2107.13809`), showing why Bulín-style tuple-substitution gadget reductions from
ternary `⋆`-structures `H_3` to `⋆`-graphs `H_2` satisfying Conditions 1--5 reduce `MP_⋆(H_2)` back
only to `MP_∅^{\tilde{σ}}(H_3)` rather than to `MP_⋆^{\tilde{σ}}(H_3)`:

* `BulinData`, `BulinData.gadgetGraph`, `BulinData.toGraph`, `BulinData.cond4_inter_gadget_zero`,
  and `BulinGadgetScheme`: tuple-substitution constructions `H_3 ↦ H_2` replacing each triple
  `R^{H_3}(x_0, x_1, x_2) = v` by a copy of `T^v` intersecting `H_3` on `{x_0, x_1, x_2}` and
  pairwise disjoint on `H_2 \ H_3`, satisfying Conditions 1--5 (`mpartition_arxiv.tex:758-773`);
* `BulinGadgetScheme.eqRel` and `cl_a_atot` (Claim 5.8 / `cl:a_atot`, `mpartition_arxiv.tex:796`):
  every `eq`-component `A_a` of `A \ A_3` (together with its adjacent `A_3`-vertices) maps under
  any homomorphism `h : A_a → H_2` into a single tuple gadget `T^v_{x_0 x_1 x_2}`;
* `prop_twotoincomplete` (Proposition 5.9 / `prop:twotoincomplete`, `mpartition_arxiv.tex:779`):
  for every nontrivial ternary `⋆`-structure `H_3`, `MP_⋆^{\tilde{σ}}(H_3) ≤_P MP_⋆(H_2)` and
  `MP_⋆(H_2) ≤_P MP_∅^{\tilde{σ}}(H_3)`.

An explicit unconditional non-vacuity witness inhabiting `BulinGadgetScheme` on a nontrivial
three-vertex ternary `⋆`-structure is constructed in `OneToBinaryWitness.lean`.
-/

public section

namespace Papers.arxiv_2107_13809

open Function PaperLib Cslib.Complexity Turing.MultiTapeTM

/-- Encode a triple `t : Fin 3 → Fin n` as `t 0 * n^2 + t 1 * n + t 2 : Fin (n^3)`. -/
@[expose] def encodeTriple3 {n : ℕ} (t : Fin 3 → Fin n) : Fin (n ^ 3) :=
  ⟨(t 0).1 * n ^ 2 + (t 1).1 * n + (t 2).1, by
    have h0 : (t 0).1 + 1 ≤ n := (t 0).2
    have h1 : (t 1).1 + 1 ≤ n := (t 1).2
    have h2 : (t 2).1 + 1 ≤ n := (t 2).2
    have hstep1 : (t 0).1 * n ^ 2 + n ^ 2 ≤ n ^ 3 := by
      calc (t 0).1 * n ^ 2 + n ^ 2 = ((t 0).1 + 1) * n ^ 2 := by ring
        _ ≤ n * n ^ 2 := Nat.mul_le_mul_right _ h0
        _ = n ^ 3 := by ring
    have hstep2 : (t 1).1 * n + n ≤ n ^ 2 := by
      calc (t 1).1 * n + n = ((t 1).1 + 1) * n := by ring
        _ ≤ n * n := Nat.mul_le_mul_right _ h1
        _ = n ^ 2 := by ring
    omega⟩

/-- Decode `idx : Fin (n^3)` into the unique triple `t : Fin 3 → Fin n`. -/
@[expose] def decodeTriple3 {n : ℕ} (idx : Fin (n ^ 3)) : Fin 3 → Fin n :=
  have hn : 0 < n := by
    by_contra h0
    have : n = 0 := by omega
    subst this
    exact Nat.not_lt_zero idx.1 idx.2
  fun s ↦ match s with
    | 0 => ⟨idx.1 / n ^ 2, (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by
        have := idx.2; convert this using 1; ring)⟩
    | 1 => ⟨(idx.1 / n) % n, Nat.mod_lt _ hn⟩
    | 2 => ⟨idx.1 % n, Nat.mod_lt _ hn⟩

@[simp] theorem decodeTriple3_encodeTriple3 {n : ℕ} (t : Fin 3 → Fin n) :
    decodeTriple3 (encodeTriple3 t) = t := by
  have hn : 0 < n := Nat.zero_lt_of_lt (t 0).2
  have hn2 : 0 < n ^ 2 := by positivity
  have hrem2 : (t 1).1 * n + (t 2).1 < n ^ 2 := by
    have h1 : ((t 1).1 + 1) * n ≤ n * n := Nat.mul_le_mul_right n (t 1).2
    have h2 := (t 2).2
    nlinarith
  have h0 : ((t 0).1 * n ^ 2 + (t 1).1 * n + (t 2).1) / n ^ 2 = (t 0).1 := by
    have hrw : (t 0).1 * n ^ 2 + (t 1).1 * n + (t 2).1 =
        n ^ 2 * (t 0).1 + ((t 1).1 * n + (t 2).1) := by ring
    rw [hrw, Nat.mul_add_div hn2, Nat.div_eq_of_lt hrem2, add_zero]
  have hdiv1 : ((t 0).1 * n ^ 2 + (t 1).1 * n + (t 2).1) / n = (t 0).1 * n + (t 1).1 := by
    have hrw : (t 0).1 * n ^ 2 + (t 1).1 * n + (t 2).1 =
        n * ((t 0).1 * n + (t 1).1) + (t 2).1 := by ring
    rw [hrw, Nat.mul_add_div hn, Nat.div_eq_of_lt (t 2).2, add_zero]
  have h1 : (((t 0).1 * n ^ 2 + (t 1).1 * n + (t 2).1) / n) % n = (t 1).1 := by
    rw [hdiv1, mul_comm (t 0).1 n, Nat.mul_add_mod, Nat.mod_eq_of_lt (t 1).2]
  have h2 : ((t 0).1 * n ^ 2 + (t 1).1 * n + (t 2).1) % n = (t 2).1 := by
    have hrw : (t 0).1 * n ^ 2 + (t 1).1 * n + (t 2).1 =
        n * ((t 0).1 * n + (t 1).1) + (t 2).1 := by ring
    rw [hrw, Nat.mul_add_mod, Nat.mod_eq_of_lt (t 2).2]
  funext s
  match s with
  | 0 => exact Fin.ext h0
  | 1 => exact Fin.ext h1
  | 2 => exact Fin.ext h2

@[simp] theorem encodeTriple3_decodeTriple3 {n : ℕ} (idx : Fin (n ^ 3)) :
    encodeTriple3 (decodeTriple3 idx) = idx := by
  have hn : 0 < n := by
    by_contra h0
    have hz : n = 0 := by omega
    subst hz
    have hlt : idx.1 < 0 ^ 3 := idx.2
    omega
  ext
  dsimp [encodeTriple3, decodeTriple3]
  have hd1 := Nat.div_add_mod idx.1 n
  have hd2 := Nat.div_add_mod (idx.1 / n) n
  have hdiv2 : idx.1 / n ^ 2 = (idx.1 / n) / n := by rw [sq, Nat.div_div_eq_div_mul]
  rw [hdiv2]
  nlinarith

/-- Underlying combinatorial data of a Bulín-style tuple-substitution construction replacing each
ternary tuple `R^{H_3}(x_0, x_1, x_2) = v` by a copy of a `⋆`-graph template `T^v` with `3`
designated port vertices `{0, 1, 2}` (identified with `x_0, x_1, x_2 ∈ H_3`) and `numInt` fresh
internal vertices (`mpartition_arxiv.tex:737-755`). -/
structure BulinData where
  /-- Number of internal (non-`H_3`) vertices in each tuple gadget `T^v_{x_0 x_1 x_2}`. -/
  numInt : ℕ
  /-- Positivity of `numInt`. -/
  numInt_pos : 0 < numInt
  /-- Base-to-base edge label on `H_3 ⊆ H_2`. -/
  baseEdge : PosetStar
  /-- Internal-to-internal edge label `E^{T^v}(j₁, j₂)`. -/
  intEdge : PosetStar → Fin numInt → Fin numInt → PosetStar
  /-- At most one incident port `p ∈ {0, 1, 2}` for each internal vertex `j` (as in subdivided
  `3`-leaf stars, `mpartition_arxiv.tex:753-755`). -/
  portOf : Fin numInt → Option (Fin 3)
  /-- Internal-to-port edge label `E^{T^v}(j, p)` when `portOf j = some p` (`.zero` otherwise). -/
  intToPort : PosetStar → Fin numInt → PosetStar
  /-- Port-to-internal edge label `E^{T^v}(p, j)` when `portOf j = some p` (`.zero` otherwise). -/
  portToInt : PosetStar → Fin numInt → PosetStar
  /-- Internal-internal edges are `≥ .zero` in `PosetStar` (compatible with Condition 4). -/
  zero_le_intEdge : ∀ v j₁ j₂, (.zero : PosetStar) ≤ intEdge v j₁ j₂
  /-- Internal-to-port edges are `≥ .zero` in `PosetStar`. -/
  zero_le_intToPort : ∀ v j, (.zero : PosetStar) ≤ intToPort v j
  /-- Port-to-internal edges are `≥ .zero` in `PosetStar`. -/
  zero_le_portToInt : ∀ v j, (.zero : PosetStar) ≤ portToInt v j
  /-- Internal gadget vertices are loopless (`E^{T^v}(j, j) = 0`), incomparable with `baseEdge`. -/
  intEdge_self : ∀ v j, intEdge v j j = .zero
  /-- `baseEdge` is incomparable with `.zero` (separating base vertices from internal vertices). -/
  baseEdge_incomp_zero : ¬ baseEdge ≤ .zero ∧ ¬ (.zero : PosetStar) ≤ baseEdge

namespace BulinData

/-- Standalone tuple gadget `T^v` (`v ∈ {0, 1, ⋆}`) on `Fin (3 + D.numInt)`, with ports `0, 1, 2`
and internal vertices `3 + j` (`j : Fin D.numInt`; `mpartition_arxiv.tex:739-743`). -/
@[expose] def gadgetGraph (D : BulinData) (v : PosetStar) :
    FinRelStruct FinSignature.dirGraphSig PosetStar where
  numVerts := 3 + D.numInt
  struct :=
    { interp := fun _ t ↦
        let x := t 0
        let y := t 1
        if hx : x.1 < 3 then
          if hy : y.1 < 3 then D.baseEdge
          else
            let j : Fin D.numInt := ⟨y.1 - 3, by omega⟩
            if D.portOf j = some ⟨x.1, hx⟩ then D.portToInt v j else .zero
        else
          let jx : Fin D.numInt := ⟨x.1 - 3, by omega⟩
          if hy : y.1 < 3 then
            if D.portOf jx = some ⟨y.1, hy⟩ then D.intToPort v jx else .zero
          else
            let jy : Fin D.numInt := ⟨y.1 - 3, by omega⟩
            D.intEdge v jx jy }

/-- Whether a vertex of `D.gadgetGraph v` is one of the three port vertices `{0, 1, 2}`. -/
@[expose] def isGadgetPort {D : BulinData} {v : PosetStar}
    (u : Fin (D.gadgetGraph v).numVerts) : Prop :=
  u.1 < 3

@[simp] theorem gadgetGraph_numVerts (D : BulinData) (v : PosetStar) :
    (D.gadgetGraph v).numVerts = 3 + D.numInt := rfl

@[simp] theorem isGadgetPort_iff {D : BulinData} {v : PosetStar}
    (u : Fin (D.gadgetGraph v).numVerts) : isGadgetPort u ↔ u.1 < 3 := .rfl

theorem gadgetGraph_interp (D : BulinData) (v : PosetStar) (r : Fin 1)
    (t : Fin 2 → Fin (D.gadgetGraph v).numVerts) :
    (D.gadgetGraph v).struct.interp r t =
      if hx : (t 0).1 < 3 then
        if hy : (t 1).1 < 3 then D.baseEdge
        else
          let j : Fin D.numInt :=
            ⟨(t 1).1 - 3, Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp hy) (t 1).2⟩
          if D.portOf j = some ⟨(t 0).1, hx⟩ then D.portToInt v j else .zero
      else
        let jx : Fin D.numInt :=
          ⟨(t 0).1 - 3, Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp hx) (t 0).2⟩
        if hy : (t 1).1 < 3 then
          if D.portOf jx = some ⟨(t 1).1, hy⟩ then D.intToPort v jx else .zero
        else
          let jy : Fin D.numInt :=
            ⟨(t 1).1 - 3, Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp hy) (t 1).2⟩
          D.intEdge v jx jy := rfl

@[simp] theorem gadgetGraph_interp_port_port (D : BulinData) (v : PosetStar)
    (r : Fin 1) {x y : Fin (D.gadgetGraph v).numVerts} (hx : x.1 < 3) (hy : y.1 < 3) :
    (D.gadgetGraph v).struct.interp r ![x, y] = D.baseEdge := by
  simp only [gadgetGraph_interp, Matrix.cons_val_zero, Matrix.cons_val_one, hx, hy, ↓reduceDIte]

@[simp] theorem gadgetGraph_interp_port_int (D : BulinData) (v : PosetStar)
    (r : Fin 1) {x y : Fin (D.gadgetGraph v).numVerts} (hx : x.1 < 3) (hy : ¬ y.1 < 3) :
    (D.gadgetGraph v).struct.interp r ![x, y] =
      if D.portOf ⟨y.1 - 3, Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp hy) y.2⟩ =
        some ⟨x.1, hx⟩ then
        D.portToInt v ⟨y.1 - 3, Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp hy) y.2⟩
      else .zero := by
  simp only [gadgetGraph_interp, Matrix.cons_val_zero, Matrix.cons_val_one, hx, hy, ↓reduceDIte]
  rfl

@[simp] theorem gadgetGraph_interp_int_port (D : BulinData) (v : PosetStar)
    (r : Fin 1) {x y : Fin (D.gadgetGraph v).numVerts} (hx : ¬ x.1 < 3) (hy : y.1 < 3) :
    (D.gadgetGraph v).struct.interp r ![x, y] =
      if D.portOf ⟨x.1 - 3, Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp hx) x.2⟩ =
        some ⟨y.1, hy⟩ then
        D.intToPort v ⟨x.1 - 3, Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp hx) x.2⟩
      else .zero := by
  simp only [gadgetGraph_interp, Matrix.cons_val_zero, Matrix.cons_val_one, hx, hy, ↓reduceDIte]
  rfl

@[simp] theorem gadgetGraph_interp_int_int (D : BulinData) (v : PosetStar)
    (r : Fin 1) {x y : Fin (D.gadgetGraph v).numVerts} (hx : ¬ x.1 < 3) (hy : ¬ y.1 < 3) :
    (D.gadgetGraph v).struct.interp r ![x, y] =
      D.intEdge v ⟨x.1 - 3, Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp hx) x.2⟩
        ⟨y.1 - 3, Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp hy) y.2⟩ := by
  simp only [gadgetGraph_interp, Matrix.cons_val_zero, Matrix.cons_val_one, hx, hy, ↓reduceDIte]

/-- The `⋆`-graph `H_2 = D.toGraph H_3` obtained from a ternary `⋆`-structure `H_3` by taking
domain `H_3 ⊔ ⨆_{t ∈ H_3^3} Fin D.numInt` and substituting each triple `t` of value `v = R^{H_3}(t)`
by a copy `T^v_t` (`mpartition_arxiv.tex:737-751`). -/
@[expose] def toGraph (D : BulinData) (H₃ : FinRelStruct ternarySig PosetStar) :
    FinRelStruct FinSignature.dirGraphSig PosetStar where
  numVerts := H₃.numVerts + H₃.numVerts ^ 3 * D.numInt
  struct :=
    { interp := fun _ u ↦
        let n := H₃.numVerts
        let hk := D.numInt_pos
        let x := u 0
        let y := u 1
        if hx : x.1 < n then
          if hy : y.1 < n then D.baseEdge
          else
            let idxY : Fin (n ^ 3) := ⟨(y.1 - n) / D.numInt,
              (Nat.div_lt_iff_lt_mul hk).mpr
                (by have hy2 : y.1 < n + n ^ 3 * D.numInt := y.2; omega)⟩
            let jy : Fin D.numInt := ⟨(y.1 - n) % D.numInt, Nat.mod_lt _ hk⟩
            let ty := decodeTriple3 idxY
            match D.portOf jy with
            | some p => if ty p = ⟨x.1, hx⟩ then D.portToInt (H₃.struct.interp 0 ty) jy else .zero
            | none => .zero
        else
          let idxX : Fin (n ^ 3) := ⟨(x.1 - n) / D.numInt,
            (Nat.div_lt_iff_lt_mul hk).mpr
              (by have hx2 : x.1 < n + n ^ 3 * D.numInt := x.2; omega)⟩
          let jx : Fin D.numInt := ⟨(x.1 - n) % D.numInt, Nat.mod_lt _ hk⟩
          let tx := decodeTriple3 idxX
          if hy : y.1 < n then
            match D.portOf jx with
            | some p => if tx p = ⟨y.1, hy⟩ then D.intToPort (H₃.struct.interp 0 tx) jx else .zero
            | none => .zero
          else
            let idxY : Fin (n ^ 3) := ⟨(y.1 - n) / D.numInt,
              (Nat.div_lt_iff_lt_mul hk).mpr
                (by have hy2 : y.1 < n + n ^ 3 * D.numInt := y.2; omega)⟩
            let jy : Fin D.numInt := ⟨(y.1 - n) % D.numInt, Nat.mod_lt _ hk⟩
            if idxX = idxY then D.intEdge (H₃.struct.interp 0 tx) jx jy else .zero }

/-- Predicate `x ∈ H_3 ⊆ H_2` identifying base vertices of `D.toGraph H_3`. -/
@[expose] def isBase (D : BulinData) (H₃ : FinRelStruct ternarySig PosetStar)
    (u : Fin (D.toGraph H₃).numVerts) : Prop :=
  u.1 < H₃.numVerts

instance instDecidableIsBase (D : BulinData) (H₃ : FinRelStruct ternarySig PosetStar)
    (u : Fin (D.toGraph H₃).numVerts) : Decidable (D.isBase H₃ u) :=
  Nat.decLt u.1 H₃.numVerts

/-- Embed a base vertex `x ∈ H_3` into `D.toGraph H_3`. -/
@[expose] def baseVert (D : BulinData) (H₃ : FinRelStruct ternarySig PosetStar)
    (x : Fin H₃.numVerts) : Fin (D.toGraph H₃).numVerts :=
  ⟨x.1, by dsimp [toGraph]; omega⟩

/-- Embed internal vertex `j` of tuple gadget `T^v_t` into `D.toGraph H_3`. -/
@[expose] def intVert (D : BulinData) (H₃ : FinRelStruct ternarySig PosetStar)
    (t : Fin 3 → Fin H₃.numVerts) (j : Fin D.numInt) : Fin (D.toGraph H₃).numVerts :=
  ⟨H₃.numVerts + (encodeTriple3 t).1 * D.numInt + j.1, by
    have ht : ((encodeTriple3 t).1 + 1) * D.numInt ≤ H₃.numVerts ^ 3 * D.numInt :=
      Nat.mul_le_mul_right _ (encodeTriple3 t).2
    have hj := j.2
    dsimp [toGraph]; linarith⟩

/-- Owning tuple `t ∈ H_3^3` of an internal vertex `w ∈ H_2 \ H_3`. -/
@[expose] def intTriple (D : BulinData) (H₃ : FinRelStruct ternarySig PosetStar)
    (w : Fin (D.toGraph H₃).numVerts) (hw : ¬ D.isBase H₃ w) : Fin 3 → Fin H₃.numVerts :=
  decodeTriple3 ⟨(w.1 - H₃.numVerts) / D.numInt,
    (Nat.div_lt_iff_lt_mul D.numInt_pos).mpr (by dsimp [isBase, toGraph] at *; omega)⟩

/-- Local offset `j ∈ Fin D.numInt` of an internal vertex `w ∈ H_2 \ H_3`. -/
@[expose] def intOffset (D : BulinData) (H₃ : FinRelStruct ternarySig PosetStar)
    (w : Fin (D.toGraph H₃).numVerts) : Fin D.numInt :=
  ⟨(w.1 - H₃.numVerts) % D.numInt, Nat.mod_lt _ D.numInt_pos⟩

/-- Membership `u ∈ T^v_t ⊆ H_2`: either `u = baseVert (t p)` for some `p ∈ Fin 3`, or `u` is an
internal vertex with owning tuple `t` (`mpartition_arxiv.tex:739-748`). -/
@[expose] def memTupleGadget (D : BulinData) (H₃ : FinRelStruct ternarySig PosetStar)
    (t : Fin 3 → Fin H₃.numVerts) (u : Fin (D.toGraph H₃).numVerts) : Prop :=
  if hu : D.isBase H₃ u then ∃ p : Fin 3, t p = ⟨u.1, hu⟩
  else D.intTriple H₃ u hu = t

@[simp] theorem toGraph_numVerts (D : BulinData) (H₃ : FinRelStruct ternarySig PosetStar) :
    (D.toGraph H₃).numVerts = H₃.numVerts + H₃.numVerts ^ 3 * D.numInt := rfl

@[simp] theorem isBase_iff (D : BulinData) (H₃ : FinRelStruct ternarySig PosetStar)
    (u : Fin (D.toGraph H₃).numVerts) : D.isBase H₃ u ↔ u.1 < H₃.numVerts := .rfl

@[simp] theorem baseVert_val (D : BulinData) (H₃ : FinRelStruct ternarySig PosetStar)
    (x : Fin H₃.numVerts) : (D.baseVert H₃ x).1 = x.1 := rfl

theorem isBase_baseVert (D : BulinData) (H₃ : FinRelStruct ternarySig PosetStar)
    (x : Fin H₃.numVerts) : D.isBase H₃ (D.baseVert H₃ x) := x.2

@[simp] theorem intVert_val (D : BulinData) (H₃ : FinRelStruct ternarySig PosetStar)
    (t : Fin 3 → Fin H₃.numVerts) (j : Fin D.numInt) :
    (D.intVert H₃ t j).1 = H₃.numVerts + (encodeTriple3 t).1 * D.numInt + j.1 := rfl

@[simp] theorem intOffset_val (D : BulinData) (H₃ : FinRelStruct ternarySig PosetStar)
    (w : Fin (D.toGraph H₃).numVerts) :
    (D.intOffset H₃ w).1 = (w.1 - H₃.numVerts) % D.numInt := rfl

theorem intTriple_eq (D : BulinData) (H₃ : FinRelStruct ternarySig PosetStar)
    (w : Fin (D.toGraph H₃).numVerts) (hw : ¬ D.isBase H₃ w) :
    D.intTriple H₃ w hw = decodeTriple3 ⟨(w.1 - H₃.numVerts) / D.numInt,
      (Nat.div_lt_iff_lt_mul D.numInt_pos).mpr (by dsimp [isBase, toGraph] at *; omega)⟩ := rfl

theorem memTupleGadget_iff (D : BulinData) (H₃ : FinRelStruct ternarySig PosetStar)
    (t : Fin 3 → Fin H₃.numVerts) (u : Fin (D.toGraph H₃).numVerts) :
    D.memTupleGadget H₃ t u ↔
      if hu : D.isBase H₃ u then ∃ p : Fin 3, t p = ⟨u.1, hu⟩
      else D.intTriple H₃ u hu = t := .rfl

theorem toGraph_interp (D : BulinData) (H₃ : FinRelStruct ternarySig PosetStar) (r : Fin 1)
    (u : Fin 2 → Fin (D.toGraph H₃).numVerts) :
    (D.toGraph H₃).struct.interp r u =
      if hx : (u 0).1 < H₃.numVerts then
        if hy : (u 1).1 < H₃.numVerts then D.baseEdge
        else
          let idxY : Fin (H₃.numVerts ^ 3) := ⟨((u 1).1 - H₃.numVerts) / D.numInt,
            (Nat.div_lt_iff_lt_mul D.numInt_pos).mpr
              (Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp hy) (u 1).2)⟩
          let jy : Fin D.numInt := ⟨((u 1).1 - H₃.numVerts) % D.numInt, Nat.mod_lt _ D.numInt_pos⟩
          let ty := decodeTriple3 idxY
          match D.portOf jy with
          | some p => if ty p = ⟨(u 0).1, hx⟩ then D.portToInt (H₃.struct.interp 0 ty) jy else .zero
          | none => .zero
      else
        let idxX : Fin (H₃.numVerts ^ 3) := ⟨((u 0).1 - H₃.numVerts) / D.numInt,
          (Nat.div_lt_iff_lt_mul D.numInt_pos).mpr
            (Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp hx) (u 0).2)⟩
        let jx : Fin D.numInt := ⟨((u 0).1 - H₃.numVerts) % D.numInt, Nat.mod_lt _ D.numInt_pos⟩
        let tx := decodeTriple3 idxX
        if hy : (u 1).1 < H₃.numVerts then
          match D.portOf jx with
          | some p => if tx p = ⟨(u 1).1, hy⟩ then D.intToPort (H₃.struct.interp 0 tx) jx else .zero
          | none => .zero
        else
          let idxY : Fin (H₃.numVerts ^ 3) := ⟨((u 1).1 - H₃.numVerts) / D.numInt,
            (Nat.div_lt_iff_lt_mul D.numInt_pos).mpr
              (Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp hy) (u 1).2)⟩
          let jy : Fin D.numInt := ⟨((u 1).1 - H₃.numVerts) % D.numInt, Nat.mod_lt _ D.numInt_pos⟩
          if idxX = idxY then D.intEdge (H₃.struct.interp 0 tx) jx jy else .zero := rfl

@[simp] theorem intVert_eq_self (D : BulinData) (H₃ : FinRelStruct ternarySig PosetStar)
    (w : Fin (D.toGraph H₃).numVerts) (hw : ¬ D.isBase H₃ w) :
    D.intVert H₃ (D.intTriple H₃ w hw) (D.intOffset H₃ w) = w := by
  ext
  simp only [intVert, intTriple, intOffset, encodeTriple3_decodeTriple3]
  have hd := Nat.div_add_mod (w.1 - H₃.numVerts) D.numInt
  rw [mul_comm] at hd
  dsimp [isBase] at hw
  omega

theorem not_isBase_intVert (D : BulinData) (H₃ : FinRelStruct ternarySig PosetStar)
    (t : Fin 3 → Fin H₃.numVerts) (j : Fin D.numInt) :
    ¬ D.isBase H₃ (D.intVert H₃ t j) := by
  dsimp [isBase, intVert]; omega

@[simp] theorem intTriple_intVert (D : BulinData) (H₃ : FinRelStruct ternarySig PosetStar)
    (t : Fin 3 → Fin H₃.numVerts) (j : Fin D.numInt) :
    D.intTriple H₃ (D.intVert H₃ t j) (D.not_isBase_intVert H₃ t j) = t := by
  have hsub : H₃.numVerts + (encodeTriple3 t).1 * D.numInt + j.1 - H₃.numVerts =
      D.numInt * (encodeTriple3 t).1 + j.1 := by
    rw [add_assoc, Nat.add_sub_cancel_left, mul_comm]
  have hdiv : (D.numInt * (encodeTriple3 t).1 + j.1) / D.numInt = (encodeTriple3 t).1 := by
    rw [Nat.mul_add_div D.numInt_pos, Nat.div_eq_of_lt j.2, add_zero]
  dsimp [intTriple, intVert]
  simp only [hsub, hdiv, Fin.eta, decodeTriple3_encodeTriple3]

@[simp] theorem intOffset_intVert (D : BulinData) (H₃ : FinRelStruct ternarySig PosetStar)
    (t : Fin 3 → Fin H₃.numVerts) (j : Fin D.numInt) :
    D.intOffset H₃ (D.intVert H₃ t j) = j := by
  ext
  have hsub : H₃.numVerts + (encodeTriple3 t).1 * D.numInt + j.1 - H₃.numVerts =
      D.numInt * (encodeTriple3 t).1 + j.1 := by
    rw [add_assoc, Nat.add_sub_cancel_left, mul_comm]
  dsimp [intOffset, intVert]
  rw [hsub, Nat.mul_add_mod, Nat.mod_eq_of_lt j.2]

/-- **Condition 4 (`mpartition_arxiv.tex:766`)**: for any two internal vertices `w, w' ∈ H_2 \ H_3`
belonging to distinct tuple gadgets `T^{v_1}_{t_1}` and `T^{v_2}_{t_2}`, `E^{H_2}(w, w') = 0`. -/
theorem cond4_inter_gadget_zero (D : BulinData) (H₃ : FinRelStruct ternarySig PosetStar)
    (w w' : Fin (D.toGraph H₃).numVerts) (hw : ¬ D.isBase H₃ w) (hw' : ¬ D.isBase H₃ w')
    (hne : D.intTriple H₃ w hw ≠ D.intTriple H₃ w' hw') :
    (D.toGraph H₃).struct.interp 0 ![w, w'] = .zero := by
  have hw0 : ¬ w.1 < H₃.numVerts := hw
  have hw'0 : ¬ w'.1 < H₃.numVerts := hw'
  have hidx : (⟨(w.1 - H₃.numVerts) / D.numInt, (Nat.div_lt_iff_lt_mul D.numInt_pos).mpr
        (Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp hw0) w.2)⟩ :
      Fin (H₃.numVerts ^ 3)) ≠
    ⟨(w'.1 - H₃.numVerts) / D.numInt, (Nat.div_lt_iff_lt_mul D.numInt_pos).mpr
        (Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp hw'0) w'.2)⟩ :=
    fun he ↦ hne (congrArg decodeTriple3 he)
  simp only [toGraph_interp, Matrix.cons_val_zero, Matrix.cons_val_one, hw0, hw'0, ↓reduceDIte,
    hidx, ↓reduceIte]

/-- `D.toGraph` is computable in polynomial time by a deterministic multi-tape Turing machine. -/
theorem computableInPolyTime_toGraph (D : BulinData) :
    ComputableInPolyTime D.toGraph (encStar ternarySig) (encStar FinSignature.dirGraphSig) := by
  let nOut (raw : ℕ × List (List PosetStar)) : ℕ := raw.1 + raw.1 ^ 3 * D.numInt
  let tripList (n idx : ℕ) : List ℕ := [idx / n ^ 2, (idx / n) % n, idx % n]
  let eval (_ : Fin 1) (raw : ℕ × List (List PosetStar)) (xs : List ℕ) : PosetStar :=
    let n := raw.1
    let x := xs.getD 0 0
    let y := xs.getD 1 0
    if x < n then
      if y < n then D.baseEdge
      else
        let idxY := (y - n) / D.numInt
        let jy : Fin D.numInt := ⟨(y - n) % D.numInt, Nat.mod_lt _ D.numInt_pos⟩
        let tY := tripList n idxY
        match D.portOf jy with
        | some p =>
          if tY.getD p.1 0 == x then D.portToInt (rawLookup .zero 0 3 raw tY) jy else .zero
        | none => .zero
    else
      let idxX := (x - n) / D.numInt
      let jx : Fin D.numInt := ⟨(x - n) % D.numInt, Nat.mod_lt _ D.numInt_pos⟩
      let tX := tripList n idxX
      if y < n then
        match D.portOf jx with
        | some p =>
          if tX.getD p.1 0 == y then D.intToPort (rawLookup .zero 0 3 raw tX) jx else .zero
        | none => .zero
      else
        let idxY := (y - n) / D.numInt
        let jy : Fin D.numInt := ⟨(y - n) % D.numInt, Nat.mod_lt _ D.numInt_pos⟩
        if idxX == idxY then D.intEdge (rawLookup .zero 0 3 raw tX) jx jy else .zero
  have hnOut : ComputableInPolyTime nOut (encRaw encPosetStar) encUnary := by
    dsimp [nOut]; fun_prop
  refine computableInPolyTime_of_raw
    (computableInPolyTime_rawBuildStruct FinSignature.dirGraphSig hnOut (eval := eval) fun _ ↦ ?_)
    fun H₃ ↦ toRaw_eq_rawBuildStruct D.toGraph (fun X ↦ nOut (toRaw X))
      (fun r X xs ↦ eval r (toRaw X) xs) (fun _ ↦ rfl)
      (fun H₃ r (u : Fin 2 → Fin (D.toGraph H₃).numVerts) ↦ ?_) H₃
  · let InT := (ℕ × List (List PosetStar)) × List ℕ
    let encInT : InT ↪ List Bool := encPair (encRaw encPosetStar) (encList encUnary)
    have hp := ComputableInPolyTime.id' (encIn := encInT)
    have hn : ComputableInPolyTime (fun z : InT ↦ z.1.1) encInT encUnary := hp.fst'.fst'
    have hx : ComputableInPolyTime (fun z : InT ↦ z.2.getD 0 0) encInT encUnary :=
      ComputableInPolyTime.listGetDWithInput hp.snd' (ComputableInPolyTime.const 0) 0
    have hy : ComputableInPolyTime (fun z : InT ↦ z.2.getD 1 0) encInT encUnary :=
      ComputableInPolyTime.listGetDWithInput hp.snd' (ComputableInPolyTime.const 1) 0
    have hdivK : ∀ {f : InT → ℕ}, ComputableInPolyTime f encInT encUnary →
        ComputableInPolyTime (fun z ↦ (f z - z.1.1) / D.numInt) encInT encUnary := fun hf ↦
      computableInPolyTime_unary_div.comp
        ((ComputableInPolyTime.unary_sub.comp (hf.prod hn)).prod
          (ComputableInPolyTime.const D.numInt))
    have hmodK : ∀ {f : InT → ℕ}, ComputableInPolyTime f encInT encUnary →
        ComputableInPolyTime (fun z ↦ (f z - z.1.1) % D.numInt) encInT encUnary := fun hf ↦
      computableInPolyTime_unary_mod.comp
        ((ComputableInPolyTime.unary_sub.comp (hf.prod hn)).prod
          (ComputableInPolyTime.const D.numInt))
    have htrip : ∀ {idx : InT → ℕ}, ComputableInPolyTime idx encInT encUnary →
        ComputableInPolyTime (fun z ↦ tripList z.1.1 (idx z)) encInT (encList encUnary) := by
      intro idx hidx
      have hn2 : ComputableInPolyTime (fun z : InT ↦ z.1.1 ^ 2) encInT encUnary :=
        (ComputableInPolyTime.unary_mul.comp (hn.prod hn)).of_enc_eq fun z ↦
          congrArg encUnary (sq z.1.1)
      have hc0 := computableInPolyTime_unary_div.comp (hidx.prod hn2)
      have hdn := computableInPolyTime_unary_div.comp (hidx.prod hn)
      have hc1 := computableInPolyTime_unary_mod.comp (hdn.prod hn)
      have hc2 := computableInPolyTime_unary_mod.comp (hidx.prod hn)
      exact ComputableInPolyTime.cons' hc0
        (ComputableInPolyTime.cons' hc1
          (ComputableInPolyTime.cons' hc2 (ComputableInPolyTime.const [])))
    have hidxX := hdivK hx
    have hidxY := hdivK hy
    have hmodX := hmodK hx
    have hmodY := hmodK hy
    have htX := htrip hidxX
    have htY := htrip hidxY
    have hvX := computableInPolyTime_rawLookup PosetStar.zero 0 3 hp.fst' htX
    have hvY := computableInPolyTime_rawLookup PosetStar.zero 0 3 hp.fst' htY
    have hfinBranch : ∀ (tbl : PosetStar → Fin D.numInt → PosetStar)
        {hv : InT → PosetStar} {hm : InT → ℕ} {ht : InT → List ℕ} {hb : InT → ℕ},
        ComputableInPolyTime hv encInT encPosetStar →
        ComputableInPolyTime hm encInT encUnary →
        ComputableInPolyTime ht encInT (encList encUnary) →
        ComputableInPolyTime hb encInT encUnary →
        ComputableInPolyTime (fun z : InT ↦
          let j : Fin D.numInt := ⟨hm z % D.numInt, Nat.mod_lt _ D.numInt_pos⟩
          match D.portOf j with
          | some p => if (ht z).getD p.1 0 == hb z then tbl (hv z) j else .zero
          | none => .zero) encInT encPosetStar := by
      intro tbl hv hm ht hb hvp hmp htp hbp
      have hfilt : ComputableInPolyTime (fun z : InT ↦
          ((List.finRange D.numInt).filter fun j ↦ hm z % D.numInt == j.1).map fun j ↦
            match D.portOf j with
            | some p => if (ht z).getD p.1 0 == hb z then tbl (hv z) j else .zero
            | none => .zero) encInT (encList encPosetStar) := by
        refine ComputableInPolyTime.mapFilterConst (List.finRange D.numInt)
          (fun j _ ↦ ComputableInPolyTime.unary_beq
            (computableInPolyTime_unary_mod.comp (hmp.prod (ComputableInPolyTime.const D.numInt)))
            (ComputableInPolyTime.const j.1))
          (fun j _ ↦ ?_)
        cases D.portOf j with
        | none => exact ComputableInPolyTime.const (encOut := encPosetStar) PosetStar.zero
        | some p =>
          refine ComputableInPolyTime.ite
            (ComputableInPolyTime.unary_beq
              (ComputableInPolyTime.listGetDWithInput htp (ComputableInPolyTime.const p.1) 0) hbp)
            ((ComputableInPolyTime.of_finite (fun v ↦ tbl v j)).comp hvp)
            (ComputableInPolyTime.const (encOut := encPosetStar) PosetStar.zero)
      have hhdS : ComputableInPolyTime (fun xs : List PosetStar ↦ xs.headD PosetStar.zero)
          (encList encPosetStar) encPosetStar := ComputableInPolyTime.headD PosetStar.zero
      refine (hhdS.comp hfilt).of_enc_eq fun z ↦
        congrArg encPosetStar ?_
      let j0 : Fin D.numInt := ⟨hm z % D.numInt, Nat.mod_lt _ D.numInt_pos⟩
      have hfl : ((List.finRange D.numInt).filter fun j ↦ hm z % D.numInt == j.1) = [j0] := by
        have hnd := List.nodup_finRange D.numInt
        have hmem : ∀ j : Fin D.numInt,
            j ∈ (List.finRange D.numInt).filter (fun j' ↦ hm z % D.numInt == j'.1) ↔ j = j0 := by
          intro j
          simp only [List.mem_filter, List.mem_finRange, true_and, beq_iff_eq, j0, Fin.ext_iff]
          exact eq_comm
        cases h : (List.finRange D.numInt).filter (fun j' ↦ hm z % D.numInt == j'.1) with
        | nil => exact absurd ((hmem j0).mpr rfl) (by simp [h])
        | cons a rest =>
          have ha : a = j0 := (hmem a).mp (by rw [h]; exact List.mem_cons_self)
          cases rest with
          | nil => exact congrArg (fun x ↦ [x]) ha
          | cons b tl =>
            have hb' : b = j0 :=
              (hmem b).mp (by rw [h]; exact List.mem_cons_of_mem a List.mem_cons_self)
            have hnd' := h ▸ hnd.filter (fun j' : Fin D.numInt ↦ hm z % D.numInt == j'.1)
            simp [ha, hb'] at hnd'
      dsimp only [Function.comp_apply]; rw [hfl]; simp only [List.map_cons, List.headD_cons]
      rfl
    have hbr_xy : ComputableInPolyTime (fun z : InT ↦
        let jy : Fin D.numInt := ⟨(z.2.getD 1 0 - z.1.1) % D.numInt, Nat.mod_lt _ D.numInt_pos⟩
        let tY := tripList z.1.1 ((z.2.getD 1 0 - z.1.1) / D.numInt)
        match D.portOf jy with
        | some p =>
          if tY.getD p.1 0 == z.2.getD 0 0 then D.portToInt (rawLookup .zero 0 3 z.1 tY) jy
          else .zero
        | none => .zero) encInT encPosetStar :=
      (hfinBranch D.portToInt hvY hmodY htY hx).of_enc_eq fun z ↦
        congrArg encPosetStar (by dsimp only [Function.comp_apply]; simp only [Nat.mod_mod])
    have hbr_yx : ComputableInPolyTime (fun z : InT ↦
        let jx : Fin D.numInt := ⟨(z.2.getD 0 0 - z.1.1) % D.numInt, Nat.mod_lt _ D.numInt_pos⟩
        let tX := tripList z.1.1 ((z.2.getD 0 0 - z.1.1) / D.numInt)
        match D.portOf jx with
        | some p =>
          if tX.getD p.1 0 == z.2.getD 1 0 then D.intToPort (rawLookup .zero 0 3 z.1 tX) jx
          else .zero
        | none => .zero) encInT encPosetStar :=
      (hfinBranch D.intToPort hvX hmodX htX hy).of_enc_eq fun z ↦
        congrArg encPosetStar (by dsimp only [Function.comp_apply]; simp only [Nat.mod_mod])
    have hbr_ii : ComputableInPolyTime (fun z : InT ↦
        let jx : Fin D.numInt := ⟨((z.2.getD 0 0 - z.1.1) % D.numInt), Nat.mod_lt _ D.numInt_pos⟩
        let jy : Fin D.numInt := ⟨((z.2.getD 1 0 - z.1.1) % D.numInt), Nat.mod_lt _ D.numInt_pos⟩
        D.intEdge (rawLookup .zero 0 3 z.1 (tripList z.1.1 ((z.2.getD 0 0 - z.1.1) / D.numInt)))
          jx jy) encInT encPosetStar := by
      let pairs : List (Fin D.numInt × Fin D.numInt) :=
        (List.finRange D.numInt).flatMap fun a ↦ (List.finRange D.numInt).map fun b ↦ (a, b)
      have hfilt : ComputableInPolyTime (fun z : InT ↦
          (pairs.filter fun q ↦
            ((z.2.getD 0 0 - z.1.1) % D.numInt == q.1.1) &&
              ((z.2.getD 1 0 - z.1.1) % D.numInt == q.2.1)).map fun q ↦
            D.intEdge (rawLookup .zero 0 3 z.1
              (tripList z.1.1 ((z.2.getD 0 0 - z.1.1) / D.numInt))) q.1 q.2)
          encInT (encList encPosetStar) :=
        ComputableInPolyTime.mapFilterConst pairs
          (fun q _ ↦ ptAnd
            (ComputableInPolyTime.unary_beq hmodX (ComputableInPolyTime.const q.1.1))
            (ComputableInPolyTime.unary_beq hmodY (ComputableInPolyTime.const q.2.1)))
          (fun q _ ↦ (ComputableInPolyTime.of_finite (fun v ↦ D.intEdge v q.1 q.2)).comp hvX)
      have hhdS : ComputableInPolyTime (fun xs : List PosetStar ↦ xs.headD PosetStar.zero)
          (encList encPosetStar) encPosetStar := ComputableInPolyTime.headD PosetStar.zero
      refine (hhdS.comp hfilt).of_enc_eq fun z ↦ ?_
      let q0 : Fin D.numInt × Fin D.numInt :=
        (⟨(z.2.getD 0 0 - z.1.1) % D.numInt, Nat.mod_lt _ D.numInt_pos⟩,
         ⟨(z.2.getD 1 0 - z.1.1) % D.numInt, Nat.mod_lt _ D.numInt_pos⟩)
      have hmem0 : q0 ∈ pairs.filter (fun q ↦
          ((z.2.getD 0 0 - z.1.1) % D.numInt == q.1.1) &&
            ((z.2.getD 1 0 - z.1.1) % D.numInt == q.2.1)) := by
        simp [pairs, q0]
      cases hfl : pairs.filter (fun q ↦
          ((z.2.getD 0 0 - z.1.1) % D.numInt == q.1.1) &&
            ((z.2.getD 1 0 - z.1.1) % D.numInt == q.2.1)) with
      | nil => rw [hfl] at hmem0; cases hmem0
      | cons a tl =>
        have ha : a = q0 := by
          have hm := (List.mem_filter.mp (hfl ▸ List.mem_cons_self)).2
          simp only [Bool.and_eq_true, beq_iff_eq] at hm
          exact Prod.ext (Fin.ext hm.1.symm) (Fin.ext hm.2.symm)
        exact congrArg encPosetStar (by
          dsimp only [Function.comp_apply, hhdS]
          rw [hfl, ha]; rfl)
    exact (ComputableInPolyTime.ite (ComputableInPolyTime.unary_lt' hx hn)
      (ComputableInPolyTime.ite (ComputableInPolyTime.unary_lt' hy hn)
        (ComputableInPolyTime.const D.baseEdge) hbr_xy)
      (ComputableInPolyTime.ite (ComputableInPolyTime.unary_lt' hy hn) hbr_yx
        (ComputableInPolyTime.ite (ComputableInPolyTime.unary_beq hidxX hidxY)
          hbr_ii (ComputableInPolyTime.const (encOut := encPosetStar) PosetStar.zero)))).of_enc_eq
      fun z ↦ congrArg encPosetStar (by dsimp only [eval]; simp only [decide_eq_true_eq])
  · obtain rfl : r = 0 := Fin.eq_zero r
    have hx0 : (tupleToList u).getD 0 0 = (u 0).1 := getD_tupleToList u 0 0
    have hy0 : (tupleToList u).getD 1 0 = (u 1).1 := getD_tupleToList u 1 0
    have htl : ∀ idx : Fin (H₃.numVerts ^ 3),
        tripList H₃.numVerts idx.1 = tupleToList (decodeTriple3 idx) := fun idx ↦ by
      refine List.ext_getElem (by simp [tripList]) fun s h1 h2 ↦ ?_
      have hs3 : s < 3 := by simpa [tripList] using h1
      interval_cases s <;> rfl
    rw [toGraph_interp]
    dsimp only [eval]
    have hnv : (toRaw H₃).1 = H₃.numVerts := toRaw_fst H₃
    rw [hx0, hy0]
    by_cases hx : (u 0).1 < H₃.numVerts
    · have hx' : (u 0).1 < (toRaw H₃).1 := hnv.symm ▸ hx
      rw [dite_eq_left hx, ite_eq_left hx']
      by_cases hy : (u 1).1 < H₃.numVerts
      · have hy' : (u 1).1 < (toRaw H₃).1 := hnv.symm ▸ hy
        rw [dite_eq_left hy, ite_eq_left hy']
      · have hy' : ¬ (u 1).1 < (toRaw H₃).1 := hnv.symm ▸ hy
        rw [dite_eq_right hy, ite_eq_right hy']
        simp only [hnv]
        let idxY : Fin (H₃.numVerts ^ 3) := ⟨((u 1).1 - H₃.numVerts) / D.numInt,
          (Nat.div_lt_iff_lt_mul D.numInt_pos).mpr
            (Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp hy) (u 1).2)⟩
        have hlk : rawLookup .zero 0 3 (toRaw H₃) (tripList H₃.numVerts idxY.1) =
            H₃.struct.interp 0 (decodeTriple3 idxY) := by
          rw [htl idxY]; exact rawLookup_toRaw .zero H₃ 0 (decodeTriple3 idxY)
        cases hp : D.portOf ⟨((u 1).1 - H₃.numVerts) % D.numInt, Nat.mod_lt _ D.numInt_pos⟩ with
        | none => rfl
        | some p =>
          have hget : (tripList H₃.numVerts idxY.1).getD p.1 0 = (decodeTriple3 idxY p).1 := by
            rw [htl idxY]; exact getD_tupleToList (decodeTriple3 idxY) p 0
          change (if (tripList H₃.numVerts idxY.1).getD p.1 0 == (u 0).1 then
              D.portToInt (rawLookup .zero 0 3 (toRaw H₃) (tripList H₃.numVerts idxY.1)) _
            else .zero) =
            (if decodeTriple3 idxY p = ⟨(u 0).1, hx⟩ then
              D.portToInt (H₃.struct.interp 0 (decodeTriple3 idxY)) _ else .zero)
          rw [hget, hlk]
          by_cases he : decodeTriple3 idxY p = ⟨(u 0).1, hx⟩
          · have hve : ((decodeTriple3 idxY p).1 == (u 0).1) = true :=
              beq_iff_eq.mpr (congrArg Fin.val he)
            rw [ite_eq_left hve, ite_eq_left he]
          · have hvne : ((decodeTriple3 idxY p).1 == (u 0).1) = false :=
              beq_false_of_ne fun h ↦ he (Fin.ext h)
            rw [ite_eq_right (by simp [hvne]), ite_eq_right he]
    · have hx' : ¬ (u 0).1 < (toRaw H₃).1 := hnv.symm ▸ hx
      rw [dite_eq_right hx, ite_eq_right hx']
      let idxX : Fin (H₃.numVerts ^ 3) := ⟨((u 0).1 - H₃.numVerts) / D.numInt,
        (Nat.div_lt_iff_lt_mul D.numInt_pos).mpr
          (Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp hx) (u 0).2)⟩
      have hlk : rawLookup .zero 0 3 (toRaw H₃) (tripList H₃.numVerts idxX.1) =
          H₃.struct.interp 0 (decodeTriple3 idxX) := by
        rw [htl idxX]; exact rawLookup_toRaw .zero H₃ 0 (decodeTriple3 idxX)
      by_cases hy : (u 1).1 < H₃.numVerts
      · have hy' : (u 1).1 < (toRaw H₃).1 := hnv.symm ▸ hy
        rw [dite_eq_left hy, ite_eq_left hy']
        simp only [hnv]
        cases hp : D.portOf ⟨((u 0).1 - H₃.numVerts) % D.numInt, Nat.mod_lt _ D.numInt_pos⟩ with
        | none => rfl
        | some p =>
          have hget : (tripList H₃.numVerts idxX.1).getD p.1 0 = (decodeTriple3 idxX p).1 := by
            rw [htl idxX]; exact getD_tupleToList (decodeTriple3 idxX) p 0
          change (if (tripList H₃.numVerts idxX.1).getD p.1 0 == (u 1).1 then
              D.intToPort (rawLookup .zero 0 3 (toRaw H₃) (tripList H₃.numVerts idxX.1)) _
            else .zero) =
            (if decodeTriple3 idxX p = ⟨(u 1).1, hy⟩ then
              D.intToPort (H₃.struct.interp 0 (decodeTriple3 idxX)) _ else .zero)
          rw [hget, hlk]
          by_cases he : decodeTriple3 idxX p = ⟨(u 1).1, hy⟩
          · have hve : ((decodeTriple3 idxX p).1 == (u 1).1) = true :=
              beq_iff_eq.mpr (congrArg Fin.val he)
            rw [ite_eq_left hve, ite_eq_left he]
          · have hvne : ((decodeTriple3 idxX p).1 == (u 1).1) = false :=
              beq_false_of_ne fun h ↦ he (Fin.ext h)
            rw [ite_eq_right (by simp [hvne]), ite_eq_right he]
      · have hy' : ¬ (u 1).1 < (toRaw H₃).1 := hnv.symm ▸ hy
        rw [dite_eq_right hy, ite_eq_right hy']
        simp only [hnv]
        change (if idxX.1 == ((u 1).1 - H₃.numVerts) / D.numInt then
            D.intEdge (rawLookup .zero 0 3 (toRaw H₃) (tripList H₃.numVerts idxX.1)) _ _
          else .zero) = _
        rw [hlk]; simp [idxX, Fin.ext_iff]

/-- Internal connectivity of a `⋆`-graph `A` relative to a homomorphism `h : A → T^v`
(`mpartition_arxiv.tex:767-771`): any two port-mapped vertices are joined by a non-zero undirected
walk whose strictly interior vertices all map to internal (non-port) vertices of `T^v`. -/
@[expose] def IsInternallyConnected (D : BulinData) {v : PosetStar}
    (A : FinRelStruct FinSignature.dirGraphSig PosetStar)
    (h : A.struct.Hom (D.gadgetGraph v).struct) : Prop :=
  ∀ a b : Fin A.numVerts, D.isGadgetPort (h a) → D.isGadgetPort (h b) →
    ∃ w : List (Fin A.numVerts), w ≠ [] ∧
      (∀ x ∈ w, ¬ D.isGadgetPort (h x)) ∧
      List.IsChain (fun u₁ u₂ ↦
        A.struct.interp 0 ![u₁, u₂] ≠ .zero ∨ A.struct.interp 0 ![u₂, u₁] ≠ .zero)
        (a :: (w ++ [b]))

/-- Non-isolated internal vertices also connect through internal vertices to every port vertex
(satisfied automatically by every `eq`-component `A_a`, `mpartition_arxiv.tex:789-794`). -/
@[expose] def HasSingleInternalComponent (D : BulinData) {v : PosetStar}
    (A : FinRelStruct FinSignature.dirGraphSig PosetStar)
    (h : A.struct.Hom (D.gadgetGraph v).struct) : Prop :=
  D.IsInternallyConnected A h ∧
  ∀ a b : Fin A.numVerts, ¬ D.isGadgetPort (h a) → D.isGadgetPort (h b) →
    (∃ c : Fin A.numVerts,
      A.struct.interp 0 ![a, c] ≠ .zero ∨ A.struct.interp 0 ![c, a] ≠ .zero) →
    ∃ w : List (Fin A.numVerts),
      (∀ x ∈ w, ¬ D.isGadgetPort (h x)) ∧
      List.IsChain (fun u₁ u₂ ↦
        A.struct.interp 0 ![u₁, u₂] ≠ .zero ∨ A.struct.interp 0 ![u₂, u₁] ≠ .zero)
        (a :: (w ++ [b]))

/-- Canonical inclusion homomorphism `T^{R^{H_3}(t)} → D.toGraph H_3` sending port `p ↦ t p` and
internal vertex `3 + j ↦ intVert H_3 t j`. -/
@[expose] def embedGadgetHom (D : BulinData) (H₃ : FinRelStruct ternarySig PosetStar)
    (t : Fin 3 → Fin H₃.numVerts) :
    (D.gadgetGraph (H₃.struct.interp 0 t)).struct.Hom (D.toGraph H₃).struct :=
  let g (u : Fin (D.gadgetGraph (H₃.struct.interp 0 t)).numVerts) : Fin (D.toGraph H₃).numVerts :=
    if hu : u.1 < 3 then D.baseVert H₃ (t ⟨u.1, hu⟩)
    else D.intVert H₃ t ⟨u.1 - 3, by have hu2 : u.1 < 3 + D.numInt := u.2; omega⟩
  { toFun := g
    map_rel' := fun r u ↦ by
      obtain rfl : r = 0 := Fin.eq_zero r
      have hu0 : (u 0).1 < 3 + D.numInt := (u 0).2
      have hu1 : (u 1).1 < 3 + D.numInt := (u 1).2
      have hdiv_int : ∀ j : Fin D.numInt,
          ((D.intVert H₃ t j).1 - H₃.numVerts) / D.numInt = (encodeTriple3 t).1 := fun j ↦ by
        have hsub : (D.intVert H₃ t j).1 - H₃.numVerts = D.numInt * (encodeTriple3 t).1 + j.1 := by
          dsimp [intVert]; rw [add_assoc, Nat.add_sub_cancel_left, mul_comm]
        rw [hsub, Nat.mul_add_div D.numInt_pos, Nat.div_eq_of_lt j.2, add_zero]
      have hmod_int : ∀ j : Fin D.numInt,
          ((D.intVert H₃ t j).1 - H₃.numVerts) % D.numInt = j.1 := fun j ↦ by
        have hsub : (D.intVert H₃ t j).1 - H₃.numVerts = D.numInt * (encodeTriple3 t).1 + j.1 := by
          dsimp [intVert]; rw [add_assoc, Nat.add_sub_cancel_left, mul_comm]
        rw [hsub, Nat.mul_add_mod, Nat.mod_eq_of_lt j.2]
      change (D.gadgetGraph (H₃.struct.interp 0 t)).struct.interp 0 u ≤
        (D.toGraph H₃).struct.interp 0 (g ∘ u)
      rw [gadgetGraph_interp, toGraph_interp]
      dsimp only [Function.comp_apply]
      by_cases hx : (u 0).1 < 3
      · have hgx : g (u 0) = D.baseVert H₃ (t ⟨(u 0).1, hx⟩) := dite_eq_left hx
        have hbx : (g (u 0)).1 < H₃.numVerts := by rw [hgx]; exact (t ⟨(u 0).1, hx⟩).2
        rw [dite_eq_left hx, dite_eq_left hbx]
        by_cases hy : (u 1).1 < 3
        · have hgy : g (u 1) = D.baseVert H₃ (t ⟨(u 1).1, hy⟩) := dite_eq_left hy
          have hby : (g (u 1)).1 < H₃.numVerts := by rw [hgy]; exact (t ⟨(u 1).1, hy⟩).2
          rw [dite_eq_left hy, dite_eq_left hby]
        · let jy : Fin D.numInt :=
            ⟨(u 1).1 - 3, Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp hy) (u 1).2⟩
          have hgy : g (u 1) = D.intVert H₃ t jy := dite_eq_right hy
          have hby : ¬ (g (u 1)).1 < H₃.numVerts := by
            rw [hgy]; exact D.not_isBase_intVert H₃ t jy
          rw [dite_eq_right hy, dite_eq_right hby]
          have hidx : (⟨((g (u 1)).1 - H₃.numVerts) / D.numInt,
              (Nat.div_lt_iff_lt_mul D.numInt_pos).mpr
                (Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp hby) (g (u 1)).2)⟩ :
              Fin (H₃.numVerts ^ 3)) = encodeTriple3 t :=
            Fin.ext (by simp only [hgy, hdiv_int])
          have hjy' : (⟨((g (u 1)).1 - H₃.numVerts) % D.numInt, Nat.mod_lt _ D.numInt_pos⟩ :
              Fin D.numInt) = jy := Fin.ext (by simp only [hgy, hmod_int])
          simp only [hidx, hjy', decodeTriple3_encodeTriple3]
          have htx : (⟨(g (u 0)).1, hbx⟩ : Fin H₃.numVerts) = t ⟨(u 0).1, hx⟩ :=
            Fin.ext (by simp [hgx, baseVert])
          rw [htx]
          cases hp : D.portOf jy with
          | none => simp
          | some p =>
            dsimp only
            by_cases hpe : p = ⟨(u 0).1, hx⟩
            · subst hpe; rw [ite_eq_left rfl, ite_eq_left rfl]
            · rw [ite_eq_right fun h ↦ hpe (Option.some.inj h)]
              by_cases htpe : t p = t ⟨(u 0).1, hx⟩
              · rw [ite_eq_left htpe]; exact D.zero_le_portToInt _ _
              · rw [ite_eq_right htpe]
      · let jx : Fin D.numInt :=
          ⟨(u 0).1 - 3, Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp hx) (u 0).2⟩
        have hgx : g (u 0) = D.intVert H₃ t jx := dite_eq_right hx
        have hbx : ¬ (g (u 0)).1 < H₃.numVerts := by
          rw [hgx]; exact D.not_isBase_intVert H₃ t jx
        rw [dite_eq_right hx, dite_eq_right hbx]
        have hidxX : (⟨((g (u 0)).1 - H₃.numVerts) / D.numInt,
            (Nat.div_lt_iff_lt_mul D.numInt_pos).mpr
              (Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp hbx) (g (u 0)).2)⟩ :
            Fin (H₃.numVerts ^ 3)) = encodeTriple3 t :=
          Fin.ext (by simp only [hgx, hdiv_int])
        have hjx' : (⟨((g (u 0)).1 - H₃.numVerts) % D.numInt, Nat.mod_lt _ D.numInt_pos⟩ :
            Fin D.numInt) = jx := Fin.ext (by simp only [hgx, hmod_int])
        by_cases hy : (u 1).1 < 3
        · have hgy : g (u 1) = D.baseVert H₃ (t ⟨(u 1).1, hy⟩) := dite_eq_left hy
          have hby : (g (u 1)).1 < H₃.numVerts := by rw [hgy]; exact (t ⟨(u 1).1, hy⟩).2
          rw [dite_eq_left hy, dite_eq_left hby]
          simp only [hidxX, hjx', decodeTriple3_encodeTriple3]
          have hty : (⟨(g (u 1)).1, hby⟩ : Fin H₃.numVerts) = t ⟨(u 1).1, hy⟩ :=
            Fin.ext (by simp [hgy, baseVert])
          rw [hty]
          cases hp : D.portOf jx with
          | none => simp
          | some p =>
            dsimp only
            by_cases hpe : p = ⟨(u 1).1, hy⟩
            · subst hpe; rw [ite_eq_left rfl, ite_eq_left rfl]
            · rw [ite_eq_right fun h ↦ hpe (Option.some.inj h)]
              by_cases htpe : t p = t ⟨(u 1).1, hy⟩
              · rw [ite_eq_left htpe]; exact D.zero_le_intToPort _ _
              · rw [ite_eq_right htpe]
        · let jy : Fin D.numInt :=
            ⟨(u 1).1 - 3, Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp hy) (u 1).2⟩
          have hgy : g (u 1) = D.intVert H₃ t jy := dite_eq_right hy
          have hby : ¬ (g (u 1)).1 < H₃.numVerts := by
            rw [hgy]; exact D.not_isBase_intVert H₃ t jy
          rw [dite_eq_right hy, dite_eq_right hby]
          have hidxY : (⟨((g (u 1)).1 - H₃.numVerts) / D.numInt,
              (Nat.div_lt_iff_lt_mul D.numInt_pos).mpr
                (Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp hby) (g (u 1)).2)⟩ :
              Fin (H₃.numVerts ^ 3)) = encodeTriple3 t :=
            Fin.ext (by simp only [hgy, hdiv_int])
          have hjy' : (⟨((g (u 1)).1 - H₃.numVerts) % D.numInt, Nat.mod_lt _ D.numInt_pos⟩ :
              Fin D.numInt) = jy := Fin.ext (by simp only [hgy, hmod_int])
          simp only [hidxX, hidxY, hjx', hjy', ↓reduceIte, decodeTriple3_encodeTriple3]
          exact le_rfl }

end BulinData

end Papers.arxiv_2107_13809

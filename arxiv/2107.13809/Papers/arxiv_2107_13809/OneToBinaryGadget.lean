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

public import Papers.arxiv_2107_13809.OneToBinaryData

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Bulín Tuple-Gadget Scheme, Claim 5.8, and Homomorphism Soundness (Section 5.3)

This module defines `BulinGadgetScheme` encapsulating Conditions 1--5 of Proposition 5.9
(`mpartition_arxiv.tex:757-773`), proves Claim 5.8 (internal component coherence into a single
tuple gadget), and establishes the exact homomorphism equivalence between a ternary structure
`H₃` and its binary tuple-substitution graph `S.toGraph H₃`.
-/

public section

namespace Papers.arxiv_2107_13809

open PaperLib Function Turing.MultiTapeTM Cslib.Complexity

/-- A Bulín-style tuple-substitution gadget scheme satisfying all five conditions of Section 5.3
(`mpartition_arxiv.tex:757-773`):

1. `cond1_ptime`, `cond1_order_iff`, `cond1_mono`: each `MP_⋆(T^v)` is solvable in polynomial time
   and `v₁ ⪯_⋆ v₂ ↔ T^{v₁} → T^{v₂}` monotonically;
2. `cond2_base_iff`: any homomorphism `h : H_2 → H_2'` satisfies `x ∈ H_3 ↔ h(x) ∈ H_3'`;
3. `markBase`, `cond3_ptime`, `cond3_spec`: polynomial-time classifier dividing every input `A` into
   vertices forced into `H_3` and vertices forced into `H_2 \ H_3`;
4. `BulinData.cond4_inter_gadget_zero`: internal vertices in distinct tuple gadgets have `.zero`
   edges between them;
5. `cond5_port_rigid` (and port compatibility `cond5_port_compat`): internally connected inputs
   mapping to `T^v` and avoiding some `T^{v'}` (`v' ≠ v`) have rigid port images. -/
structure BulinGadgetScheme extends BulinData where
  /-- Polynomial-time base-vertex marker (`mpartition_arxiv.tex:762-765`). -/
  markBase : FinRelStruct FinSignature.dirGraphSig PosetStar → List Bool
  /-- Each port `p ∈ {0, 1, 2}` has a non-zero attachment to an internal vertex of `T^v`. -/
  gadget_hasPort : ∀ (v : PosetStar) (p : Fin 3), ∃ j : Fin numInt,
    portOf j = some p ∧ (intToPort v j ≠ .zero ∨ portToInt v j ≠ .zero)
  /-- Port-adjacent internal vertices of `T^v` lie in one internal non-zero component. -/
  gadget_intConnected : ∀ (v : PosetStar) (j₁ j₂ : Fin numInt),
    portOf j₁ ≠ none → portOf j₂ ≠ none →
    ∃ w : List (Fin numInt), List.IsChain (fun a b ↦
      intEdge v a b ≠ .zero ∨ intEdge v b a ≠ .zero) (j₁ :: (w ++ [j₂]))
  /-- Every internal vertex of `T^v` with a non-zero outgoing internal edge belongs to the internal
  component of the port-adjacent vertices. -/
  gadget_nonIso_conn : ∀ (v : PosetStar) (j₀ j₁ j₂ : Fin numInt),
    portOf j₀ ≠ none → intEdge v j₁ j₂ ≠ .zero →
    Relation.ReflTransGen (fun a b ↦ intEdge v a b ≠ .zero ∨ intEdge v b a ≠ .zero) j₀ j₁
  /-- **Condition 1a (`mpartition_arxiv.tex:758`)**: `MP_⋆(T^v) ∈ P` for all `v ∈ {0, 1, ⋆}`. -/
  cond1_ptime : ∀ v : PosetStar,
    MPStarGraph (toBulinData.gadgetGraph v) ∈ P (encStar FinSignature.dirGraphSig)
  /-- **Condition 1b (`mpartition_arxiv.tex:758`)**: `v₁ ⪯_⋆ v₂ ↔ T^{v₁} → T^{v₂}`. -/
  cond1_order_iff : ∀ v₁ v₂ : PosetStar,
    v₁ ≤ v₂ ↔ Nonempty ((toBulinData.gadgetGraph v₁).struct.Hom
      (toBulinData.gadgetGraph v₂).struct)
  /-- Monotonicity of template edges along `v₁ ⪯_⋆ v₂`. -/
  cond1_mono : ∀ {v₁ v₂ : PosetStar}, v₁ ≤ v₂ →
    (∀ j₁ j₂, intEdge v₁ j₁ j₂ ≤ intEdge v₂ j₁ j₂) ∧
    (∀ j, intToPort v₁ j ≤ intToPort v₂ j) ∧
    (∀ j, portToInt v₁ j ≤ portToInt v₂ j)
  /-- **Condition 2 (`mpartition_arxiv.tex:759-761`)**: homomorphisms `H_2 → H_2'` preserve and
  reflect membership in the base domain `H_3`. -/
  cond2_base_iff : ∀ (G₃ H₃ : FinRelStruct ternarySig PosetStar)
    (h : (toBulinData.toGraph G₃).struct.Hom (toBulinData.toGraph H₃).struct)
    (x : Fin (toBulinData.toGraph G₃).numVerts),
    toBulinData.isBase G₃ x ↔ toBulinData.isBase H₃ (h x)
  /-- **Condition 3a (`mpartition_arxiv.tex:762`)**: `markBase` is computable in polynomial time. -/
  cond3_ptime : ComputableInPolyTime markBase (encStar FinSignature.dirGraphSig) (encList encBool)
  /-- **Condition 3b (`mpartition_arxiv.tex:763-765`)**: `markBase A` classifies whether every
  homomorphism `h : A → H_2` maps `a` into `H_3` or into `H_2 \ H_3`. -/
  cond3_spec : ∀ (H₃ : FinRelStruct ternarySig PosetStar)
    (A : FinRelStruct FinSignature.dirGraphSig PosetStar)
    (h : A.struct.Hom (toBulinData.toGraph H₃).struct) (a : Fin A.numVerts),
    toBulinData.isBase H₃ (h a) ↔ (markBase A).getD a.1 false = true
  /-- `markBase A` likewise classifies port versus internal images under homomorphisms `A → T^v`. -/
  cond3_gadget_spec : ∀ (v : PosetStar)
    (A : FinRelStruct FinSignature.dirGraphSig PosetStar)
    (h : A.struct.Hom (toBulinData.gadgetGraph v).struct) (a : Fin A.numVerts),
    toBulinData.isGadgetPort (h a) ↔ (markBase A).getD a.1 false = true
  /-- **Condition 5 (`mpartition_arxiv.tex:767-773`)**: if `h : A → T^v`, `A ↛ T^{v'}` for some
  `v' ≠ v`, and `A` is internally connected, then every `h' : A → T^v` agrees with `h` on all
  port-mapped vertices. -/
  cond5_port_rigid : ∀ (A : FinRelStruct FinSignature.dirGraphSig PosetStar)
    (v v' : PosetStar), v ≠ v' →
    ∀ (h : A.struct.Hom (toBulinData.gadgetGraph v).struct),
    ¬ Nonempty (A.struct.Hom (toBulinData.gadgetGraph v').struct) →
    toBulinData.HasSingleInternalComponent A h →
    ∀ (h' : A.struct.Hom (toBulinData.gadgetGraph v).struct) (a : Fin A.numVerts),
    toBulinData.isGadgetPort (h a) → h a = h' a
  /-- Cross-value port compatibility on internally connected graphs (accounting for `∅`-labelled
  components mapping to every `T^v`, `mpartition_arxiv.tex:811-821`): either all port vertices of
  `A` collapse to a single port, or port images agree across `h₁ : A → T^{v₁}` and
  `h₂ : A → T^{v₂}`. -/
  cond5_port_compat : ∀ (A : FinRelStruct FinSignature.dirGraphSig PosetStar)
    (v₁ v₂ : PosetStar) (h₁ : A.struct.Hom (toBulinData.gadgetGraph v₁).struct)
    (h₂ : A.struct.Hom (toBulinData.gadgetGraph v₂).struct),
    toBulinData.IsInternallyConnected A h₁ →
    (∀ a b : Fin A.numVerts, toBulinData.isGadgetPort (h₁ a) → toBulinData.isGadgetPort (h₁ b) →
      h₁ a = h₁ b ∧ h₂ a = h₂ b) ∨
    (∀ a : Fin A.numVerts, toBulinData.isGadgetPort (h₁ a) → (h₁ a).1 = (h₂ a).1)

namespace BulinGadgetScheme

private theorem posetStar_eq_zero_of_le_zero {a : PosetStar} (h : a ≤ .zero) : a = .zero := by
  cases a <;> first | rfl | exact absurd h (by decide)

/-- Canonical monotone homomorphism `id : T^{v₁} → T^{v₂}` for `v₁ ≤ v₂`. -/
@[expose] def gadgetMonoHom (S : BulinGadgetScheme) {v₁ v₂ : PosetStar} (hv : v₁ ≤ v₂) :
    (S.gadgetGraph v₁).struct.Hom (S.gadgetGraph v₂).struct where
  toFun u := ⟨u.1, u.2⟩
  map_rel' r u := by
    obtain rfl : r = 0 := Fin.eq_zero r
    obtain ⟨hi, hip, hpi⟩ := S.cond1_mono hv
    rw [BulinData.gadgetGraph_interp, BulinData.gadgetGraph_interp]
    dsimp only [Function.comp_apply]
    split_ifs with hx hy hp hy' hp'
    · exact le_rfl
    · exact hpi _
    · exact le_rfl
    · exact hip _
    · exact le_rfl
    · exact hi _ _

/-- Every `T^v` is internally connected relative to `Hom.id`. -/
theorem isInternallyConnected_gadget (S : BulinGadgetScheme) (v : PosetStar) :
    S.IsInternallyConnected (S.gadgetGraph v) (RelStruct.Hom.id _) := by
  intro a b ha hb
  have ha3 : a.1 < 3 := ha
  have hb3 : b.1 < 3 := hb
  obtain ⟨ja, hja, hna⟩ := S.gadget_hasPort v ⟨a.1, ha3⟩
  obtain ⟨jb, hjb, hnb⟩ := S.gadget_hasPort v ⟨b.1, hb3⟩
  obtain ⟨w, hw⟩ := S.gadget_intConnected v ja jb (by simp [hja]) (by simp [hjb])
  let liftJ (j : Fin S.numInt) : Fin (S.gadgetGraph v).numVerts :=
    ⟨3 + j.1, Nat.add_lt_add_left j.2 3⟩
  have hlift_n3 : ∀ j, ¬ (liftJ j).1 < 3 := fun j ↦ by change ¬ 3 + j.1 < 3; omega
  have hlift_sub : ∀ (j : Fin S.numInt) (h : (liftJ j).1 - 3 < S.numInt),
      (⟨(liftJ j).1 - 3, h⟩ : Fin S.numInt) = j :=
    fun j _ ↦ Fin.ext (Nat.add_sub_cancel_left 3 j.1)
  refine ⟨liftJ ja :: (w.map liftJ ++ [liftJ jb]), List.cons_ne_nil _ _, fun x hx ↦ ?_, ?_⟩
  · rcases List.mem_cons.mp hx with rfl | hx'
    · exact hlift_n3 ja
    · rcases List.mem_append.mp hx' with hm | hs
      · rcases List.mem_map.mp hm with ⟨j, _, rfl⟩
        exact hlift_n3 j
      · rw [List.mem_singleton.mp hs]; exact hlift_n3 jb
  · have hstepA : (S.gadgetGraph v).struct.interp 0 ![a, liftJ ja] ≠ .zero ∨
        (S.gadgetGraph v).struct.interp 0 ![liftJ ja, a] ≠ .zero := by
      rw [S.gadgetGraph_interp_port_int v 0 ha3 (hlift_n3 ja),
        S.gadgetGraph_interp_int_port v 0 (hlift_n3 ja) ha3,
        hlift_sub ja _, hja, ite_eq_left rfl, ite_eq_left rfl]
      exact hna.symm
    have hstepB : (S.gadgetGraph v).struct.interp 0 ![liftJ jb, b] ≠ .zero ∨
        (S.gadgetGraph v).struct.interp 0 ![b, liftJ jb] ≠ .zero := by
      rw [S.gadgetGraph_interp_int_port v 0 (hlift_n3 jb) hb3,
        S.gadgetGraph_interp_port_int v 0 hb3 (hlift_n3 jb),
        hlift_sub jb _, hjb, ite_eq_left rfl, ite_eq_left rfl]
      exact hnb
    have hmid : List.IsChain (fun u₁ u₂ ↦
        (S.gadgetGraph v).struct.interp 0 ![u₁, u₂] ≠ .zero ∨
          (S.gadgetGraph v).struct.interp 0 ![u₂, u₁] ≠ .zero)
        ((ja :: (w ++ [jb])).map liftJ) := by
      rw [List.isChain_map]
      refine hw.imp fun j₁ j₂ h ↦ ?_
      rw [S.gadgetGraph_interp_int_int v 0 (hlift_n3 j₁) (hlift_n3 j₂),
        S.gadgetGraph_interp_int_int v 0 (hlift_n3 j₂) (hlift_n3 j₁),
        hlift_sub j₁ _, hlift_sub j₂ _]
      exact h
    simp only [List.map_cons, List.map_append] at hmid
    have htail : List.IsChain (fun u₁ u₂ ↦
        (S.gadgetGraph v).struct.interp 0 ![u₁, u₂] ≠ .zero ∨
          (S.gadgetGraph v).struct.interp 0 ![u₂, u₁] ≠ .zero)
        ((liftJ ja :: (w.map liftJ ++ [liftJ jb])) ++ [b]) := by
      rw [List.isChain_append]
      refine ⟨hmid, List.isChain_singleton b, fun x hx y hy ↦ ?_⟩
      have hx' : x = liftJ jb := by
        have hlast : (liftJ ja :: (w.map liftJ ++ [liftJ jb])).getLast? = some (liftJ jb) := by
          rw [← List.cons_append, List.getLast?_concat]
        rw [hlast] at hx; simp only [Option.mem_def, Option.some.injEq] at hx; exact hx.symm
      have hy' : y = b := by
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy; exact hy.symm
      subst hx' hy'; exact hstepB
    exact List.IsChain.cons_cons hstepA htail

/-- Every homomorphism `f : T^{v₁} → T^{v₂}` fixes all three ports `0, 1, 2`. -/
theorem gadget_hom_fixes_ports (S : BulinGadgetScheme) {v₁ v₂ : PosetStar}
    (f : (S.gadgetGraph v₁).struct.Hom (S.gadgetGraph v₂).struct) (p : Fin 3) :
    (f ⟨p.1, Nat.lt_add_right S.numInt p.2⟩).1 = p.1 := by
  rcases S.cond5_port_compat (S.gadgetGraph v₁) v₁ v₂ (RelStruct.Hom.id _) f
      (S.isInternallyConnected_gadget v₁) with hcoll | hfix
  · let p0 : Fin (S.gadgetGraph v₁).numVerts := ⟨0, by change 0 < 3 + S.numInt; omega⟩
    let p1 : Fin (S.gadgetGraph v₁).numVerts := ⟨1, by change 1 < 3 + S.numInt; omega⟩
    have hp0 : p0.1 < 3 := by change 0 < 3; omega
    have hp1 : p1.1 < 3 := by change 1 < 3; omega
    have h01 : p0 = p1 := (hcoll p0 p1 hp0 hp1).1
    exact absurd (congrArg Fin.val h01) Nat.zero_ne_one
  · exact (hfix ⟨p.1, Nat.lt_add_right S.numInt p.2⟩ p.2).symm

/-- Predicate `a ∈ A_3`: `markBase A` marks `a` as a base-only vertex (`mpartition_arxiv.tex:788`).
-/
@[expose] def isMarkedBase (S : BulinGadgetScheme)
    (A : FinRelStruct FinSignature.dirGraphSig PosetStar) (a : Fin A.numVerts) : Bool :=
  (S.markBase A).getD a.1 false

/-- One non-zero undirected step on `A \ A_3` (`mpartition_arxiv.tex:789-791`). -/
@[expose] def internalAdj (S : BulinGadgetScheme)
    (A : FinRelStruct FinSignature.dirGraphSig PosetStar) (u v : Fin A.numVerts) : Prop :=
  S.isMarkedBase A u = false ∧ S.isMarkedBase A v = false ∧
    (A.struct.interp 0 ![u, v] ≠ .zero ∨ A.struct.interp 0 ![v, u] ≠ .zero)

/-- Equivalence relation `eq(·, ·)` on `A \ A_3` (`mpartition_arxiv.tex:789-791`). -/
@[expose] def eqRel (S : BulinGadgetScheme)
    (A : FinRelStruct FinSignature.dirGraphSig PosetStar) (a b : Fin A.numVerts) : Prop :=
  S.isMarkedBase A a = false ∧ S.isMarkedBase A b = false ∧
    Relation.ReflTransGen (S.internalAdj A) a b

/-- Subset `V(A_a) ⊆ V(A)` consisting of the `eq`-equivalence class of `a ∈ A \ A_3` together with
all `b ∈ A_3` adjacent to some `c ∈ [a]_eq` by a non-zero edge (`mpartition_arxiv.tex:791-794`). -/
@[expose] def compCarrier (S : BulinGadgetScheme)
    (A : FinRelStruct FinSignature.dirGraphSig PosetStar) (a : Fin A.numVerts) :
    Set (Fin A.numVerts) :=
  { x | S.eqRel A a x ∨
    (S.isMarkedBase A x = true ∧ ∃ c, S.eqRel A a c ∧
      (A.struct.interp 0 ![x, c] ≠ .zero ∨ A.struct.interp 0 ![c, x] ≠ .zero)) }

private theorem toGraph_interp_base_base (S : BulinGadgetScheme)
    (H₃ : FinRelStruct ternarySig PosetStar)
    {x y : Fin (S.toGraph H₃).numVerts} (hx : x.1 < H₃.numVerts) (hy : y.1 < H₃.numVerts) :
    (S.toGraph H₃).struct.interp 0 ![x, y] = S.baseEdge := by
  have h := S.toGraph_interp H₃ 0 ![x, y]
  exact h.trans ((dite_eq_left hx).trans (dite_eq_left hy))

private theorem toGraph_interp_base_int (S : BulinGadgetScheme)
    (H₃ : FinRelStruct ternarySig PosetStar)
    {x y : Fin (S.toGraph H₃).numVerts} (hx : x.1 < H₃.numVerts) (hy : ¬ y.1 < H₃.numVerts) :
    (S.toGraph H₃).struct.interp 0 ![x, y] =
      match S.portOf (S.intOffset H₃ y) with
      | some p =>
        if S.intTriple H₃ y hy p = ⟨x.1, hx⟩ then
          S.portToInt (H₃.struct.interp 0 (S.intTriple H₃ y hy)) (S.intOffset H₃ y)
        else .zero
      | none => .zero := by
  have h := S.toGraph_interp H₃ 0 ![x, y]
  exact h.trans ((dite_eq_left hx).trans (dite_eq_right hy))

private theorem toGraph_interp_int_base (S : BulinGadgetScheme)
    (H₃ : FinRelStruct ternarySig PosetStar)
    {x y : Fin (S.toGraph H₃).numVerts} (hx : ¬ x.1 < H₃.numVerts) (hy : y.1 < H₃.numVerts) :
    (S.toGraph H₃).struct.interp 0 ![x, y] =
      match S.portOf (S.intOffset H₃ x) with
      | some p =>
        if S.intTriple H₃ x hx p = ⟨y.1, hy⟩ then
          S.intToPort (H₃.struct.interp 0 (S.intTriple H₃ x hx)) (S.intOffset H₃ x)
        else .zero
      | none => .zero := by
  have h := S.toGraph_interp H₃ 0 ![x, y]
  exact h.trans ((dite_eq_right hx).trans (dite_eq_left hy))

private theorem toGraph_interp_int_int (S : BulinGadgetScheme)
    (H₃ : FinRelStruct ternarySig PosetStar)
    {x y : Fin (S.toGraph H₃).numVerts} (hx : ¬ x.1 < H₃.numVerts) (hy : ¬ y.1 < H₃.numVerts) :
    (S.toGraph H₃).struct.interp 0 ![x, y] =
      if S.intTriple H₃ x hx = S.intTriple H₃ y hy then
        S.intEdge (H₃.struct.interp 0 (S.intTriple H₃ x hx))
          (S.intOffset H₃ x) (S.intOffset H₃ y)
      else .zero := by
  have h := (S.toGraph_interp H₃ 0 ![x, y]).trans
    ((dite_eq_right hx).trans (dite_eq_right hy))
  rw [h]
  let idxX : Fin (H₃.numVerts ^ 3) := ⟨(x.1 - H₃.numVerts) / S.numInt,
    (Nat.div_lt_iff_lt_mul S.numInt_pos).mpr
      (Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp hx) x.2)⟩
  let idxY : Fin (H₃.numVerts ^ 3) := ⟨(y.1 - H₃.numVerts) / S.numInt,
    (Nat.div_lt_iff_lt_mul S.numInt_pos).mpr
      (Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp hy) y.2)⟩
  have hiff : idxX = idxY ↔ S.intTriple H₃ x hx = S.intTriple H₃ y hy := by
    refine ⟨fun he ↦ congrArg decodeTriple3 he, fun he ↦ ?_⟩
    have h1 : encodeTriple3 (S.intTriple H₃ x hx) = idxX := encodeTriple3_decodeTriple3 idxX
    have h2 : encodeTriple3 (S.intTriple H₃ y hy) = idxY := encodeTriple3_decodeTriple3 idxY
    exact h1.symm.trans ((congrArg encodeTriple3 he).trans h2)
  change (if idxX = idxY then
      S.intEdge (H₃.struct.interp 0 (S.intTriple H₃ x hx))
        (S.intOffset H₃ x) (S.intOffset H₃ y)
    else .zero) = _
  by_cases hxy : S.intTriple H₃ x hx = S.intTriple H₃ y hy
  · rw [ite_eq_left (hiff.mpr hxy), ite_eq_left hxy]
  · rw [ite_eq_right (mt hiff.mp hxy), ite_eq_right hxy]

/-- **Claim 5.8 (`cl:a_atot`, `mpartition_arxiv.tex:796`)**: for any homomorphism `h : A → H_2` and
any `a ∈ A \ A_3`, the entire component subset `A_a` (the `eq`-class of `a` together with all
adjacent `A_3`-vertices) maps into a single tuple gadget `T^v_t ⊆ H_2` (namely that of `t =
intTriple (h a)`). -/
theorem cl_a_atot (S : BulinGadgetScheme) (H₃ : FinRelStruct ternarySig PosetStar)
    (A : FinRelStruct FinSignature.dirGraphSig PosetStar)
    (h : A.struct.Hom (S.toGraph H₃).struct) (a : Fin A.numVerts)
    (ha : S.isMarkedBase A a = false) :
    ∃ t : Fin 3 → Fin H₃.numVerts, ∀ x ∈ S.compCarrier A a,
      S.memTupleGadget H₃ t (h x) := by
  have hnotBase : ∀ c : Fin A.numVerts, S.isMarkedBase A c = false → ¬ S.isBase H₃ (h c) := by
    intro c hc hb
    have := (S.cond3_spec H₃ A h c).mp hb
    dsimp [isMarkedBase] at hc; rw [this] at hc; cases hc
  have hsame : ∀ c : Fin A.numVerts, Relation.ReflTransGen (S.internalAdj A) a c →
      ∀ hc : S.isMarkedBase A c = false,
        S.intTriple H₃ (h c) (hnotBase c hc) = S.intTriple H₃ (h a) (hnotBase a ha) := by
    intro c hpath
    induction hpath with
    | refl => intro _; rfl
    | @tail u v _ huv ih =>
      intro hv
      obtain ⟨hu, _, hedge⟩ := huv
      have htu := ih hu
      suffices S.intTriple H₃ (h v) (hnotBase v hv) = S.intTriple H₃ (h u) (hnotBase u hu) by
        exact this.trans htu
      by_contra hne
      rcases hedge with h1 | h2
      · have hz := S.cond4_inter_gadget_zero H₃ (h u) (h v) (hnotBase u hu) (hnotBase v hv)
          (Ne.symm hne)
        have hle := h.map_rel 0 ![u, v]
        have hc : h ∘ ![u, v] = ![h u, h v] := by ext s; fin_cases s <;> rfl
        rw [hc, hz] at hle
        exact h1 (posetStar_eq_zero_of_le_zero hle)
      · have hz := S.cond4_inter_gadget_zero H₃ (h v) (h u) (hnotBase v hv) (hnotBase u hu) hne
        have hle := h.map_rel 0 ![v, u]
        have hc : h ∘ ![v, u] = ![h v, h u] := by ext s; fin_cases s <;> rfl
        rw [hc, hz] at hle
        exact h2 (posetStar_eq_zero_of_le_zero hle)
  let t := S.intTriple H₃ (h a) (hnotBase a ha)
  refine ⟨t, fun x hx ↦ ?_⟩
  rcases hx with ⟨_, hxf, hpath⟩ | ⟨hxt, c, ⟨_, hcf, hpath⟩, hxc⟩
  · have hnb := hnotBase x hxf
    rw [BulinData.memTupleGadget_iff, dite_eq_right hnb]
    exact hsame x hpath hxf
  · have hbx : S.isBase H₃ (h x) := (S.cond3_spec H₃ A h x).mpr hxt
    have hnc : ¬ S.isBase H₃ (h c) := hnotBase c hcf
    have htc : S.intTriple H₃ (h c) hnc = t := hsame c hpath hcf
    rw [BulinData.memTupleGadget_iff, dite_eq_left hbx]
    rcases hxc with h1 | h2
    · have hle := h.map_rel 0 ![x, c]
      have hco : h ∘ ![x, c] = ![h x, h c] := funext fun s ↦ by fin_cases s <;> rfl
      rw [hco] at hle
      have hnz : (S.toGraph H₃).struct.interp 0 ![h x, h c] ≠ .zero :=
        fun hz ↦ h1 (posetStar_eq_zero_of_le_zero (hz ▸ hle))
      rw [S.toGraph_interp_base_int H₃ hbx hnc, htc] at hnz
      cases hp : S.portOf (S.intOffset H₃ (h c)) with
      | none => rw [hp] at hnz; exact absurd rfl hnz
      | some p =>
        rw [hp] at hnz; dsimp only at hnz
        by_cases htp : t p = ⟨(h x).1, hbx⟩
        · exact ⟨p, htp⟩
        · rw [ite_eq_right htp] at hnz; exact absurd rfl hnz
    · have hle := h.map_rel 0 ![c, x]
      have hco : h ∘ ![c, x] = ![h c, h x] := funext fun s ↦ by fin_cases s <;> rfl
      rw [hco] at hle
      have hnz : (S.toGraph H₃).struct.interp 0 ![h c, h x] ≠ .zero :=
        fun hz ↦ h2 (posetStar_eq_zero_of_le_zero (hz ▸ hle))
      rw [S.toGraph_interp_int_base H₃ hnc hbx, htc] at hnz
      cases hp : S.portOf (S.intOffset H₃ (h c)) with
      | none => rw [hp] at hnz; exact absurd rfl hnz
      | some p =>
        rw [hp] at hnz; dsimp only at hnz
        by_cases htp : t p = ⟨(h x).1, hbx⟩
        · exact ⟨p, htp⟩
        · rw [ite_eq_right htp] at hnz; exact absurd rfl hnz

/-- First half of Proposition 5.9 (`mpartition_arxiv.tex:785`): `G_3 → H_3 ↔ S.toGraph G_3 →
S.toGraph H_3`. -/
theorem hom_toGraph_iff (S : BulinGadgetScheme) (G₃ H₃ : FinRelStruct ternarySig PosetStar) :
    Nonempty (G₃.struct.Hom H₃.struct) ↔
      Nonempty ((S.toGraph G₃).struct.Hom (S.toGraph H₃).struct) := by
  constructor
  · rintro ⟨g⟩
    let φ (u : Fin (S.toGraph G₃).numVerts) : Fin (S.toGraph H₃).numVerts :=
      if hu : u.1 < G₃.numVerts then S.baseVert H₃ (g ⟨u.1, hu⟩)
      else S.intVert H₃ (g ∘ S.intTriple G₃ u hu) (S.intOffset G₃ u)
    refine ⟨⟨φ, fun r (u : Fin 2 → Fin (S.toGraph G₃).numVerts) ↦ ?_⟩⟩
    obtain rfl : r = 0 := Fin.eq_zero r
    have hu_eq : u = ![u 0, u 1] := funext fun s ↦ by fin_cases s <;> rfl
    have hφu_eq : φ ∘ u = ![φ (u 0), φ (u 1)] := funext fun s ↦ by fin_cases s <;> rfl
    change (S.toGraph G₃).struct.interp 0 u ≤ (S.toGraph H₃).struct.interp 0 (φ ∘ u)
    rw [hφu_eq]; conv_lhs => rw [hu_eq]
    by_cases hx : (u 0).1 < G₃.numVerts
    · have hφx : φ (u 0) = S.baseVert H₃ (g ⟨(u 0).1, hx⟩) := dite_eq_left hx
      by_cases hy : (u 1).1 < G₃.numVerts
      · have hφy : φ (u 1) = S.baseVert H₃ (g ⟨(u 1).1, hy⟩) := dite_eq_left hy
        rw [hφx, hφy, S.toGraph_interp_base_base G₃ hx hy,
          S.toGraph_interp_base_base H₃ (g ⟨(u 0).1, hx⟩).2 (g ⟨(u 1).1, hy⟩).2]
      · let ty := S.intTriple G₃ (u 1) hy
        let jy := S.intOffset G₃ (u 1)
        have hφy : φ (u 1) = S.intVert H₃ (g ∘ ty) jy := dite_eq_right hy
        rw [hφx, hφy, S.toGraph_interp_base_int G₃ hx hy,
          S.toGraph_interp_base_int H₃ (g ⟨(u 0).1, hx⟩).2
            (S.not_isBase_intVert H₃ (g ∘ ty) jy),
          S.intTriple_intVert H₃ (g ∘ ty) jy, S.intOffset_intVert H₃ (g ∘ ty) jy]
        cases S.portOf jy with
        | none => exact le_rfl
        | some p =>
          dsimp only [Function.comp_apply]
          split_ifs with h1 h2
          · exact (S.cond1_mono (g.map_rel 0 ty)).2.2 jy
          · exact absurd (congrArg g h1) h2
          · exact S.zero_le_portToInt _ _
          · exact le_rfl
    · let tx := S.intTriple G₃ (u 0) hx
      let jx := S.intOffset G₃ (u 0)
      have hφx : φ (u 0) = S.intVert H₃ (g ∘ tx) jx := dite_eq_right hx
      by_cases hy : (u 1).1 < G₃.numVerts
      · have hφy : φ (u 1) = S.baseVert H₃ (g ⟨(u 1).1, hy⟩) := dite_eq_left hy
        rw [hφx, hφy, S.toGraph_interp_int_base G₃ hx hy,
          S.toGraph_interp_int_base H₃ (S.not_isBase_intVert H₃ (g ∘ tx) jx)
            (g ⟨(u 1).1, hy⟩).2,
          S.intTriple_intVert H₃ (g ∘ tx) jx, S.intOffset_intVert H₃ (g ∘ tx) jx]
        cases S.portOf jx with
        | none => exact le_rfl
        | some p =>
          dsimp only [Function.comp_apply]
          split_ifs with h1 h2
          · exact (S.cond1_mono (g.map_rel 0 tx)).2.1 jx
          · exact absurd (congrArg g h1) h2
          · exact S.zero_le_intToPort _ _
          · exact le_rfl
      · let ty := S.intTriple G₃ (u 1) hy
        let jy := S.intOffset G₃ (u 1)
        have hφy : φ (u 1) = S.intVert H₃ (g ∘ ty) jy := dite_eq_right hy
        rw [hφx, hφy, S.toGraph_interp_int_int G₃ hx hy,
          S.toGraph_interp_int_int H₃ (S.not_isBase_intVert H₃ (g ∘ tx) jx)
            (S.not_isBase_intVert H₃ (g ∘ ty) jy),
          S.intTriple_intVert H₃ (g ∘ tx) jx, S.intTriple_intVert H₃ (g ∘ ty) jy,
          S.intOffset_intVert H₃ (g ∘ tx) jx, S.intOffset_intVert H₃ (g ∘ ty) jy]
        split_ifs with h1 h2
        · exact (S.cond1_mono (g.map_rel 0 tx)).1 jx jy
        · exact absurd (congrArg (g ∘ ·) h1) h2
        · exact S.zero_le_intEdge _ _ _
        · exact le_rfl
  · rintro ⟨h₂⟩
    have hbase : ∀ x : Fin G₃.numVerts, (h₂ (S.baseVert G₃ x)).1 < H₃.numVerts :=
      fun x ↦ (S.cond2_base_iff G₃ H₃ h₂ (S.baseVert G₃ x)).mp x.2
    let g : Fin G₃.numVerts → Fin H₃.numVerts := fun x ↦ ⟨(h₂ (S.baseVert G₃ x)).1, hbase x⟩
    refine ⟨⟨g, fun r t ↦ ?_⟩⟩
    obtain rfl : r = 0 := Fin.eq_zero r
    let v := G₃.struct.interp 0 t
    have hint : ∀ j : Fin S.numInt, ¬ S.isBase H₃ (h₂ (S.intVert G₃ t j)) := fun j hb ↦
      S.not_isBase_intVert G₃ t j ((S.cond2_base_iff G₃ H₃ h₂ _).mpr hb)
    obtain ⟨j₀, hj₀, hnj₀⟩ := S.gadget_hasPort v 0
    let t' := S.intTriple H₃ (h₂ (S.intVert G₃ t j₀)) (hint j₀)
    let hf := h₂.comp (S.embedGadgetHom G₃ t)
    let portV (p : Fin 3) : Fin (S.gadgetGraph v).numVerts :=
      ⟨p.1, Nat.lt_add_right S.numInt p.2⟩
    let intV (j : Fin S.numInt) : Fin (S.gadgetGraph v).numVerts :=
      ⟨3 + j.1, Nat.add_lt_add_left j.2 3⟩
    have hintV_n3 : ∀ j, ¬ (intV j).1 < 3 := fun j ↦ by change ¬ 3 + j.1 < 3; omega
    have hintV_sub : ∀ (j : Fin S.numInt) (h : (intV j).1 - 3 < S.numInt),
        (⟨(intV j).1 - 3, h⟩ : Fin S.numInt) = j :=
      fun j _ ↦ Fin.ext (Nat.add_sub_cancel_left 3 j.1)
    have hf_port : ∀ p : Fin 3, hf (portV p) = S.baseVert H₃ (g (t p)) := fun p ↦ by
      have he : S.embedGadgetHom G₃ t (portV p) = S.baseVert G₃ (t p) := dite_eq_left p.2
      change h₂ (S.embedGadgetHom G₃ t (portV p)) = S.baseVert H₃ (g (t p))
      rw [he]; exact Fin.ext rfl
    have hf_int : ∀ j : Fin S.numInt, hf (intV j) = h₂ (S.intVert G₃ t j) := fun j ↦ by
      have he : S.embedGadgetHom G₃ t (intV j) = S.intVert G₃ t j :=
        (dite_eq_right (hintV_n3 j)).trans (congrArg (S.intVert G₃ t) (hintV_sub j _))
      exact congrArg h₂ he
    have hint_edge_zero : ∀ a c : Fin S.numInt,
        S.intTriple H₃ (h₂ (S.intVert G₃ t a)) (hint a) ≠
          S.intTriple H₃ (h₂ (S.intVert G₃ t c)) (hint c) →
        S.intEdge v a c = .zero := fun a c hne ↦ by
      have hle := hf.map_rel 0 ![intV a, intV c]
      have hco : hf ∘ ![intV a, intV c] = ![h₂ (S.intVert G₃ t a), h₂ (S.intVert G₃ t c)] :=
        funext fun s ↦ by fin_cases s <;> [exact hf_int a; exact hf_int c]
      have hl : (S.gadgetGraph v).struct.interp 0 ![intV a, intV c] = S.intEdge v a c := by
        rw [S.gadgetGraph_interp_int_int v 0 (hintV_n3 a) (hintV_n3 c),
          hintV_sub a _, hintV_sub c _]
      rw [hco, hl, S.cond4_inter_gadget_zero H₃ _ _ (hint a) (hint c) hne] at hle
      exact posetStar_eq_zero_of_le_zero hle
    have hsameJ : ∀ j : Fin S.numInt, S.portOf j ≠ none →
        S.intTriple H₃ (h₂ (S.intVert G₃ t j)) (hint j) = t' := by
      intro j hj
      obtain ⟨w, hw⟩ := S.gadget_intConnected v j₀ j (by simp [hj₀]) hj
      have hchain : ∀ (a : Fin S.numInt) (l : List (Fin S.numInt)),
          List.IsChain (fun j₁ j₂ ↦ S.intEdge v j₁ j₂ ≠ .zero ∨ S.intEdge v j₂ j₁ ≠ .zero)
            (a :: l) →
          ∀ b ∈ a :: l, S.intTriple H₃ (h₂ (S.intVert G₃ t b)) (hint b) =
            S.intTriple H₃ (h₂ (S.intVert G₃ t a)) (hint a) := by
        intro a l hch
        induction l generalizing a with
        | nil => intro b hb; rw [List.mem_singleton.mp hb]
        | cons c cs ih =>
          have hac : S.intTriple H₃ (h₂ (S.intVert G₃ t c)) (hint c) =
              S.intTriple H₃ (h₂ (S.intVert G₃ t a)) (hint a) := by
            by_contra hne
            rcases List.IsChain.rel hch with h1 | h2
            · exact h1 (hint_edge_zero a c (Ne.symm hne))
            · exact h2 (hint_edge_zero c a hne)
          intro b hb
          rcases List.mem_cons.mp hb with rfl | hb'
          · rfl
          · exact (ih c (List.IsChain.tail hch) b hb').trans hac
      exact hchain j₀ (w ++ [j]) hw j (by simp)
    let v' := H₃.struct.interp 0 t'
    have hportEdge : ∀ (j : Fin S.numInt) (p : Fin 3), S.portOf j = some p →
        (S.intToPort v j ≠ .zero ∨ S.portToInt v j ≠ .zero) →
        ∃ q : Fin 3, S.portOf (S.intOffset H₃ (h₂ (S.intVert G₃ t j))) = some q ∧
          t' q = g (t p) ∧
          S.intToPort v j ≤ S.intToPort v' (S.intOffset H₃ (h₂ (S.intVert G₃ t j))) ∧
          S.portToInt v j ≤ S.portToInt v' (S.intOffset H₃ (h₂ (S.intVert G₃ t j))) := by
      intro j p hjp hnz
      have htj : S.intTriple H₃ (h₂ (S.intVert G₃ t j)) (hint j) = t' :=
        hsameJ j (by simp [hjp])
      have hle1 := hf.map_rel 0 ![intV j, portV p]
      have hle2 := hf.map_rel 0 ![portV p, intV j]
      have hc1 : hf ∘ ![intV j, portV p] = ![h₂ (S.intVert G₃ t j), S.baseVert H₃ (g (t p))] :=
        funext fun s ↦ by fin_cases s <;> [exact hf_int j; exact hf_port p]
      have hc2 : hf ∘ ![portV p, intV j] = ![S.baseVert H₃ (g (t p)), h₂ (S.intVert G₃ t j)] :=
        funext fun s ↦ by fin_cases s <;> [exact hf_port p; exact hf_int j]
      have hl1 : (S.gadgetGraph v).struct.interp 0 ![intV j, portV p] = S.intToPort v j := by
        rw [S.gadgetGraph_interp_int_port v 0 (hintV_n3 j) p.2, hintV_sub j _, hjp, ite_eq_left rfl]
      have hl2 : (S.gadgetGraph v).struct.interp 0 ![portV p, intV j] = S.portToInt v j := by
        rw [S.gadgetGraph_interp_port_int v 0 p.2 (hintV_n3 j), hintV_sub j _, hjp, ite_eq_left rfl]
      have hbp : (S.baseVert H₃ (g (t p))).1 < H₃.numVerts := (g (t p)).2
      rw [hc1, hl1, S.toGraph_interp_int_base H₃ (hint j) hbp, htj] at hle1
      rw [hc2, hl2, S.toGraph_interp_base_int H₃ hbp (hint j), htj] at hle2
      cases hq : S.portOf (S.intOffset H₃ (h₂ (S.intVert G₃ t j))) with
      | none =>
        rw [hq] at hle1 hle2
        rcases hnz with h1 | h2
        · exact absurd (posetStar_eq_zero_of_le_zero hle1) h1
        · exact absurd (posetStar_eq_zero_of_le_zero hle2) h2
      | some q =>
        have hgp : (⟨(S.baseVert H₃ (g (t p))).1, hbp⟩ : Fin H₃.numVerts) = g (t p) := rfl
        rw [hq] at hle1 hle2; dsimp only at hle1 hle2; rw [hgp] at hle1 hle2
        by_cases htq : t' q = g (t p)
        · rw [ite_eq_left htq] at hle1 hle2
          exact ⟨q, rfl, htq, hle1, hle2⟩
        · rw [ite_eq_right htq] at hle1 hle2
          rcases hnz with h1 | h2
          · exact absurd (posetStar_eq_zero_of_le_zero hle1) h1
          · exact absurd (posetStar_eq_zero_of_le_zero hle2) h2
    have hcompSame : ∀ j : Fin S.numInt,
        Relation.ReflTransGen
          (fun a b ↦ S.intEdge v a b ≠ .zero ∨ S.intEdge v b a ≠ .zero) j₀ j →
        S.intTriple H₃ (h₂ (S.intVert G₃ t j)) (hint j) = t' := by
      intro j hrt
      induction hrt with
      | refl => rfl
      | @tail a b _ hab ih =>
        by_contra hne
        have hne' : S.intTriple H₃ (h₂ (S.intVert G₃ t b)) (hint b) ≠
            S.intTriple H₃ (h₂ (S.intVert G₃ t a)) (hint a) := by rwa [ih]
        rcases hab with h1 | h2
        · exact h1 (hint_edge_zero a b hne'.symm)
        · exact h2 (hint_edge_zero b a hne')
    classical
    let goodJ (j : Fin S.numInt) : Prop :=
      S.intTriple H₃ (h₂ (S.intVert G₃ t j)) (hint j) = t'
    have hgood_of_port : ∀ j : Fin S.numInt, S.portOf j ≠ none → goodJ j := hsameJ
    have hedge_cross_zero : ∀ j₁ j₂ : Fin S.numInt, goodJ j₁ → ¬ goodJ j₂ →
        S.intEdge v j₁ j₂ = .zero ∧ S.intEdge v j₂ j₁ = .zero := fun j₁ j₂ hg1 hg2 ↦ by
      have hne : S.intTriple H₃ (h₂ (S.intVert G₃ t j₁)) (hint j₁) ≠
          S.intTriple H₃ (h₂ (S.intVert G₃ t j₂)) (hint j₂) := fun e ↦ hg2 (e.symm.trans hg1)
      exact ⟨hint_edge_zero j₁ j₂ hne, hint_edge_zero j₂ j₁ hne.symm⟩
    have hgood_edge_le : ∀ j₁ j₂ : Fin S.numInt, goodJ j₁ → goodJ j₂ →
        S.intEdge v j₁ j₂ ≤ S.intEdge v'
          (S.intOffset H₃ (h₂ (S.intVert G₃ t j₁)))
          (S.intOffset H₃ (h₂ (S.intVert G₃ t j₂))) := fun j₁ j₂ hg1 hg2 ↦ by
      have hle := hf.map_rel 0 ![intV j₁, intV j₂]
      have hco : hf ∘ ![intV j₁, intV j₂] =
          ![h₂ (S.intVert G₃ t j₁), h₂ (S.intVert G₃ t j₂)] :=
        funext fun s ↦ by fin_cases s <;> [exact hf_int j₁; exact hf_int j₂]
      have hl : (S.gadgetGraph v).struct.interp 0 ![intV j₁, intV j₂] = S.intEdge v j₁ j₂ := by
        rw [S.gadgetGraph_interp_int_int v 0 (hintV_n3 j₁) (hintV_n3 j₂),
          hintV_sub j₁ _, hintV_sub j₂ _]
      rw [hco, hl, S.toGraph_interp_int_int H₃ (hint j₁) (hint j₂),
        ite_eq_left (hg1.trans hg2.symm), hg1] at hle
      exact hle
    -- Also build the split-port sub-gadget `A_split` on `{(j, p) | portOf j = some p, non-zero} ⊔
    -- {j | goodJ j}` so repeated entries in `t'` cannot merge distinct ports!
    let LeafT := { j : Fin S.numInt //
      S.portOf j ≠ none ∧ (S.intToPort v j ≠ .zero ∨ S.portToInt v j ≠ .zero) }
    let IntT := { j : Fin S.numInt // goodJ j }
    let eV := Fintype.equivFin (LeafT ⊕ IntT)
    let Asub : FinRelStruct FinSignature.dirGraphSig PosetStar :=
      { numVerts := Fintype.card (LeafT ⊕ IntT)
        struct :=
          { interp := fun _ u ↦
              match eV.symm (u 0), eV.symm (u 1) with
              | .inl _, .inl _ => S.baseEdge
              | .inl l, .inr j => if l.1 = j.1 then S.portToInt v j.1 else .zero
              | .inr j, .inl l => if l.1 = j.1 then S.intToPort v j.1 else .zero
              | .inr j₁, .inr j₂ => S.intEdge v j₁.1 j₂.1 } }
    let leafPortV (l : LeafT) : Fin 3 := (S.portOf l.1).get (Option.isSome_iff_ne_none.mpr l.2.1)
    have hleafPortV : ∀ l : LeafT, S.portOf l.1 = some (leafPortV l) := fun l ↦
      (Option.some_get _).symm
    let ψ₁Fun (x : Fin Asub.numVerts) : Fin (S.gadgetGraph v).numVerts :=
      match eV.symm x with
      | .inl l => ⟨(leafPortV l).1, Nat.lt_add_right S.numInt (leafPortV l).2⟩
      | .inr j => ⟨3 + j.1.1, Nat.add_lt_add_left j.1.2 3⟩
    let ψ₁ : Asub.struct.Hom (S.gadgetGraph v).struct :=
      { toFun := ψ₁Fun
        map_rel' := fun r (u : Fin 2 → Fin Asub.numVerts) ↦ by
          obtain rfl : r = 0 := Fin.eq_zero r
          have hco : ψ₁Fun ∘ u = ![ψ₁Fun (u 0), ψ₁Fun (u 1)] :=
            funext fun s ↦ by fin_cases s <;> rfl
          change Asub.struct.interp 0 u ≤ (S.gadgetGraph v).struct.interp 0 (ψ₁Fun ∘ u)
          rw [hco]
          dsimp only [Asub]
          cases hx0 : eV.symm (u 0) with
          | inl l₁ =>
            have h0 : ψ₁Fun (u 0) =
                ⟨(leafPortV l₁).1, Nat.lt_add_right S.numInt (leafPortV l₁).2⟩ := by
              dsimp only [ψ₁Fun]; rw [hx0]
            cases hx1 : eV.symm (u 1) with
            | inl l₂ =>
              have h1 : ψ₁Fun (u 1) =
                  ⟨(leafPortV l₂).1, Nat.lt_add_right S.numInt (leafPortV l₂).2⟩ := by
                dsimp only [ψ₁Fun]; rw [hx1]
              rw [h0, h1, S.gadgetGraph_interp_port_port v 0 (leafPortV l₁).2 (leafPortV l₂).2]
            | inr j =>
              have h1 : ψ₁Fun (u 1) = ⟨3 + j.1.1, Nat.add_lt_add_left j.1.2 3⟩ := by
                dsimp only [ψ₁Fun]; rw [hx1]
              have hn : ¬ (⟨3 + j.1.1, Nat.add_lt_add_left j.1.2 3⟩ :
                  Fin (S.gadgetGraph v).numVerts).1 < 3 := by
                change ¬ 3 + j.1.1 < 3; omega
              rw [h0, h1, S.gadgetGraph_interp_port_int v 0 (leafPortV l₁).2 hn]
              have hj : (⟨3 + j.1.1 - 3,
                  Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp hn)
                    (Nat.add_lt_add_left j.1.2 3)⟩ : Fin S.numInt) = j.1 :=
                Fin.ext (Nat.add_sub_cancel_left 3 j.1.1)
              rw [hj]; dsimp only
              by_cases h1' : l₁.1 = j.1
              · have h2' : S.portOf j.1 = some (leafPortV l₁) := h1' ▸ hleafPortV l₁
                rw [ite_eq_left h1', ite_eq_left h2']
              · rw [ite_eq_right h1']
                split_ifs <;> [exact S.zero_le_portToInt _ _; exact le_rfl]
          | inr j₁ =>
            have h0 : ψ₁Fun (u 0) = ⟨3 + j₁.1.1, Nat.add_lt_add_left j₁.1.2 3⟩ := by
              dsimp only [ψ₁Fun]; rw [hx0]
            have hn1 : ¬ (⟨3 + j₁.1.1, Nat.add_lt_add_left j₁.1.2 3⟩ :
                Fin (S.gadgetGraph v).numVerts).1 < 3 := by
              change ¬ 3 + j₁.1.1 < 3; omega
            have hj1 : (⟨3 + j₁.1.1 - 3,
                Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp hn1)
                  (Nat.add_lt_add_left j₁.1.2 3)⟩ : Fin S.numInt) = j₁.1 :=
              Fin.ext (Nat.add_sub_cancel_left 3 j₁.1.1)
            cases hx1 : eV.symm (u 1) with
            | inl l =>
              have h1 : ψ₁Fun (u 1) =
                  ⟨(leafPortV l).1, Nat.lt_add_right S.numInt (leafPortV l).2⟩ := by
                dsimp only [ψ₁Fun]; rw [hx1]
              rw [h0, h1, S.gadgetGraph_interp_int_port v 0 hn1 (leafPortV l).2, hj1]
              dsimp only
              by_cases h1' : l.1 = j₁.1
              · have h2' : S.portOf j₁.1 = some (leafPortV l) := h1' ▸ hleafPortV l
                rw [ite_eq_left h1', ite_eq_left h2']
              · rw [ite_eq_right h1']
                split_ifs <;> [exact S.zero_le_intToPort _ _; exact le_rfl]
            | inr j₂ =>
              have h1 : ψ₁Fun (u 1) = ⟨3 + j₂.1.1, Nat.add_lt_add_left j₂.1.2 3⟩ := by
                dsimp only [ψ₁Fun]; rw [hx1]
              have hn2 : ¬ (⟨3 + j₂.1.1, Nat.add_lt_add_left j₂.1.2 3⟩ :
                  Fin (S.gadgetGraph v).numVerts).1 < 3 := by
                change ¬ 3 + j₂.1.1 < 3; omega
              have hj2 : (⟨3 + j₂.1.1 - 3,
                  Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp hn2)
                    (Nat.add_lt_add_left j₂.1.2 3)⟩ : Fin S.numInt) = j₂.1 :=
                Fin.ext (Nat.add_sub_cancel_left 3 j₂.1.1)
              rw [h0, h1, S.gadgetGraph_interp_int_int v 0 hn1 hn2, hj1, hj2] }
    have hleafImg : ∀ l : LeafT,
        ∃ q : Fin 3, S.portOf (S.intOffset H₃ (h₂ (S.intVert G₃ t l.1))) = some q ∧
          t' q = g (t (leafPortV l)) ∧
          S.intToPort v l.1 ≤ S.intToPort v' (S.intOffset H₃ (h₂ (S.intVert G₃ t l.1))) ∧
          S.portToInt v l.1 ≤ S.portToInt v' (S.intOffset H₃ (h₂ (S.intVert G₃ t l.1))) :=
      fun l ↦ hportEdge l.1 (leafPortV l) (hleafPortV l) l.2.2
    let jOff (j : Fin S.numInt) : Fin S.numInt := S.intOffset H₃ (h₂ (S.intVert G₃ t j))
    let ψ₂Fun (x : Fin Asub.numVerts) : Fin (S.gadgetGraph v').numVerts :=
      match eV.symm x with
      | .inl l => ⟨(hleafImg l).choose.1, Nat.lt_add_right S.numInt (hleafImg l).choose.2⟩
      | .inr j => ⟨3 + (jOff j.1).1, Nat.add_lt_add_left (jOff j.1).2 3⟩
    let ψ₂ : Asub.struct.Hom (S.gadgetGraph v').struct :=
      { toFun := ψ₂Fun
        map_rel' := fun r (u : Fin 2 → Fin Asub.numVerts) ↦ by
          obtain rfl : r = 0 := Fin.eq_zero r
          have hco : ψ₂Fun ∘ u = ![ψ₂Fun (u 0), ψ₂Fun (u 1)] :=
            funext fun s ↦ by fin_cases s <;> rfl
          change Asub.struct.interp 0 u ≤ (S.gadgetGraph v').struct.interp 0 (ψ₂Fun ∘ u)
          rw [hco]
          dsimp only [Asub]
          cases hx0 : eV.symm (u 0) with
          | inl l₁ =>
            have h0 : ψ₂Fun (u 0) =
                ⟨(hleafImg l₁).choose.1, Nat.lt_add_right S.numInt (hleafImg l₁).choose.2⟩ := by
              dsimp only [ψ₂Fun]; rw [hx0]
            cases hx1 : eV.symm (u 1) with
            | inl l₂ =>
              have h1 : ψ₂Fun (u 1) =
                  ⟨(hleafImg l₂).choose.1, Nat.lt_add_right S.numInt (hleafImg l₂).choose.2⟩ := by
                dsimp only [ψ₂Fun]; rw [hx1]
              rw [h0, h1,
                S.gadgetGraph_interp_port_port v' 0 (hleafImg l₁).choose.2 (hleafImg l₂).choose.2]
            | inr j =>
              have h1 : ψ₂Fun (u 1) =
                  ⟨3 + (jOff j.1).1, Nat.add_lt_add_left (jOff j.1).2 3⟩ := by
                dsimp only [ψ₂Fun]; rw [hx1]
              have hn : ¬ (⟨3 + (jOff j.1).1, Nat.add_lt_add_left (jOff j.1).2 3⟩ :
                  Fin (S.gadgetGraph v').numVerts).1 < 3 := by
                change ¬ 3 + (jOff j.1).1 < 3; omega
              have hj : (⟨3 + (jOff j.1).1 - 3,
                  Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp hn)
                    (Nat.add_lt_add_left (jOff j.1).2 3)⟩ : Fin S.numInt) = jOff j.1 :=
                Fin.ext (Nat.add_sub_cancel_left 3 (jOff j.1).1)
              rw [h0, h1, S.gadgetGraph_interp_port_int v' 0 (hleafImg l₁).choose.2 hn, hj]
              dsimp only
              by_cases h1' : l₁.1 = j.1
              · have h2' : S.portOf (jOff j.1) = some (hleafImg l₁).choose :=
                  h1' ▸ (hleafImg l₁).choose_spec.1
                rw [ite_eq_left h1', ite_eq_left h2']
                exact h1' ▸ (hleafImg l₁).choose_spec.2.2.2
              · rw [ite_eq_right h1']
                split_ifs <;> [exact S.zero_le_portToInt _ _; exact le_rfl]
          | inr j₁ =>
            have h0 : ψ₂Fun (u 0) =
                ⟨3 + (jOff j₁.1).1, Nat.add_lt_add_left (jOff j₁.1).2 3⟩ := by
              dsimp only [ψ₂Fun]; rw [hx0]
            have hn1 : ¬ (⟨3 + (jOff j₁.1).1, Nat.add_lt_add_left (jOff j₁.1).2 3⟩ :
                Fin (S.gadgetGraph v').numVerts).1 < 3 := by
              change ¬ 3 + (jOff j₁.1).1 < 3; omega
            have hj1 : (⟨3 + (jOff j₁.1).1 - 3,
                Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp hn1)
                  (Nat.add_lt_add_left (jOff j₁.1).2 3)⟩ : Fin S.numInt) = jOff j₁.1 :=
              Fin.ext (Nat.add_sub_cancel_left 3 (jOff j₁.1).1)
            cases hx1 : eV.symm (u 1) with
            | inl l =>
              have h1 : ψ₂Fun (u 1) =
                  ⟨(hleafImg l).choose.1, Nat.lt_add_right S.numInt (hleafImg l).choose.2⟩ := by
                dsimp only [ψ₂Fun]; rw [hx1]
              rw [h0, h1, S.gadgetGraph_interp_int_port v' 0 hn1 (hleafImg l).choose.2, hj1]
              dsimp only
              by_cases h1' : l.1 = j₁.1
              · have h2' : S.portOf (jOff j₁.1) = some (hleafImg l).choose :=
                  h1' ▸ (hleafImg l).choose_spec.1
                rw [ite_eq_left h1', ite_eq_left h2']
                exact h1' ▸ (hleafImg l).choose_spec.2.2.1
              · rw [ite_eq_right h1']
                split_ifs <;> [exact S.zero_le_intToPort _ _; exact le_rfl]
            | inr j₂ =>
              have h1 : ψ₂Fun (u 1) =
                  ⟨3 + (jOff j₂.1).1, Nat.add_lt_add_left (jOff j₂.1).2 3⟩ := by
                dsimp only [ψ₂Fun]; rw [hx1]
              have hn2 : ¬ (⟨3 + (jOff j₂.1).1, Nat.add_lt_add_left (jOff j₂.1).2 3⟩ :
                  Fin (S.gadgetGraph v').numVerts).1 < 3 := by
                change ¬ 3 + (jOff j₂.1).1 < 3; omega
              have hj2 : (⟨3 + (jOff j₂.1).1 - 3,
                  Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp hn2)
                    (Nat.add_lt_add_left (jOff j₂.1).2 3)⟩ : Fin S.numInt) = jOff j₂.1 :=
                Fin.ext (Nat.add_sub_cancel_left 3 (jOff j₂.1).1)
              rw [h0, h1, S.gadgetGraph_interp_int_int v' 0 hn1 hn2, hj1, hj2]
              exact hgood_edge_le j₁.1 j₂.1 j₁.2 j₂.2 }
    have hψ₁_inl : ∀ l : LeafT, (ψ₁ (eV (.inl l))).1 = (leafPortV l).1 := fun l ↦ by
      change (ψ₁Fun (eV (.inl l))).1 = _; simp [ψ₁Fun]
    have hψ₁_inr : ∀ j : IntT, (ψ₁ (eV (.inr j))).1 = 3 + j.1.1 := fun j ↦ by
      change (ψ₁Fun (eV (.inr j))).1 = _; simp [ψ₁Fun]
    have hψ₂_inl : ∀ l : LeafT, (ψ₂ (eV (.inl l))).1 = (hleafImg l).choose.1 := fun l ↦ by
      change (ψ₂Fun (eV (.inl l))).1 = _; simp [ψ₂Fun]
    have hconnA : S.IsInternallyConnected Asub ψ₁ := by
      intro a b ha hb
      have hpa : (ψ₁ a).1 < 3 := ha
      have hpb : (ψ₁ b).1 < 3 := hb
      cases hxa : eV.symm a with
      | inr j =>
        have hae : a = eV (.inr j) := by rw [← hxa, Equiv.apply_symm_apply]
        rw [hae, hψ₁_inr] at hpa; omega
      | inl la =>
        cases hxb : eV.symm b with
        | inr j =>
          have hbe : b = eV (.inr j) := by rw [← hxb, Equiv.apply_symm_apply]
          rw [hbe, hψ₁_inr] at hpb; omega
        | inl lb =>
          obtain ⟨w, hw⟩ := S.gadget_intConnected v la.1 lb.1 la.2.1 lb.2.1
          have hw_good : ∀ j ∈ la.1 :: (w ++ [lb.1]), goodJ j := by
            have hgla : goodJ la.1 := hgood_of_port la.1 la.2.1
            suffices ∀ (c : Fin S.numInt) (l : List (Fin S.numInt)),
                List.IsChain (fun j₁ j₂ ↦ S.intEdge v j₁ j₂ ≠ .zero ∨ S.intEdge v j₂ j₁ ≠ .zero)
                  (c :: l) → goodJ c → ∀ j ∈ c :: l, goodJ j from
              this la.1 (w ++ [lb.1]) hw hgla
            intro c l hch hgc
            induction l generalizing c with
            | nil => intro j hj; rwa [List.mem_singleton.mp hj]
            | cons d ds ih =>
              have hgd : goodJ d := by
                by_contra hng
                have hz := hedge_cross_zero c d hgc hng
                rcases List.IsChain.rel hch with h1 | h2
                · exact h1 hz.1
                · exact h2 hz.2
              intro j hj
              rcases List.mem_cons.mp hj with rfl | hj'
              · exact hgc
              · exact ih d (List.IsChain.tail hch) hgd j hj'
          let inner : List (Fin Asub.numVerts) :=
            (la.1 :: (w ++ [lb.1])).attach.map fun q ↦ eV (.inr ⟨q.1, hw_good q.1 q.2⟩)
          refine ⟨inner, by simp [inner], fun x hx ↦ ?_, ?_⟩
          · rcases List.mem_map.mp hx with ⟨q, _, rfl⟩
            rw [BulinData.isGadgetPort_iff, hψ₁_inr]; omega
          · have hstA : Asub.struct.interp 0 ![a, eV (.inr ⟨la.1, hw_good la.1 (by simp)⟩)] ≠
                .zero ∨
              Asub.struct.interp 0 ![eV (.inr ⟨la.1, hw_good la.1 (by simp)⟩), a] ≠ .zero := by
              dsimp only [Asub]
              simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hxa,
                Equiv.symm_apply_apply, ↓reduceIte]
              exact la.2.2.symm
            have hstB : Asub.struct.interp 0 ![eV (.inr ⟨lb.1, hw_good lb.1 (by simp)⟩), b] ≠
                .zero ∨
              Asub.struct.interp 0 ![b, eV (.inr ⟨lb.1, hw_good lb.1 (by simp)⟩)] ≠ .zero := by
              dsimp only [Asub]
              simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hxb,
                Equiv.symm_apply_apply, ↓reduceIte]
              exact lb.2.2
            have hmid : List.IsChain (fun u₁ u₂ ↦
                Asub.struct.interp 0 ![u₁, u₂] ≠ .zero ∨ Asub.struct.interp 0 ![u₂, u₁] ≠ .zero)
                inner := by
              dsimp [inner]
              rw [List.isChain_map]
              have hwa : List.IsChain
                  (fun q₁ q₂ : {j // j ∈ la.1 :: (w ++ [lb.1])} ↦
                    S.intEdge v q₁.1 q₂.1 ≠ .zero ∨ S.intEdge v q₂.1 q₁.1 ≠ .zero)
                  (la.1 :: (w ++ [lb.1])).attach := by
                have hmap : (la.1 :: (w ++ [lb.1])).attach.map Subtype.val =
                    la.1 :: (w ++ [lb.1]) := by simp
                exact (List.isChain_map (f := Subtype.val)
                  (R := fun a b ↦ S.intEdge v a b ≠ .zero ∨ S.intEdge v b a ≠ .zero)).mp
                  (hmap.symm ▸ hw)
              exact hwa.imp fun q₁ q₂ h ↦ by simpa [Asub] using h
            have htail : List.IsChain (fun u₁ u₂ ↦
                Asub.struct.interp 0 ![u₁, u₂] ≠ .zero ∨ Asub.struct.interp 0 ![u₂, u₁] ≠ .zero)
                (inner ++ [b]) := by
              rw [List.isChain_append]
              refine ⟨hmid, List.isChain_singleton b, fun x hx y hy ↦ ?_⟩
              have hy' : y = b := by
                simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy; exact hy.symm
              have hlast_base : (la.1 :: (w ++ [lb.1])).attach.getLast? =
                  some ⟨lb.1, by simp⟩ := by
                have hmap : (la.1 :: (w ++ [lb.1])).attach.map Subtype.val =
                    la.1 :: (w ++ [lb.1]) := by simp
                have hval : ((la.1 :: (w ++ [lb.1])).attach.getLast?).map Subtype.val =
                    some lb.1 := by
                  rw [← List.getLast?_map, hmap, ← List.cons_append, List.getLast?_concat]
                cases hg : (la.1 :: (w ++ [lb.1])).attach.getLast? with
                | none => rw [hg] at hval; cases hval
                | some r =>
                  rw [hg] at hval
                  exact congrArg some (Subtype.ext (Option.some.inj hval))
              have hx' : x = eV (.inr ⟨lb.1, hw_good lb.1 (by simp)⟩) := by
                dsimp [inner] at hx
                rw [List.getLast?_map, hlast_base] at hx
                simp only [Option.map_some, Option.mem_def, Option.some.injEq] at hx
                exact hx.symm
              subst hx' hy'; exact hstB
            have hinner_eq : inner = eV (.inr ⟨la.1, hw_good la.1 (by simp)⟩) ::
                ((w ++ [lb.1]).attach.map fun q ↦
                  eV (.inr ⟨q.1, hw_good q.1 (List.mem_cons_of_mem _ q.2)⟩)) := by
              simp [inner]
            rw [hinner_eq] at htail ⊢
            exact List.IsChain.cons_cons hstA htail
    let mkLeaf (p : Fin 3) : LeafT :=
      let h := S.gadget_hasPort v p
      ⟨h.choose, by simp [h.choose_spec.1], h.choose_spec.2⟩
    have hmkP : ∀ p : Fin 3, leafPortV (mkLeaf p) = p := fun p ↦
      Option.some.inj ((hleafPortV (mkLeaf p)).symm.trans (S.gadget_hasPort v p).choose_spec.1)
    have hfx : ∀ a : Fin Asub.numVerts, S.isGadgetPort (ψ₁ a) → (ψ₁ a).1 = (ψ₂ a).1 :=
      (S.cond5_port_compat Asub v v' ψ₁ ψ₂ hconnA).resolve_left fun hcoll ↦ by
        have hp0 : S.isGadgetPort (ψ₁ (eV (.inl (mkLeaf 0)))) := by
          rw [BulinData.isGadgetPort_iff, hψ₁_inl, hmkP]; decide
        have hp1 : S.isGadgetPort (ψ₁ (eV (.inl (mkLeaf 1)))) := by
          rw [BulinData.isGadgetPort_iff, hψ₁_inl, hmkP]; decide
        have h01 := congrArg Fin.val (hcoll _ _ hp0 hp1).1
        rw [hψ₁_inl, hψ₁_inl, hmkP, hmkP] at h01
        exact absurd h01 (by decide)
    have hleaf_choose : ∀ l : LeafT, (hleafImg l).choose = leafPortV l := fun l ↦ by
      have hpl : S.isGadgetPort (ψ₁ (eV (.inl l))) := by
        rw [BulinData.isGadgetPort_iff, hψ₁_inl]; exact (leafPortV l).2
      have he := hfx (eV (.inl l)) hpl
      rw [hψ₁_inl, hψ₂_inl] at he
      exact Fin.ext he.symm
    have ht'_eq : t' = g ∘ t := funext fun p ↦ by
      have hspec := (hleafImg (mkLeaf p)).choose_spec.2.1
      rw [hleaf_choose (mkLeaf p), hmkP p] at hspec
      exact hspec
    suffices hhom : Nonempty ((S.gadgetGraph v).struct.Hom (S.gadgetGraph v').struct) by
      have hvle : v ≤ v' := (S.cond1_order_iff v v').mpr hhom
      simpa [v', ht'_eq] using hvle
    let θ (u : Fin (S.gadgetGraph v).numVerts) : Fin (S.gadgetGraph v').numVerts :=
      if hu : u.1 < 3 then ⟨u.1, Nat.lt_add_right S.numInt hu⟩
      else
        let j : Fin S.numInt := ⟨u.1 - 3, Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp hu) u.2⟩
        if goodJ j then ⟨3 + (S.intOffset H₃ (h₂ (S.intVert G₃ t j))).1,
          Nat.add_lt_add_left (S.intOffset H₃ (h₂ (S.intVert G₃ t j))).2 3⟩
        else ⟨3, Nat.add_lt_add_left S.numInt_pos 3⟩
    have hθ_int_n3 : ∀ {w : Fin (S.gadgetGraph v).numVerts}, ¬ w.1 < 3 → ¬ (θ w).1 < 3 := by
      intro w hw; dsimp only [θ]; rw [dite_eq_right hw]
      split_ifs
      · exact fun h ↦ by change 3 + _ < 3 at h; omega
      · exact fun h ↦ by change 3 < 3 at h; omega
    have hθ_sub : ∀ {w : Fin (S.gadgetGraph v).numVerts} (hw : ¬ w.1 < 3),
        goodJ ⟨w.1 - 3, Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp hw) w.2⟩ →
        (⟨(θ w).1 - 3,
          Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp (hθ_int_n3 hw)) (θ w).2⟩ : Fin S.numInt) =
        S.intOffset H₃ (h₂ (S.intVert G₃ t
          ⟨w.1 - 3, Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp hw) w.2⟩)) := by
      intro w hw hgw
      have hθw : θ w = ⟨3 + (jOff ⟨w.1 - 3,
          Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp hw) w.2⟩).1,
        Nat.add_lt_add_left (jOff ⟨w.1 - 3,
          Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp hw) w.2⟩).2 3⟩ := by
        dsimp only [θ]; rw [dite_eq_right hw]; exact ite_eq_left hgw
      exact Fin.ext ((congrArg (fun z : Fin _ ↦ z.1 - 3) hθw).trans
        (Nat.add_sub_cancel_left 3 _))
    refine ⟨⟨θ, fun r (u : Fin 2 → Fin (S.gadgetGraph v).numVerts) ↦ ?_⟩⟩
    obtain rfl : r = 0 := Fin.eq_zero r
    rw [BulinData.gadgetGraph_interp, BulinData.gadgetGraph_interp]
    dsimp only [Function.comp_apply]
    by_cases hx : (u 0).1 < 3
    · have hθx : (θ (u 0)).1 = (u 0).1 := congrArg Fin.val (dite_eq_left hx)
      have hθx3 : (θ (u 0)).1 < 3 := hθx.symm ▸ hx
      rw [dite_eq_left hx, dite_eq_left hθx3]
      by_cases hy : (u 1).1 < 3
      · have hθy3 : (θ (u 1)).1 < 3 := (congrArg Fin.val (dite_eq_left hy)).symm ▸ hy
        rw [dite_eq_left hy, dite_eq_left hθy3]
      · let jy : Fin S.numInt :=
          ⟨(u 1).1 - 3, Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp hy) (u 1).2⟩
        rw [dite_eq_right hy, dite_eq_right (hθ_int_n3 hy)]
        by_cases hp : S.portOf jy = some ⟨(u 0).1, hx⟩
        · rw [ite_eq_left hp]
          by_cases hnz : S.portToInt v jy = .zero
          · rw [hnz]; split_ifs <;> [exact S.zero_le_portToInt _ _; exact le_rfl]
          · have hgy : goodJ jy := hgood_of_port jy (by simp [hp])
            let l : LeafT := ⟨jy, by simp [hp], Or.inr hnz⟩
            have hlp : leafPortV l = ⟨(u 0).1, hx⟩ :=
              Option.some.inj ((hleafPortV l).symm.trans hp)
            have hqport : S.portOf (S.intOffset H₃ (h₂ (S.intVert G₃ t jy))) =
                some ⟨(θ (u 0)).1, hθx3⟩ := by
              have h1 := hleaf_choose l ▸ (hleafImg l).choose_spec.1
              rw [hlp] at h1
              exact h1.trans (congrArg some (Fin.ext hθx.symm))
            rw [hθ_sub hy hgy, ite_eq_left hqport]
            exact (hleafImg l).choose_spec.2.2.2
        · rw [ite_eq_right hp]; split_ifs <;> [exact S.zero_le_portToInt _ _; exact le_rfl]
    · let jx : Fin S.numInt :=
        ⟨(u 0).1 - 3, Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp hx) (u 0).2⟩
      rw [dite_eq_right hx, dite_eq_right (hθ_int_n3 hx)]
      by_cases hy : (u 1).1 < 3
      · have hθy : (θ (u 1)).1 = (u 1).1 := congrArg Fin.val (dite_eq_left hy)
        have hθy3 : (θ (u 1)).1 < 3 := hθy.symm ▸ hy
        rw [dite_eq_left hy, dite_eq_left hθy3]
        by_cases hp : S.portOf jx = some ⟨(u 1).1, hy⟩
        · rw [ite_eq_left hp]
          by_cases hnz : S.intToPort v jx = .zero
          · rw [hnz]; split_ifs <;> [exact S.zero_le_intToPort _ _; exact le_rfl]
          · have hgx : goodJ jx := hgood_of_port jx (by simp [hp])
            let l : LeafT := ⟨jx, by simp [hp], Or.inl hnz⟩
            have hlp : leafPortV l = ⟨(u 1).1, hy⟩ :=
              Option.some.inj ((hleafPortV l).symm.trans hp)
            have hqport : S.portOf (S.intOffset H₃ (h₂ (S.intVert G₃ t jx))) =
                some ⟨(θ (u 1)).1, hθy3⟩ := by
              have h1 := hleaf_choose l ▸ (hleafImg l).choose_spec.1
              rw [hlp] at h1
              exact h1.trans (congrArg some (Fin.ext hθy.symm))
            rw [hθ_sub hx hgx, ite_eq_left hqport]
            exact (hleafImg l).choose_spec.2.2.1
        · rw [ite_eq_right hp]; split_ifs <;> [exact S.zero_le_intToPort _ _; exact le_rfl]
      · let jy : Fin S.numInt :=
          ⟨(u 1).1 - 3, Nat.sub_lt_left_of_lt_add (Nat.not_lt.mp hy) (u 1).2⟩
        rw [dite_eq_right hy, dite_eq_right (hθ_int_n3 hy)]
        by_cases hgx : goodJ jx
        · by_cases hgy : goodJ jy
          · rw [hθ_sub hx hgx, hθ_sub hy hgy]
            exact hgood_edge_le jx jy hgx hgy
          · rw [(hedge_cross_zero jx jy hgx hgy).1]
            exact S.zero_le_intEdge _ _ _
        · have hz : S.intEdge v jx jy = .zero := by
            by_contra hnz
            exact hgx (hcompSame jx (S.gadget_nonIso_conn v j₀ jx jy (by simp [hj₀]) hnz))
          rw [hz]
          exact S.zero_le_intEdge _ _ _

end BulinGadgetScheme

end Papers.arxiv_2107_13809

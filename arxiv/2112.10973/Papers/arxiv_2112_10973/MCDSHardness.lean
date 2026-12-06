module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yosuke Mizutani, Annie Staker, Blair D.
   Sullivan, "Minimizing Congestion for Balanced Dominators", arXiv:2112.10973,
   https://arxiv.org/abs/2112.10973, DOI: https://doi.org/10.1145/3534678.3539371. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_10973.Regularization
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Tactic.Linarith

/-!
# Theorem `thm:hardness-mac`: NP-Hardness of Minimum Congestion Dominating Set (`MCDS`)

Formalizes Theorem `thm:hardness-mac` (`main.tex:432-445`) of *Minimizing Congestion for Balanced
Dominators* (`arXiv:2112.10973`) unconditionally under standard Lean axioms:

1. Defines `MCDSInstance`, its binary encoding `encMCDSInstance`, the decision problem `MCDS`,
   and its `r = 1` specialization `MCDSRadiusOne`.
2. Implements and verifies the paper's polynomial-time reduction `regularDomToMCDS` from
   `RegularDominatingSet` to `MCDSRadiusOne` (and `MCDS`), using
   `avgRCongestion_one_of_isRegularOfDegree`.
3. Composes with `RegularDominatingSet_npHard` to prove `MCDSRadiusOne_npHard` and `MCDS_npHard`.
-/

public section

namespace Papers.arxiv_2112_10973

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-- Executable test checking whether `G` is nonempty and regular. -/
private def isRegularGraphBool (G : Graph) : Bool :=
  match G.distinctVertices with
  | [] => false
  | v0 :: rest =>
    let d := vertexDegBool G v0
    rest.all fun v ↦ decide (vertexDegBool G v = d)

/-- `isRegularGraphBool G = true` iff `G.vertices ≠ []` and `G.induced` is regular. -/
private theorem isRegularGraphBool_eq_true_iff (G : Graph) :
    isRegularGraphBool G = true ↔
      G.vertices ≠ [] ∧ ∃ d : ℕ, G.induced.IsRegularOfDegree d := by
  unfold isRegularGraphBool
  cases hdv : G.distinctVertices with
  | nil =>
    have hempty : G.vertices = [] := by
      cases hv : G.vertices with
      | nil => rfl
      | cons a _ =>
        have hmem : a ∈ G.distinctVertices :=
          Graph.mem_distinctVertices.mpr (hv ▸ List.mem_cons_self)
        rw [hdv] at hmem
        simp at hmem
    simp [hempty]
  | cons v0 rest =>
    have hv0 : v0 ∈ G.vertices := Graph.mem_distinctVertices.mp (hdv ▸ List.mem_cons_self)
    have hne : G.vertices ≠ [] := fun h ↦ by simp [h] at hv0
    simp only [List.all_eq_true, decide_eq_true_eq, hne, ne_eq, not_false_eq_true, true_and]
    constructor
    · intro hall
      refine ⟨vertexDegBool G v0, fun u ↦ ?_⟩
      have hu_mem : u.1 ∈ G.distinctVertices := Graph.mem_distinctVertices.mpr u.2
      rw [hdv, List.mem_cons] at hu_mem
      rw [← vertexDegBool_eq_degree G u.2]
      rcases hu_mem with rfl | hu_rest
      · rfl
      · exact hall u.1 hu_rest
    · rintro ⟨d, hreg⟩ v hv_rest
      have hv : v ∈ G.vertices :=
        Graph.mem_distinctVertices.mp (hdv ▸ List.mem_cons_of_mem v0 hv_rest)
      exact ((vertexDegBool_eq_degree G hv).trans (hreg ⟨v, hv⟩)).trans
        ((vertexDegBool_eq_degree G hv0).trans (hreg ⟨v0, hv0⟩)).symm

/-- Polynomial-time certificate for `isRegularGraphBool`. -/
private theorem computableInPolyTime_isRegularGraphBool :
    ComputableInPolyTime isRegularGraphBool encGraph encBool := by
  have heq : isRegularGraphBool = fun G : Graph ↦
      !G.distinctVertices.isEmpty &&
        G.distinctVertices.all fun v ↦
          decide (vertexDegBool G v = vertexDegBool G (G.distinctVertices.getD 0 0)) := by
    funext G
    unfold isRegularGraphBool
    cases hdv : G.distinctVertices with
    | nil => simp
    | cons v0 rest => simp [List.getD]
  rw [heq]
  have hdist := Graph.computableInPolyTime_distinctVertices
  have hne : ComputableInPolyTime (fun G : Graph ↦ !G.distinctVertices.isEmpty)
      encGraph encBool := by
    have h1 : ComputableInPolyTime (fun G : Graph ↦ G.distinctVertices.isEmpty)
        encGraph encBool := (listIsEmpty' encNat).comp hdist
    fun_prop
  have hd0 : ComputableInPolyTime (fun G : Graph ↦ vertexDegBool G (G.distinctVertices.getD 0 0))
      encGraph encUnary := by
    have hv0 : ComputableInPolyTime (fun G : Graph ↦ G.distinctVertices.getD 0 0)
        encGraph encNat := listGetDWithInput hdist (const 0) 0
    exact computableInPolyTime_vertexDegBool.comp (id'.prod hv0)
  have htest : ComputableInPolyTime
      (fun p : Graph × ℕ ↦
        decide (vertexDegBool p.1 p.2 = vertexDegBool p.1 (p.1.distinctVertices.getD 0 0)))
      (encPair encGraph encNat) encBool := by
    have hl : ComputableInPolyTime (fun p : Graph × ℕ ↦ vertexDegBool p.1 p.2)
        (encPair encGraph encNat) encUnary := computableInPolyTime_vertexDegBool
    have hr : ComputableInPolyTime
        (fun p : Graph × ℕ ↦ vertexDegBool p.1 (p.1.distinctVertices.getD 0 0))
        (encPair encGraph encNat) encUnary := hd0.comp (by fun_prop)
    fun_prop
  have hall : ComputableInPolyTime
      (fun G : Graph ↦ G.distinctVertices.all fun v ↦
        decide (vertexDegBool G v = vertexDegBool G (G.distinctVertices.getD 0 0)))
      encGraph encBool := allWithInput hdist htest
  fun_prop

/-- Equivalence between `Cslib.Complexity.DominatingSet` and `IsRDominatingSet G.induced 1`
of cardinality at most `k` (for `k ≤ |V(G)|`). -/
private theorem mem_DominatingSet_iff_exists_induced {G : Graph} {k : ℕ} :
    (⟨G, k⟩ : DominatingSetInstance) ∈ DominatingSet ↔
      k ≤ Fintype.card {v // v ∈ G.vertices} ∧
      ∃ D : Finset {v // v ∈ G.vertices},
        IsRDominatingSet G.induced 1 D ∧ D.card ≤ k := by
  classical
  have hcardV : Fintype.card {v // v ∈ G.vertices} = G.vertices.toFinset.card :=
    Graph.card_vertexSubtype G
  rw [mem_DominatingSet_iff_exists_card_le, hcardV]
  constructor
  · rintro ⟨hk, S, hSV, hdom, hScard⟩
    refine ⟨hk, S.attach.image fun x ↦ ⟨x.1, hSV x.1 x.2⟩, ?_, ?_⟩
    · rw [isRDominatingSet_one_iff_isDominatingSet, SimpleGraph.isDominatingSet_iff]
      intro ⟨v, hv⟩
      rcases hdom v hv with hvS | ⟨s, hsS, hadj⟩
      · exact Or.inl (Finset.mem_coe.mpr (Finset.mem_image.mpr
          ⟨⟨v, hvS⟩, Finset.mem_attach _ _, rfl⟩))
      · exact Or.inr ⟨⟨s, hSV s hsS⟩, Finset.mem_coe.mpr (Finset.mem_image.mpr
          ⟨⟨s, hsS⟩, Finset.mem_attach _ _, rfl⟩), hadj⟩
    · exact Finset.card_image_le.trans (by simp [hScard])
  · rintro ⟨hk, D, hdom, hDcard⟩
    refine ⟨hk, D.image Subtype.val, fun v hv ↦ ?_, fun v hv ↦ ?_, ?_⟩
    · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hv
      exact u.2
    · have h1 := SimpleGraph.isDominatingSet_iff.mp
        (isRDominatingSet_one_iff_isDominatingSet.mp hdom) ⟨v, hv⟩
      rcases h1 with hvD | ⟨u, huD, hadj⟩
      · exact Or.inl (Finset.mem_image.mpr ⟨⟨v, hv⟩, hvD, rfl⟩)
      · exact Or.inr ⟨u.1, Finset.mem_image.mpr ⟨u, huD, rfl⟩, hadj⟩
    · exact Finset.card_image_le.trans hDcard

/-- An instance of the decision version of Minimum Congestion Dominating Set (`MCDS`,
`main.tex:412-416`): a graph `graph`, radius `radius`, and rational average-congestion threshold
`boundNum / boundDen`. -/
@[ext]
structure MCDSInstance where
  /-- The input graph. -/
  graph : Graph
  /-- The domination radius `r`. -/
  radius : ℕ
  /-- Numerator of the rational average-congestion threshold. -/
  boundNum : ℕ
  /-- Denominator of the rational average-congestion threshold (must be positive). -/
  boundDen : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Tuple representation of `MCDSInstance` used for its binary encoding. -/
private def mcdsToTuple (x : MCDSInstance) : (Graph × ℕ) × (ℕ × ℕ) :=
  ((x.graph, x.radius), (x.boundNum, x.boundDen))

/-- Binary encoding of `MCDSInstance`. -/
def encMCDSInstance : MCDSInstance ↪ List Bool :=
  ⟨fun x ↦ encPair (encPair encGraph encNat) (encPair encNat encNat) (mcdsToTuple x), by
    intro a b h
    have ht := (encPair (encPair encGraph encNat) (encPair encNat encNat)).injective h
    rcases a with ⟨g1, r1, n1, d1⟩
    rcases b with ⟨g2, r2, n2, d2⟩
    simp only [mcdsToTuple, Prod.mk.injEq] at ht
    obtain ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ := ht
    rfl⟩

/-- Constructing `MCDSInstance` from polynomial-time components is polynomial-time. -/
private theorem computableInPolyTime_mcdsMk {α : Type} {enc : α ↪ List Bool}
    {g : α → Graph} {r num den : α → ℕ}
    (hg : ComputableInPolyTime g enc encGraph)
    (hr : ComputableInPolyTime r enc encNat)
    (hnum : ComputableInPolyTime num enc encNat)
    (hden : ComputableInPolyTime den enc encNat) :
    ComputableInPolyTime (fun a ↦ MCDSInstance.mk (g a) (r a) (num a) (den a))
      enc encMCDSInstance :=
  ComputableInPolyTime.of_enc_eq ((hg.prod hr).prod (hnum.prod hden)) fun _ ↦ rfl

/-- **Minimum Congestion Dominating Set (`MCDS`)** decision problem (`main.tex:412-416`):
nonempty graphs with `boundDen > 0` admitting an `r`-dominating set `D` with
`avgRCongestion G r D ≤ boundNum / boundDen`. -/
def MCDS : Set MCDSInstance :=
  { x | x.graph.vertices ≠ [] ∧ 0 < x.boundDen ∧
    ∃ D : Finset {v // v ∈ x.graph.vertices},
      IsRDominatingSet x.graph.induced x.radius D ∧
      avgRCongestion x.graph.induced x.radius D ≤ (x.boundNum : ℝ) / (x.boundDen : ℝ) }

/-- Membership characterization for `MCDS`. -/
theorem mem_MCDS_iff {x : MCDSInstance} :
    x ∈ MCDS ↔
      x.graph.vertices ≠ [] ∧ 0 < x.boundDen ∧
        ∃ D : Finset {v // v ∈ x.graph.vertices},
          IsRDominatingSet x.graph.induced x.radius D ∧
          avgRCongestion x.graph.induced x.radius D ≤ (x.boundNum : ℝ) / (x.boundDen : ℝ) :=
  Iff.rfl

/-- **Radius-1 `MCDS`**: instances of `MCDS` with `r = 1`. -/
def MCDSRadiusOne : Set MCDSInstance :=
  { x | x.radius = 1 ∧ x ∈ MCDS }

/-- Membership characterization for `MCDSRadiusOne`. -/
theorem mem_MCDSRadiusOne_iff {x : MCDSInstance} :
    x ∈ MCDSRadiusOne ↔ x.radius = 1 ∧ x ∈ MCDS :=
  Iff.rfl

/-- Fixed trivial no-instance of `MCDSRadiusOne`: `K₁` with rational threshold `0 / 1`. -/
private def mcdsNoInstance : MCDSInstance :=
  ⟨⟨[0], []⟩, 1, 0, 1⟩

private theorem mcdsNoInstance_notMem : mcdsNoInstance ∉ MCDS := by
  classical
  rintro ⟨_, _, D, hD, havg⟩
  have hne : Nonempty {v // v ∈ mcdsNoInstance.graph.vertices} :=
    ⟨⟨0, by simp [mcdsNoInstance]⟩⟩
  have h1 : 1 ≤ mac mcdsNoInstance.graph.induced 1 := one_le_mac _ 1
  have h2 : mac mcdsNoInstance.graph.induced 1 ≤
      avgRCongestion mcdsNoInstance.graph.induced 1 D := mac_le_avgRCongestion hD
  have h0 : avgRCongestion mcdsNoInstance.graph.induced 1 D ≤ 0 := by
    simpa [mcdsNoInstance] using havg
  linarith

/-- The polynomial-time reduction from `RegularDominatingSet` to `MCDS` (with `r = 1`),
following `main.tex:438-444`. -/
def regularDomToMCDS (x : DominatingSetInstance) : MCDSInstance :=
  if isRegularGraphBool x.graph && decide (x.bound ≤ x.graph.distinctVertices.length) then
    let d := vertexDegBool x.graph (x.graph.distinctVertices.getD 0 0)
    ⟨x.graph, 1, (d + 1) * x.bound, x.graph.distinctVertices.length⟩
  else
    mcdsNoInstance

/-- Correctness of `regularDomToMCDS`: preserves membership into `MCDS`. -/
theorem regularDomToMCDS_mem_iff (x : DominatingSetInstance) :
    regularDomToMCDS x ∈ MCDS ↔ x ∈ RegularDominatingSet := by
  classical
  rcases x with ⟨G, k⟩
  unfold regularDomToMCDS
  have hcardV : Fintype.card {v // v ∈ G.vertices} = G.distinctVertices.length :=
    (Graph.card_vertexSubtype G).trans G.length_distinctVertices.symm
  by_cases hcond : isRegularGraphBool G = true ∧ k ≤ G.distinctVertices.length
  · have hbool : (isRegularGraphBool G && decide (k ≤ G.distinctVertices.length)) = true := by
      simp [hcond.1, hcond.2]
    simp only [hbool, ↓reduceIte]
    obtain ⟨hne, d, hreg⟩ := (isRegularGraphBool_eq_true_iff G).mp hcond.1
    have hnpos : 0 < G.distinctVertices.length := by
      cases hdv : G.distinctVertices with
      | nil =>
        cases hv : G.vertices with
        | nil => exact absurd hv hne
        | cons a _ =>
          have hmem : a ∈ G.distinctVertices :=
            Graph.mem_distinctVertices.mpr (hv ▸ List.mem_cons_self)
          rw [hdv] at hmem; simp at hmem
      | cons _ _ => simp
    have hd_eq : vertexDegBool G (G.distinctVertices.getD 0 0) = d := by
      cases hdv : G.distinctVertices with
      | nil => simp [hdv] at hnpos
      | cons v0 _ =>
        have hv0 : v0 ∈ G.vertices :=
          Graph.mem_distinctVertices.mp (hdv ▸ List.mem_cons_self)
        simp only [List.getD, List.getElem?_cons_zero, Option.getD_some]
        exact (vertexDegBool_eq_degree G hv0).trans (hreg ⟨v0, hv0⟩)
    simp only [MCDS, mem_RegularDominatingSet_iff, Set.mem_ofPred_eq, hne, ne_eq, not_false_eq_true,
      true_and, hnpos, hd_eq]
    rw [mem_DominatingSet_iff_exists_induced, hcardV]
    have hreg_ex : ∃ d' : ℕ, G.induced.IsRegularOfDegree d' := ⟨d, hreg⟩
    simp only [hreg_ex, true_and, hcond.2]
    refine ⟨?_, ?_⟩
    · rintro ⟨D, hD, havg⟩
      refine ⟨D, hD, ?_⟩
      rw [avgRCongestion_one_of_isRegularOfDegree hreg D, hcardV] at havg
      have hnR : (0 : ℝ) < G.distinctVertices.length := Nat.cast_pos.mpr hnpos
      have hmul := (div_le_div_iff_of_pos_right hnR).mp havg
      have hnat : (d + 1) * D.card ≤ (d + 1) * k := by
        have hR : (((d + 1) * D.card : ℕ) : ℝ) ≤ (((d + 1) * k : ℕ) : ℝ) := by
          push_cast at hmul ⊢; linarith
        exact Nat.cast_le.mp hR
      exact Nat.le_of_mul_le_mul_left hnat (Nat.succ_pos d)
    · rintro ⟨D, hD, hDcard⟩
      refine ⟨D, hD, ?_⟩
      rw [avgRCongestion_one_of_isRegularOfDegree hreg D, hcardV]
      have hnR : (0 : ℝ) < G.distinctVertices.length := Nat.cast_pos.mpr hnpos
      rw [div_le_div_iff_of_pos_right hnR]
      have hnat : (d + 1) * D.card ≤ (d + 1) * k := Nat.mul_le_mul_left (d + 1) hDcard
      have hR : (((d + 1) * D.card : ℕ) : ℝ) ≤ (((d + 1) * k : ℕ) : ℝ) := Nat.cast_le.mpr hnat
      push_cast at hR ⊢
      linarith
  · have hbool : (isRegularGraphBool G && decide (k ≤ G.distinctVertices.length)) = false := by
      cases hr : isRegularGraphBool G <;> cases hk : decide (k ≤ G.distinctVertices.length)
      · rfl
      · rfl
      · rfl
      · exact absurd ⟨hr, of_decide_eq_true hk⟩ hcond
    simp only [hbool, Bool.false_eq_true, ↓reduceIte]
    refine ⟨fun h ↦ absurd h mcdsNoInstance_notMem, fun h ↦ ?_⟩
    exfalso
    rcases mem_RegularDominatingSet_iff.mp h with ⟨hne, hreg, hdom⟩
    have h1 : isRegularGraphBool G = true := (isRegularGraphBool_eq_true_iff G).mpr ⟨hne, hreg⟩
    have h2 : k ≤ G.distinctVertices.length := by
      have hk := (mem_DominatingSet_iff_exists_induced.mp hdom).1
      rwa [hcardV] at hk
    exact hcond ⟨h1, h2⟩

/-- `regularDomToMCDS` always produces instances with `radius = 1`. -/
theorem regularDomToMCDS_radius (x : DominatingSetInstance) :
    (regularDomToMCDS x).radius = 1 := by
  unfold regularDomToMCDS
  split_ifs <;> rfl

/-- `regularDomToMCDS` is computable in polynomial time. -/
theorem computableInPolyTime_regularDomToMCDS :
    ComputableInPolyTime regularDomToMCDS encDominatingSet encMCDSInstance := by
  have hg : ComputableInPolyTime (fun x : DominatingSetInstance ↦ x.graph)
      encDominatingSet encGraph := by fun_prop
  have hb : ComputableInPolyTime (fun x : DominatingSetInstance ↦ x.bound)
      encDominatingSet encNat := by fun_prop
  have hdist : ComputableInPolyTime (fun x : DominatingSetInstance ↦ x.graph.distinctVertices)
      encDominatingSet (encList encNat) := Graph.computableInPolyTime_distinctVertices.comp hg
  have hlenU : ComputableInPolyTime
      (fun x : DominatingSetInstance ↦ x.graph.distinctVertices.length)
      encDominatingSet encUnary := by fun_prop
  have hlenB : ComputableInPolyTime
      (fun x : DominatingSetInstance ↦ x.graph.distinctVertices.length)
      encDominatingSet encNat := unary_to_binary.comp hlenU
  have hreg : ComputableInPolyTime (fun x : DominatingSetInstance ↦ isRegularGraphBool x.graph)
      encDominatingSet encBool := computableInPolyTime_isRegularGraphBool.comp hg
  have hle : ComputableInPolyTime
      (fun x : DominatingSetInstance ↦ decide (x.bound ≤ x.graph.distinctVertices.length))
      encDominatingSet encBool := binary_le' hb hlenB
  have hcond : ComputableInPolyTime
      (fun x : DominatingSetInstance ↦
        isRegularGraphBool x.graph && decide (x.bound ≤ x.graph.distinctVertices.length))
      encDominatingSet encBool := by fun_prop
  have hdU : ComputableInPolyTime
      (fun x : DominatingSetInstance ↦
        vertexDegBool x.graph (x.graph.distinctVertices.getD 0 0))
      encDominatingSet encUnary := by
    have hv0 : ComputableInPolyTime
        (fun x : DominatingSetInstance ↦ x.graph.distinctVertices.getD 0 0)
        encDominatingSet encNat := listGetDWithInput hdist (const 0) 0
    exact computableInPolyTime_vertexDegBool.comp (hg.prod hv0)
  have hdB : ComputableInPolyTime
      (fun x : DominatingSetInstance ↦
        vertexDegBool x.graph (x.graph.distinctVertices.getD 0 0))
      encDominatingSet encNat := unary_to_binary.comp hdU
  have hnum : ComputableInPolyTime
      (fun x : DominatingSetInstance ↦
        (vertexDegBool x.graph (x.graph.distinctVertices.getD 0 0) + 1) * x.bound)
      encDominatingSet encNat := binary_mul' (binary_add' hdB (const 1)) hb
  have hyes : ComputableInPolyTime
      (fun x : DominatingSetInstance ↦
        MCDSInstance.mk x.graph 1
          ((vertexDegBool x.graph (x.graph.distinctVertices.getD 0 0) + 1) * x.bound)
          x.graph.distinctVertices.length)
      encDominatingSet encMCDSInstance :=
    computableInPolyTime_mcdsMk hg (const 1) hnum hlenB
  have heq : regularDomToMCDS = fun x : DominatingSetInstance ↦
      if isRegularGraphBool x.graph && decide (x.bound ≤ x.graph.distinctVertices.length) then
        MCDSInstance.mk x.graph 1
          ((vertexDegBool x.graph (x.graph.distinctVertices.getD 0 0) + 1) * x.bound)
          x.graph.distinctVertices.length
      else mcdsNoInstance := by
    funext x; rfl
  rw [heq]
  exact ite' hcond hyes (const mcdsNoInstance)

/-- `RegularDominatingSet` reduces in polynomial time to `MCDSRadiusOne` (`main.tex:438-444`). -/
theorem polyTimeReducible_RegularDominatingSet_MCDSRadiusOne :
    PolyTimeReducible encDominatingSet encMCDSInstance RegularDominatingSet MCDSRadiusOne :=
  ⟨regularDomToMCDS, computableInPolyTime_regularDomToMCDS, fun x ↦ by
    simp only [MCDSRadiusOne, Set.mem_ofPred_eq, regularDomToMCDS_radius, true_and]
    exact (regularDomToMCDS_mem_iff x).symm⟩

/-- `RegularDominatingSet` reduces in polynomial time to `MCDS` (`main.tex:438-444`). -/
theorem polyTimeReducible_RegularDominatingSet_MCDS :
    PolyTimeReducible encDominatingSet encMCDSInstance RegularDominatingSet MCDS :=
  ⟨regularDomToMCDS, computableInPolyTime_regularDomToMCDS,
    fun x ↦ (regularDomToMCDS_mem_iff x).symm⟩

/-- **Theorem `thm:hardness-mac` (radius `r = 1`)** (`main.tex:432-445`):
`MCDS` restricted to `r = 1` is NP-hard unconditionally under standard Lean axioms. -/
theorem MCDSRadiusOne_npHard : NPHard encMCDSInstance MCDSRadiusOne :=
  RegularDominatingSet_npHard.trans polyTimeReducible_RegularDominatingSet_MCDSRadiusOne

/-- **Theorem `thm:hardness-mac`** (`main.tex:432-445`):
Minimum Congestion Dominating Set (`MCDS`) is NP-hard unconditionally under standard Lean axioms. -/
theorem MCDS_npHard : NPHard encMCDSInstance MCDS :=
  RegularDominatingSet_npHard.trans polyTimeReducible_RegularDominatingSet_MCDS

end Papers.arxiv_2112_10973

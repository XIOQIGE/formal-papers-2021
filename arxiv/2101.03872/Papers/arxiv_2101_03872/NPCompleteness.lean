module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexander Veremyev and Mikhail Goubko, "Mixed-Integer Approaches to Constrained Optimum
Communication Spanning Tree Problem", arXiv:2101.03872 (v1), https://arxiv.org/abs/2101.03872.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Computability.Complexity.BinaryNat
public import PaperLib.Computability.Complexity.MinBisection
public import Papers.arxiv_2101_03872.SectionThree

import PaperLib.Computability.Complexity.CookLevin.Reduction
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Unconditional NP-Completeness of Fixed-Degree ORSTP

This module formalizes unconditional `Computability.IsNPComplete` for the Optimum Requirement
Spanning Tree Problem (ORSTP) over complete host graphs with a prescribed vertex degree sequence
under binary encoding of requirement weights and cost bounds (`Computability.encodeBinaryNatList`),
completing the complexity theorem `` in Section 3 (lines 136–148) of Veremyev and
Goubko (`arXiv:2101.03872v1`).

## Main declarations

- **Decision carrier, binary encoding & language**: `FixedDegORSTPInstance`,
  `FixedDegORSTPInstance.eq_iff`, `orstpFlatList`, `orstpFlatList_def`, `length_orstpFlatList`,
  `orstpFlatList_getD_zero`, `orstpFlatList_getD_one`, `orstpFlatList_getD_deg`,
  `orstpFlatList_getD_req`, `orstpFlatList_injective`, `encodeFixedDegORSTP`,
  `encodeFixedDegORSTP_def`, `encodeFixedDegORSTP_injective`,
  `numVertices_le_length_encodeFixedDegORSTP`, `fixedDegORSTPLanguage`,
  `fixedDegORSTPLanguage_def`, `mem_fixedDegORSTPLanguage_iff`,
  `mem_fixedDegORSTPLanguage_iff_nat`.
- **Two-hub index transport & 4-vertex witnesses**: `isAdmissibleTree_top_of_iso`,
  `isAdmissibleTree_top_comap_equiv`, `commCost_of_iso`, `commCost_comap_equiv`,
  `twoHubFinEquiv`, `twoHubFinEquiv_inl_val`, `twoHubFinEquiv_inr_val`,
  `twoHubFinEquiv_symm_of_lt`, `twoHubFinEquiv_symm_of_ge`, `yesWitnessFixedDegORSTP`,
  `yesWitnessFixedDegORSTP_mem`, `noWitnessFixedDegORSTP`, `noWitnessFixedDegORSTP_not_mem`,
  `exists_mem_and_not_mem_fixedDegORSTPLanguage`.
- **NP membership & Karp reduction from Minimum Balanced Bisection**:
  `fixedDegORSTPLanguage_inNP`, `bisectionToORSTPCore`, `minBisectionToORSTP`,
  `minBisectionToORSTP_def`, `minBisectionToORSTP_mem_iff`,
  `computableInPolyTime_minBisectionToORSTP`,
  `polyTimeManyOneReducible_minBisection_fixedDegORSTP`, `th_NP_isNPHard`, `th_NP`,
  `inP_fixedDegORSTPLanguage_iff_eq`.

## Source correspondence

Corresponds to `optimal_trees_mip_approaches.tex`
(`arXiv:2101.03872v1`, Section 3, ``, lines 136–148).

## Formalization Notes

In the balanced-bisection reduction cost bound (line 143 of `arXiv:2101.03872v1`), the symmetric
cut term carries factor `2` (`2 * ∑_{i ≠ j} μ_{ij} + 2 * B`), matching `commCost_twoHubTree` and
the `m = 1` counterexample `th_NP_cut_factor_counterexample` in `SectionThree.lean`.
-/

public section

namespace Papers.arxiv_2101_03872

open SimpleGraph Computability PaperLib.Computability PaperLib.SimpleGraph.CordialLabeling

/-! ### 1. Decision Instance Carrier, Binary Encoding, and Language -/

section CarrierAndEncoding

/-- Decision instance for Fixed-Degree Optimum Requirement Spanning Tree Problem (ORSTP) over the
complete graph on `numVertices` vertices, specifying prescribed vertex degrees `deg`, natural
pairwise communication requirements `req`, and an upper bound `bound` on communication cost. -/
@[ext]
structure FixedDegORSTPInstance where
  /-- Number of vertices of the complete host graph. -/
  numVertices : ℕ
  /-- Prescribed degree sequence on `Fin numVertices`. -/
  deg : Fin numVertices → ℕ
  /-- Pairwise communication requirement matrix on `Fin numVertices`. -/
  req : Fin numVertices → Fin numVertices → ℕ
  /-- Target upper bound on total communication cost. -/
  bound : ℕ

/-- Extensionality criterion for `FixedDegORSTPInstance` via `Fin.cast` along vertex-count
equality. -/
theorem FixedDegORSTPInstance.eq_iff {I₁ I₂ : FixedDegORSTPInstance} :
    I₁ = I₂ ↔ ∃ hn : I₁.numVertices = I₂.numVertices,
      I₁.bound = I₂.bound ∧
      (∀ i : Fin I₁.numVertices, I₁.deg i = I₂.deg (i.cast hn)) ∧
      (∀ i j : Fin I₁.numVertices, I₁.req i j = I₂.req (i.cast hn) (j.cast hn)) := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl, fun _ ↦ rfl, fun _ _ ↦ rfl⟩
  · rintro ⟨hn, hb, hdeg, hreq⟩
    cases I₁; cases I₂
    dsimp only at hn hb hdeg hreq
    subst hn
    congr
    · exact funext hdeg
    · exact funext fun i ↦ funext (hreq i)

/-- Flattens a `FixedDegORSTPInstance` into a list of natural numbers
`[n, bound, deg 0, ..., deg (n - 1), req 0 0, ..., req (n - 1) (n - 1)]`. -/
def orstpFlatList (I : FixedDegORSTPInstance) : List ℕ :=
  [I.numVertices, I.bound] ++ (List.finRange I.numVertices).map I.deg ++
    (List.finRange I.numVertices).flatMap
      (fun i ↦ (List.finRange I.numVertices).map (fun j ↦ I.req i j))

/-- Definitional unfolding of `orstpFlatList`. -/
theorem orstpFlatList_def (I : FixedDegORSTPInstance) :
    orstpFlatList I =
      [I.numVertices, I.bound] ++ (List.finRange I.numVertices).map I.deg ++
        (List.finRange I.numVertices).flatMap
          (fun i ↦ (List.finRange I.numVertices).map (fun j ↦ I.req i j)) := by rfl

private lemma getElem?_flatMap_const {α β : Type*} {f : α → List β} {m : ℕ}
    (hf : ∀ a, (f a).length = m) : ∀ (L : List α) (k j : ℕ), j < m →
    (L.flatMap f)[k * m + j]? = (L[k]?).bind fun a ↦ (f a)[j]?
  | [], _, _, _ => by simp
  | a :: _, 0, j, hj => by
    simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem?_cons_zero, Option.bind_some]
    exact List.getElem?_append_left (hf a ▸ hj)
  | a :: as, k + 1, j, hj => by
    rw [List.flatMap_cons, List.getElem?_append_right (by rw [hf]; nlinarith),
      show (k + 1) * m + j - (f a).length = k * m + j by rw [hf, Nat.add_one_mul]; omega]
    exact getElem?_flatMap_const hf as k j hj

private lemma length_flatMap_const {α β : Type*} {f : α → List β} {m : ℕ}
    (hf : ∀ a, (f a).length = m) : ∀ L : List α, (L.flatMap f).length = L.length * m
  | [] => by simp
  | a :: as => by
    rw [List.flatMap_cons, List.length_append, hf a, length_flatMap_const hf as, List.length_cons,
      Nat.add_one_mul]
    omega

/-- Length formula `(orstpFlatList I).length = 2 + n + n * n` where `n = I.numVertices`. -/
@[simp, grind =]
theorem length_orstpFlatList (I : FixedDegORSTPInstance) :
    (orstpFlatList I).length = 2 + I.numVertices + I.numVertices * I.numVertices := by
  rw [orstpFlatList_def, List.length_append, List.length_append,
    length_flatMap_const (m := I.numVertices) (fun _ ↦ by simp)]
  simp only [List.length_cons, List.length_nil, List.length_map, List.length_finRange]

/-- Entry `0` of `orstpFlatList I` recovers `I.numVertices`. -/
theorem orstpFlatList_getD_zero (I : FixedDegORSTPInstance) :
    (orstpFlatList I).getD 0 0 = I.numVertices := by rfl

/-- Entry `1` of `orstpFlatList I` recovers `I.bound`. -/
theorem orstpFlatList_getD_one (I : FixedDegORSTPInstance) :
    (orstpFlatList I).getD 1 0 = I.bound := by rfl

/-- Entry `2 + i.1` of `orstpFlatList I` recovers `I.deg i`. -/
theorem orstpFlatList_getD_deg (I : FixedDegORSTPInstance) (i : Fin I.numVertices) :
    (orstpFlatList I).getD (2 + i.1) 0 = I.deg i := by
  rw [orstpFlatList_def, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by simp; omega),
    List.getElem?_append_right (by simp)]
  simp [i.2]

/-- Entry `2 + n + i.1 * n + j.1` of `orstpFlatList I` recovers `I.req i j`. -/
theorem orstpFlatList_getD_req (I : FixedDegORSTPInstance) (i j : Fin I.numVertices) :
    (orstpFlatList I).getD (2 + I.numVertices + i.1 * I.numVertices + j.1) 0 = I.req i j := by
  have hlen : ([I.numVertices, I.bound] ++ (List.finRange I.numVertices).map I.deg).length =
      2 + I.numVertices := by simp; omega
  rw [orstpFlatList_def, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by rw [hlen]; omega), hlen,
    show 2 + I.numVertices + i.1 * I.numVertices + j.1 - (2 + I.numVertices) =
      i.1 * I.numVertices + j.1 by omega,
    getElem?_flatMap_const (m := I.numVertices) (fun _ ↦ by simp) _ i.1 j.1 j.2]
  simp [i.2, j.2]

/-- Injectivity of the natural-list flattening `orstpFlatList`. -/
theorem orstpFlatList_injective : Function.Injective orstpFlatList := by
  rintro ⟨n₁, deg₁, req₁, b₁⟩ ⟨n₂, deg₂, req₂, b₂⟩ h
  have hn : n₁ = n₂ := by
    have h0 := congrArg (fun L ↦ L.getD 0 0) h
    rwa [orstpFlatList_getD_zero, orstpFlatList_getD_zero] at h0
  subst hn
  have hb : b₁ = b₂ := by
    have h1 := congrArg (fun L ↦ L.getD 1 0) h
    rwa [orstpFlatList_getD_one, orstpFlatList_getD_one] at h1
  subst hb
  congr
  · funext i
    have hdeg := congrArg (fun L ↦ L.getD (2 + i.1) 0) h
    rwa [orstpFlatList_getD_deg, orstpFlatList_getD_deg] at hdeg
  · funext i j
    have hreq := congrArg (fun L ↦ L.getD (2 + n₁ + i.1 * n₁ + j.1) 0) h
    rwa [orstpFlatList_getD_req, orstpFlatList_getD_req] at hreq

/-- Canonical binary encoding of a `FixedDegORSTPInstance` into `List Bool` via
`Computability.encodeBinaryNatList`. -/
def encodeFixedDegORSTP (I : FixedDegORSTPInstance) : List Bool :=
  encodeBinaryNatList (orstpFlatList I)

/-- Definitional unfolding of `encodeFixedDegORSTP`. -/
theorem encodeFixedDegORSTP_def (I : FixedDegORSTPInstance) :
    encodeFixedDegORSTP I = encodeBinaryNatList (orstpFlatList I) := by rfl

/-- Injectivity of the binary encoding `encodeFixedDegORSTP`. -/
theorem encodeFixedDegORSTP_injective : Function.Injective encodeFixedDegORSTP :=
  encodeBinaryNatList_injective.comp orstpFlatList_injective

private lemma flat_length_le_length_encodeFixedDegORSTP (I : FixedDegORSTPInstance) :
    2 + I.numVertices + I.numVertices * I.numVertices ≤ (encodeFixedDegORSTP I).length := by
  have h := length_le_length_encodeBinaryNatList (orstpFlatList I)
  rwa [length_orstpFlatList, ← encodeFixedDegORSTP_def] at h

/-- The vertex count `I.numVertices` never exceeds the bit-length of `encodeFixedDegORSTP I`. -/
theorem numVertices_le_length_encodeFixedDegORSTP (I : FixedDegORSTPInstance) :
    I.numVertices ≤ (encodeFixedDegORSTP I).length := by
  have h := flat_length_le_length_encodeFixedDegORSTP I
  omega

/-- Decision language for Fixed-Degree ORSTP: off-diagonal symmetric requirements together with an
admissible spanning tree on `Fin I.numVertices` of communication cost at most `I.bound`. -/
def fixedDegORSTPLanguage : Set FixedDegORSTPInstance :=
  {I | (∀ i j, i ≠ j → I.req i j = I.req j i) ∧
    ∃ T : SimpleGraph (Fin I.numVertices),
      IsAdmissibleTree ⊤ I.deg T ∧
      commCost (fun i j ↦ (I.req i j : ℝ)) T ≤ (I.bound : ℝ)}

/-- Definitional unfolding of `fixedDegORSTPLanguage`. -/
theorem fixedDegORSTPLanguage_def :
    fixedDegORSTPLanguage =
      {I | (∀ i j, i ≠ j → I.req i j = I.req j i) ∧
        ∃ T : SimpleGraph (Fin I.numVertices),
          IsAdmissibleTree ⊤ I.deg T ∧
          commCost (fun i j ↦ (I.req i j : ℝ)) T ≤ (I.bound : ℝ)} := by rfl

/-- Membership characterization for `fixedDegORSTPLanguage`. -/
@[simp, grind =]
theorem mem_fixedDegORSTPLanguage_iff {I : FixedDegORSTPInstance} :
    I ∈ fixedDegORSTPLanguage ↔
      (∀ i j, i ≠ j → I.req i j = I.req j i) ∧
      ∃ T : SimpleGraph (Fin I.numVertices),
        IsAdmissibleTree ⊤ I.deg T ∧
        commCost (fun i j ↦ (I.req i j : ℝ)) T ≤ (I.bound : ℝ) := by rfl

/-- Exact natural-arithmetic membership characterization for `fixedDegORSTPLanguage`. -/
theorem mem_fixedDegORSTPLanguage_iff_nat {I : FixedDegORSTPInstance} :
    I ∈ fixedDegORSTPLanguage ↔
      (∀ i j, i ≠ j → I.req i j = I.req j i) ∧
      ∃ T : SimpleGraph (Fin I.numVertices),
        IsAdmissibleTree ⊤ I.deg T ∧
        ∑ i : Fin I.numVertices, ∑ j ∈ Finset.univ.erase i, I.req i j * T.dist i j ≤ I.bound := by
  rw [mem_fixedDegORSTPLanguage_iff]
  refine and_congr_right' (exists_congr fun T ↦ and_congr_right' ?_)
  rw [commCost_def]
  have hcast :
      (∑ i : Fin I.numVertices, ∑ j ∈ Finset.univ.erase i,
        (I.req i j : ℝ) * (T.dist i j : ℝ)) =
      ((∑ i : Fin I.numVertices, ∑ j ∈ Finset.univ.erase i, I.req i j * T.dist i j : ℕ) : ℝ) := by
    push_cast
    rfl
  rw [hcast, Nat.cast_le]

end CarrierAndEncoding

/-! ### 2. Graph-Isomorphism Invariance, Two-Hub Index Transport, and 4-Vertex Witnesses -/

section TransportAndWitnesses

/-- Invariance of `IsAdmissibleTree ⊤` along a graph isomorphism `f : T₁ ≃g T₂`. -/
theorem isAdmissibleTree_top_of_iso {U V : Type*} [Finite U] [Finite V]
    {d : V → ℕ} {T₁ : SimpleGraph U} {T₂ : SimpleGraph V} (f : T₁ ≃g T₂) :
    IsAdmissibleTree ⊤ (d ∘ f) T₁ ↔ IsAdmissibleTree ⊤ d T₂ := by
  classical
  let _ := Fintype.ofFinite U
  let _ := Fintype.ofFinite V
  rw [isAdmissibleTree_iff_degree, isAdmissibleTree_iff_degree]
  refine ⟨fun ⟨_, htree, hdeg⟩ ↦ ⟨le_top, f.isTree_iff.mp htree, fun v ↦ ?_⟩,
    fun ⟨_, htree, hdeg⟩ ↦ ⟨le_top, f.isTree_iff.mpr htree, fun u ↦ ?_⟩⟩
  · have hfv : f (f.symm v) = v := f.apply_symm_apply v
    have hd := f.degree_eq (f.symm v)
    rw [hfv] at hd
    rw [hd, hdeg (f.symm v), Function.comp_apply, hfv]
  · rw [← f.degree_eq u, hdeg (f u), Function.comp_apply]

/-- Invariance of `IsAdmissibleTree ⊤` under `SimpleGraph.comap` along a vertex equivalence. -/
theorem isAdmissibleTree_top_comap_equiv {U V : Type*} [Finite U] [Finite V]
    (e : U ≃ V) (d : V → ℕ) (T : SimpleGraph V) :
    IsAdmissibleTree ⊤ (d ∘ e) (T.comap e) ↔ IsAdmissibleTree ⊤ d T :=
  isAdmissibleTree_top_of_iso (SimpleGraph.Iso.comap e T)

/-- Invariance of `commCost` along a graph isomorphism `f : T₁ ≃g T₂`. -/
theorem commCost_of_iso {U V : Type*} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    (μ : V → V → ℝ) {T₁ : SimpleGraph U} {T₂ : SimpleGraph V} (f : T₁ ≃g T₂) :
    commCost (fun u v ↦ μ (f u) (f v)) T₁ = commCost μ T₂ := by
  rw [commCost_eq_sum_univ, commCost_eq_sum_univ]
  refine Fintype.sum_equiv f.toEquiv _ _ fun u ↦ ?_
  refine Fintype.sum_equiv f.toEquiv _ _ fun v ↦ ?_
  change μ (f u) (f v) * (T₁.dist u v : ℝ) = μ (f u) (f v) * (T₂.dist (f u) (f v) : ℝ)
  rw [f.dist_eq]

/-- Invariance of `commCost` under `SimpleGraph.comap` along a vertex equivalence. -/
theorem commCost_comap_equiv {U V : Type*} [Fintype U] [DecidableEq U]
    [Fintype V] [DecidableEq V] (e : U ≃ V) (μ : V → V → ℝ) (T : SimpleGraph V) :
    commCost (fun u v ↦ μ (e u) (e v)) (T.comap e) = commCost μ T :=
  commCost_of_iso μ (SimpleGraph.Iso.comap e T)

/-- Canonical vertex equivalence `TwoHubVert m ≃ Fin (2 * m + 2)` placing the `2 * m` leaves at
`0, ..., 2 * m - 1` and the two internal hubs at `2 * m` and `2 * m + 1`. -/
@[expose]
def twoHubFinEquiv (m : ℕ) : TwoHubVert m ≃ Fin (2 * m + 2) where
  toFun
    | Sum.inl i => ⟨i.1, by omega⟩
    | Sum.inr a => ⟨2 * m + a.1, by omega⟩
  invFun k :=
    if h : k.1 < 2 * m then Sum.inl ⟨k.1, h⟩
    else Sum.inr ⟨k.1 - 2 * m, by omega⟩
  left_inv
    | Sum.inl i => by simp [i.2]
    | Sum.inr a => by
      have hnot : ¬ (2 * m + a.1 < 2 * m) := by omega
      simp [hnot]
  right_inv k := by
    by_cases h : k.1 < 2 * m
    · simp [h]
    · simp only [h, ↓reduceDIte]
      ext
      dsimp only
      omega

/-- Index value of a leaf `Sum.inl i` under `twoHubFinEquiv m`. -/
@[simp, grind =]
theorem twoHubFinEquiv_inl_val (m : ℕ) (i : Fin (2 * m)) :
    (twoHubFinEquiv m (Sum.inl i)).1 = i.1 := by rfl

/-- Index value of an internal hub `Sum.inr a` under `twoHubFinEquiv m`. -/
@[simp, grind =]
theorem twoHubFinEquiv_inr_val (m : ℕ) (a : Fin 2) :
    (twoHubFinEquiv m (Sum.inr a)).1 = 2 * m + a.1 := by rfl

/-- Inverse of `twoHubFinEquiv m` on indices `k < 2 * m` recovers the leaf `Sum.inl k`. -/
theorem twoHubFinEquiv_symm_of_lt {m : ℕ} {k : Fin (2 * m + 2)} (hk : k.1 < 2 * m) :
    (twoHubFinEquiv m).symm k = Sum.inl ⟨k.1, hk⟩ := by
  simp [twoHubFinEquiv, hk]

/-- Inverse of `twoHubFinEquiv m` on indices `2 * m ≤ k` recovers the hub `Sum.inr (k - 2 * m)`. -/
theorem twoHubFinEquiv_symm_of_ge {m : ℕ} {k : Fin (2 * m + 2)} (hk : 2 * m ≤ k.1) :
    (twoHubFinEquiv m).symm k = Sum.inr ⟨k.1 - 2 * m, by omega⟩ := by
  have hnot : ¬ (k.1 < 2 * m) := by omega
  simp [twoHubFinEquiv, hnot]

/-- Concrete 4-vertex yes-instance for `fixedDegORSTPLanguage` (`m = 1` two-hub instance with unit
leaf requirement `req 0 1 = req 1 0 = 1` and exact optimal cost `bound = 6`). -/
@[expose]
def yesWitnessFixedDegORSTP : FixedDegORSTPInstance where
  numVertices := 4
  deg := ![1, 1, 2, 2]
  req i j := if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1 else 0
  bound := 6

/-- Concrete 4-vertex no-instance for `fixedDegORSTPLanguage` (`m = 1` two-hub instance with
symmetric unit leaf requirement and admissible spanning trees, but cost bound `5 < 6`). -/
@[expose]
def noWitnessFixedDegORSTP : FixedDegORSTPInstance where
  numVertices := 4
  deg := ![1, 1, 2, 2]
  req i j := if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1 else 0
  bound := 5

private lemma witnessDeg_eq_twoHubDeg :
    (![1, 1, 2, 2] : Fin 4 → ℕ) = twoHubDeg 1 ∘ (twoHubFinEquiv 1).symm := by
  funext u
  fin_cases u <;> rfl

private lemma witnessReq_eq_twoHubK2Req (u v : Fin 4) :
    (((if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) then 1 else 0 : ℕ) : ℝ)) =
      twoHubReq twoHubK2Req ((twoHubFinEquiv 1).symm u) ((twoHubFinEquiv 1).symm v) := by
  fin_cases u <;> fin_cases v <;> norm_num [twoHubFinEquiv, twoHubK2Req_def]

/-- `yesWitnessFixedDegORSTP` belongs to `fixedDegORSTPLanguage`. -/
theorem yesWitnessFixedDegORSTP_mem : yesWitnessFixedDegORSTP ∈ fixedDegORSTPLanguage := by
  rw [mem_fixedDegORSTPLanguage_iff]
  refine ⟨fun i j _ ↦ ?_, (twoHubTree 1 {0}).comap (twoHubFinEquiv 1).symm, ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> rfl
  · change IsAdmissibleTree ⊤ (![1, 1, 2, 2] : Fin 4 → ℕ)
      ((twoHubTree 1 {0}).comap (twoHubFinEquiv 1).symm)
    rw [witnessDeg_eq_twoHubDeg, isAdmissibleTree_top_comap_equiv]
    exact isAdmissibleTree_twoHubTree (m := 1) (S := {0}) rfl
  · have hreq : (fun u v : Fin 4 ↦ (yesWitnessFixedDegORSTP.req u v : ℝ)) =
        fun u v ↦ twoHubReq twoHubK2Req
          ((twoHubFinEquiv 1).symm u) ((twoHubFinEquiv 1).symm v) :=
      funext fun u ↦ funext fun v ↦ witnessReq_eq_twoHubK2Req u v
    change commCost (fun u v : Fin 4 ↦ (yesWitnessFixedDegORSTP.req u v : ℝ))
      ((twoHubTree 1 {0}).comap (twoHubFinEquiv 1).symm) ≤ (6 : ℝ)
    rw [hreq, commCost_comap_equiv, th_NP_cut_factor_counterexample.2.2.2.2.2.2.1]

/-- `noWitnessFixedDegORSTP` does not belong to `fixedDegORSTPLanguage` (every admissible tree has
communication cost `6 > 5`). -/
theorem noWitnessFixedDegORSTP_not_mem : noWitnessFixedDegORSTP ∉ fixedDegORSTPLanguage := by
  rw [mem_fixedDegORSTPLanguage_iff]
  rintro ⟨_, T, hT, hcost⟩
  have hT' : IsAdmissibleTree ⊤ (twoHubDeg 1) (T.comap (twoHubFinEquiv 1)) := by
    have hcomp : ((![1, 1, 2, 2] : Fin 4 → ℕ) ∘ twoHubFinEquiv 1) = twoHubDeg 1 := by
      rw [witnessDeg_eq_twoHubDeg]
      funext x
      simp
    have hadm := (isAdmissibleTree_top_comap_equiv (twoHubFinEquiv 1)
      (![1, 1, 2, 2] : Fin 4 → ℕ) T).mpr hT
    rwa [hcomp] at hadm
  obtain ⟨S, hS, heqT⟩ := eq_twoHubTree_of_isAdmissibleTree (le_refl 1) hT'
  have hcost_eq : commCost (twoHubReq twoHubK2Req) (T.comap (twoHubFinEquiv 1)) =
      commCost (fun i j : Fin 4 ↦ (noWitnessFixedDegORSTP.req i j : ℝ)) T := by
    have hreq : (fun u v : TwoHubVert 1 ↦
        (noWitnessFixedDegORSTP.req (twoHubFinEquiv 1 u) (twoHubFinEquiv 1 v) : ℝ)) =
        twoHubReq twoHubK2Req := by
      funext u v
      have h := witnessReq_eq_twoHubK2Req (twoHubFinEquiv 1 u) (twoHubFinEquiv 1 v)
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h
      exact h
    rw [← hreq]
    exact commCost_comap_equiv (twoHubFinEquiv 1)
      (fun i j : Fin 4 ↦ (noWitnessFixedDegORSTP.req i j : ℝ)) T
  obtain ⟨_, _, hsymm, _, hbase, hcut0, _, _⟩ := th_NP_cut_factor_counterexample
  rw [heqT, commCost_twoHubTree hsymm hS, hbase] at hcost_eq
  obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hS
  have hcut : weightedCut twoHubK2Req {a} = 1 := by
    rcases Fin.exists_fin_two.mp ⟨a, rfl⟩ with rfl | rfl
    · exact hcut0
    · have hcompl : ({0} : Finset (Fin 2))ᶜ = {1} := by
        ext j; fin_cases j <;> simp
      rw [← hcompl, weightedCut_compl hsymm]
      exact hcut0
  rw [hcut] at hcost_eq
  change commCost (fun i j : Fin 4 ↦ (noWitnessFixedDegORSTP.req i j : ℝ)) T ≤ (5 : ℝ) at hcost
  linarith

/-- Non-vacuity separation witness for `fixedDegORSTPLanguage`. -/
theorem exists_mem_and_not_mem_fixedDegORSTPLanguage :
    ∃ I₁ I₂ : FixedDegORSTPInstance,
      I₁ ∈ fixedDegORSTPLanguage ∧ I₂ ∉ fixedDegORSTPLanguage :=
  ⟨yesWitnessFixedDegORSTP, noWitnessFixedDegORSTP,
    yesWitnessFixedDegORSTP_mem, noWitnessFixedDegORSTP_not_mem⟩

end TransportAndWitnesses

/-! ### 3. Polynomial-Time Combinators and NP Membership via Goubko's Characterization -/

section NPMembership

private abbrev PNat {α αΓ : Type} (ea : α → List αΓ) := ComputableInPolyTime ea unaryUnit
private abbrev PBool {α αΓ : Type} (ea : α → List αΓ) := ComputableInPolyTime ea encodeBool
private abbrev PBits {α αΓ : Type} (ea : α → List αΓ) :=
  ComputableInPolyTime ea (id : List Bool → List Bool)
private abbrev PBin {α αΓ : Type} (ea : α → List αΓ) := ComputableInPolyTime ea encodeBinaryNat
private abbrev PBinList {α αΓ : Type} (ea : α → List αΓ) :=
  ComputableInPolyTime ea encodeBinaryNatList

section LocalCombinators

variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ} {f g : α → ℕ}

private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb
private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb
private lemma pconst [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b
private lemma padd (hf : PNat ea f) (hg : PNat ea g) : PNat ea (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary
private lemma psub (hf : PNat ea f) (hg : PNat ea g) : PNat ea (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary
private lemma pmul (hf : PNat ea f) (hg : PNat ea g) : PNat ea (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary
private lemma pdiv (hf : PNat ea f) (hg : PNat ea g) : PNat ea (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary
private lemma pmod (hf : PNat ea f) (hg : PNat ea g) : PNat ea (fun x ↦ f x % g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mod_unary
private lemma ple (hf : PNat ea f) (hg : PNat ea g) : PBool ea (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary
private lemma plt (hf : PNat ea f) (hg : PNat ea g) : PBool ea (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary
private lemma peq (hf : PNat ea f) (hg : PNat ea g) : PBool ea (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary
private lemma pgetD {fl : α → List Bool} (hf : PBits ea fl) (hg : PNat ea g) :
    PBool ea (fun x ↦ (fl x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD
private lemma pgetDBin {fl : α → List ℕ} (hf : PBinList ea fl) (hg : PNat ea g) :
    PBin ea (fun x ↦ (fl x).getD (g x) 0) :=
  (hf.prodMk hg).comp computableInPolyTime_getD_binaryNatList
private lemma pmulBin (hf : PBin ea f) (hg : PBin ea g) : PBin ea (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_binary
private lemma pleBin (hf : PBin ea f) (hg : PBin ea g) : PBool ea (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_binary
private lemma peqBin (hf : PBin ea f) (hg : PBin ea g) : PBool ea (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_binary
private lemma punaryToBin [Finite αΓ] (hf : PNat ea f) : PBin ea f := by
  refine ((hf.build_binaryNatList (pconst (eb := encodeBinaryNat) 1)).comp
    computableInPolyTime_sum_binaryNatList).of_eq fun x ↦ ?_
  dsimp only [Function.comp_apply]
  have h : (List.range (f x)).map (fun _ ↦ 1) = List.replicate (f x) 1 := by
    rw [List.map_const', List.length_range]
  rw [h, List.sum_replicate, smul_eq_mul, mul_one]

end LocalCombinators

private lemma sqrt_add_mul_self (n : ℕ) : Nat.sqrt (n + n * n) = n := by
  have hle : n ≤ Nat.sqrt (n + n * n) := Nat.le_sqrt.mpr (by nlinarith)
  have hlt : Nat.sqrt (n + n * n) < n + 1 := by
    by_contra h
    have hsq := Nat.le_sqrt.mp (Nat.not_lt.mp h)
    nlinarith
  omega

private lemma mul_add_div_of_lt {n u v : ℕ} (hv : v < n) : (u * n + v) / n = u := by
  have hn : 0 < n := by omega
  rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt hv, Nat.zero_add]

private lemma mul_add_mod_of_lt {n u v : ℕ} (hv : v < n) : (u * n + v) % n = v := by
  rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hv]

private def divModEquiv {n : ℕ} (hn : 0 < n) : Fin (n * n) ≃ Fin n × Fin n where
  toFun p := (⟨p.1 / n, Nat.div_lt_of_lt_mul p.2⟩, ⟨p.1 % n, Nat.mod_lt p.1 hn⟩)
  invFun uv := ⟨uv.1.1 * n + uv.2.1, by nlinarith [uv.1.2, uv.2.2]⟩
  left_inv p := Fin.ext (by dsimp only; rw [Nat.mul_comm]; exact Nat.div_add_mod p.1 n)
  right_inv := fun ⟨u, v⟩ ↦
    Prod.ext (Fin.ext (mul_add_div_of_lt v.2)) (Fin.ext (mul_add_mod_of_lt v.2))

private lemma sum_map_range_eq_fin {n : ℕ} (f : ℕ → ℕ) :
    ((List.range n).map f).sum = ∑ i : Fin n, f i.1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Fin.sum_univ_castSucc]
    simp

private lemma length_filter_eq_sum_ite {α : Type*} (L : List α) (P : α → Bool) :
    (L.filter P).length = (L.map (fun x ↦ if P x then 1 else 0)).sum := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    cases h : P x
    · simp only [List.filter_cons, h, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons,
        zero_add, ih]
    · simp only [List.filter_cons, h, ↓reduceIte, List.length_cons, List.map_cons, List.sum_cons,
        ih]
      omega

private lemma sum_map_range_mul_self {n : ℕ} (hn : 0 < n) (g : ℕ → ℕ → ℕ) :
    ((List.range (n * n)).map (fun p ↦ g (p / n) (p % n))).sum =
      ∑ i : Fin n, ∑ j : Fin n, g i.1 j.1 := by
  rw [sum_map_range_eq_fin, ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (divModEquiv hn) _ _ fun _ ↦ rfl

private lemma count_range_lt_of_le {n k : ℕ} (hk : k ≤ n) :
    ((List.range n).filter (fun r ↦ decide (r < k))).length = k := by
  induction n with
  | zero => simp [show k = 0 by omega]
  | succ n ih =>
    by_cases h : k ≤ n
    · simp only [List.range_succ, List.filter_append, List.length_append, List.filter_cons,
        List.filter_nil, show decide (n < k) = false by simp; omega]
      simpa using ih h
    · obtain rfl : k = n + 1 := by omega
      rw [List.filter_eq_self.mpr fun r hr ↦ by simp [List.mem_range.mp hr], List.length_range]

private def certAdj (n : ℕ) (w : List Bool) (i j : ℕ) : Bool :=
  w.getD (i * n + j) false

private def certDist (n : ℕ) (w : List Bool) (i j : ℕ) : ℕ :=
  ((List.range n).filter (fun r ↦ w.getD (n * n + (i * n + j) * n + r) false)).length

private def certDeg (n : ℕ) (w : List Bool) (i : ℕ) : ℕ :=
  ((List.range n).filter (fun k ↦ certAdj n w i k)).length

private def certNbrDistSum (n : ℕ) (w : List Bool) (i j : ℕ) : ℕ :=
  ((List.range (n * n)).filter (fun q ↦
    certAdj n w i (q / n) &&
      w.getD (n * n + ((q / n) * n + j) * n + q % n) false)).length

private lemma certDeg_eq_sum {n : ℕ} (w : List Bool) (i : ℕ) :
    certDeg n w i = ∑ k : Fin n, if certAdj n w i k.1 then 1 else 0 := by
  rw [certDeg, length_filter_eq_sum_ite, sum_map_range_eq_fin]

private lemma certNbrDistSum_eq_sum {n : ℕ} (hn : 0 < n) (w : List Bool) (i j : ℕ) :
    certNbrDistSum n w i j =
      ∑ k : Fin n, if certAdj n w i k.1 then certDist n w k.1 j else 0 := by
  rw [certNbrDistSum, length_filter_eq_sum_ite,
    sum_map_range_mul_self hn (fun k r ↦
      if (certAdj n w i k && w.getD (n * n + (k * n + j) * n + r) false) = true then 1 else 0)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  cases certAdj n w i k.1
  · simp
  · simp only [Bool.true_and, ↓reduceIte]
    rw [certDist, length_filter_eq_sum_ite, sum_map_range_eq_fin]

private def orstpVerifier (p : FixedDegORSTPInstance × List Bool) : Bool :=
  let n := p.1.numVertices
  let flat := orstpFlatList p.1
  let w := p.2
  decide (1 ≤ n) &&
    (List.range (n * n)).all (fun idx ↦
      decide (idx / n = idx % n) ||
        decide (flat.getD (2 + n + (idx / n) * n + idx % n) 0 =
          flat.getD (2 + n + (idx % n) * n + idx / n) 0)) &&
    (List.range (n * n)).all (fun idx ↦
      (!(decide (idx / n = idx % n)) || !(certAdj n w (idx / n) (idx % n))) &&
        (certAdj n w (idx / n) (idx % n) == certAdj n w (idx % n) (idx / n))) &&
    (List.range n).all (fun i ↦
      decide (certDeg n w i = flat.getD (2 + i) 0)) &&
    (List.range n).all (fun i ↦ decide (certDist n w i i = 0)) &&
    (List.range (n * n)).all (fun idx ↦
      !(certAdj n w (idx / n) (idx % n)) ||
        decide (1 ≤ certDist n w (idx / n) (idx % n))) &&
    (List.range (n * n)).all (fun idx ↦
      decide (idx / n = idx % n) ||
        decide (certNbrDistSum n w (idx / n) (idx % n) + 2 =
          certDeg n w (idx / n) * certDist n w (idx / n) (idx % n) + certDeg n w (idx / n))) &&
    decide (((List.range (n * n)).map (fun idx ↦
      if decide (idx / n = idx % n) then 0
      else flat.getD (2 + n + (idx / n) * n + idx % n) 0 *
        certDist n w (idx / n) (idx % n))).sum ≤ flat.getD 1 0)

private lemma computableInPolyTime_orstpFlatList :
    PBinList encodeFixedDegORSTP orstpFlatList :=
  (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl

private lemma computableInPolyTime_orstpNumVertices :
    PNat encodeFixedDegORSTP FixedDegORSTPInstance.numVertices :=
  ((psub (computableInPolyTime_orstpFlatList.comp computableInPolyTime_length_binaryNatList)
    (pconst 2)).comp computableInPolyTime_isqrt_unary).of_eq fun I ↦ by
      dsimp only [Function.comp_apply]
      rw [length_orstpFlatList, show 2 + I.numVertices + I.numVertices * I.numVertices - 2 =
        I.numVertices + I.numVertices * I.numVertices by omega, sqrt_add_mul_self]

private lemma computableInPolyTime_orstpVerifier :
    PBool (encodeProdList encodeFixedDegORSTP (id : List Bool → List Bool)) orstpVerifier := by
  let enc0 := encodeProdList encodeFixedDegORSTP (id : List Bool → List Bool)
  let enc1 := encodeProdList enc0 unaryUnit
  let encUV := encodeProdList enc0 (encodeProdList unaryUnit unaryUnit)
  let encUV1 := encodeProdList encUV unaryUnit
  have hflat0 : PBinList enc0 (fun p ↦ orstpFlatList p.1) :=
    pfst.comp computableInPolyTime_orstpFlatList
  have hn0 : PNat enc0 (fun p ↦ p.1.numVertices) :=
    pfst.comp computableInPolyTime_orstpNumVertices
  have hnn0 : PNat enc0 (fun p ↦ p.1.numVertices * p.1.numVertices) := pmul hn0 hn0
  have hw0 : PBits enc0 Prod.snd := psnd
  have hadjUV : PBool encUV
      (fun x ↦ certAdj x.1.1.numVertices x.1.2 x.2.1 x.2.2) :=
    pgetD (pfst.comp hw0)
      (padd (pmul (psnd.comp pfst) (pfst.comp hn0)) (psnd.comp psnd))
  have nY : PNat encUV1 (fun y ↦ y.1.1.1.numVertices) := pfst.comp (pfst.comp hn0)
  have wY : PBits encUV1 (fun y ↦ y.1.1.2) := pfst.comp (pfst.comp hw0)
  have uY : PNat encUV1 (fun y ↦ y.1.2.1) := pfst.comp (psnd.comp pfst)
  have vY : PNat encUV1 (fun y ↦ y.1.2.2) := pfst.comp (psnd.comp psnd)
  have rY0 : PNat encUV1 Prod.snd := psnd
  have hdistUV : PNat encUV
      (fun x ↦ certDist x.1.1.numVertices x.1.2 x.2.1 x.2.2) :=
    (pfst.comp hn0).count_lt
      (pgetD wY (padd (padd (pmul nY nY) (pmul (padd (pmul uY nY) vY) nY)) rY0))
  have hdegU : PNat enc1 (fun q ↦ certDeg q.1.1.numVertices q.1.2 q.2) :=
    (pfst.comp hn0).count_lt
      (((pfst.comp pfst).prodMk ((pfst.comp psnd).prodMk psnd)).comp hadjUV)
  have hnbrSumUV : PNat encUV
      (fun x ↦ certNbrDistSum x.1.1.numVertices x.1.2 x.2.1 x.2.2) :=
    let kY := pdiv rY0 nY
    let rY := pmod rY0 nY
    (pmul (pfst.comp hn0) (pfst.comp hn0)).count_lt
      ((((pfst.comp pfst).prodMk (uY.prodMk kY)).comp hadjUV).and
        (pgetD wY (padd (padd (pmul nY nY) (pmul (padd (pmul kY nY) vY) nY)) rY)))
  have hreqUV : PBin encUV
      (fun x ↦ (orstpFlatList x.1.1).getD
        (2 + x.1.1.numVertices + x.2.1 * x.1.1.numVertices + x.2.2) 0) :=
    pgetDBin (pfst.comp hflat0)
      (padd (padd (padd (pconst 2) (pfst.comp hn0))
        (pmul (psnd.comp pfst) (pfst.comp hn0))) (psnd.comp psnd))
  let hn1 : PNat enc1 (fun q ↦ q.1.1.numVertices) := pfst.comp hn0
  let hu1 : PNat enc1 (fun q ↦ q.2 / q.1.1.numVertices) := pdiv psnd hn1
  let hv1 : PNat enc1 (fun q ↦ q.2 % q.1.1.numVertices) := pmod psnd hn1
  let pairDM : ComputableInPolyTime enc1 encUV
      (fun q ↦ (q.1, (q.2 / q.1.1.numVertices, q.2 % q.1.1.numVertices))) :=
    pfst.prodMk (hu1.prodMk hv1)
  let pairSW : ComputableInPolyTime enc1 encUV
      (fun q ↦ (q.1, (q.2 % q.1.1.numVertices, q.2 / q.1.1.numVertices))) :=
    pfst.prodMk (hv1.prodMk hu1)
  let pairDiag : ComputableInPolyTime enc1 encUV (fun q ↦ (q.1, (q.2, q.2))) :=
    pfst.prodMk (psnd.prodMk psnd)
  let degAtDiv : PNat enc1 (fun q ↦ certDeg q.1.1.numVertices q.1.2 (q.2 / q.1.1.numVertices)) :=
    (pfst.prodMk hu1).comp hdegU
  have hchk1 := ple (pconst 1) hn0
  have hchk2 := hnn0.forall_lt
    ((peq hu1 hv1).or (peqBin (pairDM.comp hreqUV) (pairSW.comp hreqUV)))
  have hchk3 := hnn0.forall_lt
    (((peq hu1 hv1).not.or (pairDM.comp hadjUV).not).and
      ((pairDM.comp hadjUV).beq_bool (pairSW.comp hadjUV)))
  have hchk4 := hn0.forall_lt
    (peqBin (punaryToBin hdegU) (pgetDBin (pfst.comp hflat0) (padd (pconst 2) psnd)))
  have hchk5a := hn0.forall_lt (peq (pairDiag.comp hdistUV) (pconst 0))
  have hchk5b := hnn0.forall_lt
    ((pairDM.comp hadjUV).not.or (ple (pconst 1) (pairDM.comp hdistUV)))
  have hchk5c := hnn0.forall_lt
    ((peq hu1 hv1).or (peq (padd (pairDM.comp hnbrSumUV) (pconst 2))
      (padd (pmul degAtDiv (pairDM.comp hdistUV)) degAtDiv)))
  have helemCost : PBin enc1 (fun q ↦
      if decide (q.2 / q.1.1.numVertices = q.2 % q.1.1.numVertices) then 0
      else (orstpFlatList q.1.1).getD
        (2 + q.1.1.numVertices + (q.2 / q.1.1.numVertices) * q.1.1.numVertices +
          q.2 % q.1.1.numVertices) 0 *
        certDist q.1.1.numVertices q.1.2 (q.2 / q.1.1.numVertices) (q.2 % q.1.1.numVertices)) :=
    ComputableInPolyTime.ite (peq hu1 hv1) (pconst 0)
      (pmulBin (pairDM.comp hreqUV) (punaryToBin (pairDM.comp hdistUV)))
  have hchk6 := pleBin
    ((hnn0.build_binaryNatList helemCost).comp computableInPolyTime_sum_binaryNatList)
    (pgetDBin hflat0 (pconst 1))
  exact (((((((hchk1.and hchk2).and hchk3).and hchk4).and hchk5a).and hchk5b).and hchk5c).and
    hchk6).of_eq fun _ ↦ rfl

private lemma dist_le_card_of_isTree {n : ℕ} {T : SimpleGraph (Fin n)} (hT : T.IsTree)
    (i j : Fin n) : T.dist i j ≤ n := by
  obtain ⟨p, hp, hlen⟩ := hT.connected.exists_path_of_dist i j
  have hnodup := hp.support_nodup.length_le_card
  rw [p.length_support, hlen, Fintype.card_fin] at hnodup
  omega

/-- Fixed-Degree ORSTP belongs to `Computability.InNP` under `encodeFixedDegORSTP`. -/
theorem fixedDegORSTPLanguage_inNP : InNP encodeFixedDegORSTP fixedDegORSTPLanguage := by
  refine inNP_iff.mpr ⟨Polynomial.X ^ 2, orstpVerifier, computableInPolyTime_orstpVerifier,
    fun I ↦ ?_⟩
  rcases I with ⟨n, deg, req, bound⟩
  let I : FixedDegORSTPInstance := ⟨n, deg, req, bound⟩
  change I ∈ fixedDegORSTPLanguage ↔
    ∃ w : List Bool, w.length ≤ (Polynomial.X ^ 2).eval (encodeFixedDegORSTP I).length ∧
      orstpVerifier (I, w) = true
  rw [mem_fixedDegORSTPLanguage_iff_nat]
  simp only [Polynomial.eval_pow, Polynomial.eval_X]
  constructor
  · rintro ⟨hsymm, T, hT, hcost⟩
    classical
    have hn_pos : 0 < n := by
      rcases hT.2.1.connected.nonempty with ⟨v⟩
      exact Nat.pos_of_ne_zero fun h0 ↦ Fin.elim0 (h0 ▸ v)
    obtain ⟨_, htree, hdeg⟩ := (isAdmissibleTree_iff_degree ⊤ deg T).mp hT
    let wAdj : List Bool := (List.range (n * n)).map fun p ↦
      if hp : p < n * n then decide (T.Adj (divModEquiv hn_pos ⟨p, hp⟩).1
        (divModEquiv hn_pos ⟨p, hp⟩).2)
      else false
    let wDist : List Bool := (List.range (n * n * n)).map fun t ↦
      if ht : t < n * n * n then
        let p := t / n
        let r := t % n
        have hp : p < n * n := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact ht)
        decide (r < T.dist (divModEquiv hn_pos ⟨p, hp⟩).1 (divModEquiv hn_pos ⟨p, hp⟩).2)
      else false
    let w := wAdj ++ wDist
    have hw_len : w.length ≤ (encodeFixedDegORSTP I).length ^ 2 := by
      have hflat := flat_length_le_length_encodeFixedDegORSTP I
      have hw_eq : w.length = n * n + n * n * n := by simp [w, wAdj, wDist]
      have hsq : n * n + n * n * n ≤ (2 + n + n * n) ^ 2 := by nlinarith
      exact hw_eq ▸ hsq.trans (Nat.pow_le_pow_left hflat 2)
    have hadj_spec : ∀ i j : Fin n, certAdj n w i.1 j.1 = decide (T.Adj i j) := fun i j ↦ by
      have hp : i.1 * n + j.1 < n * n := by nlinarith [i.2, j.2]
      have hlenAdj : wAdj.length = n * n := by simp [wAdj]
      rw [certAdj, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by rw [hlenAdj]; exact hp),
        List.getElem?_eq_getElem (by rw [hlenAdj]; exact hp)]
      simp only [Option.getD_some, wAdj, List.getElem_map, List.getElem_range, hp, ↓reduceDIte]
      have heq : divModEquiv hn_pos ⟨i.1 * n + j.1, hp⟩ = (i, j) :=
        (divModEquiv hn_pos).apply_symm_apply (i, j)
      rw [heq]
    have hdist_bit : ∀ (i j : Fin n) {r : ℕ}, r < n →
        w.getD (n * n + (i.1 * n + j.1) * n + r) false = decide (r < T.dist i j) := by
      intro i j r hr
      have hp : i.1 * n + j.1 < n * n := by nlinarith [i.2, j.2]
      have ht : (i.1 * n + j.1) * n + r < n * n * n := by nlinarith [hp, hr]
      have hlenAdj : wAdj.length = n * n := by simp [wAdj]
      have hlenDist : wDist.length = n * n * n := by simp [wDist]
      rw [show n * n + (i.1 * n + j.1) * n + r = n * n + ((i.1 * n + j.1) * n + r) by omega,
        List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by rw [hlenAdj]; omega), hlenAdj,
        Nat.add_sub_cancel_left, List.getElem?_eq_getElem (by rw [hlenDist]; exact ht)]
      simp only [Option.getD_some, wDist, List.getElem_map, List.getElem_range, ht, ↓reduceDIte]
      have hdiv_t : ((i.1 * n + j.1) * n + r) / n = i.1 * n + j.1 := mul_add_div_of_lt hr
      have hmod_t : ((i.1 * n + j.1) * n + r) % n = r := mul_add_mod_of_lt hr
      have heq : divModEquiv hn_pos ⟨i.1 * n + j.1, hp⟩ = (i, j) :=
        (divModEquiv hn_pos).apply_symm_apply (i, j)
      simp only [hdiv_t, hmod_t, heq]
    have hdist_spec : ∀ i j : Fin n, certDist n w i.1 j.1 = T.dist i j := fun i j ↦ by
      rw [certDist]
      have hcongr : (List.range n).filter
          (fun r ↦ w.getD (n * n + (i.1 * n + j.1) * n + r) false) =
          (List.range n).filter (fun r ↦ decide (r < T.dist i j)) :=
        List.filter_congr fun r hr ↦ hdist_bit i j (List.mem_range.mp hr)
      rw [hcongr]
      exact count_range_lt_of_le (dist_le_card_of_isTree htree i j)
    have hdeg_spec : ∀ i : Fin n, certDeg n w i.1 = T.degree i := fun i ↦ by
      rw [certDeg_eq_sum, ← T.card_neighborFinset_eq_degree, Finset.card_eq_sum_ones,
        ← Finset.sum_filter]
      have hset : Finset.univ.filter (fun k : Fin n ↦ certAdj n w i.1 k.1 = true) =
          T.neighborFinset i := by
        ext k
        simp [hadj_spec i k, mem_neighborFinset]
      rw [← hset, Finset.sum_filter]
    refine ⟨w, hw_len, ?_⟩
    dsimp only [orstpVerifier, I]
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range]
    refine ⟨⟨⟨⟨⟨⟨⟨decide_eq_true hn_pos, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · intro idx hidx
      let u : Fin n := ⟨idx / n, Nat.div_lt_of_lt_mul hidx⟩
      let v : Fin n := ⟨idx % n, Nat.mod_lt idx hn_pos⟩
      by_cases huv : u = v
      · have heq : idx / n = idx % n := congrArg Fin.val huv
        rw [Bool.or_eq_true]
        exact Or.inl (decide_eq_true heq)
      · rw [Bool.or_eq_true]
        right
        rw [decide_eq_true_eq]
        change (orstpFlatList I).getD (2 + I.numVertices + u.1 * I.numVertices + v.1) 0 =
          (orstpFlatList I).getD (2 + I.numVertices + v.1 * I.numVertices + u.1) 0
        rw [orstpFlatList_getD_req I u v, orstpFlatList_getD_req I v u]
        exact hsymm u v huv
    · intro idx hidx
      let u : Fin n := ⟨idx / n, Nat.div_lt_of_lt_mul hidx⟩
      let v : Fin n := ⟨idx % n, Nat.mod_lt idx hn_pos⟩
      change (!(decide (u.1 = v.1)) || !(certAdj n w u.1 v.1)) = true ∧
        (certAdj n w u.1 v.1 == certAdj n w v.1 u.1) = true
      rw [hadj_spec u v, hadj_spec v u]
      by_cases huv : u = v
      · rw [huv]
        simp
      · have hval : u.1 ≠ v.1 := fun h ↦ huv (Fin.ext h)
        simp [hval, T.adj_comm]
    · intro i hi
      let u : Fin n := ⟨i, hi⟩
      rw [decide_eq_true_eq]
      change certDeg n w u.1 = (orstpFlatList I).getD (2 + u.1) 0
      rw [hdeg_spec u, orstpFlatList_getD_deg I u]
      exact hdeg u
    · intro i hi
      let u : Fin n := ⟨i, hi⟩
      rw [decide_eq_true_eq]
      change certDist n w u.1 u.1 = 0
      rw [hdist_spec u u, T.dist_self]
    · intro idx hidx
      let u : Fin n := ⟨idx / n, Nat.div_lt_of_lt_mul hidx⟩
      let v : Fin n := ⟨idx % n, Nat.mod_lt idx hn_pos⟩
      change (!(certAdj n w u.1 v.1) || decide (1 ≤ certDist n w u.1 v.1)) = true
      rw [hadj_spec u v, hdist_spec u v]
      by_cases hadj : T.Adj u v
      · simp [hadj, dist_eq_one_iff_adj.mpr hadj]
      · simp [hadj]
    · intro idx hidx
      let u : Fin n := ⟨idx / n, Nat.div_lt_of_lt_mul hidx⟩
      let v : Fin n := ⟨idx % n, Nat.mod_lt idx hn_pos⟩
      by_cases huv : u = v
      · have heq : idx / n = idx % n := congrArg Fin.val huv
        rw [Bool.or_eq_true]
        exact Or.inl (decide_eq_true heq)
      · rw [Bool.or_eq_true]
        right
        rw [decide_eq_true_eq]
        change certNbrDistSum n w u.1 v.1 + 2 =
          certDeg n w u.1 * certDist n w u.1 v.1 + certDeg n w u.1
        have hnbr : (certNbrDistSum n w u.1 v.1 : ℝ) =
            ∑ k ∈ T.neighborFinset u, (T.dist k v : ℝ) := by
          rw [certNbrDistSum_eq_sum hn_pos]
          push_cast
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun k _ ↦ by rw [hdist_spec k v]
          ext k
          simp [hadj_spec u k, mem_neighborFinset]
        have hbapat := htree.sum_neighbor_dist_sub_degree_mul_dist ℝ huv
        have hreal : (certNbrDistSum n w u.1 v.1 : ℝ) + 2 =
            (certDeg n w u.1 : ℝ) * (certDist n w u.1 v.1 : ℝ) + (certDeg n w u.1 : ℝ) := by
          rw [hnbr, hdeg_spec u, hdist_spec u v]
          linarith
        exact_mod_cast hreal
    · rw [decide_eq_true_eq]
      change ((List.range (n * n)).map (fun idx ↦
        if decide (idx / n = idx % n) then 0
        else (orstpFlatList I).getD (2 + n + (idx / n) * n + idx % n) 0 *
          certDist n w (idx / n) (idx % n))).sum ≤ (orstpFlatList I).getD 1 0
      rw [orstpFlatList_getD_one I]
      let g : ℕ → ℕ → ℕ := fun a b ↦
        if decide (a = b) then 0
        else (orstpFlatList I).getD (2 + n + a * n + b) 0 * certDist n w a b
      change ((List.range (n * n)).map (fun idx ↦ g (idx / n) (idx % n))).sum ≤ bound
      rw [sum_map_range_mul_self hn_pos g]
      have hsum_eq : (∑ u : Fin n, ∑ v : Fin n, g u.1 v.1) =
          ∑ u : Fin n, ∑ v ∈ Finset.univ.erase u, req u v * T.dist u v := by
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [← Finset.add_sum_erase Finset.univ (fun v : Fin n ↦ g u.1 v.1) (Finset.mem_univ u)]
        have hdiag : g u.1 u.1 = 0 := by simp [g]
        rw [hdiag, zero_add]
        refine Finset.sum_congr rfl fun v hv ↦ ?_
        have hne : u.1 ≠ v.1 := fun h ↦ (Finset.mem_erase.mp hv).1 (Fin.ext h).symm
        simp only [g, decide_eq_false hne, Bool.false_eq_true, ↓reduceIte, hdist_spec u v]
        have hreq := orstpFlatList_getD_req I u v
        dsimp only [I] at hreq ⊢
        rw [hreq]
      rwa [hsum_eq]
  · rintro ⟨w, _, hV⟩
    classical
    dsimp only [orstpVerifier, I] at hV
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at hV
    rcases hV with ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5a⟩, h5b⟩, h5c⟩, h6⟩
    have hn_pos : 1 ≤ n := of_decide_eq_true h1
    have : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
    have hsymm : ∀ u v : Fin n, u ≠ v → req u v = req v u := by
      intro u v huv
      have hp : u.1 * n + v.1 < n * n := by nlinarith [u.2, v.2]
      have h2uv := h2 (u.1 * n + v.1) hp
      rw [mul_add_div_of_lt v.2, mul_add_mod_of_lt v.2] at h2uv
      have hne : u.1 ≠ v.1 := fun h ↦ huv (Fin.ext h)
      simp only [decide_eq_false hne, Bool.false_or, decide_eq_true_eq] at h2uv
      have hr1 := orstpFlatList_getD_req I u v
      have hr2 := orstpFlatList_getD_req I v u
      dsimp only [I] at hr1 hr2
      rwa [hr1, hr2] at h2uv
    have hloop : ∀ u : Fin n, certAdj n w u.1 u.1 = false := by
      intro u
      have hp : u.1 * n + u.1 < n * n := by nlinarith [u.2]
      have h3u := (h3 (u.1 * n + u.1) hp).1
      rw [mul_add_div_of_lt u.2, mul_add_mod_of_lt u.2] at h3u
      simpa using h3u
    have hadj_symm : ∀ u v : Fin n, certAdj n w u.1 v.1 = certAdj n w v.1 u.1 := by
      intro u v
      have hp : u.1 * n + v.1 < n * n := by nlinarith [u.2, v.2]
      have h3uv := (h3 (u.1 * n + v.1) hp).2
      rw [mul_add_div_of_lt v.2, mul_add_mod_of_lt v.2, beq_iff_eq] at h3uv
      exact h3uv
    let T : SimpleGraph (Fin n) :=
      { Adj := fun u v ↦ certAdj n w u.1 v.1 = true
        symm := ⟨fun u v h ↦ by rwa [hadj_symm v u]⟩
        loopless := ⟨fun u h ↦ by rw [hloop u] at h; cases h⟩ }
    have hdeg_T : ∀ u : Fin n, T.degree u = certDeg n w u.1 := fun u ↦ by
      rw [certDeg_eq_sum, ← T.card_neighborFinset_eq_degree, Finset.card_eq_sum_ones,
        ← Finset.sum_filter]
      congr 1
      ext k
      simp [T, mem_neighborFinset]
    have hdeg_I : ∀ u : Fin n, T.degree u = deg u := fun u ↦ by
      have h4u := of_decide_eq_true (h4 u.1 u.2)
      have hd := orstpFlatList_getD_deg I u
      dsimp only [I] at hd
      rw [hd] at h4u
      exact (hdeg_T u).trans h4u
    let D : Fin n → Fin n → ℝ := fun u v ↦ (certDist n w u.1 v.1 : ℝ)
    have hdiagD : ∀ u : Fin n, D u u = 0 := fun u ↦ by
      have h5u := of_decide_eq_true (h5a u.1 u.2)
      dsimp only [D]
      rw [h5u, Nat.cast_zero]
    have hgeD : ∀ u v : Fin n, T.Adj u v → 1 ≤ D u v := by
      intro u v hadj
      have hp : u.1 * n + v.1 < n * n := by nlinarith [u.2, v.2]
      have h5uv := h5b (u.1 * n + v.1) hp
      rw [mul_add_div_of_lt v.2, mul_add_mod_of_lt v.2] at h5uv
      change certAdj n w u.1 v.1 = true at hadj
      rw [hadj] at h5uv
      simp only [Bool.not_true, Bool.false_or, decide_eq_true_eq] at h5uv
      dsimp only [D]
      exact_mod_cast h5uv
    have heqD : ∀ u v : Fin n, u ≠ v →
        ∑ k ∈ T.neighborFinset u, D k v - (T.degree u : ℝ) * D u v = (T.degree u : ℝ) - 2 := by
      intro u v huv
      have hp : u.1 * n + v.1 < n * n := by nlinarith [u.2, v.2]
      have h5uv := h5c (u.1 * n + v.1) hp
      rw [mul_add_div_of_lt v.2, mul_add_mod_of_lt v.2] at h5uv
      have hne : u.1 ≠ v.1 := fun h ↦ huv (Fin.ext h)
      simp only [decide_eq_false hne, Bool.false_or, decide_eq_true_eq] at h5uv
      have hnbr : ∑ k ∈ T.neighborFinset u, D k v = (certNbrDistSum n w u.1 v.1 : ℝ) := by
        rw [certNbrDistSum_eq_sum hn_pos]
        push_cast
        rw [← Finset.sum_filter]
        congr 1
        ext k
        simp [T, mem_neighborFinset]
      have hreal : (certNbrDistSum n w u.1 v.1 : ℝ) + 2 =
          (certDeg n w u.1 : ℝ) * D u v + (certDeg n w u.1 : ℝ) := by
        dsimp only [D]
        exact_mod_cast h5uv
      rw [hnbr, hdeg_T u]
      linarith
    obtain ⟨htree, hD_eq⟩ := isTree_and_eq_dist_of_laplacian_dist_eq hdiagD hgeD heqD
    have hdist_eq : ∀ u v : Fin n, certDist n w u.1 v.1 = T.dist u v := fun u v ↦ by
      have h := hD_eq u v
      dsimp only [D] at h
      exact_mod_cast h
    have hadm : IsAdmissibleTree ⊤ deg T :=
      (isAdmissibleTree_iff_degree ⊤ deg T).mpr ⟨le_top, htree, hdeg_I⟩
    refine ⟨hsymm, T, hadm, ?_⟩
    have h6' := of_decide_eq_true h6
    have hb := orstpFlatList_getD_one I
    dsimp only [I] at hb
    rw [hb] at h6'
    let g : ℕ → ℕ → ℕ := fun a b ↦
      if decide (a = b) then 0
      else (orstpFlatList I).getD (2 + n + a * n + b) 0 * certDist n w a b
    change ((List.range (n * n)).map (fun idx ↦ g (idx / n) (idx % n))).sum ≤ bound at h6'
    rw [sum_map_range_mul_self hn_pos g] at h6'
    have hsum_eq : (∑ u : Fin n, ∑ v : Fin n, g u.1 v.1) =
        ∑ u : Fin n, ∑ v ∈ Finset.univ.erase u, req u v * T.dist u v := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [← Finset.add_sum_erase Finset.univ (fun v : Fin n ↦ g u.1 v.1) (Finset.mem_univ u)]
      have hdiag : g u.1 u.1 = 0 := by simp [g]
      rw [hdiag, zero_add]
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      have hne : u.1 ≠ v.1 := fun h ↦ (Finset.mem_erase.mp hv).1 (Fin.ext h).symm
      simp only [g, decide_eq_false hne, Bool.false_eq_true, ↓reduceIte, hdist_eq u v]
      have hreq := orstpFlatList_getD_req I u v
      dsimp only [I] at hreq ⊢
      rw [hreq]
    rwa [← hsum_eq]

end NPMembership

/-! ### 4. Karp Reduction from Minimum Balanced Bisection and NP-Completeness -/

section KarpReductionAndCompleteness

/-- Core `(2 * m + 2)`-vertex Fixed-Degree ORSTP gadget (`m = G.1 / 2`) associated to a finite
graph `G` and cut threshold `B`, transporting `twoHubDeg m` and `{0, 1}` leaf adjacency weights
along `twoHubFinEquiv m` with cost bound `2 * ∑_{i ≠ j} A_{ij} + 2 * B`. -/
@[expose]
noncomputable def bisectionToORSTPCore (G : SimpleGraph.FinGraph) (B : ℕ) :
    FixedDegORSTPInstance :=
  let m := G.1 / 2
  let _ := Classical.decRel G.2.Adj
  { numVertices := 2 * m + 2
    deg := twoHubDeg m ∘ (twoHubFinEquiv m).symm
    req := fun u v ↦
      match (twoHubFinEquiv m).symm u, (twoHubFinEquiv m).symm v with
      | Sum.inl i, Sum.inl j =>
        if G.2.Adj ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ then 1 else 0
      | _, _ => 0
    bound := 2 * (∑ i : Fin G.1, ∑ j ∈ Finset.univ.erase i,
      if G.2.Adj i j then 1 else 0) + 2 * B }

/-- Polynomial-time many-one reduction from `Computability.minBisectionLanguage` to
`fixedDegORSTPLanguage`, mapping empty graphs (`n₀ = 0`) to `yesWitnessFixedDegORSTP`, odd-order
graphs (`n₀ % 2 ≠ 0`) to `noWitnessFixedDegORSTP`, and positive even-order graphs (`n₀ = 2 * m`,
`1 ≤ m`) to `bisectionToORSTPCore`. -/
noncomputable def minBisectionToORSTP (I : MinBisectionInstance) : FixedDegORSTPInstance :=
  if I.1.1 = 0 then yesWitnessFixedDegORSTP
  else if I.1.1 % 2 ≠ 0 then noWitnessFixedDegORSTP
  else bisectionToORSTPCore I.1 I.2

/-- Definitional unfolding of `minBisectionToORSTP`. -/
theorem minBisectionToORSTP_def (I : MinBisectionInstance) :
    minBisectionToORSTP I =
      (if I.1.1 = 0 then yesWitnessFixedDegORSTP
      else if I.1.1 % 2 ≠ 0 then noWitnessFixedDegORSTP
      else bisectionToORSTPCore I.1 I.2) := by rfl

private lemma encodeFinGraph_getD_entry (G : SimpleGraph.FinGraph) (i j : Fin G.1) :
    (SimpleGraph.encodeFinGraph G).getD (i.1 * G.1 + j.1) false =
      let _ := Classical.decRel G.2.Adj; decide (G.2.Adj i j) := by
  rw [List.getD_eq_getElem?_getD, SimpleGraph.encodeFinGraph_def,
    getElem?_flatMap_const (m := G.1) (fun _ ↦ by simp) _ i.1 j.1 j.2]
  simp [i.2, j.2]

private lemma filter_encodeFinGraph_eq_sum (G : SimpleGraph.FinGraph) :
    ((List.range (G.1 * G.1)).filter
      (fun p ↦ (SimpleGraph.encodeFinGraph G).getD p false)).length =
      let _ := Classical.decRel G.2.Adj
      ∑ i : Fin G.1, ∑ j ∈ Finset.univ.erase i, if G.2.Adj i j then 1 else 0 := by
  classical
  by_cases hn0 : G.1 = 0
  · rcases G with ⟨n₀, G₀⟩
    dsimp only at hn0 ⊢
    subst hn0; simp
  · have hpos : 0 < G.1 := Nat.pos_of_ne_zero hn0
    have hcongr : (List.range (G.1 * G.1)).filter
        (fun p ↦ (SimpleGraph.encodeFinGraph G).getD p false) =
        (List.range (G.1 * G.1)).filter
          (fun p ↦ (SimpleGraph.encodeFinGraph G).getD ((p / G.1) * G.1 + p % G.1) false) :=
      List.filter_congr fun p _ ↦ by rw [Nat.mul_comm (p / G.1) G.1, Nat.div_add_mod p G.1]
    rw [hcongr, length_filter_eq_sum_ite,
      sum_map_range_mul_self hpos (fun a b ↦
        if (SimpleGraph.encodeFinGraph G).getD (a * G.1 + b) false = true then 1 else 0)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.add_sum_erase Finset.univ
      (fun j : Fin G.1 ↦
        if (SimpleGraph.encodeFinGraph G).getD (i.1 * G.1 + j.1) false = true then 1 else 0)
      (Finset.mem_univ i)]
    have hdiag : (SimpleGraph.encodeFinGraph G).getD (i.1 * G.1 + i.1) false = false := by
      rw [encodeFinGraph_getD_entry G i i]; simp
    rw [hdiag]
    simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [encodeFinGraph_getD_entry G i j]; simp

/-- Correctness of the Karp reduction `minBisectionToORSTP`: an instance `I` belongs to
`Computability.minBisectionLanguage` if and only if `minBisectionToORSTP I` belongs to
`fixedDegORSTPLanguage`. -/
theorem minBisectionToORSTP_mem_iff (I : MinBisectionInstance) :
    minBisectionToORSTP I ∈ fixedDegORSTPLanguage ↔ I ∈ minBisectionLanguage := by
  classical
  rcases I with ⟨G, B⟩
  rw [minBisectionToORSTP_def]
  by_cases hn0 : G.1 = 0
  · simp only [hn0, ↓reduceIte]
    refine iff_of_true yesWitnessFixedDegORSTP_mem ?_
    rcases G with ⟨n₀, G₀⟩
    dsimp only at hn0; subst hn0
    rw [minBisectionLanguage_def, Set.mem_ofPred_eq]
    exact ⟨⟨0, rfl⟩, ∅, by simp, by rw [edgeBoundaryCard_eq_sum_ite]; simp⟩
  · by_cases hodd : G.1 % 2 ≠ 0
    · simp only [hn0, hodd, ne_eq, not_false_eq_true, ↓reduceIte]
      refine iff_of_false noWitnessFixedDegORSTP_not_mem ?_
      rw [minBisectionLanguage_def, Set.mem_ofPred_eq]
      rintro ⟨⟨m, hm⟩, -⟩; dsimp only at hm; omega
    · have heven_mod : G.1 % 2 = 0 := not_not.mp hodd
      simp only [hn0, heven_mod, ne_eq, not_true_eq_false, ↓reduceIte]
      set m := G.1 / 2
      have hm : 1 ≤ m := by omega
      have h2m : 2 * m = G.1 := by omega
      let eFin : Fin (2 * m) ≃ Fin G.1 := finCongr h2m
      let μ : Fin (2 * m) → Fin (2 * m) → ℝ := fun i j ↦
        if G.2.Adj (eFin i) (eFin j) then 1 else 0
      have hμ_symm : ∀ i j : Fin (2 * m), μ i j = μ j i := fun i j ↦ by
        simp only [μ, G.2.adj_comm]
      have hC_deg : (bisectionToORSTPCore G B).deg =
          twoHubDeg m ∘ (twoHubFinEquiv m).symm := rfl
      have hC_req : ∀ u v : Fin (2 * m + 2),
          ((bisectionToORSTPCore G B).req u v : ℝ) =
            twoHubReq μ ((twoHubFinEquiv m).symm u) ((twoHubFinEquiv m).symm v) := by
        intro u v
        dsimp only [bisectionToORSTPCore]
        rcases h1 : (twoHubFinEquiv m).symm u with i | a <;>
          rcases h2 : (twoHubFinEquiv m).symm v with j | b
        · simp only [twoHubReq_inl_inl, μ]
          have hi : (⟨i.1, by omega⟩ : Fin G.1) = eFin i := rfl
          have hj : (⟨j.1, by omega⟩ : Fin G.1) = eFin j := rfl
          rw [hi, hj]
          by_cases hadj : G.2.Adj (eFin i) (eFin j) <;> simp [hadj]
        · simp
        · simp
        · simp
      have hbase_eq : (∑ i : Fin (2 * m), ∑ j ∈ Finset.univ.erase i, μ i j) =
          ((∑ i : Fin G.1, ∑ j ∈ Finset.univ.erase i,
            if G.2.Adj i j then 1 else 0 : ℕ) : ℝ) := by
        have hlhs : (∑ i : Fin (2 * m), ∑ j ∈ Finset.univ.erase i, μ i j) =
            ∑ i : Fin (2 * m), ∑ j : Fin (2 * m), μ i j := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have h := Finset.add_sum_erase Finset.univ (fun j ↦ μ i j) (Finset.mem_univ i)
          have hdiag : μ i i = 0 := by simp [μ]
          rw [hdiag, zero_add] at h; exact h
        have hrhs : ((∑ i : Fin G.1, ∑ j ∈ Finset.univ.erase i,
            if G.2.Adj i j then 1 else 0 : ℕ) : ℝ) =
            ∑ i : Fin G.1, ∑ j : Fin G.1, (if G.2.Adj i j then (1 : ℝ) else 0) := by
          push_cast
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have h := Finset.add_sum_erase Finset.univ
            (fun j : Fin G.1 ↦ if G.2.Adj i j then (1 : ℝ) else 0) (Finset.mem_univ i)
          simp only [G.2.loopless.irrefl i, ↓reduceIte, zero_add] at h
          exact h
        rw [hlhs, hrhs]
        exact Fintype.sum_equiv eFin _ _ fun i ↦ Fintype.sum_equiv eFin _ _ fun _ ↦ rfl
      have hcut_eq : ∀ S : Finset (Fin (2 * m)),
          weightedCut μ S = (edgeBoundaryCard G.2 (S.map eFin.toEmbedding) : ℝ) := by
        intro S
        rw [edgeBoundaryCard_eq_sum_ite, weightedCut_def]
        push_cast
        have hcompl : (S.map eFin.toEmbedding)ᶜ = Sᶜ.map eFin.toEmbedding := by
          ext x; simp [Finset.mem_map_equiv]
        rw [hcompl, Finset.sum_map]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [Finset.sum_map]; rfl
      have hbound_eq : ((bisectionToORSTPCore G B).bound : ℝ) =
          2 * ((∑ i : Fin G.1, ∑ j ∈ Finset.univ.erase i,
            if G.2.Adj i j then 1 else 0 : ℕ) : ℝ) + 2 * (B : ℝ) := by
        dsimp only [bisectionToORSTPCore]; push_cast; ring
      rw [mem_fixedDegORSTPLanguage_iff, minBisectionLanguage_def, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨_, T, hT, hcost⟩
        have hT' : IsAdmissibleTree ⊤ (twoHubDeg m) (T.comap (twoHubFinEquiv m)) := by
          have hadm := (isAdmissibleTree_top_comap_equiv (twoHubFinEquiv m)
            (twoHubDeg m ∘ (twoHubFinEquiv m).symm) T).mpr hT
          have hcomp : (twoHubDeg m ∘ (twoHubFinEquiv m).symm) ∘ twoHubFinEquiv m =
              twoHubDeg m := by
            funext x; simp
          rwa [hcomp] at hadm
        obtain ⟨S, hS, heqT⟩ := eq_twoHubTree_of_isAdmissibleTree hm hT'
        have hcost_eq : commCost (twoHubReq μ) (T.comap (twoHubFinEquiv m)) =
            commCost (fun u v ↦ ((bisectionToORSTPCore G B).req u v : ℝ)) T := by
          have hreq : (fun x y : TwoHubVert m ↦
              ((bisectionToORSTPCore G B).req (twoHubFinEquiv m x) (twoHubFinEquiv m y) : ℝ)) =
              twoHubReq μ := by
            funext x y
            have h := hC_req (twoHubFinEquiv m x) (twoHubFinEquiv m y)
            rwa [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h
          rw [← hreq]
          exact commCost_comap_equiv (twoHubFinEquiv m)
            (fun u v ↦ ((bisectionToORSTPCore G B).req u v : ℝ)) T
        rw [heqT, commCost_twoHubTree hμ_symm hS, hbase_eq, hcut_eq S] at hcost_eq
        rw [hbound_eq] at hcost
        have hcut_real : (edgeBoundaryCard G.2 (S.map eFin.toEmbedding) : ℝ) ≤ (B : ℝ) := by
          linarith
        exact ⟨⟨m, by dsimp only; omega⟩, S.map eFin.toEmbedding,
          by dsimp only; rw [Finset.card_map, hS, h2m], Nat.cast_le.mp hcut_real⟩
      · rintro ⟨_, S', hS'_card, hS'_cut⟩
        dsimp only at hS'_card hS'_cut
        let S : Finset (Fin (2 * m)) := S'.map eFin.symm.toEmbedding
        have hS : S.card = m := by rw [Finset.card_map]; omega
        have hS_map : S.map eFin.toEmbedding = S' := by
          ext x; simp [S, Finset.mem_map_equiv]
        have hreq_symm : ∀ u v : Fin (2 * m + 2), u ≠ v →
            (bisectionToORSTPCore G B).req u v = (bisectionToORSTPCore G B).req v u := by
          intro u v _
          have hsymm2 : twoHubReq μ ((twoHubFinEquiv m).symm u) ((twoHubFinEquiv m).symm v) =
              twoHubReq μ ((twoHubFinEquiv m).symm v) ((twoHubFinEquiv m).symm u) := by
            rcases (twoHubFinEquiv m).symm u with i | a <;>
              rcases (twoHubFinEquiv m).symm v with j | b
            · exact hμ_symm i j
            · rfl
            · rfl
            · rfl
          have hreal : ((bisectionToORSTPCore G B).req u v : ℝ) =
              ((bisectionToORSTPCore G B).req v u : ℝ) := by
            rw [hC_req u v, hC_req v u, hsymm2]
          exact_mod_cast hreal
        have hadm : IsAdmissibleTree ⊤ (bisectionToORSTPCore G B).deg
            ((twoHubTree m S).comap (twoHubFinEquiv m).symm) := by
          change IsAdmissibleTree ⊤ (twoHubDeg m ∘ (twoHubFinEquiv m).symm)
            ((twoHubTree m S).comap (twoHubFinEquiv m).symm)
          rw [isAdmissibleTree_top_comap_equiv]
          exact isAdmissibleTree_twoHubTree hS
        refine ⟨hreq_symm, (twoHubTree m S).comap (twoHubFinEquiv m).symm, hadm, ?_⟩
        have hreq_fun : (fun u v : Fin (2 * m + 2) ↦
            ((bisectionToORSTPCore G B).req u v : ℝ)) =
            fun u v ↦ twoHubReq μ ((twoHubFinEquiv m).symm u) ((twoHubFinEquiv m).symm v) :=
          funext fun u ↦ funext fun v ↦ hC_req u v
        change commCost (fun u v : Fin (2 * m + 2) ↦
          ((bisectionToORSTPCore G B).req u v : ℝ))
          ((twoHubTree m S).comap (twoHubFinEquiv m).symm) ≤
          ((bisectionToORSTPCore G B).bound : ℝ)
        rw [hreq_fun, commCost_comap_equiv, commCost_twoHubTree hμ_symm hS,
          hbase_eq, hcut_eq S, hS_map, hbound_eq]
        have hcut_real : (edgeBoundaryCard G.2 S' : ℝ) ≤ (B : ℝ) :=
          Nat.cast_le.mpr hS'_cut
        linarith

/-- `minBisectionToORSTP` is computable in polynomial time from `Computability.encodeMinBisection`
to `encodeFixedDegORSTP`. -/
theorem computableInPolyTime_minBisectionToORSTP :
    ComputableInPolyTime encodeMinBisection encodeFixedDegORSTP minBisectionToORSTP := by
  let enc0 := encodeMinBisection
  let enc1 := encodeProdList enc0 unaryUnit
  have hbits0 : PBits enc0 (fun I ↦ SimpleGraph.encodeFinGraph I.1) :=
    computableInPolyTime_graph_minBisection.comp
      ((computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl)
  have hn0 : PNat enc0 (fun I ↦ I.1.1) := computableInPolyTime_numVertices_minBisection
  have hB0 : PNat enc0 Prod.snd := computableInPolyTime_target_minBisection
  have hm0 : PNat enc0 (fun I ↦ I.1.1 / 2) := pdiv hn0 (pconst 2)
  have h2m0 : PNat enc0 (fun I ↦ 2 * (I.1.1 / 2)) := pmul (pconst 2) hm0
  have hN0 : PNat enc0 (fun I ↦ 2 * (I.1.1 / 2) + 2) := padd h2m0 (pconst 2)
  have hL0 : PNat enc0 (fun I ↦
      2 + (2 * (I.1.1 / 2) + 2) + (2 * (I.1.1 / 2) + 2) * (2 * (I.1.1 / 2) + 2)) :=
    padd (padd (pconst 2) hN0) (pmul hN0 hN0)
  have hedgeSum0 : PNat enc0 (fun I ↦
      ((List.range (I.1.1 * I.1.1)).filter
        (fun p ↦ (SimpleGraph.encodeFinGraph I.1).getD p false)).length) :=
    (pmul hn0 hn0).count_lt (pgetD (pfst.comp hbits0) psnd)
  have hbound0 : PNat enc0 (fun I ↦
      2 * ((List.range (I.1.1 * I.1.1)).filter
        (fun p ↦ (SimpleGraph.encodeFinGraph I.1).getD p false)).length + 2 * I.2) :=
    padd (pmul (pconst 2) hedgeSum0) (pmul (pconst 2) hB0)
  let hn1 : PNat enc1 (fun q ↦ q.1.1.1) := pfst.comp hn0
  let hm1 : PNat enc1 (fun q ↦ q.1.1.1 / 2) := pfst.comp hm0
  let h2m1 : PNat enc1 (fun q ↦ 2 * (q.1.1.1 / 2)) := pfst.comp h2m0
  let hN1 : PNat enc1 (fun q ↦ 2 * (q.1.1.1 / 2) + 2) := pfst.comp hN0
  let hbits1 : PBits enc1 (fun q ↦ SimpleGraph.encodeFinGraph q.1.1) := pfst.comp hbits0
  let hrem1 : PNat enc1 (fun q ↦ q.2 - (2 + (2 * (q.1.1.1 / 2) + 2))) :=
    psub psnd (padd (pconst 2) hN1)
  let hu1 : PNat enc1 (fun q ↦
      (q.2 - (2 + (2 * (q.1.1.1 / 2) + 2))) / (2 * (q.1.1.1 / 2) + 2)) :=
    pdiv hrem1 hN1
  let hv1 : PNat enc1 (fun q ↦
      (q.2 - (2 + (2 * (q.1.1.1 / 2) + 2))) % (2 * (q.1.1.1 / 2) + 2)) :=
    pmod hrem1 hN1
  have hdegBranch : PNat enc1 (fun q ↦
      if decide (q.2 - 2 < 2 * (q.1.1.1 / 2)) then 1 else q.1.1.1 / 2 + 1) :=
    ComputableInPolyTime.ite (plt (psub psnd (pconst 2)) h2m1) (pconst 1) (padd hm1 (pconst 1))
  have hreqBranch : PNat enc1 (fun q ↦
      let N := 2 * (q.1.1.1 / 2) + 2
      let rem := q.2 - (2 + N)
      let u := rem / N
      let v := rem % N
      if (decide (u < 2 * (q.1.1.1 / 2)) && decide (v < 2 * (q.1.1.1 / 2))) &&
          (SimpleGraph.encodeFinGraph q.1.1).getD (u * q.1.1.1 + v) false then 1 else 0) :=
    ComputableInPolyTime.ite
      (((plt hu1 h2m1).and (plt hv1 h2m1)).and (pgetD hbits1 (padd (pmul hu1 hn1) hv1)))
      (pconst 1) (pconst 0)
  have hcoreElem : PNat enc1 (fun q ↦
      let N := 2 * (q.1.1.1 / 2) + 2
      if decide (q.2 = 0) then N
      else if decide (q.2 = 1) then
        2 * ((List.range (q.1.1.1 * q.1.1.1)).filter
          (fun p ↦ (SimpleGraph.encodeFinGraph q.1.1).getD p false)).length + 2 * q.1.2
      else if decide (q.2 < 2 + N) then
        if decide (q.2 - 2 < 2 * (q.1.1.1 / 2)) then 1 else q.1.1.1 / 2 + 1
      else
        let rem := q.2 - (2 + N)
        let u := rem / N
        let v := rem % N
        if (decide (u < 2 * (q.1.1.1 / 2)) && decide (v < 2 * (q.1.1.1 / 2))) &&
            (SimpleGraph.encodeFinGraph q.1.1).getD (u * q.1.1.1 + v) false then 1 else 0) :=
    ComputableInPolyTime.ite (peq psnd (pconst 0)) hN1
      (ComputableInPolyTime.ite (peq psnd (pconst 1)) (pfst.comp hbound0)
        (ComputableInPolyTime.ite (plt psnd (padd (pconst 2) hN1)) hdegBranch hreqBranch))
  have hcoreList : PBinList enc0 (fun I ↦ orstpFlatList (bisectionToORSTPCore I.1 I.2)) := by
    refine (hL0.build_binaryNatList (punaryToBin hcoreElem)).of_eq fun I ↦ ?_
    let C := bisectionToORSTPCore I.1 I.2
    refine List.ext_getElem (by simp; rfl) fun idx hidx1 hidx2 ↦ ?_
    simp only [List.length_map, List.length_range] at hidx1
    have hgetD : (orstpFlatList C)[idx] = (orstpFlatList C).getD idx 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx2]; rfl
    rw [hgetD, List.getElem_map, List.getElem_range]
    dsimp only
    set m := I.1.fst / 2
    set N := 2 * m + 2
    by_cases h0 : idx = 0
    · subst h0
      simp only [decide_true, ↓reduceIte]
      exact (orstpFlatList_getD_zero C).symm
    · by_cases h1 : idx = 1
      · subst h1
        simp only [show decide (1 = 0) = false by decide, Bool.false_eq_true, ↓reduceIte,
          decide_true, filter_encodeFinGraph_eq_sum I.1]
        exact (orstpFlatList_getD_one C).symm
      · by_cases hdeg_lt : idx < 2 + N
        · simp only [decide_eq_false h0, decide_eq_false h1, decide_eq_true hdeg_lt,
            Bool.false_eq_true, ↓reduceIte]
          let u : Fin N := ⟨idx - 2, by omega⟩
          have hd : (orstpFlatList C).getD idx 0 = C.deg u := by
            have hidx_u : idx = 2 + u.1 := by dsimp only [u]; omega
            rw [hidx_u]
            exact orstpFlatList_getD_deg C u
          rw [hd]
          dsimp only [C, bisectionToORSTPCore, Function.comp_apply]
          by_cases hu : idx - 2 < 2 * m
          · have hu' : u.1 < 2 * m := hu
            simp only [decide_eq_true hu, ↓reduceIte]
            rw [twoHubFinEquiv_symm_of_lt hu', twoHubDeg_inl]
          · have hu' : 2 * m ≤ u.1 := by dsimp only [u]; omega
            simp only [decide_eq_false hu, Bool.false_eq_true, ↓reduceIte]
            rw [twoHubFinEquiv_symm_of_ge hu', twoHubDeg_inr]
        · simp only [decide_eq_false h0, decide_eq_false h1, decide_eq_false hdeg_lt,
            Bool.false_eq_true, ↓reduceIte]
          have hN_pos : 0 < N := by omega
          have hrem_lt : idx - (2 + N) < N * N := by omega
          let u : Fin N := ⟨(idx - (2 + N)) / N, Nat.div_lt_of_lt_mul hrem_lt⟩
          let v : Fin N := ⟨(idx - (2 + N)) % N, Nat.mod_lt _ hN_pos⟩
          have hr : (orstpFlatList C).getD idx 0 = C.req u v := by
            have hidx_uv : idx = 2 + N + u.1 * N + v.1 := by
              have hdm := Nat.div_add_mod (idx - (2 + N)) N
              have hmul : N * ((idx - (2 + N)) / N) = u.1 * N := Nat.mul_comm _ _
              have hv_val : v.1 = (idx - (2 + N)) % N := rfl
              omega
            rw [hidx_uv]
            exact orstpFlatList_getD_req C u v
          rw [hr]
          change (if (decide (u.1 < 2 * m) && decide (v.1 < 2 * m)) &&
              (SimpleGraph.encodeFinGraph I.1).getD (u.1 * I.1.fst + v.1) false then 1 else 0) =
            C.req u v
          dsimp only [C, bisectionToORSTPCore]
          by_cases hu : u.1 < 2 * m
          · by_cases hv : v.1 < 2 * m
            · rw [twoHubFinEquiv_symm_of_lt hu, twoHubFinEquiv_symm_of_lt hv]
              have hbit := encodeFinGraph_getD_entry I.1 ⟨u.1, by omega⟩ ⟨v.1, by omega⟩
              change (SimpleGraph.encodeFinGraph I.1).getD (u.1 * I.1.fst + v.1) false = _ at hbit
              let _ := Classical.decRel I.1.2.Adj
              simp only [decide_eq_true hu, decide_eq_true hv, Bool.true_and, hbit]
              by_cases hadj : I.1.2.Adj ⟨u.1, by omega⟩ ⟨v.1, by omega⟩ <;> simp [hadj]
            · rw [twoHubFinEquiv_symm_of_lt hu, twoHubFinEquiv_symm_of_ge (by omega)]
              simp [hv]
          · rw [twoHubFinEquiv_symm_of_ge (by omega)]
            simp [hu]
  have hallList : PBinList enc0 (fun I ↦ orstpFlatList (minBisectionToORSTP I)) := by
    refine (ComputableInPolyTime.ite (peq hn0 (pconst 0))
      (pconst (orstpFlatList yesWitnessFixedDegORSTP))
      (ComputableInPolyTime.ite (peq (pmod hn0 (pconst 2)) (pconst 0)).not
        (pconst (orstpFlatList noWitnessFixedDegORSTP)) hcoreList)).of_eq fun I ↦ ?_
    rw [minBisectionToORSTP_def]
    by_cases h0 : I.1.1 = 0
    · simp [h0]
    · by_cases hodd : I.1.1 % 2 ≠ 0
      · simp [h0, hodd]
      · have hmod : I.1.1 % 2 = 0 := not_not.mp hodd
        simp [h0, hmod]
  rcases computableInPolyTime_iff.mp hallList with ⟨M⟩
  exact computableInPolyTime_iff.mpr
    ⟨{ M with outputsFun := fun I ↦ by simpa only [encodeFixedDegORSTP_def] using M.outputsFun I }⟩

/-- Polynomial-time many-one reducibility `minBisectionLanguage ≤_m^p fixedDegORSTPLanguage`. -/
theorem polyTimeManyOneReducible_minBisection_fixedDegORSTP :
    PolyTimeManyOneReducible encodeMinBisection encodeFixedDegORSTP
      minBisectionLanguage fixedDegORSTPLanguage :=
  polyTimeManyOneReducible_iff.mpr
    ⟨minBisectionToORSTP, computableInPolyTime_minBisectionToORSTP,
      fun I ↦ (minBisectionToORSTP_mem_iff I).symm⟩

/-- **Unconditional NP-hardness of Fixed-Degree ORSTP** under `encodeFixedDegORSTP`. -/
theorem th_NP_isNPHard : IsNPHard encodeFixedDegORSTP fixedDegORSTPLanguage :=
  IsNPHard.of_threeSAT_reducible
    ((polyTimeManyOneReducible_threeSAT_independentSet.trans
      polyTimeManyOneReducible_independentSet_minBisection).trans
      polyTimeManyOneReducible_minBisection_fixedDegORSTP)

/-- **Unconditional NP-completeness of Fixed-Degree ORSTP** under `encodeFixedDegORSTP`:
Fixed-Degree ORSTP over complete host graphs belongs to `InNP` and is `IsNPHard` with respect to
polynomial-time many-one reductions. -/
theorem th_NP : IsNPComplete encodeFixedDegORSTP fixedDegORSTPLanguage :=
  IsNPComplete.of_threeSAT_reducible fixedDegORSTPLanguage_inNP
    ((polyTimeManyOneReducible_threeSAT_independentSet.trans
      polyTimeManyOneReducible_independentSet_minBisection).trans
      polyTimeManyOneReducible_minBisection_fixedDegORSTP)

/-- **Cook–Karp `P = NP` collapse criterion for Fixed-Degree ORSTP**: `fixedDegORSTPLanguage`
belongs to `InP encodeFixedDegORSTP` if and only if `InP` and `InNP` coincide on all subsets of
`FixedDegORSTPInstance`. -/
theorem inP_fixedDegORSTPLanguage_iff_eq :
    InP encodeFixedDegORSTP fixedDegORSTPLanguage ↔
      {S : Set FixedDegORSTPInstance | InP encodeFixedDegORSTP S} =
        {S : Set FixedDegORSTPInstance | InNP encodeFixedDegORSTP S} :=
  th_NP.inP_iff_eq

end KarpReductionAndCompleteness

end Papers.arxiv_2101_03872

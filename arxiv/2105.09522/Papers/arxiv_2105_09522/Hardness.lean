module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Govind S. Sankar, Anand Louis, Meghana
   Nasre, Prajakta Nimbhorkar, "Matchings with Group Fairness Constraints: Online and Offline
   Algorithms", arXiv:2105.09522, https://arxiv.org/abs/2105.09522. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Complexity.Problems.IndependentSet
public import CslibFrontier.Computability.Complexity.Problems.ThreeSATThree
public import CslibFrontier.Computability.PCP.Approximation.IndependentSet
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import Papers.arxiv_2105_09522.Defs
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Complexity.Problems.ThreeSATThree.Syntax
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Count
import Mathlib.Tactic.Linarith

/-!
# Hardness of Classified Maximum Matching via Maximum Independent Set

Formalizes Proposition 1 (`\label{prop:hardness-indset1}`, `main.tex:300-309, 409-425`) of Sankar,
Louis, Nasre, and Nimbhorkar (`arXiv:2105.09522`), using `CslibFrontier`'s formal Turing-machine
polynomial-time complexity and PCP approximation infrastructure.

## Main definitions

* `EncSinglePlatformCMM`, `SinglePlatformCMMInstance`, `encSinglePlatformCMM`,
  `encSinglePlatformCMMInstance`: encodable single-platform unweighted CMM instances with an exact
  bridge `EncSinglePlatformCMM.toManyToOneCMM` to `ManyToOneCMM`.
* `SinglePlatformCMM`, `GapSinglePlatformCMM`, `BoundedClassCMM`: decision, gap, and
  bounded-class-membership CMM problems.
* `misGraphToCMM`, `misInstanceToCMM`: the polynomial-time reduction from Maximum Independent Set
  to single-platform unweighted CMM (`main.tex:409-425`).

## Main results

* `computableInPolyTime_misGraphToCMM`, `computableInPolyTime_misInstanceToCMM`: formal
  Turing-machine polynomial-time computability of the MIS-to-CMM reduction.
* `isFeasible_misGraphToCMM_iff`, `optCard_misGraphToCMM_eq_indepNum`,
  `itemClassCount_misGraphToCMM_eq_degree`: exact feasibility bijection, optimal value equality
  `OPT(H) = α(G)`, item count equality `|A| = |V|`, and class-membership / vertex-degree equality.
* `singlePlatformCMM_npHard`, `singlePlatformCMM_npComplete`: unconditional `NP`-completeness of
  single-platform unweighted CMM via `Cslib.Complexity.IndependentSet_npComplete`.
* `gapSinglePlatformCMM_npHard`, `gapSinglePlatformCMM_notMem_PromiseP`: unconditional
  constant-factor (`∀ s ∈ (0, 1)`) `PromiseProblem.NPHard` inapproximability of single-platform
  unweighted CMM via `Cslib.Complexity.GapIndependentSet_npHard`.
* `boundedClassCMM_four_npHard`: unconditional `NP`-hardness of single-platform unweighted CMM
  where each item belongs to at most `Δ = 4` classes (via `Cslib.Complexity.ThreeSATThree_npHard`).
* `prop_hardness_indset_general_transfer`, `prop_hardness_indset_bounded_degree_transfer`: exact
  polynomial-time size-, factor-, and degree-preserving approximation reductions transferring both
  general MIS inapproximability (Proposition 1(i)) and bounded-degree MIS inapproximability
  (Proposition 1(ii)) directly to single-platform unweighted CMM.
-/

public section

namespace Papers.arxiv_2105_09522

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Encodable Single-Platform Unweighted CMM -/

/-- An encodable single-platform unweighted CMM instance (`main.tex:303-308, 410-416`):
a list of item identifiers `items`, an overall platform quota `platformQuota`, and a list of
fairness classes `(members, quota)`. -/
@[ext]
structure EncSinglePlatformCMM where
  /-- Declared items `A`. -/
  items : List ℕ
  /-- Overall platform quota `q_p`. -/
  platformQuota : ℕ
  /-- List of platform classes `(C, q(C))`. -/
  classes : List (List ℕ × ℕ)
  deriving DecidableEq, Repr, Inhabited

/-- Decision/gap instance pairing an `EncSinglePlatformCMM` with a target matching size `target`. -/
@[ext]
structure SinglePlatformCMMInstance where
  /-- The underlying single-platform unweighted CMM instance. -/
  inst : EncSinglePlatformCMM
  /-- Target number of matched items. -/
  target : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Canonical binary encoding of `EncSinglePlatformCMM`. -/
enc_structure encSinglePlatformCMM : EncSinglePlatformCMM where
  items : (encList encNat),
  platformQuota : encNat,
  classes : (encList (encPair (encList encNat) encNat))

/-- Canonical binary encoding of `SinglePlatformCMMInstance`. -/
enc_structure encSinglePlatformCMMInstance : SinglePlatformCMMInstance where
  inst : encSinglePlatformCMM,
  target : encNat

namespace EncSinglePlatformCMM

/-- Feasibility of a finite item set `S : Finset ℕ` in an encodable single-platform CMM
instance (`main.tex:417`). -/
def IsFeasible (x : EncSinglePlatformCMM) (S : Finset ℕ) : Prop :=
  (∀ a ∈ S, a ∈ x.items) ∧
  S.card ≤ x.platformQuota ∧
  ∀ c ∈ x.classes, (S ∩ c.1.toFinset).card ≤ c.2

theorem isFeasible_iff {x : EncSinglePlatformCMM} {S : Finset ℕ} :
    x.IsFeasible S ↔
      (∀ a ∈ S, a ∈ x.items) ∧
      S.card ≤ x.platformQuota ∧
      ∀ c ∈ x.classes, (S ∩ c.1.toFinset).card ≤ c.2 :=
  Iff.rfl

theorem isFeasible_empty (x : EncSinglePlatformCMM) : x.IsFeasible ∅ := by
  refine ⟨fun _ h => absurd h (Finset.notMem_empty _), Nat.zero_le _, fun _ _ => by simp⟩

/-- Bridge from `EncSinglePlatformCMM` to our canonical `ManyToOneCMM` structure on the declared
items with a single platform `Unit`. -/
def toManyToOneCMM (x : EncSinglePlatformCMM) :
    ManyToOneCMM {a : ℕ // a ∈ x.items} Unit where
  edges := (x.items.toFinset.subtype (· ∈ x.items)).image (fun a => (a, ()))
  platformQuota := fun _ => x.platformQuota
  platformClasses := fun _ =>
    x.classes.map fun c =>
      ⟨(c.1.toFinset.subtype (· ∈ x.items)), c.2⟩
  platformClasses_subset := fun _ c hcm => by
    obtain ⟨cl, _, rfl⟩ := List.mem_map.mp hcm
    intro a _
    simp only [Finset.mem_image, Finset.mem_filter, Prod.exists]
    exact ⟨a, (), ⟨⟨a, Finset.mem_subtype.mpr (List.mem_toFinset.mpr a.2), rfl⟩, trivial⟩, rfl⟩

/-- Exact feasibility equivalence between `EncSinglePlatformCMM` and `ManyToOneCMM`. -/
theorem isFeasible_toManyToOneCMM_iff (x : EncSinglePlatformCMM)
    (M : Finset ({a : ℕ // a ∈ x.items} × Unit)) :
    x.toManyToOneCMM.IsFeasible M ↔
      x.IsFeasible (M.image (fun e => e.1.1)) := by
  let S : Finset ℕ := M.image (fun e => e.1.1)
  have hSsub : ∀ a ∈ S, a ∈ x.items := by
    intro a ha
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp ha
    exact e.1.2
  have hinj : ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁.1.1 = e₂.1.1 → e₁ = e₂ := by
    intro e₁ _ e₂ _ h
    exact Prod.ext (Subtype.ext h) (Subsingleton.elim _ _)
  have hScard : S.card = M.card := Finset.card_image_of_injOn hinj
  have hmi_card : (ManyToOneCMM.matchedItems M ()).card = M.card := by
    rw [ManyToOneCMM.card_matchedItems]
    congr 1
    ext e
    simp
  have hcls_card : ∀ cl : List ℕ × ℕ,
      (ManyToOneCMM.matchedItems M () ∩ cl.1.toFinset.subtype (· ∈ x.items)).card =
        (S ∩ cl.1.toFinset).card := by
    intro cl
    refine Finset.card_bij (fun a _ => a.1) ?_ ?_ ?_
    · intro a ha
      obtain ⟨haM, hac⟩ := Finset.mem_inter.mp ha
      refine Finset.mem_inter.mpr ⟨?_, (Finset.mem_subtype.mp hac)⟩
      exact Finset.mem_image.mpr ⟨(a, ()), ManyToOneCMM.mem_matchedItems.mp haM, rfl⟩
    · intro a₁ _ a₂ _ h; exact Subtype.ext h
    · intro v hv
      obtain ⟨hvS, hvc⟩ := Finset.mem_inter.mp hv
      obtain ⟨e, heM, rfl⟩ := Finset.mem_image.mp hvS
      refine ⟨e.1, Finset.mem_inter.mpr ⟨?_, Finset.mem_subtype.mpr hvc⟩, rfl⟩
      exact ManyToOneCMM.mem_matchedItems.mpr (by rcases e with ⟨a, ⟨⟩⟩; exact heM)
  rw [ManyToOneCMM.isFeasible_iff, isFeasible_iff]
  constructor
  · rintro ⟨_, _, hq, hcls⟩
    refine ⟨hSsub, by rw [hScard, ← hmi_card]; exact hq (), fun cl hcl => ?_⟩
    have hmem : (⟨cl.1.toFinset.subtype (· ∈ x.items), cl.2⟩ :
        ClassConstraint {a : ℕ // a ∈ x.items}) ∈ x.toManyToOneCMM.platformClasses () :=
      List.mem_map.mpr ⟨cl, hcl, rfl⟩
    have hle := hcls () _ hmem
    rwa [hcls_card cl] at hle
  · rintro ⟨_, hq, hcls⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro e _
      rcases e with ⟨a, ⟨⟩⟩
      exact Finset.mem_image.mpr ⟨a, Finset.mem_subtype.mpr (List.mem_toFinset.mpr a.2), rfl⟩
    · intro a
      exact (Finset.card_le_univ _).trans (by simp)
    · intro p
      cases p
      rw [hmi_card, ← hScard]
      exact hq
    · intro p c hcm
      cases p
      obtain ⟨cl, hcl, rfl⟩ := List.mem_map.mp hcm
      rw [hcls_card cl]
      exact hcls cl hcl

/-- Optimal cardinality of a feasible matching in `EncSinglePlatformCMM`. -/
noncomputable def optCard (x : EncSinglePlatformCMM) : ℕ := by
  classical
  exact (x.items.toFinset.powerset.filter (fun S => x.IsFeasible S)).sup Finset.card

theorem card_le_optCard {x : EncSinglePlatformCMM} {S : Finset ℕ} (hS : x.IsFeasible S) :
    S.card ≤ x.optCard := by
  classical
  unfold optCard
  exact Finset.le_sup (f := Finset.card)
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun a ha =>
      List.mem_toFinset.mpr (hS.1 a ha), hS⟩)

theorem exists_isFeasible_card_eq_optCard (x : EncSinglePlatformCMM) :
    ∃ S : Finset ℕ, x.IsFeasible S ∧ S.card = x.optCard := by
  classical
  let ℱ := x.items.toFinset.powerset.filter (fun S => x.IsFeasible S)
  have hne : ℱ.Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _, x.isFeasible_empty⟩⟩
  obtain ⟨S, hSℱ, hSmax⟩ := ℱ.exists_max_image Finset.card hne
  have hS : x.IsFeasible S := (Finset.mem_filter.mp hSℱ).2
  refine ⟨S, hS, le_antisymm (x.card_le_optCard hS) ?_⟩
  unfold optCard
  exact Finset.sup_le fun T hT => hSmax T hT

/-- Number of classes in `x.classes` that contain item `a` (`main.tex:306, 424`). -/
def itemClassCount (x : EncSinglePlatformCMM) (a : ℕ) : ℕ :=
  x.classes.countP (fun c => decide (a ∈ c.1))

end EncSinglePlatformCMM

/-! ### Decision, Gap, and Bounded-Class CMM Problems -/

/-- Decision problem for single-platform unweighted CMM: does `x.inst` have a feasible matching of
size at least `x.target`? -/
def SinglePlatformCMM : Set SinglePlatformCMMInstance :=
  {x | x.target ≤ x.inst.optCard}

/-- Gap maximization problem for single-platform unweighted CMM with soundness `s`. -/
noncomputable def GapSinglePlatformCMM (s : ℝ) : PromiseProblem SinglePlatformCMMInstance :=
  PromiseProblem.gapMax (fun x => (x.inst.optCard : ℝ)) (fun x => (x.target : ℝ))
    (fun x => s * (x.target : ℝ))

/-- Decision problem for single-platform unweighted CMM where every declared item belongs to at
most `Δ` classes (`main.tex:306`). -/
def BoundedClassCMM (Δ : ℕ) : Set SinglePlatformCMMInstance :=
  {x | (∀ a ∈ x.inst.items, x.inst.itemClassCount a ≤ Δ) ∧ x.target ≤ x.inst.optCard}

/-! ### Reduction from MIS to Single-Platform Unweighted CMM (`main.tex:409-425`) -/

/-- Canonical list of undirected edges `(u, v)` with `u < v` among distinct declared vertices of
`G`. Every undirected edge of `G.induced` appears exactly once. -/
def canonicalEdges (G : Cslib.Complexity.Graph) : List (ℕ × ℕ) :=
  let vs := G.distinctVertices
  (vs.flatMap fun u => vs.map fun v => (u, v)).filter
    fun e => decide (e.1 < e.2) && G.adjBool e.1 e.2

theorem mem_canonicalEdges_iff {G : Cslib.Complexity.Graph} {u v : ℕ} :
    (u, v) ∈ canonicalEdges G ↔
      u ∈ G.vertices ∧ v ∈ G.vertices ∧ u < v ∧ G.toSimpleGraph.Adj u v := by
  simp only [canonicalEdges, List.mem_filter, List.mem_flatMap, List.mem_map,
    Graph.mem_distinctVertices, Bool.and_eq_true, decide_eq_true_eq, Graph.adjBool_eq_true_iff]
  constructor
  · rintro ⟨⟨u', hu', v', hv', heq⟩, hlt, hadj⟩
    rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    exact ⟨hu', hv', hlt, hadj⟩
  · rintro ⟨hu, hv, hlt, hadj⟩
    exact ⟨⟨u, hu, v, hv, rfl⟩, hlt, hadj⟩

theorem nodup_canonicalEdges (G : Cslib.Complexity.Graph) : (canonicalEdges G).Nodup := by
  refine List.Nodup.filter _ ?_
  have hnd : G.distinctVertices.Nodup := G.nodup_distinctVertices
  rw [List.nodup_flatMap]
  refine ⟨fun u _ => hnd.map (fun _ _ h => (Prod.mk.inj h).2), ?_⟩
  refine hnd.imp_of_mem fun {u₁ u₂} _ _ hne e he₁ he₂ => ?_
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp he₁
  obtain ⟨_, _, heq⟩ := List.mem_map.mp he₂
  exact hne (Prod.mk.inj heq).1.symm

/-- The paper's reduction (`main.tex:410-416`): from an undirected graph `G = (V, E)`, construct
a single-platform unweighted CMM instance with items `A = V` (`G.distinctVertices`), platform
quota `|A|`, and one class `[u, v]` of quota `1` for every undirected edge `{u, v}` of `G`. -/
def misGraphToCMM (G : Cslib.Complexity.Graph) : EncSinglePlatformCMM where
  items := G.distinctVertices
  platformQuota := G.distinctVertices.length
  classes := (canonicalEdges G).map fun e => ([e.1, e.2], 1)

/-- Lifting `misGraphToCMM` to decision/gap instances preserving the target size `m`. -/
def misInstanceToCMM (x : IndependentSetInstance) : SinglePlatformCMMInstance where
  inst := misGraphToCMM x.graph
  target := x.m

/-- Exact item count preservation: `|A| = |V|` (`main.tex:304, 412`). -/
theorem items_length_misGraphToCMM (G : Cslib.Complexity.Graph) :
    (misGraphToCMM G).items.length = G.vertices.toFinset.card :=
  G.length_distinctVertices

/-- Membership characterization for `(misGraphToCMM G).items`. -/
theorem mem_items_misGraphToCMM_iff (G : Cslib.Complexity.Graph) {a : ℕ} :
    a ∈ (misGraphToCMM G).items ↔ a ∈ G.vertices :=
  G.mem_distinctVertices

/-- Exact feasibility bijection (`main.tex:417-421`): `S` is feasible in `misGraphToCMM G` if and
only if `S` is an independent set of declared vertices in `G`. -/
theorem isFeasible_misGraphToCMM_iff (G : Cslib.Complexity.Graph) (S : Finset ℕ) :
    (misGraphToCMM G).IsFeasible S ↔
      (∀ v ∈ S, v ∈ G.vertices) ∧ G.toSimpleGraph.IsIndepSet (S : Set ℕ) := by
  rw [EncSinglePlatformCMM.isFeasible_iff]
  constructor
  · rintro ⟨hsub, _, hcls⟩
    have hV : ∀ v ∈ S, v ∈ G.vertices := fun v hv =>
      G.mem_distinctVertices.mp (hsub v hv)
    refine ⟨hV, ?_⟩
    intro u hu v hv huv hadj
    rcases lt_or_gt_of_ne huv with hlt | hgt
    · have he : (u, v) ∈ canonicalEdges G :=
        mem_canonicalEdges_iff.mpr ⟨hV u hu, hV v hv, hlt, hadj⟩
      have hq := hcls ([u, v], 1) (List.mem_map.mpr ⟨(u, v), he, rfl⟩)
      have hpair : ({u, v} : Finset ℕ) ⊆ S ∩ ([u, v] : List ℕ).toFinset := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact Finset.mem_inter.mpr ⟨hu, by simp⟩
        · rw [Finset.mem_singleton.mp hx']
          exact Finset.mem_inter.mpr ⟨hv, by simp⟩
      have hle := (Finset.card_le_card hpair).trans hq
      rw [Finset.card_pair huv] at hle
      omega
    · have he : (v, u) ∈ canonicalEdges G :=
        mem_canonicalEdges_iff.mpr ⟨hV v hv, hV u hu, hgt, hadj.symm⟩
      have hq := hcls ([v, u], 1) (List.mem_map.mpr ⟨(v, u), he, rfl⟩)
      have hpair : ({v, u} : Finset ℕ) ⊆ S ∩ ([v, u] : List ℕ).toFinset := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact Finset.mem_inter.mpr ⟨hv, by simp⟩
        · rw [Finset.mem_singleton.mp hx']
          exact Finset.mem_inter.mpr ⟨hu, by simp⟩
      have hle := (Finset.card_le_card hpair).trans hq
      rw [Finset.card_pair huv.symm] at hle
      omega
  · rintro ⟨hV, hind⟩
    refine ⟨fun v hv => G.mem_distinctVertices.mpr (hV v hv), ?_, ?_⟩
    · rw [misGraphToCMM, G.length_distinctVertices]
      exact Finset.card_le_card fun v hv => List.mem_toFinset.mpr (hV v hv)
    · intro c hcm
      obtain ⟨⟨u, v⟩, he, rfl⟩ := List.mem_map.mp hcm
      obtain ⟨_, _, hlt, hadj⟩ := mem_canonicalEdges_iff.mp he
      by_contra hgt
      push Not at hgt
      have hgt' : 1 < (S ∩ ([u, v] : List ℕ).toFinset).card := by simpa using hgt
      have hsub : S ∩ ([u, v] : List ℕ).toFinset ⊆ {u, v} := by
        intro x hx
        have hmem := (Finset.mem_inter.mp hx).2
        simp only [List.toFinset_cons, List.toFinset_nil, Finset.mem_insert,
          Finset.notMem_empty, or_false, Finset.mem_singleton] at hmem ⊢
        exact hmem
      have hcard_le : (S ∩ ([u, v] : List ℕ).toFinset).card ≤ 2 :=
        (Finset.card_le_card hsub).trans (Finset.card_le_two)
      have hcard_eq : (S ∩ ([u, v] : List ℕ).toFinset).card = 2 := by omega
      have hpair_eq : S ∩ ([u, v] : List ℕ).toFinset = {u, v} :=
        Finset.eq_of_subset_of_card_le hsub (by rw [hcard_eq, Finset.card_pair (ne_of_lt hlt)])
      have huS : u ∈ S := (Finset.mem_inter.mp (hpair_eq.symm ▸ Finset.mem_insert_self u {v})).1
      have hvS : v ∈ S :=
        (Finset.mem_inter.mp
          (hpair_eq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v))).1
      exact hind huS hvS (ne_of_lt hlt) hadj

/-- Exact optimal value equality: `optCard (misGraphToCMM G) = G.indepNum` (`main.tex:417`). -/
theorem optCard_misGraphToCMM_eq_indepNum (G : Cslib.Complexity.Graph) :
    (misGraphToCMM G).optCard = G.indepNum := by
  refine le_antisymm ?_ ?_
  · obtain ⟨S, hSfeas, hScard⟩ := (misGraphToCMM G).exists_isFeasible_card_eq_optCard
    obtain ⟨hSV, hSind⟩ := (isFeasible_misGraphToCMM_iff G S).mp hSfeas
    rw [← hScard, Graph.le_indepNum_iff, mem_IndependentSet_iff_mk]
    exact ⟨S, hSV, hSind, rfl⟩
  · have hind := Graph.indepNum_mem_IndependentSet G
    obtain ⟨S, hSV, hSind, hScard⟩ := mem_IndependentSet_iff_mk.mp hind
    rw [← hScard]
    exact (misGraphToCMM G).card_le_optCard ((isFeasible_misGraphToCMM_iff G S).mpr ⟨hSV, hSind⟩)

/-- Exact degree-to-class-count preservation (`main.tex:424`): for every vertex `w ∈ G.vertices`,
the number of classes in `misGraphToCMM G` containing `w` equals the degree of `w` in
`G.induced`. -/
theorem itemClassCount_misGraphToCMM_eq_degree (G : Cslib.Complexity.Graph)
    {w : ℕ} (hw : w ∈ G.vertices) :
    (misGraphToCMM G).itemClassCount w = G.induced.degree ⟨w, hw⟩ := by
  rw [EncSinglePlatformCMM.itemClassCount, misGraphToCMM]
  dsimp only
  rw [List.countP_map]
  have hnd : (canonicalEdges G).Nodup := nodup_canonicalEdges G
  rw [List.countP_eq_length_filter]
  dsimp only [Function.comp_def]
  have hnd_filt : ((canonicalEdges G).filter
      (fun e => decide (w ∈ ([e.1, e.2] : List ℕ)))).Nodup := hnd.filter _
  rw [← List.toFinset_card_of_nodup hnd_filt, ← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij
    (fun e he =>
      have he' := List.mem_filter.mp (List.mem_toFinset.mp he)
      have hmem := mem_canonicalEdges_iff.mp he'.1
      if e.1 = w then ⟨e.2, hmem.2.1⟩ else ⟨e.1, hmem.1⟩)
    ?_ ?_ ?_
  · intro e he
    have he' := List.mem_filter.mp (List.mem_toFinset.mp he)
    obtain ⟨huV, hvV, hlt, hadj⟩ := mem_canonicalEdges_iff.mp he'.1
    have hwmem : w = e.1 ∨ w = e.2 := by simpa using he'.2
    rw [SimpleGraph.mem_neighborFinset, Graph.induced_adj]
    split_ifs with h1
    · subst h1; exact hadj
    · rcases hwmem with rfl | rfl
      · exact absurd rfl h1
      · exact hadj.symm
  · intro e₁ he₁ e₂ he₂ heq
    have h1 := List.mem_filter.mp (List.mem_toFinset.mp he₁)
    have h2 := List.mem_filter.mp (List.mem_toFinset.mp he₂)
    have hlt₁ := (mem_canonicalEdges_iff.mp h1.1).2.2.1
    have hlt₂ := (mem_canonicalEdges_iff.mp h2.1).2.2.1
    have hw₁ : w = e₁.1 ∨ w = e₁.2 := by simpa using h1.2
    have hw₂ : w = e₂.1 ∨ w = e₂.2 := by simpa using h2.2
    dsimp only at heq
    split_ifs at heq with ha hb hb
    · have hval : e₁.2 = e₂.2 := congrArg Subtype.val heq
      exact Prod.ext (ha.trans hb.symm) hval
    · have hval : e₁.2 = e₂.1 := congrArg Subtype.val heq
      rcases hw₂ with rfl | rfl
      · exact absurd rfl hb
      · omega
    · have hval : e₁.1 = e₂.2 := congrArg Subtype.val heq
      rcases hw₁ with rfl | rfl
      · exact absurd rfl ha
      · omega
    · have hval : e₁.1 = e₂.1 := congrArg Subtype.val heq
      rcases hw₁ with h1a | h1b
      · exact absurd h1a.symm ha
      · rcases hw₂ with h2a | h2b
        · exact absurd h2a.symm hb
        · exact Prod.ext hval (h1b.symm.trans h2b)
  · intro x hx
    have hadj : G.toSimpleGraph.Adj w x.1 := by
      simpa only [SimpleGraph.mem_neighborFinset, Graph.induced_adj] using hx
    have hne : w ≠ x.1 := hadj.ne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine ⟨(w, x.1), List.mem_toFinset.mpr (List.mem_filter.mpr
        ⟨mem_canonicalEdges_iff.mpr ⟨hw, x.2, hlt, hadj⟩, by simp⟩), ?_⟩
      simp
    · refine ⟨(x.1, w), List.mem_toFinset.mpr (List.mem_filter.mpr
        ⟨mem_canonicalEdges_iff.mpr ⟨x.2, hw, hgt, hadj.symm⟩, by simp⟩), ?_⟩
      have hne' : x.1 ≠ w := ne_of_lt hgt
      simp [hne']

/-! ### Formal Polynomial-Time Computability and `NP`-Completeness / Gap Hardness -/

/-- Auxiliary polynomial-time computability of `canonicalEdges`. -/
theorem computableInPolyTime_canonicalEdges :
    ComputableInPolyTime canonicalEdges encGraph (encList (encPair encNat encNat)) := by
  unfold canonicalEdges
  have hvs : ComputableInPolyTime Graph.distinctVertices encGraph (encList encNat) :=
    Graph.computableInPolyTime_distinctVertices
  have hpairs : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph =>
        G.distinctVertices.flatMap fun u => G.distinctVertices.map fun v => (u, v))
      encGraph (encList (encPair encNat encNat)) := by
    refine flatMapWith (encP := encList encNat) (encA := encNat)
      (encB := encPair encNat encNat)
      (f := fun p : List ℕ × ℕ => p.1.map fun v => (p.2, v)) ?_ hvs hvs
    refine mapWith (encP := encNat) (encA := encNat) (encB := encPair encNat encNat)
      (f := fun p : ℕ × ℕ => (p.1, p.2)) ?_ ?_ ?_
    · fun_prop
    · fun_prop
    · fun_prop
  refine filterWithInput hpairs ?_
  have hlt : ComputableInPolyTime (fun p : Cslib.Complexity.Graph × (ℕ × ℕ) =>
      decide (p.2.1 < p.2.2)) (encPair encGraph (encPair encNat encNat)) encBool :=
    binary_lt' (by fun_prop) (by fun_prop)
  have hadj : ComputableInPolyTime (fun p : Cslib.Complexity.Graph × (ℕ × ℕ) =>
      p.1.adjBool p.2.1 p.2.2) (encPair encGraph (encPair encNat encNat)) encBool :=
    Graph.computableInPolyTime_adjBool_comp (by fun_prop) (by fun_prop) (by fun_prop)
  fun_prop

/-- Formal Turing-machine polynomial-time computability of `misGraphToCMM` (`main.tex:409-425`). -/
@[fun_prop]
theorem computableInPolyTime_misGraphToCMM :
    ComputableInPolyTime misGraphToCMM encGraph encSinglePlatformCMM := by
  have hitems : ComputableInPolyTime (fun G : Cslib.Complexity.Graph => G.distinctVertices)
      encGraph (encList encNat) := Graph.computableInPolyTime_distinctVertices
  have hquota : ComputableInPolyTime (fun G : Cslib.Complexity.Graph => G.distinctVertices.length)
      encGraph encNat := length_list_binary' hitems
  have hcls : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph => (canonicalEdges G).map fun e => ([e.1, e.2], 1))
      encGraph (encList (encPair (encList encNat) encNat)) := by
    have hpair_to_cls : ComputableInPolyTime (fun e : ℕ × ℕ => ([e.1, e.2], (1 : ℕ)))
        (encPair encNat encNat) (encPair (encList encNat) encNat) := by
      have hlist : ComputableInPolyTime (fun e : ℕ × ℕ => [e.1, e.2])
          (encPair encNat encNat) (encList encNat) := by
        have hnil : ComputableInPolyTime (fun _ : ℕ × ℕ => ([] : List ℕ))
            (encPair encNat encNat) (encList encNat) := by fun_prop
        have h1 : ComputableInPolyTime (fun e : ℕ × ℕ => [e.2])
            (encPair encNat encNat) (encList encNat) :=
          (ComputableInPolyTime.cons encNat).comp ((by fun_prop : ComputableInPolyTime
            Prod.snd (encPair encNat encNat) encNat).prod hnil)
        exact (ComputableInPolyTime.cons encNat).comp ((by fun_prop : ComputableInPolyTime
          Prod.fst (encPair encNat encNat) encNat).prod h1)
      exact hlist.prod (by fun_prop)
    exact (mapWith (encP := encBool) (encA := encPair encNat encNat)
      (encB := encPair (encList encNat) encNat)
      (f := fun p : Bool × (ℕ × ℕ) => ([p.2.1, p.2.2], 1))
      (hpair_to_cls.comp (by fun_prop))
      (by fun_prop : ComputableInPolyTime (fun _ : Cslib.Complexity.Graph => true) encGraph encBool)
      computableInPolyTime_canonicalEdges)
  unfold misGraphToCMM
  exact encSinglePlatformCMM_mk_polyTime hitems hquota hcls

/-- Formal Turing-machine polynomial-time computability of `misInstanceToCMM`. -/
@[fun_prop]
theorem computableInPolyTime_misInstanceToCMM :
    ComputableInPolyTime misInstanceToCMM
      encIndependentSetInstance encSinglePlatformCMMInstance := by
  unfold misInstanceToCMM
  exact encSinglePlatformCMMInstance_mk_polyTime
    (computableInPolyTime_misGraphToCMM.comp (by fun_prop)) (by fun_prop)

/-- Polynomial-time many-one reduction from `IndependentSet` to `SinglePlatformCMM`. -/
theorem polyTimeReducible_IndependentSet_SinglePlatformCMM :
    PolyTimeReducible encIndependentSetInstance encSinglePlatformCMMInstance
      IndependentSet SinglePlatformCMM := by
  refine ⟨misInstanceToCMM, computableInPolyTime_misInstanceToCMM, fun x => ?_⟩
  simp only [SinglePlatformCMM, Set.mem_ofPred_eq, misInstanceToCMM,
    optCard_misGraphToCMM_eq_indepNum, Graph.le_indepNum_iff]

/-- **Unconditional `NP`-hardness of single-platform unweighted CMM**. -/
theorem singlePlatformCMM_npHard :
    NPHard encSinglePlatformCMMInstance SinglePlatformCMM :=
  IndependentSet_npHard.trans polyTimeReducible_IndependentSet_SinglePlatformCMM

/-- Subset-witness check for `SinglePlatformCMM`: verifies that a duplicate-free list `sel` of
declared items satisfies `x.target ≤ sel.length ≤ x.inst.platformQuota` and every class quota. -/
def singlePlatformCMMCheck (p : SinglePlatformCMMInstance × List ℕ) : Bool :=
  decide (p.1.target ≤ p.2.length) &&
  decide (p.2.length ≤ p.1.inst.platformQuota) &&
  p.1.inst.classes.all fun c =>
    decide ((p.2.countP fun a => decide (a ∈ c.1)) ≤ c.2)

/-- Polynomial-time computability of `singlePlatformCMMCheck`. -/
theorem computableInPolyTime_singlePlatformCMMCheck :
    ComputableInPolyTime singlePlatformCMMCheck
      (encWithEntries encSinglePlatformCMMInstance encNat) encBool := by
  unfold singlePlatformCMMCheck
  let encIn := encWithEntries encSinglePlatformCMMInstance encNat
  let encCls := encPair (encList encNat) encNat
  have hf1 : ComputableInPolyTime (fun p : SinglePlatformCMMInstance × List ℕ => p.1)
      encIn encSinglePlatformCMMInstance := fst _ _
  have hf2 : ComputableInPolyTime (fun p : SinglePlatformCMMInstance × List ℕ => p.2)
      encIn (encList encNat) := snd _ _
  have hinst : ComputableInPolyTime (fun p : SinglePlatformCMMInstance × List ℕ => p.1.inst)
      encIn encSinglePlatformCMM := encSinglePlatformCMMInstance_inst_polyTime hf1
  have htarget : ComputableInPolyTime (fun p : SinglePlatformCMMInstance × List ℕ => p.1.target)
      encIn encNat := encSinglePlatformCMMInstance_target_polyTime hf1
  have hlen : ComputableInPolyTime (fun p : SinglePlatformCMMInstance × List ℕ => p.2.length)
      encIn encNat := length_list_binary' hf2
  have hquota : ComputableInPolyTime
      (fun p : SinglePlatformCMMInstance × List ℕ => p.1.inst.platformQuota)
      encIn encNat := encSinglePlatformCMM_platformQuota_polyTime hinst
  have h1 : ComputableInPolyTime
      (fun p : SinglePlatformCMMInstance × List ℕ => decide (p.1.target ≤ p.2.length))
      encIn encBool := binary_le' htarget hlen
  have h2 : ComputableInPolyTime
      (fun p : SinglePlatformCMMInstance × List ℕ => decide (p.2.length ≤ p.1.inst.platformQuota))
      encIn encBool := binary_le' hlen hquota
  have hcls_list : ComputableInPolyTime
      (fun p : SinglePlatformCMMInstance × List ℕ => p.1.inst.classes)
      encIn (encList encCls) := encSinglePlatformCMM_classes_polyTime hinst
  have hcls_ok : ComputableInPolyTime
      (fun p : SinglePlatformCMMInstance × List ℕ =>
        p.1.inst.classes.all fun c =>
          decide ((p.2.countP fun a => decide (a ∈ c.1)) ≤ c.2))
      encIn encBool := by
    refine allWithInput hcls_list ?_
    have hfilt : ComputableInPolyTime
        (fun q : (SinglePlatformCMMInstance × List ℕ) × (List ℕ × ℕ) =>
          q.1.2.filter fun a => decide (a ∈ q.2.1))
        (encPair encIn encCls) (encList encNat) := by
      refine filterWithInput (hf2.comp (fst encIn encCls)) ?_
      have hlist_c : ComputableInPolyTime
          (fun r : ((SinglePlatformCMMInstance × List ℕ) × (List ℕ × ℕ)) × ℕ => r.1.2.1)
          (encPair (encPair encIn encCls) encNat) (encList encNat) :=
        ((fst (encList encNat) encNat).comp (snd encIn encCls)).comp (fst _ _)
      have hval_a : ComputableInPolyTime
          (fun r : ((SinglePlatformCMMInstance × List ℕ) × (List ℕ × ℕ)) × ℕ => r.2)
          (encPair (encPair encIn encCls) encNat) encNat := snd _ _
      exact decide_mem hlist_c hval_a
    have hcount : ComputableInPolyTime
        (fun q : (SinglePlatformCMMInstance × List ℕ) × (List ℕ × ℕ) =>
          q.1.2.countP fun a => decide (a ∈ q.2.1))
        (encPair encIn encCls) encNat := by
      have hlen_f := length_list_binary' hfilt
      simpa only [← List.countP_eq_length_filter] using hlen_f
    have hcq : ComputableInPolyTime
        (fun q : (SinglePlatformCMMInstance × List ℕ) × (List ℕ × ℕ) => q.2.2)
        (encPair encIn encCls) encNat :=
      (snd (encList encNat) encNat).comp (snd encIn encCls)
    exact binary_le' hcount hcq
  exact bool_and.comp ((bool_and.comp (h1.prod h2)).prod hcls_ok)

/-- `SinglePlatformCMM` belongs to `NP`. -/
theorem singlePlatformCMM_mem_NP :
    SinglePlatformCMM ∈ NP encSinglePlatformCMMInstance := by
  have hset : SinglePlatformCMM =
      {x : SinglePlatformCMMInstance |
        ∃ S : Finset ℕ, (∀ v ∈ S, v ∈ x.inst.items) ∧
          (x.target ≤ S.card ∧ S.card ≤ x.inst.platformQuota ∧
            ∀ c ∈ x.inst.classes, (S ∩ c.1.toFinset).card ≤ c.2)} := by
    ext x
    simp only [SinglePlatformCMM, Set.mem_ofPred_eq]
    constructor
    · intro hle
      obtain ⟨S, hSfeas, hScard⟩ := x.inst.exists_isFeasible_card_eq_optCard
      obtain ⟨hsub, hq, hcls⟩ := EncSinglePlatformCMM.isFeasible_iff.mp hSfeas
      exact ⟨S, hsub, hScard ▸ hle, hq, hcls⟩
    · rintro ⟨S, hsub, htarget, hq, hcls⟩
      exact htarget.trans (x.inst.card_le_optCard
        (EncSinglePlatformCMM.isFeasible_iff.mpr ⟨hsub, hq, hcls⟩))
  rw [hset]
  refine mem_NP_of_subsetWitness
    (vs := fun x : SinglePlatformCMMInstance => x.inst.items)
    (encγ := encNat) (by fun_prop) computableInPolyTime_singlePlatformCMMCheck ?_
  intro x l hnd _
  simp only [singlePlatformCMMCheck, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    and_assoc]
  rw [List.toFinset_card_of_nodup hnd]
  refine and_congr_right fun _ => and_congr_right fun _ =>
    forall₂_congr fun c _ => ?_
  have hcard : (l.countP fun a => decide (a ∈ c.1)) = (l.toFinset ∩ c.1.toFinset).card := by
    rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hnd.filter _)]
    congr 1
    ext a
    simp [Finset.mem_inter]
  rw [hcard]

/-- **Unconditional `NP`-completeness of single-platform unweighted CMM**. -/
theorem singlePlatformCMM_npComplete :
    NPComplete encSinglePlatformCMMInstance SinglePlatformCMM :=
  ⟨singlePlatformCMM_mem_NP, singlePlatformCMM_npHard⟩

/-- Polynomial-time gap reduction from `GapIndependentSet s` to `GapSinglePlatformCMM s`. -/
theorem polyTimeReducible_GapIndependentSet_GapSinglePlatformCMM (s : ℝ) :
    PromiseProblem.PolyTimeReducible encIndependentSetInstance encSinglePlatformCMMInstance
      (GapIndependentSet s) (GapSinglePlatformCMM s) := by
  refine ⟨misInstanceToCMM, computableInPolyTime_misInstanceToCMM, fun x hx => ?_, fun x hx => ?_⟩
  · simpa only [GapIndependentSet, GapSinglePlatformCMM, PromiseProblem.mem_yes_gapMax,
      misInstanceToCMM, optCard_misGraphToCMM_eq_indepNum] using hx
  · simpa only [GapIndependentSet, GapSinglePlatformCMM, PromiseProblem.mem_no_gapMax,
      misInstanceToCMM, optCard_misGraphToCMM_eq_indepNum] using hx

/-- **Unconditional constant-factor `NP`-hardness of single-platform unweighted CMM** (for every
constant `0 < s < 1`, via `CslibFrontier`'s PCP theorem `GapIndependentSet_npHard`). -/
theorem gapSinglePlatformCMM_npHard {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    PromiseProblem.NPHard encSinglePlatformCMMInstance (GapSinglePlatformCMM s) :=
  (GapIndependentSet_npHard hs0 hs1).trans
    (polyTimeReducible_GapIndependentSet_GapSinglePlatformCMM s)

/-- Unless `P = NP`, no polynomial-time algorithm distinguishes single-platform unweighted CMM
instances with `OPT ≥ k` from those with `OPT ≤ s · k` for any constant `0 < s < 1`. -/
theorem gapSinglePlatformCMM_notMem_PromiseP {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {β : Type} {enc : β ↪ List Bool} (h : P enc ≠ NP enc) :
    GapSinglePlatformCMM s ∉ PromiseP encSinglePlatformCMMInstance :=
  (gapSinglePlatformCMM_npHard hs0 hs1).notMem_PromiseP h

/-! ### Bounded-Class (`Δ = 4`) Unconditional `NP`-Hardness via `ThreeSATThree` -/

private theorem le_of_mem_zipIdx {α : Type*} {l : List α} {n : ℕ} {x : α} {i : ℕ}
    (h : (x, i) ∈ l.zipIdx n) : n ≤ i := by
  induction l generalizing n with
  | nil => simp at h
  | cons a l ih =>
    simp only [List.zipIdx_cons, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨_, rfl⟩ | h'
    · exact le_rfl
    · exact Nat.le_of_succ_le (ih h')

private theorem nodup_zipIdx {α : Type*} (l : List α) (n : ℕ) : (l.zipIdx n).Nodup := by
  induction l generalizing n with
  | nil => simp
  | cons a l ih =>
    simp only [List.zipIdx_cons, List.nodup_cons]
    exact ⟨fun h => by have := le_of_mem_zipIdx h; omega, ih (n + 1)⟩

private theorem nodup_occurrences {V : Type*} (φ : Cslib.Logic.PL.CNF V) :
    (Cslib.Logic.PL.occurrences φ).Nodup := by
  unfold Cslib.Logic.PL.occurrences
  rw [List.nodup_flatMap]
  refine ⟨fun c _ => ?_, ?_⟩
  · refine (nodup_zipIdx c.1 0).map ?_
    intro l₁ l₂ h
    simp only [Cslib.Logic.PL.Occurrence.mk.injEq] at h
    exact Prod.ext h.2.2 h.2.1
  · refine (nodup_zipIdx φ 0).imp_of_mem ?_
    intro c₁ c₂ hc₁ hc₂ hne o ho₁ ho₂
    obtain ⟨l₁, _, rfl⟩ := List.mem_map.mp ho₁
    obtain ⟨l₂, _, hEq⟩ := List.mem_map.mp ho₂
    have hidx : c₁.2 = c₂.2 := (Cslib.Logic.PL.Occurrence.mk.inj hEq).1.symm
    have h1 := List.mem_zipIdx_iff_getElem?.mp hc₁
    have h2 := List.mem_zipIdx_iff_getElem?.mp hc₂
    rw [hidx] at h1
    have hcl : c₁.1 = c₂.1 := Option.some.inj (h1.symm.trans h2)
    exact hne (Prod.ext hcl hidx)

/-- Every vertex in Karp's independent-set graph `SAT.toIndependentSet φ` for a 3-SAT-3 formula
(clause width `≤ 3`, each variable occurring `≤ 3` times) has degree at most `4`. -/
theorem degree_toIndependentSet_le_four {φ : Cslib.Logic.PL.CNF ℕ}
    (hcl : ∀ c ∈ φ, c.length ≤ 3) (hvar : ∀ v, φ.vars.count v ≤ 3)
    (w : {v // v ∈ (SAT.toIndependentSet φ).graph.vertices}) :
    (SAT.toIndependentSet φ).graph.induced.degree w ≤ 4 := by
  classical
  have hnd : (Cslib.Logic.PL.occurrences φ).Nodup := nodup_occurrences φ
  have hw_mem : w.1 ∈ (Cslib.Logic.PL.occurrences φ).map Cslib.Logic.PL.Occurrence.vertex := w.2
  obtain ⟨o, ho, how⟩ := List.mem_map.mp hw_mem
  let occFin : Finset (Cslib.Logic.PL.Occurrence ℕ) := (Cslib.Logic.PL.occurrences φ).toFinset
  let S_clause : Finset (Cslib.Logic.PL.Occurrence ℕ) :=
    occFin.filter fun o' => o'.clause = o.clause ∧ o' ≠ o
  let S_var : Finset (Cslib.Logic.PL.Occurrence ℕ) :=
    occFin.filter fun o' => o'.lit.1 = o.lit.1 ∧ o' ≠ o
  have hsub : ((SAT.toIndependentSet φ).graph.induced.neighborFinset w).image Subtype.val ⊆
      (S_clause ∪ S_var).image Cslib.Logic.PL.Occurrence.vertex := by
    intro v hv
    obtain ⟨w', hw', rfl⟩ := Finset.mem_image.mp hv
    have hadj : (SAT.toIndependentSet φ).graph.toSimpleGraph.Adj w.1 w'.1 := by
      simpa only [SimpleGraph.mem_neighborFinset, Graph.induced_adj] using hw'
    have hw'_mem :
        w'.1 ∈ (Cslib.Logic.PL.occurrences φ).map Cslib.Logic.PL.Occurrence.vertex := w'.2
    obtain ⟨o', ho', ho'v⟩ := List.mem_map.mp hw'_mem
    rw [← how, ← ho'v] at hadj
    have hconf : o.Conflict o' := (SAT.adj_toIndependentSet_iff ho ho').mp hadj
    have hne : o' ≠ o := by
      rintro rfl
      exact hconf.elim (fun h => h.2 rfl) (fun h => h.2 rfl)
    refine Finset.mem_image.mpr ⟨o', Finset.mem_union.mpr ?_, ho'v⟩
    rcases hconf with ⟨hce, _⟩ | ⟨hve, _⟩
    · exact Or.inl (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ho', hce.symm, hne⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ho', hve.symm, hne⟩)
  have hdeg_le : (SAT.toIndependentSet φ).graph.induced.degree w ≤ S_clause.card + S_var.card := by
    calc (SAT.toIndependentSet φ).graph.induced.degree w
        = ((SAT.toIndependentSet φ).graph.induced.neighborFinset w).card :=
          (SimpleGraph.card_neighborFinset_eq_degree _ _).symm
      _ = (((SAT.toIndependentSet φ).graph.induced.neighborFinset w).image Subtype.val).card :=
          (Finset.card_image_of_injective _ Subtype.val_injective).symm
      _ ≤ ((S_clause ∪ S_var).image Cslib.Logic.PL.Occurrence.vertex).card :=
          Finset.card_le_card hsub
      _ ≤ (S_clause ∪ S_var).card := Finset.card_image_le
      _ ≤ S_clause.card + S_var.card := Finset.card_union_le _ _
  have hcl_card : S_clause.card ≤ 2 := by
    let A := occFin.filter fun o' => o'.clause = o.clause
    have hoA : o ∈ A := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ho, rfl⟩
    have hSc_eq : S_clause = A.erase o := by
      ext o'
      simp only [S_clause, A, Finset.mem_filter, Finset.mem_erase]
      exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h3, h1, h2⟩, fun ⟨h3, h1, h2⟩ => ⟨h1, h2, h3⟩⟩
    have hA_card : A.card ≤ 3 := by
      have hfilt_eq : A = ((Cslib.Logic.PL.occurrences φ).filter
          fun o' => decide (o'.clause = o.clause)).toFinset := by
        ext o'
        simp [A, occFin]
      rw [hfilt_eq, List.toFinset_card_of_nodup (hnd.filter _), ← List.countP_eq_length_filter]
      have hcnt : ((Cslib.Logic.PL.occurrences φ).countP fun o' => decide (o'.clause = o.clause)) =
          ((Cslib.Logic.PL.occurrences φ).map Cslib.Logic.PL.Occurrence.clause).count o.clause := by
        rw [List.count_eq_countP, List.countP_map]
        refine List.countP_congr fun o' _ => ?_
        simp [beq_iff_eq]
      rw [hcnt, Cslib.Logic.PL.count_map_clause_occurrences]
      obtain ⟨hio, _, _⟩ := Cslib.Logic.PL.mem_occurrences.mp ho
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hio, Option.getD_some]
      exact hcl φ[o.clause] (List.getElem_mem hio)
    rw [hSc_eq, Finset.card_erase_of_mem hoA]
    omega
  have hvar_card : S_var.card ≤ 2 := by
    let B := occFin.filter fun o' => o'.lit.1 = o.lit.1
    have hoB : o ∈ B := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ho, rfl⟩
    have hSv_eq : S_var = B.erase o := by
      ext o'
      simp only [S_var, B, Finset.mem_filter, Finset.mem_erase]
      exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h3, h1, h2⟩, fun ⟨h3, h1, h2⟩ => ⟨h1, h2, h3⟩⟩
    have hB_card : B.card ≤ 3 := by
      have hfilt_eq : B = ((Cslib.Logic.PL.occurrences φ).filter
          fun o' => decide (o'.lit.1 = o.lit.1)).toFinset := by
        ext o'
        simp [B, occFin]
      rw [hfilt_eq, List.toFinset_card_of_nodup (hnd.filter _), ← List.countP_eq_length_filter]
      have hcnt : ((Cslib.Logic.PL.occurrences φ).countP fun o' => decide (o'.lit.1 = o.lit.1)) =
          ((Cslib.Logic.PL.occurrences φ).map fun o' => o'.lit.1).count o.lit.1 := by
        rw [List.count_eq_countP, List.countP_map]
        refine List.countP_congr fun o' _ => ?_
        simp [beq_iff_eq]
      rw [hcnt, Cslib.Logic.PL.map_occurrences]
      exact hvar o.lit.1
    rw [hSv_eq, Finset.card_erase_of_mem hoB]
    omega
  omega

/-- Total polynomial-time reduction from `ThreeSATThree` to `BoundedClassCMM 4`: rejects formulas
failing `ThreeSATThree.syntaxCheck` to an empty unsatisfiable CMM instance, and otherwise applies
`misInstanceToCMM ∘ SAT.toIndependentSet`. -/
def threeSATThreeToCMM (φ : Cslib.Logic.PL.CNF ℕ) : SinglePlatformCMMInstance :=
  if ThreeSATThree.syntaxCheck φ then
    misInstanceToCMM (SAT.toIndependentSet φ)
  else
    ⟨⟨[], 0, []⟩, 1⟩

/-- Polynomial-time computability of `threeSATThreeToCMM`. -/
theorem computableInPolyTime_threeSATThreeToCMM :
    ComputableInPolyTime threeSATThreeToCMM encCNF encSinglePlatformCMMInstance := by
  unfold threeSATThreeToCMM
  fun_prop

/-- **Unconditional `NP`-hardness of bounded-class (`Δ = 4`) single-platform unweighted CMM**
(Proposition 1(ii), `main.tex:306-308`): even when every item belongs to at most `4` classes,
single-platform unweighted CMM is `NP`-hard. -/
theorem boundedClassCMM_four_npHard :
    NPHard encSinglePlatformCMMInstance (BoundedClassCMM 4) := by
  refine ThreeSATThree_npHard.trans
    ⟨threeSATThreeToCMM, computableInPolyTime_threeSATThreeToCMM, fun φ => ?_⟩
  unfold threeSATThreeToCMM
  split_ifs with hsyn
  · obtain ⟨hcl, hvar⟩ := (ThreeSATThree.syntaxCheck_iff φ).mp hsyn
    simp only [ThreeSATThree, BoundedClassCMM, Set.mem_ofPred_eq, misInstanceToCMM,
      optCard_misGraphToCMM_eq_indepNum, Graph.le_indepNum_iff]
    have hdeg : ∀ a ∈ (misGraphToCMM (SAT.toIndependentSet φ).graph).items,
        (misGraphToCMM (SAT.toIndependentSet φ).graph).itemClassCount a ≤ 4 := by
      intro a ha
      have haV : a ∈ (SAT.toIndependentSet φ).graph.vertices :=
        (SAT.toIndependentSet φ).graph.mem_distinctVertices.mp ha
      rw [itemClassCount_misGraphToCMM_eq_degree _ haV]
      exact degree_toIndependentSet_le_four hcl hvar ⟨a, haV⟩
    have hsat : (SAT.toIndependentSet φ) ∈ IndependentSet ↔ φ.Satisfiable :=
      (SAT.toIndependentSet_mem_iff φ).trans (by rw [mem_SAT])
    exact ⟨fun ⟨_, _, hs⟩ => ⟨hdeg, hsat.mpr hs⟩, fun ⟨_, hi⟩ => ⟨hcl, hvar, hsat.mp hi⟩⟩
  · have hnsyn : ¬((∀ c ∈ φ, c.length ≤ 3) ∧ (∀ v, φ.vars.count v ≤ 3)) := by
      intro h
      exact hsyn ((ThreeSATThree.syntaxCheck_iff φ).mpr h)
    have hopt0 : (⟨[], 0, []⟩ : EncSinglePlatformCMM).optCard = 0 := by
      obtain ⟨S, hS, hcard⟩ :=
        (⟨[], 0, []⟩ : EncSinglePlatformCMM).exists_isFeasible_card_eq_optCard
      have hS0 : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun a ha => by
        simpa using hS.1 a ha
      rw [← hcard, hS0, Finset.card_empty]
    simp only [ThreeSATThree, BoundedClassCMM, Set.mem_ofPred_eq, hopt0]
    exact ⟨fun ⟨h1, h2, _⟩ => absurd ⟨h1, h2⟩ hnsyn, fun ⟨_, hle⟩ => by omega⟩

/-! ### Exact Polynomial-Time Approximation Transfer Theorems (Proposition 1(i)–(ii)) -/

/-- **Proposition 1(i) (`\label{prop:hardness-indset1}`, `main.tex:303-305`) — Exact size- and
factor-preserving polynomial-time approximation transfer from MIS to single-platform unweighted
CMM**: any polynomial-time `ρ(|A|)`-approximation algorithm for single-platform unweighted CMM
immediately yields a polynomial-time `ρ(|V|)`-approximation algorithm for Maximum Independent Set
on arbitrary graphs. Consequently, any polynomial-time inapproximability result for MIS (such as
Håstad / Zuckerman's `n^{ε - 1}` hardness) transfers verbatim to single-platform unweighted CMM. -/
theorem prop_hardness_indset_general_transfer
    {ρ : ℕ → ℝ} {alg : EncSinglePlatformCMM → List ℕ}
    (hpoly : ComputableInPolyTime alg encSinglePlatformCMM (encList encNat))
    (hfeas : ∀ x : EncSinglePlatformCMM, x.IsFeasible (alg x).toFinset)
    (happrox : ∀ x : EncSinglePlatformCMM,
      ρ x.items.length * (x.optCard : ℝ) ≤ ((alg x).toFinset.card : ℝ)) :
    ∃ misAlg : Cslib.Complexity.Graph → List ℕ,
      ComputableInPolyTime misAlg encGraph (encList encNat) ∧
      (∀ G : Cslib.Complexity.Graph,
        (∀ v ∈ (misAlg G).toFinset, v ∈ G.vertices) ∧
        G.toSimpleGraph.IsIndepSet ((misAlg G).toFinset : Set ℕ)) ∧
      ∀ G : Cslib.Complexity.Graph,
        ρ G.vertices.toFinset.card * (G.indepNum : ℝ) ≤
          ((misAlg G).toFinset.card : ℝ) := by
  refine ⟨fun G => alg (misGraphToCMM G), hpoly.comp computableInPolyTime_misGraphToCMM,
    fun G => (isFeasible_misGraphToCMM_iff G _).mp (hfeas (misGraphToCMM G)), fun G => ?_⟩
  have h := happrox (misGraphToCMM G)
  rwa [items_length_misGraphToCMM G, optCard_misGraphToCMM_eq_indepNum G] at h

/-- **Proposition 1(ii) (`\label{prop:hardness-indset1}`, `main.tex:306-308`) — Exact degree- and
factor-preserving polynomial-time approximation transfer from bounded-degree MIS to bounded-class
single-platform unweighted CMM**: any polynomial-time `ρ`-approximation algorithm for
single-platform unweighted CMM on instances where each item belongs to at most `Δ` classes
immediately yields a polynomial-time `ρ`-approximation algorithm for Maximum Independent Set on
graphs of maximum degree at most `Δ`. -/
theorem prop_hardness_indset_bounded_degree_transfer
    {Δ : ℕ} {ρ : ℝ} {alg : EncSinglePlatformCMM → List ℕ}
    (hpoly : ComputableInPolyTime alg encSinglePlatformCMM (encList encNat))
    (hfeas : ∀ x : EncSinglePlatformCMM,
      (∀ a ∈ x.items, x.itemClassCount a ≤ Δ) → x.IsFeasible (alg x).toFinset)
    (happrox : ∀ x : EncSinglePlatformCMM,
      (∀ a ∈ x.items, x.itemClassCount a ≤ Δ) →
      ρ * (x.optCard : ℝ) ≤ ((alg x).toFinset.card : ℝ)) :
    ∃ misAlg : Cslib.Complexity.Graph → List ℕ,
      ComputableInPolyTime misAlg encGraph (encList encNat) ∧
      (∀ G : Cslib.Complexity.Graph,
        (∀ w : {v // v ∈ G.vertices}, G.induced.degree w ≤ Δ) →
        (∀ v ∈ (misAlg G).toFinset, v ∈ G.vertices) ∧
        G.toSimpleGraph.IsIndepSet ((misAlg G).toFinset : Set ℕ)) ∧
      ∀ G : Cslib.Complexity.Graph,
        (∀ w : {v // v ∈ G.vertices}, G.induced.degree w ≤ Δ) →
        ρ * (G.indepNum : ℝ) ≤ ((misAlg G).toFinset.card : ℝ) := by
  have hcls_of_deg : ∀ G : Cslib.Complexity.Graph,
      (∀ w : {v // v ∈ G.vertices}, G.induced.degree w ≤ Δ) →
      ∀ a ∈ (misGraphToCMM G).items, (misGraphToCMM G).itemClassCount a ≤ Δ := by
    intro G hdeg a ha
    have haV : a ∈ G.vertices := G.mem_distinctVertices.mp ha
    rw [itemClassCount_misGraphToCMM_eq_degree G haV]
    exact hdeg ⟨a, haV⟩
  refine ⟨fun G => alg (misGraphToCMM G), hpoly.comp computableInPolyTime_misGraphToCMM,
    fun G hdeg => (isFeasible_misGraphToCMM_iff G _).mp
      (hfeas (misGraphToCMM G) (hcls_of_deg G hdeg)),
    fun G hdeg => ?_⟩
  have h := happrox (misGraphToCMM G) (hcls_of_deg G hdeg)
  rwa [optCard_misGraphToCMM_eq_indepNum G] at h

end Papers.arxiv_2105_09522

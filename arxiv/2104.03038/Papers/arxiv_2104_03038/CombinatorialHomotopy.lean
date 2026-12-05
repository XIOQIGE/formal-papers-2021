module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amit Kumar Paul, Debasis Sen, "Simplicial
   and combinatorial versions of higher symmetric topological complexity", arXiv:2104.03038,
   https://arxiv.org/abs/2104.03038. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.CompleteLattice.CompletePrime
public import Papers.arxiv_2104_03038.OrderedComplex

import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Alexandrov Finite Spaces, Star Fences, and Combinatorial Homotopy

This module formalizes Subsection 4.1 of Amit Kumar Paul and Debasis Sen, *Simplicial and
combinatorial versions of higher symmetric topological complexity* (`arXiv:2104.03038v1`), under
standard Lean axioms:

- **Alexandrov topology of finite posets**: the diamond-free wrapper `AlexandrovSpace`, open lower
  sets, continuity iff monotonicity, finite product homeomorphism, compact-open mapping-space
  homeomorphism, and face-poset open sets (Example 4.2, Remark 4.3).
- **Fences and combinatorial homotopy**: `FencePoset`, `StarFencePoset`,
  `CombinatoriallyHomotopic`, and `SymmetricallyCombinatoriallyHomotopic` (Definition 4.4).
- **Topological vs. combinatorial homotopy**: `homotopicFamily_iff_combinatoriallyHomotopic`,
  `symmetricallyHomotopic_iff_symmetricallyCombinatoriallyHomotopic` (Lemma 4.5), and
  `not_exists_continuous_starFence_to_wedgeIntervals` (refuting the claim of a continuous map
  $J_{n,m} \to I_n$ in the proof sketch of Lemma 4.5).
- **Poset subdivisions and contiguity**: iterated poset subdivision, Proposition 4.7
  (`symmetricallyContiguous_orderComplexMap_of_symmetricallyHomotopic`), and Lemma 4.8
  (`symmetricallyHomotopic_faceOrderHom_of_symmetricallyContiguous`).

## Source correspondence & formalization notes

- `main.tex` (`arXiv:2104.03038v1`), lines 576–692.
- Formalization note (`main.tex` line 615): for $n \ge 2$ and $m \ge 1$, no continuous map
  $h : J_{n,m} \to I_n$ can send $m_j \mapsto 1_j$ because $I_n$ is Hausdorff while comparable
  points in $J_{n,m}$ cannot be separated by open sets
  (`not_exists_continuous_starFence_to_wedgeIntervals`). We give a direct Lebesgue-number proof
  of Lemma 4.5 via the path space $Q^P$.
-/

public section

open Set Finset Topology Filter
open TauCeti TauCeti.SetLike
open TauCeti.AbstractSimplicialComplex
  (orderComplex mem_orderComplex_iff orderComplexMap orderComplexMap_apply)
open TauCeti.PreAbstractSimplicialComplex.SimplicialMap
  (faceOrderHom coe_faceOrderHom_apply)

namespace Papers.arxiv_2104_03038

/-! ### 1. Alexandrov Finite Spaces and Mapping Spaces -/

section AlexandrovSpaces

/-- Diamond-free wrapper equipping a preordered type `P` with the Alexandrov lower-set topology,
matching finite $T_0$ spaces in Section 4.1. -/
@[ext]
structure AlexandrovSpace (P : Type*) where
  /-- Construct an element of `AlexandrovSpace P` from a point of `P`. -/
  ofPoset ::
  /-- Underlying point of the poset `P`. -/
  toPoset : P

namespace AlexandrovSpace

@[simp] theorem ofPoset_toPoset {P : Type*} (x : AlexandrovSpace P) :
    ofPoset x.toPoset = x := rfl

@[simp] theorem toPoset_ofPoset {P : Type*} (p : P) : (ofPoset p).toPoset = p := rfl

/-- Canonical equivalence between `AlexandrovSpace P` and `P`. -/
def equiv (P : Type*) : AlexandrovSpace P ≃ P where
  toFun := toPoset
  invFun := ofPoset
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem equiv_apply {P : Type*} (x : AlexandrovSpace P) :
    equiv P x = x.toPoset := by dsimp [equiv]

@[simp] theorem equiv_symm_apply {P : Type*} (p : P) :
    (equiv P).symm p = ofPoset p := by dsimp [equiv]

instance instFiniteAlexandrovSpace {P : Type*} [Finite P] : Finite (AlexandrovSpace P) :=
  Finite.of_equiv P (equiv P).symm

instance instNonemptyAlexandrovSpace {P : Type*} [Nonempty P] : Nonempty (AlexandrovSpace P) :=
  ⟨ofPoset (Classical.arbitrary P)⟩

instance instDecidableEqAlexandrovSpace {P : Type*} [DecidableEq P] :
    DecidableEq (AlexandrovSpace P) :=
  fun x y ↦ decidable_of_iff (x.toPoset = y.toPoset)
    ⟨fun h ↦ AlexandrovSpace.ext h, fun h ↦ congrArg toPoset h⟩

instance instPreorderAlexandrovSpace {P : Type*} [Preorder P] :
    Preorder (AlexandrovSpace P) :=
  Preorder.lift toPoset

@[simp, grind =] theorem le_iff {P : Type*} [Preorder P] {x y : AlexandrovSpace P} :
    x ≤ y ↔ x.toPoset ≤ y.toPoset := Iff.rfl

@[simp, grind =] theorem lt_iff {P : Type*} [Preorder P] {x y : AlexandrovSpace P} :
    x < y ↔ x.toPoset < y.toPoset := Iff.rfl

instance instPartialOrderAlexandrovSpace {P : Type*} [PartialOrder P] :
    PartialOrder (AlexandrovSpace P) where
  __ := instPreorderAlexandrovSpace
  le_antisymm _ _ h₁ h₂ := AlexandrovSpace.ext (le_antisymm h₁ h₂)

/-- Order isomorphism between `AlexandrovSpace P` and `P`. -/
def orderIso (P : Type*) [Preorder P] : AlexandrovSpace P ≃o P where
  toEquiv := equiv P
  map_rel_iff' := Iff.rfl

@[simp] theorem orderIso_apply {P : Type*} [Preorder P] (x : AlexandrovSpace P) :
    orderIso P x = x.toPoset := equiv_apply x

@[simp] theorem orderIso_symm_apply {P : Type*} [Preorder P] (p : P) :
    (orderIso P).symm p = ofPoset p := equiv_symm_apply p

instance instTopologicalSpaceAlexandrovSpace {P : Type*} [Preorder P] :
    TopologicalSpace (AlexandrovSpace P) where
  IsOpen U := IsLowerSet (toPoset '' U)
  isOpen_univ := by
    rw [Set.image_univ_of_surjective fun p ↦ ⟨ofPoset p, rfl⟩]; exact isLowerSet_univ
  isOpen_inter U V hU hV := by
    rw [Set.image_inter fun _ _ h ↦ AlexandrovSpace.ext h]; exact hU.inter hV
  isOpen_sUnion S hS := by
    rw [Set.image_sUnion]; exact isLowerSet_sUnion fun _ ⟨U, hU, h⟩ ↦ h ▸ hS U hU

theorem instTopologicalSpace_eq_induced {P : Type*} [PartialOrder P] :
    (instTopologicalSpaceAlexandrovSpace (P := P)) =
      (LowerSet.alexandrovTopology P).induced toPoset := by
  let _ : TopologicalSpace P := LowerSet.alexandrovTopology P
  ext U; rw [isOpen_induced_iff]
  change IsLowerSet (toPoset '' U) ↔ ∃ s, IsLowerSet s ∧ toPoset ⁻¹' s = U
  refine ⟨fun h ↦ ⟨toPoset '' U, h, Set.preimage_image_eq U fun _ _ h ↦ AlexandrovSpace.ext h⟩,
    ?_⟩
  rintro ⟨s, hs, rfl⟩; rwa [Set.image_preimage_eq s fun p ↦ ⟨ofPoset p, rfl⟩]

instance instAlexandrovDiscreteAlexandrovSpace {P : Type*} [Preorder P] :
    AlexandrovDiscrete (AlexandrovSpace P) where
  isOpen_sInter S hS := by
    change IsLowerSet (toPoset '' ⋂₀ S)
    rintro p q hpq ⟨x, hx, hxp⟩; refine ⟨ofPoset q, fun U hU ↦ ?_, rfl⟩
    obtain ⟨z, hz, hzq⟩ := (hS U hU) (show q ≤ p from hpq) ⟨x, hx U hU, hxp⟩
    exact AlexandrovSpace.ext hzq ▸ hz

end AlexandrovSpace

open AlexandrovSpace

theorem isOpen_alexandrovSpace_iff {P : Type*} [Preorder P] {U : Set (AlexandrovSpace P)} :
    IsOpen U ↔ IsLowerSet (toPoset '' U) := Iff.rfl

theorem isOpen_alexandrovSpace_iff_forall {P : Type*} [Preorder P] {U : Set (AlexandrovSpace P)} :
    IsOpen U ↔ ∀ x y : AlexandrovSpace P, x ∈ U → y ≤ x → y ∈ U := by
  rw [isOpen_alexandrovSpace_iff]
  refine ⟨fun h x y hx hyx ↦ ?_, fun h a b hba ⟨x, hx, hxa⟩ ↦ ?_⟩
  · obtain ⟨z, hz, hzy⟩ := h (show y.toPoset ≤ x.toPoset from hyx) ⟨x, hx, rfl⟩
    exact AlexandrovSpace.ext hzy ▸ hz
  · obtain rfl : x = ofPoset a := AlexandrovSpace.ext hxa
    exact ⟨ofPoset b, h (ofPoset a) (ofPoset b) hx hba, rfl⟩

theorem isOpen_Iic_alexandrovSpace {P : Type*} [Preorder P] (x : AlexandrovSpace P) :
    IsOpen (Set.Iic x) :=
  isOpen_alexandrovSpace_iff_forall.mpr fun _ _ hzy hyz ↦ hyz.trans hzy

instance instT0SpaceAlexandrovSpace {P : Type*} [PartialOrder P] :
    T0Space (AlexandrovSpace P) := by
  rw [t0Space_iff_inseparable]; intro x y hxy
  exact le_antisymm ((hxy.mem_open_iff (isOpen_Iic_alexandrovSpace y)).mpr le_rfl)
    ((hxy.mem_open_iff (isOpen_Iic_alexandrovSpace x)).mp le_rfl)

theorem specializes_of_le_alexandrovSpace {P : Type*} [Preorder P]
    {x y : AlexandrovSpace P} (h : x ≤ y) : x ⤳ y := by
  rw [Specializes, le_nhds_iff]; intro U hyU hU
  exact hU.mem_nhds ((isOpen_alexandrovSpace_iff_forall.mp hU) y x hyU h)

theorem continuous_iff_monotone_alexandrov {P Q : Type*} [Preorder P] [Preorder Q]
    {f : AlexandrovSpace P → AlexandrovSpace Q} :
    Continuous f ↔ Monotone (fun p ↦ (f (ofPoset p)).toPoset) := by
  refine ⟨fun hf p₁ p₂ hp ↦ ?_, fun hf ↦ ?_⟩
  · have hopen : IsOpen (f ⁻¹' Set.Iic (f (ofPoset p₂))) :=
      (isOpen_Iic_alexandrovSpace _).preimage hf
    exact (isOpen_alexandrovSpace_iff_forall.mp hopen) (ofPoset p₂) (ofPoset p₁) le_rfl hp
  · rw [continuous_def]; intro U hU
    rw [isOpen_alexandrovSpace_iff_forall] at hU ⊢
    exact fun x y hx hyx ↦ hU (f x) (f y) hx (hf hyx)

/-- Convert a continuous map between Alexandrov spaces into a monotone map. -/
def continuousMapToOrderHom {P Q : Type*} [Preorder P] [Preorder Q]
    (f : C(AlexandrovSpace P, AlexandrovSpace Q)) : P →o Q where
  toFun p := (f (ofPoset p)).toPoset
  monotone' := continuous_iff_monotone_alexandrov.mp f.continuous

@[simp] theorem continuousMapToOrderHom_apply {P Q : Type*} [Preorder P] [Preorder Q]
    (f : C(AlexandrovSpace P, AlexandrovSpace Q)) (p : P) :
    continuousMapToOrderHom f p = (f (ofPoset p)).toPoset := by dsimp [continuousMapToOrderHom]

/-- Convert a monotone map into a continuous map between Alexandrov spaces. -/
def orderHomToContinuousMap {P Q : Type*} [Preorder P] [Preorder Q] (f : P →o Q) :
    C(AlexandrovSpace P, AlexandrovSpace Q) where
  toFun x := ofPoset (f x.toPoset)
  continuous_toFun := continuous_iff_monotone_alexandrov.mpr f.monotone

@[simp] theorem orderHomToContinuousMap_apply {P Q : Type*} [Preorder P] [Preorder Q]
    (f : P →o Q) (x : AlexandrovSpace P) :
    orderHomToContinuousMap f x = ofPoset (f x.toPoset) := by dsimp [orderHomToContinuousMap]

/-- Equivalence between continuous maps of Alexandrov spaces and order homomorphisms. -/
def continuousMapEquivOrderHom (P Q : Type*) [Preorder P] [Preorder Q] :
    C(AlexandrovSpace P, AlexandrovSpace Q) ≃ (P →o Q) where
  toFun := continuousMapToOrderHom
  invFun := orderHomToContinuousMap
  left_inv _ := ContinuousMap.ext fun _ ↦ rfl
  right_inv _ := OrderHom.ext _ _ rfl

@[simp] theorem continuousMapEquivOrderHom_apply {P Q : Type*} [Preorder P] [Preorder Q]
    (f : C(AlexandrovSpace P, AlexandrovSpace Q)) :
    continuousMapEquivOrderHom P Q f = continuousMapToOrderHom f := by
  dsimp [continuousMapEquivOrderHom]

@[simp] theorem continuousMapEquivOrderHom_symm_apply {P Q : Type*} [Preorder P] [Preorder Q]
    (f : P →o Q) :
    (continuousMapEquivOrderHom P Q).symm f = orderHomToContinuousMap f := by
  dsimp [continuousMapEquivOrderHom]

/-- Binary product homeomorphism
`AlexandrovSpace P × AlexandrovSpace Q ≃ₜ AlexandrovSpace (P × Q)`. -/
def prodAlexandrovHomeomorph (P Q : Type*) [Preorder P] [Preorder Q] :
    AlexandrovSpace P × AlexandrovSpace Q ≃ₜ AlexandrovSpace (P × Q) where
  toFun xy := ofPoset (xy.1.toPoset, xy.2.toPoset)
  invFun z := (ofPoset z.toPoset.1, ofPoset z.toPoset.2)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    rw [continuous_def]; intro U hU; rw [isOpen_iff_mem_nhds]; intro ⟨x, y⟩ hxy
    exact Filter.mem_of_superset
      (((isOpen_Iic_alexandrovSpace x).prod (isOpen_Iic_alexandrovSpace y)).mem_nhds
        ⟨le_rfl, le_rfl⟩)
      fun ⟨x', y'⟩ ⟨hx', hy'⟩ ↦ (isOpen_alexandrovSpace_iff_forall.mp hU) _ _ hxy ⟨hx', hy'⟩
  continuous_invFun :=
    (continuous_iff_monotone_alexandrov.mpr fun _ _ (h : (_ : P × Q) ≤ _) ↦ h.1).prodMk
      (continuous_iff_monotone_alexandrov.mpr fun _ _ (h : (_ : P × Q) ≤ _) ↦ h.2)

@[simp] theorem prodAlexandrovHomeomorph_apply {P Q : Type*} [Preorder P] [Preorder Q]
    (x : AlexandrovSpace P) (y : AlexandrovSpace Q) :
    prodAlexandrovHomeomorph P Q (x, y) = ofPoset (x.toPoset, y.toPoset) := by
  dsimp [prodAlexandrovHomeomorph]

@[simp] theorem prodAlexandrovHomeomorph_symm_apply {P Q : Type*} [Preorder P] [Preorder Q]
    (z : AlexandrovSpace (P × Q)) :
    (prodAlexandrovHomeomorph P Q).symm z = (ofPoset z.toPoset.1, ofPoset z.toPoset.2) := by
  dsimp [prodAlexandrovHomeomorph]

/-- Finite product homeomorphism `(ι → AlexandrovSpace P) ≃ₜ AlexandrovSpace (ι → P)`. -/
def piAlexandrovHomeomorph (ι P : Type*) [Finite ι] [Preorder P] :
    (ι → AlexandrovSpace P) ≃ₜ AlexandrovSpace (ι → P) where
  toFun f := ofPoset fun i ↦ (f i).toPoset
  invFun z i := ofPoset (z.toPoset i)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    rw [continuous_def]; intro U hU; rw [isOpen_iff_mem_nhds]; intro x hx
    let B : Set (ι → AlexandrovSpace P) :=
      ⋂ i : ι, (fun f : ι → AlexandrovSpace P ↦ f i) ⁻¹' Set.Iic (x i)
    have hB_open : IsOpen B := isOpen_iInter_of_finite fun i ↦
      (isOpen_Iic_alexandrovSpace (x i)).preimage (continuous_apply i)
    exact Filter.mem_of_superset (hB_open.mem_nhds (mem_iInter.mpr fun _ ↦ le_rfl))
      fun y hy ↦ (isOpen_alexandrovSpace_iff_forall.mp hU) _ _ hx (fun i ↦ mem_iInter.mp hy i)
  continuous_invFun := continuous_pi fun i ↦
    continuous_iff_monotone_alexandrov.mpr fun _ _ h ↦ h i

@[simp] theorem piAlexandrovHomeomorph_apply {ι P : Type*} [Finite ι] [Preorder P]
    (f : ι → AlexandrovSpace P) :
    piAlexandrovHomeomorph ι P f = ofPoset (fun i ↦ (f i).toPoset) := by
  dsimp [piAlexandrovHomeomorph]

@[simp] theorem piAlexandrovHomeomorph_symm_apply {ι P : Type*} [Finite ι] [Preorder P]
    (z : AlexandrovSpace (ι → P)) (i : ι) :
    (piAlexandrovHomeomorph ι P).symm z i = ofPoset (z.toPoset i) := by
  dsimp [piAlexandrovHomeomorph]

/-- Compact-open topology on `C(AlexandrovSpace P, AlexandrovSpace Q)` coincides with the
Alexandrov topology of the pointwise order on `P →o Q` whenever `P` is finite. -/
def continuousMapHomeomorphOrderHom (P Q : Type*) [Finite P] [Preorder P] [Preorder Q] :
    C(AlexandrovSpace P, AlexandrovSpace Q) ≃ₜ AlexandrovSpace (P →o Q) where
  toEquiv := (continuousMapEquivOrderHom P Q).trans (equiv (P →o Q)).symm
  continuous_toFun := by
    rw [continuous_def]; intro U hU; rw [isOpen_iff_mem_nhds]; intro g hg
    let B : Set C(AlexandrovSpace P, AlexandrovSpace Q) :=
      ⋂ p : P, {f | MapsTo f {ofPoset p} (Set.Iic (g (ofPoset p)))}
    have hB_open : IsOpen B := isOpen_iInter_of_finite fun p ↦
      ContinuousMap.isOpen_setOfPred_mapsTo isCompact_singleton (isOpen_Iic_alexandrovSpace _)
    have hBg : g ∈ B := mem_iInter.mpr fun p _ hq ↦ by rw [mem_singleton_iff.mp hq]; exact le_rfl
    exact Filter.mem_of_superset (hB_open.mem_nhds hBg) fun f hf ↦
      (isOpen_alexandrovSpace_iff_forall.mp hU) _ _ hg fun p ↦
        (mem_iInter.mp hf p) (mem_singleton (ofPoset p))
  continuous_invFun := by
    rw [ContinuousMap.continuous_compactOpen]; intro K _ V hV
    rw [isOpen_alexandrovSpace_iff_forall] at hV ⊢
    exact fun α β hα hβα x hxK ↦ hV _ _ (hα hxK) (hβα x.toPoset)

@[simp] theorem continuousMapHomeomorphOrderHom_apply {P Q : Type*} [Finite P] [Preorder P]
    [Preorder Q] (f : C(AlexandrovSpace P, AlexandrovSpace Q)) :
    continuousMapHomeomorphOrderHom P Q f = ofPoset (continuousMapToOrderHom f) := by
  simp [continuousMapHomeomorphOrderHom]

@[simp] theorem continuousMapHomeomorphOrderHom_symm_apply {P Q : Type*} [Finite P] [Preorder P]
    [Preorder Q] (α : AlexandrovSpace (P →o Q)) :
    (continuousMapHomeomorphOrderHom P Q).symm α = orderHomToContinuousMap α.toPoset := by
  simp [continuousMapHomeomorphOrderHom]

/-! #### Example 4.2 and Remark 4.3: Face Poset Open Sets -/

/-- Example 4.2: in the Alexandrov topology on the
face poset $\mathcal{X}(K)$, the face poset `Set.Iic σ` of every simplex $\sigma \in K$ is open.
-/
theorem isOpen_facePoset_simplex {V : Type*} (K : AbstractSimplicialComplex V)
    (σ : AlexandrovSpace (SetLike.Face K.toPreAbstractSimplicialComplex)) :
    IsOpen (Set.Iic σ) :=
  isOpen_Iic_alexandrovSpace σ

/-- Remark 4.3: for any subcomplex $L \le K$, the
face poset $\mathcal{X}(L)$ is open in `AlexandrovSpace (SetLike.Face K)`. -/
theorem isOpen_facePoset_subcomplex {V : Type*} (K : AbstractSimplicialComplex V)
    (L : PreAbstractSimplicialComplex V) :
    IsOpen {σ : AlexandrovSpace (SetLike.Face K.toPreAbstractSimplicialComplex) |
      σ.toPoset.1 ∈ L} :=
  isOpen_alexandrovSpace_iff_forall.mpr fun _ τ hσ hτσ ↦
    (L.isRelLowerSet_faces hσ).2 hτσ (K.isRelLowerSet_faces τ.toPoset.2).1

end AlexandrovSpaces

/-! ### 2. Finite Fences, Star Fences, and Combinatorial Homotopies -/

section Fences

/-- The **finite fence** $J_m$ of length $m$ on $\{0, 1, \dots, m\}$ with zigzag order
$0 \le 1 \ge 2 \le 3 \ge \cdots$. -/
@[ext]
structure FencePoset (m : ℕ) where
  /-- Construct a vertex of $J_m$ from its coordinate in `Fin (m + 1)`. -/
  mk ::
  /-- Index in $\{0, \dots, m\}$. -/
  val : Fin (m + 1)

namespace FencePoset

instance instDecidableEqFencePoset (m : ℕ) : DecidableEq (FencePoset m) :=
  fun a b ↦ decidable_of_iff (a.val = b.val)
    ⟨fun h ↦ FencePoset.ext h, fun h ↦ congrArg val h⟩

instance instFintypeFencePoset (m : ℕ) : Fintype (FencePoset m) :=
  Fintype.ofEquiv (Fin (m + 1)) ⟨mk, val, fun _ ↦ rfl, fun _ ↦ rfl⟩

instance instNonemptyFencePoset (m : ℕ) : Nonempty (FencePoset m) := ⟨mk 0⟩

/-- Zigzag partial order relation on `FencePoset m`. -/
@[expose] def fenceLe {m : ℕ} (a b : FencePoset m) : Prop :=
  a = b ∨ (Even a.val.1 ∧ (b.val.1 = a.val.1 + 1 ∨ a.val.1 = b.val.1 + 1))

instance instPartialOrderFencePoset (m : ℕ) : PartialOrder (FencePoset m) where
  le := fenceLe
  le_refl _ := Or.inl rfl
  le_trans _ _ _ hab hbc := by
    rcases hab with rfl | ⟨⟨r, hr⟩, h1⟩; · exact hbc
    rcases hbc with rfl | ⟨⟨s, hs⟩, h2⟩; · exact Or.inr ⟨⟨r, hr⟩, h1⟩
    omega
  le_antisymm _ _ hab hba := by
    rcases hab with rfl | ⟨⟨r, hr⟩, _⟩; · rfl
    rcases hba with rfl | ⟨⟨s, hs⟩, _⟩; · rfl
    omega

theorem le_iff {m : ℕ} {a b : FencePoset m} :
    a ≤ b ↔ a = b ∨ (Even a.val.1 ∧ (b.val.1 = a.val.1 + 1 ∨ a.val.1 = b.val.1 + 1)) := by
  dsimp [LE.le, fenceLe]; rfl

/-- Path-reversal order automorphism of $J_m$ when $m$ is even. -/
def revOrderIso {m : ℕ} (hm : Even m) : FencePoset m ≃o FencePoset m where
  toFun a := mk a.val.rev
  invFun a := mk a.val.rev
  left_inv _ := FencePoset.ext (Fin.rev_rev _)
  right_inv _ := FencePoset.ext (Fin.rev_rev _)
  map_rel_iff' {a b} := by
    change mk a.val.rev ≤ mk b.val.rev ↔ a ≤ b
    obtain ⟨k, rfl⟩ := hm
    have ha : a.val.1 ≤ k + k := Nat.le_of_lt_succ a.val.isLt
    have hb : b.val.1 ≤ k + k := Nat.le_of_lt_succ b.val.isLt
    simp only [le_iff, FencePoset.ext_iff, Fin.ext_iff, Fin.val_rev, Nat.succ_sub_succ_eq_sub]
    constructor <;> rintro (h | ⟨⟨r, hr⟩, h⟩)
    · exact Or.inl (by omega)
    · exact Or.inr ⟨⟨k - r, by omega⟩, by omega⟩
    · exact Or.inl (by omega)
    · exact Or.inr ⟨⟨k - r, by omega⟩, by omega⟩

@[simp] theorem revOrderIso_apply {m : ℕ} (hm : Even m) (a : FencePoset m) :
    revOrderIso hm a = mk a.val.rev := by dsimp [revOrderIso]

end FencePoset

/-- The **star fence** $J_{n,m}$ obtained by gluing $n$ copies of $J_m$ at $0$: `none` represents
$0$ and `some (k, j)` represents $(k + 1)_j$. -/
@[ext]
structure StarFencePoset (n m : ℕ) where
  /-- Construct an element of `StarFencePoset n m` from `Option (Fin m × Fin n)`. -/
  ofOption ::
  /-- Underlying `Option (Fin m × Fin n)` value (`none` for $0$, `some (k, j)` for $(k+1)_j$). -/
  toOption : Option (Fin m × Fin n)

namespace StarFencePoset

instance instDecidableEqStarFencePoset (n m : ℕ) : DecidableEq (StarFencePoset n m) :=
  fun a b ↦ decidable_of_iff (a.toOption = b.toOption)
    ⟨fun h ↦ StarFencePoset.ext h, fun h ↦ congrArg toOption h⟩

instance instFintypeStarFencePoset (n m : ℕ) : Fintype (StarFencePoset n m) :=
  Fintype.ofEquiv (Option (Fin m × Fin n)) ⟨ofOption, toOption, fun _ ↦ rfl, fun _ ↦ rfl⟩

instance instNonemptyStarFencePoset (n m : ℕ) : Nonempty (StarFencePoset n m) := ⟨ofOption none⟩

/-- Star-fence partial order relation on `StarFencePoset n m`. -/
@[expose] def starLe {n m : ℕ} (a b : StarFencePoset n m) : Prop :=
  match a.toOption, b.toOption with
  | none, none => True
  | none, some (k, _) => k.1 = 0
  | some _, none => False
  | some (k₁, j₁), some (k₂, j₂) =>
    j₁ = j₂ ∧ (FencePoset.mk k₁.succ : FencePoset m) ≤ FencePoset.mk k₂.succ

instance instPartialOrderStarFencePoset (n m : ℕ) : PartialOrder (StarFencePoset n m) where
  le := starLe
  le_refl a := by rcases a with ⟨_ | ⟨k, j⟩⟩ <;> simp [starLe]
  le_trans a b c hab hbc := by
    rcases a with ⟨_ | ⟨k₁, j₁⟩⟩ <;> rcases b with ⟨_ | ⟨k₂, j₂⟩⟩ <;>
      rcases c with ⟨_ | ⟨k₃, j₃⟩⟩
    · trivial
    · exact hbc
    · exact False.elim hbc
    · rcases hbc with ⟨_, hle⟩
      rcases (FencePoset.le_iff.mp hle) with heq | ⟨⟨r, hr⟩, _⟩
      · have hk : k₂.succ.1 = k₃.succ.1 := congrArg (fun x : FencePoset m ↦ x.val.1) heq
        simp only [Fin.val_succ] at hk; change k₃.1 = 0; change k₂.1 = 0 at hab; omega
      · change k₂.1 = 0 at hab; simp only [Fin.val_succ] at hr; omega
    · exact False.elim hab
    · exact False.elim hab
    · exact False.elim hbc
    · exact ⟨hab.1.trans hbc.1, hab.2.trans hbc.2⟩
  le_antisymm a b hab hba := by
    rcases a with ⟨_ | ⟨k₁, j₁⟩⟩ <;> rcases b with ⟨_ | ⟨k₂, j₂⟩⟩
    · rfl
    · cases hba
    · cases hab
    · rcases hab with ⟨rfl, h1⟩; rcases hba with ⟨_, h2⟩
      have hsucc : k₁.succ = k₂.succ := congrArg FencePoset.val (le_antisymm h1 h2)
      have hk : k₁ = k₂ := Fin.ext (by simpa using congrArg Fin.val hsucc)
      subst hk; rfl

theorem le_none_iff {n m : ℕ} {a : StarFencePoset n m} :
    a ≤ ofOption none ↔ a = ofOption none := by
  rcases a with ⟨_ | ⟨k, j⟩⟩
  · exact ⟨fun _ ↦ rfl, fun _ ↦ le_rfl⟩
  · exact ⟨fun h ↦ False.elim h, fun h ↦ by cases h⟩

theorem none_le_some_iff {n m : ℕ} (k : Fin m) (j : Fin n) :
    ofOption none ≤ ofOption (some (k, j)) ↔ k.1 = 0 := by dsimp [LE.le, starLe]; rfl

@[simp] theorem some_le_some_iff {n m : ℕ} (k₁ k₂ : Fin m) (j₁ j₂ : Fin n) :
    ofOption (some (k₁, j₁)) ≤ ofOption (some (k₂, j₂)) ↔
      j₁ = j₂ ∧ (FencePoset.mk k₁.succ : FencePoset m) ≤ FencePoset.mk k₂.succ := by
  dsimp [LE.le, starLe]; rfl

end StarFencePoset

/-- The $j$-th endpoint $m_j \in J_{n,m}$ (`none` when $m = 0$, `some (Fin.last m', j)` when
$m = m' + 1$). -/
def starFenceEndpoint (n m : ℕ) (j : Fin n) : StarFencePoset n m :=
  match m with
  | 0 => StarFencePoset.ofOption none
  | m' + 1 => StarFencePoset.ofOption (some (Fin.last m', j))

@[simp] theorem starFenceEndpoint_zero (n : ℕ) (j : Fin n) :
    starFenceEndpoint n 0 j = StarFencePoset.ofOption none := by dsimp [starFenceEndpoint]

@[simp] theorem starFenceEndpoint_succ (n m' : ℕ) (j : Fin n) :
    starFenceEndpoint n (m' + 1) j = StarFencePoset.ofOption (some (Fin.last m', j)) := by
  dsimp [starFenceEndpoint]

theorem starFenceEndpoint_of_pos {n m : ℕ} (hm : 0 < m) (j : Fin n) :
    starFenceEndpoint n m j =
      StarFencePoset.ofOption (some (⟨m - 1, Nat.sub_lt hm zero_lt_one⟩, j)) := by
  cases m with | zero => exact absurd hm (lt_irrefl 0) | succ m' => simp [Fin.last]

/-- Permutation action of `Equiv.Perm (Fin n)` on `StarFencePoset n m` sending
$t_j \mapsto t_{g(j)}$ and fixing $0$. -/
def starFencePermAct {n m : ℕ} (g : Equiv.Perm (Fin n)) :
    StarFencePoset n m →o StarFencePoset n m where
  toFun w := StarFencePoset.ofOption (w.toOption.map fun p ↦ (p.1, g p.2))
  monotone' a b hab := by
    rcases a with ⟨_ | ⟨k₁, j₁⟩⟩ <;> rcases b with ⟨_ | ⟨k₂, j₂⟩⟩
    · exact le_rfl
    · exact hab
    · exact False.elim hab
    · rcases hab with ⟨rfl, hle⟩; exact ⟨rfl, hle⟩

@[simp] theorem starFencePermAct_none {n m : ℕ} (g : Equiv.Perm (Fin n)) :
    starFencePermAct g (StarFencePoset.ofOption none : StarFencePoset n m) =
      StarFencePoset.ofOption none := by dsimp [starFencePermAct]; rfl

@[simp] theorem starFencePermAct_some {n m : ℕ} (g : Equiv.Perm (Fin n)) (k : Fin m) (j : Fin n) :
    starFencePermAct g (StarFencePoset.ofOption (some (k, j))) =
      StarFencePoset.ofOption (some (k, g j)) := by dsimp [starFencePermAct]; rfl

@[simp] theorem starFencePermAct_one {n m : ℕ} (w : StarFencePoset n m) :
    starFencePermAct 1 w = w := by rcases w with ⟨_ | ⟨k, j⟩⟩ <;> simp

theorem starFencePermAct_mul {n m : ℕ} (g₁ g₂ : Equiv.Perm (Fin n)) (w : StarFencePoset n m) :
    starFencePermAct (g₁ * g₂) w = starFencePermAct g₁ (starFencePermAct g₂ w) := by
  rcases w with ⟨_ | ⟨k, j⟩⟩ <;> simp

@[simp] theorem starFencePermAct_endpoint {n m : ℕ} (g : Equiv.Perm (Fin n)) (j : Fin n) :
    starFencePermAct g (starFenceEndpoint n m j) = starFenceEndpoint n m (g j) := by
  cases m <;> simp

/-- Order-preserving maps $f_1, \dots, f_n : P \to Q$ are **combinatorially homotopic** (Def. 4.4)
if there exist $m \ge 0$ and an order-preserving map $H : P \times J_{n,m} \to Q$ such that
$H(x, m_j) = f_j(x)$ for all $x \in P$ and $j \in \mathrm{Fin}\, n$. -/
def CombinatoriallyHomotopic {P Q : Type*} [Preorder P] [Preorder Q] {n : ℕ}
    (f : Fin n → (P →o Q)) : Prop :=
  ∃ (m : ℕ) (H : P × StarFencePoset n m →o Q),
    ∀ (x : P) (j : Fin n), H (x, starFenceEndpoint n m j) = f j x

theorem combinatoriallyHomotopic_def {P Q : Type*} [Preorder P] [Preorder Q] {n : ℕ}
    (f : Fin n → (P →o Q)) :
    CombinatoriallyHomotopic f ↔
      ∃ (m : ℕ) (H : P × StarFencePoset n m →o Q),
        ∀ (x : P) (j : Fin n), H (x, starFenceEndpoint n m j) = f j x := Iff.rfl

/-- Order-preserving maps $f_1, \dots, f_n : P \to Q$ on a poset $P$ with $\Sigma_n$-action `act`
are **symmetrically combinatorially homotopic** (Def. 4.4) if $f_{g(j)}(g \cdot x) = f_j(x)$ and
there exists a combinatorial homotopy $H : P \times J_{n,m} \to Q$ satisfying
$H(g \cdot x, g \cdot w) = H(x, w)$ for all $g \in \Sigma_n$, $x \in P$, and $w \in J_{n,m}$. -/
def SymmetricallyCombinatoriallyHomotopic {P Q : Type*} [Preorder P] [Preorder Q] {n : ℕ}
    (act : Equiv.Perm (Fin n) → P → P) (f : Fin n → (P →o Q)) : Prop :=
  (∀ (g : Equiv.Perm (Fin n)) (j : Fin n) (x : P), f (g j) (act g x) = f j x) ∧
  ∃ (m : ℕ) (H : P × StarFencePoset n m →o Q),
    (∀ (x : P) (j : Fin n), H (x, starFenceEndpoint n m j) = f j x) ∧
    ∀ (g : Equiv.Perm (Fin n)) (x : P) (w : StarFencePoset n m),
      H (act g x, starFencePermAct g w) = H (x, w)

theorem symmetricallyCombinatoriallyHomotopic_def {P Q : Type*} [Preorder P] [Preorder Q] {n : ℕ}
    (act : Equiv.Perm (Fin n) → P → P) (f : Fin n → (P →o Q)) :
    SymmetricallyCombinatoriallyHomotopic act f ↔
      (∀ (g : Equiv.Perm (Fin n)) (j : Fin n) (x : P), f (g j) (act g x) = f j x) ∧
      ∃ (m : ℕ) (H : P × StarFencePoset n m →o Q),
        (∀ (x : P) (j : Fin n), H (x, starFenceEndpoint n m j) = f j x) ∧
        ∀ (g : Equiv.Perm (Fin n)) (x : P) (w : StarFencePoset n m),
          H (act g x, starFencePermAct g w) = H (x, w) := Iff.rfl

end Fences

/-! ### 3. Continuous vs. Combinatorial Homotopy (Lemma 4.5) and Erratum 4 -/

section HomotopyEquivalence

open AlexandrovSpace

private theorem continuousAt_alexandrovSpace_of_Iic_nhds {Z P : Type*} [TopologicalSpace Z]
    [Preorder P] {f : Z → AlexandrovSpace P} {z : Z} (hmem : f ⁻¹' Set.Iic (f z) ∈ 𝓝 z) :
    ContinuousAt f z := by
  rw [ContinuousAt, tendsto_nhds]; intro U hU hzU
  exact Filter.mem_of_superset hmem fun _ hz' ↦
    (isOpen_alexandrovSpace_iff_forall.mp hU) (f z) (f _) hzU hz'

private theorem eq_of_le_of_continuous_t2 {P Y : Type*} [Preorder P] [TopologicalSpace Y]
    [T2Space Y] (h : C(AlexandrovSpace P, Y)) {a b : P} (hab : a ≤ b) :
    h (ofPoset a) = h (ofPoset b) :=
  ((specializes_of_le_alexandrovSpace (show ofPoset a ≤ ofPoset b from hab)).map h.continuous).eq

private theorem starFence_eq_none_of_continuous_t2 {n m : ℕ} {Y : Type*} [TopologicalSpace Y]
    [T2Space Y] (h : C(AlexandrovSpace (StarFencePoset n m), Y)) (w : StarFencePoset n m) :
    h (ofPoset w) = h (ofPoset (StarFencePoset.ofOption none)) := by
  rcases w with ⟨_ | ⟨k, j⟩⟩
  · rfl
  · suffices ∀ (r : ℕ) (k : Fin m), k.1 = r →
        h (ofPoset (StarFencePoset.ofOption (some (k, j)))) =
          h (ofPoset (StarFencePoset.ofOption none)) from this k.1 k rfl
    intro r; induction r with
    | zero => exact fun k hk ↦ (eq_of_le_of_continuous_t2 h
        ((StarFencePoset.none_le_some_iff k j).mpr hk)).symm
    | succ r ih =>
      intro k hk; let k' : Fin m := ⟨r, by omega⟩
      have hstep : h (ofPoset (StarFencePoset.ofOption (some (k, j)))) =
          h (ofPoset (StarFencePoset.ofOption (some (k', j)))) := by
        rcases Nat.even_or_odd (r + 1) with he | ho
        · refine (eq_of_le_of_continuous_t2 h ((StarFencePoset.some_le_some_iff k' k j j).mpr
            ⟨rfl, FencePoset.le_iff.mpr (Or.inr ⟨by simpa [k'] using he,
              Or.inl (by simp [k', hk])⟩)⟩)).symm
        · obtain ⟨q, hq⟩ := ho
          have he2 : Even (r + 2) := ⟨q + 1, by omega⟩
          exact eq_of_le_of_continuous_t2 h ((StarFencePoset.some_le_some_iff k k' j j).mpr
            ⟨rfl, FencePoset.le_iff.mpr
              (Or.inr ⟨by simpa [hk] using he2, Or.inr (by simp [k', hk])⟩)⟩)
      exact hstep.trans (ih k' rfl)

/-- **Formalization Note 4** (`main.tex` line 615): for $n \ge 2$ and $m \ge 1$, there does not
exist any
continuous map $h : J_{n,m} \to I_n$ mapping each endpoint $m_j$ to $1_j$, since $I_n$ is
Hausdorff while every comparable pair in $J_{n,m}$ must collapse under any continuous map into a
Hausdorff space. -/
theorem not_exists_continuous_starFence_to_wedgeIntervals (n m : ℕ) (hn : 2 ≤ n) (hm : 1 ≤ m) :
    ¬ ∃ h : C(AlexandrovSpace (StarFencePoset n m), WedgeIntervals n),
      ∀ j : Fin n, h (ofPoset (starFenceEndpoint n m j)) = wedgeMk n 1 j := by
  rintro ⟨h, hh⟩
  let j₀ : Fin n := ⟨0, by omega⟩; let j₁ : Fin n := ⟨1, by omega⟩
  have h0 := hh j₀; have h1 := hh j₁
  rw [starFenceEndpoint_of_pos hm] at h0 h1
  have heq : wedgeMk n 1 j₀ = wedgeMk n 1 j₁ := h0.symm.trans
    ((starFence_eq_none_of_continuous_t2 h _).trans
      ((starFence_eq_none_of_continuous_t2 h _).symm.trans h1))
  rcases wedgeMk_eq_iff.mp heq with ⟨_, hj⟩ | ⟨h01, _⟩
  · exact absurd (congrArg Fin.val hj) (by simp [j₀, j₁])
  · exact one_ne_zero h01

private noncomputable def fenceStepVal (m : ℕ) (t : unitInterval) : ℕ :=
  let k := Nat.floor (((m : ℝ) * (t : ℝ) + 1) / 2)
  if (m : ℝ) * (t : ℝ) = 2 * (k : ℝ) - 1 then 2 * k - 1 else 2 * k

private theorem fenceStepVal_le {m : ℕ} (t : unitInterval) : fenceStepVal m t ≤ m := by
  dsimp only [fenceStepVal]
  set s : ℝ := (m : ℝ) * (t : ℝ); set k : ℕ := Nat.floor ((s + 1) / 2)
  have hs0 : 0 ≤ s := mul_nonneg (Nat.cast_nonneg m) t.2.1
  have hsm : s ≤ m := mul_le_of_le_one_right (Nat.cast_nonneg m) t.2.2
  have hlt : (s + 1) / 2 < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  split_ifs with heq
  · have : (2 * k : ℕ) ≤ m + 1 := by exact_mod_cast (by linarith : (2 * (k : ℝ)) ≤ m + 1)
    have hk_ne : k ≠ 0 := fun h0 ↦ by simp [h0] at heq; linarith
    omega
  · have hk_lt : 2 * (k : ℝ) - 1 < s :=
      lt_of_le_of_ne (by linarith [Nat.floor_le (a := (s + 1) / 2) (by linarith)]) (Ne.symm heq)
    exact Nat.lt_succ_iff.mp (by exact_mod_cast (by linarith : (2 * (k : ℝ)) < m + 1) :
      2 * k < m + 1)

private theorem fenceStepVal_zero {m : ℕ} : fenceStepVal m 0 = 0 := by
  dsimp only [fenceStepVal]
  have hf : Nat.floor (((m : ℝ) * ((0 : unitInterval) : ℝ) + 1) / 2) = 0 := by
    rw [show ((0 : unitInterval) : ℝ) = 0 from rfl, mul_zero, zero_add]
    exact Nat.floor_eq_zero.mpr (by norm_num)
  rw [hf]; simp

private theorem fenceStepVal_one {m : ℕ} : fenceStepVal m 1 = m := by
  dsimp only [fenceStepVal]
  rw [show ((1 : unitInterval) : ℝ) = 1 from rfl, mul_one]
  rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · have hf : Nat.floor ((((r + r : ℕ) : ℝ) + 1) / 2) = r :=
      (Nat.floor_eq_iff (by positivity)).mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
    rw [hf, ite_eq_right_iff.mpr (fun h ↦ by exfalso; push_cast at h; linarith)]; omega
  · have hf : Nat.floor ((((2 * r + 1 : ℕ) : ℝ) + 1) / 2) = r + 1 :=
      (Nat.floor_eq_iff (by positivity)).mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
    rw [hf, ite_eq_left_iff.mpr (fun h ↦ by exfalso; apply h; push_cast; ring)]; omega

private theorem fenceStepVal_eq_two_mul {m : ℕ} {t : unitInterval} {r : ℕ}
    (h1 : (2 * (r : ℝ) - 1) < (m : ℝ) * (t : ℝ))
    (h2 : (m : ℝ) * (t : ℝ) < 2 * (r : ℝ) + 1) : fenceStepVal m t = 2 * r := by
  dsimp only [fenceStepVal]
  have hs0 : 0 ≤ (m : ℝ) * (t : ℝ) := mul_nonneg (Nat.cast_nonneg m) t.2.1
  have hf : Nat.floor (((m : ℝ) * (t : ℝ) + 1) / 2) = r :=
    (Nat.floor_eq_iff (by linarith)).mpr ⟨by linarith, by linarith⟩
  rw [hf, ite_eq_right_iff.mpr fun h ↦ absurd h (ne_of_gt h1)]

private noncomputable def fenceStep (m : ℕ) :
    C(unitInterval, AlexandrovSpace (FencePoset m)) where
  toFun t := ofPoset ⟨fenceStepVal m t, Nat.lt_succ_of_le (fenceStepVal_le t)⟩
  continuous_toFun := by
    rw [continuous_iff_continuousAt]; intro t
    refine continuousAt_alexandrovSpace_of_Iic_nhds ?_
    set s : ℝ := (m : ℝ) * (t : ℝ); set k : ℕ := Nat.floor ((s + 1) / 2)
    have hs0 : 0 ≤ s := mul_nonneg (Nat.cast_nonneg m) t.2.1
    have hk_le : (k : ℝ) ≤ (s + 1) / 2 := Nat.floor_le (by linarith)
    have hlt : (s + 1) / 2 < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    by_cases heq : s = 2 * (k : ℝ) - 1
    · have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at heq; linarith
      have ht_val : fenceStepVal m t = 2 * k - 1 := by
        dsimp only [fenceStepVal]; exact ite_eq_left_iff.mpr fun h ↦ absurd heq h
      let U : Set unitInterval :=
        {t' : unitInterval | |(m : ℝ) * (t' : ℝ) - (2 * (k : ℝ) - 1)| < 1}
      have hU_open : IsOpen U := isOpen_lt
        ((continuous_const.mul continuous_subtype_val).sub continuous_const).abs
        continuous_const
      have htU : t ∈ U := by
        change |s - (2 * (k : ℝ) - 1)| < 1; rw [heq, sub_self, abs_zero]; norm_num
      refine Filter.mem_of_superset (hU_open.mem_nhds htU) fun t' ht' ↦ ?_
      have hbd : |((m : ℝ) * (t' : ℝ)) - (2 * (k : ℝ) - 1)| < 1 := ht'
      rw [abs_lt] at hbd
      set s' : ℝ := (m : ℝ) * (t' : ℝ)
      rcases lt_trichotomy s' (2 * (k : ℝ) - 1) with hlt' | heq' | hgt'
      · have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk_pos, Nat.cast_one]
        have hv' : fenceStepVal m t' = 2 * (k - 1) :=
          fenceStepVal_eq_two_mul (by rw [hk1]; linarith) (by rw [hk1]; linarith)
        exact FencePoset.le_iff.mpr (Or.inr ⟨⟨k - 1, by change fenceStepVal m t' = _; omega⟩,
          Or.inl (by change fenceStepVal m t = fenceStepVal m t' + 1; omega)⟩)
      · have hv' : fenceStepVal m t' = 2 * k - 1 := by
          have hf' : Nat.floor ((s' + 1) / 2) = k :=
            (Nat.floor_eq_iff (by linarith [mul_nonneg (Nat.cast_nonneg m) t'.2.1])).mpr
              ⟨by linarith, by linarith⟩
          dsimp only [fenceStepVal]; rw [hf', ite_eq_left_iff.mpr fun h ↦ absurd heq' h]
        exact FencePoset.le_iff.mpr (Or.inl (FencePoset.ext (Fin.ext (by
          change fenceStepVal m t' = fenceStepVal m t; omega))))
      · have hv' : fenceStepVal m t' = 2 * k :=
          fenceStepVal_eq_two_mul hgt' (by linarith)
        exact FencePoset.le_iff.mpr (Or.inr ⟨⟨k, by change fenceStepVal m t' = _; omega⟩,
          Or.inr (by change fenceStepVal m t' = fenceStepVal m t + 1; omega)⟩)
    · have hgt : 2 * (k : ℝ) - 1 < s := lt_of_le_of_ne (by linarith) (Ne.symm heq)
      have hlt2 : s < 2 * (k : ℝ) + 1 := by linarith
      have ht_val : fenceStepVal m t = 2 * k := fenceStepVal_eq_two_mul hgt hlt2
      let U : Set unitInterval := {t' : unitInterval |
        2 * (k : ℝ) - 1 < (m : ℝ) * (t' : ℝ) ∧ (m : ℝ) * (t' : ℝ) < 2 * (k : ℝ) + 1}
      have hU_open : IsOpen U :=
        (isOpen_lt continuous_const (continuous_const.mul continuous_subtype_val)).inter
          (isOpen_lt (continuous_const.mul continuous_subtype_val) continuous_const)
      refine Filter.mem_of_superset (hU_open.mem_nhds ⟨hgt, hlt2⟩) fun t' ⟨h1, h2⟩ ↦ ?_
      have hv' : fenceStepVal m t' = 2 * k := fenceStepVal_eq_two_mul h1 h2
      exact FencePoset.le_iff.mpr (Or.inl (FencePoset.ext (Fin.ext (by
        change fenceStepVal m t' = fenceStepVal m t; omega))))

private theorem fenceStep_apply (m : ℕ) (t : unitInterval) :
    (fenceStep m t).toPoset = ⟨fenceStepVal m t, Nat.lt_succ_of_le (fenceStepVal_le t)⟩ := by
  dsimp [fenceStep]

private def starFenceBranchHom (n m' : ℕ) (j : Fin n) :
    FencePoset (m' + 1) →o StarFencePoset n (m' + 1) where
  toFun a := if h : a.val.1 = 0 then StarFencePoset.ofOption none
    else StarFencePoset.ofOption (some (⟨a.val.1 - 1, by omega⟩, j))
  monotone' a b hab := by
    by_cases ha : a.val.1 = 0 <;> by_cases hb : b.val.1 = 0
    · simp [ha, hb]
    · simp only [ha, ↓reduceDIte, hb]
      rcases FencePoset.le_iff.mp hab with rfl | ⟨_, h1 | h1⟩
      · exact absurd ha hb
      · exact (StarFencePoset.none_le_some_iff _ j).mpr (by dsimp; omega)
      · omega
    · simp only [ha, ↓reduceDIte, hb]
      rcases FencePoset.le_iff.mp hab with rfl | ⟨⟨r, hr⟩, h1 | h1⟩
      · exact absurd hb ha
      · omega
      · exfalso; omega
    · simp only [ha, ↓reduceDIte, hb, StarFencePoset.some_le_some_iff, true_and]
      have ha' : (⟨a.val.1 - 1, by omega⟩ : Fin (m' + 1)).succ = a.val := Fin.ext (by simp; omega)
      have hb' : (⟨b.val.1 - 1, by omega⟩ : Fin (m' + 1)).succ = b.val := Fin.ext (by simp; omega)
      change FencePoset.mk (⟨a.val.1 - 1, _⟩ : Fin (m' + 1)).succ ≤
        FencePoset.mk (⟨b.val.1 - 1, _⟩ : Fin (m' + 1)).succ
      rwa [ha', hb']

private theorem starFenceBranchHom_apply_zero (n m' : ℕ) (j : Fin n) (a : FencePoset (m' + 1))
    (ha : a.val.1 = 0) : starFenceBranchHom n m' j a = StarFencePoset.ofOption none := by
  change (if h : a.val.1 = 0 then _ else _) = _; split_ifs; rfl

private theorem starFenceBranchHom_apply_ne_zero (n m' : ℕ) (j : Fin n) (a : FencePoset (m' + 1))
    (ha : a.val.1 ≠ 0) :
    starFenceBranchHom n m' j a =
      StarFencePoset.ofOption (some (⟨a.val.1 - 1, by omega⟩, j)) := by
  change (if h : a.val.1 = 0 then _ else _) = _
  split_ifs with h <;> [exact absurd h ha; rfl]

private noncomputable def wedgeToStarFence (n m : ℕ) :
    C(WedgeIntervals n, AlexandrovSpace (StarFencePoset n m)) :=
  match m with
  | 0 => ContinuousMap.const _ (ofPoset (StarFencePoset.ofOption none))
  | m' + 1 =>
    let piece : Fin n → C(unitInterval, AlexandrovSpace (StarFencePoset n (m' + 1))) :=
      fun j ↦ (orderHomToContinuousMap (starFenceBranchHom n m' j)).comp (fenceStep (m' + 1))
    wedgeLift piece fun j₁ j₂ ↦ by
      apply AlexandrovSpace.ext; dsimp [piece]
      simp only [orderHomToContinuousMap_apply, toPoset_ofPoset, fenceStep_apply]
      have hz : (⟨fenceStepVal (m' + 1) 0, Nat.lt_succ_of_le (fenceStepVal_le 0)⟩ :
          FencePoset (m' + 1)).val.1 = 0 := fenceStepVal_zero
      rw [starFenceBranchHom_apply_zero _ _ _ _ hz, starFenceBranchHom_apply_zero _ _ _ _ hz]

private theorem wedgeToStarFence_one (n m : ℕ) (j : Fin n) :
    wedgeToStarFence n m (wedgeMk n 1 j) = ofPoset (starFenceEndpoint n m j) := by
  cases m with
  | zero => rfl
  | succ m' =>
    apply AlexandrovSpace.ext; dsimp [wedgeToStarFence]; rw [wedgeLift_apply]
    simp only [ContinuousMap.comp_apply, orderHomToContinuousMap_apply, toPoset_ofPoset,
      fenceStep_apply, starFenceEndpoint_succ]
    have hne : (⟨fenceStepVal (m' + 1) 1, Nat.lt_succ_of_le (fenceStepVal_le 1)⟩ :
        FencePoset (m' + 1)).val.1 ≠ 0 := by simp [fenceStepVal_one]
    rw [starFenceBranchHom_apply_ne_zero _ _ _ _ hne]; simp [fenceStepVal_one, Fin.last]

private theorem wedgeToStarFence_smul (n m : ℕ) (g : Equiv.Perm (Fin n)) (w : WedgeIntervals n) :
    wedgeToStarFence n m (g • w) =
      ofPoset (starFencePermAct g (wedgeToStarFence n m w).toPoset) := by
  refine Quotient.inductionOn w fun ⟨t, j⟩ ↦ ?_
  change wedgeToStarFence n m (wedgeMk n t (g j)) =
    ofPoset (starFencePermAct g (wedgeToStarFence n m (wedgeMk n t j)).toPoset)
  cases m with
  | zero =>
    apply AlexandrovSpace.ext
    change StarFencePoset.ofOption none = starFencePermAct g (StarFencePoset.ofOption none); simp
  | succ m' =>
    apply AlexandrovSpace.ext; dsimp [wedgeToStarFence]; rw [wedgeLift_apply, wedgeLift_apply]
    simp only [ContinuousMap.comp_apply, orderHomToContinuousMap_apply, toPoset_ofPoset,
      fenceStep_apply]
    set a : FencePoset (m' + 1) :=
      ⟨fenceStepVal (m' + 1) t, Nat.lt_succ_of_le (fenceStepVal_le t)⟩
    by_cases ha : a.val.1 = 0
    · rw [starFenceBranchHom_apply_zero _ _ _ _ ha, starFenceBranchHom_apply_zero _ _ _ _ ha,
        starFencePermAct_none]
    · rw [starFenceBranchHom_apply_ne_zero _ _ _ _ ha,
        starFenceBranchHom_apply_ne_zero _ _ _ _ ha, starFencePermAct_some]

private noncomputable def wedgeHomotopyOfStarFence {P Q : Type*} [Preorder P] [Preorder Q]
    {n m : ℕ} (H : P × StarFencePoset n m →o Q) :
    C(AlexandrovSpace P × WedgeIntervals n, AlexandrovSpace Q) :=
  ((orderHomToContinuousMap H).comp
    ⟨prodAlexandrovHomeomorph P (StarFencePoset n m),
      (prodAlexandrovHomeomorph P (StarFencePoset n m)).continuous⟩).comp
    ((ContinuousMap.id _).prodMap (wedgeToStarFence n m))

private theorem wedgeHomotopyOfStarFence_apply {P Q : Type*} [Preorder P] [Preorder Q]
    {n m : ℕ} (H : P × StarFencePoset n m →o Q) (x : AlexandrovSpace P) (w : WedgeIntervals n) :
    (wedgeHomotopyOfStarFence H (x, w)).toPoset =
      H (x.toPoset, (wedgeToStarFence n m w).toPoset) :=
  rfl

private theorem exists_fence_of_continuous_unitInterval {ι R : Type*} [Finite ι] [Preorder R]
    (γ : ι → C(unitInterval, AlexandrovSpace R)) :
    ∃ (N : ℕ) (φ : ι → FencePoset (2 * (N + 1)) →o R),
      (∀ i, φ i ⟨0⟩ = (γ i 0).toPoset) ∧
      (∀ i, φ i ⟨Fin.last (2 * (N + 1))⟩ = (γ i 1).toPoset) ∧
      (∀ i k, ∃ s : unitInterval, φ i k = (γ i s).toPoset) := by
  let U : unitInterval → Set unitInterval := fun t ↦ ⋂ i : ι, (γ i) ⁻¹' Set.Iic (γ i t)
  have hU_cov : (⋃ t : unitInterval, U t) = Set.univ :=
    Set.eq_univ_of_forall fun t ↦ mem_iUnion.mpr ⟨t, mem_iInter.mpr fun _ ↦ le_rfl⟩
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric isCompact_univ
    (fun t ↦ isOpen_iInter_of_finite fun i ↦
      (isOpen_Iic_alexandrovSpace (γ i t)).preimage (γ i).continuous)
    (fun t _ ↦ hU_cov ▸ mem_univ t)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  let M : ℕ := N + 1
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (Nat.succ_pos N)
  let pt : ℕ → unitInterval := fun r ↦
    ⟨min 1 ((r : ℝ) / M),
      ⟨le_min zero_le_one (div_nonneg (Nat.cast_nonneg r) hM_pos.le), min_le_left _ _⟩⟩
  have hpt_le : ∀ r ≤ M, (pt r : ℝ) = (r : ℝ) / M := fun r hr ↦
    min_eq_right ((div_le_one hM_pos).mpr (by exact_mod_cast hr))
  choose mid hmid_sub using fun r : Fin M ↦ hleb (pt r.1) (mem_univ _)
  have hmid_l : ∀ (r : Fin M) (i : ι), (γ i (pt r.1)).toPoset ≤ (γ i (mid r)).toPoset :=
    fun r i ↦ mem_iInter.mp (hmid_sub r (Metric.mem_ball_self hδ)) i
  have hmid_r : ∀ (r : Fin M) (i : ι), (γ i (pt (r.1 + 1))).toPoset ≤ (γ i (mid r)).toPoset :=
    fun r i ↦ by
      have hdist : dist (pt (r.1 + 1)) (pt r.1) < δ := by
        rw [Subtype.dist_eq, Real.dist_eq, hpt_le (r.1 + 1) r.isLt, hpt_le r.1 r.isLt.le]
        push_cast
        rw [show ((r.1 : ℝ) + 1) / M - (r.1 : ℝ) / M = 1 / M by ring,
          abs_of_pos (one_div_pos.mpr hM_pos)]
        simpa [M] using hN
      exact mem_iInter.mp (hmid_sub r hdist) i
  let midAt : ℕ → unitInterval := fun r ↦ if hr : r < M then mid ⟨r, hr⟩ else 0
  let valFun (k : FencePoset (2 * M)) : unitInterval :=
    if Even k.val.1 then pt (k.val.1 / 2) else midAt (k.val.1 / 2)
  refine ⟨N, fun i ↦ ⟨fun k ↦ (γ i (valFun k)).toPoset, fun a b hab ↦ ?_⟩, ?_, ?_,
    fun i k ↦ ⟨valFun k, rfl⟩⟩
  · rcases FencePoset.le_iff.mp hab with rfl | ⟨⟨r, hr⟩, hstep⟩; · exact le_rfl
    have ha_even : Even a.val.1 := ⟨r, hr⟩
    have hb_odd : ¬ Even b.val.1 := by rintro ⟨s, hs⟩; omega
    have ha_val : valFun a = pt (a.val.1 / 2) := by
      dsimp only [valFun]; exact ite_eq_left_iff.mpr fun h ↦ absurd ha_even h
    have hb_lt : b.val.1 / 2 < M := by
      have hblt := b.val.isLt
      have hbne : b.val.1 ≠ 2 * M := fun heq ↦ hb_odd ⟨M, by omega⟩
      omega
    have hb_val : valFun b = mid ⟨b.val.1 / 2, hb_lt⟩ := by
      dsimp only [valFun, midAt]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hb_odd]
      split_ifs with h <;> [rfl; exact absurd hb_lt h]
    dsimp only; rw [ha_val, hb_val]
    rcases hstep with h1 | h1
    · have hr_lt : r < M := by have := b.val.isLt; omega
      simp_rw [show a.val.1 / 2 = r by omega, show b.val.1 / 2 = r by omega]
      exact hmid_l ⟨r, hr_lt⟩ i
    · have hr_lt : r - 1 < M := by have := a.val.isLt; omega
      simp_rw [show a.val.1 / 2 = (r - 1) + 1 by omega, show b.val.1 / 2 = r - 1 by omega]
      exact hmid_r ⟨r - 1, hr_lt⟩ i
  · intro i
    have hval0 : valFun ⟨0⟩ = pt 0 := by
      dsimp only [valFun]; simp [show Even (0 : ℕ) from ⟨0, rfl⟩]
    change (γ i (valFun ⟨0⟩)).toPoset = (γ i 0).toPoset
    rw [hval0, show pt 0 = 0 from Subtype.ext (by simp [pt])]
  · intro i
    have hl : Even (Fin.last (2 * M)).1 := ⟨M, by simp [two_mul]⟩
    have hvalM : valFun ⟨Fin.last (2 * M)⟩ = pt M := by
      dsimp only [valFun]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hl h]; simp
    change (γ i (valFun ⟨Fin.last (2 * M)⟩)).toPoset = (γ i 1).toPoset
    rw [hvalM, show pt M = 1 from Subtype.ext (by simp [pt, hM_pos.ne'])]

/-- **Non-symmetric Lemma 4.5**: for posets $P, Q$ with $P$ finite and $n > 0$, maps
$f_1, \dots, f_n : P \to Q$ are continuously homotopic in the Alexandrov topology if and only if
they are combinatorially homotopic. -/
theorem homotopicFamily_iff_combinatoriallyHomotopic {P Q : Type*} [PartialOrder P]
    [PartialOrder Q] [Finite P] {n : ℕ} [NeZero n] (f : Fin n → (P →o Q)) :
    HomotopicFamily (fun j ↦ orderHomToContinuousMap (f j)) ↔ CombinatoriallyHomotopic f := by
  constructor
  · intro hf
    obtain ⟨H, hH1⟩ := (homotopicFamily_iff_exists_wedgeHomotopy _).mp hf
    let ePQ := continuousMapHomeomorphOrderHom P Q
    let Hcurry := ContinuousMap.curry (H.comp ContinuousMap.prodSwap)
    let γ : Fin n → C(unitInterval, AlexandrovSpace (P →o Q)) := fun j ↦
      ⟨fun t ↦ ePQ (Hcurry (wedgeMk n t j)),
        ePQ.continuous.comp (Hcurry.continuous.comp (continuous_wedgeMk n j))⟩
    obtain ⟨N, φ, hφ0, hφ1, _⟩ := exists_fence_of_continuous_unitInterval γ
    have hφ0_eq : ∀ j : Fin n, φ j ⟨0⟩ = φ 0 ⟨0⟩ := fun j ↦ by
      rw [hφ0 j, hφ0 0]; ext p
      change (H (ofPoset p, wedgeMk n 0 j)).toPoset = (H (ofPoset p, wedgeMk n 0 0)).toPoset
      rw [wedgeMk_zero n j 0]
    let H'fun : P × StarFencePoset n (2 * (N + 1)) → Q := fun p ↦ match p.2.toOption with
      | none => φ 0 ⟨0⟩ p.1 | some (k, j) => φ j ⟨k.succ⟩ p.1
    have hH'_mono : Monotone H'fun := by
      rintro ⟨x₁, w₁⟩ ⟨x₂, w₂⟩ ⟨hx, hw⟩
      rcases w₁ with ⟨_ | ⟨k₁, j₁⟩⟩ <;> rcases w₂ with ⟨_ | ⟨k₂, j₂⟩⟩
      · exact (φ 0 ⟨0⟩).monotone hx
      · have hk₂ : k₂.1 = 0 := (StarFencePoset.none_le_some_iff k₂ j₂).mp hw
        have hle01 : (FencePoset.mk ⟨0, Nat.succ_pos _⟩ : FencePoset (2 * (N + 1))) ≤
            FencePoset.mk k₂.succ :=
          FencePoset.le_iff.mpr (Or.inr ⟨⟨0, rfl⟩, Or.inl (by simp [hk₂])⟩)
        calc φ 0 ⟨0⟩ x₁ = φ j₂ ⟨0⟩ x₁ := congrFun (congrArg DFunLike.coe (hφ0_eq j₂).symm) x₁
          _ ≤ φ j₂ ⟨k₂.succ⟩ x₁ := (φ j₂).monotone hle01 x₁
          _ ≤ φ j₂ ⟨k₂.succ⟩ x₂ := (φ j₂ ⟨k₂.succ⟩).monotone hx
      · exact False.elim hw
      · rcases StarFencePoset.some_le_some_iff k₁ k₂ j₁ j₂ |>.mp hw with ⟨rfl, hle⟩
        exact ((φ j₁).monotone hle x₁).trans ((φ j₁ ⟨k₂.succ⟩).monotone hx)
    refine ⟨2 * (N + 1), ⟨H'fun, hH'_mono⟩, fun x j ↦ ?_⟩
    rw [starFenceEndpoint_of_pos (by omega)]; dsimp only [OrderHom.coe_mk, H'fun]
    rw [show (⟨2 * (N + 1) - 1, by omega⟩ : Fin (2 * (N + 1))).succ = Fin.last (2 * (N + 1)) from
      Fin.ext (by simp; omega), hφ1 j]
    exact congrArg (fun x : AlexandrovSpace Q ↦ x.toPoset) (hH1 (ofPoset x) j)
  · rintro ⟨m, H, hH⟩; rw [homotopicFamily_iff_exists_wedgeHomotopy]
    refine ⟨wedgeHomotopyOfStarFence H, fun x j ↦ AlexandrovSpace.ext ?_⟩
    rw [wedgeHomotopyOfStarFence_apply, wedgeToStarFence_one, toPoset_ofPoset, hH x.toPoset j,
      orderHomToContinuousMap_apply, toPoset_ofPoset]

/-- **Lemma 4.5**: for posets $P, Q$ with $P$ finite, $n > 0$,
and a $\Sigma_n$-action `act` by order automorphisms on $P$, maps $f_1, \dots, f_n : P \to Q$ are
symmetrically homotopic in the Alexandrov topology if and only if they are symmetrically
combinatorially homotopic. -/
theorem symmetricallyHomotopic_iff_symmetricallyCombinatoriallyHomotopic
    {P Q : Type*} [PartialOrder P] [PartialOrder Q] [Finite P] {n : ℕ} [NeZero n]
    (act : Equiv.Perm (Fin n) → (P →o P))
    (_hone : ∀ x : P, act 1 x = x)
    (hmul : ∀ (g₁ g₂ : Equiv.Perm (Fin n)) (x : P), act (g₁ * g₂) x = act g₁ (act g₂ x))
    (f : Fin n → (P →o Q)) :
    SymmetricallyHomotopic (fun g x ↦ ofPoset (act g x.toPoset))
        (fun j ↦ orderHomToContinuousMap (f j)) ↔
      SymmetricallyCombinatoriallyHomotopic (fun g p ↦ act g p) f := by
  rw [symmetricallyHomotopic_def, symmetricallyCombinatoriallyHomotopic_def]
  constructor
  · rintro ⟨heq_f, H, hH1, hHeq⟩
    have hf_act : ∀ (g : Equiv.Perm (Fin n)) (j : Fin n) (x : P), f (g j) (act g x) = f j x :=
      fun g j x ↦ congrArg toPoset (heq_f g j (ofPoset x))
    let ePQ := continuousMapHomeomorphOrderHom P Q
    let Hcurry := ContinuousMap.curry (H.comp ContinuousMap.prodSwap)
    let γ₀ : Unit → C(unitInterval, AlexandrovSpace (P →o Q)) := fun _ ↦
      ⟨fun t ↦ ePQ (Hcurry (wedgeMk n t 0)),
        ePQ.continuous.comp (Hcurry.continuous.comp (continuous_wedgeMk n 0))⟩
    obtain ⟨N, φ₀, hφ0, hφ1, hφ_val⟩ := exists_fence_of_continuous_unitInterval γ₀
    have hγ₀_inv : ∀ (s : unitInterval) (σ : Equiv.Perm (Fin n)) (hσ : σ 0 = 0) (p : P),
        (γ₀ () s).toPoset (act σ p) = (γ₀ () s).toPoset p := fun s σ hσ p ↦ by
      have h := hHeq σ (ofPoset p) (wedgeMk n s 0)
      rw [show σ • wedgeMk n s 0 = wedgeMk n s 0 by rw [perm_smul_wedgeMk, hσ]] at h
      exact congrArg toPoset h
    have hγ₀_zero_inv : ∀ (g : Equiv.Perm (Fin n)) (p : P),
        (γ₀ () 0).toPoset (act g p) = (γ₀ () 0).toPoset p := fun g p ↦ by
      have h := hHeq g (ofPoset p) (wedgeMk n 0 0)
      rw [show g • wedgeMk n 0 0 = wedgeMk n 0 0 by
        rw [perm_smul_wedgeMk, wedgeMk_zero n (g 0) 0]] at h
      exact congrArg toPoset h
    let H'fun : P × StarFencePoset n (2 * (N + 1)) → Q := fun p ↦ match p.2.toOption with
      | none => φ₀ () ⟨0⟩ p.1 | some (k, j) => φ₀ () ⟨k.succ⟩ (act (Equiv.swap 0 j) p.1)
    have hH'_mono : Monotone H'fun := by
      rintro ⟨x₁, w₁⟩ ⟨x₂, w₂⟩ ⟨hx, hw⟩
      rcases w₁ with ⟨_ | ⟨k₁, j₁⟩⟩ <;> rcases w₂ with ⟨_ | ⟨k₂, j₂⟩⟩
      · exact (φ₀ () ⟨0⟩).monotone hx
      · have hk₂ : k₂.1 = 0 := (StarFencePoset.none_le_some_iff k₂ j₂).mp hw
        have hle01 : (FencePoset.mk ⟨0, Nat.succ_pos _⟩ : FencePoset (2 * (N + 1))) ≤
            FencePoset.mk k₂.succ :=
          FencePoset.le_iff.mpr (Or.inr ⟨⟨0, rfl⟩, Or.inl (by simp [hk₂])⟩)
        calc φ₀ () ⟨0⟩ x₁ = φ₀ () ⟨0⟩ (act (Equiv.swap 0 j₂) x₁) := by
              rw [hφ0 ()]; exact (hγ₀_zero_inv (Equiv.swap 0 j₂) x₁).symm
          _ ≤ φ₀ () ⟨k₂.succ⟩ (act (Equiv.swap 0 j₂) x₁) := (φ₀ ()).monotone hle01 _
          _ ≤ φ₀ () ⟨k₂.succ⟩ (act (Equiv.swap 0 j₂) x₂) :=
              (φ₀ () ⟨k₂.succ⟩).monotone ((act (Equiv.swap 0 j₂)).monotone hx)
      · exact False.elim hw
      · rcases StarFencePoset.some_le_some_iff k₁ k₂ j₁ j₂ |>.mp hw with ⟨rfl, hle⟩
        exact ((φ₀ ()).monotone hle _).trans
          ((φ₀ () ⟨k₂.succ⟩).monotone ((act (Equiv.swap 0 j₁)).monotone hx))
    refine ⟨hf_act, 2 * (N + 1), ⟨H'fun, hH'_mono⟩, fun x j ↦ ?_, fun g x w ↦ ?_⟩
    · rw [starFenceEndpoint_of_pos (by omega)]; dsimp only [OrderHom.coe_mk, H'fun]
      have hlast : (⟨2 * (N + 1) - 1, by omega⟩ : Fin (2 * (N + 1))).succ =
          Fin.last (2 * (N + 1)) := Fin.ext (by simp; omega)
      rw [hlast, hφ1 ()]
      have hf1 : (γ₀ () 1).toPoset = f 0 := OrderHom.ext _ _
        (funext fun p ↦ congrArg toPoset (hH1 (ofPoset p) 0))
      rw [hf1, show f 0 (act (Equiv.swap 0 j) x) = f ((Equiv.swap 0 j) j) (act (Equiv.swap 0 j) x)
        by rw [Equiv.swap_apply_right]]
      exact hf_act (Equiv.swap 0 j) j x
    · rcases w with ⟨_ | ⟨k, j⟩⟩
      · simp only [starFencePermAct_none, OrderHom.coe_mk, H'fun]; rw [hφ0 ()]
        exact hγ₀_zero_inv g x
      · simp only [starFencePermAct_some, OrderHom.coe_mk, H'fun]
        let σ : Equiv.Perm (Fin n) := Equiv.swap 0 (g j) * g * Equiv.swap 0 j
        rw [show act (Equiv.swap 0 (g j)) (act g x) = act σ (act (Equiv.swap 0 j) x) by
          rw [← hmul, ← hmul, show σ * Equiv.swap 0 j = Equiv.swap 0 (g j) * g by
            simp [σ, mul_assoc]]]
        obtain ⟨s, hs⟩ := hφ_val () ⟨k.succ⟩
        rw [hs]; exact hγ₀_inv s σ (by simp [σ]) (act (Equiv.swap 0 j) x)
  · rintro ⟨hf_act, m, H, hH1, hHeq⟩
    refine ⟨fun g j x ↦ AlexandrovSpace.ext (hf_act g j x.toPoset), wedgeHomotopyOfStarFence H,
      fun x j ↦ AlexandrovSpace.ext ?_, fun g x w ↦ AlexandrovSpace.ext ?_⟩
    · rw [wedgeHomotopyOfStarFence_apply, wedgeToStarFence_one, toPoset_ofPoset, hH1 x.toPoset j,
        orderHomToContinuousMap_apply, toPoset_ofPoset]
    · rw [wedgeHomotopyOfStarFence_apply, wedgeHomotopyOfStarFence_apply, wedgeToStarFence_smul,
        toPoset_ofPoset]
      exact hHeq g x.toPoset (wedgeToStarFence n m w).toPoset

end HomotopyEquivalence

/-! ### 4. Poset Subdivisions, Proposition 4.7, and Lemma 4.8 -/

section PosetSubdivision

local notation:25 K:26 " →ₛ " L:25 => PreAbstractSimplicialComplex.SimplicialMap
  (AbstractSimplicialComplex.toPreAbstractSimplicialComplex K)
  (AbstractSimplicialComplex.toPreAbstractSimplicialComplex L)
local notation "sd(" K ")" => TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
  (AbstractSimplicialComplex.toPreAbstractSimplicialComplex K)
local notation "𝒳(" K ")" => TauCeti.SetLike.Face
  (AbstractSimplicialComplex.toPreAbstractSimplicialComplex K)

open PreAbstractSimplicialComplex (AreContiguous areContiguous_iff)
open TauCeti.PreAbstractSimplicialComplex (barycentricSubdivision_eq_orderComplex)

/-- The **barycentric subdivision** $\mathrm{sd}(P) := \mathcal{X}(\mathcal{K}(P))$ of a poset
$P$. -/
abbrev posetSubdiv (P : Type*) [Preorder P] : Type _ := 𝒳(orderComplex P)

/-- Partial order on `IterSubdivVertex (orderComplex P) r` from `ofOrderComplex P`. -/
noncomputable scoped instance instPartialOrderIterSubdivVertexOrderComplex
    (P : Type*) [PartialOrder P] (r : ℕ) :
    PartialOrder (IterSubdivVertex (orderComplex P) r) :=
  instPartialOrderIterSubdivVertex (OrderedSimplicialComplex.ofOrderComplex P) r

/-- Iterated poset subdivision agrees on order complexes with iterated barycentric subdivision:
$\mathcal{K}(\mathrm{sd}^r(P)) = \mathrm{sd}^r(\mathcal{K}(P))$. -/
theorem orderComplex_iterSubdivVertex_eq (P : Type*) [PartialOrder P] (r : ℕ) :
    orderComplex (IterSubdivVertex (orderComplex P) r) = iterSubdiv (orderComplex P) r := by
  cases r with
  | zero => rfl
  | succ r =>
    exact (barycentricSubdivision_eq_orderComplex
      (iterSubdiv (orderComplex P) r).toPreAbstractSimplicialComplex).symm

/-- Canonical monotone approximation $\mathrm{sd}(P) \to P$ sending each chain to its greatest
element. -/
noncomputable def posetApproxId (P : Type*) [PartialOrder P] : 𝒳(orderComplex P) →o P :=
  orderedMaxVertexOrderHom (OrderedSimplicialComplex.ofOrderComplex P)

@[simp] theorem posetApproxId_apply (P : Type*) [PartialOrder P] (σ : 𝒳(orderComplex P)) :
    posetApproxId P σ = orderedMaxVertex (OrderedSimplicialComplex.ofOrderComplex P) σ := by
  dsimp [posetApproxId]
  exact orderedMaxVertexOrderHom_apply (OrderedSimplicialComplex.ofOrderComplex P) σ

theorem orderComplexMap_posetApproxId (P : Type*) [PartialOrder P] [DecidableEq P] :
    orderComplexMap (posetApproxId P) =
      orderedApproxId (OrderedSimplicialComplex.ofOrderComplex P) :=
  DFunLike.ext _ _ fun σ ↦ (orderComplexMap_apply (posetApproxId P) σ).trans
    ((posetApproxId_apply P σ).trans
      (orderedApproxId_apply (OrderedSimplicialComplex.ofOrderComplex P) σ).symm)

/-- Iterated monotone approximation $\mathrm{sd}^r(P) \to P$ inducing
`iterOrderedApproxId (ofOrderComplex P) r` on order complexes. -/
noncomputable def iterPosetApproxId (P : Type*) [PartialOrder P] :
    (r : ℕ) → IterSubdivVertex (orderComplex P) r →o P
  | 0 => OrderHom.id
  | r + 1 => (iterPosetApproxId P r).comp
      (orderedMaxVertexOrderHom (iterOrderedSubdiv (OrderedSimplicialComplex.ofOrderComplex P) r))

@[simp] theorem iterPosetApproxId_zero (P : Type*) [PartialOrder P] :
    iterPosetApproxId P 0 = OrderHom.id := by dsimp [iterPosetApproxId]

@[simp] theorem iterPosetApproxId_succ (P : Type*) [PartialOrder P] (r : ℕ) :
    iterPosetApproxId P (r + 1) = (iterPosetApproxId P r).comp
      (orderedMaxVertexOrderHom
        (iterOrderedSubdiv (OrderedSimplicialComplex.ofOrderComplex P) r)) := by
  dsimp [iterPosetApproxId]; rfl

theorem coe_orderComplexMap_iterPosetApproxId (P : Type*) [PartialOrder P] [DecidableEq P]
    (r : ℕ) :
    ⇑(orderComplexMap (iterPosetApproxId P r)) =
      ⇑(iterOrderedApproxId (OrderedSimplicialComplex.ofOrderComplex P) r) := by
  induction r with
  | zero =>
    ext x
    have h1 : orderComplexMap (iterPosetApproxId P 0) x = x := by
      rw [orderComplexMap_apply, iterPosetApproxId_zero]; rfl
    have h2 : iterOrderedApproxId (OrderedSimplicialComplex.ofOrderComplex P) 0 x = x := by
      rw [iterOrderedApproxId_zero]; exact PreAbstractSimplicialComplex.SimplicialMap.id_apply x
    exact h1.trans h2.symm
  | succ r ih =>
    ext σ
    let K' := iterOrderedSubdiv (OrderedSimplicialComplex.ofOrderComplex P) r
    let τ : IterSubdivVertex (orderComplex P) r := orderedApproxId K' σ
    have hL : orderComplexMap (iterPosetApproxId P (r + 1)) σ = iterPosetApproxId P r τ := by
      rw [orderComplexMap_apply, iterPosetApproxId_succ]
      change iterPosetApproxId P r (orderedMaxVertexOrderHom K' σ) = iterPosetApproxId P r τ
      rw [orderedMaxVertexOrderHom_apply K' σ, ← orderedApproxId_apply K' σ]
    have hR : iterOrderedApproxId (OrderedSimplicialComplex.ofOrderComplex P) (r + 1) σ =
        iterOrderedApproxId (OrderedSimplicialComplex.ofOrderComplex P) r τ :=
      (congrFun (congrArg DFunLike.coe
        (iterOrderedApproxId_succ (OrderedSimplicialComplex.ofOrderComplex P) r)) σ).trans
        (PreAbstractSimplicialComplex.SimplicialMap.comp_apply _ _ σ)
    exact hL.trans (((orderComplexMap_apply (iterPosetApproxId P r) τ).symm.trans
      (congrFun ih τ)).trans hR.symm)

private structure EquivContigChain {P Q : Type*} [PartialOrder P] [PartialOrder Q] [DecidableEq Q]
    {n : ℕ} (act : Equiv.Perm (Fin n) → (P →o P)) (a b : Fin n → (P →o Q)) where
  len : ℕ
  seq : Fin (len + 1) → Fin n → (P →o Q)
  seq_zero : ∀ j, seq 0 j = a j
  seq_last : ∀ j, seq (Fin.last len) j = b j
  contig : ∀ (l : Fin len) (j : Fin n),
    AreContiguous (orderComplexMap (seq l.castSucc j)) (orderComplexMap (seq l.succ j))
  equivar : ∀ (l : Fin (len + 1)) (g : Equiv.Perm (Fin n)) (j : Fin n) (x : P),
    seq l (g j) (act g x) = seq l j x

private def EquivContigChain.refl {P Q : Type*} [PartialOrder P] [PartialOrder Q] [DecidableEq Q]
    {n : ℕ} (act : Equiv.Perm (Fin n) → (P →o P)) (a : Fin n → (P →o Q))
    (ha : ∀ g j x, a (g j) (act g x) = a j x) : EquivContigChain act a a where
  len := 0; seq _ := a; seq_zero _ := rfl; seq_last _ := rfl
  contig l := Fin.elim0 l; equivar _ := ha

private def EquivContigChain.refl1 {P Q : Type*} [PartialOrder P] [PartialOrder Q] [DecidableEq Q]
    {n : ℕ} (act : Equiv.Perm (Fin n) → (P →o P)) (a : Fin n → (P →o Q))
    (ha : ∀ g j x, a (g j) (act g x) = a j x) : EquivContigChain act a a where
  len := 1; seq _ := a; seq_zero _ := rfl; seq_last _ := rfl
  contig _ j := AreContiguous.refl (orderComplexMap (a j)); equivar _ := ha

private def EquivContigChain.symm {P Q : Type*} [PartialOrder P] [PartialOrder Q] [DecidableEq Q]
    {n : ℕ} {act : Equiv.Perm (Fin n) → (P →o P)} {a b : Fin n → (P →o Q)}
    (C : EquivContigChain act a b) : EquivContigChain act b a where
  len := C.len; seq l := C.seq l.rev
  seq_zero j := by simpa using C.seq_last j
  seq_last j := by simpa using C.seq_zero j
  contig l j := by rw [Fin.rev_castSucc, Fin.rev_succ]; exact (C.contig l.rev j).symm
  equivar l := C.equivar l.rev

private def EquivContigChain.trans {P Q : Type*} [PartialOrder P] [PartialOrder Q] [DecidableEq Q]
    {n : ℕ} {act : Equiv.Perm (Fin n) → (P →o P)} {a b c : Fin n → (P →o Q)}
    (C₁ : EquivContigChain act a b) (C₂ : EquivContigChain act b c) :
    EquivContigChain act a c where
  len := C₁.len + C₂.len
  seq l := if h : l.1 ≤ C₁.len then C₁.seq ⟨l.1, by omega⟩ else C₂.seq ⟨l.1 - C₁.len, by omega⟩
  seq_zero j := by simp only [Fin.val_zero, Nat.zero_le, ↓reduceDIte]; exact C₁.seq_zero j
  seq_last j := by
    split_ifs with hle
    · have h2 : C₂.len = 0 := by simp only [Fin.val_last] at hle; omega
      rw [show (⟨(Fin.last (C₁.len + C₂.len)).1, by omega⟩ : Fin (C₁.len + 1)) =
          Fin.last C₁.len from Fin.ext (by simp; omega),
        C₁.seq_last j, ← C₂.seq_zero j,
        show (0 : Fin (C₂.len + 1)) = Fin.last C₂.len from Fin.ext (by simp [h2]),
        C₂.seq_last j]
    · rw [show (⟨(Fin.last (C₁.len + C₂.len)).1 - C₁.len, by omega⟩ : Fin (C₂.len + 1)) =
          Fin.last C₂.len from Fin.ext (by simp), C₂.seq_last j]
  contig l j := by
    split_ifs with h1 h2 h2
    · exact C₁.contig ⟨l.1, by simp only [Fin.val_succ] at h2; omega⟩ j
    · have heq : l.1 = C₁.len := by simp only [Fin.val_castSucc, Fin.val_succ] at h1 h2; omega
      have hpos : 0 < C₂.len := by have := l.isLt; omega
      rw [show (⟨l.castSucc.1, by omega⟩ : Fin (C₁.len + 1)) =
          Fin.last C₁.len from Fin.ext (by simp [heq]),
        show (⟨l.succ.1 - C₁.len, by omega⟩ : Fin (C₂.len + 1)) =
          (⟨0, hpos⟩ : Fin C₂.len).succ from Fin.ext (by simp [heq]),
        show orderComplexMap (C₁.seq (Fin.last C₁.len) j) = orderComplexMap (C₂.seq 0 j)
          by rw [C₁.seq_last j, C₂.seq_zero j]]
      exact C₂.contig ⟨0, hpos⟩ j
    · exfalso; simp only [Fin.val_castSucc, Fin.val_succ] at h1 h2; omega
    · have h1' : C₁.len < l.1 := Nat.lt_of_not_ge (by simpa [Fin.val_castSucc] using h1)
      have hlt2 : l.1 - C₁.len < C₂.len := by have := l.isLt; omega
      rw [show (⟨l.castSucc.1 - C₁.len, by omega⟩ : Fin (C₂.len + 1)) =
          (⟨l.1 - C₁.len, hlt2⟩ : Fin C₂.len).castSucc from Fin.ext rfl,
        show (⟨l.succ.1 - C₁.len, by omega⟩ : Fin (C₂.len + 1)) =
          (⟨l.1 - C₁.len, hlt2⟩ : Fin C₂.len).succ from Fin.ext (by simp [Fin.val_succ]; omega)]
      exact C₂.contig ⟨l.1 - C₁.len, hlt2⟩ j
  equivar l g j x := by split_ifs <;> [exact C₁.equivar _ g j x; exact C₂.equivar _ g j x]

private theorem exists_equivariant_chain_of_le {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    [Finite P] [DecidableEq Q] {n : ℕ} (act : Equiv.Perm (Fin n) → (P →o P))
    (hone : ∀ x : P, act 1 x = x)
    (hmul : ∀ (g₁ g₂ : Equiv.Perm (Fin n)) (x : P), act (g₁ * g₂) x = act g₁ (act g₂ x))
    (a b : Fin n → (P →o Q)) (hle : ∀ j x, a j x ≤ b j x)
    (ha_eq : ∀ g j x, a (g j) (act g x) = a j x)
    (hb_eq : ∀ g j x, b (g j) (act g x) = b j x) :
    Nonempty (EquivContigChain act a b) := by
  let _ : Fintype P := Fintype.ofFinite P; classical
  have hact_inv : ∀ g (y : P), act g⁻¹ (act g y) = y := fun g y ↦ by
    rw [← hmul, inv_mul_cancel, hone]
  have hact_inj : ∀ g, Function.Injective (act g) := fun g y₁ y₂ h ↦ by
    rw [← hact_inv g y₁, ← hact_inv g y₂, h]
  have hginv : ∀ (g : Equiv.Perm (Fin n)) (j : Fin n), g⁻¹ (g j) = j := fun g j ↦ by
    rw [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]
  let A (u : Fin n → (P →o Q)) (j : Fin n) : Finset P :=
    Finset.univ.filter (fun x : P ↦ u j x ≠ b j x)
  suffices hrec : ∀ (k : ℕ) (a : Fin n → (P →o Q)), (∀ j x, a j x ≤ b j x) →
      (∀ g j x, a (g j) (act g x) = a j x) → (∑ j : Fin n, (A a j).card ≤ k) →
      Nonempty (EquivContigChain act a b) from hrec (∑ j : Fin n, (A a j).card) a hle ha_eq le_rfl
  intro k; induction k with
  | zero =>
    intro a _ ha_eq hcard
    have heq : a = b := funext fun j ↦ OrderHom.ext _ _ (funext fun x ↦ by
      by_contra hne
      have hpos : 0 < ∑ j' : Fin n, (A a j').card := Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _)
        ⟨j, mem_univ j, Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨mem_univ x, hne⟩⟩⟩
      omega)
    subst heq; exact ⟨EquivContigChain.refl act a ha_eq⟩
  | succ k ih =>
    intro a hle ha_eq hcard
    by_cases heq : ∀ j x, a j x = b j x
    · have hab : a = b := funext fun j ↦ OrderHom.ext _ _ (funext (heq j))
      subst hab; exact ⟨EquivContigChain.refl act a ha_eq⟩
    · push Not at heq; obtain ⟨j₀, x₀, hx₀⟩ := heq
      let isMaxA (j : Fin n) (x : P) : Prop :=
        a j x ≠ b j x ∧ ∀ y : P, a j y ≠ b j y → x ≤ y → y = x
      let a'fun (j : Fin n) (x : P) : Q := if isMaxA j x then b j x else a j x
      have ha'le : ∀ j x, a j x ≤ a'fun j x := fun j x ↦ by
        dsimp only [a'fun]; split_ifs <;> [exact hle j x; exact le_rfl]
      have ha'lt : ∀ j x₁ x₂, x₁ < x₂ → a'fun j x₁ ≤ a j x₂ := fun j x₁ x₂ hlt ↦ by
        dsimp only [a'fun]; split_ifs with hmax
        · have hx₂_eq : a j x₂ = b j x₂ := by
            by_contra hne; exact absurd (hmax.2 x₂ hne hlt.le) hlt.ne'
          exact hx₂_eq ▸ (b j).monotone hlt.le
        · exact (a j).monotone hlt.le
      let a' : Fin n → (P →o Q) := fun j ↦ ⟨a'fun j, fun x₁ x₂ hx ↦ by
        rcases eq_or_lt_of_le hx with rfl | hlt
        · exact le_rfl
        · exact (ha'lt j x₁ x₂ hlt).trans (ha'le j x₂)⟩
      have ha'_eq : ∀ g j x, a' (g j) (act g x) = a' j x := by
        have hmax_iff : ∀ g j x, isMaxA (g j) (act g x) ↔ isMaxA j x := fun g j x ↦ by
          have fwd : ∀ g' j' x', isMaxA (g' j') (act g' x') → isMaxA j' x' := by
            rintro g' j' x' ⟨hne, hm⟩
            refine ⟨by simpa [ha_eq, hb_eq] using hne, fun y hy hxy ↦ hact_inj g' ?_⟩
            exact hm (act g' y) (by simpa [ha_eq, hb_eq] using hy) ((act g').monotone hxy)
          exact ⟨fwd g j x, fun h ↦ fwd g⁻¹ (g j) (act g x) (by simpa [hginv, hact_inv] using h)⟩
        intro g j x; change a'fun (g j) (act g x) = a'fun j x; dsimp only [a'fun]
        split_ifs with h1 h2 h2
        · exact hb_eq g j x
        · exact absurd ((hmax_iff g j x).mp h1) h2
        · exact absurd ((hmax_iff g j x).mpr h2) h1
        · exact ha_eq g j x
      have ha'b : ∀ j x, a' j x ≤ b j x := fun j x ↦ by
        change a'fun j x ≤ b j x; dsimp only [a'fun]; split_ifs <;> [exact le_rfl; exact hle j x]
      have hsub : ∀ j, A a' j ⊆ A a j := fun j x hx ↦ by
        rw [Finset.mem_filter] at hx ⊢; refine ⟨mem_univ x, fun heqx ↦ hx.2 ?_⟩
        change a'fun j x = b j x; dsimp only [a'fun]; split_ifs <;> [rfl; exact heqx]
      obtain ⟨m₀, hm₀⟩ := (A a j₀).finite_toSet.exists_maximal
        ⟨x₀, Finset.mem_filter.mpr ⟨mem_univ x₀, hx₀⟩⟩
      have hm₀_max : isMaxA j₀ m₀ := ⟨(Finset.mem_filter.mp hm₀.1).2, fun y hy hmy ↦
        le_antisymm (hm₀.2 (Finset.mem_filter.mpr ⟨mem_univ y, hy⟩) hmy) hmy⟩
      have hm₀_not : m₀ ∉ A a' j₀ := fun h ↦ (Finset.mem_filter.mp h).2 (by
        change a'fun j₀ m₀ = b j₀ m₀; dsimp only [a'fun]
        exact ite_eq_left_iff.mpr fun hn ↦ absurd hm₀_max hn)
      have hcard_lt : ∑ j : Fin n, (A a' j).card < ∑ j : Fin n, (A a j).card :=
        Finset.sum_lt_sum (fun j _ ↦ Finset.card_le_card (hsub j)) ⟨j₀, mem_univ j₀,
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨hsub j₀, fun he ↦ hm₀_not (he ▸ hm₀.1)⟩)⟩
      obtain ⟨C'⟩ := ih a' ha'b ha'_eq (Nat.le_of_lt_succ (hcard_lt.trans_le hcard))
      have hcontig : ∀ j, AreContiguous (orderComplexMap (a j)) (orderComplexMap (a' j)) :=
        fun j σ hσ ↦ by
          rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex, mem_orderComplex_iff]
            at hσ ⊢
          refine ⟨Finset.Nonempty.inl (image_nonempty.mpr hσ.1), fun q₁ hq₁ q₂ hq₂ _ ↦ ?_⟩
          have extract : ∀ q ∈ ((σ.image (orderComplexMap (a j)) ∪
              σ.image (orderComplexMap (a' j)) : Finset Q) : Set Q),
              ∃ x ∈ σ, q = a j x ∨ q = a' j x := fun q hq ↦ by
            rcases Finset.mem_union.mp (mem_coe.mp hq) with hq | hq <;>
              obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hq <;>
              [exact ⟨x, hx, Or.inl (by rw [orderComplexMap_apply])⟩;
               exact ⟨x, hx, Or.inr (by rw [orderComplexMap_apply])⟩]
          obtain ⟨x₁, hx₁, hq₁⟩ := extract q₁ hq₁; obtain ⟨x₂, hx₂, hq₂⟩ := extract q₂ hq₂
          have cmp : ∀ (y₁ y₂ : P), y₁ ≤ y₂ → ∀ (u₁ u₂ : Q),
              (u₁ = a j y₁ ∨ u₁ = a' j y₁) → (u₂ = a j y₂ ∨ u₂ = a' j y₂) →
              u₁ ≤ u₂ ∨ u₂ ≤ u₁ := fun y₁ y₂ hy u₁ u₂ hu₁ hu₂ ↦ by
            rcases eq_or_lt_of_le hy with rfl | hlt
            · rcases hu₁ with rfl | rfl <;> rcases hu₂ with rfl | rfl <;>
                first
                | exact Or.inl le_rfl | exact Or.inl (ha'le j y₁) | exact Or.inr (ha'le j y₁)
            · refine Or.inl ?_; have hmid : a' j y₁ ≤ a j y₂ := ha'lt j y₁ y₂ hlt
              rcases hu₁ with rfl | rfl <;> rcases hu₂ with rfl | rfl
              · exact (ha'le j y₁).trans hmid
              · exact ((ha'le j y₁).trans hmid).trans (ha'le j y₂)
              · exact hmid
              · exact hmid.trans (ha'le j y₂)
          rcases hσ.2.total (mem_coe.mpr hx₁) (mem_coe.mpr hx₂) with hx | hx
          · exact cmp x₁ x₂ hx q₁ q₂ hq₁ hq₂
          · exact (cmp x₂ x₁ hx q₂ q₁ hq₂ hq₁).symm
      let step : EquivContigChain act a a' :=
        { len := 1, seq := fun i ↦ if i = 0 then a else a', seq_zero := fun _ ↦ rfl
          seq_last := fun _ ↦ rfl
          contig := fun l j ↦ by obtain rfl : l = 0 := Subsingleton.elim l 0; exact hcontig j
          equivar := fun i g j x ↦ by fin_cases i <;> [exact ha_eq g j x; exact ha'_eq g j x] }
      exact ⟨step.trans C'⟩

/-- **Proposition 4.7**: if poset maps
$f_1, \dots, f_n : P \to Q$ with $P$ finite are symmetrically combinatorially homotopic, then the
induced simplicial maps $\mathcal{K}(f_1), \dots, \mathcal{K}(f_n) : \mathcal{K}(P) \to
\mathcal{K}(Q)$ are symmetrically contiguous. -/
theorem symmetricallyContiguous_orderComplexMap_of_symmetricallyHomotopic
    {P Q : Type*} [PartialOrder P] [PartialOrder Q] [Finite P] [DecidableEq Q] {n : ℕ}
    (act : Equiv.Perm (Fin n) → (P →o P))
    (hone : ∀ x : P, act 1 x = x)
    (hmul : ∀ (g₁ g₂ : Equiv.Perm (Fin n)) (x : P), act (g₁ * g₂) x = act g₁ (act g₂ x))
    (f : Fin n → (P →o Q))
    (hf : SymmetricallyCombinatoriallyHomotopic (fun g p ↦ act g p) f) :
    SymmetricallyContiguous (fun g p ↦ act g p) (fun j ↦ orderComplexMap (f j)) := by
  rw [symmetricallyCombinatoriallyHomotopic_def] at hf
  obtain ⟨hf_eq, m, H, hH1, hHeq⟩ := hf
  let ptOf : (k : ℕ) → k ≤ m → Fin n → StarFencePoset n m
    | 0, _, _ => StarFencePoset.ofOption none
    | r + 1, hk, j => StarFencePoset.ofOption (some (⟨r, by omega⟩, j))
  let stage (k : ℕ) (hk : k ≤ m) (j : Fin n) : P →o Q :=
    ⟨fun x ↦ H (x, ptOf k hk j), fun _ _ hx ↦ H.monotone ⟨hx, le_rfl⟩⟩
  have hstage_eq : ∀ k (hk : k ≤ m) g j x, stage k hk (g j) (act g x) = stage k hk j x := by
    intro k hk g j x; change H (act g x, ptOf k hk (g j)) = H (x, ptOf k hk j)
    cases k with
    | zero => simpa [ptOf] using hHeq g x (StarFencePoset.ofOption none)
    | succ r => simpa [ptOf] using hHeq g x (StarFencePoset.ofOption (some (⟨r, by omega⟩, j)))
  have hchain : ∀ k (hk : k ≤ m),
      Nonempty (EquivContigChain act (stage 0 (Nat.zero_le m)) (stage k hk)) := by
    intro k; induction k with
    | zero => intro _; exact ⟨EquivContigChain.refl act _ (hstage_eq 0 (Nat.zero_le m))⟩
    | succ k ih =>
      intro hk; obtain ⟨C⟩ := ih (Nat.le_of_succ_le hk)
      rcases Nat.even_or_odd k with ⟨r, hr⟩ | ⟨r, hr⟩
      · have hle : ∀ j x, stage k (Nat.le_of_succ_le hk) j x ≤ stage (k + 1) hk j x := by
          intro j x; refine H.monotone ⟨le_rfl, ?_⟩
          cases k with
          | zero => exact (StarFencePoset.none_le_some_iff _ j).mpr rfl
          | succ s =>
            exact (StarFencePoset.some_le_some_iff _ _ j j).mpr ⟨rfl, FencePoset.le_iff.mpr
              (Or.inr ⟨⟨r, by simp [hr]⟩, Or.inl (by simp)⟩)⟩
        obtain ⟨step⟩ := exists_equivariant_chain_of_le act hone hmul
          (stage k (Nat.le_of_succ_le hk)) (stage (k + 1) hk) hle
          (hstage_eq k (Nat.le_of_succ_le hk)) (hstage_eq (k + 1) hk)
        exact ⟨C.trans step⟩
      · have hle : ∀ j x, stage (k + 1) hk j x ≤ stage k (Nat.le_of_succ_le hk) j x := by
          intro j x; refine H.monotone ⟨le_rfl, ?_⟩
          cases k with
          | zero => omega
          | succ s =>
            exact (StarFencePoset.some_le_some_iff _ _ j j).mpr ⟨rfl, FencePoset.le_iff.mpr
              (Or.inr ⟨⟨r + 1, by simp; omega⟩, Or.inr (by simp)⟩)⟩
        obtain ⟨step⟩ := exists_equivariant_chain_of_le act hone hmul
          (stage (k + 1) hk) (stage k (Nat.le_of_succ_le hk)) hle
          (hstage_eq (k + 1) hk) (hstage_eq k (Nat.le_of_succ_le hk))
        exact ⟨C.trans step.symm⟩
  obtain ⟨C⟩ := hchain m le_rfl
  have hlast_eq : stage m le_rfl = f := funext fun j ↦ OrderHom.ext _ _ (funext fun x ↦ by
    change H (x, ptOf m le_rfl j) = f j x
    cases m with
    | zero => simpa [ptOf] using hH1 x j
    | succ m' =>
      have hend : StarFencePoset.ofOption (some (⟨m', by omega⟩, j)) =
          starFenceEndpoint n (m' + 1) j := by rw [starFenceEndpoint_succ]; rfl
      dsimp only [ptOf]; rw [hend, hH1 x j])
  let C₁ : EquivContigChain act (stage 0 (Nat.zero_le m)) f := hlast_eq ▸ C
  let C' := C₁.trans (EquivContigChain.refl1 act f hf_eq)
  let φ₀ : P →o Q :=
    ⟨fun x ↦ H (x, StarFencePoset.ofOption none), fun _ _ hx ↦ H.monotone ⟨hx, le_rfl⟩⟩
  rw [symmetricallyContiguous_def]
  refine ⟨fun g j v ↦ by simpa [orderComplexMap_apply] using hf_eq g j v,
    C'.len, Nat.succ_pos C₁.len, orderComplexMap φ₀,
    fun l j ↦ orderComplexMap (C'.seq l j), fun g v ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, C'.contig,
    fun l g j v ↦ by simpa [orderComplexMap_apply] using C'.equivar l g j v⟩
  · rw [orderComplexMap_apply, orderComplexMap_apply]
    exact hHeq g v (StarFencePoset.ofOption none)
  · dsimp only; rw [C'.seq_zero j]
  · dsimp only; rw [C'.seq_last j]

/-- **Lemma 4.8**: if simplicial maps
$\phi_1, \dots, \phi_n : K \to L$ are symmetrically contiguous with respect to a simplicial
$\Sigma_n$-action on $K$, then the induced order-preserving maps
$\mathcal{X}(\phi_1), \dots, \mathcal{X}(\phi_n) : \mathcal{X}(K) \to \mathcal{X}(L)$ are
symmetrically combinatorially homotopic. -/
theorem symmetricallyHomotopic_faceOrderHom_of_symmetricallyContiguous
    {V W : Type*} [DecidableEq W] {n : ℕ}
    (K : AbstractSimplicialComplex V) (L : AbstractSimplicialComplex W)
    {act : Equiv.Perm (Fin n) → V → V}
    (hact : IsSimplicialComplexAction (Equiv.Perm (Fin n)) act K)
    (φ : Fin n → (K →ₛ L)) (hφ : SymmetricallyContiguous act φ) :
    SymmetricallyCombinatoriallyHomotopic (facePermAct hact) (fun j ↦ faceOrderHom (φ j)) := by
  classical
  rw [symmetricallyContiguous_def] at hφ
  obtain ⟨hφ_eq, c, hc, φ_star, chain, hstar, h0, hlast, hcont, hchain_eq⟩ := hφ
  rw [symmetricallyCombinatoriallyHomotopic_def]
  refine ⟨fun g j σ ↦ Subtype.ext ?_, ?_⟩
  · rw [coe_faceOrderHom_apply, coe_faceOrderHom_apply, facePermAct_coe, Finset.image_image]
    exact Finset.image_congr fun v _ ↦ hφ_eq g j v
  · let Hfun : 𝒳(K) × StarFencePoset n (2 * c) → 𝒳(L) := fun p ↦ match p.2.toOption with
      | none => faceOrderHom φ_star p.1
      | some (k, j) =>
        if Even (k.1 + 1) then faceOrderHom (chain ⟨(k.1 + 1) / 2, by omega⟩ j) p.1
        else ⟨p.1.1.image (chain ⟨k.1 / 2, by omega⟩ j) ∪
            p.1.1.image (chain ⟨k.1 / 2 + 1, by omega⟩ j),
          (areContiguous_iff.mp (hcont ⟨k.1 / 2, by omega⟩ j)) p.1.2⟩
    have hH_mono : Monotone Hfun := by
      rintro ⟨σ₁, w₁⟩ ⟨σ₂, w₂⟩ ⟨hσ, hw⟩
      rcases w₁ with ⟨_ | ⟨k₁, j₁⟩⟩ <;> rcases w₂ with ⟨_ | ⟨k₂, j₂⟩⟩
      · exact (faceOrderHom φ_star).monotone hσ
      · have hk₂ : k₂.1 = 0 := (StarFencePoset.none_le_some_iff k₂ j₂).mp hw
        have hodd : ¬ Even (k₂.1 + 1) := by simp [hk₂]
        change (faceOrderHom φ_star σ₁).1 ⊆ (Hfun (σ₂, StarFencePoset.ofOption (some (k₂, j₂)))).1
        dsimp only [Hfun]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hodd, coe_faceOrderHom_apply, ← h0 j₂]
        change σ₁.1.image (chain 0 j₂) ⊆ σ₂.1.image (chain ⟨k₂.1 / 2, by omega⟩ j₂) ∪
          σ₂.1.image (chain ⟨k₂.1 / 2 + 1, by omega⟩ j₂)
        simp only [hk₂, Nat.zero_div, Fin.zero_eta]
        exact (Finset.image_subset_image hσ).trans Finset.subset_union_left
      · exact False.elim hw
      · rcases (StarFencePoset.some_le_some_iff k₁ k₂ j₁ j₂).mp hw with ⟨rfl, hle⟩
        rcases FencePoset.le_iff.mp hle with heq | ⟨⟨r, hr⟩, hstep⟩
        · obtain rfl : k₁ = k₂ := Fin.ext (by
            have := congrArg (fun x : FencePoset (2 * c) ↦ x.val.1) heq
            simp only [Fin.val_succ] at this; omega)
          change (Hfun (σ₁, StarFencePoset.ofOption (some (k₁, j₁)))).1 ⊆
            (Hfun (σ₂, StarFencePoset.ofOption (some (k₁, j₁)))).1
          dsimp only [Hfun]; split_ifs
          · rw [coe_faceOrderHom_apply, coe_faceOrderHom_apply]
            exact Finset.image_subset_image hσ
          · exact Finset.union_subset_union
              (Finset.image_subset_image hσ) (Finset.image_subset_image hσ)
        · have hev : Even (k₁.1 + 1) := ⟨r, by simpa using hr⟩
          have hodd : ¬ Even (k₂.1 + 1) := by
            rintro ⟨s, hs⟩; simp only [Fin.val_succ] at hr hstep; omega
          change (Hfun (σ₁, StarFencePoset.ofOption (some (k₁, j₁)))).1 ⊆
            (Hfun (σ₂, StarFencePoset.ofOption (some (k₂, j₁)))).1
          dsimp only [Hfun]
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hev h,
            ite_eq_right_iff.mpr fun h ↦ absurd h hodd, coe_faceOrderHom_apply]
          simp only [Fin.val_succ] at hr hstep
          rcases hstep with h1 | h1
          · rw [show (⟨(k₁.1 + 1) / 2, by omega⟩ : Fin (c + 1)) = ⟨k₂.1 / 2, by omega⟩ from
              Fin.ext (by dsimp; omega)]
            exact (Finset.image_subset_image hσ).trans Finset.subset_union_left
          · rw [show (⟨(k₁.1 + 1) / 2, by omega⟩ : Fin (c + 1)) = ⟨k₂.1 / 2 + 1, by omega⟩ from
              Fin.ext (by dsimp; omega)]
            exact (Finset.image_subset_image hσ).trans Finset.subset_union_right
    refine ⟨2 * c, ⟨Hfun, hH_mono⟩, fun σ j ↦ ?_, fun g σ w ↦ ?_⟩
    · rw [starFenceEndpoint_of_pos (by omega)]; dsimp only [OrderHom.coe_mk, Hfun]
      have hev : Even (2 * c - 1 + 1) := ⟨c, by omega⟩
      have hfin : (⟨(2 * c - 1 + 1) / 2, by omega⟩ : Fin (c + 1)) = Fin.last c :=
        Fin.ext (by simp; omega)
      simp only [ite_eq_left_iff.mpr fun h ↦ absurd hev h, hfin, hlast j]
    · rcases w with ⟨_ | ⟨k, j⟩⟩
      · apply Subtype.ext
        simp only [starFencePermAct_none, OrderHom.coe_mk, Hfun, coe_faceOrderHom_apply,
          facePermAct_coe, Finset.image_image]
        exact Finset.image_congr fun v _ ↦ hstar g v
      · apply Subtype.ext; simp only [starFencePermAct_some, OrderHom.coe_mk, Hfun]; split_ifs
        · simp only [coe_faceOrderHom_apply, facePermAct_coe, Finset.image_image]
          exact Finset.image_congr fun v _ ↦ hchain_eq _ g j v
        · simp only [facePermAct_coe, Finset.image_image]
          congr 1 <;> exact Finset.image_congr fun v _ ↦ hchain_eq _ g j v

end PosetSubdivision

end Papers.arxiv_2104_03038

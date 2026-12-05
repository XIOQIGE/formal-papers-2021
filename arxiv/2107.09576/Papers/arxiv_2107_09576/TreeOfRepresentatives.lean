module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giulia dal Verme, Thomas Weigel,
   "Bass-Serre theory for groupoids", arXiv:2107.09576, https://arxiv.org/abs/2107.09576, DOI:
   https://doi.org/10.1016/j.jpaa.2025.108074. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_09576.GraphOfGroupoids

/-!
# Trees of Representatives and Fundamental-Domain Subforests

This module formalizes Section 5.2 (`\label{prop:arboretumrep}` and following remark) of dal Verme
and Weigel, *Bass-Serre theory for groupoids*: edge partial-section stabilizers, uniqueness of
length-one darts in a forest and countability of edge fibers, parent-indexed greedy adjacent
partial-section partitions, concrete trees of representatives (`ConcreteTreeOfReps`) with their
induced `GraphOfGroupoids` and `TreeOfRepresentatives`, existence of a tree of representatives
for every `G`-forest with countable vertex fibers, and existence of a fundamental-domain subforest.

## Main declarations

* **Edge section stabilizers & forest helpers (`namespace Papers.arxiv_2107_09576`)**:
  `GroupoidGraphAction.edgeSectionStabilizer`, `existsUnique_dart_of_dist_eq_one`,
  `eq_of_src_tgt_eq_of_isAcyclic`, `instCountableEdgeFiber_of_isGForest`.
* **Parent-indexed greedy partial-section partition**:
  `parentIdx`, `GroupoidGraphAction.exists_parented_partialSections_partition`.
* **Concrete tree of representatives & existence**:
  `ConcreteTreeOfReps`, `ConcreteTreeOfReps.toGraphOfGroupoids`,
  `ConcreteTreeOfReps.toTreeOfRepresentatives`, `exists_concreteTreeOfReps`,
  `exists_treeOfRepresentatives`.
* **Fundamental-domain subforest**: `exists_fundamentalDomain_subforest`.

## Source correspondence

* `bsgroupoids.tex`:
  - Section 5.2 (`\label{rem:mn}`, `\label{cl:parsec}`): `parentIdx`,
    `GroupoidGraphAction.exists_parented_partialSections_partition`.
  - Section 5.2 (`\label{prop:arboretumrep}`, L1585–1673): `ConcreteTreeOfReps`,
    `exists_concreteTreeOfReps`, `exists_treeOfRepresentatives`.
  - Section 5.2 (Remark): `exists_fundamentalDomain_subforest`.

## Formalization notes

None.
-/

public section

universe u v w x

namespace Papers.arxiv_2107_09576

open scoped Papers.arxiv_2107_09576

open CategoryTheory TauCeti

/-! ## 1. Edge Partial-Section Stabilizers and Forest Helpers -/

section EdgeSectionStabilizer
variable {G : Type u} [Groupoid.{v} G] {F : SerreGraph.{w, x}}

/-- The stabilizer subgroupoid `Stab_G(σ) ≤ G` of an edge partial section `σ` of `M.momentumE`. -/
def GroupoidGraphAction.edgeSectionStabilizer (M : GroupoidGraphAction G F)
    (σ : PartialSection M.momentumE) : Subgroupoid G where
  arrows a b :=
    {g : a ⟶ b | ∃ (ha : a ∈ σ.dom) (hb : b ∈ σ.dom),
      M.smulE g (σ.toFun ⟨a, ha⟩) (σ.proj_apply ⟨a, ha⟩) = σ.toFun ⟨b, hb⟩}
  inv := fun {a b g} ⟨ha, hb, h⟩ ↦
    ⟨hb, ha, (M.smulE_congr rfl rfl (by simp) h.symm _ _).trans (M.groupoidInv_smulE_smulE g _ _)⟩
  mul := fun {a b c g₁} ⟨ha, hb, h₁⟩ {g₂} ⟨_, hc, h₂⟩ ↦
    ⟨ha, hc, (M.comp_smulE g₁ g₂ _ _).trans ((M.smulE_congr rfl rfl (by simp) h₁ _ _).trans h₂)⟩

@[simp, grind =] theorem GroupoidGraphAction.mem_edgeSectionStabilizer_arrows_iff
    (M : GroupoidGraphAction G F) (σ : PartialSection M.momentumE) {a b : G} {g : a ⟶ b} :
    g ∈ (M.edgeSectionStabilizer σ).arrows a b ↔
      ∃ (ha : a ∈ σ.dom) (hb : b ∈ σ.dom),
        M.smulE g (σ.toFun ⟨a, ha⟩) (σ.proj_apply ⟨a, ha⟩) = σ.toFun ⟨b, hb⟩ := Iff.rfl

/-- The object set (`objs`) of `M.edgeSectionStabilizer σ` equals `σ.dom`. -/
@[simp, grind =] theorem GroupoidGraphAction.edgeSectionStabilizer_objs
    (M : GroupoidGraphAction G F) (σ : PartialSection M.momentumE) :
    (M.edgeSectionStabilizer σ).objs = σ.dom := by
  ext a; refine ⟨fun ⟨_, ha, _⟩ ↦ ha, fun ha ↦
    ⟨𝟙 a, ha, ha, M.id_smulE_of_eq (σ.toFun ⟨a, ha⟩) (σ.proj_apply ⟨a, ha⟩)⟩⟩

private lemma edgeSectionStabilizer_eq_of_rev {M : GroupoidGraphAction G F}
    {σ₁ σ₂ : PartialSection M.momentumE} (hdom : σ₁.dom = σ₂.dom)
    (hrev : ∀ (a : G) (h₁ : a ∈ σ₁.dom) (h₂ : a ∈ σ₂.dom),
      F.rev (σ₁.toFun ⟨a, h₁⟩) = σ₂.toFun ⟨a, h₂⟩) :
    M.edgeSectionStabilizer σ₂ = M.edgeSectionStabilizer σ₁ := by
  have step : ∀ {τ₁ τ₂ : PartialSection M.momentumE} (hd : τ₁.dom = τ₂.dom)
      (hr : ∀ (a : G) (h₁ : a ∈ τ₁.dom) (h₂ : a ∈ τ₂.dom),
        F.rev (τ₁.toFun ⟨a, h₁⟩) = τ₂.toFun ⟨a, h₂⟩),
      M.edgeSectionStabilizer τ₂ ≤ M.edgeSectionStabilizer τ₁ := by
    intro τ₁ τ₂ hd hr; rw [Subgroupoid.le_iff]; intro a b g ⟨ha, hb, h⟩
    refine ⟨hd ▸ ha, hd ▸ hb, F.rev_injective ?_⟩
    exact ((M.rev_smulE g _ _).trans
      (M.smulE_congr rfl rfl (by simp) (hr a (hd ▸ ha) ha) _ _)).trans
      (h.trans (hr b (hd ▸ hb) hb).symm)
  exact le_antisymm (step hdom hrev) (step hdom.symm fun a h₂ h₁ ↦ by
    simpa [F.rev_rev] using congrArg F.rev (hrev a h₁ h₂).symm)

/-- Reversing an edge partial section `σ` via `F.rev` yields a partial section with the same
stabilizer subgroupoid. -/
theorem GroupoidGraphAction.edgeSectionStabilizer_rev (M : GroupoidGraphAction G F)
    (σ : PartialSection M.momentumE) :
    M.edgeSectionStabilizer
        { dom := σ.dom, toFun := fun a ↦ F.rev (σ.toFun a)
          proj_apply := fun a ↦ (M.momentumE_rev (σ.toFun a)).trans (σ.proj_apply a) } =
      M.edgeSectionStabilizer σ := edgeSectionStabilizer_eq_of_rev rfl fun _ _ _ ↦ rfl

end EdgeSectionStabilizer

section ForestHelpers

/-- In an acyclic Serre graph, a dart is uniquely determined by its origin and terminus. -/
theorem eq_of_src_tgt_eq_of_isAcyclic {Γ : SerreGraph.{u, v}} (hA : Γ.IsAcyclic)
    {e₁ e₂ : Γ.E} (hs : Γ.src e₁ = Γ.src e₂) (ht : Γ.tgt e₁ = Γ.tgt e₂) : e₁ = e₂ := by
  let f₁ : Quiver.Hom (Γ.src e₁) (Γ.tgt e₁) := ⟨e₁, rfl, rfl⟩
  let f₂ : Quiver.Hom (Γ.src e₁) (Γ.tgt e₁) := ⟨e₂, hs.symm, ht.symm⟩
  have hp : f₁.toPath = f₂.toPath := hA.eq_of_isReduced
    (SerreGraph.Path.isReduced_toPath Γ f₁) (SerreGraph.Path.isReduced_toPath Γ f₂)
  have hf : f₁ = f₂ := by injection hp
  exact congrArg Subtype.val hf

/-- In an acyclic Serre graph, two vertices at distance `1` are joined by a unique dart. -/
theorem existsUnique_dart_of_dist_eq_one {Γ : SerreGraph.{u, v}} (hA : Γ.IsAcyclic)
    {u v : Γ.V} (hd : Γ.dist u v = 1) : ∃! f : Γ.E, Γ.src f = u ∧ Γ.tgt f = v := by
  have hne : Nonempty (Γ.Path u v) := by_contra fun hemp ↦ by
    rw [SerreGraph.dist_of_isEmpty (not_nonempty_iff.mp hemp)] at hd; omega
  obtain ⟨p, hp⟩ := SerreGraph.exists_length_eq_dist hne
  have hlen : p.length = 1 := hp.trans hd
  rcases p with _ | ⟨_ | ⟨_, _⟩, f⟩ <;> simp at hlen
  exact ⟨f.1, f.2, fun g ⟨hs, ht⟩ ↦
    eq_of_src_tgt_eq_of_isAcyclic hA (hs.trans f.2.1.symm) (ht.trans f.2.2.symm)⟩

/-- In a `G`-forest with countable vertex fibers, every edge fiber `{e : F.E // M.momentumE e = x}`
is also countable, since darts embed into pairs of vertices in the fiber. -/
theorem instCountableEdgeFiber_of_isGForest {G : Type u} [Groupoid.{v} G]
    {F : SerreGraph.{w, x}} (M : GroupoidGraphAction G F) (hF : M.IsGForest)
    [∀ x : G, Countable {v : F.V // M.vertexAction.momentum v = x}] (x : G) :
    Countable {e : F.E // M.momentumE e = x} := by
  let emb : {e : F.E // M.momentumE e = x} →
      {v : F.V // M.vertexAction.momentum v = x} × {v : F.V // M.vertexAction.momentum v = x} :=
    fun e ↦ (⟨F.src e.1, e.2⟩, ⟨F.tgt e.1, (M.momentumE_eq_momentum_tgt e.1).symm.trans e.2⟩)
  exact Function.Injective.countable fun (e₁ e₂ : {e : F.E // M.momentumE e = x})
      (h : emb e₁ = emb e₂) ↦ Subtype.ext <|
    eq_of_src_tgt_eq_of_isAcyclic hF.isForest (congrArg (fun p ↦ p.1.1) h)
      (congrArg (fun p ↦ p.2.1) h)

end ForestHelpers

/-! ## 2. Parent-Indexed Greedy Adjacent Partial-Section Partition -/

section ParentedPartition

/-- Parent index `(Nat.unpair m).1` in the pairing enumeration, satisfying `parentIdx m ≤ m` and
`parentIdx (Nat.pair k j) = k`. -/
@[expose] def parentIdx (m : ℕ) : ℕ := (Nat.unpair m).1

theorem parentIdx_def (m : ℕ) : parentIdx m = (Nat.unpair m).1 := rfl
@[simp, grind =] theorem parentIdx_pair (k j : ℕ) : parentIdx (Nat.pair k j) = k := by
  simp [parentIdx, Nat.unpair_pair]
theorem parentIdx_le (m : ℕ) : parentIdx m ≤ m := Nat.unpair_left_le m

private noncomputable def pMinSection {G : Type u} [Groupoid.{v} G] {Y : Type w}
    (A : GroupoidAction G Y) (N : Y → ℕ) (P : Set Y) : PartialSection A.momentum where
  dom := {x : G | ∃ m : ℕ, ∃ y ∈ P, A.momentum y = x ∧ N y = m}
  toFun x := by classical exact Classical.choose (Nat.find_spec x.2)
  proj_apply x := by classical exact (Classical.choose_spec (Nat.find_spec x.2)).2.1

private lemma pMinSection_mem {G : Type u} [Groupoid.{v} G] {Y : Type w}
    (A : GroupoidAction G Y) (N : Y → ℕ) (P : Set Y) (x : (pMinSection A N P).dom) :
    (pMinSection A N P).toFun x ∈ P := by
  classical exact (Classical.choose_spec (Nat.find_spec x.2)).1

private lemma pMinSection_N_le {G : Type u} [Groupoid.{v} G] {Y : Type w}
    (A : GroupoidAction G Y) (N : Y → ℕ) (P : Set Y) {y : Y} (hy : y ∈ P) :
    ∃ hx : A.momentum y ∈ (pMinSection A N P).dom,
      N ((pMinSection A N P).toFun ⟨A.momentum y, hx⟩) ≤ N y := by
  classical
  have hx : ∃ m : ℕ, ∃ y' ∈ P, A.momentum y' = A.momentum y ∧ N y' = m := ⟨N y, y, hy, rfl, rfl⟩
  refine ⟨hx, ?_⟩
  have hspec := Classical.choose_spec (Nat.find_spec hx)
  have heq : N ((pMinSection A N P).toFun ⟨A.momentum y, hx⟩) = Nat.find hx := by
    change N (@Classical.choose _ _ (@Nat.find_spec _ (Classical.decPred _) hx)) = _
    exact hspec.2.2
  rw [heq]; exact Nat.find_min' hx ⟨y, hy, rfl, rfl⟩

private noncomputable def parentedSec {G : Type u} [Groupoid.{v} G] {F : SerreGraph.{w, x}}
    (M : GroupoidGraphAction G F) (N : F.V → ℕ) :
    ℕ → PartialSection M.vertexAction.momentum
  | 0 => pMinSection M.vertexAction N Set.univ
  | m + 1 =>
    let σk := parentedSec M N (parentIdx m)
    let W := ⋃ k ≤ m, M.vertexAction.saturation (parentedSec M N k).range
    pMinSection M.vertexAction N
      {a : F.V | a ∉ W ∧ ∃ h : M.vertexAction.momentum a ∈ σk.dom,
        F.dist (σk.toFun ⟨M.vertexAction.momentum a, h⟩) a = 1}
termination_by n => n
decreasing_by
  · exact Nat.lt_succ_of_le (parentIdx_le m)
  · omega

private lemma partialSection_toFun_eq_of_eq {X Y : Type*} {π : Y → X}
    {σ₁ σ₂ : PartialSection π} (hσ : σ₁ = σ₂) {x₁ x₂ : X} (hx₁ : x₁ ∈ σ₁.dom)
    (hx₂ : x₂ ∈ σ₂.dom) (hx : x₁ = x₂) :
    σ₁.toFun ⟨x₁, hx₁⟩ = σ₂.toFun ⟨x₂, hx₂⟩ := by subst hσ hx; rfl

/-- **Parent-indexed greedy adjacent partial-section partition** (`\label{rem:mn}`,
`\label{cl:parsec}` refined): when every fiber `M.fiberGraph x` is connected and has countable
vertex set, there exists a sequence of partial sections
`σ : ℕ → PartialSection M.vertexAction.momentum` with `(σ 0).dom = Set.univ`, parent domain
containment `(σ (m + 1)).dom ⊆ (σ (parentIdx m)).dom`, distance `1` from the parent value,
pairwise disjoint saturations, and total saturation `Set.univ`. -/
theorem GroupoidGraphAction.exists_parented_partialSections_partition
    {G : Type u} [Groupoid.{v} G] {F : SerreGraph.{w, x}} (M : GroupoidGraphAction G F)
    (hconn : ∀ x : G, (M.fiberGraph x).Connected)
    [hcnt : ∀ x : G, Countable {v : F.V // M.vertexAction.momentum v = x}] :
    ∃ σ : ℕ → PartialSection M.vertexAction.momentum,
      (σ 0).dom = Set.univ ∧
      (∀ m : ℕ, (σ (m + 1)).dom ⊆ (σ (parentIdx m)).dom) ∧
      (∀ (m : ℕ) (x : (σ (m + 1)).dom) (hx : x.1 ∈ (σ (parentIdx m)).dom),
        F.dist ((σ (parentIdx m)).toFun ⟨x.1, hx⟩) ((σ (m + 1)).toFun x) = 1) ∧
      Pairwise (fun i k ↦
        Disjoint (M.vertexAction.saturation (σ i).range)
          (M.vertexAction.saturation (σ k).range)) ∧
      M.vertexAction.saturation (⋃ n, (σ n).range) = Set.univ := by
  obtain ⟨N, hN_inj⟩ := IsFibered.exists_fiber_injection ⟨M.vertexAction.momentum_surjective, hcnt⟩
  let σ : ℕ → PartialSection M.vertexAction.momentum := parentedSec M N
  let W : ℕ → Set F.V := fun m ↦ ⋃ k ≤ m, M.vertexAction.saturation (σ k).range
  let cand : ℕ → Set F.V := fun m ↦
    {a : F.V | a ∉ W m ∧ ∃ h : M.vertexAction.momentum a ∈ (σ (parentIdx m)).dom,
      F.dist ((σ (parentIdx m)).toFun ⟨M.vertexAction.momentum a, h⟩) a = 1}
  have hσ_succ : ∀ m, σ (m + 1) = pMinSection M.vertexAction N (cand m) := fun m ↦ by
    dsimp only [σ, W, cand]; rw [parentedSec]
  have hσ0_dom : (σ 0).dom = Set.univ := Set.eq_univ_iff_forall.mpr fun x ↦ by
    obtain ⟨v, rfl⟩ := M.vertexAction.momentum_surjective x
    have h0 : σ 0 = pMinSection M.vertexAction N Set.univ := by dsimp only [σ]; rw [parentedSec]
    exact h0 ▸ (pMinSection_N_le M.vertexAction N Set.univ (Set.mem_univ v)).1
  have hstep : ∀ (m : ℕ) (x : (σ (m + 1)).dom), (σ (m + 1)).toFun x ∈ cand m := fun m x ↦ by
    have hx' : x.1 ∈ (pMinSection M.vertexAction N (cand m)).dom := hσ_succ m ▸ x.2
    simpa [partialSection_toFun_eq_of_eq (hσ_succ m) x.2 hx' rfl] using
      pMinSection_mem M.vertexAction N (cand m) ⟨x.1, hx'⟩
  have hW_sat : ∀ m, M.vertexAction.saturation (W m) = W m := fun m ↦
    (M.vertexAction.isSaturated_iff_orbitRel_isSaturated _).mpr <|
      isSaturated_iUnion M.vertexAction.orbitRel fun k ↦
        isSaturated_iUnion M.vertexAction.orbitRel fun _ ↦ isSaturated_setoidSaturation _ _
  have hdisj : Pairwise fun i k ↦
      Disjoint (M.vertexAction.saturation (σ i).range)
        (M.vertexAction.saturation (σ k).range) := Pairwise.of_lt fun i k hik ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.zero_le i |>.trans_lt hik))
    have hdisj_W : Disjoint (M.vertexAction.saturation (σ (m + 1)).range)
        (⋃ k ≤ m, M.vertexAction.saturation (σ k).range) := by
      change Disjoint _ (W m); rw [← hW_sat m]
      refine M.vertexAction.disjoint_saturation_of_subset_compl ?_
      rintro _ ⟨x, rfl⟩; rw [hW_sat m]; exact (hstep m x).1
    exact (hdisj_W.mono_right (Set.subset_iUnion₂_of_subset i
      (Nat.lt_succ_iff.mp hik) Set.Subset.rfl :
        M.vertexAction.saturation (σ i).range ⊆
          ⋃ k ≤ m, M.vertexAction.saturation (σ k).range)).symm
  refine ⟨σ, hσ0_dom, fun m _ hx ↦ ?_, fun m x hx ↦ ?_, hdisj, ?_⟩
  · have hmem := (hstep m ⟨_, hx⟩).2.1
    rwa [((σ (m + 1)).proj_apply ⟨_, hx⟩)] at hmem
  · obtain ⟨hp, hdist⟩ := (hstep m x).2
    rwa [partialSection_toFun_eq_of_eq rfl hp hx ((σ (m + 1)).proj_apply x)] at hdist
  rw [GroupoidAction.saturation_iUnion]
  let W_inf : Set F.V := ⋃ n, M.vertexAction.saturation (σ n).range
  change W_inf = Set.univ; by_contra hne_univ
  obtain ⟨z, hz_not⟩ := Set.nonempty_compl.mpr hne_univ
  let x := M.vertexAction.momentum z; have hx0 : x ∈ (σ 0).dom := hσ0_dom ▸ Set.mem_univ x
  have hv₀_W : (σ 0).toFun ⟨x, hx0⟩ ∈ W_inf :=
    Set.mem_iUnion.mpr ⟨0, M.vertexAction.subset_saturation _ ⟨⟨x, hx0⟩, rfl⟩⟩
  obtain ⟨p⟩ := (SerreGraph.preconnected_iff _).mp
    ((SerreGraph.connected_iff _).mp (hconn x)).2 ⟨_, (σ 0).proj_apply ⟨x, hx0⟩⟩ ⟨z, rfl⟩
  obtain ⟨e, _, hb_W, ha_not_W⟩ := SerreGraph.Path.exists_boundary_dart F
    ((M.fiberGraphIncl x).toPrefunctor.mapPath p) W_inf hv₀_W hz_not
  obtain ⟨k, _, ⟨y_k, rfl⟩, g, hg_eq⟩ := Set.mem_iUnion.mp hb_W
  let y : G := M.vertexAction.momentum ((σ k).toFun y_k)
  have hy_mom : y = y_k.1 := (σ k).proj_apply y_k
  have hsrc_mom := M.momentum_src_eq_tgt e
  let gInv : M.vertexAction.momentum (F.tgt e) ⟶ y := eqToHom hsrc_mom.symm ≫ Groupoid.inv g
  let a' : F.V := M.vertexAction.smul gInv (F.tgt e) rfl
  have ha'_mom : M.vertexAction.momentum a' = y := M.vertexAction.momentum_smul _ _ _
  have ha'_orb : M.vertexAction.orbitRel.r (F.tgt e) a' := ⟨gInv ≫ eqToHom ha'_mom.symm, by
    rw [M.vertexAction.comp_smul, M.vertexAction.eqToHom_smul]⟩
  have hW_inf_sat : IsSaturated M.vertexAction.orbitRel W_inf :=
    isSaturated_iUnion M.vertexAction.orbitRel fun n ↦ isSaturated_setoidSaturation _ _
  have ha'_not_W : a' ∉ W_inf := fun ha'_W ↦
    ha_not_W (hW_inf_sat (M.vertexAction.orbitRel.symm ha'_orb) ha'_W)
  have hdist_ba : F.dist (F.src e) (F.tgt e) = 1 := by
    have hle := SerreGraph.dist_src_tgt_le_one e
    have hne0 : F.dist (F.src e) (F.tgt e) ≠ 0 := fun h0 ↦
      ha_not_W ((SerreGraph.dist_eq_zero_iff ⟨(F.dart e).toPath⟩).mp h0 ▸ hb_W)
    omega
  have hdist_k_a' : F.dist ((σ k).toFun y_k) a' = 1 := by
    have hsmul_eq : M.vertexAction.smul gInv (F.src e) hsrc_mom = (σ k).toFun y_k := by
      calc M.vertexAction.smul gInv (F.src e) hsrc_mom
          = M.vertexAction.smul (Groupoid.inv g) (F.src e) rfl :=
            M.vertexAction.smul_congr hsrc_mom.symm rfl (by simp [gInv]) rfl _ _
        _ = M.vertexAction.smul (Groupoid.inv g) (M.vertexAction.smul g ((σ k).toFun y_k) rfl)
              (M.vertexAction.momentum_smul g _ rfl) :=
            M.vertexAction.smul_congr rfl rfl (by simp) hg_eq.symm _ _
        _ = (σ k).toFun y_k := M.vertexAction.groupoidInv_smul_smul g ((σ k).toFun y_k) rfl
    exact hsmul_eq ▸ (M.dist_smul_eq gInv hsrc_mom rfl).trans hdist_ba
  have hex : ∀ j : ℕ,
      ∃ w ∈ (σ (Nat.pair k j + 1)).range, M.vertexAction.momentum w = y ∧ N w ≤ N a' := fun j ↦ by
    let m := Nat.pair k j
    have ha'_cand : a' ∈ cand m := by
      refine ⟨fun haW ↦ ha'_not_W (by
        obtain ⟨r, _, hr⟩ := Set.mem_iUnion₂.mp haW; exact Set.mem_iUnion.mpr ⟨r, hr⟩), ?_⟩
      have hdom : M.vertexAction.momentum a' ∈ (σ (parentIdx m)).dom := by
        rw [parentIdx_pair, ha'_mom, hy_mom]; exact y_k.2
      exact ⟨hdom, by rwa [partialSection_toFun_eq_of_eq (congrArg σ (parentIdx_pair k j))
        hdom y_k.2 (ha'_mom.trans hy_mom)]⟩
    obtain ⟨hy_P, hle⟩ := pMinSection_N_le M.vertexAction N (cand m) ha'_cand
    have hy_σ : M.vertexAction.momentum a' ∈ (σ (m + 1)).dom := hσ_succ m ▸ hy_P
    exact ⟨(σ (m + 1)).toFun ⟨M.vertexAction.momentum a', hy_σ⟩, ⟨_, rfl⟩,
      ((σ (m + 1)).proj_apply _).trans ha'_mom,
      by rwa [partialSection_toFun_eq_of_eq (hσ_succ m) hy_σ hy_P rfl]⟩
  choose w hw_range hw_mom hw_le using hex
  let f : Fin (N a' + 2) → Fin (N a' + 1) := fun i ↦ ⟨N (w i.1), Nat.lt_succ_of_le (hw_le i.1)⟩
  have hf_inj : Function.Injective f := fun i j hij ↦ by
    have hwij := hN_inj ((hw_mom i.1).trans (hw_mom j.1).symm) (congrArg Fin.val hij)
    by_contra hne
    have hpair_ne : Nat.pair k i.1 + 1 ≠ Nat.pair k j.1 + 1 := fun h ↦ hne <| Fin.ext <| by
      simpa [Nat.unpair_pair] using congrArg (fun p ↦ (Nat.unpair p).2) (Nat.succ.inj h)
    exact Set.disjoint_left.mp (hdisj hpair_ne)
      (M.vertexAction.subset_saturation _ (hw_range i.1))
      (hwij ▸ M.vertexAction.subset_saturation _ (hw_range j.1))
  have hcard := Fintype.card_le_of_injective f hf_inj; simp only [Fintype.card_fin] at hcard; omega

end ParentedPartition

/-! ## 3. Rooted Parent Tree and `TreeOfRepresentatives` -/

section ConcreteTreeOfReps

/-- Explicit section-based realization of a tree of representatives (`\label{prop:arboretumrep}`,
L1407–1497) for a groupoid action `M : GroupoidGraphAction G F`, bundling the parent-rooted
tree `T`, its parent-to-child orientation `orient`, vertex partial sections `vSec`, compatible
edge partial sections `eSec`, and pairwise disjointness / covering properties of saturations. -/
structure ConcreteTreeOfReps {G : Type u} [Groupoid.{v} G] {F : SerreGraph.{w, x}}
    (M : GroupoidGraphAction G F) where
  /-- Underlying tree `T` (`SerreGraph.{0, 0}`). -/
  T : SerreGraph.{0, 0}
  /-- `T` is a Serre tree. -/
  hT : T.IsTree
  /-- Chosen root vertex `r ∈ T⁰`. -/
  root : T.V
  /-- Parent-to-child orientation `T_+^1 ⊆ T^1`. -/
  orient : Set T.E
  /-- `orient` is an orientation of `T`. -/
  hO : T.IsOrientation orient
  /-- Vertex partial sections `σ_v` (`v : T.V`). -/
  vSec : T.V → PartialSection M.vertexAction.momentum
  /-- The root section has full domain `Set.univ`. -/
  vSec_root_dom : (vSec root).dom = Set.univ
  /-- Edge partial sections `σ_e` (`e : T.E`). -/
  eSec : T.E → PartialSection M.momentumE
  /-- Domain of `eSec e` is `(vSec (T.src e)).dom ∩ (vSec (T.tgt e)).dom`. -/
  eSec_dom : ∀ e : T.E, (eSec e).dom = (vSec (T.src e)).dom ∩ (vSec (T.tgt e)).dom
  /-- Reversal compatibility: `eSec (T.rev e)` sends `x` to `F.rev ((eSec e).toFun x)`. -/
  eSec_rev : ∀ (e : T.E) (x : (eSec e).dom) (hx : x.1 ∈ (eSec (T.rev e)).dom),
    F.rev ((eSec e).toFun x) = (eSec (T.rev e)).toFun ⟨x.1, hx⟩
  /-- Origin compatibility: `F.src ((eSec e).toFun x) = (vSec (T.src e)).toFun ⟨x.1, hx⟩`. -/
  eSec_src : ∀ (e : T.E) (x : (eSec e).dom) (hx : x.1 ∈ (vSec (T.src e)).dom),
    F.src ((eSec e).toFun x) = (vSec (T.src e)).toFun ⟨x.1, hx⟩
  /-- Terminus compatibility: `F.tgt ((eSec e).toFun x) = (vSec (T.tgt e)).toFun ⟨x.1, hx⟩`. -/
  eSec_tgt : ∀ (e : T.E) (x : (eSec e).dom) (hx : x.1 ∈ (vSec (T.tgt e)).dom),
    F.tgt ((eSec e).toFun x) = (vSec (T.tgt e)).toFun ⟨x.1, hx⟩
  /-- Parent-to-child domain monotonicity along positive darts: `dom(σ_{tgt e}) ⊆ dom(σ_{src e})`.
  -/
  dom_sub_of_mem_orient : ∀ {e : T.E}, e ∈ orient → (vSec (T.tgt e)).dom ⊆ (vSec (T.src e)).dom
  /-- Every reduced path from `root` uses only darts in `orient`. -/
  orient_of_mem_darts_from_root : ∀ {w : T.V} {p : T.Path root w},
    SerreGraph.Path.IsReduced T p → ∀ d ∈ SerreGraph.Path.darts T p, d ∈ orient
  /-- Pairwise disjointness of the `G`-saturations of `(vSec v).range`. -/
  pairwise_disjoint_vSat : Pairwise fun v w : T.V ↦
    Disjoint (M.vertexAction.saturation (vSec v).range)
      (M.vertexAction.saturation (vSec w).range)
  /-- The `G`-saturations of `(vSec v).range` (`v : T.V`) cover `F.V`. -/
  iUnion_vSat_eq_univ : (⋃ v : T.V, M.vertexAction.saturation (vSec v).range) = Set.univ

namespace ConcreteTreeOfReps
variable {G : Type u} [Groupoid.{v} G] {F : SerreGraph.{w, x}}
  {M : GroupoidGraphAction G F} (c : ConcreteTreeOfReps M)

private lemma mem_vSec_src {e : c.T.E} {a : G} (ha : a ∈ (c.eSec e).dom) :
    a ∈ (c.vSec (c.T.src e)).dom := (c.eSec_dom e ▸ ha).1

private lemma mem_vSec_tgt {e : c.T.E} {a : G} (ha : a ∈ (c.eSec e).dom) :
    a ∈ (c.vSec (c.T.tgt e)).dom := (c.eSec_dom e ▸ ha).2

private lemma tgt_orbitRel_of_smulE {e₁ e₂ : F.E}
    {g : M.vertexAction.momentum (F.src e₁) ⟶ M.vertexAction.momentum (F.src e₂)}
    (hg : M.smulE g e₁ rfl = e₂) : M.vertexAction.orbitRel.r (F.tgt e₁) (F.tgt e₂) :=
  M.mkQuotientV_eq_iff.mp (congrArg M.quotientTgt (M.mkQuotientE_eq_iff.mpr ⟨g, hg⟩))

private lemma vSat_eq_of_orbit {v₁ v₂ : c.T.V} {x₁ : (c.vSec v₁).dom} {x₂ : (c.vSec v₂).dom}
    (horb : M.vertexAction.orbitRel.r ((c.vSec v₁).toFun x₁) ((c.vSec v₂).toFun x₂)) :
    v₁ = v₂ := by_contra fun hne ↦
  Set.disjoint_left.mp (c.pairwise_disjoint_vSat hne)
    (M.vertexAction.subset_saturation _ ⟨_, rfl⟩)
    ⟨_, ⟨_, rfl⟩, M.vertexAction.orbitRel.symm horb⟩

/-- Distinct darts of `c.T` have disjoint edge saturations `(c.eSec e).range`, since their endpoints
have distinct vertex saturations and `c.T` is acyclic. -/
theorem pairwise_disjoint_eSat :
    Pairwise fun e₁ e₂ : c.T.E ↦
      Disjoint (M.edgeSaturation (c.eSec e₁).range) (M.edgeSaturation (c.eSec e₂).range) := by
  intro e₁ e₂ hne; rw [Set.disjoint_left]
  rintro ε ⟨_, ⟨x₁, rfl⟩, g₁, hg₁⟩ ⟨_, ⟨x₂, rfl⟩, g₂, hg₂⟩
  have hsrc : c.T.src e₁ = c.T.src e₂ := c.vSat_eq_of_orbit (by
    rw [← c.eSec_src e₁ x₁ (c.mem_vSec_src x₁.2), ← c.eSec_src e₂ x₂ (c.mem_vSec_src x₂.2)]
    exact M.vertexAction.orbitRel.trans
      ⟨g₁, (M.src_smulE g₁ _ rfl).symm.trans (congrArg F.src hg₁)⟩
      (M.vertexAction.orbitRel.symm ⟨g₂, (M.src_smulE g₂ _ rfl).symm.trans (congrArg F.src hg₂)⟩))
  have htgt : c.T.tgt e₁ = c.T.tgt e₂ := c.vSat_eq_of_orbit (by
    rw [← c.eSec_tgt e₁ x₁ (c.mem_vSec_tgt x₁.2), ← c.eSec_tgt e₂ x₂ (c.mem_vSec_tgt x₂.2)]
    exact M.vertexAction.orbitRel.trans (tgt_orbitRel_of_smulE hg₁)
      (M.vertexAction.orbitRel.symm (tgt_orbitRel_of_smulE hg₂)))
  exact hne (eq_of_src_tgt_eq_of_isAcyclic c.hT.isAcyclic hsrc htgt)

private lemma edgeSectionStabilizer_eq_rev (e : c.T.E) :
    M.edgeSectionStabilizer (c.eSec (c.T.rev e)) = M.edgeSectionStabilizer (c.eSec e) :=
  edgeSectionStabilizer_eq_of_rev
    (by rw [c.eSec_dom, c.eSec_dom, c.T.src_rev, c.T.tgt_rev, Set.inter_comm])
    fun a h₁ h₂ ↦ c.eSec_rev e ⟨a, h₁⟩ h₂

/-- Canonical `Subgroupoid G` associated to a geometric edge `y : c.T.GeomEdge`, defined by
lifting `e ↦ M.edgeSectionStabilizer (c.eSec e)` via `eSec_rev`. -/
def geomEdgeSubgroupoid (y : c.T.GeomEdge) : Subgroupoid G :=
  SerreGraph.GeomEdge.lift c.T (fun e ↦ M.edgeSectionStabilizer (c.eSec e))
    c.edgeSectionStabilizer_eq_rev y

@[simp] theorem geomEdgeSubgroupoid_toGeomEdge (e : c.T.E) :
    c.geomEdgeSubgroupoid (c.T.toGeomEdge e) = M.edgeSectionStabilizer (c.eSec e) :=
  SerreGraph.GeomEdge.lift_toGeomEdge c.T
    (fun e ↦ M.edgeSectionStabilizer (c.eSec e)) c.edgeSectionStabilizer_eq_rev e

private lemma edgeStabilizer_le_tgt (e : c.T.E) :
    c.geomEdgeSubgroupoid (c.T.toGeomEdge e) ≤
      M.vertexAction.sectionStabilizer (c.vSec (c.T.tgt e)) := by
  rw [c.geomEdgeSubgroupoid_toGeomEdge, Subgroupoid.le_iff]
  rintro a b g ⟨ha, hb, hsm⟩
  refine ⟨c.mem_vSec_tgt ha, c.mem_vSec_tgt hb, ?_⟩
  exact ((M.vertexAction.smul_congr rfl rfl (by simp) (c.eSec_tgt e ⟨a, ha⟩ _).symm _ _).trans
    (M.tgt_smulE g _ _).symm).trans ((congrArg F.tgt hsm).trans (c.eSec_tgt e ⟨b, hb⟩ _))

/-- The concrete tree of groupoids `GraphOfGroupoids.{0, 0, u, v, u, v} c.T` built from `c`,
with vertex groupoids `Stab_G(vSec v)` and edge groupoids `Stab_G(eSec e)`. -/
def toGraphOfGroupoids : GraphOfGroupoids.{0, 0, u, v, u, v} c.T where
  vertexGroupoid v := (M.vertexAction.sectionStabilizer (c.vSec v)).objs
  edgeGroupoid y := (c.geomEdgeSubgroupoid y).objs
  α e := Subgroupoid.inclusion (c.edgeStabilizer_le_tgt e)
  α_totalMap_injective _ := (totalMap_injective_iff_obj_injective_and_faithful _).mpr
    ⟨Subgroupoid.inclusion_inj_on_objects _, ⟨fun h ↦ Subgroupoid.inclusion_faithful _ _ _ h⟩⟩

private lemma αSrc_obj_val (e : c.T.E)
    (z : c.toGraphOfGroupoids.edgeGroupoid (c.T.toGeomEdge e)) :
    ((c.toGraphOfGroupoids.αSrc e).obj z).1 = z.1 := by
  have hcV : ∀ {u v : c.T.V} (h : u = v) (w : c.toGraphOfGroupoids.vertexGroupoid u),
      (Equiv.cast (congrArg c.toGraphOfGroupoids.vertexGroupoid h) w).1 = w.1 := by
    rintro u _ rfl _; rfl
  have hcE : ∀ {y₁ y₂ : c.T.GeomEdge} (h : y₁ = y₂)
      (w : c.toGraphOfGroupoids.edgeGroupoid y₁),
      (Equiv.cast (congrArg c.toGraphOfGroupoids.edgeGroupoid h) w).1 = w.1 := by
    rintro y _ rfl _; rfl
  rw [GraphOfGroupoids.αSrc_obj, hcV (c.T.tgt_rev e)]; exact hcE (c.T.toGeomEdge_rev e).symm z

private lemma forestDart_val_mem_eSec_dom
    (d : (c.toGraphOfGroupoids.toGraphOfPartialIsos.forest c.hT).E) :
    (d.2.choose_spec.choose).1 ∈ (c.eSec d.2.choose).dom := by
  obtain ⟨⟨z, hzx⟩, -, -⟩ := d.2.choose_spec.choose_spec
  have hz : z.1 ∈ (c.eSec d.2.choose).dom := by
    have h1 : (c.geomEdgeSubgroupoid (c.T.toGeomEdge d.2.choose)).objs =
        (c.eSec d.2.choose).dom := by
      rw [c.geomEdgeSubgroupoid_toGeomEdge, M.edgeSectionStabilizer_objs]
    exact h1 ▸ z.2
  exact (hzx ▸ (c.αSrc_obj_val d.2.choose z).symm) ▸ hz

private lemma partialSection_eSec_congr {e₁ e₂ : c.T.E} (he : e₁ = e₂)
    {a₁ a₂ : G} (ha₁ : a₁ ∈ (c.eSec e₁).dom) (ha₂ : a₂ ∈ (c.eSec e₂).dom) (ha : a₁ = a₂) :
    (c.eSec e₁).toFun ⟨a₁, ha₁⟩ = (c.eSec e₂).toFun ⟨a₂, ha₂⟩ := by subst he ha; rfl

private lemma edgeIso_toEquiv_fst_val (e : c.T.E)
    (x : (c.toGraphOfGroupoids.toGraphOfPartialIsos.edgeIso e).dom) :
    ((c.toGraphOfGroupoids.toGraphOfPartialIsos.edgeIso e).toEquiv x).1.1 = x.1.1 := by
  obtain ⟨z, hzx⟩ := x.2
  let eSrc := Equiv.ofInjective (c.toGraphOfGroupoids.αSrc e).obj
    (c.toGraphOfGroupoids.αSrc_obj_injective e)
  have hval : ((c.toGraphOfGroupoids.toGraphOfPartialIsos.edgeIso e).toEquiv x).1 =
      (c.toGraphOfGroupoids.α e).obj z := by
    change (Equiv.ofInjective (c.toGraphOfGroupoids.α e).obj
      (c.toGraphOfGroupoids.α_obj_injective e) (eSrc.symm x)).1 = _
    rw [eSrc.symm_apply_eq.mpr (Subtype.ext hzx.symm)]; rfl
  rw [hval, ← hzx]; exact (c.αSrc_obj_val e z).symm

private noncomputable def toTreeOfRepsHom :
    (c.toGraphOfGroupoids.toGraphOfPartialIsos.forest c.hT).Hom F where
  mapV u := (c.vSec u.1).toFun ⟨u.2.1, (M.vertexAction.sectionStabilizer_objs _ ▸ u.2.2)⟩
  mapE d := (c.eSec d.2.choose).toFun ⟨(d.2.choose_spec.choose).1, c.forestDart_val_mem_eSec_dom d⟩
  map_src d := by
    obtain ⟨_, hd2, -⟩ := d.2.choose_spec.choose_spec
    have hx' := c.forestDart_val_mem_eSec_dom d
    rw [c.eSec_src d.2.choose ⟨_, hx'⟩ (c.mem_vSec_src hx')]
    have hsrc : (c.toGraphOfGroupoids.toGraphOfPartialIsos.forest c.hT).src d =
        ⟨c.T.src d.2.choose, d.2.choose_spec.choose⟩ := hd2
    rw [hsrc]
  map_rev d := by
    let P := c.toGraphOfGroupoids.toGraphOfPartialIsos
    let e := d.2.choose; let x := d.2.choose_spec.choose
    obtain ⟨hx, hd2, hd1⟩ := d.2.choose_spec.choose_spec
    let d' := (P.forest c.hT).rev d; let e' := d'.2.choose; let x' := d'.2.choose_spec.choose
    obtain ⟨_, hd'2, hd'1⟩ := d'.2.choose_spec.choose_spec
    have he' : e' = c.T.rev e := eq_of_src_tgt_eq_of_isAcyclic c.hT.isAcyclic
      (by rw [c.T.src_rev]; exact congrArg Sigma.fst (hd'2.symm.trans hd1))
      (by rw [c.T.tgt_rev]; exact congrArg Sigma.fst (hd'1.symm.trans hd2))
    have hx' : x'.1 = x.1 :=
      (congrArg (fun u : P.TotalV ↦ u.2.1) (hd'2.symm.trans hd1)).trans
        (c.edgeIso_toEquiv_fst_val e ⟨x, hx⟩)
    change (c.eSec e').toFun ⟨x'.1, c.forestDart_val_mem_eSec_dom d'⟩ =
      F.rev ((c.eSec e).toFun ⟨x.1, c.forestDart_val_mem_eSec_dom d⟩)
    rw [c.partialSection_eSec_congr he' (c.forestDart_val_mem_eSec_dom d') _ hx']
    exact (c.eSec_rev e ⟨x.1, c.forestDart_val_mem_eSec_dom d⟩
      (hx' ▸ he' ▸ c.forestDart_val_mem_eSec_dom d')).symm

private lemma toTreeOfRepsRep_vertexRep (v : c.T.V) :
    ({ toHom := c.toTreeOfRepsHom } :
      c.toGraphOfGroupoids.toGraphOfPartialIsos.Representation c.hT F).vertexRep v =
      (c.vSec v).range :=
  Set.ext fun _ ↦ ⟨fun ⟨_, h⟩ ↦ ⟨_, h⟩,
    fun ⟨x, h⟩ ↦ ⟨⟨x.1, (M.vertexAction.sectionStabilizer_objs _).symm ▸ x.2⟩, h⟩⟩

private lemma toTreeOfRepsRep_edgeRep (e : c.T.E) :
    ({ toHom := c.toTreeOfRepsHom } :
      c.toGraphOfGroupoids.toGraphOfPartialIsos.Representation c.hT F).edgeRep e =
      (c.eSec e).range := by
  let P := c.toGraphOfGroupoids.toGraphOfPartialIsos
  let R : P.Representation c.hT F := { toHom := c.toTreeOfRepsHom }
  change R.edgeRep e = (c.eSec e).range; ext ε; constructor
  · rintro ⟨⟨d, rfl⟩, ⟨x, hxs⟩, ⟨y, hyt⟩⟩
    rw [c.toTreeOfRepsHom.map_src] at hxs; rw [SerreGraph.Hom.map_tgt] at hyt
    obtain ⟨_, hd2, hd1⟩ := d.2.choose_spec.choose_spec
    have hv_eq : ∀ {v₁ v₂ : c.T.V} {x₁ : P.TotalV} {x₂ : P.vertexSet v₂},
        x₁.1 = v₁ → R.toHom.mapV x₁ = R.toHom.mapV ⟨v₂, x₂⟩ → v₁ = v₂ := by
      rintro v₁ v₂ ⟨u, xu⟩ x₂ rfl heq
      have h1 : M.vertexAction.orbitRel.r (R.toHom.mapV ⟨u, xu⟩) (R.toHom.mapV ⟨v₂, x₂⟩) := by
        rw [heq]
      exact c.vSat_eq_of_orbit h1
    have he'_eq := eq_of_src_tgt_eq_of_isAcyclic c.hT.isAcyclic
      (hv_eq (congrArg Sigma.fst hd2) hxs.symm) (hv_eq (congrArg Sigma.fst hd1) hyt.symm)
    have hval : R.toHom.mapE d =
        (c.eSec e).toFun ⟨(d.2.choose_spec.choose).1, he'_eq ▸ c.forestDart_val_mem_eSec_dom d⟩ :=
      c.partialSection_eSec_congr he'_eq (c.forestDart_val_mem_eSec_dom d) _ rfl
    rw [hval]; exact ⟨_, rfl⟩
  · rintro ⟨x, rfl⟩
    let z : c.toGraphOfGroupoids.edgeGroupoid (c.T.toGeomEdge e) :=
      ⟨x.1, by rw [c.geomEdgeSubgroupoid_toGeomEdge, M.edgeSectionStabilizer_objs]; exact x.2⟩
    let d := P.forestDart c.hT e ⟨(c.toGraphOfGroupoids.αSrc e).obj z, ⟨z, rfl⟩⟩
    obtain ⟨_, hd2, hd1⟩ := d.2.choose_spec.choose_spec
    have hval : R.toHom.mapE d = (c.eSec e).toFun x := c.partialSection_eSec_congr
      (eq_of_src_tgt_eq_of_isAcyclic c.hT.isAcyclic
        (congrArg Sigma.fst hd2).symm (congrArg Sigma.fst hd1).symm)
      (c.forestDart_val_mem_eSec_dom d) x.2
      ((congrArg (fun w : P.TotalV ↦ w.2.1) hd2.symm).trans (c.αSrc_obj_val e z))
    rw [← hval]; exact R.mapE_forestDart_mem_edgeRep e _

private lemma toTreeOfRepsRep_isSectionRep :
    ({ toHom := c.toTreeOfRepsHom } :
      c.toGraphOfGroupoids.toGraphOfPartialIsos.Representation c.hT F).IsSectionRep M where
  injOn_vertex v _ h₁ _ h₂ hmom := (c.vSec v).eq_of_mem_range_of_proj_eq
    (c.toTreeOfRepsRep_vertexRep v ▸ h₁) (c.toTreeOfRepsRep_vertexRep v ▸ h₂) hmom
  injOn_edge e _ h₁ _ h₂ hmom := (c.eSec e).eq_of_mem_range_of_proj_eq
    (c.toTreeOfRepsRep_edgeRep e ▸ h₁) (c.toTreeOfRepsRep_edgeRep e ▸ h₂) hmom

private lemma toGraphOfGroupoids_isRooted :
    c.toGraphOfGroupoids.toGraphOfPartialIsos.IsRooted c.root := by
  let P := c.toGraphOfGroupoids.toGraphOfPartialIsos
  have hmem_rev : ∀ (e : c.T.E), e ∈ c.orient → ∀ z : P.vertexSet (c.T.tgt e),
      z ∈ (P.edgeIso (c.T.rev e)).dom := fun e he z ↦ by
    have hz : z.1 ∈ (c.vSec (c.T.tgt e)).dom := (M.vertexAction.sectionStabilizer_objs _ ▸ z.2)
    have hzg : z.1 ∈ (c.geomEdgeSubgroupoid (c.T.toGeomEdge (c.T.rev e))).objs := by
      rw [c.geomEdgeSubgroupoid_toGeomEdge, M.edgeSectionStabilizer_objs, c.eSec_dom, c.T.src_rev,
        c.T.tgt_rev]; exact ⟨hz, c.dom_sub_of_mem_orient he hz⟩
    exact ⟨⟨z.1, hzg⟩, Subtype.ext (c.αSrc_obj_val (c.T.rev e) ⟨z.1, hzg⟩)⟩
  have hmem_path : ∀ {v : c.T.V} (q : c.T.Path c.root v), SerreGraph.Path.IsReduced c.T q →
      (∀ d ∈ SerreGraph.Path.darts c.T q, d ∈ c.orient) →
      ∀ z : P.vertexSet v, z ∈ (P.pathIso q.reverse).dom := by
    intro v q; induction q with
    | nil => intro _ _ _; trivial
    | @cons b d q f ih =>
      intro hq hdir z; obtain ⟨f0, rfl, rfl⟩ := f
      have hz_rev : z ∈ (P.dartIso (Quiver.reverse
          (⟨f0, rfl, rfl⟩ : @Quiver.Hom c.T.V c.T.toQuiver (c.T.src f0) (c.T.tgt f0)))).dom := by
        rw [P.dartIso_reverse]; change z ∈ (P.dartIso ⟨f0, rfl, rfl⟩).cod
        rw [P.dartIso_mk_rfl, ← P.dom_rev f0]; exact hmem_rev f0 (hdir f0 (by simp)) z
      change z ∈ (P.pathIso ((Quiver.Hom.toPath (Quiver.reverse _)).comp q.reverse)).dom
      rw [P.pathIso_comp, P.pathIso_toPath]
      exact ⟨hz_rev, ih (hq.of_cons c.T) (fun e he ↦ hdir e (by simp [he])) _⟩
  rintro ⟨v, x⟩; obtain ⟨q, hq, _⟩ := c.hT.existsUnique_isReduced c.root v
  have hx_dom := hmem_path q hq (c.orient_of_mem_darts_from_root hq) x
  have hy₀_rel := P.equivSetoid.symm (P.equivSetoid_of_path q.reverse hx_dom rfl)
  exact ⟨((P.pathIso q.reverse).toEquiv ⟨x, hx_dom⟩).1, hy₀_rel, fun y hy ↦
    (P.equivSetoid_same_vertex_iff c.hT.isAcyclic y _).mp
      (P.equivSetoid.trans (P.equivSetoid.symm hy) hy₀_rel)⟩

private def subgroupoidIsoOfEq {K₁ K₂ : Subgroupoid G} (h : K₁ = K₂) :
    GroupoidIso K₁.objs K₂.objs where
  toFunctor := Subgroupoid.inclusion (le_of_eq h)
  invFunctor := Subgroupoid.inclusion (le_of_eq h.symm)
  left_inv := by rw [← Subgroupoid.inclusion_trans, Subgroupoid.inclusion_refl]
  right_inv := by rw [← Subgroupoid.inclusion_trans, Subgroupoid.inclusion_refl]

private lemma stabilizer_eq_induced_subgroupoid {Y : Type*} (π : Y → G)
    (smul : ∀ {a b : G}, (a ⟶ b) → ∀ y : Y, π y = a → Y)
    (hmom : ∀ {a b : G} (g : a ⟶ b) (y : Y) (hy : π y = a), π (smul g y hy) = b)
    (hcong : ∀ {a b : G} (g : a ⟶ b) {y₁ y₂ : Y}, y₁ = y₂ →
      ∀ (h₁ : π y₁ = a) (h₂ : π y₂ = a), smul g y₁ h₁ = smul g y₂ h₂)
    (σ : PartialSection π) (rep : Set Y) (hrep : rep = σ.range) (S K : Subgroupoid G)
    (hS : ∀ {a b : G} (g : a ⟶ b), g ∈ S.arrows a b ↔
      ∃ (ha : a ∈ σ.dom) (hb : b ∈ σ.dom), smul g (σ.toFun ⟨a, ha⟩) (σ.proj_apply ⟨a, ha⟩) =
        σ.toFun ⟨b, hb⟩)
    (hK : ∀ {a b : G} (g : a ⟶ b), g ∈ K.arrows a b ↔
      ∃ v ∈ rep, ∃ h : π v = a, smul g v h ∈ rep) : S = K := by
  apply le_antisymm <;> rw [Subgroupoid.le_iff] <;> intro a b g hg
  · rw [hK]; obtain ⟨ha, hb, hsm⟩ := (hS g).mp hg
    exact ⟨σ.toFun ⟨a, ha⟩, hrep ▸ ⟨⟨a, ha⟩, rfl⟩, σ.proj_apply ⟨a, ha⟩,
      hsm ▸ hrep ▸ ⟨⟨b, hb⟩, rfl⟩⟩
  · rw [hS]; obtain ⟨_, hν, hνm, hsm⟩ := (hK g).mp hg; rw [hrep] at hν hsm
    obtain ⟨xa, rfl⟩ := hν; obtain ⟨xb, hxb⟩ := hsm
    have ha_eq : a = xa.1 := hνm.symm.trans (σ.proj_apply xa)
    have hb_eq : b = xb.1 := (hxb ▸ hmom g _ hνm).symm.trans (σ.proj_apply xb)
    refine ⟨ha_eq ▸ xa.2, hb_eq ▸ xb.2, ?_⟩
    have hxb' : σ.toFun ⟨b, hb_eq ▸ xb.2⟩ = σ.toFun xb := congrArg σ.toFun (Subtype.ext hb_eq)
    exact (hcong g (congrArg σ.toFun (Subtype.ext ha_eq)) _ _).trans (hxb.symm.trans hxb'.symm)

/-- Build a `TreeOfRepresentatives c.toGraphOfGroupoids c.hT M` from `c : ConcreteTreeOfReps M`.
-/
noncomputable def toTreeOfRepresentatives :
    TreeOfRepresentatives c.toGraphOfGroupoids c.hT M :=
  let P := c.toGraphOfGroupoids.toGraphOfPartialIsos
  let R : P.Representation c.hT F := { toHom := c.toTreeOfRepsHom }
  let hSec : R.IsSectionRep M := c.toTreeOfRepsRep_isSectionRep
  have hv_eq : ∀ v : c.T.V,
      M.vertexAction.sectionStabilizer (c.vSec v) = R.inducedVertexSubgroupoid M hSec v :=
    fun v ↦ stabilizer_eq_induced_subgroupoid M.vertexAction.momentum
      (fun g y h ↦ M.vertexAction.smul g y h) (fun g y h ↦ M.vertexAction.momentum_smul g y h)
      (fun g _ _ hy h₁ h₂ ↦ M.vertexAction.smul_congr rfl rfl (by simp) hy h₁ h₂)
      (c.vSec v) (R.vertexRep v) (c.toTreeOfRepsRep_vertexRep v) _ _ (fun _ ↦ Iff.rfl)
      (fun _ ↦ Iff.rfl)
  have he_eq : ∀ e : c.T.E,
      c.geomEdgeSubgroupoid (c.T.toGeomEdge e) = R.inducedEdgeSubgroupoid M hSec e := fun e ↦
    (c.geomEdgeSubgroupoid_toGeomEdge e).trans <|
      stabilizer_eq_induced_subgroupoid M.momentumE (fun g y h ↦ M.smulE g y h)
        (fun g y h ↦ M.momentum_smulE g y h)
        (fun g _ _ hy h₁ h₂ ↦ M.smulE_congr rfl rfl (by simp) hy h₁ h₂)
        (c.eSec e) (R.edgeRep e) (c.toTreeOfRepsRep_edgeRep e) _ _ (fun _ ↦ Iff.rfl)
        (fun _ ↦ Iff.rfl)
  { rep := R, isSectionRep := hSec,
    vertexIso := fun v ↦ subgroupoidIsoOfEq (hv_eq v),
    edgeIso := fun e ↦ subgroupoidIsoOfEq (he_eq e),
    comm := fun e ↦ by
      change Subgroupoid.inclusion (c.edgeStabilizer_le_tgt e) ⋙
          Subgroupoid.inclusion (le_of_eq (hv_eq (c.T.tgt e))) =
        Subgroupoid.inclusion (le_of_eq (he_eq e)) ⋙
          Subgroupoid.inclusion (R.inducedEdgeSubgroupoid_le_tgt M hSec e)
      rw [← Subgroupoid.inclusion_trans, ← Subgroupoid.inclusion_trans]
    root := c.root, isRooted := c.toGraphOfGroupoids_isRooted,
    pairwise_disjoint_vertexSaturation := fun v w hne ↦ by
      change Disjoint (M.vertexAction.saturation (R.vertexRep v))
        (M.vertexAction.saturation (R.vertexRep w))
      rw [c.toTreeOfRepsRep_vertexRep v, c.toTreeOfRepsRep_vertexRep w]
      exact c.pairwise_disjoint_vSat hne
    iUnion_vertexSaturation_eq_univ := by
      change (⋃ v : c.T.V, M.vertexAction.saturation (R.vertexRep v)) = Set.univ
      simp_rw [show ∀ v : c.T.V, R.vertexRep v = (c.vSec v).range from
        c.toTreeOfRepsRep_vertexRep]
      exact c.iUnion_vSat_eq_univ }

@[simp] theorem toTreeOfRepresentatives_root : c.toTreeOfRepresentatives.root = c.root := by
  unfold toTreeOfRepresentatives; rfl

@[simp] theorem toTreeOfRepresentatives_vertexRep (v : c.T.V) :
    c.toTreeOfRepresentatives.rep.vertexRep v = (c.vSec v).range := by
  change ({ toHom := c.toTreeOfRepsHom } :
    c.toGraphOfGroupoids.toGraphOfPartialIsos.Representation c.hT F).vertexRep v = (c.vSec v).range
  exact c.toTreeOfRepsRep_vertexRep v

@[simp] theorem toTreeOfRepresentatives_edgeRep (e : c.T.E) :
    c.toTreeOfRepresentatives.rep.edgeRep e = (c.eSec e).range := by
  change ({ toHom := c.toTreeOfRepsHom } :
    c.toGraphOfGroupoids.toGraphOfPartialIsos.Representation c.hT F).edgeRep e = (c.eSec e).range
  exact c.toTreeOfRepsRep_edgeRep e

/-- The momentum image of the root vertex representation equals `Set.univ`. -/
theorem image_momentum_root_eq_univ :
    M.vertexAction.momentum '' (c.toTreeOfRepresentatives.rep.vertexRep c.root) = Set.univ := by
  rw [c.toTreeOfRepresentatives_vertexRep c.root, PartialSection.image_proj_range, c.vSec_root_dom]

end ConcreteTreeOfReps
end ConcreteTreeOfReps

/-! ### Parent Tree on `ℕ` and Proposition `prop:arboretumrep` -/

section ParentTreeConstruction

private abbrev activeParentTree : SerreGraph.{0, 0} where
  V := ℕ; E := {e : ℕ × Bool // 1 ≤ e.1}
  src e := if e.1.2 then e.1.1 else parentIdx (e.1.1 - 1)
  rev e := ⟨(e.1.1, !e.1.2), e.2⟩
  rev_rev e := Subtype.ext (by rcases e with ⟨⟨_, b⟩, _⟩; cases b <;> rfl)
  rev_ne e h := by
    have h2 := congrArg (fun d : {e : ℕ × Bool // 1 ≤ e.1} ↦ d.1.2) h
    cases e.1.2 <;> simp at h2

private lemma activeParentTree_isOrientation :
    activeParentTree.IsOrientation {e : activeParentTree.E | e.1.2 = false} := by
  rw [SerreGraph.isOrientation_iff]; rintro ⟨⟨_, b⟩, _⟩; cases b <;> simp [activeParentTree]

private lemma activeParentTree_path_to_zero (n : ℕ) :
    ∃ p : activeParentTree.Path 0 n,
      ∀ d ∈ SerreGraph.Path.darts activeParentTree p, d.1.2 = false := by
  let _ := activeParentTree.toQuiver
  induction n using Nat.strong_induction_on with
  | ind n ih => cases n with
    | zero => refine ⟨Quiver.Path.nil, fun d hd ↦ by rw [SerreGraph.Path.darts_nil] at hd; cases hd⟩
    | succ m =>
      obtain ⟨p, hp⟩ := ih (parentIdx m) (Nat.lt_succ_of_le (parentIdx_le m))
      let d : activeParentTree.E := ⟨(m + 1, false), Nat.succ_pos m⟩
      refine ⟨p.cons ⟨d, rfl, rfl⟩, fun f hf ↦ ?_⟩
      change f ∈ SerreGraph.Path.darts activeParentTree (p.cons (⟨d, rfl, rfl⟩ :
        Quiver.Hom (parentIdx m) (m + 1))) at hf
      rw [SerreGraph.Path.darts_cons, List.mem_append, List.mem_singleton] at hf
      exact hf.elim (hp f) (fun h ↦ h ▸ rfl)

private lemma activeParentTree_isTree : activeParentTree.IsTree := by
  let _ := activeParentTree.toQuiver; let _ := activeParentTree.toQuiverHasInvolutiveReverse
  have hedge : ∀ (e : activeParentTree.E),
      (e.1.2 = false → activeParentTree.tgt e = e.1.1 ∧ activeParentTree.src e < e.1.1) ∧
      (e.1.2 = true → activeParentTree.src e = e.1.1 ∧ activeParentTree.tgt e < e.1.1) := by
    rintro ⟨⟨n, b⟩, hn⟩; obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    have hlt := Nat.lt_succ_of_le (parentIdx_le m)
    cases b <;> simp [activeParentTree, SerreGraph.tgt_def, hlt]
  have hdarts_tc : ∀ {a b : ℕ} (p : activeParentTree.Path a b),
      (SerreGraph.Path.darts activeParentTree p).IsChain
        (fun x y ↦ activeParentTree.tgt x = activeParentTree.src y) := by
    intro a b p; induction p with
    | nil => rw [SerreGraph.Path.darts_nil]; exact List.isChain_nil
    | @cons b c q f ih =>
      rw [SerreGraph.Path.darts_cons, List.isChain_iff_getElem]
      intro i hi; simp only [List.length_append, List.length_singleton] at hi
      by_cases hiq : i + 1 < (SerreGraph.Path.darts activeParentTree q).length
      · rw [List.getElem_append_left (Nat.lt_of_succ_lt hiq), List.getElem_append_left hiq]
        exact (List.isChain_iff_getElem.mp ih) i hiq
      · have hi_eq : i + 1 = (SerreGraph.Path.darts activeParentTree q).length := by omega
        have hlt_q : i < (SerreGraph.Path.darts activeParentTree q).length := by omega
        rw [List.getElem_append_left hlt_q, List.getElem_append_right (Nat.le_of_eq hi_eq.symm)]
        simp only [hi_eq, Nat.sub_self, List.getElem_singleton]
        have hmem : (SerreGraph.Path.darts activeParentTree q)[i] ∈
            (SerreGraph.Path.darts activeParentTree q).getLast? := by
          rw [List.getLast?_eq_some_getLast (List.ne_nil_of_length_pos (by omega)),
            List.getLast_eq_getElem]
          simp only [Option.mem_def, Option.some.injEq]; congr 1; omega
        exact (SerreGraph.Path.tgt_eq_of_mem_getLast?_darts
          activeParentTree q hmem).trans f.2.1.symm
  have hcyc : ∀ (n : ℕ) (l : List activeParentTree.E) (hl_ne : l ≠ []), l.length = n →
      (∀ (i : ℕ) (hi : i + 1 < l.length),
        activeParentTree.tgt l[i] = activeParentTree.src l[i + 1] ∧
        l[i + 1] ≠ activeParentTree.rev l[i]) →
      activeParentTree.tgt (l.getLast hl_ne) = activeParentTree.src (l.head hl_ne) → False := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro l hl_ne hn hch hloop
      by_cases hwrap : l.head hl_ne = activeParentTree.rev (l.getLast hl_ne)
      · rcases l with _ | ⟨a, m⟩
        · exact hl_ne rfl
        · rcases eq_or_ne m [] with rfl | hm_ne
          · exact activeParentTree.rev_ne a hwrap.symm
          · let mid := m.dropLast; let b := m.getLast hm_ne
            have hm_eq : m = mid ++ [b] := (List.dropLast_append_getLast hm_ne).symm
            have hch' : ∀ (i : ℕ) (hi : i + 1 < (a :: (mid ++ [b])).length),
                activeParentTree.tgt (a :: (mid ++ [b]))[i] =
                  activeParentTree.src (a :: (mid ++ [b]))[i + 1] ∧
                (a :: (mid ++ [b]))[i + 1] ≠ activeParentTree.rev (a :: (mid ++ [b]))[i] := by
              simpa [← hm_eq] using hch
            have ha_rev : a = activeParentTree.rev b := by simpa [hm_eq] using hwrap
            have hmid_ch : ∀ (i : ℕ) (hi : i + 1 < mid.length),
                activeParentTree.tgt mid[i] = activeParentTree.src mid[i + 1] ∧
                mid[i + 1] ≠ activeParentTree.rev mid[i] := fun i hi ↦ by
              have h1 := hch' (i + 1) (by simp; omega)
              rw [List.getElem_cons_succ, List.getElem_cons_succ,
                List.getElem_append_left (Nat.lt_of_succ_lt hi), List.getElem_append_left hi] at h1
              exact h1
            rcases eq_or_ne mid [] with hmid | hmid_ne
            · have h1 := hch' 0 (by simp [hmid])
              simp only [hmid, List.nil_append, List.getElem_cons_zero,
                List.getElem_cons_succ] at h1
              exact h1.2 ((congrArg activeParentTree.rev ha_rev).trans
                (activeParentTree.rev_rev b)).symm
            · have hmid_pos : 0 < mid.length := List.length_pos_of_ne_nil hmid_ne
              have h0 := hch' 0 (by simp)
              have hlast := hch' mid.length (by simp)
              rw [List.getElem_cons_zero, List.getElem_cons_succ,
                List.getElem_append_left hmid_pos] at h0
              have hmid_idx : mid.length = (mid.length - 1) + 1 := by omega
              have hlast1 : (a :: (mid ++ [b]))[mid.length]'(by simp) = mid[mid.length - 1] := by
                calc (a :: (mid ++ [b]))[mid.length]
                    = (a :: (mid ++ [b]))[(mid.length - 1) + 1] := by congr 1
                  _ = (mid ++ [b])[mid.length - 1] := List.getElem_cons_succ ..
                  _ = mid[mid.length - 1] :=
                      List.getElem_append_left (Nat.sub_lt hmid_pos Nat.one_pos)
              have hlast2 : (a :: (mid ++ [b]))[mid.length + 1]'(by simp) = b := by
                rw [List.getElem_cons_succ, List.getElem_append_right (le_refl _)]
                simp
              rw [hlast1, hlast2] at hlast
              have hloop_mid : activeParentTree.tgt (mid.getLast hmid_ne) =
                  activeParentTree.src (mid.head hmid_ne) := by
                rw [List.getLast_eq_getElem, List.head_eq_getElem, hlast.1, ← h0.1, ha_rev,
                  activeParentTree.tgt_rev]
              exact ih mid.length (by rw [← hn]; simp [hm_eq]) mid hmid_ne rfl hmid_ch hloop_mid
      · have hex : ∃ i : Fin l.length, ∀ j : Fin l.length, l[j].1.1 ≤ l[i].1.1 := by
          let _ : Nonempty (Fin l.length) := ⟨⟨0, List.length_pos_of_ne_nil hl_ne⟩⟩
          obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun k : Fin l.length ↦ l[k].1.1)
            Finset.univ_nonempty
          exact ⟨i, fun j ↦ hi j (Finset.mem_univ j)⟩
        obtain ⟨⟨i, hi_len⟩, hmax⟩ := hex
        let M := l[i].1.1
        have hnext : ∀ {a b : activeParentTree.E}, a.1.1 = M → b.1.1 ≤ M →
            activeParentTree.tgt a = activeParentTree.src b → b ≠ activeParentTree.rev a →
            a.1.2 = true := fun {a b} ha hbm htb hne ↦ by
          cases hab : a.1.2 with
          | true => rfl
          | false =>
            have hax := (hedge a).1 hab
            cases hbb : b.1.2 with
            | false =>
              have hlt : activeParentTree.src b < M := lt_of_lt_of_le ((hedge b).1 hbb).2 hbm
              have hsrc : activeParentTree.src b = M := htb.symm.trans (hax.1.trans ha)
              exact absurd (hsrc ▸ hlt) (Nat.lt_irrefl _)
            | true =>
              have hbM : b.1.1 = M :=
                ((hedge b).2 hbb).1.symm.trans (htb.symm.trans (hax.1.trans ha))
              have hrev_b : b = activeParentTree.rev a := Subtype.ext (Prod.ext (hbM.trans ha.symm)
                (show b.1.2 = !a.1.2 by rw [hbb, hab]; rfl))
              exact absurd hrev_b hne
        have hprev : ∀ {a b : activeParentTree.E}, b.1.1 = M → a.1.1 ≤ M →
            activeParentTree.tgt a = activeParentTree.src b → b ≠ activeParentTree.rev a →
            b.1.2 = false := fun {a b} hb ham htb hne ↦ by
          cases hbb : b.1.2 with
          | false => rfl
          | true =>
            have hby := (hedge b).2 hbb
            cases hab : a.1.2 with
            | true =>
              have hlt : activeParentTree.tgt a < M := lt_of_lt_of_le ((hedge a).2 hab).2 ham
              have htgt : activeParentTree.tgt a = M := htb.trans (hby.1.trans hb)
              exact absurd (htgt ▸ hlt) (Nat.lt_irrefl _)
            | false =>
              have haM : a.1.1 = M := ((hedge a).1 hab).1.symm.trans (htb.trans (hby.1.trans hb))
              have hrev_b : b = activeParentTree.rev a := Subtype.ext (Prod.ext (hb.trans haM.symm)
                (show b.1.2 = !a.1.2 by rw [hbb, hab]; rfl))
              exact absurd hrev_b hne
        have hfalse : l[i].1.2 = false := by
          cases i with
          | zero =>
            exact hprev rfl (hmax ⟨l.length - 1, Nat.sub_lt hi_len Nat.one_pos⟩)
              (by simpa [List.getLast_eq_getElem, List.head_eq_getElem] using hloop)
              (by simpa [List.getLast_eq_getElem, List.head_eq_getElem] using hwrap)
          | succ j =>
            exact hprev rfl (hmax ⟨j, Nat.lt_of_succ_lt hi_len⟩)
              (hch j hi_len).1 (hch j hi_len).2
        have htrue : l[i].1.2 = true := by
          by_cases hi1 : i + 1 < l.length
          · exact hnext rfl (hmax ⟨i + 1, hi1⟩) (hch i hi1).1 (hch i hi1).2
          · have hi_eq : i = l.length - 1 := by omega
            subst hi_eq
            exact hnext rfl (hmax ⟨0, List.length_pos_of_ne_nil hl_ne⟩)
              (by simpa [List.getLast_eq_getElem, List.head_eq_getElem] using hloop)
              (by simpa [List.getLast_eq_getElem, List.head_eq_getElem] using hwrap)
        rw [hfalse] at htrue; cases htrue
  have hacyc : activeParentTree.IsAcyclic := by
    rw [SerreGraph.isAcyclic_iff]; intro u p hp
    cases p with
    | nil => rfl
    | @cons _ _ q e =>
      exfalso; let l := SerreGraph.Path.darts activeParentTree (q.cons e)
      have hl_ne : l ≠ [] := by simp [l, SerreGraph.Path.darts_cons]
      have hsrc := SerreGraph.Path.src_eq_of_mem_head?_darts activeParentTree (q.cons e)
        (List.head?_eq_some_head hl_ne)
      have htgt := SerreGraph.Path.tgt_eq_of_mem_getLast?_darts activeParentTree (q.cons e)
        (List.getLast?_eq_some_getLast hl_ne)
      have htc := List.isChain_iff_getElem.mp (hdarts_tc (q.cons e))
      have hrc := List.isChain_iff_getElem.mp
        ((SerreGraph.Path.isReduced_iff_isChain activeParentTree (q.cons e)).mp hp)
      exact hcyc l.length l hl_ne rfl (fun i hi ↦ ⟨htc i hi, hrc i hi⟩) (htgt.trans hsrc.symm)
  exact (SerreGraph.isTree_iff _).mpr
    ⟨(SerreGraph.connected_iff _).mpr ⟨⟨0⟩, SerreGraph.preconnected_of_forall_nonempty_path _ 0
      fun n ↦ ⟨(activeParentTree_path_to_zero n).choose⟩⟩, hacyc⟩

/-- Existence of a concrete tree of representatives (`\label{prop:arboretumrep}`, Section 5.2,
L1585–1673) with `T = activeParentTree`, `root = 0`, and parent-to-child orientation. -/
theorem exists_concreteTreeOfReps {G : Type u} [Groupoid.{v} G]
    {F : SerreGraph.{w, x}} (M : GroupoidGraphAction G F) (hF : M.IsGForest)
    [∀ x : G, Countable {v : F.V // M.vertexAction.momentum v = x}] :
    Nonempty (ConcreteTreeOfReps M) := by
  obtain ⟨σ, hσ0, hdom_sub, hdist_one, hdisj, hsat⟩ :=
    M.exists_parented_partialSections_partition (fun x ↦ (hF.2 x).connected)
  let eDart : ∀ (m : ℕ) (a : (σ (m + 1)).dom),
      {e : F.E // F.src e = (σ (parentIdx m)).toFun ⟨a.1, hdom_sub m a.2⟩ ∧
        F.tgt e = (σ (m + 1)).toFun a} := fun m a ↦
    let hex := existsUnique_dart_of_dist_eq_one hF.isForest (hdist_one m a (hdom_sub m a.2))
    ⟨hex.choose, hex.choose_spec.1⟩
  let eSec : activeParentTree.E → PartialSection M.momentumE
    | ⟨(0, _), h0⟩ => False.elim (Nat.not_succ_le_zero 0 h0)
    | ⟨(m + 1, false), _⟩ =>
      { dom := (σ (parentIdx m)).dom ∩ (σ (m + 1)).dom
        toFun a := (eDart m ⟨a.1, a.2.2⟩).1
        proj_apply a := by rw [M.momentumE_def, (eDart m ⟨a.1, a.2.2⟩).2.1, (σ _).proj_apply] }
    | ⟨(m + 1, true), _⟩ =>
      { dom := (σ (m + 1)).dom ∩ (σ (parentIdx m)).dom
        toFun a := F.rev (eDart m ⟨a.1, a.2.1⟩).1
        proj_apply a := by
          rw [M.momentumE_rev, M.momentumE_def, (eDart m ⟨a.1, a.2.1⟩).2.1, (σ _).proj_apply] }
  refine ⟨{
    T := activeParentTree, hT := activeParentTree_isTree, root := 0,
    orient := {e : activeParentTree.E | e.1.2 = false}, hO := activeParentTree_isOrientation,
    vSec := σ, vSec_root_dom := hσ0, eSec := eSec,
    eSec_dom := by
      rintro ⟨⟨n, b⟩, hn⟩; cases n with
      | zero => exact absurd hn (by omega)
      | succ m => cases b <;> rfl
    eSec_rev := by
      rintro ⟨⟨n, b⟩, hn⟩ a _; cases n with
      | zero => exact absurd hn (by omega)
      | succ m => cases b with | false => rfl | true => exact F.rev_rev _
    eSec_src := by
      rintro ⟨⟨n, b⟩, hn⟩ a _; cases n with
      | zero => exact absurd hn (by omega)
      | succ m => cases b with
        | false => exact (eDart m _).2.1 | true => exact (F.src_rev _).trans (eDart m _).2.2
    eSec_tgt := by
      rintro ⟨⟨n, b⟩, hn⟩ a _; cases n with
      | zero => exact absurd hn (by omega)
      | succ m => cases b with
        | false => exact (eDart m _).2.2 | true => exact (F.tgt_rev _).trans (eDart m _).2.1
    dom_sub_of_mem_orient := by
      rintro ⟨⟨n, b⟩, hn⟩ he; cases n with
      | zero => exact absurd hn (by omega)
      | succ m => cases b with | false => exact hdom_sub m | true => cases he
    orient_of_mem_darts_from_root := fun {w} {p} hp d hd ↦ by
      obtain ⟨q, hq⟩ := activeParentTree_path_to_zero w
      have hq_red : SerreGraph.Path.IsReduced activeParentTree q := by
        rw [SerreGraph.Path.isReduced_iff_isChain, List.isChain_iff_getElem]
        intro i hi h1
        have hbad : (SerreGraph.Path.darts activeParentTree q)[i + 1].1.2 = true := by
          rw [h1]; change !(SerreGraph.Path.darts activeParentTree q)[i].1.2 = true
          rw [hq _ (List.getElem_mem (Nat.lt_of_succ_lt hi))]; rfl
        rw [hq _ (List.getElem_mem hi)] at hbad; cases hbad
      exact hq d ((activeParentTree_isTree.isAcyclic.eq_of_isReduced hp hq_red) ▸ hd)
    pairwise_disjoint_vSat := hdisj
    iUnion_vSat_eq_univ := by rw [← GroupoidAction.saturation_iUnion]; exact hsat }⟩

/-- **Proposition `prop:arboretumrep`** (`bsgroupoids.tex`, Section 5.2, L1585–1673): every
`G`-forest `F`
with countable vertex fibers admits a tree of representatives `(𝒢(T), χ)` whose root vertex
representation projects surjectively onto `G^(0)` and whose underlying tree `T` carries a
parent-to-child orientation. -/
theorem exists_treeOfRepresentatives {G : Type u} [Groupoid.{v} G]
    {F : SerreGraph.{w, x}} (M : GroupoidGraphAction G F) (hF : M.IsGForest)
    [∀ x : G, Countable {v : F.V // M.vertexAction.momentum v = x}] :
    ∃ (T : SerreGraph.{0, 0}) (hT : T.IsTree)
      (𝒢 : GraphOfGroupoids.{0, 0, u, v, u, v} T) (R : TreeOfRepresentatives 𝒢 hT M),
      M.vertexAction.momentum '' (R.rep.vertexRep R.root) = Set.univ ∧
        ∃ O : Set T.E, T.IsOrientation O := by
  obtain ⟨c⟩ := exists_concreteTreeOfReps M hF
  exact ⟨c.T, c.hT, c.toGraphOfGroupoids, c.toTreeOfRepresentatives,
    c.image_momentum_root_eq_univ, c.orient, c.hO⟩

end ParentTreeConstruction

/-! ## 4. Fundamental-Domain Subforest -/

section FundamentalDomain

/-- **Fundamental-domain subforest** (`bsgroupoids.tex`, Section 5.2 Remark): for a `G`-forest `F`
over a nonempty groupoid `G`, there exists a subforest `F' ⊆ F` whose vertices form a fundamental
domain for the orbit equivalence relation `M.vertexAction.orbitRel` on `F.V` and map bijectively
onto the vertex set `(G \ F)^0` of the quotient graph. -/
theorem exists_fundamentalDomain_subforest {G : Type u} [Groupoid.{v} G] [Nonempty G]
    {F : SerreGraph.{w, x}} (M : GroupoidGraphAction G F) (hF : M.IsGForest) :
    ∃ F' : Subgraph F,
      IsForest F'.toSerreGraph ∧
      (∀ v : F.V, ∃! w : F'.V, M.vertexAction.orbitRel.r v w.1) ∧
      Function.Bijective (fun v : F'.toSerreGraph.V ↦ M.mkQuotientV v.1) := by
  let V' : Set F.V := Set.range (fun q : M.QuotientV ↦ q.out)
  have hne : V'.Nonempty := by
    obtain ⟨x⟩ := ‹Nonempty G›; obtain ⟨v, _⟩ := M.vertexAction.momentum_surjective x
    exact ⟨(M.mkQuotientV v).out, M.mkQuotientV v, rfl⟩
  let F' : Subgraph F :=
    { V := V', E := {e : F.E | F.src e ∈ V' ∧ F.tgt e ∈ V'}, nonempty_V := hne,
      rev_mem := fun ⟨hs, ht⟩ ↦ ⟨by simpa using ht, by simpa using hs⟩,
      src_mem := fun ⟨hs, _⟩ ↦ hs, tgt_mem := fun ⟨_, ht⟩ ↦ ht }
  refine ⟨F', F'.isAcyclic_of_ambient hF.isForest, fun v ↦ ?_, fun ⟨_, q₁, rfl⟩ ⟨_, q₂, rfl⟩ h ↦ ?_,
    fun q ↦ ⟨⟨q.out, q, rfl⟩, Quotient.out_eq q⟩⟩
  · let q := M.mkQuotientV v
    refine ⟨⟨q.out, q, rfl⟩, M.mkQuotientV_eq_iff.mp (Quotient.out_eq q).symm, ?_⟩
    rintro ⟨_, ⟨q', rfl⟩⟩ hw; apply Subtype.ext
    have h1 : Quotient.mk M.vertexAction.orbitRel q'.out = q := (M.mkQuotientV_eq_iff.mpr hw).symm
    rw [Quotient.out_eq q'] at h1; rw [h1]
  · have h1 : Quotient.mk M.vertexAction.orbitRel q₁.out =
        Quotient.mk M.vertexAction.orbitRel q₂.out := h
    rw [Quotient.out_eq q₁, Quotient.out_eq q₂] at h1
    exact Subtype.ext (congrArg Quotient.out h1)

end FundamentalDomain

end Papers.arxiv_2107_09576

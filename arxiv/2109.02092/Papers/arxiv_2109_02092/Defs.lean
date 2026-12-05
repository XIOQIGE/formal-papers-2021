module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael Dahmen, Gábor Lukács, "Long colimits
   of topological groups IV: Spaces with socks", arXiv:2109.02092,
   https://arxiv.org/abs/2109.02092. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.Domain.OmegaCpo
public import PaperLib.Topology.Cardinal.CompactWeight
public import PaperLib.Topology.Compactness.Pseudocompact

/-!
# Definitions and Basic API for $\kappa$-Socks

This module defines $\kappa$-socks (`Papers.arxiv_2109_02092.KappaSock`), spaces admitting a
$\kappa$-sock (`HasKappaSock`), and socks (`HasSock`), together with their basic calculus:

- equivalence between the idempotent composition order condition $p_\beta \circ p_\alpha = p_\alpha$
  and range inclusion $K_\alpha \subseteq K_\beta$;
- equivalence between convergence in $\mathscr{C}(X, K_\gamma)$ and convergence in
  $\mathscr{C}(X, X)$ for (S4) via the topological embedding of compact-open postcomposition;
- monotonicity in $\kappa$, index transport along order isomorphisms and universe lifts, and
  trivial socks on compact and empty spaces;
- $\kappa$-longness of the poset of compact subsets `TopologicalSpace.Compacts X`, countable
  subset containment in compacta, and pseudocompactness of spaces admitting a sock.

## Source correspondence

- `socks.tex`:
  - Definition (`socks.tex:289-326`): `KappaSock`, `HasKappaSock`, `HasSock`, `KappaSock.mono`,
    `KappaSock.isKappaLong_compacts`, `HasKappaSock.isKappaLong_compacts`,
    `HasSock.exists_isCompact_superset_countable`, `HasSock.isPseudocompact`.
-/

public section

open Cardinal Filter Set TopologicalSpace Topology

namespace Papers.arxiv_2109_02092

universe u v w

/-- Order isomorphism between `ULift.{v} α` and `α` equipped with the lifted preorder. -/
def uliftOrderIso (α : Type u) [Preorder α] : ULift.{v} α ≃o α where
  toFun := ULift.down
  invFun := ULift.up
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

section CodRestrict

/-- Corestriction of a continuous map `f : C(X, Y)` whose image lies in `s : Set Y` to
`C(X, ↥s)`. -/
def codRestrictMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (s : Set Y) (hf : ∀ x : X, f x ∈ s) : C(X, ↥s) :=
  ⟨fun x ↦ ⟨f x, hf x⟩, f.continuous.subtype_mk hf⟩

/-- Definitional unfolding of `codRestrictMap`. -/
lemma codRestrictMap_def {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (s : Set Y) (hf : ∀ x : X, f x ∈ s) :
    codRestrictMap f s hf = ⟨fun x ↦ ⟨f x, hf x⟩, f.continuous.subtype_mk hf⟩ := by
  unfold codRestrictMap
  rfl

/-- Pointwise evaluation of `codRestrictMap`. -/
@[simp, grind =]
lemma codRestrictMap_apply {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (s : Set Y) (hf : ∀ x : X, f x ∈ s) (x : X) :
    (codRestrictMap f s hf x : Y) = f x := by
  unfold codRestrictMap
  rfl

/-- Postcomposing `codRestrictMap f s hf` with the subtype inclusion recovers `f`. -/
@[simp, grind =]
lemma comp_subtypeVal_codRestrictMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (s : Set Y) (hf : ∀ x : X, f x ∈ s) :
    (⟨Subtype.val, continuous_subtype_val⟩ : C(↥s, Y)).comp (codRestrictMap f s hf) = f := by
  ext x
  simp

/-- Postcomposition by the subtype inclusion `C(X, ↥s) → C(X, Y)` is a topological embedding for
the compact-open topology. -/
theorem isEmbedding_postcomp_subtypeVal (X : Type*) {Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (s : Set Y) :
    IsEmbedding (ContinuousMap.comp (⟨Subtype.val, continuous_subtype_val⟩ : C(↥s, Y)) :
      C(X, ↥s) → C(X, Y)) :=
  ⟨ContinuousMap.isInducing_postcomp _ IsInducing.subtypeVal,
    ContinuousMap.postcomp_injective _ Subtype.coe_injective⟩

/-- Convergence in `C(X, ↥s)` is equivalent to convergence after postcomposition with
`Subtype.val` in `C(X, Y)`. -/
theorem tendsto_codRestrictMap_iff {ι X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {p : Filter ι} {s : Set Y} {f : ι → C(X, Y)} {g : C(X, Y)}
    (hf : ∀ i x, f i x ∈ s) (hg : ∀ x, g x ∈ s) :
    Tendsto (fun i ↦ codRestrictMap (f i) s (hf i)) p (𝓝 (codRestrictMap g s hg)) ↔
      Tendsto f p (𝓝 g) := by
  have hind := (isEmbedding_postcomp_subtypeVal X s).isInducing
  rw [hind.tendsto_nhds_iff]
  simp only [Function.comp_def, comp_subtypeVal_codRestrictMap]

end CodRestrict

section KappaSockDef

/-- A *$\kappa$-sock* on a topological space $X$ indexed by a partial order $(I, \le)$ is a family
$\{p_\alpha\}_{\alpha \in I}$ of continuous retractions on $X$ over a $\kappa$-long $\omega$-cpo
$(I, \le)$ satisfying compactness of $K_\alpha := p_\alpha(X)$ (S1), monotonicity
$p_\beta \circ p_\alpha = p_\alpha$ for $\alpha \le \beta$ (S2), cofinality of $\{K_\alpha\}$ in
$\mathscr{K}(X)$ (S3), and sequential continuity at countable monotone suprema (S4). -/
structure KappaSock (κ : Cardinal.{w}) (X : Type u) [TopologicalSpace X]
    (I : Type v) [PartialOrder I] where
  /-- The retraction family `α ↦ p_α` in `C(X, X)`. -/
  toFun : I → C(X, X)
  /-- The index poset `I` is `κ`-long. -/
  isKappaLong : Order.IsKappaLong κ I
  /-- The index poset `I` is an `ω`-cpo. -/
  isOmegaCpo : Order.IsOmegaCpo I
  /-- Each `p_α` is a retraction (`p_α ∘ p_α = p_α`). -/
  idempotent : ∀ α : I, (toFun α).comp (toFun α) = toFun α
  /-- (S1) Each image `K_α = p_α(X)` is compact. -/
  isCompact_range : ∀ α : I, IsCompact (Set.range (toFun α))
  /-- (S2) Monotonicity: `p_β ∘ p_α = p_α` whenever `α ≤ β`. -/
  comp_le : ∀ {α β : I}, α ≤ β → (toFun β).comp (toFun α) = toFun α
  /-- (S3) Every compact subset `K ⊆ X` is contained in some `K_α`. -/
  cofinal_compacts : ∀ K : Set X, IsCompact K → ∃ α : I, K ⊆ Set.range (toFun α)
  /-- (S4) Sequential continuity at monotone `ℕ`-suprema in `C(X, X)` (equivalently in
  `C(X, K_γ)`). -/
  tendsto_isLUB : ∀ (s : ℕ → I), Monotone s → ∀ γ : I, IsLUB (Set.range s) γ →
    Tendsto (fun k ↦ toFun (s k)) atTop (𝓝 (toFun γ))

/-- Extensionality for `KappaSock`: two `KappaSock` structures with the same family `toFun` are
equal. -/
@[ext]
theorem KappaSock.ext {κ : Cardinal.{w}} {X : Type u} [TopologicalSpace X]
    {I : Type v} [PartialOrder I] {p q : KappaSock κ X I}
    (h : ∀ α : I, p.toFun α = q.toFun α) : p = q := by
  cases p
  cases q
  congr
  exact funext h

namespace KappaSock

section

variable {κ : Cardinal.{w}} {X : Type u} [TopologicalSpace X] {I : Type v} [PartialOrder I]

/-- The compact image `K_α := p_α(X)` associated to index `α` of a `κ`-sock `p`. -/
def compactSet (p : KappaSock κ X I) (α : I) : Set X := Set.range (p.toFun α)

/-- Definitional unfolding of `KappaSock.compactSet`. -/
lemma compactSet_def (p : KappaSock κ X I) (α : I) :
    p.compactSet α = Set.range (p.toFun α) := by
  unfold compactSet
  rfl

/-- Membership characterization for `KappaSock.compactSet`. -/
@[simp, grind =]
lemma mem_compactSet_iff (p : KappaSock κ X I) (α : I) (x : X) :
    x ∈ p.compactSet α ↔ ∃ y : X, p.toFun α y = x := by
  rw [compactSet_def]
  rfl

/-- Each `p.compactSet α` is compact. -/
theorem isCompact_compactSet (p : KappaSock κ X I) (α : I) : IsCompact (p.compactSet α) := by
  rw [compactSet_def]
  exact p.isCompact_range α

/-- The compact set `p.compactSet α` as an element of `TopologicalSpace.Compacts X`. -/
def compacts (p : KappaSock κ X I) (α : I) : Compacts X :=
  ⟨p.compactSet α, p.isCompact_compactSet α⟩

/-- Definitional unfolding of `KappaSock.compacts`. -/
lemma compacts_def (p : KappaSock κ X I) (α : I) :
    p.compacts α = ⟨p.compactSet α, p.isCompact_compactSet α⟩ := by
  unfold compacts
  rfl

@[simp, grind =]
lemma coe_compacts (p : KappaSock κ X I) (α : I) :
    (p.compacts α : Set X) = Set.range (p.toFun α) := by
  unfold compacts compactSet
  rfl

/-- Pointwise idempotence of each retraction `p.toFun α`. -/
@[simp, grind =]
theorem apply_apply (p : KappaSock κ X I) (α : I) (x : X) :
    p.toFun α (p.toFun α x) = p.toFun α x :=
  DFunLike.congr_fun (p.idempotent α) x

/-- Every `x ∈ p.compactSet α` is fixed by `p.toFun α`. -/
theorem apply_eq_self_of_mem_compactSet (p : KappaSock κ X I) {α : I} {x : X}
    (hx : x ∈ p.compactSet α) : p.toFun α x = x := by
  rcases (p.mem_compactSet_iff α x).mp hx with ⟨y, rfl⟩
  exact p.apply_apply α y

/-- Membership in `p.compactSet α` is equivalent to being a fixed point of `p.toFun α`. -/
theorem mem_compactSet_iff_apply_eq (p : KappaSock κ X I) (α : I) (x : X) :
    x ∈ p.compactSet α ↔ p.toFun α x = x :=
  ⟨p.apply_eq_self_of_mem_compactSet, fun hx ↦ (p.mem_compactSet_iff α x).mpr ⟨x, hx⟩⟩

/-- Pointwise monotonicity: `p_β (p_α x) = p_α x` whenever `α ≤ β`. -/
theorem apply_apply_of_le (p : KappaSock κ X I) {α β : I} (h : α ≤ β) (x : X) :
    p.toFun β (p.toFun α x) = p.toFun α x :=
  DFunLike.congr_fun (p.comp_le h) x

/-- Range monotonicity: `K_α ⊆ K_β` whenever `α ≤ β`. -/
theorem compactSet_mono (p : KappaSock κ X I) {α β : I} (h : α ≤ β) :
    p.compactSet α ⊆ p.compactSet β := by
  intro y hy
  rcases (p.mem_compactSet_iff α y).mp hy with ⟨x, rfl⟩
  exact (p.mem_compactSet_iff β _).mpr ⟨p.toFun α x, p.apply_apply_of_le h x⟩

/-- Order-preserving monotonicity of `p.compacts : I → Compacts X`. -/
theorem monotone_compacts (p : KappaSock κ X I) : Monotone p.compacts := by
  intro α β h y hy
  change y ∈ (p.compacts α : Set X) at hy
  change y ∈ (p.compacts β : Set X)
  rw [coe_compacts] at hy ⊢
  have h1 : y ∈ p.compactSet α := (p.mem_compactSet_iff α y).mpr hy
  exact (p.mem_compactSet_iff β y).mp (p.compactSet_mono h h1)

/-- Equivalence in (S2): `p_β ∘ p_α = p_α` if and only if `K_α ⊆ K_β`. -/
theorem comp_eq_iff_compactSet_subset (p : KappaSock κ X I) (α β : I) :
    (p.toFun β).comp (p.toFun α) = p.toFun α ↔ p.compactSet α ⊆ p.compactSet β := by
  constructor
  · intro h y hy
    rcases (p.mem_compactSet_iff α y).mp hy with ⟨x, rfl⟩
    exact (p.mem_compactSet_iff β _).mpr ⟨p.toFun α x, DFunLike.congr_fun h x⟩
  · intro hsub
    ext x
    exact p.apply_eq_self_of_mem_compactSet (hsub ((p.mem_compactSet_iff α _).mpr ⟨x, rfl⟩))

/-- Every `p.toFun α` maps `X` into `p.compactSet γ` whenever `α ≤ γ`. -/
theorem apply_mem_compactSet_of_le (p : KappaSock κ X I) {α γ : I} (h : α ≤ γ) (x : X) :
    p.toFun α x ∈ p.compactSet γ :=
  p.compactSet_mono h ((p.mem_compactSet_iff α _).mpr ⟨x, rfl⟩)

/-- Explicit form of (S4) in the compact-open function space `C(X, ↥(p.compactSet γ))`. -/
theorem tendsto_codRestrict_isLUB (p : KappaSock κ X I) (s : ℕ → I) (hs : Monotone s)
    (γ : I) (hγ : IsLUB (Set.range s) γ) :
    Tendsto
      (fun k ↦ codRestrictMap (p.toFun (s k)) (p.compactSet γ)
        (p.apply_mem_compactSet_of_le (hγ.1 ⟨k, rfl⟩)))
      atTop
      (𝓝 (codRestrictMap (p.toFun γ) (p.compactSet γ)
        (fun x ↦ p.apply_mem_compactSet_of_le le_rfl x))) :=
  (tendsto_codRestrictMap_iff _ _).mpr (p.tendsto_isLUB s hs γ hγ)

/-- Monotonicity in the cardinal parameter: if `κ₂ ≤ κ₁`, every `κ₁`-sock is a `κ₂`-sock. -/
def mono (p : KappaSock κ X I) {κ₂ : Cardinal.{w}} (h : κ₂ ≤ κ) : KappaSock κ₂ X I where
  toFun := p.toFun
  isKappaLong := p.isKappaLong.mono h
  isOmegaCpo := p.isOmegaCpo
  idempotent := p.idempotent
  isCompact_range := p.isCompact_range
  comp_le := p.comp_le
  cofinal_compacts := p.cofinal_compacts
  tendsto_isLUB := p.tendsto_isLUB

/-- Universe lifting of the cardinal parameter `κ` in `KappaSock`. -/
def liftCardinal (p : KappaSock κ X I) : KappaSock (Cardinal.lift.{u} κ) X I where
  toFun := p.toFun
  isKappaLong := Order.isKappaLong_lift_iff.mpr p.isKappaLong
  isOmegaCpo := p.isOmegaCpo
  idempotent := p.idempotent
  isCompact_range := p.isCompact_range
  comp_le := p.comp_le
  cofinal_compacts := p.cofinal_compacts
  tendsto_isLUB := p.tendsto_isLUB

/-- Universe lowering of the cardinal parameter from `Cardinal.lift κ` in `KappaSock`. -/
def unliftCardinal (p : KappaSock (Cardinal.lift.{u} κ) X I) : KappaSock κ X I where
  toFun := p.toFun
  isKappaLong := Order.isKappaLong_lift_iff.mp p.isKappaLong
  isOmegaCpo := p.isOmegaCpo
  idempotent := p.idempotent
  isCompact_range := p.isCompact_range
  comp_le := p.comp_le
  cofinal_compacts := p.cofinal_compacts
  tendsto_isLUB := p.tendsto_isLUB

/-- Transporting a `κ`-sock along an order isomorphism `e : I ≃o J` of index posets. -/
def reIndex {J : Type*} [PartialOrder J] (p : KappaSock κ X I) (e : I ≃o J) :
    KappaSock κ X J where
  toFun j := p.toFun (e.symm j)
  isKappaLong := (e.isKappaLong_iff κ).mp p.isKappaLong
  isOmegaCpo := e.isOmegaCpo_iff.mp p.isOmegaCpo
  idempotent j := p.idempotent (e.symm j)
  isCompact_range j := p.isCompact_range (e.symm j)
  comp_le h := p.comp_le (e.symm.monotone h)
  cofinal_compacts K hK :=
    let ⟨α, hα⟩ := p.cofinal_compacts K hK
    ⟨e α, by simpa using hα⟩
  tendsto_isLUB s hs γ hγ := by
    have hs' : Monotone (e.symm ∘ s) := e.symm.monotone.comp hs
    have hγ' : IsLUB (Set.range (e.symm ∘ s)) (e.symm γ) := by
      have himg : Set.range (e.symm ∘ s) = e.symm '' Set.range s := by
        ext x
        simp
      rw [himg]
      exact (e.symm.isLUB_image' (s := Set.range s) (x := γ)).mpr hγ
    exact p.tendsto_isLUB (e.symm ∘ s) hs' (e.symm γ) hγ'

/-- Lifting the universe of the index poset of a `κ`-sock via `ULift`. -/
def uliftIndex (p : KappaSock κ X I) : KappaSock κ X (ULift.{w} I) :=
  p.reIndex (uliftOrderIso I).symm

end

/-- Every compact topological space admits a `κ`-sock indexed by `PUnit` for any cardinal `κ`. -/
def ofCompact (κ : Cardinal.{w}) (X : Type u) [TopologicalSpace X] [CompactSpace X] :
    KappaSock κ X (PUnit : Type u) where
  toFun _ := ContinuousMap.id X
  isKappaLong := OrderTop.isKappaLong
  isOmegaCpo := CompleteLattice.isOmegaCpo
  idempotent _ := rfl
  isCompact_range _ := by
    simpa [Set.range_id] using isCompact_univ
  comp_le _ := rfl
  cofinal_compacts K _ := ⟨PUnit.unit, by simp [Set.range_id]⟩
  tendsto_isLUB _ _ _ _ := tendsto_const_nhds

/-- Every empty topological space admits a `κ`-sock indexed by `PUnit` for any cardinal `κ`. -/
def ofEmpty (κ : Cardinal.{w}) (X : Type u) [TopologicalSpace X] [IsEmpty X] :
    KappaSock κ X (PUnit : Type u) where
  toFun _ := ContinuousMap.id X
  isKappaLong := OrderTop.isKappaLong
  isOmegaCpo := CompleteLattice.isOmegaCpo
  idempotent _ := rfl
  isCompact_range _ := by
    simp [Set.range_eq_empty]
  comp_le _ := rfl
  cofinal_compacts K _ := ⟨PUnit.unit, by simp [Set.eq_empty_of_isEmpty K]⟩
  tendsto_isLUB _ _ _ _ := tendsto_const_nhds

section

variable {κ : Cardinal.{w}} {X : Type u} [TopologicalSpace X] {I : Type v} [PartialOrder I]

/-- If `X` admits a `κ`-sock, then the poset `Compacts X` of compact subsets of `X` is `κ`-long. -/
theorem isKappaLong_compacts (p : KappaSock κ X I) : Order.IsKappaLong κ (Compacts X) := by
  intro C hC
  have hpick : ∀ K : C, ∃ α : I, (K.1 : Set X) ⊆ Set.range (p.toFun α) := fun K ↦
    p.cofinal_compacts K.1 K.1.isCompact
  choose f hf using hpick
  have hrange_card : Cardinal.lift.{w} #(Set.range f) ≤ Cardinal.lift.{v} κ := by
    have h1 : Cardinal.lift.{u} #(Set.range f) ≤ Cardinal.lift.{v} #C :=
      Cardinal.mk_range_le_lift
    have h2 : Cardinal.lift.{w} (Cardinal.lift.{u} #(Set.range f)) ≤
        Cardinal.lift.{w} (Cardinal.lift.{v} #C) :=
      Cardinal.lift_le.mpr h1
    have hC' : Cardinal.lift.{v} (Cardinal.lift.{w} #C) ≤
        Cardinal.lift.{v} (Cardinal.lift.{u} κ) :=
      Cardinal.lift_le.mpr hC
    rw [Cardinal.lift_lift, Cardinal.lift_lift] at h2 hC'
    have h3 : Cardinal.lift.{u} (Cardinal.lift.{w} #(Set.range f)) ≤
        Cardinal.lift.{u} (Cardinal.lift.{v} κ) := by
      simpa only [Cardinal.lift_lift] using h2.trans hC'
    exact Cardinal.lift_le.mp h3
  obtain ⟨α₀, hα₀⟩ := p.isKappaLong (Set.range f) hrange_card
  refine ⟨p.compacts α₀, fun K hKC ↦ ?_⟩
  have hsub : (K : Set X) ⊆ Set.range (p.toFun α₀) := by
    have hsub' := (hf ⟨K, hKC⟩).trans (p.compactSet_mono (hα₀ ⟨⟨K, hKC⟩, rfl⟩))
    simpa only [compactSet_def] using hsub'
  change (K : Set X) ⊆ (p.compacts α₀ : Set X)
  rw [coe_compacts]
  exact hsub

/-- If `X` admits a `κ`-sock with `ℵ₀ ≤ κ`, then every countable subset of `X` is contained in a
compact subset of `X`. -/
theorem exists_isCompact_superset_countable (p : KappaSock κ X I) (hκ : Cardinal.aleph0 ≤ κ)
    {S : Set X} (hS : S.Countable) :
    ∃ K : Set X, IsCompact K ∧ S ⊆ K := by
  have hlong := p.isKappaLong_compacts
  have hcd := hlong.isCountablyDirected hκ
  let C : Set (Compacts X) := (fun x : X ↦ (⟨{x}, isCompact_singleton⟩ : Compacts X)) '' S
  obtain ⟨K, hK⟩ := hcd.bddAbove (hS.image _)
  refine ⟨K, K.isCompact, fun x hx ↦ ?_⟩
  have hle : (⟨{x}, isCompact_singleton⟩ : Compacts X) ≤ K := hK ⟨x, hx, rfl⟩
  exact hle (Set.mem_singleton x)

/-- Any topological space admitting a `κ`-sock with `ℵ₀ ≤ κ` is pseudocompact. -/
theorem isPseudocompact (p : KappaSock κ X I) (hκ : Cardinal.aleph0 ≤ κ) :
    IsPseudocompact X := by
  refine isPseudocompact_iff.mpr fun f ↦ ?_
  by_contra hunb
  have hstep : ∀ n : ℕ, ∃ x : X, (n : ℝ) < |f x| := fun n ↦ by
    by_contra! hle
    refine hunb ((Metric.isBounded_closedBall (x := (0 : ℝ)) (r := max (n : ℝ) 0)).subset ?_)
    rintro _ ⟨x, rfl⟩
    simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using
      (hle x).trans (le_max_left (n : ℝ) 0)
  choose x hx using hstep
  obtain ⟨K, hKc, hSK⟩ := p.exists_isCompact_superset_countable hκ (Set.countable_range x)
  obtain ⟨M, hM⟩ := (hKc.image f.continuous).isBounded.subset_closedBall (0 : ℝ)
  let m : ℕ := ⌈max M 0⌉₊ + 1
  have hm_mem : f (x m) ∈ f '' K := ⟨x m, hSK ⟨m, rfl⟩, rfl⟩
  have habs : |f (x m)| ≤ M := by
    simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hM hm_mem
  have hm_le : (m : ℝ) ≤ M := (hx m).le.trans habs
  push_cast [m] at hm_le
  linarith [le_max_left M 0, Nat.le_ceil (max M 0)]

end

end KappaSock

/-- Predicate asserting that a topological space `X : Type u` admits a `κ`-sock (for
`κ : Cardinal.{u}`) indexed by a partial order in `Type u`. -/
def HasKappaSock (κ : Cardinal.{u}) (X : Type u) [TopologicalSpace X] : Prop :=
  ∃ (I : Type u) (_ : PartialOrder I), Nonempty (KappaSock κ X I)

/-- Definitional unfolding of `HasKappaSock`. -/
lemma hasKappaSock_def (κ : Cardinal.{u}) (X : Type u) [TopologicalSpace X] :
    HasKappaSock κ X = ∃ (I : Type u) (_ : PartialOrder I), Nonempty (KappaSock κ X I) := by
  unfold HasKappaSock
  rfl

/-- Characterization of `HasKappaSock`. -/
@[simp, grind =]
theorem hasKappaSock_iff {κ : Cardinal.{u}} {X : Type u} [TopologicalSpace X] :
    HasKappaSock κ X ↔ ∃ (I : Type u) (_ : PartialOrder I), Nonempty (KappaSock κ X I) := by
  unfold HasKappaSock
  rfl

/-- Predicate asserting that a topological space `X` has a sock ($\aleph_0$-sock). -/
def HasSock (X : Type u) [TopologicalSpace X] : Prop :=
  HasKappaSock (Cardinal.aleph0 : Cardinal.{u}) X

/-- Definitional unfolding of `HasSock`. -/
lemma hasSock_def (X : Type u) [TopologicalSpace X] :
    HasSock X = HasKappaSock (Cardinal.aleph0 : Cardinal.{u}) X := by
  unfold HasSock
  rfl

/-- Characterization of `HasSock`. -/
@[simp, grind =]
theorem hasSock_iff {X : Type u} [TopologicalSpace X] :
    HasSock X ↔ HasKappaSock (Cardinal.aleph0 : Cardinal.{u}) X := by
  unfold HasSock
  rfl

/-- Construct `HasKappaSock κ X` from a `KappaSock κ X I` with `I : Type u`. -/
theorem hasKappaSock_of_kappaSock {κ : Cardinal.{u}} {X : Type u} [TopologicalSpace X]
    {I : Type u} [PartialOrder I] (p : KappaSock κ X I) :
    HasKappaSock κ X :=
  ⟨I, inferInstance, ⟨p⟩⟩

/-- Construct `HasSock X` from a `KappaSock Cardinal.aleph0 X I` with `I : Type u`. -/
theorem hasSock_of_kappaSock {X : Type u} [TopologicalSpace X] {I : Type u} [PartialOrder I]
    (p : KappaSock (Cardinal.aleph0 : Cardinal.{u}) X I) :
    HasSock X :=
  hasKappaSock_of_kappaSock p

/-- Monotonicity of `HasKappaSock` in the cardinal parameter. -/
theorem HasKappaSock.mono {κ₁ κ₂ : Cardinal.{u}} {X : Type u} [TopologicalSpace X]
    (h : HasKappaSock κ₁ X) (hle : κ₂ ≤ κ₁) : HasKappaSock κ₂ X := by
  rcases h with ⟨I, hI, ⟨p⟩⟩
  exact ⟨I, hI, ⟨p.mono hle⟩⟩

/-- Every `κ`-sock with `ℵ₀ ≤ κ` gives a sock (`HasSock`). -/
theorem HasKappaSock.hasSock {κ : Cardinal.{u}} {X : Type u} [TopologicalSpace X]
    (h : HasKappaSock κ X) (hκ : Cardinal.aleph0 ≤ κ) : HasSock X :=
  hasSock_iff.mpr (h.mono hκ)

/-- Every compact topological space admits a `κ`-sock. -/
theorem hasKappaSock_of_compactSpace (κ : Cardinal.{u}) (X : Type u) [TopologicalSpace X]
    [CompactSpace X] : HasKappaSock κ X :=
  ⟨PUnit, inferInstance, ⟨KappaSock.ofCompact κ X⟩⟩

/-- Every empty topological space admits a `κ`-sock. -/
theorem hasKappaSock_of_isEmpty (κ : Cardinal.{u}) (X : Type u) [TopologicalSpace X] [IsEmpty X] :
    HasKappaSock κ X :=
  ⟨PUnit, inferInstance, ⟨KappaSock.ofEmpty κ X⟩⟩

/-- If `X` has a `κ`-sock, then `Compacts X` is `κ`-long. -/
theorem HasKappaSock.isKappaLong_compacts {κ : Cardinal.{u}} {X : Type u} [TopologicalSpace X]
    (h : HasKappaSock κ X) : Order.IsKappaLong κ (Compacts X) := by
  rcases h with ⟨I, _, ⟨p⟩⟩
  exact p.isKappaLong_compacts

/-- If `X` has a sock, then `Compacts X` is `ℵ₀`-long. -/
theorem HasSock.isKappaLong_compacts {X : Type u} [TopologicalSpace X] (h : HasSock X) :
    Order.IsKappaLong (Cardinal.aleph0 : Cardinal.{w}) (Compacts X) := by
  rcases (hasSock_iff.mp h) with ⟨I, _, ⟨p⟩⟩
  have h1 : Order.IsKappaLong (Cardinal.lift.{u, 0} (Cardinal.aleph0 : Cardinal.{0}))
      (Compacts X) := by
    simpa only [Cardinal.lift_aleph0] using p.isKappaLong_compacts
  have h0 : Order.IsKappaLong (Cardinal.aleph0 : Cardinal.{0}) (Compacts X) :=
    Order.isKappaLong_lift_iff.mp h1
  simpa only [Cardinal.lift_aleph0] using (Order.isKappaLong_lift_iff.{w}).mpr h0

/-- If `X` has a sock, every countable subset of `X` is contained in a compact subset. -/
theorem HasSock.exists_isCompact_superset_countable {X : Type u} [TopologicalSpace X]
    (h : HasSock X) {S : Set X} (hS : S.Countable) :
    ∃ K : Set X, IsCompact K ∧ S ⊆ K := by
  rcases (hasSock_iff.mp h) with ⟨I, _, ⟨p⟩⟩
  exact p.exists_isCompact_superset_countable le_rfl hS

/-- Every space with a sock is pseudocompact. -/
theorem HasSock.isPseudocompact {X : Type u} [TopologicalSpace X] (h : HasSock X) :
    IsPseudocompact X := by
  rcases (hasSock_iff.mp h) with ⟨I, _, ⟨p⟩⟩
  exact p.isPseudocompact le_rfl

end KappaSockDef

end Papers.arxiv_2109_02092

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

public import Papers.arxiv_2107_09576.DesingularizationCoherent

/-!
# Desingularizations of Groupoid Actions on Forests

This module formalizes the existence theorem `\label{thm:desingular}` (Section 5.2) of dal Verme
and Weigel, *Bass-Serre theory for groupoids*, together with the wide specialization for connected
groupoids. The `Desingularization` structure (`\label{def:desing}`) and the component-coherent
partial-section, active-subtree, invariant-orientation, and edge-partition scaffolding are
imported from `Papers.arxiv_2107_09576.DesingularizationCoherent`.

## Main declarations

* **Existence theorems (`namespace Papers.arxiv_2107_09576`)**: `exists_desingularization`,
  `exists_wide_desingularization`.

## Source correspondence

* `bsgroupoids.tex`:
  - Section 5.2 (`\label{thm:desingular}`): `exists_desingularization`.
  - Section 4 / 5.2 wide specialization for connected groupoids: `exists_wide_desingularization`.

## Formalization notes

None.
-/

public section

universe u v w x

namespace Papers.arxiv_2107_09576

open scoped Papers.arxiv_2107_09576

open CategoryTheory TauCeti

/-! ## Existence of Desingularizations and Wide Specialization -/

section Existence

private def subgroupoidIsoOfEq {G : Type u} [Groupoid.{v} G] {K₁ K₂ : Subgroupoid G}
    (h : K₁ = K₂) : GroupoidIso K₁.objs K₂.objs where
  toFunctor := Subgroupoid.inclusion (le_of_eq h)
  invFunctor := Subgroupoid.inclusion (le_of_eq h.symm)
  left_inv := by rw [← Subgroupoid.inclusion_trans, Subgroupoid.inclusion_refl]
  right_inv := by rw [← Subgroupoid.inclusion_trans, Subgroupoid.inclusion_refl]

private lemma edgeSecStab_eq_of_rev {G : Type u} [Groupoid.{v} G] {F : SerreGraph.{w, x}}
    {M : GroupoidGraphAction G F} {σ₁ σ₂ : PartialSection M.momentumE} (hdom : σ₁.dom = σ₂.dom)
    (hrev : ∀ (a : G) (h₁ : a ∈ σ₁.dom) (h₂ : a ∈ σ₂.dom),
      F.rev (σ₁.toFun ⟨a, h₁⟩) = σ₂.toFun ⟨a, h₂⟩) :
    M.edgeSectionStabilizer σ₂ = M.edgeSectionStabilizer σ₁ := by
  have step : ∀ {τ₁ τ₂ : PartialSection M.momentumE} (hd : τ₁.dom = τ₂.dom)
      (hr : ∀ (a : G) (h₁ : a ∈ τ₁.dom) (h₂ : a ∈ τ₂.dom),
        F.rev (τ₁.toFun ⟨a, h₁⟩) = τ₂.toFun ⟨a, h₂⟩),
      M.edgeSectionStabilizer τ₂ ≤ M.edgeSectionStabilizer τ₁ := by
    intro τ₁ τ₂ hd hr; rw [Subgroupoid.le_iff]; intro a b g hg
    rw [M.mem_edgeSectionStabilizer_arrows_iff] at hg ⊢
    obtain ⟨ha, hb, h⟩ := hg
    refine ⟨hd ▸ ha, hd ▸ hb, F.rev_injective ?_⟩
    exact ((M.rev_smulE g _ _).trans
      (M.smulE_congr rfl rfl (by simp) (hr a (hd ▸ ha) ha) _ _)).trans
      (h.trans (hr b (hd ▸ hb) hb).symm)
  exact le_antisymm (step hdom hrev) (step hdom.symm fun a h₂ h₁ ↦ by
    simpa [F.rev_rev] using congrArg F.rev (hrev a h₁ h₂).symm)

private lemma stab_eq_induced {G : Type u} [Groupoid.{v} G] {Y : Type*} (π : Y → G)
    (smul : ∀ {a b : G}, (a ⟶ b) → ∀ y : Y, π y = a → Y)
    (hmom : ∀ {a b : G} (g : a ⟶ b) (y : Y) (hy : π y = a), π (smul g y hy) = b)
    (hcong : ∀ {a b : G} (g : a ⟶ b) {y₁ y₂ : Y}, y₁ = y₂ →
      ∀ (h₁ : π y₁ = a) (h₂ : π y₂ = a), smul g y₁ h₁ = smul g y₂ h₂)
    (σ : PartialSection π) (rep : Set Y) (hrep : rep = σ.range) (S K : Subgroupoid G)
    (hS : ∀ {a b : G} (g : a ⟶ b), g ∈ S.arrows a b ↔
      ∃ (ha : a ∈ σ.dom) (hb : b ∈ σ.dom), smul g (σ.toFun ⟨a, ha⟩) (σ.proj_apply _) =
        σ.toFun ⟨b, hb⟩)
    (hK : ∀ {a b : G} (g : a ⟶ b), g ∈ K.arrows a b ↔
      ∃ v ∈ rep, ∃ h : π v = a, smul g v h ∈ rep) : S = K := by
  apply le_antisymm <;> rw [Subgroupoid.le_iff] <;> intro a b g hg
  · rw [hK]; obtain ⟨ha, hb, hsm⟩ := (hS g).mp hg
    exact ⟨σ.toFun ⟨a, ha⟩, hrep ▸ ⟨⟨a, ha⟩, rfl⟩, σ.proj_apply _, hsm ▸ hrep ▸ ⟨⟨b, hb⟩, rfl⟩⟩
  · rw [hS]; obtain ⟨_, hν, hνm, hsm⟩ := (hK g).mp hg; rw [hrep] at hν hsm
    obtain ⟨xa, rfl⟩ := hν; obtain ⟨xb, hxb⟩ := hsm
    have ha_eq : a = xa.1 := hνm.symm.trans (σ.proj_apply xa)
    have hb_eq : b = xb.1 := (hxb ▸ hmom g _ hνm).symm.trans (σ.proj_apply xb)
    refine ⟨ha_eq ▸ xa.2, hb_eq ▸ xb.2, ?_⟩
    exact (hcong g (congrArg σ.toFun (Subtype.ext ha_eq)) _ _).trans
      (hxb.symm.trans (congrArg σ.toFun (Subtype.ext hb_eq.symm)))

private lemma subgroupoidCast_obj_val {G : Type u} [Groupoid.{v} G] {ι : Type*}
    (K : ι → Subgroupoid G) {i₁ i₂ : ι} (h : i₁ = i₂) (z : (K i₁).objs) :
    (Equiv.cast (congrArg (fun i ↦ ↥(K i).objs) h) z).1 = z.1 := by subst h; rfl

private lemma subgroupoidCast_map_val {G : Type u} [Groupoid.{v} G] {ι : Type*}
    (K : ι → Subgroupoid G) {i₁ i₂ : ι} (h : i₁ = i₂) {z₁ z₂ : (K i₁).objs} (f : z₁ ⟶ z₂) :
    ((groupoidCastFunctor (fun i ↦ ↥(K i).objs) h).map f).1 =
      eqToHom (subgroupoidCast_obj_val K h z₁) ≫ f.1 ≫
        eqToHom (subgroupoidCast_obj_val K h z₂).symm := by
  subst h
  change ((groupoidCastFunctor (fun i ↦ ↥(K i).objs) rfl).map f).1 =
    eqToHom rfl ≫ f.1 ≫ eqToHom rfl
  simp only [groupoidCastFunctor_refl, Functor.id_map, eqToHom_refl, Category.id_comp,
    Category.comp_id]

private lemma graphIso_isTree {Γ Δ : SerreGraph.{w, x}} (e : GraphIso Γ Δ) (hΓ : Γ.IsTree) :
    Δ.IsTree := by
  let _ := Γ.toQuiver; let _ := Δ.toQuiver
  refine (SerreGraph.isTree_iff Δ).mpr
    ⟨e.toHom.connected_of_surjective e.toEquivV.surjective hΓ.connected, ?_⟩
  rw [SerreGraph.isAcyclic_iff]; intro u p hp
  have hq : e.invHom.toPrefunctor.mapPath p = Quiver.Path.nil :=
    hΓ.isAcyclic.eq_of_isReduced
      ((SerreGraph.Hom.isReduced_mapPath_iff _ e.invHom
        (fun _ _ _ h ↦ e.toEquivE.symm.injective h) p).mpr hp)
      (SerreGraph.Path.isReduced_nil Γ (e.invHom.mapV u))
  have hlen : (SerreGraph.Path.darts Δ p).length = 0 := by
    have := congrArg List.length (SerreGraph.Hom.darts_mapPath Δ e.invHom p)
    rw [hq, SerreGraph.Path.darts_nil, List.length_map] at this
    exact this.symm
  cases p with
  | nil => rfl
  | cons q d => simp [SerreGraph.Path.darts_cons] at hlen

private lemma mapPath_darts_of_isTree {Γ Δ : SerreGraph.{w, x}} (f : Γ.Hom Δ)
    (hf : Function.Injective f.mapE) (hΔ : Δ.IsTree) {a b : Γ.V}
    (q : Γ.Path a b) (hq : SerreGraph.Path.IsReduced Γ q)
    (p : Δ.Path (f.mapV a) (f.mapV b)) (hp : SerreGraph.Path.IsReduced Δ p) :
    SerreGraph.Path.darts Δ p = (SerreGraph.Path.darts Γ q).map f.mapE := by
  have hpq := hΔ.isAcyclic.eq_of_isReduced hp
    ((SerreGraph.Hom.isReduced_mapPath_iff _ f (fun _ _ _ h ↦ hf h) q).mpr hq)
  rw [hpq]
  exact SerreGraph.Hom.darts_mapPath _ f q

private lemma eqToHom_self_sandwich {G : Type u} [Groupoid.{v} G] {a b : G} (f : a ⟶ b)
    (ha : a = a) (hb : b = b) : f = eqToHom ha ≫ f ≫ eqToHom hb := by
  simp

private lemma eqToHom_cancel_sandwich {G : Type u} [Groupoid.{v} G]
    {a b c d : G} (f : b ⟶ c) (h1 : a = b) (h2 : c = d) (p1 : b = a) (p2 : d = c) :
    eqToHom p1 ≫ (eqToHom h1 ≫ f ≫ eqToHom h2) ≫ eqToHom p2 = f := by
  subst h1 h2; simp

private lemma eqToHom_sandwich_trans {G : Type u} [Groupoid.{v} G]
    {a b c d e f : G} {u : a ⟶ f} {v : b ⟶ e} {w : c ⟶ d}
    {ha : a = b} {hf : e = f} {hb : b = c} {he : d = e}
    (h1 : u = eqToHom ha ≫ v ≫ eqToHom hf)
    (h2 : v = eqToHom hb ≫ w ≫ eqToHom he) :
    u = eqToHom (ha.trans hb) ≫ w ≫ eqToHom (he.trans hf) := by
  subst ha hf hb he; simp [h1, h2]

private lemma eqToHom_rev_eq {G : Type u} [Groupoid.{v} G] {a b c d : G}
    (h1 : a = b) (h2 : a = c) (h3 : d = c) (h4 : d = b) :
    eqToHom h1 = eqToHom h2 ≫ Groupoid.inv (eqToHom h3) ≫ eqToHom h4 := by
  subst h1 h2 h3; simp

private lemma eqToHom_conj_inv_eq {G : Type u} [Groupoid.{v} G]
    {a b c d x y : G} (f : x ⟶ y)
    (h1 : a = y) (h2 : x = b) (hs : a = d) (h3 : c = x) (h4 : y = d) (ht : c = b) :
    eqToHom h1 ≫ Groupoid.inv f ≫ eqToHom h2 =
      eqToHom hs ≫ Groupoid.inv (eqToHom h3 ≫ f ≫ eqToHom h4) ≫ eqToHom ht := by
  subst h1 h2 hs h3; simp

private lemma eqToHom_conj_inv_inv_eq {G : Type u} [Groupoid.{v} G]
    {a b c d x y : G} (f : x ⟶ y)
    (h1 : a = x) (h2 : y = b) (hs : a = d) (h3 : c = y) (h4 : x = d) (ht : c = b) :
    eqToHom h1 ≫ f ≫ eqToHom h2 =
      eqToHom hs ≫ Groupoid.inv (eqToHom h3 ≫ Groupoid.inv f ≫ eqToHom h4) ≫ eqToHom ht := by
  subst h1 h2 hs h3; simp [Groupoid.inv_eq_inv]

private lemma eqToHom_square_id {G : Type u} [Groupoid.{v} G]
    {a₁ a₂ b₁ b₂ : G} {f : a₁ ⟶ a₂} (h : b₁ ⟶ b₂)
    {h1 : a₁ = b₁} {h2 : b₂ = a₂} (hf : f = eqToHom h1 ≫ h ≫ eqToHom h2)
    (p₂ : a₂ = b₂) (p₁ : a₁ = b₁) :
    f ≫ eqToHom p₂ = eqToHom p₁ ≫ h := by
  subst h1 h2; simp [hf]

private lemma eqToHom_square_conj {G : Type u} [Groupoid.{v} G]
    {a₁ a₂ b₁ b₂ c₁ c₂ : G} {f : a₁ ⟶ a₂} (h : b₁ ⟶ b₂) (g₁ : b₁ ⟶ c₁) (g₂ : b₂ ⟶ c₂)
    {h1 : a₁ = b₁} {h2 : b₂ = a₂} (hf : f = eqToHom h1 ≫ h ≫ eqToHom h2)
    (p₁ : a₁ = b₁) (q₁ : c₁ = c₁) (p₂ : a₂ = b₂) (q₂ : c₂ = c₂) :
    f ≫ (eqToHom p₂ ≫ g₂ ≫ eqToHom q₂) =
      (eqToHom p₁ ≫ g₁ ≫ eqToHom q₁) ≫ (Groupoid.inv g₁ ≫ h ≫ g₂) := by
  subst h1 h2; simp [hf]

private lemma eqToHom_square_conj_inv {G : Type u} [Groupoid.{v} G]
    {a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : G} {f : a₁ ⟶ a₂} {h' : b₁ ⟶ b₂} (h : d₁ ⟶ d₂)
    (g₁ : b₁ ⟶ c₁) (g₂ : b₂ ⟶ c₂)
    {h1 : a₁ = c₁} {h2 : c₂ = a₂}
    (hf : f = eqToHom h1 ≫ (Groupoid.inv g₁ ≫ h' ≫ g₂) ≫ eqToHom h2)
    {r1 : b₁ = d₁} {r2 : d₂ = b₂} (hh' : h' = eqToHom r1 ≫ h ≫ eqToHom r2)
    (p₁ : a₁ = c₁) (q₁ : b₁ = d₁) (p₂ : a₂ = c₂) (q₂ : b₂ = d₂) :
    f ≫ (eqToHom p₂ ≫ Groupoid.inv g₂ ≫ eqToHom q₂) =
      (eqToHom p₁ ≫ Groupoid.inv g₁ ≫ eqToHom q₁) ≫ h := by
  subst h1 h2 r1 r2; simp [hf, hh', Category.assoc]

private lemma exists_active_desingularization {G : Type u} [Groupoid.{v} G]
    {F : SerreGraph.{w, x}} (M : GroupoidGraphAction G F) (hF : M.IsGForest)
    [∀ x : G, Countable {v : F.V // M.vertexAction.momentum v = x}] :
    ∃ D : Desingularization.{u, v, w, x, 0, 0} M,
      (∀ e : D.Γ.E, (D.eSec e).dom = Set.univ ∨
        ((D.eSec e).dom.Nonempty ∧ ∀ {x y : G}, Nonempty (x ⟶ y) →
          x ∈ (D.eSec e).dom → y ∈ (D.eSec e).dom)) ∧
      (∀ (e : D.Γ.E) (x : G), x ∈ (D.eSec e).dom →
        ∃ z : D.𝒢.edgeGroupoid (D.Γ.toGeomEdge e),
          (D.vtxToG (D.Γ.tgt e)).obj ((D.𝒢.α e).obj z) = x) := by
  obtain ⟨τV, hσ0, hdom_sub, hdist_one, hdisjV, hcovV⟩ :=
    exists_compCoherent_parented_partition M (fun x ↦ (hF.2 x).connected)
  let σV : ℕ → PartialSection M.vertexAction.momentum := fun n ↦ propagateV M (τV n)
  let Vset : Set ℕ := {n : ℕ | n = 0 ∨ (σV n).dom.Nonempty}
  have h0V : 0 ∈ Vset := Or.inl rfl
  have hparV : ∀ m : ℕ, m + 1 ∈ Vset → parentIdx m ∈ Vset := fun m hm ↦
    hm.elim (fun h0 ↦ absurd h0 (Nat.succ_ne_zero m)) (fun hne ↦ Or.inr (hne.mono (hdom_sub m)))
  let Tsub := activeTreeGraph Vset
  have hTsub : Tsub.IsTree := activeTreeGraph_isTree Vset h0V hparV
  let eDart : ∀ (m : ℕ) (a : (σV (m + 1)).dom),
      {e : F.E // F.src e = (σV (parentIdx m)).toFun ⟨a.1, hdom_sub m a.2⟩ ∧
        F.tgt e = (σV (m + 1)).toFun a} := fun m a ↦
    let hex := existsUnique_dart_of_dist_eq_one hF.isForest (hdist_one m a (hdom_sub m a.2))
    ⟨hex.choose, hex.choose_spec.1⟩
  let eSecTree : Tsub.E → PartialSection M.momentumE := fun ⟨⟨⟨n, b⟩, hn⟩, _⟩ ↦
    Nat.casesOn (motive := fun k ↦ 1 ≤ k → PartialSection M.momentumE) n
      (fun h0 ↦ False.elim (Nat.not_succ_le_zero 0 h0))
      (fun m _ ↦ Bool.casesOn b
        { dom := (σV (parentIdx m)).dom ∩ (σV (m + 1)).dom
          toFun a := (eDart m ⟨a.1, a.2.2⟩).1
          proj_apply a := (M.momentumE_def _).trans
            ((congrArg M.vertexAction.momentum (eDart m ⟨a.1, a.2.2⟩).2.1).trans
              ((σV (parentIdx m)).proj_apply _)) }
        { dom := (σV (m + 1)).dom ∩ (σV (parentIdx m)).dom
          toFun a := F.rev (eDart m ⟨a.1, a.2.1⟩).1
          proj_apply a := (M.momentumE_rev _).trans ((M.momentumE_def _).trans
            ((congrArg M.vertexAction.momentum (eDart m ⟨a.1, a.2.1⟩).2.1).trans
              ((σV (parentIdx m)).proj_apply _))) })
      hn
  have heSecTree_dom : ∀ e : Tsub.E,
      (eSecTree e).dom = (σV (Tsub.src e).1).dom ∩ (σV (Tsub.tgt e).1).dom := by
    rintro ⟨⟨⟨n, b⟩, hn⟩, _⟩; cases n with
    | zero => exact absurd hn (by omega)
    | succ m => cases b <;> rfl
  have heSecTree_rev : ∀ (e : Tsub.E) (a : (eSecTree e).dom)
      (ha : a.1 ∈ (eSecTree (Tsub.rev e)).dom),
      F.rev ((eSecTree e).toFun a) = (eSecTree (Tsub.rev e)).toFun ⟨a.1, ha⟩ := by
    rintro ⟨⟨⟨n, b⟩, hn⟩, _⟩ a _; cases n with
    | zero => exact absurd hn (by omega)
    | succ m => cases b with | false => rfl | true => exact F.rev_rev _
  have heSecTree_src : ∀ (e : Tsub.E) (a : (eSecTree e).dom) (ha : a.1 ∈ (σV (Tsub.src e).1).dom),
      F.src ((eSecTree e).toFun a) = (σV (Tsub.src e).1).toFun ⟨a.1, ha⟩ := by
    rintro ⟨⟨⟨n, b⟩, hn⟩, _⟩ a _; cases n with
    | zero => exact absurd hn (by omega)
    | succ m => cases b with
      | false => exact (eDart m _).2.1
      | true => exact (F.src_rev _).trans (eDart m _).2.2
  have heSecTree_tgt : ∀ (e : Tsub.E) (a : (eSecTree e).dom) (ha : a.1 ∈ (σV (Tsub.tgt e).1).dom),
      F.tgt ((eSecTree e).toFun a) = (σV (Tsub.tgt e).1).toFun ⟨a.1, ha⟩ := by
    rintro ⟨⟨⟨n, b⟩, hn⟩, _⟩ a _; cases n with
    | zero => exact absurd hn (by omega)
    | succ m => cases b with
      | false => exact (eDart m _).2.2
      | true => exact (F.tgt_rev _).trans (eDart m _).2.1
  have hcovV_sub : (⋃ v : Tsub.V, M.vertexAction.saturation (σV v.1).range) = Set.univ := by
    rw [← hcovV]; refine Set.Subset.antisymm
      (Set.iUnion_subset fun v ↦
        Set.subset_iUnion (fun n : ℕ ↦ M.vertexAction.saturation (σV n).range) v.1)
      (Set.iUnion_subset fun n ↦ ?_)
    by_cases hne : (σV n).dom.Nonempty
    · exact Set.subset_iUnion (fun v : Tsub.V ↦ M.vertexAction.saturation (σV v.1).range)
        ⟨n, Or.inr hne⟩
    · rintro _ ⟨_, ⟨a, _⟩, _⟩; exact absurd ⟨a.1, a.2⟩ hne
  have hdisjV_sub : Pairwise fun v w : Tsub.V ↦
      Disjoint (M.vertexAction.saturation (σV v.1).range)
        (M.vertexAction.saturation (σV w.1).range) :=
    fun _ _ hne ↦ hdisjV (Subtype.coe_ne_coe.mpr hne)
  obtain ⟨OF, hOF, hOF_inv⟩ := exists_invariant_orientation M hF.1
  obtain ⟨NE, hNE⟩ := exists_edge_fiber_injection M hF
  let STree : Set F.E := ⋃ e : Tsub.E, M.edgeSaturation (eSecTree e).range
  have hSTree_inv : ∀ {e₁ e₂ : F.E}, M.edgeOrbitRel.r e₁ e₂ → (e₁ ∈ STree ↔ e₂ ∈ STree) :=
    fun h ↦ ⟨fun h1 ↦ by
      obtain ⟨e, he⟩ := Set.mem_iUnion.mp h1
      exact Set.mem_iUnion.mpr ⟨e, edgeSat_closed M _ h he⟩,
      fun h2 ↦ by
      obtain ⟨e, he⟩ := Set.mem_iUnion.mp h2
      exact Set.mem_iUnion.mpr ⟨e, edgeSat_closed M _ (M.edgeOrbitRel.symm h) he⟩⟩
  have hSTree_rev : ∀ {ε : F.E}, ε ∈ STree → F.rev ε ∈ STree := fun {ε} hε ↦ by
    obtain ⟨e, _, ⟨a, rfl⟩, horb⟩ := Set.mem_iUnion.mp hε
    have ha' : a.1 ∈ (eSecTree (Tsub.rev e)).dom := by
      have hd := heSecTree_dom e; have hdr := heSecTree_dom (Tsub.rev e)
      rw [Tsub.src_rev, Tsub.tgt_rev, Set.inter_comm] at hdr
      have hdom_eq : (eSecTree (Tsub.rev e)).dom = (eSecTree e).dom := hdr.trans hd.symm
      rw [hdom_eq]; exact a.2
    exact Set.mem_iUnion.mpr ⟨Tsub.rev e, (eSecTree (Tsub.rev e)).toFun ⟨a.1, ha'⟩, ⟨_, rfl⟩,
      heSecTree_rev e a ha' ▸ edgeOrbit_rev M horb⟩
  let Cpos : Set F.E := {ε : F.E | ε ∉ STree ∧ ε ∈ OF}
  have hCpos_inv : ∀ {e₁ e₂ : F.E}, M.edgeOrbitRel.r e₁ e₂ → (e₁ ∈ Cpos ↔ e₂ ∈ Cpos) :=
    fun h ↦ and_congr (not_congr (hSTree_inv h)) (hOF_inv h)
  let Cvw : Tsub.V → Tsub.V → Set F.E := fun v w ↦
    {ε : F.E | ε ∈ Cpos ∧ F.src ε ∈ (σV v.1).range ∧
      F.tgt ε ∈ M.vertexAction.saturation (σV w.1).range}
  have hCvw_part : ∀ (v w : Tsub.V), ∃ τ : ℕ → PartialSection M.momentumE,
      let σ := fun i ↦ propagateE M (τ i)
      (∀ i, (σ i).range ⊆ Cvw v w) ∧
      Pairwise (fun i j ↦
        Disjoint (M.edgeSaturation (σ i).range) (M.edgeSaturation (σ j).range)) ∧
      (⋃ i, M.edgeSaturation (σ i).range) = M.edgeSaturation (Cvw v w) := fun v w ↦ by
    refine exists_compCoherent_edge_partition M NE hNE (Cvw v w) ?_ ?_
    · intro e ⟨heC, ⟨a, ha⟩, ⟨u, hu, hru⟩⟩ hb x hx
      have horb := edgeOrbit_smulE M (eqToHom hx.symm ≫ connHom x) e rfl
      refine ⟨(hCpos_inv horb).mp heC, ?_,
        ⟨u, hu, M.vertexAction.orbitRel.trans hru (edgeOrbit_tgt M horb)⟩⟩
      have hax : a.1 = M.momentumE e :=
        ((σV v.1).proj_apply a).symm.trans (congrArg M.vertexAction.momentum ha)
      have hx_dom : x ∈ (σV v.1).dom := by
        rw [mem_propagateV_dom, hx, ← hb]
        exact (mem_propagateV_dom M (τV v.1)).mp (hax ▸ a.2)
      have hb_dom : basePt x ∈ (σV v.1).dom := propagateV_dom_basePt M (τV v.1) hx_dom
      refine ⟨⟨x, hx_dom⟩, ?_⟩
      rw [M.src_smulE]
      have ha_eq : F.src e = (σV v.1).toFun ⟨basePt x, hb_dom⟩ :=
        ha.symm.trans (congrArg (σV v.1).toFun (Subtype.ext (hax.trans hx.symm)))
      exact ((M.vertexAction.smul_congr hx.symm rfl (by simp) ha_eq _ _).trans
        (propagateV_smul_connHom M (τV v.1) hx_dom hb_dom)).symm
    · intro e ⟨heC, ⟨a, ha⟩, ⟨u, hu, hru⟩⟩
      have horb := edgeOrbit_smulE M (Groupoid.inv (connHom (M.momentumE e))) e rfl
      have hax : a.1 = M.momentumE e :=
        ((σV v.1).proj_apply a).symm.trans (congrArg M.vertexAction.momentum ha)
      have hb_dom : basePt (M.momentumE e) ∈ (σV v.1).dom :=
        propagateV_dom_basePt M (τV v.1) (hax ▸ a.2)
      refine ⟨(hCpos_inv horb).mp heC, ⟨⟨basePt (M.momentumE e), hb_dom⟩, ?_⟩,
        ⟨u, hu, M.vertexAction.orbitRel.trans hru (edgeOrbit_tgt M horb)⟩⟩
      rw [M.src_smulE]
      have ha_eq : F.src e = (σV v.1).toFun ⟨M.momentumE e, hax ▸ a.2⟩ :=
        ha.symm.trans (congrArg (σV v.1).toFun (Subtype.ext hax))
      exact ((M.vertexAction.smul_congr rfl rfl (by simp)
        (ha_eq.trans (propagateV_smul_connHom M (τV v.1) (hax ▸ a.2) hb_dom).symm) _ _).trans
        (M.vertexAction.groupoidInv_smul_smul _ _ _)).symm
  choose τE hτE_sub hτE_disj hτE_cov using hCvw_part
  let σE : Tsub.V → Tsub.V → ℕ → PartialSection M.momentumE := fun v w i ↦ propagateE M (τE v w i)
  let PosEdge : Type 0 := {p : Tsub.V × Tsub.V × ℕ // (σE p.1 p.2.1 p.2.2).dom.Nonempty}
  let Γ : SerreGraph.{0, 0} :=
    { V := Tsub.V, E := Tsub.E ⊕ (PosEdge × Bool)
      src := fun | Sum.inl e => Tsub.src e | Sum.inr (p, false) => p.1.1
                 | Sum.inr (p, true) => p.1.2.1
      rev := fun | Sum.inl e => Sum.inl (Tsub.rev e) | Sum.inr (p, b) => Sum.inr (p, !b)
      rev_rev := by
        rintro (e | ⟨p, b⟩)
        · simp [Tsub.rev_rev]
        · cases b <;> rfl
      rev_ne := by
        rintro (e | ⟨p, b⟩) h
        · exact Tsub.rev_ne e (Sum.inl.inj h)
        · have hb := congrArg Prod.snd (Sum.inr.inj h); cases b <;> cases hb }
  let orient : Set Γ.E :=
    {e : Γ.E | match e with | Sum.inl d => d.1.1.2 = false | Sum.inr (_, b) => b = false}
  have hO : Γ.IsOrientation orient := by
    rw [SerreGraph.isOrientation_iff]
    rintro (⟨⟨⟨_, b⟩, _⟩, _⟩ | ⟨p, b⟩) <;> cases b <;> simp [orient, Γ, Tsub]
  have hT_rev : ∀ e ∈ Set.range (Sum.inl : Tsub.E → Γ.E), Γ.rev e ∈ Set.range Sum.inl := by
    rintro _ ⟨e, rfl⟩; exact ⟨Tsub.rev e, rfl⟩
  let treeIso : GraphIso Tsub (Γ.restrict (Set.range Sum.inl) hT_rev) :=
    { toHom := { mapV := id, mapE := fun e ↦ ⟨Sum.inl e, ⟨e, rfl⟩⟩, map_src := fun _ ↦ rfl,
                 map_rev := fun _ ↦ rfl }
      invHom := { mapV := id, mapE := fun d ↦ d.2.choose,
                  map_src := fun d ↦ congrArg Γ.src d.2.choose_spec
                  map_rev := fun d ↦ Sum.inl.inj <|
                    ((Γ.restrict (Set.range Sum.inl) hT_rev).rev d).2.choose_spec.trans
                      (congrArg Γ.rev d.2.choose_spec).symm }
      left_inv := SerreGraph.Hom.ext Tsub
        (by simp [SerreGraph.Hom.comp_mapV, SerreGraph.Hom.id_mapV])
        (by
          simp only [SerreGraph.Hom.comp_mapE, SerreGraph.Hom.id_mapE]
          exact funext fun e ↦
            Sum.inl.inj (⟨e, rfl⟩ : ∃ x, Sum.inl x = Sum.inl e).choose_spec)
      right_inv := SerreGraph.Hom.ext _
        (by simp [SerreGraph.Hom.comp_mapV, SerreGraph.Hom.id_mapV])
        (by
          simp only [SerreGraph.Hom.comp_mapE, SerreGraph.Hom.id_mapE]
          exact funext fun d ↦ Subtype.ext d.2.choose_spec) }
  have hT_isTree : (Γ.restrict (Set.range Sum.inl) hT_rev).IsTree := graphIso_isTree treeIso hTsub
  let T : Γ.SpanningTree := ⟨Set.range Sum.inl, hT_rev, hT_isTree⟩
  let vSec : Γ.V → PartialSection M.vertexAction.momentum := fun v ↦ σV v.1
  let eSec : Γ.E → PartialSection M.momentumE
    | Sum.inl e => eSecTree e
    | Sum.inr (p, false) => σE p.1.1 p.1.2.1 p.1.2.2
    | Sum.inr (p, true) =>
      { dom := (σE p.1.1 p.1.2.1 p.1.2.2).dom
        toFun a := F.rev ((σE p.1.1 p.1.2.1 p.1.2.2).toFun a)
        proj_apply a := (M.momentumE_rev _).trans ((σE p.1.1 p.1.2.1 p.1.2.2).proj_apply a) }
  have heSec_dom_rev : ∀ e : Γ.E, (eSec (Γ.rev e)).dom = (eSec e).dom := by
    rintro (e | ⟨p, b⟩)
    · change (eSecTree (Tsub.rev e)).dom = (eSecTree e).dom
      rw [heSecTree_dom (Tsub.rev e), heSecTree_dom e, Tsub.src_rev, Tsub.tgt_rev, Set.inter_comm]
    · cases b <;> rfl
  have heSec_rev : ∀ (e : Γ.E) (a : (eSec e).dom) (ha : a.1 ∈ (eSec (Γ.rev e)).dom),
      F.rev ((eSec e).toFun a) = (eSec (Γ.rev e)).toFun ⟨a.1, ha⟩ := by
    rintro (e | ⟨p, b⟩) a ha; · exact heSecTree_rev e a ha
    · cases b with | false => rfl | true => exact F.rev_rev _
  have heSec_src_orient : ∀ {e : Γ.E}, e ∈ orient →
      (eSec e).dom ⊆ (vSec (Γ.src e)).dom ∧
      ∀ (a : (eSec e).dom) (hs : a.1 ∈ (vSec (Γ.src e)).dom),
        F.src ((eSec e).toFun a) = (vSec (Γ.src e)).toFun ⟨a.1, hs⟩ := by
    rintro (e | ⟨p, b⟩) ho
    · exact ⟨fun _ ha ↦ (heSecTree_dom e ▸ ha).1, fun a hs ↦ heSecTree_src e a hs⟩
    · cases b with
      | true => cases ho
      | false =>
        have hsub := hτE_sub p.1.1 p.1.2.1 p.1.2.2
        refine ⟨fun a ha ↦ ?_, fun a hs ↦ ?_⟩
        · obtain ⟨y, hy⟩ := (hsub ⟨⟨a, ha⟩, rfl⟩).2.1
          have hmom : y.1 = a := ((vSec p.1.1).proj_apply y).symm.trans
            ((congrArg M.vertexAction.momentum hy).trans
              ((σE p.1.1 p.1.2.1 p.1.2.2).proj_apply ⟨a, ha⟩))
          exact hmom ▸ y.2
        · obtain ⟨y, hy⟩ := (hsub ⟨a, rfl⟩).2.1
          have hmom : y.1 = a.1 := ((vSec p.1.1).proj_apply y).symm.trans
            ((congrArg M.vertexAction.momentum hy).trans ((σE p.1.1 p.1.2.1 p.1.2.2).proj_apply a))
          exact hy.symm.trans (congrArg (vSec p.1.1).toFun (Subtype.ext hmom))
  have hex_gPos : ∀ (p : PosEdge) (a : (σE p.1.1 p.1.2.1 p.1.2.2).dom),
      ∃ (ht : a.1 ∈ (vSec p.1.2.1).dom) (g : a.1 ⟶ a.1),
        M.vertexAction.smul g (F.tgt ((σE p.1.1 p.1.2.1 p.1.2.2).toFun a))
          ((M.momentumE_eq_momentum_tgt _).symm.trans ((σE p.1.1 p.1.2.1 p.1.2.2).proj_apply a)) =
        (vSec p.1.2.1).toFun ⟨a.1, ht⟩ := fun p a ↦ by
    obtain ⟨ht, g, hg⟩ := propagateV_isotropy M (τV p.1.2.1.1)
      (hτE_sub p.1.1 p.1.2.1 p.1.2.2 ⟨a, rfl⟩).2.2
    have hmom : M.vertexAction.momentum (F.tgt ((σE p.1.1 p.1.2.1 p.1.2.2).toFun a)) = a.1 :=
      (M.momentumE_eq_momentum_tgt _).symm.trans ((σE p.1.1 p.1.2.1 p.1.2.2).proj_apply a)
    refine ⟨hmom ▸ ht, eqToHom hmom.symm ≫ g ≫ eqToHom hmom,
      (M.vertexAction.smul_congr hmom.symm hmom.symm (by simp [Category.assoc]) rfl _ _).trans
        (hg.trans (congrArg (vSec p.1.2.1).toFun (Subtype.ext hmom)))⟩
  choose htPos gPos hgPos using hex_gPos
  have hstab_rev : ∀ e : Γ.E,
      M.edgeSectionStabilizer (eSec (Γ.rev e)) = M.edgeSectionStabilizer (eSec e) := fun e ↦
    edgeSecStab_eq_of_rev (heSec_dom_rev e).symm (fun a h₁ h₂ ↦ heSec_rev e ⟨a, h₁⟩ h₂)
  let geomStab : Γ.GeomEdge → Subgroupoid G :=
    SerreGraph.GeomEdge.lift Γ (fun e ↦ M.edgeSectionStabilizer (eSec e)) hstab_rev
  have hgeomStab : ∀ e : Γ.E, geomStab (Γ.toGeomEdge e) = M.edgeSectionStabilizer (eSec e) :=
    SerreGraph.GeomEdge.lift_toGeomEdge Γ _ hstab_rev
  have htree_le_tgt : ∀ e : Tsub.E,
      geomStab (Γ.toGeomEdge (Sum.inl e)) ≤
        M.vertexAction.sectionStabilizer (vSec (Tsub.tgt e)) := by
    intro e; rw [hgeomStab, Subgroupoid.le_iff]; intro a b k hk
    rw [M.mem_edgeSectionStabilizer_arrows_iff] at hk
    obtain ⟨ha, hb, hk⟩ := hk
    have hat := (heSecTree_dom e ▸ ha).2; have hbt := (heSecTree_dom e ▸ hb).2
    refine ⟨hat, hbt, ((M.vertexAction.smul_congr rfl rfl (by simp)
      (heSecTree_tgt e ⟨a, ha⟩ hat).symm _ _).trans (M.tgt_smulE k _ _).symm).trans
      ((congrArg F.tgt hk).trans (heSecTree_tgt e ⟨b, hb⟩ hbt))⟩
  have hneg_le_tgt : ∀ p : PosEdge,
      geomStab (Γ.toGeomEdge (Sum.inr (p, true))) ≤
        M.vertexAction.sectionStabilizer (vSec p.1.1) := by
    intro p; rw [hgeomStab, Subgroupoid.le_iff]; intro a b k hk
    rw [M.mem_edgeSectionStabilizer_arrows_iff] at hk
    obtain ⟨ha, hb, hk⟩ := hk
    have hsrc := heSec_src_orient (e := Sum.inr (p, false)) rfl
    have hat := hsrc.1 ha; have hbt := hsrc.1 hb
    have hta : F.tgt ((eSec (Sum.inr (p, true))).toFun ⟨a, ha⟩) = (vSec p.1.1).toFun ⟨a, hat⟩ :=
      (F.tgt_rev _).trans (hsrc.2 ⟨a, ha⟩ hat)
    have htb : F.tgt ((eSec (Sum.inr (p, true))).toFun ⟨b, hb⟩) = (vSec p.1.1).toFun ⟨b, hbt⟩ :=
      (F.tgt_rev _).trans (hsrc.2 ⟨b, hb⟩ hbt)
    refine ⟨hat, hbt, ((M.vertexAction.smul_congr rfl rfl (by simp) hta.symm _ _).trans
      (M.tgt_smulE k _ _).symm).trans ((congrArg F.tgt hk).trans htb)⟩
  have hPos_dom : ∀ (p : PosEdge) (z : (geomStab (Γ.toGeomEdge (Sum.inr (p, false)))).objs),
      z.1 ∈ (σE p.1.1 p.1.2.1 p.1.2.2).dom := fun p z ↦ by
    have h1 : (geomStab (Γ.toGeomEdge (Sum.inr (p, false)))).objs =
        (σE p.1.1 p.1.2.1 p.1.2.2).dom := by
      rw [hgeomStab (Sum.inr (p, false)), M.edgeSectionStabilizer_objs]
    exact h1 ▸ z.2
  let F0Pos : ∀ p : PosEdge, (geomStab (Γ.toGeomEdge (Sum.inr (p, false)))).objs →
      (M.vertexAction.sectionStabilizer (vSec p.1.2.1)).objs := fun p z ↦
    ⟨z.1, by rw [M.vertexAction.sectionStabilizer_objs]; exact htPos p ⟨z.1, hPos_dom p z⟩⟩
  let gPosObj : ∀ p : PosEdge, ∀ z : (geomStab (Γ.toGeomEdge (Sum.inr (p, false)))).objs,
      z.1 ⟶ (F0Pos p z).1 := fun p z ↦
    gPos p ⟨z.1, hPos_dom p z⟩
  have hPos_mem : ∀ (p : PosEdge) {z₁ z₂ : (geomStab (Γ.toGeomEdge (Sum.inr (p, false)))).objs}
      (k : z₁ ⟶ z₂),
      Groupoid.inv (gPosObj p z₁) ≫ k.1 ≫ gPosObj p z₂ ∈
        (M.vertexAction.sectionStabilizer (vSec p.1.2.1)).arrows (F0Pos p z₁).1 (F0Pos p z₂).1 := by
    intro p z₁ z₂ k
    have hk : k.1 ∈ (M.edgeSectionStabilizer (σE p.1.1 p.1.2.1 p.1.2.2)).arrows z₁.1 z₂.1 :=
      hgeomStab (Sum.inr (p, false)) ▸ k.2
    rw [M.mem_edgeSectionStabilizer_arrows_iff] at hk
    obtain ⟨ha, hb, hsm⟩ := hk
    refine ⟨htPos p ⟨z₁.1, ha⟩, htPos p ⟨z₂.1, hb⟩, ?_⟩
    have hinv : M.vertexAction.smul (Groupoid.inv (gPosObj p z₁))
        ((vSec p.1.2.1).toFun ⟨z₁.1, htPos p ⟨z₁.1, ha⟩⟩) ((vSec _).proj_apply _) =
        F.tgt ((σE p.1.1 p.1.2.1 p.1.2.2).toFun ⟨z₁.1, ha⟩) :=
      (M.vertexAction.smul_congr rfl rfl (by simp; rfl) (hgPos p ⟨z₁.1, ha⟩).symm _ _).trans
        (M.vertexAction.groupoidInv_smul_smul _ _ _)
    have hk_tgt : M.vertexAction.smul k.1
        (F.tgt ((σE p.1.1 p.1.2.1 p.1.2.2).toFun ⟨z₁.1, ha⟩)) _ =
        F.tgt ((σE p.1.1 p.1.2.1 p.1.2.2).toFun ⟨z₂.1, hb⟩) :=
      (M.tgt_smulE k.1 _ _).symm.trans (congrArg F.tgt hsm)
    calc M.vertexAction.smul (Groupoid.inv (gPosObj p z₁) ≫ k.1 ≫ gPosObj p z₂)
          ((vSec p.1.2.1).toFun ⟨z₁.1, htPos p ⟨z₁.1, ha⟩⟩) ((vSec _).proj_apply _)
        = M.vertexAction.smul (k.1 ≫ gPosObj p z₂)
            (M.vertexAction.smul (Groupoid.inv (gPosObj p z₁))
              ((vSec p.1.2.1).toFun ⟨z₁.1, htPos p ⟨z₁.1, ha⟩⟩) ((vSec _).proj_apply _)) _ :=
          M.vertexAction.comp_smul _ _ _ _
      _ = M.vertexAction.smul (k.1 ≫ gPosObj p z₂)
            (F.tgt ((σE p.1.1 p.1.2.1 p.1.2.2).toFun ⟨z₁.1, ha⟩)) _ :=
          M.vertexAction.smul_congr rfl rfl (by simp) hinv _ _
      _ = M.vertexAction.smul (gPosObj p z₂)
            (M.vertexAction.smul k.1
              (F.tgt ((σE p.1.1 p.1.2.1 p.1.2.2).toFun ⟨z₁.1, ha⟩)) _) _ :=
          M.vertexAction.comp_smul _ _ _ _
      _ = M.vertexAction.smul (gPosObj p z₂)
            (F.tgt ((σE p.1.1 p.1.2.1 p.1.2.2).toFun ⟨z₂.1, hb⟩)) _ :=
          M.vertexAction.smul_congr rfl rfl (by simp) hk_tgt _ _
      _ = (vSec p.1.2.1).toFun ⟨z₂.1, htPos p ⟨z₂.1, hb⟩⟩ :=
          hgPos p ⟨z₂.1, hb⟩
  let 𝒢 : GraphOfGroupoids.{0, 0, u, v, u, v} Γ :=
    { vertexGroupoid := fun v ↦ (M.vertexAction.sectionStabilizer (vSec v)).objs
      edgeGroupoid := fun y ↦ (geomStab y).objs
      α := fun | Sum.inl e => Subgroupoid.inclusion (htree_le_tgt e)
               | Sum.inr (p, false) => conjFunctor (F0Pos p) (gPosObj p) (hPos_mem p)
               | Sum.inr (p, true) => Subgroupoid.inclusion (hneg_le_tgt p)
      α_totalMap_injective := by
        rintro (e | ⟨p, b⟩)
        · exact (totalMap_injective_iff_obj_injective_and_faithful _).mpr
            ⟨Subgroupoid.inclusion_inj_on_objects _,
              ⟨fun h ↦ Subgroupoid.inclusion_faithful _ _ _ h⟩⟩
        · cases b with
          | false =>
            exact conjFunctor_totalMap_injective (F₀ := F0Pos p)
              (fun _ _ h ↦ Subtype.ext (congrArg (fun u ↦ u.1) h)) (gPosObj p) (hPos_mem p)
          | true =>
            exact (totalMap_injective_iff_obj_injective_and_faithful _).mpr
              ⟨Subgroupoid.inclusion_inj_on_objects _,
                ⟨fun h ↦ Subgroupoid.inclusion_faithful _ _ _ h⟩⟩ }
  -- Build `TreeOfRepresentatives 𝒢T T.isTree M` directly on `ΓT = Γ.restrict T.darts T.rev_mem`
  let ΓT := Γ.restrict T.darts T.rev_mem
  let 𝒢T := 𝒢.restrictSpanningTree T
  have heSecT_dom : ∀ d : ΓT.E,
      (eSec d.1).dom = (vSec (ΓT.src d)).dom ∩ (vSec (ΓT.tgt d)).dom := fun d ↦ by
    obtain ⟨e, he⟩ := d.2
    change (eSec d.1).dom = (vSec (Γ.src d.1)).dom ∩ (vSec (Γ.tgt d.1)).dom
    rw [← he]; exact heSecTree_dom e
  have heSecT_src : ∀ (d : ΓT.E) (a : (eSec d.1).dom) (ha : a.1 ∈ (vSec (ΓT.src d)).dom),
      F.src ((eSec d.1).toFun a) = (vSec (ΓT.src d)).toFun ⟨a.1, ha⟩ := by
    rintro ⟨dval, ⟨e, he⟩⟩ a ha; dsimp only at he ⊢; subst he; exact heSecTree_src e a ha
  have heSecT_tgt : ∀ (d : ΓT.E) (a : (eSec d.1).dom) (ha : a.1 ∈ (vSec (ΓT.tgt d)).dom),
      F.tgt ((eSec d.1).toFun a) = (vSec (ΓT.tgt d)).toFun ⟨a.1, ha⟩ := by
    rintro ⟨dval, ⟨e, he⟩⟩ a ha; dsimp only at he ⊢; subst he; exact heSecTree_tgt e a ha
  have hdom_sub_orientT : ∀ {d : ΓT.E}, d.1 ∈ orient →
      (vSec (ΓT.tgt d)).dom ⊆ (vSec (ΓT.src d)).dom := fun {d} hd ↦ by
    obtain ⟨e, he⟩ := d.2; change (vSec (Γ.tgt d.1)).dom ⊆ (vSec (Γ.src d.1)).dom
    have hd' : Sum.inl e ∈ orient := he ▸ hd; rw [← he]
    rcases e with ⟨⟨⟨n, b⟩, hn⟩, _⟩; cases n with
    | zero => exact absurd hn (by omega)
    | succ m => cases b with | false => exact hdom_sub m | true => cases hd'
  have horient_from_rootT : ∀ {w : ΓT.V} {p : ΓT.Path ⟨0, h0V⟩ w},
      SerreGraph.Path.IsReduced ΓT p → ∀ d ∈ SerreGraph.Path.darts ΓT p, d.1 ∈ orient := by
    intro w p hp d hd
    obtain ⟨q, hq⟩ := activeTreeGraph_path_to_zero Vset h0V hparV w
    have hq_red : SerreGraph.Path.IsReduced Tsub q := by
      rw [SerreGraph.Path.isReduced_iff_isChain, List.isChain_iff_getElem]
      intro i hi h1
      have hbad : (SerreGraph.Path.darts Tsub q)[i + 1].1.1.2 = true := by
        rw [h1]; change !(SerreGraph.Path.darts Tsub q)[i].1.1.2 = true
        rw [hq _ (List.getElem_mem (Nat.lt_of_succ_lt hi))]; rfl
      rw [hq _ (List.getElem_mem hi)] at hbad; cases hbad
    rw [mapPath_darts_of_isTree treeIso.toHom treeIso.toEquivE.injective T.isTree
      q hq_red p hp] at hd
    obtain ⟨e, heq, rfl⟩ := List.mem_map.mp hd; exact hq e heq
  have hα_val : ∀ (e : Γ.E) (z : 𝒢.edgeGroupoid (Γ.toGeomEdge e)), ((𝒢.α e).obj z).1 = z.1 := by
    rintro (e | ⟨p, b⟩) z
    · rfl
    · cases b <;> rfl
  have hαSrc_val : ∀ (e : Γ.E) (z : 𝒢.edgeGroupoid (Γ.toGeomEdge e)),
      ((𝒢.αSrc e).obj z).1 = z.1 := fun e z ↦ by
    rw [GraphOfGroupoids.αSrc_obj,
      subgroupoidCast_obj_val (fun v ↦ M.vertexAction.sectionStabilizer (vSec v)) (Γ.tgt_rev e),
      hα_val, subgroupoidCast_obj_val geomStab (Γ.toGeomEdge_rev e).symm]
  have hαT_val : ∀ (d : ΓT.E) (z : 𝒢T.edgeGroupoid (ΓT.toGeomEdge d)),
      ((𝒢T.α d).obj z).1 = z.1 :=
    fun d z ↦ (hα_val d.1 _).trans
      (subgroupoidCast_obj_val geomStab (SerreGraph.GeomEdge.lift_toGeomEdge _ _ _ d) z)
  have hαSrcT_val : ∀ (d : ΓT.E) (z : 𝒢T.edgeGroupoid (ΓT.toGeomEdge d)),
      ((𝒢T.αSrc d).obj z).1 = z.1 := fun d z ↦ by
    have hcV : ∀ {u v : ΓT.V} (h : u = v) (w : 𝒢T.vertexGroupoid u),
        (Equiv.cast (congrArg 𝒢T.vertexGroupoid h) w).1 = w.1 := by rintro u _ rfl _; rfl
    have hcE : ∀ {y₁ y₂ : ΓT.GeomEdge} (h : y₁ = y₂) (w : 𝒢T.edgeGroupoid y₁),
        (Equiv.cast (congrArg 𝒢T.edgeGroupoid h) w).1 = w.1 := by rintro y _ rfl _; rfl
    rw [GraphOfGroupoids.αSrc_obj, hcV (ΓT.tgt_rev d), hαT_val, hcE (ΓT.toGeomEdge_rev d).symm]
  let P := 𝒢T.toGraphOfPartialIsos
  have hgeT_objs : ∀ d : ΓT.E,
      (geomStab (SerreGraph.GeomEdge.lift ΓT (fun f ↦ Γ.toGeomEdge f.1)
        (fun f ↦ Γ.toGeomEdge_rev f.1) (ΓT.toGeomEdge d))).objs = (eSec d.1).dom := fun d ↦ by
    rw [SerreGraph.GeomEdge.lift_toGeomEdge, hgeomStab d.1, M.edgeSectionStabilizer_objs]
  have hfd_dom : ∀ d : (P.forest T.isTree).E,
      (d.2.choose_spec.choose).1 ∈ (eSec d.2.choose.1).dom := fun d ↦ by
    obtain ⟨⟨z, hzx⟩, -, -⟩ := d.2.choose_spec.choose_spec
    exact (hzx ▸ (hαSrcT_val d.2.choose z).symm) ▸ (hgeT_objs d.2.choose ▸ z.2)
  have hedgeIso_val : ∀ (d : ΓT.E) (x : (P.edgeIso d).dom),
      ((P.edgeIso d).toEquiv x).1.1 = x.1.1 := fun d x ↦ by
    obtain ⟨z, hzx⟩ := x.2
    let eSrc := Equiv.ofInjective (𝒢T.αSrc d).obj (𝒢T.αSrc_obj_injective d)
    have hval : ((P.edgeIso d).toEquiv x).1 = (𝒢T.α d).obj z := by
      change (Equiv.ofInjective (𝒢T.α d).obj (𝒢T.α_obj_injective d) (eSrc.symm x)).1 = _
      rw [eSrc.symm_apply_eq.mpr (Subtype.ext hzx.symm)]; rfl
    rw [hval, hαT_val d z, ← hzx]; exact (hαSrcT_val d z).symm
  have heSecT_congr : ∀ {d₁ d₂ : ΓT.E} (hd : d₁ = d₂) {a₁ a₂ : G}
      (ha₁ : a₁ ∈ (eSec d₁.1).dom) (ha₂ : a₂ ∈ (eSec d₂.1).dom) (ha : a₁ = a₂),
      (eSec d₁.1).toFun ⟨a₁, ha₁⟩ = (eSec d₂.1).toFun ⟨a₂, ha₂⟩ := by
    rintro d _ rfl a _ _ _ rfl; rfl
  let Rhom : (P.forest T.isTree).Hom F :=
    { mapV := fun u ↦ (vSec u.1).toFun ⟨u.2.1, (M.vertexAction.sectionStabilizer_objs _ ▸ u.2.2)⟩
      mapE := fun d ↦ (eSec d.2.choose.1).toFun ⟨(d.2.choose_spec.choose).1, hfd_dom d⟩
      map_src := fun d ↦ by
        obtain ⟨_, hd2, -⟩ := d.2.choose_spec.choose_spec
        have hx' := hfd_dom d
        rw [heSecT_src d.2.choose ⟨_, hx'⟩ (heSecT_dom d.2.choose ▸ hx').1]
        have hsrc : (P.forest T.isTree).src d = ⟨ΓT.src d.2.choose, d.2.choose_spec.choose⟩ := hd2
        rw [hsrc]
      map_rev := fun d ↦ by
        let e := d.2.choose; let x := d.2.choose_spec.choose
        obtain ⟨hx, hd2, hd1⟩ := d.2.choose_spec.choose_spec
        let d' := (P.forest T.isTree).rev d
        let e' := d'.2.choose; let x' := d'.2.choose_spec.choose
        obtain ⟨_, hd'2, hd'1⟩ := d'.2.choose_spec.choose_spec
        have he' : e' = ΓT.rev e := eq_of_src_tgt_eq_of_isAcyclic T.isTree.isAcyclic
          (by rw [ΓT.src_rev]; exact congrArg Sigma.fst (hd'2.symm.trans hd1))
          (by rw [ΓT.tgt_rev]; exact congrArg Sigma.fst (hd'1.symm.trans hd2))
        have hx' : x'.1 = x.1 :=
          (congrArg (fun u : P.TotalV ↦ u.2.1) (hd'2.symm.trans hd1)).trans
            (hedgeIso_val e ⟨x, hx⟩)
        change (eSec e'.1).toFun ⟨x'.1, hfd_dom d'⟩ = F.rev ((eSec e.1).toFun ⟨x.1, hfd_dom d⟩)
        rw [heSecT_congr he' (hfd_dom d') _ hx']
        exact (heSec_rev e.1 ⟨x.1, hfd_dom d⟩ ((heSec_dom_rev e.1).symm ▸ hfd_dom d)).symm }
  let Rrep : 𝒢T.toGraphOfPartialIsos.Representation T.isTree F := { toHom := Rhom }
  have hRrep_vtx : ∀ v : ΓT.V, Rrep.vertexRep v = (vSec v).range := fun v ↦
    Set.ext fun _ ↦ ⟨fun ⟨_, h⟩ ↦ ⟨_, h⟩,
      fun ⟨x, h⟩ ↦ ⟨⟨x.1, (M.vertexAction.sectionStabilizer_objs _).symm ▸ x.2⟩, h⟩⟩
  have hRrep_edge : ∀ d : ΓT.E, Rrep.edgeRep d = (eSec d.1).range := fun d ↦ by
    ext ε; constructor
    · rintro ⟨⟨e', rfl⟩, ⟨x, hxs⟩, ⟨y, hyt⟩⟩
      rw [Rhom.map_src] at hxs; rw [SerreGraph.Hom.map_tgt] at hyt
      obtain ⟨_, hd2, hd1⟩ := e'.2.choose_spec.choose_spec
      have hv_eq : ∀ {v₁ v₂ : ΓT.V} {x₁ : P.TotalV} {x₂ : P.vertexSet v₂},
          x₁.1 = v₁ → Rrep.toHom.mapV x₁ = Rrep.toHom.mapV ⟨v₂, x₂⟩ → v₁ = v₂ := by
        rintro v₁ v₂ ⟨u, xu⟩ x₂ rfl heq
        by_contra hne
        have h1 : Rrep.toHom.mapV ⟨u, xu⟩ ∈ M.vertexAction.saturation (σV u.1).range :=
          ⟨Rrep.toHom.mapV ⟨u, xu⟩, ⟨_, rfl⟩, M.vertexAction.orbitRel.refl _⟩
        have h2 : Rrep.toHom.mapV ⟨u, xu⟩ ∈ M.vertexAction.saturation (σV v₂.1).range :=
          ⟨Rrep.toHom.mapV ⟨v₂, x₂⟩, ⟨_, rfl⟩, heq ▸ M.vertexAction.orbitRel.refl _⟩
        exact Set.disjoint_left.mp (hdisjV_sub hne) h1 h2
      have he'_eq := eq_of_src_tgt_eq_of_isAcyclic T.isTree.isAcyclic
        (hv_eq (congrArg Sigma.fst hd2) hxs.symm) (hv_eq (congrArg Sigma.fst hd1) hyt.symm)
      have hval : Rrep.toHom.mapE e' =
          (eSec d.1).toFun ⟨(e'.2.choose_spec.choose).1, he'_eq ▸ hfd_dom e'⟩ :=
        heSecT_congr he'_eq (hfd_dom e') _ rfl
      rw [hval]; exact ⟨_, rfl⟩
    · rintro ⟨x, rfl⟩
      let z : 𝒢T.edgeGroupoid (ΓT.toGeomEdge d) := ⟨x.1, (hgeT_objs d).symm ▸ x.2⟩
      let fd := P.forestDart T.isTree d ⟨(𝒢T.αSrc d).obj z, ⟨z, rfl⟩⟩
      obtain ⟨_, hd2, hd1⟩ := fd.2.choose_spec.choose_spec
      have hval : Rrep.toHom.mapE fd = (eSec d.1).toFun x := heSecT_congr
        (eq_of_src_tgt_eq_of_isAcyclic T.isTree.isAcyclic
          (congrArg Sigma.fst hd2).symm (congrArg Sigma.fst hd1).symm)
        (hfd_dom fd) x.2
        ((congrArg (fun w : P.TotalV ↦ w.2.1) hd2.symm).trans (hαSrcT_val d z))
      rw [← hval]; exact Rrep.mapE_forestDart_mem_edgeRep d _
  have hRsec : Rrep.IsSectionRep M :=
    { injOn_vertex := fun v _ h₁ _ h₂ hmom ↦ (vSec v).eq_of_mem_range_of_proj_eq
        (hRrep_vtx v ▸ h₁) (hRrep_vtx v ▸ h₂) hmom
      injOn_edge := fun d _ h₁ _ h₂ hmom ↦ (eSec d.1).eq_of_mem_range_of_proj_eq
        (hRrep_edge d ▸ h₁) (hRrep_edge d ▸ h₂) hmom }
  have hRooted : 𝒢T.toGraphOfPartialIsos.IsRooted ⟨0, h0V⟩ := by
    let _ := ΓT.toQuiver; let _ := ΓT.toQuiverHasInvolutiveReverse
    have hmem_rev : ∀ (d : ΓT.E), d.1 ∈ orient → ∀ z : P.vertexSet (ΓT.tgt d),
        z ∈ (P.edgeIso (ΓT.rev d)).dom := fun d hd z ↦ by
      have hz : z.1 ∈ (vSec (ΓT.tgt d)).dom := (M.vertexAction.sectionStabilizer_objs _ ▸ z.2)
      have hzg : z.1 ∈ (geomStab (SerreGraph.GeomEdge.lift ΓT (fun f ↦ Γ.toGeomEdge f.1)
          (fun f ↦ Γ.toGeomEdge_rev f.1) (ΓT.toGeomEdge (ΓT.rev d)))).objs := by
        rw [hgeT_objs (ΓT.rev d), heSecT_dom (ΓT.rev d), ΓT.src_rev, ΓT.tgt_rev]
        exact ⟨hz, hdom_sub_orientT hd hz⟩
      exact ⟨⟨z.1, hzg⟩, Subtype.ext (hαSrcT_val (ΓT.rev d) ⟨z.1, hzg⟩)⟩
    have hmem_path : ∀ {v : ΓT.V} (q : ΓT.Path ⟨0, h0V⟩ v), SerreGraph.Path.IsReduced ΓT q →
        (∀ d ∈ SerreGraph.Path.darts ΓT q, d.1 ∈ orient) →
        ∀ z : P.vertexSet v, z ∈ (P.pathIso q.reverse).dom := by
      intro v q; induction q with
      | nil => intro _ _ _; trivial
      | @cons b d q f ih =>
        intro hq hdir z; obtain ⟨f0, rfl, rfl⟩ := f
        have hz_rev : z ∈ (P.dartIso (Quiver.reverse
            (⟨f0, rfl, rfl⟩ : @Quiver.Hom ΓT.V ΓT.toQuiver (ΓT.src f0) (ΓT.tgt f0)))).dom := by
          rw [P.dartIso_reverse]; change z ∈ (P.dartIso ⟨f0, rfl, rfl⟩).cod
          rw [P.dartIso_mk_rfl, ← P.dom_rev f0]; exact hmem_rev f0 (hdir f0 (by simp)) z
        change z ∈ (P.pathIso ((Quiver.Hom.toPath (Quiver.reverse _)).comp q.reverse)).dom
        rw [P.pathIso_comp, P.pathIso_toPath]
        exact ⟨hz_rev, ih (hq.of_cons ΓT) (fun e he ↦ hdir e (by simp [he])) _⟩
    rintro ⟨v, x⟩; obtain ⟨q, hq, _⟩ := T.isTree.existsUnique_isReduced ⟨0, h0V⟩ v
    have hx_dom := hmem_path q hq (horient_from_rootT hq) x
    have hy₀_rel := P.equivSetoid.symm (P.equivSetoid_of_path q.reverse hx_dom rfl)
    exact ⟨((P.pathIso q.reverse).toEquiv ⟨x, hx_dom⟩).1, hy₀_rel, fun y hy ↦
      (P.equivSetoid_same_vertex_iff T.isTree.isAcyclic y _).mp
        (P.equivSetoid.trans (P.equivSetoid.symm hy) hy₀_rel)⟩
  have hvtx_stab_eq : ∀ v : ΓT.V,
      M.vertexAction.sectionStabilizer (vSec v) = Rrep.inducedVertexSubgroupoid M hRsec v := fun v ↦
    stab_eq_induced M.vertexAction.momentum (fun g y h ↦ M.vertexAction.smul g y h)
      (fun g y h ↦ M.vertexAction.momentum_smul g y h)
      (fun g _ _ hy h₁ h₂ ↦ M.vertexAction.smul_congr rfl rfl (by simp) hy h₁ h₂)
      (vSec v) (Rrep.vertexRep v) (hRrep_vtx v) _ _ (fun _ ↦ Iff.rfl) (fun _ ↦ Iff.rfl)
  have hedge_stab_eq : ∀ d : ΓT.E,
      geomStab (SerreGraph.GeomEdge.lift ΓT (fun f ↦ Γ.toGeomEdge f.1)
        (fun f ↦ Γ.toGeomEdge_rev f.1) (ΓT.toGeomEdge d)) =
      Rrep.inducedEdgeSubgroupoid M hRsec d := fun d ↦ by
    have hgs : geomStab (SerreGraph.GeomEdge.lift ΓT (fun f ↦ Γ.toGeomEdge f.1)
        (fun f ↦ Γ.toGeomEdge_rev f.1) (ΓT.toGeomEdge d)) =
        M.edgeSectionStabilizer (eSec d.1) := by
      rw [SerreGraph.GeomEdge.lift_toGeomEdge, hgeomStab d.1]
    exact hgs.trans <|
      stab_eq_induced M.momentumE (fun g y h ↦ M.smulE g y h) (fun g y h ↦ M.momentum_smulE g y h)
        (fun g _ _ hy h₁ h₂ ↦ M.smulE_congr rfl rfl (by simp) hy h₁ h₂)
        (eSec d.1) (Rrep.edgeRep d) (hRrep_edge d) _ _
        (fun _ ↦ M.mem_edgeSectionStabilizer_arrows_iff _) (fun _ ↦ Iff.rfl)
  have hsub_eqToHom : ∀ {K : Subgroupoid G} {x y : K.objs} (h : x = y),
      (eqToHom h).1 = eqToHom (congrArg Subtype.val h) := by rintro _ _ _ rfl; rfl
  let treeRep : TreeOfRepresentatives 𝒢T T.isTree M :=
    { rep := Rrep, isSectionRep := hRsec
      vertexIso := fun v ↦ subgroupoidIsoOfEq (hvtx_stab_eq v)
      edgeIso := fun d ↦ subgroupoidIsoOfEq (hedge_stab_eq d)
      comm := fun d ↦ by
        rcases d with ⟨dval, ⟨e, he⟩⟩; dsimp only at he ⊢; subst he
        have hlift := SerreGraph.GeomEdge.lift_toGeomEdge ΓT
          (fun f ↦ Γ.toGeomEdge f.1) (fun f ↦ Γ.toGeomEdge_rev f.1) ⟨Sum.inl e, ⟨e, rfl⟩⟩
        have hsub_comp : ∀ {K : Subgroupoid G} {x y z : K.objs} (f : x ⟶ y) (g : y ⟶ z),
            (f ≫ g).1 = f.1 ≫ g.1 := fun _ _ ↦ rfl
        refine CategoryTheory.Functor.ext
          (fun z ↦ Subtype.ext ((hα_val (Sum.inl e) _).trans
            (subgroupoidCast_obj_val geomStab hlift z)))
          (fun z₁ z₂ k ↦ Subtype.ext ?_)
        have hc := subgroupoidCast_map_val geomStab hlift k
        rw [CategoryTheory.Functor.comp_map, CategoryTheory.Functor.comp_map,
          hsub_comp, hsub_comp, hsub_eqToHom, hsub_eqToHom]
        exact hc
      root := ⟨0, h0V⟩
      isRooted := hRooted
      pairwise_disjoint_vertexSaturation := fun v w hne ↦ by
        dsimp only; rw [hRrep_vtx v, hRrep_vtx w]; exact hdisjV_sub hne
      iUnion_vertexSaturation_eq_univ := by simp_rw [hRrep_vtx]; exact hcovV_sub }
  -- Define `edgeHom` on all darts of `Γ`
  let edgeHom : ∀ (e : Γ.E) (z : 𝒢.edgeGroupoid (Γ.toGeomEdge e)),
      ((𝒢.αSrc e).obj z).1 ⟶ ((𝒢.α e).obj z).1 := fun e ↦
    Sum.casesOn (motive := fun e ↦ ∀ z : 𝒢.edgeGroupoid (Γ.toGeomEdge e),
        ((𝒢.αSrc e).obj z).1 ⟶ ((𝒢.α e).obj z).1) e
      (fun t z ↦ eqToHom ((hαSrc_val (Sum.inl t) z).trans (hα_val (Sum.inl t) z).symm))
      (fun ⟨p, b⟩ ↦ Bool.casesOn (motive := fun b ↦
          ∀ z : 𝒢.edgeGroupoid (Γ.toGeomEdge (Sum.inr (p, b))),
            ((𝒢.αSrc (Sum.inr (p, b))).obj z).1 ⟶ ((𝒢.α (Sum.inr (p, b))).obj z).1) b
        (fun z ↦ eqToHom (hαSrc_val (Sum.inr (p, false)) z) ≫ gPosObj p z ≫
          eqToHom (hα_val (Sum.inr (p, false)) z).symm)
        (fun z ↦
          let hrev := (Γ.toGeomEdge_rev (Sum.inr (p, true))).symm
          let z' : 𝒢.edgeGroupoid (Γ.toGeomEdge (Sum.inr (p, false))) :=
            Equiv.cast (congrArg 𝒢.edgeGroupoid hrev) z
          eqToHom ((hαSrc_val (Sum.inr (p, true)) z).trans
              (subgroupoidCast_obj_val geomStab hrev z).symm) ≫
            Groupoid.inv (gPosObj p z') ≫
            eqToHom ((subgroupoidCast_obj_val geomStab hrev z).trans
              (hα_val (Sum.inr (p, true)) z).symm)))
  -- Helper: `αSrc` acts as identity on arrows whenever `α (Γ.rev e)` is a subgroupoid inclusion
  have hαSrc_map_incl : ∀ {e : Γ.E},
      (∀ {w₁ w₂ : 𝒢.edgeGroupoid (Γ.toGeomEdge (Γ.rev e))} (k : w₁ ⟶ w₂),
        ((𝒢.α (Γ.rev e)).map k).1 =
          eqToHom (hα_val (Γ.rev e) w₁) ≫ k.1 ≫ eqToHom (hα_val (Γ.rev e) w₂).symm) →
      ∀ {z₁ z₂ : 𝒢.edgeGroupoid (Γ.toGeomEdge e)} (h : z₁ ⟶ z₂),
        ((𝒢.αSrc e).map h).1 =
          eqToHom (hαSrc_val e z₁) ≫ h.1 ≫ eqToHom (hαSrc_val e z₂).symm := by
    intro e hαrev z₁ z₂ h
    have h1 := subgroupoidCast_map_val (fun v ↦ M.vertexAction.sectionStabilizer (vSec v))
      (Γ.tgt_rev e) ((𝒢.α (Γ.rev e)).map
        ((groupoidCastFunctor 𝒢.edgeGroupoid (Γ.toGeomEdge_rev e).symm).map h))
    have h2 := hαrev ((groupoidCastFunctor 𝒢.edgeGroupoid (Γ.toGeomEdge_rev e).symm).map h)
    have h3 := subgroupoidCast_map_val geomStab (Γ.toGeomEdge_rev e).symm h
    exact eqToHom_sandwich_trans (eqToHom_sandwich_trans h1 h2) h3
  -- Verify edge saturation partition (iv)
  have hdisjE : Pairwise fun e₁ e₂ : Γ.E ↦
      Disjoint (M.edgeSaturation (eSec e₁).range) (M.edgeSaturation (eSec e₂).range) := by
    have hdisj_tree : Pairwise fun t₁ t₂ : Tsub.E ↦
        Disjoint (M.edgeSaturation (eSecTree t₁).range) (M.edgeSaturation (eSecTree t₂).range) := by
      intro t₁ t₂ hne; rw [Set.disjoint_left]
      rintro ε ⟨_, ⟨x₁, rfl⟩, horb1⟩ ⟨_, ⟨x₂, rfl⟩, horb2⟩
      have hx₁ : x₁.1 ∈ (σV (Tsub.src t₁).1).dom ∩ (σV (Tsub.tgt t₁).1).dom :=
        (Set.ext_iff.mp (heSecTree_dom t₁) x₁.1).mp x₁.2
      have hx₂ : x₂.1 ∈ (σV (Tsub.src t₂).1).dom ∩ (σV (Tsub.tgt t₂).1).dom :=
        (Set.ext_iff.mp (heSecTree_dom t₂) x₂.1).mp x₂.2
      have hsrc : Tsub.src t₁ = Tsub.src t₂ := by
        by_contra hns
        have h1 : F.src ε ∈ M.vertexAction.saturation (σV (Tsub.src t₁).1).range :=
          ⟨(σV (Tsub.src t₁).1).toFun ⟨x₁.1, hx₁.1⟩, ⟨_, rfl⟩, by
            rw [← heSecTree_src t₁ x₁ hx₁.1]; exact edgeOrbit_src M horb1⟩
        have h2 : F.src ε ∈ M.vertexAction.saturation (σV (Tsub.src t₂).1).range :=
          ⟨(σV (Tsub.src t₂).1).toFun ⟨x₂.1, hx₂.1⟩, ⟨_, rfl⟩, by
            rw [← heSecTree_src t₂ x₂ hx₂.1]; exact edgeOrbit_src M horb2⟩
        exact Set.disjoint_left.mp (hdisjV_sub hns) h1 h2
      have htgt : Tsub.tgt t₁ = Tsub.tgt t₂ := by
        by_contra hnt
        have h1 : F.tgt ε ∈ M.vertexAction.saturation (σV (Tsub.tgt t₁).1).range :=
          ⟨(σV (Tsub.tgt t₁).1).toFun ⟨x₁.1, hx₁.2⟩, ⟨_, rfl⟩, by
            rw [← heSecTree_tgt t₁ x₁ hx₁.2]; exact edgeOrbit_tgt M horb1⟩
        have h2 : F.tgt ε ∈ M.vertexAction.saturation (σV (Tsub.tgt t₂).1).range :=
          ⟨(σV (Tsub.tgt t₂).1).toFun ⟨x₂.1, hx₂.2⟩, ⟨_, rfl⟩, by
            rw [← heSecTree_tgt t₂ x₂ hx₂.2]; exact edgeOrbit_tgt M horb2⟩
        exact Set.disjoint_left.mp (hdisjV_sub hnt) h1 h2
      exact hne (eq_of_src_tgt_eq_of_isAcyclic hTsub.isAcyclic hsrc htgt)
    have hpos_sub : ∀ p : PosEdge, M.edgeSaturation (eSec (Sum.inr (p, false))).range ⊆ Cpos :=
      fun p _ ⟨_, hd, horb⟩ ↦ (hCpos_inv horb).mp (hτE_sub p.1.1 p.1.2.1 p.1.2.2 hd).1
    have hneg_rev : ∀ (p : PosEdge) {ε : F.E},
        ε ∈ M.edgeSaturation (eSec (Sum.inr (p, true))).range →
        F.rev ε ∈ M.edgeSaturation (eSec (Sum.inr (p, false))).range := by
      rintro p ε ⟨_, ⟨a, rfl⟩, horb⟩
      refine ⟨(σE p.1.1 p.1.2.1 p.1.2.2).toFun a, ⟨a, rfl⟩, ?_⟩
      have h := edgeOrbit_rev M horb
      change M.edgeOrbitRel.r (F.rev (F.rev ((σE p.1.1 p.1.2.1 p.1.2.2).toFun a))) (F.rev ε) at h
      rwa [F.rev_rev] at h
    have hneg_sub : ∀ p : PosEdge,
        M.edgeSaturation (eSec (Sum.inr (p, true))).range ⊆ {ε : F.E | ε ∉ STree ∧ ε ∉ OF} := by
      intro p ε hε
      have hrc := hpos_sub p (hneg_rev p hε)
      refine ⟨fun hS ↦ hrc.1 (hSTree_rev hS), ?_⟩
      have hno := ((SerreGraph.isOrientation_iff F OF).mp hOF (F.rev ε)).mp hrc.2
      rwa [F.rev_rev] at hno
    have hdisj_pos : Pairwise fun p₁ p₂ : PosEdge ↦
        Disjoint (M.edgeSaturation (eSec (Sum.inr (p₁, false))).range)
          (M.edgeSaturation (eSec (Sum.inr (p₂, false))).range) := by
      intro p₁ p₂ hne
      by_cases hvw : p₁.1.1 = p₂.1.1 ∧ p₁.1.2.1 = p₂.1.2.1
      · rcases p₁ with ⟨⟨v₁, w₁, i₁⟩, _⟩; rcases p₂ with ⟨⟨v₂, w₂, i₂⟩, _⟩
        rcases hvw with ⟨rfl, rfl⟩
        exact hτE_disj v₁ w₁ (fun hi ↦ hne (Subtype.ext (by subst hi; rfl)))
      · rw [Set.disjoint_left]; rintro ε ⟨d₁, hd₁, horb1⟩ ⟨d₂, hd₂, horb2⟩
        have hc1 := hτE_sub p₁.1.1 p₁.1.2.1 p₁.1.2.2 hd₁
        have hc2 := hτE_sub p₂.1.1 p₂.1.2.1 p₂.1.2.2 hd₂
        have hv : p₁.1.1 = p₂.1.1 := by_contra fun hnv ↦ Set.disjoint_left.mp (hdisjV_sub hnv)
          ⟨F.src d₁, hc1.2.1, edgeOrbit_src M horb1⟩ ⟨F.src d₂, hc2.2.1, edgeOrbit_src M horb2⟩
        have hw : p₁.1.2.1 = p₂.1.2.1 := by_contra fun hnw ↦ by
          obtain ⟨u₁, hu₁, hru₁⟩ := hc1.2.2; obtain ⟨u₂, hu₂, hru₂⟩ := hc2.2.2
          exact Set.disjoint_left.mp (hdisjV_sub hnw)
            ⟨u₁, hu₁, M.vertexAction.orbitRel.trans hru₁ (edgeOrbit_tgt M horb1)⟩
            ⟨u₂, hu₂, M.vertexAction.orbitRel.trans hru₂ (edgeOrbit_tgt M horb2)⟩
        exact hvw ⟨hv, hw⟩
    rintro (t₁ | ⟨p₁, b₁⟩) (t₂ | ⟨p₂, b₂⟩) hne
    · exact hdisj_tree (fun h ↦ hne (congrArg Sum.inl h))
    · cases b₂ with
      | false =>
        exact Set.disjoint_left.mpr fun _ h1 h2 ↦ (hpos_sub p₂ h2).1 (Set.mem_iUnion.mpr ⟨t₁, h1⟩)
      | true =>
        exact Set.disjoint_left.mpr fun _ h1 h2 ↦ (hneg_sub p₂ h2).1 (Set.mem_iUnion.mpr ⟨t₁, h1⟩)
    · cases b₁ with
      | false =>
        exact Set.disjoint_left.mpr fun _ h1 h2 ↦ (hpos_sub p₁ h1).1 (Set.mem_iUnion.mpr ⟨t₂, h2⟩)
      | true =>
        exact Set.disjoint_left.mpr fun _ h1 h2 ↦ (hneg_sub p₁ h1).1 (Set.mem_iUnion.mpr ⟨t₂, h2⟩)
    · cases b₁ <;> cases b₂
      · exact hdisj_pos (fun h ↦ hne (congrArg (fun p ↦ Sum.inr (p, false)) h))
      · exact Set.disjoint_left.mpr fun _ h1 h2 ↦ (hneg_sub p₂ h2).2 (hpos_sub p₁ h1).2
      · exact Set.disjoint_left.mpr fun _ h1 h2 ↦ (hneg_sub p₁ h1).2 (hpos_sub p₂ h2).2
      · exact Set.disjoint_left.mpr fun _ h1 h2 ↦
          Set.disjoint_left.mp (hdisj_pos (fun h ↦ hne (congrArg (fun p ↦ Sum.inr (p, true)) h)))
            (hneg_rev p₁ h1) (hneg_rev p₂ h2)
  have hcovE : (⋃ e : Γ.E, M.edgeSaturation (eSec e).range) = Set.univ := by
    have hcov_pos : ∀ ε ∈ Cpos,
        ∃ p : PosEdge, ε ∈ M.edgeSaturation (eSec (Sum.inr (p, false))).range := by
      intro ε hε
      obtain ⟨v, _, ⟨a, rfl⟩, g, hg⟩ := Set.mem_iUnion.mp (hcovV_sub ▸ Set.mem_univ (F.src ε))
      obtain ⟨w, u, hu, hru⟩ := Set.mem_iUnion.mp (hcovV_sub ▸ Set.mem_univ (F.tgt ε))
      let ε' := M.smulE (Groupoid.inv g) ε rfl
      have hε'_orb : M.edgeOrbitRel.r ε' ε := M.edgeOrbitRel.symm (edgeOrbit_smulE M _ ε rfl)
      have hε'_src : F.src ε' = (σV v.1).toFun a :=
        (M.src_smulE _ _ _).trans ((M.vertexAction.smul_congr rfl rfl (by simp) hg.symm _ _).trans
          (M.vertexAction.groupoidInv_smul_smul g _ _))
      have hε_sat : ε ∈ M.edgeSaturation (Cvw v w) :=
        ⟨ε', ⟨(hCpos_inv hε'_orb).mpr hε, hε'_src ▸ ⟨a, rfl⟩,
          ⟨u, hu, M.vertexAction.orbitRel.trans hru
            (edgeOrbit_tgt M (M.edgeOrbitRel.symm hε'_orb))⟩⟩,
          hε'_orb⟩
      rw [← hτE_cov v w] at hε_sat; obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hε_sat
      rcases hi with ⟨d, ⟨x0, rfl⟩, horb⟩
      exact ⟨⟨(v, w, i), ⟨x0.1, x0.2⟩⟩, (σE v w i).toFun x0, ⟨x0, rfl⟩, horb⟩
    refine Set.eq_univ_iff_forall.mpr fun ε ↦ ?_
    by_cases hS : ε ∈ STree
    · obtain ⟨t, ht⟩ := Set.mem_iUnion.mp hS; exact Set.mem_iUnion.mpr ⟨Sum.inl t, ht⟩
    · by_cases hOε : ε ∈ OF
      · obtain ⟨p, hp⟩ := hcov_pos ε ⟨hS, hOε⟩; exact Set.mem_iUnion.mpr ⟨Sum.inr (p, false), hp⟩
      · have hrev_cpos : F.rev ε ∈ Cpos :=
          ⟨fun h ↦ hS (F.rev_rev ε ▸ hSTree_rev h),
            not_not.mp (((SerreGraph.isOrientation_iff F OF).mp hOF ε).not.mp hOε)⟩
        obtain ⟨p, _, ⟨a, rfl⟩, horb⟩ := hcov_pos (F.rev ε) hrev_cpos
        refine Set.mem_iUnion.mpr
          ⟨Sum.inr (p, true), (eSec (Sum.inr (p, true))).toFun a, ⟨a, rfl⟩, ?_⟩
        have h := edgeOrbit_rev M horb
        rw [F.rev_rev] at h
        exact h
  -- Assemble `Desingularization`
  let D : Desingularization.{u, v, w, x, 0, 0} M :=
    { Γ := Γ, hΓ_conn := Γ.nonempty_spanningTree_iff.mp ⟨T⟩, orient := orient, hO := hO, 𝒢 := 𝒢,
      T := T, treeRep := treeRep,
      root_surj := by rw [hRrep_vtx ⟨0, h0V⟩, PartialSection.image_proj_range]; exact hσ0
      vSec := vSec, vSec_range := fun v ↦ (hRrep_vtx v).symm, vtxIso := fun _ ↦ GroupoidIso.refl _,
      eSec := eSec, eSec_range_of_mem_tree := fun {e} he ↦ (hRrep_edge ⟨e, he⟩).symm,
      eSec_dom_rev := heSec_dom_rev, eSec_rev := heSec_rev,
      edgeIso := fun e ↦ subgroupoidIsoOfEq (hgeomStab e),
      edgeIso_rev := fun e ↦ CategoryTheory.Functor.ext
        (fun z ↦ subgroupoidCast_obj_val geomStab (Γ.toGeomEdge_rev e).symm z)
        (fun _ _ k ↦ subgroupoidCast_map_val geomStab (Γ.toGeomEdge_rev e).symm k)
      edgeHom := edgeHom
      edgeHom_tree := fun {e} he _ _ ↦ by obtain ⟨t, rfl⟩ := he; rfl
      edgeHom_rev := fun e z hs ht ↦ by
        rcases e with t | ⟨p, b⟩
        · exact eqToHom_rev_eq _ hs _ ht
        · cases b with
          | false =>
            have hcast_eq :
                ∀ {w : 𝒢.edgeGroupoid (Γ.toGeomEdge (Sum.inr (p, false)))} (hw : w = z)
                  (h1 : ((𝒢.αSrc (Sum.inr (p, true))).obj
                      (Equiv.cast (congrArg 𝒢.edgeGroupoid
                        (Γ.toGeomEdge_rev (Sum.inr (p, false))).symm) z)).1 = (F0Pos p w).1)
                  (h2 : w.1 = ((𝒢.α (Sum.inr (p, true))).obj
                      (Equiv.cast (congrArg 𝒢.edgeGroupoid
                        (Γ.toGeomEdge_rev (Sum.inr (p, false))).symm) z)).1),
                  eqToHom h1 ≫ Groupoid.inv (gPosObj p w) ≫ eqToHom h2 =
                    eqToHom hs ≫ Groupoid.inv (edgeHom (Sum.inr (p, false)) z) ≫ eqToHom ht := by
              rintro w rfl _ _
              exact eqToHom_conj_inv_eq (gPosObj p w) _ _ hs _ _ ht
            exact hcast_eq (eq_of_heq ((cast_heq _ _).trans (cast_heq _ _))) _ _
          | true =>
            exact eqToHom_conj_inv_inv_eq (gPosObj p _) _ _ hs _ _ ht
      edgeHom_conj := fun e {z₁ z₂} h ↦ by
        rcases e with t | ⟨p, b⟩
        · have hsrc_map := hαSrc_map_incl (e := Sum.inl t)
            (fun k ↦ eqToHom_self_sandwich k.1 _ _) h
          exact eqToHom_square_id h.1 hsrc_map _ _
        · cases b with
          | false =>
            have hsrc_map := hαSrc_map_incl (e := Sum.inr (p, false))
              (fun k ↦ eqToHom_self_sandwich k.1 _ _) h
            exact eqToHom_square_conj h.1 (gPosObj p z₁) (gPosObj p z₂) hsrc_map _ _ _ _
          | true =>
            let hrev := (Γ.toGeomEdge_rev (Sum.inr (p, true))).symm
            let z₁' : 𝒢.edgeGroupoid (Γ.toGeomEdge (Sum.inr (p, false))) :=
              Equiv.cast (congrArg 𝒢.edgeGroupoid hrev) z₁
            let z₂' : 𝒢.edgeGroupoid (Γ.toGeomEdge (Sum.inr (p, false))) :=
              Equiv.cast (congrArg 𝒢.edgeGroupoid hrev) z₂
            let h' : z₁' ⟶ z₂' := (groupoidCastFunctor 𝒢.edgeGroupoid hrev).map h
            have hh'_val := subgroupoidCast_map_val geomStab hrev h
            have hstep := subgroupoidCast_map_val
              (fun v ↦ M.vertexAction.sectionStabilizer (vSec v))
              (Γ.tgt_rev (Sum.inr (p, true))) ((𝒢.α (Sum.inr (p, false))).map h')
            exact eqToHom_square_conj_inv h.1 (gPosObj p z₁') (gPosObj p z₂') hstep hh'_val
              _ _ _ _
      αSrc_inclusion_of_mem_orient := fun {e} ho ↦ by
        refine CategoryTheory.Functor.ext (fun z ↦ hαSrc_val e z) (fun z₁ z₂ h ↦ ?_)
        rcases e with t | ⟨p, b⟩
        · exact hαSrc_map_incl (e := Sum.inl t) (fun k ↦ eqToHom_self_sandwich k.1 _ _) h
        · cases b with
          | true => cases ho
          | false =>
            exact hαSrc_map_incl (e := Sum.inr (p, false))
              (fun k ↦ eqToHom_self_sandwich k.1 _ _) h
      α_inclusion_of_mem_tree := fun {e} he ↦ by obtain ⟨t, rfl⟩ := he; rfl
      eSec_dom_sub_src_of_mem_orient := fun {e} ho ↦ (heSec_src_orient ho).1
      eSec_src_of_mem_orient := fun {e} ho ↦ (heSec_src_orient ho).2
      eSec_tgt_of_mem_orient := fun {e} ho z he ht hm ↦ by
        rcases e with t | ⟨p, b⟩
        · exact (M.vertexAction.eqToHom_smul _ _ _).trans (heSecTree_tgt t ⟨z.1, he⟩ ht)
        · cases b with
          | true => cases ho
          | false =>
            have h1 := hαSrc_val (Sum.inr (p, false)) z
            have h2 := hα_val (Sum.inr (p, false)) z
            exact (M.vertexAction.smul_congr h1 h2
              (eqToHom_cancel_sandwich (gPos p ⟨z.1, hPos_dom p z⟩) _ _ h1.symm h2) rfl _ _).trans
              (hgPos p ⟨z.1, hPos_dom p z⟩)
      pairwise_disjoint_edgeSaturation := hdisjE, iUnion_edgeSaturation_eq_univ := hcovE }
  refine ⟨D, ?_, fun e x hx ↦ ?_⟩
  · rintro (t | ⟨p, b⟩)
    · have hdom_eq := heSecTree_dom t
      rcases t with ⟨⟨⟨n, b⟩, hn⟩, hsrc, htgt⟩; cases n with
      | zero => exact absurd hn (by omega)
      | succ m =>
        have hchild : (σV (m + 1)).dom.Nonempty := by
          cases b with
          | false => exact htgt.elim (fun h0 ↦ absurd h0 (Nat.succ_ne_zero m)) id
          | true => exact hsrc.elim (fun h0 ↦ absurd h0 (Nat.succ_ne_zero m)) id
        have hdom_child :
            (D.eSec (Sum.inl ⟨⟨(m + 1, b), hn⟩, hsrc, htgt⟩)).dom = (σV (m + 1)).dom := by
          trans (eSecTree ⟨⟨(m + 1, b), hn⟩, hsrc, htgt⟩).dom
          · rfl
          · rw [hdom_eq]
            cases b with
            | false => exact Set.inter_eq_right.mpr (hdom_sub m)
            | true => exact Set.inter_eq_left.mpr (hdom_sub m)
        right; rw [hdom_child]
        exact ⟨hchild, fun ⟨f⟩ hx ↦ propagateV_dom_conn M (τV (m + 1)) f hx⟩
    · right
      have hdom_eq : (D.eSec (Sum.inr (p, b))).dom = (σE p.1.1 p.1.2.1 p.1.2.2).dom := by
        cases b <;> rfl
      rw [hdom_eq]; exact ⟨p.2, fun ⟨f⟩ hx ↦ propagateE_dom_conn M (τE p.1.1 p.1.2.1 p.1.2.2) f hx⟩
  · have hxz : x ∈ (geomStab (Γ.toGeomEdge e)).objs := by
      rw [hgeomStab e, M.edgeSectionStabilizer_objs]; exact hx
    exact ⟨⟨x, hxz⟩, hα_val e ⟨x, hxz⟩⟩

/-- **Theorem `thm:desingular`** (`bsgroupoids.tex`, Section 5.2): every `G`-forest `F` with
countable vertex fibers admits a desingularization. -/
theorem exists_desingularization {G : Type u} [Groupoid.{v} G]
    {F : TauCeti.SerreGraph.{w, x}} (M : GroupoidGraphAction G F) (hF : M.IsGForest)
    [∀ x : G, Countable {v : F.V // M.vertexAction.momentum v = x}] :
    Nonempty (Desingularization.{u, v, w, x, 0, 0} M) := by
  obtain ⟨D, -, -⟩ := exists_active_desingularization M hF; exact ⟨D⟩

/-- **Wide desingularization for connected groupoids**: when `G` is connected
(`∀ x y : G, Nonempty (x ⟶ y)`), every `G`-forest `F` with countable vertex fibers admits a
desingularization whose underlying graph of groupoids is wide (`D.𝒢.IsWide`). -/
theorem exists_wide_desingularization {G : Type u} [Groupoid.{v} G]
    {F : TauCeti.SerreGraph.{w, x}} (M : GroupoidGraphAction G F) (hF : M.IsGForest)
    [∀ x : G, Countable {v : F.V // M.vertexAction.momentum v = x}]
    (hconn : ∀ x y : G, Nonempty (x ⟶ y)) :
    ∃ D : Desingularization.{u, v, w, x, 0, 0} M, D.𝒢.IsWide := by
  obtain ⟨D, hdomE, hsurjE⟩ := exists_active_desingularization M hF
  refine ⟨D, fun e y ↦ ?_⟩
  have he_univ : (D.eSec e).dom = Set.univ := by
    rcases hdomE e with hu | ⟨⟨x₀, hx₀⟩, hsat⟩
    · exact hu
    · exact Set.eq_univ_iff_forall.mpr fun x ↦ hsat (hconn x₀ x) hx₀
  obtain ⟨z, hz⟩ := hsurjE e ((D.vtxToG (D.Γ.tgt e)).obj y) (he_univ ▸ Set.mem_univ _)
  exact ⟨z, D.vtxToG_obj_injective (D.Γ.tgt e) hz⟩

end Existence

end Papers.arxiv_2107_09576

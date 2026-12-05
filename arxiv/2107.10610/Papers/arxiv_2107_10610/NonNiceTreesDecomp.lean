module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dániel Gerbner, "Generalized Turán problems
   for $K_{2,t}$", arXiv:2107.10610, https://arxiv.org/abs/2107.10610, DOI:
   https://doi.org/10.37236/10588. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2107_10610.NonNiceTreesCover

/-!
# Rooted Tree Decomposition and Structural `score2` Lemmas (`arxiv-2107.10610`)

Decomposes a finite tree `T` rooted at `r` into child subtrees `subVerts T r c` for
`c ∈ T.neighborFinset r`, assembles subsets via `glueChild`, and proves the two structural
decomposition lemmas for `IsTwoClosed`, `score2`, `freeCount`, and `otherScore2`.

## Main declarations (`Papers.arxiv_2107_10610`)

* `forall_mem_twoClosure_of_hom_inj`: injective graph homomorphisms push `twoClosure = univ` into
  `twoClosure`.
* `subVerts`, `exists_unique_subVerts`, `isTree_induce_subVerts`, `card_subVerts_lt`: partition of
  `W \ {r}` into strictly smaller induced child subtrees.
* `glueChild`, `mem_glueChild_root`, `mem_glueChild_subVerts`: gluing child subsets with or without
  the root `r`.
* `score2_decomp_glue_true`, `score2_decomp_glue_false`: structural decomposition of `IsTwoClosed`,
  `score2`, root `freeCount`, and `otherScore2` across child subtrees.
-/

public section

noncomputable section

open Finset Function SimpleGraph

namespace Papers.arxiv_2107_10610

universe u

section TreeDecomp

/-- An injective graph homomorphism sends every vertex of `G₁` into `twoClosure G₂ A₂` whenever
`twoClosure G₁ A₁ = Finset.univ` and `f '' A₁ ⊆ twoClosure G₂ A₂`. -/
theorem forall_mem_twoClosure_of_hom_inj {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    {G₁ : SimpleGraph W₁} {G₂ : SimpleGraph W₂} (f : G₁ →g G₂) (hf : Function.Injective f)
    {A₁ : Finset W₁} {A₂ : Finset W₂} (hcl : twoClosure G₁ A₁ = Finset.univ)
    (hsub : ∀ u ∈ A₁, f u ∈ twoClosure G₂ A₂) :
    ∀ u : W₁, f u ∈ twoClosure G₂ A₂ := by
  classical
  let H₁ : Finset W₁ := Finset.univ.filter fun u ↦ f u ∈ twoClosure G₂ A₂
  have hH₁_cl : IsTwoClosed G₁ H₁ := (isTwoClosed_def G₁ H₁).mpr fun v hv u₁ hu₁ u₂ hu₂ h₁ h₂ ↦ by
    have hv' : f v ∉ twoClosure G₂ A₂ := by simpa [H₁] using hv
    have hu₁' : f u₁ ∈ twoClosure G₂ A₂ := (Finset.mem_filter.mp hu₁).2
    have hu₂' : f u₂ ∈ twoClosure G₂ A₂ := (Finset.mem_filter.mp hu₂).2
    exact hf ((isTwoClosed_def G₂ _).mp (isTwoClosed_twoClosure G₂ A₂) (f v) hv'
      (f u₁) hu₁' (f u₂) hu₂' (f.map_rel h₁) (f.map_rel h₂))
  have hA₁ : A₁ ⊆ H₁ := fun u hu ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ u, hsub u hu⟩
  have huniv : Finset.univ ⊆ H₁ := hcl ▸ twoClosure_subset_of_isTwoClosed G₁ hA₁ hH₁_cl
  intro u
  exact (Finset.mem_filter.mp (huniv (Finset.mem_univ u))).2

/-- Vertices in the subtree of `T \ {r}` containing `c`. -/
noncomputable def subVerts {W : Type*} [Fintype W] (T : SimpleGraph W) (r c : W) :
    Finset W := by
  classical
  exact Finset.univ.filter fun w ↦
    ∃ (hw : w ≠ r) (hc : c ≠ r), (T.induce ({r}ᶜ : Set W)).Reachable ⟨w, hw⟩ ⟨c, hc⟩

private lemma mem_subVerts {W : Type*} [Fintype W] (T : SimpleGraph W) (r c w : W) :
    w ∈ subVerts T r c ↔
      ∃ (hw : w ≠ r) (hc : c ≠ r), (T.induce ({r}ᶜ : Set W)).Reachable ⟨w, hw⟩ ⟨c, hc⟩ := by
  classical
  unfold subVerts; simp

/-- The root `r` never belongs to any child subtree `subVerts T r c`. -/
theorem notMem_subVerts_root {W : Type*} [Fintype W] (T : SimpleGraph W) (r c : W) :
    r ∉ subVerts T r c := by
  rw [mem_subVerts]; rintro ⟨h, _⟩; exact h rfl

/-- Every neighbor `c` of `r` belongs to its own subtree `subVerts T r c`. -/
theorem self_mem_subVerts {W : Type*} [Fintype W] (T : SimpleGraph W) {r c : W}
    (hrc : T.Adj r c) : c ∈ subVerts T r c := by
  rw [mem_subVerts]; exact ⟨(T.ne_of_adj hrc).symm, (T.ne_of_adj hrc).symm, .refl _⟩

private lemma mem_subVerts_of_adj {W : Type*} [Fintype W] (T : SimpleGraph W) {r c u v : W}
    (hu : u ∈ subVerts T r c) (hv : v ≠ r) (hadj : T.Adj u v) : v ∈ subVerts T r c := by
  rw [mem_subVerts] at hu ⊢
  obtain ⟨hu', hc', hreach⟩ := hu
  have hadj' : (T.induce ({r}ᶜ : Set W)).Adj ⟨v, hv⟩ ⟨u, hu'⟩ := hadj.symm
  exact ⟨hv, hc', hadj'.reachable.trans hreach⟩

private lemma eq_of_adj_of_reachable_compl {W : Type*} (T : SimpleGraph W) (hT : T.IsTree)
    {r c₁ c₂ : W} (h₁ : T.Adj r c₁) (h₂ : T.Adj r c₂)
    (hreach : (T.induce ({r}ᶜ : Set W)).Reachable
      ⟨c₁, (T.ne_of_adj h₁).symm⟩ ⟨c₂, (T.ne_of_adj h₂).symm⟩) : c₁ = c₂ := by
  classical
  by_contra hne
  obtain ⟨q⟩ := hreach
  let qp := q.toPath
  let f : T.induce ({r}ᶜ : Set W) →g T := (Embedding.induce ({r}ᶜ : Set W)).toHom
  let q' : T.Walk c₁ c₂ := qp.1.map f
  have hq'_path : q'.IsPath := qp.2.map Subtype.val_injective
  have hr_not : r ∉ q'.support := by
    change r ∉ (qp.1.map f).support
    rw [Walk.support_map]
    intro hmem
    obtain ⟨⟨x, hx⟩, -, hxr⟩ := List.mem_map.mp hmem
    exact hx hxr
  let p₁ : T.Walk r c₂ := Walk.cons h₁ q'
  let p₂ : T.Walk r c₂ := Walk.cons h₂ Walk.nil
  have hp₁ : p₁.IsPath := (Walk.cons_isPath_iff h₁ q').mpr ⟨hq'_path, hr_not⟩
  have hp₂ : p₂.IsPath := Walk.IsPath.cons Walk.IsPath.nil (by simp [T.ne_of_adj h₂])
  have heq : p₁ = p₂ := (hT.existsUnique_path r c₂).unique hp₁ hp₂
  have hlen := congrArg Walk.length heq
  simp only [p₁, p₂, Walk.length_cons, Walk.length_nil] at hlen
  have hq0 : q'.length = 0 := by omega
  exact hne (Walk.eq_of_length_eq_zero hq0)

private lemma subVerts_disjoint {W : Type*} [Fintype W] (T : SimpleGraph W) (hT : T.IsTree)
    {r c₁ c₂ : W} (h₁ : T.Adj r c₁) (h₂ : T.Adj r c₂) (hne : c₁ ≠ c₂) :
    Disjoint (subVerts T r c₁) (subVerts T r c₂) := by
  rw [Finset.disjoint_left]
  intro w hw₁ hw₂
  rw [mem_subVerts] at hw₁ hw₂
  obtain ⟨_, _, hr₁⟩ := hw₁
  obtain ⟨_, _, hr₂⟩ := hw₂
  exact hne (eq_of_adj_of_reachable_compl T hT h₁ h₂ (hr₁.symm.trans hr₂))

private lemma adj_root_subVerts_iff {W : Type*} [Fintype W] (T : SimpleGraph W) (hT : T.IsTree)
    {r c w : W} (hrc : T.Adj r c) (hw : w ∈ subVerts T r c) : T.Adj r w ↔ w = c := by
  refine ⟨fun hrw ↦ ?_, fun h ↦ h ▸ hrc⟩
  rw [mem_subVerts] at hw
  obtain ⟨_, _, hreach⟩ := hw
  exact eq_of_adj_of_reachable_compl T hT hrw hrc hreach

/-- Every non-root vertex `w ≠ r` of a tree `T` lies in `subVerts T r c` for a unique child `c`
of `r`. -/
theorem exists_unique_subVerts {W : Type*} [Fintype W] (T : SimpleGraph W) (hT : T.IsTree)
    (r : W) [DecidableRel T.Adj] {w : W} (hw : w ≠ r) :
    ∃! c : W, c ∈ T.neighborFinset r ∧ w ∈ subVerts T r c := by
  obtain ⟨p, hp⟩ := (hT.existsUnique_path r w).exists
  cases p with
  | nil => exact absurd rfl hw
  | @cons _ c _ hrc q =>
      have ⟨_, hr_not⟩ := (Walk.cons_isPath_iff hrc q).mp hp
      have hq_ind : (T.induce ({r}ᶜ : Set W)).Reachable
          ⟨c, (T.ne_of_adj hrc).symm⟩ ⟨w, hw⟩ :=
        ⟨q.induce ({r}ᶜ : Set W) fun x hx hxr ↦ hr_not (hxr ▸ hx)⟩
      refine ⟨c, ⟨(T.mem_neighborFinset r c).mpr hrc,
        (mem_subVerts T r c w).mpr ⟨hw, (T.ne_of_adj hrc).symm, hq_ind.symm⟩⟩, ?_⟩
      rintro c' ⟨hc', hwc'⟩
      by_contra hne
      exact Finset.disjoint_left.mp
        (subVerts_disjoint T hT ((T.mem_neighborFinset r c').mp hc') hrc hne) hwc'
        ((mem_subVerts T r c w).mpr ⟨hw, (T.ne_of_adj hrc).symm, hq_ind.symm⟩)

/-- The induced subgraph on each child subtree `subVerts T r c` of a tree `T` is a tree. -/
theorem isTree_induce_subVerts {W : Type*} [Fintype W] (T : SimpleGraph W) (hT : T.IsTree)
    {r c : W} (hrc : T.Adj r c) : (T.induce (subVerts T r c : Set W)).IsTree := by
  classical
  have hne : Nonempty ↥(subVerts T r c : Set W) := ⟨⟨c, self_mem_subVerts T hrc⟩⟩
  refine ⟨@Connected.mk _ _ ?_ hne, hT.isAcyclic.induce _⟩
  intro ⟨u, hu⟩ ⟨v, hv⟩
  rw [Finset.mem_coe, mem_subVerts] at hu hv
  obtain ⟨_, hc', hru⟩ := hu
  obtain ⟨_, _, hrv⟩ := hv
  obtain ⟨q⟩ := hru.trans hrv.symm
  have hmem : ∀ x ∈ q.support, x.1 ∈ subVerts T r c := by
    intro x hx
    rw [mem_subVerts]
    exact ⟨x.2, hc', (Walk.takeUntil q x hx).reachable.symm.trans hru⟩
  let f : T.induce ({r}ᶜ : Set W) →g T := (Embedding.induce ({r}ᶜ : Set W)).toHom
  let hq : T.Walk u v := q.map f
  have hsupp : hq.support = q.support.map f := Walk.support_map f q
  have hq_mem : ∀ w ∈ hq.support, w ∈ (subVerts T r c : Set W) := by
    intro w hw
    rw [hsupp] at hw
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw
    exact hmem x hx
  exact ⟨hq.induce (subVerts T r c : Set W) hq_mem⟩

/-- Each child subtree `subVerts T r c` has strictly fewer vertices than `W`. -/
theorem card_subVerts_lt {W : Type*} [Fintype W] (T : SimpleGraph W) (r c : W) :
    Fintype.card ↥(subVerts T r c) < Fintype.card W := by
  rw [Fintype.card_coe, ← Finset.card_univ]
  exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨Finset.subset_univ _, fun h ↦ notMem_subVerts_root T r c (h ▸ Finset.mem_univ r)⟩)

private lemma mem_support_of_leave_subVerts {W : Type*} [Fintype W] (T : SimpleGraph W)
    {r c u v : W} (p : T.Walk u v) (hu : u ∈ subVerts T r c) (hv : v ∉ subVerts T r c) :
    r ∈ p.support := by
  induction p with
  | nil => exact absurd hu hv
  | @cons a b d hab q ih =>
      by_cases hbr : b = r
      · subst hbr; simp
      · exact List.mem_cons_of_mem _ (ih (mem_subVerts_of_adj T hu hbr hab) hv)

/-- Assemble a finset in `W` from per-child subsets `F c ⊆ subVerts T r c` (optionally with `r`). -/
noncomputable def glueChild {W : Type*} [Fintype W] (T : SimpleGraph W) [DecidableRel T.Adj]
    (r : W) (incR : Bool) (F : ∀ c : ↥(T.neighborFinset r), Finset ↥(subVerts T r c.1)) :
    Finset W := by
  classical
  exact (if incR then {r} else ∅) ∪
    Finset.univ.biUnion fun c : ↥(T.neighborFinset r) ↦ (F c).image Subtype.val

/-- Membership of the root `r` in `glueChild T r incR F` is governed by `incR`. -/
theorem mem_glueChild_root {W : Type*} [Fintype W] (T : SimpleGraph W) [DecidableRel T.Adj]
    (r : W) (incR : Bool) (F : ∀ c : ↥(T.neighborFinset r), Finset ↥(subVerts T r c.1)) :
    r ∈ glueChild T r incR F ↔ incR = true := by
  classical
  unfold glueChild
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_image]
  constructor
  · rintro (hr' | ⟨c, -, u, -, hur⟩)
    · cases incR <;> simp at hr' ⊢
    · have hu2 := u.2
      rw [hur] at hu2
      exact absurd hu2 (notMem_subVerts_root T r c.1)
  · intro h; simp [h]

/-- Membership of a child-subtree vertex `w ∈ subVerts T r c` in `glueChild T r incR F` reduces
to `w ∈ F c`. -/
theorem mem_glueChild_subVerts {W : Type*} [Fintype W] (T : SimpleGraph W)
    [DecidableRel T.Adj] (hT : T.IsTree) (r : W) (incR : Bool)
    (F : ∀ c : ↥(T.neighborFinset r), Finset ↥(subVerts T r c.1))
    (c : ↥(T.neighborFinset r)) (w : ↥(subVerts T r c.1)) :
    w.1 ∈ glueChild T r incR F ↔ w ∈ F c := by
  classical
  unfold glueChild
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_image]
  constructor
  · rintro (hr' | ⟨c', -, u, hu, heq⟩)
    · have hwr : w.1 = r := by
        cases incR
        · simp only [Bool.false_eq_true, ↓reduceIte, Finset.notMem_empty] at hr'
        · simpa only [↓reduceIte, Finset.mem_singleton] using hr'
      have hw2 := w.2
      rw [hwr] at hw2
      exact absurd hw2 (notMem_subVerts_root T r c.1)
    · have hc_eq : c' = c := by
        by_contra hne
        have hne1 : c'.1 ≠ c.1 := fun h ↦ hne (Subtype.ext h)
        have hw2 := w.2
        rw [← heq] at hw2
        exact Finset.disjoint_left.mp
          (subVerts_disjoint T hT ((T.mem_neighborFinset r c'.1).mp c'.2)
            ((T.mem_neighborFinset r c.1).mp c.2) hne1) u.2 hw2
      subst hc_eq
      exact (Subtype.ext heq) ▸ hu
  · intro hw; exact Or.inr ⟨c, Finset.mem_univ c, w, hw, rfl⟩

private lemma reachable_glue_to_root_iff {W : Type*} [Fintype W] (T : SimpleGraph W)
    [DecidableRel T.Adj] (hT : T.IsTree) (r : W)
    (F : ∀ c : ↥(T.neighborFinset r), Finset ↥(subVerts T r c.1))
    (c : ↥(T.neighborFinset r))
    (hr : r ∉ glueChild T r false F)
    {u : ↥((glueChild T r false F : Set W)ᶜ)} (hu : u.1 ∈ subVerts T r c.1) :
    (T.induce ((glueChild T r false F : Set W)ᶜ)).Reachable u ⟨r, hr⟩ ↔
      ∃ hc : ⟨c.1, self_mem_subVerts T ((T.mem_neighborFinset r c.1).mp c.2)⟩ ∉ F c,
        ((T.induce (subVerts T r c.1 : Set W)).induce ((F c : Set _)ᶜ)).Reachable
          ⟨⟨u.1, hu⟩, fun h ↦ u.2 ((mem_glueChild_subVerts T hT r false F c ⟨u.1, hu⟩).mpr h)⟩
          ⟨⟨c.1, self_mem_subVerts T ((T.mem_neighborFinset r c.1).mp c.2)⟩, hc⟩ := by
  let H := glueChild T r false F
  let cr : ↥(subVerts T r c.1) := ⟨c.1, self_mem_subVerts T ((T.mem_neighborFinset r c.1).mp c.2)⟩
  have hrc : T.Adj r c.1 := (T.mem_neighborFinset r c.1).mp c.2
  constructor
  · rintro ⟨p⟩
    have haux : ∀ {a b : ↥(Hᶜ : Set W)} (q : (T.induce (Hᶜ : Set W)).Walk a b),
        b.1 = r → (ha : a.1 ∈ subVerts T r c.1) →
        ∃ hc : cr ∉ F c,
          ((T.induce (subVerts T r c.1 : Set W)).induce ((F c : Set _)ᶜ)).Reachable
            ⟨⟨a.1, ha⟩, fun h ↦ a.2 ((mem_glueChild_subVerts T hT r false F c ⟨a.1, ha⟩).mpr h)⟩
            ⟨cr, hc⟩ := by
      intro a b q
      induction q with
      | nil =>
          intro hbr ha
          rw [hbr] at ha
          exact absurd ha (notMem_subVerts_root T r c.1)
      | @cons a b d hab q' ih =>
          intro hdr ha
          by_cases hbr : b.1 = r
          · have hab_r : T.Adj r a.1 := by
              have hba : T.Adj b.1 a.1 := hab.symm
              rwa [hbr] at hba
            have hac : a.1 = c.1 := (adj_root_subVerts_iff T hT hrc ha).mp hab_r
            have hcF : cr ∉ F c := fun h ↦ by
              have hcH : c.1 ∈ H := (mem_glueChild_subVerts T hT r false F c cr).mpr h
              rw [← hac] at hcH
              exact a.2 hcH
            refine ⟨hcF, ?_⟩
            have heq : (⟨⟨a.1, ha⟩,
                fun h ↦ a.2 ((mem_glueChild_subVerts T hT r false F c ⟨a.1, ha⟩).mpr h)⟩ :
                ↥((F c : Set _)ᶜ)) = ⟨cr, hcF⟩ := Subtype.ext (Subtype.ext hac)
            rw [heq]
          · have hb : b.1 ∈ subVerts T r c.1 := mem_subVerts_of_adj T ha hbr hab
            obtain ⟨hcF, hr'⟩ := ih hdr hb
            have hab' : ((T.induce (subVerts T r c.1 : Set W)).induce ((F c : Set _)ᶜ)).Adj
                ⟨⟨a.1, ha⟩,
                  fun h ↦ a.2 ((mem_glueChild_subVerts T hT r false F c ⟨a.1, ha⟩).mpr h)⟩
                ⟨⟨b.1, hb⟩,
                  fun h ↦ b.2 ((mem_glueChild_subVerts T hT r false F c ⟨b.1, hb⟩).mpr h)⟩ :=
              hab
            exact ⟨hcF, hab'.reachable.trans hr'⟩
    exact haux p rfl hu
  · rintro ⟨hc, ⟨q⟩⟩
    let f : (T.induce (subVerts T r c.1 : Set W)).induce ((F c : Set _)ᶜ) →g
        T.induce (Hᶜ : Set W) :=
      ⟨fun x ↦ ⟨x.1.1, fun h ↦ x.2 ((mem_glueChild_subVerts T hT r false F c x.1).mp h)⟩,
        fun h ↦ h⟩
    have hcH : c.1 ∉ H := fun h ↦ hc ((mem_glueChild_subVerts T hT r false F c cr).mp h)
    have hcr_adj : (T.induce (Hᶜ : Set W)).Adj ⟨c.1, hcH⟩ ⟨r, hr⟩ := hrc.symm
    exact (Reachable.trans ⟨q.map f⟩ hcr_adj.reachable)

private lemma reachable_glue_same_subVerts_iff {W : Type*} [Fintype W] (T : SimpleGraph W)
    [DecidableRel T.Adj] (hT : T.IsTree) (r : W) (incR : Bool)
    (F : ∀ c : ↥(T.neighborFinset r), Finset ↥(subVerts T r c.1))
    (c : ↥(T.neighborFinset r))
    {u v : ↥((glueChild T r incR F : Set W)ᶜ)}
    (hu : u.1 ∈ subVerts T r c.1) (hv : v.1 ∈ subVerts T r c.1) :
    (T.induce ((glueChild T r incR F : Set W)ᶜ)).Reachable u v ↔
      ((T.induce (subVerts T r c.1 : Set W)).induce ((F c : Set _)ᶜ)).Reachable
        ⟨⟨u.1, hu⟩, fun h ↦ u.2 ((mem_glueChild_subVerts T hT r incR F c ⟨u.1, hu⟩).mpr h)⟩
        ⟨⟨v.1, hv⟩, fun h ↦ v.2 ((mem_glueChild_subVerts T hT r incR F c ⟨v.1, hv⟩).mpr h)⟩ := by
  classical
  let H := glueChild T r incR F
  constructor
  · rintro ⟨p⟩
    by_cases hrmem : ∃ hr : r ∉ H, (⟨r, hr⟩ : ↥(Hᶜ : Set W)) ∈ p.support
    · obtain ⟨hr, hmem⟩ := hrmem
      have hinc : incR = false := by
        cases incR
        · rfl
        · exact absurd ((mem_glueChild_root T r true F).mpr rfl) hr
      subst hinc
      have hur : (T.induce (Hᶜ : Set W)).Reachable u ⟨r, hr⟩ := ⟨p.takeUntil ⟨r, hr⟩ hmem⟩
      have hvr : (T.induce (Hᶜ : Set W)).Reachable v ⟨r, hr⟩ := ⟨(p.dropUntil ⟨r, hr⟩ hmem).reverse⟩
      obtain ⟨_, huc⟩ := (reachable_glue_to_root_iff T hT r F c hr hu).mp hur
      obtain ⟨_, hvc⟩ := (reachable_glue_to_root_iff T hT r F c hr hv).mp hvr
      exact huc.trans hvc.symm
    · have hall : ∀ x ∈ p.support, x.1 ∈ subVerts T r c.1 := by
        intro x hx
        by_contra hnot
        have hrm := mem_support_of_leave_subVerts T
          ((p.takeUntil x hx).map (Embedding.induce (Hᶜ : Set W)).toHom) hu hnot
        rw [Walk.support_map] at hrm
        obtain ⟨y, hy, hyr⟩ := List.mem_map.mp hrm
        have hy_supp : y ∈ p.support := Walk.support_takeUntil_subset_support p hx hy
        have hyr' : y.1 = r := hyr
        have hrH : r ∉ H := by
          have hy2 := y.2
          rwa [hyr'] at hy2
        have hyeq : y = ⟨r, hrH⟩ := Subtype.ext hyr'
        exact hrmem ⟨hrH, hyeq ▸ hy_supp⟩
      have haux : ∀ {a b : ↥(Hᶜ : Set W)} (q : (T.induce (Hᶜ : Set W)).Walk a b),
          (∀ x ∈ q.support, x.1 ∈ subVerts T r c.1) →
          (ha : a.1 ∈ subVerts T r c.1) → (hb : b.1 ∈ subVerts T r c.1) →
          ((T.induce (subVerts T r c.1 : Set W)).induce ((F c : Set _)ᶜ)).Reachable
            ⟨⟨a.1, ha⟩,
              fun h ↦ a.2 ((mem_glueChild_subVerts T hT r incR F c ⟨a.1, ha⟩).mpr h)⟩
            ⟨⟨b.1, hb⟩,
              fun h ↦ b.2 ((mem_glueChild_subVerts T hT r incR F c ⟨b.1, hb⟩).mpr h)⟩ := by
        intro a b q
        induction q with
        | nil => intro _ _ _; exact .refl _
        | @cons a b d hab q' ih =>
            intro hall ha hd
            have hb : b.1 ∈ subVerts T r c.1 := hall b (by simp)
            have hab' : ((T.induce (subVerts T r c.1 : Set W)).induce ((F c : Set _)ᶜ)).Adj
                ⟨⟨a.1, ha⟩,
                  fun h ↦ a.2 ((mem_glueChild_subVerts T hT r incR F c ⟨a.1, ha⟩).mpr h)⟩
                ⟨⟨b.1, hb⟩,
                  fun h ↦ b.2 ((mem_glueChild_subVerts T hT r incR F c ⟨b.1, hb⟩).mpr h)⟩ :=
              hab
            exact hab'.reachable.trans
              (ih (fun x hx ↦ hall x (List.mem_cons_of_mem _ hx)) hb hd)
      exact haux p hall hu hv
  · rintro ⟨q⟩
    let f : (T.induce (subVerts T r c.1 : Set W)).induce ((F c : Set _)ᶜ) →g
        T.induce (Hᶜ : Set W) :=
      ⟨fun x ↦ ⟨x.1.1, fun h ↦ x.2 ((mem_glueChild_subVerts T hT r incR F c x.1).mp h)⟩,
        fun h ↦ h⟩
    exact ⟨q.map f⟩

/-- Structural lemma 1 (`r ∈ H = glueChild T r true F`): `IsTwoClosed` and `score2` decompose
over children `c ∈ T.neighborFinset r` via `addParent`. -/
theorem score2_decomp_glue_true {W : Type*} [Fintype W] [DecidableEq W]
    (T : SimpleGraph W) [DecidableRel T.Adj] (hT : T.IsTree) (r : W)
    (F : ∀ c : ↥(T.neighborFinset r), Finset ↥(subVerts T r c.1))
    (hcl : ∀ c : ↥(T.neighborFinset r),
      IsTwoClosed (addParent (T.induce (subVerts T r c.1 : Set W))
          ⟨c.1, self_mem_subVerts T ((T.mem_neighborFinset r c.1).mp c.2)⟩)
        (insert none ((F c).image some))) :
    IsTwoClosed T (glueChild T r true F) ∧
      score2 T (glueChild T r true F) = ∑ c : ↥(T.neighborFinset r),
        score2 (addParent (T.induce (subVerts T r c.1 : Set W))
            ⟨c.1, self_mem_subVerts T ((T.mem_neighborFinset r c.1).mp c.2)⟩)
          (insert none ((F c).image some)) := by
  classical
  let H := glueChild T r true F
  have hr : r ∈ H := (mem_glueChild_root T r true F).mpr rfl
  let Tc (c : ↥(T.neighborFinset r)) := T.induce (subVerts T r c.1 : Set W)
  let cr (c : ↥(T.neighborFinset r)) : ↥(subVerts T r c.1) :=
    ⟨c.1, self_mem_subVerts T ((T.mem_neighborFinset r c.1).mp c.2)⟩
  let Hc' (c : ↥(T.neighborFinset r)) : Finset (Option ↥(subVerts T r c.1)) :=
    insert none ((F c).image some)
  have hclT : IsTwoClosed T H := (isTwoClosed_def T H).mpr fun v hv u₁ hu₁ u₂ hu₂ h₁ h₂ ↦ by
    have hvr : v ≠ r := fun h ↦ hv (h ▸ hr)
    obtain ⟨c0, ⟨hc0, hvc⟩, -⟩ := exists_unique_subVerts T hT r hvr
    let c : ↥(T.neighborFinset r) := ⟨c0, hc0⟩
    have hrc : T.Adj r c.1 := (T.mem_neighborFinset r c.1).mp c.2
    let f : Option ↥(subVerts T r c.1) → W := Option.elim' r Subtype.val
    have hpre : ∀ u ∈ H, T.Adj v u →
        ∃ u' ∈ Hc' c, f u' = u ∧ (addParent (Tc c) (cr c)).Adj (some ⟨v, hvc⟩) u' := by
      intro u hu hadj
      by_cases hur : u = r
      · subst hur
        have hvc_eq : v = c.1 := (adj_root_subVerts_iff T hT hrc hvc).mp hadj.symm
        exact ⟨none, Finset.mem_insert_self _ _, rfl, Subtype.ext hvc_eq⟩
      · have hu_sub : u ∈ subVerts T r c.1 := mem_subVerts_of_adj T hvc hur hadj
        have huF : (⟨u, hu_sub⟩ : ↥(subVerts T r c.1)) ∈ F c :=
          (mem_glueChild_subVerts T hT r true F c ⟨u, hu_sub⟩).mp hu
        exact ⟨some ⟨u, hu_sub⟩, Finset.mem_insert_of_mem (Finset.mem_image_of_mem some huF),
          rfl, hadj⟩
    obtain ⟨u₁', hu₁', rfl, hadj₁'⟩ := hpre u₁ hu₁ h₁
    obtain ⟨u₂', hu₂', rfl, hadj₂'⟩ := hpre u₂ hu₂ h₂
    have hv' : some ⟨v, hvc⟩ ∉ Hc' c := by
      simp only [Hc', Finset.mem_insert, Finset.mem_image, reduceCtorEq, Option.some.injEq,
        exists_eq_right, false_or]
      exact fun h ↦ hv ((mem_glueChild_subVerts T hT r true F c ⟨v, hvc⟩).mpr h)
    exact congrArg f ((isTwoClosed_def _ _).mp (hcl c) (some ⟨v, hvc⟩) hv'
      u₁' hu₁' u₂' hu₂' hadj₁' hadj₂')
  refine ⟨hclT, ?_⟩
  have : Finite (T.induce (Hᶜ : Set W)).ConnectedComponent :=
    Finite.of_surjective _ Quot.mk_surjective
  let _ := Fintype.ofFinite (T.induce (Hᶜ : Set W)).ConnectedComponent
  let Gc (c : ↥(T.neighborFinset r)) :=
    (addParent (Tc c) (cr c)).induce ((Hc' c : Set (Option ↥(subVerts T r c.1)))ᶜ)
  have : ∀ c : ↥(T.neighborFinset r), Finite (Gc c).ConnectedComponent := fun _ ↦
    Finite.of_surjective _ Quot.mk_surjective
  let _ (c : ↥(T.neighborFinset r)) := Fintype.ofFinite (Gc c).ConnectedComponent
  let liftV (c : ↥(T.neighborFinset r)) (x : ↥((Hc' c : Set (Option ↥(subVerts T r c.1)))ᶜ)) :
      ↥(Hᶜ : Set W) :=
    match x with
    | ⟨none, hx⟩ => absurd (Finset.mem_insert_self none _) hx
    | ⟨some w, hx⟩ => ⟨w.1, fun h ↦ hx (Finset.mem_insert_of_mem (Finset.mem_image_of_mem some
        ((mem_glueChild_subVerts T hT r true F c w).mp h)))⟩
  let liftHom (c : ↥(T.neighborFinset r)) : Gc c →g T.induce (Hᶜ : Set W) :=
    ⟨liftV c, by
      rintro ⟨_ | u, hu⟩ ⟨_ | v, hv⟩ h
      · exact absurd (Finset.mem_insert_self none _) hu
      · exact absurd (Finset.mem_insert_self none _) hu
      · exact absurd (Finset.mem_insert_self none _) hv
      · exact h⟩
  have hreach_same : ∀ (c : ↥(T.neighborFinset r))
      (x y : ↥((Hc' c : Set (Option ↥(subVerts T r c.1)))ᶜ)),
      (T.induce (Hᶜ : Set W)).Reachable (liftV c x) (liftV c y) ↔ (Gc c).Reachable x y := by
    rintro c ⟨_ | u, hu⟩ ⟨_ | v, hv⟩
    · exact absurd (Finset.mem_insert_self none _) hu
    · exact absurd (Finset.mem_insert_self none _) hu
    · exact absurd (Finset.mem_insert_self none _) hv
    · rw [reachable_glue_same_subVerts_iff T hT r true F c u.2 v.2]
      exact (addParentComplIso (Tc c) (cr c) (F c)).reachable_iff.symm
  let toF : (T.induce (Hᶜ : Set W)).ConnectedComponent →
      Σ c : ↥(T.neighborFinset r), (Gc c).ConnectedComponent := fun C ↦
    let w := C.nonempty_supp.some
    let hwr : w.1 ≠ r := fun h ↦ w.2 (h ▸ hr)
    let ex := exists_unique_subVerts T hT r hwr
    let c : ↥(T.neighborFinset r) := ⟨ex.choose, ex.choose_spec.1.1⟩
    let hw_sub : w.1 ∈ subVerts T r c.1 := ex.choose_spec.1.2
    ⟨c, (Gc c).connectedComponentMk ⟨some ⟨w.1, hw_sub⟩, fun h ↦ by
      have hwF : (⟨w.1, hw_sub⟩ : ↥(subVerts T r c.1)) ∈ F c := by simpa [Hc'] using h
      exact w.2 ((mem_glueChild_subVerts T hT r true F c ⟨w.1, hw_sub⟩).mpr hwF)⟩⟩
  have htoF_left : ∀ C, (toF C).2.map (liftHom (toF C).1) = C := fun C ↦ by
    dsimp only [toF]
    rw [ConnectedComponent.map_mk]
    exact (ConnectedComponent.mem_supp_iff C _).mp C.nonempty_supp.some_mem
  have htoF_right : ∀ (p : Σ c : ↥(T.neighborFinset r), (Gc c).ConnectedComponent),
      toF (p.2.map (liftHom p.1)) = p := by
    rintro ⟨c, Cc⟩
    induction Cc using ConnectedComponent.ind with
    | h x =>
      rcases x with ⟨_ | u, hu⟩
      · exact absurd (Finset.mem_insert_self none _) hu
      · rw [ConnectedComponent.map_mk]
        let C := (T.induce (Hᶜ : Set W)).connectedComponentMk (liftV c ⟨some u, hu⟩)
        change toF C = ⟨c, (Gc c).connectedComponentMk ⟨some u, hu⟩⟩
        have hw_mk : (T.induce (Hᶜ : Set W)).connectedComponentMk C.nonempty_supp.some = C :=
          (ConnectedComponent.mem_supp_iff C _).mp C.nonempty_supp.some_mem
        have hreach : (T.induce (Hᶜ : Set W)).Reachable
            C.nonempty_supp.some (liftV c ⟨some u, hu⟩) :=
          ConnectedComponent.exact hw_mk
        have hwr : C.nonempty_supp.some.1 ≠ r := fun h ↦ C.nonempty_supp.some.2 (h ▸ hr)
        have hw_in_c : C.nonempty_supp.some.1 ∈ subVerts T r c.1 := by
          by_contra hnot
          obtain ⟨p⟩ := hreach.symm
          have hrm := mem_support_of_leave_subVerts T
            (p.map (Embedding.induce (Hᶜ : Set W)).toHom) u.2 hnot
          rw [Walk.support_map] at hrm
          obtain ⟨y, -, hyr⟩ := List.mem_map.mp hrm
          have hyr' : y.1 = r := hyr
          have hy2 := y.2
          rw [hyr'] at hy2
          exact hy2 hr
        have hc_eq : (exists_unique_subVerts T hT r hwr).choose = c.1 :=
          ((exists_unique_subVerts T hT r hwr).choose_spec.2 c.1 ⟨c.2, hw_in_c⟩).symm
        dsimp only [toF]
        refine Sigma.ext (Subtype.ext hc_eq) ?_
        have hSub : (⟨(exists_unique_subVerts T hT r hwr).choose,
            (exists_unique_subVerts T hT r hwr).choose_spec.1.1⟩ :
            ↥(T.neighborFinset r)) = c := Subtype.ext hc_eq
        have hsound : ∀ (c' : ↥(T.neighborFinset r)) (hc' : c' = c)
            (hw' : C.nonempty_supp.some.1 ∈ subVerts T r c'.1)
            (hn' : some ⟨C.nonempty_supp.some.1, hw'⟩ ∉ Hc' c'),
            HEq ((Gc c').connectedComponentMk ⟨some ⟨C.nonempty_supp.some.1, hw'⟩, hn'⟩)
              ((Gc c).connectedComponentMk ⟨some u, hu⟩) := by
          rintro c' rfl hw' hn'
          exact heq_of_eq (ConnectedComponent.sound
            ((hreach_same c' ⟨some ⟨C.nonempty_supp.some.1, hw'⟩, hn'⟩
              ⟨some u, hu⟩).mp hreach))
        exact hsound _ hSub _ _
  let hcomp_eqv : (T.induce (Hᶜ : Set W)).ConnectedComponent ≃
      Σ c : ↥(T.neighborFinset r), (Gc c).ConnectedComponent :=
    { toFun := toF
      invFun := fun ⟨c, Cc⟩ ↦ Cc.map (liftHom c)
      left_inv := htoF_left
      right_inv := htoF_right }
  change score2 T H = ∑ c : ↥(T.neighborFinset r), score2 (addParent (Tc c) (cr c)) (Hc' c)
  have hrhs : ∑ c : ↥(T.neighborFinset r), score2 (addParent (Tc c) (cr c)) (Hc' c) =
      ∑ c : ↥(T.neighborFinset r), ∑ Cc : (Gc c).ConnectedComponent,
        (1 + max 1 (freeCount (addParent (Tc c) (cr c)) (Hc' c) Cc)) :=
    Finset.sum_congr rfl fun c _ ↦ score2_eq_sum_freeCount (addParent (Tc c) (cr c)) (hcl c)
  rw [score2_eq_sum_freeCount T hclT, hrhs,
    ← Fintype.sum_sigma (f := fun p : Σ c : ↥(T.neighborFinset r), (Gc c).ConnectedComponent ↦
      1 + max 1 (freeCount (addParent (Tc p.1) (cr p.1)) (Hc' p.1) p.2))]
  refine Fintype.sum_equiv hcomp_eqv _ _ fun C ↦ ?_
  congr 2
  have hfree_eq_p : ∀ (p : Σ c : ↥(T.neighborFinset r), (Gc c).ConnectedComponent),
      freeCount T H (p.2.map (liftHom p.1)) =
        freeCount (addParent (Tc p.1) (cr p.1)) (Hc' p.1) p.2 := by
    intro p
    rw [freeCount_def, freeCount_def]
    have hrc := (T.mem_neighborFinset r p.1.1).mp p.1.2
    refine (Nat.card_congr
      { toFun := fun ⟨x, hmk, hf⟩ ↦ ⟨liftV p.1 x, by
          rw [← hmk]
          exact (ConnectedComponent.map_mk (liftHom p.1) x).symm, fun h hh hadj ↦ by
          rcases x with ⟨_ | u, hu⟩
          · exact absurd (Finset.mem_insert_self none _) hu
          · by_cases hhr : h = r
            · subst hhr
              have huc : u.1 = p.1.1 := (adj_root_subVerts_iff T hT hrc u.2).mp hadj.symm
              exact hf none (Finset.mem_insert_self _ _) (Subtype.ext huc)
            · have hh_sub : h ∈ subVerts T r p.1.1 := mem_subVerts_of_adj T u.2 hhr hadj
              have hhF := (mem_glueChild_subVerts T hT r true F p.1 ⟨h, hh_sub⟩).mp hh
              exact hf (some ⟨h, hh_sub⟩) (Finset.mem_insert_of_mem
                (Finset.mem_image_of_mem some hhF)) hadj⟩
        invFun := fun ⟨w, hmk, hf⟩ ↦
          let y0 := p.2.nonempty_supp.some
          have hp_mk : (Gc p.1).connectedComponentMk y0 = p.2 :=
            (ConnectedComponent.mem_supp_iff p.2 _).mp p.2.nonempty_supp.some_mem
          have hreach : (T.induce (Hᶜ : Set W)).Reachable w (liftV p.1 y0) := by
            apply ConnectedComponent.exact
            exact hmk.trans (hp_mk ▸ ConnectedComponent.map_mk (liftHom p.1) y0)
          have hw_in : w.1 ∈ subVerts T r p.1.1 := by
            by_contra hnot
            obtain ⟨q⟩ := hreach.symm
            rcases hrep : y0 with ⟨_ | u, hu⟩
            · exact absurd (Finset.mem_insert_self none _) hu
            · have hrm := mem_support_of_leave_subVerts T
                (q.map (Embedding.induce (Hᶜ : Set W)).toHom)
                (by simp [hrep, liftV]) hnot
              rw [Walk.support_map] at hrm
              obtain ⟨y, -, hyr⟩ := List.mem_map.mp hrm
              have hyr' : y.1 = r := hyr
              have hy2 := y.2
              rw [hyr'] at hy2
              exact hy2 hr
          let xw : ↥((Hc' p.1 : Set (Option ↥(subVerts T r p.1.1)))ᶜ) :=
            ⟨some ⟨w.1, hw_in⟩, fun h ↦ by
              have hwF : (⟨w.1, hw_in⟩ : ↥(subVerts T r p.1.1)) ∈ F p.1 := by simpa [Hc'] using h
              exact w.2 ((mem_glueChild_subVerts T hT r true F p.1 ⟨w.1, hw_in⟩).mpr hwF)⟩
          ⟨xw, (ConnectedComponent.sound
              ((hreach_same p.1 xw y0).mp hreach)).trans hp_mk, by
            rintro (_ | y) hy hadj
            · have hwc : w.1 = p.1.1 := congrArg Subtype.val hadj
              exact hf r hr (hwc ▸ hrc.symm)
            · have hyF : y ∈ F p.1 := by simpa [Hc'] using hy
              exact hf y.1 ((mem_glueChild_subVerts T hT r true F p.1 y).mpr hyF) hadj⟩
        left_inv := fun ⟨x, _, _⟩ ↦ match x with
          | ⟨none, hu⟩ => absurd (Finset.mem_insert_self none _) hu
          | ⟨some _, _⟩ => rfl
        right_inv := fun ⟨_, _, _⟩ ↦ rfl }).symm
  have hCeq : C = (hcomp_eqv C).2.map (liftHom (hcomp_eqv C).1) := (hcomp_eqv.left_inv C).symm
  conv_lhs => rw [hCeq]
  exact hfree_eq_p (hcomp_eqv C)

/-- Structural lemma 2 (`r ∉ H = glueChild T r false F`): `IsTwoClosed`, root `freeCount`, and
`otherScore2` decompose cleanly over children `c ∈ T.neighborFinset r`. -/
theorem score2_decomp_glue_false {W : Type u} [Fintype W] [DecidableEq W]
    (T : SimpleGraph W) [DecidableRel T.Adj] (hT : T.IsTree) (r : W)
    (F : ∀ c : ↥(T.neighborFinset r), Finset ↥(subVerts T r c.1))
    (hr_le : #(Finset.univ.filter fun c : ↥(T.neighborFinset r) ↦
      (⟨c.1, self_mem_subVerts T ((T.mem_neighborFinset r c.1).mp c.2)⟩ :
        ↥(subVerts T r c.1)) ∈ F c) ≤ 1)
    (hcl : ∀ c : ↥(T.neighborFinset r),
      IsTwoClosed (T.induce (subVerts T r c.1 : Set W)) (F c)) :
    let H := glueChild T r false F
    have hr : r ∉ H := by simp [H, mem_glueChild_root]
    IsTwoClosed T H ∧
      freeCount T H ((T.induce (Hᶜ : Set W)).connectedComponentMk ⟨r, hr⟩) =
        (if ∀ c : ↥(T.neighborFinset r),
            (⟨c.1, self_mem_subVerts T ((T.mem_neighborFinset r c.1).mp c.2)⟩ :
              ↥(subVerts T r c.1)) ∉ F c then 1 else 0) +
          (∑ c : ↥(T.neighborFinset r),
            if hc : (⟨c.1, self_mem_subVerts T ((T.mem_neighborFinset r c.1).mp c.2)⟩ :
                ↥(subVerts T r c.1)) ∉ F c then
              freeCount (T.induce (subVerts T r c.1 : Set W)) (F c)
                (((T.induce (subVerts T r c.1 : Set W)).induce
                    ((F c : Set _)ᶜ)).connectedComponentMk
                  ⟨⟨c.1, self_mem_subVerts T ((T.mem_neighborFinset r c.1).mp c.2)⟩, hc⟩)
            else 0) ∧
      otherScore2 T H hr =
        ∑ c : ↥(T.neighborFinset r),
          if hc : (⟨c.1, self_mem_subVerts T ((T.mem_neighborFinset r c.1).mp c.2)⟩ :
              ↥(subVerts T r c.1)) ∉ F c then
            otherScore2 (T.induce (subVerts T r c.1 : Set W)) (F c)
              (r := ⟨c.1, self_mem_subVerts T ((T.mem_neighborFinset r c.1).mp c.2)⟩) hc
          else
            score2 (T.induce (subVerts T r c.1 : Set W)) (F c) := by
  classical
  intro H hr
  let Tc (c : ↥(T.neighborFinset r)) := T.induce (subVerts T r c.1 : Set W)
  let cr (c : ↥(T.neighborFinset r)) : ↥(subVerts T r c.1) :=
    ⟨c.1, self_mem_subVerts T ((T.mem_neighborFinset r c.1).mp c.2)⟩
  let Gc (c : ↥(T.neighborFinset r)) := (Tc c).induce ((F c : Set _)ᶜ)
  have : Finite (T.induce (Hᶜ : Set W)).ConnectedComponent :=
    Finite.of_surjective _ Quot.mk_surjective
  let _ := Fintype.ofFinite (T.induce (Hᶜ : Set W)).ConnectedComponent
  have : ∀ c : ↥(T.neighborFinset r), Finite (Gc c).ConnectedComponent := fun _ ↦
    Finite.of_surjective _ Quot.mk_surjective
  let _ (c : ↥(T.neighborFinset r)) := Fintype.ofFinite (Gc c).ConnectedComponent
  let C_r := (T.induce (Hᶜ : Set W)).connectedComponentMk ⟨r, hr⟩
  have hclT : IsTwoClosed T H := (isTwoClosed_def T H).mpr fun v hv u₁ hu₁ u₂ hu₂ h₁ h₂ ↦ by
    by_cases hvr : v = r
    · subst v
      let c₁ : ↥(T.neighborFinset r) := ⟨u₁, (T.mem_neighborFinset r u₁).mpr h₁⟩
      let c₂ : ↥(T.neighborFinset r) := ⟨u₂, (T.mem_neighborFinset r u₂).mpr h₂⟩
      have h1 : cr c₁ ∈ F c₁ := (mem_glueChild_subVerts T hT r false F c₁ (cr c₁)).mp hu₁
      have h2 : cr c₂ ∈ F c₂ := (mem_glueChild_subVerts T hT r false F c₂ (cr c₂)).mp hu₂
      exact congrArg Subtype.val (Finset.card_le_one.mp hr_le
        c₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ c₁, h1⟩)
        c₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ c₂, h2⟩))
    · obtain ⟨c0, ⟨hc0, hvc⟩, -⟩ := exists_unique_subVerts T hT r hvr
      let c : ↥(T.neighborFinset r) := ⟨c0, hc0⟩
      have hu₁_sub := mem_subVerts_of_adj T hvc (fun h ↦ hr (h ▸ hu₁)) h₁
      have hu₂_sub := mem_subVerts_of_adj T hvc (fun h ↦ hr (h ▸ hu₂)) h₂
      have hvF : (⟨v, hvc⟩ : ↥(subVerts T r c.1)) ∉ F c := fun h ↦
        hv ((mem_glueChild_subVerts T hT r false F c ⟨v, hvc⟩).mpr h)
      have hu₁F := (mem_glueChild_subVerts T hT r false F c ⟨u₁, hu₁_sub⟩).mp hu₁
      have hu₂F := (mem_glueChild_subVerts T hT r false F c ⟨u₂, hu₂_sub⟩).mp hu₂
      exact congrArg Subtype.val ((isTwoClosed_def _ _).mp (hcl c)
        ⟨v, hvc⟩ hvF ⟨u₁, hu₁_sub⟩ hu₁F ⟨u₂, hu₂_sub⟩ hu₂F h₁ h₂)
  have hfree_eq : ∀ (c : ↥(T.neighborFinset r)) (u : ↥(subVerts T r c.1)),
      (∀ h ∈ H, ¬T.Adj u.1 h) ↔ (∀ h ∈ F c, ¬(Tc c).Adj u h) := by
    intro c u
    refine ⟨fun hf h hh hadj ↦ hf h.1 ((mem_glueChild_subVerts T hT r false F c h).mpr hh) hadj,
      fun hf h hh hadj ↦ ?_⟩
    have hh_sub := mem_subVerts_of_adj T u.2 (fun he ↦ hr (he ▸ hh)) hadj
    exact hf ⟨h, hh_sub⟩ ((mem_glueChild_subVerts T hT r false F c ⟨h, hh_sub⟩).mp hh) hadj
  have hfree_r :
      freeCount T H C_r =
        (if ∀ c : ↥(T.neighborFinset r), cr c ∉ F c then 1 else 0) +
          ∑ c : ↥(T.neighborFinset r),
            if hc : cr c ∉ F c then
              freeCount (Tc c) (F c) ((Gc c).connectedComponentMk ⟨cr c, hc⟩)
            else 0 := by
    rw [freeCount_def]
    let R : Type u := { _u : PUnit.{u + 1} // ∀ c : ↥(T.neighborFinset r), cr c ∉ F c }
    let OpenC := { c : ↥(T.neighborFinset r) // cr c ∉ F c }
    let OpenF (c : OpenC) := { u : ↥((F c.1 : Set _)ᶜ) //
      (Gc c.1).connectedComponentMk u = (Gc c.1).connectedComponentMk ⟨cr c.1, c.2⟩ ∧
      ∀ h ∈ F c.1, ¬(Tc c.1).Adj u.1 h }
    have heqv : {w : ↥(Hᶜ : Set W) //
        (T.induce (Hᶜ : Set W)).connectedComponentMk w = C_r ∧ ∀ h ∈ H, ¬T.Adj w.1 h} ≃
        R ⊕ Σ c : OpenC, OpenF c :=
      { toFun := fun ⟨w, hmk, hf⟩ ↦
          if hwr : w.1 = r then
            Sum.inl ⟨PUnit.unit, fun c hcF ↦
              hf c.1 ((mem_glueChild_subVerts T hT r false F c (cr c)).mpr hcF)
                (by rw [hwr]; exact (T.mem_neighborFinset r c.1).mp c.2)⟩
          else
            let ex := exists_unique_subVerts T hT r hwr
            let c : ↥(T.neighborFinset r) := ⟨ex.choose, ex.choose_spec.1.1⟩
            have hw_sub : w.1 ∈ subVerts T r c.1 := ex.choose_spec.1.2
            have hex := (reachable_glue_to_root_iff T hT r F c hr hw_sub).mp
              (ConnectedComponent.exact hmk)
            Sum.inr ⟨⟨c, hex.1⟩, ⟨⟨⟨w.1, hw_sub⟩,
              fun h ↦ w.2 ((mem_glueChild_subVerts T hT r false F c ⟨w.1, hw_sub⟩).mpr h)⟩,
              ConnectedComponent.sound hex.2, (hfree_eq c ⟨w.1, hw_sub⟩).mp hf⟩⟩
        invFun := fun
          | Sum.inl ⟨PUnit.unit, hall⟩ => ⟨⟨r, hr⟩, rfl, fun h hh hadj ↦ by
              let c : ↥(T.neighborFinset r) := ⟨h, (T.mem_neighborFinset r h).mpr hadj⟩
              exact hall c ((mem_glueChild_subVerts T hT r false F c (cr c)).mp hh)⟩
          | Sum.inr ⟨c, ⟨u, hmk, hf⟩⟩ =>
              ⟨⟨u.1.1, fun h ↦ u.2 ((mem_glueChild_subVerts T hT r false F c.1 u.1).mp h)⟩,
                ConnectedComponent.sound ((reachable_glue_to_root_iff T hT r F c.1 hr u.1.2).mpr
                  ⟨c.2, ConnectedComponent.exact hmk⟩),
                (hfree_eq c.1 u.1).mpr hf⟩
        left_inv := fun ⟨w, hmk, hf⟩ ↦ by
          by_cases hwr : w.1 = r
          · simp only [hwr, ↓reduceDIte]
            exact Subtype.ext (Subtype.ext hwr.symm)
          · simp only [hwr, ↓reduceDIte]
        right_inv := by
          rintro (⟨⟨⟩, hall⟩ | ⟨⟨c1, hc1⟩, ⟨u, hmk, hf⟩⟩)
          · simp
          · have hur : u.1.1 ≠ r := fun h ↦ by
              have hu2 := u.1.2
              rw [h] at hu2
              exact notMem_subVerts_root T r c1.1 hu2
            simp only [hur, ↓reduceDIte]
            have hc_eq : (exists_unique_subVerts T hT r hur).choose = c1.1 :=
              ((exists_unique_subVerts T hT r hur).choose_spec.2 c1.1 ⟨c1.2, u.1.2⟩).symm
            congr 1
            refine Sigma.ext (Subtype.ext (Subtype.ext hc_eq)) ?_
            have hSub : (⟨(exists_unique_subVerts T hT r hur).choose,
                (exists_unique_subVerts T hT r hur).choose_spec.1.1⟩ :
                ↥(T.neighborFinset r)) = c1 := Subtype.ext hc_eq
            have hsound : ∀ (c' : ↥(T.neighborFinset r)) (hc' : c' = c1)
                (ho' : cr c' ∉ F c') (x' : OpenF ⟨c', ho'⟩),
                x'.1.1.1 = u.1.1 → HEq x' (⟨u, hmk, hf⟩ : OpenF ⟨c1, hc1⟩) := by
              rintro c' rfl ho' ⟨⟨⟨w, hw⟩, hwn⟩, _, _⟩ hweq
              rcases u with ⟨⟨u0, hu0⟩, hun⟩
              dsimp only at hweq
              subst hweq
              rfl
            exact hsound _ hSub _ _ rfl }
    rw [Nat.card_congr heqv, Nat.card_sum, Nat.card_sigma]
    congr 1
    · split_ifs with hall
      · let _ : Unique R := ⟨⟨⟨PUnit.unit, hall⟩⟩, fun ⟨⟨⟩, _⟩ ↦ rfl⟩
        exact Nat.card_unique
      · have : IsEmpty R := ⟨fun ⟨_, h⟩ ↦ hall h⟩
        exact Nat.card_of_isEmpty
    · rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun c : ↥(T.neighborFinset r) ↦ cr c ∉ F c)]
      have hzero : ∑ c ∈ Finset.univ.filter (fun c : ↥(T.neighborFinset r) ↦ ¬cr c ∉ F c),
          (if hc : cr c ∉ F c then
            freeCount (Tc c) (F c) ((Gc c).connectedComponentMk ⟨cr c, hc⟩)
          else 0) = 0 :=
        Finset.sum_eq_zero fun c hc ↦ by simp [(Finset.mem_filter.mp hc).2]
      rw [hzero, add_zero,
        ← Finset.sum_coe_sort (Finset.univ.filter fun c : ↥(T.neighborFinset r) ↦ cr c ∉ F c)]
      let eOpen : OpenC ≃ ↥(Finset.univ.filter fun c : ↥(T.neighborFinset r) ↦ cr c ∉ F c) :=
        { toFun := fun ⟨c, hc⟩ ↦ ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc⟩⟩
          invFun := fun ⟨c, hc⟩ ↦ ⟨c, (Finset.mem_filter.mp hc).2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      refine Fintype.sum_equiv eOpen _ _ fun ⟨c, hc⟩ ↦ ?_
      simp only [eOpen, Equiv.coe_fn_mk]
      split_ifs with h
      · exact absurd h hc
      · rw [freeCount_def]; rfl
  have hother :
      otherScore2 T H hr =
        ∑ c : ↥(T.neighborFinset r),
          if hc : cr c ∉ F c then otherScore2 (Tc c) (F c) hc else score2 (Tc c) (F c) := by
    let Fiber (c : ↥(T.neighborFinset r)) :=
      {Cc : (Gc c).ConnectedComponent //
        ∀ hc : cr c ∉ F c, Cc ≠ (Gc c).connectedComponentMk ⟨cr c, hc⟩}
    let liftHom (c : ↥(T.neighborFinset r)) : Gc c →g T.induce (Hᶜ : Set W) :=
      ⟨fun u ↦ ⟨u.1.1, fun h ↦ u.2 ((mem_glueChild_subVerts T hT r false F c u.1).mp h)⟩,
        fun h ↦ h⟩
    let toF : {C : (T.induce (Hᶜ : Set W)).ConnectedComponent // C ≠ C_r} →
        Σ c : ↥(T.neighborFinset r), Fiber c := fun ⟨C, hne⟩ ↦
      let w := C.nonempty_supp.some
      have hw_mk : (T.induce (Hᶜ : Set W)).connectedComponentMk w = C :=
        (ConnectedComponent.mem_supp_iff C _).mp C.nonempty_supp.some_mem
      have hwr : w.1 ≠ r := fun h ↦ hne (hw_mk.symm.trans (by
        have : w = ⟨r, hr⟩ := Subtype.ext h; rw [this]))
      let ex := exists_unique_subVerts T hT r hwr
      let c : ↥(T.neighborFinset r) := ⟨ex.choose, ex.choose_spec.1.1⟩
      have hw_sub : w.1 ∈ subVerts T r c.1 := ex.choose_spec.1.2
      ⟨c, ⟨(Gc c).connectedComponentMk
        ⟨⟨w.1, hw_sub⟩,
          fun h ↦ w.2 ((mem_glueChild_subVerts T hT r false F c ⟨w.1, hw_sub⟩).mpr h)⟩,
        fun hc hEq ↦ hne (hw_mk.symm.trans (ConnectedComponent.sound
          ((reachable_glue_to_root_iff T hT r F c hr hw_sub).mpr
            ⟨hc, ConnectedComponent.exact hEq⟩)))⟩⟩
    let invF : (Σ c : ↥(T.neighborFinset r), Fiber c) →
        {C : (T.induce (Hᶜ : Set W)).ConnectedComponent // C ≠ C_r} := fun ⟨c, ⟨Cc, hne⟩⟩ ↦
      ⟨Cc.map (liftHom c), fun hEq ↦ by
        revert hne hEq
        induction Cc using ConnectedComponent.ind with
        | h u =>
          intro hne hEq
          rw [ConnectedComponent.map_mk] at hEq
          obtain ⟨hc, hreach_c⟩ := (reachable_glue_to_root_iff T hT r F c hr u.1.2).mp
            (ConnectedComponent.exact hEq)
          exact hne hc (ConnectedComponent.sound hreach_c)⟩
    have hleft : ∀ x, invF (toF x) = x := fun ⟨C, hne⟩ ↦ by
      refine Subtype.ext ?_
      change (toF ⟨C, hne⟩).2.1.map (liftHom (toF ⟨C, hne⟩).1) = C
      dsimp only [toF]
      rw [ConnectedComponent.map_mk]
      exact (ConnectedComponent.mem_supp_iff C _).mp C.nonempty_supp.some_mem
    have hright : ∀ p, toF (invF p) = p := by
      rintro ⟨c, ⟨Cc, hne⟩⟩
      revert hne
      induction Cc using ConnectedComponent.ind with
      | h u =>
        intro hne
        have hC_mk : ((Gc c).connectedComponentMk u).map (liftHom c) =
            (T.induce (Hᶜ : Set W)).connectedComponentMk (liftHom c u) :=
          ConnectedComponent.map_mk _ _
        let C := (T.induce (Hᶜ : Set W)).connectedComponentMk (liftHom c u)
        have hne_C : C ≠ C_r := fun hEq ↦ by
          have hr' := (reachable_glue_to_root_iff T hT r F c hr u.1.2).mp
            (ConnectedComponent.exact hEq)
          exact hne hr'.1 (ConnectedComponent.sound hr'.2)
        have hinv : invF ⟨c, ⟨(Gc c).connectedComponentMk u, hne⟩⟩ = ⟨C, hne_C⟩ :=
          Subtype.ext hC_mk
        rw [hinv]
        have hw_mk : (T.induce (Hᶜ : Set W)).connectedComponentMk C.nonempty_supp.some = C :=
          (ConnectedComponent.mem_supp_iff C _).mp C.nonempty_supp.some_mem
        have hreach : (T.induce (Hᶜ : Set W)).Reachable C.nonempty_supp.some (liftHom c u) :=
          ConnectedComponent.exact hw_mk
        have hwr : C.nonempty_supp.some.1 ≠ r := fun h ↦ hne_C (hw_mk.symm.trans (by
          have : C.nonempty_supp.some = ⟨r, hr⟩ := Subtype.ext h; rw [this]))
        have hw_in : C.nonempty_supp.some.1 ∈ subVerts T r c.1 := by
          by_contra hnot
          obtain ⟨q⟩ := hreach.symm
          have hrm := mem_support_of_leave_subVerts T
            (q.map (Embedding.induce (Hᶜ : Set W)).toHom) u.1.2 hnot
          rw [Walk.support_map] at hrm
          obtain ⟨y, hy, hyr⟩ := List.mem_map.mp hrm
          have hyr' : y.1 = r := hyr
          have hyeq : y = ⟨r, hr⟩ := Subtype.ext hyr'
          exact hne_C (ConnectedComponent.sound ⟨hyeq ▸ q.takeUntil y hy⟩)
        have hc_eq : (exists_unique_subVerts T hT r hwr).choose = c.1 :=
          ((exists_unique_subVerts T hT r hwr).choose_spec.2 c.1 ⟨c.2, hw_in⟩).symm
        dsimp only [toF]
        refine Sigma.ext (Subtype.ext hc_eq) ?_
        have hSub : (⟨(exists_unique_subVerts T hT r hwr).choose,
            (exists_unique_subVerts T hT r hwr).choose_spec.1.1⟩ :
            ↥(T.neighborFinset r)) = c := Subtype.ext hc_eq
        have hsound : ∀ (c' : ↥(T.neighborFinset r)) (hc' : c' = c)
            (hw' : C.nonempty_supp.some.1 ∈ subVerts T r c'.1)
            (hn' : ⟨C.nonempty_supp.some.1, hw'⟩ ∉ F c')
            (hfb : ∀ hc : cr c' ∉ F c',
              (Gc c').connectedComponentMk ⟨⟨C.nonempty_supp.some.1, hw'⟩, hn'⟩ ≠
                (Gc c').connectedComponentMk ⟨cr c', hc⟩),
            HEq (⟨(Gc c').connectedComponentMk
                  ⟨⟨C.nonempty_supp.some.1, hw'⟩, hn'⟩, hfb⟩ : Fiber c')
              (⟨(Gc c).connectedComponentMk u, hne⟩ : Fiber c) := by
          rintro c' rfl hw' hn' hfb
          exact heq_of_eq (Subtype.ext (ConnectedComponent.sound
            ((reachable_glue_same_subVerts_iff T hT r false F c' hw' u.1.2).mp hreach)))
        exact hsound _ hSub _ _ _
    let hcomp_eqv : {C : (T.induce (Hᶜ : Set W)).ConnectedComponent // C ≠ C_r} ≃
        Σ c : ↥(T.neighborFinset r), Fiber c :=
      { toFun := toF
        invFun := invF
        left_inv := hleft
        right_inv := hright }
    have hother_sum : otherScore2 T H hr =
        ∑ C : {C : (T.induce (Hᶜ : Set W)).ConnectedComponent // C ≠ C_r},
          (1 + max 1 (freeCount T H C.1)) := by
      rw [otherScore2_eq T H hr (Finset.univ.erase C_r) (by simp [C_r]),
        ← Finset.sum_coe_sort (Finset.univ.erase C_r)]
      exact Fintype.sum_equiv
        { toFun := fun ⟨C, hC⟩ ↦ ⟨C, Finset.ne_of_mem_erase hC⟩
          invFun := fun ⟨C, hne⟩ ↦ ⟨C, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ C⟩⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl } _ _ fun _ ↦ rfl
    rw [hother_sum]
    have hfree_p : ∀ (p : Σ c : ↥(T.neighborFinset r), Fiber c),
        freeCount T H (invF p).1 = freeCount (Tc p.1) (F p.1) p.2.1 := by
      rintro ⟨c, ⟨Cc, hne⟩⟩
      dsimp only [invF]
      rw [freeCount_def, freeCount_def]
      refine (Nat.card_congr
        { toFun := fun ⟨u, hmk, hf⟩ ↦ ⟨liftHom c u, by
            rw [← hmk, ConnectedComponent.map_mk],
            (hfree_eq c u.1).mpr hf⟩
          invFun := fun ⟨w, hmk, hf⟩ ↦
            let y0 := Cc.nonempty_supp.some
            have hp_mk : (Gc c).connectedComponentMk y0 = Cc :=
              (ConnectedComponent.mem_supp_iff Cc _).mp Cc.nonempty_supp.some_mem
            have hreach : (T.induce (Hᶜ : Set W)).Reachable w (liftHom c y0) := by
              apply ConnectedComponent.exact
              exact hmk.trans (hp_mk ▸ ConnectedComponent.map_mk (liftHom c) y0)
            have hw_in : w.1 ∈ subVerts T r c.1 := by
              by_contra hnot
              obtain ⟨q⟩ := hreach.symm
              have hrm := mem_support_of_leave_subVerts T
                (q.map (Embedding.induce (Hᶜ : Set W)).toHom) y0.1.2 hnot
              rw [Walk.support_map] at hrm
              obtain ⟨y, hy, hyr⟩ := List.mem_map.mp hrm
              have hyr' : y.1 = r := hyr
              have hyeq : y = ⟨r, hr⟩ := Subtype.ext hyr'
              have hCne : Cc.map (liftHom c) ≠ C_r := (invF ⟨c, ⟨Cc, hne⟩⟩).2
              exact hCne (hmk.symm.trans (ConnectedComponent.sound
                (hreach.trans ⟨hyeq ▸ q.takeUntil y hy⟩)))
            ⟨⟨⟨w.1, hw_in⟩,
                fun h ↦ w.2 ((mem_glueChild_subVerts T hT r false F c ⟨w.1, hw_in⟩).mpr h)⟩,
              (ConnectedComponent.sound
                ((reachable_glue_same_subVerts_iff T hT r false F c hw_in
                  y0.1.2).mp hreach)).trans hp_mk,
              (hfree_eq c ⟨w.1, hw_in⟩).mp hf⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }).symm
    have hfree_fib : ∀ (C : {C : (T.induce (Hᶜ : Set W)).ConnectedComponent // C ≠ C_r}),
        freeCount T H C.1 =
          freeCount (Tc (hcomp_eqv C).1) (F (hcomp_eqv C).1) (hcomp_eqv C).2.1 := by
      intro C
      have hCeq : C = invF (hcomp_eqv C) := (hcomp_eqv.left_inv C).symm
      conv_lhs => rw [hCeq]
      exact hfree_p (hcomp_eqv C)
    calc ∑ C : {C : (T.induce (Hᶜ : Set W)).ConnectedComponent // C ≠ C_r},
          (1 + max 1 (freeCount T H C.1))
        = ∑ p : Σ c : ↥(T.neighborFinset r), Fiber c,
            (1 + max 1 (freeCount (Tc p.1) (F p.1) p.2.1)) :=
          Fintype.sum_equiv hcomp_eqv _ _ fun C ↦ by rw [hfree_fib C]
      _ = ∑ c : ↥(T.neighborFinset r),
            ∑ Cc : Fiber c, (1 + max 1 (freeCount (Tc c) (F c) Cc.1)) := Fintype.sum_sigma _
      _ = ∑ c : ↥(T.neighborFinset r),
            if hc : cr c ∉ F c then otherScore2 (Tc c) (F c) hc else score2 (Tc c) (F c) := by
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          split_ifs with hc
          · rw [score2_eq_sum_freeCount (Tc c) (hcl c)]
            exact Fintype.sum_equiv
              { toFun := fun ⟨Cc, _⟩ ↦ Cc
                invFun := fun Cc ↦ ⟨Cc, fun h ↦ absurd hc h⟩
                left_inv := fun _ ↦ rfl
                right_inv := fun _ ↦ rfl } _ _ fun _ ↦ rfl
          · rw [otherScore2_eq (Tc c) (F c) hc
                (Finset.univ.erase ((Gc c).connectedComponentMk ⟨cr c, hc⟩)) (by simp [Gc]),
              ← Finset.sum_coe_sort (Finset.univ.erase _)]
            exact Fintype.sum_equiv
              { toFun := fun ⟨Cc, hne⟩ ↦ ⟨Cc, Finset.mem_erase.mpr ⟨hne hc, Finset.mem_univ Cc⟩⟩
                invFun := fun ⟨Cc, hmem⟩ ↦ ⟨Cc, fun _ ↦ Finset.ne_of_mem_erase hmem⟩
                left_inv := fun _ ↦ rfl
                right_inv := fun _ ↦ rfl } _ _ fun _ ↦ rfl
  exact ⟨hclT, hfree_r, hother⟩

end TreeDecomp

end Papers.arxiv_2107_10610

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge L. Arocha, Jorge Fernández-Hidalgo,
   "Reconstructing triangulations of 3-manifolds from their intersection matrix",
   arXiv:2102.13230, https://arxiv.org/abs/2102.13230. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.FrameworkGlobalRigidity.SphereTriangulation
public import Papers.arxiv_2102_13230.Extension
public import Papers.arxiv_2102_13230.Shells3DCyclic
public import Papers.arxiv_2102_13230.ThreeManifoldLinks

import PaperLib.AlgebraicTopology.SimplicialComplex.SurfaceTriangulation.LinkCycle
import PaperLib.AlgebraicTopology.SimplicialComplex.SurfaceTriangulation.Orientability
import PaperLib.Combinatorics.StructuralDecomposition.PlanarRotation
import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.ZeroDimensional

/-!
# Planarity of Combinatorial 2-Sphere Links and Cyclic Wheel Helpers

Formalizes Kuratowski planarity of finite combinatorial $2$-sphere triangulations and cyclic
edge-wheel helpers used in Section 4 of Arocha and Fernández-Hidalgo (`arXiv:2102.13230`,
`condition.tex`):
- Every finite combinatorial $2$-sphere triangulation carries a canonical dart-level
  `SimpleGraph.PlanarRotation` induced by its combinatorial orientation, hence its $1$-skeleton is
  Kuratowski-planar (`isKuratowskiPlanar_of_isSphereTriangulation`,
  `isKuratowskiPlanar_activeComplex_link`).

## Source correspondence & errata

- `condition.tex` (Section 4, Lemmas 4.3, 4.6, and 4.9).
- Source discrepancies: None.
-/

@[expose] public section

namespace Papers.arxiv_2102_13230

open Finset PreAbstractSimplicialComplex AbstractSimplicialComplex SimpleGraph Equiv Equiv.Perm
  MulAction TauCeti

/-! ### 1. Planarity of combinatorial 2-sphere links -/

section SphereLinkPlanarity

private lemma triple_swap12 {ι : Type*} [DecidableEq ι] (a b c : ι) :
    ({a, b, c} : Finset ι) = {b, a, c} := by ext x; simp; tauto

private lemma triple_swap23 {ι : Type*} [DecidableEq ι] (a b c : ι) :
    ({a, b, c} : Finset ι) = {a, c, b} := by ext x; simp; tauto

private lemma card_triple_of_ne {α : Type*} [DecidableEq α] {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : ({a, b, c} : Finset α).card = 3 := by
  rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]

private lemma perm_sameCycle_invariant {α β : Type*} {σ : Perm α} (f : α → β)
    (hstep : ∀ x, f (σ x) = f x) {x y : α} (hsc : σ.SameCycle x y) : f x = f y := by
  obtain ⟨k, rfl⟩ := hsc; induction k using Int.induction_on generalizing x with
  | zero => rfl
  | succ k ih => rw [zpow_add_one, Perm.mul_apply, ← ih, hstep]
  | pred k ih =>
    rw [zpow_sub_one, Perm.mul_apply, ← ih, Perm.inv_def, ← hstep (σ.symm x), σ.apply_symm_apply]

/-- Every finite combinatorial $2$-sphere triangulation has a Kuratowski-planar $1$-skeleton. -/
theorem isKuratowskiPlanar_of_isSphereTriangulation {ι : Type*}
    {A : AbstractSimplicialComplex ι} (hA : A.IsSphereTriangulation) :
    A.oneSkeleton.IsKuratowskiPlanar := by
  classical
  obtain ⟨hclosed, horient, heuler⟩ := isSphereTriangulation_iff.mp hA
  let _ : Finite ι := hclosed.isSurfaceTriangulation.finite
  let _ : Fintype ι := Fintype.ofFinite ι
  obtain ⟨o, halt, hcompat⟩ := isCombinatoriallyOrientable_iff_finset.mp horient
  have ho_rot : ∀ {a b c : ι}, a ≠ b → b ≠ c → a ≠ c → ({a, b, c} : Finset ι) ∈ A →
      o b c a = o a b c ∧ o c a b = o a b c := fun {a b c} hab hbc hac hm ↦
    ⟨by rw [(halt b a c hab.symm hac hbc (triple_swap12 a b c ▸ hm)).2,
        (halt a b c hab hbc hac hm).1, Bool.not_not],
     by rw [(halt a c b hac hbc.symm hab (triple_swap23 a b c ▸ hm)).1,
        (halt a b c hab hbc hac hm).2, Bool.not_not]⟩
  have hex_pos : ∀ d : A.oneSkeleton.Dart, ∃ w : ι, w ≠ d.fst ∧ w ≠ d.snd ∧
      ({d.fst, d.snd, w} : Finset ι) ∈ A ∧ o d.fst d.snd w = true := fun d ↦ by
    obtain ⟨w₁, w₂, hwne, hw₁u, hw₁v, hw₂u, hw₂v, hm₁, hm₂, -⟩ :=
      hclosed.exists_two_triangles_of_edge d.adj
    have hne := hcompat _ _ _ _ d.adj.ne hw₁u.symm hw₁v.symm hw₂u.symm hw₂v.symm hwne hm₁ hm₂
    rcases ho1 : o d.fst d.snd w₁ with _ | _
    · exact ⟨w₂, hw₂u, hw₂v, hm₂, by cases ho2 : o d.fst d.snd w₂ <;> simp_all⟩
    · exact ⟨w₁, hw₁u, hw₁v, hm₁, ho1⟩
  let nextVert : A.oneSkeleton.Dart → ι := fun d ↦ (hex_pos d).choose
  have hnv_spec : ∀ d : A.oneSkeleton.Dart, nextVert d ≠ d.fst ∧ nextVert d ≠ d.snd ∧
      ({d.fst, d.snd, nextVert d} : Finset ι) ∈ A ∧ o d.fst d.snd (nextVert d) = true :=
    fun d ↦ (hex_pos d).choose_spec
  have hnv_eq : ∀ (d : A.oneSkeleton.Dart) {w : ι}, w ≠ d.fst → w ≠ d.snd →
      ({d.fst, d.snd, w} : Finset ι) ∈ A → o d.fst d.snd w = true → nextVert d = w :=
    fun d w hu hv hm ho ↦ by_contra fun hne ↦
      hcompat _ _ _ _ d.adj.ne (hnv_spec d).1.symm (hnv_spec d).2.1.symm hu.symm hv.symm hne
        (hnv_spec d).2.2.1 hm ((hnv_spec d).2.2.2.trans ho.symm)
  let rotFun : A.oneSkeleton.Dart → A.oneSkeleton.Dart := fun d ↦
    ⟨(d.fst, nextVert d), AbstractSimplicialComplex.oneSkeleton_adj.mpr ⟨(hnv_spec d).1.symm,
      (A.isRelLowerSet_faces (hnv_spec d).2.2.1).2
        (Finset.insert_subset (Finset.mem_insert_self _ _)
          (Finset.singleton_subset_iff.mpr
            (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))))
        (Finset.insert_nonempty d.fst {nextVert d})⟩⟩
  have hrot_inj : Function.Injective rotFun := fun d₁ d₂ heq ↦ by
    have hfst : d₁.fst = d₂.fst := congrArg (·.fst) heq
    have hsnd : nextVert d₁ = nextVert d₂ := congrArg (·.snd) heq
    obtain ⟨hw1u, hw1v, hm1, ho1⟩ := hnv_spec d₁; obtain ⟨hw2u, hw2v, hm2, ho2⟩ := hnv_spec d₂
    refine SimpleGraph.Dart.ext _ _ (Prod.ext hfst (by_contra fun hvne ↦ ?_))
    have hm1' : ({d₁.fst, nextVert d₁, d₁.snd} : Finset ι) ∈ A :=
      triple_swap23 d₁.fst d₁.snd (nextVert d₁) ▸ hm1
    have hm2' : ({d₁.fst, nextVert d₁, d₂.snd} : Finset ι) ∈ A := by
      rw [hfst, hsnd]; exact triple_swap23 d₂.fst d₂.snd (nextVert d₂) ▸ hm2
    have ho1' : o d₁.fst (nextVert d₁) d₁.snd = !o d₁.fst d₁.snd (nextVert d₁) :=
      (halt d₁.fst d₁.snd (nextVert d₁) d₁.adj.ne hw1v.symm hw1u.symm hm1).2
    have ho2' : o d₁.fst (nextVert d₁) d₂.snd = !o d₂.fst d₂.snd (nextVert d₂) := by
      rw [hfst, hsnd]
      exact (halt d₂.fst d₂.snd (nextVert d₂) d₂.adj.ne hw2v.symm hw2u.symm hm2).2
    exact hcompat d₁.fst (nextVert d₁) d₁.snd d₂.snd hw1u.symm d₁.adj.ne hw1v
      (hfst ▸ d₂.adj.ne) (hsnd ▸ hw2v) hvne hm1' hm2' (by rw [ho1', ho1, ho2', ho2])
  let rot : Perm A.oneSkeleton.Dart :=
    Equiv.ofBijective rotFun ((Fintype.bijective_iff_injective_and_card rotFun).mpr ⟨hrot_inj, rfl⟩)
  let facePerm : Perm A.oneSkeleton.Dart := dartRev A.oneSkeleton * rot
  have hface_nv : ∀ d : A.oneSkeleton.Dart, nextVert (facePerm d) = d.snd := fun d ↦ by
    obtain ⟨hwu, hwv, hm, ho⟩ := hnv_spec d
    have hfp_fst : (facePerm d).fst = nextVert d := rfl
    have hfp_snd : (facePerm d).snd = d.fst := rfl
    have hm' : ({(facePerm d).fst, (facePerm d).snd, d.snd} : Finset ι) ∈ A := by
      rw [hfp_fst, hfp_snd]
      exact triple_swap12 d.fst (nextVert d) d.snd ▸ triple_swap23 d.fst d.snd (nextVert d) ▸ hm
    have ho' : o (facePerm d).fst (facePerm d).snd d.snd = true := by
      rw [hfp_fst, hfp_snd, (ho_rot d.adj.ne hwv.symm hwu.symm hm).2, ho]
    exact hnv_eq (facePerm d) hwv.symm d.adj.ne.symm hm' ho'
  have hsame_fst : ∀ d₁ d₂ : A.oneSkeleton.Dart, d₁.fst = d₂.fst → rot.SameCycle d₁ d₂ := by
    intro d₁ d₂ hfst; let u := d₁.fst
    have hcyc := isInteriorVertex_iff.mp (hclosed.isInteriorVertex u)
    set m := (A.vertexLink u).vertices.ncard
    obtain ⟨c, _, hc_verts, hc_adj⟩ := hcyc.exists_cyclic_enum
    have hm0 : 0 < m := by have := hcyc.three_le_ncard_vertices; omega
    let nx : Fin m → Fin m := fun i ↦ ⟨(i.1 + 1) % m, Nat.mod_lt _ hm0⟩
    have hstep_tri : ∀ i : Fin m, c i ≠ c (nx i) ∧ c i ≠ u ∧ c (nx i) ≠ u ∧
        ({u, c i, c (nx i)} : Finset ι) ∈ A := fun i ↦ by
      obtain ⟨h1, h2, h3, h4⟩ := oneSkeleton_vertexLink_adj_iff.mp
        ((hc_adj i (nx i)).mpr (cycAdj_iff.mpr (Or.inl rfl)))
      refine ⟨h1, h2.symm, h3.symm, ?_⟩
      convert h4 using 1
    let dartAt : Fin m → A.oneSkeleton.Dart := fun i ↦
      ⟨(u, c i), AbstractSimplicialComplex.oneSkeleton_adj.mpr ⟨(hstep_tri i).2.1.symm,
        (A.isRelLowerSet_faces (hstep_tri i).2.2.2).2 (by simp) (Finset.insert_nonempty _ _)⟩⟩
    have hwalk : ∀ r : ℕ, rot.SameCycle (dartAt ⟨0, hm0⟩) (dartAt ⟨r % m, Nat.mod_lt _ hm0⟩) :=
      Nat.rec (Perm.SameCycle.refl (f := rot) (dartAt ⟨0, hm0⟩)) fun r ih ↦ ih.trans (by
        set i : Fin m := ⟨r % m, Nat.mod_lt _ hm0⟩
        rw [show (⟨(r + 1) % m, Nat.mod_lt _ hm0⟩ : Fin m) = nx i from
          Fin.ext (by simp [i, nx, Nat.add_mod])]
        obtain ⟨hcc, hcu, hcnu, hm⟩ := hstep_tri i
        rcases ho : o u (c i) (c (nx i)) with _ | _
        · exact Perm.SameCycle.symm ⟨1, SimpleGraph.Dart.ext _ _ (Prod.ext rfl
            (hnv_eq _ hcu hcc (triple_swap23 u (c i) (c (nx i)) ▸ hm)
              (by rw [(halt u (c i) (c (nx i)) hcu.symm hcc hcnu.symm hm).2, ho]; rfl)))⟩
        · exact ⟨1, SimpleGraph.Dart.ext _ _ (Prod.ext rfl (hnv_eq _ hcnu hcc.symm hm ho))⟩)
    have hsc : ∀ d : A.oneSkeleton.Dart, d.fst = u →
        rot.SameCycle (dartAt ⟨0, hm0⟩) d := fun d hdu ↦ by
      obtain ⟨i, hi⟩ := hc_verts ▸ (mem_vertices_vertexLink_iff.mpr (hdu ▸ d.adj))
      have hmod_i : (⟨i.1 % m, Nat.mod_lt _ hm0⟩ : Fin m) = i := Fin.ext (Nat.mod_eq_of_lt i.2)
      have hdart_i : dartAt i = d := SimpleGraph.Dart.ext _ _ (Prod.ext hdu.symm hi)
      simpa [hmod_i, hdart_i] using hwalk i.1
    exact (hsc d₁ rfl).symm.trans (hsc d₂ hfst.symm)
  have h4 := hclosed.four_le_natCard
  have hnoiso : ∀ v : ι, ∃ w : ι, A.oneSkeleton.Adj v w := fun v ↦ by
    obtain ⟨w, hwv⟩ : ∃ w : ι, w ≠ v := by
      by_contra hall; push Not at hall
      have := Fintype.card_le_one_iff.mpr fun a b ↦ (hall a).trans (hall b).symm
      rw [Nat.card_eq_fintype_card] at h4; omega
    obtain ⟨p⟩ := hclosed.isSurfaceTriangulation.oneSkeleton_connected.preconnected v w
    cases p with | nil => exact False.elim (hwv rfl) | @cons _ u _ hvu _ => exact ⟨u, hvu⟩
  have hne_dart : Nonempty A.oneSkeleton.Dart :=
    let ⟨v⟩ := hclosed.isSurfaceTriangulation.nonempty; let ⟨w, hvw⟩ := hnoiso v; ⟨⟨(v, w), hvw⟩⟩
  have horb_eq : ∀ {α γ : Type _} [Fintype α] [Fintype γ] (σ : Perm α) (g : α → γ),
      (∀ x, g (σ x) = g x) → (∀ y, ∃ x, g x = y) →
      (∀ x₁ x₂, g x₁ = g x₂ → σ.SameCycle x₁ x₂) → orbitCount σ = Fintype.card γ :=
    fun σ g hs hsu hi ↦ by
      rw [orbitCount_def, Nat.card_congr
        { toFun := Quotient.lift g fun _ _ ↦ perm_sameCycle_invariant g hs
          invFun := fun y ↦ ⟦(hsu y).choose⟧
          left_inv := fun q ↦ Quotient.inductionOn q fun x ↦
            Quotient.sound (hi _ x (hsu (g x)).choose_spec)
          right_inv := fun y ↦ (hsu y).choose_spec : Quotient (SameCycle.setoid σ) ≃ _ },
        Nat.card_eq_fintype_card]
  have horb_rot : orbitCount rot = A.faceCount 0 :=
    (horb_eq rot (fun d : A.oneSkeleton.Dart ↦ d.fst) (fun _ ↦ rfl)
      (fun v : ι ↦ ⟨⟨(v, (hnoiso v).choose), (hnoiso v).choose_spec⟩, rfl⟩) hsame_fst).trans
      (by rw [faceCount_zero_eq_natCard A, Nat.card_eq_fintype_card])
  have horb_rev : orbitCount (dartRev A.oneSkeleton) = A.faceCount 1 := by
    have hpm := (dartRev_isPerfectMatching A.oneSkeleton).two_mul_orbitCount
    let KEdges : Finset (Finset ι) := Finset.univ.filter fun e ↦ e ∈ A ∧ e.card = 2
    let fPair : Finset ι → Finset (ι × ι) := fun e ↦
      Finset.univ.filter fun p : ι × ι ↦ ({p.1, p.2} : Finset ι) = e ∧ p.1 ≠ p.2
    have hfPair_card : ∀ e ∈ KEdges, (fPair e).card = 2 := fun e he ↦ by
      obtain ⟨_, hc2⟩ := (Finset.mem_filter.mp he).2
      obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hc2
      have heq : fPair {u, v} = {(u, v), (v, u)} := by
        ext ⟨x, y⟩
        simp only [fPair, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Prod.mk.injEq, Finset.Subset.antisymm_iff, Finset.subset_iff]
        constructor
        · rintro ⟨⟨hsub, hsup⟩, hne⟩
          rcases hsub (Or.inl rfl) with rfl | rfl <;> rcases hsub (Or.inr rfl) with h | h <;>
            subst h <;>
            first | exact absurd rfl hne | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨⟨fun _ h ↦ h, fun _ h ↦ h⟩, huv⟩
          · exact ⟨⟨fun _ h ↦ h.symm, fun _ h ↦ h.symm⟩, huv.symm⟩
      rw [heq, Finset.card_pair (fun h ↦ huv (Prod.mk.inj h).1)]
    have hdart_card : Nat.card A.oneSkeleton.Dart = 2 * KEdges.card := by
      rw [Nat.card_eq_fintype_card,
        Fintype.card_congr
          { toFun := fun d : A.oneSkeleton.Dart ↦ ⟨d.toProd, d.adj⟩
            invFun := fun p : { p : ι × ι // A.oneSkeleton.Adj p.1 p.2 } ↦ ⟨p.1, p.2⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl },
        Fintype.card_of_subtype
          (Finset.univ.filter fun p : ι × ι ↦ A.oneSkeleton.Adj p.1 p.2) (fun _ ↦ by simp),
        show (Finset.univ.filter fun p : ι × ι ↦ A.oneSkeleton.Adj p.1 p.2) =
          KEdges.biUnion fPair by
            ext ⟨x, y⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, KEdges,
              fPair, AbstractSimplicialComplex.oneSkeleton_adj]
            exact ⟨fun ⟨hxy, hm⟩ ↦ ⟨{x, y}, ⟨hm, Finset.card_pair hxy⟩, rfl, hxy⟩,
              fun ⟨e, ⟨hm, _⟩, he, hxy⟩ ↦ ⟨hxy, he ▸ hm⟩⟩,
        Finset.card_biUnion (fun e₁ _ e₂ _ hne ↦ Finset.disjoint_left.mpr fun p hp1 hp2 ↦ hne (by
          rw [← ((Finset.mem_filter.mp hp1).2.1), ((Finset.mem_filter.mp hp2).2.1)])),
        Finset.sum_congr rfl hfPair_card, Finset.sum_const, smul_eq_mul, mul_comm]
    rw [AbstractSimplicialComplex.faceCount_def, PreAbstractSimplicialComplex.faceCount_def,
      show {σ : Finset ι | σ ∈ A.toPreAbstractSimplicialComplex ∧ σ.card = 1 + 1} =
        (KEdges : Set (Finset ι)) by ext e; simp [KEdges],
      Set.ncard_coe_finset]; omega
  let Tri := {t : Finset ι // t ∈ A ∧ t.card = 3}
  have horb_face : orbitCount facePerm = A.faceCount 2 := by
    let toTri : A.oneSkeleton.Dart → Tri := fun d ↦
      ⟨{d.fst, d.snd, nextVert d}, (hnv_spec d).2.2.1,
        card_triple_of_ne d.adj.ne (hnv_spec d).1.symm (hnv_spec d).2.1.symm⟩
    refine (horb_eq facePerm toTri
      (fun d ↦ Subtype.ext (by
        dsimp [toTri]; rw [hface_nv d]
        exact (triple_swap12 (nextVert d) d.fst d.snd).trans
          (triple_swap23 d.fst (nextVert d) d.snd)))
      (fun ⟨t, htA, htc⟩ ↦ by
        obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp htc
        have hadj : A.oneSkeleton.Adj a b := AbstractSimplicialComplex.oneSkeleton_adj.mpr ⟨hab,
          (A.isRelLowerSet_faces htA).2 (by simp) (Finset.insert_nonempty a {b})⟩
        rcases ho : o a b c with _ | _
        · exact ⟨⟨(b, a), hadj.symm⟩, Subtype.ext (by
            dsimp [toTri]; rw [hnv_eq _ hbc.symm hac.symm (triple_swap12 a b c ▸ htA)
              (by rw [(halt a b c hab hbc hac htA).1, ho]; rfl), triple_swap12])⟩
        · exact ⟨⟨(a, b), hadj⟩, Subtype.ext (by
            dsimp [toTri]; rw [hnv_eq _ hac.symm hbc.symm htA ho])⟩)
      (fun d₁ d₂ heq ↦ by
        have hset : ({d₂.fst, d₂.snd, nextVert d₂} : Finset ι) = {d₁.fst, d₁.snd, nextVert d₁} :=
          congrArg Subtype.val heq.symm
        obtain ⟨hw1u, hw1v, hm1, ho1⟩ := hnv_spec d₁; obtain ⟨hw2u, hw2v, hm2, ho2⟩ := hnv_spec d₂
        have hmem : ∀ x ∈ ({d₂.fst, d₂.snd, nextVert d₂} : Finset ι),
            x = d₁.fst ∨ x = d₁.snd ∨ x = nextVert d₁ :=
          fun x hx ↦ by rw [hset] at hx; simpa using hx
        have h3_of : ∀ {x : ι}, x ∈ ({d₂.fst, d₂.snd, nextVert d₂} : Finset ι) →
            x ≠ d₂.fst → x ≠ d₂.snd → nextVert d₂ = x := fun hx h1 h2 ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx; tauto
        rcases hmem d₂.fst (by simp) with h1 | h1 | h1 <;>
          rcases hmem d₂.snd (by simp) with h2 | h2 | h2
        · exact False.elim (d₂.adj.ne (h1.trans h2.symm))
        · exact (show d₂ = d₁ from SimpleGraph.Dart.ext _ _ (Prod.ext h1 h2)) ▸
            Perm.SameCycle.refl (f := facePerm) d₂
        · exfalso
          have h3 : nextVert d₂ = d₁.snd :=
            h3_of (hset ▸ by simp) (h1.symm ▸ d₁.adj.ne.symm) (h2.symm ▸ hw1v.symm)
          rw [h1, h2, h3,
            (halt d₁.fst d₁.snd (nextVert d₁) d₁.adj.ne hw1v.symm hw1u.symm hm1).2, ho1] at ho2
          cases ho2
        · exfalso
          have h3 : nextVert d₂ = nextVert d₁ :=
            h3_of (hset ▸ by simp) (h1.symm ▸ hw1v) (h2.symm ▸ hw1u)
          rw [h1, h2, h3,
            (halt d₁.fst d₁.snd (nextVert d₁) d₁.adj.ne hw1v.symm hw1u.symm hm1).1, ho1] at ho2
          cases ho2
        · exact False.elim (d₂.adj.ne (h1.trans h2.symm))
        · exact (show d₂ = facePerm (facePerm d₁) from
            SimpleGraph.Dart.ext _ _ (Prod.ext (h1.trans (hface_nv d₁).symm) h2)) ▸
            ⟨2, by simp [pow_two]⟩
        · exact (show d₂ = facePerm d₁ from SimpleGraph.Dart.ext _ _ (Prod.ext h1 h2)) ▸
            ⟨1, by simp⟩
        · exfalso
          have h3 : nextVert d₂ = d₁.fst :=
            h3_of (hset ▸ by simp) (h1.symm ▸ hw1u.symm) (h2.symm ▸ d₁.adj.ne)
          rw [h1, h2, h3,
            (halt (nextVert d₁) d₁.fst d₁.snd hw1u d₁.adj.ne hw1v
              (triple_swap12 d₁.fst (nextVert d₁) d₁.snd ▸
                triple_swap23 d₁.fst d₁.snd (nextVert d₁) ▸ hm1)).2,
            (ho_rot d₁.adj.ne hw1v.symm hw1u.symm hm1).2, ho1] at ho2
          cases ho2
        · exact False.elim (d₂.adj.ne (h1.trans h2.symm)))).trans ?_
    rw [AbstractSimplicialComplex.faceCount_def, PreAbstractSimplicialComplex.faceCount_def,
      ← Nat.card_eq_fintype_card]; congr 1
  let P : PlanarRotation A.oneSkeleton :=
    { rot := rot, fst_rot := fun _ ↦ rfl, sameCycle_of_fst_eq := hsame_fst
      euler_eq_two := by
        have hchi := hclosed.isSurfaceTriangulation.eulerChar_eq
        have hpm := (dartRev_isPerfectMatching A.oneSkeleton).two_mul_orbitCount
        change (orbitCount rot : ℤ) + orbitCount (dartRev A.oneSkeleton) +
          orbitCount facePerm = (Nat.card A.oneSkeleton.Dart : ℤ) + 2
        omega }
  exact (P.isWagnerPlanar hclosed.isSurfaceTriangulation.oneSkeleton_connected
    hne_dart).isKuratowskiPlanar

/-- In a closed $3$-manifold triangulation, the $1$-skeleton of the active vertex link of any vertex
$t$ is Kuratowski-planar. -/
theorem isKuratowskiPlanar_activeComplex_link {V : Type*} [DecidableEq V]
    {K : AbstractSimplicialComplex V} (hK : IsThreeManifoldTriangulation K) (t : V) :
    (PreAbstractSimplicialComplex.link
      K.toPreAbstractSimplicialComplex {t}).activeComplex.oneSkeleton.IsKuratowskiPlanar :=
  isKuratowskiPlanar_of_isSphereTriangulation (isSphereTriangulation_activeComplex_link hK t)

end SphereLinkPlanarity

end Papers.arxiv_2102_13230

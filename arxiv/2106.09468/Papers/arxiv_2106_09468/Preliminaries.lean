module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simone Costa, Tommaso Traetta,
   "Vertex-regular $1$-factorizations in infinite graphs", arXiv:2106.09468 (v1),
   https://arxiv.org/abs/2106.09468. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_09468.Defs

import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.SetTheory.Ordinal.Basic

/-!
# Preliminary Results: Sabidussi's Theorem, Base Factors, and Well-Orderings

This module proves the preliminary structural results from Sections 2 and 3 of
Costa and Traetta (`arXiv:2106.09468v1`):

1. **Sabidussi's characterization** (`sabidussi_theorem`, Theorem 2.1): a simple graph
   `Λ` is vertex-regular under `G` if and only if `Λ` is isomorphic to a Cayley graph
   `SimpleGraph.mulCayley S` for a connection set `S : Set G`, and its decomposition corollary
   (`cayley_of_vertexRegular_decomposition`, Corollary 2.2).
2. **Connection-set partitions and involutions**
   (`isLeftRegular_decomposition_of_connectionSet_partition`,
   `exists_leftRegular_oneFactorization_of_subset_involutionSet`, Proposition 2.3): any
   partition of a connection set `S` into connection sets yields a `G`-left-regular decomposition
   of `SimpleGraph.mulCayley S`, and if `S ⊆ involutionSet G` then `SimpleGraph.mulCayley S` admits
   a `G`-left-regular (hence `G`-regular) `1`-factorization.
3. **Multiplicity-one base-factor theorem** (`exists_leftRegular_oneFactorization_of_baseFactor`,
   `exists_vertexRegular_oneFactorization_of_baseFactor`, Proposition 2.4, and involution
   multiplicity note): if `Γ` is a `1`-factor of `⊤ : SimpleGraph G` whose left differences all
   have multiplicity `1`, then the translates of `Γ` form a `G`-left-regular (hence `G`-regular)
   `1`-factorization of `SimpleGraph.mulCayley (leftDiffSet Γ)`.
4. **Well-orderings and transfinite induction** (`wellFoundedLT_iff_nonempty_has_min`,
   `exists_wellOrder`, `exists_wellOrder_card_Iio_lt`, Corollary 3.4,
   `exists_wellOrder_bot_card_Iio_lt`, `transfinite_induction_min`,
   `transfinite_induction_with_min`, Theorem 3.5): equivalence of `WellFoundedLT` with
   least elements on nonempty subsets, the Well-Ordering Theorem, well-orderings whose proper
   initial segments have strictly smaller cardinality (with `1` as minimum on infinite groups), and
   transfinite induction.

## Source correspondence

Corresponds to Section 2 (Theorem 2.1, Corollary 2.2, lines 193–197, Proposition 2.3,
Proposition 2.4, line 214 remark) and the set-theoretic preliminaries of Section 3
(Definition 3.2, Theorem 3.3, Corollary 3.4, Theorem 3.5) of `main.tex` (`arXiv:2106.09468v1`).
-/

public section

namespace Papers.arxiv_2106_09468

open SimpleGraph
open scoped Cardinal

/-! ### 1. Sabidussi's Theorem and Regular Decomposition Corollary -/

section Sabidussi

/-- **Sabidussi's Theorem**: a simple graph `Λ : SimpleGraph V` is vertex-regular under `G` if and
only if `Λ` is isomorphic to a Cayley graph `mulCayley S` for some connection set `S : Set G`. -/
theorem sabidussi_theorem (G : Type*) [Group G] {V : Type*} (Λ : SimpleGraph V) :
    IsVertexRegularGraph G Λ ↔
      ∃ S : Set G, IsConnectionSet S ∧ Nonempty (Λ ≃g mulCayley S) := by
  constructor
  · intro h
    rw [isVertexRegularGraph_iff_exists_monoidHom] at h
    obtain ⟨⟨v₀⟩, φ, hsharp⟩ := h
    let ψ : G → V := fun g ↦ φ g v₀
    have hbij : Function.Bijective ψ := by
      refine ⟨fun g₁ g₂ heq ↦ ?_, fun v ↦ ?_⟩
      · obtain ⟨_, _, huniq⟩ := hsharp v₀ (φ g₂ v₀)
        exact (huniq g₁ heq).trans (huniq g₂ rfl).symm
      · obtain ⟨g, hg, -⟩ := hsharp v₀ v
        exact ⟨g, hg⟩
    let e : G ≃ V := Equiv.ofBijective ψ hbij
    let S : Set G := {g : G | Λ.Adj v₀ (φ g v₀)}
    have hS : IsConnectionSet S := by
      rw [isConnectionSet_iff]
      refine ⟨?_, ?_⟩
      · simp [S, φ.map_one]
      · intro g hg
        change Λ.Adj v₀ (φ g⁻¹ v₀)
        have hstep : Λ.Adj ((φ g⁻¹) v₀) ((φ g⁻¹) (φ g v₀)) :=
          (φ g⁻¹).map_adj_iff.mpr hg
        have hmul : (φ g⁻¹) (φ g v₀) = v₀ := by
          have hinv : φ g⁻¹ * φ g = 1 := by rw [← φ.map_mul, inv_mul_cancel, φ.map_one]
          exact congrArg (fun α : Λ ≃g Λ ↦ α v₀) hinv
        rw [hmul] at hstep
        exact hstep.symm
    refine ⟨S, hS, ⟨?_⟩⟩
    refine ⟨e.symm, fun {u v} ↦ ?_⟩
    obtain ⟨g₁, hg₁⟩ := e.surjective u
    obtain ⟨g₂, hg₂⟩ := e.surjective v
    rw [← hg₁, ← hg₂, e.symm_apply_apply, e.symm_apply_apply,
      mulCayley_adj_iff_of_isConnectionSet hS]
    dsimp only [S, e, ψ]
    rw [Set.mem_ofPred_eq]
    have hcancel : (φ g₁⁻¹) (φ g₁ v₀) = v₀ := by
      have hinv : φ g₁⁻¹ * φ g₁ = 1 := by rw [← φ.map_mul, inv_mul_cancel, φ.map_one]
      exact congrArg (fun α : Λ ≃g Λ ↦ α v₀) hinv
    have hcomp : (φ g₁⁻¹) (φ g₂ v₀) = φ (g₁⁻¹ * g₂) v₀ :=
      congrArg (fun α : Λ ≃g Λ ↦ α v₀) (φ.map_mul g₁⁻¹ g₂).symm
    have hrhs : Λ.Adj (φ g₁ v₀) (φ g₂ v₀) ↔ Λ.Adj v₀ (φ (g₁⁻¹ * g₂) v₀) :=
      ((φ g₁⁻¹).map_adj_iff.symm).trans (by rw [hcancel, hcomp])
    exact hrhs.symm
  · rintro ⟨S, -, ⟨e⟩⟩
    exact (isVertexRegularGraph_mulCayley S).congr e.symm

/-- If `Λ` admits a `G`-regular decomposition, then `Λ` is isomorphic to a Cayley graph on `G`. -/
theorem cayley_of_vertexRegular_decomposition {G : Type*} [Group G] {V ι : Type*}
    {Λ : SimpleGraph V} {F : ι → SimpleGraph V}
    (hF : IsGraphDecomposition Λ F) (hreg : IsVertexRegularFamily G F) :
    ∃ S : Set G, IsConnectionSet S ∧ Nonempty (Λ ≃g mulCayley S) :=
  (sabidussi_theorem G Λ).mp (hreg.isVertexRegularGraph hF)

end Sabidussi

/-! ### 2. Involution Connection Sets and Base-Factor Constructions -/

section BaseFactor

/-- Partitioning a connection set `S` into pairwise disjoint connection sets `P : ι → Set G`
yields a `G`-left-regular decomposition `i ↦ mulCayley (P i)` of `mulCayley S`. -/
theorem isLeftRegular_decomposition_of_connectionSet_partition
    {G : Type*} [Group G] {S : Set G} {ι : Type*} {P : ι → Set G}
    (hS : IsConnectionSet S) (hP : ∀ i, IsConnectionSet (P i))
    (hdisj : Pairwise (fun i j ↦ Disjoint (P i) (P j))) (hunion : (⋃ i, P i) = S) :
    IsGraphDecomposition (mulCayley S) (fun i ↦ mulCayley (P i)) ∧
      IsLeftRegularFamily G (fun i ↦ mulCayley (P i)) := by
  have hsub : ∀ i, P i ⊆ S := fun i ↦ hunion ▸ Set.subset_iUnion P i
  refine ⟨⟨fun i ↦ mulCayley_mono (hsub i), fun i j hij ↦ ?_, ?_⟩, ?_⟩
  · dsimp only
    rw [disjoint_iff]
    ext u v
    simp only [inf_adj, bot_adj, iff_false, not_and]
    intro h1 h2
    rw [mulCayley_adj_iff_of_isConnectionSet (hP i)] at h1
    rw [mulCayley_adj_iff_of_isConnectionSet (hP j)] at h2
    exact Set.disjoint_left.mp (hdisj hij) h1 h2
  · apply le_antisymm
    · exact iSup_le fun i ↦ mulCayley_mono (hsub i)
    · intro u v huv
      rw [mulCayley_adj_iff_of_isConnectionSet hS, ← hunion, Set.mem_iUnion] at huv
      obtain ⟨i, hi⟩ := huv
      rw [iSup_adj]
      exact ⟨i, (mulCayley_adj_iff_of_isConnectionSet (hP i)).mpr hi⟩
  · rw [isLeftRegularFamily_iff]
    intro g i
    refine ⟨i, ?_⟩
    ext u v
    simp only [map_adj]
    constructor
    · intro huv
      exact ⟨g⁻¹ * u, g⁻¹ * v, (mulCayley_adj_mul_iff_right (d := g⁻¹)).mpr huv,
        by simp, by simp⟩
    · rintro ⟨a, b, hab, rfl, rfl⟩
      exact (mulCayley_adj_mul_iff_right (d := g)).mpr hab

/-- If `S ⊆ involutionSet G`, then `mulCayley S` admits a `G`-left-regular `1`-factorization
indexed by `S`. -/
theorem exists_leftRegular_oneFactorization_of_subset_involutionSet
    {G : Type*} [Group G] {S : Set G} (hS : S ⊆ involutionSet G) :
    ∃ F : S → SimpleGraph G,
      (mulCayley S).IsKFactorization 1 F ∧ IsLeftRegularFamily G F := by
  let F : S → SimpleGraph G := fun s ↦ mulCayley ({s.1} : Set G)
  have hconn : ∀ s : S, IsConnectionSet ({s.1} : Set G) := fun s ↦
    isConnectionSet_of_subset_involutionSet (Set.singleton_subset_iff.mpr (hS s.2))
  have hAdj : ∀ s : S, ∀ u v : G, (F s).Adj u v ↔ v = u * s.1 := by
    intro s u v
    dsimp [F]
    rw [mulCayley_adj_iff_of_isConnectionSet (hconn s), Set.mem_singleton_iff]
    constructor
    · intro h
      calc
        v = u * (u⁻¹ * v) := (mul_inv_cancel_left u v).symm
        _ = u * s.1 := by rw [h]
    · intro h
      subst h
      simp
  refine ⟨F, ⟨fun s ↦ ⟨?_, fun v ↦ ?_⟩, fun s₁ s₂ hne ↦ ?_, ?_⟩, ?_⟩
  · exact mulCayley_mono (Set.singleton_subset_iff.mpr s.2)
  · have hns : (F s).neighborSet v = {v * s.1} := by
      ext w
      rw [mem_neighborSet, hAdj s v w, Set.mem_singleton_iff]
    rw [hns, Set.encard_singleton, Nat.cast_one]
  · dsimp only
    rw [disjoint_iff]
    ext u v
    simp only [inf_adj, bot_adj, iff_false, not_and]
    intro h1 h2
    rw [hAdj] at h1 h2
    exact hne (Subtype.ext (mul_left_cancel (h1.symm.trans h2)))
  · apply le_antisymm
    · exact iSup_le fun s ↦ mulCayley_mono (Set.singleton_subset_iff.mpr s.2)
    · intro u v huv
      rw [mulCayley_adj_iff_of_isConnectionSet (isConnectionSet_of_subset_involutionSet hS)] at huv
      rw [iSup_adj]
      refine ⟨⟨u⁻¹ * v, huv⟩, ?_⟩
      rw [hAdj]
      simp
  · rw [isLeftRegularFamily_iff]
    intro g s
    refine ⟨s, ?_⟩
    ext u v
    simp only [F, map_adj]
    constructor
    · intro huv
      exact ⟨g⁻¹ * u, g⁻¹ * v, (mulCayley_adj_mul_iff_right (d := g⁻¹)).mpr huv,
        by simp, by simp⟩
    · rintro ⟨a, b, hab, rfl, rfl⟩
      exact (mulCayley_adj_mul_iff_right (d := g)).mpr hab

/-- `G`-regular wrapper for `exists_leftRegular_oneFactorization_of_subset_involutionSet`. -/
theorem exists_vertexRegular_oneFactorization_of_subset_involutionSet
    {G : Type*} [Group G] {S : Set G} (hS : S ⊆ involutionSet G) :
    ∃ F : S → SimpleGraph G,
      (mulCayley S).IsKFactorization 1 F ∧ IsVertexRegularFamily G F := by
  obtain ⟨F, hF, hreg⟩ := exists_leftRegular_oneFactorization_of_subset_involutionSet hS
  exact ⟨F, hF, hreg.isVertexRegularFamily⟩

/-- If every element of `leftDiffSet Γ` has multiplicity `1`, then `leftDiffSet Γ` contains no
involutions, since each edge `{u, v}` contributes both `u⁻¹ * v` and `v⁻¹ * u` to the difference
multiset. -/
theorem disjoint_leftDiffSet_involutionSet_of_hasMultiplicityOneDiffs
    {G : Type*} [Group G] {Γ : SimpleGraph G} (hΓ : HasMultiplicityOneDiffs Γ) :
    Disjoint (leftDiffSet Γ) (involutionSet G) := by
  rw [Set.disjoint_left]
  rintro d ⟨u, v, huv, rfl⟩ hinv
  have hinv_eq : v⁻¹ * u = u⁻¹ * v := by
    calc
      v⁻¹ * u = (u⁻¹ * v)⁻¹ := by simp [mul_inv_rev]
      _ = u⁻¹ * v := inv_eq_self_of_mem_involutionSet hinv
  have heq := (hasMultiplicityOneDiffs_iff.mp hΓ u v v u huv huv.symm hinv_eq.symm).1
  exact huv.ne heq

/-- Let `Γ` be a `1`-factor of `⊤ : SimpleGraph G` such that every element of `leftDiffSet Γ` has
multiplicity `1` (`HasMultiplicityOneDiffs Γ`). Then the family of left translates
`g ↦ Γ.map (MulAction.toPerm g).toEmbedding` is a `G`-left-regular `1`-factorization of
`SimpleGraph.mulCayley (leftDiffSet Γ)`. -/
theorem exists_leftRegular_oneFactorization_of_baseFactor
    {G : Type*} [Group G] {Γ : SimpleGraph G}
    (hΓ : (⊤ : SimpleGraph G).IsKFactor Γ 1) (hmult : HasMultiplicityOneDiffs Γ) :
    let F : G → SimpleGraph G := fun g ↦ Γ.map (MulAction.toPerm g).toEmbedding
    (mulCayley (leftDiffSet Γ)).IsKFactorization 1 F ∧ IsLeftRegularFamily G F := by
  let F : G → SimpleGraph G := fun g ↦ Γ.map (MulAction.toPerm g).toEmbedding
  have hS : IsConnectionSet (leftDiffSet Γ) := isConnectionSet_leftDiffSet Γ
  have hF_le : ∀ g : G, F g ≤ mulCayley (leftDiffSet Γ) := by
    intro g x y hxy
    rw [map_adj] at hxy
    obtain ⟨u, v, huv, rfl, rfl⟩ := hxy
    rw [mulCayley_adj_iff_of_isConnectionSet hS]
    refine ⟨u, v, huv, ?_⟩
    change u⁻¹ * v = (g * u)⁻¹ * (g * v)
    group
  refine ⟨⟨fun g ↦ ?_, fun g₁ g₂ hne ↦ ?_, ?_⟩, ?_⟩
  · have hkf : (⊤ : SimpleGraph G).IsKFactor (F g) 1 :=
      hΓ.congr (Iso.completeGraph (MulAction.toPerm g))
    exact ⟨hF_le g, hkf.2⟩
  · dsimp only
    rw [disjoint_iff]
    ext x y
    simp only [inf_adj, bot_adj, iff_false, not_and]
    intro h1 h2
    rw [map_adj] at h1 h2
    obtain ⟨u₁, v₁, huv₁, hu₁, hv₁⟩ := h1
    obtain ⟨u₂, v₂, huv₂, hu₂, hv₂⟩ := h2
    have hdiff : u₁⁻¹ * v₁ = u₂⁻¹ * v₂ := by
      have hx : g₁ * u₁ = x := hu₁
      have hy : g₁ * v₁ = y := hv₁
      have hx' : g₂ * u₂ = x := hu₂
      have hy' : g₂ * v₂ = y := hv₂
      calc
        u₁⁻¹ * v₁ = (g₁ * u₁)⁻¹ * (g₁ * v₁) := by group
        _ = x⁻¹ * y := by rw [hx, hy]
        _ = (g₂ * u₂)⁻¹ * (g₂ * v₂) := by rw [hx', hy']
        _ = u₂⁻¹ * v₂ := by group
    have hu_eq := (hasMultiplicityOneDiffs_iff.mp hmult u₁ v₁ u₂ v₂ huv₁ huv₂ hdiff).1
    have hg_eq : g₁ * u₁ = g₂ * u₁ := by
      calc
        g₁ * u₁ = x := hu₁
        _ = g₂ * u₂ := hu₂.symm
        _ = g₂ * u₁ := by rw [hu_eq]
    exact hne (mul_right_cancel hg_eq)
  · apply le_antisymm
    · exact iSup_le hF_le
    · intro x y hxy
      rw [mulCayley_adj_iff_of_isConnectionSet hS] at hxy
      obtain ⟨u, v, huv, hdiff⟩ := hxy
      rw [iSup_adj]
      refine ⟨x * u⁻¹, ?_⟩
      rw [map_adj]
      refine ⟨u, v, huv, ?_, ?_⟩
      · change (x * u⁻¹) * u = x
        simp
      · change (x * u⁻¹) * v = y
        calc
          x * u⁻¹ * v = x * (u⁻¹ * v) := by group
          _ = x * (x⁻¹ * y) := by rw [hdiff]
          _ = y := mul_inv_cancel_left x y
  · rw [isLeftRegularFamily_iff]
    intro h g
    refine ⟨h * g, ?_⟩
    ext x y
    simp only [map_adj]
    constructor
    · rintro ⟨u, v, huv, rfl, rfl⟩
      exact ⟨g * u, g * v, ⟨u, v, huv, rfl, rfl⟩,
        by simp [mul_assoc], by simp [mul_assoc]⟩
    · rintro ⟨_, _, ⟨u, v, huv, rfl, rfl⟩, rfl, rfl⟩
      exact ⟨u, v, huv, by simp [mul_assoc], by simp [mul_assoc]⟩

/-- `G`-regular form of `exists_leftRegular_oneFactorization_of_baseFactor`: if `Γ` is a `1`-factor
of `⊤ : SimpleGraph G` whose differences all have multiplicity `1`, then the translates of `Γ`
form a `G`-regular `1`-factorization of `SimpleGraph.mulCayley (leftDiffSet Γ)`. -/
theorem exists_vertexRegular_oneFactorization_of_baseFactor
    {G : Type*} [Group G] {Γ : SimpleGraph G}
    (hΓ : (⊤ : SimpleGraph G).IsKFactor Γ 1) (hmult : HasMultiplicityOneDiffs Γ) :
    let F : G → SimpleGraph G := fun g ↦ Γ.map (MulAction.toPerm g).toEmbedding
    (mulCayley (leftDiffSet Γ)).IsKFactorization 1 F ∧ IsVertexRegularFamily G F := by
  obtain ⟨hF, hreg⟩ := exists_leftRegular_oneFactorization_of_baseFactor hΓ hmult
  exact ⟨hF, hreg.isVertexRegularFamily⟩

end BaseFactor

/-! ### 3. Well-Ordering with Small Initial Segments and Transfinite Induction -/

section WellOrder

universe u

private lemma wellFounded_withBot_lt {α : Type*} [LinearOrder α] [WellFoundedLT α] :
    WellFounded (fun a b : WithBot α ↦ a < b) := by
  refine ⟨fun y ↦ ?_⟩
  induction y using WithBot.recBotCoe with
  | bot => exact ⟨⊥, fun _ h ↦ absurd h not_lt_bot⟩
  | coe x =>
    have hacc : ∀ a : α, Acc (· < ·) (a : WithBot α) := fun a ↦ by
      induction a using WellFoundedLT.induction with
      | ind a ih =>
        refine Acc.intro (a : WithBot α) fun z hz ↦ ?_
        induction z using WithBot.recBotCoe with
        | bot => exact ⟨⊥, fun _ h ↦ absurd h not_lt_bot⟩
        | coe b =>
          have hlt : b < a := by simpa [WithBot.coe_lt_coe] using hz
          exact ih b hlt
    exact hacc x

private lemma withBot_card_Iio_lt {α : Type u} [LinearOrder α] (hinf : Cardinal.aleph0 ≤ #α)
    (hlt : ∀ x : α, #(Set.Iio x) < #α) (y : WithBot α) :
    #(Set.Iio y) < #(WithBot α) := by
  have hcard : #(WithBot α) = #α := by
    have hopt : #(WithBot α) = #α + 1 := Cardinal.mk_option
    rw [hopt, Cardinal.add_eq_max hinf, max_eq_left (Cardinal.one_le_aleph0.trans hinf)]
  rw [hcard]
  induction y using WithBot.recBotCoe with
  | bot =>
    have hemp : Set.Iio (⊥ : WithBot α) = ∅ := by
      ext z
      simp
    rw [hemp]
    simpa using (Cardinal.aleph0_pos.trans_le hinf)
  | coe x =>
    have hsub : Set.Iio (x : WithBot α) ⊆ insert ⊥ (WithBot.some '' Set.Iio x) := by
      intro z hz
      induction z using WithBot.recBotCoe with
      | bot => exact Set.mem_insert _ _
      | coe w => exact Set.mem_insert_of_mem _ ⟨w, WithBot.coe_lt_coe.mp hz, rfl⟩
    have hle : #(Set.Iio (x : WithBot α)) ≤ #(Set.Iio x) + 1 := by
      calc
        #(Set.Iio (x : WithBot α))
            ≤ #(insert (⊥ : WithBot α) (WithBot.some '' Set.Iio x) : Set (WithBot α)) :=
              Cardinal.mk_le_mk_of_subset hsub
        _ ≤ #(WithBot.some '' Set.Iio x) + 1 := Cardinal.mk_insert_le
        _ ≤ #(Set.Iio x) + 1 := add_le_add Cardinal.mk_image_le le_rfl
    exact hle.trans_lt (Cardinal.add_lt_of_lt hinf (hlt x) (Cardinal.one_lt_aleph0.trans_le hinf))

private lemma lift_wellOrder_bot {α β : Type u} (a₁ : α) (e : α ≃ WithBot β) (he1 : e a₁ = ⊥)
    [LinearOrder β] [WellFoundedLT β] (hinf : Cardinal.aleph0 ≤ #β)
    (hlt : ∀ b : β, #(Set.Iio b) < #β) :
    ∃ (instLO : LinearOrder α) (_ : @WellFoundedLT α instLO.toLT),
      (∀ a : α, @LE.le α instLO.toLE a₁ a) ∧
      (∀ a : α, #(@Set.Iio α instLO.toPreorder a) < #α) := by
  have hwf_wb : WellFounded (fun a b : WithBot β ↦ a < b) := wellFounded_withBot_lt
  let instLO : LinearOrder α := LinearOrder.lift' e e.injective
  have instWF : @WellFoundedLT α instLO.toLT := InvImage.wf e hwf_wb
  refine ⟨instLO, instWF, fun a ↦ ?_, fun a ↦ ?_⟩
  · change e a₁ ≤ e a
    rw [he1]
    exact bot_le
  · have hinj : Function.Injective
        (fun x : @Set.Iio α instLO.toPreorder a ↦
          (⟨e x.1, x.2⟩ : Set.Iio (e a))) := fun u v h ↦
      Subtype.ext (e.injective (congrArg Subtype.val h))
    have hle : #(@Set.Iio α instLO.toPreorder a) ≤ #(Set.Iio (e a)) :=
      Cardinal.mk_le_of_injective hinj
    have heq : #(WithBot β) = #α := (Cardinal.mk_congr e).symm
    exact hle.trans_lt (heq ▸ withBot_card_Iio_lt hinf hlt (e a))

/-- A linear order on `X` is a well-order (`WellFoundedLT X`) if and only if every nonempty subset
`S : Set X` has a least element. -/
theorem wellFoundedLT_iff_nonempty_has_min (X : Type u) [LinearOrder X] :
    WellFoundedLT X ↔ ∀ S : Set X, S.Nonempty → ∃ m ∈ S, ∀ y ∈ S, m ≤ y := by
  constructor
  · intro _ S hS
    exact ⟨wellFounded_lt.min S hS, wellFounded_lt.min_mem S hS,
      fun y hy ↦ not_lt.mp (wellFounded_lt.not_lt_min S hy)⟩
  · intro hmin
    refine ⟨fun x ↦ ?_⟩
    by_contra hnot
    obtain ⟨m, hmS, hle⟩ := hmin {z : X | ¬ Acc (· < ·) z} ⟨x, hnot⟩
    exact hmS ⟨m, fun y hy ↦ by_contra fun hyS ↦ (hle y hyS).not_gt hy⟩

/-- Every type `X` admits a well-order whose proper initial segments all have cardinality strictly
smaller than `#X`. -/
theorem exists_wellOrder_card_Iio_lt (X : Type u) :
    ∃ (instLO : LinearOrder X) (_ : @WellFoundedLT X instLO.toLT),
      ∀ x : X, #(@Set.Iio X instLO.toPreorder x) < #X := by
  obtain ⟨instLO, instWF, hord⟩ := Cardinal.exists_ord_eq_type_lt X
  exact ⟨instLO, instWF, fun x ↦ @Cardinal.mk_Iio_lt X instLO instWF x hord⟩

/-- **Well-Ordering Theorem**: every type `X` admits a linear order that is well-founded
(equivalently, in which every nonempty subset has a least element). -/
theorem exists_wellOrder (X : Type u) :
    ∃ (instLO : LinearOrder X), @WellFoundedLT X instLO.toLT := by
  obtain ⟨instLO, instWF, -⟩ := exists_wellOrder_card_Iio_lt X
  exact ⟨instLO, instWF⟩

/-- For any infinite group `G`, there exists a well-order on `G` whose minimum element is `1` and
whose proper initial segments all have cardinality strictly smaller than `#G`. -/
theorem exists_wellOrder_bot_card_Iio_lt (G : Type u) [Group G] [Infinite G] :
    ∃ (instLO : LinearOrder G) (_ : @WellFoundedLT G instLO.toLT),
      (∀ g : G, @LE.le G instLO.toLE 1 g) ∧
      (∀ g : G, #(@Set.Iio G instLO.toPreorder g) < #G) := by
  classical
  let G₀ : Type u := {x : G // x ≠ 1}
  obtain ⟨instLO₀, instWF₀, hlt₀⟩ := exists_wellOrder_card_Iio_lt G₀
  let e : G ≃ WithBot G₀ :=
    { toFun := fun g ↦ if hg : g = 1 then ⊥ else ↑(⟨g, hg⟩ : G₀)
      invFun := WithBot.recBotCoe 1 (fun x : G₀ ↦ x.1)
      left_inv := fun g ↦ by
        by_cases hg : g = 1 <;> simp [hg]
      right_inv := fun y ↦ by
        induction y using WithBot.recBotCoe with
        | bot => simp
        | coe x => simp [x.2] }
  have hcardG₀ : #G₀ = #G := by
    have hsum : #G₀ + 1 = #G := by
      have eG : G ≃ G₀ ⊕ Unit :=
        { toFun := fun g ↦ if hg : g = 1 then Sum.inr () else Sum.inl ⟨g, hg⟩
          invFun := fun s ↦ match s with
            | Sum.inl x => x.1
            | Sum.inr () => 1
          left_inv := fun g ↦ by by_cases hg : g = 1 <;> simp [hg]
          right_inv := fun s ↦ by
            rcases s with x | ⟨⟩
            · simp [x.2]
            · simp }
      simpa using (Cardinal.mk_congr eG).symm
    have hinf : Cardinal.aleph0 ≤ #G₀ := by
      by_contra hfin
      rw [not_le] at hfin
      have hGfin : #G < Cardinal.aleph0 := by
        rw [← hsum]
        exact Cardinal.add_lt_aleph0 hfin Cardinal.one_lt_aleph0
      exact (Cardinal.aleph0_le_mk G).not_gt hGfin
    rw [← hsum, Cardinal.add_eq_max hinf, max_eq_left (Cardinal.one_le_aleph0.trans hinf)]
  have hinf₀ : Cardinal.aleph0 ≤ #G₀ := hcardG₀.symm ▸ Cardinal.aleph0_le_mk G
  have he1 : e 1 = ⊥ := by simp [e]
  exact @lift_wellOrder_bot G G₀ 1 e he1 instLO₀ instWF₀ hinf₀ hlt₀

/-- Transfinite induction along a well-order with minimum element `x₀`, separating the base case
`P x₀` from the inductive step on `x > x₀`. -/
theorem transfinite_induction_with_min {X : Type*} [LinearOrder X] [WellFoundedLT X]
    {x₀ : X} (hx₀ : ∀ x : X, x₀ ≤ x) {P : X → Prop}
    (hbase : P x₀) (hstep : ∀ x : X, x₀ < x → (∀ y : X, y < x → P y) → P x) :
    ∀ x : X, P x := by
  intro x
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    rcases eq_or_lt_of_le (hx₀ x) with rfl | hlt
    · exact hbase
    · exact hstep x hlt ih

/-- Transfinite induction on a well-ordered type with minimum element `x₀`, assuming `P x₀` and
initial-segment heredity `∀ y ∈ Set.Iio x, P y → P x` for every `x : X`. -/
theorem transfinite_induction_min {X : Type*} [LinearOrder X] [WellFoundedLT X]
    {x₀ : X} (hx₀ : ∀ x : X, x₀ ≤ x) {P : X → Prop}
    (hbase : P x₀) (hstep : ∀ x : X, (∀ y ∈ Set.Iio x, P y) → P x) :
    ∀ x : X, P x :=
  transfinite_induction_with_min hx₀ hbase fun x _ ih ↦ hstep x ih

end WellOrder

end Papers.arxiv_2106_09468

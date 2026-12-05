module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Jones, Aaron Potechin, Goutham
   Rajendran, Madhur Tulsiani, Jeff Xu, "Sum-of-Squares Lower Bounds for Sparse Independent
   Set", arXiv:2111.09250, https://arxiv.org/abs/2111.09250. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_09250.TruncationVertStep

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Vertex-Truncation Initial Term & Full `augTruncErrorVerts` Bound (`psdness.tex` §6.7)

Formalizes the initial vertex-truncation error (`augTVertInit`) and combines it with
`sparseAugTVertSum_bound` (`TruncationVertStep`) to bound `augTruncErrorVerts`:

- `augAllMiddleSet_eq`: at edge-cap `D_V ^ 2`, `augMiddleSet n d D_V (D_V ^ 2)` contains all
  permissible middle ribbons on `validMiddleMidSkeletons n d D_V`.
- `permissible_V_le_E_add_AB`, `augLeftSet_V_le_E_add_2d`, `augMiddleSet_V_le_E_add_2d`:
  BFS-parent injection giving `|V(U)| ≤ |E(U)| + |A(U)| + |B(U)|` for every boundary-connected
  ribbon `U`.
- `sparseAugTVertInit`, `augTVertInit_eq_sparse`, `sparseAugTVertInit_bound`: fiberwise
  conditioning, equivariant orbit-triple collapse (`≤ (d!)^2` orbits per shape triple, fiber
  multiplicity `≤ |Aut(τ)|`), Frobenius trace bound, and Markov inequality for `augTVertInit`.
- `truncation_error_verts_bound`: assembled high-probability operator-norm bound for
  `augTruncErrorVerts n d D_V C k p ω` with failure probability `< 2 * ε` on locally `7`-sparse `ω`.
-/

public section

namespace Papers.arxiv_2111_09250

open Finset SimpleGraph Matrix Real
open scoped BigOperators

/-! ### Uncapped Middle Family (`C_all = D_V ^ 2`) & Boundary-Connected Edge Count -/

/-- When `1 ≤ d`, every `T₀ ∈ validMiddleMidSkeletons n d D_V` automatically satisfies
`T₀.midEdges.card ≤ T₀.V.card + D_V ^ 2 * d`, so `augMiddleSet n d D_V (D_V ^ 2)` equals the full
uncapped union of `permMiddleOfMidSet` over `validMiddleMidSkeletons n d D_V`. -/
theorem augAllMiddleSet_eq {n d D_V : ℕ} (hd : 1 ≤ d) :
    augMiddleSet n d D_V (D_V ^ 2) =
      @Finset.biUnion _ _ (Classical.decEq _) (validMiddleMidSkeletons n d D_V)
        permMiddleOfMidSet := by
  classical
  simp only [augMiddleSet_eq]
  congr 1
  ext T₀
  simp only [Finset.mem_filter, and_iff_left_iff_imp]
  intro hT₀
  have hVle : T₀.V.card ≤ D_V :=
    (mem_properRibbonsLe.mp (Finset.mem_filter.mp hT₀).1).2.2.2
  have hsub : T₀.midEdges ⊆ edgesInside T₀.V := fun e he ↦
    mem_edgesInside.mpr fun v hv ↦
      T₀.hE e (Multiset.mem_toFinset.mp (Finset.mem_filter.mp he).1) v hv
  have h1 : T₀.midEdges.card ≤ T₀.V.card.choose 2 :=
    (Finset.card_le_card hsub).trans_eq (card_edgesInside T₀.V)
  have h2 : T₀.V.card.choose 2 ≤ T₀.V.card ^ 2 := by
    rw [Nat.choose_two_right]
    calc T₀.V.card * (T₀.V.card - 1) / 2 ≤ T₀.V.card * (T₀.V.card - 1) := Nat.div_le_self _ _
      _ ≤ T₀.V.card * T₀.V.card := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      _ = T₀.V.card ^ 2 := (sq _).symm
  have h3 : T₀.V.card ^ 2 ≤ D_V ^ 2 := Nat.pow_le_pow_left hVle 2
  have h4 : D_V ^ 2 ≤ D_V ^ 2 * d := Nat.le_mul_of_pos_right _ hd
  omega

/-- **BFS-parent edge lower bound**: for any ribbon `R` in which every vertex reaches `R.A ∪ R.B`,
`|V(R)| ≤ |R.edgeSupport| + |R.A| + |R.B|`. -/
theorem permissible_V_le_E_add_AB {n : ℕ} (R : Ribbon n)
    (hreach : ∀ v ∈ R.V, ∃ r ∈ R.A ∪ R.B, R.simpleGraph.Reachable v r) :
    R.V.card ≤ R.edgeSupport.card + R.A.card + R.B.card := by
  classical
  have hex : ∀ v ∈ R.V, ∃ k : ℕ, ∃ r ∈ R.A ∪ R.B, ∃ w : R.simpleGraph.Walk v r, w.length = k :=
    fun v hv ↦ by
      obtain ⟨r, hr, ⟨w⟩⟩ := hreach v hv
      exact ⟨w.length, r, hr, w, rfl⟩
  let dist : Fin n → ℕ := fun v ↦ if hv : v ∈ R.V then Nat.find (hex v hv) else 0
  have hstep : ∀ v ∈ R.V \ (R.A ∪ R.B),
      ∃ u ∈ R.V, R.simpleGraph.Adj v u ∧ dist u < dist v := fun v hv ↦ by
    obtain ⟨hvV, hvAB⟩ := Finset.mem_sdiff.mp hv
    obtain ⟨r, hr, w, hwlen⟩ := Nat.find_spec (hex v hvV)
    cases w with
    | nil => exact (hvAB hr).elim
    | @cons _ u _ hvu w' =>
      have huV : u ∈ R.V := R.hE _ (Ribbon.simpleGraph_adj.mp hvu).2 u (Sym2.mem_mk_right _ _)
      refine ⟨u, huV, hvu, ?_⟩
      dsimp only [dist]
      rw [dite_eq_left huV, dite_eq_left hvV]
      have hule : Nat.find (hex u huV) ≤ w'.length := Nat.find_min' (hex u huV) ⟨r, hr, w', rfl⟩
      simp only [SimpleGraph.Walk.length_cons] at hwlen
      omega
  let parent : {v // v ∈ R.V \ (R.A ∪ R.B)} → {e // e ∈ R.edgeSupport} := fun ⟨v, hv⟩ ↦
    let u := Classical.choose (hstep v hv)
    let hadj := (Classical.choose_spec (hstep v hv)).2.1
    ⟨⟨s(v, u), Sym2.mk_isDiag_iff.not.mpr hadj.ne⟩,
      Multiset.mem_toFinset.mpr (Ribbon.simpleGraph_adj.mp hadj).2⟩
  have hinj : Function.Injective parent := by
    rintro ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ hEq
    set u₁ := Classical.choose (hstep v₁ hv₁)
    set u₂ := Classical.choose (hstep v₂ hv₂)
    have hsym : s(v₁, u₁) = s(v₂, u₂) :=
      congrArg (fun x : {e // e ∈ R.edgeSupport} ↦ x.1.1) hEq
    have hlt₁ : dist u₁ < dist v₁ := (Classical.choose_spec (hstep v₁ hv₁)).2.2
    have hlt₂ : dist u₂ < dist v₂ := (Classical.choose_spec (hstep v₂ hv₂)).2.2
    rcases Sym2.eq_iff.mp hsym with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact Subtype.ext h1
    · rw [h1, h2] at hlt₁; omega
  have hcard : (R.V \ (R.A ∪ R.B)).card ≤ R.edgeSupport.card := by
    have h1 := Fintype.card_le_of_injective parent hinj
    rwa [Fintype.card_coe, Fintype.card_coe] at h1
  have hsub : R.A ∪ R.B ⊆ R.V := Finset.union_subset R.hA R.hB
  have hsdiff := Finset.card_sdiff_add_card_eq_card hsub
  have hun := Finset.card_union_le R.A R.B
  omega

/-- Every ribbon in `augLeftSet n d D_V` satisfies `U.V.card ≤ U.E.card + 2 * d`. -/
theorem augLeftSet_V_le_E_add_2d {n d D_V : ℕ} {U : AugRibbon n}
    (hU : U ∈ augLeftSet n d D_V) : U.V.card ≤ U.E.card + 2 * d := by
  classical
  obtain ⟨L₀, hL₀, rfl⟩ := Finset.mem_image.mp hU
  obtain ⟨hL₀v, _⟩ := Finset.mem_filter.mp hL₀
  obtain ⟨hL₀p, hL₀L⟩ := Finset.mem_filter.mp hL₀v
  obtain ⟨_, hAd, hBd, _⟩ := mem_properRibbonsLe.mp hL₀p
  have hreach : ∀ v ∈ L₀.V, ∃ r ∈ L₀.A ∪ L₀.B, L₀.simpleGraph.Reachable v r := fun v hv ↦ by
    by_cases hvB : v ∈ L₀.B
    · exact ⟨v, Finset.mem_union_right _ hvB, SimpleGraph.Reachable.refl v⟩
    · obtain ⟨a, ha, w, _⟩ := mem_reachableAvoiding.mp (hL₀L.2.2.2 v hv hvB)
      exact ⟨a, Finset.mem_union_left _ ha, ⟨w.reverse⟩⟩
  have h1 := permissible_V_le_E_add_AB L₀ hreach
  have h2 : L₀.edgeSupport.card ≤ L₀.E.card := Multiset.toFinset_card_le L₀.E
  change L₀.V.card ≤ L₀.E.card + 2 * d
  omega

/-- Every ribbon in `augMiddleSet n d D_V C` satisfies `U.V.card ≤ U.E.card + 2 * d`. -/
theorem augMiddleSet_V_le_E_add_2d {n d D_V C : ℕ} {U : AugRibbon n}
    (hU : U ∈ augMiddleSet n d D_V C) : U.V.card ≤ U.E.card + 2 * d := by
  classical
  obtain ⟨T₀, hT₀, hUperm⟩ := Finset.mem_biUnion.mp hU
  obtain ⟨hT₀v, _⟩ := Finset.mem_filter.mp hT₀
  obtain ⟨hT₀p, _, hT₀sk⟩ := Finset.mem_filter.mp hT₀v
  obtain ⟨_, hAd, hBd, _⟩ := mem_properRibbonsLe.mp hT₀p
  obtain ⟨⟨f, hf⟩, _, rfl⟩ := Finset.mem_image.mp hUperm
  set U₀ := augMiddleOfMid T₀ (fun K hK ↦ f ⟨K, hK⟩)
    (fun K hK ↦ Fintype.mem_piFinset.mp hf ⟨K, hK⟩)
  have hT₀_sub : ∀ {x y : Fin n}, T₀.simpleGraph.Adj x y → U₀.toRibbon.simpleGraph.Adj x y := by
    intro x y hadj
    obtain ⟨hne, he⟩ := Ribbon.simpleGraph_adj.mp hadj
    refine Ribbon.simpleGraph_adj.mpr ⟨hne, ?_⟩
    have hmid : (⟨s(x, y), Sym2.mk_isDiag_iff.not.mpr hne⟩ : NonDiagEdge n) ∈ T₀.midEdges := by
      rw [← hT₀sk.2]; exact Multiset.mem_toFinset.mpr he
    exact Finset.mem_val.mpr (Finset.mem_union_left _ hmid)
  have hT₀_reach : ∀ {x y : Fin n}, T₀.simpleGraph.Reachable x y →
      U₀.toRibbon.simpleGraph.Reachable x y := fun ⟨w⟩ ↦ ⟨w.map ⟨id, hT₀_sub⟩⟩
  have hT₀_sk_eq : T₀.midSkeleton = T₀ := by
    apply Ribbon.ext
    · rfl
    · simp only [Ribbon.midSkeleton_E
      ]
      rw [← hT₀sk.2, Ribbon.edgeSupport_eq, Multiset.toFinset_val]
      exact Multiset.dedup_eq_self.mpr (Ribbon.isProper_iff.mp hT₀sk.1)
    · rfl
    · rfl
  have hreach : ∀ v ∈ U₀.toRibbon.V, ∃ r ∈ U₀.toRibbon.A ∪ U₀.toRibbon.B,
      U₀.toRibbon.simpleGraph.Reachable v r := fun v hv ↦ by
    by_cases hvAB : v ∈ T₀.A ∪ T₀.B
    · exact ⟨v, hvAB, SimpleGraph.Reachable.refl v⟩
    · by_cases hconn : v ∈ T₀.connFromOuter
      · obtain ⟨_, u, huO, hru⟩ := Finset.mem_filter.mp hconn
        rw [hT₀_sk_eq] at hru
        exact ⟨u, (Finset.mem_sdiff.mp huO).1, hT₀_reach hru⟩
      · have hdv : v ∈ T₀.disconnVerts :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hv, hvAB⟩, hconn⟩
        obtain ⟨K, hK, hvK⟩ :=
          Finset.mem_biUnion.mp ((Ribbon.disconnComps_partition T₀).2.symm ▸ hdv)
        have hfk := Fintype.mem_piFinset.mp hf ⟨K, hK⟩
        obtain ⟨⟨a, haAB, hae⟩, ⟨w, hwK, hwe⟩⟩ := mem_crossEdges.mp hfk
        have hw_ne_a : w ≠ a := fun h ↦
          (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp
            ((Ribbon.disconnComps_nonempty_and_subset T₀ hK).2 hwK)).1).2
            (Finset.mem_union_left _ (Finset.mem_inter.mp (h ▸ haAB)).1)
        have hfe_eq : (f ⟨K, hK⟩).1 = s(w, a) := by
          rcases hfe : f ⟨K, hK⟩ with ⟨s, hs⟩
          rw [hfe] at hae hwe
          induction s using Sym2.ind with
          | _ x y =>
            simp only [Sym2.mem_iff] at hae hwe
            rcases hae with rfl | rfl <;> rcases hwe with rfl | rfl
            · exact (hw_ne_a rfl).elim
            · exact Sym2.eq_swap
            · rfl
            · exact (hw_ne_a rfl).elim
        have hadj_wa : U₀.toRibbon.simpleGraph.Adj w a := by
          refine Ribbon.simpleGraph_adj.mpr ⟨hw_ne_a, ?_⟩
          have hmem : f ⟨K, hK⟩ ∈ U₀.E := Finset.mem_val.mpr (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨⟨K, hK⟩, Finset.mem_attach _ _, rfl⟩))
          have hsub : (⟨s(w, a), Sym2.mk_isDiag_iff.not.mpr hw_ne_a⟩ : NonDiagEdge n) =
              f ⟨K, hK⟩ := Subtype.ext hfe_eq.symm
          exact hsub.symm ▸ hmem
        obtain ⟨x₀, _, rfl⟩ := Finset.mem_image.mp hK
        have hrxv : T₀.simpleGraph.Reachable x₀ v := by
          simpa only [hT₀_sk_eq] using (Finset.mem_filter.mp hvK).2
        have hrxw : T₀.simpleGraph.Reachable x₀ w := by
          simpa only [hT₀_sk_eq] using (Finset.mem_filter.mp hwK).2
        exact ⟨a, Finset.mem_union_left _ (Finset.mem_inter.mp haAB).1,
          (hT₀_reach (hrxv.symm.trans hrxw)).trans hadj_wa.reachable⟩
  have h1 := permissible_V_le_E_add_AB U₀.toRibbon hreach
  have h2 : U₀.toRibbon.edgeSupport.card ≤ U₀.E.card := Multiset.toFinset_card_le U₀.E
  have hUA : U₀.toRibbon.A.card ≤ d := hAd
  have hUB : U₀.toRibbon.B.card ≤ d := hBd
  change U₀.toRibbon.V.card ≤ U₀.E.card + 2 * d
  omega

/-! ### Sparse Conditioned `augTVertInit` & Fiberwise Conditioning Identity -/

/-- Valid sparse properly-composable initial vertex-truncation triples `((U_L, U_T), U_L')`. -/
@[expose] noncomputable def validTVertInitItems (n d D_V : ℕ) :
    Finset ((AugRibbon n × AugRibbon n) × AugRibbon n) := by
  classical
  let lefts := (augLeftSet n d D_V).filter (AugRibbon.IsSparse 9)
  let mids := (augMiddleSet n d D_V (D_V ^ 2)).filter (AugRibbon.IsSparse 10)
  exact ((lefts ×ˢ mids) ×ˢ lefts).filter fun x ↦
    IsProperlyComposableTriple x.1.1.toRibbon x.1.2.toRibbon x.2.toRibbon ∧
    D_V < (x.1.1.V ∪ x.1.2.V ∪ x.2.V).card

/-- Conditioned weight of an initial vertex-truncation triple `((U_L, U_T), U_L')`. -/
@[expose] noncomputable def tVertInitWeight (n d D_V : ℕ) (k p : ℝ)
    (x : (AugRibbon n × AugRibbon n) × AugRibbon n) : ℝ :=
  leftCondWeight n d D_V k p x.1.1 *
    middleCondWeight n d D_V (D_V ^ 2) k p x.1.2 *
    leftCondWeight n d D_V k p x.2

/-- Formula for `tVertInitWeight`. -/
theorem tVertInitWeight_eq (n d D_V : ℕ) (k p : ℝ)
    (x : (AugRibbon n × AugRibbon n) × AugRibbon n) :
    tVertInitWeight n d D_V k p x =
      leftCondWeight n d D_V k p x.1.1 *
        middleCondWeight n d D_V (D_V ^ 2) k p x.1.2 *
        leftCondWeight n d D_V k p x.2 := rfl

/-- Sparse conditioned initial vertex-truncation error `T_vert_init^{sparse}`. -/
@[expose] noncomputable def sparseAugTVertInit (n d D_V : ℕ) (k p : ℝ)
    (ω : NonDiagEdge n → Bool) : Matrix (SubsetsLe n d) (SubsetsLe n d) ℝ :=
  ∑ x ∈ validTVertInitItems n d D_V,
    tVertInitWeight n d D_V k p x •
      (x.1.1.subMatrix d p ω * x.1.2.subMatrix d p ω * (x.2.subMatrix d p ω)ᵀ)

/-- Helper: triple product sum identity `(∑ a, f a) * (∑ b, g b) * (∑ c, h c) = ∑ x, ...`. -/
private theorem triple_sum_mul_eq {m : Type*} [Fintype m]
    {α β γ : Type*} (s₁ : Finset α) (s₂ : Finset β) (s₃ : Finset γ)
    (f : α → Matrix m m ℝ) (g : β → Matrix m m ℝ) (h : γ → Matrix m m ℝ) :
    (∑ a ∈ s₁, f a) * (∑ b ∈ s₂, g b) * (∑ c ∈ s₃, h c) =
      ∑ x ∈ (s₁ ×ˢ s₂) ×ˢ s₃, f x.1.1 * g x.1.2 * h x.2 := by
  rw [Finset.sum_product, Finset.sum_product, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum]
  trans ∑ c ∈ s₃, ∑ b ∈ s₂, f a * g b * h c
  · refine Finset.sum_congr rfl fun c _ ↦ by rw [Finset.mul_sum, Finset.sum_mul]
  · rw [Finset.sum_comm]

/-- Helper: `IsProperlyComposableTriple` and `|V₁ ∪ V₂ ∪ V₃|` depend only on `vab` triples. -/
private lemma propComp_card_iff_vab {n : ℕ} {L₁ T₁ L'₁ L₂ T₂ L'₂ : Ribbon n}
    (h1 : L₁.vab = L₂.vab) (h2 : T₁.vab = T₂.vab) (h3 : L'₁.vab = L'₂.vab) :
    (IsProperlyComposableTriple L₁ T₁ L'₁ ↔ IsProperlyComposableTriple L₂ T₂ L'₂) ∧
    (L₁.V ∪ T₁.V ∪ L'₁.V).card = (L₂.V ∪ T₂.V ∪ L'₂.V).card := by
  have hLV : L₁.V = L₂.V := congrArg Prod.fst h1
  have hLB : L₁.B = L₂.B := congrArg (fun z ↦ z.2.2) h1
  have hTV : T₁.V = T₂.V := congrArg Prod.fst h2
  have hTA : T₁.A = T₂.A := congrArg (fun z ↦ z.2.1) h2
  have hTB : T₁.B = T₂.B := congrArg (fun z ↦ z.2.2) h2
  have hL'V : L'₁.V = L'₂.V := congrArg Prod.fst h3
  have hL'B : L'₁.B = L'₂.B := congrArg (fun z ↦ z.2.2) h3
  exact ⟨by simp only [isProperlyComposableTriple_eq, leftIntersectVerts_eq, rightIntersectVerts_eq,
    hLV, hLB, hTV, hTA, hTB, hL'V, hL'B], by rw [hLV, hTV, hL'V]⟩

/-- Fiberwise conditioning of `augLeftSet` at a fixed vertex-boundary triple `v₀`. -/
theorem left_vab_cond_eq {n d D_V : ℕ} {k p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {ω : NonDiagEdge n → Bool} (hsparse : IsLocallySparse D_V 7 ω) (v₀ : VAB n) :
    ∑ U ∈ (augLeftSet n d D_V).filter (fun U ↦ U.vab = v₀),
        stdWeight k p U • U.subMatrix d p ω =
      ∑ U ∈ @Finset.filter _ (AugRibbon.IsSparse 9) (Classical.decPred _)
          ((augLeftSet n d D_V).filter (fun U ↦ U.vab = v₀)),
        leftCondWeight n d D_V k p U • U.subMatrix d p ω := by
  classical
  have hc := condition_family_eq (d := d) (s_base := 7) (s_res := 2) (Keep := KeepLeft)
    hp0 hp1 hsparse (stdWeight k p) (𝒮 := (augLeftSet n d D_V).filter fun U ↦ U.vab = v₀)
    fun R hR ↦ by
      obtain ⟨hRm, hRv⟩ := Finset.mem_filter.mp hR
      obtain ⟨hp, hV, hne, hres⟩ := augLeftSet_valid hRm
      exact ⟨hp, hV, hne, fun F hF ↦ ⟨(hres F hF).1, fun E' hE' hFE' ↦
        Finset.mem_filter.mpr ⟨(hres F hF).2 E' hE' hFE', hRv⟩⟩⟩
  rw [hc]
  refine Finset.sum_congr (by ext; simp) fun U hU ↦ ?_
  congr 1
  exact condWeight_filter_vab 7 2 KeepLeft p (augLeftSet n d D_V) (stdWeight k p)
    (fun R hR ↦ (augLeftSet_valid hR).1) v₀ (Finset.mem_filter.mp (Finset.mem_filter.mp hU).1).2

/-- Fiberwise conditioning of `augMiddleSet n d D_V C` at a fixed vertex-boundary triple `vT`. -/
theorem middle_vab_cond_eq {n d D_V C : ℕ} {k p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {ω : NonDiagEdge n → Bool} (hsparse : IsLocallySparse D_V 7 ω) (vT : VAB n) :
    ∑ U ∈ (augMiddleSet n d D_V C).filter (fun U ↦ U.vab = vT),
        stdWeight k p U • U.subMatrix d p ω =
      ∑ U ∈ @Finset.filter _ (AugRibbon.IsSparse 10) (Classical.decPred _)
          ((augMiddleSet n d D_V C).filter (fun U ↦ U.vab = vT)),
        middleCondWeight n d D_V C k p U • U.subMatrix d p ω := by
  classical
  have hch0 := sum_chain_vab_eq_sparse (n := n) (d := d) (D_V := D_V) (C := C) (k := k)
    hp0 hp1 hsparse 0 ([], vT)
  set ST := (augMiddleSet n d D_V C).filter (fun U ↦ U.vab = vT)
  set base := (validMiddleMidSkeletons n d D_V).filter fun T₀ ↦
    T₀.midEdges.card ≤ T₀.V.card + C * d
  set baseV := base.filter fun T₀ ↦ T₀.vab = vT
  have hdisjT : ∀ T₁ ∈ baseV, ∀ T₂ ∈ baseV, T₁ ≠ T₂ →
      Disjoint (permMiddleOfMidSet T₁) (permMiddleOfMidSet T₂) := fun T₁ h₁ T₂ h₂ hne ↦ by
    rw [Finset.disjoint_left]; intro R ha hb
    have hsk1 := (mem_permMiddleOfMidSet_props
      (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h₁).1).1).2.2 ha).2.1
    have hsk2 := (mem_permMiddleOfMidSet_props
      (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h₂).1).1).2.2 hb).2.1
    exact hne (hsk1.symm.trans hsk2)
  have hST_eq : ST = baseV.biUnion permMiddleOfMidSet := by
    ext R; simp only [ST, augMiddleSet_eq, baseV, base, Finset.mem_filter, Finset.mem_biUnion]
    constructor
    · rintro ⟨⟨T₀, hT₀, hR⟩, hRv⟩
      have hsk := (mem_permMiddleOfMidSet_props (Finset.mem_filter.mp hT₀.1).2.2 hR).2.1
      have hTv : T₀.vab = vT := by rw [← hRv, ← hsk]; rfl
      exact ⟨T₀, ⟨hT₀, hTv⟩, hR⟩
    · rintro ⟨T₀, ⟨hT₀, hTv⟩, hR⟩
      have hsk := (mem_permMiddleOfMidSet_props (Finset.mem_filter.mp hT₀.1).2.2 hR).2.1
      have hRv : R.vab = vT := by rw [← hTv, ← hsk]; rfl
      exact ⟨⟨T₀, hT₀, hR⟩, hRv⟩
  have hL0 : ∑ U ∈ ST, stdWeight k p U • U.subMatrix d p ω =
      ∑ c₀ ∈ (validMidIntChainsSk n d D_V C 0).filter
          (fun c₀ ↦ chainVAB c₀.1 c₀.2 = ([], vT)),
        augChainMat n d k p ω c₀.1 c₀.2 := by
    rw [hST_eq, Finset.sum_biUnion (fun T₁ h₁ T₂ h₂ hne ↦ hdisjT T₁ h₁ T₂ h₂ hne)]
    symm; refine Finset.sum_bij (fun c₀ _ ↦ c₀.2) ?_ ?_ ?_ ?_
    · intro ⟨ps, T₀⟩ hc
      obtain ⟨hcm, hcv⟩ := Finset.mem_filter.mp hc
      obtain ⟨rfl, hT₀, hcap⟩ := mem_validMidIntChainsSk.mp hcm
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hT₀, hcap⟩, congrArg Prod.snd hcv⟩
    · intro ⟨ps₁, T₁⟩ h1 ⟨ps₂, T₂⟩ h2 hT
      obtain ⟨rfl, _, _⟩ := mem_validMidIntChainsSk.mp (Finset.mem_filter.mp h1).1
      obtain ⟨rfl, _, _⟩ := mem_validMidIntChainsSk.mp (Finset.mem_filter.mp h2).1
      exact Prod.ext rfl hT
    · intro T₀ hT₀
      obtain ⟨hT₀b, hTv⟩ := Finset.mem_filter.mp hT₀
      obtain ⟨hT₀v, hcap⟩ := Finset.mem_filter.mp hT₀b
      exact ⟨([], T₀), Finset.mem_filter.mpr
        ⟨mem_validMidIntChainsSk.mpr ⟨rfl, hT₀v, hcap⟩, Prod.ext rfl hTv⟩, rfl⟩
    · intro ⟨ps, T₀⟩ hc
      obtain ⟨rfl, _, _⟩ := mem_validMidIntChainsSk.mp (Finset.mem_filter.mp hc).1
      simp only [augChainMat_nil, stdWeight_eq]
  have hR0 : ∑ U ∈ ST.filter (AugRibbon.IsSparse 10),
        middleCondWeight n d D_V C k p U • U.subMatrix d p ω =
      ∑ c₀ ∈ (sparseValidMidIntChainsSk n d D_V C 0).filter
          (fun c₀ ↦ chainVAB c₀.1 c₀.2 = ([], vT)),
        sparseAugChainMat n d D_V C k p ω c₀.1 c₀.2 := by
    have hsp_eq : ST.filter (AugRibbon.IsSparse 10) =
        baseV.biUnion fun T₀ ↦ (permMiddleOfMidSet T₀).filter (AugRibbon.IsSparse 10) := by
      rw [hST_eq]; ext R; simp only [Finset.mem_filter, Finset.mem_biUnion]
      exact ⟨fun ⟨⟨a, ha, hR⟩, hsp⟩ ↦ ⟨a, ha, hR, hsp⟩,
        fun ⟨a, ha, hR, hsp⟩ ↦ ⟨⟨a, ha, hR⟩, hsp⟩⟩
    rw [hsp_eq, Finset.sum_biUnion (fun T₁ h₁ T₂ h₂ hne ↦
      (hdisjT T₁ h₁ T₂ h₂ hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
    symm; refine Finset.sum_bij (fun c₀ _ ↦ c₀.2) ?_ ?_ ?_ ?_
    · intro ⟨ps, T₀⟩ hc
      obtain ⟨hcs, hcv⟩ := Finset.mem_filter.mp hc
      obtain ⟨rfl, hT₀, hcap⟩ := mem_validMidIntChainsSk.mp (Finset.mem_filter.mp hcs).1
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hT₀, hcap⟩, congrArg Prod.snd hcv⟩
    · intro ⟨ps₁, T₁⟩ h1 ⟨ps₂, T₂⟩ h2 hT
      obtain ⟨rfl, _, _⟩ := mem_validMidIntChainsSk.mp
        (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).1
      obtain ⟨rfl, _, _⟩ := mem_validMidIntChainsSk.mp
        (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).1
      exact Prod.ext rfl hT
    · intro T₀ hT₀
      obtain ⟨hT₀b, hTv⟩ := Finset.mem_filter.mp hT₀
      obtain ⟨hT₀v, hcap⟩ := Finset.mem_filter.mp hT₀b
      exact ⟨([], T₀), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨mem_validMidIntChainsSk.mpr ⟨rfl, hT₀v, hcap⟩, fun _ h ↦ (List.not_mem_nil h).elim⟩,
        Prod.ext rfl hTv⟩, rfl⟩
    · intro ⟨ps, T₀⟩ hc
      obtain ⟨rfl, _, _⟩ := mem_validMidIntChainsSk.mp
        (Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).1
      simp only [sparseAugChainMat_nil]
  rw [hL0, hR0]
  exact (Finset.sum_congr (by ext c₀; simp) fun _ _ ↦ rfl).trans
    (hch0.trans (Finset.sum_congr (by ext c₀; simp) fun _ _ ↦ rfl))

/-- Raw triple expansion of `augTVertInit` over `augLeftSet × augMiddleSet × augLeftSet`. -/
private lemma augTVertInit_eq_raw {n d D_V : ℕ} {k p : ℝ} (hd : 1 ≤ d)
    (ω : NonDiagEdge n → Bool) :
    augTVertInit n d D_V k p ω =
      ∑ x ∈ @Finset.filter _
          (fun x : (AugRibbon n × AugRibbon n) × AugRibbon n ↦
            IsProperlyComposableTriple x.1.1.toRibbon x.1.2.toRibbon x.2.toRibbon ∧
            D_V < (x.1.1.V ∪ x.1.2.V ∪ x.2.V).card)
          (Classical.decPred _)
          ((augLeftSet n d D_V ×ˢ augMiddleSet n d D_V (D_V ^ 2)) ×ˢ augLeftSet n d D_V),
        (stdWeight k p x.1.1 * stdWeight k p x.1.2 * stdWeight k p x.2) •
          (x.1.1.subMatrix d p ω * x.1.2.subMatrix d p ω * (x.2.subMatrix d p ω)ᵀ) := by
  classical
  let rawSet : Finset ((AugRibbon n × AugRibbon n) × AugRibbon n) :=
    ((augLeftSet n d D_V ×ˢ augMiddleSet n d D_V (D_V ^ 2)) ×ˢ augLeftSet n d D_V).filter fun x ↦
      IsProperlyComposableTriple x.1.1.toRibbon x.1.2.toRibbon x.2.toRibbon ∧
      D_V < (x.1.1.V ∪ x.1.2.V ∪ x.2.V).card
  refine Eq.trans ?_ (Finset.sum_congr (s₁ := rawSet) (by ext x; simp [rawSet]) fun _ _ ↦ rfl)
  simp only [augTVertInit_eq]
  let lefts := validLeftMidSkeletons n d D_V
  let mids := validMiddleMidSkeletons n d D_V
  let bad := ((lefts ×ˢ mids) ×ˢ lefts).filter fun x₀ ↦
    IsProperlyComposableTriple x₀.1.1 x₀.1.2 x₀.2 ∧ D_V < (x₀.1.1.V ∪ x₀.1.2.V ∪ x₀.2.V).card
  have hdisj : ∀ x₁ ∈ bad, ∀ x₂ ∈ bad, x₁ ≠ x₂ →
      Disjoint ((({augLeftOfMid x₁.1.1} ×ˢ permMiddleOfMidSet x₁.1.2) ×ˢ
          {augLeftOfMid x₁.2}) : Finset ((AugRibbon n × AugRibbon n) × AugRibbon n))
        (({augLeftOfMid x₂.1.1} ×ˢ permMiddleOfMidSet x₂.1.2) ×ˢ {augLeftOfMid x₂.2}) := by
    intro ⟨⟨L₁, T₁⟩, L'₁⟩ h1 ⟨⟨L₂, T₂⟩, L'₂⟩ h2 hne
    rw [Finset.disjoint_left]
    rintro ⟨⟨U₁, U₂⟩, U₃⟩ ha hb
    simp only [Finset.mem_product, Finset.mem_singleton] at ha hb
    have hLeq : L₁ = L₂ := congrArg AugRibbon.toRibbon (ha.1.1.symm.trans hb.1.1)
    have hL'eq : L'₁ = L'₂ := congrArg AugRibbon.toRibbon (ha.2.symm.trans hb.2)
    have hT1sk := (Finset.mem_filter.mp
      (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp h1).1).1).2).2.2
    have hT2sk := (Finset.mem_filter.mp
      (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp h2).1).1).2).2.2
    have hTeq : T₁ = T₂ :=
      (mem_permMiddleOfMidSet_props hT1sk ha.1.2).2.1.symm.trans
        (mem_permMiddleOfMidSet_props hT2sk hb.1.2).2.1
    exact hne (by subst hLeq hTeq hL'eq; rfl)
  have hbiU : rawSet = bad.biUnion fun x₀ ↦
      ({augLeftOfMid x₀.1.1} ×ˢ permMiddleOfMidSet x₀.1.2) ×ˢ {augLeftOfMid x₀.2} := by
    ext ⟨⟨U_L, U_T⟩, U_L'⟩
    simp only [rawSet, bad, augLeftSet_eq, augAllMiddleSet_eq hd, Finset.mem_filter,
      Finset.mem_product, Finset.mem_biUnion, Finset.mem_image, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨⟨⟨L₀, hL₀, rfl⟩, ⟨T₀, hT₀, hUT⟩⟩, ⟨L'₀, hL'₀, rfl⟩⟩, hpc, hgt⟩
      have hsk := (mem_permMiddleOfMidSet_props (Finset.mem_filter.mp hT₀).2.2 hUT).2.1
      have hTv : U_T.toRibbon.vab = T₀.vab := by rw [← hsk]; rfl
      have ⟨hiff, hcard⟩ := propComp_card_iff_vab (L₁ := (augLeftOfMid L₀).toRibbon) (L₂ := L₀)
        (T₁ := U_T.toRibbon) (T₂ := T₀) (L'₁ := (augLeftOfMid L'₀).toRibbon) (L'₂ := L'₀)
        rfl hTv rfl
      exact ⟨((L₀, T₀), L'₀), ⟨⟨⟨hL₀, hT₀⟩, hL'₀⟩, hiff.mp hpc, hcard ▸ hgt⟩, ⟨rfl, hUT⟩, rfl⟩
    · rintro ⟨⟨⟨L₀, T₀⟩, L'₀⟩, ⟨⟨⟨hL₀, hT₀⟩, hL'₀⟩, hpc, hgt⟩, ⟨rfl, hUT⟩, rfl⟩
      have hsk := (mem_permMiddleOfMidSet_props (Finset.mem_filter.mp hT₀).2.2 hUT).2.1
      dsimp only at hsk
      have hTv : U_T.toRibbon.vab = T₀.vab := by rw [← hsk]; rfl
      have ⟨hiff, hcard⟩ := propComp_card_iff_vab (L₁ := (augLeftOfMid L₀).toRibbon) (L₂ := L₀)
        (T₁ := U_T.toRibbon) (T₂ := T₀) (L'₁ := (augLeftOfMid L'₀).toRibbon) (L'₂ := L'₀)
        rfl hTv rfl
      exact ⟨⟨⟨⟨L₀, hL₀, rfl⟩, ⟨T₀, hT₀, hUT⟩⟩, ⟨L'₀, hL'₀, rfl⟩⟩, hiff.mpr hpc, hcard.symm ▸ hgt⟩
  rw [hbiU, Finset.sum_biUnion (fun x₁ h₁ x₂ h₂ hne ↦ hdisj x₁ h₁ x₂ h₂ hne)]
  refine Finset.sum_congr (by ext; simp [bad, lefts, mids]) fun ⟨⟨L₀, T₀⟩, L'₀⟩ _ ↦ ?_
  simp only [augChainMat_nil]
  have hmul := triple_sum_mul_eq {augLeftOfMid L₀} (permMiddleOfMidSet T₀) {augLeftOfMid L'₀}
    (fun U ↦ stdWeight k p U • U.subMatrix d p ω)
    (fun U ↦ stdWeight k p U • U.subMatrix d p ω)
    (fun U ↦ (stdWeight k p U • U.subMatrix d p ω)ᵀ)
  simp only [Finset.sum_singleton] at hmul
  have hstdL : AugRibbon.mFactor p L₀ * ribbonCoeff k p L₀ = stdWeight k p (augLeftOfMid L₀) :=
    rfl
  have hstdL' : AugRibbon.mFactor p L'₀ * ribbonCoeff k p L'₀ =
      stdWeight k p (augLeftOfMid L'₀) := rfl
  have hstdR : ∀ R : AugRibbon n,
      AugRibbon.mFactor p R.toRibbon * ribbonCoeff k p R.toRibbon = stdWeight k p R := fun _ ↦ rfl
  simp_rw [hstdL, hstdL', hstdR]
  rw [hmul]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  congr 1; ring

/-- **Fiberwise conditioning of `augTVertInit`**: on any locally `7`-sparse graph `ω` with `1 ≤ d`,
`augTVertInit n d D_V k p ω = sparseAugTVertInit n d D_V k p ω`. -/
theorem augTVertInit_eq_sparse {n d D_V : ℕ} {k p : ℝ} (hd : 1 ≤ d)
    (hp0 : 0 < p) (hp1 : p < 1) {ω : NonDiagEdge n → Bool} (hsparse : IsLocallySparse D_V 7 ω) :
    augTVertInit n d D_V k p ω = sparseAugTVertInit n d D_V k p ω := by
  classical
  let rawSet : Finset ((AugRibbon n × AugRibbon n) × AugRibbon n) :=
    ((augLeftSet n d D_V ×ˢ augMiddleSet n d D_V (D_V ^ 2)) ×ˢ augLeftSet n d D_V).filter fun x ↦
      IsProperlyComposableTriple x.1.1.toRibbon x.1.2.toRibbon x.2.toRibbon ∧
      D_V < (x.1.1.V ∪ x.1.2.V ∪ x.2.V).card
  rw [augTVertInit_eq_raw hd ω]
  unfold sparseAugTVertInit
  let vabOf : (AugRibbon n × AugRibbon n) × AugRibbon n → (VAB n × VAB n) × VAB n :=
    fun x ↦ ((x.1.1.vab, x.1.2.vab), x.2.vab)
  let vSet := rawSet.image vabOf
  have hsub_sp : validTVertInitItems n d D_V ⊆ rawSet := fun x hx ↦ by
    obtain ⟨hprod, hpc, hgt⟩ := Finset.mem_filter.mp hx
    obtain ⟨hLT, hL'⟩ := Finset.mem_product.mp hprod
    obtain ⟨hL, hT⟩ := Finset.mem_product.mp hLT
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr
      ⟨(Finset.mem_filter.mp hL).1, (Finset.mem_filter.mp hT).1⟩,
      (Finset.mem_filter.mp hL').1⟩, hpc, hgt⟩
  refine (Finset.sum_congr (s₂ := rawSet) (by ext x; simp [rawSet]) fun _ _ ↦ rfl).trans ?_
  rw [← Finset.sum_fiberwise_of_maps_to (s := rawSet) (t := vSet) (g := vabOf)
      (fun x hx ↦ Finset.mem_image_of_mem _ hx),
    ← Finset.sum_fiberwise_of_maps_to (s := validTVertInitItems n d D_V) (t := vSet) (g := vabOf)
      (fun x hx ↦ Finset.mem_image_of_mem _ (hsub_sp hx))]
  refine Finset.sum_congr rfl fun ⟨⟨vL, vT⟩, vL'⟩ hv ↦ ?_
  obtain ⟨x₀, hx₀, hv₀⟩ := Finset.mem_image.mp hv
  obtain ⟨_, hpc₀, hgt₀⟩ := Finset.mem_filter.mp hx₀
  let SL := (augLeftSet n d D_V).filter fun U ↦ U.vab = vL
  let ST := (augMiddleSet n d D_V (D_V ^ 2)).filter fun U ↦ U.vab = vT
  let SL' := (augLeftSet n d D_V).filter fun U ↦ U.vab = vL'
  have hfib_raw : ∀ x, x ∈ rawSet ∧ vabOf x = ((vL, vT), vL') ↔ x ∈ (SL ×ˢ ST) ×ˢ SL' := fun x ↦ by
    simp only [rawSet, SL, ST, SL', vabOf, Finset.mem_filter, Finset.mem_product, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨⟨h1, h2⟩, h3⟩, _⟩, ⟨h4, h5⟩, h6⟩
      exact ⟨⟨⟨h1, h4⟩, ⟨h2, h5⟩⟩, ⟨h3, h6⟩⟩
    · rintro ⟨⟨⟨h1, h4⟩, ⟨h2, h5⟩⟩, ⟨h3, h6⟩⟩
      have ⟨hiff, hcard⟩ := propComp_card_iff_vab
        (L₁ := x.1.1.toRibbon) (L₂ := x₀.1.1.toRibbon)
        (T₁ := x.1.2.toRibbon) (T₂ := x₀.1.2.toRibbon)
        (L'₁ := x.2.toRibbon) (L'₂ := x₀.2.toRibbon)
        (h4.trans (congrArg (fun z ↦ z.1.1) hv₀).symm)
        (h5.trans (congrArg (fun z ↦ z.1.2) hv₀).symm)
        (h6.trans (congrArg Prod.snd hv₀).symm)
      exact ⟨⟨⟨⟨h1, h2⟩, h3⟩, hiff.mpr hpc₀, hcard.symm ▸ hgt₀⟩, ⟨h4, h5⟩, h6⟩
  have hfib_sp : ∀ x, x ∈ validTVertInitItems n d D_V ∧ vabOf x = ((vL, vT), vL') ↔
      x ∈ (SL.filter (AugRibbon.IsSparse 9) ×ˢ ST.filter (AugRibbon.IsSparse 10)) ×ˢ
        SL'.filter (AugRibbon.IsSparse 9) := fun x ↦ by
    simp only [validTVertInitItems, SL, ST, SL', vabOf, Finset.mem_filter, Finset.mem_product,
      Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨⟨⟨h1, hs1⟩, ⟨h2, hs2⟩⟩, ⟨h3, hs3⟩⟩, _⟩, ⟨h4, h5⟩, h6⟩
      exact ⟨⟨⟨⟨h1, h4⟩, hs1⟩, ⟨⟨h2, h5⟩, hs2⟩⟩, ⟨⟨h3, h6⟩, hs3⟩⟩
    · rintro ⟨⟨⟨⟨h1, h4⟩, hs1⟩, ⟨⟨h2, h5⟩, hs2⟩⟩, ⟨⟨h3, h6⟩, hs3⟩⟩
      have ⟨hiff, hcard⟩ := propComp_card_iff_vab
        (L₁ := x.1.1.toRibbon) (L₂ := x₀.1.1.toRibbon)
        (T₁ := x.1.2.toRibbon) (T₂ := x₀.1.2.toRibbon)
        (L'₁ := x.2.toRibbon) (L'₂ := x₀.2.toRibbon)
        (h4.trans (congrArg (fun z ↦ z.1.1) hv₀).symm)
        (h5.trans (congrArg (fun z ↦ z.1.2) hv₀).symm)
        (h6.trans (congrArg Prod.snd hv₀).symm)
      exact ⟨⟨⟨⟨⟨h1, hs1⟩, ⟨h2, hs2⟩⟩, ⟨h3, hs3⟩⟩, hiff.mpr hpc₀, hcard.symm ▸ hgt₀⟩, ⟨h4, h5⟩, h6⟩
  have hL'_T : (∑ U ∈ SL', (stdWeight k p U • U.subMatrix d p ω)ᵀ) =
      ∑ U ∈ SL'.filter (AugRibbon.IsSparse 9),
        (leftCondWeight n d D_V k p U • U.subMatrix d p ω)ᵀ := by
    rw [← Matrix.transpose_sum, ← Matrix.transpose_sum,
      left_vab_cond_eq (d := d) (D_V := D_V) (k := k) hp0 hp1 hsparse vL']
  trans ∑ x ∈ (SL ×ˢ ST) ×ˢ SL', (stdWeight k p x.1.1 * stdWeight k p x.1.2 * stdWeight k p x.2) •
      (x.1.1.subMatrix d p ω * x.1.2.subMatrix d p ω * (x.2.subMatrix d p ω)ᵀ)
  · exact Finset.sum_congr (by ext x; simp only [Finset.mem_filter]; exact hfib_raw x) fun _ _ ↦ rfl
  trans ∑ x ∈ (SL.filter (AugRibbon.IsSparse 9) ×ˢ ST.filter (AugRibbon.IsSparse 10)) ×ˢ
        SL'.filter (AugRibbon.IsSparse 9),
      tVertInitWeight n d D_V k p x •
        (x.1.1.subMatrix d p ω * x.1.2.subMatrix d p ω * (x.2.subMatrix d p ω)ᵀ)
  · calc ∑ x ∈ (SL ×ˢ ST) ×ˢ SL', (stdWeight k p x.1.1 * stdWeight k p x.1.2 * stdWeight k p x.2) •
            (x.1.1.subMatrix d p ω * x.1.2.subMatrix d p ω * (x.2.subMatrix d p ω)ᵀ)
        = ∑ x ∈ (SL ×ˢ ST) ×ˢ SL', (stdWeight k p x.1.1 • x.1.1.subMatrix d p ω) *
            (stdWeight k p x.1.2 • x.1.2.subMatrix d p ω) *
            (stdWeight k p x.2 • x.2.subMatrix d p ω)ᵀ := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
          congr 1; ring
      _ = (∑ U ∈ SL, stdWeight k p U • U.subMatrix d p ω) *
            (∑ U ∈ ST, stdWeight k p U • U.subMatrix d p ω) *
            (∑ U ∈ SL', (stdWeight k p U • U.subMatrix d p ω)ᵀ) :=
          (triple_sum_mul_eq SL ST SL'
            (fun U ↦ stdWeight k p U • U.subMatrix d p ω)
            (fun U ↦ stdWeight k p U • U.subMatrix d p ω)
            (fun U ↦ (stdWeight k p U • U.subMatrix d p ω)ᵀ)).symm
      _ = (∑ U ∈ SL.filter (AugRibbon.IsSparse 9),
              leftCondWeight n d D_V k p U • U.subMatrix d p ω) *
            (∑ U ∈ ST.filter (AugRibbon.IsSparse 10),
              middleCondWeight n d D_V (D_V ^ 2) k p U • U.subMatrix d p ω) *
            (∑ U ∈ SL'.filter (AugRibbon.IsSparse 9),
              (leftCondWeight n d D_V k p U • U.subMatrix d p ω)ᵀ) := by
          rw [left_vab_cond_eq (d := d) (D_V := D_V) (k := k) hp0 hp1 hsparse vL,
            middle_vab_cond_eq (d := d) (D_V := D_V) (C := D_V ^ 2) (k := k) hp0 hp1 hsparse vT,
            hL'_T]
      _ = ∑ x ∈ (SL.filter (AugRibbon.IsSparse 9) ×ˢ ST.filter (AugRibbon.IsSparse 10)) ×ˢ
              SL'.filter (AugRibbon.IsSparse 9),
            (leftCondWeight n d D_V k p x.1.1 • x.1.1.subMatrix d p ω) *
              (middleCondWeight n d D_V (D_V ^ 2) k p x.1.2 • x.1.2.subMatrix d p ω) *
              (leftCondWeight n d D_V k p x.2 • x.2.subMatrix d p ω)ᵀ :=
          triple_sum_mul_eq
            (SL.filter (AugRibbon.IsSparse 9)) (ST.filter (AugRibbon.IsSparse 10))
            (SL'.filter (AugRibbon.IsSparse 9))
            (fun U ↦ leftCondWeight n d D_V k p U • U.subMatrix d p ω)
            (fun U ↦ middleCondWeight n d D_V (D_V ^ 2) k p U • U.subMatrix d p ω)
            (fun U ↦ (leftCondWeight n d D_V k p U • U.subMatrix d p ω)ᵀ)
      _ = _ := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          simp only [tVertInitWeight, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
            smul_smul]
          congr 1; ring
  · exact Finset.sum_congr
      (by ext x; simp only [Finset.mem_filter]; exact (hfib_sp x).symm) fun _ _ ↦ rfl

/-! ### Composed Ribbon Properties & Equivariant Orbit-Triple Collapse -/

/-- Composed augmented ribbon `(U_L ∘ U_T) ∘ U_L'ᵀ` of a composable triple. -/
@[expose] def tVertInitComp {n : ℕ} (x : (AugRibbon n × AugRibbon n) × AugRibbon n) :
    AugRibbon n where
  V := x.1.1.V ∪ x.1.2.V ∪ x.2.V
  A := x.1.1.A
  B := x.2.A
  E := x.1.1.E + x.1.2.E + x.2.E
  F_miss := x.1.1.F_miss ∪ x.1.2.F_miss ∪ x.2.F_miss
  Q_quasi := x.1.1.Q_quasi + x.1.2.Q_quasi + x.2.Q_quasi
  hA := x.1.1.hA.trans (Finset.subset_union_left.trans Finset.subset_union_left)
  hB := x.2.hA.trans Finset.subset_union_right
  hE := fun e he v hv ↦ by
    rcases Multiset.mem_add.mp he with h12 | h3
    · rcases Multiset.mem_add.mp h12 with h1 | h2
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (x.1.1.hE e h1 v hv))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (x.1.2.hE e h2 v hv))
    · exact Finset.mem_union_right _ (x.2.hE e h3 v hv)
  hF := fun e he v hv ↦ by
    rcases Finset.mem_union.mp he with h12 | h3
    · rcases Finset.mem_union.mp h12 with h1 | h2
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (x.1.1.hF e h1 v hv))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (x.1.2.hF e h2 v hv))
    · exact Finset.mem_union_right _ (x.2.hF e h3 v hv)
  hQ := fun S hS e he v hv ↦ by
    rcases Multiset.mem_add.mp hS with h12 | h3
    · rcases Multiset.mem_add.mp h12 with h1 | h2
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (x.1.1.hQ S h1 e he v hv))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (x.1.2.hQ S h2 e he v hv))
    · exact Finset.mem_union_right _ (x.2.hQ S h3 e he v hv)

/-- Permutation action on triples `((U_L, U_T), U_L')`. -/
@[expose] def tripleMapPerm {n : ℕ} (σ : Equiv.Perm (Fin n))
    (x : (AugRibbon n × AugRibbon n) × AugRibbon n) :
    (AugRibbon n × AugRibbon n) × AugRibbon n :=
  ((x.1.1.mapPerm σ, x.1.2.mapPerm σ), x.2.mapPerm σ)

/-- Formula for `tripleMapPerm`. -/
theorem tripleMapPerm_eq {n : ℕ} (σ : Equiv.Perm (Fin n))
    (x : (AugRibbon n × AugRibbon n) × AugRibbon n) :
    tripleMapPerm σ x = ((x.1.1.mapPerm σ, x.1.2.mapPerm σ), x.2.mapPerm σ) := rfl

/-- Composition law for `tripleMapPerm`. -/
theorem tripleMapPerm_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n))
    (x : (AugRibbon n × AugRibbon n) × AugRibbon n) :
    tripleMapPerm σ (tripleMapPerm τ x) = tripleMapPerm (σ * τ) x := by
  simp [tripleMapPerm, AugRibbon.mapPerm_mul]

/-- Identity law for `tripleMapPerm`. -/
theorem tripleMapPerm_one {n : ℕ} (x : (AugRibbon n × AugRibbon n) × AugRibbon n) :
    tripleMapPerm 1 x = x := by
  simp [tripleMapPerm, AugRibbon.mapPerm_one]

/-- `tVertInitComp` commutes with `tripleMapPerm`. -/
theorem tVertInitComp_mapPerm {n : ℕ} (σ : Equiv.Perm (Fin n))
    (x : (AugRibbon n × AugRibbon n) × AugRibbon n) :
    tVertInitComp (tripleMapPerm σ x) = (tVertInitComp x).mapPerm σ := by
  apply AugRibbon.ext
  · simp [tVertInitComp, tripleMapPerm, Finset.map_union]
  · rfl
  · rfl
  · simp [tVertInitComp, tripleMapPerm]
  · simp [tVertInitComp, tripleMapPerm, Finset.map_union]
  · simp [tVertInitComp, tripleMapPerm]

/-- Matrix multiplication identity for a properly composable `(left, middle, left)` triple. -/
theorem tVertInitComp_subMatrix {n d D_V : ℕ} {p : ℝ}
    {x : (AugRibbon n × AugRibbon n) × AugRibbon n}
    (hLm : x.1.1 ∈ augLeftSet n d D_V) (hTm : x.1.2 ∈ augMiddleSet n d D_V (D_V ^ 2))
    (hpc : IsProperlyComposableTriple x.1.1.toRibbon x.1.2.toRibbon x.2.toRibbon)
    (ω : NonDiagEdge n → Bool) :
    x.1.1.subMatrix d p ω * x.1.2.subMatrix d p ω * (x.2.subMatrix d p ω)ᵀ =
      (tVertInitComp x).subMatrix d p ω := by
  classical
  obtain ⟨L₀, hL₀, hLeq⟩ := Finset.mem_image.mp hLm
  have hLBd : x.1.1.B.card ≤ d := by
    rw [← hLeq]
    exact (mem_properRibbonsLe.mp (Finset.mem_filter.mp
      (Finset.mem_filter.mp hL₀).1).1).2.2.1
  obtain ⟨T₀, hT₀, hUT⟩ := Finset.mem_biUnion.mp hTm
  have hTBd : x.1.2.B.card ≤ d := by
    have hsk := (mem_permMiddleOfMidSet_props
      (Finset.mem_filter.mp (Finset.mem_filter.mp hT₀).1).2.2 hUT).2.1
    rw [show x.1.2.B = T₀.B from congrArg Ribbon.B hsk]
    exact (mem_properRibbonsLe.mp (Finset.mem_filter.mp
      (Finset.mem_filter.mp hT₀).1).1).2.2.1
  rw [AugRibbon.subMatrix_transpose,
    AugRibbon.subMatrix_mul d p x.1.1 x.1.2 hpc.1 hLBd ω,
    AugRibbon.subMatrix_mul d p (x.1.1.comp x.1.2 hpc.1) x.2.transpose hpc.2.1 hTBd ω]
  rfl

/-- `validTVertInitItems` is invariant under `tripleMapPerm`. -/
theorem mem_validTVertInitItems_mapPerm {n d D_V : ℕ} (σ : Equiv.Perm (Fin n))
    (x : (AugRibbon n × AugRibbon n) × AugRibbon n) :
    tripleMapPerm σ x ∈ validTVertInitItems n d D_V ↔ x ∈ validTVertInitItems n d D_V := by
  classical
  have hsp : ∀ (s : ℕ) (U : AugRibbon n), (U.mapPerm σ).IsSparse s ↔ U.IsSparse s := fun s U ↦ by
    simp only [AugRibbon.isSparse_iff, AugRibbon.mapPerm_nonABEdges, AugRibbon.mapPerm_nonABVerts,
      Finset.card_map]
  have hpc : IsProperlyComposableTriple (x.1.1.mapPerm σ).toRibbon (x.1.2.mapPerm σ).toRibbon
      (x.2.mapPerm σ).toRibbon ↔
      IsProperlyComposableTriple x.1.1.toRibbon x.1.2.toRibbon x.2.toRibbon := by
    have h1 : (x.1.1.mapPerm σ).toRibbon.B = (x.1.2.mapPerm σ).toRibbon.A ↔
        x.1.1.toRibbon.B = x.1.2.toRibbon.A := by
      simp
    have h2 : (x.1.2.mapPerm σ).toRibbon.B = (x.2.mapPerm σ).toRibbon.B ↔
        x.1.2.toRibbon.B = x.2.toRibbon.B := by
      simp
    have hL : leftIntersectVerts (x.1.1.mapPerm σ).toRibbon (x.1.2.mapPerm σ).toRibbon
          (x.2.mapPerm σ).toRibbon =
        (leftIntersectVerts x.1.1.toRibbon x.1.2.toRibbon x.2.toRibbon).map σ.toEmbedding := by
      simp only [leftIntersectVerts_eq, AugRibbon.mapPerm_toRibbon, Ribbon.mapPerm_V,
        Ribbon.mapPerm_B,
        ← Finset.map_sdiff, ← Finset.map_union, ← Finset.map_inter]
    have hR : rightIntersectVerts (x.1.1.mapPerm σ).toRibbon (x.1.2.mapPerm σ).toRibbon
          (x.2.mapPerm σ).toRibbon =
        (rightIntersectVerts x.1.1.toRibbon x.1.2.toRibbon x.2.toRibbon).map σ.toEmbedding := by
      simp only [rightIntersectVerts_eq, AugRibbon.mapPerm_toRibbon, Ribbon.mapPerm_V,
        Ribbon.mapPerm_B,
        ← Finset.map_sdiff, ← Finset.map_union, ← Finset.map_inter]
    simp only [isProperlyComposableTriple_eq, h1, h2, hL, hR, Finset.map_eq_empty]
  have hcard : ((x.1.1.mapPerm σ).V ∪ (x.1.2.mapPerm σ).V ∪ (x.2.mapPerm σ).V).card =
      (x.1.1.V ∪ x.1.2.V ∪ x.2.V).card := by
    simp only [AugRibbon.mapPerm_V,
      ← Finset.map_union, Finset.card_map]
  simp only [validTVertInitItems, tripleMapPerm, Finset.mem_filter, Finset.mem_product,
    mem_augLeftSet_mapPerm, mem_augMiddleSet_mapPerm, hsp, hpc, hcard]

/-- `tVertInitWeight` is invariant under `tripleMapPerm`. -/
theorem tVertInitWeight_mapPerm {n d D_V : ℕ} (σ : Equiv.Perm (Fin n)) (k p : ℝ)
    (x : (AugRibbon n × AugRibbon n) × AugRibbon n) :
    tVertInitWeight n d D_V k p (tripleMapPerm σ x) = tVertInitWeight n d D_V k p x := by
  simp only [tVertInitWeight, tripleMapPerm, leftCondWeight_mapPerm, middleCondWeight_mapPerm]

/-- Helper: in a left ribbon `L`, every vertex `v ∈ L.B \ L.A` has an incident edge in `L.E`. -/
private lemma left_B_sdiff_A_has_edge {n : ℕ} {L : Ribbon n} (hL : L.IsLeft)
    {v : Fin n} (hvB : v ∈ L.B) (hvnotA : v ∉ L.A) : ∃ e ∈ L.E, v ∈ e.1 := by
  by_contra hno
  push Not at hno
  have hsep : IsVertexSep L.simpleGraph L.A L.B (L.B.erase v) := by
    intro a ha b hb w
    by_cases hbv : b = v
    · subst b
      cases hrev : w.reverse with
      | nil => exact (hvnotA ha).elim
      | @cons _ u _ hbu _ =>
        have he := (Ribbon.simpleGraph_adj.mp hbu).2
        exact (hno ⟨s(v, u), Sym2.mk_isDiag_iff.not.mpr hbu.ne⟩ he (Sym2.mem_mk_left v u)).elim
    · exact ⟨b, SimpleGraph.Walk.end_mem_support w, Finset.mem_erase.mpr ⟨hbv, hb⟩⟩
  have hmvs : IsMinVertexSep L.simpleGraph L.A L.B L.B := (hL.2.1 L.B L.hB).mpr rfl
  have hle : L.B.card ≤ (L.B.erase v).card := hmvs.2.symm ▸ mvsCard_le_card hsep
  have hlt : (L.B.erase v).card < L.B.card := Finset.card_erase_lt_of_mem hvB
  omega

/-- Structural properties of `R = tVertInitComp x` and `τ = AugShape.ofRibbon R` for any
properly-composable `(left, middle, left)` triple. -/
theorem propCompTriple_props {n d D_V : ℕ} {x : (AugRibbon n × AugRibbon n) × AugRibbon n}
    (hLm : x.1.1 ∈ augLeftSet n d D_V) (hTm : x.1.2 ∈ augMiddleSet n d D_V (D_V ^ 2))
    (hL'm : x.2 ∈ augLeftSet n d D_V)
    (hpc : IsProperlyComposableTriple x.1.1.toRibbon x.1.2.toRibbon x.2.toRibbon) :
    let R := tVertInitComp x
    let τ := AugShape.ofRibbon R
    τ.E.Nodup ∧
      (∀ e ∈ τ.E, e ∉ τ.F_miss) ∧
      (∀ S ∈ τ.Q_quasi, ∀ e ∈ τ.E, e ∉ S) ∧
      τ.isolatedVerts = ∅ ∧
      τ.v ≤ 3 * D_V ∧ τ.U.card ≤ d ∧ τ.V.card ≤ d ∧
      τ.E.card = x.1.1.E.card + x.1.2.E.card + x.2.E.card ∧
      τ.v + x.1.1.B.card + x.1.2.B.card = x.1.1.V.card + x.1.2.V.card + x.2.V.card ∧
      τ.vertexExcess = (AugShape.ofRibbon x.1.1).vertexExcess +
        (AugShape.ofRibbon x.1.2).vertexExcess + (AugShape.ofRibbon x.2).vertexExcess := by
  classical
  intro R τ
  obtain ⟨L₀, hL₀, hLeq⟩ := Finset.mem_image.mp hLm
  obtain ⟨L'₀, hL'₀, hL'eq⟩ := Finset.mem_image.mp hL'm
  obtain ⟨T₀, hT₀, hUT⟩ := Finset.mem_biUnion.mp hTm
  have hL₀L : L₀.IsLeft := (Finset.mem_filter.mp (Finset.mem_filter.mp hL₀).1).2
  have hL₀sk : L₀.IsMidSkeleton := (Finset.mem_filter.mp hL₀).2
  have hL'₀L : L'₀.IsLeft := (Finset.mem_filter.mp (Finset.mem_filter.mp hL'₀).1).2
  have hL'₀sk : L'₀.IsMidSkeleton := (Finset.mem_filter.mp hL'₀).2
  have hT₀sk : T₀.IsMidSkeleton := (Finset.mem_filter.mp (Finset.mem_filter.mp hT₀).1).2.2
  have hLperm : x.1.1.IsPermissible := hLeq ▸ augLeftOfMid_isPermissible hL₀L hL₀sk
  have hL'perm : x.2.IsPermissible := hL'eq ▸ augLeftOfMid_isPermissible hL'₀L hL'₀sk
  have hTperm : x.1.2.IsPermissible := mem_permMiddleOfMidSet_isPermissible hT₀sk hUT
  have hL_Q : x.1.1.Q_quasi = 0 := by rw [← hLeq]; rfl
  have hL'_Q : x.2.Q_quasi = 0 := by rw [← hL'eq]; rfl
  have hpc1 : x.1.1.B = x.1.2.A := hpc.1
  have hpc2 : x.1.2.B = x.2.B := hpc.2.1
  have hL_left : x.1.1.toRibbon.IsLeft := by rw [← hLeq]; exact hL₀L
  have hL'_left : x.2.toRibbon.IsLeft := by rw [← hL'eq]; exact hL'₀L
  have hpc_comp := (properlyComposable_triple_iff x.1.1.toRibbon x.1.2.toRibbon x.2.toRibbon
    hpc.1 hpc.2.1).mpr hpc.2.2
  have hV_LT : x.1.1.V ∩ x.1.2.V = x.1.1.B := hpc_comp.1.2
  have hV_L' : (x.1.1.V ∪ x.1.2.V) ∩ x.2.V = x.2.B := by
    have h := hpc_comp.2.2
    simpa [hpc2] using h
  -- Every edge of `x.1.1.E` has an endpoint in `x.1.1.V \ x.1.1.B` (off `x.1.2.V ∪ x.2.V`):
  have hL_end : ∀ e ∈ x.1.1.E, ∃ v ∈ e.1, v ∈ x.1.1.V ∧ v ∉ x.1.2.V ∧ v ∉ x.2.V := by
    intro e he
    have hnotB : ¬ ∀ v ∈ e.1, v ∈ x.1.1.B := by
      rw [← hLeq] at he ⊢; exact hL₀L.2.2.1 e he
    push Not at hnotB
    obtain ⟨v, hve, hvnotB⟩ := hnotB
    have hvV : v ∈ x.1.1.V := x.1.1.hE e he v hve
    refine ⟨v, hve, hvV, fun hvT ↦ hvnotB (hV_LT ▸ Finset.mem_inter.mpr ⟨hvV, hvT⟩), fun hvL' ↦ ?_⟩
    have hvL'B : v ∈ x.2.B := hV_L' ▸ Finset.mem_inter.mpr ⟨Finset.mem_union_left _ hvV, hvL'⟩
    have hvT : v ∈ x.1.2.V := x.1.2.hB (hpc2.symm ▸ hvL'B)
    exact hvnotB (hV_LT ▸ Finset.mem_inter.mpr ⟨hvV, hvT⟩)
  have hL'_end : ∀ e ∈ x.2.E, ∃ v ∈ e.1, v ∈ x.2.V ∧ v ∉ x.1.1.V ∧ v ∉ x.1.2.V := by
    intro e he
    have hnotB : ¬ ∀ v ∈ e.1, v ∈ x.2.B := by
      rw [← hL'eq] at he ⊢; exact hL'₀L.2.2.1 e he
    push Not at hnotB
    obtain ⟨v, hve, hvnotB⟩ := hnotB
    have hvV : v ∈ x.2.V := x.2.hE e he v hve
    refine ⟨v, hve, hvV,
      fun hvL ↦ hvnotB (hV_L' ▸ Finset.mem_inter.mpr ⟨Finset.mem_union_left _ hvL, hvV⟩),
      fun hvT ↦ hvnotB (hV_L' ▸ Finset.mem_inter.mpr ⟨Finset.mem_union_right _ hvT, hvV⟩)⟩
  -- 1. `R.E.Nodup`:
  have hR_nodup : R.E.Nodup := by
    have hnd1 : x.1.1.E.Nodup := Ribbon.isProper_iff.mp (augLeftSet_valid hLm).1
    have hnd2 : x.1.2.E.Nodup := Ribbon.isProper_iff.mp (augMiddleSet_valid hTm).1
    have hnd3 : x.2.E.Nodup := Ribbon.isProper_iff.mp (augLeftSet_valid hL'm).1
    have hdisj12 : ∀ e ∈ x.1.1.E, e ∉ x.1.2.E := fun e h1 h2 ↦ by
      obtain ⟨v, hve, _, hvnotT, _⟩ := hL_end e h1
      exact hvnotT (x.1.2.hE e h2 v hve)
    have hdisj13 : ∀ e ∈ x.1.1.E, e ∉ x.2.E := fun e h1 h3 ↦ by
      obtain ⟨v, hve, _, _, hvnotL'⟩ := hL_end e h1
      exact hvnotL' (x.2.hE e h3 v hve)
    have hdisj23 : ∀ e ∈ x.1.2.E, e ∉ x.2.E := fun e h2 h3 ↦ by
      obtain ⟨v, hve, _, _, hvnotT⟩ := hL'_end e h3
      exact hvnotT (x.1.2.hE e h2 v hve)
    change (x.1.1.E + x.1.2.E + x.2.E).Nodup
    rw [Multiset.nodup_add, Multiset.nodup_add]
    refine ⟨⟨hnd1, hnd2, Multiset.disjoint_left.mpr fun {e} h1 h2 ↦ hdisj12 e h1 h2⟩, hnd3,
      Multiset.disjoint_left.mpr fun {e} h12 h3 ↦ ?_⟩
    rcases Multiset.mem_add.mp h12 with h1 | h2
    · exact hdisj13 e h1 h3
    · exact hdisj23 e h2 h3
  have hτ_nodup : τ.E.Nodup := (ofRibbon_E_nodup R).mpr (Ribbon.isProper_iff.mpr hR_nodup)
  -- 2. `R.E` disjoint from `R.F_miss` and `R.Q_quasi`:
  have hR_disjF : ∀ e ∈ R.E, e ∉ R.F_miss := by
    intro e he hF
    rcases Multiset.mem_add.mp he with h12 | h3
    · rcases Multiset.mem_add.mp h12 with h1 | h2
      · obtain ⟨v, hve, _, hvnotT, hvnotL'⟩ := hL_end e h1
        rcases Finset.mem_union.mp hF with hF12 | hF3
        · rcases Finset.mem_union.mp hF12 with hF1 | hF2
          · exact hLperm.2.2.2.1 e hF1 h1
          · exact hvnotT (x.1.2.hF e hF2 v hve)
        · exact hvnotL' (x.2.hF e hF3 v hve)
      · rcases Finset.mem_union.mp hF with hF12 | hF3
        · rcases Finset.mem_union.mp hF12 with hF1 | hF2
          · have heA : e ∈ edgesInside x.1.2.A := mem_edgesInside.mpr fun v hv ↦ by
              rw [← hpc1, ← hV_LT]
              exact Finset.mem_inter.mpr ⟨x.1.1.hF e hF1 v hv, x.1.2.hE e h2 v hv⟩
            exact hTperm.2.2.2.1 e (hTperm.2.1 heA) h2
          · exact hTperm.2.2.2.1 e hF2 h2
        · have heB : e ∈ edgesInside x.1.2.B := mem_edgesInside.mpr fun v hv ↦ by
            rw [hpc2, ← hV_L']
            exact Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (x.1.2.hE e h2 v hv),
              x.2.hF e hF3 v hv⟩
          exact hTperm.2.2.2.1 e (hTperm.2.2.1 heB) h2
    · obtain ⟨v, hve, _, hvnotL, hvnotT⟩ := hL'_end e h3
      rcases Finset.mem_union.mp hF with hF12 | hF3
      · rcases Finset.mem_union.mp hF12 with hF1 | hF2
        · exact hvnotL (x.1.1.hF e hF1 v hve)
        · exact hvnotT (x.1.2.hF e hF2 v hve)
      · exact hL'perm.2.2.2.1 e hF3 h3
  have hR_disjQ : ∀ S ∈ R.Q_quasi, ∀ e ∈ R.E, e ∉ S := by
    intro S hS e he heS
    have hST : S ∈ x.1.2.Q_quasi := by
      change S ∈ x.1.1.Q_quasi + x.1.2.Q_quasi + x.2.Q_quasi at hS
      simpa only [hL_Q, hL'_Q, zero_add, add_zero] using hS
    rcases Multiset.mem_add.mp he with h12 | h3
    · rcases Multiset.mem_add.mp h12 with h1 | h2
      · obtain ⟨v, hve, _, hvnotT, _⟩ := hL_end e h1
        exact hvnotT (x.1.2.hQ S hST e heS v hve)
      · exact hTperm.2.2.2.2 S hST e heS h2
    · obtain ⟨v, hve, _, _, hvnotT⟩ := hL'_end e h3
      exact hvnotT (x.1.2.hQ S hST e heS v hve)
  have hτ_disjF : ∀ e ∈ τ.E, e ∉ τ.F_miss := fun e he heF ↦ by
    have hmap := ofRibbon_map_fields R
    exact hR_disjF (mapNonDiagEdge (ofRibbonEmbed R) e)
      (hmap.2.2.2.1 ▸ Multiset.mem_map_of_mem _ he)
      (hmap.2.2.2.2.1 ▸ Finset.mem_map_of_mem (mapNonDiagEdgeEmb (ofRibbonEmbed R)) heF)
  have hτ_disjQ : ∀ S ∈ τ.Q_quasi, ∀ e ∈ τ.E, e ∉ S := fun S hS e he heS ↦ by
    have hmap := ofRibbon_map_fields R
    exact hR_disjQ (S.map (mapNonDiagEdgeEmb (ofRibbonEmbed R)))
      (hmap.2.2.2.2.2 ▸ Multiset.mem_map_of_mem _ hS)
      (mapNonDiagEdge (ofRibbonEmbed R) e)
      (hmap.2.2.2.1 ▸ Multiset.mem_map_of_mem _ he)
      (Finset.mem_map_of_mem (mapNonDiagEdgeEmb (ofRibbonEmbed R)) heS)
  -- 3. `τ.isolatedVerts = ∅`:
  have hτ_iso : τ.isolatedVerts = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro i hi
    obtain ⟨_, hiU, hiV, hno_i⟩ := Finset.mem_filter.mp hi
    have hmap := ofRibbon_map_fields R
    let v := ofRibbonEmbed R i
    have hvV : v ∈ R.V := ofRibbon_map_univ R ▸ Finset.mem_map_of_mem _ (Finset.mem_univ i)
    have hvnotA : v ∉ x.1.1.A := fun h ↦ by
      have hA_R : R.A = x.1.1.A := rfl
      obtain ⟨j, hjU, hEq⟩ := Finset.mem_map.mp (hmap.2.1.symm ▸ (hA_R.symm ▸ h))
      exact hiU ((ofRibbonEmbed R).injective hEq ▸ hjU)
    have hvnotL'A : v ∉ x.2.A := fun h ↦ by
      have hB_R : R.B = x.2.A := rfl
      obtain ⟨j, hjV, hEq⟩ := Finset.mem_map.mp (hmap.2.2.1.symm ▸ (hB_R.symm ▸ h))
      exact hiV ((ofRibbonEmbed R).injective hEq ▸ hjV)
    have hno_v : ∀ e ∈ R.E, v ∉ e.1 := fun e he hve ↦ by
      obtain ⟨e₀, he₀, rfl⟩ := Multiset.mem_map.mp (hmap.2.2.2.1.symm ▸ he)
      obtain ⟨j, hje₀, hEq⟩ := (mem_mapNonDiagEdge_iff (ofRibbonEmbed R) e₀ v).mp hve
      exact hno_i e₀ he₀ ((ofRibbonEmbed R).injective hEq ▸ hje₀)
    have hmem_E : ∃ e ∈ R.E, v ∈ e.1 := by
      by_cases hvL : v ∈ x.1.1.V
      · by_cases hvLB : v ∈ x.1.1.B
        · obtain ⟨e, he, hve⟩ := left_B_sdiff_A_has_edge hL_left hvLB hvnotA
          exact ⟨e, Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inl he))), hve⟩
        · obtain ⟨a, ha, w, _⟩ := mem_reachableAvoiding.mp (hL_left.2.2.2 v hvL hvLB)
          cases hrev : w.reverse with
          | nil => exact (hvnotA ha).elim
          | @cons _ u _ hvu _ =>
            have he := (Ribbon.simpleGraph_adj.mp hvu).2
            exact ⟨⟨s(v, u), Sym2.mk_isDiag_iff.not.mpr hvu.ne⟩,
              Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inl he))),
              Sym2.mem_mk_left v u⟩
      · by_cases hvL' : v ∈ x.2.V
        · by_cases hvL'B : v ∈ x.2.B
          · obtain ⟨e, he, hve⟩ := left_B_sdiff_A_has_edge hL'_left hvL'B hvnotL'A
            exact ⟨e, Multiset.mem_add.mpr (Or.inr he), hve⟩
          · obtain ⟨a, ha, w, _⟩ := mem_reachableAvoiding.mp (hL'_left.2.2.2 v hvL' hvL'B)
            cases hrev : w.reverse with
            | nil => exact (hvnotL'A ha).elim
            | @cons _ u _ hvu _ =>
              have he := (Ribbon.simpleGraph_adj.mp hvu).2
              exact ⟨⟨s(v, u), Sym2.mk_isDiag_iff.not.mpr hvu.ne⟩,
                Multiset.mem_add.mpr (Or.inr he), Sym2.mem_mk_left v u⟩
        · have hvT : v ∈ x.1.2.V := by
            rcases Finset.mem_union.mp hvV with h12 | h3
            · exact (Finset.mem_union.mp h12).resolve_left hvL
            · exact (hvL' h3).elim
          have hvnotTA : v ∉ x.1.2.A := fun h ↦ hvL (x.1.1.hB (hpc1.symm ▸ h))
          have hvnotTB : v ∉ x.1.2.B := fun h ↦ hvL' (x.2.hB (hpc2 ▸ h))
          have hisoT := ofRibbon_isolatedVerts_empty hTperm
          obtain ⟨j, _, hjEq⟩ := Finset.mem_map.mp (ofRibbon_map_univ x.1.2 ▸ hvT)
          have hjnotU : j ∉ (AugShape.ofRibbon x.1.2).U := fun hjU ↦
            hvnotTA ((ofRibbon_map_fields x.1.2).2.1 ▸ hjEq ▸ Finset.mem_map_of_mem _ hjU)
          have hjnotV : j ∉ (AugShape.ofRibbon x.1.2).V := fun hjV ↦
            hvnotTB ((ofRibbon_map_fields x.1.2).2.2.1 ▸ hjEq ▸ Finset.mem_map_of_mem _ hjV)
          have hnot_iso : j ∉ (AugShape.ofRibbon x.1.2).isolatedVerts := by rw [hisoT]; simp
          simp only [AugShape.isolatedVerts_eq, Finset.mem_filter, Finset.mem_univ, true_and,
            hjnotU, hjnotV, not_false_eq_true] at hnot_iso
          push Not at hnot_iso
          obtain ⟨e₀, he₀, hje₀⟩ := hnot_iso
          exact ⟨mapNonDiagEdge (ofRibbonEmbed x.1.2) e₀,
            Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inr
              ((ofRibbon_map_fields x.1.2).2.2.2.1 ▸ Multiset.mem_map_of_mem _ he₀)))),
            (mem_mapNonDiagEdge_iff _ _ _).mpr ⟨j, hje₀, hjEq⟩⟩
    obtain ⟨e, he, hve⟩ := hmem_E
    exact hno_v e he hve
  -- 4. Vertex, edge, and `vertexExcess` identities:
  have hv_eq : τ.v = R.V.card := (ofRibbon_map_fields R).1
  have hU_eq : τ.U.card = x.1.1.A.card := ofRibbon_U_card R
  have hV_eq : τ.V.card = x.2.A.card := ofRibbon_V_card R
  have hE_eq : τ.E.card = x.1.1.E.card + x.1.2.E.card + x.2.E.card := by
    rw [ofRibbon_E_card R]; simp [R, tVertInitComp]
  have hV1 : x.1.1.V.card ≤ D_V := (augLeftSet_valid hLm).2.1
  have hV2 : x.1.2.V.card ≤ D_V := (augMiddleSet_valid hTm).2.1
  have hV3 : x.2.V.card ≤ D_V := (augLeftSet_valid hL'm).2.1
  have hU_le : τ.U.card ≤ d := by
    rw [hU_eq, ← hLeq]
    exact (mem_properRibbonsLe.mp (Finset.mem_filter.mp
      (Finset.mem_filter.mp hL₀).1).1).2.1
  have hV_le : τ.V.card ≤ d := by
    rw [hV_eq, ← hL'eq]
    exact (mem_properRibbonsLe.mp (Finset.mem_filter.mp
      (Finset.mem_filter.mp hL'₀).1).1).2.1
  have hcard12 : (x.1.1.V ∪ x.1.2.V).card + x.1.1.B.card = x.1.1.V.card + x.1.2.V.card := by
    rw [← hV_LT]; exact Finset.card_union_add_card_inter x.1.1.V x.1.2.V
  have hcard123 : (x.1.1.V ∪ x.1.2.V ∪ x.2.V).card + x.1.2.B.card =
      (x.1.1.V ∪ x.1.2.V).card + x.2.V.card := by
    rw [hpc2, ← hV_L']; exact Finset.card_union_add_card_inter (x.1.1.V ∪ x.1.2.V) x.2.V
  have hv_sum : τ.v + x.1.1.B.card + x.1.2.B.card = x.1.1.V.card + x.1.2.V.card + x.2.V.card := by
    rw [hv_eq]; change (x.1.1.V ∪ x.1.2.V ∪ x.2.V).card + _ + _ = _; omega
  have hw_eq : τ.vertexExcess = (AugShape.ofRibbon x.1.1).vertexExcess +
      (AugShape.ofRibbon x.1.2).vertexExcess + (AugShape.ofRibbon x.2).vertexExcess := by
    rw [ofRibbon_vertexExcess R, ofRibbon_vertexExcess x.1.1, ofRibbon_vertexExcess x.1.2,
      ofRibbon_vertexExcess x.2]
    have hcast : (R.V.card : ℝ) + (x.1.1.B.card : ℝ) + (x.1.2.B.card : ℝ) =
        (x.1.1.V.card : ℝ) + (x.1.2.V.card : ℝ) + (x.2.V.card : ℝ) := by
      exact_mod_cast (hv_eq ▸ hv_sum)
    have hB1 : (x.1.1.B.card : ℝ) = (x.1.2.A.card : ℝ) := by rw [hpc1]
    have hB2 : (x.1.2.B.card : ℝ) = (x.2.B.card : ℝ) := by rw [hpc2]
    change (R.V.card : ℝ) - ((x.1.1.A.card + x.2.A.card : ℕ) : ℝ) / 2 = _
    push_cast; linarith
  exact ⟨hτ_nodup, hτ_disjF, hτ_disjQ, hτ_iso, by omega, hU_le, hV_le,
    hE_eq, hv_sum, hw_eq⟩

/-- Extending a bijection `↥S₁ ≃ ↥S₂` on subsets of `Fin n` to `Equiv.Perm (Fin n)`. -/
theorem exists_perm_extending_finset_equiv {n : ℕ} {S₁ S₂ : Finset (Fin n)}
    (e : ↥S₁ ≃ ↥S₂) :
    ∃ σ : Equiv.Perm (Fin n), ∀ (x : Fin n) (hx : x ∈ S₁), σ x = (e ⟨x, hx⟩).1 := by
  classical
  have hcard : S₁.card = S₂.card := by simpa [Fintype.card_coe] using Fintype.card_congr e
  have hcomp : (Finset.univ \ S₁).card = (Finset.univ \ S₂).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_sdiff_of_subset (Finset.subset_univ _), hcard]
  let eOut : ↥(Finset.univ \ S₁) ≃ ↥(Finset.univ \ S₂) := Finset.equivOfCardEq hcomp
  let σ : Equiv.Perm (Fin n) :=
    { toFun := fun x ↦ if hx : x ∈ S₁ then (e ⟨x, hx⟩).1
        else (eOut ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩⟩).1
      invFun := fun y ↦ if hy : y ∈ S₂ then (e.symm ⟨y, hy⟩).1
        else (eOut.symm ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy⟩⟩).1
      left_inv := fun x ↦ by
        dsimp only
        by_cases hx : x ∈ S₁
        · rw [dite_eq_left hx, dite_eq_left (e ⟨x, hx⟩).2]
          exact congrArg Subtype.val (e.symm_apply_apply ⟨x, hx⟩)
        · have hy : (eOut ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩⟩).1 ∉ S₂ :=
            (Finset.mem_sdiff.mp (eOut _).2).2
          rw [dite_eq_right hx, dite_eq_right hy]
          exact congrArg Subtype.val (eOut.symm_apply_apply _)
      right_inv := fun y ↦ by
        dsimp only
        by_cases hy : y ∈ S₂
        · rw [dite_eq_left hy, dite_eq_left (e.symm ⟨y, hy⟩).2]
          exact congrArg Subtype.val (e.apply_symm_apply ⟨y, hy⟩)
        · have hx : (eOut.symm ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy⟩⟩).1 ∉ S₁ :=
            (Finset.mem_sdiff.mp (eOut.symm _).2).2
          rw [dite_eq_right hy, dite_eq_right hx]
          exact congrArg Subtype.val (eOut.apply_symm_apply _) }
  exact ⟨σ, fun x hx ↦ by simp [σ, hx]⟩

/-- Helper: `R.mapPerm σ₁ = R.mapPerm σ₂` if `σ₁` and `σ₂` agree on `R.V`. -/
theorem augRibbon_mapPerm_congr {n : ℕ} (R : AugRibbon n) {σ₁ σ₂ : Equiv.Perm (Fin n)}
    (h : ∀ v ∈ R.V, σ₁ v = σ₂ v) : R.mapPerm σ₁ = R.mapPerm σ₂ := by
  have hedge : ∀ (e : NonDiagEdge n), (∀ v ∈ e.1, v ∈ R.V) →
      permEdgeEmb σ₁ e = permEdgeEmb σ₂ e := fun e he ↦ by
    apply Subtype.ext; ext w
    simp only [mem_permEdgeEmb_iff]
    constructor
    · intro hw
      have h1 : σ₁⁻¹ w ∈ R.V := he _ hw
      have h2 : σ₂ (σ₁⁻¹ w) = w := (h _ h1).symm.trans (by simp)
      have h3 : σ₂⁻¹ w = σ₁⁻¹ w := by apply σ₂.injective; simpa using h2.symm
      exact h3.symm ▸ hw
    · intro hw
      have h1 : σ₂⁻¹ w ∈ R.V := he _ hw
      have h2 : σ₁ (σ₂⁻¹ w) = w := (h _ h1).trans (by simp)
      have h3 : σ₁⁻¹ w = σ₂⁻¹ w := by apply σ₁.injective; simpa using h2.symm
      exact h3.symm ▸ hw
  have hfin : ∀ S : Finset (NonDiagEdge n), (∀ e ∈ S, ∀ v ∈ e.1, v ∈ R.V) →
      S.map (permEdgeEmb σ₁) = S.map (permEdgeEmb σ₂) := fun S hS ↦ by
    ext ed; simp only [Finset.mem_map]
    exact ⟨fun ⟨e, he, hEq⟩ ↦ ⟨e, he, (hedge e (hS e he)).symm.trans hEq⟩,
      fun ⟨e, he, hEq⟩ ↦ ⟨e, he, (hedge e (hS e he)).trans hEq⟩⟩
  have hsub : ∀ S : Finset (Fin n), S ⊆ R.V →
      S.map σ₁.toEmbedding = S.map σ₂.toEmbedding := fun S hS ↦ by
    ext w; simp only [Finset.mem_map, Equiv.coe_toEmbedding]
    exact ⟨fun ⟨v, hv, hEq⟩ ↦ ⟨v, hv, (h v (hS hv)).symm.trans hEq⟩,
      fun ⟨v, hv, hEq⟩ ↦ ⟨v, hv, (h v (hS hv)).trans hEq⟩⟩
  apply AugRibbon.ext
  · exact hsub R.V (Finset.Subset.refl _)
  · exact hsub R.A R.hA
  · exact hsub R.B R.hB
  · exact Multiset.map_congr rfl fun e he ↦ hedge e (R.hE e he)
  · exact hfin R.F_miss R.hF
  · exact Multiset.map_congr rfl fun S hS ↦ hfin S (R.hQ S hS)

/-! ### Pure-Scalar Algebra & Single-Orbit Frobenius Bound for `sparseAugTVertInit` -/

/-- Helper: pure-scalar `p`/`n` power cancellation for `sparseAugTVertInit`. -/
theorem init_pn_bound {n d e_tot v_card r_tot : ℕ} {p E_sum : ℝ}
    (hn : 1 ≤ n) (hp0 : 0 < p) (hp12 : p ≤ 1 / 2) (hnp_ge1 : (1 : ℝ) ≤ (n : ℝ) * p)
    (hr_le : r_tot ≤ e_tot) (hedge_lb : v_card + r_tot ≤ e_tot + 6 * d)
    (hv_le : (v_card : ℝ) ≤ E_sum + (d : ℝ)) :
    (Real.sqrt (p / (1 - p))) ^ e_tot * (Real.sqrt (n : ℝ)) ^ v_card ≤
      (Real.sqrt (2 * (n : ℝ) * p)) ^ E_sum * (Real.sqrt (2 * p)) ^ r_tot *
        (2 * (n : ℝ)) ^ (4 * d) := by
  have hp1 : p < 1 := by linarith
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have h1_le_n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h2np_ge1 : (1 : ℝ) ≤ Real.sqrt (2 * (n : ℝ) * p) :=
    Real.one_le_sqrt.mpr (by linarith)
  have h2p_le1 : Real.sqrt (2 * p) ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  have hsqrt_le : Real.sqrt (p / (1 - p)) ≤ Real.sqrt (2 * p) :=
    Real.sqrt_le_sqrt (by rw [div_le_iff₀ h1p]; nlinarith)
  set e' := e_tot - r_tot
  have he_split : e_tot = e' + r_tot := (Nat.sub_add_cancel hr_le).symm
  have hv_e' : v_card ≤ e' + 6 * d := by omega
  have hcore : (Real.sqrt (2 * p)) ^ e' * (Real.sqrt (n : ℝ)) ^ v_card ≤
      (Real.sqrt (2 * (n : ℝ) * p)) ^ v_card * (Real.sqrt (n : ℝ)) ^ (6 * d) := by
    by_cases hve : v_card ≤ e'
    · calc (Real.sqrt (2 * p)) ^ e' * (Real.sqrt (n : ℝ)) ^ v_card
          ≤ (Real.sqrt (2 * p)) ^ v_card * (Real.sqrt (n : ℝ)) ^ v_card :=
            mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (Real.sqrt_nonneg _) h2p_le1 hve)
              (by positivity)
        _ = (Real.sqrt (2 * (n : ℝ) * p)) ^ v_card := by
            rw [← mul_pow, ← Real.sqrt_mul (by positivity)]; congr 2; ring
        _ ≤ (Real.sqrt (2 * (n : ℝ) * p)) ^ v_card * (Real.sqrt (n : ℝ)) ^ (6 * d) :=
            le_mul_of_one_le_right (by positivity) (one_le_pow₀ (Real.one_le_sqrt.mpr h1_le_n))
    · push Not at hve
      have hδ : v_card - e' ≤ 6 * d := by omega
      have hv_sp : v_card = e' + (v_card - e') := (Nat.add_sub_of_le hve.le).symm
      calc (Real.sqrt (2 * p)) ^ e' * (Real.sqrt (n : ℝ)) ^ v_card
          = ((Real.sqrt (2 * p)) ^ e' * (Real.sqrt (n : ℝ)) ^ e') *
              (Real.sqrt (n : ℝ)) ^ (v_card - e') := by
            rw [show (Real.sqrt (n : ℝ)) ^ v_card =
              (Real.sqrt (n : ℝ)) ^ e' * (Real.sqrt (n : ℝ)) ^ (v_card - e') by
              rw [← pow_add, ← hv_sp]]
            ring
        _ = (Real.sqrt (2 * (n : ℝ) * p)) ^ e' * (Real.sqrt (n : ℝ)) ^ (v_card - e') := by
            rw [← mul_pow, ← Real.sqrt_mul (by positivity)]; congr 3; ring
        _ ≤ (Real.sqrt (2 * (n : ℝ) * p)) ^ v_card * (Real.sqrt (n : ℝ)) ^ (6 * d) :=
            mul_le_mul (pow_le_pow_right₀ h2np_ge1 hve.le)
              (pow_le_pow_right₀ (Real.one_le_sqrt.mpr h1_le_n) hδ) (by positivity) (by positivity)
  have h2np_v : (Real.sqrt (2 * (n : ℝ) * p)) ^ v_card ≤
      (Real.sqrt (2 * (n : ℝ) * p)) ^ E_sum * (Real.sqrt (2 * (n : ℝ))) ^ d := by
    have h2np_le_2n : Real.sqrt (2 * (n : ℝ) * p) ≤ Real.sqrt (2 * (n : ℝ)) :=
      Real.sqrt_le_sqrt (by nlinarith)
    calc (Real.sqrt (2 * (n : ℝ) * p)) ^ v_card
        = (Real.sqrt (2 * (n : ℝ) * p)) ^ (v_card : ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ (Real.sqrt (2 * (n : ℝ) * p)) ^ (E_sum + (d : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le h2np_ge1 hv_le
      _ = (Real.sqrt (2 * (n : ℝ) * p)) ^ E_sum * (Real.sqrt (2 * (n : ℝ) * p)) ^ d := by
          rw [Real.rpow_add (by linarith), Real.rpow_natCast]
      _ ≤ (Real.sqrt (2 * (n : ℝ) * p)) ^ E_sum * (Real.sqrt (2 * (n : ℝ))) ^ d :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _) h2np_le_2n d)
            (by positivity)
  have htail : (Real.sqrt (2 * (n : ℝ))) ^ d * (Real.sqrt (n : ℝ)) ^ (6 * d) ≤
      (2 * (n : ℝ)) ^ (4 * d) := by
    have h1 : (Real.sqrt (2 * (n : ℝ))) ^ d ≤ (2 * (n : ℝ)) ^ d :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _)
        (Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩) d
    have h2 : (Real.sqrt (n : ℝ)) ^ (6 * d) = (n : ℝ) ^ (3 * d) := by
      rw [show 6 * d = 2 * (3 * d) by omega, pow_mul, Real.sq_sqrt hn_pos.le]
    have h3 : (n : ℝ) ^ (3 * d) ≤ (2 * (n : ℝ)) ^ (3 * d) :=
      pow_le_pow_left₀ hn_pos.le (by linarith) (3 * d)
    calc (Real.sqrt (2 * (n : ℝ))) ^ d * (Real.sqrt (n : ℝ)) ^ (6 * d)
        ≤ (2 * (n : ℝ)) ^ d * (2 * (n : ℝ)) ^ (3 * d) :=
          mul_le_mul h1 (h2.symm ▸ h3) (by positivity) (by positivity)
      _ = (2 * (n : ℝ)) ^ (4 * d) := by rw [← pow_add, show d + 3 * d = 4 * d by omega]
  calc (Real.sqrt (p / (1 - p))) ^ e_tot * (Real.sqrt (n : ℝ)) ^ v_card
      ≤ (Real.sqrt (2 * p)) ^ e_tot * (Real.sqrt (n : ℝ)) ^ v_card :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le _)
          (by positivity)
    _ = ((Real.sqrt (2 * p)) ^ e' * (Real.sqrt (n : ℝ)) ^ v_card) * (Real.sqrt (2 * p)) ^ r_tot :=
        by rw [he_split, pow_add]; ring
    _ ≤ ((Real.sqrt (2 * (n : ℝ) * p)) ^ v_card * (Real.sqrt (n : ℝ)) ^ (6 * d)) *
          (Real.sqrt (2 * p)) ^ r_tot :=
        mul_le_mul_of_nonneg_right hcore (by positivity)
    _ ≤ ((Real.sqrt (2 * (n : ℝ) * p)) ^ E_sum * (Real.sqrt (2 * (n : ℝ))) ^ d *
          (Real.sqrt (n : ℝ)) ^ (6 * d)) * (Real.sqrt (2 * p)) ^ r_tot := by
        gcongr
    _ = (Real.sqrt (2 * (n : ℝ) * p)) ^ E_sum * (Real.sqrt (2 * p)) ^ r_tot *
          ((Real.sqrt (2 * (n : ℝ))) ^ d * (Real.sqrt (n : ℝ)) ^ (6 * d)) := by ring
    _ ≤ (Real.sqrt (2 * (n : ℝ) * p)) ^ E_sum * (Real.sqrt (2 * p)) ^ r_tot *
          (2 * (n : ℝ)) ^ (4 * d) := by gcongr

/-- Helper: pure-scalar assembly for the single-orbit Frobenius bound of `sparseAugTVertInit`. -/
theorem init_scalar_assemble {n d D_V r_tot : ℕ} {k p M_m B_c B_v E_sum : ℝ}
    (hn : 1 ≤ n) (hd : 1 ≤ d) (hDV : 1 ≤ D_V) (hp0 : 0 < p) (hk : 0 ≤ k)
    (hMm : 1 ≤ M_m) (hBc : 1 ≤ B_c) (hBv : 1 ≤ B_v)
    (hE_lb : (D_V : ℝ) - (d : ℝ) ≤ E_sum) (hE_nn : 0 ≤ E_sum)
    (h8_sqrt : 8 * (D_V : ℝ) * Real.sqrt (2 * p) ≤ 1)
    (hdecay : B_v * (M_m ^ 2 * B_c * (3 * (D_V : ℝ)) *
        (k * Real.sqrt (2 * (n : ℝ) * p) / (n : ℝ))) ≤ 1) :
    (3 * (d : ℝ)) ^ 3 * ((d.factorial : ℝ) ^ 2) *
      ((40 : ℝ) ^ 3 * B_c ^ E_sum * (8 * (D_V : ℝ)) ^ r_tot) *
      (8 * M_m ^ (2 * E_sum) * (k / (n : ℝ)) ^ E_sum) *
      (Real.sqrt (d.factorial : ℝ) * ((3 * (D_V : ℝ)) ^ E_sum * (3 * (D_V : ℝ)) ^ d) *
        ((Real.sqrt (2 * (n : ℝ) * p)) ^ E_sum * (Real.sqrt (2 * p)) ^ r_tot *
          (2 * (n : ℝ)) ^ (4 * d))) ≤
    B_v ^ (-(D_V : ℝ)) * (2 ^ 30 * B_v * (d : ℝ) ^ 6 * (D_V : ℝ) * (n : ℝ) ^ 4) ^ d := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hBv_pos : 0 < B_v := by linarith
  have h1_le_d : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have h1_le_DV : (1 : ℝ) ≤ (D_V : ℝ) := by exact_mod_cast hDV
  have h1_le_n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h8_pow : (8 * (D_V : ℝ)) ^ r_tot * (Real.sqrt (2 * p)) ^ r_tot ≤ 1 := by
    rw [← mul_pow]; exact pow_le_one₀ (by positivity) h8_sqrt
  have hdec_pow : (B_v * (M_m ^ 2 * B_c * (3 * (D_V : ℝ)) *
        (k * Real.sqrt (2 * (n : ℝ) * p) / (n : ℝ)))) ^ E_sum ≤ 1 :=
    Real.rpow_le_one (by positivity) hdecay hE_nn
  have hdec_exp : B_v ^ E_sum * M_m ^ (2 * E_sum) * B_c ^ E_sum * (3 * (D_V : ℝ)) ^ E_sum *
        (k / (n : ℝ)) ^ E_sum * (Real.sqrt (2 * (n : ℝ) * p)) ^ E_sum ≤ 1 := by
    have hM : M_m ^ (2 * E_sum) = (M_m ^ 2) ^ E_sum := by
      rw [← Real.rpow_natCast M_m 2, ← Real.rpow_mul (by positivity)]; push_cast; rfl
    have hkn : (k / (n : ℝ)) ^ E_sum * (Real.sqrt (2 * (n : ℝ) * p)) ^ E_sum =
        (k * Real.sqrt (2 * (n : ℝ) * p) / (n : ℝ)) ^ E_sum := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]; congr 1; ring
    calc B_v ^ E_sum * M_m ^ (2 * E_sum) * B_c ^ E_sum * (3 * (D_V : ℝ)) ^ E_sum *
          (k / (n : ℝ)) ^ E_sum * (Real.sqrt (2 * (n : ℝ) * p)) ^ E_sum
        = B_v ^ E_sum * (M_m ^ 2) ^ E_sum * B_c ^ E_sum * (3 * (D_V : ℝ)) ^ E_sum *
            ((k / (n : ℝ)) ^ E_sum * (Real.sqrt (2 * (n : ℝ) * p)) ^ E_sum) := by
          rw [hM]; ring
      _ = (B_v * (M_m ^ 2 * B_c * (3 * (D_V : ℝ)) *
            (k * Real.sqrt (2 * (n : ℝ) * p) / (n : ℝ)))) ^ E_sum := by
          rw [hkn, ← Real.mul_rpow (by positivity) (by positivity),
            ← Real.mul_rpow (by positivity) (by positivity),
            ← Real.mul_rpow (by positivity) (by positivity),
            ← Real.mul_rpow (by positivity) (by positivity)]
          congr 1; ring
      _ ≤ 1 := hdec_pow
  have hBv_ex : B_v ^ (-E_sum) ≤ B_v ^ (-(D_V : ℝ)) * B_v ^ d := by
    rw [← Real.rpow_natCast B_v d, ← Real.rpow_add hBv_pos]
    exact Real.rpow_le_rpow_of_exponent_le hBv (by linarith)
  have hBv_cancel : B_v ^ (-E_sum) * B_v ^ E_sum = 1 := by
    rw [← Real.rpow_add hBv_pos, neg_add_cancel, Real.rpow_zero]
  have hfac_le : (d.factorial : ℝ) ≤ (d : ℝ) ^ d := by exact_mod_cast Nat.factorial_le_pow d
  have hsqrt_fac : Real.sqrt (d.factorial : ℝ) ≤ (d : ℝ) ^ d :=
    (Real.sqrt_le_iff.mpr ⟨by positivity, by
      calc (d.factorial : ℝ) ≤ (d : ℝ) ^ d := hfac_le
        _ ≤ (d : ℝ) ^ d * (d : ℝ) ^ d :=
            le_mul_of_one_le_right (by positivity) (one_le_pow₀ h1_le_d)
        _ = ((d : ℝ) ^ d) ^ 2 := (sq _).symm⟩)
  have hpref : (3 * (d : ℝ)) ^ 3 * ((d.factorial : ℝ) ^ 2) * (40 : ℝ) ^ 3 * 8 *
        Real.sqrt (d.factorial : ℝ) * (3 * (D_V : ℝ)) ^ d * (2 * (n : ℝ)) ^ (4 * d) * B_v ^ d ≤
      (2 ^ 30 * B_v * (d : ℝ) ^ 6 * (D_V : ℝ) * (n : ℝ) ^ 4) ^ d := by
    have hnum : (3 : ℝ) ^ 3 * (40 : ℝ) ^ 3 * 8 ≤ (2 : ℝ) ^ 24 := by norm_num
    have h24 : (2 : ℝ) ^ 24 * (3 : ℝ) ^ d * (2 : ℝ) ^ (4 * d) ≤ ((2 : ℝ) ^ 30) ^ d := by
      have h3le : (3 : ℝ) ^ d ≤ (4 : ℝ) ^ d := pow_le_pow_left₀ (by norm_num) (by norm_num) d
      have h4_eq : (4 : ℝ) ^ d = (2 : ℝ) ^ (2 * d) := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
      calc (2 : ℝ) ^ 24 * (3 : ℝ) ^ d * (2 : ℝ) ^ (4 * d)
          ≤ (2 : ℝ) ^ 24 * (2 : ℝ) ^ (2 * d) * (2 : ℝ) ^ (4 * d) := by
            rw [← h4_eq]; gcongr
        _ = (2 : ℝ) ^ (24 + 6 * d) := by
            rw [← pow_add, ← pow_add, show 24 + 2 * d + 4 * d = 24 + 6 * d by omega]
        _ ≤ (2 : ℝ) ^ (30 * d) := pow_le_pow_right₀ (by norm_num) (by omega)
        _ = ((2 : ℝ) ^ 30) ^ d := by rw [pow_mul]
    have hd_pow : (d : ℝ) ^ 3 * ((d : ℝ) ^ d) ^ 2 * (d : ℝ) ^ d ≤ ((d : ℝ) ^ 6) ^ d := by
      have hre : (d : ℝ) ^ 3 * ((d : ℝ) ^ d) ^ 2 * (d : ℝ) ^ d = (d : ℝ) ^ (3 * d + 3) := by
        rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; omega
      rw [hre, ← pow_mul]
      exact pow_le_pow_right₀ h1_le_d (by omega)
    calc (3 * (d : ℝ)) ^ 3 * ((d.factorial : ℝ) ^ 2) * (40 : ℝ) ^ 3 * 8 *
          Real.sqrt (d.factorial : ℝ) * (3 * (D_V : ℝ)) ^ d * (2 * (n : ℝ)) ^ (4 * d) * B_v ^ d
        ≤ (3 * (d : ℝ)) ^ 3 * (((d : ℝ) ^ d) ^ 2) * (40 : ℝ) ^ 3 * 8 *
            (d : ℝ) ^ d * (3 * (D_V : ℝ)) ^ d * (2 * (n : ℝ)) ^ (4 * d) * B_v ^ d := by gcongr
      _ = ((3 : ℝ) ^ 3 * (40 : ℝ) ^ 3 * 8) *
            ((d : ℝ) ^ 3 * ((d : ℝ) ^ d) ^ 2 * (d : ℝ) ^ d) *
            ((3 : ℝ) ^ d * (2 : ℝ) ^ (4 * d)) *
            (B_v ^ d * (D_V : ℝ) ^ d * ((n : ℝ) ^ 4) ^ d) := by
          rw [mul_pow, mul_pow, mul_pow,
            show (n : ℝ) ^ (4 * d) = ((n : ℝ) ^ 4) ^ d by rw [pow_mul]]
          ring
      _ ≤ (2 : ℝ) ^ 24 * ((d : ℝ) ^ 6) ^ d * ((3 : ℝ) ^ d * (2 : ℝ) ^ (4 * d)) *
            (B_v ^ d * (D_V : ℝ) ^ d * ((n : ℝ) ^ 4) ^ d) := by gcongr
      _ = ((2 : ℝ) ^ 24 * (3 : ℝ) ^ d * (2 : ℝ) ^ (4 * d)) *
            (B_v ^ d * ((d : ℝ) ^ 6) ^ d * (D_V : ℝ) ^ d * ((n : ℝ) ^ 4) ^ d) := by ring
      _ ≤ ((2 : ℝ) ^ 30) ^ d *
            (B_v ^ d * ((d : ℝ) ^ 6) ^ d * (D_V : ℝ) ^ d * ((n : ℝ) ^ 4) ^ d) := by gcongr
      _ = (2 ^ 30 * B_v * (d : ℝ) ^ 6 * (D_V : ℝ) * (n : ℝ) ^ 4) ^ d := by
          simp only [mul_pow]; ring
  calc (3 * (d : ℝ)) ^ 3 * ((d.factorial : ℝ) ^ 2) *
        ((40 : ℝ) ^ 3 * B_c ^ E_sum * (8 * (D_V : ℝ)) ^ r_tot) *
        (8 * M_m ^ (2 * E_sum) * (k / (n : ℝ)) ^ E_sum) *
        (Real.sqrt (d.factorial : ℝ) * ((3 * (D_V : ℝ)) ^ E_sum * (3 * (D_V : ℝ)) ^ d) *
          ((Real.sqrt (2 * (n : ℝ) * p)) ^ E_sum * (Real.sqrt (2 * p)) ^ r_tot *
            (2 * (n : ℝ)) ^ (4 * d)))
      = (B_v ^ (-E_sum) * B_v ^ E_sum) *
          ((3 * (d : ℝ)) ^ 3 * ((d.factorial : ℝ) ^ 2) * (40 : ℝ) ^ 3 * 8 *
            Real.sqrt (d.factorial : ℝ) * (3 * (D_V : ℝ)) ^ d * (2 * (n : ℝ)) ^ (4 * d)) *
          (M_m ^ (2 * E_sum) * B_c ^ E_sum * (3 * (D_V : ℝ)) ^ E_sum *
            (k / (n : ℝ)) ^ E_sum * (Real.sqrt (2 * (n : ℝ) * p)) ^ E_sum) *
          ((8 * (D_V : ℝ)) ^ r_tot * (Real.sqrt (2 * p)) ^ r_tot) := by
        rw [hBv_cancel, one_mul]; ring
    _ = B_v ^ (-E_sum) *
          ((3 * (d : ℝ)) ^ 3 * ((d.factorial : ℝ) ^ 2) * (40 : ℝ) ^ 3 * 8 *
            Real.sqrt (d.factorial : ℝ) * (3 * (D_V : ℝ)) ^ d * (2 * (n : ℝ)) ^ (4 * d)) *
          (B_v ^ E_sum * M_m ^ (2 * E_sum) * B_c ^ E_sum * (3 * (D_V : ℝ)) ^ E_sum *
            (k / (n : ℝ)) ^ E_sum * (Real.sqrt (2 * (n : ℝ) * p)) ^ E_sum) *
          ((8 * (D_V : ℝ)) ^ r_tot * (Real.sqrt (2 * p)) ^ r_tot) := by ring
    _ ≤ (B_v ^ (-(D_V : ℝ)) * B_v ^ d) *
          ((3 * (d : ℝ)) ^ 3 * ((d.factorial : ℝ) ^ 2) * (40 : ℝ) ^ 3 * 8 *
            Real.sqrt (d.factorial : ℝ) * (3 * (D_V : ℝ)) ^ d * (2 * (n : ℝ)) ^ (4 * d)) *
          1 * 1 := by
        have h1 : B_v ^ (-E_sum) *
              ((3 * (d : ℝ)) ^ 3 * ((d.factorial : ℝ) ^ 2) * (40 : ℝ) ^ 3 * 8 *
                Real.sqrt (d.factorial : ℝ) * (3 * (D_V : ℝ)) ^ d * (2 * (n : ℝ)) ^ (4 * d)) ≤
            (B_v ^ (-(D_V : ℝ)) * B_v ^ d) *
              ((3 * (d : ℝ)) ^ 3 * ((d.factorial : ℝ) ^ 2) * (40 : ℝ) ^ 3 * 8 *
                Real.sqrt (d.factorial : ℝ) * (3 * (D_V : ℝ)) ^ d * (2 * (n : ℝ)) ^ (4 * d)) :=
          mul_le_mul_of_nonneg_right hBv_ex (by positivity)
        have h2 := mul_le_mul h1 hdec_exp (by positivity) (by positivity)
        exact mul_le_mul h2 h8_pow (by positivity) (by positivity)
    _ = B_v ^ (-(D_V : ℝ)) *
          ((3 * (d : ℝ)) ^ 3 * ((d.factorial : ℝ) ^ 2) * (40 : ℝ) ^ 3 * 8 *
            Real.sqrt (d.factorial : ℝ) * (3 * (D_V : ℝ)) ^ d * (2 * (n : ℝ)) ^ (4 * d) *
            B_v ^ d) := by ring
    _ ≤ B_v ^ (-(D_V : ℝ)) * (2 ^ 30 * B_v * (d : ℝ) ^ 6 * (D_V : ℝ) * (n : ℝ) ^ 4) ^ d :=
        mul_le_mul_of_nonneg_left hpref (by positivity)

/-- **Frobenius bound for a single proper composite shape `τ`** with no multi-edges, no overlap
between `E` and `F_miss ∪ ⋃ Q_quasi`, no isolated vertices, and `τ.v ≤ 3 * D_V`, `τ.v ≤ E_sum + d`.
-/
theorem proper_composite_frob_sqrt_le {n d D_V : ℕ} {p E_sum : ℝ}
    (hn : 1 ≤ n) (hDV : 1 ≤ D_V) (hp0 : 0 < p) (hp12 : p ≤ 1 / 2)
    (hE_nn : 0 ≤ E_sum) {τ : AugShape}
    (hτ_nodup : τ.E.Nodup)
    (hτ_disjF : ∀ e ∈ τ.E, e ∉ τ.F_miss)
    (hτ_disjQ : ∀ S ∈ τ.Q_quasi, ∀ e ∈ τ.E, e ∉ S)
    (hτ_iso : τ.isolatedVerts = ∅)
    (hτ_vle : τ.v ≤ 3 * D_V)
    (hτ_Ule : τ.U.card ≤ d)
    (hv_le : (τ.v : ℝ) ≤ E_sum + (d : ℝ)) :
    Real.sqrt (Cslib.BitString.bernoulliAverage p fun ω ↦
        Matrix.trace (τ.subGraphMatrix n d p ω * (τ.subGraphMatrix n d p ω)ᵀ)) ≤
      Real.sqrt (d.factorial : ℝ) * ((3 * (D_V : ℝ)) ^ E_sum * (3 * (D_V : ℝ)) ^ d) *
        (Real.sqrt (n : ℝ)) ^ τ.v := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hfrob := improper_frobenius_trick_first_part (n := n) (d := d) hp0 hp12 τ
  dsimp only at hfrob
  have hE_eq_supp : τ.E.card = τ.edgeSupport.card :=
    (Multiset.toFinset_card_of_nodup hτ_nodup).symm
  let S_lin := τ.edgeSupport.powerset.filter (fun S ↦
    ∀ e ∈ τ.edgeSupport \ S, 2 ≤ τ.E.count e ∨ e ∈ τ.F_miss ∨ ∃ T ∈ τ.Q_quasi, e ∈ T)
  have hS_lin_ne : S_lin.Nonempty := ⟨τ.edgeSupport,
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Subset.rfl, fun _ h ↦ by simp at h⟩⟩
  have hlin_sing : ∀ S ∈ S_lin, S = τ.edgeSupport := by
    intro S hS
    obtain ⟨hSp, hSc⟩ := Finset.mem_filter.mp hS
    apply Finset.Subset.antisymm (Finset.mem_powerset.mp hSp)
    intro e he
    by_contra hnotS
    rcases hSc e (Finset.mem_sdiff.mpr ⟨he, hnotS⟩) with h2 | hF | ⟨T, hT, heT⟩
    · have hc1 : τ.E.count e = 1 :=
        (Multiset.nodup_iff_count_eq_one.mp hτ_nodup) e (Multiset.mem_toFinset.mp he)
      omega
    · exact hτ_disjF e (Multiset.mem_toFinset.mp he) hF
    · exact hτ_disjQ T hT e (Multiset.mem_toFinset.mp he) heT
  have hself : τ.withSimpleEdges τ.edgeSupport = τ := by
    cases τ with
    | mk v E U V F_miss Q_quasi =>
      have hval : (AugShape.edgeSupport ⟨v, E, U, V, F_miss, Q_quasi⟩).val = E :=
        Multiset.dedup_eq_self.mpr hτ_nodup
      change AugShape.mk v _ U V F_miss Q_quasi = _
      rw [hval]
  have hsup_le : S_lin.sup' hS_lin_ne (fun S ↦
      (((1 - p) / p) ^ ((τ.E.card : ℤ) - (S.card : ℤ) - 2 * ((τ.edgeSupport \ S).card : ℤ))) *
        (n : ℝ) ^ (τ.v + (τ.withSimpleEdges S).isolatedVerts.card)) ≤ (n : ℝ) ^ τ.v := by
    refine Finset.sup'_le _ _ fun S hS ↦ ?_
    have hSeq := hlin_sing S hS
    subst hSeq
    rw [hE_eq_supp, Finset.sdiff_self, Finset.card_empty, Nat.cast_zero, mul_zero,
      sub_self, sub_zero, zpow_zero, one_mul, hself, hτ_iso, Finset.card_empty, add_zero]
  have hfrob2 : Cslib.BitString.bernoulliAverage p (fun ω ↦
        Matrix.trace (τ.subGraphMatrix n d p ω * (τ.subGraphMatrix n d p ω)ᵀ)) ≤
      (d.factorial : ℝ) * ((3 * (D_V : ℝ)) ^ E_sum * (3 * (D_V : ℝ)) ^ d) ^ 2 *
        ((Real.sqrt (n : ℝ)) ^ τ.v) ^ 2 := by
    have h4_1 : (4 : ℝ) ^ (τ.E.card - τ.edgeSupport.card) = 1 := by
      rw [hE_eq_supp, Nat.sub_self, pow_zero]
    have hfac_d : ((τ.U ∩ τ.V).card.factorial : ℝ) ≤ (d.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le
        ((Finset.card_le_card Finset.inter_subset_left).trans hτ_Ule)
    have hv_pow : (τ.v : ℝ) ^ (τ.v - (τ.U ∩ τ.V).card) ≤
        ((3 * (D_V : ℝ)) ^ E_sum * (3 * (D_V : ℝ)) ^ d) ^ 2 := by
      have h3DV_ge1 : (1 : ℝ) ≤ 3 * (D_V : ℝ) := by
        have : (1 : ℝ) ≤ (D_V : ℝ) := by exact_mod_cast hDV
        linarith
      have hv3 : (τ.v : ℝ) ≤ 3 * (D_V : ℝ) := by exact_mod_cast hτ_vle
      calc (τ.v : ℝ) ^ (τ.v - (τ.U ∩ τ.V).card)
          ≤ (3 * (D_V : ℝ)) ^ (τ.v - (τ.U ∩ τ.V).card) :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hv3 _
        _ ≤ (3 * (D_V : ℝ)) ^ τ.v := pow_le_pow_right₀ h3DV_ge1 (Nat.sub_le _ _)
        _ = (3 * (D_V : ℝ)) ^ (τ.v : ℝ) := (Real.rpow_natCast _ _).symm
        _ ≤ (3 * (D_V : ℝ)) ^ (2 * (E_sum + (d : ℝ))) :=
            Real.rpow_le_rpow_of_exponent_le h3DV_ge1 (by linarith)
        _ = ((3 * (D_V : ℝ)) ^ (E_sum + (d : ℝ))) ^ 2 := by
            rw [mul_comm (2 : ℝ), Real.rpow_mul (by positivity), Real.rpow_two]
        _ = ((3 * (D_V : ℝ)) ^ E_sum * (3 * (D_V : ℝ)) ^ d) ^ 2 := by
            rw [Real.rpow_add (by positivity), Real.rpow_natCast]
    have hn_sq : (n : ℝ) ^ τ.v = ((Real.sqrt (n : ℝ)) ^ τ.v) ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt hn_pos.le]
    calc Cslib.BitString.bernoulliAverage p (fun ω ↦
            Matrix.trace (τ.subGraphMatrix n d p ω * (τ.subGraphMatrix n d p ω)ᵀ))
        ≤ 1 * ((τ.U ∩ τ.V).card.factorial : ℝ) * (τ.v : ℝ) ^ (τ.v - (τ.U ∩ τ.V).card) *
            (n : ℝ) ^ τ.v := by
          rw [← h4_1]; exact hfrob.trans (mul_le_mul_of_nonneg_left hsup_le (by positivity))
      _ ≤ 1 * (d.factorial : ℝ) * ((3 * (D_V : ℝ)) ^ E_sum * (3 * (D_V : ℝ)) ^ d) ^ 2 *
            ((Real.sqrt (n : ℝ)) ^ τ.v) ^ 2 := by
          rw [hn_sq]
          exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hfac_d (by norm_num)) hv_pow
            (by positivity) (by positivity)) le_rfl (by positivity) (by positivity)
      _ = _ := by ring
  calc Real.sqrt (Cslib.BitString.bernoulliAverage p fun ω ↦
          Matrix.trace (τ.subGraphMatrix n d p ω * (τ.subGraphMatrix n d p ω)ᵀ))
      ≤ Real.sqrt ((d.factorial : ℝ) * ((3 * (D_V : ℝ)) ^ E_sum * (3 * (D_V : ℝ)) ^ d) ^ 2 *
          ((Real.sqrt (n : ℝ)) ^ τ.v) ^ 2) := Real.sqrt_le_sqrt hfrob2
    _ = Real.sqrt (d.factorial : ℝ) * ((3 * (D_V : ℝ)) ^ E_sum * (3 * (D_V : ℝ)) ^ d) *
          (Real.sqrt (n : ℝ)) ^ τ.v := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
          Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)]

end Papers.arxiv_2111_09250

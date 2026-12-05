module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Attila Joó, "On the packing/covering
   conjecture of infinite matroids", arXiv:2103.14881, https://arxiv.org/abs/2103.14881, DOI:
   https://doi.org/10.1007/s11856-023-2595-4. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_14881.Defs
public import Papers.arxiv_2103_14881.OrientationPreds
import Papers.arxiv_2103_14881.MainTheorems

/-!
# Certificate Reduction and Indegree Demand Theorem (§7)

This module formalizes Theorem `\ref{t: indegree demand}` in Section 7 (*An application:
Degree-constrained orientations of infinite graphs*) of Attila Joó's paper *"On the
Packing/Covering Conjecture of Infinite Matroids"* (`arXiv:2103.14881`,
`main.tex` lines 1067–1151) from the countable matroid intersection
theorem (`hasIntersectionProperty_of_isFinitaryCofinitarySum`) for `IsFinitaryCofinitarySum`
matroids.

All declarations depend only on standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `exists_orientation_certificate_ne_zero_of_not_exists_above_aux`,
  `exists_orientation_certificate_of_not_exists_above_aux`: parametric reductions of Theorem
  `\ref{t: indegree demand}` (for arbitrary countable multigraphs `G` and arbitrary `o : V → ℤ`,
  without requiring `|o(v)| ≤ d(v)` or looplessness) to `HasIntersectionProperty` in
  `IsFinitaryCofinitarySum`.
- `exists_orientation_certificate_ne_zero_of_not_exists_above`,
  `exists_orientation_certificate_of_not_exists_above`: unconditional Theorem
  `\ref{t: indegree demand}` (`main.tex` lines 1088–1096) and its `o v ≠ 0` refinement.
-/

public section

open Set Function Matroid
open scoped Function

namespace Papers.arxiv_2103_14881

universe u v

/-! ### Matroid Helpers and Theorem `\ref{t: indegree demand}` Reduction -/

section CertificateReduction

private lemma mem_restrict_closure_of_isSeparator_indep {α : Type*} {M : Matroid α} {S I : Set α}
    {x : α} (hsep : M.IsSeparator S) (hI : M.Indep I) (hxS : x ∈ S) (hxcl : x ∈ M.closure I) :
    x ∈ (M ↾ S).closure (I ∩ S) := by
  by_cases hxI : x ∈ I
  · exact (M ↾ S).mem_closure_of_mem' ⟨hxI, hxS⟩ hxS
  · have hdep : M.Dep (insert x I) := (hI.mem_closure_iff_of_notMem hxI).mp hxcl
    have hnot_ind : ¬ M.Indep (insert x (I ∩ S)) := by
      intro hind
      apply hdep.not_indep
      rw [hsep.indep_iff, insert_inter_of_mem hxS]
      have hsdiff : insert x I \ S = I \ S := by
        ext z
        simp only [mem_sdiff, mem_insert_iff]
        exact ⟨fun ⟨hz, hzS⟩ ↦ ⟨hz.resolve_left (fun h ↦ hzS (h ▸ hxS)), hzS⟩,
          fun ⟨hz, hzS⟩ ↦ ⟨Or.inr hz, hzS⟩⟩
      rw [hsdiff]
      exact ⟨hind, hI.subset sdiff_subset⟩
    have hIS_ind : (M ↾ S).Indep (I ∩ S) :=
      restrict_indep_iff.mpr ⟨hI.subset inter_subset_left, inter_subset_right⟩
    have hxIS : x ∉ I ∩ S := fun h ↦ hxI h.1
    rw [hIS_ind.mem_closure_iff_of_notMem hxIS, dep_iff, restrict_ground_eq]
    refine ⟨fun hind ↦ hnot_ind hind.of_restrict, insert_subset hxS inter_subset_right⟩

private lemma unifOn_spanning_iff_of_le {α : Type*} {E S : Set α} {k : ℕ}
    (hk : (k : ℕ∞) ≤ E.encard) (hSE : S ⊆ E) :
    (unifOn E k).Spanning S ↔ (k : ℕ∞) ≤ S.encard := by
  rw [spanning_iff_exists_isBase_subset (by simpa using hSE)]
  constructor
  · rintro ⟨B, hB, hBS⟩
    rw [unifOn_isBase_iff_of_le hk] at hB
    exact hB.2.symm.trans_le (encard_mono hBS)
  · intro hkS
    obtain ⟨B, hBS, hBcard⟩ := exists_subset_encard_eq hkS
    exact ⟨B, (unifOn_isBase_iff_of_le hk).mpr ⟨hBS.trans hSE, hBcard⟩, hBS⟩

private lemma dual_unifOn_indep_iff_of_le {α : Type*} {E J : Set α} {k : ℕ}
    (hk : (k : ℕ∞) ≤ E.encard) :
    (unifOn E k)✶.Indep J ↔ J ⊆ E ∧ (k : ℕ∞) ≤ (E \ J).encard := by
  by_cases hJE : J ⊆ E
  · rw [← coindep_def, coindep_iff_compl_spanning (by simpa using hJE), unifOn_ground,
      unifOn_spanning_iff_of_le hk sdiff_subset, and_iff_right hJE]
  · refine iff_of_false (fun h ↦ hJE ?_) (fun h ↦ hJE h.1)
    simpa using h.subset_ground

private lemma dual_unifOn_isBase_iff_of_le {α : Type*} {E B : Set α} {k : ℕ}
    (hk : (k : ℕ∞) ≤ E.encard) :
    (unifOn E k)✶.IsBase B ↔ B ⊆ E ∧ (E \ B).encard = k := by
  by_cases hBE : B ⊆ E
  · rw [dual_isBase_iff (by simpa using hBE), unifOn_ground, unifOn_isBase_iff_of_le hk,
      and_iff_right sdiff_subset, and_iff_right hBE]
  · refine iff_of_false (fun h ↦ hBE ?_) (fun h ↦ hBE h.1)
    simpa using h.subset_ground

private lemma dual_unifOn_eq_loopyOn_of_le {α : Type*} {E : Set α} {k : ℕ}
    (hE : E.encard ≤ (k : ℕ∞)) : (unifOn E k)✶ = loopyOn E := by
  rw [unifOn_eq_freeOn hE, freeOn_dual_eq]

private lemma isBase_unifOn_of_mem_closure_sdiff {α : Type*} {E J : Set α} {k : ℕ} {a : α}
    (hJ : (unifOn E k).Indep J) (haE : a ∈ E) (haJ : a ∉ J)
    (hacl : a ∈ (unifOn E k).closure J) : (unifOn E k).IsBase J := by
  have hJE : J ⊆ E := hJ.subset_ground
  have hJk : J.encard ≤ k := (unifOn_indep_iff.mp hJ).2
  have hdep : (unifOn E k).Dep (insert a J) := (hJ.mem_closure_iff_of_notMem haJ).mp hacl
  have hnot_ind : ¬ (unifOn E k).Indep (insert a J) := hdep.not_indep
  rw [unifOn_indep_iff, not_and, not_le] at hnot_ind
  have hk_lt : (k : ℕ∞) < (insert a J).encard := hnot_ind (insert_subset haE hJE)
  rw [encard_insert_of_notMem haJ] at hk_lt
  have hk_le_J : (k : ℕ∞) ≤ J.encard := by
    by_contra! hlt
    have hne : J.encard ≠ ⊤ := ne_top_of_lt hlt
    lift J.encard to ℕ using hne with m
    norm_cast at hlt hk_lt
    omega
  have hJk_eq : J.encard = k := le_antisymm hJk hk_le_J
  have hk_le_E : (k : ℕ∞) ≤ E.encard := hJk_eq.symm.trans_le (encard_mono hJE)
  exact (unifOn_isBase_iff_of_le hk_le_E).mpr ⟨hJE, hJk_eq⟩

private lemma isBase_dual_unifOn_of_mem_closure_sdiff {α : Type*} {E J : Set α} {k : ℕ} {a : α}
    (hJ : (unifOn E k)✶.Indep J) (haE : a ∈ E) (haJ : a ∉ J)
    (hacl : a ∈ (unifOn E k)✶.closure J) : (unifOn E k)✶.IsBase J := by
  by_cases hEk : E.encard ≤ (k : ℕ∞)
  · rw [dual_unifOn_eq_loopyOn_of_le hEk] at hJ ⊢
    rw [loopyOn_indep_iff.mp hJ]
    exact loopyOn_isBase_iff.mpr rfl
  · have hkE : (k : ℕ∞) ≤ E.encard := le_of_not_ge hEk
    have hJ_spec := (dual_unifOn_indep_iff_of_le hkE).mp hJ
    have hdep : (unifOn E k)✶.Dep (insert a J) := (hJ.mem_closure_iff_of_notMem haJ).mp hacl
    have hnot_ind := hdep.not_indep
    rw [dual_unifOn_indep_iff_of_le hkE, not_and, not_le] at hnot_ind
    have hlt : (E \ insert a J).encard < (k : ℕ∞) := hnot_ind (insert_subset haE hJ_spec.1)
    have hcompl_eq : insert a (E \ insert a J) = E \ J := by
      ext z
      simp only [mem_insert_iff, mem_sdiff]
      constructor
      · rintro (rfl | ⟨hzE, hnz⟩)
        · exact ⟨haE, haJ⟩
        · exact ⟨hzE, fun hzJ ↦ hnz (Or.inr hzJ)⟩
      · rintro ⟨hzE, hzJ⟩
        by_cases hza : z = a
        · exact Or.inl hza
        · refine Or.inr ⟨hzE, ?_⟩
          rintro (rfl | h)
          · exact hza rfl
          · exact hzJ h
    have hnot_mem : a ∉ E \ insert a J := fun h ↦ h.2 (mem_insert a J)
    have hcard_eq : (E \ J).encard = (E \ insert a J).encard + 1 := by
      rw [← hcompl_eq, encard_insert_of_notMem hnot_mem]
    have hle_k : (E \ J).encard ≤ (k : ℕ∞) := by
      rw [hcard_eq]
      exact Order.add_one_le_of_lt hlt
    exact (dual_unifOn_isBase_iff_of_le hkE).mpr ⟨hJ_spec.1, le_antisymm hle_k hJ_spec.2⟩

private lemma notMem_closure_empty_unifOn_one {α : Type*} {E : Set α} {a : α} (ha : a ∈ E) :
    a ∉ (unifOn E 1).closure ∅ := by
  intro hacl
  have hemp : (unifOn E 1).Indep ∅ := (unifOn E 1).empty_indep
  have ha_not : a ∉ (∅ : Set α) := notMem_empty a
  have hdep := (hemp.mem_closure_iff_of_notMem ha_not).mp hacl
  apply hdep.not_indep
  rw [insert_empty_eq, unifOn_indep_iff, singleton_subset_iff, encard_singleton]
  exact ⟨ha, le_rfl⟩

/-- Stronger certificate reduction for Theorem `\ref{t: indegree demand}`: for an arbitrary
countable multigraph `G` and arbitrary `o : G.vertexSet → ℤ`, if no orientation is above `o`,
then the `IsFinitaryCofinitarySum` intersection property yields a certificate `(V', D)` with
`o v ≠ 0` for every `v ∈ V'`. -/
theorem exists_orientation_certificate_ne_zero_of_not_exists_above_aux
    {V : Type u} {E : Type v} (G : Graph V E) [Countable G.edgeSet] (o : G.vertexSet → ℤ)
    (hIP : ∀ (M N : Matroid ({e : G.edgeSet // ∀ x : V, ¬ G.IsLoopAt e.1 x} × Bool)),
      IsFinitaryCofinitarySum M → IsFinitaryCofinitarySum N →
      M.E = N.E → M.E.Countable → M.HasIntersectionProperty N)
    (hno : ¬ ∃ D : G.Orientation, IsAbove o D) :
    ∃ (V' : Set G.vertexSet) (D : G.Orientation),
      (∀ v ∈ V', o v ≠ 0) ∧
      (∀ v ∈ V', IsBelowAt o D v) ∧
      (∃ v ∈ V', IsStrictlyBelowAt o D v) ∧
      (∀ e : G.edgeSet, D.tail e ∈ V' → D.head e ∈ V') := by
  classical
  let incEdgesAt : G.vertexSet → Set G.edgeSet := fun v ↦ {e : G.edgeSet | G.Inc e.1 v.1}
  let loopsAt : G.vertexSet → Set G.edgeSet := fun v ↦ {e : G.edgeSet | G.IsLoopAt e.1 v.1}
  let o₀ : G.Orientation := Graph.Orientation.ofEdgeEnds G
  by_cases hover : ∃ v : G.vertexSet, 0 ≤ o v ∧ (incEdgesAt v).encard < ((o v).toNat : ℕ∞)
  · obtain ⟨v, hv0, hvlt⟩ := hover
    have hpos_nat : 0 < (o v).toNat := by
      by_contra h0
      have h0' : (o v).toNat = 0 := by omega
      simp [h0'] at hvlt
    have hvne : o v ≠ 0 := by omega
    let headFn : G.edgeSet → G.vertexSet := fun e ↦ if G.Inc e.1 v.1 then v else o₀.head e
    have hheadFn : ∀ e : G.edgeSet, G.Inc e.1 (headFn e).1 := fun e ↦ by
      dsimp only [headFn]
      split_ifs with hinc
      · exact hinc
      · exact o₀.head_inc e
    let D : G.Orientation := Graph.Orientation.ofHead headFn hheadFn
    have hstrict_v : IsStrictlyBelowAt o D v := by
      rw [isStrictlyBelowAt_def, isStrictlyAboveAt_def]
      refine ⟨fun hneg0 ↦ ?_, fun _ ↦ ?_⟩
      · simp only [Pi.neg_apply] at hneg0
        omega
      · simp only [Pi.neg_apply, neg_neg]
        have hsub : nonIngoingEdges D.reverse v ⊆ incEdgesAt v :=
          nonIngoingEdges_subset_inc D.reverse v
        exact (encard_mono hsub).trans_lt hvlt
    refine ⟨{v}, D, ?_, ?_, ⟨v, mem_singleton v, hstrict_v⟩, ?_⟩
    · rintro w rfl
      exact hvne
    · rintro w rfl
      exact hstrict_v.isBelowAt
    · intro e htail
      rw [mem_singleton_iff] at htail ⊢
      have hinc : G.Inc e.1 v.1 := htail ▸ D.tail_inc e
      simp [D, headFn, hinc]
  · push Not at hover
    let NL := {e : G.edgeSet // ∀ x : V, ¬ G.IsLoopAt e.1 x}
    let A := NL × Bool
    let arcHead : A → G.vertexSet
      | (e, false) => o₀.tail e.1
      | (e, true) => o₀.head e.1
    have harc_ne : ∀ e : NL, arcHead (e, false) ≠ arcHead (e, true) := by
      intro e heq
      have hloop := (o₀.tail_eq_head_iff_isLoopAt e.1).mp heq
      exact e.2 (o₀.tail e.1).1 hloop
    have harc_inc : ∀ a : A, G.Inc a.1.1.1 (arcHead a).1 := by
      rintro ⟨e, (_ | _)⟩
      · exact o₀.tail_inc e.1
      · exact o₀.head_inc e.1
    let δplus : G.vertexSet → Set A := fun v ↦ {a : A | arcHead a = v}
    have hδ_encard : ∀ v : G.vertexSet, (δplus v).encard = (incEdgesAt v \ loopsAt v).encard := by
      intro v
      have hbij : ∃ f : δplus v → ↥(incEdgesAt v \ loopsAt v), Function.Bijective f := by
        let f : δplus v → ↥(incEdgesAt v \ loopsAt v) := fun ⟨⟨e, b⟩, hb⟩ ↦
          ⟨e.1, ⟨hb ▸ harc_inc ⟨e, b⟩, fun hloop ↦ e.2 v.1 hloop⟩⟩
        refine ⟨f, ?_, ?_⟩
        · rintro ⟨⟨e₁, b₁⟩, h1⟩ ⟨⟨e₂, b₂⟩, h2⟩ heq
          dsimp only [f] at heq
          have he : e₁ = e₂ :=
            Subtype.ext (congrArg (Subtype.val : ↥(incEdgesAt v \ loopsAt v) → G.edgeSet) heq)
          subst he
          have hb : b₁ = b₂ := by
            rcases b₁ with _ | _ <;> rcases b₂ with _ | _
            · rfl
            · exact False.elim (harc_ne e₁ (h1.trans h2.symm))
            · exact False.elim (harc_ne e₁ (h2.trans h1.symm))
            · rfl
          subst hb
          rfl
        · rintro ⟨e, ⟨hinc, hnloop⟩⟩
          have heNL : ∀ x : V, ¬ G.IsLoopAt e.1 x := fun x hloop ↦ by
            have hxv : v.1 = x := (hinc.eq_or_eq_of_isLink hloop).elim id id
            rw [← hxv] at hloop
            exact hnloop hloop
          rcases hinc.eq_or_eq_of_isLink (o₀.isLink e) with htail | hhead
          · refine ⟨⟨(⟨e, heNL⟩, false), Subtype.ext htail.symm⟩, rfl⟩
          · refine ⟨⟨(⟨e, heNL⟩, true), Subtype.ext hhead.symm⟩, rfl⟩
      obtain ⟨f, hbij⟩ := hbij
      rw [← ENat.card_coe_set_eq, ← ENat.card_coe_set_eq]
      exact ENat.card_congr (Equiv.ofBijective f hbij)
    have hinc_split : ∀ v : G.vertexSet,
        (δplus v).encard + (loopsAt v).encard = (incEdgesAt v).encard := by
      intro v
      have hsub : loopsAt v ⊆ incEdgesAt v := fun _ he ↦ he.inc_left
      rw [hδ_encard v, Set.encard_sdiff_add_encard_of_subset hsub]
    let o' : G.vertexSet → ℤ := fun v ↦
      if 0 ≤ o v then
        if ((o v).toNat : ℕ∞) ≤ (loopsAt v).encard then 0
        else (((o v).toNat - (loopsAt v).encard.toNat : ℕ) : ℤ)
      else o v
    have ho'_le_δ : ∀ v : G.vertexSet, 0 ≤ o' v → ((o' v).toNat : ℕ∞) ≤ (δplus v).encard := by
      intro v hv
      dsimp only [o']
      split_ifs with h0 hle
      · simp
      · have hlt : (loopsAt v).encard < ((o v).toNat : ℕ∞) := not_le.mp hle
        have hne_top : (loopsAt v).encard ≠ ⊤ := ne_top_of_lt hlt
        have hcast : ((loopsAt v).encard.toNat : ℕ∞) = (loopsAt v).encard :=
          ENat.natCast_toNat hne_top
        have hnat_lt : (loopsAt v).encard.toNat < (o v).toNat := by
          rw [← ENat.natCast_lt_natCast, hcast]
          exact hlt
        rw [Int.toNat_natCast]
        have hsum : ((o v).toNat - (loopsAt v).encard.toNat : ℕ∞) + (loopsAt v).encard ≤
            (δplus v).encard + (loopsAt v).encard := by
          calc
            (((o v).toNat - (loopsAt v).encard.toNat : ℕ) : ℕ∞) + (loopsAt v).encard
              = (((o v).toNat - (loopsAt v).encard.toNat : ℕ) : ℕ∞) +
                  ((loopsAt v).encard.toNat : ℕ∞) := by rw [hcast]
            _ = (((o v).toNat - (loopsAt v).encard.toNat +
                  (loopsAt v).encard.toNat : ℕ) : ℕ∞) := by rw [Nat.cast_add]
            _ = ((o v).toNat : ℕ∞) := by rw [Nat.sub_add_cancel hnat_lt.le]
            _ ≤ (incEdgesAt v).encard := hover v h0
            _ = (δplus v).encard + (loopsAt v).encard := (hinc_split v).symm
        exact (ENat.add_le_add_iff_right hne_top).mp hsum
      · exact False.elim (by dsimp only [o'] at hv; split_ifs at hv; omega)
    let Mv : G.vertexSet → Matroid A := fun v ↦
      if 0 ≤ o' v then unifOn (δplus v) (o' v).toNat
      else (unifOn (δplus v) (-o' v).toNat)✶
    have hMv_ground : ∀ v : G.vertexSet, (Mv v).E = δplus v := fun v ↦ by
      dsimp only [Mv]
      split_ifs <;> simp
    have hdjM : Pairwise (Disjoint on fun v ↦ (Mv v).E) := by
      intro v₁ v₂ hne
      rw [Function.onFun, hMv_ground, hMv_ground, disjoint_left]
      intro a h1 h2
      exact hne (h1.symm.trans h2)
    let M : Matroid A := Matroid.disjointSigma Mv hdjM
    have hM_sum : IsFinitaryCofinitarySum M := by
      refine isFinitaryCofinitarySum_disjointSigma Mv hdjM fun v ↦ ?_
      dsimp only [Mv]
      split_ifs
      · exact IsFinitaryCofinitarySum.of_finitary
      · exact IsFinitaryCofinitarySum.of_cofinitary
    have hM_ground : M.E = Set.univ := by
      rw [Matroid.disjointSigma_ground_eq]
      ext a
      simp only [hMv_ground, mem_iUnion, mem_univ, iff_true]
      exact ⟨arcHead a, rfl⟩
    let Ne : NL → Matroid A := fun e ↦ unifOn {(e, false), (e, true)} 1
    have hNe_ground : ∀ e : NL, (Ne e).E = {(e, false), (e, true)} := fun _ ↦ rfl
    have hdjN : Pairwise (Disjoint on fun e ↦ (Ne e).E) := by
      intro e₁ e₂ hne
      rw [Function.onFun, hNe_ground, hNe_ground, disjoint_left]
      rintro a (rfl | rfl) (h | h) <;> exact hne (Prod.ext_iff.mp h).1
    let N : Matroid A := Matroid.disjointSigma Ne hdjN
    have hN_sum : IsFinitaryCofinitarySum N :=
      isFinitaryCofinitarySum_disjointSigma Ne hdjN fun _ ↦ IsFinitaryCofinitarySum.of_finitary
    have hN_ground : N.E = Set.univ := by
      rw [Matroid.disjointSigma_ground_eq]
      ext ⟨e, b⟩
      simp only [hNe_ground, mem_iUnion, mem_univ, iff_true]
      cases b
      · exact ⟨e, Or.inl rfl⟩
      · exact ⟨e, Or.inr rfl⟩
    have hMN : M.E = N.E := hM_ground.trans hN_ground.symm
    have hcntA : M.E.Countable := hM_ground ▸ Set.to_countable _
    obtain ⟨_, I, A_M, A_N, hIM, hIN, hdj_AMN, hunion, hclM, hclN⟩ :=
      hIP M N hM_sum hN_sum hMN hcntA
    let I_M := I ∩ A_M
    let I_N := I ∩ A_N
    have hAM_compl : A_M = A_Nᶜ := by
      ext a
      have ha : a ∈ A_M ∪ A_N := by rw [hunion, hM_ground]; trivial
      exact ⟨fun haM haN ↦ hdj_AMN.notMem_of_mem_left haM haN, fun haN ↦ ha.resolve_right haN⟩
    have hpair_le_one : ∀ e : NL, ¬ ((e, false) ∈ I ∧ (e, true) ∈ I) := by
      intro e ⟨hf, ht⟩
      have hNe_ind : (Ne e).Indep (I ∩ (Ne e).E) := by
        rw [← Matroid.disjointSigma_restrict_eq Ne hdjN e]
        exact restrict_indep_iff.mpr ⟨hIN.subset inter_subset_left, inter_subset_right⟩
      rw [hNe_ground] at hNe_ind
      have h2 : ({(e, false), (e, true)} : Set A) ⊆ I ∩ {(e, false), (e, true)} := by
        rintro a (rfl | rfl)
        · exact ⟨hf, Or.inl rfl⟩
        · exact ⟨ht, Or.inr rfl⟩
      have hcard := (encard_mono h2).trans (unifOn_indep_iff.mp hNe_ind).2
      rw [encard_pair (by intro h; cases h)] at hcard
      exact absurd hcard (by decide)
    let headD : G.edgeSet → G.vertexSet := fun e ↦
      if he : ∀ x : V, ¬ G.IsLoopAt e.1 x then
        if (⟨e, he⟩, true) ∈ I then o₀.head e else o₀.tail e
      else o₀.head e
    have hheadD : ∀ e : G.edgeSet, G.Inc e.1 (headD e).1 := by
      intro e
      dsimp only [headD]
      split_ifs
      · exact o₀.head_inc e
      · exact o₀.tail_inc e
      · exact o₀.head_inc e
    let D : G.Orientation := Graph.Orientation.ofHead headD hheadD
    have hD_head_of_mem : ∀ (v : G.vertexSet) (a : A), a ∈ δplus v → a ∈ I → D.head a.1.1 = v := by
      intro v ⟨e, b⟩ haδ haI
      have hhead_val : D.head e.1 = headD e.1 := Graph.Orientation.ofHead_head headD hheadD e.1
      rw [hhead_val]
      dsimp only [headD]
      split_ifs with he ht
      · rcases b with _ | _
        · exact absurd ⟨haI, ht⟩ (hpair_le_one e)
        · exact haδ
      · rcases b with _ | _
        · exact haδ
        · exact absurd haI ht
      · exact absurd e.2 he
    let V'' : Set G.vertexSet := {v | (Mv v).IsBase (I_M ∩ δplus v)}
    let V' : Set G.vertexSet := V''ᶜ
    have hM_ind_v : ∀ v : G.vertexSet, (Mv v).Indep (I ∩ δplus v) := fun v ↦ by
      rw [← Matroid.disjointSigma_restrict_eq Mv hdjM v, hMv_ground v]
      exact restrict_indep_iff.mpr ⟨hIM.subset inter_subset_left, inter_subset_right⟩
    have hMv_cl_base : ∀ (v : G.vertexSet) {a : A},
        a ∈ δplus v → a ∉ I_M → a ∈ M.closure I_M → v ∈ V'' := by
      intro v a haδ haIM hacl
      have hsep := Matroid.disjointSigma_isSeparator Mv hdjM v
      rw [hMv_ground v] at hsep
      have ha_res : a ∈ (M ↾ δplus v).closure (I_M ∩ δplus v) :=
        mem_restrict_closure_of_isSeparator_indep hsep (hIM.subset inter_subset_left) haδ hacl
      rw [← hMv_ground v, Matroid.disjointSigma_restrict_eq Mv hdjM v, hMv_ground v] at ha_res
      have hIMv_ind : (Mv v).Indep (I_M ∩ δplus v) :=
        (hM_ind_v v).subset (inter_subset_inter_left _ inter_subset_left)
      have ha_not : a ∉ I_M ∩ δplus v := fun h ↦ haIM h.1
      change (Mv v).IsBase (I_M ∩ δplus v)
      by_cases h0 : 0 ≤ o' v
      · simp only [Mv, h0, ↓reduceIte] at hIMv_ind ha_res ⊢
        exact isBase_unifOn_of_mem_closure_sdiff hIMv_ind haδ ha_not ha_res
      · simp only [Mv, h0, ↓reduceIte] at hIMv_ind ha_res ⊢
        exact isBase_dual_unifOn_of_mem_closure_sdiff hIMv_ind haδ ha_not ha_res
    have hV'_ne_zero_o' : ∀ v ∈ V', o' v ≠ 0 := by
      intro v hv ho'0
      apply hv
      change (Mv v).IsBase (I_M ∩ δplus v)
      have h0 : 0 ≤ o' v := by omega
      have hk0 : (o' v).toNat = 0 := by omega
      have hIMv_ind : (loopyOn (δplus v)).Indep (I_M ∩ δplus v) := by
        have h : (Mv v).Indep (I_M ∩ δplus v) :=
          (hM_ind_v v).subset (inter_subset_inter_left _ inter_subset_left)
        simp only [Mv, h0, ↓reduceIte, hk0, unifOn_zero] at h
        exact h
      simp only [Mv, h0, ↓reduceIte, hk0, unifOn_zero]
      rw [loopyOn_indep_iff.mp hIMv_ind]
      exact loopyOn_isBase_iff.mpr rfl
    have hV'_ne_zero : ∀ v ∈ V', o v ≠ 0 := by
      intro v hv h0
      apply hV'_ne_zero_o' v hv
      simp [o', h0]
    have hV'_neg_le : ∀ v ∈ V', o v < 0 → ((-o v).toNat : ℕ∞) ≤ (δplus v).encard := by
      intro v hv hneg
      by_contra! hgt
      apply hv
      change (Mv v).IsBase (I_M ∩ δplus v)
      have hnot_le : ¬ (0 ≤ o v) := not_le_of_gt hneg
      have ho'v : o' v = o v := by dsimp only [o']; simp only [hnot_le, ↓reduceIte]
      have hnot0 : ¬ (0 ≤ o' v) := by omega
      have hneg_nat : (-o' v).toNat = (-o v).toNat := by simp [ho'v]
      have hEq : Mv v = loopyOn (δplus v) := by
        simp only [Mv, hnot0, ↓reduceIte, hneg_nat]
        exact dual_unifOn_eq_loopyOn_of_le hgt.le
      rw [hEq]
      have hIMv_ind : (loopyOn (δplus v)).Indep (I_M ∩ δplus v) := by
        rw [← hEq]
        exact (hM_ind_v v).subset (inter_subset_inter_left _ inter_subset_left)
      rw [loopyOn_indep_iff.mp hIMv_ind]
      exact loopyOn_isBase_iff.mpr rfl
    have hnotMem_clN_of_empty : ∀ (e : NL) (b : Bool),
        (e, false) ∉ I_N → (e, true) ∉ I_N → (e, b) ∉ N.closure I_N := by
      intro e b hf ht hcl
      have hsep := Matroid.disjointSigma_isSeparator Ne hdjN e
      rw [hNe_ground e] at hsep
      have ha_res := mem_restrict_closure_of_isSeparator_indep hsep
        (hIN.subset inter_subset_left) (by cases b <;> simp) hcl
      rw [← hNe_ground e, Matroid.disjointSigma_restrict_eq Ne hdjN e, hNe_ground e] at ha_res
      have hemp : I_N ∩ {(e, false), (e, true)} = ∅ := by
        ext ⟨e', b'⟩
        simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff, mem_empty_iff_false,
          iff_false, not_and]
        rintro hIN' (heq | heq) <;> cases heq
        · exact hf hIN'
        · exact ht hIN'
      rw [hemp] at ha_res
      exact notMem_closure_empty_unifOn_one (by cases b <;> simp) ha_res
    have hNL_inc_I : ∀ {v : G.vertexSet} {e : NL},
        v ∈ V' → G.Inc e.1.1 v.1 → (e, false) ∈ I ∨ (e, true) ∈ I := by
      intro v e hv hinc
      by_contra! hnot
      have hfalse_AM : (e, false) ∈ A_M := by
        rw [hAM_compl, mem_compl_iff]
        intro haN
        exact hnotMem_clN_of_empty e false (fun h ↦ hnot.1 h.1) (fun h ↦ hnot.2 h.1) (hclN haN)
      have htrue_AM : (e, true) ∈ A_M := by
        rw [hAM_compl, mem_compl_iff]
        intro haN
        exact hnotMem_clN_of_empty e true (fun h ↦ hnot.1 h.1) (fun h ↦ hnot.2 h.1) (hclN haN)
      rcases hinc.eq_or_eq_of_isLink (o₀.isLink e.1) with htail | hhead
      · have haδ : (e, false) ∈ δplus v := Subtype.ext htail.symm
        exact hv (hMv_cl_base v haδ (fun h ↦ hnot.1 h.1) (hclM hfalse_AM))
      · have haδ : (e, true) ∈ δplus v := Subtype.ext hhead.symm
        exact hv (hMv_cl_base v haδ (fun h ↦ hnot.2 h.1) (hclM htrue_AM))
    have hD_iff_mem_I : ∀ {v : G.vertexSet} {a : A},
        v ∈ V' → a ∈ δplus v → (D.head a.1.1 = v ↔ a ∈ I) := by
      intro v ⟨e, b⟩ hv haδ
      refine ⟨fun hhead ↦ ?_, hD_head_of_mem v (e, b) haδ⟩
      have hinc : G.Inc e.1.1 v.1 := haδ ▸ harc_inc (e, b)
      rcases hNL_inc_I hv hinc with hf | ht
      · rcases b with _ | _
        · exact hf
        · have haδ' : arcHead (e, true) = v := haδ
          have hne : v ≠ arcHead (e, false) := fun h ↦ harc_ne e (haδ'.trans h).symm
          have htail := hD_head_of_mem (arcHead (e, false)) (e, false) rfl hf
          exact False.elim (hne (hhead.symm.trans htail))
      · rcases b with _ | _
        · have haδ' : arcHead (e, false) = v := haδ
          have hne : v ≠ arcHead (e, true) := fun h ↦ harc_ne e (haδ'.trans h)
          have hhead' := hD_head_of_mem (arcHead (e, true)) (e, true) rfl ht
          exact False.elim (hne (hhead.symm.trans hhead'))
        · exact ht
    have hex_arc : ∀ {v : G.vertexSet} {e : G.edgeSet},
        G.Inc e.1 v.1 → ¬ G.IsLoopAt e.1 v.1 → ∃ a : A, a ∈ δplus v ∧ a.1.1 = e := by
      intro v e hinc hnloop
      have heNL : ∀ x : V, ¬ G.IsLoopAt e.1 x := fun x hloop ↦ by
        have hxv : v.1 = x := (hinc.eq_or_eq_of_isLink hloop).elim id id
        rw [← hxv] at hloop
        exact hnloop hloop
      rcases hinc.eq_or_eq_of_isLink (o₀.isLink e) with htail | hhead
      · exact ⟨(⟨e, heNL⟩, false), Subtype.ext htail.symm, rfl⟩
      · exact ⟨(⟨e, heNL⟩, true), Subtype.ext hhead.symm, rfl⟩
    have hV'_below : ∀ v ∈ V', IsBelowAt o D v := by
      intro v hv
      rw [isBelowAt_def, isAboveAt_def]
      refine ⟨fun hneg0 ↦ ?_, fun hpos0 ↦ ?_⟩
      · have hneg : o v < 0 := lt_of_le_of_ne (by simp only [Pi.neg_apply] at hneg0; omega)
          (hV'_ne_zero v hv)
        have ho' : o' v = o v := by
          dsimp only [o']
          exact ite_eq_right (not_le_of_gt hneg)
        have hnot0 : ¬ (0 ≤ o' v) := by
          rw [ho']
          exact not_le_of_gt hneg
        have hneg_eq : (-o' v).toNat = (-o v).toNat := by rw [ho']
        have hind := hM_ind_v v
        simp only [Mv, hnot0, ↓reduceIte, hneg_eq] at hind
        have hle_dual :=
          (dual_unifOn_indep_iff_of_le (hV'_neg_le v hv hneg)).mp hind |>.2
        let f : ↥(δplus v \ (I ∩ δplus v)) → ↥(ingoingEdges D.reverse v) := fun ⟨a, haδ, haI⟩ ↦
          ⟨a.1.1, by
            rw [mem_ingoingEdges_iff, D.reverse_head]
            have hnotI : a ∉ I := fun h ↦ haI ⟨h, haδ⟩
            have hne_head : D.head a.1.1 ≠ v := (hD_iff_mem_I hv haδ).not.mpr hnotI
            have hinc : G.Inc a.1.1.1 v.1 := haδ ▸ harc_inc a
            exact Subtype.ext ((hinc.eq_or_eq_of_isLink (D.isLink a.1.1)).resolve_right
              (fun h ↦ hne_head (Subtype.ext h.symm))).symm⟩
        have hinj : Function.Injective f := by
          rintro ⟨⟨e₁, b₁⟩, h1δ, _⟩ ⟨⟨e₂, b₂⟩, h2δ, _⟩ heq
          dsimp only [f] at heq
          have he : e₁ = e₂ :=
            Subtype.ext (congrArg (Subtype.val : ↥(ingoingEdges D.reverse v) → G.edgeSet) heq)
          subst he
          rcases b₁ with _ | _ <;> rcases b₂ with _ | _
          · rfl
          · exact False.elim (harc_ne e₁ (h1δ.trans h2δ.symm))
          · exact False.elim (harc_ne e₁ (h2δ.trans h1δ.symm))
          · rfl
        have hcard_le : (δplus v \ (I ∩ δplus v)).encard ≤ (ingoingEdges D.reverse v).encard := by
          rw [← ENat.card_coe_set_eq, ← ENat.card_coe_set_eq]
          exact ENat.card_le_card_of_injective hinj
        have hnat_eq : ((-o) v).toNat = (-o v).toNat := rfl
        rw [hnat_eq]
        exact hle_dual.trans hcard_le
      · have hpos : 0 ≤ o v := by simp only [Pi.neg_apply] at hpos0; omega
        have ho'_ge0 : 0 ≤ o' v := by
          dsimp only [o']
          simp only [hpos, ↓reduceIte]
          split_ifs <;> omega
        have ho'_le : (o' v).toNat ≤ (o v).toNat := by
          dsimp only [o']
          simp only [hpos, ↓reduceIte]
          split_ifs <;> omega
        have hind := hM_ind_v v
        simp only [Mv, ho'_ge0, ↓reduceIte] at hind
        have hle_ind := (unifOn_indep_iff.mp hind).2
        have hchoose : ∀ e : ↥(nonIngoingEdges D.reverse v),
            ∃ a : A, a ∈ I ∩ δplus v ∧ a.1.1 = e.1 := by
          rintro ⟨e, he⟩
          rw [nonIngoingEdges_reverse_eq_sdiff, mem_sdiff, mem_ingoingEdges_iff,
            mem_ofPred_eq] at he
          obtain ⟨a, haδ, hae⟩ := hex_arc (he.1 ▸ D.head_inc e) he.2
          have haI : a ∈ I := (hD_iff_mem_I hv haδ).mp (hae ▸ he.1)
          exact ⟨a, ⟨haI, haδ⟩, hae⟩
        let f : ↥(nonIngoingEdges D.reverse v) → ↥(I ∩ δplus v) := fun e ↦
          ⟨(hchoose e).choose, (hchoose e).choose_spec.1⟩
        have hinj : Function.Injective f := by
          intro e₁ e₂ heq
          have h1 := (hchoose e₁).choose_spec.2
          have h2 := (hchoose e₂).choose_spec.2
          have hval : (hchoose e₁).choose = (hchoose e₂).choose := congrArg Subtype.val heq
          exact Subtype.ext (h1.symm.trans (congrArg (fun a : A ↦ a.1.1) hval |>.trans h2))
        have hcard_le : (nonIngoingEdges D.reverse v).encard ≤ (I ∩ δplus v).encard := by
          rw [← ENat.card_coe_set_eq, ← ENat.card_coe_set_eq]
          exact ENat.card_le_card_of_injective hinj
        simp only [Pi.neg_apply, neg_neg]
        exact hcard_le.trans (hle_ind.trans (Nat.cast_le.mpr ho'_le))
    have hor : ∀ e : G.edgeSet, D.tail e ∈ V' → D.head e ∈ V' := by
      intro e htail hhead_not
      set v := D.tail e
      set w := D.head e
      have hw : w ∈ V'' := hhead_not
      have hvw : v ≠ w := fun heq ↦ htail (heq ▸ hw)
      have heNL : ∀ x : V, ¬ G.IsLoopAt e.1 x := fun x hloop ↦ by
        let x' : G.vertexSet := ⟨x, hloop.left_mem⟩
        have h := loop_implies_head_eq D (v := x') hloop
        exact hvw (h.2.trans h.1.symm)
      let e' : NL := ⟨e, heNL⟩
      have horI := hNL_inc_I (e := e') htail (D.tail_inc e)
      let a_w : A := if o₀.head e = w then (e', true) else (e', false)
      let a_v : A := if o₀.head e = w then (e', false) else (e', true)
      have haw_δ : a_w ∈ δplus w := by
        rcases o₀.tail_eq_and_head_eq_or_tail_eq_and_head_eq D e with ⟨_, hh⟩ | ⟨ht, hh⟩
        · have hh' : o₀.head e = w := hh
          dsimp only [a_w]
          rw [ite_eq_left hh']
          exact hh'
        · have hne : o₀.head e ≠ w := fun h ↦ hvw (hh.symm.trans h)
          dsimp only [a_w]
          rw [ite_eq_right hne]
          exact ht
      have hav_δ : a_v ∈ δplus v := by
        rcases o₀.tail_eq_and_head_eq_or_tail_eq_and_head_eq D e with ⟨ht, hh⟩ | ⟨_, hh⟩
        · have hh' : o₀.head e = w := hh
          dsimp only [a_v]
          rw [ite_eq_left hh']
          exact ht
        · have hne : o₀.head e ≠ w := fun h ↦ hvw (hh.symm.trans h)
          dsimp only [a_v]
          rw [ite_eq_right hne]
          exact hh
      have hav_notI : a_v ∉ I := by
        intro havI
        have ha_v_edge : a_v.1.1 = e := by
          dsimp only [a_v]
          split_ifs <;> rfl
        have h1 := hD_head_of_mem v a_v hav_δ havI
        rw [ha_v_edge] at h1
        exact hvw h1.symm
      have haw_I : a_w ∈ I := by
        dsimp only [a_w, a_v] at *
        split_ifs at hav_notI ⊢
        · exact horI.resolve_left hav_notI
        · exact horI.resolve_right hav_notI
      have hw_base : (Mv w).IsBase (I_M ∩ δplus w) := hw
      have hIMw_eq : I_M ∩ δplus w = I ∩ δplus w :=
        Matroid.IsBase.eq_of_subset_indep hw_base (hM_ind_v w)
          (inter_subset_inter_left _ inter_subset_left)
      have haw_IM : a_w ∈ I_M := by
        have hmem : a_w ∈ I ∩ δplus w := ⟨haw_I, haw_δ⟩
        rw [← hIMw_eq] at hmem
        exact hmem.1
      have haw_notIN : a_w ∉ I_N := fun h ↦ hdj_AMN.notMem_of_mem_left haw_IM.2 h.2
      have hav_notIN : a_v ∉ I_N := fun h ↦ hav_notI h.1
      have hpair_notIN : (e', false) ∉ I_N ∧ (e', true) ∉ I_N := by
        dsimp only [a_w, a_v] at haw_notIN hav_notIN
        split_ifs at haw_notIN hav_notIN
        · exact ⟨hav_notIN, haw_notIN⟩
        · exact ⟨haw_notIN, hav_notIN⟩
      have hav_notclN : a_v ∉ N.closure I_N := by
        rcases h_av : a_v with ⟨e'', b''⟩
        have he'' : e'' = e' := by
          dsimp only [a_v] at h_av
          split_ifs at h_av <;> exact (Prod.ext_iff.mp h_av).1.symm
        have hnot : (e'', false) ∉ I_N ∧ (e'', true) ∉ I_N := by
          rw [he'']
          exact hpair_notIN
        exact hnotMem_clN_of_empty e'' b'' hnot.1 hnot.2
      have hav_AM : a_v ∈ A_M := by
        rw [hAM_compl, mem_compl_iff]
        intro havAN
        exact hav_notclN (hclN havAN)
      have hav_notIM : a_v ∉ I_M := fun h ↦ hav_notI h.1
      exact htail (hMv_cl_base v hav_δ hav_notIM (hclM hav_AM))
    have hV''_above : ∀ w ∈ V'', IsAboveAt o D w := by
      intro w hw
      have hw_base : (Mv w).IsBase (I_M ∩ δplus w) := hw
      rw [isAboveAt_def]
      refine ⟨fun hw0 ↦ ?_, fun hwneg ↦ ?_⟩
      · by_cases hle_loops : ((o w).toNat : ℕ∞) ≤ (loopsAt w).encard
        · have hsub : loopsAt w ⊆ ingoingEdges D w :=
            fun _ he ↦ mem_ingoingEdges_iff.mpr (loop_implies_head_eq D he).1
          exact hle_loops.trans (encard_mono hsub)
        · have hlt : (loopsAt w).encard < ((o w).toNat : ℕ∞) := not_le.mp hle_loops
          have hne_top : (loopsAt w).encard ≠ ⊤ := ne_top_of_lt hlt
          have hcast : ((loopsAt w).encard.toNat : ℕ∞) = (loopsAt w).encard :=
            ENat.natCast_toNat hne_top
          have hnat_lt : (loopsAt w).encard.toNat < (o w).toNat := by
            rw [← ENat.natCast_lt_natCast, hcast]
            exact hlt
          have ho'w_ge0 : 0 ≤ o' w := by
            dsimp only [o']
            simp only [hw0, ↓reduceIte, hle_loops, Int.natCast_nonneg]
          have ho'w_toNat : (o' w).toNat = (o w).toNat - (loopsAt w).encard.toNat := by
            dsimp only [o']
            simp only [hw0, ↓reduceIte, hle_loops, Int.toNat_natCast]
          simp only [Mv, ho'w_ge0, ↓reduceIte] at hw_base
          have hcard_eq :=
            (unifOn_isBase_iff_of_le (ho'_le_δ w ho'w_ge0)).mp hw_base |>.2
          let f : ↥(I_M ∩ δplus w) → ↥(ingoingEdges D w \ loopsAt w) := fun x ↦
            ⟨x.1.1.1, mem_ingoingEdges_iff.mpr (hD_head_of_mem w x.1 x.2.2 x.2.1.1),
              fun hloop ↦ x.1.1.2 w.1 hloop⟩
          have hinj : Function.Injective f := by
            rintro ⟨⟨e₁, b₁⟩, _, h1δ⟩ ⟨⟨e₂, b₂⟩, _, h2δ⟩ heq
            dsimp only [f] at heq
            have he : e₁ = e₂ :=
              Subtype.ext (congrArg (Subtype.val : ↥(ingoingEdges D w \ loopsAt w) → G.edgeSet) heq)
            subst he
            rcases b₁ with _ | _ <;> rcases b₂ with _ | _
            · rfl
            · exact False.elim (harc_ne e₁ (h1δ.trans h2δ.symm))
            · exact False.elim (harc_ne e₁ (h2δ.trans h1δ.symm))
            · rfl
          have hle_diff : ((o' w).toNat : ℕ∞) ≤ (ingoingEdges D w \ loopsAt w).encard := by
            rw [← hcard_eq, ← ENat.card_coe_set_eq, ← ENat.card_coe_set_eq]
            exact ENat.card_le_card_of_injective hinj
          have hloops_sub : loopsAt w ⊆ ingoingEdges D w :=
            fun _ he ↦ mem_ingoingEdges_iff.mpr (loop_implies_head_eq D he).1
          rw [← Set.encard_sdiff_add_encard_of_subset hloops_sub]
          calc
            ((o w).toNat : ℕ∞)
              = (((o w).toNat - (loopsAt w).encard.toNat +
                  (loopsAt w).encard.toNat : ℕ) : ℕ∞) := by rw [Nat.sub_add_cancel hnat_lt.le]
            _ = ((o' w).toNat : ℕ∞) + (loopsAt w).encard := by
                rw [Nat.cast_add, ho'w_toNat, hcast]
            _ ≤ (ingoingEdges D w \ loopsAt w).encard + (loopsAt w).encard :=
                add_le_add hle_diff le_rfl
      · have ho' : o' w = o w := by
          dsimp only [o']
          exact ite_eq_right (not_le_of_gt hwneg)
        have hnot0 : ¬ (0 ≤ o' w) := by
          rw [ho']
          exact not_le_of_gt hwneg
        have hneg_eq : (-o' w).toNat = (-o w).toNat := by rw [ho']
        simp only [Mv, hnot0, ↓reduceIte, hneg_eq] at hw_base
        have hchoose_non : ∀ e : ↥(nonIngoingEdges D w),
            ∃ a : A, a ∈ δplus w ∧ a.1.1 = e.1 := by
          rintro ⟨e, he⟩
          obtain ⟨hinc, hne⟩ := mem_nonIngoingEdges_iff.mp he
          have hnloop : ¬ G.IsLoopAt e.1 w.1 := fun hloop ↦
            hne (loop_implies_head_eq D hloop).1
          exact hex_arc hinc hnloop
        by_cases hδ_le : (δplus w).encard ≤ ((-o w).toNat : ℕ∞)
        · let f : ↥(nonIngoingEdges D w) → ↥(δplus w) := fun e ↦
            ⟨(hchoose_non e).choose, (hchoose_non e).choose_spec.1⟩
          have hinj : Function.Injective f := by
            intro e₁ e₂ heq
            have h1 := (hchoose_non e₁).choose_spec.2
            have h2 := (hchoose_non e₂).choose_spec.2
            have hval : (hchoose_non e₁).choose = (hchoose_non e₂).choose :=
              congrArg Subtype.val heq
            exact Subtype.ext (h1.symm.trans (congrArg (fun a : A ↦ a.1.1) hval |>.trans h2))
          have hle_δ : (nonIngoingEdges D w).encard ≤ (δplus w).encard := by
            rw [← ENat.card_coe_set_eq, ← ENat.card_coe_set_eq]
            exact ENat.card_le_card_of_injective hinj
          exact hle_δ.trans hδ_le
        · have hk_le : ((-o w).toNat : ℕ∞) ≤ (δplus w).encard := le_of_not_ge hδ_le
          have hcard_eq := (dual_unifOn_isBase_iff_of_le hk_le).mp hw_base |>.2
          let f : ↥(nonIngoingEdges D w) → ↥(δplus w \ (I_M ∩ δplus w)) := fun e ↦
            ⟨(hchoose_non e).choose, (hchoose_non e).choose_spec.1, fun hmem ↦ by
              have hhead := hD_head_of_mem w (hchoose_non e).choose
                (hchoose_non e).choose_spec.1 hmem.1.1
              rw [(hchoose_non e).choose_spec.2] at hhead
              exact (mem_nonIngoingEdges_iff.mp e.2).2 hhead⟩
          have hinj : Function.Injective f := by
            intro e₁ e₂ heq
            have h1 := (hchoose_non e₁).choose_spec.2
            have h2 := (hchoose_non e₂).choose_spec.2
            have hval : (hchoose_non e₁).choose = (hchoose_non e₂).choose :=
              congrArg Subtype.val heq
            exact Subtype.ext (h1.symm.trans (congrArg (fun a : A ↦ a.1.1) hval |>.trans h2))
          have hle_sdiff :
              (nonIngoingEdges D w).encard ≤ (δplus w \ (I_M ∩ δplus w)).encard := by
            rw [← ENat.card_coe_set_eq, ← ENat.card_coe_set_eq]
            exact ENat.card_le_card_of_injective hinj
          exact hle_sdiff.trans hcard_eq.le
    have hnot_above : ¬ IsAbove o D := fun hD ↦ hno ⟨D, hD⟩
    rw [isAbove_def] at hnot_above
    push Not at hnot_above
    obtain ⟨v₀, hv₀_not⟩ := hnot_above
    have hv₀_V' : v₀ ∈ V' := fun hw ↦ hv₀_not (hV''_above v₀ hw)
    exact ⟨V', D, hV'_ne_zero, hV'_below,
      ⟨v₀, hv₀_V', isStrictlyBelowAt_of_not_isAboveAt hv₀_not⟩, hor⟩

/-- Reduction of Theorem `\ref{t: indegree demand}` to the intersection property for
`IsFinitaryCofinitarySum` matroids on countable ground sets: valid for arbitrary countable
multigraphs `G` (loops and parallel edges allowed) and arbitrary `o : G.vertexSet → ℤ` (without
requiring `|o v| ≤ d(v)`). -/
theorem exists_orientation_certificate_of_not_exists_above_aux
    {V : Type u} {E : Type v} (G : Graph V E) [Countable G.edgeSet] (o : G.vertexSet → ℤ)
    (hIP : ∀ (M N : Matroid ({e : G.edgeSet // ∀ x : V, ¬ G.IsLoopAt e.1 x} × Bool)),
      IsFinitaryCofinitarySum M → IsFinitaryCofinitarySum N →
      M.E = N.E → M.E.Countable → M.HasIntersectionProperty N)
    (hno : ¬ ∃ D : G.Orientation, IsAbove o D) :
    ∃ (V' : Set G.vertexSet) (D : G.Orientation),
      (∀ v ∈ V', IsBelowAt o D v) ∧
      (∃ v ∈ V', IsStrictlyBelowAt o D v) ∧
      (∀ e : G.edgeSet, D.tail e ∈ V' → D.head e ∈ V') := by
  obtain ⟨V', D, -, hb, hs, hor⟩ :=
    exists_orientation_certificate_ne_zero_of_not_exists_above_aux G o hIP hno
  exact ⟨V', D, hb, hs, hor⟩

/-- Stronger form of **Theorem `\ref{t: indegree demand}`** (`main.tex` lines 1088–1096): for any
countable multigraph `G` and demand `o : G.vertexSet → ℤ` with no orientation above `o`, there is
a certificate `(V', D)` with `o v ≠ 0` on `V'`, `D` below `o` on `V'`, strictly below `o` at some
vertex of `V'`, and every edge from `V'` directed into `V'`. -/
theorem exists_orientation_certificate_ne_zero_of_not_exists_above
    {V : Type u} {E : Type v} (G : Graph V E) [Countable G.edgeSet] (o : G.vertexSet → ℤ)
    (hno : ¬ ∃ D : G.Orientation, IsAbove o D) :
    ∃ (V' : Set G.vertexSet) (D : G.Orientation),
      (∀ v ∈ V', o v ≠ 0) ∧
      (∀ v ∈ V', IsBelowAt o D v) ∧
      (∃ v ∈ V', IsStrictlyBelowAt o D v) ∧
      (∀ e : G.edgeSet, D.tail e ∈ V' → D.head e ∈ V') :=
  exists_orientation_certificate_ne_zero_of_not_exists_above_aux G o
    (fun _ _ hM hN hE hEc ↦ hasIntersectionProperty_of_isFinitaryCofinitarySum hM hN hE hEc)
    hno

/-- **Theorem `\ref{t: indegree demand}`** (`main.tex` lines 1088–1096): for any countable
multigraph `G` and demand `o : G.vertexSet → ℤ` (without requiring `|o v| ≤ d(v)` or looplessness),
if there is no orientation of `G` above `o`, then there exist `V' ⊆ G.vertexSet` and an orientation
`D` of `G` that is below `o` on `V'`, strictly below `o` at some `v ∈ V'`, and directs every edge
between `V'` and `V'ᶜ` into `V'`. -/
theorem exists_orientation_certificate_of_not_exists_above
    {V : Type u} {E : Type v} (G : Graph V E) [Countable G.edgeSet] (o : G.vertexSet → ℤ)
    (hno : ¬ ∃ D : G.Orientation, IsAbove o D) :
    ∃ (V' : Set G.vertexSet) (D : G.Orientation),
      (∀ v ∈ V', IsBelowAt o D v) ∧
      (∃ v ∈ V', IsStrictlyBelowAt o D v) ∧
      (∀ e : G.edgeSet, D.tail e ∈ V' → D.head e ∈ V') := by
  obtain ⟨V', D, -, hb, hs, hor⟩ :=
    exists_orientation_certificate_ne_zero_of_not_exists_above G o hno
  exact ⟨V', D, hb, hs, hor⟩

end CertificateReduction

end Papers.arxiv_2103_14881

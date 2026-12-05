module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zach Walsh, "A New Matroid Lift
   Construction and an Application to Group-Labeled Graphs", arXiv:2104.08257,
   https://arxiv.org/abs/2104.08257, DOI: https://doi.org/10.37236/10372. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_08257.LabeledGraph
public import PaperLib.Combinatorics.Matroid.Quotient
public import Mathlib.Data.ZMod.Basic

import all Papers.arxiv_2104_08257.LabeledGraph
import Mathlib.Algebra.Module.ZMod
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic

/-!
# Converse Theorem for Lifts of Group-Labeled Complete Graphs

This module formalizes Section 5 of Zach Walsh, *A New Matroid Lift Construction and an
Application to Group-Labeled Graphs* (`arXiv:2104.08257`), proving that for a nontrivial finite
abelian group $\Gamma$ and integer $n \ge 3$, a higher-rank lift $M \in \mathcal{M}_{n,\Gamma}$
of $M(K_n^\Gamma)$ that respects the $\Gamma$-labeling exists only when $\Gamma$ is an elementary
abelian $p$-group $(\mathbb{Z}/p\mathbb{Z})^j$ with $j \ge 2$.

## Main declarations

* `Papers.arxiv_2104_08257.RespectfulLiftClass`: the class $\mathcal{M}_{n,\Gamma}$ of lifts
  $M$ of $M(K_n^\Gamma)$ whose cycle circuits coincide with $\mathcal{B}_n^\Gamma$, together with
  `RespectfulLiftClass.isSimple` and `liftGraphMatroid_mem_respectfulLiftClass`.
* `Papers.arxiv_2104_08257.lemma_alpha`: local rank and closure disjointness for
  $E_{\{\alpha, 1\}}$ when $\alpha \ne 1$.
* `Papers.arxiv_2104_08257.lemma_generate`: subgroup generation under matroid closure,
  $E_{\langle A \rangle} \subseteq \mathrm{cl}_M(E_{A \cup \{1\}})$.
* `Papers.arxiv_2104_08257.liftEquivRel`, `Papers.arxiv_2104_08257.lemma_equivalence`: the
  equivalence relation $\alpha \sim \beta \iff r_M(E_{\{\alpha, \beta, 1\}}) = n$ on
  $\Gamma \setminus \{1\}$ and the subgroup structure of $A \cup \{1\}$ for each class $A$.
* `Papers.arxiv_2104_08257.abelian_p_group_converse`,
  `Papers.arxiv_2104_08257.groups_converse`: the main converse theorems for finite abelian groups.
* `Papers.arxiv_2104_08257.GeneralGroupLiftConverseConjecture`: the non-abelian generalization
  conjectured for arbitrary finite groups.
-/

public section

open Set Graph Matroid
open scoped Graph Matroid Set.Notation

namespace Papers.arxiv_2104_08257

section RespectfulLiftClass

/-- The class $\mathcal{M}_{n,\Gamma}$ of lifts $M$ of $M(K_n^\Gamma)$ such that a cycle of
$K_n^\Gamma$ is a circuit of $M$ if and only if it is balanced. -/
@[expose]
def RespectfulLiftClass (n : ℕ) (Γ : Type*) [Group Γ] (M : Matroid (LabeledEdge n Γ)) : Prop :=
  M.IsLift (completeLabeledGraph n Γ).cycleMatroid ∧
    ∀ C, (completeLabeledGraph n Γ).cycleMatroid.IsCircuit C →
      (M.IsCircuit C ↔ C ∈ completeBalancedCycles n Γ)

/-- Unfolding characterization of `RespectfulLiftClass`. -/
theorem respectfulLiftClass_def (n : ℕ) (Γ : Type*) [Group Γ] (M : Matroid (LabeledEdge n Γ)) :
    RespectfulLiftClass n Γ M ↔
      M.IsLift (completeLabeledGraph n Γ).cycleMatroid ∧
        ∀ C, (completeLabeledGraph n Γ).cycleMatroid.IsCircuit C →
          (M.IsCircuit C ↔ C ∈ completeBalancedCycles n Γ) := Iff.rfl

/-- Every matroid in `RespectfulLiftClass n Γ` has full ground set `Set.univ`. -/
theorem RespectfulLiftClass.ground_eq {n : ℕ} {Γ : Type*} [Group Γ]
    {M : Matroid (LabeledEdge n Γ)} (hM : RespectfulLiftClass n Γ M) :
    M.E = Set.univ := by
  rw [hM.1.ground_eq.symm, cycleMatroid_ground, completeLabeledGraph_edgeSet]

private lemma cycleMatroid_completeLabeledGraph_indep_singleton {n : ℕ} {Γ : Type*}
    (e : LabeledEdge n Γ) : (completeLabeledGraph n Γ).cycleMatroid.Indep {e} := by
  by_contra hnot
  obtain ⟨C, hCsub, hC⟩ := Matroid.Dep.exists_isCircuit_subset
    ⟨hnot, singleton_subset_iff.mpr (by rw [cycleMatroid_ground]; exact mem_univ e)⟩
  have hCeq : C = {e} := subset_antisymm hCsub (singleton_subset_iff.mpr
    (let ⟨x, hx⟩ := hC.nonempty; mem_singleton_iff.mp (hCsub hx) ▸ hx))
  rw [hCeq] at hC
  obtain ⟨x, _, hl⟩ := cycleMatroid_isLoop_iff.mp (singleton_isCircuit.mp hC)
  have hdiag : e.1.1 = s(x, x) := hl
  exact e.1.2 (hdiag ▸ Sym2.mk_isDiag_iff.mpr rfl)

private lemma pair_notMem_completeBalancedCycles {n : ℕ} {Γ : Type*} [Group Γ]
    {e f : LabeledEdge n Γ} (hef : e ≠ f) :
    ({e, f} : Set (LabeledEdge n Γ)) ∉ completeBalancedCycles n Γ := by
  classical
  rintro ⟨_, W, ⟨hne, hch, hcl, hnd, hset, _⟩, hgain⟩
  have hlen : W.length = 2 := by
    have hfin : (W.map OrientedStep.edge).toFinset = ({e, f} : Finset (LabeledEdge n Γ)) := by
      ext x; simp only [List.mem_toFinset, Finset.mem_insert, Finset.mem_singleton]
      exact Set.ext_iff.mp hset x
    have hcard := congrArg Finset.card hfin
    rw [List.toFinset_card_of_nodup hnd, List.length_map, Finset.card_pair hef] at hcard
    exact hcard
  rcases W with _ | ⟨s₁, _ | ⟨s₂, _ | _⟩⟩
  · exact hne rfl
  · simp at hlen
  · simp only [List.isChain_cons_cons, List.isChain_singleton, and_true, List.head_cons,
      List.getLast_cons_cons, List.getLast_singleton] at hch hcl
    have hedge_ne : s₁.edge ≠ s₂.edge := by
      simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
        List.not_mem_nil, or_false] at hnd
      exact hnd.1
    have hlink : ∀ s : OrientedStep (completeLabeledGraph n Γ) (canonicalDir n Γ),
        (completeLabeledGraph n Γ).IsLink s.edge s.src s.dst := by
      rintro ⟨edge, _ | _, _⟩
      · exact (canonicalDir_isLink n Γ edge).symm
      · exact canonicalDir_isLink n Γ edge
    have hlink₁ := hlink s₁
    have hlink₂ := hlink s₂
    have hne_uv : s₁.src ≠ s₁.dst := fun hEq ↦ by
      have hdiag : s₁.edge.1.1 = s(s₁.src, s₁.src) := hEq ▸ hlink₁
      exact s₁.edge.1.2 (hdiag ▸ Sym2.mk_isDiag_iff.mpr rfl)
    have hp_eq : s₁.edge.1 = s₂.edge.1 := by
      apply Subtype.ext
      rw [completeLabeledGraph_isLink] at hlink₁ hlink₂
      rw [hlink₁, hlink₂, hch, hcl, Sym2.eq_swap]
    rcases s₁ with ⟨⟨⟨p₁, hp₁⟩, α₁⟩, _ | _, h₁⟩ <;>
      rcases s₂ with ⟨⟨⟨p₂, hp₂⟩, α₂⟩, _ | _, h₂⟩ <;>
      cases hp_eq
    · exact hne_uv hcl
    · simp only [walkGain_cons, walkGain_nil, mul_one] at hgain
      have hrev : (⟨(⟨p₁, hp₁⟩, α₁), true, h₁⟩ :
          OrientedStep (completeLabeledGraph n Γ) (canonicalDir n Γ)).rev =
          ⟨(⟨p₁, hp₁⟩, α₁), false, h₁⟩ := rfl
      rw [← hrev, stepGain_rev] at hgain
      have hα : α₁ = α₂ := inv_mul_eq_one.mp hgain
      exact hedge_ne (by subst hα; rfl)
    · simp only [walkGain_cons, walkGain_nil, mul_one] at hgain
      have hrev : (⟨(⟨p₁, hp₁⟩, α₂), true, h₂⟩ :
          OrientedStep (completeLabeledGraph n Γ) (canonicalDir n Γ)).rev =
          ⟨(⟨p₁, hp₁⟩, α₂), false, h₂⟩ := rfl
      rw [← hrev, stepGain_rev] at hgain
      have hα : α₁ = α₂ := mul_inv_eq_one.mp hgain
      exact hedge_ne (by subst hα; rfl)
    · exact hne_uv hcl
  · simp at hlen

/-- Every matroid in `RespectfulLiftClass n Γ` is simple, since every `2`-element cycle of
$K_n^\Gamma$ is unbalanced. -/
theorem RespectfulLiftClass.isSimple {n : ℕ} {Γ : Type*} [Group Γ]
    {M : Matroid (LabeledEdge n Γ)} (hM : RespectfulLiftClass n Γ M) : M.Simple := by
  rw [simple_iff_loopless_and_forall_pair_indep]
  refine ⟨loopless_iff_forall_isNonloop.mpr fun e _ ↦
    (hM.1.indep (cycleMatroid_completeLabeledGraph_indep_singleton e)).isNonloop, ?_⟩
  intro e f _ _
  rcases eq_or_ne e f with rfl | hef
  · rw [pair_eq_singleton]; exact hM.1.indep (cycleMatroid_completeLabeledGraph_indep_singleton e)
  · by_contra hnot
    obtain ⟨C, hCsub, hC⟩ := Matroid.Dep.exists_isCircuit_subset
      ⟨hnot, pair_subset (hM.ground_eq ▸ mem_univ e) (hM.ground_eq ▸ mem_univ f)⟩
    have hpair_eq : ∀ {K : Set (LabeledEdge n Γ)},
        (∀ x, K ⊆ {x} → False) → K ⊆ {e, f} → K = {e, f} := fun hnot1 hKsub ↦ by
      refine subset_antisymm hKsub fun x hx ↦ ?_
      rcases mem_insert_iff.mp hx with rfl | hx'
      · by_contra heK
        exact hnot1 f fun y hy ↦ mem_singleton_iff.mpr
          ((mem_insert_iff.mp (hKsub hy)).resolve_left fun hye ↦ heK (hye ▸ hy))
      · rw [mem_singleton_iff] at hx'; subst hx'
        by_contra hfK
        exact hnot1 e fun y hy ↦ mem_singleton_iff.mpr
          ((mem_insert_iff.mp (hKsub hy)).resolve_right fun hyf ↦ hfK (hyf ▸ hy))
    have hCeq : C = {e, f} := hpair_eq (fun x hsub ↦ hC.not_indep
      ((hM.1.indep (cycleMatroid_completeLabeledGraph_indep_singleton x)).subset hsub)) hCsub
    rw [hCeq] at hC
    obtain ⟨𝒞, h𝒞, hU⟩ := (isQuotient_iff_forall_isCircuit_sUnion.mp hM.1).2 {e, f} hC
    obtain ⟨C', hC'𝒞, _⟩ := mem_sUnion.mp (hU ▸ mem_insert e {f})
    have hC'eq : C' = {e, f} := hpair_eq (fun x hsub ↦ (h𝒞 C' hC'𝒞).not_indep
      ((cycleMatroid_completeLabeledGraph_indep_singleton x).subset hsub))
      (hU ▸ subset_sUnion_of_mem hC'𝒞)
    exact pair_notMem_completeBalancedCycles hef
      ((hM.2 {e, f} (hC'eq ▸ h𝒞 C' hC'𝒞)).mp hC)

/-- Zaslavsky's lift matroid $\mathrm{LG}(n, \Gamma)$ belongs to `RespectfulLiftClass n Γ`. -/
theorem liftGraphMatroid_mem_respectfulLiftClass (n : ℕ) (Γ : Type*) [Group Γ] :
    RespectfulLiftClass n Γ (liftGraphMatroid n Γ) := by
  let G := completeLabeledGraph n Γ
  have hE : G.cycleMatroid.E = (liftGraphMatroid n Γ).E := by
    rw [cycleMatroid_ground, completeLabeledGraph_edgeSet, liftGraphMatroid_ground]
  refine ⟨(isQuotient_iff_forall_isCircuit_sUnion).mpr ⟨hE, fun C hC ↦ ?_⟩, fun C hC ↦ ?_⟩
  · refine ⟨{C' | G.cycleMatroid.IsCircuit C' ∧ C' ⊆ C}, fun _ hC' ↦ hC'.1,
      Subset.antisymm (fun e heC ↦ ?_) (sUnion_subset fun _ hC' ↦ hC'.2)⟩
    by_contra he_not
    have hind_diff : (liftGraphMatroid n Γ).Indep (C \ {e}) := hC.sdiff_singleton_indep heC
    rw [liftGraphMatroid_indep_iff, BiasedGraph.isLiftIndep_iff] at hind_diff
    have hind_C : (liftGraphMatroid n Γ).Indep C := by
      rw [liftGraphMatroid_indep_iff, BiasedGraph.isLiftIndep_iff]
      refine ⟨fun _ _ ↦ mem_univ _, fun C₁ C₂ hC₁ hC₂ hC₁C hC₂C ↦ ?_, fun C' hC' hC'C ↦ ?_⟩
      · exact hind_diff.2.1 C₁ C₂ hC₁ hC₂
          (fun x hx ↦ ⟨hC₁C hx, fun hxe ↦ he_not (mem_sUnion.mpr ⟨C₁, ⟨hC₁, hC₁C⟩, hxe ▸ hx⟩)⟩)
          (fun x hx ↦ ⟨hC₂C hx, fun hxe ↦ he_not (mem_sUnion.mpr ⟨C₂, ⟨hC₂, hC₂C⟩, hxe ▸ hx⟩)⟩)
      · exact hind_diff.2.2 C' hC'
          (fun x hx ↦ ⟨hC'C hx, fun hxe ↦ he_not (mem_sUnion.mpr ⟨C', ⟨hC', hC'C⟩, hxe ▸ hx⟩)⟩)
    exact hC.not_indep hind_C
  · rw [isCircuit_iff_dep_forall_sdiff_singleton_indep]
    refine ⟨fun hdep ↦ ?_, fun hbal ↦
      ⟨⟨fun hind ↦ hind.2.2 C hC Subset.rfl hbal, fun _ _ ↦ mem_univ _⟩, fun e heC ↦ ?_⟩⟩
    · by_contra hnotbal
      have hnotind := hdep.1.not_indep
      rw [liftGraphMatroid_indep_iff, BiasedGraph.isLiftIndep_iff] at hnotind
      refine hnotind ⟨fun _ _ ↦ mem_univ _, fun C₁ C₂ hC₁ hC₂ hC₁C hC₂C ↦ ?_,
        fun C' hC' hC'C hC'bal ↦ ?_⟩
      · exact (hC₁.eq_of_subset_isCircuit hC hC₁C).trans (hC₂.eq_of_subset_isCircuit hC hC₂C).symm
      · exact hnotbal (hC'.eq_of_subset_isCircuit hC hC'C ▸ hC'bal)
    · have hind₀ := hC.sdiff_singleton_indep heC
      refine ⟨fun _ _ ↦ mem_univ _, fun C₁ _ hC₁ _ hC₁s _ ↦ ?_, fun C' hC' hC's _ ↦ ?_⟩
      · exact (hC₁.not_indep (hind₀.subset hC₁s)).elim
      · exact (hC'.not_indep (hind₀.subset hC's)).elim

end RespectfulLiftClass

section LocalLemmas

private lemma labeledEdge_swap {n : ℕ} {Γ : Type*} (i j : Fin n) (hij : i ≠ j) (α : Γ) :
    labeledEdge i j hij α = labeledEdge j i hij.symm α :=
  Prod.ext (Subtype.ext Sym2.eq_swap) rfl

private lemma mem_closure_of_isCircuit_sdiff {α : Type*} {M : Matroid α} {C S : Set α}
    (hC : M.IsCircuit C) {e : α} (he : e ∈ C) (hsub : C \ {e} ⊆ M.closure S) :
    e ∈ M.closure S := by
  rw [← M.closure_closure S]
  exact M.closure_subset_closure hsub (hC.mem_closure_sdiff_singleton_of_mem he)

private lemma mem_closure_of_balancedTriangle {n : ℕ} {Γ : Type*} [Group Γ]
    {M : Matroid (LabeledEdge n Γ)} (hM : RespectfulLiftClass n Γ M)
    {S : Set (LabeledEdge n Γ)} {i j k : Fin n} (hij : i < j) (hjk : j < k)
    {α β : Γ} (h₁ : labeledEdge i j (ne_of_lt hij) α ∈ M.closure S)
    (h₂ : labeledEdge j k (ne_of_lt hjk) β ∈ M.closure S) :
    labeledEdge i k (ne_of_lt (hij.trans hjk)) (α * β) ∈ M.closure S := by
  have hbal := balancedTriangle_mem_completeBalancedCycles hij hjk α β
  refine mem_closure_of_isCircuit_sdiff ((hM.2 _ hbal.1).mpr hbal) (Or.inr (Or.inr rfl)) ?_
  rintro x ⟨rfl | rfl | rfl, hxne⟩; exacts [h₁, h₂, (hxne rfl).elim]

private lemma mem_closure_of_balancedTriangle_left {n : ℕ} {Γ : Type*} [Group Γ]
    {M : Matroid (LabeledEdge n Γ)} (hM : RespectfulLiftClass n Γ M)
    {S : Set (LabeledEdge n Γ)} {i j k : Fin n} (hij : i < j) (hjk : j < k)
    {α β : Γ} (h₂ : labeledEdge j k (ne_of_lt hjk) β ∈ M.closure S)
    (h₃ : labeledEdge i k (ne_of_lt (hij.trans hjk)) (α * β) ∈ M.closure S) :
    labeledEdge i j (ne_of_lt hij) α ∈ M.closure S := by
  have hbal := balancedTriangle_mem_completeBalancedCycles hij hjk α β
  refine mem_closure_of_isCircuit_sdiff ((hM.2 _ hbal.1).mpr hbal) (Or.inl rfl) ?_
  rintro x ⟨rfl | rfl | rfl, hxne⟩; exacts [(hxne rfl).elim, h₂, h₃]

private lemma mem_closure_of_balancedTriangle_mid {n : ℕ} {Γ : Type*} [Group Γ]
    {M : Matroid (LabeledEdge n Γ)} (hM : RespectfulLiftClass n Γ M)
    {S : Set (LabeledEdge n Γ)} {i j k : Fin n} (hij : i < j) (hjk : j < k)
    {α β : Γ} (h₁ : labeledEdge i j (ne_of_lt hij) α ∈ M.closure S)
    (h₃ : labeledEdge i k (ne_of_lt (hij.trans hjk)) (α * β) ∈ M.closure S) :
    labeledEdge j k (ne_of_lt hjk) β ∈ M.closure S := by
  have hbal := balancedTriangle_mem_completeBalancedCycles hij hjk α β
  refine mem_closure_of_isCircuit_sdiff ((hM.2 _ hbal.1).mpr hbal) (Or.inr (Or.inl rfl)) ?_
  rintro x ⟨rfl | rfl | rfl, hxne⟩; exacts [h₁, (hxne rfl).elim, h₃]

private lemma labeledEdgeSet_subset_closure_of_star {n : ℕ} {Γ : Type*} [Group Γ]
    {M : Matroid (LabeledEdge n Γ)} (hn : 3 ≤ n) (hM : RespectfulLiftClass n Γ M)
    {S : Set (LabeledEdge n Γ)}
    (h1_star : ∀ (j : Fin n) (hj : (⟨0, by omega⟩ : Fin n) < j),
      labeledEdge ⟨0, by omega⟩ j (ne_of_lt hj) (1 : Γ) ∈ M.closure S)
    {α : Γ}
    (hα_star : ∀ (j : Fin n) (hj : (⟨0, by omega⟩ : Fin n) < j),
      labeledEdge ⟨0, by omega⟩ j (ne_of_lt hj) α ∈ M.closure S) :
    labeledEdgeSet n α ⊆ M.closure S := by
  let v₀ : Fin n := ⟨0, by omega⟩
  have hlt_mem : ∀ {i j : Fin n} (hij : i < j), labeledEdge i j (ne_of_lt hij) α ∈ M.closure S := by
    intro i j hij
    rcases Nat.eq_zero_or_pos i.val with hi0 | hi0
    · have hi_eq : i = v₀ := Fin.ext hi0; subst hi_eq; exact hα_star j hij
    · have hi0' : v₀ < i := hi0
      simpa using mem_closure_of_balancedTriangle_mid hM hi0' hij (h1_star i hi0')
        (by simpa using hα_star j (hi0'.trans hij))
  intro e he
  obtain ⟨i, j, hij, rfl⟩ := he
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact hlt_mem hlt
  · rw [labeledEdge_swap]; exact hlt_mem hgt

private lemma labeledEdgeSet_subset_closure_of_zero_one {n : ℕ} {Γ : Type*} [Group Γ]
    {M : Matroid (LabeledEdge n Γ)} (hn : 3 ≤ n) (hM : RespectfulLiftClass n Γ M)
    {S : Set (LabeledEdge n Γ)} (hE₁ : labeledEdgeSet n (1 : Γ) ⊆ M.closure S) {α : Γ}
    (h01 : labeledEdge ⟨0, by omega⟩ ⟨1, by omega⟩ (Fin.ne_of_val_ne (by simp)) α ∈ M.closure S) :
    labeledEdgeSet n α ⊆ M.closure S := by
  let v₀ : Fin n := ⟨0, by omega⟩
  let v₁ : Fin n := ⟨1, by omega⟩
  have h01_lt : v₀ < v₁ := Fin.mk_lt_mk.mpr (by omega)
  refine labeledEdgeSet_subset_closure_of_star hn hM
    (fun j hj ↦ hE₁ ((mem_labeledEdgeSet_iff).mpr rfl)) (fun j hj ↦ ?_)
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hj) with hj1 | hj1
  · have hj_eq : j = v₁ := Fin.ext hj1.symm; subst hj_eq; exact h01
  · have h1j : v₁ < j := hj1
    simpa using mem_closure_of_balancedTriangle hM h01_lt h1j h01
      (hE₁ ((mem_labeledEdgeSet_iff).mpr rfl))

private def identityStar (n : ℕ) (Γ : Type*) [One Γ] (hn : 3 ≤ n) : Set (LabeledEdge n Γ) :=
  {e | ∃ (j : Fin n) (hj : (⟨0, by omega⟩ : Fin n) < j),
    e = labeledEdge ⟨0, by omega⟩ j (ne_of_lt hj) (1 : Γ)}

private lemma identityStar_ncard {n : ℕ} {Γ : Type*} [One Γ] (hn : 3 ≤ n) :
    (identityStar n Γ hn).ncard = n - 1 := by
  let v₀ : Fin n := ⟨0, by omega⟩
  let f : {j : Fin n // 0 < j.val} → LabeledEdge n Γ :=
    fun j ↦ labeledEdge v₀ j.1 (ne_of_lt j.2) (1 : Γ)
  have hf_inj : Function.Injective f := fun a b hEq ↦ by
    have hs : (s(v₀, a.1) : Sym2 (Fin n)) = s(v₀, b.1) := congrArg (fun e ↦ e.1.1) hEq
    rw [Sym2.eq_iff] at hs
    rcases hs with ⟨_, hab⟩ | ⟨h0b, _⟩
    · exact Subtype.ext hab
    · exfalso; have hb0 : b.1.val = 0 := congrArg Fin.val h0b.symm; have := b.2; omega
  have hrange : Set.range f = identityStar n Γ hn := by
    ext e; constructor
    · rintro ⟨j, rfl⟩; exact ⟨j.1, j.2, rfl⟩
    · rintro ⟨j, hj, rfl⟩; exact ⟨⟨j, hj⟩, rfl⟩
  rw [← hrange, ncard_range_of_injective hf_inj, Nat.card_eq_fintype_card]
  have h1 := Fintype.card_subtype_compl (fun j : Fin n ↦ 0 < j.val)
  have h2 : Fintype.card {j : Fin n // ¬ 0 < j.val} = 1 := by
    rw [Fintype.card_eq_one_iff]
    refine ⟨⟨v₀, by simp [v₀]⟩, fun ⟨j, hj⟩ ↦ Subtype.ext (Fin.ext (by simp at hj; omega))⟩
  rw [Fintype.card_fin] at h1; omega

private lemma identityStar_cycleMatroid_indep {n : ℕ} {Γ : Type*} [One Γ] (hn : 3 ≤ n) :
    (completeLabeledGraph n Γ).cycleMatroid.Indep (identityStar n Γ hn) := by
  let G := completeLabeledGraph n Γ
  let v₀ : Fin n := ⟨0, by omega⟩
  rw [cycleMatroid_indep_iff]
  refine ⟨fun _ _ ↦ mem_univ _, isForest_def.mpr fun u p hp ↦ ?_⟩
  have hstar_v₀ : ∀ {e a b}, (G.restrict (identityStar n Γ hn)).IsLink e a b → a = v₀ ∨ b = v₀ := by
    rintro e a b ⟨⟨j, _, rfl⟩, hab⟩
    change (s(v₀, j) : Sym2 (Fin n)) = s(a, b) at hab
    rw [Sym2.eq_iff] at hab
    exact hab.elim (fun h ↦ Or.inl h.1.symm) (fun h ↦ Or.inr h.1.symm)
  have hstar_ne : ∀ {e a b}, (G.restrict (identityStar n Γ hn)).IsLink e a b → a ≠ b := by
    rintro e a b ⟨⟨j, hj, rfl⟩, hab⟩ rfl
    have hdiag : (s(v₀, j) : Sym2 (Fin n)) = s(a, a) := hab
    exact (ne_of_lt hj) (Sym2.mk_isDiag_iff.mp (hdiag ▸ Sym2.mk_isDiag_iff.mpr rfl))
  have hstar_uniq : ∀ {e₁ e₂ a b}, (G.restrict (identityStar n Γ hn)).IsLink e₁ a b →
      (G.restrict (identityStar n Γ hn)).IsLink e₂ a b → e₁ = e₂ := by
    rintro e₁ e₂ a b ⟨⟨j₁, _, rfl⟩, h₁⟩ ⟨⟨j₂, hj₂, rfl⟩, h₂⟩
    change (s(v₀, j₁) : Sym2 (Fin n)) = s(a, b) at h₁
    change (s(v₀, j₂) : Sym2 (Fin n)) = s(a, b) at h₂
    have hs : (s(v₀, j₁) : Sym2 (Fin n)) = s(v₀, j₂) := h₁.trans h₂.symm
    rw [Sym2.eq_iff] at hs
    rcases hs with ⟨_, hj_eq⟩ | ⟨h0, _⟩
    · subst hj_eq; rfl
    · exfalso; have := hj₂; simp [v₀, h0] at this
  cases p with
  | nil => exact hp.ne_nil rfl
  | @cons _ v _ e₁ h₁ p₁ =>
    cases p₁ with
    | nil => exact hstar_ne h₁ rfl
    | @cons _ w _ e₂ h₂ p₂ =>
      cases p₂ with
      | nil =>
        have htr := (Walk.isTrail_def _).mp hp.isTrail
        simp only [Walk.edges_cons, List.nodup_cons, List.mem_cons] at htr
        exact htr.1 (Or.inl (hstar_uniq h₁ h₂.symm))
      | @cons _ z _ e₃ h₃ p₃ =>
        have hnd := hp.support_tail_nodup
        simp only [Walk.support_cons, List.tail_cons, List.nodup_cons, List.mem_cons] at hnd
        have hvz : v ≠ z := fun hEq ↦ hnd.1 (Or.inr (hEq ▸ p₃.start_mem_support))
        have huw : u ≠ w := fun hEq ↦ hnd.2.1 (hEq ▸ p₃.end_mem_support)
        rcases hstar_v₀ h₁ with rfl | rfl
        · exact (hstar_v₀ h₂).elim (fun h ↦ hstar_ne h₁ h.symm) (fun h ↦ huw h.symm)
        · exact (hstar_v₀ h₃).elim (fun h ↦ hstar_ne h₂ h.symm) (fun h ↦ hvz h.symm)

private lemma twoCycle_isCircuit {n : ℕ} {Γ : Type*} {a b : Fin n} (hab : a ≠ b) (γ₁ γ₂ : Γ)
    (hne : labeledEdge a b hab γ₁ ≠ labeledEdge a b hab γ₂) :
    (completeLabeledGraph n Γ).cycleMatroid.IsCircuit
      {labeledEdge a b hab γ₁, labeledEdge a b hab γ₂} := by
  let G := completeLabeledGraph n Γ
  let e₁ := labeledEdge a b hab γ₁
  let e₂ := labeledEdge a b hab γ₂
  rw [cycleMatroid_isCircuit_iff]
  let p : G.Walk a a := Walk.cons e₁ (labeledEdge_isLink a b hab γ₁)
    (labeledEdge_isLink a b hab γ₂).symm.toWalk
  refine ⟨a, mem_univ a, p, ?_, ?_⟩
  · simp only [p, IsLink.toWalk_eq_cons, Walk.isCycle_def, Walk.edges_cons, Walk.edges_nil,
      Walk.support_cons, Walk.support_nil, List.tail_cons, ne_eq, reduceCtorEq, not_false_eq_true,
      List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, and_true,
      true_and]
    exact ⟨hne, hab.symm⟩
  · ext x; simp only [p, IsLink.toWalk_eq_cons, Walk.edges_cons, Walk.edges_nil, List.mem_cons,
      List.not_mem_nil, or_false, mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]; tauto

private lemma identityStar_cycleMatroid_isBase {n : ℕ} {Γ : Type*} [Group Γ] (hn : 3 ≤ n) :
    (completeLabeledGraph n Γ).cycleMatroid.IsBase (identityStar n Γ hn) := by
  let G := completeLabeledGraph n Γ
  let star := identityStar n Γ hn
  let v₀ : Fin n := ⟨0, by omega⟩
  rw [isBase_iff_maximal_indep]
  refine ⟨identityStar_cycleMatroid_indep hn, fun I hI hstarI e heI ↦ ?_⟩
  by_contra he_not
  have hcyc_not : ∀ {C : Set (LabeledEdge n Γ)}, C ⊆ I → ¬ G.cycleMatroid.IsCircuit C :=
    fun hCI hC ↦ hC.not_indep (hI.subset hCI)
  obtain ⟨i, j, hij, he_eq⟩ := (mem_labeledEdgeSet_iff (α := e.2)).mpr rfl
  rw [he_eq] at heI he_not
  suffices hmain : ∀ {a b : Fin n} (hab : a < b) (γ : Γ),
      labeledEdge a b (ne_of_lt hab) γ ∈ I → labeledEdge a b (ne_of_lt hab) γ ∈ star from by
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact he_not (hmain hlt e.2 heI)
    · rw [labeledEdge_swap] at heI he_not; exact he_not (hmain hgt e.2 heI)
  intro a b hab γ heab
  rcases Nat.eq_zero_or_pos a.val with ha0 | ha0
  · have ha_eq : a = v₀ := Fin.ext ha0; subst ha_eq
    by_contra heab_not
    let e₁ := labeledEdge v₀ b (ne_of_lt hab) γ
    let e₂ := labeledEdge v₀ b (ne_of_lt hab) (1 : Γ)
    have he₂_star : e₂ ∈ star := ⟨b, hab, rfl⟩
    have hne12 : e₁ ≠ e₂ := fun hEq ↦ heab_not (show e₁ ∈ star by rw [hEq]; exact he₂_star)
    exact hcyc_not (pair_subset heab (hstarI he₂_star))
      (twoCycle_isCircuit (ne_of_lt hab) γ (1 : Γ) hne12)
  · have ha0' : v₀ < a := ha0
    let e₁ := labeledEdge v₀ a (ne_of_lt ha0') (1 : Γ)
    let e₂ := labeledEdge a b (ne_of_lt hab) γ
    let e₃ := labeledEdge v₀ b (ne_of_lt (ha0'.trans hab)) (1 : Γ)
    have hne12 : e₁ ≠ e₂ := fun hEq ↦ by
      have hs : (s(v₀, a) : Sym2 (Fin n)) = s(a, b) := congrArg (fun x ↦ x.1.1) hEq
      rw [Sym2.eq_iff] at hs; omega
    have hne23 : e₂ ≠ e₃ := fun hEq ↦ by
      have hs : (s(a, b) : Sym2 (Fin n)) = s(v₀, b) := congrArg (fun x ↦ x.1.1) hEq
      rw [Sym2.eq_iff] at hs; omega
    have hne13 : e₁ ≠ e₃ := fun hEq ↦ by
      have hs : (s(v₀, a) : Sym2 (Fin n)) = s(v₀, b) := congrArg (fun x ↦ x.1.1) hEq
      rw [Sym2.eq_iff] at hs; omega
    have hcirc : G.cycleMatroid.IsCircuit {e₁, e₂, e₃} := by
      rw [cycleMatroid_isCircuit_iff]
      let p : G.Walk v₀ v₀ := Walk.cons e₁ (labeledEdge_isLink v₀ a (ne_of_lt ha0') (1 : Γ))
        (Walk.cons e₂ (labeledEdge_isLink a b (ne_of_lt hab) γ)
          (labeledEdge_isLink v₀ b (ne_of_lt (ha0'.trans hab)) (1 : Γ)).symm.toWalk)
      refine ⟨v₀, mem_univ v₀, p, ?_, ?_⟩
      · simp only [p, IsLink.toWalk_eq_cons, Walk.isCycle_def, Walk.edges_cons, Walk.edges_nil,
          Walk.support_cons, Walk.support_nil, List.tail_cons, ne_eq, reduceCtorEq,
          not_false_eq_true, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
          List.nodup_nil, and_true, true_and]
        refine ⟨⟨not_or.mpr ⟨hne12, hne13⟩, hne23⟩, not_or.mpr ⟨?_, ?_⟩, ?_⟩ <;> omega
      · ext x; simp only [p, IsLink.toWalk_eq_cons, Walk.edges_cons, Walk.edges_nil,
          List.mem_cons, List.not_mem_nil, or_false, mem_ofPred_eq, mem_insert_iff,
          mem_singleton_iff]; tauto
    refine (hcyc_not ?_ hcirc).elim
    rintro x (rfl | rfl | rfl)
    exacts [hstarI ⟨a, ha0', rfl⟩, heab, hstarI ⟨b, ha0'.trans hab, rfl⟩]

private lemma completeLabeledGraph_cycleMatroid_rank {n : ℕ} {Γ : Type*} [Group Γ] (hn : 3 ≤ n) :
    (completeLabeledGraph n Γ).cycleMatroid.rank = n - 1 := by
  rw [← (identityStar_cycleMatroid_isBase (Γ := Γ) hn).ncard_eq_rank, identityStar_ncard hn]

private lemma cycleMatroid_rk_labeledEdgeSet_one {n : ℕ} {Γ : Type*} [Group Γ] (hn : 3 ≤ n) :
    (completeLabeledGraph n Γ).cycleMatroid.rk (labeledEdgeSet n (1 : Γ)) = n - 1 := by
  have hstar_sub : identityStar n Γ hn ⊆ labeledEdgeSet n (1 : Γ) := by
    rintro _ ⟨j, _, rfl⟩; exact (mem_labeledEdgeSet_iff).mpr rfl
  have hGle : (completeLabeledGraph n Γ).cycleMatroid.rk (labeledEdgeSet n (1 : Γ)) ≤ n - 1 := by
    rw [← completeLabeledGraph_cycleMatroid_rank (Γ := Γ) hn]
    exact (completeLabeledGraph n Γ).cycleMatroid.rk_le_rank _
  have hGge : n - 1 ≤ (completeLabeledGraph n Γ).cycleMatroid.rk (labeledEdgeSet n (1 : Γ)) := by
    rw [← identityStar_ncard (Γ := Γ) hn,
      ← (identityStar_cycleMatroid_indep (Γ := Γ) hn).rk_eq_ncard]
    exact (completeLabeledGraph n Γ).cycleMatroid.rk_mono hstar_sub
  omega

private lemma rk_labeledEdgeSet_one {n : ℕ} {Γ : Type*} [Group Γ] [Finite Γ]
    {M : Matroid (LabeledEdge n Γ)} (hn : 3 ≤ n) (hM : RespectfulLiftClass n Γ M) :
    M.rk (labeledEdgeSet n (1 : Γ)) = n - 1 := by
  let star := identityStar n Γ hn
  have hstar_cl : ∀ (j : Fin n) (hj : (⟨0, by omega⟩ : Fin n) < j),
      labeledEdge ⟨0, by omega⟩ j (ne_of_lt hj) (1 : Γ) ∈ M.closure star :=
    fun j hj ↦ M.subset_closure star (fun _ _ ↦ hM.ground_eq ▸ mem_univ _) ⟨j, hj, rfl⟩
  have hE₁_cl := labeledEdgeSet_subset_closure_of_star hn hM hstar_cl hstar_cl
  have hle : M.rk (labeledEdgeSet n (1 : Γ)) ≤ n - 1 := by
    calc M.rk (labeledEdgeSet n (1 : Γ)) ≤ M.rk (M.closure star) := M.rk_mono hE₁_cl
      _ = M.rk star := M.rk_closure_eq star
      _ ≤ star.ncard := rk_le_ncard (toFinite star)
      _ = n - 1 := identityStar_ncard hn
  have hge := hM.1.rk_le (labeledEdgeSet n (1 : Γ))
  rw [cycleMatroid_rk_labeledEdgeSet_one hn] at hge
  omega

/-- Lemma 5.1 (``): for `n ≥ 3`, `M ∈ ℳ_{n, Γ}`, and `α ≠ 1`,
`r_M(E_{α, 1}) = n` and `E_α ∩ cl_M(E_1) = ∅`. -/
theorem lemma_alpha {n : ℕ} {Γ : Type*} [Group Γ] [Finite Γ]
    {M : Matroid (LabeledEdge n Γ)} (hn : 3 ≤ n) (hM : RespectfulLiftClass n Γ M)
    {α : Γ} (hα : α ≠ 1) :
    M.rk (labeledEdgeSetOfSet n {α, 1}) = n ∧
      Disjoint (labeledEdgeSet n α) (M.closure (labeledEdgeSet n 1)) := by
  let G := completeLabeledGraph n Γ
  let v₀ : Fin n := ⟨0, by omega⟩
  let v₁ : Fin n := ⟨1, by omega⟩
  let e₀₁ : LabeledEdge n Γ := labeledEdge v₀ v₁ (Fin.ne_of_val_ne (by simp)) α
  let f₀₁ : LabeledEdge n Γ := labeledEdge v₀ v₁ (Fin.ne_of_val_ne (by simp)) (1 : Γ)
  let B : Set (LabeledEdge n Γ) := insert e₀₁ (labeledEdgeSet n (1 : Γ))
  have hE_univ : ∀ S : Set (LabeledEdge n Γ), S ⊆ M.E := fun _ _ _ ↦ hM.ground_eq ▸ mem_univ _
  have hB_span : labeledEdgeSetOfSet n {α, 1} ⊆ M.closure B := by
    have hE₁_B : labeledEdgeSet n (1 : Γ) ⊆ M.closure B :=
      (subset_insert e₀₁ _).trans (M.subset_closure B (hE_univ B))
    have hEα_B := labeledEdgeSet_subset_closure_of_zero_one hn hM hE₁_B
      (M.mem_closure_of_mem' (mem_insert e₀₁ _) (hM.ground_eq ▸ mem_univ _))
    intro e he; rw [mem_labeledEdgeSetOfSet_iff, mem_insert_iff, mem_singleton_iff] at he
    exact he.elim (fun h ↦ hEα_B ((mem_labeledEdgeSet_iff).mpr h))
      (fun h ↦ hE₁_B ((mem_labeledEdgeSet_iff).mpr h))
  have hrk_E₁ : M.rk (labeledEdgeSet n (1 : Γ)) = n - 1 := rk_labeledEdgeSet_one hn hM
  have hrk_le : M.rk (labeledEdgeSetOfSet n {α, 1}) ≤ n := by
    calc M.rk (labeledEdgeSetOfSet n {α, 1}) ≤ M.rk (M.closure B) := M.rk_mono hB_span
      _ = M.rk B := M.rk_closure_eq B
      _ ≤ M.rk (labeledEdgeSet n (1 : Γ)) + 1 :=
        rk_insert_le (M.isRkFinite_set (labeledEdgeSet n (1 : Γ))) e₀₁
      _ = n := by omega
  have he₀₁_not_cl : e₀₁ ∉ M.closure (labeledEdgeSet n (1 : Γ)) := by
    intro hmem
    have hEα_cl := labeledEdgeSet_subset_closure_of_zero_one hn hM
      (M.subset_closure (labeledEdgeSet n (1 : Γ)) (hE_univ _)) hmem
    have hEα₁_cl : labeledEdgeSetOfSet n {α, 1} ⊆ M.closure (labeledEdgeSet n (1 : Γ)) := by
      intro e he; rw [mem_labeledEdgeSetOfSet_iff, mem_insert_iff, mem_singleton_iff] at he
      exact he.elim (fun h ↦ hEα_cl ((mem_labeledEdgeSet_iff).mpr h))
        (fun h ↦ M.mem_closure_of_mem' ((mem_labeledEdgeSet_iff).mpr h) (hM.ground_eq ▸ mem_univ _))
    have hM_rk_eq : M.rk (labeledEdgeSetOfSet n {α, 1}) = n - 1 := by
      refine le_antisymm ?_ (by rw [← hrk_E₁]; exact M.rk_mono fun e he ↦
        (mem_labeledEdgeSetOfSet_iff).mpr (Or.inr ((mem_labeledEdgeSet_iff).mp he)))
      calc M.rk (labeledEdgeSetOfSet n {α, 1})
            ≤ M.rk (M.closure (labeledEdgeSet n (1 : Γ))) := M.rk_mono hEα₁_cl
          _ = M.rk (labeledEdgeSet n (1 : Γ)) := M.rk_closure_eq _
          _ = n - 1 := hrk_E₁
    have hpair_sub : ({e₀₁, f₀₁} : Set (LabeledEdge n Γ)) ⊆ labeledEdgeSetOfSet n {α, 1} := by
      rintro x (rfl | rfl)
      · exact (mem_labeledEdgeSetOfSet_iff).mpr (Or.inl rfl)
      · exact (mem_labeledEdgeSetOfSet_iff).mpr (Or.inr rfl)
    have hpair_ne : e₀₁ ≠ f₀₁ := fun hEq ↦ hα (congrArg Prod.snd hEq)
    have hM_pair : M.rk {e₀₁, f₀₁} = 2 := by
      have hind := (simple_iff_loopless_and_forall_pair_indep.mp hM.isSimple).2
        (hM.ground_eq ▸ mem_univ e₀₁) (hM.ground_eq ▸ mem_univ f₀₁)
      rw [hind.rk_eq_ncard, ncard_pair hpair_ne]
    have hG_rk_eq : G.cycleMatroid.rk (labeledEdgeSetOfSet n {α, 1}) = n - 1 := by
      refine le_antisymm ?_ ?_
      · rw [← completeLabeledGraph_cycleMatroid_rank (Γ := Γ) hn]
        exact G.cycleMatroid.rk_le_rank _
      · rw [← cycleMatroid_rk_labeledEdgeSet_one (Γ := Γ) hn]
        exact G.cycleMatroid.rk_mono fun e he ↦
          (mem_labeledEdgeSetOfSet_iff).mpr (Or.inr ((mem_labeledEdgeSet_iff).mp he))
    have hG_pair : G.cycleMatroid.rk {e₀₁, f₀₁} = 1 := by
      refine le_antisymm ?_ ?_
      · by_contra hgt
        have h2le : 2 ≤ G.cycleMatroid.rk {e₀₁, f₀₁} := by omega
        obtain ⟨I, hI⟩ := G.cycleMatroid.exists_isBasis {e₀₁, f₀₁}
        rw [hI.rk_eq_ncard] at h2le
        have hIeq : I = {e₀₁, f₀₁} := eq_of_subset_of_ncard_le hI.subset
          (by rw [ncard_pair hpair_ne]; exact h2le) (toFinite _)
        rw [hIeq, isBasis_self_iff_indep] at hI
        exact (twoCycle_isCircuit (Fin.ne_of_val_ne (by simp)) α (1 : Γ) hpair_ne).not_indep hI
      · rw [← ncard_singleton f₀₁,
          ← (cycleMatroid_completeLabeledGraph_indep_singleton f₀₁).rk_eq_ncard]
        exact G.cycleMatroid.rk_mono (singleton_subset_iff.mpr (Or.inr rfl))
    have hdiff := hM.1.rk_sub_le hpair_sub
    change G.cycleMatroid.rk (labeledEdgeSetOfSet n {α, 1}) - G.cycleMatroid.rk {e₀₁, f₀₁} ≤
      M.rk (labeledEdgeSetOfSet n {α, 1}) - M.rk {e₀₁, f₀₁} at hdiff
    omega
  refine ⟨?_, disjoint_left.mpr fun e heα hecl ↦ ?_⟩
  · have hB_rk : M.rk B = n := by
      have hins := (M.mem_closure_iff_rk_insert_eq
        (M.isRkFinite_set (labeledEdgeSet n (1 : Γ))) (hM.ground_eq ▸ mem_univ e₀₁)).not.mp
        he₀₁_not_cl
      have hle_ins := rk_insert_le (M.isRkFinite_set (labeledEdgeSet n (1 : Γ))) e₀₁
      have hge_ins := M.rk_mono (subset_insert e₀₁ (labeledEdgeSet n (1 : Γ)))
      have hB_eq : insert e₀₁ (labeledEdgeSet n (1 : Γ)) = B := rfl
      rw [hB_eq] at hins hle_ins hge_ins; omega
    have hB_sub : B ⊆ labeledEdgeSetOfSet n {α, 1} := by
      rintro x hx
      rcases mem_insert_iff.mp hx with rfl | hx₁
      · exact (mem_labeledEdgeSetOfSet_iff).mpr (Or.inl rfl)
      · exact (mem_labeledEdgeSetOfSet_iff).mpr (Or.inr ((mem_labeledEdgeSet_iff).mp hx₁))
    have hle_B := M.rk_mono hB_sub
    omega
  · have h1_mem : ∀ {i j : Fin n} (hij : i < j),
        labeledEdge i j (ne_of_lt hij) (1 : Γ) ∈ M.closure (labeledEdgeSet n (1 : Γ)) :=
      fun _ ↦ M.mem_closure_of_mem' ((mem_labeledEdgeSet_iff).mpr rfl) (hM.ground_eq ▸ mem_univ _)
    have h0b : ∀ (b : Fin n) (hb : v₀ < b),
        labeledEdge v₀ b (ne_of_lt hb) α ∈ M.closure (labeledEdgeSet n (1 : Γ)) → False := by
      intro b hb hmem_b
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hb) with hb1 | hb1
      · have hb_eq : b = v₁ := Fin.ext hb1.symm; subst hb_eq; exact he₀₁_not_cl hmem_b
      · exact he₀₁_not_cl (mem_closure_of_balancedTriangle_left hM (Fin.mk_lt_mk.mpr (by omega))
          hb1 (h1_mem hb1) (by simpa using hmem_b))
    have hlt_false : ∀ {i j : Fin n} (hij : i < j),
        labeledEdge i j (ne_of_lt hij) α ∈ M.closure (labeledEdgeSet n (1 : Γ)) → False := by
      intro i j hij hmem
      rcases Nat.eq_zero_or_pos i.val with hi0 | hi0
      · have hi_eq : i = v₀ := Fin.ext hi0; subst hi_eq; exact h0b j hij hmem
      · have hi0' : v₀ < i := hi0
        exact h0b j (hi0'.trans hij)
          (by simpa using mem_closure_of_balancedTriangle hM hi0' hij (h1_mem hi0') hmem)
    obtain ⟨i, j, hij, rfl⟩ := heα
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hlt_false hlt hecl
    · rw [labeledEdge_swap] at hecl; exact hlt_false hgt hecl

/-- Lemma 5.2 (``): for `n ≥ 3`, `M ∈ ℳ_{n, Γ}`, and `A ⊆ Γ`,
`E_{\langle A \rangle} \subseteq \mathrm{cl}_M(E_{A \cup \{1\}})`. -/
theorem lemma_generate {n : ℕ} {Γ : Type*} [Group Γ]
    {M : Matroid (LabeledEdge n Γ)} (hn : 3 ≤ n) (hM : RespectfulLiftClass n Γ M)
    (A : Set Γ) :
    labeledEdgeSetOfSet n (Subgroup.closure A : Set Γ) ⊆
      M.closure (labeledEdgeSetOfSet n (insert 1 A)) := by
  let B := labeledEdgeSetOfSet n (insert 1 A)
  let v₀ : Fin n := ⟨0, by omega⟩
  let v₁ : Fin n := ⟨1, by omega⟩
  let v₂ : Fin n := ⟨2, by omega⟩
  have h01_lt : v₀ < v₁ := Fin.mk_lt_mk.mpr (by omega)
  have h12_lt : v₁ < v₂ := Fin.mk_lt_mk.mpr (by omega)
  have hE₁ : labeledEdgeSet n (1 : Γ) ⊆ M.closure B := fun e he ↦
    M.mem_closure_of_mem' ((mem_labeledEdgeSetOfSet_iff).mpr
      (Or.inl ((mem_labeledEdgeSet_iff).mp he))) (hM.ground_eq ▸ mem_univ _)
  have hinv_step : ∀ {α : Γ}, labeledEdgeSet n α ⊆ M.closure B →
      labeledEdgeSet n α⁻¹ ⊆ M.closure B := fun hα ↦
    labeledEdgeSet_subset_closure_of_zero_one hn hM hE₁
      (mem_closure_of_balancedTriangle_left hM h01_lt h12_lt
        (hα ((mem_labeledEdgeSet_iff).mpr rfl))
        (by simpa using hE₁ ((mem_labeledEdgeSet_iff).mpr rfl)))
  have hmul_step : ∀ {α β : Γ}, labeledEdgeSet n α ⊆ M.closure B →
      labeledEdgeSet n β ⊆ M.closure B → labeledEdgeSet n (α * β) ⊆ M.closure B := fun hα hβ ↦
    labeledEdgeSet_subset_closure_of_zero_one hn hM hE₁
      (mem_closure_of_balancedTriangle_left hM h01_lt h12_lt
        ((hinv_step hβ) ((mem_labeledEdgeSet_iff).mpr rfl))
        (by simpa using hα ((mem_labeledEdgeSet_iff).mpr rfl)))
  have hclosed : ∀ γ ∈ Subgroup.closure A, labeledEdgeSet n γ ⊆ M.closure B := by
    intro γ hγ
    induction hγ using Subgroup.closure_induction with
    | mem x hx => intro e he; exact M.mem_closure_of_mem' ((mem_labeledEdgeSetOfSet_iff).mpr
        (Or.inr (((mem_labeledEdgeSet_iff).mp he) ▸ hx))) (hM.ground_eq ▸ mem_univ _)
    | one => exact hE₁
    | mul _ _ _ _ ihx ihy => exact hmul_step ihx ihy
    | inv _ _ ihx => exact hinv_step ihx
  intro e he; obtain ⟨i, j, hij, γ, hγ, rfl⟩ := he
  exact hclosed γ hγ ((mem_labeledEdgeSet_iff).mpr rfl)

end LocalLemmas

section EquivalenceAndConverse

/-- The relation `α ~ β` on `Γ \ {1}` defined by `r_M(E_{α, β, 1}) = n`. -/
@[expose]
def liftEquivRel {n : ℕ} {Γ : Type*} [Group Γ] (M : Matroid (LabeledEdge n Γ))
    (α β : {x : Γ // x ≠ 1}) : Prop :=
  M.rk (labeledEdgeSetOfSet n {α.1, β.1, 1}) = n

/-- Unfolding characterization of `liftEquivRel`. -/
theorem liftEquivRel_def {n : ℕ} {Γ : Type*} [Group Γ] (M : Matroid (LabeledEdge n Γ))
    (α β : {x : Γ // x ≠ 1}) :
    liftEquivRel M α β ↔ M.rk (labeledEdgeSetOfSet n {α.1, β.1, 1}) = n := Iff.rfl

private lemma closure_eq_of_subset_of_rk_eq {α : Type*} {M : Matroid α} [M.Finite]
    {X Y : Set α} (hXY : X ⊆ Y) (hYE : Y ⊆ M.E) (hrk : M.rk X = M.rk Y) :
    M.closure X = M.closure Y := by
  refine Subset.antisymm (M.closure_subset_closure hXY) fun e heY ↦ ?_
  by_contra heX
  have heM : e ∈ M.E := M.closure_subset_ground Y heY
  have hins := (M.mem_closure_iff_rk_insert_eq (M.isRkFinite_set X) heM).not.mp heX
  have hle_ins := rk_insert_le (M.isRkFinite_set X) e
  have hge_ins := M.rk_mono (subset_insert e X)
  have hle_Y : M.rk (insert e X) ≤ M.rk Y := by
    calc M.rk (insert e X) ≤ M.rk (M.closure Y) :=
          M.rk_mono (insert_subset heY (hXY.trans (M.subset_closure Y hYE)))
      _ = M.rk Y := M.rk_closure_eq Y
  omega

private lemma rk_eq_of_between_closure {α : Type*} {M : Matroid α} [M.Finite]
    {X Y Z : Set α} {r : ℕ} (hZX : Z ⊆ X) (hXY : X ⊆ M.closure Y)
    (hrY : M.rk Y = r) (hrZ : M.rk Z = r) : M.rk X = r := by
  have hle : M.rk X ≤ r := by
    calc M.rk X ≤ M.rk (M.closure Y) := M.rk_mono hXY
      _ = M.rk Y := M.rk_closure_eq Y
      _ = r := hrY
  exact le_antisymm hle (hrZ ▸ M.rk_mono hZX)

/-- Lemma 5.3 (``): for `n ≥ 3` and `M ∈ ℳ_{n, Γ}`, `liftEquivRel M` is an
equivalence relation on `Γ \ {1}`, and for every equivalence class `A`, `r_M(E_{A ∪ {1}}) = n` and
`A ∪ {1}` is the carrier of a subgroup of `Γ`. -/
theorem lemma_equivalence {n : ℕ} {Γ : Type*} [Group Γ] [Finite Γ]
    {M : Matroid (LabeledEdge n Γ)} (hn : 3 ≤ n) (hM : RespectfulLiftClass n Γ M) :
    Equivalence (liftEquivRel M) ∧
      (∀ (A : Set {x : Γ // x ≠ 1}), (∃ α, A = {β | liftEquivRel M α β}) →
        M.rk (labeledEdgeSetOfSet n (insert 1 (Subtype.val '' A))) = n) ∧
      (∀ (A : Set {x : Γ // x ≠ 1}), (∃ α, A = {β | liftEquivRel M α β}) →
        ∃ H : Subgroup Γ, (H : Set Γ) = insert 1 (Subtype.val '' A)) := by
  have hE_univ : ∀ S : Set (LabeledEdge n Γ), S ⊆ M.E := fun _ _ _ ↦ hM.ground_eq ▸ mem_univ _
  have hrefl : ∀ α : {x : Γ // x ≠ 1}, liftEquivRel M α α := fun α ↦ by
    have hset : ({α.1, α.1, (1 : Γ)} : Set Γ) = {α.1, 1} := by ext; simp
    rw [liftEquivRel_def, hset]; exact (lemma_alpha hn hM α.2).1
  have hsymm : ∀ {α β : {x : Γ // x ≠ 1}}, liftEquivRel M α β → liftEquivRel M β α := by
    intro α β h
    have hset : ({β.1, α.1, (1 : Γ)} : Set Γ) = {α.1, β.1, 1} := by ext; simp; tauto
    rw [liftEquivRel_def, hset]; exact h
  have htrans : ∀ {α β γ : {x : Γ // x ≠ 1}},
      liftEquivRel M α β → liftEquivRel M β γ → liftEquivRel M α γ := by
    intro α β γ hαβ hβγ
    have hβ_rk := (lemma_alpha hn hM β.2).1
    have hcl₁ := closure_eq_of_subset_of_rk_eq
      (fun e he ↦ by rw [mem_labeledEdgeSetOfSet_iff] at he ⊢; simp at he ⊢; tauto)
      (hE_univ _) (hβ_rk.trans hαβ.symm)
    have hcl₂ := closure_eq_of_subset_of_rk_eq
      (fun e he ↦ by rw [mem_labeledEdgeSetOfSet_iff] at he ⊢; simp at he ⊢; tauto)
      (hE_univ _) (hβ_rk.trans hβγ.symm)
    refine rk_eq_of_between_closure
      (fun e he ↦ by rw [mem_labeledEdgeSetOfSet_iff] at he ⊢; simp at he ⊢; tauto)
      (fun e he ↦ ?_) hβ_rk (lemma_alpha hn hM α.2).1
    rw [mem_labeledEdgeSetOfSet_iff, mem_insert_iff, mem_insert_iff, mem_singleton_iff] at he
    rcases he with h | h | h
    · rw [hcl₁]; exact M.mem_closure_of_mem'
        ((mem_labeledEdgeSetOfSet_iff).mpr (by simp [h])) (hM.ground_eq ▸ mem_univ _)
    · rw [hcl₂]; exact M.mem_closure_of_mem'
        ((mem_labeledEdgeSetOfSet_iff).mpr (by simp [h])) (hM.ground_eq ▸ mem_univ _)
    · exact M.mem_closure_of_mem'
        ((mem_labeledEdgeSetOfSet_iff).mpr (by simp [h])) (hM.ground_eq ▸ mem_univ _)
  have hrk_class : ∀ (A : Set {x : Γ // x ≠ 1}), (∃ α, A = {β | liftEquivRel M α β}) →
      M.rk (labeledEdgeSetOfSet n (insert 1 (Subtype.val '' A))) = n := by
    rintro A ⟨α, rfl⟩
    have hα_rk := (lemma_alpha hn hM α.2).1
    refine rk_eq_of_between_closure (fun e he ↦ ?_) (fun e he ↦ ?_) hα_rk hα_rk
    · rw [mem_labeledEdgeSetOfSet_iff] at he ⊢
      exact he.elim (fun h ↦ Or.inr ⟨α, hrefl α, h.symm⟩) (fun h ↦ Or.inl h)
    · rw [mem_labeledEdgeSetOfSet_iff, mem_insert_iff, mem_image] at he
      rcases he with h1 | ⟨β, hβ, he_eq⟩
      · exact M.mem_closure_of_mem'
          ((mem_labeledEdgeSetOfSet_iff).mpr (by simp [h1])) (hM.ground_eq ▸ mem_univ _)
      · have hsub : labeledEdgeSetOfSet n {α.1, 1} ⊆ labeledEdgeSetOfSet n {α.1, β.1, 1} := by
          intro x hx; rw [mem_labeledEdgeSetOfSet_iff] at hx ⊢; simp at hx ⊢; tauto
        rw [closure_eq_of_subset_of_rk_eq hsub (hE_univ _) (hα_rk.trans hβ.symm)]
        exact M.mem_closure_of_mem'
          ((mem_labeledEdgeSetOfSet_iff).mpr (by simp [← he_eq])) (hM.ground_eq ▸ mem_univ _)
  refine ⟨⟨hrefl, hsymm, htrans⟩, hrk_class, ?_⟩
  rintro A ⟨α, rfl⟩
  let A₀ : Set Γ := Subtype.val '' {β : {x : Γ // x ≠ 1} | liftEquivRel M α β}
  refine ⟨Subgroup.closure A₀, Subset.antisymm (fun x hx ↦ ?_) ?_⟩
  · by_cases hx1 : x = 1
    · exact Or.inl hx1
    · refine Or.inr ⟨⟨x, hx1⟩, ?_, rfl⟩
      have hgen := lemma_generate hn hM A₀
      refine rk_eq_of_between_closure
        (fun e he ↦ by rw [mem_labeledEdgeSetOfSet_iff] at he ⊢; simp at he ⊢; tauto)
        (fun e he ↦ ?_) (hrk_class _ ⟨α, rfl⟩) (lemma_alpha hn hM α.2).1
      rw [mem_labeledEdgeSetOfSet_iff, mem_insert_iff, mem_insert_iff, mem_singleton_iff] at he
      rcases he with h | h | h
      · exact M.mem_closure_of_mem'
          ((mem_labeledEdgeSetOfSet_iff).mpr (Or.inr ⟨α, hrefl α, h.symm⟩))
          (hM.ground_eq ▸ mem_univ _)
      · exact hgen ((mem_labeledEdgeSetOfSet_iff).mpr (h ▸ hx))
      · exact M.mem_closure_of_mem'
          ((mem_labeledEdgeSetOfSet_iff).mpr (Or.inl h)) (hM.ground_eq ▸ mem_univ _)
  · rintro x (rfl | hxA₀)
    · exact (Subgroup.closure A₀).one_mem
    · exact Subgroup.subset_closure hxA₀

private lemma rel_of_mem_zpowers {n : ℕ} {Γ : Type*} [Group Γ] [Finite Γ]
    {M : Matroid (LabeledEdge n Γ)} (hn : 3 ≤ n) (hM : RespectfulLiftClass n Γ M)
    {g x y : Γ} (hx : x ≠ 1) (hy : y ≠ 1)
    (hxH : x ∈ Subgroup.zpowers g) (hyH : y ∈ Subgroup.zpowers g) :
    liftEquivRel M ⟨x, hx⟩ ⟨y, hy⟩ := by
  have hg : g ≠ 1 := fun hg1 ↦ by
    rw [hg1, Subgroup.zpowers_one_eq_bot, Subgroup.mem_bot] at hxH; exact hx hxH
  obtain ⟨heq, _, hsubgrp⟩ := lemma_equivalence hn hM
  obtain ⟨H, hH⟩ := hsubgrp {β | liftEquivRel M ⟨g, hg⟩ β} ⟨⟨g, hg⟩, rfl⟩
  have hgH : g ∈ H := by
    rw [← SetLike.mem_coe, hH]; exact Or.inr ⟨⟨g, hg⟩, heq.refl ⟨g, hg⟩, rfl⟩
  have hx' : x ∈ (H : Set Γ) := Subgroup.zpowers_le.mpr hgH hxH
  have hy' : y ∈ (H : Set Γ) := Subgroup.zpowers_le.mpr hgH hyH
  rw [hH] at hx' hy'
  rcases hx' with rfl | ⟨x₀, hx₀, rfl⟩; · exact (hx rfl).elim
  rcases hy' with rfl | ⟨y₀, hy₀, rfl⟩; · exact (hy rfl).elim
  exact heq.trans (heq.symm hx₀) hy₀

private lemma exists_prime_order_pow {Γ : Type*} [Group Γ] [Finite Γ]
    {g : Γ} {p : ℕ} (hp : Nat.Prime p) (hdvd : p ∣ orderOf g) :
    ∃ g' : Γ, g' = g ^ (orderOf g / p) ∧ orderOf g' = p ∧ g' ≠ 1 ∧
      g' ∈ Subgroup.zpowers g := by
  let k := orderOf g / p
  have hk_mul : p * k = orderOf g := Nat.mul_div_cancel' hdvd
  have hk_pos : 0 < k := Nat.pos_of_ne_zero fun hk0 ↦ by
    rw [hk0, mul_zero] at hk_mul; exact (orderOf_pos g).ne' hk_mul.symm
  let g' : Γ := g ^ k
  have hord : orderOf g' = p := by
    rw [orderOf_pow' g (Nat.ne_of_gt hk_pos), Nat.gcd_eq_right (Nat.div_dvd_of_dvd hdvd)]
    exact Nat.div_div_self hdvd (orderOf_pos g).ne'
  have hne : g' ≠ 1 := fun h1 ↦ by rw [h1, orderOf_one] at hord; exact hp.ne_one hord.symm
  exact ⟨g', rfl, hord, hne, Subgroup.mem_zpowers_iff.mpr ⟨(k : ℤ), zpow_natCast g k⟩⟩

private lemma prime_order_mem_zpowers_mul {Γ : Type*} [CommGroup Γ]
    {a b : Γ} {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p ≠ q)
    (ha : orderOf a = p) (hb : orderOf b = q) :
    a ∈ Subgroup.zpowers (a * b) := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have hpowq : (a * b) ^ q = a ^ q := by
    rw [mul_pow, show b ^ q = 1 by rw [← hb]; exact pow_orderOf_eq_one b, mul_one]
  have hq_ne : (q : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun hdiv ↦ hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp hdiv)
  let u : ℕ := ((q : ZMod p)⁻¹).val
  have hu_mod : (q * u) % p = 1 % p :=
    (ZMod.natCast_eq_natCast_iff (q * u) 1 p).mp (by simp [u, mul_inv_cancel₀ hq_ne])
  rw [Nat.mod_eq_of_lt hp.one_lt] at hu_mod
  refine ⟨(q * u : ℕ), ?_⟩
  dsimp only
  rw [zpow_natCast, pow_mul, hpowq, ← pow_mul, ← Nat.div_add_mod (q * u) p, hu_mod,
    pow_add, pow_mul, show a ^ p = 1 by rw [← ha]; exact pow_orderOf_eq_one a,
    one_pow, one_mul, pow_one]

private lemma rel_of_prime_dvd_not_dvd {n : ℕ} {Γ : Type*} [CommGroup Γ] [Finite Γ]
    {M : Matroid (LabeledEdge n Γ)} (hn : 3 ≤ n) (hM : RespectfulLiftClass n Γ M)
    {α β : {x : Γ // x ≠ 1}} {p : ℕ} (hp : Nat.Prime p)
    (hdvd : p ∣ orderOf α.1) (hndvd : ¬ p ∣ orderOf β.1) :
    liftEquivRel M α β := by
  obtain ⟨heq, _, _⟩ := lemma_equivalence hn hM
  obtain ⟨α', _, hordα', hα'_ne, hα'_pow⟩ := exists_prime_order_pow hp hdvd
  have hα_rel : liftEquivRel M α ⟨α', hα'_ne⟩ :=
    rel_of_mem_zpowers hn hM α.2 hα'_ne (Subgroup.mem_zpowers α.1) hα'_pow
  obtain ⟨q, hq, hqdvd⟩ :=
    Nat.exists_prime_and_dvd (fun h1 ↦ β.2 (orderOf_eq_one_iff.mp h1))
  have hpq : p ≠ q := fun hEq ↦ hndvd (hEq ▸ hqdvd)
  obtain ⟨β', _, hordβ', hβ'_ne, hβ'_pow⟩ := exists_prime_order_pow hq hqdvd
  have hβ_rel : liftEquivRel M β ⟨β', hβ'_ne⟩ :=
    rel_of_mem_zpowers hn hM β.2 hβ'_ne (Subgroup.mem_zpowers β.1) hβ'_pow
  have hα'_in := prime_order_mem_zpowers_mul hp hq hpq hordα' hordβ'
  have hβ'_in : β' ∈ Subgroup.zpowers (α' * β') := by
    rw [mul_comm]; exact prime_order_mem_zpowers_mul hq hp hpq.symm hordβ' hordα'
  exact heq.trans hα_rel (heq.trans
    (rel_of_mem_zpowers hn hM hα'_ne hβ'_ne hα'_in hβ'_in) (heq.symm hβ_rel))

private lemma exists_zmod_pi_mulEquiv {p : ℕ} (hp : Nat.Prime p) (Γ : Type*) [CommGroup Γ]
    [Finite Γ] [Module (ZMod p) (Additive Γ)] :
    ∃ (j : ℕ), Nonempty (Γ ≃* Multiplicative (Fin j → ZMod p)) := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  let b := Module.finBasis (ZMod p) (Additive Γ)
  refine ⟨Module.finrank (ZMod p) (Additive Γ), ⟨
    { toFun := fun g ↦ Multiplicative.ofAdd (b.equivFun (Additive.ofMul g))
      invFun := fun v ↦ Additive.toMul (b.equivFun.symm (Multiplicative.toAdd v))
      left_inv := fun g ↦ by simp
      right_inv := fun v ↦ by
        change Multiplicative.ofAdd (b.equivFun (b.equivFun.symm (Multiplicative.toAdd v))) = v
        rw [b.equivFun.apply_symm_apply]; rfl
      map_mul' := fun g₁ g₂ ↦ by simp }⟩⟩

/-- Theorem 5.4 (``): for `n ≥ 3`, a finite abelian group `Γ`, and `M ∈ ℳ_{n, Γ}`,
if `r(M) > r(M(K_n^Γ)) + 1`, then `Γ ≅ (ℤ / pℤ)^j` for some prime `p` and integer `j ≥ 2`. -/
theorem abelian_p_group_converse {n : ℕ} {Γ : Type*} [CommGroup Γ] [Finite Γ]
    {M : Matroid (LabeledEdge n Γ)} (hn : 3 ≤ n) (hM : RespectfulLiftClass n Γ M)
    (hrk : M.rank > (completeLabeledGraph n Γ).cycleMatroid.rank + 1) :
    ∃ (p : ℕ) (j : ℕ), Nat.Prime p ∧ 2 ≤ j ∧
      Nonempty (Γ ≃* Multiplicative (Fin j → ZMod p)) := by
  have hGrk : (completeLabeledGraph n Γ).cycleMatroid.rank = n - 1 :=
    completeLabeledGraph_cycleMatroid_rank hn
  have hMrk_gt : n < M.rank := by omega
  obtain ⟨heq, hrk_class, hsubgrp⟩ := lemma_equivalence hn hM
  have hex_two : ∃ α₀ β₀ : {x : Γ // x ≠ 1}, ¬ liftEquivRel M α₀ β₀ := by
    by_contra! hall
    by_cases hne : Nonempty {x : Γ // x ≠ 1}
    · obtain ⟨α₀⟩ := hne
      have huniv : insert (1 : Γ) (Subtype.val '' {β : {x : Γ // x ≠ 1} | liftEquivRel M α₀ β}) =
          Set.univ := by
        ext x; refine ⟨fun _ ↦ mem_univ x, fun _ ↦ ?_⟩
        by_cases hx1 : x = 1; · exact Or.inl hx1
        · exact Or.inr ⟨⟨x, hx1⟩, hall α₀ ⟨x, hx1⟩, rfl⟩
      have hM_univ : labeledEdgeSetOfSet n (Set.univ : Set Γ) = M.E := by
        rw [hM.ground_eq]; ext e; simp
      have hrk_eq := hrk_class {β | liftEquivRel M α₀ β} ⟨α₀, rfl⟩
      rw [huniv, hM_univ, rk_ground] at hrk_eq; omega
    · have huniv : ∀ x : Γ, x = 1 := fun x ↦ by_contra fun hx1 ↦ hne ⟨⟨x, hx1⟩⟩
      have hM_E₁ : labeledEdgeSet n (1 : Γ) = M.E := by
        rw [hM.ground_eq]; ext e; simp [huniv e.2]
      have hrk_eq := rk_labeledEdgeSet_one hn hM
      rw [hM_E₁, rk_ground] at hrk_eq; omega
  obtain ⟨α₀, β₀, hαβ₀⟩ := hex_two
  obtain ⟨p, hp, hpdvd₀⟩ :=
    Nat.exists_prime_and_dvd (fun h1 ↦ α₀.2 (orderOf_eq_one_iff.mp h1))
  have hpow_rel : ∀ (x : {z : Γ // z ≠ 1}) (r : ℕ), Nat.Prime r → r ∣ orderOf x.1 →
      ∃ y : {z : Γ // z ≠ 1}, orderOf y.1 = r ∧ liftEquivRel M x y := by
    intro x r hr hrdvd
    obtain ⟨y, _, hy_ord, hy_ne, hy_pow⟩ := exists_prime_order_pow hr hrdvd
    exact ⟨⟨y, hy_ne⟩, hy_ord, rel_of_mem_zpowers hn hM x.2 hy_ne (Subgroup.mem_zpowers x.1) hy_pow⟩
  have honly_p : ∀ x : {z : Γ // z ≠ 1}, ∀ q : ℕ, Nat.Prime q → q ∣ orderOf x.1 → q = p := by
    intro x q hq hqdvd; by_contra hqp
    have hpdvd_β₀ : p ∣ orderOf β₀.1 := by
      by_contra hnd; exact hαβ₀ (rel_of_prime_dvd_not_dvd hn hM hp hpdvd₀ hnd)
    have hstep : ∀ {u v : {z : Γ // z ≠ 1}}, ¬ liftEquivRel M u v →
        p ∣ orderOf v.1 → q ∣ orderOf u.1 → False := by
      intro u v huv hpv hqu
      obtain ⟨a', ha'_ord, ha'_rel⟩ := hpow_rel u q hq hqu
      obtain ⟨b', hb'_ord, hb'_rel⟩ := hpow_rel v p hp hpv
      have h3 : liftEquivRel M a' b' :=
        rel_of_prime_dvd_not_dvd hn hM hq (ha'_ord ▸ dvd_refl q)
          (hb'_ord ▸ fun hdiv ↦ hqp ((Nat.prime_dvd_prime_iff_eq hq hp).mp hdiv))
      exact huv (heq.trans ha'_rel (heq.trans h3 (heq.symm hb'_rel)))
    by_cases h1 : liftEquivRel M x α₀
    · have h2 : ¬ liftEquivRel M x β₀ := fun h2 ↦ hαβ₀ (heq.trans (heq.symm h1) h2)
      exact hstep (fun h ↦ hαβ₀ (heq.symm h)) hpdvd₀
        (by by_contra hnd; exact h2 (rel_of_prime_dvd_not_dvd hn hM hq hqdvd hnd))
    · exact hstep hαβ₀ hpdvd_β₀
        (by by_contra hnd; exact h1 (rel_of_prime_dvd_not_dvd hn hM hq hqdvd hnd))
  have hord_p_of_not_rel : ∀ {y x : {z : Γ // z ≠ 1}},
      orderOf y.1 = p → ¬ liftEquivRel M y x → orderOf x.1 = p := by
    intro y x hy_ord hyx; by_contra hx_ne_p
    obtain ⟨q₁, hq₁, hq₁dvd⟩ :=
      Nat.exists_prime_and_dvd (fun h1 ↦ x.2 (orderOf_eq_one_iff.mp h1))
    have hq₁_eq : q₁ = p := honly_p x q₁ hq₁ hq₁dvd; subst hq₁_eq
    let k := orderOf x.1 / q₁
    have hk_mul : q₁ * k = orderOf x.1 := Nat.mul_div_cancel' hq₁dvd
    have hk_ne1 : k ≠ 1 := fun hk1 ↦ hx_ne_p (by rw [← hk_mul, hk1, mul_one])
    obtain ⟨q₂, hq₂, hq₂dvd⟩ := Nat.exists_prime_and_dvd hk_ne1
    have hq₂_eq : q₂ = q₁ := honly_p x q₂ hq₂ (dvd_trans hq₂dvd ⟨q₁, by rw [mul_comm, hk_mul]⟩)
    subst hq₂_eq
    let c := k / q₂
    have hc_mul : q₂ * c = k := Nat.mul_div_cancel' hq₂dvd
    obtain ⟨z, hz_eq, _, hz_ne, hz_pow⟩ := exists_prime_order_pow hp hq₁dvd
    have hxz : liftEquivRel M x ⟨z, hz_ne⟩ :=
      rel_of_mem_zpowers hn hM x.2 hz_ne (Subgroup.mem_zpowers x.1) hz_pow
    let w : Γ := y.1 * x.1
    have hw_ne : w ≠ 1 := fun hw1 ↦ by
      have hxy_inv : x.1 = y.1⁻¹ := eq_inv_of_mul_eq_one_right hw1
      rw [hxy_inv, orderOf_inv] at hx_ne_p; exact hx_ne_p hy_ord
    have hwp : w ^ q₂ = x.1 ^ q₂ := by
      rw [mul_pow, show y.1 ^ q₂ = 1 by rw [← hy_ord]; exact pow_orderOf_eq_one y.1, one_mul]
    have hz_in_w : z ∈ Subgroup.zpowers w := by
      refine ⟨((q₂ * c : ℕ) : ℤ), ?_⟩
      dsimp only; rw [zpow_natCast, pow_mul, hwp, ← pow_mul, hc_mul, hz_eq]
    have hxw : liftEquivRel M x ⟨w, hw_ne⟩ := heq.trans hxz
      (heq.symm (rel_of_mem_zpowers hn hM hw_ne hz_ne (Subgroup.mem_zpowers w) hz_in_w))
    obtain ⟨H, hH⟩ := hsubgrp {β | liftEquivRel M x β} ⟨x, rfl⟩
    have hxH : x.1 ∈ H := by rw [← SetLike.mem_coe, hH]; exact Or.inr ⟨x, heq.refl x, rfl⟩
    have hwH : w ∈ H := by rw [← SetLike.mem_coe, hH]; exact Or.inr ⟨⟨w, hw_ne⟩, hxw, rfl⟩
    have hyH : y.1 ∈ (H : Set Γ) := by
      have hy_eq : y.1 = w * x.1⁻¹ := by simp [w]
      rw [hy_eq]; exact H.mul_mem hwH (H.inv_mem hxH)
    rw [hH] at hyH
    rcases hyH with hy1 | ⟨y₀, hy₀, hy_eq⟩
    · exact y.2 hy1
    · exact hyx (heq.symm ((Subtype.ext hy_eq.symm : y = y₀) ▸ hy₀))
  obtain ⟨a, ha_ord, hα₀a⟩ := hpow_rel α₀ p hp hpdvd₀
  have haβ₀ : ¬ liftEquivRel M a β₀ := fun h ↦ hαβ₀ (heq.trans hα₀a h)
  have hβ₀_ord : orderOf β₀.1 = p := hord_p_of_not_rel ha_ord haβ₀
  have hpow_p : ∀ x : Γ, x ^ p = 1 := by
    intro x; by_cases hx1 : x = 1; · subst hx1; exact one_pow p
    have hord_x : orderOf x = p := by
      by_cases hax : liftEquivRel M a ⟨x, hx1⟩
      · exact hord_p_of_not_rel hβ₀_ord fun hbx ↦ haβ₀ (heq.trans hax (heq.symm hbx))
      · exact hord_p_of_not_rel ha_ord hax
    rw [← hord_x]; exact pow_orderOf_eq_one x
  have : Fact (Nat.Prime p) := ⟨hp⟩
  obtain ⟨j, ⟨e⟩⟩ := @exists_zmod_pi_mulEquiv p hp Γ _ _
    (AddCommGroup.zmodModule fun x ↦ by
      change Additive.ofMul ((Additive.toMul x) ^ p) = 0; rw [hpow_p]; rfl)
  have hj2 : 2 ≤ j := by
    by_contra hj_lt
    rcases Nat.le_succ_iff.mp (Nat.lt_succ_iff.mp (Nat.not_le.mp hj_lt)) with hj0 | hj1
    · have hj_eq : j = 0 := by omega
      subst hj_eq
      have hsub : Subsingleton Γ :=
        e.injective.subsingleton (β := Multiplicative (Fin 0 → ZMod p))
      exact α₀.2 (Subsingleton.elim α₀.1 1)
    · let g₀ : Γ := e.symm (Multiplicative.ofAdd fun _ ↦ (1 : ZMod p))
      have hcyc : (Subgroup.closure ({g₀} : Set Γ) : Set Γ) = Set.univ := by
        ext x; refine ⟨fun _ ↦ mem_univ x, fun _ ↦ ?_⟩
        let c : ZMod p := Multiplicative.toAdd (e x) ⟨0, by omega⟩
        have hx_eq : x = g₀ ^ c.val := by
          apply e.injective; ext i
          have hi : i = ⟨0, by omega⟩ := Fin.ext (by omega); subst hi
          change Multiplicative.toAdd (e x) ⟨0, by omega⟩ =
            Multiplicative.toAdd (e (g₀ ^ c.val)) ⟨0, by omega⟩
          rw [map_pow, toAdd_pow, e.apply_symm_apply]; simp [c]
        rw [hx_eq]
        exact Subgroup.pow_mem _ (Subgroup.subset_closure (mem_singleton g₀)) c.val
      have hgen := lemma_generate hn hM ({g₀} : Set Γ)
      have hM_univ : labeledEdgeSetOfSet n (Set.univ : Set Γ) = M.E := by
        rw [hM.ground_eq]; ext z; simp
      rw [hcyc, hM_univ] at hgen
      have hrk_le : M.rank ≤ n := by
        rw [← rk_ground]
        calc M.rk M.E ≤ M.rk (M.closure (labeledEdgeSetOfSet n (insert 1 ({g₀} : Set Γ)))) :=
              M.rk_mono hgen
          _ = M.rk (labeledEdgeSetOfSet n ({1, g₀} : Set Γ)) := by rw [M.rk_closure_eq]
          _ ≤ n := by
              by_cases hg₀ : g₀ = 1
              · have hset : ({1, g₀} : Set Γ) = {1} := by simp [hg₀]
                have hE₁ : labeledEdgeSetOfSet n ({1} : Set Γ) = labeledEdgeSet n 1 := by
                  ext z; simp
                rw [hset, hE₁, rk_labeledEdgeSet_one hn hM]; omega
              · rw [Set.pair_comm 1 g₀, (lemma_alpha hn hM hg₀).1]
      omega
  exact ⟨p, j, hp, hj2, ⟨e⟩⟩

/-- Theorem 1.4 (``): for a finite abelian group `Γ`, an integer `n ≥ 3`,
and a lift `M ∈ ℳ_{n, Γ}` of `M(K_n^Γ)`, either `Γ ≅ (ℤ / pℤ)^j` for some prime `p` and integer
`j ≥ 2`, or `M` is an elementary lift of `M(K_n^Γ)`. -/
theorem groups_converse {n : ℕ} {Γ : Type*} [CommGroup Γ] [Finite Γ]
    {M : Matroid (LabeledEdge n Γ)} (hn : 3 ≤ n) (hM : RespectfulLiftClass n Γ M) :
    (∃ (p : ℕ) (j : ℕ), Nat.Prime p ∧ 2 ≤ j ∧
      Nonempty (Γ ≃* Multiplicative (Fin j → ZMod p))) ∨
    M.IsElementaryLift (completeLabeledGraph n Γ).cycleMatroid := by
  let M₀ := (completeLabeledGraph n Γ).cycleMatroid
  rcases lt_or_ge (M₀.rank + 1) M.rank with hgt | hle
  · exact Or.inl (abelian_p_group_converse hn hM hgt)
  · refine Or.inr ⟨hM.1, ?_⟩
    rw [← M.cast_rank_eq, ← M₀.cast_rank_eq]
    exact_mod_cast hle

/-- Conjecture 5.5 (``): for every integer `n ≥ 3`, every finite group `Γ`, and
every matroid `M ∈ ℳ_{n, Γ}`, if `r(M) > r(M(K_n^Γ)) + 1`, then `Γ ≅ (ℤ / pℤ)^j` for some prime
`p` and integer `j ≥ 2`. -/
@[expose]
def GeneralGroupLiftConverseConjecture.{u} : Prop :=
  ∀ (n : ℕ) (Γ : Type u) [Group Γ] [Finite Γ] (M : Matroid (LabeledEdge n Γ)),
    3 ≤ n → RespectfulLiftClass n Γ M →
    M.rank > (completeLabeledGraph n Γ).cycleMatroid.rank + 1 →
    ∃ (p : ℕ) (j : ℕ), Nat.Prime p ∧ 2 ≤ j ∧
      Nonempty (Γ ≃* Multiplicative (Fin j → ZMod p))

/-- Unfolding characterization of `GeneralGroupLiftConverseConjecture`. -/
theorem generalGroupLiftConverseConjecture_def.{u} :
    GeneralGroupLiftConverseConjecture.{u} ↔
      ∀ (n : ℕ) (Γ : Type u) [Group Γ] [Finite Γ] (M : Matroid (LabeledEdge n Γ)),
        3 ≤ n → RespectfulLiftClass n Γ M →
        M.rank > (completeLabeledGraph n Γ).cycleMatroid.rank + 1 →
        ∃ (p : ℕ) (j : ℕ), Nat.Prime p ∧ 2 ≤ j ∧
          Nonempty (Γ ≃* Multiplicative (Fin j → ZMod p)) := Iff.rfl

end EquivalenceAndConverse

end Papers.arxiv_2104_08257

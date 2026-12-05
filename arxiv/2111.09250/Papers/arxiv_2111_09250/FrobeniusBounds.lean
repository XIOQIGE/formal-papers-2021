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

public import Papers.arxiv_2111_09250.OrderedMatrices

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Frobenius Norm Bounds (`psdness.tex` §6.7, §6.10)

Formalization of:

- `frobenius_trick_first_part` (`lem:frobenius-trick-first-part`, `psdness.tex:1336-1345`):
  `E[tr(M_α M_αᵀ)] ≤ |Aut(α)| n^{|V(α)| + |I_α|}` for proper shapes.
- `frobenius_bound_disjoint_missing` and `improper_frobenius_trick_first_part`
  (`prop:improper-frobenius-trick-first-part`, `psdness.tex:1934-1945`): expected Frobenius-norm
  bounds for arbitrary (possibly improper) augmented shapes with missing and quasi-missing edge
  indicators.
-/

public section

namespace Papers.arxiv_2111_09250

open Finset SimpleGraph Matrix Real
open scoped BigOperators

/-! ### Isolated vertices and Frobenius norm bounds (`lem:frobenius-trick-first-part`) -/

/-- Isolated interior vertices `I_α` of an augmented shape `α`: vertices outside `U_α ∪ V_α` not
incident to any Fourier edge in `α.E` (`psdness.tex:1338`). -/
@[expose]
def AugShape.isolatedVerts (α : AugShape) : Finset (Fin α.v) := by
  classical
  exact Finset.univ.filter fun x ↦ x ∉ α.U ∧ x ∉ α.V ∧ ∀ e ∈ α.E, x ∉ e.1

/-- Filter formula for `AugShape.isolatedVerts`. -/
theorem AugShape.isolatedVerts_eq (α : AugShape) :
    α.isolatedVerts =
      @Finset.filter _ (fun x ↦ x ∉ α.U ∧ x ∉ α.V ∧ ∀ e ∈ α.E, x ∉ e.1)
        (Classical.decPred _) Finset.univ := by
  classical unfold AugShape.isolatedVerts; ext; simp

/-- Proper shape obtained by replacing `α.E` with a simple edge set `S` (`S.val`), keeping
`(v, U, V, F_miss, Q_quasi)` fixed. -/
@[expose, simps]
def AugShape.withSimpleEdges (α : AugShape) (S : Finset (NonDiagEdge α.v)) : AugShape where
  v := α.v
  U := α.U
  V := α.V
  E := S.val
  F_miss := α.F_miss
  Q_quasi := α.Q_quasi

/-- Proper shape obtained by replacing `F_miss` with `F'` and clearing `Q_quasi := 0`. -/
@[expose, simps]
def AugShape.withMissingOnly (α : AugShape) (F' : Finset (NonDiagEdge α.v)) : AugShape where
  v := α.v
  U := α.U
  V := α.V
  E := α.E
  F_miss := F'
  Q_quasi := 0

/-- `pBiasedCharMultiset` on a finset's underlying multiset equals `pBiasedCharSet`. -/
theorem pBiasedCharMultiset_val_eq_set {ι : Type*}
    (p : ℝ) (S : Finset ι) (ω : ι → Bool) :
    pBiasedCharMultiset p S.val ω = pBiasedCharSet p S ω := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [pBiasedCharSet_eq_prod]
  | @insert a s ha ih =>
    rw [Finset.insert_val_of_notMem ha, pBiasedCharMultiset_cons, ih,
      pBiasedCharSet_eq_prod, pBiasedCharSet_eq_prod, Finset.prod_insert ha]

/-- `pBiasedCharMultiset` on a multiset where every factor equals `c`. -/
theorem pBiasedCharMultiset_eq_pow_of_const {ι : Type*}
    (p : ℝ) (M : Multiset ι) (ω : ι → Bool) (c : ℝ)
    (hc : ∀ e ∈ M, pBiasedChar p (ω e) = c) :
    pBiasedCharMultiset p M ω = c ^ M.card := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [pBiasedCharMultiset_cons, Multiset.card_cons, pow_succ',
      hc a (Multiset.mem_cons_self a s),
      ih (fun e he ↦ hc e (Multiset.mem_cons_of_mem he))]

/-- Pulling back `pBiasedCharMultiset` along a map. -/
theorem pBiasedCharMultiset_map {ι₁ ι₂ : Type*}
    (p : ℝ) (f : ι₁ → ι₂) (M : Multiset ι₁) (ω : ι₂ → Bool) :
    pBiasedCharMultiset p (M.map f) ω = pBiasedCharMultiset p M (fun e ↦ ω (f e)) := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, pBiasedCharMultiset_cons, pBiasedCharMultiset_cons, ih]

/-- Helper: trace of `M_α M_αᵀ` expanded as a double sum over embeddings `φ₁, φ₂ : Fin α.v ↪ Fin n`,
under `bernoulliAverage`. -/
private lemma bernoulliAverage_trace_subGraphMatrix (α : AugShape) (n d : ℕ) (p : ℝ) :
    Cslib.BitString.bernoulliAverage p (fun ω ↦
        Matrix.trace (α.subGraphMatrix n d p ω * (α.subGraphMatrix n d p ω)ᵀ)) =
      ∑ φ₁ : Fin α.v ↪ Fin n, ∑ φ₂ : Fin α.v ↪ Fin n,
        if α.U.card ≤ d ∧ α.V.card ≤ d ∧
            α.U.map φ₁ = α.U.map φ₂ ∧ α.V.map φ₁ = α.V.map φ₂ then
          Cslib.BitString.bernoulliAverage p (fun ω ↦
            (α.embed φ₁).weight p ω * (α.embed φ₂).weight p ω)
        else 0 := by
  classical
  have htr : ∀ ω : NonDiagEdge n → Bool,
      Matrix.trace (α.subGraphMatrix n d p ω * (α.subGraphMatrix n d p ω)ᵀ) =
      ∑ φ₁ : Fin α.v ↪ Fin n, ∑ φ₂ : Fin α.v ↪ Fin n,
        if α.U.card ≤ d ∧ α.V.card ≤ d ∧
            α.U.map φ₁ = α.U.map φ₂ ∧ α.V.map φ₁ = α.V.map φ₂ then
          (α.embed φ₁).weight p ω * (α.embed φ₂).weight p ω
        else 0 := fun ω ↦ by
    rw [trace_mul_transpose_eq_sum]
    have hstep : ∀ I J : SubsetsLe n d,
        α.subGraphMatrix n d p ω I J =
          ∑ φ : Fin α.v ↪ Fin n,
            if I.1 = α.U.map φ ∧ J.1 = α.V.map φ then (α.embed φ).weight p ω else 0 := fun I J ↦ by
      simp only [AugShape.subGraphMatrix_eq_sum, Matrix.sum_apply, AugRibbon.subMatrix_apply_eq]
      rfl
    simp_rw [hstep]
    have hexp : ∀ I J : SubsetsLe n d,
        (∑ φ : Fin α.v ↪ Fin n,
          if I.1 = α.U.map φ ∧ J.1 = α.V.map φ then (α.embed φ).weight p ω else 0) *
        (∑ φ : Fin α.v ↪ Fin n,
          if I.1 = α.U.map φ ∧ J.1 = α.V.map φ then (α.embed φ).weight p ω else 0) =
        ∑ φ₁ : Fin α.v ↪ Fin n, ∑ φ₂ : Fin α.v ↪ Fin n,
          (if I.1 = α.U.map φ₁ ∧ J.1 = α.V.map φ₁ ∧ I.1 = α.U.map φ₂ ∧ J.1 = α.V.map φ₂ then
            (α.embed φ₁).weight p ω * (α.embed φ₂).weight p ω else 0) := fun I J ↦ by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun φ₁ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun φ₂ _ ↦ ?_
      by_cases h1 : I.1 = α.U.map φ₁ ∧ J.1 = α.V.map φ₁ <;>
        by_cases h2 : I.1 = α.U.map φ₂ ∧ J.1 = α.V.map φ₂ <;> simp [h1, h2]
    simp_rw [hexp]
    calc ∑ I : SubsetsLe n d, ∑ J : SubsetsLe n d,
          ∑ φ₁ : Fin α.v ↪ Fin n, ∑ φ₂ : Fin α.v ↪ Fin n,
            (if I.1 = α.U.map φ₁ ∧ J.1 = α.V.map φ₁ ∧ I.1 = α.U.map φ₂ ∧ J.1 = α.V.map φ₂ then
              (α.embed φ₁).weight p ω * (α.embed φ₂).weight p ω else 0)
        = ∑ φ₁ : Fin α.v ↪ Fin n, ∑ φ₂ : Fin α.v ↪ Fin n,
            ∑ I : SubsetsLe n d, ∑ J : SubsetsLe n d,
              (if I.1 = α.U.map φ₁ ∧ J.1 = α.V.map φ₁ ∧ I.1 = α.U.map φ₂ ∧ J.1 = α.V.map φ₂ then
                (α.embed φ₁).weight p ω * (α.embed φ₂).weight p ω else 0) := by
          rw [Finset.sum_comm]
          conv_lhs => arg 2; ext J; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun φ₁ _ ↦ ?_
          rw [Finset.sum_comm]
          conv_lhs => arg 2; ext I; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
      _ = _ := by
          refine Finset.sum_congr rfl fun φ₁ _ ↦ Finset.sum_congr rfl fun φ₂ _ ↦ ?_
          by_cases hcond : α.U.card ≤ d ∧ α.V.card ≤ d ∧
              α.U.map φ₁ = α.U.map φ₂ ∧ α.V.map φ₁ = α.V.map φ₂
          · rw [ite_eq_left hcond]
            let I₀ : SubsetsLe n d := ⟨α.U.map φ₁, by simpa using hcond.1⟩
            let J₀ : SubsetsLe n d := ⟨α.V.map φ₁, by simpa using hcond.2.1⟩
            rw [Finset.sum_eq_single I₀]
            · rw [Finset.sum_eq_single J₀]
              · simp [I₀, J₀, hcond.2.2.1, hcond.2.2.2]
              · intro J _ hne; exact ite_eq_right fun h ↦ hne (Subtype.ext h.2.1)
              · intro h; exact (h (Finset.mem_univ _)).elim
            · intro I _ hne
              exact Finset.sum_eq_zero fun J _ ↦ ite_eq_right fun h ↦ hne (Subtype.ext h.1)
            · intro h; exact (h (Finset.mem_univ _)).elim
          · rw [ite_eq_right hcond]
            refine Finset.sum_eq_zero fun I _ ↦ Finset.sum_eq_zero fun J _ ↦ ite_eq_right fun h ↦ ?_
            have hU : α.U.card ≤ d := by
              have := I.2; rw [h.1, Finset.card_map] at this; exact this
            have hV : α.V.card ≤ d := by
              have := J.2; rw [h.2.1, Finset.card_map] at this; exact this
            exact hcond ⟨hU, hV, h.1.symm.trans h.2.2.1, h.2.1.symm.trans h.2.2.2⟩
  simp_rw [htr]
  unfold Cslib.BitString.bernoulliAverage
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun φ₁ _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun φ₂ _ ↦ ?_
  split_ifs <;> simp

/-- Helper: counting embeddings `φ₂ : Fin α.v ↪ Fin n` matching `φ₁` on `(U, V, E)` for a proper
shape `α` (`α.E.Nodup`) whose `F_miss, Q_quasi` are preserved by any `(U, V, E)`-automorphism
(either `F_miss = ∅ ∧ Q_quasi = 0` or `IsPermissibleShape D_SoS`): at most
`|Aut(α)| * n ^ |I_α|`. -/
private lemma card_matching_emb_aut_le {n : ℕ} (α : AugShape) (φ₁ : Fin α.v ↪ Fin n)
    (hproper : α.E.Nodup)
    (hFQ_auto : ∀ σ : Equiv.Perm (Fin α.v),
      α.U.map σ.toEmbedding = α.U → α.V.map σ.toEmbedding = α.V →
      α.E.map (mapNonDiagEdge σ.toEmbedding) = α.E →
      α.F_miss.map (mapNonDiagEdgeEmb σ.toEmbedding) = α.F_miss ∧
      α.Q_quasi.map (fun S ↦ S.map (mapNonDiagEdgeEmb σ.toEmbedding)) = α.Q_quasi) :
    (Finset.univ.filter fun φ₂ : Fin α.v ↪ Fin n ↦
      α.U.map φ₂ = α.U.map φ₁ ∧ α.V.map φ₂ = α.V.map φ₁ ∧
      α.edgeSupport.map (mapNonDiagEdgeEmb φ₂) = α.edgeSupport.map (mapNonDiagEdgeEmb φ₁)).card ≤
      Fintype.card α.autGroup * n ^ α.isolatedVerts.card := by
  classical
  let nonIso : Finset (Fin α.v) := Finset.univ \ α.isolatedVerts
  have hmaps : ∀ φ₂ : Fin α.v ↪ Fin n,
      α.U.map φ₂ = α.U.map φ₁ → α.V.map φ₂ = α.V.map φ₁ →
      α.edgeSupport.map (mapNonDiagEdgeEmb φ₂) = α.edgeSupport.map (mapNonDiagEdgeEmb φ₁) →
      ∀ x ∈ nonIso, ∃ y ∈ nonIso, φ₂ x = φ₁ y := by
    intro φ₂ hU hV hE x hx
    have hxni : ¬ (x ∉ α.U ∧ x ∉ α.V ∧ ∀ e ∈ α.E, x ∉ e.1) := by
      simpa [nonIso, AugShape.isolatedVerts] using hx
    by_cases hxU : x ∈ α.U
    · have hm : φ₂ x ∈ α.U.map φ₁ := hU ▸ Finset.mem_map_of_mem φ₂ hxU
      obtain ⟨y, hyU, hyEq⟩ := Finset.mem_map.mp hm
      exact ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [AugShape.isolatedVerts, hyU]⟩,
        hyEq.symm⟩
    · by_cases hxV : x ∈ α.V
      · have hm : φ₂ x ∈ α.V.map φ₁ := hV ▸ Finset.mem_map_of_mem φ₂ hxV
        obtain ⟨y, hyV, hyEq⟩ := Finset.mem_map.mp hm
        exact ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [AugShape.isolatedVerts, hyV]⟩,
          hyEq.symm⟩
      · push Not at hxni
        obtain ⟨e, heE, hxe⟩ := hxni hxU hxV
        have he_supp : e ∈ α.edgeSupport := Multiset.mem_toFinset.mpr heE
        have hm : mapNonDiagEdgeEmb φ₂ e ∈ α.edgeSupport.map (mapNonDiagEdgeEmb φ₁) :=
          hE ▸ Finset.mem_map_of_mem _ he_supp
        obtain ⟨e', he's, he'Eq⟩ := Finset.mem_map.mp hm
        have hmem2 : φ₂ x ∈ (mapNonDiagEdge φ₂ e).1 :=
          (mem_mapNonDiagEdge_iff φ₂ e (φ₂ x)).mpr ⟨x, hxe, rfl⟩
        have hmem1 : φ₂ x ∈ (mapNonDiagEdge φ₁ e').1 := by
          have : mapNonDiagEdge φ₁ e' = mapNonDiagEdge φ₂ e := he'Eq
          rwa [this]
        obtain ⟨y, hye', hyEq⟩ := (mem_mapNonDiagEdge_iff φ₁ e' (φ₂ x)).mp hmem1
        have he'E : e' ∈ α.E := Multiset.mem_toFinset.mp he's
        refine ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩, hyEq.symm⟩
        simp only [AugShape.isolatedVerts, Finset.mem_filter, Finset.mem_univ, true_and, not_and,
          not_forall, not_not]
        exact fun _ _ ↦ ⟨e', he'E, hye'⟩
  have hbuild : ∀ φ₂ ∈ Finset.univ.filter (fun φ₂ : Fin α.v ↪ Fin n ↦
        α.U.map φ₂ = α.U.map φ₁ ∧ α.V.map φ₂ = α.V.map φ₁ ∧
        α.edgeSupport.map (mapNonDiagEdgeEmb φ₂) = α.edgeSupport.map (mapNonDiagEdgeEmb φ₁)),
      ∃ σ : α.autGroup, ∀ x ∈ nonIso, φ₁ (σ.1 x) = φ₂ x := by
    intro φ₂ hφ₂
    obtain ⟨hU, hV, hE⟩ := (Finset.mem_filter.mp hφ₂).2
    let fNon : nonIso → nonIso := fun ⟨x, hx⟩ ↦
      ⟨Classical.choose (hmaps φ₂ hU hV hE x hx),
        (Classical.choose_spec (hmaps φ₂ hU hV hE x hx)).1⟩
    have hfNon_spec : ∀ x : nonIso, φ₁ (fNon x).1 = φ₂ x.1 := fun x ↦
      (Classical.choose_spec (hmaps φ₂ hU hV hE x.1 x.2)).2.symm
    have hfNon_bij : Function.Bijective fNon :=
      (Fintype.bijective_iff_injective_and_card fNon).mpr
        ⟨fun x₁ x₂ hEq ↦ Subtype.ext (φ₂.injective
          ((hfNon_spec x₁).symm.trans ((congrArg (fun y : nonIso ↦ φ₁ y.1) hEq).trans
            (hfNon_spec x₂)))), rfl⟩
    let eNon : nonIso ≃ nonIso := Equiv.ofBijective fNon hfNon_bij
    let σFun : Fin α.v → Fin α.v := fun x ↦
      if hx : x ∈ nonIso then (eNon ⟨x, hx⟩).1 else x
    have hσ_bij : Function.Bijective σFun :=
      (Fintype.bijective_iff_injective_and_card σFun).mpr ⟨fun x₁ x₂ hEq ↦ by
        by_cases h1 : x₁ ∈ nonIso <;> by_cases h2 : x₂ ∈ nonIso
        · simp only [σFun, h1, h2, ↓reduceDIte] at hEq
          exact congrArg Subtype.val (eNon.injective (Subtype.ext hEq))
        · simp only [σFun, h1, h2, ↓reduceDIte] at hEq
          exact (h2 (hEq ▸ (eNon ⟨x₁, h1⟩).2)).elim
        · simp only [σFun, h1, h2, ↓reduceDIte] at hEq
          exact (h1 (hEq.symm ▸ (eNon ⟨x₂, h2⟩).2)).elim
        · simpa only [σFun, h1, h2, ↓reduceDIte] using hEq, rfl⟩
    let σ : Equiv.Perm (Fin α.v) := Equiv.ofBijective σFun hσ_bij
    have hσ_non : ∀ x ∈ nonIso, φ₁ (σ x) = φ₂ x := fun x hx ↦ by
      have h1 : σ x = (fNon ⟨x, hx⟩).1 := by simp [σ, σFun, eNon, hx]
      rw [h1]; exact hfNon_spec ⟨x, hx⟩
    have hσU : α.U.map σ.toEmbedding = α.U := by
      apply Finset.map_injective φ₁
      rw [Finset.map_map, ← hU]
      ext z; simp only [Finset.mem_map, Function.Embedding.trans_apply, Equiv.coe_toEmbedding]
      refine exists_congr fun x ↦ and_congr_right fun hxU ↦ ?_
      have hxni : x ∈ nonIso :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [AugShape.isolatedVerts, hxU]⟩
      rw [hσ_non x hxni]
    have hσV : α.V.map σ.toEmbedding = α.V := by
      apply Finset.map_injective φ₁
      rw [Finset.map_map, ← hV]
      ext z; simp only [Finset.mem_map, Function.Embedding.trans_apply, Equiv.coe_toEmbedding]
      refine exists_congr fun x ↦ and_congr_right fun hxV ↦ ?_
      have hxni : x ∈ nonIso :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [AugShape.isolatedVerts, hxV]⟩
      rw [hσ_non x hxni]
    have hσE : α.E.map (mapNonDiagEdge σ.toEmbedding) = α.E := by
      have hnd1 : (α.E.map (mapNonDiagEdge σ.toEmbedding)).Nodup :=
        Multiset.Nodup.map (mapNonDiagEdge_injective _) hproper
      rw [Multiset.Nodup.ext hnd1 hproper]
      intro ed
      have hmap_edge : ∀ e ∈ α.E,
          mapNonDiagEdge φ₁ (mapNonDiagEdge σ.toEmbedding e) = mapNonDiagEdge φ₂ e := by
        intro e he
        rcases he_eq : e with ⟨s2, hnd⟩
        induction s2 using Sym2.ind with
        | _ a b =>
          have hab : a ≠ b := Sym2.mk_isDiag_iff.not.mp hnd
          have ha : a ∈ nonIso := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
            simp only [AugShape.isolatedVerts, Finset.mem_filter, Finset.mem_univ, true_and,
              not_and, not_forall, not_not]
            exact fun _ _ ↦ ⟨e, he, he_eq ▸ Sym2.mem_mk_left a b⟩⟩
          have hb : b ∈ nonIso := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
            simp only [AugShape.isolatedVerts, Finset.mem_filter, Finset.mem_univ, true_and,
              not_and, not_forall, not_not]
            exact fun _ _ ↦ ⟨e, he, he_eq ▸ Sym2.mem_mk_right a b⟩⟩
          rw [mapNonDiagEdge_mk σ.toEmbedding hab,
            mapNonDiagEdge_mk φ₁ (fun h ↦ hab (σ.toEmbedding.injective h)),
            mapNonDiagEdge_mk φ₂ hab]
          apply Subtype.ext; change s(φ₁ (σ a), φ₁ (σ b)) = s(φ₂ a, φ₂ b)
          rw [hσ_non a ha, hσ_non b hb]
      constructor
      · rintro h
        obtain ⟨e, he, rfl⟩ := Multiset.mem_map.mp h
        have hmem1 : mapNonDiagEdgeEmb φ₁ (mapNonDiagEdge σ.toEmbedding e) ∈
            α.edgeSupport.map (mapNonDiagEdgeEmb φ₁) := by
          rw [← hE]
          exact Finset.mem_map.mpr ⟨e, Multiset.mem_toFinset.mpr he, (hmap_edge e he).symm⟩
        obtain ⟨e', he', hEq⟩ := Finset.mem_map.mp hmem1
        have hEq' : e' = mapNonDiagEdge σ.toEmbedding e :=
          (mapNonDiagEdgeEmb φ₁).injective hEq
        exact hEq' ▸ Multiset.mem_toFinset.mp he'
      · intro hed
        have hmem2 : mapNonDiagEdgeEmb φ₁ ed ∈ α.edgeSupport.map (mapNonDiagEdgeEmb φ₂) := by
          rw [hE]; exact Finset.mem_map_of_mem _ (Multiset.mem_toFinset.mpr hed)
        obtain ⟨e, he, hEq⟩ := Finset.mem_map.mp hmem2
        have heE : e ∈ α.E := Multiset.mem_toFinset.mp he
        have hEq' : mapNonDiagEdge σ.toEmbedding e = ed :=
          mapNonDiagEdge_injective φ₁ ((hmap_edge e heE).trans hEq)
        exact Multiset.mem_map.mpr ⟨e, heE, hEq'⟩
    obtain ⟨hσF, hσQ⟩ := hFQ_auto σ hσU hσV hσE
    exact ⟨⟨σ, hσU, hσV, hσE, hσF, hσQ⟩, hσ_non⟩
  -- Inject the filter into `α.autGroup × (α.isolatedVerts → Fin n)`!
  let enc : {φ₂ : Fin α.v ↪ Fin n // φ₂ ∈ Finset.univ.filter fun φ₂ ↦
        α.U.map φ₂ = α.U.map φ₁ ∧ α.V.map φ₂ = α.V.map φ₁ ∧
        α.edgeSupport.map (mapNonDiagEdgeEmb φ₂) = α.edgeSupport.map (mapNonDiagEdgeEmb φ₁)} →
      α.autGroup × (α.isolatedVerts → Fin n) :=
    fun ⟨φ₂, hφ₂⟩ ↦ (Classical.choose (hbuild φ₂ hφ₂), fun x ↦ φ₂ x.1)
  have henc_inj : Function.Injective enc := fun ⟨φa, ha⟩ ⟨φb, hb⟩ hEq ↦ by
    apply Subtype.ext; apply Function.Embedding.ext; intro x
    by_cases hx : x ∈ nonIso
    · have h1 := Classical.choose_spec (hbuild φa ha) x hx
      have h2 := Classical.choose_spec (hbuild φb hb) x hx
      have hσEq : Classical.choose (hbuild φa ha) = Classical.choose (hbuild φb hb) :=
        congrArg Prod.fst hEq
      rw [← h1, ← h2, hσEq]
    · have hxi : x ∈ α.isolatedVerts := by
        by_contra hnot; exact hx (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩)
      exact congrArg (fun p : α.autGroup × (α.isolatedVerts → Fin n) ↦ p.2 ⟨x, hxi⟩) hEq
  calc (Finset.univ.filter fun φ₂ : Fin α.v ↪ Fin n ↦
          α.U.map φ₂ = α.U.map φ₁ ∧ α.V.map φ₂ = α.V.map φ₁ ∧
          α.edgeSupport.map (mapNonDiagEdgeEmb φ₂) = α.edgeSupport.map (mapNonDiagEdgeEmb φ₁)).card
      ≤ Fintype.card (α.autGroup × (α.isolatedVerts → Fin n)) := by
        have := Fintype.card_le_of_injective enc henc_inj
        simpa only [Fintype.card_coe] using this
    _ = Fintype.card α.autGroup * n ^ α.isolatedVerts.card := by
        simp [Fintype.card_prod, Fintype.card_pi, Finset.prod_const]

/-- **Lemma (`lem:frobenius-trick-first-part`, `psdness.tex:1336-1345`)**:
for any proper shape `α` (`α.E.Nodup`) with `α.F_miss = ∅` and `α.Q_quasi = 0` and any `0 < p < 1`,
`E[tr(M_α M_αᵀ)] ≤ |Aut(α)| n^{|V(α)| + |I_α|}`. -/
theorem frobenius_trick_first_part {n d : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (α : AugShape) (hproper : α.E.Nodup) (hF : α.F_miss = ∅) (hQ : α.Q_quasi = 0) :
    Cslib.BitString.bernoulliAverage p (fun ω ↦
        Matrix.trace (α.subGraphMatrix n d p ω * (α.subGraphMatrix n d p ω)ᵀ)) ≤
      (Fintype.card α.autGroup : ℝ) * (n : ℝ) ^ (α.v + α.isolatedVerts.card) := by
  classical
  rw [bernoulliAverage_trace_subGraphMatrix]
  have hcard_emb : Fintype.card (Fin α.v ↪ Fin n) ≤ n ^ α.v := by
    have := Fintype.card_le_of_injective (fun φ : Fin α.v ↪ Fin n ↦ (φ : Fin α.v → Fin n))
      (fun _ _ h ↦ Function.Embedding.ext (congrFun h))
    simpa [Fintype.card_fun] using this
  have hinner : ∀ φ₁ : Fin α.v ↪ Fin n,
      ∑ φ₂ : Fin α.v ↪ Fin n,
        (if α.U.card ≤ d ∧ α.V.card ≤ d ∧
            α.U.map φ₁ = α.U.map φ₂ ∧ α.V.map φ₁ = α.V.map φ₂ then
          Cslib.BitString.bernoulliAverage p (fun ω ↦
            (α.embed φ₁).weight p ω * (α.embed φ₂).weight p ω) else 0) ≤
      (Fintype.card α.autGroup : ℝ) * (n : ℝ) ^ α.isolatedVerts.card := by
    intro φ₁
    let Mset := Finset.univ.filter fun φ₂ : Fin α.v ↪ Fin n ↦
      α.U.map φ₂ = α.U.map φ₁ ∧ α.V.map φ₂ = α.V.map φ₁ ∧
      α.edgeSupport.map (mapNonDiagEdgeEmb φ₂) = α.edgeSupport.map (mapNonDiagEdgeEmb φ₁)
    have hterm : ∀ φ₂ : Fin α.v ↪ Fin n,
        (if α.U.card ≤ d ∧ α.V.card ≤ d ∧
            α.U.map φ₁ = α.U.map φ₂ ∧ α.V.map φ₁ = α.V.map φ₂ then
          Cslib.BitString.bernoulliAverage p (fun ω ↦
            (α.embed φ₁).weight p ω * (α.embed φ₂).weight p ω) else 0) ≤
        if φ₂ ∈ Mset then 1 else 0 := by
      intro φ₂
      have hw : ∀ φ : Fin α.v ↪ Fin n, ∀ ω,
          (α.embed φ).weight p ω =
            pBiasedCharSet p (α.edgeSupport.map (mapNonDiagEdgeEmb φ)) ω *
              indSetIndicator ∅ ω := fun φ ω ↦ by
        simp only [AugRibbon.weight_eq,
          AugShape.embed_E, AugShape.embed_F_miss, AugShape.embed_Q_quasi, hF, hQ,
          Finset.map_empty, Multiset.map_zero,
          Multiset.prod_zero, mul_one]
        congr 1
        have hEq : α.E.map (mapNonDiagEdge φ) = (α.edgeSupport.map (mapNonDiagEdgeEmb φ)).val := by
          have h1 : α.E = α.edgeSupport.val :=
            (Multiset.dedup_eq_self.mpr hproper).symm.trans (Multiset.toFinset_val _).symm
          rw [h1, Finset.map_val]; rfl
        rw [hEq]
        exact pBiasedCharMultiset_val_eq_set _ _ _
      have hpair := bernoulliAverage_pair_proper_bound hp0 hp1
        (α.edgeSupport.map (mapNonDiagEdgeEmb φ₁)) ∅
        (α.edgeSupport.map (mapNonDiagEdgeEmb φ₂)) ∅
      by_cases hcond : α.U.card ≤ d ∧ α.V.card ≤ d ∧
          α.U.map φ₁ = α.U.map φ₂ ∧ α.V.map φ₁ = α.V.map φ₂
      · rw [ite_eq_left hcond]
        by_cases hEeq : α.edgeSupport.map (mapNonDiagEdgeEmb φ₂) =
            α.edgeSupport.map (mapNonDiagEdgeEmb φ₁)
        · have hm : φ₂ ∈ Mset := Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hcond.2.2.1.symm, hcond.2.2.2.symm, hEeq⟩
          simp only [hm, ↓reduceIte]
          have hrew : (fun ω ↦ (α.embed φ₁).weight p ω * (α.embed φ₂).weight p ω) =
              (fun ω ↦ pBiasedCharSet p (α.edgeSupport.map (mapNonDiagEdgeEmb φ₁)) ω *
                indSetIndicator ∅ ω *
                (pBiasedCharSet p (α.edgeSupport.map (mapNonDiagEdgeEmb φ₂)) ω *
                  indSetIndicator ∅ ω)) := funext fun ω ↦ by rw [hw φ₁ ω, hw φ₂ ω]
          rw [hrew]
          exact le_trans (le_abs_self _) hpair.1
        · have hnot : φ₂ ∉ Mset := fun hm ↦ hEeq (Finset.mem_filter.mp hm).2.2.2
          simp only [hnot, ↓reduceIte]
          have hex : ∃ e, ((e ∈ α.edgeSupport.map (mapNonDiagEdgeEmb φ₁) ∧
              e ∉ α.edgeSupport.map (mapNonDiagEdgeEmb φ₂)) ∨
              (e ∈ α.edgeSupport.map (mapNonDiagEdgeEmb φ₂) ∧
              e ∉ α.edgeSupport.map (mapNonDiagEdgeEmb φ₁))) ∧ e ∉ (∅ : Finset _) ∧
              e ∉ (∅ : Finset _) := by
            by_contra hno; push Not at hno
            apply hEeq; ext e
            constructor
            · intro h2; by_contra h1
              exact Finset.notMem_empty e (hno e (Or.inr ⟨h2, h1⟩) (Finset.notMem_empty _))
            · intro h1; by_contra h2
              exact Finset.notMem_empty e (hno e (Or.inl ⟨h1, h2⟩) (Finset.notMem_empty _))
          have hrew : (fun ω ↦ (α.embed φ₁).weight p ω * (α.embed φ₂).weight p ω) =
              (fun ω ↦ pBiasedCharSet p (α.edgeSupport.map (mapNonDiagEdgeEmb φ₁)) ω *
                indSetIndicator ∅ ω *
                (pBiasedCharSet p (α.edgeSupport.map (mapNonDiagEdgeEmb φ₂)) ω *
                  indSetIndicator ∅ ω)) := funext fun ω ↦ by rw [hw φ₁ ω, hw φ₂ ω]
          rw [hrew, hpair.2 hex]
      · rw [ite_eq_right hcond]; split_ifs <;> norm_num
    calc _ ≤ ∑ φ₂ : Fin α.v ↪ Fin n, (if φ₂ ∈ Mset then (1 : ℝ) else 0) :=
            Finset.sum_le_sum fun φ₂ _ ↦ hterm φ₂
      _ = (Mset.card : ℝ) := by simp
      _ ≤ (Fintype.card α.autGroup : ℝ) * (n : ℝ) ^ α.isolatedVerts.card := by
            have hcnt := card_matching_emb_aut_le α φ₁ hproper (fun σ _ _ _ ↦ by
              simp [hF, hQ])
            exact_mod_cast hcnt
  calc ∑ φ₁ : Fin α.v ↪ Fin n, _
      ≤ ∑ _φ₁ : Fin α.v ↪ Fin n,
          ((Fintype.card α.autGroup : ℝ) * (n : ℝ) ^ α.isolatedVerts.card) :=
        Finset.sum_le_sum fun φ₁ _ ↦ hinner φ₁
    _ = (Fintype.card (Fin α.v ↪ Fin n) : ℝ) *
          ((Fintype.card α.autGroup : ℝ) * (n : ℝ) ^ α.isolatedVerts.card) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ ((n : ℝ) ^ α.v) * ((Fintype.card α.autGroup : ℝ) * (n : ℝ) ^ α.isolatedVerts.card) := by
        gcongr; exact_mod_cast hcard_emb
    _ = (Fintype.card α.autGroup : ℝ) * (n : ℝ) ^ (α.v + α.isolatedVerts.card) := by
        rw [pow_add]; ring

/-- Helper: counting embeddings `φ₂ : Fin α.v ↪ Fin n` matching `φ₁` on `(U, V)` whose non-isolated
vertices land inside `Finset.univ.map φ₁`: at most `|U ∩ V|! * |V|^{|V \ (U ∩ V)|} * n^{|I|}`. -/
private lemma card_matching_emb_general_le {n : ℕ} (α : AugShape) (φ₁ : Fin α.v ↪ Fin n) :
    (Finset.univ.filter fun φ₂ : Fin α.v ↪ Fin n ↦
      α.U.map φ₂ = α.U.map φ₁ ∧ α.V.map φ₂ = α.V.map φ₁ ∧
      ∀ x : Fin α.v, x ∉ α.isolatedVerts → φ₂ x ∈ Finset.univ.map φ₁).card ≤
      (α.U ∩ α.V).card.factorial * α.v ^ (α.v - (α.U ∩ α.V).card) * n ^ α.isolatedVerts.card := by
  classical
  let midSet : Finset (Fin α.v) := (Finset.univ \ (α.U ∩ α.V)) \ α.isolatedVerts
  -- Inject into `(↥(α.U ∩ α.V) ≃ ↥(α.U ∩ α.V)) × (midSet → Fin α.v) × (α.isolatedVerts → Fin n)`.
  have hUV : ∀ φ₂ : Fin α.v ↪ Fin n, α.U.map φ₂ = α.U.map φ₁ → α.V.map φ₂ = α.V.map φ₁ →
      (α.U ∩ α.V).map φ₂ = (α.U ∩ α.V).map φ₁ := fun φ₂ hU hV ↦ by
    ext z; simp only [Finset.mem_map, Finset.mem_inter]
    constructor
    · rintro ⟨x, ⟨hxU, hxV⟩, rfl⟩
      have h1 : φ₂ x ∈ α.U.map φ₁ := hU ▸ Finset.mem_map_of_mem φ₂ hxU
      have h2 : φ₂ x ∈ α.V.map φ₁ := hV ▸ Finset.mem_map_of_mem φ₂ hxV
      obtain ⟨y₁, hy₁, hEq1⟩ := Finset.mem_map.mp h1
      obtain ⟨y₂, hy₂, hEq2⟩ := Finset.mem_map.mp h2
      exact ⟨y₁, ⟨hy₁, φ₁.injective (hEq1.trans hEq2.symm) ▸ hy₂⟩, hEq1⟩
    · rintro ⟨y, ⟨hyU, hyV⟩, rfl⟩
      have h1 : φ₁ y ∈ α.U.map φ₂ := hU.symm ▸ Finset.mem_map_of_mem φ₁ hyU
      have h2 : φ₁ y ∈ α.V.map φ₂ := hV.symm ▸ Finset.mem_map_of_mem φ₁ hyV
      obtain ⟨x₁, hx₁, hEq1⟩ := Finset.mem_map.mp h1
      obtain ⟨x₂, hx₂, hEq2⟩ := Finset.mem_map.mp h2
      exact ⟨x₁, ⟨hx₁, φ₂.injective (hEq1.trans hEq2.symm) ▸ hx₂⟩, hEq1⟩
  have hbuild : ∀ φ₂ ∈ Finset.univ.filter (fun φ₂ : Fin α.v ↪ Fin n ↦
        α.U.map φ₂ = α.U.map φ₁ ∧ α.V.map φ₂ = α.V.map φ₁ ∧
        ∀ x : Fin α.v, x ∉ α.isolatedVerts → φ₂ x ∈ Finset.univ.map φ₁),
      ∃ (perm : Equiv.Perm ↥(α.U ∩ α.V)) (g : midSet → Fin α.v),
        (∀ x : ↥(α.U ∩ α.V), φ₁ (perm x).1 = φ₂ x.1) ∧
        (∀ x : midSet, φ₁ (g x) = φ₂ x.1) := by
    intro φ₂ hφ₂
    obtain ⟨hU, hV, hni⟩ := (Finset.mem_filter.mp hφ₂).2
    have hUVeq := hUV φ₂ hU hV
    have hUV_ex : ∀ x : ↥(α.U ∩ α.V), ∃ y : ↥(α.U ∩ α.V), φ₁ y.1 = φ₂ x.1 := fun x ↦ by
      have hm : φ₂ x.1 ∈ (α.U ∩ α.V).map φ₁ := hUVeq ▸ Finset.mem_map_of_mem φ₂ x.2
      obtain ⟨y, hy, hEq⟩ := Finset.mem_map.mp hm
      exact ⟨⟨y, hy⟩, hEq⟩
    let permFun : ↥(α.U ∩ α.V) → ↥(α.U ∩ α.V) := fun x ↦ Classical.choose (hUV_ex x)
    have hperm_spec : ∀ x : ↥(α.U ∩ α.V), φ₁ (permFun x).1 = φ₂ x.1 := fun x ↦
      Classical.choose_spec (hUV_ex x)
    have hperm_bij : Function.Bijective permFun :=
      (Fintype.bijective_iff_injective_and_card permFun).mpr
        ⟨fun x₁ x₂ hEq ↦ Subtype.ext (φ₂.injective
          ((hperm_spec x₁).symm.trans ((congrArg (fun y : ↥(α.U ∩ α.V) ↦ φ₁ y.1) hEq).trans
            (hperm_spec x₂)))), rfl⟩
    have hmid_ex : ∀ x : midSet, ∃ y : Fin α.v, φ₁ y = φ₂ x.1 := fun x ↦ by
      have hnotI : x.1 ∉ α.isolatedVerts := (Finset.mem_sdiff.mp x.2).2
      obtain ⟨y, _, hEq⟩ := Finset.mem_map.mp (hni x.1 hnotI)
      exact ⟨y, hEq⟩
    exact ⟨Equiv.ofBijective permFun hperm_bij, fun x ↦ Classical.choose (hmid_ex x), hperm_spec,
      fun x ↦ Classical.choose_spec (hmid_ex x)⟩
  let enc : {φ₂ : Fin α.v ↪ Fin n // φ₂ ∈ Finset.univ.filter fun φ₂ ↦
        α.U.map φ₂ = α.U.map φ₁ ∧ α.V.map φ₂ = α.V.map φ₁ ∧
        ∀ x : Fin α.v, x ∉ α.isolatedVerts → φ₂ x ∈ Finset.univ.map φ₁} →
      Equiv.Perm ↥(α.U ∩ α.V) × (midSet → Fin α.v) × (α.isolatedVerts → Fin n) :=
    fun ⟨φ₂, hφ₂⟩ ↦
      (Classical.choose (hbuild φ₂ hφ₂), Classical.choose (Classical.choose_spec (hbuild φ₂ hφ₂)),
        fun x ↦ φ₂ x.1)
  have henc_inj : Function.Injective enc := fun ⟨φa, ha⟩ ⟨φb, hb⟩ hEq ↦ by
    apply Subtype.ext; apply Function.Embedding.ext; intro x
    by_cases hxUV : x ∈ α.U ∩ α.V
    · have ha1 := (Classical.choose_spec (Classical.choose_spec (hbuild φa ha))).1 ⟨x, hxUV⟩
      have hb1 := (Classical.choose_spec (Classical.choose_spec (hbuild φb hb))).1 ⟨x, hxUV⟩
      have hpermEq : Classical.choose (hbuild φa ha) = Classical.choose (hbuild φb hb) :=
        congrArg Prod.fst hEq
      rw [← ha1, ← hb1, hpermEq]
    · by_cases hxI : x ∈ α.isolatedVerts
      · exact congrArg (fun p ↦ p.2.2 ⟨x, hxI⟩) hEq
      · have hxm : x ∈ midSet := Finset.mem_sdiff.mpr
          ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxUV⟩, hxI⟩
        have ha2 := (Classical.choose_spec (Classical.choose_spec (hbuild φa ha))).2 ⟨x, hxm⟩
        have hb2 := (Classical.choose_spec (Classical.choose_spec (hbuild φb hb))).2 ⟨x, hxm⟩
        have hgEq : Classical.choose (Classical.choose_spec (hbuild φa ha)) =
            Classical.choose (Classical.choose_spec (hbuild φb hb)) :=
          congrArg (fun p ↦ p.2.1) hEq
        rw [← ha2, ← hb2, hgEq]
  have hmid_le : midSet.card ≤ α.v - (α.U ∩ α.V).card := by
    calc midSet.card ≤ (Finset.univ \ (α.U ∩ α.V)).card := Finset.card_le_card Finset.sdiff_subset
      _ = α.v - (α.U ∩ α.V).card := by
          simp [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
  have hpow_le : α.v ^ midSet.card ≤ α.v ^ (α.v - (α.U ∩ α.V).card) := by
    by_cases hv0 : α.v = 0
    · have hm0 : midSet.card = 0 := by omega
      have hr0 : α.v - (α.U ∩ α.V).card = 0 := by omega
      rw [hm0, hr0]
    · exact Nat.pow_le_pow_right (Nat.pos_of_ne_zero hv0) hmid_le
  calc (Finset.univ.filter fun φ₂ : Fin α.v ↪ Fin n ↦
          α.U.map φ₂ = α.U.map φ₁ ∧ α.V.map φ₂ = α.V.map φ₁ ∧
          ∀ x : Fin α.v, x ∉ α.isolatedVerts → φ₂ x ∈ Finset.univ.map φ₁).card
      ≤ Fintype.card (Equiv.Perm ↥(α.U ∩ α.V) × (midSet → Fin α.v) ×
          (α.isolatedVerts → Fin n)) := by
        have := Fintype.card_le_of_injective enc henc_inj
        simpa only [Fintype.card_coe] using this
    _ = (α.U ∩ α.V).card.factorial * α.v ^ midSet.card * n ^ α.isolatedVerts.card := by
        simp only [Fintype.card_prod, Fintype.card_perm, Fintype.card_pi, Finset.prod_const,
          Fintype.card_coe, Fintype.card_fin, Finset.card_univ, mul_assoc]
    _ ≤ (α.U ∩ α.V).card.factorial * α.v ^ (α.v - (α.U ∩ α.V).card) * n ^ α.isolatedVerts.card :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpow_le)

/-- Expected Frobenius norm bound for a proper augmented shape with `Q_quasi = 0` and `E` disjoint
from `F_miss`. -/
theorem frobenius_bound_disjoint_missing {n d : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (α : AugShape) (hproper : α.E.Nodup) (hQ : α.Q_quasi = 0)
    (hdisj : ∀ e ∈ α.E, e ∉ α.F_miss) :
    Cslib.BitString.bernoulliAverage p (fun ω ↦
        Matrix.trace (α.subGraphMatrix n d p ω * (α.subGraphMatrix n d p ω)ᵀ)) ≤
      ((α.U ∩ α.V).card.factorial : ℝ) * (α.v : ℝ) ^ (α.v - (α.U ∩ α.V).card) *
        (n : ℝ) ^ (α.v + α.isolatedVerts.card) := by
  classical
  rw [bernoulliAverage_trace_subGraphMatrix]
  have hcard_emb : Fintype.card (Fin α.v ↪ Fin n) ≤ n ^ α.v := by
    have := Fintype.card_le_of_injective (fun φ : Fin α.v ↪ Fin n ↦ (φ : Fin α.v → Fin n))
      (fun _ _ h ↦ Function.Embedding.ext (congrFun h))
    simpa [Fintype.card_fun] using this
  have hinner : ∀ φ₁ : Fin α.v ↪ Fin n,
      ∑ φ₂ : Fin α.v ↪ Fin n,
        (if α.U.card ≤ d ∧ α.V.card ≤ d ∧
            α.U.map φ₁ = α.U.map φ₂ ∧ α.V.map φ₁ = α.V.map φ₂ then
          Cslib.BitString.bernoulliAverage p (fun ω ↦
            (α.embed φ₁).weight p ω * (α.embed φ₂).weight p ω) else 0) ≤
      ((α.U ∩ α.V).card.factorial : ℝ) * (α.v : ℝ) ^ (α.v - (α.U ∩ α.V).card) *
        (n : ℝ) ^ α.isolatedVerts.card := by
    intro φ₁
    let Mset := Finset.univ.filter fun φ₂ : Fin α.v ↪ Fin n ↦
      α.U.map φ₂ = α.U.map φ₁ ∧ α.V.map φ₂ = α.V.map φ₁ ∧
      ∀ x : Fin α.v, x ∉ α.isolatedVerts → φ₂ x ∈ Finset.univ.map φ₁
    have hterm : ∀ φ₂ : Fin α.v ↪ Fin n,
        (if α.U.card ≤ d ∧ α.V.card ≤ d ∧
            α.U.map φ₁ = α.U.map φ₂ ∧ α.V.map φ₁ = α.V.map φ₂ then
          Cslib.BitString.bernoulliAverage p (fun ω ↦
            (α.embed φ₁).weight p ω * (α.embed φ₂).weight p ω) else 0) ≤
        if φ₂ ∈ Mset then 1 else 0 := by
      intro φ₂
      have hw : ∀ φ : Fin α.v ↪ Fin n, ∀ ω,
          (α.embed φ).weight p ω =
            pBiasedCharSet p (α.edgeSupport.map (mapNonDiagEdgeEmb φ)) ω *
              indSetIndicator (α.F_miss.map (mapNonDiagEdgeEmb φ)) ω := fun φ ω ↦ by
        simp only [AugRibbon.weight_eq,
          AugShape.embed_E, AugShape.embed_F_miss, AugShape.embed_Q_quasi, hQ, Multiset.map_zero,
          Multiset.prod_zero,
          mul_one]
        congr 1
        have hEq : α.E.map (mapNonDiagEdge φ) = (α.edgeSupport.map (mapNonDiagEdgeEmb φ)).val := by
          have h1 : α.E = α.edgeSupport.val :=
            (Multiset.dedup_eq_self.mpr hproper).symm.trans (Multiset.toFinset_val _).symm
          rw [h1, Finset.map_val]; rfl
        rw [hEq]; exact pBiasedCharMultiset_val_eq_set _ _ _
      have hpair := bernoulliAverage_pair_proper_bound hp0 hp1
        (α.edgeSupport.map (mapNonDiagEdgeEmb φ₁)) (α.F_miss.map (mapNonDiagEdgeEmb φ₁))
        (α.edgeSupport.map (mapNonDiagEdgeEmb φ₂)) (α.F_miss.map (mapNonDiagEdgeEmb φ₂))
      by_cases hcond : α.U.card ≤ d ∧ α.V.card ≤ d ∧
          α.U.map φ₁ = α.U.map φ₂ ∧ α.V.map φ₁ = α.V.map φ₂
      · rw [ite_eq_left hcond]
        have hrew : (fun ω ↦ (α.embed φ₁).weight p ω * (α.embed φ₂).weight p ω) =
            (fun ω ↦ pBiasedCharSet p (α.edgeSupport.map (mapNonDiagEdgeEmb φ₁)) ω *
              indSetIndicator (α.F_miss.map (mapNonDiagEdgeEmb φ₁)) ω *
              (pBiasedCharSet p (α.edgeSupport.map (mapNonDiagEdgeEmb φ₂)) ω *
                indSetIndicator (α.F_miss.map (mapNonDiagEdgeEmb φ₂)) ω)) :=
          funext fun ω ↦ by rw [hw φ₁ ω, hw φ₂ ω]
        rw [hrew]
        by_cases hM : φ₂ ∈ Mset
        · simp only [hM, ↓reduceIte]
          exact le_trans (le_abs_self _) hpair.1
        · simp only [hM, ↓reduceIte]
          have hnotall : ¬ ∀ x : Fin α.v, x ∉ α.isolatedVerts → φ₂ x ∈ Finset.univ.map φ₁ :=
            fun hall ↦ hM (Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, hcond.2.2.1.symm, hcond.2.2.2.symm, hall⟩)
          push Not at hnotall
          obtain ⟨x, hxni, hxout⟩ := hnotall
          have hxU : x ∉ α.U := fun h ↦ hxout (by
            have : φ₂ x ∈ α.U.map φ₁ := hcond.2.2.1 ▸ Finset.mem_map_of_mem φ₂ h
            obtain ⟨y, _, hEq⟩ := Finset.mem_map.mp this
            exact Finset.mem_map.mpr ⟨y, Finset.mem_univ _, hEq⟩)
          have hxV : x ∉ α.V := fun h ↦ hxout (by
            have : φ₂ x ∈ α.V.map φ₁ := hcond.2.2.2 ▸ Finset.mem_map_of_mem φ₂ h
            obtain ⟨y, _, hEq⟩ := Finset.mem_map.mp this
            exact Finset.mem_map.mpr ⟨y, Finset.mem_univ _, hEq⟩)
          have hexE : ∃ e ∈ α.E, x ∈ e.1 := by
            by_contra hno; push Not at hno
            exact hxni (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxU, hxV, hno⟩)
          obtain ⟨e, heE, hxe⟩ := hexE
          let e2 := mapNonDiagEdgeEmb φ₂ e
          have he2_mem : e2 ∈ α.edgeSupport.map (mapNonDiagEdgeEmb φ₂) :=
            Finset.mem_map_of_mem _ (Multiset.mem_toFinset.mpr heE)
          have hxe2 : φ₂ x ∈ e2.1 := (mem_mapNonDiagEdge_iff φ₂ e (φ₂ x)).mpr ⟨x, hxe, rfl⟩
          have hnot_in_φ1 : ∀ H : Finset (NonDiagEdge α.v), e2 ∉ H.map (mapNonDiagEdgeEmb φ₁) := by
            intro H hmem
            obtain ⟨e₁, _, hEq⟩ := Finset.mem_map.mp hmem
            have : φ₂ x ∈ (mapNonDiagEdge φ₁ e₁).1 := by
              have hEq' : mapNonDiagEdge φ₁ e₁ = e2 := hEq; rwa [hEq']
            obtain ⟨y, _, hyEq⟩ := (mem_mapNonDiagEdge_iff φ₁ e₁ (φ₂ x)).mp this
            exact hxout (Finset.mem_map.mpr ⟨y, Finset.mem_univ _, hyEq⟩)
          have hnotF2 : e2 ∉ α.F_miss.map (mapNonDiagEdgeEmb φ₂) := fun hm ↦ by
            obtain ⟨e', he', hEq⟩ := Finset.mem_map.mp hm
            exact hdisj e heE (((mapNonDiagEdgeEmb φ₂).injective hEq) ▸ he')
          rw [hpair.2 ⟨e2, Or.inr ⟨he2_mem, hnot_in_φ1 α.edgeSupport⟩,
            hnot_in_φ1 α.F_miss, hnotF2⟩]
      · rw [ite_eq_right hcond]; split_ifs <;> norm_num
    calc _ ≤ ∑ φ₂ : Fin α.v ↪ Fin n, (if φ₂ ∈ Mset then (1 : ℝ) else 0) :=
            Finset.sum_le_sum fun φ₂ _ ↦ hterm φ₂
      _ = (Mset.card : ℝ) := by simp
      _ ≤ ((α.U ∩ α.V).card.factorial : ℝ) * (α.v : ℝ) ^ (α.v - (α.U ∩ α.V).card) *
            (n : ℝ) ^ α.isolatedVerts.card := by
            exact_mod_cast card_matching_emb_general_le α φ₁
  calc ∑ φ₁ : Fin α.v ↪ Fin n, _
      ≤ ∑ _φ₁ : Fin α.v ↪ Fin n,
          (((α.U ∩ α.V).card.factorial : ℝ) * (α.v : ℝ) ^ (α.v - (α.U ∩ α.V).card) *
            (n : ℝ) ^ α.isolatedVerts.card) :=
        Finset.sum_le_sum fun φ₁ _ ↦ hinner φ₁
    _ = (Fintype.card (Fin α.v ↪ Fin n) : ℝ) *
          (((α.U ∩ α.V).card.factorial : ℝ) * (α.v : ℝ) ^ (α.v - (α.U ∩ α.V).card) *
            (n : ℝ) ^ α.isolatedVerts.card) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ ((n : ℝ) ^ α.v) *
          (((α.U ∩ α.V).card.factorial : ℝ) * (α.v : ℝ) ^ (α.v - (α.U ∩ α.V).card) *
            (n : ℝ) ^ α.isolatedVerts.card) := by
        gcongr; exact_mod_cast hcard_emb
    _ = ((α.U ∩ α.V).card.factorial : ℝ) * (α.v : ℝ) ^ (α.v - (α.U ∩ α.V).card) *
          (n : ℝ) ^ (α.v + α.isolatedVerts.card) := by
        rw [pow_add]; ring

/-- Helper: splitting `pBiasedCharMultiset p E ω * indSetIndicator F ω` along `e ∈ F` vs `e ∉ F`. -/
private lemma pBiasedCharMultiset_mul_indSetIndicator_filter {ι : Type*} [DecidableEq ι]
    (p : ℝ) (E : Multiset ι) (F : Finset ι) (ω : ι → Bool) :
    pBiasedCharMultiset p E ω * indSetIndicator F ω =
      (Real.sqrt (p / (1 - p))) ^ (E.filter (· ∈ F)).card *
        (pBiasedCharMultiset p (E.filter (· ∉ F)) ω * indSetIndicator F ω) := by
  by_cases hF : ∀ e ∈ F, ω e = false
  · have hsplit : E = E.filter (· ∈ F) + E.filter (· ∉ F) :=
    (Multiset.filter_add_not (· ∈ F) E).symm
    conv_lhs => rw [hsplit]
    rw [pBiasedCharMultiset_add, mul_assoc]
    congr 1
    have hval : ∀ e ∈ E.filter (· ∈ F), pBiasedChar p (ω e) = Real.sqrt (p / (1 - p)) :=
      fun e he ↦ by
      rw [hF e (Multiset.mem_filter.mp he).2, pBiasedChar_false]
    exact pBiasedCharMultiset_eq_pow_of_const _ _ _ _ hval
  · rw [indSetIndicator_eq_ite, ite_eq_right hF]; ring

/-- Helper: for any shape `α` with `α.Q_quasi = 0`, `M_α` splits over linearizations `S` of
`E_out = α.E.filter (· ∉ α.F_miss)` with exact Frobenius bound. -/
private lemma improper_frobenius_Q0 {n d : ℕ} {p : ℝ} (hp0 : 0 < p) (hp12 : p ≤ 1 / 2)
    (α : AugShape) (hQ : α.Q_quasi = 0) :
    let E_out := α.E.filter (· ∉ α.F_miss)
    let act := E_out.toFinset.powerset.filter fun S ↦
      ∀ e ∈ E_out.toFinset, E_out.count e = 1 → e ∈ S
    Cslib.BitString.bernoulliAverage p (fun ω ↦
        Matrix.trace (α.subGraphMatrix n d p ω * (α.subGraphMatrix n d p ω)ᵀ)) ≤
      (4 : ℝ) ^ (α.E.card - α.edgeSupport.card) *
        ((α.U ∩ α.V).card.factorial : ℝ) * (α.v : ℝ) ^ (α.v - (α.U ∩ α.V).card) *
        Finset.sup' act
          ⟨E_out.toFinset, Finset.mem_filter.mpr
            ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _), fun _ he _ ↦ he⟩⟩
          (fun S ↦
            (((1 - p) / p) ^ ((α.E.card : ℤ) - (S.card : ℤ) -
              2 * ((α.edgeSupport \ S).card : ℤ))) *
              (n : ℝ) ^ (α.v + (α.withSimpleEdges S).isolatedVerts.card)) := by
  classical
  have hp1 : p < 1 := by linarith
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hrat_ge1 : (1 : ℝ) ≤ (1 - p) / p := by rw [one_le_div hp0]; linarith
  have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt ((1 - p) / p) := by
    rw [Real.one_le_sqrt]; exact hrat_ge1
  have hsqrt_pos : 0 < Real.sqrt ((1 - p) / p) := lt_of_lt_of_le zero_lt_one hsqrt_ge1
  intro E_out act
  let E_in := α.E.filter (· ∈ α.F_miss)
  have hact_ne : act.Nonempty :=
    ⟨E_out.toFinset, Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _), fun _ he _ ↦ he⟩⟩
  let c : Finset (NonDiagEdge α.v) → ℝ := fun S ↦
    (Real.sqrt (p / (1 - p))) ^ E_in.card * multisetLinCoeff p E_out S
  let matS : Finset (NonDiagEdge α.v) → (NonDiagEdge n → Bool) →
      Matrix (SubsetsLe n d) (SubsetsLe n d) ℝ := fun S ω ↦
    c S • (α.withSimpleEdges S).subGraphMatrix n d p ω
  -- Exact decomposition `M_α = ∑ S ∈ act, c S • M_{α.withSimpleEdges S}`!
  have hdecomp : ∀ ω : NonDiagEdge n → Bool,
      α.subGraphMatrix n d p ω = ∑ S ∈ act, matS S ω := fun ω ↦ by
    ext I J
    have hL : α.subGraphMatrix n d p ω I J =
        ∑ φ : Fin α.v ↪ Fin n,
          if I.1 = α.U.map φ ∧ J.1 = α.V.map φ then (α.embed φ).weight p ω else 0 := by
      simp only [AugShape.subGraphMatrix_eq_sum, Matrix.sum_apply,
        AugRibbon.subMatrix_apply_eq]; rfl
    have hR : (∑ S ∈ act, matS S ω) I J =
        ∑ S ∈ act, ∑ φ : Fin α.v ↪ Fin n,
          c S * (if I.1 = α.U.map φ ∧ J.1 = α.V.map φ then
            ((α.withSimpleEdges S).embed φ).weight p ω else 0) := by
      simp only [Matrix.sum_apply, matS, Matrix.smul_apply, smul_eq_mul,
        AugShape.subGraphMatrix_eq_sum,
        AugRibbon.subMatrix_apply_eq]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      rw [Finset.mul_sum]; rfl
    rw [hL, hR, Finset.sum_comm]
    refine Finset.sum_congr rfl fun φ _ ↦ ?_
    by_cases hIJ : I.1 = α.U.map φ ∧ J.1 = α.V.map φ
    · simp only [hIJ, and_self, ↓reduceIte, AugRibbon.weight_eq,
      AugShape.embed_E, AugShape.embed_F_miss,
      AugShape.embed_Q_quasi,
        AugShape.withSimpleEdges, hQ, Multiset.map_zero, Multiset.prod_zero, mul_one]
      have hsplit_φ := pBiasedCharMultiset_mul_indSetIndicator_filter p
        (α.E.map (mapNonDiagEdge φ)) (α.F_miss.map (mapNonDiagEdgeEmb φ)) ω
      have hE_in_φ : (α.E.map (mapNonDiagEdge φ)).filter
          (· ∈ α.F_miss.map (mapNonDiagEdgeEmb φ)) = E_in.map (mapNonDiagEdge φ) := by
        rw [Multiset.filter_map]; congr 1
        refine Multiset.filter_congr fun e _ ↦ ?_
        simp only [Finset.mem_map]
        exact ⟨fun ⟨e', he', hEq⟩ ↦ (mapNonDiagEdge_injective φ hEq) ▸ he',
          fun he ↦ ⟨e, he, rfl⟩⟩
      have hE_out_φ : (α.E.map (mapNonDiagEdge φ)).filter
          (· ∉ α.F_miss.map (mapNonDiagEdgeEmb φ)) = E_out.map (mapNonDiagEdge φ) := by
        rw [Multiset.filter_map]; congr 1
        refine Multiset.filter_congr fun e _ ↦ ?_
        simp only [Finset.mem_map, not_exists, not_and]
        exact ⟨fun h he ↦ h e he rfl, fun h e' he' hEq ↦ h ((mapNonDiagEdge_injective φ hEq) ▸ he')⟩
      rw [hsplit_φ, hE_in_φ, hE_out_φ, Multiset.card_map]
      let ωφ : NonDiagEdge α.v → Bool := fun e ↦ ω (mapNonDiagEdge φ e)
      have hpull : ∀ M : Multiset (NonDiagEdge α.v),
          pBiasedCharMultiset p (M.map (mapNonDiagEdge φ)) ω = pBiasedCharMultiset p M ωφ :=
        fun M ↦ pBiasedCharMultiset_map p (mapNonDiagEdge φ) M ω
      rw [hpull E_out, pBiasedCharMultiset_eq_sum_linearizations hp0 hp1 E_out ωφ,
        Finset.sum_mul, Finset.mul_sum]
      have hrestrict : ∑ S ∈ E_out.toFinset.powerset,
            (Real.sqrt (p / (1 - p))) ^ E_in.card *
              (multisetLinCoeff p E_out S * pBiasedCharSet p S ωφ *
                indSetIndicator (α.F_miss.map (mapNonDiagEdgeEmb φ)) ω) =
          ∑ S ∈ act,
            (Real.sqrt (p / (1 - p))) ^ E_in.card *
              (multisetLinCoeff p E_out S * pBiasedCharSet p S ωφ *
                indSetIndicator (α.F_miss.map (mapNonDiagEdgeEmb φ)) ω) := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun S hSp hSnot ↦ ?_
        have hnot : ¬ ∀ e ∈ E_out.toFinset, E_out.count e = 1 → e ∈ S := fun hall ↦
          hSnot (Finset.mem_filter.mpr ⟨hSp, hall⟩)
        push Not at hnot
        obtain ⟨e, he, hc1, henotS⟩ := hnot
        rw [multisetLinCoeff_eq_zero_of_count_one hp0 hp1 E_out he henotS hc1]
        ring
      rw [hrestrict]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      have hS_eq : pBiasedCharMultiset p (S.val.map (mapNonDiagEdge φ)) ω =
          pBiasedCharSet p S ωφ := by
        rw [hpull S.val]; exact pBiasedCharMultiset_val_eq_set _ _ _
      rw [hS_eq]; dsimp only [c]; ring
    · simp [hIJ]
  -- Apply `frobenius_trick_second_part`!
  have hrew_tr : (fun ω ↦ Matrix.trace (α.subGraphMatrix n d p ω * (α.subGraphMatrix n d p ω)ᵀ)) =
      (fun ω ↦ Matrix.trace ((∑ S ∈ act, matS S ω) * (∑ S ∈ act, matS S ω)ᵀ)) :=
    funext fun ω ↦ by rw [hdecomp ω]
  rw [hrew_tr]
  have hfrob2 := frobenius_trick_second_part (Ω := NonDiagEdge n → Bool)
    (w := fun ω ↦ Cslib.BitString.bernoulliWeight p ω)
    (fun ω ↦ by
      unfold Cslib.BitString.bernoulliWeight
      exact Finset.prod_nonneg fun e _ ↦ by split_ifs <;> linarith)
    act matS
  -- Bound each `S ∈ act` term!
  let Msup := Finset.sup' act hact_ne fun S ↦
    (((1 - p) / p) ^ ((α.E.card : ℤ) - (S.card : ℤ) - 2 * ((α.edgeSupport \ S).card : ℤ))) *
      (n : ℝ) ^ (α.v + (α.withSimpleEdges S).isolatedVerts.card)
  have hMsup_nn : 0 ≤ Msup := by
    obtain ⟨S₀, hS₀⟩ := hact_ne
    refine le_trans (by positivity) (Finset.le_sup' (f := fun S ↦
      (((1 - p) / p) ^ ((α.E.card : ℤ) - (S.card : ℤ) - 2 * ((α.edgeSupport \ S).card : ℤ))) *
        (n : ℝ) ^ (α.v + (α.withSimpleEdges S).isolatedVerts.card)) hS₀)
  have hS_bound : ∀ S ∈ act,
      Real.sqrt (Cslib.BitString.bernoulliAverage p (fun ω ↦
        Matrix.trace (matS S ω * (matS S ω)ᵀ))) ≤
      Real.sqrt (((α.U ∩ α.V).card.factorial : ℝ) * (α.v : ℝ) ^ (α.v -
        (α.U ∩ α.V).card) * Msup) := by
    intro S hS
    have hSsub : S ⊆ E_out.toFinset := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
    have hSdisj : ∀ e ∈ (α.withSimpleEdges S).E, e ∉ (α.withSimpleEdges S).F_miss := fun e he ↦ by
      have heOut : e ∈ E_out := Multiset.mem_toFinset.mp (hSsub (Finset.mem_def.mpr he))
      exact ((@Multiset.mem_filter _ (fun x ↦ x ∉ α.F_miss) _ e α.E).mp heOut).2
    have htr_smul : ∀ ω, Matrix.trace (matS S ω * (matS S ω)ᵀ) =
        (c S) ^ 2 * Matrix.trace ((α.withSimpleEdges S).subGraphMatrix n d p ω *
          ((α.withSimpleEdges S).subGraphMatrix n d p ω)ᵀ) := fun ω ↦ by
      simp only [matS, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        Matrix.trace_smul, smul_eq_mul, sq]
    have havg_smul : Cslib.BitString.bernoulliAverage p (fun ω ↦
          Matrix.trace (matS S ω * (matS S ω)ᵀ)) =
        (c S) ^ 2 * Cslib.BitString.bernoulliAverage p (fun ω ↦
          Matrix.trace ((α.withSimpleEdges S).subGraphMatrix n d p ω *
            ((α.withSimpleEdges S).subGraphMatrix n d p ω)ᵀ)) := by
      simp_rw [htr_smul]; unfold Cslib.BitString.bernoulliAverage
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
    -- Bound `(c S) ^ 2 ≤ ((1 - p) / p) ^ (|E(α)| - |S| - 2 |α.edgeSupport \ S|)`!
    have hc_sq_le : (c S) ^ 2 ≤
        ((1 - p) / p) ^ ((α.E.card : ℤ) - (S.card : ℤ) - 2 * ((α.edgeSupport \ S).card : ℤ)) := by
      have hlin := abs_multisetLinCoeff_le hp0 hp12 E_out hSsub
      have hinv : Real.sqrt (p / (1 - p)) = (Real.sqrt ((1 - p) / p))⁻¹ := by
        rw [← Real.sqrt_inv, inv_div]
      have hc_abs : |c S| ≤ (Real.sqrt ((1 - p) / p)) ^
          ((α.E.card : ℤ) - (S.card : ℤ) - 2 * ((α.edgeSupport \ S).card : ℤ)) := by
        dsimp only [c]
        rw [abs_mul, abs_pow, abs_of_nonneg (Real.sqrt_nonneg _), hinv, inv_pow,
          ← zpow_natCast, ← _root_.zpow_neg]
        calc (Real.sqrt ((1 - p) / p)) ^ (-(E_in.card : ℤ)) * |multisetLinCoeff p E_out S|
            ≤ (Real.sqrt ((1 - p) / p)) ^ (-(E_in.card : ℤ)) *
                (Real.sqrt ((1 - p) / p)) ^
                  ((E_out.card : ℤ) - (S.card : ℤ) - 2 * ((E_out.toFinset \ S).card : ℤ)) :=
              mul_le_mul_of_nonneg_left hlin (by positivity)
          _ = (Real.sqrt ((1 - p) / p)) ^
                (-(E_in.card : ℤ) + ((E_out.card : ℤ) - (S.card : ℤ) -
                  2 * ((E_out.toFinset \ S).card : ℤ))) := (zpow_add₀ hsqrt_pos.ne' _ _).symm
          _ ≤ (Real.sqrt ((1 - p) / p)) ^
                ((α.E.card : ℤ) - (S.card : ℤ) - 2 * ((α.edgeSupport \ S).card : ℤ)) := by
              refine zpow_le_zpow_right₀ hsqrt_ge1 ?_
              have hcard_split : α.E.card = E_in.card + E_out.card := by
                have := Multiset.filter_add_not (· ∈ α.F_miss) α.E
                rw [← Multiset.card_add, this]
              have hsupp_split : α.edgeSupport \ S = E_in.toFinset ∪ (E_out.toFinset \ S) := by
                ext e
                simp only [AugShape.edgeSupport_eq, Finset.mem_sdiff, Finset.mem_union,
                  Multiset.mem_toFinset, E_in, E_out, Multiset.mem_filter]
                constructor
                · rintro ⟨he, hnotS⟩
                  by_cases hf : e ∈ α.F_miss
                  · left; exact ⟨he, hf⟩
                  · right; exact ⟨⟨he, hf⟩, hnotS⟩
                · rintro (⟨he, hf⟩ | ⟨⟨he, _⟩, hnotS⟩)
                  · exact ⟨he, fun hS' ↦ (Multiset.mem_filter.mp
                      (Multiset.mem_toFinset.mp (hSsub hS'))).2 hf⟩
                  · exact ⟨he, hnotS⟩
              have hsupp_disj : Disjoint E_in.toFinset (E_out.toFinset \ S) :=
                Finset.disjoint_left.mpr fun e h1 h2 ↦
                  (Multiset.mem_filter.mp (Multiset.mem_toFinset.mp
                    (Finset.mem_sdiff.mp h2).1)).2
                    (Multiset.mem_filter.mp (Multiset.mem_toFinset.mp h1)).2
              have hsupp_card : (α.edgeSupport \ S).card =
                  E_in.toFinset.card + (E_out.toFinset \ S).card := by
                rw [hsupp_split, Finset.card_union_of_disjoint hsupp_disj]
              have hEin_le : E_in.toFinset.card ≤ E_in.card := Multiset.toFinset_card_le E_in
              omega
      calc (c S) ^ 2 = |c S| ^ 2 := (sq_abs _).symm
        _ ≤ ((Real.sqrt ((1 - p) / p)) ^
              ((α.E.card : ℤ) - (S.card : ℤ) - 2 * ((α.edgeSupport \ S).card : ℤ))) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) hc_abs 2
        _ = ((Real.sqrt ((1 - p) / p)) ^ 2) ^
              ((α.E.card : ℤ) - (S.card : ℤ) - 2 * ((α.edgeSupport \ S).card : ℤ)) := by
            rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul, zpow_natCast]
        _ = ((1 - p) / p) ^
              ((α.E.card : ℤ) - (S.card : ℤ) - 2 * ((α.edgeSupport \ S).card : ℤ)) := by
            rw [Real.sq_sqrt (div_nonneg h1p.le hp0.le)]
    have hfrobS := frobenius_bound_disjoint_missing (n := n) (d := d) hp0 hp1
      (α.withSimpleEdges S) S.nodup hQ hSdisj
    have htr_nn : 0 ≤ Cslib.BitString.bernoulliAverage p (fun ω ↦
        Matrix.trace ((α.withSimpleEdges S).subGraphMatrix n d p ω *
          ((α.withSimpleEdges S).subGraphMatrix n d p ω)ᵀ)) := by
      unfold Cslib.BitString.bernoulliAverage
      exact Finset.sum_nonneg fun ω _ ↦ mul_nonneg (by
        unfold Cslib.BitString.bernoulliWeight
        exact Finset.prod_nonneg fun _ _ ↦ by split_ifs <;> linarith)
        (trace_mul_transpose_self_nonneg _)
    have hle_sup := Finset.le_sup' (f := fun T ↦
      (((1 - p) / p) ^ ((α.E.card : ℤ) - (T.card : ℤ) - 2 * ((α.edgeSupport \ T).card : ℤ))) *
        (n : ℝ) ^ (α.v + (α.withSimpleEdges T).isolatedVerts.card)) hS
    refine Real.sqrt_le_sqrt ?_
    rw [havg_smul]
    calc (c S) ^ 2 * Cslib.BitString.bernoulliAverage p (fun ω ↦
            Matrix.trace ((α.withSimpleEdges S).subGraphMatrix n d p ω *
              ((α.withSimpleEdges S).subGraphMatrix n d p ω)ᵀ))
        ≤ (((1 - p) / p) ^ ((α.E.card : ℤ) - (S.card : ℤ) - 2 * ((α.edgeSupport \ S).card : ℤ))) *
            (((α.U ∩ α.V).card.factorial : ℝ) * (α.v : ℝ) ^ (α.v - (α.U ∩ α.V).card) *
              (n : ℝ) ^ (α.v + (α.withSimpleEdges S).isolatedVerts.card)) :=
          mul_le_mul hc_sq_le hfrobS htr_nn (by positivity)
      _ = ((α.U ∩ α.V).card.factorial : ℝ) * (α.v : ℝ) ^ (α.v - (α.U ∩ α.V).card) *
            ((((1 - p) / p) ^ ((α.E.card : ℤ) - (S.card : ℤ) -
              2 * ((α.edgeSupport \ S).card : ℤ))) *
              (n : ℝ) ^ (α.v + (α.withSimpleEdges S).isolatedVerts.card)) := by ring
      _ ≤ ((α.U ∩ α.V).card.factorial : ℝ) * (α.v : ℝ) ^ (α.v - (α.U ∩ α.V).card) * Msup := by
          gcongr
  -- Count `act.card ≤ 2 ^ (α.E.card - α.edgeSupport.card)`!
  have hact_card : act.card ≤ 2 ^ (α.E.card - α.edgeSupport.card) := by
    have h1 := card_active_linearizations_le E_out
    have h2 : E_out.card - E_out.toFinset.card ≤ α.E.card - α.edgeSupport.card := by
      have hcard_split : α.E.card = E_in.card + E_out.card := by
        have := Multiset.filter_add_not (· ∈ α.F_miss) α.E
        rw [← Multiset.card_add, this]
      have hsupp_eq : α.edgeSupport = E_in.toFinset ∪ E_out.toFinset := by
        ext e; simp [AugShape.edgeSupport_eq, E_in, E_out]; tauto
      have hsupp_disj : Disjoint E_in.toFinset E_out.toFinset :=
        Finset.disjoint_left.mpr fun e h1 h2 ↦
          (Multiset.mem_filter.mp (Multiset.mem_toFinset.mp h2)).2
            (Multiset.mem_filter.mp (Multiset.mem_toFinset.mp h1)).2
      have hsupp_card : α.edgeSupport.card = E_in.toFinset.card + E_out.toFinset.card := by
        rw [hsupp_eq, Finset.card_union_of_disjoint hsupp_disj]
      have hEin_le : E_in.toFinset.card ≤ E_in.card := Multiset.toFinset_card_le E_in
      have hEout_le : E_out.toFinset.card ≤ E_out.card := Multiset.toFinset_card_le E_out
      omega
    convert h1.trans (Nat.pow_le_pow_right (by norm_num) h2)
  have hsum_le : ∑ S ∈ act, Real.sqrt (Cslib.BitString.bernoulliAverage p (fun ω ↦
        Matrix.trace (matS S ω * (matS S ω)ᵀ))) ≤
      (2 : ℝ) ^ (α.E.card - α.edgeSupport.card) *
        Real.sqrt (((α.U ∩ α.V).card.factorial : ℝ) * (α.v : ℝ) ^ (α.v - (α.U ∩ α.V).card) *
          Msup) := by
    calc ∑ S ∈ act, _
        ≤ ∑ _S ∈ act, Real.sqrt (((α.U ∩ α.V).card.factorial : ℝ) *
            (α.v : ℝ) ^ (α.v - (α.U ∩ α.V).card) * Msup) := Finset.sum_le_sum hS_bound
      _ = (act.card : ℝ) * Real.sqrt (((α.U ∩ α.V).card.factorial : ℝ) *
            (α.v : ℝ) ^ (α.v - (α.U ∩ α.V).card) * Msup) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 : ℝ) ^ (α.E.card - α.edgeSupport.card) *
            Real.sqrt (((α.U ∩ α.V).card.factorial : ℝ) *
              (α.v : ℝ) ^ (α.v - (α.U ∩ α.V).card) * Msup) := by
          gcongr; exact_mod_cast hact_card
  calc Cslib.BitString.bernoulliAverage p (fun ω ↦
          Matrix.trace ((∑ S ∈ act, matS S ω) * (∑ S ∈ act, matS S ω)ᵀ))
      ≤ (∑ S ∈ act, Real.sqrt (Cslib.BitString.bernoulliAverage p (fun ω ↦
          Matrix.trace (matS S ω * (matS S ω)ᵀ)))) ^ 2 := hfrob2
    _ ≤ ((2 : ℝ) ^ (α.E.card - α.edgeSupport.card) *
          Real.sqrt (((α.U ∩ α.V).card.factorial : ℝ) *
            (α.v : ℝ) ^ (α.v - (α.U ∩ α.V).card) * Msup)) ^ 2 :=
        pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _) hsum_le 2
    _ = (4 : ℝ) ^ (α.E.card - α.edgeSupport.card) *
          ((α.U ∩ α.V).card.factorial : ℝ) * (α.v : ℝ) ^ (α.v - (α.U ∩ α.V).card) * Msup := by
        rw [mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, mul_comm _ 2, pow_mul]
        norm_num; ring

/-- **Proposition (`prop:improper-frobenius-trick-first-part`, `psdness.tex:1934-1945`)**:
for ANY augmented shape `α` (possibly improper, with arbitrary missing and quasi-missing edge
indicators) and `0 < p ≤ 1/2`,
`E[tr(M_α M_αᵀ)] ≤ 4^{|E(α)| - |E_unique(α)|} * |U ∩ V|! * |V(α)|^{|V(α) \ (U ∩ V)|} *
  max_{S ⊆ E_unique(α)} (((1 - p) / p)^{|E(α)| - |S| - 2 |E_unique(α) \ S|} * n^{|V(α)| + |I_S|})`.
When `α.E` is disjoint from `α.F_miss` and from every `T ∈ α.Q_quasi`, the maximum restricts to
active linearizations (where every phantom edge has multiplicity `≥ 2` in `α.E`). -/
theorem improper_frobenius_trick_first_part {n d : ℕ} {p : ℝ} (hp0 : 0 < p) (hp12 : p ≤ 1 / 2)
    (α : AugShape) :
    let linSet := α.edgeSupport.powerset.filter fun S ↦
      ∀ e ∈ α.edgeSupport \ S,
        2 ≤ α.E.count e ∨ e ∈ α.F_miss ∨ ∃ T ∈ α.Q_quasi, e ∈ T
    Cslib.BitString.bernoulliAverage p (fun ω ↦
        Matrix.trace (α.subGraphMatrix n d p ω * (α.subGraphMatrix n d p ω)ᵀ)) ≤
      (4 : ℝ) ^ (α.E.card - α.edgeSupport.card) *
        ((α.U ∩ α.V).card.factorial : ℝ) * (α.v : ℝ) ^ (α.v - (α.U ∩ α.V).card) *
        Finset.sup' linSet
          ⟨α.edgeSupport, Finset.mem_filter.mpr
            ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _), fun e he ↦ by simp at he⟩⟩
          (fun S ↦
            (((1 - p) / p) ^ ((α.E.card : ℤ) - (S.card : ℤ) -
              2 * ((α.edgeSupport \ S).card : ℤ))) *
              (n : ℝ) ^ (α.v + (α.withSimpleEdges S).isolatedVerts.card)) := by
  classical
  have hp1 : p < 1 := by linarith
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  intro linSet
  have hlin_ne : linSet.Nonempty :=
    ⟨α.edgeSupport, Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _), fun e he ↦ by simp at he⟩⟩
  let Msup := Finset.sup' linSet hlin_ne fun S ↦
    (((1 - p) / p) ^ ((α.E.card : ℤ) - (S.card : ℤ) - 2 * ((α.edgeSupport \ S).card : ℤ))) *
      (n : ℝ) ^ (α.v + (α.withSimpleEdges S).isolatedVerts.card)
  have hMsup_nn : 0 ≤ Msup := by
    obtain ⟨S₀, hS₀⟩ := hlin_ne
    refine le_trans (by positivity) (Finset.le_sup' (f := fun S ↦
      (((1 - p) / p) ^ ((α.E.card : ℤ) - (S.card : ℤ) - 2 * ((α.edgeSupport \ S).card : ℤ))) *
        (n : ℝ) ^ (α.v + (α.withSimpleEdges S).isolatedVerts.card)) hS₀)
  -- Expand `α.Q_quasi` into a convex combination of missing-edge-only shapes
  -- `α.withMissingOnly (α.F_miss ∪ H)`!
  obtain ⟨κ, w, hw_nn, hw_sum, hw_sub, hw_eq⟩ :=
    quasiIndicator_multiset_convex_comb (ι := NonDiagEdge α.v) hp0 hp12 α.Q_quasi
  let matH : Finset (NonDiagEdge α.v) → (NonDiagEdge n → Bool) →
      Matrix (SubsetsLe n d) (SubsetsLe n d) ℝ := fun H ω ↦
    w H • (α.withMissingOnly (α.F_miss ∪ H)).subGraphMatrix n d p ω
  have hdecomp : ∀ ω : NonDiagEdge n → Bool,
      α.subGraphMatrix n d p ω = ∑ H ∈ κ, matH H ω := fun ω ↦ by
    ext I J
    have hL : α.subGraphMatrix n d p ω I J =
        ∑ φ : Fin α.v ↪ Fin n,
          if I.1 = α.U.map φ ∧ J.1 = α.V.map φ then (α.embed φ).weight p ω else 0 := by
      simp only [AugShape.subGraphMatrix_eq_sum, Matrix.sum_apply,
        AugRibbon.subMatrix_apply_eq]; rfl
    have hR : (∑ H ∈ κ, matH H ω) I J =
        ∑ H ∈ κ, ∑ φ : Fin α.v ↪ Fin n,
          w H * (if I.1 = α.U.map φ ∧ J.1 = α.V.map φ then
            ((α.withMissingOnly (α.F_miss ∪ H)).embed φ).weight p ω else 0) := by
      simp only [Matrix.sum_apply, matH, Matrix.smul_apply, smul_eq_mul,
        AugShape.subGraphMatrix_eq_sum,
        AugRibbon.subMatrix_apply_eq]
      refine Finset.sum_congr rfl fun H _ ↦ ?_
      rw [Finset.mul_sum]; rfl
    rw [hL, hR, Finset.sum_comm]
    refine Finset.sum_congr rfl fun φ _ ↦ ?_
    by_cases hIJ : I.1 = α.U.map φ ∧ J.1 = α.V.map φ
    · simp only [hIJ, and_self, ↓reduceIte, AugRibbon.weight_eq,
      AugShape.embed_E, AugShape.embed_F_miss,
      AugShape.embed_Q_quasi,
        AugShape.withMissingOnly, Multiset.map_zero, Multiset.prod_zero, mul_one]
      let ωφ : NonDiagEdge α.v → Bool := fun e ↦ ω (mapNonDiagEdge φ e)
      have hQ_pull : ((α.Q_quasi.map fun S ↦ S.map (mapNonDiagEdgeEmb φ)).map
            fun S ↦ quasiIndicator p S ω).prod =
          (α.Q_quasi.map fun S ↦ quasiIndicator p S ωφ).prod := by
        rw [Multiset.map_map]
        congr 1; refine Multiset.map_congr rfl fun S _ ↦ ?_
        exact quasiIndicator_map p (mapNonDiagEdgeEmb φ) S ω
      rw [hQ_pull, hw_eq ωφ, Finset.mul_sum]
      refine Finset.sum_congr rfl fun H _ ↦ ?_
      have hind_eq : indSetIndicator ((α.F_miss ∪ H).map (mapNonDiagEdgeEmb φ)) ω =
          indSetIndicator (α.F_miss.map (mapNonDiagEdgeEmb φ)) ω * indSetIndicator H ωφ := by
        rw [Finset.map_union, indSetIndicator_eq_ite, indSetIndicator_eq_ite,
          indSetIndicator_eq_ite]
        have hH_iff : (∀ ed ∈ H.map (mapNonDiagEdgeEmb φ), ω ed = false) ↔
            (∀ e ∈ H, ωφ e = false) := by
          simp only [Finset.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
          rfl
        by_cases h1 : ∀ ed ∈ α.F_miss.map (mapNonDiagEdgeEmb φ), ω ed = false <;>
          by_cases h2 : ∀ e ∈ H, ωφ e = false
        · have h12 : ∀ ed ∈ α.F_miss.map (mapNonDiagEdgeEmb φ) ∪ H.map (mapNonDiagEdgeEmb φ),
              ω ed = false := fun ed hed ↦
            (Finset.mem_union.mp hed).elim (h1 ed) ((hH_iff.mpr h2) ed)
          rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left h12, mul_one]
        · have h12 : ¬ ∀ ed ∈ α.F_miss.map (mapNonDiagEdgeEmb φ) ∪ H.map (mapNonDiagEdgeEmb φ),
              ω ed = false :=
                fun h ↦ h2 (hH_iff.mp fun ed hed ↦ h ed (Finset.mem_union_right _ hed))
          rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right h12, mul_zero]
        · have h12 : ¬ ∀ ed ∈ α.F_miss.map (mapNonDiagEdgeEmb φ) ∪ H.map (mapNonDiagEdgeEmb φ),
              ω ed = false := fun h ↦ h1 fun ed hed ↦ h ed (Finset.mem_union_left _ hed)
          rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right h12, zero_mul]
        · have h12 : ¬ ∀ ed ∈ α.F_miss.map (mapNonDiagEdgeEmb φ) ∪ H.map (mapNonDiagEdgeEmb φ),
              ω ed = false := fun h ↦ h1 fun ed hed ↦ h ed (Finset.mem_union_left _ hed)
          rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h12, zero_mul]
      rw [hind_eq]; ring
    · simp [hIJ]
  have hrew_tr : (fun ω ↦ Matrix.trace (α.subGraphMatrix n d p ω * (α.subGraphMatrix n d p ω)ᵀ)) =
      (fun ω ↦ Matrix.trace ((∑ H ∈ κ, matH H ω) * (∑ H ∈ κ, matH H ω)ᵀ)) :=
    funext fun ω ↦ by rw [hdecomp ω]
  rw [hrew_tr]
  have hfrob2 := frobenius_trick_second_part (Ω := NonDiagEdge n → Bool)
    (w := fun ω ↦ Cslib.BitString.bernoulliWeight p ω)
    (fun ω ↦ by
      unfold Cslib.BitString.bernoulliWeight
      exact Finset.prod_nonneg fun e _ ↦ by split_ifs <;> linarith)
    κ matH
  let B : ℝ := (4 : ℝ) ^ (α.E.card - α.edgeSupport.card) *
    ((α.U ∩ α.V).card.factorial : ℝ) * (α.v : ℝ) ^ (α.v - (α.U ∩ α.V).card) * Msup
  have hB_nn : 0 ≤ B := by positivity
  have hH_le : ∀ H ∈ κ,
      Real.sqrt (Cslib.BitString.bernoulliAverage p (fun ω ↦
        Matrix.trace (matH H ω * (matH H ω)ᵀ))) ≤ w H * Real.sqrt B := by
    intro H hH
    have htr_smul : ∀ ω, Matrix.trace (matH H ω * (matH H ω)ᵀ) =
        (w H) ^ 2 * Matrix.trace ((α.withMissingOnly (α.F_miss ∪ H)).subGraphMatrix n d p ω *
          ((α.withMissingOnly (α.F_miss ∪ H)).subGraphMatrix n d p ω)ᵀ) := fun ω ↦ by
      simp only [matH, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        Matrix.trace_smul, smul_eq_mul, sq]
    have havg_smul : Cslib.BitString.bernoulliAverage p (fun ω ↦
          Matrix.trace (matH H ω * (matH H ω)ᵀ)) =
        (w H) ^ 2 * Cslib.BitString.bernoulliAverage p (fun ω ↦
          Matrix.trace ((α.withMissingOnly (α.F_miss ∪ H)).subGraphMatrix n d p ω *
            ((α.withMissingOnly (α.F_miss ∪ H)).subGraphMatrix n d p ω)ᵀ)) := by
      simp_rw [htr_smul]; unfold Cslib.BitString.bernoulliAverage
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [havg_smul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (hw_nn H hH)]
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (hw_nn H hH)
    have hq0 := improper_frobenius_Q0 (n := n) (d := d) hp0 hp12
      (α.withMissingOnly (α.F_miss ∪ H)) rfl
    dsimp only at hq0
    refine hq0.trans ?_
    have hsupp_eq : (α.withMissingOnly (α.F_miss ∪ H)).edgeSupport = α.edgeSupport := rfl
    have hcoeff_nn : (0 : ℝ) ≤ (4 : ℝ) ^ (α.E.card - α.edgeSupport.card) *
        ((α.U ∩ α.V).card.factorial : ℝ) * (α.v : ℝ) ^ (α.v - (α.U ∩ α.V).card) := by positivity
    dsimp only [B, Msup]
    rw [hsupp_eq]
    refine mul_le_mul_of_nonneg_left (Finset.sup'_le _ _ fun S hS ↦ ?_) hcoeff_nn
    have hS_in : S ∈ linSet := by
      obtain ⟨hSp, hSc⟩ := Finset.mem_filter.mp hS
      have hSsub : S ⊆ α.edgeSupport := (Finset.mem_powerset.mp hSp).trans
        (fun e he ↦ Multiset.mem_toFinset.mpr
          (Multiset.mem_filter.mp (Multiset.mem_toFinset.mp he)).1)
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hSsub, fun e he ↦ ?_⟩
      obtain ⟨heSupp, heNotS⟩ := Finset.mem_sdiff.mp he
      by_cases hFH : e ∈ α.F_miss ∪ H
      · rcases Finset.mem_union.mp hFH with hf | hh
        · exact Or.inr (Or.inl hf)
        · exact Or.inr (Or.inr (hw_sub H hH e hh))
      · left
        have heOut : e ∈ (α.E.filter (· ∉ α.F_miss ∪ H)).toFinset :=
          Multiset.mem_toFinset.mpr (Multiset.mem_filter.mpr ⟨Multiset.mem_toFinset.mp heSupp,
            hFH⟩)
        have hc_eq : (α.E.filter (· ∉ α.F_miss ∪ H)).count e = α.E.count e := by
          rw [Multiset.count_filter, ite_eq_left hFH]
        have hpos : 1 ≤ α.E.count e := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp heSupp)
        by_contra hlt
        have hc1 : (α.E.filter (· ∉ α.F_miss ∪ H)).count e = 1 := by omega
        exact heNotS (hSc e heOut hc1)
    have hiso_eq : ((α.withMissingOnly (α.F_miss ∪ H)).withSimpleEdges S).isolatedVerts =
        (α.withSimpleEdges S).isolatedVerts := rfl
    rw [hiso_eq]
    exact Finset.le_sup' (f := fun T ↦
      (((1 - p) / p) ^ ((α.E.card : ℤ) - (T.card : ℤ) - 2 * ((α.edgeSupport \ T).card : ℤ))) *
        (n : ℝ) ^ (α.v + (α.withSimpleEdges T).isolatedVerts.card)) hS_in
  have hsum_le : ∑ H ∈ κ, Real.sqrt (Cslib.BitString.bernoulliAverage p (fun ω ↦
        Matrix.trace (matH H ω * (matH H ω)ᵀ))) ≤ Real.sqrt B := by
    calc ∑ H ∈ κ, _
        ≤ ∑ H ∈ κ, w H * Real.sqrt B := Finset.sum_le_sum hH_le
      _ = (∑ H ∈ κ, w H) * Real.sqrt B := (Finset.sum_mul _ _ _).symm
      _ ≤ 1 * Real.sqrt B := mul_le_mul_of_nonneg_right hw_sum (Real.sqrt_nonneg _)
      _ = Real.sqrt B := one_mul _
  calc Cslib.BitString.bernoulliAverage p (fun ω ↦
          Matrix.trace ((∑ H ∈ κ, matH H ω) * (∑ H ∈ κ, matH H ω)ᵀ))
      ≤ (∑ H ∈ κ, Real.sqrt (Cslib.BitString.bernoulliAverage p (fun ω ↦
          Matrix.trace (matH H ω * (matH H ω)ᵀ)))) ^ 2 := hfrob2
    _ ≤ (Real.sqrt B) ^ 2 := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _)
        hsum_le 2
    _ = B := Real.sq_sqrt hB_nn

end Papers.arxiv_2111_09250


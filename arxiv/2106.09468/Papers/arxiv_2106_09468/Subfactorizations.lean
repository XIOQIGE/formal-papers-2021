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

public import Papers.arxiv_2106_09468.ProductLift

import Mathlib.Data.Set.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.FreeAbelianGroup
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.SetTheory.Cardinal.Free

/-!
# Vertex-Regular 1-Factorizations with Regular Subfactorizations

This module formalizes the main subfactorization existence theorem and complete-graph corollary of
Costa and Traetta (`arXiv:2106.09468v1`):

1. **Main subfactorization theorem** (`exists_vertexRegular_subfactorization_completeEquipartite`):
   given an `H`-regular `1`-factorization of `K_{m'}[n']` and cardinals `m, n` with `m * n`
   infinite, `CardinalDivides m' m`, and `CardinalDivides n' n`, there exists a `G`-regular
   `1`-factorization of `K_m[n]` containing it as a subfactorization.
2. **Complete-graph subfactorization characterization**
   (`exists_vertexRegular_subfactorization_completeGraph_iff`): for a regular `1`-factorization of
   `K_{m'}` and an infinite cardinal `m`, `K_m` admits a regular `1`-factorization containing it as
   a subfactorization if and only if `CardinalDivides m' m`.

## Main declarations

* `exists_vertexRegular_subfactorization_completeEquipartite`: subfactorization theorem for
  infinite complete equipartite graphs `K_m[n]`.
* `exists_vertexRegular_subfactorization_completeGraph_iff`: necessary and sufficient condition
  for regular subfactorizations of infinite complete graphs `K_m`.

## Source correspondence

Corresponds to Theorem 5.2 and Corollary 5.3 of `main.tex` (`arXiv:2106.09468v1`).

## Formalization notes

Two proof-step discrepancies in Theorem 5.2 (`main.tex:512-525`) are repaired here and
documented with explicit counterexamples in `Papers/arxiv_2106_09468/ErrataCounterexamples.lean`
(see `README.md#formalization-notes` §1.2–1.3):
1. `main.tex:512` swaps the orders of `G₁` and `L₁` (`|G₁| = n/n'`, `|L₁| = m/m'`); with
   `L = L₁ × K`, the resulting Cayley graph has `|G : L| = n/n' · m'` and `|L| = m/m' · n'`
   rather than `K_m[n]`. Using `|G₁| = m/m'` and `|L₁| = n/n'` gives `#(G ⧸ L) = m` and `#L = n`.
2. `main.tex:523-525` asserts that `((G₁ × L₁) \ {0}) × U ⊆ G \ (H ∪ L)` when `U` is the set of
   non-involutions of `H`, which fails when `G₁ = 1` (`m = m'`) and `U ∩ K ≠ ∅`. Choosing an
   infinite factor (`G₁` when `m` is infinite, or `L₁` when `m` is finite) to be a free abelian
   group ensures non-involutions of cardinality `#G` inside `G \ (H ∪ L)` whenever `G \ L ≠ ∅`.
-/

public section

namespace Papers.arxiv_2106_09468

open SimpleGraph
open scoped Cardinal

section NestedTheorem

universe u v

private noncomputable def canonGroup (κ : Cardinal.{u}) : Type u :=
  Multiplicative (FreeAbelianGroup {_x : κ.out // Cardinal.aleph0 ≤ κ}) ×
    ULift.{u} (Multiplicative (ZMod (if Cardinal.aleph0 ≤ κ then 1 else κ.toNat)))

private noncomputable instance instGroupCanonGroup (κ : Cardinal.{u}) :
    Group (canonGroup κ) := by
  dsimp only [canonGroup]
  infer_instance

private lemma card_canonGroup {κ : Cardinal.{u}} (hκ : κ ≠ 0) :
    #(canonGroup κ) = κ := by
  dsimp only [canonGroup]
  rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]
  split_ifs with hinf
  · have hsub : ({_x : κ.out // Cardinal.aleph0 ≤ κ}) ≃ κ.out :=
      Equiv.subtypeUnivEquiv fun _ ↦ hinf
    have hne_out : Nonempty κ.out :=
      Cardinal.mk_ne_zero_iff.mp (by rw [Cardinal.mk_out]; exact hκ)
    have hne : Nonempty {_x : κ.out // Cardinal.aleph0 ≤ κ} := by
      obtain ⟨a⟩ := hne_out
      exact ⟨⟨a, hinf⟩⟩
    have h1 : #(Multiplicative (FreeAbelianGroup {_x : κ.out // Cardinal.aleph0 ≤ κ})) = κ := by
      have hm : #(Multiplicative (FreeAbelianGroup {_x : κ.out // Cardinal.aleph0 ≤ κ})) =
          #(FreeAbelianGroup {_x : κ.out // Cardinal.aleph0 ≤ κ}) :=
        Cardinal.mk_congr Multiplicative.toAdd
      rw [hm, Cardinal.mk_freeAbelianGroup, Cardinal.mk_congr hsub, Cardinal.mk_out,
        max_eq_left hinf]
    have h2 : #(ULift.{u} (Multiplicative (ZMod 1))) = 1 := by
      rw [Cardinal.mk_uLift, Cardinal.mk_congr Multiplicative.toAdd,
        Cardinal.mk_fintype, ZMod.card, Nat.cast_one, Cardinal.lift_one]
    rw [h1, h2, mul_one]
  · have hempty : IsEmpty {_x : κ.out // Cardinal.aleph0 ≤ κ} := ⟨fun x ↦ hinf x.2⟩
    have h1 : #(Multiplicative (FreeAbelianGroup {_x : κ.out // Cardinal.aleph0 ≤ κ})) = 1 := by
      have _ : Subsingleton (FreeAbelianGroup {_x : κ.out // Cardinal.aleph0 ≤ κ}) := inferInstance
      have _ : Unique (Multiplicative (FreeAbelianGroup {_x : κ.out // Cardinal.aleph0 ≤ κ})) :=
        { default := 1, uniq := fun x ↦ Subsingleton.elim x 1 }
      exact Cardinal.mk_eq_one _
    have hlt : κ < Cardinal.aleph0 := lt_of_not_ge hinf
    have hpos : 0 < κ.toNat := Cardinal.toNat_pos.mpr ⟨hκ, hlt⟩
    have _ : NeZero κ.toNat := ⟨hpos.ne'⟩
    have h2 : #(ULift.{u} (Multiplicative (ZMod κ.toNat))) = κ := by
      rw [Cardinal.mk_uLift, Cardinal.mk_congr Multiplicative.toAdd,
        Cardinal.mk_fintype, ZMod.card, Cardinal.lift_natCast,
        Cardinal.cast_toNat_of_lt_aleph0 hlt]
    rw [h1, h2, one_mul]

private lemma exists_sq_ne_one_canonGroup {κ : Cardinal.{u}} (hinf : Cardinal.aleph0 ≤ κ) :
    ∃ z : canonGroup κ, z * z ≠ 1 := by
  have hne0 : κ ≠ 0 := (Cardinal.aleph0_pos.trans_le hinf).ne'
  have hne_out : Nonempty κ.out :=
    Cardinal.mk_ne_zero_iff.mp (by rw [Cardinal.mk_out]; exact hne0)
  obtain ⟨a⟩ := hne_out
  let x0 : Multiplicative (FreeAbelianGroup {_x : κ.out // Cardinal.aleph0 ≤ κ}) :=
    Multiplicative.ofAdd (FreeAbelianGroup.of ⟨a, hinf⟩)
  refine ⟨(x0, 1), fun heq ↦ ?_⟩
  have hfst : x0 * x0 = 1 := congrArg Prod.fst heq
  let φ : FreeAbelianGroup {_x : κ.out // Cardinal.aleph0 ≤ κ} →+ ℤ :=
    FreeAbelianGroup.lift (fun _ ↦ (1 : ℤ))
  have h0 : φ (Multiplicative.toAdd (x0 * x0)) = φ 0 :=
    congrArg
      (fun z : Multiplicative (FreeAbelianGroup {_x : κ.out // Cardinal.aleph0 ≤ κ}) ↦
        φ (Multiplicative.toAdd z)) hfst
  simp [x0, φ] at h0

private lemma card_sdiff_involutionSet_canonGroup {κ : Cardinal.{u}}
    (hinf : Cardinal.aleph0 ≤ κ) :
    #((involutionSet (canonGroup κ) ∪ {(1 : canonGroup κ)})ᶜ : Set (canonGroup κ)) = κ := by
  have hne0 : κ ≠ 0 := (Cardinal.aleph0_pos.trans_le hinf).ne'
  have hcard : #(canonGroup κ) = κ := card_canonGroup hne0
  have _ : Infinite (canonGroup κ) := Cardinal.infinite_iff.mpr (hcard.symm ▸ hinf)
  have hne : ((involutionSet (canonGroup κ) ∪ {(1 : canonGroup κ)})ᶜ).Nonempty := by
    obtain ⟨z0, hz0_sq⟩ := exists_sq_ne_one_canonGroup hinf
    refine ⟨z0, ?_⟩
    rintro (hinv | h1)
    · exact hz0_sq (mem_involutionSet_iff.mp hinv).2
    · rw [Set.mem_singleton_iff] at h1
      exact hz0_sq (by simp [h1])
  have hcompl := card_sdiff_involutionSet_singleton_one hne
  exact hcompl.trans hcard

/-- For nonzero cardinals `a` and `a'` satisfying `CardinalDivides a' a`, the cardinal quotient
`cardinalQuot a a'` is nonzero and satisfies `cardinalQuot a a' * a' = a`. -/
theorem cardinalQuot_mul_eq {a a' : Cardinal.{u}} (ha : a ≠ 0) (ha' : a' ≠ 0)
    (hdvd : CardinalDivides a' a) :
    cardinalQuot a a' * a' = a ∧ cardinalQuot a a' ≠ 0 := by
  rcases le_or_gt Cardinal.aleph0 a with hinf | hfin
  · rw [cardinalQuot_of_aleph0_le hinf]
    have hle : a' ≤ a := by
      rcases (cardinalDivides_iff.mp hdvd) with ⟨-, hle⟩ | ⟨hlt, _⟩
      · exact hle
      · exact absurd hinf hlt.not_ge
    refine ⟨?_, (Cardinal.aleph0_pos.trans_le hinf).ne'⟩
    rw [Cardinal.mul_eq_max_of_aleph0_le_left hinf ha', max_eq_left hle]
  · rw [cardinalQuot_of_lt_aleph0 hfin]
    have hdvd_nat : a'.toNat ∣ a.toNat := by
      have hd : a' ∣ a := (cardinalDivides_iff_dvd ha').mp hdvd
      have hle_a' : a' ≤ a := Cardinal.le_of_dvd ha hd
      have ha'_fin : a' < Cardinal.aleph0 := hle_a'.trans_lt hfin
      obtain ⟨k, hk⟩ := hd
      have hk_fin : k < Cardinal.aleph0 := by
        by_contra hkinf
        rw [not_lt] at hkinf
        have hak : Cardinal.aleph0 ≤ a := by
          rw [hk, Cardinal.mul_eq_max_of_aleph0_le_right ha' hkinf]
          exact hkinf.trans (le_max_right _ _)
        exact (hfin.not_ge hak).elim
      refine ⟨k.toNat, ?_⟩
      have hcast : (a.toNat : Cardinal.{u}) = ((a'.toNat * k.toNat : ℕ) : Cardinal.{u}) := by
        rw [Nat.cast_mul, Cardinal.cast_toNat_of_lt_aleph0 hfin,
          Cardinal.cast_toNat_of_lt_aleph0 ha'_fin,
          Cardinal.cast_toNat_of_lt_aleph0 hk_fin, hk]
      exact Nat.cast_injective hcast
    have ha_pos : 0 < a.toNat := (Cardinal.toNat_pos.mpr ⟨ha, hfin⟩)
    have hle_nat : a'.toNat ≤ a.toNat := Nat.le_of_dvd ha_pos hdvd_nat
    have ha'_fin : a' < Cardinal.aleph0 :=
      (Cardinal.le_of_dvd ha ((cardinalDivides_iff_dvd ha').mp hdvd)).trans_lt hfin
    have hq_pos : 0 < a.toNat / a'.toNat :=
      Nat.div_pos hle_nat (Cardinal.toNat_pos.mpr ⟨ha', ha'_fin⟩)
    refine ⟨?_, by simp [hq_pos.ne']⟩
    calc
      ((a.toNat / a'.toNat : ℕ) : Cardinal.{u}) * a'
          = ((a.toNat / a'.toNat : ℕ) : Cardinal.{u}) * (a'.toNat : Cardinal.{u}) := by
              rw [Cardinal.cast_toNat_of_lt_aleph0 ha'_fin]
      _ = (((a.toNat / a'.toNat) * a'.toNat : ℕ) : Cardinal.{u}) := (Nat.cast_mul _ _).symm
      _ = (a.toNat : Cardinal.{u}) := by rw [Nat.div_mul_cancel hdvd_nat]
      _ = a := Cardinal.cast_toNat_of_lt_aleph0 hfin

/-- Given an `H`-regular `1`-factorization `F'` of `completeEquipartiteGraphCard m' n'` and
cardinals `m, n : Cardinal.{u}` such that `m * n` is infinite, `CardinalDivides m' m`, and
`CardinalDivides n' n`, there exists a group `G` and a `G`-regular `1`-factorization `F` of
`completeEquipartiteGraphCard m n` containing `F'` as a subfactorization via an induced graph
embedding `e : completeEquipartiteGraphCard m' n' ↪g completeEquipartiteGraphCard m n`. -/
theorem exists_vertexRegular_subfactorization_completeEquipartite
    {H : Type u} [Group H] {ι' : Type v}
    {m' n' m n : Cardinal.{u}}
    {F' : ι' → SimpleGraph (m'.out × n'.out)}
    (hF' : (completeEquipartiteGraphCard m' n').IsKFactorization 1 F')
    (hreg' : IsVertexRegularFamily H F')
    (hinf : Cardinal.aleph0 ≤ m * n)
    (hm : CardinalDivides m' m) (hn : CardinalDivides n' n) :
    ∃ (G : Type u) (_ : Group G) (ι : Type (max u v))
      (F : ι → SimpleGraph (m.out × n.out))
      (e : completeEquipartiteGraphCard m' n' ↪g completeEquipartiteGraphCard m n),
      (completeEquipartiteGraphCard m n).IsKFactorization 1 F ∧
      IsVertexRegularFamily G F ∧
      IsSubfactorization F' F e := by
  obtain ⟨S, φ, hS, hF_H, hreg_H⟩ :=
    exists_leftRegular_iso_cayley_of_isVertexRegularFamily hF' hreg'
  obtain ⟨K, hK_carr, hK_card, hHK_card⟩ :=
    exists_subgroup_of_completeEquipartite_iso_mulCayley hS φ
  have hS_eq : S = (K : Set H)ᶜ := by
    rw [hK_carr, compl_compl]
  let F_H : ι' → SimpleGraph H := fun i ↦ (F' i).map φ.toEquiv.toEmbedding
  have hF_HK : (mulCayley (K : Set H)ᶜ).IsKFactorization 1 F_H := by
    rwa [← hS_eq]
  have hm_ne0 : m ≠ 0 := fun h ↦ by
    have h0 : Cardinal.aleph0 ≤ 0 := by rw [h, zero_mul] at hinf; exact hinf
    exact h0.not_gt Cardinal.aleph0_pos
  have hn_ne0 : n ≠ 0 := fun h ↦ by
    have h0 : Cardinal.aleph0 ≤ 0 := by rw [h, mul_zero] at hinf; exact hinf
    exact h0.not_gt Cardinal.aleph0_pos
  have hn'_ne0 : n' ≠ 0 := by
    rw [← hK_card]
    exact Cardinal.mk_ne_zero _
  have hm'_ne0 : m' ≠ 0 := by
    rw [← hHK_card]
    have _ : Nonempty (H ⧸ K) := ⟨(1 : H)⟩
    exact Cardinal.mk_ne_zero (H ⧸ K)
  obtain ⟨hm_mul, hqm_ne0⟩ := cardinalQuot_mul_eq hm_ne0 hm'_ne0 hm
  obtain ⟨hn_mul, hqn_ne0⟩ := cardinalQuot_mul_eq hn_ne0 hn'_ne0 hn
  let G₁ : Type u := canonGroup (cardinalQuot m m')
  let L₁ : Type u := canonGroup (cardinalQuot n n')
  let G : Type u := (G₁ × L₁) × H
  have hG₁_card : #G₁ = cardinalQuot m m' := card_canonGroup hqm_ne0
  have hL₁_card : #L₁ = cardinalQuot n n' := card_canonGroup hqn_ne0
  let L : Subgroup G :=
    { carrier := {p : G | p.1.1 = 1 ∧ p.2 ∈ K}
      mul_mem' := fun {a b} ha hb ↦
        ⟨by change a.1.1 * b.1.1 = 1; rw [ha.1, hb.1, one_mul], K.mul_mem ha.2 hb.2⟩
      one_mem' := ⟨rfl, K.one_mem⟩
      inv_mem' := fun {a} ha ↦
        ⟨by change a.1.1⁻¹ = 1; rw [ha.1, inv_one], K.inv_mem ha.2⟩ }
  have hL_card : #L = n := by
    let eL : L ≃ L₁ × K :=
      { toFun := fun ⟨⟨⟨_, l₁⟩, h⟩, _, hK⟩ ↦ (l₁, ⟨h, hK⟩)
        invFun := fun ⟨l₁, ⟨h, hK⟩⟩ ↦ ⟨((1, l₁), h), rfl, hK⟩
        left_inv := fun ⟨⟨⟨g₁, l₁⟩, h⟩, hg₁, hK⟩ ↦ by
          apply Subtype.ext
          dsimp at hg₁
          subst hg₁
          rfl
        right_inv := fun ⟨l₁, ⟨h, hK⟩⟩ ↦ rfl }
    calc
      #L = #(L₁ × K) := Cardinal.mk_congr eL
      _ = #L₁ * #K := by simp [Cardinal.mk_prod]
      _ = cardinalQuot n n' * n' := by rw [hL₁_card, hK_card]
      _ = n := hn_mul
  have hQ_card : #(G ⧸ L) = m := by
    let qMap : (G ⧸ L) → G₁ × (H ⧸ K) := fun q ↦ (q.out.1.1, (q.out.2 : H ⧸ K))
    have hq_bij : Function.Bijective qMap := by
      refine ⟨fun q₁ q₂ heq ↦ ?_, fun ⟨g₁, qH⟩ ↦ ?_⟩
      · have hfst : q₁.out.1.1 = q₂.out.1.1 := congrArg (fun p : G₁ × (H ⧸ K) ↦ p.1) heq
        have hsnd : (q₁.out.2 : H ⧸ K) = (q₂.out.2 : H ⧸ K) :=
          congrArg (fun p : G₁ × (H ⧸ K) ↦ p.2) heq
        have hK : q₁.out.2⁻¹ * q₂.out.2 ∈ K := QuotientGroup.eq.mp hsnd
        have hmemL : q₁.out⁻¹ * q₂.out ∈ L :=
          ⟨by change q₁.out.1.1⁻¹ * q₂.out.1.1 = 1; rw [hfst, inv_mul_cancel], hK⟩
        have hq : (q₁.out : G ⧸ L) = (q₂.out : G ⧸ L) := QuotientGroup.eq.mpr hmemL
        simpa [QuotientGroup.out_eq'] using hq
      · let g₀ : G := ((g₁, (1 : L₁)), qH.out)
        refine ⟨(g₀ : G ⧸ L), ?_⟩
        have hmemL : ((g₀ : G ⧸ L).out)⁻¹ * g₀ ∈ L :=
          QuotientGroup.eq.mp (QuotientGroup.out_eq' (g₀ : G ⧸ L))
        have h1 : (g₀ : G ⧸ L).out.1.1⁻¹ * g₁ = 1 := hmemL.1
        ext
        · exact inv_mul_eq_one.mp h1
        · exact (QuotientGroup.eq.mpr hmemL.2).trans (QuotientGroup.out_eq' qH)
    calc
      #(G ⧸ L) = #(G₁ × (H ⧸ K)) := Cardinal.mk_congr (Equiv.ofBijective qMap hq_bij)
      _ = #G₁ * #(H ⧸ K) := by simp [Cardinal.mk_prod]
      _ = cardinalQuot m m' * m' := by rw [hG₁_card, hHK_card]
      _ = m := hm_mul
  have hG_card : #G = m * n := by
    calc
      #G = #((G ⧸ L) × L) := Cardinal.mk_congr Subgroup.groupEquivQuotientProdSubgroup
      _ = #(G ⧸ L) * #L := by simp [Cardinal.mk_prod]
      _ = m * n := by rw [hQ_card, hL_card]
  have hinf_G : Infinite G := Cardinal.infinite_iff.mpr (hG_card ▸ hinf)
  let S_H : Set G := {p : G | p.1 = 1 ∧ p.2 ∉ K}
  let S_rest : Set G := (L : Set G)ᶜ \ S_H
  obtain ⟨F₁, hS_H_conn, hF₁_kfac, hF₁_reg, hF₁_sub⟩ :=
    exists_prod_leftRegular_subfactorization (G₁ := G₁ × L₁) K hF_HK hreg_H
  have hS_rest_conn : IsConnectionSet S_rest := (isConnectionSet_subgroup_compl L).sdiff hS_H_conn
  have hS_rest_card : #(S_rest \ involutionSet G : Set G) = 0 ∨
      #(S_rest \ involutionSet G : Set G) = #G := by
    by_cases hm1 : m = 1
    · left
      have hQ1 : #(G ⧸ L) = 1 := hQ_card.trans hm1
      have hsub : Subsingleton (G ⧸ L) := Cardinal.le_one_iff_subsingleton.mp hQ1.le
      have hL_top : L = ⊤ := by
        rw [Subgroup.eq_top_iff']
        intro g
        have hq : (g : G ⧸ L) = ((1 : G) : G ⧸ L) := hsub.elim _ _
        simpa using QuotientGroup.eq.mp hq.symm
      have hemp : S_rest = ∅ := by
        ext p
        simp [S_rest, hL_top]
      rw [hemp, Set.empty_sdiff]
      simp
    · right
      apply le_antisymm (Cardinal.mk_subtype_le (· ∈ S_rest \ involutionSet G))
      rcases le_or_gt Cardinal.aleph0 m with hm_inf | hm_fin
      · have hqm_eq : cardinalQuot m m' = m := cardinalQuot_of_aleph0_le hm_inf
        let U₁ : Set G₁ := (involutionSet G₁ ∪ {(1 : G₁)})ᶜ
        have hU₁_card : #U₁ = m := by
          have hqm_inf : Cardinal.aleph0 ≤ cardinalQuot m m' := hqm_eq.symm ▸ hm_inf
          exact (card_sdiff_involutionSet_canonGroup hqm_inf).trans hqm_eq
        have hU₁_eq_G₁ : #U₁ = #G₁ := hU₁_card.trans (hG₁_card.trans hqm_eq).symm
        obtain ⟨eU₁⟩ := Cardinal.eq.mp hU₁_eq_G₁
        let inj : (U₁ × L₁ × H) → (S_rest \ involutionSet G : Set G) :=
          fun ⟨⟨g₁, hg₁⟩, l₁, h⟩ ↦
            ⟨((g₁, l₁), h), ⟨⟨fun hL ↦ by
              have hg₁1 : g₁ = 1 := hL.1
              exact hg₁ (Or.inr (Set.mem_singleton_iff.mpr hg₁1)),
              fun hSH ↦ by
                have hg₁1 : g₁ = 1 := congrArg Prod.fst hSH.1
                exact hg₁ (Or.inr (Set.mem_singleton_iff.mpr hg₁1))⟩,
              fun hinv ↦ by
                have hsq : g₁ * g₁ = 1 := congrArg (fun p : G ↦ p.1.1)
                  ((mem_involutionSet_iff.mp hinv).2)
                apply hg₁
                by_cases hg₁1 : g₁ = 1
                · exact Or.inr (Set.mem_singleton_iff.mpr hg₁1)
                · exact Or.inl (mem_involutionSet_iff.mpr ⟨hg₁1, hsq⟩)⟩⟩
        have hinj : Function.Injective inj := by
          rintro ⟨⟨g₁, _⟩, l₁, h⟩ ⟨⟨g₂, _⟩, l₂, h'⟩ heq
          have hval : ((g₁, l₁), h) = ((g₂, l₂), h') := congrArg Subtype.val heq
          have h1 : g₁ = g₂ := congrArg (fun p : G ↦ p.1.1) hval
          have h2 : l₁ = l₂ := congrArg (fun p : G ↦ p.1.2) hval
          have h3 : h = h' := congrArg Prod.snd hval
          subst h1 h2 h3
          rfl
        have eG_prod : G ≃ U₁ × L₁ × H :=
          { toFun := fun ⟨⟨g₁, l₁⟩, h⟩ ↦ (eU₁.symm g₁, l₁, h)
            invFun := fun ⟨u, l₁, h⟩ ↦ ((eU₁ u, l₁), h)
            left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ by simp
            right_inv := fun ⟨_, _, _⟩ ↦ by simp }
        calc
          #G = #(U₁ × L₁ × H) := Cardinal.mk_congr eG_prod
          _ ≤ #(S_rest \ involutionSet G : Set G) := Cardinal.mk_le_of_injective hinj
      · have hn_inf : Cardinal.aleph0 ≤ n := by
          by_contra hn_fin
          rw [not_le] at hn_fin
          exact hinf.not_gt (Cardinal.mul_lt_aleph0 hm_fin hn_fin)
        have hqn_eq : cardinalQuot n n' = n := cardinalQuot_of_aleph0_le hn_inf
        let U₂ : Set L₁ := (involutionSet L₁ ∪ {(1 : L₁)})ᶜ
        have hU₂_card : #U₂ = n := by
          have hqn_inf : Cardinal.aleph0 ≤ cardinalQuot n n' := hqn_eq.symm ▸ hn_inf
          exact (card_sdiff_involutionSet_canonGroup hqn_inf).trans hqn_eq
        have hG_eq_n : #G = n := by
          rw [hG_card, Cardinal.mul_eq_max_of_aleph0_le_right hm_ne0 hn_inf,
            max_eq_right (hm_fin.le.trans hn_inf)]
        have hU₂_eq_G : #U₂ = #G := hU₂_card.trans hG_eq_n.symm
        have hm_gt1 : (1 : Cardinal.{u}) < m := by
          have hm_nat : (m.toNat : Cardinal.{u}) = m := Cardinal.cast_toNat_of_lt_aleph0 hm_fin
          have hm_pos : 0 < m.toNat := Cardinal.toNat_pos.mpr ⟨hm_ne0, hm_fin⟩
          have hm_ne1 : m.toNat ≠ 1 := fun h1 ↦ hm1 (by rw [← hm_nat, h1, Nat.cast_one])
          have h2 : 1 < m.toNat := by omega
          simpa [hm_nat] using (Nat.one_lt_cast (α := Cardinal.{u})).mpr h2
        have hntriv : Nontrivial G₁ ∨ Nontrivial (H ⧸ K) := by
          by_contra hnone
          rw [not_or, not_nontrivial_iff_subsingleton, not_nontrivial_iff_subsingleton] at hnone
          obtain ⟨hsub1, hsub2⟩ := hnone
          have h1 : #G₁ ≤ 1 := Cardinal.le_one_iff_subsingleton.mpr hsub1
          have h2 : #(H ⧸ K) ≤ 1 := Cardinal.le_one_iff_subsingleton.mpr hsub2
          have hm_le : m ≤ 1 := by
            calc
              m = cardinalQuot m m' * m' := hm_mul.symm
              _ = #G₁ * #(H ⧸ K) := by rw [hG₁_card, hHK_card]
              _ ≤ 1 * 1 := mul_le_mul' h1 h2
              _ = 1 := mul_one 1
          exact hm_gt1.not_ge hm_le
        rcases hntriv with hG₁_nt | hHK_nt
        · obtain ⟨g₁, hg₁⟩ := exists_ne (1 : G₁)
          let inj : U₂ → (S_rest \ involutionSet G : Set G) := fun ⟨l₁, hl₁⟩ ↦
            ⟨((g₁, l₁), (1 : H)), ⟨⟨fun hL ↦ hg₁ hL.1, fun hSH ↦
              hg₁ (congrArg Prod.fst hSH.1)⟩, fun hinv ↦ by
                have hsq : l₁ * l₁ = 1 := congrArg (fun p : G ↦ p.1.2)
                  (mem_involutionSet_iff.mp hinv).2
                apply hl₁
                by_cases hl₁1 : l₁ = 1
                · exact Or.inr (Set.mem_singleton_iff.mpr hl₁1)
                · exact Or.inl (mem_involutionSet_iff.mpr ⟨hl₁1, hsq⟩)⟩⟩
          have hinj : Function.Injective inj := fun ⟨l₁, _⟩ ⟨l₂, _⟩ heq ↦ by
            have hval := congrArg (fun p : (S_rest \ involutionSet G : Set G) ↦ p.1.1.2) heq
            exact Subtype.ext hval
          calc
            #G = #U₂ := hU₂_eq_G.symm
            _ ≤ #(S_rest \ involutionSet G : Set G) := Cardinal.mk_le_of_injective hinj
        · obtain ⟨q, hq1⟩ := exists_ne ((1 : H) : H ⧸ K)
          obtain ⟨h₀, rfl⟩ := QuotientGroup.mk_surjective q
          have hh₀K : h₀ ∉ K := fun hmem ↦ hq1 (QuotientGroup.eq.mpr (by simpa using hmem)).symm
          let inj : U₂ → (S_rest \ involutionSet G : Set G) := fun ⟨l₁, hl₁⟩ ↦
            ⟨(((1 : G₁), l₁), h₀), ⟨⟨fun hL ↦ hh₀K hL.2, fun hSH ↦ by
              have hl₁1 : l₁ = 1 := congrArg Prod.snd hSH.1
              exact hl₁ (Or.inr (Set.mem_singleton_iff.mpr hl₁1))⟩, fun hinv ↦ by
                have hsq : l₁ * l₁ = 1 := congrArg (fun p : G ↦ p.1.2)
                  (mem_involutionSet_iff.mp hinv).2
                apply hl₁
                by_cases hl₁1 : l₁ = 1
                · exact Or.inr (Set.mem_singleton_iff.mpr hl₁1)
                · exact Or.inl (mem_involutionSet_iff.mpr ⟨hl₁1, hsq⟩)⟩⟩
          have hinj : Function.Injective inj := fun ⟨l₁, _⟩ ⟨l₂, _⟩ heq ↦ by
            have hval := congrArg (fun p : (S_rest \ involutionSet G : Set G) ↦ p.1.1.2) heq
            exact Subtype.ext hval
          calc
            #G = #U₂ := hU₂_eq_G.symm
            _ ≤ #(S_rest \ involutionSet G : Set G) := Cardinal.mk_le_of_injective hinj
  let _ : Infinite G := hinf_G
  obtain ⟨ι₂, F₂, hF₂_kfac, hF₂_reg⟩ :=
    exists_leftRegular_oneFactorization_cayley hS_rest_conn hS_rest_card
  let F_G : ι' ⊕ ι₂ → SimpleGraph G := Sum.elim F₁ F₂
  have hSunion : S_H ∪ S_rest = (L : Set G)ᶜ := by
    ext p
    simp only [Set.mem_union, Set.mem_sdiff, Set.mem_compl_iff, SetLike.mem_coe, S_H, S_rest]
    constructor
    · rintro (⟨hp1, hpK⟩ | ⟨hpL, -⟩)
      · intro hpL
        exact hpK hpL.2
      · exact hpL
    · intro hpL
      by_cases hp1 : p.1 = 1
      · left
        refine ⟨hp1, fun hpK ↦ hpL ⟨by simp [hp1], hpK⟩⟩
      · right
        exact ⟨hpL, fun hSH ↦ hp1 hSH.1⟩
  have hSdisj : Disjoint S_H S_rest := by
    rw [Set.disjoint_left]
    intro p hpSH hpRest
    exact hpRest.2 hpSH
  have hmul_union : mulCayley (L : Set G)ᶜ = mulCayley S_H ⊔ mulCayley S_rest := by
    rw [← hSunion, mulCayley_union]
  have hF_G_kfac : (mulCayley (L : Set G)ᶜ).IsKFactorization 1 F_G := by
    refine ⟨fun j ↦ ?_, fun j₁ j₂ hij ↦ ?_, ?_⟩
    · rcases j with i | k
      · exact (hF₁_kfac.isKFactor i).mono_graph (hmul_union ▸ le_sup_left)
      · exact (hF₂_kfac.isKFactor k).mono_graph (hmul_union ▸ le_sup_right)
    · rcases j₁ with i₁ | k₁ <;> rcases j₂ with i₂ | k₂
      · exact hF₁_kfac.pairwise_disjoint (fun h ↦ hij (congrArg Sum.inl h))
      · rw [disjoint_iff]
        ext p q
        simp only [inf_adj, bot_adj, iff_false, not_and, F_G, Sum.elim_inl, Sum.elim_inr]
        intro h1 h2
        have hm1 : (mulCayley S_H).Adj p q := (hF₁_kfac.isKFactor i₁).le h1
        have hm2 : (mulCayley S_rest).Adj p q := (hF₂_kfac.isKFactor k₂).le h2
        rw [mulCayley_adj_iff_of_isConnectionSet hS_H_conn] at hm1
        rw [mulCayley_adj_iff_of_isConnectionSet hS_rest_conn] at hm2
        exact Set.disjoint_left.mp hSdisj hm1 hm2
      · rw [disjoint_iff]
        ext p q
        simp only [inf_adj, bot_adj, iff_false, not_and, F_G, Sum.elim_inl, Sum.elim_inr]
        intro h1 h2
        have hm1 : (mulCayley S_rest).Adj p q := (hF₂_kfac.isKFactor k₁).le h1
        have hm2 : (mulCayley S_H).Adj p q := (hF₁_kfac.isKFactor i₂).le h2
        rw [mulCayley_adj_iff_of_isConnectionSet hS_rest_conn] at hm1
        rw [mulCayley_adj_iff_of_isConnectionSet hS_H_conn] at hm2
        exact Set.disjoint_left.mp hSdisj hm2 hm1
      · exact hF₂_kfac.pairwise_disjoint (fun h ↦ hij (congrArg Sum.inr h))
    · rw [hmul_union, ← hF₁_kfac.iSup_eq, ← hF₂_kfac.iSup_eq]
      apply le_antisymm
      · exact iSup_le fun j ↦ by
          rcases j with i | k
          · exact (le_iSup F₁ i).trans le_sup_left
          · exact (le_iSup F₂ k).trans le_sup_right
      · refine sup_le (iSup_le fun i ↦ le_iSup F_G (Sum.inl i))
          (iSup_le fun k ↦ le_iSup F_G (Sum.inr k))
  have hF_G_reg : IsLeftRegularFamily G F_G := by
    rw [isLeftRegularFamily_iff]
    intro g j
    rcases j with i | k
    · obtain ⟨i', hi'⟩ := (isLeftRegularFamily_iff.mp hF₁_reg) g i
      exact ⟨Sum.inl i', hi'⟩
    · obtain ⟨k', hk'⟩ := (isLeftRegularFamily_iff.mp hF₂_reg) g k
      exact ⟨Sum.inr k', hk'⟩
  let emb_H_fn : H ↪ G := Function.Embedding.sectR (1 : G₁ × L₁) H
  let emb_H : mulCayley (K : Set H)ᶜ ↪g mulCayley (L : Set G)ᶜ :=
    { toEmbedding := emb_H_fn
      map_rel_iff' := fun {x y} ↦ by
        rw [mulCayley_adj_iff_of_isConnectionSet (isConnectionSet_subgroup_compl L),
          mulCayley_adj_iff_of_isConnectionSet (isConnectionSet_subgroup_compl K)]
        change ¬ ((((1 : G₁), (1 : L₁))⁻¹ * ((1 : G₁), (1 : L₁))).1 = 1 ∧ x⁻¹ * y ∈ K) ↔
          x⁻¹ * y ∈ (K : Set H)ᶜ
        simp }
  have hF_G_sub : IsSubfactorization F_H F_G emb_H := by
    intro i j
    rcases j with i' | k'
    · simpa [F_G, emb_H, emb_H_fn] using hF₁_sub i i'
    · right
      rw [disjoint_iff]
      ext p q
      simp only [inf_adj, bot_adj, iff_false, not_and, F_G, Sum.elim_inr, map_adj]
      rintro ⟨u, v, huv, rfl, rfl⟩ h2
      have hm1 : (mulCayley S_H).Adj (emb_H_fn u) (emb_H_fn v) := by
        rw [mulCayley_adj_iff_of_isConnectionSet hS_H_conn]
        have hadj_H : (mulCayley (K : Set H)ᶜ).Adj u v := (hF_HK.isKFactor i).le huv
        rw [mulCayley_adj_iff_of_isConnectionSet (isConnectionSet_subgroup_compl K)] at hadj_H
        exact ⟨by change (1 : G₁ × L₁)⁻¹ * 1 = 1; simp, hadj_H⟩
      have hm2 : (mulCayley S_rest).Adj (emb_H_fn u) (emb_H_fn v) := (hF₂_kfac.isKFactor k').le h2
      rw [mulCayley_adj_iff_of_isConnectionSet hS_H_conn] at hm1
      rw [mulCayley_adj_iff_of_isConnectionSet hS_rest_conn] at hm2
      exact Set.disjoint_left.mp hSdisj hm1 hm2
  obtain ⟨ψ₀⟩ := mulCayley_subgroup_compl_iso_completeEquipartite L
  have hm_out : Nonempty ((#(G ⧸ L)).out ≃ m.out) := by
    rw [← Cardinal.eq, Cardinal.mk_out, Cardinal.mk_out, hQ_card]
  have hn_out : Nonempty ((#L).out ≃ n.out) := by
    rw [← Cardinal.eq, Cardinal.mk_out, Cardinal.mk_out, hL_card]
  obtain ⟨e₁⟩ := hm_out
  obtain ⟨e₂⟩ := hn_out
  let iso_mn :
      completeEquipartiteGraphCard #(G ⧸ L) #L ≃g completeEquipartiteGraphCard m n :=
    { toEquiv := Equiv.prodCongr e₁ e₂
      map_rel_iff' := fun {a b} ↦ by
        simp [e₁.injective.ne_iff] }
  let ψ : mulCayley (L : Set G)ᶜ ≃g completeEquipartiteGraphCard m n := ψ₀.trans iso_mn
  let F : (ι' ⊕ ι₂) → SimpleGraph (m.out × n.out) := fun j ↦ (F_G j).map ψ.toEquiv.toEmbedding
  let emb : completeEquipartiteGraphCard m' n' ↪g completeEquipartiteGraphCard m n :=
    { toEmbedding := (φ.toEquiv.toEmbedding.trans emb_H_fn).trans ψ.toEquiv.toEmbedding
      map_rel_iff' := fun {a b} ↦
        ψ.map_rel_iff.trans (emb_H.map_rel_iff.trans (hS_eq ▸ φ.map_rel_iff)) }
  refine ⟨G, inferInstance, ι' ⊕ ι₂, F, emb, hF_G_kfac.congr ψ,
    hF_G_reg.isVertexRegularFamily.congr_equiv ψ.toEquiv, fun i j ↦ ?_⟩
  have hmap_emb : (F' i).map emb.toEmbedding =
      ((F_H i).map emb_H.toEmbedding).map ψ.toEquiv.toEmbedding := by
    ext x y
    simp only [map_adj, F_H, emb, emb_H]
    constructor
    · rintro ⟨a, b, hab, rfl, rfl⟩
      exact ⟨emb_H_fn (φ a), emb_H_fn (φ b),
        ⟨φ a, φ b, ⟨a, b, hab, rfl, rfl⟩, rfl, rfl⟩, rfl, rfl⟩
    · rintro ⟨_, _, ⟨_, _, ⟨a, b, hab, rfl, rfl⟩, rfl, rfl⟩, rfl, rfl⟩
      exact ⟨a, b, hab, rfl, rfl⟩
  rw [hmap_emb]
  rcases hF_G_sub i j with hle | hdisj
  · left
    intro x y hxy
    rw [map_adj] at hxy
    obtain ⟨u, v, huv, rfl, rfl⟩ := hxy
    exact (map_adj_apply (f := ψ.toEquiv.toEmbedding) (G := F_G j)).mpr (hle huv)
  · right
    rw [disjoint_iff] at hdisj ⊢
    ext x y
    simp only [inf_adj, bot_adj, iff_false, not_and, F]
    intro h1 h2
    rw [map_adj] at h1 h2
    obtain ⟨u₁, v₁, huv₁, rfl, rfl⟩ := h1
    obtain ⟨u₂, v₂, huv₂, hu, hv⟩ := h2
    have hu_eq : u₂ = u₁ := ψ.toEquiv.injective hu
    have hv_eq : v₂ = v₁ := ψ.toEquiv.injective hv
    subst hu_eq hv_eq
    have hbot : (((F_H i).map emb_H.toEmbedding) ⊓ F_G j).Adj u₂ v₂ := ⟨huv₁, huv₂⟩
    rw [hdisj, bot_adj] at hbot
    exact hbot

/-- Given an `H`-regular `1`-factorization `F'` of `⊤ : SimpleGraph m'.out` and an infinite
cardinal `m`, there exists a group `G` and a `G`-regular `1`-factorization of
`⊤ : SimpleGraph m.out` containing `F'` as a subfactorization if and only if
`CardinalDivides m' m`. -/
theorem exists_vertexRegular_subfactorization_completeGraph_iff
    {H : Type u} [Group H] {ι' : Type v} {m' m : Cardinal.{u}}
    {F' : ι' → SimpleGraph m'.out}
    (hF' : (⊤ : SimpleGraph m'.out).IsKFactorization 1 F')
    (hreg' : IsVertexRegularFamily H F')
    (hm_inf : Cardinal.aleph0 ≤ m) :
    (∃ (G : Type u) (_ : Group G) (ι : Type (max u v))
      (F : ι → SimpleGraph m.out) (e : (⊤ : SimpleGraph m'.out) ↪g (⊤ : SimpleGraph m.out)),
      (⊤ : SimpleGraph m.out).IsKFactorization 1 F ∧
      IsVertexRegularFamily G F ∧
      IsSubfactorization F' F e) ↔
      CardinalDivides m' m := by
  constructor
  · rintro ⟨G, _, ι, F, e, -, -, -⟩
    left
    refine ⟨hm_inf, ?_⟩
    calc
      m' = #(m'.out) := (Cardinal.mk_out m').symm
      _ ≤ #(m.out) := Cardinal.mk_le_of_injective e.injective
      _ = m := Cardinal.mk_out m
  · intro hm_div
    obtain ⟨e1'⟩ := completeEquipartiteGraphCard_one_iso_top m'
    obtain ⟨e1⟩ := completeEquipartiteGraphCard_one_iso_top m
    let F1' : ι' → SimpleGraph (m'.out × (1 : Cardinal.{u}).out) :=
      fun i ↦ (F' i).map e1'.symm.toEquiv.toEmbedding
    have hinf : Cardinal.aleph0 ≤ m * 1 := by simpa using hm_inf
    have h1_div : CardinalDivides (1 : Cardinal.{u}) 1 := by
      right
      exact ⟨Cardinal.one_lt_aleph0, dvd_refl 1⟩
    obtain ⟨G, instG, ι, F1, emb1, hF1_kfac, hF1_reg, hF1_sub⟩ :=
      exists_vertexRegular_subfactorization_completeEquipartite
        (hF'.congr e1'.symm) (hreg'.congr_equiv e1'.symm.toEquiv) hinf hm_div h1_div
    let F : ι → SimpleGraph m.out := fun j ↦ (F1 j).map e1.toEquiv.toEmbedding
    let e_fn : m'.out ↪ m.out :=
      (e1'.symm.toEquiv.toEmbedding.trans emb1.toEmbedding).trans e1.toEquiv.toEmbedding
    let e : (⊤ : SimpleGraph m'.out) ↪g (⊤ : SimpleGraph m.out) :=
      { toEmbedding := e_fn
        map_rel_iff' := fun {a b} ↦ by simp [e_fn.injective.ne_iff] }
    refine ⟨G, instG, ι, F, e, hF1_kfac.congr e1, hF1_reg.congr_equiv e1.toEquiv, fun i j ↦ ?_⟩
    have hmap : (F' i).map e.toEmbedding =
        ((F1' i).map emb1.toEmbedding).map e1.toEquiv.toEmbedding := by
      ext x y
      simp only [map_adj, F1', e, e_fn]
      constructor
      · rintro ⟨a, b, hab, rfl, rfl⟩
        exact ⟨emb1 (e1'.symm a), emb1 (e1'.symm b), ⟨e1'.symm a, e1'.symm b,
          ⟨a, b, hab, rfl, rfl⟩, rfl, rfl⟩, rfl, rfl⟩
      · rintro ⟨_, _, ⟨_, _, ⟨a, b, hab, rfl, rfl⟩, rfl, rfl⟩, rfl, rfl⟩
        exact ⟨a, b, hab, rfl, rfl⟩
    rw [hmap]
    rcases hF1_sub i j with hle | hdisj
    · left
      intro x y hxy
      rw [map_adj] at hxy
      obtain ⟨u, v, huv, rfl, rfl⟩ := hxy
      exact (map_adj_apply (f := e1.toEquiv.toEmbedding) (G := F1 j)).mpr (hle huv)
    · right
      rw [disjoint_iff] at hdisj ⊢
      ext x y
      simp only [inf_adj, bot_adj, iff_false, not_and, F]
      intro h1 h2
      rw [map_adj] at h1 h2
      obtain ⟨u₁, v₁, huv₁, rfl, rfl⟩ := h1
      obtain ⟨u₂, v₂, huv₂, hu, hv⟩ := h2
      have hu_eq : u₂ = u₁ := e1.toEquiv.injective hu
      have hv_eq : v₂ = v₁ := e1.toEquiv.injective hv
      subst hu_eq hv_eq
      have hbot : (((F1' i).map emb1.toEmbedding) ⊓ F1 j).Adj u₂ v₂ := ⟨huv₁, huv₂⟩
      rw [hdisj, bot_adj] at hbot
      exact hbot

end NestedTheorem

end Papers.arxiv_2106_09468

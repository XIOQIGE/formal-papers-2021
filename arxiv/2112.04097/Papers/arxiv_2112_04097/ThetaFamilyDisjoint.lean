module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Bravo, Florencia Cubría, Marcelo
   Fiori, Vilmar Trevisan, "Characterization of digraphs with three complementarity
   eigenvalues", arXiv:2112.04097 (v2), https://arxiv.org/abs/2112.04097, DOI:
   https://doi.org/10.1007/s10801-023-01218-6. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_04097.ThetaModifiedFamilies

import Mathlib.Data.Set.Card
import Papers.arxiv_2112_04097.SubdigraphDichotomy

/-!
# Type 5 Digraphs, `θ`-Family Properties, and Pairwise Non-Isomorphism

Structural properties, degree profiles, arc counts, subdigraph predicates, induced strongly
connected subdigraph classification, and complementarity spectrum of `type5Digraph`, together with
`IsInThetaFamily` transfer theorems and all six pairwise non-isomorphism theorems among
`IsThetaDigraph`, `IsType3Digraph`, `IsType4Digraph`, and `IsType5Digraph` from Section 3.3
(`\label{sec:digrafos_con_teta}`) of Diego Bravo, Florencia Cubría, Marcelo Fiori, and Vilmar
Trevisan, *Characterization of digraphs with three complementarity eigenvalues*
(`arXiv:2112.04097v2`).

## Main declarations

- `type5Digraph_isLoopless`, `type5Digraph_isStronglyConnected`, `type5Digraph_outDegree`,
  `type5Digraph_inDegree`, `type5Digraph_arcCount`, `type5Digraph_not_isCycleDigraph`,
  `type5Digraph_not_hasInftySubdigraph`, `type5Digraph_hasThetaSubdigraph`,
  `type5Digraph_cycle1_iso`, `type5Digraph_cycle2_iso`, `type5Digraph_cycle3_iso`,
  `type5Digraph_proper_sc_induce_sets`, `type5Digraph_proper_sc_induce`,
  `type5Digraph_complSpectrum`, `type5Digraph_ncard_complSpectrum`
- `IsInThetaFamily_not_hasInftySubdigraph`, `IsInThetaFamily_hasThetaSubdigraph`,
  `IsInThetaFamily_ncard_complSpectrum`
- `not_isThetaDigraph_and_isType3Digraph`, `not_isThetaDigraph_and_isType4Digraph`,
  `not_isThetaDigraph_and_isType5Digraph`, `not_isType3Digraph_and_isType4Digraph`,
  `not_isType3Digraph_and_isType5Digraph`, `not_isType4Digraph_and_isType5Digraph`

## Source correspondence

- `arxiv_Characterization_of_digraphs_with_three_complementarity_eigenvalues.tex`
  (`arXiv:2112.04097v2`, Section 3.3 and Section 4).
-/

public section

namespace Papers.arxiv_2112_04097

open Digraph Finset Function Relation

section Helpers

private lemma val_ne_of_notMem {m : ℕ} {S : Set (Fin m)} {k : ℕ} (hk : k < m)
    (hnot : (⟨k, hk⟩ : Fin m) ∉ S) (x : S) : x.1.val ≠ k :=
  fun h ↦ hnot ((Fin.ext h : x.1 = ⟨k, hk⟩) ▸ x.2)

private lemma mk_mem_of_val_eq {m : ℕ} {S : Set (Fin m)} {x : Fin m} (hx : x ∈ S)
    {k : ℕ} (hk : k < m) (h : x.val = k) : (⟨k, hk⟩ : Fin m) ∈ S :=
  (Fin.ext h.symm : (⟨k, hk⟩ : Fin m) = x) ▸ hx

private lemma directedCycle_adj_val {n : ℕ} (hn : 2 ≤ n) {u v : Fin n} :
    (directedCycle n).Adj u v ↔
      (u.val + 1 < n ∧ v.val = u.val + 1) ∨ (u.val = n - 1 ∧ v.val = 0) := by
  rw [directedCycle_adj]; have := u.isLt; have := v.isLt
  by_cases h : u.val + 1 < n
  · rw [Nat.mod_eq_of_lt h]; omega
  · rw [show u.val = n - 1 by omega, show n - 1 + 1 = n by omega, Nat.mod_self]; omega

private lemma degree_eq_card_pair {n : ℕ} {P : Fin n → Prop} [DecidablePred P]
    {a b : ℕ} (ha : a < n) (hb : b < n) (hab : a ≠ b)
    (hiff : ∀ v : Fin n, P v ↔ v.val = a ∨ v.val = b) :
    (Finset.univ.filter P).card = 2 := by
  have hset : Finset.univ.filter P = {⟨a, ha⟩, ⟨b, hb⟩} := by ext v; simp [Fin.ext_iff, hiff v]
  rw [hset, Finset.card_pair (Fin.ne_of_val_ne hab)]

private lemma degree_eq_card_singleton {n : ℕ} {P : Fin n → Prop} [DecidablePred P]
    {a : ℕ} (ha : a < n) (hiff : ∀ v : Fin n, P v ↔ v.val = a) :
    (Finset.univ.filter P).card = 1 := by
  have hset : Finset.univ.filter P = {⟨a, ha⟩} := by ext v; simp [Fin.ext_iff, hiff v]
  rw [hset, Finset.card_singleton]

private lemma degree_eq_card_triple {n : ℕ} {P : Fin n → Prop} [DecidablePred P]
    {a b c : ℕ} (ha : a < n) (hb : b < n) (hc : c < n) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hiff : ∀ v : Fin n, P v ↔ v.val = a ∨ v.val = b ∨ v.val = c) :
    (Finset.univ.filter P).card = 3 := by
  have hset : Finset.univ.filter P = {⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩} := by
    ext v; simp [Fin.ext_iff, hiff v]
  have hnotMem : (⟨a, ha⟩ : Fin n) ∉ ({⟨b, hb⟩, ⟨c, hc⟩} : Finset (Fin n)) := by
    simp [Fin.ext_iff, hab, hac]
  rw [hset, Finset.card_insert_of_notMem hnotMem, Finset.card_pair (Fin.ne_of_val_ne hbc)]

private def induceCongrIso {V : Type*} {D E : Digraph V} {S : Set V} (h : D.induce S = E.induce S) :
    (D.induce S).Iso (E.induce S) where
  toEquiv := Equiv.refl S
  map_rel_iff' := by rw [h]; exact fun {_ _} ↦ Iff.rfl

private def induceImageIso {V W : Type*} {D : Digraph V} {E : Digraph W} (φ : D.Iso E) (S : Set V) :
    (D.induce S).Iso (E.induce (φ '' S)) where
  toEquiv :=
    { toFun := fun u ↦ ⟨φ u.1, ⟨u.1, u.2, rfl⟩⟩
      invFun := fun v ↦ ⟨φ.symm v.1, by
        obtain ⟨x, hx, hxeq⟩ := v.2
        simpa [← hxeq] using hx⟩
      left_inv := fun u ↦ Subtype.ext (φ.symm_apply_apply u.1)
      right_inv := fun v ↦ Subtype.ext (φ.apply_symm_apply v.1) }
  map_rel_iff' {u v} := by
    rw [induce_adj, induce_adj]
    exact φ.map_rel_iff

private lemma iso_isStronglyConnected_of {V W : Type*} {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) (hD : D.IsStronglyConnected) : E.IsStronglyConnected := fun x y ↦ by
  have hmap : ∀ a b : V, ReflTransGen D.Adj a b → ReflTransGen E.Adj (φ a) (φ b) := by
    intro a b hab; induction hab with
    | refl => exact .refl
    | @tail p q _ hpq ih => exact ih.tail (φ.map_rel_iff.mpr hpq)
  simpa only [RelIso.apply_symm_apply] using hmap (φ.symm x) (φ.symm y) (hD _ _)

private lemma iso_isStronglyConnected_iff {V W : Type*} {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) : D.IsStronglyConnected ↔ E.IsStronglyConnected :=
  ⟨iso_isStronglyConnected_of φ, iso_isStronglyConnected_of φ.symm⟩

private def intervalCycle3Iso {n : ℕ} {D : Digraph (Fin n)} {m : ℕ} (hm2 : 2 ≤ m) (hmn : m < n)
    (hadj : ∀ u v : Fin n,
      (1 ≤ u.val ∧ u.val ≤ m) → (1 ≤ v.val ∧ v.val ≤ m) →
      (D.Adj u v ↔ (u.val < m ∧ v.val = u.val + 1) ∨ (u.val = m ∧ v.val = 1))) :
    (D.induce {u : Fin n | 1 ≤ u.val ∧ u.val ≤ m}).Iso (directedCycle m) := by
  let S : Set (Fin n) := {u | 1 ≤ u.val ∧ u.val ≤ m}
  let f : S → Fin m := fun u ↦ ⟨u.1.val - 1, by have : 1 ≤ u.1.val ∧ u.1.val ≤ m := u.2; omega⟩
  let g : Fin m → S := fun i ↦
    ⟨⟨i.val + 1, by have := i.isLt; omega⟩, ⟨by dsimp; omega, by dsimp; have := i.isLt; omega⟩⟩
  refine ⟨⟨f, g, fun u ↦ Subtype.ext (Fin.ext (by
      dsimp [f, g]; have : 1 ≤ u.1.val ∧ u.1.val ≤ m := u.2; omega)),
    fun i ↦ Fin.ext (by dsimp [f, g])⟩, fun {u v} ↦ ?_⟩
  change (directedCycle m).Adj (f u) (f v) ↔ (D.induce S).Adj u v
  rw [directedCycle_adj_val hm2, induce_adj, hadj u.1 v.1 u.2 v.2]
  have hu : 1 ≤ u.1.val ∧ u.1.val ≤ m := u.2; have hv : 1 ≤ v.1.val ∧ v.1.val ≤ m := v.2
  dsimp [f]; omega

end Helpers

/-! ### 1. Type 5 Digraph (`type5Digraph n i j`) -/

section Type5Digraph

/-- `type5Digraph n i j` is loopless whenever `3 < i` and `i + 1 < j ≤ n`. -/
theorem type5Digraph_isLoopless {n i j : ℕ} (hi : 3 < i) (hij : i + 1 < j) (hjn : j ≤ n) :
    (type5Digraph n i j).IsLoopless := fun u hu ↦ by
  rw [type5Digraph_adj, directedCycle_adj_val (by omega)] at hu; omega

/-- `type5Digraph n i j` is strongly connected whenever `3 < i` and `i + 1 < j ≤ n`. -/
theorem type5Digraph_isStronglyConnected {n i j : ℕ} (hi : 3 < i) (hij : i + 1 < j)
    (hjn : j ≤ n) : (type5Digraph n i j).IsStronglyConnected :=
  ((isCycleDigraph_directedCycle (n := n) (by omega)).isStronglyConnected).mono fun u v h ↦
    (type5Digraph_adj n i j u v).mpr (.inl h)

/-- Out-degree profile of `type5Digraph n i j` (`3 < i`, `i + 1 < j ≤ n`): vertices `0`, `i - 2`,
and `j - 2` have out-degree `2`, and all other vertices have out-degree `1`. -/
theorem type5Digraph_outDegree {n i j : ℕ} (hi : 3 < i) (hij : i + 1 < j) (hjn : j ≤ n)
    (u : Fin n) :
    (type5Digraph n i j).outDegree u =
      if u.val = 0 ∨ u.val = i - 2 ∨ u.val = j - 2 then 2 else 1 := by
  classical
  rw [outDegree_eq_card_filter]; have := u.isLt
  split_ifs with hu
  · rcases hu with hu0 | hui | huj
    · exact degree_eq_card_pair (a := 1) (b := i - 1) (by omega) (by omega) (by omega) fun v ↦ by
        rw [type5Digraph_adj, directedCycle_adj_val (by omega)]; have := v.isLt; omega
    · exact degree_eq_card_pair (a := i - 1) (b := j - 1) (by omega) (by omega) (by omega)
        fun v ↦ by rw [type5Digraph_adj, directedCycle_adj_val (by omega)]; have := v.isLt; omega
    · exact degree_eq_card_pair (a := j - 1) (b := 1) (by omega) (by omega) (by omega) fun v ↦ by
        rw [type5Digraph_adj, directedCycle_adj_val (by omega)]; have := v.isLt; omega
  · exact degree_eq_card_singleton (a := (u.val + 1) % n) (Nat.mod_lt _ (by omega)) fun v ↦ by
      rw [type5Digraph_adj, directedCycle_adj]; omega

/-- In-degree profile of `type5Digraph n i j` (`3 < i`, `i + 1 < j ≤ n`): vertices `1`, `i - 1`,
and `j - 1` have in-degree `2`, and all other vertices have in-degree `1`. -/
theorem type5Digraph_inDegree {n i j : ℕ} (hi : 3 < i) (hij : i + 1 < j) (hjn : j ≤ n)
    (u : Fin n) :
    (type5Digraph n i j).inDegree u =
      if u.val = 1 ∨ u.val = i - 1 ∨ u.val = j - 1 then 2 else 1 := by
  classical
  rw [inDegree_eq_card_filter]; have := u.isLt
  split_ifs with hu
  · rcases hu with hu1 | hui | huj
    · exact degree_eq_card_pair (a := 0) (b := j - 2) (by omega) (by omega) (by omega) fun v ↦ by
        rw [type5Digraph_adj, directedCycle_adj_val (by omega)]; have := v.isLt; omega
    · exact degree_eq_card_pair (a := 0) (b := i - 2) (by omega) (by omega) (by omega) fun v ↦ by
        rw [type5Digraph_adj, directedCycle_adj_val (by omega)]; have := v.isLt; omega
    · exact degree_eq_card_pair (a := i - 2) (b := j - 2) (by omega) (by omega) (by omega)
        fun v ↦ by rw [type5Digraph_adj, directedCycle_adj_val (by omega)]; have := v.isLt; omega
  · by_cases hu0 : u.val = 0
    · exact degree_eq_card_singleton (a := n - 1) (by omega) fun v ↦ by
        rw [type5Digraph_adj, directedCycle_adj_val (by omega)]; have := v.isLt; omega
    · exact degree_eq_card_singleton (a := u.val - 1) (by omega) fun v ↦ by
        rw [type5Digraph_adj, directedCycle_adj_val (by omega)]; have := v.isLt; omega

/-- Total number of directed arcs in `type5Digraph n i j` (`3 < i`, `i + 1 < j ≤ n`) is `n + 3`. -/
theorem type5Digraph_arcCount {n i j : ℕ} (hi : 3 < i) (hij : i + 1 < j) (hjn : j ≤ n) :
    (type5Digraph n i j).arcCount = n + 3 := by
  classical
  rw [← sum_outDegree_eq_arcCount]
  have hsum : ∑ u : Fin n, (type5Digraph n i j).outDegree u =
      ∑ u : Fin n, (1 + if u.val = 0 ∨ u.val = i - 2 ∨ u.val = j - 2 then 1 else 0) :=
    Finset.sum_congr rfl fun u _ ↦ by
      rw [type5Digraph_outDegree hi hij hjn u]; split_ifs <;> omega
  rw [hsum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one, Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero,
    smul_eq_mul, mul_one,
    degree_eq_card_triple (a := 0) (b := i - 2) (c := j - 2)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (fun _ ↦ Iff.rfl)]

/-- `type5Digraph n i j` (`3 < i`, `i + 1 < j ≤ n`) is not a directed cycle digraph. -/
theorem type5Digraph_not_isCycleDigraph {n i j : ℕ} (hi : 3 < i) (hij : i + 1 < j) (hjn : j ≤ n) :
    ¬ (type5Digraph n i j).IsCycleDigraph := fun hcyc ↦ by
  have h1 := IsCycleDigraph_outDegree_eq_one hcyc ⟨0, by omega⟩
  rw [type5Digraph_outDegree hi hij hjn ⟨0, by omega⟩] at h1; simp at h1

/-- `type5Digraph n i j` (`3 < i`, `i + 1 < j ≤ n`) does not contain an `∞`-subdigraph. -/
theorem type5Digraph_not_hasInftySubdigraph {n i j : ℕ} (hi : 3 < i) (hij : i + 1 < j)
    (hjn : j ≤ n) : ¬ HasInftySubdigraph (type5Digraph n i j) := fun hinf ↦ by
  obtain ⟨u, hout, hin⟩ := hasInftySubdigraph_exists_outDegree_inDegree_ge_two hinf
  rw [type5Digraph_outDegree hi hij hjn u] at hout
  rw [type5Digraph_inDegree hi hij hjn u] at hin
  split_ifs at hout hin <;> omega

/-- `type5Digraph n i j` (`3 < i`, `i + 1 < j ≤ n`) contains a `θ`-subdigraph. -/
theorem type5Digraph_hasThetaSubdigraph {n i j : ℕ} (hi : 3 < i) (hij : i + 1 < j) (hjn : j ≤ n) :
    HasThetaSubdigraph (type5Digraph n i j) := by
  have _ : Nontrivial (Fin n) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩⟩
  exact (prop_exists_infty_or_theta (type5Digraph_isLoopless hi hij hjn)
    (type5Digraph_isStronglyConnected hi hij hjn)
    (type5Digraph_not_isCycleDigraph hi hij hjn)).1.resolve_left
    (type5Digraph_not_hasInftySubdigraph hi hij hjn)

private lemma type5_induce_eq_type3_of_not_chord {n i j : ℕ} (hi : 3 < i) (hij : i + 1 < j)
    (hjn : j ≤ n) {S : Set (Fin n)}
    (hnot : ¬ ((⟨j - 2, by omega⟩ : Fin n) ∈ S ∧ (⟨1, by omega⟩ : Fin n) ∈ S)) :
    (type5Digraph n i j).induce S = (type3Digraph n i j).induce S := by
  ext u v; simp only [induce_adj, type5Digraph_adj, type3Digraph_adj]
  have hno_chord : ¬ (u.1.val = j - 2 ∧ v.1.val = 1) := fun ⟨hu, hv⟩ ↦
    hnot ⟨mk_mem_of_val_eq u.2 (by omega) hu, mk_mem_of_val_eq v.2 (by omega) hv⟩
  constructor
  · rintro (h | ⟨_, _, _, h1 | h2 | h3⟩)
    · exact .inl h
    · exact .inr ⟨by omega, by omega, hjn, .inl h1⟩
    · exact .inr ⟨by omega, by omega, hjn, .inr h2⟩
    · exact (hno_chord h3).elim
  · rintro (h | ⟨_, _, _, h1 | h2⟩)
    · exact .inl h
    · exact .inr ⟨hi, hij, hjn, .inl h1⟩
    · exact .inr ⟨hi, hij, hjn, .inr (.inl h2)⟩

/-- First proper induced cycle `{u | u.val = 0 ∨ i - 1 ≤ u.val}` of `type5Digraph n i j`,
isomorphic to `directedCycle (n - (i - 2))`. -/
theorem type5Digraph_cycle1_iso {n i j : ℕ} (hi : 3 < i) (hij : i + 1 < j) (hjn : j ≤ n) :
    Nonempty (((type5Digraph n i j).induce {u : Fin n | u.val = 0 ∨ i - 1 ≤ u.val}).Iso
      (directedCycle (n - (i - 2)))) := by
  obtain ⟨φ⟩ := type3Digraph_cycle1_iso (n := n) (i := i) (j := j) (by omega) (by omega) hjn
  refine ⟨(induceCongrIso (type5_induce_eq_type3_of_not_chord hi hij hjn ?_)).trans φ⟩
  rintro ⟨_, h1⟩; simp only [Set.mem_ofPred_eq] at h1; omega

/-- Second proper induced cycle `{u | u.val ≤ i - 2 ∨ j - 1 ≤ u.val}` of `type5Digraph n i j`,
isomorphic to `directedCycle (n - (j - i))`. -/
theorem type5Digraph_cycle2_iso {n i j : ℕ} (hi : 3 < i) (hij : i + 1 < j) (hjn : j ≤ n) :
    Nonempty (((type5Digraph n i j).induce {u : Fin n | u.val ≤ i - 2 ∨ j - 1 ≤ u.val}).Iso
      (directedCycle (n - (j - i)))) := by
  obtain ⟨φ⟩ := type3Digraph_cycle2_iso (n := n) (i := i) (j := j) (by omega) (by omega) hjn
  refine ⟨(induceCongrIso (type5_induce_eq_type3_of_not_chord hi hij hjn ?_)).trans φ⟩
  rintro ⟨hj, _⟩; simp only [Set.mem_ofPred_eq] at hj; omega

/-- Third proper induced cycle `{u | 1 ≤ u.val ∧ u.val ≤ j - 2}` of `type5Digraph n i j`,
isomorphic to `directedCycle (j - 2)`. -/
theorem type5Digraph_cycle3_iso {n i j : ℕ} (hi : 3 < i) (hij : i + 1 < j) (hjn : j ≤ n) :
    Nonempty (((type5Digraph n i j).induce {u : Fin n | 1 ≤ u.val ∧ u.val ≤ j - 2}).Iso
      (directedCycle (j - 2))) := by
  refine ⟨intervalCycle3Iso (by omega) (by omega) fun u v hu hv ↦ ?_⟩
  rw [type5Digraph_adj, directedCycle_adj_val (by omega)]
  have := u.isLt; have := v.isLt; omega

/-- Exact vertex-set classification of nonempty proper strongly connected induced subdigraphs of
`type5Digraph n i j` (`3 < i`, `i + 1 < j ≤ n`). -/
theorem type5Digraph_proper_sc_induce_sets {n i j : ℕ} (hi : 3 < i) (hij : i + 1 < j)
    (hjn : j ≤ n) {S : Set (Fin n)} (hSne : S.Nonempty) (hSU : S ≠ Set.univ)
    (hSsc : ((type5Digraph n i j).induce S).IsStronglyConnected) :
    Subsingleton S ∨
      S = {u | u.val = 0 ∨ i - 1 ≤ u.val} ∨
      S = {u | u.val ≤ i - 2 ∨ j - 1 ≤ u.val} ∨
      S = {u | 1 ≤ u.val ∧ u.val ≤ j - 2} := by
  by_cases hchord : (⟨j - 2, by omega⟩ : Fin n) ∈ S ∧ (⟨1, by omega⟩ : Fin n) ∈ S
  · obtain ⟨hjS, h1S⟩ := hchord
    have hAB : ∀ (k : ℕ) (_ : 1 ≤ k) (_ : k ≤ j - 2), (⟨k, by omega⟩ : Fin n) ∈ S := by
      intro k hk1 hkj; by_contra hkS
      rcases le_or_gt k (i - 2) with hki | hki
      · have htrap : ∀ z : S,
            ReflTransGen ((type5Digraph n i j).induce S).Adj ⟨⟨1, by omega⟩, h1S⟩ z →
            1 ≤ z.1.val ∧ z.1.val < k := fun z hz ↦ by
          induction hz with
          | refl =>
            exact ⟨le_rfl, lt_of_le_of_ne hk1 fun h ↦ hkS (mk_mem_of_val_eq h1S (by omega) h)⟩
          | @tail p q _ hpq ih =>
            have hpq' := induce_adj.mp hpq; have hqk := val_ne_of_notMem (by omega) hkS q
            rw [type5Digraph_adj, directedCycle_adj_val (by omega)] at hpq'; omega
        have h := htrap ⟨⟨j - 2, by omega⟩, hjS⟩ (hSsc ⟨_, h1S⟩ ⟨_, hjS⟩); dsimp at h; omega
      · have htrap : ∀ z : S,
            ReflTransGen ((type5Digraph n i j).induce S).Adj ⟨⟨1, by omega⟩, h1S⟩ z →
            z.1.val < k ∨ j - 1 ≤ z.1.val := fun z hz ↦ by
          induction hz with
          | refl => left; dsimp; omega
          | @tail p q _ hpq ih =>
            have hpq' := induce_adj.mp hpq; have hqk := val_ne_of_notMem (by omega) hkS q
            rw [type5Digraph_adj, directedCycle_adj_val (by omega)] at hpq'
            rcases ih with hlt | hge <;> omega
        have h := htrap ⟨⟨j - 2, by omega⟩, hjS⟩ (hSsc ⟨_, h1S⟩ ⟨_, hjS⟩); dsimp at h; omega
    have hnoC : ∀ u ∈ S, 1 ≤ u.val ∧ u.val ≤ j - 2 := fun w hwS ↦ by
      by_contra hnotC
      have h0S : (⟨0, by omega⟩ : Fin n) ∈ S := by
        by_cases hw0 : w.val = 0
        · exact mk_mem_of_val_eq hwS (by omega) hw0
        · by_contra h0not
          have htrap : ∀ z : S,
              ReflTransGen ((type5Digraph n i j).induce S).Adj ⟨w, hwS⟩ z →
              j - 1 ≤ z.1.val := fun z hz ↦ by
            induction hz with
            | refl => dsimp; omega
            | @tail p q _ hpq ih =>
              have hpq' := induce_adj.mp hpq; have hq0 := val_ne_of_notMem (by omega) h0not q
              rw [type5Digraph_adj, directedCycle_adj_val (by omega)] at hpq'; omega
          have h := htrap ⟨⟨1, by omega⟩, h1S⟩ (hSsc ⟨w, hwS⟩ ⟨_, h1S⟩); dsimp at h; omega
      have hCall : ∀ (k : ℕ) (_ : j - 1 ≤ k) (hk2 : k < n), (⟨k, hk2⟩ : Fin n) ∈ S := by
        intro k hk1 hk2; by_contra hkS
        have htrap : ∀ z : S,
            ReflTransGen ((type5Digraph n i j).induce S).Adj ⟨⟨1, by omega⟩, h1S⟩ z →
            1 ≤ z.1.val ∧ z.1.val < k := fun z hz ↦ by
          induction hz with
          | refl => dsimp; omega
          | @tail p q _ hpq ih =>
            have hpq' := induce_adj.mp hpq; have hqk := val_ne_of_notMem hk2 hkS q
            rw [type5Digraph_adj, directedCycle_adj_val (by omega)] at hpq'; omega
        have h := htrap ⟨⟨0, by omega⟩, h0S⟩ (hSsc ⟨_, h1S⟩ ⟨_, h0S⟩); dsimp at h; omega
      refine hSU ?_
      ext u; simp only [Set.mem_univ, iff_true]
      by_cases hu0 : u.val = 0
      · exact mk_mem_of_val_eq h0S u.isLt hu0.symm
      · by_cases huj : u.val ≤ j - 2
        · exact mk_mem_of_val_eq (hAB u.val (by omega) huj) u.isLt rfl
        · exact mk_mem_of_val_eq (hCall u.val (by omega) u.isLt) u.isLt rfl
    right; right; right
    ext u; exact ⟨hnoC u, fun ⟨h1, h2⟩ ↦ mk_mem_of_val_eq (hAB u.val h1 h2) u.isLt rfl⟩
  · have heq := type5_induce_eq_type3_of_not_chord hi hij hjn hchord
    have hSsc3 : ((type3Digraph n i j).induce S).IsStronglyConnected := heq ▸ hSsc
    rcases type3Digraph_proper_sc_induce_sets (by omega) (by omega) hjn hSne hSU hSsc3 with
      hsub | h1 | h2
    · exact .inl hsub
    · exact .inr (.inl h1)
    · exact .inr (.inr (.inl h2))

/-- Every nonempty proper strongly connected induced subdigraph of `type5Digraph n i j`
(`3 < i`, `i + 1 < j ≤ n`) is a singleton or a directed cycle digraph. -/
theorem type5Digraph_proper_sc_induce {n i j : ℕ} (hi : 3 < i) (hij : i + 1 < j) (hjn : j ≤ n)
    {S : Set (Fin n)} (hSne : S.Nonempty) (hSU : S ≠ Set.univ)
    (hSsc : ((type5Digraph n i j).induce S).IsStronglyConnected) :
    Subsingleton S ∨ ((type5Digraph n i j).induce S).IsCycleDigraph := by
  rcases type5Digraph_proper_sc_induce_sets hi hij hjn hSne hSU hSsc with hsub | rfl | rfl | rfl
  · exact .inl hsub
  · exact .inr ⟨n - (i - 2), by omega, type5Digraph_cycle1_iso hi hij hjn⟩
  · exact .inr ⟨n - (j - i), by omega, type5Digraph_cycle2_iso hi hij hjn⟩
  · exact .inr ⟨j - 2, by omega, type5Digraph_cycle3_iso hi hij hjn⟩

/-- The complementarity spectrum of `type5Digraph n i j` (`3 < i`, `i + 1 < j ≤ n`) has cardinality
`3`. -/
theorem type5Digraph_ncard_complSpectrum {n i j : ℕ} (hi : 3 < i) (hij : i + 1 < j)
    (hjn : j ≤ n) : (type5Digraph n i j).complSpectrum.ncard = 3 := by
  have _ : Nontrivial (Fin n) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩⟩
  exact (thm_three_complEigenvalues_iff (type5Digraph_isLoopless hi hij hjn)
    (type5Digraph_isStronglyConnected hi hij hjn)
    (type5Digraph_not_isCycleDigraph hi hij hjn)).mpr
      fun _ hSne hSU hSsc ↦ type5Digraph_proper_sc_induce hi hij hjn hSne hSU hSsc

/-- The complementarity spectrum of `type5Digraph n i j` (`3 < i`, `i + 1 < j ≤ n`) is
`{0, 1, (type5Digraph n i j).spectralRadius}`. -/
theorem type5Digraph_complSpectrum {n i j : ℕ} (hi : 3 < i) (hij : i + 1 < j) (hjn : j ≤ n) :
    (type5Digraph n i j).complSpectrum = {0, 1, (type5Digraph n i j).spectralRadius} :=
  (thm_three_complEigenvalues_necessary (type5Digraph_isLoopless hi hij hjn)
    (type5Digraph_isStronglyConnected hi hij hjn)
    (type5Digraph_ncard_complSpectrum hi hij hjn)).2.2.2.1

end Type5Digraph

/-! ### 2. `IsInThetaFamily` Transfer Theorems -/

section ThetaFamilyTransfers

/-- No digraph in the `θ`-Family (`IsInThetaFamily`) contains an `∞`-subdigraph. -/
theorem IsInThetaFamily_not_hasInftySubdigraph {V : Type*} {D : Digraph V}
    (hD : IsInThetaFamily D) : ¬ HasInftySubdigraph D := by
  rcases isInThetaFamily_iff.mp hD with hth | h3 | h4 | h5
  · obtain ⟨a, b, c, _, hb, ⟨φ⟩⟩ := isThetaDigraph_iff.mp hth
    exact (Iso_hasInftySubdigraph_iff φ).not.mpr (thetaDigraph_not_hasInftySubdigraph hb)
  · obtain ⟨n, i, j, hi, hij, hjn, ⟨φ⟩⟩ := isType3Digraph_iff.mp h3
    exact (Iso_hasInftySubdigraph_iff φ).not.mpr (type3Digraph_not_hasInftySubdigraph hi hij hjn)
  · obtain ⟨n, k, x, y, hv, ⟨φ⟩⟩ := isType4Digraph_iff.mp h4
    exact (Iso_hasInftySubdigraph_iff φ).not.mpr (type4Digraph_not_hasInftySubdigraph hv)
  · obtain ⟨n, i, j, hi, hij, hjn, ⟨φ⟩⟩ := isType5Digraph_iff.mp h5
    exact (Iso_hasInftySubdigraph_iff φ).not.mpr (type5Digraph_not_hasInftySubdigraph hi hij hjn)

/-- Every digraph in the `θ`-Family (`IsInThetaFamily`) contains a `θ`-subdigraph. -/
theorem IsInThetaFamily_hasThetaSubdigraph {V : Type*} {D : Digraph V}
    (hD : IsInThetaFamily D) : HasThetaSubdigraph D := by
  rcases isInThetaFamily_iff.mp hD with hth | h3 | h4 | h5
  · exact hth.hasThetaSubdigraph
  · obtain ⟨n, i, j, hi, hij, hjn, ⟨φ⟩⟩ := isType3Digraph_iff.mp h3
    exact (Iso_hasThetaSubdigraph_iff φ).mpr (type3Digraph_hasThetaSubdigraph hi hij hjn)
  · obtain ⟨n, k, x, y, hv, ⟨φ⟩⟩ := isType4Digraph_iff.mp h4
    exact (Iso_hasThetaSubdigraph_iff φ).mpr (type4Digraph_hasThetaSubdigraph hv)
  · obtain ⟨n, i, j, hi, hij, hjn, ⟨φ⟩⟩ := isType5Digraph_iff.mp h5
    exact (Iso_hasThetaSubdigraph_iff φ).mpr (type5Digraph_hasThetaSubdigraph hi hij hjn)

/-- Every finite digraph in the `θ`-Family is loopless, strongly connected, and has exactly `3`
complementarity eigenvalues. -/
theorem IsInThetaFamily_ncard_complSpectrum {V : Type*} [Fintype V] {D : Digraph V}
    (hD : IsInThetaFamily D) :
    D.IsLoopless ∧ D.IsStronglyConnected ∧ D.complSpectrum.ncard = 3 := by
  rcases isInThetaFamily_iff.mp hD with hth | h3 | h4 | h5
  · obtain ⟨a, b, c, _, hb, ⟨φ⟩⟩ := isThetaDigraph_iff.mp hth
    exact ⟨φ.isLoopless_iff.mpr (thetaDigraph_isLoopless a b c),
      (iso_isStronglyConnected_iff φ).mpr (thetaDigraph_isStronglyConnected hb),
      φ.complSpectrum_eq.symm ▸ thetaDigraph_ncard_complSpectrum hb⟩
  · obtain ⟨n, i, j, hi, hij, hjn, ⟨φ⟩⟩ := isType3Digraph_iff.mp h3
    exact ⟨φ.isLoopless_iff.mpr (type3Digraph_isLoopless hi hij hjn),
      (iso_isStronglyConnected_iff φ).mpr (type3Digraph_isStronglyConnected hi hij hjn),
      φ.complSpectrum_eq.symm ▸ type3Digraph_ncard_complSpectrum hi hij hjn⟩
  · obtain ⟨n, k, x, y, hv, ⟨φ⟩⟩ := isType4Digraph_iff.mp h4
    exact ⟨φ.isLoopless_iff.mpr (type4Digraph_isLoopless hv),
      (iso_isStronglyConnected_iff φ).mpr (type4Digraph_isStronglyConnected hv),
      φ.complSpectrum_eq.symm ▸ type4Digraph_ncard_complSpectrum hv⟩
  · obtain ⟨n, i, j, hi, hij, hjn, ⟨φ⟩⟩ := isType5Digraph_iff.mp h5
    exact ⟨φ.isLoopless_iff.mpr (type5Digraph_isLoopless hi hij hjn),
      (iso_isStronglyConnected_iff φ).mpr (type5Digraph_isStronglyConnected hi hij hjn),
      φ.complSpectrum_eq.symm ▸ type5Digraph_ncard_complSpectrum hi hij hjn⟩

end ThetaFamilyTransfers

/-! ### 3. Pairwise Non-Isomorphism within the `θ`-Family -/

section PairwiseDisjoint

private lemma fin_iso_card_and_arcCount {m n : ℕ} {G : Digraph (Fin m)} {H : Digraph (Fin n)}
    (ψ : G.Iso H) : m = n ∧ H.arcCount = G.arcCount :=
  ⟨by simpa using Fintype.card_congr ψ.toEquiv, ψ.arcCount_eq⟩

private lemma type4_disjoint_proper_sc_induce {n k : ℕ} {x y : Fin k → Fin n}
    (hv : IsValidType4Chords x y) {T₁ T₂ : Set (Fin n)}
    (hT₁_ne : T₁.Nonempty) (hT₁_U : T₁ ≠ Set.univ) (hT₁_nt : Nontrivial T₁)
    (hT₁_sc : ((type4Digraph n x y).induce T₁).IsStronglyConnected)
    (hT₂_ne : T₂.Nonempty) (hT₂_U : T₂ ≠ Set.univ) (hT₂_nt : Nontrivial T₂)
    (hT₂_sc : ((type4Digraph n x y).induce T₂).IsStronglyConnected)
    (hne : T₁ ≠ T₂) : Disjoint T₁ T₂ := by
  obtain ⟨_, hyx, hsep⟩ := isValidType4Chords_iff.mp hv
  obtain ⟨r₁, hr₁⟩ := (type4Digraph_proper_sc_induce_sets hv hT₁_ne hT₁_U hT₁_sc).resolve_left
    (not_subsingleton T₁)
  obtain ⟨r₂, hr₂⟩ := (type4Digraph_proper_sc_induce_sets hv hT₂_ne hT₂_U hT₂_sc).resolve_left
    (not_subsingleton T₂)
  have hr_ne : r₁ ≠ r₂ := fun h ↦ hne (hr₁.trans (h ▸ hr₂.symm))
  rw [hr₁, hr₂, Set.disjoint_left]
  intro u hu₁ hu₂; simp only [Set.mem_ofPred_eq] at hu₁ hu₂
  rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
  · have : (x r₁).val < (y r₂).val := hsep hlt; omega
  · exact hr_ne rfl
  · have : (x r₂).val < (y r₁).val := hsep hgt; omega

private lemma not_iso_type4_of_intersecting_sc_cycles {m n k : ℕ} {H : Digraph (Fin m)}
    {x y : Fin k → Fin n} (hv : IsValidType4Chords x y) (ψ : H.Iso (type4Digraph n x y))
    {S₁ S₂ : Set (Fin m)} (u₀ u₁ v₁ v₂ : Fin m)
    (hu₀₁ : u₀ ∈ S₁) (hu₀₂ : u₀ ∈ S₂) (hu₁₁ : u₁ ∈ S₁) (hne₀₁ : u₀ ≠ u₁)
    (hv₁₁ : v₁ ∉ S₁) (hv₁₂ : v₁ ∈ S₂) (hv₂₂ : v₂ ∉ S₂) (hne_v : u₀ ≠ v₁)
    (hsc₁ : (H.induce S₁).IsStronglyConnected) (hsc₂ : (H.induce S₂).IsStronglyConnected) :
    False := by
  let T₁ : Set (Fin n) := ψ '' S₁
  let T₂ : Set (Fin n) := ψ '' S₂
  have hT₁_ne : T₁.Nonempty := ⟨ψ u₀, ⟨u₀, hu₀₁, rfl⟩⟩
  have hT₂_ne : T₂.Nonempty := ⟨ψ u₀, ⟨u₀, hu₀₂, rfl⟩⟩
  have hT₁_U : T₁ ≠ Set.univ := fun hU ↦ by
    obtain ⟨w, hw, hw_eq⟩ := (hU.symm ▸ Set.mem_univ (ψ v₁) : ψ v₁ ∈ T₁)
    exact hv₁₁ (ψ.injective hw_eq ▸ hw)
  have hT₂_U : T₂ ≠ Set.univ := fun hU ↦ by
    obtain ⟨w, hw, hw_eq⟩ := (hU.symm ▸ Set.mem_univ (ψ v₂) : ψ v₂ ∈ T₂)
    exact hv₂₂ (ψ.injective hw_eq ▸ hw)
  have hT₁_nt : Nontrivial T₁ := ⟨⟨⟨ψ u₀, ⟨u₀, hu₀₁, rfl⟩⟩, ⟨ψ u₁, ⟨u₁, hu₁₁, rfl⟩⟩,
    fun h ↦ hne₀₁ (ψ.injective (congrArg Subtype.val h))⟩⟩
  have hT₂_nt : Nontrivial T₂ := ⟨⟨⟨ψ u₀, ⟨u₀, hu₀₂, rfl⟩⟩, ⟨ψ v₁, ⟨v₁, hv₁₂, rfl⟩⟩,
    fun h ↦ hne_v (ψ.injective (congrArg Subtype.val h))⟩⟩
  have hT₁_sc := (iso_isStronglyConnected_iff (induceImageIso ψ S₁)).mp hsc₁
  have hT₂_sc := (iso_isStronglyConnected_iff (induceImageIso ψ S₂)).mp hsc₂
  have hne : T₁ ≠ T₂ := fun hEq ↦ by
    obtain ⟨w, hw, hw_eq⟩ := (hEq.symm ▸ (⟨v₁, hv₁₂, rfl⟩ : ψ v₁ ∈ T₂) : ψ v₁ ∈ T₁)
    exact hv₁₁ (ψ.injective hw_eq ▸ hw)
  have hdisj := type4_disjoint_proper_sc_induce hv hT₁_ne hT₁_U hT₁_nt hT₁_sc
    hT₂_ne hT₂_U hT₂_nt hT₂_sc hne
  exact Set.disjoint_left.mp hdisj ⟨u₀, hu₀₁, rfl⟩ ⟨u₀, hu₀₂, rfl⟩

/-- No digraph is simultaneously a `θ`-digraph and a Type 3 digraph. -/
theorem not_isThetaDigraph_and_isType3Digraph {V : Type*} {D : Digraph V} :
    ¬ (IsThetaDigraph D ∧ IsType3Digraph D) := by
  rintro ⟨hth, h3⟩
  obtain ⟨a, b, c, _, hb, ⟨φ₁⟩⟩ := isThetaDigraph_iff.mp hth
  obtain ⟨n, i, j, hi, hij, hjn, ⟨φ₂⟩⟩ := isType3Digraph_iff.mp h3
  obtain ⟨hcard, harc⟩ := fin_iso_card_and_arcCount (φ₁.symm.trans φ₂)
  rw [thetaDigraph_arcCount hb, type3Digraph_arcCount hi hij hjn] at harc
  omega

/-- No digraph is simultaneously a `θ`-digraph and a Type 4 digraph. -/
theorem not_isThetaDigraph_and_isType4Digraph {V : Type*} {D : Digraph V} :
    ¬ (IsThetaDigraph D ∧ IsType4Digraph D) := by
  rintro ⟨hth, h4⟩
  obtain ⟨a, b, c, _, hb, ⟨φ₁⟩⟩ := isThetaDigraph_iff.mp hth
  obtain ⟨n, k, x, y, hv, ⟨φ₂⟩⟩ := isType4Digraph_iff.mp h4
  obtain ⟨hk, _, _⟩ := isValidType4Chords_iff.mp hv
  obtain ⟨hcard, harc⟩ := fin_iso_card_and_arcCount (φ₁.symm.trans φ₂)
  rw [thetaDigraph_arcCount hb, type4Digraph_arcCount hv] at harc
  omega

/-- No digraph is simultaneously a `θ`-digraph and a Type 5 digraph. -/
theorem not_isThetaDigraph_and_isType5Digraph {V : Type*} {D : Digraph V} :
    ¬ (IsThetaDigraph D ∧ IsType5Digraph D) := by
  rintro ⟨hth, h5⟩
  obtain ⟨a, b, c, _, hb, ⟨φ₁⟩⟩ := isThetaDigraph_iff.mp hth
  obtain ⟨n, i, j, hi, hij, hjn, ⟨φ₂⟩⟩ := isType5Digraph_iff.mp h5
  obtain ⟨hcard, harc⟩ := fin_iso_card_and_arcCount (φ₁.symm.trans φ₂)
  rw [thetaDigraph_arcCount hb, type5Digraph_arcCount hi hij hjn] at harc
  omega

/-- No digraph is simultaneously a Type 3 digraph and a Type 4 digraph. -/
theorem not_isType3Digraph_and_isType4Digraph {V : Type*} {D : Digraph V} :
    ¬ (IsType3Digraph D ∧ IsType4Digraph D) := by
  rintro ⟨h3, h4⟩
  obtain ⟨m, i, j, hi, hij, hjm, ⟨φ₁⟩⟩ := isType3Digraph_iff.mp h3
  obtain ⟨n, k, x, y, hv, ⟨φ₂⟩⟩ := isType4Digraph_iff.mp h4
  obtain ⟨ψ₁⟩ := type3Digraph_cycle1_iso hi hij hjm
  obtain ⟨ψ₂⟩ := type3Digraph_cycle2_iso hi hij hjm
  refine not_iso_type4_of_intersecting_sc_cycles hv (φ₁.symm.trans φ₂)
    (S₁ := {u : Fin m | u.val = 0 ∨ i - 1 ≤ u.val})
    (S₂ := {u : Fin m | u.val ≤ i - 2 ∨ j - 1 ≤ u.val})
    ⟨0, by omega⟩ ⟨m - 1, by omega⟩ ⟨1, by omega⟩ ⟨i - 1, by omega⟩
    (by simp) (by simp) (by simp only [Set.mem_ofPred_eq]; omega) (by simp [Fin.ext_iff]; omega)
    (by simp only [Set.mem_ofPred_eq]; omega) (by simp only [Set.mem_ofPred_eq]; omega)
    (by simp only [Set.mem_ofPred_eq]; omega) (by simp [Fin.ext_iff])
    (iso_isStronglyConnected_of ψ₁.symm
      (isCycleDigraph_directedCycle (by omega)).isStronglyConnected)
    (iso_isStronglyConnected_of ψ₂.symm
      (isCycleDigraph_directedCycle (by omega)).isStronglyConnected)

/-- No digraph is simultaneously a Type 3 digraph and a Type 5 digraph. -/
theorem not_isType3Digraph_and_isType5Digraph {V : Type*} {D : Digraph V} :
    ¬ (IsType3Digraph D ∧ IsType5Digraph D) := by
  rintro ⟨h3, h5⟩
  obtain ⟨m, i₁, j₁, hi₁, hij₁, hjm₁, ⟨φ₁⟩⟩ := isType3Digraph_iff.mp h3
  obtain ⟨n, i₂, j₂, hi₂, hij₂, hjn₂, ⟨φ₂⟩⟩ := isType5Digraph_iff.mp h5
  obtain ⟨hcard, harc⟩ := fin_iso_card_and_arcCount (φ₁.symm.trans φ₂)
  rw [type3Digraph_arcCount hi₁ hij₁ hjm₁, type5Digraph_arcCount hi₂ hij₂ hjn₂] at harc
  omega

/-- No digraph is simultaneously a Type 4 digraph and a Type 5 digraph. -/
theorem not_isType4Digraph_and_isType5Digraph {V : Type*} {D : Digraph V} :
    ¬ (IsType4Digraph D ∧ IsType5Digraph D) := by
  rintro ⟨h4, h5⟩
  obtain ⟨n, k, x, y, hv, ⟨φ₁⟩⟩ := isType4Digraph_iff.mp h4
  obtain ⟨m, i, j, hi, hij, hjm, ⟨φ₂⟩⟩ := isType5Digraph_iff.mp h5
  obtain ⟨ψ₁⟩ := type5Digraph_cycle1_iso hi hij hjm
  obtain ⟨ψ₂⟩ := type5Digraph_cycle2_iso hi hij hjm
  refine not_iso_type4_of_intersecting_sc_cycles hv (φ₂.symm.trans φ₁)
    (S₁ := {u : Fin m | u.val = 0 ∨ i - 1 ≤ u.val})
    (S₂ := {u : Fin m | u.val ≤ i - 2 ∨ j - 1 ≤ u.val})
    ⟨0, by omega⟩ ⟨m - 1, by omega⟩ ⟨1, by omega⟩ ⟨i - 1, by omega⟩
    (by simp) (by simp) (by simp only [Set.mem_ofPred_eq]; omega) (by simp [Fin.ext_iff]; omega)
    (by simp only [Set.mem_ofPred_eq]; omega) (by simp only [Set.mem_ofPred_eq]; omega)
    (by simp only [Set.mem_ofPred_eq]; omega) (by simp [Fin.ext_iff])
    (iso_isStronglyConnected_of ψ₁.symm
      (isCycleDigraph_directedCycle (by omega)).isStronglyConnected)
    (iso_isStronglyConnected_of ψ₂.symm
      (isCycleDigraph_directedCycle (by omega)).isStronglyConnected)

end PairwiseDisjoint

end Papers.arxiv_2112_04097

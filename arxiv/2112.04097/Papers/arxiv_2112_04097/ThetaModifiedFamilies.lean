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

public import Papers.arxiv_2112_04097.Preliminaries
public import Papers.arxiv_2112_04097.InftyDigraph
public import Papers.arxiv_2112_04097.ThetaDigraph
public import Papers.arxiv_2112_04097.ThetaSpectrum
public import Papers.arxiv_2112_04097.FamiliesDefs

import Mathlib.Data.Set.Card
import Papers.arxiv_2112_04097.SubdigraphDichotomy

/-!
# Modified Families with a `θ`-Subdigraph (`Type 3` and `Type 4`)

Structural properties, degree profiles, arc counts, subdigraph predicates, induced strongly
connected subdigraph classifications, and complementarity spectra of the `Type 3` and `Type 4`
modified `θ`-family digraphs (`type3Digraph` and `type4Digraph`, with `type5Digraph` and the
family-level non-isomorphism theorems completed in `ThetaFamilyDisjoint.lean`) from Section 3.3
(`\label{sec:digrafos_con_teta}`) of Diego Bravo, Florencia Cubría, Marcelo Fiori, and Vilmar
Trevisan, *Characterization of digraphs with three complementarity eigenvalues*
(`arXiv:2112.04097v2`).

## Main declarations

- `type3Digraph_isLoopless`, `type3Digraph_isStronglyConnected`, `type3Digraph_outDegree`,
  `type3Digraph_inDegree`, `type3Digraph_arcCount`, `type3Digraph_not_isCycleDigraph`,
  `type3Digraph_not_hasInftySubdigraph`, `type3Digraph_hasThetaSubdigraph`,
  `type3Digraph_cycle1_iso`, `type3Digraph_cycle2_iso`, `type3Digraph_proper_sc_induce_sets`,
  `type3Digraph_proper_sc_induce`, `type3Digraph_complSpectrum`, `type3Digraph_ncard_complSpectrum`
- `type4Digraph_isLoopless`, `type4Digraph_isStronglyConnected`, `type4Digraph_outDegree`,
  `type4Digraph_inDegree`, `type4Digraph_arcCount`, `type4Digraph_not_isCycleDigraph`,
  `type4Digraph_not_hasInftySubdigraph`, `type4Digraph_hasThetaSubdigraph`,
  `type4Digraph_cycle_iso`, `type4Digraph_proper_sc_induce_sets`, `type4Digraph_proper_sc_induce`,
  `type4Digraph_complSpectrum`, `type4Digraph_ncard_complSpectrum`

## Source correspondence

- `arxiv_Characterization_of_digraphs_with_three_complementarity_eigenvalues.tex`
  (`arXiv:2112.04097v2`, Section 3.3).
-/

public section

namespace Papers.arxiv_2112_04097

open Digraph Finset Function Relation

section SharedHelpers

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

private lemma directedCycle_le_isStronglyConnected {n : ℕ} (hn : 2 ≤ n) {D : Digraph (Fin n)}
    (hle : directedCycle n ≤ D) : D.IsStronglyConnected :=
  (isCycleDigraph_directedCycle hn).isStronglyConnected.mono hle

private lemma eq_of_reflTransGen_lt_step {V : Type*} {D : Digraph V} (f : V → ℕ)
    (hstep : ∀ u v, D.Adj u v → f u < f v) {x y : V}
    (hxy : ReflTransGen D.Adj x y) (hyx : ReflTransGen D.Adj y x) : x = y := by
  have hle : ∀ a b, ReflTransGen D.Adj a b → a = b ∨ f a < f b := fun a b hab ↦ by
    induction hab with
    | refl => exact .inl rfl
    | @tail p q _ hpq ih =>
      exact .inr (ih.elim (fun h ↦ h ▸ hstep p q hpq) fun h ↦ h.trans (hstep p q hpq))
  exact (hle x y hxy).elim id fun h1 ↦ (hle y x hyx).elim Eq.symm fun h2 ↦ by omega

private lemma degree_eq_card_pair {n : ℕ} {P : Fin n → Prop} [DecidablePred P]
    {a b : ℕ} (ha : a < n) (hb : b < n) (hab : a ≠ b)
    (hiff : ∀ v : Fin n, P v ↔ v.val = a ∨ v.val = b) :
    (Finset.univ.filter P).card = 2 := by
  have hset : Finset.univ.filter P = {⟨a, ha⟩, ⟨b, hb⟩} := by
    ext v; simp [Fin.ext_iff, hiff v]
  rw [hset, Finset.card_pair (Fin.ne_of_val_ne hab)]

private lemma degree_eq_card_singleton {n : ℕ} {P : Fin n → Prop} [DecidablePred P]
    {a : ℕ} (ha : a < n) (hiff : ∀ v : Fin n, P v ↔ v.val = a) :
    (Finset.univ.filter P).card = 1 := by
  have hset : Finset.univ.filter P = {⟨a, ha⟩} := by ext v; simp [Fin.ext_iff, hiff v]
  rw [hset, Finset.card_singleton]

private def skipBlockCycleIso {n : ℕ} {D : Digraph (Fin n)} (a b : ℕ)
    (hab : a ≤ b) (hbn : b < n - 1) (hm : 2 ≤ n - (b + 1 - a))
    (hadj : ∀ u v : Fin n,
      (u.val < a ∨ b < u.val) → (v.val < a ∨ b < v.val) →
      (D.Adj u v ↔
        (u.val + 1 < a ∧ v.val = u.val + 1) ∨
        (0 < a ∧ u.val + 1 = a ∧ v.val = b + 1) ∨
        (b < u.val ∧ u.val + 1 < n ∧ v.val = u.val + 1) ∨
        (u.val = n - 1 ∧ (a = 0 ∧ v.val = b + 1 ∨ 0 < a ∧ v.val = 0)))) :
    ((D.induce {u : Fin n | u.val < a ∨ b < u.val}).Iso
      (directedCycle (n - (b + 1 - a)))) := by
  let S : Set (Fin n) := {u | u.val < a ∨ b < u.val}
  let f : S → Fin (n - (b + 1 - a)) := fun u ↦
    if hu : u.1.val < a then ⟨u.1.val, by have := u.1.isLt; omega⟩
    else ⟨u.1.val - (b + 1 - a), by
      have h1 : u.1.val < a ∨ b < u.1.val := u.2; have := u.1.isLt; omega⟩
  let g : Fin (n - (b + 1 - a)) → S := fun i ↦
    if hi : i.val < a then ⟨⟨i.val, by omega⟩, .inl hi⟩
    else ⟨⟨i.val + (b + 1 - a), by have := i.isLt; omega⟩, .inr (by dsimp; omega)⟩
  have hf : ∀ u : S, (f u).val = if u.1.val < a then u.1.val else u.1.val - (b + 1 - a) :=
    fun u ↦ by dsimp [f]; split_ifs <;> rfl
  have hg : ∀ i : Fin (n - (b + 1 - a)),
      (g i).1.val = if i.val < a then i.val else i.val + (b + 1 - a) :=
    fun i ↦ by dsimp [g]; split_ifs <;> rfl
  refine ⟨⟨f, g, fun u ↦ Subtype.ext (Fin.ext (by
      have : u.1.val < a ∨ b < u.1.val := u.2; have := u.1.isLt
      rw [hg, hf]; split_ifs <;> omega)),
    fun i ↦ Fin.ext (by have := i.isLt; rw [hf, hg]; split_ifs <;> omega)⟩, fun {u v} ↦ ?_⟩
  change (directedCycle (n - (b + 1 - a))).Adj (f u) (f v) ↔ (D.induce S).Adj u v
  rw [directedCycle_adj_val hm, induce_adj, hadj u.1 v.1 u.2 v.2]
  have hu : u.1.val < a ∨ b < u.1.val := u.2; have hv : v.1.val < a ∨ b < v.1.val := v.2
  have := u.1.isLt; have := v.1.isLt; simp only [hf]; split_ifs <;> omega

private def intervalCycleIso {n : ℕ} {D : Digraph (Fin n)} (lo hi : ℕ)
    (hlo : lo < hi) (hhi : hi < n)
    (hadj : ∀ u v : Fin n,
      (lo ≤ u.val ∧ u.val ≤ hi) → (lo ≤ v.val ∧ v.val ≤ hi) →
      (D.Adj u v ↔ (u.val < hi ∧ v.val = u.val + 1) ∨ (u.val = hi ∧ v.val = lo))) :
    ((D.induce {u : Fin n | lo ≤ u.val ∧ u.val ≤ hi}).Iso
      (directedCycle (hi - lo + 1))) := by
  let S : Set (Fin n) := {u | lo ≤ u.val ∧ u.val ≤ hi}
  let f : S → Fin (hi - lo + 1) := fun u ↦
    ⟨u.1.val - lo, by have : lo ≤ u.1.val ∧ u.1.val ≤ hi := u.2; omega⟩
  let g : Fin (hi - lo + 1) → S := fun i ↦
    ⟨⟨i.val + lo, by have := i.isLt; omega⟩, ⟨by dsimp; omega, by dsimp; have := i.isLt; omega⟩⟩
  refine ⟨⟨f, g, fun u ↦ Subtype.ext (Fin.ext (by
      dsimp [f, g]; have : lo ≤ u.1.val ∧ u.1.val ≤ hi := u.2; omega)),
    fun i ↦ Fin.ext (by dsimp [f, g]; omega)⟩, fun {u v} ↦ ?_⟩
  change (directedCycle (hi - lo + 1)).Adj (f u) (f v) ↔ (D.induce S).Adj u v
  rw [directedCycle_adj_val (by omega), induce_adj, hadj u.1 v.1 u.2 v.2]
  have hu : lo ≤ u.1.val ∧ u.1.val ≤ hi := u.2; have hv : lo ≤ v.1.val ∧ v.1.val ≤ hi := v.2
  dsimp [f]; omega

end SharedHelpers

/-! ### 1. Type 3 Digraph (`type3Digraph n i j`) -/

section Type3Digraph

/-- `type3Digraph n i j` is loopless whenever `2 < i < j ≤ n`. -/
theorem type3Digraph_isLoopless {n i j : ℕ} (hi : 2 < i) (hij : i < j) (hjn : j ≤ n) :
    (type3Digraph n i j).IsLoopless := fun u hu ↦ by
  rw [type3Digraph_adj, directedCycle_adj_val (by omega)] at hu; omega

/-- `type3Digraph n i j` is strongly connected whenever `2 < i < j ≤ n`. -/
theorem type3Digraph_isStronglyConnected {n i j : ℕ} (hi : 2 < i) (hij : i < j) (hjn : j ≤ n) :
    (type3Digraph n i j).IsStronglyConnected :=
  directedCycle_le_isStronglyConnected (by omega) fun u v h ↦
    (type3Digraph_adj n i j u v).mpr (.inl h)

/-- Out-degree profile of `type3Digraph n i j` (`2 < i < j ≤ n`): vertices `0` and `i - 2` have
out-degree `2`, and all other vertices have out-degree `1`. -/
theorem type3Digraph_outDegree {n i j : ℕ} (hi : 2 < i) (hij : i < j) (hjn : j ≤ n)
    (u : Fin n) :
    (type3Digraph n i j).outDegree u = if u.val = 0 ∨ u.val = i - 2 then 2 else 1 := by
  classical
  rw [outDegree_eq_card_filter]; have := u.isLt
  split_ifs with hu
  · rcases hu with hu0 | hui
    · exact degree_eq_card_pair (a := 1) (b := i - 1) (by omega) (by omega) (by omega) fun v ↦ by
        rw [type3Digraph_adj, directedCycle_adj_val (by omega)]; have := v.isLt; omega
    · exact degree_eq_card_pair (a := i - 1) (b := j - 1) (by omega) (by omega) (by omega)
        fun v ↦ by rw [type3Digraph_adj, directedCycle_adj_val (by omega)]; have := v.isLt; omega
  · exact degree_eq_card_singleton (a := (u.val + 1) % n) (Nat.mod_lt _ (by omega)) fun v ↦ by
      rw [type3Digraph_adj, directedCycle_adj]; omega

/-- In-degree profile of `type3Digraph n i j` (`2 < i < j ≤ n`): vertices `i - 1` and `j - 1` have
in-degree `2`, and all other vertices have in-degree `1`. -/
theorem type3Digraph_inDegree {n i j : ℕ} (hi : 2 < i) (hij : i < j) (hjn : j ≤ n)
    (u : Fin n) :
    (type3Digraph n i j).inDegree u = if u.val = i - 1 ∨ u.val = j - 1 then 2 else 1 := by
  classical
  rw [inDegree_eq_card_filter]; have := u.isLt
  split_ifs with hu
  · rcases hu with hui | huj
    · exact degree_eq_card_pair (a := 0) (b := i - 2) (by omega) (by omega) (by omega) fun v ↦ by
        rw [type3Digraph_adj, directedCycle_adj_val (by omega)]; have := v.isLt; omega
    · exact degree_eq_card_pair (a := i - 2) (b := j - 2) (by omega) (by omega) (by omega)
        fun v ↦ by rw [type3Digraph_adj, directedCycle_adj_val (by omega)]; have := v.isLt; omega
  · by_cases hu0 : u.val = 0
    · exact degree_eq_card_singleton (a := n - 1) (by omega) fun v ↦ by
        rw [type3Digraph_adj, directedCycle_adj_val (by omega)]; have := v.isLt; omega
    · exact degree_eq_card_singleton (a := u.val - 1) (by omega) fun v ↦ by
        rw [type3Digraph_adj, directedCycle_adj_val (by omega)]; have := v.isLt; omega

/-- Total number of directed arcs in `type3Digraph n i j` (`2 < i < j ≤ n`) is `n + 2`. -/
theorem type3Digraph_arcCount {n i j : ℕ} (hi : 2 < i) (hij : i < j) (hjn : j ≤ n) :
    (type3Digraph n i j).arcCount = n + 2 := by
  classical
  rw [← sum_outDegree_eq_arcCount]
  have hsum : ∑ u : Fin n, (type3Digraph n i j).outDegree u =
      ∑ u : Fin n, (1 + if u.val = 0 ∨ u.val = i - 2 then 1 else 0) :=
    Finset.sum_congr rfl fun u _ ↦ by
      rw [type3Digraph_outDegree hi hij hjn u]; split_ifs <;> omega
  rw [hsum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one, Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero,
    smul_eq_mul, mul_one,
    degree_eq_card_pair (a := 0) (b := i - 2) (by omega) (by omega) (by omega) (fun _ ↦ Iff.rfl)]

/-- `type3Digraph n i j` (`2 < i < j ≤ n`) is not a directed cycle digraph. -/
theorem type3Digraph_not_isCycleDigraph {n i j : ℕ} (hi : 2 < i) (hij : i < j) (hjn : j ≤ n) :
    ¬ (type3Digraph n i j).IsCycleDigraph := fun hcyc ↦ by
  have h1 := IsCycleDigraph_outDegree_eq_one hcyc ⟨0, by omega⟩
  rw [type3Digraph_outDegree hi hij hjn ⟨0, by omega⟩] at h1; simp at h1

/-- `type3Digraph n i j` (`2 < i < j ≤ n`) does not contain an `∞`-subdigraph. -/
theorem type3Digraph_not_hasInftySubdigraph {n i j : ℕ} (hi : 2 < i) (hij : i < j)
    (hjn : j ≤ n) : ¬ HasInftySubdigraph (type3Digraph n i j) := fun hinf ↦ by
  obtain ⟨u, hout, hin⟩ := hasInftySubdigraph_exists_outDegree_inDegree_ge_two hinf
  rw [type3Digraph_outDegree hi hij hjn u] at hout
  rw [type3Digraph_inDegree hi hij hjn u] at hin
  split_ifs at hout hin <;> omega

/-- `type3Digraph n i j` (`2 < i < j ≤ n`) contains a `θ`-subdigraph. -/
theorem type3Digraph_hasThetaSubdigraph {n i j : ℕ} (hi : 2 < i) (hij : i < j) (hjn : j ≤ n) :
    HasThetaSubdigraph (type3Digraph n i j) := by
  have _ : Nontrivial (Fin n) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩⟩
  exact (prop_exists_infty_or_theta (type3Digraph_isLoopless hi hij hjn)
    (type3Digraph_isStronglyConnected hi hij hjn)
    (type3Digraph_not_isCycleDigraph hi hij hjn)).1.resolve_left
    (type3Digraph_not_hasInftySubdigraph hi hij hjn)

/-- First proper induced cycle `{u | u.val = 0 ∨ i - 1 ≤ u.val}` of `type3Digraph n i j`
(`2 < i < j ≤ n`), isomorphic to `directedCycle (n - (i - 2))`. -/
theorem type3Digraph_cycle1_iso {n i j : ℕ} (hi : 2 < i) (hij : i < j) (hjn : j ≤ n) :
    Nonempty (((type3Digraph n i j).induce {u : Fin n | u.val = 0 ∨ i - 1 ≤ u.val}).Iso
      (directedCycle (n - (i - 2)))) := by
  have hset : ({u : Fin n | u.val = 0 ∨ i - 1 ≤ u.val} : Set (Fin n)) =
      {u : Fin n | u.val < 1 ∨ i - 2 < u.val} := by ext u; simp only [Set.mem_ofPred_eq]; omega
  rw [hset, ← (show n - (i - 2 + 1 - 1) = n - (i - 2) by omega)]
  refine ⟨skipBlockCycleIso 1 (i - 2) (by omega) (by omega) (by omega) fun u v _ _ ↦ ?_⟩
  rw [type3Digraph_adj, directedCycle_adj_val (by omega)]
  have := u.isLt; have := v.isLt; omega

/-- Second proper induced cycle `{u | u.val ≤ i - 2 ∨ j - 1 ≤ u.val}` of `type3Digraph n i j`
(`2 < i < j ≤ n`), isomorphic to `directedCycle (n - (j - i))`. -/
theorem type3Digraph_cycle2_iso {n i j : ℕ} (hi : 2 < i) (hij : i < j) (hjn : j ≤ n) :
    Nonempty (((type3Digraph n i j).induce {u : Fin n | u.val ≤ i - 2 ∨ j - 1 ≤ u.val}).Iso
      (directedCycle (n - (j - i)))) := by
  have hset : ({u : Fin n | u.val ≤ i - 2 ∨ j - 1 ≤ u.val} : Set (Fin n)) =
      {u : Fin n | u.val < i - 1 ∨ j - 2 < u.val} := by ext u; simp only [Set.mem_ofPred_eq]; omega
  rw [hset, ← (show n - (j - 2 + 1 - (i - 1)) = n - (j - i) by omega)]
  refine ⟨skipBlockCycleIso (i - 1) (j - 2) (by omega) (by omega) (by omega) fun u v _ _ ↦ ?_⟩
  rw [type3Digraph_adj, directedCycle_adj_val (by omega)]
  have := u.isLt; have := v.isLt; omega

/-- Exact vertex-set classification of nonempty proper strongly connected induced subdigraphs of
`type3Digraph n i j` (`2 < i < j ≤ n`). -/
theorem type3Digraph_proper_sc_induce_sets {n i j : ℕ} (hi : 2 < i) (hij : i < j) (hjn : j ≤ n)
    {S : Set (Fin n)} (_hSne : S.Nonempty) (hSU : S ≠ Set.univ)
    (hSsc : ((type3Digraph n i j).induce S).IsStronglyConnected) :
    Subsingleton S ∨
      S = {u | u.val = 0 ∨ i - 1 ≤ u.val} ∨
      S = {u | u.val ≤ i - 2 ∨ j - 1 ≤ u.val} := by
  rcases subsingleton_or_nontrivial S with hsub | hnt
  · exact .inl hsub
  · right
    have h0n : (⟨0, by omega⟩ : Fin n) ∈ S ∧ (⟨n - 1, by omega⟩ : Fin n) ∈ S := by
      by_contra hnot
      obtain ⟨x, y, hxy⟩ := exists_pair_ne S
      refine hxy (eq_of_reflTransGen_lt_step (fun z : S ↦ z.1.val) ?_ (hSsc x y) (hSsc y x))
      intro p q hpq; have hpq' := induce_adj.mp hpq
      rw [type3Digraph_adj, directedCycle_adj_val (by omega)] at hpq'
      have hnotBoth : ¬ (p.1.val = n - 1 ∧ q.1.val = 0) := fun ⟨hp, hq⟩ ↦
        hnot ⟨mk_mem_of_val_eq q.2 (by omega) hq, mk_mem_of_val_eq p.2 (by omega) hp⟩
      omega
    obtain ⟨h0S, hnS⟩ := h0n
    have hCall : ∀ (k : ℕ) (_ : j - 1 ≤ k) (hk2 : k < n), (⟨k, hk2⟩ : Fin n) ∈ S := by
      intro k hk1 hk2; by_contra hkS
      have hkn : k < n - 1 := lt_of_le_of_ne (by omega) fun h ↦
        hkS (mk_mem_of_val_eq hnS hk2 h.symm)
      have htrap : ∀ z : S,
          ReflTransGen ((type3Digraph n i j).induce S).Adj ⟨⟨0, by omega⟩, h0S⟩ z →
          z.1.val < k := fun z hz ↦ by
        induction hz with
        | refl => dsimp; omega
        | @tail p q _ hpq ih =>
          have hpq' := induce_adj.mp hpq; have hqk := val_ne_of_notMem hk2 hkS q
          rw [type3Digraph_adj, directedCycle_adj_val (by omega)] at hpq'
          have := p.1.isLt; omega
      have h := htrap ⟨⟨n - 1, by omega⟩, hnS⟩ (hSsc ⟨_, h0S⟩ ⟨_, hnS⟩); dsimp at h; omega
    have hA_all : ∀ x ∈ S, 1 ≤ x.val → x.val ≤ i - 2 →
        ∀ (k : ℕ) (_ : 1 ≤ k) (_ : k ≤ i - 2), (⟨k, by omega⟩ : Fin n) ∈ S := by
      intro x hxS hx1 hxi k hk1 hki; by_contra hkS
      rcases le_or_gt k x.val with hkx | hkx
      · have htrap : ∀ z : S,
            ReflTransGen ((type3Digraph n i j).induce S).Adj ⟨⟨0, by omega⟩, h0S⟩ z →
            z.1.val < k ∨ i - 1 ≤ z.1.val := fun z hz ↦ by
          induction hz with
          | refl => left; dsimp; omega
          | @tail p q _ hpq ih =>
            have hpq' := induce_adj.mp hpq; have hqk := val_ne_of_notMem (by omega) hkS q
            rw [type3Digraph_adj, directedCycle_adj_val (by omega)] at hpq'
            rcases ih with hlt | hge <;> omega
        have h := htrap ⟨x, hxS⟩ (hSsc ⟨_, h0S⟩ ⟨x, hxS⟩); dsimp at h; omega
      · have htrap : ∀ z : S,
            ReflTransGen ((type3Digraph n i j).induce S).Adj ⟨x, hxS⟩ z →
            1 ≤ z.1.val ∧ z.1.val < k := fun z hz ↦ by
          induction hz with
          | refl => exact ⟨hx1, hkx⟩
          | @tail p q _ hpq ih =>
            have hpq' := induce_adj.mp hpq; have hqk := val_ne_of_notMem (by omega) hkS q
            rw [type3Digraph_adj, directedCycle_adj_val (by omega)] at hpq'; omega
        have h := htrap ⟨⟨0, by omega⟩, h0S⟩ (hSsc ⟨x, hxS⟩ ⟨_, h0S⟩); dsimp at h; omega
    have hB_all : ∀ y ∈ S, i - 1 ≤ y.val → y.val ≤ j - 2 →
        ∀ (k : ℕ) (_ : i - 1 ≤ k) (_ : k ≤ j - 2), (⟨k, by omega⟩ : Fin n) ∈ S := by
      intro y hyS hyi hyj k hki hkj; by_contra hkS
      rcases le_or_gt k y.val with hky | hky
      · have htrap : ∀ z : S,
            ReflTransGen ((type3Digraph n i j).induce S).Adj ⟨⟨0, by omega⟩, h0S⟩ z →
            z.1.val ≤ i - 2 ∨ (i - 1 ≤ z.1.val ∧ z.1.val < k) ∨ j - 1 ≤ z.1.val := fun z hz ↦ by
          induction hz with
          | refl => left; dsimp; omega
          | @tail p q _ hpq ih =>
            have hpq' := induce_adj.mp hpq; have hqk := val_ne_of_notMem (by omega) hkS q
            rw [type3Digraph_adj, directedCycle_adj_val (by omega)] at hpq'
            rcases ih with h1 | h2 | h3 <;> omega
        have h := htrap ⟨y, hyS⟩ (hSsc ⟨_, h0S⟩ ⟨y, hyS⟩); dsimp at h; omega
      · have htrap : ∀ z : S,
            ReflTransGen ((type3Digraph n i j).induce S).Adj ⟨y, hyS⟩ z →
            i - 1 ≤ z.1.val ∧ z.1.val < k := fun z hz ↦ by
          induction hz with
          | refl => exact ⟨hyi, hky⟩
          | @tail p q _ hpq ih =>
            have hpq' := induce_adj.mp hpq; have hqk := val_ne_of_notMem (by omega) hkS q
            rw [type3Digraph_adj, directedCycle_adj_val (by omega)] at hpq'; omega
        have h := htrap ⟨⟨0, by omega⟩, h0S⟩ (hSsc ⟨y, hyS⟩ ⟨_, h0S⟩); dsimp at h; omega
    by_cases hA : ∃ x ∈ S, 1 ≤ x.val ∧ x.val ≤ i - 2
    · right; obtain ⟨x, hxS, hx1, hxi⟩ := hA
      have hAfull := hA_all x hxS hx1 hxi
      have hnoB : ¬ ∃ y ∈ S, i - 1 ≤ y.val ∧ y.val ≤ j - 2 := fun ⟨y, hyS, hyi, hyj⟩ ↦ hSU (by
        have hBfull := hB_all y hyS hyi hyj; ext u; simp only [Set.mem_univ, iff_true]
        by_cases hu0 : u.val = 0
        · exact mk_mem_of_val_eq h0S u.isLt hu0.symm
        · by_cases hui : u.val ≤ i - 2
          · exact mk_mem_of_val_eq (hAfull u.val (by omega) hui) u.isLt rfl
          · by_cases huj : u.val ≤ j - 2
            · exact mk_mem_of_val_eq (hBfull u.val (by omega) huj) u.isLt rfl
            · exact mk_mem_of_val_eq (hCall u.val (by omega) u.isLt) u.isLt rfl)
      ext u; change u ∈ S ↔ u.val ≤ i - 2 ∨ j - 1 ≤ u.val
      refine ⟨fun hu ↦ by by_contra hnot; exact hnoB ⟨u, hu, by omega, by omega⟩, fun h ↦ ?_⟩
      rcases h with hui | huj
      · exact if hu0 : u.val = 0 then mk_mem_of_val_eq h0S u.isLt hu0.symm
        else mk_mem_of_val_eq (hAfull u.val (by omega) hui) u.isLt rfl
      · exact mk_mem_of_val_eq (hCall u.val huj u.isLt) u.isLt rfl
    · left
      have hexB : ∃ y ∈ S, i - 1 ≤ y.val ∧ y.val ≤ j - 2 := by
        by_contra hnoB
        have hstuck : ∀ z : S,
            ReflTransGen ((type3Digraph n i j).induce S).Adj ⟨⟨0, by omega⟩, h0S⟩ z →
            z.1.val = 0 := fun z hz ↦ by
          induction hz with
          | refl => rfl
          | @tail p q _ hpq ih =>
            have hpq' := induce_adj.mp hpq
            have hqA : ¬ (1 ≤ q.1.val ∧ q.1.val ≤ i - 2) := fun h ↦ hA ⟨q.1, q.2, h⟩
            have hqB : ¬ (i - 1 ≤ q.1.val ∧ q.1.val ≤ j - 2) := fun h ↦ hnoB ⟨q.1, q.2, h⟩
            rw [type3Digraph_adj, directedCycle_adj_val (by omega)] at hpq'; omega
        have h := hstuck ⟨⟨n - 1, by omega⟩, hnS⟩ (hSsc ⟨_, h0S⟩ ⟨_, hnS⟩); dsimp at h; omega
      obtain ⟨y, hyS, hyi, hyj⟩ := hexB; have hBfull := hB_all y hyS hyi hyj
      ext u; change u ∈ S ↔ u.val = 0 ∨ i - 1 ≤ u.val
      refine ⟨fun hu ↦ by by_contra hnot; exact hA ⟨u, hu, by omega, by omega⟩, fun h ↦ ?_⟩
      rcases h with hu0 | hui
      · exact mk_mem_of_val_eq h0S u.isLt hu0.symm
      · exact if huj : u.val ≤ j - 2 then mk_mem_of_val_eq (hBfull u.val hui huj) u.isLt rfl
        else mk_mem_of_val_eq (hCall u.val (by omega) u.isLt) u.isLt rfl

/-- Every nonempty proper strongly connected induced subdigraph of `type3Digraph n i j`
(`2 < i < j ≤ n`) is a singleton or a directed cycle digraph. -/
theorem type3Digraph_proper_sc_induce {n i j : ℕ} (hi : 2 < i) (hij : i < j) (hjn : j ≤ n)
    {S : Set (Fin n)} (hSne : S.Nonempty) (hSU : S ≠ Set.univ)
    (hSsc : ((type3Digraph n i j).induce S).IsStronglyConnected) :
    Subsingleton S ∨ ((type3Digraph n i j).induce S).IsCycleDigraph := by
  rcases type3Digraph_proper_sc_induce_sets hi hij hjn hSne hSU hSsc with hsub | rfl | rfl
  · exact .inl hsub
  · exact .inr ⟨n - (i - 2), by omega, type3Digraph_cycle1_iso hi hij hjn⟩
  · exact .inr ⟨n - (j - i), by omega, type3Digraph_cycle2_iso hi hij hjn⟩

/-- The complementarity spectrum of `type3Digraph n i j` (`2 < i < j ≤ n`) has cardinality `3`. -/
theorem type3Digraph_ncard_complSpectrum {n i j : ℕ} (hi : 2 < i) (hij : i < j) (hjn : j ≤ n) :
    (type3Digraph n i j).complSpectrum.ncard = 3 := by
  have _ : Nontrivial (Fin n) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩⟩
  exact (thm_three_complEigenvalues_iff (type3Digraph_isLoopless hi hij hjn)
    (type3Digraph_isStronglyConnected hi hij hjn)
    (type3Digraph_not_isCycleDigraph hi hij hjn)).mpr
      fun _ hSne hSU hSsc ↦ type3Digraph_proper_sc_induce hi hij hjn hSne hSU hSsc

/-- The complementarity spectrum of `type3Digraph n i j` (`2 < i < j ≤ n`) is
`{0, 1, (type3Digraph n i j).spectralRadius}`. -/
theorem type3Digraph_complSpectrum {n i j : ℕ} (hi : 2 < i) (hij : i < j) (hjn : j ≤ n) :
    (type3Digraph n i j).complSpectrum = {0, 1, (type3Digraph n i j).spectralRadius} :=
  (thm_three_complEigenvalues_necessary (type3Digraph_isLoopless hi hij hjn)
    (type3Digraph_isStronglyConnected hi hij hjn)
    (type3Digraph_ncard_complSpectrum hi hij hjn)).2.2.2.1

end Type3Digraph

/-! ### 2. Type 4 Digraph (`type4Digraph n x y`) -/

section Type4Digraph

private lemma type4_four_le_n {n k : ℕ} {x y : Fin k → Fin n} (hv : IsValidType4Chords x y) :
    4 ≤ n := by
  obtain ⟨hk, hyx, hsep⟩ := isValidType4Chords_iff.mp hv
  have h01 : (y ⟨0, by omega⟩).val < (x ⟨0, by omega⟩).val := hyx ⟨0, by omega⟩
  have h12 : (x ⟨0, by omega⟩).val < (y ⟨1, by omega⟩).val := hsep (Fin.mk_lt_mk.mpr (by omega))
  have h23 : (y ⟨1, by omega⟩).val < (x ⟨1, by omega⟩).val := hyx ⟨1, by omega⟩
  have := (x ⟨1, by omega⟩).isLt; omega

private lemma type4_strictMono_x {n k : ℕ} {x y : Fin k → Fin n} (hv : IsValidType4Chords x y) :
    StrictMono x := by
  obtain ⟨_, hyx, hsep⟩ := isValidType4Chords_iff.mp hv
  exact fun _ _ hlt ↦ (hsep hlt).trans (hyx _)

private lemma type4_strictMono_y {n k : ℕ} {x y : Fin k → Fin n} (hv : IsValidType4Chords x y) :
    StrictMono y := by
  obtain ⟨_, hyx, hsep⟩ := isValidType4Chords_iff.mp hv
  exact fun _ _ hlt ↦ (hyx _).trans (hsep hlt)

private lemma type4_chord_not_cycle {n k : ℕ} {x y : Fin k → Fin n}
    (hv : IsValidType4Chords x y) (r : Fin k) :
    ¬ (directedCycle n).Adj (x r) (y r) := by
  have hn := type4_four_le_n hv
  obtain ⟨hk, hyx, hsep⟩ := isValidType4Chords_iff.mp hv
  rw [directedCycle_adj_val (by omega)]
  have hyx_r : (y r).val < (x r).val := hyx r
  by_cases hr0 : r.val = 0
  · have h1 : (x r).val < (y ⟨1, by omega⟩).val := hsep (Fin.lt_def.mpr (by dsimp; omega))
    have h2 : (y ⟨1, by omega⟩).val < (x ⟨1, by omega⟩).val := hyx ⟨1, by omega⟩
    have := (x ⟨1, by omega⟩).isLt; omega
  · have h1 : (y ⟨0, by omega⟩).val < (x ⟨0, by omega⟩).val := hyx ⟨0, by omega⟩
    have h2 : (x ⟨0, by omega⟩).val < (y r).val := hsep (Fin.lt_def.mpr (by dsimp; omega))
    omega

/-- `type4Digraph n x y` is loopless for any valid Type 4 chord family `IsValidType4Chords x y`. -/
theorem type4Digraph_isLoopless {n k : ℕ} {x y : Fin k → Fin n} (hv : IsValidType4Chords x y) :
    (type4Digraph n x y).IsLoopless := by
  have hn := type4_four_le_n hv
  obtain ⟨_, hyx, _⟩ := isValidType4Chords_iff.mp hv
  intro u hu; rw [type4Digraph_adj] at hu
  exact hu.elim (isLoopless_directedCycle (by omega) u) fun ⟨r, hux, huy⟩ ↦
    (ne_of_gt (hyx r)) (hux.symm.trans huy)

/-- `type4Digraph n x y` is strongly connected for any valid Type 4 chord family. -/
theorem type4Digraph_isStronglyConnected {n k : ℕ} {x y : Fin k → Fin n}
    (hv : IsValidType4Chords x y) : (type4Digraph n x y).IsStronglyConnected :=
  directedCycle_le_isStronglyConnected (by have := type4_four_le_n hv; omega) fun u v h ↦
    (type4Digraph_adj n x y u v).mpr (.inl h)

/-- Out-degree profile of `type4Digraph n x y`: vertices in `Set.range x` have out-degree `2`, and
all other vertices have out-degree `1`. -/
theorem type4Digraph_outDegree {n k : ℕ} {x y : Fin k → Fin n} (hv : IsValidType4Chords x y)
    (u : Fin n) [Decidable (u ∈ Set.range x)] :
    (type4Digraph n x y).outDegree u = if u ∈ Set.range x then 2 else 1 := by
  classical
  have hn := type4_four_le_n hv
  have hx_inj := (type4_strictMono_x hv).injective
  rw [outDegree_eq_card_filter]
  let c : Fin n := ⟨(u.val + 1) % n, Nat.mod_lt _ (by omega)⟩
  split_ifs with hu
  · obtain ⟨r, rfl⟩ := hu
    have hc_ne : c ≠ y r := fun h ↦
      type4_chord_not_cycle hv r ((directedCycle_adj _ _).mpr (congrArg Fin.val h))
    have hset : (Finset.univ.filter fun v ↦ (type4Digraph n x y).Adj (x r) v) = {c, y r} := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, type4Digraph_adj, directedCycle_adj]
      exact ⟨fun h ↦ h.elim (fun hm ↦ .inl (Fin.ext hm.symm))
          (fun ⟨_, hxs, hv⟩ ↦ .inr (hv.trans (congrArg y (hx_inj hxs.symm)))),
        fun h ↦ h.elim (fun hv ↦ .inl (hv ▸ rfl)) (fun hv ↦ .inr ⟨r, rfl, hv⟩)⟩
    rw [hset, Finset.card_pair hc_ne]
  · have hset : (Finset.univ.filter fun v ↦ (type4Digraph n x y).Adj u v) = {c} := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        type4Digraph_adj, directedCycle_adj]
      exact ⟨fun h ↦ h.elim (fun hm ↦ Fin.ext hm.symm) (fun ⟨r, hux, _⟩ ↦ (hu ⟨r, hux.symm⟩).elim),
        fun hv ↦ .inl (hv ▸ rfl)⟩
    rw [hset, Finset.card_singleton]

/-- In-degree profile of `type4Digraph n x y`: vertices in `Set.range y` have in-degree `2`, and
all other vertices have in-degree `1`. -/
theorem type4Digraph_inDegree {n k : ℕ} {x y : Fin k → Fin n} (hv : IsValidType4Chords x y)
    (u : Fin n) [Decidable (u ∈ Set.range y)] :
    (type4Digraph n x y).inDegree u = if u ∈ Set.range y then 2 else 1 := by
  classical
  have hn := type4_four_le_n hv
  have hy_inj := (type4_strictMono_y hv).injective
  rw [inDegree_eq_card_filter]
  let p : Fin n := ⟨(u.val + (n - 1)) % n, Nat.mod_lt _ (by omega)⟩
  have hp_adj : ∀ v : Fin n, (directedCycle n).Adj v u ↔ v = p := fun v ↦ by
    rw [directedCycle_adj_val (by omega), Fin.ext_iff]; dsimp [p]
    have := u.isLt; have := v.isLt
    by_cases hu0 : u.val = 0
    · rw [hu0, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
    · rw [show u.val + (n - 1) = (u.val - 1) + n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]; omega
  split_ifs with hu
  · obtain ⟨r, rfl⟩ := hu
    have hp_ne : p ≠ x r := fun h ↦ type4_chord_not_cycle hv r ((hp_adj (x r)).mpr h.symm)
    have hset : (Finset.univ.filter fun v ↦ (type4Digraph n x y).Adj v (y r)) = {p, x r} := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, type4Digraph_adj, hp_adj]
      exact ⟨fun h ↦ h.elim .inl
          (fun ⟨_, hv, hys⟩ ↦ .inr (hv.trans (congrArg x (hy_inj hys.symm)))),
        fun h ↦ h.elim .inl (fun hv ↦ .inr ⟨r, hv, rfl⟩)⟩
    rw [hset, Finset.card_pair hp_ne]
  · have hset : (Finset.univ.filter fun v ↦ (type4Digraph n x y).Adj v u) = {p} := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        type4Digraph_adj, hp_adj]
      exact ⟨fun h ↦ h.elim id (fun ⟨r, _, huy⟩ ↦ (hu ⟨r, huy.symm⟩).elim), .inl⟩
    rw [hset, Finset.card_singleton]

/-- Total number of directed arcs in `type4Digraph n x y` (`IsValidType4Chords x y`) is `n + k`. -/
theorem type4Digraph_arcCount {n k : ℕ} {x y : Fin k → Fin n} (hv : IsValidType4Chords x y) :
    (type4Digraph n x y).arcCount = n + k := by
  classical
  rw [← sum_outDegree_eq_arcCount]
  have hsum : ∑ u : Fin n, (type4Digraph n x y).outDegree u =
      ∑ u : Fin n, (1 + if u ∈ Set.range x then 1 else 0) :=
    Finset.sum_congr rfl fun u _ ↦ by rw [type4Digraph_outDegree hv u]; split_ifs <;> omega
  rw [hsum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one, Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero,
    smul_eq_mul, mul_one]
  have hfilt : (Finset.univ.filter fun u : Fin n ↦ u ∈ Set.range x) = Finset.univ.image x := by
    ext u; simp
  rw [hfilt, Finset.card_image_of_injective _ (type4_strictMono_x hv).injective,
    Finset.card_univ, Fintype.card_fin]

/-- `type4Digraph n x y` (`IsValidType4Chords x y`) is not a directed cycle digraph. -/
theorem type4Digraph_not_isCycleDigraph {n k : ℕ} {x y : Fin k → Fin n}
    (hv : IsValidType4Chords x y) : ¬ (type4Digraph n x y).IsCycleDigraph := by
  classical
  obtain ⟨hk, _, _⟩ := isValidType4Chords_iff.mp hv
  intro hcyc
  let r₀ : Fin k := ⟨0, by omega⟩
  have h1 := IsCycleDigraph_outDegree_eq_one hcyc (x r₀)
  rw [type4Digraph_outDegree hv (x r₀)] at h1
  have hmem : x r₀ ∈ Set.range x := ⟨r₀, rfl⟩
  simp only [hmem, ↓reduceIte] at h1; omega

/-- `type4Digraph n x y` (`IsValidType4Chords x y`) does not contain an `∞`-subdigraph. -/
theorem type4Digraph_not_hasInftySubdigraph {n k : ℕ} {x y : Fin k → Fin n}
    (hv : IsValidType4Chords x y) : ¬ HasInftySubdigraph (type4Digraph n x y) := by
  classical
  obtain ⟨_, hyx, hsep⟩ := isValidType4Chords_iff.mp hv
  intro hinf
  obtain ⟨u, hout, hin⟩ := hasInftySubdigraph_exists_outDegree_inDegree_ge_two hinf
  rw [type4Digraph_outDegree hv u] at hout
  rw [type4Digraph_inDegree hv u] at hin
  split_ifs at hout hin with hux huy
  · obtain ⟨r₁, rfl⟩ := hux; obtain ⟨r₂, hr₂⟩ := huy
    rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
    · exact (ne_of_lt (hsep hlt)) hr₂.symm
    · exact (ne_of_gt (hyx r₁)) hr₂.symm
    · exact (ne_of_gt ((hyx r₂).trans ((hsep hgt).trans (hyx r₁)))) hr₂.symm
  all_goals omega

/-- `type4Digraph n x y` (`IsValidType4Chords x y`) contains a `θ`-subdigraph. -/
theorem type4Digraph_hasThetaSubdigraph {n k : ℕ} {x y : Fin k → Fin n}
    (hv : IsValidType4Chords x y) : HasThetaSubdigraph (type4Digraph n x y) := by
  have hn := type4_four_le_n hv
  have _ : Nontrivial (Fin n) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩⟩
  exact (prop_exists_infty_or_theta (type4Digraph_isLoopless hv)
    (type4Digraph_isStronglyConnected hv) (type4Digraph_not_isCycleDigraph hv)).1.resolve_left
    (type4Digraph_not_hasInftySubdigraph hv)

/-- For each chord index `r : Fin k`, the induced subdigraph of `type4Digraph n x y` on the
interval `{u | (y r).val ≤ u.val ∧ u.val ≤ (x r).val}` is isomorphic to
`directedCycle ((x r).val - (y r).val + 1)`. -/
theorem type4Digraph_cycle_iso {n k : ℕ} {x y : Fin k → Fin n} (hv : IsValidType4Chords x y)
    (r : Fin k) :
    Nonempty (((type4Digraph n x y).induce
      {u : Fin n | (y r).val ≤ u.val ∧ u.val ≤ (x r).val}).Iso
        (directedCycle ((x r).val - (y r).val + 1))) := by
  have hn := type4_four_le_n hv; obtain ⟨hk, hyx, hsep⟩ := isValidType4Chords_iff.mp hv
  refine ⟨intervalCycleIso (y r).val (x r).val (hyx r) (x r).isLt fun u v hu hv' ↦ ?_⟩
  rw [type4Digraph_adj, directedCycle_adj_val (by omega)]
  refine ⟨?_, fun h ↦ h.elim (fun ⟨hlt, h2⟩ ↦ .inl (.inl ⟨by have := (x r).isLt; omega, h2⟩))
    (fun ⟨hux, hvy⟩ ↦ .inr ⟨r, Fin.ext hux, Fin.ext hvy⟩)⟩
  rintro ((⟨_, h2⟩ | ⟨hu_last, hv0⟩) | ⟨s, rfl, rfl⟩)
  · exact .inl ⟨by omega, h2⟩
  · exfalso
    have hr_max : r.val = k - 1 := by
      by_contra hne; let r' : Fin k := ⟨r.val + 1, by have := r.isLt; omega⟩
      have h1 : (x r).val < (y r').val := hsep (Fin.lt_def.mpr (by dsimp [r']; omega))
      have h2 : (y r').val < (x r').val := hyx r'
      have := (x r').isLt; have := (x r).isLt; omega
    have h1 : (y ⟨0, by omega⟩).val < (x ⟨0, by omega⟩).val := hyx ⟨0, by omega⟩
    have h2 : (x ⟨0, by omega⟩).val < (y r).val := hsep (Fin.lt_def.mpr (by dsimp; omega))
    omega
  · rcases lt_trichotomy s r with hlt | rfl | hgt
    · have : (x s).val < (y r).val := hsep hlt; omega
    · exact .inr ⟨rfl, rfl⟩
    · have : (x r).val < (y s).val := hsep hgt; omega

private lemma type4_adj_step_le {n k : ℕ} {x y : Fin k → Fin n} (hv : IsValidType4Chords x y)
    {p q : Fin n} (hpq : (type4Digraph n x y).Adj p q) : q.val ≤ p.val + 1 := by
  have hn := type4_four_le_n hv; obtain ⟨_, hyx, _⟩ := isValidType4Chords_iff.mp hv
  rw [type4Digraph_adj, directedCycle_adj_val (by omega)] at hpq
  rcases hpq with (⟨_, _⟩ | ⟨_, _⟩) | ⟨r, rfl, rfl⟩ <;> [omega; omega;
    (have : (y r).val < (x r).val := hyx r; omega)]

/-- Exact vertex-set classification of nonempty proper strongly connected induced subdigraphs of
`type4Digraph n x y` (`IsValidType4Chords x y`): every such `S` is either a singleton or one of
the `k` disjoint intervals `{u | (y r).val ≤ u.val ∧ u.val ≤ (x r).val}`. -/
theorem type4Digraph_proper_sc_induce_sets {n k : ℕ} {x y : Fin k → Fin n}
    (hv : IsValidType4Chords x y) {S : Set (Fin n)} (_hSne : S.Nonempty) (hSU : S ≠ Set.univ)
    (hSsc : ((type4Digraph n x y).induce S).IsStronglyConnected) :
    Subsingleton S ∨ ∃ r : Fin k, S = {u | (y r).val ≤ u.val ∧ u.val ≤ (x r).val} := by
  classical
  have hn := type4_four_le_n hv
  obtain ⟨_, hyx, hsep⟩ := isValidType4Chords_iff.mp hv
  rcases subsingleton_or_nontrivial S with hsub | hnt
  · exact .inl hsub
  · right
    have hconv : ∀ (a b : S) (m : ℕ) (hm : m < n),
        a.1.val ≤ m → m ≤ b.1.val → (⟨m, hm⟩ : Fin n) ∈ S := fun a b m hm ham hmb ↦ by
      by_contra hmS
      have ham_lt : a.1.val < m := lt_of_le_of_ne ham fun h ↦ hmS (mk_mem_of_val_eq a.2 hm h)
      have htrap : ∀ z : S,
          ReflTransGen ((type4Digraph n x y).induce S).Adj a z → z.1.val < m := fun z hz ↦ by
        induction hz with
        | refl => exact ham_lt
        | @tail p q _ hpq ih =>
          have hstep := type4_adj_step_le hv (induce_adj.mp hpq)
          have hqm := val_ne_of_notMem hm hmS q; omega
      have h := htrap b (hSsc a b); omega
    have hSfin_ne : S.toFinset.Nonempty :=
      let ⟨z⟩ := (inferInstance : Nonempty S); ⟨z.1, Set.mem_toFinset.mpr z.2⟩
    let a₀ : Fin n := S.toFinset.min' hSfin_ne
    let b₀ : Fin n := S.toFinset.max' hSfin_ne
    have haS : a₀ ∈ S := Set.mem_toFinset.mp (Finset.min'_mem _ hSfin_ne)
    have hbS : b₀ ∈ S := Set.mem_toFinset.mp (Finset.max'_mem _ hSfin_ne)
    have hmin : ∀ u ∈ S, a₀.val ≤ u.val := fun u hu ↦
      Fin.le_def.mp (Finset.min'_le _ u (Set.mem_toFinset.mpr hu))
    have hmax : ∀ u ∈ S, u.val ≤ b₀.val := fun u hu ↦
      Fin.le_def.mp (Finset.le_max' _ u (Set.mem_toFinset.mpr hu))
    have hab_lt : a₀.val < b₀.val := by
      obtain ⟨u, v, huv⟩ := exists_pair_ne S
      have := hmin u.1 u.2; have := hmax u.1 u.2; have := hmin v.1 v.2; have := hmax v.1 v.2
      have hne : u.1.val ≠ v.1.val := fun h ↦ huv (Subtype.ext (Fin.ext h)); omega
    have hS_eq_ivl : S = {u : Fin n | a₀.val ≤ u.val ∧ u.val ≤ b₀.val} := by
      ext u; exact ⟨fun hu ↦ ⟨hmin u hu, hmax u hu⟩,
        fun ⟨h1, h2⟩ ↦ hconv ⟨a₀, haS⟩ ⟨b₀, hbS⟩ u.val u.isLt h1 h2⟩
    have hnot_wrap : ¬ (a₀.val = 0 ∧ b₀.val = n - 1) := fun ⟨ha0, hbn⟩ ↦ hSU (by
      rw [hS_eq_ivl]; ext u; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      have := u.isLt; omega)
    have hback_chord : ∀ p q : S, ((type4Digraph n x y).induce S).Adj p q → q.1.val < p.1.val →
        ∃ r : Fin k, p.1 = x r ∧ q.1 = y r ∧ a₀.val ≤ (y r).val ∧ (x r).val ≤ b₀.val := by
      intro p q hpq hlt
      have hp := hmax p.1 p.2; have hq := hmin q.1 q.2
      have hpq' := induce_adj.mp hpq
      rw [type4Digraph_adj, directedCycle_adj_val (by omega)] at hpq'
      rcases hpq' with (⟨_, h2⟩ | ⟨_, _⟩) | ⟨r, hpx, hqy⟩
      · omega
      · exfalso; apply hnot_wrap; have := b₀.isLt; omega
      · exact ⟨r, hpx, hqy, hqy ▸ hq, hpx ▸ hp⟩
    have hex_chord : ∃ r : Fin k, a₀.val ≤ (y r).val ∧ (x r).val ≤ b₀.val := by
      by_contra hno
      have hmono : ∀ z : S,
          ReflTransGen ((type4Digraph n x y).induce S).Adj ⟨b₀, hbS⟩ z → b₀.val ≤ z.1.val :=
        fun z hz ↦ by
          induction hz with
          | refl => exact le_rfl
          | @tail p q _ hpq ih =>
            by_contra hlt
            obtain ⟨r, _, _, hyr, hxr⟩ := hback_chord p q hpq (by omega)
            exact hno ⟨r, hyr, hxr⟩
      have h := hmono ⟨a₀, haS⟩ (hSsc ⟨b₀, hbS⟩ ⟨a₀, haS⟩); dsimp at h; omega
    let C : Finset (Fin k) :=
      Finset.univ.filter fun r : Fin k ↦ a₀.val ≤ (y r).val ∧ (x r).val ≤ b₀.val
    have hCne : C.Nonempty :=
      let ⟨r, hr⟩ := hex_chord; ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩⟩
    let r₀ : Fin k := C.min' hCne
    have hr₀_mem : a₀.val ≤ (y r₀).val ∧ (x r₀).val ≤ b₀.val :=
      (Finset.mem_filter.mp (Finset.min'_mem C hCne)).2
    have ha_eq : a₀.val = (y r₀).val := by
      refine le_antisymm hr₀_mem.1 ?_
      have htrap : ∀ z : S,
          ReflTransGen ((type4Digraph n x y).induce S).Adj ⟨b₀, hbS⟩ z →
          (y r₀).val ≤ z.1.val := fun z hz ↦ by
        induction hz with
        | refl => exact (Fin.lt_def.mp (hyx r₀)).le.trans hr₀_mem.2
        | @tail p q _ hpq ih =>
          rcases le_or_gt p.1.val q.1.val with hle | hlt
          · omega
          · obtain ⟨s, _, hqy, hys, hxs⟩ := hback_chord p q hpq hlt
            rw [hqy]; exact Fin.le_def.mp ((type4_strictMono_y hv).monotone
              (Finset.min'_le C s (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hys, hxs⟩)))
      exact htrap ⟨a₀, haS⟩ (hSsc ⟨b₀, hbS⟩ ⟨a₀, haS⟩)
    have hb_eq : b₀.val = (x r₀).val := by
      by_contra hne
      have hgt : (x r₀).val < b₀.val := lt_of_le_of_ne hr₀_mem.2 (Ne.symm hne)
      have htrap : ∀ z : S,
          ReflTransGen ((type4Digraph n x y).induce S).Adj ⟨b₀, hbS⟩ z →
          (x r₀).val < z.1.val := fun z hz ↦ by
        induction hz with
        | refl => exact hgt
        | @tail p q _ hpq ih =>
          rcases le_or_gt p.1.val q.1.val with hle | hlt
          · omega
          · obtain ⟨s, hpx, hqy, _, _⟩ := hback_chord p q hpq hlt
            have hr₀s : r₀ < s := by
              by_contra hle
              have hs_le := Fin.le_def.mp ((type4_strictMono_x hv).monotone (not_lt.mp hle))
              rw [hpx] at ih; omega
            rw [hqy]; exact Fin.lt_def.mp (hsep hr₀s)
      have h := htrap ⟨a₀, haS⟩ (hSsc ⟨b₀, hbS⟩ ⟨a₀, haS⟩)
      dsimp at h; have : (y r₀).val < (x r₀).val := hyx r₀; omega
    exact ⟨r₀, by rw [hS_eq_ivl, ha_eq, hb_eq]⟩

/-- Every nonempty proper strongly connected induced subdigraph of `type4Digraph n x y`
(`IsValidType4Chords x y`) is a singleton or a directed cycle digraph. -/
theorem type4Digraph_proper_sc_induce {n k : ℕ} {x y : Fin k → Fin n} (hv : IsValidType4Chords x y)
    {S : Set (Fin n)} (hSne : S.Nonempty) (hSU : S ≠ Set.univ)
    (hSsc : ((type4Digraph n x y).induce S).IsStronglyConnected) :
    Subsingleton S ∨ ((type4Digraph n x y).induce S).IsCycleDigraph := by
  rcases type4Digraph_proper_sc_induce_sets hv hSne hSU hSsc with hsub | ⟨r, rfl⟩
  · exact .inl hsub
  · obtain ⟨_, hyx, _⟩ := isValidType4Chords_iff.mp hv
    have : (y r).val < (x r).val := hyx r
    exact .inr ⟨(x r).val - (y r).val + 1, by omega, type4Digraph_cycle_iso hv r⟩

/-- The complementarity spectrum of `type4Digraph n x y` (`IsValidType4Chords x y`) has cardinality
`3`. -/
theorem type4Digraph_ncard_complSpectrum {n k : ℕ} {x y : Fin k → Fin n}
    (hv : IsValidType4Chords x y) : (type4Digraph n x y).complSpectrum.ncard = 3 := by
  have hn := type4_four_le_n hv
  have _ : Nontrivial (Fin n) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩⟩
  exact (thm_three_complEigenvalues_iff (type4Digraph_isLoopless hv)
    (type4Digraph_isStronglyConnected hv) (type4Digraph_not_isCycleDigraph hv)).mpr
      fun _ hSne hSU hSsc ↦ type4Digraph_proper_sc_induce hv hSne hSU hSsc

/-- The complementarity spectrum of `type4Digraph n x y` (`IsValidType4Chords x y`) is
`{0, 1, (type4Digraph n x y).spectralRadius}`. -/
theorem type4Digraph_complSpectrum {n k : ℕ} {x y : Fin k → Fin n} (hv : IsValidType4Chords x y) :
    (type4Digraph n x y).complSpectrum = {0, 1, (type4Digraph n x y).spectralRadius} :=
  (thm_three_complEigenvalues_necessary (type4Digraph_isLoopless hv)
    (type4Digraph_isStronglyConnected hv)
    (type4Digraph_ncard_complSpectrum hv)).2.2.2.1

end Type4Digraph

end Papers.arxiv_2112_04097

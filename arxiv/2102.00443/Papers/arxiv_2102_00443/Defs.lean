module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toufik Mansour, Reza Rastegar, "Pattern
   occurrences in k-ary words revisited: A few new and old observations", arXiv:2102.00443v5,
   https://arxiv.org/abs/2102.00443v5, DOI: https://doi.org/10.1016/j.jcta.2022.105596. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Words.PatternOccurrence
public import Mathlib.Data.List.Infix
public import Mathlib.Data.List.Lex

/-!
# Pattern Instances Poset, State Space, and Extension Order

Core Section 2 definitions (`\label{pattern-sec}`, lines 238--268) of Mansour and Rastegar's
*Pattern occurrences in $k$-ary words revisited: a few new and old observations*
(`arXiv:2102.00443v5`, `main.tex`), formalized under standard Lean
axioms on `PaperLib.Combinatorics.Words.PatternOccurrence`:

1. Pattern instances `Φ_k(v)` (`patternInstances`) and lexicographic order `<_∘`
   (`\label{instance_order_exp}`).
2. Prefix-vector state space `Ξ_k(v)` (`PatternState`) with `Fintype`, `DecidableEq`, total
   weight-refined `LinearOrder`, and null state `emptyState`.
3. Deterministic one-step extension `patternStep`, extensible alphabet `extendLetters` (`L_{v,k}`),
   one-step relation `PatternStepRel`, and strict/reflexive poset orders `PatternPosetLT` (`<_⋄`)
   and `PatternPosetLE`.

## Main declarations

- `patternInstances`, `patternInstances_def`, `mem_patternInstances`,
  `mem_patternInstances_iff_isOrderIsomorphic`, `card_patternInstances`,
  `patternInstances_inc3_four_witness`.
- `PatternState`, `PatternState.ext`, `card_patternState`, `PatternState.stateWeight`,
  `emptyState`, `patternStep`, `extendLetters`, `mem_extendLetters`, `PatternStepRel`,
  `patternStepRel_unique_letter`, `patternStepRel_iff_maximal_subset`, `PatternPosetLT`,
  `PatternPosetLE`, `PatternState.lt_of_patternPosetLT`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2102.00443v5`) Section 2
(`\label{pattern-sec}`, lines 238--268, `\label{instance_order_exp}`).

## Formalization notes

- **Line 259 one-step extension**: maximality of the extended subset `A ⊆ Φ_k(v)` is made explicit
  (`patternStepRel_iff_maximal_subset`), matching the functional notation `ν = ξ i`, Algorithm 1,
  and Section 3 Eqs. (11)--(12).
-/

@[expose] public section

namespace Papers.arxiv_2102_00443

open List

section PatternInstances

variable {α : Type*} [LinearOrder α]

/-- The finite set `Φ_k(v)` of length-`v.length` words over `Fin k` containing `v` once. -/
def patternInstances (v : List α) (k : ℕ) : Finset (List (Fin k)) :=
  exactOccWords v 1 (Finset.univ : Finset (Fin k)) v.length

/-- Definitional unfolding of `patternInstances`. -/
theorem patternInstances_def (v : List α) (k : ℕ) :
    patternInstances v k = exactOccWords v 1 (Finset.univ : Finset (Fin k)) v.length := rfl

/-- Membership in `patternInstances v k`: `w` has length `v.length` and `patternOccCount v w = 1`.
-/
@[simp, grind =]
theorem mem_patternInstances {v : List α} {k : ℕ} {w : List (Fin k)} :
    w ∈ patternInstances v k ↔ w.length = v.length ∧ patternOccCount v w = 1 := by
  simp [patternInstances_def, mem_exactOccWords]

private lemma orderEmbedding_fin_eq_cast {m n : ℕ} (h : m = n) (f : Fin m ↪o Fin n) :
    f = (Fin.castOrderIso h).toOrderEmbedding := by
  have hcard : (Finset.univ : Finset (Fin n)).card = m :=
    (Finset.card_univ.trans (Fintype.card_fin n)).trans h.symm
  have h1 := Finset.orderEmbOfFin_unique' (s := (Finset.univ : Finset (Fin n))) hcard
    (fun j ↦ Finset.mem_univ (f j))
  have h2 := Finset.orderEmbOfFin_unique' (s := (Finset.univ : Finset (Fin n))) hcard
    (fun j ↦ Finset.mem_univ ((Fin.castOrderIso h).toOrderEmbedding j))
  exact h1.trans h2.symm

/-- A length-`v.length` word `w` belongs to `patternInstances v k` iff `w.get` is order-isomorphic
to `v.get` along the canonical length cast. -/
theorem mem_patternInstances_iff_isOrderIsomorphic {v : List α} {k : ℕ} {w : List (Fin k)} :
    w ∈ patternInstances v k ↔
      ∃ h : w.length = v.length,
        IsOrderIsomorphic (fun i : Fin v.length ↦ w.get (i.cast h.symm)) v.get := by
  rw [mem_patternInstances]
  constructor
  · rintro ⟨hw, hcnt⟩
    refine ⟨hw, ?_⟩
    rw [patternOccCount_eq_card_fintype, Fintype.card_eq_one_iff] at hcnt
    obtain ⟨f, _⟩ := hcnt
    have hcast : f.toOrderEmbedding = (Fin.castOrderIso hw.symm).toOrderEmbedding :=
      orderEmbedding_fin_eq_cast hw.symm f.toOrderEmbedding
    refine fun i j ↦ ?_
    have hget := f.get_apply_lt_iff i j
    have hi : f i = i.cast hw.symm :=
      congrArg (fun e : Fin v.length ↪o Fin w.length ↦ e i) hcast
    have hj : f j = j.cast hw.symm :=
      congrArg (fun e : Fin v.length ↪o Fin w.length ↦ e j) hcast
    rwa [hi, hj] at hget
  · rintro ⟨hw, hiso⟩
    refine ⟨hw, ?_⟩
    rw [patternOccCount_eq_card_fintype, Fintype.card_eq_one_iff]
    refine ⟨⟨(Fin.castOrderIso hw.symm).toOrderEmbedding, hiso⟩, fun g ↦ ?_⟩
    have hg : g.toOrderEmbedding = (Fin.castOrderIso hw.symm).toOrderEmbedding :=
      orderEmbedding_fin_eq_cast hw.symm g.toOrderEmbedding
    exact PatternOccEmbedding.ext fun i ↦
      congrArg (fun e : Fin v.length ↪o Fin w.length ↦ e i) hg

private lemma letterRank_lt_iff {γ : Type*} [LinearOrder γ] {S : Finset γ} {x y : γ}
    (hx : x ∈ S) :
    (S.filter (· < x)).card < (S.filter (· < y)).card ↔ x < y := by
  constructor
  · intro hcard
    by_contra hnot
    rcases le_or_gt y x with hle | hlt
    · have hsub : S.filter (· < y) ⊆ S.filter (· < x) := fun z hz ↦ by
        simp only [Finset.mem_filter] at hz ⊢
        exact ⟨hz.1, lt_of_lt_of_le hz.2 hle⟩
      exact absurd (Finset.card_le_card hsub) (not_le_of_gt hcard)
    · exact hnot hlt
  · intro hxy
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun z hz ↦ ?_, fun heq ↦ ?_⟩)
    · simp only [Finset.mem_filter] at hz ⊢; exact ⟨hz.1, hz.2.trans hxy⟩
    · have hmem : x ∈ S.filter (· < y) := Finset.mem_filter.mpr ⟨hx, hxy⟩
      rw [← heq] at hmem
      exact lt_irrefl x (Finset.mem_filter.mp hmem).2

private lemma letterRank_eq_iff {γ : Type*} [LinearOrder γ] {S : Finset γ} {x y : γ}
    (hx : x ∈ S) (hy : y ∈ S) :
    (S.filter (· < x)).card = (S.filter (· < y)).card ↔ x = y := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · exact absurd h ((letterRank_lt_iff hx).mpr hlt).ne
  · rfl
  · exact absurd h.symm ((letterRank_lt_iff hy).mpr hgt).ne

private lemma letterRank_eq_of_isOrderIsomorphic {β : Type*} [LinearOrder β]
    {m : ℕ} {a : Fin m → α} {b : Fin m → β} (hiso : IsOrderIsomorphic a b) (i : Fin m) :
    ((Finset.univ.image a).filter (· < a i)).card =
      ((Finset.univ.image b).filter (· < b i)).card := by
  refine Finset.card_bij
    (fun x hx ↦ b (Classical.choose (Finset.mem_image.mp (Finset.filter_subset _ _ hx))))
    ?_ ?_ ?_
  · intro x hx
    have hspec := Classical.choose_spec (Finset.mem_image.mp (Finset.filter_subset _ _ hx))
    refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
    rw [← hiso _ i, hspec.2]
    exact (Finset.mem_filter.mp hx).2
  · intro x₁ hx₁ x₂ hx₂ heq
    have h₁ := Classical.choose_spec (Finset.mem_image.mp (Finset.filter_subset _ _ hx₁))
    have h₂ := Classical.choose_spec (Finset.mem_image.mp (Finset.filter_subset _ _ hx₂))
    exact h₁.2.symm.trans (((isOrderIsomorphic_eq_iff hiso _ _).mpr heq).trans h₂.2)
  · intro y hy
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finset.filter_subset _ _ hy)
    have haj : a j < a i := (hiso j i).mpr (Finset.mem_filter.mp hy).2
    have hm : a j ∈ (Finset.univ.image a).filter (· < a i) :=
      Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), haj⟩
    refine ⟨a j, hm, ?_⟩
    have hspec := Classical.choose_spec (Finset.mem_image.mp (Finset.filter_subset _ _ hm))
    exact (isOrderIsomorphic_eq_iff hiso _ j).mp hspec.2

/-- Every instance `w ∈ patternInstances v k` has the same number of distinct letters as `v`. -/
theorem card_toFinset_of_mem_patternInstances {v : List α} {k : ℕ} {w : List (Fin k)}
    (hw : w ∈ patternInstances v k) : w.toFinset.card = v.toFinset.card := by
  obtain ⟨hlen, hiso⟩ := mem_patternInstances_iff_isOrderIsomorphic.mp hw
  let φ : v.toFinset → w.toFinset := fun x ↦
    let i := Classical.choose (List.mem_iff_get.mp (List.mem_toFinset.mp x.2))
    ⟨w.get (i.cast hlen.symm), List.mem_toFinset.mpr (List.get_mem _ _)⟩
  have hφ_eq : ∀ (x : v.toFinset) (i : Fin v.length),
      v.get i = x.1 → (φ x).1 = w.get (i.cast hlen.symm) := fun x i hi ↦ by
    dsimp only [φ]
    have hi₀ := Classical.choose_spec (List.mem_iff_get.mp (List.mem_toFinset.mp x.2))
    exact (isOrderIsomorphic_eq_iff hiso _ i).mpr (hi₀.trans hi.symm)
  have hφ_bij : Function.Bijective φ := by
    refine ⟨fun x y hxy ↦ Subtype.ext ?_, fun y ↦ ?_⟩
    · obtain ⟨ix, hix⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp x.2)
      obtain ⟨iy, hiy⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp y.2)
      have heq : w.get (ix.cast hlen.symm) = w.get (iy.cast hlen.symm) := by
        rw [← hφ_eq x ix hix, ← hφ_eq y iy hiy, hxy]
      exact hix.symm.trans (((isOrderIsomorphic_eq_iff hiso ix iy).mp heq).trans hiy)
    · obtain ⟨j, hj⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp y.2)
      let x : v.toFinset := ⟨v.get (j.cast hlen), List.mem_toFinset.mpr (List.get_mem _ _)⟩
      refine ⟨x, Subtype.ext ?_⟩
      rw [hφ_eq x (j.cast hlen) rfl]
      simpa using hj
  simpa only [Fintype.card_coe] using (Fintype.card_of_bijective hφ_bij).symm

/-- Every `d`-element subset `T : Finset (Fin k)` (`d = v.toFinset.card`) realizes an instance
`u ∈ patternInstances v k` with `u.toFinset = T`. -/
theorem exists_mem_patternInstances_toFinset_eq (v : List α) {k : ℕ} {T : Finset (Fin k)}
    (hT : T.card = v.toFinset.card) :
    ∃ u ∈ patternInstances v k, u.toFinset = T := by
  let eV := v.toFinset.orderIsoOfFin rfl
  let eT := T.orderIsoOfFin hT
  let g : v.toFinset ↪o Fin k :=
    (eV.symm.toOrderEmbedding.trans eT.toOrderEmbedding).trans
      (OrderEmbedding.subtype fun x ↦ x ∈ T)
  let u : List (Fin k) := v.pmap (fun x hx ↦ g ⟨x, List.mem_toFinset.mpr hx⟩) (fun _ hx ↦ hx)
  have hu_len : u.length = v.length := List.length_pmap
  have hu_get : ∀ i : Fin v.length,
      u.get (i.cast hu_len.symm) = g ⟨v.get i, List.mem_toFinset.mpr (List.get_mem _ _)⟩ :=
    fun i ↦ by simp [u, List.get_eq_getElem]
  have hu_mem : u ∈ patternInstances v k := by
    rw [mem_patternInstances_iff_isOrderIsomorphic]
    refine ⟨hu_len, fun i j ↦ ?_⟩
    dsimp only
    rw [hu_get i, hu_get j, g.lt_iff_lt]
    rfl
  have hu_set : u.toFinset = T := by
    ext y
    simp only [List.mem_toFinset, List.mem_pmap, u]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (eT (eV.symm ⟨x, List.mem_toFinset.mpr hx⟩)).2
    · intro hy
      let a := eV (eT.symm ⟨y, hy⟩)
      refine ⟨a.1, List.mem_toFinset.mp a.2, ?_⟩
      change (eT (eV.symm a)).1 = y
      simp [a]
  exact ⟨u, hu_mem, hu_set⟩

/-- The cardinality `ϕ_k(v) = #(Φ_k(v))` equals `k.choose d`, where `d = v.toFinset.card`. -/
theorem card_patternInstances (v : List α) (k : ℕ) :
    (patternInstances v k).card = k.choose v.toFinset.card := by
  rw [← (by simp : ((Finset.univ : Finset (Fin k)).powersetCard v.toFinset.card).card =
      k.choose v.toFinset.card)]
  refine Finset.card_bij (fun w _ ↦ w.toFinset) ?_ ?_ ?_
  · intro w hw
    exact Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, card_toFinset_of_mem_patternInstances hw⟩
  · intro w₁ hw₁ w₂ hw₂ hset
    obtain ⟨h₁, hiso₁⟩ := mem_patternInstances_iff_isOrderIsomorphic.mp hw₁
    obtain ⟨h₂, hiso₂⟩ := mem_patternInstances_iff_isOrderIsomorphic.mp hw₂
    refine List.ext_getElem (h₁.trans h₂.symm) fun j hj₁ hj₂ ↦ ?_
    let i : Fin v.length := ⟨j, h₁ ▸ hj₁⟩
    have hr₁ := letterRank_eq_of_isOrderIsomorphic hiso₁ i
    have hr₂ := letterRank_eq_of_isOrderIsomorphic hiso₂ i
    have himg₁ : Finset.univ.image (fun t : Fin v.length ↦ w₁.get (t.cast h₁.symm)) =
        w₁.toFinset := by
      ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, List.mem_toFinset,
        List.mem_iff_get]
      exact ⟨fun ⟨t, ht⟩ ↦ ⟨t.cast h₁.symm, ht⟩, fun ⟨t, ht⟩ ↦ ⟨t.cast h₁, by simpa using ht⟩⟩
    have himg₂ : Finset.univ.image (fun t : Fin v.length ↦ w₂.get (t.cast h₂.symm)) =
        w₂.toFinset := by
      ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, List.mem_toFinset,
        List.mem_iff_get]
      exact ⟨fun ⟨t, ht⟩ ↦ ⟨t.cast h₂.symm, ht⟩, fun ⟨t, ht⟩ ↦ ⟨t.cast h₂, by simpa using ht⟩⟩
    rw [himg₁] at hr₁
    rw [himg₂, ← hset] at hr₂
    have heq_rank : (w₁.toFinset.filter (· < w₁.get (i.cast h₁.symm))).card =
        (w₁.toFinset.filter (· < w₂.get (i.cast h₂.symm))).card := hr₁.trans hr₂.symm
    have hm₁ : w₁.get (i.cast h₁.symm) ∈ w₁.toFinset := List.mem_toFinset.mpr (List.get_mem _ _)
    have hm₂ : w₂.get (i.cast h₂.symm) ∈ w₁.toFinset :=
      hset ▸ List.mem_toFinset.mpr (List.get_mem _ _)
    exact (letterRank_eq_iff hm₁ hm₂).mp heq_rank
  · intro T hT
    obtain ⟨u, hu_mem, hu_set⟩ :=
      exists_mem_patternInstances_toFinset_eq v (Finset.mem_powersetCard.mp hT).2
    exact ⟨u, hu_mem, hu_set⟩

/-- Concrete witness computing `patternInstances [0, 1, 2] 4`, the strict lexicographic chain
among its four instances, and `List.inits.toFinset` for `[0, 1, 3, 4] : List (Fin 5)`. -/
theorem patternInstances_inc3_four_witness :
    patternInstances ([0, 1, 2] : List (Fin 3)) 4 =
        {[0, 1, 2], [0, 1, 3], [0, 2, 3], [1, 2, 3]} ∧
      List.Lex (· < ·) ([0, 1, 2] : List (Fin 4)) [0, 1, 3] ∧
      List.Lex (· < ·) ([0, 1, 3] : List (Fin 4)) [0, 2, 3] ∧
      List.Lex (· < ·) ([0, 2, 3] : List (Fin 4)) [1, 2, 3] ∧
      ([0, 1, 3, 4] : List (Fin 5)).inits.toFinset =
        {[], [0], [0, 1], [0, 1, 3], [0, 1, 3, 4]} := by
  refine ⟨?_, by decide, by decide, by decide, by decide⟩
  ext w
  rw [mem_patternInstances_iff_isOrderIsomorphic]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hlen, hiso⟩
    have h01 := (hiso 0 1).mpr (by decide)
    have h12 := (hiso 1 2).mpr (by decide)
    rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩ <;> simp at hlen
    dsimp [List.get] at h01 h12
    fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all
  · rintro (rfl | rfl | rfl | rfl) <;>
      refine ⟨rfl, fun i j ↦ by fin_cases i <;> fin_cases j <;> decide⟩

end PatternInstances

section PatternStateCore

variable {α : Type*} [LinearOrder α]

/-- State vector `ξ ∈ Ξ_k(v)` storing for each pattern instance `u ∈ Φ_k(v)` a prefix
`ξ u ∈ Ξ(u)`. -/
@[ext]
structure PatternState (v : List α) (k : ℕ) where
  /-- Component prefix assigned to each instance `u ∈ patternInstances v k`. -/
  toFun : ↥(patternInstances v k) → List (Fin k)
  /-- Prefix validity in `u.1.inits.toFinset`. -/
  mem_wordPrefixes : ∀ u, toFun u ∈ u.1.inits.toFinset

namespace PatternState

/-- Function coercion viewing a `PatternState v k` as a map on `patternInstances v k`. -/
instance instCoeFun (v : List α) (k : ℕ) :
    CoeFun (PatternState v k) (fun _ ↦ ↥(patternInstances v k) → List (Fin k)) :=
  ⟨PatternState.toFun⟩

@[simp]
theorem coe_mk {v : List α} {k : ℕ} (f : ↥(patternInstances v k) → List (Fin k))
    (hf : ∀ u, f u ∈ u.1.inits.toFinset) (u : ↥(patternInstances v k)) :
    (PatternState.mk f hf) u = f u := rfl

theorem isPrefix {v : List α} {k : ℕ} (ξ : PatternState v k) (u : ↥(patternInstances v k)) :
    ξ u <+: u.1 :=
  (List.mem_inits _ _).mp (List.mem_toFinset.mp (ξ.mem_wordPrefixes u))

theorem length_le {v : List α} {k : ℕ} (ξ : PatternState v k) (u : ↥(patternInstances v k)) :
    (ξ u).length ≤ v.length := by
  have hu := (mem_patternInstances.mp u.2).1
  exact (ξ.isPrefix u).length_le.trans_eq hu

/-- Computable decidable equality helper for `PatternState v k`. -/
def decidableEq (v : List α) (k : ℕ) : DecidableEq (PatternState v k) := fun ξ η ↦
  decidable_of_iff (∀ u, ξ u = η u)
    ⟨fun h ↦ PatternState.ext (funext h), fun h u ↦ congrArg (fun s : PatternState v k ↦ s u) h⟩

private lemma nodup_inits_list {γ : Type*} (l : List γ) : l.inits.Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.inits_cons, List.nodup_cons]
    refine ⟨?_, (List.nodup_map_iff (fun _ _ h ↦ (List.cons.inj h).2)).mpr ih⟩
    simp

private lemma card_inits_toFinset {γ : Type*} [DecidableEq γ] (l : List γ) :
    l.inits.toFinset.card = l.length + 1 := by
  rw [List.toFinset_card_of_nodup (nodup_inits_list l), List.length_inits]

/-- Equivalence between `PatternState v k` and the dependent product of `inits.toFinset`. -/
def equivPiPrefixes (v : List α) (k : ℕ) :
    PatternState v k ≃ ((u : ↥(patternInstances v k)) → ↥(u.1.inits.toFinset)) where
  toFun ξ u := ⟨ξ u, ξ.mem_wordPrefixes u⟩
  invFun f := ⟨fun u ↦ (f u).1, fun u ↦ (f u).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Finiteness of `PatternState v k`, transported along `equivPiPrefixes v k`. -/
instance instFintype (v : List α) (k : ℕ) : Fintype (PatternState v k) :=
  Fintype.ofEquiv _ (equivPiPrefixes v k).symm

/-- Exact cardinality `|Ξ_k(v)| = (ℓ + 1) ^ binom(k, d)`. -/
theorem card_patternState (v : List α) (k : ℕ) :
    Fintype.card (PatternState v k) = (v.length + 1) ^ k.choose v.toFinset.card := by
  rw [Fintype.card_congr (equivPiPrefixes v k), Fintype.card_pi]
  have hfac : ∀ u : ↥(patternInstances v k),
      Fintype.card ↥(u.1.inits.toFinset) = v.length + 1 := by
    intro u
    rw [Fintype.card_coe, card_inits_toFinset, (mem_patternInstances.mp u.2).1]
  simp_rw [hfac, Finset.prod_const, Finset.card_univ, Fintype.card_coe, card_patternInstances]

/-- Total prefix length `∑ u, (ξ u).length` of a state vector `ξ : PatternState v k`. -/
def stateWeight {v : List α} {k : ℕ} (ξ : PatternState v k) : ℕ :=
  ∑ u : ↥(patternInstances v k), (ξ u).length

theorem stateWeight_def {v : List α} {k : ℕ} (ξ : PatternState v k) :
    ξ.stateWeight = ∑ u : ↥(patternInstances v k), (ξ u).length := rfl

end PatternState

end PatternStateCore

end Papers.arxiv_2102_00443

end

public section

namespace Papers.arxiv_2102_00443

namespace PatternState

private lemma listLex_trans {γ : Type*} [Preorder γ] {x y z : List γ}
    (hxy : List.Lex (· < ·) x y) (hyz : List.Lex (· < ·) y z) : List.Lex (· < ·) x z := by
  induction hxy generalizing z with
  | nil =>
    cases z with
    | nil => cases hyz
    | cons _ _ => exact List.Lex.nil
  | rel h =>
    cases hyz with
    | rel h' => exact List.Lex.rel (lt_trans h h')
    | cons _ => exact List.Lex.rel h
  | cons _ ih =>
    cases hyz with
    | rel h' => exact List.Lex.rel h'
    | cons hyz' => exact List.Lex.cons (ih hyz')

private lemma listLex_irrefl {γ : Type*} [Preorder γ] (x : List γ) :
    ¬ List.Lex (· < ·) x x := by
  induction x with
  | nil => intro h; cases h
  | cons a as ih =>
    intro h
    cases h with
    | rel h' => exact lt_irrefl a h'
    | cons h' => exact ih h'

private def wordLexLe {γ : Type*} [LT γ] (x y : List γ) : Prop :=
  x = y ∨ List.Lex (· < ·) x y

private lemma wordLexLe_refl {γ : Type*} [LT γ] (x : List γ) : wordLexLe x x := Or.inl rfl

private lemma wordLexLe_trans {γ : Type*} [Preorder γ] {x y z : List γ}
    (hxy : wordLexLe x y) (hyz : wordLexLe y z) : wordLexLe x z := by
  rcases hxy with rfl | hxy
  · exact hyz
  · rcases hyz with rfl | hyz
    · exact Or.inr hxy
    · exact Or.inr (listLex_trans hxy hyz)

private lemma wordLexLe_antisymm {γ : Type*} [Preorder γ] {x y : List γ}
    (hxy : wordLexLe x y) (hyx : wordLexLe y x) : x = y := by
  rcases hxy with rfl | hxy
  · rfl
  · rcases hyx with rfl | hyx
    · rfl
    · exact absurd (listLex_trans hxy hyx) (listLex_irrefl x)

private lemma wordLexLe_total {γ : Type*} [LinearOrder γ] (x y : List γ) :
    wordLexLe x y ∨ wordLexLe y x := by
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => exact Or.inl (Or.inl rfl)
    | cons b bs => exact Or.inl (Or.inr List.Lex.nil)
  | cons a as ih =>
    cases y with
    | nil => exact Or.inr (Or.inr List.Lex.nil)
    | cons b bs =>
      rcases lt_trichotomy a b with hab | rfl | hba
      · exact Or.inl (Or.inr (List.Lex.rel hab))
      · rcases ih bs with (rfl | h) | (rfl | h)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inl (Or.inr (List.Lex.cons h))
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr (Or.inr (List.Lex.cons h))
      · exact Or.inr (Or.inr (List.Lex.rel hba))

private instance instIsTotalWordLexLe {γ : Type*} [LinearOrder γ] :
    Std.Total (wordLexLe (γ := γ)) where
  total := wordLexLe_total

private instance instIsTransWordLexLe {γ : Type*} [LinearOrder γ] :
    IsTrans (List γ) wordLexLe where
  trans _ _ _ := wordLexLe_trans

private instance instIsAntisymmWordLexLe {γ : Type*} [LinearOrder γ] :
    Std.Antisymm (wordLexLe (γ := γ)) where
  antisymm _ _ := wordLexLe_antisymm

variable {α : Type*} [LinearOrder α]

/-- Canonical list of pattern instances sorted lexicographically (`List.Lex (· < ·)`). -/
def sortedInstances (v : List α) (k : ℕ) : List (List (Fin k)) :=
  let : DecidableRel (wordLexLe (γ := Fin k)) := fun x y ↦
    decidable_of_iff (x = y ∨ List.Lex (· < ·) x y) Iff.rfl
  (patternInstances v k).sort wordLexLe

/-- Canonical integer key `(stateWeight ξ, ...)` linearly ordering `PatternState v k`. -/
def stateKey {v : List α} {k : ℕ} (ξ : PatternState v k) : List ℕ :=
  ξ.stateWeight :: (sortedInstances v k).map fun u ↦
    if hu : u ∈ patternInstances v k then (ξ ⟨u, hu⟩).length else 0

theorem stateKey_length {v : List α} {k : ℕ} (ξ : PatternState v k) :
    (stateKey ξ).length = (sortedInstances v k).length + 1 := by
  simp [stateKey]

theorem stateKey_injective (v : List α) (k : ℕ) :
    Function.Injective (stateKey (v := v) (k := k)) := by
  intro ξ η h
  have htail : (sortedInstances v k).map (fun u ↦
      if hu : u ∈ patternInstances v k then (ξ ⟨u, hu⟩).length else 0) =
      (sortedInstances v k).map (fun u ↦
        if hu : u ∈ patternInstances v k then (η ⟨u, hu⟩).length else 0) :=
    (List.cons.inj h).2
  ext u
  have hu_mem : u.1 ∈ sortedInstances v k := by
    let : DecidableRel (wordLexLe (γ := Fin k)) := fun x y ↦
      decidable_of_iff (x = y ∨ List.Lex (· < ·) x y) Iff.rfl
    exact (Finset.mem_sort wordLexLe).mpr u.2
  obtain ⟨j, hj, hju⟩ := List.mem_iff_getElem.mp hu_mem
  have hlen1 : j < ((sortedInstances v k).map fun x ↦
      if hx : x ∈ patternInstances v k then (ξ ⟨x, hx⟩).length else 0).length := by
    simp [hj]
  have hget := congrArg (fun l : List ℕ ↦ l[j]?) htail
  rw [List.getElem?_eq_getElem hlen1,
    List.getElem?_eq_getElem (by simpa [List.length_map] using hj), Option.some.injEq] at hget
  simp only [List.getElem_map, hju, u.2, ↓reduceDIte] at hget
  have hp1 : ξ u <+: u.1 := ξ.isPrefix u
  have hp2 : η u <+: u.1 := η.isPrefix u
  rw [List.prefix_iff_eq_take.mp hp1, List.prefix_iff_eq_take.mp hp2, hget]

/-- Computable lexicographic strict comparison on `List ℕ`. -/
def listLexLtBool : List ℕ → List ℕ → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if a < b then true else if a = b then listLexLtBool as bs else false

theorem listLexLtBool_eq_true_iff (x y : List ℕ) :
    listLexLtBool x y = true ↔ List.Lex (· < ·) x y := by
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => simp [listLexLtBool]
    | cons b bs => simp [listLexLtBool]
  | cons a as ih =>
    cases y with
    | nil => simp [listLexLtBool]
    | cons b bs =>
      rw [listLexLtBool]
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · simp only [hlt, ↓reduceIte, true_iff]
        exact List.Lex.rel hlt
      · simp [ih, List.lex_cons_iff]
      · have h1 : ¬ a < b := not_lt_of_gt hgt
        have h2 : a ≠ b := hgt.ne'
        simp only [h1, h2, ↓reduceIte, Bool.false_eq_true, false_iff]
        intro hl
        cases hl with
        | rel h' => exact h1 h'
        | cons _ => exact h2 rfl

/-- Total linear order on `PatternState v k` induced by `List.Lex (· < ·)` on `stateKey`. -/
instance instLinearOrder (v : List α) (k : ℕ) : LinearOrder (PatternState v k) where
  le ξ η := stateKey ξ = stateKey η ∨ List.Lex (· < ·) (stateKey ξ) (stateKey η)
  lt ξ η := (stateKey ξ = stateKey η ∨ List.Lex (· < ·) (stateKey ξ) (stateKey η)) ∧
    ¬ (stateKey η = stateKey ξ ∨ List.Lex (· < ·) (stateKey η) (stateKey ξ))
  le_refl ξ := by exact wordLexLe_refl (stateKey ξ)
  le_trans _ _ _ h1 h2 := by exact wordLexLe_trans h1 h2
  le_antisymm _ _ h1 h2 := by exact stateKey_injective v k (wordLexLe_antisymm h1 h2)
  le_total ξ η := by exact wordLexLe_total (stateKey ξ) (stateKey η)
  lt_iff_le_not_ge _ _ := Iff.rfl
  toDecidableEq := decidableEq v k
  toDecidableLE ξ η :=
    let _ := decidableEq v k
    decidable_of_iff
      (stateKey ξ = stateKey η ∨ listLexLtBool (stateKey ξ) (stateKey η) = true)
      (by simp [listLexLtBool_eq_true_iff])

theorem lt_of_stateWeight_lt {v : List α} {k : ℕ} {ξ η : PatternState v k}
    (h : ξ.stateWeight < η.stateWeight) : ξ < η := by
  have hle : ξ ≤ η := Or.inr (List.Lex.rel h)
  have hnle : ¬ (η ≤ ξ) := by
    intro h2
    rcases h2 with heq | hlex
    · have hw := congrArg List.head? heq
      simp only [stateKey, List.head?_cons, Option.some.injEq] at hw
      omega
    · rw [stateKey, stateKey] at hlex
      generalize hwη : η.stateWeight = wη at hlex
      generalize hwξ : ξ.stateWeight = wξ at hlex
      cases hlex with
      | rel _ => omega
      | cons _ => omega
  exact lt_iff_le_not_ge.mpr ⟨hle, hnle⟩

end PatternState

end Papers.arxiv_2102_00443

end

@[expose] public section

namespace Papers.arxiv_2102_00443

open List

section TransitionsAndPoset

variable {α : Type*} [LinearOrder α]

/-- The initial null state vector `ξ^ε = (ε, ..., ε)`. -/
def emptyState (v : List α) (k : ℕ) : PatternState v k where
  toFun _ := []
  mem_wordPrefixes _ := List.mem_toFinset.mpr ((List.mem_inits _ _).mpr List.nil_prefix)

@[simp, grind =]
theorem emptyState_apply (v : List α) (k : ℕ) (u : ↥(patternInstances v k)) :
    emptyState v k u = [] := rfl

@[simp, grind =]
theorem stateWeight_emptyState (v : List α) (k : ℕ) :
    (emptyState v k).stateWeight = 0 := by
  simp [PatternState.stateWeight_def]

/-- Deterministic one-letter transition `ξ a` updating every coordinate `u` via `E_u(ξ_u, a)`. -/
def patternStep (v : List α) (k : ℕ) (ξ : PatternState v k) (a : Fin k) : PatternState v k where
  toFun u := if (ξ u ++ [a]) ∈ u.1.inits.toFinset then ξ u ++ [a] else ξ u
  mem_wordPrefixes u := by
    split_ifs with h
    · exact h
    · exact ξ.mem_wordPrefixes u

theorem patternStep_apply (v : List α) (k : ℕ) (ξ : PatternState v k) (a : Fin k)
    (u : ↥(patternInstances v k)) :
    patternStep v k ξ a u = if (ξ u ++ [a]) <+: u.1 then ξ u ++ [a] else ξ u := by
  simp [patternStep, List.mem_inits]

theorem isPrefix_patternStep (v : List α) (k : ℕ) (ξ : PatternState v k) (a : Fin k)
    (u : ↥(patternInstances v k)) : ξ u <+: patternStep v k ξ a u := by
  rw [patternStep_apply]
  split_ifs
  · exact prefix_append _ _
  · exact prefix_rfl

/-- The subset `L_{v,k}(ξ) ⊆ Fin k` of letters extending at least one coordinate of `ξ`. -/
def extendLetters (v : List α) (k : ℕ) (ξ : PatternState v k) : Finset (Fin k) :=
  Finset.univ.filter fun a ↦ patternStep v k ξ a ≠ ξ

theorem extendLetters_def (v : List α) (k : ℕ) (ξ : PatternState v k) :
    extendLetters v k ξ = Finset.univ.filter fun a ↦ patternStep v k ξ a ≠ ξ := rfl

/-- A letter `a` lies in `extendLetters v k ξ` iff `ξ u ++ [a] <+: u.1` for some `u`. -/
@[simp, grind =]
theorem mem_extendLetters {v : List α} {k : ℕ} {ξ : PatternState v k} {a : Fin k} :
    a ∈ extendLetters v k ξ ↔ ∃ u : ↥(patternInstances v k), ξ u ++ [a] <+: u.1 := by
  simp only [extendLetters_def, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq,
    PatternState.ext_iff, funext_iff, not_forall]
  constructor
  · rintro ⟨u, hu⟩
    rw [patternStep_apply] at hu
    by_cases h : ξ u ++ [a] <+: u.1
    · exact ⟨u, h⟩
    · simp [h] at hu
  · rintro ⟨u, hu⟩
    refine ⟨u, ?_⟩
    rw [patternStep_apply]
    simp only [hu, ↓reduceIte]
    intro heq
    have hlen := congrArg List.length heq
    simp at hlen

/-- Alternative index-lookup characterization of `extendLetters v k ξ`. -/
theorem mem_extendLetters_iff_getElem? {v : List α} {k : ℕ} {ξ : PatternState v k} {a : Fin k} :
    a ∈ extendLetters v k ξ ↔
      ∃ u : ↥(patternInstances v k),
        (ξ u).length < u.1.length ∧ u.1[(ξ u).length]? = some a := by
  rw [mem_extendLetters]
  refine exists_congr fun u ↦ ?_
  have hp := ξ.isPrefix u
  constructor
  · intro hpa
    have hlt : (ξ u).length < u.1.length := by
      have hle := hpa.length_le
      simp only [List.length_append, List.length_singleton] at hle
      omega
    refine ⟨hlt, ?_⟩
    obtain ⟨t, ht⟩ := hpa
    have hlen_t : (ξ u).length < (ξ u ++ [a] ++ t).length := by
      simp only [List.length_append, List.length_singleton]; omega
    have helem : u.1[(ξ u).length] = (ξ u ++ [a] ++ t)[(ξ u).length]'hlen_t := by
      congr 1; exact ht.symm
    rw [List.getElem?_eq_getElem hlt, helem]
    simp [List.append_assoc]
  · rintro ⟨hlt, hget⟩
    have htake : u.1.take (ξ u).length = ξ u := (List.prefix_iff_eq_take.mp hp).symm
    have htake1 : u.1.take ((ξ u).length + 1) = ξ u ++ [a] := by
      rw [List.take_add_one, htake, hget]; rfl
    exact htake1 ▸ List.take_prefix ((ξ u).length + 1) u.1

/-- One-step extension relation: `η = ξ a` for some `a ∈ Fin k` with `η ≠ ξ`. -/
def PatternStepRel (v : List α) (k : ℕ) (ξ η : PatternState v k) : Prop :=
  ξ ≠ η ∧ ∃ a : Fin k, η = patternStep v k ξ a

theorem patternStepRel_def {v : List α} {k : ℕ} {ξ η : PatternState v k} :
    PatternStepRel v k ξ η ↔ ξ ≠ η ∧ ∃ a : Fin k, η = patternStep v k ξ a := Iff.rfl

/-- Any one-step transition `ξ → η` (`ξ ≠ η`) determines the extending letter `a` uniquely. -/
theorem patternStepRel_unique_letter {v : List α} {k : ℕ} {ξ η : PatternState v k}
    {a₁ a₂ : Fin k} (hne : ξ ≠ η) (h₁ : η = patternStep v k ξ a₁)
    (h₂ : η = patternStep v k ξ a₂) : a₁ = a₂ := by
  have hex : ∃ u, ξ u ≠ η u := by
    by_contra h
    push Not at h
    exact hne (PatternState.ext (funext h))
  obtain ⟨u, hu⟩ := hex
  have e₁ : η u = patternStep v k ξ a₁ u := congrArg (fun s : PatternState v k ↦ s u) h₁
  have e₂ : η u = patternStep v k ξ a₂ u := congrArg (fun s : PatternState v k ↦ s u) h₂
  rw [patternStep_apply] at e₁ e₂
  by_cases ha₁ : ξ u ++ [a₁] <+: u.1 <;> by_cases ha₂ : ξ u ++ [a₂] <+: u.1
  · simp only [ha₁, ↓reduceIte] at e₁; simp only [ha₂, ↓reduceIte] at e₂
    exact (List.singleton_inj.mp (List.append_cancel_left (e₁.symm.trans e₂)))
  · simp only [ha₁, ↓reduceIte] at e₁; simp only [ha₂, ↓reduceIte] at e₂
    have hlen := congrArg List.length (e₁.symm.trans e₂)
    simp at hlen
  · simp only [ha₁, ↓reduceIte] at e₁; simp only [ha₂, ↓reduceIte] at e₂
    have hlen := congrArg List.length (e₁.symm.trans e₂)
    simp at hlen
  · simp only [ha₁, ↓reduceIte] at e₁
    exact absurd e₁.symm hu

/-- Equivalence between `PatternStepRel v k ξ η` and maximal nonempty subset extension. -/
theorem patternStepRel_iff_maximal_subset {v : List α} {k : ℕ} {ξ η : PatternState v k} :
    PatternStepRel v k ξ η ↔
      ∃ (A : Finset ↥(patternInstances v k)) (a : Fin k),
        A.Nonempty ∧
        (∀ u, u ∈ A ↔ ξ u ++ [a] <+: u.1) ∧
        (∀ u ∈ A, η u = ξ u ++ [a]) ∧
        (∀ u ∉ A, η u = ξ u) := by
  constructor
  · rintro ⟨hne, a, rfl⟩
    let A : Finset ↥(patternInstances v k) := Finset.univ.filter fun u ↦ ξ u ++ [a] <+: u.1
    have hA : A.Nonempty := by
      have ha : a ∈ extendLetters v k ξ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne.symm⟩
      obtain ⟨u, hu⟩ := mem_extendLetters.mp ha
      exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩⟩
    refine ⟨A, a, hA, fun u ↦ by simp [A], fun u hu ↦ ?_, fun u hu ↦ ?_⟩
    · rw [patternStep_apply]; simp [(Finset.mem_filter.mp hu).2]
    · have hnot : ¬ (ξ u ++ [a] <+: u.1) :=
        fun h ↦ hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      rw [patternStep_apply]; simp [hnot]
  · rintro ⟨A, a, ⟨u₀, hu₀⟩, hA, hmem, hnotmem⟩
    have hne : ξ ≠ η := by
      intro heq
      have hlen := congrArg (fun s : PatternState v k ↦ (s u₀).length) heq
      rw [hmem u₀ hu₀] at hlen
      simp at hlen
    refine ⟨hne, a, PatternState.ext (funext fun u ↦ ?_)⟩
    rw [patternStep_apply]
    by_cases hu : u ∈ A
    · simp [hmem u hu, (hA u).mp hu]
    · simp [hnotmem u hu, (hA u).not.mp hu]

theorem stateWeight_lt_of_patternStepRel {v : List α} {k : ℕ} {ξ η : PatternState v k}
    (h : PatternStepRel v k ξ η) : ξ.stateWeight < η.stateWeight := by
  obtain ⟨hne, a, rfl⟩ := h
  have hle : ∀ u : ↥(patternInstances v k), (ξ u).length ≤ (patternStep v k ξ a u).length :=
    fun u ↦ (isPrefix_patternStep v k ξ a u).length_le
  have hlt_ex : ∃ u : ↥(patternInstances v k), (ξ u).length < (patternStep v k ξ a u).length := by
    have ha : a ∈ extendLetters v k ξ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne.symm⟩
    obtain ⟨u, hu⟩ := mem_extendLetters.mp ha
    refine ⟨u, ?_⟩
    rw [patternStep_apply]; simp [hu]
  obtain ⟨u₀, hu₀⟩ := hlt_ex
  exact Finset.sum_lt_sum (fun u _ ↦ hle u) ⟨u₀, Finset.mem_univ _, hu₀⟩

/-- The strict poset order `<_⋄` on `PatternState v k`: finite positive-step extension. -/
def PatternPosetLT (v : List α) (k : ℕ) : PatternState v k → PatternState v k → Prop :=
  Relation.TransGen (PatternStepRel v k)

/-- The weak poset order `≤_⋄` on `PatternState v k`: reflexive-transitive closure of extension.
-/
def PatternPosetLE (v : List α) (k : ℕ) : PatternState v k → PatternState v k → Prop :=
  Relation.ReflTransGen (PatternStepRel v k)

theorem stateWeight_lt_of_patternPosetLT {v : List α} {k : ℕ} {ξ η : PatternState v k}
    (h : PatternPosetLT v k ξ η) : ξ.stateWeight < η.stateWeight := by
  induction h with
  | single hstep => exact stateWeight_lt_of_patternStepRel hstep
  | tail _ hstep ih => exact ih.trans (stateWeight_lt_of_patternStepRel hstep)

theorem patternPosetLT_irrefl {v : List α} {k : ℕ} (ξ : PatternState v k) :
    ¬ PatternPosetLT v k ξ ξ :=
  fun h ↦ Nat.lt_irrefl _ (stateWeight_lt_of_patternPosetLT h)

theorem patternPosetLT_trans {v : List α} {k : ℕ} {ξ η ζ : PatternState v k}
    (h1 : PatternPosetLT v k ξ η) (h2 : PatternPosetLT v k η ζ) : PatternPosetLT v k ξ ζ :=
  Relation.TransGen.trans h1 h2

theorem patternPosetLE_refl {v : List α} {k : ℕ} (ξ : PatternState v k) :
    PatternPosetLE v k ξ ξ :=
  Relation.ReflTransGen.refl

theorem patternPosetLE_trans {v : List α} {k : ℕ} {ξ η ζ : PatternState v k}
    (h1 : PatternPosetLE v k ξ η) (h2 : PatternPosetLE v k η ζ) : PatternPosetLE v k ξ ζ :=
  Relation.ReflTransGen.trans h1 h2

theorem patternPosetLE_antisymm {v : List α} {k : ℕ} {ξ η : PatternState v k}
    (h1 : PatternPosetLE v k ξ η) (h2 : PatternPosetLE v k η ξ) : ξ = η := by
  rcases Relation.reflTransGen_iff_eq_or_transGen.mp h1 with rfl | h1'
  · rfl
  · rcases Relation.reflTransGen_iff_eq_or_transGen.mp h2 with rfl | h2'
    · rfl
    · exact absurd (patternPosetLT_trans h1' h2') (patternPosetLT_irrefl ξ)

theorem PatternState.lt_of_patternPosetLT {v : List α} {k : ℕ} {ξ η : PatternState v k}
    (h : PatternPosetLT v k ξ η) : ξ < η :=
  PatternState.lt_of_stateWeight_lt (stateWeight_lt_of_patternPosetLT h)

theorem patternPosetLE_patternStep {v : List α} {k : ℕ} (ξ : PatternState v k) (a : Fin k) :
    PatternPosetLE v k ξ (patternStep v k ξ a) := by
  by_cases heq : ξ = patternStep v k ξ a
  · rw [← heq]; exact patternPosetLE_refl ξ
  · exact Relation.ReflTransGen.single ⟨heq, a, rfl⟩

end TransitionsAndPoset

end Papers.arxiv_2102_00443
